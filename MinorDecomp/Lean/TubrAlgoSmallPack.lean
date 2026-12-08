module

public import MinorDecomp.Lean.TubrAlgoSmallPackHelpers
public import MinorDecomp.Lean.TubrAlgoMultHelpers
public import MinorDecomp.Lean.TubrAlgoRadix

import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Greedy Maximal Smallchip Packing for Lemma 13.7

This file implements the boundary-grouped greedy packing phase of Korhonen's Lemma 13.7
(`lem:tubrtoubrremovesmallchipsalg`):

1. `tubrPackRun`: processes one maximal equal-boundary run `ord[i .. j - 1]` of prechips,
   greedily emitting smallchips of vertex size `≥ s` immediately and accumulating smaller
   prechips in `accBuf` until their union reaches vertex size `≥ s` (and `< 2s ≤ h`), then
   restoring `vMark` and `accBuf`'s `used` entries.
2. `tubrSmallPack`: sorts the `M` prechips by their canonical boundary keys via
   `tubrRadixSort`, splits into equal-boundary runs via `tubrScanRunEnd`, runs `tubrPackRun`
   on each run, and clears `used` on the emitted edges. Produces a maximal pairwise-disjoint
   family of `(s, h, k)`-smallchips in CSR form `(off, edges, numParts)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep Finset HGraph

/-! ## Shared helpers -/

private def spFrame (A : Assn) : Assn := A

/-- Emitted-edge indicator list (`1` on `edges.take pos`, `0` elsewhere) of length `d`. -/
def usedEmitOf (edges : List ℕ) (pos d : ℕ) : List ℕ :=
  (List.range d).map fun e => if e ∈ edges.take pos then 1 else 0

lemma usedEmitOf_length (edges : List ℕ) (pos d : ℕ) :
    (usedEmitOf edges pos d).length = d := by
  simp [usedEmitOf]

lemma usedEmitOf_getD {edges : List ℕ} {pos d e : ℕ} (he : e < d) :
    (usedEmitOf edges pos d).getD e 0 = if e ∈ edges.take pos then 1 else 0 := by
  have hlt : e < (usedEmitOf edges pos d).length := by rw [usedEmitOf_length]; exact he
  rw [List.getD_eq_getElem _ _ hlt]
  simp [usedEmitOf]

/-- Split `hgAssn L S` to expose the 4 arrays `(eIncHead, incV, eiNext, vMark)` needed by
`tubrPackRun`. -/
private lemma hgAssn_split_pack (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.eIncHeadP S.eIncHead * Assn.list L.incVP S.incV *
      Assn.list L.eiNextP S.eiNext * Assn.list L.vMarkP S.vMark *
      spFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
        Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead *
        Assn.list L.eActiveP S.eActive * Assn.list L.eSizeP S.eSize *
        Assn.list L.eMarkP S.eMark * Assn.list L.incEP S.incE *
        Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext) := by
  rw [tubr_hgAssn_unfold]; unfold spFrame; ac_rfl

/-- Split `hgAssn L S` to expose `L.descP` for reading array pointers. -/
private lemma hgAssn_split_desc_sp (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.descP L.descList *
      spFrame (Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
        Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
        Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
        Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext *
        Assn.list L.eiNextP S.eiNext) := by
  rw [tubr_hgAssn_unfold]; unfold spFrame; ac_rfl

/-- Helper: if `A, B, C` are nodup, pairwise disjoint, and contained in `range d`, then
`A.length + B.length + C.length ≤ d`. -/
private lemma three_disjoint_len_le {A B C : List ℕ} {d : ℕ}
    (hA : A.Nodup) (hB : B.Nodup) (hC : C.Nodup)
    (hAB : ∀ e ∈ B, e ∉ A) (hAC : ∀ e ∈ C, e ∉ A) (hBC : ∀ e ∈ C, e ∉ B)
    (hAd : ∀ e ∈ A, e < d) (hBd : ∀ e ∈ B, e < d) (hCd : ∀ e ∈ C, e < d) :
    A.length + B.length + C.length ≤ d := by
  have hAB_nd : (A ++ B).Nodup :=
    List.nodup_append.mpr ⟨hA, hB, fun x hx y hy heq => hAB y hy (heq ▸ hx)⟩
  have hABC_nd : ((A ++ B) ++ C).Nodup :=
    List.nodup_append.mpr ⟨hAB_nd, hC, fun x hx y hy heq => by
      subst heq
      rw [List.mem_append] at hx
      exact hx.elim (hAC x hy) (hBC x hy)⟩
  have hsub : ((A ++ B) ++ C).toFinset ⊆ Finset.range d := by
    intro e he
    rw [List.mem_toFinset, List.mem_append, List.mem_append] at he
    rw [Finset.mem_range]
    rcases he with (h1 | h2) | h3
    · exact hAd e h1
    · exact hBd e h2
    · exact hCd e h3
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range, List.toFinset_card_of_nodup hABC_nd, List.length_append,
    List.length_append] at hcard
  exact hcard

/-! ## Procedure 5: `tubrPackRun` -/

/-- Process one maximal equal-boundary run `ord[i .. j - 1]`: emit prechips of vertex size `≥ s`
immediately, accumulate smaller disjoint prechips in `accBuf` until vertex size `≥ s`, then
clear `accBuf`'s `used` entries and `vMark`. Stores updated `[numParts, pos]` at `npP`. -/
wram_def tubrPackRun (checkDisjP markArrP copySliceP accumP : ℕ)
    (eIncHP, incVP, eiNextP, vMarkP, ordP, i, j, pVertsP, pOffP, pEdgesP,
     s, usedP, vListP, accBufP, offP, edgesP, npP) {
  numParts := mem[npP]
  pos := mem[npP + 1]
  accLen := 0
  vCnt := 0
  cur := i
  while cur < j {
    id := mem[ordP + cur]
    lo := mem[pOffP + id]
    id1 := id + 1
    hi := mem[pOffP + id1]
    disj := checkDisjP(usedP, pEdgesP, lo, hi)
    if disj == 1 {
      pv := mem[pVertsP + id]
      aLen := hi - lo
      if pv < s {
        vCnt := accumP(eIncHP, incVP, eiNextP, vMarkP, usedP, pEdgesP, lo, hi, vListP, vCnt, accBufP, accLen)
        accLen := accLen + aLen
        if vCnt < s {
          vCnt := vCnt
        } else {
          pos := copySliceP(accBufP, 0, accLen, edgesP, pos)
          u1 := markArrP(accBufP, accLen, usedP, 1)
          numParts := numParts + 1
          mem[offP + numParts] := pos
          u2 := markArrP(vListP, vCnt, vMarkP, 0)
          accLen := 0
          vCnt := 0
        }
      } else {
        pos := copySliceP(pEdgesP, lo, hi, edgesP, pos)
        srcP := pEdgesP + lo
        u1 := markArrP(srcP, aLen, usedP, 1)
        numParts := numParts + 1
        mem[offP + numParts] := pos
      }
    }
    cur := cur + 1
  }
  u3 := markArrP(accBufP, accLen, usedP, 0)
  u4 := markArrP(vListP, vCnt, vMarkP, 0)
  mem[npP] := numParts
  mem[npP + 1] := pos
  return 0
}

/-- Per-prechip amortized step cost of `tubrPackRun`. -/
def tubrPackRunStepCost (r T : ℕ) : ℕ :=
  (160 * r + 300) * T + 350

/-- Input bundle for `tubrPackRunSpec`. -/
structure PackRunIn where
  S : HGState
  d : ℕ
  s : ℕ
  h : ℕ
  k : ℕ
  r : ℕ
  T : ℕ
  nV : ℕ
  X : Finset ℕ
  ord : List ℕ
  i : ℕ
  j : ℕ
  M : ℕ
  pPos : ℕ
  keys : List ℕ
  pVerts : List ℕ
  pOff : List ℕ
  pEdges : List ℕ
  used : List ℕ
  vList : List ℕ
  accBuf : List ℕ
  off : List ℕ
  edges : List ℕ
  numParts : ℕ
  pos : ℕ

/-- Preconditions for `tubrPackRunSpec`. -/
structure PackRunIn.Ok (w : ℕ) (I : PackRunIn) : Prop where
  hV : I.S.Valid
  hedges : I.S.toHGraph.edges = Finset.range I.d
  hrk : I.S.toHGraph.rank ≤ I.r
  hs_pos : 1 ≤ I.s
  h2s_le : 2 * I.s ≤ I.h
  hi_le : I.i ≤ I.j
  hj_le : I.j ≤ I.ord.length
  hord_lt : ∀ p, I.i ≤ p → p < I.j → I.ord.getD p 0 < I.M
  hTbl : PrechipTableInv I.S.toHGraph I.h I.k I.nV I.keys I.pVerts I.pOff I.pEdges I.M I.pPos
  hSliceLeT : ∀ id < I.M, I.pOff.getD (id + 1) 0 - I.pOff.getD id 0 ≤ I.T
  hSameBd : ∀ p, I.i ≤ p → p < I.j →
    I.S.toHGraph.bd (prechipSlice I.pEdges I.pOff (I.ord.getD p 0)).toFinset = I.X
  hPack : PackCsrInv I.S.toHGraph I.s I.h I.k I.d I.off I.edges I.used I.numParts I.pos
  hoff_cap : I.d + 1 ≤ I.off.length
  hvl_cap : I.s + I.r * I.T ≤ I.vList.length
  hacc_cap : I.d ≤ I.accBuf.length
  hM1W : I.M + 1 < 2 ^ w
  hpPosW : I.pPos < 2 ^ w
  hd1W : I.d + 1 < 2 ^ w
  hjW : I.j < 2 ^ w
  hvlW : I.s + I.r * I.T < 2 ^ w
  h2W : 2 < 2 ^ w

/-- Postcondition of `tubrPackRunSpec`. -/
structure PackRunPost (I : PackRunIn) (numParts' pos' : ℕ)
    (used' vList' accBuf' off' edges' : List ℕ) : Prop where
  le_num : I.numParts ≤ numParts'
  le_pos : I.pos ≤ pos'
  len_used : used'.length = I.d
  len_vl : vList'.length = I.vList.length
  len_acc : accBuf'.length = I.accBuf.length
  len_off : off'.length = I.off.length
  len_edges : edges'.length = I.edges.length
  edges_pref : edges'.take I.pos = I.edges.take I.pos
  hPack : PackCsrInv I.S.toHGraph I.s I.h I.k I.d off' edges' used' numParts' pos'
  run_cov : ∃ accFinal : Finset ℕ,
    (I.S.toHGraph.edgeVerts accFinal).card < I.s ∧
    ∀ p, I.i ≤ p → p < I.j →
      let K := (prechipSlice I.pEdges I.pOff (I.ord.getD p 0)).toFinset
      (K ∩ (edges'.take pos').toFinset).Nonempty ∨ K ⊆ accFinal

/-- Specification of `tubrPackRun`. -/
def tubrPackRunSpec (w : ℕ) : Spec PackRunIn where
  pre := fun I args => ⨆ (eIncHP : ℕ) (incVP : ℕ) (eiNextP : ℕ) (vMarkP : ℕ)
      (ordP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ)
      (usedP : ℕ) (vListP : ℕ) (accBufP : ℕ) (offP : ℕ) (edgesP : ℕ) (npP : ℕ),
    ⌜args = [eIncHP, incVP, eiNextP, vMarkP, ordP, I.i, I.j, pVertsP, pOffP, pEdgesP,
        I.s, usedP, vListP, accBufP, offP, edgesP, npP] ∧
      I.Ok w ∧
      eIncHP + I.S.capE < 2 ^ w ∧ incVP + I.S.capI < 2 ^ w ∧
      eiNextP + I.S.capI < 2 ^ w ∧ vMarkP + I.S.capV < 2 ^ w ∧
      ordP + I.ord.length < 2 ^ w ∧ pVertsP + I.pVerts.length < 2 ^ w ∧
      pOffP + I.pOff.length < 2 ^ w ∧ pEdgesP + I.pEdges.length < 2 ^ w ∧
      usedP + I.d < 2 ^ w ∧ vListP + I.vList.length < 2 ^ w ∧
      accBufP + I.accBuf.length < 2 ^ w ∧ offP + I.off.length < 2 ^ w ∧
      edgesP + I.edges.length < 2 ^ w ∧ npP + 2 < 2 ^ w⌝ *
    Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV *
    Assn.list eiNextP I.S.eiNext * Assn.list vMarkP I.S.vMark *
    Assn.list ordP I.ord * Assn.list pVertsP I.pVerts *
    Assn.list pOffP I.pOff * Assn.list pEdgesP I.pEdges *
    Assn.list usedP I.used * Assn.list vListP I.vList *
    Assn.list accBufP I.accBuf * Assn.list offP I.off *
    Assn.list edgesP I.edges * (npP ↦ I.numParts) * (npP + 1 ↦ I.pos)
  post := fun I args r => ⨆ (eIncHP : ℕ) (incVP : ℕ) (eiNextP : ℕ) (vMarkP : ℕ)
      (ordP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ)
      (usedP : ℕ) (vListP : ℕ) (accBufP : ℕ) (offP : ℕ) (edgesP : ℕ) (npP : ℕ)
      (numParts' : ℕ) (pos' : ℕ)
      (used' : List ℕ) (vList' : List ℕ) (accBuf' : List ℕ) (off' : List ℕ) (edges' : List ℕ),
    ⌜args = [eIncHP, incVP, eiNextP, vMarkP, ordP, I.i, I.j, pVertsP, pOffP, pEdgesP,
        I.s, usedP, vListP, accBufP, offP, edgesP, npP] ∧
      r = 0 ∧
      PackRunPost I numParts' pos' used' vList' accBuf' off' edges'⌝ *
    Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV *
    Assn.list eiNextP I.S.eiNext * Assn.list vMarkP I.S.vMark *
    Assn.list ordP I.ord * Assn.list pVertsP I.pVerts *
    Assn.list pOffP I.pOff * Assn.list pEdgesP I.pEdges *
    Assn.list usedP used' * Assn.list vListP vList' *
    Assn.list accBufP accBuf' * Assn.list offP off' *
    Assn.list edgesP edges' * (npP ↦ numParts') * (npP + 1 ↦ pos')

private structure PackRunLoopInv (I : PackRunIn) (cur numC posC accLen vCnt : ℕ)
    (vmC usedC vlC accC offC edgesC : List ℕ) : Prop where
  hi : I.i ≤ cur
  hj : cur ≤ I.j
  le_num : I.numParts ≤ numC
  le_pos : I.pos ≤ posC
  len_vm : vmC.length = I.S.capV
  len_used : usedC.length = I.d
  len_vl : vlC.length = I.vList.length
  len_acc : accC.length = I.accBuf.length
  len_off : offC.length = I.off.length
  len_edges : edgesC.length = I.edges.length
  edges_pref : edgesC.take I.pos = I.edges.take I.pos
  hPack : PackCsrInv I.S.toHGraph I.s I.h I.k I.d offC edgesC (usedEmitOf edgesC posC I.d) numC posC
  acc_le : posC + accLen ≤ I.d
  acc_nd : (accC.take accLen).Nodup
  acc_lt : ∀ e ∈ accC.take accLen, e < I.d
  acc_disj : ∀ e ∈ accC.take accLen, e ∉ edgesC.take posC
  acc_parts : ∃ 𝒞 : Finset (Finset ℕ),
    (∀ C ∈ 𝒞, I.S.toHGraph.IsPreChip I.h I.k C ∧ I.S.toHGraph.bd C = I.X) ∧
    𝒞.biUnion id = (accC.take accLen).toFinset
  vCnt_lt : vCnt < I.s
  vl_nd : (vlC.take vCnt).Nodup
  vl_lt : ∀ v ∈ vlC.take vCnt, v < I.S.capV
  vl_set : (vlC.take vCnt).toFinset = I.S.toHGraph.edgeVerts (accC.take accLen).toFinset
  vm_vals : ∀ v < I.S.capV, vmC.getD v 0 = if v ∈ vlC.take vCnt then 1 else 0
  used_vals : ∀ e < I.d, usedC.getD e 0 =
    if e ∈ edgesC.take posC then 1 else if e ∈ accC.take accLen then 2 else 0
  cov : ∀ p, I.i ≤ p → p < cur →
    let K := (prechipSlice I.pEdges I.pOff (I.ord.getD p 0)).toFinset
    (K ∩ (edgesC.take posC).toFinset).Nonempty ∨ K ⊆ (accC.take accLen).toFinset

/-- Helper: arithmetic bound for one iteration of `tubrPackRun` (emit accumulated `acc`). -/
private lemma packRun_cost_emit_acc {r T aLen accLen vCnt vCnt' : ℕ}
    (haLen : aLen ≤ T) (hv : vCnt' ≤ vCnt + r * aLen) :
    45 * aLen + 30 + ((65 * r + 90) * aLen + 35) +
      (40 * (accLen + aLen) + 25) + (40 * (accLen + aLen) + 30) + (40 * vCnt' + 30) + 180 ≤
    tubrPackRunStepCost r T + 100 * accLen + 50 * vCnt := by
  unfold tubrPackRunStepCost
  have h1 : r * aLen ≤ r * T := Nat.mul_le_mul_left r haLen
  have h2 : 160 * r * T = 160 * (r * T) := Nat.mul_assoc 160 r T
  have h3 : (160 * r + 300) * T = 160 * (r * T) + 300 * T := by
    rw [Nat.add_mul, h2]
  have h4 : (65 * r + 90) * aLen = 65 * (r * aLen) + 90 * aLen := by
    rw [Nat.add_mul, Nat.mul_assoc]
  wr_omega

/-- Helper: arithmetic bound for one iteration of `tubrPackRun` (keep accumulating `acc`). -/
private lemma packRun_cost_keep_acc {r T aLen accLen vCnt vCnt' : ℕ}
    (haLen : aLen ≤ T) (hv : vCnt' ≤ vCnt + r * aLen) :
    45 * aLen + 30 + ((65 * r + 90) * aLen + 35) + 100 * (accLen + aLen) + 50 * vCnt' + 150 ≤
    tubrPackRunStepCost r T + 100 * accLen + 50 * vCnt := by
  unfold tubrPackRunStepCost
  have h1 : r * aLen ≤ r * T := Nat.mul_le_mul_left r haLen
  have h2 : (160 * r + 300) * T = 160 * (r * T) + 300 * T := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have h3 : (65 * r + 90) * aLen = 65 * (r * aLen) + 90 * aLen := by
    rw [Nat.add_mul, Nat.mul_assoc]
  wr_omega

/-- Helper: arithmetic bound for one iteration of `tubrPackRun` (direct emit `pv ≥ s`). -/
private lemma packRun_cost_direct {r T aLen : ℕ} (haLen : aLen ≤ T) :
    45 * aLen + 30 + (40 * aLen + 25) + (40 * aLen + 30) + 150 ≤
    tubrPackRunStepCost r T := by
  unfold tubrPackRunStepCost
  have h2 : (160 * r + 300) * T = 160 * r * T + 300 * T := Nat.add_mul ..
  wr_omega

set_option maxHeartbeats 2400000 in
theorem tubrPackRun_meets {w : ℕ} {p : Program} {f checkDisjP markArrP copySliceP accumP : ℕ}
    (hp : p.procs[f]? = some (tubrPackRun checkDisjP markArrP copySliceP accumP))
    (hCD : Meets w p checkDisjP ((tubrCheckDisjSpec w).withCost fun x _ => 45 * (x.2.2.2 - x.2.2.1) + 30))
    (hMA : Meets w p markArrP ((tubrMarkArrSpec w).withCost fun x _ => 40 * x.1.length + 30))
    (hCS : Meets w p copySliceP ((tubrCopySliceSpec w).withCost fun x _ => 40 * (x.2.2.2.1 - x.2.2.1) + 25))
    (hAc : Meets w p accumP ((tubrAccumPrechipSpec w).withCost fun I _ => (65 * I.r + 90) * (I.hi - I.lo) + 35)) :
    Meets w p f ((tubrPackRunSpec w).withCost fun I _ =>
      tubrPackRunStepCost I.r I.T * (I.j - I.i) + 180) := by
  sep_enter I with hOk heIH hincV heiN hvmP hordP hpvP hpoffP hpeP husedP hvlP haccP hoffP hedgesP hnpP
  have hV := hOk.hV; have hedges := hOk.hedges; have hrk := hOk.hrk
  have hs_pos := hOk.hs_pos; have h2s_le := hOk.h2s_le
  have hi_le := hOk.hi_le; have hj_le := hOk.hj_le
  have hTbl := hOk.hTbl; have hPack0 := hOk.hPack
  have hM1W := hOk.hM1W; have hpPosW := hOk.hpPosW; have hd1W := hOk.hd1W
  have hjW := hOk.hjW; have hvlW := hOk.hvlW; have h2W := hOk.h2W
  have h1W : 1 < 2 ^ w := by wr_omega
  have hvM_len : I.S.vMark.length = I.S.capV := hV.len_vMark
  -- Read `numParts, pos` from `npP`, init `accLen := 0, vCnt := 0, cur := i`.
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hnppack : (npP ↦ I.numParts) * (npP + 1 ↦ I.pos) =
      spFrame ((npP ↦ I.numParts) * (npP + 1 ↦ I.pos)) := rfl
  sep_apply hnppack
  -- Pack read-only `ord, pVerts, pOff`? No, we read from them in the loop, keep them exposed.
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[eIncHP, incVP, eiNextP, vMarkP, ordP, I.i, I.j, pVertsP, pOffP, pEdgesP,
       I.s, usedP, vListP, accBufP, offP, edgesP, npP,
       q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.1,
       q.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
       0, 0],
      PackRunLoopInv I q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
        q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1
        q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.1,
      tubrPackRunStepCost I.r I.T * (I.j - q.1) + 100 * q.2.2.2.1 + 50 * q.2.2.2.2.1 + 120,
      [Assn.list eIncHP I.S.eIncHead, Assn.list incVP I.S.incV, Assn.list eiNextP I.S.eiNext,
       Assn.list vMarkP q.2.2.2.2.2.1, Assn.list ordP I.ord, Assn.list pVertsP I.pVerts,
       Assn.list pOffP I.pOff, Assn.list pEdgesP I.pEdges,
       Assn.list usedP q.2.2.2.2.2.2.1, Assn.list vListP q.2.2.2.2.2.2.2.1,
       Assn.list accBufP q.2.2.2.2.2.2.2.2.1, Assn.list offP q.2.2.2.2.2.2.2.2.2.1,
       Assn.list edgesP q.2.2.2.2.2.2.2.2.2.2.1,
       spFrame ((npP ↦ I.numParts) * (npP + 1 ↦ I.pos))]⟩ : SInv))
    (fun q => I.j - q.1)
    from (I.i, I.numParts, I.pos, 0, 0, I.S.vMark, I.used, I.vList, I.accBuf, I.off, I.edges,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨cur, numC, posC, accLen, vCnt, vmC, usedC, vlC, accC, offC, edgesC,
      idO, loO, id1O, hiO, disjO, pvO, aLenO, u1O, u2O, srcPO⟩
  · have hcur_lt : cur < I.j := hcond
    have hhi_i := hinv.hi
    have hcur_ord : cur < I.ord.length := by wr_omega
    have hid_lt : I.ord.getD cur 0 < I.M := hOk.hord_lt cur hhi_i hcur_lt
    wr_set id := I.ord.getD cur 0
    have hid_g : I.ord[cur]'hcur_ord = id := (List.getD_eq_getElem _ _ hcur_ord).symm
    have hid_poff : id < I.pOff.length := by have := hTbl.hM_poff; wr_omega
    have hid1_poff : id + 1 < I.pOff.length := by have := hTbl.hM_poff; wr_omega
    have hid_pv : id < I.pVerts.length := by have := hTbl.hM_pv; wr_omega
    wr_set lo := I.pOff.getD id 0
    wr_set hi := I.pOff.getD (id + 1) 0
    have hlo_hi : lo ≤ hi := hTbl.hpoff_mono id hid_lt
    have hhi_pPos : hi ≤ I.pPos := hTbl.hpoff_le (id + 1) (by wr_omega)
    have hhi_pe : hi ≤ I.pEdges.length := le_trans hhi_pPos hTbl.hpPos_le
    have haLen_leT : hi - lo ≤ I.T := hOk.hSliceLeT id hid_lt
    wr_set C := prechipSlice I.pEdges I.pOff id
    have hC_eq : C = (I.pEdges.drop lo).take (hi - lo) := rfl
    obtain ⟨hC_nd, hC_pre, hC_pv, _⟩ := hTbl.hpre id hid_lt
    have hC_bd : I.S.toHGraph.bd C.toFinset = I.X := hOk.hSameBd cur hhi_i hcur_lt
    have hC_sub_d : ∀ e ∈ C, e < I.d := fun e he =>
      Finset.mem_range.mp (hedges ▸ hC_pre.1 (List.mem_toFinset.mpr he))
    have hC_sub_G : ∀ e ∈ C, e ∈ I.S.toHGraph.edges := fun e he =>
      hC_pre.1 (List.mem_toFinset.mpr he)
    have hC_len : C.length = hi - lo := by
      simp only [C, prechipSlice, List.length_take, List.length_drop]; wr_omega
    have hC_ne : 0 < C.length := by
      obtain ⟨e₀, he₀⟩ := hC_pre.2.2.2.1.1
      exact List.length_pos_of_mem (List.mem_toFinset.mp he₀)
    have hlen_vm := hinv.len_vm; have hlen_u := hinv.len_used; have hlen_vl := hinv.len_vl
    have hlen_acc := hinv.len_acc; have hlen_off := hinv.len_off; have hlen_edges := hinv.len_edges
    have husedP' : usedP + usedC.length < 2 ^ w := by rw [hlen_u]; exact husedP
    have hvlP' : vListP + vlC.length < 2 ^ w := by rw [hlen_vl]; exact hvlP
    have haccP' : accBufP + accC.length < 2 ^ w := by rw [hlen_acc]; exact haccP
    have hoffP' : offP + offC.length < 2 ^ w := by rw [hlen_off]; exact hoffP
    have hedgesP' : edgesP + edgesC.length < 2 ^ w := by rw [hlen_edges]; exact hedgesP
    have hstep_z : (↑(tubrPackRunStepCost I.r I.T) : ℤ) * (↑I.j - ↑cur) =
        ↑(tubrPackRunStepCost I.r I.T) * (↑I.j - ↑(cur + 1)) + ↑(tubrPackRunStepCost I.r I.T) := by
      push_cast; ring
    -- Load `id, lo, id1, hi`.
    sep_step; rw [hid_g] at hid_1; subst hid_1
    have hlo_g : I.pOff[id]'hid_poff = lo := (List.getD_eq_getElem _ _ hid_poff).symm
    sep_step; rw [hlo_g] at hlo_1; subst hlo_1
    sep_step
    have hhi_g : I.pOff[id + 1]'hid1_poff = hi := (List.getD_eq_getElem _ _ hid1_poff).symm
    sep_step; rw [hhi_g] at hhi_1; subst hhi_1
    -- Call `checkDisjP(usedP, pEdgesP, lo, hi)`.
    have hC_lt_u : ∀ e ∈ (I.pEdges.drop lo).take (hi - lo), e < usedC.length := fun e he => by
      rw [hlen_u]; exact hC_sub_d e he
    sep_step from (usedC, I.pEdges, lo, hi)
    have hdisj_or : disj = 0 ∨ disj = 1 := by assumption
    have hdisj_iff : disj = 1 ↔ ∀ e ∈ (I.pEdges.drop lo).take (hi - lo), usedC.getD e 0 = 0 := by
      assumption
    sep_step -- if disj == 1
    · -- Branch `disj = 1`: `C` is disjoint from BOTH `edgesC.take posC` AND `accC.take accLen`!
      have hC_used0 : ∀ e ∈ C, usedC.getD e 0 = 0 := hdisj_iff.mp hcond_1
      have hC_disj_E : ∀ e ∈ C, e ∉ edgesC.take posC := fun e he hm => by
        have := hinv.used_vals e (hC_sub_d e he)
        rw [ite_eq_left hm] at this; have := hC_used0 e he; wr_omega
      have hC_disj_A : ∀ e ∈ C, e ∉ accC.take accLen := fun e he hm => by
        have := hinv.used_vals e (hC_sub_d e he)
        rw [ite_eq_right (hC_disj_E e he), ite_eq_left hm] at this; have := hC_used0 e he; wr_omega
      have htot_le_d : posC + accLen + (hi - lo) ≤ I.d := by
        have h1 := three_disjoint_len_le hinv.hPack.edges_nd hinv.acc_nd hC_nd
          hinv.acc_disj hC_disj_E hC_disj_A hinv.hPack.edges_lt hinv.acc_lt hC_sub_d
        have htkE : (edgesC.take posC).length = posC := by
          rw [List.length_take]; have := hinv.hPack.pos_le; have := hinv.hPack.len_edges; wr_omega
        have htkA : (accC.take accLen).length = accLen := by
          rw [List.length_take]; have := hinv.acc_le; have := hOk.hacc_cap; wr_omega
        rw [htkE, htkA, hC_len] at h1; exact h1
      have hpv_g : I.pVerts[id]'hid_pv = I.pVerts.getD id 0 := (List.getD_eq_getElem _ _ hid_pv).symm
      sep_step; sep_step -- peel & pv := mem[pVertsP + id]
      rw [hpv_g] at hpv; subst hpv
      sep_step; sep_step -- peel & aLen := hi - lo
      sep_step -- if pv < s
      · -- Subbranch `pv < s`: accumulate `C` into `accBuf`!
        have hC_vlt : (I.S.toHGraph.edgeVerts C.toFinset).card < I.s := by rw [← hC_pv]; exact hcond_2
        have hC_sub_GU : ∀ e ∈ (I.pEdges.drop lo).take (hi - lo), e ∈ I.S.toHGraph.edges ∧ e < usedC.length :=
          fun e he => ⟨hC_sub_G e he, hC_lt_u e he⟩
        have hvl_cap_ac : vCnt + I.r * (hi - lo) ≤ vlC.length := by
          have := hinv.vCnt_lt; have := Nat.mul_le_mul_left I.r haLen_leT; have := hOk.hvl_cap; wr_omega
        have hacc_cap_ac : accLen + (hi - lo) ≤ accC.length := by have := hOk.hacc_cap; wr_omega
        have hvl_W_ac : vCnt + I.r * (hi - lo) < 2 ^ w := by
          have := hinv.vCnt_lt; have := Nat.mul_le_mul_left I.r haLen_leT; wr_omega
        have hvl_nd_c := hinv.vl_nd; have hvl_lt_c := hinv.vl_lt; have hvm_vals_c := hinv.vm_vals
        sep_step -- peel `;;`
        sep_step from (AccumPrechipIn.mk I.S I.r vmC usedC I.pEdges lo hi vlC vCnt accC accLen)
        have hAcp : AccumPrechipPost (AccumPrechipIn.mk I.S I.r vmC usedC I.pEdges lo hi vlC vCnt accC accLen)
            vCnt_1 vMark' used' vList' accBuf' := by assumption
        obtain ⟨hAcp_le, hAcp_vle, hAcp_lvm, hAcp_lu, hAcp_lvl, hAcp_lacc, hAcp_vlp, hAcp_vlnd,
          hAcp_vlset, hAcp_vmv, hAcp_uv, hAcp_ap, hAcp_an⟩ := hAcp
        dsimp only at hAcp_le hAcp_vle hAcp_lvm hAcp_lu hAcp_lvl hAcp_lacc hAcp_vlp hAcp_vlnd
        dsimp only at hAcp_vlset hAcp_vmv hAcp_uv hAcp_ap hAcp_an
        sep_step; sep_step -- peel & accLen := accLen + aLen
        subst haccLen_1
        -- Key facts about the new accumulator `accBuf'.take (accLen + (hi - lo)) = accC.take accLen ++ C`!
        have hacc_new_eq : accBuf'.take (accLen + (hi - lo)) = accC.take accLen ++ C := by
          rw [List.take_add, hAcp_ap, hAcp_an]; rfl
        have hacc_new_nd : (accBuf'.take (accLen + (hi - lo))).Nodup := by
          rw [hacc_new_eq]
          exact List.nodup_append.mpr ⟨hinv.acc_nd, hC_nd, fun a ha b hb heq => hC_disj_A b hb (heq ▸ ha)⟩
        have hacc_new_lt : ∀ e ∈ accBuf'.take (accLen + (hi - lo)), e < I.d := fun e he => by
          rw [hacc_new_eq, List.mem_append] at he
          rcases he with h1 | h2; exact hinv.acc_lt e h1; exact hC_sub_d e h2
        have hacc_new_disj : ∀ e ∈ accBuf'.take (accLen + (hi - lo)), e ∉ edgesC.take posC := fun e he => by
          rw [hacc_new_eq, List.mem_append] at he
          rcases he with h1 | h2; exact hinv.acc_disj e h1; exact hC_disj_E e h2
        have hvl_new_set : (vList'.take vCnt_1).toFinset =
            I.S.toHGraph.edgeVerts (accBuf'.take (accLen + (hi - lo))).toFinset := by
          rw [hAcp_vlset, hinv.vl_set, hacc_new_eq, List.toFinset_append, HGraph.edgeVerts_union]; rfl
        have hvCnt_new_card : vCnt_1 = (I.S.toHGraph.edgeVerts (accBuf'.take (accLen + (hi - lo))).toFinset).card := by
          have h1 := congrArg Finset.card hvl_new_set
          rw [List.toFinset_card_of_nodup hAcp_vlnd, List.length_take,
            Nat.min_eq_left (by rw [hAcp_lvl]; wr_omega)] at h1
          exact h1
        have hvl_new_lt : ∀ v ∈ vList'.take vCnt_1, v < I.S.capV := fun v hv => by
          have hvfs := List.mem_toFinset.mpr hv
          rw [hAcp_vlset, Finset.mem_union] at hvfs
          rcases hvfs with h1 | h2
          · exact hinv.vl_lt v (List.mem_toFinset.mp h1)
          · obtain ⟨e, heC, hv_inc⟩ := HGraph.mem_edgeVerts.mp h2
            have heG := hC_sub_G e (List.mem_toFinset.mp heC)
            obtain ⟨sl, hsl, hvs⟩ := List.mem_map.mp (List.mem_toFinset.mp (show v ∈ _ from hv_inc))
            have hSLL := (hV.eSLL e (lt_of_lt_of_le (hV.mem_edges_iff.mp heG).1 hV.edgeNext_le)).1
              (hV.mem_edges_iff.mp heG).2
            rw [← hvs]; exact (hSLL.2.2.2 sl hsl).2
        have hacc_new_parts : ∃ 𝒞' : Finset (Finset ℕ), 𝒞'.Nonempty ∧
            (∀ K ∈ 𝒞', I.S.toHGraph.IsPreChip I.h I.k K ∧ I.S.toHGraph.bd K = I.X) ∧
            𝒞'.biUnion _root_.id = (accBuf'.take (accLen + (hi - lo))).toFinset := by
          obtain ⟨𝒞, h𝒞_pre, h𝒞_u⟩ := hinv.acc_parts
          refine ⟨insert C.toFinset 𝒞, Finset.insert_nonempty _ _, ?_, ?_⟩
          · intro K hK
            rw [Finset.mem_insert] at hK
            rcases hK with rfl | hK'
            · exact ⟨hC_pre, hC_bd⟩
            · exact h𝒞_pre K hK'
          · rw [Finset.biUnion_insert, _root_.id, h𝒞_u, hacc_new_eq, List.toFinset_append, Finset.union_comm]
        have hused'_vals : ∀ e < I.d, used'.getD e 0 =
            if e ∈ edgesC.take posC then 1
            else if e ∈ accBuf'.take (accLen + (hi - lo)) then 2 else 0 := fun e he => by
          rw [hAcp_uv e (by wr_omega), ← hC_eq, hinv.used_vals e he, hacc_new_eq]
          by_cases hC_e : e ∈ C
          · rw [ite_eq_left hC_e, ite_eq_right (hC_disj_E e hC_e), ite_eq_left (List.mem_append_right _ hC_e)]
          · rw [ite_eq_right hC_e]
            by_cases hE_e : e ∈ edgesC.take posC
            · rw [ite_eq_left hE_e, ite_eq_left hE_e]
            · rw [ite_eq_right hE_e, ite_eq_right hE_e]
              by_cases hA_e : e ∈ accC.take accLen
              · rw [ite_eq_left hA_e, ite_eq_left (List.mem_append_left _ hA_e)]
              · rw [ite_eq_right hA_e, ite_eq_right (fun hm => (List.mem_append.mp hm).elim hA_e hC_e)]
        sep_step -- if vCnt < s
        · -- `vCnt_1 < s`: keep accumulating!
          sep_step; sep_step -- vCnt := vCnt; cur := cur + 1
          have hcost := packRun_cost_keep_acc (accLen := accLen) (vCnt := vCnt) (vCnt' := vCnt_1)
            haLen_leT hAcp_vle
          · wr_omega
          · refine ⟨by wr_omega, by wr_omega, hinv.le_num, hinv.le_pos, hAcp_lvm,
              hAcp_lu.trans hlen_u, hAcp_lvl.trans hlen_vl, hAcp_lacc.trans hlen_acc,
              hlen_off, hlen_edges, hinv.edges_pref, hinv.hPack, by wr_omega,
              hacc_new_nd, hacc_new_lt, hacc_new_disj,
              (let ⟨𝒞', _, h1, h2⟩ := hacc_new_parts; ⟨𝒞', h1, h2⟩),
              hcond_3, hAcp_vlnd, hvl_new_lt, hvl_new_set, hAcp_vmv, hused'_vals, ?_⟩
            intro q hq1 hq2
            by_cases hq_lt : q < cur
            · rcases hinv.cov q hq1 hq_lt with h1 | h2
              · exact Or.inl h1
              · right; exact h2.trans (by rw [hacc_new_eq, List.toFinset_append]; exact Finset.subset_union_left)
            · have hq_eq : q = cur := by wr_omega
              subst hq_eq
              right
              change C.toFinset ⊆ (accBuf'.take (accLen + (hi - lo))).toFinset
              rw [hacc_new_eq, List.toFinset_append]; exact Finset.subset_union_right
        · -- `s ≤ vCnt_1`: emit `accBuf'.take (accLen + (hi - lo))` as a smallchip and reset!
          have hV_le_h : (I.S.toHGraph.edgeVerts (accBuf'.take (accLen + (hi - lo))).toFinset).card ≤ I.h := by
            rw [hacc_new_eq, List.toFinset_append, HGraph.edgeVerts_union]
            have h1 := Finset.card_union_le
              (I.S.toHGraph.edgeVerts (accC.take accLen).toFinset) (I.S.toHGraph.edgeVerts C.toFinset)
            have h2 : (I.S.toHGraph.edgeVerts (accC.take accLen).toFinset).card = vCnt := by
              rw [← hinv.vl_set, List.toFinset_card_of_nodup hinv.vl_nd, List.length_take,
                Nat.min_eq_left (by have := hinv.vCnt_lt; have := hOk.hvl_cap; wr_omega)]
            have := hinv.vCnt_lt; wr_omega
          have hAcc_small : I.S.toHGraph.IsSmallChip I.s I.h I.k (accBuf'.take (accLen + (hi - lo))).toFinset := by
            obtain ⟨𝒞', h𝒞'ne, h𝒞'pre, h𝒞'u⟩ := hacc_new_parts
            rw [← h𝒞'u]
            exact isSmallChip_of_preChip_union h𝒞'ne h𝒞'pre (by rw [h𝒞'u, ← hvCnt_new_card]; wr_omega)
              (by rw [h𝒞'u]; exact hV_le_h)
          have hacc'_len : accBuf'.length = I.accBuf.length := hAcp_lacc.trans hlen_acc
          have haccP_e : accBufP + accBuf'.length < 2 ^ w := by rw [hacc'_len]; exact haccP
          have hacc_pos_e : posC + (accLen + (hi - lo) - 0) ≤ edgesC.length := by
            have := hinv.hPack.len_edges; wr_omega
          have hacc_le_len : accLen + (hi - lo) ≤ accBuf'.length := by have := hOk.hacc_cap; wr_omega
          have hro_pack :
              Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV * Assn.list eiNextP I.S.eiNext *
              Assn.list ordP I.ord * Assn.list pVertsP I.pVerts * Assn.list pOffP I.pOff *
              Assn.list pEdgesP I.pEdges =
              spFrame (Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV * Assn.list eiNextP I.S.eiNext *
                Assn.list ordP I.ord * Assn.list pVertsP I.pVerts * Assn.list pOffP I.pOff *
                Assn.list pEdgesP I.pEdges) := rfl
          sep_apply hro_pack
          sep_step -- peel `;;`
          sep_step from (accBuf', edgesC, 0, accLen + (hi - lo), posC)
          have hpos_eq : pos = posC + (accLen + (hi - lo)) := by simpa using hpos
          subst hpos_eq
          have hdst'_len : dst'.length = edgesC.length := by assumption
          have hdst'_pref : dst'.take posC = edgesC.take posC := by assumption
          have hdst'_cop : (dst'.drop posC).take (accLen + (hi - lo) - 0) = (accBuf'.drop 0).take (accLen + (hi - lo) - 0) := by
            assumption
          -- Mark `used'[accBuf'[0 .. accLen']] := 1`.
          have hacc_sp : Assn.list accBufP accBuf' =
              Assn.list accBufP (accBuf'.take (accLen + (hi - lo))) *
              Assn.list (accBufP + (accLen + (hi - lo))) (accBuf'.drop (accLen + (hi - lo))) := by
            conv_lhs => rw [← List.take_append_drop (accLen + (hi - lo)) accBuf']
            rw [Assn.list_append, List.length_take, Nat.min_eq_left hacc_le_len]
          sep_apply hacc_sp
          have hacc_tk_len : (accBuf'.take (accLen + (hi - lo))).length = accLen + (hi - lo) := by
            rw [List.length_take, Nat.min_eq_left hacc_le_len]
          have haccP_tk : accBufP + (accBuf'.take (accLen + (hi - lo))).length < 2 ^ w := by
            rw [hacc_tk_len]; wr_omega
          have hused'_len : used'.length = I.d := hAcp_lu.trans hlen_u
          have husedP_e : usedP + used'.length < 2 ^ w := by rw [hused'_len]; exact husedP
          have hacc_lt_u' : ∀ e ∈ accBuf'.take (accLen + (hi - lo)), e < used'.length := fun e he => by
            rw [hused'_len]; exact hacc_new_lt e he
          have hacc_tk_W : (accBuf'.take (accLen + (hi - lo))).length + 1 < 2 ^ w := by
            rw [hacc_tk_len]; wr_omega
          sep_step -- peel `;;`
          sep_step from (accBuf'.take (accLen + (hi - lo)), used', 1)
          have hmark_len : mark'.length = used'.length := by assumption
          have hmark_vals : ∀ y < used'.length, mark'.getD y 0 =
              if y ∈ accBuf'.take (accLen + (hi - lo)) then 1 else used'.getD y 0 := by assumption
          sep_apply hacc_sp.symm
          -- `numParts := numParts + 1; mem[offP + numParts] := pos`
          have hnum1_lt_off : numC + 1 < offC.length := by
            have := hinv.hPack.num_le; have := hOk.hoff_cap; wr_omega
          sep_step; sep_step -- peel & numParts := numParts + 1
          sep_step; sep_step -- peel & mem[offP + numParts] := pos
          -- Clear `vMark'` on `vList'.take vCnt_1`!
          have hvl'_len : vList'.length = I.vList.length := hAcp_lvl.trans hlen_vl
          have hvCnt1_le_vl : vCnt_1 ≤ vList'.length := by rw [hvl'_len]; wr_omega
          have hvl_sp : Assn.list vListP vList' =
              Assn.list vListP (vList'.take vCnt_1) * Assn.list (vListP + vCnt_1) (vList'.drop vCnt_1) := by
            conv_lhs => rw [← List.take_append_drop vCnt_1 vList']
            rw [Assn.list_append, List.length_take, Nat.min_eq_left hvCnt1_le_vl]
          sep_apply hvl_sp
          have hvl_tk_len : (vList'.take vCnt_1).length = vCnt_1 := by
            rw [List.length_take, Nat.min_eq_left hvCnt1_le_vl]
          have hvlP_tk : vListP + (vList'.take vCnt_1).length < 2 ^ w := by
            rw [hvl_tk_len]; wr_omega
          have hvmP_e : vMarkP + vMark'.length < 2 ^ w := by rw [hAcp_lvm]; exact hvmP
          have hvl_lt_vm' : ∀ v ∈ vList'.take vCnt_1, v < vMark'.length := fun v hv => by
            rw [hAcp_lvm]; exact hvl_new_lt v hv
          have hvl_tk_W : (vList'.take vCnt_1).length + 1 < 2 ^ w := by
            have := hinv.vCnt_lt; have := Nat.mul_le_mul_left I.r haLen_leT
            rw [hvl_tk_len]; wr_omega
          sep_step -- peel `;;`
          sep_step from (vList'.take vCnt_1, vMark', 0)
          have hvm2_len : mark'_1.length = vMark'.length := by assumption
          have hvm2_vals : ∀ y < vMark'.length, mark'_1.getD y 0 =
              if y ∈ vList'.take vCnt_1 then 0 else vMark'.getD y 0 := by assumption
          sep_apply hvl_sp.symm
          sep_apply hro_pack.symm
          sep_step; sep_step -- peel & accLen := 0
          sep_step; sep_step -- vCnt := 0; cur := cur + 1
          · have hcost := packRun_cost_emit_acc (accLen := accLen) (vCnt := vCnt) (vCnt' := vCnt_1)
              haLen_leT hAcp_vle
            rw [hacc_tk_len, hvl_tk_len]
            clear hacc_new_parts hAcc_small hinv hTbl hPack0 hOk
              hCD hMA hCS hAc hp hmark_vals hvm2_vals hused'_vals hvl_new_set hvl_new_lt hacc_new_nd
              hacc_new_lt hacc_new_disj hC_pre hC_bd hC_sub_d hC_sub_G hC_sub_GU hC_used0 hC_disj_E hC_disj_A
              hC_lt_u hdisj_iff hvl_nd_c hvl_lt_c hvm_vals_c hAcp_vlp hAcp_vlnd hAcp_vlset hAcp_vmv hAcp_uv
              hAcp_ap hAcp_an hdst'_pref hdst'_cop hacc_lt_u' hvl_lt_vm' hacc_new_eq hC_nd hC_eq hro_pack
              hacc_sp hvl_sp hnppack hV hedges hrk
            wr_omega
          · have hPack_new_and := packCsr_append hinv.hPack (C := accBuf'.take (accLen + (hi - lo)))
              (edges' := dst') (used' := usedEmitOf dst' (posC + (accLen + (hi - lo))) I.d)
              (by rw [hacc_tk_len]; wr_omega) hacc_new_nd hacc_new_lt hacc_new_disj hAcc_small
              (by have := hinv.hPack.num_le; have := hOk.hoff_cap; wr_omega)
              hdst'_len hdst'_pref (by simpa [hacc_tk_len] using hdst'_cop)
              (usedEmitOf_length _ _ _)
              (fun e he => by
                rw [usedEmitOf_getD he, usedEmitOf_getD he]
                have htk : dst'.take (posC + (accLen + (hi - lo))) =
                    edgesC.take posC ++ accBuf'.take (accLen + (hi - lo)) := by
                  rw [List.take_add, hdst'_pref]; exact congrArg (edgesC.take posC ++ ·) (by simpa using hdst'_cop)
                rw [htk]
                by_cases hm : e ∈ accBuf'.take (accLen + (hi - lo))
                · rw [ite_eq_left hm, ite_eq_left (List.mem_append_right _ hm)]
                · rw [ite_eq_right hm]
                  by_cases hmE : e ∈ edgesC.take posC
                  · rw [ite_eq_left hmE, ite_eq_left (List.mem_append_left _ hmE)]
                  · rw [ite_eq_right hmE, ite_eq_right (fun h => (List.mem_append.mp h).elim hmE hm)])
            obtain ⟨hPack_new, htk_new, _, _⟩ := hPack_new_and
            rw [hacc_tk_len] at hPack_new htk_new
            refine ⟨by wr_omega, by wr_omega, by have := hinv.le_num; wr_omega, by have := hinv.le_pos; wr_omega,
              hvm2_len.trans hAcp_lvm, hmark_len.trans hused'_len,
              hvl'_len, hacc'_len, by rw [List.length_set, hlen_off], hdst'_len.trans hlen_edges,
              by have h1 : dst'.take I.pos = (dst'.take posC).take I.pos := by
                   rw [List.take_take, Nat.min_eq_left hinv.le_pos]
                 rw [h1, hdst'_pref, List.take_take, Nat.min_eq_left hinv.le_pos, hinv.edges_pref],
              hPack_new, by wr_omega, List.nodup_nil, by simp, by simp, ⟨∅, by simp, by simp⟩,
              hs_pos, List.nodup_nil, by simp, by simp, ?_, ?_, ?_⟩
            · intro v hv
              rw [List.take_zero, ite_eq_right (by simp), hvm2_vals v (by wr_omega)]
              by_cases hm : v ∈ vList'.take vCnt_1
              · exact ite_eq_left hm
              · rw [ite_eq_right hm, hAcp_vmv v hv, ite_eq_right hm]
            · intro e he
              rw [List.take_zero, hmark_vals e (by wr_omega), hused'_vals e he, htk_new]
              by_cases hA : e ∈ accBuf'.take (accLen + (hi - lo))
              · rw [ite_eq_left hA, ite_eq_left (List.mem_append_right _ hA)]
              · rw [ite_eq_right hA]
                by_cases hE : e ∈ edgesC.take posC
                · rw [ite_eq_left hE, ite_eq_left (List.mem_append_left _ hE)]
                · rw [ite_eq_right hE, ite_eq_right hA, ite_eq_right (fun h => (List.mem_append.mp h).elim hE hA),
                    ite_eq_right (by simp)]
            · intro q hq1 hq2
              left
              by_cases hq_lt : q < cur
              · rcases hinv.cov q hq1 hq_lt with ⟨x, hx⟩ | hsub
                · obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
                  exact ⟨x, Finset.mem_inter.mpr ⟨hx1, List.mem_toFinset.mpr
                    (by rw [htk_new]; exact List.mem_append_left _ (List.mem_toFinset.mp hx2))⟩⟩
                · obtain ⟨_, hq_pre, _, _⟩ := hTbl.hpre (I.ord.getD q 0) (hOk.hord_lt q hq1 (by wr_omega))
                  obtain ⟨x, hx⟩ := hq_pre.2.2.2.1.1
                  have hx_acc : x ∈ accBuf'.take (accLen + (hi - lo)) := by
                    rw [hacc_new_eq]; exact List.mem_append_left _ (List.mem_toFinset.mp (hsub hx))
                  exact ⟨x, Finset.mem_inter.mpr ⟨hx, List.mem_toFinset.mpr
                    (by rw [htk_new]; exact List.mem_append_right _ hx_acc)⟩⟩
              · have hq_eq : q = cur := by wr_omega
                subst hq_eq
                obtain ⟨x, hx⟩ := hC_pre.2.2.2.1.1
                have hx_acc : x ∈ accBuf'.take (accLen + (hi - lo)) := by
                  rw [hacc_new_eq]; exact List.mem_append_right _ (List.mem_toFinset.mp hx)
                exact ⟨x, Finset.mem_inter.mpr ⟨hx, List.mem_toFinset.mpr
                  (by rw [htk_new]; exact List.mem_append_right _ hx_acc)⟩⟩
      · -- Subbranch `s ≤ pv`: emit `C` directly as a smallchip!
        have hC_small : I.S.toHGraph.IsSmallChip I.s I.h I.k C.toFinset :=
          isSmallChip_of_preChip_ge hC_pre (by rw [← hC_pv]; wr_omega)
        have hpos_c_le : posC + (hi - lo) ≤ edgesC.length := by have := hinv.hPack.len_edges; wr_omega
        have hro_pack2 :
            Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV * Assn.list eiNextP I.S.eiNext *
            Assn.list vMarkP vmC * Assn.list ordP I.ord * Assn.list pVertsP I.pVerts *
            Assn.list pOffP I.pOff * Assn.list vListP vlC * Assn.list accBufP accC =
            spFrame (Assn.list eIncHP I.S.eIncHead * Assn.list incVP I.S.incV * Assn.list eiNextP I.S.eiNext *
              Assn.list vMarkP vmC * Assn.list ordP I.ord * Assn.list pVertsP I.pVerts *
              Assn.list pOffP I.pOff * Assn.list vListP vlC * Assn.list accBufP accC) := rfl
        sep_apply hro_pack2
        sep_step -- peel `;;`
        sep_step from (I.pEdges, edgesC, lo, hi, posC)
        have hpos_eq : pos = posC + (hi - lo) := hpos
        subst hpos_eq
        have hdst'_len : dst'.length = edgesC.length := by assumption
        have hdst'_pref : dst'.take posC = edgesC.take posC := by assumption
        have hdst'_cop : (dst'.drop posC).take (hi - lo) = (I.pEdges.drop lo).take (hi - lo) := by assumption
        sep_step; sep_step -- peel & srcP := pEdgesP + lo
        -- Split `pEdges` around `[lo, hi)` for `markArrP`.
        have hpe_sp := assn_list_slice3 pEdgesP (xs := I.pEdges) (lo := lo) (hi := hi) hlo_hi hhi_pe
        sep_apply hpe_sp
        have hC_lt_uC : ∀ e ∈ (I.pEdges.drop lo).take (hi - lo), e < usedC.length := hC_lt_u
        have hpe_tk_bd : pEdgesP + lo + ((I.pEdges.drop lo).take (hi - lo)).length < 2 ^ w := by
          rw [← hC_eq, hC_len]; wr_omega
        have hpe_tk_W : ((I.pEdges.drop lo).take (hi - lo)).length + 1 < 2 ^ w := by
          rw [← hC_eq, hC_len]; wr_omega
        have hslice_len : hi - lo = ((I.pEdges.drop lo).take (hi - lo)).length := by
          rw [← hC_eq, hC_len]
        sep_step -- peel `;;`
        sep_step from ((I.pEdges.drop lo).take (hi - lo), usedC, 1)
        have hmark_len : mark'.length = usedC.length := by assumption
        have hmark_vals : ∀ y < usedC.length, mark'.getD y 0 =
            if y ∈ (I.pEdges.drop lo).take (hi - lo) then 1 else usedC.getD y 0 := by assumption
        sep_apply hpe_sp.symm
        have hnum1_lt_off : numC + 1 < offC.length := by
          have := hinv.hPack.num_le; have := hOk.hoff_cap; wr_omega
        sep_step; sep_step -- peel & numParts := numParts + 1
        sep_step -- mem[offP + numParts] := pos
        sep_apply hro_pack2.symm
        sep_step -- cur := cur + 1
        · have hcost := packRun_cost_direct (r := I.r) (T := I.T) haLen_leT
          rw [← hC_eq, hC_len]
          clear hinv hTbl hPack0 hOk hCD hMA hCS hAc hp
            hmark_vals hC_small hC_pre hC_bd hC_sub_d hC_sub_G hC_used0 hC_disj_E hC_disj_A
            hC_lt_u hC_lt_uC hdisj_iff hdst'_pref hdst'_cop hC_nd hC_eq hpe_sp hro_pack2 hnppack hV hedges hrk
          wr_omega
        · have hPack_new_and := packCsr_append hinv.hPack (C := C)
            (edges' := dst') (used' := usedEmitOf dst' (posC + (hi - lo)) I.d)
            hC_ne hC_nd hC_sub_d hC_disj_E hC_small
            (by have := hinv.hPack.num_le; have := hOk.hoff_cap; wr_omega)
            hdst'_len hdst'_pref (by rw [hC_len]; exact hdst'_cop)
            (usedEmitOf_length _ _ _)
            (fun e he => by
              rw [usedEmitOf_getD he, usedEmitOf_getD he]
              have htk : dst'.take (posC + (hi - lo)) = edgesC.take posC ++ C := by
                rw [List.take_add, hdst'_pref]; exact congrArg (edgesC.take posC ++ ·) hdst'_cop
              rw [htk]
              by_cases hm : e ∈ C
              · rw [ite_eq_left hm, ite_eq_left (List.mem_append_right _ hm)]
              · rw [ite_eq_right hm]
                by_cases hmE : e ∈ edgesC.take posC
                · rw [ite_eq_left hmE, ite_eq_left (List.mem_append_left _ hmE)]
                · rw [ite_eq_right hmE, ite_eq_right (fun h => (List.mem_append.mp h).elim hmE hm)])
          obtain ⟨hPack_new, htk_new, _, _⟩ := hPack_new_and
          rw [hC_len] at hPack_new htk_new
          refine ⟨by wr_omega, by wr_omega, by have := hinv.le_num; wr_omega, by have := hinv.le_pos; wr_omega,
            hlen_vm, hmark_len.trans hlen_u, hlen_vl, hlen_acc,
            by rw [List.length_set, hlen_off], hdst'_len.trans hlen_edges,
            by have h1 : dst'.take I.pos = (dst'.take posC).take I.pos := by
                 rw [List.take_take, Nat.min_eq_left hinv.le_pos]
               rw [h1, hdst'_pref, List.take_take, Nat.min_eq_left hinv.le_pos, hinv.edges_pref],
            hPack_new, by wr_omega, hinv.acc_nd, hinv.acc_lt, ?_, hinv.acc_parts,
            hinv.vCnt_lt, hinv.vl_nd, hinv.vl_lt, hinv.vl_set, hinv.vm_vals, ?_, ?_⟩
          · intro e he
            rw [htk_new, List.mem_append]
            rintro (h1 | h2)
            · exact hinv.acc_disj e he h1
            · exact hC_disj_A e h2 he
          · intro e he
            rw [hmark_vals e (by wr_omega), ← hC_eq, hinv.used_vals e he, htk_new]
            by_cases hCe : e ∈ C
            · rw [ite_eq_left hCe, ite_eq_left (List.mem_append_right _ hCe)]
            · rw [ite_eq_right hCe]
              by_cases hEe : e ∈ edgesC.take posC
              · rw [ite_eq_left hEe, ite_eq_left (List.mem_append_left _ hEe)]
              · rw [ite_eq_right hEe, ite_eq_right (fun h => (List.mem_append.mp h).elim hEe hCe)]
          · intro q hq1 hq2
            by_cases hq_lt : q < cur
            · rcases hinv.cov q hq1 hq_lt with ⟨x, hx⟩ | hsub
              · left
                obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
                exact ⟨x, Finset.mem_inter.mpr ⟨hx1, List.mem_toFinset.mpr
                  (by rw [htk_new]; exact List.mem_append_left _ (List.mem_toFinset.mp hx2))⟩⟩
              · exact Or.inr hsub
            · have hq_eq : q = cur := by wr_omega
              subst hq_eq
              left
              obtain ⟨x, hx⟩ := hC_pre.2.2.2.1.1
              exact ⟨x, Finset.mem_inter.mpr ⟨hx, List.mem_toFinset.mpr
                (by rw [htk_new]; exact List.mem_append_right _ (List.mem_toFinset.mp hx))⟩⟩
    · -- Branch `disj ≠ 1`: `∃ e ∈ C, usedC[e] ≠ 0`, so `C` either meets `edgesC.take posC` or `C ⊆ accC.take accLen`!
      have hC_cov : (C.toFinset ∩ (edgesC.take posC).toFinset).Nonempty ∨
          C.toFinset ⊆ (accC.take accLen).toFinset := by
        have hex : ∃ e ∈ C, usedC.getD e 0 ≠ 0 := by
          by_contra hall; push Not at hall; exact hcond_1 (hdisj_iff.mpr hall)
        obtain ⟨e, heC, heU⟩ := hex
        have hv := hinv.used_vals e (hC_sub_d e heC)
        by_cases hE : e ∈ edgesC.take posC
        · exact Or.inl ⟨e, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr heC, List.mem_toFinset.mpr hE⟩⟩
        · right
          rw [ite_eq_right hE] at hv
          have hA : e ∈ accC.take accLen := by
            by_contra hnotA; rw [ite_eq_right hnotA] at hv; exact heU hv
          obtain ⟨𝒞, h𝒞_pre, h𝒞_u⟩ := hinv.acc_parts
          have heU_fs : e ∈ 𝒞.biUnion _root_.id := by rw [h𝒞_u]; exact List.mem_toFinset.mpr hA
          obtain ⟨K', hK'𝒞, heK'⟩ := Finset.mem_biUnion.mp heU_fs
          obtain ⟨hK'_pre, hK'_bd⟩ := h𝒞_pre K' hK'𝒞
          rcases isInternallyConnected_eq_or_disjoint_of_bd_eq hC_pre.1 hK'_pre.1
              hC_pre.2.2.2.1 hK'_pre.2.2.2.1 (hC_bd.trans hK'_bd.symm) with heq | hdisj
          · rw [heq, ← h𝒞_u]; exact Finset.subset_biUnion_of_mem _root_.id hK'𝒞
          · exact (Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr heC) heK').elim
      sep_step; sep_step -- nop; cur := cur + 1
      have hcost_ge : 45 * (hi - lo) + 30 + 80 ≤ tubrPackRunStepCost I.r I.T := by
        have := packRun_cost_direct (r := I.r) (T := I.T) haLen_leT; wr_omega
      · wr_omega
      · refine ⟨by wr_omega, by wr_omega, hinv.le_num, hinv.le_pos, hlen_vm, hlen_u, hlen_vl, hlen_acc,
          hlen_off, hlen_edges, hinv.edges_pref, hinv.hPack, hinv.acc_le, hinv.acc_nd, hinv.acc_lt,
          hinv.acc_disj, hinv.acc_parts, hinv.vCnt_lt, hinv.vl_nd, hinv.vl_lt, hinv.vl_set,
          hinv.vm_vals, hinv.used_vals, ?_⟩
        intro q hq1 hq2
        by_cases hq_lt : q < cur
        · exact hinv.cov q hq1 hq_lt
        · have hq_eq : q = cur := by wr_omega
          subst hq_eq; exact hC_cov
  · -- Loop exit (`cur = I.j`): clear leftover `accC.take accLen` in `usedC` and `vlC.take vCnt` in `vmC`!
    have hcur_eq : cur = I.j := by have := hinv.hj; wr_omega
    subst hcur_eq
    sep_apply hnppack.symm
    have hacc_le_len : accLen ≤ accC.length := by rw [hinv.len_acc]; have := hinv.acc_le; have := hOk.hacc_cap; wr_omega
    have hacc_sp : Assn.list accBufP accC =
        Assn.list accBufP (accC.take accLen) * Assn.list (accBufP + accLen) (accC.drop accLen) := by
      conv_lhs => rw [← List.take_append_drop accLen accC]
      rw [Assn.list_append, List.length_take, Nat.min_eq_left hacc_le_len]
    sep_apply hacc_sp
    have hacc_tk_len : (accC.take accLen).length = accLen := by
      rw [List.length_take, Nat.min_eq_left hacc_le_len]
    have haccP_tk : accBufP + (accC.take accLen).length < 2 ^ w := by
      rw [hacc_tk_len]; have := hinv.len_acc; wr_omega
    have husedP_e : usedP + usedC.length < 2 ^ w := by rw [hinv.len_used]; exact husedP
    have hacc_lt_u : ∀ e ∈ accC.take accLen, e < usedC.length := fun e he => by
      rw [hinv.len_used]; exact hinv.acc_lt e he
    have hacc_tk_W : (accC.take accLen).length + 1 < 2 ^ w := by
      rw [hacc_tk_len]; have := hinv.acc_le; wr_omega
    sep_step from (accC.take accLen, usedC, 0)
    have hu3_len : mark'.length = usedC.length := by assumption
    have hu3_vals : ∀ y < usedC.length, mark'.getD y 0 =
        if y ∈ accC.take accLen then 0 else usedC.getD y 0 := by assumption
    sep_apply hacc_sp.symm
    -- Clear `vmC` on `vlC.take vCnt`.
    have hvCnt_le_vl : vCnt ≤ vlC.length := by
      rw [hinv.len_vl]; have := hinv.vCnt_lt; have := hOk.hvl_cap; wr_omega
    have hvl_sp : Assn.list vListP vlC =
        Assn.list vListP (vlC.take vCnt) * Assn.list (vListP + vCnt) (vlC.drop vCnt) := by
      conv_lhs => rw [← List.take_append_drop vCnt vlC]
      rw [Assn.list_append, List.length_take, Nat.min_eq_left hvCnt_le_vl]
    sep_apply hvl_sp
    have hvl_tk_len : (vlC.take vCnt).length = vCnt := by
      rw [List.length_take, Nat.min_eq_left hvCnt_le_vl]
    have hvlP_tk : vListP + (vlC.take vCnt).length < 2 ^ w := by
      rw [hvl_tk_len]; have := hinv.len_vl; wr_omega
    have hvmP_e : vMarkP + vmC.length < 2 ^ w := by rw [hinv.len_vm]; exact hvmP
    have hvl_lt_vm : ∀ v ∈ vlC.take vCnt, v < vmC.length := fun v hv => by
      rw [hinv.len_vm]; exact hinv.vl_lt v hv
    have hvl_tk_W : (vlC.take vCnt).length + 1 < 2 ^ w := by
      rw [hvl_tk_len]; have := hinv.vCnt_lt; wr_omega
    sep_step from (vlC.take vCnt, vmC, 0)
    have hvm3_len : mark'_1.length = vmC.length := by assumption
    have hvm3_vals : ∀ y < vmC.length, mark'_1.getD y 0 =
        if y ∈ vlC.take vCnt then 0 else vmC.getD y 0 := by assumption
    sep_apply hvl_sp.symm
    have hvm3_eq : mark'_1 = I.S.vMark := by
      apply List.ext_getElem (by rw [hvm3_len, hinv.len_vm, hvM_len])
      intro y h1 h2
      have h0 : mark'_1.getD y 0 = 0 := by
        rw [hvm3_vals y (by wr_omega)]
        by_cases hm : y ∈ vlC.take vCnt
        · exact ite_eq_left hm
        · rw [ite_eq_right hm, hinv.vm_vals y (by wr_omega), ite_eq_right hm]
      have hS0 : I.S.vMark.getD y 0 = 0 := by
        rw [hV.vMark_zero, List.getD_replicate]; exact by wr_omega
      rw [← List.getD_eq_getElem mark'_1 0 h1, ← List.getD_eq_getElem I.S.vMark 0 h2, h0, hS0]
    rw [hvm3_eq]
    sep_step; sep_step -- mem[npP] := numParts; mem[npP + 1] := pos
    have hPack_final : PackCsrInv I.S.toHGraph I.s I.h I.k I.d offC edgesC mark' numC posC := by
      refine ⟨hinv.hPack.num_le, hinv.hPack.pos_le, hinv.hPack.len_off, hinv.hPack.len_edges,
        hu3_len.trans hinv.len_used, hinv.hPack.off_0, hinv.hPack.off_num, hinv.hPack.off_strict,
        hinv.hPack.off_le, hinv.hPack.edges_nd, hinv.hPack.edges_lt, ?_, hinv.hPack.parts_ok⟩
      intro e he
      rw [hu3_vals e (by rw [hinv.len_used]; exact he), hinv.used_vals e he]
      by_cases hA : e ∈ accC.take accLen
      · rw [ite_eq_left hA, ite_eq_right (hinv.acc_disj e hA)]
      · rw [ite_eq_right hA]
        by_cases hE : e ∈ edgesC.take posC
        · rw [ite_eq_left hE, ite_eq_left hE]
        · rw [ite_eq_right hE, ite_eq_right hA, ite_eq_right hE]
    have hacc_card_lt : (I.S.toHGraph.edgeVerts (accC.take accLen).toFinset).card < I.s := by
      rw [← hinv.vl_set, List.toFinset_card_of_nodup hinv.vl_nd, hvl_tk_len]
      exact hinv.vCnt_lt
    have hPost : PackRunPost I numC posC mark' vlC accC offC edgesC :=
      ⟨hinv.le_num, hinv.le_pos, hu3_len.trans hinv.len_used, hinv.len_vl, hinv.len_acc,
       hinv.len_off, hinv.len_edges, hinv.edges_pref, hPack_final,
       ⟨(accC.take accLen).toFinset, hacc_card_lt, hinv.cov⟩⟩
    sep_run
  · -- Initial `PackRunLoopInv`: `cur = I.i, accLen = 0, vCnt = 0`.
    have hPack_emit0 : PackCsrInv I.S.toHGraph I.s I.h I.k I.d I.off I.edges
        (usedEmitOf I.edges I.pos I.d) I.numParts I.pos :=
      ⟨hPack0.num_le, hPack0.pos_le, hPack0.len_off, hPack0.len_edges, usedEmitOf_length _ _ _,
       hPack0.off_0, hPack0.off_num, hPack0.off_strict, hPack0.off_le,
       hPack0.edges_nd, hPack0.edges_lt, fun e he => usedEmitOf_getD he, hPack0.parts_ok⟩
    refine ⟨le_refl I.i, hi_le, le_refl _, le_refl _, hvM_len, hPack0.len_used, rfl, rfl, rfl, rfl,
      rfl, hPack_emit0, by have := hPack0.pos_le; wr_omega, List.nodup_nil, by simp, by simp,
      ⟨∅, by simp, by simp⟩, hs_pos, List.nodup_nil, by simp, by simp, ?_, ?_, fun _ h1 h2 => by wr_omega⟩
    · intro v hv
      rw [List.take_zero, ite_eq_right (by simp), hV.vMark_zero, List.getD_replicate]; exact hv
    · intro e he
      rw [List.take_zero, hPack0.used_vals e he]
      by_cases hE : e ∈ I.edges.take I.pos
      · rw [ite_eq_left hE, ite_eq_left hE]
      · rw [ite_eq_right hE, ite_eq_right hE, ite_eq_right (by simp)]

/-! ## Procedure 6: `tubrSmallPack` -/

/-- Sort all `M` enumerated prechips by canonical boundary key via `tubrRadixSort`,
group into equal-boundary runs via `tubrScanRunEnd`, greedily pack a maximal pairwise-disjoint
family of `(s, h, k)`-smallchips via `tubrPackRun`, and restore `used` to all zeros.
Returns `numParts` (and stores `[numParts, pos]` at `npP`). -/
wram_def tubrSmallPack (radixSortP scanRunP packRunP markArrP : ℕ)
    (hgDescP, M, k, nV, s, keysP, pVertsP, pOffP, pEdgesP,
     ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP) {
  eIncHP := mem[hgDescP + 6]
  incVP := mem[hgDescP + 8]
  eiNextP := mem[hgDescP + 12]
  vMarkP := mem[hgDescP + 3]
  mem[offP] := 0
  mem[npP] := 0
  mem[npP + 1] := 0
  if 0 < M {
    nBkt := nV + 1
    u0 := radixSortP(keysP, ordP, tmpP, cntP, M, k, nBkt)
    i := 0
    while i < M {
      j := scanRunP(keysP, ordP, M, k, i)
      u1 := packRunP(eIncHP, incVP, eiNextP, vMarkP, ordP, i, j, pVertsP, pOffP, pEdgesP,
        s, usedP, vListP, accBufP, offP, edgesP, npP)
      i := j
    }
  }
  numParts := mem[npP]
  pos := mem[npP + 1]
  u2 := markArrP(edgesP, pos, usedP, 0)
  return numParts
}

/-- Cost bound of `tubrSmallPack`. -/
def tubrSmallPackCost (M k nV d r T : ℕ) : ℕ :=
  (150 * M + 90 * (nV + 1) + 240) * (k + 1) +
  (tubrPackRunStepCost r T + 90 * k + 400) * M + 40 * d + 400

/-- Input bundle for `tubrSmallPackSpec`. -/
structure SmallPackIn where
  L : HGLayout
  S : HGState
  d : ℕ
  s : ℕ
  h : ℕ
  k : ℕ
  r : ℕ
  T : ℕ
  nV : ℕ
  M : ℕ
  pPos : ℕ
  keys : List ℕ
  pVerts : List ℕ
  pOff : List ℕ
  pEdges : List ℕ
  ord : List ℕ
  tmp : List ℕ
  cnt : List ℕ
  used : List ℕ
  vList : List ℕ
  accBuf : List ℕ
  off : List ℕ
  edges : List ℕ

/-- Preconditions for `tubrSmallPackSpec`. -/
structure SmallPackIn.Ok (w : ℕ) (I : SmallPackIn) : Prop where
  hV : I.S.Valid
  hedges : I.S.toHGraph.edges = Finset.range I.d
  hrk : I.S.toHGraph.rank ≤ I.r
  hVcap : I.S.capV ≤ I.nV
  hs_pos : 1 ≤ I.s
  h2s_le : 2 * I.s ≤ I.h
  hTbl : PrechipTableInv I.S.toHGraph I.h I.k I.nV I.keys I.pVerts I.pOff I.pEdges I.M I.pPos
  hComplete : ∀ C, I.S.toHGraph.IsPreChip I.h I.k C →
    ∃ j < I.M, (prechipSlice I.pEdges I.pOff j).toFinset = C
  hSliceLeT : ∀ id < I.M, I.pOff.getD (id + 1) 0 - I.pOff.getD id 0 ≤ I.T
  hord_len : I.M ≤ I.ord.length
  htmp_len : I.M ≤ I.tmp.length
  hcnt_len : I.cnt.length = I.nV + 1
  hused_zero : I.used = List.replicate I.d 0
  hvl_cap : I.s + I.r * I.T ≤ I.vList.length
  hacc_cap : I.d ≤ I.accBuf.length
  hoff_cap : I.d + 1 ≤ I.off.length
  hedges_cap : I.d ≤ I.edges.length
  hdescP : I.L.descP + 13 < 2 ^ w
  heIHP : I.L.eIncHeadP + I.S.capE < 2 ^ w
  hincVP : I.L.incVP + I.S.capI < 2 ^ w
  heiNP : I.L.eiNextP + I.S.capI < 2 ^ w
  hvMP : I.L.vMarkP + I.S.capV < 2 ^ w
  hM1W : I.M + 1 < 2 ^ w
  hk1W : I.k + 1 < 2 ^ w
  hMkW : I.M * I.k < 2 ^ w
  hnV1W : I.nV + 1 < 2 ^ w
  hpPosW : I.pPos < 2 ^ w
  hd1W : I.d + 1 < 2 ^ w
  hvlW : I.s + I.r * I.T < 2 ^ w
  h2W : 2 < 2 ^ w

/-- Postcondition of `tubrSmallPackSpec`: CSR `(off', edges', numParts, pos)` of a **maximal**
pairwise-disjoint family of `(s, h, k)`-smallchips, with `used` restored to all zeros. -/
structure SmallPackPost (I : SmallPackIn) (numParts pos : ℕ)
    (ord' tmp' cnt' vList' accBuf' off' edges' : List ℕ) : Prop where
  len_ord : ord'.length = I.ord.length
  len_tmp : tmp'.length = I.tmp.length
  len_cnt : cnt'.length = I.cnt.length
  len_vl : vList'.length = I.vList.length
  len_acc : accBuf'.length = I.accBuf.length
  len_off : off'.length = I.off.length
  len_edges : edges'.length = I.edges.length
  hPack : PackCsrInv I.S.toHGraph I.s I.h I.k I.d off' edges'
    (usedEmitOf edges' pos I.d) numParts pos
  maximal : ∀ D, I.S.toHGraph.IsSmallChip I.s I.h I.k D →
    (D ∩ (edges'.take pos).toFinset).Nonempty

/-- Specification of `tubrSmallPack`. -/
def tubrSmallPackSpec (w : ℕ) : Spec SmallPackIn where
  pre := fun I args => ⨆ (keysP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ)
      (ordP : ℕ) (tmpP : ℕ) (cntP : ℕ) (usedP : ℕ) (vListP : ℕ)
      (accBufP : ℕ) (offP : ℕ) (edgesP : ℕ) (npP : ℕ) (n0 : ℕ) (n1 : ℕ),
    ⌜args = [I.L.descP, I.M, I.k, I.nV, I.s, keysP, pVertsP, pOffP, pEdgesP,
        ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP] ∧
      I.Ok w ∧
      keysP + I.keys.length < 2 ^ w ∧ pVertsP + I.pVerts.length < 2 ^ w ∧
      pOffP + I.pOff.length < 2 ^ w ∧ pEdgesP + I.pEdges.length < 2 ^ w ∧
      ordP + I.ord.length < 2 ^ w ∧ tmpP + I.tmp.length < 2 ^ w ∧
      cntP + (I.nV + 1) < 2 ^ w ∧ usedP + I.d < 2 ^ w ∧
      vListP + I.vList.length < 2 ^ w ∧ accBufP + I.accBuf.length < 2 ^ w ∧
      offP + I.off.length < 2 ^ w ∧ edgesP + I.edges.length < 2 ^ w ∧
      npP + 2 < 2 ^ w⌝ *
    hgAssn I.L I.S * Assn.list keysP I.keys * Assn.list pVertsP I.pVerts *
    Assn.list pOffP I.pOff * Assn.list pEdgesP I.pEdges *
    Assn.list ordP I.ord * Assn.list tmpP I.tmp * Assn.list cntP I.cnt *
    Assn.list usedP I.used * Assn.list vListP I.vList * Assn.list accBufP I.accBuf *
    Assn.list offP I.off * Assn.list edgesP I.edges * (npP ↦ n0) * (npP + 1 ↦ n1)
  post := fun I args numParts => ⨆ (keysP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ)
      (ordP : ℕ) (tmpP : ℕ) (cntP : ℕ) (usedP : ℕ) (vListP : ℕ)
      (accBufP : ℕ) (offP : ℕ) (edgesP : ℕ) (npP : ℕ) (pos : ℕ)
      (ord' : List ℕ) (tmp' : List ℕ) (cnt' : List ℕ)
      (vList' : List ℕ) (accBuf' : List ℕ) (off' : List ℕ) (edges' : List ℕ),
    ⌜args = [I.L.descP, I.M, I.k, I.nV, I.s, keysP, pVertsP, pOffP, pEdgesP,
        ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP] ∧
      SmallPackPost I numParts pos ord' tmp' cnt' vList' accBuf' off' edges'⌝ *
    hgAssn I.L I.S * Assn.list keysP I.keys * Assn.list pVertsP I.pVerts *
    Assn.list pOffP I.pOff * Assn.list pEdgesP I.pEdges *
    Assn.list ordP ord' * Assn.list tmpP tmp' * Assn.list cntP cnt' *
    Assn.list usedP (List.replicate I.d 0) * Assn.list vListP vList' * Assn.list accBufP accBuf' *
    Assn.list offP off' * Assn.list edgesP edges' * (npP ↦ numParts) * (npP + 1 ↦ pos)

private structure SmallPackLoopInv (I : SmallPackIn) (ordM : List ℕ) (i numC posC : ℕ)
    (usedC vlC accC offC edgesC : List ℕ) : Prop where
  hi : i ≤ I.M
  hbound : i < I.M → ∀ p < i,
    keyVecAt I.keys I.k (ordM.getD p 0) ≠ keyVecAt I.keys I.k (ordM.getD i 0)
  len_used : usedC.length = I.d
  len_vl : vlC.length = I.vList.length
  len_acc : accC.length = I.accBuf.length
  len_off : offC.length = I.off.length
  len_edges : edgesC.length = I.edges.length
  hPack : PackCsrInv I.S.toHGraph I.s I.h I.k I.d offC edgesC usedC numC posC
  cov_lt : ∀ p < i, ∀ D, I.S.toHGraph.IsSmallChip I.s I.h I.k D →
    I.S.toHGraph.bd D = I.S.toHGraph.bd (prechipSlice I.pEdges I.pOff (ordM.getD p 0)).toFinset →
    (D ∩ (edgesC.take posC).toFinset).Nonempty

set_option maxHeartbeats 1000000 in
theorem tubrSmallPack_meets {w : ℕ} {p : Program} {f radixSortP scanRunP packRunP markArrP : ℕ}
    (hp : p.procs[f]? = some (tubrSmallPack radixSortP scanRunP packRunP markArrP))
    (hRS : Meets w p radixSortP ((tubrRadixSortSpec w).withCost fun I _ =>
      (150 * I.m + 90 * I.nBkt + 240) * (I.kLen + 1) + 80))
    (hSR : Meets w p scanRunP ((tubrScanRunEndSpec w).withCost fun x _ =>
      (45 * x.2.2.2.1 + 75) * (runEndAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 - x.2.2.2.2) + 45 * x.2.2.2.1 + 85))
    (hPR : Meets w p packRunP ((tubrPackRunSpec w).withCost fun I _ =>
      tubrPackRunStepCost I.r I.T * (I.j - I.i) + 180))
    (hMA : Meets w p markArrP ((tubrMarkArrSpec w).withCost fun x _ => 40 * x.1.length + 30)) :
    Meets w p f ((tubrSmallPackSpec w).withCost fun I _ =>
      tubrSmallPackCost I.M I.k I.nV I.d I.r I.T) := by
  sep_enter I with hOk hkeysP hpvP hpoffP hpeP hordP htmpP hcntP husedP hvlP haccP hoffP hedgesP hnpP
  have hV := hOk.hV; have hedges := hOk.hedges; have hrk := hOk.hrk
  have hVcap := hOk.hVcap; have hs_pos := hOk.hs_pos; have h2s_le := hOk.h2s_le
  have hTbl := hOk.hTbl; have hdescP := hOk.hdescP
  have heIHP := hOk.heIHP; have hincVP_bd := hOk.hincVP; have heiNP := hOk.heiNP; have hvMP := hOk.hvMP
  have hM1W := hOk.hM1W; have hk1W := hOk.hk1W; have hMkW := hOk.hMkW; have hnV1W := hOk.hnV1W
  have hpPosW := hOk.hpPosW; have hd1W := hOk.hd1W; have hvlW := hOk.hvlW; have h2W := hOk.h2W
  have h1W : 1 < 2 ^ w := by wr_omega
  -- Step 1: read 4 array pointers from `hgDescP`.
  sep_apply (hgAssn_split_desc_sp I.L I.S)
  sep_apply (tubr_hg_desc_eq I.L)
  sep_step; subst heIncHP
  sep_step; subst hincVP
  sep_step; subst heiNextP
  sep_step; subst hvMarkP
  sep_apply (tubr_hg_desc_eq I.L).symm
  sep_apply (hgAssn_split_desc_sp I.L I.S).symm
  -- Step 2: init `off[0] := 0`, `npP := [0, 0]`.
  have hoff_pos : 0 < I.off.length := by have := hOk.hoff_cap; wr_omega
  sep_step; sep_step; sep_step
  have hPack_init : PackCsrInv I.S.toHGraph I.s I.h I.k I.d (I.off.set 0 0) I.edges I.used 0 0 := by
    refine ⟨le_refl 0, Nat.zero_le _, by rw [List.length_set]; have := hOk.hoff_cap; wr_omega,
      hOk.hedges_cap, by rw [hOk.hused_zero, List.length_replicate],
      hg_getD_set_self hoff_pos, hg_getD_set_self hoff_pos,
      fun _ h => by wr_omega, fun t ht => by rw [show t = 0 by wr_omega, hg_getD_set_self hoff_pos],
      by simp, by simp, ?_, fun _ h => by wr_omega⟩
    intro e he
    rw [List.take_zero, ite_eq_right (by simp), hOk.hused_zero, List.getD_replicate]; exact he
  sep_step -- if 0 < M
  · -- Branch `0 < M`: radix sort + scan runs + pack each run!
    -- Split `keys`, `ord`, `tmp` to exact lengths `M * k`, `M`, `M` for `tubrRadixSort`.
    have hkeys_sp : Assn.list keysP I.keys =
        Assn.list keysP (I.keys.take (I.M * I.k)) * Assn.list (keysP + I.M * I.k) (I.keys.drop (I.M * I.k)) := by
      conv_lhs => rw [← List.take_append_drop (I.M * I.k) I.keys]
      rw [Assn.list_append, List.length_take, Nat.min_eq_left hTbl.hM_keys]
    have hord_sp : Assn.list ordP I.ord =
        Assn.list ordP (I.ord.take I.M) * Assn.list (ordP + I.M) (I.ord.drop I.M) := by
      conv_lhs => rw [← List.take_append_drop I.M I.ord]
      rw [Assn.list_append, List.length_take, Nat.min_eq_left hOk.hord_len]
    have htmp_sp : Assn.list tmpP I.tmp =
        Assn.list tmpP (I.tmp.take I.M) * Assn.list (tmpP + I.M) (I.tmp.drop I.M) := by
      conv_lhs => rw [← List.take_append_drop I.M I.tmp]
      rw [Assn.list_append, List.length_take, Nat.min_eq_left hOk.htmp_len]
    sep_apply hkeys_sp; sep_apply hord_sp; sep_apply htmp_sp
    have hktk_len : (I.keys.take (I.M * I.k)).length = I.M * I.k := by
      rw [List.length_take, Nat.min_eq_left hTbl.hM_keys]
    have hotk_len : (I.ord.take I.M).length = I.M := by
      rw [List.length_take, Nat.min_eq_left hOk.hord_len]
    have httk_len : (I.tmp.take I.M).length = I.M := by
      rw [List.length_take, Nat.min_eq_left hOk.htmp_len]
    have hKeyLt : ∀ id < I.M, ∀ c < I.k, (I.keys.take (I.M * I.k)).getD (id * I.k + c) 0 < I.nV + 1 := by
      intro id hid c hc
      have hidx_lt : id * I.k + c < I.M * I.k := by
        have h1 : (id + 1) * I.k ≤ I.M * I.k := Nat.mul_le_mul_right I.k hid
        rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
      have hget : (I.keys.take (I.M * I.k)).getD (id * I.k + c) 0 = (keyVecAt I.keys I.k id).getD c 0 := by
        have h1 : (I.keys.take (I.M * I.k)).getD (id * I.k + c) 0 = I.keys.getD (id * I.k + c) 0 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take,
            List.getD_eq_getElem _ _ (by have := hTbl.hM_keys; wr_omega)]
        rw [h1]
        unfold keyVecAt
        have h2 : c < ((I.keys.drop (id * I.k)).take I.k).length := by
          rw [List.length_take, List.length_drop]; have := hTbl.hM_keys; wr_omega
        rw [List.getD_eq_getElem _ _ h2, List.getElem_take, List.getElem_drop,
          List.getD_eq_getElem _ _ (by have := hTbl.hM_keys; wr_omega)]
      rw [hget, (hTbl.hpre id hid).2.2.2]
      have hbd_lt : ∀ v ∈ I.S.toHGraph.bd (prechipSlice I.pEdges I.pOff id).toFinset, v < I.nV := fun v hv => by
        have hvV := I.S.toHGraph.bd_subset_edgeVerts (hTbl.hpre id hid).2.1.1 hv
        obtain ⟨e, heC, hv_inc⟩ := HGraph.mem_edgeVerts.mp hvV
        have heG := (hTbl.hpre id hid).2.1.1 heC
        obtain ⟨sl, hsl, hvs⟩ := List.mem_map.mp (List.mem_toFinset.mp (show v ∈ _ from hv_inc))
        have hSLL := (hV.eSLL e (lt_of_lt_of_le (hV.mem_edges_iff.mp heG).1 hV.edgeNext_le)).1
          (hV.mem_edges_iff.mp heG).2
        have : v < I.S.capV := by rw [← hvs]; exact (hSLL.2.2.2 sl hsl).2
        wr_omega
      have hbd_card : (I.S.toHGraph.bd (prechipSlice I.pEdges I.pOff id).toFinset).card ≤ I.k :=
        le_of_lt (hTbl.hpre id hid).2.1.2.2.1
      have hck_len : (canonicalKey (I.S.toHGraph.bd (prechipSlice I.pEdges I.pOff id).toFinset) I.k I.nV).length = I.k :=
        canonicalKey_length hbd_card
      have hmem : (canonicalKey (I.S.toHGraph.bd (prechipSlice I.pEdges I.pOff id).toFinset) I.k I.nV).getD c 0 ∈
          canonicalKey (I.S.toHGraph.bd (prechipSlice I.pEdges I.pOff id).toFinset) I.k I.nV := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega)
      exact canonicalKey_lt hbd_lt _ hmem
    have hkeysP_M : keysP + (I.keys.take (I.M * I.k)).length < 2 ^ w := by
      rw [hktk_len]; have := hTbl.hM_keys; wr_omega
    have hordP_M0 : ordP + I.M < 2 ^ w := by have := hOk.hord_len; wr_omega
    have htmpP_M0 : tmpP + I.M < 2 ^ w := by have := hOk.htmp_len; wr_omega
    have hcnt_len0 := hOk.hcnt_len
    sep_step; sep_step -- peel & nBkt := nV + 1
    subst hnBkt
    sep_step -- peel `;;`
    sep_step from (RadixSortIn.mk (I.keys.take (I.M * I.k)) (I.ord.take I.M) (I.tmp.take I.M) I.cnt I.M I.k (I.nV + 1))
    have hordM_len : ord'.length = I.M := by assumption
    have htmpM_len : tmp'.length = I.M := by assumption
    have hcnt'_len : cnt'.length = I.nV + 1 := by assumption
    have hordM_perm : ord'.Perm (List.range I.M) := by assumption
    have hordM_sorted : ∀ p q, p < q → q < I.M →
        listLexLe (keyVecAt (I.keys.take (I.M * I.k)) I.k (ord'.getD p 0))
          (keyVecAt (I.keys.take (I.M * I.k)) I.k (ord'.getD q 0)) := by assumption
    sep_apply hkeys_sp.symm
    have hordM_lt : ∀ p < I.M, ord'.getD p 0 < I.M := fun p hp => by
      have hm : ord'.getD p 0 ∈ ord' := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega)
      exact List.mem_range.mp (hordM_perm.subset hm)
    -- Show `keyVecAt (I.keys.take (I.M * I.k)) I.k id = keyVecAt I.keys I.k id` for `id < I.M`.
    have hkey_tk_eq : ∀ id < I.M, keyVecAt (I.keys.take (I.M * I.k)) I.k id = keyVecAt I.keys I.k id := fun id hid => by
      unfold keyVecAt
      have h1 : (id + 1) * I.k ≤ I.M * I.k := Nat.mul_le_mul_right I.k hid
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
    have hordM_lex : ∀ p q, p < q → q < I.M →
        listLexLe (keyVecAt I.keys I.k (ord'.getD p 0)) (keyVecAt I.keys I.k (ord'.getD q 0)) := fun p q hpq hq => by
      have := hordM_sorted p q hpq hq
      rwa [hkey_tk_eq _ (hordM_lt p (by wr_omega)), hkey_tk_eq _ (hordM_lt q hq)] at this
    -- Expose `(eIncHead, incV, eiNext, vMark)` from `hgAssn` and pack unused atoms for the run loop!
    sep_apply (hgAssn_split_pack I.L I.S)
    have hpack_run :
        Assn.list (ordP + I.M) (I.ord.drop I.M) * Assn.list tmpP tmp' *
        Assn.list (tmpP + I.M) (I.tmp.drop I.M) * Assn.list cntP cnt' =
        spFrame (Assn.list (ordP + I.M) (I.ord.drop I.M) * Assn.list tmpP tmp' *
          Assn.list (tmpP + I.M) (I.tmp.drop I.M) * Assn.list cntP cnt') := rfl
    sep_apply hpack_run
    sep_step; sep_step -- peel & i := 0
    -- Loop over maximal equal-boundary runs!
    sep_while (fun (q : ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      (⟨[I.L.descP, I.M, I.k, I.nV, I.s, keysP, pVertsP, pOffP, pEdgesP,
         ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP,
         I.L.eIncHeadP, I.L.incVP, I.L.eiNextP, I.L.vMarkP, I.nV + 1, 0,
         q.1, q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2, 0, 0, 0],
        SmallPackLoopInv I ord' q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
          q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1,
        (tubrPackRunStepCost I.r I.T + 90 * I.k + 400) * (I.M - q.1) + 40 * I.d + 120,
        [Assn.list I.L.eIncHeadP I.S.eIncHead, Assn.list I.L.incVP I.S.incV,
         Assn.list I.L.eiNextP I.S.eiNext, Assn.list I.L.vMarkP I.S.vMark,
         spFrame (Assn.list I.L.descP I.L.descList *
           Assn.list I.L.hdrP [I.S.edgeNext, I.S.incNext, I.S.numEdges, I.S.totalInc] *
           Assn.list I.L.vDegP I.S.vDeg * Assn.list I.L.vIncHeadP I.S.vIncHead *
           Assn.list I.L.eActiveP I.S.eActive * Assn.list I.L.eSizeP I.S.eSize *
           Assn.list I.L.eMarkP I.S.eMark * Assn.list I.L.incEP I.S.incE *
           Assn.list I.L.viPrevP I.S.viPrev * Assn.list I.L.viNextP I.S.viNext),
         Assn.list keysP I.keys, Assn.list pVertsP I.pVerts, Assn.list pOffP I.pOff,
         Assn.list pEdgesP I.pEdges, Assn.list ordP ord',
         spFrame (Assn.list (ordP + I.M) (I.ord.drop I.M) * Assn.list tmpP tmp' *
           Assn.list (tmpP + I.M) (I.tmp.drop I.M) * Assn.list cntP cnt'),
         Assn.list usedP q.2.2.2.1, Assn.list vListP q.2.2.2.2.1,
         Assn.list accBufP q.2.2.2.2.2.1, Assn.list offP q.2.2.2.2.2.2.1,
         Assn.list edgesP q.2.2.2.2.2.2.2.1, (npP ↦ q.2.1), (npP + 1 ↦ q.2.2.1)]⟩ : SInv))
      (fun q => I.M - q.1)
      from (0, 0, 0, I.used, I.vList, I.accBuf, I.off.set 0 0, I.edges, 0, 0)
      with ⟨ri, numC, posC, usedC, vlC, accC, offC, edgesC, jO, u1O⟩
    · have hri_lt : ri < I.M := hcond_1
      have hordP_M : ordP + I.M < 2 ^ w := by have := hOk.hord_len; wr_omega
      sep_step from (I.keys, ord', I.M, I.k, ri)
      have hj_eq : j = runEndAt I.keys ord' I.M I.k ri := by assumption
      have hri_lt_j : ri < j := by rwa [hj_eq]
      have hj_le_M : j ≤ I.M := by rwa [hj_eq]
      have hrun_same : ∀ p, ri ≤ p → p < j →
          keyVecAt I.keys I.k (ord'.getD p 0) = keyVecAt I.keys I.k (ord'.getD ri 0) := by
        rwa [hj_eq]
      have hrun_stop : j < I.M →
          keyVecAt I.keys I.k (ord'.getD j 0) ≠ keyVecAt I.keys I.k (ord'.getD ri 0) := by
        rwa [hj_eq]
      -- All prechips in `ord'[ri .. j - 1]` share the boundary `X_run`!
      wr_set X_run := I.S.toHGraph.bd (prechipSlice I.pEdges I.pOff (ord'.getD ri 0)).toFinset
      have hbd_lt_nV : ∀ id < I.M, ∀ v ∈ I.S.toHGraph.bd (prechipSlice I.pEdges I.pOff id).toFinset, v < I.nV := by
        intro id hid v hv
        have hvV := I.S.toHGraph.bd_subset_edgeVerts (hTbl.hpre id hid).2.1.1 hv
        obtain ⟨e, heC, hv_inc⟩ := HGraph.mem_edgeVerts.mp hvV
        have heG := (hTbl.hpre id hid).2.1.1 heC
        obtain ⟨sl, hsl, hvs⟩ := List.mem_map.mp (List.mem_toFinset.mp (show v ∈ _ from hv_inc))
        have hSLL := (hV.eSLL e (lt_of_lt_of_le (hV.mem_edges_iff.mp heG).1 hV.edgeNext_le)).1
          (hV.mem_edges_iff.mp heG).2
        have : v < I.S.capV := by rw [← hvs]; exact (hSLL.2.2.2 sl hsl).2
        wr_omega
      have hsame_bd : ∀ p, ri ≤ p → p < j →
          I.S.toHGraph.bd (prechipSlice I.pEdges I.pOff (ord'.getD p 0)).toFinset = X_run := fun p hp1 hp2 => by
        have hp_lt : ord'.getD p 0 < I.M := hordM_lt p (by wr_omega)
        have hri_id : ord'.getD ri 0 < I.M := hordM_lt ri hri_lt
        have hkeq := hrun_same p hp1 hp2
        rw [(hTbl.hpre _ hp_lt).2.2.2, (hTbl.hpre _ hri_id).2.2.2] at hkeq
        exact (canonicalKey_eq_iff (hbd_lt_nV _ hp_lt) (hbd_lt_nV _ hri_id)).mp hkeq
      -- Call `packRunP` on `[ri, j)`.
      have hprOk : (PackRunIn.mk I.S I.d I.s I.h I.k I.r I.T I.nV X_run ord' ri j I.M I.pPos
          I.keys I.pVerts I.pOff I.pEdges usedC vlC accC offC edgesC numC posC).Ok w := by
        refine ⟨hV, hedges, hrk, hs_pos, h2s_le, le_of_lt hri_lt_j, by dsimp only; rw [hordM_len]; exact hj_le_M,
          fun p hp1 hp2 => hordM_lt p (by dsimp only at hp2; wr_omega), hTbl, hOk.hSliceLeT, hsame_bd, hinv.hPack,
          by dsimp only; rw [hinv.len_off]; exact hOk.hoff_cap, by dsimp only; rw [hinv.len_vl]; exact hOk.hvl_cap,
          by dsimp only; rw [hinv.len_acc]; exact hOk.hacc_cap, hM1W, hpPosW, hd1W, by dsimp only; wr_omega, hvlW, h2W⟩
      have hvlP' : vListP + vlC.length < 2 ^ w := by rw [hinv.len_vl]; exact hvlP
      have haccP' : accBufP + accC.length < 2 ^ w := by rw [hinv.len_acc]; exact haccP
      have hoffP' : offP + offC.length < 2 ^ w := by rw [hinv.len_off]; exact hoffP
      have hedgesP' : edgesP + edgesC.length < 2 ^ w := by rw [hinv.len_edges]; exact hedgesP
      have hordP' : ordP + ord'.length < 2 ^ w := by rw [hordM_len]; exact hordP_M
      sep_step from (PackRunIn.mk I.S I.d I.s I.h I.k I.r I.T I.nV X_run ord' ri j I.M I.pPos
        I.keys I.pVerts I.pOff I.pEdges usedC vlC accC offC edgesC numC posC)
      have hPRp : PackRunPost
          (PackRunIn.mk I.S I.d I.s I.h I.k I.r I.T I.nV X_run ord' ri j I.M I.pPos
            I.keys I.pVerts I.pOff I.pEdges usedC vlC accC offC edgesC numC posC)
          numParts' pos' used' vList' accBuf' off' edges' := by assumption
      sep_step -- i := j
      -- Credit accounting: `j - ri ≥ 1` pays for both `scanRunP` and `packRunP`!
      have hrun_ge1 : 1 ≤ j - ri := by wr_omega
      have hM_z : ((↑(tubrPackRunStepCost I.r I.T) : ℤ) + 90 * ↑I.k + 400) * (↑I.M - ↑ri) =
          (↑(tubrPackRunStepCost I.r I.T) + 90 * ↑I.k + 400) * (↑I.M - ↑j) +
          ↑(tubrPackRunStepCost I.r I.T + 90 * I.k + 400) * ↑(j - ri) := by
        have hsub : (↑(j - ri) : ℤ) = ↑j - ↑ri := by wr_omega
        push_cast; rw [hsub]; ring
      have hsr_ok : (45 * I.k + 75) * (j - ri) + 45 * I.k + 85 +
          (tubrPackRunStepCost I.r I.T * (j - ri) + 180) + 60 ≤
          (tubrPackRunStepCost I.r I.T + 90 * I.k + 400) * (j - ri) := by
        have h1 : (tubrPackRunStepCost I.r I.T + 90 * I.k + 400) * (j - ri) =
            tubrPackRunStepCost I.r I.T * (j - ri) + (45 * I.k + 75) * (j - ri) + (45 * I.k + 325) * (j - ri) := by
          ring
        have h2 : 45 * I.k + 325 ≤ (45 * I.k + 325) * (j - ri) := Nat.le_mul_of_pos_right _ hrun_ge1
        wr_omega
      · rw [← hj_eq] at *; wr_omega
      · have hkey_len : ∀ id < I.M, (keyVecAt I.keys I.k id).length = I.k := fun id hid => by
          rw [(hTbl.hpre id hid).2.2.2]
          exact canonicalKey_length (le_of_lt (hTbl.hpre id hid).2.1.2.2.1)
        refine ⟨hj_le_M, ?_, hPRp.len_used, hPRp.len_vl.trans hinv.len_vl,
          hPRp.len_acc.trans hinv.len_acc, hPRp.len_off.trans hinv.len_off,
          hPRp.len_edges.trans hinv.len_edges, hPRp.hPack, ?_⟩
        · intro hj_lt p hp heq
          by_cases hp_lt_ri : p < ri
          · -- Since `ord'` is sorted, `key(p) ≤ key(ri) ≤ key(j) = key(p)` forces `key(ri) = key(j)`!
            have hle1 := hordM_lex p ri hp_lt_ri hri_lt
            have hle2 := hordM_lex ri j hri_lt_j hj_lt
            rw [heq] at hle1
            have hlen_rj : (keyVecAt I.keys I.k (ord'.getD ri 0)).length =
                (keyVecAt I.keys I.k (ord'.getD j 0)).length := by
              rw [hkey_len _ (hordM_lt ri hri_lt), hkey_len _ (hordM_lt j hj_lt)]
            have heq_rj := listLexLe_antisymm hlen_rj hle2 hle1
            exact hrun_stop hj_lt heq_rj.symm
          · -- `ri ≤ p < j`: `key(p) = key(ri)`, contradicting `hrun_stop hj_lt`!
            have := hrun_same p (by wr_omega) hp
            exact hrun_stop hj_lt (heq.symm.trans this)
        · intro p hp D hD hDbd
          have hEdges_sub : ∀ e ∈ edgesC.take posC, e ∈ edges'.take pos' := fun e he => by
            have h1 : (edges'.take pos').take posC = edgesC.take posC := by
              rw [List.take_take, Nat.min_eq_left hPRp.le_pos, hPRp.edges_pref]
            rw [← h1] at he; exact List.mem_of_mem_take he
          by_cases hp_lt_ri : p < ri
          · obtain ⟨e, he⟩ := hinv.cov_lt p hp_lt_ri D hD hDbd
            rw [Finset.mem_inter, List.mem_toFinset] at he
            exact ⟨e, Finset.mem_inter.mpr ⟨he.1, List.mem_toFinset.mpr (hEdges_sub e he.2)⟩⟩
          · -- `ri ≤ p < j`: `bd(D) = X_run`! Every prechip `K` with `bd(K) = X_run` lies in `[ri, j)`!
            have hDbd_run : I.S.toHGraph.bd D = X_run := hDbd.trans (hsame_bd p (by wr_omega) hp)
            obtain ⟨accFinal, hacc_lt, hrun_cov⟩ := hPRp.run_cov
            apply smallChip_intersects_emitted_of_run hacc_lt _ hD hDbd_run
            intro K hKpre hKbd
            obtain ⟨idK, hidK_lt, hslice_K⟩ := hOk.hComplete K hKpre
            -- Since `ord'.Perm (List.range I.M)`, `idK = ord'[q]` for some `q < I.M`.
            have hidK_mem : idK ∈ ord' := hordM_perm.symm.subset (List.mem_range.mpr hidK_lt)
            obtain ⟨q, hq_len, hq_eq⟩ := List.mem_iff_getElem.mp hidK_mem
            have hq_lt_M : q < I.M := by wr_omega
            have hq_getD : ord'.getD q 0 = idK := by rw [List.getD_eq_getElem _ _ hq_len, hq_eq]
            have hkey_q_eq : keyVecAt I.keys I.k (ord'.getD q 0) = keyVecAt I.keys I.k (ord'.getD ri 0) := by
              rw [hq_getD, (hTbl.hpre idK hidK_lt).2.2.2, (hTbl.hpre _ (hordM_lt ri hri_lt)).2.2.2,
                hslice_K, hKbd]
            have hq_ge_ri : ri ≤ q := by
              by_contra hlt; push Not at hlt
              exact hinv.hbound hri_lt q hlt hkey_q_eq
            have hq_lt_j : q < j := by
              by_contra hge; push Not at hge
              have hle1 := hordM_lex ri j hri_lt_j (by wr_omega)
              have hle2 : listLexLe (keyVecAt I.keys I.k (ord'.getD j 0)) (keyVecAt I.keys I.k (ord'.getD q 0)) := by
                by_cases hjeq : j = q
                · subst hjeq; exact listLexLe_refl _
                · exact hordM_lex j q (by wr_omega) hq_lt_M
              rw [hkey_q_eq] at hle2
              have hlen_jr : (keyVecAt I.keys I.k (ord'.getD j 0)).length =
                  (keyVecAt I.keys I.k (ord'.getD ri 0)).length := by
                rw [hkey_len _ (hordM_lt j (by wr_omega)), hkey_len _ (hordM_lt ri hri_lt)]
              exact hrun_stop (by wr_omega) (listLexLe_antisymm hlen_jr hle2 hle1)
            have hcov_q := hrun_cov q hq_ge_ri hq_lt_j
            rwa [hq_getD, hslice_K] at hcov_q
    · -- Loop exit: `ri = I.M`! Reassemble `ord, tmp, hgAssn`, clear `used`, return `numParts`!
      have hri_eq : ri = I.M := by have := hinv.hi; wr_omega
      subst hri_eq
      sep_apply hpack_run.symm
      sep_apply (hgAssn_split_pack I.L I.S).symm
      wr_set ordFull := ord' ++ I.ord.drop I.M
      wr_set tmpFull := tmp' ++ I.tmp.drop I.M
      have hord_reasm : Assn.list ordP ord' * Assn.list (ordP + I.M) (I.ord.drop I.M) = Assn.list ordP ordFull := by
        rw [Assn.list_append, hordM_len]
      have htmp_reasm : Assn.list tmpP tmp' * Assn.list (tmpP + I.M) (I.tmp.drop I.M) = Assn.list tmpP tmpFull := by
        rw [Assn.list_append, htmpM_len]
      sep_apply hord_reasm; sep_apply htmp_reasm
      sep_step; sep_step -- numParts := mem[npP]; pos := mem[npP + 1]
      -- Clear `usedC` on `edgesC.take posC`!
      have hpos_le_e : posC ≤ edgesC.length := by
        rw [hinv.len_edges]; exact le_trans hinv.hPack.pos_le hOk.hedges_cap
      have hedges_sp : Assn.list edgesP edgesC =
          Assn.list edgesP (edgesC.take posC) * Assn.list (edgesP + posC) (edgesC.drop posC) := by
        conv_lhs => rw [← List.take_append_drop posC edgesC]
        rw [Assn.list_append, List.length_take, Nat.min_eq_left hpos_le_e]
      sep_apply hedges_sp
      have hetk_len : (edgesC.take posC).length = posC := by rw [List.length_take, Nat.min_eq_left hpos_le_e]
      have hedgesP_tk : edgesP + (edgesC.take posC).length < 2 ^ w := by
        rw [hetk_len]; have := hinv.len_edges; wr_omega
      have husedP_e : usedP + usedC.length < 2 ^ w := by rw [hinv.len_used]; exact husedP
      have he_lt_u : ∀ e ∈ edgesC.take posC, e < usedC.length := fun e he => by
        rw [hinv.len_used]; exact hinv.hPack.edges_lt e he
      have hetk_W : (edgesC.take posC).length + 1 < 2 ^ w := by
        rw [hetk_len]; have := hinv.hPack.pos_le; wr_omega
      sep_step from (edgesC.take posC, usedC, 0)
      have hu_clr_len : mark'.length = usedC.length := by assumption
      have hu_clr_vals : ∀ y < usedC.length, mark'.getD y 0 =
          if y ∈ edgesC.take posC then 0 else usedC.getD y 0 := by assumption
      sep_apply hedges_sp.symm
      have hu_zero : mark' = List.replicate I.d 0 := by
        apply List.ext_getElem (by rw [hu_clr_len, hinv.len_used, List.length_replicate])
        intro y h1 h2
        have hy_lt : y < I.d := by rw [List.length_replicate] at h2; exact h2
        have h0 : mark'.getD y 0 = 0 := by
          rw [hu_clr_vals y (by wr_omega), hinv.hPack.used_vals y hy_lt]
          by_cases hm : y ∈ edgesC.take posC
          · exact ite_eq_left hm
          · rw [ite_eq_right hm, ite_eq_right hm]
        rw [← List.getD_eq_getElem mark' 0 h1, h0, List.getElem_replicate]
      rw [hu_zero]
      have hPack_emit : PackCsrInv I.S.toHGraph I.s I.h I.k I.d offC edgesC
          (usedEmitOf edgesC posC I.d) numC posC :=
        ⟨hinv.hPack.num_le, hinv.hPack.pos_le, hinv.hPack.len_off, hinv.hPack.len_edges,
         usedEmitOf_length _ _ _, hinv.hPack.off_0, hinv.hPack.off_num, hinv.hPack.off_strict,
         hinv.hPack.off_le, hinv.hPack.edges_nd, hinv.hPack.edges_lt,
         fun e he => usedEmitOf_getD he, hinv.hPack.parts_ok⟩
      have hPost : SmallPackPost I numC posC ordFull tmpFull cnt' vlC accC offC edgesC := by
        refine ⟨by simp [ordFull, hordM_len, hOk.hord_len], by simp [tmpFull, htmpM_len, hOk.htmp_len],
          by rw [hcnt'_len, hOk.hcnt_len], hinv.len_vl, hinv.len_acc, hinv.len_off, hinv.len_edges,
          hPack_emit, ?_⟩
        intro D hD
        -- Pick any edge `e₀ ∈ D` (nonempty since `|V(D)| ≥ s ≥ 1`), its internal component `K₀` is a prechip!
        have hDne : D.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h1 := hD.2.2.1; rw [hemp] at h1; simp at h1; wr_omega
        obtain ⟨e₀, he₀⟩ := hDne
        have hK0_ic : I.S.toHGraph.IsInternalComponent D (I.S.toHGraph.intComp D e₀) :=
          I.S.toHGraph.intComp_isInternalComponent hD.1 he₀
        have hK0_pre : I.S.toHGraph.IsPreChip I.h I.k (I.S.toHGraph.intComp D e₀) :=
          hD.internalComponent_isPreChip hK0_ic
        have hK0_bd : I.S.toHGraph.bd (I.S.toHGraph.intComp D e₀) = I.S.toHGraph.bd D :=
          hD.2.2.2.2.1 _ hK0_ic
        obtain ⟨id0, hid0_lt, hslice0⟩ := hOk.hComplete _ hK0_pre
        have hid0_mem : id0 ∈ ord' := hordM_perm.symm.subset (List.mem_range.mpr hid0_lt)
        obtain ⟨p0, hp0_len, hp0_eq⟩ := List.mem_iff_getElem.mp hid0_mem
        have hp0_getD : ord'.getD p0 0 = id0 := by rw [List.getD_eq_getElem _ _ hp0_len, hp0_eq]
        exact hinv.cov_lt p0 (by wr_omega) D hD (by rw [hp0_getD, hslice0, hK0_bd])
      have hpos_le_d := hinv.hPack.pos_le
      sep_run
    · -- Entry credit for `sep_while` in `0 < M` branch
      unfold tubrSmallPackCost at *
      push_cast
      simp only [sub_zero]
      wr_omega
    · exact ⟨Nat.zero_le _, fun _ _ h => by wr_omega, by rw [hOk.hused_zero, List.length_replicate],
        rfl, rfl, by simp, rfl, hPack_init, fun _ h => by wr_omega⟩
  · -- Branch `M = 0`: no prechips exist, so no smallchips exist!
    have hM0 : I.M = 0 := by wr_omega
    sep_step -- nop
    sep_step; sep_step -- numParts := mem[npP]; pos := mem[npP + 1]
    have hedges_sp : Assn.list edgesP I.edges =
        Assn.list edgesP (I.edges.take 0) * Assn.list (edgesP + 0) (I.edges.drop 0) := by simp
    sep_apply hedges_sp
    have hused_len : I.used.length = I.d := by rw [hOk.hused_zero, List.length_replicate]
    have husedP_e : usedP + I.used.length < 2 ^ w := by rw [hused_len]; exact husedP
    have htake0_lt : ∀ x ∈ I.edges.take 0, x < I.used.length := by simp
    sep_step from (I.edges.take 0, I.used, 0)
    have hu0_len : mark'.length = I.used.length := by assumption
    have hu0_vals : ∀ y < I.used.length, mark'.getD y 0 =
        if y ∈ I.edges.take 0 then 0 else I.used.getD y 0 := by assumption
    have hmark_eq : mark' = List.replicate I.d 0 := by
      apply List.ext_getElem (by rw [hu0_len, hused_len, List.length_replicate])
      intro y h1 h2
      have h0 : mark'.getD y 0 = 0 := by
        rw [hu0_vals y (by wr_omega), List.take_zero, ite_eq_right (by simp), hOk.hused_zero, List.getD_replicate]
        rw [List.length_replicate] at h2; exact h2
      rw [← List.getD_eq_getElem mark' 0 h1, h0, List.getElem_replicate]
    rw [hmark_eq]
    sep_apply hedges_sp.symm
    have hPack_emit0 : PackCsrInv I.S.toHGraph I.s I.h I.k I.d (I.off.set 0 0) I.edges
        (usedEmitOf I.edges 0 I.d) 0 0 :=
      ⟨le_refl 0, Nat.zero_le _, by rw [List.length_set]; have := hOk.hoff_cap; wr_omega,
       hOk.hedges_cap, usedEmitOf_length _ _ _, hg_getD_set_self hoff_pos, hg_getD_set_self hoff_pos,
       fun _ h => by wr_omega, fun t ht => by rw [show t = 0 by wr_omega, hg_getD_set_self hoff_pos],
       by simp, by simp, fun e he => usedEmitOf_getD he, fun _ h => by wr_omega⟩
    have hPost : SmallPackPost I 0 0 I.ord I.tmp I.cnt I.vList I.accBuf (I.off.set 0 0) I.edges := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, by simp, rfl, hPack_emit0, ?_⟩
      intro D hD
      have hDne : D.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h1 := hD.2.2.1; rw [hemp] at h1; simp at h1; wr_omega
      obtain ⟨e₀, he₀⟩ := hDne
      have hK0_pre := hD.internalComponent_isPreChip (I.S.toHGraph.intComp_isInternalComponent hD.1 he₀)
      obtain ⟨j, hj, _⟩ := hOk.hComplete _ hK0_pre
      wr_omega
    unfold tubrSmallPackCost at *
    sep_run

end MinorDecomp

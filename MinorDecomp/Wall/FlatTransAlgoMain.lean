module

public import MinorDecomp.Wall.FlatTransAlgoJumpElimProg
public import MinorDecomp.Wall.FlatTransAlgoStripTestProg
public import MinorDecomp.Wall.FlatTransAlgoBlockExistence
public import Mathlib.Computability.Partrec
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic Word-RAM program for `[GSW, Lemma 7.1]` (`findFlatTransaction`)

This file implements and verifies the complete linear-time Word-RAM algorithm for the
version of `[GSW, Lemma 7.1]` (`MinorDecomp/Wall/FlatTransaction.lean`, `find_flat_transaction`),
parameterized by `DiskContract` (`MinorDecomp/Society/DiskContract.lean`):

1. `flatFindGoodBlock`: iterates `k = 0 .. c - 1` (`c = (p - 3) * (p - 4) / 2`) over the clean
   blocks produced by `flatJumpElim`, calling `flatTestBlockIsoAndFlat` on each candidate block
   `[starts[k] + 20 .. starts[k] + 20 + w')` until the first isolated flat block is hit.
   Existence of a hit is guaranteed by `OrthTransData.exists_good_clean_block` together with
   `canonicalLiftTx_block_planar`.
2. `findFlatTransaction`: preserves all inputs read-only, copies `tx` into scratch, builds CSR
   once via `incBuild`, runs `flatJumpElim`, runs `flatFindGoodBlock`, and copies the winning
   `w'`-path oriented original-graph subtransaction `Q_orig` into `qOut`.
3. `flatTransTopMod`: the top-level procedures of `findFlatTransaction`, for all `p ≥ 5, w' ≥ 2`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-! ## Local separation-logic & pure helpers -/

private theorem ft_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private theorem ft_free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block List.length_replicate

private theorem ft_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

private theorem ft_block_merge {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private class FtPullFree (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) : Prop where
  perm : Hs.Perm (Assn.free a n :: Hs')

private instance (a n : ℕ) (Hs : List Assn) : FtPullFree a n (Assn.free a n :: Hs) Hs where
  perm := List.Perm.refl _

private instance (a n : ℕ) (x : Assn) (Hs Hs' : List Assn) [h : FtPullFree a n Hs Hs'] :
    FtPullFree a n (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

private theorem ft_pull_free_to_tank {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : FtPullFree a n Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Assn.tank a n :: Hs') s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a n :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

private lemma ft_incAssn_le_block (o : ℕ) (G : Graph) (hG : G.IsValid) :
    incAssn o (o + G.n + 1) (o + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  rw [incAssn_eq_lists]
  have h1 : Assn.list o (offsets G.n (incNbrList G)) ≤ Assn.block o (G.n + 1) :=
    Assn.list_le_block (length_offsets G.n (incNbrList G))
  have h2 : Assn.list (o + G.n + 1) (targets G.n (incNbrList G)) ≤ Assn.block (o + G.n + 1) (G.m + G.m) :=
    Assn.list_le_block (length_targets_incNbrList hG)
  have h3 : Assn.list (o + G.n + 1 + (G.m + G.m)) (targets G.n (incEidList G)) ≤
      Assn.block (o + G.n + 1 + (G.m + G.m)) (G.m + G.m) :=
    Assn.list_le_block (length_targets_incEidList hG)
  calc _ ≤ Assn.block o (G.n + 1) * Assn.block (o + G.n + 1) (G.m + G.m) *
        Assn.block (o + G.n + 1 + (G.m + G.m)) (G.m + G.m) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3
    _ = Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
      rw [ft_block_merge (by wr_omega), ft_block_merge (by wr_omega)]

/-- Factor `(outBuf + 2 ↦ 1)` out of `flatBlockHitOut` without unfolding its witnesses. -/
private def flatBlockHitOutNoFlag (outBuf newHp : ℕ) (S : Society) (Z : Finset ℕ) (Q : Transaction)
    (XQ YQ : List ℕ) : Assn :=
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let SZ := deleteVertsSociety S Z
  ⨆ (M_V : List ℕ) (M_E : List ℕ) (R_st : Rendition) (rPtr : ℕ),
  let S_st := stripRenumberedSociety S.graph M_V M_E XQ YQ
  let origV := subOrigV n (markPred M_V)
  let origE := maskOrigE S.graph M_E
  ⌜M_V.length = n ∧ M_E.length = m ∧
    (∀ v < n, M_V.getD v 0 ≠ 0 ↔ v ∈ (stripSubgraph SZ Q XQ YQ).verts) ∧
    (∀ e < m, M_E.getD e 0 ≠ 0 ↔
      ∃ (_ : edgeMissesZ S.graph Z e = true), delEdgeNewId S.graph Z e ∈ (stripSubgraph SZ Q XQ YQ).edges) ∧
    R_st.IsRendition S_st ∧ R_st.IsOrdinary ∧
    (liftRendition origV origE R_st).IsRenditionOn S.graph (stripSubgraph SZ Q XQ YQ).verts
      {e | e < m ∧ M_E.getD e 0 ≠ 0} (XQ ++ YQ) ∧
    (liftRendition origV origE R_st).IsOrdinary⌝ *
  (outBuf ↦ XQ.length) * (outBuf + 1 ↦ YQ.length) *
  (outBuf + 3 ↦ origV.length) * (outBuf + 4 ↦ origE.length) *
  (outBuf + 5 ↦ rPtr) * (outBuf + 6 ↦ R_st.encode.length) * (outBuf + 7 ↦ newHp) *
  Assn.list (outBuf + 8) XQ * Assn.block (outBuf + 8 + XQ.length) (sLen - XQ.length) *
  Assn.list (outBuf + 8 + sLen) YQ * Assn.block (outBuf + 8 + sLen + YQ.length) (sLen - YQ.length) *
  Assn.list (outBuf + 8 + 2 * sLen) M_V *
  Assn.list (outBuf + 8 + 2 * sLen + n) M_E *
  Assn.list (outBuf + 8 + 2 * sLen + n + m) origV * Assn.block (outBuf + 8 + 2 * sLen + n + m + origV.length) (n - origV.length) *
  Assn.list (outBuf + 8 + 2 * sLen + 2 * n + m) origE * Assn.block (outBuf + 8 + 2 * sLen + 2 * n + m + origE.length) (m - origE.length) *
  Assn.list rPtr R_st.encode

private lemma flatBlockHitOut_pull_flag (outBuf newHp : ℕ) (S : Society) (Z : Finset ℕ)
    (Q : Transaction) (XQ YQ : List ℕ) :
    flatBlockHitOut outBuf newHp S Z Q XQ YQ =
      (outBuf + 2 ↦ 1) * flatBlockHitOutNoFlag outBuf newHp S Z Q XQ YQ := by
  unfold flatBlockHitOut flatBlockHitOutNoFlag
  simp only [Assn.mul_iSup]
  congr 1; funext M_V; congr 1; funext M_E; congr 1; funext R_st; congr 1; funext rPtr
  ac_rfl

private lemma flatTestOutMiss_collapse (outBuf n m sLen : ℕ) :
    Assn.block outBuf 2 * (outBuf + 2 ↦ 0) *
      Assn.block (outBuf + 3) (5 + 2 * sLen + 2 * n + 2 * m) ≤
      Assn.block outBuf (flatBlockOutSpace n m sLen) := by
  calc _ ≤ Assn.block outBuf 2 * Assn.block (outBuf + 2) 1 *
        Assn.block (outBuf + 3) (5 + 2 * sLen + 2 * n + 2 * m) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (ft_pt_le_block _ _)) le_rfl
    _ = Assn.block outBuf (flatBlockOutSpace n m sLen) := by
      rw [ft_block_merge rfl, ft_block_merge (by wr_omega)]
      congr 1; simp only [flatBlockOutSpace]; wr_omega

/-- Pure helper: `CI_0` vertices avoid `S.sites` whenever the nest has at least 2 cycles. -/
lemma ci0_misses_sites {S : Society} {R : Rendition} (T : TracedMap S R)
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {hs : 0 < s} (hs2 : 2 ≤ s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {z : ℕ}
    (hz : z ∈ (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts) :
    z ∉ S.sites := by
  let r1 : Fin s := ⟨1, by wr_omega⟩
  have hlt : (⟨0, hs⟩ : Fin s) < r1 := Fin.mk_lt_mk.mpr (by wr_omega)
  have hpart := (T.lemma_10_3_part1 hR hCyl arcChoice hN hlt).1
  have hnotO : z ∉ (T.outerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r1) (hN.avoids_center r1))).verts := fun h =>
    Set.disjoint_left.mp hpart hz (Or.inl h)
  obtain ⟨_, _, _, _, _, _, hsites, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r1) (hN.avoids_center r1)) (hN.separates r1)
  exact fun hs' => hnotO (hsites z hs')

/-- Pure helper: orienting each path preserves total encoded transaction length. -/
private lemma orientedTx_encode_length {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y P.paths.length) :
    (Transaction.encode ⟨List.ofFn D.pO⟩).length = P.encode.length := by
  have hpath_len : ∀ q : Path, q.reverse.encode.length = q.encode.length := fun q => by
    simp [Path.encode, Path.reverse, encList]
  have hlen_eq : ∀ i : Fin P.paths.length, (D.pO i).encode.length = (P.paths[i.1]'i.2).encode.length := by
    intro i
    rcases D.hpO_eq i with h | h
    · rw [h]
    · rw [h]; exact hpath_len _
  have hflat : ((List.ofFn D.pO).flatMap Path.encode).length = (P.paths.flatMap Path.encode).length := by
    have h1 : ∀ (l : List Path), (l.flatMap Path.encode).length = (l.map fun q => q.encode.length).sum := by
      intro l; induction l with | nil => simp | cons a t ih => simp [ih]
    rw [h1, h1]
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    exact hlen_eq ⟨i, by simpa using hi2⟩
  simp only [Transaction.encode, List.length_cons, hflat]

/-- Pure helper: a slice of `List.ofFn D.pO` equals `List.ofFn` on the shifted indices. -/
lemma ofFn_drop_take_eq {α : Type*} {n : ℕ} (f : Fin n → α) {lo len : ℕ}
    (h : lo + len ≤ n) :
    ((List.ofFn f).drop lo).take len =
      List.ofFn fun t : Fin len => f ⟨lo + t.1, by wr_omega⟩ := by
  refine List.ext_getElem (by simp; wr_omega) fun i hi1 hi2 => ?_
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

/-- Pure helper: `(p - 3) * (p - 4) / 2 < p ^ 3` for `5 ≤ p`. -/
lemma ft_c_lt_p3 {p : ℕ} (hp : 5 ≤ p) : (p - 3) * (p - 4) / 2 < p ^ 3 := by
  have h1 : (p - 3) * (p - 4) ≤ p * p := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have h2 : p * p ≤ p * p * p := Nat.le_mul_of_pos_right _ (by wr_omega)
  have h3 : p ^ 3 = p * p * p := by simp [pow_succ]
  have h4 : (p - 3) * (p - 4) / 2 < (p - 3) * (p - 4) := by
    have := Nat.mul_le_mul (show 2 ≤ p - 3 by wr_omega) (show 1 ≤ p - 4 by wr_omega); wr_omega
  wr_omega

/-- Pure helper: for a valid society, `S.sites.length ≤ S.graph.n`. -/
lemma valid_society_sites_le_n {S : Society} (hS : S.IsValid) :
    S.sites.length ≤ S.graph.n := by
  have hsub : S.sites.toFinset ⊆ Finset.range S.graph.n := fun v hv =>
    Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hS.2.1, Finset.card_range] at hcard
  exact hcard

/-- Pure helper: `subSlice l lo hi` has `Nodup` whenever `l.Nodup`. -/
lemma subSlice_nodup {l : List ℕ} (h : l.Nodup) (lo hi : ℕ) :
    (subSlice l lo hi).Nodup :=
  (subSlice_sublist l lo hi).nodup h

/-- Pure helper: `subSlice l lo hi` preserves relative `idxOf` ordering for elements inside it. -/
lemma subSlice_idxOf_eq {l : List ℕ} (hnd : l.Nodup) {lo hi : ℕ} (hlo : lo ≤ hi)
    (hhi : hi < l.length) {v : ℕ} (_hv : v ∈ l) (hv1 : lo ≤ l.idxOf v) (hv2 : l.idxOf v ≤ hi) :
    (subSlice l lo hi).idxOf v = l.idxOf v - lo := by
  let idx := l.idxOf v
  have hlt_sub : idx - lo < (subSlice l lo hi).length := by
    simp only [subSlice, List.length_take, List.length_drop]; wr_omega
  have hget : (subSlice l lo hi)[idx - lo]'hlt_sub = v := by
    simp only [subSlice, List.getElem_take, List.getElem_drop]
    have hadd : lo + (idx - lo) = idx := by wr_omega
    simp only [hadd, idx, List.getElem_idxOf]
  have hnd_s : (subSlice l lo hi).Nodup := subSlice_nodup hnd lo hi
  have hidx_eq := List.Nodup.idxOf_getElem hnd_s (idx - lo) hlt_sub
  rwa [hget] at hidx_eq

/-! ## 1. Candidate block search loop `flatFindGoodBlock` -/

/-- Time budget for `flatFindGoodBlock` (at most `c < p^3` calls to `flatTestBlockIsoAndFlat`). -/
def flatFindGoodBlockCost (C_disk p n m sLen txLen : ℕ) : ℕ :=
  p ^ 3 * (flatBlockTestCost C_disk n m sLen txLen + 100) + 200

/-- Heap words reserved for `flatFindGoodBlock` (`p^3` test slots of `C_disk * (n + m + sLen + 1)`). -/
def flatTransHeapSlot (C_disk n m sLen p : ℕ) : ℕ :=
  p ^ 3 * (C_disk * (n + m + sLen + 1))

/-- Iterate through the first `c = (p - 3) * (p - 4) / 2` clean blocks in `starts`, testing each
block `[starts[k] + 20 .. starts[k] + 20 + w')` with `testBlockP` until the first isolated flat
block is found. Writes its starting index `winLo = starts[k*] + 20` to `winOut`, leaves
`flatBlockHitOut` in `outBuf`, and returns `newHp`. -/
wram_def flatFindGoodBlock (testBlockP : ℕ)
    (g, o, nb, sp, sLen, xp, xLen, yp, yLen, txWork, mZ, starts, pParam, wPrime, outBuf, blkScr, winOut, curHp) {
  c := (pParam - 3) * (pParam - 4) / 2
  found := 0
  hp := curHp
  sk := 0
  lo := 0
  hi := 0
  for k in 0 .. c {
    if found == 0 {
      sk := mem[starts + k]
      lo := sk + 20
      hi := lo + wPrime
      hp := testBlockP(g, o, nb, sp, sLen, xp, xLen, yp, yLen, txWork, lo, hi, mZ, outBuf, blkScr, hp)
      if mem[outBuf + 2] {
        mem[winOut] := lo
        found := 1
      }
    }
  }
  return hp
}

/-- Ghost input bundle for `flatFindGoodBlock`. -/
structure FlatFindGoodInput extends FlatJumpElimInput where
  M_Z : List ℕ
  starts : List ℕ
  𝒴 : Finset (Fin P.paths.length)
  rem : ℕ

/-- Bundled pure preconditions for `flatFindGoodBlock` (opaque `structure` for O(1) `sep_step`). -/
structure FlatFindGoodPre (x : FlatFindGoodInput) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    let pw := x.P.paths.length
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => x.M_Z.getD v 0 ≠ 0
    x.S.IsValid ∧ x.R.IsCylindrical ∧
    IsOrthogonalPlanarTransaction x.T x.hR x.arcChoice x.hs x.hN x.P x.X x.Y ∧
    5 ≤ x.p ∧ 2 ≤ x.w' ∧ x.p + 16 ≤ x.s ∧
    97 * x.p ^ 3 * (x.w' + 40) ≤ pw ∧
    (¬ (completeGraph x.p).HasMinor x.S.graph) ∧
    x.p ^ 3 ≤ x.starts.length ∧ x.starts.length ≤ 97 * x.p ^ 3 ∧
    x.M_Z.length = x.S.graph.n ∧
    Z.card < 8 * x.p ^ 3 ∧ x.𝒴.card < 96 * x.p ^ 3 ∧
    (∀ z ∈ Z, z ∈ CI0.verts) ∧
    (∀ i : Fin pw, i ∉ x.𝒴 → ∀ v ∈ x.D.innerHVerts i, v ∉ Z) ∧
    (∀ i : Fin pw, i ∉ x.𝒴 → ∀ v ∈ (x.D.pO i).verts, v ∉ Z) ∧
    (∀ (J : List ℕ) (i₁ i₂ : Fin pw),
      IsSimplePath x.S.graph.adj J → 2 ≤ J.length →
      (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
      (∀ v ∈ pathInner J, ∀ j : Fin pw, v ∉ x.D.innerHVerts j) →
      (∃ u ∈ x.D.innerHVerts i₁, J.head? = some u) →
      (∃ v ∈ x.D.innerHVerts i₂, J.getLast? = some v) →
      SeqIndep i₁ i₂ → i₁ ∈ x.𝒴 ∧ i₂ ∈ x.𝒴) ∧
    (∀ k : Fin (x.p ^ 3), x.starts.getD k.1 0 + (x.w' + 40) ≤ pw) ∧
    (∀ k₁ k₂ : Fin (x.p ^ 3), k₁ < k₂ → x.starts.getD k₁.1 0 + (x.w' + 40) ≤ x.starts.getD k₂.1 0) ∧
    (∀ (k : Fin (x.p ^ 3)) (d : ℕ), d < x.w' + 40 → ∀ hlt : x.starts.getD k.1 0 + d < pw,
      (⟨x.starts.getD k.1 0 + d, hlt⟩ : Fin pw) ∉ x.𝒴)

/-- Shared word-size fit conditions for `flatFindGoodBlock` (planar & crosscap). -/
structure FlatFindGoodCoreFit (w C_disk : ℕ) (G : Graph) (sLen xLen yLen txLen pw p rem : ℕ)
    (g o nb sp xp yp txWork zp stPtr outBuf blkScr winOut hp : ℕ) : Prop where
  holds :
    let n := G.n
    let m := G.m
    g + G.encode.length < 2 ^ w ∧
    o + n + 1 < 2 ^ w ∧ nb + (m + m) < 2 ^ w ∧
    sp + sLen < 2 ^ w ∧ xp + xLen < 2 ^ w ∧ yp + yLen < 2 ^ w ∧
    txWork + txLen < 2 ^ w ∧ zp + n < 2 ^ w ∧
    stPtr + 97 * p ^ 3 < 2 ^ w ∧
    outBuf + flatBlockOutSpace n m sLen < 2 ^ w ∧
    blkScr + flatBlockScratchSpace n m sLen < 2 ^ w ∧
    winOut + 1 < 2 ^ w ∧
    hp + flatTransHeapSlot C_disk n m sLen p + rem < 2 ^ w ∧
    pw + 1 < 2 ^ w ∧ 3 < 2 ^ w

/-- Shared unit-indexed specification of `flatFindGoodBlock` over plain free variables. -/
def flatFindGoodBlockCoreSpec (w C_disk : ℕ) (S : Society) (sLen : ℕ) (X Y : List ℕ)
    (P_o : Transaction) (txLen pw p w' rem : ℕ) (M_Z starts : List ℕ)
    (Pre : Prop) (Post : ℕ → Prop) (HitOut : ℕ → ℕ → ℕ → Assn) : Spec Unit where
  pre := fun () args =>
    let n := S.graph.n
    let m := S.graph.m
    let startsFull := starts ++ List.replicate (97 * p ^ 3 - starts.length) 0
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ)
      (txWork : ℕ) (zp : ℕ) (stPtr : ℕ) (outBuf : ℕ) (blkScr : ℕ) (winOut : ℕ) (hp : ℕ),
    ⌜args = [g, o, nb, sp, sLen, xp, X.length, yp, Y.length, txWork, zp, stPtr,
        p, w', outBuf, blkScr, winOut, hp] ∧
      Pre ∧
      FlatFindGoodCoreFit w C_disk S.graph sLen X.length Y.length txLen pw p rem
        g o nb sp xp yp txWork zp stPtr outBuf blkScr winOut hp⌝ *
      Assn.list g S.graph.encode * Assn.adj o nb n (incNbrList S.graph) *
      Assn.list sp S.sites * Assn.list xp X * Assn.list yp Y *
      Assn.list txWork P_o.encode * Assn.list zp M_Z *
      Assn.list stPtr startsFull *
      Assn.block outBuf (flatBlockOutSpace n m sLen) *
      Assn.block blkScr (flatBlockScratchSpace n m sLen) *
      Assn.block winOut 1 *
      Assn.free hp (flatTransHeapSlot C_disk n m sLen p + rem)
  post := fun () args ret =>
    let n := S.graph.n
    let m := S.graph.m
    let startsFull := starts ++ List.replicate (97 * p ^ 3 - starts.length) 0
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ)
      (txWork : ℕ) (zp : ℕ) (stPtr : ℕ) (outBuf : ℕ) (blkScr : ℕ) (winOut : ℕ) (hp : ℕ)
      (winK : ℕ),
    let lo := starts.getD winK 0 + 20
    ⌜args = [g, o, nb, sp, sLen, xp, X.length, yp, Y.length, txWork, zp, stPtr,
        p, w', outBuf, blkScr, winOut, hp] ∧
      Post winK ∧
      ret ≤ hp + flatTransHeapSlot C_disk n m sLen p⌝ *
      Assn.list g S.graph.encode * Assn.adj o nb n (incNbrList S.graph) *
      Assn.list sp S.sites * Assn.list xp X * Assn.list yp Y *
      Assn.list txWork P_o.encode * Assn.list zp M_Z *
      Assn.list stPtr startsFull *
      HitOut outBuf ret winK *
      Assn.block blkScr (flatBlockScratchSpace n m sLen) *
      (winOut ↦ lo) *
      Assn.free ret rem

structure FlatFindGoodCoreHyp (S : Society) (sLen : ℕ) (X Y : List ℕ) (P_o : Transaction)
    (txLen pw p w' : ℕ) (M_Z starts : List ℕ) (Pre : Prop) (Post : ℕ → Prop)
    (HitOut : ℕ → ℕ → ℕ → Assn) : Prop where
  basic : Pre →
    let Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    S.IsValid ∧ S.sites.length = sLen ∧ 5 ≤ p ∧ 2 ≤ w' ∧ 97 * p ^ 3 * (w' + 40) ≤ pw ∧
    p ^ 3 ≤ starts.length ∧ starts.length ≤ 97 * p ^ 3 ∧
    M_Z.length = S.graph.n ∧ P_o.paths.length = pw ∧ P_o.encode.length = txLen ∧
    (∀ z ∈ Z, z ∉ S.sites) ∧ (∀ v ∈ X, v ∈ S.sites) ∧ (∀ v ∈ Y, v ∈ S.sites) ∧
    X.Nodup ∧ Y.Nodup ∧
    (∀ q ∈ P_o.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < S.graph.n) ∧ (∀ e ∈ q.edges, e < S.graph.m)) ∧
    (∀ k : Fin (p ^ 3), starts.getD k.1 0 + (w' + 40) ≤ pw)
  blk_ok : Pre → ∀ k < (p - 3) * (p - 4) / 2,
    let Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety S Z
    let lo := starts.getD k 0 + 20
    let hi := lo + w'
    let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
    let Plo := P_o.paths.getD lo ⟨[], []⟩
    let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
    let YQ := subSlice Y (Y.idxOf Phi.last) (Y.idxOf Plo.last)
    lo + 1 < hi ∧ hi ≤ pw ∧ (XQ ++ YQ).Nodup ∧
    Plo.first ∈ X ∧ Phi.first ∈ X ∧ X.idxOf Plo.first ≤ X.idxOf Phi.first ∧
    Phi.last ∈ Y ∧ Plo.last ∈ Y ∧ Y.idxOf Phi.last ≤ Y.idxOf Plo.last ∧
    (∀ q ∈ Q_orig.paths, ∀ v ∈ q.verts, v ∉ Z) ∧
    (∀ q ∈ Q_orig.paths, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) ∧
    IsPlanarWithSegments SZ (canonicalLiftTx S.graph Z Q_orig) XQ YQ
  ex_good : Pre → ∃ k : Fin ((p - 3) * (p - 4) / 2),
    let Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety S Z
    let lo := starts.getD k.1 0 + 20
    let hi := lo + w'
    let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
    let Plo := P_o.paths.getD lo ⟨[], []⟩
    let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
    let YQ := subSlice Y (Y.idxOf Phi.last) (Y.idxOf Plo.last)
    IsIsolatedTransaction SZ (canonicalLiftTx S.graph Z Q_orig) XQ YQ ∧
    IsFlatTransaction SZ (canonicalLiftTx S.graph Z Q_orig) XQ YQ
  mkPost : Pre → ∀ winK < (p - 3) * (p - 4) / 2,
    let Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety S Z
    let lo := starts.getD winK 0 + 20
    let hi := lo + w'
    let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
    let Plo := P_o.paths.getD lo ⟨[], []⟩
    let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
    let YQ := subSlice Y (Y.idxOf Phi.last) (Y.idxOf Plo.last)
    IsIsolatedTransaction SZ (canonicalLiftTx S.graph Z Q_orig) XQ YQ →
    IsFlatTransaction SZ (canonicalLiftTx S.graph Z Q_orig) XQ YQ →
    Post winK
  hit_eq : Pre → ∀ winK < (p - 3) * (p - 4) / 2, ∀ outBuf newHp,
    let Z : Finset ℕ := (Finset.range S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let lo := starts.getD winK 0 + 20
    let hi := lo + w'
    let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
    let Plo := P_o.paths.getD lo ⟨[], []⟩
    let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
    let YQ := subSlice Y (Y.idxOf Phi.last) (Y.idxOf Plo.last)
    flatBlockHitOut outBuf newHp S Z (canonicalLiftTx S.graph Z Q_orig) XQ YQ =
      HitOut outBuf newHp winK

/-- Dynamic output + `winOut` state carried across iterations of `flatFindGoodBlock`. -/
private def flatGoodLoopMem (outBuf winOut curHp : ℕ) (S : Society) (Z : Finset ℕ)
    (P_o : Transaction) (X Y starts : List ℕ) (w' found winK : ℕ) : Assn :=
  if found = 1 then
    let lo := starts.getD winK 0 + 20
    let hi := lo + w'
    let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
    let Q := canonicalLiftTx S.graph Z Q_orig
    let Plo := P_o.paths.getD lo ⟨[], []⟩
    let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
    let YQ := subSlice Y (Y.idxOf Phi.last) (Y.idxOf Plo.last)
    flatBlockHitOut outBuf curHp S Z Q XQ YQ * (winOut ↦ lo)
  else
    Assn.block outBuf (flatBlockOutSpace S.graph.n S.graph.m S.sites.length) * Assn.block winOut 1

set_option maxHeartbeats 1200000 in
theorem flatFindGoodBlock_meets_core {w C_disk : ℕ} {prog : Program} {f testBlockP : ℕ}
    {S : Society} {sLen : ℕ} {X Y : List ℕ} {P_o : Transaction}
    {txLen pw p w' rem : ℕ} {M_Z starts : List ℕ}
    {Pre : Prop} {Post : ℕ → Prop} {HitOut : ℕ → ℕ → ℕ → Assn}
    (hp : prog.procs[f]? = some (flatFindGoodBlock testBlockP))
    (htest : Meets w prog testBlockP ((flatTestBlockIsoAndFlatSpec w C_disk).withCost fun x _ =>
      flatBlockTestCost C_disk x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length))
    (hhyp : FlatFindGoodCoreHyp S sLen X Y P_o txLen pw p w' M_Z starts Pre Post HitOut) :
    Meets w prog f ((flatFindGoodBlockCoreSpec w C_disk S sLen X Y P_o txLen pw p w' rem M_Z starts Pre Post HitOut).withCost
      fun _ _ => flatFindGoodBlockCost C_disk p S.graph.n S.graph.m sLen txLen) := by
  sep_enter _ with hPre hFit
  have hF0 := hFit.holds; dsimp only at hF0
  obtain ⟨hS, hsLen_eq, hp5, hw'2, horder, hst_ge, hst_le, hMZlen, hP_o_len, hP_o_enc,
    hZ_sites, hXsub, hYsub, hXnd, hYnd, hPo_paths, hst_hi⟩ := hhyp.basic hPre
  subst hsLen_eq
  obtain ⟨hgfit, hofit, hnbfit, hspfit, hxpfit, hypfit, htxfit, hzpfit, hstfit,
    houtfit, hscrfit, hwinfit, hhpfit, hpwfit, hw3⟩ := hF0
  let n := S.graph.n
  let m := S.graph.m
  let sLen := S.sites.length
  let Z : Finset ℕ := (Finset.range n).filter fun v => M_Z.getD v 0 ≠ 0
  let SZ := deleteVertsSociety S Z
  let startsFull := starts ++ List.replicate (97 * p ^ 3 - starts.length) 0
  let c := (p - 3) * (p - 4) / 2
  let slot := C_disk * (n + m + sLen + 1)
  have hc_lt : c < p ^ 3 := ft_c_lt_p3 hp5
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_pos : 125 ≤ p ^ 3 := by
    calc 125 = 5 * 5 * 5 := rfl
      _ ≤ p * p * p := Nat.mul_le_mul (Nat.mul_le_mul hp5 hp5) hp5
      _ = p ^ 3 := hp3_eq.symm
  have hpw_ge : 97 * p ^ 3 ≤ pw := by
    have : 97 * p ^ 3 * 1 ≤ 97 * p ^ 3 * (w' + 40) := Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have hstFull_len : startsFull.length = 97 * p ^ 3 := by
    simp only [startsFull, List.length_append, List.length_replicate]; wr_omega
  have hMZ_set : Wram.markSet M_Z = (Z : Set ℕ) := by
    ext v; unfold Wram.markSet
    simp only [Set.mem_ofPred_eq, Z, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by wr_omega, h2⟩
  have hXle : X.length ≤ sLen := by
    have h1 : X.toFinset ⊆ S.sites.toFinset := fun v hv => List.mem_toFinset.mpr (hXsub v (List.mem_toFinset.mp hv))
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hXnd, List.toFinset_card_of_nodup hS.2.1] at h2; exact h2
  have hYle : Y.length ≤ sLen := by
    have h1 : Y.toFinset ⊆ S.sites.toFinset := fun v hv => List.mem_toFinset.mpr (hYsub v (List.mem_toFinset.mp hv))
    have h2 := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hYnd, List.toFinset_card_of_nodup hS.2.1] at h2; exact h2
  have hex_good := hhyp.ex_good hPre
  -- Arithmetic bounds for `c := (p - 3) * (p - 4) / 2`
  have hp_fit : p < 2 ^ w := by
    have : p ≤ p ^ 3 := by rw [hp3_eq]; wr_nlinarith
    wr_omega
  have hprod_lt : (p - 3) * (p - 4) < 2 ^ w := by
    have h1 : (p - 3) * (p - 4) ≤ p * p := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    have h2 : p * p ≤ p * p * p := Nat.le_mul_of_pos_right _ (by wr_omega)
    rw [← hp3_eq] at h2; wr_omega
  have hc_lt_w : c < 2 ^ w := by wr_omega
  -- Step through initialization: `c, found, hp, sk, lo, hi`
  sep_step -- c
  have hc1_eq : c_1 = c := hc_1; subst hc1_eq
  sep_step -- found := 0
  sep_step -- hp := curHp
  sep_step -- sk := 0
  sep_step -- lo := 0
  sep_step -- hi := 0
  have hinit_mem : Assn.block outBuf (flatBlockOutSpace n m sLen) * Assn.block winOut 1 =
      flatGoodLoopMem outBuf winOut hp_1 S Z P_o X Y starts w' 0 0 := by
    simp [flatGoodLoopMem, n, m, sLen]
  sep_apply hinit_mem
  have hslot_le : c * slot ≤ flatTransHeapSlot C_disk n m sLen p :=
    Nat.mul_le_mul_right slot (le_of_lt hc_lt)
  let stepCost := flatBlockTestCost C_disk n m sLen txLen + 80
  let loopInvP (k found curHp' winK avail : ℕ) : Prop :=
    k ≤ c ∧ (found = 0 ∨ found = 1) ∧
    (c - k) * slot ≤ avail ∧ curHp' + avail ≤ hp_1 + flatTransHeapSlot C_disk n m sLen p ∧
    (found = 0 → ∀ j < k,
      let lo := starts.getD j 0 + 20
      let hi := lo + w'
      let Plo := P_o.paths.getD lo ⟨[], []⟩
      let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
      let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
      let YQ := subSlice Y (Y.idxOf Phi.last) (Y.idxOf Plo.last)
      ¬ (IsIsolatedTransaction SZ (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop lo).take (hi - lo)⟩) XQ YQ ∧
         IsFlatTransaction SZ (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop lo).take (hi - lo)⟩) XQ YQ)) ∧
    (found = 1 → winK < k ∧
      let lo := starts.getD winK 0 + 20
      let hi := lo + w'
      let Plo := P_o.paths.getD lo ⟨[], []⟩
      let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
      let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
      let YQ := subSlice Y (Y.idxOf Phi.last) (Y.idxOf Plo.last)
      IsIsolatedTransaction SZ (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop lo).take (hi - lo)⟩) XQ YQ ∧
      IsFlatTransaction SZ (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop lo).take (hi - lo)⟩) XQ YQ)
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let found := st.1
    let curHp' := st.2.1
    let sk_t := st.2.2.1
    let lo_t := st.2.2.2.1
    let hi_t := st.2.2.2.2.1
    let winK := st.2.2.2.2.2.1
    let avail := st.2.2.2.2.2.2
    ⟨[g, o, nb, sp, sLen, xp, X.length, yp, Y.length, txWork, zp, stPtr, p, w',
        outBuf, blkScr, winOut, hp_1, c, found, curHp', sk_t, lo_t, hi_t, k],
      loopInvP k found curHp' winK avail,
      (c - k) * stepCost + 20,
      [Assn.list g S.graph.encode, Assn.adj o nb n (incNbrList S.graph),
       Assn.list sp S.sites, Assn.list xp X, Assn.list yp Y,
       Assn.list txWork P_o.encode, Assn.list zp M_Z, Assn.list stPtr startsFull,
       Assn.block blkScr (flatBlockScratchSpace n m sLen),
       flatGoodLoopMem outBuf winOut curHp' S Z P_o X Y starts w' found winK,
       Assn.free curHp' (avail + rem)]⟩)
    with ⟨found, curHp', sk_t, lo_t, hi_t, winK, avail⟩
  · -- Loop body at iteration `k < c`
    obtain ⟨hk_le, hf01, havail_ge, hhp_le, hf0, hf1⟩ := hinv
    have hck_pos : 1 ≤ c - k := by wr_omega
    have hck_eq : c - k = 1 + (c - (k + 1)) := by wr_omega
    have hstep_cost : (c - k) * stepCost = stepCost + (c - (k + 1)) * stepCost := by
      rw [hck_eq, Nat.add_mul, one_mul]
    have hslot_ge : slot ≤ avail := by
      have : 1 * slot ≤ (c - k) * slot := Nat.mul_le_mul_right slot hck_pos
      wr_omega
    have hslot_rem : (c - (k + 1)) * slot ≤ avail - slot := by
      have : (c - k) * slot = slot + (c - (k + 1)) * slot := by rw [hck_eq, Nat.add_mul, one_mul]
      wr_omega
    sep_step -- if found == 0
    · -- `found = 0`: test block `k`
      have hfound0 : found = 0 := hcond
      subst hfound0
      have hmem0 : flatGoodLoopMem outBuf winOut curHp' S Z P_o X Y starts w' 0 winK =
          Assn.block outBuf (flatBlockOutSpace n m sLen) * Assn.block winOut 1 := by
        simp [flatGoodLoopMem, n, m, sLen]
      sep_apply hmem0
      have hk_st : k < startsFull.length := by wr_omega
      have hst_get : startsFull[k]'hk_st = starts.getD k 0 := by
        have hk_s : k < starts.length := by wr_omega
        simp only [startsFull, List.getElem_append_left hk_s, List.getD_eq_getElem _ _ hk_s]
      obtain ⟨hlo_lt_hi, hhi_le_pw, hXYnd_k, hPloX_k, hPhiX_k, hXord_k, hPhiY_k, hPloY_k,
        hYord_k, hQnoZ_k, hQpaths_k, hPl_k⟩ := hhyp.blk_ok hPre k hhi
      have hsk_hi := hst_hi ⟨k, by wr_omega⟩
      have hlo_fit : starts.getD k 0 + 20 < 2 ^ w := by wr_omega
      have hhi_fit : starts.getD k 0 + 20 + w' < 2 ^ w := by wr_omega
      sep_step -- sk := mem[starts + k]
      simp only [hst_get]
      sep_step -- lo := sk + 20
      sep_step -- hi := lo + wPrime
      have hfree_eq : avail + rem = slot + ((avail - slot) + rem) := by wr_omega
      have hfree_rw : Assn.free curHp' (avail + rem) =
          Assn.free curHp' (slot + ((avail - slot) + rem)) := by rw [hfree_eq]
      sep_apply hfree_rw
      have hhp_test : curHp' + slot + ((avail - slot) + rem) < 2 ^ w := by
        dsimp only [n, m, sLen] at hhp_le ⊢; wr_omega
      have htx_fit' : txWork + P_o.encode.length < 2 ^ w := by rw [hP_o_enc]; exact htxfit
      sep_step from (⟨S, Z, X, Y, P_o, starts.getD k 0 + 20, starts.getD k 0 + 20 + w', M_Z,
          (avail - slot) + rem⟩ : BlockTestInput) with _ _ hfl01 hfl_iff hnewHp_le
      rcases hfl01 with rfl | rfl
      · -- Miss (`flag = 0`)
        rw [ite_eq_right (by wr_omega)]
        sep_step
        sep_step
        sep_apply (flatTestOutMiss_collapse outBuf n m sLen)
        have hmem_back : Assn.block outBuf (flatBlockOutSpace n m sLen) * Assn.block winOut 1 =
            flatGoodLoopMem outBuf winOut hp_2 S Z P_o X Y starts w' 0 winK := by
          simp [flatGoodLoopMem, n, m, sLen]
        sep_apply hmem_back
        have hnot_k : ¬ (IsIsolatedTransaction SZ
            (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20))⟩)
            (subSlice X (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).first)
              (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).first))
            (subSlice Y (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).last)
              (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).last)) ∧
            IsFlatTransaction SZ
            (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20))⟩)
            (subSlice X (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).first)
              (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).first))
            (subSlice Y (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).last)
              (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).last))) :=
          fun h => absurd (hfl_iff.mpr h) (by wr_omega)
        have hf0_next : ∀ j < k + 1,
            let lo := starts.getD j 0 + 20
            let hi := lo + w'
            let Plo := P_o.paths.getD lo ⟨[], []⟩
            let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
            let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
            let YQ := subSlice Y (Y.idxOf Phi.last) (Y.idxOf Plo.last)
            ¬ (IsIsolatedTransaction SZ (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop lo).take (hi - lo)⟩) XQ YQ ∧
               IsFlatTransaction SZ (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop lo).take (hi - lo)⟩) XQ YQ) := by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hf0 rfl j hlt
          · exact hnot_k
        have hhp_next : hp_2 + (avail - slot) ≤ hp_1 + flatTransHeapSlot C_disk n m sLen p := by
          dsimp only [slot, n, m, sLen] at hnewHp_le hslot_ge hhp_le ⊢; wr_omega
        sep_exists (0, hp_2, starts.getD k 0, starts.getD k 0 + 20, starts.getD k 0 + 20 + w', winK, avail - slot)
        · have hz : ((c : ℤ) - k) * stepCost - ((c : ℤ) - ((k : ℤ) + 1)) * stepCost = stepCost := by ring
          rw [hP_o_enc] at *
          push_cast at hz ⊢
          dsimp only [stepCost, n, m, sLen] at hz ⊢; wr_omega
        · exact ⟨by wr_omega, Or.inl rfl, hslot_rem, hhp_next, fun _ => hf0_next, fun h => by wr_omega⟩
      · -- Hit (`flag = 1`)
        have hIsoFlat := hfl_iff.mp rfl
        rw [ite_eq_left rfl]
        sep_apply (flatBlockHitOut_pull_flag outBuf hp_2 S Z _ _ _)
        sep_step
        sep_apply (flatBlockHitOut_pull_flag outBuf hp_2 S Z _ _ _).symm
        have hwin_un : Assn.block winOut 1 = ⨆ v, (winOut ↦ v) * Assn.block (winOut + 1) 0 :=
          Assn.block_succ winOut 0
        sep_apply hwin_un; simp only [Assn.block_zero]
        sep_step
        sep_step
        have hmem_hit : flatBlockHitOut outBuf hp_2 S Z
              (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop (starts.getD k 0 + 20)).take (starts.getD k 0 + 20 + w' - (starts.getD k 0 + 20))⟩)
              (subSlice X (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).first)
                (X.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).first))
              (subSlice Y (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20 + w' - 1) ⟨[], []⟩).last)
                (Y.idxOf (P_o.paths.getD (starts.getD k 0 + 20) ⟨[], []⟩).last)) *
            (winOut ↦ (starts.getD k 0 + 20)) =
            flatGoodLoopMem outBuf winOut hp_2 S Z P_o X Y starts w' 1 k := by
          simp [flatGoodLoopMem]
        sep_apply hmem_hit
        have hhp_next : hp_2 + (avail - slot) ≤ hp_1 + flatTransHeapSlot C_disk n m sLen p := by
          dsimp only [slot, n, m, sLen] at hnewHp_le hslot_ge hhp_le ⊢; wr_omega
        sep_exists (1, hp_2, starts.getD k 0, starts.getD k 0 + 20, starts.getD k 0 + 20 + w', k, avail - slot)
        · have hz : ((c : ℤ) - k) * stepCost - ((c : ℤ) - ((k : ℤ) + 1)) * stepCost = stepCost := by ring
          rw [hP_o_enc] at *
          push_cast at hz ⊢
          dsimp only [stepCost, n, m, sLen] at hz ⊢; wr_omega
        · exact ⟨by wr_omega, Or.inr rfl, hslot_rem, hhp_next, fun h => by wr_omega, fun _ => ⟨by wr_omega, hIsoFlat⟩⟩
    · -- `found ≠ 0` (`found = 1`): skip
      have hfound1 : found = 1 := by wr_omega
      subst hfound1
      have ⟨hwinK_lt, hwinK_good⟩ := hf1 rfl
      have havail_next : (c - (k + 1)) * slot ≤ avail := le_trans (Nat.mul_le_mul_right slot (by wr_omega)) havail_ge
      sep_step
      exact ⟨by wr_omega, Or.inr rfl, havail_next, hhp_le, fun h => by wr_omega, fun _ => ⟨by wr_omega, hwinK_good⟩⟩
  · -- After loop (`k = c`): `found = 0` contradicts `hex_good`, so `found = 1`!
    obtain ⟨_, hf01, _, hhp_le, hf0, hf1⟩ := hinv
    have hfound1 : found = 1 := by
      rcases hf01 with rfl | rfl
      · rcases hex_good with ⟨k0, hI0, hF0⟩
        exact (hf0 rfl k0.1 k0.2 ⟨hI0, hF0⟩).elim
      · rfl
    subst hfound1
    obtain ⟨hwinK_lt, hIsoW, hFlatW⟩ := hf1 rfl
    have hPostW := hhyp.mkPost hPre winK hwinK_lt hIsoW hFlatW
    have hmem_un : flatGoodLoopMem outBuf winOut curHp' S Z P_o X Y starts w' 1 winK =
        flatBlockHitOut outBuf curHp' S Z
          (canonicalLiftTx S.graph Z ⟨(P_o.paths.drop (starts.getD winK 0 + 20)).take (starts.getD winK 0 + 20 + w' - (starts.getD winK 0 + 20))⟩)
          (subSlice X (X.idxOf (P_o.paths.getD (starts.getD winK 0 + 20) ⟨[], []⟩).first)
            (X.idxOf (P_o.paths.getD (starts.getD winK 0 + 20 + w' - 1) ⟨[], []⟩).first))
          (subSlice Y (Y.idxOf (P_o.paths.getD (starts.getD winK 0 + 20 + w' - 1) ⟨[], []⟩).last)
            (Y.idxOf (P_o.paths.getD (starts.getD winK 0 + 20) ⟨[], []⟩).last)) *
        (winOut ↦ (starts.getD winK 0 + 20)) := by
      simp [flatGoodLoopMem]
    sep_apply hmem_un
    sep_apply (hhyp.hit_eq hPre winK hwinK_lt outBuf curHp')
    have hfree_drop : Assn.free curHp' (avail + rem) =
        Assn.free curHp' rem * Assn.free (curHp' + rem) avail := by
      rw [Nat.add_comm, ft_free_split]
    sep_apply hfree_drop
    dsimp only [n, m, sLen] at hhp_le
    sep_run
  · -- Init credits (`k = 0`)
    have hc_mul : c * (stepCost + 20) ≤ p ^ 3 * (stepCost + 20) :=
      Nat.mul_le_mul_right (stepCost + 20) (le_of_lt hc_lt)
    have hsplit1 : c * (stepCost + 20) = c * stepCost + 20 * c := by ring
    have hsplit2 : p ^ 3 * (stepCost + 20) = p ^ 3 * (flatBlockTestCost C_disk n m sLen txLen + 100) := by
      dsimp only [stepCost]
    dsimp only [flatFindGoodBlockCost, stepCost, n, m, sLen] at hc_mul hsplit1 hsplit2 ⊢
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
    wr_omega
  · -- Init fact (`k = 0`)
    exact ⟨Nat.zero_le c, Or.inl rfl, hslot_le, le_rfl, fun _ j hj => by wr_omega, fun h => by wr_omega⟩

/-- Bundled word-size fit conditions for `flatFindGoodBlock`. -/
abbrev FlatFindGoodFit (w C_disk : ℕ) (x : FlatFindGoodInput) :=
  FlatFindGoodCoreFit w C_disk x.S.graph x.S.sites.length x.X.length x.Y.length
    x.P.encode.length x.P.paths.length x.p x.rem

/-- Bundled postcondition witness of `flatFindGoodBlock`. -/
structure FlatFindGoodPost (x : FlatFindGoodInput) (winK : ℕ) : Prop where
  holds :
    let pw := x.P.paths.length
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => x.M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety x.S Z
    let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
    let lo := x.starts.getD winK 0 + 20
    let hi := lo + x.w'
    let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
    let Q := canonicalLiftTx x.S.graph Z Q_orig
    let Plo := P_o.paths.getD lo ⟨[], []⟩
    let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
    winK < (x.p - 3) * (x.p - 4) / 2 ∧
    lo + x.w' ≤ pw ∧
    IsPlanarWithSegments SZ Q XQ YQ ∧
    IsIsolatedTransaction SZ Q XQ YQ ∧
    IsFlatTransaction SZ Q XQ YQ

def flatFindGoodBlockSpec (w C_disk : ℕ) : Spec FlatFindGoodInput where
  pre := fun x =>
    (flatFindGoodBlockCoreSpec w C_disk x.S x.S.sites.length x.X x.Y ⟨List.ofFn x.D.pO⟩
      x.P.encode.length x.P.paths.length x.p x.w' x.rem x.M_Z x.starts
      (FlatFindGoodPre x) (FlatFindGoodPost x)
      (fun outBuf ret winK =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => x.M_Z.getD v 0 ≠ 0
        let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
        let lo := x.starts.getD winK 0 + 20
        let hi := lo + x.w'
        let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
        let Plo := P_o.paths.getD lo ⟨[], []⟩
        let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig)
          (subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first))
          (subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)))).pre ()
  post := fun x =>
    (flatFindGoodBlockCoreSpec w C_disk x.S x.S.sites.length x.X x.Y ⟨List.ofFn x.D.pO⟩
      x.P.encode.length x.P.paths.length x.p x.w' x.rem x.M_Z x.starts
      (FlatFindGoodPre x) (FlatFindGoodPost x)
      (fun outBuf ret winK =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => x.M_Z.getD v 0 ≠ 0
        let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
        let lo := x.starts.getD winK 0 + 20
        let hi := lo + x.w'
        let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
        let Plo := P_o.paths.getD lo ⟨[], []⟩
        let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig)
          (subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first))
          (subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)))).post ()

private lemma flatFindGood_blk_info (x : FlatFindGoodInput) (hPre : FlatFindGoodPre x) :
    let n := x.S.graph.n
    let m := x.S.graph.m
    let pw := x.P.paths.length
    let Z : Finset ℕ := (Finset.range n).filter fun v => x.M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety x.S Z
    let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
    let c := (x.p - 3) * (x.p - 4) / 2
    (∀ k < c,
      let lo := x.starts.getD k 0 + 20
      let hi := lo + x.w'
      let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
      let Plo := P_o.paths.getD lo ⟨[], []⟩
      let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
      let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
      let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
      lo + 1 < hi ∧ hi ≤ pw ∧ (XQ ++ YQ).Nodup ∧
      Plo.first ∈ x.X ∧ Phi.first ∈ x.X ∧ x.X.idxOf Plo.first ≤ x.X.idxOf Phi.first ∧
      Phi.last ∈ x.Y ∧ Plo.last ∈ x.Y ∧ x.Y.idxOf Phi.last ≤ x.Y.idxOf Plo.last ∧
      (∀ q ∈ Q_orig.paths, ∀ v ∈ q.verts, v ∉ Z) ∧
      (∀ q ∈ Q_orig.paths, q.IsPathIn x.S.graph {v | v < n} {e | e < m}) ∧
      IsPlanarWithSegments SZ (canonicalLiftTx x.S.graph Z Q_orig) XQ YQ) ∧
    (∃ k : Fin c,
      let lo := x.starts.getD k.1 0 + 20
      let hi := lo + x.w'
      let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
      let Plo := P_o.paths.getD lo ⟨[], []⟩
      let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
      let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
      let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
      IsIsolatedTransaction SZ (canonicalLiftTx x.S.graph Z Q_orig) XQ YQ ∧
      IsFlatTransaction SZ (canonicalLiftTx x.S.graph Z Q_orig) XQ YQ) := by
  obtain ⟨hS, hCyl, hOT, hp5, hw'2, hps, horder, hnoKp, hst_ge, hst_le, hMZlen,
    hZcard, hYcard, hZ_CI0, hH_noZ, hpO_noZ, hno_jumps, hst_hi, hst_sep, hst_clean⟩ := hPre.holds
  let n := x.S.graph.n; let m := x.S.graph.m; let pw := x.P.paths.length
  let Z : Finset ℕ := (Finset.range n).filter fun v => x.M_Z.getD v 0 ≠ 0
  let SZ := deleteVertsSociety x.S Z
  let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
  let c := (x.p - 3) * (x.p - 4) / 2
  have hplanar : IsPlanarWithSegments x.S x.P x.X x.Y := hOT.1
  have hP_o_len : P_o.paths.length = pw := List.length_ofFn
  have hc_lt : c < x.p ^ 3 := ft_c_lt_p3 hp5
  have hXnd : x.X.Nodup := isSegmentList_nodup hS.2.1 hplanar.2.2.1
  have hYnd : x.Y.Nodup := isSegmentList_nodup hS.2.1 hplanar.2.2.2.1
  have hst_hi_pw : ∀ k : Fin c, x.starts.getD k.1 0 + (x.w' + 40) ≤ pw := fun k => hst_hi ⟨k.1, by wr_omega⟩
  let Qorig_k (k : ℕ) : Transaction :=
    let lo := x.starts.getD k 0 + 20
    ⟨(P_o.paths.drop lo).take (lo + x.w' - lo)⟩
  let Qblk_fin (k : Fin c) : Transaction := canonicalLiftTx x.S.graph Z (Qorig_k k.1)
  have hblk_full : ∀ (k : ℕ) (hk : k < c),
      let sk := x.starts.getD k 0
      let lo := sk + 20
      let hi := lo + x.w'
      let Lf : Fin pw := ⟨lo, by have h := hst_hi_pw ⟨k, hk⟩; dsimp only [lo, sk] at h ⊢; wr_omega⟩
      let Rf : Fin pw := ⟨lo + x.w' - 1, by have h := hst_hi_pw ⟨k, hk⟩; dsimp only [lo, sk] at h ⊢; wr_omega⟩
      let Plo := P_o.paths.getD lo ⟨[], []⟩
      let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
      let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
      let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
      lo + 1 < hi ∧ hi ≤ pw ∧
      XQ = x.D.subBankX Lf Rf ∧ YQ = x.D.subBankY Lf Rf ∧
      (XQ ++ YQ).Nodup ∧
      Plo.first ∈ x.X ∧ Phi.first ∈ x.X ∧ x.X.idxOf Plo.first ≤ x.X.idxOf Phi.first ∧
      Phi.last ∈ x.Y ∧ Plo.last ∈ x.Y ∧ x.Y.idxOf Phi.last ≤ x.Y.idxOf Plo.last ∧
      (∀ q ∈ (Qorig_k k).paths, ∀ v ∈ q.verts, v ∉ Z) ∧
      (∀ q ∈ (Qorig_k k).paths, q.IsPathIn x.S.graph {v | v < n} {e | e < m}) ∧
      (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths.length = x.w' ∧
      (∀ t : Fin (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths.length,
        (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t].verts =
          (x.D.pO ⟨sk + 20 + t.1, by
            have h1 := hst_hi_pw ⟨k, hk⟩; have h2 := t.2
            simp only [Qorig_k, canonicalLiftTx, List.length_map, List.length_take,
              List.length_drop, hP_o_len, Nat.add_sub_cancel_left] at h2
            wr_omega⟩).verts ∧
        (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t].first =
          x.D.xs ⟨sk + 20 + t.1, by
            have h1 := hst_hi_pw ⟨k, hk⟩; have h2 := t.2
            simp only [Qorig_k, canonicalLiftTx, List.length_map, List.length_take,
              List.length_drop, hP_o_len, Nat.add_sub_cancel_left] at h2
            wr_omega⟩ ∧
        (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t].last =
          x.D.ys ⟨sk + 20 + t.1, by
            have h1 := hst_hi_pw ⟨k, hk⟩; have h2 := t.2
            simp only [Qorig_k, canonicalLiftTx, List.length_map, List.length_take,
              List.length_drop, hP_o_len, Nat.add_sub_cancel_left] at h2
            wr_omega⟩) ∧
      IsPlanarWithSegments SZ (canonicalLiftTx x.S.graph Z (Qorig_k k)) XQ YQ := by
    intro k hk
    have hhi_k := hst_hi_pw ⟨k, hk⟩
    dsimp only at hhi_k ⊢
    let sk := x.starts.getD k 0; let lo := sk + 20; let hi := lo + x.w'
    let Lf : Fin pw := ⟨lo, by wr_omega⟩
    let Rf : Fin pw := ⟨lo + x.w' - 1, by wr_omega⟩
    have hLR : Lf < Rf := Fin.mk_lt_mk.mpr (by wr_omega)
    have hPlo : P_o.paths.getD lo ⟨[], []⟩ = x.D.pO Lf := by
      rw [List.getD_eq_getElem _ _ (by rw [hP_o_len]; wr_omega)]; simp [P_o, Lf]
    have hPhi : P_o.paths.getD (hi - 1) ⟨[], []⟩ = x.D.pO Rf := by
      rw [List.getD_eq_getElem _ _ (by rw [hP_o_len]; wr_omega)]; simp [P_o, Rf, hi]
    have hXQ_eq : subSlice x.X (x.X.idxOf (P_o.paths.getD lo ⟨[], []⟩).first)
        (x.X.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).first) = x.D.subBankX Lf Rf := by
      rw [hPlo, hPhi, x.D.hpO_first Lf, x.D.hpO_first Rf]; rfl
    have hYQ_eq : subSlice x.Y (x.Y.idxOf (P_o.paths.getD (hi - 1) ⟨[], []⟩).last)
        (x.Y.idxOf (P_o.paths.getD lo ⟨[], []⟩).last) = x.D.subBankY Lf Rf := by
      rw [hPlo, hPhi, x.D.hpO_last Lf, x.D.hpO_last Rf]; rfl
    let Qfn : Transaction :=
      ⟨List.ofFn fun t : Fin (Rf.1 - Lf.1 + 1) => x.D.pO ⟨Lf.1 + t.1, by have := Rf.2; wr_omega⟩⟩
    have hmw : Rf.1 - Lf.1 + 1 = x.w' := by dsimp only [Lf, Rf, lo, hi]; wr_omega
    have hQorig_eq : Qfn = Qorig_k k := by
      dsimp only [Qfn, Qorig_k]; simp only [Nat.add_sub_cancel_left]; congr 1
      rw [show P_o.paths = List.ofFn x.D.pO from rfl, ofFn_drop_take_eq x.D.pO (by wr_omega)]
      refine List.ext_getElem (by simp [hmw]) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn]; rfl
    have hnoZ_k : ∀ j : Fin pw, Lf ≤ j → j ≤ Rf → ∀ v ∈ (x.D.pO j).verts, v ∉ Z := by
      intro j hj1 hj2 v hv
      have hj1' : sk + 20 ≤ j.1 := hj1
      have hj2' : j.1 ≤ sk + 20 + x.w' - 1 := hj2
      have hd : j.1 - sk < x.w' + 40 := by wr_omega
      have hjlt : sk + (j.1 - sk) < x.P.paths.length := by have := j.2; dsimp only [pw] at this; wr_omega
      have hclean := hst_clean ⟨k, by wr_omega⟩ (j.1 - sk) hd hjlt
      have hjeq : (⟨sk + (j.1 - sk), hjlt⟩ : Fin x.P.paths.length) = j := Fin.ext (by dsimp only; wr_omega)
      rw [hjeq] at hclean; exact hpO_noZ j hclean v hv
    obtain ⟨hQlen_fn, hQprops_fn, hQpl_fn⟩ := canonicalLiftTx_block_planar hS x.D hplanar hLR hnoZ_k
    have hQlen : (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths.length = x.w' := by
      rw [← hQorig_eq]; dsimp only [Qfn]; wr_omega
    have hQpl : IsPlanarWithSegments SZ (canonicalLiftTx x.S.graph Z (Qorig_k k))
        (x.D.subBankX Lf Rf) (x.D.subBankY Lf Rf) := by
      rw [← hQorig_eq]; exact hQpl_fn
    have hQprops : ∀ t : Fin (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths.length,
        (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t].verts =
          (x.D.pO ⟨sk + 20 + t.1, by have := t.2; wr_omega⟩).verts ∧
        (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t].first =
          x.D.xs ⟨sk + 20 + t.1, by have := t.2; wr_omega⟩ ∧
        (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t].last =
          x.D.ys ⟨sk + 20 + t.1, by have := t.2; wr_omega⟩ := by
      intro t
      have ht' : t.1 < (canonicalLiftTx x.S.graph Z Qfn).paths.length := by rw [hQorig_eq]; exact t.2
      have hpath_eq : (canonicalLiftTx x.S.graph Z (Qorig_k k)).paths[t] =
          (canonicalLiftTx x.S.graph Z Qfn).paths[t.1]'ht' := by
        simp only [Fin.getElem_fin]; congr 1
        exact congrArg (fun q => (canonicalLiftTx x.S.graph Z q).paths) hQorig_eq.symm
      rw [hpath_eq]; exact hQprops_fn ⟨t.1, ht'⟩
    have hXYnd : (x.D.subBankX Lf Rf ++ x.D.subBankY Lf Rf).Nodup := by
      rw [List.nodup_append]
      refine ⟨subSlice_nodup hXnd _ _, subSlice_nodup hYnd _ _, fun a ha b hb hab => ?_⟩
      subst hab
      exact Set.disjoint_left.mp hplanar.2.2.2.2.1 ((subSlice_sublist x.X _ _).subset ha)
        ((subSlice_sublist x.Y _ _).subset hb)
    have hQnoZ : ∀ q ∈ (Qorig_k k).paths, ∀ v ∈ q.verts, v ∉ Z := by
      intro q hq v hv; rw [← hQorig_eq] at hq
      rcases List.mem_ofFn.mp hq with ⟨t, rfl⟩
      exact hnoZ_k ⟨Lf.1 + t.1, by have := Rf.2; wr_omega⟩
        (Fin.mk_le_mk.mpr (by dsimp only [Lf]; wr_omega))
        (Fin.mk_le_mk.mpr (by have := t.2; dsimp only [Lf, Rf]; wr_omega)) v hv
    have hQpaths : ∀ q ∈ (Qorig_k k).paths, q.IsPathIn x.S.graph {v | v < n} {e | e < m} := by
      intro q hq; rw [← hQorig_eq] at hq
      rcases List.mem_ofFn.mp hq with ⟨t, rfl⟩; exact (x.D.hpO_path _).1
    refine ⟨by wr_omega, by wr_omega, hXQ_eq, hYQ_eq, hXQ_eq ▸ hYQ_eq ▸ hXYnd,
      by rw [hPlo, x.D.hpO_first]; exact x.D.xs_mem_X Lf,
      by rw [hPhi, x.D.hpO_first]; exact x.D.xs_mem_X Rf,
      by rw [hPlo, hPhi, x.D.hpO_first, x.D.hpO_first]; exact le_of_lt (x.D.xs_idxOf_strictMono hS hplanar hLR),
      by rw [hPhi, x.D.hpO_last]; exact x.D.ys_mem_Y Rf,
      by rw [hPlo, x.D.hpO_last]; exact x.D.ys_mem_Y Lf,
      by rw [hPhi, hPlo, x.D.hpO_last, x.D.hpO_last]; exact le_of_lt (x.D.ys_idxOf_strictAnti hS hplanar hLR),
      hQnoZ, hQpaths, hQlen, hQprops, hXQ_eq.symm ▸ hYQ_eq.symm ▸ hQpl⟩
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨h1, h2, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, h16⟩ := hblk_full k hk
    exact ⟨h1, h2, h5, h6, h7, h8, h9, h10, h11, h12, h13, h16⟩
  · have hgood := x.D.exists_good_clean_block hS hCyl hOT hp5 hw'2 hps hnoKp Z x.𝒴
      (fun k => x.starts.getD k.1 0) hZ_CI0 hH_noZ hpO_noZ hno_jumps hst_hi hst_sep hst_clean
      Qblk_fin (fun k => (hblk_full k.1 k.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun k t => (hblk_full k.1 k.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t)
      (fun k => by
        obtain ⟨_, _, hXQ, hYQ, _, _, _, _, _, _, _, _, _, _, _, hPl⟩ := hblk_full k.1 k.2
        rw [hXQ, hYQ] at hPl; exact hPl)
    rcases hgood with ⟨k, hIso, hFlat⟩
    obtain ⟨_, _, hXQ, hYQ, _⟩ := hblk_full k.1 k.2
    exact ⟨k, hXQ.symm ▸ hYQ.symm ▸ hIso, hXQ.symm ▸ hYQ.symm ▸ hFlat⟩

theorem flatFindGoodBlock_meets {w C_disk : ℕ} {prog : Program} {f testBlockP : ℕ}
    (hp : prog.procs[f]? = some (flatFindGoodBlock testBlockP))
    (htest : Meets w prog testBlockP ((flatTestBlockIsoAndFlatSpec w C_disk).withCost fun x _ =>
      flatBlockTestCost C_disk x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length)) :
    Meets w prog f ((flatFindGoodBlockSpec w C_disk).withCost fun x _ =>
      flatFindGoodBlockCost C_disk x.p x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length) := by
  refine ⟨_, hp, fun x args => ?_⟩
  have hhyp : FlatFindGoodCoreHyp x.S x.S.sites.length x.X x.Y ⟨List.ofFn x.D.pO⟩
      x.P.encode.length x.P.paths.length x.p x.w' x.M_Z x.starts
      (FlatFindGoodPre x) (FlatFindGoodPost x)
      (fun outBuf ret winK =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => x.M_Z.getD v 0 ≠ 0
        let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
        let lo := x.starts.getD winK 0 + 20
        let hi := lo + x.w'
        let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
        let Plo := P_o.paths.getD lo ⟨[], []⟩
        let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig)
          (subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first))
          (subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last))) :=
    ⟨fun hPre => by
        obtain ⟨hS, hCyl, hOT, hp5, hw'2, hps, horder, _, hst_ge, hst_le, hMZlen,
          _, _, hZ_CI0, _, _, _, hst_hi, _, _⟩ := hPre.holds
        have hpl := hOT.1
        refine ⟨hS, rfl, hp5, hw'2, horder, hst_ge, hst_le, hMZlen, List.length_ofFn,
          orientedTx_encode_length x.D,
          fun z hz => ci0_misses_sites x.T hCyl x.arcChoice (by wr_omega) x.hN (hZ_CI0 z hz),
          fun v hv => isSegmentList_subset hpl.2.2.1 v hv,
          fun v hv => isSegmentList_subset hpl.2.2.2.1 v hv,
          isSegmentList_nodup hS.2.1 hpl.2.2.1,
          isSegmentList_nodup hS.2.1 hpl.2.2.2.1,
          fun q hq => by
            rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩
            have hpi := (x.D.hpO_path i).1
            exact ⟨hpi.1, hpi.2.2.2.1, fun e he => by
              rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, rfl⟩; exact (hpi.2.2.2.2 ⟨idx, hidx⟩).1⟩,
          hst_hi⟩,
      fun hPre => (flatFindGood_blk_info x hPre).1,
      fun hPre => (flatFindGood_blk_info x hPre).2,
      fun hPre winK hwinK hIso hFlat =>
        have hbi := (flatFindGood_blk_info x hPre).1 winK hwinK
        ⟨⟨hwinK, hbi.2.1, hbi.2.2.2.2.2.2.2.2.2.2.2, hIso, hFlat⟩⟩,
      fun _ _ _ _ _ => rfl⟩
  exact flatJe_tri_of_unit_meets x args hp le_rfl (fun _ => le_rfl)
    (flatFindGoodBlock_meets_core hp htest hhyp)

/-! ## 2. Top-level procedure `findFlatTransaction` -/

/-- Fixed scratch workspace size for `findFlatTransaction` (independent of `C_disk`). -/
def flatTransWorkSpace (n m sLen pw txLen r0Len p : ℕ) : ℕ :=
  txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 5 +
    flatJumpElimSpace n m pw r0Len p + flatBlockScratchSpace n m sLen

/-- Explicit computable `p`-dependent factor for time and space of `findFlatTransaction`. -/
def flatTransFactor (C_disk p : ℕ) : ℕ :=
  (2 * C_disk + 300000) * (p ^ 3 + 1)

/-- Top-level deterministic Word-RAM procedure for `[GSW, Lemma 7.1]`:
preserves all inputs read-only (`g, sp, xp, yp, tx, r0Ptr, mCI0`), writes the cut mask `M_Z` to
`mzOut`, writes the winning `w'`-path oriented original-graph subtransaction `Q_orig.encode` to
`qOut`, writes `flatBlockHitOut` (containing `XQ, YQ, M_V, M_E, origV, origE` and the bump-allocated
vortex-free disk rendition `R_st.encode`) to `outBuf`, and returns `newHp`. -/
wram_def findFlatTransaction (copyP incBuildP jumpElimP findGoodP extractTxP : ℕ)
    (g, sp, sLen, xp, xLen, yp, yLen, tx, txLen, r0Ptr, r0Len, mCI0, pParam, wPrime,
      mzOut, qOut, outBuf, ws, curHp) {
  n := mem[g]
  m := mem[g + 1]
  pw := mem[tx]
  p3 := pParam * pParam * pParam
  txWork := ws
  starts := txWork + txLen
  incBuf := starts + 97 * p3
  winOut := incBuf + n + 1 + 4 * m
  hdr := winOut + 1
  jeWs := hdr + 4
  blkScr := jeWs + 6 * n + 4 * pw + 97 * p3 + (7 + 3 * n + 4 * pw + 2 * r0Len) +
    2 * (21 * n + 9 * m + 8) + (10 * n + 9 * m + 5)
  unused := copyP(tx, txWork, txLen)
  unused := incBuildP(g, incBuf)
  unused := jumpElimP(g, txWork, xp, xLen, r0Ptr, r0Len, mCI0, pParam, wPrime, mzOut, starts, jeWs)
  newHp := findGoodP(g, incBuf, incBuf + n + 1, sp, sLen, xp, xLen, yp, yLen,
    txWork, mzOut, starts, pParam, wPrime, outBuf, blkScr, winOut, curHp)
  winLo := mem[winOut]
  unused := extractTxP(txWork, winLo, winLo + wPrime, qOut, hdr)
  return newHp
}

/-- Ghost input bundle for `findFlatTransaction`. -/
structure FlatTransInput extends FlatJumpElimInput where
  rem : ℕ

/-- Bundled graph-theoretic preconditions of `findFlatTransaction` (exact hypotheses of
`find_flat_transaction` plus the `M_CI0` mask representation). -/
structure FlatTransPre (x : FlatTransInput) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    x.S.IsValid ∧ x.R.IsCylindrical ∧
    IsOrthogonalPlanarTransaction x.T x.hR x.arcChoice x.hs x.hN x.P x.X x.Y ∧
    5 ≤ x.p ∧ 2 ≤ x.w' ∧ x.p + 16 ≤ x.s ∧
    97 * x.p ^ 3 * (x.w' + 40) ≤ x.P.paths.length ∧
    (¬ (completeGraph x.p).HasMinor x.S.graph) ∧
    x.M_CI0.length = x.S.graph.n ∧
    (∀ v < x.S.graph.n, x.M_CI0.getD v 0 ≠ 0 ↔ v ∈ CI0.verts)

/-- Bundled postcondition of `findFlatTransaction`: matches `find_flat_transaction` plus the
endpoint-ordering properties on the emitted original-graph transaction `Q_orig` (used directly by
Lemma 10.6 substrip slicing). The drawn vortex-free disk rendition is held in `flatBlockHitOut`. -/
structure FlatTransPost (x : FlatTransInput) (M_Z : List ℕ) (Q_orig : Transaction)
    (XQ YQ : List ℕ) : Prop where
  holds :
    let r0 : Fin x.s := ⟨0, x.hs⟩
    let CI0 := x.T.closedInnerSubgraph x.arcChoice
      (x.T.fullTrace x.hR (x.hN.grounded r0) (x.hN.avoids_center r0)) (x.C r0)
    let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
    let SZ := deleteVertsSociety x.S Z
    let Q := canonicalLiftTx x.S.graph Z Q_orig
    M_Z.length = x.S.graph.n ∧
    Z.card < 8 * x.p ^ 3 ∧
    (∀ z ∈ Z, z ∈ CI0.verts) ∧
    Q_orig.paths.length = x.w' ∧
    Q_orig.encode.length ≤ x.P.encode.length ∧
    (∀ q ∈ Q_orig.paths, q.verts ≠ [] ∧ (∀ v ∈ q.verts, v < x.S.graph.n ∧ v ∉ Z) ∧
      (∀ e ∈ q.edges, e < x.S.graph.m) ∧
      q.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m}) ∧
    (∀ q ∈ Q_orig.paths, ∃ p₀ ∈ x.P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
    Q.paths.length = x.w' ∧
    (∀ q ∈ Q.paths, ∃ p₀ ∈ x.P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse) ∧
    XQ.Sublist x.X ∧ YQ.Sublist x.Y ∧
    XQ.Nodup ∧ YQ.Nodup ∧ (XQ ++ YQ).Nodup ∧
    (∀ i : Fin Q_orig.paths.length, Q_orig.paths[i].first ∈ XQ ∧ Q_orig.paths[i].last ∈ YQ) ∧
    StrictMono (fun i : Fin Q_orig.paths.length => XQ.idxOf Q_orig.paths[i].first) ∧
    StrictAnti (fun i : Fin Q_orig.paths.length => YQ.idxOf Q_orig.paths[i].last) ∧
    IsPlanarWithSegments SZ Q XQ YQ ∧
    IsIsolatedTransaction SZ Q XQ YQ ∧
    IsFlatTransaction SZ Q XQ YQ

/-- Shared unit-indexed specification of `findFlatTransaction` over plain free variables. -/
def flatTransCoreSpec (w C_disk : ℕ) (S : Society) (sLen : ℕ) (P : Transaction)
    (X Y r0Verts M_CI0 : List ℕ) (p w' rem : ℕ)
    (Pre : Prop) (Post : List ℕ → Transaction → List ℕ → List ℕ → Prop)
    (HitOut : ℕ → ℕ → List ℕ → Transaction → List ℕ → List ℕ → Assn) : Spec Unit where
  pre := fun () args =>
    let n := S.graph.n
    let m := S.graph.m
    let pw := P.paths.length
    let txLen := P.encode.length
    let r0Len := r0Verts.length
    ⨆ (g : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (r0Ptr : ℕ) (mci : ℕ)
      (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (ws : ℕ) (hp : ℕ),
    ⌜args = [g, sp, sLen, xp, X.length, yp, Y.length, tx, txLen, r0Ptr, r0Len, mci,
        p, w', mzOut, qOut, outBuf, ws, hp] ∧
      Pre ∧
      g + S.graph.encode.length < 2 ^ w ∧
      sp + sLen < 2 ^ w ∧ xp + X.length < 2 ^ w ∧ yp + Y.length < 2 ^ w ∧
      tx + txLen < 2 ^ w ∧ r0Ptr + r0Len < 2 ^ w ∧ mci + n < 2 ^ w ∧
      mzOut + n < 2 ^ w ∧ qOut + txLen < 2 ^ w ∧
      outBuf + flatBlockOutSpace n m sLen < 2 ^ w ∧
      ws + flatTransWorkSpace n m sLen pw txLen r0Len p < 2 ^ w ∧
      hp + flatTransHeapSlot C_disk n m sLen p + rem < 2 ^ w ∧
      pw + 1 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list g S.graph.encode * Assn.list sp S.sites *
      Assn.list xp X * Assn.list yp Y * Assn.list tx P.encode *
      Assn.list r0Ptr r0Verts * Assn.list mci M_CI0 *
      Assn.free mzOut n * Assn.free qOut txLen *
      Assn.block outBuf (flatBlockOutSpace n m sLen) *
      Assn.free ws (flatTransWorkSpace n m sLen pw txLen r0Len p) *
      Assn.free hp (flatTransHeapSlot C_disk n m sLen p + rem)
  post := fun () args ret =>
    let n := S.graph.n
    let m := S.graph.m
    let pw := P.paths.length
    let txLen := P.encode.length
    let r0Len := r0Verts.length
    ⨆ (g : ℕ) (sp : ℕ) (xp : ℕ) (yp : ℕ) (tx : ℕ) (r0Ptr : ℕ) (mci : ℕ)
      (mzOut : ℕ) (qOut : ℕ) (outBuf : ℕ) (ws : ℕ) (hp : ℕ)
      (M_Z : List ℕ) (Q_orig : Transaction) (XQ : List ℕ) (YQ : List ℕ),
    ⌜args = [g, sp, sLen, xp, X.length, yp, Y.length, tx, txLen, r0Ptr, r0Len, mci,
        p, w', mzOut, qOut, outBuf, ws, hp] ∧
      Post M_Z Q_orig XQ YQ ∧
      ret ≤ hp + flatTransHeapSlot C_disk n m sLen p⌝ *
      Assn.list g S.graph.encode * Assn.list sp S.sites *
      Assn.list xp X * Assn.list yp Y * Assn.list tx P.encode *
      Assn.list r0Ptr r0Verts * Assn.list mci M_CI0 *
      Assn.list mzOut M_Z *
      Assn.list qOut Q_orig.encode *
      Assn.block (qOut + Q_orig.encode.length) (txLen - Q_orig.encode.length) *
      HitOut outBuf ret M_Z Q_orig XQ YQ *
      Assn.block ws (flatTransWorkSpace n m sLen pw txLen r0Len p) *
      Assn.free ret rem

/-- Word-RAM specification of `findFlatTransaction` (`[GSW, Lemma 7.1]`) with direct `< 2 ^ w`
word-size preconditions. -/
def flatTransSpec (w C_disk : ℕ) : Spec FlatTransInput where
  pre := fun x =>
    (flatTransCoreSpec w C_disk x.S x.S.sites.length x.P x.X x.Y (x.C ⟨0, x.hs⟩).verts x.M_CI0
      x.p x.w' x.rem (FlatTransPre x) (FlatTransPost x)
      (fun outBuf ret M_Z Q_orig XQ YQ =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig) XQ YQ)).pre ()
  post := fun x =>
    (flatTransCoreSpec w C_disk x.S x.S.sites.length x.P x.X x.Y (x.C ⟨0, x.hs⟩).verts x.M_CI0
      x.p x.w' x.rem (FlatTransPre x) (FlatTransPost x)
      (fun outBuf ret M_Z Q_orig XQ YQ =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig) XQ YQ)).post ()

private lemma flatTransPre_extract {x : FlatTransInput} (h : FlatTransPre x) :
    x.S.IsValid ∧ 5 ≤ x.p ∧ 2 ≤ x.w' ∧ 97 * x.p ^ 3 * (x.w' + 40) ≤ x.P.paths.length ∧
      FlatJePre x.toFlatJumpElimInput := by
  obtain ⟨hS, hCyl, hOT, hp5, hw'2, hps, hord, hnoKp, hMlen, hMCI0⟩ := h.holds
  exact ⟨hS, hp5, hw'2, hord, ⟨⟨hS, hCyl, hOT.1, hp5, hw'2, by wr_omega, hord, hnoKp, hMlen, hMCI0⟩⟩⟩

private lemma flatTrans_build_findGoodPre {x : FlatTransInput} (hPre : FlatTransPre x)
    {M_Z starts : List ℕ} {𝒴 : Finset (Fin x.P.paths.length)}
    (hFin : FlatJeFinalPost x.toFlatJumpElimInput M_Z starts 𝒴) :
    FlatFindGoodPre ⟨x.toFlatJumpElimInput, M_Z, starts, 𝒴, x.rem⟩ := by
  obtain ⟨hS, hCyl, hOT, hp5, hw'2, hps, hord, hnoKp, _, _⟩ := hPre.holds
  obtain ⟨hst_ge, hst_le, hMZlen, hZcard, hYcard, hZ_CI0, hH_noZ, hpO_noZ, hno_jumps,
    hst_hi, hst_sep, hst_clean⟩ := hFin.holds
  exact ⟨⟨hS, hCyl, hOT, hp5, hw'2, hps, hord, hnoKp, hst_ge, hst_le, hMZlen, hZcard, hYcard,
    hZ_CI0, hH_noZ, hpO_noZ, hno_jumps, hst_hi, hst_sep, hst_clean⟩⟩

private lemma flatTrans_build_post {x : FlatTransInput} (hPre : FlatTransPre x)
    {M_Z starts : List ℕ} {𝒴 : Finset (Fin x.P.paths.length)}
    (hFin : FlatJeFinalPost x.toFlatJumpElimInput M_Z starts 𝒴)
    {winK : ℕ} (hFG : FlatFindGoodPost ⟨x.toFlatJumpElimInput, M_Z, starts, 𝒴, x.rem⟩ winK) :
    let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
    let lo := starts.getD winK 0 + 20
    let hi := lo + x.w'
    let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
    let Plo := P_o.paths.getD lo ⟨[], []⟩
    let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
    let XQ := subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first)
    let YQ := subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)
    FlatTransPost x M_Z Q_orig XQ YQ := by
  intro P_o lo hi Q_orig Plo Phi XQ YQ
  obtain ⟨hS, _, hOT, hp5, hw'2, _, _, _, _, _⟩ := hPre.holds
  obtain ⟨hst_ge, _, hMZlen, hZcard, _, hZ_CI0, _, hpO_noZ, _, hst_hi, _, hst_clean⟩ := hFin.holds
  obtain ⟨hwinK_lt, hhi_le, hPl, hIso, hFlat⟩ := hFG.holds
  dsimp only at hwinK_lt hhi_le hPl hIso hFlat
  have hplanar : IsPlanarWithSegments x.S x.P x.X x.Y := hOT.1
  have hc_lt : (x.p - 3) * (x.p - 4) / 2 < x.p ^ 3 := ft_c_lt_p3 hp5
  have hP_o_len : P_o.paths.length = x.P.paths.length := List.length_ofFn
  have hQorig_len : Q_orig.paths.length = x.w' := by
    simp only [Q_orig, List.length_take, List.length_drop, hP_o_len, hi]; wr_omega
  have hQ_len : (canonicalLiftTx x.S.graph
      ((Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0) Q_orig).paths.length = x.w' := by
    simp [canonicalLiftTx, hQorig_len]
  have hQorig_enc_le : Q_orig.encode.length ≤ x.P.encode.length := by
    rw [← orientedTx_encode_length x.D]
    have hsub : Q_orig.paths.Sublist P_o.paths :=
      (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have hfm : ∀ {l₁ l₂ : List Path}, l₁.Sublist l₂ →
        (l₁.flatMap Path.encode).length ≤ (l₂.flatMap Path.encode).length := by
      intro l₁ l₂ hs
      induction hs with
      | slnil => simp
      | cons _ _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
      | cons_cons _ _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
    simp only [Transaction.encode, List.length_cons]
    have := hfm hsub; dsimp only [P_o] at this; wr_omega
  have hQorig_get : ∀ t : Fin Q_orig.paths.length,
      Q_orig.paths[t] = x.D.pO ⟨lo + t.1, by have := t.2; wr_omega⟩ := by
    intro ⟨t, ht⟩
    simp only [Q_orig, P_o, Fin.getElem_fin, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  have hQorig_noZ : ∀ (t : Fin Q_orig.paths.length) (v : ℕ), v ∈ Q_orig.paths[t].verts →
      v ∉ (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0 := by
    intro t v hv
    rw [hQorig_get t] at hv
    have hd : 20 + t.1 < x.w' + 40 := by have := t.2; wr_omega
    have hhi_w := hst_hi ⟨winK, by wr_omega⟩
    have hcl := hst_clean ⟨winK, by wr_omega⟩ (20 + t.1) hd (by have := t.2; dsimp only [lo] at *; wr_omega)
    have hfeq : (⟨starts.getD winK 0 + (20 + t.1), by have := t.2; dsimp only [lo] at *; wr_omega⟩ : Fin x.P.paths.length) =
        ⟨lo + t.1, by have := t.2; wr_omega⟩ := Fin.ext (by dsimp only [lo]; wr_omega)
    rw [hfeq] at hcl
    exact hpO_noZ _ hcl v hv
  have hQorig_props : ∀ q ∈ Q_orig.paths, q.verts ≠ [] ∧
      (∀ v ∈ q.verts, v < x.S.graph.n ∧ v ∉ (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0) ∧
      (∀ e ∈ q.edges, e < x.S.graph.m) ∧
      q.IsPathIn x.S.graph {v | v < x.S.graph.n} {e | e < x.S.graph.m} := by
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨t, ht, rfl⟩
    have hqt := hQorig_get ⟨t, ht⟩
    simp only [Fin.getElem_fin] at hqt
    have hpi := (x.D.hpO_path ⟨lo + t, by wr_omega⟩).1
    rw [← hqt] at hpi
    refine ⟨hpi.1, fun v hv => ⟨hpi.2.2.2.1 v hv, hQorig_noZ ⟨t, ht⟩ v hv⟩, fun e he => ?_, hpi⟩
    rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, rfl⟩
    exact (hpi.2.2.2.2 ⟨idx, hidx⟩).1
  have hQorig_verts : ∀ q ∈ Q_orig.paths, ∃ p₀ ∈ x.P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse := by
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨t, ht, rfl⟩
    have hqt := hQorig_get ⟨t, ht⟩
    simp only [Fin.getElem_fin] at hqt
    rw [hqt]
    refine ⟨x.P.paths[lo + t]'(by wr_omega), List.getElem_mem _, ?_⟩
    rcases x.D.hpO_eq ⟨lo + t, by wr_omega⟩ with h | h
    · exact Or.inl (congrArg Path.verts h)
    · exact Or.inr (congrArg Path.verts h)
  have hQ_verts : ∀ q ∈ (canonicalLiftTx x.S.graph
      ((Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0) Q_orig).paths,
      ∃ p₀ ∈ x.P.paths, q.verts = p₀.verts ∨ q.verts = p₀.verts.reverse := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    exact hQorig_verts q0 hq0
  have hXnd : x.X.Nodup := isSegmentList_nodup hS.2.1 hplanar.2.2.1
  have hYnd : x.Y.Nodup := isSegmentList_nodup hS.2.1 hplanar.2.2.2.1
  have hXQ_sub : XQ.Sublist x.X := subSlice_sublist x.X _ _
  have hYQ_sub : YQ.Sublist x.Y := subSlice_sublist x.Y _ _
  have hXQ_nd : XQ.Nodup := subSlice_nodup hXnd _ _
  have hYQ_nd : YQ.Nodup := subSlice_nodup hYnd _ _
  have hXY_nd : (XQ ++ YQ).Nodup := by
    rw [List.nodup_append]
    exact ⟨hXQ_nd, hYQ_nd, fun a ha b hb hab => by
      subst hab; exact Set.disjoint_left.mp hplanar.2.2.2.2.1 (hXQ_sub.subset ha) (hYQ_sub.subset hb)⟩
  let Lf : Fin x.P.paths.length := ⟨lo, by wr_omega⟩
  let Rf : Fin x.P.paths.length := ⟨lo + x.w' - 1, by wr_omega⟩
  have hPlo_eq : Plo = x.D.pO Lf := by
    rw [show Plo = P_o.paths.getD lo ⟨[], []⟩ from rfl,
      List.getD_eq_getElem _ _ (by rw [hP_o_len]; wr_omega)]
    simp [P_o, Lf]
  have hPhi_eq : Phi = x.D.pO Rf := by
    rw [show Phi = P_o.paths.getD (hi - 1) ⟨[], []⟩ from rfl,
      List.getD_eq_getElem _ _ (by rw [hP_o_len]; wr_omega)]
    simp [P_o, Rf, hi]
  have hsmX := x.D.xs_idxOf_strictMono hS hplanar
  have hsmY := x.D.ys_idxOf_strictAnti hS hplanar
  have hX_ord_LR : x.X.idxOf Plo.first ≤ x.X.idxOf Phi.first := by
    rw [hPlo_eq, hPhi_eq, x.D.hpO_first, x.D.hpO_first]
    exact le_of_lt (hsmX (Fin.mk_lt_mk.mpr (by wr_omega)))
  have hY_ord_RL : x.Y.idxOf Phi.last ≤ x.Y.idxOf Plo.last := by
    rw [hPlo_eq, hPhi_eq, x.D.hpO_last, x.D.hpO_last]
    exact le_of_lt (hsmY (Fin.mk_lt_mk.mpr (by wr_omega)))
  have hX_hi_lt : x.X.idxOf Phi.first < x.X.length :=
    List.idxOf_lt_length_iff.mpr (by rw [hPhi_eq, x.D.hpO_first]; exact x.D.xs_mem_X Rf)
  have hY_hi_lt : x.Y.idxOf Plo.last < x.Y.length :=
    List.idxOf_lt_length_iff.mpr (by rw [hPlo_eq, x.D.hpO_last]; exact x.D.ys_mem_Y Lf)
  have hidx_X : ∀ i : Fin Q_orig.paths.length,
      Q_orig.paths[i].first ∈ x.X ∧
      x.X.idxOf Plo.first ≤ x.X.idxOf Q_orig.paths[i].first ∧
      x.X.idxOf Q_orig.paths[i].first ≤ x.X.idxOf Phi.first := by
    intro i
    rw [hQorig_get i, x.D.hpO_first, hPlo_eq, hPhi_eq, x.D.hpO_first, x.D.hpO_first]
    refine ⟨x.D.xs_mem_X _, ?_, ?_⟩
    · by_cases hi0 : i.1 = 0
      · have : (⟨lo + i.1, by have := i.2; wr_omega⟩ : Fin x.P.paths.length) = Lf := Fin.ext (by dsimp [Lf]; wr_omega)
        rw [this]
      · exact le_of_lt (hsmX (Fin.mk_lt_mk.mpr (by wr_omega)))
    · by_cases hil : i.1 = x.w' - 1
      · have : (⟨lo + i.1, by have := i.2; wr_omega⟩ : Fin x.P.paths.length) = Rf := Fin.ext (by dsimp [Rf]; wr_omega)
        rw [this]
      · exact le_of_lt (hsmX (Fin.mk_lt_mk.mpr (by have := i.2; wr_omega)))
  have hidx_Y : ∀ i : Fin Q_orig.paths.length,
      Q_orig.paths[i].last ∈ x.Y ∧
      x.Y.idxOf Phi.last ≤ x.Y.idxOf Q_orig.paths[i].last ∧
      x.Y.idxOf Q_orig.paths[i].last ≤ x.Y.idxOf Plo.last := by
    intro i
    rw [hQorig_get i, x.D.hpO_last, hPlo_eq, hPhi_eq, x.D.hpO_last, x.D.hpO_last]
    refine ⟨x.D.ys_mem_Y _, ?_, ?_⟩
    · by_cases hil : i.1 = x.w' - 1
      · have : (⟨lo + i.1, by have := i.2; wr_omega⟩ : Fin x.P.paths.length) = Rf := Fin.ext (by dsimp [Rf]; wr_omega)
        rw [this]
      · exact le_of_lt (hsmY (Fin.mk_lt_mk.mpr (by have := i.2; wr_omega)))
    · by_cases hi0 : i.1 = 0
      · have : (⟨lo + i.1, by have := i.2; wr_omega⟩ : Fin x.P.paths.length) = Lf := Fin.ext (by dsimp [Lf]; wr_omega)
        rw [this]
      · exact le_of_lt (hsmY (Fin.mk_lt_mk.mpr (by wr_omega)))
  have hends_mem : ∀ i : Fin Q_orig.paths.length,
      Q_orig.paths[i].first ∈ XQ ∧ Q_orig.paths[i].last ∈ YQ := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hidx_X i
    obtain ⟨h4, h5, h6⟩ := hidx_Y i
    refine ⟨(mem_subSlice_iff hX_ord_LR hX_hi_lt _).mpr
              ⟨x.X.idxOf _, h2, h3, List.idxOf_lt_length_iff.mpr h1, List.getElem_idxOf _⟩,
            (mem_subSlice_iff hY_ord_RL hY_hi_lt _).mpr
              ⟨x.Y.idxOf _, h5, h6, List.idxOf_lt_length_iff.mpr h4, List.getElem_idxOf _⟩⟩
  have hmono_X : StrictMono (fun i : Fin Q_orig.paths.length => XQ.idxOf Q_orig.paths[i].first) := by
    intro a b hab
    obtain ⟨ha1, ha2, ha3⟩ := hidx_X a
    obtain ⟨hb1, hb2, hb3⟩ := hidx_X b
    dsimp only [XQ]
    rw [subSlice_idxOf_eq hXnd hX_ord_LR hX_hi_lt ha1 ha2 ha3,
        subSlice_idxOf_eq hXnd hX_ord_LR hX_hi_lt hb1 hb2 hb3]
    have hlt : x.X.idxOf Q_orig.paths[a].first < x.X.idxOf Q_orig.paths[b].first := by
      rw [hQorig_get a, hQorig_get b, x.D.hpO_first, x.D.hpO_first]
      exact hsmX (Fin.mk_lt_mk.mpr (by wr_omega))
    wr_omega
  have hanti_Y : StrictAnti (fun i : Fin Q_orig.paths.length => YQ.idxOf Q_orig.paths[i].last) := by
    intro a b hab
    obtain ⟨ha1, ha2, ha3⟩ := hidx_Y a
    obtain ⟨hb1, hb2, hb3⟩ := hidx_Y b
    dsimp only [YQ]
    rw [subSlice_idxOf_eq hYnd hY_ord_RL hY_hi_lt ha1 ha2 ha3,
        subSlice_idxOf_eq hYnd hY_ord_RL hY_hi_lt hb1 hb2 hb3]
    have hlt : x.Y.idxOf Q_orig.paths[b].last < x.Y.idxOf Q_orig.paths[a].last := by
      rw [hQorig_get a, hQorig_get b, x.D.hpO_last, x.D.hpO_last]
      exact hsmY (Fin.mk_lt_mk.mpr (by wr_omega))
    wr_omega
  exact ⟨⟨hMZlen, hZcard, hZ_CI0, hQorig_len, hQorig_enc_le, hQorig_props, hQorig_verts,
    hQ_len, hQ_verts, hXQ_sub, hYQ_sub, hXQ_nd, hYQ_nd, hXY_nd, hends_mem, hmono_X, hanti_Y,
    hPl, hIso, hFlat⟩⟩

private lemma ft_ws_split (ws n m sLen pw txLen r0Len p : ℕ) :
    let a1 := ws + txLen
    let a2 := a1 + 97 * p ^ 3
    let a3 := a2 + (n + 1 + (m + m) + (m + m))
    let a4 := a3 + 1
    let a5 := a4 + 4
    let a6 := a5 + flatJumpElimSpace n m pw r0Len p
    Assn.free ws (flatTransWorkSpace n m sLen pw txLen r0Len p) =
      Assn.free ws txLen * Assn.free a1 (97 * p ^ 3) *
      Assn.free a2 (n + 1 + (m + m) + (m + m)) *
      Assn.free a3 1 * Assn.free a4 4 *
      Assn.free a5 (flatJumpElimSpace n m pw r0Len p) *
      Assn.free a6 (flatBlockScratchSpace n m sLen) := by
  dsimp only
  have hsp : flatTransWorkSpace n m sLen pw txLen r0Len p =
      txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4 +
        flatJumpElimSpace n m pw r0Len p + flatBlockScratchSpace n m sLen := by
    simp only [flatTransWorkSpace]
  rw [hsp, ft_free_split, ft_free_split, ft_free_split, ft_free_split, ft_free_split, ft_free_split]
  simp only [← Nat.add_assoc]

private lemma ft_ws_collapse (ws n m sLen pw txLen r0Len p : ℕ) :
    let a1 := ws + txLen
    let a2 := a1 + 97 * p ^ 3
    let a3 := a2 + (n + 1 + (m + m) + (m + m))
    let a4 := a3 + 1
    let a5 := a4 + 4
    let a6 := a5 + flatJumpElimSpace n m pw r0Len p
    Assn.block ws txLen * Assn.block a1 (97 * p ^ 3) *
      Assn.block a2 (n + 1 + (m + m) + (m + m)) *
      Assn.block a3 1 * Assn.block a4 4 *
      Assn.block a5 (flatJumpElimSpace n m pw r0Len p) *
      Assn.block a6 (flatBlockScratchSpace n m sLen) =
      Assn.block ws (flatTransWorkSpace n m sLen pw txLen r0Len p) := by
  dsimp only
  rw [ft_block_merge (by wr_omega), ft_block_merge (by wr_omega), ft_block_merge (by wr_omega),
    ft_block_merge (by wr_omega), ft_block_merge (by wr_omega), ft_block_merge (by wr_omega)]
  exact congrArg (Assn.block ws) (by simp only [flatTransWorkSpace])

private lemma ft_fg_le (C_disk p n m sLen txLen r0Len : ℕ)
    (hsum : n + m + sLen + txLen + 1 ≤ 2 * (n + m + txLen + r0Len + 1)) :
    flatFindGoodBlockCost C_disk p n m sLen txLen ≤
      2 * C_disk * p ^ 3 * (n + m + txLen + r0Len + 1) +
      9200 * p ^ 3 * (n + m + txLen + r0Len + 1) + 200 := by
  let B := n + m + txLen + r0Len + 1
  have hB : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
  have ha : (C_disk + 4500) * (n + m + sLen + txLen + 1) ≤ (C_disk + 4500) * (2 * B) :=
    Nat.mul_le_mul_left _ hsum
  have hb : 100 ≤ 100 * (2 * B) := Nat.le_mul_of_pos_right 100 (Nat.mul_pos (by decide) hB)
  have hc : (C_disk + 4600) * (2 * B) = (C_disk + 4500) * (2 * B) + 100 * (2 * B) := by
    rw [show (4600 : ℕ) = 4500 + 100 by wr_omega, ← Nat.add_assoc, Nat.add_mul]
  have hab : (C_disk + 4500) * (n + m + sLen + txLen + 1) + 100 ≤ (C_disk + 4600) * (2 * B) := by
    rw [hc]; exact Nat.add_le_add ha hb
  have h1 : p ^ 3 * ((C_disk + 4500) * (n + m + sLen + txLen + 1) + 100) ≤
      p ^ 3 * ((C_disk + 4600) * (2 * B)) := Nat.mul_le_mul_left _ hab
  have h2 : p ^ 3 * ((C_disk + 4600) * (2 * B)) =
      2 * C_disk * p ^ 3 * B + 9200 * p ^ 3 * B := by
    rw [Nat.add_mul, Nat.mul_add]
    have h2a : p ^ 3 * (C_disk * (2 * B)) = 2 * C_disk * p ^ 3 * B := by ac_rfl
    have h2b : p ^ 3 * (4600 * (2 * B)) = 9200 * p ^ 3 * B := by
      have h46 : 4600 * 2 = 9200 := by wr_linarith
      calc p ^ 3 * (4600 * (2 * B))
          = p ^ 3 * ((4600 * 2) * B) := by rw [← Nat.mul_assoc 4600 2 B]
        _ = p ^ 3 * (9200 * B) := by rw [h46]
        _ = 9200 * p ^ 3 * B := by rw [← Nat.mul_assoc, Nat.mul_comm (p ^ 3) 9200]
    rw [h2a, h2b]
  dsimp only [flatFindGoodBlockCost, flatBlockTestCost]
  rw [← h2]
  exact Nat.add_le_add_right h1 200

private structure BoxFtCoreProcs (w C_disk : ℕ) (prog : Program)
    (copyP incBuildP jumpElimP findGoodP extractTxP : ℕ)
    (S : Society) (sLen : ℕ) (P P_o : Transaction) (X Y r0Verts M_CI0 : List ℕ)
    (p w' rem : ℕ) (JePre : Prop)
    (JeFin : List ℕ → List ℕ → Finset (Fin P.paths.length) → Prop)
    (FgPre : List ℕ → List ℕ → Finset (Fin P.paths.length) → Prop)
    (FgPost : List ℕ → List ℕ → Finset (Fin P.paths.length) → ℕ → Prop)
    (FgHitOut : List ℕ → List ℕ → ℕ → ℕ → ℕ → Assn) : Prop where
  hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)
  hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m)
  hje : Meets w prog jumpElimP
    ((flatJumpElimCompactCoreSpec w S.graph P X r0Verts M_CI0 P_o.encode p w' JePre JeFin).withCost
      fun _ _ => flatJumpElimCost p S.graph.n S.graph.m P.paths.length X.length r0Verts.length P.encode.length w')
  hfg : ∀ M_Z starts 𝒴, Meets w prog findGoodP
    ((flatFindGoodBlockCoreSpec w C_disk S sLen X Y P_o P.encode.length P.paths.length p w' rem
      M_Z starts (FgPre M_Z starts 𝒴) (FgPost M_Z starts 𝒴) (FgHitOut M_Z starts)).withCost
      fun _ _ => flatFindGoodBlockCost C_disk p S.graph.n S.graph.m sLen P.encode.length)
  hext : Meets w prog extractTxP ((flatExtractTxSliceSpec w).withCost fun x _ =>
    200 * x.1.encode.length + 200)

structure FlatTransCoreHyp (S : Society) (sLen : ℕ) (P P_o : Transaction) (X : List ℕ)
    (p w' : ℕ) (Pre JePre : Prop)
    (JeFin : List ℕ → List ℕ → Finset (Fin P.paths.length) → Prop)
    (FgPre : List ℕ → List ℕ → Finset (Fin P.paths.length) → Prop)
    (FgPost : List ℕ → List ℕ → Finset (Fin P.paths.length) → ℕ → Prop)
    (Post : List ℕ → Transaction → List ℕ → List ℕ → Prop)
    (FgHitOut : List ℕ → List ℕ → ℕ → ℕ → ℕ → Assn)
    (HitOut : ℕ → ℕ → List ℕ → Transaction → List ℕ → List ℕ → Assn)
    (YQ_of : List ℕ → ℕ → List ℕ) : Prop where
  extract : Pre →
    S.graph.IsValid ∧ sLen ≤ S.graph.n ∧ 5 ≤ p ∧ 2 ≤ w' ∧
    97 * p ^ 3 * (w' + 40) ≤ P.paths.length ∧
    P_o.encode.length = P.encode.length ∧ P_o.paths.length = P.paths.length ∧
    X.length ≤ S.graph.n ∧ JePre
  mkFgPre : Pre → ∀ M_Z starts 𝒴, JeFin M_Z starts 𝒴 →
    FgPre M_Z starts 𝒴 ∧ starts.length ≤ 97 * p ^ 3
  fgHi : ∀ M_Z starts 𝒴 winK, FgPost M_Z starts 𝒴 winK →
    starts.getD winK 0 + 20 + w' ≤ P.paths.length
  mkPost : Pre → ∀ M_Z starts 𝒴, JeFin M_Z starts 𝒴 → ∀ winK, FgPost M_Z starts 𝒴 winK →
    let lo := starts.getD winK 0 + 20
    let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (lo + w' - lo)⟩
    let Plo := P_o.paths.getD lo ⟨[], []⟩
    let Phi := P_o.paths.getD (lo + w' - 1) ⟨[], []⟩
    let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
    let YQ := YQ_of starts winK
    Post M_Z Q_orig XQ YQ ∧ Q_orig.encode.length ≤ P.encode.length ∧
    ∀ outBuf ret, FgHitOut M_Z starts outBuf ret winK = HitOut outBuf ret M_Z Q_orig XQ YQ

set_option maxHeartbeats 1600000 in
theorem findFlatTransaction_meets_core {w C_disk : ℕ} {prog : Program}
    {f copyP incBuildP jumpElimP findGoodP extractTxP : ℕ}
    {S : Society} {sLen : ℕ} {P P_o : Transaction} {X Y r0Verts M_CI0 : List ℕ}
    {p w' rem : ℕ} {Pre JePre : Prop}
    {JeFin : List ℕ → List ℕ → Finset (Fin P.paths.length) → Prop}
    {FgPre : List ℕ → List ℕ → Finset (Fin P.paths.length) → Prop}
    {FgPost : List ℕ → List ℕ → Finset (Fin P.paths.length) → ℕ → Prop}
    {Post : List ℕ → Transaction → List ℕ → List ℕ → Prop}
    {FgHitOut : List ℕ → List ℕ → ℕ → ℕ → ℕ → Assn}
    {HitOut : ℕ → ℕ → List ℕ → Transaction → List ℕ → List ℕ → Assn}
    {YQ_of : List ℕ → ℕ → List ℕ}
    (hp : prog.procs[f]? = some (findFlatTransaction copyP incBuildP jumpElimP findGoodP extractTxP))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hje : Meets w prog jumpElimP
      ((flatJumpElimCompactCoreSpec w S.graph P X r0Verts M_CI0 P_o.encode p w' JePre JeFin).withCost
        fun _ _ => flatJumpElimCost p S.graph.n S.graph.m P.paths.length X.length r0Verts.length P.encode.length w'))
    (hfg : ∀ M_Z starts 𝒴, Meets w prog findGoodP
      ((flatFindGoodBlockCoreSpec w C_disk S sLen X Y P_o P.encode.length P.paths.length p w' rem
        M_Z starts (FgPre M_Z starts 𝒴) (FgPost M_Z starts 𝒴) (FgHitOut M_Z starts)).withCost
        fun _ _ => flatFindGoodBlockCost C_disk p S.graph.n S.graph.m sLen P.encode.length))
    (hext : Meets w prog extractTxP ((flatExtractTxSliceSpec w).withCost fun x _ =>
      200 * x.1.encode.length + 200))
    (hhyp : FlatTransCoreHyp S sLen P P_o X p w' Pre JePre JeFin FgPre FgPost Post FgHitOut HitOut YQ_of) :
    Meets w prog f ((flatTransCoreSpec w C_disk S sLen P X Y r0Verts M_CI0 p w' rem Pre Post HitOut).withCost
      fun _ _ => flatTransFactor C_disk p * (S.graph.n + S.graph.m + P.encode.length + r0Verts.length + 1)) := by
  have hbox : BoxFtCoreProcs w C_disk prog copyP incBuildP jumpElimP findGoodP extractTxP
      S sLen P P_o X Y r0Verts M_CI0 p w' rem JePre JeFin FgPre FgPost FgHitOut :=
    ⟨hcopy, hinc, hje, hfg, hext⟩
  clear hcopy hinc hje hfg hext
  sep_enter _ with
    hPre hgfit hspfit hxpfit hypfit htxfit hr0fit hmcifit hmzfit hqoutfit houtfit hwsfit hhpfit hpwfit hw3
  obtain ⟨hGval, hsLen_le, hp5, hw'2, horder, hP_o_enc, hP_o_len, hXle, hJePre⟩ := hhyp.extract hPre
  let n := S.graph.n
  let m := S.graph.m
  let pw := P.paths.length
  let txLen := P.encode.length
  let r0Len := r0Verts.length
  have hp3_eq : p ^ 3 = p * p * p := by simp [pow_succ]
  have hp3_pos : 125 ≤ p ^ 3 := by
    calc 125 = 5 * 5 * 5 := rfl
      _ ≤ p * p * p := Nat.mul_le_mul (Nat.mul_le_mul hp5 hp5) hp5
      _ = p ^ 3 := hp3_eq.symm
  have hpw_ge : 97 * p ^ 3 ≤ pw := by
    have : 97 * p ^ 3 * 1 ≤ 97 * p ^ 3 * (w' + 40) := Nat.mul_le_mul_left _ (by wr_omega)
    dsimp only [pw]; wr_omega
  have hpw_le_tx : pw ≤ txLen := by have := tx_paths_length_le_encode P; wr_omega
  have hwsfit' := hwsfit
  simp only [flatTransWorkSpace, flatJumpElimSpace, flatPrepSpace, flatForestPassSpace,
    flatPass3Space, flatBlockScratchSpace, flatBlockMasksSpace, flatIsoCheckSpace] at hwsfit'
  clear hwsfit
  sep_apply (je_graph_encode_split g S.graph)
  sep_step
  sep_step
  sep_apply (je_graph_encode_split g S.graph).symm
  have htx_split : Assn.list tx P.encode = (tx ↦ P.paths.length) * Assn.list (tx + 1) (P.paths.flatMap Path.encode) := by
    simp [Transaction.encode, Assn.list_cons]
  sep_apply htx_split
  sep_step
  sep_apply htx_split.symm
  clear htx_split
  subst_vars
  have hp2_lt : p * p < 2 ^ w := by
    have h1 : p * p ≤ p * p * p := Nat.le_mul_of_pos_right _ (by wr_omega)
    rw [← hp3_eq] at h1; wr_omega
  have hp3_lt : p * p * p < 2 ^ w := by rw [← hp3_eq]; wr_omega
  sep_step
  have hp3_rew : p3 = p ^ 3 := by rw [hp3_eq]; wr_omega
  subst hp3_rew
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hws_sp : Assn.free ws (flatTransWorkSpace n m sLen pw txLen r0Len p) =
      Assn.free ws txLen * Assn.free starts (97 * p ^ 3) *
      Assn.free incBuf (n + 1 + (m + m) + (m + m)) *
      Assn.free winOut 1 * Assn.free (winOut + 1) 4 *
      Assn.free jeWs (flatJumpElimSpace n m pw r0Len p) *
      Assn.free blkScr (flatBlockScratchSpace n m sLen) := by
    rw [ft_ws_split ws n m sLen pw txLen r0Len p]
    have e1 : starts = ws + txLen := by dsimp only [txLen]; wr_omega
    have e2 : incBuf = ws + txLen + 97 * p ^ 3 := by dsimp only [txLen]; wr_omega
    have e3 : winOut = ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) := by dsimp only [n, m, txLen]; wr_omega
    have e5 : jeWs = ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4 := by dsimp only [n, m, txLen]; wr_omega
    have e6 : blkScr = ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4 +
        flatJumpElimSpace n m pw r0Len p := by
      simp only [flatJumpElimSpace, flatPrepSpace, flatForestPassSpace, flatPass3Space, n, m, pw, txLen, r0Len]; wr_omega
    rw [e1, e2, e3, e5, e6]
  sep_apply hws_sp
  clear hws_sp
  -- 1. `copyP(tx, txWork, txLen)`
  have htxw_init : Assn.free ws txLen = Assn.list ws (List.replicate txLen 0) := rfl
  sep_apply htxw_init
  have hcopy := hbox.hcopy
  sep_step from (P.encode, List.replicate txLen 0)
  clear hcopy
  -- 2. `incBuildP(g, incBuf)`
  have hg_len : S.graph.encode.length = 2 + (m + m) := by have := graph_encode_length S.graph; wr_omega
  have hg_fit2 : g + 1 + 1 < 2 ^ w := by wr_omega
  have hinc_fit : incBuf + n + 1 + (m + m) + (m + m) < 2 ^ w := by dsimp only [n, m]; wr_omega
  apply ft_pull_free_to_tank (a := incBuf) (n := n + 1 + (m + m) + (m + m))
  have hinc := hbox.hinc
  sep_step from (S.graph, 0)
  clear hinc
  sep_apply (incAssn_eq incBuf (incBuf + n + 1) (incBuf + n + 1 + (m + m)) S.graph)
  -- 3. `jumpElimP`
  have hje_fit : jeWs + flatJumpElimSpace n m pw r0Len p < 2 ^ w := by
    simp only [flatJumpElimSpace, flatPrepSpace, flatForestPassSpace, flatPass3Space, n, m, pw, r0Len]; wr_omega
  have hje := hbox.hje
  sep_step from () with hFinPost
  clear hje
  -- 4. `findGoodP`
  obtain ⟨hFGPre, hst_le97⟩ := hhyp.mkFgPre hPre M_Z starts_1 𝒴 hFinPost
  have hwin_blk : Assn.free winOut 1 ≤ Assn.block winOut 1 := ft_free_le_block winOut 1
  have hscr_blk : Assn.free blkScr (flatBlockScratchSpace n m sLen) ≤
      Assn.block blkScr (flatBlockScratchSpace n m sLen) := ft_free_le_block _ _
  sep_apply hwin_blk
  sep_apply hscr_blk
  have hFGFit : FlatFindGoodCoreFit w C_disk S.graph sLen X.length Y.length txLen pw p rem
      g incBuf (incBuf + n + 1) sp xp yp ws mzOut starts outBuf blkScr winOut hp_1 := by
    refine ⟨⟨hgfit, ?_, ?_, hspfit, hxpfit, hypfit, ?_, hmzfit, ?_, houtfit, ?_, ?_, hhpfit, hpwfit, hw3⟩⟩
    · wr_omega
    · dsimp only [n, m]; wr_omega
    · dsimp only [txLen]; wr_omega
    · rw [hp3_eq]; wr_omega
    · simp only [flatBlockScratchSpace, flatBlockMasksSpace, flatIsoCheckSpace]; wr_omega
    · wr_omega
  have hfg := hbox.hfg M_Z starts_1 𝒴
  sep_step from () with hFGPost hnewHp_le
  clear hfg
  -- 5. `winLo := mem[winOut]`; `extractTxP`
  sep_step
  have hhi_le : starts_1.getD winK 0 + 20 + w' ≤ pw := hhyp.fgHi M_Z starts_1 𝒴 winK hFGPost
  have hhdr_blk : Assn.free (winOut + 1) 4 ≤ Assn.block (winOut + 1) 4 := ft_free_le_block (winOut + 1) 4
  sep_apply hhdr_blk
  have hqout_init : Assn.free qOut txLen = Assn.list qOut (List.replicate txLen 0) := rfl
  sep_apply hqout_init
  have hQ_len_le : P_o.encode.length ≤ (List.replicate txLen 0).length := by rw [List.length_replicate, hP_o_enc]
  have hext := hbox.hext
  sep_step from (P_o, starts_1.getD winK 0 + 20, starts_1.getD winK 0 + 20 + w', List.replicate txLen 0)
  clear hext hbox
  let loW := starts_1.getD winK 0 + 20
  let hiW := loW + w'
  let Q_orig : Transaction := ⟨(P_o.paths.drop loW).take (hiW - loW)⟩
  let Plo := P_o.paths.getD loW ⟨[], []⟩
  let Phi := P_o.paths.getD (hiW - 1) ⟨[], []⟩
  let XQ := subSlice X (X.idxOf Plo.first) (X.idxOf Phi.first)
  let YQ := YQ_of starts_1 winK
  obtain ⟨hPost, hQorig_enc_le, hHitEq⟩ := hhyp.mkPost hPre M_Z starts_1 𝒴 hFinPost winK hFGPost
  rw [hHitEq outBuf newHp]
  have hqtail_blk : Assn.list (qOut + Q_orig.encode.length) ((List.replicate txLen 0).drop Q_orig.encode.length) ≤
      Assn.block (qOut + Q_orig.encode.length) (txLen - Q_orig.encode.length) :=
    Assn.list_le_block (by simp)
  sep_apply hqtail_blk
  have hinc_re : Assn.adj incBuf (incBuf + n + 1) n (incNbrList S.graph) *
      Assn.list (incBuf + n + 1 + (m + m)) (targets n (incEidList S.graph)) ≤
      Assn.block incBuf (n + 1 + (m + m) + (m + m)) := by
    rw [← incAssn_eq]; exact ft_incAssn_le_block incBuf S.graph hGval
  sep_apply hinc_re
  have hst_len_full : (starts_1 ++ List.replicate (97 * p ^ 3 - starts_1.length) 0).length = 97 * p ^ 3 := by
    simp only [List.length_append, List.length_replicate]; wr_omega
  have hws_back : Assn.list ws P_o.encode *
      Assn.list starts (starts_1 ++ List.replicate (97 * p ^ 3 - starts_1.length) 0) *
      Assn.block incBuf (n + 1 + (m + m) + (m + m)) *
      (winOut ↦ loW) * Assn.block (winOut + 1) 4 *
      Assn.block jeWs (flatJumpElimSpace n m pw r0Len p) *
      Assn.block blkScr (flatBlockScratchSpace n m sLen) ≤
      Assn.block ws (flatTransWorkSpace n m sLen pw txLen r0Len p) := by
    have e1 : starts = ws + txLen := by dsimp only [txLen]; wr_omega
    have e2 : incBuf = ws + txLen + 97 * p ^ 3 := by dsimp only [txLen]; wr_omega
    have e3 : winOut = ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) := by dsimp only [n, m, txLen]; wr_omega
    have e5 : jeWs = ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4 := by dsimp only [n, m, txLen]; wr_omega
    have e6 : blkScr = ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4 +
        flatJumpElimSpace n m pw r0Len p := by
      simp only [flatJumpElimSpace, flatPrepSpace, flatForestPassSpace, flatPass3Space, n, m, pw, txLen, r0Len]; wr_omega
    rw [e1, e2, e3, e5, e6]
    calc _ ≤ Assn.block ws txLen * Assn.block (ws + txLen) (97 * p ^ 3) *
          Assn.block (ws + txLen + 97 * p ^ 3) (n + 1 + (m + m) + (m + m)) *
          Assn.block (ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m))) 1 *
          Assn.block (ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1) 4 *
          Assn.block (ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4)
            (flatJumpElimSpace n m pw r0Len p) *
          Assn.block (ws + txLen + 97 * p ^ 3 + (n + 1 + (m + m) + (m + m)) + 1 + 4 +
            flatJumpElimSpace n m pw r0Len p) (flatBlockScratchSpace n m sLen) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block hP_o_enc)
          (Assn.list_le_block hst_len_full)) le_rfl) (ft_pt_le_block _ _)) le_rfl) le_rfl) le_rfl
      _ = Assn.block ws (flatTransWorkSpace n m sLen pw txLen r0Len p) :=
        ft_ws_collapse ws n m sLen pw txLen r0Len p
  sep_apply hws_back
  have htank0 : Assn.tank (incBuf + (n + 1 + (m + m) + (m + m))) 0 = 1 := by
    simp [Assn.tank, Assn.free, Assn.list_nil]
  sep_apply htank0
  have h97_w : 97 * p ^ 3 * (30 * (w' + 40) + 200) ≤ 30 * txLen + 19400 * p ^ 3 := by
    have heq : 97 * p ^ 3 * (30 * (w' + 40) + 200) =
        30 * (97 * p ^ 3 * (w' + 40)) + 19400 * p ^ 3 := by ring
    wr_omega
  have hFG_le : flatFindGoodBlockCost C_disk p n m sLen txLen ≤
      2 * C_disk * p ^ 3 * (n + m + txLen + r0Len + 1) +
      9200 * p ^ 3 * (n + m + txLen + r0Len + 1) + 200 :=
    ft_fg_le C_disk p n m sLen txLen r0Len (by wr_omega)
  have hJE_main : (40000 * (4 * p ^ 3 + 1) + 4000) * (n + m + 1) ≤
      160000 * p ^ 3 * (n + m + txLen + r0Len + 1) + 44000 * (n + m + txLen + r0Len + 1) := by
    have heq : (40000 * (4 * p ^ 3 + 1) + 4000) * (n + m + 1) =
        160000 * p ^ 3 * (n + m + 1) + 44000 * (n + m + 1) := by ring
    have h1 : 160000 * p ^ 3 * (n + m + 1) ≤ 160000 * p ^ 3 * (n + m + txLen + r0Len + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have hFac_exp : flatTransFactor C_disk p * (n + m + txLen + r0Len + 1) =
      2 * C_disk * p ^ 3 * (n + m + txLen + r0Len + 1) +
      2 * C_disk * (n + m + txLen + r0Len + 1) +
      300000 * p ^ 3 * (n + m + txLen + r0Len + 1) +
      300000 * (n + m + txLen + r0Len + 1) := by
    dsimp only [flatTransFactor]; ring
  have h300_split : 300000 * p ^ 3 * (n + m + txLen + r0Len + 1) =
      9200 * p ^ 3 * (n + m + txLen + r0Len + 1) +
      160000 * p ^ 3 * (n + m + txLen + r0Len + 1) +
      19400 * p ^ 3 * (n + m + txLen + r0Len + 1) +
      111400 * p ^ 3 * (n + m + txLen + r0Len + 1) := by ring
  have hp3_term : 19400 * p ^ 3 ≤ 19400 * p ^ 3 * (n + m + txLen + r0Len + 1) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  sep_run
  simp only [incBuildCost, flatJumpElimCost, hP_o_enc]
  dsimp only [n, m, pw, txLen, r0Len] at hFac_exp h300_split hFG_le hJE_main h97_w hp3_term hXle hpw_le_tx ⊢
  wr_omega

theorem findFlatTransaction_meets {w C_disk : ℕ} {prog : Program}
    {f copyP incBuildP jumpElimP findGoodP extractTxP : ℕ}
    (hp : prog.procs[f]? = some (findFlatTransaction copyP incBuildP jumpElimP findGoodP extractTxP))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hinc : Meets w prog incBuildP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hje : Meets w prog jumpElimP ((flatJumpElimCompactSpec w).withCost fun x _ =>
      flatJumpElimCost x.p x.S.graph.n x.S.graph.m x.P.paths.length x.X.length
        (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length x.w'))
    (hfg : Meets w prog findGoodP ((flatFindGoodBlockSpec w C_disk).withCost fun x _ =>
      flatFindGoodBlockCost C_disk x.p x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length))
    (hext : Meets w prog extractTxP ((flatExtractTxSliceSpec w).withCost fun x _ =>
      200 * x.1.encode.length + 200)) :
    Meets w prog f ((flatTransSpec w C_disk).withCost fun x _ =>
      flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + (x.C ⟨0, x.hs⟩).verts.length + 1)) := by
  refine ⟨_, hp, fun x args => ?_⟩
  let P_o : Transaction := ⟨List.ofFn x.D.pO⟩
  have hhyp : FlatTransCoreHyp x.S x.S.sites.length x.P P_o x.X x.p x.w'
      (FlatTransPre x) (FlatJePre x.toFlatJumpElimInput)
      (FlatJeFinalPost x.toFlatJumpElimInput)
      (fun M_Z starts 𝒴 => FlatFindGoodPre ⟨x.toFlatJumpElimInput, M_Z, starts, 𝒴, x.rem⟩)
      (fun M_Z starts 𝒴 winK => FlatFindGoodPost ⟨x.toFlatJumpElimInput, M_Z, starts, 𝒴, x.rem⟩ winK)
      (FlatTransPost x)
      (fun M_Z starts outBuf ret winK =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
        let lo := starts.getD winK 0 + 20
        let hi := lo + x.w'
        let Q_orig : Transaction := ⟨(P_o.paths.drop lo).take (hi - lo)⟩
        let Plo := P_o.paths.getD lo ⟨[], []⟩
        let Phi := P_o.paths.getD (hi - 1) ⟨[], []⟩
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig)
          (subSlice x.X (x.X.idxOf Plo.first) (x.X.idxOf Phi.first))
          (subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)))
      (fun outBuf ret M_Z Q_orig XQ YQ =>
        let Z : Finset ℕ := (Finset.range x.S.graph.n).filter fun v => M_Z.getD v 0 ≠ 0
        flatBlockHitOut outBuf ret x.S Z (canonicalLiftTx x.S.graph Z Q_orig) XQ YQ)
      (fun starts winK =>
        let lo := starts.getD winK 0 + 20
        let Plo := P_o.paths.getD lo ⟨[], []⟩
        let Phi := P_o.paths.getD (lo + x.w' - 1) ⟨[], []⟩
        subSlice x.Y (x.Y.idxOf Phi.last) (x.Y.idxOf Plo.last)) :=
    ⟨fun hPre => by
        obtain ⟨hS, hp5, hw'2, hord, hJePre⟩ := flatTransPre_extract hPre
        have hXle : x.X.length ≤ x.S.graph.n := by
          have hseg : IsSegmentList x.S.sites x.X := hPre.holds.2.2.1.1.2.2.1
          have h1 : x.X.toFinset ⊆ x.S.sites.toFinset := fun v hv =>
            List.mem_toFinset.mpr (isSegmentList_subset hseg v (List.mem_toFinset.mp hv))
          have h2 := Finset.card_le_card h1
          rw [List.toFinset_card_of_nodup (isSegmentList_nodup hS.2.1 hseg),
              List.toFinset_card_of_nodup hS.2.1] at h2
          exact le_trans h2 (valid_society_sites_le_n hS)
        exact ⟨hS.1, valid_society_sites_le_n hS, hp5, hw'2, hord,
          orientedTx_encode_length x.D, List.length_ofFn, hXle, hJePre⟩,
      fun hPre M_Z starts 𝒴 hFin => ⟨flatTrans_build_findGoodPre hPre hFin, hFin.holds.2.1⟩,
      fun _ _ _ _ hFG => hFG.holds.2.1,
      fun hPre M_Z starts 𝒴 hFin winK hFG =>
        have hP := flatTrans_build_post hPre hFin hFG
        ⟨hP, hP.holds.2.2.2.2.1, fun _ _ => rfl⟩⟩
  exact flatJe_tri_of_unit_meets x args hp
    (by simp only [Spec.withCost, flatTransSpec, Society.size, Graph.size]; exact le_rfl)
    (fun _ => le_rfl)
    (findFlatTransaction_meets_core hp hcopy hinc
      (flatJe_meets_unit_of x.toFlatJumpElimInput (fun _ => le_rfl) (fun _ _ => le_rfl) hje)
      (fun M_Z starts 𝒴 => flatJe_meets_unit_of ⟨x.toFlatJumpElimInput, M_Z, starts, 𝒴, x.rem⟩
        (fun _ => le_rfl) (fun _ _ => le_rfl) hfg)
      hext hhyp)

/-! ## 3. Top-level procedures (`flatTransTopMod`) -/

/-- Top-level procedures of `[GSW, Lemma 7.1]`, placed alongside `flatJumpElimCoreMod`,
`flatStripTestCoreMod ("ft_disk_" ++ diskEntry)`, `wramGraphMod`, `arrayMod`, and
`renameModule (fun s => "ft_disk_" ++ s) diskMod`. -/
def flatTransTopMod : Module String :=
  ⟨[("flat_find_good_block", fun idx => flatFindGoodBlock (idx "flat_test_block_iso_flat")),
    ("find_flat_transaction", fun idx => findFlatTransaction
      (idx "copy") (idx "incBuild") (idx "flat_jump_elim")
      (idx "flat_find_good_block") (idx "st_tx_flat_ts_extract_slice"))]⟩

/-- Core module for `findFlatTransaction` (without `wramGraphMod`, `arrayMod`, and the renamed
`Disk` module), for clean reuse inside `stripCuts` (`StripCutsAlgoMain.lean`). -/
def flatTransCoreMod (diskEntry : String) : Module String :=
  ⟨flatTransTopMod.procs ++ flatJumpElimCoreMod.procs ++ (flatStripTestCoreMod diskEntry).procs⟩

private lemma ft_mem_renameModule_names {f : String → String} {m : Module String} {x : String} :
    x ∈ (renameModule f m).names ↔ ∃ t ∈ m.names, f t = x := by
  simp [renameModule, Module.names]

private lemma ft_mem_jeCore_cases {x : String} (hx : x ∈ flatJumpElimCoreMod.names) :
    x ∈ ["flat_je_prepare", "flat_je_forest_pass", "flat_je_pass3",
         "flat_je_stage1", "flat_je_stage2", "flat_jump_elim"] ∨
    x.toList.take 3 = "je_".toList := by
  have hnames : flatJumpElimCoreMod.names =
      jeTopMod.names ++ jeOTMod.names ++ jePRMod.names ++ jeARMod.names ++
      jeBLMod.names ++ jeGLMod.names ++ jeFSMod.names ++ jeEBMod.names ++ jeHPMod.names := by
    simp [flatJumpElimCoreMod, Module.names, List.map_append]
  rw [hnames] at hx
  simp only [List.mem_append] at hx
  rcases hx with (((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx) | hx
  · exact Or.inl hx
  all_goals
    right
    rcases ft_mem_renameModule_names.mp hx with ⟨t, _, rfl⟩
    rw [String.toList_append, List.take_append_of_le_length (by decide)]
    decide

private lemma ft_mem_stCore_cases {diskEntry : String} {x : String}
    (hx : x ∈ (flatStripTestCoreMod diskEntry).names) :
    x ∈ ["flat_st_build_masks", "flat_st_iso_check", "flat_draw_strip_soc", "flat_test_block_iso_flat"] ∨
    x.toList.take 3 = "st_".toList := by
  have hnames : (flatStripTestCoreMod diskEntry).names =
      (flatStripTestTopMod diskEntry).names ++ stSHMod.names ++ stTXMod.names ++ stHPMod.names := by
    simp [flatStripTestCoreMod, Module.names, List.map_append]
  rw [hnames] at hx
  simp only [List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact Or.inl hx
  all_goals
    right
    rcases ft_mem_renameModule_names.mp hx with ⟨t, _, rfl⟩
    rw [String.toList_append, List.take_append_of_le_length (by decide)]
    decide

theorem flatTransCoreMod_deterministic (diskEntry : String) :
    (flatTransCoreMod diskEntry).NoRand ∧ (flatTransCoreMod diskEntry).names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatTransCoreMod, List.mem_append] at hmem
    rcases hmem with (h | h) | h
    · simp only [flatTransTopMod, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · simp [flatFindGoodBlock, forRange, forUp, Stmt.NoRand]
      · simp [findFlatTransaction, Stmt.NoRand]
    · exact flatJumpElimCoreMod_noRand pair h idx
    · exact (flatStripTestCoreMod_deterministic diskEntry).1 pair h idx
  · have hnames : (flatTransCoreMod diskEntry).names =
        flatTransTopMod.names ++ flatJumpElimCoreMod.names ++ (flatStripTestCoreMod diskEntry).names := by
      simp [flatTransCoreMod, Module.names, List.map_append]
    rw [hnames]
    have hTop_nd : flatTransTopMod.names.Nodup := by decide
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hTop_nd, flatJumpElimCoreMod_names_nodup, ?_⟩,
      (flatStripTestCoreMod_deterministic diskEntry).2, ?_⟩
    · intro x hx y hy heq; subst heq
      have hx' : x = "flat_find_good_block" ∨ x = "find_flat_transaction" := by
        simpa [flatTransTopMod, Module.names] using hx
      rcases ft_mem_jeCore_cases hy with h | h
      · rcases hx' with rfl | rfl <;> revert h <;> decide
      · rcases hx' with rfl | rfl <;> exact absurd h (by decide)
    · intro x hx y hy heq; subst heq
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · have hx' : x = "flat_find_good_block" ∨ x = "find_flat_transaction" := by
          simpa [flatTransTopMod, Module.names] using hx
        rcases ft_mem_stCore_cases hy with h | h
        · rcases hx' with rfl | rfl <;> revert h <;> decide
        · rcases hx' with rfl | rfl <;> exact absurd h (by decide)
      · rcases ft_mem_jeCore_cases hx with h1 | h1 <;> rcases ft_mem_stCore_cases hy with h2 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> revert h2 <;> decide
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h2 (by decide)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)
        · exact absurd (h1.symm.trans h2) (by decide)

private lemma ft_placed_app_l {m₁ m₂ : Module String} {p : Program} {idx : String → ℕ}
    (h : (⟨m₁.procs ++ m₂.procs⟩ : Module String).Placed p idx) : m₁.Placed p idx :=
  fun n b hb => h n b (List.mem_append_left _ hb)

private lemma ft_placed_app_r {m₁ m₂ : Module String} {p : Program} {idx : String → ℕ}
    (h : (⟨m₁.procs ++ m₂.procs⟩ : Module String).Placed p idx) : m₂.Placed p idx :=
  fun n b hb => h n b (List.mem_append_right _ hb)

/-- Shared wired sub-procedure `Meets` extracted once from `flatTransCoreMod` via `O(1)`
`get_proc` and `StdLink` lookups (reused by both planar and crosscap `CoreMod_meets`). -/
structure FlatTransCoreWired (w C_disk : ℕ) (prog : Program) (idx : String → ℕ) : Prop where
  hpTop : flatTransTopMod.Placed prog idx
  hpJE : flatJumpElimCoreMod.Placed prog idx
  hcopy : Meets w prog (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)
  hinc : Meets w prog (idx "incBuild") ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m)
  htest : Meets w prog (idx "flat_test_block_iso_flat")
    ((flatTestBlockIsoAndFlatSpec w C_disk).withCost fun x _ =>
      flatBlockTestCost C_disk x.S.graph.n x.S.graph.m x.S.sites.length x.P.encode.length)
  hext : Meets w prog (idx "st_tx_flat_ts_extract_slice")
    ((flatExtractTxSliceSpec w).withCost fun x _ => 200 * x.1.encode.length + 200)

theorem flatTransCoreMod_placed_top {diskEntry : String} {prog : Program} {idx : String → ℕ}
    (hpCore : (flatTransCoreMod diskEntry).Placed prog idx) : flatTransTopMod.Placed prog idx :=
  ft_placed_app_l (ft_placed_app_l hpCore)

theorem flatTransCoreMod_wired {w C_disk : ℕ} {prog : Program} {idx : String → ℕ}
    {diskEntry : String} (hw1 : 1 < 2 ^ w)
    (hpCore : (flatTransCoreMod diskEntry).Placed prog idx)
    (hpWram : wramGraphMod.Placed prog idx)
    (hpArr : arrayMod.Placed prog idx)
    (hdisk : Meets w prog (idx diskEntry) (diskSpec w C_disk)) :
    FlatTransCoreWired w C_disk prog idx := by
  have hpST : (flatStripTestCoreMod diskEntry).Placed prog idx := ft_placed_app_r hpCore
  have hTopJE := ft_placed_app_l hpCore
  have hpJE : flatJumpElimCoreMod.Placed prog idx := ft_placed_app_r hTopJE
  have hpTop : flatTransTopMod.Placed prog idx := ft_placed_app_l hTopJE
  have hpTX : flatTxSliceMod.Placed prog (idx ∘ fun s => "st_tx_" ++ s) :=
    placed_of_renameModule (ft_placed_app_r (ft_placed_app_l hpST))
  have htx_hdr := flatPathHeader_meets (w := w) (get_proc hpTX "flat_ts_path_header")
  have htx_skip := flatSkipPaths_meets (w := w) (get_proc hpTX "flat_ts_skip_paths") htx_hdr
  have htx_cp := copy_meets (w := w) (get_proc hpTX "flat_ts_copy")
  have hext := flatExtractTxSlice_meets (w := w) (get_proc hpTX "flat_ts_extract_slice") htx_skip htx_cp
  exact ⟨hpTop, hpJE,
    arrayMod_copy_meets hpArr,
    wramGraphMod_incBuild_meets hw1 hpArr hpWram,
    (flatStripTestCoreMod_meets (w := w) (C_disk := C_disk) hpST hpWram hpArr hdisk).2,
    hext⟩

theorem flatTransCoreMod_meets {w C_disk : ℕ} {prog : Program} {idx : String → ℕ}
    {diskEntry : String}
    (hpCore : (flatTransCoreMod diskEntry).Placed prog idx)
    (hpWram : wramGraphMod.Placed prog idx)
    (hpArr : arrayMod.Placed prog idx)
    (hdisk : Meets w prog (idx diskEntry) (diskSpec w C_disk)) :
    Meets w prog (idx "find_flat_transaction") ((flatTransSpec w C_disk).withCost fun x _ =>
      flatTransFactor C_disk x.p * (x.S.size + x.P.encode.length + (x.C ⟨0, x.hs⟩).verts.length + 1)) := by
  by_cases hw1 : 1 < 2 ^ w
  · have W := flatTransCoreMod_wired hw1 hpCore hpWram hpArr hdisk
    have Wje := flatJumpElimCoreMod_wired hw1 W.hpJE hpWram hpArr
    have hPrep := flatPrepareInnerLabels_meets (get_proc Wje.hpTop "flat_je_prepare")
      Wje.hMarkRing Wje.hOrient Wje.hPrepRing Wje.hReadWit Wje.hAlign Wje.hBuild
    have hStage1 := flatJumpElimStage1_meets (get_proc Wje.hpTop "flat_je_stage1")
      hPrep Wje.hForestPass Wje.hDiff Wje.hSurv Wje.hRemap
    have hStage2 := flatJumpElimStage2_meets (get_proc Wje.hpTop "flat_je_stage2")
      Wje.hForestPass Wje.hUnion Wje.hDiff Wje.hPass3 Wje.hExtract
    have hje := flatJumpElim_compact_meets (get_proc Wje.hpTop "flat_jump_elim") hStage1 hStage2
    have hfg := flatFindGoodBlock_meets (get_proc W.hpTop "flat_find_good_block") W.htest
    exact findFlatTransaction_meets (get_proc W.hpTop "find_flat_transaction")
      W.hcopy W.hinc hje hfg W.hext
  · have hproc := get_proc (flatTransCoreMod_placed_top hpCore) "find_flat_transaction"
    sep_enter _ with _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw3
    wr_omega

end

end MinorDecomp.Wall

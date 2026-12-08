module

public import MinorDecomp.Lean.TubrAlgoSmallPack
public import MinorDecomp.Lean.TubrAlgoSmallMath
public import MinorDecomp.Lean.SBDSplitFamily
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen, Lemma 13.7 (`lem:tubrtoubrremovesmallchipsalg`)

This file implements and verifies `tubrSmall`, the deterministic Word-RAM algorithm for
**Korhonen, Lemma 13.7**: given `k ≥ 1`, `r ≥ rank(Gc)`, and a compact trivial star superbranch
decomposition `St0` of a normal `k`-tangle-unbreakable hypergraph `Gc` with `multiplicity(Gc) ≤ 3`
and no `(chipS p, chipH p, p)`-chips for `1 ≤ p < k`, `tubrSmall` enumerates all `(chipH k, k)`-prechips
via `tubrSmallEnum` (Lemma 7.3 + internal-connectedness filter), greedily packs a maximal
pairwise-disjoint family of `(chipS k, chipH k, k)`-smallchips via `tubrSmallPack`, and splits
them off root `0` via `sbdSplitFamily` (Lemma 8.3).

Running time: `k^{O(k(k + r))} · (‖Gc‖ + 1)` (parameter-free, fixed word size).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph

/-! ## Procedure: `tubrSmall` (Korhonen, Lemma 13.7) -/

/-- **Korhonen, Lemma 13.7 (`lem:tubrtoubrremovesmallchipsalg`)**: remove all
`(chipS k, chipH k, k)`-smallchips from a compact trivial star `SBDState` at `stDescP`.
Parameters `s = chipS k`, `h = chipH k`, `k`, `r`, `d`, `nV`, and `vCap = St0.hg.capV` are
passed at run time so the program is parameter-free. -/
wram_def tubrSmall (smallEnumP smallPackP splitFamP : ℕ)
    (stDescP, d, nV, vCap, s, h, k, r,
     iP, xP, vOutP, bdOutP, hdrP, cP, cntLcP, mP, qP, emP, outP, posP,
     keysP, pVertsP, pOffP, pEdgesP, mPosP,
     ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP,
     nodeOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  if k < 2 {
    return 0
  } else {
    h6 := 6 * h
    if h6 < nV {
      if d < 3 {
        return 0
      } else {
        hgDescP := mem[stDescP + 1]
        M := smallEnumP(hgDescP, d, vCap, h, k, r,
          iP, xP, vOutP, bdOutP, hdrP, cP, cntLcP, mP, qP, emP, outP, posP,
          keysP, pVertsP, pOffP, pEdgesP, mPosP)
        numParts := smallPackP(hgDescP, M, k, vCap, s,
          keysP, pVertsP, pOffP, pEdgesP,
          ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP)
        u := splitFamP(stDescP, 0, offP, edgesP, numParts,
          nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
        return 0
      }
    } else {
      return 0
    }
  }
}

/-! ## Pure math helpers for Lemma 13.7 wrapper -/

/-- The number of subsets of `U` of cardinality `≤ r` is at most `(U.card + 1)^r`. -/
private lemma card_subsets_le_pow {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ) :
    (U.powerset.filter fun Y => Y.card ≤ r).card ≤ (U.card + 1) ^ r := by
  induction r with
  | zero =>
    have hsub : U.powerset.filter (fun Y => Y.card ≤ 0) ⊆ {∅} := by
      intro Y hY
      rw [Finset.mem_filter] at hY
      rw [Finset.mem_singleton, Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hY.2)]
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ r ih =>
    have hsplit : U.powerset.filter (fun Y => Y.card ≤ r + 1) ⊆
        {∅} ∪ U.biUnion (fun u =>
          (U.powerset.filter fun Y => Y.card ≤ r).image (insert u)) := by
      intro Y hY
      rw [Finset.mem_filter, Finset.mem_powerset] at hY
      rw [Finset.mem_union, Finset.mem_singleton]
      by_cases hne : Y.Nonempty
      · right
        obtain ⟨u, hu⟩ := hne
        rw [Finset.mem_biUnion]
        refine ⟨u, hY.1 hu, Finset.mem_image.mpr ⟨Y.erase u, ?_, Finset.insert_erase hu⟩⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨(Finset.erase_subset u Y).trans hY.1, ?_⟩
        rw [Finset.card_erase_of_mem hu]
        have := Finset.card_pos.mpr ⟨u, hu⟩
        wr_omega
      · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
    have h1 := Finset.card_le_card hsplit
    have h2 := Finset.card_union_le {∅} (U.biUnion fun u =>
      (U.powerset.filter fun Y => Y.card ≤ r).image (insert u))
    have h3 : (U.biUnion fun u =>
        (U.powerset.filter fun Y => Y.card ≤ r).image (insert u)).card ≤
        U.card * (U.card + 1) ^ r := by
      calc _ ≤ ∑ u ∈ U, ((U.powerset.filter fun Y => Y.card ≤ r).image (insert u)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ U, (U.powerset.filter fun Y => Y.card ≤ r).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = U.card * (U.powerset.filter fun Y => Y.card ≤ r).card := by simp
        _ ≤ U.card * (U.card + 1) ^ r := Nat.mul_le_mul_left _ ih
    have hpow : 1 ≤ (U.card + 1) ^ r := Nat.one_le_pow _ _ (by wr_omega)
    calc (U.powerset.filter fun Y => Y.card ≤ r + 1).card
        ≤ 1 + U.card * (U.card + 1) ^ r := by
            have : ({∅} : Finset (Finset α)).card = 1 := Finset.card_singleton ∅
            wr_omega
      _ ≤ (U.card + 1) ^ r + U.card * (U.card + 1) ^ r := Nat.add_le_add_right hpow _
      _ = (U.card + 1) * (U.card + 1) ^ r := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
      _ = (U.card + 1) ^ (r + 1) := by rw [pow_succ']

/-- In a hypergraph with `multiplicity ≤ 3` and `rank ≤ r`, any set `A ⊆ G.edges` spanning at most
`h` vertices has cardinality `≤ 3 * (h + 1)^r = tubrEnumT h r`. -/
private lemma card_le_tubrEnumT {G : HGraph ℕ ℕ} {h r : ℕ} {A : Finset ℕ}
    (hmult : G.multiplicity ≤ 3) (hrk : G.rank ≤ r)
    (hAG : A ⊆ G.edges) (hVle : (G.edgeVerts A).card ≤ h) :
    A.card ≤ tubrEnumT h r := by
  unfold tubrEnumT
  have him_sub : A.image G.inc ⊆ (G.edgeVerts A).powerset.filter fun Y => Y.card ≤ r := by
    intro Y hY
    obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp hY
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun v hv => HGraph.mem_edgeVerts.mpr ⟨e, heA, hv⟩, ?_⟩
    exact (Finset.le_sup (f := fun e => (G.inc e).card) (hAG heA)).trans hrk
  have him_card : (A.image G.inc).card ≤ (h + 1) ^ r := by
    calc (A.image G.inc).card
        ≤ ((G.edgeVerts A).powerset.filter fun Y => Y.card ≤ r).card := Finset.card_le_card him_sub
      _ ≤ ((G.edgeVerts A).card + 1) ^ r := card_subsets_le_pow _ _
      _ ≤ (h + 1) ^ r := Nat.pow_le_pow_left (by wr_omega) r
  have hfib : ∀ Y ∈ A.image G.inc, (A.filter fun e => G.inc e = Y).card ≤ 3 := by
    intro Y hY
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hY
    have hsub : A.filter (fun e => G.inc e = G.inc e₀) ⊆
        G.edges.filter (fun e => G.inc e = G.inc e₀) :=
      Finset.filter_subset_filter _ hAG
    have hle1 : (A.filter fun e => G.inc e = G.inc e₀).card ≤ G.edgeMult e₀ :=
      Finset.card_le_card hsub
    have hle2 : G.edgeMult e₀ ≤ G.multiplicity := Finset.le_sup (f := G.edgeMult) (hAG he₀)
    wr_omega
  calc A.card = ∑ Y ∈ A.image G.inc, (A.filter fun e => G.inc e = Y).card :=
          Finset.card_eq_sum_card_image G.inc A
    _ ≤ ∑ _Y ∈ A.image G.inc, 3 := Finset.sum_le_sum hfib
    _ = (A.image G.inc).card * 3 := by simp
    _ = 3 * (A.image G.inc).card := Nat.mul_comm _ _
    _ ≤ 3 * (h + 1) ^ r := Nat.mul_le_mul_left 3 him_card

/-- Bridge from `PackCsrInv` to `ValidCSROff` on the exact prefixes `off.take (numParts + 1)` and
`edges.take pos`. -/
private lemma packCsrInv_to_validCSROff {G : HGraph ℕ ℕ} {s h k d numParts pos : ℕ}
    {off edges used : List ℕ}
    (hP : PackCsrInv G s h k d off edges used numParts pos) :
    ValidCSROff (off.take (numParts + 1)) (edges.take pos) numParts := by
  have hget : ∀ j ≤ numParts, (off.take (numParts + 1)).getD j 0 = off.getD j 0 := fun j hj => by
    have hlt1 : j < (off.take (numParts + 1)).length := by
      rw [List.length_take]; have := hP.len_off; wr_omega
    have hlt2 : j < off.length := by have := hP.len_off; wr_omega
    rw [List.getD_eq_getElem _ _ hlt1, List.getElem_take, ← List.getD_eq_getElem _ _ hlt2]
  refine ⟨by rw [List.length_take, Nat.min_eq_left hP.len_off],
    by rw [hget 0 (Nat.zero_le _)]; exact hP.off_0,
    by rw [hget numParts (le_refl _), hP.off_num, List.length_take,
         Nat.min_eq_left (le_trans hP.pos_le hP.len_edges)],
    fun j hj => by rw [hget j (by wr_omega), hget (j + 1) (by wr_omega)]; exact le_of_lt (hP.off_strict j hj)⟩

/-- `csrSlice` on the `take` prefixes equals `prechipSlice` on the full buffers. -/
private lemma csrSlice_take_eq_prechipSlice {G : HGraph ℕ ℕ} {s h k d numParts pos i : ℕ}
    {off edges used : List ℕ}
    (hP : PackCsrInv G s h k d off edges used numParts pos) (hi : i < numParts) :
    csrSlice (off.take (numParts + 1)) (edges.take pos) i = prechipSlice edges off i := by
  have hget : ∀ j ≤ numParts, (off.take (numParts + 1)).getD j 0 = off.getD j 0 := fun j hj => by
    have hlt1 : j < (off.take (numParts + 1)).length := by
      rw [List.length_take]; have := hP.len_off; wr_omega
    have hlt2 : j < off.length := by have := hP.len_off; wr_omega
    rw [List.getD_eq_getElem _ _ hlt1, List.getElem_take, ← List.getD_eq_getElem _ _ hlt2]
  unfold csrSlice prechipSlice
  rw [hget i (by wr_omega), hget (i + 1) (by wr_omega)]
  have hle : off.getD (i + 1) 0 ≤ pos := hP.off_le (i + 1) (by wr_omega)
  have hlt : off.getD i 0 < off.getD (i + 1) 0 := hP.off_strict i hi
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]

/-- Sum of incidences of any nodup subset of `range d` in `St0.hg` is `≤ St0.hg.totalInc`. -/
private lemma sum_inc_nodup_le_totalInc_sm {S : HGState} {d : ℕ} {es : List ℕ}
    (hV : S.Valid) (hedges : S.toHGraph.edges = Finset.range d)
    (hnd : es.Nodup) (hsub : ∀ e ∈ es, e < d) :
    (es.map fun e => (S.toHGraph.inc e).card).sum ≤ S.totalInc := by
  rw [← List.sum_toFinset _ hnd]
  have hsubF : es.toFinset ⊆ S.toHGraph.edges := fun e he => by
    rw [hedges, Finset.mem_range]; exact hsub e (List.mem_toFinset.mp he)
  exact (Finset.sum_le_sum_of_subset hsubF).trans (le_of_eq hV.totalInc_eq.symm)

/-- `chipS k ≥ 1` and `2 * chipS k ≤ chipH k` for every `k ≥ 1`. -/
private lemma chipS_pos_and_two_le {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ chipS k ∧ 2 * chipS k ≤ chipH k := by
  have hs : 1 ≤ chipS k := by
    unfold chipS
    rw [ite_eq_right (by wr_omega)]
    exact Nat.one_le_pow _ _ hk
  have hh : 2 * chipS k ≤ chipH k := by
    unfold chipH chipU chipS
    rw [ite_eq_right (by wr_omega), ite_eq_right (by wr_omega)]
    have hpow : k ^ (2 * k) = k * k ^ (2 * k - 1) := by
      conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by wr_omega, pow_succ']
    rw [hpow]
    exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hk)
  exact ⟨hs, hh⟩

/-! ## Input, scratch bundles, postcondition, and cost of `tubrSmall` -/

/-- Explicit time bound for **Korhonen, Lemma 13.7** (`tubrSmall`):
`k^{O(k(k + r))} · (d + vCap + totalInc + 1)`. -/
def tubrSmallCost (d vCap k r totInc : ℕ) : ℕ :=
  tubrEnumStepCost (chipH k) k r * d +
  tubrSmallPackCost (d * tubrEnumEdgeBound (chipH k) k) k vCap d r (tubrEnumT (chipH k) r) +
  1700 * totInc + 5700 * d + 2500

/-- Input bundle for `tubrSmallSpec`. -/
structure TubrSmallIn where
  Gc : HGraph ℕ ℕ
  stL : SBDLayout
  St0 : SBDState
  edgeIds : List ℕ
  d : ℕ
  nV : ℕ
  k : ℕ
  r : ℕ
  -- Enumeration + `lcChip` scratch
  iBuf : List ℕ
  xBuf : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  cb : List ℕ
  mb : List ℕ
  qb : List ℕ
  out : List ℕ
  keys : List ℕ
  pVerts : List ℕ
  pOff : List ℕ
  pEdges : List ℕ
  -- Packing scratch
  ord : List ℕ
  tmp : List ℕ
  cnt : List ℕ
  vList : List ℕ
  accBuf : List ℕ
  off : List ℕ
  edges : List ℕ
  -- `sbdSplitFamily` scratch
  nodeOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ

/-- Packed spatial bundle for the `lcChip`/enumeration scratch arrays (excluding `vOut`, `bdOut`,
`keys`, `pVerts`, `pOff`, `pEdges` which are shared across phases). -/
def tubrSmallLcAssn (iP xP hdrP cP cntLcP mP qP emP outP posP mPosP : ℕ)
    (capE h : ℕ) (iBuf xBuf cb mb qb out : List ℕ)
    (a0 a1 z m0 m1 : ℕ) : Assn :=
  Assn.list emP (List.replicate capE 0) * Assn.list iP iBuf * Assn.list xP xBuf *
  (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb *
  Assn.list cntLcP (List.replicate (h + 1 + 1) 0) * Assn.list mP mb *
  Assn.list qP qb * Assn.list outP out * (posP ↦ z) * (mPosP ↦ m0) * (mPosP + 1 ↦ m1)

/-- Packed spatial bundle for the prechip table `(keys, pVerts, pOff, pEdges)`. -/
def tubrSmallTblAssn (keysP pVertsP pOffP pEdgesP : ℕ)
    (keys pVerts pOff pEdges : List ℕ) : Assn :=
  Assn.list keysP keys * Assn.list pVertsP pVerts *
  Assn.list pOffP pOff * Assn.list pEdgesP pEdges

/-- Packed spatial bundle for the packing scratch arrays (excluding `off`, `edges`). -/
def tubrSmallPackOnlyAssn (ordP tmpP cntP usedP vListP accBufP npP : ℕ)
    (d : ℕ) (ord tmp cnt vList accBuf : List ℕ) (n0 n1 : ℕ) : Assn :=
  Assn.list ordP ord * Assn.list tmpP tmp * Assn.list cntP cnt *
  Assn.list usedP (List.replicate d 0) * Assn.list vListP vList *
  Assn.list accBufP accBuf * (npP ↦ n0) * (npP + 1 ↦ n1)

/-- Packed spatial bundle for the `sbdSplitFamily` scratch arrays (excluding `vOut`, `bdOut`, `off`, `edges`). -/
def tubrSmallSfOnlyAssn (nodeOutP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (nodeOut gBdOut touched mapOut : List ℕ) (b0 b1 c0 c1 d0 d1 : ℕ) : Assn :=
  Assn.list nodeOutP nodeOut * Assn.list gBdOutP gBdOut * Assn.list tcP touched *
  Assn.list moP mapOut * (ohP ↦ b0) * (ohP + 1 ↦ b1) *
  (o2P ↦ c0) * (o2P + 1 ↦ c1) * (om2P ↦ d0) * (om2P + 1 ↦ d1)

/-- Preconditions for `tubrSmallSpec` (Korhonen, Lemma 13.7 + capacities and word bounds). -/
structure TubrSmallIn.Ok (w : ℕ) (I : TubrSmallIn) : Prop where
  hk : 1 ≤ I.k
  hlen_ei : I.edgeIds.length = I.d
  hTriv : TrivSBDInv I.Gc I.nV I.edgeIds I.St0
  hverts : I.Gc.verts = Finset.range I.nV
  htunb : I.Gc.IsTangleUnbreakable I.k
  hmult3 : I.Gc.multiplicity ≤ 3
  hrk : I.Gc.rank ≤ I.r
  hnoChipLt : ∀ p : ℕ, 1 ≤ p → p < I.k → ∀ D : Finset ℕ, ¬ I.Gc.IsChip (chipS p) (chipH p) p D
  -- SBD pool capacities for up to `d` splits
  hcapN : I.St0.nodeNext + I.d ≤ I.St0.capN
  hcapTE : I.St0.teNext + I.d ≤ I.St0.capTE
  hcapA : I.St0.adhNext + I.St0.hg.totalInc ≤ I.St0.capA
  hcapV : I.St0.vNext + 2 * I.St0.hg.totalInc ≤ I.St0.hg.capV
  hcapE : I.St0.hg.edgeNext + 3 * I.d ≤ I.St0.hg.capE
  hcapI : I.St0.hg.incNext + 3 * I.St0.hg.totalInc ≤ I.St0.hg.capI
  -- Enumeration + packing + split scratch sizes
  hiBuf : 2 * tubrEnumT (chipH I.k) I.r + 1 ≤ I.iBuf.length
  hxBuf : I.k ≤ I.xBuf.length
  hvO_lc : I.r * I.iBuf.length ≤ I.vOut.length
  hbO_lc : I.r * I.iBuf.length ≤ I.bdOut.length
  hvO_sf : I.St0.hg.totalInc ≤ I.vOut.length
  hbO_sf : I.St0.hg.totalInc ≤ I.bdOut.length
  hcb : tubrEnumT (chipH I.k) I.r + 1 ≤ I.cb.length
  hmb : I.mb.length = 4
  hqb : I.qb.length = tubrEnumT (chipH I.k) I.r + 1
  hout : tubrEnumEdgeBound (chipH I.k) I.k * (tubrEnumT (chipH I.k) I.r + 1) ≤ I.out.length
  hkeys : I.d * tubrEnumEdgeBound (chipH I.k) I.k * I.k ≤ I.keys.length
  hpv : I.d * tubrEnumEdgeBound (chipH I.k) I.k ≤ I.pVerts.length
  hpoff : I.d * tubrEnumEdgeBound (chipH I.k) I.k + 1 ≤ I.pOff.length
  hpe : I.d * tubrEnumEdgeBound (chipH I.k) I.k * tubrEnumT (chipH I.k) I.r ≤ I.pEdges.length
  hord : I.d * tubrEnumEdgeBound (chipH I.k) I.k ≤ I.ord.length
  htmp : I.d * tubrEnumEdgeBound (chipH I.k) I.k ≤ I.tmp.length
  hcnt : I.cnt.length = I.St0.hg.capV + 1
  hvl : chipS I.k + I.r * tubrEnumT (chipH I.k) I.r ≤ I.vList.length
  hacc : I.d ≤ I.accBuf.length
  hoff : I.d + 1 ≤ I.off.length
  hedges : I.d ≤ I.edges.length
  hno : I.d ≤ I.nodeOut.length
  hgbd : I.St0.hg.totalInc ≤ I.gBdOut.length
  htc : 2 * I.St0.hg.totalInc ≤ I.touched.length
  hmo : I.d ≤ I.mapOut.length
  -- Word bounds
  hAd : I.stL.AddrsOk I.St0 w
  hnW : I.St0.nodeNext + I.d < 2 ^ w
  h2teW : 2 * (I.St0.teNext + I.d) < 2 ^ w
  haW : I.St0.adhNext + I.St0.hg.totalInc < 2 ^ w
  hvW : I.St0.vNext + 2 * I.St0.hg.totalInc + 1 < 2 ^ w
  h2sW : 2 * I.St0.hg.totalInc + 1 < 2 ^ w
  hnumW : I.St0.hg.numEdges + 2 * I.d + 4 < 2 ^ w
  htotW : I.St0.hg.totalInc + 3 * I.St0.hg.totalInc < 2 ^ w
  hdegW : ∀ lv < I.St0.hg.capV, I.St0.hg.vDeg.getD lv 0 + 3 * I.d + 3 < 2 ^ w
  hszW : I.St0.nSize.getD 0 0 + I.St0.hg.totalInc + 2 < 2 ^ w
  hdsW : I.d + 2 * I.St0.hg.totalInc + 2 < 2 ^ w
  hwI : I.iBuf.length + 2 < 2 ^ w
  hwk : I.k + 2 < 2 ^ w
  hwh6 : 6 * chipH I.k + 2 < 2 ^ w
  hwT : tubrEnumT (chipH I.k) I.r + 2 < 2 ^ w
  hwrT : chipS I.k + I.r * tubrEnumT (chipH I.k) I.r + 1 < 2 ^ w
  hwO : I.out.length + 2 < 2 ^ w
  hwnV : I.nV + 2 < 2 ^ w
  hwvCap : I.St0.hg.capV + 2 < 2 ^ w
  hwd : I.d + 2 < 2 ^ w
  hwM : I.d * tubrEnumEdgeBound (chipH I.k) I.k + 1 < 2 ^ w
  hwMk : I.d * tubrEnumEdgeBound (chipH I.k) I.k * I.k < 2 ^ w
  hwP : I.d * tubrEnumEdgeBound (chipH I.k) I.k * tubrEnumT (chipH I.k) I.r < 2 ^ w
  hw3 : 3 < 2 ^ w

/-- Postcondition of **Korhonen, Lemma 13.7 (`lem:tubrtoubrremovesmallchipsalg`)** on `St'`. -/
structure TubrSmallPost (I : TubrSmallIn) (St' : SBDState) : Prop where
  validAdh : St'.ValidAdh I.Gc
  seps : ∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
    2 ≤ St'.activeTree.degree x → 2 ≤ St'.activeTree.degree y →
    (validAdh.valid.toSBD.adh x y).card < I.k ∧
      I.Gc.IsDoublyTriWellLinked (validAdh.valid.toSBD.edgeSide x y)
  torsos : ∀ z : St'.ActiveNode, 2 ≤ St'.activeTree.degree z →
    (validAdh.valid.toSBD.torso z).verts.card ≤ 6 * chipH I.k ∨
    ((validAdh.valid.toSBD.torso z).IsTangleUnbreakable I.k ∧
     (∀ D : Finset St'.ActiveNode, ¬ (validAdh.valid.toSBD.torso z).IsSmallChip (chipS I.k) (chipH I.k) I.k D) ∧
     (∀ p : ℕ, 1 ≤ p → p < I.k →
       ∀ D : Finset St'.ActiveNode, ¬ (validAdh.valid.toSBD.torso z).IsChip (chipS p) (chipH p) p D) ∧
     (∀ A : Finset St'.ActiveNode, (validAdh.valid.toSBD.torso z).IsMultViolator 3 A →
       ((validAdh.valid.toSBD.torso z).edgeVerts A).card = I.k - 1))
  caps : St'.capN = I.St0.capN ∧ St'.capTE = I.St0.capTE ∧ St'.capA = I.St0.capA ∧
    St'.capVG = I.St0.capVG ∧ St'.hg.capV = I.St0.hg.capV ∧ St'.hg.capE = I.St0.hg.capE ∧
    St'.hg.capI = I.St0.hg.capI
  nodeNext_le : St'.nodeNext ≤ I.St0.nodeNext + I.d
  teNext_le : St'.teNext ≤ I.St0.teNext + I.d
  adhNext_le : St'.adhNext ≤ I.St0.adhNext + I.St0.hg.totalInc
  vNext_le : St'.vNext ≤ I.St0.vNext + 2 * I.St0.hg.totalInc
  edgeNext_le : St'.hg.edgeNext ≤ I.St0.hg.edgeNext + 3 * I.d
  incNext_le : St'.hg.incNext ≤ I.St0.hg.incNext + 3 * I.St0.hg.totalInc
  totInc_le : St'.hg.totalInc ≤ I.St0.hg.totalInc + 2 * I.St0.hg.totalInc

/-- Specification of **Korhonen, Lemma 13.7 (`lem:tubrtoubrremovesmallchipsalg`)**. -/
def tubrSmallSpec (w : ℕ) : Spec TubrSmallIn where
  pre := fun I args =>
    ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntLcP : ℕ)
      (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ)
      (keysP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ) (mPosP : ℕ)
      (ordP : ℕ) (tmpP : ℕ) (cntP : ℕ) (usedP : ℕ) (vListP : ℕ) (accBufP : ℕ)
      (offP : ℕ) (edgesP : ℕ) (npP : ℕ)
      (nodeOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (a0 : ℕ) (a1 : ℕ) (z : ℕ) (m0 : ℕ) (m1 : ℕ) (n0 : ℕ) (n1 : ℕ)
      (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ) (d0 : ℕ) (d1 : ℕ),
      ⌜args = [I.stL.descP, I.d, I.nV, I.St0.hg.capV, chipS I.k, chipH I.k, I.k, I.r,
          iP, xP, vOutP, bdOutP, hdrP, cP, cntLcP, mP, qP, emP, outP, posP,
          keysP, pVertsP, pOffP, pEdgesP, mPosP,
          ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP,
          nodeOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        I.Ok w ∧
        iP + I.iBuf.length < 2 ^ w ∧ xP + I.xBuf.length < 2 ^ w ∧
        vOutP + I.vOut.length < 2 ^ w ∧ bdOutP + I.bdOut.length < 2 ^ w ∧
        hdrP + 2 < 2 ^ w ∧ cntLcP + (chipH I.k + 1 + 1) < 2 ^ w ∧
        qP + (tubrEnumT (chipH I.k) I.r + 1) < 2 ^ w ∧ outP + I.out.length < 2 ^ w ∧
        keysP + I.keys.length < 2 ^ w ∧ pVertsP + I.pVerts.length < 2 ^ w ∧
        pOffP + I.pOff.length < 2 ^ w ∧ pEdgesP + I.pEdges.length < 2 ^ w ∧
        mPosP + 2 < 2 ^ w ∧
        ordP + I.ord.length < 2 ^ w ∧ tmpP + I.tmp.length < 2 ^ w ∧
        cntP + (I.St0.hg.capV + 1) < 2 ^ w ∧ usedP + I.d < 2 ^ w ∧
        vListP + I.vList.length < 2 ^ w ∧ accBufP + I.accBuf.length < 2 ^ w ∧
        offP + I.off.length < 2 ^ w ∧ edgesP + I.edges.length < 2 ^ w ∧ npP + 2 < 2 ^ w ∧
        nodeOutP + I.nodeOut.length < 2 ^ w ∧ gBdOutP + I.gBdOut.length < 2 ^ w ∧
        tcP + I.touched.length < 2 ^ w ∧ moP + I.mapOut.length < 2 ^ w ∧
        ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
      sbdAssn I.stL I.St0 *
      Assn.list vOutP I.vOut * Assn.list bdOutP I.bdOut *
      Assn.list offP I.off * Assn.list edgesP I.edges *
      tubrSmallLcAssn iP xP hdrP cP cntLcP mP qP emP outP posP mPosP
        I.St0.hg.capE (chipH I.k) I.iBuf I.xBuf I.cb I.mb I.qb I.out a0 a1 z m0 m1 *
      tubrSmallTblAssn keysP pVertsP pOffP pEdgesP I.keys I.pVerts I.pOff I.pEdges *
      tubrSmallPackOnlyAssn ordP tmpP cntP usedP vListP accBufP npP
        I.d I.ord I.tmp I.cnt I.vList I.accBuf n0 n1 *
      tubrSmallSfOnlyAssn nodeOutP gBdOutP tcP moP ohP o2P om2P
        I.nodeOut I.gBdOut I.touched I.mapOut b0 b1 c0 c1 d0 d1
  post := fun I args r =>
    ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntLcP : ℕ)
      (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ)
      (keysP : ℕ) (pVertsP : ℕ) (pOffP : ℕ) (pEdgesP : ℕ) (mPosP : ℕ)
      (ordP : ℕ) (tmpP : ℕ) (cntP : ℕ) (usedP : ℕ) (vListP : ℕ) (accBufP : ℕ)
      (offP : ℕ) (edgesP : ℕ) (npP : ℕ)
      (nodeOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (St' : SBDState)
      (iBuf' : List ℕ) (xBuf' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ)
      (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ)
      (keys' : List ℕ) (pVerts' : List ℕ) (pOff' : List ℕ) (pEdges' : List ℕ)
      (ord' : List ℕ) (tmp' : List ℕ) (cnt' : List ℕ) (vList' : List ℕ) (accBuf' : List ℕ)
      (off' : List ℕ) (edges' : List ℕ)
      (nodeOut' : List ℕ) (gBdOut' : List ℕ) (touched' : List ℕ) (mapOut' : List ℕ)
      (a0' : ℕ) (a1' : ℕ) (z' : ℕ) (m0' : ℕ) (m1' : ℕ) (n0' : ℕ) (n1' : ℕ)
      (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ) (d0' : ℕ) (d1' : ℕ),
      ⌜args = [I.stL.descP, I.d, I.nV, I.St0.hg.capV, chipS I.k, chipH I.k, I.k, I.r,
          iP, xP, vOutP, bdOutP, hdrP, cP, cntLcP, mP, qP, emP, outP, posP,
          keysP, pVertsP, pOffP, pEdgesP, mPosP,
          ordP, tmpP, cntP, usedP, vListP, accBufP, offP, edgesP, npP,
          nodeOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        r = 0 ∧
        TubrSmallPost I St' ∧
        I.stL.AddrsOk St' w ∧
        iBuf'.length = I.iBuf.length ∧ xBuf'.length = I.xBuf.length ∧
        vOut'.length = I.vOut.length ∧ bdOut'.length = I.bdOut.length ∧
        cb'.length = I.cb.length ∧ mb'.length = I.mb.length ∧
        qb'.length = I.qb.length ∧ out'.length = I.out.length ∧
        keys'.length = I.keys.length ∧ pVerts'.length = I.pVerts.length ∧
        pOff'.length = I.pOff.length ∧ pEdges'.length = I.pEdges.length ∧
        ord'.length = I.ord.length ∧ tmp'.length = I.tmp.length ∧
        cnt'.length = I.cnt.length ∧ vList'.length = I.vList.length ∧
        accBuf'.length = I.accBuf.length ∧ off'.length = I.off.length ∧
        edges'.length = I.edges.length ∧ nodeOut'.length = I.nodeOut.length ∧
        gBdOut'.length = I.gBdOut.length ∧ touched'.length = I.touched.length ∧
        mapOut'.length = I.mapOut.length⌝ *
      sbdAssn I.stL St' *
      Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      Assn.list offP off' * Assn.list edgesP edges' *
      tubrSmallLcAssn iP xP hdrP cP cntLcP mP qP emP outP posP mPosP
        I.St0.hg.capE (chipH I.k) iBuf' xBuf' cb' mb' qb' out' a0' a1' z' m0' m1' *
      tubrSmallTblAssn keysP pVertsP pOffP pEdgesP keys' pVerts' pOff' pEdges' *
      tubrSmallPackOnlyAssn ordP tmpP cntP usedP vListP accBufP npP
        I.d ord' tmp' cnt' vList' accBuf' n0' n1' *
      tubrSmallSfOnlyAssn nodeOutP gBdOutP tcP moP ohP o2P om2P
        nodeOut' gBdOut' touched' mapOut' b0' b1' c0' c1' d0' d1'

/-! ## Spatial packing lemmas for `tubrSmall` -/

private def smFrame (A : Assn) : Assn := A

private lemma sm_sbd_split_hg (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      hgAssn L.hgL S.hg *
      smFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S *
        Assn.list L.vGlobP S.vGlob * Assn.list L.eToHP S.eToH * Assn.list L.gMarkP S.gMark) := by
  unfold sbdAssn sbdArenaAssn smFrame; ac_rfl

private lemma sm_sbd_split_desc (L : SBDLayout) (S : SBDState) :
    sbdAssn L S =
      Assn.list L.descP L.descList *
      smFrame (Assn.list L.hdrP [S.nodeNext, S.teNext, S.adhNext, S.vNext, S.root] *
        sbdNodeAssn L S * sbdEdgeAssn L S * sbdAdhAssn L S * sbdArenaAssn L S) := by
  unfold sbdAssn smFrame; ac_rfl

private lemma sm_lc_unfold (iP xP hdrP cP cntLcP mP qP emP outP posP mPosP : ℕ)
    (capE h : ℕ) (iBuf xBuf cb mb qb out : List ℕ) (a0 a1 z m0 m1 : ℕ) :
    tubrSmallLcAssn iP xP hdrP cP cntLcP mP qP emP outP posP mPosP capE h iBuf xBuf cb mb qb out a0 a1 z m0 m1 =
      Assn.list emP (List.replicate capE 0) * Assn.list iP iBuf * Assn.list xP xBuf *
      (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb *
      Assn.list cntLcP (List.replicate (h + 1 + 1) 0) * Assn.list mP mb *
      Assn.list qP qb * Assn.list outP out * (posP ↦ z) * (mPosP ↦ m0) * (mPosP + 1 ↦ m1) := rfl

private lemma sm_tbl_unfold (keysP pVertsP pOffP pEdgesP : ℕ) (keys pVerts pOff pEdges : List ℕ) :
    tubrSmallTblAssn keysP pVertsP pOffP pEdgesP keys pVerts pOff pEdges =
      Assn.list keysP keys * Assn.list pVertsP pVerts *
      Assn.list pOffP pOff * Assn.list pEdgesP pEdges := rfl

private lemma sm_packOnly_unfold (ordP tmpP cntP usedP vListP accBufP npP : ℕ)
    (d : ℕ) (ord tmp cnt vList accBuf : List ℕ) (n0 n1 : ℕ) :
    tubrSmallPackOnlyAssn ordP tmpP cntP usedP vListP accBufP npP d ord tmp cnt vList accBuf n0 n1 =
      Assn.list ordP ord * Assn.list tmpP tmp * Assn.list cntP cnt *
      Assn.list usedP (List.replicate d 0) * Assn.list vListP vList *
      Assn.list accBufP accBuf * (npP ↦ n0) * (npP + 1 ↦ n1) := rfl

private lemma sm_sfBuf_pack (I : SplitFamilyIn)
    (offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P : ℕ)
    (nodeOut vOut bdOut gBdOut touched mapOut : List ℕ)
    (b0 b1 c0 c1 d0 d1 : ℕ) :
    Assn.list offP I.off * Assn.list edgesP I.edges *
      Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      tubrSmallSfOnlyAssn nodeOutP gBdOutP tcP moP ohP o2P om2P
        nodeOut gBdOut touched mapOut b0 b1 c0 c1 d0 d1 =
      sbdSplitFamBufAssn I offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
        nodeOut vOut bdOut gBdOut touched mapOut b0 b1 c0 c1 d0 d1 := by
  unfold tubrSmallSfOnlyAssn sbdSplitFamBufAssn; ac_rfl

/-! ## Trivial base cases and cost arithmetic for `tubrSmall` -/

/-- Base case for `TubrSmallPost` when `k < 2`, `nV ≤ 6 * chipH k`, or `d < 3`. -/
private lemma tubrSmallPost_trivial {w : ℕ} {I : TubrSmallIn} (hOk : I.Ok w)
    (hcase : I.k < 2 ∨ I.nV ≤ 6 * chipH I.k ∨ I.d < 3) :
    TubrSmallPost I I.St0 := by
  obtain ⟨hVA0, hdeg2_iff, hno_int_sep, hIsoTriv⟩ := trivSBDInv_validAdh hOk.hTriv
  refine ⟨hVA0, fun x y hxy hx hy => (hno_int_sep hVA0 x y hxy ⟨hx, hy⟩).elim,
    fun z hz => ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  have hz0 : z.1 = 0 := (hdeg2_iff z).mp hz
  have h0_lt : 0 < I.St0.capN := by simpa [hz0] using z.2.1
  have h0_act : I.St0.nActive.getD 0 0 = 1 := by simpa [hz0] using z.2.2
  let t0 : I.St0.ActiveNode := ⟨0, h0_lt, h0_act⟩
  have hz_eq : z = t0 := Subtype.ext hz0
  have hdeg0 : 2 ≤ I.St0.activeTree.degree t0 := hz_eq ▸ hz
  let φ0 := SBDState.torsoHGraph_iso_toSBD_torso hVA0 hdeg0
  have hnorm0 : (hVA0.valid.toSBD.torso t0).IsNormal := hVA0.valid.toSBD.torso_isNormal hdeg0
  have htubr0 : (hVA0.valid.toSBD.torso t0).IsTangleUnbreakable I.k :=
    (φ0.isTangleUnbreakable_iff).mpr ((hIsoTriv.isTangleUnbreakable_iff).mp hOk.htunb)
  have hnoChipLt0 : ∀ p : ℕ, 1 ≤ p → p < I.k → ∀ D : Finset I.St0.ActiveNode,
      ¬ (hVA0.valid.toSBD.torso t0).IsChip (chipS p) (chipH p) p D := fun p hp1 hpk =>
    (φ0.no_chip_iff).mpr ((hIsoTriv.no_chip_iff).mp (hOk.hnoChipLt p hp1 hpk))
  have hnoMult3_0 : ∀ A : Finset I.St0.ActiveNode, ¬ (hVA0.valid.toSBD.torso t0).IsMultViolator 3 A := by
    intro A hA
    obtain ⟨B, hBsub, hBim⟩ := φ0.pull_subset hA.1
    subst hBim
    have hBm := (hIsoTriv.isMultViolator_iff hBsub).mpr ((φ0.isMultViolator_iff hBsub).mp hA)
    exact not_isMultViolator_of_multiplicity_le hOk.hmult3 hBm
  have hcardV0 : (hVA0.valid.toSBD.torso t0).verts.card = I.nV := by
    rw [φ0.card_verts_eq, ← hIsoTriv.card_verts_eq, hOk.hverts, Finset.card_range]
  rw [hz_eq]
  by_cases hVle : (hVA0.valid.toSBD.torso t0).verts.card ≤ 6 * chipH I.k
  · exact Or.inl hVle
  · right
    refine ⟨htubr0, fun D hD => ?_, hnoChipLt0, fun A hA => (hnoMult3_0 A hA).elim⟩
    rcases hcase with hk2 | hVle' | hd3
    · -- `k = 1`: `IsSmallChip` requires `∀ e ∈ D, lam {e} < 1 - 1 = 0`, impossible since `D` is nonempty!
      have hDne : D.Nonempty := by
        have hpos : 0 < ((hVA0.valid.toSBD.torso t0).edgeVerts D).card :=
          lt_of_lt_of_le (chipS_pos_and_two_le hOk.hk).1 hD.2.2.1
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        obtain ⟨e, heD, _⟩ := HGraph.mem_edgeVerts.mp hv
        exact ⟨e, heD⟩
      obtain ⟨e, heD⟩ := hDne
      have hlt0 := hD.2.2.2.2.2 e heD
      have hk1 : I.k = 1 := by have := hOk.hk; wr_omega
      rw [hk1] at hlt0
      exact Nat.not_lt_zero _ hlt0
    · exact hVle (by rw [hcardV0]; exact hVle')
    · -- `d < 3` and `6 * chipH k < |V(torso t0)|`: `chip_props` gives `|D| ≥ 2` and `|D̄| ≥ 2`, so `d ≥ 4`!
      have hprops := HGraph.chip_props hnorm0 hOk.hk htubr0 (by wr_omega) hnoChipLt0 (Or.inl hD)
      have hDsum : D.card + ((hVA0.valid.toSBD.torso t0).compl D).card =
          (hVA0.valid.toSBD.torso t0).edges.card :=
        (Nat.add_comm _ _).trans (Finset.card_sdiff_add_card_eq_card hD.1)
      have hedges_card : (hVA0.valid.toSBD.torso t0).edges.card = I.d := by
        have h1 : (hVA0.valid.toSBD.torso t0).edges.card = (I.St0.torsoHGraph 0).edges.card := by
          rw [φ0.edges_eq, Finset.card_image_of_injOn φ0.injE]
        have h2 : I.Gc.edges.card = (I.St0.torsoHGraph 0).edges.card := by
          rw [hIsoTriv.edges_eq, Finset.card_image_of_injOn hIsoTriv.injE]
        rw [h1, ← h2, ← hOk.hTriv.edgeIds_eq, List.toFinset_card_of_nodup hOk.hTriv.edgeIds_nodup, hOk.hlen_ei]
      have hD2 : 2 ≤ D.card := hprops.2.1
      have hDc2 : 2 ≤ ((hVA0.valid.toSBD.torso t0).compl D).card := hprops.2.2.1
      wr_omega

/-- Arithmetic cost domination for `tubrSmall`. -/
private lemma tubrSmall_cost_arith (d vCap k r M totInc work numParts : ℕ)
    (hM : M ≤ d * tubrEnumEdgeBound (chipH k) k)
    (hnp : numParts ≤ d) (hwork : work ≤ totInc + d + 1) :
    60 + (tubrEnumStepCost (chipH k) k r * d + 120) +
      tubrSmallPackCost M k vCap d r (tubrEnumT (chipH k) r) +
      (1700 * work + 4000 * numParts + 60) + 60 ≤
    tubrSmallCost d vCap k r totInc := by
  unfold tubrSmallCost
  wr_set eCost := tubrEnumStepCost (chipH k) k r * d
  wr_set pCostM := tubrSmallPackCost M k vCap d r (tubrEnumT (chipH k) r)
  wr_set pCostMax := tubrSmallPackCost (d * tubrEnumEdgeBound (chipH k) k) k vCap d r (tubrEnumT (chipH k) r)
  have hpack_mono : pCostM ≤ pCostMax := by
    dsimp only [pCostM, pCostMax, tubrSmallPackCost]
    have h1 : 150 * M ≤ 150 * (d * tubrEnumEdgeBound (chipH k) k) := Nat.mul_le_mul_left 150 hM
    have h2 : (150 * M + 90 * (vCap + 1) + 240) * (k + 1) ≤
        (150 * (d * tubrEnumEdgeBound (chipH k) k) + 90 * (vCap + 1) + 240) * (k + 1) :=
      Nat.mul_le_mul_right (k + 1) (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
    have h3 : (tubrPackRunStepCost r (tubrEnumT (chipH k) r) + 90 * k + 400) * M ≤
        (tubrPackRunStepCost r (tubrEnumT (chipH k) r) + 90 * k + 400) * (d * tubrEnumEdgeBound (chipH k) k) :=
      Nat.mul_le_mul_left _ hM
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h2 h3) _) _
  have hsf : 1700 * work + 4000 * numParts ≤ 1700 * totInc + 5700 * d + 1700 := by
    have h1 : 1700 * work ≤ 1700 * (totInc + d + 1) := Nat.mul_le_mul_left 1700 hwork
    have h2 : 4000 * numParts ≤ 4000 * d := Nat.mul_le_mul_left 4000 hnp
    wr_omega
  wr_omega

/-! ## Main theorem: `tubrSmall_meets` (Korhonen, Lemma 13.7) -/

set_option maxHeartbeats 1200000 in
/-- **Korhonen, Lemma 13.7 (`lem:tubrtoubrremovesmallchipsalg`)**: `tubrSmall` satisfies
`tubrSmallSpec` in deterministic time `tubrSmallCost d vCap k r totalInc = k^{O(k(k + r))} · (‖Gc‖ + 1)`. -/
theorem tubrSmall_meets {w : ℕ} {p : Program} {f smallEnumP smallPackP splitFamP : ℕ}
    (hp : p.procs[f]? = some (tubrSmall smallEnumP smallPackP splitFamP))
    (hEnum : Meets w p smallEnumP ((tubrSmallEnumSpec w).withCost fun I _ =>
      tubrEnumStepCost I.h I.k I.r * I.d + 120))
    (hPack : Meets w p smallPackP ((tubrSmallPackSpec w).withCost fun I _ =>
      tubrSmallPackCost I.M I.k I.nV I.d I.r I.T))
    (hSF : Meets w p splitFamP ((sbdSplitFamilySpec w).withCost fun I _ =>
      1700 * edgeSetWork I.S0.hg.toHGraph I.edges + 4000 * I.numParts + 60)) :
    Meets w p f ((tubrSmallSpec w).withCost fun I _ =>
      tubrSmallCost I.d I.St0.hg.capV I.k I.r I.St0.hg.totalInc) := by
  sep_enter I with hOk hiP hxP hvOutP hbdOutP hhdrP hcntLcP hqP houtP
    hkeysP hpvP hpoffP hpeP hmPosP hordP htmpP hcntP husedP hvlP haccP hoffP hedgesP hnpP
    hnoP hgbdP htcP hmoP hohP ho2P hom2P
  have h1W : 1 < 2 ^ w := by have := hOk.hw3; wr_omega
  have h2W : 2 < 2 ^ w := by have := hOk.hw3; wr_omega
  have h3W : 3 < 2 ^ w := hOk.hw3
  have h6W : 6 * chipH I.k < 2 ^ w := by have := hOk.hwh6; wr_omega
  have h6_lt_W : 6 < 2 ^ w := by
    obtain ⟨hs, hh⟩ := chipS_pos_and_two_le hOk.hk; have := hOk.hwh6; wr_omega
  sep_step -- if k < 2
  · -- Branch `k < 2`
    have hPost := tubrSmallPost_trivial hOk (Or.inl hcond)
    have hAd0 := hOk.hAd
    have hcost0 : 30 ≤ tubrSmallCost I.d I.St0.hg.capV I.k I.r I.St0.hg.totalInc := by
      unfold tubrSmallCost; wr_omega
    sep_run
  · sep_step -- h6 := 6 * h
    subst hh6
    sep_step -- if h6 < nV
    · sep_step -- if d < 3
      · -- Branch `d < 3`
        have hPost := tubrSmallPost_trivial hOk (Or.inr (Or.inr hcond_2))
        have hAd0 := hOk.hAd
        have hcost0 : 40 ≤ tubrSmallCost I.d I.St0.hg.capV I.k I.r I.St0.hg.totalInc := by
          unfold tubrSmallCost; wr_omega
        sep_run
      · -- Main branch: `2 ≤ k`, `6 * chipH k < nV`, `3 ≤ d`!
        have hk2 : 2 ≤ I.k := by wr_omega
        have hVbig_nV : 6 * chipH I.k < I.nV := hcond_1
        have hd3 : 3 ≤ I.d := by wr_omega
        obtain ⟨hs_pos, h2s_le⟩ := chipS_pos_and_two_le hOk.hk
        obtain ⟨hVA0, _, _, hIsoTriv⟩ := trivSBDInv_validAdh hOk.hTriv
        have hhgV := hOk.hTriv.structV.hg_valid
        have hhg_edges : I.St0.hg.toHGraph.edges = Finset.range I.d := by
          simpa [hOk.hlen_ei] using hOk.hTriv.hg_edges
        have htor0_edges : I.St0.torsoEdgeSet 0 = Finset.range I.d := by
          obtain ⟨rootSlots, hrootDLL, hrootPerm⟩ := hOk.hTriv.root_dll
          have hhe : I.St0.nodeHalfEdges 0 = rootSlots :=
            (slotWalk_eq_of_validSLL
              (hrootDLL.toValidSLL.mono_cap (Nat.mul_le_mul_left 2 hOk.hTriv.structV.teNext_le))
              (le_refl _)).symm
          ext e
          simp only [SBDState.torsoEdgeSet, hhe, List.mem_toFinset, List.mem_map, Finset.mem_range]
          constructor
          · rintro ⟨h, hh, rfl⟩
            rw [hrootPerm.mem_iff, List.mem_map] at hh
            obtain ⟨j, hj, rfl⟩ := hh
            rw [(hOk.hTriv.half_root j (List.mem_range.mp hj)).2.2.2]
            have := List.mem_range.mp hj; have := hOk.hlen_ei; wr_omega
          · intro he
            have he' : e < I.edgeIds.length := by rw [hOk.hlen_ei]; exact he
            exact ⟨2 * (e + 1), hrootPerm.mem_iff.mpr (List.mem_map.mpr ⟨e, List.mem_range.mpr he', rfl⟩),
              (hOk.hTriv.half_root e he').2.2.2⟩
        have htor0_inc : ∀ e < I.d, (I.St0.torsoHGraph 0).inc e = I.St0.hg.toHGraph.inc e := fun e he =>
          I.St0.torsoHGraph_inc_of_mem (by rw [htor0_edges, Finset.mem_range]; exact he)
        have hIso_hg_tor : HGraphIso I.St0.hg.toHGraph (I.St0.torsoHGraph 0) id id :=
          ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h,
           by rw [Finset.image_id, show (I.St0.torsoHGraph 0).edges = Finset.range I.d from htor0_edges, hhg_edges],
           fun e he => by simp only [id_eq, Finset.image_id]; exact htor0_inc e (Finset.mem_range.mp (hhg_edges ▸ he))⟩
        have htor0_norm : (I.St0.torsoHGraph 0).IsNormal :=
          (hIsoTriv.isNormal_iff).mp hOk.hTriv.G_normal
        have hhg_norm : I.St0.hg.toHGraph.IsNormal := (hIso_hg_tor.isNormal_iff).mp htor0_norm
        have hhg_rk : I.St0.hg.toHGraph.rank ≤ I.r := by
          rw [← hIso_hg_tor.rank_eq, ← hIsoTriv.rank_eq]; exact hOk.hrk
        have hhg_mult3 : I.St0.hg.toHGraph.multiplicity ≤ 3 := by
          rw [HGraph.multiplicity_le_iff_classCount]
          intro Y
          have hcc_eq : I.St0.hg.toHGraph.classCount Y = I.Gc.classCount Y := by
            unfold HGraph.classCount
            rw [hhg_edges, ← hOk.hTriv.edgeIds_eq]
            refine Finset.card_bij (fun e _ => I.edgeIds.getD e 0) ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at he ⊢
              refine ⟨by rw [List.getD_eq_getElem I.edgeIds 0 (by rw [hOk.hlen_ei]; exact he.1)]; exact List.getElem_mem _, ?_⟩
              rw [← hOk.hTriv.hg_inc e (by rw [hOk.hlen_ei]; exact he.1)]; exact he.2
            · intro e₁ he₁ e₂ he₂ heq
              simp only [Finset.mem_filter, Finset.mem_range] at he₁ he₂
              have h1 : I.edgeIds[e₁]'(by rw [hOk.hlen_ei]; exact he₁.1) =
                  I.edgeIds[e₂]'(by rw [hOk.hlen_ei]; exact he₂.1) := by
                rw [← List.getD_eq_getElem I.edgeIds 0 _, ← List.getD_eq_getElem I.edgeIds 0 _]; exact heq
              have hinj := List.nodup_iff_injective_getElem.mp hOk.hTriv.edgeIds_nodup
              exact congrArg Fin.val (@hinj ⟨e₁, by rw [hOk.hlen_ei]; exact he₁.1⟩ ⟨e₂, by rw [hOk.hlen_ei]; exact he₂.1⟩ h1)
            · intro e' he'
              simp only [Finset.mem_filter, List.mem_toFinset] at he'
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he'.1
              refine ⟨idx, ?_, List.getD_eq_getElem I.edgeIds 0 hidx⟩
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨by rw [← hOk.hlen_ei]; exact hidx,
                by rw [hOk.hTriv.hg_inc idx hidx, List.getD_eq_getElem I.edgeIds 0 hidx]; exact he'.2⟩
          rw [hcc_eq]
          exact (HGraph.multiplicity_le_iff_classCount I.Gc 3).mp hOk.hmult3 Y
        -- Read `hgDescP := mem[stDescP + 1]` with all scratch packed into 1 frame atom!
        have hscr_pack :
            Assn.list vOutP I.vOut * Assn.list bdOutP I.bdOut *
            Assn.list offP I.off * Assn.list edgesP I.edges *
            tubrSmallLcAssn iP xP hdrP cP cntLcP mP qP emP outP posP mPosP
              I.St0.hg.capE (chipH I.k) I.iBuf I.xBuf I.cb I.mb I.qb I.out a0 a1 z m0 m1 *
            tubrSmallTblAssn keysP pVertsP pOffP pEdgesP I.keys I.pVerts I.pOff I.pEdges *
            tubrSmallPackOnlyAssn ordP tmpP cntP usedP vListP accBufP npP
              I.d I.ord I.tmp I.cnt I.vList I.accBuf n0 n1 *
            tubrSmallSfOnlyAssn nodeOutP gBdOutP tcP moP ohP o2P om2P
              I.nodeOut I.gBdOut I.touched I.mapOut b0 b1 c0 c1 d0 d1 =
            smFrame (Assn.list vOutP I.vOut * Assn.list bdOutP I.bdOut *
              Assn.list offP I.off * Assn.list edgesP I.edges *
              tubrSmallLcAssn iP xP hdrP cP cntLcP mP qP emP outP posP mPosP
                I.St0.hg.capE (chipH I.k) I.iBuf I.xBuf I.cb I.mb I.qb I.out a0 a1 z m0 m1 *
              tubrSmallTblAssn keysP pVertsP pOffP pEdgesP I.keys I.pVerts I.pOff I.pEdges *
              tubrSmallPackOnlyAssn ordP tmpP cntP usedP vListP accBufP npP
                I.d I.ord I.tmp I.cnt I.vList I.accBuf n0 n1 *
              tubrSmallSfOnlyAssn nodeOutP gBdOutP tcP moP ohP o2P om2P
                I.nodeOut I.gBdOut I.touched I.mapOut b0 b1 c0 c1 d0 d1) := rfl
        sep_apply hscr_pack
        sep_apply (sm_sbd_split_desc I.stL I.St0)
        sep_apply (tubr_sbd_desc_eq I.stL)
        have hStD : I.stL.descP + 23 < 2 ^ w := hOk.hAd.descP
        sep_step; subst hhgDescP
        sep_apply (tubr_sbd_desc_eq I.stL).symm
        sep_apply (sm_sbd_split_desc I.stL I.St0).symm
        sep_apply hscr_pack.symm
        -- Call 1: `tubrSmallEnum`
        sep_apply (sm_sbd_split_hg I.stL I.St0)
        sep_apply (sm_lc_unfold iP xP hdrP cP cntLcP mP qP emP outP posP mPosP
          I.St0.hg.capE (chipH I.k) I.iBuf I.xBuf I.cb I.mb I.qb I.out a0 a1 z m0 m1)
        sep_apply (sm_tbl_unfold keysP pVertsP pOffP pEdgesP I.keys I.pVerts I.pOff I.pEdges)
        have hpack1 :
            Assn.list offP I.off * Assn.list edgesP I.edges *
            tubrSmallPackOnlyAssn ordP tmpP cntP usedP vListP accBufP npP
              I.d I.ord I.tmp I.cnt I.vList I.accBuf n0 n1 *
            tubrSmallSfOnlyAssn nodeOutP gBdOutP tcP moP ohP o2P om2P
              I.nodeOut I.gBdOut I.touched I.mapOut b0 b1 c0 c1 d0 d1 =
            smFrame (Assn.list offP I.off * Assn.list edgesP I.edges *
              tubrSmallPackOnlyAssn ordP tmpP cntP usedP vListP accBufP npP
                I.d I.ord I.tmp I.cnt I.vList I.accBuf n0 n1 *
              tubrSmallSfOnlyAssn nodeOutP gBdOutP tcP moP ohP o2P om2P
                I.nodeOut I.gBdOut I.touched I.mapOut b0 b1 c0 c1 d0 d1) := rfl
        sep_apply hpack1
        let enumIn : SmallEnumIn :=
          ⟨I.stL.hgL, I.St0.hg, I.d, I.St0.hg.capV, chipH I.k, I.k, I.r,
           I.iBuf, I.xBuf, I.vOut, I.bdOut, I.cb, I.mb, I.qb, I.out,
           I.keys, I.pVerts, I.pOff, I.pEdges⟩
        have hEnumOk : enumIn.Ok w :=
          ⟨hhgV, hhg_norm, hhg_mult3, hhg_edges, hk2, hhg_rk, le_refl _,
           ⟨hOk.hAd.hgDescP, hOk.hAd.hgVDegP, hOk.hAd.hgVIncHeadP, hOk.hAd.hgVMarkP,
            hOk.hAd.hgEIncHeadP, hOk.hAd.hgIncVP, hOk.hAd.hgIncEP, hOk.hAd.hgViNextP, hOk.hAd.hgEiNextP⟩,
           hOk.hAd.hgEMarkP, hOk.hAd.hgESizeP,
           hOk.hiBuf, hOk.hxBuf, hOk.hvO_lc, hOk.hbO_lc, hOk.hcb, hOk.hmb, hOk.hqb,
           hOk.hout, hOk.hkeys, hOk.hpv, hOk.hpoff, hOk.hpe,
           hOk.hwI, hOk.hwk, by dsimp only [enumIn]; have := hOk.hwh6; wr_omega,
           hOk.hwT, by dsimp only [enumIn]; have := hOk.hwrT; wr_omega,
           hOk.hwO, by dsimp only [enumIn]; have := hOk.hwvCap; wr_omega,
           by dsimp only [enumIn]; have := hOk.hwd; wr_omega, hOk.hwM, hOk.hwP, hOk.hw3⟩
        sep_step from enumIn
        have hEnumP : SmallEnumPost enumIn M pPos iBuf' xBuf' vOut' bdOut' cb' mb' qb' out'
            keys' pVerts' pOff' pEdges' := by assumption
        have hEnum_M_le : M ≤ I.d * tubrEnumEdgeBound (chipH I.k) I.k := hEnumP.M_le
        have hEnum_pPos_le : pPos ≤ I.d * tubrEnumEdgeBound (chipH I.k) I.k * tubrEnumT (chipH I.k) I.r := hEnumP.pPos_le
        have hEnum_lvO : vOut'.length = I.vOut.length := hEnumP.len_vOut
        have hEnum_lbdO : bdOut'.length = I.bdOut.length := hEnumP.len_bdOut
        sep_apply (sm_lc_unfold iP xP hdrP cP cntLcP mP qP emP outP posP mPosP
          I.St0.hg.capE (chipH I.k) iBuf' xBuf' cb' mb' qb' out' a0' a1' z' M pPos).symm
        sep_apply hpack1.symm
        -- Call 2: `tubrSmallPack`
        sep_apply (sm_packOnly_unfold ordP tmpP cntP usedP vListP accBufP npP
          I.d I.ord I.tmp I.cnt I.vList I.accBuf n0 n1)
        have hpack2 :
            Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
            tubrSmallLcAssn iP xP hdrP cP cntLcP mP qP emP outP posP mPosP
              I.St0.hg.capE (chipH I.k) iBuf' xBuf' cb' mb' qb' out' a0' a1' z' M pPos *
            tubrSmallSfOnlyAssn nodeOutP gBdOutP tcP moP ohP o2P om2P
              I.nodeOut I.gBdOut I.touched I.mapOut b0 b1 c0 c1 d0 d1 =
            smFrame (Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
              tubrSmallLcAssn iP xP hdrP cP cntLcP mP qP emP outP posP mPosP
                I.St0.hg.capE (chipH I.k) iBuf' xBuf' cb' mb' qb' out' a0' a1' z' M pPos *
              tubrSmallSfOnlyAssn nodeOutP gBdOutP tcP moP ohP o2P om2P
                I.nodeOut I.gBdOut I.touched I.mapOut b0 b1 c0 c1 d0 d1) := rfl
        sep_apply hpack2
        let packIn : SmallPackIn :=
          ⟨I.stL.hgL, I.St0.hg, I.d, chipS I.k, chipH I.k, I.k, I.r, tubrEnumT (chipH I.k) I.r,
           I.St0.hg.capV, M, pPos, keys', pVerts', pOff', pEdges',
           I.ord, I.tmp, I.cnt, List.replicate I.d 0, I.vList, I.accBuf, I.off, I.edges⟩
        have hSliceLeT : ∀ id < M, pOff'.getD (id + 1) 0 - pOff'.getD id 0 ≤ tubrEnumT (chipH I.k) I.r := by
          intro id hid
          obtain ⟨hnd_id, hpre_id, _, _⟩ := hEnumP.hTbl.hpre id hid
          have hcard_le := card_le_tubrEnumT hhg_mult3 hhg_rk hpre_id.1 hpre_id.2.1
          have hlen_sl : (prechipSlice pEdges' pOff' id).length = pOff'.getD (id + 1) 0 - pOff'.getD id 0 := by
            unfold prechipSlice
            have hle1 := hEnumP.hTbl.hpoff_mono id hid
            have hle2 := le_trans (hEnumP.hTbl.hpoff_le (id + 1) (by wr_omega)) hEnumP.hTbl.hpPos_le
            rw [List.length_take, List.length_drop]; wr_omega
          rw [← hlen_sl, ← List.toFinset_card_of_nodup hnd_id]
          exact hcard_le
        have hPackOk : packIn.Ok w :=
          ⟨hhgV, hhg_edges, hhg_rk, le_refl _, hs_pos, h2s_le, hEnumP.hTbl, hEnumP.complete, hSliceLeT,
           le_trans hEnum_M_le hOk.hord, le_trans hEnum_M_le hOk.htmp, hOk.hcnt, rfl,
           hOk.hvl, hOk.hacc, hOk.hoff, hOk.hedges,
           hOk.hAd.hgDescP, hOk.hAd.hgEIncHeadP, hOk.hAd.hgIncVP, hOk.hAd.hgEiNextP, hOk.hAd.hgVMarkP,
           by dsimp only [packIn]; have := hOk.hwM; wr_omega,
           by dsimp only [packIn]; have := hOk.hwk; wr_omega,
           by dsimp only [packIn]; have := Nat.mul_le_mul_right I.k hEnum_M_le; have := hOk.hwMk; wr_omega,
           by dsimp only [packIn]; have := hOk.hwvCap; wr_omega,
           by dsimp only [packIn]; have := hOk.hwP; wr_omega,
           by dsimp only [packIn]; have := hOk.hwd; wr_omega,
           by dsimp only [packIn]; have := hOk.hwrT; wr_omega, h2W⟩
        have hkeysP' : keysP + keys'.length < 2 ^ w := by rw [hEnumP.len_keys]; exact hkeysP
        have hpvP' : pVertsP + pVerts'.length < 2 ^ w := by rw [hEnumP.len_pv]; exact hpvP
        have hpoffP' : pOffP + pOff'.length < 2 ^ w := by rw [hEnumP.len_poff]; exact hpoffP
        have hpeP' : pEdgesP + pEdges'.length < 2 ^ w := by rw [hEnumP.len_pe]; exact hpeP
        sep_step from packIn
        have hPackP : SmallPackPost packIn numParts pos ord' tmp' cnt' vList' accBuf' off' edges' := by
          assumption
        sep_apply hpack2.symm
        sep_apply (sm_packOnly_unfold ordP tmpP cntP usedP vListP accBufP npP
          I.d ord' tmp' cnt' vList' accBuf' numParts pos).symm
        sep_apply (sm_tbl_unfold keysP pVertsP pOffP pEdgesP keys' pVerts' pOff' pEdges').symm
        sep_apply (sm_sbd_split_hg I.stL I.St0).symm
        -- Call 3: `sbdSplitFamily` on `off'.take (numParts + 1)` and `edges'.take pos`!
        have hPack := hPackP.hPack
        have hpos_le_d : pos ≤ I.d := hPack.pos_le
        have hnp_le_d : numParts ≤ I.d := le_trans hPack.num_le hPack.pos_le
        have hnp1_le_off' : numParts + 1 ≤ off'.length := hPack.len_off
        have hpos_le_edges' : pos ≤ edges'.length := le_trans hPack.pos_le hPack.len_edges
        have hoff'_sp : Assn.list offP off' =
            Assn.list offP (off'.take (numParts + 1)) * Assn.list (offP + (numParts + 1)) (off'.drop (numParts + 1)) := by
          conv_lhs => rw [← List.take_append_drop (numParts + 1) off']
          rw [Assn.list_append, List.length_take, Nat.min_eq_left hnp1_le_off']
        have hedges'_sp : Assn.list edgesP edges' =
            Assn.list edgesP (edges'.take pos) * Assn.list (edgesP + pos) (edges'.drop pos) := by
          conv_lhs => rw [← List.take_append_drop pos edges']
          rw [Assn.list_append, List.length_take, Nat.min_eq_left hpos_le_edges']
        sep_apply hoff'_sp; sep_apply hedges'_sp
        let sfIn : SplitFamilyIn :=
          ⟨I.Gc, I.stL, I.St0, 0, off'.take (numParts + 1), edges'.take pos, numParts,
           I.nodeOut, vOut', bdOut', I.gBdOut, I.touched, I.mapOut⟩
        sep_apply (sm_sfBuf_pack sfIn offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
          I.nodeOut vOut' bdOut' I.gBdOut I.touched I.mapOut b0 b1 c0 c1 d0 d1)
        have hpack3 :
            Assn.list (offP + (numParts + 1)) (off'.drop (numParts + 1)) *
            Assn.list (edgesP + pos) (edges'.drop pos) *
            tubrSmallLcAssn iP xP hdrP cP cntLcP mP qP emP outP posP mPosP
              I.St0.hg.capE (chipH I.k) iBuf' xBuf' cb' mb' qb' out' a0' a1' z' M pPos *
            tubrSmallTblAssn keysP pVertsP pOffP pEdgesP keys' pVerts' pOff' pEdges' *
            tubrSmallPackOnlyAssn ordP tmpP cntP usedP vListP accBufP npP
              I.d ord' tmp' cnt' vList' accBuf' numParts pos =
            smFrame (Assn.list (offP + (numParts + 1)) (off'.drop (numParts + 1)) *
              Assn.list (edgesP + pos) (edges'.drop pos) *
              tubrSmallLcAssn iP xP hdrP cP cntLcP mP qP emP outP posP mPosP
                I.St0.hg.capE (chipH I.k) iBuf' xBuf' cb' mb' qb' out' a0' a1' z' M pPos *
              tubrSmallTblAssn keysP pVertsP pOffP pEdgesP keys' pVerts' pOff' pEdges' *
              tubrSmallPackOnlyAssn ordP tmpP cntP usedP vListP accBufP npP
                I.d ord' tmp' cnt' vList' accBuf' numParts pos) := rfl
        sep_apply hpack3
        -- Verify all preconditions of `sbdSplitFamilySpec`!
        have hCSR : ValidCSROff (off'.take (numParts + 1)) (edges'.take pos) numParts :=
          packCsrInv_to_validCSROff hPack
        have hsmall_tor : ∀ i < numParts,
            (I.St0.torsoHGraph 0).IsSmallChip (chipS I.k) (chipH I.k) I.k
              (csrSlice (off'.take (numParts + 1)) (edges'.take pos) i).toFinset := fun i hi => by
          rw [csrSlice_take_eq_prechipSlice hPack hi]
          have hsc : I.St0.hg.toHGraph.IsSmallChip (chipS I.k) (chipH I.k) I.k
              (prechipSlice edges' off' i).toFinset := (hPack.parts_ok i hi).2
          have hsub := hsc.1
          simpa using (hIso_hg_tor.isSmallChip_iff hsub).mpr hsc
        have htor0_tubr : (I.St0.torsoHGraph 0).IsTangleUnbreakable I.k :=
          (hIsoTriv.isTangleUnbreakable_iff).mp hOk.htunb
        have htor0_Vbig : 6 * chipH I.k < (I.St0.torsoHGraph 0).verts.card := by
          rw [← hIsoTriv.card_verts_eq, hOk.hverts, Finset.card_range]; exact hVbig_nV
        have htor0_noLt : ∀ p : ℕ, 1 ≤ p → p < I.k → ∀ D : Finset ℕ,
            ¬ (I.St0.torsoHGraph 0).IsChip (chipS p) (chipH p) p D := fun p hp1 hpk =>
          (hIsoTriv.no_chip_iff).mp (hOk.hnoChipLt p hp1 hpk)
        have hdeg3 : 3 + (csrSumLenGe2 (off'.take (numParts + 1)) (edges'.take pos) numParts -
            csrCntGe2 (off'.take (numParts + 1)) (edges'.take pos) numParts) ≤ I.St0.nDeg.getD 0 0 := by
          rw [hOk.hTriv.nDeg_root, hOk.hlen_ei]
          exact small_deg_ge_three hOk.hk htor0_norm htor0_tubr htor0_Vbig htor0_noLt
            htor0_edges hd3 hCSR hPack.edges_nd hPack.edges_lt hsmall_tor
        have ht0_lt : 0 < I.St0.capN := by
          have := hOk.hTriv.nodeNext_eq; have := hOk.hTriv.structV.nodeNext_le; wr_omega
        have ht0_act : I.St0.nActive.getD 0 0 = 1 := by rw [hOk.hTriv.nActive_eq 0 ht0_lt]; simp
        have ht0_int : I.St0.nIsLeaf.getD 0 0 = 0 := by rw [hOk.hTriv.nIsLeaf_eq 0 (Nat.zero_le _)]; simp
        have hsub_tor0 : ∀ e ∈ edges'.take pos, e ∈ I.St0.torsoEdgeSet 0 := fun e he => by
          rw [htor0_edges, Finset.mem_range]; exact hPack.edges_lt e he
        have hsumE_le : ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.St0.hg.totalInc :=
          sum_inc_nodup_le_totalInc_sm hhgV hhg_edges hPack.edges_nd hPack.edges_lt
        have hlen_ep : (edges'.take pos).length = pos := by
          rw [List.length_take, Nat.min_eq_left hpos_le_edges']
        have hlen_op : (off'.take (numParts + 1)).length = numParts + 1 := by
          rw [List.length_take, Nat.min_eq_left hnp1_le_off']
        have hoffP' : offP + (off'.take (numParts + 1)).length < 2 ^ w := by
          rw [hlen_op]; have : off'.length = I.off.length := hPackP.len_off; wr_omega
        have hedgesP' : edgesP + (edges'.take pos).length < 2 ^ w := by
          rw [hlen_ep]; have : edges'.length = I.edges.length := hPackP.len_edges; wr_omega
        have hvOutP' : vOutP + vOut'.length < 2 ^ w := by rw [hEnum_lvO]; exact hvOutP
        have hbdOutP' : bdOutP + bdOut'.length < 2 ^ w := by rw [hEnum_lbdO]; exact hbdOutP
        have hdegW' : ∀ lv < I.St0.hg.capV,
            I.St0.hg.vDeg.getD lv 0 + (edges'.take pos).length + 2 * numParts + 3 < 2 ^ w := fun lv hlv => by
          have := hOk.hdegW lv hlv; rw [hlen_ep]; wr_omega
        have hwork_le : edgeSetWork I.St0.hg.toHGraph (edges'.take pos) ≤ I.St0.hg.totalInc + I.d + 1 := by
          unfold edgeSetWork
          have hsp : ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card + 1).sum =
              ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum + (edges'.take pos).length := by
            induction (edges'.take pos) with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
          rw [hsp, hlen_ep]; wr_omega
        have hSF_csr : ValidCSROff sfIn.off sfIn.edges sfIn.numParts := hCSR
        have hSF_nd : sfIn.edges.Nodup := hPack.edges_nd
        have hSF_capN : I.St0.nodeNext + numParts ≤ I.St0.capN := by have := hOk.hcapN; wr_omega
        have hSF_capTE : I.St0.teNext + numParts ≤ I.St0.capTE := by have := hOk.hcapTE; wr_omega
        have hSF_capA : I.St0.adhNext + ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.St0.capA := by
          have := hOk.hcapA; wr_omega
        have hSF_capV : I.St0.vNext + 2 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.St0.hg.capV := by
          have := hOk.hcapV; wr_omega
        have hSF_capE : I.St0.hg.edgeNext + (edges'.take pos).length + 2 * numParts ≤ I.St0.hg.capE := by
          rw [hlen_ep]; have := hOk.hcapE; wr_omega
        have hSF_capI : I.St0.hg.incNext + 3 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.St0.hg.capI := by
          have := hOk.hcapI; wr_omega
        have hSF_noL : numParts ≤ I.nodeOut.length := by have := hOk.hno; wr_omega
        have hSF_vOL : ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ vOut'.length := by
          rw [hEnum_lvO]; have := hOk.hvO_sf; wr_omega
        have hSF_bdOL : ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ bdOut'.length := by
          rw [hEnum_lbdO]; have := hOk.hbO_sf; wr_omega
        have hSF_gbdOL : ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.gBdOut.length := by
          have := hOk.hgbd; wr_omega
        have hSF_tcL : 2 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum ≤ I.touched.length := by
          have := hOk.htc; wr_omega
        have hSF_moL : (edges'.take pos).length ≤ I.mapOut.length := by rw [hlen_ep]; have := hOk.hmo; wr_omega
        have hSF_npW : numParts + 1 < 2 ^ w := by have := hOk.hwd; wr_omega
        have hSF_nW : I.St0.nodeNext + numParts < 2 ^ w := by have := hOk.hnW; wr_omega
        have hSF_teW : 2 * (I.St0.teNext + numParts) < 2 ^ w := by have := hOk.h2teW; wr_omega
        have hSF_aW : I.St0.adhNext + ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum < 2 ^ w := by
          have := hOk.haW; wr_omega
        have hSF_vW : I.St0.vNext + 2 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w := by
          have := hOk.hvW; wr_omega
        have hSF_2sW : 2 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum + 1 < 2 ^ w := by
          have := hOk.h2sW; wr_omega
        have hSF_numW : I.St0.hg.numEdges + 2 * numParts + 4 < 2 ^ w := by have := hOk.hnumW; wr_omega
        have hSF_totW : I.St0.hg.totalInc + 3 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum < 2 ^ w := by
          have := hOk.htotW; wr_omega
        have hSF_szW : I.St0.nSize.getD 0 0 + ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w := by
          have := hOk.hszW; wr_omega
        have hSF_dsW : (edges'.take pos).length + 2 * ((edges'.take pos).map fun e => (I.St0.hg.toHGraph.inc e).card).sum + 2 < 2 ^ w := by
          rw [hlen_ep]; have := hOk.hdsW; wr_omega
        have hAd0 := hOk.hAd
        sep_step from sfIn
        have hSF_post : SplitFamilyPost sfIn S' nodeOut' := by assumption
        have hvO'_len : vOut'_1.length = vOut'.length := by assumption
        have hbdO'_len : bdOut'_1.length = bdOut'.length := by assumption
        have hgbdO'_len : gBdOut'.length = I.gBdOut.length := by assumption
        have htc'_len : touched'.length = I.touched.length := by assumption
        have hmo'_len : mapOut'.length = I.mapOut.length := by assumption
        have hAd' : I.stL.AddrsOk S' w := by assumption
        -- Unpack frames and build `TubrSmallPost` via `smallSplitChain_correct`!
        sep_apply hpack3.symm
        sep_apply (sm_sfBuf_pack sfIn offP edgesP nodeOutP vOutP bdOutP gBdOutP tcP moP ohP o2P om2P
          nodeOut' vOut'_1 bdOut'_1 gBdOut' touched' mapOut' a0'_1 a1'_1 b0' b1' c0' c1').symm
        sep_apply hedges'_sp.symm; sep_apply hoff'_sp.symm
        -- Maximality on `I.St0.torsoHGraph 0`!
        have hmax_tor : ∀ D : Finset ℕ,
            (I.St0.torsoHGraph 0).IsSmallChip (chipS I.k) (chipH I.k) I.k D →
            ∃ i < numParts, ¬ Disjoint D (csrSlice (off'.take (numParts + 1)) (edges'.take pos) i).toFinset := by
          intro D hD
          have hD_hg : I.St0.hg.toHGraph.IsSmallChip (chipS I.k) (chipH I.k) I.k D := by
            have hsub : D ⊆ I.St0.hg.toHGraph.edges := by
              rw [hhg_edges, ← htor0_edges]; exact hD.1
            exact (hIso_hg_tor.isSmallChip_iff hsub).mp (by simpa using hD)
          obtain ⟨e, he⟩ := hPackP.maximal D hD_hg
          obtain ⟨heD, heTk⟩ := Finset.mem_inter.mp he
          obtain ⟨i, hi, hePart⟩ := hPack.exists_part_of_mem_take (List.mem_toFinset.mp heTk)
          refine ⟨i, hi, Finset.not_disjoint_iff.mpr ⟨e, heD, List.mem_toFinset.mpr ?_⟩⟩
          rw [csrSlice_take_eq_prechipSlice hPack hi]; exact hePart
        have hMath := smallSplitChain_correct hOk.hk hOk.hTriv hOk.htunb hOk.hmult3 hOk.hnoChipLt
          (by rw [hOk.hverts, Finset.card_range]; exact hVbig_nV)
          hCSR hPack.edges_nd (fun e he => by rw [hOk.hlen_ei]; exact hPack.edges_lt e he)
          hsmall_tor hmax_tor hSF_post.chain
        obtain ⟨hVA', hseps, htorsos⟩ := hMath
        have hcnt_le : csrCntGe2 (off'.take (numParts + 1)) (edges'.take pos) numParts ≤ I.d :=
          le_trans (csrCntGe2_le_i _ _ _) hnp_le_d
        have hslen_le : csrSumLenGe2 (off'.take (numParts + 1)) (edges'.take pos) numParts ≤ I.d := by
          have h1 := csrSumLenGe2_le_off hCSR numParts (le_refl _)
          rw [hCSR.2.2.1, hlen_ep] at h1; exact le_trans h1 hpos_le_d
        have hsinc_le : csrSumIncGe2 I.St0.hg.toHGraph (off'.take (numParts + 1)) (edges'.take pos) numParts ≤
            I.St0.hg.totalInc := by
          have h1 := csrSumIncGe2_le_take I.St0.hg.toHGraph hCSR numParts (le_refl _)
          rw [hCSR.2.2.1, List.take_length] at h1; exact le_trans h1 hsumE_le
        have hPost : TubrSmallPost I S' :=
          ⟨hVA', hseps, htorsos, hSF_post.caps_eq,
           by have h := hSF_post.nodeNext_eq; dsimp only [sfIn] at h; wr_omega,
           by have h := hSF_post.teNext_eq; dsimp only [sfIn] at h; wr_omega,
           by have h := hSF_post.adhNext_le; dsimp only [sfIn] at h; wr_omega,
           by have h := hSF_post.vNext_le; dsimp only [sfIn] at h; wr_omega,
           by have h := hSF_post.eNext_eq; dsimp only [sfIn] at h; wr_omega,
           by have h := hSF_post.iNext_le; dsimp only [sfIn] at h; wr_omega,
           by have h := hSF_post.totInc_le; dsimp only [sfIn] at h; wr_omega⟩
        have hcost_total := tubrSmall_cost_arith I.d I.St0.hg.capV I.k I.r M I.St0.hg.totalInc
          (edgeSetWork I.St0.hg.toHGraph (edges'.take pos)) numParts hEnum_M_le hnp_le_d hwork_le
        have hlen_iB := hEnumP.len_iBuf; have hlen_xB := hEnumP.len_xBuf
        have hlen_vO := hvO'_len.trans hEnum_lvO; have hlen_bdO := hbdO'_len.trans hEnum_lbdO
        have hlen_cb := hEnumP.len_cb; have hlen_mb := hEnumP.len_mb
        have hlen_qb := hEnumP.len_qb; have hlen_out := hEnumP.len_out
        have hlen_k := hEnumP.len_keys; have hlen_pv := hEnumP.len_pv
        have hlen_po := hEnumP.len_poff; have hlen_pe := hEnumP.len_pe
        have hlen_ord := hPackP.len_ord; have hlen_tmp := hPackP.len_tmp
        have hlen_cnt := hPackP.len_cnt; have hlen_vl := hPackP.len_vl
        have hlen_acc := hPackP.len_acc; have hlen_off := hPackP.len_off
        have hlen_edg := hPackP.len_edges; have hlen_no := hSF_post.nodeOut_len
        dsimp only [enumIn, packIn, sfIn] at *
        sep_run
    · -- Branch `nV ≤ 6 * h`
      have hPost := tubrSmallPost_trivial hOk (Or.inr (Or.inl hcond_1))
      have hAd0 := hOk.hAd
      have hcost0 : 35 ≤ tubrSmallCost I.d I.St0.hg.capV I.k I.r I.St0.hg.totalInc := by
        unfold tubrSmallCost; wr_omega
      sep_run

end MinorDecomp

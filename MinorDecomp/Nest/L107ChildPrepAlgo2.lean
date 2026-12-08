module

public import MinorDecomp.Nest.L107ChildPrepInner2
public import MinorDecomp.Nest.L107ChildPrepSpecs
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The Radial path path-End & Inner-Mask Driver (`L107ChildPrepAlgo2`)

Verified deterministic Word-RAM procedure `l107ChildRayEndsAndInner` implementing the kind-generic
contract `l107ChildRayEndsAndInnerSpec w` (`MinorDecomp/Nest/L107ChildPrepSpecs.lean`) for
every `κ : BandKind` and every level `m` with `m + q = 3 * n`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep
open scoped Classical

/-! ## 0. Flattened-row, mask, and scratch helpers -/

private lemma l107p_setMask_valid' (N : ℕ) (A : Set ℕ) : L107RimMaskValid N A (setMask N A) := by
  refine ⟨by simp [setMask], ?_, ?_⟩
  · intro i hi
    rw [setMask, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
    split_ifs <;> simp
  · intro i hi
    rw [setMask, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
    by_cases hA : i ∈ A <;> simp [hA]

private lemma l107p_rows_take_len {q L : ℕ} (f : Fin q → List ℕ) (hlen : ∀ i, (f i).length = L)
    {t : ℕ} (ht : t ≤ q) :
    ((List.ofFn f).take t).flatten.length = t * L := by
  have haux : ∀ (xs : List (List ℕ)), (∀ r ∈ xs, r.length = L) → xs.flatten.length = xs.length * L := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons r tl ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons,
        hxs r (by simp), ih (fun x hx => hxs x (by simp [hx]))]
      rw [Nat.add_mul, Nat.one_mul]; wr_omega
  rw [haux ((List.ofFn f).take t) (fun r hr => by
    have hmem : r ∈ List.ofFn f := List.mem_of_mem_take hr
    rcases List.mem_ofFn.mp hmem with ⟨i, rfl⟩; exact hlen i)]
  simp [Nat.min_eq_left ht]

private lemma l107p_rows_take_succ {q : ℕ} (f : Fin q → List ℕ) {i : ℕ} (hi : i < q) :
    ((List.ofFn f).take (i + 1)).flatten = ((List.ofFn f).take i).flatten ++ f ⟨i, hi⟩ := by
  rw [List.take_succ_eq_append_getElem (by simp [hi]), List.flatten_append, List.flatten_singleton,
    List.getElem_ofFn]

private lemma l107p_rayScr_split (scrP F scrLen : ℕ) (hle : 7 * F ≤ scrLen) :
    Assn.free scrP scrLen =
      Assn.free scrP F * Assn.free (scrP + F) F * Assn.free (scrP + F + F) F *
      Assn.free (scrP + F + F + F) (4 * F) *
      Assn.free (scrP + 7 * F) (scrLen - 7 * F) := by
  have hlen : scrLen = F + F + F + 4 * F + (scrLen - 7 * F) := by wr_omega
  conv_lhs => rw [hlen, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) rfl rfl) (congrArg (Assn.free · _) (by wr_omega)))
    (congrArg (Assn.free · _) (by wr_omega))) (congrArg (Assn.free · _) (by wr_omega))

private lemma l107p_rayScr_merge (scrP F scrLen : ℕ) (hle : 7 * F ≤ scrLen)
    (t0 t1 t2 : List ℕ) (h0 : t0.length = F) (h1 : t1.length = F) (h2 : t2.length = F) :
    Assn.list scrP t0 * Assn.list (scrP + F) t1 * Assn.list (scrP + F + F) t2 *
      Assn.free (scrP + F + F + F) (4 * F) *
      Assn.free (scrP + 7 * F) (scrLen - 7 * F) ≤
      Assn.block scrP scrLen := by
  calc Assn.list scrP t0 * Assn.list (scrP + F) t1 * Assn.list (scrP + F + F) t2 *
        Assn.free (scrP + F + F + F) (4 * F) *
        Assn.free (scrP + 7 * F) (scrLen - 7 * F)
      ≤ Assn.block scrP F * Assn.block (scrP + F) F * Assn.block (scrP + F + F) F *
        Assn.block (scrP + F + F + F) (4 * F) *
        Assn.block (scrP + 7 * F) (scrLen - 7 * F) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.list_le_block h0) (Assn.list_le_block h1))
          (Assn.list_le_block h2)) (Assn.free_le_block _ _)) (Assn.free_le_block _ _)
    _ = Assn.block scrP scrLen := by
        have hlen : scrLen = F + F + F + 4 * F + (scrLen - 7 * F) := by wr_omega
        conv_rhs => rw [hlen, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
          (congrArg₂ (· * ·) rfl rfl) (congrArg (Assn.block · _) (by wr_omega)))
          (congrArg (Assn.block · _) (by wr_omega))) (congrArg (Assn.block · _) (by wr_omega))

private lemma l107p_rayInner_budget (n q sumCuts F encLen eListLen cylLen sphLen : ℕ)
    (hq : q ≤ 3 * n) (hsum : sumCuts ≤ cylLen) (hF : 4 * F + 1 ≤ sphLen)
    (henc : encLen ≤ sphLen) (heL : eListLen ≤ cylLen) (hsph : 11 ≤ sphLen) :
    (130 * sumCuts + 60) + 3 * (30 * F + 15) + 10 * q +
      q * (492 * F + 100 * encLen + 45 * eListLen + 510) + 200 ≤
      2000 * (n + 1) * (cylLen + sphLen + 1) := by
  have h1 : 492 * F + 100 * encLen + 45 * eListLen + 510 ≤ 268 * (cylLen + sphLen) + 510 := by wr_omega
  have h2 : q * (492 * F + 100 * encLen + 45 * eListLen + 510) ≤
      (3 * n) * (268 * (cylLen + sphLen) + 510) := Nat.mul_le_mul hq h1
  have h3 : 196 * n * 11 ≤ 196 * n * (cylLen + sphLen) :=
    Nat.mul_le_mul_left (196 * n) (by wr_omega)
  have h4 : (3 * n) * (268 * (cylLen + sphLen) + 510) =
      804 * (n * cylLen) + 804 * (n * sphLen) + 1530 * n := by ring
  have h5 : 2000 * (n + 1) * (cylLen + sphLen + 1) =
      2000 * (n * cylLen) + 2000 * cylLen + 2000 * (n * sphLen) +
        2000 * sphLen + 2000 * n + 2000 := by ring
  have h6 : 196 * n * (cylLen + sphLen) = 196 * (n * cylLen) + 196 * (n * sphLen) := by ring
  wr_omega

/-! ## 1. `l107ChildRayEndsAndInner` -/

@[expose] public section

/-- Compute `rayEnds` at `rayEndsP` and all `q` flattened inner-mask rows at `masksP` using
`scrP` as scratch, implementing `l107ChildRayEndsAndInnerSpec w`. -/
wram_def l107ChildRayEndsAndInner (findRaysP copySliceP oneInnerP : ℕ)
    (q, m, n, nG, cylP, gapP, cutP, rimSP, sphP, survKsP, nSurv,
      eCtrMaskP, eListP, eListLen, eInvP, rayEndsP, masksP, scrP) {
  t0 := findRaysP(nG, cylP, gapP, cutP, rimSP, rayEndsP)
  p0 := mem[sphP + 1]
  F := mem[sphP + p0]
  pT0 := scrP
  pT1 := pT0 + F
  pT2 := pT1 + F
  pWork := pT2 + F
  t1 := copySliceP(sphP, p0 + 1, pT0, F)
  t2 := copySliceP(sphP, p0 + 1 + F, pT1, F)
  t3 := copySliceP(sphP, p0 + 1 + 2 * F, pT2, F)
  for i in 0 .. q {
    rowP := masksP + i * eListLen
    ti := oneInnerP(m, i, sphP, pT0, pT1, pT2, pWork, survKsP, nSurv,
      eCtrMaskP, eListP, eListLen, eInvP, rowP)
    live := 0
  }
  return 0
}

end

set_option maxHeartbeats 1600000 in
/-- `l107ChildRayEndsAndInner` meets the kind-generic contract
`l107ChildRayEndsAndInnerSpec w`. -/
public theorem l107ChildRayEndsAndInner_meets {w : ℕ} {p : Program}
    {f findRaysP copySliceP oneInnerP : ℕ}
    (hp : p.procs[f]? = some (l107ChildRayEndsAndInner findRaysP copySliceP oneInnerP))
    (hRays : Meets w p findRaysP ((l107FindRayEndsSpec w).withCost fun x _ =>
      l107FindRayEndsCost (∑ k : Fin (x.nG x.o), (x.d.cut x.o k + 1))))
    (hCopy : Meets w p copySliceP ((l107CopySliceSpec w).withCost fun s _ => l107CopySliceCost s.len))
    (hOne : Meets w p oneInnerP ((l107BuildOneInnerMaskSpec w).withCost fun x _ =>
      l107BuildOneInnerMaskCost x.B.M.F (x.B.cells.flatMap Cell.encode).length x.eList.length)) :
    Meets w p f (l107ChildRayEndsAndInnerSpec w) := by
  sep_enter s with hw2 hpCyl hpGap hpCut hpRim hpSph hpSurv hpECtrM hpEList hpEInv
    hpRayEnds hpMasks hpScr
  rcases s with ⟨D, p_, n, S, R, T, hR, arcChoice, s_, C, hN, K, P, c, κ, r, blk, L, Gd,
    gpairs, nG, gap, d, hs, hP, hgap, m, q, hmq, Z₂, side, hA, o⟩
  dsimp only [l107ChildRayInnerCost, l107ChildRayInnerScratch] at *
  let B := d.sph o
  let nV := S.graph.n
  let nE := S.graph.m
  let F := B.M.F
  let encLen := (B.cells.flatMap Cell.encode).length
  let cyl := encodeCylinder T hR arcChoice hN P
  let eList := l107ChildSetList nE (d.holeE m Z₂ side o)
  let E_ctr := setList nE (d.ctrE m Z₂ side o)
  let eCtrMask := setMask nE (d.ctrE m Z₂ side o)
  let rimS := setMask nV (d.rimS m o)
  let scrLen := 32 * (B.words.length + nE + 1)
  have hmq_le : m + q ≤ 3 * n := by wr_omega
  have hm : m ≤ 3 * n := by wr_omega
  have hplen := B.l107p_parts_length
  have hwlen_ge := l107p_words_len_ge B
  have hw4 : 4 < 2 ^ w := by wr_omega
  have hF_le_B : 4 * F + 1 ≤ B.words.length := B.sph_F_le_words
  have hwords_eq : B.words.length = (d.sph o).words.length := rfl
  have hsph_le_dr : B.words.length ≤ d.words.length := d.sph_words_le_drWords o
  have henc_le_B : encLen ≤ B.words.length := by
    have h := B.sph_cells_sum_encode_le_words
    dsimp only [encLen]
    rw [List.length_flatMap]
    have hmap : (List.ofFn fun k : Fin B.cells.length => B.cells[k].encode).map List.length =
        B.cells.map (fun c => c.encode.length) := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    rwa [hmap] at h
  have heList_le_nE : eList.length ≤ nE := l107ChildSetList_length_le _ _
  have hnE_le_cyl : nE ≤ cyl.length := by
    have h := BandSphereData.cylEnc_graph_m_le (T := T) (hR := hR) (arcChoice := arcChoice)
      (hN := hN) (P := P)
    change 2 + 2 * nE ≤ cyl.length at h; wr_omega
  have hsumCuts_le : (∑ k : Fin (nG o), (d.cut o k + 1)) ≤ cyl.length := by
    have h1 : (∑ k : Fin (nG o), (d.cut o k + 1)) ≤
        ∑ k : Fin (nG o), (P (gap o k)).verts.length :=
      Finset.sum_le_sum fun k _ => (d.join_lt_cut o k).2
    have h2 : (∑ k : Fin (nG o), (P (gap o k)).verts.length) =
        (List.ofFn fun k : Fin (nG o) => (P (gap o k)).verts.length).sum := List.sum_ofFn.symm
    exact h1.trans (h2 ▸ BandSphereData.cylEnc_sum_rayVerts_le
      (T := T) (hR := hR) (arcChoice := arcChoice) (hN := hN) (P := P) (gap := gap) o (hgap o))
  have hscr_ge : 7 * F ≤ scrLen := by dsimp only [scrLen]; wr_omega
  have hpScr' : scrP + scrLen < 2 ^ w := hpScr
  have hrim : L107RimMaskValid nV (d.rimS m o) rimS := l107p_setMask_valid' nV (d.rimS m o)
  have hnd : eList.Nodup := l107ChildSetList_nodup _ _
  have hsub : ∀ k ∈ B.l107PeelSurvKs m, ∀ e ∈ B.cells[k].edges, e ∈ eList := fun k hk e he =>
    l107p_survCell_edge_mem_holeE d hm hA o hk he
  have hmask : ∀ idx < eList.length, eList.getD idx 0 < eCtrMask.length ∧
      eCtrMask.getD (eList.getD idx 0) 0 = if eList.getD idx 0 ∈ E_ctr then 1 else 0 := by
    intro idx hidx
    rw [List.getD_eq_getElem _ _ hidx]
    have hmem : eList[idx]'hidx ∈ eList := List.getElem_mem hidx
    have hlt : eList[idx]'hidx < nE := by
      simp only [eList, l107ChildSetList, List.mem_filter, List.mem_range] at hmem; exact hmem.1
    refine ⟨by simp [eCtrMask, setMask, hlt], ?_⟩
    rw [show eCtrMask = setMask nE (d.ctrE m Z₂ side o) from rfl, setMask,
      List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
    have hiff : eList[idx]'hidx ∈ E_ctr ↔ eList[idx]'hidx ∈ d.ctrE m Z₂ side o :=
      mem_setList d.ctrE_lt
    by_cases hC : eList[idx]'hidx ∈ d.ctrE m Z₂ side o
    · rw [ite_eq_left hC, ite_eq_left (hiff.mpr hC)]
    · rw [ite_eq_right hC, ite_eq_right (fun h => hC (hiff.mp h))]
  let rowFn : Fin q → List ℕ := fun i => l107ChildInnerMask B m q hmq_le E_ctr eList i
  have hrowLen : ∀ i : Fin q, (rowFn i).length = eList.length := fun i => by
    dsimp only [rowFn]; rw [← l107InnerMaskPref_full]; exact l107InnerMaskPref_length _ _ _ _ _ _ _ _
  have hmeta := l107p_words_meta_bounds B
  have h0_lt : partStart B.parts 0 < (d.sph o).words.length := by have := hmeta.1; wr_omega
  have hp0_g := l107p_words_get_start B (i := 0) (by wr_omega)
  have hF_g := l107p_words_get_F B
  have hF_eq : B.M.F = F := rfl
  sep_apply (l107p_rayScr_split scrP F scrLen hscr_ge)
  sep_step from (⟨D, p_, n, S, R, T, hR, arcChoice, s_, C, hN, hs, K, P, hP, c, κ, r, blk, L, Gd,
    gpairs, nG, gap, d, m, hm, o, rimS⟩ : L107FindRayEndsInput)
  sep_step; (try subst p0); rw [hp0_g]
  sep_step; (try subst F_1); rw [hF_g]
  sep_step; (try subst pT0)
  sep_step; (try subst pT1)
  sep_step; (try subst pT2)
  sep_step; (try subst pWork)
  sep_step from (⟨B.words, partStart B.parts 0 + 1, F⟩ : L107CopySliceInput)
  rw [l107p_words_slice_t0 B]
  sep_step from (⟨B.words, partStart B.parts 0 + 1 + F, F⟩ : L107CopySliceInput)
  rw [l107p_words_slice_t1 B]
  sep_step from (⟨B.words, partStart B.parts 0 + 1 + 2 * F, F⟩ : L107CopySliceInput)
  rw [l107p_words_slice_t2 B]
  have hrows_init : Assn.free masksP (q * eList.length) =
      Assn.list masksP ((List.ofFn rowFn).take 0).flatten *
      Assn.free (masksP + 0 * eList.length) ((q - 0) * eList.length) := by simp
  sep_apply hrows_init
  let gapL := List.ofFn fun k : Fin (nG o) => (gap o k).1
  let cutL := List.ofFn fun k : Fin (nG o) => d.cut o k
  let survKs := (B.l107PeelSurvKs m).map Fin.val
  have hsurvL : survKs.length = (B.l107PeelSurvKs m).length := List.length_map _
  have hpSurv' : survKsP + survKs.length < 2 ^ w := by rw [hsurvL]; exact hpSurv
  have hpMasks' : masksP + q * eList.length < 2 ^ w := hpMasks
  have heList_eq : eList.length = (l107ChildSetList S.graph.m (d.holeE m Z₂ side o)).length := rfl
  have hnE_eq : nE = S.graph.m := rfl
  have hcyl_eq : cyl.length = (encodeCylinder T hR arcChoice hN P).length := rfl
  let eInv := l107ChildInvTable nE eList
  let rayEnds := List.ofFn fun k : Fin (nG o) => d.rayEnd hP hm o k
  have hbudget := l107p_rayInner_budget n q (∑ k : Fin (nG o), (d.cut o k + 1))
    F encLen eList.length cyl.length B.words.length
    (by wr_omega) hsumCuts_le (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
  have hbudget_z : ((130 * (∑ k : Fin (nG o), (d.cut o k + 1)) + 60 : ℕ) : ℤ) +
      3 * ((30 * F + 15 : ℕ) : ℤ) + (((q - 0) * 9 + 8 : ℕ) : ℤ) +
      ((q : ℤ) - ((0 : ℕ) : ℤ)) * (492 * ↑F + 100 * ↑encLen + 45 * ↑eList.length + 510) + 180 ≤
      ((2000 * (n + 1) * ((encodeCylinder T hR arcChoice hN P).length + (d.sph o).words.length + 1) : ℕ) : ℤ) := by
    have hq0 : ((q : ℤ) - ((0 : ℕ) : ℤ)) = (q : ℤ) := by wr_omega
    have hmul : (q : ℤ) * (492 * ↑F + 100 * ↑encLen + 45 * ↑eList.length + 510) =
        ((q * (492 * F + 100 * encLen + 45 * eList.length + 510) : ℕ) : ℤ) := by push_cast; rfl
    rw [hq0, hmul, ← hcyl_eq, ← hwords_eq]
    have hb : (130 * (∑ k : Fin (nG o), (d.cut o k + 1)) + 60) +
        3 * (30 * F + 15) + ((q - 0) * 9 + 8) +
        q * (492 * F + 100 * encLen + 45 * eList.length + 510) + 180 ≤
        2000 * (n + 1) * (cyl.length + B.words.length + 1) := by wr_omega
    exact_mod_cast hb
  dsimp only [l107FindRayEndsCost, l107CopySliceCost]
  rw [← hsurvL]
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[q, m, n, nG o, cylP, gapP, cutP, rimSP, sphP, survKsP, survKs.length,
      eCtrMaskP, eListP, eList.length, eInvP, rayEndsP, masksP, scrP,
      0, partStart B.parts 0, F, scrP, scrP + F, scrP + F + F, scrP + F + F + F,
      0, 0, 0, i, st.1, st.2, 0],
     i ≤ q,
     (q - i) * (492 * F + 100 * encLen + 45 * eList.length + 510) + 40,
     [Assn.list cylP cyl, Assn.list gapP gapL, Assn.list cutP cutL, Assn.list rimSP rimS,
      Assn.list sphP B.words, Assn.list survKsP survKs, Assn.list eCtrMaskP eCtrMask,
      Assn.list eListP eList, Assn.list eInvP eInv, Assn.list rayEndsP rayEnds,
      Assn.list scrP (mapT0Table B.M.toMap), Assn.list (scrP + F) (mapT1Table B.M.toMap),
      Assn.list (scrP + F + F) (mapT2Table B.M.toMap),
      Assn.free (scrP + F + F + F) (4 * F),
      Assn.free (scrP + 7 * F) (scrLen - 7 * F),
      Assn.list masksP ((List.ofFn rowFn).take i).flatten,
      Assn.free (masksP + i * eList.length) ((q - i) * eList.length)]⟩) with st
  · have hi : i < q := by wr_omega
    let fi : Fin q := ⟨i, hi⟩
    have hi_mul_le : i * eList.length + eList.length ≤ q * eList.length := by
      have : (i + 1) * eList.length ≤ q * eList.length := Nat.mul_le_mul_right _ hi
      wr_linarith
    have hrowP_lt : masksP + i * eList.length + eList.length < 2 ^ w := by wr_omega
    have hscr4F_lt : scrP + F + F + F + 4 * F < 2 ^ w := by wr_omega
    have hrem_split : Assn.free (masksP + i * eList.length) ((q - i) * eList.length) =
        Assn.free (masksP + i * eList.length) eList.length *
        Assn.free (masksP + (i + 1) * eList.length) ((q - (i + 1)) * eList.length) := by
      have hqeq : (q - i) * eList.length = eList.length + (q - (i + 1)) * eList.length := by
        rw [show q - i = 1 + (q - (i + 1)) by wr_omega, Nat.add_mul, Nat.one_mul]
      rw [hqeq, Assn.free_add']
      exact congrArg₂ (· * ·) rfl
        (congrArg (Assn.free · _) (by rw [Nat.add_mul, Nat.one_mul]; wr_omega))
    sep_apply hrem_split
    sep_step; (try subst rowP)
    have heCtrM_len : eCtrMask.length = nE := by simp [eCtrMask, setMask]
    sep_step from (⟨S.graph, n, B, m, q, hmq_le, E_ctr, eCtrMask, eList, hnd, hsub, hmask, fi⟩ :
      L107OneInnerMaskInput)
    have hpref_len : ((List.ofFn rowFn).take i).flatten.length = i * eList.length :=
      l107p_rows_take_len rowFn hrowLen (by wr_omega)
    have hmerge_row :
        Assn.list masksP ((List.ofFn rowFn).take i).flatten *
        Assn.list (masksP + i * eList.length) (rowFn fi) =
        Assn.list masksP ((List.ofFn rowFn).take (i + 1)).flatten := by
      rw [l107p_rows_take_succ rowFn hi, Assn.list_append, hpref_len]
    sep_apply hmerge_row
    dsimp only [l107BuildOneInnerMaskCost]
    have hq_step : (q - i) * (492 * F + 100 * encLen + 45 * eList.length + 510) =
        (492 * F + 100 * encLen + 45 * eList.length + 510) +
        (q - (i + 1)) * (492 * F + 100 * encLen + 45 * eList.length + 510) := by
      rw [show q - i = 1 + (q - (i + 1)) by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step
  · rw [List.take_of_length_le (by simp)]
    simp only [Nat.sub_self, Nat.zero_mul, Assn.free_zero]
    have hmerge := l107p_rayScr_merge scrP F scrLen hscr_ge
      (mapT0Table B.M.toMap) (mapT1Table B.M.toMap) (mapT2Table B.M.toMap)
      (by simp [mapT0Table, F]) (by simp [mapT1Table, F]) (by simp [mapT2Table, F])
    sep_apply hmerge
    sep_apply (show Assn.block scrP scrLen =
      Assn.block scrP (l107ChildRayInnerScratch B.words.length nE) from rfl)
    rw [hsurvL]
    sep_step

end MinorDecomp

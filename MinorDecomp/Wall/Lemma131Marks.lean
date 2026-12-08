module

public import MinorDecomp.Wall.Lemma131Bucket
public import MinorDecomp.Wall.Lemma131EdgeMaps
import MinorDecomp.Wram.FastArithHook

/-!
# Reusable Word-RAM Lookup, Filtering, and Marking Loops for Lemma 13.1

Small, reusable linear-time Word-RAM building blocks shared between the sphere-rendition
assembly (`Lemma131SphereAlgo.lean`) and the working-cylinder assembly (`Lemma131WorkAlgo.lean`)
of Lemma 13.1 (Section 13):

- `mapLookupArray`: maps `src[0 .. len - 1]` through `tbl` into `dst` (`O(len + 1)`).
- `filterCellsAndFaces`: filters `0 .. nC - 1` by `side[cFace[i]] = 1` and maps `cFace[i]`
  through `otn` (`O(nC + 1)`).
- `markSliceVal`: sets `dst[src[off + t]] := val` for `t < len` (`O(len + 1)`).
- `markMappedSliceVal`: sets `dst[mapTbl[src[off + t]]] := val` for `t < len` (`O(len + 1)`).
- `markCellsVal` / `markCellsMappedVal`: iterate `markSliceVal` / `markMappedSliceVal` over a
  subset `idxs[0 .. k - 1]` of CSR cell slices (`O(k + total + 1)`).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Pure Fold Models -/

@[expose] public section

/-- Set `dst[src[off + t]] := val` for `t = 0 .. k - 1`. -/
def markSliceFold (src : List ℕ) (off val : ℕ) (dst : List ℕ) : ℕ → List ℕ
  | 0 => dst
  | k + 1 => (markSliceFold src off val dst k).set (src.getD (off + k) 0) val

/-- Set `dst[mapTbl[src[off + t]]] := val` for `t = 0 .. k - 1`. -/
def markMappedFold (src : List ℕ) (off : ℕ) (mapTbl : List ℕ) (val : ℕ) (dst : List ℕ) : ℕ → List ℕ
  | 0 => dst
  | k + 1 => (markMappedFold src off mapTbl val dst k).set (mapTbl.getD (src.getD (off + k) 0) 0) val

/-- Mark `dst[v] := 1` over CSR slices `f (idxs[0 .. k - 1])`. -/
def markCellsFold (idxs : List ℕ) (f : ℕ → List ℕ) (dst : List ℕ) : ℕ → List ℕ
  | 0 => dst
  | k + 1 =>
    let prev := markCellsFold idxs f dst k
    let sl := f (idxs.getD k 0)
    markSliceFold sl 0 1 prev sl.length

/-- Mark `dst[mapTbl[j]] := baseVal + t` over CSR slices `f (idxs[t])` for `t = 0 .. k - 1`. -/
def markCellsMappedFold (idxs : List ℕ) (f : ℕ → List ℕ) (mapTbl : List ℕ)
    (baseVal : ℕ) (dst : List ℕ) : ℕ → List ℕ
  | 0 => dst
  | k + 1 =>
    let prev := markCellsMappedFold idxs f mapTbl baseVal dst k
    let sl := f (idxs.getD k 0)
    markMappedFold sl 0 mapTbl (baseVal + k) prev sl.length

/-- Filtered cell indices `i < k` with `side[cFace[i]] = 1`. -/
def filterCellsPref (cFace side : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).filter fun i => decide (side.getD (cFace.getD i 0) 0 = 1)

/-- Mapped cell faces `otn[cFace[i]]` for `i < k`. -/
def mapFacesPref (cFace otn : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun i => otn.getD (cFace.getD i 0) 0

end

public lemma markSliceFold_length (src : List ℕ) (off val : ℕ) (dst : List ℕ) (k : ℕ) :
    (markSliceFold src off val dst k).length = dst.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [markSliceFold, ih]

public lemma markSliceFold_getD (src : List ℕ) (off val : ℕ) (dst : List ℕ) :
    ∀ k x, x < dst.length →
      (markSliceFold src off val dst k).getD x 0 =
        if ∃ t < k, src.getD (off + t) 0 = x then val else dst.getD x 0 := by
  intro k
  induction k with
  | zero => intro x _; simp [markSliceFold]
  | succ m ih =>
    intro x hx
    have hlen := markSliceFold_length src off val dst m
    simp only [markSliceFold]
    by_cases hxm : src.getD (off + m) 0 = x
    · rw [hxm, List.getD_eq_getElem _ _ (by simp [hlen, hx]),
          List.getElem_set_self (by simp [hlen, hx]), ite_eq_left ⟨m, Nat.lt_succ_self m, hxm⟩]
    · rw [List.getD_eq_getElem _ _ (by simp [hlen, hx]),
          List.getElem_set_ne hxm (by simp [hlen, hx]),
          ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hx), ih x hx]
      by_cases hex : ∃ t < m, src.getD (off + t) 0 = x
      · rw [ite_eq_left hex, ite_eq_left (by rcases hex with ⟨t, ht, h⟩; exact ⟨t, by wr_omega, h⟩)]
      · rw [ite_eq_right hex, ite_eq_right]
        rintro ⟨t, ht, h⟩
        by_cases htm : t = m
        · subst htm; exact hxm h
        · exact hex ⟨t, by wr_omega, h⟩

public lemma markMappedFold_length (src : List ℕ) (off : ℕ) (mapTbl : List ℕ) (val : ℕ)
    (dst : List ℕ) (k : ℕ) :
    (markMappedFold src off mapTbl val dst k).length = dst.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [markMappedFold, ih]

public lemma markMappedFold_getD (src : List ℕ) (off : ℕ) (mapTbl : List ℕ) (val : ℕ)
    (dst : List ℕ) :
    ∀ k x, x < dst.length →
      (markMappedFold src off mapTbl val dst k).getD x 0 =
        if ∃ t < k, mapTbl.getD (src.getD (off + t) 0) 0 = x then val else dst.getD x 0 := by
  intro k
  induction k with
  | zero => intro x _; simp [markMappedFold]
  | succ m ih =>
    intro x hx
    have hlen := markMappedFold_length src off mapTbl val dst m
    simp only [markMappedFold]
    by_cases hxm : mapTbl.getD (src.getD (off + m) 0) 0 = x
    · rw [hxm, List.getD_eq_getElem _ _ (by simp [hlen, hx]),
          List.getElem_set_self (by simp [hlen, hx]), ite_eq_left ⟨m, Nat.lt_succ_self m, hxm⟩]
    · rw [List.getD_eq_getElem _ _ (by simp [hlen, hx]),
          List.getElem_set_ne hxm (by simp [hlen, hx]),
          ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hx), ih x hx]
      by_cases hex : ∃ t < m, mapTbl.getD (src.getD (off + t) 0) 0 = x
      · rw [ite_eq_left hex, ite_eq_left (by rcases hex with ⟨t, ht, h⟩; exact ⟨t, by wr_omega, h⟩)]
      · rw [ite_eq_right hex, ite_eq_right]
        rintro ⟨t, ht, h⟩
        by_cases htm : t = m
        · subst htm; exact hxm h
        · exact hex ⟨t, by wr_omega, h⟩

public lemma markCellsFold_length (idxs : List ℕ) (f : ℕ → List ℕ) (dst : List ℕ) (k : ℕ) :
    (markCellsFold idxs f dst k).length = dst.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [markCellsFold, markSliceFold_length, ih]

public lemma markCellsFold_getD (idxs : List ℕ) (f : ℕ → List ℕ) (dst : List ℕ) :
    ∀ k x, x < dst.length →
      (markCellsFold idxs f dst k).getD x 0 =
        if ∃ t < k, x ∈ f (idxs.getD t 0) then 1 else dst.getD x 0 := by
  intro k
  induction k with
  | zero => intro x _; simp [markCellsFold]
  | succ m ih =>
    intro x hx
    have hlen := markCellsFold_length idxs f dst m
    simp only [markCellsFold]
    rw [markSliceFold_getD _ 0 1 _ _ x (by rw [hlen]; exact hx), ih x hx]
    have hmem_iff : (∃ j < (f (idxs.getD m 0)).length, (f (idxs.getD m 0)).getD (0 + j) 0 = x) ↔
        x ∈ f (idxs.getD m 0) := by
      constructor
      · rintro ⟨j, hj, rfl⟩; rw [Nat.zero_add, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      · intro hm; rcases List.mem_iff_getElem.mp hm with ⟨j, hj, rfl⟩
        exact ⟨j, hj, by rw [Nat.zero_add, List.getD_eq_getElem _ _ hj]⟩
    by_cases hm : x ∈ f (idxs.getD m 0)
    · rw [ite_eq_left (hmem_iff.mpr hm), ite_eq_left ⟨m, Nat.lt_succ_self m, hm⟩]
    · rw [ite_eq_right (fun h => hm (hmem_iff.mp h))]
      by_cases hex : ∃ t < m, x ∈ f (idxs.getD t 0)
      · rw [ite_eq_left hex, ite_eq_left (by rcases hex with ⟨t, ht, h⟩; exact ⟨t, by wr_omega, h⟩)]
      · rw [ite_eq_right hex, ite_eq_right]
        rintro ⟨t, ht, h⟩
        by_cases htm : t = m
        · subst htm; exact hm h
        · exact hex ⟨t, by wr_omega, h⟩

public lemma markCellsMappedFold_length (idxs : List ℕ) (f : ℕ → List ℕ) (mapTbl : List ℕ)
    (baseVal : ℕ) (dst : List ℕ) (k : ℕ) :
    (markCellsMappedFold idxs f mapTbl baseVal dst k).length = dst.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [markCellsMappedFold, markMappedFold_length, ih]

public lemma markCellsMappedFold_getD_disj (idxs : List ℕ) (f : ℕ → List ℕ) (mapTbl : List ℕ)
    (baseVal : ℕ) (dst : List ℕ)
    (hdisj : ∀ t₁ t₂, t₁ < idxs.length → t₂ < idxs.length → t₁ ≠ t₂ →
      ∀ j₁ ∈ f (idxs.getD t₁ 0), ∀ j₂ ∈ f (idxs.getD t₂ 0),
        mapTbl.getD j₁ 0 ≠ mapTbl.getD j₂ 0) :
    ∀ k ≤ idxs.length, ∀ x, x < dst.length →
      ((∀ t < k, ∀ j ∈ f (idxs.getD t 0), mapTbl.getD j 0 ≠ x) →
        (markCellsMappedFold idxs f mapTbl baseVal dst k).getD x 0 = dst.getD x 0) ∧
      (∀ t < k, (∃ j ∈ f (idxs.getD t 0), mapTbl.getD j 0 = x) →
        (markCellsMappedFold idxs f mapTbl baseVal dst k).getD x 0 = baseVal + t) := by
  intro k
  induction k with
  | zero => intro _ x _; exact ⟨fun _ => rfl, fun t ht _ => by wr_omega⟩
  | succ m ih =>
    intro hm x hx
    have hlen := markCellsMappedFold_length idxs f mapTbl baseVal dst m
    obtain ⟨ihN, ihY⟩ := ih (by wr_omega) x hx
    have hm_iff : (∃ r < (f (idxs.getD m 0)).length, mapTbl.getD ((f (idxs.getD m 0)).getD (0 + r) 0) 0 = x) ↔
        ∃ j ∈ f (idxs.getD m 0), mapTbl.getD j 0 = x := by
      constructor
      · rintro ⟨r, hr, h⟩; rw [Nat.zero_add, List.getD_eq_getElem _ _ hr] at h
        exact ⟨_, List.getElem_mem hr, h⟩
      · rintro ⟨j, hj, h⟩; rcases List.mem_iff_getElem.mp hj with ⟨r, hr, rfl⟩
        exact ⟨r, hr, by rw [Nat.zero_add, List.getD_eq_getElem _ _ hr]; exact h⟩
    simp only [markCellsMappedFold]
    rw [markMappedFold_getD _ 0 mapTbl (baseVal + m) _ _ x (by rw [hlen]; exact hx)]
    constructor
    · intro hnone
      rw [ite_eq_right (fun h => by rcases hm_iff.mp h with ⟨j, hj, heq⟩; exact hnone m (by wr_omega) j hj heq)]
      exact ihN (fun t ht j hj => hnone t (by wr_omega) j hj)
    · intro t ht hmem
      by_cases htm : t = m
      · subst htm; rw [ite_eq_left (hm_iff.mpr hmem)]
      · rw [ite_eq_right]
        · exact ihY t (by wr_omega) hmem
        · intro h
          rcases hm_iff.mp h with ⟨j₂, hj₂, heq₂⟩
          rcases hmem with ⟨j₁, hj₁, heq₁⟩
          exact hdisj t m (by wr_omega) (by wr_omega) htm j₁ hj₁ j₂ hj₂ (heq₁.trans heq₂.symm)

lemma filterCellsPref_length_le (cFace side : List ℕ) (k : ℕ) :
    (filterCellsPref cFace side k).length ≤ k := by
  simpa [filterCellsPref] using List.length_filter_le _ (List.range k)

lemma filterCellsPref_succ (cFace side : List ℕ) (k : ℕ) :
    filterCellsPref cFace side (k + 1) =
      if side.getD (cFace.getD k 0) 0 = 1 then filterCellsPref cFace side k ++ [k]
      else filterCellsPref cFace side k := by
  by_cases h : side.getD (cFace.getD k 0) 0 = 1 <;>
    simp only [filterCellsPref, List.range_succ, List.filter_append, List.filter_cons,
      List.filter_nil, h, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true, List.append_nil]

private lemma targets_getElem_slice (n : ℕ) (f : ℕ → List ℕ) {i : ℕ} (hi : i < n)
    {t : ℕ} (ht : t < (f i).length) :
    (targets n f).getD (start f i + t) 0 = (f i).getD t 0 := by
  have hts : ∀ m, targets m f = (List.range m).flatMap f := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => unfold targets at ih ⊢; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have htlen : ∀ m, (targets m f).length = start f m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [hts, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append, ← hts, ih, start_succ]
  have hget : ∀ m (hm : i < m),
      (targets m f)[start f i + t]'(by rw [htlen]; have := start_succ f i; have := start_mono f (show i + 1 ≤ m by wr_omega); wr_omega) =
      (f i)[t]'ht := by
    intro m
    induction m with
    | zero => intro hm; wr_omega
    | succ r ih =>
      intro hr
      have hsp : targets (r + 1) f = targets r f ++ f r := by
        rw [hts, hts, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hir : i < r
      · simp only [hsp]
        rw [List.getElem_append_left (by rw [htlen]; have := start_succ f i; have := start_mono f (show i + 1 ≤ r by wr_omega); wr_omega)]
        exact ih hir
      · have heq : i = r := by wr_omega
        subst heq; simp only [hsp]
        rw [List.getElem_append_right (by rw [htlen]; wr_omega)]
        simp [htlen]
  rw [List.getD_eq_getElem _ _ (by rw [htlen]; have := start_succ f i; have := start_mono f (show i + 1 ≤ n by wr_omega); wr_omega),
      List.getD_eq_getElem _ _ ht]
  exact hget n hi

/-! ## 2. `mapLookupArray`: `dst[i] := tbl[src[i]]` (`O(len + 1)`) -/

@[expose] public section

wram_def mapLookupArray (src, len, tbl, dst) {
  for i in 0 .. len {
    x := mem[src + i]
    y := mem[tbl + x]
    mem[dst + i] := y
  }
  return 0
}

def mapLookupArraySpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (src, tbl) args =>
    ⨆ (pSrc : ℕ) (pTbl : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, src.length, pTbl, pDst] ∧
        (∀ x ∈ src, x < tbl.length) ∧
        pSrc + src.length < 2 ^ w ∧ pTbl + tbl.length < 2 ^ w ∧ pDst + src.length < 2 ^ w⌝ *
      Assn.list pSrc src * Assn.list pTbl tbl * Assn.free pDst src.length
  post := fun (src, tbl) args ret =>
    ⨆ (pSrc : ℕ) (pTbl : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, src.length, pTbl, pDst] ∧ ret = 0⌝ *
      Assn.list pSrc src * Assn.list pTbl tbl * Assn.list pDst (src.map fun x => tbl.getD x 0)

def mapLookupArrayCost (len : ℕ) : ℕ := 55 * len + 30

end

public theorem mapLookupArray_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some mapLookupArray) :
    Meets w p f ((mapLookupArraySpec w).withCost fun x _ => mapLookupArrayCost x.1.length) := by
  sep_enter ⟨src, tbl⟩ with hlt hpSrc hpTbl hpDst
  dsimp only [mapLookupArrayCost]
  let out := src.map fun x => tbl.getD x 0
  let D := List.replicate src.length 0
  have hinit : Assn.free pDst src.length = Assn.list pDst (out.take 0 ++ D.drop 0) := by
    simp [Assn.free, D]
  sep_apply hinit
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pSrc, src.length, pTbl, pDst, i, st.1, st.2],
     i ≤ src.length,
     40 * (src.length - i) + 12,
     [Assn.list pSrc src, Assn.list pTbl tbl, Assn.list pDst (out.take i ++ D.drop i)]⟩) with st
  · have hi : i < src.length := by wr_omega
    have hcur_l : (out.take i ++ D.drop i).length = src.length := by simp [out, D]; wr_omega
    have hx_lt : src[i]'hi < tbl.length := hlt _ (List.getElem_mem hi)
    have hy_g : tbl[src[i]'hi]'hx_lt = tbl.getD (src[i]'hi) 0 := (List.getD_eq_getElem _ _ hx_lt).symm
    have hset : (out.take i ++ D.drop i).set i (tbl.getD (src[i]'hi) 0) = out.take (i + 1) ++ D.drop (i + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := out.take i) (i := i)
        (v := tbl.getD (src[i]'hi) 0) (by simp [out]; wr_omega) (by simp [D]; wr_omega)
      rw [h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by simp [out]; exact hi)]; simp [out]
    sep_step
    sep_step; (try subst y); rw [hy_g]
    sep_step
  · have hfin : out.take src.length ++ D.drop src.length = out := by simp [out, D]
    rw [hfin]; sep_step

/-! ## 3. `filterCellsAndFaces`: Filter by `side` and Remap Faces (`O(nC + 1)`) -/

@[expose] public section

wram_def filterCellsAndFaces (nC, cFace, side, otn, outIdxs, outFace) {
  cnt := 0
  for i in 0 .. nC {
    fc := mem[cFace + i]
    nf := mem[otn + fc]
    mem[outFace + i] := nf
    s := mem[side + fc]
    if s == 1 {
      mem[outIdxs + cnt] := i
      cnt := cnt + 1
    } else {
      tmp := 0
    }
  }
  return cnt
}

def filterCellsAndFacesSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (cFace, side, otn) args =>
    ⨆ (pF : ℕ) (pSide : ℕ) (pOTN : ℕ) (pIdxs : ℕ) (pOF : ℕ),
      ⌜args = [cFace.length, pF, pSide, pOTN, pIdxs, pOF] ∧
        (∀ fc ∈ cFace, fc < side.length ∧ fc < otn.length) ∧
        pF + cFace.length < 2 ^ w ∧ pSide + side.length < 2 ^ w ∧ pOTN + otn.length < 2 ^ w ∧
        pIdxs + cFace.length < 2 ^ w ∧ pOF + cFace.length < 2 ^ w⌝ *
      Assn.list pF cFace * Assn.list pSide side * Assn.list pOTN otn *
      Assn.free pIdxs cFace.length * Assn.free pOF cFace.length
  post := fun (cFace, side, otn) args ret =>
    let kept := filterCellsPref cFace side cFace.length
    ⨆ (pF : ℕ) (pSide : ℕ) (pOTN : ℕ) (pIdxs : ℕ) (pOF : ℕ),
      ⌜args = [cFace.length, pF, pSide, pOTN, pIdxs, pOF] ∧ ret = kept.length⌝ *
      Assn.list pF cFace * Assn.list pSide side * Assn.list pOTN otn *
      Assn.list pIdxs kept * Assn.free (pIdxs + kept.length) (cFace.length - kept.length) *
      Assn.list pOF (mapFacesPref cFace otn cFace.length)

def filterCellsAndFacesCost (nC : ℕ) : ℕ := 95 * nC + 30

end

public theorem filterCellsAndFaces_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some filterCellsAndFaces) :
    Meets w p f ((filterCellsAndFacesSpec w).withCost fun x _ => filterCellsAndFacesCost x.1.length) := by
  sep_enter ⟨cFace, side, otn⟩ with hfcLt hpF hpSide hpOTN hpIdxs hpOF
  dsimp only [filterCellsAndFacesCost]
  let D := List.replicate cFace.length 0
  have hDlen : D.length = cFace.length := List.length_replicate
  have hinitI : Assn.free pIdxs cFace.length =
      Assn.list pIdxs (filterCellsPref cFace side 0 ++ D.drop (filterCellsPref cFace side 0).length) := by
    simp [Assn.free, filterCellsPref, D]
  have hinitF : Assn.free pOF cFace.length = Assn.list pOF (mapFacesPref cFace otn 0 ++ D.drop 0) := by
    simp [Assn.free, mapFacesPref, D]
  sep_apply hinitI; sep_apply hinitF
  sep_step -- cnt := 0
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[cFace.length, pF, pSide, pOTN, pIdxs, pOF, (filterCellsPref cFace side i).length, i,
      st.1, st.2.1, st.2.2.1, st.2.2.2],
     i ≤ cFace.length,
     80 * (cFace.length - i) + 12,
     [Assn.list pF cFace, Assn.list pSide side, Assn.list pOTN otn,
      Assn.list pIdxs (filterCellsPref cFace side i ++ D.drop (filterCellsPref cFace side i).length),
      Assn.list pOF (mapFacesPref cFace otn i ++ D.drop i)]⟩) with st
  · have hi : i < cFace.length := by wr_omega
    have hkle := filterCellsPref_length_le cFace side i
    have hcurI_l : (filterCellsPref cFace side i ++ D.drop (filterCellsPref cFace side i).length).length =
        cFace.length := by simp [hDlen]; wr_omega
    have hcurF_l : (mapFacesPref cFace otn i ++ D.drop i).length = cFace.length := by
      simp [mapFacesPref, hDlen]; wr_omega
    have hfc_s : cFace[i]'hi < side.length := (hfcLt _ (List.getElem_mem hi)).1
    have hfc_o : cFace[i]'hi < otn.length := (hfcLt _ (List.getElem_mem hi)).2
    have hfc_g : cFace[i]'hi = cFace.getD i 0 := (List.getD_eq_getElem _ _ hi).symm
    have hnf_g : otn[cFace[i]'hi]'hfc_o = otn.getD (cFace.getD i 0) 0 := by
      rw [← hfc_g, List.getD_eq_getElem _ _ hfc_o]
    have hs_g : side[cFace[i]'hi]'hfc_s = side.getD (cFace.getD i 0) 0 := by
      rw [← hfc_g, List.getD_eq_getElem _ _ hfc_s]
    have hsetF : (mapFacesPref cFace otn i ++ D.drop i).set i (otn.getD (cFace.getD i 0) 0) =
        mapFacesPref cFace otn (i + 1) ++ D.drop (i + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := mapFacesPref cFace otn i) (i := i)
        (v := otn.getD (cFace.getD i 0) 0) (by simp [mapFacesPref]) (by rw [hDlen]; exact hi)
      rw [h1]; congr 1; simp [mapFacesPref, List.range_succ]
    sep_step
    sep_step; (try subst nf); rw [hnf_g]
    sep_step; rw [hsetF]
    sep_step; (try subst s); rw [hs_g]
    sep_step -- if s == 1
    · have hk1 : filterCellsPref cFace side (i + 1) = filterCellsPref cFace side i ++ [i] := by
        rw [filterCellsPref_succ, ite_eq_left hcond]
      have hsetI : (filterCellsPref cFace side i ++ D.drop (filterCellsPref cFace side i).length).set
          (filterCellsPref cFace side i).length i =
          filterCellsPref cFace side (i + 1) ++ D.drop (filterCellsPref cFace side (i + 1)).length := by
        have h1 := list_set_pref_at_emit (D := D) (pref := filterCellsPref cFace side i)
          (i := (filterCellsPref cFace side i).length) (v := i) rfl (by rw [hDlen]; wr_omega)
        rw [h1, hk1]; simp
      have hlen1 : (filterCellsPref cFace side (i + 1)).length = (filterCellsPref cFace side i).length + 1 := by
        rw [hk1]; simp
      sep_step; rw [hsetI]
      sep_step
    · have hk1 : filterCellsPref cFace side (i + 1) = filterCellsPref cFace side i := by
        rw [filterCellsPref_succ, ite_eq_right hcond]
      rw [hk1]; sep_step
  · have hkle := filterCellsPref_length_le cFace side cFace.length
    have hspI : Assn.list pIdxs (filterCellsPref cFace side cFace.length ++
        D.drop (filterCellsPref cFace side cFace.length).length) =
        Assn.list pIdxs (filterCellsPref cFace side cFace.length) *
        Assn.free (pIdxs + (filterCellsPref cFace side cFace.length).length)
          (cFace.length - (filterCellsPref cFace side cFace.length).length) := by
      rw [Assn.list_append, List.drop_replicate]; rfl
    have hfinF : mapFacesPref cFace otn cFace.length ++ D.drop cFace.length =
        mapFacesPref cFace otn cFace.length := by simp [D]
    rw [hfinF]; sep_apply hspI
    sep_step

/-! ## 4. `markSliceVal`, `markMappedSliceVal`, `markCellsVal`, `markCellsMappedVal` -/

@[expose] public section

wram_def markSliceVal (src, off, len, val, dst) {
  for t in 0 .. len {
    x := mem[src + off + t]
    mem[dst + x] := val
  }
  return 0
}

def markSliceValSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (src, off, len, val, dst) args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, off, len, val, pDst] ∧
        off + len ≤ src.length ∧ val < 2 ^ w ∧
        (∀ t < len, src.getD (off + t) 0 < dst.length) ∧
        pSrc + src.length < 2 ^ w ∧ pDst + dst.length < 2 ^ w⌝ *
      Assn.list pSrc src * Assn.list pDst dst
  post := fun (src, off, len, val, dst) args ret =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, off, len, val, pDst] ∧ ret = 0⌝ *
      Assn.list pSrc src * Assn.list pDst (markSliceFold src off val dst len)

def markSliceValCost (len : ℕ) : ℕ := 45 * len + 30

end

public theorem markSliceVal_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some markSliceVal) :
    Meets w p f ((markSliceValSpec w).withCost fun x _ => markSliceValCost x.2.2.1) := by
  sep_enter ⟨src, off, len, val, dst⟩ with hsrc hvw hlt hpSrc hpDst
  dsimp only [markSliceValCost]
  sep_for (fun t (x_t : ℕ) =>
    ⟨[pSrc, off, len, val, pDst, t, x_t],
     t ≤ len,
     30 * (len - t) + 12,
     [Assn.list pSrc src, Assn.list pDst (markSliceFold src off val dst t)]⟩) with x_t
  · have ht : t < len := by wr_omega
    have hdl := markSliceFold_length src off val dst t
    have hx_g : src[off + t]'(by wr_omega) = src.getD (off + t) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hx_lt : src.getD (off + t) 0 < dst.length := hlt t ht
    sep_step; (try subst x); rw [hx_g]
    sep_step
  · sep_step

@[expose] public section

wram_def markMappedSliceVal (src, off, len, mapTbl, val, dst) {
  for t in 0 .. len {
    j := mem[src + off + t]
    e := mem[mapTbl + j]
    mem[dst + e] := val
  }
  return 0
}

structure MarkMappedInput where
  src : List ℕ
  off : ℕ
  len : ℕ
  mapTbl : List ℕ
  val : ℕ
  dst : List ℕ

def markMappedSliceValSpec (w : ℕ) : Spec MarkMappedInput where
  pre := fun s args =>
    ⨆ (pSrc : ℕ) (pMap : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, s.off, s.len, pMap, s.val, pDst] ∧
        s.off + s.len ≤ s.src.length ∧ s.val < 2 ^ w ∧
        (∀ t < s.len, s.src.getD (s.off + t) 0 < s.mapTbl.length ∧
          s.mapTbl.getD (s.src.getD (s.off + t) 0) 0 < s.dst.length) ∧
        pSrc + s.src.length < 2 ^ w ∧ pMap + s.mapTbl.length < 2 ^ w ∧ pDst + s.dst.length < 2 ^ w⌝ *
      Assn.list pSrc s.src * Assn.list pMap s.mapTbl * Assn.list pDst s.dst
  post := fun s args ret =>
    ⨆ (pSrc : ℕ) (pMap : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, s.off, s.len, pMap, s.val, pDst] ∧ ret = 0⌝ *
      Assn.list pSrc s.src * Assn.list pMap s.mapTbl *
      Assn.list pDst (markMappedFold s.src s.off s.mapTbl s.val s.dst s.len)

def markMappedSliceValCost (len : ℕ) : ℕ := 55 * len + 30

end

public theorem markMappedSliceVal_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some markMappedSliceVal) :
    Meets w p f ((markMappedSliceValSpec w).withCost fun s _ => markMappedSliceValCost s.len) := by
  sep_enter s with hsrc hvw hlt hpSrc hpMap hpDst
  rcases s with ⟨src, off, len, mapTbl, val, dst⟩
  dsimp only [markMappedSliceValCost] at *
  sep_for (fun t (st : ℕ × ℕ) =>
    ⟨[pSrc, off, len, pMap, val, pDst, t, st.1, st.2],
     t ≤ len,
     40 * (len - t) + 12,
     [Assn.list pSrc src, Assn.list pMap mapTbl, Assn.list pDst (markMappedFold src off mapTbl val dst t)]⟩) with st
  · have ht : t < len := by wr_omega
    have hdl := markMappedFold_length src off mapTbl val dst t
    have hj_g : src[off + t]'(by wr_omega) = src.getD (off + t) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hj_lt : src.getD (off + t) 0 < mapTbl.length := (hlt t ht).1
    have he_g : mapTbl[src.getD (off + t) 0]'hj_lt = mapTbl.getD (src.getD (off + t) 0) 0 :=
      (List.getD_eq_getElem _ _ hj_lt).symm
    have he_lt : mapTbl.getD (src.getD (off + t) 0) 0 < dst.length := (hlt t ht).2
    sep_step; (try subst j); rw [hj_g]
    sep_step; (try subst e); rw [he_g]
    sep_step
  · sep_step

@[expose] public section

/-- Mark `dst[v] := 1` for every `v` in CSR slices `f (idxs[0 .. k - 1])`. -/
wram_def markCellsVal (markP : ℕ) (idxs, k, cOff, cData, dst) {
  for t in 0 .. k {
    i := mem[idxs + t]
    o0 := mem[cOff + i]
    o1 := mem[cOff + i + 1]
    len := o1 - o0
    tmp := markP(cData, o0, len, 1, dst)
    tmp := 0
  }
  return 0
}

structure MarkCellsInput where
  idxs : List ℕ
  nC : ℕ
  f : ℕ → List ℕ
  dst : List ℕ

def markCellsValSpec (w : ℕ) : Spec MarkCellsInput where
  pre := fun s args =>
    ⨆ (pIdxs : ℕ) (pOff : ℕ) (pData : ℕ) (pDst : ℕ),
      ⌜args = [pIdxs, s.idxs.length, pOff, pData, pDst] ∧
        (∀ i ∈ s.idxs, i < s.nC) ∧
        (∀ i ∈ s.idxs, ∀ x ∈ s.f i, x < s.dst.length) ∧
        pIdxs + s.idxs.length < 2 ^ w ∧ pOff + s.nC + 1 < 2 ^ w ∧
        pData + start s.f s.nC < 2 ^ w ∧ pDst + s.dst.length < 2 ^ w⌝ *
      Assn.list pIdxs s.idxs * Assn.adj pOff pData s.nC s.f * Assn.list pDst s.dst
  post := fun s args ret =>
    ⨆ (pIdxs : ℕ) (pOff : ℕ) (pData : ℕ) (pDst : ℕ),
      ⌜args = [pIdxs, s.idxs.length, pOff, pData, pDst] ∧ ret = 0⌝ *
      Assn.list pIdxs s.idxs * Assn.adj pOff pData s.nC s.f *
      Assn.list pDst (markCellsFold s.idxs s.f s.dst s.idxs.length)

def markCellsValCost (s : MarkCellsInput) : ℕ :=
  80 * s.idxs.length + 50 * ((s.idxs.map fun i => (s.f i).length).sum) + 40

end

private lemma targets_len_marks (g : ℕ → List ℕ) (k : ℕ) : (targets k g).length = start g k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hsp : targets (m + 1) g = targets m g ++ g m := by
      change (List.range (m + 1)).flatMap g = (List.range m).flatMap g ++ g m
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hsp, List.length_append, ih, start_succ]

public theorem markCellsVal_meets {w : ℕ} {p : Program} {f markP : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (markCellsVal markP))
    (hMark : Meets w p markP ((markSliceValSpec w).withCost fun x _ => markSliceValCost x.2.2.1)) :
    Meets w p f ((markCellsValSpec w).withCost fun s _ => markCellsValCost s) := by
  sep_enter s with hidxLt hxLt hpIdxs hpOff hpData hpDst
  rcases s with ⟨idxs, nC, g, dst⟩
  dsimp only [markCellsValCost] at *
  have hadj : Assn.adj pOff pData nC g = Assn.list pOff (offsets nC g) * Assn.list pData (targets nC g) := rfl
  sep_apply hadj
  have hO_len : (offsets nC g).length = nC + 1 := by simp [offsets]
  have hT_len : (targets nC g).length = start g nC := targets_len_marks g nC
  let remSum (t : ℕ) := ((idxs.drop t).map fun i => (g i).length).sum
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pIdxs, idxs.length, pOff, pData, pDst, t, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     t ≤ idxs.length,
     70 * (idxs.length - t) + 50 * remSum t + 15,
     [Assn.list pIdxs idxs, Assn.list pOff (offsets nC g), Assn.list pData (targets nC g),
      Assn.list pDst (markCellsFold idxs g dst t)]⟩) with st
  · have ht : t < idxs.length := by wr_omega
    let i0 := idxs[t]'ht
    have hi0 : i0 < nC := hidxLt i0 (List.getElem_mem ht)
    have hO0 : (offsets nC g)[i0]'(by rw [hO_len]; wr_omega) = start g i0 := by simp [offsets]
    have hO1 : (offsets nC g)[i0 + 1]'(by rw [hO_len]; wr_omega) = start g (i0 + 1) := by simp [offsets]
    have hlen_eq : start g (i0 + 1) - start g i0 = (g i0).length := by rw [start_succ, Nat.add_sub_cancel_left]
    have hst_le : start g i0 + (g i0).length ≤ (targets nC g).length := by
      rw [hT_len, ← start_succ]; exact start_mono g (by wr_omega)
    have hdl := markCellsFold_length idxs g dst t
    have hmem_t : ∀ r < (g i0).length, (targets nC g).getD (start g i0 + r) 0 < (markCellsFold idxs g dst t).length := by
      intro r hr
      rw [hdl, targets_getElem_slice nC g hi0 hr, List.getD_eq_getElem _ _ hr]
      exact hxLt i0 (List.getElem_mem ht) _ (List.getElem_mem hr)
    have hfold_eq : markSliceFold (targets nC g) (start g i0) 1 (markCellsFold idxs g dst t) (g i0).length =
        markCellsFold idxs g dst (t + 1) := by
      have hi_g : idxs.getD t 0 = i0 := List.getD_eq_getElem _ _ ht
      simp only [markCellsFold, hi_g]
      have hgen : ∀ r ≤ (g i0).length,
          markSliceFold (targets nC g) (start g i0) 1 (markCellsFold idxs g dst t) r =
          markSliceFold (g i0) 0 1 (markCellsFold idxs g dst t) r := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          simp only [markSliceFold, ihm (by wr_omega), Nat.zero_add]
          rw [targets_getElem_slice nC g hi0 (show m < (g i0).length by wr_omega)]
      exact hgen (g i0).length le_rfl
    have hrem_step : remSum t = (g i0).length + remSum (t + 1) := by
      simp only [remSum, ← List.cons_getElem_drop_succ (h := ht), List.map_cons, List.sum_cons, i0]
    sep_step; try subst i
    sep_step; (try subst o0); rw [hO0]
    sep_step; (try subst o1); rw [hO1]
    sep_step; (try subst len); rw [hlen_eq]
    sep_step from (targets nC g, start g i0, (g i0).length, 1, markCellsFold idxs g dst t)
    rw [hfold_eq]
    sep_step -- tmp := 0
    · dsimp only [markSliceValCost]; clear * - ht hrem_step; wr_omega
  · sep_apply hadj.symm; sep_step
  · have hrem0 : remSum 0 = (idxs.map fun i => (g i).length).sum := by simp [remSum]
    rw [hrem0]; clear * -; wr_omega

@[expose] public section

/-- Mark `dst[mapTbl[j]] := baseVal + t` over CSR slices `f (idxs[t])` for `t = 0 .. k - 1`. -/
wram_def markCellsMappedVal (markMapP : ℕ) (idxs, k, cOff, cData, mapTbl, baseVal, dst) {
  for t in 0 .. k {
    i := mem[idxs + t]
    o0 := mem[cOff + i]
    o1 := mem[cOff + i + 1]
    len := o1 - o0
    val := baseVal + t
    tmp := markMapP(cData, o0, len, mapTbl, val, dst)
    tmp := 0
  }
  return 0
}

structure MarkCellsMappedInput where
  idxs : List ℕ
  nC : ℕ
  f : ℕ → List ℕ
  mapTbl : List ℕ
  baseVal : ℕ
  dst : List ℕ

def markCellsMappedValSpec (w : ℕ) : Spec MarkCellsMappedInput where
  pre := fun s args =>
    ⨆ (pIdxs : ℕ) (pOff : ℕ) (pData : ℕ) (pMap : ℕ) (pDst : ℕ),
      ⌜args = [pIdxs, s.idxs.length, pOff, pData, pMap, s.baseVal, pDst] ∧
        (∀ i ∈ s.idxs, i < s.nC) ∧
        (∀ i ∈ s.idxs, ∀ j ∈ s.f i, j < s.mapTbl.length ∧ s.mapTbl.getD j 0 < s.dst.length) ∧
        s.baseVal + s.idxs.length < 2 ^ w ∧
        pIdxs + s.idxs.length < 2 ^ w ∧ pOff + s.nC + 1 < 2 ^ w ∧
        pData + start s.f s.nC < 2 ^ w ∧ pMap + s.mapTbl.length < 2 ^ w ∧ pDst + s.dst.length < 2 ^ w⌝ *
      Assn.list pIdxs s.idxs * Assn.adj pOff pData s.nC s.f *
      Assn.list pMap s.mapTbl * Assn.list pDst s.dst
  post := fun s args ret =>
    ⨆ (pIdxs : ℕ) (pOff : ℕ) (pData : ℕ) (pMap : ℕ) (pDst : ℕ),
      ⌜args = [pIdxs, s.idxs.length, pOff, pData, pMap, s.baseVal, pDst] ∧ ret = 0⌝ *
      Assn.list pIdxs s.idxs * Assn.adj pOff pData s.nC s.f *
      Assn.list pMap s.mapTbl *
      Assn.list pDst (markCellsMappedFold s.idxs s.f s.mapTbl s.baseVal s.dst s.idxs.length)

def markCellsMappedValCost (s : MarkCellsMappedInput) : ℕ :=
  90 * s.idxs.length + 60 * ((s.idxs.map fun i => (s.f i).length).sum) + 40

end

public theorem markCellsMappedVal_meets {w : ℕ} {p : Program} {f markMapP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (markCellsMappedVal markMapP))
    (hMark : Meets w p markMapP ((markMappedSliceValSpec w).withCost fun s _ => markMappedSliceValCost s.len)) :
    Meets w p f ((markCellsMappedValSpec w).withCost fun s _ => markCellsMappedValCost s) := by
  sep_enter s with hidxLt hjLt hbvW hpIdxs hpOff hpData hpMap hpDst
  rcases s with ⟨idxs, nC, g, mapTbl, baseVal, dst⟩
  dsimp only [markCellsMappedValCost] at *
  have hadj : Assn.adj pOff pData nC g = Assn.list pOff (offsets nC g) * Assn.list pData (targets nC g) := rfl
  sep_apply hadj
  have hO_len : (offsets nC g).length = nC + 1 := by simp [offsets]
  have hT_len : (targets nC g).length = start g nC := targets_len_marks g nC
  let remSum (t : ℕ) := ((idxs.drop t).map fun i => (g i).length).sum
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pIdxs, idxs.length, pOff, pData, pMap, baseVal, pDst, t,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     t ≤ idxs.length,
     80 * (idxs.length - t) + 60 * remSum t + 15,
     [Assn.list pIdxs idxs, Assn.list pOff (offsets nC g), Assn.list pData (targets nC g),
      Assn.list pMap mapTbl, Assn.list pDst (markCellsMappedFold idxs g mapTbl baseVal dst t)]⟩) with st
  · have ht : t < idxs.length := by wr_omega
    let i0 := idxs[t]'ht
    have hi0 : i0 < nC := hidxLt i0 (List.getElem_mem ht)
    have hO0 : (offsets nC g)[i0]'(by rw [hO_len]; wr_omega) = start g i0 := by simp [offsets]
    have hO1 : (offsets nC g)[i0 + 1]'(by rw [hO_len]; wr_omega) = start g (i0 + 1) := by simp [offsets]
    have hlen_eq : start g (i0 + 1) - start g i0 = (g i0).length := by rw [start_succ, Nat.add_sub_cancel_left]
    have hst_le : start g i0 + (g i0).length ≤ (targets nC g).length := by
      rw [hT_len, ← start_succ]; exact start_mono g (by wr_omega)
    have hdl := markCellsMappedFold_length idxs g mapTbl baseVal dst t
    have hmem_t : ∀ r < (g i0).length,
        (targets nC g).getD (start g i0 + r) 0 < mapTbl.length ∧
        mapTbl.getD ((targets nC g).getD (start g i0 + r) 0) 0 <
          (markCellsMappedFold idxs g mapTbl baseVal dst t).length := by
      intro r hr
      rw [hdl, targets_getElem_slice nC g hi0 hr, List.getD_eq_getElem _ _ hr]
      exact hjLt i0 (List.getElem_mem ht) _ (List.getElem_mem hr)
    have hfold_eq : markMappedFold (targets nC g) (start g i0) mapTbl (baseVal + t)
        (markCellsMappedFold idxs g mapTbl baseVal dst t) (g i0).length =
        markCellsMappedFold idxs g mapTbl baseVal dst (t + 1) := by
      have hi_g : idxs.getD t 0 = i0 := List.getD_eq_getElem _ _ ht
      simp only [markCellsMappedFold, hi_g]
      have hgen : ∀ r ≤ (g i0).length,
          markMappedFold (targets nC g) (start g i0) mapTbl (baseVal + t)
            (markCellsMappedFold idxs g mapTbl baseVal dst t) r =
          markMappedFold (g i0) 0 mapTbl (baseVal + t)
            (markCellsMappedFold idxs g mapTbl baseVal dst t) r := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          simp only [markMappedFold, ihm (by wr_omega), Nat.zero_add]
          rw [targets_getElem_slice nC g hi0 (show m < (g i0).length by wr_omega)]
      exact hgen (g i0).length le_rfl
    have hrem_step : remSum t = (g i0).length + remSum (t + 1) := by
      simp only [remSum, ← List.cons_getElem_drop_succ (h := ht), List.map_cons, List.sum_cons, i0]
    sep_step; try subst i
    sep_step; (try subst o0); rw [hO0]
    sep_step; (try subst o1); rw [hO1]
    sep_step; (try subst len); rw [hlen_eq]
    sep_step; try subst val
    sep_step from (⟨targets nC g, start g i0, (g i0).length, mapTbl, baseVal + t,
      markCellsMappedFold idxs g mapTbl baseVal dst t⟩ : MarkMappedInput)
    rw [hfold_eq]
    sep_step -- tmp := 0
    · dsimp only [markMappedSliceValCost]; clear * - ht hrem_step; wr_omega
  · sep_apply hadj.symm; sep_step
  · have hrem0 : remSum 0 = (idxs.map fun i => (g i).length).sum := by simp [remSum]
    rw [hrem0]; clear * -; wr_omega

end MinorDecomp.Wall

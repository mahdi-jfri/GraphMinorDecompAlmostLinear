module

public import MinorDecomp.Nest.L107ChildPrepMath2
public import MinorDecomp.Nest.L107ChildPeelAlgo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Helper Procedures for W2 Opening Sets (`L107ChildPrepHelpers`)

Deterministic linear-time Word-RAM sub-procedures used by `l107ChildBuildOpeningSets`
(`L107ChildPrepAlgo.lean`) and `l107ChildRayEndsAndInner` (`L107ChildPrepAlgo2.lean`):

1. `l107MarkSlice`: marks `mask[arr[startOff + t]] := 1` for `t < len` in `O(len + 1)` time.
2. `l107FixupInv`: converts a `+1`-encoded inverse table (`0` for absent, `idx + 1` for present)
   to the exact `List.idxOf` table in `O(N + 1)` time.
3. `l107MarkGammaLabs` & `l107BuildRimMasks`: builds the `0/1` masks of `B.rimN m` and `d.rimS m o`
   directly from `B.words` (`encParts B.parts`) in `O(G.n + B.M.F + 1)` time.
4. `l107MarkCellVE` & `l107ScanSurvCells`: scans `B.cells` and `B.refs` inside `B.words` against
   `outM` and `inTop` to build `outCellV`, `outCellE`, `survKs`, `isInt`, `bdryIdx`, and
   `[nSurv, nBdry]` in `O(∑ |B.cells[k].encode| + 1)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Pure slice and `BandSphere.words` helpers -/

private lemma drop_take_append_one {l : List ℕ} {s t : ℕ} (h : s + t < l.length) :
    (l.drop s).take (t + 1) = (l.drop s).take t ++ [l[s + t]'h] := by
  have ht : t < (l.drop s).length := by simp; wr_omega
  rw [List.take_succ_eq_append_getElem ht, List.getElem_drop]

public lemma l107p_cell_verts_slice {G : Graph} {n : ℕ} (B : BandSphere G n) (k : Fin B.cells.length) :
    let cStart := partStart B.parts (3 + k.1)
    let c := B.cells[k]
    (B.words.drop (cStart + 1 + c.ports.length + 1)).take c.verts.length = c.verts ∧
    (B.words.drop (cStart + 1 + c.ports.length + 1 + c.verts.length + 1)).take c.edges.length =
      c.edges := by
  intro cStart c
  have hlt : 3 + k.1 < B.parts.length := by rw [B.l107p_parts_length]; wr_omega
  have hpart := encParts_drop_take B.parts hlt
  rw [B.l107p_parts_getD_cell k] at hpart
  have hdrop : ∀ a b : ℕ, a + b ≤ c.encode.length →
      (B.words.drop (cStart + a)).take b = (c.encode.drop a).take b := by
    intro a b hab
    have h1 : (B.words.drop (cStart + a)).take b =
        (((B.words.drop cStart).take c.encode.length).drop a).take b := by
      rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by wr_omega)]
    rw [h1, show (B.words.drop cStart).take c.encode.length = c.encode from hpart]
  have hlen := cell_encode_length c
  constructor
  · rw [show cStart + 1 + c.ports.length + 1 = cStart + (2 + c.ports.length) by wr_omega,
      hdrop (2 + c.ports.length) c.verts.length (by wr_omega)]
    simp only [Cell.encode, encList, List.cons_append, List.append_assoc]
    have hd1 : (c.ports.length :: (c.ports ++ c.verts.length :: (c.verts ++ c.edges.length ::
        (c.edges ++ [c.face])))).drop (2 + c.ports.length) =
        c.verts ++ c.edges.length :: (c.edges ++ [c.face]) := by
      rw [show 2 + c.ports.length = (c.ports.length + 1) + 1 by wr_omega, List.drop_succ_cons,
        List.drop_append, List.drop_of_length_le (by wr_omega), List.nil_append,
        show c.ports.length + 1 - c.ports.length = 1 by wr_omega, List.drop_succ_cons, List.drop_zero]
    rw [hd1, List.take_left]
  · rw [show cStart + 1 + c.ports.length + 1 + c.verts.length + 1 =
        cStart + (3 + c.ports.length + c.verts.length) by wr_omega,
      hdrop (3 + c.ports.length + c.verts.length) c.edges.length (by wr_omega)]
    simp only [Cell.encode, encList, List.cons_append, List.append_assoc]
    have hd2 : (c.ports.length :: (c.ports ++ c.verts.length :: (c.verts ++ c.edges.length ::
        (c.edges ++ [c.face])))).drop (3 + c.ports.length + c.verts.length) =
        c.edges ++ [c.face] := by
      rw [show 3 + c.ports.length + c.verts.length = (c.ports.length + c.verts.length + 2) + 1 by wr_omega,
        List.drop_succ_cons, List.drop_append, List.drop_of_length_le (by wr_omega), List.nil_append,
        show c.ports.length + c.verts.length + 2 - c.ports.length = (c.verts.length + 1) + 1 by wr_omega,
        List.drop_succ_cons, List.drop_append, List.drop_of_length_le (by wr_omega), List.nil_append,
        show c.verts.length + 1 - c.verts.length = 1 by wr_omega, List.drop_succ_cons, List.drop_zero]
    rw [hd2, List.take_left]

public lemma l107p_words_len_ge {G : Graph} {n : ℕ} (B : BandSphere G n) :
    B.parts.length + 2 ≤ B.words.length := by
  change B.parts.length + 2 ≤ (encParts B.parts).length
  rw [encParts_length]; wr_omega

public lemma l107p_words_meta_bounds {G : Graph} {n : ℕ} (B : BandSphere G n) :
    partStart B.parts 0 + (1 + 4 * B.M.F) ≤ B.words.length ∧
    partStart B.parts 1 + 3 ≤ B.words.length := by
  have hplen := B.l107p_parts_length
  constructor
  · have h := partStart_add_le B.parts (i := 0) (by wr_omega)
    rw [B.l107p_parts_getD_map, l107p_nodeMap_encode_length] at h
    exact h
  · have h := partStart_add_le B.parts (i := 1) (by wr_omega)
    rw [B.l107p_parts_getD_meta] at h
    simpa [BandSphere.words] using h

public lemma l107p_words_get_start {G : Graph} {n : ℕ} (B : BandSphere G n) {i : ℕ}
    (hi : i ≤ B.parts.length) :
    B.words[i + 1]'(by have := l107p_words_len_ge B; wr_omega) = partStart B.parts i := by
  rw [← List.getD_eq_getElem _ _ (by have := l107p_words_len_ge B; wr_omega)]
  exact encParts_getD_start B.parts hi

public lemma l107p_words_get_F {G : Graph} {n : ℕ} (B : BandSphere G n) :
    B.words[partStart B.parts 0]'(by have := (l107p_words_meta_bounds B).1; wr_omega) = B.M.F := by
  have hb := (l107p_words_meta_bounds B).1
  rw [← List.getD_eq_getElem _ _ (by wr_omega)]
  have h := encParts_getD_part B.parts (i := 0) (j := 0)
    (by rw [B.l107p_parts_length]; wr_omega) (by rw [B.l107p_parts_getD_map, l107p_nodeMap_encode_length]; wr_omega)
  rw [Nat.add_zero, B.l107p_parts_getD_map, l107p_nodeMap_encode_getD_F] at h
  exact h

public lemma l107p_words_get_nc {G : Graph} {n : ℕ} (B : BandSphere G n) :
    B.words[partStart B.parts 1 + 2]'(by have := (l107p_words_meta_bounds B).2; wr_omega) = B.cells.length := by
  have hb := (l107p_words_meta_bounds B).2
  rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
  have h := encParts_getD_part B.parts (i := 1) (j := 2)
    (by rw [B.l107p_parts_length]; wr_omega) (by rw [B.l107p_parts_getD_meta]; simp)
  rw [B.l107p_parts_getD_meta] at h
  exact h

private lemma l107p_markListMask_replicate_valid {N : ℕ} {xs : List ℕ} {X : Set ℕ}
    (hiff : ∀ v < N, v ∈ xs ↔ v ∈ X) :
    (l107MarkListMask (List.replicate N 0) xs).length = N ∧
    (∀ v < N, (l107MarkListMask (List.replicate N 0) xs).getD v 0 = 0 ∨
      (l107MarkListMask (List.replicate N 0) xs).getD v 0 = 1) ∧
    (∀ v < N, (l107MarkListMask (List.replicate N 0) xs).getD v 0 = 1 ↔ v ∈ X) := by
  refine ⟨by rw [l107MarkListMask_length, List.length_replicate], fun v hv => ?_, fun v hv => ?_⟩
  · rw [l107MarkListMask_getD _ _ (by simp [hv])]
    split_ifs
    · exact Or.inr rfl
    · rw [List.getD_eq_getElem _ _ (by simp [hv])]; simp
  · rw [l107MarkListMask_getD _ _ (by simp [hv])]
    split_ifs with hm
    · exact ⟨fun _ => (hiff v hv).mp hm, fun _ => rfl⟩
    · rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
      exact ⟨fun h0 => absurd h0 (by decide), fun hX => absurd ((hiff v hv).mpr hX) hm⟩

public lemma l107p_list_append_singleton_free (p : ℕ) (xs : List ℕ) (x rem : ℕ) (hrem : 0 < rem) :
    Assn.list p xs * Assn.free (p + xs.length) rem =
      Assn.list p xs * (p + xs.length ↦ 0) * Assn.free (p + (xs ++ [x]).length) (rem - 1) := by
  have h1 : rem = 1 + (rem - 1) := by wr_omega
  conv_lhs => rw [h1, Assn.free_add']
  simp only [Assn.free, List.replicate_one, Assn.list_cons, Assn.list_nil, mul_one,
    List.length_append, List.length_singleton, Nat.add_assoc, mul_assoc]

public lemma l107p_list_snoc_eq (p : ℕ) (xs : List ℕ) (x : ℕ) :
    Assn.list p xs * (p + xs.length ↦ x) = Assn.list p (xs ++ [x]) := by
  rw [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one]

/-! ## 2. `l107MarkSlice` -/

@[expose] public section

/-- Mark `mask[arr[startOff + t]] := 1` for `t = 0 .. len - 1`. -/
wram_def l107MarkSlice (arrP, startOff, len, maskP) {
  for t in 0 .. len {
    idx := startOff + t
    x := mem[arrP + idx]
    mem[maskP + x] := 1
  }
  return 0
}

def l107MarkSliceCost (len : ℕ) : ℕ := 50 * len + 30

structure L107MarkSliceInput where
  arr : List ℕ
  startOff : ℕ
  len : ℕ
  mask : List ℕ

def l107MarkSliceSpec (w : ℕ) : Spec L107MarkSliceInput where
  pre := fun s args => ⨆ (pArr : ℕ) (pMask : ℕ),
    ⌜args = [pArr, s.startOff, s.len, pMask] ∧ 1 < 2 ^ w ∧
      s.startOff + s.len ≤ s.arr.length ∧
      (∀ t < s.len, s.arr.getD (s.startOff + t) 0 < s.mask.length) ∧
      pArr + s.arr.length < 2 ^ w ∧ pMask + s.mask.length < 2 ^ w⌝ *
    Assn.list pArr s.arr * Assn.list pMask s.mask
  post := fun s args ret => ⨆ (pArr : ℕ) (pMask : ℕ),
    ⌜args = [pArr, s.startOff, s.len, pMask] ∧ ret = 0⌝ *
    Assn.list pArr s.arr * Assn.list pMask (l107MarkListMask s.mask ((s.arr.drop s.startOff).take s.len))

end

public theorem l107MarkSlice_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107MarkSlice) :
    Meets w p f ((l107MarkSliceSpec w).withCost fun s _ => l107MarkSliceCost s.len) := by
  sep_enter s with hw1 hle hlt hpArr hpMask
  rcases s with ⟨arr, startOff, len, mask⟩
  dsimp only [l107MarkSliceCost] at *
  sep_for (fun t (st : ℕ × ℕ) =>
    ⟨[pArr, startOff, len, pMask, t, st.1, st.2],
     t ≤ len,
     38 * (len - t) + 12,
     [Assn.list pArr arr, Assn.list pMask (l107MarkListMask mask ((arr.drop startOff).take t))]⟩) with st
  · have ht : t < len := by wr_omega
    have hst : startOff + t < arr.length := by wr_omega
    have hxlt : arr[startOff + t]'hst < mask.length := by
      have h := hlt t ht
      rwa [List.getD_eq_getElem _ _ hst] at h
    have hmlen : (l107MarkListMask mask ((arr.drop startOff).take t)).length = mask.length :=
      l107MarkListMask_length _ _
    have hstep : (l107MarkListMask mask ((arr.drop startOff).take t)).set (arr[startOff + t]'hst) 1 =
        l107MarkListMask mask ((arr.drop startOff).take (t + 1)) := by
      rw [drop_take_append_one hst, l107MarkListMask_append_singleton]
    sep_step
    sep_step; (try subst x)
    sep_step
  · sep_step

/-! ## 3. `l107FixupInv` -/

@[expose] public section

/-- Convert a `+1`-encoded inverse table (`0` → `len`, `x > 0` → `x - 1`) in place. -/
wram_def l107FixupInv (invP, N, len) {
  for i in 0 .. N {
    x := mem[invP + i]
    if x == 0 {
      mem[invP + i] := len
    } else {
      mem[invP + i] := x - 1
    }
  }
  return 0
}

def l107FixupInvCost (N : ℕ) : ℕ := 55 * N + 30

def l107FixupInvSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, len) args => ⨆ (pInv : ℕ),
    ⌜args = [pInv, xs.length, len] ∧ 1 < 2 ^ w ∧
      len < 2 ^ w ∧ pInv + xs.length < 2 ^ w⌝ *
    Assn.list pInv xs
  post := fun (xs, len) args ret => ⨆ (pInv : ℕ),
    ⌜args = [pInv, xs.length, len] ∧ ret = 0⌝ *
    Assn.list pInv (xs.map fun x => if x = 0 then len else x - 1)

end

public theorem l107FixupInv_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107FixupInv) :
    Meets w p f ((l107FixupInvSpec w).withCost fun s _ => l107FixupInvCost s.1.length) := by
  sep_enter ⟨xs, len⟩ with hw1 hlen hpInv
  dsimp only [l107FixupInvCost] at *
  let fFn : ℕ → ℕ := fun x => if x = 0 then len else x - 1
  sep_for (fun i (xOld : ℕ) =>
    ⟨[pInv, xs.length, len, i, xOld],
     i ≤ xs.length,
     42 * (xs.length - i) + 12,
     [Assn.list pInv ((xs.map fFn).take i ++ xs.drop i)]⟩) with xOld
  · have hi : i < xs.length := by wr_omega
    have hget : ((xs.map fFn).take i ++ xs.drop i)[i]'(by simp; wr_omega) = xs[i]'hi := by
      rw [getElem_take_append_drop (by simp; wr_omega) (by simp)]
    sep_step; (try subst x); rw [hget]
    sep_step
    · have hf : fFn (xs[i]'hi) = len := by simp [fFn, hcond]
      have hset : ((xs.map fFn).take i ++ xs.drop i).set i len =
          (xs.map fFn).take (i + 1) ++ xs.drop (i + 1) := by
        rw [← hf]
        exact set_take_append_drop (by simp; wr_omega) (by simp) (by simp)
      sep_step
    · have hf : fFn (xs[i]'hi) = xs[i]'hi - 1 := by simp [fFn, hcond]
      have hset : ((xs.map fFn).take i ++ xs.drop i).set i (xs[i]'hi - 1) =
          (xs.map fFn).take (i + 1) ++ xs.drop (i + 1) := by
        rw [← hf]
        exact set_take_append_drop (by simp; wr_omega) (by simp) (by simp)
      sep_step
  · simp only [List.take_of_length_le (by simp : (xs.map fFn).length ≤ xs.length),
      List.drop_of_length_le le_rfl, List.append_nil]
    sep_step

/-! ## 4. `l107MarkGammaLabs` and `l107BuildRimMasks` -/

@[expose] public section

/-- Mark `rimNP[B.words[labOff + B.words[gStart + t]] - 1] := 1` for `t = 0 .. gLen - 1`. -/
wram_def l107MarkGammaLabs (sphP, gStart, gLen, labOff, rimNP) {
  for t in 0 .. gLen {
    gi := gStart + t
    c := mem[sphP + gi]
    li := labOff + c
    lv := mem[sphP + li]
    v := lv - 1
    mem[rimNP + v] := 1
  }
  return 0
}

def l107MarkGammaLabsCost (len : ℕ) : ℕ := 75 * len + 30

structure L107GammaLabsInput where
  G : Graph
  n : ℕ
  B : BandSphere G n
  iM : Fin (3 * n + 2)

def l107MarkGammaLabsSpec (w : ℕ) : Spec L107GammaLabsInput where
  pre := fun s args =>
    let gPart := 3 + 2 * s.B.cells.length + 2 * (3 * s.n + 2) + s.iM.1
    let labOff := partStart s.B.parts 0 + 1 + 3 * s.B.M.F
    ⨆ (pSph : ℕ) (pRimN : ℕ),
      ⌜args = [pSph, partStart s.B.parts gPart, (s.B.Γ s.iM).length, labOff, pRimN] ∧
        1 < 2 ^ w ∧ pSph + s.B.words.length < 2 ^ w ∧ pRimN + s.G.n < 2 ^ w⌝ *
      Assn.list pSph s.B.words * Assn.free pRimN s.G.n
  post := fun s args ret =>
    let gPart := 3 + 2 * s.B.cells.length + 2 * (3 * s.n + 2) + s.iM.1
    let labOff := partStart s.B.parts 0 + 1 + 3 * s.B.M.F
    let gNodes := (s.B.Γ s.iM).map fun c => (s.B.M.lab c).getD 0
    ⨆ (pSph : ℕ) (pRimN : ℕ),
      ⌜args = [pSph, partStart s.B.parts gPart, (s.B.Γ s.iM).length, labOff, pRimN] ∧ ret = 0⌝ *
      Assn.list pSph s.B.words * Assn.list pRimN (l107MarkListMask (List.replicate s.G.n 0) gNodes)

end

public theorem l107MarkGammaLabs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107MarkGammaLabs) :
    Meets w p f ((l107MarkGammaLabsSpec w).withCost fun s _ =>
      l107MarkGammaLabsCost (s.B.Γ s.iM).length) := by
  sep_enter s with hw1 hpSph hpRimN
  rcases s with ⟨G, n, B, iM⟩
  dsimp only [l107MarkGammaLabsCost] at *
  let gPart := 3 + 2 * B.cells.length + 2 * (3 * n + 2) + iM.1
  let labOff := partStart B.parts 0 + 1 + 3 * B.M.F
  let gNodes := (B.Γ iM).map fun c => (B.M.lab c).getD 0
  have hplen := B.l107p_parts_length
  have h0lt : 0 < B.parts.length := by wr_omega
  have hglt : gPart < B.parts.length := by wr_omega
  have hMadd := (l107p_words_meta_bounds B).1
  have hgAdd : partStart B.parts gPart + (B.Γ iM).length ≤ B.words.length := by
    have h := partStart_add_le B.parts hglt
    rw [show B.parts.getD gPart [] = (B.Γ iM).map Fin.val from B.l107p_parts_getD_Gamma iM,
      List.length_map] at h
    exact h
  have hfree : Assn.free pRimN G.n =
      Assn.list pRimN (l107MarkListMask (List.replicate G.n 0) (gNodes.take 0)) := rfl
  sep_apply hfree
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pSph, partStart B.parts gPart, (B.Γ iM).length, labOff, pRimN,
      t, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     t ≤ (B.Γ iM).length,
     62 * ((B.Γ iM).length - t) + 12,
     [Assn.list pSph B.words,
      Assn.list pRimN (l107MarkListMask (List.replicate G.n 0) (gNodes.take t))]⟩) with st
  · have ht : t < (B.Γ iM).length := by wr_omega
    let cF : Fin B.M.F := (B.Γ iM)[t]'ht
    have hc_g : B.words[partStart B.parts gPart + t]'(by wr_omega) = cF.1 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
      have h := encParts_getD_part B.parts hglt (j := t)
        (by rw [show B.parts.getD gPart [] = (B.Γ iM).map Fin.val from B.l107p_parts_getD_Gamma iM,
          List.length_map]; exact ht)
      rw [show B.parts.getD gPart [] = (B.Γ iM).map Fin.val from B.l107p_parts_getD_Gamma iM,
        List.getD_eq_getElem ((B.Γ iM).map Fin.val) 0 (by rw [List.length_map]; exact ht),
        List.getElem_map] at h
      exact h
    obtain ⟨v0, hv0D, hv0Lab⟩ := (B.Γ_lab iM cF (List.getElem_mem ht)).1
    have hv0_lt : v0 < G.n := (B.D_cyc iM).2.2.2.2.1 v0 hv0D
    have hlab_g : B.words[labOff + cF.1]'(by have := cF.2; dsimp only [labOff]; wr_omega) = v0 + 1 := by
      rw [← List.getD_eq_getElem _ 0 (by have := cF.2; dsimp only [labOff]; wr_omega)]
      have h := encParts_getD_part B.parts h0lt (j := 1 + 3 * B.M.F + cF.1)
        (by rw [B.l107p_parts_getD_map, l107p_nodeMap_encode_length]; have := cF.2; wr_omega)
      change (encParts B.parts).getD _ 0 = _
      rw [show labOff + cF.1 = partStart B.parts 0 + (1 + 3 * B.M.F + cF.1) by dsimp only [labOff]; wr_omega,
        h, B.l107p_parts_getD_map, l107p_nodeMap_encode_getD_lab B.M cF, hv0Lab]; rfl
    have hgn_get : gNodes[t]'(by simp [gNodes, ht]) = v0 := by simp [gNodes, cF, hv0Lab]
    have hmlen : (l107MarkListMask (List.replicate G.n 0) (gNodes.take t)).length = G.n := by
      rw [l107MarkListMask_length, List.length_replicate]
    have hstep : (l107MarkListMask (List.replicate G.n 0) (gNodes.take t)).set v0 1 =
        l107MarkListMask (List.replicate G.n 0) (gNodes.take (t + 1)) := by
      rw [List.take_succ_eq_append_getElem (by simp [gNodes, ht]), hgn_get,
        l107MarkListMask_append_singleton]
    sep_step; (try subst gi)
    sep_step; (try subst c); rw [hc_g]
    sep_step; (try subst li)
    sep_step; (try subst lv); rw [hlab_g]
    sep_step
    sep_step
  · rw [List.take_of_length_le (by simp [gNodes])]
    sep_step

@[expose] public section

/-- Build `rimN` and `rimS` masks when `m > 0` from `B.words`. -/
wram_def l107BuildRimMasksPos (markP markGammaP : ℕ) (m, sphP, rimNP, rimSP) {
  p0 := mem[sphP + 1]
  F := mem[sphP + p0]
  labOff := p0 + 1 + 3 * F
  p1 := mem[sphP + 2]
  nc := mem[sphP + (p1 + 2)]
  numParts := mem[sphP]
  numLvls := (numParts - 3 - 2 * nc) / 3
  dPart := 3 + 2 * nc + (m - 1)
  dStart := mem[sphP + (dPart + 1)]
  dEnd := mem[sphP + (dPart + 2)]
  dLen := dEnd - dStart
  tmp := markP(sphP, dStart, dLen, rimSP)
  gPart := 3 + 2 * nc + 2 * numLvls + (m - 1)
  gStart := mem[sphP + (gPart + 1)]
  gEnd := mem[sphP + (gPart + 2)]
  gLen := gEnd - gStart
  tmp := markGammaP(sphP, gStart, gLen, labOff, rimNP)
  return 0
}

def l107BuildRimMasksPosCost (nV F : ℕ) : ℕ := 60 * nV + 85 * F + 200

/-- Build the `0/1` masks of `B.rimN m` at `rimNP` and `d.rimS m o` at `rimSP` from `B.words`. -/
wram_def l107BuildRimMasks (markP posP : ℕ) (m, sphP, rimNP, rimSP) {
  if m == 0 {
    pStart := mem[sphP + 3]
    pEnd := mem[sphP + 4]
    pLen := pEnd - pStart
    tmp := markP(sphP, pStart, pLen, rimNP)
    tmp := markP(sphP, pStart, pLen, rimSP)
  } else {
    tmp := posP(m, sphP, rimNP, rimSP)
  }
  return 0
}

def l107BuildRimMasksCost (nV F : ℕ) : ℕ := 120 * nV + 90 * F + 240

structure L107RimMasksInput where
  G : Graph
  n : ℕ
  B : BandSphere G n
  m : ℕ
  hm : m ≤ 3 * n

def L107RimMaskValid (N : ℕ) (X : Set ℕ) (mask : List ℕ) : Prop :=
  mask.length = N ∧ (∀ v < N, mask.getD v 0 = 0 ∨ mask.getD v 0 = 1) ∧
  (∀ v < N, mask.getD v 0 = 1 ↔ v ∈ X)

def l107BuildRimMasksPosSpec (w : ℕ) : Spec L107RimMasksInput where
  pre := fun s args => ⨆ (pSph : ℕ) (pRimN : ℕ) (pRimS : ℕ),
    ⌜args = [s.m, pSph, pRimN, pRimS] ∧ s.m ≠ 0 ∧ 4 < 2 ^ w ∧
      pSph + s.B.words.length < 2 ^ w ∧
      pRimN + s.G.n < 2 ^ w ∧ pRimS + s.G.n < 2 ^ w⌝ *
    Assn.list pSph s.B.words * Assn.free pRimN s.G.n * Assn.free pRimS s.G.n
  post := fun s args ret => ⨆ (pSph : ℕ) (pRimN : ℕ) (pRimS : ℕ)
      (rimN : List ℕ) (rimS : List ℕ),
    ⌜args = [s.m, pSph, pRimN, pRimS] ∧ ret = 0 ∧
      L107RimMaskValid s.G.n (s.B.rimN s.m) rimN ∧
      L107RimMaskValid s.G.n
        (if s.m = 0 then {v | v ∈ s.B.ports}
         else {v | ∃ h : s.m - 1 < 3 * s.n + 2, v ∈ (s.B.D ⟨s.m - 1, h⟩).verts}) rimS⌝ *
    Assn.list pSph s.B.words * Assn.list pRimN rimN * Assn.list pRimS rimS

def l107BuildRimMasksSpec (w : ℕ) : Spec L107RimMasksInput where
  pre := fun s args => ⨆ (pSph : ℕ) (pRimN : ℕ) (pRimS : ℕ),
    ⌜args = [s.m, pSph, pRimN, pRimS] ∧ 4 < 2 ^ w ∧
      pSph + s.B.words.length < 2 ^ w ∧
      pRimN + s.G.n < 2 ^ w ∧ pRimS + s.G.n < 2 ^ w⌝ *
    Assn.list pSph s.B.words * Assn.free pRimN s.G.n * Assn.free pRimS s.G.n
  post := fun s args ret => ⨆ (pSph : ℕ) (pRimN : ℕ) (pRimS : ℕ)
      (rimN : List ℕ) (rimS : List ℕ),
    ⌜args = [s.m, pSph, pRimN, pRimS] ∧ ret = 0 ∧
      L107RimMaskValid s.G.n (s.B.rimN s.m) rimN ∧
      L107RimMaskValid s.G.n
        (if s.m = 0 then {v | v ∈ s.B.ports}
         else {v | ∃ h : s.m - 1 < 3 * s.n + 2, v ∈ (s.B.D ⟨s.m - 1, h⟩).verts}) rimS⌝ *
    Assn.list pSph s.B.words * Assn.list pRimN rimN * Assn.list pRimS rimS

end

set_option maxHeartbeats 400000 in
public theorem l107BuildRimMasksPos_meets {w : ℕ} {p : Program} {f markP markGammaP : ℕ}
    (hp : p.procs[f]? = some (l107BuildRimMasksPos markP markGammaP))
    (hMark : Meets w p markP ((l107MarkSliceSpec w).withCost fun s _ => l107MarkSliceCost s.len))
    (hGamma : Meets w p markGammaP ((l107MarkGammaLabsSpec w).withCost fun s _ =>
      l107MarkGammaLabsCost (s.B.Γ s.iM).length)) :
    Meets w p f ((l107BuildRimMasksPosSpec w).withCost fun s _ =>
      l107BuildRimMasksPosCost s.G.n s.B.M.F) := by
  sep_enter s with hm0 hw4 hpSph hpRimN hpRimS
  rcases s with ⟨G, n, B, m, hm⟩
  dsimp only [l107BuildRimMasksPosCost] at *
  have hplen := B.l107p_parts_length
  have hwlen_ge := l107p_words_len_ge B
  have hm1 : m - 1 < 3 * n + 2 := by wr_omega
  let iM : Fin (3 * n + 2) := ⟨m - 1, hm1⟩
  obtain ⟨hMadd, h1add⟩ := l107p_words_meta_bounds B
  have hp0_g := l107p_words_get_start B (i := 0) (by wr_omega)
  have hF_g := l107p_words_get_F B
  have hp1_g := l107p_words_get_start B (i := 1) (by wr_omega)
  have hnc_g := l107p_words_get_nc B
  have hnp_g : B.words[0]'(by wr_omega) = B.parts.length := by
    rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact encParts_getD_zero B.parts
  have hnl_eq : (B.parts.length - 3 - 2 * B.cells.length) / 3 = 3 * n + 2 := by wr_omega
  let dPart := 3 + 2 * B.cells.length + (m - 1)
  let gPart := 3 + 2 * B.cells.length + 2 * (3 * n + 2) + (m - 1)
  have hdlt : dPart < B.parts.length := by wr_omega
  have hglt : gPart < B.parts.length := by wr_omega
  have hdStart_g := l107p_words_get_start B (i := dPart) (by wr_omega)
  have hdEnd_g := l107p_words_get_start B (i := dPart + 1) (by wr_omega)
  have hdSucc : partStart B.parts (dPart + 1) = partStart B.parts dPart + (B.D iM).verts.length := by
    have h := partStart_succ B.parts hdlt
    rwa [show B.parts.getD dPart [] = (B.D iM).verts from B.l107p_parts_getD_Dverts iM] at h
  have hdAdd : partStart B.parts dPart + (B.D iM).verts.length ≤ B.words.length := by
    have h := partStart_add_le B.parts hdlt
    rwa [show B.parts.getD dPart [] = (B.D iM).verts from B.l107p_parts_getD_Dverts iM] at h
  have hdSlice : (B.words.drop (partStart B.parts dPart)).take (B.D iM).verts.length = (B.D iM).verts := by
    have h := encParts_drop_take B.parts hdlt
    rwa [show B.parts.getD dPart [] = (B.D iM).verts from B.l107p_parts_getD_Dverts iM] at h
  have hdLen_le := B.l107p_D_verts_length_le iM
  have hdVert_lt : ∀ t < (B.D iM).verts.length, B.words.getD (partStart B.parts dPart + t) 0 < G.n := by
    intro t ht
    have h := encParts_getD_part B.parts hdlt (j := t)
      (by rw [show B.parts.getD dPart [] = (B.D iM).verts from B.l107p_parts_getD_Dverts iM]; exact ht)
    rw [show B.parts.getD dPart [] = (B.D iM).verts from B.l107p_parts_getD_Dverts iM,
      List.getD_eq_getElem _ _ ht] at h
    exact h ▸ (B.D_cyc iM).2.2.2.2.1 _ (List.getElem_mem ht)
  have hgStart_g := l107p_words_get_start B (i := gPart) (by wr_omega)
  have hgEnd_g := l107p_words_get_start B (i := gPart + 1) (by wr_omega)
  have hgSucc : partStart B.parts (gPart + 1) = partStart B.parts gPart + (B.Γ iM).length := by
    have h := partStart_succ B.parts hglt
    rw [show B.parts.getD gPart [] = (B.Γ iM).map Fin.val from B.l107p_parts_getD_Gamma iM,
      List.length_map] at h
    exact h
  have hgLen_le := B.l107p_Gamma_length_le iM
  have h3F : 3 * B.M.F < 2 ^ w := by wr_omega
  have h2nc : 2 * B.cells.length < 2 ^ w := by wr_omega
  have h2nl : 2 * (3 * n + 2) < 2 ^ w := by wr_omega
  have hdp_fit : dPart + 2 < 2 ^ w := by wr_omega
  have hgp_fit : gPart + 2 < 2 ^ w := by wr_omega
  sep_step; (try subst p0); rw [hp0_g]
  sep_step; (try subst F); rw [hF_g]
  sep_step; (try subst labOff)
  sep_step; (try subst p1); rw [hp1_g]
  sep_step; (try subst nc); rw [hnc_g]
  sep_step; (try subst numParts); rw [hnp_g]
  sep_step; (try subst numLvls); rw [hnl_eq]
  sep_step; (try subst dPart_1)
  sep_step; (try subst dStart); rw [hdStart_g]
  sep_step; (try subst dEnd); rw [hdEnd_g]
  sep_step; (try subst dLen)
  rw [show partStart B.parts (dPart + 1) - partStart B.parts dPart = (B.D iM).verts.length by wr_omega]
  have hfreeS : Assn.free pRimS G.n = Assn.list pRimS (List.replicate G.n 0) := rfl
  sep_apply hfreeS
  sep_step from (⟨B.words, partStart B.parts dPart, (B.D iM).verts.length, List.replicate G.n 0⟩ : L107MarkSliceInput)
  rw [hdSlice]
  clear hp0_g hF_g hp1_g hnp_g hnl_eq hdStart_g hdEnd_g hdSucc hdAdd hdSlice hdVert_lt hfreeS
  sep_step; (try subst gPart_1)
  sep_step; (try subst gStart); rw [hgStart_g]
  sep_step; (try subst gEnd); rw [hgEnd_g]
  sep_step; (try subst gLen)
  rw [show partStart B.parts (gPart + 1) - partStart B.parts gPart = (B.Γ iM).length by wr_omega]
  sep_step from (⟨G, n, B, iM⟩ : L107GammaLabsInput)
  clear hgStart_g hgEnd_g hgSucc
  let gNodes : List ℕ := (B.Γ iM).map fun c => (B.M.lab c).getD 0
  have hvalN : L107RimMaskValid G.n (B.rimN m) (l107MarkListMask (List.replicate G.n 0) gNodes) := by
    refine l107p_markListMask_replicate_valid fun v _ => ?_
    rw [B.l107p_rimN_iff_Gamma hm0 hm1 v]
    constructor
    · intro hv
      obtain ⟨c, hc, hce⟩ := List.mem_map.mp hv
      obtain ⟨v', _, hv'lab⟩ := (B.Γ_lab iM c hc).1
      rw [hv'lab] at hce; simp at hce; subst hce
      exact ⟨c, hc, hv'lab⟩
    · rintro ⟨c, hc, hlab⟩
      exact List.mem_map.mpr ⟨c, hc, by simp [hlab]⟩
  have hvalS : L107RimMaskValid G.n (if m = 0 then {v | v ∈ B.ports}
      else {v | ∃ h : m - 1 < 3 * n + 2, v ∈ (B.D ⟨m - 1, h⟩).verts})
      (l107MarkListMask (List.replicate G.n 0) (B.D iM).verts) := by
    refine l107p_markListMask_replicate_valid fun v _ => ?_
    rw [ite_eq_right hm0]
    exact ⟨fun hv => ⟨hm1, hv⟩, fun ⟨_, hv⟩ => hv⟩
  dsimp only [l107MarkSliceCost, l107MarkGammaLabsCost]
  generalize l107MarkListMask (List.replicate G.n 0) gNodes = rimNOut at hvalN ⊢
  generalize l107MarkListMask (List.replicate G.n 0) (B.D iM).verts = rimSOut at hvalS ⊢
  sep_step

public theorem l107BuildRimMasks_meets {w : ℕ} {p : Program} {f markP posP : ℕ}
    (hp : p.procs[f]? = some (l107BuildRimMasks markP posP))
    (hMark : Meets w p markP ((l107MarkSliceSpec w).withCost fun s _ => l107MarkSliceCost s.len))
    (hPos : Meets w p posP ((l107BuildRimMasksPosSpec w).withCost fun s _ =>
      l107BuildRimMasksPosCost s.G.n s.B.M.F)) :
    Meets w p f ((l107BuildRimMasksSpec w).withCost fun s _ =>
      l107BuildRimMasksCost s.G.n s.B.M.F) := by
  sep_enter s with hw4 hpSph hpRimN hpRimS
  rcases s with ⟨G, n, B, m, hm⟩
  dsimp only [l107BuildRimMasksCost] at *
  have hplen := B.l107p_parts_length
  have hwlen_ge := l107p_words_len_ge B
  sep_step
  · subst hcond
    have h2lt : 2 < B.parts.length := by wr_omega
    have hs2 := l107p_words_get_start B (i := 2) (by wr_omega)
    have hs3 := l107p_words_get_start B (i := 3) (by wr_omega)
    have hsucc : partStart B.parts 3 = partStart B.parts 2 + B.ports.length := by
      have h := partStart_succ B.parts h2lt
      rwa [B.l107p_parts_getD_ports] at h
    have hadd_le : partStart B.parts 2 + B.ports.length ≤ B.words.length := by
      have h := partStart_add_le B.parts h2lt
      rwa [B.l107p_parts_getD_ports] at h
    have hslice : (B.words.drop (partStart B.parts 2)).take B.ports.length = B.ports := by
      have h := encParts_drop_take B.parts h2lt
      rwa [B.l107p_parts_getD_ports] at h
    have hports_len := B.l107p_ports_length_le
    have hports_lt : ∀ t < B.ports.length, B.words.getD (partStart B.parts 2 + t) 0 < G.n := by
      intro t ht
      have heq := encParts_getD_part B.parts h2lt (j := t) (by rw [B.l107p_parts_getD_ports]; exact ht)
      rw [B.l107p_parts_getD_ports, List.getD_eq_getElem _ _ ht] at heq
      exact heq ▸ B.l107p_ports_lt _ (List.getElem_mem ht)
    sep_step; sep_step; (try subst pStart); rw [hs2]
    sep_step; sep_step; (try subst pEnd); rw [hs3]
    sep_step; sep_step; (try subst pLen)
    rw [show partStart B.parts 3 - partStart B.parts 2 = B.ports.length by wr_omega]
    have hfreeN : Assn.free pRimN G.n = Assn.list pRimN (List.replicate G.n 0) := rfl
    have hfreeS : Assn.free pRimS G.n = Assn.list pRimS (List.replicate G.n 0) := rfl
    sep_apply hfreeN; sep_apply hfreeS
    sep_step
    sep_step from (⟨B.words, partStart B.parts 2, B.ports.length, List.replicate G.n 0⟩ : L107MarkSliceInput)
    sep_step from (⟨B.words, partStart B.parts 2, B.ports.length, List.replicate G.n 0⟩ : L107MarkSliceInput)
    rw [hslice]
    have hvalN : L107RimMaskValid G.n (B.rimN 0) (l107MarkListMask (List.replicate G.n 0) B.ports) :=
      l107p_markListMask_replicate_valid fun v _ => by simp [BandSphere.rimN]
    have hvalS : L107RimMaskValid G.n (if (0 : ℕ) = 0 then {v | v ∈ B.ports}
        else {v | ∃ h : 0 - 1 < 3 * n + 2, v ∈ (B.D ⟨0 - 1, h⟩).verts})
        (l107MarkListMask (List.replicate G.n 0) B.ports) :=
      l107p_markListMask_replicate_valid fun v _ => by simp
    dsimp only [l107MarkSliceCost]
    sep_step
  · sep_step from (⟨G, n, B, m, hm⟩ : L107RimMasksInput)
    dsimp only [l107BuildRimMasksPosCost]
    sep_step

/-! ## 5. `l107MarkCellVE` and `l107ScanSurvCells` -/

@[expose] public section

/-- Mark all vertices and edges of `B.cells[k]` in `outCellVP` and `outCellEP` from `B.words`. -/
wram_def l107MarkCellVE (markP : ℕ) (sphP, k, outCellVP, outCellEP) {
  cIdx := 4 + k
  cStart := mem[sphP + cIdx]
  pLen := mem[sphP + cStart]
  vBase := cStart + 1 + pLen
  vLen := mem[sphP + vBase]
  tmp := markP(sphP, vBase + 1, vLen, outCellVP)
  eBase := vBase + 1 + vLen
  eLen := mem[sphP + eBase]
  tmp := markP(sphP, eBase + 1, eLen, outCellEP)
  return 0
}

def l107MarkCellVECost (cEncLen : ℕ) : ℕ := 55 * cEncLen + 100

structure L107MarkCellVEInput where
  G : Graph
  n : ℕ
  B : BandSphere G n
  k : Fin B.cells.length
  maskV : List ℕ
  maskE : List ℕ

def l107MarkCellVESpec (w : ℕ) : Spec L107MarkCellVEInput where
  pre := fun s args => ⨆ (pSph : ℕ) (pOutV : ℕ) (pOutE : ℕ),
    ⌜args = [pSph, s.k.1, pOutV, pOutE] ∧ 4 < 2 ^ w ∧
      s.maskV.length = s.G.n ∧ s.maskE.length = s.G.m ∧
      pSph + s.B.words.length < 2 ^ w ∧
      pOutV + s.G.n < 2 ^ w ∧ pOutE + s.G.m < 2 ^ w⌝ *
    Assn.list pSph s.B.words * Assn.list pOutV s.maskV * Assn.list pOutE s.maskE
  post := fun s args ret => ⨆ (pSph : ℕ) (pOutV : ℕ) (pOutE : ℕ),
    ⌜args = [pSph, s.k.1, pOutV, pOutE] ∧ ret = 0⌝ *
    Assn.list pSph s.B.words *
    Assn.list pOutV (l107MarkListMask s.maskV s.B.cells[s.k].verts) *
    Assn.list pOutE (l107MarkListMask s.maskE s.B.cells[s.k].edges)

end

public theorem l107MarkCellVE_meets {w : ℕ} {p : Program} {f markP : ℕ}
    (hp : p.procs[f]? = some (l107MarkCellVE markP))
    (hMark : Meets w p markP ((l107MarkSliceSpec w).withCost fun s _ => l107MarkSliceCost s.len)) :
    Meets w p f ((l107MarkCellVESpec w).withCost fun s _ =>
      l107MarkCellVECost s.B.cells[s.k].encode.length) := by
  sep_enter s with hw4 hmvL hmeL hpSph hpOutV hpOutE
  rcases s with ⟨G, n, B, ck, maskV, maskE⟩
  dsimp only [l107MarkCellVECost] at *
  have hplen := B.l107p_parts_length
  have hwlen_ge := l107p_words_len_ge B
  have hclt : 3 + ck.1 < B.parts.length := by have := ck.2; wr_omega
  have hclen := cell_encode_length B.cells[ck]
  have hcStart_g : B.words[4 + ck.1]'(by wr_omega) = partStart B.parts (3 + ck.1) := by
    have := l107p_words_get_start B (i := 3 + ck.1) (by wr_omega)
    simpa [show 3 + ck.1 + 1 = 4 + ck.1 by wr_omega] using this
  have hcAdd : partStart B.parts (3 + ck.1) + B.cells[ck].encode.length ≤ B.words.length := by
    have h := partStart_add_le B.parts hclt
    rwa [B.l107p_parts_getD_cell ck] at h
  have hpLen_g : B.words[partStart B.parts (3 + ck.1)]'(by wr_omega) = B.cells[ck].ports.length := by
    rw [← List.getD_eq_getElem _ _ (by wr_omega)]
    have h := encParts_getD_part B.parts hclt (j := 0) (by rw [B.l107p_parts_getD_cell ck]; wr_omega)
    rw [Nat.add_zero, B.l107p_parts_getD_cell ck, l107p_cell_encode_getD_portsLen] at h; exact h
  have hvLen_g : B.words[partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length]'(by wr_omega) =
      B.cells[ck].verts.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
    have h := encParts_getD_part B.parts hclt (j := 1 + B.cells[ck].ports.length)
      (by rw [B.l107p_parts_getD_cell ck]; wr_omega)
    change (encParts B.parts).getD _ 0 = _
    rw [show partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length =
        partStart B.parts (3 + ck.1) + (1 + B.cells[ck].ports.length) by wr_omega,
      h, B.l107p_parts_getD_cell ck, l107p_cell_encode_getD_vertsLen]
  have heLen_g : B.words[partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length + 1 +
      B.cells[ck].verts.length]'(by wr_omega) = B.cells[ck].edges.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
    have h := encParts_getD_part B.parts hclt
      (j := 2 + B.cells[ck].ports.length + B.cells[ck].verts.length)
      (by rw [B.l107p_parts_getD_cell ck]; wr_omega)
    change (encParts B.parts).getD _ 0 = _
    rw [show partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length + 1 +
          B.cells[ck].verts.length =
        partStart B.parts (3 + ck.1) + (2 + B.cells[ck].ports.length + B.cells[ck].verts.length) by wr_omega,
      h, B.l107p_parts_getD_cell ck, l107p_cell_encode_getD_edgesLen]
  obtain ⟨hvSlice, heSlice⟩ := l107p_cell_verts_slice B ck
  have hv_lt : ∀ t < B.cells[ck].verts.length,
      B.words.getD (partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length + 1 + t) 0 <
        maskV.length := by
    intro t ht
    have h := encParts_getD_part B.parts hclt (j := 2 + B.cells[ck].ports.length + t)
      (by rw [B.l107p_parts_getD_cell ck]; wr_omega)
    change (encParts B.parts).getD _ 0 < _
    rw [show partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length + 1 + t =
        partStart B.parts (3 + ck.1) + (2 + B.cells[ck].ports.length + t) by wr_omega,
      h, B.l107p_parts_getD_cell ck, l107p_cell_encode_getD_vert _ ht, hmvL]
    exact (B.cell_nd _ (List.getElem_mem ck.2)).2.2 _ (List.getElem_mem ht)
  have he_lt : ∀ t < B.cells[ck].edges.length,
      B.words.getD (partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length + 1 +
        B.cells[ck].verts.length + 1 + t) 0 < maskE.length := by
    intro t ht
    have h := encParts_getD_part B.parts hclt
      (j := 3 + B.cells[ck].ports.length + B.cells[ck].verts.length + t)
      (by rw [B.l107p_parts_getD_cell ck]; wr_omega)
    change (encParts B.parts).getD _ 0 < _
    rw [show partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length + 1 +
          B.cells[ck].verts.length + 1 + t =
        partStart B.parts (3 + ck.1) + (3 + B.cells[ck].ports.length + B.cells[ck].verts.length + t) by wr_omega,
      h, B.l107p_parts_getD_cell ck, l107p_cell_encode_getD_edge _ ht, hmeL]
    exact (B.cell_edges _ (List.getElem_mem ck.2) _ (List.getElem_mem ht)).1
  sep_step; (try subst cIdx)
  sep_step; (try subst cStart); rw [hcStart_g]
  sep_step; (try subst pLen); rw [hpLen_g]
  sep_step; (try subst vBase)
  sep_step; (try subst vLen); rw [hvLen_g]
  sep_step from (⟨B.words, partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length + 1,
    B.cells[ck].verts.length, maskV⟩ : L107MarkSliceInput)
  rw [hvSlice]
  sep_step; (try subst eBase)
  sep_step; (try subst eLen); rw [heLen_g]
  sep_step from (⟨B.words, partStart B.parts (3 + ck.1) + 1 + B.cells[ck].ports.length + 1 +
    B.cells[ck].verts.length + 1, B.cells[ck].edges.length, maskE⟩ : L107MarkSliceInput)
  rw [heSlice]
  dsimp only [l107MarkSliceCost]
  sep_step


end MinorDecomp

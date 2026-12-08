module

public import MinorDecomp.Torso.Lemma71Math
public import MinorDecomp.Torso.TorsoBuildAlgo
public import MinorDecomp.Society.OrderedBagsParts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Helper Word-RAM procedures for Lemma 7.1 (`Lemma71Procs`)

This file implements and verifies the scanning, base-map restriction, and vortex-edge collection
subroutines used by **Lemma 7.1** (`Lemma71Algo.lean`). Every loop is flat (single `while`), keeping
every specification and proof short and fast to check.

1. `l71AppendUnseen`: deduplicating append into an output array via a `0/1` mark array.
2. `l71CountSurv`: counts surviving society vertices (`markZ[v] == 0`) of a vortex.
3. `l71SkipVortex`: parses one `Vortex.encode`, writing `(vPtr, ePtr, bPtr, faceVal)` into
   `infoPtr[0..3]` and returning `vp + W.encode.length`.
4. `l71ScanVortices`: walks all vortices of `E₀`, folds discarded vortices (`< 4` surviving society
   vertices) into `(A', markA')`, and records `(survPtrs, vFaces)` for surviving vortices (`≥ 4`).
5. `l71BuildBaseQuery` & `l71BuildRestMap`: constructs `G_base` of candidate real edges of
   `E₀.map`, then after `markQueryEdgesInF` builds `(baseMapRestrict E₀.map A' F).encode`.
6. `l71CollectOneVortEdges`, `l71CollectVortEdges`, `l71CopyMarkedSlice`, `l71CopyMarkedEdges`:
   collects surviving-vortex edges outside `Z` into `G_vort` and copies edges present in `F_graph`
   into `G_vortF` with per-vortex slices `[vfStart[k], vfEnd[k])`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Shared array / list / encoding helpers -/

lemma l71_getD_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := List.getD_eq_getElem l 0 hi

lemma l71_getD_set {l : List ℕ} {i j v : ℕ} (hi : i < l.length) :
    (l.set i v).getD j 0 = if j = i then v else l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [l71_getD_lt (by simpa using hj), l71_getD_lt hj, List.getElem_set]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : i ≠ j := Ne.symm hji
      simp [hji, hne]
  · have hne : j ≠ i := by wr_omega
    rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]
    simp [hne]

lemma l71_block_split (a k m : ℕ) :
    Assn.block a (k + m) = Assn.block a k * Assn.block (a + k) m :=
  Assn.block_add a k m

lemma l71_block_add_eq {a b k m : ℕ} (h : b = a + k) :
    Assn.block a k * Assn.block b m = Assn.block a (k + m) := by
  subst h; exact (Assn.block_add a k m).symm

lemma l71_list_of_block (a n : ℕ) :
    Assn.block a n ≤ ⨆ l : List ℕ, ⌜l.length = n⌝ * Assn.list a l :=
  Assn.block_le_iff.mpr fun l hl => by
    refine Assn.le_iSup_of l ?_
    rw [Assn.pure_of_holds hl, one_mul]

/-- Word offset of vortex `i` inside `vs.flatMap Vortex.encode`. -/
def l71VortOff (vs : List Vortex) (i : ℕ) : ℕ :=
  ((vs.take i).flatMap Vortex.encode).length

lemma l71VortOff_succ {vs : List Vortex} {i : ℕ} (hi : i < vs.length) :
    l71VortOff vs (i + 1) = l71VortOff vs i + (vs[i]'hi).encode.length := by
  unfold l71VortOff
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.flatMap_append, List.flatMap_singleton, List.length_append]

lemma l71VortOff_le {vs : List Vortex} {i : ℕ} :
    l71VortOff vs i ≤ (vs.flatMap Vortex.encode).length := by
  unfold l71VortOff
  have h : vs = vs.take i ++ vs.drop i := (List.take_append_drop i vs).symm
  conv_rhs => rw [h, List.flatMap_append, List.length_append]
  wr_omega

lemma l71_vortices_split (p : ℕ) {vs : List Vortex} {i : ℕ} (hi : i < vs.length) :
    Assn.list p (vs.flatMap Vortex.encode) =
      Assn.list p ((vs.take i).flatMap Vortex.encode) *
      Assn.list (p + l71VortOff vs i) (vs[i]'hi).encode *
      Assn.list (p + l71VortOff vs i + (vs[i]'hi).encode.length)
        ((vs.drop (i + 1)).flatMap Vortex.encode) := by
  have hsplit : vs = vs.take i ++ [vs[i]'hi] ++ vs.drop (i + 1) := by
    calc vs = vs.take i ++ vs[i]'hi :: vs.drop (i + 1) := by
          rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
      _ = vs.take i ++ [vs[i]'hi] ++ vs.drop (i + 1) := by simp
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_singleton, Assn.list_append, List.length_append,
    l71VortOff, Nat.add_assoc]

lemma l71_vortex_encode_split (vp : ℕ) (W : Vortex) :
    Assn.list vp W.encode =
      (vp ↦ W.sites.length) *
      Assn.list (vp + 1) W.sites *
      (vp + 1 + W.sites.length ↦ W.verts.length) *
      Assn.list (vp + 1 + W.sites.length + 1) W.verts *
      (vp + 1 + W.sites.length + 1 + W.verts.length ↦ W.edges.length) *
      Assn.list (vp + 1 + W.sites.length + 1 + W.verts.length + 1) (edgeCells W.edges) *
      (vp + 1 + W.sites.length + 1 + W.verts.length + 1 + (W.edges.length + W.edges.length) ↦
        W.bags.length) *
      Assn.list
        (vp + 1 + W.sites.length + 1 + W.verts.length + 1 + (W.edges.length + W.edges.length) + 1)
        (W.bags.flatMap encList) *
      (vp + 1 + W.sites.length + 1 + W.verts.length + 1 + (W.edges.length + W.edges.length) + 1 +
        (W.bags.flatMap encList).length ↦ W.face) := by
  have hec : (edgeCells W.edges).length = W.edges.length + W.edges.length := length_edgeCells W.edges
  have h1 : encPairs W.edges = W.edges.length :: edgeCells W.edges := rfl
  simp only [Vortex.encode, encList, encLists, h1, Assn.list_append, Assn.list_cons,
    List.length_append, List.length_cons, hec, Nat.add_assoc]
  ac_rfl

lemma l71_vortex_encode_len_eq (W : Vortex) :
    W.encode.length =
      1 + W.sites.length + 1 + W.verts.length + 1 + (W.edges.length + W.edges.length) + 1 +
        (W.bags.flatMap encList).length + 1 := by
  have hec : (edgeCells W.edges).length = W.edges.length + W.edges.length := length_edgeCells W.edges
  have h1 : encPairs W.edges = W.edges.length :: edgeCells W.edges := rfl
  simp only [Vortex.encode, encList, encLists, h1, List.length_append, List.length_cons,
    List.length_nil, hec]
  wr_omega

lemma l71_vortex_bags_len_le_enc (W : Vortex) : W.bags.length ≤ W.encode.length := by
  have hb : W.bags.length ≤ (W.bags.flatMap encList).length := by
    induction W.bags with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatMap_cons, encList, List.length_append, List.length_cons]
      wr_omega
  have hl := l71_vortex_encode_len_eq W
  wr_omega

lemma l71_vortex_sites_len_le_enc (W : Vortex) : W.sites.length ≤ W.encode.length := by
  have := l71_vortex_encode_len_eq W; wr_omega

lemma l71_vortex_verts_len_le_enc (W : Vortex) : W.verts.length ≤ W.encode.length := by
  have := l71_vortex_encode_len_eq W; wr_omega

lemma l71_vortex_edges_len_le_enc (W : Vortex) : W.edges.length ≤ W.encode.length := by
  have := l71_vortex_encode_len_eq W; wr_omega

lemma l71_edgeCells_getElem_even {es : List (ℕ × ℕ)} {e : ℕ} (he : e < es.length) :
    (edgeCells es)[e + e]'(by rw [length_edgeCells]; wr_omega) = (es[e]'he).1 := by
  induction es generalizing e with
  | nil => simp at he
  | cons p ps ih =>
    cases e with
    | zero => simp [edgeCells]
    | succ e' =>
      have h' : e' < ps.length := by simpa using he
      have hcons : edgeCells (p :: ps) = p.1 :: p.2 :: edgeCells ps := rfl
      have hidx : e' + 1 + (e' + 1) = (e' + e') + 2 := by wr_omega
      simp only [hcons, hidx, List.getElem_cons_succ]
      exact ih h'

lemma l71_edgeCells_getElem_odd {es : List (ℕ × ℕ)} {e : ℕ} (he : e < es.length) :
    (edgeCells es)[e + e + 1]'(by rw [length_edgeCells]; wr_omega) = (es[e]'he).2 := by
  induction es generalizing e with
  | nil => simp at he
  | cons p ps ih =>
    cases e with
    | zero => simp [edgeCells]
    | succ e' =>
      have h' : e' < ps.length := by simpa using he
      have hcons : edgeCells (p :: ps) = p.1 :: p.2 :: edgeCells ps := rfl
      have hidx : e' + 1 + (e' + 1) + 1 = (e' + e' + 1) + 2 := by wr_omega
      simp only [hcons, hidx, List.getElem_cons_succ]
      exact ih h'

lemma l71_baseMap_encode_split (p : ℕ) (M : BaseMap) :
    Assn.list p M.encode =
      (p ↦ M.F) *
      Assn.list (p + 1) (List.ofFn fun x : Fin M.F => (M.t0 x : ℕ)) *
      Assn.list (p + 1 + M.F) (List.ofFn fun x : Fin M.F => (M.t1 x : ℕ)) *
      Assn.list (p + 1 + M.F + M.F) (List.ofFn fun x : Fin M.F => (M.t2 x : ℕ)) *
      Assn.list (p + 1 + M.F + M.F + M.F) (List.ofFn fun x : Fin M.F => labCode (M.lab x)) *
      Assn.list (p + 1 + M.F + M.F + M.F + M.F) (List.ofFn fun x : Fin M.F => (M.real x).toNat) := by
  simp only [BaseMap.encode, NodeMap.encode, Map.encode, List.cons_append, Assn.list_append,
    Assn.list_cons, List.length_append, List.length_ofFn, Nat.add_assoc]
  ac_rfl

/-- Surviving vortex indices in `vs` relative to `markZ`. -/
def l71SurvFin (vs : List Vortex) (markZ : List ℕ) : List (Fin vs.length) :=
  (List.finRange vs.length).filter fun i => decide (4 ≤ (survIdxL vs[i] markZ).length)

lemma l71_survIdxL_len_eq_filter (W : Vortex) (markZ : List ℕ) :
    (survIdxL W markZ).length =
      (W.sites.filter fun v => decide (markZ.getD v 0 = 0)).length := by
  have hm : (survIdxL W markZ).map (fun j => W.sites.getD j 0) =
      W.sites.filter (fun v => decide (markZ.getD v 0 = 0)) := by
    have hsites : W.sites = (List.range W.sites.length).map (fun j => W.sites.getD j 0) := by
      apply List.ext_getElem (by simp)
      intro k hk1 _
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hk1]
    conv_rhs => rw [hsites]
    rw [List.filter_map]; rfl
  rw [← hm, List.length_map]

/-! ## 1. `l71AppendUnseen` -/

/-- Append elements of `src[0..k)` whose entry in `mark` is `0` into `out` starting at `outCnt`,
setting `mark[v] := 1` for each appended element, and return the new `outCnt`. -/
wram_def l71AppendUnseen (srcPtr, k, markPtr, outPtr, outCnt) {
  i := 0
  while i < k {
    v := mem[srcPtr + i]
    if mem[markPtr + v] == 0 {
      mem[markPtr + v] := 1
      mem[outPtr + outCnt] := v
      outCnt := outCnt + 1
    }
    v := 0
    i := i + 1
  }
  return outCnt
}

structure L71AppendUnseenInput where
  src : List ℕ
  mark : List ℕ
  outPref : List ℕ
  outCap : ℕ

def l71AppendUnseenSpec (w : ℕ) : Spec L71AppendUnseenInput where
  pre := fun s args => ⨆ (srcPtr : ℕ) (markPtr : ℕ) (outPtr : ℕ),
    ⌜args = [srcPtr, s.src.length, markPtr, outPtr, s.outPref.length] ∧
      (∀ v ∈ s.src, v < s.mark.length) ∧
      s.outPref.Nodup ∧
      (∀ v ∈ s.outPref, v < s.mark.length) ∧
      (∀ v < s.mark.length, s.mark.getD v 0 ≠ 0 ↔ v ∈ s.outPref) ∧
      s.mark.length ≤ s.outCap ∧
      srcPtr + s.src.length < 2 ^ w ∧
      markPtr + s.mark.length < 2 ^ w ∧
      outPtr + s.outCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list srcPtr s.src *
    Assn.list markPtr s.mark *
    Assn.list outPtr s.outPref *
    Assn.block (outPtr + s.outPref.length) (s.outCap - s.outPref.length)
  post := fun s args newCnt => ⨆ (srcPtr : ℕ) (markPtr : ℕ) (outPtr : ℕ)
      (mark' : List ℕ) (out' : List ℕ),
    ⌜args = [srcPtr, s.src.length, markPtr, outPtr, s.outPref.length] ∧
      newCnt = out'.length ∧
      mark'.length = s.mark.length ∧
      out'.Nodup ∧
      out'.length ≤ s.outCap ∧
      (∀ v ∈ out', v < s.mark.length) ∧
      out'.toFinset = s.outPref.toFinset ∪ s.src.toFinset ∧
      (∀ v < s.mark.length, mark'.getD v 0 ≠ 0 ↔ v ∈ out')⌝ *
    Assn.list srcPtr s.src *
    Assn.list markPtr mark' *
    Assn.list outPtr out' *
    Assn.block (outPtr + out'.length) (s.outCap - out'.length)

theorem l71AppendUnseen_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l71AppendUnseen) :
    Meets w p f ((l71AppendUnseenSpec w).withCost fun s _ => 70 * s.src.length + 30) := by
  sep_enter s with hsrc hnd0 hout0 hm0 hcap hsrcF hmF houtF hw1
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × List ℕ =>
      let i := st.1; let mk := st.2.1; let out := st.2.2
      ⟨[srcPtr, s.src.length, markPtr, outPtr, out.length, i, 0],
        i ≤ s.src.length ∧ mk.length = s.mark.length ∧ out.Nodup ∧
          (∀ v ∈ out, v < s.mark.length) ∧
          out.toFinset = s.outPref.toFinset ∪ (s.src.take i).toFinset ∧
          (∀ v < s.mark.length, mk.getD v 0 ≠ 0 ↔ v ∈ out),
        60 * (s.src.length - i) + 15,
        [Assn.list srcPtr s.src,
         Assn.list markPtr mk,
         Assn.list outPtr out,
         Assn.block (outPtr + out.length) (s.outCap - out.length)]⟩)
    (fun st => s.src.length - st.1)
    from (0, s.mark, s.outPref) with ⟨i, mk, out⟩
  · have hi_lt : i < s.src.length := hcond
    have hv_lt : s.src[i] < s.mark.length := hsrc _ (List.getElem_mem hi_lt)
    have htake : (s.src.take (i + 1)).toFinset = (s.src.take i).toFinset ∪ {s.src[i]} := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
        List.toFinset_append]
      simp
    sep_step with hv_eq; subst hv_eq -- v := mem[srcPtr + i]
    sep_step -- if mem[markPtr + v] == 0
    · have hv_not : s.src[i] ∉ out := fun hmem =>
        ((hinv_5 _ hv_lt).mpr hmem) (by rw [l71_getD_lt (by wr_omega)]; exact hcond_1)
      have hout_lt_m : out.length < s.mark.length := by
        rw [← List.toFinset_card_of_nodup hinv_2]
        have hsub : insert s.src[i] out.toFinset ⊆ Finset.range s.mark.length := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_range.mpr hv_lt
          · exact Finset.mem_range.mpr (hinv_3 x (List.mem_toFinset.mp hx))
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simpa using hv_not), Finset.card_range] at hcard
        wr_omega
      have hrem_split : s.outCap - out.length = 1 + (s.outCap - (out.length + 1)) := by wr_omega
      rw [hrem_split]
      sep_apply l71_block_split (outPtr + out.length) 1 (s.outCap - (out.length + 1))
      sep_apply l71_list_of_block (outPtr + out.length) 1
      rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨z, rfl⟩
      sep_apply Assn.list_singleton (outPtr + out.length) z
      sep_step; sep_step; sep_step; sep_step -- seq_assoc; store mark; store out; outCnt++
      have hjoin : Assn.list outPtr out * (outPtr + out.length ↦ s.src[i]) =
          Assn.list outPtr (out ++ [s.src[i]]) := by
        rw [Assn.list_append, Assn.list_singleton]
      sep_apply hjoin
      have hlen_app : (out ++ [s.src[i]]).length = out.length + 1 := by simp
      rw [← hlen_app, show outPtr + out.length + 1 = outPtr + (out ++ [s.src[i]]).length by rw [hlen_app]; wr_omega]
      sep_run
      · exact List.nodup_append.mpr ⟨hinv_2, List.nodup_singleton _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact fun h => hv_not (h ▸ hx)⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hinv_3 x hx
        · simp only [List.mem_singleton] at hx; subst hx; exact hv_lt
      · intro x hx
        rw [l71_getD_set (by wr_omega), List.mem_append, List.mem_singleton]
        by_cases hxe : x = s.src[i]
        · subst hxe; simp
        · simpa [hxe] using hinv_5 x hx
    · have hv_mem : s.src[i] ∈ out :=
        (hinv_5 _ hv_lt).mp (by rw [l71_getD_lt (by wr_omega)]; exact hcond_1)
      sep_run
      rw [htake, ← Finset.union_assoc, ← hinv_4]
      ext x; simp only [Finset.mem_union, Finset.mem_singleton]
      exact ⟨fun hx => Or.inl hx, fun hx => hx.elim id fun h => h ▸ List.mem_toFinset.mpr hv_mem⟩
  · have hi_eq : i = s.src.length := by wr_omega
    subst hi_eq
    rw [List.take_length] at hinv_4
    have hout_le : out.length ≤ s.outCap := by
      have : out.length ≤ s.mark.length := by
        rw [← List.toFinset_card_of_nodup hinv_2]
        exact (Finset.card_le_card fun v hv => Finset.mem_range.mpr (hinv_3 v (List.mem_toFinset.mp hv))).trans
          (by simp)
      wr_omega
    sep_run

/-! ## 2. `l71CountSurv` -/

/-- Count how many entries `v` in `sites[0..sLen)` have `markZ[v] == 0`. -/
wram_def l71CountSurv (sitesPtr, sLen, markZ) {
  cnt := 0
  for i in 0 .. sLen {
    v := mem[sitesPtr + i]
    if mem[markZ + v] == 0 {
      cnt := cnt + 1
    }
    v := 0
  }
  return cnt
}

def l71CountSurvSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (sites, markZ) args => ⨆ (sPtr : ℕ) (mzPtr : ℕ),
    ⌜args = [sPtr, sites.length, mzPtr] ∧
      (∀ v ∈ sites, v < markZ.length) ∧
      sPtr + sites.length < 2 ^ w ∧ mzPtr + markZ.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list sPtr sites * Assn.list mzPtr markZ
  post := fun (sites, markZ) args cnt => ⨆ (sPtr : ℕ) (mzPtr : ℕ),
    ⌜args = [sPtr, sites.length, mzPtr] ∧
      cnt = (sites.filter fun v => decide (markZ.getD v 0 = 0)).length⌝ *
    Assn.list sPtr sites * Assn.list mzPtr markZ

theorem l71CountSurv_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l71CountSurv) :
    Meets w p f ((l71CountSurvSpec w).withCost fun x _ => 55 * x.1.length + 30) := by
  sep_enter ⟨sites, markZ⟩ with hs hsF hmF hw1
  sep_step -- cnt := 0
  sep_for (fun i =>
      ⟨[sPtr, sites.length, mzPtr,
        ((sites.take i).filter fun v => decide (markZ.getD v 0 = 0)).length, i, 0],
        i ≤ sites.length,
        40 * (sites.length - i) + 10,
        [Assn.list sPtr sites, Assn.list mzPtr markZ]⟩)
  · have hv_lt : sites[i] < markZ.length := hs _ (List.getElem_mem hhi)
    have htake : ((sites.take (i + 1)).filter fun v => decide (markZ.getD v 0 = 0)).length =
        ((sites.take i).filter fun v => decide (markZ.getD v 0 = 0)).length +
          if markZ[sites[i]] = 0 then 1 else 0 := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.filter_append, List.length_append, List.filter_singleton, l71_getD_lt hv_lt]
      by_cases h0 : markZ[sites[i]] = 0 <;> simp [h0]
    have hcnt_le : ((sites.take i).filter fun v => decide (markZ.getD v 0 = 0)).length ≤ i :=
      (List.length_filter_le _ _).trans (by simp)
    sep_step
    sep_step
    · rw [htake, ite_eq_left hcond]; sep_step; sep_step
    · rw [htake, ite_eq_right hcond]; sep_step; sep_step
  · rw [List.take_length]; sep_run

/-! ## 3. `l71SkipVortex` -/

/-- Parse `W.encode` at `vp`: write `[vPtr, ePtr, bPtr, W.face]` into `infoPtr[0..3]` and return
`vp + W.encode.length`. -/
wram_def l71SkipVortex (vp, infoPtr) {
  sLen := mem[vp]
  vPtr := vp + 1 + sLen
  vLen := mem[vPtr]
  ePtr := vPtr + 1 + vLen
  eLen := mem[ePtr]
  bPtr := ePtr + 1 + eLen + eLen
  bCnt := mem[bPtr]
  cur := bPtr + 1
  i := 0
  while i < bCnt {
    bl := mem[cur]
    cur := cur + 1 + bl
    i := i + 1
    bl := 0
  }
  faceVal := mem[cur]
  mem[infoPtr] := vPtr
  mem[infoPtr + 1] := ePtr
  mem[infoPtr + 2] := bPtr
  mem[infoPtr + 3] := faceVal
  return cur + 1
}

def l71SkipVortexSpec (w : ℕ) : Spec Vortex where
  pre := fun W args => ⨆ (vp : ℕ) (infoPtr : ℕ),
    ⌜args = [vp, infoPtr] ∧
      vp + W.encode.length < 2 ^ w ∧ infoPtr + 4 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list vp W.encode * Assn.block infoPtr 4
  post := fun W args nextVp => ⨆ (vp : ℕ) (infoPtr : ℕ),
    let vPtr := vp + 1 + W.sites.length
    let ePtr := vPtr + 1 + W.verts.length
    let bPtr := ePtr + 1 + (W.edges.length + W.edges.length)
    ⌜args = [vp, infoPtr] ∧ nextVp = vp + W.encode.length⌝ *
    Assn.list vp W.encode *
    (infoPtr ↦ vPtr) * (infoPtr + 1 ↦ ePtr) * (infoPtr + 2 ↦ bPtr) * (infoPtr + 3 ↦ W.face)

private lemma l71_len4 {l : List ℕ} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp_all

theorem l71SkipVortex_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l71SkipVortex) :
    Meets w p f ((l71SkipVortexSpec w).withCost fun W _ => 50 * W.bags.length + 95) := by
  sep_enter W with hvpF hinfoF hw1
  have hWlen := l71_vortex_encode_len_eq W
  wr_set vPtr := vp + 1 + W.sites.length
  wr_set ePtr := vPtr + 1 + W.verts.length
  wr_set bPtr := ePtr + 1 + (W.edges.length + W.edges.length)
  sep_apply l71_vortex_encode_split vp W
  sep_apply l71_list_of_block infoPtr 4
  rcases l71_len4 (by assumption : l.length = 4) with ⟨z0, z1, z2, z3, rfl⟩
  sep_apply (show Assn.list infoPtr [z0, z1, z2, z3] =
      (infoPtr ↦ z0) * (infoPtr + 1 ↦ z1) * (infoPtr + 2 ↦ z2) * (infoPtr + 3 ↦ z3) by
    simp [Assn.list_cons, mul_assoc])
  sep_step with hs_eq; subst hs_eq
  sep_step with hv_eq; subst hv_eq
  sep_step with hvl_eq; subst hvl_eq
  sep_step with he_eq; subst he_eq
  sep_step with hel_eq; subst hel_eq
  sep_step with hb_eq; subst hb_eq
  sep_step with hbc_eq; subst hbc_eq
  sep_step with hcur_eq; subst hcur_eq
  sep_step
  have hcur0 : Assn.list (bPtr + 1) (W.bags.flatMap encList) =
      Assn.list (bPtr + 1) ((W.bags.take 0).flatMap encList) *
      Assn.list (bPtr + 1 + ((W.bags.take 0).flatMap encList).length) ((W.bags.drop 0).flatMap encList) := by
    simp
  sep_apply hcur0
  sep_while (fun i : ℕ =>
      let off := ((W.bags.take i).flatMap encList).length
      ⟨[vp, infoPtr, W.sites.length, vPtr, W.verts.length, ePtr, W.edges.length, bPtr,
        W.bags.length, bPtr + 1 + off, i, 0, 0],
        i ≤ W.bags.length,
        45 * (W.bags.length - i) + 40,
        [(vp ↦ W.sites.length), Assn.list (vp + 1) W.sites,
         (vPtr ↦ W.verts.length), Assn.list (vPtr + 1) W.verts,
         (ePtr ↦ W.edges.length), Assn.list (ePtr + 1) (edgeCells W.edges),
         (bPtr ↦ W.bags.length),
         Assn.list (bPtr + 1) ((W.bags.take i).flatMap encList),
         Assn.list (bPtr + 1 + off) ((W.bags.drop i).flatMap encList),
         (bPtr + 1 + (W.bags.flatMap encList).length ↦ W.face),
         (infoPtr ↦ z0), (infoPtr + 1 ↦ z1), (infoPtr + 2 ↦ z2), (infoPtr + 3 ↦ z3)]⟩)
    (fun i => W.bags.length - i) from 0 with i
  · have hi_lt : i < W.bags.length := hcond
    wr_set off := ((W.bags.take i).flatMap encList).length
    have hdrop : (W.bags.drop i).flatMap encList =
        (W.bags[i]'hi_lt).length :: ((W.bags[i]'hi_lt) ++ (W.bags.drop (i + 1)).flatMap encList) := by
      rw [List.drop_eq_getElem_cons hi_lt, List.flatMap_cons, encList, List.cons_append]
    have hoff_next : ((W.bags.take (i + 1)).flatMap encList).length =
        off + 1 + (W.bags[i]'hi_lt).length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
        List.flatMap_append, List.flatMap_singleton, encList, List.length_append, List.length_cons]
      dsimp [off]; wr_omega
    have hoff_le : off + 1 + (W.bags[i]'hi_lt).length ≤ (W.bags.flatMap encList).length := by
      rw [← hoff_next]
      have hsp := List.take_append_drop (i + 1) W.bags
      conv_rhs => rw [← hsp, List.flatMap_append, List.length_append]
      wr_omega
    have hcur_fit : bPtr + 1 + off + 1 + (W.bags[i]'hi_lt).length < 2 ^ w := by
      dsimp [bPtr, ePtr, vPtr]; wr_omega
    sep_apply (show Assn.list (bPtr + 1 + off) ((W.bags.drop i).flatMap encList) =
        (bPtr + 1 + off ↦ (W.bags[i]'hi_lt).length) *
        Assn.list (bPtr + 1 + off + 1) (W.bags[i]'hi_lt) *
        Assn.list (bPtr + 1 + off + 1 + (W.bags[i]'hi_lt).length)
          ((W.bags.drop (i + 1)).flatMap encList) by
      rw [hdrop, Assn.list_cons, Assn.list_append, mul_assoc])
    sep_step with hbl_eq; subst hbl_eq
    sep_step; sep_step
    have hmerge : Assn.list (bPtr + 1) ((W.bags.take i).flatMap encList) *
        (bPtr + 1 + off ↦ (W.bags[i]'hi_lt).length) *
        Assn.list (bPtr + 1 + off + 1) (W.bags[i]'hi_lt) =
        Assn.list (bPtr + 1) ((W.bags.take (i + 1)).flatMap encList) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
        List.flatMap_append, List.flatMap_singleton, encList, Assn.list_append, Assn.list_cons,
        ← mul_assoc]
    sep_apply hmerge
    rw [show bPtr + 1 + off + 1 + (W.bags[i]'hi_lt).length =
        bPtr + 1 + ((W.bags.take (i + 1)).flatMap encList).length by rw [hoff_next]; wr_omega]
    sep_run
  · have hi_eq : i = W.bags.length := by wr_omega
    subst hi_eq
    simp only [List.take_length, List.drop_length, List.flatMap_nil, Assn.list_nil]
    have hnext_eq : bPtr + 1 + (W.bags.flatMap encList).length + 1 = vp + W.encode.length := by
      dsimp [bPtr, ePtr, vPtr]; wr_omega
    sep_step
    sep_step; sep_step; sep_step; sep_step
    sep_apply (l71_vortex_encode_split vp W).symm
    sep_run
  · dsimp only [bPtr, ePtr, vPtr]; simp; wr_omega

/-! ## 4. `l71ScanVortices` -/

/-- Scan all `b0` vortices starting at `vStart`: fold discarded vortices (`< 4` surviving society
vertices) into `(a'Ptr, a'Cnt, markA')`, record `(survPtrs[k], vFaces[k])` for surviving vortices,
write final `a'Cnt` to `mem[infoPtr]`, and return `sCnt`. -/
wram_def l71ScanVortices (skipP countP appendP : ℕ)
    (vStart, b0, markZ, markA', a'Ptr, a'Cnt, survPtrs, vFaces, infoPtr) {
  vp := vStart
  sCnt := 0
  i := 0
  while i < b0 {
    nextVp := skipP(vp, infoPtr)
    vPtr := mem[infoPtr]
    faceVal := mem[infoPtr + 3]
    sLen := mem[vp]
    sc := countP(vp + 1, sLen, markZ)
    if sc < 4 {
      vLen := mem[vPtr]
      a'Cnt := appendP(vPtr + 1, vLen, markA', a'Ptr, a'Cnt)
      vLen := 0
    } else {
      mem[survPtrs + sCnt] := vp
      mem[vFaces + sCnt] := faceVal
      sCnt := sCnt + 1
    }
    vp := nextVp
    i := i + 1
    nextVp := 0
    vPtr := 0
    faceVal := 0
    sLen := 0
    sc := 0
  }
  mem[infoPtr] := a'Cnt
  return sCnt
}

structure L71ScanVorticesInput where
  vortices : List Vortex
  markZ : List ℕ
  markA' : List ℕ
  a'Init : List ℕ
  n : ℕ

def l71ScanVorticesSpec (w : ℕ) : Spec L71ScanVorticesInput where
  pre := fun s args => ⨆ (vStart : ℕ) (mzPtr : ℕ) (maPtr : ℕ) (apPtr : ℕ)
      (spPtr : ℕ) (vfPtr : ℕ) (infoPtr : ℕ),
    ⌜args = [vStart, s.vortices.length, mzPtr, maPtr, apPtr, s.a'Init.length, spPtr, vfPtr, infoPtr] ∧
      s.markZ.length = s.n ∧ s.markA'.length = s.n ∧
      s.a'Init.Nodup ∧ (∀ v ∈ s.a'Init, v < s.n) ∧
      (∀ v < s.n, s.markA'.getD v 0 ≠ 0 ↔ v ∈ s.a'Init) ∧
      (∀ W ∈ s.vortices, (∀ v ∈ W.sites, v < s.n) ∧ (∀ v ∈ W.verts, v < s.n)) ∧
      vStart + (s.vortices.flatMap Vortex.encode).length < 2 ^ w ∧
      mzPtr + s.n < 2 ^ w ∧ maPtr + s.n < 2 ^ w ∧ apPtr + s.n < 2 ^ w ∧
      spPtr + s.vortices.length < 2 ^ w ∧ vfPtr + s.vortices.length < 2 ^ w ∧
      infoPtr + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list vStart (s.vortices.flatMap Vortex.encode) *
    Assn.list mzPtr s.markZ *
    Assn.list maPtr s.markA' *
    Assn.list apPtr s.a'Init *
    Assn.block (apPtr + s.a'Init.length) (s.n - s.a'Init.length) *
    Assn.block spPtr s.vortices.length *
    Assn.block vfPtr s.vortices.length *
    Assn.block infoPtr 4
  post := fun s args sCnt => ⨆ (vStart : ℕ) (mzPtr : ℕ) (maPtr : ℕ) (apPtr : ℕ)
      (spPtr : ℕ) (vfPtr : ℕ) (infoPtr : ℕ)
      (markA'' : List ℕ) (a'Out : List ℕ) (survPtrs : List ℕ) (vFaces : List ℕ),
    let survFin := l71SurvFin s.vortices s.markZ
    ⌜args = [vStart, s.vortices.length, mzPtr, maPtr, apPtr, s.a'Init.length, spPtr, vfPtr, infoPtr] ∧
      sCnt = survFin.length ∧
      markA''.length = s.n ∧
      a'Out.Nodup ∧ a'Out.length ≤ s.n ∧
      (∀ v ∈ a'Out, v < s.n) ∧
      a'Out.toFinset = s.a'Init.toFinset ∪
        (Finset.univ.filter fun i : Fin s.vortices.length =>
          (survIdxL s.vortices[i] s.markZ).length < 4).biUnion
          (fun i => s.vortices[i].verts.toFinset) ∧
      (∀ v < s.n, markA''.getD v 0 ≠ 0 ↔ v ∈ a'Out) ∧
      survPtrs.length = survFin.length ∧
      vFaces.length = survFin.length ∧
      (∀ k : Fin survFin.length,
        survPtrs.getD k.1 0 = vStart + l71VortOff s.vortices (survFin[k]).1 ∧
        vFaces.getD k.1 0 = (s.vortices[survFin[k]]).face)⌝ *
    Assn.list vStart (s.vortices.flatMap Vortex.encode) *
    Assn.list mzPtr s.markZ *
    Assn.list maPtr markA'' *
    Assn.list apPtr a'Out *
    Assn.block (apPtr + a'Out.length) (s.n - a'Out.length) *
    Assn.list spPtr survPtrs * Assn.block (spPtr + survPtrs.length) (s.vortices.length - survPtrs.length) *
    Assn.list vfPtr vFaces * Assn.block (vfPtr + vFaces.length) (s.vortices.length - vFaces.length) *
    (infoPtr ↦ a'Out.length) * Assn.block (infoPtr + 1) 3

set_option maxHeartbeats 1600000 in
theorem l71ScanVortices_meets {w : ℕ} {p : Program} {f skipP countP appendP : ℕ}
    (hp : p.procs[f]? = some (l71ScanVortices skipP countP appendP))
    (hskip : Meets w p skipP ((l71SkipVortexSpec w).withCost fun W _ => 50 * W.bags.length + 95))
    (hcnt : Meets w p countP ((l71CountSurvSpec w).withCost fun x _ => 55 * x.1.length + 30))
    (happ : Meets w p appendP ((l71AppendUnseenSpec w).withCost fun s _ => 70 * s.src.length + 30)) :
    Meets w p f ((l71ScanVorticesSpec w).withCost fun s _ =>
      250 * (s.vortices.flatMap Vortex.encode).length + 260 * s.vortices.length + 80) := by
  sep_enter s with hmZl hmAl haNd haLt hmA hVlt hvF hmZF hmAF hapF hspF hvfF hinfoF hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set vs := s.vortices
  wr_set totEnc := (vs.flatMap Vortex.encode).length
  have hprefix_surv : ∀ i : ℕ, i ≤ vs.length →
      ((List.finRange vs.length).filter fun idx =>
        decide (idx.1 < i ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length)).length ≤ i := fun i _ => by
    have h1 : ((List.finRange vs.length).filter fun idx =>
        decide (idx.1 < i ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length)).length ≤
        ((List.finRange vs.length).filter fun idx => decide (idx.1 < i)).length := by
      have : ∀ (l : List (Fin vs.length)) (p q : Fin vs.length → Bool),
          (∀ x, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
        intro l p q hpq
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons]
          cases hpx : p x
          · cases hqx : q x <;> simp <;> wr_omega
          · rw [hpq x hpx]; simp; wr_omega
      exact this _ _ _ fun x hx => by simp at hx ⊢; exact hx.1
    have h2 : ((List.finRange vs.length).filter fun idx => decide (idx.1 < i)).length ≤ i := by
      have hnd : ((List.finRange vs.length).filter fun idx => decide (idx.1 < i)).Nodup :=
        (List.nodup_finRange _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hsub : (((List.finRange vs.length).filter fun idx => decide (idx.1 < i)).toFinset.image Fin.val) ⊆
          Finset.range i := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨idx, hidx, rfl⟩
        exact Finset.mem_range.mpr (by simpa using (List.mem_filter.mp (List.mem_toFinset.mp hidx)).2)
      calc _ = (((List.finRange vs.length).filter fun idx => decide (idx.1 < i)).toFinset.image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range i).card := Finset.card_le_card hsub
        _ = i := Finset.card_range i
    exact h1.trans h2
  sep_step; sep_step; sep_step
  have hsp0 : Assn.block spPtr vs.length =
      Assn.list spPtr [] * Assn.block (spPtr + ([] : List ℕ).length) (vs.length - ([] : List ℕ).length) := by simp
  have hvf0 : Assn.block vfPtr vs.length =
      Assn.list vfPtr [] * Assn.block (vfPtr + ([] : List ℕ).length) (vs.length - ([] : List ℕ).length) := by simp
  sep_apply hsp0
  sep_apply hvf0
  sep_while (fun st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      let i := st.1; let mkA := st.2.1; let aOut := st.2.2.1; let sPtrs := st.2.2.2.1; let vFcs := st.2.2.2.2
      let pf := (List.finRange vs.length).filter fun idx =>
        decide (idx.1 < i ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length)
      ⟨[vStart, vs.length, mzPtr, maPtr, apPtr, aOut.length, spPtr, vfPtr, infoPtr,
        vStart + l71VortOff vs i, sPtrs.length, i, 0, 0, 0, 0, 0, 0],
        i ≤ vs.length ∧ mkA.length = s.n ∧ aOut.Nodup ∧ (∀ v ∈ aOut, v < s.n) ∧
          aOut.toFinset = s.a'Init.toFinset ∪
            (Finset.univ.filter fun idx : Fin vs.length =>
              idx.1 < i ∧ (survIdxL vs[idx] s.markZ).length < 4).biUnion
              (fun idx => vs[idx].verts.toFinset) ∧
          (∀ v < s.n, mkA.getD v 0 ≠ 0 ↔ v ∈ aOut) ∧
          sPtrs.length = pf.length ∧ vFcs.length = pf.length ∧
          (∀ k : Fin pf.length,
            sPtrs.getD k.1 0 = vStart + l71VortOff vs (pf[k]).1 ∧
            vFcs.getD k.1 0 = (vs[pf[k]]).face),
        250 * (totEnc - l71VortOff vs i) + 260 * (vs.length - i) + 30,
        [Assn.list vStart (vs.flatMap Vortex.encode),
         Assn.list mzPtr s.markZ,
         Assn.list maPtr mkA,
         Assn.list apPtr aOut,
         Assn.block (apPtr + aOut.length) (s.n - aOut.length),
         Assn.list spPtr sPtrs,
         Assn.block (spPtr + sPtrs.length) (vs.length - sPtrs.length),
         Assn.list vfPtr vFcs,
         Assn.block (vfPtr + vFcs.length) (vs.length - vFcs.length),
         Assn.block infoPtr 4]⟩)
    (fun st => vs.length - st.1)
    from (0, s.markA', s.a'Init, [], []) with ⟨i, mkA, aOut, sPtrs, vFcs⟩
  · have hi_lt : i < vs.length := hcond
    wr_set Wi := vs[i]'hi_lt
    have hWi_mem : Wi ∈ vs := List.getElem_mem hi_lt
    have hWi_off := l71VortOff_succ hi_lt
    have hWi_le : l71VortOff vs i + Wi.encode.length ≤ totEnc := by
      rw [← hWi_off]; exact l71VortOff_le
    have hvp_fit : vStart + l71VortOff vs i + Wi.encode.length < 2 ^ w := by wr_omega
    sep_apply l71_vortices_split vStart hi_lt
    sep_step from Wi with hnext_eq; subst hnext_eq
    sep_step with hvPtr_eq; subst hvPtr_eq
    sep_step
    sep_apply l71_vortex_encode_split (vStart + l71VortOff vs i) Wi
    sep_step with hsl_eq; subst hsl_eq
    have hsp_fit : vStart + l71VortOff vs i + 1 + Wi.sites.length < 2 ^ w := by
      have := l71_vortex_encode_len_eq Wi; wr_omega
    have hWi_s : ∀ v ∈ Wi.sites, v < s.markZ.length := fun v hv => by rw [hmZl]; exact (hVlt Wi hWi_mem).1 v hv
    sep_step from (Wi.sites, s.markZ) with hsc_eq; subst hsc_eq
    have hinfo_blk : (infoPtr ↦ vStart + l71VortOff vs i + 1 + Wi.sites.length) *
        (infoPtr + 1 ↦ vStart + l71VortOff vs i + 1 + Wi.sites.length + 1 + Wi.verts.length) *
        (infoPtr + 2 ↦ vStart + l71VortOff vs i + 1 + Wi.sites.length + 1 + Wi.verts.length + 1 +
          (Wi.edges.length + Wi.edges.length)) *
        (infoPtr + 3 ↦ Wi.face) ≤ Assn.block infoPtr 4 := by
      have h4 : Assn.list infoPtr
          [vStart + l71VortOff vs i + 1 + Wi.sites.length,
           vStart + l71VortOff vs i + 1 + Wi.sites.length + 1 + Wi.verts.length,
           vStart + l71VortOff vs i + 1 + Wi.sites.length + 1 + Wi.verts.length + 1 +
             (Wi.edges.length + Wi.edges.length),
           Wi.face] ≤ Assn.block infoPtr 4 := Assn.list_le_block rfl
      simpa [Assn.list_cons, Assn.list_singleton, mul_assoc] using h4
    sep_apply hinfo_blk
    have hsc_surv : (Wi.sites.filter fun v => decide (s.markZ.getD v 0 = 0)).length =
        (survIdxL Wi s.markZ).length := (l71_survIdxL_len_eq_filter Wi s.markZ).symm
    wr_set pf := (List.finRange vs.length).filter fun idx =>
      decide (idx.1 < i ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length)
    wr_set pf' := (List.finRange vs.length).filter fun idx =>
      decide (idx.1 < i + 1 ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length)
    have hpf_split : pf' = pf ++ if 4 ≤ (survIdxL Wi s.markZ).length then [⟨i, hi_lt⟩] else [] := by
      have hgen : ∀ k (hk : k ≤ vs.length),
          ((List.finRange vs.length).take k).filter (fun idx => decide (idx.1 < i + 1 ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length)) =
          ((List.finRange vs.length).take k).filter (fun idx => decide (idx.1 < i ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length)) ++
            if i < k ∧ 4 ≤ (survIdxL Wi s.markZ).length then [⟨i, hi_lt⟩] else [] := by
        intro k hk
        induction k with
        | zero => simp
        | succ k' ih =>
          have hk' : k' < vs.length := by wr_omega
          have htk : (List.finRange vs.length).take (k' + 1) =
              (List.finRange vs.length).take k' ++ [⟨k', hk'⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; wr_omega), Option.toList_some]; simp
          rw [htk, List.filter_append, List.filter_append, ih (by wr_omega), List.filter_singleton,
            List.filter_singleton]
          by_cases hki : k' = i
          · subst hki
            have hlt1 : ¬ k' < k' := Nat.lt_irrefl _
            have hlt2 : k' < k' + 1 := Nat.lt_succ_self _
            have heqW : vs[(⟨k', hk'⟩ : Fin vs.length)] = Wi := rfl
            by_cases h4 : 4 ≤ (survIdxL Wi s.markZ).length <;> simp [hlt2, heqW, h4]
          · by_cases hlt : k' < i
            · have hlt' : k' < i + 1 := by wr_omega
              have hni : ¬ i < k' := by wr_omega
              have hni' : ¬ i < k' + 1 := by wr_omega
              simp [hlt, hlt', hni, hni']
            · have hgt : ¬ k' < i := by wr_omega
              have hgt' : ¬ k' < i + 1 := by wr_omega
              have hi1 : i < k' := by wr_omega
              have hi2 : i < k' + 1 := by wr_omega
              simp [hgt, hgt', hi1, hi2]
      have hfull := hgen vs.length le_rfl
      rw [show (List.finRange vs.length).take vs.length = List.finRange vs.length by
        exact List.take_of_length_le (by simp)] at hfull
      simpa [pf', pf, hi_lt] using hfull
    sep_step -- if sc < 4
    · have hlt4 : (survIdxL Wi s.markZ).length < 4 := by wr_omega
      have hpf_eq : pf' = pf := by rw [hpf_split, ite_eq_right (by wr_omega), List.append_nil]
      dsimp only [pf', pf] at hpf_eq
      sep_step; sep_step; sep_step -- seq_assoc; vLen := mem[vPtr]; seq_assoc
      have hvp1_fit : vStart + l71VortOff vs i + 1 + Wi.sites.length + 1 + Wi.verts.length < 2 ^ w := by
        have := l71_vortex_encode_len_eq Wi; wr_omega
      have hWi_v : ∀ v ∈ Wi.verts, v < mkA.length := fun v hv => by rw [hinv_1]; exact (hVlt Wi hWi_mem).2 v hv
      have hmA_cap : mkA.length ≤ s.n := by wr_omega
      have haOut_lt' : ∀ v ∈ aOut, v < mkA.length := fun v hv => by rw [hinv_1]; exact hinv_3 v hv
      have hmA_iff' : ∀ v < mkA.length, mkA.getD v 0 ≠ 0 ↔ v ∈ aOut := fun v hv => hinv_5 v (by wr_omega)
      sep_step from ⟨Wi.verts, mkA, aOut, s.n⟩
        with haCnt_eq hmk'_l ha'_nd ha'_le ha'_lt ha'_fin hmA'_iff
      subst haCnt_eq
      sep_step -- vLen := 0
      sep_apply (l71_vortex_encode_split (vStart + l71VortOff vs i) Wi).symm
      sep_apply (l71_vortices_split vStart hi_lt).symm
      have hW_eq : Wi = vs[i]'hi_lt := rfl
      rw [← hW_eq] at hWi_off
      have h1 := l71_vortex_bags_len_le_enc Wi
      have h2 := l71_vortex_sites_len_le_enc Wi
      have h3 := l71_vortex_verts_len_le_enc Wi
      rw [show vStart + l71VortOff vs i + Wi.encode.length = vStart + l71VortOff vs (i + 1) by wr_omega]
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      sep_run
      · intro v hv; have := ha'_lt v hv; wr_omega
      · rw [ha'_fin, hinv_4, Finset.union_assoc]
        congr 1; ext v
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨idx, ⟨hidx, h4⟩, hv⟩ | hv)
          · exact ⟨idx, ⟨by wr_omega, h4⟩, hv⟩
          · exact ⟨⟨i, hi_lt⟩, ⟨by simp, by dsimp [Wi] at hlt4; exact hlt4⟩, hv⟩
        · rintro ⟨idx, ⟨hidx, h4⟩, hv⟩
          by_cases hidx_eq : idx.1 = i
          · right; have : idx = ⟨i, hi_lt⟩ := Fin.ext hidx_eq; simpa [this] using hv
          · left; exact ⟨idx, ⟨by wr_omega, h4⟩, hv⟩
      · intro v hv; exact hmA'_iff v (by wr_omega)
      · rw [hpf_eq]; exact hinv_6
      · rw [hpf_eq]; exact hinv_7
      · intro k
        have hpf_len : (List.filter (fun idx => decide (idx.1 < i + 1 ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length))
            (List.finRange vs.length)).length = pf.length := congrArg List.length hpf_eq
        have hk : k.1 < pf.length := by have hk2 := k.2; wr_omega
        have h1 := hinv_8 ⟨k.1, hk⟩
        have hel := List.getElem_of_eq hpf_eq k.2
        have h1a := h1.1; have h1b := h1.2
        simp only [Fin.getElem_fin] at hel h1a h1b ⊢
        rw [← hel] at h1a
        have hval := congrArg Fin.val hel
        exact ⟨h1a, by simp only [← hval] at h1b; exact h1b⟩
    · have hge4 : 4 ≤ (survIdxL Wi s.markZ).length := by wr_omega
      have hpf_eq : pf' = pf ++ [⟨i, hi_lt⟩] := by rw [hpf_split, ite_eq_left hge4]
      dsimp only [pf', pf] at hpf_eq
      have hpf_len_le : pf.length < vs.length := lt_of_le_of_lt (hprefix_surv i (by wr_omega)) hi_lt
      have hsp_rem : vs.length - sPtrs.length = 1 + (vs.length - (sPtrs.length + 1)) := by wr_omega
      have hvf_rem : vs.length - vFcs.length = 1 + (vs.length - (vFcs.length + 1)) := by wr_omega
      rw [hsp_rem]
      sep_apply l71_block_split (spPtr + sPtrs.length) 1 (vs.length - (sPtrs.length + 1))
      sep_apply l71_list_of_block (spPtr + sPtrs.length) 1
      rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zsp, rfl⟩
      sep_apply Assn.list_singleton (spPtr + sPtrs.length) zsp
      rw [hvf_rem]
      sep_apply l71_block_split (vfPtr + vFcs.length) 1 (vs.length - (vFcs.length + 1))
      sep_apply l71_list_of_block (vfPtr + vFcs.length) 1
      rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zvf, rfl⟩
      sep_apply Assn.list_singleton (vfPtr + vFcs.length) zvf
      sep_step; sep_step; sep_step; sep_step -- seq_assoc; store survPtrs; store vFaces; sCnt++
      sep_apply (l71_vortex_encode_split (vStart + l71VortOff vs i) Wi).symm
      sep_apply (l71_vortices_split vStart hi_lt).symm
      have hjoin_sp : Assn.list spPtr sPtrs * (spPtr + sPtrs.length ↦ vStart + l71VortOff vs i) =
          Assn.list spPtr (sPtrs ++ [vStart + l71VortOff vs i]) := by
        rw [Assn.list_append, Assn.list_singleton]
      have hjoin_vf : Assn.list vfPtr vFcs * (vfPtr + vFcs.length ↦ Wi.face) =
          Assn.list vfPtr (vFcs ++ [Wi.face]) := by
        rw [Assn.list_append, Assn.list_singleton]
      sep_apply hjoin_sp
      sep_apply hjoin_vf
      have hW_eq : Wi = vs[i]'hi_lt := rfl
      rw [← hW_eq] at hWi_off
      have h1 := l71_vortex_bags_len_le_enc Wi
      have h2 := l71_vortex_sites_len_le_enc Wi
      sep_step -- sCnt := sCnt + 1
      rw [show vStart + l71VortOff vs i + Wi.encode.length = vStart + l71VortOff vs (i + 1) by wr_omega,
        show sPtrs.length + 1 = (sPtrs ++ [vStart + l71VortOff vs i]).length by simp,
        show vFcs.length + 1 = (vFcs ++ [Wi.face]).length by simp,
        show spPtr + sPtrs.length + 1 = spPtr + (sPtrs ++ [vStart + l71VortOff vs i]).length by simp; wr_omega,
        show vfPtr + vFcs.length + 1 = vfPtr + (vFcs ++ [Wi.face]).length by simp; wr_omega]
      sep_run
      · rw [hinv_4]
        congr 1; ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨idx, ⟨h1, h4⟩, hv⟩; exact ⟨idx, ⟨by wr_omega, h4⟩, hv⟩
        · rintro ⟨idx, ⟨h1, h4⟩, hv⟩
          have hne : idx.1 ≠ i := by
            intro heq; have : idx = ⟨i, hi_lt⟩ := Fin.ext heq; subst this
            have hWi : vs[(⟨i, hi_lt⟩ : Fin vs.length)] = Wi := rfl
            rw [hWi] at h4; wr_omega
          exact ⟨idx, ⟨by wr_omega, h4⟩, hv⟩
      · rw [hpf_eq, List.length_append, List.length_singleton, List.length_append, List.length_singleton, hinv_6]
      · rw [hpf_eq, List.length_append, List.length_singleton, List.length_append, List.length_singleton, hinv_7]
      · intro k
        have hel := List.getElem_of_eq hpf_eq k.2
        have hpf_len : (List.filter (fun idx => decide (idx.1 < i + 1 ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length))
            (List.finRange vs.length)).length = pf.length + 1 := by
          rw [hpf_eq, List.length_append, List.length_singleton]
        have hlen_k : k.1 < pf.length + 1 := by have := k.2; wr_omega
        by_cases hk : k.1 < pf.length
        · have h1 := hinv_8 ⟨k.1, hk⟩
          have hpfk : (List.filter (fun idx => decide (idx.1 < i + 1 ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length))
              (List.finRange vs.length))[k.1]'k.2 = pf[k.1]'hk := by
            rw [hel, List.getElem_append_left hk]
          have h1a := h1.1; have h1b := h1.2
          simp only [Fin.getElem_fin] at hpfk h1a h1b ⊢
          have hval := congrArg Fin.val hpfk
          constructor
          · rw [l71_getD_lt (by rw [List.length_append, List.length_singleton]; wr_omega),
              List.getElem_append_left (by wr_omega), ← l71_getD_lt (by wr_omega), hpfk]; exact h1a
          · rw [l71_getD_lt (by rw [List.length_append, List.length_singleton]; wr_omega),
              List.getElem_append_left (by wr_omega), ← l71_getD_lt (by wr_omega)]
            simp only [hval]; exact h1b
        · have hkeq : k.1 = pf.length := by wr_omega
          have hpfk : (List.filter (fun idx => decide (idx.1 < i + 1 ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length))
              (List.finRange vs.length))[k.1]'k.2 = ⟨i, hi_lt⟩ := by
            rw [hel, List.getElem_append_right (le_of_eq hkeq.symm)]
            simp
          simp only [Fin.getElem_fin] at hpfk ⊢
          have hval := congrArg Fin.val hpfk
          constructor
          · rw [l71_getD_lt (by rw [List.length_append, List.length_singleton]; wr_omega), hpfk]
            simp [hkeq, hinv_6]
          · rw [l71_getD_lt (by rw [List.length_append, List.length_singleton]; wr_omega)]
            simp only [hval]; simp [hkeq, hinv_7, Wi]
  · have hi_eq : i = vs.length := by wr_omega
    subst hi_eq
    have hpf_full : (List.finRange vs.length).filter (fun idx =>
        decide (idx.1 < vs.length ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length)) =
        l71SurvFin vs s.markZ := by
      unfold l71SurvFin; congr 1; ext idx; simp [idx.2]
    have hfilt_full : (Finset.univ.filter fun idx : Fin vs.length =>
        idx.1 < vs.length ∧ (survIdxL vs[idx] s.markZ).length < 4) =
        (Finset.univ.filter fun idx : Fin vs.length => (survIdxL vs[idx] s.markZ).length < 4) := by
      ext idx; simp
    rw [hpf_full] at hinv_6 hinv_7
    rw [hfilt_full] at hinv_4
    have hinv_8' : ∀ k : Fin (l71SurvFin vs s.markZ).length,
        sPtrs.getD k.1 0 = vStart + l71VortOff vs ((l71SurvFin vs s.markZ)[k]).1 ∧
        vFcs.getD k.1 0 = (vs[(l71SurvFin vs s.markZ)[k]]).face := by
      intro k
      have hk : k.1 < ((List.finRange vs.length).filter fun idx =>
          decide (idx.1 < vs.length ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length)).length := by
        rw [hpf_full]; exact k.2
      have h1 := hinv_8 ⟨k.1, hk⟩
      have hel : ((List.finRange vs.length).filter fun idx =>
          decide (idx.1 < vs.length ∧ 4 ≤ (survIdxL vs[idx] s.markZ).length))[k.1]'hk =
          (l71SurvFin vs s.markZ)[k.1]'k.2 := List.getElem_of_eq hpf_full hk
      have h1a := h1.1
      have h1b := h1.2
      simp only [Fin.getElem_fin] at hel h1a h1b ⊢
      rw [hel] at h1a
      have hval := congrArg Fin.val hel
      exact ⟨h1a, by simp only [hval] at h1b; exact h1b⟩
    have ha_le : aOut.length ≤ s.n := by
      rw [← List.toFinset_card_of_nodup hinv_2]
      exact (Finset.card_le_card fun v hv => Finset.mem_range.mpr (hinv_3 v (List.mem_toFinset.mp hv))).trans
        (by simp)
    rw [show (4 : ℕ) = 1 + 3 by rfl]
    sep_apply l71_block_split infoPtr 1 3
    sep_apply l71_list_of_block infoPtr 1
    rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨z0, rfl⟩
    sep_apply Assn.list_singleton infoPtr z0
    sep_step
    have hoff_le : l71VortOff vs vs.length ≤ totEnc := l71VortOff_le
    sep_run
  · intro k; exfalso; have := k.2; simp at this

/-! ## 5. `l71BuildBaseQuery` and `l71BuildRestMap` -/

/-- Scan all flags `x < F₀` of `M.encode` at `mPtr` and emit candidate real edges `(u, v)` with
`u, v ∉ A'` into `qOutPtr`, recording `flagQid[x] = qid + 1` (or `0` if skipped). -/
wram_def l71BuildBaseQuery (n, mPtr, markA', qOutPtr, flagQidPtr) {
  F0 := mem[mPtr]
  t0Ptr := mPtr + 1
  labPtr := mPtr + 1 + F0 + F0 + F0
  realPtr := labPtr + F0
  mem[qOutPtr] := n
  qCnt := 0
  x := 0
  while x < F0 {
    mem[flagQidPtr + x] := 0
    if mem[realPtr + x] {
      lu := mem[labPtr + x]
      if lu {
        t0x := mem[t0Ptr + x]
        lv := mem[labPtr + t0x]
        if lv {
          u := lu - 1
          v := lv - 1
          if mem[markA' + u] == 0 {
            if mem[markA' + v] == 0 {
              mem[qOutPtr + 2 + qCnt + qCnt] := u
              mem[qOutPtr + 2 + qCnt + qCnt + 1] := v
              qCnt := qCnt + 1
              mem[flagQidPtr + x] := qCnt
            }
          }
          u := 0
          v := 0
        }
        t0x := 0
        lv := 0
      }
      lu := 0
    }
    x := x + 1
  }
  mem[qOutPtr + 1] := qCnt
  return qCnt
}

structure L71BuildBaseQueryInput where
  M : BaseMap
  n : ℕ
  markA' : List ℕ
  A' : Finset ℕ

def l71BuildBaseQuerySpec (w : ℕ) : Spec L71BuildBaseQueryInput where
  pre := fun s args => ⨆ (mPtr : ℕ) (maPtr : ℕ) (qPtr : ℕ) (fqPtr : ℕ),
    ⌜args = [s.n, mPtr, maPtr, qPtr, fqPtr] ∧
      s.M.IsValid ∧ s.markA'.length = s.n ∧
      (∀ v, s.M.IsNode v → v < s.n) ∧
      (∀ v < s.n, s.markA'.getD v 0 ≠ 0 ↔ v ∈ s.A') ∧
      mPtr + (1 + 5 * s.M.F) < 2 ^ w ∧
      maPtr + s.n < 2 ^ w ∧
      qPtr + (2 + 2 * s.M.F) < 2 ^ w ∧
      fqPtr + s.M.F < 2 ^ w ∧
      s.n + 1 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list mPtr s.M.encode *
    Assn.list maPtr s.markA' *
    Assn.block qPtr (2 + 2 * s.M.F) *
    Assn.block fqPtr s.M.F
  post := fun s args qCnt => ⨆ (mPtr : ℕ) (maPtr : ℕ) (qPtr : ℕ) (fqPtr : ℕ)
      (Gq : Graph) (flagQid : List ℕ),
    ⌜args = [s.n, mPtr, maPtr, qPtr, fqPtr] ∧
      qCnt = Gq.m ∧ Gq.m ≤ s.M.F ∧ Gq.n = s.n ∧ Gq.IsValid ∧
      flagQid.length = s.M.F ∧
      (∀ x : Fin s.M.F,
        (flagQid.getD x.1 0 = 0 ↔
          ¬ (s.M.real x = true ∧ ∃ u v, s.M.lab x = some u ∧ s.M.lab (s.M.t0 x) = some v ∧
            u ∉ s.A' ∧ v ∉ s.A')) ∧
        (∀ qid, flagQid.getD x.1 0 = qid + 1 →
          qid < Gq.m ∧ s.M.real x = true ∧
          ∃ u v, s.M.lab x = some u ∧ s.M.lab (s.M.t0 x) = some v ∧
            u ∉ s.A' ∧ v ∉ s.A' ∧ Gq.edges.getD qid (0, 0) = (u, v)))⌝ *
    Assn.list mPtr s.M.encode *
    Assn.list maPtr s.markA' *
    Assn.list qPtr Gq.encode *
    Assn.block (qPtr + Gq.encode.length) (2 + 2 * s.M.F - Gq.encode.length) *
    Assn.list fqPtr flagQid

private lemma l71_len2 {l : List ℕ} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all

set_option maxHeartbeats 800000 in
theorem l71BuildBaseQuery_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l71BuildBaseQuery) :
    Meets w p f ((l71BuildBaseQuerySpec w).withCost fun s _ => 140 * s.M.F + 60) := by
  sep_enter s with hM hmAl hMn hmA hmF hmaF hqF hfqF hnF hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set F0 := s.M.F
  sep_apply l71_baseMap_encode_split mPtr s.M
  rw [show 2 + 2 * F0 = 2 + (F0 + F0) by wr_omega]
  sep_apply l71_block_split qPtr 2 (F0 + F0)
  sep_apply l71_list_of_block qPtr 2
  rcases l71_len2 (by assumption : l.length = 2) with ⟨zq0, zq1, rfl⟩
  sep_apply (show Assn.list qPtr [zq0, zq1] = (qPtr ↦ zq0) * (qPtr + 1 ↦ zq1) by
    simp [Assn.list_cons])
  sep_apply l71_list_of_block fqPtr F0
  wr_set fq0 := l
  have hfq0_l : fq0.length = F0 := by assumption
  sep_step with hF0_1; subst hF0_1
  sep_step; sep_step with hlabPtr; subst hlabPtr; sep_step; sep_step; sep_step; sep_step
  have hq0 : Assn.block (qPtr + 2) (F0 + F0) =
      Assn.list (qPtr + 2) (edgeCells []) *
      Assn.block (qPtr + 2 + (([] : List (ℕ × ℕ)).length + ([] : List (ℕ × ℕ)).length))
        (F0 + F0 - (([] : List (ℕ × ℕ)).length + ([] : List (ℕ × ℕ)).length)) := by
    simp [edgeCells]
  sep_apply hq0
  sep_while (fun st : ℕ × List (ℕ × ℕ) × List ℕ =>
      let x := st.1; let es := st.2.1; let fq := st.2.2
      ⟨[s.n, mPtr, maPtr, qPtr, fqPtr, F0, mPtr + 1, mPtr + 1 + F0 + F0 + F0,
        mPtr + 1 + F0 + F0 + F0 + F0, es.length, x, 0, 0, 0, 0, 0],
        x ≤ F0 ∧ es.length ≤ x ∧ fq.length = F0 ∧
          (∀ e ∈ es, e.1 < s.n ∧ e.2 < s.n) ∧
          (∀ y : Fin F0, y.1 < x →
            (fq.getD y.1 0 = 0 ↔
              ¬ (s.M.real y = true ∧ ∃ u v, s.M.lab y = some u ∧ s.M.lab (s.M.t0 y) = some v ∧
                u ∉ s.A' ∧ v ∉ s.A')) ∧
            (∀ qid, fq.getD y.1 0 = qid + 1 →
              qid < es.length ∧ s.M.real y = true ∧
              ∃ u v, s.M.lab y = some u ∧ s.M.lab (s.M.t0 y) = some v ∧
                u ∉ s.A' ∧ v ∉ s.A' ∧ es.getD qid (0, 0) = (u, v))),
        130 * (F0 - x) + 20,
        [(mPtr ↦ F0),
         Assn.list (mPtr + 1) (List.ofFn fun y : Fin F0 => (s.M.t0 y : ℕ)),
         Assn.list (mPtr + 1 + F0) (List.ofFn fun y : Fin F0 => (s.M.t1 y : ℕ)),
         Assn.list (mPtr + 1 + F0 + F0) (List.ofFn fun y : Fin F0 => (s.M.t2 y : ℕ)),
         Assn.list (mPtr + 1 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => labCode (s.M.lab y)),
         Assn.list (mPtr + 1 + F0 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => (s.M.real y).toNat),
         Assn.list maPtr s.markA',
         (qPtr ↦ s.n), (qPtr + 1 ↦ zq1),
         Assn.list (qPtr + 2) (edgeCells es),
         Assn.block (qPtr + 2 + (es.length + es.length)) (F0 + F0 - (es.length + es.length)),
         Assn.list fqPtr fq]⟩)
    (fun st => F0 - st.1)
    from (0, [], fq0) with ⟨x, es, fq⟩
  · have hx_lt : x < F0 := hcond
    let fx : Fin F0 := ⟨x, hx_lt⟩
    have ht0_len : (List.ofFn fun y : Fin F0 => (s.M.t0 y : ℕ)).length = F0 := List.length_ofFn
    have hlab_len : (List.ofFn fun y : Fin F0 => labCode (s.M.lab y)).length = F0 := List.length_ofFn
    have hreal_len : (List.ofFn fun y : Fin F0 => (s.M.real y).toNat).length = F0 := List.length_ofFn
    sep_step -- mem[flagQidPtr + x] := 0
    have hfq1_l : (fq.set x 0).length = F0 := by simp [hinv_2]
    have hfq1_old : ∀ y : Fin F0, y.1 < x → (fq.set x 0).getD y.1 0 = fq.getD y.1 0 := fun y hy => by
      rw [l71_getD_set (by wr_omega), ite_eq_right (by wr_omega)]
    have hfq1_x : (fq.set x 0).getD x 0 = 0 := by rw [l71_getD_set (by wr_omega), ite_eq_left rfl]
    sep_step -- if real[x]
    · have hrx : s.M.real fx = true := by
        simp only [List.getElem_ofFn] at hcond_1
        dsimp only [fx]
        cases hr : s.M.real ⟨x, hx_lt⟩ <;> simp [hr] at hcond_1 ⊢
      sep_step; sep_step; sep_step; subst hlu -- seq_assoc; seq_assoc; lu := mem[labPtr + x]
      sep_step -- if lu
      · cases hlabx : s.M.lab fx with
        | none => simp [List.getElem_ofFn, fx, hlabx, labCode] at hcond_2
        | some ux =>
          have hlu_val : (List.ofFn fun y : Fin F0 => labCode (s.M.lab y))[x] = ux + 1 := by
            simp [List.getElem_ofFn, fx, hlabx, labCode]
          have hux_lt : ux < s.n := hMn ux ⟨fx, hlabx⟩
          sep_step; sep_step; sep_step; subst ht0x -- seq_assoc; seq_assoc; t0x := mem[t0Ptr + x]
          have ht0_val : (List.ofFn fun y : Fin F0 => (s.M.t0 y : ℕ))[x] = (s.M.t0 fx).1 := by
            simp [List.getElem_ofFn, fx]
          have ht0_lt : (s.M.t0 fx).1 < F0 := (s.M.t0 fx).2
          sep_step; sep_step; subst hlv -- seq_assoc; lv := mem[labPtr + t0x]
          sep_step -- if lv
          · cases hlab0 : s.M.lab (s.M.t0 fx) with
            | none => simp [List.getElem_ofFn, ht0_val, hlab0, labCode] at hcond_3
            | some vx =>
              have hlv_val : (List.ofFn fun y : Fin F0 => labCode (s.M.lab y))[(List.ofFn fun y : Fin F0 => (s.M.t0 y : ℕ))[x]] = vx + 1 := by
                simp [List.getElem_ofFn, ht0_val, hlab0, labCode]
              have hvx_lt : vx < s.n := hMn vx ⟨s.M.t0 fx, hlab0⟩
              sep_step; sep_step -- seq_assoc; u := lu - 1
              rw [hlu_val] at hu; simp only [Nat.add_sub_cancel] at hu; rw [hu]
              sep_step; sep_step -- seq_assoc; v := lv - 1
              rw [hlv_val] at hv; simp only [Nat.add_sub_cancel] at hv; rw [hv]
              sep_step; sep_step -- seq_assoc; if markA'[u] == 0
              · have hu_notA : ux ∉ s.A' := fun h =>
                  ((hmA ux hux_lt).mpr h) (by rw [l71_getD_lt (by wr_omega)]; exact hcond_4)
                sep_step -- if markA'[v] == 0
                · have hv_notA : vx ∉ s.A' := fun h =>
                    ((hmA vx hvx_lt).mpr h) (by rw [l71_getD_lt (by wr_omega)]; exact hcond_5)
                  have hrem : F0 + F0 - (es.length + es.length) = 2 + (F0 + F0 - ((es.length + 1) + (es.length + 1))) := by wr_omega
                  rw [hrem]
                  sep_apply l71_block_split (qPtr + 2 + (es.length + es.length)) 2
                    (F0 + F0 - ((es.length + 1) + (es.length + 1)))
                  sep_apply l71_list_of_block (qPtr + 2 + (es.length + es.length)) 2
                  rcases l71_len2 (by assumption : l_1.length = 2) with ⟨ze0, ze1, rfl⟩
                  sep_apply (show Assn.list (qPtr + 2 + (es.length + es.length)) [ze0, ze1] =
                      (qPtr + 2 + (es.length + es.length) ↦ ze0) *
                      (qPtr + 2 + (es.length + es.length) + 1 ↦ ze1) by
                    simp [Assn.list_cons])
                  sep_step; sep_step; sep_step; sep_step -- seq_assoc; seq_assoc; store u; store v
                  have hjoin : Assn.list (qPtr + 2) (edgeCells es) *
                      (qPtr + 2 + (es.length + es.length) ↦ ux) *
                      (qPtr + 2 + (es.length + es.length) + 1 ↦ vx) =
                      Assn.list (qPtr + 2) (edgeCells (es ++ [(ux, vx)])) := by
                    unfold edgeCells
                    rw [List.flatMap_append, List.flatMap_singleton, Assn.list_append,
                      show (List.flatMap (fun e : ℕ × ℕ => [e.1, e.2]) es).length = es.length + es.length from
                        length_edgeCells es,
                      Assn.list_cons, Assn.list_singleton, mul_assoc]
                  sep_apply hjoin
                  rw [show qPtr + 2 + (es.length + es.length) + 2 =
                      qPtr + 2 + ((es ++ [(ux, vx)]).length + (es ++ [(ux, vx)]).length) by simp; wr_omega,
                    show F0 + F0 - ((es.length + 1) + (es.length + 1)) =
                      F0 + F0 - ((es ++ [(ux, vx)]).length + (es ++ [(ux, vx)]).length) by simp]
                  sep_run
                  · intro e he
                    rcases List.mem_append.mp he with he | he
                    · exact hinv_3 e he
                    · simp only [List.mem_singleton] at he; subst he; exact ⟨hux_lt, hvx_lt⟩
                  · intro y hy
                    subst hqCnt
                    by_cases hyx : y.1 < x
                    · have hget : ((fq.set x 0).set x (es.length + 1)).getD y.1 0 = fq.getD y.1 0 := by
                        rw [l71_getD_set (by wr_omega), ite_eq_right (by wr_omega), hfq1_old y hyx]
                      have hprev := hinv_4 y hyx
                      rw [hget]
                      refine ⟨hprev.1, fun qid hq => ?_⟩
                      obtain ⟨hqlt, hrr, u', v', h1, h2, h3, h4, h5⟩ := hprev.2 qid hq
                      refine ⟨by simp; wr_omega, hrr, u', v', h1, h2, h3, h4, ?_⟩
                      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hqlt,
                        ← List.getD_eq_getElem _ _ hqlt]; exact h5
                    · have hy_eq : y = fx := Fin.ext (by dsimp only [fx]; wr_omega); subst hy_eq
                      have hget : ((fq.set x 0).set x (es.length + 1)).getD fx.1 0 = es.length + 1 := by
                        rw [l71_getD_set (by wr_omega), ite_eq_left rfl]
                      rw [hget]
                      refine ⟨⟨fun h => by wr_omega, fun h => absurd ⟨hrx, ux, vx, hlabx, hlab0, hu_notA, hv_notA⟩ h⟩,
                        fun qid hq => ?_⟩
                      have hqeq : qid = es.length := by wr_omega
                      subst hqeq
                      refine ⟨by simp, hrx, ux, vx, hlabx, hlab0, hu_notA, hv_notA, ?_⟩
                      rw [List.getD_eq_getElem _ _ (by simp)]; simp
                · have hv_inA : vx ∈ s.A' := (hmA vx hvx_lt).mp (by rw [l71_getD_lt (by wr_omega)]; exact hcond_5)
                  sep_run
                  intro y hy
                  by_cases hyx : y.1 < x
                  · rw [hfq1_old y hyx]; exact hinv_4 y hyx
                  · have hy_eq : y = fx := Fin.ext (by dsimp only [fx]; wr_omega); subst hy_eq; rw [hfq1_x]
                    refine ⟨⟨fun _ ⟨_, u', v', _, h2, _, hv'⟩ => (by rw [hlab0] at h2; cases h2; exact hv' hv_inA), fun _ => rfl⟩, fun _ h => by wr_omega⟩
              · have hu_inA : ux ∈ s.A' := (hmA ux hux_lt).mp (by rw [l71_getD_lt (by wr_omega)]; exact hcond_4)
                sep_run
                intro y hy
                by_cases hyx : y.1 < x
                · rw [hfq1_old y hyx]; exact hinv_4 y hyx
                · have hy_eq : y = fx := Fin.ext (by dsimp only [fx]; wr_omega); subst hy_eq; rw [hfq1_x]
                  refine ⟨⟨fun _ ⟨_, u', v', h1, _, hu', _⟩ => (by rw [hlabx] at h1; cases h1; exact hu' hu_inA), fun _ => rfl⟩, fun _ h => by wr_omega⟩
          · have hlab0_none : s.M.lab (s.M.t0 fx) = none := by
              simp only [List.getElem_ofFn, ht0_val] at hcond_3
              cases h : s.M.lab (s.M.t0 fx) <;> simp [h, labCode] at hcond_3 ⊢
            sep_run
            intro y hy
            by_cases hyx : y.1 < x
            · rw [hfq1_old y hyx]; exact hinv_4 y hyx
            · have hy_eq : y = fx := Fin.ext (by dsimp only [fx]; wr_omega); subst hy_eq; rw [hfq1_x]
              refine ⟨⟨fun _ ⟨_, _, _, _, h2, _, _⟩ => (by rw [hlab0_none] at h2; cases h2), fun _ => rfl⟩,
                fun _ h => by wr_omega⟩
      · have hlabx_none : s.M.lab fx = none := by
          simp only [List.getElem_ofFn] at hcond_2
          dsimp only [fx] at hcond_2 ⊢
          cases h : s.M.lab ⟨x, hx_lt⟩ <;> simp [h, labCode] at hcond_2 ⊢
        sep_run
        intro y hy
        by_cases hyx : y.1 < x
        · rw [hfq1_old y hyx]; exact hinv_4 y hyx
        · have hy_eq : y = fx := Fin.ext (by dsimp only [fx]; wr_omega); subst hy_eq; rw [hfq1_x]
          refine ⟨⟨fun _ ⟨_, _, _, h1, _, _, _⟩ => (by rw [hlabx_none] at h1; cases h1), fun _ => rfl⟩,
            fun _ h => by wr_omega⟩
    · have hrx_f : s.M.real fx = false := by
        simp only [List.getElem_ofFn] at hcond_1
        dsimp only [fx]
        cases hr : s.M.real ⟨x, hx_lt⟩ <;> simp [hr] at hcond_1 ⊢
      sep_step; sep_step
      intro y hy
      by_cases hyx : y.1 < x
      · rw [hfq1_old y hyx]; exact hinv_4 y hyx
      · have hy_eq : y = fx := Fin.ext (by dsimp only [fx]; wr_omega); subst hy_eq; rw [hfq1_x]
        refine ⟨⟨fun _ ⟨hr, _⟩ => (by rw [hrx_f] at hr; cases hr), fun _ => rfl⟩, fun _ h => by wr_omega⟩
  · have hx_eq : x = F0 := by wr_omega
    subst hx_eq
    sep_step
    let Gq : Graph := ⟨s.n, es⟩
    have hGq_enc : (qPtr ↦ s.n) * (qPtr + 1 ↦ es.length) * Assn.list (qPtr + 2) (edgeCells es) =
        Assn.list qPtr Gq.encode := by rw [list_encode_eq qPtr Gq]; rfl
    sep_apply hGq_enc
    sep_apply (l71_baseMap_encode_split mPtr s.M).symm
    have hGq_len : Gq.encode.length = 2 + (es.length + es.length) := by
      simp [Graph.encode, encPairs, Gq, List.length_flatMap]; wr_omega
    rw [show qPtr + 2 + (es.length + es.length) = qPtr + Gq.encode.length by wr_omega,
      show F0 + F0 - (es.length + es.length) = 2 + 2 * F0 - Gq.encode.length by wr_omega]
    have hGqm : Gq.m ≤ s.M.F := by dsimp only [Gq, Graph.m]; wr_omega
    sep_run
    exact fun y => hinv_4 y y.2
  · intro e he; cases he

/-- Build `(baseMapRestrict M A' F).encode` at `mRestPtr` using two flat `while` loops for `lab`
and `real`. -/
wram_def l71BuildRestMap (copyP : ℕ) (mPtr, markA', flagQidPtr, inFBasePtr, mRestPtr) {
  F0 := mem[mPtr]
  tmp := copyP(mPtr, mRestPtr, 1 + F0 + F0 + F0)
  labSrc := mPtr + 1 + F0 + F0 + F0
  labDst := mRestPtr + 1 + F0 + F0 + F0
  realDst := labDst + F0
  x := 0
  while x < F0 {
    lu := mem[labSrc + x]
    if lu {
      if mem[markA' + (lu - 1)] == 0 {
        mem[labDst + x] := lu
      } else {
        mem[labDst + x] := 0
      }
    } else {
      mem[labDst + x] := 0
    }
    lu := 0
    x := x + 1
  }
  x := 0
  while x < F0 {
    qid := mem[flagQidPtr + x]
    if qid {
      if mem[inFBasePtr + (qid - 1)] {
        mem[realDst + x] := 1
      } else {
        mem[realDst + x] := 0
      }
    } else {
      mem[realDst + x] := 0
    }
    qid := 0
    x := x + 1
  }
  return F0
}

structure L71BuildRestMapInput where
  M : BaseMap
  n : ℕ
  markA' : List ℕ
  A' : Finset ℕ
  F : SimpleGraph ℕ
  Gq : Graph
  flagQid : List ℕ
  inFBase : List ℕ

def l71BuildRestMapSpec (w : ℕ) : Spec L71BuildRestMapInput where
  pre := fun s args => ⨆ (mPtr : ℕ) (maPtr : ℕ) (fqPtr : ℕ) (inFPtr : ℕ) (mrPtr : ℕ),
    ⌜args = [mPtr, maPtr, fqPtr, inFPtr, mrPtr] ∧
      s.M.IsValid ∧ s.markA'.length = s.n ∧
      (∀ v, s.M.IsNode v → v < s.n) ∧
      (∀ v < s.n, s.markA'.getD v 0 ≠ 0 ↔ v ∈ s.A') ∧
      s.flagQid.length = s.M.F ∧ s.inFBase.length = s.Gq.m ∧
      (∀ eid < s.Gq.m, s.inFBase.getD eid 0 ≠ 0 ↔
        s.F.Adj (s.Gq.edges.getD eid (0, 0)).1 (s.Gq.edges.getD eid (0, 0)).2) ∧
      (∀ x : Fin s.M.F,
        (s.flagQid.getD x.1 0 = 0 ↔
          ¬ (s.M.real x = true ∧ ∃ u v, s.M.lab x = some u ∧ s.M.lab (s.M.t0 x) = some v ∧
            u ∉ s.A' ∧ v ∉ s.A')) ∧
        (∀ qid, s.flagQid.getD x.1 0 = qid + 1 →
          qid < s.Gq.m ∧ s.M.real x = true ∧
          ∃ u v, s.M.lab x = some u ∧ s.M.lab (s.M.t0 x) = some v ∧
            u ∉ s.A' ∧ v ∉ s.A' ∧ s.Gq.edges.getD qid (0, 0) = (u, v))) ∧
      mPtr + (1 + 5 * s.M.F) < 2 ^ w ∧
      maPtr + s.n < 2 ^ w ∧
      fqPtr + s.M.F < 2 ^ w ∧
      inFPtr + s.Gq.m < 2 ^ w ∧
      mrPtr + (1 + 5 * s.M.F) < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list mPtr s.M.encode *
    Assn.list maPtr s.markA' *
    Assn.list fqPtr s.flagQid *
    Assn.list inFPtr s.inFBase *
    Assn.block mrPtr (1 + 5 * s.M.F)
  post := fun s args ret => ⨆ (mPtr : ℕ) (maPtr : ℕ) (fqPtr : ℕ) (inFPtr : ℕ) (mrPtr : ℕ),
    ⌜args = [mPtr, maPtr, fqPtr, inFPtr, mrPtr] ∧ ret = s.M.F⌝ *
    Assn.list mPtr s.M.encode *
    Assn.list maPtr s.markA' *
    Assn.list fqPtr s.flagQid *
    Assn.list inFPtr s.inFBase *
    Assn.list mrPtr (baseMapRestrict s.M s.A' s.F).encode

theorem l71BuildRestMap_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l71BuildRestMap copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((l71BuildRestMapSpec w).withCost fun s _ => 220 * s.M.F + 90) := by
  sep_enter s with hM hmAl hMn hmA hfq_l hin_l hin_iff hfq_iff hmF hmaF hfqF hinF hmrF hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set F0 := s.M.F
  wr_set Mr := baseMapRestrict s.M s.A' s.F
  have hml : s.M.toMap.encode.length = 1 + F0 + F0 + F0 := by simp [Map.encode, F0]; wr_omega
  have hM_split : Assn.list mPtr s.M.encode =
      Assn.list mPtr s.M.toMap.encode *
      Assn.list (mPtr + 1 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => labCode (s.M.lab y)) *
      Assn.list (mPtr + 1 + F0 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => (s.M.real y).toNat) := by
    simp only [BaseMap.encode, NodeMap.encode, Assn.list_append, List.length_append, hml,
      List.length_ofFn]
    rw [show mPtr + (1 + F0 + F0 + F0) = mPtr + 1 + F0 + F0 + F0 by wr_omega,
      show mPtr + (1 + F0 + F0 + F0 + F0) = mPtr + 1 + F0 + F0 + F0 + F0 by wr_omega]
  rw [show 1 + 5 * F0 = (1 + F0 + F0 + F0) + (F0 + F0) by wr_omega]
  sep_apply l71_block_split mrPtr (1 + F0 + F0 + F0) (F0 + F0)
  sep_apply l71_block_split (mrPtr + (1 + F0 + F0 + F0)) F0 F0
  sep_apply l71_list_of_block mrPtr (1 + F0 + F0 + F0)
  wr_set dstMap := l
  have hdm_l : dstMap.length = 1 + F0 + F0 + F0 := by assumption
  sep_apply l71_list_of_block (mrPtr + (1 + F0 + F0 + F0)) F0
  wr_set dstLab0 := l_1
  have hdl_l : dstLab0.length = F0 := by assumption
  sep_apply l71_list_of_block (mrPtr + (1 + F0 + F0 + F0) + F0) F0
  wr_set dstReal0 := l_2
  have hdr_l : dstReal0.length = F0 := by assumption
  sep_apply hM_split
  have hm_head : Assn.list mPtr s.M.toMap.encode =
      (mPtr ↦ F0) * Assn.list (mPtr + 1) s.M.toMap.encode.tail := by
    simp [Map.encode, Assn.list_cons, F0]
  sep_apply hm_head
  sep_step
  sep_apply hm_head.symm
  have hcopy_eq : s.M.toMap.encode.length = dstMap.length := by wr_omega
  rw [← hml]
  sep_step from (s.M.toMap.encode, dstMap)
  rw [hml]
  sep_step with hlabSrc; subst hlabSrc
  sep_step with hlabDst; subst hlabDst
  sep_step; sep_step
  have hmr_addr : mrPtr + (1 + F0 + F0 + F0) = mrPtr + 1 + F0 + F0 + F0 := by wr_omega
  rw [hmr_addr]
  -- Loop 1: `lab`
  sep_while (fun st : ℕ × List ℕ =>
      ⟨[mPtr, maPtr, fqPtr, inFPtr, mrPtr, F0, 0,
        mPtr + 1 + F0 + F0 + F0, mrPtr + 1 + F0 + F0 + F0, mrPtr + 1 + F0 + F0 + F0 + F0,
        st.1, 0, 0],
        st.1 ≤ F0 ∧ st.2.length = F0 ∧
          (∀ y : Fin F0, y.1 < st.1 → st.2.getD y.1 0 = labCode (Mr.lab y)),
        70 * (F0 - st.1) + 70 * F0 + 17,
        [Assn.list mPtr s.M.toMap.encode,
         Assn.list (mPtr + 1 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => labCode (s.M.lab y)),
         Assn.list (mPtr + 1 + F0 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => (s.M.real y).toNat),
         Assn.list maPtr s.markA',
         Assn.list fqPtr s.flagQid,
         Assn.list inFPtr s.inFBase,
         Assn.list mrPtr s.M.toMap.encode,
         Assn.list (mrPtr + 1 + F0 + F0 + F0) st.2,
         Assn.list (mrPtr + 1 + F0 + F0 + F0 + F0) dstReal0]⟩)
    (fun st => F0 - st.1)
    from (0, dstLab0) with ⟨x, dLab⟩
  · have hx_lt : x < F0 := hcond
    let fx : Fin F0 := ⟨x, hx_lt⟩
    have hlab_len : (List.ofFn fun y : Fin F0 => labCode (s.M.lab y)).length = F0 := List.length_ofFn
    sep_step with hlu_eq; subst hlu_eq
    sep_step -- if lu
    · cases hlabx : s.M.lab fx with
      | none => simp [List.getElem_ofFn, fx, hlabx, labCode] at hcond_1
      | some ux =>
        have hlu_val : (List.ofFn fun y : Fin F0 => labCode (s.M.lab y))[x] = ux + 1 := by
          simp [List.getElem_ofFn, fx, hlabx, labCode]
        have hux_lt : ux < s.n := hMn ux ⟨fx, hlabx⟩
        have hsub_u : (List.ofFn fun y : Fin F0 => labCode (s.M.lab y))[x] - 1 = ux := by rw [hlu_val]; wr_omega
        have hma_eq : s.markA'[(List.ofFn fun y : Fin F0 => labCode (s.M.lab y))[x] - 1]'(by wr_omega) =
            s.markA'.getD ux 0 := by
          rw [l71_getD_lt (by wr_omega)]; congr 1
        sep_step -- if markA'[lu - 1] == 0
        · rw [hma_eq] at hcond_2
          have hu_notA : ux ∉ s.A' := fun h => ((hmA ux hux_lt).mpr h) hcond_2
          sep_step; sep_step; sep_step
          intro y hy
          by_cases hyx : y.1 < x
          · rw [l71_getD_set (by wr_omega), ite_eq_right (by wr_omega)]; exact hinv_2 y hyx
          · have hy_eq : y = fx := Fin.ext (by dsimp only [fx]; wr_omega); subst hy_eq
            rw [l71_getD_set (by wr_omega), ite_eq_left rfl, hlu_val]
            have : Mr.lab fx = some ux := baseMapRestrict_lab_eq_some_iff.mpr ⟨hlabx, hu_notA⟩
            rw [this]; rfl
        · rw [hma_eq] at hcond_2
          have hu_inA : ux ∈ s.A' := (hmA ux hux_lt).mp hcond_2
          sep_step; sep_step; sep_step
          intro y hy
          by_cases hyx : y.1 < x
          · rw [l71_getD_set (by wr_omega), ite_eq_right (by wr_omega)]; exact hinv_2 y hyx
          · have hy_eq : y = fx := Fin.ext (by dsimp only [fx]; wr_omega); subst hy_eq
            rw [l71_getD_set (by wr_omega), ite_eq_left rfl]
            have : Mr.lab fx = none := by dsimp [Mr, baseMapRestrict]; simp [hlabx, hu_inA]
            rw [this]; rfl
    · have hlabx : s.M.lab fx = none := by
        simp only [List.getElem_ofFn] at hcond_1
        cases h : s.M.lab fx with
        | none => rfl
        | some ux => dsimp only [fx] at h; rw [h] at hcond_1; simp [labCode] at hcond_1
      sep_step; sep_step; sep_step
      intro y hy
      by_cases hyx : y.1 < x
      · rw [l71_getD_set (by wr_omega), ite_eq_right (by wr_omega)]; exact hinv_2 y hyx
      · have hy_eq : y = fx := Fin.ext (by dsimp only [fx]; wr_omega); subst hy_eq
        rw [l71_getD_set (by wr_omega), ite_eq_left rfl]
        have : Mr.lab fx = none := by dsimp [Mr, baseMapRestrict]; simp [hlabx]
        rw [this]; rfl
  · have hx_eq : x = F0 := by wr_omega
    subst hx_eq
    have hdLab_eq : dLab = List.ofFn fun y : Fin F0 => labCode (Mr.lab y) := by
      apply List.ext_getElem (by simp [hinv_1])
      intro i hi1 hi2
      rw [← l71_getD_lt hi1, List.getElem_ofFn]
      exact hinv_2 ⟨i, by wr_omega⟩ (by wr_omega)
    rw [hdLab_eq]
    sep_step -- x := 0
    -- Loop 2: `real`
    sep_while (fun st : ℕ × List ℕ =>
        ⟨[mPtr, maPtr, fqPtr, inFPtr, mrPtr, F0, 0,
          mPtr + 1 + F0 + F0 + F0, mrPtr + 1 + F0 + F0 + F0, mrPtr + 1 + F0 + F0 + F0 + F0,
          st.1, 0, 0],
          st.1 ≤ F0 ∧ st.2.length = F0 ∧
            (∀ y : Fin F0, y.1 < st.1 → st.2.getD y.1 0 = (Mr.real y).toNat),
          70 * (F0 - st.1) + 8,
          [Assn.list mPtr s.M.toMap.encode,
           Assn.list (mPtr + 1 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => labCode (s.M.lab y)),
           Assn.list (mPtr + 1 + F0 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => (s.M.real y).toNat),
           Assn.list maPtr s.markA',
           Assn.list fqPtr s.flagQid,
           Assn.list inFPtr s.inFBase,
           Assn.list mrPtr s.M.toMap.encode,
           Assn.list (mrPtr + 1 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => labCode (Mr.lab y)),
           Assn.list (mrPtr + 1 + F0 + F0 + F0 + F0) st.2]⟩)
      (fun st => F0 - st.1)
      from (0, dstReal0) with ⟨x2, dReal⟩
    · have hx_lt : x2 < F0 := hcond_1
      let fx : Fin F0 := ⟨x2, hx_lt⟩
      have hreal_iff : Mr.real fx = true ↔
          ∃ qid, s.flagQid.getD x2 0 = qid + 1 ∧ s.inFBase.getD qid 0 ≠ 0 := by
        rw [baseMapRestrict_real_eq_true_iff]
        constructor
        · rintro ⟨hr, u, v, h1, h2, hu, hv, hadj⟩
          have hne0 : s.flagQid.getD x2 0 ≠ 0 := fun h0 =>
            ((hfq_iff fx).1.mp h0) ⟨hr, u, v, h1, h2, hu, hv⟩
          obtain ⟨qid, hq⟩ := Nat.exists_eq_succ_of_ne_zero hne0
          obtain ⟨hqlt, _, u', v', h1', h2', _, _, heq⟩ := (hfq_iff fx).2 qid hq
          rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
          exact ⟨qid, hq, (hin_iff qid hqlt).mpr (by rw [heq]; exact hadj)⟩
        · rintro ⟨qid, hq, hnz⟩
          obtain ⟨hqlt, hr, u, v, h1, h2, hu, hv, heq⟩ := (hfq_iff fx).2 qid hq
          have hadj := (hin_iff qid hqlt).mp hnz
          rw [heq] at hadj
          exact ⟨hr, u, v, h1, h2, hu, hv, hadj⟩
      sep_step with hqid_eq; subst hqid_eq
      sep_step -- if qid
      · obtain ⟨qid, hq⟩ := Nat.exists_eq_succ_of_ne_zero hcond_2
        have hq_get : s.flagQid.getD x2 0 = qid + 1 := by rw [l71_getD_lt (by wr_omega)]; exact hq
        have hqlt : qid < s.Gq.m := ((hfq_iff fx).2 qid hq_get).1
        have hqsub : s.flagQid[x2] - 1 = qid := by wr_omega
        have hinf_eq : s.inFBase[s.flagQid[x2] - 1]'(by wr_omega) = s.inFBase.getD qid 0 := by
          rw [l71_getD_lt (by wr_omega)]; congr 1
        sep_step -- if inFBase[qid - 1]
        · rw [hinf_eq] at hcond_3
          have hrt : Mr.real fx = true :=
            hreal_iff.mpr ⟨qid, hq_get, hcond_3⟩
          sep_step; sep_step; sep_step
          intro y hy
          by_cases hyx : y.1 < x2
          · rw [l71_getD_set (by wr_omega), ite_eq_right (by wr_omega)]; exact hinv_3_2 y hyx
          · have hy_eq : y = fx := Fin.ext (by dsimp only [fx]; wr_omega); subst hy_eq
            rw [l71_getD_set (by wr_omega), ite_eq_left rfl, hrt]; rfl
        · rw [hinf_eq] at hcond_3
          have hrf : Mr.real fx = false := by
            cases hr : Mr.real fx
            · rfl
            · obtain ⟨qid', hq', hnz⟩ := hreal_iff.mp hr
              have : qid' = qid := by wr_omega
              subst this; exact absurd hcond_3 hnz
          sep_step; sep_step; sep_step
          intro y hy
          by_cases hyx : y.1 < x2
          · rw [l71_getD_set (by wr_omega), ite_eq_right (by wr_omega)]; exact hinv_3_2 y hyx
          · have hy_eq : y = fx := Fin.ext (by dsimp only [fx]; wr_omega); subst hy_eq
            rw [l71_getD_set (by wr_omega), ite_eq_left rfl, hrf]; rfl
      · have hrf : Mr.real fx = false := by
          cases hr : Mr.real fx
          · rfl
          · obtain ⟨qid', hq', _⟩ := hreal_iff.mp hr
            rw [l71_getD_lt (by wr_omega)] at hq'; wr_omega
        sep_step; sep_step; sep_step
        intro y hy
        by_cases hyx : y.1 < x2
        · rw [l71_getD_set (by wr_omega), ite_eq_right (by wr_omega)]; exact hinv_3_2 y hyx
        · have hy_eq : y = fx := Fin.ext (by dsimp only [fx]; wr_omega); subst hy_eq
          rw [l71_getD_set (by wr_omega), ite_eq_left rfl, hrf]; rfl
    · have hx2_eq : x2 = F0 := by wr_omega
      subst hx2_eq
      have hdReal_eq : dReal = List.ofFn fun y : Fin F0 => (Mr.real y).toNat := by
        apply List.ext_getElem (by simp [hinv_3_1])
        intro i hi1 hi2
        rw [← l71_getD_lt hi1, List.getElem_ofFn]
        exact hinv_3_2 ⟨i, by wr_omega⟩ (by wr_omega)
      rw [hdReal_eq]
      have hMr_join : Assn.list mrPtr s.M.toMap.encode *
          Assn.list (mrPtr + 1 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => labCode (Mr.lab y)) *
          Assn.list (mrPtr + 1 + F0 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => (Mr.real y).toNat) =
          Assn.list mrPtr Mr.encode := by
        have hMr_enc : Mr.toMap.encode = s.M.toMap.encode := rfl
        simp only [BaseMap.encode, NodeMap.encode, Assn.list_append, List.length_append,
          List.length_ofFn, hMr_enc, hml]
        change Assn.list mrPtr s.M.toMap.encode *
            Assn.list (mrPtr + 1 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => labCode (Mr.lab y)) *
            Assn.list (mrPtr + 1 + F0 + F0 + F0 + F0) (List.ofFn fun y : Fin F0 => (Mr.real y).toNat) =
          Assn.list mrPtr s.M.toMap.encode *
            Assn.list (mrPtr + (1 + F0 + F0 + F0)) (List.ofFn fun y : Fin F0 => labCode (Mr.lab y)) *
            Assn.list (mrPtr + (1 + F0 + F0 + F0 + F0)) (List.ofFn fun y : Fin F0 => (Mr.real y).toNat)
        rw [show mrPtr + (1 + F0 + F0 + F0) = mrPtr + 1 + F0 + F0 + F0 by wr_omega,
          show mrPtr + (1 + F0 + F0 + F0 + F0) = mrPtr + 1 + F0 + F0 + F0 + F0 by wr_omega]
      sep_apply hMr_join
      sep_apply hM_split.symm
      sep_run

/-! ## 6. Surviving-vortex edge collection and filtering -/

/-- Filter edges of one vortex (`ePtr` holds `edgeCells es`, count `eLen`): append all `(u, v)`
with `markZ[u] = 0 ∧ markZ[v] = 0 ∧ u ≠ v` into `outCur + 2 * cnt`, returning new `cnt`. -/
wram_def l71CollectOneVortEdges (ePtr, eLen, markZ, outCur, cnt) {
  i := 0
  while i < eLen {
    u := mem[ePtr + i + i]
    v := mem[ePtr + i + i + 1]
    if mem[markZ + u] == 0 {
      if mem[markZ + v] == 0 {
        if u == v {
          u := u
        } else {
          mem[outCur + cnt + cnt] := u
          mem[outCur + cnt + cnt + 1] := v
          cnt := cnt + 1
        }
      }
    }
    u := 0
    v := 0
    i := i + 1
  }
  return cnt
}

def l71FilterVortEdges (es : List (ℕ × ℕ)) (markZ : List ℕ) : List (ℕ × ℕ) :=
  es.filter fun e => decide (markZ.getD e.1 0 = 0 ∧ markZ.getD e.2 0 = 0 ∧ e.1 ≠ e.2)

structure L71CollectOneInput where
  es : List (ℕ × ℕ)
  markZ : List ℕ
  pref : List (ℕ × ℕ)
  eCap : ℕ

def l71CollectOneVortEdgesSpec (w : ℕ) : Spec L71CollectOneInput where
  pre := fun s args => ⨆ (ePtr : ℕ) (mzPtr : ℕ) (outCur : ℕ),
    ⌜args = [ePtr, s.es.length, mzPtr, outCur, s.pref.length] ∧
      (∀ e ∈ s.es, e.1 < s.markZ.length ∧ e.2 < s.markZ.length) ∧
      s.pref.length + s.es.length ≤ s.eCap ∧
      ePtr + (s.es.length + s.es.length) < 2 ^ w ∧
      mzPtr + s.markZ.length < 2 ^ w ∧
      outCur + (s.eCap + s.eCap) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ePtr (edgeCells s.es) *
    Assn.list mzPtr s.markZ *
    Assn.list outCur (edgeCells s.pref) *
    Assn.block (outCur + (s.pref.length + s.pref.length))
      (s.eCap + s.eCap - (s.pref.length + s.pref.length))
  post := fun s args newCnt => ⨆ (ePtr : ℕ) (mzPtr : ℕ) (outCur : ℕ),
    let out := s.pref ++ l71FilterVortEdges s.es s.markZ
    ⌜args = [ePtr, s.es.length, mzPtr, outCur, s.pref.length] ∧
      newCnt = out.length ∧ out.length ≤ s.eCap⌝ *
    Assn.list ePtr (edgeCells s.es) *
    Assn.list mzPtr s.markZ *
    Assn.list outCur (edgeCells out) *
    Assn.block (outCur + (out.length + out.length)) (s.eCap + s.eCap - (out.length + out.length))

theorem l71CollectOneVortEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l71CollectOneVortEdges) :
    Meets w p f ((l71CollectOneVortEdgesSpec w).withCost fun s _ => 95 * s.es.length + 35) := by
  sep_enter s with hes hcap heF hmF houtF hw1
  wr_set pred : ℕ × ℕ → Bool := fun e =>
    decide (s.markZ.getD e.1 0 = 0 ∧ s.markZ.getD e.2 0 = 0 ∧ e.1 ≠ e.2)
  sep_step -- i := 0
  have hcur0_blk : Assn.block (outCur + (s.pref.length + s.pref.length))
        (s.eCap + s.eCap - (s.pref.length + s.pref.length)) =
      Assn.block (outCur + ((s.pref ++ (s.es.take 0).filter pred).length +
          (s.pref ++ (s.es.take 0).filter pred).length))
        (s.eCap + s.eCap - ((s.pref ++ (s.es.take 0).filter pred).length +
          (s.pref ++ (s.es.take 0).filter pred).length)) := by simp
  sep_apply hcur0_blk
  sep_while (fun i : ℕ =>
      let cur := s.pref ++ (s.es.take i).filter pred
      ⟨[ePtr, s.es.length, mzPtr, outCur, cur.length, i, 0, 0],
        i ≤ s.es.length,
        85 * (s.es.length - i) + 15,
        [Assn.list ePtr (edgeCells s.es),
         Assn.list mzPtr s.markZ,
         Assn.list outCur (edgeCells cur),
         Assn.block (outCur + (cur.length + cur.length)) (s.eCap + s.eCap - (cur.length + cur.length))]⟩)
    (fun i => s.es.length - i) from 0 with i
  · have hi_lt : i < s.es.length := hcond
    wr_set ei := s.es[i]'hi_lt
    have hei := hes ei (List.getElem_mem hi_lt)
    have hei1 : (s.es[i]'hi_lt).1 < s.markZ.length := hei.1
    have hei2 : (s.es[i]'hi_lt).2 < s.markZ.length := hei.2
    wr_set cur := s.pref ++ (s.es.take i).filter pred
    have hcur_le : cur.length ≤ s.pref.length + i := by
      have : ((s.es.take i).filter pred).length ≤ (s.es.take i).length := List.length_filter_le _ _
      simp only [cur, List.length_append, List.length_take] at this ⊢; wr_omega
    have hec_len : (edgeCells s.es).length = s.es.length + s.es.length := length_edgeCells s.es
    have hget_u := l71_edgeCells_getElem_even hi_lt
    have hget_v := l71_edgeCells_getElem_odd hi_lt
    have htake : (s.es.take (i + 1)).filter pred =
        (s.es.take i).filter pred ++ (if pred ei then [ei] else []) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some, List.filter_append]
      simp [List.filter_cons, ei]
    sep_step with hu_eq; rw [hget_u] at hu_eq; subst hu_eq
    sep_step with hv_eq; rw [hget_v] at hv_eq; subst hv_eq
    sep_step -- if markZ[u] == 0
    · sep_step -- if markZ[v] == 0
      · sep_step -- if u == v
        · have hpf : pred ei = false := by
            simp only [pred, decide_eq_false_iff_not, not_and, not_not]; intro _ _; exact hcond_3
          have hnext : s.pref ++ (s.es.take (i + 1)).filter pred = cur := by
            rw [htake, hpf]; simp [cur]
          rw [← hnext]
          sep_run
        · have hpt : pred ei = true := by
            simp only [pred, decide_eq_true_eq, l71_getD_lt hei.1, l71_getD_lt hei.2]
            exact ⟨hcond_1, hcond_2, hcond_3⟩
          have hrem : s.eCap + s.eCap - (cur.length + cur.length) =
              2 + (s.eCap + s.eCap - ((cur.length + 1) + (cur.length + 1))) := by wr_omega
          rw [hrem]
          sep_apply l71_block_split (outCur + (cur.length + cur.length)) 2
            (s.eCap + s.eCap - ((cur.length + 1) + (cur.length + 1)))
          sep_apply l71_list_of_block (outCur + (cur.length + cur.length)) 2
          rcases l71_len2 (by assumption : l.length = 2) with ⟨z0, z1, rfl⟩
          sep_apply (show Assn.list (outCur + (cur.length + cur.length)) [z0, z1] =
              (outCur + (cur.length + cur.length) ↦ z0) *
              (outCur + (cur.length + cur.length) + 1 ↦ z1) by
            simp [Assn.list_cons])
          sep_step; sep_step; sep_step; sep_step -- seq_assoc; store u; store v; cnt++
          have hjoin : Assn.list outCur (edgeCells cur) *
              (outCur + (cur.length + cur.length) ↦ ei.1) *
              (outCur + (cur.length + cur.length) + 1 ↦ ei.2) =
              Assn.list outCur (edgeCells (cur ++ [ei])) := by
            have hlen_ec : (edgeCells cur).length = cur.length + cur.length := length_edgeCells cur
            rw [show edgeCells (cur ++ [ei]) = edgeCells cur ++ [ei.1, ei.2] by simp [edgeCells],
              Assn.list_append, hlen_ec, Assn.list_cons, Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
          sep_apply hjoin
          have hnext : s.pref ++ (s.es.take (i + 1)).filter pred = cur ++ [ei] := by
            rw [htake, hpt]; simp [cur]
          rw [show cur.length + 1 = (cur ++ [ei]).length by simp,
            show outCur + (cur.length + cur.length) + 2 = outCur + ((cur ++ [ei]).length + (cur ++ [ei]).length) by simp; wr_omega,
            ← hnext]
          sep_run
          rw [hcnt, hnext]; simp
      · have hpf : pred ei = false := by
          simp only [pred, decide_eq_false_iff_not, l71_getD_lt hei.2]; intro h; exact hcond_2 h.2.1
        have hnext : s.pref ++ (s.es.take (i + 1)).filter pred = cur := by
          rw [htake, hpf]; simp [cur]
        rw [← hnext]
        sep_run
    · have hpf : pred ei = false := by
        simp only [pred, decide_eq_false_iff_not, l71_getD_lt hei.1]; intro h; exact hcond_1 h.1
      have hnext : s.pref ++ (s.es.take (i + 1)).filter pred = cur := by
        rw [htake, hpf]; simp [cur]
      rw [← hnext]
      sep_run
  · have hi_eq : i = s.es.length := by wr_omega
    subst hi_eq
    rw [List.take_length]
    have hpf : s.es.filter pred = l71FilterVortEdges s.es s.markZ := rfl
    rw [hpf]
    have hle : (s.pref ++ l71FilterVortEdges s.es s.markZ).length ≤ s.eCap := by
      have : (l71FilterVortEdges s.es s.markZ).length ≤ s.es.length := List.length_filter_le _ _
      simp; wr_omega
    sep_run

/-- Collect all filtered edges across all surviving vortices `k = 0..sCnt-1` into `gVortPtr`
(`Graph.encode` with `n` vertices), recording `[vEdgeStart[k], vEdgeEnd[k])`, returning `mVort`. -/
wram_def l71CollectVortEdges (skipP collOneP : ℕ)
    (n, survPtrs, sCnt, markZ, gVortPtr, vEdgeStart, vEdgeEnd, infoPtr) {
  mem[gVortPtr] := n
  cnt := 0
  k := 0
  while k < sCnt {
    vp := mem[survPtrs + k]
    tmp := skipP(vp, infoPtr)
    ePtr := mem[infoPtr + 1]
    eLen := mem[ePtr]
    mem[vEdgeStart + k] := cnt
    cnt := collOneP(ePtr + 1, eLen, markZ, gVortPtr + 2, cnt)
    mem[vEdgeEnd + k] := cnt
    vp := 0
    tmp := 0
    ePtr := 0
    eLen := 0
    k := k + 1
  }
  mem[gVortPtr + 1] := cnt
  return cnt
}

def l71SurvVortEdges (vs : List Vortex) (survFin : List (Fin vs.length)) (markZ : List ℕ)
    (k : ℕ) : List (ℕ × ℕ) :=
  (survFin.take k).flatMap fun i => l71FilterVortEdges (vs[i]).edges markZ

structure L71CollectVortInput where
  vortices : List Vortex
  survPtrs : List ℕ
  vStart : ℕ
  markZ : List ℕ
  n : ℕ
  eCap : ℕ

def l71CollectVortEdgesSpec (w : ℕ) : Spec L71CollectVortInput where
  pre := fun s args => ⨆ (spPtr : ℕ) (mzPtr : ℕ) (gvPtr : ℕ) (vsPtr : ℕ) (vePtr : ℕ) (infoPtr : ℕ),
    let survFin := l71SurvFin s.vortices s.markZ
    ⌜args = [s.n, spPtr, survFin.length, mzPtr, gvPtr, vsPtr, vePtr, infoPtr] ∧
      s.markZ.length = s.n ∧ s.survPtrs.length = survFin.length ∧
      (∀ k : Fin survFin.length, s.survPtrs.getD k.1 0 = s.vStart + l71VortOff s.vortices (survFin[k]).1) ∧
      (∀ W ∈ s.vortices, ∀ e ∈ W.edges, e.1 < s.n ∧ e.2 < s.n) ∧
      (s.vortices.map fun W => W.edges.length).sum ≤ s.eCap ∧
      s.vStart + (s.vortices.flatMap Vortex.encode).length < 2 ^ w ∧
      spPtr + survFin.length < 2 ^ w ∧ mzPtr + s.n < 2 ^ w ∧
      gvPtr + (2 + 2 * s.eCap) < 2 ^ w ∧
      vsPtr + survFin.length < 2 ^ w ∧ vePtr + survFin.length < 2 ^ w ∧
      infoPtr + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list s.vStart (s.vortices.flatMap Vortex.encode) *
    Assn.list spPtr s.survPtrs *
    Assn.list mzPtr s.markZ *
    Assn.block gvPtr (2 + 2 * s.eCap) *
    Assn.block vsPtr survFin.length *
    Assn.block vePtr survFin.length *
    Assn.block infoPtr 4
  post := fun s args mVort => ⨆ (spPtr : ℕ) (mzPtr : ℕ) (gvPtr : ℕ) (vsPtr : ℕ) (vePtr : ℕ)
      (infoPtr : ℕ) (Gv : Graph) (vEdgeStart : List ℕ) (vEdgeEnd : List ℕ),
    let survFin := l71SurvFin s.vortices s.markZ
    ⌜args = [s.n, spPtr, survFin.length, mzPtr, gvPtr, vsPtr, vePtr, infoPtr] ∧
      mVort = Gv.m ∧ Gv.m ≤ s.eCap ∧ Gv.n = s.n ∧ Gv.IsValid ∧
      Gv.edges = l71SurvVortEdges s.vortices survFin s.markZ survFin.length ∧
      vEdgeStart.length = survFin.length ∧ vEdgeEnd.length = survFin.length ∧
      (∀ k : Fin survFin.length,
        vEdgeStart.getD k.1 0 = (l71SurvVortEdges s.vortices survFin s.markZ k.1).length ∧
        vEdgeEnd.getD k.1 0 = (l71SurvVortEdges s.vortices survFin s.markZ (k.1 + 1)).length)⌝ *
    Assn.list s.vStart (s.vortices.flatMap Vortex.encode) *
    Assn.list spPtr s.survPtrs *
    Assn.list mzPtr s.markZ *
    Assn.list gvPtr Gv.encode *
    Assn.block (gvPtr + Gv.encode.length) (2 + 2 * s.eCap - Gv.encode.length) *
    Assn.list vsPtr vEdgeStart *
    Assn.list vePtr vEdgeEnd *
    Assn.block infoPtr 4

private lemma l71_sum_surv_edges_le (vs : List Vortex) (markZ : List ℕ) :
    ((l71SurvFin vs markZ).map fun i => (vs[i]).edges.length).sum ≤
      (vs.map fun W => W.edges.length).sum := by
  have h1 : ∀ (l : List (Fin vs.length)), l.Nodup →
      (l.map fun i => (vs[i]).edges.length).sum ≤ (vs.map fun W => W.edges.length).sum := by
    intro l hnd
    have hsum_vs : (vs.map fun W => W.edges.length).sum =
        ∑ i : Fin vs.length, (vs[i]).edges.length := by
      have : vs.map (fun W => W.edges.length) = List.ofFn fun i : Fin vs.length => (vs[i]).edges.length := by
        apply List.ext_getElem (by simp); intro j hj1 _; simp
      rw [this, List.sum_ofFn]
    have hsum_l : (l.map fun i => (vs[i]).edges.length).sum =
        ∑ i ∈ l.toFinset, (vs[i]).edges.length := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
        rw [Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1), ih hnd.2]
    rw [hsum_l, hsum_vs]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact h1 _ ((List.nodup_finRange _).filter _)

private lemma l71_sum_surv_enc_le (vs : List Vortex) (markZ : List ℕ) :
    ((l71SurvFin vs markZ).map fun i => (vs[i]).encode.length).sum ≤
      (vs.flatMap Vortex.encode).length := by
  have h1 : (vs.flatMap Vortex.encode).length = (vs.map fun W => W.encode.length).sum :=
    List.length_flatMap ..
  rw [h1]
  have h2 : ∀ (l : List (Fin vs.length)), l.Nodup →
      (l.map fun i => (vs[i]).encode.length).sum ≤ (vs.map fun W => W.encode.length).sum := by
    intro l hnd
    have hsum_vs : (vs.map fun W => W.encode.length).sum =
        ∑ i : Fin vs.length, (vs[i]).encode.length := by
      have : vs.map (fun W => W.encode.length) = List.ofFn fun i : Fin vs.length => (vs[i]).encode.length := by
        apply List.ext_getElem (by simp); intro j hj1 _; simp
      rw [this, List.sum_ofFn]
    have hsum_l : (l.map fun i => (vs[i]).encode.length).sum =
        ∑ i ∈ l.toFinset, (vs[i]).encode.length := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
        rw [Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1), ih hnd.2]
    rw [hsum_l, hsum_vs]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact h2 _ ((List.nodup_finRange _).filter _)

set_option maxHeartbeats 1200000 in
theorem l71CollectVortEdges_meets {w : ℕ} {p : Program} {f skipP collOneP : ℕ}
    (hp : p.procs[f]? = some (l71CollectVortEdges skipP collOneP))
    (hskip : Meets w p skipP ((l71SkipVortexSpec w).withCost fun W _ => 50 * W.bags.length + 95))
    (hcoll : Meets w p collOneP ((l71CollectOneVortEdgesSpec w).withCost fun s _ => 95 * s.es.length + 35)) :
    Meets w p f ((l71CollectVortEdgesSpec w).withCost fun s _ =>
      180 * (s.vortices.flatMap Vortex.encode).length + 200 * s.vortices.length + 80) := by
  sep_enter s with hmZl hspL hspEq hVe heCap hvF hspF hmZF hgvF hvsF hveF hinfoF hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set survFin := l71SurvFin s.vortices s.markZ
  wr_set remEnc : ℕ → ℕ := fun k => ((survFin.drop k).map fun i => (s.vortices[i]).encode.length).sum
  have hrem0 : remEnc 0 ≤ (s.vortices.flatMap Vortex.encode).length := by
    simpa [remEnc] using l71_sum_surv_enc_le s.vortices s.markZ
  have hsurv_le_b : survFin.length ≤ s.vortices.length :=
    (List.length_filter_le _ _).trans (by simp)
  rw [show 2 + 2 * s.eCap = 2 + (s.eCap + s.eCap) by wr_omega]
  sep_apply l71_block_split gvPtr 2 (s.eCap + s.eCap)
  sep_apply l71_list_of_block gvPtr 2
  rcases l71_len2 (by assumption : l.length = 2) with ⟨zg0, zg1, rfl⟩
  sep_apply (show Assn.list gvPtr [zg0, zg1] = (gvPtr ↦ zg0) * (gvPtr + 1 ↦ zg1) by
    simp [Assn.list_cons])
  sep_apply l71_list_of_block vsPtr survFin.length
  wr_set vs0 := l
  have hvs0_l : vs0.length = survFin.length := by assumption
  sep_apply l71_list_of_block vePtr survFin.length
  wr_set ve0 := l_1
  have hve0_l : ve0.length = survFin.length := by assumption
  sep_step; sep_step; sep_step
  have hgv0 : Assn.block (gvPtr + 2) (s.eCap + s.eCap) =
      Assn.list (gvPtr + 2) (edgeCells (l71SurvVortEdges s.vortices survFin s.markZ 0)) *
      Assn.block
        (gvPtr + 2 + ((l71SurvVortEdges s.vortices survFin s.markZ 0).length +
          (l71SurvVortEdges s.vortices survFin s.markZ 0).length))
        (s.eCap + s.eCap - ((l71SurvVortEdges s.vortices survFin s.markZ 0).length +
          (l71SurvVortEdges s.vortices survFin s.markZ 0).length)) := by
    simp [l71SurvVortEdges, edgeCells]
  sep_apply hgv0
  sep_while (fun st : ℕ × List ℕ × List ℕ =>
      let k := st.1; let vS := st.2.1; let vE := st.2.2
      let es := l71SurvVortEdges s.vortices survFin s.markZ k
      ⟨[s.n, spPtr, survFin.length, mzPtr, gvPtr, vsPtr, vePtr, infoPtr,
        es.length, k, 0, 0, 0, 0],
        k ≤ survFin.length ∧ vS.length = survFin.length ∧ vE.length = survFin.length ∧
          (∀ j : Fin survFin.length, j.1 < k →
            vS.getD j.1 0 = (l71SurvVortEdges s.vortices survFin s.markZ j.1).length ∧
            vE.getD j.1 0 = (l71SurvVortEdges s.vortices survFin s.markZ (j.1 + 1)).length),
        180 * remEnc k + 200 * (survFin.length - k) + 25,
        [Assn.list s.vStart (s.vortices.flatMap Vortex.encode),
         Assn.list spPtr s.survPtrs,
         Assn.list mzPtr s.markZ,
         (gvPtr ↦ s.n), (gvPtr + 1 ↦ zg1),
         Assn.list (gvPtr + 2) (edgeCells es),
         Assn.block (gvPtr + 2 + (es.length + es.length)) (s.eCap + s.eCap - (es.length + es.length)),
         Assn.list vsPtr vS,
         Assn.list vePtr vE,
         Assn.block infoPtr 4]⟩)
    (fun st => survFin.length - st.1)
    from (0, vs0, ve0) with ⟨k, vS, vE⟩
  · have hk_lt : k < survFin.length := hcond
    wr_set idx := survFin[k]'hk_lt
    wr_set Wk := s.vortices[idx]
    have hWk_mem : Wk ∈ s.vortices := List.getElem_mem idx.2
    have hvp_val : s.survPtrs[k]'(by wr_omega) = s.vStart + l71VortOff s.vortices idx.1 := by
      rw [← l71_getD_lt (by wr_omega)]; exact hspEq ⟨k, hk_lt⟩
    have hvp_fit : s.vStart + l71VortOff s.vortices idx.1 + Wk.encode.length < 2 ^ w := by
      have h1 := l71VortOff_succ (vs := s.vortices) idx.2
      have h2 := l71VortOff_le (vs := s.vortices) (i := idx.1 + 1)
      have heqW : Wk = s.vortices[idx.1]'idx.2 := rfl
      rw [heqW]; wr_omega
    wr_set pref := l71SurvVortEdges s.vortices survFin s.markZ k
    have hnext_es : l71SurvVortEdges s.vortices survFin s.markZ (k + 1) =
        pref ++ l71FilterVortEdges Wk.edges s.markZ := by
      unfold l71SurvVortEdges pref
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
        List.flatMap_append, List.flatMap_singleton]
      rfl
    have hcap_k : pref.length + Wk.edges.length ≤ s.eCap := by
      have h1 : pref.length ≤ ((survFin.take k).map fun i => (s.vortices[i]).edges.length).sum := by
        unfold pref l71SurvVortEdges
        rw [List.length_flatMap]
        have hle_map : ∀ l : List (Fin s.vortices.length),
            (l.map fun i => (l71FilterVortEdges (s.vortices[i]).edges s.markZ).length).sum ≤
            (l.map fun i => (s.vortices[i]).edges.length).sum := by
          intro l; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            have : (l71FilterVortEdges (s.vortices[a]).edges s.markZ).length ≤ (s.vortices[a]).edges.length :=
              List.length_filter_le _ _
            wr_omega
        exact hle_map (survFin.take k)
      have h2 : ((survFin.take k).map fun i => (s.vortices[i]).edges.length).sum + Wk.edges.length =
          ((survFin.take (k + 1)).map fun i => (s.vortices[i]).edges.length).sum := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
          List.map_append, List.sum_append]; simp [Wk, idx]
      have h3 : ((survFin.take (k + 1)).map fun i => (s.vortices[i]).edges.length).sum ≤
          (survFin.map fun i => (s.vortices[i]).edges.length).sum := by
        have hsp := List.take_append_drop (k + 1) survFin
        conv_rhs => rw [← hsp, List.map_append, List.sum_append]
        wr_omega
      have h4 := l71_sum_surv_edges_le s.vortices s.markZ
      dsimp only [survFin] at h1 h2 h3 ⊢; wr_omega
    sep_step with hvp_eq; rw [hvp_val] at hvp_eq; subst hvp_eq
    sep_apply l71_vortices_split s.vStart idx.2
    sep_step from Wk with htmp_eq; subst htmp_eq
    sep_step with hePtr_eq; subst hePtr_eq
    sep_apply l71_vortex_encode_split (s.vStart + l71VortOff s.vortices idx.1) Wk
    sep_step with heLen_eq; subst heLen_eq
    sep_step -- mem[vEdgeStart + k] := cnt
    have he1_fit : s.vStart + l71VortOff s.vortices idx.1 + 1 + Wk.sites.length + 1 + Wk.verts.length + 1 +
        (Wk.edges.length + Wk.edges.length) < 2 ^ w := by
      have := l71_vortex_encode_len_eq Wk; wr_omega
    have hWk_e : ∀ e ∈ Wk.edges, e.1 < s.markZ.length ∧ e.2 < s.markZ.length := fun e he => by
      rw [hmZl]; exact hVe Wk hWk_mem e he
    sep_step from ⟨Wk.edges, s.markZ, pref, s.eCap⟩ with _
    sep_step -- mem[vEdgeEnd + k] := cnt
    -- Refold `infoPtr`, `Wk.encode`, `s.vortices.flatMap Vortex.encode`
    have hinfo_blk : (infoPtr ↦ s.vStart + l71VortOff s.vortices idx.1 + 1 + Wk.sites.length) *
        (infoPtr + 1 ↦ s.vStart + l71VortOff s.vortices idx.1 + 1 + Wk.sites.length + 1 + Wk.verts.length) *
        (infoPtr + 2 ↦ s.vStart + l71VortOff s.vortices idx.1 + 1 + Wk.sites.length + 1 + Wk.verts.length + 1 +
          (Wk.edges.length + Wk.edges.length)) *
        (infoPtr + 3 ↦ Wk.face) ≤ Assn.block infoPtr 4 := by
      have h4 : Assn.list infoPtr
          [s.vStart + l71VortOff s.vortices idx.1 + 1 + Wk.sites.length,
           s.vStart + l71VortOff s.vortices idx.1 + 1 + Wk.sites.length + 1 + Wk.verts.length,
           s.vStart + l71VortOff s.vortices idx.1 + 1 + Wk.sites.length + 1 + Wk.verts.length + 1 +
             (Wk.edges.length + Wk.edges.length),
           Wk.face] ≤ Assn.block infoPtr 4 := Assn.list_le_block rfl
      simpa [Assn.list_cons, Assn.list_singleton, mul_assoc] using h4
    sep_apply hinfo_blk
    sep_apply (l71_vortex_encode_split (s.vStart + l71VortOff s.vortices idx.1) Wk).symm
    sep_apply (l71_vortices_split s.vStart idx.2).symm
    have hrem_step : remEnc k = Wk.encode.length + remEnc (k + 1) := by
      dsimp [remEnc]
      rw [List.drop_eq_getElem_cons hk_lt, List.map_cons, List.sum_cons]; rfl
    have h1 := l71_vortex_bags_len_le_enc Wk
    have h2 := l71_vortex_edges_len_le_enc Wk
    rw [← hnext_es]
    sep_run
    intro j hj
    by_cases hjk : j.1 < k
    · rw [l71_getD_set (by wr_omega), ite_eq_right (by wr_omega), l71_getD_set (by wr_omega), ite_eq_right (by wr_omega)]
      exact hinv_3 j hjk
    · have hjeq : j.1 = k := by wr_omega
      rw [hjeq, l71_getD_set (by wr_omega), ite_eq_left rfl, l71_getD_set (by wr_omega), ite_eq_left rfl, hcnt, hnext_es]
      exact ⟨rfl, rfl⟩
  · have hk_eq : k = survFin.length := by wr_omega
    subst hk_eq
    sep_step -- mem[gVortPtr + 1] := cnt
    let Gv : Graph := ⟨s.n, l71SurvVortEdges s.vortices survFin s.markZ survFin.length⟩
    have hGv_val : Gv.IsValid := by
      intro e he
      simp only [Gv, l71SurvVortEdges, List.mem_flatMap, l71FilterVortEdges, List.mem_filter] at he
      rcases he with ⟨idx, _, heW, _⟩
      exact hVe _ (List.getElem_mem idx.2) e heW
    have hGv_le : Gv.m ≤ s.eCap := by
      have h1 : Gv.m ≤ (survFin.map fun i => (s.vortices[i]).edges.length).sum := by
        simp only [Gv, Graph.m, l71SurvVortEdges, List.take_length, List.length_flatMap]
        have : ∀ l : List (Fin s.vortices.length),
            (l.map fun i => (l71FilterVortEdges (s.vortices[i]).edges s.markZ).length).sum ≤
            (l.map fun i => (s.vortices[i]).edges.length).sum := by
          intro l; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            have : (l71FilterVortEdges (s.vortices[a]).edges s.markZ).length ≤ (s.vortices[a]).edges.length :=
              List.length_filter_le _ _
            wr_omega
        exact this survFin
      exact h1.trans ((l71_sum_surv_edges_le s.vortices s.markZ).trans heCap)
    have hGv_m_eq : (l71SurvVortEdges s.vortices survFin s.markZ survFin.length).length = Gv.m := rfl
    have hGv_e_eq : l71SurvVortEdges s.vortices survFin s.markZ survFin.length = Gv.edges := rfl
    rw [hGv_m_eq, hGv_e_eq]
    have hGv_enc : (gvPtr ↦ s.n) * (gvPtr + 1 ↦ Gv.m) * Assn.list (gvPtr + 2) (edgeCells Gv.edges) =
        Assn.list gvPtr Gv.encode := by
      have h2 : gvPtr + 2 = gvPtr + 1 + 1 := by wr_omega
      rw [h2]; exact (list_encode_eq gvPtr Gv).symm
    sep_apply hGv_enc
    have hGv_len : Gv.encode.length = 2 + (Gv.m + Gv.m) := by
      simp [Graph.encode, encPairs, Graph.m, List.length_flatMap]; wr_omega
    rw [show gvPtr + 2 + (Gv.m + Gv.m) = gvPtr + Gv.encode.length by wr_omega,
      show s.eCap + s.eCap - (Gv.m + Gv.m) = 2 + 2 * s.eCap - Gv.encode.length by wr_omega]
    sep_run
    exact fun j => hinv_3 j j.2

/-- Copy marked edges (`inFVort[e] ≠ 0`) from slice `[lo, hi)` of `srcEdges` into `dstEdges + 2 * cnt`,
returning the new `cnt`. -/
wram_def l71CopyMarkedSlice (srcEdges, inFVort, lo, hi, dstEdges, cnt) {
  e := lo
  while e < hi {
    if mem[inFVort + e] {
      u := mem[srcEdges + e + e]
      v := mem[srcEdges + e + e + 1]
      mem[dstEdges + cnt + cnt] := u
      mem[dstEdges + cnt + cnt + 1] := v
      cnt := cnt + 1
      u := 0
      v := 0
    }
    e := e + 1
  }
  return cnt
}

def l71MarkedSlice (es : List (ℕ × ℕ)) (inF : List ℕ) (lo hi : ℕ) : List (ℕ × ℕ) :=
  ((List.range (hi - lo)).filter fun d => decide (inF.getD (lo + d) 0 ≠ 0)).map
    fun d => es.getD (lo + d) (0, 0)

structure L71CopyMarkedSliceInput where
  es : List (ℕ × ℕ)
  inF : List ℕ
  lo : ℕ
  hi : ℕ
  pref : List (ℕ × ℕ)

def l71CopyMarkedSliceSpec (w : ℕ) : Spec L71CopyMarkedSliceInput where
  pre := fun s args => ⨆ (srcPtr : ℕ) (inFPtr : ℕ) (dstPtr : ℕ),
    ⌜args = [srcPtr, inFPtr, s.lo, s.hi, dstPtr, s.pref.length] ∧
      s.lo ≤ s.hi ∧ s.hi ≤ s.es.length ∧ s.inF.length = s.es.length ∧
      s.pref.length + (s.hi - s.lo) ≤ s.es.length ∧
      srcPtr + (s.es.length + s.es.length) < 2 ^ w ∧
      inFPtr + s.es.length < 2 ^ w ∧
      dstPtr + (s.es.length + s.es.length) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list srcPtr (edgeCells s.es) *
    Assn.list inFPtr s.inF *
    Assn.list dstPtr (edgeCells s.pref) *
    Assn.block (dstPtr + (s.pref.length + s.pref.length))
      (s.es.length + s.es.length - (s.pref.length + s.pref.length))
  post := fun s args newCnt => ⨆ (srcPtr : ℕ) (inFPtr : ℕ) (dstPtr : ℕ),
    let out := s.pref ++ l71MarkedSlice s.es s.inF s.lo s.hi
    ⌜args = [srcPtr, inFPtr, s.lo, s.hi, dstPtr, s.pref.length] ∧
      newCnt = out.length ∧ out.length ≤ s.es.length⌝ *
    Assn.list srcPtr (edgeCells s.es) *
    Assn.list inFPtr s.inF *
    Assn.list dstPtr (edgeCells out) *
    Assn.block (dstPtr + (out.length + out.length))
      (s.es.length + s.es.length - (out.length + out.length))

theorem l71CopyMarkedSlice_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l71CopyMarkedSlice) :
    Meets w p f ((l71CopyMarkedSliceSpec w).withCost fun s _ => 95 * (s.hi - s.lo) + 35) := by
  sep_enter s with hlo hhi hinL hcap hsrcF hinF hdstF hw1
  sep_step -- e := lo
  have hsl0 : s.pref ++ l71MarkedSlice s.es s.inF s.lo s.lo = s.pref := by
    simp [l71MarkedSlice]
  have hcur0_eq : Assn.list dstPtr (edgeCells s.pref) *
      Assn.block (dstPtr + (s.pref.length + s.pref.length))
        (s.es.length + s.es.length - (s.pref.length + s.pref.length)) =
      Assn.list dstPtr (edgeCells (s.pref ++ l71MarkedSlice s.es s.inF s.lo s.lo)) *
      Assn.block (dstPtr + ((s.pref ++ l71MarkedSlice s.es s.inF s.lo s.lo).length +
          (s.pref ++ l71MarkedSlice s.es s.inF s.lo s.lo).length))
        (s.es.length + s.es.length - ((s.pref ++ l71MarkedSlice s.es s.inF s.lo s.lo).length +
          (s.pref ++ l71MarkedSlice s.es s.inF s.lo s.lo).length)) := by
    rw [hsl0]
  sep_apply hcur0_eq
  sep_while (fun e : ℕ =>
      let cur := s.pref ++ l71MarkedSlice s.es s.inF s.lo e
      ⟨[srcPtr, inFPtr, s.lo, s.hi, dstPtr, cur.length, e, 0, 0],
        s.lo ≤ e ∧ e ≤ s.hi,
        85 * (s.hi - e) + 15,
        [Assn.list srcPtr (edgeCells s.es),
         Assn.list inFPtr s.inF,
         Assn.list dstPtr (edgeCells cur),
         Assn.block (dstPtr + (cur.length + cur.length))
           (s.es.length + s.es.length - (cur.length + cur.length))]⟩)
    (fun e => s.hi - e) from s.lo with e
  · have he_lt : e < s.es.length := by wr_omega
    wr_set cur := s.pref ++ l71MarkedSlice s.es s.inF s.lo e
    have hcur_le : cur.length ≤ s.pref.length + (e - s.lo) := by
      have : (l71MarkedSlice s.es s.inF s.lo e).length ≤ e - s.lo := by
        unfold l71MarkedSlice
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
      simp [cur]; wr_omega
    have hstep_sl : l71MarkedSlice s.es s.inF s.lo (e + 1) =
        l71MarkedSlice s.es s.inF s.lo e ++
          if s.inF.getD e 0 ≠ 0 then [s.es.getD e (0, 0)] else [] := by
      unfold l71MarkedSlice
      have h1 : e + 1 - s.lo = (e - s.lo) + 1 := by wr_omega
      have h2 : s.lo + (e - s.lo) = e := by wr_omega
      rw [h1, List.range_succ, List.filter_append, List.map_append, List.filter_singleton, h2]
      by_cases hnz : s.inF.getD e 0 ≠ 0
      · rw [ite_eq_left hnz, decide_eq_true hnz]; simp [h2]
      · rw [ite_eq_right hnz, decide_eq_false hnz]; simp
    sep_step -- if mem[inFVort + e]
    · have hnz : s.inF.getD e 0 ≠ 0 := by rw [l71_getD_lt (by wr_omega)]; exact hcond_1
      have hget_u := l71_edgeCells_getElem_even he_lt
      have hget_v := l71_edgeCells_getElem_odd he_lt
      have hrem : s.es.length + s.es.length - (cur.length + cur.length) =
          2 + (s.es.length + s.es.length - ((cur.length + 1) + (cur.length + 1))) := by wr_omega
      rw [hrem]
      sep_apply l71_block_split (dstPtr + (cur.length + cur.length)) 2
        (s.es.length + s.es.length - ((cur.length + 1) + (cur.length + 1)))
      sep_apply l71_list_of_block (dstPtr + (cur.length + cur.length)) 2
      rcases l71_len2 (by assumption : l.length = 2) with ⟨z0, z1, rfl⟩
      sep_apply (show Assn.list (dstPtr + (cur.length + cur.length)) [z0, z1] =
          (dstPtr + (cur.length + cur.length) ↦ z0) *
          (dstPtr + (cur.length + cur.length) + 1 ↦ z1) by
        simp [Assn.list_cons])
      have hec_len : (edgeCells s.es).length = s.es.length + s.es.length := length_edgeCells s.es
      sep_step; sep_step with hu_s; rw [hget_u] at hu_s; subst hu_s -- seq_assoc; u := ...
      sep_step; sep_step with hv_s; rw [hget_v] at hv_s; subst hv_s
      sep_step; sep_step; sep_step; sep_step
      have hjoin : Assn.list dstPtr (edgeCells cur) *
          (dstPtr + (cur.length + cur.length) ↦ (s.es[e]'he_lt).1) *
          (dstPtr + (cur.length + cur.length) + 1 ↦ (s.es[e]'he_lt).2) =
          Assn.list dstPtr (edgeCells (cur ++ [s.es[e]'he_lt])) := by
        have hlen_ec : (edgeCells cur).length = cur.length + cur.length := length_edgeCells cur
        rw [show edgeCells (cur ++ [s.es[e]'he_lt]) =
              edgeCells cur ++ [(s.es[e]'he_lt).1, (s.es[e]'he_lt).2] by simp [edgeCells],
          Assn.list_append, hlen_ec, Assn.list_cons, Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
      sep_apply hjoin
      have hnext : s.pref ++ l71MarkedSlice s.es s.inF s.lo (e + 1) =
          cur ++ [s.es[e]'he_lt] := by
        rw [hstep_sl, ite_eq_left hnz, List.getD_eq_getElem _ _ he_lt]; simp [cur]
      rw [show cur.length + 1 = (cur ++ [s.es[e]'he_lt]).length by simp,
        show dstPtr + (cur.length + cur.length) + 2 =
          dstPtr + ((cur ++ [s.es[e]'he_lt]).length + (cur ++ [s.es[e]'he_lt]).length) by simp; wr_omega,
        ← hnext]
      sep_run
      rw [hcnt, hnext]; simp
    · have hz : ¬ s.inF.getD e 0 ≠ 0 := by rw [l71_getD_lt (by wr_omega)]; exact not_not.mpr hcond_1
      have hnext : s.pref ++ l71MarkedSlice s.es s.inF s.lo (e + 1) = cur := by
        rw [hstep_sl, ite_eq_right hz]; simp [cur]
      rw [← hnext]
      sep_run
  · have he_eq : e = s.hi := by wr_omega
    subst he_eq
    have hle : (s.pref ++ l71MarkedSlice s.es s.inF s.lo s.hi).length ≤ s.es.length := by
      have : (l71MarkedSlice s.es s.inF s.lo s.hi).length ≤ s.hi - s.lo := by
        unfold l71MarkedSlice; rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
      simp; wr_omega
    sep_run

/-- Copy all marked edges across surviving vortices `k = 0..sCnt-1` from `gVortPtr` into
`gVortFPtr`, recording per-vortex slices `[vfStart[k], vfEnd[k])`, returning `mVortF`. -/
wram_def l71CopyMarkedEdges (sliceP : ℕ)
    (gVortPtr, inFVortPtr, vEdgeStart, vEdgeEnd, sCnt, gVortFPtr, vfStart, vfEnd) {
  n := mem[gVortPtr]
  mem[gVortFPtr] := n
  cnt := 0
  k := 0
  while k < sCnt {
    lo := mem[vEdgeStart + k]
    hi := mem[vEdgeEnd + k]
    mem[vfStart + k] := cnt
    cnt := sliceP(gVortPtr + 2, inFVortPtr, lo, hi, gVortFPtr + 2, cnt)
    mem[vfEnd + k] := cnt
    lo := 0
    hi := 0
    k := k + 1
  }
  mem[gVortFPtr + 1] := cnt
  return cnt
}

structure L71CopyMarkedInput where
  Gv : Graph
  inF : List ℕ
  vEdgeStart : List ℕ
  vEdgeEnd : List ℕ
  sCnt : ℕ

def l71CopyMarkedEdgesSpec (w : ℕ) : Spec L71CopyMarkedInput where
  pre := fun s args => ⨆ (gvPtr : ℕ) (inFPtr : ℕ) (vsPtr : ℕ) (vePtr : ℕ)
      (gvfPtr : ℕ) (vfsPtr : ℕ) (vfePtr : ℕ),
    ⌜args = [gvPtr, inFPtr, vsPtr, vePtr, s.sCnt, gvfPtr, vfsPtr, vfePtr] ∧
      s.Gv.IsValid ∧ s.inF.length = s.Gv.m ∧
      s.vEdgeStart.length = s.sCnt ∧ s.vEdgeEnd.length = s.sCnt ∧
      (s.sCnt = 0 → s.Gv.m = 0) ∧
      (0 < s.sCnt → s.vEdgeStart.getD 0 0 = 0 ∧ s.vEdgeEnd.getD (s.sCnt - 1) 0 = s.Gv.m) ∧
      (∀ k < s.sCnt, s.vEdgeStart.getD k 0 ≤ s.vEdgeEnd.getD k 0 ∧ s.vEdgeEnd.getD k 0 ≤ s.Gv.m) ∧
      (∀ k, k + 1 < s.sCnt → s.vEdgeEnd.getD k 0 = s.vEdgeStart.getD (k + 1) 0) ∧
      gvPtr + s.Gv.encode.length < 2 ^ w ∧
      inFPtr + s.Gv.m < 2 ^ w ∧
      vsPtr + s.sCnt < 2 ^ w ∧ vePtr + s.sCnt < 2 ^ w ∧
      gvfPtr + (2 + 2 * s.Gv.m) < 2 ^ w ∧
      vfsPtr + s.sCnt < 2 ^ w ∧ vfePtr + s.sCnt < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list gvPtr s.Gv.encode *
    Assn.list inFPtr s.inF *
    Assn.list vsPtr s.vEdgeStart *
    Assn.list vePtr s.vEdgeEnd *
    Assn.block gvfPtr (2 + 2 * s.Gv.m) *
    Assn.block vfsPtr s.sCnt *
    Assn.block vfePtr s.sCnt
  post := fun s args mVF => ⨆ (gvPtr : ℕ) (inFPtr : ℕ) (vsPtr : ℕ) (vePtr : ℕ)
      (gvfPtr : ℕ) (vfsPtr : ℕ) (vfePtr : ℕ) (GvF : Graph) (vfStart : List ℕ) (vfEnd : List ℕ),
    ⌜args = [gvPtr, inFPtr, vsPtr, vePtr, s.sCnt, gvfPtr, vfsPtr, vfePtr] ∧
      mVF = GvF.m ∧ GvF.m ≤ s.Gv.m ∧ GvF.n = s.Gv.n ∧ GvF.IsValid ∧
      GvF.edges = l71MarkedSlice s.Gv.edges s.inF 0 s.Gv.m ∧
      vfStart.length = s.sCnt ∧ vfEnd.length = s.sCnt ∧
      (∀ k < s.sCnt,
        vfStart.getD k 0 = (l71MarkedSlice s.Gv.edges s.inF 0 (s.vEdgeStart.getD k 0)).length ∧
        vfEnd.getD k 0 = (l71MarkedSlice s.Gv.edges s.inF 0 (s.vEdgeEnd.getD k 0)).length)⌝ *
    Assn.list gvPtr s.Gv.encode *
    Assn.list inFPtr s.inF *
    Assn.list vsPtr s.vEdgeStart *
    Assn.list vePtr s.vEdgeEnd *
    Assn.list gvfPtr GvF.encode *
    Assn.block (gvfPtr + GvF.encode.length) (2 + 2 * s.Gv.m - GvF.encode.length) *
    Assn.list vfsPtr vfStart *
    Assn.list vfePtr vfEnd

private lemma l71MarkedSlice_append {es : List (ℕ × ℕ)} {inF : List ℕ} {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    l71MarkedSlice es inF a b ++ l71MarkedSlice es inF b c = l71MarkedSlice es inF a c := by
  unfold l71MarkedSlice
  have h1 : c - a = (b - a) + (c - b) := by wr_omega
  rw [h1, List.range_add (n := b - a) (m := c - b), List.filter_append, List.map_append]
  congr 1
  rw [List.filter_map, List.map_map]
  have hf1 : ((fun d => decide (inF.getD (a + d) 0 ≠ 0)) ∘ (fun x => b - a + x)) =
      (fun x => decide (inF.getD (b + x) 0 ≠ 0)) := by
    funext d; simp [show a + (b - a + d) = b + d by wr_omega]
  have hf2 : ((fun d => es.getD (a + d) (0, 0)) ∘ (fun x => b - a + x)) =
      (fun x => es.getD (b + x) (0, 0)) := by
    funext d; simp [show a + (b - a + d) = b + d by wr_omega]
  rw [hf1, hf2]

theorem l71CopyMarkedEdges_meets {w : ℕ} {p : Program} {f sliceP : ℕ}
    (hp : p.procs[f]? = some (l71CopyMarkedEdges sliceP))
    (hslice : Meets w p sliceP ((l71CopyMarkedSliceSpec w).withCost fun s _ => 95 * (s.hi - s.lo) + 35)) :
    Meets w p f ((l71CopyMarkedEdgesSpec w).withCost fun s _ => 110 * s.Gv.m + 130 * s.sCnt + 80) := by
  sep_enter s with hGv hinL hvsL hveL h0 hpos hord hchain hgvF hinF hvsF hveF hgvfF hvfsF hvfeF hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set posOf : ℕ → ℕ := fun k => if k = 0 then 0 else s.vEdgeEnd.getD (k - 1) 0
  have hpos_le : ∀ k ≤ s.sCnt, posOf k ≤ s.Gv.m := fun k hk => by
    dsimp [posOf]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]; exact (hord (k - 1) (by wr_omega)).2
  have hpos_full : posOf s.sCnt = s.Gv.m := by
    dsimp [posOf]
    by_cases hc : s.sCnt = 0
    · simp [hc, h0 hc]
    · simp only [hc, ↓reduceIte]; exact (hpos (by wr_omega)).2
  have hpos_step : ∀ k < s.sCnt, posOf k = s.vEdgeStart.getD k 0 ∧ posOf (k + 1) = s.vEdgeEnd.getD k 0 := by
    intro k hk
    constructor
    · dsimp [posOf]
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte]; exact (hpos (by wr_omega)).1.symm
      · simp only [hk0, ↓reduceIte]
        have hc := hchain (k - 1) (by wr_omega)
        rwa [show k - 1 + 1 = k by wr_omega] at hc
    · simp [posOf]
  rw [show 2 + 2 * s.Gv.m = 2 + (s.Gv.edges.length + s.Gv.edges.length) by
    change 2 + 2 * s.Gv.edges.length = _; wr_omega]
  sep_apply l71_block_split gvfPtr 2 (s.Gv.edges.length + s.Gv.edges.length)
  sep_apply l71_list_of_block gvfPtr 2
  rcases l71_len2 (by assumption : l.length = 2) with ⟨zf0, zf1, rfl⟩
  sep_apply (show Assn.list gvfPtr [zf0, zf1] = (gvfPtr ↦ zf0) * (gvfPtr + 1 ↦ zf1) by
    simp [Assn.list_cons])
  sep_apply l71_list_of_block vfsPtr s.sCnt
  wr_set vfs0 := l
  have hvfs0_l : vfs0.length = s.sCnt := by assumption
  sep_apply l71_list_of_block vfePtr s.sCnt
  wr_set vfe0 := l_1
  have hvfe0_l : vfe0.length = s.sCnt := by assumption
  sep_apply list_encode_eq gvPtr s.Gv
  sep_step with hn; subst hn -- n := mem[gvPtr]
  sep_step; sep_step; sep_step
  have hgv2_fit : gvPtr + 1 + 1 + (s.Gv.m + s.Gv.m) < 2 ^ w := by
    have : s.Gv.encode.length = 2 + 2 * s.Gv.m := by
      simp [Graph.encode, encPairs, Graph.m, List.length_flatMap]; wr_omega
    wr_omega
  have hgv2_a : gvPtr + 1 + 1 = gvPtr + 2 := by wr_omega
  rw [hgv2_a]
  have hgvf0 : Assn.block (gvfPtr + 2) (s.Gv.edges.length + s.Gv.edges.length) =
      Assn.list (gvfPtr + 2) (edgeCells (l71MarkedSlice s.Gv.edges s.inF 0 (posOf 0))) *
      Assn.block
        (gvfPtr + 2 + ((l71MarkedSlice s.Gv.edges s.inF 0 (posOf 0)).length +
          (l71MarkedSlice s.Gv.edges s.inF 0 (posOf 0)).length))
        (s.Gv.edges.length + s.Gv.edges.length -
          ((l71MarkedSlice s.Gv.edges s.inF 0 (posOf 0)).length +
           (l71MarkedSlice s.Gv.edges s.inF 0 (posOf 0)).length)) := by
    simp [posOf, l71MarkedSlice, edgeCells]
  sep_apply hgvf0
  sep_while (fun st : ℕ × List ℕ × List ℕ =>
      let k := st.1; let vfS := st.2.1; let vfE := st.2.2
      let cur := l71MarkedSlice s.Gv.edges s.inF 0 (posOf k)
      ⟨[gvPtr, inFPtr, vsPtr, vePtr, s.sCnt, gvfPtr, vfsPtr, vfePtr,
        s.Gv.n, cur.length, k, 0, 0],
        k ≤ s.sCnt ∧ vfS.length = s.sCnt ∧ vfE.length = s.sCnt ∧
          (∀ j < k,
            vfS.getD j 0 = (l71MarkedSlice s.Gv.edges s.inF 0 (s.vEdgeStart.getD j 0)).length ∧
            vfE.getD j 0 = (l71MarkedSlice s.Gv.edges s.inF 0 (s.vEdgeEnd.getD j 0)).length),
        110 * (s.Gv.m - posOf k) + 120 * (s.sCnt - k) + 25,
        [(gvPtr ↦ s.Gv.n), (gvPtr + 1 ↦ s.Gv.m),
         Assn.list (gvPtr + 2) (edgeCells s.Gv.edges),
         Assn.list inFPtr s.inF,
         Assn.list vsPtr s.vEdgeStart,
         Assn.list vePtr s.vEdgeEnd,
         (gvfPtr ↦ s.Gv.n), (gvfPtr + 1 ↦ zf1),
         Assn.list (gvfPtr + 2) (edgeCells cur),
         Assn.block (gvfPtr + 2 + (cur.length + cur.length))
           (s.Gv.edges.length + s.Gv.edges.length - (cur.length + cur.length)),
         Assn.list vfsPtr vfS,
         Assn.list vfePtr vfE]⟩)
    (fun st => s.sCnt - st.1)
    from (0, vfs0, vfe0) with ⟨k, vfS, vfE⟩
  · have hk_lt : k < s.sCnt := hcond
    obtain ⟨hlo_eq, hhi_eq⟩ := hpos_step k hk_lt
    obtain ⟨hlo_le_hi, hhi_le_m⟩ := hord k hk_lt
    wr_set cur := l71MarkedSlice s.Gv.edges s.inF 0 (posOf k)
    have hcur_le : cur.length ≤ posOf k := by
      unfold cur l71MarkedSlice; rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hnext_cur : l71MarkedSlice s.Gv.edges s.inF 0 (posOf (k + 1)) =
        cur ++ l71MarkedSlice s.Gv.edges s.inF (s.vEdgeStart.getD k 0) (s.vEdgeEnd.getD k 0) := by
      rw [hhi_eq, ← l71MarkedSlice_append (Nat.zero_le _) hlo_le_hi, ← hlo_eq]
    have hlo_get : s.vEdgeStart[k]'(by wr_omega) = s.vEdgeStart.getD k 0 := (l71_getD_lt (by wr_omega)).symm
    have hhi_get : s.vEdgeEnd[k]'(by wr_omega) = s.vEdgeEnd.getD k 0 := (l71_getD_lt (by wr_omega)).symm
    sep_step with hlo_s; rw [hlo_get] at hlo_s; subst hlo_s
    sep_step with hhi_s; rw [hhi_get] at hhi_s; subst hhi_s
    sep_step -- mem[vfStart + k] := cnt
    have hGvm : s.Gv.edges.length = s.Gv.m := rfl
    sep_step from ⟨s.Gv.edges, s.inF, s.vEdgeStart.getD k 0, s.vEdgeEnd.getD k 0, cur⟩ with hcnt
    subst hcnt
    sep_step -- mem[vfEnd + k] := cnt
    rw [← hnext_cur]
    sep_run
    intro j hj
    by_cases hjk : j < k
    · rw [l71_getD_set (by wr_omega), ite_eq_right (by wr_omega), l71_getD_set (by wr_omega), ite_eq_right (by wr_omega)]
      exact hinv_3 j hjk
    · have hjeq : j = k := by wr_omega
      subst hjeq
      rw [l71_getD_set (by wr_omega), ite_eq_left rfl, l71_getD_set (by wr_omega), ite_eq_left rfl]
      exact ⟨by dsimp [cur]; rw [hlo_eq], by rw [hhi_eq]⟩
  · have hk_eq : k = s.sCnt := by wr_omega
    subst hk_eq
    rw [hpos_full]
    sep_step -- mem[gVortFPtr + 1] := cnt
    rw [← hgv2_a]
    sep_apply (list_encode_eq gvPtr s.Gv).symm
    let GvF : Graph := ⟨s.Gv.n, l71MarkedSlice s.Gv.edges s.inF 0 s.Gv.m⟩
    have hGvF_val : GvF.IsValid := by
      intro e he
      simp only [GvF, l71MarkedSlice, List.mem_map, List.mem_filter, List.mem_range] at he
      rcases he with ⟨d, ⟨hd, _⟩, rfl⟩
      have hd' : d < s.Gv.edges.length := by change d < s.Gv.m; wr_omega
      rw [Nat.zero_add, List.getD_eq_getElem _ _ hd']
      exact hGv _ (List.getElem_mem hd')
    have hGvF_le : GvF.m ≤ s.Gv.m := by
      simp only [GvF, Graph.m, l71MarkedSlice, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hGvF_m_eq : (l71MarkedSlice s.Gv.edges s.inF 0 s.Gv.m).length = GvF.m := rfl
    have hGvF_e_eq : l71MarkedSlice s.Gv.edges s.inF 0 s.Gv.m = GvF.edges := rfl
    rw [hGvF_m_eq, hGvF_e_eq]
    have hGvF_enc : (gvfPtr ↦ s.Gv.n) * (gvfPtr + 1 ↦ GvF.m) * Assn.list (gvfPtr + 2) (edgeCells GvF.edges) =
        Assn.list gvfPtr GvF.encode := by
      have h2 : gvfPtr + 2 = gvfPtr + 1 + 1 := by wr_omega
      rw [h2]; exact (list_encode_eq gvfPtr GvF).symm
    sep_apply hGvF_enc
    have hGvF_len : GvF.encode.length = 2 + (GvF.m + GvF.m) := by
      simp [Graph.encode, encPairs, Graph.m, List.length_flatMap]; wr_omega
    rw [show gvfPtr + 2 + (GvF.m + GvF.m) = gvfPtr + GvF.encode.length by wr_omega,
      show s.Gv.edges.length + s.Gv.edges.length - (GvF.m + GvF.m) = 2 + 2 * s.Gv.m - GvF.encode.length by
        change s.Gv.m + s.Gv.m - _ = _; wr_omega]
    sep_run

end MinorDecomp

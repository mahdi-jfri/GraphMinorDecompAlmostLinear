module

public import MinorDecomp.Drivers.SplitWallExtractMath
public import MinorDecomp.Wram.Module
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM subroutines for wall-subdivision extraction (`SplitWallExtractProcs`)

Provides the verified deterministic Word-RAM building blocks used by `extractWall`
(`MinorDecomp/Drivers/SplitWallExtractAlgo.lean`):

1. `weScanBranches` & `weScanTrees`: scan `encLists W_row.branches` and `encLists W_row.branchTrees`
   to fill pointer tables `bPtrs`, `tPtrs`, and `branchOf[0..J.n-1]`.
2. `weRecordEdge`: record one joining edge `joinId k` between wall branches `(u, v)` into the
   `≤ 3` incident-edge slots of `u` and `v`.
3. `weBranchBuildLoc` & `weBranchClearLoc`: build the compact local graph `G_loc` of branch tree
   `(B, T)` using a shared zero-initialized `locId[0..J.n-1]` array, and clear `locId` back to 0.
4. `weBfsRelax` & `weBranchBfs`: single BFS from `r0` on `G_loc`'s incidence arrays producing a
   completed `IsBranchBfsTree`.
5. `weTraceMark`, `weTraceUp`, `weCopyArmFlat`: parent-pointer path tracing and forward/reverse arm
   emission into one flat `Assn.list poolP pool` buffer.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## Shared separation-logic and list helpers -/

lemma we_block_split (a k m : ℕ) :
    Assn.block a (k + m) = Assn.block a k * Assn.block (a + k) m :=
  Assn.block_add a k m

lemma we_merge2 {a b k1 k2 k3 : ℕ} (h1 : a + k1 = b) (h2 : k1 + k2 = k3) :
    Assn.block a k1 * Assn.block b k2 ≤ Assn.block a k3 := by
  subst h1; subst h2; exact le_of_eq (Assn.block_add a k1 k2).symm

lemma we_list_of_block (a n : ℕ) :
    Assn.block a n = ⨆ buf : List ℕ, ⌜buf.length = n⌝ * Assn.list a buf := rfl

lemma we_getD_lt {α : Type*} {l : List α} {i : ℕ} {d : α} (hi : i < l.length) :
    l.getD i d = l[i]'hi :=
  List.getD_eq_getElem l d hi

/-- Offset of list `u` inside `encLists ls` starting at `p`. -/
def encListsOff (p : ℕ) (ls : List (List ℕ)) (u : ℕ) : ℕ :=
  p + 1 + ((ls.take u).flatMap encList).length

lemma encListsOff_zero (p : ℕ) (ls : List (List ℕ)) : encListsOff p ls 0 = p + 1 := by
  simp [encListsOff]

/-- Prefix flatMap step for `encLists`. -/
lemma we_flatMap_encList_take_succ (ls : List (List ℕ)) {u : ℕ} (hu : u < ls.length) :
    (ls.take (u + 1)).flatMap encList =
      (ls.take u).flatMap encList ++ encList (ls[u]'hu) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hu, Option.toList_some,
    List.flatMap_append, List.flatMap_singleton]

lemma encListsOff_succ (p : ℕ) (ls : List (List ℕ)) {u : ℕ} (hu : u < ls.length) :
    encListsOff p ls (u + 1) = encListsOff p ls u + 1 + (ls[u]'hu).length := by
  unfold encListsOff
  rw [we_flatMap_encList_take_succ ls hu, List.length_append]
  simp [encList]; wr_omega

lemma encListsOff_length (p : ℕ) (ls : List (List ℕ)) :
    encListsOff p ls ls.length = p + (encLists ls).length := by
  unfold encListsOff encLists
  simp [List.take_of_length_le le_rfl]; wr_omega

lemma encListsOff_le_end (p : ℕ) (ls : List (List ℕ)) (u : ℕ) :
    encListsOff p ls u ≤ p + (encLists ls).length := by
  unfold encListsOff encLists
  simp only [List.length_cons]
  have hlen : ((ls.take u).flatMap encList).length ≤ (ls.flatMap encList).length := by
    have hsplit : ls = ls.take u ++ ls.drop u := (List.take_append_drop u ls).symm
    conv_rhs => rw [hsplit, List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _
  wr_omega

/-- Focus on element `u` of an `encLists ls` region. -/
lemma we_encLists_focus (p : ℕ) (ls : List (List ℕ)) {u : ℕ} (hu : u < ls.length) :
    Assn.list p (encLists ls) =
      (p ↦ ls.length) *
      Assn.list (p + 1) ((ls.take u).flatMap encList) *
      Assn.list (encListsOff p ls u) (encList (ls[u]'hu)) *
      Assn.list (encListsOff p ls u + (encList (ls[u]'hu)).length)
        ((ls.drop (u + 1)).flatMap encList) := by
  unfold encLists encListsOff
  rw [Assn.list_cons]
  have hcat : ls = ls.take u ++ [ls[u]'hu] ++ ls.drop (u + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hu, List.take_append_drop]
  conv_lhs =>
    arg 2; arg 2
    rw [hcat, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  simp only [Assn.list_append, List.length_append, ← Nat.add_assoc, mul_assoc]

/-- Split `RowWitness.encode` into its three contiguous regions. -/
lemma we_rowWitness_encode_split (p : ℕ) (W : RowWitness) :
    Assn.list p W.encode =
      Assn.list p (encLists W.branches) *
      Assn.list (p + (encLists W.branches).length) (encLists W.branchTrees) *
      (p + (encLists W.branches).length + (encLists W.branchTrees).length ↦ W.joinEdges.length) *
      Assn.list (p + (encLists W.branches).length + (encLists W.branchTrees).length + 1) W.joinEdges := by
  unfold RowWitness.encode encList
  simp only [Assn.list_append, Assn.list_cons, List.length_append, ← Nat.add_assoc, mul_assoc]

lemma we_edgeCells_pair (G : Graph) {eid : ℕ} (h : eid < G.m) :
    (edgeCells G.edges)[eid + eid]'(by rw [length_edgeCells]; unfold Graph.m at h; wr_omega) =
      (G.edges.getD eid (0, 0)).1 ∧
    (edgeCells G.edges)[eid + eid + 1]'(by rw [length_edgeCells]; unfold Graph.m at h; wr_omega) =
      (G.edges.getD eid (0, 0)).2 := by
  have hlen : eid < G.edges.length := h
  rw [we_getD_lt hlen]
  have aux : ∀ (xs : List (ℕ × ℕ)) (i : ℕ) (hi : i < xs.length),
      (edgeCells xs)[i + i]'(by rw [length_edgeCells]; wr_omega) = (xs[i]'hi).1 ∧
      (edgeCells xs)[i + i + 1]'(by rw [length_edgeCells]; wr_omega) = (xs[i]'hi).2 := by
    intro xs
    induction xs with
    | nil => intro i hi; simp at hi
    | cons e tl ih =>
      intro i hi
      cases i with
      | zero => simp [edgeCells]
      | succ k =>
        have hk : k < tl.length := by simpa using hi
        have h1 := (ih k hk).1
        have h2 := (ih k hk).2
        have ha : k + 1 + (k + 1) = k + k + 2 := by wr_omega
        have hb : k + 1 + (k + 1) + 1 = k + k + 1 + 2 := by wr_omega
        constructor
        · simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append, ha,
            List.getElem_cons_succ]
          exact h1
        · simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append, hb,
            List.getElem_cons_succ]
          exact h2
  exact aux G.edges eid hlen

/-! ## 1. `weMarkBranch`, `weScanBranches`, and `weScanTrees` -/

/-- Mark `branchOf[v] := u` for every `v` in `arr[0..len-1]`. -/
wram_def weMarkBranch (arr, len, u, branchOf) {
  for i in 0 .. len {
    v := mem[arr + i]
    mem[branchOf + v] := u
    v := 0
  }
  return 0
}

/-- Specification of `weMarkBranch`. -/
def weMarkBranchSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ) where
  pre := fun (B, u, bo) args => ⨆ (arr : ℕ) (boP : ℕ),
    ⌜args = [arr, B.length, u, boP] ∧
      (∀ v ∈ B, v < bo.length) ∧ 1 < 2 ^ w⌝ *
    Assn.list arr B *
    Assn.list boP bo
  post := fun (B, u, bo) args ret => ⨆ (arr : ℕ) (boP : ℕ) (bo' : List ℕ),
    ⌜args = [arr, B.length, u, boP] ∧ ret = 0 ∧
      bo'.length = bo.length ∧
      (∀ v < bo.length, bo'.getD v 0 = if v ∈ B then u else bo.getD v 0)⌝ *
    Assn.list arr B *
    Assn.list boP bo'

theorem weMarkBranch_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some weMarkBranch) :
    Meets w p f ((weMarkBranchSpec w).withCost fun x _ => 45 * x.1.length + 30) := by
  sep_enter ⟨B, u, bo⟩ with hBlt hw1
  sep_for (fun i (bo1 : List ℕ) =>
      ⟨[arr, B.length, u, boP, i, 0],
        i ≤ B.length ∧ bo1.length = bo.length ∧
          ∀ v < bo.length, bo1.getD v 0 = if v ∈ B.take i then u else bo.getD v 0,
        30 * (B.length - i) + 10,
        [Assn.list arr B, Assn.list boP bo1]⟩) with bo1
  · have hlen := hinv_1; have hget := hinv_2
    have hv_lt : B[i]'hhi < bo.length := hBlt _ (List.getElem_mem hhi)
    sep_step
    sep_step
    sep_run
    intro v hv
    rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
    simp only [List.mem_append, List.mem_singleton]
    by_cases hveq : v = B[i]'hhi
    · subst hveq
      rw [we_getD_lt (by simp [hlen]; exact hv), List.getElem_set_self]
      simp
    · rw [we_getD_lt (by simp [hlen]; exact hv), List.getElem_set_ne (Ne.symm hveq),
        ← we_getD_lt (by wr_omega : v < bo1.length), hget v hv]
      simp [hveq]
  · have hlen := hinv_1; have hget := hinv_2
    rw [List.take_length] at hget
    sep_run

/-- Scan `encLists W_row.branches` at `bStart` (`g2` lists), recording `bPtrs[u] := encListsOff bStart bs u`
and marking `branchOf[v] := u` for every `v ∈ bs[u]` with `u < nWall`. Returns `bStart + (encLists bs).length`. -/
wram_def weScanBranches (markP : ℕ) (bStart, g2, nWall, bPtrs, branchOf) {
  cur := bStart + 1
  for u in 0 .. g2 {
    mem[bPtrs + u] := cur
    len := mem[cur]
    if u < nWall {
      tmp := markP(cur + 1, len, u, branchOf)
    }
    tmp := 0
    cur := cur + 1 + len
    len := 0
  }
  return cur
}

/-- Input bundle for `weScanBranches`. -/
structure WeScanBranchesInput where
  bs : List (List ℕ)
  n : ℕ
  nWall : ℕ
  bPtr0 : List ℕ
  bo0 : List ℕ

/-- Specification of `weScanBranches`. -/
def weScanBranchesSpec (w : ℕ) : Spec WeScanBranchesInput where
  pre := fun s args => ⨆ (bStart : ℕ) (bPtrs : ℕ) (branchOf : ℕ),
    ⌜args = [bStart, s.bs.length, s.nWall, bPtrs, branchOf] ∧
      s.nWall ≤ s.bs.length ∧
      s.bPtr0.length = s.bs.length ∧ s.bo0.length = s.n ∧
      (∀ u < s.nWall, ∀ v ∈ s.bs.getD u [], v < s.n) ∧
      (∀ u < s.nWall, ∀ v < s.nWall, u ≠ v →
        Disjoint (s.bs.getD u []).toFinset (s.bs.getD v []).toFinset) ∧
      (∀ v < s.n, s.bo0.getD v 0 = s.bs.length) ∧
      bStart + (encLists s.bs).length < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list bStart (encLists s.bs) *
    Assn.list bPtrs s.bPtr0 *
    Assn.list branchOf s.bo0
  post := fun s args res => ⨆ (bStart : ℕ) (bPtrs : ℕ) (branchOf : ℕ) (boOut : List ℕ),
    ⌜args = [bStart, s.bs.length, s.nWall, bPtrs, branchOf] ∧
      res = bStart + (encLists s.bs).length ∧
      boOut.length = s.n ∧
      (∀ v < s.n, ∀ u < s.nWall, v ∈ s.bs.getD u [] → boOut.getD v 0 = u) ∧
      (∀ v < s.n, (∀ u < s.nWall, v ∉ s.bs.getD u []) → boOut.getD v 0 = s.bs.length)⌝ *
    Assn.list bStart (encLists s.bs) *
    Assn.list bPtrs ((List.range s.bs.length).map (encListsOff bStart s.bs)) *
    Assn.list branchOf boOut

theorem weScanBranches_meets {w : ℕ} {p : Program} {f markP : ℕ}
    (hp : p.procs[f]? = some (weScanBranches markP))
    (hmark : Meets w p markP ((weMarkBranchSpec w).withCost fun x _ => 45 * x.1.length + 30)) :
    Meets w p f ((weScanBranchesSpec w).withCost fun s _ => 95 * (encLists s.bs).length + 60) := by
  sep_enter s with hnW hbP hbo hlt hdisj hbo0 hfitE hw1
  have hlen_enc : (encLists s.bs).length = 1 + (s.bs.flatMap encList).length := by simp [encLists]; wr_omega
  sep_step -- cur := bStart + 1
  rw [← encListsOff_zero bStart s.bs]
  sep_for (fun u (st : List ℕ × List ℕ) =>
      ⟨[bStart, s.bs.length, s.nWall, bPtrs, branchOf, encListsOff bStart s.bs u, u, 0, 0],
        u ≤ s.bs.length ∧ st.1.length = s.bs.length ∧ st.2.length = s.n ∧
          (∀ j < u, st.1.getD j 0 = encListsOff bStart s.bs j) ∧
          (∀ v < s.n, ∀ j < min u s.nWall, v ∈ s.bs.getD j [] → st.2.getD v 0 = j) ∧
          (∀ v < s.n, (∀ j < min u s.nWall, v ∉ s.bs.getD j []) → st.2.getD v 0 = s.bs.length),
        80 * ((s.bs.drop u).flatMap encList).length + 25,
        [Assn.list bStart (encLists s.bs),
         Assn.list bPtrs st.1,
         Assn.list branchOf st.2]⟩) with ⟨bp, bo⟩
  · have hbp_len := hinv_1; have hbo_len := hinv_2; have hbp_get := hinv_3
    have hbo_in := hinv_4; have hbo_out := hinv_5
    have hdrop_split : ((s.bs.drop u).flatMap encList).length =
        1 + (s.bs[u]'hhi).length + ((s.bs.drop (u + 1)).flatMap encList).length := by
      rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons, List.length_append]
      simp [encList]; wr_omega
    have hsucc_off : encListsOff bStart s.bs (u + 1) = encListsOff bStart s.bs u + 1 + (s.bs[u]'hhi).length :=
      encListsOff_succ bStart s.bs hhi
    have hnext_fit : encListsOff bStart s.bs (u + 1) < 2 ^ w :=
      lt_of_le_of_lt (encListsOff_le_end bStart s.bs (u + 1)) hfitE
    sep_step -- mem[bPtrs + u] := cur
    sep_apply we_encLists_focus bStart s.bs hhi
    have henc_u : Assn.list (encListsOff bStart s.bs u) (encList (s.bs[u]'hhi)) =
        (encListsOff bStart s.bs u ↦ (s.bs[u]'hhi).length) *
        Assn.list (encListsOff bStart s.bs u + 1) (s.bs[u]'hhi) := by
      simp [encList, Assn.list_cons]
    sep_apply henc_u
    sep_step with hlen_eq; subst hlen_eq -- len := mem[cur]
    have hbp_next : ∀ j < u + 1, (bp.set u (encListsOff bStart s.bs u)).getD j 0 = encListsOff bStart s.bs j := by
      intro j hj
      by_cases hju : j = u
      · subst hju; rw [we_getD_lt (by simp [hbp_len]; wr_omega), List.getElem_set_self]
      · rw [we_getD_lt (by simp [hbp_len]; wr_omega), List.getElem_set_ne (Ne.symm hju),
          ← we_getD_lt (by wr_omega : j < bp.length)]
        exact hbp_get j (by wr_omega)
    sep_step -- if u < nWall
    · have hbu_lt : ∀ v ∈ s.bs[u]'hhi, v < bo.length := fun v hv => by
        rw [hbo_len]; exact hlt u hcond v (by rwa [we_getD_lt hhi])
      sep_step from (s.bs[u]'hhi, u, bo) with hbo'_len hbo'_get -- markP
      sep_step -- tmp := 0
      sep_apply henc_u.symm
      sep_apply (we_encLists_focus bStart s.bs hhi).symm
      sep_step with hcur_eq; rw [← hsucc_off] at hcur_eq; subst hcur_eq
      sep_run
      · intro v hv j hj hvj
        rw [hbo'_get v (by wr_omega)]
        by_cases hju : j = u
        · subst hju; rw [we_getD_lt hhi] at hvj; simp [hvj]
        · have hv_not : v ∉ s.bs[u]'hhi := by
            intro hvu
            have hd := hdisj j (by wr_omega) u hcond hju
            exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hvj)
              (List.mem_toFinset.mpr (by rwa [we_getD_lt hhi]))
          simp only [hv_not, ↓reduceIte]
          exact hbo_in v hv j (by wr_omega) hvj
      · intro v hv hall
        rw [hbo'_get v (by wr_omega)]
        have hv_not : v ∉ s.bs[u]'hhi := by
          have := hall u (by wr_omega); rwa [we_getD_lt hhi] at this
        simp only [hv_not, ↓reduceIte]
        exact hbo_out v hv (fun j hj => hall j (by wr_omega))
    · sep_step -- nop
      sep_step -- tmp := 0
      sep_apply henc_u.symm
      sep_apply (we_encLists_focus bStart s.bs hhi).symm
      sep_step with hcur_eq; rw [← hsucc_off] at hcur_eq; subst hcur_eq
      sep_run
      · intro v hv j hj hvj; exact hbo_in v hv j (by wr_omega) hvj
      · intro v hv hall; exact hbo_out v hv (fun j hj => hall j (by wr_omega))
  · have hbp_len := hinv_1; have hbo_len := hinv_2; have hbp_get := hinv_3
    have hbo_in := hinv_4; have hbo_out := hinv_5
    have hbp_eq : bp = (List.range s.bs.length).map (encListsOff bStart s.bs) := by
      apply List.ext_getElem (by simp [hbp_len])
      intro j h1 h2
      rw [← we_getD_lt h1, hbp_get j (by wr_omega), List.getElem_map, List.getElem_range]
    rw [hbp_eq, encListsOff_length]
    sep_run
    · intro v hv u hu hvu; exact hbo_in v hv u (by wr_omega) hvu
    · intro v hv hall; exact hbo_out v hv (fun u hu => hall u (by wr_omega))
  · have hstep_le : s.bs.length ≤ (s.bs.flatMap encList).length := by
      clear * -
      induction s.bs with
      | nil => simp
      | cons b tl ih => simp [encList]; wr_omega
    rw [List.drop_zero, Nat.sub_zero]; wr_omega
  · intro v hv _; exact hbo0 v hv

/-- Scan `encLists W_row.branchTrees` at `tStart` (`g2` lists), recording `tPtrs[u] := encListsOff tStart ts u`.
Returns `tStart + (encLists ts).length`. -/
wram_def weScanTrees (tStart, g2, tPtrs) {
  cur := tStart + 1
  for u in 0 .. g2 {
    mem[tPtrs + u] := cur
    len := mem[cur]
    cur := cur + 1 + len
    len := 0
  }
  return cur
}

/-- Specification of `weScanTrees`. -/
def weScanTreesSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ) where
  pre := fun (ts, tPtr0) args => ⨆ (tStart : ℕ) (tPtrs : ℕ),
    ⌜args = [tStart, ts.length, tPtrs] ∧
      tPtr0.length = ts.length ∧
      tStart + (encLists ts).length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list tStart (encLists ts) *
    Assn.list tPtrs tPtr0
  post := fun (ts, _) args res => ⨆ (tStart : ℕ) (tPtrs : ℕ),
    ⌜args = [tStart, ts.length, tPtrs] ∧
      res = tStart + (encLists ts).length⌝ *
    Assn.list tStart (encLists ts) *
    Assn.list tPtrs ((List.range ts.length).map (encListsOff tStart ts))

theorem weScanTrees_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some weScanTrees) :
    Meets w p f ((weScanTreesSpec w).withCost fun x _ => 45 * x.1.length + 40) := by
  sep_enter ⟨ts, tPtr0⟩ with htP hfitT hw1
  have h1_le_enc : 1 ≤ (encLists ts).length := by simp [encLists]
  sep_step -- cur := tStart + 1
  rw [← encListsOff_zero tStart ts]
  sep_for (fun u (tp : List ℕ) =>
      ⟨[tStart, ts.length, tPtrs, encListsOff tStart ts u, u, 0],
        u ≤ ts.length ∧ tp.length = ts.length ∧ ∀ j < u, tp.getD j 0 = encListsOff tStart ts j,
        30 * (ts.length - u) + 15,
        [Assn.list tStart (encLists ts), Assn.list tPtrs tp]⟩) with tp
  · have htp_len := hinv_1; have htp_get := hinv_2
    have hsucc_off : encListsOff tStart ts (u + 1) = encListsOff tStart ts u + 1 + (ts[u]'hhi).length :=
      encListsOff_succ tStart ts hhi
    have hnext_fit : encListsOff tStart ts (u + 1) < 2 ^ w :=
      lt_of_le_of_lt (encListsOff_le_end tStart ts (u + 1)) hfitT
    sep_step -- mem[tPtrs + u] := cur
    sep_apply we_encLists_focus tStart ts hhi
    have henc_u : Assn.list (encListsOff tStart ts u) (encList (ts[u]'hhi)) =
        (encListsOff tStart ts u ↦ (ts[u]'hhi).length) *
        Assn.list (encListsOff tStart ts u + 1) (ts[u]'hhi) := by
      simp [encList, Assn.list_cons]
    sep_apply henc_u
    sep_step with hlen_eq; subst hlen_eq
    sep_apply henc_u.symm
    sep_apply (we_encLists_focus tStart ts hhi).symm
    sep_step with hcur_eq; rw [← hsucc_off] at hcur_eq; subst hcur_eq
    sep_run
    intro j hj
    by_cases hju : j = u
    · subst hju; rw [we_getD_lt (by simp [htp_len]; wr_omega), List.getElem_set_self]
    · rw [we_getD_lt (by simp [htp_len]; wr_omega), List.getElem_set_ne (Ne.symm hju),
        ← we_getD_lt (by wr_omega : j < tp.length)]
      exact htp_get j (by wr_omega)
  · have htp_len := hinv_1; have htp_get := hinv_2
    have htp_eq : tp = (List.range ts.length).map (encListsOff tStart ts) := by
      apply List.ext_getElem (by simp [htp_len])
      intro j h1 h2
      rw [← we_getD_lt h1, htp_get j (by wr_omega), List.getElem_map, List.getElem_range]
    rw [htp_eq, encListsOff_length]
    sep_run

/-! ## 2. `weRecordEdge`: record one joining edge into the `≤ 3` incident slots of `(u, v)` -/

/-- State of the 4 branch-incidence arrays `(incCnt, incE, incSide, incC)`. -/
structure WeIncState where
  incCnt : List ℕ
  incE : List ℕ
  incSide : List ℕ
  incC : List ℕ

/-- Record edge `k` (`joinEdges[gIdx]`) between wall branches `u ≠ v` (`u, v < nWall`), orienting
endpoints `(c1, c2)` via `branchOf`, and writing `(k, 0, c1)` into branch `u`'s next slot and
`(k, 1, c2)` into branch `v`'s next slot. -/
wram_def weRecordEdge (jPtr, joinPtr, branchOf, incCnt, incE, incSide, incC, k, u, v, gIdx) {
  jEid := mem[joinPtr + gIdx]
  ep := jPtr + 2 + jEid + jEid
  a := mem[ep]
  b := mem[ep + 1]
  ba := mem[branchOf + a]
  if ba == u {
    c1 := a
    c2 := b
  } else {
    c1 := b
    c2 := a
  }
  cu := mem[incCnt + u]
  su := u + u + u + cu
  mem[incE + su] := k
  mem[incSide + su] := 0
  mem[incC + su] := c1
  mem[incCnt + u] := cu + 1
  cv := mem[incCnt + v]
  sv := v + v + v + cv
  mem[incE + sv] := k
  mem[incSide + sv] := 1
  mem[incC + sv] := c2
  mem[incCnt + v] := cv + 1
  return 0
}

/-- Input bundle for `weRecordEdge`. -/
structure WeRecordEdgeInput where
  J : Graph
  joinEdges : List ℕ
  bo : List ℕ
  st : WeIncState
  k : ℕ
  u : ℕ
  v : ℕ
  gIdx : ℕ

/-- Specification of `weRecordEdge`. -/
def weRecordEdgeSpec (w : ℕ) : Spec WeRecordEdgeInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (joinPtr : ℕ) (boP : ℕ) (cntP : ℕ) (eP : ℕ) (sdP : ℕ) (cP : ℕ),
      let jEid := s.joinEdges.getD s.gIdx 0
      let e := s.J.edges.getD jEid (0, 0)
      ⌜args = [jPtr, joinPtr, boP, cntP, eP, sdP, cP, s.k, s.u, s.v, s.gIdx] ∧
        s.J.IsValid ∧ s.bo.length = s.J.n ∧
        s.gIdx < s.joinEdges.length ∧ jEid < s.J.m ∧
        s.u < s.st.incCnt.length ∧ s.v < s.st.incCnt.length ∧ s.u ≠ s.v ∧
        s.st.incE.length = 3 * s.st.incCnt.length ∧
        s.st.incSide.length = 3 * s.st.incCnt.length ∧
        s.st.incC.length = 3 * s.st.incCnt.length ∧
        s.st.incCnt.getD s.u 0 < 3 ∧ s.st.incCnt.getD s.v 0 < 3 ∧
        ((s.bo.getD e.1 0 = s.u ∧ s.bo.getD e.2 0 = s.v) ∨
         (s.bo.getD e.1 0 = s.v ∧ s.bo.getD e.2 0 = s.u)) ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        3 * s.st.incCnt.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list joinPtr s.joinEdges *
      Assn.list boP s.bo *
      Assn.list cntP s.st.incCnt *
      Assn.list eP s.st.incE *
      Assn.list sdP s.st.incSide *
      Assn.list cP s.st.incC
  post := fun s args ret =>
    ⨆ (jPtr : ℕ) (joinPtr : ℕ) (boP : ℕ) (cntP : ℕ) (eP : ℕ) (sdP : ℕ) (cP : ℕ) (c1 : ℕ) (c2 : ℕ),
      let jEid := s.joinEdges.getD s.gIdx 0
      let e := s.J.edges.getD jEid (0, 0)
      let cu := s.st.incCnt.getD s.u 0
      let cv := s.st.incCnt.getD s.v 0
      let su := 3 * s.u + cu
      let sv := 3 * s.v + cv
      ⌜args = [jPtr, joinPtr, boP, cntP, eP, sdP, cP, s.k, s.u, s.v, s.gIdx] ∧
        ret = 0 ∧
        c1 < s.J.n ∧ c2 < s.J.n ∧
        s.bo.getD c1 0 = s.u ∧ s.bo.getD c2 0 = s.v ∧
        Joins e c1 c2⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list joinPtr s.joinEdges *
      Assn.list boP s.bo *
      Assn.list cntP ((s.st.incCnt.set s.u (cu + 1)).set s.v (cv + 1)) *
      Assn.list eP ((s.st.incE.set su s.k).set sv s.k) *
      Assn.list sdP ((s.st.incSide.set su 0).set sv 1) *
      Assn.list cP ((s.st.incC.set su c1).set sv c2)

theorem weRecordEdge_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some weRecordEdge) :
    Meets w p f ((weRecordEdgeSpec w).withCost fun _ _ => 180) := by
  sep_enter s with hJ hboLen hgIdx hjEid hu hv huv heL hsdL hcL hcu hcv hbo_uv hjFit h3Fit hw4
  wr_set jEid := s.joinEdges.getD s.gIdx 0
  wr_set e := s.J.edges.getD jEid (0, 0)
  have he_lt : e.1 < s.J.n ∧ e.2 < s.J.n := by
    have hmem : e ∈ s.J.edges := by
      dsimp [e]; rw [we_getD_lt hjEid]; exact List.getElem_mem hjEid
    exact hJ e hmem
  have hjEnc : s.J.encode.length = 2 + 2 * s.J.m := graph_encode_length s.J
  have hec_len : (edgeCells s.J.edges).length = s.J.m + s.J.m := length_edgeCells s.J.edges
  have hec := we_edgeCells_pair s.J hjEid
  sep_step with hjE_s; rw [← we_getD_lt (d := 0) hgIdx] at hjE_s; subst hjE_s
  sep_apply list_encode_eq jPtr s.J
  have hje_a : jPtr + 1 + 1 = jPtr + 2 := by wr_omega
  rw [hje_a]
  sep_step with hep_s; subst hep_s
  have hep_a : jPtr + 2 + jEid + jEid = jPtr + 2 + (jEid + jEid) := by wr_omega
  have hep_b : jPtr + 2 + jEid + jEid + 1 = jPtr + 2 + (jEid + jEid + 1) := by wr_omega
  sep_step with ha_s; rw [hec.1] at ha_s; subst ha_s
  sep_step with hb_s; rw [hec.2] at hb_s; subst hb_s
  rw [← hje_a]
  sep_apply (list_encode_eq jPtr s.J).symm
  have he1_bo : (s.J.edges.getD jEid (0, 0)).1 < s.bo.length := by rw [hboLen]; exact he_lt.1
  sep_step with hba_s; rw [← we_getD_lt (d := 0) he1_bo] at hba_s; subst hba_s
  have hcu_eq : s.st.incCnt[s.u]'hu = s.st.incCnt.getD s.u 0 := (we_getD_lt hu).symm
  have hcv_eq : (s.st.incCnt.set s.u (s.st.incCnt.getD s.u 0 + 1))[s.v]'(by simp [hv]) =
      s.st.incCnt.getD s.v 0 := by
    rw [List.getElem_set_ne huv, ← we_getD_lt hv]
  have hsu_eq : s.u + s.u + s.u + s.st.incCnt.getD s.u 0 = 3 * s.u + s.st.incCnt.getD s.u 0 := by wr_omega
  have hsv_eq : s.v + s.v + s.v + s.st.incCnt.getD s.v 0 = 3 * s.v + s.st.incCnt.getD s.v 0 := by wr_omega
  sep_step -- if ba == u
  · have hbob : s.bo.getD e.2 0 = s.v := by
      rcases hbo_uv with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · rw [hcond] at h1; exact absurd h1 huv
    sep_step; sep_step with hc1; subst hc1; sep_step with hc2; subst hc2 -- seq_assoc; c1 := a; c2 := b
    sep_step with hcu_s; rw [hcu_eq] at hcu_s; subst hcu_s
    sep_step with hsu_s; rw [hsu_eq] at hsu_s; subst hsu_s
    sep_step; sep_step; sep_step; sep_step
    sep_step with hcv_s; rw [hcv_eq] at hcv_s; subst hcv_s
    sep_step with hsv_s; rw [hsv_eq] at hsv_s; subst hsv_s
    sep_step; sep_step; sep_step; sep_step
    sep_run
    · exact he_lt.2
    · exact Or.inl ⟨rfl, rfl⟩
  · have hbo_flip : s.bo.getD e.1 0 = s.v ∧ s.bo.getD e.2 0 = s.u := by
      rcases hbo_uv with ⟨h1, _⟩ | h2
      · exact absurd h1 hcond
      · exact h2
    sep_step; sep_step with hc1; subst hc1; sep_step with hc2; subst hc2 -- seq_assoc; c1 := b; c2 := a
    sep_step with hcu_s; rw [hcu_eq] at hcu_s; subst hcu_s
    sep_step with hsu_s; rw [hsu_eq] at hsu_s; subst hsu_s
    sep_step; sep_step; sep_step; sep_step
    sep_step with hcv_s; rw [hcv_eq] at hcv_s; subst hcv_s
    sep_step with hsv_s; rw [hsv_eq] at hsv_s; subst hsv_s
    sep_step; sep_step; sep_step; sep_step
    sep_run
    · exact he_lt.2
    · exact hbo_flip.2
    · exact hbo_flip.1
    · unfold Joins; exact Or.inr ⟨rfl, rfl⟩

/-! ## 3. `weBranchBuildLoc` and `weBranchClearLoc` -/

/-- The local compact graph of a branch `(B, T)` with local vertex IDs `locId`. -/
def branchLocGraph (J : Graph) (B T locId : List ℕ) : Graph where
  n := B.length
  edges := T.map fun eid =>
    let e := J.edges.getD eid (0, 0)
    (locId.getD e.1 0, locId.getD e.2 0)

/-- `locId` maps every `B[i]` (`i < B.length`) to `i` and everything outside `B` to `0`. -/
def IsBranchLocId (n : ℕ) (B locId : List ℕ) : Prop :=
  locId.length = n ∧
  (∀ i < B.length, locId.getD (B.getD i 0) 0 = i) ∧
  (∀ v < n, v ∉ B → locId.getD v 0 = 0)

/-- Build the compact local graph `G_loc` of branch `(B, T)` on vertices `0 .. |B| - 1` using the
shared zero-initialized array `locId[0 .. J.n - 1]`. -/
wram_def weBranchBuildLoc (jPtr, bPtr, tPtr, locId, gLocPtr) {
  bLen := mem[bPtr]
  tLen := mem[tPtr]
  for i in 0 .. bLen {
    v := mem[bPtr + 1 + i]
    mem[locId + v] := i
    v := 0
  }
  mem[gLocPtr] := bLen
  mem[gLocPtr + 1] := tLen
  for i in 0 .. tLen {
    eid := mem[tPtr + 1 + i]
    ep := jPtr + 2 + eid + eid
    a := mem[ep]
    b := mem[ep + 1]
    la := mem[locId + a]
    lb := mem[locId + b]
    mem[gLocPtr + 2 + i + i] := la
    mem[gLocPtr + 2 + i + i + 1] := lb
    eid := 0; ep := 0; a := 0; b := 0; la := 0; lb := 0
  }
  return 0
}

/-- Specification of `weBranchBuildLoc`. -/
def weBranchBuildLocSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (J, B, T) args => ⨆ (jPtr : ℕ) (bPtr : ℕ) (tPtr : ℕ) (locIdP : ℕ) (gLocP : ℕ),
    ⌜args = [jPtr, bPtr, tPtr, locIdP, gLocP] ∧
      J.IsValid ∧ B.Nodup ∧ (∀ v ∈ B, v < J.n) ∧
      (∀ eid ∈ T, eid < J.m ∧ (J.edges.getD eid (0, 0)).1 ∈ B ∧ (J.edges.getD eid (0, 0)).2 ∈ B) ∧
      jPtr + J.encode.length < 2 ^ w ∧
      gLocP + (2 + (T.length + T.length)) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list jPtr J.encode *
    Assn.list bPtr (encList B) *
    Assn.list tPtr (encList T) *
    Assn.list locIdP (List.replicate J.n 0) *
    Assn.block gLocP (2 + (T.length + T.length))
  post := fun (J, B, T) args ret =>
    ⨆ (jPtr : ℕ) (bPtr : ℕ) (tPtr : ℕ) (locIdP : ℕ) (gLocP : ℕ) (locId : List ℕ),
      let Gloc := branchLocGraph J B T locId
      ⌜args = [jPtr, bPtr, tPtr, locIdP, gLocP] ∧
        ret = 0 ∧
        IsBranchLocId J.n B locId ∧
        Gloc.IsValid ∧ Gloc.n = B.length ∧ Gloc.m = T.length ∧
        ∀ i < T.length,
          let eid := T.getD i 0
          let e := Gloc.edges.getD i (0, 0)
          e.1 < B.length ∧ e.2 < B.length ∧
          B.getD e.1 0 = (J.edges.getD eid (0, 0)).1 ∧
          B.getD e.2 0 = (J.edges.getD eid (0, 0)).2⌝ *
      Assn.list jPtr J.encode *
      Assn.list bPtr (encList B) *
      Assn.list tPtr (encList T) *
      Assn.list locIdP locId *
      Assn.list gLocP Gloc.encode

private lemma we_edgeCells_set_pair {es : List (ℕ × ℕ)} {buf : List ℕ} {i : ℕ}
    (hi : i < es.length) (hb : i + i + 1 < buf.length) {u v : ℕ} (he : es[i]'hi = (u, v)) :
    ((edgeCells (es.take i) ++ buf.drop (i + i)).set (i + i) u).set (i + i + 1) v =
      edgeCells (es.take (i + 1)) ++ buf.drop (i + 1 + (i + 1)) := by
  have hl1 : (edgeCells (es.take i)).length = i + i := by
    rw [length_edgeCells, List.length_take_of_le (by wr_omega)]
  have hdrop1 : buf.drop (i + i) = buf[i + i]'(by wr_omega) :: buf[i + i + 1]'hb :: buf.drop (i + i + 2) := by
    rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_getElem_cons (by wr_omega)]
  simp only [hdrop1, List.set_append, hl1, lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero,
    show ¬ i + i + 1 < i + i by wr_omega, show i + i + 1 - (i + i) = 1 by wr_omega, List.set_cons_succ]
  have htake : edgeCells (es.take (i + 1)) = edgeCells (es.take i) ++ [u, v] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, he]
    simp [edgeCells]
  rw [htake, List.append_assoc, show i + 1 + (i + 1) = i + i + 2 by wr_omega]
  rfl

set_option maxHeartbeats 600000 in
theorem weBranchBuildLoc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some weBranchBuildLoc) :
    Meets w p f ((weBranchBuildLocSpec w).withCost fun x _ =>
      45 * x.2.1.length + 95 * x.2.2.length + 80) := by
  sep_enter ⟨J, B, T⟩ with hJ hBnd hBlt hTok hjFit hgFit hw1
  have hBenc : Assn.list bPtr (encList B) = (bPtr ↦ B.length) * Assn.list (bPtr + 1) B := by
    simp [encList, Assn.list_cons]
  have hTenc : Assn.list tPtr (encList T) = (tPtr ↦ T.length) * Assn.list (tPtr + 1) T := by
    simp [encList, Assn.list_cons]
  have hjEnc : J.encode.length = 2 + 2 * J.m := graph_encode_length J
  sep_apply hBenc
  sep_apply hTenc
  have hsp2 : 2 + (T.length + T.length) = (1 + 1) + (T.length + T.length) := by wr_omega
  rw [hsp2]
  sep_apply we_block_split gLocP (1 + 1) (T.length + T.length)
  sep_apply we_block_split gLocP 1 1
  sep_apply we_list_of_block gLocP 1
  sep_apply we_list_of_block (gLocP + 1) 1
  sep_apply we_list_of_block (gLocP + (1 + 1)) (T.length + T.length)
  have hb0 : buf.length = 1 := by assumption
  have hb1 : buf_1.length = 1 := by assumption
  have hb2 : buf_2.length = T.length + T.length := by assumption
  rcases List.length_eq_one_iff.mp hb0 with ⟨z0, rfl⟩
  rcases List.length_eq_one_iff.mp hb1 with ⟨z1, rfl⟩
  sep_apply Assn.list_singleton gLocP z0
  sep_apply Assn.list_singleton (gLocP + 1) z1
  sep_step
  sep_step
  -- Loop 1: `locId[B[i]] := i`
  sep_for (fun i (loc : List ℕ) =>
      ⟨[jPtr, bPtr, tPtr, locIdP, gLocP, B.length, T.length, i, 0, 0, 0, 0, 0, 0, 0],
        i ≤ B.length ∧ loc.length = J.n ∧
          (∀ k < i, loc.getD (B.getD k 0) 0 = k) ∧
          (∀ v < J.n, (∀ k < i, B.getD k 0 ≠ v) → loc.getD v 0 = 0),
        35 * (B.length - i) + 95 * T.length + 50,
        [Assn.list jPtr J.encode, (bPtr ↦ B.length), Assn.list (bPtr + 1) B,
         (tPtr ↦ T.length), Assn.list (tPtr + 1) T, Assn.list locIdP loc,
         (gLocP ↦ z0), (gLocP + 1 ↦ z1), Assn.list (gLocP + (1 + 1)) buf_2]⟩) with loc
  · have hloc_len := hinv_1; have hloc_set := hinv_2; have hloc_zero := hinv_3
    have hv_lt : B[i]'hhi < J.n := hBlt _ (List.getElem_mem hhi)
    sep_step
    sep_step
    sep_run
    · intro k hk
      by_cases hki : k = i
      · subst hki; rw [we_getD_lt hhi, we_getD_lt (by simp [hloc_len]; wr_omega), List.getElem_set_self]
      · have hne : B[i]'hhi ≠ B.getD k 0 := by
          rw [we_getD_lt (by wr_omega)]; exact fun h => hki ((List.Nodup.getElem_inj_iff hBnd).mp h.symm)
        have hbk_lt : B.getD k 0 < J.n := hBlt _ (by rw [we_getD_lt (by wr_omega)]; exact List.getElem_mem _)
        rw [we_getD_lt (by rw [List.length_set, hloc_len]; exact hbk_lt), List.getElem_set_ne hne,
          ← we_getD_lt (by rw [hloc_len]; exact hbk_lt)]
        exact hloc_set k (by wr_omega)
    · intro v hv hnone
      have hne : B[i]'hhi ≠ v := fun h => hnone i (by wr_omega) (by rw [we_getD_lt hhi, h])
      rw [we_getD_lt (by simp [hloc_len]; wr_omega), List.getElem_set_ne hne,
        ← we_getD_lt (by wr_omega : v < loc.length)]
      exact hloc_zero v hv (fun k hk => hnone k (by wr_omega))
  · have hloc_len := hinv_1; have hloc_set := hinv_2; have hloc_zero := hinv_3
    have hlocId : IsBranchLocId J.n B loc :=
      ⟨hloc_len, hloc_set, fun v hv hnot => hloc_zero v hv fun k hk hget =>
        hnot (by rw [← hget, we_getD_lt hk]; exact List.getElem_mem hk)⟩
    have hloc_mem : ∀ v ∈ B, loc.getD v 0 < B.length ∧ B.getD (loc.getD v 0) 0 = v := by
      intro v hv
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hv
      have hk_eq : loc.getD v 0 = k := by have := hloc_set k hk; rwa [we_getD_lt hk, hget] at this
      rw [hk_eq]; exact ⟨hk, (we_getD_lt hk).trans hget⟩
    sep_step -- mem[gLocP] := bLen
    sep_step -- mem[gLocP + 1] := tLen
    wr_set Gloc := branchLocGraph J B T loc
    have hGloc_m : Gloc.edges.length = T.length := List.length_map ..
    have hbuf_eq0 : Assn.list (gLocP + (1 + 1)) buf_2 =
        Assn.list (gLocP + 2) (edgeCells (Gloc.edges.take 0) ++ buf_2.drop (0 + 0)) := by
      simp [edgeCells]
    sep_apply hbuf_eq0
    sep_for (fun i =>
        ⟨[jPtr, bPtr, tPtr, locIdP, gLocP, B.length, T.length, i, 0, 0, 0, 0, 0, 0, 0],
          i ≤ T.length,
          80 * (T.length - i) + 15,
          [Assn.list jPtr J.encode, (bPtr ↦ B.length), Assn.list (bPtr + 1) B,
           (tPtr ↦ T.length), Assn.list (tPtr + 1) T, Assn.list locIdP loc,
           (gLocP ↦ B.length), (gLocP + 1 ↦ T.length),
           Assn.list (gLocP + 2) (edgeCells (Gloc.edges.take i) ++ buf_2.drop (i + i))]⟩)
    · have hok := hTok (T[i]'hhi) (List.getElem_mem hhi)
      have ha_lt : (J.edges.getD (T[i]'hhi) (0, 0)).1 < J.n := hBlt _ hok.2.1
      have hb_lt : (J.edges.getD (T[i]'hhi) (0, 0)).2 < J.n := hBlt _ hok.2.2
      have hec_len : (edgeCells J.edges).length = J.m + J.m := length_edgeCells J.edges
      have hec := we_edgeCells_pair J hok.1
      have hcur_len : (edgeCells (Gloc.edges.take i) ++ buf_2.drop (i + i)).length = T.length + T.length := by
        rw [List.length_append, length_edgeCells, List.length_take_of_le (by wr_omega), List.length_drop, hb2]; wr_omega
      sep_step
      sep_apply list_encode_eq jPtr J
      have hj2 : jPtr + 1 + 1 = jPtr + 2 := by wr_omega
      rw [hj2]
      sep_step with hep_s; subst hep_s
      sep_step with ha_s; rw [hec.1] at ha_s; subst ha_s
      sep_step with hb_s; rw [hec.2] at hb_s; subst hb_s
      rw [← hj2]
      sep_apply (list_encode_eq jPtr J).symm
      sep_step with hla_s; subst hla_s
      sep_step with hlb_s; subst hlb_s
      sep_step -- mem[gLocP + 2 + i + i] := la
      sep_step -- mem[gLocP + 2 + i + i + 1] := lb
      sep_step; sep_step; sep_step; sep_step; sep_step -- zero 5 temps
      have hGi : Gloc.edges[i]'(by wr_omega) =
          (loc[(J.edges.getD (T[i]'hhi) (0, 0)).1]'(by wr_omega),
           loc[(J.edges.getD (T[i]'hhi) (0, 0)).2]'(by wr_omega)) := by
        simp only [Gloc, branchLocGraph, List.getElem_map]
        exact Prod.ext (we_getD_lt (by rw [hloc_len]; exact ha_lt))
          (we_getD_lt (by rw [hloc_len]; exact hb_lt))
      rw [we_edgeCells_set_pair (by wr_omega : i < Gloc.edges.length) (by wr_omega : i + i + 1 < buf_2.length) hGi]
      sep_run
    · have hdrop_nil : buf_2.drop (T.length + T.length) = [] := List.drop_eq_nil_of_le (by wr_omega)
      rw [show Gloc.edges.take T.length = Gloc.edges by rw [← hGloc_m, List.take_length],
        hdrop_nil, List.append_nil]
      sep_apply hBenc.symm
      sep_apply hTenc.symm
      have hGenc : (gLocP ↦ B.length) * (gLocP + 1 ↦ T.length) *
          Assn.list (gLocP + 2) (edgeCells Gloc.edges) = Assn.list gLocP Gloc.encode := by
        have h1 : Gloc.n = B.length := rfl
        have h2 : Gloc.m = T.length := hGloc_m
        rw [← h1, ← h2]
        simpa [Nat.add_assoc, mul_assoc] using (list_encode_eq gLocP Gloc).symm
      sep_apply hGenc
      sep_run
      · intro e he
        rcases List.mem_map.mp he with ⟨eid, heidT, rfl⟩
        have hok := hTok eid heidT
        exact ⟨(hloc_mem _ hok.2.1).1, (hloc_mem _ hok.2.2).1⟩
      · intro k hk
        have hok := hTok (T.getD k 0) (by rw [we_getD_lt hk]; exact List.getElem_mem hk)
        have he_eq : Gloc.edges.getD k (0, 0) =
            (loc.getD (J.edges.getD (T.getD k 0) (0, 0)).1 0,
             loc.getD (J.edges.getD (T.getD k 0) (0, 0)).2 0) := by
          rw [we_getD_lt (by wr_omega : k < Gloc.edges.length), we_getD_lt hk]
          simp [Gloc, branchLocGraph]
        rw [he_eq]
        exact ⟨(hloc_mem _ hok.2.1).1, (hloc_mem _ hok.2.2).1,
          (hloc_mem _ hok.2.1).2, (hloc_mem _ hok.2.2).2⟩

/-- Clear `locId[B[i]] := 0` for all `i < |B|`, restoring `locId` to `List.replicate n 0`. -/
wram_def weBranchClearLoc (bPtr, locId) {
  bLen := mem[bPtr]
  for i in 0 .. bLen {
    v := mem[bPtr + 1 + i]
    mem[locId + v] := 0
    v := 0
  }
  return 0
}

/-- Specification of `weBranchClearLoc`. -/
def weBranchClearLocSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, B, locId) args => ⨆ (bPtr : ℕ) (locIdP : ℕ),
    ⌜args = [bPtr, locIdP] ∧ B.Nodup ∧ (∀ v ∈ B, v < n) ∧ IsBranchLocId n B locId ∧ 1 < 2 ^ w⌝ *
    Assn.list bPtr (encList B) *
    Assn.list locIdP locId
  post := fun (n, B, _) args ret => ⨆ (bPtr : ℕ) (locIdP : ℕ),
    ⌜args = [bPtr, locIdP] ∧ ret = 0⌝ *
    Assn.list bPtr (encList B) *
    Assn.list locIdP (List.replicate n 0)

theorem weBranchClearLoc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some weBranchClearLoc) :
    Meets w p f ((weBranchClearLocSpec w).withCost fun x _ => 45 * x.2.1.length + 35) := by
  sep_enter ⟨n, B, locId⟩ with hBnd hBlt hloc hw1
  have hBenc : Assn.list bPtr (encList B) = (bPtr ↦ B.length) * Assn.list (bPtr + 1) B := by
    simp [encList, Assn.list_cons]
  sep_apply hBenc
  sep_step
  sep_for (fun i (cur : List ℕ) =>
      ⟨[bPtr, locIdP, B.length, i, 0],
        i ≤ B.length ∧ cur.length = n ∧
          (∀ k < i, cur.getD (B.getD k 0) 0 = 0) ∧
          (∀ v < n, v ∉ B → cur.getD v 0 = 0),
        30 * (B.length - i) + 15,
        [(bPtr ↦ B.length), Assn.list (bPtr + 1) B, Assn.list locIdP cur]⟩) with cur
  · have hlen := hinv_1; have hclr := hinv_2; have hout := hinv_3
    have hv_lt : B[i]'hhi < n := hBlt _ (List.getElem_mem hhi)
    sep_step
    sep_step
    sep_run
    · intro k hk
      by_cases hki : k = i
      · subst hki; rw [we_getD_lt hhi, we_getD_lt (by simp [hlen]; wr_omega), List.getElem_set_self]
      · have hne : B[i]'hhi ≠ B.getD k 0 := by
          rw [we_getD_lt (by wr_omega)]; exact fun h => hki ((List.Nodup.getElem_inj_iff hBnd).mp h.symm)
        have hbk_lt : B.getD k 0 < n := hBlt _ (by rw [we_getD_lt (by wr_omega)]; exact List.getElem_mem _)
        rw [we_getD_lt (by rw [List.length_set, hlen]; exact hbk_lt), List.getElem_set_ne hne,
          ← we_getD_lt (by rw [hlen]; exact hbk_lt)]
        exact hclr k (by wr_omega)
    · intro v hv hnot
      have hne : B[i]'hhi ≠ v := fun h => hnot (h ▸ List.getElem_mem hhi)
      rw [we_getD_lt (by rw [List.length_set, hlen]; exact hv), List.getElem_set_ne hne,
        ← we_getD_lt (by rw [hlen]; exact hv)]
      exact hout v hv hnot
  · have hlen := hinv_1; have hclr := hinv_2; have hout := hinv_3
    have hcur_eq : cur = List.replicate n 0 := by
      apply List.ext_getElem (by simp [hlen])
      intro v h1 h2
      have hv : v < n := by wr_omega
      rw [List.getElem_replicate, ← we_getD_lt h1]
      by_cases hvB : v ∈ B
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hvB
        have := hclr k hk; rwa [we_getD_lt hk, hget] at this
      · exact hout v hv hvB
    rw [hcur_eq]
    sep_apply hBenc.symm
    sep_run
  · exact hloc.1
  · exact hloc.2.2

/-! ## 4. `weBfsRelax` and `weBranchBfs`: single BFS inside a branch spanning tree -/

/-- Partial BFS invariant for `weBranchBfs` and `weBfsRelax`. -/
def WeBranchBfsInv (J : Graph) (B T : List ℕ) (Gloc : Graph) (r0 qH qT : ℕ)
    (q vis dist parV parE : List ℕ) : Prop :=
  qH ≤ qT ∧ qT ≤ B.length ∧
  q.length = B.length ∧ vis.length = B.length ∧ dist.length = B.length ∧
  parV.length = B.length ∧ parE.length = B.length ∧
  (∀ k < qT, q.getD k 0 < B.length) ∧
  (q.take qT).Nodup ∧
  (∀ x < B.length, vis.getD x 0 = 1 ↔ x ∈ q.take qT) ∧
  (∀ x < B.length, vis.getD x 0 = 0 ∨ vis.getD x 0 = 1) ∧
  vis.getD r0 0 = 1 ∧ dist.getD r0 0 = 0 ∧ parV.getD r0 0 = r0 ∧
  (∀ x < B.length, vis.getD x 0 = 1 → x ≠ r0 →
    parV.getD x 0 < B.length ∧ vis.getD (parV.getD x 0) 0 = 1 ∧
    dist.getD x 0 = dist.getD (parV.getD x 0) 0 + 1 ∧
    ∃ h : parE.getD x 0 < J.m,
      parE.getD x 0 ∈ T ∧
      Joins (J.edge ⟨parE.getD x 0, h⟩) (B.getD x 0) (B.getD (parV.getD x 0) 0)) ∧
  (∀ k < qH, ∀ y ∈ Wram.incNbrList Gloc (q.getD k 0), vis.getD y 0 = 1)

/-- Relax all neighbors of `u` (at distance `du`) in `Gloc`, pushing newly discovered vertices onto
the BFS queue `q` starting at `qT`. Returns the updated queue tail `qT'`. -/
wram_def weBfsRelax (u, du, tPtr, oP, nbP, ebP, qP, visP, distP, parVP, parEP, qT) {
  lo := mem[oP + u]
  hi := mem[oP + u + 1]
  deg := hi - lo
  for d in 0 .. deg {
    y := mem[nbP + lo + d]
    vy := mem[visP + y]
    if vy == 0 {
      mem[visP + y] := 1
      mem[distP + y] := du + 1
      mem[parVP + y] := u
      le := mem[ebP + lo + d]
      je := mem[tPtr + 1 + le]
      mem[parEP + y] := je
      mem[qP + qT] := y
      qT := qT + 1
      le := 0; je := 0
    }
    y := 0; vy := 0
  }
  return qT
}

/-- Input bundle for `weBfsRelax`. -/
structure WeBfsRelaxInput where
  J : Graph
  B : List ℕ
  T : List ℕ
  Gloc : Graph
  r0 : ℕ
  qH : ℕ
  qT : ℕ
  u : ℕ
  q : List ℕ
  vis : List ℕ
  dist : List ℕ
  parV : List ℕ
  parE : List ℕ

/-- Specification of `weBfsRelax`. -/
def weBfsRelaxSpec (w : ℕ) : Spec WeBfsRelaxInput where
  pre := fun s args =>
    ⨆ (tPtr : ℕ) (oP : ℕ) (nbP : ℕ) (ebP : ℕ) (qP : ℕ) (visP : ℕ) (distP : ℕ) (parVP : ℕ) (parEP : ℕ),
      ⌜args = [s.u, s.dist.getD s.u 0, tPtr, oP, nbP, ebP, qP, visP, distP, parVP, parEP, s.qT] ∧
        s.Gloc.IsValid ∧ s.Gloc.n = s.B.length ∧ s.Gloc.m = s.T.length ∧
        (∀ eid ∈ s.T, eid < s.J.m) ∧
        (∀ i < s.T.length,
          let eid := s.T.getD i 0
          let e := s.Gloc.edges.getD i (0, 0)
          e.1 < s.B.length ∧ e.2 < s.B.length ∧
          s.B.getD e.1 0 = (s.J.edges.getD eid (0, 0)).1 ∧
          s.B.getD e.2 0 = (s.J.edges.getD eid (0, 0)).2) ∧
        s.r0 < s.B.length ∧ s.qH < s.qT ∧ s.u = s.q.getD s.qH 0 ∧
        WeBranchBfsInv s.J s.B s.T s.Gloc s.r0 s.qH s.qT s.q s.vis s.dist s.parV s.parE ∧
        s.B.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tPtr (encList s.T) *
      Wram.incAssn oP nbP ebP s.Gloc *
      Assn.list qP s.q *
      Assn.list visP s.vis *
      Assn.list distP s.dist *
      Assn.list parVP s.parV *
      Assn.list parEP s.parE
  post := fun s args qT' =>
    ⨆ (tPtr : ℕ) (oP : ℕ) (nbP : ℕ) (ebP : ℕ) (qP : ℕ) (visP : ℕ) (distP : ℕ) (parVP : ℕ) (parEP : ℕ)
      (q' : List ℕ) (vis' : List ℕ) (dist' : List ℕ) (parV' : List ℕ) (parE' : List ℕ),
      ⌜args = [s.u, s.dist.getD s.u 0, tPtr, oP, nbP, ebP, qP, visP, distP, parVP, parEP, s.qT] ∧
        s.qT ≤ qT' ∧
        WeBranchBfsInv s.J s.B s.T s.Gloc s.r0 (s.qH + 1) qT' q' vis' dist' parV' parE' ∧
        q'.take s.qT = s.q.take s.qT⌝ *
      Assn.list tPtr (encList s.T) *
      Wram.incAssn oP nbP ebP s.Gloc *
      Assn.list qP q' *
      Assn.list visP vis' *
      Assn.list distP dist' *
      Assn.list parVP parV' *
      Assn.list parEP parE'

private lemma we_targets_getElem {n : ℕ} {N : ℕ → List ℕ} {u d : ℕ}
    (hu : u < n) (hd : d < (N u).length) :
    (targets n N)[start N u + d]'(by
        rw [length_targets]
        have h1 := start_mono N (Nat.succ_le_of_lt hu)
        rw [start_succ] at h1; wr_omega) =
      (N u)[d]'hd := by
  have h1 : (targets n N).getD (start N u + d) 0 = (N u).getD d 0 := targets_getD hu hd
  rw [we_getD_lt, we_getD_lt hd] at h1
  exact h1

private lemma we_inc_edge_joins {J Gloc : Graph} {B T : List ℕ}
    (hGloc_m : Gloc.m = T.length)
    (hTok : ∀ eid ∈ T, eid < J.m)
    (hGloc_e : ∀ i < T.length,
      let eid := T.getD i 0
      let e := Gloc.edges.getD i (0, 0)
      e.1 < B.length ∧ e.2 < B.length ∧
      B.getD e.1 0 = (J.edges.getD eid (0, 0)).1 ∧
      B.getD e.2 0 = (J.edges.getD eid (0, 0)).2)
    {u d : ℕ} (hd : d < (Wram.incNbrList Gloc u).length) :
    let y := (Wram.incNbrList Gloc u)[d]'hd
    let le := (Wram.incEidList Gloc u)[d]'(by rw [Wram.length_incEidList, ← Wram.length_incNbrList]; exact hd)
    le < T.length ∧
    ∃ h : T.getD le 0 < J.m,
      T.getD le 0 ∈ T ∧
      Joins (J.edge ⟨T.getD le 0, h⟩) (B.getD y 0) (B.getD u 0) := by
  have hd_inc : d < (Wram.incidences Gloc u).length := by
    rwa [Wram.length_incNbrList] at hd
  let le := (Wram.incEidList Gloc u)[d]'(by rw [Wram.length_incEidList, ← Wram.length_incNbrList]; exact hd)
  have hmem : ((Wram.incidences Gloc u)[d]'hd_inc) ∈ Wram.incidences Gloc u := List.getElem_mem hd_inc
  have hpair : ((Wram.incNbrList Gloc u)[d]'hd, le) = (Wram.incidences Gloc u)[d]'hd_inc := by
    simp [le, Wram.incNbrList, Wram.incEidList]
  rw [← hpair] at hmem
  obtain ⟨hle_m, hjo⟩ := Wram.mem_incidences_iff.mp hmem
  have hle_T : le < T.length := by wr_omega
  refine ⟨hle_T, ?_⟩
  have hTmem : T.getD le 0 ∈ T := by
    rw [we_getD_lt hle_T]; exact List.getElem_mem hle_T
  refine ⟨hTok _ hTmem, hTmem, ?_⟩
  have hge := hGloc_e le hle_T
  dsimp only at hge
  have hJe : J.edge ⟨T.getD le 0, hTok _ hTmem⟩ = J.edges.getD (T.getD le 0) (0, 0) := by
    unfold Graph.edge; exact (we_getD_lt (hTok _ hTmem)).symm
  rw [hJe]
  rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; exact ⟨by rw [← hge.2.2.1, h1], by rw [← hge.2.2.2, h2]⟩
  · left; exact ⟨by rw [← hge.2.2.1, h1], by rw [← hge.2.2.2, h2]⟩

private def weBfsWalk (parV : List ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x => x :: weBfsWalk parV k (parV.getD x 0)

private lemma we_bfs_dist_lt {J : Graph} {B T : List ℕ} {Gloc : Graph} {r0 qH qT : ℕ}
    {q vis dist parV parE : List ℕ} (hinv : WeBranchBfsInv J B T Gloc r0 qH qT q vis dist parV parE)
    {u : ℕ} (hu : u < B.length) (hvis : vis.getD u 0 = 1) : dist.getD u 0 < B.length := by
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr0_d, _, hpar, _⟩
  have hwalk : ∀ k x, x < B.length → vis.getD x 0 = 1 → dist.getD x 0 = k →
      (weBfsWalk parV k x).length = k + 1 ∧
      (∀ z ∈ weBfsWalk parV k x, z < B.length ∧ dist.getD z 0 ≤ k) ∧
      (weBfsWalk parV k x).Nodup := by
    intro k
    induction k with
    | zero =>
      intro x hx _ hd0
      exact ⟨rfl, fun z hz => by simp [weBfsWalk] at hz; subst hz; exact ⟨hx, by wr_omega⟩, List.nodup_singleton x⟩
    | succ k ih =>
      intro x hx hvx hdx
      have hne : x ≠ r0 := fun h => by subst h; wr_omega
      obtain ⟨hp_lt, hp_v, hp_d, _⟩ := hpar x hx hvx hne
      obtain ⟨hl, hm, hnd⟩ := ih (parV.getD x 0) hp_lt hp_v (by wr_omega)
      refine ⟨by simp only [weBfsWalk, List.length_cons]; rw [hl], fun z hz => ?_, ?_⟩
      · simp only [weBfsWalk, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ⟨hx, by wr_omega⟩
        · have := hm z hz'; exact ⟨this.1, by wr_omega⟩
      · simp only [weBfsWalk, List.nodup_cons]
        exact ⟨fun hmem => by have := (hm x hmem).2; wr_omega, hnd⟩
  obtain ⟨hl, hm, hnd⟩ := hwalk (dist.getD u 0) u hu hvis rfl
  have hsub : (weBfsWalk parV (dist.getD u 0) u).toFinset ⊆ Finset.range B.length := fun z hz =>
    Finset.mem_range.mpr (hm z (List.mem_toFinset.mp hz)).1
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hl] at hcard
  wr_omega

set_option maxHeartbeats 800000 in
theorem weBfsRelax_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some weBfsRelax) :
    Meets w p f ((weBfsRelaxSpec w).withCost fun s _ =>
      105 * (Wram.incNbrList s.Gloc s.u).length + 60) := by
  sep_enter s with hGloc hGn hGm hTok hGe hr0 hqHlt hu_eq hinv0 hBfit hw1
  have hqT_le_B : s.qT ≤ s.B.length := hinv0.2.1
  have hu_lt : s.u < s.B.length := by rw [hu_eq]; exact hinv0.2.2.2.2.2.2.2.1 s.qH hqHlt
  have hu_vis : s.vis.getD s.u 0 = 1 :=
    (hinv0.2.2.2.2.2.2.2.2.2.1 s.u hu_lt).mpr (by
      rw [hu_eq, we_getD_lt (by rw [hinv0.2.2.1]; wr_omega)]
      have h1 : s.q[s.qH]'(by rw [hinv0.2.2.1]; wr_omega) = (s.q.take s.qT)[s.qH]'(by rw [List.length_take, hinv0.2.2.1]; wr_omega) := by
        rw [List.getElem_take]
      rw [h1]; exact List.getElem_mem _)
  have hdu_lt : s.dist.getD s.u 0 < s.B.length := we_bfs_dist_lt hinv0 hu_lt hu_vis
  have hTenc : Assn.list tPtr (encList s.T) = (tPtr ↦ s.T.length) * Assn.list (tPtr + 1) s.T := by
    simp [encList, Assn.list_cons]
  sep_apply hTenc
  sep_apply Wram.incAssn_eq_lists oP nbP ebP s.Gloc
  have hoff_len : (offsets s.Gloc.n (Wram.incNbrList s.Gloc)).length = s.B.length + 1 := by
    rw [length_offsets, hGn]
  have hlo_get : (offsets s.Gloc.n (Wram.incNbrList s.Gloc))[s.u]'(by wr_omega) = start (Wram.incNbrList s.Gloc) s.u := by
    rw [← we_getD_lt (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  have hhi_get : (offsets s.Gloc.n (Wram.incNbrList s.Gloc))[s.u + 1]'(by wr_omega) = start (Wram.incNbrList s.Gloc) (s.u + 1) := by
    rw [← we_getD_lt (by wr_omega)]; exact offsets_getD _ (by wr_omega)
  wr_set lo := start (Wram.incNbrList s.Gloc) s.u
  wr_set hi := start (Wram.incNbrList s.Gloc) (s.u + 1)
  wr_set deg := (Wram.incNbrList s.Gloc s.u).length
  have hdiff : hi - lo = deg := by dsimp [lo, hi, deg]; rw [start_succ]; wr_omega
  sep_step with hlo_s; rw [hlo_get] at hlo_s; subst hlo_s
  sep_step with hhi_s; rw [hhi_get] at hhi_s; subst hhi_s
  sep_step; rw [hdiff]
  sep_for (fun d (st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
      ⟨[s.u, s.dist.getD s.u 0, tPtr, oP, nbP, ebP, qP, visP, distP, parVP, parEP,
        st.1, lo, hi, deg, d, 0, 0, 0, 0],
        d ≤ deg ∧ s.qT ≤ st.1 ∧
          WeBranchBfsInv s.J s.B s.T s.Gloc s.r0 s.qH st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2 ∧
          st.2.1.take s.qT = s.q.take s.qT ∧
          st.2.2.2.1.getD s.u 0 = s.dist.getD s.u 0 ∧
          (∀ j < d, st.2.2.1.getD ((Wram.incNbrList s.Gloc s.u).getD j 0) 0 = 1),
        95 * (deg - d) + 20,
        [(tPtr ↦ s.T.length), Assn.list (tPtr + 1) s.T,
         Assn.list oP (offsets s.Gloc.n (Wram.incNbrList s.Gloc)),
         Assn.list nbP (targets s.Gloc.n (Wram.incNbrList s.Gloc)),
         Assn.list ebP (targets s.Gloc.n (Wram.incEidList s.Gloc)),
         Assn.list qP st.2.1, Assn.list visP st.2.2.1, Assn.list distP st.2.2.2.1,
         Assn.list parVP st.2.2.2.2.1, Assn.list parEP st.2.2.2.2.2]⟩) with ⟨qT1, q1, vis1, dist1, parV1, parE1⟩
  · have hqT_le := hinv_1; have hbi := hinv_2; have hq_pref := hinv_3
    have hdu1 := hinv_4; have hprev := hinv_5
    rcases hbi with ⟨hqH_le, hqT1_le, hq1L, hv1L, hd1L, hpV1L, hpE1L, hq_lt, hq_nd, hv_iff, hv_01,
      hr0_v, hr0_d, hr0_p, hpar, hdone⟩
    have hy_el : (targets s.Gloc.n (Wram.incNbrList s.Gloc))[lo + d]'(by
        rw [length_targets]; dsimp [lo]
        have h1 := start_mono (Wram.incNbrList s.Gloc) (Nat.succ_le_of_lt (by wr_omega : s.u < s.Gloc.n))
        rw [start_succ] at h1; wr_omega) =
        (Wram.incNbrList s.Gloc s.u)[d]'hhi := we_targets_getElem (by wr_omega) hhi
    wr_set y := (Wram.incNbrList s.Gloc s.u)[d]'hhi
    have hy_lt : y < s.B.length := by
      rw [← hGn]; exact Wram.incNbrList_lt hGloc (List.getElem_mem hhi)
    have hu_vis1 : vis1.getD s.u 0 = 1 := by
      refine (hv_iff s.u hu_lt).mpr ?_
      have h1 : s.u ∈ s.q.take s.qT := by
        rw [hu_eq, we_getD_lt (by rw [hinv0.2.2.1]; wr_omega)]
        have : s.q[s.qH]'(by rw [hinv0.2.2.1]; wr_omega) = (s.q.take s.qT)[s.qH]'(by rw [List.length_take, hinv0.2.2.1]; wr_omega) := by
          rw [List.getElem_take]
        rw [this]; exact List.getElem_mem _
      rw [← hq_pref] at h1
      have hsub : q1.take s.qT = (q1.take qT1).take s.qT := by
        rw [List.take_take, Nat.min_eq_left hqT_le]
      rw [hsub] at h1
      exact List.mem_of_mem_take h1
    have hlo_d_lt : lo + d < (targets s.Gloc.n (Wram.incNbrList s.Gloc)).length := by
      rw [length_targets]; dsimp [lo]
      have h1 := start_mono (Wram.incNbrList s.Gloc) (Nat.succ_le_of_lt (by wr_omega : s.u < s.Gloc.n))
      rw [start_succ] at h1; wr_omega
    sep_step
    rw [hy_el] at hy_1; subst hy_1
    sep_step; rw [← we_getD_lt (d := 0) (by wr_omega : y < vis1.length)]
    sep_step -- if vy == 0
    · have hy_not_in : y ∉ q1.take qT1 := fun hm => by
        have := (hv_iff y hy_lt).mpr hm; wr_omega
      have hqT1_lt : qT1 < s.B.length := by
        have hsub : (q1.take qT1).toFinset ⊆ (Finset.range s.B.length).erase y := by
          intro z hz
          have hz' := List.mem_toFinset.mp hz
          refine Finset.mem_erase.mpr ⟨fun hzy => hy_not_in (hzy ▸ hz'), Finset.mem_range.mpr ?_⟩
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hz'
          rw [List.getElem_take] at hget
          have hk' : k < qT1 := by rw [List.length_take, hq1L] at hk; wr_omega
          have := hq_lt k hk'; rw [we_getD_lt (by wr_omega)] at this; exact hget ▸ this
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hq_nd, List.length_take, hq1L, Nat.min_eq_left hqT1_le,
          Finset.card_erase_of_mem (Finset.mem_range.mpr hy_lt), Finset.card_range] at hcard
        wr_omega
      have hy_ne_r0 : y ≠ s.r0 := fun h => by rw [h] at hcond; wr_omega
      have hy_ne_u : y ≠ s.u := fun h => by rw [h] at hcond; wr_omega
      have hlo_eid : start (Wram.incEidList s.Gloc) s.u = lo := Wram.start_incEidList_eq s.Gloc s.u
      have hd_eid : d < (Wram.incEidList s.Gloc s.u).length := by
        rw [Wram.length_incEidList, ← Wram.length_incNbrList]; exact hhi
      have hlo_d_eid : lo + d < (targets s.Gloc.n (Wram.incEidList s.Gloc)).length := by
        rw [length_targets, ← hlo_eid]
        have h1 := start_mono (Wram.incEidList s.Gloc) (Nat.succ_le_of_lt (by wr_omega : s.u < s.Gloc.n))
        rw [start_succ] at h1; wr_omega
      have hle_el : (targets s.Gloc.n (Wram.incEidList s.Gloc))[lo + d]'hlo_d_eid =
          (Wram.incEidList s.Gloc s.u)[d]'hd_eid := by
        have h1 := we_targets_getElem (N := Wram.incEidList s.Gloc) (n := s.Gloc.n) (by wr_omega) hd_eid
        simpa [hlo_eid] using h1
      obtain ⟨hle_T, hje_m, hje_mem, hje_jo⟩ := we_inc_edge_joins hGm hTok hGe hhi
      sep_step -- seq_assoc
      sep_step -- seq_assoc
      sep_step -- visP[y] := 1
      sep_step -- distP[y] := du + 1
      sep_step -- parVP[y] := u
      sep_step -- seq_assoc
      sep_step -- seq_assoc
      sep_step; rw [hle_el] at hle; subst hle -- le := mem[ebP + lo + d]
      sep_step; sep_step; rw [← we_getD_lt (d := 0) hle_T] at hje; subst hje -- seq_assoc; je := mem[tPtr + 1 + le]
      sep_step -- parEP[y] := je
      sep_step -- qP[qT] := y
      sep_step -- qT := qT + 1
      sep_step; sep_step; sep_step -- zero le, je, y
      let q2 := q1.set qT1 y
      let vis2 := vis1.set y 1
      let dist2 := dist1.set y (s.dist.getD s.u 0 + 1)
      let parV2 := parV1.set y s.u
      let parE2 := parE1.set y (s.T.getD ((Wram.incEidList s.Gloc s.u)[d]'hd_eid) 0)
      have hq2_take : q2.take (qT1 + 1) = q1.take qT1 ++ [y] := by
        apply List.ext_getElem (by simp [q2, hq1L]; wr_omega)
        intro k hk1 hk2
        rw [List.getElem_take]
        have hk_lt : k < qT1 + 1 := by simp [q2, hq1L] at hk1; wr_omega
        by_cases hkq : k = qT1
        · subst hkq
          rw [List.getElem_append_right (by simp [hq1L])]
          simp [q2, hq1L, Nat.min_eq_left hqT1_le]
        · rw [List.getElem_append_left (by simp [hq1L]; wr_omega), List.getElem_take]
          exact List.getElem_set_ne (Ne.symm hkq) _
      have hq2_pref : q2.take s.qT = s.q.take s.qT := by
        have h1 : q2.take s.qT = (q2.take (qT1 + 1)).take s.qT := by rw [List.take_take, Nat.min_eq_left (by wr_omega)]
        rw [h1, hq2_take, List.take_append_of_le_length (by simp [hq1L]; wr_omega), List.take_take,
          Nat.min_eq_left hqT_le, hq_pref]
      sep_step; sep_step; sep_step; sep_step; sep_step -- le := 0; je := 0; y := 0; vy := 0
      · refine ⟨by wr_omega, by wr_omega, by simp [hq1L], by simp [hv1L], by simp [hd1L],
          by simp [hpV1L], by simp [hpE1L], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk
          by_cases hkq : k = qT1
          · subst hkq; rw [we_getD_lt (by simp [hq1L]; wr_omega)]; simp [hy_lt]
          · rw [we_getD_lt (by simp [hq1L]; wr_omega), List.getElem_set_ne (by wr_omega),
              ← we_getD_lt (by wr_omega : k < q1.length)]
            exact hq_lt k (by wr_omega)
        · rw [hq2_take, List.nodup_append]
          exact ⟨hq_nd, List.nodup_singleton y, fun a ha b hb => by simp at hb; subst hb; exact fun h => hy_not_in (h ▸ ha)⟩
        · intro x hx
          rw [hq2_take, List.mem_append, List.mem_singleton]
          by_cases hxy : x = y
          · subst hxy; rw [we_getD_lt (by simp [hv1L]; wr_omega), List.getElem_set_self]; simp
          · rw [we_getD_lt (by simp [hv1L]; wr_omega), List.getElem_set_ne (by wr_omega),
              ← we_getD_lt (by wr_omega : x < vis1.length), hv_iff x hx]
            simp [hxy]
        · intro x hx
          by_cases hxy : x = y
          · subst hxy; right; rw [we_getD_lt (by simp [hv1L]; wr_omega), List.getElem_set_self]
          · rw [we_getD_lt (by simp [hv1L]; wr_omega), List.getElem_set_ne (by wr_omega),
              ← we_getD_lt (by wr_omega : x < vis1.length)]
            exact hv_01 x hx
        · rw [we_getD_lt (by simp [hv1L]; wr_omega), List.getElem_set_ne (by wr_omega),
            ← we_getD_lt (by wr_omega : s.r0 < vis1.length)]; exact hr0_v
        · rw [we_getD_lt (by simp [hd1L]; wr_omega), List.getElem_set_ne (by wr_omega),
            ← we_getD_lt (by wr_omega : s.r0 < dist1.length)]; exact hr0_d
        · rw [we_getD_lt (by simp [hpV1L]; wr_omega), List.getElem_set_ne (by wr_omega),
            ← we_getD_lt (by wr_omega : s.r0 < parV1.length)]; exact hr0_p
        · intro x hx hvx hxne
          by_cases hxy : x = y
          · subst hxy
            have hpv_y : parV2.getD y 0 = s.u := by rw [we_getD_lt (by simp [parV2, hpV1L]; wr_omega), List.getElem_set_self]
            have hdv_y : dist2.getD y 0 = s.dist.getD s.u 0 + 1 := by
              rw [we_getD_lt (by simp [dist2, hd1L]; wr_omega), List.getElem_set_self]
            have hpe_y : parE2.getD y 0 = s.T.getD ((Wram.incEidList s.Gloc s.u)[d]'hd_eid) 0 := by
              rw [we_getD_lt (by simp [parE2, hpE1L]; wr_omega), List.getElem_set_self]
            have hvis_u2 : vis2.getD s.u 0 = 1 := by
              rw [we_getD_lt (by simp [vis2, hv1L]; wr_omega), List.getElem_set_ne (by wr_omega),
                ← we_getD_lt (by wr_omega : s.u < vis1.length)]; exact hu_vis1
            have hdist_u2 : dist2.getD s.u 0 = s.dist.getD s.u 0 := by
              rw [we_getD_lt (by simp [dist2, hd1L]; wr_omega), List.getElem_set_ne (by wr_omega),
                ← we_getD_lt (by wr_omega : s.u < dist1.length)]; exact hdu1
            rw [hpv_y, hdv_y, hpe_y, hdist_u2]
            exact ⟨hu_lt, hvis_u2, rfl, hje_m, hje_mem, hje_jo⟩
          · have hvx1 : vis1.getD x 0 = 1 := by
              rw [we_getD_lt (by simp [hv1L]; wr_omega), List.getElem_set_ne (by wr_omega),
                ← we_getD_lt (by wr_omega : x < vis1.length)] at hvx; exact hvx
            obtain ⟨hp_lt, hp_v, hp_d, hpe_m, hpe_mem, hpe_jo⟩ := hpar x hx hvx1 hxne
            have hp_ne_y : parV1.getD x 0 ≠ y := fun h => by rw [h] at hp_v; wr_omega
            have hpv_x : parV2.getD x 0 = parV1.getD x 0 := by
              rw [we_getD_lt (by simp [parV2, hpV1L]; wr_omega), List.getElem_set_ne (by wr_omega),
                ← we_getD_lt (by wr_omega : x < parV1.length)]
            have hdv_x : dist2.getD x 0 = dist1.getD x 0 := by
              rw [we_getD_lt (by simp [dist2, hd1L]; wr_omega), List.getElem_set_ne (by wr_omega),
                ← we_getD_lt (by wr_omega : x < dist1.length)]
            have hpe_x : parE2.getD x 0 = parE1.getD x 0 := by
              rw [we_getD_lt (by simp [parE2, hpE1L]; wr_omega), List.getElem_set_ne (by wr_omega),
                ← we_getD_lt (by wr_omega : x < parE1.length)]
            rw [hpv_x, hdv_x, hpe_x]
            refine ⟨hp_lt, ?_, ?_, hpe_m, hpe_mem, hpe_jo⟩
            · rw [we_getD_lt (l := vis2) (by simp only [vis2, List.length_set, hv1L]; exact hp_lt),
                List.getElem_set_ne hp_ne_y.symm,
                ← we_getD_lt (by wr_omega : parV1.getD x 0 < vis1.length)]; exact hp_v
            · rw [we_getD_lt (l := dist2) (by simp only [dist2, List.length_set, hd1L]; exact hp_lt),
                List.getElem_set_ne hp_ne_y.symm,
                ← we_getD_lt (by wr_omega : parV1.getD x 0 < dist1.length)]; exact hp_d
        · intro k hk z hz
          have hqk : q2.getD k 0 = q1.getD k 0 := by
            rw [we_getD_lt (by simp [q2, hq1L]; wr_omega), List.getElem_set_ne (by wr_omega),
              ← we_getD_lt (by wr_omega : k < q1.length)]
          rw [hqk] at hz
          have hz1 := hdone k hk z hz
          have hz_lt : z < s.B.length := by rw [← hGn]; exact Wram.incNbrList_lt hGloc hz
          by_cases hzy : z = y
          · subst hzy; rw [we_getD_lt (by simp [hv1L]; wr_omega), List.getElem_set_self]
          · rw [we_getD_lt (by simp [hv1L]; wr_omega), List.getElem_set_ne (by wr_omega),
              ← we_getD_lt (by wr_omega : z < vis1.length)]; exact hz1
      · rw [we_getD_lt (by simp [hd1L]; wr_omega), List.getElem_set_ne (by wr_omega),
          ← we_getD_lt (by wr_omega : s.u < dist1.length)]; exact hdu1
      · intro j hj
        by_cases hjd : j = d
        · subst hjd; rw [we_getD_lt hhi, we_getD_lt (by simp [hv1L]; wr_omega), List.getElem_set_self]
        · have hprev_j := hprev j (by wr_omega)
          have hj_lt : (Wram.incNbrList s.Gloc s.u).getD j 0 < s.B.length := by
            rw [we_getD_lt (by wr_omega), ← hGn]; exact Wram.incNbrList_lt hGloc (List.getElem_mem _)
          by_cases hzy : (Wram.incNbrList s.Gloc s.u).getD j 0 = y
          · rw [hzy, we_getD_lt (by simp [hv1L]; wr_omega), List.getElem_set_self]
          · rw [we_getD_lt (l := vis2) (by simp only [vis2, List.length_set, hv1L]; exact hj_lt),
              List.getElem_set_ne (Ne.symm hzy),
              ← we_getD_lt (by wr_omega : (Wram.incNbrList s.Gloc s.u).getD j 0 < vis1.length)]; exact hprev_j
    · sep_step; sep_step -- nop; y := 0
      have hv_y1 : vis1.getD y 0 = 1 := by rcases hv_01 y hy_lt with h | h <;> wr_omega
      sep_run
      intro j hj
      by_cases hjd : j = d
      · subst hjd; rwa [we_getD_lt hhi]
      · exact hprev j (by wr_omega)
  · have hqT_le := hinv_1; have hbi := hinv_2; have hq_pref := hinv_3; have hall_d := hinv_5
    sep_apply (Wram.incAssn_eq_lists oP nbP ebP s.Gloc).symm
    sep_apply hTenc.symm
    sep_run
    rcases hbi with ⟨hqH_le, hqT1_le, hq1L, hv1L, hd1L, hpV1L, hpE1L, hq_lt, hq_nd, hv_iff, hv_01,
        hr0_v, hr0_d, hr0_p, hpar, hdone⟩
    refine ⟨by wr_omega, hqT1_le, hq1L, hv1L, hd1L, hpV1L, hpE1L, hq_lt, hq_nd, hv_iff, hv_01,
      hr0_v, hr0_d, hr0_p, hpar, fun k hk z hz => ?_⟩
    by_cases hkq : k = s.qH
    · subst hkq
      have hqk_eq : q1.getD s.qH 0 = s.u := by
        have h1 : (q1.take s.qT)[s.qH]'(by rw [List.length_take, hq1L]; wr_omega) =
            (s.q.take s.qT)[s.qH]'(by rw [List.length_take, hinv0.2.2.1]; wr_omega) := by simp [hq_pref]
        simp only [List.getElem_take] at h1
        rw [we_getD_lt (by wr_omega), h1, ← we_getD_lt (by rw [hinv0.2.2.1]; wr_omega), ← hu_eq]
      rw [hqk_eq] at hz
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hz
      have := hall_d j hj; rwa [we_getD_lt hj, hget] at this
    · exact hdone k (by wr_omega) z hz

/-- Single BFS from `r0` inside branch tree `(B, T)` represented by `Gloc`'s incidence arrays. -/
wram_def weBranchBfs (relaxP : ℕ) (nLoc, tPtr, r0, oP, nbP, ebP, qP, visP, distP, parVP, parEP) {
  for i in 0 .. nLoc {
    mem[visP + i] := 0
  }
  mem[visP + r0] := 1
  mem[distP + r0] := 0
  mem[parVP + r0] := r0
  mem[parEP + r0] := 0
  mem[qP] := r0
  qH := 0
  qT := 1
  while qH < qT {
    u := mem[qP + qH]
    du := mem[distP + u]
    qT := relaxP(u, du, tPtr, oP, nbP, ebP, qP, visP, distP, parVP, parEP, qT)
    qH := qH + 1
    u := 0; du := 0
  }
  return 0
}

/-- Input bundle for `weBranchBfs`. -/
structure WeBranchBfsInput where
  J : Graph
  B : List ℕ
  T : List ℕ
  Gloc : Graph
  r0 : ℕ

/-- Specification of `weBranchBfs`. -/
def weBranchBfsSpec (w : ℕ) : Spec WeBranchBfsInput where
  pre := fun s args =>
    ⨆ (tPtr : ℕ) (oP : ℕ) (nbP : ℕ) (ebP : ℕ) (qP : ℕ) (visP : ℕ) (distP : ℕ) (parVP : ℕ) (parEP : ℕ),
      ⌜args = [s.B.length, tPtr, s.r0, oP, nbP, ebP, qP, visP, distP, parVP, parEP] ∧
        s.J.IsValid ∧ s.B.Nodup ∧ (∀ v ∈ s.B, v < s.J.n) ∧ s.r0 < s.B.length ∧
        s.Gloc.IsValid ∧ s.Gloc.n = s.B.length ∧ s.Gloc.m = s.T.length ∧
        (∀ eid ∈ s.T, eid < s.J.m ∧ (s.J.edges.getD eid (0, 0)).1 ∈ s.B ∧ (s.J.edges.getD eid (0, 0)).2 ∈ s.B) ∧
        (∀ i < s.T.length,
          let eid := s.T.getD i 0
          let e := s.Gloc.edges.getD i (0, 0)
          e.1 < s.B.length ∧ e.2 < s.B.length ∧
          s.B.getD e.1 0 = (s.J.edges.getD eid (0, 0)).1 ∧
          s.B.getD e.2 0 = (s.J.edges.getD eid (0, 0)).2) ∧
        ((branchTreeGraph s.J s.T).induce (s.B.toFinset : Set ℕ)).Connected ∧
        s.B.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tPtr (encList s.T) *
      Wram.incAssn oP nbP ebP s.Gloc *
      Assn.block qP s.B.length *
      Assn.block visP s.B.length *
      Assn.block distP s.B.length *
      Assn.block parVP s.B.length *
      Assn.block parEP s.B.length
  post := fun s args ret =>
    ⨆ (tPtr : ℕ) (oP : ℕ) (nbP : ℕ) (ebP : ℕ) (qP : ℕ) (visP : ℕ) (distP : ℕ) (parVP : ℕ) (parEP : ℕ)
      (vis : List ℕ) (dist : List ℕ) (parV : List ℕ) (parE : List ℕ),
      ⌜args = [s.B.length, tPtr, s.r0, oP, nbP, ebP, qP, visP, distP, parVP, parEP] ∧
        ret = 0 ∧
        IsBranchBfsTree s.J s.B s.r0 vis dist parV parE ∧
        (∀ x < s.B.length, x ≠ s.r0 → parE.getD x 0 ∈ s.T)⌝ *
      Assn.list tPtr (encList s.T) *
      Wram.incAssn oP nbP ebP s.Gloc *
      Assn.block qP s.B.length *
      Assn.list visP vis *
      Assn.list distP dist *
      Assn.list parVP parV *
      Assn.list parEP parE

private lemma sum_deg_take_le {G : Graph} (hG : G.IsValid) {q : List ℕ} {qH : ℕ}
    (hqH : qH ≤ q.length) (hnd : (q.take qH).Nodup) (hlt : ∀ k < qH, q.getD k 0 < G.n) :
    ((q.take qH).map fun x => (Wram.incNbrList G x).length).sum ≤ G.m + G.m := by
  have hsub : (q.take qH).toFinset ⊆ Finset.range G.n := fun x hx => by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    rw [List.getElem_take] at hget
    have hkH : k < qH := by rw [List.length_take] at hk; wr_omega
    have hqk := hlt k hkH
    rw [we_getD_lt (by wr_omega)] at hqk
    exact Finset.mem_range.mpr (hget ▸ hqk)
  have hsum1 : ((q.take qH).map fun x => (Wram.incNbrList G x).length).sum =
      ∑ x ∈ (q.take qH).toFinset, (Wram.incNbrList G x).length := by
    simpa using (List.sum_toFinset (f := fun x => (Wram.incNbrList G x).length) hnd).symm
  rw [hsum1]
  calc ∑ x ∈ (q.take qH).toFinset, (Wram.incNbrList G x).length
      ≤ ∑ x ∈ Finset.range G.n, (Wram.incNbrList G x).length := Finset.sum_le_sum_of_subset hsub
    _ = start (Wram.incNbrList G) G.n := by
        clear * -
        induction G.n with
        | zero => simp [start]
        | succ n ih => rw [Finset.sum_range_succ, start_succ, ih]
    _ = G.m + G.m := Wram.start_incNbrList_eq hG

set_option maxHeartbeats 800000 in
theorem weBranchBfs_meets {w : ℕ} {p : Program} {f relaxP : ℕ}
    (hp : p.procs[f]? = some (weBranchBfs relaxP))
    (hrel : Meets w p relaxP ((weBfsRelaxSpec w).withCost fun s _ =>
      105 * (Wram.incNbrList s.Gloc s.u).length + 60)) :
    Meets w p f ((weBranchBfsSpec w).withCost fun s _ =>
      150 * s.B.length + 220 * s.T.length + 120) := by
  sep_enter s with hJ hBnd hBlt hr0 hGloc hGn hGm hTok hGe hconn hBfit hw1
  sep_apply we_list_of_block qP s.B.length
  sep_apply we_list_of_block visP s.B.length
  sep_apply we_list_of_block distP s.B.length
  sep_apply we_list_of_block parVP s.B.length
  sep_apply we_list_of_block parEP s.B.length
  have hq0L : buf.length = s.B.length := by assumption
  have hv0L : buf_1.length = s.B.length := by assumption
  have hd0L : buf_2.length = s.B.length := by assumption
  have hpV0L : buf_3.length = s.B.length := by assumption
  have hpE0L : buf_4.length = s.B.length := by assumption
  wr_set nB := s.B.length
  -- Loop 1: zero `vis`
  sep_for (fun i (vis0 : List ℕ) =>
      ⟨[nB, tPtr, s.r0, oP, nbP, ebP, qP, visP, distP, parVP, parEP, i, 0, 0, 0, 0],
        i ≤ nB ∧ vis0.length = buf_1.length ∧ ∀ x < i, vis0.getD x 0 = 0,
        25 * (nB - i) + 115 * nB + 220 * s.T.length + 90,
        [Assn.list tPtr (encList s.T), Wram.incAssn oP nbP ebP s.Gloc,
         Assn.list qP buf, Assn.list visP vis0, Assn.list distP buf_2,
         Assn.list parVP buf_3, Assn.list parEP buf_4]⟩) with vis0
  · have hlen : vis0.length = nB := by rw [hinv_1, hv0L]
    have hz := hinv_2
    sep_step
    intro x hx
    by_cases hxi : x = i
    · subst hxi; rw [we_getD_lt (by simp [hlen]; wr_omega), List.getElem_set_self]
    · rw [we_getD_lt (by simp [hlen]; wr_omega), List.getElem_set_ne (Ne.symm hxi),
        ← we_getD_lt (by wr_omega : x < vis0.length)]
      exact hz x (by wr_omega)
  · have hvis0_L : vis0.length = nB := by rw [hinv_1, hv0L]
    have hvis0_z := hinv_2
    sep_step; sep_step; sep_step; sep_step; sep_step -- init r0 + q[0]
    sep_step; sep_step -- qH := 0; qT := 1
    wr_set qInit := buf.set 0 s.r0
    wr_set visInit := vis0.set s.r0 1
    wr_set distInit := buf_2.set s.r0 0
    wr_set parVInit := buf_3.set s.r0 s.r0
    wr_set parEInit := buf_4.set s.r0 0
    have hnB_eq : nB = s.B.length := rfl
    have hinit_inv : WeBranchBfsInv s.J s.B s.T s.Gloc s.r0 0 1 qInit visInit distInit parVInit parEInit := by
      have htake1 : qInit.take 1 = [s.r0] := by
        cases buf with
        | nil => simp at hq0L; wr_omega
        | cons _ _ => simp [qInit]
      refine ⟨by wr_omega, by wr_omega, by simp [qInit, hq0L, hnB_eq], by simp [visInit, hvis0_L, hnB_eq],
        by simp [distInit, hd0L, hnB_eq], by simp [parVInit, hpV0L, hnB_eq], by simp [parEInit, hpE0L, hnB_eq],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => by wr_omega⟩
      · intro k hk
        have h0 : k = 0 := by wr_omega
        rw [h0, we_getD_lt (by simp [qInit, hq0L, hnB_eq]; wr_omega)]
        simpa [qInit] using hr0
      · rw [htake1]; exact List.nodup_singleton s.r0
      · intro x hx
        rw [htake1, List.mem_singleton]
        by_cases hxr : x = s.r0
        · subst hxr; rw [we_getD_lt (by simp [visInit, hvis0_L, hnB_eq]; wr_omega), List.getElem_set_self]; simp
        · rw [we_getD_lt (by simp [visInit, hvis0_L, hnB_eq]; wr_omega), List.getElem_set_ne (Ne.symm hxr),
            ← we_getD_lt (by wr_omega : x < vis0.length), hvis0_z x (by wr_omega)]; simp [hxr]
      · intro x hx
        by_cases hxr : x = s.r0
        · subst hxr; right; rw [we_getD_lt (by simp [visInit, hvis0_L, hnB_eq]; wr_omega), List.getElem_set_self]
        · left; rw [we_getD_lt (by simp [visInit, hvis0_L, hnB_eq]; wr_omega), List.getElem_set_ne (Ne.symm hxr),
            ← we_getD_lt (by wr_omega : x < vis0.length)]; exact hvis0_z x (by wr_omega)
      · rw [we_getD_lt (by simp [visInit, hvis0_L, hnB_eq]; wr_omega), List.getElem_set_self]
      · rw [we_getD_lt (by simp [distInit, hd0L, hnB_eq]; wr_omega), List.getElem_set_self]
      · rw [we_getD_lt (by simp [parVInit, hpV0L, hnB_eq]; wr_omega), List.getElem_set_self]
      · intro x hx hvx hne
        rw [we_getD_lt (by simp [visInit, hvis0_L, hnB_eq]; wr_omega), List.getElem_set_ne (Ne.symm hne),
          ← we_getD_lt (by wr_omega : x < vis0.length), hvis0_z x (by wr_omega)] at hvx; wr_omega
    -- Loop 2: `while qH < qT`
    sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
        let qH := st.1; let qT := st.2.1; let q := st.2.2.1
        let vis := st.2.2.2.1; let dist := st.2.2.2.2.1
        let parV := st.2.2.2.2.2.1; let parE := st.2.2.2.2.2.2
        ⟨[nB, tPtr, s.r0, oP, nbP, ebP, qP, visP, distP, parVP, parEP,
          nB, qH, qT, 0, 0],
          WeBranchBfsInv s.J s.B s.T s.Gloc s.r0 qH qT q vis dist parV parE,
          105 * (nB - qH) + 105 * (s.T.length + s.T.length - ((q.take qH).map fun x => (Wram.incNbrList s.Gloc x).length).sum) + 20,
          [Assn.list tPtr (encList s.T), Wram.incAssn oP nbP ebP s.Gloc,
           Assn.list qP q, Assn.list visP vis, Assn.list distP dist,
           Assn.list parVP parV, Assn.list parEP parE]⟩)
      (fun st => nB - st.1)
      from (0, 1, qInit, visInit, distInit, parVInit, parEInit)
      with ⟨qH, qT, q, vis, dist, parV, parE⟩
    · have hqH_lt_B : qH < s.B.length := by have := hinv_3.2.1; wr_omega
      have hqL : q.length = s.B.length := hinv_3.2.2.1
      have hdL : dist.length = s.B.length := hinv_3.2.2.2.2.1
      have hu_lt : q[qH]'(by wr_omega) < s.B.length := by
        have := hinv_3.2.2.2.2.2.2.2.1 qH hcond; rwa [we_getD_lt (by wr_omega)] at this
      sep_step
      sep_step with hdu_s; rw [← we_getD_lt (d := 0) (by wr_omega : q[qH]'(by wr_omega) < dist.length)] at hdu_s; rw [hdu_s]
      wr_set rIn : WeBfsRelaxInput :=
        ⟨s.J, s.B, s.T, s.Gloc, s.r0, qH, qT, q.getD qH 0, q, vis, dist, parV, parE⟩
      have hqH_eq : q[qH]'(by wr_omega) = rIn.u := (we_getD_lt _).symm
      rw [hqH_eq]
      have hTok_m : ∀ eid ∈ s.T, eid < s.J.m := fun eid he => (hTok eid he).1
      sep_step from rIn with hqT_le hinv' hq_pref -- relaxP
      dsimp only [rIn] at hqT_le hinv' hq_pref hqH_eq
      sep_step -- qH := qH + 1
      sep_step -- u := 0
      have htake_succ : q'.take (qH + 1) = q.take qH ++ [q.getD qH 0] := by
        have h1 : q'.take (qH + 1) = (q'.take qT).take (qH + 1) := by rw [List.take_take, Nat.min_eq_left (by wr_omega)]
        rw [h1, hq_pref, List.take_take, Nat.min_eq_left (by wr_omega), List.take_add_one,
          List.getElem?_eq_getElem (by wr_omega), Option.toList_some, hqH_eq]
      have hsum_step : ((q'.take (qH + 1)).map fun x => (Wram.incNbrList s.Gloc x).length).sum =
          ((q.take qH).map fun x => (Wram.incNbrList s.Gloc x).length).sum +
            (Wram.incNbrList s.Gloc (q.getD qH 0)).length := by
        rw [htake_succ, List.map_append, List.sum_append]; simp
      have hsum_bd : ((q'.take (qH + 1)).map fun x => (Wram.incNbrList s.Gloc x).length).sum ≤ s.T.length + s.T.length := by
        have hnd' : (q'.take (qH + 1)).Nodup := by
          have hsub : q'.take (qH + 1) = (q'.take qT_1).take (qH + 1) := by
            rw [List.take_take, Nat.min_eq_left hinv'.1]
          rw [hsub]
          exact hinv'.2.2.2.2.2.2.2.2.1.sublist (List.take_sublist _ _)
        have h1 := sum_deg_take_le hGloc (q := q') (qH := qH + 1)
          (by rw [hinv'.2.2.1]; exact hinv'.1.trans hinv'.2.1)
          hnd'
          (fun k hk => by rw [hGn]; exact hinv'.2.2.2.2.2.2.2.1 k (lt_of_lt_of_le hk hinv'.1))
        rwa [hGm] at h1
      sep_run
      dsimp only [rIn]; wr_omega
    · rcases hinv_3 with ⟨hqH_le, hqT_le, hqL, hvL, hdL, hpVL, hpEL, hq_lt, hq_nd, hv_iff, hv_01,
        hr0_v, hr0_d, hr0_p, hpar, hdone⟩
      have hqHT : qT = qH := by wr_omega
      subst qT
      have hall_v : ∀ x < s.B.length, vis.getD x 0 = 1 := by
        refine bfs_all_visited_of_connected hBnd hconn hr0 hr0_v ?_
        intro x hx hvx eid heidT heid_lt y hy hj
        have hx_in : x ∈ q.take qH := (hv_iff x hx).mp hvx
        obtain ⟨k, hk_lt, hqk⟩ := List.mem_iff_getElem.mp hx_in
        have hk_qH : k < qH := by rw [List.length_take] at hk_lt; wr_omega
        rw [List.getElem_take] at hqk
        have hqk_getD : q.getD k 0 = x := by rw [we_getD_lt (by wr_omega)]; exact hqk
        obtain ⟨i, hiT, hTi⟩ := List.mem_iff_getElem.mp heidT
        have hTi_getD : s.T.getD i 0 = eid := (we_getD_lt hiT).trans hTi
        obtain ⟨he1, he2, hBe1, hBe2⟩ := hGe i hiT
        rw [hTi_getD] at hBe1 hBe2
        have hB_inj : ∀ a b, a < s.B.length → b < s.B.length →
            s.B.getD a 0 = s.B.getD b 0 → a = b := by
          intro a b ha hb heq
          rw [we_getD_lt ha, we_getD_lt hb] at heq
          exact (List.Nodup.getElem_inj_iff hBnd).mp heq
        have hj_raw : Joins (s.J.edges.getD eid (0, 0)) (s.B.getD x 0) (s.B.getD y 0) := by
          rw [we_getD_lt heid_lt]; exact hj
        have hj_loc : Joins (s.Gloc.edges.getD i (0, 0)) x y := by
          rcases hj_raw with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hB_inj _ _ he1 hx (hBe1.trans h1), hB_inj _ _ he2 hy (hBe2.trans h2)⟩
          · exact Or.inr ⟨hB_inj _ _ he1 hy (hBe1.trans h1), hB_inj _ _ he2 hx (hBe2.trans h2)⟩
        have hy_nbr : y ∈ Wram.incNbrList s.Gloc (q.getD k 0) := by
          rw [hqk_getD, Wram.mem_incNbrList_iff]
          refine ⟨s.Gloc.edges.getD i (0, 0), ?_, hj_loc⟩
          have hiG : i < s.Gloc.edges.length := by have : s.Gloc.m = s.Gloc.edges.length := rfl; wr_omega
          rw [we_getD_lt hiG]; exact List.getElem_mem hiG
        exact hdone k hk_qH y hy_nbr
      have hsum_bd_fin : ((q.take qH).map fun x => (Wram.incNbrList s.Gloc x).length).sum ≤ s.T.length + s.T.length := by
        have h1 := sum_deg_take_le hGloc (q := q) (qH := qH) (by wr_omega) hq_nd
          (fun k hk => by rw [hGn]; exact hq_lt k hk)
        rwa [hGm] at h1
      sep_apply Assn.list_le_block (a := qP) hqL
      sep_run
      · exact ⟨hBnd, fun v hv => hBlt v hv, hr0, hvL, hdL, hpVL, hpEL, hall_v, hr0_d, hr0_p,
          fun x hx hne =>
            let ⟨hp1, _, hp3, heid, _, hj⟩ := hpar x hx (hall_v x hx) hne
            ⟨hp1, hp3.symm, heid, hj⟩⟩
      · intro x hx hne
        exact (hpar x hx (hall_v x hx) hne).2.2.2.choose_spec.1

/-! ## 5. Path-tracing and flat-pool arm copy subroutines -/

/-- `bfsWalkUp` does not depend on `fuel` as long as `dist[cur] ≤ fuel` and `stop r0 = true`. -/
lemma bfsWalkUp_fuel_eq {J : Graph} {B : List ℕ} {r0 : ℕ}
    {vis dist parV parE : List ℕ} (hT : IsBranchBfsTree J B r0 vis dist parV parE)
    (stop : ℕ → Bool) (hstop_r0 : stop r0 = true) :
    ∀ (d cur f1 f2 : ℕ), cur < B.length → dist.getD cur 0 = d → d ≤ f1 → d ≤ f2 →
      bfsWalkUp parV parE stop f1 cur = bfsWalkUp parV parE stop f2 cur := by
  intro d
  induction d with
  | zero =>
    intro cur f1 f2 hcur hd _ _
    have hcr0 : cur = r0 := (isBranchBfsTree_dist_eq_zero hT hcur).mp hd
    subst hcr0
    cases f1 <;> cases f2 <;> simp [bfsWalkUp, hstop_r0]
  | succ d ih =>
    intro cur f1 f2 hcur hd hf1 hf2
    obtain ⟨f1', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by wr_omega : f1 ≠ 0)
    obtain ⟨f2', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by wr_omega : f2 ≠ 0)
    by_cases hst : stop cur = true
    · simp [bfsWalkUp, hst]
    · have hst_f : stop cur = false := Bool.eq_false_iff.mpr hst
      have hne : cur ≠ r0 := fun h => hst (h ▸ hstop_r0)
      obtain ⟨hp_lt, hp_dist, _, _⟩ := hT.2.2.2.2.2.2.2.2.2.2 cur hcur hne
      simp only [bfsWalkUp, hst_f, Bool.false_eq_true, ↓reduceIte]
      rw [ih (parV.getD cur 0) f1' f2' hp_lt (by wr_omega) (by wr_omega) (by wr_omega)]

/-- Variant of `bfsWalkUp_fuel_eq` for `stop = (· == stopV)` when `stopV` lies on the walk from
`cur` to `r0`. -/
lemma bfsWalkUp_to_vert_fuel_eq {J : Graph} {B : List ℕ} {r0 stopV : ℕ}
    {vis dist parV parE : List ℕ} (hT : IsBranchBfsTree J B r0 vis dist parV parE) :
    ∀ (d cur f1 f2 : ℕ), cur < B.length → dist.getD cur 0 = d → d ≤ f1 → d ≤ f2 →
      stopV ∈ (bfsWalkUp parV parE (· == r0) B.length cur).1 →
      bfsWalkUp parV parE (· == stopV) f1 cur = bfsWalkUp parV parE (· == stopV) f2 cur := by
  intro d
  induction d with
  | zero =>
    intro cur f1 f2 hcur hd _ _ hm
    have hcr0 : cur = r0 := (isBranchBfsTree_dist_eq_zero hT hcur).mp hd
    subst cur
    have hwf : bfsWalkUp parV parE (· == r0) B.length r0 = ([r0], [], r0) := by
      cases hB : B.length with
      | zero => wr_omega
      | succ _ => simp [bfsWalkUp]
    rw [hwf, List.mem_singleton] at hm; subst hm
    cases f1 <;> cases f2 <;> simp [bfsWalkUp]
  | succ d ih =>
    intro cur f1 f2 hcur hd hf1 hf2 hm
    obtain ⟨f1', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by wr_omega : f1 ≠ 0)
    obtain ⟨f2', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by wr_omega : f2 ≠ 0)
    by_cases hcs : cur = stopV
    · subst hcs; simp [bfsWalkUp]
    · have hbf : (cur == stopV) = false := beq_eq_false_iff_ne.mpr hcs
      have hne_r0 : cur ≠ r0 := fun h => by
        rw [h, hT.2.2.2.2.2.2.2.2.1] at hd; wr_omega
      obtain ⟨hp_lt, hp_dist, _, _⟩ := hT.2.2.2.2.2.2.2.2.2.2 cur hcur hne_r0
      have hm' : stopV ∈ (bfsWalkUp parV parE (· == r0) B.length (parV.getD cur 0)).1 := by
        have hstep : bfsWalkUp parV parE (· == r0) B.length cur =
            bfsWalkUp parV parE (· == r0) (d + 1) cur :=
          bfsWalkUp_fuel_eq hT (· == r0) (by simp) (d + 1) cur B.length (d + 1) hcur hd
            (by have := isBranchBfsTree_dist_lt hT hcur; wr_omega) le_rfl
        rw [hstep] at hm
        have hnr0_b : (cur == r0) = false := beq_eq_false_iff_ne.mpr hne_r0
        simp only [bfsWalkUp, hnr0_b, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm
        have hmem_d := hm.resolve_left (Ne.symm hcs)
        have hstep2 : bfsWalkUp parV parE (· == r0) d (parV.getD cur 0) =
            bfsWalkUp parV parE (· == r0) B.length (parV.getD cur 0) :=
          bfsWalkUp_fuel_eq hT (· == r0) (by simp) d (parV.getD cur 0) d B.length hp_lt
            (by wr_omega) le_rfl (by have := isBranchBfsTree_dist_lt hT hp_lt; wr_omega)
        rwa [← hstep2]
      simp only [bfsWalkUp, hbf, Bool.false_eq_true, ↓reduceIte]
      rw [ih (parV.getD cur 0) f1' f2' hp_lt (by wr_omega) (by wr_omega) (by wr_omega) hm']

/-- Mark every local vertex on the parent-pointer path from `start` up to `r0` with `1` in `mark`. -/
wram_def weTraceMark (start, r0, parVP, markP) {
  cur := start
  cont := 1
  while cont == 1 {
    mem[markP + cur] := 1
    if cur == r0 {
      cont := 0
    } else {
      cur := mem[parVP + cur]
    }
  }
  return 0
}

/-- Input bundle for `weTraceMark`. -/
structure WeTraceMarkInput where
  J : Graph
  B : List ℕ
  r0 : ℕ
  start : ℕ
  vis : List ℕ
  dist : List ℕ
  parV : List ℕ
  parE : List ℕ
  mark : List ℕ

/-- Specification of `weTraceMark`. -/
def weTraceMarkSpec (w : ℕ) : Spec WeTraceMarkInput where
  pre := fun s args =>
    ⨆ (parVP : ℕ) (markP : ℕ),
      ⌜args = [s.start, s.r0, parVP, markP] ∧
        IsBranchBfsTree s.J s.B s.r0 s.vis s.dist s.parV s.parE ∧
        s.start < s.B.length ∧ s.mark.length = s.B.length ∧
        (∀ x < s.B.length, s.mark.getD x 0 = 0) ∧ 1 < 2 ^ w⌝ *
      Assn.list parVP s.parV *
      Assn.list markP s.mark
  post := fun s args ret =>
    ⨆ (parVP : ℕ) (markP : ℕ) (mark' : List ℕ),
      ⌜args = [s.start, s.r0, parVP, markP] ∧ ret = 0 ∧
        mark'.length = s.B.length ∧
        (∀ x < s.B.length, mark'.getD x 0 = 0 ∨ mark'.getD x 0 = 1) ∧
        (∀ x < s.B.length, mark'.getD x 0 = 1 ↔
          x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) s.B.length s.start).1)⌝ *
      Assn.list parVP s.parV *
      Assn.list markP mark'

theorem weTraceMark_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some weTraceMark) :
    Meets w p f ((weTraceMarkSpec w).withCost fun s _ => 45 * s.B.length + 30) := by
  sep_enter s with hT hst hml hmz hw1
  have hparVL : s.parV.length = s.B.length := hT.2.2.2.2.2.1
  have hdst_lt : s.dist.getD s.start 0 < s.B.length := isBranchBfsTree_dist_lt hT hst
  sep_step; sep_step -- cur := start; cont := 1
  sep_while (fun st : ℕ × ℕ × List ℕ =>
      let cur := st.1; let cont := st.2.1; let mk := st.2.2
      ⟨[s.start, s.r0, parVP, markP, cur, cont],
        cur < s.B.length ∧ (cont = 0 ∨ cont = 1) ∧ mk.length = s.B.length ∧
        (∀ x < s.B.length, mk.getD x 0 = 0 ∨ mk.getD x 0 = 1) ∧
        (∀ x < s.B.length,
          (mk.getD x 0 = 1 ∨
            (cont = 1 ∧ x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) (s.dist.getD cur 0) cur).1)) ↔
          x ∈ (bfsWalkUp s.parV s.parE (· == s.r0) s.B.length s.start).1),
        40 * (if cont = 1 then s.dist.getD cur 0 + 1 else 0) + 15,
        [Assn.list parVP s.parV, Assn.list markP mk]⟩)
    (fun st => if st.2.1 = 1 then s.dist.getD st.1 0 + 1 else 0)
    from (s.start, 1, s.mark) with ⟨cur, cont, mk⟩
  · have hcur := hinv; have hmkL := hinv_2; have hmk01 := hinv_3; have hiff := hinv_4
    have hcont1 : cont = 1 := hcond
    subst hcont1
    sep_step -- mem[markP + cur] := 1
    sep_step -- if cur == r0
    · sep_step -- cont := 0
      · intro x hx
        by_cases hxr : x = s.r0
        · subst hxr; right; rw [hcond_1, we_getD_lt (by simp [hmkL]; exact hx), List.getElem_set_self]
        · rw [hcond_1, we_getD_lt (by simp [hmkL]; exact hx), List.getElem_set_ne (Ne.symm hxr),
            ← we_getD_lt (d := 0) (by wr_omega : x < mk.length)]
          exact hmk01 x hx
      · intro x hx
        have hdr0 : s.dist.getD s.r0 0 = 0 := hT.2.2.2.2.2.2.2.2.1
        have h0 := hiff x hx
        rw [hcond_1, hdr0] at h0 ⊢
        simp only [bfsWalkUp, List.mem_singleton, true_and] at h0 ⊢
        rw [← h0]
        by_cases hxr : x = s.r0
        · subst hxr; rw [we_getD_lt (by simp [hmkL]; exact hx), List.getElem_set_self]; simp
        · rw [we_getD_lt (by simp [hmkL]; exact hx), List.getElem_set_ne (Ne.symm hxr),
            ← we_getD_lt (d := 0) (by wr_omega : x < mk.length)]; simp [hxr]
    · have hne : cur ≠ s.r0 := hcond_1
      obtain ⟨hp_lt, hp_dist, _, _⟩ := hT.2.2.2.2.2.2.2.2.2.2 cur hcur hne
      have hpar_get : s.parV[cur]'(by wr_omega) = s.parV.getD cur 0 := (we_getD_lt _).symm
      sep_run
      · rw [hpar_get]; simp only [↓reduceIte]; wr_omega
      · rw [hpar_get]; simp only [↓reduceIte]; wr_omega
      · intro x hx
        by_cases hxc : x = cur
        · subst hxc; right; rw [we_getD_lt (by simp [hmkL]; exact hx), List.getElem_set_self]
        · rw [we_getD_lt (by simp [hmkL]; exact hx), List.getElem_set_ne (Ne.symm hxc),
            ← we_getD_lt (d := 0) (by wr_omega : x < mk.length)]
          exact hmk01 x hx
      · intro x hx
        rw [hpar_get]
        have h0 := hiff x hx
        have hbf : (cur == s.r0) = false := beq_eq_false_iff_ne.mpr hne
        have hstep : (bfsWalkUp s.parV s.parE (· == s.r0) (s.dist.getD cur 0) cur).1 =
            cur :: (bfsWalkUp s.parV s.parE (· == s.r0) (s.dist.getD (s.parV.getD cur 0) 0)
              (s.parV.getD cur 0)).1 := by
          rw [← hp_dist]; simp [bfsWalkUp, hbf]
        rw [hstep, List.mem_cons] at h0
        rw [← h0]
        by_cases hxc : x = cur
        · subst hxc; rw [we_getD_lt (by simp [hmkL]; exact hx), List.getElem_set_self]; simp
        · rw [we_getD_lt (by simp [hmkL]; exact hx), List.getElem_set_ne (Ne.symm hxc),
            ← we_getD_lt (d := 0) (by wr_omega : x < mk.length)]; simp [hxc]
  · have hcont01 := hinv_1; have hmkL := hinv_2; have hmk01 := hinv_3; have hiff := hinv_4
    have hcont0 : cont = 0 := by wr_omega
    subst hcont0
    sep_run
    intro x hx
    simpa using hiff x hx
  · exact fun x hx => Or.inl (hmz x hx)
  · intro x hx
    have hfe := bfsWalkUp_fuel_eq hT (· == s.r0) (by simp) (s.dist.getD s.start 0)
      s.start (s.dist.getD s.start 0) s.B.length hst rfl le_rfl (by wr_omega)
    rw [hfe, hmz x hx]; simp

/-- Walk up `parV` from `start` until reaching a marked vertex (`mark[cur] = 1`), writing the
global vertices `B[cur]` into `vBuf` and parent edges `parE[cur]` into `eBuf`. Returns the
stopping local vertex `m`. -/
wram_def weTraceToMark (start, bPtr, parVP, parEP, markP, vBufP, eBufP) {
  cur := start
  len := 0
  m := mem[markP + cur]
  while m == 0 {
    bv := mem[bPtr + 1 + cur]
    mem[vBufP + len] := bv
    pe := mem[parEP + cur]
    mem[eBufP + len] := pe
    len := len + 1
    cur := mem[parVP + cur]
    m := mem[markP + cur]
    bv := 0
    pe := 0
  }
  bv := mem[bPtr + 1 + cur]
  mem[vBufP + len] := bv
  return cur
}

/-- Input bundle for `weTraceToMark`. -/
structure WeTraceToMarkInput where
  J : Graph
  B : List ℕ
  r0 : ℕ
  start : ℕ
  vis : List ℕ
  dist : List ℕ
  parV : List ℕ
  parE : List ℕ
  mark : List ℕ
  vBuf : List ℕ
  eBuf : List ℕ

/-- Specification of `weTraceToMark`. -/
def weTraceToMarkSpec (w : ℕ) : Spec WeTraceToMarkInput where
  pre := fun s args =>
    ⨆ (bPtr : ℕ) (parVP : ℕ) (parEP : ℕ) (markP : ℕ) (vBufP : ℕ) (eBufP : ℕ),
      ⌜args = [s.start, bPtr, parVP, parEP, markP, vBufP, eBufP] ∧
        IsBranchBfsTree s.J s.B s.r0 s.vis s.dist s.parV s.parE ∧
        s.start < s.B.length ∧ s.mark.length = s.B.length ∧
        s.mark.getD s.r0 0 = 1 ∧
        (∀ x < s.B.length, s.mark.getD x 0 = 0 ∨ s.mark.getD x 0 = 1) ∧
        s.vBuf.length = s.B.length ∧ s.eBuf.length = s.B.length ∧ 1 < 2 ^ w⌝ *
      Assn.list bPtr (encList s.B) *
      Assn.list parVP s.parV *
      Assn.list parEP s.parE *
      Assn.list markP s.mark *
      Assn.list vBufP s.vBuf *
      Assn.list eBufP s.eBuf
  post := fun s args ret =>
    ⨆ (bPtr : ℕ) (parVP : ℕ) (parEP : ℕ) (markP : ℕ) (vBufP : ℕ) (eBufP : ℕ) (vBuf' : List ℕ) (eBuf' : List ℕ),
      let stop : ℕ → Bool := fun x => decide (s.mark.getD x 0 = 1)
      let wk := bfsWalkUp s.parV s.parE stop s.B.length s.start
      ⌜args = [s.start, bPtr, parVP, parEP, markP, vBufP, eBufP] ∧
        ret = wk.2.2 ∧
        vBuf'.length = s.B.length ∧ eBuf'.length = s.B.length ∧
        vBuf'.take wk.1.length = wk.1.map (s.B.getD · 0) ∧
        eBuf'.take wk.2.1.length = wk.2.1⌝ *
      Assn.list bPtr (encList s.B) *
      Assn.list parVP s.parV *
      Assn.list parEP s.parE *
      Assn.list markP s.mark *
      Assn.list vBufP vBuf' *
      Assn.list eBufP eBuf'

lemma we_take_set_append {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  apply List.ext_getElem
  · simp; wr_omega
  · intro j h1 h2
    simp only [List.getElem_take]
    by_cases hji : j < i
    · rw [List.getElem_set_ne (by wr_omega), List.getElem_append_left (by simp; wr_omega), List.getElem_take]
    · have hjeq : j = i := by simp at h1; wr_omega
      subst j
      rw [List.getElem_set_self, List.getElem_append_right (by simp)]
      simp [Nat.min_eq_left (Nat.le_of_lt hi)]

set_option maxHeartbeats 800000 in
theorem weTraceToMark_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some weTraceToMark) :
    Meets w p f ((weTraceToMarkSpec w).withCost fun s _ => 75 * s.B.length + 50) := by
  sep_enter s with hT hst hmkL hmr0 hmk01 hvL heL hw1
  have hparVL : s.parV.length = s.B.length := hT.2.2.2.2.2.1
  have hparEL : s.parE.length = s.B.length := hT.2.2.2.2.2.2.1
  have hdst_lt : s.dist.getD s.start 0 < s.B.length := isBranchBfsTree_dist_lt hT hst
  let stop : ℕ → Bool := fun x => decide (s.mark.getD x 0 = 1)
  have hstop_r0 : stop s.r0 = true := decide_eq_true hmr0
  have hBenc : Assn.list bPtr (encList s.B) = (bPtr ↦ s.B.length) * Assn.list (bPtr + 1) s.B := by
    simp [encList, Assn.list_cons]
  sep_apply hBenc
  sep_step; sep_step -- cur := start; len := 0
  sep_step with hm_s; rw [← we_getD_lt (d := 0) (by wr_omega : s.start < s.mark.length)] at hm_s; subst hm_s
  sep_while (fun st : ℕ × ℕ × ℕ × List ℕ × List ℕ =>
      let cur := st.1; let len := st.2.1; let mv := st.2.2.1
      let vBuf := st.2.2.2.1; let eBuf := st.2.2.2.2
      let rem := bfsWalkUp s.parV s.parE stop (s.dist.getD cur 0) cur
      let full := bfsWalkUp s.parV s.parE stop s.B.length s.start
      ⟨[s.start, bPtr, parVP, parEP, markP, vBufP, eBufP, cur, len, mv, 0, 0],
        cur < s.B.length ∧ mv = s.mark.getD cur 0 ∧
        vBuf.length = s.B.length ∧ eBuf.length = s.B.length ∧
        len + s.dist.getD cur 0 ≤ s.dist.getD s.start 0 ∧
        vBuf.take len ++ rem.1.map (s.B.getD · 0) = full.1.map (s.B.getD · 0) ∧
        eBuf.take len ++ rem.2.1 = full.2.1 ∧
        rem.2.2 = full.2.2,
        70 * s.dist.getD cur 0 + 35,
        [(bPtr ↦ s.B.length), Assn.list (bPtr + 1) s.B,
         Assn.list parVP s.parV, Assn.list parEP s.parE,
         Assn.list markP s.mark, Assn.list vBufP vBuf, Assn.list eBufP eBuf]⟩)
    (fun st => s.dist.getD st.1 0)
    from (s.start, 0, s.mark.getD s.start 0, s.vBuf, s.eBuf) with ⟨cur, len, mv, vBuf, eBuf⟩
  · have hcur := hinv; have hmv := hinv_1; have hvL' := hinv_2; have heL' := hinv_3
    have hld := hinv_4; have hvEq := hinv_5; have heEq := hinv_6; have hmEq := hinv_7
    have hmk0 : s.mark.getD cur 0 = 0 := by wr_omega
    have hne : cur ≠ s.r0 := fun h => by rw [h, hmr0] at hmk0; wr_omega
    obtain ⟨hp_lt, hp_dist, _, _⟩ := hT.2.2.2.2.2.2.2.2.2.2 cur hcur hne
    have hlen_lt : len < s.B.length := by wr_omega
    sep_step with hbv_s; subst hbv_s
    sep_step -- mem[vBufP + len] := B[cur]
    sep_step with hpe_s; subst hpe_s
    sep_step -- mem[eBufP + len] := parE[cur]
    sep_step -- len := len + 1
    sep_step with hcur'_s; rw [← we_getD_lt (d := 0) (by wr_omega : cur < s.parV.length)] at hcur'_s; subst hcur'_s
    sep_step with hm'_s; rw [← we_getD_lt (d := 0) (by wr_omega : s.parV.getD cur 0 < s.mark.length)] at hm'_s; subst hm'_s
    have hst_f : stop cur = false := decide_eq_false (by wr_omega)
    have hrem_step : bfsWalkUp s.parV s.parE stop (s.dist.getD cur 0) cur =
        let r := bfsWalkUp s.parV s.parE stop (s.dist.getD (s.parV.getD cur 0) 0) (s.parV.getD cur 0)
        (cur :: r.1, s.parE.getD cur 0 :: r.2.1, r.2.2) := by
      rw [← hp_dist]; simp only [bfsWalkUp, hst_f, Bool.false_eq_true, ↓reduceIte]
    sep_step; sep_step -- zero bv, pe
    · rw [hrem_step] at hmEq; exact hmEq
    · rw [we_take_set_append (by wr_omega : len < vBuf.length), ← we_getD_lt hcur]
      rw [hrem_step] at hvEq
      simpa [List.append_assoc] using hvEq
    · rw [we_take_set_append (by wr_omega : len < eBuf.length), ← we_getD_lt (by wr_omega : cur < s.parE.length)]
      rw [hrem_step] at heEq
      simpa [List.append_assoc] using heEq
  · have hcur := hinv; have hmv := hinv_1; have hvL' := hinv_2; have heL' := hinv_3
    have hld := hinv_4; have hvEq := hinv_5; have heEq := hinv_6; have hmEq := hinv_7
    have hmk1 : s.mark.getD cur 0 = 1 := by
      rcases hmk01 cur hcur with h0 | h1
      · wr_omega
      · exact h1
    have hst_t : stop cur = true := decide_eq_true hmk1
    have hrem_stop : bfsWalkUp s.parV s.parE stop (s.dist.getD cur 0) cur = ([cur], [], cur) := by
      cases hd : s.dist.getD cur 0 with
      | zero => simp [bfsWalkUp]
      | succ _ => simp [bfsWalkUp, hst_t]
    rw [hrem_stop] at hvEq heEq hmEq
    simp only [List.map_singleton, List.append_nil] at hvEq heEq hmEq
    have hlen_lt : len < s.B.length := by wr_omega
    sep_step with hbv_s; subst hbv_s
    sep_step -- mem[vBufP + len] := B[cur]
    wr_set wk := bfsWalkUp s.parV s.parE stop s.B.length s.start
    have hv_fin : (vBuf.set len (s.B[cur]'hcur)).take (len + 1) = wk.1.map (s.B.getD · 0) := by
      rw [we_take_set_append (by wr_omega : len < vBuf.length), ← we_getD_lt hcur]; exact hvEq
    have hv_len : wk.1.length = len + 1 := by
      have := congrArg List.length hvEq
      simp [List.length_take, hvL', Nat.min_eq_left (Nat.le_of_lt hlen_lt)] at this
      wr_omega
    have he_len : wk.2.1.length = len := by
      have := congrArg List.length heEq
      simp [List.length_take, heL', Nat.min_eq_left (Nat.le_of_lt hlen_lt)] at this
      wr_omega
    sep_apply hBenc.symm
    sep_run
    rw [hv_len]; exact hv_fin
  · have hfe := bfsWalkUp_fuel_eq hT stop hstop_r0 (s.dist.getD s.start 0)
      s.start (s.dist.getD s.start 0) s.B.length hst rfl le_rfl (by wr_omega)
    rw [List.take_zero, List.nil_append, hfe]
  · have hfe := bfsWalkUp_fuel_eq hT stop hstop_r0 (s.dist.getD s.start 0)
      s.start (s.dist.getD s.start 0) s.B.length hst rfl le_rfl (by wr_omega)
    rw [List.take_zero, List.nil_append, hfe]
  · have hfe := bfsWalkUp_fuel_eq hT stop hstop_r0 (s.dist.getD s.start 0)
      s.start (s.dist.getD s.start 0) s.B.length hst rfl le_rfl (by wr_omega)
    rw [hfe]

/-- Walk up `parV` from `start` until reaching `stopV`, writing the global vertices `B[cur]` into
`vBuf` and parent edges `parE[cur]` into `eBuf`. Returns the vertex count `len + 1`. -/
wram_def weTraceToVert (start, stopV, bPtr, parVP, parEP, vBufP, eBufP) {
  cur := start
  len := 0
  cont := 1
  if cur == stopV {
    cont := 0
  }
  while cont == 1 {
    bv := mem[bPtr + 1 + cur]
    mem[vBufP + len] := bv
    pe := mem[parEP + cur]
    mem[eBufP + len] := pe
    len := len + 1
    cur := mem[parVP + cur]
    if cur == stopV {
      cont := 0
    }
    bv := 0
    pe := 0
  }
  bv := mem[bPtr + 1 + cur]
  mem[vBufP + len] := bv
  return len + 1
}

/-- Input bundle for `weTraceToVert`. -/
structure WeTraceToVertInput where
  J : Graph
  B : List ℕ
  r0 : ℕ
  start : ℕ
  stopV : ℕ
  vis : List ℕ
  dist : List ℕ
  parV : List ℕ
  parE : List ℕ
  vBuf : List ℕ
  eBuf : List ℕ

/-- Specification of `weTraceToVert`. -/
def weTraceToVertSpec (w : ℕ) : Spec WeTraceToVertInput where
  pre := fun s args =>
    ⨆ (bPtr : ℕ) (parVP : ℕ) (parEP : ℕ) (vBufP : ℕ) (eBufP : ℕ),
      ⌜args = [s.start, s.stopV, bPtr, parVP, parEP, vBufP, eBufP] ∧
        IsBranchBfsTree s.J s.B s.r0 s.vis s.dist s.parV s.parE ∧
        s.start < s.B.length ∧ s.stopV < s.B.length ∧
        s.stopV ∈ (bfsWalkUp s.parV s.parE (· == s.r0) s.B.length s.start).1 ∧
        s.vBuf.length = s.B.length ∧ s.eBuf.length = s.B.length ∧
        s.B.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list bPtr (encList s.B) *
      Assn.list parVP s.parV *
      Assn.list parEP s.parE *
      Assn.list vBufP s.vBuf *
      Assn.list eBufP s.eBuf
  post := fun s args ret =>
    ⨆ (bPtr : ℕ) (parVP : ℕ) (parEP : ℕ) (vBufP : ℕ) (eBufP : ℕ) (vBuf' : List ℕ) (eBuf' : List ℕ),
      let wk := bfsWalkUp s.parV s.parE (· == s.stopV) s.B.length s.start
      ⌜args = [s.start, s.stopV, bPtr, parVP, parEP, vBufP, eBufP] ∧
        ret = wk.1.length ∧
        vBuf'.length = s.B.length ∧ eBuf'.length = s.B.length ∧
        vBuf'.take wk.1.length = wk.1.map (s.B.getD · 0) ∧
        eBuf'.take wk.2.1.length = wk.2.1⌝ *
      Assn.list bPtr (encList s.B) *
      Assn.list parVP s.parV *
      Assn.list parEP s.parE *
      Assn.list vBufP vBuf' *
      Assn.list eBufP eBuf'

set_option maxHeartbeats 800000 in
theorem weTraceToVert_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some weTraceToVert) :
    Meets w p f ((weTraceToVertSpec w).withCost fun s _ => 80 * s.B.length + 55) := by
  sep_enter s with hT hst hsp hm_on hvL heL hBfit hw1
  have hparVL : s.parV.length = s.B.length := hT.2.2.2.2.2.1
  have hparEL : s.parE.length = s.B.length := hT.2.2.2.2.2.2.1
  have hdst_lt : s.dist.getD s.start 0 < s.B.length := isBranchBfsTree_dist_lt hT hst
  have hBenc : Assn.list bPtr (encList s.B) = (bPtr ↦ s.B.length) * Assn.list (bPtr + 1) s.B := by
    simp [encList, Assn.list_cons]
  sep_apply hBenc
  sep_step; sep_step; sep_step -- cur := start; len := 0; cont := 1
  -- Branch on `if start == stopV`
  have hinit_fe := bfsWalkUp_to_vert_fuel_eq hT (s.dist.getD s.start 0) s.start
    (s.dist.getD s.start 0) s.B.length hst rfl le_rfl (by wr_omega) hm_on
  sep_step
  · sep_step -- cont := 0 (start = stopV)
    sep_while (fun st : ℕ × ℕ × ℕ × List ℕ × List ℕ =>
        let cur := st.1; let len := st.2.1; let cont := st.2.2.1
        let vBuf := st.2.2.2.1; let eBuf := st.2.2.2.2
        ⟨[s.start, s.stopV, bPtr, parVP, parEP, vBufP, eBufP, cur, len, cont, 0, 0],
          cur = s.stopV ∧ len = 0 ∧ cont = 0 ∧ vBuf.length = s.B.length ∧ eBuf.length = s.B.length,
          30,
          [(bPtr ↦ s.B.length), Assn.list (bPtr + 1) s.B,
           Assn.list parVP s.parV, Assn.list parEP s.parE,
           Assn.list vBufP vBuf, Assn.list eBufP eBuf]⟩)
      (fun _ => 0)
      from (s.start, 0, 0, s.vBuf, s.eBuf) with ⟨cur, len, cont, vBuf, eBuf⟩
    · have hcur := hinv; have hlen := hinv_1; have hvL' := hinv_3; have heL' := hinv_4
      subst hcur; subst hlen
      sep_step with hbv_s; subst hbv_s
      sep_step -- mem[vBufP + 0] := B[stopV]
      have hwk : bfsWalkUp s.parV s.parE (· == s.stopV) s.B.length s.start =
          ([s.stopV], [], s.stopV) := by
        rw [hcond]
        cases hB : s.B.length with
        | zero => wr_omega
        | succ _ => simp [bfsWalkUp]
      sep_apply hBenc.symm
      sep_run
      · rw [hwk]; rfl
      · rw [hwk, List.length_singleton, List.map_singleton,
          we_take_set_append (l := vBuf) (i := 0) (v := s.B[s.stopV]'hsp) (by wr_omega),
          List.take_zero, List.nil_append, we_getD_lt hsp]
      · rw [hwk]; simp
  · sep_step -- nop
    sep_while (fun st : ℕ × ℕ × ℕ × List ℕ × List ℕ =>
        let cur := st.1; let len := st.2.1; let cont := st.2.2.1
        let vBuf := st.2.2.2.1; let eBuf := st.2.2.2.2
        let rem := bfsWalkUp s.parV s.parE (· == s.stopV) (s.dist.getD cur 0) cur
        let full := bfsWalkUp s.parV s.parE (· == s.stopV) s.B.length s.start
        ⟨[s.start, s.stopV, bPtr, parVP, parEP, vBufP, eBufP, cur, len, cont, 0, 0],
          cur < s.B.length ∧ (cont = 0 ∨ cont = 1) ∧
          (cont = 0 ↔ cur = s.stopV) ∧
          s.stopV ∈ (bfsWalkUp s.parV s.parE (· == s.r0) s.B.length cur).1 ∧
          vBuf.length = s.B.length ∧ eBuf.length = s.B.length ∧
          len + s.dist.getD cur 0 ≤ s.dist.getD s.start 0 ∧
          vBuf.take len ++ rem.1.map (s.B.getD · 0) = full.1.map (s.B.getD · 0) ∧
          eBuf.take len ++ rem.2.1 = full.2.1,
          75 * s.dist.getD cur 0 + 35,
          [(bPtr ↦ s.B.length), Assn.list (bPtr + 1) s.B,
           Assn.list parVP s.parV, Assn.list parEP s.parE,
           Assn.list vBufP vBuf, Assn.list eBufP eBuf]⟩)
      (fun st => s.dist.getD st.1 0)
      from (s.start, 0, 1, s.vBuf, s.eBuf) with ⟨cur, len, cont, vBuf, eBuf⟩
    · have hcur := hinv; have hiff0 := hinv_2; have hm_cur := hinv_3
      have hvL' := hinv_4; have heL' := hinv_5; have hld := hinv_6
      have hvEq := hinv_7; have heEq := hinv_8
      have hne_sp : cur ≠ s.stopV := fun h => by have := hiff0.mpr h; wr_omega
      have hne_r0 : cur ≠ s.r0 := by
        intro h; subst h
        have hwf : bfsWalkUp s.parV s.parE (· == s.r0) s.B.length s.r0 = ([s.r0], [], s.r0) := by
          cases hB : s.B.length with | zero => wr_omega | succ _ => simp [bfsWalkUp]
        rw [hwf, List.mem_singleton] at hm_cur
        exact hne_sp hm_cur.symm
      obtain ⟨hp_lt, hp_dist, _, _⟩ := hT.2.2.2.2.2.2.2.2.2.2 cur hcur hne_r0
      have hlen_lt : len < s.B.length := by wr_omega
      have hbf : (cur == s.stopV) = false := beq_eq_false_iff_ne.mpr hne_sp
      have hrem_step : bfsWalkUp s.parV s.parE (· == s.stopV) (s.dist.getD cur 0) cur =
          let r := bfsWalkUp s.parV s.parE (· == s.stopV) (s.dist.getD (s.parV.getD cur 0) 0) (s.parV.getD cur 0)
          (cur :: r.1, s.parE.getD cur 0 :: r.2.1, r.2.2) := by
        rw [← hp_dist]; simp [bfsWalkUp, hbf]
      have hm_par : s.stopV ∈ (bfsWalkUp s.parV s.parE (· == s.r0) s.B.length (s.parV.getD cur 0)).1 := by
        have hstep1 := bfsWalkUp_fuel_eq hT (· == s.r0) (by simp) (s.dist.getD cur 0) cur
          s.B.length (s.dist.getD cur 0) hcur rfl (by have := isBranchBfsTree_dist_lt hT hcur; wr_omega) le_rfl
        rw [hstep1, ← hp_dist] at hm_cur
        have hnr0_b : (cur == s.r0) = false := beq_eq_false_iff_ne.mpr hne_r0
        simp only [bfsWalkUp, hnr0_b, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm_cur
        have hmem_p := hm_cur.resolve_left (Ne.symm hne_sp)
        have hstep2 := bfsWalkUp_fuel_eq hT (· == s.r0) (by simp) (s.dist.getD (s.parV.getD cur 0) 0)
          (s.parV.getD cur 0) (s.dist.getD (s.parV.getD cur 0) 0) s.B.length hp_lt rfl le_rfl
          (by have := isBranchBfsTree_dist_lt hT hp_lt; wr_omega)
        rwa [← hstep2]
      sep_step with hbv_s; subst hbv_s
      sep_step -- mem[vBufP + len] := B[cur]
      sep_step with hpe_s; subst hpe_s
      sep_step -- mem[eBufP + len] := parE[cur]
      sep_step -- len := len + 1
      sep_step with hcur'_s; rw [← we_getD_lt (d := 0) (by wr_omega : cur < s.parV.length)] at hcur'_s; subst hcur'_s
      sep_step -- if cur' == stopV
      · sep_step -- cont := 0
        sep_step; sep_step -- zero bv, pe
        · rw [we_take_set_append (by wr_omega : len < vBuf.length), ← we_getD_lt hcur]
          rw [hrem_step] at hvEq; simpa [List.append_assoc] using hvEq
        · rw [we_take_set_append (by wr_omega : len < eBuf.length), ← we_getD_lt (by wr_omega : cur < s.parE.length)]
          rw [hrem_step] at heEq; simpa [List.append_assoc] using heEq
      · sep_step -- nop
        sep_step; sep_step -- zero bv, pe
        · rw [we_take_set_append (by wr_omega : len < vBuf.length), ← we_getD_lt hcur]
          rw [hrem_step] at hvEq; simpa [List.append_assoc] using hvEq
        · rw [we_take_set_append (by wr_omega : len < eBuf.length), ← we_getD_lt (by wr_omega : cur < s.parE.length)]
          rw [hrem_step] at heEq; simpa [List.append_assoc] using heEq
    · have hcur := hinv; have hcont01 := hinv_1; have hiff0 := hinv_2
      have hvL' := hinv_4; have heL' := hinv_5; have hld := hinv_6
      have hvEq := hinv_7; have heEq := hinv_8
      have hcont0 : cont = 0 := by wr_omega
      have hcur_eq : cur = s.stopV := hiff0.mp hcont0
      subst hcur_eq
      have hrem_stop : bfsWalkUp s.parV s.parE (· == s.stopV) (s.dist.getD s.stopV 0) s.stopV =
          ([s.stopV], [], s.stopV) := by
        cases hd : s.dist.getD s.stopV 0 with
        | zero => simp [bfsWalkUp]
        | succ _ => simp [bfsWalkUp]
      rw [hrem_stop] at hvEq heEq
      simp only [List.map_singleton, List.append_nil] at hvEq heEq
      have hlen_lt : len < s.B.length := by wr_omega
      sep_step with hbv_s; subst hbv_s
      sep_step -- mem[vBufP + len] := B[stopV]
      wr_set wk := bfsWalkUp s.parV s.parE (· == s.stopV) s.B.length s.start
      have hv_fin : (vBuf.set len (s.B[s.stopV]'hsp)).take (len + 1) = wk.1.map (s.B.getD · 0) := by
        rw [we_take_set_append (by wr_omega : len < vBuf.length), ← we_getD_lt hsp]; exact hvEq
      have hv_len : wk.1.length = len + 1 := by
        have := congrArg List.length hvEq
        simp [List.length_take, hvL', Nat.min_eq_left (Nat.le_of_lt hlen_lt)] at this
        wr_omega
      have he_len : wk.2.1.length = len := by
        have := congrArg List.length heEq
        simp [List.length_take, heL', Nat.min_eq_left (Nat.le_of_lt hlen_lt)] at this
        wr_omega
      sep_apply hBenc.symm
      sep_run
      · exact hv_len.symm
      · dsimp only [wk] at hv_len hv_fin; rw [hv_len]; exact hv_fin
    · rw [List.take_zero, List.nil_append, hinit_fe]
    · rw [List.take_zero, List.nil_append, hinit_fe]

/-- Copy a path of `vLen ≥ 1` vertices (from `vBuf[0..vLen-1]`) and `vLen - 1` edges (from
`eBuf[0..vLen-2]`) into flat `pool` starting at `poolPos`, either forward (`revFlag = 0`) or
reversed (`revFlag ≠ 0`). Returns `poolPos + vLen + (vLen - 1)`. -/
wram_def weCopyArmFlat (vBufP, eBufP, vLen, revFlag, poolP, poolPos) {
  for i in 0 .. vLen {
    if revFlag == 0 {
      x := mem[vBufP + i]
    } else {
      x := mem[vBufP + (vLen - 1 - i)]
    }
    mem[poolP + poolPos + i] := x
    x := 0
  }
  eLen := vLen - 1
  for i in 0 .. eLen {
    if revFlag == 0 {
      x := mem[eBufP + i]
    } else {
      x := mem[eBufP + (eLen - 1 - i)]
    }
    mem[poolP + poolPos + vLen + i] := x
    x := 0
  }
  return poolPos + vLen + eLen
}

/-- Input bundle for `weCopyArmFlat`. -/
structure WeCopyArmFlatInput where
  vBuf : List ℕ
  eBuf : List ℕ
  vLen : ℕ
  revFlag : ℕ
  pool : List ℕ
  poolPos : ℕ

/-- Specification of `weCopyArmFlat`. -/
def weCopyArmFlatSpec (w : ℕ) : Spec WeCopyArmFlatInput where
  pre := fun s args =>
    ⨆ (vBufP : ℕ) (eBufP : ℕ) (poolP : ℕ),
      ⌜args = [vBufP, eBufP, s.vLen, s.revFlag, poolP, s.poolPos] ∧
        1 ≤ s.vLen ∧ s.vLen ≤ s.vBuf.length ∧ s.vLen - 1 ≤ s.eBuf.length ∧
        s.poolPos + s.vLen + (s.vLen - 1) ≤ s.pool.length ∧
        s.pool.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list vBufP s.vBuf *
      Assn.list eBufP s.eBuf *
      Assn.list poolP s.pool
  post := fun s args ret =>
    ⨆ (vBufP : ℕ) (eBufP : ℕ) (poolP : ℕ) (pool' : List ℕ),
      ⌜args = [vBufP, eBufP, s.vLen, s.revFlag, poolP, s.poolPos] ∧
        ret = s.poolPos + s.vLen + (s.vLen - 1) ∧
        pool'.length = s.pool.length ∧
        pool'.take s.poolPos = s.pool.take s.poolPos ∧
        (pool'.drop s.poolPos).take s.vLen =
          (if s.revFlag = 0 then s.vBuf.take s.vLen else (s.vBuf.take s.vLen).reverse) ∧
        (pool'.drop (s.poolPos + s.vLen)).take (s.vLen - 1) =
          (if s.revFlag = 0 then s.eBuf.take (s.vLen - 1) else (s.eBuf.take (s.vLen - 1)).reverse)⌝ *
      Assn.list vBufP s.vBuf *
      Assn.list eBufP s.eBuf *
      Assn.list poolP pool'

lemma we_copy_step {l src : List ℕ} {base n i revFlag x : ℕ}
    (hl : base + n ≤ l.length) (hs : n ≤ src.length) (hi : i < n)
    (hx : x = if revFlag = 0 then src[i]'(by wr_omega) else src[n - 1 - i]'(by wr_omega))
    (hpre : (l.drop base).take i = (if revFlag = 0 then src.take n else (src.take n).reverse).take i) :
    ((l.set (base + i) x).drop base).take (i + 1) =
      (if revFlag = 0 then src.take n else (src.take n).reverse).take (i + 1) := by
  have htgtL : (if revFlag = 0 then src.take n else (src.take n).reverse).length = n := by
    split_ifs <;> simp [Nat.min_eq_left hs]
  apply List.ext_getElem
  · simp [htgtL]; wr_omega
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    by_cases hji : j < i
    · have hne : base + i ≠ base + j := by wr_omega
      rw [List.getElem_set_ne hne]
      have := congrArg (fun a => a[j]?) hpre
      simp only [List.getElem?_take, List.getElem?_drop, hji, ↓reduceIte,
        List.getElem?_eq_getElem (by wr_omega : base + j < l.length),
        List.getElem?_eq_getElem (by wr_omega : j < (if revFlag = 0 then src.take n else (src.take n).reverse).length)] at this
      exact Option.some.inj this
    · have hjeq : j = i := by simp at h1; wr_omega
      subst hjeq
      rw [List.getElem_set_self, hx]
      split_ifs <;> simp [List.getElem_reverse, Nat.min_eq_left hs]

lemma we_take_set_eq {l : List ℕ} {k idx v : ℕ} (h : k ≤ idx) :
    (l.set idx v).take k = l.take k := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_take]
    have hj : j < k := by simp [List.length_take] at h1; wr_omega
    exact List.getElem_set_ne (by wr_omega : idx ≠ j) _

lemma we_drop_take_set_eq {l : List ℕ} {a len idx v : ℕ} (h : a + len ≤ idx) :
    ((l.set idx v).drop a).take len = (l.drop a).take len := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    have hj : j < len := by simp [List.length_take] at h1; wr_omega
    exact List.getElem_set_ne (by wr_omega : idx ≠ a + j) _

theorem weCopyArmFlat_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some weCopyArmFlat) :
    Meets w p f ((weCopyArmFlatSpec w).withCost fun s _ => 130 * s.vLen + 65) := by
  sep_enter s with hv1 hvB heB hpool hpoolF hw1
  wr_set eLen := s.vLen - 1
  wr_set pLen := s.pool.length
  wr_set pPref := s.pool.take s.poolPos
  -- Loop 1: copy `vLen` vertices
  sep_for (fun i (cur : List ℕ) =>
      ⟨[vBufP, eBufP, s.vLen, s.revFlag, poolP, s.poolPos, i, 0, 0],
        i ≤ s.vLen ∧ cur.length = pLen ∧
        cur.take s.poolPos = pPref ∧
        (cur.drop s.poolPos).take i =
          (if s.revFlag = 0 then s.vBuf.take s.vLen else (s.vBuf.take s.vLen).reverse).take i,
        50 * (s.vLen - i) + 60 * eLen + 45,
        [Assn.list vBufP s.vBuf, Assn.list eBufP s.eBuf, Assn.list poolP cur]⟩) with cur
  · have hcurL := hinv_1; have hpref := hinv_2; have hv_ok := hinv_3
    sep_step -- if revFlag == 0
    · sep_step with hx_s; subst hx_s
      sep_step -- mem[poolP + poolPos + i] := x
      sep_run
      · rw [we_take_set_eq (by wr_omega)]; exact hpref
      · exact we_copy_step (by wr_omega) hvB hhi (by simp [hcond]) hv_ok
    · sep_step with hx_s; subst hx_s
      sep_step -- mem[poolP + poolPos + i] := x
      sep_run
      · rw [we_take_set_eq (by wr_omega)]; exact hpref
      · exact we_copy_step (by wr_omega) hvB hhi (by simp [hcond]) hv_ok
  · have hcurL := hinv_1; have hpref := hinv_2; have hv_ok := hinv_3
    have hv_full : (cur.drop s.poolPos).take s.vLen =
        (if s.revFlag = 0 then s.vBuf.take s.vLen else (s.vBuf.take s.vLen).reverse) := by
      rw [hv_ok, List.take_of_length_le (by split_ifs <;> simp [Nat.min_eq_left hvB])]
    sep_step with heLen_1; rw [show s.vLen - 1 = eLen from rfl] at heLen_1; subst heLen_1 -- eLen := vLen - 1
    -- Loop 2: copy `eLen` edges
    sep_for (fun i (cur2 : List ℕ) =>
        ⟨[vBufP, eBufP, s.vLen, s.revFlag, poolP, s.poolPos, i, 0, eLen],
          i ≤ eLen ∧ cur2.length = cur.length ∧
          cur2.take s.poolPos = cur.take s.poolPos ∧
          (cur2.drop s.poolPos).take s.vLen =
            (if s.revFlag = 0 then s.vBuf.take s.vLen else (s.vBuf.take s.vLen).reverse) ∧
          (cur2.drop (s.poolPos + s.vLen)).take i =
            (if s.revFlag = 0 then s.eBuf.take eLen else (s.eBuf.take eLen).reverse).take i,
          50 * (eLen - i) + 25,
          [Assn.list vBufP s.vBuf, Assn.list eBufP s.eBuf, Assn.list poolP cur2]⟩) with cur2
    · have hcur2L := hinv_4_1
      have hpref2 := hinv_4_2
      have hv2 := hinv_4_3
      have he_ok := hinv_4_4
      sep_step -- if revFlag == 0
      · sep_step with hx_s; subst hx_s
        sep_step -- mem[poolP + poolPos + vLen + i] := x
        sep_run
        · rw [we_take_set_eq (by wr_omega)]; exact hpref2
        · rw [we_drop_take_set_eq (by wr_omega)]; exact hv2
        · exact we_copy_step (by wr_omega) heB hhi (by simp [hcond]) he_ok
      · sep_step with hx_s; subst hx_s
        sep_step -- mem[poolP + poolPos + vLen + i] := x
        sep_run
        · rw [we_take_set_eq (by wr_omega)]; exact hpref2
        · rw [we_drop_take_set_eq (by wr_omega)]; exact hv2
        · exact we_copy_step (by wr_omega) heB hhi (by simp [hcond]) he_ok
    · have hcur2L := hinv_4_1
      have hpref2 := hinv_4_2
      have hv2 := hinv_4_3
      have he_ok := hinv_4_4
      have he_full : (cur2.drop (s.poolPos + s.vLen)).take eLen =
          (if s.revFlag = 0 then s.eBuf.take eLen else (s.eBuf.take eLen).reverse) := by
        rw [he_ok, List.take_of_length_le (by split_ifs <;> simp [Nat.min_eq_left heB])]
      sep_run
      rw [hpref2, hpref]

end MinorDecomp

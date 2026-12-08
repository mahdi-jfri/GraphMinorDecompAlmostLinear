module

public import MinorDecomp.Drivers.SmallSocietyChecker
public import WordRAM.Std.Bfs
import WordRAM.Sep.Tactic
import Mathlib.Logic.Relation
import MinorDecomp.Wram.FastArithHook

/-!
# Connecting flags in a rendition map

The three flag steps are the edges of a small graph. When the steps are
involutions, reaching every flag by breadth-first search gives the
connectivity condition of a closed map.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- The three neighbors of a flag in the flag graph of Section 4. -/
def Map.flagNeighbors (M : Map) (i : ℕ) : List ℕ :=
  if h : i < M.F then [(M.t0 ⟨i, h⟩).val, (M.t1 ⟨i, h⟩).val, (M.t2 ⟨i, h⟩).val] else []

private theorem Map.flagNeighbors_mem_iff (M : Map) (x y : Fin M.F) :
    y.val ∈ M.flagNeighbors x.val ↔ M.step x y := by
  simp only [Map.flagNeighbors, x.isLt, ↓reduceDIte, List.mem_cons, List.not_mem_nil,
    or_false, Map.step, Fin.val_inj]

private theorem Map.flagNeighbors_lt (M : Map) {x y : ℕ} (h : y ∈ M.flagNeighbors x) :
    y < M.F := by
  unfold Map.flagNeighbors at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact Fin.isLt _
  · simp at h

private theorem Map.flagNeighbors_path_of_reflTransGen (M : Map) {s t : Fin M.F}
    (h : Relation.ReflTransGen M.step s t) :
    ∃ k, WordRAM.Std.Path M.flagNeighbors s.val t.val k := by
  induction h with
  | refl => exact ⟨0, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .step hk ((M.flagNeighbors_mem_iff _ _).mpr hstep)⟩

private theorem Map.flagNeighbors_reflTransGen_of_path (M : Map) {s : Fin M.F} {z k : ℕ}
    (h : WordRAM.Std.Path M.flagNeighbors s.val z k) :
    ∃ hz : z < M.F, Relation.ReflTransGen M.step s ⟨z, hz⟩ := by
  induction h with
  | refl => exact ⟨s.isLt, .refl⟩
  | step _ he ih =>
    obtain ⟨hu, hpath⟩ := ih
    have hv := M.flagNeighbors_lt he
    exact ⟨hv, hpath.tail ((M.flagNeighbors_mem_iff ⟨_, hu⟩ ⟨_, hv⟩).mp he)⟩

/-- The flag graph walks test the equivalence closure in `Map.IsClosed` (Section 4). -/
theorem Map.flagNeighbors_path_iff_equiv (M : Map)
    (h0 : Function.Involutive M.t0) (h1 : Function.Involutive M.t1)
    (h2 : Function.Involutive M.t2) (s t : Fin M.F) :
    (∃ k, WordRAM.Std.Path M.flagNeighbors s.val t.val k) ↔ Relation.EqvGen M.step s t := by
  let _ : Std.Symm M.step := ⟨fun x y h => by
    rcases h with rfl | rfl | rfl
    · exact Or.inl (h0 x).symm
    · exact Or.inr (Or.inl (h1 x).symm)
    · exact Or.inr (Or.inr (h2 x).symm)⟩
  rw [Relation.EqvGen.eqvGen_eq_reflTransGen]
  exact ⟨fun ⟨_, h⟩ => (M.flagNeighbors_reflTransGen_of_path h).2,
    M.flagNeighbors_path_of_reflTransGen⟩

/-- The BFS distance table certifies connectivity when it has no missing flags. -/
theorem Map.flagDistances_connected_iff (M : Map)
    (h0 : Function.Involutive M.t0) (h1 : Function.Involutive M.t1)
    (h2 : Function.Involutive M.t2) {s : Fin M.F} {D : List ℕ}
    (hD : WordRAM.Std.BfsDist M.F M.flagNeighbors s.val D) :
    M.F ∉ D ↔ ∀ x y, Relation.EqvGen M.step x y := by
  constructor
  · intro h x y
    have hreach (t : Fin M.F) : Relation.EqvGen M.step s t := by
      apply (M.flagNeighbors_path_iff_equiv h0 h1 h2 s t).mp
      rcases hD.2 t.val t.isLt with ⟨hd, _⟩ | ⟨_, hd⟩
      · have ht : t.val < D.length := by rw [hD.1]; exact t.isLt
        rw [List.getD_eq_getElem _ _ ht] at hd
        exact False.elim (h (hd ▸ List.getElem_mem ht))
      · exact ⟨_, hd.1⟩
    exact Relation.EqvGen.trans _ s _ (Relation.EqvGen.symm _ _ (hreach x)) (hreach y)
  · intro h hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    have hi' : i < M.F := by rwa [hD.1] at hi
    let t : Fin M.F := ⟨i, hi'⟩
    obtain ⟨k, hk⟩ := (M.flagNeighbors_path_iff_equiv h0 h1 h2 s t).mpr (h s t)
    rcases hD.2 i hi' with ⟨_, hnone⟩ | ⟨hlt, _⟩
    · exact hnone k hk
    · rw [List.getD_eq_getElem _ _ hi, he] at hlt
      exact (Nat.lt_irrefl _) hlt

/-- Check whether BFS left any flags unreachable. -/
wram_def checkedFlagDistances (findWord : ℕ) (d, n) {
  atFlag := findWord(d, n, n)
  if atFlag == n { return 1 } else { return 0 }
}

/-- The connectedness test reads a verified flag-graph BFS distance table. -/
def checkedFlagDistancesSpec (w : ℕ) : Spec (Σ M : Map, Fin M.F × List ℕ) where
  pre := fun ⟨M, s, D⟩ args => ⨆ d : ℕ,
    ⌜args = [d, M.F] ∧ d + M.F < 2 ^ w ∧ 1 < 2 ^ w ∧
      Function.Involutive M.t0 ∧ Function.Involutive M.t1 ∧ Function.Involutive M.t2 ∧
      WordRAM.Std.BfsDist M.F M.flagNeighbors s.val D⌝ *
    Assn.list d D * $ ((20 * M.F + 70 : ℕ) : ℤ)
  post := fun ⟨M, _, D⟩ args r => ⨆ d : ℕ,
    ⌜args = [d, M.F] ∧ r ≤ 1 ∧ (r = 1 ↔ ∀ x y, Relation.EqvGen M.step x y)⌝ *
    Assn.list d D

/-- The test accepts exactly connected flag maps once BFS has finished. -/
theorem checkedFlagDistances_meets {w : ℕ} {p : Program} {f findWord : ℕ}
    (hp : p.procs[f]? = some (checkedFlagDistances findWord))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (checkedFlagDistancesSpec w) := by
  have hcall := WordRAM.Std.find_meets (w := w) hFind
  sep_enter ⟨M, s, D⟩ with hfit hw h0 h1 h2 hD
  have hlen := hD.1
  sep_step from (D, M.F) with _ hle hbefore hat
  have hcorrect : atFlag = M.F ↔ ∀ x y, Relation.EqvGen M.step x y := by
    rw [← M.flagDistances_connected_iff h0 h1 h2 hD]
    constructor
    · intro he hm
      obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp hm
      exact hbefore i (by wr_omega) ((List.getD_eq_getElem _ _ hi).trans hv)
    · intro hm
      by_contra! he
      have hi : atFlag < D.length := by wr_omega
      apply hm
      have hv := hat hi
      rw [List.getD_eq_getElem _ _ hi] at hv
      rw [← hv]
      exact List.getElem_mem hi
  sep_run
  all_goals rw [← hcorrect]
  all_goals wr_omega

/-- Write the offset and target arrays for breadth-first search of the flag graph. -/
wram_def buildFlagAdjacency (a, b, c, n, o, e) {
  for i in 0 .. n {
    mem[o + (i + 1)] := (i + 1) * 3
    mem[e + (i * 3)] := mem[a + i]
    mem[e + (i * 3 + 1)] := mem[b + i]
    mem[e + (i * 3 + 2)] := mem[c + i]
    skip
  }
  return 0
}

/-- The layout uses `n + 1` offsets and `3n` targets. -/
def buildFlagAdjacencySpec (w : ℕ) : Spec Map where
  pre := fun M args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (o : ℕ) (e : ℕ),
    ⌜args = [a, b, c, M.F, o, e] ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ c + M.F < 2 ^ w ∧
      o + M.F + 1 < 2 ^ w ∧ e + 3 * M.F + 3 < 2 ^ w⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) *
    Assn.list o (List.replicate (M.F + 1) 0) * Assn.list e (List.replicate (3 * M.F) 0) *
    $ ((150 * M.F + 35 : ℕ) : ℤ)
  post := fun M args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (o : ℕ) (e : ℕ),
    ⌜args = [a, b, c, M.F, o, e] ∧ r = 0⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) * Assn.adj o e M.F M.flagNeighbors

/-- Each flag contributes exactly three entries to the adjacency array. -/
theorem flagNeighbors_start_eq (M : Map) {i : ℕ} (hi : i ≤ M.F) :
    start M.flagNeighbors i = 3 * i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hb : i < M.F := by wr_omega
    rw [start_succ, ih (by wr_omega)]
    simp [Map.flagNeighbors, hb]
    wr_omega

private theorem flagOffsets_succ (M : Map) {i : ℕ} (hi : i < M.F) :
    offsets (i + 1) M.flagNeighbors = offsets i M.flagNeighbors ++ [3 * (i + 1)] := by
  simp only [offsets, List.range_succ (n := i + 1), List.map_append, List.map_cons, List.map_nil]
  rw [flagNeighbors_start_eq M (by wr_omega)]

private theorem offset_layout_step (o i m : ℕ) (pref : List ℕ) (v : ℕ)
    (hp : pref.length = i + 1) :
    Assn.list o pref * ((o + (i + 1)) ↦ v) *
      Assn.list (o + (i + 1) + 1) (List.replicate (m - (i + 1)) 0) =
      Assn.list o (pref ++ [v]) *
        Assn.list (o + (i + 1 + 1)) (List.replicate (m - (i + 1)) 0) := by
  rw [Assn.list_append, Assn.list_singleton, hp]
  simp [Nat.add_assoc]

private theorem targets_layout_step (e i m : ℕ) (pref : List ℕ) (x y z : ℕ)
    (hp : pref.length = 3 * i) :
    Assn.list e pref * ((e + 3 * i) ↦ x) * ((e + (3 * i + 1)) ↦ y) *
      ((e + (3 * i + 2)) ↦ z) *
      Assn.list (e + 3 * i + 1 + 1 + 1) (List.replicate (3 * (m - (i + 1))) 0) =
      Assn.list e (pref ++ [x, y, z]) *
        Assn.list (e + 3 * (i + 1)) (List.replicate (3 * (m - (i + 1))) 0) := by
  rw [Assn.list_append, hp]
  simp only [Assn.list_cons, Assn.list_nil, mul_one]
  have h1 : e + 3 * i + 1 = e + (3 * i + 1) := by wr_omega
  have h2 : e + 3 * i + 1 + 1 = e + (3 * i + 2) := by wr_omega
  have h3 : e + (3 * i + 2) + 1 = e + 3 * (i + 1) := by wr_omega
  rw [h1, ← h1, h2, h3]
  ac_rfl

/-- Building the adjacency arrays preserves the flag permutations. -/
theorem buildFlagAdjacency_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some buildFlagAdjacency) :
    Meets w p f (buildFlagAdjacencySpec w) := by
  sep_enter M with ha hb hc ho he
  let as := List.ofFn fun i => (M.t0 i).val
  let bs := List.ofFn fun i => (M.t1 i).val
  let cs := List.ofFn fun i => (M.t2 i).val
  have hla : as.length = M.F := List.length_ofFn
  have hlb : bs.length = M.F := List.length_ofFn
  have hlc : cs.length = M.F := List.length_ofFn
  sep_apply Assn.list_cons o 0 (List.replicate M.F 0)
  sep_for (fun i =>
    ⟨[a, b, c, M.F, o, e, i], i ≤ M.F, 120 * (M.F - i) + 5,
      [Assn.list a as, Assn.list b bs, Assn.list c cs,
        Assn.list o (offsets i M.flagNeighbors),
        Assn.list (o + (i + 1)) (List.replicate (M.F - i) 0),
        Assn.list e (targets i M.flagNeighbors ++ List.replicate (3 * (M.F - i)) 0)]⟩)
  · have eO : M.F - i = (M.F - (i + 1)) + 1 := by wr_omega
    have eE : 3 * (M.F - i) = ((3 * (M.F - (i + 1)) + 1) + 1) + 1 := by wr_omega
    have offSplit : List.replicate (M.F - i) (0 : ℕ) = 0 :: List.replicate (M.F - (i + 1)) 0 := by
      rw [eO, List.replicate_succ]
    have tgtSplit : List.replicate (3 * (M.F - i)) (0 : ℕ) =
        0 :: 0 :: 0 :: List.replicate (3 * (M.F - (i + 1))) 0 := by
      rw [eE, List.replicate_succ, List.replicate_succ, List.replicate_succ]
    sep_apply congrArg (Assn.list (o + (i + 1))) offSplit
    sep_apply Assn.list_cons (o + (i + 1)) 0 _
    have ht : (targets i M.flagNeighbors).length = 3 * i :=
      (length_targets _ _).trans (flagNeighbors_start_eq M (by wr_omega))
    have hsplit : Assn.list e
        (targets i M.flagNeighbors ++ List.replicate (3 * (M.F - i)) 0) =
        Assn.list e (targets i M.flagNeighbors) *
          Assn.list (e + 3 * i) (List.replicate (3 * (M.F - i)) 0) := by
      rw [Assn.list_append, ht]
    sep_apply hsplit
    sep_apply congrArg (Assn.list (e + 3 * i)) tgtSplit
    sep_apply Assn.list_cons (e + 3 * i) 0 _
    sep_apply Assn.list_cons (e + 3 * i + 1) 0 _
    sep_apply Assn.list_cons (e + 3 * i + 1 + 1) 0 _
    sep_step
    sep_step
    sep_step
    sep_step
    have x : as[i]'(by wr_omega) = (M.t0 ⟨i, hhi⟩).val := by simp [as]
    have y : bs[i]'(by wr_omega) = (M.t1 ⟨i, hhi⟩).val := by simp [bs]
    have z : cs[i]'(by wr_omega) = (M.t2 ⟨i, hhi⟩).val := by simp [cs]
    sep_apply offset_layout_step o i M.F (offsets i M.flagNeighbors) (3 * (i + 1))
      (length_offsets _ _)
    sep_apply targets_layout_step e i M.F (targets i M.flagNeighbors) as[i] bs[i] cs[i] ht
    have htargets : targets (i + 1) M.flagNeighbors =
        targets i M.flagNeighbors ++ [as[i]'(by wr_omega), bs[i]'(by wr_omega), cs[i]'(by wr_omega)] := by
      rw [targets_succ, x, y, z]
      simp [Map.flagNeighbors, hhi]
    have hofs := flagOffsets_succ M hhi
    have ht' : (targets (i + 1) M.flagNeighbors).length = 3 * (i + 1) :=
      (length_targets _ _).trans (flagNeighbors_start_eq M (by wr_omega))
    have hjoin : Assn.list e (targets i M.flagNeighbors ++ [as[i], bs[i], cs[i]]) *
        Assn.list (e + 3 * (i + 1)) (List.replicate (3 * (M.F - (i + 1))) 0) =
        Assn.list e (targets (i + 1) M.flagNeighbors ++
          List.replicate (3 * (M.F - (i + 1))) 0) := by
      rw [← htargets, Assn.list_append, ht']
    sep_apply hjoin
    sep_run
  · have ho' : List.replicate (M.F - M.F) (0 : ℕ) = [] := by simp
    have he' : targets M.F M.flagNeighbors ++ List.replicate (3 * (M.F - M.F)) 0 =
        targets M.F M.flagNeighbors := by simp
    sep_apply congrArg (Assn.list (o + (M.F + 1))) ho'
    sep_apply congrArg (Assn.list e) he'
    sep_apply (show Assn.list o (offsets M.F M.flagNeighbors) *
      Assn.list e (targets M.F M.flagNeighbors) = Assn.adj o e M.F M.flagNeighbors from rfl)
    sep_run
  all_goals simp [offsets, start]
  sep_entail

/-- Build the adjacency arrays and check by BFS that all flags can be reached from zero. -/
wram_def checkedFlagConnectivity (adjP bfsP distP : ℕ) (a, b, c, n, o, e, h) {
  built := adjP(a, b, c, n, o, e)
  last := bfsP(o, e, n, 0, h)
  connected := distP(h, n)
  return connected
}

/-- A nonempty map with involutory steps is connected exactly when the entry returns one. -/
def checkedFlagConnectivitySpec (w : ℕ) : Spec Map where
  pre := fun M args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (o : ℕ) (e : ℕ) (h : ℕ),
    ⌜args = [a, b, c, M.F, o, e, h] ∧ 0 < M.F ∧
      a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ c + M.F < 2 ^ w ∧
      o + M.F + 1 < 2 ^ w ∧ e + 3 * M.F + 3 < 2 ^ w ∧ h + M.F + M.F < 2 ^ w ∧
      Function.Involutive M.t0 ∧ Function.Involutive M.t1 ∧ Function.Involutive M.t2⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) *
    Assn.list o (List.replicate (M.F + 1) 0) * Assn.list e (List.replicate (3 * M.F) 0) *
    Assn.tank h (M.F + M.F + 0) * $ ((420 * M.F + 240 : ℕ) : ℤ)
  post := fun M args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ) (o : ℕ) (e : ℕ) (h : ℕ),
    ⌜args = [a, b, c, M.F, o, e, h] ∧ r ≤ 1 ∧ (r = 1 ↔ ∀ x y, Relation.EqvGen M.step x y)⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) *
    Assn.adj o e M.F M.flagNeighbors * Assn.block h M.F * Assn.block (h + M.F) M.F

/-- The adjacency builder and standard BFS give a verified flag connectedness test. -/
theorem checkedFlagConnectivity_meets {w : ℕ} {p : Program} {f adjP bfsP distP : ℕ}
    (hp : p.procs[f]? = some (checkedFlagConnectivity adjP bfsP distP))
    (hAdj : Meets w p adjP (buildFlagAdjacencySpec w))
    (hBfs : Meets w p bfsP ((bfsSpec w).withCost
      fun x _ => bfsCost x.1 (start x.2.1 x.1)))
    (hDist : Meets w p distP (checkedFlagDistancesSpec w)) :
    Meets w p f (checkedFlagConnectivitySpec w) := by
  sep_enter M with hn ha hb hc ho he hh h0 h1 h2
  have hNeigh : ∀ u < M.F, ∀ v ∈ M.flagNeighbors u, v < M.F :=
    fun _ _ _ hv => M.flagNeighbors_lt hv
  have hStart := flagNeighbors_start_eq M (i := M.F) le_rfl
  have hCost : bfsCost M.F (start M.flagNeighbors M.F) = 235 * M.F + 65 := by
    rw [bfsCost, hStart]
    wr_omega
  sep_step from M
  unfold Spec.withCost at hBfs
  sep_step from (M.F, M.flagNeighbors, 0, 0)
  sep_apply (show Assn.dists h M.F M.flagNeighbors 0 =
      ⨆ (D : List ℕ), ⌜WordRAM.Std.BfsDist M.F M.flagNeighbors 0 D⌝ * Assn.list h D from rfl)
  have hD : BfsDist M.F M.flagNeighbors 0 D := by assumption
  sep_step from (⟨M, ⟨0, hn⟩, D⟩ : Σ M : Map, Fin M.F × List ℕ)
  sep_apply Assn.list_le_block (a := h) hD.1
  sep_run

end MinorDecomp

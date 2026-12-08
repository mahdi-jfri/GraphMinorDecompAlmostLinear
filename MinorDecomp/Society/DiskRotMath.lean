module

public import MinorDecomp.Planarity.Spec
public import MinorDecomp.Maps.Basic
import MinorDecomp.Society.Peel
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Positive rotation systems, planarity bridge, and edge filtering

This file defines positive (orientable) rotation systems `PosRot` (allowing parallel edges and
loops) and bridges them to:
1. the `Planarity.RotationSystem` output of the deterministic linear-time planarity test
   (`Planarity.RotationSystem.toPosRot_sphere`), and
2. connected subgraph restriction (`PosRot.filterEdges_sphere`, proved via
   `NodeMap.peelToConnectedSubgraph_rot` from `MinorDecomp/Society/Peel.lean`).

Surface-preserving local insertions (`PosRot.addParallel` and `PosRot.addLoopAfter`) live in
`MinorDecomp/Society/DiskRotEdit.lean`.
-/

namespace MinorDecomp

open Planarity

@[expose] public section

/-! ## Cyclic predecessor and list splicing helpers -/

/-- Cyclic predecessor of `d` in a list `l` (returns `d` if `d ∉ l`). -/
def prevInList (l : List ℕ) (d : ℕ) : ℕ :=
  match l.idxOf? d with
  | some i => l.getD ((i + l.length - 1) % l.length) d
  | none => d

/-- Insert `ins` immediately after the first occurrence of `d` in `l`. -/
def spliceAfter : List ℕ → ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | a :: t, d, ins => if a = d then a :: (ins ++ t) else a :: spliceAfter t d ins

/-- Insert `ins` immediately before the first occurrence of `d` in `l`. -/
def spliceBefore : List ℕ → ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | a :: t, d, ins => if a = d then ins ++ (a :: t) else a :: spliceBefore t d ins

/-! ## Positive rotation systems (`PosRot`) -/

/-- An orientable (all-positive) rotation system on `n` vertices and `m` edges (allowing parallel
edges and loops). Edge `e < m` has endpoints `ends[e] = (u, v)` and contributes darts `2 * e` at
`u` and `2 * e + 1` at `v`. `rot[u]` lists the cyclic order of darts leaving vertex `u`. -/
structure PosRot where
  /-- Number of vertices. -/
  n : ℕ
  /-- Number of edges. -/
  m : ℕ
  /-- Endpoints `(u, v)` of each edge `e < m`. -/
  ends : List (ℕ × ℕ)
  /-- Cyclic list of darts leaving each vertex `u < n`. -/
  rot : List (List ℕ)

namespace PosRot

/-- Origin vertex of dart `d`: `(ends[d / 2]).1` for even `d`, `(ends[d / 2]).2` for odd `d`. -/
def origin (P : PosRot) (d : ℕ) : ℕ :=
  if d % 2 = 0 then (P.ends.getD (d / 2) (0, 0)).1 else (P.ends.getD (d / 2) (0, 0)).2

/-- Target vertex of dart `d`. -/
def target (P : PosRot) (d : ℕ) : ℕ :=
  P.origin (twin d)

/-- Cyclic successor of dart `d` around its origin vertex. -/
def nextDart (P : PosRot) (d : ℕ) : ℕ :=
  nextInList (P.rot.getD (P.origin d) []) d

/-- Cyclic predecessor of dart `d` around its origin vertex. -/
def prevDart (P : PosRot) (d : ℕ) : ℕ :=
  prevInList (P.rot.getD (P.origin d) []) d

/-- Validity of `P`: at least one edge, every vertex has positive degree, every dart `< 2 * m`
appears once across the rotation lists at its origin vertex (loops permitted). -/
structure IsValid (P : PosRot) : Prop where
  m_pos : 0 < P.m
  ends_len : P.ends.length = P.m
  rot_len : P.rot.length = P.n
  ends_lt : ∀ e ∈ P.ends, e.1 < P.n ∧ e.2 < P.n
  deg_pos : ∀ u < P.n, 0 < (P.rot.getD u []).length
  rot_mem : ∀ u < P.n, ∀ d ∈ P.rot.getD u [], d < 2 * P.m ∧ P.origin d = u
  rot_perm : P.rot.flatten.Perm (List.range (2 * P.m))

/-- Combinatorial flag map of `P` on `4 * P.m` flags, where flag `2 * d + s` (`s ∈ {0, 1}`)
represents dart `d` with side `s` (`0` = false, `1` = true). -/
def toMap (P : PosRot) : Map where
  F := 4 * P.m
  t0 z :=
    let d := z.1 / 2
    let s := z.1 % 2
    ⟨2 * twin d + (1 - s), by
      have hd : d < 2 * P.m := by wr_omega
      have htw := twin_lt hd
      wr_omega⟩
  t1 z :=
    let d := z.1 / 2
    let s := z.1 % 2
    let d' := if s = 0 then P.prevDart d else P.nextDart d
    if h : d' < 2 * P.m then ⟨2 * d' + (1 - s), by wr_omega⟩ else z
  t2 z :=
    let d := z.1 / 2
    let s := z.1 % 2
    ⟨2 * d + (1 - s), by wr_omega⟩

/-- `NodeMap` obtained from `P.toMap` by assigning label `vlab (P.origin (z / 2))` to flag `z`. -/
def toNodeMap (P : PosRot) (vlab : ℕ → Option ℕ) : NodeMap where
  toMap := P.toMap
  lab z := vlab (P.origin (z.1 / 2))

/-- Restrict `P` to a subset of `n'` vertices (mapped by `vOld`/`vNew`) and a list `kept` of old
edge indices (mapped by `eIdx` to `0 .. kept.length - 1`). -/
def filterEdges (P : PosRot) (n' : ℕ) (vOld : ℕ → ℕ) (vNew : ℕ → ℕ)
    (kept : List ℕ) (eIdx : ℕ → Option ℕ) : PosRot where
  n := n'
  m := kept.length
  ends := kept.map fun e =>
    let p := P.ends.getD e (0, 0)
    (vNew p.1, vNew p.2)
  rot := (List.range n').map fun u' =>
    (P.rot.getD (vOld u') []).filterMap fun d =>
      match eIdx (d / 2) with
      | some j => some (2 * j + d % 2)
      | none => none

end PosRot

/-- Convert a `Planarity.RotationSystem` into a `PosRot` (forgetting `isOrig`). -/
def Planarity.RotationSystem.toPosRot (R : RotationSystem) : PosRot where
  n := R.n'
  m := R.m'
  ends := R.ends
  rot := R.rot

end

/-! ## Section 1: List cyclic-order and splicing lemmas -/

public section

theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem idxOf?_eq_some_of_mem {l : List ℕ} {d : ℕ} (hd : d ∈ l) :
    ∃ i : ℕ, ∃ hi : i < l.length, l.idxOf? d = some i ∧ l[i]'hi = d := by
  induction l with
  | nil => cases hd
  | cons a t ih =>
    by_cases h : a = d
    · subst h
      exact ⟨0, by simp, by simp [List.idxOf?, List.findIdx?_cons], rfl⟩
    · have hdt : d ∈ t := (List.mem_cons.mp hd).resolve_left (Ne.symm h)
      obtain ⟨i, hi, hidx, hget⟩ := ih hdt
      refine ⟨i + 1, by simp; wr_omega, ?_, by simpa using hget⟩
      have hne : (a == d) = false := beq_false_of_ne h
      simp [List.idxOf?, List.findIdx?_cons, hne, show t.findIdx? (· == d) = some i from hidx]

theorem idxOf?_eq_some_of_nodup_getElem {l : List ℕ} (hl : l.Nodup) {i : ℕ}
    (hi : i < l.length) : l.idxOf? (l[i]'hi) = some i := by
  obtain ⟨j, hj, hidx, hget⟩ := idxOf?_eq_some_of_mem (List.getElem_mem hi)
  have hji : j = i := (List.Nodup.getElem_inj_iff hl).mp hget
  rw [hidx, hji]

theorem nextInList_mem {l : List ℕ} {d : ℕ} (hd : d ∈ l) : nextInList l d ∈ l := by
  obtain ⟨i, hi, hidx, _⟩ := idxOf?_eq_some_of_mem hd
  have hpos : 0 < l.length := by wr_omega
  have hmod : (i + 1) % l.length < l.length := Nat.mod_lt _ hpos
  simp only [nextInList, hidx, list_getD_eq_getElem _ _ _ hmod]
  exact List.getElem_mem hmod

theorem prevInList_mem {l : List ℕ} {d : ℕ} (hd : d ∈ l) : prevInList l d ∈ l := by
  obtain ⟨i, hi, hidx, _⟩ := idxOf?_eq_some_of_mem hd
  have hpos : 0 < l.length := by wr_omega
  have hmod : (i + l.length - 1) % l.length < l.length := Nat.mod_lt _ hpos
  simp only [prevInList, hidx, list_getD_eq_getElem _ _ _ hmod]
  exact List.getElem_mem hmod

theorem nextInList_getElem {l : List ℕ} (hl : l.Nodup) {i : ℕ} (hi : i < l.length) :
    nextInList l (l[i]'hi) = l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
  have hmod : (i + 1) % l.length < l.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  unfold nextInList
  rw [idxOf?_eq_some_of_nodup_getElem hl hi]
  exact list_getD_eq_getElem _ _ _ hmod

theorem prevInList_getElem {l : List ℕ} (hl : l.Nodup) {i : ℕ} (hi : i < l.length) :
    prevInList l (l[i]'hi) =
      l[(i + l.length - 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
  have hmod : (i + l.length - 1) % l.length < l.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  unfold prevInList
  rw [idxOf?_eq_some_of_nodup_getElem hl hi]
  exact list_getD_eq_getElem _ _ _ hmod

theorem prevInList_nextInList {l : List ℕ} (hl : l.Nodup) {d : ℕ} (hd : d ∈ l) :
    prevInList l (nextInList l d) = d := by
  obtain ⟨i, hi, _, rfl⟩ := idxOf?_eq_some_of_mem hd
  have hpos : 0 < l.length := Nat.zero_lt_of_lt hi
  rw [nextInList_getElem hl hi, prevInList_getElem hl (Nat.mod_lt _ hpos)]
  congr 1
  by_cases h1 : i + 1 < l.length
  · rw [Nat.mod_eq_of_lt h1]
    have h2 : i + 1 + l.length - 1 = i + l.length := by wr_omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hi_eq : i + 1 = l.length := by wr_omega
    rw [hi_eq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by wr_omega)]
    wr_omega

theorem nextInList_prevInList {l : List ℕ} (hl : l.Nodup) {d : ℕ} (hd : d ∈ l) :
    nextInList l (prevInList l d) = d := by
  obtain ⟨i, hi, _, rfl⟩ := idxOf?_eq_some_of_mem hd
  have hpos : 0 < l.length := Nat.zero_lt_of_lt hi
  rw [prevInList_getElem hl hi, nextInList_getElem hl (Nat.mod_lt _ hpos)]
  congr 1
  by_cases hi0 : i = 0
  · subst hi0
    have hlt1 : l.length - 1 < l.length := by wr_omega
    have h1 : (0 + l.length - 1) % l.length = l.length - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt hlt1]
    rw [h1, show l.length - 1 + 1 = l.length by wr_omega, Nat.mod_self]
  · have hlt1 : i - 1 < l.length := by wr_omega
    have h1 : (i + l.length - 1) % l.length = i - 1 := by
      rw [show i + l.length - 1 = (i - 1) + l.length by wr_omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
    rw [h1, show i - 1 + 1 = i by wr_omega, Nat.mod_eq_of_lt hi]

theorem iterate_nextInList_getElem {l : List ℕ} (hl : l.Nodup) {i : ℕ} (hi : i < l.length) (k : ℕ) :
    (nextInList l)^[k] (l[i]'hi) = l[(i + k) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [Function.iterate_succ_apply, nextInList_getElem hl hi, ih]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]

theorem exists_iterate_nextInList {l : List ℕ} (hl : l.Nodup) {d₁ d₂ : ℕ}
    (h1 : d₁ ∈ l) (h2 : d₂ ∈ l) : ∃ k : ℕ, (nextInList l)^[k] d₁ = d₂ := by
  obtain ⟨i, hi, _, rfl⟩ := idxOf?_eq_some_of_mem h1
  obtain ⟨j, hj, _, rfl⟩ := idxOf?_eq_some_of_mem h2
  refine ⟨(j + l.length - i) % l.length, ?_⟩
  rw [iterate_nextInList_getElem hl hi]
  congr 1
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : i + (j + l.length - i) = j + l.length := by wr_omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem split_of_mem_nodup {l : List ℕ} (hl : l.Nodup) {d : ℕ} (hd : d ∈ l) :
    ∃ pre suf, l = pre ++ d :: suf ∧ d ∉ pre := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hd
  have hnd : (pre ++ d :: suf).Nodup := hl
  rw [List.nodup_append] at hnd
  exact ⟨pre, suf, rfl, fun h => hnd.2.2 d h d List.mem_cons_self rfl⟩

theorem spliceAfter_eq_split (ins : List ℕ) {d : ℕ} :
    ∀ pre suf, d ∉ pre → spliceAfter (pre ++ d :: suf) d ins = pre ++ d :: (ins ++ suf) := by
  intro pre suf hnot
  induction pre with
  | nil => simp [spliceAfter]
  | cons a t ih =>
    have hne : a ≠ d := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : d ∉ t := fun h => hnot (List.mem_cons_of_mem a h)
    simp [spliceAfter, hne, ih hnot']

theorem spliceBefore_eq_split (ins : List ℕ) {d : ℕ} :
    ∀ pre suf, d ∉ pre → spliceBefore (pre ++ d :: suf) d ins = pre ++ ins ++ (d :: suf) := by
  intro pre suf hnot
  induction pre with
  | nil => simp [spliceBefore]
  | cons a t ih =>
    have hne : a ≠ d := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : d ∉ t := fun h => hnot (List.mem_cons_of_mem a h)
    simp [spliceBefore, hne, ih hnot', List.append_assoc]

theorem spliceAfter_perm {l : List ℕ} {d : ℕ} (hd : d ∈ l) (hl : l.Nodup) (ins : List ℕ) :
    (spliceAfter l d ins).Perm (ins ++ l) := by
  obtain ⟨pre, suf, rfl, hnot⟩ := split_of_mem_nodup hl hd
  rw [spliceAfter_eq_split ins pre suf hnot]
  have h1 : (pre ++ d :: (ins ++ suf)).Perm (pre ++ (ins ++ d :: suf)) :=
    List.Perm.append_left pre (by
      simpa [List.append_assoc] using (List.perm_middle (a := d) (l₁ := ins) (l₂ := suf)).symm)
  have h2 : (pre ++ (ins ++ d :: suf)).Perm (ins ++ (pre ++ d :: suf)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right (d :: suf) List.perm_append_comm
  exact h1.trans h2

theorem spliceBefore_perm {l : List ℕ} {d : ℕ} (hd : d ∈ l) (hl : l.Nodup) (ins : List ℕ) :
    (spliceBefore l d ins).Perm (ins ++ l) := by
  obtain ⟨pre, suf, rfl, hnot⟩ := split_of_mem_nodup hl hd
  rw [spliceBefore_eq_split ins pre suf hnot]
  rw [← List.append_assoc]
  exact List.Perm.append_right (d :: suf) List.perm_append_comm

end

/-! ## Section 2: Basic properties of `PosRot` and `PosRot.toMap` -/

namespace PosRot

public section

theorem rot_nodup {P : PosRot} (hP : P.IsValid) {u : ℕ} (hu : u < P.n) :
    (P.rot.getD u []).Nodup := by
  have hnd : P.rot.flatten.Nodup := hP.rot_perm.nodup_iff.mpr List.nodup_range
  have hu' : u < P.rot.length := by rw [hP.rot_len]; exact hu
  rw [list_getD_eq_getElem _ _ _ hu']
  exact (List.nodup_flatten.mp hnd).1 _ (List.getElem_mem hu')

theorem origin_lt {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) :
    P.origin d < P.n := by
  have he : d / 2 < P.ends.length := by rw [hP.ends_len]; wr_omega
  have h := hP.ends_lt _ (List.getElem_mem he)
  unfold origin
  rw [list_getD_eq_getElem _ _ _ he]
  split_ifs <;> [exact h.1; exact h.2]

theorem target_lt {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) :
    P.target d < P.n :=
  P.origin_lt hP (twin_lt hd)

theorem mem_rot_of_lt {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) :
    d ∈ P.rot.getD (P.origin d) [] := by
  have hmem_flat : d ∈ P.rot.flatten := hP.rot_perm.mem_iff.mpr (List.mem_range.mpr hd)
  obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hmem_flat
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
  have hun : u < P.n := by rw [← hP.rot_len]; exact hu
  have hdl' : d ∈ P.rot.getD u [] := by rwa [list_getD_eq_getElem _ _ _ hu]
  have horig : P.origin d = u := (hP.rot_mem u hun d hdl').2
  rwa [horig]

theorem mem_rot_iff {P : PosRot} (hP : P.IsValid) {u : ℕ} (hu : u < P.n) {d : ℕ} :
    d ∈ P.rot.getD u [] ↔ d < 2 * P.m ∧ P.origin d = u :=
  ⟨hP.rot_mem u hu d, fun ⟨hd, hor⟩ => hor ▸ P.mem_rot_of_lt hP hd⟩

theorem nextDart_lt {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) :
    P.nextDart d < 2 * P.m :=
  (hP.rot_mem _ (P.origin_lt hP hd) _ (nextInList_mem (P.mem_rot_of_lt hP hd))).1

theorem nextDart_origin {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) :
    P.origin (P.nextDart d) = P.origin d :=
  (hP.rot_mem _ (P.origin_lt hP hd) _ (nextInList_mem (P.mem_rot_of_lt hP hd))).2

theorem prevDart_lt {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) :
    P.prevDart d < 2 * P.m :=
  (hP.rot_mem _ (P.origin_lt hP hd) _ (prevInList_mem (P.mem_rot_of_lt hP hd))).1

theorem prevDart_origin {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) :
    P.origin (P.prevDart d) = P.origin d :=
  (hP.rot_mem _ (P.origin_lt hP hd) _ (prevInList_mem (P.mem_rot_of_lt hP hd))).2

theorem prevDart_nextDart {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) :
    P.prevDart (P.nextDart d) = d := by
  unfold prevDart
  rw [P.nextDart_origin hP hd]
  exact prevInList_nextInList (P.rot_nodup hP (P.origin_lt hP hd)) (P.mem_rot_of_lt hP hd)

theorem nextDart_prevDart {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) :
    P.nextDart (P.prevDart d) = d := by
  unfold nextDart
  rw [P.prevDart_origin hP hd]
  exact nextInList_prevInList (P.rot_nodup hP (P.origin_lt hP hd)) (P.mem_rot_of_lt hP hd)

theorem toMap_t0_even (P : PosRot) (d : ℕ) (hd : d < 2 * P.m) :
    P.toMap.t0 ⟨2 * d, by dsimp [toMap]; wr_omega⟩ =
      ⟨2 * twin d + 1, by dsimp [toMap]; have := twin_lt hd; wr_omega⟩ := by
  ext; dsimp [toMap]
  have h1 : (2 * d) / 2 = d := by wr_omega
  have h2 : (2 * d) % 2 = 0 := by wr_omega
  rw [h1, h2]

theorem toMap_t0_odd (P : PosRot) (d : ℕ) (hd : d < 2 * P.m) :
    P.toMap.t0 ⟨2 * d + 1, by dsimp [toMap]; wr_omega⟩ =
      ⟨2 * twin d, by dsimp [toMap]; have := twin_lt hd; wr_omega⟩ := by
  ext; dsimp [toMap]
  have h1 : (2 * d + 1) / 2 = d := by wr_omega
  have h2 : (2 * d + 1) % 2 = 1 := by wr_omega
  rw [h1, h2]; wr_omega

theorem toMap_t2_even (P : PosRot) (d : ℕ) (hd : d < 2 * P.m) :
    P.toMap.t2 ⟨2 * d, by dsimp [toMap]; wr_omega⟩ =
      ⟨2 * d + 1, by dsimp [toMap]; wr_omega⟩ := by
  ext; dsimp [toMap]; wr_omega

theorem toMap_t2_odd (P : PosRot) (d : ℕ) (hd : d < 2 * P.m) :
    P.toMap.t2 ⟨2 * d + 1, by dsimp [toMap]; wr_omega⟩ =
      ⟨2 * d, by dsimp [toMap]; wr_omega⟩ := by
  ext; dsimp [toMap]; wr_omega

theorem toMap_t1_even {P : PosRot} (hP : P.IsValid) (d : ℕ) (hd : d < 2 * P.m) :
    P.toMap.t1 ⟨2 * d, by dsimp [toMap]; wr_omega⟩ =
      ⟨2 * P.prevDart d + 1, by dsimp [toMap]; have := P.prevDart_lt hP hd; wr_omega⟩ := by
  have hlt := P.prevDart_lt hP hd
  ext; dsimp [toMap]
  have h1 : (2 * d) / 2 = d := by wr_omega
  have h2 : (2 * d) % 2 = 0 := by wr_omega
  simp [h1, h2, hlt]

theorem toMap_t1_odd {P : PosRot} (hP : P.IsValid) (d : ℕ) (hd : d < 2 * P.m) :
    P.toMap.t1 ⟨2 * d + 1, by dsimp [toMap]; wr_omega⟩ =
      ⟨2 * P.nextDart d, by dsimp [toMap]; have := P.nextDart_lt hP hd; wr_omega⟩ := by
  have hlt := P.nextDart_lt hP hd
  ext; dsimp [toMap]
  have h1 : (2 * d + 1) / 2 = d := by wr_omega
  have h2 : (2 * d + 1) % 2 = 1 := by wr_omega
  simp [h1, h2, hlt]

theorem toMap_faceStep_even {P : PosRot} (hP : P.IsValid) (d : ℕ) (hd : d < 2 * P.m) :
    P.toMap.faceStep ⟨2 * d, by dsimp [toMap]; wr_omega⟩ =
      ⟨2 * P.nextDart (twin d), by
        dsimp [toMap]; have := P.nextDart_lt hP (twin_lt hd); wr_omega⟩ := by
  unfold Map.faceStep
  rw [P.toMap_t0_even d hd, P.toMap_t1_odd hP (twin d) (twin_lt hd)]

theorem toMap_faceStep_odd {P : PosRot} (hP : P.IsValid) (d : ℕ) (hd : d < 2 * P.m) :
    P.toMap.faceStep ⟨2 * d + 1, by dsimp [toMap]; wr_omega⟩ =
      ⟨2 * P.prevDart (twin d) + 1, by
        dsimp [toMap]; have := P.prevDart_lt hP (twin_lt hd); wr_omega⟩ := by
  unfold Map.faceStep
  rw [P.toMap_t0_odd d hd, P.toMap_t1_even hP (twin d) (twin_lt hd)]

/-- Two flags of `P.toMap` lie at the same vertex iff their darts share the same `origin`. -/
theorem sameVertex_toMap_iff {P : PosRot} (hP : P.IsValid) {x y : Fin P.toMap.F} :
    P.toMap.SameVertex x y ↔ P.origin (x.1 / 2) = P.origin (y.1 / 2) := by
  rw [Map.sameVertex_iff_eqvGen]
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel u v huv =>
      have hu : u.1 / 2 < 2 * P.m := by have := u.2; dsimp [toMap] at this; wr_omega
      rcases huv with rfl | rfl
      · rcases Nat.mod_two_eq_zero_or_one u.1 with hm | hm
        · have hu' : u = ⟨2 * (u.1 / 2), by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
          conv_rhs => rw [hu']
          rw [P.toMap_t1_even hP _ hu]
          have hdiv : (2 * P.prevDart (u.1 / 2) + 1) / 2 = P.prevDart (u.1 / 2) := by wr_omega
          simpa [hdiv] using (P.prevDart_origin hP hu).symm
        · have hu' : u = ⟨2 * (u.1 / 2) + 1, by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
          conv_rhs => rw [hu']
          rw [P.toMap_t1_odd hP _ hu]
          have hdiv : (2 * P.nextDart (u.1 / 2)) / 2 = P.nextDart (u.1 / 2) := by wr_omega
          simpa [hdiv] using (P.nextDart_origin hP hu).symm
      · have hdiv : (P.toMap.t2 u).1 / 2 = u.1 / 2 := by dsimp [toMap]; wr_omega
        rw [hdiv]
  · intro hor
    have step_even : ∀ z : Fin P.toMap.F,
        Relation.EqvGen P.toMap.vStep z ⟨2 * (z.1 / 2), by have := z.2; dsimp [toMap] at *; wr_omega⟩ := by
      intro z
      rcases Nat.mod_two_eq_zero_or_one z.1 with hm | hm
      · have hz : z = ⟨2 * (z.1 / 2), by have := z.2; dsimp [toMap] at *; wr_omega⟩ :=
          Fin.ext (by dsimp; wr_omega)
        rw [← hz]; exact Relation.EqvGen.refl _
      · have hz : z = ⟨2 * (z.1 / 2) + 1, by have := z.2; dsimp [toMap] at *; wr_omega⟩ :=
          Fin.ext (by dsimp; wr_omega)
        refine Relation.EqvGen.rel _ _ (Or.inr ?_)
        conv_rhs => rw [hz]
        exact (P.toMap_t2_odd (z.1 / 2) (by have := z.2; dsimp [toMap] at *; wr_omega)).symm
    have step_next : ∀ d (hd : d < 2 * P.m),
        Relation.EqvGen P.toMap.vStep
          ⟨2 * d, by dsimp [toMap]; wr_omega⟩
          ⟨2 * P.nextDart d, by dsimp [toMap]; have := P.nextDart_lt hP hd; wr_omega⟩ := fun d hd => by
      have h1 : P.toMap.vStep ⟨2 * d, by dsimp [toMap]; wr_omega⟩ ⟨2 * d + 1, by dsimp [toMap]; wr_omega⟩ :=
        Or.inr (P.toMap_t2_even d hd).symm
      have h2 : P.toMap.vStep ⟨2 * d + 1, by dsimp [toMap]; wr_omega⟩
          ⟨2 * P.nextDart d, by dsimp [toMap]; have := P.nextDart_lt hP hd; wr_omega⟩ :=
        Or.inl (P.toMap_t1_odd hP d hd).symm
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1) (Relation.EqvGen.rel _ _ h2)
    have step_iter : ∀ k d (hd : d < 2 * P.m),
        ∃ hd' : (nextInList (P.rot.getD (P.origin d) []))^[k] d < 2 * P.m,
          P.origin ((nextInList (P.rot.getD (P.origin d) []))^[k] d) = P.origin d ∧
          Relation.EqvGen P.toMap.vStep ⟨2 * d, by dsimp [toMap]; wr_omega⟩
            ⟨2 * (nextInList (P.rot.getD (P.origin d) []))^[k] d, by dsimp [toMap]; wr_omega⟩ := by
      intro k
      induction k with
      | zero => intro d hd; exact ⟨hd, rfl, Relation.EqvGen.refl _⟩
      | succ k ih =>
        intro d hd
        obtain ⟨hd1, hor1, hrel1⟩ := ih d hd
        wr_set d1 := (nextInList (P.rot.getD (P.origin d) []))^[k] d
        have hstep_eq : (nextInList (P.rot.getD (P.origin d) []))^[k + 1] d = P.nextDart d1 := by
          rw [Function.iterate_succ_apply']; unfold nextDart; rw [hor1]
        have hlt_next : (nextInList (P.rot.getD (P.origin d) []))^[k + 1] d < 2 * P.m :=
          hstep_eq ▸ P.nextDart_lt hP hd1
        refine ⟨hlt_next, hstep_eq ▸ (P.nextDart_origin hP hd1).trans hor1, ?_⟩
        have hrel2 := Relation.EqvGen.trans _ _ _ hrel1 (step_next d1 hd1)
        have hfin : (⟨2 * P.nextDart d1, by dsimp [toMap]; have := P.nextDart_lt hP hd1; wr_omega⟩ : Fin P.toMap.F) =
            ⟨2 * (nextInList (P.rot.getD (P.origin d) []))^[k + 1] d, by
              dsimp [toMap]; exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hlt_next (by decide)) (by wr_omega)⟩ :=
          Fin.ext (by dsimp only; rw [hstep_eq])
        exact hfin ▸ hrel2
    have hx : x.1 / 2 < 2 * P.m := by have := x.2; dsimp [toMap] at this; wr_omega
    have hy : y.1 / 2 < 2 * P.m := by have := y.2; dsimp [toMap] at this; wr_omega
    have hx_mem : x.1 / 2 ∈ P.rot.getD (P.origin (x.1 / 2)) [] := P.mem_rot_of_lt hP hx
    have hy_mem : y.1 / 2 ∈ P.rot.getD (P.origin (x.1 / 2)) [] := hor ▸ P.mem_rot_of_lt hP hy
    obtain ⟨k, hk⟩ := exists_iterate_nextInList (P.rot_nodup hP (P.origin_lt hP hx)) hx_mem hy_mem
    obtain ⟨_, _, hmid⟩ := step_iter k (x.1 / 2) hx
    have hfin : (⟨2 * (nextInList (P.rot.getD (P.origin (x.1 / 2)) []))^[k] (x.1 / 2), by
        dsimp [toMap]; rw [hk]; wr_omega⟩ : Fin P.toMap.F) =
        ⟨2 * (y.1 / 2), by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp; rw [hk])
    have hmid' : Relation.EqvGen P.toMap.vStep
        ⟨2 * (x.1 / 2), by dsimp [toMap]; wr_omega⟩ ⟨2 * (y.1 / 2), by dsimp [toMap]; wr_omega⟩ :=
      hfin ▸ hmid
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (step_even x) hmid')
      (step_even y).symm

/-- Two flags of `P.toMap` lie on the same edge iff they belong to the same edge index `z / 4`. -/
theorem sameEdge_toMap_iff {P : PosRot} {x y : Fin P.toMap.F} :
    P.toMap.SameEdge x y ↔ x.1 / 4 = y.1 / 4 := by
  rw [Map.sameEdge_iff_eqvGen]
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel u v huv =>
      rcases huv with rfl | rfl
      · dsimp [toMap]
        have htw := twin_div_two (u.1 / 2)
        have h1 : (2 * twin (u.1 / 2) + (1 - u.1 % 2)) / 4 = twin (u.1 / 2) / 2 := by wr_omega
        wr_omega
      · dsimp [toMap]; wr_omega
  · intro he
    have to_base : ∀ z : Fin P.toMap.F,
        Relation.EqvGen P.toMap.eStep z ⟨4 * (z.1 / 4), by have := z.2; dsimp [toMap] at *; wr_omega⟩ := by
      intro z
      have hdiv : z.1 / 2 < 2 * P.m := by have := z.2; dsimp [toMap] at *; wr_omega
      have hr : z.1 % 4 = 0 ∨ z.1 % 4 = 1 ∨ z.1 % 4 = 2 ∨ z.1 % 4 = 3 := by wr_omega
      rcases hr with hr | hr | hr | hr
      · have hz : z = ⟨4 * (z.1 / 4), by have := z.2; dsimp [toMap] at *; wr_omega⟩ :=
          Fin.ext (by dsimp; wr_omega)
        rw [← hz]; exact Relation.EqvGen.refl _
      · refine Relation.EqvGen.rel _ _ (Or.inr ?_)
        ext; dsimp [toMap]; wr_omega
      · have h1 : P.toMap.eStep z ⟨4 * (z.1 / 4) + 1, by have := z.2; dsimp [toMap] at *; wr_omega⟩ := by
          left; ext; dsimp [toMap, twin]; split_ifs <;> wr_omega
        have h2 : P.toMap.eStep ⟨4 * (z.1 / 4) + 1, by have := z.2; dsimp [toMap] at *; wr_omega⟩
            ⟨4 * (z.1 / 4), by have := z.2; dsimp [toMap] at *; wr_omega⟩ := by
          right; ext; dsimp [toMap]; wr_omega
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1) (Relation.EqvGen.rel _ _ h2)
      · refine Relation.EqvGen.rel _ _ (Or.inl ?_)
        ext; dsimp [toMap, twin]; split_ifs <;> wr_omega
    have hbase : (⟨4 * (x.1 / 4), by have := x.2; dsimp [toMap] at *; wr_omega⟩ : Fin P.toMap.F) =
        ⟨4 * (y.1 / 4), by have := y.2; dsimp [toMap] at *; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
    exact Relation.EqvGen.trans _ _ _ (to_base x) (hbase ▸ (to_base y).symm)

/-- Validity of `P.toNodeMap vlab` whenever `P.toMap` is closed and `vlab` is injective on `Some`
labels among `0 .. P.n - 1`. -/
theorem toNodeMap_isValid {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed)
    {vlab : ℕ → Option ℕ}
    (hinj : ∀ u < P.n, ∀ v < P.n, ∀ a, vlab u = some a → vlab v = some a → u = v) :
    (P.toNodeMap vlab).IsValid := by
  refine ⟨hCl, fun z => ?_, fun a b v ha hb => ?_⟩
  · have hz : z.1 / 2 < 2 * P.m := by have := z.2; dsimp [toNodeMap, toMap] at *; wr_omega
    have h1 : (P.toMap.t1 z).1 / 2 =
        if z.1 % 2 = 0 then P.prevDart (z.1 / 2) else P.nextDart (z.1 / 2) := by
      let z0 : Fin P.toMap.F := z
      rcases Nat.mod_two_eq_zero_or_one z0.1 with hm | hm
      · have hz' : z0 = ⟨2 * (z0.1 / 2), by change 2 * (z0.1 / 2) < 4 * P.m; wr_omega⟩ := by
          apply Fin.ext; dsimp only; wr_omega
        change (P.toMap.t1 z0).1 / 2 = _
        rw [hz', P.toMap_t1_even hP _ hz]; simp [z0, hm]; wr_omega
      · have hz' : z0 = ⟨2 * (z0.1 / 2) + 1, by change 2 * (z0.1 / 2) + 1 < 4 * P.m; wr_omega⟩ := by
          apply Fin.ext; dsimp only; wr_omega
        change (P.toMap.t1 z0).1 / 2 = _
        rw [hz', P.toMap_t1_odd hP _ hz]; simp [z0, hm]
    have h2 : (P.toMap.t2 z).1 / 2 = z.1 / 2 := by dsimp [toMap]; wr_omega
    constructor
    · change vlab (P.origin ((P.toMap.t1 z).1 / 2)) = vlab (P.origin (z.1 / 2))
      rw [h1]
      split_ifs
      · rw [P.prevDart_origin hP hz]
      · rw [P.nextDart_origin hP hz]
    · change vlab (P.origin ((P.toMap.t2 z).1 / 2)) = vlab (P.origin (z.1 / 2))
      rw [h2]
  · have ha' : a.1 / 2 < 2 * P.m := by have := a.2; dsimp [toNodeMap, toMap] at *; wr_omega
    have hb' : b.1 / 2 < 2 * P.m := by have := b.2; dsimp [toNodeMap, toMap] at *; wr_omega
    exact (P.sameVertex_toMap_iff hP).mpr
      (hinj _ (P.origin_lt hP ha') _ (P.origin_lt hP hb') v ha hb)

/-- Reversing the orientation of a facial walk in a closed map `M` via `y = M.t1 x`: `y` lies in
the same face as `x`, has the same `faceLength`, and at step `i` lies at the same vertex as step
`(L - i) % L` from `x`. -/
theorem faceStep_t1_reverse {M : Map} (hM : M.IsClosed) (x : Fin M.F) :
    let y := M.t1 x
    let L := M.faceLength x
    M.SameFace x y ∧
    M.faceLength y = L ∧
    ∀ i < L, M.SameVertex (M.faceStep^[i] y) (M.faceStep^[(L - i) % L] x) := by
  intro y L
  have hLpos : 0 < L := hM.faceLength_pos x
  have hstep : ∀ k, M.faceStep^[k] y = M.t1 (M.faceStep^[(L - k % L) % L] x) := by
    intro k
    have hinv : ∀ u : Fin M.F, M.faceStep (M.t1 (M.faceStep u)) = M.t1 u := fun u => by
      simp [Map.faceStep, hM.t1_t1, hM.t0_t0]
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
      rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      wr_set r := (L - (k + 1) % L) % L
      have hr : (r + 1) % L = (L - k % L) % L := by
        have hk : k % L < L := Nat.mod_lt k hLpos
        by_cases h1 : k % L + 1 < L
        · have hmod1 : (k + 1) % L = k % L + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by wr_omega)]; exact Nat.mod_eq_of_lt h1
          have hr_eq : r = L - (k % L + 1) := by
            dsimp [r]; rw [hmod1]; exact Nat.mod_eq_of_lt (by wr_omega)
          rw [hr_eq, show L - (k % L + 1) + 1 = L - k % L by wr_omega]
        · have hk_eq : k % L = L - 1 := by wr_omega
          have hmod1 : (k + 1) % L = 0 := by
            have : (k % L + 1) % L = 0 := by rw [hk_eq, show L - 1 + 1 = L by wr_omega, Nat.mod_self]
            rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at this
          have hr_eq : r = 0 := by dsimp [r]; rw [hmod1, Nat.sub_zero, Nat.mod_self]
          rw [hr_eq, hk_eq, Nat.zero_add, show L - (L - 1) = 1 by wr_omega]
      have hEq : M.faceStep^[(L - k % L) % L] x = M.faceStep (M.faceStep^[r] x) := by
        rw [← Function.iterate_succ_apply' M.faceStep r x, ← M.faceStep_iterate_mod_faceLength x (r + 1), hr]
      rw [hEq, hinv]
  have hlen : M.faceLength y = L := by
    have hper : M.faceStep^[L] y = y := by
      rw [hstep L, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Function.iterate_zero_apply]
    have hle : M.faceLength y ≤ L := Function.IsPeriodicPt.minimalPeriod_le hLpos hper
    have hge : L ≤ M.faceLength y := by
      wr_set Ly := M.faceLength y
      have hLypos : 0 < Ly := hM.faceLength_pos y
      have hper_y : M.faceStep^[Ly] y = y := M.faceStep_iterate_faceLength y
      rw [hstep Ly] at hper_y
      have hx_eq : M.faceStep^[(L - Ly % L) % L] x = x := hM.t1_injective hper_y
      have h0 : (L - Ly % L) % L = 0 := by
        have hlt : (L - Ly % L) % L < L := Nat.mod_lt _ hLpos
        exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hlt hLpos).mp hx_eq
      by_contra hlt
      have hLy_lt : Ly < L := by wr_omega
      rw [Nat.mod_eq_of_lt hLy_lt, Nat.mod_eq_of_lt (by wr_omega)] at h0
      wr_omega
    wr_omega
  refine ⟨M.sameFace_t1 x, hlen, fun i hi => ?_⟩
  rw [hstep i, Nat.mod_eq_of_lt hi]
  exact (M.sameVertex_t1 _).symm

end

end PosRot

/-! ## Section 3: `Planarity.RotationSystem.toPosRot` -/

namespace Planarity.RotationSystem

public section

/-- `R.toPosRot` is valid whenever `R` is a valid `Planarity.RotationSystem`. -/
theorem toPosRot_isValid {R : RotationSystem} (hV : R.IsValid) : R.toPosRot.IsValid :=
  ⟨hV.1, hV.2.1, hV.2.2.2.1,
    fun e he => ⟨(hV.2.2.2.2.1 e he).1, (hV.2.2.2.2.1 e he).2.1⟩,
    hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2⟩

/-- Existence of a `Map.Iso` between `R.toPosRot.toMap` and any map `M` witnessing `R.IsMapOf M`. -/
theorem toPosRot_exists_iso {R : RotationSystem} (hV : R.IsValid) {M : Map} (hCl : M.IsClosed)
    (hMap : R.IsMapOf M) : Nonempty (Map.Iso R.toPosRot.toMap M) := by
  classical
  have hP := toPosRot_isValid hV
  obtain ⟨hF, c, δ, hc, hδ_inj, hδ_true, _, ht02, ht12, _⟩ := hMap
  have hF_eq : R.toPosRot.toMap.F = 4 * R.m' := rfl
  let toFun : Fin R.toPosRot.toMap.F → Fin M.F := fun z =>
    let d : Fin (2 * R.m') := ⟨z.1 / 2, by have := z.2; dsimp [PosRot.toMap, toPosRot] at *; wr_omega⟩
    if z.1 % 2 = 0 then δ d else M.t2 (δ d)
  have htoFun_even : ∀ d (hd : d < 2 * R.m'),
      toFun ⟨2 * d, by dsimp [PosRot.toMap, toPosRot]; wr_omega⟩ = δ ⟨d, hd⟩ := fun d hd => by
    simp [toFun, show (2 * d) % 2 = 0 by wr_omega, show (2 * d) / 2 = d by wr_omega]
  have htoFun_odd : ∀ d (hd : d < 2 * R.m'),
      toFun ⟨2 * d + 1, by dsimp [PosRot.toMap, toPosRot]; wr_omega⟩ = M.t2 (δ ⟨d, hd⟩) := fun d hd => by
    simp [toFun, show (2 * d + 1) % 2 = 1 by wr_omega, show (2 * d + 1) / 2 = d by wr_omega]
  have hc_t2_δ : ∀ d, c (M.t2 (δ d)) = false := fun d => by
    have hne := (hc (δ d)).2.2; rw [hδ_true d] at hne; exact Bool.eq_false_iff.mpr hne
  have hinj : Function.Injective toFun := by
    intro a b hab
    have ha : a.1 / 2 < 2 * R.m' := by have := a.2; dsimp [PosRot.toMap, toPosRot] at *; wr_omega
    have hb : b.1 / 2 < 2 * R.m' := by have := b.2; dsimp [PosRot.toMap, toPosRot] at *; wr_omega
    rcases Nat.mod_two_eq_zero_or_one a.1 with hma | hma <;>
    rcases Nat.mod_two_eq_zero_or_one b.1 with hmb | hmb
    · simp only [toFun, hma, hmb, ↓reduceIte] at hab
      have := congrArg Fin.val (hδ_inj hab); exact Fin.ext (by dsimp at this; wr_omega)
    · simp only [toFun, hma, hmb, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hab
      have h1 := congrArg c hab; rw [hδ_true, hc_t2_δ] at h1; cases h1
    · simp only [toFun, hma, hmb, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hab
      have h1 := congrArg c hab; rw [hc_t2_δ, hδ_true] at h1; cases h1
    · simp only [toFun, hma, hmb, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hab
      have := congrArg Fin.val (hδ_inj (hCl.t2_injective hab)); exact Fin.ext (by dsimp at this; wr_omega)
  have hcard : Fintype.card (Fin R.toPosRot.toMap.F) = Fintype.card (Fin M.F) := by
    simp [hF_eq, hF]
  let eqv : Fin R.toPosRot.toMap.F ≃ Fin M.F :=
    Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard⟩)
  have hprev_next : ∀ d : Fin (2 * R.m'),
      R.nextDart (R.toPosRot.prevDart d.1) = d.1 := fun d =>
    R.toPosRot.nextDart_prevDart hP d.2
  refine ⟨⟨eqv, ?_, ?_, ?_⟩⟩
  · intro z
    have hd : z.1 / 2 < 2 * R.m' := by have := z.2; dsimp [PosRot.toMap, toPosRot] at *; wr_omega
    rcases Nat.mod_two_eq_zero_or_one z.1 with hm | hm
    · have hz : z = ⟨2 * (z.1 / 2), by dsimp [PosRot.toMap, toPosRot]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      rw [hz, R.toPosRot.toMap_t0_even _ hd]
      change toFun _ = M.t0 (toFun _)
      rw [htoFun_odd _ (twin_lt hd), htoFun_even _ hd, ← ht02 ⟨z.1 / 2, hd⟩,
          hCl.t0_t2, hCl.t2_t2]
    · have hz : z = ⟨2 * (z.1 / 2) + 1, by dsimp [PosRot.toMap, toPosRot]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      rw [hz, R.toPosRot.toMap_t0_odd _ hd]
      change toFun _ = M.t0 (toFun _)
      rw [htoFun_even _ (twin_lt hd), htoFun_odd _ hd, ← ht02 ⟨z.1 / 2, hd⟩]
  · intro z
    have hd : z.1 / 2 < 2 * R.m' := by have := z.2; dsimp [PosRot.toMap, toPosRot] at *; wr_omega
    rcases Nat.mod_two_eq_zero_or_one z.1 with hm | hm
    · have hz : z = ⟨2 * (z.1 / 2), by dsimp [PosRot.toMap, toPosRot]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      rw [hz, R.toPosRot.toMap_t1_even hP _ hd]
      change toFun _ = M.t1 (toFun _)
      have hpr := R.toPosRot.prevDart_lt hP hd
      rw [htoFun_odd _ hpr, htoFun_even _ hd]
      obtain ⟨hnext_lt, h12⟩ := ht12 ⟨R.toPosRot.prevDart (z.1 / 2), hpr⟩
      have heq_fin : (⟨R.nextDart (R.toPosRot.prevDart (z.1 / 2)), hnext_lt⟩ : Fin (2 * R.m')) =
          ⟨z.1 / 2, hd⟩ := Fin.ext (hprev_next ⟨z.1 / 2, hd⟩)
      rw [heq_fin] at h12
      rw [← h12, hCl.t1_t1]
    · have hz : z = ⟨2 * (z.1 / 2) + 1, by dsimp [PosRot.toMap, toPosRot]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      rw [hz, R.toPosRot.toMap_t1_odd hP _ hd]
      change toFun _ = M.t1 (toFun _)
      have hnx := R.toPosRot.nextDart_lt hP hd
      rw [htoFun_even _ hnx, htoFun_odd _ hd]
      obtain ⟨hnext_lt, h12⟩ := ht12 ⟨z.1 / 2, hd⟩
      have heq_fin : (⟨R.toPosRot.nextDart (z.1 / 2), hnx⟩ : Fin (2 * R.m')) =
          ⟨R.nextDart (z.1 / 2), hnext_lt⟩ := Fin.ext rfl
      rw [heq_fin, ← h12]
  · intro z
    have hd : z.1 / 2 < 2 * R.m' := by have := z.2; dsimp [PosRot.toMap, toPosRot] at *; wr_omega
    rcases Nat.mod_two_eq_zero_or_one z.1 with hm | hm
    · have hz : z = ⟨2 * (z.1 / 2), by dsimp [PosRot.toMap, toPosRot]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      rw [hz, R.toPosRot.toMap_t2_even _ hd]
      change toFun _ = M.t2 (toFun _)
      rw [htoFun_odd _ hd, htoFun_even _ hd]
    · have hz : z = ⟨2 * (z.1 / 2) + 1, by dsimp [PosRot.toMap, toPosRot]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      rw [hz, R.toPosRot.toMap_t2_odd _ hd]
      change toFun _ = M.t2 (toFun _)
      rw [htoFun_even _ hd, htoFun_odd _ hd, hCl.t2_t2]

/-- A spherical `Planarity.RotationSystem` yields a valid sphere `PosRot`. -/
theorem toPosRot_sphere {R : RotationSystem} (hS : R.IsSphereEmbedding) :
    R.toPosRot.IsValid ∧ R.toPosRot.toMap.IsClosed ∧ R.toPosRot.toMap.eulerChar = 2 := by
  obtain ⟨hV, M, hCl, hχ, hMap⟩ := hS
  obtain ⟨iso⟩ := toPosRot_exists_iso hV hCl hMap
  exact ⟨toPosRot_isValid hV, iso.isClosed_iff.mpr hCl, iso.eulerChar_eq.trans hχ⟩

end

end Planarity.RotationSystem

/-! ## Section 4: `PosRot.filterEdges` via `NodeMap.peelToConnectedSubgraph_rot` -/

private theorem nextInList_filterMap_of_first_kept {l : List ℕ} (hl : l.Nodup)
    {f : ℕ → Option ℕ} (hf_inj : ∀ a b c, f a = some c → f b = some c → a = b)
    {d : ℕ} (hd : d ∈ l) {c : ℕ} (hfd : f d = some c) :
    ∃ (k : ℕ) (d' : ℕ) (c' : ℕ),
      (∀ i < k, f ((nextInList l)^[i + 1] d) = none) ∧
      (nextInList l)^[k + 1] d = d' ∧
      f d' = some c' ∧
      nextInList (l.filterMap f) c = c' := by
  classical
  have hnd_fm : (l.filterMap f).Nodup := by
    clear hd hfd
    induction l with
    | nil => simp
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
      simp only [List.filterMap_cons]
      cases hfa : f a with
      | none => exact ih ht
      | some ca =>
        refine List.nodup_cons.mpr ⟨?_, ih ht⟩
        intro hmem
        obtain ⟨b, hbt, hfb⟩ := List.mem_filterMap.mp hmem
        exact ha ((hf_inj a b ca hfa hfb) ▸ hbt)
  obtain ⟨i, hi, _, rfl⟩ := idxOf?_eq_some_of_mem hd
  have hLpos : 0 < l.length := Nat.zero_lt_of_lt hi
  let P_step : ℕ → Prop := fun t => (f (l[(i + t + 1) % l.length]'(Nat.mod_lt _ hLpos))).isSome
  have hex : ∃ t, P_step t := by
    refine ⟨l.length - 1, ?_⟩
    have hidx : (i + (l.length - 1) + 1) % l.length = i := by
      rw [show i + (l.length - 1) + 1 = i + l.length by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    simp [P_step, hidx, hfd]
  let k := Nat.find hex
  have hk_spec : P_step k := Nat.find_spec hex
  have hk_min : ∀ j < k, ¬ P_step j := fun j hj => Nat.find_min hex hj
  have hk_lt : k < l.length := by
    by_contra hge
    have hlt : l.length - 1 < k := by wr_omega
    apply hk_min (l.length - 1) hlt
    have hidx : (i + (l.length - 1) + 1) % l.length = i := by
      rw [show i + (l.length - 1) + 1 = i + l.length by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    simp [P_step, hidx, hfd]
  wr_set d' := l[(i + k + 1) % l.length]'(Nat.mod_lt _ hLpos)
  obtain ⟨c', hfc'⟩ := Option.isSome_iff_exists.mp hk_spec
  refine ⟨k, d', c', ?_, ?_, hfc', ?_⟩
  · intro j hj
    rw [iterate_nextInList_getElem hl hi (j + 1)]
    have hnot := hk_min j hj
    dsimp [P_step] at hnot
    have hget_eq : l[(i + (j + 1)) % l.length]'(Nat.mod_lt _ hLpos) =
        l[(i + j + 1) % l.length]'(Nat.mod_lt _ hLpos) :=
      congrArg (fun idx => l[idx % l.length]'(Nat.mod_lt _ hLpos)) (Nat.add_assoc i j 1).symm
    rw [hget_eq]
    cases h : f (l[(i + j + 1) % l.length]'(Nat.mod_lt _ hLpos)) with
    | none => rfl
    | some _ => simp [h] at hnot
  · rw [iterate_nextInList_getElem hl hi (k + 1)]
    exact congrArg (fun idx => l[idx % l.length]'(Nat.mod_lt _ hLpos)) (Nat.add_assoc i k 1).symm
  · have hfm_split : l.filterMap f = (l.take i).filterMap f ++ [c] ++ (l.drop (i + 1)).filterMap f := by
      have hl_eq : l = l.take i ++ [l[i]'hi] ++ l.drop (i + 1) := by
        have h1 := (List.take_append_drop i l).symm
        have h2 : l.drop i = l[i]'hi :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
        rw [h2] at h1; rw [List.append_assoc]; exact h1
      conv_lhs => rw [hl_eq]
      rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hfd]
    have hnot_between : ∀ j, j < k → f (l[(i + j + 1) % l.length]'(Nat.mod_lt _ hLpos)) = none := by
      intro j hj
      have hnot := hk_min j hj
      dsimp [P_step] at hnot
      cases h : f (l[(i + j + 1) % l.length]'(Nat.mod_lt _ hLpos)) with
      | none => rfl
      | some _ => simp [h] at hnot
    wr_set pre := (l.take i).filterMap f
    wr_set suf := (l.drop (i + 1)).filterMap f
    have hidx_c : (l.filterMap f).idxOf? c = some pre.length := by
      have hlen_lt : pre.length < (l.filterMap f).length := by rw [hfm_split]; simp
      have hget_c : (l.filterMap f)[pre.length]'hlen_lt = c := by
        simp [hfm_split, List.getElem_append_right (le_refl _)]
      rw [← hget_c]; exact idxOf?_eq_some_of_nodup_getElem hnd_fm hlen_lt
    unfold nextInList
    rw [hidx_c]
    dsimp only
    by_cases hwrap : i + k + 1 < l.length
    · have hdrop_none : ∀ m (hm : m < k), f ((l.drop (i + 1))[m]'(by simp; wr_omega)) = none := fun m hm => by
        have h1 := hnot_between m hm
        have hget_eq : (l.drop (i + 1))[m]'(by simp; wr_omega) =
            l[(i + m + 1) % l.length]'(Nat.mod_lt _ hLpos) := by
          rw [List.getElem_drop]; congr 1
          rw [Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
        rw [hget_eq]; exact h1
      have hdrop_k : f ((l.drop (i + 1))[k]'(by simp; wr_omega)) = some c' := by
        have h1 : d' = (l.drop (i + 1))[k]'(by simp; wr_omega) := by
          dsimp only [d']; rw [List.getElem_drop]; congr 1
          rw [Nat.mod_eq_of_lt hwrap]; wr_omega
        exact h1 ▸ hfc'
      have hsuf_head : ∃ suf', suf = c' :: suf' := by
        have hsub : l.drop (i + 1) = (l.drop (i + 1)).take k ++ [(l.drop (i + 1))[k]'(by simp; wr_omega)] ++
            (l.drop (i + 1)).drop (k + 1) := by
          have h1 := (List.take_append_drop k (l.drop (i + 1))).symm
          have h2 := List.drop_eq_getElem_cons (show k < (l.drop (i + 1)).length by simp; wr_omega)
          rw [h2] at h1; rw [List.append_assoc]; exact h1
        have htk_nil : ((l.drop (i + 1)).take k).filterMap f = [] := by
          apply List.filterMap_eq_nil_iff.mpr
          intro x hx
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
          have hmk : m < k := by simp at hm; wr_omega
          simpa [List.getElem_take] using hdrop_none m hmk
        refine ⟨((l.drop (i + 1)).drop (k + 1)).filterMap f, ?_⟩
        dsimp [suf]; conv_lhs => rw [hsub]
        rw [List.filterMap_append, List.filterMap_append, htk_nil, List.filterMap_cons,
          List.filterMap_nil, hdrop_k]
        rfl
      obtain ⟨suf', hsuf'⟩ := hsuf_head
      have hmod : (pre.length + 1) % (l.filterMap f).length = pre.length + 1 := by
        rw [hfm_split, hsuf']; exact Nat.mod_eq_of_lt (by simp)
      rw [hmod, list_getD_eq_getElem _ _ _ (by rw [hfm_split, hsuf']; simp)]
      simp [hfm_split, hsuf', List.getElem_append_right (show pre.length ≤ pre.length + 1 by wr_omega)]
    · have hsuf_nil : suf = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro x hx
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
        have hmk : m < k := by simp at hm; wr_omega
        have h1 := hnot_between m hmk
        have hget_eq : (l.drop (i + 1))[m]'hm = l[(i + m + 1) % l.length]'(Nat.mod_lt _ hLpos) := by
          rw [List.getElem_drop]; congr 1
          rw [Nat.mod_eq_of_lt (by simp at hm; wr_omega)]; wr_omega
        rw [hget_eq]; exact h1
      have hmod_0 : (pre.length + 1) % (l.filterMap f).length = 0 := by
        rw [hfm_split, hsuf_nil]; simp
      rw [hmod_0, list_getD_eq_getElem _ _ _ (by rw [hfm_split]; simp)]
      wr_set r := (i + k + 1) % l.length
      have hr_eq : r = i + k + 1 - l.length := by
        dsimp [r]; rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
      by_cases hri : r < i
      · have hpre_none : ∀ m (hm : m < r), f ((l.take i)[m]'(by simp; wr_omega)) = none := fun m hm => by
          have hj : l.length - i - 1 + m < k := by wr_omega
          have h1 := hnot_between (l.length - i - 1 + m) hj
          have hget_eq : (l.take i)[m]'(by simp; wr_omega) =
              l[(i + (l.length - i - 1 + m) + 1) % l.length]'(Nat.mod_lt _ hLpos) := by
            rw [List.getElem_take]; congr 1
            rw [show i + (l.length - i - 1 + m) + 1 = m + l.length by wr_omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
          rw [hget_eq]; exact h1
        have hpre_r : f ((l.take i)[r]'(by simp; wr_omega)) = some c' := by
          have h1 : d' = (l.take i)[r]'(by simp; wr_omega) := by simp [d', r, List.getElem_take]
          exact h1 ▸ hfc'
        have hpre_head : ∃ pre', pre = c' :: pre' := by
          have hsub : l.take i = (l.take i).take r ++ [(l.take i)[r]'(by simp; wr_omega)] ++
              (l.take i).drop (r + 1) := by
            have h1 := (List.take_append_drop r (l.take i)).symm
            have h2 := List.drop_eq_getElem_cons (show r < (l.take i).length by simp; wr_omega)
            rw [h2] at h1; rw [List.append_assoc]; exact h1
          have htk_nil : ((l.take i).take r).filterMap f = [] := by
            apply List.filterMap_eq_nil_iff.mpr
            intro x hx
            obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
            have hmr : m < r := by simp at hm; wr_omega
            simpa [List.getElem_take] using hpre_none m hmr
          refine ⟨((l.take i).drop (r + 1)).filterMap f, ?_⟩
          dsimp [pre]; conv_lhs => rw [hsub]
          rw [List.filterMap_append, List.filterMap_append, htk_nil, List.filterMap_cons,
            List.filterMap_nil, hpre_r]
          rfl
        obtain ⟨pre', hpre'⟩ := hpre_head
        simp [hfm_split, hpre']
      · have hr_eq_i : r = i := by wr_omega
        have hpre_nil : pre = [] := by
          apply List.filterMap_eq_nil_iff.mpr
          intro x hx
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
          have hmi : m < i := by simp at hm; wr_omega
          have hj : l.length - i - 1 + m < k := by wr_omega
          have h1 := hnot_between (l.length - i - 1 + m) hj
          have hget_eq : (l.take i)[m]'hm =
              l[(i + (l.length - i - 1 + m) + 1) % l.length]'(Nat.mod_lt _ hLpos) := by
            rw [List.getElem_take]; congr 1
            rw [show i + (l.length - i - 1 + m) + 1 = m + l.length by wr_omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
          rw [hget_eq]; exact h1
        have hcc' : c = c' := by
          have hdeq : d' = l[i]'hi := by dsimp [d']; congr 1
          have hfc'' : f (l[i]'hi) = some c' := hdeq ▸ hfc'
          exact Option.some.inj (hfd.symm.trans hfc'')
        simp [hfm_split, hpre_nil, hcc']

private theorem prevInList_filterMap_of_first_kept {l : List ℕ} (hl : l.Nodup)
    {f : ℕ → Option ℕ} (hf_inj : ∀ a b c, f a = some c → f b = some c → a = b)
    {d : ℕ} (hd : d ∈ l) {c : ℕ} (hfd : f d = some c) :
    ∃ (k : ℕ) (d' : ℕ) (c' : ℕ),
      (∀ i < k, f ((prevInList l)^[i + 1] d) = none) ∧
      (prevInList l)^[k + 1] d = d' ∧
      f d' = some c' ∧
      prevInList (l.filterMap f) c = c' := by
  classical
  have hnd_fm : (l.filterMap f).Nodup := by
    clear hd hfd
    induction l with
    | nil => simp
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
      simp only [List.filterMap_cons]
      cases hfa : f a with
      | none => exact ih ht
      | some ca =>
        refine List.nodup_cons.mpr ⟨?_, ih ht⟩
        intro hmem
        obtain ⟨b, hbt, hfb⟩ := List.mem_filterMap.mp hmem
        exact ha ((hf_inj a b ca hfa hfb) ▸ hbt)
  have hc_mem : c ∈ l.filterMap f := List.mem_filterMap.mpr ⟨d, hd, hfd⟩
  wr_set c' := prevInList (l.filterMap f) c
  have hc'_mem : c' ∈ l.filterMap f := prevInList_mem hc_mem
  obtain ⟨d', hd'_mem, hfd'⟩ := List.mem_filterMap.mp hc'_mem
  obtain ⟨k, d'', c'', hnone, hiter, hfd'', hnext⟩ :=
    nextInList_filterMap_of_first_kept hl hf_inj hd'_mem hfd'
  have hc''_eq : c'' = c := by
    rw [← hnext]; exact nextInList_prevInList hnd_fm hc_mem
  have hd''_eq : d'' = d := hf_inj d'' d c (hc''_eq ▸ hfd'') hfd
  rw [hd''_eq] at hiter
  have hmem_iter : ∀ m y, y ∈ l → (nextInList l)^[m] y ∈ l := by
    intro m; induction m with
    | zero => intro y hy; exact hy
    | succ m ihm => intro y hy; rw [Function.iterate_succ_apply']; exact nextInList_mem (ihm y hy)
  have hprev_cancel : ∀ n x, x ∈ l → (prevInList l)^[n] ((nextInList l)^[n] x) = x := by
    intro n
    induction n with
    | zero => intro x _; rfl
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      rw [ih (nextInList l x) (nextInList_mem hx), prevInList_nextInList hl hx]
  have hprev_shift : ∀ j ≤ k + 1,
      (prevInList l)^[j] d = (nextInList l)^[k + 1 - j] d' := by
    intro j hj
    have hsplit : (nextInList l)^[k + 1] d' = (nextInList l)^[j] ((nextInList l)^[k + 1 - j] d') := by
      rw [← Function.iterate_add_apply, show j + (k + 1 - j) = k + 1 by wr_omega]
    rw [← hiter, hsplit, hprev_cancel j _ (hmem_iter _ _ hd'_mem)]
  refine ⟨k, d', c', ?_, ?_, hfd', rfl⟩
  · intro i hi
    rw [hprev_shift (i + 1) (by wr_omega)]
    have hsub : k + 1 - (i + 1) = (k - 1 - i) + 1 := by wr_omega
    rw [hsub]
    exact hnone (k - 1 - i) (by wr_omega)
  · simpa using hprev_shift (k + 1) (le_refl _)

namespace PosRot

public section

/-- Underlying simple graph of `P` on `Fin P.n`. -/
@[expose] def adj (P : PosRot) : SimpleGraph (Fin P.n) where
  Adj u v := u ≠ v ∧ ∃ e < P.m,
    ((P.ends.getD e (0, 0)).1 = u.1 ∧ (P.ends.getD e (0, 0)).2 = v.1) ∨
    ((P.ends.getD e (0, 0)).1 = v.1 ∧ (P.ends.getD e (0, 0)).2 = u.1)
  symm := ⟨fun _ _ ⟨hne, e, he, h⟩ => ⟨hne.symm, e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Restricting a sphere `PosRot` to a nonempty connected subset of vertices and edges via
`filterEdges` yields a valid sphere `PosRot`, preserving every face whose edges are all kept. -/
theorem filterEdges_sphere {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed)
    (hχ : P.toMap.eulerChar = 2)
    {n' : ℕ} {vOld vNew : ℕ → ℕ} {kept : List ℕ} {eIdx : ℕ → Option ℕ}
    (hkept_ne : 0 < kept.length)
    (hkept_lt : ∀ e ∈ kept, e < P.m)
    (heIdx_some : ∀ e j, eIdx e = some j ↔ ∃ hj : j < kept.length, kept[j]'hj = e)
    (hvOld_lt : ∀ u' < n', vOld u' < P.n)
    (hvNew_vOld : ∀ u' < n', vNew (vOld u') = u')
    (hv_kept_ends : ∀ e ∈ kept,
      ∃ u' < n', ∃ v' < n',
        (P.ends.getD e (0, 0)).1 = vOld u' ∧ (P.ends.getD e (0, 0)).2 = vOld v')
    (hdeg_pos : ∀ u' < n', ∃ e ∈ kept,
      (P.ends.getD e (0, 0)).1 = vOld u' ∨ (P.ends.getD e (0, 0)).2 = vOld u')
    (hconn : (P.filterEdges n' vOld vNew kept eIdx).adj.Connected) :
    let P' := P.filterEdges n' vOld vNew kept eIdx
    P'.IsValid ∧ P'.toMap.IsClosed ∧ P'.toMap.eulerChar = 2 ∧
    (∀ (j : ℕ) (hj : j < kept.length) (b s : ℕ) (hb : b < 2) (hs : s < 2),
      let z_old : Fin P.toMap.F := ⟨4 * kept[j]'hj + 2 * b + s, by
        have := hkept_lt _ (List.getElem_mem hj); dsimp [toMap]; wr_omega⟩
      let z_new : Fin P'.toMap.F := ⟨4 * j + 2 * b + s, by dsimp [P', filterEdges, toMap]; wr_omega⟩
      (∀ w : Fin P.toMap.F, P.toMap.SameFace z_old w → (eIdx (w.1 / 4)).isSome) →
      P'.toMap.faceLength z_new = P.toMap.faceLength z_old ∧
      ∀ k : ℕ,
        let wk := P.toMap.faceStep^[k] z_old
        let wk' := P'.toMap.faceStep^[k] z_new
        vOld (P'.origin (wk'.1 / 2)) = P.origin (wk.1 / 2)) := by
  intro P'
  have heIdx_get : ∀ j (hj : j < kept.length), eIdx (kept[j]'hj) = some j := fun j hj =>
    (heIdx_some _ _).mpr ⟨hj, rfl⟩
  let fDart : ℕ → Option ℕ := fun d =>
    match eIdx (d / 2) with | some j => some (2 * j + d % 2) | none => none
  have hfDart_inj : ∀ d₁ d₂ c, fDart d₁ = some c → fDart d₂ = some c → d₁ = d₂ := by
    intro d₁ d₂ c h1 h2
    dsimp [fDart] at h1 h2
    cases he1 : eIdx (d₁ / 2) with
    | none => simp [he1] at h1
    | some j1 =>
      cases he2 : eIdx (d₂ / 2) with
      | none => simp [he2] at h2
      | some j2 =>
        simp [he1] at h1; simp [he2] at h2
        have hj : j1 = j2 := by wr_omega
        have hmod : d₁ % 2 = d₂ % 2 := by wr_omega
        subst hj
        obtain ⟨_, hke1⟩ := (heIdx_some _ _).mp he1
        obtain ⟨_, hke2⟩ := (heIdx_some _ _).mp he2
        have hdiv : d₁ / 2 = d₂ / 2 := hke1.symm.trans hke2
        wr_omega
  have horig_new : ∀ j (hj : j < kept.length) (b : ℕ) (hb : b < 2),
      P'.origin (2 * j + b) = vNew (P.origin (2 * kept[j]'hj + b)) := by
    intro j hj b hb
    have hlt : j < P'.ends.length := by simp [P', filterEdges, hj]
    have hdiv : (2 * j + b) / 2 = j := by wr_omega
    have hdiv2 : (2 * kept[j]'hj + b) / 2 = kept[j]'hj := by wr_omega
    have hmod : (2 * j + b) % 2 = b := by wr_omega
    have hmod2 : (2 * kept[j]'hj + b) % 2 = b := by wr_omega
    unfold origin
    rw [hdiv, hdiv2, hmod, hmod2, list_getD_eq_getElem _ _ _ hlt]
    simp only [P', filterEdges, List.getElem_map]
    split_ifs <;> rfl
  have hrot_get : ∀ u' < n', P'.rot.getD u' [] = (P.rot.getD (vOld u') []).filterMap fDart := by
    intro u' hu'
    have hlt : u' < P'.rot.length := by simp [P', filterEdges, hu']
    rw [list_getD_eq_getElem _ _ _ hlt]
    simp [P', filterEdges, fDart]
  have hP'_valid : P'.IsValid := by
    have hrot_mem_iff : ∀ u' < n', ∀ c,
        c ∈ P'.rot.getD u' [] ↔ c < 2 * kept.length ∧ P'.origin c = u' := by
      intro u' hu' c
      rw [hrot_get u' hu', List.mem_filterMap]
      constructor
      · rintro ⟨d, hd_mem, hfc⟩
        have hd_org : P.origin d = vOld u' := (hP.rot_mem _ (hvOld_lt u' hu') d hd_mem).2
        dsimp [fDart] at hfc
        cases he : eIdx (d / 2) with
        | none => simp [he] at hfc
        | some j =>
          simp [he] at hfc; subst hfc
          obtain ⟨hj, hke⟩ := (heIdx_some _ _).mp he
          have hd_eq : d = 2 * kept[j]'hj + d % 2 := by wr_omega
          refine ⟨by wr_omega, ?_⟩
          rw [horig_new j hj (d % 2) (Nat.mod_lt _ (by decide)), ← hd_eq, hd_org, hvNew_vOld u' hu']
      · rintro ⟨hc_lt, hc_org⟩
        wr_set j := c / 2
        wr_set b := c % 2
        have hj : j < kept.length := by wr_omega
        have hb : b < 2 := by wr_omega
        wr_set d := 2 * kept[j]'hj + b
        have hd_lt : d < 2 * P.m := by have := hkept_lt _ (List.getElem_mem hj); wr_omega
        obtain ⟨u0, hu0, v0, hv0, h1, h2⟩ := hv_kept_ends (kept[j]'hj) (List.getElem_mem hj)
        have hd_org_vOld : P.origin d = vOld u' := by
          have hc_eq : c = 2 * j + b := by wr_omega
          rw [hc_eq, horig_new j hj b hb] at hc_org
          have hor_d : P.origin d = vOld (if b = 0 then u0 else v0) := by
            unfold origin; dsimp [d]
            have hdiv : (2 * kept[j]'hj + b) / 2 = kept[j]'hj := by wr_omega
            have hmod : (2 * kept[j]'hj + b) % 2 = b := by wr_omega
            rw [hdiv, hmod]; split_ifs <;> assumption
          rw [hor_d] at hc_org ⊢
          have hlt_if : (if b = 0 then u0 else v0) < n' := by split_ifs <;> assumption
          rw [hvNew_vOld _ hlt_if] at hc_org
          rw [hc_org]
        refine ⟨d, (P.mem_rot_iff hP (hvOld_lt u' hu')).mpr ⟨hd_lt, hd_org_vOld⟩, ?_⟩
        dsimp [fDart, d]
        have hdiv : (2 * kept[j]'hj + b) / 2 = kept[j]'hj := by wr_omega
        have hmod : (2 * kept[j]'hj + b) % 2 = b := by wr_omega
        rw [hdiv, heIdx_get j hj, hmod]; simp [j, b]; wr_omega
    have hflat_nd : P'.rot.flatten.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨?_, ?_⟩
      · intro l hl
        obtain ⟨u', hu', rfl⟩ := List.getElem_of_mem hl
        have hu'n : u' < n' := by simpa [P', filterEdges] using hu'
        rw [← list_getD_eq_getElem _ _ _ hu', hrot_get u' hu'n]
        have hnd := P.rot_nodup hP (hvOld_lt u' hu'n)
        clear * - hnd hfDart_inj
        generalize P.rot.getD (vOld u') [] = ls at hnd
        induction ls with
        | nil => simp
        | cons a t ih =>
          obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
          simp only [List.filterMap_cons]
          cases hfa : fDart a with
          | none => exact ih ht
          | some ca =>
            refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih ht⟩
            obtain ⟨b, hbt, hfb⟩ := List.mem_filterMap.mp hmem
            exact ha ((hfDart_inj a b ca hfa hfb) ▸ hbt)
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hin : i < n' := by simpa [P', filterEdges] using hi
        have hjn : j < n' := by simpa [P', filterEdges] using hj
        intro c hci hcj
        rw [← list_getD_eq_getElem _ _ _ hi, hrot_mem_iff i hin] at hci
        rw [← list_getD_eq_getElem _ _ _ hj, hrot_mem_iff j hjn] at hcj
        wr_omega
    have hflat_perm : P'.rot.flatten.Perm (List.range (2 * P'.m)) := by
      refine (List.perm_ext_iff_of_nodup hflat_nd List.nodup_range).mpr fun c => ?_
      rw [List.mem_flatten, List.mem_range]
      constructor
      · rintro ⟨l, hl, hcl⟩
        obtain ⟨u', hu', rfl⟩ := List.getElem_of_mem hl
        have hu'n : u' < n' := by simpa [P', filterEdges] using hu'
        rw [← list_getD_eq_getElem _ _ _ hu', hrot_mem_iff u' hu'n] at hcl
        exact hcl.1
      · intro hc
        have hcj : c / 2 < kept.length := by dsimp [P', filterEdges] at hc; wr_omega
        obtain ⟨u0, hu0, v0, hv0, h1, h2⟩ := hv_kept_ends (kept[c / 2]'hcj) (List.getElem_mem hcj)
        have horg_lt : P'.origin c < n' := by
          have hc_eq : c = 2 * (c / 2) + c % 2 := by wr_omega
          rw [hc_eq, horig_new (c / 2) hcj (c % 2) (Nat.mod_lt _ (by decide))]
          unfold origin
          have hdiv : (2 * kept[c / 2]'hcj + c % 2) / 2 = kept[c / 2]'hcj := by wr_omega
          have hmod : (2 * kept[c / 2]'hcj + c % 2) % 2 = c % 2 := by wr_omega
          rw [hdiv, hmod]
          split_ifs
          · rw [h1, hvNew_vOld u0 hu0]; exact hu0
          · rw [h2, hvNew_vOld v0 hv0]; exact hv0
        have hlt_rot : P'.origin c < P'.rot.length := by simpa [P', filterEdges] using horg_lt
        refine ⟨P'.rot[P'.origin c]'hlt_rot, List.getElem_mem hlt_rot, ?_⟩
        rw [← list_getD_eq_getElem _ _ _ hlt_rot, hrot_mem_iff _ horg_lt]
        exact ⟨hc, rfl⟩
    refine ⟨hkept_ne, by simp [P', filterEdges], by simp [P', filterEdges], ?_, ?_, ?_, hflat_perm⟩
    · intro p hp
      simp only [P', filterEdges, List.mem_map] at hp
      obtain ⟨e, he, rfl⟩ := hp
      obtain ⟨u0, hu0, v0, hv0, h1, h2⟩ := hv_kept_ends e he
      rw [h1, h2, hvNew_vOld u0 hu0, hvNew_vOld v0 hv0]
      exact ⟨hu0, hv0⟩
    · intro u' hu'
      obtain ⟨e, he, hinc⟩ := hdeg_pos u' hu'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      rcases hinc with h1 | h2
      · have hmem : 2 * j ∈ P'.rot.getD u' [] := by
          rw [hrot_mem_iff u' hu']
          refine ⟨by wr_omega, ?_⟩
          have h0 := horig_new j hj 0 (by decide)
          simp only [Nat.add_zero] at h0; rw [h0]
          unfold origin
          have hdiv : (2 * kept[j]'hj) / 2 = kept[j]'hj := by wr_omega
          have hmod : (2 * kept[j]'hj) % 2 = 0 := by wr_omega
          rw [hdiv, hmod, h1]; simp only [↓reduceIte]; exact hvNew_vOld u' hu'
        exact List.length_pos_of_mem hmem
      · have hmem : 2 * j + 1 ∈ P'.rot.getD u' [] := by
          rw [hrot_mem_iff u' hu']
          refine ⟨by wr_omega, ?_⟩
          rw [horig_new j hj 1 (by decide)]
          unfold origin
          have hdiv : (2 * kept[j]'hj + 1) / 2 = kept[j]'hj := by wr_omega
          have hmod : (2 * kept[j]'hj + 1) % 2 = 1 := by wr_omega
          rw [hdiv, hmod, h2]; simp only [Nat.one_ne_zero, ↓reduceIte]; exact hvNew_vOld u' hu'
        exact List.length_pos_of_mem hmem
    · intro u' hu' c hc
      exact (hrot_mem_iff u' hu' c).mp hc
  let M : NodeMap := P.toNodeMap (fun v => some v)
  have hM : M.IsValid := P.toNodeMap_isValid hP hCl (fun _ _ _ _ _ h1 h2 => Option.some.inj (h1.trans h2.symm))
  let keep : Fin M.F → Prop := fun z => (eIdx (z.1 / 4)).isSome
  have hkeep_se : ∀ a b, M.SameEdge a b → (keep a ↔ keep b) := fun a b hab => by
    have hdiv := P.sameEdge_toMap_iff.mp hab
    simp [keep, hdiv]
  have hkeep_ne : ∃ z : Fin M.F, keep z := by
    have h0 := hkept_lt _ (List.getElem_mem hkept_ne)
    refine ⟨⟨4 * kept[0]'hkept_ne, by dsimp [M, toNodeMap, toMap]; wr_omega⟩, ?_⟩
    dsimp [keep]; rw [show (4 * kept[0]'hkept_ne) / 4 = kept[0]'hkept_ne by wr_omega, heIdx_get 0 hkept_ne]; rfl
  -- Derive `hkept_conn` from `hconn : P'.adj.Connected`
  have hkept_conn : ∀ a b : Fin M.F, keep a → keep b →
      ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
    have flagOfVert : ∀ u' : Fin P'.n, ∃ z : Fin M.F, P.origin (z.1 / 2) = vOld u'.1 := by
      intro u'
      have hu' : u'.1 < n' := u'.2
      obtain ⟨e, he, hinc⟩ := hdeg_pos u'.1 hu'
      have helt := hkept_lt e he
      rcases hinc with h1 | h2
      · refine ⟨⟨4 * e, by dsimp [M, toNodeMap, toMap]; wr_omega⟩, ?_⟩
        unfold origin; dsimp only
        rw [show (4 * e) / 2 / 2 = e by wr_omega, show (4 * e) / 2 % 2 = 0 by wr_omega]
        simp only [↓reduceIte]; exact h1
      · refine ⟨⟨4 * e + 2, by dsimp [M, toNodeMap, toMap]; wr_omega⟩, ?_⟩
        unfold origin; dsimp only
        rw [show (4 * e + 2) / 2 / 2 = e by wr_omega, show (4 * e + 2) / 2 % 2 = 1 by wr_omega]
        simp only [Nat.one_ne_zero, ↓reduceIte]; exact h2
    have vertOfKeep : ∀ z : Fin M.F, keep z → ∃ u' : Fin P'.n, P.origin (z.1 / 2) = vOld u'.1 := by
      intro z hz
      wr_set j := (eIdx (z.1 / 4)).get hz
      obtain ⟨hj, hke⟩ := (heIdx_some _ _).mp (Option.some_get hz).symm
      obtain ⟨u0, hu0, v0, hv0, h1, h2⟩ := hv_kept_ends (z.1 / 4) (hke ▸ List.getElem_mem hj)
      have hdiv : z.1 / 2 / 2 = z.1 / 4 := by wr_omega
      rcases Nat.mod_two_eq_zero_or_one (z.1 / 2) with hm | hm
      · exact ⟨⟨u0, hu0⟩, by unfold origin; rw [hdiv, hm]; simp only [↓reduceIte]; exact h1⟩
      · exact ⟨⟨v0, hv0⟩, by unfold origin; rw [hdiv, hm]; simp only [Nat.one_ne_zero, ↓reduceIte]; exact h2⟩
    have lift_edge : ∀ (u' v' : Fin P'.n) (za zb : Fin M.F),
        P.origin (za.1 / 2) = vOld u'.1 → P.origin (zb.1 / 2) = vOld v'.1 →
        P'.adj.Adj u' v' →
        M.toMap.graph.Adj (Quot.mk M.vStep za) (Quot.mk M.vStep zb) ∧
        ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = Quot.mk M.vStep za ∧ Quot.mk M.vStep (M.t0 z) = Quot.mk M.vStep zb) ∨
           (Quot.mk M.vStep z = Quot.mk M.vStep zb ∧ Quot.mk M.vStep (M.t0 z) = Quot.mk M.vStep za)) := by
      intro u' v' za zb hza hzb ⟨hne, j, hj_lt, hj_ends⟩
      have hj : j < kept.length := hj_lt
      wr_set e := kept[j]'hj
      have he_lt : e < P.m := hkept_lt e (List.getElem_mem hj)
      obtain ⟨u0, hu0, v0, hv0, h1, h2⟩ := hv_kept_ends e (List.getElem_mem hj)
      have hpe : P'.ends.getD j (0, 0) = (u0, v0) := by
        dsimp only [P', filterEdges]
        rw [list_getD_eq_getElem _ _ _ (by simp [hj]), List.getElem_map]
        change (vNew (P.ends.getD e (0, 0)).1, vNew (P.ends.getD e (0, 0)).2) = (u0, v0)
        rw [h1, h2, hvNew_vOld u0 hu0, hvNew_vOld v0 hv0]
      rw [hpe] at hj_ends
      let z0 : Fin M.F := ⟨4 * e, by dsimp [M, toNodeMap, toMap]; wr_omega⟩
      have hz0_keep : keep z0 := by
        dsimp [keep, z0]; rw [show (4 * e) / 4 = e by wr_omega, heIdx_get j hj]; rfl
      have hz0_org : P.origin (z0.1 / 2) = vOld u0 := by
        unfold origin; dsimp only [z0]
        rw [show (4 * e) / 2 / 2 = e by wr_omega, show (4 * e) / 2 % 2 = 0 by wr_omega]
        simpa using h1
      have htz0_org : P.origin ((M.t0 z0).1 / 2) = vOld v0 := by
        have ht0_eq : M.t0 z0 = ⟨4 * e + 3, by dsimp [M, toNodeMap, toMap]; wr_omega⟩ := by
          ext; dsimp [M, toNodeMap, toMap, z0, twin]
          have h1 : (4 * e) / 2 % 2 = 0 := by wr_omega
          simp only [h1, ↓reduceIte]; wr_omega
        rw [ht0_eq]; unfold origin; dsimp only
        rw [show (4 * e + 3) / 2 / 2 = e by wr_omega, show (4 * e + 3) / 2 % 2 = 1 by wr_omega]
        simpa using h2
      have hne_q : Quot.mk M.vStep za ≠ Quot.mk M.vStep zb := fun h => by
        have horg := (P.sameVertex_toMap_iff hP).mp h
        rw [hza, hzb] at horg
        exact hne (Fin.ext (by rw [← hvNew_vOld u'.1 u'.2, ← hvNew_vOld v'.1 v'.2, horg]))
      rcases hj_ends with ⟨hu_eq, hv_eq⟩ | ⟨hv_eq, hu_eq⟩
      · dsimp only at hu_eq hv_eq
        have hq1 : Quot.mk M.vStep z0 = Quot.mk M.vStep za :=
          (P.sameVertex_toMap_iff hP).mpr (hz0_org.trans (by rw [hza, hu_eq]))
        have hq2 : Quot.mk M.vStep (M.t0 z0) = Quot.mk M.vStep zb :=
          (P.sameVertex_toMap_iff hP).mpr (htz0_org.trans (by rw [hzb, hv_eq]))
        exact ⟨⟨hne_q, z0, Or.inl ⟨hq1, hq2⟩⟩, z0, hz0_keep, Or.inl ⟨hq1, hq2⟩⟩
      · dsimp only at hu_eq hv_eq
        have hq1 : Quot.mk M.vStep z0 = Quot.mk M.vStep zb :=
          (P.sameVertex_toMap_iff hP).mpr (hz0_org.trans (by rw [hzb, hv_eq]))
        have hq2 : Quot.mk M.vStep (M.t0 z0) = Quot.mk M.vStep za :=
          (P.sameVertex_toMap_iff hP).mpr (htz0_org.trans (by rw [hza, hu_eq]))
        exact ⟨⟨hne_q, z0, Or.inr ⟨hq1, hq2⟩⟩, z0, hz0_keep, Or.inr ⟨hq1, hq2⟩⟩
    intro a b ha hb
    obtain ⟨ua, hua⟩ := vertOfKeep a ha
    obtain ⟨ub, hub⟩ := vertOfKeep b hb
    obtain ⟨w'⟩ := hconn ua ub
    have lift_walk : ∀ {u' v' : Fin P'.n} (p : P'.adj.Walk u' v') (za zb : Fin M.F),
        P.origin (za.1 / 2) = vOld u'.1 → P.origin (zb.1 / 2) = vOld v'.1 →
        ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep za) (Quot.mk M.vStep zb),
          ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
            ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
             (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
      intro u' v' p
      induction p with
      | nil =>
        intro za zb hza hzb
        have hq : Quot.mk M.vStep za = Quot.mk M.vStep zb :=
          (P.sameVertex_toMap_iff hP).mpr (hza.trans hzb.symm)
        rw [hq]
        exact ⟨.nil, fun _ _ h => by simp at h⟩
      | @cons u' m' v' hadj rest ih =>
        intro za zb hza hzb
        obtain ⟨zm, hzm⟩ := flagOfVert m'
        obtain ⟨hadj_M, z_e, hz_keep, hz_ends⟩ := lift_edge u' m' za zm hza hzm hadj
        obtain ⟨w_rest, hw_rest⟩ := ih zm zb hzm hzb
        refine ⟨.cons hadj_M w_rest, fun x y hxy => ?_⟩
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hxy
        rcases hxy with hhead | htail
        · rcases Sym2.eq_iff.mp hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨z_e, hz_keep, hz_ends⟩
          · exact ⟨z_e, hz_keep, hz_ends.symm⟩
        · exact hw_rest x y htail
    exact lift_walk w' a b hua hub
  obtain ⟨M', e_peel, hM'_valid, hM'_χ, _, hM'_t0, hM'_t2, _, _, hM'_face, hM'_t1⟩ :=
    M.peelToConnectedSubgraph_rot hM hχ hkeep_se hkeep_ne hkept_conn
  let toOld : Fin P'.toMap.F → {z : Fin M.F // keep z} := fun z =>
    let j := z.1 / 4
    let r := z.1 % 4
    have hj : j < kept.length := by have := z.2; dsimp [P', filterEdges, toMap] at this; wr_omega
    let e := kept[j]'hj
    have he : e < P.m := hkept_lt e (List.getElem_mem hj)
    ⟨⟨4 * e + r, by dsimp [M, toNodeMap, toMap]; wr_omega⟩, by
      dsimp [keep]; rw [show (4 * e + r) / 4 = e by wr_omega, heIdx_get j hj]; rfl⟩
  let fromOld : {z : Fin M.F // keep z} → Fin P'.toMap.F := fun z =>
    let j := (eIdx (z.1.1 / 4)).get z.2
    have hj : j < kept.length := ((heIdx_some _ _).mp (Option.some_get z.2).symm).1
    ⟨4 * j + z.1.1 % 4, by dsimp [P', filterEdges, toMap]; wr_omega⟩
  let eqv_sub : Fin P'.toMap.F ≃ {z : Fin M.F // keep z} :=
    { toFun := toOld
      invFun := fromOld
      left_inv := fun z => by
        ext; dsimp [toOld, fromOld]
        have hj : z.1 / 4 < kept.length := by have := z.2; dsimp [P', filterEdges, toMap] at this; wr_omega
        have hdiv : (4 * kept[z.1 / 4]'hj + z.1 % 4) / 4 = kept[z.1 / 4]'hj := by wr_omega
        have hmod : (4 * kept[z.1 / 4]'hj + z.1 % 4) % 4 = z.1 % 4 := by wr_omega
        simp only [hdiv, hmod]
        have hget : (eIdx (kept[z.1 / 4]'hj)).get (by rw [heIdx_get]; rfl) = z.1 / 4 := by
          have hEq : eIdx (kept[z.1 / 4]'hj) = some (z.1 / 4) := heIdx_get (z.1 / 4) hj
          exact Option.some.inj ((Option.some_get _).trans hEq)
        rw [hget]; wr_omega
      right_inv := fun z => by
        apply Subtype.ext; ext
        change 4 * kept[(4 * ((eIdx (z.1.1 / 4)).get z.2) + z.1.1 % 4) / 4]'(by
          have := ((heIdx_some _ _).mp (Option.some_get z.2).symm).1; wr_omega) +
          (4 * ((eIdx (z.1.1 / 4)).get z.2) + z.1.1 % 4) % 4 = z.1.1
        wr_set j := (eIdx (z.1.1 / 4)).get z.2
        obtain ⟨hj, hke⟩ := (heIdx_some _ _).mp (Option.some_get z.2).symm
        have hdiv : (4 * j + z.1.1 % 4) / 4 = j := by wr_omega
        have hmod : (4 * j + z.1.1 % 4) % 4 = z.1.1 % 4 := by wr_omega
        have hget : kept[(4 * j + z.1.1 % 4) / 4]'(by wr_omega) = z.1.1 / 4 := by
          trans kept[j]'hj
          · congr 1
          · exact hke
        rw [hget, hmod]; wr_omega }
  let eqv : Fin P'.toMap.F ≃ Fin M'.toMap.F := eqv_sub.trans e_peel
  have ht1t2_even : ∀ (k d : ℕ) (hd : d < 2 * P.m),
      ((M.t1 ∘ M.t2)^[k] (M.t1 ⟨2 * d, by dsimp [M, toNodeMap, toMap]; wr_omega⟩)).1 =
        2 * (prevInList (P.rot.getD (P.origin d) []))^[k + 1] d + 1 := by
    intro k d hd
    have hstep_prev : ∀ m,
        ∃ hlt : (prevInList (P.rot.getD (P.origin d) []))^[m] d < 2 * P.m,
        ∃ hor : P.origin ((prevInList (P.rot.getD (P.origin d) []))^[m] d) = P.origin d,
        ((M.t1 ∘ M.t2)^[m] (M.t1 ⟨2 * d, by dsimp [M, toNodeMap, toMap]; wr_omega⟩)).1 =
          2 * (prevInList (P.rot.getD (P.origin d) []))^[m + 1] d + 1 := by
      intro m
      induction m with
      | zero =>
        refine ⟨hd, rfl, ?_⟩
        change (P.toMap.t1 ⟨2 * d, _⟩).1 = _
        rw [P.toMap_t1_even hP d hd]; rfl
      | succ m ih =>
        obtain ⟨hlt_m, hor_m, heq_m⟩ := ih
        have hmem_m : (prevInList (P.rot.getD (P.origin d) []))^[m] d ∈ P.rot.getD (P.origin d) [] :=
          (P.mem_rot_iff hP (P.origin_lt hP hd)).mpr ⟨hlt_m, hor_m⟩
        have hnext_mem : (prevInList (P.rot.getD (P.origin d) []))^[m + 1] d ∈ P.rot.getD (P.origin d) [] := by
          rw [Function.iterate_succ_apply']; exact prevInList_mem hmem_m
        have ⟨hlt1, hor1⟩ := (P.mem_rot_iff hP (P.origin_lt hP hd)).mp hnext_mem
        refine ⟨hlt1, hor1, ?_⟩
        rw [Function.iterate_succ_apply']
        wr_set z_m : Fin P.toMap.F := (M.t1 ∘ M.t2)^[m] (M.t1 ⟨2 * d, by dsimp [M, toNodeMap, toMap]; wr_omega⟩)
        have hz_eq : z_m = ⟨2 * (prevInList (P.rot.getD (P.origin d) []))^[m + 1] d + 1,
            by change 2 * _ + 1 < 4 * P.m; wr_omega⟩ := Fin.ext heq_m
        change (P.toMap.t1 (P.toMap.t2 z_m)).1 = _
        rw [hz_eq, P.toMap_t2_odd _ hlt1, P.toMap_t1_even hP _ hlt1]
        dsimp only; unfold prevDart; rw [hor1]
        exact congrArg (fun t => 2 * t + 1) (Function.iterate_succ_apply' _ (m + 1) d).symm
    exact (hstep_prev k).2.2
  have ht1t2_odd : ∀ (k d : ℕ) (hd : d < 2 * P.m),
      ((M.t1 ∘ M.t2)^[k] (M.t1 ⟨2 * d + 1, by dsimp [M, toNodeMap, toMap]; wr_omega⟩)).1 =
        2 * (nextInList (P.rot.getD (P.origin d) []))^[k + 1] d := by
    intro k d hd
    have hstep_next : ∀ m,
        ∃ hlt : (nextInList (P.rot.getD (P.origin d) []))^[m] d < 2 * P.m,
        ∃ hor : P.origin ((nextInList (P.rot.getD (P.origin d) []))^[m] d) = P.origin d,
        ((M.t1 ∘ M.t2)^[m] (M.t1 ⟨2 * d + 1, by dsimp [M, toNodeMap, toMap]; wr_omega⟩)).1 =
          2 * (nextInList (P.rot.getD (P.origin d) []))^[m + 1] d := by
      intro m
      induction m with
      | zero =>
        refine ⟨hd, rfl, ?_⟩
        change (P.toMap.t1 ⟨2 * d + 1, _⟩).1 = _
        rw [P.toMap_t1_odd hP d hd]; rfl
      | succ m ih =>
        obtain ⟨hlt_m, hor_m, heq_m⟩ := ih
        have hmem_m : (nextInList (P.rot.getD (P.origin d) []))^[m] d ∈ P.rot.getD (P.origin d) [] :=
          (P.mem_rot_iff hP (P.origin_lt hP hd)).mpr ⟨hlt_m, hor_m⟩
        have hnext_mem : (nextInList (P.rot.getD (P.origin d) []))^[m + 1] d ∈ P.rot.getD (P.origin d) [] := by
          rw [Function.iterate_succ_apply']; exact nextInList_mem hmem_m
        have ⟨hlt1, hor1⟩ := (P.mem_rot_iff hP (P.origin_lt hP hd)).mp hnext_mem
        refine ⟨hlt1, hor1, ?_⟩
        rw [Function.iterate_succ_apply']
        wr_set z_m : Fin P.toMap.F := (M.t1 ∘ M.t2)^[m] (M.t1 ⟨2 * d + 1, by dsimp [M, toNodeMap, toMap]; wr_omega⟩)
        have hz_eq : z_m = ⟨2 * (nextInList (P.rot.getD (P.origin d) []))^[m + 1] d,
            by change 2 * _ < 4 * P.m; wr_omega⟩ := Fin.ext heq_m
        change (P.toMap.t1 (P.toMap.t2 z_m)).1 = _
        rw [hz_eq, P.toMap_t2_even _ hlt1, P.toMap_t1_odd hP _ hlt1]
        dsimp only; unfold nextDart; rw [hor1]
        exact congrArg (fun t => 2 * t) (Function.iterate_succ_apply' _ (m + 1) d).symm
    exact (hstep_next k).2.2
  have hmap_t0 : ∀ z : Fin P'.toMap.F, eqv (P'.toMap.t0 z) = M'.toMap.t0 (eqv z) := by
    intro z
    apply e_peel.symm.injective
    simp only [eqv, Equiv.trans_apply, Equiv.symm_apply_apply]
    apply Subtype.ext
    rw [hM'_t0]
    ext
    have hj : z.1 / 4 < kept.length := by have := z.2; dsimp [P', filterEdges, toMap] at this; wr_omega
    have htw_lt : (2 * twin (z.1 / 2) + (1 - z.1 % 2)) / 4 < kept.length := by
      have := twin_div_two (z.1 / 2); wr_omega
    change 4 * kept[(2 * twin (z.1 / 2) + (1 - z.1 % 2)) / 4]'htw_lt +
        (2 * twin (z.1 / 2) + (1 - z.1 % 2)) % 4 =
      2 * twin ((4 * kept[z.1 / 4]'hj + z.1 % 4) / 2) +
        (1 - (4 * kept[z.1 / 4]'hj + z.1 % 4) % 2)
    have hdiv : (2 * twin (z.1 / 2) + (1 - z.1 % 2)) / 4 = z.1 / 4 := by
      have := twin_div_two (z.1 / 2); wr_omega
    have hget : kept[(2 * twin (z.1 / 2) + (1 - z.1 % 2)) / 4]'htw_lt = kept[z.1 / 4]'hj := by
      congr 1
    rw [hget]
    unfold twin
    have hmod : z.1 % 4 = 0 ∨ z.1 % 4 = 1 ∨ z.1 % 4 = 2 ∨ z.1 % 4 = 3 := by wr_omega
    rcases hmod with h | h | h | h
    · have h1 : (z.1 / 2) % 2 = 0 := by wr_omega
      have h2 : (4 * kept[z.1 / 4]'hj + z.1 % 4) / 2 % 2 = 0 := by wr_omega
      simp only [h1, h2, ↓reduceIte]; wr_omega
    · have h1 : (z.1 / 2) % 2 = 0 := by wr_omega
      have h2 : (4 * kept[z.1 / 4]'hj + z.1 % 4) / 2 % 2 = 0 := by wr_omega
      simp only [h1, h2, ↓reduceIte]; wr_omega
    · have h1 : (z.1 / 2) % 2 = 1 := by wr_omega
      have h2 : (4 * kept[z.1 / 4]'hj + z.1 % 4) / 2 % 2 = 1 := by wr_omega
      simp only [h1, h2, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; wr_omega
    · have h1 : (z.1 / 2) % 2 = 1 := by wr_omega
      have h2 : (4 * kept[z.1 / 4]'hj + z.1 % 4) / 2 % 2 = 1 := by wr_omega
      simp only [h1, h2, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; wr_omega
  have hmap_t1 : ∀ z : Fin P'.toMap.F, eqv (P'.toMap.t1 z) = M'.toMap.t1 (eqv z) := by
    intro z
    apply e_peel.symm.injective
    simp only [eqv, Equiv.trans_apply, Equiv.symm_apply_apply]
    apply Subtype.ext
    wr_set j := z.1 / 4
    have hj : j < kept.length := by have := z.2; dsimp [P', filterEdges, toMap] at this; wr_omega
    wr_set c := z.1 / 2
    have hc : c < 2 * P'.m := by have := z.2; dsimp [toMap] at this; wr_omega
    wr_set d := 2 * kept[j]'hj + c % 2
    have hd : d < 2 * P.m := by have := hkept_lt _ (List.getElem_mem hj); wr_omega
    wr_set u' := P'.origin c
    have hu' : u' < n' := P'.origin_lt hP'_valid hc
    have horg_d : P.origin d = vOld u' := by
      obtain ⟨u0, hu0, v0, hv0, h1, h2⟩ := hv_kept_ends (kept[j]'hj) (List.getElem_mem hj)
      have hor_d_eq : P.origin d = vOld (if c % 2 = 0 then u0 else v0) := by
        unfold origin; dsimp [d]
        have hdiv : (2 * kept[j]'hj + c % 2) / 2 = kept[j]'hj := by wr_omega
        have hmod : (2 * kept[j]'hj + c % 2) % 2 = c % 2 := by wr_omega
        rw [hdiv, hmod]; split_ifs <;> assumption
      have hu'_eq : u' = if c % 2 = 0 then u0 else v0 := by
        dsimp [u']
        have hc_eq : c = 2 * j + c % 2 := by wr_omega
        rw [hc_eq, horig_new j hj (c % 2) (Nat.mod_lt _ (by decide)), ← hc_eq]
        change vNew (P.origin d) = _
        rw [hor_d_eq, hvNew_vOld _ (by split_ifs <;> assumption)]
      rw [hor_d_eq, hu'_eq]
    have hfd : fDart d = some c := by
      dsimp only [fDart, d]
      have hdiv : (2 * kept[j]'hj + c % 2) / 2 = kept[j]'hj := by wr_omega
      have hmod : (2 * kept[j]'hj + c % 2) % 2 = c % 2 := by wr_omega
      rw [hdiv, heIdx_get j hj, hmod]; dsimp only; congr 1
      change 2 * (z.1 / 4) + (z.1 / 2) % 2 = z.1 / 2; wr_omega
    have hd_mem : d ∈ P.rot.getD (P.origin d) [] := P.mem_rot_of_lt hP hd
    rcases Nat.mod_two_eq_zero_or_one z.1 with hms | hms
    · obtain ⟨k, d', c', hnone, hiter, hfd', hprev⟩ :=
        prevInList_filterMap_of_first_kept (P.rot_nodup hP (P.origin_lt hP hd)) hfDart_inj hd_mem hfd
      have hprev_eq : P'.prevDart c = c' := by
        unfold prevDart; dsimp [u'] at horg_d ⊢
        rw [hrot_get u' hu', ← horg_d]; exact hprev
      have hz_eq : z = ⟨2 * c, by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      have htoOld_z : (eqv_sub z).1 = ⟨2 * d, by dsimp [M, toNodeMap, toMap]; wr_omega⟩ := by
        ext; dsimp [eqv_sub, toOld, d, c, j]; wr_omega
      have hk_not : ∀ i < k, ¬ keep ((M.t1 ∘ M.t2)^[i] (M.t1 (eqv_sub z).1)) := by
        intro i hi
        rw [htoOld_z]; dsimp [keep]
        have hval := ht1t2_even i d hd
        wr_set x_i := (prevInList (P.rot.getD (P.origin d) []))^[i + 1] d
        have hdiv4 : ((M.t1 ∘ M.t2)^[i] (M.t1 ⟨2 * d, by dsimp [M, toNodeMap, toMap]; wr_omega⟩)).1 / 4 = x_i / 2 := by
          rw [hval]; wr_omega
        rw [hdiv4]
        have hfi : fDart x_i = none := hnone i hi
        dsimp only [fDart] at hfi
        cases he : eIdx (x_i / 2) with
        | none => simp
        | some _ => rw [he] at hfi; cases hfi
      have hk_yes : keep ((M.t1 ∘ M.t2)^[k] (M.t1 (eqv_sub z).1)) := by
        rw [htoOld_z]; dsimp [keep]
        have hval := ht1t2_even k d hd
        rw [hiter] at hval
        have hdiv4 : ((M.t1 ∘ M.t2)^[k] (M.t1 ⟨2 * d, by dsimp [M, toNodeMap, toMap]; wr_omega⟩)).1 / 4 = d' / 2 := by
          rw [hval]; wr_omega
        rw [hdiv4]
        dsimp [fDart] at hfd'
        cases he : eIdx (d' / 2) with
        | none => simp [he] at hfd'
        | some _ => simp
      rw [hM'_t1 (eqv_sub z) k hk_not hk_yes, htoOld_z]
      ext
      rw [ht1t2_even k d hd, hiter, hz_eq, P'.toMap_t1_even hP'_valid c hc]
      have hfin : (⟨2 * P'.prevDart c + 1, by dsimp [toMap]; have := P'.prevDart_lt hP'_valid hc; wr_omega⟩ : Fin P'.toMap.F) =
          ⟨2 * c' + 1, by dsimp [toMap]; rw [← hprev_eq]; have := P'.prevDart_lt hP'_valid hc; wr_omega⟩ :=
        Fin.ext (by dsimp only; rw [hprev_eq])
      rw [hfin]
      dsimp [eqv_sub, toOld, fDart] at hfd' ⊢
      cases he : eIdx (d' / 2) with
      | none => simp [he] at hfd'
      | some j' =>
        simp [he] at hfd'; subst hfd'
        obtain ⟨hj', hke'⟩ := (heIdx_some _ _).mp he
        have hdiv4 : (2 * (2 * j' + d' % 2) + 1) / 4 = j' := by wr_omega
        have hmod4 : (2 * (2 * j' + d' % 2) + 1) % 4 = 2 * (d' % 2) + 1 := by wr_omega
        have hget : kept[(2 * (2 * j' + d' % 2) + 1) / 4]'(by wr_omega) = d' / 2 := by
          trans kept[j']'hj'; · congr 1
          · exact hke'
        change 4 * kept[(2 * (2 * j' + d' % 2) + 1) / 4]'(by wr_omega) + (2 * (2 * j' + d' % 2) + 1) % 4 = 2 * d' + 1
        rw [hget, hmod4]; wr_omega
    · obtain ⟨k, d', c', hnone, hiter, hfd', hnext⟩ :=
        nextInList_filterMap_of_first_kept (P.rot_nodup hP (P.origin_lt hP hd)) hfDart_inj hd_mem hfd
      have hnext_eq : P'.nextDart c = c' := by
        unfold nextDart; dsimp [u'] at horg_d ⊢
        rw [hrot_get u' hu', ← horg_d]; exact hnext
      have hz_eq : z = ⟨2 * c + 1, by dsimp [toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      have htoOld_z : (eqv_sub z).1 = ⟨2 * d + 1, by dsimp [M, toNodeMap, toMap]; wr_omega⟩ := by
        ext; dsimp [eqv_sub, toOld, d, c, j]; wr_omega
      have hk_not : ∀ i < k, ¬ keep ((M.t1 ∘ M.t2)^[i] (M.t1 (eqv_sub z).1)) := by
        intro i hi
        rw [htoOld_z]; dsimp [keep]
        have hval := ht1t2_odd i d hd
        wr_set x_i := (nextInList (P.rot.getD (P.origin d) []))^[i + 1] d
        have hdiv4 : ((M.t1 ∘ M.t2)^[i] (M.t1 ⟨2 * d + 1, by dsimp [M, toNodeMap, toMap]; wr_omega⟩)).1 / 4 = x_i / 2 := by
          rw [hval]; wr_omega
        rw [hdiv4]
        have hfi : fDart x_i = none := hnone i hi
        dsimp only [fDart] at hfi
        cases he : eIdx (x_i / 2) with
        | none => simp
        | some _ => rw [he] at hfi; cases hfi
      have hk_yes : keep ((M.t1 ∘ M.t2)^[k] (M.t1 (eqv_sub z).1)) := by
        rw [htoOld_z]; dsimp [keep]
        have hval := ht1t2_odd k d hd
        rw [hiter] at hval
        have hdiv4 : ((M.t1 ∘ M.t2)^[k] (M.t1 ⟨2 * d + 1, by dsimp [M, toNodeMap, toMap]; wr_omega⟩)).1 / 4 = d' / 2 := by
          rw [hval]; wr_omega
        rw [hdiv4]
        dsimp [fDart] at hfd'
        cases he : eIdx (d' / 2) with
        | none => simp [he] at hfd'
        | some _ => simp
      rw [hM'_t1 (eqv_sub z) k hk_not hk_yes, htoOld_z]
      ext
      rw [ht1t2_odd k d hd, hiter, hz_eq, P'.toMap_t1_odd hP'_valid c hc]
      have hfin : (⟨2 * P'.nextDart c, by dsimp [toMap]; have := P'.nextDart_lt hP'_valid hc; wr_omega⟩ : Fin P'.toMap.F) =
          ⟨2 * c', by dsimp [toMap]; rw [← hnext_eq]; have := P'.nextDart_lt hP'_valid hc; wr_omega⟩ :=
        Fin.ext (by dsimp only; rw [hnext_eq])
      rw [hfin]
      dsimp [eqv_sub, toOld, fDart] at hfd' ⊢
      cases he : eIdx (d' / 2) with
      | none => simp [he] at hfd'
      | some j' =>
        simp [he] at hfd'; subst hfd'
        obtain ⟨hj', hke'⟩ := (heIdx_some _ _).mp he
        have hdiv4 : (2 * (2 * j' + d' % 2)) / 4 = j' := by wr_omega
        have hmod4 : (2 * (2 * j' + d' % 2)) % 4 = 2 * (d' % 2) := by wr_omega
        have hget : kept[(2 * (2 * j' + d' % 2)) / 4]'(by wr_omega) = d' / 2 := by
          trans kept[j']'hj'; · congr 1
          · exact hke'
        change 4 * kept[(2 * (2 * j' + d' % 2)) / 4]'(by wr_omega) + (2 * (2 * j' + d' % 2)) % 4 = 2 * d'
        rw [hget, hmod4]; wr_omega
  have hmap_t2 : ∀ z : Fin P'.toMap.F, eqv (P'.toMap.t2 z) = M'.toMap.t2 (eqv z) := by
    intro z
    apply e_peel.symm.injective
    simp only [eqv, Equiv.trans_apply, Equiv.symm_apply_apply]
    apply Subtype.ext
    rw [hM'_t2]
    ext
    have hj : z.1 / 4 < kept.length := by have := z.2; dsimp [P', filterEdges, toMap] at this; wr_omega
    have hj2 : (2 * (z.1 / 2) + (1 - z.1 % 2)) / 4 < kept.length := by wr_omega
    change 4 * kept[(2 * (z.1 / 2) + (1 - z.1 % 2)) / 4]'hj2 +
        (2 * (z.1 / 2) + (1 - z.1 % 2)) % 4 =
      2 * ((4 * kept[z.1 / 4]'hj + z.1 % 4) / 2) + (1 - (4 * kept[z.1 / 4]'hj + z.1 % 4) % 2)
    have hdiv : (2 * (z.1 / 2) + (1 - z.1 % 2)) / 4 = z.1 / 4 := by wr_omega
    have hget : kept[(2 * (z.1 / 2) + (1 - z.1 % 2)) / 4]'hj2 = kept[z.1 / 4]'hj := by
      congr 1
    rw [hget]; wr_omega
  let iso : Map.Iso P'.toMap M'.toMap := ⟨eqv, hmap_t0, hmap_t1, hmap_t2⟩
  refine ⟨hP'_valid, iso.isClosed_iff.mpr hM'_valid.1, iso.eulerChar_eq.trans hM'_χ, ?_⟩
  intro j hj b s hb hs z_old z_new hface_kept
  have hz_old_eq : (eqv_sub z_new).1 = z_old := by
    ext
    change 4 * kept[(4 * j + 2 * b + s) / 4]'(by wr_omega) + (4 * j + 2 * b + s) % 4 =
      4 * kept[j]'hj + 2 * b + s
    have hdiv : (4 * j + 2 * b + s) / 4 = j := by wr_omega
    have hget : kept[(4 * j + 2 * b + s) / 4]'(by wr_omega) = kept[j]'hj := by congr 1
    rw [hget]; wr_omega
  have hmf := hM'_face (eqv_sub z_new) (fun w hw => by rw [hz_old_eq] at hw; exact hface_kept w hw)
  refine ⟨?_, ?_⟩
  · rw [iso.faceLength_eq z_new]; exact (hmf.2.1).trans (by rw [hz_old_eq]; rfl)
  · intro k
    have h1 := hmf.1 k
    have hstep_eq : e_peel.symm (M'.faceStep^[k] (e_peel (eqv_sub z_new))) =
        eqv_sub (P'.toMap.faceStep^[k] z_new) := by
      have := iso.map_faceStep_iterate k z_new
      change e_peel (eqv_sub (P'.toMap.faceStep^[k] z_new)) = M'.faceStep^[k] (e_peel (eqv_sub z_new)) at this
      rw [← this, Equiv.symm_apply_apply]
    rw [hstep_eq, hz_old_eq] at h1
    wr_set wk' := P'.toMap.faceStep^[k] z_new
    change (eqv_sub wk').1 = P.toMap.faceStep^[k] z_old at h1
    dsimp only
    rw [← h1]
    have hjk : wk'.1 / 4 < kept.length := by have := wk'.2; dsimp [P', filterEdges, toMap] at this; wr_omega
    obtain ⟨u0, hu0, v0, hv0, hu1, hv1⟩ := hv_kept_ends (kept[wk'.1 / 4]'hjk) (List.getElem_mem hjk)
    have hdiv2 : (eqv_sub wk').1.1 / 2 = 2 * kept[wk'.1 / 4]'hjk + (wk'.1 / 2) % 2 := by
      dsimp [eqv_sub, toOld]; wr_omega
    have hwk'_div : wk'.1 / 2 = 2 * (wk'.1 / 4) + (wk'.1 / 2) % 2 := by wr_omega
    rw [hdiv2]
    conv_lhs => rw [hwk'_div]
    rw [horig_new (wk'.1 / 4) hjk ((wk'.1 / 2) % 2) (Nat.mod_lt _ (by decide))]
    have horg_old : P.origin (2 * kept[wk'.1 / 4]'hjk + (wk'.1 / 2) % 2) =
        vOld (if (wk'.1 / 2) % 2 = 0 then u0 else v0) := by
      unfold origin
      have hd1 : (2 * kept[wk'.1 / 4]'hjk + (wk'.1 / 2) % 2) / 2 = kept[wk'.1 / 4]'hjk := by wr_omega
      have hm1 : (2 * kept[wk'.1 / 4]'hjk + (wk'.1 / 2) % 2) % 2 = (wk'.1 / 2) % 2 := by wr_omega
      rw [hd1, hm1]; split_ifs <;> assumption
    rw [horg_old, hvNew_vOld _ (by split_ifs <;> assumption)]

end

end PosRot

end MinorDecomp

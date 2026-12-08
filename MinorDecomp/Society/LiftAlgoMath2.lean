module

public import MinorDecomp.Society.LiftAlgoMath1
public import MinorDecomp.Society.DiskContract
public import MinorDecomp.Society.Frame
import MinorDecomp.Society.FrameMap
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical model of Lemma 8.7 Word-RAM algorithm — Part 2 (Phases 2 & 3 on `R_cap.map`)

This file defines the pure functional model of Phases 2 and 3 of the linear-time word-RAM algorithm
for **Lemma 8.7 (Lifting through terminal partitions)** (Section 8), working
directly on the combinatorial map `R_cap.map` returned by `Disk` (`DiskContract`) on `D.S_cap_algo`:

* **Phase 2 (Marks, surviving edges, `M_comp`, and `t1Comp`):**
  - `isRemVAlgo`, `cellMeetsRemAlgo`, `isMarkAlgo`: exact decidable mark classifier matching
    `IsMark I M` (`isMarkAlgo_iff`).
  - `isOuterRimFlag`, `isSurvFlag`: keeps all outer-boundary cycle flags and all non-loop edges
    whose two endpoints are unmarked and outside `C'`.
  - `inCompΩFlag`, `inCompΩ`, `isCompEdge`, `t1CompLoop`: connected component `M_comp` of `Ω` in
    the surviving subgraph and its peeled vertex-rotation map `t1Comp`.
* **Phase 3 (`ReachIn`, BFS 3 start, rotation to `a`, and stack loop-erasure `C_D`):**
  - `ReachIn`, `onW`, `CompPathAvoidOnW`, `IsBfsStart`: flags reachable from `f_in` (at
    `c'_0 = J.n ∈ C'`) via `faceStepOff isCompEdge` (BFS 2), and the `(v₀, z_in)` start pair found
    by BFS 3.
  - `rotToReachInLoop` and `stackLoopEraseAux`: rotate around `v₀` via `t1Comp ∘ t2` until hitting
    `ReachIn (t2 z)`, then walk `t1Comp ∘ t0` with stack loop-erasure until returning to `v₀`.
  - `algoCycle_correct`: proves that `t1CompLoop`, `rotToReachInLoop`, and `stackLoopEraseAux` all
    terminate within `< R_cap.map.F` steps and output a simple separating cycle `(C_D, D_algo)`
    satisfying `AlgoCycleValid`.
-/

namespace MinorDecomp

@[expose] public section

namespace LiftInputData

/-! ## Phase 2 & 3 pure functional definitions -/

/-- Decidable predicate: vertex `v < J.n` belongs to some remaining piece `P_J i` (`extFlag i = false`),
either as a private vertex (`ownerVJ[v] = i + 1`) or as a terminal (`v ∈ portsList[i]`). -/
def isRemVAlgo (D : LiftInputData) (v : ℕ) : Bool :=
  decide (v < D.J.n ∧
    ((0 < D.ownerVJ.getD v 0 ∧ D.extFlag (D.ownerVJ.getD v 0 - 1) = false) ∨
     ∃ i < D.k, D.extFlag i = false ∧ v ∈ D.portsList.getD i []))

/-- Decidable predicate: cell `c` of `R_cap` meets a remaining piece (owns a `capKind = 1` edge or
contains an `isRemVAlgo` vertex outside `c.ports`). -/
def cellMeetsRemAlgo (D : LiftInputData) (c : Cell) : Bool :=
  decide ((∃ e ∈ c.edges, D.capKind.getD e 0 = 1) ∨
    (∃ v ∈ c.verts, D.isRemVAlgo v = true ∧ v ∉ c.ports))

/-- Decidable mark predicate `isMarkAlgo` computed by Phase 2 (`C`, `isRemVAlgo`, and terminals of
cells meeting a remaining piece). -/
def isMarkAlgo (D : LiftInputData) (R_cap : Rendition) (v : ℕ) : Bool :=
  decide (v ∈ D.C ∨ D.isRemVAlgo v = true ∨
    ∃ c ∈ R_cap.cells, D.cellMeetsRemAlgo c = true ∧ v ∈ c.ports)

/-- Numeric node label carried by flag `z` of `R_cap.map` (with default `0`). -/
def flagLab (R_cap : Rendition) (z : Fin R_cap.map.F) : ℕ :=
  (R_cap.map.lab z).getD 0

/-- Flag `z` belongs to an edge of the outer boundary face `R_cap.outer`. -/
def isOuterRimFlag (R_cap : Rendition) (z : Fin R_cap.map.F) : Prop :=
  ∃ h : R_cap.outer < R_cap.map.F, ∃ w : Fin R_cap.map.F,
    R_cap.map.SameFace ⟨R_cap.outer, h⟩ w ∧ R_cap.map.SameEdge w z

/-- Surviving-edge predicate on `R_cap.map`: outer-boundary cycle flags, plus all non-loop edges
whose two endpoints are unmarked and outside `C' = [J.n, baseG)`. -/
def isSurvFlag (D : LiftInputData) (R_cap : Rendition) (z : Fin R_cap.map.F) : Prop :=
  isOuterRimFlag R_cap z ∨
    (flagLab R_cap z ≠ flagLab R_cap (R_cap.map.t0 z) ∧
      D.isMarkAlgo R_cap (flagLab R_cap z) = false ∧
      D.isMarkAlgo R_cap (flagLab R_cap (R_cap.map.t0 z)) = false ∧
      ¬ (D.J.n ≤ flagLab R_cap z ∧ flagLab R_cap z < D.baseG) ∧
      ¬ (D.J.n ≤ flagLab R_cap (R_cap.map.t0 z) ∧ flagLab R_cap (R_cap.map.t0 z) < D.baseG))

/-- One flag-BFS step for Phase 2 (`CompΩ`): `t1`, `t2`, or `t0` across a surviving edge. -/
def CompStep (D : LiftInputData) (R_cap : Rendition) (x y : Fin R_cap.map.F) : Prop :=
  y = R_cap.map.t1 x ∨ y = R_cap.map.t2 x ∨
    (y = R_cap.map.t0 x ∧ D.isSurvFlag R_cap x)

/-- Flag `z` is reachable from `R_cap.outer` in the surviving-edge BFS (`CompΩ`). -/
def inCompΩFlag (D : LiftInputData) (R_cap : Rendition) (z : Fin R_cap.map.F) : Prop :=
  ∃ h : R_cap.outer < R_cap.map.F, Relation.EqvGen (D.CompStep R_cap) ⟨R_cap.outer, h⟩ z

/-- Vertex `u` belongs to the outer surviving component `CompΩ`. -/
def inCompΩ (D : LiftInputData) (R_cap : Rendition) (u : ℕ) : Prop :=
  ∃ z : Fin R_cap.map.F, R_cap.map.lab z = some u ∧ D.inCompΩFlag R_cap z

/-- Kept edge predicate of `M_comp`: surviving edges whose two endpoints lie in `CompΩ`. -/
def isCompEdge (D : LiftInputData) (R_cap : Rendition) (z : Fin R_cap.map.F) : Prop :=
  D.isSurvFlag R_cap z ∧
    D.inCompΩ R_cap (flagLab R_cap z) ∧
    D.inCompΩ R_cap (flagLab R_cap (R_cap.map.t0 z))

/-- Bounded rotation loop computing `t1Comp[z]`: starting from `y := M.t1 z`, iterate
`y := M.t1 (M.t2 y)` until `keep y = true`. -/
def t1CompLoop (M : Map) (keep : Fin M.F → Bool) : ℕ → Fin M.F → Fin M.F
  | 0, y => y
  | fuel + 1, y => if keep y then y else t1CompLoop M keep fuel (M.t1 (M.t2 y))

/-- Reachability from `f_in` in `R_cap.map` without crossing `t2` of any `isCompEdge` flag
(computed by BFS 2). -/
def ReachIn (D : LiftInputData) (R_cap : Rendition) (f_in z : Fin R_cap.map.F) : Prop :=
  Relation.EqvGen (R_cap.map.toMap.faceStepOff (D.isCompEdge R_cap)) f_in z

/-- Vertex `u` is incident to an `isCompEdge` flag in `ReachIn` (the `onW` array of Phase 3). -/
def onW (D : LiftInputData) (R_cap : Rendition) (f_in : Fin R_cap.map.F) (u : ℕ) : Prop :=
  ∃ z : Fin R_cap.map.F, D.isCompEdge R_cap z ∧ D.ReachIn R_cap f_in z ∧ R_cap.map.lab z = some u

/-- Walk in `M_comp` avoiding `onW` vertices (exact BFS 3 reachability invariant). -/
def CompPathAvoidOnW (D : LiftInputData) (R_cap : Rendition) (f_in : Fin R_cap.map.F) :
    ℕ → ℕ → Prop :=
  Relation.ReflTransGen fun a b =>
    ¬ D.onW R_cap f_in a ∧ ¬ D.onW R_cap f_in b ∧
    ∃ z : Fin R_cap.map.F, D.isCompEdge R_cap z ∧
      R_cap.map.lab z = some a ∧ R_cap.map.lab (R_cap.map.t0 z) = some b

/-- Exact specification of the `(v₀, z_in)` start pair returned by BFS 3:
either `v₀ ∈ Ω` with `z_in` on the outer face `R_cap.outer`, or `z_in` is an `isCompEdge` flag at
`v₀` whose opposite endpoint `u` satisfies `¬ onW u` and is reachable from `Ω` via
`CompPathAvoidOnW`. -/
def IsBfsStart (D : LiftInputData) (R_cap : Rendition) (f_in : Fin R_cap.map.F)
    (v₀ : ℕ) (z_in : Fin R_cap.map.F) : Prop :=
  D.isCompEdge R_cap z_in ∧ R_cap.map.lab z_in = some v₀ ∧ D.onW R_cap f_in v₀ ∧
  ((v₀ ∈ D.Ω ∧ ∃ h : R_cap.outer < R_cap.map.F, R_cap.map.SameFace ⟨R_cap.outer, h⟩ z_in) ∨
   (∃ u : ℕ, R_cap.map.lab (R_cap.map.t0 z_in) = some u ∧ ¬ D.onW R_cap f_in u ∧
     ∃ w₀ ∈ D.Ω, D.CompPathAvoidOnW R_cap f_in w₀ u))

/-- Bounded rotation loop at `v₀`: step `z ↦ t1C (M.t2 z)` while `inR (M.t2 z) = false`, then
return `M.t2 z`. -/
def rotToReachInLoop (M : Map) (t1C : Fin M.F → Fin M.F) (inR : Fin M.F → Bool) :
    ℕ → Fin M.F → Fin M.F
  | 0, z => M.t2 z
  | fuel + 1, z => if inR (M.t2 z) then M.t2 z else rotToReachInLoop M t1C inR fuel (t1C (M.t2 z))

/-- Bounded stack loop-erasure walk starting from `cur = a` with empty stack `[]`, stepping
`cur ↦ nextFlag cur` and stopping when `labV (nextFlag cur) == v₀`. -/
def stackLoopEraseAux (F : ℕ) (nextFlag : Fin F → Fin F) (labV : Fin F → ℕ) (v₀ : ℕ) :
    ℕ → Fin F → List (Fin F × ℕ) → List (Fin F × ℕ)
  | 0, _, stk => stk
  | fuel + 1, cur, stk =>
    let u := labV cur
    let stk' :=
      match stk.findIdx? (fun p => p.2 == u) with
      | some idx => stk.take idx ++ [(cur, u)]
      | none => stk ++ [(cur, u)]
    let nxt := nextFlag cur
    if labV nxt == v₀ then stk'
    else stackLoopEraseAux F nextFlag labV v₀ fuel nxt stk'

/-- Exact validity predicate for the separating frontier cycle `(C_D, D_algo)` extracted on
`R_cap.map` by Phase 3 (used by Phase 4 in `LiftAlgoMath3.lean`). -/
structure AlgoCycleValid (D : LiftInputData) (R_cap : Rendition) (f_in : Fin R_cap.map.F)
    (C_D : List (Fin R_cap.map.F)) (D_algo : List ℕ) : Prop where
  hCD_cyc : R_cap.map.toMap.IsCycle C_D
  hCD_len : 2 ≤ C_D.length
  hCD_comp : ∀ c ∈ C_D, D.isCompEdge R_cap c
  hD_eq : D_algo = C_D.map (flagLab R_cap)
  hD_nodup : D_algo.Nodup
  hCD_in : ∀ c ∈ C_D, R_cap.map.toMap.SameFaceSide C_D f_in c
  hCD_out : ∃ h : R_cap.outer < R_cap.map.F,
    ∀ c ∈ C_D, R_cap.map.toMap.SameFaceSide C_D ⟨R_cap.outer, h⟩ (R_cap.map.t2 c)
  hCD_sep : ∃ h : R_cap.outer < R_cap.map.F,
    ¬ R_cap.map.toMap.SameFaceSide C_D f_in ⟨R_cap.outer, h⟩
  hmark_in : ∀ m, D.isMarkAlgo R_cap m = true → ∀ z : Fin R_cap.map.F,
    R_cap.map.lab z = some m →
    (∀ h : R_cap.outer < R_cap.map.F, ¬ R_cap.map.SameFace ⟨R_cap.outer, h⟩ z) →
    R_cap.map.toMap.SameFaceSide C_D f_in z
  hC'_in : ∀ z : Fin R_cap.map.F,
    D.J.n ≤ flagLab R_cap z ∧ flagLab R_cap z < D.baseG →
    R_cap.map.toMap.SameFaceSide C_D f_in z
  hinside_mark : ∀ c ∈ C_D, ∃ w : Fin R_cap.map.F, ∃ m,
    R_cap.map.SameFace c w ∧ R_cap.map.lab w = some m ∧ D.isMarkAlgo R_cap m = true
  hD_not_C' : ∀ v ∈ D_algo, ¬ (D.J.n ≤ v ∧ v < D.baseG)
  hD_mark_in_Ω : ∀ v ∈ D_algo, D.isMarkAlgo R_cap v = true → v ∈ D.Ω

end LiftInputData

end

/-! ## Section 1: Pure helper lemmas on `t1CompLoop`, `rotToReachInLoop`, and `stackLoopEraseAux` -/

public section

theorem t1CompLoop_eq (M : Map) (keep : Fin M.F → Bool) :
    ∀ (k fuel : ℕ) (y : Fin M.F),
      k < fuel →
      (∀ i < k, keep ((M.t1 ∘ M.t2)^[i] y) = false) →
      keep ((M.t1 ∘ M.t2)^[k] y) = true →
      LiftInputData.t1CompLoop M keep fuel y = (M.t1 ∘ M.t2)^[k] y := by
  intro k
  induction k with
  | zero =>
    intro fuel y hfuel _ hk
    cases fuel with
    | zero => wr_omega
    | succ fuel' =>
      simp only [LiftInputData.t1CompLoop, Function.iterate_zero_apply] at hk ⊢
      rw [hk]; rfl
  | succ k ih =>
    intro fuel y hfuel hlt hk
    cases fuel with
    | zero => wr_omega
    | succ fuel' =>
      have h0 : keep y = false := hlt 0 (Nat.zero_lt_succ k)
      simp only [LiftInputData.t1CompLoop, h0, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih fuel' (M.t1 (M.t2 y)) (by wr_omega)
        (fun i hi => by
          have := hlt (i + 1) (by wr_omega)
          rwa [Function.iterate_succ_apply] at this)
        (by
          change keep ((M.t1 ∘ M.t2)^[k] ((M.t1 ∘ M.t2) y)) = true
          rwa [← Function.iterate_succ_apply])
      change _ = (M.t1 ∘ M.t2)^[k + 1] y
      rw [Function.iterate_succ_apply]; exact hrec

theorem rotToReachInLoop_eq (M : Map) (t1C : Fin M.F → Fin M.F) (inR : Fin M.F → Bool) :
    ∀ (k fuel : ℕ) (z : Fin M.F),
      k < fuel →
      (∀ i < k, inR (M.t2 ((t1C ∘ M.t2)^[i] z)) = false) →
      inR (M.t2 ((t1C ∘ M.t2)^[k] z)) = true →
      LiftInputData.rotToReachInLoop M t1C inR fuel z = M.t2 ((t1C ∘ M.t2)^[k] z) := by
  intro k
  induction k with
  | zero =>
    intro fuel z hfuel _ hk
    cases fuel with
    | zero => wr_omega
    | succ fuel' =>
      simp only [LiftInputData.rotToReachInLoop, Function.iterate_zero_apply] at hk ⊢
      rw [hk]; rfl
  | succ k ih =>
    intro fuel z hfuel hlt hk
    cases fuel with
    | zero => wr_omega
    | succ fuel' =>
      have h0 : inR (M.t2 z) = false := hlt 0 (Nat.zero_lt_succ k)
      simp only [LiftInputData.rotToReachInLoop, h0, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih fuel' (t1C (M.t2 z)) (by wr_omega)
        (fun i hi => by
          have := hlt (i + 1) (by wr_omega)
          rwa [Function.iterate_succ_apply] at this)
        (by
          change inR (M.t2 ((t1C ∘ M.t2)^[k] ((t1C ∘ M.t2) z))) = true
          rwa [← Function.iterate_succ_apply])
      change _ = M.t2 ((t1C ∘ M.t2)^[k + 1] z)
      rw [Function.iterate_succ_apply]; exact hrec

private theorem findIdx?_append_of_none {α : Type*} (p : α → Bool) (P E : List α)
    (hP : ∀ x ∈ P, p x = false) :
    (P ++ E).findIdx? p = (E.findIdx? p).map (P.length + ·) := by
  induction P with
  | nil => simp
  | cons a l ih =>
    have ha : p a = false := hP a (List.mem_cons_self ..)
    have hl : ∀ x ∈ l, p x = false := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append, List.findIdx?_cons, ha, Bool.false_eq_true, ↓reduceIte,
      ih hl, Option.map_map, List.length_cons]
    congr 1; funext x; change (l.length + x) + 1 = l.length + 1 + x; wr_omega

private theorem stackLoopEraseAux_excursion {F : ℕ} (nextFlag : Fin F → Fin F) (labV : Fin F → ℕ)
    (v₀ : ℕ) (P : List (Fin F × ℕ)) (v : ℕ) :
    ∀ (t : ℕ) (fuel : ℕ) (cur : Fin F) (E : List (Fin F × ℕ)),
      t < fuel →
      labV (nextFlag^[t] cur) = v →
      (∀ k < t, labV (nextFlag^[k + 1] cur) ≠ v₀) →
      (∀ k ≤ t, ∀ p ∈ P, p.2 ≠ labV (nextFlag^[k] cur)) →
      ((E = [] ∧ labV cur = v) ∨ (∃ e0 rest, E = e0 :: rest ∧ e0.2 = v)) →
      (if labV (nextFlag (nextFlag^[t] cur)) == v₀ then
        LiftInputData.stackLoopEraseAux F nextFlag labV v₀ fuel cur (P ++ E) =
          P ++ [(nextFlag^[t] cur, v)]
      else
        LiftInputData.stackLoopEraseAux F nextFlag labV v₀ fuel cur (P ++ E) =
          LiftInputData.stackLoopEraseAux F nextFlag labV v₀ (fuel - (t + 1))
            (nextFlag (nextFlag^[t] cur)) (P ++ [(nextFlag^[t] cur, v)])) := by
  intro t
  induction t with
  | zero =>
    intro fuel cur E hfuel hlab _ hPdisj hEshape
    cases fuel with
    | zero => wr_omega
    | succ fuel' =>
      simp only [Function.iterate_zero_apply] at hlab hPdisj ⊢
      have huP : ∀ p ∈ P, (p.2 == v) = false := fun p hp => by
        simp only [beq_eq_false_iff_ne]; exact hlab ▸ hPdisj 0 le_rfl p hp
      have hfind := findIdx?_append_of_none (fun p : Fin F × ℕ => p.2 == v) P E huP
      have hstk : (match (P ++ E).findIdx? (fun p => p.2 == labV cur) with
          | some idx => (P ++ E).take idx ++ [(cur, labV cur)]
          | none => (P ++ E) ++ [(cur, labV cur)]) = P ++ [(cur, v)] := by
        rw [hlab, hfind]
        rcases hEshape with ⟨rfl, _⟩ | ⟨e0, rest, rfl, he0⟩
        · simp
        · simp only [List.findIdx?_cons, he0, beq_self_eq_true, ↓reduceIte, Option.map_some,
            Nat.add_zero, List.take_left']
      have hsub : fuel' + 1 - (0 + 1) = fuel' := by wr_omega
      split_ifs with hstop
      · simp only [LiftInputData.stackLoopEraseAux, hstk, hstop, ↓reduceIte]
      · have hstop' : (labV (nextFlag cur) == v₀) = false := Bool.eq_false_iff.mpr hstop
        simp only [LiftInputData.stackLoopEraseAux, hstk, hstop', Bool.false_eq_true, ↓reduceIte, hsub]
  | succ t ih =>
    intro fuel cur E hfuel hlab hne_nxt hPdisj hEshape
    cases fuel with
    | zero => wr_omega
    | succ fuel' =>
      have hne_step : (labV (nextFlag cur) == v₀) = false := by
        simp only [beq_eq_false_iff_ne]
        simpa using hne_nxt 0 (Nat.zero_lt_succ t)
      have huP : ∀ p ∈ P, (p.2 == labV cur) = false := fun p hp => by
        simp only [beq_eq_false_iff_ne]; exact hPdisj 0 (Nat.zero_le _) p hp
      have hfind := findIdx?_append_of_none (fun p : Fin F × ℕ => p.2 == labV cur) P E huP
      let E' : List (Fin F × ℕ) :=
        match E.findIdx? (fun p => p.2 == labV cur) with
        | some j => E.take j ++ [(cur, labV cur)]
        | none => E ++ [(cur, labV cur)]
      have hstk_eq : (match (P ++ E).findIdx? (fun p => p.2 == labV cur) with
          | some idx => (P ++ E).take idx ++ [(cur, labV cur)]
          | none => (P ++ E) ++ [(cur, labV cur)]) = P ++ E' := by
        rw [hfind]; dsimp only [E']
        cases hE : E.findIdx? (fun p => p.2 == labV cur) with
        | none => simp [List.append_assoc]
        | some j =>
          simp [List.take_append, List.append_assoc]
      have hE'shape : ∃ e0 rest, E' = e0 :: rest ∧ e0.2 = v := by
        dsimp only [E']
        rcases hEshape with ⟨rfl, hcv⟩ | ⟨e0, rest, rfl, he0⟩
        · exact ⟨(cur, v), [], by simp [hcv], rfl⟩
        · by_cases hcv : labV cur = v
          · simp only [List.findIdx?_cons, he0, hcv, beq_self_eq_true, ↓reduceIte,
              List.take_zero, List.nil_append]
            exact ⟨(cur, v), [], rfl, rfl⟩
          · have hne_b : (e0.2 == labV cur) = false := by
              simp only [beq_eq_false_iff_ne]; rw [he0]; exact Ne.symm hcv
            simp only [List.findIdx?_cons, hne_b, Bool.false_eq_true, ↓reduceIte]
            cases hrest : rest.findIdx? (fun p => p.2 == labV cur) with
            | none => exact ⟨e0, rest ++ [(cur, labV cur)], rfl, he0⟩
            | some j => exact ⟨e0, rest.take j ++ [(cur, labV cur)], rfl, he0⟩
      have hiter_shift : ∀ k, nextFlag^[k] (nextFlag cur) = nextFlag^[k + 1] cur := fun k => by
        rw [Function.iterate_succ_apply]
      have hrec := ih fuel' (nextFlag cur) E' (by wr_omega)
        (by rw [hiter_shift]; exact hlab)
        (fun k hk => by rw [hiter_shift]; exact hne_nxt (k + 1) (by wr_omega))
        (fun k hk p hp => by rw [hiter_shift]; exact hPdisj (k + 1) (by wr_omega) p hp)
        (Or.inr hE'shape)
      rw [hiter_shift] at hrec
      have hsub : fuel' + 1 - (t + 1 + 1) = fuel' - (t + 1) := by wr_omega
      have hunf : LiftInputData.stackLoopEraseAux F nextFlag labV v₀ (fuel' + 1) cur (P ++ E) =
          LiftInputData.stackLoopEraseAux F nextFlag labV v₀ fuel' (nextFlag cur) (P ++ E') := by
        simp only [LiftInputData.stackLoopEraseAux, hstk_eq, hne_step, Bool.false_eq_true, ↓reduceIte]
      split_ifs at hrec ⊢
      · rw [hunf]; exact hrec
      · rw [hunf, hsub]; exact hrec

theorem stackLoopEraseAux_spine {F : ℕ} (nextFlag : Fin F → Fin F) (labV : Fin F → ℕ)
    (a : Fin F) (S : List (Fin F)) (hS2 : 2 ≤ S.length)
    (pos : Fin S.length → ℕ) (hpos0 : pos ⟨0, by wr_omega⟩ = 0)
    (hpos_mono : ∀ i : Fin S.length, (hi : i.1 + 1 < S.length) → pos i < pos ⟨i.1 + 1, hi⟩)
    (hS_at : ∀ i : Fin S.length, nextFlag^[pos i] a = S[i])
    (hstep_lab : ∀ i : Fin S.length, (hi : 0 < i.1) →
      labV (nextFlag (S[i.1 - 1]'(by wr_omega))) = labV S[i])
    (havoid : ∀ i : Fin S.length, ∀ m, (hi : 0 < i.1) →
      pos ⟨i.1 - 1, by wr_omega⟩ < m → m ≤ pos i →
      ∀ j : Fin S.length, j.1 < i.1 → labV (nextFlag^[m] a) ≠ labV S[j])
    (hclose : labV (nextFlag (S[S.length - 1]'(by wr_omega))) = labV (S[0]'(by wr_omega)))
    (fuel : ℕ) (hfuel : pos ⟨S.length - 1, by wr_omega⟩ < fuel) :
    LiftInputData.stackLoopEraseAux F nextFlag labV (labV (S[0]'(by wr_omega))) fuel a [] =
      S.map fun c => (c, labV c) := by
  let v₀ := labV (S[0]'(by wr_omega))
  have hpos_le_last : ∀ i : Fin S.length, pos i ≤ pos ⟨S.length - 1, by wr_omega⟩ := by
    intro i
    suffices h : ∀ d (j : Fin S.length), j.1 + d = S.length - 1 →
        pos j ≤ pos ⟨S.length - 1, by wr_omega⟩ from h (S.length - 1 - i.1) i (by wr_omega)
    intro d
    induction d with
    | zero =>
      intro j hj
      have : j = ⟨S.length - 1, by wr_omega⟩ := Fin.ext (by wr_omega)
      rw [this]
    | succ d ihd =>
      intro j hj
      have hj1 : j.1 + 1 < S.length := by wr_omega
      have h1 := hpos_mono j hj1
      have h2 := ihd ⟨j.1 + 1, hj1⟩ (by dsimp only; wr_omega)
      wr_omega
  have hprefix : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkL : k ≤ S.length),
      let idxLast : Fin S.length := ⟨k - 1, by wr_omega⟩
      (if k = S.length then
        LiftInputData.stackLoopEraseAux F nextFlag labV v₀ fuel a [] =
          (S.take k).map fun c => (c, labV c)
      else
        LiftInputData.stackLoopEraseAux F nextFlag labV v₀ fuel a [] =
          LiftInputData.stackLoopEraseAux F nextFlag labV v₀
            (fuel - (pos idxLast + 1)) (nextFlag (S[idxLast]))
            ((S.take k).map fun c => (c, labV c))) := by
    intro k
    induction k with
    | zero => intro hk1; wr_omega
    | succ k ih =>
      intro _ hkL
      by_cases hk0 : k = 0
      · subst hk0
        have hS0 : S[0]'(by wr_omega) = a := by
          have := hS_at ⟨0, by wr_omega⟩
          rw [hpos0, Function.iterate_zero_apply] at this
          exact this.symm
        have hfuel0 : 0 < fuel := by
          have := hpos_le_last ⟨0, by wr_omega⟩; wr_omega
        have hstep1 := stackLoopEraseAux_excursion nextFlag labV v₀ [] v₀ 0 fuel a []
          hfuel0 (by simp [v₀, hS0]) (fun _ h => by wr_omega) (fun _ _ _ hp => by simp at hp)
          (Or.inl ⟨rfl, by simp [v₀, hS0]⟩)
        have hne1 : labV (nextFlag a) ≠ v₀ := by
          have h01 : pos ⟨0, by wr_omega⟩ < pos ⟨1, by wr_omega⟩ := hpos_mono ⟨0, by wr_omega⟩ (by dsimp only; wr_omega)
          have h1 := havoid ⟨1, by wr_omega⟩ 1 (by dsimp only; wr_omega)
            (by change pos ⟨0, by wr_omega⟩ < 1; rw [hpos0]; wr_omega)
            (by rw [hpos0] at h01; wr_omega) ⟨0, by wr_omega⟩ (by dsimp only; wr_omega)
          simpa [v₀] using h1
        have hne_b : (labV (nextFlag a) == v₀) = false := by
          simp only [beq_eq_false_iff_ne]; exact hne1
        simp only [Function.iterate_zero_apply, hne_b, Bool.false_eq_true, ↓reduceIte,
          List.nil_append] at hstep1
        have hneL : ¬ (1 = S.length) := by wr_omega
        simp only [hneL, ↓reduceIte, hpos0, Nat.zero_add]
        rw [hstep1]
        have htake1 : (S.take 1).map (fun c => (c, labV c)) = [(a, v₀)] := by
          cases S with
          | nil => simp at hS2
          | cons s0 rest =>
            simp only [List.getElem_cons_zero] at hS0
            subst hS0; simp [v₀]
        rw [htake1]
        change LiftInputData.stackLoopEraseAux F nextFlag labV v₀ (fuel - 1) (nextFlag a) [(a, v₀)] =
          LiftInputData.stackLoopEraseAux F nextFlag labV v₀ (fuel - 1) (nextFlag (S[0]'(by wr_omega))) [(a, v₀)]
        rw [hS0]
      · have hk1 : 1 ≤ k := by wr_omega
        have hk_lt : k < S.length := by wr_omega
        have hprev := ih hk1 (by wr_omega)
        have hne_kL : ¬ (k = S.length) := by wr_omega
        simp only [hne_kL, ↓reduceIte] at hprev
        rw [hprev]
        let P := (S.take k).map fun c => (c, labV c)
        let pPrev := pos ⟨k - 1, by wr_omega⟩
        let pCurr := pos ⟨k, hk_lt⟩
        have hlt_p : pPrev < pCurr := by
          have := hpos_mono ⟨k - 1, by wr_omega⟩ (by wr_omega : (k - 1) + 1 < S.length)
          simpa [pPrev, pCurr, show k - 1 + 1 = k by wr_omega] using this
        let t := pCurr - (pPrev + 1)
        let cur := nextFlag (S[k - 1]'(by wr_omega))
        have hcur_eq : cur = nextFlag^[pPrev + 1] a := by
          dsimp only [cur]
          have := hS_at ⟨k - 1, by wr_omega⟩
          rw [Fin.getElem_fin] at this
          rw [← this, Function.iterate_succ_apply']
        have hiter_cur : ∀ m, nextFlag^[m] cur = nextFlag^[pPrev + 1 + m] a := fun m => by
          rw [hcur_eq, ← Function.iterate_add_apply, Nat.add_comm]
        have hpCurr_lt : pCurr < fuel := lt_of_le_of_lt (hpos_le_last ⟨k, hk_lt⟩) hfuel
        have ht_end : nextFlag^[t] cur = S[k]'hk_lt := by
          rw [hiter_cur, show pPrev + 1 + t = pCurr by wr_omega]
          simpa [Fin.getElem_fin] using hS_at ⟨k, hk_lt⟩
        have hPdisj : ∀ m ≤ t, ∀ p ∈ P, p.2 ≠ labV (nextFlag^[m] cur) := by
          intro m hm p hp
          simp only [P, List.mem_map] at hp
          obtain ⟨c, hc, rfl⟩ := hp
          obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
          rw [List.length_take] at hj
          have hj_k : j < k := lt_of_lt_of_le hj (Nat.min_le_left _ _)
          have hj_L : j < S.length := by wr_omega
          rw [List.getElem_take] at hcj
          subst hcj
          rw [hiter_cur]
          exact (havoid ⟨k, hk_lt⟩ (pPrev + 1 + m) (by dsimp only; wr_omega)
            (by dsimp only [pPrev]; wr_omega) (by dsimp only [pPrev, pCurr, t] at hm ⊢; wr_omega)
            ⟨j, hj_L⟩ (by dsimp only; wr_omega)).symm
        have hne_nxt : ∀ m < t, labV (nextFlag^[m + 1] cur) ≠ v₀ := by
          intro m hm
          rw [hiter_cur]
          exact havoid ⟨k, hk_lt⟩ (pPrev + 1 + (m + 1)) (by dsimp only; wr_omega)
            (by dsimp only [pPrev]; wr_omega) (by dsimp only [pPrev, pCurr, t] at hm ⊢; wr_omega)
            ⟨0, by wr_omega⟩ (by dsimp only; wr_omega)
        have hcur_lab : labV cur = labV (S[k]'hk_lt) := hstep_lab ⟨k, hk_lt⟩ (by dsimp only; wr_omega)
        have hex := stackLoopEraseAux_excursion nextFlag labV v₀ P (labV (S[k]'hk_lt))
          t (fuel - (pPrev + 1)) cur [] (by wr_omega) (by rw [ht_end]) hne_nxt hPdisj
          (Or.inl ⟨rfl, hcur_lab⟩)
        rw [List.append_nil, ht_end] at hex
        have htake_succ : (S.take (k + 1)).map (fun c => (c, labV c)) =
            P ++ [(S[k]'hk_lt, labV (S[k]'hk_lt))] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]
          simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, P]
        by_cases hlast : k + 1 = S.length
        · have hcl : (labV (nextFlag (S[k]'hk_lt)) == v₀) = true := by
            simp only [beq_iff_eq]
            have hidx : S[k]'hk_lt = S[S.length - 1]'(by wr_omega) := by congr 1; wr_omega
            rw [hidx]; exact hclose
          simp only [hlast, ↓reduceIte]
          rw [hcl] at hex; simp only [↓reduceIte] at hex
          have htake_eq : List.map (fun c => (c, labV c)) (S.take S.length) =
              P ++ [(S[k]'hk_lt, labV (S[k]'hk_lt))] := by rw [← hlast, htake_succ]
          rw [htake_eq]; exact hex
        · have hk1_lt : k + 1 < S.length := by wr_omega
          have hne_end : labV (nextFlag (S[k]'hk_lt)) ≠ v₀ := by
            have h1 : pCurr < pos ⟨k + 1, hk1_lt⟩ := hpos_mono ⟨k, hk_lt⟩ hk1_lt
            have hnext_eq : nextFlag (S[k]'hk_lt) = nextFlag^[pCurr + 1] a := by
              have := hS_at ⟨k, hk_lt⟩; rw [Fin.getElem_fin] at this
              rw [← this, Function.iterate_succ_apply']
            rw [hnext_eq]
            exact havoid ⟨k + 1, hk1_lt⟩ (pCurr + 1) (by dsimp only; wr_omega)
              (by change pos ⟨k, hk_lt⟩ < pCurr + 1; dsimp only [pCurr]; wr_omega)
              (by wr_omega) ⟨0, by wr_omega⟩ (by dsimp only; wr_omega)
          have hcl : (labV (nextFlag (S[k]'hk_lt)) == v₀) = false := by
            simp only [beq_eq_false_iff_ne]; exact hne_end
          simp only [hlast, ↓reduceIte]
          rw [hcl] at hex; simp only [Bool.false_eq_true, ↓reduceIte] at hex
          have hsub : fuel - (pPrev + 1) - (t + 1) = fuel - (pCurr + 1) := by wr_omega
          rw [hsub] at hex
          change LiftInputData.stackLoopEraseAux F nextFlag labV v₀ (fuel - (pPrev + 1)) cur P = _
          rw [hex, ← htake_succ]; rfl
  have hdone := hprefix S.length (by wr_omega) le_rfl
  simp only [↓reduceIte, List.take_length] at hdone
  exact hdone

/-! ## Section 2: Marks, `R_cap` torso edges, and `isMarkAlgo_iff` -/

namespace LiftInputData

/-- Every remaining-piece vertex of `I.J` is characterized by `isRemVAlgo`. -/
theorem isRemVAlgo_eq_true_iff (D : LiftInputData) (hD : D.IsValid) (v : ℕ) :
    D.isRemVAlgo v = true ↔
      ∃ i : Fin (D.toLiftInput hD).k, ¬ (D.toLiftInput hD).IsExteriorPiece i ∧
        v ∈ remVerts (D.toLiftInput hD) i := by
  let I := D.toLiftInput hD
  obtain ⟨_, hports, _, _, _, hVJ, _, _, _, _, _, _⟩ := hD.2.2.2.2.2.2.2.2.2.2
  simp only [isRemVAlgo, decide_eq_true_eq]
  constructor
  · rintro ⟨hvJ, ⟨how_pos, hext_f⟩ | ⟨i, hi, hext_f, hvp⟩⟩
    · have how_spec := hVJ v hvJ
      have hv_notR : v ∉ D.R := fun hR => by have := how_spec.1.mpr hR; wr_omega
      rcases I.A_J.vert_cover v hvJ with hR | ⟨i, x, hx, hxv⟩
      · exact (hv_notR hR).elim
      · have hi_eq : D.ownerVJ.getD v 0 = i.1 + 1 := (how_spec.2 i).mpr ⟨hv_notR, x, hx, hxv⟩
        rw [hi_eq, Nat.add_sub_cancel] at hext_f
        exact ⟨i, (D.extFlag_eq_false_iff hD i).mp hext_f, ⟨x, hx, hxv⟩⟩
    · have hnd_tf := hports ⟨i, hi⟩
      have hv_port : v ∈ D.ports ⟨i, hi⟩ := by
        rw [← hnd_tf.2]; exact List.mem_toFinset.mpr hvp
      refine ⟨⟨i, hi⟩, (D.extFlag_eq_false_iff hD ⟨i, hi⟩).mp hext_f,
        ⟨(I.P_J ⟨i, hi⟩).portVert v, (I.P_J ⟨i, hi⟩).portVert_lt v hv_port,
         I.A_J.emb_port ⟨i, hi⟩ v hv_port⟩⟩
  · rintro ⟨i, hrem, x, hx, rfl⟩
    refine ⟨I.A_J.emb_lt i x hx, ?_⟩
    have hext_f : D.extFlag i.1 = false := (D.extFlag_eq_false_iff hD i).mpr hrem
    by_cases hR : I.A_J.emb i x ∈ I.R
    · obtain ⟨p, hp, rfl⟩ := (I.A_J.emb_mem_R i x hx).mp hR
      rw [I.A_J.emb_port i p hp]
      right
      refine ⟨i.1, i.2, hext_f, ?_⟩
      have hpD : p ∈ D.ports i := hp
      rw [← (hports i).2] at hpD
      exact List.mem_toFinset.mp hpD
    · left
      have hv_lt : I.A_J.emb i x < D.J.n := I.A_J.emb_lt i x hx
      have hi_eq : D.ownerVJ.getD (I.A_J.emb i x) 0 = i.1 + 1 :=
        ((hVJ _ hv_lt).2 i).mpr ⟨hR, x, hx, rfl⟩
      rw [hi_eq, Nat.add_sub_cancel]
      exact ⟨Nat.succ_pos _, hext_f⟩

/-- Characterization of `capKind[e] = 1`: exact correspondence with kept remaining `P_J` edges. -/
theorem capKind_eq_one_spec (D : LiftInputData) (hD : D.IsValid) :
    (∀ e : Fin D.G_cap_algo.m, D.capKind.getD e.1 0 = 1 →
      ∃ (eJ : Fin D.J.m) (i : Fin (D.toLiftInput hD).k) (f : Fin ((D.toLiftInput hD).P_J i).graph.m),
        ¬ (D.toLiftInput hD).IsExteriorPiece i ∧
        eJ.1 ∉ D.cH.edges ∧
        (D.toLiftInput hD).A_J.pieceEdge i f = eJ ∧
        D.capOrig.getD e.1 0 = eJ.1 ∧
        D.G_cap_algo.edge e = D.J.edge eJ) ∧
    (∀ (i : Fin (D.toLiftInput hD).k) (f : Fin ((D.toLiftInput hD).P_J i).graph.m),
      ¬ (D.toLiftInput hD).IsExteriorPiece i →
      ((D.toLiftInput hD).A_J.pieceEdge i f).1 ∉ D.cH.edges →
      ∃ e : Fin D.G_cap_algo.m,
        D.capKind.getD e.1 0 = 1 ∧
        D.capOrig.getD e.1 0 = ((D.toLiftInput hD).A_J.pieceEdge i f).1 ∧
        D.G_cap_algo.edge e = D.J.edge ((D.toLiftInput hD).A_J.pieceEdge i f)) := by
  let I := D.toLiftInput hD
  obtain ⟨_, _, _, _, _, _, _, _, _, hEJ, _, _⟩ := hD.2.2.2.2.2.2.2.2.2.2
  have hlen_m : D.G_cap_algo.m = D.capEdgesTagged.length := by simp [G_cap_algo, Graph.m]
  have hlen_k : D.capKind.length = D.capEdgesTagged.length := by simp [capKind]
  have hlen_o : D.capOrig.length = D.capEdgesTagged.length := by simp [capOrig]
  constructor
  · intro e hk1
    have he_t : e.1 < D.capEdgesTagged.length := by wr_omega
    rw [List.getD_eq_getElem _ _ (by wr_omega : e.1 < D.capKind.length)] at hk1
    wr_set tag := D.capEdgesTagged[e.1]'he_t
    have htag_k : tag.2.1 = 1 := by
      simpa [capKind, tag] using hk1
    have hmem_t : tag ∈ D.capEdgesTagged := List.getElem_mem he_t
    have hmem_keep : tag ∈ D.capKeepJTagged := by
      have hm : tag ∈ D.capKeepJTagged ++ D.capExtGTagged ++ D.capAuxEdges.map fun p => (p, 3, 0) := hmem_t
      rw [List.mem_append, List.mem_append] at hm
      rcases hm with (h1 | h2) | h3
      · exact h1
      · exfalso
        simp only [capExtGTagged, List.mem_filterMap, List.mem_range] at h2
        obtain ⟨eG, _, hite⟩ := h2
        by_cases hcond2 : decide (0 < D.ownerEG.getD eG 0 ∧ D.extFlag (D.ownerEG.getD eG 0 - 1) = true) = true
        · simp only [hcond2, ↓reduceIte] at hite
          have hEq := Option.some.inj hite
          rw [← hEq] at htag_k; simp at htag_k
        · simp only [hcond2] at hite; simp at hite
      · exfalso
        simp only [List.mem_map] at h3
        obtain ⟨_, _, heq⟩ := h3
        rw [← heq] at htag_k; simp at htag_k
    simp only [capKeepJTagged, List.mem_filterMap, List.mem_range] at hmem_keep
    obtain ⟨eJ, heJ_lt, hite⟩ := hmem_keep
    by_cases hcond : decide (eJ ∉ D.cH.edges ∧
        (D.ownerEJ.getD eJ 0 = 0 ∨ D.extFlag (D.ownerEJ.getD eJ 0 - 1) = false)) = true
    · simp only [hcond, ↓reduceIte] at hite
      have hpair_eq : (D.J.edges.getD eJ (0, 0),
          if D.ownerEJ.getD eJ 0 = 0 then 0 else 1,
          if D.ownerEJ.getD eJ 0 = 0 then D.baseJtoG.getD eJ 0 else eJ) = tag := Option.some.inj hite
      simp only [decide_eq_true_eq] at hcond
      have htag_k' : (if D.ownerEJ.getD eJ 0 = 0 then 0 else 1) = 1 := by
        rw [← hpair_eq] at htag_k; exact htag_k
      have how_ne0 : D.ownerEJ.getD eJ 0 ≠ 0 := by
        intro h0; simp only [h0, ↓reduceIte] at htag_k'; wr_omega
      have how_spec := hEJ ⟨eJ, heJ_lt⟩
      have hnot_base : ¬ ∃ b, D.A_J.baseEdge b = ⟨eJ, heJ_lt⟩ := fun hb => how_ne0 (how_spec.1.mpr hb)
      rcases I.A_J.edge_cover ⟨eJ, heJ_lt⟩ with hb | ⟨i, f, hf⟩
      · exact (hnot_base hb).elim
      · have hi_eq : D.ownerEJ.getD eJ 0 = i.1 + 1 := (how_spec.2 i).mpr ⟨f, hf⟩
        have hext_f : D.extFlag i.1 = false := by
          rcases hcond.2 with h0 | hf'
          · exact (how_ne0 h0).elim
          · rwa [hi_eq, Nat.add_sub_cancel] at hf'
        refine ⟨⟨eJ, heJ_lt⟩, i, f, (D.extFlag_eq_false_iff hD i).mp hext_f, hcond.1, hf, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by wr_omega : e.1 < D.capOrig.length)]
          simp only [capOrig, List.getElem_map]
          change tag.2.2 = eJ
          rw [← hpair_eq]; simp only [how_ne0, ↓reduceIte]
        · change (D.capEdgesTagged.map Prod.fst)[e.1]'(by rw [List.length_map]; exact he_t) = D.J.edge ⟨eJ, heJ_lt⟩
          rw [List.getElem_map]
          change tag.1 = D.J.edge ⟨eJ, heJ_lt⟩
          rw [← hpair_eq]
          exact List.getD_eq_getElem _ _ heJ_lt
    · simp only [hcond] at hite; simp at hite
  · intro i f hrem hnot_cH
    let eJ := I.A_J.pieceEdge i f
    have hext_f : D.extFlag i.1 = false := (D.extFlag_eq_false_iff hD i).mpr hrem
    have how_eq : D.ownerEJ.getD eJ.1 0 = i.1 + 1 := ((hEJ eJ).2 i).mpr ⟨f, rfl⟩
    have hmem_keep : (D.J.edge eJ, 1, eJ.1) ∈ D.capKeepJTagged := by
      simp only [capKeepJTagged, List.mem_filterMap, List.mem_range]
      refine ⟨eJ.1, eJ.2, ?_⟩
      have hnot_cH' : eJ.1 ∉ D.cH.edges := hnot_cH
      have hget_J : D.J.edges.getD eJ.1 (0, 0) = D.J.edge eJ := List.getD_eq_getElem _ _ eJ.2
      simp only [how_eq, Nat.add_sub_cancel, hext_f, or_true, hget_J, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte]
      simp [hnot_cH']
    have hmem_t : (D.J.edge eJ, 1, eJ.1) ∈ D.capEdgesTagged := by
      unfold capEdgesTagged; rw [List.append_assoc]; exact List.mem_append_left _ hmem_keep
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_t
    refine ⟨⟨idx, by wr_omega⟩, ?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by wr_omega : idx < D.capKind.length)]
      simp [capKind, hget]
    · rw [List.getD_eq_getElem _ _ (by wr_omega : idx < D.capOrig.length)]
      simp [capOrig, hget]; rfl
    · change (D.capEdgesTagged.map Prod.fst)[idx]'(by rw [List.length_map]; exact hidx) = D.J.edge eJ
      rw [List.getElem_map, hget]

/-- Every torso adjacency `(setTorso D.G_cap_algo B_cap).Adj u v` is realized by an actual edge of
`R_cap.map` (from `DiskCellStructure` + `IsDiskMap`). -/
theorem edge_of_torso_in_Rcap (D : LiftInputData) (_hD : D.IsValid) {B_cap : Finset ℕ}
    {R_cap : Rendition} (hBG : DiskBagGuarantees D.S_cap_algo B_cap)
    (hR_rend : R_cap.IsRendition D.S_cap_algo)
    (hDCS : DiskCellStructure D.S_cap_algo B_cap R_cap)
    (hDM : IsDiskMap D.S_cap_algo B_cap R_cap)
    {u v : ℕ} (hadj : (setTorso D.G_cap_algo B_cap).Adj u v) :
    ∃ z : Fin R_cap.map.F, R_cap.map.lab z = some u ∧ R_cap.map.lab (R_cap.map.t0 z) = some v := by
  have hMv := hR_rend.1
  -- Helper: any cell `c ∈ R_cap.cells` with `u ∈ c.ports`, `v ∈ c.ports`, `u ≠ v`, `c.ports.length ≤ 3`
  -- has `faceLength = c.ports.length` (`2` or `3`), giving an edge of `R_cap.map` between `u` and `v`.
  have hfrom_cell : ∀ c ∈ R_cap.cells, c.ports.length ≤ 3 → u ∈ c.ports → v ∈ c.ports → u ≠ v →
      ∃ z : Fin R_cap.map.F, R_cap.map.lab z = some u ∧ R_cap.map.lab (R_cap.map.t0 z) = some v := by
    intro c hc hle3 hu hv huv
    obtain ⟨hnd, _, _, hface_lt, happ⟩ := hR_rend.2.2.2.2.1 c hc
    obtain ⟨r, hfr, pos, hsm, hpos_lt, hlab_p⟩ := happ
    have hfl_r : R_cap.map.faceLength r = R_cap.map.faceLength ⟨c.face, hface_lt⟩ :=
      hMv.1.faceLength_eq_of_sameFace hfr
    obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv
    have hne_i : iu ≠ iv := fun h => huv (by subst h; rfl)
    have hlen_ge2 : 2 ≤ c.ports.length := by wr_omega
    have hlen_cases : c.ports.length = 2 ∨ c.ports.length = 3 := by wr_omega
    have hstep_edge : ∀ (a : Fin R_cap.map.F) (x y : ℕ),
        R_cap.map.lab a = some x → R_cap.map.lab (R_cap.map.faceStep a) = some y →
        R_cap.map.lab (R_cap.map.t0 a) = some y := fun a x y _ hy => by
      have := (hMv.2.1 (R_cap.map.t0 a)).1
      exact this.symm.trans hy
    rcases hlen_cases with h2 | h3
    · have hfl2 : R_cap.map.faceLength r = 2 := hfl_r.trans ((hDM.2.2.2 c hc hface_lt).2 h2)
      have hp0 := hsm (show (⟨0, by wr_omega⟩ : Fin c.ports.length) < ⟨1, by wr_omega⟩ by simp)
      have hp1 := hpos_lt ⟨1, by wr_omega⟩
      rw [hfl2] at hp1
      have hpos0 : pos ⟨0, by wr_omega⟩ = 0 := by wr_omega
      have hpos1 : pos ⟨1, by wr_omega⟩ = 1 := by wr_omega
      have hlab0 : R_cap.map.lab r = some (c.ports[0]'(by wr_omega)) := by
        simpa [hpos0] using hlab_p ⟨0, by wr_omega⟩
      have hlab1 : R_cap.map.lab (R_cap.map.faceStep r) = some (c.ports[1]'(by wr_omega)) := by
        simpa [hpos1] using hlab_p ⟨1, by wr_omega⟩
      have hper : R_cap.map.faceStep (R_cap.map.faceStep r) = r := by
        have := R_cap.map.faceStep_iterate_faceLength r
        rwa [hfl2] at this
      have h01 : (iu = 0 ∧ iv = 1) ∨ (iu = 1 ∧ iv = 0) := by wr_omega
      rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨r, hlab0, hstep_edge r _ _ hlab0 hlab1⟩
      · exact ⟨R_cap.map.faceStep r, hlab1, hstep_edge _ _ _ hlab1 (by rw [hper]; exact hlab0)⟩
    · have hfl3 : R_cap.map.faceLength r = 3 := hfl_r.trans ((hDM.2.2.2 c hc hface_lt).1 h3)
      have hp01 := hsm (show (⟨0, by wr_omega⟩ : Fin c.ports.length) < ⟨1, by wr_omega⟩ by simp)
      have hp12 := hsm (show (⟨1, by wr_omega⟩ : Fin c.ports.length) < ⟨2, by wr_omega⟩ by simp)
      have hp2 := hpos_lt ⟨2, by wr_omega⟩
      rw [hfl3] at hp2
      have hpos0 : pos ⟨0, by wr_omega⟩ = 0 := by wr_omega
      have hpos1 : pos ⟨1, by wr_omega⟩ = 1 := by wr_omega
      have hpos2 : pos ⟨2, by wr_omega⟩ = 2 := by wr_omega
      have hlab0 : R_cap.map.lab r = some (c.ports[0]'(by wr_omega)) := by
        simpa [hpos0] using hlab_p ⟨0, by wr_omega⟩
      have hlab1 : R_cap.map.lab (R_cap.map.faceStep r) = some (c.ports[1]'(by wr_omega)) := by
        simpa [hpos1] using hlab_p ⟨1, by wr_omega⟩
      have hlab2 : R_cap.map.lab (R_cap.map.faceStep (R_cap.map.faceStep r)) = some (c.ports[2]'(by wr_omega)) := by
        simpa [hpos2] using hlab_p ⟨2, by wr_omega⟩
      have hper : R_cap.map.faceStep (R_cap.map.faceStep (R_cap.map.faceStep r)) = r := by
        have := R_cap.map.faceStep_iterate_faceLength r
        rwa [hfl3] at this
      have hrev : ∀ (z : Fin R_cap.map.F) (x y : ℕ),
          R_cap.map.lab z = some x → R_cap.map.lab (R_cap.map.t0 z) = some y →
          R_cap.map.lab (R_cap.map.t0 z) = some y ∧ R_cap.map.lab (R_cap.map.t0 (R_cap.map.t0 z)) = some x :=
        fun z x y hx hy => ⟨hy, by rw [hMv.1.t0_t0]; exact hx⟩
      have he01 : R_cap.map.lab (R_cap.map.t0 r) = some (c.ports[1]'(by wr_omega)) :=
        hstep_edge r _ _ hlab0 hlab1
      have he12 : R_cap.map.lab (R_cap.map.t0 (R_cap.map.faceStep r)) = some (c.ports[2]'(by wr_omega)) :=
        hstep_edge _ _ _ hlab1 hlab2
      have he20 : R_cap.map.lab (R_cap.map.t0 (R_cap.map.faceStep (R_cap.map.faceStep r))) = some (c.ports[0]'(by wr_omega)) :=
        hstep_edge _ _ _ hlab2 (by rw [hper]; exact hlab0)
      have hcases : (iu = 0 ∧ iv = 1) ∨ (iu = 1 ∧ iv = 0) ∨ (iu = 1 ∧ iv = 2) ∨
          (iu = 2 ∧ iv = 1) ∨ (iu = 2 ∧ iv = 0) ∨ (iu = 0 ∧ iv = 2) := by wr_omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨r, hlab0, he01⟩
      · exact ⟨R_cap.map.t0 r, hrev r _ _ hlab0 he01⟩
      · exact ⟨R_cap.map.faceStep r, hlab1, he12⟩
      · exact ⟨R_cap.map.t0 (R_cap.map.faceStep r), hrev _ _ _ hlab1 he12⟩
      · exact ⟨R_cap.map.faceStep (R_cap.map.faceStep r), hlab2, he20⟩
      · exact ⟨R_cap.map.t0 (R_cap.map.faceStep (R_cap.map.faceStep r)), hrev _ _ _ hlab2 he20⟩
  rcases hadj with ⟨hne, huB, hvB, hdir | ⟨x, hx, y, hy, hreach, hxu, hyv⟩⟩
  · obtain ⟨_, ed, hed, hend⟩ := hdir
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hed
    have hsym : s((D.G_cap_algo.edge ⟨j, hj⟩).1, (D.G_cap_algo.edge ⟨j, hj⟩).2) = s(u, v) := by
      change s((D.G_cap_algo.edges[j]'hj).1, (D.G_cap_algo.edges[j]'hj).2) = s(u, v)
      rw [hget]
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
    have h1B : (D.G_cap_algo.edge ⟨j, hj⟩).1 ∈ B_cap := by
      have : (D.G_cap_algo.edge ⟨j, hj⟩).1 ∈ s(u, v) := hsym ▸ Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp this with rfl | rfl <;> assumption
    have h2B : (D.G_cap_algo.edge ⟨j, hj⟩).2 ∈ B_cap := by
      have : (D.G_cap_algo.edge ⟨j, hj⟩).2 ∈ s(u, v) := hsym ▸ Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp this with rfl | rfl <;> assumption
    obtain ⟨idx, hta, _⟩ := hDCS.2.2.2 s(u, v) ⟨⟨j, hj⟩, h1B, h2B, hsym⟩
    have hc := List.getElem_mem idx.2
    have hnd := (hR_rend.2.2.2.2.1 _ hc).1
    have hlen : R_cap.cells[idx].ports.length ≤ 3 := by
      rw [Fin.getElem_fin, ← List.toFinset_card_of_nodup hnd]
      have htf : R_cap.cells[idx].ports.toFinset = {u, v} := by
        ext w; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        exact (hta.1 w).trans Sym2.mem_iff
      rw [← Fin.getElem_fin, htf]; exact le_trans (Finset.card_le_two) (by wr_omega)
    exact hfrom_cell _ hc hlen (hta.1 u |>.mpr (Sym2.mem_mk_left _ _))
      (hta.1 v |>.mpr (Sym2.mem_mk_right _ _)) hne
  · let N := omittedCompNbrs D.G_cap_algo B_cap x
    obtain ⟨idx, hcg, _⟩ := hDCS.2.2.1 N ⟨x, hx.1, hx.2, rfl⟩
    have hc := List.getElem_mem idx.2
    have hnd := (hR_rend.2.2.2.2.1 _ hc).1
    have hN3 : N.card ≤ 3 := Nat.lt_succ_iff.mp (hBG.1.2.2.1 x hx.1 hx.2)
    have hlen : R_cap.cells[idx].ports.length ≤ 3 := by
      rw [Fin.getElem_fin, ← List.toFinset_card_of_nodup hnd, ← Fin.getElem_fin, hcg.1]; exact hN3
    have huN : u ∈ N := (mem_omittedCompNbrs_iff hx).mpr ⟨huB, x, hx, .refl _, hxu⟩
    have hvN : v ∈ N := (mem_omittedCompNbrs_iff hx).mpr ⟨hvB, y, hy, hreach, hyv⟩
    exact hfrom_cell _ hc hlen (List.mem_toFinset.mp (hcg.1.symm ▸ huN))
      (List.mem_toFinset.mp (hcg.1.symm ▸ hvN)) hne

/-- Transport of `omittedCompNbrs` between `D.G_cap_algo` (on `B_cap`) and `I.G_cap` (on `B_I`). -/
theorem omittedCompNbrs_transport (D : LiftInputData) (hD : D.IsValid) {B_cap : Finset ℕ}
    (hBG : DiskBagGuarantees D.S_cap_algo B_cap) {w : ℕ}
    (hw_act : D.IsActiveAlgoVert hD w) (hw_notB : w ∉ B_cap) :
    let I := D.toLiftInput hD
    let B_I := B_cap.image (D.psiFromAlgo hD)
    (omittedCompNbrs D.G_cap_algo B_cap w).image (D.psiFromAlgo hD) =
      omittedCompNbrs I.G_cap B_I (D.psiFromAlgo hD w) := by
  classical
  let I := D.toLiftInput hD
  let B_I := B_cap.image (D.psiFromAlgo hD)
  obtain ⟨hinv_B, hinv_BI, _, _, _, _, _⟩ := D.disk_bag_transport hD hBG
  have hw_lt_algo : w < D.G_cap_algo.n := by
    have : D.G_cap_algo.n = D.nCap := rfl
    rw [this]
    rcases hw_act with h1 | ⟨_, h2, _⟩
    · unfold nCap baseG at *; wr_omega
    · exact h2
  have hw_lt_I : D.psiFromAlgo hD w < I.G_cap.n := D.psiFromAlgo_lt_G_cap hD hw_act
  have hw_notBI : D.psiFromAlgo hD w ∉ B_I := fun hm => by
    have h1 := (hinv_BI _ hm).1
    rw [D.psiToAlgo_psiFromAlgo hD hw_act] at h1
    exact hw_notB h1
  have hwalk_from : ∀ {a b : ℕ} (q : D.G_cap_algo.adj.Walk a b),
      ∃ q' : I.G_cap.adj.Walk (D.psiFromAlgo hD a) (D.psiFromAlgo hD b),
        q'.support = q.support.map (D.psiFromAlgo hD) := by
    intro a b q
    induction q with
    | nil => exact ⟨.nil, rfl⟩
    | cons h1 _ ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨.cons (D.G_cap_algo_adj_psiFromAlgo hD h1) q', by simp [hq']⟩
  have hwalk_to : ∀ {a b : ℕ} (q : I.G_cap.adj.Walk a b), a < I.G_cap.n →
      ∃ q' : D.G_cap_algo.adj.Walk (D.psiToAlgo hD a) (D.psiToAlgo hD b),
        q'.support = q.support.map (D.psiToAlgo hD) := by
    intro a b q ha
    induction q with
    | nil => exact ⟨.nil, rfl⟩
    | @cons x y _ hxy _ ih =>
      have hy : y < I.G_cap.n := (I.G_cap_isValid.adj_lt hxy).2
      obtain ⟨q', hq'⟩ := ih hy
      exact ⟨.cons ((D.G_cap_algo_adj_psiToAlgo_iff hD ha hy).mpr hxy) q', by simp [hq']⟩
  ext u
  rw [Finset.mem_image, mem_omittedCompNbrs_iff ⟨hw_lt_I, hw_notBI⟩]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_omittedCompNbrs_iff ⟨hw_lt_algo, hw_notB⟩] at hv
    obtain ⟨hvB, y, hy, ⟨p⟩, hyv⟩ := hv
    have hy_act : D.IsActiveAlgoVert hD y := (D.G_cap_algo_adj_active hD hyv).1
    let pG := p.map (SimpleGraph.Embedding.induce _).toHom
    obtain ⟨q, hq⟩ := hwalk_from pG
    have hq_off : ∀ z ∈ q.support, z ∈ {t : ℕ | t < I.G_cap.n ∧ t ∉ B_I} := by
      intro z hz
      rw [hq, List.mem_map] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      obtain ⟨⟨t', ht'⟩, _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ p ▸ ht)
      have ht'_act : D.IsActiveAlgoVert hD t' := by
        cases hp0 : p with
        | nil => simp [pG, hp0] at ht; subst ht; exact hw_act
        | cons hstep _ =>
          have hinc : ∀ {r s : ℕ} (ww : D.G_cap_algo.adj.Walk r s), ¬ ww.Nil →
              ∀ c ∈ ww.support, ∃ y', D.G_cap_algo.adj.Adj c y' := by
            intro r s ww hnn c hc
            induction ww with
            | nil => exact (hnn .nil).elim
            | cons h1 tl iht =>
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact ⟨_, h1⟩
              · cases tl with
                | nil => simp at hc'; subst hc'; exact ⟨_, h1.symm⟩
                | cons _ _ => exact iht (fun h => by cases h) hc'
          obtain ⟨y', hy'⟩ := hinc pG (by simp [pG, hp0]; intro h; cases h) t' ht
          exact (D.G_cap_algo_adj_active hD hy').1
      exact ⟨D.psiFromAlgo_lt_G_cap hD ht'_act, fun hm => by
        have h1 : D.psiToAlgo hD (D.psiFromAlgo hD t') ∈ B_cap := (hinv_BI _ hm).1
        rw [D.psiToAlgo_psiFromAlgo hD ht'_act] at h1
        exact ht'.2 h1⟩
    exact ⟨Finset.mem_image_of_mem _ hvB, D.psiFromAlgo hD y,
      ⟨D.psiFromAlgo_lt_G_cap hD hy_act, fun hm => by
        have h1 := (hinv_BI _ hm).1
        rw [D.psiToAlgo_psiFromAlgo hD hy_act] at h1
        exact hy.2 h1⟩,
      ⟨q.induce _ hq_off⟩, D.G_cap_algo_adj_psiFromAlgo hD hyv⟩
  · rintro ⟨huBI, y, hy, ⟨p⟩, hyu⟩
    have hu_lt : u < I.G_cap.n := (I.G_cap_isValid.adj_lt hyu).2
    refine ⟨D.psiToAlgo hD u, ?_, (hinv_BI u huBI).2⟩
    rw [mem_omittedCompNbrs_iff ⟨hw_lt_algo, hw_notB⟩]
    let pG := p.map (SimpleGraph.Embedding.induce _).toHom
    obtain ⟨q, hq⟩ := hwalk_to pG hw_lt_I
    have hq_off : ∀ z ∈ q.support, z ∈ {t : ℕ | t < D.G_cap_algo.n ∧ t ∉ B_cap} := by
      intro z hz
      rw [hq, List.mem_map] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      obtain ⟨⟨t', ht'⟩, _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ p ▸ ht)
      exact ⟨D.psiToAlgo_lt_nCap hD ht'.1, fun hm =>
        ht'.2 (Finset.mem_image.mpr ⟨_, hm, D.psiFromAlgo_psiToAlgo hD ht'.1⟩)⟩
    have hq' : (D.G_cap_algo.adj.induce {t : ℕ | t < D.G_cap_algo.n ∧ t ∉ B_cap}).Walk
        ⟨w, hw_lt_algo, hw_notB⟩ ⟨D.psiToAlgo hD y, D.psiToAlgo_lt_nCap hD hy.1, fun hm =>
          hy.2 (Finset.mem_image.mpr ⟨_, hm, D.psiFromAlgo_psiToAlgo hD hy.1⟩)⟩ :=
      (q.induce _ hq_off).copy (Subtype.ext (D.psiToAlgo_psiFromAlgo hD hw_act)) rfl
    exact ⟨(hinv_BI u huBI).1, D.psiToAlgo hD y,
      ⟨D.psiToAlgo_lt_nCap hD hy.1, fun hm =>
        hy.2 (Finset.mem_image.mpr ⟨_, hm, D.psiFromAlgo_psiToAlgo hD hy.1⟩)⟩,
      ⟨hq'⟩, (D.G_cap_algo_adj_psiToAlgo_iff hD hy.1 hu_lt).mpr hyu⟩

/-- Exact equivalence between Phase 2's mark array `isMarkAlgo` on `B_cap \ C'` and `IsMark I M`
(where `M` is built from `B_I = B_cap.image psiFromAlgo` by `build_mixed_cylinder_of_bag`). -/
theorem isMarkAlgo_iff (D : LiftInputData) (hD : D.IsValid) {B_cap : Finset ℕ}
    {R_cap : Rendition} (hBG : DiskBagGuarantees D.S_cap_algo B_cap)
    (hR_rend : R_cap.IsRendition D.S_cap_algo)
    (hDCS : DiskCellStructure D.S_cap_algo B_cap R_cap)
    (M : MixedCylinder (D.toLiftInput hD))
    (hM_bag : M.B_cap = B_cap.image (D.psiFromAlgo hD))
    (hM_cells : ∀ i : Fin M.R_M.cells.length, i.1 ≠ M.R_M.center →
      (∀ w ∈ M.R_M.cells[i].verts, w ∉ M.V_ext →
        ¬ (w ∈ (D.toLiftInput hD).C' ∨ (w < D.J.n ∧ ∃ j : Fin (D.toLiftInput hD).kExt,
          ∃ x < ((D.toLiftInput hD).PJext j).graph.n,
            (D.toLiftInput hD).A_J.emb (D.toLiftInput hD).extList[j] x = w ∧ w ∉ D.R)) →
        omittedCompNbrs (D.toLiftInput hD).G_cap (B_cap.image (D.psiFromAlgo hD)) w =
          M.R_M.cells[i].ports.toFinset) ∧
      (∀ j ∈ M.R_M.cells[i].edges, ∃ h : j < (D.toLiftInput hD).M_graph.m,
        (((D.toLiftInput hD).M_graph.edge ⟨j, h⟩).1 ∉ M.V_ext ∧
          omittedCompNbrs (D.toLiftInput hD).G_cap (B_cap.image (D.psiFromAlgo hD))
            ((D.toLiftInput hD).M_graph.edge ⟨j, h⟩).1 = M.R_M.cells[i].ports.toFinset) ∨
        (((D.toLiftInput hD).M_graph.edge ⟨j, h⟩).2 ∉ M.V_ext ∧
          omittedCompNbrs (D.toLiftInput hD).G_cap (B_cap.image (D.psiFromAlgo hD))
            ((D.toLiftInput hD).M_graph.edge ⟨j, h⟩).2 = M.R_M.cells[i].ports.toFinset) ∨
        M.R_M.cells[i].ports.toFinset =
          {((D.toLiftInput hD).M_graph.edge ⟨j, h⟩).1, ((D.toLiftInput hD).M_graph.edge ⟨j, h⟩).2}))
    {v : ℕ} (hvB : v ∈ B_cap) (hv_notC' : v ∉ D.C') :
    D.isMarkAlgo R_cap v = true ↔ IsMark (D.toLiftInput hD) M (D.psiFromAlgo hD v) := by
  classical
  let I := D.toLiftInput hD
  let B_I := B_cap.image (D.psiFromAlgo hD)
  obtain ⟨hinv_B, hinv_BI, _, _, _, _, _⟩ := D.disk_bag_transport hD hBG
  have hv_act : D.IsActiveAlgoVert hD v := D.mem_B_cap_active hD hBG hvB
  have hv_BI : D.psiFromAlgo hD v ∈ B_I := Finset.mem_image_of_mem _ hvB
  have hv_Vext : D.psiFromAlgo hD v ∈ M.V_ext := by
    refine Finset.mem_sdiff.mpr ⟨hM_bag ▸ hv_BI, fun hC' => hv_notC' ?_⟩
    have hlt : D.psiFromAlgo hD v < D.baseG := by
      have := (I.mem_C'_iff.mp (List.mem_toFinset.mp hC')).2
      unfold baseG mC; rw [D.C_eq hD]; exact this
    have heq : v = D.psiFromAlgo hD v := by
      calc v = D.psiToAlgo hD (D.psiFromAlgo hD v) := (hinv_B v hvB).symm
        _ = D.psiFromAlgo hD v := D.psiToAlgo_of_lt_baseG hD hlt
    rw [heq, D.C'_eq hD]; exact List.mem_toFinset.mp hC'
  have hlt_J_id : ∀ x, x < D.J.n → D.psiFromAlgo hD x = x := fun x hx =>
    D.psiFromAlgo_of_lt_baseG hD (by unfold baseG; wr_omega)
  have hlt_J_to : ∀ x, x < D.J.n → D.psiToAlgo hD x = x := fun x hx =>
    D.psiToAlgo_of_lt_baseG hD (by unfold baseG; wr_omega)
  have hrem_lt_J : ∀ i : Fin I.k, ∀ x ∈ remVerts I i, x < D.J.n := by
    rintro i x ⟨y, hy, rfl⟩; exact I.A_J.emb_lt i y hy
  -- Helper: if `w < D.J.n`, `w ∉ B_cap`, `w ∈ remVerts I i`, `¬ ext i`, and `v ∈ omittedCompNbrs D.G_cap_algo B_cap w`,
  -- then `IsMark I M (psiFromAlgo v)` holds!
  have hcomp_to_mark : ∀ (w : ℕ) (i : Fin I.k), ¬ I.IsExteriorPiece i →
      w ∈ remVerts I i → w ∉ B_cap → v ∈ omittedCompNbrs D.G_cap_algo B_cap w →
      IsMark I M (D.psiFromAlgo hD v) := by
    intro w i hrem hw_rem hw_notB hvN
    have hwJ : w < D.J.n := hrem_lt_J i w hw_rem
    have hw_act : D.IsActiveAlgoVert hD w := Or.inl (by unfold baseG; wr_omega)
    have hw_id : D.psiFromAlgo hD w = w := hlt_J_id w hwJ
    have hvI_N : D.psiFromAlgo hD v ∈ omittedCompNbrs I.G_cap B_I w := by
      rw [← hw_id, ← D.omittedCompNbrs_transport hD hBG hw_act hw_notB]
      exact Finset.mem_image_of_mem _ hvN
    have hw_notcH : w ∉ I.cH.verts := by
      intro hwcH
      have hw_notC : w ∉ I.C := fun hC => hw_notB ((D.disk_bag_transport hD hBG).2.2.2.2.1 w (D.C_eq hD ▸ hC))
      have hw_ltI : w < I.G_cap.n := hw_id ▸ D.psiFromAlgo_lt_G_cap hD hw_act
      have hw_notBI : w ∉ B_I := fun hm => hw_notB (by
        have h1 := (hinv_BI w hm).1; rwa [hlt_J_to w hwJ] at h1)
      obtain ⟨_, y, _, ⟨p⟩, hy⟩ := (mem_omittedCompNbrs_iff ⟨hw_ltI, hw_notBI⟩).mp hvI_N
      have hinc : ∃ z, I.G_cap.adj.Adj w z := by
        cases p with
        | nil => exact ⟨_, hy⟩
        | cons h1 _ => exact ⟨_, h1⟩
      obtain ⟨z, _, ed, hed, hend⟩ := hinc
      have ⟨h1, h2⟩ := I.cH_interior_not_in_G_cap_edge hwcH hw_notC hed
      rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact h1 rfl
      · exact h2 rfl
    have hw_ltM : w < I.M_graph.n := by
      rw [← I.G_cap_n_eq_M_graph_n]; exact hw_id ▸ D.psiFromAlgo_lt_G_cap hD hw_act
    have hw_notNode : ¬ M.R_M.map.IsNode w := fun hN => by
      have hV := (M.hRM_nodes w).mp hN
      have hB : w ∈ B_I := by
        have h1 : w ∈ M.B_cap := (Finset.mem_sdiff.mp hV).1
        rwa [hM_bag] at h1
      have h1 := (hinv_BI w hB).1
      rw [hlt_J_to w hwJ] at h1; exact hw_notB h1
    rcases M.hRM_rend.2.2.2.2.2.2.2.2.2.1 w hw_ltM with hN | ⟨cM, hcM, hwcM⟩
    · exact (hw_notNode hN).elim
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hcM
      have hne_c : idx ≠ M.R_M.center := fun h => by
        subst h; rw [M.hRM_vortex.2.1] at hwcM; exact hw_notcH hwcM
      have hw_notVext : w ∉ M.V_ext := fun hV => hw_notNode ((M.hRM_nodes w).mpr hV)
      have hw_notDummy : ¬ (w ∈ I.C' ∨ (w < D.J.n ∧ ∃ j : Fin I.kExt,
          ∃ x < (I.PJext j).graph.n, I.A_J.emb I.extList[j] x = w ∧ w ∉ D.R)) := by
        rintro (hC' | ⟨_, j, x, hx, hxw, hwR⟩)
        · have h1 := (I.mem_C'_iff.mp hC').1
          have h2 : I.J.n = D.J.n := rfl
          wr_omega
        · obtain ⟨y, hy, hyw⟩ := hw_rem
          have hne_i : I.extList[j] ≠ i := fun h =>
            hrem (h ▸ (I.mem_extList_iff _).mp (List.getElem_mem j.2))
          exact hwR (hxw ▸ I.A_J.private_disjoint _ _ hne_i x hx y hy (hxw.trans hyw.symm))
      have hN_eq : omittedCompNbrs I.G_cap B_I w = (M.R_M.cells[idx]'hidx).ports.toFinset :=
        (hM_cells ⟨idx, hidx⟩ hne_c).1 w hwcM hw_notVext hw_notDummy
      have hv_port : D.psiFromAlgo hD v ∈ (M.R_M.cells[idx]'hidx).ports :=
        List.mem_toFinset.mp (hN_eq ▸ hvI_N)
      have hw_notPort : w ∉ (M.R_M.cells[idx]'hidx).ports := fun hp =>
        hw_notNode (by
          have hsub := (M.hRM_rend.2.2.2.2.1 _ (List.getElem_mem hidx)).2.1
          obtain ⟨r, _, pos, _, _, hlp⟩ := (M.hRM_rend.2.2.2.2.1 _ (List.getElem_mem hidx)).2.2.2.2
          obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp
          exact ⟨_, hlp ⟨t, ht⟩⟩)
      exact Or.inr (Or.inr ⟨⟨idx, hidx⟩, hne_c, hv_port, i, hrem, Or.inr ⟨w, hwcM, hw_rem, hw_notPort⟩⟩)
  simp only [isMarkAlgo, decide_eq_true_eq]
  constructor
  · rintro (hvC | hvRem | ⟨c, hc, hmeets, hv_port⟩)
    · have hv_lt : v < D.J.n := I.C_lt (D.C_eq hD ▸ hvC)
      rw [hlt_J_id v hv_lt]; exact Or.inl (D.C_eq hD ▸ hvC)
    · obtain ⟨i, hrem, hv_rem⟩ := (D.isRemVAlgo_eq_true_iff hD v).mp hvRem
      have hv_lt : v < D.J.n := hrem_lt_J i v hv_rem
      rw [hlt_J_id v hv_lt]; exact Or.inr (Or.inl ⟨i, hrem, hv_rem⟩)
    · simp only [cellMeetsRemAlgo, decide_eq_true_eq] at hmeets
      rcases hmeets with ⟨e, he_c, hk1⟩ | ⟨w, hw_c, hw_rem_b, hw_notP⟩
      · have he_lt : e < D.G_cap_algo.m := (hR_rend.2.2.2.2.2.2.2.1 c hc e he_c).1
        obtain ⟨eJ, i, f, hrem, _, hf, _, hedge_eq⟩ := (D.capKind_eq_one_spec hD).1 ⟨e, he_lt⟩ hk1
        have h1_rem : (D.G_cap_algo.edge ⟨e, he_lt⟩).1 ∈ remVerts I i := by
          rw [hedge_eq, ← hf]
          change (I.J.edge (I.A_J.pieceEdge i f)).1 ∈ remVerts I i
          rw [I.A_J.pieceEdge_eq]
          exact ⟨((I.P_J i).graph.edge f).1, ((I.P_J i).valid _ (List.getElem_mem f.2)).1, rfl⟩
        have h2_rem : (D.G_cap_algo.edge ⟨e, he_lt⟩).2 ∈ remVerts I i := by
          rw [hedge_eq, ← hf]
          change (I.J.edge (I.A_J.pieceEdge i f)).2 ∈ remVerts I i
          rw [I.A_J.pieceEdge_eq]
          exact ⟨((I.P_J i).graph.edge f).2, ((I.P_J i).valid _ (List.getElem_mem f.2)).2, rfl⟩
        rcases hDCS.2.1 c hc with ⟨N, _, hcg⟩ | ⟨sym, _, hta⟩
        · obtain ⟨h_lt, h1 | h2⟩ := (hcg.2.2 e).mp he_c
          · exact hcomp_to_mark _ i hrem h1_rem h1.1 (h1.2.symm ▸ (hcg.1 ▸ List.mem_toFinset.mpr hv_port))
          · exact hcomp_to_mark _ i hrem h2_rem h2.1 (h2.2.symm ▸ (hcg.1 ▸ List.mem_toFinset.mpr hv_port))
        · obtain ⟨h_lt, hsym⟩ := (hta.2.2 e).mp he_c
          have hv_mem : v ∈ s((D.G_cap_algo.edge ⟨e, h_lt⟩).1, (D.G_cap_algo.edge ⟨e, h_lt⟩).2) :=
            hsym.symm ▸ (hta.1 v).mp hv_port
          rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
          · rw [hlt_J_id _ (hrem_lt_J i _ h1_rem)]; exact Or.inr (Or.inl ⟨i, hrem, h1_rem⟩)
          · rw [hlt_J_id _ (hrem_lt_J i _ h2_rem)]; exact Or.inr (Or.inl ⟨i, hrem, h2_rem⟩)
      · obtain ⟨i, hrem, hw_rem⟩ := (D.isRemVAlgo_eq_true_iff hD w).mp hw_rem_b
        have hw_notB : w ∉ B_cap := fun hwB =>
          hw_notP (hR_rend.2.2.2.2.2.2.2.2.2.2.1 c hc w hw_c ((hDCS.1 w).mpr hwB))
        rcases hDCS.2.1 c hc with ⟨N, _, hcg⟩ | ⟨sym, _, hta⟩
        · rcases (hcg.2.1 w).mp hw_c with hwN | ⟨_, _, hNw⟩
          · exact (hw_notP (List.mem_toFinset.mp (hcg.1.symm ▸ hwN))).elim
          · exact hcomp_to_mark w i hrem hw_rem hw_notB (hNw.symm ▸ (hcg.1 ▸ List.mem_toFinset.mpr hv_port))
        · exact (hw_notP ((hta.1 w).mpr ((hta.2.1 w).mp hw_c))).elim
  · rintro (hvC | ⟨i, hrem, hv_rem⟩ | ⟨idx, hidx_ne, hv_port, i, hrem, hmeets⟩)
    · have hv_lt : D.psiFromAlgo hD v < D.J.n := I.C_lt hvC
      have hv_eq : v = D.psiFromAlgo hD v := by
        calc v = D.psiToAlgo hD (D.psiFromAlgo hD v) := (hinv_B v hvB).symm
          _ = D.psiFromAlgo hD v := hlt_J_to _ hv_lt
      exact Or.inl (by rw [D.C_eq hD, hv_eq]; exact hvC)
    · have hv_lt : D.psiFromAlgo hD v < D.J.n := hrem_lt_J i _ hv_rem
      have hv_eq : v = D.psiFromAlgo hD v := by
        calc v = D.psiToAlgo hD (D.psiFromAlgo hD v) := (hinv_B v hvB).symm
          _ = D.psiFromAlgo hD v := hlt_J_to _ hv_lt
      exact Or.inr (Or.inl ((D.isRemVAlgo_eq_true_iff hD v).mpr ⟨i, hrem, hv_eq ▸ hv_rem⟩))
    · -- Helper: if `w < D.J.n`, `w ∉ B_I`, `w ∈ remVerts I i`, and `omittedCompNbrs I.G_cap B_I w = M.R_M.cells[idx].ports.toFinset`,
      -- then `R_cap`'s `IsCompGroupCell` for `omittedCompNbrs D.G_cap_algo B_cap w` has `v` as a
      -- terminal and meets piece `i`!
      have hfrom_off : ∀ w, w ∈ remVerts I i → w ∉ M.V_ext →
          omittedCompNbrs I.G_cap B_I w = M.R_M.cells[idx].ports.toFinset →
          v ∈ D.C ∨ D.isRemVAlgo v = true ∨
            ∃ c ∈ R_cap.cells, D.cellMeetsRemAlgo c = true ∧ v ∈ c.ports := by
        intro w hw_rem hw_notV hNw
        have hwJ : w < D.J.n := hrem_lt_J i w hw_rem
        have hw_act : D.IsActiveAlgoVert hD w := Or.inl (by unfold baseG; wr_omega)
        have hw_id : D.psiFromAlgo hD w = w := hlt_J_id w hwJ
        have hw_notB : w ∉ B_cap := fun hwB => hw_notV (Finset.mem_sdiff.mpr
          ⟨hM_bag ▸ (hw_id ▸ Finset.mem_image_of_mem _ hwB), fun hC' => by
            have h1 := (I.mem_C'_iff.mp (List.mem_toFinset.mp hC')).1
            have h2 : I.J.n = D.J.n := rfl
            wr_omega⟩)
        have hw_lt_algo : w < D.G_cap_algo.n := by
          change w < D.J.n + D.mC + D.G.n; wr_omega
        let N_algo := omittedCompNbrs D.G_cap_algo B_cap w
        obtain ⟨cIdx, hcg, _⟩ := hDCS.2.2.1 N_algo ⟨w, hw_lt_algo, hw_notB, rfl⟩
        have hv_in_N : v ∈ N_algo := by
          have hvI_in : D.psiFromAlgo hD v ∈ N_algo.image (D.psiFromAlgo hD) := by
            rw [D.omittedCompNbrs_transport hD hBG hw_act hw_notB, hw_id, hNw]
            exact List.mem_toFinset.mpr hv_port
          obtain ⟨v', hv'N, hv'eq⟩ := Finset.mem_image.mp hvI_in
          have hv'B : v' ∈ B_cap := (mem_omittedCompNbrs_iff ⟨hw_lt_algo, hw_notB⟩).mp hv'N |>.1
          have hvv' : v' = v := by
            calc v' = D.psiToAlgo hD (D.psiFromAlgo hD v') := (hinv_B v' hv'B).symm
              _ = D.psiToAlgo hD (D.psiFromAlgo hD v) := congrArg _ hv'eq
              _ = v := hinv_B v hvB
          exact hvv' ▸ hv'N
        right; right
        refine ⟨R_cap.cells[cIdx], List.getElem_mem cIdx.2, ?_,
          List.mem_toFinset.mp (hcg.1.symm ▸ hv_in_N)⟩
        simp only [cellMeetsRemAlgo, decide_eq_true_eq]
        right
        refine ⟨w, (hcg.2.1 w).mpr (Or.inr ⟨hw_lt_algo, hw_notB, rfl⟩),
          (D.isRemVAlgo_eq_true_iff hD w).mpr ⟨i, hrem, hw_rem⟩, fun hwp => hw_notB ?_⟩
        have hwN : w ∈ N_algo := hcg.1 ▸ List.mem_toFinset.mpr hwp
        exact (mem_omittedCompNbrs_iff ⟨hw_lt_algo, hw_notB⟩).mp hwN |>.1
      rcases hmeets with ⟨j, hj_e, hlt_kept, f, hf⟩ | ⟨w, hw_c, hw_rem, hw_notP⟩
      · have hlt_kept' : j < (List.filter I.keepMEdge (List.finRange I.J.m)).length := hlt_kept
        have hf' : I.A_J.pieceEdge i f = (List.filter I.keepMEdge (List.finRange I.J.m))[j]'hlt_kept' := hf
        obtain ⟨hj_lt, hcase1 | hcase2 | hpair⟩ := (hM_cells idx hidx_ne).2 j hj_e
        · have h1_rem : (I.M_graph.edge ⟨j, hj_lt⟩).1 ∈ remVerts I i := by
            rw [I.M_graph_edge_of_lt_kept ⟨j, hj_lt⟩ hlt_kept', ← hf', I.A_J.pieceEdge_eq]
            exact ⟨((I.P_J i).graph.edge f).1, ((I.P_J i).valid _ (List.getElem_mem f.2)).1, rfl⟩
          exact hfrom_off _ h1_rem hcase1.1 hcase1.2
        · have h2_rem : (I.M_graph.edge ⟨j, hj_lt⟩).2 ∈ remVerts I i := by
            rw [I.M_graph_edge_of_lt_kept ⟨j, hj_lt⟩ hlt_kept', ← hf', I.A_J.pieceEdge_eq]
            exact ⟨((I.P_J i).graph.edge f).2, ((I.P_J i).valid _ (List.getElem_mem f.2)).2, rfl⟩
          exact hfrom_off _ h2_rem hcase2.1 hcase2.2
        · have hv_mem : D.psiFromAlgo hD v ∈
              ({(I.M_graph.edge ⟨j, hj_lt⟩).1, (I.M_graph.edge ⟨j, hj_lt⟩).2} : Finset ℕ) :=
            hpair ▸ List.mem_toFinset.mpr hv_port
          have hv_rem : D.psiFromAlgo hD v ∈ remVerts I i := by
            rw [I.M_graph_edge_of_lt_kept ⟨j, hj_lt⟩ hlt_kept', ← hf', I.A_J.pieceEdge_eq] at hv_mem
            rcases Finset.mem_insert.mp hv_mem with h1 | h2
            · exact ⟨_, ((I.P_J i).valid _ (List.getElem_mem f.2)).1, h1.symm⟩
            · exact ⟨_, ((I.P_J i).valid _ (List.getElem_mem f.2)).2, (Finset.mem_singleton.mp h2).symm⟩
          have hv_lt : D.psiFromAlgo hD v < D.J.n := hrem_lt_J i _ hv_rem
          have hv_eq : v = D.psiFromAlgo hD v := by
            calc v = D.psiToAlgo hD (D.psiFromAlgo hD v) := (hinv_B v hvB).symm
              _ = D.psiFromAlgo hD v := hlt_J_to _ hv_lt
          exact Or.inr (Or.inl ((D.isRemVAlgo_eq_true_iff hD v).mpr ⟨i, hrem, hv_eq ▸ hv_rem⟩))
      · have hw_notV : w ∉ M.V_ext := fun hwV =>
          hw_notP (M.hRM_rend.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx.2) w hw_c
            ((M.hRM_nodes w).mpr hwV))
        have hw_notDummy : ¬ (w ∈ I.C' ∨ (w < D.J.n ∧ ∃ j : Fin I.kExt,
            ∃ x < (I.PJext j).graph.n, I.A_J.emb I.extList[j] x = w ∧ w ∉ D.R)) := by
          rintro (hC' | ⟨_, j, x, hx, hxw, hwR⟩)
          · have h1 := (I.mem_C'_iff.mp hC').1
            have h2 : w < I.J.n := hrem_lt_J i w hw_rem
            wr_omega
          · obtain ⟨y, hy, hyw⟩ := hw_rem
            have hne_i : I.extList[j] ≠ i := fun h =>
              hrem (h ▸ (I.mem_extList_iff _).mp (List.getElem_mem j.2))
            exact hwR (hxw ▸ I.A_J.private_disjoint _ _ hne_i x hx y hy (hxw.trans hyw.symm))
        exact hfrom_off w hw_rem hw_notV ((hM_cells idx hidx_ne).1 w hw_c hw_notV hw_notDummy)

/-- Every marked vertex `m ∈ B_cap \ C'` connects to some `c₀ ∈ D.C` by a walk in
`setTorso D.G_cap_algo B_cap` staying inside `B_cap \ C'` and `isMarkAlgo = true`. -/
theorem marks_connected_in_Rcap (D : LiftInputData) (hD : D.IsValid) {B_cap : Finset ℕ}
    {R_cap : Rendition} (hBG : DiskBagGuarantees D.S_cap_algo B_cap)
    (hR_rend : R_cap.IsRendition D.S_cap_algo)
    (hDCS : DiskCellStructure D.S_cap_algo B_cap R_cap)
    {m : ℕ} (hmB : m ∈ B_cap) (hm_notC' : m ∉ D.C') (hm_mark : D.isMarkAlgo R_cap m = true) :
    ∃ c₀ ∈ D.C, ∃ q : (setTorso D.G_cap_algo B_cap).Walk m c₀,
      ∀ x ∈ q.support, x ∈ B_cap ∧ x ∉ D.C' ∧ D.isMarkAlgo R_cap x = true := by
  let I := D.toLiftInput hD
  obtain ⟨hinv_B, hinv_BI, hBI_link, hBI_4, _, _, htorso_iff⟩ := D.disk_bag_transport hD hBG
  obtain ⟨M, hM_bag, hM_cells⟩ := build_mixed_cylinder_of_bag I (B_cap.image (D.psiFromAlgo hD)) hBI_link hBI_4
  have hm_markI : IsMark I M (D.psiFromAlgo hD m) :=
    (D.isMarkAlgo_iff hD hBG hR_rend hDCS M hM_bag hM_cells hmB hm_notC').mp hm_mark
  have hmV : D.psiFromAlgo hD m ∈ M.V_ext := by
    refine Finset.mem_sdiff.mpr ⟨hM_bag ▸ Finset.mem_image_of_mem _ hmB, fun hC' => hm_notC' ?_⟩
    have hlt : D.psiFromAlgo hD m < D.baseG := by
      have := (I.mem_C'_iff.mp (List.mem_toFinset.mp hC')).2
      unfold baseG mC; rw [D.C_eq hD]; exact this
    have heq : m = D.psiFromAlgo hD m := by
      calc m = D.psiToAlgo hD (D.psiFromAlgo hD m) := (hinv_B m hmB).symm
        _ = D.psiFromAlgo hD m := D.psiToAlgo_of_lt_baseG hD hlt
    rw [heq, D.C'_eq hD]; exact List.mem_toFinset.mp hC'
  obtain ⟨c₀, hc₀C, qI, hqI⟩ := marks_connected_to_C I M hmV hm_markI
  have hlift : ∀ {a b : ℕ} (w : M.E_ext.Walk a b),
      a ∈ M.V_ext → (∀ x ∈ w.support, IsMark I M x) →
      ∃ q : (setTorso D.G_cap_algo B_cap).Walk (D.psiToAlgo hD a) (D.psiToAlgo hD b),
        ∀ x ∈ q.support, x ∈ B_cap ∧ x ∉ D.C' ∧ D.isMarkAlgo R_cap x = true := by
    intro a b w
    induction w with
    | @nil a =>
      intro haV hmk
      have haBI : a ∈ B_cap.image (D.psiFromAlgo hD) := hM_bag ▸ (Finset.mem_sdiff.mp haV).1
      have haB : D.psiToAlgo hD a ∈ B_cap := (hinv_BI a haBI).1
      have ha_notC' : D.psiToAlgo hD a ∉ D.C' := fun hC' => by
        have hlt : D.psiToAlgo hD a < D.baseG := by
          have := (I.mem_C'_iff.mp (D.C'_eq hD ▸ hC')).2
          unfold baseG mC; rw [D.C_eq hD]; exact this
        have ha_eq : a = D.psiToAlgo hD a := by
          calc a = D.psiFromAlgo hD (D.psiToAlgo hD a) := (hinv_BI a haBI).2.symm
            _ = D.psiToAlgo hD a := D.psiFromAlgo_of_lt_baseG hD hlt
        exact (Finset.mem_sdiff.mp haV).2 (List.mem_toFinset.mpr (ha_eq.symm ▸ (D.C'_eq hD ▸ hC')))
      have ha_mk : D.isMarkAlgo R_cap (D.psiToAlgo hD a) = true :=
        (D.isMarkAlgo_iff hD hBG hR_rend hDCS M hM_bag hM_cells haB ha_notC').mpr
          (by rw [(hinv_BI a haBI).2]; exact hmk a (by simp))
      exact ⟨.nil, fun x hx => by simp at hx; subst hx; exact ⟨haB, ha_notC', ha_mk⟩⟩
    | @cons u v _ huv rest ih =>
      intro _ hmk
      obtain ⟨huV, hvV, huvT⟩ := huv
      have huBI : u ∈ B_cap.image (D.psiFromAlgo hD) := hM_bag ▸ (Finset.mem_sdiff.mp huV).1
      have hvBI : v ∈ B_cap.image (D.psiFromAlgo hD) := hM_bag ▸ (Finset.mem_sdiff.mp hvV).1
      have hadj : (setTorso D.G_cap_algo B_cap).Adj (D.psiToAlgo hD u) (D.psiToAlgo hD v) :=
        (htorso_iff u huBI v hvBI).mpr (hM_bag ▸ huvT)
      obtain ⟨q', hq'⟩ := ih hvV (fun x hx => hmk x (List.mem_cons_of_mem _ hx))
      have huB : D.psiToAlgo hD u ∈ B_cap := (hinv_BI u huBI).1
      have hu_notC' : D.psiToAlgo hD u ∉ D.C' := fun hC' => by
        have hlt : D.psiToAlgo hD u < D.baseG := by
          have := (I.mem_C'_iff.mp (D.C'_eq hD ▸ hC')).2
          unfold baseG mC; rw [D.C_eq hD]; exact this
        have hu_eq : u = D.psiToAlgo hD u := by
          calc u = D.psiFromAlgo hD (D.psiToAlgo hD u) := (hinv_BI u huBI).2.symm
            _ = D.psiToAlgo hD u := D.psiFromAlgo_of_lt_baseG hD hlt
        exact (Finset.mem_sdiff.mp huV).2 (List.mem_toFinset.mpr (hu_eq.symm ▸ (D.C'_eq hD ▸ hC')))
      have hu_mk : D.isMarkAlgo R_cap (D.psiToAlgo hD u) = true :=
        (D.isMarkAlgo_iff hD hBG hR_rend hDCS M hM_bag hM_cells huB hu_notC').mpr
          (by rw [(hinv_BI u huBI).2]; exact hmk u (List.mem_cons_self ..))
      refine ⟨.cons hadj q', fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨huB, hu_notC', hu_mk⟩
      · exact hq' x hx'
  obtain ⟨q, hq⟩ := hlift qI hmV hqI
  have hc₀_lt : c₀ < D.baseG := by
    have h1 : c₀ < D.J.n := I.C_lt hc₀C
    unfold baseG; wr_omega
  have hq' := q.copy (hinv_B m hmB) (D.psiToAlgo_of_lt_baseG hD hc₀_lt)
  refine ⟨c₀, D.C_eq hD ▸ hc₀C, q.copy (hinv_B m hmB) (D.psiToAlgo_of_lt_baseG hD hc₀_lt),
    fun x hx => ?_⟩
  rw [SimpleGraph.Walk.support_copy] at hx; exact hq x hx

end LiftInputData

end

end MinorDecomp

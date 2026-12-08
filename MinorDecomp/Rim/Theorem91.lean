module

public import MinorDecomp.Rim.CollarWall
public import MinorDecomp.Rim.RimExists
public import MinorDecomp.Rim.MsoHelpers
public import MinorDecomp.Drivers.Contracts
import MinorDecomp.Rim.PlanarOps
import MinorDecomp.Bridge.Wagner
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 9.1 (Finding a vortex boundary) and the `FindRim` module contract

This file completes Section 9 ("Finding a vortex boundary in the reduced society") and the `FindRim`
module contract (Section 2, "Module contracts") of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

1. **Labelled residual graph `rimQueryLabelled`**: encodes a vertex-induced
   residual `F = (rimAugGraph J Ω)[V_F]` with vertex labels distinguishing surviving, original,
   society-society vertex, intact, outer-hub, and fresh-hub vertices, together with edge labels
   distinguishing surviving original copies, flagged boundary copies, outer-hub spokes, and
   fresh-hub spokes.
2. **Permitted-pair MSO₂ query `permittedPairFormula d`**: fixed MSO₂ formula
   selecting intact original vertices `W` and edge-copy sets `E_H, E_C` and verifying all
   permitted-pair conditions, including depth `≤ d` via interval cuts (Lemma 8.5) and exterior
   planarity via `K_5`/`K_{3,3}` minor exclusion (`wagnerStatement`), with exact equivalence
   `permittedPairFormula_sat_iff`.
3. **Clearing-sequence certification `theorem_9_1_clearing_sequence`**: combines Lemma 9.2, Lemma
   9.4, Claim 9.E, and `permittedPairFormula_sat_iff` to certify the entire sweep and final MSO₂
   read on original identifiers.
4. **Module contract `FindRimContract`**: Word-RAM specification `findRimSpec`,
   output structure `RimAnswer`, and contract proposition `FindRimContract`.
-/

namespace MinorDecomp

open MinorDecomp.Mso

/-! ## Part 1: Labelled residual graph for the final MSO₂ read -/

@[expose] public section

/-- Surviving edge indices `j < (rimAugGraph J Ω).m` whose both endpoints lie in `V_F`, in
increasing order. -/
noncomputable def survivingRimEdges (J : Graph) (Ω : List ℕ) (V_F : Finset ℕ) :
    List (Fin (rimAugGraph J Ω).m) :=
  open Classical in
  (List.finRange (rimAugGraph J Ω).m).filter fun j =>
    decide (((rimAugGraph J Ω).edge j).1 ∈ V_F ∧ ((rimAugGraph J Ω).edge j).2 ∈ V_F)

/-- Map a surviving edge number `k` in `rimQueryLabelled J Ω V_F` back to its original copy
identifier `< (rimAugGraph J Ω).m`. -/
noncomputable def rimQueryEdgeOrig (J : Graph) (Ω : List ℕ) (V_F : Finset ℕ) (k : ℕ) : ℕ :=
  if h : k < (survivingRimEdges J Ω V_F).length then
    ((survivingRimEdges J Ω V_F)[k]'h).1
  else 0

/-- Vertex label assignment (`Fin 7`) on `0, …, J.n + 1`:
* `0`: deleted / non-surviving (`v ≤ J.n`, `v ∉ V_F`),
* `1`: surviving original vertex (`v < J.n`), not intact, off `Ω`,
* `2`: surviving original vertex (`v < J.n`), not intact, on `Ω`,
* `3`: surviving original vertex (`v < J.n`), intact in `F_0`, off `Ω`,
* `4`: surviving original vertex (`v < J.n`), intact in `F_0`, on `Ω`,
* `5`: surviving outer hub (`v = J.n ∈ V_F`),
* `6`: fresh inner hub (`v = freshHub J = J.n + 1`). -/
noncomputable def rimQueryVLab (J : Graph) (Ω : List ℕ) (V_F : Finset ℕ) (v : ℕ) : ℕ :=
  open Classical in
  if v = freshHub J then 6
  else if v ∈ V_F then
    if v = outerHub J then 5
    else if ∀ u < (rimAugGraph J Ω).n, (rimAugGraph J Ω).adj.Adj v u → u ∈ V_F then
      if v ∈ Ω then 4 else 3
    else
      if v ∈ Ω then 2 else 1
  else 0

/-- Labelled residual graph for the final MSO₂ read of Theorem 9.1:
vertices `0, …, J.n + 1`, surviving edges of `F = (rimAugGraph J Ω)[V_F]` carrying labels
`0` (original `J`-copy), `1` (flagged `C_Ω`-copy), `2` (outer-hub spoke), followed by fresh-hub
spokes `(freshHub J, v)` for `v < J.n` carrying label `3`. -/
noncomputable def rimQueryLabelled (J : Graph) (Ω : List ℕ) (V_F : Finset ℕ) :
    Mso.LabelledGraph :=
  { graph :=
      { n := J.n + 2
        edges :=
          (survivingRimEdges J Ω V_F).map (rimAugGraph J Ω).edge ++
          (List.range J.n).map fun v => (freshHub J, v) }
    vLabel := (List.range (J.n + 2)).map (rimQueryVLab J Ω V_F)
    eLabel :=
      ((survivingRimEdges J Ω V_F).map fun j =>
        if j.1 < J.m then 0
        else if j.1 < J.m + Ω.length then 1
        else 2) ++
      List.replicate J.n 3 }

end

private lemma survivingRimEdges_nodup (J : Graph) (Ω : List ℕ) (V_F : Finset ℕ) :
    (survivingRimEdges J Ω V_F).Nodup := by
  classical
  unfold survivingRimEdges
  exact (List.nodup_finRange _).filter _

private lemma mem_survivingRimEdges_iff (J : Graph) (Ω : List ℕ) (V_F : Finset ℕ)
    (j : Fin (rimAugGraph J Ω).m) :
    j ∈ survivingRimEdges J Ω V_F ↔
      ((rimAugGraph J Ω).edge j).1 ∈ V_F ∧ ((rimAugGraph J Ω).edge j).2 ∈ V_F := by
  classical
  simp [survivingRimEdges]

private lemma rimQueryEdgeOrig_of_lt {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ} {k : ℕ}
    (hk : k < (survivingRimEdges J Ω V_F).length) :
    rimQueryEdgeOrig J Ω V_F k = ((survivingRimEdges J Ω V_F)[k]'hk).1 := by
  simp only [rimQueryEdgeOrig, hk, ↓reduceDIte]

private lemma rimQueryLabelled_m (J : Graph) (Ω : List ℕ) (V_F : Finset ℕ) :
    (rimQueryLabelled J Ω V_F).graph.m = (survivingRimEdges J Ω V_F).length + J.n := by
  change ((survivingRimEdges J Ω V_F).map (rimAugGraph J Ω).edge ++
      (List.range J.n).map fun v => (freshHub J, v)).length =
    (survivingRimEdges J Ω V_F).length + J.n
  rw [List.length_append, List.length_map, List.length_map, List.length_range]

private lemma rimQueryLabelled_isValid {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid)
    (V_F : Finset ℕ) : (rimQueryLabelled J Ω V_F).IsValid 7 4 := by
  classical
  have hF0_val := rimAugGraph_isValid hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [rimQueryLabelled, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with ⟨j, _, rfl⟩ | ⟨v, hv, rfl⟩
    · have hlt := hF0_val _ (List.getElem_mem j.2)
      rw [rimAugGraph_n] at hlt
      exact ⟨by dsimp only [Graph.edge]; change ((rimAugGraph J Ω).edges[j.1]'j.2).1 < J.n + 2; omega,
             by dsimp only [Graph.edge]; change ((rimAugGraph J Ω).edges[j.1]'j.2).2 < J.n + 2; omega⟩
    · exact ⟨by change freshHub J < J.n + 2; unfold freshHub; omega,
             by change v < J.n + 2; omega⟩
  · dsimp only [rimQueryLabelled]; rw [List.length_map, List.length_range]
  · rw [rimQueryLabelled_m]
    dsimp only [rimQueryLabelled]
    rw [List.length_append, List.length_map, List.length_replicate]
  · intro c hc
    simp only [rimQueryLabelled, List.mem_map, List.mem_range] at hc
    obtain ⟨v, _, rfl⟩ := hc
    unfold rimQueryVLab; split_ifs <;> omega
  · intro c hc
    simp only [rimQueryLabelled, List.mem_append, List.mem_map, List.mem_replicate] at hc
    rcases hc with ⟨j, _, rfl⟩ | ⟨_, rfl⟩
    · split_ifs <;> omega
    · omega

private lemma rimQueryLabelled_edge_surv {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    {k : ℕ} (hk : k < (survivingRimEdges J Ω V_F).length) :
    (rimQueryLabelled J Ω V_F).graph.edge ⟨k, by rw [rimQueryLabelled_m]; omega⟩ =
      (rimAugGraph J Ω).edge ((survivingRimEdges J Ω V_F)[k]'hk) := by
  change ((survivingRimEdges J Ω V_F).map (rimAugGraph J Ω).edge ++
      (List.range J.n).map fun v => (freshHub J, v))[k]'(by
        rw [List.length_append, List.length_map, List.length_map, List.length_range]; omega) =
    (rimAugGraph J Ω).edge ((survivingRimEdges J Ω V_F)[k]'hk)
  rw [List.getElem_append_left (by rw [List.length_map]; exact hk), List.getElem_map]

private lemma rimQueryLabelled_edge_spoke {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    {v : ℕ} (hv : v < J.n) :
    (rimQueryLabelled J Ω V_F).graph.edge
        ⟨(survivingRimEdges J Ω V_F).length + v, by rw [rimQueryLabelled_m]; omega⟩ =
      (freshHub J, v) := by
  simp only [Graph.edge, rimQueryLabelled]
  rw [List.getElem_append_right (by simp)]
  simp

private lemma rimQueryLabelled_eLab_surv {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    {k : ℕ} (hk : k < (survivingRimEdges J Ω V_F).length) :
    (rimQueryLabelled J Ω V_F).eLabel[k]'(by simp [rimQueryLabelled]; omega) =
      let j := ((survivingRimEdges J Ω V_F)[k]'hk).1
      if j < J.m then 0 else if j < J.m + Ω.length then 1 else 2 := by
  simp only [rimQueryLabelled]
  rw [List.getElem_append_left (by simp; omega)]
  simp

private lemma rimQueryLabelled_eLab_spoke {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    {v : ℕ} (hv : v < J.n) :
    (rimQueryLabelled J Ω V_F).eLabel[(survivingRimEdges J Ω V_F).length + v]'
        (by simp [rimQueryLabelled]; omega) = 3 := by
  simp only [rimQueryLabelled]
  rw [List.getElem_append_right (by simp)]
  simp

/-! ## Part 2: MSO₂ formula for permitted pairs -/

@[expose] public section

/-- Prepend `k` vertex bindings `f 0, …, f (k - 1)` in front of `ρ`, placing `f i` at de Bruijn
index `i` and shifting existing vertex bindings `ρ.v j` to index `k + j`. -/
def prependV {nv ne nV nE : ℕ} (ρ : Env nv ne nV nE) :
    {k : ℕ} → (Fin k → ℕ) → Env (nv + k) ne nV nE
  | 0, _ => ρ
  | _ + 1, f => (prependV ρ (fun i => f i.succ)).consV (f 0)

/-- `k`-fold existential quantification over vertex variables. -/
def exVN {lv le nv ne nV nE : ℕ} : (k : ℕ) →
    Mso.Formula lv le (nv + k) ne nV nE → Mso.Formula lv le nv ne nV nE
  | 0, φ => φ
  | k + 1, φ => exVN k (.exV φ)

/-- Vertex variable `x` avoids all `k` vertex variables `base, …, base + k - 1`. -/
def vNotInBound {lv le nv ne nV nE : ℕ} (x : Fin nv) (base k : ℕ) (hk : base + k ≤ nv) :
    Mso.Formula lv le nv ne nV nE :=
  Formula.conj ((List.finRange k).map fun i => .neg (.vEq x ⟨base + i.1, by omega⟩))

/-- Fixed MSO₂ formula testing whether `(W, E_H, E_C)` (`V0 = W`, `E0 = E_H`, `E1 = E_C`) forms
a permitted pair of depth at most `d` on `rimQueryLabelled J Ω V_F`
(Section 9, Proof of Theorem 9.1). -/
def permittedPairFormula (d : ℕ) : Mso.Formula 7 4 0 0 1 2 :=
  -- Bind `V_C` at `V0`, shifting `W` to `V1`; edge sets remain `E0 = E_H`, `E1 = E_C`.
  .exVS <| Formula.conj [
    -- 1. `V_C` is the exact set of vertices incident to `E_C`.
    Formula.allV (Formula.iff (.vMem 0 0) (.exE (.and (.eMem 0 1) (.inc 0 0)))),
    -- 2. Every edge of `E_C` is original or flagged (`eLab ∈ {0, 1}`) and has two distinct ends.
    Formula.allE (Formula.imp (.eMem 0 1)
      (.and (Formula.or (.eLab 0 0) (.eLab 1 0))
        (.exV (.exV (.and (.neg (.vEq 1 0)) (.and (.inc 1 0) (.inc 0 0))))))),
    -- 3. Every vertex in `V_C` has degree exactly `2` in `E_C`.
    Formula.allV (Formula.imp (.vMem 0 0)
      (.exE (.exE (.and (.neg (.eEq 1 0))
        (.and (.eMem 1 1) (.and (.eMem 0 1)
          (.and (.inc 0 1) (.and (.inc 0 0)
            (Formula.allE (Formula.imp (.and (.eMem 0 1) (.inc 0 0))
              (Formula.or (.eEq 0 2) (.eEq 0 1)))))))))))),
    -- 4. `|V_C| ≥ 4`.
    .exV (.exV (.exV (.exV (Formula.conj [
      .vMem 3 0, .vMem 2 0, .vMem 1 0, .vMem 0 0,
      .neg (.vEq 3 2), .neg (.vEq 3 1), .neg (.vEq 3 0),
      .neg (.vEq 2 1), .neg (.vEq 2 0), .neg (.vEq 1 0)])))),
    -- 5. `(V_C, E_C)` is connected.
    Formula.vConnectedInE 0 1,
    -- 6. Every vertex of `W` is an intact original surviving vertex (`vLab ∈ {3, 4}`).
    Formula.allV (Formula.imp (.vMem 0 1) (Formula.or (.vLab 3 0) (.vLab 4 0))),
    -- 7. `V_C ⊆ W`.
    Formula.vSubset 0 1,
    -- 8. Every vertex in `W \ V_C` avoids `Ω` (i.e., has `vLab = 3`).
    Formula.allV (Formula.imp (.and (.vMem 0 1) (.neg (.vMem 0 0))) (.vLab 3 0)),
    -- 9. Every edge in `E_H` is an original `J`-copy (`eLab = 0`) with both ends in `W`.
    Formula.allE (Formula.imp (.eMem 0 0)
      (.and (.eLab 0 0) (Formula.allV (Formula.imp (.inc 0 0) (.vMem 0 1))))),
    -- 10. `E_H` and `E_C` are disjoint.
    Formula.eDisjoint 0 1,
    -- 11. Every original `J`-copy incident to a vertex in `W \ V_C` belongs to `E_H`.
    Formula.allE (Formula.imp (.eLab 0 0)
      (Formula.imp (.exV (.and (.inc 0 0) (.and (.vMem 0 1) (.neg (.vMem 0 0))))) (.eMem 0 0))),
    -- 12. Depth ≤ `d` by Lemma 8.5: every nontrivial interval `A ⊊ V_C` (exactly 2 crossing
    --     edges in `E_C`) admits a separator `S` of size ≤ `d` in `(W, E_H)`.
    Formula.allVS (Formula.imp
      -- `A` is at `V0`, `V_C` at `V1`, `W` at `V2`.
      (Formula.conj [
        Formula.vSubset 0 1,
        Formula.vNonempty 0,
        .exV (.and (.vMem 0 1) (.neg (.vMem 0 0))),
        -- Exactly 2 edges of `E_C` cross `(A, V_C \ A)`.
        .exE (.exE (Formula.conj [
          .neg (.eEq 1 0),
          .eMem 1 1, .eMem 0 1,
          .exV (.and (.inc 0 1) (.vMem 0 0)),
          .exV (.and (.inc 0 1) (.and (.vMem 0 1) (.neg (.vMem 0 0)))),
          .exV (.and (.inc 0 0) (.vMem 0 0)),
          .exV (.and (.inc 0 0) (.and (.vMem 0 1) (.neg (.vMem 0 0)))),
          Formula.allE (Formula.imp
            (Formula.conj [
              .eMem 0 1,
              .exV (.and (.inc 0 0) (.vMem 0 0)),
              .exV (.and (.inc 0 0) (.and (.vMem 0 1) (.neg (.vMem 0 0))))])
            (Formula.or (.eEq 0 2) (.eEq 0 1)))]))
      ])
      -- Bind `d` separator vertices `s_0, …, s_{d-1}` and a reachability cut `R` at `V0`
      -- (shifting `A` to `V1`, `V_C` to `V2`, `W` to `V3`).
      (exVN d (.exVS (Formula.conj [
        Formula.vSubset 0 3,
        Formula.allV (Formula.imp (.and (.vMem 0 1) (vNotInBound 0 1 d (by omega))) (.vMem 0 0)),
        Formula.allV (Formula.imp
          (.and (.vMem 0 2) (.and (.neg (.vMem 0 1)) (vNotInBound 0 1 d (by omega))))
          (.neg (.vMem 0 0))),
        Formula.allV (Formula.imp (.vMem 0 0)
          (Formula.allV (Formula.imp
            (.and (.vMem 0 3) (.and (vNotInBound 0 2 d (by omega)) (Formula.vAdjInE 1 0 0)))
            (.vMem 0 0))))
      ])))),
    -- 13. Exterior with fresh hub is planar (excludes `K_5` and `K_{3,3}` minors).
    --     Bind `V_ext_hub` at `V0` (`V_C` at `V1`, `W` at `V2`) and `E_ext_hub` at `E0`
    --     (`E_H` at `E1`, `E_C` at `E2`).
    .exVS (.exES (Formula.conj [
      Formula.allV (Formula.iff (.vMem 0 0)
        (Formula.or (.vLab 6 0)
          (.and (Formula.disj [.vLab 1 0, .vLab 2 0, .vLab 3 0, .vLab 4 0, .vLab 5 0])
            (.neg (.and (.vMem 0 2) (.neg (.vMem 0 1))))))),
      Formula.allE (Formula.iff (.eMem 0 0)
        (Formula.or
          (.and (Formula.disj [.eLab 0 0, .eLab 1 0, .eLab 2 0]) (.neg (.eMem 0 1)))
          (.and (.eLab 3 0) (.exV (.and (.vMem 0 1) (.inc 0 0)))))),
      Formula.noK5NoK33InE 0 0
    ]))
  ]

end

/-! ## Part 3: Semantics of `exVN`, cycle tracing, interval cuts, and `permittedPairFormula_sat_iff` -/

private lemma prependV_v_bound {nv ne nV nE : ℕ} (ρ : Env nv ne nV nE) :
    ∀ {k : ℕ} (f : Fin k → ℕ) (i : Fin k),
      (prependV ρ f).v ⟨i.1, by omega⟩ = f i
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => rfl
  | _ + 1, f, ⟨m + 1, hm⟩ => prependV_v_bound ρ (fun i => f i.succ) ⟨m, Nat.lt_of_succ_lt_succ hm⟩

private lemma fin3_cons {α : Type*} (a b c : α) (f : Fin 1 → α) :
    (Fin.cons (α := fun _ => α) a (Fin.cons (α := fun _ => α) b (Fin.cons (α := fun _ => α) c f))) 3 = f 0 := rfl

private lemma fin1_cons {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    (Fin.cons (α := fun _ => α) a f) 1 = f 0 := rfl

private lemma fin2_cons {α : Type*} {n : ℕ} (a b : α) (f : Fin (n + 1) → α) :
    (Fin.cons (α := fun _ => α) a (Fin.cons (α := fun _ => α) b f)) 2 = f 0 := rfl

private lemma consV_consVS_prependV_v_bound {nv ne nV nE : ℕ} (ρ : Env nv ne nV nE) (R : Finset ℕ) (x : ℕ)
    {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    (((prependV ρ f).consVS R).consV x).v ⟨1 + i.1, by omega⟩ = f i := by
  have hidx : (⟨1 + i.1, by omega⟩ : Fin (nv + k + 1)) = (⟨i.1, by omega⟩ : Fin (nv + k)).succ :=
    Fin.ext (by simp; omega)
  dsimp only [Env.consV, Env.consVS]
  rw [hidx, Fin.cons_succ, prependV_v_bound]

private lemma consV_consV_consVS_prependV_v_bound {nv ne nV nE : ℕ} (ρ : Env nv ne nV nE) (R : Finset ℕ) (x y : ℕ)
    {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    ((((prependV ρ f).consVS R).consV x).consV y).v ⟨2 + i.1, by omega⟩ = f i := by
  have hidx : (⟨2 + i.1, by omega⟩ : Fin (nv + k + 2)) = (⟨1 + i.1, by omega⟩ : Fin (nv + k + 1)).succ :=
    Fin.ext (by simp; omega)
  dsimp only [Env.consV]
  rw [hidx, Fin.cons_succ]
  exact consV_consVS_prependV_v_bound ρ R x f i

private lemma prependV_V {nv ne nV nE : ℕ} (ρ : Env nv ne nV nE) :
    ∀ {k : ℕ} (f : Fin k → ℕ), (prependV ρ f).V = ρ.V
  | 0, _ => rfl
  | _ + 1, f => prependV_V ρ (fun i => f i.succ)

private lemma prependV_E {nv ne nV nE : ℕ} (ρ : Env nv ne nV nE) :
    ∀ {k : ℕ} (f : Fin k → ℕ), (prependV ρ f).E = ρ.E
  | 0, _ => rfl
  | _ + 1, f => prependV_E ρ (fun i => f i.succ)

private lemma sat_exVN {lv le ne nV nE : ℕ} {L : LabelledGraph} :
    ∀ {k nv : ℕ} {ρ : Env nv ne nV nE} {φ : Formula lv le (nv + k) ne nV nE},
      (exVN k φ).Sat L ρ ↔
        ∃ f : Fin k → ℕ, (∀ i, f i < L.graph.n) ∧ φ.Sat L (prependV ρ f)
  | 0, _, ρ, φ => by
    simp only [exVN, prependV]
    exact ⟨fun h => ⟨Fin.elim0, fun i => Fin.elim0 i, h⟩, fun ⟨_, _, h⟩ => h⟩
  | k + 1, nv, ρ, φ => by
    simp only [exVN, sat_exVN, Formula.Sat]
    constructor
    · rintro ⟨f, hf, u, hu, hsat⟩
      refine ⟨Fin.cons u f, Fin.cases hu hf, ?_⟩
      simpa [prependV] using hsat
    · rintro ⟨f, hf, hsat⟩
      refine ⟨fun i => f i.succ, fun i => hf i.succ, f 0, hf 0, ?_⟩
      simpa [prependV] using hsat

private lemma sat_vNotInBound {lv le nv ne nV nE : ℕ} {L : LabelledGraph}
    {ρ : Env nv ne nV nE} (x : Fin nv) (base k : ℕ) (hk : base + k ≤ nv) :
    (vNotInBound x base k hk : Formula lv le nv ne nV nE).Sat L ρ ↔
      ∀ i : Fin k, ρ.v x ≠ ρ.v ⟨base + i.1, by omega⟩ := by
  simp only [vNotInBound, Formula.sat_conj, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, Formula.Sat]

/-- Graph-theoretic helper: a 2-regular connected edge-subset graph on `|V| ≥ 4` vertices with no
loops is a single simple cycle `(C, E_C)`. -/
private theorem exists_cycle_of_twoRegular_connected {G : Graph}
    {V E : Finset ℕ} (hV4 : 4 ≤ V.card)
    (hE_sub : E ⊆ Finset.range G.m)
    (hV_eq : ∀ v, v ∈ V ↔ ∃ j ∈ E, ∃ h : j < G.m, (G.edge ⟨j, h⟩).1 = v ∨ (G.edge ⟨j, h⟩).2 = v)
    (hE_noloop : ∀ j ∈ E, ∀ h : j < G.m, (G.edge ⟨j, h⟩).1 ≠ (G.edge ⟨j, h⟩).2)
    (hdeg2 : ∀ v ∈ V,
      ∃ e₁ ∈ E, ∃ e₂ ∈ E, e₁ ≠ e₂ ∧
        (∃ h : e₁ < G.m, (G.edge ⟨e₁, h⟩).1 = v ∨ (G.edge ⟨e₁, h⟩).2 = v) ∧
        (∃ h : e₂ < G.m, (G.edge ⟨e₂, h⟩).1 = v ∨ (G.edge ⟨e₂, h⟩).2 = v) ∧
        ∀ e₃ ∈ E, (∃ h : e₃ < G.m, (G.edge ⟨e₃, h⟩).1 = v ∨ (G.edge ⟨e₃, h⟩).2 = v) →
          e₃ = e₁ ∨ e₃ = e₂)
    (hconn : (edgeSubsetGraph G E).IsConnectedSet (V : Set ℕ)) :
    ∃ (C E_C : List ℕ),
      4 ≤ C.length ∧ C.Nodup ∧ E_C.length = C.length ∧ E_C.Nodup ∧
      C.toFinset = V ∧ E_C.toFinset = E ∧
      ∀ i : Fin C.length, ∃ h : E_C.getD i.1 0 < G.m,
        Joins (G.edge ⟨E_C.getD i.1 0, h⟩) C[i]
          (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i))) := by
  classical
  -- Helper: given `v ∈ V` and an incident edge `e ∈ E`, return the unique OTHER incident edge and its other endpoint.
  have hinc_other : ∀ v e, v ∈ V → e ∈ E →
      (∃ h : e < G.m, (G.edge ⟨e, h⟩).1 = v ∨ (G.edge ⟨e, h⟩).2 = v) →
      ∃ u ∈ V, ∃ h : e < G.m, u ≠ v ∧ Joins (G.edge ⟨e, h⟩) v u := by
    intro v e _ he ⟨h, hinc⟩
    have hnl := hE_noloop e he h
    rcases hinc with h1 | h2
    · refine ⟨(G.edge ⟨e, h⟩).2, (hV_eq _).mpr ⟨e, he, h, Or.inr rfl⟩, h, h1 ▸ hnl.symm, Or.inl ⟨h1, rfl⟩⟩
    · refine ⟨(G.edge ⟨e, h⟩).1, (hV_eq _).mpr ⟨e, he, h, Or.inl rfl⟩, h, h2 ▸ hnl, Or.inr ⟨rfl, h2⟩⟩
  have hnext_edge : ∀ v e, v ∈ V → e ∈ E →
      (∃ h : e < G.m, (G.edge ⟨e, h⟩).1 = v ∨ (G.edge ⟨e, h⟩).2 = v) →
      ∃ e' ∈ E, e' ≠ e ∧ (∃ h : e' < G.m, (G.edge ⟨e', h⟩).1 = v ∨ (G.edge ⟨e', h⟩).2 = v) ∧
        ∀ e'' ∈ E, (∃ h : e'' < G.m, (G.edge ⟨e'', h⟩).1 = v ∨ (G.edge ⟨e'', h⟩).2 = v) →
          e'' = e ∨ e'' = e' := by
    intro v e hv he hinc
    obtain ⟨e₁, he₁, e₂, he₂, hne, hi₁, hi₂, hall⟩ := hdeg2 v hv
    rcases hall e he hinc with rfl | rfl
    · exact ⟨e₂, he₂, hne.symm, hi₂, hall⟩
    · exact ⟨e₁, he₁, hne, hi₁, fun e'' he'' hi'' => (hall e'' he'' hi'').symm⟩
  -- Pick starting vertex `v₀ ∈ V` and first edge `e₀ ∈ E` incident to `v₀`.
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
  obtain ⟨e₀, he₀, _, _, _, hi₀, _, _⟩ := hdeg2 v₀ hv₀
  -- Define the infinite 2-regular walk `step : ℕ → {p : ℕ × ℕ // p.1 ∈ V ∧ p.2 ∈ E ∧ inc p.1 p.2}`
  -- where `step n = (v_n, e_n)` and `e_n` connects `v_n` to `v_{n+1}`!
  let State := {p : ℕ × ℕ // p.1 ∈ V ∧ p.2 ∈ E ∧ ∃ h : p.2 < G.m, (G.edge ⟨p.2, h⟩).1 = p.1 ∨ (G.edge ⟨p.2, h⟩).2 = p.1}
  let advance : State → State := fun s =>
    let hu := hinc_other s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2
    let u := hu.choose
    have huV : u ∈ V := hu.choose_spec.1
    have hinc_u : ∃ h : s.1.2 < G.m, (G.edge ⟨s.1.2, h⟩).1 = u ∨ (G.edge ⟨s.1.2, h⟩).2 = u := by
      obtain ⟨h, _, hJ⟩ := hu.choose_spec.2
      exact ⟨h, hJ.elim (fun h' => Or.inr h'.2) (fun h' => Or.inl h'.1)⟩
    let hne := hnext_edge u s.1.2 huV s.2.2.1 hinc_u
    ⟨(u, hne.choose), huV, hne.choose_spec.1, hne.choose_spec.2.2.1⟩
  let s₀ : State := ⟨(v₀, e₀), hv₀, he₀, hi₀⟩
  let seq : ℕ → State := fun n => advance^[n] s₀
  let vert (n : ℕ) : ℕ := (seq n).1.1
  let edg (n : ℕ) : ℕ := (seq n).1.2
  have hseq_succ : ∀ n, seq (n + 1) = advance (seq n) := fun n => Function.iterate_succ_apply' advance n s₀
  have hstep_joins : ∀ n, ∃ h : edg n < G.m,
      vert (n + 1) ≠ vert n ∧ Joins (G.edge ⟨edg n, h⟩) (vert n) (vert (n + 1)) ∧
      edg (n + 1) ≠ edg n := by
    intro n
    have h1 : seq (n + 1) = advance (seq n) := hseq_succ n
    dsimp only [vert, edg]; rw [h1]; dsimp only [advance]
    set s := seq n
    set hu := hinc_other s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2
    obtain ⟨h, hne_v, hJ⟩ := hu.choose_spec.2
    have hinc_u : ∃ h : s.1.2 < G.m, (G.edge ⟨s.1.2, h⟩).1 = hu.choose ∨ (G.edge ⟨s.1.2, h⟩).2 = hu.choose :=
      ⟨h, hJ.elim (fun h' => Or.inr h'.2) (fun h' => Or.inl h'.1)⟩
    refine ⟨h, hne_v, hJ, ?_⟩
    exact (hnext_edge hu.choose s.1.2 hu.choose_spec.1 s.2.2.1 hinc_u).choose_spec.2.1
  have hstep_only : ∀ n e', e' ∈ E →
      (∃ h : e' < G.m, (G.edge ⟨e', h⟩).1 = vert (n + 1) ∨ (G.edge ⟨e', h⟩).2 = vert (n + 1)) →
      e' = edg n ∨ e' = edg (n + 1) := by
    intro n e' he' hi'
    have h1 : seq (n + 1) = advance (seq n) := hseq_succ n
    dsimp only [vert, edg] at hi' ⊢; rw [h1] at hi' ⊢; dsimp only [advance] at hi' ⊢
    set s := seq n
    set hu := hinc_other s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2
    have hinc_u : ∃ h : s.1.2 < G.m, (G.edge ⟨s.1.2, h⟩).1 = hu.choose ∨ (G.edge ⟨s.1.2, h⟩).2 = hu.choose := by
      obtain ⟨h, _, hJ⟩ := hu.choose_spec.2
      exact ⟨h, hJ.elim (fun h' => Or.inr h'.2) (fun h' => Or.inl h'.1)⟩
    exact (hnext_edge hu.choose s.1.2 hu.choose_spec.1 s.2.2.1 hinc_u).choose_spec.2.2.2 e' he' hi'
  -- Since `vert n ∈ V` for all `n`, by pigeonhole there is a first repeat `L > 0` with `∃ i < L, vert i = vert L`.
  have hex_rep : ∃ L, 0 < L ∧ ∃ i < L, vert i = vert L := by
    by_contra hno; push Not at hno
    have hinj : Function.Injective (fun k : Fin (V.card + 1) => (⟨vert k.1, (seq k.1).2.1⟩ : {x // x ∈ V})) := by
      intro a b hab
      have hveq : vert a.1 = vert b.1 := congrArg Subtype.val hab
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hno b.1 (by omega) a.1 hlt hveq
      · exact hno a.1 (by omega) b.1 hgt hveq.symm
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  let L := Nat.find hex_rep
  have hL_spec : 0 < L ∧ ∃ i < L, vert i = vert L := Nat.find_spec hex_rep
  have hL_min : ∀ m < L, 0 < m → ∀ i < m, vert i ≠ vert m := fun m hm hpos i hi => by
    have := Nat.find_min hex_rep hm; push Not at this; exact this hpos i hi
  -- Show `vert 0 = vert L` (the first repeated vertex MUST be `vert 0`!).
  have hL_closed : vert 0 = vert L := by
    obtain ⟨i, hiL, hviL⟩ := hL_spec.2
    by_cases hi0 : i = 0
    · exact hi0 ▸ hviL
    · exfalso
      -- `edg (L - 1)` is incident to `vert L = vert i`, so `edg (L - 1) ∈ {edg (i - 1), edg i}`!
      obtain ⟨hLm, hneL, hJL, _⟩ := hstep_joins (L - 1)
      have hLm_eq : L - 1 + 1 = L := by omega
      rw [hLm_eq] at hneL hJL
      have hinc_L : ∃ h : edg (L - 1) < G.m, (G.edge ⟨edg (L - 1), h⟩).1 = vert i ∨ (G.edge ⟨edg (L - 1), h⟩).2 = vert i := by
        rw [hviL]; exact ⟨hLm, hJL.elim (fun h' => Or.inr h'.2) (fun h' => Or.inl h'.1)⟩
      have hi1 : i - 1 + 1 = i := by omega
      have hcases := hstep_only (i - 1) (edg (L - 1)) (seq (L - 1)).2.2.1 (by rwa [hi1])
      rw [hi1] at hcases
      -- Helper: if `Joins e a b` and `Joins e a c` with `e` non-loop, then `b = c`.
      have hother_eq : ∀ {j : Fin G.m} {a b c : ℕ}, (G.edge j).1 ≠ (G.edge j).2 →
          Joins (G.edge j) a b → Joins (G.edge j) a c → b = c := by
        intro j a b c hnl h1 h2
        rcases h1 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩ <;> rcases h2 with ⟨ha2, hc2⟩ | ⟨hc2, ha2⟩
        · exact hb1.symm.trans hc2
        · exact absurd (ha1.trans ha2.symm) hnl
        · exact absurd (ha2.trans ha1.symm) hnl
        · exact hb1.symm.trans hc2
      rcases hcases with heq | heq
      · obtain ⟨him, _, hJi, _⟩ := hstep_joins (i - 1)
        rw [hi1] at hJi
        have hveq : vert (L - 1) = vert (i - 1) := by
          have hJL' : Joins (G.edge ⟨edg (i - 1), him⟩) (vert i) (vert (L - 1)) := by
            have hfin : (⟨edg (i - 1), him⟩ : Fin G.m) = ⟨edg (L - 1), hLm⟩ := Fin.ext heq.symm
            rw [hfin, hviL]; exact hJL.symm
          exact hother_eq (hE_noloop _ (seq (i - 1)).2.2.1 him) hJL' hJi.symm
        by_cases hL1 : L - 1 = i - 1
        · omega
        · exact hL_min (L - 1) (by omega) (by omega) (i - 1) (by omega) hveq.symm
      · obtain ⟨hi_m, _, hJi, hne_i⟩ := hstep_joins i
        have hveq : vert (L - 1) = vert (i + 1) := by
          have hJL' : Joins (G.edge ⟨edg i, hi_m⟩) (vert i) (vert (L - 1)) := by
            have hfin : (⟨edg i, hi_m⟩ : Fin G.m) = ⟨edg (L - 1), hLm⟩ := Fin.ext heq.symm
            rw [hfin, hviL]; exact hJL.symm
          exact hother_eq (hE_noloop _ (seq i).2.2.1 hi_m) hJL' hJi
        by_cases hL1 : L - 1 = i + 1
        · -- Then `edg (i + 1) = edg (L - 1) = edg i`, contradicting `hne_i : edg (i + 1) ≠ edg i`!
          rw [hL1] at heq; exact hne_i heq
        · by_cases hlt : i + 1 < L - 1
          · exact hL_min (L - 1) (by omega) (by omega) (i + 1) hlt hveq.symm
          · -- `i + 1 > L - 1` means `i + 1 = L`, so `vert (i + 1) = vert L = vert i`, contradicting `hstep_joins i`!
            have hiL' : i + 1 = L := by omega
            have hne_vi := (hstep_joins i).2.1
            rw [hiL', ← hviL] at hne_vi; exact hne_vi rfl
  -- Show `edg (L - 1) ≠ edg 0` (so `vert 0`'s two edges are `edg 0` and `edg (L - 1)`!).
  have hedg_L_ne0 : edg (L - 1) ≠ edg 0 := by
    intro heq
    obtain ⟨hLm, _, hJL, _⟩ := hstep_joins (L - 1)
    rw [show L - 1 + 1 = L by omega, ← hL_closed] at hJL
    obtain ⟨h0m, hne0, hJ0, hne_e0⟩ := hstep_joins 0
    have hother_eq : ∀ {j : Fin G.m} {a b c : ℕ}, (G.edge j).1 ≠ (G.edge j).2 →
        Joins (G.edge j) a b → Joins (G.edge j) a c → b = c := by
      intro j a b c hnl h1 h2
      rcases h1 with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩ <;> rcases h2 with ⟨ha2, hc2⟩ | ⟨hc2, ha2⟩
      · exact hb1.symm.trans hc2
      · exact absurd (ha1.trans ha2.symm) hnl
      · exact absurd (ha2.trans ha1.symm) hnl
      · exact hb1.symm.trans hc2
    have hvL1 : vert (L - 1) = vert 1 := by
      have hJL' : Joins (G.edge ⟨edg 0, h0m⟩) (vert 0) (vert (L - 1)) := by
        have hfin : (⟨edg 0, h0m⟩ : Fin G.m) = ⟨edg (L - 1), hLm⟩ := Fin.ext heq.symm
        rw [hfin]; exact hJL.symm
      exact hother_eq (hE_noloop _ (seq 0).2.2.1 h0m) hJL' hJ0
    have hL2 : L = 2 := by
      by_cases h1 : L = 1
      · rw [h1] at hL_closed; exact absurd hL_closed.symm hne0
      · by_cases h2 : L = 2
        · exact h2
        · exact absurd hvL1.symm (hL_min (L - 1) (by omega) (by omega) 1 (by omega))
    rw [hL2] at heq; exact hne_e0 heq
  -- Define `C` and `E_C` of length `L`, and show `C.toFinset = V` using connectivity!
  let C : List ℕ := List.ofFn fun i : Fin L => vert i.1
  let E_C : List ℕ := List.ofFn fun i : Fin L => edg i.1
  have hC_nd : C.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [C, List.getElem_ofFn] at hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hL_min j.1 (by simpa [C] using j.2) (by omega) i.1 hlt hij
    · exact hL_min i.1 (by simpa [C] using i.2) (by omega) j.1 hgt hij.symm
  have hC_sub_V : C.toFinset ⊆ V := by
    intro v hv; rw [List.mem_toFinset] at hv
    simp only [C, List.mem_ofFn] at hv; obtain ⟨i, rfl⟩ := hv; exact (seq i.1).2.1
  -- Every `e ∈ E` incident to a vertex in `C` has its OTHER endpoint also in `C`!
  have hC_closed_E : ∀ v ∈ C.toFinset, ∀ e ∈ E,
      (∃ h : e < G.m, (G.edge ⟨e, h⟩).1 = v ∨ (G.edge ⟨e, h⟩).2 = v) →
      e ∈ E_C.toFinset ∧ ∀ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ C.toFinset ∧ (G.edge ⟨e, h⟩).2 ∈ C.toFinset := by
    intro v hv e he hinc
    rw [List.mem_toFinset] at hv; simp only [C, List.mem_ofFn] at hv
    obtain ⟨i, rfl⟩ := hv
    have he_pair : e = edg ((i.1 + L - 1) % L) ∨ e = edg i.1 := by
      by_cases hi0 : i.1 = 0
      · rw [hi0] at hinc ⊢
        obtain ⟨e₁, he₁, e₂, he₂, hne, hi₁, hi₂, hall⟩ := hdeg2 (vert 0) (seq 0).2.1
        have hi_e0 : ∃ h : edg 0 < G.m, (G.edge ⟨edg 0, h⟩).1 = vert 0 ∨ (G.edge ⟨edg 0, h⟩).2 = vert 0 :=
          (seq 0).2.2.2
        have hi_eL : ∃ h : edg (L - 1) < G.m, (G.edge ⟨edg (L - 1), h⟩).1 = vert 0 ∨ (G.edge ⟨edg (L - 1), h⟩).2 = vert 0 := by
          obtain ⟨hLm, _, hJL, _⟩ := hstep_joins (L - 1)
          rw [show L - 1 + 1 = L by omega, ← hL_closed] at hJL
          exact ⟨hLm, hJL.elim (fun h' => Or.inr h'.2) (fun h' => Or.inl h'.1)⟩
        have hmod : (0 + L - 1) % L = L - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        rcases hall (edg 0) (seq 0).2.2.1 hi_e0 with h01 | h02 <;>
        rcases hall (edg (L - 1)) (seq (L - 1)).2.2.1 hi_eL with hL1 | hL2 <;>
        rcases hall e he hinc with he1 | he2
        · exact absurd (hL1.trans h01.symm) hedg_L_ne0
        · exact absurd (hL1.trans h01.symm) hedg_L_ne0
        · exact Or.inr (he1.trans h01.symm)
        · exact Or.inl (he2.trans hL2.symm)
        · exact Or.inl (he1.trans hL1.symm)
        · exact Or.inr (he2.trans h02.symm)
        · exact absurd (hL2.trans h02.symm) hedg_L_ne0
        · exact absurd (hL2.trans h02.symm) hedg_L_ne0
      · have hmod : (i.1 + L - 1) % L = i.1 - 1 := by
          rw [show i.1 + L - 1 = (i.1 - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hi1 : i.1 - 1 + 1 = i.1 := by omega
        have hc := hstep_only (i.1 - 1) e he (by rwa [hi1])
        rwa [hi1] at hc
    have hmem_EC : ∀ k < L, edg k ∈ E_C.toFinset ∧
        ∀ h : edg k < G.m, (G.edge ⟨edg k, h⟩).1 ∈ C.toFinset ∧ (G.edge ⟨edg k, h⟩).2 ∈ C.toFinset := by
      intro k hk
      refine ⟨List.mem_toFinset.mpr (by simp only [E_C, List.mem_ofFn]; exact ⟨⟨k, hk⟩, rfl⟩), fun h => ?_⟩
      obtain ⟨h', _, hJ, _⟩ := hstep_joins k
      have hv1 : vert k ∈ C.toFinset := List.mem_toFinset.mpr (by simp only [C, List.mem_ofFn]; exact ⟨⟨k, hk⟩, rfl⟩)
      have hv2 : vert (k + 1) ∈ C.toFinset := by
        by_cases hlt : k + 1 < L
        · exact List.mem_toFinset.mpr (by simp only [C, List.mem_ofFn]; exact ⟨⟨k + 1, hlt⟩, rfl⟩)
        · have hkL : k + 1 = L := by omega
          rw [hkL, ← hL_closed]
          exact List.mem_toFinset.mpr (by simp only [C, List.mem_ofFn]; exact ⟨⟨0, hL_spec.1⟩, rfl⟩)
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by rwa [h1], by rwa [h2]⟩
    rcases he_pair with rfl | rfl
    · exact hmem_EC ((i.1 + L - 1) % L) (Nat.mod_lt _ hL_spec.1)
    · exact hmem_EC i.1 i.2
  -- By connectivity of `(edgeSubsetGraph G E)` on `V`, `C.toFinset = V`!
  have hC_eq_V : C.toFinset = V := by
    apply Finset.Subset.antisymm hC_sub_V
    intro v hv
    have hv0C : vert 0 ∈ C.toFinset := List.mem_toFinset.mpr (by simp only [C, List.mem_ofFn]; exact ⟨⟨0, hL_spec.1⟩, rfl⟩)
    obtain ⟨w⟩ := hconn.preconnected ⟨vert 0, (seq 0).2.1⟩ ⟨v, hv⟩
    have hwalk_stay : ∀ {a b : {x // x ∈ (V : Set ℕ)}}
        (q : ((edgeSubsetGraph G E).adj.induce (V : Set ℕ)).Walk a b), a.1 ∈ C.toFinset → b.1 ∈ C.toFinset := by
      intro a b q; induction q with
      | nil => exact id
      | @cons a x b hax rest ih =>
        intro haC
        obtain ⟨_, e_p, he_p, hJ⟩ := hax
        simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and] at he_p
        obtain ⟨j, hj⟩ := he_p
        split_ifs at hj with hjE
        simp only [Option.some.injEq] at hj; subst hj
        have hinc_a : ∃ h : j.1 < G.m, (G.edge ⟨j.1, h⟩).1 = a.1 ∨ (G.edge ⟨j.1, h⟩).2 = a.1 :=
          ⟨j.2, hJ.elim (fun h' => Or.inl h'.1) (fun h' => Or.inr h'.2)⟩
        have hboth := (hC_closed_E a.1 haC j.1 hjE hinc_a).2 j.2
        have hxC : x.1 ∈ C.toFinset := by
          rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (show (G.edge j).2 = x.1 from h2) ▸ hboth.2
          · exact (show (G.edge j).1 = x.1 from h1) ▸ hboth.1
        exact ih hxC
    exact hwalk_stay w hv0C
  have hL4 : 4 ≤ L := by
    have hcard : C.length = V.card := by rw [← List.toFinset_card_of_nodup hC_nd, hC_eq_V]
    simp only [C, List.length_ofFn] at hcard; omega
  have hEC_eq_E : E_C.toFinset = E := by
    apply Finset.Subset.antisymm
    · intro e he; rw [List.mem_toFinset] at he; simp only [E_C, List.mem_ofFn] at he
      obtain ⟨i, rfl⟩ := he; exact (seq i.1).2.2.1
    · intro e he
      have he_lt : e < G.m := Finset.mem_range.mp (hE_sub he)
      have hv1 : (G.edge ⟨e, he_lt⟩).1 ∈ C.toFinset :=
        hC_eq_V ▸ (hV_eq _).mpr ⟨e, he, he_lt, Or.inl rfl⟩
      exact (hC_closed_E _ hv1 e he ⟨he_lt, Or.inl rfl⟩).1
  have hEC_nd : E_C.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [E_C, List.getElem_ofFn] at hij
    by_contra hne
    -- Two distinct positions `i ≠ j` in `Fin L` have `edg i = edg j`, so the two unordered endpoints `{vert i, vert (i+1)}` and `{vert j, vert (j+1)}` coincide!
    obtain ⟨hi_m, _, hJi, _⟩ := hstep_joins i.1
    obtain ⟨hj_m, _, hJj, _⟩ := hstep_joins j.1
    have hJj' : Joins (G.edge ⟨edg i.1, hi_m⟩) (vert j.1) (vert (j.1 + 1)) := by
      have hfin : (⟨edg i.1, hi_m⟩ : Fin G.m) = ⟨edg j.1, hj_m⟩ := Fin.ext hij
      rw [hfin]; exact hJj
    have hmod_vert : ∀ k < L, vert (k + 1) = vert ((k + 1) % L) := fun k hk => by
      by_cases hlt : k + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]
      · have hkL : k + 1 = L := by omega
        rw [hkL, Nat.mod_self, hL_closed]
    have hinj_v : ∀ a b, a < L → b < L → vert a = vert b → a = b := fun a b ha hb hEq => by
      have : C[a]'(by simp [C]; omega) = C[b]'(by simp [C]; omega) := by simpa [C] using hEq
      exact (List.Nodup.getElem_inj_iff hC_nd).mp this
    have hiL : i.1 < L := by simpa [E_C] using i.2
    have hjL : j.1 < L := by simpa [E_C] using j.2
    rw [hmod_vert i.1 hiL] at hJi; rw [hmod_vert j.1 hjL] at hJj'
    -- Either `vert i = vert j` (gives `i = j`) or `vert i = vert ((j+1)%L) ∧ vert ((i+1)%L) = vert j` (gives `L = 2`, contradicting `L ≥ 4`!).
    have h2cases : vert i.1 = vert j.1 ∨ (vert i.1 = vert ((j.1 + 1) % L) ∧ vert ((i.1 + 1) % L) = vert j.1) := by
      rcases hJi with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩ <;> rcases hJj' with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
      · exact Or.inl (ha1.symm.trans ha2)
      · exact Or.inr ⟨ha1.symm.trans hb2, hb1.symm.trans ha2⟩
      · exact Or.inr ⟨ha1.symm.trans hb2, hb1.symm.trans ha2⟩
      · exact Or.inl (ha1.symm.trans ha2)
    rcases h2cases with hEq | ⟨h1, h2⟩
    · exact hne (Fin.ext (hinj_v i.1 j.1 hiL hjL hEq))
    · have ha := hinj_v i.1 ((j.1 + 1) % L) hiL (Nat.mod_lt _ hL_spec.1) h1
      have hb := hinj_v ((i.1 + 1) % L) j.1 (Nat.mod_lt _ hL_spec.1) hjL h2
      by_cases h1lt : j.1 + 1 < L <;> by_cases h2lt : i.1 + 1 < L
      · rw [Nat.mod_eq_of_lt h1lt] at ha; rw [Nat.mod_eq_of_lt h2lt] at hb; omega
      · have : i.1 + 1 = L := by omega
        rw [Nat.mod_eq_of_lt h1lt] at ha; rw [this, Nat.mod_self] at hb; omega
      · have : j.1 + 1 = L := by omega
        rw [this, Nat.mod_self] at ha; rw [Nat.mod_eq_of_lt h2lt] at hb; omega
      · omega
  refine ⟨C, E_C, by simp [C]; exact hL4, hC_nd, by simp [C, E_C], hEC_nd, hC_eq_V, hEC_eq_E, fun i => ?_⟩
  have hiL : i.1 < L := by simpa [C] using i.2
  have hgetE : E_C.getD i.1 0 = edg i.1 := by
    rw [List.getD_eq_getElem _ _ (by simp [E_C]; omega)]; simp [E_C]
  obtain ⟨h, _, hJ, _⟩ := hstep_joins i.1
  refine ⟨by rw [hgetE]; exact h, ?_⟩
  have hfin : (⟨E_C.getD i.1 0, by rw [hgetE]; exact h⟩ : Fin G.m) = ⟨edg i.1, h⟩ := Fin.ext hgetE
  rw [hfin]
  have hci : C[i] = vert i.1 := by simp [C]
  have hcn : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)) = vert (i.1 + 1) := by
    simp only [C, List.length_ofFn, List.getElem_ofFn]
    by_cases hlt : i.1 + 1 < L
    · rw [Nat.mod_eq_of_lt hlt]
    · have hkL : i.1 + 1 = L := by omega
      rw [hkL, Nat.mod_self, hL_closed]
  rw [hci, hcn]; exact hJ

/-- **Two-crossing-edges characterization of boundary cycle intervals** (Section 9):
for a simple cycle `(C, E_C)` of length `L ≥ 4`, a nonempty proper subset `A ⊊ C` is a cyclic
interval (`IsIntervalPartition C A (C.toFinset \ A)`) if and only if exactly `2` edges of `E_C`
have one endpoint in `A` and one endpoint in `C \ A`. -/
private theorem isIntervalPartition_iff_two_crossing {G : Graph} {C E_C : List ℕ}
    (hL4 : 4 ≤ C.length) (hC_nd : C.Nodup) (hEC_len : E_C.length = C.length) (hEC_nd : E_C.Nodup)
    (hjoins : ∀ i : Fin C.length, ∃ h : E_C.getD i.1 0 < G.m,
      Joins (G.edge ⟨E_C.getD i.1 0, h⟩) C[i]
        (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i))))
    {A : Finset ℕ} (hA_sub : A ⊆ C.toFinset) (hA_ne : A.Nonempty) (hB_ne : (C.toFinset \ A).Nonempty) :
    IsIntervalPartition C A (C.toFinset \ A) ↔
      ∃ e₁ ∈ E_C.toFinset, ∃ e₂ ∈ E_C.toFinset, e₁ ≠ e₂ ∧
        (∃ h : e₁ < G.m, ∃ u ∈ A, ∃ v ∈ C.toFinset \ A, Joins (G.edge ⟨e₁, h⟩) u v) ∧
        (∃ h : e₂ < G.m, ∃ u ∈ A, ∃ v ∈ C.toFinset \ A, Joins (G.edge ⟨e₂, h⟩) u v) ∧
        ∀ e₃ ∈ E_C.toFinset,
          (∃ h : e₃ < G.m, ∃ u ∈ A, ∃ v ∈ C.toFinset \ A, Joins (G.edge ⟨e₃, h⟩) u v) →
          e₃ = e₁ ∨ e₃ = e₂ := by
  classical
  let L := C.length
  let B := C.toFinset \ A
  -- Bijection between `i : Fin L` and `E_C[i] ∈ E_C.toFinset`, showing `E_C[i]` crosses `(A, B)` iff `(C[i] ∈ A) ≠ (C[(i+1)%L] ∈ A)`.
  let isCross (i : Fin L) : Prop :=
    (C[i] ∈ A ∧ C[(i.1 + 1) % L]'(Nat.mod_lt _ (Fin.pos i)) ∉ A) ∨
    (C[i] ∉ A ∧ C[(i.1 + 1) % L]'(Nat.mod_lt _ (Fin.pos i)) ∈ A)
  have hcross_iff : ∀ i : Fin L,
      (∃ h : E_C.getD i.1 0 < G.m, ∃ u ∈ A, ∃ v ∈ B, Joins (G.edge ⟨E_C.getD i.1 0, h⟩) u v) ↔ isCross i := by
    intro i
    obtain ⟨h, hJ⟩ := hjoins i
    have hciB : C[i] ∈ C.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.2)
    have hcnB : C[(i.1 + 1) % L]'(Nat.mod_lt _ (Fin.pos i)) ∈ C.toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem _)
    constructor
    · rintro ⟨h', u, huA, v, hvB, hJuv⟩
      have hsame : (u = C[i] ∧ v = C[(i.1 + 1) % L]'(Nat.mod_lt _ (Fin.pos i))) ∨
          (u = C[(i.1 + 1) % L]'(Nat.mod_lt _ (Fin.pos i)) ∧ v = C[i]) := by
        rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJuv with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨h3.symm.trans h1, h4.symm.trans h2⟩
        · exact Or.inr ⟨h4.symm.trans h2, h3.symm.trans h1⟩
        · exact Or.inr ⟨h3.symm.trans h1, h4.symm.trans h2⟩
        · exact Or.inl ⟨h4.symm.trans h2, h3.symm.trans h1⟩
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨huA, (Finset.mem_sdiff.mp hvB).2⟩
      · exact Or.inr ⟨(Finset.mem_sdiff.mp hvB).2, huA⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h, C[i], h1, C[(i.1 + 1) % L]'(Nat.mod_lt _ (Fin.pos i)), Finset.mem_sdiff.mpr ⟨hcnB, h2⟩, hJ⟩
      · exact ⟨h, C[(i.1 + 1) % L]'(Nat.mod_lt _ (Fin.pos i)), h2, C[i], Finset.mem_sdiff.mpr ⟨hciB, h1⟩, hJ.symm⟩
  have hEC_bij : ∀ e, e ∈ E_C.toFinset ↔ ∃ i : Fin L, E_C.getD i.1 0 = e := by
    intro e; rw [List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, by omega⟩, by rw [List.getD_eq_getElem _ _ hk]⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.1, by omega, by rw [List.getD_eq_getElem _ _ (by omega)]⟩
  have hEC_inj : ∀ i j : Fin L, E_C.getD i.1 0 = E_C.getD j.1 0 → i = j := by
    intro i j hEq
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hEC_nd).mp hEq)
  -- Translate RHS into: `∃ i₁ i₂ : Fin L, i₁ ≠ i₂ ∧ isCross i₁ ∧ isCross i₂ ∧ ∀ i₃, isCross i₃ → i₃ = i₁ ∨ i₃ = i₂`.
  have hrhs_iff :
      (∃ e₁ ∈ E_C.toFinset, ∃ e₂ ∈ E_C.toFinset, e₁ ≠ e₂ ∧
        (∃ h : e₁ < G.m, ∃ u ∈ A, ∃ v ∈ B, Joins (G.edge ⟨e₁, h⟩) u v) ∧
        (∃ h : e₂ < G.m, ∃ u ∈ A, ∃ v ∈ B, Joins (G.edge ⟨e₂, h⟩) u v) ∧
        ∀ e₃ ∈ E_C.toFinset,
          (∃ h : e₃ < G.m, ∃ u ∈ A, ∃ v ∈ B, Joins (G.edge ⟨e₃, h⟩) u v) → e₃ = e₁ ∨ e₃ = e₂) ↔
      (∃ i₁ i₂ : Fin L, i₁ ≠ i₂ ∧ isCross i₁ ∧ isCross i₂ ∧ ∀ i₃ : Fin L, isCross i₃ → i₃ = i₁ ∨ i₃ = i₂) := by
    constructor
    · rintro ⟨e₁, he₁, e₂, he₂, hne, hc1, hc2, hall⟩
      obtain ⟨i₁, rfl⟩ := (hEC_bij e₁).mp he₁
      obtain ⟨i₂, rfl⟩ := (hEC_bij e₂).mp he₂
      refine ⟨i₁, i₂, fun h => hne (congrArg (fun k : Fin L => E_C.getD k.1 0) h),
        (hcross_iff i₁).mp hc1, (hcross_iff i₂).mp hc2, fun i₃ hc3 => ?_⟩
      rcases hall _ ((hEC_bij _).mpr ⟨i₃, rfl⟩) ((hcross_iff i₃).mpr hc3) with h1 | h2
      · exact Or.inl (hEC_inj i₃ i₁ h1)
      · exact Or.inr (hEC_inj i₃ i₂ h2)
    · rintro ⟨i₁, i₂, hne, hc1, hc2, hall⟩
      refine ⟨E_C.getD i₁.1 0, (hEC_bij _).mpr ⟨i₁, rfl⟩, E_C.getD i₂.1 0, (hEC_bij _).mpr ⟨i₂, rfl⟩,
        fun h => hne (hEC_inj i₁ i₂ h), (hcross_iff i₁).mpr hc1, (hcross_iff i₂).mpr hc2, fun e₃ he₃ hc3 => ?_⟩
      obtain ⟨i₃, rfl⟩ := (hEC_bij e₃).mp he₃
      rcases hall i₃ ((hcross_iff i₃).mp hc3) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  rw [hrhs_iff]
  have hgetD_C : ∀ k, C.getD (k % L) 0 = C[k % L]'(Nat.mod_lt _ (by omega)) := fun k =>
    List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))
  constructor
  · -- `→`: `A` is a segment of length `1 ≤ len < L` starting at `i₀`.
    rintro ⟨⟨i₀, len, hlen_le, hA_eq⟩, _, _, _, _, _⟩
    have hlen_pos : 0 < len := by
      obtain ⟨a, ha⟩ := hA_ne
      have ha' : a ∈ (A : Set ℕ) := ha; rw [hA_eq] at ha'
      obtain ⟨j, hj, _⟩ := ha'; omega
    have hlen_lt : len < L := by
      obtain ⟨b, hb⟩ := hB_ne
      obtain ⟨hbC, hbA⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hbC)
      by_contra hge; have hlenL : len = L := by omega
      apply hbA; change C[k]'hk ∈ (A : Set ℕ); rw [hA_eq]
      let j := (k + L - i₀ % L) % L
      refine ⟨j, by rw [hlenL]; exact Nat.mod_lt _ (by omega), ?_⟩
      rw [hgetD_C]; congr 1
      have hmod : (i₀ + j) % L = k := by
        dsimp only [j]
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
        have h1 : i₀ % L + (k + L - i₀ % L) = k + L := by have := Nat.mod_lt i₀ (by omega : 0 < L); omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      exact hmod
    have hmem_idx : ∀ t : Fin L, C[t] ∈ A ↔ (t.1 + L - i₀ % L) % L < len := by
      intro t
      have h_eq : C[t] ∈ A ↔ C[t] ∈ (A : Set ℕ) := Iff.rfl
      rw [h_eq, hA_eq]; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, hget⟩
        rw [hgetD_C] at hget
        have ht_eq : (i₀ + j) % L = t.1 := (List.Nodup.getElem_inj_iff hC_nd).mp hget
        have hsub : (t.1 + L - i₀ % L) % L = j := by
          rw [← ht_eq, ← Nat.mod_add_mod]
          have hmod_lt := Nat.mod_lt i₀ (by omega : 0 < L)
          by_cases hsum : i₀ % L + j < L
          · rw [Nat.mod_eq_of_lt hsum, show i₀ % L + j + L - i₀ % L = j + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hsub1 : (i₀ % L + j) % L = i₀ % L + j - L := by
              calc (i₀ % L + j) % L = ((i₀ % L + j - L) + L) % L := by congr 1; omega
                _ = (i₀ % L + j - L) % L := Nat.add_mod_right _ _
                _ = i₀ % L + j - L := Nat.mod_eq_of_lt (by omega)
            rw [hsub1, show i₀ % L + j - L + L - i₀ % L = j by omega, Nat.mod_eq_of_lt (by omega)]
        omega
      · intro hlt
        refine ⟨(t.1 + L - i₀ % L) % L, hlt, ?_⟩
        rw [hgetD_C]; congr 1
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
        have hmod_lt := Nat.mod_lt i₀ (by omega : 0 < L)
        rw [show i₀ % L + (t.1 + L - i₀ % L) = t.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
    let i₁ : Fin L := ⟨(i₀ + len - 1) % L, Nat.mod_lt _ (by omega)⟩
    let i₂ : Fin L := ⟨(i₀ + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    have hshift_eval : ∀ k < L, ((i₀ + k) % L + L - i₀ % L) % L = k := fun k hk => by
      rw [← Nat.mod_add_mod]; have hmod_lt := Nat.mod_lt i₀ (by omega : 0 < L)
      by_cases hsum : i₀ % L + k < L
      · rw [Nat.mod_eq_of_lt hsum, show i₀ % L + k + L - i₀ % L = k + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hsub1 : (i₀ % L + k) % L = i₀ % L + k - L := by
          calc (i₀ % L + k) % L = ((i₀ % L + k - L) + L) % L := by congr 1; omega
            _ = (i₀ % L + k - L) % L := Nat.add_mod_right _ _
            _ = i₀ % L + k - L := Nat.mod_eq_of_lt (by omega)
        rw [hsub1, show i₀ % L + k - L + L - i₀ % L = k by omega, Nat.mod_eq_of_lt hk]
    have hi1_shift : (i₁.1 + L - i₀ % L) % L = len - 1 := by
      dsimp only [i₁]; rw [show i₀ + len - 1 = i₀ + (len - 1) by omega]; exact hshift_eval (len - 1) (by omega)
    have hi2_shift : (i₂.1 + L - i₀ % L) % L = L - 1 := by
      dsimp only [i₂]; rw [show i₀ + L - 1 = i₀ + (L - 1) by omega]; exact hshift_eval (L - 1) (by omega)
    have hi1_next : ((i₁.1 + 1) % L + L - i₀ % L) % L = len := by
      dsimp only [i₁]
      rw [Nat.mod_add_mod, show i₀ + len - 1 + 1 = i₀ + len by omega]; exact hshift_eval len hlen_lt
    have hi2_next : ((i₂.1 + 1) % L + L - i₀ % L) % L = 0 := by
      dsimp only [i₂]
      rw [Nat.mod_add_mod, show i₀ + L - 1 + 1 = i₀ + L by omega, Nat.add_mod_right]
      have hmod_lt := Nat.mod_lt i₀ (by omega : 0 < L)
      rw [show i₀ % L + L - i₀ % L = L by omega, Nat.mod_self]
    refine ⟨i₁, i₂, fun h => by have := congrArg (fun t : Fin L => (t.1 + L - i₀ % L) % L) h; rw [hi1_shift, hi2_shift] at this; omega,
      Or.inl ⟨(hmem_idx i₁).mpr (by rw [hi1_shift]; omega),
        fun h => by have := (hmem_idx ⟨(i₁.1 + 1) % L, Nat.mod_lt _ (Fin.pos i₁)⟩).mp h; rw [hi1_next] at this; omega⟩,
      Or.inr ⟨fun h => by have := (hmem_idx i₂).mp h; rw [hi2_shift] at this; omega,
        (hmem_idx ⟨(i₂.1 + 1) % L, Nat.mod_lt _ (Fin.pos i₂)⟩).mpr (by rw [hi2_next]; omega)⟩,
      fun i₃ hc3 => ?_⟩
    let d3 := (i₃.1 + L - i₀ % L) % L
    have hd3_lt : d3 < L := Nat.mod_lt _ (by omega)
    have hd3_next : ((i₃.1 + 1) % L + L - i₀ % L) % L = (d3 + 1) % L := by
      have hmod_lt := Nat.mod_lt i₀ (by omega : 0 < L)
      have h3 : (i₃.1 + L - i₀ % L) % L = d3 := rfl
      have hback : (i₀ + d3) % L = i₃.1 := by
        dsimp only [d3]; rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
          show i₀ % L + (i₃.1 + L - i₀ % L) = i₃.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i₃.2]
      rw [← hback, Nat.mod_add_mod, show i₀ + d3 + 1 = i₀ + (d3 + 1) by omega]
      by_cases hlt : d3 + 1 < L
      · rw [Nat.mod_eq_of_lt hlt]; exact hshift_eval (d3 + 1) hlt
      · have hEq : d3 + 1 = L := by omega
        rw [hEq, Nat.mod_self, Nat.add_mod_right, show i₀ % L + L - i₀ % L = L by omega, Nat.mod_self]
    have h1 := hmem_idx i₃
    have h2 := hmem_idx ⟨(i₃.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
    have hd3_cases : d3 = len - 1 ∨ d3 = L - 1 := by
      rcases hc3 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hlt1 : d3 < len := h1.mp ha
        have hge2 : ¬ (d3 + 1) % L < len := by rw [← hd3_next]; exact mt h2.mpr hb
        rw [Nat.mod_eq_of_lt (by omega)] at hge2; left; omega
      · have hge1 : ¬ d3 < len := mt h1.mpr ha
        have hlt2 : (d3 + 1) % L < len := by rw [← hd3_next]; exact h2.mp hb
        by_cases hlt : d3 + 1 < L
        · rw [Nat.mod_eq_of_lt hlt] at hlt2; omega
        · right; omega
    have hinj_d : ∀ a b : Fin L, (a.1 + L - i₀ % L) % L = (b.1 + L - i₀ % L) % L → a = b := by
      intro a b hEq
      have hmod_lt := Nat.mod_lt i₀ (by omega : 0 < L)
      have ha' : (i₀ + (a.1 + L - i₀ % L) % L) % L = a.1 := by
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show i₀ % L + (a.1 + L - i₀ % L) = a.1 + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
      have hb' : (i₀ + (b.1 + L - i₀ % L) % L) % L = b.1 := by
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show i₀ % L + (b.1 + L - i₀ % L) = b.1 + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
      exact Fin.ext (by rw [← ha', ← hb', hEq])
    rcases hd3_cases with h | h
    · exact Or.inl (hinj_d i₃ i₁ (h.trans hi1_shift.symm))
    · exact Or.inr (hinj_d i₃ i₂ (h.trans hi2_shift.symm))
  · -- `←`: Exactly 2 transitions `{i₁, i₂}` around `C` implies `A` and `B` are complementary segments!
    rintro ⟨i₁, i₂, hne, hc1, hc2, hall⟩
    -- Find an entry transition `s` (`C[s] ∉ A ∧ C[(s+1)%L] ∈ A`) and exit transition `t` (`C[t] ∈ A ∧ C[(t+1)%L] ∉ A`).
    have hex_entry : ∃ s : Fin L, C[s] ∉ A ∧ C[(s.1 + 1) % L]'(Nat.mod_lt _ (Fin.pos s)) ∈ A := by
      obtain ⟨b, hb⟩ := hB_ne; obtain ⟨hbC, hbA⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨kb, hkb, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hbC)
      obtain ⟨a, ha⟩ := hA_ne
      obtain ⟨ka, hka, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hA_sub ha))
      have hex_step : ∃ d < L, C[(kb + d) % L]'(Nat.mod_lt _ (by omega)) ∈ A := by
        let d := (ka + L - kb) % L
        refine ⟨d, Nat.mod_lt _ (by omega), ?_⟩
        have hmod : (kb + d) % L = ka := by
          dsimp only [d]; rw [Nat.add_mod_mod,
            show kb + (ka + L - kb) = ka + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hka]
        simpa only [hmod] using ha
      let d0 := Nat.find hex_step
      have hd0 : d0 < L ∧ C[(kb + d0) % L]'(Nat.mod_lt _ (by omega)) ∈ A := Nat.find_spec hex_step
      have hd0_pos : 0 < d0 := by
        by_contra h0; have h0' : d0 = 0 := by omega
        have hEq : C[(kb + d0) % L]'(Nat.mod_lt _ (by omega)) = C[kb]'hkb := by
          congr 1; rw [h0', Nat.add_zero, Nat.mod_eq_of_lt hkb]
        exact hbA (hEq ▸ hd0.2)
      have hprev : C[(kb + (d0 - 1)) % L]'(Nat.mod_lt _ (by omega)) ∉ A := by
        intro h; exact Nat.find_min hex_step (by omega : d0 - 1 < d0) ⟨by omega, h⟩
      refine ⟨⟨(kb + (d0 - 1)) % L, Nat.mod_lt _ (by omega)⟩, hprev, ?_⟩
      simpa only [Nat.mod_add_mod, show kb + (d0 - 1) + 1 = kb + d0 by omega] using hd0.2
    have hex_exit : ∃ t : Fin L, C[t] ∈ A ∧ C[(t.1 + 1) % L]'(Nat.mod_lt _ (Fin.pos t)) ∉ A := by
      obtain ⟨a, ha⟩ := hA_ne
      obtain ⟨ka, hka, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hA_sub ha))
      obtain ⟨b, hb⟩ := hB_ne; obtain ⟨hbC, hbA⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨kb, hkb, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hbC)
      have hex_step : ∃ d < L, C[(ka + d) % L]'(Nat.mod_lt _ (by omega)) ∉ A := by
        let d := (kb + L - ka) % L
        refine ⟨d, Nat.mod_lt _ (by omega), ?_⟩
        have hmod : (ka + d) % L = kb := by
          dsimp only [d]; rw [Nat.add_mod_mod,
            show ka + (kb + L - ka) = kb + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hkb]
        simpa only [hmod] using hbA
      let d0 := Nat.find hex_step
      have hd0 : d0 < L ∧ C[(ka + d0) % L]'(Nat.mod_lt _ (by omega)) ∉ A := Nat.find_spec hex_step
      have hd0_pos : 0 < d0 := by
        by_contra h0; have h0' : d0 = 0 := by omega
        have hEq : C[(ka + d0) % L]'(Nat.mod_lt _ (by omega)) = C[ka]'hka := by
          congr 1; rw [h0', Nat.add_zero, Nat.mod_eq_of_lt hka]
        exact (hEq ▸ hd0.2) ha
      have hprev : C[(ka + (d0 - 1)) % L]'(Nat.mod_lt _ (by omega)) ∈ A := by
        by_contra h; exact Nat.find_min hex_step (by omega : d0 - 1 < d0) ⟨by omega, h⟩
      refine ⟨⟨(ka + (d0 - 1)) % L, Nat.mod_lt _ (by omega)⟩, hprev, ?_⟩
      simpa only [Nat.mod_add_mod, show ka + (d0 - 1) + 1 = ka + d0 by omega] using hd0.2
    obtain ⟨s, hs_out, hs_in⟩ := hex_entry
    obtain ⟨t, ht_in, ht_out⟩ := hex_exit
    have hst_ne : s ≠ t := fun h => hs_out (h ▸ ht_in)
    have hall_st : ∀ i : Fin L, isCross i → i = s ∨ i = t := by
      have hs_c : isCross s := Or.inr ⟨hs_out, hs_in⟩
      have ht_c : isCross t := Or.inl ⟨ht_in, ht_out⟩
      rcases hall s hs_c with h1 | h1 <;> rcases hall t ht_c with h2 | h2
      · exact absurd (h1.trans h2.symm) hst_ne
      · intro i hi; rw [h1, h2]; exact hall i hi
      · intro i hi; rw [h1, h2]; exact (hall i hi).symm
      · exact absurd (h1.trans h2.symm) hst_ne
    -- Start `A` at `i₀ = (s + 1) % L` with length `len = (t + L - s) % L` (`1 ≤ len < L`).
    let i₀ := (s.1 + 1) % L
    let len := (t.1 + L - s.1) % L
    have hlen_pos : 0 < len := by
      by_contra h0; have hlen0 : len = 0 := by omega
      have hst : s.1 = t.1 := by
        dsimp only [len] at hlen0
        by_cases hle : s.1 ≤ t.1
        · rw [show t.1 + L - s.1 = (t.1 - s.1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hlen0; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hlen0; omega
      exact hst_ne (Fin.ext hst)
    have hlen_lt : len < L := Nat.mod_lt _ (by omega)
    -- For `j < len`, `C[(i₀ + j) % L] ∈ A` (by induction on `j`, since no transition occurs before `t`!).
    have hin_A : ∀ j < len, C[(i₀ + j) % L]'(Nat.mod_lt _ (by omega)) ∈ A := by
      intro j; induction j with
      | zero => intro _; simpa [i₀] using hs_in
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        by_contra hnot
        let idx : Fin L := ⟨(i₀ + j) % L, Nat.mod_lt _ (by omega)⟩
        have hnext_eq : (idx.1 + 1) % L = (i₀ + (j + 1)) % L := by
          dsimp only [idx]; rw [Nat.mod_add_mod, show i₀ + j + 1 = i₀ + (j + 1) by omega]
        have hc : isCross idx := Or.inl ⟨hprev, by simpa only [hnext_eq] using hnot⟩
        have hdist : (idx.1 + L - s.1) % L = j + 1 := by
          dsimp only [idx, i₀]
          rw [Nat.mod_add_mod, show s.1 + 1 + j = s.1 + (j + 1) by omega]
          by_cases hsum : s.1 + (j + 1) < L
          · rw [Nat.mod_eq_of_lt hsum, show s.1 + (j + 1) + L - s.1 = (j + 1) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hsub1 : (s.1 + (j + 1)) % L = s.1 + (j + 1) - L := by
              calc (s.1 + (j + 1)) % L = ((s.1 + (j + 1) - L) + L) % L := by congr 1; omega
                _ = (s.1 + (j + 1) - L) % L := Nat.add_mod_right _ _
                _ = s.1 + (j + 1) - L := Nat.mod_eq_of_lt (by omega)
            rw [hsub1, show s.1 + (j + 1) - L + L - s.1 = j + 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rcases hall_st idx hc with h | h
        · rw [h, show s.1 + L - s.1 = L by omega, Nat.mod_self] at hdist; omega
        · rw [h] at hdist; change len = j + 1 at hdist; omega
    -- For `j < L - len`, `C[(i₀ + len + j) % L] ∉ A` (by induction on `j`, since no transition occurs before `s`!).
    have hout_A : ∀ j < L - len, C[(i₀ + len + j) % L]'(Nat.mod_lt _ (by omega)) ∉ A := by
      have ht_mod : (i₀ + len) % L = (t.1 + 1) % L := by
        dsimp only [i₀, len]
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        by_cases hle : s.1 ≤ t.1
        · rw [show s.1 + 1 + (t.1 + L - s.1) = (t.1 + 1) + L by omega, Nat.add_mod_right]
        · rw [show s.1 + 1 + (t.1 + L - s.1) = (t.1 + 1) + L by omega, Nat.add_mod_right]
      intro j; induction j with
      | zero => intro _; simpa only [Nat.add_zero, ht_mod] using ht_out
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        intro hin
        let idx : Fin L := ⟨(i₀ + len + j) % L, Nat.mod_lt _ (by omega)⟩
        have hnext_eq : (idx.1 + 1) % L = (i₀ + len + (j + 1)) % L := by
          dsimp only [idx]; rw [Nat.mod_add_mod, show i₀ + len + j + 1 = i₀ + len + (j + 1) by omega]
        have hc : isCross idx := Or.inr ⟨hprev, by simpa only [hnext_eq] using hin⟩
        have hdist : (idx.1 + L - s.1) % L = len + j + 1 := by
          dsimp only [idx, i₀]
          have h1 : (s.1 + 1) % L + len + j = (s.1 + 1) % L + (len + j) := by omega
          rw [h1, Nat.mod_add_mod, show s.1 + 1 + (len + j) = s.1 + (len + j + 1) by omega]
          by_cases hsum : s.1 + (len + j + 1) < L
          · rw [Nat.mod_eq_of_lt hsum, show s.1 + (len + j + 1) + L - s.1 = (len + j + 1) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hsub1 : (s.1 + (len + j + 1)) % L = s.1 + (len + j + 1) - L := by
              calc (s.1 + (len + j + 1)) % L = ((s.1 + (len + j + 1) - L) + L) % L := by congr 1; omega
                _ = (s.1 + (len + j + 1) - L) % L := Nat.add_mod_right _ _
                _ = s.1 + (len + j + 1) - L := Nat.mod_eq_of_lt (by omega)
            rw [hsub1, show s.1 + (len + j + 1) - L + L - s.1 = len + j + 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rcases hall_st idx hc with h | h
        · rw [h, show s.1 + L - s.1 = L by omega, Nat.mod_self] at hdist; omega
        · rw [h] at hdist; change len = len + j + 1 at hdist; omega
    -- Assemble `IsIntervalPartition C A B`!
    refine ⟨⟨i₀, len, by omega, ?_⟩, ⟨(i₀ + len) % L, L - len, by omega, ?_⟩,
      hA_ne, hB_ne, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub⟩
    · ext v; simp only [Finset.mem_coe, Set.mem_ofPred_eq]
      constructor
      · intro hvA
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hA_sub hvA))
        let d := (k + L - i₀) % L
        have hd_lt : d < L := Nat.mod_lt _ (by omega)
        have hi0_lt : i₀ < L := Nat.mod_lt _ (by omega)
        have hback : (i₀ + d) % L = k := by
          dsimp only [d]; rw [Nat.add_mod_mod,
            show i₀ + (k + L - i₀) = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        have hd_len : d < len := by
          by_contra hge
          have hnot := hout_A (d - len) (by omega)
          rw [show i₀ + len + (d - len) = i₀ + d by omega] at hnot
          exact hnot (by simpa only [hback] using hvA)
        exact ⟨d, hd_len, by rw [hgetD_C]; congr 1⟩
      · rintro ⟨j, hj, rfl⟩; rw [hgetD_C]; exact hin_A j hj
    · ext v; simp only [Finset.mem_coe, Finset.mem_sdiff, List.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hvC, hvA⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvC
        let d := (k + L - i₀) % L
        have hd_lt : d < L := Nat.mod_lt _ (by omega)
        have hi0_lt : i₀ < L := Nat.mod_lt _ (by omega)
        have hback : (i₀ + d) % L = k := by
          dsimp only [d]; rw [Nat.add_mod_mod,
            show i₀ + (k + L - i₀) = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        have hd_ge : len ≤ d := by
          by_contra hlt; exact hvA (by simpa only [hback] using hin_A d (by omega))
        refine ⟨d - len, by omega, ?_⟩
        rw [hgetD_C]; congr 1
        rw [Nat.mod_add_mod, show i₀ + len + (d - len) = i₀ + d by omega]; exact hback
      · rintro ⟨j, hj, rfl⟩
        rw [hgetD_C]
        have hmod : ((i₀ + len) % L + j) % L = (i₀ + len + j) % L := Nat.mod_add_mod _ _ _
        exact ⟨List.getElem_mem _, by simpa only [hmod] using hout_A j hj⟩

/-- Two valid graphs with the same vertex count and adjacency relation share the exact same
`H`-minor existence (for valid irreflexive `H`) and the exact same sphere embeddability. -/
private lemma hasMinor_iff_of_adj_eq {H G₁ G₂ : Graph}
    (hH_val : H.IsValid) (hH_irrefl : ∀ e ∈ H.edges, e.1 ≠ e.2)
    (hn : G₁.n = G₂.n) (hadj : ∀ u v, G₁.adj.Adj u v ↔ G₂.adj.Adj u v) :
    H.HasMinor G₁ ↔ H.HasMinor G₂ := by
  have hdir : ∀ {A B : Graph}, A.n = B.n → (∀ u v, A.adj.Adj u v ↔ B.adj.Adj u v) →
      H.HasMinor A → H.HasMinor B := by
    intro A B hn' hadj' ⟨M, hM⟩
    have hB_adj : ∀ {u v}, A.adj.Adj u v → B.adj.Adj u v := fun h => (hadj' _ _).mp h
    obtain ⟨M', hM', _⟩ := exists_minorModel_of_branches (G := B) hH_val
      (fun i => M.branch.getD i.1 [])
      (fun i v hv => hn' ▸ hM.2.2.1 i.1 i.2 v hv)
      (fun i => by
        have hc := hM.2.2.2.1 i.1 i.2
        refine { nonempty := hc.nonempty, preconnected := fun a b => ?_ }
        obtain ⟨q⟩ := hc.preconnected a b
        let hom : (A.adj.induce (M.branchSet i.1)) →g (B.adj.induce (M.branchSet i.1)) :=
          { toFun := id, map_rel' := fun h => hB_adj h }
        exact ⟨q.map hom⟩)
      (fun i j hij => hM.2.2.2.2.1 i.1 i.2 j.1 j.2 (fun h => hij (Fin.ext h)))
      (fun j => by
        have hlt := hH_val _ (List.getElem_mem j.2)
        have hne := hH_irrefl _ (List.getElem_mem j.2)
        obtain ⟨hgm, a, ha, b, hb, hJ⟩ := hM.2.2.2.2.2 j
        have hab_ne : a ≠ b := fun h =>
          Set.disjoint_left.mp (hM.2.2.2.2.1 _ hlt.1 _ hlt.2 hne) ha (h ▸ hb)
        exact ⟨hlt.1, hlt.2, a, ha, b, hb, hB_adj ⟨hab_ne, _, List.getElem_mem hgm, hJ⟩⟩)
    exact ⟨M', hM'⟩
  exact ⟨hdir hn hadj, hdir hn.symm fun u v => (hadj u v).symm⟩

private lemma embedsIn_sphere_iff_of_adj_eq {G₁ G₂ : Graph}
    (h1 : G₁.IsValid) (h2 : G₂.IsValid) (hn : G₁.n = G₂.n)
    (hadj : ∀ u v, G₁.adj.Adj u v ↔ G₂.adj.Adj u v) :
    G₁.EmbedsIn 2 True ↔ G₂.EmbedsIn 2 True := by
  rw [embedsIn_sphere_iff_adj_nodeMap h1, embedsIn_sphere_iff_adj_nodeMap h2]
  constructor
  · rintro ⟨M, hM, hχ, hnodes, hadjM⟩
    exact ⟨M, hM, hχ, fun v hv => hnodes v (hn.symm ▸ hv), fun u v h => hadjM u v ((hadj u v).mpr h)⟩
  · rintro ⟨M, hM, hχ, hnodes, hadjM⟩
    exact ⟨M, hM, hχ, fun v hv => hnodes v (hn ▸ hv), fun u v h => hadjM u v ((hadj u v).mp h)⟩

/-- Simplify a graph `G` (removing loops and parallel copies while keeping `n` and `adj`). -/
private noncomputable def t71Simplify (G : Graph) : Graph where
  n := G.n
  edges :=
    open Classical in
    (List.range G.n).flatMap fun u =>
      (List.range G.n).filterMap fun v =>
        if u < v ∧ G.adj.Adj u v then some (u, v) else none

private lemma t71Simplify_isSimple {G : Graph} : (t71Simplify G).IsSimple := by
  classical
  have hmem : ∀ e, e ∈ (t71Simplify G).edges ↔ e.1 < e.2 ∧ e.2 < G.n ∧ G.adj.Adj e.1 e.2 := by
    intro e; simp only [t71Simplify, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨u, _, v, hv, h⟩; split_ifs at h with hc
      simp only [Option.some.injEq] at h; subst h; exact ⟨hc.1, hv, hc.2⟩
    · rintro ⟨hlt, hv, hadj⟩; exact ⟨e.1, by omega, e.2, hv, by simp [hlt, hadj]⟩
  refine ⟨fun e he => by obtain ⟨h1, h2, _⟩ := (hmem e).mp he; exact ⟨by change e.1 < G.n; omega, h2⟩,
    fun e he => by obtain ⟨h1, _, _⟩ := (hmem e).mp he; omega, ?_⟩
  have hnd : (t71Simplify G).edges.Nodup := by
    dsimp only [t71Simplify]; rw [List.nodup_flatMap]
    refine ⟨fun u _ => List.Nodup.filterMap (fun v₁ v₂ e h1 h2 => by
      split_ifs at h1 h2
      · exact congrArg Prod.snd ((Option.some.inj h1).trans (Option.some.inj h2).symm)
      · cases h2
      · cases h1
      · cases h1) List.nodup_range,
      List.nodup_range.imp_of_mem fun {u₁ u₂} _ _ hne => by
        dsimp only [Function.onFun]
        rw [List.disjoint_iff_ne]; intro e₁ he₁ e₂ he₂
        simp only [List.mem_filterMap, List.mem_range] at he₁ he₂
        obtain ⟨_, _, h1⟩ := he₁; obtain ⟨_, _, h2⟩ := he₂
        split_ifs at h1; split_ifs at h2
        simp only [Option.some.injEq] at h1 h2; subst h1; subst h2
        exact fun h => hne (congrArg Prod.fst h)⟩
  rw [List.nodup_map_iff_inj_on hnd]
  intro e₁ he₁ e₂ he₂ hsym
  obtain ⟨h1, _, _⟩ := (hmem e₁).mp he₁; obtain ⟨h2, _, _⟩ := (hmem e₂).mp he₂
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Prod.ext ha hb
  · omega

private lemma t71Simplify_adj_iff {G : Graph} (hG : G.IsValid) {u v : ℕ} :
    (t71Simplify G).adj.Adj u v ↔ G.adj.Adj u v := by
  classical
  have hmem : ∀ e, e ∈ (t71Simplify G).edges ↔ e.1 < e.2 ∧ e.2 < G.n ∧ G.adj.Adj e.1 e.2 := by
    intro e; simp only [t71Simplify, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨a, _, b, hb, h⟩; split_ifs at h with hc
      simp only [Option.some.injEq] at h; subst h; exact ⟨hc.1, hb, hc.2⟩
    · rintro ⟨hlt, hb, hadj⟩; exact ⟨e.1, by omega, e.2, hb, by simp [hlt, hadj]⟩
  constructor
  · rintro ⟨_, e, he, hJ⟩
    obtain ⟨_, _, hadj⟩ := (hmem e).mp he
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  · intro hadj
    have ⟨hne, e, he, hJ⟩ := hadj
    have hlt := hG e he
    have hu : u < G.n := by rcases hJ with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hlt.1; exact hlt.2
    have hv : v < G.n := by rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hlt.2; exact hlt.1
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨hne, (u, v), (hmem (u, v)).mpr ⟨h, hv, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (v, u), (hmem (v, u)).mpr ⟨h, hu, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

private lemma k5_k33_no_minor_iff_embedsIn_sphere {G : Graph} (hG : G.IsValid) :
    (¬ (completeGraph 5).HasMinor G ∧ ¬ (completeBipartite 3 3).HasMinor G) ↔ G.EmbedsIn 2 True := by
  have hK5_val : (completeGraph 5).IsValid := completeGraph_isValid 5
  have hK5_irr : ∀ e ∈ (completeGraph 5).edges, e.1 ≠ e.2 := fun e he => by
    have := (completeGraph_isSimple 5).2.1 e he; exact this
  have hK33_val : (completeBipartite 3 3).IsValid := completeBipartite_isValid 3 3
  have hK33_irr : ∀ e ∈ (completeBipartite 3 3).edges, e.1 ≠ e.2 := fun e he => by
    have := (completeBipartite_isSimple 3 3).2.1 e he; exact this
  have hs_n : (t71Simplify G).n = G.n := rfl
  have hs_adj : ∀ u v, (t71Simplify G).adj.Adj u v ↔ G.adj.Adj u v := fun _ _ => t71Simplify_adj_iff hG
  constructor
  · rintro ⟨h5, h33⟩
    have h5s : ¬ (completeGraph 5).HasMinor (t71Simplify G) :=
      mt (hasMinor_iff_of_adj_eq hK5_val hK5_irr hs_n hs_adj).mp h5
    have h33s : ¬ (completeBipartite 3 3).HasMinor (t71Simplify G) :=
      mt (hasMinor_iff_of_adj_eq hK33_val hK33_irr hs_n hs_adj).mp h33
    exact (embedsIn_sphere_iff_of_adj_eq t71Simplify_isSimple.1 hG hs_n hs_adj).mp
      (wagnerStatement (t71Simplify G) t71Simplify_isSimple h5s h33s)
  · intro hpl
    exact ⟨not_k5_minor_of_planar hG hpl, not_k33_minor_of_planar hG hpl⟩

/-! ### Helper lemmas for `permittedPairFormula_sat_iff` -/

private lemma rimQueryEdgeOrig_inj {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    {k₁ k₂ : ℕ} (h1 : k₁ < (survivingRimEdges J Ω V_F).length)
    (h2 : k₂ < (survivingRimEdges J Ω V_F).length)
    (hEq : rimQueryEdgeOrig J Ω V_F k₁ = rimQueryEdgeOrig J Ω V_F k₂) : k₁ = k₂ := by
  rw [rimQueryEdgeOrig_of_lt h1, rimQueryEdgeOrig_of_lt h2] at hEq
  exact (List.Nodup.getElem_inj_iff (survivingRimEdges_nodup J Ω V_F)).mp (Fin.ext hEq)

private lemma rimQueryEdgeOrig_lt {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    {k : ℕ} (hk : k < (survivingRimEdges J Ω V_F).length) :
    rimQueryEdgeOrig J Ω V_F k < (rimAugGraph J Ω).m := by
  rw [rimQueryEdgeOrig_of_lt hk]; exact ((survivingRimEdges J Ω V_F)[k]'hk).2

private lemma rimQueryLabelled_edge_orig {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    {k : ℕ} (hk : k < (survivingRimEdges J Ω V_F).length) :
    (rimQueryLabelled J Ω V_F).graph.edge ⟨k, by rw [rimQueryLabelled_m]; omega⟩ =
      (rimAugGraph J Ω).edge ⟨rimQueryEdgeOrig J Ω V_F k, rimQueryEdgeOrig_lt hk⟩ := by
  have h1 := rimQueryLabelled_edge_surv (J := J) (Ω := Ω) (V_F := V_F) hk
  have hfin : (⟨rimQueryEdgeOrig J Ω V_F k, rimQueryEdgeOrig_lt hk⟩ : Fin (rimAugGraph J Ω).m) =
      (survivingRimEdges J Ω V_F)[k]'hk := Fin.ext (rimQueryEdgeOrig_of_lt hk)
  rw [hfin]; exact h1

private lemma rimQuery_vLab_iff {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    (c : Fin 7) {u : ℕ} (hu : u < (rimQueryLabelled J Ω V_F).graph.n) :
    (∃ h : u < (rimQueryLabelled J Ω V_F).vLabel.length,
        (rimQueryLabelled J Ω V_F).vLabel[u]'h = c.1) ↔
      rimQueryVLab J Ω V_F u = c.1 := by
  have hu' : u < (rimQueryLabelled J Ω V_F).vLabel.length := by
    dsimp only [rimQueryLabelled] at hu ⊢; rw [List.length_map, List.length_range]; exact hu
  exact ⟨fun ⟨_, h⟩ => by simpa [rimQueryLabelled] using h,
         fun h => ⟨hu', by simpa [rimQueryLabelled] using h⟩⟩

private lemma rimQuery_eLab_lt_surv {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    {k : ℕ} (hk : k < (rimQueryLabelled J Ω V_F).graph.m) (c : ℕ) (hc : c < 3)
    (hlab : ∃ h : k < (rimQueryLabelled J Ω V_F).eLabel.length,
        (rimQueryLabelled J Ω V_F).eLabel[k]'h = c) :
    k < (survivingRimEdges J Ω V_F).length := by
  obtain ⟨h, hEq⟩ := hlab
  by_contra hge
  have hL_m := rimQueryLabelled_m J Ω V_F
  have hv : k - (survivingRimEdges J Ω V_F).length < J.n := by omega
  have hsp := rimQueryLabelled_eLab_spoke (J := J) (Ω := Ω) (V_F := V_F) hv
  have hkeq : (survivingRimEdges J Ω V_F).length + (k - (survivingRimEdges J Ω V_F).length) = k := by omega
  have h3 : (rimQueryLabelled J Ω V_F).eLabel[k]'h = 3 := by
    have hidx : (rimQueryLabelled J Ω V_F).eLabel[k]'h =
        (rimQueryLabelled J Ω V_F).eLabel[(survivingRimEdges J Ω V_F).length +
          (k - (survivingRimEdges J Ω V_F).length)]'(by rw [hkeq]; exact h) := by
      congr 1; exact hkeq.symm
    rw [hidx]; exact hsp
  omega

private lemma rimQuery_eLab0_iff {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid)
    {V_F : Finset ℕ} {k : ℕ} (hk : k < (rimQueryLabelled J Ω V_F).graph.m) :
    (∃ h : k < (rimQueryLabelled J Ω V_F).eLabel.length,
        (rimQueryLabelled J Ω V_F).eLabel[k]'h = 0) ↔
      ∃ _ : k < (survivingRimEdges J Ω V_F).length, rimQueryEdgeOrig J Ω V_F k < J.m := by
  have hlen : (rimQueryLabelled J Ω V_F).eLabel.length = (rimQueryLabelled J Ω V_F).graph.m :=
    (rimQueryLabelled_isValid hS V_F).2.2.1
  constructor
  · intro h0
    have hks := rimQuery_eLab_lt_surv hk 0 (by omega) h0
    obtain ⟨_, hEq⟩ := h0
    have hs := rimQueryLabelled_eLab_surv (J := J) (Ω := Ω) (V_F := V_F) hks
    rw [hs] at hEq
    by_cases h1 : ((survivingRimEdges J Ω V_F)[k]'hks).1 < J.m
    · exact ⟨hks, by rw [rimQueryEdgeOrig_of_lt hks]; exact h1⟩
    · simp only [h1, ↓reduceIte] at hEq
      by_cases h2 : ((survivingRimEdges J Ω V_F)[k]'hks).1 < J.m + Ω.length <;>
        simp only [h2, ↓reduceIte] at hEq <;> omega
  · rintro ⟨hks, hjm⟩
    refine ⟨hlen ▸ hk, ?_⟩
    rw [rimQueryLabelled_eLab_surv (J := J) (Ω := Ω) (V_F := V_F) hks]
    rw [rimQueryEdgeOrig_of_lt hks] at hjm
    simp [hjm]

private lemma rimQuery_eLab01_iff {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid)
    {V_F : Finset ℕ} {k : ℕ} (hk : k < (rimQueryLabelled J Ω V_F).graph.m) :
    ((∃ h : k < (rimQueryLabelled J Ω V_F).eLabel.length, (rimQueryLabelled J Ω V_F).eLabel[k]'h = 0) ∨
     (∃ h : k < (rimQueryLabelled J Ω V_F).eLabel.length, (rimQueryLabelled J Ω V_F).eLabel[k]'h = 1)) ↔
      ∃ _ : k < (survivingRimEdges J Ω V_F).length, rimQueryEdgeOrig J Ω V_F k < J.m + Ω.length := by
  have hlen : (rimQueryLabelled J Ω V_F).eLabel.length = (rimQueryLabelled J Ω V_F).graph.m :=
    (rimQueryLabelled_isValid hS V_F).2.2.1
  constructor
  · rintro (h0 | h1)
    · obtain ⟨hks, hjm⟩ := (rimQuery_eLab0_iff hS hk).mp h0; exact ⟨hks, by omega⟩
    · have hks := rimQuery_eLab_lt_surv hk 1 (by omega) h1
      obtain ⟨_, hEq⟩ := h1
      have hs := rimQueryLabelled_eLab_surv (J := J) (Ω := Ω) (V_F := V_F) hks
      rw [hs] at hEq
      by_cases ha : ((survivingRimEdges J Ω V_F)[k]'hks).1 < J.m
      · simp only [ha, ↓reduceIte] at hEq; omega
      · simp only [ha, ↓reduceIte] at hEq
        by_cases hb : ((survivingRimEdges J Ω V_F)[k]'hks).1 < J.m + Ω.length
        · exact ⟨hks, by rw [rimQueryEdgeOrig_of_lt hks]; exact hb⟩
        · simp only [hb, ↓reduceIte] at hEq; omega
  · rintro ⟨hks, hlt⟩
    by_cases hjm : rimQueryEdgeOrig J Ω V_F k < J.m
    · exact Or.inl ((rimQuery_eLab0_iff hS hk).mpr ⟨hks, hjm⟩)
    · right; refine ⟨hlen ▸ hk, ?_⟩
      rw [rimQueryLabelled_eLab_surv (J := J) (Ω := Ω) (V_F := V_F) hks]
      rw [rimQueryEdgeOrig_of_lt hks] at hjm hlt
      simp [hjm, hlt]

private lemma rimQuery_eLab012_iff {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid)
    {V_F : Finset ℕ} {k : ℕ} (hk : k < (rimQueryLabelled J Ω V_F).graph.m) :
    ((∃ h : k < (rimQueryLabelled J Ω V_F).eLabel.length, (rimQueryLabelled J Ω V_F).eLabel[k]'h = 0) ∨
     (∃ h : k < (rimQueryLabelled J Ω V_F).eLabel.length, (rimQueryLabelled J Ω V_F).eLabel[k]'h = 1) ∨
     (∃ h : k < (rimQueryLabelled J Ω V_F).eLabel.length, (rimQueryLabelled J Ω V_F).eLabel[k]'h = 2)) ↔
      k < (survivingRimEdges J Ω V_F).length := by
  have hlen : k < (rimQueryLabelled J Ω V_F).eLabel.length :=
    (rimQueryLabelled_isValid hS V_F).2.2.1 ▸ hk
  constructor
  · rintro (h0 | h1 | h2)
    · exact rimQuery_eLab_lt_surv hk 0 (by omega) h0
    · exact rimQuery_eLab_lt_surv hk 1 (by omega) h1
    · exact rimQuery_eLab_lt_surv hk 2 (by omega) h2
  · intro hks
    have hs := rimQueryLabelled_eLab_surv (J := J) (Ω := Ω) (V_F := V_F) hks
    dsimp only at hs
    split_ifs at hs with ha hb
    · exact Or.inl ⟨hlen, hs⟩
    · exact Or.inr (Or.inl ⟨hlen, hs⟩)
    · exact Or.inr (Or.inr ⟨hlen, hs⟩)

private lemma rimQuery_eLab3_iff {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid)
    {V_F : Finset ℕ} {k : ℕ} (hk : k < (rimQueryLabelled J Ω V_F).graph.m) :
    (∃ h : k < (rimQueryLabelled J Ω V_F).eLabel.length,
        (rimQueryLabelled J Ω V_F).eLabel[k]'h = 3) ↔
      (survivingRimEdges J Ω V_F).length ≤ k := by
  have hlen : k < (rimQueryLabelled J Ω V_F).eLabel.length :=
    (rimQueryLabelled_isValid hS V_F).2.2.1 ▸ hk
  have hL_m := rimQueryLabelled_m J Ω V_F
  constructor
  · intro ⟨_, hEq⟩
    by_contra hlt; push Not at hlt
    have hs := rimQueryLabelled_eLab_surv (J := J) (Ω := Ω) (V_F := V_F) hlt
    rw [hs] at hEq; dsimp only at hEq; split_ifs at hEq <;> omega
  · intro hge
    have hv : k - (survivingRimEdges J Ω V_F).length < J.n := by omega
    refine ⟨hlen, ?_⟩
    have hsp := rimQueryLabelled_eLab_spoke (J := J) (Ω := Ω) (V_F := V_F) hv
    have hkeq : (survivingRimEdges J Ω V_F).length + (k - (survivingRimEdges J Ω V_F).length) = k := by omega
    have hidx : (rimQueryLabelled J Ω V_F).eLabel[k]'hlen =
        (rimQueryLabelled J Ω V_F).eLabel[(survivingRimEdges J Ω V_F).length +
          (k - (survivingRimEdges J Ω V_F).length)]'(by rw [hkeq]; exact hlen) := by
      congr 1; exact hkeq.symm
    rw [hidx]; exact hsp

private lemma rimQuery_vLab_intact_iff {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    {u : ℕ} (hu : u < (rimQueryLabelled J Ω V_F).graph.n) :
    (rimQueryVLab J Ω V_F u = 3 ∨ rimQueryVLab J Ω V_F u = 4) ↔
      (u ∈ V_F ∧ u < J.n ∧ ∀ w < (rimAugGraph J Ω).n, (rimAugGraph J Ω).adj.Adj u w → w ∈ V_F) := by
  classical
  have hu2 : u < J.n + 2 := hu
  by_cases h1 : u = J.n + 1
  · have hv : rimQueryVLab J Ω V_F u = 6 := by unfold rimQueryVLab freshHub; simp only [h1, ↓reduceIte]
    rw [hv]; exact ⟨by omega, fun ⟨_, hlt, _⟩ => by omega⟩
  · by_cases h2 : u ∈ V_F
    · by_cases h3 : u = J.n
      · have hv : rimQueryVLab J Ω V_F u = 5 := by
          unfold rimQueryVLab freshHub outerHub; simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
        rw [hv]; exact ⟨by omega, fun ⟨_, hlt, _⟩ => by omega⟩
      · have hu_lt : u < J.n := by omega
        have hstep : rimQueryVLab J Ω V_F u =
            if ∀ w < (rimAugGraph J Ω).n, (rimAugGraph J Ω).adj.Adj u w → w ∈ V_F then
              if u ∈ Ω then 4 else 3
            else if u ∈ Ω then 2 else 1 := by
          unfold rimQueryVLab freshHub outerHub; simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
        rw [hstep]; split_ifs with h4 h5 h6
        · exact ⟨fun _ => ⟨h2, hu_lt, h4⟩, fun _ => Or.inr rfl⟩
        · exact ⟨fun _ => ⟨h2, hu_lt, h4⟩, fun _ => Or.inl rfl⟩
        · exact ⟨by omega, fun ⟨_, _, hint⟩ => absurd hint h4⟩
        · exact ⟨by omega, fun ⟨_, _, hint⟩ => absurd hint h4⟩
    · have hv : rimQueryVLab J Ω V_F u = 0 := by
        unfold rimQueryVLab freshHub; simp only [h1, h2, ↓reduceIte]
      rw [hv]; exact ⟨by omega, fun ⟨hmem, _, _⟩ => absurd hmem h2⟩

private lemma rimQuery_vLab3_iff {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    {u : ℕ} (hu : u < (rimQueryLabelled J Ω V_F).graph.n) :
    rimQueryVLab J Ω V_F u = 3 ↔
      (u ∈ V_F ∧ u < J.n ∧
        (∀ w < (rimAugGraph J Ω).n, (rimAugGraph J Ω).adj.Adj u w → w ∈ V_F) ∧ u ∉ Ω) := by
  classical
  have hu2 : u < J.n + 2 := hu
  by_cases h1 : u = J.n + 1
  · have hv : rimQueryVLab J Ω V_F u = 6 := by unfold rimQueryVLab freshHub; simp only [h1, ↓reduceIte]
    rw [hv]; exact ⟨by omega, fun ⟨_, hlt, _⟩ => by omega⟩
  · by_cases h2 : u ∈ V_F
    · by_cases h3 : u = J.n
      · have hv : rimQueryVLab J Ω V_F u = 5 := by
          unfold rimQueryVLab freshHub outerHub; simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
        rw [hv]; exact ⟨by omega, fun ⟨_, hlt, _⟩ => by omega⟩
      · have hu_lt : u < J.n := by omega
        have hstep : rimQueryVLab J Ω V_F u =
            if ∀ w < (rimAugGraph J Ω).n, (rimAugGraph J Ω).adj.Adj u w → w ∈ V_F then
              if u ∈ Ω then 4 else 3
            else if u ∈ Ω then 2 else 1 := by
          unfold rimQueryVLab freshHub outerHub; simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
        rw [hstep]; split_ifs with h4 h5 h6
        · exact ⟨by omega, fun ⟨_, _, _, hno⟩ => absurd h5 hno⟩
        · exact ⟨fun _ => ⟨h2, hu_lt, h4, h5⟩, fun _ => rfl⟩
        · exact ⟨by omega, fun ⟨_, _, hint, _⟩ => absurd hint h4⟩
        · exact ⟨by omega, fun ⟨_, _, hint, _⟩ => absurd hint h4⟩
    · have hv : rimQueryVLab J Ω V_F u = 0 := by
        unfold rimQueryVLab freshHub; simp only [h1, h2, ↓reduceIte]
      rw [hv]; exact ⟨by omega, fun ⟨hmem, _⟩ => absurd hmem h2⟩

private lemma rimQuery_vLab_surv_iff {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ}
    (hVF : V_F ⊆ Finset.range (rimAugGraph J Ω).n) {u : ℕ} :
    (rimQueryVLab J Ω V_F u = 1 ∨ rimQueryVLab J Ω V_F u = 2 ∨ rimQueryVLab J Ω V_F u = 3 ∨
     rimQueryVLab J Ω V_F u = 4 ∨ rimQueryVLab J Ω V_F u = 5) ↔ u ∈ V_F := by
  have hfr_not : freshHub J ∉ V_F := fun h => by
    have := Finset.mem_range.mp (hVF h); simp [freshHub, rimAugGraph_n] at this
  by_cases h1 : u = freshHub J
  · have hv : rimQueryVLab J Ω V_F u = 6 := by unfold rimQueryVLab; simp only [h1, ↓reduceIte]
    rw [hv]; exact ⟨by omega, fun h => (hfr_not (h1 ▸ h)).elim⟩
  · by_cases h2 : u ∈ V_F
    · have hne : rimQueryVLab J Ω V_F u = 1 ∨ rimQueryVLab J Ω V_F u = 2 ∨ rimQueryVLab J Ω V_F u = 3 ∨
          rimQueryVLab J Ω V_F u = 4 ∨ rimQueryVLab J Ω V_F u = 5 := by
        unfold rimQueryVLab; simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
      exact ⟨fun _ => h2, fun _ => hne⟩
    · have hv : rimQueryVLab J Ω V_F u = 0 := by unfold rimQueryVLab; simp only [h1, h2, ↓reduceIte]
      rw [hv]; exact ⟨by omega, fun h => absurd h h2⟩

private lemma rimQuery_vLab6_iff {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ} {u : ℕ} :
    rimQueryVLab J Ω V_F u = 6 ↔ u = freshHub J := by
  by_cases h1 : u = freshHub J
  · have hv : rimQueryVLab J Ω V_F u = 6 := by unfold rimQueryVLab; simp only [h1, ↓reduceIte]
    rw [hv]; exact ⟨fun _ => h1, fun _ => rfl⟩
  · have hne : rimQueryVLab J Ω V_F u ≠ 6 := by
      unfold rimQueryVLab; simp only [h1, ↓reduceIte]; split_ifs <;> omega
    exact ⟨fun h => absurd h hne, fun h => absurd h h1⟩

private lemma rimQuery_EH_adj_eq {J : Graph} {Ω : List ℕ} {V_F E_Hk : Finset ℕ}
    (hok : ∀ k ∈ E_Hk, ∃ _ : k < (survivingRimEdges J Ω V_F).length, rimQueryEdgeOrig J Ω V_F k < J.m)
    (u v : ℕ) :
    (edgeSubsetGraph (rimQueryLabelled J Ω V_F).graph E_Hk).adj.Adj u v ↔
      (edgeSubsetGraph J (E_Hk.image (rimQueryEdgeOrig J Ω V_F))).adj.Adj u v := by
  have hL_m := rimQueryLabelled_m J Ω V_F
  constructor
  · rintro ⟨hne, e, he, hJ⟩
    simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and] at he
    obtain ⟨k, hk⟩ := he; split_ifs at hk with hkmem; simp only [Option.some.injEq] at hk; subst hk
    obtain ⟨hks, hjm⟩ := hok k.1 hkmem
    have hedge : (rimQueryLabelled J Ω V_F).graph.edge k = J.edge ⟨rimQueryEdgeOrig J Ω V_F k.1, hjm⟩ := by
      have h1 := rimQueryLabelled_edge_orig (J := J) (Ω := Ω) (V_F := V_F) hks
      have h2 := rimAugGraph_edge_orig (J := J) (Ω := Ω) hjm
      have hfin : (⟨rimQueryEdgeOrig J Ω V_F k.1, rimQueryEdgeOrig_lt hks⟩ : Fin (rimAugGraph J Ω).m) =
          ⟨rimQueryEdgeOrig J Ω V_F k.1, by rw [rimAugGraph_m]; omega⟩ := Fin.ext rfl
      have hkf : k = ⟨k.1, by have := rimQueryLabelled_m J Ω V_F; omega⟩ := Fin.ext rfl
      calc (rimQueryLabelled J Ω V_F).graph.edge k
          = (rimQueryLabelled J Ω V_F).graph.edge ⟨k.1, by have := rimQueryLabelled_m J Ω V_F; omega⟩ := congrArg _ hkf
        _ = (rimAugGraph J Ω).edge ⟨rimQueryEdgeOrig J Ω V_F k.1, rimQueryEdgeOrig_lt hks⟩ := h1
        _ = (rimAugGraph J Ω).edge ⟨rimQueryEdgeOrig J Ω V_F k.1, by rw [rimAugGraph_m]; omega⟩ := congrArg _ hfin
        _ = J.edge ⟨rimQueryEdgeOrig J Ω V_F k.1, hjm⟩ := h2
    refine ⟨hne, J.edge ⟨rimQueryEdgeOrig J Ω V_F k.1, hjm⟩, ?_, hedge ▸ hJ⟩
    simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨⟨rimQueryEdgeOrig J Ω V_F k.1, hjm⟩, by simp [Finset.mem_image.mpr ⟨k.1, hkmem, rfl⟩]⟩
  · rintro ⟨hne, e, he, hJ⟩
    simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and] at he
    obtain ⟨j, hj⟩ := he; split_ifs at hj with hjmem; simp only [Option.some.injEq] at hj; subst hj
    obtain ⟨k, hkmem, hkeq⟩ := Finset.mem_image.mp hjmem
    obtain ⟨hks, hjm⟩ := hok k hkmem
    have hedge : (rimQueryLabelled J Ω V_F).graph.edge ⟨k, by rw [hL_m]; omega⟩ = J.edge j := by
      have h1 := rimQueryLabelled_edge_orig (J := J) (Ω := Ω) (V_F := V_F) hks
      have h2 := rimAugGraph_edge_orig (J := J) (Ω := Ω) hjm
      have hfin : (⟨rimQueryEdgeOrig J Ω V_F k, rimQueryEdgeOrig_lt hks⟩ : Fin (rimAugGraph J Ω).m) =
          ⟨rimQueryEdgeOrig J Ω V_F k, by rw [rimAugGraph_m]; omega⟩ := Fin.ext rfl
      rw [h1, hfin, h2]; congr 1; exact Fin.ext hkeq
    refine ⟨hne, (rimQueryLabelled J Ω V_F).graph.edge ⟨k, by rw [hL_m]; omega⟩, ?_, hedge.symm ▸ hJ⟩
    simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨⟨k, by rw [hL_m]; omega⟩, by simp [hkmem]⟩

private lemma rimQuery_depth_iff {J : Graph} {Ω : List ℕ} (hJ_val : J.IsValid)
    {V_F : Finset ℕ} (d : ℕ) (W E_Hk : Finset ℕ) (C E_Ck_list : List ℕ) (E_Ck : Finset ℕ)
    (hW_lt : W ⊆ Finset.range J.n) (hC_sub_W : C.toFinset ⊆ W)
    (hC4 : 4 ≤ C.length) (hC_nd : C.Nodup)
    (hEC_len : E_Ck_list.length = C.length) (hEC_nd : E_Ck_list.Nodup)
    (hEC_fin : E_Ck_list.toFinset = E_Ck)
    (hC_joins : ∀ i : Fin C.length, ∃ h : E_Ck_list.getD i.1 0 < (rimQueryLabelled J Ω V_F).graph.m,
      Joins ((rimQueryLabelled J Ω V_F).graph.edge ⟨E_Ck_list.getD i.1 0, h⟩) C[i]
        (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i))))
    (hEH_ok : ∀ k ∈ E_Hk, ∃ _ : k < (survivingRimEdges J Ω V_F).length, rimQueryEdgeOrig J Ω V_F k < J.m)
    (hEH_inW : ∀ k ∈ E_Hk, ∀ h : k < (rimQueryLabelled J Ω V_F).graph.m,
      ((rimQueryLabelled J Ω V_F).graph.edge ⟨k, h⟩).1 ∈ W ∧
      ((rimQueryLabelled J Ω V_F).graph.edge ⟨k, h⟩).2 ∈ W) :
    (Society.mk (edgeSubsetGraph J (E_Hk.image (rimQueryEdgeOrig J Ω V_F))) C).depth ≤ d ↔
      ∀ A : Finset ℕ, A ⊆ C.toFinset → A.Nonempty → (C.toFinset \ A).Nonempty →
        (∃ e₁ ∈ E_Ck, ∃ e₂ ∈ E_Ck, e₁ ≠ e₂ ∧
          (∃ h : e₁ < (rimQueryLabelled J Ω V_F).graph.m, ∃ u ∈ A, ∃ v ∈ C.toFinset \ A,
            Joins ((rimQueryLabelled J Ω V_F).graph.edge ⟨e₁, h⟩) u v) ∧
          (∃ h : e₂ < (rimQueryLabelled J Ω V_F).graph.m, ∃ u ∈ A, ∃ v ∈ C.toFinset \ A,
            Joins ((rimQueryLabelled J Ω V_F).graph.edge ⟨e₂, h⟩) u v) ∧
          ∀ e₃ ∈ E_Ck, (∃ h : e₃ < (rimQueryLabelled J Ω V_F).graph.m, ∃ u ∈ A, ∃ v ∈ C.toFinset \ A,
            Joins ((rimQueryLabelled J Ω V_F).graph.edge ⟨e₃, h⟩) u v) → e₃ = e₁ ∨ e₃ = e₂) →
        ∃ (s : Fin d → ℕ), (∀ i, s i < (rimQueryLabelled J Ω V_F).graph.n) ∧
          ∃ R : Finset ℕ, R ⊆ W ∧
            (∀ x ∈ A, (∀ i, x ≠ s i) → x ∈ R) ∧
            (∀ x ∈ C.toFinset, x ∉ A → (∀ i, x ≠ s i) → x ∉ R) ∧
            (∀ x ∈ R, ∀ y ∈ W, (∀ i, y ≠ s i) →
              (edgeSubsetGraph (rimQueryLabelled J Ω V_F).graph E_Hk).adj.Adj x y → y ∈ R) := by
  classical
  let L := rimQueryLabelled J Ω V_F
  let G_H := edgeSubsetGraph J (E_Hk.image (rimQueryEdgeOrig J Ω V_F))
  have hL_n : L.graph.n = J.n + 2 := rfl
  have hS_H : (Society.mk G_H C).IsValid :=
    ⟨edgeSubsetGraph_isValid hJ_val _, hC_nd, fun v hv => Finset.mem_range.mp (hW_lt (hC_sub_W (List.mem_toFinset.mpr hv)))⟩
  have hdep_eq : (Society.mk G_H C).depth = (Society.mk G_H C).maxIntervalCut := lemma_8_5 hS_H
  have hmax_le : (Society.mk G_H C).maxIntervalCut ≤ d ↔
      ∀ A B : Finset ℕ, IsIntervalPartition C A B → G_H.minCut A B ≤ d := by
    unfold Society.maxIntervalCut
    have hbdd : BddAbove {k : ℕ | ∃ A B : Finset ℕ, IsIntervalPartition C A B ∧ G_H.minCut A B = k} :=
      ⟨G_H.n, by rintro _ ⟨A, B, _, rfl⟩; exact G_H.minCut_le_n A B⟩
    constructor
    · intro h A B hpart; exact le_trans (le_csSup hbdd ⟨A, B, hpart, rfl⟩) h
    · intro h
      by_cases hne : ({k : ℕ | ∃ A B : Finset ℕ, IsIntervalPartition C A B ∧ G_H.minCut A B = k}).Nonempty
      · exact csSup_le hne (by rintro _ ⟨A, B, hpart, rfl⟩; exact h A B hpart)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le d
  change (Society.mk G_H C).depth ≤ d ↔ _
  rw [hdep_eq, hmax_le]
  have hGH_ends : ∀ u v, G_H.adj.Adj u v → u ∈ W ∧ v ∈ W := by
    intro u v huv
    have h1 := (rimQuery_EH_adj_eq hEH_ok u v).mpr huv
    obtain ⟨_, e, he, hJ⟩ := h1
    simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and] at he
    obtain ⟨k, hk⟩ := he; split_ifs at hk with hkmem; simp only [Option.some.injEq] at hk; subst hk
    have hb := hEH_inW k.1 hkmem k.2
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hb; exact ⟨hb.2, hb.1⟩]
  constructor
  · intro hcut A hA_sub hA_ne hB_ne h2
    have hpart : IsIntervalPartition C A (C.toFinset \ A) :=
      (isIntervalPartition_iff_two_crossing hC4 hC_nd hEC_len hEC_nd hC_joins hA_sub hA_ne hB_ne).mpr
        (hEC_fin ▸ h2)
    obtain ⟨S, hSep, hScard⟩ := G_H.exists_minCut_separator A (C.toFinset \ A)
    have hS_le : S.card ≤ d := hScard ▸ hcut A (C.toFinset \ A) hpart
    let SW := S ∩ W
    have hSW_le : SW.card ≤ d := le_trans (Finset.card_le_card Finset.inter_subset_left) hS_le
    let s : Fin d → ℕ := fun i =>
      if h : i.1 < SW.toList.length then SW.toList[i.1]'h else freshHub J
    have hs_lt : ∀ i, s i < L.graph.n := fun i => by
      dsimp only [s]; split_ifs with h
      · have := Finset.mem_range.mp (hW_lt (Finset.mem_inter.mp (Finset.mem_toList.mp (List.getElem_mem h))).2)
        rw [hL_n]; omega
      · rw [hL_n]; unfold freshHub; omega
    have hs_iff : ∀ x ∈ W, (∀ i, x ≠ s i) ↔ x ∉ S := by
      intro x hxW; constructor
      · intro hno hxS
        have hxSW : x ∈ SW.toList := Finset.mem_toList.mpr (Finset.mem_inter.mpr ⟨hxS, hxW⟩)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxSW
        have hk_d : k < d := by rw [Finset.length_toList] at hk; omega
        exact hno ⟨k, hk_d⟩ (by dsimp only [s]; simp only [hk, ↓reduceDIte])
      · intro hxnotS i hEq
        dsimp only [s] at hEq; split_ifs at hEq with h
        · exact hxnotS (Finset.mem_inter.mp (Finset.mem_toList.mp (hEq ▸ List.getElem_mem h))).1
        · have := Finset.mem_range.mp (hW_lt hxW); unfold freshHub at hEq; omega
    let G_S := residualGraph G_H (Finset.range G_H.n \ S)
    let R' : Finset ℕ := W.filter fun x => x ∉ S ∧ ∃ a ∈ A \ S, G_S.adj.Reachable a x
    refine ⟨s, hs_lt, R', Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · intro x hxA hno
      have hxW : x ∈ W := hC_sub_W (hA_sub hxA)
      have hxnotS : x ∉ S := (hs_iff x hxW).mp hno
      exact Finset.mem_filter.mpr ⟨hxW, hxnotS, x, Finset.mem_sdiff.mpr ⟨hxA, hxnotS⟩, SimpleGraph.Reachable.refl x⟩
    · intro x hxC hxnotA hno hxR
      have hxW : x ∈ W := hC_sub_W hxC
      obtain ⟨_, hxnotS, a, haAS, hreach⟩ := Finset.mem_filter.mp hxR
      obtain ⟨w⟩ := hreach
      have hlift : ∀ {u v : ℕ} (q : G_S.adj.Walk u v) (hu : u < G_H.n ∧ u ∉ S) (hv : v < G_H.n ∧ v ∉ S),
          (G_H.adj.induce {w | w < G_H.n ∧ w ∉ S}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro u v q; induction q with
        | nil => intro _ _; exact SimpleGraph.Reachable.refl _
        | @cons u y v huy rest ih =>
          intro hu hv
          obtain ⟨_, hyS, huyH⟩ := residualGraph_adj_iff.mp huy
          obtain ⟨hy_rng, hy_notS⟩ := Finset.mem_sdiff.mp hyS
          have hadj_ind : (G_H.adj.induce {w | w < G_H.n ∧ w ∉ S}).Adj
              ⟨u, hu⟩ ⟨y, Finset.mem_range.mp hy_rng, hy_notS⟩ := huyH
          exact hadj_ind.reachable.trans (ih ⟨Finset.mem_range.mp hy_rng, hy_notS⟩ hv)
      exact hSep.2 a haAS (Finset.mem_range.mp (hW_lt (hC_sub_W (hA_sub (Finset.mem_sdiff.mp haAS).1))))
        x (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxC, hxnotA⟩, hxnotS⟩)
        (Finset.mem_range.mp (hW_lt hxW))
        (hlift w ⟨Finset.mem_range.mp (hW_lt (hC_sub_W (hA_sub (Finset.mem_sdiff.mp haAS).1))), (Finset.mem_sdiff.mp haAS).2⟩
          ⟨Finset.mem_range.mp (hW_lt hxW), hxnotS⟩)
    · intro x hxR y hyW hno hxy_Hk
      obtain ⟨hxW, hxnotS, a, haAS, hreach⟩ := Finset.mem_filter.mp hxR
      have hynotS : y ∉ S := (hs_iff y hyW).mp hno
      have hxy_H : G_H.adj.Adj x y := (rimQuery_EH_adj_eq hEH_ok x y).mp hxy_Hk
      have hxy_S : G_S.adj.Adj x y := residualGraph_adj_iff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hW_lt hxW, hxnotS⟩, Finset.mem_sdiff.mpr ⟨hW_lt hyW, hynotS⟩, hxy_H⟩
      exact Finset.mem_filter.mpr ⟨hyW, hynotS, a, haAS, hreach.trans hxy_S.reachable⟩
  · intro hmso A B hpart
    have hB_eq : B = C.toFinset \ A := by
      ext v; simp only [Finset.mem_sdiff]
      have hU := hpart.2.2.2.2.2; have hD := hpart.2.2.2.2.1
      constructor
      · intro hvB; exact ⟨hU ▸ Finset.mem_union_right _ hvB, Finset.disjoint_right.mp hD hvB⟩
      · rintro ⟨hvC, hvA⟩; rw [← hU, Finset.mem_union] at hvC; exact hvC.resolve_left hvA
    subst hB_eq
    have hA_sub : A ⊆ C.toFinset := by rw [← hpart.2.2.2.2.2]; exact Finset.subset_union_left
    have h2 := (isIntervalPartition_iff_two_crossing hC4 hC_nd hEC_len hEC_nd hC_joins hA_sub hpart.2.2.1 hpart.2.2.2.1).mp hpart
    obtain ⟨s, _, R, _, hA_inR, hB_outR, hR_closed⟩ := hmso A hA_sub hpart.2.2.1 hpart.2.2.2.1 (hEC_fin.symm ▸ h2)
    let S : Finset ℕ := (Finset.univ.image s) ∩ W
    have hS_card : S.card ≤ d := by
      calc S.card ≤ (Finset.univ.image s).card := Finset.card_le_card Finset.inter_subset_left
        _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
        _ = d := Fintype.card_fin d
    have hS_sep : G_H.SeparatesComponents A (C.toFinset \ A) S := by
      refine ⟨fun v hv => hW_lt (Finset.mem_inter.mp hv).2, fun u huAS _ v hvBS _ hreach => ?_⟩
      obtain ⟨huA, hunotS⟩ := Finset.mem_sdiff.mp huAS
      obtain ⟨hvB, hvnotS⟩ := Finset.mem_sdiff.mp hvBS
      obtain ⟨hvC, hvnotA⟩ := Finset.mem_sdiff.mp hvB
      have hno_of : ∀ x ∈ W, x ∉ S → ∀ i, x ≠ s i := fun x hxW hxnotS i hEq =>
        hxnotS (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hEq.symm⟩, hxW⟩)
      have huR : u ∈ R := hA_inR u huA (hno_of u (hC_sub_W (hA_sub huA)) hunotS)
      obtain ⟨w⟩ := hreach
      have hstay : ∀ {a b : {w | w < G_H.n ∧ w ∉ S}}
          (q : (G_H.adj.induce {w | w < G_H.n ∧ w ∉ S}).Walk a b), a.1 ∈ R → b.1 ∈ R := by
        intro a b q; induction q with
        | nil => exact id
        | @cons a y b hay rest ih =>
          intro haR
          have hyW : y.1 ∈ W := (hGH_ends a.1 y.1 hay).2
          exact ih (hR_closed a.1 haR y.1 hyW (hno_of y.1 hyW y.2.2) ((rimQuery_EH_adj_eq hEH_ok a.1 y.1).mpr hay))
      exact hB_outR v hvC hvnotA (hno_of v (hC_sub_W hvC) hvnotS) (hstay w huR)
    exact le_trans (G_H.minCut_le_of_separatesComponents hS_sep) hS_card

private lemma rimQuery_ext_adj_eq {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid)
    {V_F : Finset ℕ} (C : List ℕ) (W E_Hk V_ext_hub E_ext_hub : Finset ℕ)
    (hEH_surv : ∀ k ∈ E_Hk, k < (survivingRimEdges J Ω V_F).length)
    (hW_VF : W ⊆ V_F) (hW_lt : ∀ v ∈ W, v < J.n) (hC_sub_W : C.toFinset ⊆ W)
    (hVext : V_ext_hub = insert (freshHub J) (V_F \ (W \ C.toFinset)))
    (hEext : ∀ k (hk : k < (rimQueryLabelled J Ω V_F).graph.m), k ∈ E_ext_hub ↔
      (k < (survivingRimEdges J Ω V_F).length ∧ k ∉ E_Hk) ∨
      ((survivingRimEdges J Ω V_F).length ≤ k ∧
        ∃ c ∈ C.toFinset, ((rimQueryLabelled J Ω V_F).graph.edge ⟨k, hk⟩).1 = c ∨
                          ((rimQueryLabelled J Ω V_F).graph.edge ⟨k, hk⟩).2 = c))
    (u v : ℕ) :
    (residualGraph (edgeSubsetGraph (rimQueryLabelled J Ω V_F).graph E_ext_hub) V_ext_hub).adj.Adj u v ↔
      (exteriorWithHub J Ω V_F C W (E_Hk.image (rimQueryEdgeOrig J Ω V_F))).adj.Adj u v := by
  let L := rimQueryLabelled J Ω V_F
  let F₀ := rimAugGraph J Ω
  let surv := survivingRimEdges J Ω V_F
  have hF0_val : F₀.IsValid := rimAugGraph_isValid hS
  have hL_m : L.graph.m = surv.length + J.n := rimQueryLabelled_m J Ω V_F
  constructor
  · rintro ⟨hne, e, he, hJ⟩
    have he' := TreeDecomp.mem_edgesIn.mp he
    obtain ⟨he_sub, he1, he2⟩ := he'
    simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and] at he_sub
    obtain ⟨k, hk⟩ := he_sub; split_ifs at hk with hkmem; simp only [Option.some.injEq] at hk; subst hk
    rcases (hEext k.1 k.2).mp hkmem with ⟨hks, hk_notEH⟩ | ⟨hk_ge, c, hcC, hc_inc⟩
    · have horig_not : rimQueryEdgeOrig J Ω V_F k.1 ∉ E_Hk.image (rimQueryEdgeOrig J Ω V_F) := by
        rintro hmem; obtain ⟨k', hk'mem, hkeq⟩ := Finset.mem_image.mp hmem
        exact hk_notEH ((rimQueryEdgeOrig_inj (hEH_surv k' hk'mem) hks hkeq) ▸ hk'mem)
      have hedge : L.graph.edge k = F₀.edge ⟨rimQueryEdgeOrig J Ω V_F k.1, rimQueryEdgeOrig_lt hks⟩ := by
        have h1 := rimQueryLabelled_edge_orig (J := J) (Ω := Ω) (V_F := V_F) hks
        have hkf : k = ⟨k.1, by have := rimQueryLabelled_m J Ω V_F; omega⟩ := Fin.ext rfl
        exact (congrArg L.graph.edge hkf).trans h1
      have hlt_orig := rimQueryEdgeOrig_lt (J := J) (Ω := Ω) (V_F := V_F) hks
      have he_orig_lt := hF0_val _ (List.getElem_mem hlt_orig)
      dsimp only [F₀] at he_orig_lt; rw [rimAugGraph_n] at he_orig_lt
      have h1_ne_fr : (L.graph.edge k).1 ≠ freshHub J := by
        rw [hedge]; dsimp only [F₀, Graph.edge, freshHub]; omega
      have h2_ne_fr : (L.graph.edge k).2 ≠ freshHub J := by
        rw [hedge]; dsimp only [F₀, Graph.edge, freshHub]; omega
      rw [hVext, Finset.mem_insert] at he1 he2
      have he1' : (F₀.edge ⟨rimQueryEdgeOrig J Ω V_F k.1, hlt_orig⟩).1 ∈ V_F \ (W \ C.toFinset) :=
        hedge ▸ he1.resolve_left h1_ne_fr
      have he2' : (F₀.edge ⟨rimQueryEdgeOrig J Ω V_F k.1, hlt_orig⟩).2 ∈ V_F \ (W \ C.toFinset) :=
        hedge ▸ he2.resolve_left h2_ne_fr
      refine ⟨hne, L.graph.edge k, ?_, hJ⟩
      simp only [exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and]
      left; exact ⟨⟨rimQueryEdgeOrig J Ω V_F k.1, hlt_orig⟩, by simp only [F₀] at he1' he2' hedge ⊢; simp [horig_not, he1', he2', hedge]⟩
    · have hv_lt : k.1 - surv.length < J.n := by
        have hk2 : k.1 < L.graph.m := k.2
        have hlen : L.graph.m = surv.length + J.n := hL_m
        have hge : surv.length ≤ k.1 := hk_ge
        omega
      have hsp := rimQueryLabelled_edge_spoke (J := J) (Ω := Ω) (V_F := V_F) hv_lt
      have hedge_k : L.graph.edge k = (freshHub J, k.1 - surv.length) := by
        have hkf : k = ⟨surv.length + (k.1 - surv.length), by rw [Nat.add_sub_of_le hk_ge]; exact k.2⟩ :=
          Fin.ext (Nat.add_sub_of_le hk_ge).symm
        exact (congrArg L.graph.edge hkf).trans hsp
      rw [hedge_k] at hc_inc hJ
      have hceq : k.1 - surv.length = c := by
        rcases hc_inc with h1 | h2
        · have := hW_lt c (hC_sub_W hcC); unfold freshHub at h1; omega
        · exact h2
      refine ⟨hne, (freshHub J, c), ?_, hceq ▸ hJ⟩
      simp only [exteriorWithHub, List.mem_append, List.mem_map]
      right; exact ⟨c, List.mem_toFinset.mp hcC, rfl⟩
  · rintro ⟨hne, e, he, hJ⟩
    simp only [exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and, List.mem_map] at he
    rcases he with ⟨j, hj⟩ | ⟨c, hcC, rfl⟩
    · split_ifs at hj with hcond
      simp only [Option.some.injEq] at hj; subst hj
      obtain ⟨hj_notEH, hj1, hj2⟩ := hcond
      have hj_surv : j ∈ surv := (mem_survivingRimEdges_iff J Ω V_F j).mpr
        ⟨(Finset.mem_sdiff.mp hj1).1, (Finset.mem_sdiff.mp hj2).1⟩
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hj_surv
      have hk_m : k < L.graph.m := by rw [hL_m]; omega
      have horig_k : rimQueryEdgeOrig J Ω V_F k = j.1 := by rw [rimQueryEdgeOrig_of_lt hk]; exact congrArg Fin.val hkeq
      have hk_notEH : k ∉ E_Hk := fun hmem => hj_notEH (Finset.mem_image.mpr ⟨k, hmem, horig_k⟩)
      have hedge_k : L.graph.edge ⟨k, hk_m⟩ = F₀.edge j := by
        have := rimQueryLabelled_edge_surv (J := J) (Ω := Ω) (V_F := V_F) hk
        rwa [hkeq] at this
      have hk_Eext : k ∈ E_ext_hub := (hEext k hk_m).mpr (Or.inl ⟨hk, hk_notEH⟩)
      have he_mem : F₀.edge j ∈ (edgeSubsetGraph L.graph E_ext_hub).edges := by
        simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨⟨k, hk_m⟩, by simp [hk_Eext, hedge_k]⟩
      refine ⟨hne, F₀.edge j, TreeDecomp.mem_edgesIn.mpr ⟨he_mem, ?_, ?_⟩, hJ⟩
      · rw [hVext]; exact Finset.mem_insert_of_mem hj1
      · rw [hVext]; exact Finset.mem_insert_of_mem hj2
    · have hc_lt : c < J.n := hW_lt c (hC_sub_W (List.mem_toFinset.mpr hcC))
      let k := surv.length + c
      have hk_m : k < L.graph.m := by rw [hL_m]; omega
      have hedge_k : L.graph.edge ⟨k, hk_m⟩ = (freshHub J, c) :=
        rimQueryLabelled_edge_spoke (J := J) (Ω := Ω) (V_F := V_F) hc_lt
      have hk_Eext : k ∈ E_ext_hub := (hEext k hk_m).mpr
        (Or.inr ⟨Nat.le_add_right _ _, c, List.mem_toFinset.mpr hcC, by rw [hedge_k]; exact Or.inr rfl⟩)
      have he_mem : (freshHub J, c) ∈ (edgeSubsetGraph L.graph E_ext_hub).edges := by
        simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨⟨k, hk_m⟩, by simp [hk_Eext, hedge_k]⟩
      have hc_Vext : c ∈ V_ext_hub := by
        rw [hVext]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
          ⟨hW_VF (hC_sub_W (List.mem_toFinset.mpr hcC)), fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hcC)⟩)
      refine ⟨hne, (freshHub J, c), TreeDecomp.mem_edgesIn.mpr ⟨he_mem, hVext ▸ Finset.mem_insert_self _ _, hc_Vext⟩, hJ⟩

set_option maxHeartbeats 800000 in
private theorem permittedPairFormula_sat_mp
    {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid)
    {V_F : Finset ℕ} (hVF : V_F ⊆ Finset.range (rimAugGraph J Ω).n)
    (d : ℕ) (A : Mso.Assignment 1 2)
    (hsat_all : (permittedPairFormula d).Satisfies (rimQueryLabelled J Ω V_F) A) :
    A.Valid (rimQueryLabelled J Ω V_F).graph ∧
    (∀ k ∈ A.eSets 0, k < (survivingRimEdges J Ω V_F).length) ∧
    (∀ k ∈ A.eSets 1, k < (survivingRimEdges J Ω V_F).length) ∧
    ∃ C E_C : List ℕ,
      E_C.toFinset = (A.eSets 1).image (rimQueryEdgeOrig J Ω V_F) ∧
      IsPermittedPair J Ω d V_F C E_C (A.vSets 0) ((A.eSets 0).image (rimQueryEdgeOrig J Ω V_F)) := by
  classical
  let L := rimQueryLabelled J Ω V_F
  let F₀ := rimAugGraph J Ω
  let surv := survivingRimEdges J Ω V_F
  have hL_val : L.IsValid 7 4 := rimQueryLabelled_isValid hS V_F
  have hJ_val : J.IsValid := hS.1
  have hL_n : L.graph.n = J.n + 2 := rfl
  have hL_m : L.graph.m = surv.length + J.n := rimQueryLabelled_m J Ω V_F
  let W := A.vSets 0
  let E_Hk := A.eSets 0
  let E_Ck := A.eSets 1
  obtain ⟨hA_val, V_C, hVC_rng, hsat⟩ := hsat_all
  have hW_rng : W ⊆ Finset.range L.graph.n := hA_val.1 0
  have hEH_rng : E_Hk ⊆ Finset.range L.graph.m := hA_val.2 0
  have hEC_rng : E_Ck ⊆ Finset.range L.graph.m := hA_val.2 1
  simp only [Formula.conj, Formula.Sat, Formula.sat_top, and_true] at hsat
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hsat
  -- Decode clause 1 (`V_C` = endpoints of `E_C`).
  have hVC_eq : ∀ v, v ∈ V_C ↔ ∃ k ∈ E_Ck, ∃ h : k < L.graph.m, (L.graph.edge ⟨k, h⟩).1 = v ∨ (L.graph.edge ⟨k, h⟩).2 = v := by
    intro v; constructor
    · intro hv
      have hlt := Finset.mem_range.mp (hVC_rng hv)
      simp only [Formula.sat_allV, Formula.sat_iff, Formula.Sat, Env.consV, Env.consE, Env.consVS,
        Fin.cons_zero] at h1
      obtain ⟨k, _, hkEC, hinc⟩ := (h1 v hlt).mp hv
      exact ⟨k, hkEC, hinc⟩
    · rintro ⟨k, hkEC, hkm, hinc⟩
      have hv_lt : v < L.graph.n := by
        have := hL_val.1 _ (List.getElem_mem hkm)
        rcases hinc with rfl | rfl; exact this.1; exact this.2
      simp only [Formula.sat_allV, Formula.sat_iff, Formula.Sat, Env.consV, Env.consE, Env.consVS,
        Fin.cons_zero] at h1
      exact (h1 v hv_lt).mpr ⟨k, hkm, hkEC, hkm, hinc⟩
  -- Decode clause 2 (`E_C` edges are original/flagged `< J.m + Ω.length`, non-loops).
  have hEC_ok : ∀ k ∈ E_Ck, (∃ _ : k < surv.length, rimQueryEdgeOrig J Ω V_F k < J.m + Ω.length) ∧
      ∀ h : k < L.graph.m, (L.graph.edge ⟨k, h⟩).1 ≠ (L.graph.edge ⟨k, h⟩).2 := by
    intro k hkEC
    have hk_m := Finset.mem_range.mp (hEC_rng hkEC)
    simp only [Formula.sat_allE, Formula.sat_imp, Formula.sat_or, Formula.Sat, Env.consE, Env.consV,
      Env.consVS, Fin.cons_zero] at h2
    obtain ⟨hlab, u, _, v, _, huv, ⟨_, hu⟩, ⟨_, hv⟩⟩ := h2 k hk_m hkEC
    refine ⟨(rimQuery_eLab01_iff hS hk_m).mp hlab, fun h hEq => huv ?_⟩
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hu.symm.trans hv
    · exact hu.symm.trans (hEq.trans hv)
    · exact hu.symm.trans (hEq.symm.trans hv)
    · exact hu.symm.trans hv
  have hEC_surv : ∀ k ∈ E_Ck, k < surv.length := fun k hk => (hEC_ok k hk).1.1
  -- Decode clause 3 (`deg_{E_C}(v) = 2` for `v ∈ V_C`).
  have hdeg2 : ∀ v ∈ V_C, ∃ e₁ ∈ E_Ck, ∃ e₂ ∈ E_Ck, e₁ ≠ e₂ ∧
      (∃ h : e₁ < L.graph.m, (L.graph.edge ⟨e₁, h⟩).1 = v ∨ (L.graph.edge ⟨e₁, h⟩).2 = v) ∧
      (∃ h : e₂ < L.graph.m, (L.graph.edge ⟨e₂, h⟩).1 = v ∨ (L.graph.edge ⟨e₂, h⟩).2 = v) ∧
      ∀ e₃ ∈ E_Ck, (∃ h : e₃ < L.graph.m, (L.graph.edge ⟨e₃, h⟩).1 = v ∨ (L.graph.edge ⟨e₃, h⟩).2 = v) →
        e₃ = e₁ ∨ e₃ = e₂ := by
    intro v hv
    simp only [Formula.sat_allV, Formula.sat_allE, Formula.sat_imp, Formula.sat_or, Formula.Sat,
      Env.consV, Env.consE, Env.consVS, Fin.cons_zero] at h3
    obtain ⟨e₁, _, e₂, _, hne, he₁, he₂, hi₁, hi₂, hall⟩ := h3 v (Finset.mem_range.mp (hVC_rng hv)) hv
    exact ⟨e₁, he₁, e₂, he₂, hne, hi₁, hi₂, fun e₃ he₃ hi₃ => hall e₃ (Finset.mem_range.mp (hEC_rng he₃)) ⟨he₃, hi₃⟩⟩
  -- Decode clause 4 (`|V_C| ≥ 4`).
  have hVC4 : 4 ≤ V_C.card := by
    simp only [Env.consV, Env.consVS, Fin.cons_zero] at h4
    obtain ⟨v0, _, v1, _, v2, _, v3, _, hv0, hv1, hv2, hv3, h01, h02, h03, h12, h13, h23⟩ := h4
    have hsub : ({v0, v1, v2, v3} : Finset ℕ) ⊆ V_C := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard : ({v0, v1, v2, v3} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h23), Finset.card_singleton]
    exact hcard ▸ Finset.card_le_card hsub
  -- Decode clause 5 (`(V_C, E_C)` connected).
  have hVC_conn : (edgeSubsetGraph L.graph E_Ck).IsConnectedSet (V_C : Set ℕ) := by
    have := (Formula.sat_vConnectedInE (ρ := A.toEnv.consVS V_C) (X := 0) (Y := 1) hVC_rng).mp h5
    simpa [Env.consVS, Assignment.toEnv] using this
  -- Trace the simple cycle `(C, E_Ck_list)` in `L.graph`!
  obtain ⟨C, E_Ck_list, hC4, hC_nd, hECk_len, hECk_nd, hC_eq_VC, hECk_eq, hC_joins⟩ :=
    exists_cycle_of_twoRegular_connected hVC4 hEC_rng hVC_eq (fun k hk => (hEC_ok k hk).2) hdeg2 hVC_conn
  -- Decode clauses 6, 7, 8, 9, 10, 11!
  have hW_intact : ∀ v ∈ W, v ∈ V_F ∧ v < J.n ∧ ∀ w < F₀.n, F₀.adj.Adj v w → w ∈ V_F := by
    intro v hv
    have hv_lt := Finset.mem_range.mp (hW_rng hv)
    simp only [Formula.sat_allV, Formula.sat_imp, Formula.sat_or, Formula.Sat, Env.consV, Env.consVS,
      Fin.cons_zero] at h6
    have hlab := h6 v hv_lt hv
    rw [rimQuery_vLab_iff 3 hv_lt, rimQuery_vLab_iff 4 hv_lt] at hlab
    exact (rimQuery_vLab_intact_iff hv_lt).mp hlab
  have hC_sub_W : C.toFinset ⊆ W := by
    rw [hC_eq_VC]
    have := (Formula.sat_vSubset (ρ := A.toEnv.consVS V_C) (X := 0) (Y := 1) hVC_rng).mp h7
    simpa [Env.consVS, Assignment.toEnv] using this
  have hW_offΩ : ∀ v ∈ W, v ∉ C → v ∉ Ω := by
    intro v hv hvC
    have hv_lt := Finset.mem_range.mp (hW_rng hv)
    simp only [Formula.sat_allV, Formula.sat_imp, Formula.Sat, Env.consV, Env.consVS,
      Fin.cons_zero] at h8
    have hvnotVC : v ∉ V_C := fun h => hvC (List.mem_toFinset.mp (hC_eq_VC ▸ h))
    have hlab := h8 v hv_lt ⟨hv, hvnotVC⟩
    rw [rimQuery_vLab_iff 3 hv_lt] at hlab
    exact ((rimQuery_vLab3_iff hv_lt).mp hlab).2.2.2
  have hEH_ok : ∀ k ∈ E_Hk, (∃ _ : k < surv.length, rimQueryEdgeOrig J Ω V_F k < J.m) ∧
      ∀ h : k < L.graph.m, (L.graph.edge ⟨k, h⟩).1 ∈ W ∧ (L.graph.edge ⟨k, h⟩).2 ∈ W := by
    intro k hkEH
    have hk_m := Finset.mem_range.mp (hEH_rng hkEH)
    simp only [Formula.sat_allE, Formula.sat_allV, Formula.sat_imp, Formula.Sat, Env.consE, Env.consV,
      Env.consVS, Fin.cons_zero] at h9
    obtain ⟨hlab, hends⟩ := h9 k hk_m hkEH
    refine ⟨(rimQuery_eLab0_iff hS hk_m).mp hlab, fun h => ?_⟩
    have hlt := hL_val.1 _ (List.getElem_mem h)
    exact ⟨hends _ hlt.1 ⟨h, Or.inl rfl⟩, hends _ hlt.2 ⟨h, Or.inr rfl⟩⟩
  have hEH_surv : ∀ k ∈ E_Hk, k < surv.length := fun k hk => (hEH_ok k hk).1.1
  have hEH_disj_ECk : Disjoint E_Hk E_Ck := by
    have := (Formula.sat_eDisjoint (ρ := A.toEnv.consVS V_C) (X := 0) (Y := 1) hEH_rng).mp h10
    simpa [Env.consVS, Assignment.toEnv] using this
  -- Map `E_Ck_list` and `E_Hk` to original `F₀`-copy identifiers!
  let E_C_orig : List ℕ := E_Ck_list.map (rimQueryEdgeOrig J Ω V_F)
  let E_H_orig : Finset ℕ := E_Hk.image (rimQueryEdgeOrig J Ω V_F)
  have hEC_orig_fin : E_C_orig.toFinset = E_Ck.image (rimQueryEdgeOrig J Ω V_F) := by
    ext j; simp only [E_C_orig, List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hECk_eq ▸ List.mem_toFinset.mpr hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, List.mem_toFinset.mp (hECk_eq.symm ▸ hk), rfl⟩
  have hEC_orig_nd : E_C_orig.Nodup := by
    rw [List.nodup_map_iff_inj_on hECk_nd]
    intro k₁ hk₁ k₂ hk₂ hEq
    exact rimQueryEdgeOrig_inj (hEC_surv k₁ (hECk_eq ▸ List.mem_toFinset.mpr hk₁))
      (hEC_surv k₂ (hECk_eq ▸ List.mem_toFinset.mpr hk₂)) hEq
  -- Decode clause 12 (depth ≤ d).
  have hdep : (Society.mk (edgeSubsetGraph J E_H_orig) C).depth ≤ d := by
    rw [rimQuery_depth_iff hJ_val d W E_Hk C E_Ck_list E_Ck
      (fun v hv => Finset.mem_range.mpr (hW_intact v hv).2.1)
      hC_sub_W hC4 hC_nd hECk_len hECk_nd hECk_eq hC_joins (fun k hk => (hEH_ok k hk).1)
      (fun k hk => (hEH_ok k hk).2)]
    intro A_s hAs_sub hAs_ne hBs_ne ⟨e₁, he₁, e₂, he₂, hne12, hc1, hc2, hallc⟩
    have hAs_rng : A_s ⊆ Finset.range L.graph.n := Finset.Subset.trans hAs_sub (hC_eq_VC ▸ hVC_rng)
    simp only [Formula.sat_allVS, Formula.sat_imp] at h12
    have hprem : (Formula.conj [
        Formula.vSubset 0 1, Formula.vNonempty 0,
        .exV (.and (.vMem 0 1) (.neg (.vMem 0 0))),
        .exE (.exE (Formula.conj [
          .neg (.eEq 1 0), .eMem 1 1, .eMem 0 1,
          .exV (.and (.inc 0 1) (.vMem 0 0)),
          .exV (.and (.inc 0 1) (.and (.vMem 0 1) (.neg (.vMem 0 0)))),
          .exV (.and (.inc 0 0) (.vMem 0 0)),
          .exV (.and (.inc 0 0) (.and (.vMem 0 1) (.neg (.vMem 0 0)))),
          Formula.allE (Formula.imp
            (Formula.conj [
              .eMem 0 1, .exV (.and (.inc 0 0) (.vMem 0 0)),
              .exV (.and (.inc 0 0) (.and (.vMem 0 1) (.neg (.vMem 0 0))))])
            (Formula.or (.eEq 0 2) (.eEq 0 1)))]))
      ] : Formula 7 4 0 0 3 2).Sat L ((A.toEnv.consVS V_C).consVS A_s) := by
      simp only [Formula.conj, Formula.Sat, Formula.sat_top, and_true]
      refine ⟨(Formula.sat_vSubset hAs_rng).mpr (by simpa [Env.consVS, hC_eq_VC] using hAs_sub),
        (Formula.sat_vNonempty hAs_rng).mpr (by simpa [Env.consVS] using hAs_ne), ?_, ?_⟩
      · obtain ⟨b, hb⟩ := hBs_ne; obtain ⟨hbC, hbA⟩ := Finset.mem_sdiff.mp hb
        exact ⟨b, Finset.mem_range.mp (hVC_rng (hC_eq_VC ▸ hbC)),
          by simpa [Env.consV, Env.consVS] using And.intro (hC_eq_VC ▸ hbC) hbA⟩
      · obtain ⟨h1m, u1, hu1A, v1, hv1B, hJ1⟩ := hc1
        obtain ⟨h2m, u2, hu2A, v2, hv2B, hJ2⟩ := hc2
        refine ⟨e₁, h1m, e₂, h2m, hne12, he₁, he₂,
          ⟨u1, Finset.mem_range.mp (hAs_rng hu1A), ⟨h1m, hJ1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩, hu1A⟩,
          ⟨v1, Finset.mem_range.mp (hVC_rng (hC_eq_VC ▸ (Finset.mem_sdiff.mp hv1B).1)),
            ⟨h1m, hJ1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩, hC_eq_VC ▸ (Finset.mem_sdiff.mp hv1B).1, (Finset.mem_sdiff.mp hv1B).2⟩,
          ⟨u2, Finset.mem_range.mp (hAs_rng hu2A), ⟨h2m, hJ2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩, hu2A⟩,
          ⟨v2, Finset.mem_range.mp (hVC_rng (hC_eq_VC ▸ (Finset.mem_sdiff.mp hv2B).1)),
            ⟨h2m, hJ2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩, hC_eq_VC ▸ (Finset.mem_sdiff.mp hv2B).1, (Finset.mem_sdiff.mp hv2B).2⟩, ?_⟩
        simp only [Formula.sat_allE, Formula.sat_imp, Formula.sat_or, Formula.Sat,
          Formula.sat_top, and_true, Env.consE, Env.consV, Env.consVS, Fin.cons_zero]
        rintro e₃ he₃_m ⟨he₃EC, ⟨u₃, _, ⟨_, hu₃i⟩, hu₃A⟩, ⟨v₃, _, ⟨_, hv₃i⟩, hv₃VC, hv₃notA⟩⟩
        apply hallc e₃ he₃EC
        refine ⟨he₃_m, u₃, hu₃A, v₃, Finset.mem_sdiff.mpr ⟨hC_eq_VC.symm ▸ hv₃VC, hv₃notA⟩, ?_⟩
        have hne_uv : u₃ ≠ v₃ := fun h => hv₃notA (h ▸ hu₃A)
        rcases hu₃i with h1 | h1 <;> rcases hv₃i with h2 | h2
        · exact absurd (h1.symm.trans h2) hne_uv
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact absurd (h1.symm.trans h2) hne_uv
    have hconc := h12 A_s hAs_rng hprem
    rw [sat_exVN] at hconc
    obtain ⟨s, hs_lt, R, hR_rng, hR_sat⟩ := hconc
    simp only [Formula.Sat, Formula.sat_top, and_true] at hR_sat
    obtain ⟨hR1, hR2, hR3, hR4⟩ := hR_sat
    have hR_sub_W : R ⊆ W := by
      have hsub := (Formula.sat_vSubset (ρ := (prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R) (X := 0) (Y := 3)
        (by simpa [Env.consVS, prependV_V] using hR_rng)).mp hR1
      simpa only [Env.consVS, prependV_V, Assignment.toEnv, Fin.cons_zero, fin3_cons] using hsub
    refine ⟨s, hs_lt, R, hR_sub_W, ?_, ?_, ?_⟩
    · intro x hxA hno
      simp only [Formula.sat_allV, Formula.sat_imp, Formula.Sat, sat_vNotInBound] at hR2
      have hx' := hR2 x (Finset.mem_range.mp (hAs_rng hxA))
      have hprem_x : (((prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R).consV x).v 0 ∈
          (((prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R).consV x).V 1 ∧
          ∀ i : Fin d, (((prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R).consV x).v 0 ≠
            (((prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R).consV x).v ⟨1 + i.1, by omega⟩ := by
        refine ⟨by simpa only [Env.consV, Env.consVS, prependV_V, Fin.cons_zero, fin1_cons] using hxA, fun i => ?_⟩
        rw [consV_consVS_prependV_v_bound]; exact hno i
      exact hx' hprem_x
    · intro x hxC hxnotA hno
      simp only [Formula.sat_allV, Formula.sat_imp, Formula.Sat, sat_vNotInBound] at hR3
      have hx' := hR3 x (Finset.mem_range.mp (hVC_rng (hC_eq_VC ▸ hxC)))
      have hprem_x : (((prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R).consV x).v 0 ∈
          (((prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R).consV x).V 2 ∧
          (((prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R).consV x).v 0 ∉
            (((prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R).consV x).V 1 ∧
          ∀ i : Fin d, (((prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R).consV x).v 0 ≠
            (((prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R).consV x).v ⟨1 + i.1, by omega⟩ := by
        refine ⟨by simpa only [Env.consV, Env.consVS, prependV_V, Fin.cons_zero, fin2_cons] using (hC_eq_VC ▸ hxC),
          by simpa only [Env.consV, Env.consVS, prependV_V, Fin.cons_zero, fin1_cons] using hxnotA, fun i => ?_⟩
        rw [consV_consVS_prependV_v_bound]; exact hno i
      exact hx' hprem_x
    · intro x hxR y hyW hno hxy
      simp only [Formula.sat_allV, Formula.sat_imp, Formula.Sat, sat_vNotInBound, Formula.sat_vAdjInE] at hR4
      have hxy' : (edgeSubsetGraph L.graph
          (((((prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R).consV x).consV y).E 0)).adj.Adj x y := by
        simpa only [Env.consV, Env.consVS, prependV_E, Assignment.toEnv] using hxy
      have hyW' : y ∈ ((((prependV ((A.toEnv.consVS V_C).consVS A_s) s).consVS R).consV x).consV y).V 3 := by
        simpa only [Env.consV, Env.consVS, prependV_V, Assignment.toEnv, fin3_cons] using hyW
      refine hR4 x (Finset.mem_range.mp (hR_rng hxR)) hxR y (Finset.mem_range.mp (hW_rng hyW)) ⟨hyW', fun i => ?_, hxy'⟩
      rw [consV_consV_consVS_prependV_v_bound]; exact hno i
  -- Decode clause 13 (exterior with fresh hub embeds in the sphere).
  have hExtPlan : (exteriorWithHub J Ω V_F C W E_H_orig).EmbedsIn 2 True := by
    obtain ⟨V_ext_hub, hVext_rng, E_ext_hub, hEext_rng, hVext_def, hEext_def, hnoK⟩ := h13
    have hVext_eq : V_ext_hub = insert (freshHub J) (V_F \ (W \ C.toFinset)) := by
      ext x; constructor
      · intro hx
        have hx_lt := Finset.mem_range.mp (hVext_rng hx)
        simp only [Formula.sat_allV, Formula.sat_iff, Formula.sat_or, Formula.disj, Formula.Sat,
          Env.consV, Env.consVS, Env.consES, Fin.cons_zero] at hVext_def
        have hcond := (hVext_def x hx_lt).mp hx
        rw [rimQuery_vLab_iff 6 hx_lt, rimQuery_vLab_iff 1 hx_lt, rimQuery_vLab_iff 2 hx_lt,
            rimQuery_vLab_iff 3 hx_lt, rimQuery_vLab_iff 4 hx_lt, rimQuery_vLab_iff 5 hx_lt] at hcond
        rcases hcond with h6' | ⟨hsurv, hnotWC⟩
        · rw [rimQuery_vLab6_iff.mp h6']; exact Finset.mem_insert_self _ _
        · have hsurv' : rimQueryVLab J Ω V_F x = 1 ∨ rimQueryVLab J Ω V_F x = 2 ∨
              rimQueryVLab J Ω V_F x = 3 ∨ rimQueryVLab J Ω V_F x = 4 ∨ rimQueryVLab J Ω V_F x = 5 := by
            rcases hsurv with h | h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            · exact h.elim
          have hxVF : x ∈ V_F := (rimQuery_vLab_surv_iff hVF).mp hsurv'
          exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxVF, fun h => hnotWC ⟨(Finset.mem_sdiff.mp h).1,
            fun hc => (Finset.mem_sdiff.mp h).2 (hC_eq_VC.symm ▸ hc)⟩⟩)
      · intro hx
        have hx_lt : x < L.graph.n := by
          rcases Finset.mem_insert.mp hx with rfl | h
          · rw [hL_n]; unfold freshHub; omega
          · have hlt := Finset.mem_range.mp (hVF (Finset.mem_sdiff.mp h).1); rw [rimAugGraph_n] at hlt; rw [hL_n]; omega
        simp only [Formula.sat_allV, Formula.sat_iff, Formula.sat_or, Formula.disj, Formula.Sat,
          Env.consV, Env.consVS, Env.consES, Fin.cons_zero] at hVext_def
        apply (hVext_def x hx_lt).mpr
        rw [rimQuery_vLab_iff 6 hx_lt, rimQuery_vLab_iff 1 hx_lt, rimQuery_vLab_iff 2 hx_lt,
            rimQuery_vLab_iff 3 hx_lt, rimQuery_vLab_iff 4 hx_lt, rimQuery_vLab_iff 5 hx_lt]
        rcases Finset.mem_insert.mp hx with rfl | h
        · exact Or.inl (rimQuery_vLab6_iff.mpr rfl)
        · obtain ⟨hxVF, hxnotWC⟩ := Finset.mem_sdiff.mp h
          have hsurv := (rimQuery_vLab_surv_iff hVF).mpr hxVF
          refine Or.inr ⟨?_, fun ⟨hxW, hxnotVC⟩ => hxnotWC (Finset.mem_sdiff.mpr ⟨hxW, fun hc => hxnotVC (hC_eq_VC ▸ hc)⟩)⟩
          rcases hsurv with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hEext_iff : ∀ k (hk : k < L.graph.m), k ∈ E_ext_hub ↔
        (k < surv.length ∧ k ∉ E_Hk) ∨
        (surv.length ≤ k ∧ ∃ c ∈ C.toFinset, (L.graph.edge ⟨k, hk⟩).1 = c ∨ (L.graph.edge ⟨k, hk⟩).2 = c) := by
      intro k hk_m
      simp only [Formula.sat_allE, Formula.sat_iff, Formula.sat_or, Formula.disj, Formula.Sat,
        Env.consE, Env.consV, Env.consVS, Env.consES, Fin.cons_zero] at hEext_def
      rw [hEext_def k hk_m]
      have h012 := rimQuery_eLab012_iff hS hk_m
      have h3' := rimQuery_eLab3_iff hS hk_m
      constructor
      · rintro (⟨hl, hnot⟩ | ⟨hl3, c, _, hcVC, _, hcinc⟩)
        · have hl' : (∃ h : k < L.eLabel.length, L.eLabel[k]'h = 0) ∨
              (∃ h : k < L.eLabel.length, L.eLabel[k]'h = 1) ∨
              (∃ h : k < L.eLabel.length, L.eLabel[k]'h = 2) := by
            rcases hl with h0 | h1 | h2 | hF
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
            · exact hF.elim
          exact Or.inl ⟨h012.mp hl', hnot⟩
        · exact Or.inr ⟨h3'.mp hl3, c, hC_eq_VC.symm ▸ hcVC, hcinc⟩
      · rintro (⟨hks, hnot⟩ | ⟨hkge, c, hcC, hcinc⟩)
        · refine Or.inl ⟨?_, hnot⟩
          rcases h012.mpr hks with h0 | h1 | h2
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr ⟨h3'.mpr hkge, c, Finset.mem_range.mp (hVC_rng (hC_eq_VC ▸ hcC)), hC_eq_VC ▸ hcC, hk_m, hcinc⟩
    have hnoK_iff : ¬ (completeGraph 5).HasMinor (residualGraph (edgeSubsetGraph L.graph E_ext_hub) V_ext_hub) ∧
        ¬ (completeBipartite 3 3).HasMinor (residualGraph (edgeSubsetGraph L.graph E_ext_hub) V_ext_hub) := by
      simp only [Formula.noK5NoK33InE, Formula.Sat] at hnoK
      have hK5_noIso : ∀ x < (completeGraph 5).n, ∃ y < (completeGraph 5).n, (completeGraph 5).adj.Adj x y := fun x hx => by
        have hx5 : x < 5 := hx
        by_cases hx0 : x = 0
        · exact ⟨1, by simp [completeGraph], completeGraph_adj_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · exact ⟨0, by simp [completeGraph], completeGraph_adj_iff.mpr ⟨by omega, by omega, by omega⟩⟩
      have hK33_noIso : ∀ x < (completeBipartite 3 3).n, ∃ y < (completeBipartite 3 3).n, (completeBipartite 3 3).adj.Adj x y := fun x hx => by
        have hx6 : x < 6 := hx
        by_cases hx3 : x < 3
        · refine ⟨3, by simp [completeBipartite], by omega, (x, 3), ?_, Or.inl ⟨rfl, rfl⟩⟩
          simp only [completeBipartite, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨x, hx3, 0, by omega, rfl⟩
        · refine ⟨0, by simp [completeBipartite], by omega, (0, x), ?_, Or.inr ⟨rfl, rfl⟩⟩
          simp only [completeBipartite, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨0, by omega, x - 3, by omega, Prod.ext rfl (by omega)⟩
      let ρ_ext := ((A.toEnv.consVS V_C).consVS V_ext_hub).consES E_ext_hub
      have h5' := Formula.sat_hasMinorInE (lv := 7) (le := 4) (L := L) (ρ := ρ_ext) (U := 0) (Y := 0)
        (completeGraph_isValid 5) (fun e he => (completeGraph_isSimple 5).2.1 e he)
        hK5_noIso (by exact hVext_rng)
      have h33' := Formula.sat_hasMinorInE (lv := 7) (le := 4) (L := L) (ρ := ρ_ext) (U := 0) (Y := 0)
        (completeBipartite_isValid 3 3) (fun e he => (completeBipartite_isSimple 3 3).2.1 e he)
        hK33_noIso (by exact hVext_rng)
      exact ⟨by simpa only [ρ_ext, Env.consVS, Env.consES, Fin.cons_zero] using (mt h5'.mpr hnoK.1),
             by simpa only [ρ_ext, Env.consVS, Env.consES, Fin.cons_zero] using (mt h33'.mpr hnoK.2)⟩
    have hres_val : (residualGraph (edgeSubsetGraph L.graph E_ext_hub) V_ext_hub).IsValid :=
      residualGraph_isValid (edgeSubsetGraph_isValid hL_val.1 E_ext_hub) V_ext_hub
    have hext_val : (exteriorWithHub J Ω V_F C W E_H_orig).IsValid :=
      exteriorWithHub_isValid hS (fun v hv => (hW_intact v (hC_sub_W (List.mem_toFinset.mpr hv))).2.1) W E_H_orig
    have hadj_e := rimQuery_ext_adj_eq hS C W E_Hk V_ext_hub E_ext_hub hEH_surv (fun v hv => (hW_intact v hv).1)
      (fun v hv => (hW_intact v hv).2.1) hC_sub_W hVext_eq hEext_iff
    exact (embedsIn_sphere_iff_of_adj_eq hres_val hext_val rfl hadj_e).mp
      ((k5_k33_no_minor_iff_embedsIn_sphere hres_val).mp hnoK_iff)
  -- Assemble all 12 fields of `IsPermittedPair`!
  refine ⟨hA_val, hEH_surv, hEC_surv, C, E_C_orig, hEC_orig_fin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdep, hExtPlan⟩
  · -- `IsSimpleCycleCopies F₀ (J.m + Ω.length) V_F C E_C_orig`
    refine ⟨hC4, hC_nd, fun v hv => ⟨(hW_intact v (hC_sub_W (List.mem_toFinset.mpr hv))).1,
        by have := (hW_intact v (hC_sub_W (List.mem_toFinset.mpr hv))).2.1; simp [rimAugGraph_n]; omega⟩,
      by simp [E_C_orig, hECk_len], hEC_orig_nd, fun i => ?_⟩
    have hi_ec : i.1 < E_Ck_list.length := by omega
    let k := E_Ck_list[i.1]'hi_ec
    have hk_in : k ∈ E_Ck := hECk_eq ▸ List.mem_toFinset.mpr (List.getElem_mem hi_ec)
    obtain ⟨⟨hks, hlt_max⟩, _⟩ := hEC_ok k hk_in
    have hget_orig : E_C_orig.getD i.1 0 = rimQueryEdgeOrig J Ω V_F k := by
      rw [List.getD_eq_getElem _ _ (by simp [E_C_orig, hi_ec])]; simp [E_C_orig, k]
    have hget_k : E_Ck_list.getD i.1 0 = k := List.getD_eq_getElem _ _ hi_ec
    obtain ⟨hkm, hJ⟩ := hC_joins i
    refine ⟨by rw [hget_orig]; exact rimQueryEdgeOrig_lt hks, by rw [hget_orig]; exact hlt_max, ?_⟩
    have hfin1 : (⟨E_C_orig.getD i.1 0, by rw [hget_orig]; exact rimQueryEdgeOrig_lt hks⟩ : Fin F₀.m) =
        ⟨rimQueryEdgeOrig J Ω V_F k, rimQueryEdgeOrig_lt hks⟩ := Fin.ext hget_orig
    have hfin2 : (⟨E_Ck_list.getD i.1 0, hkm⟩ : Fin L.graph.m) = ⟨k, by rw [hL_m]; omega⟩ := Fin.ext hget_k
    rw [hfin1, ← rimQueryLabelled_edge_orig hks, ← hfin2]; exact hJ
  · exact fun v hv => (hW_intact v (hC_sub_W (List.mem_toFinset.mpr hv))).2.1
  · exact fun v hv => (hW_intact v hv).1
  · exact fun v hv => (hW_intact v hv).2.1
  · exact hC_sub_W
  · exact hW_offΩ
  · intro j hj
    obtain ⟨k, hkEH, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨⟨hks, hjm⟩, hends⟩ := hEH_ok k hkEH
    refine ⟨hjm, ?_⟩
    have hedge : L.graph.edge ⟨k, by rw [hL_m]; omega⟩ = J.edge ⟨rimQueryEdgeOrig J Ω V_F k, hjm⟩ := by
      have h1 := rimQueryLabelled_edge_orig (J := J) (Ω := Ω) (V_F := V_F) hks
      have h2 := rimAugGraph_edge_orig (J := J) (Ω := Ω) hjm
      have hfin : (⟨rimQueryEdgeOrig J Ω V_F k, rimQueryEdgeOrig_lt hks⟩ : Fin F₀.m) =
          ⟨rimQueryEdgeOrig J Ω V_F k, by rw [rimAugGraph_m]; omega⟩ := Fin.ext rfl
      rw [h1, hfin, h2]
    exact hedge ▸ hends (by rw [hL_m]; omega)
  · rw [hEC_orig_fin, Finset.disjoint_left]
    intro j hj1 hj2
    obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hj1
    obtain ⟨k2, hk2, hEq⟩ := Finset.mem_image.mp hj2
    have hk_eq := rimQueryEdgeOrig_inj (hEC_surv k2 hk2) (hEH_surv k1 hk1) hEq
    exact Finset.disjoint_left.mp hEH_disj_ECk hk1 (hk_eq ▸ hk2)
  · intro j hinc_off
    have hje_F0 : F₀.edge ⟨j.1, by rw [rimAugGraph_m]; omega⟩ = J.edge j := rimAugGraph_edge_orig j.2
    have hboth_VF : (J.edge j).1 ∈ V_F ∧ (J.edge j).2 ∈ V_F := by
      have hlt := hJ_val _ (List.getElem_mem j.2)
      have hlt1 : (J.edge j).1 < J.n := hlt.1
      have hlt2 : (J.edge j).2 < J.n := hlt.2
      have hF0_adj : (J.edge j).1 ≠ (J.edge j).2 → F₀.adj.Adj (J.edge j).1 (J.edge j).2 := fun hne =>
        ⟨hne, J.edge j, List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem j.2)), Or.inl ⟨rfl, rfl⟩⟩
      rcases hinc_off with ⟨h1W, _⟩ | ⟨h2W, _⟩
      · refine ⟨(hW_intact _ h1W).1, ?_⟩
        by_cases hEq : (J.edge j).1 = (J.edge j).2
        · exact hEq ▸ (hW_intact _ h1W).1
        · exact (hW_intact _ h1W).2.2 _ (by dsimp only [F₀]; rw [rimAugGraph_n]; omega) (hF0_adj hEq)
      · refine ⟨?_, (hW_intact _ h2W).1⟩
        by_cases hEq : (J.edge j).1 = (J.edge j).2
        · exact hEq.symm ▸ (hW_intact _ h2W).1
        · exact (hW_intact _ h2W).2.2 _ (by dsimp only [F₀]; rw [rimAugGraph_n]; omega) (hF0_adj hEq).symm
    have hj_surv : (⟨j.1, by rw [rimAugGraph_m]; omega⟩ : Fin F₀.m) ∈ surv :=
      (mem_survivingRimEdges_iff J Ω V_F _).mpr (by rw [hje_F0]; exact hboth_VF)
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hj_surv
    have hk_m : k < L.graph.m := by rw [hL_m]; omega
    have horig_k : rimQueryEdgeOrig J Ω V_F k = j.1 := by rw [rimQueryEdgeOrig_of_lt hk]; exact congrArg Fin.val hkeq
    have hedge_k : L.graph.edge ⟨k, hk_m⟩ = J.edge j := by
      have h1 := rimQueryLabelled_edge_surv (J := J) (Ω := Ω) (V_F := V_F) hk
      rw [hkeq, hje_F0] at h1; exact h1
    simp only [Formula.sat_allE, Formula.sat_imp, Formula.Sat, Env.consE, Env.consV, Env.consVS,
      Fin.cons_zero] at h11
    have hk_EH : k ∈ E_Hk := by
      apply h11 k hk_m ((rimQuery_eLab0_iff hS hk_m).mpr ⟨hk, horig_k.symm ▸ j.2⟩)
      rcases hinc_off with ⟨h1W, h1notC⟩ | ⟨h2W, h2notC⟩
      · exact ⟨(J.edge j).1, Finset.mem_range.mp (hW_rng h1W), ⟨hk_m, by rw [hedge_k]; exact Or.inl rfl⟩,
          h1W, fun hc => h1notC (List.mem_toFinset.mp (hC_eq_VC ▸ hc))⟩
      · exact ⟨(J.edge j).2, Finset.mem_range.mp (hW_rng h2W), ⟨hk_m, by rw [hedge_k]; exact Or.inr rfl⟩,
          h2W, fun hc => h2notC (List.mem_toFinset.mp (hC_eq_VC ▸ hc))⟩
    exact Finset.mem_image.mpr ⟨k, hk_EH, horig_k⟩
  · exact fun v hv => (hW_intact v hv).2.2

set_option maxHeartbeats 800000 in
private theorem permittedPairFormula_sat_mpr
    {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid)
    {V_F : Finset ℕ} (hVF : V_F ⊆ Finset.range (rimAugGraph J Ω).n)
    (d : ℕ) (A : Mso.Assignment 1 2)
    (hvalid : A.Valid (rimQueryLabelled J Ω V_F).graph ∧
      (∀ k ∈ A.eSets 0, k < (survivingRimEdges J Ω V_F).length) ∧
      (∀ k ∈ A.eSets 1, k < (survivingRimEdges J Ω V_F).length) ∧
      ∃ C E_C : List ℕ,
        E_C.toFinset = (A.eSets 1).image (rimQueryEdgeOrig J Ω V_F) ∧
        IsPermittedPair J Ω d V_F C E_C (A.vSets 0) ((A.eSets 0).image (rimQueryEdgeOrig J Ω V_F))) :
    (permittedPairFormula d).Satisfies (rimQueryLabelled J Ω V_F) A := by
  classical
  let L := rimQueryLabelled J Ω V_F
  let F₀ := rimAugGraph J Ω
  let surv := survivingRimEdges J Ω V_F
  have hL_val : L.IsValid 7 4 := rimQueryLabelled_isValid hS V_F
  have hJ_val : J.IsValid := hS.1
  have hL_n : L.graph.n = J.n + 2 := rfl
  have hL_m : L.graph.m = surv.length + J.n := rimQueryLabelled_m J Ω V_F
  let W := A.vSets 0
  let E_Hk := A.eSets 0
  let E_Ck := A.eSets 1
  obtain ⟨hA_val, hEH_surv, hEC_surv, C, E_C_orig, hEC_orig_fin, hP⟩ := hvalid
  obtain ⟨hCyc, hC_lt, hW_VF, hW_lt, hC_sub_W, hW_offΩ, hEH_ends, hEH_disj_EC, hOffC_EH, hW_intact, hdep, hExtPlan⟩ := hP
  obtain ⟨hC4, hC_nd, hC_VF, hEC_len, hEC_nd, hC_joins_F0⟩ := hCyc
  have hW_rng : W ⊆ Finset.range L.graph.n := hA_val.1 0
  have hEH_rng : E_Hk ⊆ Finset.range L.graph.m := hA_val.2 0
  have hEC_rng : E_Ck ⊆ Finset.range L.graph.m := hA_val.2 1
  let V_C : Finset ℕ := C.toFinset
  have hVC_rng : V_C ⊆ Finset.range L.graph.n := Finset.Subset.trans hC_sub_W hW_rng
  -- Map `E_C_orig` back to surviving edge indices `E_Ck_list : List ℕ`!
  have hback_EC : ∀ i : Fin C.length, ∃ k ∈ E_Ck, rimQueryEdgeOrig J Ω V_F k = E_C_orig.getD i.1 0 := by
    intro i
    have hmem : E_C_orig.getD i.1 0 ∈ E_C_orig.toFinset := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.mem_toFinset.mpr (List.getElem_mem _)
    rw [hEC_orig_fin] at hmem; exact Finset.mem_image.mp hmem
  let E_Ck_list : List ℕ := List.ofFn fun i : Fin C.length => (hback_EC i).choose
  have hECk_len : E_Ck_list.length = C.length := List.length_ofFn
  have hECk_eq : E_Ck_list.toFinset = E_Ck := by
    apply Finset.Subset.antisymm
    · intro k hk; rw [List.mem_toFinset] at hk; simp only [E_Ck_list, List.mem_ofFn] at hk
      obtain ⟨i, rfl⟩ := hk; exact (hback_EC i).choose_spec.1
    · intro k hk
      have hmem : rimQueryEdgeOrig J Ω V_F k ∈ E_C_orig := List.mem_toFinset.mp (hEC_orig_fin ▸ Finset.mem_image.mpr ⟨k, hk, rfl⟩)
      obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hmem
      have hiC : i < C.length := by omega
      have hsp := (hback_EC ⟨i, hiC⟩).choose_spec
      have hget : E_C_orig.getD i 0 = rimQueryEdgeOrig J Ω V_F k := by rw [List.getD_eq_getElem _ _ hi]; exact hEq
      have hk_eq : (hback_EC ⟨i, hiC⟩).choose = k :=
        rimQueryEdgeOrig_inj (hEC_surv _ hsp.1) (hEC_surv _ hk) (hsp.2.trans hget)
      rw [List.mem_toFinset]; simp only [E_Ck_list, List.mem_ofFn]; exact ⟨⟨i, hiC⟩, hk_eq⟩
  have hECk_nd : E_Ck_list.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    simp only [E_Ck_list, List.getElem_ofFn] at hEq
    have h1 := (hback_EC ⟨i.1, by simpa [E_Ck_list] using i.2⟩).choose_spec.2
    have h2 := (hback_EC ⟨j.1, by simpa [E_Ck_list] using j.2⟩).choose_spec.2
    have hEq' : E_C_orig.getD i.1 0 = E_C_orig.getD j.1 0 := by rw [← h1, hEq, h2]
    rw [List.getD_eq_getElem _ _ (by simp [E_Ck_list] at i; omega),
        List.getD_eq_getElem _ _ (by simp [E_Ck_list] at j; omega)] at hEq'
    exact Fin.ext ((List.Nodup.getElem_inj_iff hEC_nd).mp hEq')
  have hC_joins_L : ∀ i : Fin C.length, ∃ h : E_Ck_list.getD i.1 0 < L.graph.m,
      Joins (L.graph.edge ⟨E_Ck_list.getD i.1 0, h⟩) C[i]
        (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i))) := by
    intro i
    have hget : E_Ck_list.getD i.1 0 = (hback_EC i).choose := by
      rw [List.getD_eq_getElem _ _ (by simp [E_Ck_list])]; simp [E_Ck_list]
    have hks : (hback_EC i).choose < surv.length := hEC_surv _ (hback_EC i).choose_spec.1
    have horig_eq := (hback_EC i).choose_spec.2
    obtain ⟨hF0m, _, hJ⟩ := hC_joins_F0 i
    have hlt_m : E_Ck_list.getD i.1 0 < L.graph.m := by rw [hget, hL_m]; omega
    refine ⟨hlt_m, ?_⟩
    have hfin1 : (⟨E_Ck_list.getD i.1 0, hlt_m⟩ : Fin L.graph.m) =
        ⟨(hback_EC i).choose, by have := hL_m; omega⟩ := Fin.ext hget
    have hfin2 : (⟨rimQueryEdgeOrig J Ω V_F (hback_EC i).choose, rimQueryEdgeOrig_lt hks⟩ : Fin F₀.m) =
        ⟨E_C_orig.getD i.1 0, hF0m⟩ := Fin.ext horig_eq
    rw [hfin1, rimQueryLabelled_edge_orig hks, hfin2]; exact hJ
  -- Helper: every `k ∈ E_Ck` corresponds to a unique position `i : Fin C.length`.
  have hECk_pos : ∀ k ∈ E_Ck, ∃ i : Fin C.length, E_Ck_list.getD i.1 0 = k := by
    intro k hk
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hECk_eq.symm ▸ hk))
    exact ⟨⟨i, by omega⟩, by rw [List.getD_eq_getElem _ _ hi]; exact hEq⟩
  have hEH_ok : ∀ k ∈ E_Hk, (∃ _ : k < surv.length, rimQueryEdgeOrig J Ω V_F k < J.m) ∧
      ∀ h : k < L.graph.m, (L.graph.edge ⟨k, h⟩).1 ∈ W ∧ (L.graph.edge ⟨k, h⟩).2 ∈ W := by
    intro k hkEH
    have hks := hEH_surv k hkEH
    obtain ⟨hjm, h1W, h2W⟩ := hEH_ends _ (Finset.mem_image.mpr ⟨k, hkEH, rfl⟩)
    refine ⟨⟨hks, hjm⟩, fun h => ?_⟩
    have hedge : L.graph.edge ⟨k, h⟩ = J.edge ⟨rimQueryEdgeOrig J Ω V_F k, hjm⟩ := by
      have h1 := rimQueryLabelled_edge_orig (J := J) (Ω := Ω) (V_F := V_F) hks
      have h2 := rimAugGraph_edge_orig (J := J) (Ω := Ω) hjm
      have hfin : (⟨rimQueryEdgeOrig J Ω V_F k, rimQueryEdgeOrig_lt hks⟩ : Fin F₀.m) =
          ⟨rimQueryEdgeOrig J Ω V_F k, by rw [rimAugGraph_m]; omega⟩ := Fin.ext rfl
      have hkf : (⟨k, h⟩ : Fin L.graph.m) = ⟨k, by rw [hL_m]; omega⟩ := Fin.ext rfl
      rw [hkf, h1, hfin, h2]
    rw [hedge]; exact ⟨h1W, h2W⟩
  -- Provide `V_C = C.toFinset` and verify all 13 clauses!
  refine ⟨hA_val, V_C, hVC_rng, ?_⟩
  simp only [Formula.conj, Formula.Sat, Formula.sat_top, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: `V_C` = endpoints of `E_C`.
    simp only [Formula.sat_allV, Formula.sat_iff, Formula.Sat, Env.consV, Env.consE, Env.consVS,
      Fin.cons_zero]
    intro u _
    constructor
    · intro hu
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
      obtain ⟨hm, hJ⟩ := hC_joins_L ⟨i, hi⟩
      have hk_mem : E_Ck_list.getD i 0 ∈ E_Ck := hECk_eq ▸ List.mem_toFinset.mpr
        (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      exact ⟨E_Ck_list.getD i 0, hm, hk_mem, hm, hJ.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩
    · rintro ⟨k, _, hkEC, hm, hinc⟩
      obtain ⟨i, rfl⟩ := hECk_pos k hkEC
      obtain ⟨_, hJ⟩ := hC_joins_L i
      have hmem_pair : u = C[i] ∨ u = C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)) := by
        rcases hinc with h1 | h1 <;> rcases hJ with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl (h1.symm.trans ha)
        · exact Or.inr (h1.symm.trans hb)
        · exact Or.inr (h1.symm.trans hb)
        · exact Or.inl (h1.symm.trans ha)
      rcases hmem_pair with h1 | h2
      · rw [h1]; exact List.mem_toFinset.mpr (List.getElem_mem _)
      · rw [h2]; exact List.mem_toFinset.mpr (List.getElem_mem _)
  · -- Clause 2: `E_C` edges have `eLab ∈ {0, 1}` and distinct ends.
    simp only [Formula.sat_allE, Formula.sat_imp, Formula.sat_or, Formula.Sat, Env.consE, Env.consV,
      Env.consVS, Fin.cons_zero]
    intro k hk_m hkEC
    obtain ⟨i, rfl⟩ := hECk_pos k hkEC
    have hks := hEC_surv _ hkEC
    have hget : E_Ck_list.getD i.1 0 = (hback_EC i).choose := by
      rw [List.getD_eq_getElem _ _ (by simp [E_Ck_list])]; simp [E_Ck_list]
    have hlt_max : rimQueryEdgeOrig J Ω V_F (E_Ck_list.getD i.1 0) < J.m + Ω.length := by
      rw [hget, (hback_EC i).choose_spec.2]; exact (hC_joins_F0 i).choose_spec.1
    obtain ⟨hm, hJ⟩ := hC_joins_L i
    have hne_ci : C[i] ≠ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)) := fun hEq => by
      have hidx := (List.Nodup.getElem_inj_iff hC_nd).mp hEq
      by_cases hlt : i.1 + 1 < C.length
      · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
      · have : i.1 + 1 = C.length := by omega
        rw [this, Nat.mod_self] at hidx; omega
    refine ⟨(rimQuery_eLab01_iff hS hk_m).mpr ⟨hks, hlt_max⟩, C[i], Finset.mem_range.mp (hVC_rng (List.mem_toFinset.mpr (List.getElem_mem i.2))),
      C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)), Finset.mem_range.mp (hVC_rng (List.mem_toFinset.mpr (List.getElem_mem _))),
      hne_ci, ⟨hm, hJ.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩,
      ⟨hm, hJ.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩⟩
  · -- Clause 3: degree 2 in `E_C` at every `u ∈ V_C`.
    simp only [Formula.sat_allV, Formula.sat_allE, Formula.sat_imp, Formula.sat_or, Formula.Sat,
      Env.consV, Env.consE, Env.consVS, Fin.cons_zero]
    intro u _ huVC
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp huVC)
    let i_prev : Fin C.length := ⟨(i + C.length - 1) % C.length, Nat.mod_lt _ (by omega)⟩
    let i_cur : Fin C.length := ⟨i, hi⟩
    have hprev_next : (i_prev.1 + 1) % C.length = i := by
      dsimp only [i_prev]; rw [Nat.mod_add_mod, show i + C.length - 1 + 1 = i + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hne_idx : i_prev ≠ i_cur := fun h => by
      have h1 : (i + C.length - 1) % C.length = i := congrArg Fin.val h
      by_cases h0 : i = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [show i + C.length - 1 = (i - 1) + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    obtain ⟨hm1, hJ1⟩ := hC_joins_L i_prev
    obtain ⟨hm2, hJ2⟩ := hC_joins_L i_cur
    have he1_mem : E_Ck_list.getD i_prev.1 0 ∈ E_Ck := hECk_eq ▸ List.mem_toFinset.mpr
      (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    have he2_mem : E_Ck_list.getD i_cur.1 0 ∈ E_Ck := hECk_eq ▸ List.mem_toFinset.mpr
      (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    have hne_e : E_Ck_list.getD i_prev.1 0 ≠ E_Ck_list.getD i_cur.1 0 := fun hEq => by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hEq
      exact hne_idx (Fin.ext ((List.Nodup.getElem_inj_iff hECk_nd).mp hEq))
    have hJ1_inc : (L.graph.edge ⟨E_Ck_list.getD i_prev.1 0, hm1⟩).1 = C[i]'hi ∨
        (L.graph.edge ⟨E_Ck_list.getD i_prev.1 0, hm1⟩).2 = C[i]'hi := by
      have hc : C[(i_prev.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i_prev)) = C[i]'hi := by
        congr 1
      rw [hc] at hJ1
      exact hJ1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    refine ⟨E_Ck_list.getD i_prev.1 0, hm1, E_Ck_list.getD i_cur.1 0, hm2, hne_e, he1_mem, he2_mem,
      ⟨hm1, hJ1_inc⟩,
      ⟨hm2, hJ2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩, ?_⟩
    rintro e₃ _ ⟨he₃EC, _, hinc3⟩
    obtain ⟨j, rfl⟩ := hECk_pos e₃ he₃EC
    obtain ⟨_, hJ3⟩ := hC_joins_L j
    have hcases : C[i]'hi = C[j] ∨ C[i]'hi = C[(j.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos j)) := by
      rcases hinc3 with h1 | h1 <;> rcases hJ3 with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact Or.inl (h1.symm.trans ha)
      · exact Or.inr (h1.symm.trans hb)
      · exact Or.inr (h1.symm.trans hb)
      · exact Or.inl (h1.symm.trans ha)
    rcases hcases with h1 | h2
    · right; congr 1; exact ((List.Nodup.getElem_inj_iff hC_nd).mp h1).symm
    · left; congr 1
      have hidx := (List.Nodup.getElem_inj_iff hC_nd).mp h2
      dsimp only [i_prev]
      by_cases hlt : j.1 + 1 < C.length
      · rw [Nat.mod_eq_of_lt hlt] at hidx
        rw [hidx, show j.1 + 1 + C.length - 1 = j.1 + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      · have hjL : j.1 + 1 = C.length := by omega
        rw [hjL, Nat.mod_self] at hidx
        rw [hidx, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · -- Clause 4: `|V_C| ≥ 4`.
    simp only [Env.consV, Env.consVS, Fin.cons_zero]
    have hne_get : ∀ a b (ha : a < C.length) (hb : b < C.length), a ≠ b → C[a]'ha ≠ C[b]'hb := fun a b ha hb hne hEq =>
      hne ((List.Nodup.getElem_inj_iff hC_nd).mp hEq)
    exact ⟨C[0]'(by omega), Finset.mem_range.mp (hVC_rng (List.mem_toFinset.mpr (List.getElem_mem _))),
      C[1]'(by omega), Finset.mem_range.mp (hVC_rng (List.mem_toFinset.mpr (List.getElem_mem _))),
      C[2]'(by omega), Finset.mem_range.mp (hVC_rng (List.mem_toFinset.mpr (List.getElem_mem _))),
      C[3]'(by omega), Finset.mem_range.mp (hVC_rng (List.mem_toFinset.mpr (List.getElem_mem _))),
      List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _),
      List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _),
      hne_get 0 1 _ _ (by omega), hne_get 0 2 _ _ (by omega), hne_get 0 3 _ _ (by omega),
      hne_get 1 2 _ _ (by omega), hne_get 1 3 _ _ (by omega), hne_get 2 3 _ _ (by omega)⟩
  · -- Clause 5: `(V_C, E_C)` connected.
    refine (Formula.sat_vConnectedInE (ρ := A.toEnv.consVS V_C) (X := 0) (Y := 1) hVC_rng).mpr ?_
    change (edgeSubsetGraph L.graph E_Ck).IsConnectedSet (V_C : Set ℕ)
    refine { nonempty := ⟨⟨C[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩⟩, preconnected := fun a b => ?_ }
    have hto0 : ∀ k (hk : k < C.length),
        ((edgeSubsetGraph L.graph E_Ck).adj.induce (V_C : Set ℕ)).Reachable
          ⟨C[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
          ⟨C[k]'hk, List.mem_toFinset.mpr (List.getElem_mem hk)⟩ := by
      intro k; induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        obtain ⟨hm, hJ⟩ := hC_joins_L ⟨k, by omega⟩
        have hck : C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[k + 1]'hk := by
          congr 1; exact Nat.mod_eq_of_lt hk
        rw [hck] at hJ
        have he_mem : E_Ck_list.getD k 0 ∈ E_Ck := hECk_eq ▸ List.mem_toFinset.mpr
          (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        have hne_c : C[k]'(by omega) ≠ C[k + 1]'hk := fun h => by
          have := (List.Nodup.getElem_inj_iff hC_nd).mp h; omega
        have hadj : (edgeSubsetGraph L.graph E_Ck).adj.Adj (C[k]'(by omega)) (C[k + 1]'hk) :=
          ⟨hne_c, L.graph.edge ⟨E_Ck_list.getD k 0, hm⟩, by
            simp only [edgeSubsetGraph, List.mem_filterMap, List.mem_finRange, true_and]
            exact ⟨⟨E_Ck_list.getD k 0, hm⟩, by simp only [he_mem, ↓reduceIte]⟩, hJ⟩
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable hadj)
    obtain ⟨ia, hia, ha⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp a.2)
    obtain ⟨ib, hib, hb⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp b.2)
    have ha' : a = ⟨C[ia]'hia, List.mem_toFinset.mpr (List.getElem_mem hia)⟩ := Subtype.ext ha.symm
    have hb' : b = ⟨C[ib]'hib, List.mem_toFinset.mpr (List.getElem_mem hib)⟩ := Subtype.ext hb.symm
    rw [ha', hb']; exact (hto0 ia hia).symm.trans (hto0 ib hib)
  · -- Clause 6: `W` intact original surviving (`vLab ∈ {3, 4}`).
    simp only [Formula.sat_allV, Formula.sat_imp, Formula.sat_or, Formula.Sat, Env.consV, Env.consVS,
      Fin.cons_zero]
    intro u hu huW
    rw [rimQuery_vLab_iff 3 hu, rimQuery_vLab_iff 4 hu]
    exact (rimQuery_vLab_intact_iff hu).mpr ⟨hW_VF huW, hW_lt u huW, hW_intact u huW⟩
  · -- Clause 7: `V_C ⊆ W`.
    exact (Formula.sat_vSubset (ρ := A.toEnv.consVS V_C) (X := 0) (Y := 1) hVC_rng).mpr (by simpa [Env.consVS, Assignment.toEnv] using hC_sub_W)
  · -- Clause 8: `W \ V_C` off `Ω` (`vLab = 3`).
    simp only [Formula.sat_allV, Formula.sat_imp, Formula.Sat, Env.consV, Env.consVS,
      Fin.cons_zero]
    rintro u hu ⟨huW, hunotVC⟩
    rw [rimQuery_vLab_iff 3 hu]
    exact (rimQuery_vLab3_iff hu).mpr ⟨hW_VF huW, hW_lt u huW, hW_intact u huW,
      hW_offΩ u huW (fun hc => hunotVC (List.mem_toFinset.mpr hc))⟩
  · -- Clause 9: `E_H` edges original (`eLab = 0`) with both ends in `W`.
    simp only [Formula.sat_allE, Formula.sat_allV, Formula.sat_imp, Formula.Sat, Env.consE, Env.consV,
      Env.consVS, Fin.cons_zero]
    intro k hk_m hkEH
    obtain ⟨⟨hks, hjm⟩, hends⟩ := hEH_ok k hkEH
    refine ⟨(rimQuery_eLab0_iff hS hk_m).mpr ⟨hks, hjm⟩, fun u _ ⟨_, hinc⟩ => ?_⟩
    rcases hinc with h1 | h2
    · exact h1 ▸ (hends hk_m).1
    · exact h2 ▸ (hends hk_m).2
  · -- Clause 10: `Disjoint E_H E_C`.
    refine (Formula.sat_eDisjoint (ρ := A.toEnv.consVS V_C) (X := 0) (Y := 1) hEH_rng).mpr ?_
    change Disjoint E_Hk E_Ck
    rw [Finset.disjoint_left]; intro k hk1 hk2
    exact Finset.disjoint_left.mp hEH_disj_EC (Finset.mem_image.mpr ⟨k, hk1, rfl⟩)
      (hEC_orig_fin ▸ Finset.mem_image.mpr ⟨k, hk2, rfl⟩)
  · -- Clause 11: every original copy incident to `W \ V_C` lies in `E_H`.
    simp only [Formula.sat_allE, Formula.sat_imp, Formula.Sat, Env.consE, Env.consV, Env.consVS,
      Fin.cons_zero]
    rintro k hk_m hlab0 ⟨u, _, ⟨_, hinc⟩, huW, hunotVC⟩
    obtain ⟨hks, hjm⟩ := (rimQuery_eLab0_iff hS hk_m).mp hlab0
    have hedge : L.graph.edge ⟨k, hk_m⟩ = J.edge ⟨rimQueryEdgeOrig J Ω V_F k, hjm⟩ := by
      have h1 := rimQueryLabelled_edge_orig (J := J) (Ω := Ω) (V_F := V_F) hks
      have h2 := rimAugGraph_edge_orig (J := J) (Ω := Ω) hjm
      have hfin : (⟨rimQueryEdgeOrig J Ω V_F k, rimQueryEdgeOrig_lt hks⟩ : Fin F₀.m) =
          ⟨rimQueryEdgeOrig J Ω V_F k, by rw [rimAugGraph_m]; omega⟩ := Fin.ext rfl
      have hkf : (⟨k, hk_m⟩ : Fin L.graph.m) = ⟨k, by have := hL_m; have : k < surv.length := hks; omega⟩ := Fin.ext rfl
      rw [hkf, h1, hfin, h2]
    rw [hedge] at hinc
    have hj_in_EH : rimQueryEdgeOrig J Ω V_F k ∈ E_Hk.image (rimQueryEdgeOrig J Ω V_F) := by
      apply hOffC_EH ⟨rimQueryEdgeOrig J Ω V_F k, hjm⟩
      rcases hinc with h1 | h2
      · exact Or.inl ⟨h1 ▸ huW, fun hc => hunotVC (List.mem_toFinset.mpr (h1 ▸ hc))⟩
      · exact Or.inr ⟨h2 ▸ huW, fun hc => hunotVC (List.mem_toFinset.mpr (h2 ▸ hc))⟩
    obtain ⟨k', hk'EH, hEq⟩ := Finset.mem_image.mp hj_in_EH
    exact (rimQueryEdgeOrig_inj (hEH_surv k' hk'EH) hks hEq) ▸ hk'EH
  · -- Clause 12: depth ≤ `d`.
    have hmso := (rimQuery_depth_iff hJ_val d W E_Hk C E_Ck_list E_Ck
      (fun v hv => Finset.mem_range.mpr (hW_lt v hv))
      hC_sub_W hC4 hC_nd hECk_len hECk_nd hECk_eq hC_joins_L (fun k hk => (hEH_ok k hk).1)
      (fun k hk => (hEH_ok k hk).2)).mp hdep
    simp only [Formula.sat_allVS, Formula.sat_imp]
    intro A_s hAs_rng hprem
    simp only [Formula.Sat, Formula.sat_top, and_true] at hprem
    obtain ⟨hsub_s, hne_s, ⟨b, _, hbVC, hbnotA⟩, ⟨e₁, he₁m, e₂, he₂m, hne12, he₁EC, he₂EC,
      ⟨u1, _, ⟨_, hu1i⟩, hu1A⟩, ⟨v1, _, ⟨_, hv1i⟩, hv1VC, hv1notA⟩,
      ⟨u2, _, ⟨_, hu2i⟩, hu2A⟩, ⟨v2, _, ⟨_, hv2i⟩, hv2VC, hv2notA⟩, hall_e⟩⟩ := hprem
    have hAs_sub : A_s ⊆ C.toFinset := by
      have := (Formula.sat_vSubset (ρ := (A.toEnv.consVS V_C).consVS A_s) (X := 0) (Y := 1) hAs_rng).mp hsub_s
      simpa [Env.consVS, V_C] using this
    have hAs_ne : A_s.Nonempty := by
      have := (Formula.sat_vNonempty (ρ := (A.toEnv.consVS V_C).consVS A_s) (X := 0) hAs_rng).mp hne_s
      simpa [Env.consVS] using this
    have hBs_ne : (C.toFinset \ A_s).Nonempty := ⟨b, Finset.mem_sdiff.mpr ⟨hbVC, hbnotA⟩⟩
    have hmkJ : ∀ {k : ℕ} (hk : k < L.graph.m) {u v : ℕ}, u ≠ v →
        ((L.graph.edge ⟨k, hk⟩).1 = u ∨ (L.graph.edge ⟨k, hk⟩).2 = u) →
        ((L.graph.edge ⟨k, hk⟩).1 = v ∨ (L.graph.edge ⟨k, hk⟩).2 = v) →
        Joins (L.graph.edge ⟨k, hk⟩) u v := by
      intro k hk u v hne hu hv
      rcases hu with h1 | h1 <;> rcases hv with h2 | h2
      · exact absurd (h1.symm.trans h2) hne
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact absurd (h1.symm.trans h2) hne
    have h2_cross : ∃ e₁ ∈ E_Ck, ∃ e₂ ∈ E_Ck, e₁ ≠ e₂ ∧
        (∃ h : e₁ < L.graph.m, ∃ u ∈ A_s, ∃ v ∈ C.toFinset \ A_s, Joins (L.graph.edge ⟨e₁, h⟩) u v) ∧
        (∃ h : e₂ < L.graph.m, ∃ u ∈ A_s, ∃ v ∈ C.toFinset \ A_s, Joins (L.graph.edge ⟨e₂, h⟩) u v) ∧
        ∀ e₃ ∈ E_Ck, (∃ h : e₃ < L.graph.m, ∃ u ∈ A_s, ∃ v ∈ C.toFinset \ A_s, Joins (L.graph.edge ⟨e₃, h⟩) u v) →
          e₃ = e₁ ∨ e₃ = e₂ := by
      refine ⟨e₁, he₁EC, e₂, he₂EC, hne12,
        ⟨he₁m, u1, hu1A, v1, Finset.mem_sdiff.mpr ⟨hv1VC, hv1notA⟩, hmkJ he₁m (fun h => hv1notA (h ▸ hu1A)) hu1i hv1i⟩,
        ⟨he₂m, u2, hu2A, v2, Finset.mem_sdiff.mpr ⟨hv2VC, hv2notA⟩, hmkJ he₂m (fun h => hv2notA (h ▸ hu2A)) hu2i hv2i⟩, ?_⟩
      rintro e₃ he₃EC ⟨he₃m, u3, hu3A, v3, hv3B, hJ3⟩
      simp only [Formula.sat_allE, Formula.sat_imp, Formula.sat_or, Formula.Sat,
        Formula.sat_top, and_true, Env.consE, Env.consV, Env.consVS, Fin.cons_zero] at hall_e
      exact hall_e e₃ he₃m ⟨he₃EC,
        ⟨u3, Finset.mem_range.mp (hAs_rng hu3A), ⟨he₃m, hJ3.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩, hu3A⟩,
        ⟨v3, Finset.mem_range.mp (hVC_rng (Finset.mem_sdiff.mp hv3B).1),
          ⟨he₃m, hJ3.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩, (Finset.mem_sdiff.mp hv3B).1, (Finset.mem_sdiff.mp hv3B).2⟩⟩
    obtain ⟨s, hs_lt, R, hR_sub_W, hA_inR, hB_outR, hR_closed⟩ := hmso A_s hAs_sub hAs_ne hBs_ne h2_cross
    have hR_rng : R ⊆ Finset.range L.graph.n := Finset.Subset.trans hR_sub_W hW_rng
    rw [sat_exVN]
    refine ⟨s, hs_lt, R, hR_rng, ?_⟩
    simp only [Formula.Sat, Formula.sat_top, and_true]
    refine ⟨(Formula.sat_vSubset (by simpa [Env.consVS, prependV_V] using hR_rng)).mpr
      (by simpa only [Env.consVS, prependV_V, Assignment.toEnv, Fin.cons_zero, fin3_cons] using hR_sub_W), ?_, ?_, ?_⟩
    · simp only [Formula.sat_allV, Formula.sat_imp, Formula.Sat, sat_vNotInBound]
      rintro x _ ⟨hxA, hno⟩
      have hxA' : x ∈ A_s := by simpa only [Env.consV, Env.consVS, prependV_V, Fin.cons_zero, fin1_cons] using hxA
      exact hA_inR x hxA' (fun i => by have := hno i; rw [consV_consVS_prependV_v_bound] at this; exact this)
    · simp only [Formula.sat_allV, Formula.sat_imp, Formula.Sat, sat_vNotInBound]
      rintro x _ ⟨hxC, hxnotA, hno⟩
      have hxC' : x ∈ C.toFinset := by simpa only [Env.consV, Env.consVS, prependV_V, Fin.cons_zero, fin2_cons] using hxC
      have hxnotA' : x ∉ A_s := by simpa only [Env.consV, Env.consVS, prependV_V, Fin.cons_zero, fin1_cons] using hxnotA
      exact hB_outR x hxC' hxnotA' (fun i => by have := hno i; rw [consV_consVS_prependV_v_bound] at this; exact this)
    · simp only [Formula.sat_allV, Formula.sat_imp, Formula.Sat, sat_vNotInBound, Formula.sat_vAdjInE]
      rintro x _ hxR y _ ⟨hyW, hno, hxy⟩
      have hyW' : y ∈ W := by simpa only [Env.consV, Env.consVS, prependV_V, Assignment.toEnv, Fin.cons_zero, fin3_cons] using hyW
      have hxy' : (edgeSubsetGraph L.graph E_Hk).adj.Adj x y := by
        simpa only [Env.consV, Env.consVS, prependV_E, Assignment.toEnv, Fin.cons_zero, fin1_cons] using hxy
      exact hR_closed x hxR y hyW' (fun i => by have := hno i; rw [consV_consV_consVS_prependV_v_bound] at this; exact this) hxy'
  · -- Clause 13: exterior with fresh hub excludes `K_5` and `K_{3,3}` minors.
    let V_ext_hub : Finset ℕ := insert (freshHub J) (V_F \ (W \ C.toFinset))
    let E_ext_hub : Finset ℕ := (Finset.range L.graph.m).filter fun k =>
      (k < surv.length ∧ k ∉ E_Hk) ∨
      (surv.length ≤ k ∧ ∃ h : k < L.graph.m, ∃ c ∈ C.toFinset, (L.graph.edge ⟨k, h⟩).1 = c ∨ (L.graph.edge ⟨k, h⟩).2 = c)
    have hVext_rng : V_ext_hub ⊆ Finset.range L.graph.n := by
      intro x hx; rw [Finset.mem_range, hL_n]
      rcases Finset.mem_insert.mp hx with rfl | h
      · unfold freshHub; omega
      · have hlt : x < (rimAugGraph J Ω).n := Finset.mem_range.mp (hVF (Finset.mem_sdiff.mp h).1)
        rw [rimAugGraph_n] at hlt; omega
    have hEext_rng : E_ext_hub ⊆ Finset.range L.graph.m := Finset.filter_subset _ _
    have hEext_iff : ∀ k (hk : k < L.graph.m), k ∈ E_ext_hub ↔
        (k < surv.length ∧ k ∉ E_Hk) ∨
        (surv.length ≤ k ∧ ∃ c ∈ C.toFinset, (L.graph.edge ⟨k, hk⟩).1 = c ∨ (L.graph.edge ⟨k, hk⟩).2 = c) := by
      intro k hk
      simp only [E_ext_hub, Finset.mem_filter, Finset.mem_range, hk, true_and]
      exact ⟨fun h => h.imp id (fun ⟨hge, _, c, hc, hi⟩ => ⟨hge, c, hc, hi⟩),
             fun h => h.imp id (fun ⟨hge, c, hc, hi⟩ => ⟨hge, trivial, c, hc, hi⟩)⟩
    refine ⟨V_ext_hub, hVext_rng, E_ext_hub, hEext_rng, ?_, ?_, ?_⟩
    · simp only [Formula.sat_allV, Formula.sat_iff, Formula.sat_or, Formula.disj, Formula.Sat,
        Env.consV, Env.consVS, Env.consES, Fin.cons_zero]
      intro x hx
      rw [rimQuery_vLab_iff 6 hx, rimQuery_vLab_iff 1 hx, rimQuery_vLab_iff 2 hx,
          rimQuery_vLab_iff 3 hx, rimQuery_vLab_iff 4 hx, rimQuery_vLab_iff 5 hx]
      constructor
      · intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | h
        · exact Or.inl (rimQuery_vLab6_iff.mpr rfl)
        · obtain ⟨hxVF, hxnotWC⟩ := Finset.mem_sdiff.mp h
          have hsurv := (rimQuery_vLab_surv_iff hVF).mpr hxVF
          refine Or.inr ⟨?_, fun ⟨hxW, hxnotVC⟩ => hxnotWC (Finset.mem_sdiff.mpr ⟨hxW, hxnotVC⟩)⟩
          rcases hsurv with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · rintro (h6' | ⟨hsurv, hnotWC⟩)
        · rw [rimQuery_vLab6_iff.mp h6']; exact Finset.mem_insert_self _ _
        · have hsurv' : rimQueryVLab J Ω V_F x = 1 ∨ rimQueryVLab J Ω V_F x = 2 ∨
              rimQueryVLab J Ω V_F x = 3 ∨ rimQueryVLab J Ω V_F x = 4 ∨ rimQueryVLab J Ω V_F x = 5 := by
            rcases hsurv with h | h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            · exact h.elim
          exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨(rimQuery_vLab_surv_iff hVF).mp hsurv',
            fun h => hnotWC ⟨(Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩⟩)
    · simp only [Formula.sat_allE, Formula.sat_iff, Formula.sat_or, Formula.disj, Formula.Sat,
        Env.consE, Env.consV, Env.consVS, Env.consES, Fin.cons_zero]
      intro k hk_m
      rw [hEext_iff k hk_m]
      have h012 := rimQuery_eLab012_iff hS hk_m; have h3' := rimQuery_eLab3_iff hS hk_m
      constructor
      · rintro (⟨hks, hnot⟩ | ⟨hkge, c, hcC, hcinc⟩)
        · refine Or.inl ⟨?_, hnot⟩
          rcases h012.mpr hks with h0 | h1 | h2
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr ⟨h3'.mpr hkge, c, Finset.mem_range.mp (hVC_rng hcC), hcC, hk_m, hcinc⟩
      · rintro (⟨hl, hnot⟩ | ⟨hl3, c, _, hcC, _, hcinc⟩)
        · have hl' : (∃ h : k < L.eLabel.length, L.eLabel[k]'h = 0) ∨
              (∃ h : k < L.eLabel.length, L.eLabel[k]'h = 1) ∨
              (∃ h : k < L.eLabel.length, L.eLabel[k]'h = 2) := by
            rcases hl with h0 | h1 | h2 | hF
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
            · exact hF.elim
          exact Or.inl ⟨h012.mp hl', hnot⟩
        · exact Or.inr ⟨h3'.mp hl3, c, hcC, hcinc⟩
    · have hres_val : (residualGraph (edgeSubsetGraph L.graph E_ext_hub) V_ext_hub).IsValid :=
        residualGraph_isValid (edgeSubsetGraph_isValid hL_val.1 E_ext_hub) V_ext_hub
      have hext_val : (exteriorWithHub J Ω V_F C W (E_Hk.image (rimQueryEdgeOrig J Ω V_F))).IsValid :=
        exteriorWithHub_isValid hS hC_lt W _
      have hadj_e := rimQuery_ext_adj_eq hS C W E_Hk V_ext_hub E_ext_hub hEH_surv hW_VF hW_lt hC_sub_W rfl hEext_iff
      have hres_pl : (residualGraph (edgeSubsetGraph L.graph E_ext_hub) V_ext_hub).EmbedsIn 2 True :=
        (embedsIn_sphere_iff_of_adj_eq hres_val hext_val rfl hadj_e).mpr hExtPlan
      have ⟨hno5, hno33⟩ := (k5_k33_no_minor_iff_embedsIn_sphere hres_val).mpr hres_pl
      have hK5_noIso : ∀ x < (completeGraph 5).n, ∃ y < (completeGraph 5).n, (completeGraph 5).adj.Adj x y := fun x hx => by
        have hx5 : x < 5 := hx
        by_cases hx0 : x = 0
        · exact ⟨1, by simp [completeGraph], completeGraph_adj_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · exact ⟨0, by simp [completeGraph], completeGraph_adj_iff.mpr ⟨by omega, by omega, by omega⟩⟩
      have hK33_noIso : ∀ x < (completeBipartite 3 3).n, ∃ y < (completeBipartite 3 3).n, (completeBipartite 3 3).adj.Adj x y := fun x hx => by
        have hx6 : x < 6 := hx
        by_cases hx3 : x < 3
        · refine ⟨3, by simp [completeBipartite], by omega, (x, 3), ?_, Or.inl ⟨rfl, rfl⟩⟩
          simp only [completeBipartite, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨x, hx3, 0, by omega, rfl⟩
        · refine ⟨0, by simp [completeBipartite], by omega, (0, x), ?_, Or.inr ⟨rfl, rfl⟩⟩
          simp only [completeBipartite, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨0, by omega, x - 3, by omega, Prod.ext rfl (by omega)⟩
      let ρ_ext := ((A.toEnv.consVS V_C).consVS V_ext_hub).consES E_ext_hub
      have h5' := Formula.sat_hasMinorInE (lv := 7) (le := 4) (L := L) (ρ := ρ_ext) (U := 0) (Y := 0)
        (completeGraph_isValid 5) (fun e he => (completeGraph_isSimple 5).2.1 e he)
        hK5_noIso (by exact hVext_rng)
      have h33' := Formula.sat_hasMinorInE (lv := 7) (le := 4) (L := L) (ρ := ρ_ext) (U := 0) (Y := 0)
        (completeBipartite_isValid 3 3) (fun e he => (completeBipartite_isSimple 3 3).2.1 e he)
        hK33_noIso (by exact hVext_rng)
      simp only [Formula.noK5NoK33InE, Formula.Sat]
      exact ⟨fun h => hno5 (by simpa only [ρ_ext, Env.consVS, Env.consES, Fin.cons_zero] using h5'.mp h),
             fun h => hno33 (by simpa only [ρ_ext, Env.consVS, Env.consES, Fin.cons_zero] using h33'.mp h)⟩

public section

/-- **Exact semantics of `permittedPairFormula d`** (Section 9, Proof of Theorem 9.1): a valid
assignment `A = (W, E_H, E_C)` satisfies `permittedPairFormula d` on `rimQueryLabelled J Ω V_F` if
and only if `E_H, E_C` consist of surviving edge indices of `F = (rimAugGraph J Ω)[V_F]` whose
original copy identifiers form a valid permitted pair `(C, E_C_orig, W, E_H_orig)` in `F`. -/
theorem permittedPairFormula_sat_iff
    {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid)
    {V_F : Finset ℕ} (hVF : V_F ⊆ Finset.range (rimAugGraph J Ω).n)
    (d : ℕ) (A : Mso.Assignment 1 2) :
    (permittedPairFormula d).Satisfies (rimQueryLabelled J Ω V_F) A ↔
      A.Valid (rimQueryLabelled J Ω V_F).graph ∧
      (∀ k ∈ A.eSets 0, k < (survivingRimEdges J Ω V_F).length) ∧
      (∀ k ∈ A.eSets 1, k < (survivingRimEdges J Ω V_F).length) ∧
      ∃ C E_C : List ℕ,
        E_C.toFinset = (A.eSets 1).image (rimQueryEdgeOrig J Ω V_F) ∧
        IsPermittedPair J Ω d V_F C E_C (A.vSets 0) ((A.eSets 0).image (rimQueryEdgeOrig J Ω V_F)) :=
  ⟨permittedPairFormula_sat_mp hS hVF d A, permittedPairFormula_sat_mpr hS hVF d A⟩

end

/-! ## Part 4: Clearing-sequence certification (Theorem 9.1) -/

@[expose] public section

/-- A valid clearing sequence `xs : List ℕ` starting from `V_0 = Finset.range (rimAugGraph J Ω).n`:
at each step, the deleted vertex `x` is the centre of a `SquareGridHit (rimParam d b)` in some
suffix quotient `suffixQuotient (residualGraph F₀ V_cur) U` with `U ⊆ V_cur`. -/
inductive IsClearingSequence (J : Graph) (Ω : List ℕ) (d b : ℕ) : List ℕ → Finset ℕ → Prop where
  | nil : IsClearingSequence J Ω d b [] (Finset.range (rimAugGraph J Ω).n)
  | cons {xs : List ℕ} {V_cur U : Finset ℕ} {x : ℕ} :
      IsClearingSequence J Ω d b xs V_cur →
      U ⊆ V_cur →
      Nonempty (SquareGridHit (rimParam d b)
        (suffixQuotient (residualGraph (rimAugGraph J Ω) V_cur) U) (rimAugGraph J Ω).n x) →
      IsClearingSequence J Ω d b (x :: xs) (V_cur.erase x)

end

public section

/-- **Theorem 9.1 mathematical core (Clearing sweep & final MSO₂ read)** (Section 9):
Under `RimHypotheses J Ω d b`, after ANY clearing sequence reaching residual
vertex set `V_t`:
1. `V_t ⊆ Finset.range (rimAugGraph J Ω).n` and `(rimAugGraph J Ω)[V_t]` remains nonplanar;
2. `V_t` has the exact same permitted pairs as the full augmented graph `F_0 = rimAugGraph J Ω`;
3. `permittedPairFormula d` admits a satisfying assignment on `rimQueryLabelled J Ω V_t`;
4. every empty or connected suffix `U ⊆ V_t` on which the square-grid query misses yields a suffix
   quotient of treewidth at most `planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2)`;
5. every satisfying assignment `A` to `permittedPairFormula d` on `rimQueryLabelled J Ω V_t`
   decodes via `rimQueryEdgeOrig` to a valid permitted pair on original identifiers of `F_0`. -/
theorem theorem_9_1_clearing_sequence
    {J : Graph} {Ω : List ℕ} {d b : ℕ}
    (hH : RimHypotheses J Ω d b)
    {xs : List ℕ} {V_t : Finset ℕ}
    (hseq : IsClearingSequence J Ω d b xs V_t) :
    V_t ⊆ Finset.range (rimAugGraph J Ω).n ∧
    ¬ (residualGraph (rimAugGraph J Ω) V_t).EmbedsIn 2 True ∧
    (∀ (C E_C : List ℕ) (W E_H : Finset ℕ),
      IsPermittedPair J Ω d (Finset.range (rimAugGraph J Ω).n) C E_C W E_H ↔
        IsPermittedPair J Ω d V_t C E_C W E_H) ∧
    (∃ A : Mso.Assignment 1 2, (permittedPairFormula d).Satisfies (rimQueryLabelled J Ω V_t) A) ∧
    (∀ U : Finset ℕ, U ⊆ V_t →
      (U = ∅ ∨ (residualGraph (rimAugGraph J Ω) V_t).IsConnectedSet (U : Set ℕ)) →
      (¬ ∃ x : ℕ, Nonempty (SquareGridHit (rimParam d b)
        (suffixQuotient (residualGraph (rimAugGraph J Ω) V_t) U) (rimAugGraph J Ω).n x)) →
      ∃ D : TreeDecomp,
        D.IsTreeDecomposition (suffixQuotient (residualGraph (rimAugGraph J Ω) V_t) U) ∧
        D.WidthAtMost (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2))) ∧
    (∀ A : Mso.Assignment 1 2,
      (permittedPairFormula d).Satisfies (rimQueryLabelled J Ω V_t) A →
      ∃ C E_C : List ℕ,
        E_C.toFinset = (A.eSets 1).image (rimQueryEdgeOrig J Ω V_t) ∧
        IsPermittedPair J Ω d (Finset.range (rimAugGraph J Ω).n) C E_C
          (A.vSets 0) ((A.eSets 0).image (rimQueryEdgeOrig J Ω V_t))) := by
  classical
  -- First prove (1) and (2) by induction on `hseq` via Lemma 9.4!
  have h12 : V_t ⊆ Finset.range (rimAugGraph J Ω).n ∧
      ¬ (residualGraph (rimAugGraph J Ω) V_t).EmbedsIn 2 True ∧
      (∀ (C E_C : List ℕ) (W E_H : Finset ℕ),
        IsPermittedPair J Ω d (Finset.range (rimAugGraph J Ω).n) C E_C W E_H ↔
          IsPermittedPair J Ω d V_t C E_C W E_H) := by
    induction hseq with
    | nil =>
      refine ⟨Finset.Subset.refl _, ?_, fun _ _ _ _ => Iff.rfl⟩
      have hF0_val := rimAugGraph_isValid hH.1
      have hres_val := residualGraph_isValid hF0_val (Finset.range (rimAugGraph J Ω).n)
      have hadj : ∀ u v, (residualGraph (rimAugGraph J Ω) (Finset.range (rimAugGraph J Ω).n)).adj.Adj u v ↔
          (rimAugGraph J Ω).adj.Adj u v := fun u v => by
        rw [residualGraph_adj_iff]
        refine ⟨fun h => h.2.2, fun h => ?_⟩
        have ⟨_, e, he, hJ⟩ := h
        have hlt := hF0_val e he
        exact ⟨Finset.mem_range.mpr (by rcases hJ with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hlt.1; exact hlt.2),
               Finset.mem_range.mpr (by rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hlt.2; exact hlt.1), h⟩
      intro hpl
      exact hH.2.2.2.1 ((embedsIn_sphere_iff_of_adj_eq hres_val hF0_val rfl hadj).mp hpl)
    | @cons xs V_cur U x _ hU hhit ih =>
      obtain ⟨hVF_cur, hnp_cur, hiff_cur⟩ := ih
      obtain ⟨hit⟩ := hhit
      obtain ⟨_, hnp_next, hiff_step⟩ := lemma_9_4 hH hVF_cur (Finset.Subset.trans hU hVF_cur) hnp_cur hit
      exact ⟨Finset.Subset.trans (Finset.erase_subset x V_cur) hVF_cur, hnp_next,
        fun C E_C W E_H => (hiff_cur C E_C W E_H).trans (hiff_step C E_C W E_H)⟩
  obtain ⟨hVt_sub, hnp_t, hiff_t⟩ := h12
  -- (3) Existence of a permitted pair in `V_t` (Lemma 9.2 + (2)) gives a satisfying MSO₂
  -- assignment!
  obtain ⟨C₀, E_C₀, W₀, E_H₀, hP₀_full⟩ := lemma_9_2_exists hH
  have hP₀ : IsPermittedPair J Ω d V_t C₀ E_C₀ W₀ E_H₀ := (hiff_t C₀ E_C₀ W₀ E_H₀).mp hP₀_full
  have hex_sat : ∃ A : Mso.Assignment 1 2, (permittedPairFormula d).Satisfies (rimQueryLabelled J Ω V_t) A := by
    let F₀ := rimAugGraph J Ω
    let surv := survivingRimEdges J Ω V_t
    let L := rimQueryLabelled J Ω V_t
    have hL_m : L.graph.m = surv.length + J.n := rimQueryLabelled_m J Ω V_t
    -- Pull `E_H₀` and `E_C₀` back to indices `< surv.length`.
    let E_Hk : Finset ℕ := (Finset.range surv.length).filter fun k => rimQueryEdgeOrig J Ω V_t k ∈ E_H₀
    let E_Ck : Finset ℕ := (Finset.range surv.length).filter fun k => rimQueryEdgeOrig J Ω V_t k ∈ E_C₀.toFinset
    let A : Mso.Assignment 1 2 := ⟨fun _ => W₀, fun i => if i.1 = 0 then E_Hk else E_Ck⟩
    refine ⟨A, (permittedPairFormula_sat_iff hH.1 hVt_sub d A).mpr ?_⟩
    have hA_val : A.Valid L.graph := by
      refine ⟨fun i v hv => ?_, fun j k hk => ?_⟩
      · have := hP₀.2.2.2.1 v hv; exact Finset.mem_range.mpr (by change v < J.n + 2; omega)
      · dsimp only [A] at hk; split_ifs at hk
        · have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; exact Finset.mem_range.mpr (by rw [hL_m]; omega)
        · have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; exact Finset.mem_range.mpr (by rw [hL_m]; omega)
    have hEH_im : E_Hk.image (rimQueryEdgeOrig J Ω V_t) = E_H₀ := by
      ext j; simp only [E_Hk, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨k, ⟨_, hmem⟩, rfl⟩; exact hmem
      · intro hj
        obtain ⟨hjm, h1W, h2W⟩ := hP₀.2.2.2.2.2.2.1 j hj
        have hje : F₀.edge ⟨j, by rw [rimAugGraph_m]; omega⟩ = J.edge ⟨j, hjm⟩ := rimAugGraph_edge_orig hjm
        have hsurv : (⟨j, by rw [rimAugGraph_m]; omega⟩ : Fin F₀.m) ∈ surv :=
          (mem_survivingRimEdges_iff J Ω V_t _).mpr (by rw [hje]; exact ⟨hP₀.2.2.1 h1W, hP₀.2.2.1 h2W⟩)
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hsurv
        have horig : rimQueryEdgeOrig J Ω V_t k = j := by rw [rimQueryEdgeOrig_of_lt hk]; exact congrArg Fin.val hkeq
        exact ⟨k, ⟨hk, horig.symm ▸ hj⟩, horig⟩
    have hEC_im : E_Ck.image (rimQueryEdgeOrig J Ω V_t) = E_C₀.toFinset := by
      ext j; simp only [E_Ck, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨k, ⟨_, hmem⟩, rfl⟩; exact hmem
      · intro hj
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hj)
        have hiC : i < C₀.length := by have := hP₀.1.2.2.2.1; omega
        obtain ⟨hF0m, _, hJ⟩ := hP₀.1.2.2.2.2.2 ⟨i, hiC⟩
        have hget : E_C₀.getD i 0 = E_C₀[i]'hi := List.getD_eq_getElem _ _ hi
        have h1VF := (hP₀.1.2.2.1 _ (List.getElem_mem hiC)).1
        have h2VF := (hP₀.1.2.2.1 _ (List.getElem_mem (Nat.mod_lt (i + 1) (by omega)))).1
        have hboth : (F₀.edge ⟨E_C₀[i]'hi, hget ▸ hF0m⟩).1 ∈ V_t ∧ (F₀.edge ⟨E_C₀[i]'hi, hget ▸ hF0m⟩).2 ∈ V_t := by
          have hJ' : Joins (F₀.edge ⟨E_C₀[i]'hi, hget ▸ hF0m⟩) (C₀[i]'hiC) (C₀[(i + 1) % C₀.length]'(Nat.mod_lt _ (by omega))) := by
            have hfin : (⟨E_C₀[i]'hi, hget ▸ hF0m⟩ : Fin F₀.m) = ⟨E_C₀.getD i 0, hF0m⟩ := Fin.ext hget.symm
            rw [hfin]; exact hJ
          rcases hJ' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by rwa [h1], by rwa [h2]⟩
        have hsurv : (⟨E_C₀[i]'hi, hget ▸ hF0m⟩ : Fin F₀.m) ∈ surv := (mem_survivingRimEdges_iff J Ω V_t _).mpr hboth
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hsurv
        have horig : rimQueryEdgeOrig J Ω V_t k = E_C₀[i]'hi := by rw [rimQueryEdgeOrig_of_lt hk]; exact congrArg Fin.val hkeq
        exact ⟨k, ⟨hk, horig.symm ▸ hj⟩, horig⟩
    have hA0 : A.eSets 0 = E_Hk := rfl
    have hA1 : A.eSets 1 = E_Ck := rfl
    refine ⟨hA_val, fun k hk => Finset.mem_range.mp (Finset.mem_filter.mp (hA0 ▸ hk)).1,
      fun k hk => Finset.mem_range.mp (Finset.mem_filter.mp (hA1 ▸ hk)).1, C₀, E_C₀, ?_, ?_⟩
    · rw [hA1]; exact hEC_im.symm
    · rw [hA0, hEH_im]; exact hP₀
  refine ⟨hVt_sub, hnp_t, hiff_t, hex_sat, ?_, ?_⟩
  · -- (4) Bounded width on every miss (Claim 9.E using `hP₀`).
    intro U hU hU_conn hno_hit
    exact claim_9_E hH hVt_sub hU hU_conn hP₀ hno_hit
  · -- (5) Every satisfying assignment on `V_t` decodes to a permitted pair on `F_0`!
    intro A hsat
    obtain ⟨_, _, _, C, E_C, hEC_fin, hP_t⟩ := (permittedPairFormula_sat_iff hH.1 hVt_sub d A).mp hsat
    exact ⟨C, E_C, hEC_fin, (hiff_t C E_C _ _).mpr hP_t⟩

end

/-! ## Part 5: `RimAnswer`, `findRimSpec`, `FindRimContract`, and satisfiability -/

open WordRAM WordRAM.Sep

@[expose] public section

/-- The concrete output returned by `FindRim` (Section 2, "Module contracts";
Theorem 9.1):
* `rim`: vertices of the boundary cycle `C` in cyclic order (`≥ 4` distinct society vertices),
* `rimEdges`: original edge-copy identifiers of `C` in `rimAugGraph J Ω` (`< J.m + Ω.length`),
* `insideVerts`: distinct vertices of the inside subgraph `H` (`W = insideVerts.toFinset`),
* `insideEdges`: distinct original edge-copy identifiers of `H` in `J` (`E_H = insideEdges.toFinset`). -/
structure RimAnswer where
  rim : List ℕ
  rimEdges : List ℕ
  insideVerts : List ℕ
  insideEdges : List ℕ

/-- Word-RAM encoding of a `RimAnswer`: four length-prefixed lists concatenated. -/
def RimAnswer.encode (A : RimAnswer) : List ℕ :=
  encList A.rim ++ encList A.rimEdges ++ encList A.insideVerts ++ encList A.insideEdges

/-- Correctness predicate of `RimAnswer` for `(J, Ω)` at depth bound `d` (Theorem 9.1):
duplicate-free inside vertex/edge lists forming a permitted pair on the full augmented graph
`F_0 = rimAugGraph J Ω`. -/
def RimAnswer.IsValid (J : Graph) (Ω : List ℕ) (d : ℕ) (A : RimAnswer) : Prop :=
  A.insideVerts.Nodup ∧
  A.insideEdges.Nodup ∧
  IsPermittedPair J Ω d (Finset.range (rimAugGraph J Ω).n)
    A.rim A.rimEdges A.insideVerts.toFinset A.insideEdges.toFinset

/-- Word-RAM specification of `FindRim` (Section 2, "Module contracts";
Theorem 9.1) at machine word size `w` with time/space budget
`T : ℕ × ℕ → ℕ → ℕ` (a function of `((d, b), S.size)`). The depth bound `d` and small-boundary
bag-order bound `b` are passed at run time.

* **Arguments:** `[d, b, a, S.encode.length, h]`, where `d` is the depth bound, `b` is the
  small-boundary bag-order bound, `a` holds `S.encode` (preserved read-only), and `h` is the heap
  pointer.
* **Precondition:** `RimHypotheses S.graph S.sites d b`, `a + S.encode.length < 2 ^ w`,
  `h + T (d, b) S.size + r < 2 ^ w`, owning `Assn.list a S.encode`,
  `Assn.free h (T (d, b) S.size + r)`, and `T (d, b) S.size` time credits.
* **Postcondition:** returns the new heap pointer `v ≤ h + T (d, b) S.size`, leaves
  `Assn.list a S.encode` and `Assn.free v r` intact, writes a 2-word header
  `(outPtr, A.encode.length)` at `h, h + 1`, and writes `A.encode` at `outPtr` inside `[h + 2, v)`
  for a `RimAnswer` `A` satisfying `A.IsValid S.graph S.sites d`. -/
def findRimSpec (w : ℕ) (T : ℕ × ℕ → ℕ → ℕ) : Spec (ℕ × ℕ × Society × ℕ) where
  pre := fun (d, b, S, r) args => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [d, b, a, S.encode.length, h] ∧
      RimHypotheses S.graph S.sites d b ∧
      a + S.encode.length < 2 ^ w ∧
      h + T (d, b) S.size + r < 2 ^ w⌝ *
    Assn.list a S.encode * Assn.free h (T (d, b) S.size + r) * $ (T (d, b) S.size : ℤ)
  post := fun (d, b, S, r) args v => ⨆ (a : ℕ) (h : ℕ) (outPtr : ℕ) (A : RimAnswer),
    ⌜args = [d, b, a, S.encode.length, h] ∧
      h + 2 ≤ outPtr ∧ outPtr + A.encode.length ≤ v ∧
      v ≤ h + T (d, b) S.size ∧
      A.IsValid S.graph S.sites d⌝ *
    Assn.list a S.encode *
    (h ↦ outPtr) * (h + 1 ↦ A.encode.length) *
    Assn.block (h + 2) (outPtr - (h + 2)) *
    Assn.list outPtr A.encode *
    Assn.block (outPtr + A.encode.length) (v - (outPtr + A.encode.length)) *
    Assn.free v r

/-- **Module contract of `FindRim`** (Section 2, "Module contracts";
Theorem 9.1).

There are one deterministic `Module String` `m` (independent of `d` and `b`), an `AlmostLinear`
budget `T : ℕ × ℕ → ℕ → ℕ`, a computable threshold `θ : ℕ × ℕ → ℕ`, fixed exponents `e dFits dT : ℕ`,
and an `AlmostLinear` tester time bound `T_f : ℕ × ℕ → ℕ → ℕ` such that:
* for all `d`, `b`, and `N`, the tester time satisfies `T_f (d, b) N ≤ fitsSpace2 dT d b N`;
* whenever `θ (d, b) ≤ N`, `T (d, b) N ≤ (N + 2) ^ e`;
* `entry` meets `findRimSpec w T` and `fitsEntry` meets `thresholdFitsSpec2 w θ dFits T_f` in
  every program placing `m` and at every word size `w`. -/
def FindRimContract : Prop :=
  ∃ (T : ℕ × ℕ → ℕ → ℕ) (θ : ℕ × ℕ → ℕ) (e dFits dT : ℕ) (T_f : ℕ × ℕ → ℕ → ℕ),
    AlmostLinear T ∧ Computable θ ∧ AlmostLinear T_f ∧
    (∀ d b N, T_f (d, b) N ≤ fitsSpace2 dT d b N) ∧
    (∀ d b N, θ (d, b) ≤ N → T (d, b) N ≤ (N + 2) ^ e) ∧
    ∃ (m : Module String) (entry fitsEntry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧ fitsEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (findRimSpec w T) ∧
        Meets w p (idx fitsEntry) (thresholdFitsSpec2 w θ dFits T_f)

end

section Satisfiability

end Satisfiability

public section

end

end MinorDecomp

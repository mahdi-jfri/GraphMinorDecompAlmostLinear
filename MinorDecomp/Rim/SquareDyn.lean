module

public import MinorDecomp.Rim.SquareQuery
public import MinorDecomp.Dyn.Interface
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Semantic bridge from `squareGridQuery` (`Mso.Formula`) to `Dyn.MSO2Formula 1`

This file translates any `MinorDecomp.Mso.Formula 2 1 nv ne nV nE` over simple `(2, 1)`-labelled
graphs into `MinorDecomp.Dyn.MSO2Formula 1` (`msoToDyn`), reserving vertex variable `0` for the
single free vertex of `Dyn.MSO2Formula.HoldsOne` and mapping de Bruijn indices to distinct positive
/ non-shadowing variable names.

Main results:
* `msoToDyn_freeVars`: bounds the four free-variable sets of `msoToDyn φ` by the signature
  `(nv, ne, nV, nE)`.
* `sat_msoToDyn`: exact satisfaction equivalence between `Mso.Formula.Sat` on a simple
  `(2, 1)`-labelled graph `L` and `Dyn.MSO2Formula.Sat` on the corresponding `Dyn.ColoredGraph 1`.
* `squareGridDynFormula p`: one-free-vertex `Dyn.MSO2Formula 1` wrapping `msoToDyn (squareGridQuery p)`.
* `squareGridDynFormula_isOneFreeVertex`: certifies `(squareGridDynFormula p).IsOneFreeVertex`.
* `squareGridDynFormula_holdsOne_iff`: `squareGridDynFormula p` holds at
  vertex `a < G.n` on the `ColoredGraph 1` of a simple quotient `Q = suffixQuotient F U` if and
  only if `Nonempty (SquareGridHit p Q F.n a)`.
-/

@[expose] public section

open MinorDecomp.Mso MinorDecomp.Dyn

namespace MinorDecomp

/-! ## Generic de Bruijn → named-variable translation -/

/-- Translate an `Mso.Formula 2 1 nv ne nV nE` into `Dyn.MSO2Formula 1`.
Quantified vertex variables occupy `{1, …, nv}` (leaving vertex variable `0` free for `HoldsOne`),
edge variables occupy `{0, …, ne - 1}`, vertex-set variables occupy `{0, …, nV - 1}`, and
edge-set variables occupy `{0, …, nE - 1}`. -/
def msoToDyn : {nv ne nV nE : ℕ} → Mso.Formula 2 1 nv ne nV nE → Dyn.MSO2Formula 1
  | nv, _, _, _, .vEq x y => .vEq (nv - x.1) (nv - y.1)
  | _, ne, _, _, .eEq e₁ e₂ => .eEq (ne - 1 - e₁.1) (ne - 1 - e₂.1)
  | nv, ne, _, _, .inc x e => .inc (nv - x.1) (ne - 1 - e.1)
  | nv, _, _, _, .vLab c x =>
      if c.1 = 1 then .col ⟨0, Nat.zero_lt_one⟩ (nv - x.1)
      else .neg (.col ⟨0, Nat.zero_lt_one⟩ (nv - x.1))
  | _, _, _, _, .eLab _ _ => .neg .bot
  | nv, _, nV, _, .vMem x X => .vMem (nv - x.1) (nV - 1 - X.1)
  | _, ne, _, nE, .eMem e Y => .eMem (ne - 1 - e.1) (nE - 1 - Y.1)
  | _, _, _, _, .bot => .bot
  | _, _, _, _, .neg φ => .neg (msoToDyn φ)
  | _, _, _, _, .and φ ψ => .and (msoToDyn φ) (msoToDyn ψ)
  | nv, _, _, _, .exV φ => .existsV (nv + 1) (msoToDyn φ)
  | _, ne, _, _, .exE φ => .existsE ne (msoToDyn φ)
  | _, _, nV, _, .exVS φ => .existsVS nV (msoToDyn φ)
  | _, _, _, nE, .exES φ => .existsES nE (msoToDyn φ)

/-- The one-free-vertex `Dyn.MSO2Formula 1` corresponding to `squareGridQuery p`:
vertex `0` satisfies `∃ X₀, X₀ = {v₀} ∧ msoToDyn (squareGridQuery p)`. -/
def squareGridDynFormula (p : ℕ) : Dyn.MSO2Formula 1 :=
  .existsVS 0
    (.and
      (.and (.vMem 0 0) (.neg (.existsV 1 (.and (.vMem 1 0) (.neg (.vEq 1 0))))))
      (msoToDyn (squareGridQuery p)))

/-- Convert a simple `(2, 1)`-labelled graph into a `Dyn.ColoredGraph 1` whose single colour `0`
marks vertices with label `1`. -/
def coloredGraphOfLabelled (L : Mso.LabelledGraph) (hSimp : L.graph.IsSimple) :
    Dyn.ColoredGraph 1 where
  n := L.graph.n
  edges := (L.graph.edges.map fun e => s(e.1, e.2)).toFinset
  edges_valid := by
    intro ed hed
    rw [List.mem_toFinset, List.mem_map] at hed
    obtain ⟨e, he, rfl⟩ := hed
    refine ⟨?_, ?_⟩
    · rw [Sym2.mk_isDiag_iff]; exact hSimp.2.1 e he
    · intro v hv
      rw [Sym2.mem_iff] at hv
      have hlt := hSimp.1 e he
      rcases hv with rfl | rfl <;> [exact hlt.1; exact hlt.2]
  color := fun _ =>
    (Finset.range L.graph.n).filter fun v => L.vLabel.getD v 0 = 1
  color_valid := fun _ => Finset.filter_subset _ _

end MinorDecomp

end

namespace MinorDecomp

open MinorDecomp.Mso MinorDecomp.Dyn

/-! ## Free-variable bounds -/

public section

theorem msoToDyn_freeVars :
    ∀ {nv ne nV nE : ℕ} (φ : Mso.Formula 2 1 nv ne nV nE),
      let f := (msoToDyn φ).freeVars
      (∀ x ∈ f.1, 1 ≤ x ∧ x ≤ nv) ∧
      (∀ e ∈ f.2.1, e < ne) ∧
      (∀ X ∈ f.2.2.1, X < nV) ∧
      (∀ Y ∈ f.2.2.2, Y < nE)
  | nv, _, _, _, .vEq x y => by
    refine ⟨fun z hz => ?_, fun _ h => by simp [msoToDyn, MSO2Formula.freeVars] at h,
      fun _ h => by simp [msoToDyn, MSO2Formula.freeVars] at h,
      fun _ h => by simp [msoToDyn, MSO2Formula.freeVars] at h⟩
    simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  | _, ne, _, _, .eEq e₁ e₂ => by
    refine ⟨fun _ h => by simp [msoToDyn, MSO2Formula.freeVars] at h, fun z hz => ?_,
      fun _ h => by simp [msoToDyn, MSO2Formula.freeVars] at h,
      fun _ h => by simp [msoToDyn, MSO2Formula.freeVars] at h⟩
    simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  | nv, ne, _, _, .inc x e => by
    refine ⟨fun z hz => ?_, fun z hz => ?_,
      fun _ h => by simp [msoToDyn, MSO2Formula.freeVars] at h,
      fun _ h => by simp [msoToDyn, MSO2Formula.freeVars] at h⟩
    · simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_singleton] at hz; subst hz; omega
    · simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_singleton] at hz; subst hz; omega
  | nv, _, _, _, .vLab c x => by
    dsimp only [msoToDyn]
    split_ifs
    · refine ⟨fun z hz => ?_, fun _ h => by simp [MSO2Formula.freeVars] at h,
        fun _ h => by simp [MSO2Formula.freeVars] at h,
        fun _ h => by simp [MSO2Formula.freeVars] at h⟩
      simp only [MSO2Formula.freeVars, Finset.mem_singleton] at hz; subst hz; omega
    · refine ⟨fun z hz => ?_, fun _ h => by simp [MSO2Formula.freeVars] at h,
        fun _ h => by simp [MSO2Formula.freeVars] at h,
        fun _ h => by simp [MSO2Formula.freeVars] at h⟩
      simp only [MSO2Formula.freeVars, Finset.mem_singleton] at hz; subst hz; omega
  | _, _, _, _, .eLab _ _ => by simp [msoToDyn, MSO2Formula.freeVars]
  | nv, _, nV, _, .vMem x X => by
    refine ⟨fun z hz => ?_, fun _ h => by simp [msoToDyn, MSO2Formula.freeVars] at h,
      fun z hz => ?_, fun _ h => by simp [msoToDyn, MSO2Formula.freeVars] at h⟩
    · simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_singleton] at hz; subst hz; omega
    · simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_singleton] at hz; subst hz; omega
  | _, ne, _, nE, .eMem e Y => by
    refine ⟨fun _ h => by simp [msoToDyn, MSO2Formula.freeVars] at h, fun z hz => ?_,
      fun _ h => by simp [msoToDyn, MSO2Formula.freeVars] at h, fun z hz => ?_⟩
    · simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_singleton] at hz; subst hz; omega
    · simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_singleton] at hz; subst hz; omega
  | _, _, _, _, .bot => by simp [msoToDyn, MSO2Formula.freeVars]
  | _, _, _, _, .neg φ => msoToDyn_freeVars φ
  | _, _, _, _, .and φ ψ => by
    obtain ⟨h1v, h1e, h1V, h1E⟩ := msoToDyn_freeVars φ
    obtain ⟨h2v, h2e, h2V, h2E⟩ := msoToDyn_freeVars ψ
    simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_union]
    exact ⟨fun z hz => hz.elim (h1v z) (h2v z), fun z hz => hz.elim (h1e z) (h2e z),
      fun z hz => hz.elim (h1V z) (h2V z), fun z hz => hz.elim (h1E z) (h2E z)⟩
  | nv, _, _, _, .exV φ => by
    obtain ⟨hv, he, hV, hE⟩ := msoToDyn_freeVars φ
    simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_erase]
    exact ⟨fun z ⟨hne, hz⟩ => by have := hv z hz; omega, he, hV, hE⟩
  | _, ne, _, _, .exE φ => by
    obtain ⟨hv, he, hV, hE⟩ := msoToDyn_freeVars φ
    simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_erase]
    exact ⟨hv, fun z ⟨hne, hz⟩ => by have := he z hz; omega, hV, hE⟩
  | _, _, nV, _, .exVS φ => by
    obtain ⟨hv, he, hV, hE⟩ := msoToDyn_freeVars φ
    simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_erase]
    exact ⟨hv, he, fun z ⟨hne, hz⟩ => by have := hV z hz; omega, hE⟩
  | _, _, _, nE, .exES φ => by
    obtain ⟨hv, he, hV, hE⟩ := msoToDyn_freeVars φ
    simp only [msoToDyn, MSO2Formula.freeVars, Finset.mem_erase]
    exact ⟨hv, he, hV, fun z ⟨hne, hz⟩ => by have := hE z hz; omega⟩

theorem squareGridDynFormula_isOneFreeVertex (p : ℕ) :
    (squareGridDynFormula p).IsOneFreeVertex := by
  obtain ⟨hv, he, hV, hE⟩ := msoToDyn_freeVars (squareGridQuery p)
  have hv0 : (msoToDyn (squareGridQuery p)).freeVars.1 = ∅ := by
    ext x; simp only [Finset.notMem_empty, iff_false]; intro hx; have := hv x hx; omega
  have he0 : (msoToDyn (squareGridQuery p)).freeVars.2.1 = ∅ := by
    ext x; simp only [Finset.notMem_empty, iff_false]; intro hx; have := he x hx; omega
  have hV0 : (msoToDyn (squareGridQuery p)).freeVars.2.2.1 ⊆ {0} := by
    intro x hx; simp only [Finset.mem_singleton]; have := hV x hx; omega
  have hE0 : (msoToDyn (squareGridQuery p)).freeVars.2.2.2 = ∅ := by
    ext x; simp only [Finset.notMem_empty, iff_false]; intro hx; have := hE x hx; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [squareGridDynFormula, MSO2Formula.freeVars, hv0, Finset.union_empty,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert] at hx ⊢
    rcases hx with rfl | ⟨hne, h | h | h⟩ <;> omega
  · simp [squareGridDynFormula, MSO2Formula.freeVars, he0]
  · ext x
    simp only [squareGridDynFormula, MSO2Formula.freeVars, Finset.mem_erase, Finset.mem_union,
      Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨hne, (rfl | h) | hx⟩
    · exact hne rfl
    · simp at h; exact hne h
    · exact hne (Finset.mem_singleton.mp (hV0 hx))
  · simp [squareGridDynFormula, MSO2Formula.freeVars, hE0]

end

/-! ## Semantic equivalence `sat_msoToDyn` -/

private def edgeSym2 (L : Mso.LabelledGraph) (j : ℕ) : Sym2 ℕ :=
  let e := L.graph.edges.getD j (0, 0)
  s(e.1, e.2)

private lemma edgeSym2_inj {L : Mso.LabelledGraph} (hSimp : L.graph.IsSimple)
    {j₁ j₂ : ℕ} (h1 : j₁ < L.graph.m) (h2 : j₂ < L.graph.m)
    (heq : edgeSym2 L j₁ = edgeSym2 L j₂) : j₁ = j₂ := by
  have hnd : (L.graph.edges.map fun e => s(e.1, e.2)).Nodup := hSimp.2.2
  have hlen : (L.graph.edges.map fun e => s(e.1, e.2)).length = L.graph.m := by
    simp [Graph.m]
  have hget : ∀ j (hj : j < L.graph.m),
      (L.graph.edges.map fun e => s(e.1, e.2))[j]'(by rw [hlen]; exact hj) = edgeSym2 L j := by
    intro j hj
    simp only [edgeSym2, List.getElem_map, List.getD_eq_getElem _ _ hj]
    rfl
  have hEq' : (L.graph.edges.map fun e => s(e.1, e.2))[j₁]'(by rw [hlen]; exact h1) =
      (L.graph.edges.map fun e => s(e.1, e.2))[j₂]'(by rw [hlen]; exact h2) := by
    rw [hget j₁ h1, hget j₂ h2, heq]
  exact (List.Nodup.getElem_inj_iff hnd).mp hEq'

private lemma edgeSym2_mem_edges {L : Mso.LabelledGraph} (hSimp : L.graph.IsSimple)
    {j : ℕ} (hj : j < L.graph.m) :
    edgeSym2 L j ∈ (coloredGraphOfLabelled L hSimp).edges := by
  simp only [coloredGraphOfLabelled, edgeSym2, List.mem_toFinset, List.mem_map]
  refine ⟨L.graph.edges[j]'hj, List.getElem_mem hj, ?_⟩
  rw [List.getD_eq_getElem _ _ hj]

private lemma exists_edgeSym2_of_mem {L : Mso.LabelledGraph} (hSimp : L.graph.IsSimple)
    {ed : Sym2 ℕ} (hed : ed ∈ (coloredGraphOfLabelled L hSimp).edges) :
    ∃ j < L.graph.m, edgeSym2 L j = ed := by
  simp only [coloredGraphOfLabelled, List.mem_toFinset, List.mem_map] at hed
  obtain ⟨e, he, rfl⟩ := hed
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  refine ⟨j, hj, ?_⟩
  simp only [edgeSym2, List.getD_eq_getElem _ _ hj]

private lemma mem_edgeSym2_iff {L : Mso.LabelledGraph} {j : ℕ} (hj : j < L.graph.m) (v : ℕ) :
    v ∈ edgeSym2 L j ↔
      (L.graph.edge ⟨j, hj⟩).1 = v ∨ (L.graph.edge ⟨j, hj⟩).2 = v := by
  simp only [edgeSym2, Graph.edge, List.getD_eq_getElem _ _ hj, Sym2.mem_iff, eq_comm]

private def EnvAgree (L : Mso.LabelledGraph) {nv ne nV nE : ℕ}
    (ρ : Mso.Env nv ne nV nE) (env : Dyn.MSO2Formula.Env) : Prop :=
  (∀ x : Fin nv, env.vEnv (nv - x.1) = ρ.v x) ∧
  (∀ e : Fin ne, env.eEnv (ne - 1 - e.1) = edgeSym2 L (ρ.e e)) ∧
  (∀ X : Fin nV, env.vsEnv (nV - 1 - X.1) = ρ.V X) ∧
  (∀ Y : Fin nE, env.esEnv (nE - 1 - Y.1) = (ρ.E Y).image (edgeSym2 L))

private theorem sat_msoToDyn {L : Mso.LabelledGraph} (hSimp : L.graph.IsSimple)
    (hVal : L.IsValid 2 1) :
    ∀ {nv ne nV nE : ℕ} (φ : Mso.Formula 2 1 nv ne nV nE)
      (ρ : Mso.Env nv ne nV nE) (env : Dyn.MSO2Formula.Env),
      ρ.Valid L.graph → EnvAgree L ρ env →
      ((msoToDyn φ).Sat (coloredGraphOfLabelled L hSimp) env ↔ φ.Sat L ρ)
  | nv, _, _, _, .vEq x y, ρ, env, _, hAg => by
    simp only [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat, hAg.1 x, hAg.1 y]
  | _, ne, _, _, .eEq e₁ e₂, ρ, env, hρ, hAg => by
    simp only [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat, hAg.2.1 e₁, hAg.2.1 e₂]
    exact ⟨edgeSym2_inj hSimp (hρ.2.1 e₁) (hρ.2.1 e₂), congrArg (edgeSym2 L)⟩
  | nv, ne, _, _, .inc x e, ρ, env, hρ, hAg => by
    simp only [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat, hAg.1 x, hAg.2.1 e]
    have he : ρ.e e < L.graph.m := hρ.2.1 e
    rw [mem_edgeSym2_iff he]
    exact ⟨fun h => ⟨he, h⟩, fun ⟨_, h⟩ => h⟩
  | nv, _, _, _, .vLab c x, ρ, env, hρ, hAg => by
    have hv : ρ.v x < L.vLabel.length := hVal.2.1.symm ▸ hρ.1 x
    have hvlt : ρ.v x < L.graph.n := hρ.1 x
    have hlab2 : L.vLabel[ρ.v x]'hv < 2 := hVal.2.2.2.1 _ (List.getElem_mem hv)
    have hmem_col : ρ.v x ∈ (coloredGraphOfLabelled L hSimp).color ⟨0, Nat.zero_lt_one⟩ ↔
        L.vLabel[ρ.v x]'hv = 1 := by
      simp only [coloredGraphOfLabelled, Finset.mem_filter, Finset.mem_range, hvlt, true_and,
        List.getD_eq_getElem _ _ hv]
    dsimp only [msoToDyn]
    split_ifs with hc1
    · simp only [MSO2Formula.Sat, Mso.Formula.Sat, hAg.1 x, hmem_col, hc1]
      exact ⟨fun h => ⟨hv, h⟩, fun ⟨_, h⟩ => h⟩
    · have hc0 : c.1 = 0 := by omega
      simp only [MSO2Formula.Sat, Mso.Formula.Sat, hAg.1 x, hmem_col, hc0]
      exact ⟨fun h => ⟨hv, by omega⟩, fun ⟨_, h⟩ => by omega⟩
  | _, _, _, _, .eLab c e, ρ, env, hρ, _ => by
    have he : ρ.e e < L.eLabel.length := hVal.2.2.1.symm ▸ hρ.2.1 e
    have hlab1 : L.eLabel[ρ.e e]'he < 1 := hVal.2.2.2.2 _ (List.getElem_mem he)
    have hc0 : c.1 = 0 := by omega
    simp only [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat, not_false_eq_true, true_iff]
    exact ⟨he, by omega⟩
  | nv, _, nV, _, .vMem x X, ρ, env, _, hAg => by
    simp only [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat, hAg.1 x, hAg.2.2.1 X]
  | _, ne, _, nE, .eMem e Y, ρ, env, hρ, hAg => by
    simp only [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat, hAg.2.1 e, hAg.2.2.2 Y, Finset.mem_image]
    constructor
    · rintro ⟨j, hjY, heq⟩
      have hjlt : j < L.graph.m := Finset.mem_range.mp (hρ.2.2.2 Y hjY)
      have := edgeSym2_inj hSimp hjlt (hρ.2.1 e) heq
      rwa [← this]
    · intro heY; exact ⟨ρ.e e, heY, rfl⟩
  | _, _, _, _, .bot, _, _, _, _ => by simp [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat]
  | _, _, _, _, .neg φ, ρ, env, hρ, hAg => by
    simp only [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat]
    exact not_congr (sat_msoToDyn hSimp hVal φ ρ env hρ hAg)
  | _, _, _, _, .and φ ψ, ρ, env, hρ, hAg => by
    simp only [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat]
    exact and_congr (sat_msoToDyn hSimp hVal φ ρ env hρ hAg)
      (sat_msoToDyn hSimp hVal ψ ρ env hρ hAg)
  | nv, _, _, _, .exV φ, ρ, env, hρ, hAg => by
    simp only [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat]
    refine exists_congr fun u => and_congr_right fun hu => ?_
    have hu' : u < L.graph.n := hu
    refine sat_msoToDyn hSimp hVal φ (ρ.consV u)
      { env with vEnv := Function.update env.vEnv (nv + 1) u } (hρ.consV hu') ?_
    refine ⟨fun x => ?_, hAg.2.1, hAg.2.2.1, hAg.2.2.2⟩
    refine Fin.cases ?_ (fun y => ?_) x
    · simp [Mso.Env.consV]
    · have hsub : nv + 1 - (y.1 + 1) = nv - y.1 := by omega
      simp only [Fin.val_succ, hsub, Mso.Env.consV, Fin.cons_succ]
      rw [Function.update_of_ne (by omega)]
      exact hAg.1 y
  | _, ne, _, _, .exE φ, ρ, env, hρ, hAg => by
    simp only [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat]
    have hAgE : ∀ j (hj : j < L.graph.m),
        EnvAgree L (ρ.consE j)
          { env with eEnv := Function.update env.eEnv ne (edgeSym2 L j) } := by
      intro j _
      refine ⟨hAg.1, fun e => ?_, hAg.2.2.1, hAg.2.2.2⟩
      refine Fin.cases ?_ (fun e' => ?_) e
      · simp [Mso.Env.consE]
      · have hne : ne + 1 - 1 - (e'.1 + 1) ≠ ne := by omega
        have hsub : ne + 1 - 1 - (e'.1 + 1) = ne - 1 - e'.1 := by omega
        simp only [Fin.val_succ, hsub, Mso.Env.consE, Fin.cons_succ]
        rw [Function.update_of_ne (by omega)]
        exact hAg.2.1 e'
    constructor
    · rintro ⟨ed, hed, hsat⟩
      obtain ⟨j, hj, rfl⟩ := exists_edgeSym2_of_mem hSimp hed
      exact ⟨j, hj, (sat_msoToDyn hSimp hVal φ (ρ.consE j) _ (hρ.consE hj) (hAgE j hj)).mp hsat⟩
    · rintro ⟨j, hj, hsat⟩
      exact ⟨edgeSym2 L j, edgeSym2_mem_edges hSimp hj,
        (sat_msoToDyn hSimp hVal φ (ρ.consE j) _ (hρ.consE hj) (hAgE j hj)).mpr hsat⟩
  | _, _, nV, _, .exVS φ, ρ, env, hρ, hAg => by
    simp only [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat]
    refine exists_congr fun S => and_congr_right fun hS => ?_
    have hS' : S ⊆ Finset.range L.graph.n := hS
    refine sat_msoToDyn hSimp hVal φ (ρ.consVS S)
      { env with vsEnv := Function.update env.vsEnv nV S } (hρ.consVS hS') ?_
    refine ⟨hAg.1, hAg.2.1, fun X => ?_, hAg.2.2.2⟩
    refine Fin.cases ?_ (fun X' => ?_) X
    · simp [Mso.Env.consVS]
    · have hsub : nV + 1 - 1 - (X'.1 + 1) = nV - 1 - X'.1 := by omega
      simp only [Fin.val_succ, hsub, Mso.Env.consVS, Fin.cons_succ]
      rw [Function.update_of_ne (by omega)]
      exact hAg.2.2.1 X'
  | _, _, _, nE, .exES φ, ρ, env, hρ, hAg => by
    classical
    simp only [msoToDyn, MSO2Formula.Sat, Mso.Formula.Sat]
    have hAgES : ∀ S (hS : S ⊆ Finset.range L.graph.m),
        EnvAgree L (ρ.consES S)
          { env with esEnv := Function.update env.esEnv nE (S.image (edgeSym2 L)) } := by
      intro S _
      refine ⟨hAg.1, hAg.2.1, hAg.2.2.1, fun Y => ?_⟩
      refine Fin.cases ?_ (fun Y' => ?_) Y
      · simp [Mso.Env.consES]
      · have hsub : nE + 1 - 1 - (Y'.1 + 1) = nE - 1 - Y'.1 := by omega
        simp only [Fin.val_succ, hsub, Mso.Env.consES, Fin.cons_succ]
        rw [Function.update_of_ne (by omega)]
        exact hAg.2.2.2 Y'
    constructor
    · rintro ⟨E, hE, hsat⟩
      let S : Finset ℕ := (Finset.range L.graph.m).filter fun j => edgeSym2 L j ∈ E
      have hS_sub : S ⊆ Finset.range L.graph.m := Finset.filter_subset _ _
      have hS_img : S.image (edgeSym2 L) = E := by
        ext ed
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨j, ⟨_, hjE⟩, rfl⟩; exact hjE
        · intro hed
          obtain ⟨j, hj, rfl⟩ := exists_edgeSym2_of_mem hSimp (hE hed)
          exact ⟨j, ⟨hj, hed⟩, rfl⟩
      rw [← hS_img] at hsat
      exact ⟨S, hS_sub, (sat_msoToDyn hSimp hVal φ (ρ.consES S) _ (hρ.consES hS_sub)
        (hAgES S hS_sub)).mp hsat⟩
    · rintro ⟨S, hS, hsat⟩
      have hE_sub : S.image (edgeSym2 L) ⊆ (coloredGraphOfLabelled L hSimp).edges := by
        intro ed hed
        obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hed
        exact edgeSym2_mem_edges hSimp (Finset.mem_range.mp (hS hjS))
      exact ⟨S.image (edgeSym2 L), hE_sub,
        (sat_msoToDyn hSimp hVal φ (ρ.consES S) _ (hρ.consES hS) (hAgES S hS)).mpr hsat⟩

public section

/-- Two `ColoredGraph 1` graphs with identical `n`, `edges`, and `color 0` satisfy the exact same
`Dyn.MSO2Formula 1` formulas. -/
theorem coloredGraph_ext_one {G₁ G₂ : Dyn.ColoredGraph 1}
    (hn : G₁.n = G₂.n) (hedges : G₁.edges = G₂.edges)
    (hcol : G₁.color ⟨0, Nat.zero_lt_one⟩ = G₂.color ⟨0, Nat.zero_lt_one⟩) : G₁ = G₂ := by
  cases G₁; cases G₂
  simp only at hn hedges hcol
  subst hn; subst hedges
  congr 1
  funext c
  have hc : c = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
  rw [hc, hcol]

/-- **Exact semantics of `squareGridDynFormula p`** on any `Dyn.ColoredGraph 1` realizing the
simple quotient `Q = suffixQuotient F U` with unique colour-`0` vertex `y = F.n`:
`(squareGridDynFormula p).HoldsOne G a` holds for `a < G.n` if and only
if `Nonempty (SquareGridHit p Q F.n a)`. -/
theorem squareGridDynFormula_holdsOne_iff (p : ℕ)
    {F : Graph} {U : Finset ℕ} {G : Dyn.ColoredGraph 1}
    (hn : G.n = (suffixQuotient F U).n)
    (hadj : G.adj = (suffixQuotient F U).adj)
    (hcol : G.color ⟨0, Nat.zero_lt_one⟩ = {F.n})
    {a : ℕ} (ha : a < G.n) :
    (squareGridDynFormula p).HoldsOne G a ↔
      Nonempty (SquareGridHit p (suffixQuotient F U) F.n a) := by
  let L := suffixQuotientLabelled F U
  have hSimp : L.graph.IsSimple := suffixQuotient_isSimple F U
  have hVal : L.IsValid 2 1 := suffixQuotientLabelled_isValid F U
  have hG_eq : G = coloredGraphOfLabelled L hSimp := by
    apply coloredGraph_ext_one hn
    · ext ed
      induction ed using Sym2.ind with | _ u v =>
      constructor
      · intro hed
        have ⟨hnd, hlt⟩ := G.edges_valid s(u, v) hed
        have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hGadj : G.adj.Adj u v := ⟨hne, hed⟩
        rw [hadj] at hGadj
        obtain ⟨_, e, he, hJ⟩ := hGadj
        simp only [coloredGraphOfLabelled, L, suffixQuotientLabelled, List.mem_toFinset, List.mem_map]
        refine ⟨e, he, ?_⟩
        rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      · intro hed
        simp only [coloredGraphOfLabelled, L, suffixQuotientLabelled, List.mem_toFinset, List.mem_map] at hed
        obtain ⟨e, he, heq⟩ := hed
        have hne_e : e.1 ≠ e.2 := hSimp.2.1 e he
        have hQadj : (suffixQuotient F U).adj.Adj e.1 e.2 := ⟨hne_e, e, he, Or.inl ⟨rfl, rfl⟩⟩
        rw [← hadj] at hQadj
        exact heq ▸ hQadj.2
    · rw [hcol]
      ext v
      simp only [Finset.mem_singleton, coloredGraphOfLabelled, Finset.mem_filter, Finset.mem_range]
      have hlenL : L.vLabel.length = L.graph.n := hVal.2.1
      have hGn : L.graph.n = F.n + 1 := rfl
      constructor
      · rintro rfl
        have hvlt : F.n < L.vLabel.length := by omega
        refine ⟨by omega, ?_⟩
        rw [List.getD_eq_getElem _ _ hvlt]
        exact (suffixQuotientLabelled_vLab_one_iff F U hvlt).mpr rfl
      · rintro ⟨hv, hget⟩
        have hvlt : v < L.vLabel.length := by omega
        rw [List.getD_eq_getElem _ _ hvlt] at hget
        exact (suffixQuotientLabelled_vLab_one_iff F U hvlt).mp hget
  rw [hG_eq]
  have haL : a < L.graph.n := hn ▸ ha
  have hy : ∀ v (hv : v < L.vLabel.length), L.vLabel[v]'hv = 1 ↔ v = F.n :=
    fun v hv => suffixQuotientLabelled_vLab_one_iff F U hv
  simp only [MSO2Formula.HoldsOne, squareGridDynFormula, MSO2Formula.Sat, Function.update_self]
  constructor
  · rintro ⟨S, hS_sub, ⟨haS, huniq⟩, hsat⟩
    have hS_eq : S = {a} := by
      ext v; simp only [Finset.mem_singleton]
      constructor
      · intro hvS
        by_contra hne
        have hvlt : v < L.graph.n := Finset.mem_range.mp (hS_sub hvS)
        exact huniq ⟨v, hvlt, by simpa using hvS, by simpa using hne⟩
      · rintro rfl; exact haS
    let A : Mso.Assignment 1 0 := ⟨fun _ => S, Fin.elim0⟩
    have hA_val : A.Valid L.graph := ⟨fun _ => hS_sub, fun j => Fin.elim0 j⟩
    have hAg : EnvAgree L A.toEnv
        { vEnv := fun _ => a, eEnv := fun _ => s(0, 0),
          vsEnv := Function.update (fun _ => ∅) 0 S, esEnv := fun _ => ∅ } := by
      refine ⟨fun x => Fin.elim0 x, fun e => Fin.elim0 e, fun X => ?_, fun Y => Fin.elim0 Y⟩
      simp [A, Mso.Assignment.toEnv]
    have hmso : (squareGridQuery p).Satisfies L A :=
      ⟨hA_val, (sat_msoToDyn hSimp hVal (squareGridQuery p) A.toEnv _ hA_val.toEnv hAg).mp hsat⟩
    obtain ⟨x, _, hAx, hhit⟩ := (squareGridQuery_sat_iff p hSimp hVal hy A).mp hmso
    have hxa : x = a := by
      have : ({a} : Finset ℕ) = {x} := hS_eq.symm.trans hAx
      exact (Finset.singleton_injective this).symm
    exact hxa ▸ hhit
  · intro hhit
    let A : Mso.Assignment 1 0 := ⟨fun _ => {a}, Fin.elim0⟩
    have hmso : (squareGridQuery p).Satisfies L A :=
      (squareGridQuery_sat_iff p hSimp hVal hy A).mpr ⟨a, haL, rfl, hhit⟩
    have hS_sub : ({a} : Finset ℕ) ⊆ Finset.range (coloredGraphOfLabelled L hSimp).n := by
      intro v hv; rw [Finset.mem_singleton.mp hv]; exact Finset.mem_range.mpr haL
    refine ⟨{a}, hS_sub, ⟨Finset.mem_singleton_self a, ?_⟩, ?_⟩
    · rintro ⟨u, _, hu1, hu2⟩
      simp only [Finset.mem_singleton] at hu1
      simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at hu2
      exact hu2 hu1
    · have hAg : EnvAgree L A.toEnv
          { vEnv := fun _ => a, eEnv := fun _ => s(0, 0),
            vsEnv := Function.update (fun _ => ∅) 0 {a}, esEnv := fun _ => ∅ } := by
        refine ⟨fun x => Fin.elim0 x, fun e => Fin.elim0 e, fun X => ?_, fun Y => Fin.elim0 Y⟩
        simp [A, Mso.Assignment.toEnv]
      exact (sat_msoToDyn hSimp hVal (squareGridQuery p) A.toEnv _ hmso.1.toEnv hAg).mpr hmso.2

end

end MinorDecomp


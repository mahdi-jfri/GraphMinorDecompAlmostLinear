/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.FolioApexFormulaDefs
public import MinorDecomp.Folio.DiskFlpszBridge
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Semantics of Apex-or-Folio MSO₂ Combinators (`FolioApexFormulaSat`)

This file proves the exact satisfaction equivalences for every `FolioApexMso` combinator defined in
`MinorDecomp/Folio/FolioApexFormulaDefs.lean`:

1. **Boolean & quantifier combinators** (`sat_orForm`, `sat_impForm`, `sat_iffForm`, `sat_conj`,
   `sat_disj`, `sat_allV`, `sat_exVRange`, `sat_exVSRange`, `sat_exESRange`, `sat_adj`,
   `sat_vAvoidsColors`, `sat_vsAvoidsColors`, `sat_vNonemptyAt`, `sat_vSubsetAt`,
   `sat_vDisjointAt`, `sat_vAdjSetAt`, `sat_vConnectedAt`).
2. **Exact simple-path characterization (`sat_simplePathForm`):**
   `(P, E)` satisfies `simplePathForm` between `u` and `v` iff `u ≠ v` and there is a simple walk
   `w : C.adj.Walk u v` with `w.support.toFinset = P` and `w.edges.toFinset = E`.
3. **Public torso, cross-freeness, and 4-linked public bags:**
   - `sat_torsoAdjForm`, `sat_torsoConnForm`, `sat_torsoJoinForm`: exact equivalence with
     `setTorso W.compassSociety.graph Z`;
   - `sat_noCrossForm`: exact equivalence with `¬ W.HasCrossInCompass` (hence `W.IsFlat` via
     `Wall.isFlat_iff_no_cross`);
   - `sat_linkedBag4Form`: exact equivalence with
     `IsLinkedBag W.compassSociety.graph W.cornerList.toFinset Z 4`.
4. **Workspace disks and extended disk vertices:**
   - `sat_vInDiskForm` and `sat_vInDiskExtForm`: exact equivalence with `W_ws.diskVerts ℓ` and
     `I.diskExtVerts W_ws ℓ`.
-/

namespace MinorDecomp

open Dyn

namespace FolioApexMso

public section

/-! ## Section 1: Basic connectives, quantifiers, and set combinators -/

theorem sat_orForm {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {φ ψ : MSO2Formula numColors} :
    (orForm φ ψ).Sat C env ↔ φ.Sat C env ∨ ψ.Sat C env := by
  simp [orForm, MSO2Formula.Sat]; tauto

theorem sat_impForm {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {φ ψ : MSO2Formula numColors} :
    (impForm φ ψ).Sat C env ↔ (φ.Sat C env → ψ.Sat C env) := by
  simp [impForm, MSO2Formula.Sat]

theorem sat_iffForm {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {φ ψ : MSO2Formula numColors} :
    (iffForm φ ψ).Sat C env ↔ (φ.Sat C env ↔ ψ.Sat C env) := by
  simp [iffForm, sat_impForm, MSO2Formula.Sat]; tauto

theorem sat_conj' {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    (fs : List (MSO2Formula numColors)) :
    (conj fs).Sat C env ↔ ∀ φ ∈ fs, φ.Sat C env := by
  induction fs with
  | nil => simp [conj, MSO2Formula.Sat]
  | cons φ tl ih => simp [conj, MSO2Formula.Sat, ih]

theorem sat_disj {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    (fs : List (MSO2Formula numColors)) :
    (disj fs).Sat C env ↔ ∃ φ ∈ fs, φ.Sat C env := by
  induction fs with
  | nil => simp [disj, MSO2Formula.Sat]
  | cons φ tl ih => simp [disj, sat_orForm, ih]

theorem sat_allV {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {v : ℕ} {φ : MSO2Formula numColors} :
    (allV v φ).Sat C env ↔ ∀ x < C.n, φ.Sat C { env with vEnv := Function.update env.vEnv v x } := by
  simp [allV, MSO2Formula.Sat]

theorem sat_adj' {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env} {x y : ℕ} :
    (adj x y).Sat C env ↔ C.adj.Adj (env.vEnv x) (env.vEnv y) := by
  simp only [adj, MSO2Formula.Sat, Function.update_self, ColoredGraph.adj]
  constructor
  · rintro ⟨hne, e, he, hx, hy⟩
    refine ⟨hne, ?_⟩
    have hEq : e = s(env.vEnv x, env.vEnv y) := by
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with hy | hy
        · exact absurd hy.symm hne
        · rw [hy]
        · rw [hy, Sym2.eq_swap]
        · exact absurd hy.symm hne
    exact hEq ▸ he
  · rintro ⟨hne, he⟩
    exact ⟨hne, s(env.vEnv x, env.vEnv y), he, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩

theorem sat_exVRange {numColors : ℕ} {C : ColoredGraph numColors} {base : ℕ} :
    ∀ (k : ℕ) (env : MSO2Formula.Env) (φ : MSO2Formula numColors),
      (exVRange base k φ).Sat C env ↔
        ∃ f : Fin k → ℕ, (∀ i, f i < C.n) ∧
          φ.Sat C { env with vEnv := fun v =>
            if h : base ≤ v ∧ v < base + k then f ⟨v - base, by wr_omega⟩ else env.vEnv v }
  | 0, env, φ => by
    simp only [exVRange]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      convert h using 2; funext v; simp
    · rintro ⟨_, _, h⟩
      convert h using 2; funext v; simp
  | k + 1, env, φ => by
    simp only [exVRange, MSO2Formula.Sat, sat_exVRange (base := base + 1) k]
    constructor
    · rintro ⟨a, ha, f, hf, hsat⟩
      let g : Fin (k + 1) → ℕ := fun i =>
        if h : i.1 = 0 then a else f ⟨i.1 - 1, by wr_omega⟩
      refine ⟨g, fun i => by dsimp only [g]; split_ifs; exact ha; exact hf _, ?_⟩
      convert hsat using 2
      funext v
      by_cases hv : v = base
      · subst hv; simp [g]
      · by_cases hr : base + 1 ≤ v ∧ v < base + 1 + k
        · split_ifs <;> first | (dsimp only [g]; split_ifs <;> first | wr_omega | exact congrArg f (Fin.ext (by dsimp; wr_omega))) | wr_omega
        · split_ifs <;> first | exact (Function.update_of_ne hv _ _).symm | wr_omega
    · rintro ⟨g, hg, hsat⟩
      refine ⟨g ⟨0, Nat.zero_lt_succ k⟩, hg _, fun i => g ⟨i.1 + 1, by wr_omega⟩, fun i => hg _, ?_⟩
      convert hsat using 2
      funext v
      by_cases hv : v = base
      · subst hv; simp
      · by_cases hr : base + 1 ≤ v ∧ v < base + 1 + k
        · split_ifs <;> first | exact congrArg g (Fin.ext (by dsimp; wr_omega)) | wr_omega
        · split_ifs <;> first | exact Function.update_of_ne hv _ _ | wr_omega

theorem sat_exVSRange' {numColors : ℕ} {C : ColoredGraph numColors} {base : ℕ} :
    ∀ (k : ℕ) (env : MSO2Formula.Env) (φ : MSO2Formula numColors),
      (exVSRange base k φ).Sat C env ↔
        ∃ f : Fin k → Finset ℕ, (∀ i, f i ⊆ Finset.range C.n) ∧
          φ.Sat C { env with vsEnv := fun v =>
            if h : base ≤ v ∧ v < base + k then f ⟨v - base, by wr_omega⟩ else env.vsEnv v }
  | 0, env, φ => by
    simp only [exVSRange]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      convert h using 2; funext v; simp
    · rintro ⟨_, _, h⟩
      convert h using 2; funext v; simp
  | k + 1, env, φ => by
    simp only [exVSRange, MSO2Formula.Sat, sat_exVSRange' (base := base + 1) k]
    constructor
    · rintro ⟨S, hS, f, hf, hsat⟩
      let g : Fin (k + 1) → Finset ℕ := fun i =>
        if h : i.1 = 0 then S else f ⟨i.1 - 1, by wr_omega⟩
      refine ⟨g, fun i => by dsimp only [g]; split_ifs; exact hS; exact hf _, ?_⟩
      convert hsat using 2
      funext v
      by_cases hv : v = base
      · subst hv; simp [g]
      · by_cases hr : base + 1 ≤ v ∧ v < base + 1 + k
        · split_ifs <;> first | (dsimp only [g]; split_ifs <;> first | wr_omega | exact congrArg f (Fin.ext (by dsimp; wr_omega))) | wr_omega
        · split_ifs <;> first | exact (Function.update_of_ne hv _ _).symm | wr_omega
    · rintro ⟨g, hg, hsat⟩
      refine ⟨g ⟨0, Nat.zero_lt_succ k⟩, hg _, fun i => g ⟨i.1 + 1, by wr_omega⟩, fun i => hg _, ?_⟩
      convert hsat using 2
      funext v
      by_cases hv : v = base
      · subst hv; simp
      · by_cases hr : base + 1 ≤ v ∧ v < base + 1 + k
        · split_ifs <;> first | exact congrArg g (Fin.ext (by dsimp; wr_omega)) | wr_omega
        · split_ifs <;> first | exact Function.update_of_ne hv _ _ | wr_omega

theorem sat_exESRange {numColors : ℕ} {C : ColoredGraph numColors} {base : ℕ} :
    ∀ (k : ℕ) (env : MSO2Formula.Env) (φ : MSO2Formula numColors),
      (exESRange base k φ).Sat C env ↔
        ∃ f : Fin k → Finset (Sym2 ℕ), (∀ i, f i ⊆ C.edges) ∧
          φ.Sat C { env with esEnv := fun v =>
            if h : base ≤ v ∧ v < base + k then f ⟨v - base, by wr_omega⟩ else env.esEnv v }
  | 0, env, φ => by
    simp only [exESRange]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      convert h using 2; funext v; simp
    · rintro ⟨_, _, h⟩
      convert h using 2; funext v; simp
  | k + 1, env, φ => by
    simp only [exESRange, MSO2Formula.Sat, sat_exESRange (base := base + 1) k]
    constructor
    · rintro ⟨S, hS, f, hf, hsat⟩
      let g : Fin (k + 1) → Finset (Sym2 ℕ) := fun i =>
        if h : i.1 = 0 then S else f ⟨i.1 - 1, by wr_omega⟩
      refine ⟨g, fun i => by dsimp only [g]; split_ifs; exact hS; exact hf _, ?_⟩
      convert hsat using 2
      funext v
      by_cases hv : v = base
      · subst hv; simp [g]
      · by_cases hr : base + 1 ≤ v ∧ v < base + 1 + k
        · split_ifs <;> first | (dsimp only [g]; split_ifs <;> first | wr_omega | exact congrArg f (Fin.ext (by dsimp; wr_omega))) | wr_omega
        · split_ifs <;> first | exact (Function.update_of_ne hv _ _).symm | wr_omega
    · rintro ⟨g, hg, hsat⟩
      refine ⟨g ⟨0, Nat.zero_lt_succ k⟩, hg _, fun i => g ⟨i.1 + 1, by wr_omega⟩, fun i => hg _, ?_⟩
      convert hsat using 2
      funext v
      by_cases hv : v = base
      · subst hv; simp
      · by_cases hr : base + 1 ≤ v ∧ v < base + 1 + k
        · split_ifs <;> first | exact congrArg g (Fin.ext (by dsimp; wr_omega)) | wr_omega
        · split_ifs <;> first | exact Function.update_of_ne hv _ _ | wr_omega

theorem sat_vAvoidsColors {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {k : ℕ} {hk : k ≤ numColors} {v : ℕ} :
    (vAvoidsColors k hk v).Sat C env ↔
      ∀ c : Fin k, env.vEnv v ∉ C.color ⟨c.1, lt_of_lt_of_le c.2 hk⟩ := by
  simp only [vAvoidsColors, sat_conj', List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h c; exact h _ ⟨c, rfl⟩
  · rintro h _ ⟨c, rfl⟩; exact h c

theorem sat_vsAvoidsColors {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {vt k : ℕ} {hk : k ≤ numColors} {X : ℕ} (hX : env.vsEnv X ⊆ Finset.range C.n) :
    (vsAvoidsColors vt k hk X).Sat C env ↔
      ∀ x ∈ env.vsEnv X, ∀ c : Fin k, x ∉ C.color ⟨c.1, lt_of_lt_of_le c.2 hk⟩ := by
  simp only [vsAvoidsColors, sat_allV, sat_impForm, sat_vAvoidsColors, MSO2Formula.Sat, Function.update_self]
  exact ⟨fun h x hx => h x (Finset.mem_range.mp (hX hx)) hx, fun h x _ hx => h x hx⟩

theorem sat_vNonemptyAt {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {vt X : ℕ} (hX : env.vsEnv X ⊆ Finset.range C.n) :
    (vNonemptyAt vt X).Sat C env ↔ (env.vsEnv X).Nonempty := by
  simp only [vNonemptyAt, MSO2Formula.Sat, Function.update_self]
  exact ⟨fun ⟨v, _, hv⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ⟨v, Finset.mem_range.mp (hX hv), hv⟩⟩

theorem sat_vSubsetAt {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {vt X Y : ℕ} (hX : env.vsEnv X ⊆ Finset.range C.n) :
    (vSubsetAt vt X Y).Sat C env ↔ env.vsEnv X ⊆ env.vsEnv Y := by
  simp only [vSubsetAt, sat_allV, sat_impForm, MSO2Formula.Sat, Function.update_self]
  exact ⟨fun h x hx => h x (Finset.mem_range.mp (hX hx)) hx, fun h x _ hx => h hx⟩

theorem sat_vDisjointAt {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {vt X Y : ℕ} (hX : env.vsEnv X ⊆ Finset.range C.n) :
    (vDisjointAt vt X Y).Sat C env ↔ Disjoint (env.vsEnv X) (env.vsEnv Y) := by
  simp only [vDisjointAt, MSO2Formula.Sat, Function.update_self, not_exists, not_and, Finset.disjoint_left]
  exact ⟨fun h x hx => h x (Finset.mem_range.mp (hX hx)) hx, fun h x _ hx => h hx⟩

theorem sat_vAdjSetAt {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {vt u S : ℕ} (hne : vt ≠ u) (hS : env.vsEnv S ⊆ Finset.range C.n) :
    (vAdjSetAt vt u S).Sat C env ↔ ∃ w ∈ env.vsEnv S, C.adj.Adj (env.vEnv u) w := by
  simp only [vAdjSetAt, MSO2Formula.Sat, sat_adj', Function.update_self, Function.update_of_ne hne.symm]
  exact ⟨fun ⟨w, _, hw, ha⟩ => ⟨w, hw, ha⟩, fun ⟨w, hw, ha⟩ => ⟨w, Finset.mem_range.mp (hS hw), hw, ha⟩⟩

theorem sat_vConnectedAt {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {vt₁ vt₂ vst X : ℕ} (h12 : vt₁ ≠ vt₂) (hSX : vst ≠ X) (hX : env.vsEnv X ⊆ Finset.range C.n) :
    (vConnectedAt vt₁ vt₂ vst X).Sat C env ↔ (C.adj.induce (env.vsEnv X : Set ℕ)).Connected := by
  classical
  have hmem_upd : ∀ (T : Finset ℕ), Function.update env.vsEnv vst T X = env.vsEnv X := fun _ =>
    Function.update_of_ne hSX.symm _ _
  simp only [vConnectedAt, MSO2Formula.Sat, sat_vNonemptyAt hX]
  constructor
  · rintro ⟨⟨v₀, hv₀⟩, hcut⟩
    refine { nonempty := ⟨⟨v₀, hv₀⟩⟩, preconnected := fun a b => ?_ }
    by_contra hnr
    let T : Finset ℕ := (env.vsEnv X).filter fun w =>
      ∃ hw : w ∈ env.vsEnv X, (C.adj.induce (env.vsEnv X : Set ℕ)).Reachable a ⟨w, hw⟩
    have hTX : T ⊆ env.vsEnv X := Finset.filter_subset _ _
    have hTsub : T ⊆ Finset.range C.n := hTX.trans hX
    have hT_mem : ∀ w, w ∈ T ↔ ∃ hw : w ∈ env.vsEnv X, (C.adj.induce (env.vsEnv X : Set ℕ)).Reachable a ⟨w, hw⟩ := fun w => by
      simp [T]
    have haT : a.1 ∈ T := (hT_mem a.1).mpr ⟨a.2, SimpleGraph.Reachable.refl a⟩
    have hbNotT : b.1 ∉ T := fun hbT => hnr ((hT_mem b.1).mp hbT).2
    refine hcut ⟨T, hTsub, ?_, ?_, ?_, ?_⟩
    · rw [sat_vSubsetAt (by simp [hTsub])]; simp only [Function.update_self, hmem_upd]; exact hTX
    · rw [sat_vNonemptyAt (by simp [hTsub])]; simp only [Function.update_self]; exact ⟨a.1, haT⟩
    · exact ⟨b.1, Finset.mem_range.mp (hX b.2), by simp [hmem_upd, hbNotT]⟩
    · rintro ⟨u, _, v, _, huT, hvX, hvNotT, hadj⟩
      simp only [Function.update_self, hmem_upd, sat_adj', Function.update_of_ne h12] at huT hvX hvNotT hadj
      obtain ⟨huX, hreach⟩ := (hT_mem u).mp huT
      exact hvNotT ((hT_mem v).mpr ⟨hvX, hreach.trans (show (C.adj.induce (env.vsEnv X : Set ℕ)).Adj ⟨u, huX⟩ ⟨v, hvX⟩ from hadj).reachable⟩)
  · intro hconn
    obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty
    refine ⟨⟨v₀, hv₀⟩, ?_⟩
    rintro ⟨T, hTsub, hsub, hne, ⟨b, _, hbX, hbNotT⟩, hnoEdge⟩
    rw [sat_vSubsetAt (by simp [hTsub])] at hsub; simp only [Function.update_self, hmem_upd] at hsub
    rw [sat_vNonemptyAt (by simp [hTsub])] at hne; simp only [Function.update_self] at hne
    simp only [Function.update_self, hmem_upd] at hbX hbNotT
    obtain ⟨a, haT⟩ := hne
    obtain ⟨w⟩ := hconn.preconnected ⟨a, hsub haT⟩ ⟨b, hbX⟩
    have hex : ∀ {x y : (env.vsEnv X : Set ℕ)} (p : (C.adj.induce (env.vsEnv X : Set ℕ)).Walk x y),
        x.1 ∈ T → y.1 ∉ T → ∃ u ∈ T, ∃ v ∈ env.vsEnv X, v ∉ T ∧ C.adj.Adj u v := by
      intro x y p
      induction p with
      | nil => intro hx hy; exact absurd hx hy
      | @cons u v _ huv _ ih =>
        intro hu hy
        by_cases hv : v.1 ∈ T
        · exact ih hv hy
        · exact ⟨u.1, hu, v.1, v.2, hv, huv⟩
    obtain ⟨u, huT, v, hvX, hvNotT, hadj⟩ := hex w haT hbNotT
    apply hnoEdge
    exact ⟨u, Finset.mem_range.mp (hTsub huT), v, Finset.mem_range.mp (hX hvX),
      by simp [huT, hvX, hvNotT, hmem_upd, sat_adj', Function.update_of_ne h12, hadj]⟩

/-! ## Section 2: Exact simple-path semantics (`sat_simplePathForm`) -/

/-- The simple graph formed by an edge set `E ⊆ C.edges`. -/
def edgeSetGraph {numColors : ℕ} (C : ColoredGraph numColors) (E : Finset (Sym2 ℕ)) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E ∧ s(u, v) ∈ C.edges
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ => ⟨hne.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem sat_eJoinsIn {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {E u v : ℕ} :
    (eJoinsIn E u v).Sat C env ↔ (edgeSetGraph C (env.esEnv E)).Adj (env.vEnv u) (env.vEnv v) := by
  simp only [eJoinsIn, MSO2Formula.Sat, Function.update_self, edgeSetGraph]
  constructor
  · rintro ⟨hne, e, heC, heE, hu, hv⟩
    have hEq : e = s(env.vEnv u, env.vEnv v) := by
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with hv | hv
        · exact absurd hv.symm hne
        · rw [hv]
        · rw [hv, Sym2.eq_swap]
        · exact absurd hv.symm hne
    exact ⟨hne, hEq ▸ heE, hEq ▸ heC⟩
  · rintro ⟨hne, heE, heC⟩
    exact ⟨hne, s(env.vEnv u, env.vEnv v), heC, heE, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩

theorem sat_eConnectedAt {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {vt₁ vt₂ vst P E : ℕ} (h12 : vt₁ ≠ vt₂) (hSP : vst ≠ P)
    (hP : env.vsEnv P ⊆ Finset.range C.n) (hE : env.esEnv E ⊆ C.edges) :
    (eConnectedAt vt₁ vt₂ vst P E).Sat C env ↔
      (∀ e ∈ env.esEnv E, ∀ x ∈ e, x ∈ env.vsEnv P) ∧
      ((edgeSetGraph C (env.esEnv E)).induce (env.vsEnv P : Set ℕ)).Connected := by
  classical
  have hmem_upd : ∀ (T : Finset ℕ), Function.update env.vsEnv vst T P = env.vsEnv P := fun _ =>
    Function.update_of_ne hSP.symm _ _
  have h1_iff :
      (¬ ∃ e ∈ C.edges, e ∈ env.esEnv E ∧ ∃ x < C.n, x ∈ e ∧ x ∉ env.vsEnv P) ↔
      (∀ e ∈ env.esEnv E, ∀ x ∈ e, x ∈ env.vsEnv P) := by
    constructor
    · intro h e heE x hx
      by_contra hxn
      have hlt := (C.edges_valid e (hE heE)).2 x hx
      exact h ⟨e, hE heE, heE, x, hlt, hx, hxn⟩
    · rintro h ⟨e, _, heE, x, _, hx, hxn⟩
      exact hxn (h e heE x hx)
  simp only [eConnectedAt, MSO2Formula.Sat, Function.update_self, sat_vNonemptyAt hP]
  rw [h1_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨v₀, hv₀⟩, hcut⟩
    refine { nonempty := ⟨⟨v₀, hv₀⟩⟩, preconnected := fun a b => ?_ }
    by_contra hnr
    let T : Finset ℕ := (env.vsEnv P).filter fun w =>
      ∃ hw : w ∈ env.vsEnv P, ((edgeSetGraph C (env.esEnv E)).induce (env.vsEnv P : Set ℕ)).Reachable a ⟨w, hw⟩
    have hTP : T ⊆ env.vsEnv P := Finset.filter_subset _ _
    have hTsub : T ⊆ Finset.range C.n := hTP.trans hP
    have hT_mem : ∀ w, w ∈ T ↔
        ∃ hw : w ∈ env.vsEnv P, ((edgeSetGraph C (env.esEnv E)).induce (env.vsEnv P : Set ℕ)).Reachable a ⟨w, hw⟩ :=
      fun w => by simp [T]
    refine hcut ⟨T, hTsub, ?_, ?_, ?_, ?_⟩
    · rw [sat_vSubsetAt (by simp [hTsub])]; simp only [Function.update_self, hmem_upd]; exact hTP
    · rw [sat_vNonemptyAt (by simp [hTsub])]; simp only [Function.update_self]
      exact ⟨a.1, (hT_mem a.1).mpr ⟨a.2, SimpleGraph.Reachable.refl a⟩⟩
    · have hbNotT : b.1 ∉ T := fun h => hnr ((hT_mem b.1).mp h).2
      exact ⟨b.1, Finset.mem_range.mp (hP b.2), by simp [hmem_upd, hbNotT]⟩
    · rintro ⟨u, _, v, _, huT, hvP, hvNotT, hadj⟩
      simp only [Function.update_self, hmem_upd, sat_eJoinsIn, Function.update_of_ne h12] at huT hvP hvNotT hadj
      obtain ⟨huP, hreach⟩ := (hT_mem u).mp huT
      exact hvNotT ((hT_mem v).mpr ⟨hvP, hreach.trans
        (show ((edgeSetGraph C (env.esEnv E)).induce (env.vsEnv P : Set ℕ)).Adj ⟨u, huP⟩ ⟨v, hvP⟩ from hadj).reachable⟩)
  · intro hconn
    obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty
    refine ⟨⟨v₀, hv₀⟩, ?_⟩
    rintro ⟨T, hTsub, hsub, hne, ⟨b, _, hbP, hbNotT⟩, hnoEdge⟩
    rw [sat_vSubsetAt (by simp [hTsub])] at hsub; simp only [Function.update_self, hmem_upd] at hsub
    rw [sat_vNonemptyAt (by simp [hTsub])] at hne; simp only [Function.update_self] at hne
    simp only [hmem_upd] at hbP
    obtain ⟨a, haT⟩ := hne
    obtain ⟨w⟩ := hconn.preconnected ⟨a, hsub haT⟩ ⟨b, hbP⟩
    have hex : ∀ {x y : (env.vsEnv P : Set ℕ)}
        (p : ((edgeSetGraph C (env.esEnv E)).induce (env.vsEnv P : Set ℕ)).Walk x y),
        x.1 ∈ T → y.1 ∉ T → ∃ u ∈ T, ∃ v ∈ env.vsEnv P, v ∉ T ∧ (edgeSetGraph C (env.esEnv E)).Adj u v := by
      intro x y p
      induction p with
      | nil => intro hx hy; exact absurd hx hy
      | @cons u v _ huv _ ih =>
        intro hu hy
        by_cases hv : v.1 ∈ T
        · exact ih hv hy
        · exact ⟨u.1, hu, v.1, v.2, hv, huv⟩
    obtain ⟨u, huT, v, hvP, hvNotT, hadj⟩ := hex w haT hbNotT
    apply hnoEdge
    exact ⟨u, Finset.mem_range.mp (hTsub huT), v, Finset.mem_range.mp (hP hvP),
      by simp [huT, hvP, hvNotT, hmem_upd, sat_eJoinsIn, Function.update_of_ne h12, hadj]⟩

theorem sat_vDeg1InE {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {E v : ℕ} (hE : env.esEnv E ⊆ C.edges) :
    (vDeg1InE E v).Sat C env ↔
      ((env.esEnv E).filter fun e => env.vEnv v ∈ e).card = 1 := by
  classical
  simp only [vDeg1InE, MSO2Formula.Sat, Function.update_self,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨e, _, heE, hve, huniq⟩
    refine ⟨e, ?_⟩
    ext e'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he'E, hve'⟩
      by_contra hne
      exact huniq ⟨e', hE he'E, he'E, hve', fun heq => hne heq.symm⟩
    · rintro rfl; exact ⟨heE, hve⟩
  · rintro ⟨e, heq⟩
    have hmem : e ∈ (env.esEnv E).filter fun e' => env.vEnv v ∈ e' := by rw [heq]; exact Finset.mem_singleton_self e
    obtain ⟨heE, hve⟩ := Finset.mem_filter.mp hmem
    refine ⟨e, hE heE, heE, hve, ?_⟩
    rintro ⟨e', _, he'E, hve', hne⟩
    have hmem' : e' ∈ (env.esEnv E).filter fun e' => env.vEnv v ∈ e' := Finset.mem_filter.mpr ⟨he'E, hve'⟩
    rw [heq, Finset.mem_singleton] at hmem'
    exact hne hmem'.symm

theorem sat_vDeg2InE {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {E v : ℕ} (hE : env.esEnv E ⊆ C.edges) :
    (vDeg2InE E v).Sat C env ↔
      ((env.esEnv E).filter fun e => env.vEnv v ∈ e).card = 2 := by
  classical
  simp only [vDeg2InE, MSO2Formula.Sat, Function.update_self,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
  rw [Finset.card_eq_two]
  constructor
  · rintro ⟨e₀, _, e₁, _, h0E, h1E, hv0, hv1, hne, huniq⟩
    refine ⟨e₀, e₁, hne, ?_⟩
    ext e'
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he'E, hve'⟩
      by_contra hnot
      push Not at hnot
      exact huniq ⟨e', hE he'E, he'E, hve', hnot.1, hnot.2⟩
    · rintro (rfl | rfl)
      · exact ⟨h0E, hv0⟩
      · exact ⟨h1E, hv1⟩
  · rintro ⟨e₀, e₁, hne, heq⟩
    have h0 : e₀ ∈ (env.esEnv E).filter fun e' => env.vEnv v ∈ e' := by rw [heq]; simp
    have h1 : e₁ ∈ (env.esEnv E).filter fun e' => env.vEnv v ∈ e' := by rw [heq]; simp
    obtain ⟨h0E, hv0⟩ := Finset.mem_filter.mp h0
    obtain ⟨h1E, hv1⟩ := Finset.mem_filter.mp h1
    refine ⟨e₀, hE h0E, e₁, hE h1E, h0E, h1E, hv0, hv1, hne, ?_⟩
    rintro ⟨e', _, he'E, hve', hne0, hne1⟩
    have hm : e' ∈ (env.esEnv E).filter fun e' => env.vEnv v ∈ e' := Finset.mem_filter.mpr ⟨he'E, hve'⟩
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hne0 rfl
    · exact hne1 rfl

/-- Helper: on a simple path `w : G.Walk a b` (`a ≠ b`), every endpoint has exactly 1 incident edge
in `w.edges.toFinset`, and every internal vertex has exactly 2 incident edges in `w.edges.toFinset`. -/
private lemma walk_isPath_inc_card {G : SimpleGraph ℕ} {a b : ℕ} (w : G.Walk a b)
    (hp : w.IsPath) (hne : a ≠ b) :
    ((w.edges.toFinset).filter fun e => a ∈ e).card = 1 ∧
    ((w.edges.toFinset).filter fun e => b ∈ e).card = 1 ∧
    ∀ x ∈ w.support, x ≠ a → x ≠ b → ((w.edges.toFinset).filter fun e => x ∈ e).card = 2 := by
  classical
  induction w with
  | nil => exact absurd rfl hne
  | @cons u v c huv rest ih =>
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hu_not_rest : u ∉ rest.support := hnd.1
    have hu_not_edges : ∀ e ∈ rest.edges, u ∉ e := fun e he hu =>
      hu_not_rest (SimpleGraph.Walk.mem_support_of_mem_edges he hu)
    have hrest_path : rest.IsPath := hp.of_cons
    have hfilt_u : (s(u, v) :: rest.edges).toFinset.filter (fun e => u ∈ e) = {s(u, v)} := by
      ext e
      simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, List.mem_toFinset,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | her, hue⟩
        · rfl
        · exact absurd hue (hu_not_edges e her)
      · rintro rfl; exact ⟨Or.inl rfl, Sym2.mem_mk_left _ _⟩
    by_cases hvc : v = c
    · subst hvc
      have hrest_nil : rest = .nil := by
        cases rest with
        | nil => rfl
        | cons h1 _ =>
          have hnd' := hrest_path.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd'
          exact absurd (SimpleGraph.Walk.end_mem_support _) hnd'.1
      subst hrest_nil
      refine ⟨by simpa using congrArg Finset.card hfilt_u, ?_, ?_⟩
      · have hfv : ({s(u, v)} : Finset (Sym2 ℕ)).filter (fun e => v ∈ e) = {s(u, v)} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨And.left, fun he => ⟨he, he ▸ Sym2.mem_mk_right _ _⟩⟩
        simpa using congrArg Finset.card hfv
      · intro x hx hxu hxv
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact absurd rfl hxu
        · exact absurd rfl hxv
    · obtain ⟨hv1, hc1, hint⟩ := ih hrest_path hvc
      have hnot_in_rest : s(u, v) ∉ rest.edges.toFinset := fun hm =>
        hu_not_edges s(u, v) (List.mem_toFinset.mp hm) (Sym2.mem_mk_left _ _)
      have hfc : (s(u, v) :: rest.edges).toFinset.filter (fun e => c ∈ e) =
          rest.edges.toFinset.filter (fun e => c ∈ e) := by
        ext e
        simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
        constructor
        · rintro ⟨rfl | her, hce⟩
          · rw [Sym2.mem_iff] at hce
            rcases hce with rfl | rfl
            · exact absurd rfl hne
            · exact absurd rfl hvc
          · exact ⟨her, hce⟩
        · rintro ⟨her, hce⟩; exact ⟨Or.inr her, hce⟩
      refine ⟨by simpa using congrArg Finset.card hfilt_u,
        by simp only [SimpleGraph.Walk.edges_cons]; rw [hfc]; exact hc1, ?_⟩
      intro x hx hxu hxc
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      have hx_rest : x ∈ rest.support := hx.resolve_left hxu
      by_cases hxv : x = v
      · rw [hxv]
        have hfv : (s(u, v) :: rest.edges).toFinset.filter (fun e => v ∈ e) =
            insert s(u, v) (rest.edges.toFinset.filter (fun e => v ∈ e)) := by
          ext e
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro ⟨rfl | her, hve⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨her, hve⟩
          · rintro (rfl | ⟨her, hve⟩)
            · exact ⟨Or.inl rfl, Sym2.mem_mk_right _ _⟩
            · exact ⟨Or.inr her, hve⟩
        simp only [SimpleGraph.Walk.edges_cons]
        rw [hfv, Finset.card_insert_of_notMem (fun hm => hnot_in_rest (Finset.mem_filter.mp hm).1), hv1]
      · have hfx : (s(u, v) :: rest.edges).toFinset.filter (fun e => x ∈ e) =
            rest.edges.toFinset.filter (fun e => x ∈ e) := by
          ext e
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro ⟨rfl | her, hxe⟩
            · rw [Sym2.mem_iff] at hxe
              rcases hxe with rfl | rfl
              · exact absurd rfl hxu
              · exact absurd rfl hxv
            · exact ⟨her, hxe⟩
          · rintro ⟨her, hxe⟩; exact ⟨Or.inr her, hxe⟩
        simp only [SimpleGraph.Walk.edges_cons]
        rw [hfx]; exact hint x hx_rest hxv hxc

/-- **Exact characterization of `simplePathForm`:**
`(P, E)` satisfies `simplePathForm` between `u` and `v` if and only if `u ≠ v` and there is a
simple walk `w : C.adj.Walk (env.vEnv u) (env.vEnv v)` with `w.support.toFinset = env.vsEnv P`
and `w.edges.toFinset = env.esEnv E`. -/
theorem sat_simplePathForm {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {vt₁ vt₂ vst P E u v : ℕ} (h12 : vt₁ ≠ vt₂) (hSP : vst ≠ P)
    (h1u : vt₁ ≠ u) (h1v : vt₁ ≠ v)
    (hP : env.vsEnv P ⊆ Finset.range C.n) (hE : env.esEnv E ⊆ C.edges) :
    (simplePathForm vt₁ vt₂ vst P E u v).Sat C env ↔
      env.vEnv u ≠ env.vEnv v ∧
      ∃ w : C.adj.Walk (env.vEnv u) (env.vEnv v),
        w.IsPath ∧ w.support.toFinset = env.vsEnv P ∧ w.edges.toFinset = env.esEnv E := by
  classical
  simp only [simplePathForm, MSO2Formula.Sat, sat_eConnectedAt h12 hSP hP hE,
    sat_vDeg1InE hE, sat_allV, sat_impForm,
    Function.update_self, Function.update_of_ne h1u.symm, Function.update_of_ne h1v.symm]
  constructor
  · rintro ⟨hne, huP, hvP, ⟨hE_in_P, hconn⟩, hdu, hdv, hdeg2⟩
    obtain ⟨w_ind⟩ := hconn.preconnected ⟨env.vEnv u, huP⟩ ⟨env.vEnv v, hvP⟩
    let wE : (edgeSetGraph C (env.esEnv E)).Walk (env.vEnv u) (env.vEnv v) :=
      (w_ind.map (SimpleGraph.Embedding.induce _).toHom).toPath.1
    have hwE_path : wE.IsPath := (w_ind.map (SimpleGraph.Embedding.induce _).toHom).toPath.2
    have hwE_sub_P : wE.support.toFinset ⊆ env.vsEnv P := by
      intro x hx
      have h1 := SimpleGraph.Walk.support_toPath_subset_support (w_ind.map (SimpleGraph.Embedding.induce _).toHom)
        (List.mem_toFinset.mp hx)
      rw [SimpleGraph.Walk.support_map, List.mem_map] at h1
      obtain ⟨y, _, rfl⟩ := h1; exact y.2
    have hwE_edges_sub : wE.edges.toFinset ⊆ env.esEnv E := by
      intro e he
      have hmem := List.mem_toFinset.mp he
      have hadj : ∀ {a b : ℕ} (p : (edgeSetGraph C (env.esEnv E)).Walk a b),
          ∀ e' ∈ p.edges, e' ∈ env.esEnv E := by
        intro a b p
        induction p with
        | nil => intro _ h; simp at h
        | cons hab _ ih =>
          intro e' he'
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
          rcases he' with rfl | hr; exact hab.2.1; exact ih e' hr
      exact hadj wE e hmem
    obtain ⟨hw_u1, hw_v1, hw_int2⟩ := walk_isPath_inc_card wE hwE_path hne
    -- Every edge of `env.esEnv E` incident to a vertex `x ∈ wE.support` ALREADY lies in `wE.edges`!
    have hinc_eq : ∀ x ∈ wE.support,
        (env.esEnv E).filter (fun e => x ∈ e) = wE.edges.toFinset.filter (fun e => x ∈ e) := by
      intro x hx
      refine (Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hwE_edges_sub) ?_).symm
      by_cases hxu : x = env.vEnv u
      · subst hxu; wr_omega
      · by_cases hxv : x = env.vEnv v
        · subst hxv; wr_omega
        · have hxP : x ∈ env.vsEnv P := hwE_sub_P (List.mem_toFinset.mpr hx)
          have hd2 := hdeg2 x (Finset.mem_range.mp (hP hxP)) ⟨hxP, hxu, hxv⟩
          rw [sat_vDeg2InE (env := { env with vEnv := Function.update env.vEnv vt₁ x }) hE] at hd2
          simp only [Function.update_self] at hd2
          have hw2 := hw_int2 x hx hxu hxv
          wr_omega
    -- Therefore no `E`-edge leaves `wE.support.toFinset`, so by `hconn`, `wE.support.toFinset = env.vsEnv P`!
    have hP_eq : wE.support.toFinset = env.vsEnv P := by
      apply Finset.Subset.antisymm hwE_sub_P
      intro y hyP
      obtain ⟨p⟩ := hconn.preconnected ⟨env.vEnv u, huP⟩ ⟨y, hyP⟩
      suffices ∀ {a b : (env.vsEnv P : Set ℕ)}
          (q : ((edgeSetGraph C (env.esEnv E)).induce (env.vsEnv P : Set ℕ)).Walk a b),
          a.1 ∈ wE.support.toFinset → b.1 ∈ wE.support.toFinset from
        this p (List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support wE))
      intro a b q
      induction q with
      | nil => exact id
      | @cons x z _ hxz _ ih =>
        intro hxS
        apply ih
        have he_mem : s(x.1, z.1) ∈ (env.esEnv E).filter (fun e => x.1 ∈ e) :=
          Finset.mem_filter.mpr ⟨hxz.2.1, Sym2.mem_mk_left _ _⟩
        rw [hinc_eq x.1 (List.mem_toFinset.mp hxS)] at he_mem
        exact List.mem_toFinset.mpr (SimpleGraph.Walk.mem_support_of_mem_edges
          (List.mem_toFinset.mp (Finset.mem_filter.mp he_mem).1) (Sym2.mem_mk_right _ _))
    have hE_eq : wE.edges.toFinset = env.esEnv E := by
      apply Finset.Subset.antisymm hwE_edges_sub
      intro e heE
      induction e using Sym2.ind with
      | _ x y =>
        have hxP : x ∈ env.vsEnv P := hE_in_P s(x, y) heE x (Sym2.mem_mk_left _ _)
        have hxS : x ∈ wE.support := List.mem_toFinset.mp (hP_eq.symm ▸ hxP)
        have hmem : s(x, y) ∈ (env.esEnv E).filter (fun e' => x ∈ e') :=
          Finset.mem_filter.mpr ⟨heE, Sym2.mem_mk_left _ _⟩
        rw [hinc_eq x hxS] at hmem
        exact (Finset.mem_filter.mp hmem).1
    let toC : edgeSetGraph C (env.esEnv E) →g C.adj :=
      ⟨id, fun h => ⟨h.1, h.2.2⟩⟩
    have htoC_eq : (⇑toC : ℕ → ℕ) = id := rfl
    refine ⟨hne, wE.map toC, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map, htoC_eq]; simpa using hwE_path.support_nodup
    · rw [SimpleGraph.Walk.support_map, htoC_eq]; simpa using hP_eq
    · rw [SimpleGraph.Walk.edges_map, htoC_eq]; simpa [Sym2.map_id] using hE_eq
  · rintro ⟨hne, w, hw_path, hP_eq, hE_eq⟩
    obtain ⟨hdu, hdv, hd2⟩ := walk_isPath_inc_card w hw_path hne
    have hE_in_P : ∀ e ∈ env.esEnv E, ∀ x ∈ e, x ∈ env.vsEnv P := fun e he x hx => by
      rw [← hP_eq, List.mem_toFinset]
      rw [← hE_eq, List.mem_toFinset] at he
      exact SimpleGraph.Walk.mem_support_of_mem_edges he hx
    have hconn : ((edgeSetGraph C (env.esEnv E)).induce (env.vsEnv P : Set ℕ)).Connected := by
      have huP : env.vEnv u ∈ env.vsEnv P := hP_eq ▸ List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support w)
      -- Every vertex in `w.support` is reachable from `u` along `w` in `edgeSetGraph C E`.
      have hreach_all : ∀ {a b : ℕ} (p : C.adj.Walk a b),
          (∀ x ∈ p.support, x ∈ env.vsEnv P) →
          (∀ e ∈ p.edges, e ∈ env.esEnv E) →
          ∀ (ha : a ∈ env.vsEnv P) (x : (env.vsEnv P : Set ℕ)), x.1 ∈ p.support →
            ((edgeSetGraph C (env.esEnv E)).induce (env.vsEnv P : Set ℕ)).Reachable ⟨a, ha⟩ x := by
        intro a b p
        induction p with
        | @nil a =>
          intro _ _ ha x hx
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          have : x = ⟨a, ha⟩ := Subtype.ext hx
          rw [this]
        | @cons s t _ hst rest ih =>
          intro hsup hed hs x hx
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with hxs | hxrest
          · have : x = ⟨s, hs⟩ := Subtype.ext hxs
            rw [this]
          · have ht : t ∈ env.vsEnv P := hsup t (by simp)
            have hstep : ((edgeSetGraph C (env.esEnv E)).induce (env.vsEnv P : Set ℕ)).Adj ⟨s, hs⟩ ⟨t, ht⟩ :=
              ⟨hst.1, hed s(s, t) (by simp), hst.2⟩
            exact hstep.reachable.trans (ih (fun z hz => hsup z (List.mem_cons_of_mem _ hz))
              (fun e he => hed e (List.mem_cons_of_mem _ he)) ht x hxrest)
      refine { nonempty := ⟨⟨env.vEnv u, huP⟩⟩, preconnected := fun a b => ?_ }
      have h1 := hreach_all w (fun z hz => hP_eq ▸ List.mem_toFinset.mpr hz)
        (fun e he => hE_eq ▸ List.mem_toFinset.mpr he) huP a (List.mem_toFinset.mp (hP_eq.symm ▸ a.2))
      have h2 := hreach_all w (fun z hz => hP_eq ▸ List.mem_toFinset.mpr hz)
        (fun e he => hE_eq ▸ List.mem_toFinset.mpr he) huP b (List.mem_toFinset.mp (hP_eq.symm ▸ b.2))
      exact h1.symm.trans h2
    refine ⟨hne,
      hP_eq ▸ List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support w),
      hP_eq ▸ List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support w),
      ⟨hE_in_P, hconn⟩, hE_eq ▸ hdu, hE_eq ▸ hdv, ?_⟩
    intro x _ ⟨hxP, hxu, hxv⟩
    rw [sat_vDeg2InE (env := { env with vEnv := Function.update env.vEnv vt₁ x }) hE]
    simp only [Function.update_self, ← hE_eq]
    exact hd2 x (List.mem_toFinset.mp (hP_eq.symm ▸ hxP)) hxu hxv

/-! ## Section 3: Public torso, cross-freeness, and 4-linked bag semantics -/

/-- Under `C.adj` matching `W.compassGraph.adj` on `W.compassVerts` (with `env.vsEnv vsComp = Comp`
and `env.vsEnv vsZ = Z`), `torsoAdjForm` holds on `u, v` iff `(setTorso W.compassGraph Z).Adj u v`. -/
theorem sat_torsoAdjForm {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {G_clean : Graph} {h r : ℕ} (W : Wall G_clean h r)
    {vt₁ vt₂ vst₁ vst₂ vsComp vsZ u v : ℕ}
    (h12 : vt₁ ≠ vt₂) (h1u : vt₁ ≠ u) (h1v : vt₁ ≠ v) (hS12 : vst₂ ≠ vst₁)
    (hS1C : vst₁ ≠ vsComp) (hS1Z : vst₁ ≠ vsZ)
    (hComp_eq : ∀ x, x ∈ env.vsEnv vsComp ↔ x ∈ W.compassVerts)
    (hComp_sub : env.vsEnv vsComp ⊆ Finset.range C.n)
    (hZ_sub : env.vsEnv vsZ ⊆ env.vsEnv vsComp)
    (hComp_lt : ∀ x ∈ env.vsEnv vsComp, x < W.compassGraph.n)
    (hAdj_eq : ∀ x ∈ env.vsEnv vsComp, ∀ y ∈ env.vsEnv vsComp,
      C.adj.Adj x y ↔ W.compassGraph.adj.Adj x y) :
    (torsoAdjForm vt₁ vt₂ vst₁ vst₂ vsComp vsZ u v).Sat C env ↔
      (setTorso W.compassGraph (env.vsEnv vsZ)).Adj (env.vEnv u) (env.vEnv v) := by
  classical
  have hZ_sub_C : env.vsEnv vsZ ⊆ Finset.range C.n := hZ_sub.trans hComp_sub
  simp only [torsoAdjForm, MSO2Formula.Sat, sat_orForm, sat_adj']
  constructor
  · rintro ⟨hne, huZ, hvZ, hadj | ⟨K, hKsub, hKcomp, hKdisj, hKconn, hKu, hKv⟩⟩
    · exact ⟨hne, huZ, hvZ, Or.inl ((hAdj_eq _ (hZ_sub huZ) _ (hZ_sub hvZ)).mp hadj)⟩
    · rw [sat_vSubsetAt (by simp [hKsub])] at hKcomp; simp only [Function.update_self, Function.update_of_ne hS1C.symm] at hKcomp
      rw [sat_vDisjointAt (by simp [hKsub])] at hKdisj; simp only [Function.update_self, Function.update_of_ne hS1Z.symm] at hKdisj
      rw [sat_vConnectedAt h12 hS12 (by simp [hKsub])] at hKconn; dsimp only at hKconn; rw [Function.update_self] at hKconn
      rw [sat_vAdjSetAt h1u (by simp [hKsub])] at hKu; simp only [Function.update_self] at hKu
      rw [sat_vAdjSetAt h1v (by simp [hKsub])] at hKv; simp only [Function.update_self] at hKv
      obtain ⟨w₁, hw₁K, huw₁⟩ := hKu
      obtain ⟨w₂, hw₂K, hvw₂⟩ := hKv
      have hK_off : ∀ x ∈ K, x < W.compassGraph.n ∧ x ∉ env.vsEnv vsZ := fun x hx =>
        ⟨hComp_lt x (hKcomp hx), Finset.disjoint_left.mp hKdisj hx⟩
      obtain ⟨p⟩ := hKconn.preconnected ⟨w₁, hw₁K⟩ ⟨w₂, hw₂K⟩
      have hreach : (W.compassGraph.adj.induce {x : ℕ | x < W.compassGraph.n ∧ x ∉ env.vsEnv vsZ}).Reachable
          ⟨w₁, hK_off w₁ hw₁K⟩ ⟨w₂, hK_off w₂ hw₂K⟩ := by
        suffices ∀ {a b : (K : Set ℕ)} (q : (C.adj.induce (K : Set ℕ)).Walk a b),
            (W.compassGraph.adj.induce {x : ℕ | x < W.compassGraph.n ∧ x ∉ env.vsEnv vsZ}).Reachable
              ⟨a.1, hK_off a.1 a.2⟩ ⟨b.1, hK_off b.1 b.2⟩ from this p
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y _ hxy _ ih =>
          have hxy' : W.compassGraph.adj.Adj x.1 y.1 := (hAdj_eq x.1 (hKcomp x.2) y.1 (hKcomp y.2)).mp hxy
          exact (show (W.compassGraph.adj.induce _).Adj ⟨x.1, hK_off x.1 x.2⟩ ⟨y.1, hK_off y.1 y.2⟩ from hxy').reachable.trans ih
      refine ⟨hne, huZ, hvZ, Or.inr ⟨w₁, hK_off w₁ hw₁K, w₂, hK_off w₂ hw₂K, hreach, ?_, ?_⟩⟩
      · exact ((hAdj_eq _ (hZ_sub huZ) _ (hKcomp hw₁K)).mp huw₁).symm
      · exact ((hAdj_eq _ (hZ_sub hvZ) _ (hKcomp hw₂K)).mp hvw₂).symm
  · rintro ⟨hne, huZ, hvZ, htrue | ⟨w₁, hw₁, w₂, hw₂, hreach, hw1u, hw2v⟩⟩
    · exact ⟨hne, huZ, hvZ, Or.inl ((hAdj_eq _ (hZ_sub huZ) _ (hZ_sub hvZ)).mpr htrue)⟩
    · obtain ⟨p⟩ := hreach
      have hmem_comp_of_adj : ∀ {a b}, W.compassGraph.adj.Adj a b → a ∈ W.compassVerts := fun h => by
        obtain ⟨_, e, he, hj⟩ := h
        rw [W.compassGraph_edge_mem_iff] at he
        obtain ⟨_, _, h1, h2⟩ := he
        rcases hj with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact h1' ▸ h1
        · exact h2' ▸ h2
      let K : Finset ℕ := (p.support.map Subtype.val).toFinset
      have hK_off : ∀ x ∈ K, x < W.compassGraph.n ∧ x ∉ env.vsEnv vsZ := by
        intro x hx
        rw [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx; exact y.2
      have hK_comp : K ⊆ env.vsEnv vsComp := by
        intro x hx
        rw [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [hComp_eq]
        cases p with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
          rw [hy]; exact hmem_comp_of_adj hw1u
        | @cons a b _ hab _ =>
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
          rcases hy with rfl | hrest
          · exact hmem_comp_of_adj hab
          · -- Every vertex of a nontrivial walk in `W.compassGraph` is incident to an edge!
            have : ∀ {s t : {x | x < W.compassGraph.n ∧ x ∉ env.vsEnv vsZ}}
                (q : (W.compassGraph.adj.induce _).Walk s t),
                ∀ z ∈ q.support, (z = s → s.1 ∈ W.compassVerts) → z.1 ∈ W.compassVerts := by
              intro s t q
              induction q with
              | @nil s => intro z hz hs; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hs hz
              | @cons c d _ hcd _ ih =>
                intro z hz _
                rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                rcases hz with rfl | hr
                · exact hmem_comp_of_adj hcd
                · exact ih z hr (fun _ => hmem_comp_of_adj hcd.symm)
            exact this _ y hrest (fun _ => hmem_comp_of_adj hab.symm)
      have hKsub : K ⊆ Finset.range C.n := hK_comp.trans hComp_sub
      have hw1K : w₁ ∈ K := List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨w₁, hw₁⟩, SimpleGraph.Walk.start_mem_support p, rfl⟩)
      have hw2K : w₂ ∈ K := List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨w₂, hw₂⟩, SimpleGraph.Walk.end_mem_support p, rfl⟩)
      have hKconn : (C.adj.induce (K : Set ℕ)).Connected := by
        refine { nonempty := ⟨⟨w₁, hw1K⟩⟩, preconnected := fun a b => ?_ }
        have hreach_p : ∀ {s t : {x | x < W.compassGraph.n ∧ x ∉ env.vsEnv vsZ}}
            (q : (W.compassGraph.adj.induce _).Walk s t),
            (∀ z ∈ q.support, z.1 ∈ K) →
            ∀ (hs : s.1 ∈ K) (x : (K : Set ℕ)), (∃ z ∈ q.support, z.1 = x.1) →
              (C.adj.induce (K : Set ℕ)).Reachable ⟨s.1, hs⟩ x := by
          intro s t q
          induction q with
          | @nil s =>
            rintro _ hs x ⟨z, hz, hzx⟩
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            have : x = ⟨s.1, hs⟩ := Subtype.ext (hzx.symm.trans (congrArg Subtype.val hz))
            rw [this]
          | @cons c d _ hcd rest ih =>
            rintro hsub hc x ⟨z, hz, hzx⟩
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with hzc | hrest
            · have : x = ⟨c.1, hc⟩ := Subtype.ext (hzx.symm.trans (congrArg Subtype.val hzc))
              rw [this]
            · have hd : d.1 ∈ K := hsub d (by simp)
              have hstep : (C.adj.induce (K : Set ℕ)).Adj ⟨c.1, hc⟩ ⟨d.1, hd⟩ :=
                (hAdj_eq c.1 (hK_comp hc) d.1 (hK_comp hd)).mpr hcd
              exact hstep.reachable.trans (ih (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) hd x ⟨z, hrest, hzx⟩)
        have ha_mem : ∃ z ∈ p.support, z.1 = a.1 := by
          have := List.mem_map.mp (List.mem_toFinset.mp a.2); exact this
        have hb_mem : ∃ z ∈ p.support, z.1 = b.1 := by
          have := List.mem_map.mp (List.mem_toFinset.mp b.2); exact this
        have hsub_p : ∀ z ∈ p.support, z.1 ∈ K := fun z hz =>
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)
        exact (hreach_p p hsub_p hw1K a ha_mem).symm.trans (hreach_p p hsub_p hw1K b hb_mem)
      refine ⟨hne, huZ, hvZ, Or.inr ⟨K, hKsub, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [sat_vSubsetAt (by simp [hKsub])]; simp only [Function.update_self, Function.update_of_ne hS1C.symm]; exact hK_comp
      · rw [sat_vDisjointAt (by simp [hKsub])]; simp only [Function.update_self, Function.update_of_ne hS1Z.symm]
        exact Finset.disjoint_left.mpr fun x hx => (hK_off x hx).2
      · rw [sat_vConnectedAt h12 hS12 (by simp [hKsub])]; dsimp only; rw [Function.update_self]; exact hKconn
      · rw [sat_vAdjSetAt h1u (by simp [hKsub])]; simp only [Function.update_self]
        exact ⟨w₁, hw1K, ((hAdj_eq _ (hK_comp hw1K) _ (hZ_sub huZ)).mpr hw1u).symm⟩
      · rw [sat_vAdjSetAt h1v (by simp [hKsub])]; simp only [Function.update_self]
        exact ⟨w₂, hw2K, ((hAdj_eq _ (hK_comp hw2K) _ (hZ_sub hvZ)).mpr hw2v).symm⟩

theorem sat_torsoConnForm {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {G_clean : Graph} {h r : ℕ} (W : Wall G_clean h r)
    {vt₁ vt₂ vt₃ vt₄ vst₀ vst₁ vst₂ vsComp vsZ X : ℕ}
    (h12 : vt₁ ≠ vt₂) (h34 : vt₃ ≠ vt₄) (h31 : vt₃ ≠ vt₁) (h32 : vt₃ ≠ vt₂)
    (hS0X : vst₀ ≠ X) (hS0C : vst₀ ≠ vsComp) (hS0Z : vst₀ ≠ vsZ)
    (hS12 : vst₂ ≠ vst₁) (hS1C : vst₁ ≠ vsComp) (hS1Z : vst₁ ≠ vsZ)
    (hComp_eq : ∀ x, x ∈ env.vsEnv vsComp ↔ x ∈ W.compassVerts)
    (hComp_sub : env.vsEnv vsComp ⊆ Finset.range C.n)
    (hZ_sub : env.vsEnv vsZ ⊆ env.vsEnv vsComp)
    (hX_sub : env.vsEnv X ⊆ Finset.range C.n)
    (hComp_lt : ∀ x ∈ env.vsEnv vsComp, x < W.compassGraph.n)
    (hAdj_eq : ∀ x ∈ env.vsEnv vsComp, ∀ y ∈ env.vsEnv vsComp,
      C.adj.Adj x y ↔ W.compassGraph.adj.Adj x y) :
    (torsoConnForm vt₁ vt₂ vt₃ vt₄ vst₀ vst₁ vst₂ vsComp vsZ X).Sat C env ↔
      ((setTorso W.compassGraph (env.vsEnv vsZ)).induce (env.vsEnv X : Set ℕ)).Connected := by
  classical
  have hupdX : ∀ T, Function.update env.vsEnv vst₀ T X = env.vsEnv X := fun _ => Function.update_of_ne hS0X.symm _ _
  have hupdC : ∀ T, Function.update env.vsEnv vst₀ T vsComp = env.vsEnv vsComp := fun _ => Function.update_of_ne hS0C.symm _ _
  have hupdZ : ∀ T, Function.update env.vsEnv vst₀ T vsZ = env.vsEnv vsZ := fun _ => Function.update_of_ne hS0Z.symm _ _
  simp only [torsoConnForm, MSO2Formula.Sat, sat_vNonemptyAt hX_sub]
  constructor
  · rintro ⟨⟨v₀, hv₀⟩, hcut⟩
    refine { nonempty := ⟨⟨v₀, hv₀⟩⟩, preconnected := fun a b => ?_ }
    by_contra hnr
    let T : Finset ℕ := (env.vsEnv X).filter fun w =>
      ∃ hw : w ∈ env.vsEnv X, ((setTorso W.compassGraph (env.vsEnv vsZ)).induce (env.vsEnv X : Set ℕ)).Reachable a ⟨w, hw⟩
    have hTX : T ⊆ env.vsEnv X := Finset.filter_subset _ _
    have hTsub : T ⊆ Finset.range C.n := hTX.trans hX_sub
    have hT_mem : ∀ w, w ∈ T ↔
        ∃ hw : w ∈ env.vsEnv X, ((setTorso W.compassGraph (env.vsEnv vsZ)).induce (env.vsEnv X : Set ℕ)).Reachable a ⟨w, hw⟩ :=
      fun w => by simp [T]
    refine hcut ⟨T, hTsub, ?_, ?_, ?_, ?_⟩
    · rw [sat_vSubsetAt (by simp [hTsub])]; simp only [Function.update_self, hupdX]; exact hTX
    · rw [sat_vNonemptyAt (by simp [hTsub])]; simp only [Function.update_self]
      exact ⟨a.1, (hT_mem a.1).mpr ⟨a.2, SimpleGraph.Reachable.refl a⟩⟩
    · have hbNotT : b.1 ∉ T := fun h => hnr ((hT_mem b.1).mp h).2
      exact ⟨b.1, Finset.mem_range.mp (hX_sub b.2), by simp [hupdX, hbNotT]⟩
    · rintro ⟨u, _, v, _, huT, hvX, hvNotT, hadj⟩
      simp only [Function.update_self, Function.update_of_ne h12, hupdX] at huT hvX hvNotT
      rw [sat_torsoAdjForm (env := { env with
          vEnv := Function.update (Function.update env.vEnv vt₁ u) vt₂ v,
          vsEnv := Function.update env.vsEnv vst₀ T }) W h34 h31 h32 hS12 hS1C hS1Z
        (by intro x; dsimp only; rw [hupdC]; exact hComp_eq x) (by dsimp only; rw [hupdC]; exact hComp_sub)
        (by dsimp only; rw [hupdC, hupdZ]; exact hZ_sub) (by intro x hx; dsimp only at hx; rw [hupdC] at hx; exact hComp_lt x hx)
        (by intro x hx y hy; dsimp only at hx hy; rw [hupdC] at hx hy; exact hAdj_eq x hx y hy)] at hadj
      simp only [hupdZ, Function.update_self, Function.update_of_ne h12] at hadj
      obtain ⟨huX, hreach⟩ := (hT_mem u).mp huT
      exact hvNotT ((hT_mem v).mpr ⟨hvX, hreach.trans
        (show ((setTorso W.compassGraph (env.vsEnv vsZ)).induce _).Adj ⟨u, huX⟩ ⟨v, hvX⟩ from hadj).reachable⟩)
  · intro hconn
    obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty
    refine ⟨⟨v₀, hv₀⟩, ?_⟩
    rintro ⟨T, hTsub, hsub, hne, ⟨b, _, hbX, hbNotT⟩, hnoEdge⟩
    rw [sat_vSubsetAt (by simp [hTsub])] at hsub; simp only [Function.update_self, hupdX] at hsub
    rw [sat_vNonemptyAt (by simp [hTsub])] at hne; simp only [Function.update_self] at hne
    simp only [Function.update_self, hupdX] at hbX hbNotT
    obtain ⟨a, haT⟩ := hne
    obtain ⟨w⟩ := hconn.preconnected ⟨a, hsub haT⟩ ⟨b, hbX⟩
    have hex : ∀ {x y : (env.vsEnv X : Set ℕ)}
        (p : ((setTorso W.compassGraph (env.vsEnv vsZ)).induce (env.vsEnv X : Set ℕ)).Walk x y),
        x.1 ∈ T → y.1 ∉ T → ∃ u ∈ T, ∃ v ∈ env.vsEnv X, v ∉ T ∧ (setTorso W.compassGraph (env.vsEnv vsZ)).Adj u v := by
      intro x y p
      induction p with
      | nil => intro hx hy; exact absurd hx hy
      | @cons u v _ huv _ ih =>
        intro hu hy
        by_cases hv : v.1 ∈ T
        · exact ih hv hy
        · exact ⟨u.1, hu, v.1, v.2, hv, huv⟩
    obtain ⟨u, huT, v, hvX, hvNotT, hadj⟩ := hex w haT hbNotT
    apply hnoEdge
    refine ⟨u, Finset.mem_range.mp (hTsub huT), v, Finset.mem_range.mp (hX_sub hvX),
      by simp [Function.update_of_ne h12, huT], by simp [hupdX, hvX], by simp [hvNotT], ?_⟩
    rw [sat_torsoAdjForm (env := { env with
        vEnv := Function.update (Function.update env.vEnv vt₁ u) vt₂ v,
        vsEnv := Function.update env.vsEnv vst₀ T }) W h34 h31 h32 hS12 hS1C hS1Z
      (by intro x; dsimp only; rw [hupdC]; exact hComp_eq x) (by dsimp only; rw [hupdC]; exact hComp_sub)
      (by dsimp only; rw [hupdC, hupdZ]; exact hZ_sub) (by intro x hx; dsimp only at hx; rw [hupdC] at hx; exact hComp_lt x hx)
      (by intro x hx y hy; dsimp only at hx hy; rw [hupdC] at hx hy; exact hAdj_eq x hx y hy)]
    simpa [hupdZ, Function.update_of_ne h12] using hadj

theorem sat_torsoJoinForm {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {G_clean : Graph} {h r : ℕ} (W : Wall G_clean h r)
    {vt₁ vt₂ vt₃ vt₄ vst₁ vst₂ vsComp vsZ X Y : ℕ}
    (h12 : vt₁ ≠ vt₂) (h34 : vt₃ ≠ vt₄) (h31 : vt₃ ≠ vt₁) (h32 : vt₃ ≠ vt₂)
    (hS12 : vst₂ ≠ vst₁) (hS1C : vst₁ ≠ vsComp) (hS1Z : vst₁ ≠ vsZ)
    (hComp_eq : ∀ x, x ∈ env.vsEnv vsComp ↔ x ∈ W.compassVerts)
    (hComp_sub : env.vsEnv vsComp ⊆ Finset.range C.n)
    (hZ_sub : env.vsEnv vsZ ⊆ env.vsEnv vsComp)
    (hX_sub : env.vsEnv X ⊆ Finset.range C.n) (hY_sub : env.vsEnv Y ⊆ Finset.range C.n)
    (hComp_lt : ∀ x ∈ env.vsEnv vsComp, x < W.compassGraph.n)
    (hAdj_eq : ∀ x ∈ env.vsEnv vsComp, ∀ y ∈ env.vsEnv vsComp,
      C.adj.Adj x y ↔ W.compassGraph.adj.Adj x y) :
    (torsoJoinForm vt₁ vt₂ vt₃ vt₄ vst₁ vst₂ vsComp vsZ X Y).Sat C env ↔
      ∃ u ∈ env.vsEnv X, ∃ v ∈ env.vsEnv Y, (setTorso W.compassGraph (env.vsEnv vsZ)).Adj u v := by
  simp only [torsoJoinForm, MSO2Formula.Sat, Function.update_self, Function.update_of_ne h12]
  constructor
  · rintro ⟨u, _, v, _, hu, hv, hadj⟩
    rw [sat_torsoAdjForm (env := { env with vEnv := Function.update (Function.update env.vEnv vt₁ u) vt₂ v })
      W h34 h31 h32 hS12 hS1C hS1Z hComp_eq hComp_sub hZ_sub hComp_lt hAdj_eq] at hadj
    simp only [Function.update_self, Function.update_of_ne h12] at hadj
    exact ⟨u, hu, v, hv, hadj⟩
  · rintro ⟨u, hu, v, hv, hadj⟩
    refine ⟨u, Finset.mem_range.mp (hX_sub hu), v, Finset.mem_range.mp (hY_sub hv), hu, hv, ?_⟩
    rw [sat_torsoAdjForm (env := { env with vEnv := Function.update (Function.update env.vEnv vt₁ u) vt₂ v })
      W h34 h31 h32 hS12 hS1C hS1Z hComp_eq hComp_sub hZ_sub hComp_lt hAdj_eq]
    simpa [Function.update_of_ne h12] using hadj

/-- Helper: lift a simple walk in `G_clean` staying in `W.compassVerts` to a `Path` in `G_clean`. -/
private lemma walk_to_pathIn {G : Graph} (hG : G.IsValid) {V : Set ℕ} {a b : ℕ}
    (w : G.adj.Walk a b) (hw_path : w.IsPath) (hw_sub : ∀ x ∈ w.support, x ∈ V)
    (ha_lt : a < G.n) :
    ∃ P : Path, P.IsPathIn G V {e | e < G.m} ∧ P.first = a ∧ P.last = b ∧
      ∀ x ∈ P.verts, x ∈ w.support := by
  classical
  induction w with
  | @nil a =>
    refine ⟨⟨[a], []⟩, ⟨by simp, List.nodup_singleton a, by simp,
      fun v hv => by simp at hv; exact hv ▸ hw_sub a (by simp), fun i => Fin.elim0 i⟩,
      rfl, rfl, fun x hx => by simp at hx; exact hx ▸ SimpleGraph.Walk.start_mem_support _⟩
  | @cons u v c huv rest ih =>
    have hnd := hw_path.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hv_lt : v < G.n := by
      obtain ⟨_, e, he, hj⟩ := huv
      rcases hj with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact (hG e he).2; exact (hG e he).1
    obtain ⟨P, hP, hP1, hP2, hPsub⟩ := ih hw_path.of_cons
      (fun x hx => hw_sub x (List.mem_cons_of_mem _ hx)) hv_lt
    have hsup_eq : (SimpleGraph.Walk.cons huv rest).support = u :: rest.support := rfl
    obtain ⟨_, e, he, hj⟩ := huv
    obtain ⟨eIdx, heIdx, heEq⟩ := List.mem_iff_getElem.mp he
    have hu_not_P : u ∉ P.verts := fun hm => hnd.1 (hPsub u hm)
    let P' : Path := ⟨u :: P.verts, eIdx :: P.edges⟩
    refine ⟨P', ⟨by simp [P'], List.nodup_cons.mpr ⟨hu_not_P, hP.2.1⟩,
      by simp [P', hP.2.2.1], ?_, ?_⟩, rfl, ?_, ?_⟩
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with hxu | hx'
      · exact hxu ▸ hw_sub u (by simp)
      · exact hP.2.2.2.1 x hx'
    · intro ⟨i, hi⟩
      cases i with
      | zero =>
        refine ⟨heIdx, heIdx, ?_⟩
        have hhd : P.verts.getD 0 0 = v := by
          cases hv : P.verts with
          | nil => exact absurd hv hP.1
          | cons x xs => simpa [Path.first, hv] using hP1
        change (G.edge ⟨eIdx, heIdx⟩).1 = u ∧ (G.edge ⟨eIdx, heIdx⟩).2 = P.verts.getD 0 0 ∨
          (G.edge ⟨eIdx, heIdx⟩).1 = P.verts.getD 0 0 ∧ (G.edge ⟨eIdx, heIdx⟩).2 = u
        rw [hhd]
        have hge : G.edge ⟨eIdx, heIdx⟩ = e := heEq
        rw [hge]; exact hj
      | succ j =>
        have hjlt : j < P.edges.length := by simp [P'] at hi; wr_omega
        exact hP.2.2.2.2 ⟨j, hjlt⟩
    · cases hv : P.verts with
      | nil => exact absurd hv hP.1
      | cons x xs =>
        simpa [P', Path.last, hv] using hP2
    · intro x hx
      rw [List.mem_cons] at hx
      rw [hsup_eq, List.mem_cons]
      exact hx.imp id (hPsub x)

/-- Helper: extract a simple walk in `G` from a `Path` in `G`. -/
private lemma pathIn_to_walk {G : Graph} {V : Set ℕ} {E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) :
    ∃ w : G.adj.Walk P.first P.last, w.IsPath ∧ ∀ x ∈ w.support, x ∈ P.verts := by
  have hwalk : ∀ (k : ℕ) (hk : k < P.verts.length),
      ∃ w : G.adj.Walk P.first (P.verts[k]'hk), ∀ x ∈ w.support, x ∈ P.verts := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : P.verts[0]'hk = P.first := by
        rw [Path.first, List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hk]; rfl
      have hmem0 : P.first ∈ P.verts := h0 ▸ List.getElem_mem hk
      have hgen : ∀ (z : ℕ) (hz : z = P.first),
          ∃ w : G.adj.Walk P.first z, ∀ x ∈ w.support, x ∈ P.verts := by
        rintro _ rfl
        exact ⟨SimpleGraph.Walk.nil, fun x hx => by simp at hx; exact hx ▸ hmem0⟩
      exact hgen _ h0
    | succ k ih =>
      intro hk
      obtain ⟨w, hw⟩ := ih (by wr_omega)
      have hkE : k < P.edges.length := by have := hP.2.2.1; wr_omega
      obtain ⟨he_lt, _, hjoin⟩ := hP.2.2.2.2 ⟨k, hkE⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega : k < P.verts.length), List.getD_eq_getElem _ _ hk] at hjoin
      have hne : P.verts[k]'(by wr_omega) ≠ P.verts[k + 1]'hk := fun heq => by
        have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq; wr_omega
      have hadj : G.adj.Adj (P.verts[k]'(by wr_omega)) (P.verts[k + 1]'hk) :=
        ⟨hne, G.edge ⟨P.edges[k]'hkE, he_lt⟩, List.getElem_mem he_lt, hjoin⟩
      refine ⟨w.append (.cons hadj .nil), fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact hw x h1
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_singleton] at h2
        exact h2 ▸ List.getElem_mem hk
  have hlen_pos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  have hlast : P.verts[P.verts.length - 1]'(by wr_omega) = P.last := by
    have hgl : ∀ l : List ℕ, (hl : l ≠ []) → l.getLast hl = l.getLastD 0 := fun l hl => by
      induction l with | nil => exact absurd rfl hl | cons a tl ih =>
        cases tl with | nil => rfl | cons b bs => exact ih (by simp)
    rw [← List.getLast_eq_getElem hP.1, hgl _ hP.1]; rfl
  obtain ⟨w, hw⟩ := hwalk (P.verts.length - 1) (by wr_omega)
  let w' : G.adj.Walk P.first P.last := (hlast ▸ w).toPath.1
  refine ⟨w', (hlast ▸ w).toPath.2, fun x hx => ?_⟩
  have h1 := SimpleGraph.Walk.support_toPath_subset_support (hlast ▸ w) hx
  have hsup_eq : (hlast ▸ w).support = w.support := by
    generalize h : P.verts[P.verts.length - 1]'(by wr_omega) = z at hlast w
    subst hlast; rfl
  exact hw x (hsup_eq ▸ h1)

/-- **Exact characterization of `noCrossForm`:**
`noCrossForm` holds on `Comp` and the four corners of `W` if and only if `¬ W.HasCrossInCompass`. -/
theorem sat_noCrossForm {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {G_clean : Graph} (hGc : G_clean.IsValid) {h r : ℕ} (W : Wall G_clean h r)
    {vt₁ vt₂ vst₀ vst₁ vst₂ vsComp c0 c1 c2 c3 : ℕ}
    (h12 : vt₁ ≠ vt₂) (h01 : vst₀ ≠ vst₁) (h20 : vst₂ ≠ vst₀) (h21 : vst₂ ≠ vst₁)
    (h0C : vst₀ ≠ vsComp) (h1C : vst₁ ≠ vsComp)
    (hComp_eq : ∀ x, x ∈ env.vsEnv vsComp ↔ x ∈ W.compassVerts)
    (hComp_sub : env.vsEnv vsComp ⊆ Finset.range C.n)
    (hComp_lt : ∀ x ∈ env.vsEnv vsComp, x < G_clean.n)
    (hAdj_eq : ∀ x ∈ env.vsEnv vsComp, ∀ y ∈ env.vsEnv vsComp, C.adj.Adj x y ↔ G_clean.adj.Adj x y)
    (hc0 : env.vEnv c0 = W.corner 0) (hc1 : env.vEnv c1 = W.corner 1)
    (hc2 : env.vEnv c2 = W.corner 2) (hc3 : env.vEnv c3 = W.corner 3) :
    (noCrossForm vt₁ vt₂ vst₀ vst₁ vst₂ vsComp c0 c1 c2 c3).Sat C env ↔
      ¬ W.HasCrossInCompass := by
  classical
  simp only [noCrossForm, MSO2Formula.Sat]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨K₁, hK1_sub, K₂, hK2_sub, hK1C, hK2C, hdisj, hconn1, hconn2, h0K1, h2K1, h1K2, h3K2⟩
    have hK1_upd : Function.update (Function.update env.vsEnv vst₀ K₁) vst₁ K₂ vst₀ = K₁ := by
      rw [Function.update_of_ne h01, Function.update_self]
    have hK2_upd : Function.update (Function.update env.vsEnv vst₀ K₁) vst₁ K₂ vst₁ = K₂ :=
      Function.update_self ..
    have hC_upd : Function.update (Function.update env.vsEnv vst₀ K₁) vst₁ K₂ vsComp = env.vsEnv vsComp := by
      rw [Function.update_of_ne h1C.symm, Function.update_of_ne h0C.symm]
    rw [sat_vSubsetAt (by simp [hK1_upd, hK1_sub])] at hK1C; simp only [hK1_upd, hC_upd] at hK1C
    rw [sat_vSubsetAt (by simp [hK2_sub])] at hK2C; simp only [hK2_upd, hC_upd] at hK2C
    rw [sat_vDisjointAt (by simp [hK1_upd, hK1_sub])] at hdisj; simp only [hK1_upd, hK2_upd] at hdisj
    rw [sat_vConnectedAt h12 h20 (by simp [hK1_upd, hK1_sub])] at hconn1; dsimp only at hconn1; rw [hK1_upd] at hconn1
    rw [sat_vConnectedAt h12 h21 (by simp [hK2_sub])] at hconn2; dsimp only at hconn2; rw [hK2_upd] at hconn2
    simp only [hK1_upd, hK2_upd, hc0, hc1, hc2, hc3] at h0K1 h2K1 h1K2 h3K2
    obtain ⟨p₁⟩ := hconn1.preconnected ⟨W.corner 0, h0K1⟩ ⟨W.corner 2, h2K1⟩
    obtain ⟨p₂⟩ := hconn2.preconnected ⟨W.corner 1, h1K2⟩ ⟨W.corner 3, h3K2⟩
    have hlift : ∀ {K : Finset ℕ} (hKC : K ⊆ env.vsEnv vsComp) {a b : (K : Set ℕ)}
        (p : (C.adj.induce (K : Set ℕ)).Walk a b),
        ∃ w : G_clean.adj.Walk a.1 b.1, w.IsPath ∧ ∀ x ∈ w.support, x ∈ K := by
      intro K hKC a b p
      let f : C.adj.induce (K : Set ℕ) →g G_clean.adj :=
        ⟨Subtype.val, fun {x y} hxy => (hAdj_eq x.1 (hKC x.2) y.1 (hKC y.2)).mp hxy⟩
      let w := (p.map f).toPath.1
      refine ⟨w, (p.map f).toPath.2, fun x hx => ?_⟩
      have h1 := SimpleGraph.Walk.support_toPath_subset_support (p.map f) hx
      rw [SimpleGraph.Walk.support_map, List.mem_map] at h1
      obtain ⟨y, _, rfl⟩ := h1; exact y.2
    obtain ⟨w₁, hw1p, hw1K⟩ := hlift hK1C p₁
    obtain ⟨w₂, hw2p, hw2K⟩ := hlift hK2C p₂
    obtain ⟨P₁, hP1, hP1a, hP1b, hP1s⟩ := walk_to_pathIn hGc w₁ hw1p
      (fun x hx => (hComp_eq x).mp (hK1C (hw1K x hx))) (hComp_lt _ (hK1C h0K1))
    obtain ⟨P₂, hP2, hP2a, hP2b, hP2s⟩ := walk_to_pathIn hGc w₂ hw2p
      (fun x hx => (hComp_eq x).mp (hK2C (hw2K x hx))) (hComp_lt _ (hK2C h1K2))
    exact ⟨P₁, P₂, hP1, hP2, fun v hv1 hv2 =>
      Finset.disjoint_left.mp hdisj (hw1K v (hP1s v hv1)) (hw2K v (hP2s v hv2)),
      Or.inl ⟨hP1a, hP1b⟩, Or.inl ⟨hP2a, hP2b⟩⟩
  · rintro ⟨P₁, P₂, hP1, hP2, hdisj, h1ends, h2ends⟩
    obtain ⟨w₁, hw1p, hw1s⟩ := pathIn_to_walk hP1
    obtain ⟨w₂, hw2p, hw2s⟩ := pathIn_to_walk hP2
    let K₁ : Finset ℕ := w₁.support.toFinset
    let K₂ : Finset ℕ := w₂.support.toFinset
    have hK1C : K₁ ⊆ env.vsEnv vsComp := fun x hx =>
      (hComp_eq x).mpr (hP1.2.2.2.1 x (hw1s x (List.mem_toFinset.mp hx)))
    have hK2C : K₂ ⊆ env.vsEnv vsComp := fun x hx =>
      (hComp_eq x).mpr (hP2.2.2.2.1 x (hw2s x (List.mem_toFinset.mp hx)))
    have hK1_sub : K₁ ⊆ Finset.range C.n := hK1C.trans hComp_sub
    have hK2_sub : K₂ ⊆ Finset.range C.n := hK2C.trans hComp_sub
    have hK_conn : ∀ {a b : ℕ} (w : G_clean.adj.Walk a b),
        w.support.toFinset ⊆ env.vsEnv vsComp →
        (C.adj.induce (w.support.toFinset : Set ℕ)).Connected := by
      intro a b w hwC
      have ha : a ∈ w.support.toFinset := List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support w)
      have hreach : ∀ {s t : ℕ} (q : G_clean.adj.Walk s t),
          (∀ x ∈ q.support, x ∈ w.support.toFinset) →
          ∀ (hs : s ∈ w.support.toFinset) (x : (w.support.toFinset : Set ℕ)), x.1 ∈ q.support →
            (C.adj.induce (w.support.toFinset : Set ℕ)).Reachable ⟨s, hs⟩ x := by
        intro s t q
        induction q with
        | @nil s =>
          intro _ hs x hx; simp at hx; rw [show x = ⟨s, hs⟩ from Subtype.ext hx]
        | @cons u v _ huv _ ih =>
          intro hq hu x hx
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with hxu | hxr
          · rw [show x = ⟨u, hu⟩ from Subtype.ext hxu]
          · have hv : v ∈ w.support.toFinset := hq v (by simp)
            have hst : (C.adj.induce (w.support.toFinset : Set ℕ)).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
              (hAdj_eq u (hwC hu) v (hwC hv)).mpr huv
            exact hst.reachable.trans (ih (fun z hz => hq z (List.mem_cons_of_mem _ hz)) hv x hxr)
      refine { nonempty := ⟨⟨a, ha⟩⟩, preconnected := fun x y => ?_ }
      have hx := hreach w (fun z hz => List.mem_toFinset.mpr hz) ha x (List.mem_toFinset.mp x.2)
      have hy := hreach w (fun z hz => List.mem_toFinset.mpr hz) ha y (List.mem_toFinset.mp y.2)
      exact hx.symm.trans hy
    have hK1_upd : Function.update (Function.update env.vsEnv vst₀ K₁) vst₁ K₂ vst₀ = K₁ := by
      rw [Function.update_of_ne h01, Function.update_self]
    have hK2_upd : Function.update (Function.update env.vsEnv vst₀ K₁) vst₁ K₂ vst₁ = K₂ :=
      Function.update_self ..
    have hC_upd : Function.update (Function.update env.vsEnv vst₀ K₁) vst₁ K₂ vsComp = env.vsEnv vsComp := by
      rw [Function.update_of_ne h1C.symm, Function.update_of_ne h0C.symm]
    refine ⟨K₁, hK1_sub, K₂, hK2_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sat_vSubsetAt (by simp [hK1_upd, hK1_sub])]; simp only [hK1_upd, hC_upd]; exact hK1C
    · rw [sat_vSubsetAt (by simp [hK2_sub])]; simp only [hK2_upd, hC_upd]; exact hK2C
    · rw [sat_vDisjointAt (by simp [hK1_upd, hK1_sub])]; simp only [hK1_upd, hK2_upd]
      exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
        hdisj v (hw1s v (List.mem_toFinset.mp hv1)) (hw2s v (List.mem_toFinset.mp hv2))
    · rw [sat_vConnectedAt h12 h20 (by simp [hK1_upd, hK1_sub])]; dsimp only; rw [hK1_upd]; exact hK_conn w₁ hK1C
    · rw [sat_vConnectedAt h12 h21 (by simp [hK2_sub])]; dsimp only; rw [hK2_upd]; exact hK_conn w₂ hK2C
    · simp only [hK1_upd, hc0]
      rcases h1ends with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact List.mem_toFinset.mpr (h1 ▸ SimpleGraph.Walk.start_mem_support w₁)
      · exact List.mem_toFinset.mpr (h2 ▸ SimpleGraph.Walk.end_mem_support w₁)
    · simp only [hK1_upd, hc2]
      rcases h1ends with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact List.mem_toFinset.mpr (h2 ▸ SimpleGraph.Walk.end_mem_support w₁)
      · exact List.mem_toFinset.mpr (h1 ▸ SimpleGraph.Walk.start_mem_support w₁)
    · simp only [hK2_upd, hc1]
      rcases h2ends with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact List.mem_toFinset.mpr (h1 ▸ SimpleGraph.Walk.start_mem_support w₂)
      · exact List.mem_toFinset.mpr (h2 ▸ SimpleGraph.Walk.end_mem_support w₂)
    · simp only [hK2_upd, hc3]
      rcases h2ends with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact List.mem_toFinset.mpr (h2 ▸ SimpleGraph.Walk.end_mem_support w₂)
      · exact List.mem_toFinset.mpr (h1 ▸ SimpleGraph.Walk.start_mem_support w₂)

/-! ## Section 4: `vInDiskForm` and `vInDiskExtForm` semantics -/

/-- Under `env.vsEnv (vsPartBase + r * N + c) = PG.Part r c`, `vInDiskForm` holds on `v` iff
`env.vEnv v ∈ W_ws.diskVerts ℓ`. -/
theorem sat_vInDiskForm {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {G_clean : Graph} {q : ℕ} {W : Wall G_clean (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16)}
    {PG : PublicGridData W} {Γ : PlaneGraph} {W_ws : Workspace Γ (2 * q)}
    {vsPartBase ℓ v : ℕ} (hℓ : ℓ < q)
    (hPart_eq : ∀ (r c : Fin (8 * (q + 2))),
      env.vsEnv (vsPartBase + r.1 * (8 * (q + 2)) + c.1) = PG.Part r c)
    (hCell_eq : ∀ (i j : Fin (2 * q)),
      W_ws.cell i j = PG.Part
        ⟨q + 2 + PG.bi.1 * (2 * q + 4) + (i.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bi.2; wr_omega : PG.bi.1 ≤ 2)
          have := i.2; wr_omega⟩
        ⟨q + 2 + PG.bj.1 * (2 * q + 4) + (j.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bj.2; wr_omega : PG.bj.1 ≤ 2)
          have := j.2; wr_omega⟩) :
    (vInDiskForm (numColors := numColors) vsPartBase q PG.bi PG.bj ℓ v).Sat C env ↔
      env.vEnv v ∈ W_ws.diskVerts ℓ := by
  simp only [vInDiskForm, sat_disj, List.mem_map, wsDiskCellVsList, List.mem_flatMap, List.mem_range]
  rw [W_ws.mem_diskVerts_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨di, hdi, dj, hdj, rfl⟩, rfl⟩, hmem⟩
    simp only [MSO2Formula.Sat, wsCellVs] at hmem
    have h1 : PG.bi.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := PG.bi.2; wr_omega)
    have h2 : PG.bj.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := PG.bj.2; wr_omega)
    let i : Fin (2 * q) := ⟨q - 1 - ℓ + di, by wr_omega⟩
    let j : Fin (2 * q) := ⟨q - 1 - ℓ + dj, by wr_omega⟩
    have hci : env.vEnv v ∈ W_ws.cell i j := by
      rw [hCell_eq i j, ← hPart_eq]
      simpa [i, j, Nat.add_assoc] using hmem
    -- Compute exact frame `t ≤ ℓ` containing `(i, j)`!
    have hi_lt : i.1 < 2 * q := i.2
    have hj_lt : j.1 < 2 * q := j.2
    let ti := if i.1 < q then q - 1 - i.1 else i.1 - q
    let tj := if j.1 < q then q - 1 - j.1 else j.1 - q
    let t := max ti tj
    refine ⟨t, by dsimp only [t, ti, tj, i, j]; split_ifs <;> wr_omega, ?_⟩
    rw [W_ws.mem_frameVerts_iff]
    refine ⟨i, j, ⟨by dsimp only [t, ti, tj, i, j]; split_ifs <;> wr_omega, ?_⟩, hci⟩
    rcases le_total ti tj with hle | hle
    · have ht : t = tj := max_eq_right hle
      rw [ht]
      dsimp only [ti, tj] at hle ⊢
      by_cases hi : i.1 < q <;> by_cases hj : j.1 < q <;> simp only [hi, hj, ↓reduceIte] at hle ⊢
      · exact Or.inr (Or.inr (Or.inl ⟨by wr_omega, by wr_omega, by wr_omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by wr_omega, by wr_omega, by wr_omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by wr_omega, by wr_omega, by wr_omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by wr_omega, by wr_omega, by wr_omega⟩))
    · have ht : t = ti := max_eq_left hle
      rw [ht]
      dsimp only [ti, tj] at hle ⊢
      by_cases hi : i.1 < q <;> by_cases hj : j.1 < q <;> simp only [hi, hj, ↓reduceIte] at hle ⊢
      · exact Or.inl ⟨by wr_omega, by wr_omega, by wr_omega⟩
      · exact Or.inl ⟨by wr_omega, by wr_omega, by wr_omega⟩
      · exact Or.inr (Or.inl ⟨by wr_omega, by wr_omega, by wr_omega⟩)
      · exact Or.inr (Or.inl ⟨by wr_omega, by wr_omega, by wr_omega⟩)
  · rintro ⟨t, ht, hfr⟩
    rw [W_ws.mem_frameVerts_iff] at hfr
    obtain ⟨i, j, ⟨_, hside⟩, hvij⟩ := hfr
    have hi_lo : q - 1 - ℓ ≤ i.1 := by
      rcases hside with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> wr_omega
    have hi_hi : i.1 ≤ q + ℓ := by
      rcases hside with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> wr_omega
    have hj_lo : q - 1 - ℓ ≤ j.1 := by
      rcases hside with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> wr_omega
    have hj_hi : j.1 ≤ q + ℓ := by
      rcases hside with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> wr_omega
    refine ⟨.vMem v (wsCellVs vsPartBase q PG.bi PG.bj i.1 j.1),
      ⟨wsCellVs vsPartBase q PG.bi PG.bj i.1 j.1,
        ⟨i.1 - (q - 1 - ℓ), by wr_omega, j.1 - (q - 1 - ℓ), by wr_omega, by
          simp only [show q - 1 - ℓ + (i.1 - (q - 1 - ℓ)) = i.1 by wr_omega,
                     show q - 1 - ℓ + (j.1 - (q - 1 - ℓ)) = j.1 by wr_omega]⟩, rfl⟩, ?_⟩
    simp only [MSO2Formula.Sat, wsCellVs]
    rw [hCell_eq i j] at hvij
    have h1 : PG.bi.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := PG.bi.2; wr_omega)
    have h2 : PG.bj.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := PG.bj.2; wr_omega)
    have hpeq := hPart_eq
      ⟨q + 2 + PG.bi.1 * (2 * q + 4) + (i.1 + 2), by have := i.2; wr_omega⟩
      ⟨q + 2 + PG.bj.1 * (2 * q + 4) + (j.1 + 2), by have := j.2; wr_omega⟩
    have hidx_eq : vsPartBase + (q + 2 + PG.bi.1 * (2 * q + 4) + i.1 + 2) * (8 * (q + 2)) +
        (q + 2 + PG.bj.1 * (2 * q + 4) + j.1 + 2) =
      vsPartBase + (q + 2 + PG.bi.1 * (2 * q + 4) + (i.1 + 2)) * (8 * (q + 2)) +
        (q + 2 + PG.bj.1 * (2 * q + 4) + (j.1 + 2)) := by
      have hi_a : q + 2 + PG.bi.1 * (2 * q + 4) + i.1 + 2 = q + 2 + PG.bi.1 * (2 * q + 4) + (i.1 + 2) := by wr_omega
      have hj_a : q + 2 + PG.bj.1 * (2 * q + 4) + j.1 + 2 = q + 2 + PG.bj.1 * (2 * q + 4) + (j.1 + 2) := by wr_omega
      rw [hi_a, hj_a]
    rw [hidx_eq, hpeq]
    exact hvij

/-- Under the workspace & `FlpszInstance` bridge hypotheses, `vInDiskExtForm` holds on `v` iff
`env.vEnv v ∈ I.diskExtVerts W_ws ℓ`. -/
theorem sat_vInDiskExtForm {numColors : ℕ} {C : ColoredGraph numColors} {env : MSO2Formula.Env}
    {G_clean : Graph} {q : ℕ} {W : Wall G_clean (3 * (8 * (q + 2)) + 16) (3 * (8 * (q + 2)) + 16)}
    {PG : PublicGridData W} {I : FlpszInstance} {W_ws : Workspace I.D.plane (2 * q)}
    {vt₁ vt₂ vst₀ vst₁ vsComp vsZ vsPartBase ℓ v : ℕ}
    (hℓ : ℓ < q)
    (h12 : vt₁ ≠ vt₂) (hS01 : vst₁ ≠ vst₀) (hS0C : vst₀ ≠ vsComp) (hS0Z : vst₀ ≠ vsZ)
    (hS0Part : ∀ r c : Fin (8 * (q + 2)), vst₀ ≠ vsPartBase + r.1 * (8 * (q + 2)) + c.1)
    (hComp_eq : ∀ x, x ∈ env.vsEnv vsComp ↔ x ∈ W.compassVerts)
    (hComp_sub : env.vsEnv vsComp ⊆ Finset.range C.n)
    (hZ_eq : env.vsEnv vsZ = PG.Z)
    (hComp_lt : ∀ x ∈ env.vsEnv vsComp, x < W.compassGraph.n)
    (hAdj_eq : ∀ x ∈ env.vsEnv vsComp, ∀ y ∈ env.vsEnv vsComp,
      C.adj.Adj x y ↔ W.compassGraph.adj.Adj x y)
    (hPart_eq : ∀ (r c : Fin (8 * (q + 2))),
      env.vsEnv (vsPartBase + r.1 * (8 * (q + 2)) + c.1) = PG.Part r c)
    (hCell_eq : ∀ (i j : Fin (2 * q)),
      W_ws.cell i j = PG.Part
        ⟨q + 2 + PG.bi.1 * (2 * q + 4) + (i.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bi.2; wr_omega : PG.bi.1 ≤ 2)
          have := i.2; wr_omega⟩
        ⟨q + 2 + PG.bj.1 * (2 * q + 4) + (j.1 + 2), by
          have := Nat.mul_le_mul_right (2 * q + 4) (by have := PG.bj.2; wr_omega : PG.bj.1 ≤ 2)
          have := j.2; wr_omega⟩)
    (hdiskExt_iff : ∀ x, x ∈ I.diskExtVerts W_ws ℓ ↔
      x ∈ W_ws.diskVerts ℓ ∨
        (x < W.compassGraph.n ∧ x ∈ W.compassVerts ∧ x ∉ PG.Z ∧
          (omittedCompNbrs W.compassGraph PG.Z x).Nonempty ∧
          omittedCompNbrs W.compassGraph PG.Z x ⊆ W_ws.diskVerts ℓ)) :
    (vInDiskExtForm (numColors := numColors) vt₁ vt₂ vst₀ vst₁ vsComp vsZ vsPartBase q PG.bi PG.bj ℓ v).Sat C env ↔
      env.vEnv v ∈ I.diskExtVerts W_ws ℓ := by
  classical
  rw [hdiskExt_iff, vInDiskExtForm, sat_orForm, sat_vInDiskForm hℓ hPart_eq hCell_eq]
  refine or_congr_right ?_
  have hZ_sub : env.vsEnv vsZ ⊆ env.vsEnv vsComp := fun x hx =>
    (hComp_eq x).mpr (PG.hZ_comp x (hZ_eq ▸ hx))
  have hZ_sub_C : env.vsEnv vsZ ⊆ Finset.range C.n := hZ_sub.trans hComp_sub
  simp only [MSO2Formula.Sat]
  constructor
  · rintro ⟨hvC, hvnZ, K, hKsub, hKcomp, hKdisj, hvK, hKconn, hKmax, hKne, hKports⟩
    have hupdC : Function.update env.vsEnv vst₀ K vsComp = env.vsEnv vsComp := Function.update_of_ne hS0C.symm _ _
    have hupdZ : Function.update env.vsEnv vst₀ K vsZ = env.vsEnv vsZ := Function.update_of_ne hS0Z.symm _ _
    have hupdP : ∀ r c : Fin (8 * (q + 2)),
        Function.update env.vsEnv vst₀ K (vsPartBase + r.1 * (8 * (q + 2)) + c.1) = PG.Part r c := fun r c => by
      rw [Function.update_of_ne (hS0Part r c).symm, hPart_eq]
    rw [sat_vSubsetAt (by simp [hKsub])] at hKcomp; simp only [Function.update_self, hupdC] at hKcomp
    rw [sat_vDisjointAt (by simp [hKsub])] at hKdisj; simp only [Function.update_self, hupdZ] at hKdisj
    rw [Function.update_self] at hvK
    rw [sat_vConnectedAt h12 hS01 (by simp [hKsub])] at hKconn; dsimp only at hKconn; rw [Function.update_self] at hKconn
    have hv_lt : env.vEnv v < W.compassGraph.n := hComp_lt _ hvC
    have hvnZ' : env.vEnv v ∉ PG.Z := hZ_eq ▸ hvnZ
    -- Show `K` is the exact omitted component of `env.vEnv v` in `W.compassGraph - PG.Z`,
    -- so `w ∈ omittedCompNbrs W.compassGraph PG.Z (env.vEnv v) ↔ w ∈ PG.Z ∧ ∃ u ∈ K, C.adj.Adj w u`.
    have hK_off : ∀ x ∈ K, x < W.compassGraph.n ∧ x ∉ PG.Z := fun x hx =>
      ⟨hComp_lt x (hKcomp hx), hZ_eq ▸ Finset.disjoint_left.mp hKdisj hx⟩
    have hnbrs_iff : ∀ w, w ∈ omittedCompNbrs W.compassGraph PG.Z (env.vEnv v) ↔
        w ∈ PG.Z ∧ ∃ u ∈ K, C.adj.Adj w u := by
      intro w
      rw [mem_omittedCompNbrs_iff ⟨hv_lt, hvnZ'⟩]
      constructor
      · rintro ⟨hwZ, u, hu, hreach, huw⟩
        have huK : u ∈ K := by
          obtain ⟨p⟩ := hreach
          suffices ∀ {a b : {x | x < W.compassGraph.n ∧ x ∉ PG.Z}}
              (q : (W.compassGraph.adj.induce _).Walk a b), a.1 ∈ K → b.1 ∈ K from this p hvK
          intro a b q
          induction q with
          | nil => exact id
          | @cons x y _ hxy _ ih =>
            intro hxK
            apply ih
            have hyC : y.1 ∈ W.compassVerts := by
              obtain ⟨_, e, he, hj⟩ := hxy
              rw [W.compassGraph_edge_mem_iff] at he
              obtain ⟨_, _, h1, h2⟩ := he
              rcases hj with ⟨_, h⟩ | ⟨h, _⟩
              · dsimp only [Function.Embedding.subtype_apply] at h; exact h ▸ h2
              · dsimp only [Function.Embedding.subtype_apply] at h; exact h ▸ h1
            have hyComp : y.1 ∈ env.vsEnv vsComp := (hComp_eq y.1).mpr hyC
            by_contra hynK
            apply hKmax
            refine ⟨x.1, Finset.mem_range.mp (hKsub hxK), y.1, Finset.mem_range.mp (hComp_sub hyComp),
              by simp [Function.update_of_ne h12, hxK], by simp [hupdC, hyComp], by simp [hupdZ, hZ_eq, y.2.2],
              by simp [hynK], ?_⟩
            rw [sat_adj']; simp only [Function.update_self, Function.update_of_ne h12]
            exact (hAdj_eq x.1 (hKcomp hxK) y.1 hyComp).mpr hxy
        exact ⟨hwZ, u, huK, ((hAdj_eq u (hKcomp huK) w ((hComp_eq w).mpr (PG.hZ_comp w hwZ))).mpr huw).symm⟩
      · rintro ⟨hwZ, u, huK, hwu⟩
        obtain ⟨p⟩ := hKconn.preconnected ⟨env.vEnv v, hvK⟩ ⟨u, huK⟩
        have hreach : (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ PG.Z}).Reachable
            ⟨env.vEnv v, hv_lt, hvnZ'⟩ ⟨u, hK_off u huK⟩ := by
          suffices ∀ {a b : (K : Set ℕ)} (q : (C.adj.induce (K : Set ℕ)).Walk a b),
              (W.compassGraph.adj.induce {x | x < W.compassGraph.n ∧ x ∉ PG.Z}).Reachable
                ⟨a.1, hK_off a.1 a.2⟩ ⟨b.1, hK_off b.1 b.2⟩ from this p
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y _ hxy _ ih =>
            have hxy' : W.compassGraph.adj.Adj x.1 y.1 := (hAdj_eq x.1 (hKcomp x.2) y.1 (hKcomp y.2)).mp hxy
            exact (show (W.compassGraph.adj.induce _).Adj ⟨x.1, hK_off x.1 x.2⟩ ⟨y.1, hK_off y.1 y.2⟩ from hxy').reachable.trans ih
        exact ⟨hwZ, u, hK_off u huK, hreach,
          ((hAdj_eq w ((hComp_eq w).mpr (PG.hZ_comp w hwZ)) u (hKcomp huK)).mp hwu).symm⟩
    refine ⟨hv_lt, (hComp_eq _).mp hvC, hvnZ', ?_, ?_⟩
    · obtain ⟨w, _, hwZ, hadj⟩ := hKne
      rw [hupdZ, Function.update_self, hZ_eq] at hwZ
      rw [sat_vAdjSetAt h12.symm (by simp [hKsub])] at hadj; simp only [Function.update_self] at hadj
      exact ⟨w, (hnbrs_iff w).mpr ⟨hwZ, hadj⟩⟩
    · intro w hw
      obtain ⟨hwZ, hadj⟩ := (hnbrs_iff w).mp hw
      have hw_lt : w < C.n := Finset.mem_range.mp (hZ_sub_C (hZ_eq.symm ▸ hwZ))
      rw [sat_allV] at hKports
      have h1 := hKports w hw_lt
      rw [sat_impForm] at h1
      simp only [MSO2Formula.Sat, hupdZ, Function.update_self, hZ_eq] at h1
      have h2 := h1 ⟨hwZ, by
        rw [sat_vAdjSetAt h12.symm (by simp [hKsub])]; simp only [Function.update_self]; exact hadj⟩
      rw [sat_vInDiskForm hℓ hupdP hCell_eq] at h2
      simpa using h2
  · rintro ⟨hvlt, hvC, hvnZ, ⟨w₀, hw₀⟩, hsub_disk⟩
    let K : Finset ℕ := (env.vsEnv vsComp).filter fun x =>
      ∃ hx : x < W.compassGraph.n ∧ x ∉ PG.Z,
        (W.compassGraph.adj.induce {y | y < W.compassGraph.n ∧ y ∉ PG.Z}).Reachable ⟨env.vEnv v, hvlt, hvnZ⟩ ⟨x, hx⟩
    have hKcomp : K ⊆ env.vsEnv vsComp := Finset.filter_subset _ _
    have hKsub : K ⊆ Finset.range C.n := hKcomp.trans hComp_sub
    have hK_iff : ∀ x, x ∈ K ↔ x ∈ env.vsEnv vsComp ∧ ∃ hx : x < W.compassGraph.n ∧ x ∉ PG.Z,
        (W.compassGraph.adj.induce {y | y < W.compassGraph.n ∧ y ∉ PG.Z}).Reachable ⟨env.vEnv v, hvlt, hvnZ⟩ ⟨x, hx⟩ :=
      fun x => by simp [K]
    have hvK : env.vEnv v ∈ K := (hK_iff _).mpr ⟨(hComp_eq _).mpr hvC, ⟨hvlt, hvnZ⟩, SimpleGraph.Reachable.refl _⟩
    have hKconn : (C.adj.induce (K : Set ℕ)).Connected := by
      refine { nonempty := ⟨⟨env.vEnv v, hvK⟩⟩, preconnected := fun a b => ?_ }
      have hreach_K : ∀ x : (K : Set ℕ), (C.adj.induce (K : Set ℕ)).Reachable ⟨env.vEnv v, hvK⟩ x := by
        intro x
        obtain ⟨_, hx, hr⟩ := (hK_iff x.1).mp x.2
        obtain ⟨p⟩ := hr
        suffices ∀ {s t : {y | y < W.compassGraph.n ∧ y ∉ PG.Z}}
            (q : (W.compassGraph.adj.induce _).Walk s t) (hs : s.1 ∈ K),
            (∀ z : {y | y < W.compassGraph.n ∧ y ∉ PG.Z},
              (W.compassGraph.adj.induce _).Reachable s z → z.1 ∈ env.vsEnv vsComp → z.1 ∈ K) →
            ∀ (ht : t.1 ∈ K), (C.adj.induce (K : Set ℕ)).Reachable ⟨s.1, hs⟩ ⟨t.1, ht⟩ from
          this p hvK (fun z hz hzC => (hK_iff z.1).mpr ⟨hzC, z.2, hz⟩) x.2
        intro s t q
        induction q with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons c d _ hcd _ ih =>
          intro hcK hcl htK
          have hdComp : d.1 ∈ env.vsEnv vsComp := by
            rw [hComp_eq]
            obtain ⟨_, e, he, hj⟩ := hcd
            rw [W.compassGraph_edge_mem_iff] at he
            obtain ⟨_, _, h1, h2⟩ := he
            rcases hj with ⟨_, h⟩ | ⟨h, _⟩
            · dsimp only [Function.Embedding.subtype_apply] at h; exact h ▸ h2
            · dsimp only [Function.Embedding.subtype_apply] at h; exact h ▸ h1
          have hdK : d.1 ∈ K := hcl d (show (W.compassGraph.adj.induce _).Adj c d from hcd).reachable hdComp
          have hstep : (C.adj.induce (K : Set ℕ)).Adj ⟨c.1, hcK⟩ ⟨d.1, hdK⟩ :=
            (hAdj_eq c.1 (hKcomp hcK) d.1 hdComp).mpr hcd
          exact hstep.reachable.trans (ih hdK (fun z hz => hcl z ((show (W.compassGraph.adj.induce _).Adj c d from hcd).reachable.trans hz)) htK)
      exact (hreach_K a).symm.trans (hreach_K b)
    have hupdC : Function.update env.vsEnv vst₀ K vsComp = env.vsEnv vsComp := Function.update_of_ne hS0C.symm _ _
    have hupdZ : Function.update env.vsEnv vst₀ K vsZ = env.vsEnv vsZ := Function.update_of_ne hS0Z.symm _ _
    have hupdP : ∀ r c : Fin (8 * (q + 2)),
        Function.update env.vsEnv vst₀ K (vsPartBase + r.1 * (8 * (q + 2)) + c.1) = PG.Part r c := fun r c => by
      rw [Function.update_of_ne (hS0Part r c).symm, hPart_eq]
    refine ⟨(hComp_eq _).mpr hvC, hZ_eq.symm ▸ hvnZ, K, hKsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sat_vSubsetAt (by simp [hKsub])]; simp only [Function.update_self, hupdC]; exact hKcomp
    · rw [sat_vDisjointAt (by simp [hKsub])]; simp only [Function.update_self, hupdZ, hZ_eq]
      exact Finset.disjoint_left.mpr fun x hx => ((hK_iff x).mp hx).2.choose.2
    · rw [Function.update_self]; exact hvK
    · rw [sat_vConnectedAt h12 hS01 (by simp [hKsub])]; dsimp only; rw [Function.update_self]; exact hKconn
    · rintro ⟨x, _, y, _, hxK, hyC, hynZ, hynK, hxy⟩
      simp only [Function.update_self, hupdC, hupdZ, hZ_eq, sat_adj', Function.update_of_ne h12] at hxK hyC hynZ hynK hxy
      obtain ⟨_, hx_off, hrx⟩ := (hK_iff x).mp hxK
      have hxy' : W.compassGraph.adj.Adj x y := (hAdj_eq x (hKcomp hxK) y hyC).mp hxy
      have hy_off : y < W.compassGraph.n ∧ y ∉ PG.Z := ⟨hComp_lt y hyC, hynZ⟩
      exact hynK ((hK_iff y).mpr ⟨hyC, hy_off, hrx.trans (show (W.compassGraph.adj.induce _).Adj ⟨x, hx_off⟩ ⟨y, hy_off⟩ from hxy').reachable⟩)
    · obtain ⟨hw0Z, u₀, hu0, hr0, hu0w0⟩ := (mem_omittedCompNbrs_iff ⟨hvlt, hvnZ⟩).mp hw₀
      have hu0C : u₀ ∈ env.vsEnv vsComp := by
        rw [hComp_eq]
        obtain ⟨_, e, he, hj⟩ := hu0w0
        rw [W.compassGraph_edge_mem_iff] at he
        obtain ⟨_, _, h1, h2⟩ := he
        rcases hj with ⟨h, _⟩ | ⟨_, h⟩; exact h ▸ h1; exact h ▸ h2
      have hu0K : u₀ ∈ K := (hK_iff u₀).mpr ⟨hu0C, hu0, hr0⟩
      refine ⟨w₀, Finset.mem_range.mp (hZ_sub_C (hZ_eq.symm ▸ hw0Z)), by simp [hupdZ, hZ_eq, hw0Z], ?_⟩
      rw [sat_vAdjSetAt h12.symm (by simp [hKsub])]; simp only [Function.update_self]
      exact ⟨u₀, hu0K, ((hAdj_eq u₀ hu0C w₀ ((hComp_eq w₀).mpr (PG.hZ_comp w₀ hw0Z))).mpr hu0w0).symm⟩
    · rw [sat_allV]
      intro w _
      rw [sat_impForm]
      rintro ⟨hwZ, hadj⟩
      simp only [MSO2Formula.Sat, hupdZ, Function.update_self, hZ_eq] at hwZ
      rw [sat_vAdjSetAt h12.symm (by simp [hKsub])] at hadj; simp only [Function.update_self] at hadj
      obtain ⟨u, huK, hwu⟩ := hadj
      obtain ⟨_, hu_off, hru⟩ := (hK_iff u).mp huK
      have hwn : w ∈ omittedCompNbrs W.compassGraph PG.Z (env.vEnv v) :=
        (mem_omittedCompNbrs_iff ⟨hvlt, hvnZ⟩).mpr ⟨hwZ, u, hu_off, hru,
          ((hAdj_eq w ((hComp_eq w).mpr (PG.hZ_comp w hwZ)) u (hKcomp huK)).mp hwu).symm⟩
      rw [sat_vInDiskForm hℓ hupdP hCell_eq]
      simpa using hsub_disk hwn

end

end FolioApexMso

end MinorDecomp

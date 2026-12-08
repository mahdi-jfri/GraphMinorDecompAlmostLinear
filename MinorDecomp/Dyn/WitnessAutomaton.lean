module

public import MinorDecomp.Dyn.Automata
public import MinorDecomp.Dyn.Interface
public import MinorDecomp.Mso.TreeDecompEncode
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
import MinorDecomp.Wram.FastArithHook

/-!
# Witness Automaton and MSO₂ Bridge (`[KPS, Claim B.2]`)

This file formalizes the witness automaton of the dynamic bounded-treewidth MSO₂ data structure:

1. **Graph & Formula Bridge (`Dyn.ColoredGraph` / `Dyn.MSO2Formula` → `Mso.LabelledGraph` / `Mso.Formula`):**
   - `ColoredGraph.colorMask`, `ColoredGraph.toGraph`, `ColoredGraph.toLabelledGraph`:
     encodes a `numColors`-vertex-colored simple graph `G` as a valid `(2 ^ numColors, 1)`-labelled
     `MinorDecomp.Mso.LabelledGraph` with edge correspondence `edgeOfFin`.
   - `MSO2Formula.toMsoFormula`, `MSO2Formula.toMsoQuery`:
     computable translation from `MinorDecomp.Dyn.MSO2Formula numColors` into the typed de Bruijn
     `MinorDecomp.Mso.Formula (2 ^ numColors) 1`, with the exact semantic equivalence
     `toMsoQuery_satisfies_iff` for one-free-vertex queries `φ(x)`.
2. **Witness Automaton (`[KPS, Claim B.2]`):**
   - `WitnessState`, `witnessDTA` (the DTA `Mso.queryDTA ℓ (toMsoQuery φ)` of the query), and the
     transition and leaf maps `witnessTransOrderedOf` and `witnessInitOf` of the witness
     automaton, built over canonical greedy `(ℓ + 1)`-colored binary tree encodings
     (`Mso.BagEncoding`). `HornerWitness.lean` puts them together as `hornerWitnessAutomaton`.
   - `extractWitness`: reads the minimum satisfying vertex `a < G.n` (or `none`) from the root state.
   - `subTree_validTreeEncoding`: the tree encoding of every binary width-`≤ ℓ` boundaried tree
     decomposition of `G` is valid. This is the main step of the correctness theorem
     `horner_claim_B_2`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open MinorDecomp.Mso

/-! ## Section 1: Bridge from `Dyn.ColoredGraph` to `Mso.LabelledGraph` -/

section GraphBridge

/-- Pack a Boolean vector `Fin k → Bool` into a bitmask `< 2 ^ k`. -/
def packColorBits : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * packColorBits (fun i => f i.succ)

lemma packColorBits_lt : {k : ℕ} → (f : Fin k → Bool) → packColorBits f < 2 ^ k
  | 0, _ => by simp [packColorBits]
  | k + 1, f => by
    have ih := packColorBits_lt (fun i : Fin k => f i.succ)
    simp only [packColorBits, Nat.pow_succ]
    split_ifs <;> omega

lemma testBit_packColorBits : {k : ℕ} → (f : Fin k → Bool) → (c : Fin k) →
    (packColorBits f).testBit c.1 = f c
  | 0, _, c => Fin.elim0 c
  | k + 1, f, c => by
    refine Fin.cases ?_ ?_ c
    · simp only [Fin.val_zero, packColorBits, Nat.testBit_zero]
      cases h0 : f 0 <;> simp
    · intro i
      simp only [Fin.val_succ, packColorBits, Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * packColorBits (fun j : Fin k => f j.succ)) / 2 =
          packColorBits (fun j : Fin k => f j.succ) := by
        cases f 0 <;> simp [Nat.add_mul_div_left]
      rw [hdiv]
      exact testBit_packColorBits (fun j : Fin k => f j.succ) i

namespace ColoredGraph

variable {numColors : ℕ}

/-- Bitmask encoding the set of colours of vertex `v` in `G`. -/
def colorMask (G : ColoredGraph numColors) (v : ℕ) : Fin (2 ^ numColors) :=
  ⟨packColorBits (fun c : Fin numColors => decide (v ∈ G.color c)), packColorBits_lt _⟩

lemma testBit_colorMask (G : ColoredGraph numColors) (v : ℕ) (c : Fin numColors) :
    (G.colorMask v).1.testBit c.1 = true ↔ v ∈ G.color c := by
  simp [colorMask, testBit_packColorBits]

/-- Canonical `MinorDecomp.Graph` realizing a `ColoredGraph numColors`, listing each undirected
edge `{u, v}` once with `u < v`. -/
def toGraph (G : ColoredGraph numColors) : Graph where
  n := G.n
  edges :=
    (List.range G.n).flatMap fun u =>
      ((List.range G.n).filter fun v => decide (u < v ∧ s(u, v) ∈ G.edges)).map fun v => (u, v)

lemma mem_toGraph_edges (G : ColoredGraph numColors) (e : ℕ × ℕ) :
    e ∈ G.toGraph.edges ↔ e.1 < G.n ∧ e.2 < G.n ∧ e.1 < e.2 ∧ s(e.1, e.2) ∈ G.edges := by
  rcases e with ⟨u, v⟩
  simp only [toGraph, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hmem⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab, hmem⟩
  · rintro ⟨hu, hv, huv, hmem⟩
    exact ⟨u, hu, v, ⟨hv, huv, hmem⟩, rfl, rfl⟩

lemma toGraph_edges_nodup (G : ColoredGraph numColors) : G.toGraph.edges.Nodup := by
  unfold toGraph
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro u _
    exact (List.nodup_range.filter _).map (fun _ _ h => (Prod.mk.inj h).2)
  · exact List.nodup_range.pairwise_of_forall_ne fun u _ v _ huv => by
      intro p hp1 hp2
      simp only [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, hEq⟩
      exact huv (Prod.mk.inj hEq).1.symm

lemma toGraph_isValid (G : ColoredGraph numColors) : G.toGraph.IsValid := by
  intro e he
  have h := (mem_toGraph_edges G e).mp he
  exact ⟨h.1, h.2.1⟩

lemma toGraph_adj (G : ColoredGraph numColors) : G.toGraph.adj = G.adj := by
  ext u v
  simp only [Graph.adj, ColoredGraph.adj, Joins]
  constructor
  · rintro ⟨hne, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne, ((mem_toGraph_edges G e).mp he).2.2.2⟩
    · exact ⟨hne, Sym2.eq_swap ▸ ((mem_toGraph_edges G e).mp he).2.2.2⟩
  · rintro ⟨hne, he⟩
    have hv := (G.edges_valid s(u, v) he).2
    have hu : u < G.n := hv u (by simp)
    have hv' : v < G.n := hv v (by simp)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨hne, (u, v), (mem_toGraph_edges G (u, v)).mpr ⟨hu, hv', hlt, he⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (v, u), (mem_toGraph_edges G (v, u)).mpr ⟨hv', hu, hgt, Sym2.eq_swap ▸ he⟩,
        Or.inr ⟨rfl, rfl⟩⟩

/-- Canonical undirected edge corresponding to edge index `j : Fin G.toGraph.m`. -/
def edgeOfFin (G : ColoredGraph numColors) (j : Fin G.toGraph.m) : Sym2 ℕ :=
  s((G.toGraph.edge j).1, (G.toGraph.edge j).2)

lemma edgeOfFin_lt (G : ColoredGraph numColors) (j : Fin G.toGraph.m) :
    (G.toGraph.edge j).1 < (G.toGraph.edge j).2 :=
  ((mem_toGraph_edges G (G.toGraph.edge j)).mp (List.getElem_mem j.2)).2.2.1

lemma edgeOfFin_mem (G : ColoredGraph numColors) (j : Fin G.toGraph.m) :
    G.edgeOfFin j ∈ G.edges :=
  ((mem_toGraph_edges G (G.toGraph.edge j)).mp (List.getElem_mem j.2)).2.2.2

lemma edgeOfFin_injective (G : ColoredGraph numColors) :
    Function.Injective G.edgeOfFin := by
  intro j₁ j₂ hEq
  have h1 := edgeOfFin_lt G j₁
  have h2 := edgeOfFin_lt G j₂
  have hp : G.toGraph.edge j₁ = G.toGraph.edge j₂ := by
    rcases Sym2.eq_iff.mp hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · omega
  exact Fin.ext ((List.Nodup.getElem_inj_iff (toGraph_edges_nodup G)).mp hp)

lemma edgeOfFin_surjective (G : ColoredGraph numColors) {e : Sym2 ℕ} (he : e ∈ G.edges) :
    ∃ j : Fin G.toGraph.m, G.edgeOfFin j = e := by
  induction e using Sym2.ind with
  | _ u v =>
    have ⟨hnd, hlt⟩ := G.edges_valid s(u, v) he
    have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hu : u < G.n := hlt u (by simp)
    have hv : v < G.n := hlt v (by simp)
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · have hmem : (u, v) ∈ G.toGraph.edges := (mem_toGraph_edges G (u, v)).mpr ⟨hu, hv, h1, he⟩
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      refine ⟨⟨j, hj⟩, ?_⟩
      change s((G.toGraph.edges[j]'hj).1, (G.toGraph.edges[j]'hj).2) = s(u, v)
      rw [hget]
    · have hmem : (v, u) ∈ G.toGraph.edges :=
        (mem_toGraph_edges G (v, u)).mpr ⟨hv, hu, h2, Sym2.eq_swap ▸ he⟩
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      refine ⟨⟨j, hj⟩, ?_⟩
      change s((G.toGraph.edges[j]'hj).1, (G.toGraph.edges[j]'hj).2) = s(u, v)
      rw [hget, Sym2.eq_swap]

lemma mem_edgeOfFin_iff (G : ColoredGraph numColors) (v : ℕ) (j : Fin G.toGraph.m) :
    v ∈ G.edgeOfFin j ↔ (G.toGraph.edge j).1 = v ∨ (G.toGraph.edge j).2 = v := by
  simp only [edgeOfFin, Sym2.mem_iff]
  tauto

/-- Conversion of `G : ColoredGraph numColors` to a `(2 ^ numColors, 1)`-labelled graph. -/
def toLabelledGraph (G : ColoredGraph numColors) : Mso.LabelledGraph where
  graph := G.toGraph
  vLabel := (List.range G.n).map fun v => (G.colorMask v).1
  eLabel := List.replicate G.toGraph.m 0

lemma toLabelledGraph_isValid (G : ColoredGraph numColors) :
    G.toLabelledGraph.IsValid (2 ^ numColors) 1 := by
  refine ⟨G.toGraph_isValid, by simp [toLabelledGraph, toGraph], by simp [toLabelledGraph], ?_, ?_⟩
  · intro c hc
    simp only [toLabelledGraph, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨v, _, rfl⟩
    exact (G.colorMask v).2
  · intro c hc
    simp only [toLabelledGraph, List.mem_replicate] at hc
    omega

end ColoredGraph

end GraphBridge

/-! ## Section 2: Bridge from `Dyn.MSO2Formula` to `Mso.Formula` -/

section FormulaBridge

/-- Finite disjunction of `Mso.Formula`s. -/
def formulaBigOr {lv le nv ne nV nE : ℕ} :
    List (Mso.Formula lv le nv ne nV nE) → Mso.Formula lv le nv ne nV nE
  | [] => .bot
  | φ :: fs => Mso.Formula.or φ (formulaBigOr fs)

lemma sat_formulaBigOr {lv le nv ne nV nE : ℕ} {L : Mso.LabelledGraph}
    {ρ : Mso.Env nv ne nV nE} (fs : List (Mso.Formula lv le nv ne nV nE)) :
    (formulaBigOr fs).Sat L ρ ↔ ∃ φ ∈ fs, φ.Sat L ρ := by
  induction fs with
  | nil => simp [formulaBigOr, Mso.Formula.Sat]
  | cons φ fs ih =>
    simp only [formulaBigOr, Mso.Formula.sat_or, ih, List.mem_cons, exists_eq_or_imp]

/-- Variable-name lookup context mapping de Bruijn indices of `Mso.Formula` back to `ℕ` names of
`Dyn.MSO2Formula`. Set slots are `Option ℕ` so unnamed query variables (like `X_0` in `toMsoQuery`)
never collide with named variables inside the formula. -/
structure VarCtx (nv ne nV nE : ℕ) where
  vName : Fin nv → ℕ
  eName : Fin ne → ℕ
  vsName : Fin nV → Option ℕ
  esName : Fin nE → Option ℕ

namespace VarCtx

def pushV {nv ne nV nE : ℕ} (ctx : VarCtx nv ne nV nE) (x : ℕ) : VarCtx (nv + 1) ne nV nE where
  vName := Fin.cons x ctx.vName
  eName := ctx.eName
  vsName := ctx.vsName
  esName := ctx.esName

def pushE {nv ne nV nE : ℕ} (ctx : VarCtx nv ne nV nE) (e : ℕ) : VarCtx nv (ne + 1) nV nE where
  vName := ctx.vName
  eName := Fin.cons e ctx.eName
  vsName := ctx.vsName
  esName := ctx.esName

def pushVS {nv ne nV nE : ℕ} (ctx : VarCtx nv ne nV nE) (X : ℕ) : VarCtx nv ne (nV + 1) nE where
  vName := ctx.vName
  eName := ctx.eName
  vsName := Fin.cons (some X) ctx.vsName
  esName := ctx.esName

def pushES {nv ne nV nE : ℕ} (ctx : VarCtx nv ne nV nE) (Y : ℕ) : VarCtx nv ne nV (nE + 1) where
  vName := ctx.vName
  eName := ctx.eName
  vsName := ctx.vsName
  esName := Fin.cons (some Y) ctx.esName

def findNat {n : ℕ} (f : Fin n → ℕ) (x : ℕ) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (f i = x)

def findOptNat {n : ℕ} (f : Fin n → Option ℕ) (x : ℕ) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (f i = some x)

lemma findNat_cons {n : ℕ} (x y : ℕ) (f : Fin n → ℕ) :
    findNat (Fin.cons x f) y = if x = y then some 0 else (findNat f y).map Fin.succ := by
  unfold findNat
  rw [List.finRange_succ, List.find?_cons]
  simp only [Fin.cons_zero]
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, decide_false, ↓reduceIte]
    rw [List.find?_map]
    congr 1

lemma findOptNat_cons {n : ℕ} (x : Option ℕ) (y : ℕ) (f : Fin n → Option ℕ) :
    findOptNat (Fin.cons x f) y = if x = some y then some 0 else (findOptNat f y).map Fin.succ := by
  unfold findOptNat
  rw [List.finRange_succ, List.find?_cons]
  simp only [Fin.cons_zero]
  by_cases hxy : x = some y
  · simp [hxy]
  · simp only [hxy, decide_false, ↓reduceIte]
    rw [List.find?_map]
    congr 1

lemma findNat_isSome_of_exists {n : ℕ} {f : Fin n → ℕ} {x : ℕ}
    (hex : ∃ i : Fin n, f i = x) : ∃ i : Fin n, findNat f x = some i := by
  obtain ⟨j, hj⟩ := hex
  cases h : findNat f x with
  | none =>
    exfalso
    have := List.find?_eq_none.mp h j (List.mem_finRange j)
    simp [hj] at this
  | some i => exact ⟨i, rfl⟩

lemma findOptNat_isSome_of_exists {n : ℕ} {f : Fin n → Option ℕ} {x : ℕ}
    (hex : ∃ i : Fin n, f i = some x) : ∃ i : Fin n, findOptNat f x = some i := by
  obtain ⟨j, hj⟩ := hex
  cases h : findOptNat f x with
  | none =>
    exfalso
    have := List.find?_eq_none.mp h j (List.mem_finRange j)
    simp [hj] at this
  | some i => exact ⟨i, rfl⟩

/-- Context covers all free variables of `φ`. -/
def Covers {numColors nv ne nV nE : ℕ} (ctx : VarCtx nv ne nV nE) (φ : MSO2Formula numColors) :
    Prop :=
  let f := φ.freeVars
  (∀ x ∈ f.1, ∃ i : Fin nv, ctx.vName i = x) ∧
  (∀ e ∈ f.2.1, ∃ i : Fin ne, ctx.eName i = e) ∧
  (∀ X ∈ f.2.2.1, ∃ i : Fin nV, ctx.vsName i = some X) ∧
  (∀ Y ∈ f.2.2.2, ∃ i : Fin nE, ctx.esName i = some Y)

/-- Compatibility between a `Dyn.MSO2Formula.Env` and an `Mso.Env` on the active (innermost)
bindings of `ctx` over `G`. -/
def EnvRel {numColors nv ne nV nE : ℕ} (G : ColoredGraph numColors) (ctx : VarCtx nv ne nV nE)
    (env : MSO2Formula.Env) (ρ : Mso.Env nv ne nV nE) : Prop :=
  (∀ x i, findNat ctx.vName x = some i → ρ.v i = env.vEnv x ∧ ρ.v i < G.n) ∧
  (∀ e i, findNat ctx.eName e = some i →
    ∃ h : ρ.e i < G.toGraph.m, G.edgeOfFin ⟨ρ.e i, h⟩ = env.eEnv e) ∧
  (∀ X i, findOptNat ctx.vsName X = some i → ρ.V i = env.vsEnv X) ∧
  (∀ Y i, findOptNat ctx.esName Y = some i →
    ∀ j : Fin G.toGraph.m, j.1 ∈ ρ.E i ↔ G.edgeOfFin j ∈ env.esEnv Y)

lemma EnvRel.pushV {numColors nv ne nV nE : ℕ} {G : ColoredGraph numColors}
    {ctx : VarCtx nv ne nV nE} {env : MSO2Formula.Env} {ρ : Mso.Env nv ne nV nE}
    (hrel : EnvRel G ctx env ρ) (x u : ℕ) (hu : u < G.n) :
    EnvRel G (ctx.pushV x) { env with vEnv := Function.update env.vEnv x u } (ρ.consV u) := by
  refine ⟨?_, hrel.2.1, hrel.2.2.1, hrel.2.2.2⟩
  intro y i hi
  dsimp only [VarCtx.pushV] at hi
  rw [findNat_cons] at hi
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Option.some.injEq] at hi
    subst hi
    simp [Mso.Env.consV, hu]
  · simp only [hxy, ↓reduceIte, Option.map_eq_some_iff] at hi
    rcases hi with ⟨j, hj, rfl⟩
    simp only [Mso.Env.consV, Fin.cons_succ, Function.update_of_ne (Ne.symm hxy)]
    exact hrel.1 y j hj

lemma EnvRel.pushE {numColors nv ne nV nE : ℕ} {G : ColoredGraph numColors}
    {ctx : VarCtx nv ne nV nE} {env : MSO2Formula.Env} {ρ : Mso.Env nv ne nV nE}
    (hrel : EnvRel G ctx env ρ) (e : ℕ) (j : Fin G.toGraph.m) :
    EnvRel G (ctx.pushE e) { env with eEnv := Function.update env.eEnv e (G.edgeOfFin j) }
      (ρ.consE j.1) := by
  refine ⟨hrel.1, ?_, hrel.2.2.1, hrel.2.2.2⟩
  intro e' i hi
  dsimp only [VarCtx.pushE] at hi
  rw [findNat_cons] at hi
  by_cases hee' : e = e'
  · subst hee'
    simp only [↓reduceIte, Option.some.injEq] at hi
    subst hi
    exact ⟨j.2, by simp [Mso.Env.consE]⟩
  · simp only [hee', ↓reduceIte, Option.map_eq_some_iff] at hi
    rcases hi with ⟨k, hk, rfl⟩
    simp only [Mso.Env.consE, Fin.cons_succ, Function.update_of_ne (Ne.symm hee')]
    exact hrel.2.1 e' k hk

lemma EnvRel.pushVS {numColors nv ne nV nE : ℕ} {G : ColoredGraph numColors}
    {ctx : VarCtx nv ne nV nE} {env : MSO2Formula.Env} {ρ : Mso.Env nv ne nV nE}
    (hrel : EnvRel G ctx env ρ) (X : ℕ) (S : Finset ℕ) :
    EnvRel G (ctx.pushVS X) { env with vsEnv := Function.update env.vsEnv X S } (ρ.consVS S) := by
  refine ⟨hrel.1, hrel.2.1, ?_, hrel.2.2.2⟩
  intro X' i hi
  dsimp only [VarCtx.pushVS] at hi
  rw [findOptNat_cons] at hi
  by_cases hXX' : X = X'
  · subst hXX'
    simp only [↓reduceIte, Option.some.injEq] at hi
    subst hi
    simp [Mso.Env.consVS]
  · have hne : (some X : Option ℕ) ≠ some X' := fun h => hXX' (Option.some.inj h)
    simp only [hne, ↓reduceIte, Option.map_eq_some_iff] at hi
    rcases hi with ⟨k, hk, rfl⟩
    simp only [Mso.Env.consVS, Fin.cons_succ, Function.update_of_ne (Ne.symm hXX')]
    exact hrel.2.2.1 X' k hk

lemma EnvRel.pushES {numColors nv ne nV nE : ℕ} {G : ColoredGraph numColors}
    {ctx : VarCtx nv ne nV nE} {env : MSO2Formula.Env} {ρ : Mso.Env nv ne nV nE}
    (hrel : EnvRel G ctx env ρ) (Y : ℕ) (S : Finset ℕ) (E : Finset (Sym2 ℕ))
    (hSE : ∀ j : Fin G.toGraph.m, j.1 ∈ S ↔ G.edgeOfFin j ∈ E) :
    EnvRel G (ctx.pushES Y) { env with esEnv := Function.update env.esEnv Y E } (ρ.consES S) := by
  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, ?_⟩
  intro Y' i hi
  dsimp only [VarCtx.pushES] at hi
  rw [findOptNat_cons] at hi
  by_cases hYY' : Y = Y'
  · subst hYY'
    simp only [↓reduceIte, Option.some.injEq] at hi
    subst hi
    simpa [Mso.Env.consES] using hSE
  · have hne : (some Y : Option ℕ) ≠ some Y' := fun h => hYY' (Option.some.inj h)
    simp only [hne, ↓reduceIte, Option.map_eq_some_iff] at hi
    rcases hi with ⟨k, hk, rfl⟩
    simp only [Mso.Env.consES, Fin.cons_succ, Function.update_of_ne (Ne.symm hYY')]
    exact hrel.2.2.2 Y' k hk

end VarCtx

namespace MSO2Formula

/-- Computable translation from `Dyn.MSO2Formula numColors` to `Mso.Formula (2 ^ numColors) 1`. -/
def toMsoFormula {numColors nv ne nV nE : ℕ} (ctx : VarCtx nv ne nV nE) :
    MSO2Formula numColors → Mso.Formula (2 ^ numColors) 1 nv ne nV nE
  | .bot => .bot
  | .vEq x y =>
    match VarCtx.findNat ctx.vName x, VarCtx.findNat ctx.vName y with
    | some ix, some iy => .vEq ix iy
    | _, _ => .bot
  | .eEq e₁ e₂ =>
    match VarCtx.findNat ctx.eName e₁, VarCtx.findNat ctx.eName e₂ with
    | some i₁, some i₂ => .eEq i₁ i₂
    | _, _ => .bot
  | .inc x e =>
    match VarCtx.findNat ctx.vName x, VarCtx.findNat ctx.eName e with
    | some ix, some ie => .inc ix ie
    | _, _ => .bot
  | .vMem x X =>
    match VarCtx.findNat ctx.vName x, VarCtx.findOptNat ctx.vsName X with
    | some ix, some iX => .vMem ix iX
    | _, _ => .bot
  | .eMem e Y =>
    match VarCtx.findNat ctx.eName e, VarCtx.findOptNat ctx.esName Y with
    | some ie, some iY => .eMem ie iY
    | _, _ => .bot
  | .col c x =>
    match VarCtx.findNat ctx.vName x with
    | some ix =>
      formulaBigOr ((List.finRange (2 ^ numColors)).filterMap fun lbl =>
        if lbl.1.testBit c.1 then some (.vLab lbl ix) else none)
    | none => .bot
  | .neg φ => .neg (toMsoFormula ctx φ)
  | .and φ₁ φ₂ => .and (toMsoFormula ctx φ₁) (toMsoFormula ctx φ₂)
  | .existsV x φ => .exV (toMsoFormula (ctx.pushV x) φ)
  | .existsE e φ => .exE (toMsoFormula (ctx.pushE e) φ)
  | .existsVS X φ => .exVS (toMsoFormula (ctx.pushVS X) φ)
  | .existsES Y φ => .exES (toMsoFormula (ctx.pushES Y) φ)

theorem toMsoFormula_sat_iff {numColors : ℕ} (G : ColoredGraph numColors)
    (φ : MSO2Formula numColors) :
    ∀ {nv ne nV nE : ℕ} (ctx : VarCtx nv ne nV nE) (env : MSO2Formula.Env)
      (ρ : Mso.Env nv ne nV nE),
      ctx.Covers φ → ctx.EnvRel G env ρ →
      ((toMsoFormula ctx φ).Sat G.toLabelledGraph ρ ↔ φ.Sat G env) := by
  induction φ with
  | bot =>
    intro _ _ _ _ _ _ _ _ _
    simp [toMsoFormula, Mso.Formula.Sat, MSO2Formula.Sat]
  | vEq x y =>
    intro _ _ _ _ ctx env ρ hcov hrel
    obtain ⟨ix, hix⟩ := VarCtx.findNat_isSome_of_exists (hcov.1 x (by simp [freeVars]))
    obtain ⟨iy, hiy⟩ := VarCtx.findNat_isSome_of_exists (hcov.1 y (by simp [freeVars]))
    simp only [toMsoFormula, hix, hiy, Mso.Formula.Sat, MSO2Formula.Sat,
      (hrel.1 x ix hix).1, (hrel.1 y iy hiy).1]
  | eEq e₁ e₂ =>
    intro _ _ _ _ ctx env ρ hcov hrel
    obtain ⟨i₁, hi₁⟩ := VarCtx.findNat_isSome_of_exists (hcov.2.1 e₁ (by simp [freeVars]))
    obtain ⟨i₂, hi₂⟩ := VarCtx.findNat_isSome_of_exists (hcov.2.1 e₂ (by simp [freeVars]))
    obtain ⟨h1, heq1⟩ := hrel.2.1 e₁ i₁ hi₁
    obtain ⟨h2, heq2⟩ := hrel.2.1 e₂ i₂ hi₂
    simp only [toMsoFormula, hi₁, hi₂, Mso.Formula.Sat, MSO2Formula.Sat, ← heq1, ← heq2]
    constructor
    · intro hEq; congr 1; exact Fin.ext hEq
    · intro hEq; exact congrArg Fin.val (G.edgeOfFin_injective hEq)
  | inc x e =>
    intro _ _ _ _ ctx env ρ hcov hrel
    obtain ⟨ix, hix⟩ := VarCtx.findNat_isSome_of_exists (hcov.1 x (by simp [freeVars]))
    obtain ⟨ie, hie⟩ := VarCtx.findNat_isSome_of_exists (hcov.2.1 e (by simp [freeVars]))
    obtain ⟨he_lt, heq⟩ := hrel.2.1 e ie hie
    have hx_eq := (hrel.1 x ix hix).1
    simp only [toMsoFormula, hix, hie, Mso.Formula.Sat, MSO2Formula.Sat, ← heq, ← hx_eq]
    constructor
    · rintro ⟨_, hor⟩
      exact (G.mem_edgeOfFin_iff (ρ.v ix) ⟨ρ.e ie, he_lt⟩).mpr hor
    · intro hmem
      exact ⟨he_lt, (G.mem_edgeOfFin_iff (ρ.v ix) ⟨ρ.e ie, he_lt⟩).mp hmem⟩
  | vMem x X =>
    intro _ _ _ _ ctx env ρ hcov hrel
    obtain ⟨ix, hix⟩ := VarCtx.findNat_isSome_of_exists (hcov.1 x (by simp [freeVars]))
    obtain ⟨iX, hiX⟩ := VarCtx.findOptNat_isSome_of_exists (hcov.2.2.1 X (by simp [freeVars]))
    simp only [toMsoFormula, hix, hiX, Mso.Formula.Sat, MSO2Formula.Sat,
      (hrel.1 x ix hix).1, hrel.2.2.1 X iX hiX]
  | eMem e Y =>
    intro _ _ _ _ ctx env ρ hcov hrel
    obtain ⟨ie, hie⟩ := VarCtx.findNat_isSome_of_exists (hcov.2.1 e (by simp [freeVars]))
    obtain ⟨iY, hiY⟩ := VarCtx.findOptNat_isSome_of_exists (hcov.2.2.2 Y (by simp [freeVars]))
    obtain ⟨he_lt, heq⟩ := hrel.2.1 e ie hie
    simp only [toMsoFormula, hie, hiY, Mso.Formula.Sat, MSO2Formula.Sat, ← heq]
    exact hrel.2.2.2 Y iY hiY ⟨ρ.e ie, he_lt⟩
  | col c x =>
    intro _ _ _ _ ctx env ρ hcov hrel
    obtain ⟨ix, hix⟩ := VarCtx.findNat_isSome_of_exists (hcov.1 x (by simp [freeVars]))
    obtain ⟨hx_eq, hx_lt⟩ := hrel.1 x ix hix
    simp only [toMsoFormula, hix, sat_formulaBigOr, List.mem_filterMap, List.mem_finRange, true_and,
      MSO2Formula.Sat, ← hx_eq]
    have hlen : ρ.v ix < G.toLabelledGraph.vLabel.length := by
      simpa [ColoredGraph.toLabelledGraph] using hx_lt
    have hget : G.toLabelledGraph.vLabel[ρ.v ix]'hlen = (G.colorMask (ρ.v ix)).1 := by
      simp [ColoredGraph.toLabelledGraph]
    constructor
    · rintro ⟨ψ, ⟨lbl, hopt⟩, hsat⟩
      by_cases hbit : lbl.1.testBit c.1 = true
      · simp only [hbit, ↓reduceIte, Option.some.injEq] at hopt
        subst hopt
        obtain ⟨_, hval⟩ := hsat
        rw [hget] at hval
        rw [← G.testBit_colorMask (ρ.v ix) c, hval]
        exact hbit
      · simp [hbit] at hopt
    · intro hcol
      refine ⟨.vLab (G.colorMask (ρ.v ix)) ix,
        ⟨G.colorMask (ρ.v ix), by simp [(G.testBit_colorMask (ρ.v ix) c).mpr hcol]⟩, ⟨hlen, hget⟩⟩
  | neg φ ih =>
    intro _ _ _ _ ctx env ρ hcov hrel
    simp only [toMsoFormula, Mso.Formula.Sat, MSO2Formula.Sat]
    exact not_congr (ih ctx env ρ hcov hrel)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro _ _ _ _ ctx env ρ hcov hrel
    have hcov₁ : ctx.Covers φ₁ :=
      ⟨fun x hx => hcov.1 x (Finset.mem_union_left _ hx),
       fun e he => hcov.2.1 e (Finset.mem_union_left _ he),
       fun X hX => hcov.2.2.1 X (Finset.mem_union_left _ hX),
       fun Y hY => hcov.2.2.2 Y (Finset.mem_union_left _ hY)⟩
    have hcov₂ : ctx.Covers φ₂ :=
      ⟨fun x hx => hcov.1 x (Finset.mem_union_right _ hx),
       fun e he => hcov.2.1 e (Finset.mem_union_right _ he),
       fun X hX => hcov.2.2.1 X (Finset.mem_union_right _ hX),
       fun Y hY => hcov.2.2.2 Y (Finset.mem_union_right _ hY)⟩
    simp only [toMsoFormula, Mso.Formula.Sat, MSO2Formula.Sat]
    exact and_congr (ih₁ ctx env ρ hcov₁ hrel) (ih₂ ctx env ρ hcov₂ hrel)
  | existsV x φ ih =>
    intro _ _ _ _ ctx env ρ hcov hrel
    have hcov' : (ctx.pushV x).Covers φ := by
      refine ⟨fun y hy => ?_, hcov.2.1, hcov.2.2.1, hcov.2.2.2⟩
      by_cases hyx : y = x
      · exact ⟨0, by simp [VarCtx.pushV, hyx]⟩
      · obtain ⟨i, hi⟩ := hcov.1 y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
        exact ⟨i.succ, by simp [VarCtx.pushV, hi]⟩
    simp only [toMsoFormula, Mso.Formula.Sat, MSO2Formula.Sat, ColoredGraph.toLabelledGraph,
      ColoredGraph.toGraph]
    refine exists_congr fun u => and_congr_right fun hu => ?_
    exact ih (ctx.pushV x) _ (ρ.consV u) hcov' (hrel.pushV x u hu)
  | existsE e φ ih =>
    intro _ _ _ _ ctx env ρ hcov hrel
    have hcov' : (ctx.pushE e).Covers φ := by
      refine ⟨hcov.1, fun e' he' => ?_, hcov.2.2.1, hcov.2.2.2⟩
      by_cases hee' : e' = e
      · exact ⟨0, by simp [VarCtx.pushE, hee']⟩
      · obtain ⟨i, hi⟩ := hcov.2.1 e' (Finset.mem_erase.mpr ⟨hee', he'⟩)
        exact ⟨i.succ, by simp [VarCtx.pushE, hi]⟩
    simp only [toMsoFormula, Mso.Formula.Sat, MSO2Formula.Sat]
    constructor
    · rintro ⟨j, hj, hsat⟩
      refine ⟨G.edgeOfFin ⟨j, hj⟩, G.edgeOfFin_mem ⟨j, hj⟩, ?_⟩
      exact (ih (ctx.pushE e) _ (ρ.consE j) hcov' (hrel.pushE e ⟨j, hj⟩)).mp hsat
    · rintro ⟨ed, hed, hsat⟩
      obtain ⟨j, rfl⟩ := G.edgeOfFin_surjective hed
      refine ⟨j.1, j.2, ?_⟩
      exact (ih (ctx.pushE e) _ (ρ.consE j.1) hcov' (hrel.pushE e j)).mpr hsat
  | existsVS X φ ih =>
    intro _ _ _ _ ctx env ρ hcov hrel
    have hcov' : (ctx.pushVS X).Covers φ := by
      refine ⟨hcov.1, hcov.2.1, fun X' hX' => ?_, hcov.2.2.2⟩
      by_cases hXX' : X' = X
      · exact ⟨0, by simp [VarCtx.pushVS, hXX']⟩
      · obtain ⟨i, hi⟩ := hcov.2.2.1 X' (Finset.mem_erase.mpr ⟨hXX', hX'⟩)
        exact ⟨i.succ, by simp [VarCtx.pushVS, hi]⟩
    simp only [toMsoFormula, Mso.Formula.Sat, MSO2Formula.Sat, ColoredGraph.toLabelledGraph,
      ColoredGraph.toGraph]
    refine exists_congr fun S => and_congr_right fun _ => ?_
    exact ih (ctx.pushVS X) _ (ρ.consVS S) hcov' (hrel.pushVS X S)
  | existsES Y φ ih =>
    intro _ _ _ _ ctx env ρ hcov hrel
    have hcov' : (ctx.pushES Y).Covers φ := by
      refine ⟨hcov.1, hcov.2.1, hcov.2.2.1, fun Y' hY' => ?_⟩
      by_cases hYY' : Y' = Y
      · exact ⟨0, by simp [VarCtx.pushES, hYY']⟩
      · obtain ⟨i, hi⟩ := hcov.2.2.2 Y' (Finset.mem_erase.mpr ⟨hYY', hY'⟩)
        exact ⟨i.succ, by simp [VarCtx.pushES, hi]⟩
    simp only [toMsoFormula, Mso.Formula.Sat, MSO2Formula.Sat]
    constructor
    · rintro ⟨S, hS, hsat⟩
      let E : Finset (Sym2 ℕ) :=
        (Finset.univ.filter fun j : Fin G.toGraph.m => j.1 ∈ S).image G.edgeOfFin
      have hE_sub : E ⊆ G.edges := by
        intro ed hed
        simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hed
        rcases hed with ⟨j, _, rfl⟩
        exact G.edgeOfFin_mem j
      have hSE : ∀ j : Fin G.toGraph.m, j.1 ∈ S ↔ G.edgeOfFin j ∈ E := fun j => by
        simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hj => ⟨j, hj, rfl⟩, fun ⟨j', hj', heq⟩ => (G.edgeOfFin_injective heq) ▸ hj'⟩
      refine ⟨E, hE_sub, ?_⟩
      exact (ih (ctx.pushES Y) _ (ρ.consES S) hcov' (hrel.pushES Y S E hSE)).mp hsat
    · rintro ⟨E, hE, hsat⟩
      let S : Finset ℕ :=
        (Finset.univ.filter fun j : Fin G.toGraph.m => G.edgeOfFin j ∈ E).image Fin.val
      have hS_sub : S ⊆ Finset.range G.toGraph.m := by
        intro x hx
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨j, _, rfl⟩
        exact Finset.mem_range.mpr j.2
      have hSE : ∀ j : Fin G.toGraph.m, j.1 ∈ S ↔ G.edgeOfFin j ∈ E := fun j => by
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j', hj', heq⟩ => (Fin.ext heq) ▸ hj', fun hj => ⟨j, hj, rfl⟩⟩
      refine ⟨S, hS_sub, ?_⟩
      exact (ih (ctx.pushES Y) _ (ρ.consES S) hcov' (hrel.pushES Y S E hSE)).mpr hsat

/-- Translate a one-free-vertex `Dyn.MSO2Formula` `φ(x)` into a one-vertex-set query
`Mso.Formula (2 ^ numColors) 1 0 0 1 0` asserting "`X_0 = {x}` and `φ(x)`". -/
def toMsoQuery {numColors : ℕ} (φ : MSO2Formula numColors) :
    Mso.Formula (2 ^ numColors) 1 0 0 1 0 :=
  let ctx₀ : VarCtx 1 0 1 0 :=
    { vName := fun _ => 0, eName := Fin.elim0, vsName := fun _ => none, esName := Fin.elim0 }
  .exV (.and (.and (.vMem 0 0) (Mso.Formula.allV (Mso.Formula.imp (.vMem 0 0) (.vEq 0 1))))
    (toMsoFormula ctx₀ φ))

/-- Exact equivalence between `toMsoQuery φ` on `G.toLabelledGraph` and `φ.HoldsOne G a`. -/
theorem toMsoQuery_satisfies_iff {numColors : ℕ} (G : ColoredGraph numColors)
    {φ : MSO2Formula numColors} (hφ : φ.IsOneFreeVertex) (A : Mso.Assignment 1 0) :
    (toMsoQuery φ).Satisfies G.toLabelledGraph A ↔
      ∃ a < G.n, A.vSets 0 = {a} ∧ φ.HoldsOne G a := by
  let ctx₀ : VarCtx 1 0 1 0 :=
    { vName := fun _ => 0, eName := Fin.elim0, vsName := fun _ => none, esName := Fin.elim0 }
  have hcov : ctx₀.Covers φ := by
    refine ⟨fun x hx => ⟨0, (Finset.mem_singleton.mp (hφ.1 hx)).symm⟩,
      fun e he => by rw [hφ.2.1] at he; exact absurd he (Finset.notMem_empty _),
      fun X hX => by rw [hφ.2.2.1] at hX; exact absurd hX (Finset.notMem_empty _),
      fun Y hY => by rw [hφ.2.2.2] at hY; exact absurd hY (Finset.notMem_empty _)⟩
  have hrel_at : ∀ (a : ℕ) (ha : a < G.n),
      ctx₀.EnvRel G ⟨fun _ => a, fun _ => s(0, 0), fun _ => ∅, fun _ => ∅⟩
        (A.toEnv.consV a) := by
    intro a ha
    refine ⟨?_, fun _ i => Fin.elim0 i, ?_, fun _ i => Fin.elim0 i⟩
    · intro x i hi
      have h0 : i = 0 := Subsingleton.elim i 0
      subst h0
      exact ⟨rfl, ha⟩
    · intro X i hi
      exfalso
      have h1 := List.find?_some hi
      simp [ctx₀] at h1
  unfold Mso.Formula.Satisfies toMsoQuery
  simp only [Mso.Formula.Sat, Mso.Formula.sat_allV, Mso.Formula.sat_imp, Mso.Env.consV,
    Mso.Assignment.toEnv, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨hval, a, ha, ⟨haA, hall⟩, hsat⟩
    have ha_n : a < G.n := by simpa [ColoredGraph.toLabelledGraph, ColoredGraph.toGraph] using ha
    have hA_eq : A.vSets 0 = {a} := by
      ext b
      simp only [Finset.mem_singleton]
      constructor
      · intro hb
        have hb_n : b < G.toLabelledGraph.graph.n := Finset.mem_range.mp (hval.1 0 hb)
        exact hall b hb_n hb
      · rintro rfl; exact haA
    exact ⟨a, ha_n, hA_eq, (toMsoFormula_sat_iff G φ ctx₀ _ (A.toEnv.consV a) hcov (hrel_at a ha_n)).mp hsat⟩
  · rintro ⟨a, ha, hA_eq, hholds⟩
    have hval : A.Valid G.toLabelledGraph.graph := by
      refine ⟨fun i => ?_, fun j => Fin.elim0 j⟩
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      rw [hA_eq]
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_range.mpr ha
    refine ⟨hval, a, ha, ⟨by simp [hA_eq], fun b _ hb => ?_⟩, ?_⟩
    · rw [hA_eq, Finset.mem_singleton] at hb; exact hb
    · exact (toMsoFormula_sat_iff G φ ctx₀ _ (A.toEnv.consV a) hcov (hrel_at a ha)).mpr hholds

end MSO2Formula

end FormulaBridge

/-! ## Section 3: Witness Automaton (`[KPS, Claim B.2]`) -/

section WitnessAutomaton

/-! ### Local `(ℓ + 1)`-colourings and canonical greedy extension -/

/-- A local colour assignment to the boundary of a node (indexed by position `< |X|` in
`X.sort (· ≤ ·)`, padded with `0` beyond `|X|`). -/
abbrev LocalCol (ℓ : ℕ) := Fin (ℓ + 1) → Fin (ℓ + 1)

/-- Canonical lex order on `ℕ × ℕ`, used to sort undirected edges `s(u, v)` by `(min u v, max u v)`. -/
def pairLexLe (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

instance : DecidableRel pairLexLe := fun p q => by
  unfold pairLexLe; infer_instance

instance : Std.Total pairLexLe := ⟨fun p q => by
  unfold pairLexLe; omega⟩

instance : IsTrans (ℕ × ℕ) pairLexLe := ⟨fun a b c h1 h2 => by
  unfold pairLexLe at *; omega⟩

instance : Std.Antisymm pairLexLe := ⟨fun a b h1 h2 => by
  unfold pairLexLe at *; exact Prod.ext (by omega) (by omega)⟩

/-- Canonical ordered endpoint pair `(min u v, max u v)` of an undirected edge `e : Sym2 ℕ`. -/
def canonEdgePair (e : Sym2 ℕ) : ℕ × ℕ :=
  e.lift ⟨fun u v => (min u v, max u v), fun u v => by simp [min_comm, max_comm]⟩

lemma canonEdgePair_mk (u v : ℕ) : canonEdgePair s(u, v) = (min u v, max u v) := rfl

lemma sym2_canonEdgePair (e : Sym2 ℕ) : s((canonEdgePair e).1, (canonEdgePair e).2) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [canonEdgePair_mk]
    rcases le_total u v with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap]

/-- Sorted list of canonical ordered endpoint pairs of a finite set of edges `J`. -/
def sortedEdgePairs (J : Finset (Sym2 ℕ)) : List (ℕ × ℕ) :=
  (J.image canonEdgePair).sort pairLexLe

lemma mem_sortedEdgePairs_iff (J : Finset (Sym2 ℕ)) (p : ℕ × ℕ) :
    p ∈ sortedEdgePairs J ↔ ∃ e ∈ J, canonEdgePair e = p := by
  simp [sortedEdgePairs]

lemma sortedEdgePairs_nodup (J : Finset (Sym2 ℕ)) : (sortedEdgePairs J).Nodup :=
  Finset.sort_nodup (r := pairLexLe) _

/-- Position of `v` in a list of natural numbers (or `0` if absent). -/
def natIdxOf (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => if v = x then 0 else natIdxOf v xs + 1

lemma natIdxOf_lt {v : ℕ} {l : List ℕ} (hv : v ∈ l) : natIdxOf v l < l.length := by
  induction l with
  | nil => cases hv
  | cons x xs ih =>
    simp only [natIdxOf, List.length_cons]
    split_ifs with h
    · omega
    · rcases List.mem_cons.mp hv with rfl | hxs
      · exact absurd rfl h
      · have := ih hxs; omega

lemma getElem_natIdxOf {v : ℕ} {l : List ℕ} (hv : v ∈ l) :
    l[natIdxOf v l]'(natIdxOf_lt hv) = v := by
  induction l with
  | nil => cases hv
  | cons x xs ih =>
    simp only [natIdxOf]
    split_ifs with h
    · simpa using h.symm
    · rcases List.mem_cons.mp hv with rfl | hxs
      · exact absurd rfl h
      · simpa using ih hxs

lemma natIdxOf_inj {l : List ℕ} {u v : ℕ} (hu : u ∈ l) (hv : v ∈ l)
    (heq : natIdxOf u l = natIdxOf v l) : u = v := by
  have h1 := getElem_natIdxOf hu
  have h2 := getElem_natIdxOf hv
  rw [← h1, ← h2]
  congr 1

/-- Whether `π : LocalCol ℓ` is injective on indices `< m`. -/
def LocalCol.InjectiveOn {ℓ : ℕ} (π : LocalCol ℓ) (m : ℕ) : Prop :=
  ∀ i j : Fin (ℓ + 1), i.1 < m → j.1 < m → π i = π j → i = j

/-- Canonical greedy extension of boundary colouring `π` on `X ⊆ B` (`|B| ≤ ℓ + 1`) to all vertices
in `B`, colouring `B \ X` in ascending order using the smallest unused colours in `Fin (ℓ + 1)`. -/
def extendLocalCol (ℓ : ℕ) (B X : Finset ℕ) (π : LocalCol ℓ) (v : ℕ) : Fin (ℓ + 1) :=
  let xs := X.sort (· ≤ ·)
  let used : List (Fin (ℓ + 1)) :=
    (List.finRange (ℓ + 1)).filterMap fun i => if i.1 < X.card then some (π i) else none
  let avail : List (Fin (ℓ + 1)) := (List.finRange (ℓ + 1)).filter fun c => decide (c ∉ used)
  let born := (B \ X).sort (· ≤ ·)
  if hX : v ∈ X then
    let idx := natIdxOf v xs
    if hlt : idx < ℓ + 1 then π ⟨idx, hlt⟩ else ⟨0, by omega⟩
  else if hB : v ∈ B \ X then
    let idx := natIdxOf v born
    avail.getD idx ⟨0, by omega⟩
  else ⟨0, by omega⟩

/-- Restrict a vertex colouring `colMap : ℕ → Fin (ℓ + 1)` to a boundary `Y` (`|Y| ≤ ℓ + 1`). -/
def restrictLocalCol (ℓ : ℕ) (Y : Finset ℕ) (colMap : ℕ → Fin (ℓ + 1)) : LocalCol ℓ :=
  let ys := Y.sort (· ≤ ·)
  fun i =>
    if h : i.1 < ys.length then colMap (ys[i.1]'h) else ⟨0, by omega⟩

lemma extendLocalCol_mem_X {ℓ : ℕ} {B X : Finset ℕ} {π : LocalCol ℓ}
    (hX_card : X.card ≤ ℓ + 1) {v : ℕ} (hv : v ∈ X) :
    ∃ hlt : natIdxOf v (X.sort (· ≤ ·)) < ℓ + 1,
      extendLocalCol ℓ B X π v = π ⟨natIdxOf v (X.sort (· ≤ ·)), hlt⟩ := by
  have hmem : v ∈ X.sort (· ≤ ·) := (Finset.mem_sort _).mpr hv
  have hlt : natIdxOf v (X.sort (· ≤ ·)) < ℓ + 1 := by
    have := natIdxOf_lt hmem
    rw [Finset.length_sort] at this
    omega
  refine ⟨hlt, ?_⟩
  simp only [extendLocalCol, hv, ↓reduceDIte, hlt]

lemma extendLocalCol_inj {ℓ : ℕ} {B X : Finset ℕ} {π : LocalCol ℓ}
    (hXB : X ⊆ B) (hB_card : B.card ≤ ℓ + 1) (hπ : π.InjectiveOn X.card) :
    ∀ u ∈ B, ∀ v ∈ B, extendLocalCol ℓ B X π u = extendLocalCol ℓ B X π v → u = v := by
  let xs := X.sort (· ≤ ·)
  let used : List (Fin (ℓ + 1)) :=
    (List.finRange (ℓ + 1)).filterMap fun i => if i.1 < X.card then some (π i) else none
  let avail : List (Fin (ℓ + 1)) := (List.finRange (ℓ + 1)).filter fun c => decide (c ∉ used)
  let born := (B \ X).sort (· ≤ ·)
  have hX_card : X.card ≤ ℓ + 1 := le_trans (Finset.card_le_card hXB) hB_card
  have hused_mem : ∀ c : Fin (ℓ + 1), c ∈ used ↔ ∃ i : Fin (ℓ + 1), i.1 < X.card ∧ π i = c := by
    intro c
    simp only [used, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hlt : i.1 < X.card
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hi
        exact ⟨i, hlt, hi⟩
      · simp [hlt] at hi
    · rintro ⟨i, hlt, rfl⟩
      exact ⟨i, by simp [hlt]⟩
  have hused_len : used.length ≤ X.card := by
    have hsub : used.toFinset ⊆ (Finset.univ.filter fun i : Fin (ℓ + 1) => i.1 < X.card).image π := by
      intro c hc
      rw [List.mem_toFinset, hused_mem] at hc
      rcases hc with ⟨i, hlt, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    have hnd : used.Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange (ℓ + 1))
      intro a b c ha hb
      simp only [Option.mem_def] at ha hb
      by_cases ha' : a.1 < X.card
      · by_cases hb' : b.1 < X.card
        · simp only [ha', hb', ↓reduceIte, Option.some.injEq] at ha hb
          exact hπ a b ha' hb' (ha.trans hb.symm)
        · simp [hb'] at hb
      · simp [ha'] at ha
    have hcard_f : (Finset.univ.filter fun i : Fin (ℓ + 1) => i.1 < X.card).card ≤ X.card := by
      calc (Finset.univ.filter fun i : Fin (ℓ + 1) => i.1 < X.card).card
          ≤ (Finset.range X.card).card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h => Fin.ext h)
        _ = X.card := Finset.card_range _
    calc used.length = used.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ ((Finset.univ.filter fun i : Fin (ℓ + 1) => i.1 < X.card).image π).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun i : Fin (ℓ + 1) => i.1 < X.card).card := Finset.card_image_le
      _ ≤ X.card := hcard_f
  have havail_nodup : avail.Nodup := (List.nodup_finRange (ℓ + 1)).filter _
  have havail_len : (B \ X).card ≤ avail.length := by
    have hpart : (Finset.univ.filter fun c : Fin (ℓ + 1) => c ∈ used).card +
        (Finset.univ.filter fun c : Fin (ℓ + 1) => c ∉ used).card =
        (Finset.univ : Finset (Fin (ℓ + 1))).card :=
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun c => c ∈ used)
    have h1 : (Finset.univ.filter fun c : Fin (ℓ + 1) => c ∈ used).card ≤ used.length := by
      have hsub : (Finset.univ.filter fun c : Fin (ℓ + 1) => c ∈ used) ⊆ used.toFinset := by
        intro c hc; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hc).2
      exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le used)
    have h2 : (Finset.univ.filter fun c : Fin (ℓ + 1) => c ∉ used).card = avail.length := by
      rw [← List.toFinset_card_of_nodup havail_nodup]
      congr 1; ext c; simp [avail]
    have hcard_univ : (Finset.univ : Finset (Fin (ℓ + 1))).card = ℓ + 1 := Fintype.card_fin _
    have hcard_sdiff : (B \ X).card = B.card - X.card := Finset.card_sdiff_of_subset hXB
    omega
  have hborn_get : ∀ v ∈ B \ X, ∃ h : natIdxOf v born < avail.length,
      extendLocalCol ℓ B X π v = avail[natIdxOf v born]'h := by
    intro v hv
    have hvX : v ∉ X := (Finset.mem_sdiff.mp hv).2
    have hmem : v ∈ born := (Finset.mem_sort _).mpr hv
    have hlt : natIdxOf v born < avail.length := by
      have := natIdxOf_lt hmem
      rw [Finset.length_sort] at this
      omega
    refine ⟨hlt, ?_⟩
    simp only [extendLocalCol, hvX, ↓reduceDIte, hv]
    exact List.getD_eq_getElem avail _ hlt
  intro u hu v hv heq
  by_cases huX : u ∈ X
  · by_cases hvX : v ∈ X
    · obtain ⟨hu_lt, hu_eq⟩ := extendLocalCol_mem_X (B := B) (π := π) hX_card huX
      obtain ⟨hv_lt, hv_eq⟩ := extendLocalCol_mem_X (B := B) (π := π) hX_card hvX
      rw [hu_eq, hv_eq] at heq
      have hu_ltX : natIdxOf u xs < X.card := by
        have := natIdxOf_lt ((Finset.mem_sort (· ≤ ·)).mpr huX); rwa [Finset.length_sort] at this
      have hv_ltX : natIdxOf v xs < X.card := by
        have := natIdxOf_lt ((Finset.mem_sort (· ≤ ·)).mpr hvX); rwa [Finset.length_sort] at this
      have hidx := congrArg Fin.val (hπ _ _ hu_ltX hv_ltX heq)
      exact natIdxOf_inj ((Finset.mem_sort (· ≤ ·)).mpr huX) ((Finset.mem_sort (· ≤ ·)).mpr hvX) hidx
    · exfalso
      obtain ⟨hu_lt, hu_eq⟩ := extendLocalCol_mem_X (B := B) (π := π) hX_card huX
      obtain ⟨hv_lt, hv_eq⟩ := hborn_get v (Finset.mem_sdiff.mpr ⟨hv, hvX⟩)
      have hmem_avail : avail[natIdxOf v born]'hv_lt ∈ avail := List.getElem_mem hv_lt
      have hnot_used : avail[natIdxOf v born]'hv_lt ∉ used := by
        have h := (List.mem_filter.mp hmem_avail).2
        simpa using h
      have hin_used : π ⟨natIdxOf u xs, hu_lt⟩ ∈ used := by
        rw [hused_mem]
        have hu_ltX : natIdxOf u xs < X.card := by
          have := natIdxOf_lt ((Finset.mem_sort (· ≤ ·)).mpr huX); rwa [Finset.length_sort] at this
        exact ⟨⟨natIdxOf u xs, hu_lt⟩, hu_ltX, rfl⟩
      rw [hu_eq, hv_eq] at heq
      exact hnot_used (heq ▸ hin_used)
  · by_cases hvX : v ∈ X
    · exfalso
      obtain ⟨hv_lt, hv_eq⟩ := extendLocalCol_mem_X (B := B) (π := π) hX_card hvX
      obtain ⟨hu_lt, hu_eq⟩ := hborn_get u (Finset.mem_sdiff.mpr ⟨hu, huX⟩)
      have hmem_avail : avail[natIdxOf u born]'hu_lt ∈ avail := List.getElem_mem hu_lt
      have hnot_used : avail[natIdxOf u born]'hu_lt ∉ used := by
        have h := (List.mem_filter.mp hmem_avail).2
        simpa using h
      have hin_used : π ⟨natIdxOf v xs, hv_lt⟩ ∈ used := by
        rw [hused_mem]
        have hv_ltX : natIdxOf v xs < X.card := by
          have := natIdxOf_lt ((Finset.mem_sort (· ≤ ·)).mpr hvX); rwa [Finset.length_sort] at this
        exact ⟨⟨natIdxOf v xs, hv_lt⟩, hv_ltX, rfl⟩
      rw [hu_eq, hv_eq] at heq
      exact hnot_used (heq.symm ▸ hin_used)
    · obtain ⟨hu_lt, hu_eq⟩ := hborn_get u (Finset.mem_sdiff.mpr ⟨hu, huX⟩)
      obtain ⟨hv_lt, hv_eq⟩ := hborn_get v (Finset.mem_sdiff.mpr ⟨hv, hvX⟩)
      rw [hu_eq, hv_eq] at heq
      have hidx := (List.Nodup.getElem_inj_iff havail_nodup).mp heq
      exact natIdxOf_inj ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_sdiff.mpr ⟨hu, huX⟩))
        ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_sdiff.mpr ⟨hv, hvX⟩)) hidx

lemma restrictLocalCol_injectiveOn {ℓ : ℕ} {Y : Finset ℕ} {colMap : ℕ → Fin (ℓ + 1)}
    (hinj : ∀ u ∈ Y, ∀ v ∈ Y, colMap u = colMap v → u = v) :
    (restrictLocalCol ℓ Y colMap).InjectiveOn Y.card := by
  intro i j hi hj heq
  have hlen : (Y.sort (· ≤ ·)).length = Y.card := Finset.length_sort _
  have hi' : i.1 < (Y.sort (· ≤ ·)).length := hlen ▸ hi
  have hj' : j.1 < (Y.sort (· ≤ ·)).length := hlen ▸ hj
  simp only [restrictLocalCol, hi', hj', ↓reduceDIte] at heq
  have hu : (Y.sort (· ≤ ·))[i.1]'hi' ∈ Y := (Finset.mem_sort _).mp (List.getElem_mem hi')
  have hv : (Y.sort (· ≤ ·))[j.1]'hj' ∈ Y := (Finset.mem_sort _).mp (List.getElem_mem hj')
  have hveq := hinj _ hu _ hv heq
  exact Fin.ext ((List.Nodup.getElem_inj_iff (Y.sort_nodup (· ≤ ·))).mp hveq)

lemma extendLocalCol_restrictLocalCol_agree {ℓ : ℕ} {B Y : Finset ℕ} {colMap : ℕ → Fin (ℓ + 1)}
    (hY_card : Y.card ≤ ℓ + 1) {v : ℕ} (hv : v ∈ Y) :
    extendLocalCol ℓ B Y (restrictLocalCol ℓ Y colMap) v = colMap v := by
  obtain ⟨hlt, heq⟩ := extendLocalCol_mem_X (B := B) (π := restrictLocalCol ℓ Y colMap) hY_card hv
  rw [heq]
  have hmem : v ∈ Y.sort (· ≤ ·) := (Finset.mem_sort _).mpr hv
  have hlt' : natIdxOf v (Y.sort (· ≤ ·)) < (Y.sort (· ≤ ·)).length := natIdxOf_lt hmem
  simp only [restrictLocalCol, hlt', ↓reduceDIte, getElem_natIdxOf hmem]

/-! ### Local bag code and attachment-chain evaluation -/

/-- Local ternary bag state of colour `c : Fin (ℓ + 1)` from `(B, X)` and `colMap`. -/
def bagStateLocal (ℓ : ℕ) (B X : Finset ℕ) (colMap : ℕ → Fin (ℓ + 1)) (c : Fin (ℓ + 1)) : Fin 3 :=
  if ∃ v ∈ B \ X, colMap v = c then ⟨2, by omega⟩
  else if ∃ v ∈ X, colMap v = c then ⟨1, by omega⟩
  else ⟨0, by omega⟩

/-- Local attachment items for a node: born vertices `(B \ X).sort` then owned edges `sortedEdgePairs J`. -/
def localAttachCodes (ℓ numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (B X : Finset ℕ) (J : Finset (Sym2 ℕ)) (colMap : ℕ → Fin (ℓ + 1)) :
    List (Option ℕ × Fin (treeAlphabetSize ℓ (2 ^ numColors) 1)) :=
  ((B \ X).sort (· ≤ ·)).map (fun v => (some v, codeVert (colMap v) (vcol v))) ++
  (sortedEdgePairs J).map (fun p => (none, codeEdge (colMap p.1) (colMap p.2) ⟨0, by omega⟩))

/-- Build the left-leaning binary attachment chain from a list of tree alphabet codes. -/
def chainOfCodes {σ : ℕ} : List (Fin σ) → Mso.BTree (Fin σ)
  | [] => .empty
  | c :: cs => .node c (chainOfCodes cs) .empty

/-- Evaluate a `DTA` on a left-leaning attachment chain where the `n`-bit tag is `tagAt` on each item. -/
def runChain {σ n : ℕ} (A : Mso.DTA (Fin σ × (Fin n → Bool))) :
    List (Fin σ × (Fin n → Bool)) → Fin A.numStates
  | [] => A.init
  | sym :: rest => A.delta sym (runChain A rest) A.init

lemma runChain_false {σ n : ℕ} (A : Mso.DTA (Fin σ × (Fin n → Bool))) (items : List (Fin σ)) :
    A.run ((chainOfCodes items).tag (fun _ _ => false)) =
      runChain A (items.map fun c => (c, fun _ => false)) := by
  induction items with
  | nil => simp [chainOfCodes, Mso.BTree.tag, Mso.DTA.run, runChain]
  | cons c cs ih =>
    simp only [chainOfCodes, Mso.BTree.tag, Mso.DTA.run, List.map_cons, runChain]
    rw [← ih]; rfl

/-- Evaluate `A` on an attachment chain where ONLY the unique item tagged with `some a` gets bit
`true` (all other items get bit `false`). -/
def runChainMark {σ : ℕ} (A : Mso.DTA (Fin σ × (Fin 1 → Bool))) (a : ℕ) :
    List (Option ℕ × Fin σ) → Fin A.numStates
  | [] => A.init
  | (tag, c) :: rest =>
      A.delta (c, fun _ => decide (tag = some a)) (runChainMark A a rest) A.init

lemma runChainMark_eq_run {σ : ℕ} (A : Mso.DTA (Fin σ × (Fin 1 → Bool))) (a : ℕ)
    (items : List (Option ℕ × Fin σ)) (k : ℕ) (hk : k < items.length)
    (hmatch : ∀ i (hi : i < items.length), (items[i]'hi).1 = some a ↔ i = k) :
    A.run ((chainOfCodes (items.map Prod.snd)).tag (fun _ p => decide (p = List.replicate k false))) =
      runChainMark A a items := by
  induction items generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
    rcases x with ⟨tag, c⟩
    simp only [List.map_cons, chainOfCodes, Mso.BTree.tag, Mso.DTA.run, runChainMark]
    have h0 : tag = some a ↔ 0 = k := hmatch 0 (by simp)
    have hbit : (fun _ : Fin 1 => decide (([] : Pos) = List.replicate k false)) =
        (fun _ : Fin 1 => decide (tag = some a)) := by
      funext _
      cases k with
      | zero => simp [h0.mpr rfl]
      | succ k' =>
        have hne : tag ≠ some a := fun h => by have := h0.mp h; omega
        simp [List.replicate_succ, hne]
    rw [hbit]
    congr 1
    cases k with
    | zero =>
      have hfalse : ∀ i (hi : i < rest.length), (rest[i]'hi).1 ≠ some a := fun i hi h => by
        have := (hmatch (i + 1) (by simp; omega)).mp (by simpa using h)
        omega
      have htag_eq : (chainOfCodes (rest.map Prod.snd)).tag
          (Mso.BTree.shiftL fun (_ : Fin 1) (p : Pos) => decide (p = List.replicate 0 false)) =
          (chainOfCodes (rest.map Prod.snd)).tag (fun (_ : Fin 1) (_ : Pos) => false) := by
        apply Mso.BTree.tag_congr
        intro _ p _
        simp [Mso.BTree.shiftL]
      rw [htag_eq, runChain_false]
      clear hbit h0 htag_eq hmatch hk ih
      revert hfalse
      induction rest with
      | nil => intro _; simp [runChain, runChainMark]
      | cons y ys ihy =>
        intro hfalse
        rcases y with ⟨ty, cy⟩
        have hty : ty ≠ some a := hfalse 0 (by simp)
        simp only [List.map_cons, runChain, runChainMark, hty, decide_false]
        congr 1
        exact ihy fun i hi => hfalse (i + 1) (by simp; omega)
    | succ k' =>
      have hshift : (Mso.BTree.shiftL fun (_ : Fin 1) p => decide (p = List.replicate (k' + 1) false)) =
          (fun _ p => decide (p = List.replicate k' false)) := by
        funext _ p
        simp [Mso.BTree.shiftL, List.replicate_succ]
      rw [hshift]
      refine ih k' (by simp at hk; omega) fun i hi => ?_
      have := hmatch (i + 1) (by simp; omega)
      simpa using this

/-! ### Option minimum helper and decidable linear orders for symmetry -/

/-- Minimum of two `Option ℕ` values (`none` represents `+∞`). -/
def optMin : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | some a, none => some a
  | some a, some b => some (min a b)

lemma optMin_eq_some_iff {x y : Option ℕ} {a : ℕ} :
    optMin x y = some a ↔
      (x = some a ∧ ∀ b, y = some b → a ≤ b) ∨
      (y = some a ∧ ∀ b, x = some b → a ≤ b) := by
  cases x <;> cases y <;> simp [optMin]
  · rename_i u v
    constructor
    · intro h
      rcases le_total u v with huv | hvu
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> omega

lemma optMin_eq_none_iff {x y : Option ℕ} :
    optMin x y = none ↔ x = none ∧ y = none := by
  cases x <;> cases y <;> simp [optMin]

/-- Fold `optMin` over a list of `Option ℕ` values. -/
def optMinList : List (Option ℕ) → Option ℕ
  | [] => none
  | x :: xs => optMin x (optMinList xs)

lemma optMinList_eq_none_iff {l : List (Option ℕ)} :
    optMinList l = none ↔ ∀ x ∈ l, x = none := by
  induction l with
  | nil => simp [optMinList]
  | cons x xs ih => simp [optMinList, optMin_eq_none_iff, ih]

lemma optMinList_eq_some_iff {l : List (Option ℕ)} {a : ℕ} :
    optMinList l = some a ↔ (some a ∈ l) ∧ (∀ b, some b ∈ l → a ≤ b) := by
  induction l generalizing a with
  | nil => simp [optMinList]
  | cons x xs ih =>
    simp only [optMinList, optMin_eq_some_iff, List.mem_cons]
    constructor
    · rintro (⟨rfl, hle⟩ | ⟨hxs_a, hle⟩)
      · refine ⟨Or.inl rfl, fun b hb => ?_⟩
        rcases hb with hb | hb
        · exact le_of_eq (Option.some.inj hb).symm
        · cases hxs : optMinList xs with
          | none =>
            have := optMinList_eq_none_iff.mp hxs (some b) hb
            cases this
          | some c =>
            exact le_trans (hle c hxs) ((ih.mp hxs).2 b hb)
      · obtain ⟨hmem, hmin⟩ := ih.mp hxs_a
        refine ⟨Or.inr hmem, fun b hb => ?_⟩
        rcases hb with hb | hb
        · exact hle b hb.symm
        · exact hmin b hb
    · rintro ⟨rfl | hmem, hmin⟩
      · left
        refine ⟨rfl, fun b hb => hmin b (Or.inr (ih.mp hb).1)⟩
      · right
        refine ⟨ih.mpr ⟨hmem, fun b hb => hmin b (Or.inr hb)⟩, fun b hb => hmin b (Or.inl hb.symm)⟩

/-- Lexicographic strict comparison on `List ℕ`. -/
def listNatLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else listNatLt as bs

lemma listNatLt_asymm {xs ys : List ℕ} (h : listNatLt xs ys = true) :
    listNatLt ys xs = false := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listNatLt] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [listNatLt] at h
    | cons y ys =>
      simp only [listNatLt] at h ⊢
      split_ifs at h ⊢ <;> first | omega | exact ih h | rfl | cases h

lemma listNatLt_eq_of_not_both {xs ys : List ℕ} (h1 : listNatLt xs ys = false)
    (h2 : listNatLt ys xs = false) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listNatLt] at h1 h2 ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [listNatLt] at h1 h2
    | cons y ys =>
      simp only [listNatLt] at h1 h2
      split_ifs at h1 h2 <;> first | omega | cases h1 | cases h2 | exact congrArg₂ List.cons (by omega) (ih h1 h2)

/-- Encode an `Option ℕ` as a 2-element list for lexicographic comparison. -/
def optNatKey : Option ℕ → List ℕ
  | none => [0, 0]
  | some a => [1, a]

lemma optNatKey_injective : Function.Injective optNatKey := by
  intro x y h
  cases x <;> cases y <;> simp [optNatKey] at h ⊢
  exact h

/-- Edge set of a `BoundariedGraph` as a `Finset (Sym2 ℕ)`. -/
noncomputable def graphEdgesFinset (BG : BoundariedGraph) : Finset (Sym2 ℕ) := by
  classical
  exact ((BG.verts ×ˢ BG.verts).image fun p => s(p.1, p.2)).filter fun e =>
    e.lift ⟨fun u v => BG.G.Adj u v, fun u v => propext (BG.G.adj_comm u v)⟩

/-! ### Section 3A: Witness Automaton (`[KPS, Claim B.2]`) -/

/-- State of the witness automaton over a DTA with `numStates` states. -/
@[ext]
structure WitnessStateOf (ℓ numStates : ℕ) where
  base : LocalCol ℓ → Fin numStates
  wit : LocalCol ℓ → Fin numStates → Option ℕ

/-- Compiled Courcelle DTA for a one-free-vertex MSO₂ query `φ` at treewidth bound `ℓ`. -/
def witnessDTA (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :
    Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)) :=
  Mso.queryDTA ℓ (φ.toMsoQuery)

/-- State of the witness automaton (`[KPS, Claim B.2]`) for `(ℓ, numColors, φ)`. -/
abbrev WitnessState (ℓ numColors : ℕ) (φ : MSO2Formula numColors) :=
  WitnessStateOf ℓ (witnessDTA ℓ numColors φ).numStates

/-- Ordered transition body of the witness automaton over an abstract DTA `A`. -/
def witnessTransOrderedOf (ℓ numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (B X Y₁ Y₂ : Finset ℕ) (J : Finset (Sym2 ℕ))
    (q₁ : WitnessStateOf ℓ A.numStates) (q₂opt : Option (WitnessStateOf ℓ A.numStates)) :
    WitnessStateOf ℓ A.numStates :=
  let f0 : Fin 1 → Bool := fun _ => false
  { base := fun π =>
      let colMap := extendLocalCol ℓ B X π
      let bagCode := codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ B X colMap)
      let items := localAttachCodes ℓ numColors vcol B X J colMap
      let qL := runChain A (items.map fun p => (p.2, f0))
      let π₁ := restrictLocalCol ℓ Y₁ colMap
      let qR := match q₂opt with
        | none => q₁.base π₁
        | some q₂ =>
          let π₂ := restrictLocalCol ℓ Y₂ colMap
          A.delta (codeGlue ℓ (2 ^ numColors) 1, f0) (q₁.base π₁) (q₂.base π₂)
      A.delta (bagCode, f0) qL qR
    wit := fun π target =>
      let colMap := extendLocalCol ℓ B X π
      let bagCode := codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1) (bagStateLocal ℓ B X colMap)
      let items := localAttachCodes ℓ numColors vcol B X J colMap
      let qL0 := runChain A (items.map fun p => (p.2, f0))
      let π₁ := restrictLocalCol ℓ Y₁ colMap
      let qR0 := match q₂opt with
        | none => q₁.base π₁
        | some q₂ =>
          let π₂ := restrictLocalCol ℓ Y₂ colMap
          A.delta (codeGlue ℓ (2 ^ numColors) 1, f0) (q₁.base π₁) (q₂.base π₂)
      let candsBorn : List (Option ℕ) :=
        ((B \ X).sort (· ≤ ·)).map fun a =>
          if A.delta (bagCode, f0) (runChainMark A a items) qR0 = target then some a else none
      let cands1 : List (Option ℕ) :=
        (List.finRange A.numStates).map fun s₁ =>
          let qR1 := match q₂opt with
            | none => s₁
            | some q₂ =>
              let π₂ := restrictLocalCol ℓ Y₂ colMap
              A.delta (codeGlue ℓ (2 ^ numColors) 1, f0) s₁ (q₂.base π₂)
          if A.delta (bagCode, f0) qL0 qR1 = target then q₁.wit π₁ s₁ else none
      let cands2 : List (Option ℕ) :=
        match q₂opt with
        | none => []
        | some q₂ =>
          let π₂ := restrictLocalCol ℓ Y₂ colMap
          (List.finRange A.numStates).map fun s₂ =>
            let qR2 := A.delta (codeGlue ℓ (2 ^ numColors) 1, f0) (q₁.base π₁) s₂
            if A.delta (bagCode, f0) qL0 qR2 = target then q₂.wit π₂ s₂ else none
      optMinList (candsBorn ++ cands1 ++ cands2) }

/-- Leaf initialization of the witness automaton over an abstract DTA `A`. -/
noncomputable def witnessInitOf (ℓ numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (BG : BoundariedGraph) : WitnessStateOf ℓ A.numStates :=
  let f0 : Fin 1 → Bool := fun _ => false
  let J := graphEdgesFinset BG
  { base := fun π =>
      let colMap := extendLocalCol ℓ BG.verts BG.bnd π
      let bagCode := codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1)
        (bagStateLocal ℓ BG.verts BG.bnd colMap)
      let items := localAttachCodes ℓ numColors vcol BG.verts BG.bnd J colMap
      A.delta (bagCode, f0) (runChain A (items.map fun p => (p.2, f0))) A.init
    wit := fun π target =>
      let colMap := extendLocalCol ℓ BG.verts BG.bnd π
      let bagCode := codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1)
        (bagStateLocal ℓ BG.verts BG.bnd colMap)
      let items := localAttachCodes ℓ numColors vcol BG.verts BG.bnd J colMap
      optMinList (((BG.verts \ BG.bnd).sort (· ≤ ·)).map fun a =>
        if A.delta (bagCode, f0) (runChainMark A a items) A.init = target then some a else none) }

/-- Extract the minimum satisfying witness vertex from a root state over DTA `A`. -/
def extractWitnessOf {ℓ numColors : ℕ}
    (A : Mso.DTA (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool)))
    (q : WitnessStateOf ℓ A.numStates) : Option ℕ :=
  let π0 : LocalCol ℓ := fun _ => ⟨0, by omega⟩
  optMinList ((List.finRange A.numStates).map fun s => if A.accept s then q.wit π0 s else none)

/-- Extract the minimum satisfying witness vertex from a root `WitnessState` (or `none`). -/
def extractWitness {ℓ numColors : ℕ} {φ : MSO2Formula numColors}
    (q : WitnessState ℓ numColors φ) : Option ℕ :=
  extractWitnessOf (witnessDTA ℓ numColors φ) q

/-! ### Section 3B: Connecting `BoundariedTD` to `Mso.BagEncoding` -/

section WitnessCorrectness

/-- Canonical ordered child list for a binary `RootedTree` with a tie-breaking strict order `lt`. -/
noncomputable def orderedChildren {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (lt : V → V → Bool) (x : V) : List V :=
  if h1 : ∃ y, T.children x = {y} then
    [Classical.choose h1]
  else if h2 : ∃ y z, y ≠ z ∧ T.children x = {y, z} then
    let y := Classical.choose h2
    let z := Classical.choose (Classical.choose_spec h2)
    if lt z y then [z, y] else [y, z]
  else []

lemma orderedChildren_spec {V : Type*} [Fintype V] [DecidableEq V]
    {T : RootedTree V} (hbin : T.IsBinary) {lt : V → V → Bool}
    (hasymm : ∀ a b, lt a b = true → lt b a = false) (x : V) :
    (orderedChildren T lt x).Nodup ∧
    (∀ y, y ∈ orderedChildren T lt x ↔ y ∈ T.children x) ∧
    (T.children x = ∅ → orderedChildren T lt x = []) ∧
    (∀ y, T.children x = {y} → orderedChildren T lt x = [y]) ∧
    (∀ y z, y ≠ z → T.children x = {y, z} →
      (orderedChildren T lt x = [y, z] ∧ lt z y = false) ∨
      (orderedChildren T lt x = [z, y] ∧ lt y z = false)) := by
  have h0 : T.children x = ∅ → orderedChildren T lt x = [] := fun hemp => by
    unfold orderedChildren
    have h1 : ¬ ∃ y, T.children x = {y} := fun ⟨y, hy⟩ =>
      Finset.singleton_ne_empty y (hy.symm.trans hemp)
    have h2 : ¬ ∃ y z, y ≠ z ∧ T.children x = {y, z} := fun ⟨y, z, _, hyz⟩ =>
      Finset.insert_ne_empty y {z} (hyz.symm.trans hemp)
    simp [h1, h2]
  have h1 : ∀ y, T.children x = {y} → orderedChildren T lt x = [y] := fun y hy => by
    unfold orderedChildren
    have hex : ∃ y', T.children x = {y'} := ⟨y, hy⟩
    simp only [hex, ↓reduceDIte]
    have hEq := Finset.singleton_inj.mp ((Classical.choose_spec hex).symm.trans hy)
    exact congrArg (fun w => [w]) hEq
  have h2 : ∀ y z, y ≠ z → T.children x = {y, z} →
      (orderedChildren T lt x = [y, z] ∧ lt z y = false) ∨
      (orderedChildren T lt x = [z, y] ∧ lt y z = false) := by
    intro y z hne hyz
    unfold orderedChildren
    have hnot1 : ¬ ∃ w, T.children x = {w} := fun ⟨w, hw⟩ => by
      have hc := congrArg Finset.card (hyz.symm.trans hw)
      rw [Finset.card_pair hne, Finset.card_singleton] at hc
      omega
    have hex2 : ∃ a b, a ≠ b ∧ T.children x = {a, b} := ⟨y, z, hne, hyz⟩
    simp only [hnot1, ↓reduceDIte, hex2]
    set a := Classical.choose hex2
    set b := Classical.choose (Classical.choose_spec hex2)
    have hab := Classical.choose_spec (Classical.choose_spec hex2)
    have hset : ({a, b} : Finset V) = {y, z} := hab.2.symm.trans hyz
    have ha_mem : a ∈ ({y, z} : Finset V) := hset ▸ Finset.mem_insert_self a {b}
    have hb_mem : b ∈ ({y, z} : Finset V) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    have hcases : (a = y ∧ b = z) ∨ (a = z ∧ b = y) := by
      rcases ha_mem with ha | ha <;> rcases hb_mem with hb | hb
      · exact absurd (ha.trans hb.symm) hab.1
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact absurd (ha.trans hb.symm) hab.1
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · change ((if lt b a then [b, a] else [a, b]) = [y, z] ∧ lt z y = false) ∨
        ((if lt b a then [b, a] else [a, b]) = [z, y] ∧ lt y z = false)
      rw [ha, hb]
      by_cases hlt : lt z y = true
      · right; simp [hlt, hasymm z y hlt]
      · left; simp [Bool.eq_false_iff.mpr hlt]
    · change ((if lt b a then [b, a] else [a, b]) = [y, z] ∧ lt z y = false) ∨
        ((if lt b a then [b, a] else [a, b]) = [z, y] ∧ lt y z = false)
      rw [ha, hb]
      by_cases hlt : lt y z = true
      · left; simp [hlt, hasymm y z hlt]
      · right; simp [Bool.eq_false_iff.mpr hlt]
  refine ⟨?_, ?_, h0, h1, h2⟩
  · rcases T.binary_children_cases hbin x with hemp | ⟨y, hy⟩ | ⟨y, z, hne, hyz⟩
    · rw [h0 hemp]; exact List.nodup_nil
    · rw [h1 y hy]; exact List.nodup_singleton y
    · rcases h2 y z hne hyz with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
        rw [heq] <;> simp [hne, Ne.symm hne]
  · intro w
    rcases T.binary_children_cases hbin x with hemp | ⟨y, hy⟩ | ⟨y, z, hne, hyz⟩
    · rw [h0 hemp, hemp]; simp
    · rw [h1 y hy, hy]; simp
    · rcases h2 y z hne hyz with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
        rw [heq, hyz] <;> simp [or_comm]

/-- Canonical binary tree encoding of the subtree of `BT` rooted at `x` under boundary colouring `π`,
using fuel `fuel` and child tie-breaking order `lt`. -/
noncomputable def encodeSubTD {V : Type*} [Fintype V] [DecidableEq V]
    (BT : BoundariedTD V) (ℓ numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (lt : V → V → Bool) :
    ℕ → V → LocalCol ℓ → Mso.BTree (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1))
  | 0, _, _ => .empty
  | fuel + 1, x, π =>
    let colMap := extendLocalCol ℓ (BT.bag x) (BT.bAdhesion x) π
    let bagCode := codeBag (k := ℓ) (lv := 2 ^ numColors) (le := 1)
      (bagStateLocal ℓ (BT.bag x) (BT.bAdhesion x) colMap)
    let items := (localAttachCodes ℓ numColors vcol (BT.bag x) (BT.bAdhesion x) (BT.edges x) colMap).map Prod.snd
    let rTree :=
      match orderedChildren BT.tree lt x with
      | [] => .empty
      | [y] => encodeSubTD BT ℓ numColors vcol lt fuel y (restrictLocalCol ℓ (BT.bAdhesion y) colMap)
      | [y, z] =>
        .node (codeGlue ℓ (2 ^ numColors) 1)
          (encodeSubTD BT ℓ numColors vcol lt fuel y (restrictLocalCol ℓ (BT.bAdhesion y) colMap))
          (encodeSubTD BT ℓ numColors vcol lt fuel z (restrictLocalCol ℓ (BT.bAdhesion z) colMap))
      | _ => .empty
    .node bagCode (chainOfCodes items) rTree

lemma encodeSubTD_congr {V : Type*} [Fintype V] [DecidableEq V]
    {BT : BoundariedTD V} (hbin : BT.tree.IsBinary) (ℓ numColors : ℕ)
    (vcol : ℕ → Fin (2 ^ numColors)) {lt : V → V → Bool}
    (hasymm : ∀ a b, lt a b = true → lt b a = false) :
    ∀ {f₁ f₂ : ℕ} {x : V} {π : LocalCol ℓ},
      BT.tree.height x ≤ f₁ → BT.tree.height x ≤ f₂ →
      encodeSubTD BT ℓ numColors vcol lt f₁ x π = encodeSubTD BT ℓ numColors vcol lt f₂ x π := by
  intro f₁
  induction f₁ with
  | zero => intro _ x _ h1 _; have := BT.tree.one_le_height x; omega
  | succ f₁ ih =>
    intro f₂ x π h1 h2
    cases f₂ with
    | zero => have := BT.tree.one_le_height x; omega
    | succ f₂ =>
      simp only [encodeSubTD]
      congr 1
      have hch_lt : ∀ y ∈ BT.tree.children x, BT.tree.height y < BT.tree.height x := fun y hy => by
        have hle := Finset.le_sup (f := BT.tree.height) hy
        rw [BT.tree.height_eq_succ_sup_children ⟨y, hy⟩]; omega
      have hspec := orderedChildren_spec hbin hasymm x
      rcases BT.tree.binary_children_cases hbin x with hemp | ⟨y, hy⟩ | ⟨y, z, hne, hyz⟩
      · rw [hspec.2.2.1 hemp]
      · rw [hspec.2.2.2.1 y hy]
        have hy_lt := hch_lt y (by rw [hy]; simp)
        exact ih (by omega) (by omega)
      · rcases hspec.2.2.2.2 y z hne hyz with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]
          have hy_lt := hch_lt y (by rw [hyz]; simp)
          have hz_lt := hch_lt z (by rw [hyz]; simp)
          simp only
          rw [ih (f₂ := f₂) (x := y) (by omega) (by omega), ih (f₂ := f₂) (x := z) (by omega) (by omega)]
        · rw [heq]
          have hy_lt := hch_lt y (by rw [hyz]; simp)
          have hz_lt := hch_lt z (by rw [hyz]; simp)
          simp only
          rw [ih (f₂ := f₂) (x := z) (by omega) (by omega), ih (f₂ := f₂) (x := y) (by omega) (by omega)]

/-- Canonical binary tree encoding of the subtree at `x` with boundary colouring `π`. -/
noncomputable def subTree {V : Type*} [Fintype V] [DecidableEq V]
    (BT : BoundariedTD V) (ℓ numColors : ℕ) (vcol : ℕ → Fin (2 ^ numColors))
    (lt : V → V → Bool) (x : V) (π : LocalCol ℓ) :
    Mso.BTree (Fin (treeAlphabetSize ℓ (2 ^ numColors) 1)) :=
  encodeSubTD BT ℓ numColors vcol lt (BT.tree.height x) x π

/-- Position of vertex `a ∈ BT.bComponent x` inside `subTree BT ℓ numColors vcol lt x π`. -/
noncomputable def subVertPosAux {V : Type*} [Fintype V] [DecidableEq V]
    (BT : BoundariedTD V) (lt : V → V → Bool) : ℕ → V → ℕ → Pos
  | 0, _, _ => []
  | fuel + 1, x, a =>
    if a ∈ BT.bag x \ BT.bAdhesion x then
      false :: List.replicate (natIdxOf a ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·))) false
    else
      match orderedChildren BT.tree lt x with
      | [y] => true :: subVertPosAux BT lt fuel y a
      | [y, z] =>
        if a ∈ BT.bComponent y then true :: false :: subVertPosAux BT lt fuel y a
        else true :: true :: subVertPosAux BT lt fuel z a
      | _ => []

lemma subVertPosAux_congr {V : Type*} [Fintype V] [DecidableEq V]
    {BT : BoundariedTD V} (hbin : BT.tree.IsBinary) {lt : V → V → Bool}
    (hasymm : ∀ a b, lt a b = true → lt b a = false) :
    ∀ {f₁ f₂ : ℕ} {x : V} {a : ℕ},
      BT.tree.height x ≤ f₁ → BT.tree.height x ≤ f₂ →
      subVertPosAux BT lt f₁ x a = subVertPosAux BT lt f₂ x a := by
  intro f₁
  induction f₁ with
  | zero => intro _ x _ h1 _; have := BT.tree.one_le_height x; omega
  | succ f₁ ih =>
    intro f₂ x a h1 h2
    cases f₂ with
    | zero => have := BT.tree.one_le_height x; omega
    | succ f₂ =>
      simp only [subVertPosAux]
      split_ifs
      · rfl
      · have hch_lt : ∀ y ∈ BT.tree.children x, BT.tree.height y < BT.tree.height x := fun y hy => by
          have hle := Finset.le_sup (f := BT.tree.height) hy
          rw [BT.tree.height_eq_succ_sup_children ⟨y, hy⟩]; omega
        have hspec := orderedChildren_spec hbin hasymm x
        rcases BT.tree.binary_children_cases hbin x with hemp | ⟨y, hy⟩ | ⟨y, z, hne, hyz⟩
        · rw [hspec.2.2.1 hemp]
        · rw [hspec.2.2.2.1 y hy]
          have hy_lt := hch_lt y (by rw [hy]; simp)
          simp only; congr 1; exact ih (x := y) (by omega) (by omega)
        · rcases hspec.2.2.2.2 y z hne hyz with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq]
            have hy_lt := hch_lt y (by rw [hyz]; simp)
            have hz_lt := hch_lt z (by rw [hyz]; simp)
            simp only; split_ifs
            · congr 2; exact ih (x := y) (by omega) (by omega)
            · congr 2; exact ih (x := z) (by omega) (by omega)
          · rw [heq]
            have hy_lt := hch_lt y (by rw [hyz]; simp)
            have hz_lt := hch_lt z (by rw [hyz]; simp)
            simp only; split_ifs
            · congr 2; exact ih (x := z) (by omega) (by omega)
            · congr 2; exact ih (x := y) (by omega) (by omega)

noncomputable def subVertPos {V : Type*} [Fintype V] [DecidableEq V]
    (BT : BoundariedTD V) (lt : V → V → Bool) (x : V) (a : ℕ) : Pos :=
  subVertPosAux BT lt (BT.tree.height x) x a

/-- Partition of `BT.bComponent x` into born vertices `bag x \ bAdhesion x` and child components. -/
lemma bComponent_partition {V : Type*} [Fintype V] [DecidableEq V]
    {BG : BoundariedGraph} {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG) (x : V) :
    (BT.tree.children x = ∅ → BT.bComponent x = BT.bag x \ BT.bAdhesion x) ∧
    (∀ y, BT.tree.children x = {y} →
      BT.bComponent x = (BT.bag x \ BT.bAdhesion x) ∪ BT.bComponent y ∧
      Disjoint (BT.bag x \ BT.bAdhesion x) (BT.bComponent y)) ∧
    (∀ y z, y ≠ z → BT.tree.children x = {y, z} →
      BT.bComponent x = (BT.bag x \ BT.bAdhesion x) ∪ BT.bComponent y ∪ BT.bComponent z ∧
      Disjoint (BT.bag x \ BT.bAdhesion x) (BT.bComponent y) ∧
      Disjoint (BT.bag x \ BT.bAdhesion x) (BT.bComponent z) ∧
      Disjoint (BT.bComponent y) (BT.bComponent z)) := by
  have hD := hBT.1.1
  have hdisj_bag_comp : ∀ c ∈ BT.tree.children x, Disjoint (BT.bag x) (BT.bComponent c) := by
    intro c hc
    have hpc : BT.tree.parent c = some x := (BT.tree.mem_children_iff).mp hc
    rw [Finset.disjoint_left]
    intro v hvx hvc
    have hvc_mem := Finset.mem_sdiff.mp hvc
    obtain ⟨w, hw_sub, hvw⟩ := (BT.mem_bags_iff).mp hvc_mem.1
    have hcx : BT.tree.Ancestor x c := BT.tree.ancestor_of_parent hpc
    have hcw : BT.tree.Ancestor c w := (BT.tree.mem_subtree_iff).mp hw_sub
    have hvc_bag : v ∈ BT.bag c := by
      have hvVG := hD.1 x hvx
      have htop_x := BT.toRootedTD.topNode_ancestor_of_mem_bag hD hvVG hvx
      exact BT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hD hvVG
        (BT.tree.ancestor_trans htop_x hcx) hcw hvw
    have hv_adh : v ∈ BT.bAdhesion c := by
      unfold BoundariedTD.bAdhesion; rw [hpc]; exact Finset.mem_inter.mpr ⟨hvc_bag, hvx⟩
    exact hvc_mem.2 hv_adh
  have hcomp_sub : ∀ c ∈ BT.tree.children x, BT.bComponent c ⊆ BT.bComponent x := by
    intro c hc v hv
    have hpc : BT.tree.parent c = some x := (BT.tree.mem_children_iff).mp hc
    have hvc_mem := Finset.mem_sdiff.mp hv
    obtain ⟨w, hw_sub, hvw⟩ := (BT.mem_bags_iff).mp hvc_mem.1
    refine Finset.mem_sdiff.mpr ⟨(BT.mem_bags_iff).mpr ⟨w, (BT.tree.mem_subtree_iff).mpr
      (BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpc) ((BT.tree.mem_subtree_iff).mp hw_sub)), hvw⟩, ?_⟩
    intro hv_adh
    exact Finset.disjoint_left.mp (hdisj_bag_comp c hc) (BT.bAdhesion_subset_bag hBT x hv_adh) hv
  have hcomp_disj_children : ∀ y z, y ≠ z → y ∈ BT.tree.children x → z ∈ BT.tree.children x →
      Disjoint (BT.bComponent y) (BT.bComponent z) := by
    intro y z hne hy hz
    rw [Finset.disjoint_left]
    intro v hvy hvz
    have hvy' := Finset.mem_sdiff.mp hvy
    have hvz' := Finset.mem_sdiff.mp hvz
    obtain ⟨wy, hwy_sub, hvwy⟩ := (BT.mem_bags_iff).mp hvy'.1
    obtain ⟨wz, hwz_sub, hvwz⟩ := (BT.mem_bags_iff).mp hvz'.1
    have hvVG := hD.1 wy hvwy
    have hpy : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy
    have hpz : BT.tree.parent z = some x := (BT.tree.mem_children_iff).mp hz
    have hywy : BT.tree.Ancestor y wy := (BT.tree.mem_subtree_iff).mp hwy_sub
    have hzwz : BT.tree.Ancestor z wz := (BT.tree.mem_subtree_iff).mp hwz_sub
    have htop_wy := BT.toRootedTD.topNode_ancestor_of_mem_bag hD hvVG hvwy
    have htop_wz := BT.toRootedTD.topNode_ancestor_of_mem_bag hD hvVG hvwz
    have hdisj_sub : ∀ u, ¬ (BT.tree.Ancestor y u ∧ BT.tree.Ancestor z u) := fun u ⟨h1, h2⟩ => by
      rcases BT.tree.ancestor_total h1 h2 with hyz | hzy
      · have := BT.tree.depth_le_of_ancestor hyz
        have hdy := BT.tree.depth_eq_succ_of_parent hpy
        have hdz := BT.tree.depth_eq_succ_of_parent hpz
        exact hne (BT.tree.eq_of_ancestor_of_depth_eq hyz (by omega))
      · have := BT.tree.depth_le_of_ancestor hzy
        have hdy := BT.tree.depth_eq_succ_of_parent hpy
        have hdz := BT.tree.depth_eq_succ_of_parent hpz
        exact hne (BT.tree.eq_of_ancestor_of_depth_eq hzy (by omega)).symm
    -- So `topNode v` cannot be in `subtree y` (else `Ancestor y wz`)!
    have htop_not_y : ¬ BT.tree.Ancestor y (BT.toRootedTD.topNode hD hvVG) := fun h =>
      hdisj_sub wz ⟨BT.tree.ancestor_trans h htop_wz, hzwz⟩
    have htop_x : BT.tree.Ancestor (BT.toRootedTD.topNode hD hvVG) x := by
      rcases BT.tree.ancestor_total htop_wy hywy with h | h
      · exact BT.tree.ancestor_parent_of_ne h (fun heq => htop_not_y (heq ▸ BT.tree.ancestor_refl y)) hpy
      · exact absurd h htop_not_y
    have hvx : v ∈ BT.bag x := BT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hD hvVG htop_x
      (BT.tree.ancestor_trans (BT.tree.ancestor_of_parent hpy) hywy) hvwy
    exact Finset.disjoint_left.mp (hdisj_bag_comp y hy) hvx hvy
  have hsub_mem_split : ∀ w ∈ BT.tree.subtree x, w = x ∨ ∃ c ∈ BT.tree.children x, w ∈ BT.tree.subtree c := by
    intro w hw
    by_cases hwx : w = x
    · exact Or.inl hwx
    · right
      have hxw : BT.tree.Ancestor x w := (BT.tree.mem_subtree_iff).mp hw
      have hex : ∀ d : ℕ, ∀ u, BT.tree.depth u = d → BT.tree.Ancestor x u → u ≠ x →
          ∃ c ∈ BT.tree.children x, BT.tree.Ancestor c u := by
        intro d; induction d with
        | zero =>
          intro u hdu hxu hne
          have hur := (BT.tree.depth_eq_zero_iff).mp hdu
          have hxr := BT.tree.ancestor_antisymm (BT.tree.root_ancestor x) (hur ▸ hxu)
          exact absurd (hur.trans hxr) hne
        | succ d ihd =>
          intro u hdu hxu hne
          cases hp : BT.tree.parent u with
          | none => rw [BT.tree.parent_eq_none_iff.mp hp, BT.tree.depth_root] at hdu; omega
          | some p =>
            by_cases hpx : p = x
            · exact ⟨u, (BT.tree.mem_children_iff).mpr (hpx ▸ hp), BT.tree.ancestor_refl u⟩
            · have hxp := BT.tree.ancestor_parent_of_ne hxu (Ne.symm hne) hp
              have hdp := BT.tree.depth_eq_succ_of_parent hp
              obtain ⟨c, hc, hcp⟩ := ihd p (by omega) hxp hpx
              exact ⟨c, hc, BT.tree.ancestor_trans hcp (BT.tree.ancestor_of_parent hp)⟩
      obtain ⟨c, hc, hcw⟩ := hex (BT.tree.depth w) w rfl hxw hwx
      exact ⟨c, hc, (BT.tree.mem_subtree_iff).mpr hcw⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hemp
    ext v
    simp only [BoundariedTD.bComponent, Finset.mem_sdiff, BT.mem_bags_iff]
    constructor
    · rintro ⟨⟨w, hw, hvw⟩, hvx⟩
      rcases hsub_mem_split w hw with rfl | ⟨c, hc, _⟩
      · exact ⟨hvw, hvx⟩
      · rw [hemp] at hc; exact absurd hc (Finset.notMem_empty _)
    · rintro ⟨hvx, hna⟩
      exact ⟨⟨x, BT.tree.self_mem_subtree x, hvx⟩, hna⟩
  · intro y hy
    have hy_ch : y ∈ BT.tree.children x := by rw [hy]; simp
    refine ⟨?_, Finset.disjoint_of_subset_left Finset.sdiff_subset (hdisj_bag_comp y hy_ch)⟩
    ext v
    simp only [Finset.mem_union]
    constructor
    · intro hv
      have hv' := Finset.mem_sdiff.mp hv
      by_cases hvx : v ∈ BT.bag x
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hvx, hv'.2⟩)
      · right
        obtain ⟨w, hw, hvw⟩ := (BT.mem_bags_iff).mp hv'.1
        rcases hsub_mem_split w hw with rfl | ⟨c, hc, hwc⟩
        · exact absurd hvw hvx
        · rw [hy, Finset.mem_singleton] at hc
          rcases hc with rfl
          refine Finset.mem_sdiff.mpr ⟨(BT.mem_bags_iff).mpr ⟨w, hwc, hvw⟩, fun hv_adh => ?_⟩
          have hpy : BT.tree.parent c = some x := (BT.tree.mem_children_iff).mp hy_ch
          unfold BoundariedTD.bAdhesion at hv_adh
          rw [hpy] at hv_adh
          exact hvx (Finset.mem_inter.mp hv_adh).2
    · rintro (hv | hv)
      · have hv' := Finset.mem_sdiff.mp hv
        exact Finset.mem_sdiff.mpr ⟨(BT.mem_bags_iff).mpr ⟨x, BT.tree.self_mem_subtree x, hv'.1⟩, hv'.2⟩
      · exact hcomp_sub y hy_ch hv
  · intro y z hne hyz
    have hy_ch : y ∈ BT.tree.children x := by rw [hyz]; simp
    have hz_ch : z ∈ BT.tree.children x := by rw [hyz]; simp
    refine ⟨?_,
      Finset.disjoint_of_subset_left Finset.sdiff_subset (hdisj_bag_comp y hy_ch),
      Finset.disjoint_of_subset_left Finset.sdiff_subset (hdisj_bag_comp z hz_ch),
      hcomp_disj_children y z hne hy_ch hz_ch⟩
    ext v
    simp only [Finset.mem_union]
    constructor
    · intro hv
      have hv' := Finset.mem_sdiff.mp hv
      by_cases hvx : v ∈ BT.bag x
      · exact Or.inl (Or.inl (Finset.mem_sdiff.mpr ⟨hvx, hv'.2⟩))
      · obtain ⟨w, hw, hvw⟩ := (BT.mem_bags_iff).mp hv'.1
        rcases hsub_mem_split w hw with rfl | ⟨c, hc, hwc⟩
        · exact absurd hvw hvx
        · rw [hyz, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with hcy | hcz
          · left; right
            rw [hcy] at hwc
            refine Finset.mem_sdiff.mpr ⟨(BT.mem_bags_iff).mpr ⟨w, hwc, hvw⟩, fun hv_adh => ?_⟩
            have hpy : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy_ch
            unfold BoundariedTD.bAdhesion at hv_adh; rw [hpy] at hv_adh
            exact hvx (Finset.mem_inter.mp hv_adh).2
          · right
            rw [hcz] at hwc
            refine Finset.mem_sdiff.mpr ⟨(BT.mem_bags_iff).mpr ⟨w, hwc, hvw⟩, fun hv_adh => ?_⟩
            have hpz : BT.tree.parent z = some x := (BT.tree.mem_children_iff).mp hz_ch
            unfold BoundariedTD.bAdhesion at hv_adh; rw [hpz] at hv_adh
            exact hvx (Finset.mem_inter.mp hv_adh).2
    · rintro ((hv | hv) | hv)
      · have hv' := Finset.mem_sdiff.mp hv
        exact Finset.mem_sdiff.mpr ⟨(BT.mem_bags_iff).mpr ⟨x, BT.tree.self_mem_subtree x, hv'.1⟩, hv'.2⟩
      · exact hcomp_sub y hy_ch hv
      · exact hcomp_sub z hz_ch hv

/-- Helper: at a leaf `l`, `graphEdgesFinset (BT.inducedBG hBT l)` equals `BT.edges l`. -/
lemma leaf_inducedBG_edges_eq {V : Type*} [Fintype V] [DecidableEq V]
    {BG : BoundariedGraph} {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    {l : V} (hleaf : BT.tree.children l = ∅) :
    graphEdgesFinset (BT.inducedBG hBT l) = BT.edges l := by
  classical
  have hsub_eq : BT.tree.subtree l = {l} := by
    ext w
    simp only [RootedTree.mem_subtree_iff, Finset.mem_singleton]
    constructor
    · intro hlw
      by_contra hne
      have hhex : ∀ d : ℕ, ∀ u, BT.tree.depth u = d → BT.tree.Ancestor l u → u ≠ l →
          ∃ c ∈ BT.tree.children l, BT.tree.Ancestor c u := by
        intro d; induction d with
        | zero =>
          intro u hdu hlu hne'
          have hur := (BT.tree.depth_eq_zero_iff).mp hdu
          have hlr := BT.tree.ancestor_antisymm (BT.tree.root_ancestor l) (hur ▸ hlu)
          exact absurd (hur.trans hlr) hne'
        | succ d ihd =>
          intro u hdu hlu hne'
          cases hp : BT.tree.parent u with
          | none => rw [BT.tree.parent_eq_none_iff.mp hp, BT.tree.depth_root] at hdu; omega
          | some p =>
            by_cases hpl : p = l
            · exact ⟨u, (BT.tree.mem_children_iff).mpr (hpl ▸ hp), BT.tree.ancestor_refl u⟩
            · have hlp := BT.tree.ancestor_parent_of_ne hlu (Ne.symm hne') hp
              have hdp := BT.tree.depth_eq_succ_of_parent hp
              obtain ⟨c, hc, hcp⟩ := ihd p (by omega) hlp hpl
              exact ⟨c, hc, BT.tree.ancestor_trans hcp (BT.tree.ancestor_of_parent hp)⟩
      obtain ⟨c, hc, _⟩ := hhex (BT.tree.depth w) w rfl hlw hne
      rw [hleaf] at hc; exact absurd hc (Finset.notMem_empty _)
    · rintro rfl; exact BT.tree.ancestor_refl _
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    unfold graphEdgesFinset
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Sym2.lift_mk,
      BoundariedTD.inducedBG, hsub_eq, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨_, _, he⟩; exact he
    · intro he
      obtain ⟨a, _, b, _, ha, hb, hadj, hsym, htop⟩ := (hBT.1.2 l s(u, v)).mp he
      have hspec := BT.toRootedTD.topEdgeNode_spec hBT.1.1 ha hb hadj
      rw [htop] at hspec
      have hne : u ≠ v := by
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact BG.G.ne_of_adj hadj
        · exact (BG.G.ne_of_adj hadj).symm
      have huv : u ∈ BT.bag l ∧ v ∈ BT.bag l := by
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hspec.1
        · exact ⟨hspec.1.2, hspec.1.1⟩
      refine ⟨⟨(u, v), ⟨(BT.mem_bags_iff).mpr ⟨l, by simp, huv.1⟩,
        (BT.mem_bags_iff).mpr ⟨l, by simp, huv.2⟩⟩, rfl⟩, hne, he⟩

/-- Helper: at a leaf `l`, `(BT.inducedBG hBT l).verts = BT.bag l`. -/
lemma leaf_inducedBG_verts_eq {V : Type*} [Fintype V] [DecidableEq V]
    {BG : BoundariedGraph} {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    {l : V} (hleaf : BT.tree.children l = ∅) :
    (BT.inducedBG hBT l).verts = BT.bag l := by
  ext v
  simp only [BoundariedTD.inducedBG, BT.mem_bags_iff]
  constructor
  · rintro ⟨w, hw, hvw⟩
    have hwl : w = l := by
      by_contra hne
      have hlw : BT.tree.Ancestor l w := (BT.tree.mem_subtree_iff).mp hw
      have hhex : ∀ d : ℕ, ∀ u, BT.tree.depth u = d → BT.tree.Ancestor l u → u ≠ l →
          ∃ c ∈ BT.tree.children l, BT.tree.Ancestor c u := by
        intro d; induction d with
        | zero =>
          intro u hdu hlu hne'
          have hur := (BT.tree.depth_eq_zero_iff).mp hdu
          have hlr := BT.tree.ancestor_antisymm (BT.tree.root_ancestor l) (hur ▸ hlu)
          exact absurd (hur.trans hlr) hne'
        | succ d ihd =>
          intro u hdu hlu hne'
          cases hp : BT.tree.parent u with
          | none => rw [BT.tree.parent_eq_none_iff.mp hp, BT.tree.depth_root] at hdu; omega
          | some p =>
            by_cases hpl : p = l
            · exact ⟨u, (BT.tree.mem_children_iff).mpr (hpl ▸ hp), BT.tree.ancestor_refl u⟩
            · have hlp := BT.tree.ancestor_parent_of_ne hlu (Ne.symm hne') hp
              have hdp := BT.tree.depth_eq_succ_of_parent hp
              obtain ⟨c, hc, hcp⟩ := ihd p (by omega) hlp hpl
              exact ⟨c, hc, BT.tree.ancestor_trans hcp (BT.tree.ancestor_of_parent hp)⟩
      obtain ⟨c, hc, _⟩ := hhex (BT.tree.depth w) w rfl hlw hne
      rw [hleaf] at hc; exact absurd hc (Finset.notMem_empty _)
    exact hwl ▸ hvw
  · intro hv; exact ⟨l, BT.tree.self_mem_subtree l, hv⟩

/-! ### Section 3C: `ValidTreeEncoding` bridge from `subTree BT.tree.root π0` -/

/-- Top-down greedy boundary colouring `nodeBndCol` and bag colouring `nodeBagCol` on a `BoundariedTD`. -/
noncomputable def nodeBndColAux {V : Type*} [Fintype V] [DecidableEq V]
    (BT : BoundariedTD V) (ℓ : ℕ) : ℕ → V → LocalCol ℓ
  | 0, _ => fun _ => ⟨0, by omega⟩
  | d + 1, x =>
    match BT.tree.parent x with
    | none => fun _ => ⟨0, by omega⟩
    | some p =>
      let colP := extendLocalCol ℓ (BT.bag p) (BT.bAdhesion p) (nodeBndColAux BT ℓ d p)
      restrictLocalCol ℓ (BT.bAdhesion x) colP

noncomputable def nodeBndCol {V : Type*} [Fintype V] [DecidableEq V]
    (BT : BoundariedTD V) (ℓ : ℕ) (x : V) : LocalCol ℓ :=
  nodeBndColAux BT ℓ (BT.tree.depth x) x

noncomputable def nodeBagCol {V : Type*} [Fintype V] [DecidableEq V]
    (BT : BoundariedTD V) (ℓ : ℕ) (x : V) : ℕ → Fin (ℓ + 1) :=
  extendLocalCol ℓ (BT.bag x) (BT.bAdhesion x) (nodeBndCol BT ℓ x)

lemma nodeBndCol_root {V : Type*} [Fintype V] [DecidableEq V]
    (BT : BoundariedTD V) (ℓ : ℕ) :
    nodeBndCol BT ℓ BT.tree.root = fun _ => ⟨0, by omega⟩ := by
  unfold nodeBndCol; rw [BT.tree.depth_root]; rfl

lemma nodeBndCol_parent {V : Type*} [Fintype V] [DecidableEq V]
    (BT : BoundariedTD V) (ℓ : ℕ) {x p : V} (hp : BT.tree.parent x = some p) :
    nodeBndCol BT ℓ x = restrictLocalCol ℓ (BT.bAdhesion x) (nodeBagCol BT ℓ p) := by
  unfold nodeBndCol nodeBagCol
  rw [BT.tree.depth_eq_succ_of_parent hp]
  simp only [nodeBndColAux, hp]
  rfl

lemma nodeBagCol_inj_and_agree {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ}
    {BG : BoundariedGraph} {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (hW : BT.toRootedTD.WidthAtMost ℓ) (hbnd : BG.bnd = ∅) :
    (∀ x : V, (nodeBndCol BT ℓ x).InjectiveOn (BT.bAdhesion x).card ∧
      ∀ u ∈ BT.bag x, ∀ v ∈ BT.bag x, nodeBagCol BT ℓ x u = nodeBagCol BT ℓ x v → u = v) ∧
    (∀ x p : V, BT.tree.parent x = some p → ∀ v ∈ BT.bAdhesion x,
      nodeBagCol BT ℓ x v = nodeBagCol BT ℓ p v) := by
  have h1 : ∀ d : ℕ, ∀ x : V, BT.tree.depth x = d →
      (nodeBndCol BT ℓ x).InjectiveOn (BT.bAdhesion x).card ∧
      ∀ u ∈ BT.bag x, ∀ v ∈ BT.bag x, nodeBagCol BT ℓ x u = nodeBagCol BT ℓ x v → u = v := by
    intro d
    induction d with
    | zero =>
      intro x hdx
      have hxr := (BT.tree.depth_eq_zero_iff).mp hdx
      subst hxr
      have hadh0 : BT.bAdhesion BT.tree.root = ∅ := by
        unfold BoundariedTD.bAdhesion; rw [BT.tree.parent_root, hBT.2.2, hbnd]
      have hinj0 : (nodeBndCol BT ℓ BT.tree.root).InjectiveOn (BT.bAdhesion BT.tree.root).card := by
        rw [hadh0, Finset.card_empty]; intro i _ hi; omega
      exact ⟨hinj0, extendLocalCol_inj (BT.bAdhesion_subset_bag hBT _) (hW _) hinj0⟩
    | succ d ih =>
      intro x hdx
      cases hp : BT.tree.parent x with
      | none => rw [BT.tree.parent_eq_none_iff.mp hp, BT.tree.depth_root] at hdx; omega
      | some p =>
        have hdp := BT.tree.depth_eq_succ_of_parent hp
        have hihp := (ih p (by omega)).2
        have hadh_sub_p : BT.bAdhesion x ⊆ BT.bag p := by
          unfold BoundariedTD.bAdhesion; rw [hp]; exact Finset.inter_subset_right
        have hinjx : (nodeBndCol BT ℓ x).InjectiveOn (BT.bAdhesion x).card := by
          rw [nodeBndCol_parent BT ℓ hp]
          exact restrictLocalCol_injectiveOn fun u hu v hv => hihp u (hadh_sub_p hu) v (hadh_sub_p hv)
        exact ⟨hinjx, extendLocalCol_inj (BT.bAdhesion_subset_bag hBT x) (hW x) hinjx⟩
  refine ⟨fun x => h1 (BT.tree.depth x) x rfl, fun x p hp v hv => ?_⟩
  unfold nodeBagCol
  rw [nodeBndCol_parent BT ℓ hp]
  have hcard : (BT.bAdhesion x).card ≤ ℓ + 1 :=
    le_trans (Finset.card_le_card (BT.bAdhesion_subset_bag hBT x)) (hW x)
  exact extendLocalCol_restrictLocalCol_agree hcard hv

private lemma subTree_validTreeEncoding_empty {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n = 0)
    {BG : BoundariedGraph} (hBG_V : BG.verts = Finset.range G.n)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    {lt : V → V → Bool} :
    let π0 : LocalCol ℓ := fun _ => ⟨0, by omega⟩
    ∃ E : Mso.ValidTreeEncoding G.toLabelledGraph (2 ^ numColors) 1 ℓ,
      E.tree = subTree BT ℓ numColors G.colorMask lt BT.tree.root π0 ∧
      ∀ v : Fin G.n, E.vertPos ⟨v.1, v.2⟩ = subVertPos BT lt BT.tree.root v.1 := by
  intro π0
  have hm0 : G.toGraph.m = 0 := by
    unfold Graph.m ColoredGraph.toGraph
    simp [hn0]
  have hall_empty : ∀ x : V, BT.bag x = ∅ ∧ BT.edges x = ∅ := by
    intro x
    have hbag0 : BT.bag x = ∅ := by
      ext v; simp only [Finset.notMem_empty, iff_false]
      intro hv
      have := hBT.1.1.1 x hv
      rw [hBG_V, hn0] at this; simp at this
    have hedge0 : BT.edges x = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      intro he
      obtain ⟨a, ha, _, _, _, _, _, _, _⟩ := (hBT.1.2 x e).mp he
      rw [hBG_V, hn0] at ha; simp at ha
    exact ⟨hbag0, hedge0⟩
  have hno_ve : ∀ (f : ℕ) (x : V) (π : LocalCol ℓ) (p : Pos) (a : Fin (treeAlphabetSize ℓ (2 ^ numColors) 1)),
      (encodeSubTD BT ℓ numColors G.colorMask lt f x π).labelAt? p = some a →
      isVertCode ℓ (2 ^ numColors) 1 a = false ∧ isEdgeCode ℓ (2 ^ numColors) 1 a = false := by
    intro f; induction f with
    | zero => intro _ _ _ _ h; simp [encodeSubTD, Mso.BTree.labelAt?] at h
    | succ f ih =>
      intro x π p a h
      have ⟨hb0, he0⟩ := hall_empty x
      have hitems0 : localAttachCodes ℓ numColors G.colorMask (BT.bag x) (BT.bAdhesion x) (BT.edges x)
          (extendLocalCol ℓ (BT.bag x) (BT.bAdhesion x) π) = [] := by
        simp [localAttachCodes, hb0, he0, sortedEdgePairs]
      simp only [encodeSubTD, hitems0, List.map_nil, chainOfCodes] at h
      cases p with
      | nil =>
        simp only [Mso.BTree.labelAt?, Option.some.injEq] at h
        subst h; exact ⟨isVertCode_codeBag _, isEdgeCode_codeBag _⟩
      | cons dir p' =>
        cases dir
        · simp [Mso.BTree.labelAt?] at h
        · simp only [Mso.BTree.labelAt?] at h
          cases hcs : orderedChildren BT.tree lt x with
          | nil => rw [hcs] at h; simp [Mso.BTree.labelAt?] at h
          | cons y rest =>
            cases rest with
            | nil => rw [hcs] at h; exact ih y _ p' a h
            | cons z rest2 =>
              cases rest2 with
              | nil =>
                rw [hcs] at h
                cases p' with
                | nil =>
                  simp only [Mso.BTree.labelAt?, Option.some.injEq] at h
                  subst h; exact ⟨isVertCode_codeGlue _ _ _, isEdgeCode_codeGlue _ _ _⟩
                | cons d2 p'' =>
                  cases d2
                  · exact ih y _ p'' a h
                  · exact ih z _ p'' a h
              | cons _ _ => rw [hcs] at h; simp [Mso.BTree.labelAt?] at h
  refine ⟨{
    tree := subTree BT ℓ numColors G.colorMask lt BT.tree.root π0
    vertPos := fun v => absurd v.2 (by simp [ColoredGraph.toLabelledGraph, ColoredGraph.toGraph, hn0])
    edgePos := fun e => absurd e.2 (by simp [ColoredGraph.toLabelledGraph, hm0])
    vertPos_inj := fun v => absurd v.2 (by simp [ColoredGraph.toLabelledGraph, ColoredGraph.toGraph, hn0])
    edgePos_inj := fun e => absurd e.2 (by simp [ColoredGraph.toLabelledGraph, hm0])
    vert_label := fun v => absurd v.2 (by simp [ColoredGraph.toLabelledGraph, ColoredGraph.toGraph, hn0])
    vert_surj := fun p a h hv => by
      have := (hno_ve _ _ _ p a h).1; rw [this] at hv; cases hv
    edge_label := fun e => absurd e.2 (by simp [ColoredGraph.toLabelledGraph, hm0])
    edge_surj := fun p a h he => by
      have := (hno_ve _ _ _ p a h).2; rw [this] at he; cases he
    inc_iff := fun v => absurd v.2 (by simp [ColoredGraph.toLabelledGraph, ColoredGraph.toGraph, hn0])
  }, rfl, fun v => absurd v.2 (by omega)⟩

private noncomputable def subTreeEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) : V ≃ Fin (Fintype.card V) :=
  let e0 := Fintype.equivFin V
  e0.trans (Equiv.swap (e0 T.root) ⟨0, Fintype.card_pos_iff.mpr ⟨T.root⟩⟩)

private lemma subTreeEquiv_root {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) :
    subTreeEquiv T T.root = ⟨0, Fintype.card_pos_iff.mpr ⟨T.root⟩⟩ := by
  simp [subTreeEquiv]

private lemma subTreeEquiv_symm_zero {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V) :
    (subTreeEquiv T).symm ⟨0, Fintype.card_pos_iff.mpr ⟨T.root⟩⟩ = T.root := by
  rw [Equiv.symm_apply_eq]; exact (subTreeEquiv_root T).symm

private noncomputable def subTreeTfin {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) : RootedTree (Fin (Fintype.card V)) where
  root := ⟨0, Fintype.card_pos_iff.mpr ⟨T.root⟩⟩
  parent := fun i => (T.parent ((subTreeEquiv T).symm i)).map (subTreeEquiv T)
  parent_root := by rw [subTreeEquiv_symm_zero, T.parent_root]; rfl
  reaches_root := fun i => by
    obtain ⟨k, hk⟩ := T.reaches_root ((subTreeEquiv T).symm i)
    refine ⟨k, ?_⟩
    have hstep_comm : ∀ n (o : Option V),
        (parentStep fun j : Fin (Fintype.card V) =>
          (T.parent ((subTreeEquiv T).symm j)).map (subTreeEquiv T))^[n] (o.map (subTreeEquiv T)) =
        ((parentStep T.parent)^[n] o).map (subTreeEquiv T) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ihn =>
        intro o
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ihn]
        cases o with
        | none => rfl
        | some x => simp [parentStep]
    have h1 := hstep_comm k (some ((subTreeEquiv T).symm i))
    simp only [Option.map_some, Equiv.apply_symm_apply] at h1
    rw [h1, hk]; simp [subTreeEquiv_root]

private noncomputable def subTreeDfin {V : Type*} [Fintype V] [DecidableEq V]
    (BT : BoundariedTD V) : RootedTD (Fin (Fintype.card V)) :=
  { tree := subTreeTfin BT.tree, bag := fun i => BT.bag ((subTreeEquiv BT.tree).symm i) }

private lemma subTreeDfin_isRootedTD {V : Type*} [Fintype V] [DecidableEq V]
    {numColors : ℕ} (G : ColoredGraph numColors)
    {BG : BoundariedGraph} (hBG_V : BG.verts = Finset.range G.n) (hBG_G : BG.G = G.adj)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG) :
    (subTreeDfin BT).IsRootedTD G.toGraph.adj (Finset.range G.toGraph.n) := by
  have hD_orig : BT.toRootedTD.IsRootedTD G.toGraph.adj (Finset.range G.toGraph.n) := by
    rw [G.toGraph_adj]; simpa [hBG_V, hBG_G, ColoredGraph.toGraph] using hBT.1.1
  let eV := subTreeEquiv BT.tree
  let hiso : (subTreeTfin BT.tree).toSimpleGraph ≃g BT.tree.toSimpleGraph := {
    toEquiv := eV.symm
    map_rel_iff' := fun {a b} => by
      simp only [RootedTree.toSimpleGraph, subTreeTfin, eV, Option.map_eq_some_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl ⟨(subTreeEquiv BT.tree).symm b, h, (subTreeEquiv BT.tree).apply_symm_apply b⟩
        · exact Or.inr ⟨(subTreeEquiv BT.tree).symm a, h, (subTreeEquiv BT.tree).apply_symm_apply a⟩
      · rintro (⟨p, hp, hpb⟩ | ⟨p, hp, hpa⟩)
        · exact Or.inl (((Equiv.symm_apply_eq (subTreeEquiv BT.tree)).mpr hpb.symm) ▸ hp)
        · exact Or.inr (((Equiv.symm_apply_eq (subTreeEquiv BT.tree)).mpr hpa.symm) ▸ hp)
  }
  refine ⟨fun i => hD_orig.1 (eV.symm i),
    fun v hv => by obtain ⟨x, hx⟩ := hD_orig.2.1 v hv; exact ⟨eV x, by simpa [subTreeDfin, eV] using hx⟩,
    fun u hu v hv hadj => by
      obtain ⟨x, hx1, hx2⟩ := hD_orig.2.2.1 u hu v hv hadj
      exact ⟨eV x, by simpa [subTreeDfin, eV] using hx1, by simpa [subTreeDfin, eV] using hx2⟩,
    fun v hv => by
      have hconn := hD_orig.2.2.2 v hv
      obtain ⟨⟨x₀, hx₀⟩⟩ := hconn.nonempty
      refine { preconnected := fun a b => ?_, nonempty := ⟨⟨eV x₀, by simpa [subTreeDfin, eV] using hx₀⟩⟩ }
      obtain ⟨p⟩ := hconn.preconnected ⟨eV.symm a.1, a.2⟩ ⟨eV.symm b.1, b.2⟩
      let f : (BT.tree.toSimpleGraph.induce {x : V | v ∈ BT.bag x}) →g
          ((subTreeTfin BT.tree).toSimpleGraph.induce {i : Fin (Fintype.card V) | v ∈ (subTreeDfin BT).bag i}) :=
        ⟨fun y => ⟨eV y.1, by
           change v ∈ BT.bag (eV.symm (eV y.1))
           rw [Equiv.symm_apply_apply]; exact y.2⟩,
         fun {y₁ y₂} hadj => hiso.map_rel_iff.mp (by
           dsimp only [Function.Embedding.subtype_apply]
           change BT.tree.toSimpleGraph.Adj (eV.symm (eV y₁.1)) (eV.symm (eV y₂.1))
           rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
           exact hadj)⟩
      have hp' := p.map f
      have hfa : f ⟨eV.symm a.1, a.2⟩ = a := Subtype.ext (eV.apply_symm_apply a.1)
      have hfb : f ⟨eV.symm b.1, b.2⟩ = b := Subtype.ext (eV.apply_symm_apply b.1)
      rw [← hfa, ← hfb]
      exact SimpleGraph.Walk.reachable hp'⟩

private lemma subTreeDecomp_k {V : Type*} [Fintype V] [DecidableEq V]
    {numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0) (BT : BoundariedTD V) :
    (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).k = Fintype.card V := by
  simp [rootedTDToTreeDecomp, ColoredGraph.toGraph, hn0, TreeDecomp.k]

private noncomputable def subTreeEFin {V : Type*} [Fintype V] [DecidableEq V]
    {numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0) (BT : BoundariedTD V) :
    V ≃ Fin (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).k :=
  (subTreeEquiv BT.tree).trans (finCongr (subTreeDecomp_k G hn0 BT).symm)

private lemma subTreeEFin_root {V : Type*} [Fintype V] [DecidableEq V]
    {numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0) (BT : BoundariedTD V) :
    subTreeEFin G hn0 BT BT.tree.root =
      ⟨0, by rw [subTreeDecomp_k G hn0 BT]; exact Fintype.card_pos_iff.mpr ⟨BT.tree.root⟩⟩ := by
  ext; simp [subTreeEFin, subTreeEquiv_root]

private lemma subTreeDecomp_bag {V : Type*} [Fintype V] [DecidableEq V]
    {numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0) (BT : BoundariedTD V)
    (t : Fin (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).k) :
    (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).bag t =
      BT.bag ((subTreeEFin G hn0 BT).symm t) := by
  have hDk := subTreeDecomp_k G hn0 BT
  have ht : t.1 < Fintype.card V := by have := t.isLt; omega
  have hlen : ((List.finRange (Fintype.card V)).map fun i => ((subTreeDfin BT).bag i).toList).length =
      Fintype.card V := by simp
  ext v
  simp only [rootedTDToTreeDecomp, ColoredGraph.toGraph, hn0, ↓reduceIte, TreeDecomp.bag,
    List.getD_eq_getElem _ _ (by omega : t.1 < ((List.finRange (Fintype.card V)).map
      fun i => ((subTreeDfin BT).bag i).toList).length),
    List.getElem_map, List.getElem_finRange, List.mem_toFinset, Finset.mem_toList]
  rfl

private lemma subTreeDecomp_parent_adj {V : Type*} [Fintype V] [DecidableEq V]
    {numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0) (BT : BoundariedTD V)
    (t : Fin (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).k)
    (ht0 : t ≠ ⟨0, by rw [subTreeDecomp_k G hn0 BT]; exact Fintype.card_pos_iff.mpr ⟨BT.tree.root⟩⟩) :
    ∃ p : V, BT.tree.parent ((subTreeEFin G hn0 BT).symm t) = some p ∧
      (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).tree.Adj t (subTreeEFin G hn0 BT p) := by
  have hDk := subTreeDecomp_k G hn0 BT
  have hxne : (subTreeEFin G hn0 BT).symm t ≠ BT.tree.root := fun h =>
    ht0 (by rw [← subTreeEFin_root G hn0 BT, ← h, Equiv.apply_symm_apply])
  cases hp : BT.tree.parent ((subTreeEFin G hn0 BT).symm t) with
  | none => exact absurd (BT.tree.parent_eq_none_iff.mp hp) hxne
  | some p =>
    refine ⟨p, rfl, ?_⟩
    have hne_tp : t ≠ subTreeEFin G hn0 BT p := fun h => by
      have := (Equiv.symm_apply_eq (subTreeEFin G hn0 BT)).mpr h
      exact BT.tree.parent_ne_self _ (this ▸ hp)
    refine ⟨hne_tp, (t.1, (subTreeEFin G hn0 BT p).1), ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp only [rootedTDToTreeDecomp, ColoredGraph.toGraph, hn0, ↓reduceIte,
      List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
    refine ⟨t.cast hDk, subTreeEquiv BT.tree p, ?_, Prod.ext rfl rfl⟩
    simp only [subTreeDfin, subTreeTfin, Option.map_eq_some_iff]
    exact ⟨p, by convert hp using 2; simp [subTreeEFin]; exact Fin.ext rfl, rfl⟩

private noncomputable def subTreeRooting {V : Type*} [Fintype V] [DecidableEq V]
    {numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0) (BT : BoundariedTD V) :
    Mso.TreeRooting (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)) where
  pos_k := by rw [subTreeDecomp_k G hn0 BT]; exact Fintype.card_pos_iff.mpr ⟨BT.tree.root⟩
  parent := fun t =>
    match BT.tree.parent ((subTreeEFin G hn0 BT).symm t) with
    | none => ⟨0, by rw [subTreeDecomp_k G hn0 BT]; exact Fintype.card_pos_iff.mpr ⟨BT.tree.root⟩⟩
    | some p => subTreeEFin G hn0 BT p
  depth := fun t => BT.tree.depth ((subTreeEFin G hn0 BT).symm t)
  parent_root := by
    have h0 : (subTreeEFin G hn0 BT).symm
        ⟨0, by rw [subTreeDecomp_k G hn0 BT]; exact Fintype.card_pos_iff.mpr ⟨BT.tree.root⟩⟩ = BT.tree.root := by
      rw [Equiv.symm_apply_eq]; exact (subTreeEFin_root G hn0 BT).symm
    simp [h0, BT.tree.parent_root]
  depth_root := by
    have h0 : (subTreeEFin G hn0 BT).symm
        ⟨0, by rw [subTreeDecomp_k G hn0 BT]; exact Fintype.card_pos_iff.mpr ⟨BT.tree.root⟩⟩ = BT.tree.root := by
      rw [Equiv.symm_apply_eq]; exact (subTreeEFin_root G hn0 BT).symm
    simp [h0, BT.tree.depth_root]
  adj_parent := fun t ht0 => by
    obtain ⟨p, hp, hadj⟩ := subTreeDecomp_parent_adj G hn0 BT t ht0
    simp [hp, hadj]
  depth_parent := fun t ht0 => by
    obtain ⟨p, hp, _⟩ := subTreeDecomp_parent_adj G hn0 BT t ht0
    simp only [hp, Equiv.symm_apply_apply]
    exact BT.tree.depth_eq_succ_of_parent hp

private lemma subTreeRooting_anc_iff {V : Type*} [Fintype V] [DecidableEq V]
    {numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0) (BT : BoundariedTD V)
    (a b : Fin (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).k) :
    (subTreeRooting G hn0 BT).IsAncestor a b ↔
      BT.tree.Ancestor ((subTreeEFin G hn0 BT).symm a) ((subTreeEFin G hn0 BT).symm b) := by
  have hpar_comm : ∀ n (b : Fin (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).k),
      BT.tree.step^[n] (some ((subTreeEFin G hn0 BT).symm b)) =
        if n ≤ BT.tree.depth ((subTreeEFin G hn0 BT).symm b)
        then some ((subTreeEFin G hn0 BT).symm ((subTreeRooting G hn0 BT).parent^[n] b)) else none := by
    intro n; induction n with
    | zero => intro b; simp
    | succ n ihn =>
      intro b
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      cases hp : BT.tree.parent ((subTreeEFin G hn0 BT).symm b) with
      | none =>
        have hbr := BT.tree.parent_eq_none_iff.mp hp
        have hd0 : BT.tree.depth ((subTreeEFin G hn0 BT).symm b) = 0 := by rw [hbr, BT.tree.depth_root]
        have hstep0 : BT.tree.step (some ((subTreeEFin G hn0 BT).symm b)) = none := by
          simp [RootedTree.step, parentStep, hp]
        rw [hstep0, BT.tree.step_iterate_none, hd0, if_neg (by omega)]
      | some p =>
        have hdp := BT.tree.depth_eq_succ_of_parent hp
        have hRp : (subTreeRooting G hn0 BT).parent b = subTreeEFin G hn0 BT p := by
          simp [subTreeRooting, hp]
        have hstep1 : BT.tree.step (some ((subTreeEFin G hn0 BT).symm b)) = some p := by
          simp [RootedTree.step, parentStep, hp]
        have ihp := ihn (subTreeEFin G hn0 BT p)
        rw [Equiv.symm_apply_apply] at ihp
        rw [hstep1, hRp, ihp]
        have hiff : n ≤ BT.tree.depth p ↔ n + 1 ≤ BT.tree.depth ((subTreeEFin G hn0 BT).symm b) := by omega
        simp [hiff]
  constructor
  · rintro ⟨k, hk⟩
    have hle := (subTreeRooting G hn0 BT).depth_le_of_isAncestor ⟨k, hk⟩
    have hit := (subTreeRooting G hn0 BT).iterate_parent_eq_of_isAncestor ⟨k, hk⟩
    refine ⟨(subTreeRooting G hn0 BT).depth b - (subTreeRooting G hn0 BT).depth a, ?_⟩
    rw [hpar_comm]
    have h1 : (subTreeRooting G hn0 BT).depth b - (subTreeRooting G hn0 BT).depth a ≤
        BT.tree.depth ((subTreeEFin G hn0 BT).symm b) := by dsimp only [subTreeRooting]; omega
    simp [h1, hit]
  · rintro ⟨k, hk⟩
    have h1 := hpar_comm k b
    rw [hk] at h1
    by_cases hle : k ≤ BT.tree.depth ((subTreeEFin G hn0 BT).symm b)
    · rw [if_pos hle] at h1
      exact ⟨k, (subTreeEFin G hn0 BT).symm.injective (Option.some.inj h1).symm⟩
    · rw [if_neg hle] at h1; cases h1

private lemma nodeBagCol_const_up {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ : ℕ} {BG : BoundariedGraph} (hBG_bnd : BG.bnd = ∅)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG) (hW : BT.toRootedTD.WidthAtMost ℓ)
    (v : ℕ) (hv : v ∈ BG.verts) (x : V) (hvx : v ∈ BT.bag x) :
    nodeBagCol BT ℓ x v = nodeBagCol BT ℓ (BT.toRootedTD.topNode hBT.1.1 hv) v := by
  have hcol_agree := (nodeBagCol_inj_and_agree hBT hW hBG_bnd).2
  suffices h : ∀ d : ℕ, ∀ y : V, BT.tree.depth y = d → v ∈ BT.bag y →
      nodeBagCol BT ℓ y v = nodeBagCol BT ℓ (BT.toRootedTD.topNode hBT.1.1 hv) v from
    h (BT.tree.depth x) x rfl hvx
  intro d; induction d with
  | zero =>
    intro y hdy hvy
    have hyr := (BT.tree.depth_eq_zero_iff).mp hdy
    subst hyr
    have hanc := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 hv hvy
    have htop_r := BT.tree.ancestor_antisymm (BT.tree.root_ancestor _) hanc
    exact congrArg (fun w => nodeBagCol BT ℓ w v) htop_r
  | succ d ihd =>
    intro y hdy hvy
    by_cases hytop : y = BT.toRootedTD.topNode hBT.1.1 hv
    · rw [hytop]
    · cases hp : BT.tree.parent y with
      | none => rw [BT.tree.parent_eq_none_iff.mp hp, BT.tree.depth_root] at hdy; omega
      | some p =>
        have hanc := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 hv hvy
        have htop_p := BT.tree.ancestor_parent_of_ne hanc (Ne.symm hytop) hp
        have hvp : v ∈ BT.bag p := BT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hBT.1.1 hv
          htop_p (BT.tree.ancestor_of_parent hp) hvy
        have hv_adh : v ∈ BT.bAdhesion y := by
          unfold BoundariedTD.bAdhesion; rw [hp]; exact Finset.mem_inter.mpr ⟨hvy, hvp⟩
        rw [hcol_agree y p hp v hv_adh]
        have hdp := BT.tree.depth_eq_succ_of_parent hp
        exact ihd p (by omega) hvp

private lemma subTree_born_iff {V : Type*} [Fintype V] [DecidableEq V]
    {numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0)
    {BG : BoundariedGraph} (hBG_V : BG.verts = Finset.range G.n) (hBG_bnd : BG.bnd = ∅)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (x : V) (v : Fin G.toLabelledGraph.graph.n) :
    v.1 ∈ BT.bag x \ BT.bAdhesion x ↔
      subTreeEFin G hn0 BT (BT.toRootedTD.topNode hBT.1.1 (hBG_V ▸ Finset.mem_range.mpr v.2)) =
        subTreeEFin G hn0 BT x := by
  have hvBG : v.1 ∈ BG.verts := hBG_V ▸ Finset.mem_range.mpr v.2
  constructor
  · intro hv
    obtain ⟨hvx, hvna⟩ := Finset.mem_sdiff.mp hv
    have hanc := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 hvBG hvx
    suffices heq : BT.toRootedTD.topNode hBT.1.1 hvBG = x from congrArg (subTreeEFin G hn0 BT) heq
    by_contra hne
    cases hp : BT.tree.parent x with
    | none =>
      have hxr := BT.tree.parent_eq_none_iff.mp hp
      have htop_r := BT.tree.ancestor_antisymm (BT.tree.root_ancestor _) (hxr ▸ hanc)
      exact hne (htop_r.symm.trans hxr.symm)
    | some p =>
      have htop_p := BT.tree.ancestor_parent_of_ne hanc hne hp
      have hvp := BT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hBT.1.1 hvBG
        htop_p (BT.tree.ancestor_of_parent hp) hvx
      exact hvna (by unfold BoundariedTD.bAdhesion; rw [hp]; exact Finset.mem_inter.mpr ⟨hvx, hvp⟩)
  · intro hEq
    have hxtop : BT.toRootedTD.topNode hBT.1.1 hvBG = x := (subTreeEFin G hn0 BT).injective hEq
    refine Finset.mem_sdiff.mpr ⟨hxtop ▸ BT.toRootedTD.topNode_mem_bag hBT.1.1 hvBG, fun hv_adh => ?_⟩
    unfold BoundariedTD.bAdhesion at hv_adh
    cases hp : BT.tree.parent x with
    | none => rw [hp, hBT.2.2, hBG_bnd] at hv_adh; exact Finset.notMem_empty _ hv_adh
    | some p =>
      rw [hp] at hv_adh
      have hvp := (Finset.mem_inter.mp hv_adh).2
      have hxp := BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 hvBG hvp
      rw [hxtop] at hxp
      have h1 := BT.tree.depth_le_of_ancestor hxp
      have h2 := BT.tree.depth_eq_succ_of_parent hp
      omega

private lemma subTree_owner_iff {V : Type*} [Fintype V] [DecidableEq V]
    {numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0)
    {BG : BoundariedGraph} (hBG_V : BG.verts = Finset.range G.n) (hBG_G : BG.G = G.adj)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (x : V) (j : Fin G.toLabelledGraph.graph.m) :
    G.edgeOfFin j ∈ BT.edges x ↔
      (let e := G.toGraph.edge j
       have hends := G.toGraph_isValid e (List.getElem_mem j.2)
       subTreeEFin G hn0 BT (BT.toRootedTD.topEdgeNode hBT.1.1
         (hBG_V ▸ Finset.mem_range.mpr hends.1) (hBG_V ▸ Finset.mem_range.mpr hends.2))) =
        subTreeEFin G hn0 BT x := by
  have hends := G.toGraph_isValid (G.toGraph.edge j) (List.getElem_mem j.2)
  have haBG : (G.toGraph.edge j).1 ∈ BG.verts := hBG_V ▸ Finset.mem_range.mpr hends.1
  have hbBG : (G.toGraph.edge j).2 ∈ BG.verts := hBG_V ▸ Finset.mem_range.mpr hends.2
  have hlt_j := G.edgeOfFin_lt j
  have hadj_j : BG.G.Adj (G.toGraph.edge j).1 (G.toGraph.edge j).2 := by
    rw [hBG_G]; exact ⟨Nat.ne_of_lt hlt_j, G.edgeOfFin_mem j⟩
  constructor
  · intro he
    obtain ⟨a, _, b, _, ha, hb, hadj_ab, hsym, htop⟩ := (hBT.1.2 x (G.edgeOfFin j)).mp he
    suffices heq : BT.toRootedTD.topEdgeNode hBT.1.1 haBG hbBG = x from congrArg (subTreeEFin G hn0 BT) heq
    have hspec1 := BT.toRootedTD.topEdgeNode_spec hBT.1.1 haBG hbBG hadj_j
    have hspec2 := BT.toRootedTD.topEdgeNode_spec hBT.1.1 ha hb hadj_ab
    rw [htop] at hspec2
    have hxab : (G.toGraph.edge j).1 ∈ BT.bag x ∧ (G.toGraph.edge j).2 ∈ BT.bag x := by
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by rw [h1]; exact hspec2.1.1, by rw [h2]; exact hspec2.1.2⟩
      · exact ⟨by rw [h1]; exact hspec2.1.2, by rw [h2]; exact hspec2.1.1⟩
    have h1 := hspec1.2 x hxab.1 hxab.2
    have h2 : BT.tree.Ancestor x (BT.toRootedTD.topEdgeNode hBT.1.1 haBG hbBG) := by
      set tn := BT.toRootedTD.topEdgeNode hBT.1.1 haBG hbBG
      have htn : (G.toGraph.edge j).1 ∈ BT.bag tn ∧ (G.toGraph.edge j).2 ∈ BT.bag tn := hspec1.1
      rcases Sym2.eq_iff.mp hsym with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact htop ▸ hspec2.2 tn (h1' ▸ htn.1) (h2' ▸ htn.2)
      · exact htop ▸ hspec2.2 tn (h2' ▸ htn.2) (h1' ▸ htn.1)
    exact BT.tree.ancestor_antisymm h1 h2
  · intro hEq
    have hxtop : BT.toRootedTD.topEdgeNode hBT.1.1 haBG hbBG = x := (subTreeEFin G hn0 BT).injective hEq
    exact (hBT.1.2 x (G.edgeOfFin j)).mpr
      ⟨(G.toGraph.edge j).1, haBG, (G.toGraph.edge j).2, hbBG, haBG, hbBG, hadj_j, rfl, hxtop⟩

private noncomputable def subTreeAttachFn {V : Type*} [Fintype V] [DecidableEq V]
    {numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0) (BT : BoundariedTD V)
    (t : Fin (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).k) :
    List (AttachItem G.toLabelledGraph.graph) :=
  let x := (subTreeEFin G hn0 BT).symm t
  let vItems : List (AttachItem G.toLabelledGraph.graph) :=
    ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·)).filterMap fun v =>
      if hv : v < G.n then some (.vert ⟨v, hv⟩) else none
  let eItems : List (AttachItem G.toLabelledGraph.graph) :=
    (sortedEdgePairs (BT.edges x)).filterMap fun p =>
      ((List.finRange G.toGraph.m).find? fun j => decide (G.toGraph.edge j = p)).map AttachItem.edge
  vItems ++ eItems

private noncomputable def subTreeChildrenFn {V : Type*} [Fintype V] [DecidableEq V]
    {numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0) (BT : BoundariedTD V)
    (lt : V → V → Bool) (t : Fin (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).k) :
    List (Fin (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).k) :=
  (orderedChildren BT.tree lt ((subTreeEFin G hn0 BT).symm t)).map (subTreeEFin G hn0 BT)

private noncomputable def subTreeBagEncoding {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0)
    {BG : BoundariedGraph} (hBG_V : BG.verts = Finset.range G.n)
    (hBG_G : BG.G = G.adj) (hBG_bnd : BG.bnd = ∅)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (hbin : BT.tree.IsBinary) (hW : BT.toRootedTD.WidthAtMost ℓ)
    {lt : V → V → Bool} (hasymm : ∀ a b, lt a b = true → lt b a = false) :
    Mso.BagEncoding G.toLabelledGraph (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)) (2 ^ numColors) 1 ℓ where
  validL := G.toLabelledGraph_isValid
  validD := rootedTDToTreeDecomp_isTreeDecomposition G.toGraph_isValid (subTreeDfin_isRootedTD G hBG_V hBG_G hBT)
  rooting := subTreeRooting G hn0 BT
  birth := fun v => subTreeEFin G hn0 BT (BT.toRootedTD.topNode hBT.1.1 (hBG_V ▸ Finset.mem_range.mpr v.2))
  col := fun v => nodeBagCol BT ℓ (BT.toRootedTD.topNode hBT.1.1 (hBG_V ▸ Finset.mem_range.mpr v.2)) v.1
  owner := fun j =>
    let e := G.toGraph.edge j
    have hends := G.toGraph_isValid e (List.getElem_mem j.2)
    subTreeEFin G hn0 BT (BT.toRootedTD.topEdgeNode hBT.1.1
      (hBG_V ▸ Finset.mem_range.mpr hends.1) (hBG_V ▸ Finset.mem_range.mpr hends.2))
  birth_mem := fun v => by
    rw [subTreeDecomp_bag G hn0, Equiv.symm_apply_apply]
    exact BT.toRootedTD.topNode_mem_bag hBT.1.1 (hBG_V ▸ Finset.mem_range.mpr v.2)
  birth_anc := fun v t hvt => by
    rw [subTreeRooting_anc_iff G hn0, Equiv.symm_apply_apply]
    rw [subTreeDecomp_bag G hn0] at hvt
    exact BT.toRootedTD.topNode_ancestor_of_mem_bag hBT.1.1 (hBG_V ▸ Finset.mem_range.mpr v.2) hvt
  col_inj := fun t u v hut hvt heq => by
    rw [subTreeDecomp_bag G hn0] at hut hvt
    have hu := nodeBagCol_const_up hBG_bnd hBT hW u.1 (hBG_V ▸ Finset.mem_range.mpr u.2) ((subTreeEFin G hn0 BT).symm t) hut
    have hv := nodeBagCol_const_up hBG_bnd hBT hW v.1 (hBG_V ▸ Finset.mem_range.mpr v.2) ((subTreeEFin G hn0 BT).symm t) hvt
    exact Fin.ext (((nodeBagCol_inj_and_agree hBT hW hBG_bnd).1 ((subTreeEFin G hn0 BT).symm t)).2
      u.1 hut v.1 hvt (hu.trans (heq.trans hv.symm)))
  owner_mem := fun j => by
    have hends := G.toGraph_isValid (G.toGraph.edge j) (List.getElem_mem j.2)
    have haBG : (G.toGraph.edge j).1 ∈ BG.verts := hBG_V ▸ Finset.mem_range.mpr hends.1
    have hbBG : (G.toGraph.edge j).2 ∈ BG.verts := hBG_V ▸ Finset.mem_range.mpr hends.2
    have hadj_j : BG.G.Adj (G.toGraph.edge j).1 (G.toGraph.edge j).2 := by
      rw [hBG_G]; exact ⟨Nat.ne_of_lt (G.edgeOfFin_lt j), G.edgeOfFin_mem j⟩
    rw [subTreeDecomp_bag G hn0, Equiv.symm_apply_apply]
    exact (BT.toRootedTD.topEdgeNode_spec hBT.1.1 haBG hbBG hadj_j).1
  attach := subTreeAttachFn G hn0 BT
  attach_nodup := fun t => by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · refine List.Nodup.filterMap ?_ (Finset.sort_nodup _ _)
      intro a b c ha hb
      simp only [Option.mem_def] at ha hb
      by_cases ha' : a < G.n
      · rw [dif_pos ha'] at ha
        by_cases hb' : b < G.n
        · rw [dif_pos hb'] at hb
          have := (Option.some.inj ha).trans (Option.some.inj hb).symm
          exact congrArg Fin.val (AttachItem.vert.inj this)
        · rw [dif_neg hb'] at hb; cases hb
      · rw [dif_neg ha'] at ha; cases ha
    · refine List.Nodup.filterMap ?_ (sortedEdgePairs_nodup _)
      intro p q c hp hq
      simp only [Option.mem_def] at hp hq
      cases hf1 : (List.finRange G.toGraph.m).find? (fun j => decide (G.toGraph.edge j = p)) with
      | none => rw [hf1] at hp; cases hp
      | some j₁ =>
        cases hf2 : (List.finRange G.toGraph.m).find? (fun j => decide (G.toGraph.edge j = q)) with
        | none => rw [hf2] at hq; cases hq
        | some j₂ =>
          rw [hf1] at hp; rw [hf2] at hq
          dsimp only [Option.map] at hp hq
          have hj_eq : j₂ = j₁ := AttachItem.edge.inj ((Option.some.inj hq).trans (Option.some.inj hp).symm)
          subst hj_eq
          have h1 : G.toGraph.edge j₂ = p := by simpa using List.find?_some hf1
          have h2 : G.toGraph.edge j₂ = q := by simpa using List.find?_some hf2
          exact h1.symm.trans h2
    · intro a ha b hb hEq
      simp only [List.mem_filterMap] at ha hb
      rcases ha with ⟨u, _, ha'⟩
      rcases hb with ⟨p, _, hb'⟩
      by_cases hlt : u < G.n
      · rw [dif_pos hlt] at ha'
        cases hf : (List.finRange G.toGraph.m).find? (fun j => decide (G.toGraph.edge j = p)) with
        | none => rw [hf] at hb'; cases hb'
        | some j =>
          rw [hf] at hb'; dsimp only [Option.map] at hb'
          have h1 : AttachItem.vert ⟨u, hlt⟩ = a := Option.some.inj ha'
          have h2 : AttachItem.edge j = b := Option.some.inj hb'
          rw [← h1, ← h2] at hEq
          cases hEq
      · rw [dif_neg hlt] at ha'; cases ha'
  attach_vert_iff := fun t v => by
    have hlt : v.1 < G.n := v.2
    simp only [subTreeAttachFn, List.mem_append, List.mem_filterMap, Finset.mem_sort]
    constructor
    · rintro (⟨u, hu, hite⟩ | ⟨p, _, hbad⟩)
      · by_cases hu' : u < G.n
        · rw [dif_pos hu'] at hite
          have hEq : u = v.1 := congrArg Fin.val (AttachItem.vert.inj (Option.some.inj hite))
          subst hEq
          have := (subTree_born_iff G hn0 hBG_V hBG_bnd hBT ((subTreeEFin G hn0 BT).symm t) v).mp hu
          simpa using this
        · rw [dif_neg hu'] at hite; cases hite
      · cases hf : (List.finRange G.toGraph.m).find? (fun j => decide (G.toGraph.edge j = p)) with
        | none => rw [hf] at hbad; cases hbad
        | some j => rw [hf] at hbad; dsimp only [Option.map] at hbad; cases Option.some.inj hbad
    · intro hbirth
      left
      refine ⟨v.1, (subTree_born_iff G hn0 hBG_V hBG_bnd hBT ((subTreeEFin G hn0 BT).symm t) v).mpr
        (by simpa using hbirth), by simp [hlt]⟩
  attach_edge_iff := fun t j => by
    simp only [subTreeAttachFn, List.mem_append, List.mem_filterMap, Finset.mem_sort,
      mem_sortedEdgePairs_iff]
    constructor
    · rintro (⟨u, _, hite⟩ | ⟨p, ⟨ed, hed, rfl⟩, hmap⟩)
      · by_cases hu' : u < G.n
        · rw [dif_pos hu'] at hite; cases Option.some.inj hite
        · rw [dif_neg hu'] at hite; cases hite
      · cases hf : (List.finRange G.toGraph.m).find? (fun k => decide (G.toGraph.edge k = canonEdgePair ed)) with
        | none => rw [hf] at hmap; cases hmap
        | some j' =>
          rw [hf] at hmap; dsimp only [Option.map] at hmap
          have hjj : j' = j := AttachItem.edge.inj (Option.some.inj hmap)
          subst hjj
          have hp : G.toGraph.edge j' = canonEdgePair ed := by simpa using List.find?_some hf
          have hed_eq : G.edgeOfFin j' = ed := by
            unfold ColoredGraph.edgeOfFin
            rw [hp, sym2_canonEdgePair]
          have := (subTree_owner_iff G hn0 hBG_V hBG_G hBT ((subTreeEFin G hn0 BT).symm t) j').mp (hed_eq.symm ▸ hed)
          simpa using this
    · intro hown
      right
      have hmem_ed : G.edgeOfFin j ∈ BT.edges ((subTreeEFin G hn0 BT).symm t) :=
        (subTree_owner_iff G hn0 hBG_V hBG_G hBT ((subTreeEFin G hn0 BT).symm t) j).mpr (by simpa using hown)
      have hpair : canonEdgePair (G.edgeOfFin j) = G.toGraph.edge j := by
        have hlt := G.edgeOfFin_lt j
        unfold ColoredGraph.edgeOfFin
        rw [canonEdgePair_mk, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      refine ⟨G.toGraph.edge j, ⟨G.edgeOfFin j, hmem_ed, hpair⟩, ?_⟩
      have hne : (List.finRange G.toGraph.m).find? (fun k => decide (G.toGraph.edge k = G.toGraph.edge j)) ≠ none := by
        intro h0
        have := List.find?_eq_none.mp h0 j (List.mem_finRange j)
        simp at this
      cases hf : (List.finRange G.toGraph.m).find? (fun k => decide (G.toGraph.edge k = G.toGraph.edge j)) with
      | none => exact absurd hf hne
      | some k =>
        have hk : G.toGraph.edge k = G.toGraph.edge j := by simpa using List.find?_some hf
        have hkj : k = j := Fin.ext ((List.Nodup.getElem_inj_iff G.toGraph_edges_nodup).mp hk)
        dsimp only [Option.map]; rw [hkj]
  children := subTreeChildrenFn G hn0 BT lt
  children_nodup := fun t => (orderedChildren_spec hbin hasymm ((subTreeEFin G hn0 BT).symm t)).1.map (subTreeEFin G hn0 BT).injective
  children_mem_iff := fun t s => by
    simp only [subTreeChildrenFn, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy_ch := ((orderedChildren_spec hbin hasymm ((subTreeEFin G hn0 BT).symm t)).2.1 y).mp hy
      have hpy : BT.tree.parent y = some ((subTreeEFin G hn0 BT).symm t) := (BT.tree.mem_children_iff).mp hy_ch
      refine ⟨fun h0 => ?_, by simp [subTreeRooting, hpy]⟩
      have hyr : y = BT.tree.root := (subTreeEFin G hn0 BT).injective (h0.trans (subTreeEFin_root G hn0 BT).symm)
      rw [hyr, BT.tree.parent_root] at hpy; cases hpy
    · rintro ⟨hs0, hps⟩
      have hs_ne : (subTreeEFin G hn0 BT).symm s ≠ BT.tree.root := fun h =>
        hs0 (by change s = ⟨0, _⟩; rw [← subTreeEFin_root G hn0 BT, ← h, Equiv.apply_symm_apply])
      cases hp : BT.tree.parent ((subTreeEFin G hn0 BT).symm s) with
      | none => exact absurd (BT.tree.parent_eq_none_iff.mp hp) hs_ne
      | some p =>
        have hpt : subTreeEFin G hn0 BT p = t := by simpa [subTreeRooting, hp] using hps
        have hp_eq : p = (subTreeEFin G hn0 BT).symm t := by rw [← hpt, Equiv.symm_apply_apply]
        refine ⟨(subTreeEFin G hn0 BT).symm s,
          ((orderedChildren_spec hbin hasymm ((subTreeEFin G hn0 BT).symm t)).2.1 _).mpr
            ((BT.tree.mem_children_iff).mpr (hp_eq ▸ hp)), Equiv.apply_symm_apply _ _⟩

private lemma subTree_bagState_eq {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0)
    {BG : BoundariedGraph} (hBG_V : BG.verts = Finset.range G.n)
    (hBG_G : BG.G = G.adj) (hBG_bnd : BG.bnd = ∅)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (hbin : BT.tree.IsBinary) (hW : BT.toRootedTD.WidthAtMost ℓ)
    {lt : V → V → Bool} (hasymm : ∀ a b, lt a b = true → lt b a = false) (x : V) :
    (subTreeBagEncoding G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm).bagState (subTreeEFin G hn0 BT x) =
      bagStateLocal ℓ (BT.bag x) (BT.bAdhesion x) (nodeBagCol BT ℓ x) := by
  let B := subTreeBagEncoding G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm
  funext c
  unfold Mso.BagEncoding.bagState bagStateLocal
  have h2_iff : (∃ v : Fin G.toLabelledGraph.graph.n,
      v.1 ∈ (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).bag (subTreeEFin G hn0 BT x) ∧
      B.col v = c ∧ B.birth v = subTreeEFin G hn0 BT x) ↔
      (∃ v ∈ BT.bag x \ BT.bAdhesion x, nodeBagCol BT ℓ x v = c) := by
    constructor
    · rintro ⟨v, hvD, hvc, hvb⟩
      rw [subTreeDecomp_bag G hn0, Equiv.symm_apply_apply] at hvD
      have hvborn := (subTree_born_iff G hn0 hBG_V hBG_bnd hBT x v).mpr hvb
      have hcolv := nodeBagCol_const_up hBG_bnd hBT hW v.1 (hBG_V ▸ Finset.mem_range.mpr v.2) x hvD
      exact ⟨v.1, hvborn, hcolv.trans hvc⟩
    · rintro ⟨v, hv, hvc⟩
      have hvbag := (Finset.mem_sdiff.mp hv).1
      have hvlt : v < G.toLabelledGraph.graph.n := Finset.mem_range.mp (hBG_V ▸ hBT.1.1.1 x hvbag)
      have hcolv := nodeBagCol_const_up hBG_bnd hBT hW v (hBT.1.1.1 x hvbag) x hvbag
      exact ⟨⟨v, hvlt⟩, by rw [subTreeDecomp_bag G hn0, Equiv.symm_apply_apply]; exact hvbag,
        hcolv.symm.trans hvc, (subTree_born_iff G hn0 hBG_V hBG_bnd hBT x ⟨v, hvlt⟩).mp hv⟩
  have h1_iff : (∃ v : Fin G.toLabelledGraph.graph.n,
      v.1 ∈ (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).bag (subTreeEFin G hn0 BT x) ∧
      B.col v = c) ↔
      (∃ v ∈ BT.bag x \ BT.bAdhesion x, nodeBagCol BT ℓ x v = c) ∨
      (∃ v ∈ BT.bAdhesion x, nodeBagCol BT ℓ x v = c) := by
    constructor
    · rintro ⟨v, hvD, hvc⟩
      rw [subTreeDecomp_bag G hn0, Equiv.symm_apply_apply] at hvD
      have hcolv := nodeBagCol_const_up hBG_bnd hBT hW v.1 (hBG_V ▸ Finset.mem_range.mpr v.2) x hvD
      by_cases hv_adh : v.1 ∈ BT.bAdhesion x
      · exact Or.inr ⟨v.1, hv_adh, hcolv.trans hvc⟩
      · exact Or.inl ⟨v.1, Finset.mem_sdiff.mpr ⟨hvD, hv_adh⟩, hcolv.trans hvc⟩
    · rintro (⟨v, hv, hvc⟩ | ⟨v, hv, hvc⟩)
      · have hvbag := (Finset.mem_sdiff.mp hv).1
        have hvlt : v < G.toLabelledGraph.graph.n := Finset.mem_range.mp (hBG_V ▸ hBT.1.1.1 x hvbag)
        have hcolv := nodeBagCol_const_up hBG_bnd hBT hW v (hBT.1.1.1 x hvbag) x hvbag
        exact ⟨⟨v, hvlt⟩, by rw [subTreeDecomp_bag G hn0, Equiv.symm_apply_apply]; exact hvbag, hcolv.symm.trans hvc⟩
      · have hvbag := BT.bAdhesion_subset_bag hBT x hv
        have hvlt : v < G.toLabelledGraph.graph.n := Finset.mem_range.mp (hBG_V ▸ hBT.1.1.1 x hvbag)
        have hcolv := nodeBagCol_const_up hBG_bnd hBT hW v (hBT.1.1.1 x hvbag) x hvbag
        exact ⟨⟨v, hvlt⟩, by rw [subTreeDecomp_bag G hn0, Equiv.symm_apply_apply]; exact hvbag, hcolv.symm.trans hvc⟩
  by_cases h2 : ∃ v ∈ BT.bag x \ BT.bAdhesion x, nodeBagCol BT ℓ x v = c
  · rw [if_pos (h2_iff.mpr h2), if_pos h2]
  · have h2' : ¬ ∃ v : Fin G.toLabelledGraph.graph.n,
        v.1 ∈ (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).bag (subTreeEFin G hn0 BT x) ∧
        B.col v = c ∧ B.birth v = subTreeEFin G hn0 BT x := fun h => h2 (h2_iff.mp h)
    rw [if_neg h2', if_neg h2]
    by_cases h1 : ∃ v ∈ BT.bAdhesion x, nodeBagCol BT ℓ x v = c
    · rw [if_pos (h1_iff.mpr (Or.inr h1)), if_pos h1]
    · have h1' : ¬ ∃ v : Fin G.toLabelledGraph.graph.n,
          v.1 ∈ (rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).bag (subTreeEFin G hn0 BT x) ∧
          B.col v = c := fun h => (h1_iff.mp h).elim h2 h1
      rw [if_neg h1', if_neg h1]

private lemma subTree_attach_codes_eq {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0)
    {BG : BoundariedGraph} (hBG_V : BG.verts = Finset.range G.n)
    (hBG_G : BG.G = G.adj) (hBG_bnd : BG.bnd = ∅)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (hbin : BT.tree.IsBinary) (hW : BT.toRootedTD.WidthAtMost ℓ)
    {lt : V → V → Bool} (hasymm : ∀ a b, lt a b = true → lt b a = false) (x : V) :
    ((subTreeBagEncoding G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm).attach (subTreeEFin G hn0 BT x)).map
      (subTreeBagEncoding G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm).itemCode =
    (localAttachCodes ℓ numColors G.colorMask (BT.bag x) (BT.bAdhesion x) (BT.edges x)
      (nodeBagCol BT ℓ x)).map Prod.snd := by
  let B := subTreeBagEncoding G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm
  change (B.attach (subTreeEFin G hn0 BT x)).map B.itemCode = _
  simp only [B, subTreeBagEncoding, subTreeAttachFn, localAttachCodes, Equiv.symm_apply_apply, List.map_append]
  congr 1
  · have hv_all : ∀ v ∈ (BT.bag x \ BT.bAdhesion x).sort (· ≤ ·), v < G.n := fun v hv =>
      Finset.mem_range.mp (hBG_V ▸ hBT.1.1.1 x (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hv)).1)
    have hv_bag : ∀ v ∈ (BT.bag x \ BT.bAdhesion x).sort (· ≤ ·), v ∈ BT.bag x := fun v hv =>
      (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hv)).1
    generalize (BT.bag x \ BT.bAdhesion x).sort (· ≤ ·) = xs at hv_all hv_bag ⊢
    induction xs with
    | nil => rfl
    | cons v vs ihv =>
      have hvlt := hv_all v List.mem_cons_self
      have hvbg := hv_bag v List.mem_cons_self
      simp only [List.filterMap_cons, hvlt, ↓reduceDIte, List.map_cons]
      congr 1
      · unfold Mso.BagEncoding.itemCode
        have hcolv := (nodeBagCol_const_up hBG_bnd hBT hW v (hBT.1.1.1 x hvbg) x hvbg).symm
        have hlbl : (⟨G.toLabelledGraph.vLabel[v]'(by simp [ColoredGraph.toLabelledGraph, hvlt]),
            by simp [ColoredGraph.toLabelledGraph, (G.colorMask v).2]⟩ : Fin (2 ^ numColors)) =
            G.colorMask v := by
          ext; simp [ColoredGraph.toLabelledGraph, hvlt]
        change codeVert (nodeBagCol BT ℓ (BT.toRootedTD.topNode hBT.1.1 _) v) _ =
          codeVert (nodeBagCol BT ℓ x v) (G.colorMask v)
        rw [hcolv, hlbl]
      · exact ihv (fun u hu => hv_all u (List.mem_cons_of_mem _ hu))
          (fun u hu => hv_bag u (List.mem_cons_of_mem _ hu))
  · have hp_all : ∀ p ∈ sortedEdgePairs (BT.edges x),
        ∃ j : Fin G.toGraph.m, G.toGraph.edge j = p ∧ p.1 ∈ BT.bag x ∧ p.2 ∈ BT.bag x := by
      intro p hp
      obtain ⟨ed, hed, rfl⟩ := (mem_sortedEdgePairs_iff _ _).mp hp
      obtain ⟨a, _, b, _, ha, hb, hadj, hsym, htop⟩ := (hBT.1.2 x ed).mp hed
      have hspec := BT.toRootedTD.topEdgeNode_spec hBT.1.1 ha hb hadj
      rw [htop] at hspec
      have hed_G : ed ∈ G.edges := by rw [hBG_G] at hadj; exact hsym.symm ▸ hadj.2
      obtain ⟨j, hj⟩ := G.edgeOfFin_surjective hed_G
      have hpair_eq : canonEdgePair ed = G.toGraph.edge j := by
        rw [← hj]
        have hlt := G.edgeOfFin_lt j
        unfold ColoredGraph.edgeOfFin
        rw [canonEdgePair_mk, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      have hmem_ab : (canonEdgePair ed).1 ∈ BT.bag x ∧ (canonEdgePair ed).2 ∈ BT.bag x := by
        have hsym_cp : s((canonEdgePair ed).1, (canonEdgePair ed).2) = s(a, b) :=
          (sym2_canonEdgePair ed).trans hsym
        have h1 : (canonEdgePair ed).1 ∈ s(a, b) := hsym_cp ▸ Sym2.mem_mk_left _ _
        have h2 : (canonEdgePair ed).2 ∈ s(a, b) := hsym_cp ▸ Sym2.mem_mk_right _ _
        rw [Sym2.mem_iff] at h1 h2
        constructor
        · rcases h1 with h1 | h1 <;> rw [h1]; exact hspec.1.1; exact hspec.1.2
        · rcases h2 with h2 | h2 <;> rw [h2]; exact hspec.1.1; exact hspec.1.2
      exact ⟨j, hpair_eq.symm, hmem_ab.1, hmem_ab.2⟩
    generalize sortedEdgePairs (BT.edges x) = ps at hp_all ⊢
    induction ps with
    | nil => rfl
    | cons p ps ihp =>
      obtain ⟨j, hj_eq, hp1, hp2⟩ := hp_all p List.mem_cons_self
      have hfind : (List.finRange G.toGraph.m).find? (fun k => decide (G.toGraph.edge k = p)) = some j := by
        have hne : (List.finRange G.toGraph.m).find? (fun k => decide (G.toGraph.edge k = p)) ≠ none := by
          intro h0
          have := List.find?_eq_none.mp h0 j (List.mem_finRange j)
          simp [hj_eq] at this
        cases hf : (List.finRange G.toGraph.m).find? (fun k => decide (G.toGraph.edge k = p)) with
        | none => exact absurd hf hne
        | some k =>
          have hk : G.toGraph.edge k = p := by simpa using List.find?_some hf
          have hkj : k = j := Fin.ext ((List.Nodup.getElem_inj_iff G.toGraph_edges_nodup).mp (hk.trans hj_eq.symm))
          rw [hkj]
      rw [List.filterMap_cons, hfind]
      dsimp only [Option.map]
      simp only [List.map_cons]
      congr 1
      · unfold Mso.BagEncoding.itemCode
        have hends := G.toGraph_isValid (G.toGraph.edge j) (List.getElem_mem j.2)
        have h1 : (G.toGraph.edge j).1 = p.1 := congrArg Prod.fst hj_eq
        have h2 : (G.toGraph.edge j).2 = p.2 := congrArg Prod.snd hj_eq
        have hp1' : (G.toGraph.edge j).1 ∈ BT.bag x := h1.symm ▸ hp1
        have hp2' : (G.toGraph.edge j).2 ∈ BT.bag x := h2.symm ▸ hp2
        have hc1 : B.col ⟨(G.toGraph.edge j).1, hends.1⟩ = nodeBagCol BT ℓ x p.1 := by
          rw [← h1]; exact (nodeBagCol_const_up hBG_bnd hBT hW (G.toGraph.edge j).1 (hBT.1.1.1 x hp1') x hp1').symm
        have hc2 : B.col ⟨(G.toGraph.edge j).2, hends.2⟩ = nodeBagCol BT ℓ x p.2 := by
          rw [← h2]; exact (nodeBagCol_const_up hBG_bnd hBT hW (G.toGraph.edge j).2 (hBT.1.1.1 x hp2') x hp2').symm
        change codeEdge (B.col ⟨(G.toGraph.edge j).1, hends.1⟩) (B.col ⟨(G.toGraph.edge j).2, hends.2⟩) _ =
          codeEdge (nodeBagCol BT ℓ x p.1) (nodeBagCol BT ℓ x p.2) ⟨0, by omega⟩
        rw [hc1, hc2]
        exact congrArg (codeEdge (nodeBagCol BT ℓ x p.1) (nodeBagCol BT ℓ x p.2)) (Subsingleton.elim _ _)
      · exact ihp fun q hq => hp_all q (List.mem_cons_of_mem _ hq)

private lemma subTree_chain_eq {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0)
    {BG : BoundariedGraph} (hBG_V : BG.verts = Finset.range G.n)
    (hBG_G : BG.G = G.adj) (hBG_bnd : BG.bnd = ∅)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (hbin : BT.tree.IsBinary) (hW : BT.toRootedTD.WidthAtMost ℓ)
    {lt : V → V → Bool} (hasymm : ∀ a b, lt a b = true → lt b a = false) (x : V) :
    (subTreeBagEncoding G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm).attachChain
      ((subTreeBagEncoding G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm).attach (subTreeEFin G hn0 BT x)) =
    chainOfCodes ((localAttachCodes ℓ numColors G.colorMask (BT.bag x) (BT.bAdhesion x) (BT.edges x)
      (nodeBagCol BT ℓ x)).map Prod.snd) := by
  rw [← subTree_attach_codes_eq G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm x]
  generalize (subTreeBagEncoding G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm).attach (subTreeEFin G hn0 BT x) = as
  induction as with
  | nil => rfl
  | cons a as ih => simp [Mso.BagEncoding.attachChain, chainOfCodes, ih]

private lemma subTree_born_idx {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0)
    {BG : BoundariedGraph} (hBG_V : BG.verts = Finset.range G.n)
    (hBG_G : BG.G = G.adj) (hBG_bnd : BG.bnd = ∅)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (hbin : BT.tree.IsBinary) (hW : BT.toRootedTD.WidthAtMost ℓ)
    {lt : V → V → Bool} (hasymm : ∀ a b, lt a b = true → lt b a = false)
    (x : V) (v : Fin G.n) (hv : v.1 ∈ BT.bag x \ BT.bAdhesion x) :
    Mso.BagEncoding.idxOf (AttachItem.vert ⟨v.1, v.2⟩)
      ((subTreeBagEncoding G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm).attach (subTreeEFin G hn0 BT x)) =
    natIdxOf v.1 ((BT.bag x \ BT.bAdhesion x).sort (· ≤ ·)) := by
  have hv_all : ∀ u ∈ (BT.bag x \ BT.bAdhesion x).sort (· ≤ ·), u < G.n := fun u hu =>
    Finset.mem_range.mp (hBG_V ▸ hBT.1.1.1 x (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hu)).1)
  have hmem : v.1 ∈ (BT.bag x \ BT.bAdhesion x).sort (· ≤ ·) := (Finset.mem_sort _).mpr hv
  dsimp only [subTreeBagEncoding, subTreeAttachFn]
  rw [Equiv.symm_apply_apply]
  generalize (BT.bag x \ BT.bAdhesion x).sort (· ≤ ·) = xs at hv_all hmem ⊢
  generalize ((sortedEdgePairs (BT.edges x)).filterMap _) = eItems
  induction xs with
  | nil => cases hmem
  | cons u us ihu =>
    have hult := hv_all u List.mem_cons_self
    simp only [List.filterMap_cons, hult, ↓reduceDIte, List.cons_append,
      Mso.BagEncoding.idxOf, natIdxOf]
    by_cases hvu : v.1 = u
    · have hEq : (⟨v.1, v.2⟩ : Fin G.toLabelledGraph.graph.n) = ⟨u, hult⟩ := Fin.ext hvu
      simp [hvu, hEq]
    · have hne : (AttachItem.vert (⟨v.1, v.2⟩ : Fin G.toLabelledGraph.graph.n)) ≠
          AttachItem.vert ⟨u, hult⟩ := fun h => hvu (congrArg Fin.val (AttachItem.vert.inj h))
      simp only [hne, hvu, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | hus
      · exact absurd rfl hvu
      · rw [ihu (fun w hw => hv_all w (List.mem_cons_of_mem _ hw)) hus]

private lemma subTree_tree_and_pos {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ numColors : ℕ} (G : ColoredGraph numColors) (hn0 : G.n ≠ 0)
    {BG : BoundariedGraph} (hBG_V : BG.verts = Finset.range G.n)
    (hBG_G : BG.G = G.adj) (hBG_bnd : BG.bnd = ∅)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (hbin : BT.tree.IsBinary) (hW : BT.toRootedTD.WidthAtMost ℓ)
    {lt : V → V → Bool} (hasymm : ∀ a b, lt a b = true → lt b a = false) :
    let B := subTreeBagEncoding G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm
    ∀ h : ℕ, ∀ x : V, BT.tree.height x ≤ h →
      B.buildBagTree ((rootedTDToTreeDecomp G.toGraph (subTreeDfin BT)).k -
        B.rooting.depth (subTreeEFin G hn0 BT x)) (subTreeEFin G hn0 BT x) =
        subTree BT ℓ numColors G.colorMask lt x (nodeBndCol BT ℓ x) ∧
      ∀ v : Fin G.n, v.1 ∈ BT.bComponent x →
        B.vertPos ⟨v.1, v.2⟩ = B.bagPos (subTreeEFin G hn0 BT x) ++ subVertPos BT lt x v.1 := by
  intro B h
  induction h with
  | zero => intro x hx; have := BT.tree.one_le_height x; omega
  | succ h ih =>
    intro x hx
    have hch_lt : ∀ y ∈ BT.tree.children x, BT.tree.height y < BT.tree.height x := fun y hy => by
      have hle := Finset.le_sup (f := BT.tree.height) hy
      rw [BT.tree.height_eq_succ_sup_children ⟨y, hy⟩]; omega
    have hspec := orderedChildren_spec hbin hasymm x
    have hpart := bComponent_partition hBT x
    have hst_unfold : subTree BT ℓ numColors G.colorMask lt x (nodeBndCol BT ℓ x) =
        encodeSubTD BT ℓ numColors G.colorMask lt (h + 1) x (nodeBndCol BT ℓ x) :=
      encodeSubTD_congr hbin ℓ numColors G.colorMask hasymm le_rfl hx
    have hvp_unfold : ∀ a, subVertPos BT lt x a = subVertPosAux BT lt (h + 1) x a := fun a =>
      subVertPosAux_congr hbin hasymm le_rfl hx
    constructor
    · rw [B.buildBagTree_unfold (subTreeEFin G hn0 BT x), hst_unfold]
      unfold encodeSubTD
      have hbs : B.bagState (subTreeEFin G hn0 BT x) =
          bagStateLocal ℓ (BT.bag x) (BT.bAdhesion x) (nodeBagCol BT ℓ x) :=
        subTree_bagState_eq G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm x
      have hch : B.attachChain (B.attach (subTreeEFin G hn0 BT x)) =
          chainOfCodes ((localAttachCodes ℓ numColors G.colorMask (BT.bag x) (BT.bAdhesion x) (BT.edges x)
            (nodeBagCol BT ℓ x)).map Prod.snd) :=
        subTree_chain_eq G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm x
      change Mso.BTree.node (codeBag (B.bagState (subTreeEFin G hn0 BT x)))
          (B.attachChain (B.attach (subTreeEFin G hn0 BT x))) _ =
        Mso.BTree.node (codeBag (bagStateLocal ℓ (BT.bag x) (BT.bAdhesion x) (nodeBagCol BT ℓ x)))
          (chainOfCodes ((localAttachCodes ℓ numColors G.colorMask (BT.bag x) (BT.bAdhesion x) (BT.edges x)
            (nodeBagCol BT ℓ x)).map Prod.snd)) _
      rw [hbs, hch]
      congr 1
      have hch_eq : B.children (subTreeEFin G hn0 BT x) =
          (orderedChildren BT.tree lt x).map (subTreeEFin G hn0 BT) := by
        simp [B, subTreeBagEncoding, subTreeChildrenFn]
      rw [hch_eq]
      rcases BT.tree.binary_children_cases hbin x with hemp | ⟨y, hy⟩ | ⟨y, z, hne, hyz⟩
      · rw [hspec.2.2.1 hemp]; rfl
      · rw [hspec.2.2.2.1 y hy]
        have hy_ch : y ∈ BT.tree.children x := by rw [hy]; simp
        have hpy : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy_ch
        have hy_lt : BT.tree.height y ≤ h := by have := hch_lt y hy_ch; omega
        simp only [List.map_cons, List.map_nil, Mso.BagEncoding.buildComb]
        rw [(ih y hy_lt).1, nodeBndCol_parent BT ℓ hpy]
        exact encodeSubTD_congr hbin ℓ numColors G.colorMask hasymm le_rfl hy_lt
      · rcases hspec.2.2.2.2 y z hne hyz with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]
          have hy_ch : y ∈ BT.tree.children x := by rw [hyz]; simp
          have hz_ch : z ∈ BT.tree.children x := by rw [hyz]; simp
          have hpy : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy_ch
          have hpz : BT.tree.parent z = some x := (BT.tree.mem_children_iff).mp hz_ch
          have hy_lt : BT.tree.height y ≤ h := by have := hch_lt y hy_ch; omega
          have hz_lt : BT.tree.height z ≤ h := by have := hch_lt z hz_ch; omega
          simp only [List.map_cons, List.map_nil, Mso.BagEncoding.buildComb]
          rw [(ih y hy_lt).1, (ih z hz_lt).1, nodeBndCol_parent BT ℓ hpy, nodeBndCol_parent BT ℓ hpz]
          congr 1
          · exact encodeSubTD_congr hbin ℓ numColors G.colorMask hasymm le_rfl hy_lt
          · exact encodeSubTD_congr hbin ℓ numColors G.colorMask hasymm le_rfl hz_lt
        · rw [heq]
          have hy_ch : y ∈ BT.tree.children x := by rw [hyz]; simp
          have hz_ch : z ∈ BT.tree.children x := by rw [hyz]; simp
          have hpy : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy_ch
          have hpz : BT.tree.parent z = some x := (BT.tree.mem_children_iff).mp hz_ch
          have hy_lt : BT.tree.height y ≤ h := by have := hch_lt y hy_ch; omega
          have hz_lt : BT.tree.height z ≤ h := by have := hch_lt z hz_ch; omega
          simp only [List.map_cons, List.map_nil, Mso.BagEncoding.buildComb]
          rw [(ih y hy_lt).1, (ih z hz_lt).1, nodeBndCol_parent BT ℓ hpy, nodeBndCol_parent BT ℓ hpz]
          congr 1
          · exact encodeSubTD_congr hbin ℓ numColors G.colorMask hasymm le_rfl hz_lt
          · exact encodeSubTD_congr hbin ℓ numColors G.colorMask hasymm le_rfl hy_lt
    · intro v hv
      by_cases hborn : v.1 ∈ BT.bag x \ BT.bAdhesion x
      · have hbv : B.birth ⟨v.1, v.2⟩ = subTreeEFin G hn0 BT x :=
          (subTree_born_iff G hn0 hBG_V hBG_bnd hBT x ⟨v.1, v.2⟩).mp hborn
        unfold Mso.BagEncoding.vertPos
        rw [hbv, subTree_born_idx G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm x v hborn, hvp_unfold]
        simp [subVertPosAux, hborn]
      · rcases BT.tree.binary_children_cases hbin x with hemp | ⟨y, hy⟩ | ⟨y, z, hne, hyz⟩
        · rw [hpart.1 hemp] at hv; exact absurd hv hborn
        · obtain ⟨hcomp_eq, _⟩ := hpart.2.1 y hy
          have hvy : v.1 ∈ BT.bComponent y := by
            rw [hcomp_eq, Finset.mem_union] at hv
            exact hv.resolve_left hborn
          have hy_ch : y ∈ BT.tree.children x := by rw [hy]; simp
          have hpy : BT.tree.parent y = some x := (BT.tree.mem_children_iff).mp hy_ch
          have hy_lt : BT.tree.height y ≤ h := by have := hch_lt y hy_ch; omega
          have hy_ne0 : subTreeEFin G hn0 BT y ≠ (subTreeRooting G hn0 BT).root := fun h0 => by
            have hyr : y = BT.tree.root :=
              (subTreeEFin G hn0 BT).injective (h0.trans (subTreeEFin_root G hn0 BT).symm)
            rw [hyr, BT.tree.parent_root] at hpy; cases hpy
          have hstep_y := B.bagPos_step hy_ne0
          have hpar_y : B.rooting.parent (subTreeEFin G hn0 BT y) = subTreeEFin G hn0 BT x := by
            simp [B, subTreeBagEncoding, subTreeRooting, hpy]
          have hch_x : B.children (subTreeEFin G hn0 BT x) = [subTreeEFin G hn0 BT y] := by
            simp [B, subTreeBagEncoding, subTreeChildrenFn, hspec.2.2.2.1 y hy]
          rw [hpar_y, hch_x] at hstep_y
          simp only [List.length_singleton, Mso.BagEncoding.combStep, le_refl, ↓reduceIte,
            List.append_nil] at hstep_y
          rw [(ih y hy_lt).2 v hvy, hstep_y, hvp_unfold]
          simp only [subVertPosAux, hborn, ↓reduceIte, hspec.2.2.2.1 y hy, List.append_assoc,
            List.singleton_append]
          congr 2
          exact subVertPosAux_congr hbin hasymm le_rfl hy_lt
        · have hord : ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ BT.tree.children x = {c₁, c₂} ∧
              orderedChildren BT.tree lt x = [c₁, c₂] := by
            rcases hspec.2.2.2.2 y z hne hyz with ⟨heq, _⟩ | ⟨heq, _⟩
            · exact ⟨y, z, hne, hyz, heq⟩
            · exact ⟨z, y, Ne.symm hne, by rw [hyz, Finset.pair_comm], heq⟩
          obtain ⟨c₁, c₂, hne12, hch12, hord12⟩ := hord
          obtain ⟨hcomp_eq, _, _, _⟩ := hpart.2.2 c₁ c₂ hne12 hch12
          have hc1_ch : c₁ ∈ BT.tree.children x := by rw [hch12]; simp
          have hc2_ch : c₂ ∈ BT.tree.children x := by rw [hch12]; simp
          have hpc1 : BT.tree.parent c₁ = some x := (BT.tree.mem_children_iff).mp hc1_ch
          have hpc2 : BT.tree.parent c₂ = some x := (BT.tree.mem_children_iff).mp hc2_ch
          have hc1_lt : BT.tree.height c₁ ≤ h := by have := hch_lt c₁ hc1_ch; omega
          have hc2_lt : BT.tree.height c₂ ≤ h := by have := hch_lt c₂ hc2_ch; omega
          have hch_x : B.children (subTreeEFin G hn0 BT x) =
              [subTreeEFin G hn0 BT c₁, subTreeEFin G hn0 BT c₂] := by
            simp [B, subTreeBagEncoding, subTreeChildrenFn, hord12]
          by_cases hv1 : v.1 ∈ BT.bComponent c₁
          · have hc1_ne0 : subTreeEFin G hn0 BT c₁ ≠ (subTreeRooting G hn0 BT).root := fun h0 => by
              have hcr : c₁ = BT.tree.root :=
                (subTreeEFin G hn0 BT).injective (h0.trans (subTreeEFin_root G hn0 BT).symm)
              rw [hcr, BT.tree.parent_root] at hpc1; cases hpc1
            have hstep1 := B.bagPos_step hc1_ne0
            have hpar1 : B.rooting.parent (subTreeEFin G hn0 BT c₁) = subTreeEFin G hn0 BT x := by
              simp [B, subTreeBagEncoding, subTreeRooting, hpc1]
            rw [hpar1, hch_x] at hstep1
            have hidx1 : Mso.BagEncoding.idxOf (subTreeEFin G hn0 BT c₁)
                [subTreeEFin G hn0 BT c₁, subTreeEFin G hn0 BT c₂] = 0 := by
              simp [Mso.BagEncoding.idxOf]
            rw [hidx1] at hstep1
            simp only [List.length_cons, List.length_nil, Mso.BagEncoding.combStep,
              show ¬ (2 : ℕ) ≤ 1 by omega, ↓reduceIte] at hstep1
            rw [(ih c₁ hc1_lt).2 v hv1, hstep1, hvp_unfold]
            simp only [subVertPosAux, hborn, ↓reduceIte, hord12, hv1, List.append_assoc,
              List.cons_append, List.nil_append]
            congr 3
            exact subVertPosAux_congr hbin hasymm le_rfl hc1_lt
          · have hv2 : v.1 ∈ BT.bComponent c₂ := by
              rw [hcomp_eq, Finset.mem_union, Finset.mem_union] at hv
              rcases hv with (h | h) | h
              · exact absurd h hborn
              · exact absurd h hv1
              · exact h
            have hc2_ne0 : subTreeEFin G hn0 BT c₂ ≠ (subTreeRooting G hn0 BT).root := fun h0 => by
              have hcr : c₂ = BT.tree.root :=
                (subTreeEFin G hn0 BT).injective (h0.trans (subTreeEFin_root G hn0 BT).symm)
              rw [hcr, BT.tree.parent_root] at hpc2; cases hpc2
            have hstep2 := B.bagPos_step hc2_ne0
            have hpar2 : B.rooting.parent (subTreeEFin G hn0 BT c₂) = subTreeEFin G hn0 BT x := by
              simp [B, subTreeBagEncoding, subTreeRooting, hpc2]
            rw [hpar2, hch_x] at hstep2
            have hne_fin : subTreeEFin G hn0 BT c₂ ≠ subTreeEFin G hn0 BT c₁ := fun h =>
              hne12 ((subTreeEFin G hn0 BT).injective h).symm
            have hidx2 : Mso.BagEncoding.idxOf (subTreeEFin G hn0 BT c₂)
                [subTreeEFin G hn0 BT c₁, subTreeEFin G hn0 BT c₂] = 1 := by
              simp [Mso.BagEncoding.idxOf, hne_fin]
            rw [hidx2] at hstep2
            simp only [List.length_cons, List.length_nil, Mso.BagEncoding.combStep,
              show ¬ (2 : ℕ) ≤ 1 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
              Nat.reduceSub, le_refl] at hstep2
            rw [(ih c₂ hc2_lt).2 v hv2, hstep2, hvp_unfold]
            simp only [subVertPosAux, hborn, ↓reduceIte, hord12, hv1, List.append_assoc,
              List.cons_append, List.nil_append]
            congr 3
            exact subVertPosAux_congr hbin hasymm le_rfl hc2_lt

/-- **Main bridge theorem (`subTree_validTreeEncoding`):** For any `G : ColoredGraph numColors` and
any binary width-`≤ ℓ` boundaried TD `BT` of `(G.adj, Finset.range G.n, ∅)`, and any asymmetric
child order `lt`, `subTree BT ℓ numColors G.colorMask lt BT.tree.root π0` is a
`Mso.ValidTreeEncoding G.toLabelledGraph (2 ^ numColors) 1 ℓ` whose vertex positions match
`subVertPos BT lt BT.tree.root`! -/
theorem subTree_validTreeEncoding {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ numColors : ℕ} (G : ColoredGraph numColors)
    {BG : BoundariedGraph} (hBG_V : BG.verts = Finset.range G.n)
    (hBG_G : BG.G = G.adj) (hBG_bnd : BG.bnd = ∅)
    {BT : BoundariedTD V} (hBT : BT.IsBoundariedTD BG)
    (hbin : BT.tree.IsBinary) (hW : BT.toRootedTD.WidthAtMost ℓ)
    {lt : V → V → Bool} (hasymm : ∀ a b, lt a b = true → lt b a = false) :
    let π0 : LocalCol ℓ := fun _ => ⟨0, by omega⟩
    ∃ E : Mso.ValidTreeEncoding G.toLabelledGraph (2 ^ numColors) 1 ℓ,
      E.tree = subTree BT ℓ numColors G.colorMask lt BT.tree.root π0 ∧
      ∀ v : Fin G.n, E.vertPos ⟨v.1, v.2⟩ = subVertPos BT lt BT.tree.root v.1 := by
  intro π0
  by_cases hn0 : G.n = 0
  · exact subTree_validTreeEncoding_empty G hn0 hBG_V hBT
  · let B := subTreeBagEncoding G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm
    have hroot := subTree_tree_and_pos G hn0 hBG_V hBG_G hBG_bnd hBT hbin hW hasymm
      (BT.tree.height BT.tree.root) BT.tree.root le_rfl
    have hcomp_root : BT.bComponent BT.tree.root = Finset.range G.n := by
      have hadh0 : BT.bAdhesion BT.tree.root = ∅ := by
        unfold BoundariedTD.bAdhesion; rw [BT.tree.parent_root, hBT.2.2, hBG_bnd]
      ext v
      simp only [BoundariedTD.bComponent, hadh0, Finset.sdiff_empty, BT.mem_bags_iff,
        Finset.mem_range]
      constructor
      · rintro ⟨w, _, hvw⟩
        exact Finset.mem_range.mp (hBG_V ▸ hBT.1.1.1 w hvw)
      · intro hv
        obtain ⟨w, hvw⟩ := hBT.1.1.2.1 v (hBG_V ▸ Finset.mem_range.mpr hv)
        exact ⟨w, (BT.tree.mem_subtree_iff).mpr (BT.tree.root_ancestor w), hvw⟩
    refine ⟨B.toValidTreeEncoding, ?_, ?_⟩
    · change B.tree = _
      unfold Mso.BagEncoding.tree
      have hroot_eq : B.rooting.root = subTreeEFin G hn0 BT BT.tree.root := (subTreeEFin_root G hn0 BT).symm
      rw [hroot_eq]
      have hd0 : B.rooting.depth (subTreeEFin G hn0 BT BT.tree.root) = 0 := by
        simp [B, subTreeBagEncoding, subTreeRooting, BT.tree.depth_root]
      have h1 := hroot.1
      change B.buildBagTree _ _ = _ at h1
      rw [hd0, Nat.sub_zero, nodeBndCol_root] at h1
      exact h1
    · intro v
      change B.vertPos ⟨v.1, v.2⟩ = _
      have h2 := hroot.2 v (hcomp_root ▸ Finset.mem_range.mpr v.2)
      change B.vertPos ⟨v.1, v.2⟩ = B.bagPos (subTreeEFin G hn0 BT BT.tree.root) ++ _ at h2
      have hpos0 : B.bagPos (subTreeEFin G hn0 BT BT.tree.root) = [] := by
        rw [subTreeEFin_root G hn0 BT]; exact B.bagPos_root
      simpa [hpos0] using h2

end WitnessCorrectness

end WitnessAutomaton

end MinorDecomp.Dyn

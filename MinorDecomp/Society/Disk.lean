module

public import MinorDecomp.Statement.Society
public import MinorDecomp.Society.LinkedBag
public import MinorDecomp.Bridge.TwoPaths
public import MinorDecomp.Society.Stars
import MinorDecomp.Society.Peel
import MinorDecomp.Plane.NonAlternating
import MinorDecomp.Maps.Surfaces
import MinorDecomp.Maps.Faces
import MinorDecomp.Torso.AddChords
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.IntervalCases
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (A vortex-free disk test) — mathematical part

This file formalizes and proves the mathematical statements of **Lemma 8.3 (A vortex-free disk
test)** from Section 8 ("Test for a vortex-free disk") of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

> Let `(G, Ω)` be a society. It has a vortex-free disk rendition exactly when it has no cross. In
> linear time always return a vertex set `B` containing `Ω` with the following guarantees, and
> either a vortex-free rendition or a certificate that none exists. Every component off `B` has at
> most three neighbours. Every nonempty set off `Ω` in the torso on `B` has at least four
> neighbours. Any at most four vertices of `B` link disjointly to `Ω`, allowing trivial paths. If
> the society has at least four vertices, the same drawing can use any supplied set `B` containing
> `Ω` and satisfying the three-neighbour and linkage conditions, provided the input is cross-free. It
> has separate cells for distinct component-neighbour sets and original adjacencies on `B`, with
> parallel original copies allowed together.

## Main definitions
* `Rendition.IsOrdinary`: every cell of the rendition has at most three terminals.
* `Society.HasOrdinaryRendition`: existence of an vortex-free disk rendition of `S`.
* `IsCompGroupCell` / `IsTrueAdjCell` / `DiskCellStructure`: exact node set `B` and cell partition
  with separate cells for distinct component-neighbour sets off `B` and true adjacencies on `B`
  (parallel true copies grouped together).

## Main results
* `Rendition.IsOrdinary.not_hasCross` / `Rendition.IsOrdinary.not_hasProperCross`: an vortex-free
  disk rendition excludes every cross (and proper cross), via adding non-crossing chords inside
  non-vortex cells and invoking `NodeMap.no_alternating_contacts_crosses`.
* `lemma_8_3_supplied`: for `4 ≤ S.sites.length` and any supplied `B ⊇ Ω` meeting
  `IsLinkedBag S.graph S.sites.toFinset B 4`, a cross-free society admits an vortex-free disk
  rendition `R` with `DiskCellStructure S B R`, proved from `lemma_8_2_b_lift`, `lemma_8_2_c`,
  `twoPaths` (Claim 8.B), `embedInDisk_to_exteriorDiskDrawing`, and `claim_8_A_rendition`
  (Claim 8.A).
* `lemma_8_3_guarantees`: for every valid society `S`, existence of `B ⊇ Ω` satisfying all three
  guarantees (`IsLinkedBag S.graph S.sites.toFinset B 4` and the four-neighbour property on `B \ Ω`),
  together with an vortex-free disk rendition on `B` when `¬ S.HasProperCross` (single cell with
  `B = Ω` for `|Ω| ≤ 3`, and `DiskCellStructure S B R` for `|Ω| ≥ 4`).
* `lemma_8_3_iff`: a valid society has an vortex-free disk rendition if and only if it has no proper
  cross.
-/

namespace MinorDecomp

/-! ## Public definitions -/

@[expose] public section

/-- A rendition is *ordinary* (vortex-free) if every cell has at most three terminals. -/
def Rendition.IsOrdinary (R : Rendition) : Prop :=
  ∀ c ∈ R.cells, c.ports.length ≤ 3

/-- A society `S` admits an ordinary (vortex-free) disk rendition. -/
def Society.HasOrdinaryRendition (S : Society) : Prop :=
  ∃ R : Rendition, R.IsRendition S ∧ R.IsOrdinary

/-- Cell `c` is the component-group cell for a neighbour set `N ⊆ B` in `(S, B)`: its terminals are
`N`, its vertices are `N` together with all vertices outside `B` whose omitted component has
neighbourhood `N`, and its edges are all edges of `S.graph` incident to such vertices. -/
def IsCompGroupCell (S : Society) (B N : Finset ℕ) (c : Cell) : Prop :=
  c.ports.toFinset = N ∧
  (∀ v, v ∈ c.verts ↔ v ∈ N ∨ (v < S.graph.n ∧ v ∉ B ∧ omittedCompNbrs S.graph B v = N)) ∧
  (∀ j, j ∈ c.edges ↔ ∃ h : j < S.graph.m,
    ((S.graph.edge ⟨j, h⟩).1 ∉ B ∧ omittedCompNbrs S.graph B (S.graph.edge ⟨j, h⟩).1 = N) ∨
    ((S.graph.edge ⟨j, h⟩).2 ∉ B ∧ omittedCompNbrs S.graph B (S.graph.edge ⟨j, h⟩).2 = N))

/-- Cell `c` is the true-adjacency cell for an unordered pair `e : Sym2 ℕ` of vertices in `B`: its
terminals and vertices are the endpoints of `e`, and its edges are all true edges of `S.graph`
joining `e` (grouping parallel true copies together). -/
def IsTrueAdjCell (S : Society) (e : Sym2 ℕ) (c : Cell) : Prop :=
  (∀ x, x ∈ c.ports ↔ x ∈ e) ∧
  (∀ x, x ∈ c.verts ↔ x ∈ e) ∧
  (∀ j, j ∈ c.edges ↔ ∃ h : j < S.graph.m,
    s((S.graph.edge ⟨j, h⟩).1, (S.graph.edge ⟨j, h⟩).2) = e)

/-- Exact node and cell structure of Lemma 8.3 on a bag `B`:
1. The nodes of `R.map` are precisely `B`.
2. Every cell of `R` is either the component-group cell for a realized omitted-component neighbour
   set `N ⊆ B`, or the true-adjacency cell for a realized unordered pair `e` of vertices in `B`.
3. Every realized component-neighbour set `N` appears as a unique cell of `R`, and every realized
   true adjacency `e` on `B` appears as a unique cell of `R` (so distinct component-neighbour sets
   and true adjacencies get separate cells, while parallel true copies share one cell). -/
def DiskCellStructure (S : Society) (B : Finset ℕ) (R : Rendition) : Prop :=
  (∀ v, R.map.IsNode v ↔ v ∈ B) ∧
  (∀ c ∈ R.cells,
    (∃ N : Finset ℕ, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N) ∧
      IsCompGroupCell S B N c) ∨
    (∃ e : Sym2 ℕ, (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
      s((S.graph.edge j).1, (S.graph.edge j).2) = e) ∧
      IsTrueAdjCell S e c)) ∧
  (∀ N : Finset ℕ, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N) →
    ∃! i : Fin R.cells.length, IsCompGroupCell S B N R.cells[i]) ∧
  (∀ e : Sym2 ℕ, (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
    s((S.graph.edge j).1, (S.graph.edge j).2) = e) →
    ∃! i : Fin R.cells.length, IsTrueAdjCell S e R.cells[i])

end

/-! ## Section 1: Easy direction — vortex-free disk renditions exclude crosses -/

private theorem path_first_mem' {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  cases hv : P.verts with
  | nil => exact (hne hv).elim
  | cons a l => simp [Path.first, hv]

private theorem getLastD_eq_getLast' (l : List ℕ) (d : ℕ) (hne : l ≠ []) :
    l.getLastD d = l.getLast hne := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => exact ih (List.cons_ne_nil b t')

private theorem path_last_mem' {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  unfold Path.last
  rw [getLastD_eq_getLast' _ _ hne]
  exact List.getLast_mem hne

private theorem list_getD_eq_getElem (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Adding an edge inside `M` between `x` and `y` lifts every walk in `M.toMap.graph` (preserving
vertex labels) and makes `M.lab x` and `M.lab y` adjacent in `(M.addEdge x y).toMap.graph`. -/
private theorem addEdge_lift_walk_and_adj {M : NodeMap} (hM : M.IsValid) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    let M' := M.addEdge x y
    (∀ u v : Fin M.F, M.toMap.graph.Adj (Quot.mk M.vStep u) (Quot.mk M.vStep v) →
      M'.toMap.graph.Adj (Quot.mk M'.vStep (M.oldFlag u)) (Quot.mk M'.vStep (M.oldFlag v))) ∧
    (∀ u v : Fin M.F, M'.SameVertex (M.oldFlag u) (M.oldFlag v) ↔ M.SameVertex u v) ∧
    (∀ u : Fin M.F, M'.lab (M.oldFlag u) = M.lab u) ∧
    (¬ M.SameVertex x y →
      M'.toMap.graph.Adj (Quot.mk M'.vStep (M.oldFlag x)) (Quot.mk M'.vStep (M.oldFlag y))) := by
  intro M'
  have hM' := M.addEdge_isValid hM hxy hne
  have hsv : ∀ u v : Fin M.F, M'.SameVertex (M.oldFlag u) (M.oldFlag v) ↔ M.SameVertex u v :=
    fun u v => Map.sameVertex_addEdge_old_iff hM.1 hxy hne
  have hlab : ∀ u : Fin M.F, M'.lab (M.oldFlag u) = M.lab u := fun u => by
    simp [M', Map.oldFlag, u.2]
  refine ⟨?_, hsv, hlab, ?_⟩
  · intro u v ⟨hne_uv, e, he⟩
    have hne' : Quot.mk M'.vStep (M.oldFlag u) ≠ Quot.mk M'.vStep (M.oldFlag v) :=
      fun h => hne_uv ((hsv u v).mp h)
    refine ⟨hne', M.oldFlag e, ?_⟩
    have ht0 : M'.t0 (M.oldFlag e) = M.oldFlag (M.t0 e) := Map.extT0_old M.toMap e
    rw [ht0]
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hsv e u).mpr h1, (hsv (M.t0 e) v).mpr h2⟩
    · exact Or.inr ⟨(hsv e v).mpr h1, (hsv (M.t0 e) u).mpr h2⟩
  · intro hnsv
    have hne' : Quot.mk M'.vStep (M.oldFlag x) ≠ Quot.mk M'.vStep (M.oldFlag y) :=
      fun h => hnsv ((hsv x y).mp h)
    have h0x : M'.SameVertex M.newFlag0 (M.oldFlag x) := by
      have ht1 : M'.t1 M.newFlag0 = M.oldFlag x := by
        change (M.toMap.addEdge x y).t1 M.newFlag0 = M.oldFlag x
        simp [Map.addEdge, Map.newFlag0, Map.oldFlag]
      exact (M'.sameVertex_t1 M.newFlag0).trans (by rw [ht1])
    have h1y : M'.SameVertex (M'.t0 M.newFlag0) (M.oldFlag y) := by
      have ht0 : M'.t0 M.newFlag0 = M.newFlag1 := Map.extT0_new0 M.toMap
      have ht1 : M'.t1 M.newFlag1 = M.oldFlag (M.t1 y) := Map.addEdge_t1_new1 M.toMap x y
      rw [ht0]
      exact (M'.sameVertex_t1 M.newFlag1).trans (by rw [ht1]; exact (hsv _ _).mpr (M.sameVertex_t1 y).symm)
    exact ⟨hne', M.newFlag0, Or.inl ⟨h0x, h1y⟩⟩

/-- Lifting a walk in `M.toMap.graph` through `M.addEdge x y` keeps every support vertex's label in
the same set `K : Set ℕ`. -/
private theorem addEdge_lift_labVert_walk {M : NodeMap} (hM : M.IsValid) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) {K : Set ℕ}
    {a b : Fin M.F} {w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b)}
    (hw : ∀ q ∈ w.support, q ∈ M.labVert K) :
    let M' := M.addEdge x y
    ∃ w' : M'.toMap.graph.Walk (Quot.mk M'.vStep (M.oldFlag a)) (Quot.mk M'.vStep (M.oldFlag b)),
      ∀ q ∈ w'.support, q ∈ M'.labVert K := by
  intro M'
  obtain ⟨hadj, hsv, hlab, _⟩ := addEdge_lift_walk_and_adj hM hxy hne
  let ι : Quot M.vStep → Quot M'.vStep :=
    Quot.lift (fun z => Quot.mk M'.vStep (M.oldFlag z)) fun _ _ h =>
      (hsv _ _).mpr (Quot.sound h)
  have hι_adj : ∀ u v, M.toMap.graph.Adj u v → M'.toMap.graph.Adj (ι u) (ι v) := by
    intro u v
    induction u using Quot.ind with
    | _ u0 =>
      induction v using Quot.ind with
      | _ v0 => exact hadj u0 v0
  let hom : M.toMap.graph →g M'.toMap.graph := ⟨ι, fun h => hι_adj _ _ h⟩
  refine ⟨w.map hom, fun q hq => ?_⟩
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨z, rfl, v, hvK, hlv⟩ := hw p hp
  exact ⟨M.oldFlag z, rfl, v, hvK, (hlab z).trans hlv⟩

/-- Inside a single face `f` with `M.AppearsAround f ps` (`ps.Nodup`, `ps.length ≤ 3`), given a
subset `S ⊆ ps` of size `≤ 3`, we can add at most two chords inside `f` (leaving every face other
than `f` untouched) so that any two vertices of `S` are connected inside `M'.labVert S`. -/
private theorem add_chords_in_ordinary_face {M : NodeMap} (hM : M.IsValid)
    {f : Fin M.F} {ps : List ℕ} (hps : M.AppearsAround f ps) (_hps_nd : ps.Nodup)
    (hS : List ℕ) (hS_sub : ∀ v ∈ hS, v ∈ ps) (hS_nd : hS.Nodup) (hS_le : hS.length ≤ 3) :
    ∃ (M' : NodeMap) (emb : Fin M.F ↪ Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧
      (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
      (∀ z : Fin M.F, M'.lab (emb z) = M.lab z) ∧
      (∀ u : Fin M.F, ¬ M.SameFace f u →
        (∀ v : Fin M.F, M'.SameFace (emb u) (emb v) ↔ M.SameFace u v) ∧
        (∀ ω, M.AppearsAround u ω → M'.AppearsAround (emb u) ω)) ∧
      (∀ (K : Set ℕ) (a b : Fin M.F),
        (∃ w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
          ∀ q ∈ w.support, q ∈ M.labVert K) →
        ∃ w' : M'.toMap.graph.Walk (Quot.mk M'.vStep (emb a)) (Quot.mk M'.vStep (emb b)),
          ∀ q ∈ w'.support, q ∈ M'.labVert K) ∧
      (∀ u ∈ hS, ∀ v ∈ hS, ∀ fu fv : Fin M'.F,
        M'.lab fu = some u → M'.lab fv = some v →
        ∃ w' : M'.toMap.graph.Walk (Quot.mk M'.vStep fu) (Quot.mk M'.vStep fv),
          ∀ q ∈ w'.support, q ∈ M'.labVert {x | x ∈ hS}) := by
  classical
  -- Order the elements of `hS` by their positions along `f`.
  obtain ⟨r, hfr, pos, hsm, hlt_pos, hlab_pos⟩ := hps
  have hfr_iff : ∀ u, ¬ M.SameFace f u ↔ ¬ M.SameFace r u := fun u =>
    ⟨fun h h' => h (hfr.trans h'), fun h h' => h (hfr.symm.trans h')⟩
  -- For any `v ∈ hS`, find its index in `ps` and position `< M.faceLength r`.
  let idxOf (v : ℕ) (hv : v ∈ hS) : Fin ps.length :=
    ⟨ps.idxOf v, List.idxOf_lt_length_iff.mpr (hS_sub v hv)⟩
  have hlab_v : ∀ (v : ℕ) (hv : v ∈ hS), M.lab (M.faceStep^[pos (idxOf v hv)] r) = some v := by
    intro v hv
    rw [hlab_pos (idxOf v hv)]
    simp [idxOf, List.getElem_idxOf]
  -- Case split on `hS.length ≤ 1`, `= 2`, `= 3`.
  by_cases hle1 : hS.length ≤ 1
  · refine ⟨M, Function.Embedding.refl _, hM, rfl, fun _ => Iff.rfl, fun _ => rfl,
      fun u _ => ⟨fun _ => Iff.rfl, fun _ h => h⟩, fun _ _ _ h => h, ?_⟩
    intro u hu v hv fu fv hfu hfv
    have huv : u = v := by
      cases hS with
      | nil => cases hu
      | cons a t =>
        cases t with
        | nil => simp at hu hv; exact hu.trans hv.symm
        | cons _ _ => simp at hle1
    subst huv
    have hsv : Quot.mk M.vStep fu = Quot.mk M.vStep fv := hM.2.2 fu fv u hfu hfv
    rw [hsv]
    exact ⟨SimpleGraph.Walk.nil, fun q hq => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
      exact hq ▸ ⟨fv, rfl, u, hv, hfv⟩⟩
  · -- Helper to connect two corners `x, y` in `r`'s orbit with distinct labels `u, v ∈ hS`.
    have hstep1 : ∀ (a b : ℕ) (ha : a ∈ hS) (hb : b ∈ hS), a ≠ b →
        pos (idxOf a ha) < pos (idxOf b hb) →
        let x := M.faceStep^[pos (idxOf a ha)] r
        let y := M.faceStep^[pos (idxOf b hb)] r
        M.SameFaceOrbit x y ∧ x ≠ y ∧ ¬ M.SameVertex x y ∧ M.SameFace r x := by
      intro a b ha hb hab hlt_ab x y
      have hsf_rx : M.SameFace r x := M.sameFace_faceStep_iterate r _
      have horb : M.SameFaceOrbit x y := by
        refine ⟨pos (idxOf b hb) - pos (idxOf a ha), ?_⟩
        dsimp only [x, y]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt_ab)]
      have hnsv : ¬ M.SameVertex x y := fun h => by
        have := (hlab_v a ha).symm.trans ((hM.lab_eq_of_sameVertex h).trans (hlab_v b hb))
        exact hab (Option.some.inj this)
      have hne : x ≠ y := fun h => hnsv (by rw [h]; exact M.sameVertex_refl _)
      exact ⟨horb, hne, hnsv, hsf_rx⟩
    by_cases h2 : hS.length = 2
    · rcases hS with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at h2
      have hab : a ≠ b := by simp at hS_nd; exact hS_nd
      have ha : a ∈ [a, b] := by simp
      have hb : b ∈ [a, b] := by simp
      have hne_pos : pos (idxOf a ha) ≠ pos (idxOf b hb) := fun h => by
        have hi := hsm.injective h
        have := congrArg (fun i : Fin ps.length => ps[i]) hi
        simp [idxOf, List.getElem_idxOf] at this
        exact hab this
      -- Pick `(u, v)` ordered by `pos`.
      have hex_ord : ∃ u v : ℕ, ∃ (hu : u ∈ [a, b]) (hv : v ∈ [a, b]),
          u ≠ v ∧ pos (idxOf u hu) < pos (idxOf v hv) ∧ ∀ z ∈ [a, b], z = u ∨ z = v := by
        by_cases hlt : pos (idxOf a ha) < pos (idxOf b hb)
        · exact ⟨a, b, ha, hb, hab, hlt, fun z hz => by simpa using hz⟩
        · exact ⟨b, a, hb, ha, hab.symm, by omega, fun z hz => by simp at hz; exact hz.symm⟩
      obtain ⟨u, v, hu, hv, huv, hlt_uv, hcov⟩ := hex_ord
      let x := M.faceStep^[pos (idxOf u hu)] r
      let y := M.faceStep^[pos (idxOf v hv)] r
      obtain ⟨hxy, hne_xy, hnsv_xy, hsf_rx⟩ := hstep1 u v hu hv huv hlt_uv
      let M' := M.addEdge x y
      have hM' := M.addEdge_isValid hM hxy hne_xy
      obtain ⟨_, _, hlab', hadj_xy⟩ := addEdge_lift_walk_and_adj hM hxy hne_xy
      have hadj' := hadj_xy hnsv_xy
      refine ⟨M', ⟨M.oldFlag, M.oldFlag_injective⟩, hM', M.addEdge_eulerChar hM hxy hne_xy,
        M.addEdge_isNode_iff x y, hlab', ?_, ?_, ?_⟩
      · intro z hz
        have hnz : ¬ M.SameFace x z := fun h => hz (hfr.trans (hsf_rx.trans h))
        exact ⟨fun w => Map.addEdge_sameFace_untouched_iff hM.1 hxy hne_xy hnz w,
          fun ω hω => M.addEdge_appearsAround_untouched hM.1 hxy hnz hω⟩
      · intro K p q ⟨w, hw⟩
        exact addEdge_lift_labVert_walk hM hxy hne_xy hw
      · intro p hp q hq fp fq hfp hfq
        have hux : M'.lab (M.oldFlag x) = some u := (hlab' x).trans (hlab_v u hu)
        have hvy : M'.lab (M.oldFlag y) = some v := (hlab' y).trans (hlab_v v hv)
        have hlab_in : ∀ z : Fin M'.F, M'.lab z = some u ∨ M'.lab z = some v →
            Quot.mk M'.vStep z ∈ M'.labVert {t | t ∈ [a, b]} := fun z hz => by
          rcases hz with h | h
          · exact ⟨z, rfl, u, hu, h⟩
          · exact ⟨z, rfl, v, hv, h⟩
        rcases hcov p hp with hp_eq | hp_eq <;> rcases hcov q hq with hq_eq | hq_eq
        · rw [hp_eq] at hfp; rw [hq_eq] at hfq
          rw [hM'.2.2 fp fq u hfp hfq]
          exact ⟨SimpleGraph.Walk.nil, fun t ht => by
            simp at ht; rw [ht]; exact hlab_in fq (Or.inl hfq)⟩
        · rw [hp_eq] at hfp; rw [hq_eq] at hfq
          rw [hM'.2.2 fp (M.oldFlag x) u hfp hux, hM'.2.2 fq (M.oldFlag y) v hfq hvy]
          refine ⟨SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil, fun t ht => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact hlab_in _ (Or.inl hux)
          · exact hlab_in _ (Or.inr hvy)
        · rw [hp_eq] at hfp; rw [hq_eq] at hfq
          rw [hM'.2.2 fp (M.oldFlag y) v hfp hvy, hM'.2.2 fq (M.oldFlag x) u hfq hux]
          refine ⟨SimpleGraph.Walk.cons hadj'.symm SimpleGraph.Walk.nil, fun t ht => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact hlab_in _ (Or.inr hvy)
          · exact hlab_in _ (Or.inl hux)
        · rw [hp_eq] at hfp; rw [hq_eq] at hfq
          rw [hM'.2.2 fp fq v hfp hfq]
          exact ⟨SimpleGraph.Walk.nil, fun t ht => by
            simp at ht; rw [ht]; exact hlab_in fq (Or.inr hfq)⟩
    · -- `hS.length = 3`: sort the three elements by `pos` into `u < v < w`, add chord `(u, v)`
      -- then chord `(v, w)` inside the second split face.
      have h3 : hS.length = 3 := by omega
      rcases hS with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at h3
      have hpa_ne : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS_nd
        exact ⟨hS_nd.1.1, hS_nd.1.2, hS_nd.2.1⟩
      have ha : a ∈ [a, b, c] := by simp
      have hb : b ∈ [a, b, c] := by simp
      have hc : c ∈ [a, b, c] := by simp
      have hpos_inj : ∀ x y (hx : x ∈ [a, b, c]) (hy : y ∈ [a, b, c]),
          pos (idxOf x hx) = pos (idxOf y hy) → x = y := fun x y hx hy h => by
        have hi := hsm.injective h
        have := congrArg (fun i : Fin ps.length => ps[i]) hi
        simpa [idxOf, List.getElem_idxOf] using this
      -- Sort `{a, b, c}` strictly by `pos`.
      have hex_ord3 : ∃ u v w : ℕ, ∃ (hu : u ∈ [a, b, c]) (hv : v ∈ [a, b, c]) (hw : w ∈ [a, b, c]),
          u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
          pos (idxOf u hu) < pos (idxOf v hv) ∧ pos (idxOf v hv) < pos (idxOf w hw) ∧
          ∀ z ∈ [a, b, c], z = u ∨ z = v ∨ z = w := by
        have h12 : pos (idxOf a ha) ≠ pos (idxOf b hb) := fun h => hpa_ne.1 (hpos_inj a b ha hb h)
        have h13 : pos (idxOf a ha) ≠ pos (idxOf c hc) := fun h => hpa_ne.2.1 (hpos_inj a c ha hc h)
        have h23 : pos (idxOf b hb) ≠ pos (idxOf c hc) := fun h => hpa_ne.2.2 (hpos_inj b c hb hc h)
        by_cases hab' : pos (idxOf a ha) < pos (idxOf b hb)
        · by_cases hbc' : pos (idxOf b hb) < pos (idxOf c hc)
          · exact ⟨a, b, c, ha, hb, hc, hpa_ne.1, hpa_ne.2.2, hpa_ne.2.1, hab', hbc',
              fun z hz => by simpa using hz⟩
          · by_cases hac' : pos (idxOf a ha) < pos (idxOf c hc)
            · exact ⟨a, c, b, ha, hc, hb, hpa_ne.2.1, hpa_ne.2.2.symm, hpa_ne.1, hac', by omega,
                fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> tauto⟩
            · exact ⟨c, a, b, hc, ha, hb, hpa_ne.2.1.symm, hpa_ne.1, hpa_ne.2.2.symm, by omega, hab',
                fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> tauto⟩
        · by_cases hac' : pos (idxOf a ha) < pos (idxOf c hc)
          · exact ⟨b, a, c, hb, ha, hc, hpa_ne.1.symm, hpa_ne.2.1, hpa_ne.2.2, by omega, hac',
              fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> tauto⟩
          · by_cases hbc' : pos (idxOf b hb) < pos (idxOf c hc)
            · exact ⟨b, c, a, hb, hc, ha, hpa_ne.2.2, hpa_ne.2.1.symm, hpa_ne.1.symm, hbc', by omega,
                fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> tauto⟩
            · exact ⟨c, b, a, hc, hb, ha, hpa_ne.2.2.symm, hpa_ne.1.symm, hpa_ne.2.1.symm, by omega, by omega,
                fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> tauto⟩
      obtain ⟨u, v, w, hu, hv, hw, huv, hvw, huw, hlt_uv, hlt_vw, hcov⟩ := hex_ord3
      let x := M.faceStep^[pos (idxOf u hu)] r
      let y := M.faceStep^[pos (idxOf v hv)] r
      let z := M.faceStep^[pos (idxOf w hw)] r
      obtain ⟨hxy, hne_xy, hnsv_xy, hsf_rx⟩ := hstep1 u v hu hv huv hlt_uv
      -- Step 1: add edge `(x, y)` in `M` → `M₁`.
      let M₁ := M.addEdge x y
      have hM₁ := M.addEdge_isValid hM hxy hne_xy
      obtain ⟨_, hsv₁, hlab₁, hadj_xy⟩ := addEdge_lift_walk_and_adj hM hxy hne_xy
      have hadj1 := hadj_xy hnsv_xy
      -- Show `M.oldFlag y` and `M.oldFlag z` are in the same `faceStep`-orbit of `M₁`!
      have hL_x : M.faceLength x = M.faceLength r :=
        hM.1.faceLength_eq_of_sameFace (M.sameFace_faceStep_iterate r _)
      have hk_lt : pos (idxOf v hv) - pos (idxOf u hu) < M.faceLength x := by
        rw [hL_x]; have := hlt_pos (idxOf v hv); omega
      have hky : M.faceStep^[pos (idxOf v hv) - pos (idxOf u hu)] x = y := by
        dsimp only [x, y]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt_uv)]
      have hpref := Map.addEdge_faceStep_prefix hM.1 hxy hne_xy hk_lt hky
      have hj_le : pos (idxOf w hw) - pos (idxOf v hv) ≤
          M.faceLength x - (pos (idxOf v hv) - pos (idxOf u hu)) - 1 := by
        rw [hL_x]; have := hlt_pos (idxOf w hw); omega
      have hyz₁ : M₁.SameFaceOrbit (M.oldFlag y) (M.oldFlag z) := by
        refine ⟨pos (idxOf w hw) - pos (idxOf v hv), ?_⟩
        change (M.toMap.addEdge x y).faceStep^[pos (idxOf w hw) - pos (idxOf v hv)] (M.oldFlag y) = M.oldFlag z
        rw [hpref.2.2.2.1 _ hj_le]
        dsimp only [x, z]
        rw [← Function.iterate_add_apply]
        congr 2; omega
      have hnsv_yz : ¬ M.SameVertex y z := fun h =>
        hvw (Option.some.inj ((hlab_v v hv).symm.trans ((hM.lab_eq_of_sameVertex h).trans (hlab_v w hw))))
      have hnsv_yz₁ : ¬ M₁.SameVertex (M.oldFlag y) (M.oldFlag z) := fun h =>
        hnsv_yz ((hsv₁ y z).mp h)
      have hne_yz₁ : M.oldFlag y ≠ M.oldFlag z := fun h => hnsv_yz₁ (by rw [h]; exact M₁.sameVertex_refl _)
      -- Step 2: add edge `(M.oldFlag y, M.oldFlag z)` in `M₁` → `M₂`.
      let M₂ := M₁.addEdge (M.oldFlag y) (M.oldFlag z)
      have hM₂ := M₁.addEdge_isValid hM₁ hyz₁ hne_yz₁
      obtain ⟨hadj₂_lift, hsv₂, hlab₂, hadj_yz⟩ := addEdge_lift_walk_and_adj hM₁ hyz₁ hne_yz₁
      have hadj2 := hadj_yz hnsv_yz₁
      have hadj1_in2 : M₂.toMap.graph.Adj
          (Quot.mk M₂.vStep (M₁.oldFlag (M.oldFlag x)))
          (Quot.mk M₂.vStep (M₁.oldFlag (M.oldFlag y))) := hadj₂_lift _ _ hadj1
      let emb : Fin M.F ↪ Fin M₂.F :=
        ⟨fun t => M₁.oldFlag (M.oldFlag t),
          fun _ _ h => M.oldFlag_injective (M₁.oldFlag_injective h)⟩
      refine ⟨M₂, emb, hM₂,
        (M₁.addEdge_eulerChar hM₁ hyz₁ hne_yz₁).trans (M.addEdge_eulerChar hM hxy hne_xy),
        fun t => (M₁.addEdge_isNode_iff _ _ t).trans (M.addEdge_isNode_iff _ _ t),
        fun t => (hlab₂ (M.oldFlag t)).trans (hlab₁ t), ?_, ?_, ?_⟩
      · intro t ht
        have hnt_x : ¬ M.SameFace x t := fun h => ht (hfr.trans (hsf_rx.trans h))
        have hsf_xy : M.SameFace x y := Map.IsClosed.sameFace_of_sameFaceOrbit hxy
        have hnt_y₁ : ¬ M₁.SameFace (M.oldFlag y) (M.oldFlag t) := fun h => by
          have h1 := (Map.addEdge_sameFace_untouched_iff hM.1 hxy hne_xy hnt_x y).mp h.symm
          exact hnt_x (hsf_xy.trans h1.symm)
        refine ⟨fun s => ?_, fun ω hω => ?_⟩
        · exact (Map.addEdge_sameFace_untouched_iff hM₁.1 hyz₁ hne_yz₁ hnt_y₁ (M.oldFlag s)).trans
            (Map.addEdge_sameFace_untouched_iff hM.1 hxy hne_xy hnt_x s)
        · exact M₁.addEdge_appearsAround_untouched hM₁.1 hyz₁ hnt_y₁
            (M.addEdge_appearsAround_untouched hM.1 hxy hnt_x hω)
      · intro K p q ⟨wk, hwk⟩
        obtain ⟨wk1, hwk1⟩ := addEdge_lift_labVert_walk hM hxy hne_xy hwk
        exact addEdge_lift_labVert_walk hM₁ hyz₁ hne_yz₁ hwk1
      · -- In `M₂`, `u — v — w` is a path inside `M₂.labVert {a, b, c}`!
        intro p hp q hq fp fq hfp hfq
        have hux : M₂.lab (emb x) = some u := (hlab₂ _).trans ((hlab₁ x).trans (hlab_v u hu))
        have hvy : M₂.lab (emb y) = some v := (hlab₂ _).trans ((hlab₁ y).trans (hlab_v v hv))
        have hwz : M₂.lab (emb z) = some w := (hlab₂ _).trans ((hlab₁ z).trans (hlab_v w hw))
        have hto_v : ∀ (s : ℕ) (hs : s ∈ [a, b, c]) (fs : Fin M₂.F), M₂.lab fs = some s →
            ∃ wk : M₂.toMap.graph.Walk (Quot.mk M₂.vStep fs) (Quot.mk M₂.vStep (emb y)),
              ∀ t ∈ wk.support, t ∈ M₂.labVert {m | m ∈ [a, b, c]} := by
          intro s hs fs hfs
          rcases hcov s hs with hs_eq | hs_eq | hs_eq
          · rw [hs_eq] at hfs
            rw [hM₂.2.2 fs (emb x) u hfs hux]
            refine ⟨SimpleGraph.Walk.cons hadj1_in2 SimpleGraph.Walk.nil, fun t ht => ?_⟩
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact ⟨emb x, rfl, u, hu, hux⟩
            · exact ⟨emb y, rfl, v, hv, hvy⟩
          · rw [hs_eq] at hfs
            rw [hM₂.2.2 fs (emb y) v hfs hvy]
            exact ⟨SimpleGraph.Walk.nil, fun t ht => by
              simp at ht; rw [ht]; exact ⟨emb y, rfl, v, hv, hvy⟩⟩
          · rw [hs_eq] at hfs
            rw [hM₂.2.2 fs (emb z) w hfs hwz]
            refine ⟨SimpleGraph.Walk.cons hadj2.symm SimpleGraph.Walk.nil, fun t ht => ?_⟩
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact ⟨emb z, rfl, w, hw, hwz⟩
            · exact ⟨emb y, rfl, v, hv, hvy⟩
        obtain ⟨wp, hwp⟩ := hto_v p hp fp hfp
        obtain ⟨wq, hwq⟩ := hto_v q hq fq hfq
        refine ⟨wp.append wq.reverse, fun t ht => ?_⟩
        rw [SimpleGraph.Walk.support_append] at ht
        rcases List.mem_append.mp ht with h1 | h2
        · exact hwp t h1
        · have h2' : t ∈ wq.reverse.support := List.mem_of_mem_tail h2
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2'
          exact hwq t h2'

/-- Consecutive nodes along a path `P` in `S` (with no intermediate nodes) are both terminals of a
single cell of any rendition `R` of `S`. -/
private theorem consecutive_nodes_in_common_cell {S : Society} {R : Rendition}
    (hR : R.IsRendition S) {P : Path}
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m})
    {i j : ℕ} (hij : i < j) (hj : j < P.verts.length)
    (hiN : R.map.IsNode (P.verts[i]'(by omega)))
    (hjN : R.map.IsNode (P.verts[j]'hj))
    (hmid : ∀ k (_ : i < k) (_ : k < j), ¬ R.map.IsNode (P.verts[k]'(by omega))) :
    ∃ c ∈ R.cells, P.verts[i]'(by omega) ∈ c.ports ∧ P.verts[j]'hj ∈ c.ports := by
  have hEL : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have hedge_cell : ∀ (k : ℕ) (hk : k < P.edges.length),
      ∃ idx : Fin R.cells.length,
        P.verts[k]'(by omega) ∈ R.cells[idx].verts ∧
        P.verts[k + 1]'(by omega) ∈ R.cells[idx].verts := by
    intro k hk
    obtain ⟨hm, _, hjoin⟩ := hP.2.2.2.2 ⟨k, hk⟩
    obtain ⟨idx, hmem, _⟩ := hR.2.2.2.2.2.2.2.2.1 (P.edges[k]'hk) hm
    obtain ⟨hm', h1, h2⟩ := hR.2.2.2.2.2.2.2.1 R.cells[idx] (List.getElem_mem idx.2) _ hmem
    have hdk : P.verts.getD k 0 = P.verts[k]'(by omega) := list_getD_eq_getElem _ _ (by omega)
    have hdk1 : P.verts.getD (k + 1) 0 = P.verts[k + 1]'(by omega) := list_getD_eq_getElem _ _ (by omega)
    rw [hdk, hdk1] at hjoin
    rcases hjoin with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨idx, e1 ▸ h1, e2 ▸ h2⟩
    · exact ⟨idx, e2 ▸ h2, e1 ▸ h1⟩
  obtain ⟨idx, hi_v, hi1_v⟩ := hedge_cell i (by omega)
  have hreach : ∀ k (_ : i < k) (_ : k ≤ j), P.verts[k]'(by omega) ∈ R.cells[idx].verts := by
    intro k
    induction k with
    | zero => intro h _; omega
    | succ k ih =>
      intro hik hkj
      by_cases hk : k = i
      · subst hk; exact hi1_v
      · have hk_v : P.verts[k]'(by omega) ∈ R.cells[idx].verts := ih (by omega) (by omega)
        obtain ⟨idx', hk_v', hk1_v'⟩ := hedge_cell k (by omega)
        have hEq : idx' = idx := by
          by_contra hne
          exact hmid k (by omega) (by omega)
            (hR.2.2.2.2.2.2.2.2.2.2.2 idx' idx hne _ hk_v' hk_v)
        subst hEq
        exact hk1_v'
  have hj_v : P.verts[j]'hj ∈ R.cells[idx].verts := hreach j hij le_rfl
  have hcmem : R.cells[idx] ∈ R.cells := List.getElem_mem idx.2
  exact ⟨R.cells[idx], hcmem,
    hR.2.2.2.2.2.2.2.2.2.2.1 _ hcmem _ hi_v hiN,
    hR.2.2.2.2.2.2.2.2.2.2.1 _ hcmem _ hj_v hjN⟩

public section

/-- **Easy direction of Lemma 8.3:** any society admitting an vortex-free disk rendition has no
cross (and hence no proper cross). -/
theorem Rendition.IsOrdinary.not_hasCross {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hord : R.IsOrdinary) : ¬ S.HasCross := by
  classical
  rintro ⟨P₁, P₂, hP₁, hP₂, hdisj, hne1, _, hf1, hl1, hf2, hl2, hcr⟩
  obtain ⟨ho_lt, ho_app⟩ := hR.2.2.2.1
  let N₁ : Set ℕ := {v | v ∈ P₁.verts ∧ R.map.IsNode v}
  let N₂ : Set ℕ := {v | v ∈ P₂.verts ∧ R.map.IsNode v}
  have hN_disj : Disjoint N₁ N₂ := by
    rw [Set.disjoint_left]
    intro v hv1 hv2; exact hdisj v hv1.1 hv2.1
  -- For each cell `c`, choose the unique side (`N₁` or `N₂`, if any) having `≥ 2` terminals in `c`.
  let sideOf (c : Cell) : List ℕ :=
    let l1 := c.ports.filter (fun v => decide (v ∈ N₁))
    let l2 := c.ports.filter (fun v => decide (v ∈ N₂))
    if 2 ≤ l1.length then l1 else if 2 ≤ l2.length then l2 else []
  have hside_props : ∀ c ∈ R.cells,
      (∀ v ∈ sideOf c, v ∈ c.ports) ∧ (sideOf c).Nodup ∧ (sideOf c).length ≤ 3 ∧
      ((∀ v ∈ sideOf c, v ∈ N₁) ∨ (∀ v ∈ sideOf c, v ∈ N₂)) ∧
      (∀ u ∈ c.ports, ∀ v ∈ c.ports, u ≠ v → u ∈ N₁ → v ∈ N₁ → u ∈ sideOf c ∧ v ∈ sideOf c) ∧
      (∀ u ∈ c.ports, ∀ v ∈ c.ports, u ≠ v → u ∈ N₂ → v ∈ N₂ → u ∈ sideOf c ∧ v ∈ sideOf c) := by
    intro c hc
    have hnd := (hR.2.2.2.2.1 c hc).1
    have hle3 : c.ports.length ≤ 3 := hord c hc
    let l1 := c.ports.filter (fun v => decide (v ∈ N₁))
    let l2 := c.ports.filter (fun v => decide (v ∈ N₂))
    have hl1_nd : l1.Nodup := hnd.filter _
    have hl2_nd : l2.Nodup := hnd.filter _
    have hl1_sub : ∀ v ∈ l1, v ∈ c.ports ∧ v ∈ N₁ := fun v hv => by
      simp only [l1, List.mem_filter, decide_eq_true_eq] at hv; exact hv
    have hl2_sub : ∀ v ∈ l2, v ∈ c.ports ∧ v ∈ N₂ := fun v hv => by
      simp only [l2, List.mem_filter, decide_eq_true_eq] at hv; exact hv
    have hnot_both : ¬ (2 ≤ l1.length ∧ 2 ≤ l2.length) := by
      rintro ⟨h1, h2⟩
      have hd12 : Disjoint l1.toFinset l2.toFinset := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact Set.disjoint_left.mp hN_disj
          (hl1_sub v (List.mem_toFinset.mp hv1)).2 (hl2_sub v (List.mem_toFinset.mp hv2)).2
      have hsub : l1.toFinset ∪ l2.toFinset ⊆ c.ports.toFinset := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact List.mem_toFinset.mpr (hl1_sub v (List.mem_toFinset.mp hv1)).1
        · exact List.mem_toFinset.mpr (hl2_sub v (List.mem_toFinset.mp hv2)).1
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd12, List.toFinset_card_of_nodup hl1_nd,
        List.toFinset_card_of_nodup hl2_nd, List.toFinset_card_of_nodup hnd] at hcard
      omega
    have hlen1 : l1.length ≤ 3 := le_trans (List.length_filter_le _ _) hle3
    have hlen2 : l2.length ≤ 3 := le_trans (List.length_filter_le _ _) hle3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv; dsimp only [sideOf] at hv
      split_ifs at hv with h1 h2
      · exact (hl1_sub v hv).1
      · exact (hl2_sub v hv).1
      · cases hv
    · dsimp only [sideOf]; split_ifs <;> [exact hl1_nd; exact hl2_nd; exact List.nodup_nil]
    · dsimp only [sideOf]; split_ifs <;> [exact hlen1; exact hlen2; simp]
    · dsimp only [sideOf]; split_ifs with h1 h2
      · exact Or.inl fun v hv => (hl1_sub v hv).2
      · exact Or.inr fun v hv => (hl2_sub v hv).2
      · exact Or.inl fun _ h => by cases h
    · intro u hu v hv huv hu1 hv1
      have hul : u ∈ l1 := List.mem_filter.mpr ⟨hu, decide_eq_true hu1⟩
      have hvl : v ∈ l1 := List.mem_filter.mpr ⟨hv, decide_eq_true hv1⟩
      have hge2 : 2 ≤ l1.length := by
        have hsub : ({u, v} : Finset ℕ) ⊆ l1.toFinset := by
          intro t ht; simp at ht; rcases ht with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
        have := Finset.card_le_card hsub
        rw [Finset.card_pair huv, List.toFinset_card_of_nodup hl1_nd] at this; exact this
      dsimp only [sideOf]
      split_ifs with h1'
      · exact ⟨hul, hvl⟩
      · exact absurd hge2 h1'
    · intro u hu v hv huv hu2 hv2
      have hul : u ∈ l2 := List.mem_filter.mpr ⟨hu, decide_eq_true hu2⟩
      have hvl : v ∈ l2 := List.mem_filter.mpr ⟨hv, decide_eq_true hv2⟩
      have hge2 : 2 ≤ l2.length := by
        have hsub : ({u, v} : Finset ℕ) ⊆ l2.toFinset := by
          intro t ht; simp at ht; rcases ht with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
        have := Finset.card_le_card hsub
        rw [Finset.card_pair huv, List.toFinset_card_of_nodup hl2_nd] at this; exact this
      have hnot1 : ¬ 2 ≤ l1.length := fun h1 => hnot_both ⟨h1, hge2⟩
      dsimp only [sideOf]
      split_ifs with h1'
      · exact absurd h1' hnot1
      · exact ⟨hul, hvl⟩
  -- Inductively add chords inside the first `k` cells of `R.cells`.
  have hind' : ∀ k ≤ R.cells.length,
      ∃ (M : NodeMap) (emb : Fin R.map.F ↪ Fin M.F),
        M.IsValid ∧ M.eulerChar = 2 ∧
        (∀ v, M.IsNode v ↔ R.map.IsNode v) ∧
        (∀ z : Fin R.map.F, M.lab (emb z) = R.map.lab z) ∧
        M.AppearsAround (emb ⟨R.outer, ho_lt⟩) S.sites ∧
        (∀ idx : Fin R.cells.length, k ≤ idx.1 →
          ∀ hfc : R.cells[idx].face < R.map.F,
            M.AppearsAround (emb ⟨R.cells[idx].face, hfc⟩) R.cells[idx].ports ∧
            ¬ M.SameFace (emb ⟨R.cells[idx].face, hfc⟩) (emb ⟨R.outer, ho_lt⟩) ∧
            ∀ idx' : Fin R.cells.length, k ≤ idx'.1 → idx ≠ idx' →
              ∀ hfc' : R.cells[idx'].face < R.map.F,
                ¬ M.SameFace (emb ⟨R.cells[idx].face, hfc⟩) (emb ⟨R.cells[idx'].face, hfc'⟩)) ∧
        (∀ idx : Fin R.cells.length, idx.1 < k →
          ∀ u ∈ sideOf R.cells[idx], ∀ v ∈ sideOf R.cells[idx],
            ∀ fu fv : Fin M.F, M.lab fu = some u → M.lab fv = some v →
              ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep fu) (Quot.mk M.vStep fv),
                ∀ q ∈ w.support, q ∈ M.labVert {t | t ∈ sideOf R.cells[idx]}) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨R.map, Function.Embedding.refl _, hR.1, hR.2.1, fun _ => Iff.rfl, fun _ => rfl,
        ho_app, ?_, fun idx h => by omega⟩
      intro idx _ hfc
      have hcmem : R.cells[idx] ∈ R.cells := List.getElem_mem idx.2
      obtain ⟨_, _, _, _, happ⟩ := hR.2.2.2.2.1 _ hcmem
      exact ⟨happ, hR.2.2.2.2.2.1 _ hcmem hfc ho_lt,
        fun idx' _ hne hfc' => hR.2.2.2.2.2.2.1 idx idx' hne hfc hfc'⟩
    | succ k ih =>
      intro hk
      obtain ⟨M, emb, hMv, hMχ, hMN, hlab, happ_out, hrem, hdone⟩ := ih (by omega)
      let idxk : Fin R.cells.length := ⟨k, hk⟩
      have hcmem : R.cells[idxk] ∈ R.cells := List.getElem_mem idxk.2
      obtain ⟨hnd_k, _, _, hfc_k, _⟩ := hR.2.2.2.2.1 _ hcmem
      obtain ⟨happ_k, hnot_out, hdist_k⟩ := hrem idxk le_rfl hfc_k
      obtain ⟨hs_sub, hs_nd, hs_le, _, _, _⟩ := hside_props _ hcmem
      obtain ⟨M', emb', hM'v, hM'χ, hM'N, hlab', hunt', hlift', hconn'⟩ :=
        add_chords_in_ordinary_face hMv happ_k hnd_k (sideOf R.cells[idxk]) hs_sub hs_nd hs_le
      refine ⟨M', emb.trans emb', hM'v, hM'χ.trans hMχ,
        fun v => (hM'N v).trans (hMN v), fun z => (hlab' (emb z)).trans (hlab z),
        (hunt' _ hnot_out).2 _ happ_out, ?_, ?_⟩
      · intro idx hidx hfc
        have hne_ik : idxk ≠ idx := fun h => by subst h; simp [idxk] at hidx
        have hnot_i : ¬ M.SameFace (emb ⟨R.cells[idxk].face, hfc_k⟩) (emb ⟨R.cells[idx].face, hfc⟩) :=
          hdist_k idx (by omega) hne_ik hfc
        obtain ⟨happ_i, hnot_iout, hdist_i⟩ := hrem idx (by omega) hfc
        refine ⟨(hunt' _ hnot_i).2 _ happ_i, ?_, ?_⟩
        · intro hsf
          exact hnot_iout (((hunt' _ hnot_i).1 _).mp hsf)
        · intro idx' hidx' hne' hfc' hsf
          exact hdist_i idx' (by omega) hne' hfc' (((hunt' _ hnot_i).1 _).mp hsf)
      · intro idx hidx u hu v hv fu fv hfu hfv
        by_cases hik : idx.1 = k
        · have hEq : idx = idxk := Fin.ext hik
          subst hEq
          exact hconn' u hu v hv fu fv hfu hfv
        · have hlt : idx.1 < k := by omega
          have huN : M.IsNode u := (hM'N u).mp ⟨fu, hfu⟩
          have hvN : M.IsNode v := (hM'N v).mp ⟨fv, hfv⟩
          obtain ⟨fu0, hfu0⟩ := huN
          obtain ⟨fv0, hfv0⟩ := hvN
          obtain ⟨w0, hw0⟩ := hdone idx hlt u hu v hv fu0 fv0 hfu0 hfv0
          obtain ⟨w1, hw1⟩ := hlift' {t | t ∈ sideOf R.cells[idx]} fu0 fv0 ⟨w0, hw0⟩
          have hq1 : Quot.mk M'.vStep fu = Quot.mk M'.vStep (emb' fu0) :=
            hM'v.2.2 fu (emb' fu0) u hfu ((hlab' fu0).trans hfu0)
          have hq2 : Quot.mk M'.vStep fv = Quot.mk M'.vStep (emb' fv0) :=
            hM'v.2.2 fv (emb' fv0) v hfv ((hlab' fv0).trans hfv0)
          rw [hq1, hq2]
          exact ⟨w1, hw1⟩
  obtain ⟨M, emb, hMv, hMχ, hMN, _, happ_out, _, hdone⟩ := hind' R.cells.length le_rfl
  -- Now `M.labVert N₁` and `M.labVert N₂` are disjoint and connected in `M.toMap.graph`!
  have hK_disj : Disjoint (M.labVert N₁) (M.labVert N₂) := hMv.disjoint_labVert hN_disj
  have hpath_conn : ∀ (P : Path) (N : Set ℕ),
      P.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} →
      (∀ v, v ∈ N ↔ v ∈ P.verts ∧ R.map.IsNode v) →
      (∀ c ∈ R.cells, ∀ u ∈ c.ports, ∀ v ∈ c.ports, u ≠ v → u ∈ N → v ∈ N →
        u ∈ sideOf c ∧ v ∈ sideOf c ∧ ∀ t ∈ sideOf c, t ∈ N) →
      ∀ u ∈ M.labVert N, ∀ v ∈ M.labVert N,
        ∃ w : M.toMap.graph.Walk u v, ∀ q ∈ w.support, q ∈ M.labVert N := by
    intro P N hP hN_iff hside_N
    have hstep_adj : ∀ {i j : ℕ} (hij : i < j) (hj : j < P.verts.length),
        R.map.IsNode (P.verts[i]'(by omega)) →
        R.map.IsNode (P.verts[j]'hj) →
        (∀ k (_ : i < k) (_ : k < j), ¬ R.map.IsNode (P.verts[k]'(by omega))) →
        ∀ fi fj : Fin M.F,
          M.lab fi = some (P.verts[i]'(by omega)) →
          M.lab fj = some (P.verts[j]'hj) →
          ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep fi) (Quot.mk M.vStep fj),
            ∀ q ∈ w.support, q ∈ M.labVert N := by
      intro i j hij hj hiN hjN hmid fi fj hfi hfj
      obtain ⟨c, hc, hip, hjp⟩ := consecutive_nodes_in_common_cell hR hP hij hj hiN hjN hmid
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
      have hne_ij : P.verts[i]'(by omega) ≠ P.verts[j]'hj := fun h => by
        have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; omega
      have hi_in : P.verts[i]'(by omega) ∈ N := (hN_iff _).mpr ⟨List.getElem_mem _, hiN⟩
      have hj_in : P.verts[j]'hj ∈ N := (hN_iff _).mpr ⟨List.getElem_mem _, hjN⟩
      obtain ⟨his, hjs, hsubN⟩ := hside_N _ hc _ hip _ hjp hne_ij hi_in hj_in
      obtain ⟨w, hw⟩ := hdone ⟨idx, hidx⟩ hidx _ his _ hjs fi fj hfi hfj
      refine ⟨w, fun q hq => ?_⟩
      obtain ⟨z, rfl, t, ht, hlt⟩ := hw q hq
      exact ⟨z, rfl, t, hsubN t ht, hlt⟩
    -- Any two indices `i ≤ j` in `P.verts` that are nodes are connected inside `M.labVert N`.
    have hreach_le : ∀ (d : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < P.verts.length),
        j - i ≤ d →
        R.map.IsNode (P.verts[i]'(by omega)) →
        R.map.IsNode (P.verts[j]'hj) →
        ∀ fi fj : Fin M.F,
          M.lab fi = some (P.verts[i]'(by omega)) →
          M.lab fj = some (P.verts[j]'hj) →
          ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep fi) (Quot.mk M.vStep fj),
            ∀ q ∈ w.support, q ∈ M.labVert N := by
      intro d
      induction d with
      | zero =>
        intro i j hij hj hd hiN _ fi fj hfi hfj
        have hEq : i = j := by omega
        subst hEq
        rw [hMv.2.2 fi fj _ hfi hfj]
        exact ⟨SimpleGraph.Walk.nil, fun q hq => by
          simp at hq; rw [hq]
          exact ⟨fj, rfl, P.verts[i]'hj, (hN_iff _).mpr ⟨List.getElem_mem hj, hiN⟩, hfj⟩⟩
      | succ d ih =>
        intro i j hij hj hd hiN hjN fi fj hfi hfj
        by_cases hEq : i = j
        · subst hEq
          rw [hMv.2.2 fi fj _ hfi hfj]
          exact ⟨SimpleGraph.Walk.nil, fun q hq => by
            simp at hq; rw [hq]
            exact ⟨fj, rfl, P.verts[i]'hj, (hN_iff _).mpr ⟨List.getElem_mem hj, hiN⟩, hfj⟩⟩
        · by_cases hex : ∃ k : Fin P.verts.length, i < k.1 ∧ k.1 < j ∧ R.map.IsNode P.verts[k]
          · obtain ⟨⟨k, hk⟩, hik, hkj, hkN⟩ := hex
            obtain ⟨fk, hfk⟩ := (hMN _).mpr hkN
            obtain ⟨w1, hw1⟩ := ih (le_of_lt hik) hk (by omega) hiN hkN fi fk hfi hfk
            obtain ⟨w2, hw2⟩ := ih (le_of_lt hkj) hj (by omega) hkN hjN fk fj hfk hfj
            refine ⟨w1.append w2, fun q hq => ?_⟩
            rw [SimpleGraph.Walk.support_append] at hq
            rcases List.mem_append.mp hq with h1 | h2
            · exact hw1 q h1
            · exact hw2 q (List.mem_of_mem_tail h2)
          · push Not at hex
            exact hstep_adj (by omega) hj hiN hjN (fun k hik hkj => hex ⟨k, by omega⟩ hik hkj) fi fj hfi hfj
    rintro _ ⟨fu, rfl, u, huN, hfu⟩ _ ⟨fv, rfl, v, hvN, hfv⟩
    obtain ⟨huP, huR⟩ := (hN_iff u).mp huN
    obtain ⟨hvP, hvR⟩ := (hN_iff v).mp hvN
    obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp huP
    obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hvP
    by_cases hle : iu ≤ iv
    · exact hreach_le (iv - iu) hle hiv le_rfl huR hvR fu fv hfu hfv
    · obtain ⟨w, hw⟩ := hreach_le (iu - iv) (by omega) hiu le_rfl hvR huR fv fu hfv hfu
      refine ⟨w.reverse, fun q hq => ?_⟩
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq
      exact hw q hq
  have hK₁ : ∀ u ∈ M.labVert N₁, ∀ v ∈ M.labVert N₁,
      ∃ w : M.toMap.graph.Walk u v, ∀ q ∈ w.support, q ∈ M.labVert N₁ :=
    hpath_conn P₁ N₁ hP₁ (fun _ => Iff.rfl) fun c hc u hu v hv huv hu1 hv1 => by
      obtain ⟨_, _, _, hside_or, h1, _⟩ := hside_props c hc
      obtain ⟨hus, hvs⟩ := h1 u hu v hv huv hu1 hv1
      refine ⟨hus, hvs, ?_⟩
      rcases hside_or with h | h
      · exact h
      · exact absurd (h u hus) (Set.disjoint_left.mp hN_disj hu1)
  have hK₂ : ∀ u ∈ M.labVert N₂, ∀ v ∈ M.labVert N₂,
      ∃ w : M.toMap.graph.Walk u v, ∀ q ∈ w.support, q ∈ M.labVert N₂ :=
    hpath_conn P₂ N₂ hP₂ (fun _ => Iff.rfl) fun c hc u hu v hv huv hu2 hv2 => by
      obtain ⟨_, _, _, hside_or, _, h2⟩ := hside_props c hc
      obtain ⟨hus, hvs⟩ := h2 u hu v hv huv hu2 hv2
      refine ⟨hus, hvs, ?_⟩
      rcases hside_or with h | h
      · exact absurd (h u hus) (Set.disjoint_right.mp hN_disj hu2)
      · exact h
  have hsite_node : ∀ v ∈ S.sites, R.map.IsNode v := fun v hv => by
    obtain ⟨r, _, pos, _, _, hlab_r⟩ := ho_app
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨R.map.faceStep^[pos ⟨i, hi⟩] r, hlab_r ⟨i, hi⟩⟩
  exact NodeMap.no_alternating_contacts_crosses hMv hMχ happ_out hK_disj hK₁ hK₂
    hf1 hl1 hf2 hl2 hne1
    (fun z hz => ⟨z, rfl, P₁.first, ⟨path_first_mem' hP₁.1, hsite_node _ hf1⟩, hz⟩)
    (fun z hz => ⟨z, rfl, P₁.last, ⟨path_last_mem' hP₁.1, hsite_node _ hl1⟩, hz⟩)
    (fun z hz => ⟨z, rfl, P₂.first, ⟨path_first_mem' hP₂.1, hsite_node _ hf2⟩, hz⟩)
    (fun z hz => ⟨z, rfl, P₂.last, ⟨path_last_mem' hP₂.1, hsite_node _ hl2⟩, hz⟩)
    hcr

/-- **Easy direction of Lemma 8.3 (proper cross form):** an vortex-free disk rendition excludes
every proper cross. -/
theorem Rendition.IsOrdinary.not_hasProperCross {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hord : R.IsOrdinary) : ¬ S.HasProperCross :=
  fun h => hord.not_hasCross hR h.toHasCross

end

/-! ## Section 2: Small boundary (`|Ω| ≤ 3`) — single-cell ordinary rendition on `B = Ω` -/

/-- Helper: `Map.sphere` labeled on its two vertices `(l₀, l₁)` (distinct if both `some`) is a valid
sphere `NodeMap`. -/
private theorem sphere_nodeMap_valid (l₀ l₁ : Option ℕ) (hne : ∀ v, l₀ = some v → l₁ ≠ some v) :
    let M : NodeMap := ⟨Map.sphere, fun z => if z.1 % 2 = 0 then l₀ else l₁⟩
    M.IsValid ∧ M.eulerChar = 2 := by
  intro M
  refine ⟨⟨Map.sphere_isClosed, fun z => ?_, fun a b v ha hb => ?_⟩, Map.eulerChar_sphere⟩
  · fin_cases z <;> simp [M, Map.sphere]
  · change (if a.1 % 2 = 0 then l₀ else l₁) = some v at ha
    change (if b.1 % 2 = 0 then l₀ else l₁) = some v at hb
    fin_cases a <;> fin_cases b <;> simp at ha hb
    · exact M.sameVertex_refl _
    · exact absurd hb (hne v ha)
    · exact M.sameVertex_t1 ⟨0, by change 0 < 4; omega⟩
    · exact absurd hb (hne v ha)
    · exact absurd ha (hne v hb)
    · exact M.sameVertex_refl _
    · exact absurd ha (hne v hb)
    · exact M.sameVertex_t1 ⟨1, by change 1 < 4; omega⟩
    · exact (M.sameVertex_t1 ⟨0, by change 0 < 4; omega⟩).symm
    · exact absurd hb (hne v ha)
    · exact M.sameVertex_refl _
    · exact absurd hb (hne v ha)
    · exact absurd ha (hne v hb)
    · exact (M.sameVertex_t1 ⟨1, by change 1 < 4; omega⟩).symm
    · exact absurd ha (hne v hb)
    · exact M.sameVertex_refl _

/-- For any nodup list `ω` of length `≤ 3`, there is a valid sphere `NodeMap` with exact node set
`ω.toFinset` and two distinct faces both carrying `ω` in cyclic order. -/
private theorem twoFaceSphere_of_length_le_three {ω : List ℕ} (hnd : ω.Nodup) (hle : ω.length ≤ 3) :
    ∃ (M : NodeMap) (f₀ f₁ : Fin M.F),
      M.IsValid ∧ M.eulerChar = 2 ∧
      (∀ v, M.IsNode v ↔ v ∈ ω) ∧
      ¬ M.SameFace f₀ f₁ ∧
      M.AppearsAround f₀ ω ∧ M.AppearsAround f₁ ω := by
  rcases ω with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
  · -- `ω = []`
    let M₀ : NodeMap := ⟨Map.sphere, fun _ => none⟩
    have hM₀ : M₀.IsValid ∧ M₀.eulerChar = 2 := by
      have h := sphere_nodeMap_valid none none (fun _ h => by cases h)
      have hEq : (⟨Map.sphere, fun z => if z.1 % 2 = 0 then none else none⟩ : NodeMap) = M₀ := by
        dsimp only [M₀]; congr 1; funext z; split_ifs <;> rfl
      rwa [hEq] at h
    let x₀ : Fin M₀.F := ⟨0, by change 0 < 4; omega⟩
    let M := M₀.addLoop x₀
    refine ⟨M, M₀.oldFlag x₀, M₀.newFlag2, M₀.addLoop_isValid hM₀.1 x₀,
      (M₀.addLoop_eulerChar hM₀.1 x₀).trans hM₀.2,
      fun v => (M₀.addLoop_isNode_iff x₀ v).trans (by simp [M₀, NodeMap.IsNode]),
      fun h => Map.addLoop_not_sameFace_new2_old hM₀.1.1 x₀ x₀ h.symm,
      ⟨M₀.oldFlag x₀, M.sameFace_refl _, Fin.elim0, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      M₀.addLoop_monogon_appearsAround_nil x₀⟩
  · -- `ω = [a]`
    let M₀ : NodeMap := ⟨Map.sphere, fun z => if z.1 % 2 = 0 then some a else none⟩
    have hM₀ := sphere_nodeMap_valid (some a) none (fun _ _ => by simp)
    let x₀ : Fin M₀.F := ⟨0, by change 0 < 4; omega⟩
    have happ₀ : M₀.AppearsAround x₀ [a] :=
      ⟨x₀, M₀.sameFace_refl _, fun _ => 0, fun i j hij => by have := i.2; have := j.2; simp at *; omega,
        fun _ => hM₀.1.1.faceLength_pos x₀, fun i => by fin_cases i; rfl⟩
    let M := M₀.addLoop x₀
    refine ⟨M, M₀.oldFlag x₀, M₀.newFlag2, M₀.addLoop_isValid hM₀.1 x₀,
      (M₀.addLoop_eulerChar hM₀.1 x₀).trans hM₀.2, fun v => ?_,
      fun h => Map.addLoop_not_sameFace_new2_old hM₀.1.1 x₀ x₀ h.symm,
      M₀.addLoop_appearsAround_all hM₀.1 x₀ x₀ happ₀,
      M₀.addLoop_monogon_appearsAround_singleton x₀ (by rfl)⟩
    rw [M₀.addLoop_isNode_iff]
    constructor
    · rintro ⟨z, hz⟩; simp only [M₀] at hz; split_ifs at hz; simp at hz; simp [hz]
    · intro hv; simp at hv; subst hv; exact ⟨x₀, rfl⟩
  · -- `ω = [a, b]`
    have hab : a ≠ b := by simp at hnd; exact hnd
    let M₀ : NodeMap := ⟨Map.sphere, fun z => if z.1 % 2 = 0 then some a else some b⟩
    have hM₀ := sphere_nodeMap_valid (some a) (some b) (fun v h1 h2 =>
      hab ((Option.some.inj h1).trans (Option.some.inj h2).symm))
    let x₀ : Fin M₀.F := ⟨0, by change 0 < 4; omega⟩
    have hstep0 : M₀.faceStep x₀ = ⟨3, by change 3 < 4; omega⟩ := rfl
    have hstep1 : M₀.faceStep ⟨3, by change 3 < 4; omega⟩ = x₀ := rfl
    have hfl0 : M₀.faceLength x₀ = 2 := by
      have hpos : 0 < M₀.faceLength x₀ := hM₀.1.1.faceLength_pos x₀
      have hdvd : M₀.faceLength x₀ ∣ 2 :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mp (by change M₀.faceStep (M₀.faceStep x₀) = x₀; rfl)
      have hne1 : M₀.faceLength x₀ ≠ 1 := fun h => by
        have := M₀.faceStep_iterate_faceLength x₀
        rw [h] at this
        have hv := congrArg Fin.val this
        simp [x₀, M₀, Map.faceStep, Map.sphere] at hv
      have hle2 : M₀.faceLength x₀ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have happ₀ : M₀.AppearsAround x₀ [a, b] := by
      refine ⟨x₀, M₀.sameFace_refl _, fun i => i.1, fun i j hij => hij,
        fun i => by rw [hfl0]; exact i.2, fun i => ?_⟩
      fin_cases i
      · rfl
      · change M₀.lab (M₀.faceStep x₀) = some b; rw [hstep0]; simp [M₀]
    have hbig := M₀.addEdge_bigon_and_shrunk hM₀.1 (x := x₀) (u := a) (v := b) rfl
      (by rw [hstep0]; simp [M₀]) hab
    refine ⟨M₀.addEdge x₀ (M₀.faceStep x₀), M₀.oldFlag x₀, M₀.oldFlag (M₀.faceStep x₀),
      hbig.1, hbig.2.1.trans hM₀.2, fun v => ?_, hbig.2.2.2.2.1,
      hbig.2.2.2.1, hbig.2.2.2.2.2.2.2.2.2.1 [a, b] happ₀⟩
    rw [hbig.2.2.1]
    constructor
    · rintro ⟨z, hz⟩; simp only [M₀] at hz; split_ifs at hz <;> simp at hz <;> simp [hz]
    · intro hv; simp at hv; rcases hv with rfl | rfl
      · exact ⟨⟨0, by change 0 < 4; omega⟩, rfl⟩
      · exact ⟨⟨1, by change 1 < 4; omega⟩, rfl⟩
  · -- `ω = [a, b, c]`
    have hne_abc : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      exact ⟨hnd.1.1, hnd.1.2, hnd.2.1⟩
    let A₁ : Map := Map.sphere.addLeaf ⟨0, by decide⟩
    have hA₁_cl : A₁.IsClosed := Map.addLeaf_isClosed Map.sphere_isClosed ⟨0, by decide⟩
    have hA₁_χ : A₁.eulerChar = 2 :=
      (Map.eulerChar_addLeaf Map.sphere_isClosed ⟨0, by decide⟩).trans Map.eulerChar_sphere
    -- Vertex classes of `A₁` (8 flags): `{0,2,4,6} ↦ a`, `{1,3} ↦ b`, `{5,7} ↦ c`.
    let lab₁ : Fin A₁.F → Option ℕ := fun z =>
      if z.1 = 1 ∨ z.1 = 3 then some b else if z.1 = 5 ∨ z.1 = 7 then some c else some a
    let M₁ : NodeMap := ⟨A₁, lab₁⟩
    have hM₁v : M₁.IsValid := by
      refine ⟨hA₁_cl, fun z => ?_, fun u v val hu hv => ?_⟩
      · fin_cases z <;> simp [M₁, lab₁, A₁, Map.addLeaf, Map.sphere, Map.extT2, Map.oldFlag,
          Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
      · have hcls : ∀ z : Fin A₁.F,
            (lab₁ z = some a → M₁.SameVertex z ⟨0, by change 0 < 8; omega⟩) ∧
            (lab₁ z = some b → M₁.SameVertex z ⟨1, by change 1 < 8; omega⟩) ∧
            (lab₁ z = some c → M₁.SameVertex z ⟨5, by change 5 < 8; omega⟩) := by
          intro z
          have ht1 : ∀ w : Fin A₁.F, M₁.SameVertex w (A₁.t1 w) := fun w => M₁.sameVertex_t1 w
          have ht2 : ∀ w : Fin A₁.F, M₁.SameVertex w (A₁.t2 w) := fun w => M₁.sameVertex_t2 w
          fin_cases z
          · refine ⟨fun _ => M₁.sameVertex_refl _,
              fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h hne_abc.1,
              fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h hne_abc.2.1⟩
          · refine ⟨fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h.symm hne_abc.1,
              fun _ => M₁.sameVertex_refl _,
              fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h hne_abc.2.2⟩
          · refine ⟨fun _ => by
                have h20 : A₁.t2 ⟨0, by change 0 < 8; omega⟩ = ⟨2, by change 2 < 8; omega⟩ := by
                  change A₁.t2 ⟨0, by decide⟩ = ⟨2, by decide⟩; decide
                exact (h20 ▸ (ht2 ⟨0, by change 0 < 8; omega⟩).symm),
              fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h hne_abc.1,
              fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h hne_abc.2.1⟩
          · refine ⟨fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h.symm hne_abc.1,
              fun _ => by
                have h31 : A₁.t2 ⟨1, by change 1 < 8; omega⟩ = ⟨3, by change 3 < 8; omega⟩ := by
                  change A₁.t2 ⟨1, by decide⟩ = ⟨3, by decide⟩; decide
                exact (h31 ▸ (ht2 ⟨1, by change 1 < 8; omega⟩).symm),
              fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h hne_abc.2.2⟩
          · refine ⟨fun _ => (ht1 ⟨0, by change 0 < 8; omega⟩).symm,
              fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h hne_abc.1,
              fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h hne_abc.2.1⟩
          · refine ⟨fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h.symm hne_abc.2.1,
              fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h.symm hne_abc.2.2,
              fun _ => M₁.sameVertex_refl _⟩
          · refine ⟨fun _ => (ht2 ⟨4, by change 4 < 8; omega⟩).symm.trans (ht1 ⟨0, by change 0 < 8; omega⟩).symm,
              fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h hne_abc.1,
              fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h hne_abc.2.1⟩
          · refine ⟨fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h.symm hne_abc.2.1,
              fun h => by simp [lab₁, A₁, Map.addLeaf, Map.sphere] at h; exact absurd h.symm hne_abc.2.2,
              fun _ => (ht2 ⟨5, by change 5 < 8; omega⟩).symm⟩
        have hval_cases : val = a ∨ val = b ∨ val = c := by
          dsimp only [M₁, lab₁] at hu; split_ifs at hu <;> simp at hu <;> tauto
        rcases hval_cases with rfl | rfl | rfl
        · exact ((hcls u).1 hu).trans ((hcls v).1 hv).symm
        · exact ((hcls u).2.1 hu).trans ((hcls v).2.1 hv).symm
        · exact ((hcls u).2.2 hu).trans ((hcls v).2.2 hv).symm
    -- Trace `M₁.faceStep` starting at `x := 3` (`lab = b`): `3 ↦ 6 ↦ 5 ↦ 0 ↦ 3` (length 4)!
    let x₁ : Fin A₁.F := ⟨3, by change 3 < 8; omega⟩
    let y₁ : Fin A₁.F := ⟨5, by change 5 < 8; omega⟩
    have hf1 : M₁.faceStep x₁ = ⟨6, by change 6 < 8; omega⟩ := by
      change A₁.faceStep ⟨3, by decide⟩ = ⟨6, by decide⟩; decide
    have hf2 : M₁.faceStep ⟨6, by change 6 < 8; omega⟩ = y₁ := by
      change A₁.faceStep ⟨6, by decide⟩ = ⟨5, by decide⟩; decide
    have hf3 : M₁.faceStep y₁ = ⟨0, by change 0 < 8; omega⟩ := by
      change A₁.faceStep ⟨5, by decide⟩ = ⟨0, by decide⟩; decide
    have hf4 : M₁.faceStep ⟨0, by change 0 < 8; omega⟩ = x₁ := by
      change A₁.faceStep ⟨0, by decide⟩ = ⟨3, by decide⟩; decide
    have hfl₁ : M₁.faceLength x₁ = 4 := by
      have hper : M₁.faceStep^[4] x₁ = x₁ := by
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hf1, hf2, hf3, hf4]
      have hdvd : M₁.faceLength x₁ ∣ 4 := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
      have hpos := hM₁v.1.faceLength_pos x₁
      have hne1 : M₁.faceLength x₁ ≠ 1 := fun h => by
        have := M₁.faceStep_iterate_faceLength x₁; rw [h] at this
        have h1 : M₁.faceStep x₁ = x₁ := this
        rw [hf1] at h1; have := congrArg Fin.val h1; simp [x₁] at this
      have hne2 : M₁.faceLength x₁ ≠ 2 := fun h => by
        have := M₁.faceStep_iterate_faceLength x₁; rw [h] at this
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hf1, hf2] at this
        have := congrArg Fin.val this; simp [x₁, y₁] at this
      have hle4 : M₁.faceLength x₁ ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      interval_cases h : M₁.faceLength x₁ <;> omega
    have hxy₁ : M₁.SameFaceOrbit x₁ y₁ :=
      ⟨2, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hf1, hf2]⟩
    have hne_xy₁ : x₁ ≠ y₁ := fun h => by have := congrArg Fin.val h; simp [x₁, y₁] at this
    -- Add edge `(x₁, y₁)` (between `b` and `c`) to split the 4-face into two length-3 triangles!
    let M₂ := M₁.addEdge x₁ y₁
    have hM₂v := M₁.addEdge_isValid hM₁v hxy₁ hne_xy₁
    have hM₂χ : M₂.eulerChar = 2 := (M₁.addEdge_eulerChar hM₁v hxy₁ hne_xy₁).trans hA₁_χ
    have hpref := Map.addEdge_faceStep_prefix hM₁v.1 hxy₁ hne_xy₁ (k := 2) (by rw [hfl₁]; decide)
      (by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hf1, hf2])
    have hL1 : M₂.faceLength (M₁.oldFlag x₁) = 3 := by
      have hper : M₂.faceStep^[3] (M₁.oldFlag x₁) = M₁.oldFlag x₁ := hpref.2.2.1
      have hdvd : M₂.faceLength (M₁.oldFlag x₁) ∣ 3 := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
      have hpos : 0 < M₂.faceLength (M₁.oldFlag x₁) := hM₂v.1.faceLength_pos (M₁.oldFlag x₁)
      have hne1 : M₂.faceLength (M₁.oldFlag x₁) ≠ 1 := fun h => by
        have hstep1 := M₂.faceStep_iterate_faceLength (M₁.oldFlag x₁)
        rw [h, Function.iterate_one] at hstep1
        have hstep := hpref.1 1 (by decide)
        change M₂.faceStep (M₁.oldFlag x₁) = M₁.oldFlag (M₁.faceStep x₁) at hstep
        rw [hstep, hf1] at hstep1
        have hv := congrArg Fin.val (M₁.oldFlag_injective hstep1); simp [x₁] at hv
      have hle3 : M₂.faceLength (M₁.oldFlag x₁) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      interval_cases h : M₂.faceLength (M₁.oldFlag x₁) <;> omega
    have hL2 : M₂.faceLength (M₁.oldFlag y₁) = 3 := by
      have hper : M₂.faceStep^[3] (M₁.oldFlag y₁) = M₁.oldFlag y₁ := by
        have := hpref.2.2.2.2.2; rw [hfl₁] at this; exact this
      have hdvd : M₂.faceLength (M₁.oldFlag y₁) ∣ 3 := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
      have hpos : 0 < M₂.faceLength (M₁.oldFlag y₁) := hM₂v.1.faceLength_pos (M₁.oldFlag y₁)
      have hne1 : M₂.faceLength (M₁.oldFlag y₁) ≠ 1 := fun h => by
        have hstep1 := M₂.faceStep_iterate_faceLength (M₁.oldFlag y₁)
        rw [h, Function.iterate_one] at hstep1
        have hstep := hpref.2.2.2.1 1 (by rw [hfl₁])
        change M₂.faceStep (M₁.oldFlag y₁) = M₁.oldFlag (M₁.faceStep^[3] x₁) at hstep
        rw [hstep] at hstep1
        have h3 : M₁.faceStep^[3] x₁ = ⟨0, by change 0 < 8; omega⟩ := by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hf1, hf2, hf3]
        rw [h3] at hstep1
        have hv := congrArg Fin.val (M₁.oldFlag_injective hstep1); simp [y₁] at hv
      have hle3 : M₂.faceLength (M₁.oldFlag y₁) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      interval_cases h : M₂.faceLength (M₁.oldFlag y₁) <;> omega
    have hstep1_1 : M₂.faceStep^[1] (M₁.oldFlag x₁) = M₁.oldFlag ⟨6, by change 6 < 8; omega⟩ := by
      have := hpref.1 1 (by decide); simpa [hf1] using this
    have hstep1_2 : M₂.faceStep^[2] (M₁.oldFlag x₁) = M₁.newFlag1 := hpref.2.1
    have hstep1_3 : M₂.faceStep^[3] (M₁.oldFlag x₁) = M₁.oldFlag x₁ := hpref.2.2.1
    have happ_f1_rev : M₂.AppearsAround (M₁.oldFlag x₁) [c, b, a] := by
      have hsf_n1 : M₂.SameFace (M₁.oldFlag x₁) M₁.newFlag1 := by
        rw [← hstep1_2]; exact M₂.sameFace_faceStep_iterate _ 2
      have hfl_n1 : M₂.faceLength M₁.newFlag1 = 3 :=
        (hM₂v.1.faceLength_eq_of_sameFace hsf_n1).trans hL1
      refine ⟨M₁.newFlag1, hsf_n1, fun i => i.1, fun i j hij => hij,
        fun i => by rw [hfl_n1]; exact i.2, fun i => ?_⟩
      fin_cases i
      · simp [M₂, Map.newFlag1, M₁, lab₁, y₁, A₁, Map.addLeaf, Map.sphere]
      · have h1 : M₂.faceStep^[1] M₁.newFlag1 = M₁.oldFlag x₁ := by
          rw [← hstep1_2, ← Function.iterate_add_apply]; exact hstep1_3
        change M₂.lab (M₂.faceStep^[1] M₁.newFlag1) = some b
        rw [h1]; simp [M₂, Map.oldFlag, M₁, lab₁, x₁, A₁, Map.addLeaf, Map.sphere]
      · have h2 : M₂.faceStep^[2] M₁.newFlag1 = M₁.oldFlag ⟨6, by change 6 < 8; omega⟩ := by
          rw [← hstep1_2, ← Function.iterate_add_apply]
          change M₂.faceStep^[1 + 3] (M₁.oldFlag x₁) = _
          rw [Function.iterate_add_apply, hstep1_3]; exact hstep1_1
        change M₂.lab (M₂.faceStep^[2] M₁.newFlag1) = some a
        rw [h2]; simp [M₂, Map.oldFlag, M₁, lab₁, A₁, Map.addLeaf, Map.sphere]
    have happ_f1 : M₂.AppearsAround (M₁.oldFlag x₁) [a, b, c] :=
      hM₂v.appearsAround_reverse_iff.mp happ_f1_rev
    have hstep2_1 : M₂.faceStep^[1] (M₁.oldFlag y₁) = M₁.oldFlag ⟨0, by change 0 < 8; omega⟩ := by
      have h := hpref.2.2.2.1 1 (by rw [hfl₁])
      have h3 : M₁.faceStep^[3] x₁ = ⟨0, by change 0 < 8; omega⟩ := by
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hf1, hf2, hf3]
      simpa [h3] using h
    have hstep2_2 : M₂.faceStep^[2] (M₁.oldFlag y₁) = M₁.newFlag2 := by
      have h := hpref.2.2.2.2.1; rw [hfl₁] at h; exact h
    have hstep2_3 : M₂.faceStep^[3] (M₁.oldFlag y₁) = M₁.oldFlag y₁ := by
      have h := hpref.2.2.2.2.2; rw [hfl₁] at h; exact h
    have happ_f2 : M₂.AppearsAround (M₁.oldFlag y₁) [a, b, c] := by
      have hsf_0 : M₂.SameFace (M₁.oldFlag y₁) (M₁.oldFlag ⟨0, by change 0 < 8; omega⟩) := by
        rw [← hstep2_1]; exact M₂.sameFace_faceStep_iterate _ 1
      have hfl_0 : M₂.faceLength (M₁.oldFlag ⟨0, by change 0 < 8; omega⟩) = 3 :=
        (hM₂v.1.faceLength_eq_of_sameFace hsf_0).trans hL2
      refine ⟨M₁.oldFlag ⟨0, by change 0 < 8; omega⟩, hsf_0, fun i => i.1, fun i j hij => hij,
        fun i => by rw [hfl_0]; exact i.2, fun i => ?_⟩
      fin_cases i
      · simp [M₂, Map.oldFlag, M₁, lab₁, A₁, Map.addLeaf, Map.sphere]
      · have h1 : M₂.faceStep^[1] (M₁.oldFlag ⟨0, by change 0 < 8; omega⟩) = M₁.newFlag2 := by
          rw [← hstep2_1, ← Function.iterate_add_apply]; exact hstep2_2
        change M₂.lab (M₂.faceStep^[1] (M₁.oldFlag ⟨0, by change 0 < 8; omega⟩)) = some b
        rw [h1]; simp [M₂, Map.newFlag2, M₁, lab₁, x₁, A₁, Map.addLeaf, Map.sphere]
      · have h2 : M₂.faceStep^[2] (M₁.oldFlag ⟨0, by change 0 < 8; omega⟩) = M₁.oldFlag y₁ := by
          rw [← hstep2_1, ← Function.iterate_add_apply]; exact hstep2_3
        change M₂.lab (M₂.faceStep^[2] (M₁.oldFlag ⟨0, by change 0 < 8; omega⟩)) = some c
        rw [h2]; simp [M₂, Map.oldFlag, M₁, lab₁, y₁, A₁, Map.addLeaf, Map.sphere]
    refine ⟨M₂, M₁.oldFlag x₁, M₁.oldFlag y₁, hM₂v, hM₂χ, fun v => ?_,
      (Map.addEdge_not_sameFace_left_right hM₁v.1 hxy₁ hne_xy₁).1, happ_f1, happ_f2⟩
    rw [M₁.addEdge_isNode_iff]
    constructor
    · rintro ⟨z, hz⟩; simp only [M₁, lab₁] at hz; split_ifs at hz <;> simp at hz <;> simp [hz]
    · intro hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨⟨0, by change 0 < 8; omega⟩, by simp [M₁, lab₁, A₁, Map.addLeaf, Map.sphere]⟩
      · exact ⟨⟨1, by change 1 < 8; omega⟩, by simp [M₁, lab₁, A₁, Map.addLeaf, Map.sphere]⟩
      · exact ⟨⟨5, by change 5 < 8; omega⟩, by simp [M₁, lab₁, A₁, Map.addLeaf, Map.sphere]⟩
  · simp at hle; omega

/-- For a valid society with at most three boundary vertices, `B = Ω` satisfies all guarantees of
Lemma 8.3 and admits a single-cell vortex-free disk rendition on exact node set `B`. -/
private theorem singleCellRendition_of_length_le_three {S : Society} (hS : S.IsValid)
    (hle : S.sites.length ≤ 3) :
    let B := S.sites.toFinset
    IsLinkedBag S.graph B B 4 ∧
    (∀ U : Finset ℕ, U.Nonempty → U ⊆ B → Disjoint U B → 4 ≤ (torsoNbrs S.graph B U).card) ∧
    ∃ R : Rendition,
      R.IsRendition S ∧ R.IsOrdinary ∧
      (∀ v, R.map.IsNode v ↔ v ∈ B) ∧ R.cells.length = 1 := by
  classical
  intro B
  have hB_range : B ⊆ Finset.range S.graph.n := fun v hv =>
    Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))
  have hB_card : B.card ≤ 3 := by
    rw [List.toFinset_card_of_nodup hS.2.1]; exact hle
  have hlinked : IsLinkedBag S.graph B B 4 := by
    refine ⟨Finset.Subset.refl _, hB_range, fun w _ _ => ?_, fun X hX _ => ?_⟩
    · have hsub : omittedCompNbrs S.graph B w ⊆ B := Finset.filter_subset _ _
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (by omega)
    · let eX : Fin X.card ≃ X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
      refine ⟨fun i => ⟨(eX i).1, (eX i).1, (eX i).2, hX (eX i).2,
        SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩, fun i j hij v hv1 hv2 => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv1 hv2
      exact hij (eX.injective (Subtype.ext (hv1.symm.trans hv2)))
  have h4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B → Disjoint U B →
      4 ≤ (torsoNbrs S.graph B U).card := fun U ⟨u, hu⟩ hUB hdisj =>
    absurd (hUB hu) (Finset.disjoint_left.mp hdisj hu)
  obtain ⟨M, f₀, f₁, hMv, hMχ, hMN, hne_f, happ₀, happ₁⟩ :=
    twoFaceSphere_of_length_le_three hS.2.1 hle
  let c₀ : Cell := ⟨S.sites, List.range S.graph.n, List.range S.graph.m, f₁.1⟩
  let R : Rendition := ⟨M, f₀.1, [c₀], 0⟩
  refine ⟨hlinked, h4, R, ?_, ?_, fun v => (hMN v).trans List.mem_toFinset.symm, rfl⟩
  · refine ⟨hMv, hMχ, fun v hv => hS.2.2 v ((hMN v).mp hv), ⟨f₀.2, happ₀⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc; simp only [R, List.mem_singleton] at hc; subst hc
      exact ⟨hS.2.1, fun v hv => List.mem_range.mpr (hS.2.2 v hv),
        fun v hv => List.mem_range.mp hv, ⟨f₁.2, happ₁⟩⟩
    · intro c hc hcf hof; simp only [R, List.mem_singleton] at hc; subst hc
      exact fun h => hne_f h.symm
    · intro i j hij; have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2
      exact absurd (Fin.ext (by omega)) hij
    · intro c hc j hj; simp only [R, List.mem_singleton] at hc; subst hc
      have hjm : j < S.graph.m := List.mem_range.mp hj
      have hvalid := hS.1 _ (List.getElem_mem hjm)
      exact ⟨hjm, List.mem_range.mpr hvalid.1, List.mem_range.mpr hvalid.2⟩
    · intro j hj
      exact ⟨⟨0, by simp [R]⟩, List.mem_range.mpr hj, fun i' _ => by
        have hi' : i'.1 < 1 := i'.2; exact Fin.ext (by dsimp only; omega)⟩
    · intro v hv; exact Or.inr ⟨c₀, by simp [R], List.mem_range.mpr hv⟩
    · intro c hc v _ hvN; simp only [R, List.mem_singleton] at hc; subst hc
      exact (hMN v).mp hvN
    · intro i j hij; have hi : i.1 < 1 := i.2; have hj : j.1 < 1 := j.2
      exact absurd (Fin.ext (by omega)) hij
  · intro c hc; simp only [R, List.mem_singleton] at hc; subst hc; exact hle

/-! ## Section 3: Supplied bag (`|Ω| ≥ 4`) — reduction to Two Paths + Claim 8.A -/

/-- Convert a simple path walk in `G.adj` (with vertices `< G.n`) into a `MinorDecomp.Path`. -/
private theorem simpleWalk_to_path {G : Graph} (hG : G.IsValid) {a b : ℕ}
    (w : G.adj.Walk a b) (hw : w.IsPath) (ha : a < G.n) :
    ∃ P : Path,
      P.IsPathIn G {v | v < G.n} {j | j < G.m} ∧
      P.verts = w.support ∧ P.first = a ∧ P.last = b := by
  classical
  have hedge_of_adj : ∀ {u v : ℕ}, G.adj.Adj u v →
      ∃ j : Fin G.m, Joins (G.edge j) u v := by
    intro u v ⟨_, e, he, hjoin⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
    refine ⟨⟨k, hk⟩, ?_⟩
    change Joins (G.edges[k]'hk) u v
    rwa [hget]
  induction w with
  | @nil u =>
    refine ⟨⟨[u], []⟩, ⟨List.cons_ne_nil _ _, List.nodup_singleton _, rfl,
      fun v hv => by simp at hv; exact hv ▸ ha, fun i => Fin.elim0 i⟩, rfl, rfl, rfl⟩
  | @cons u v c huv rest ih =>
    have hv_lt : v < G.n := (hG.adj_lt huv).2
    have hrest_path : rest.IsPath := hw.of_cons
    obtain ⟨P', hP', hPv, hPf, hPl⟩ := ih hrest_path hv_lt
    obtain ⟨j, hj⟩ := hedge_of_adj huv
    have hu_nmem : u ∉ rest.support := by
      have hnd := hw.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    let P : Path := ⟨u :: P'.verts, j.1 :: P'.edges⟩
    refine ⟨P, ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_⟩
    · rw [List.nodup_cons]; exact ⟨hPv.symm ▸ hu_nmem, hP'.2.1⟩
    · simp only [P, List.length_cons]; have := hP'.2.2.1; omega
    · intro x hx; simp only [P, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha
      · exact hP'.2.2.2.1 x hx'
    · intro ⟨idx, hidx⟩
      cases idx with
      | zero =>
        refine ⟨j.2, j.2, ?_⟩
        have h0 : P.verts.getD 0 0 = u := rfl
        have h1 : P.verts.getD 1 0 = v := by
          cases hvP : P'.verts with
          | nil => exact (hP'.1 hvP).elim
          | cons x xs =>
            have hx : x = v := by simpa [Path.first, hvP] using hPf
            simp [P, hvP, hx]
        change Joins (G.edge j) (P.verts.getD 0 0) (P.verts.getD 1 0)
        rw [h0, h1]; exact hj
      | succ k =>
        have hk : k < P'.edges.length := by simp [P] at hidx; omega
        obtain ⟨hm, he, hjoin⟩ := hP'.2.2.2.2 ⟨k, hk⟩
        refine ⟨hm, he, ?_⟩
        simpa [P] using hjoin
    · simp [P, hPv]
    · change (u :: P'.verts).getLastD 0 = c
      cases hvP : P'.verts with
      | nil => exact (hP'.1 hvP).elim
      | cons x xs =>
        rw [← hPl, Path.last, hvP]
        rfl

private theorem list_idxOf_le_of_getElem (l : List ℕ) (a : ℕ) {i : ℕ} (hi : i < l.length)
    (heq : l[i]'hi = a) : l.idxOf a ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at heq
      subst heq; simp [List.idxOf_cons_self]
    | succ k =>
      simp only [List.getElem_cons_succ] at heq
      by_cases hxa : x = a
      · subst hxa; simp [List.idxOf_cons_self]
      · rw [List.idxOf_cons_ne _ hxa]
        have := ih (by simp at hi; omega) heq
        omega

/-- `Crosses` is preserved under mapping the society vertex list by a function injective on the
list. -/
private theorem crosses_map_iff {Ω : List ℕ} (f : ℕ → ℕ)
    (hinj : ∀ x ∈ Ω, ∀ y ∈ Ω, f x = f y → x = y)
    {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ ∈ Ω) (ha₂ : a₂ ∈ Ω) (hb₁ : b₁ ∈ Ω) (hb₂ : b₂ ∈ Ω) :
    Crosses (Ω.map f) (f a₁) (f a₂) (f b₁) (f b₂) ↔ Crosses Ω a₁ a₂ b₁ b₂ := by
  have hidx : ∀ x ∈ Ω, (Ω.map f).idxOf (f x) = Ω.idxOf x := by
    intro x hx
    have hlt : Ω.idxOf x < Ω.length := List.idxOf_lt_length_iff.mpr hx
    have hget : (Ω.map f)[Ω.idxOf x]'(by simp; exact hlt) = f x := by
      simp [List.getElem_idxOf]
    have hfirst : ∀ k (_ : k < Ω.idxOf x), (Ω.map f)[k]'(by simp; omega) ≠ f x := fun k hk h => by
      simp only [List.getElem_map] at h
      have hkx := hinj _ (List.getElem_mem (by omega)) x hx h
      have := list_idxOf_le_of_getElem Ω x (by omega) hkx
      omega
    have hle1 : (Ω.map f).idxOf (f x) ≤ Ω.idxOf x :=
      list_idxOf_le_of_getElem (Ω.map f) (f x) (by simp; exact hlt) hget
    have hge1 : Ω.idxOf x ≤ (Ω.map f).idxOf (f x) := by
      by_contra hlt'
      push Not at hlt'
      have hm : (Ω.map f).idxOf (f x) < (Ω.map f).length :=
        List.idxOf_lt_length_iff.mpr (List.mem_map_of_mem hx)
      exact hfirst _ hlt' (List.getElem_idxOf hm)
    omega
  simp only [Crosses, hidx a₁ ha₁, hidx a₂ ha₂, hidx b₁ hb₁, hidx b₂ hb₂]

public section

/-- Steps 1–4 of Lemma 8.3: for a cross-free valid society `S` with `4 ≤ |Ω|` and a 4-linked bag
`B`, its clique torso `setTorso S.graph B` is internally four-connected and cross-free, hence
embeds in a disk via `twoPaths` (Claim 8.B) and produces an `ExteriorDiskDrawing`. -/
theorem torso_exteriorDiskDrawing {S : Society} (hS : S.IsValid)
    (hΩ_len : 4 ≤ S.sites.length) {B : Finset ℕ}
    (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    (hnc : ¬ S.HasProperCross) :
    Nonempty (ExteriorDiskDrawing (setTorso S.graph B) B S.sites B (setTorso S.graph B) none) := by
  classical
  obtain ⟨hΩB, hB_range, h3_lt, hlink⟩ := hB
  have h3 : ∀ w < S.graph.n, w ∉ B → (omittedCompNbrs S.graph B w).card ≤ 3 :=
    fun w hw hwn => Nat.lt_succ_iff.mp (h3_lt w hw hwn)
  have hΩ_sub : ∀ v ∈ S.sites, v ∈ B := fun v hv => hΩB (List.mem_toFinset.mpr hv)
  -- Step 1: Build the simple clique torso society `ST` on `Fin B.card`.
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let toB : ℕ → ℕ := fun i => if h : i < B.card then (eB ⟨i, h⟩).1 else S.graph.n + i
  let fromB : ℕ → ℕ := fun v => if hv : v ∈ B then (eB.symm ⟨v, hv⟩).1 else 0
  have htoB_inj : Function.Injective toB := by
    intro i j hij
    dsimp only [toB] at hij
    by_cases hi : i < B.card <;> by_cases hj : j < B.card
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact congrArg Fin.val (eB.injective (Subtype.ext hij))
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hlt : (eB ⟨i, hi⟩).1 < S.graph.n := Finset.mem_range.mp (hB_range (eB ⟨i, hi⟩).2)
      omega
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hlt : (eB ⟨j, hj⟩).1 < S.graph.n := Finset.mem_range.mp (hB_range (eB ⟨j, hj⟩).2)
      omega
    · simp only [hi, hj, ↓reduceDIte] at hij; omega
  have hto_from : ∀ v ∈ B, toB (fromB v) = v := fun v hv => by
    have hlt : (eB.symm ⟨v, hv⟩).1 < B.card := (eB.symm ⟨v, hv⟩).2
    simp only [fromB, hv, ↓reduceDIte, toB, hlt, Fin.eta, Equiv.apply_symm_apply]
  have hfrom_to : ∀ i (hi : i < B.card), fromB (toB i) = i := fun i hi => by
    have hmem : (eB ⟨i, hi⟩).1 ∈ B := (eB ⟨i, hi⟩).2
    simp only [toB, hi, ↓reduceDIte, fromB, hmem, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hfrom_lt : ∀ v ∈ B, fromB v < B.card := fun v hv => by
    simp only [fromB, hv, ↓reduceDIte]; exact (eB.symm ⟨v, hv⟩).2
  have hfrom_inj : ∀ u ∈ B, ∀ v ∈ B, fromB u = fromB v → u = v := fun u hu v hv h => by
    rw [← hto_from u hu, ← hto_from v hv, h]
  let T := setTorso S.graph B
  let edgeList : List (ℕ × ℕ) :=
    (List.finRange B.card).flatMap fun i =>
      ((List.finRange B.card).filter fun j =>
        decide (i.1 < j.1 ∧ T.Adj (eB i).1 (eB j).1)).map fun j => (i.1, j.1)
  let GT : Graph := ⟨B.card, edgeList⟩
  let ST : Society := ⟨GT, S.sites.map fromB⟩
  have hmem_edgeList : ∀ p : ℕ × ℕ, p ∈ edgeList ↔
      ∃ (hi : p.1 < B.card) (hj : p.2 < B.card), p.1 < p.2 ∧ T.Adj (eB ⟨p.1, hi⟩).1 (eB ⟨p.2, hj⟩).1 := by
    rintro ⟨a, b⟩
    simp only [edgeList, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨i, j, ⟨hlt, hadj⟩, rfl, rfl⟩
      exact ⟨i.2, j.2, hlt, hadj⟩
    · rintro ⟨ha, hb, hlt, hadj⟩
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨hlt, hadj⟩, rfl, rfl⟩
  have hGT_valid : GT.IsValid := by
    intro e he
    obtain ⟨h1, h2, _, _⟩ := (hmem_edgeList e).mp he
    exact ⟨h1, h2⟩
  have hGT_adj_iff : ∀ i j : ℕ, GT.adj.Adj i j ↔
      ∃ (hi : i < B.card) (hj : j < B.card), T.Adj (eB ⟨i, hi⟩).1 (eB ⟨j, hj⟩).1 := by
    intro i j
    constructor
    · rintro ⟨_, e, he, hjoin⟩
      obtain ⟨h1, h2, _, hadj⟩ := (hmem_edgeList e).mp he
      rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1, h2, hadj⟩
      · exact ⟨h2, h1, hadj.symm⟩
    · rintro ⟨hi, hj, hadj⟩
      have hne : i ≠ j := fun h => by subst h; exact T.ne_of_adj hadj rfl
      refine ⟨hne, ?_⟩
      by_cases hlt : i < j
      · exact ⟨(i, j), (hmem_edgeList (i, j)).mpr ⟨hi, hj, hlt, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(j, i), (hmem_edgeList (j, i)).mpr ⟨hj, hi, by omega, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hST_valid : ST.IsValid := by
    refine ⟨hGT_valid, ?_, fun v hv => ?_⟩
    · exact hS.2.1.map_on fun x hx y hy hxy => hfrom_inj x (hΩ_sub x hx) y (hΩ_sub y hy) hxy
    · rw [List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact hfrom_lt u (hΩ_sub u hu)
  -- Step 2: `ST` is internally four-connected (via `lemma_8_2_c`).
  have h4_torso : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B → Disjoint U S.sites.toFinset →
      4 ≤ (torsoNbrs S.graph B U).card :=
    fun U hUne hUB hUΩ => lemma_8_2_c hS.1 hΩB hB_range hlink hUne hUB hUΩ
  have hST_i4c : ST.IsInternallyFourConnected := by
    refine ⟨by simp [ST, hΩ_len], fun A D hAD hΩA hDA hord => ?_⟩
    exfalso
    let U : Finset ℕ := (D \ A).image toB
    have hDA_lt : ∀ i ∈ D \ A, i < B.card := fun i hi =>
      Finset.mem_range.mp (hAD.subset_range_right (Finset.mem_sdiff.mp hi).1)
    have hUne : U.Nonempty := hDA.image toB
    have hUB : U ⊆ B := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      have hlt := hDA_lt i hi
      simp only [toB, hlt, ↓reduceDIte]; exact (eB ⟨i, hlt⟩).2
    have hUΩ : Disjoint U S.sites.toFinset := by
      rw [Finset.disjoint_left]
      intro u hu huΩ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      have hlt := hDA_lt i hi
      have hv_sites : toB i ∈ S.sites := List.mem_toFinset.mp huΩ
      have hi_st : i ∈ ST.sites := by
        rw [← hfrom_to i hlt]; exact List.mem_map_of_mem hv_sites
      exact (Finset.mem_sdiff.mp hi).2 (hΩA i hi_st)
    have hsub_sep : torsoNbrs S.graph B U ⊆ (A ∩ D).image toB := by
      intro w hw
      simp only [torsoNbrs, Finset.mem_filter] at hw
      obtain ⟨hwB, hw_nU, u, huU, huw⟩ := hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huU
      have hi_lt := hDA_lt i hi
      let j := fromB w
      have hj_lt : j < B.card := hfrom_lt w hwB
      have hij_adj : GT.adj.Adj i j := by
        rw [hGT_adj_iff]
        refine ⟨hi_lt, hj_lt, ?_⟩
        have h1 : (eB ⟨i, hi_lt⟩).1 = toB i := by simp [toB, hi_lt]
        have h2 : (eB ⟨j, hj_lt⟩).1 = w := by
          have := hto_from w hwB
          simpa [toB, hj_lt, j] using this
        rwa [h1, h2]
      have hj_range : j ∈ A ∪ D := by rw [hAD.1]; exact Finset.mem_range.mpr hj_lt
      have hj_nAD : j ∉ A \ D := fun h => hAD.2 j h i hi hij_adj.symm
      have hj_nDA : j ∉ D \ A := fun h => hw_nU (Finset.mem_image.mpr ⟨j, h, hto_from w hwB⟩)
      have hj_inter : j ∈ A ∩ D := by
        rw [Finset.mem_inter]
        rcases Finset.mem_union.mp hj_range with hA | hD
        · exact ⟨hA, by by_contra h; exact hj_nAD (Finset.mem_sdiff.mpr ⟨hA, h⟩)⟩
        · exact ⟨by by_contra h; exact hj_nDA (Finset.mem_sdiff.mpr ⟨hD, h⟩), hD⟩
      exact Finset.mem_image.mpr ⟨j, hj_inter, hto_from w hwB⟩
    have h4U := h4_torso U hUne hUB hUΩ
    have hle := le_trans (Finset.card_le_card hsub_sep) Finset.card_image_le
    omega
  -- Step 3: `ST` has no proper cross (via `lemma_8_2_b_lift` + `hasProperCross_iff_hasCross`).
  have hST_nc : ¬ ST.HasProperCross := by
    intro hcr_st
    have hcr' : ST.HasCross := hcr_st.toHasCross
    rcases hcr' with ⟨P₁, P₂, hP₁, hP₂, hdisjP, hne1, hne2, hf1, hl1, hf2, hl2, hcr⟩
    let I : Bool → Finset ℕ := fun b =>
      if b then P₂.verts.toFinset.image toB else P₁.verts.toFinset.image toB
    have hpath_conn : ∀ P : Path, P.IsPathIn GT {v | v < GT.n} {j | j < GT.m} →
        (P.verts.toFinset.image toB) ⊆ B ∧
        (T.induce ((P.verts.toFinset.image toB : Finset ℕ) : Set ℕ)).Connected := by
      intro P hP
      have hsub : P.verts.toFinset.image toB ⊆ B := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        have hlt : i < B.card := hP.2.2.2.1 i (List.mem_toFinset.mp hi)
        simp only [toB, hlt, ↓reduceDIte]; exact (eB ⟨i, hlt⟩).2
      have hreach0 : ∀ k (hk : k < P.verts.length),
          (T.induce ((P.verts.toFinset.image toB : Finset ℕ) : Set ℕ)).Reachable
            ⟨toB (P.verts[0]'(List.length_pos_of_ne_nil hP.1)),
              Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.getElem_mem _), rfl⟩⟩
            ⟨toB (P.verts[k]'hk),
              Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.getElem_mem hk), rfl⟩⟩ := by
        intro k
        induction k with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ k ih =>
          intro hk
          have hkE : k < P.edges.length := by have := hP.2.2.1; omega
          obtain ⟨hm, _, hjoin⟩ := hP.2.2.2.2 ⟨k, hkE⟩
          have hd0 : P.verts.getD k 0 = P.verts[k]'(by omega) := list_getD_eq_getElem _ _ (by omega)
          have hd1 : P.verts.getD (k + 1) 0 = P.verts[k + 1]'hk := list_getD_eq_getElem _ _ hk
          rw [hd0, hd1] at hjoin
          have hne_k : P.verts[k]'(by omega) ≠ P.verts[k + 1]'hk := fun h => by
            have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; omega
          have hadj_GT : GT.adj.Adj (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) :=
            ⟨hne_k, GT.edge ⟨P.edges[k]'hkE, hm⟩, List.getElem_mem hm, hjoin⟩
          obtain ⟨h1, h2, hadj_T⟩ := (hGT_adj_iff _ _).mp hadj_GT
          have hstep : (T.induce ((P.verts.toFinset.image toB : Finset ℕ) : Set ℕ)).Adj
              ⟨toB (P.verts[k]'(by omega)),
                Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.getElem_mem (by omega)), rfl⟩⟩
              ⟨toB (P.verts[k + 1]'hk),
                Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.getElem_mem hk), rfl⟩⟩ := by
            change T.Adj (toB (P.verts[k]'(by omega))) (toB (P.verts[k + 1]'hk))
            simpa [toB, h1, h2] using hadj_T
          exact (ih (by omega)).trans hstep.reachable
      refine ⟨hsub, { preconnected := fun x y => ?_, nonempty := ?_ }⟩
      · obtain ⟨ix, hix, hx_eq⟩ := Finset.mem_image.mp x.2
        obtain ⟨iy, hiy, hy_eq⟩ := Finset.mem_image.mp y.2
        obtain ⟨kx, hkx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hix)
        obtain ⟨ky, hky, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hiy)
        have hrx := hreach0 kx hkx
        have hry := hreach0 ky hky
        have hx' : x = ⟨toB (P.verts[kx]'hkx),
            Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.getElem_mem hkx), rfl⟩⟩ :=
          Subtype.ext hx_eq.symm
        have hy' : y = ⟨toB (P.verts[ky]'hky),
            Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.getElem_mem hky), rfl⟩⟩ :=
          Subtype.ext hy_eq.symm
        rw [hx', hy']; exact hrx.symm.trans hry
      · exact ⟨⟨toB (P.verts[0]'(List.length_pos_of_ne_nil hP.1)),
          Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.getElem_mem _), rfl⟩⟩⟩
    obtain ⟨hI1_sub, hI1_conn⟩ := hpath_conn P₁ hP₁
    obtain ⟨hI2_sub, hI2_conn⟩ := hpath_conn P₂ hP₂
    have hI_disj : Pairwise fun b₁ b₂ : Bool => Disjoint (I b₁) (I b₂) := by
      intro b₁ b₂ hne
      have hd : Disjoint (P₁.verts.toFinset.image toB) (P₂.verts.toFinset.image toB) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hu1
        obtain ⟨i2, hi2, heq⟩ := Finset.mem_image.mp hu2
        have hEq : i1 = i2 := htoB_inj heq.symm
        exact hdisjP i1 (List.mem_toFinset.mp hi1) (hEq ▸ List.mem_toFinset.mp hi2)
      cases b₁ <;> cases b₂
      · exact (hne rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hne rfl).elim
    obtain ⟨A, hA, hA_disj⟩ := lemma_8_2_b_lift hS.1 hB_range h3
      (I := I)
      (fun b => by cases b <;> [exact hI1_sub; exact hI2_sub])
      (fun b => by cases b <;> [exact hI1_conn; exact hI2_conn])
      hI_disj
    -- Extract paths `Q₁` in `A false` and `Q₂` in `A true` in `S.graph`.
    have hex_Q : ∀ (b : Bool) (P : Path),
        I b = P.verts.toFinset.image toB → P.verts ≠ [] →
        ∃ Q : Path, Q.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧
          (∀ v ∈ Q.verts, v ∈ A b) ∧ Q.first = toB P.first ∧ Q.last = toB P.last := by
      intro b P hIb hPne
      have hfA : toB P.first ∈ A b := by
        have hm : toB P.first ∈ I b := by
          rw [hIb]; exact Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (path_first_mem' hPne), rfl⟩
        exact (Finset.mem_inter.mp ((hA b).2.2.symm ▸ hm)).1
      have hlA : toB P.last ∈ A b := by
        have hm : toB P.last ∈ I b := by
          rw [hIb]; exact Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (path_last_mem' hPne), rfl⟩
        exact (Finset.mem_inter.mp ((hA b).2.2.symm ▸ hm)).1
      obtain ⟨w⟩ := (hA b).2.1.preconnected ⟨toB P.first, hfA⟩ ⟨toB P.last, hlA⟩
      let w' := (w.map (SimpleGraph.Embedding.induce (A b : Set ℕ)).toHom).toPath
      have hf_lt : toB P.first < S.graph.n := Finset.mem_range.mp ((hA b).1 hfA)
      obtain ⟨Q, hQ, hQv, hQf, hQl⟩ := simpleWalk_to_path hS.1 w'.1 w'.2 hf_lt
      refine ⟨Q, hQ, fun v hv => ?_, hQf, hQl⟩
      rw [hQv] at hv
      have hv' := SimpleGraph.Walk.support_toPath_subset_support _ hv
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hv'
      obtain ⟨x, _, rfl⟩ := hv'
      exact x.2
    obtain ⟨Q₁, hQ₁, hQ₁A, hQ₁f, hQ₁l⟩ := hex_Q false P₁ rfl hP₁.1
    obtain ⟨Q₂, hQ₂, hQ₂A, hQ₂f, hQ₂l⟩ := hex_Q true P₂ rfl hP₂.1
    have hsite_toB : ∀ v ∈ ST.sites, toB v ∈ S.sites := fun v hv => by
      rw [List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      rwa [hto_from u (hΩ_sub u hu)]
    have hcross_S : Crosses S.sites (toB P₁.first) (toB P₁.last) (toB P₂.first) (toB P₂.last) := by
      have hf1' := hsite_toB _ hf1; have hl1' := hsite_toB _ hl1
      have hf2' := hsite_toB _ hf2; have hl2' := hsite_toB _ hl2
      have hback : ∀ v ∈ ST.sites, fromB (toB v) = v := fun v hv => by
        have hlt := hST_valid.2.2 v hv
        exact hfrom_to v hlt
      have hcr_m : Crosses (S.sites.map fromB) (fromB (toB P₁.first)) (fromB (toB P₁.last))
          (fromB (toB P₂.first)) (fromB (toB P₂.last)) := by
        rwa [hback _ hf1, hback _ hl1, hback _ hf2, hback _ hl2]
      exact (crosses_map_iff fromB (fun x hx y hy h => hfrom_inj x (hΩ_sub x hx) y (hΩ_sub y hy) h)
        hf1' hl1' hf2' hl2').mp hcr_m
    have hS_cross : S.HasCross :=
      ⟨Q₁, Q₂, hQ₁, hQ₂,
        fun v hv1 hv2 => Finset.disjoint_left.mp (hA_disj (by decide : false ≠ true)) (hQ₁A v hv1) (hQ₂A v hv2),
        by rw [hQ₁f, hQ₁l]; exact fun h => hne1 (htoB_inj h),
        by rw [hQ₂f, hQ₂l]; exact fun h => hne2 (htoB_inj h),
        hQ₁f ▸ hsite_toB _ hf1, hQ₁l ▸ hsite_toB _ hl1,
        hQ₂f ▸ hsite_toB _ hf2, hQ₂l ▸ hsite_toB _ hl2,
        hQ₁f ▸ hQ₁l ▸ hQ₂f ▸ hQ₂l ▸ hcross_S⟩
    exact hnc ((S.hasProperCross_iff_hasCross hS).mpr hS_cross)
  -- Step 4: Apply `twoPaths` (Claim 8.B) to `ST`, relabel back to `B`, and build
  -- `ExteriorDiskDrawing`.
  obtain ⟨M₀, f₀, hM₀v, hM₀χ, happ₀, φ₀, ψ₀, hφ₀_lab, _, hψ₀_inj, hψ₀_ends⟩ :=
    (twoPaths ST hST_valid hST_i4c).mp hST_nc
  let M_rel := M₀.relabel toB
  have hMrel_v : M_rel.IsValid := M₀.relabel_isValid hM₀v htoB_inj
  have hMrel_χ : M_rel.eulerChar = 2 := hM₀χ
  have hsites_back : ST.sites.map toB = S.sites := by
    simp only [ST, List.map_map]
    exact List.map_id'' (fun v => rfl) S.sites |>.symm.trans (by
      refine List.map_congr_left fun v hv => ?_
      exact (hto_from v (hΩ_sub v hv)).symm) |>.symm
  have happ_rel : M_rel.AppearsAround f₀ S.sites := by
    rw [← hsites_back]; exact M₀.relabel_appearsAround happ₀ toB
  have hT_sub : ∀ u v, T.Adj u v → u ∈ B ∧ v ∈ B := fun _ _ h => ⟨h.2.1, h.2.2.1⟩
  have h_emb : ∃ (φ : ∀ v ∈ B, Fin M_rel.F)
      (ψ : ∀ (e : Sym2 ℕ), (∃ u v, e = s(u, v) ∧ T.Adj u v) → Fin M_rel.F),
      (∀ v (hv : v ∈ B), M_rel.lab (φ v hv) = some v) ∧
      (∀ e₁ h₁ e₂ h₂, M_rel.SameEdge (ψ e₁ h₁) (ψ e₂ h₂) → e₁ = e₂) ∧
      (∀ u v (huv : T.Adj u v),
        let z := ψ s(u, v) ⟨u, v, rfl, huv⟩
        (M_rel.lab z = some u ∧ M_rel.lab (M_rel.t0 z) = some v) ∨
        (M_rel.lab z = some v ∧ M_rel.lab (M_rel.t0 z) = some u)) := by
    -- For each undirected edge `e` of `T`, pick the unique `idx : Fin GT.m` realizing `e`.
    have hedge_idx : ∀ (e : Sym2 ℕ), (∃ u v, e = s(u, v) ∧ T.Adj u v) →
        ∃ idx : Fin GT.m,
          s(toB (GT.edge idx).1, toB (GT.edge idx).2) = e := by
      rintro e ⟨u, v, rfl, huv⟩
      have huB := huv.2.1; have hvB := huv.2.2.1
      have hiu := hfrom_lt u huB; have hjv := hfrom_lt v hvB
      have hne_ij : fromB u ≠ fromB v := fun h => huv.1 (hfrom_inj u huB v hvB h)
      have hadj_ij : T.Adj (eB ⟨fromB u, hiu⟩).1 (eB ⟨fromB v, hjv⟩).1 := by
        have h1 : (eB ⟨fromB u, hiu⟩).1 = u := by simpa [toB, hiu] using hto_from u huB
        have h2 : (eB ⟨fromB v, hjv⟩).1 = v := by simpa [toB, hjv] using hto_from v hvB
        rwa [h1, h2]
      by_cases hlt : fromB u < fromB v
      · have hm : (fromB u, fromB v) ∈ edgeList :=
          (hmem_edgeList _).mpr ⟨hiu, hjv, hlt, hadj_ij⟩
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm
        refine ⟨⟨k, hk⟩, ?_⟩
        change s(toB (edgeList[k]'hk).1, toB (edgeList[k]'hk).2) = s(u, v)
        rw [hget, hto_from u huB, hto_from v hvB]
      · have hm : (fromB v, fromB u) ∈ edgeList :=
          (hmem_edgeList _).mpr ⟨hjv, hiu, by omega, hadj_ij.symm⟩
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm
        refine ⟨⟨k, hk⟩, ?_⟩
        change s(toB (edgeList[k]'hk).1, toB (edgeList[k]'hk).2) = s(u, v)
        rw [hget, hto_from v hvB, hto_from u huB, Sym2.eq_swap]
    choose edgeIdx hedgeIdx using hedge_idx
    refine ⟨fun v _ => φ₀ (fromB v), fun e he => ψ₀ (edgeIdx e he), ?_, ?_, ?_⟩
    · intro v hv
      change (M₀.lab (φ₀ (fromB v))).map toB = some v
      rw [hφ₀_lab (fromB v) (hfrom_lt v hv), Option.map_some, hto_from v hv]
    · intro e₁ h₁ e₂ h₂ hse
      have hEq : edgeIdx e₁ h₁ = edgeIdx e₂ h₂ := hψ₀_inj _ _ hse
      rw [← hedgeIdx e₁ h₁, ← hedgeIdx e₂ h₂, hEq]
    · intro u v huv
      let idx := edgeIdx s(u, v) ⟨u, v, rfl, huv⟩
      have hpair := hedgeIdx s(u, v) ⟨u, v, rfl, huv⟩
      have h1_lt : (GT.edge idx).1 < B.card := (hGT_valid _ (List.getElem_mem idx.2)).1
      have h2_lt : (GT.edge idx).2 < B.card := (hGT_valid _ (List.getElem_mem idx.2)).2
      have hlab1 : M_rel.lab (ψ₀ idx) = some (toB (GT.edge idx).1) := by
        change (M₀.lab (ψ₀ idx)).map toB = _
        have := (hM₀v.lab_eq_of_sameVertex (hψ₀_ends idx).1).trans (hφ₀_lab _ h1_lt)
        rw [this, Option.map_some]
      have hlab2 : M_rel.lab (M_rel.t0 (ψ₀ idx)) = some (toB (GT.edge idx).2) := by
        change (M₀.lab (M₀.t0 (ψ₀ idx))).map toB = _
        have := (hM₀v.lab_eq_of_sameVertex (hψ₀_ends idx).2).trans (hφ₀_lab _ h2_lt)
        rw [this, Option.map_some]
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨hlab1.trans (congrArg some ha), hlab2.trans (congrArg some hb)⟩
      · exact Or.inr ⟨hlab1.trans (congrArg some ha), hlab2.trans (congrArg some hb)⟩
  have h4_simple : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B → Disjoint U S.sites.toFinset →
      4 ≤ (simpleNbrs T B U).card := by
    intro U hUne hUB hUΩ
    have hEq : simpleNbrs T B U = torsoNbrs S.graph B U := by
      ext w; simp [simpleNbrs, torsoNbrs, T]
    rw [hEq]; exact h4_torso U hUne hUB hUΩ
  exact embedInDisk_to_exteriorDiskDrawing h4_simple hΩ_len hS.2.1 hΩ_sub hT_sub
    hMrel_v hMrel_χ happ_rel h_emb

/-- **Lemma 8.3 (Supplied linked bag):**
For a valid society `S` with `4 ≤ S.sites.length` and any supplied bag `B ⊇ S.sites.toFinset`
meeting the three-neighbour and linkage conditions (`IsLinkedBag S.graph S.sites.toFinset B 4`),
if `S` has no proper cross then `S` admits an vortex-free disk rendition `R` on exact node set `B`
with separate cells for distinct component-neighbour sets and true adjacencies on `B` (parallel
true copies grouped together). -/
theorem lemma_8_3_supplied {S : Society} (hS : S.IsValid)
    (hΩ_len : 4 ≤ S.sites.length) {B : Finset ℕ}
    (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    (hnc : ¬ S.HasProperCross) :
    ∃ R : Rendition,
      R.IsRendition S ∧ R.IsOrdinary ∧ DiskCellStructure S B R := by
  classical
  obtain ⟨hΩB, hB_range, h3_lt, hlink⟩ := hB
  have h3 : ∀ w < S.graph.n, w ∉ B → (omittedCompNbrs S.graph B w).card ≤ 3 :=
    fun w hw hwn => Nat.lt_succ_iff.mp (h3_lt w hw hwn)
  let T := setTorso S.graph B
  have h4_simple : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B → Disjoint U S.sites.toFinset →
      4 ≤ (simpleNbrs T B U).card := by
    intro U hUne hUB hUΩ
    have hEq : simpleNbrs T B U = torsoNbrs S.graph B U := by
      ext w; simp [simpleNbrs, torsoNbrs, T]
    rw [hEq]; exact lemma_8_2_c hS.1 hΩB hB_range hlink hUne hUB hUΩ
  obtain ⟨D⟩ := torso_exteriorDiskDrawing hS hΩ_len ⟨hΩB, hB_range, h3_lt, hlink⟩ hnc
  -- Construct `groups` (realized component-neighbour sets ++ realized true adjacencies on `B`)
  -- and invoke `claim_8_A_rendition` (`C = none`, `vortex = none`).
  let compSets : List (Finset ℕ) :=
    (((List.range S.graph.n).filter fun w => decide (w ∉ B)).map (omittedCompNbrs S.graph B)).dedup
  have hcomp_nd : compSets.Nodup := List.nodup_dedup _
  have hmem_compSets : ∀ N : Finset ℕ, N ∈ compSets ↔
      ∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N := by
    intro N
    simp only [compSets, List.mem_dedup, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨hw, hwn⟩, rfl⟩; exact ⟨w, hw, hwn, rfl⟩
    · rintro ⟨w, hw, hwn, rfl⟩; exact ⟨w, ⟨hw, hwn⟩, rfl⟩
  let compGroup (N : Finset ℕ) : PieceGroup := {
    ports := N
    verts := N.toList ++ (List.range S.graph.n).filter fun w =>
      decide (w ∉ B ∧ omittedCompNbrs S.graph B w = N)
    edges := (List.range S.graph.m).filter fun j =>
      if h : j < S.graph.m then
        decide (((S.graph.edge ⟨j, h⟩).1 ∉ B ∧ omittedCompNbrs S.graph B (S.graph.edge ⟨j, h⟩).1 = N) ∨
          ((S.graph.edge ⟨j, h⟩).2 ∉ B ∧ omittedCompNbrs S.graph B (S.graph.edge ⟨j, h⟩).2 = N))
      else false
  }
  let truePairs : List (Sym2 ℕ) :=
    (((List.finRange S.graph.m).filter fun j =>
      decide ((S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B)).map
      fun j => s((S.graph.edge j).1, (S.graph.edge j).2)).dedup
  have htrue_nd : truePairs.Nodup := List.nodup_dedup _
  have hmem_truePairs : ∀ e : Sym2 ℕ, e ∈ truePairs ↔
      ∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
        s((S.graph.edge j).1, (S.graph.edge j).2) = e := by
    intro e
    simp only [truePairs, List.mem_dedup, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨j, h1, h2, rfl⟩
    · rintro ⟨j, h1, h2, rfl⟩; exact ⟨j, ⟨h1, h2⟩, rfl⟩
  let trueGroup (e : Sym2 ℕ) : PieceGroup := {
    ports := B.filter fun x => x ∈ e
    verts := (B.filter fun x => x ∈ e).toList
    edges := (List.range S.graph.m).filter fun j =>
      if h : j < S.graph.m then decide (s((S.graph.edge ⟨j, h⟩).1, (S.graph.edge ⟨j, h⟩).2) = e)
      else false
  }
  let groups : List PieceGroup := compSets.map compGroup ++ truePairs.map trueGroup
  have hcomp_ports_spec : ∀ N ∈ compSets,
      (compGroup N).ports.card ≤ 3 ∧ (compGroup N).ports ⊆ B ∧
      ∀ u ∈ (compGroup N).ports, ∀ v ∈ (compGroup N).ports, u ≠ v → T.Adj u v := by
    intro N hN
    obtain ⟨w, hw, hwn, rfl⟩ := (hmem_compSets N).mp hN
    refine ⟨h3 w hw hwn, Finset.filter_subset _ _, fun u hu v hv huv => ?_⟩
    obtain ⟨huB, w₁, hw₁, hr₁, hadj₁⟩ := (mem_omittedCompNbrs_iff ⟨hw, hwn⟩).mp hu
    obtain ⟨hvB, w₂, hw₂, hr₂, hadj₂⟩ := (mem_omittedCompNbrs_iff ⟨hw, hwn⟩).mp hv
    exact ⟨huv, huB, hvB, Or.inr ⟨w₁, hw₁, w₂, hw₂, hr₁.symm.trans hr₂, hadj₁, hadj₂⟩⟩
  have htrue_ports_eq : ∀ e ∈ truePairs, ∀ x, x ∈ (trueGroup e).ports ↔ x ∈ e := by
    intro e he x
    obtain ⟨j, h1, h2, rfl⟩ := (hmem_truePairs e).mp he
    simp only [trueGroup, Finset.mem_filter, Sym2.mem_iff]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨h1, Or.inl rfl⟩
      · exact ⟨h2, Or.inr rfl⟩
  have htrue_ports_spec : ∀ e ∈ truePairs,
      (trueGroup e).ports.card ≤ 2 ∧ (trueGroup e).ports ⊆ B ∧
      ∀ u ∈ (trueGroup e).ports, ∀ v ∈ (trueGroup e).ports, u ≠ v → T.Adj u v := by
    intro e he
    obtain ⟨j, h1, h2, rfl⟩ := (hmem_truePairs e).mp he
    have hsub : (trueGroup s((S.graph.edge j).1, (S.graph.edge j).2)).ports ⊆
        {(S.graph.edge j).1, (S.graph.edge j).2} := by
      intro x hx
      have hx' := (htrue_ports_eq _ he x).mp hx
      simp only [Sym2.mem_iff] at hx'
      simp [hx']
    refine ⟨le_trans (Finset.card_le_card hsub) Finset.card_le_two, Finset.filter_subset _ _,
      fun u hu v hv huv => ?_⟩
    have hu' := (htrue_ports_eq _ he u).mp hu
    have hv' := (htrue_ports_eq _ he v).mp hv
    simp only [Sym2.mem_iff] at hu' hv'
    refine ⟨huv, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1, Or.inl ⟨huv, S.graph.edge j, List.getElem_mem j.2, ?_⟩⟩
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact (huv rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (huv rfl).elim
  -- Helper for `omittedCompNbrs` invariance across an edge with both endpoints outside `B`.
  have homit_edge_eq : ∀ {j : Fin S.graph.m},
      (S.graph.edge j).1 ∉ B → (S.graph.edge j).2 ∉ B →
      omittedCompNbrs S.graph B (S.graph.edge j).1 = omittedCompNbrs S.graph B (S.graph.edge j).2 := by
    intro j h1 h2
    by_cases heq : (S.graph.edge j).1 = (S.graph.edge j).2
    · rw [heq]
    · have hadj : S.graph.adj.Adj (S.graph.edge j).1 (S.graph.edge j).2 :=
        ⟨heq, S.graph.edge j, List.getElem_mem j.2, Or.inl ⟨rfl, rfl⟩⟩
      exact omittedCompNbrs_eq_of_reachable
        (hw₁ := ⟨(hS.1 _ (List.getElem_mem j.2)).1, h1⟩)
        (hw₂ := ⟨(hS.1 _ (List.getElem_mem j.2)).2, h2⟩)
        (SimpleGraph.Adj.reachable hadj)
  have hgrp_ports : ∀ g ∈ groups, g.ports.card ≤ 3 ∧ g.ports ⊆ B ∧
      ∀ u ∈ g.ports, ∀ v ∈ g.ports, u ≠ v → T.Adj u v := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨N, hN, rfl⟩ := List.mem_map.mp h
      exact hcomp_ports_spec N hN
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      obtain ⟨h2, hsub, hadj⟩ := htrue_ports_spec e he
      exact ⟨by omega, hsub, hadj⟩
  have hgrp_tri_nodup : ∀ i j : Fin groups.length, i ≠ j →
      groups[i].ports.card = 3 → groups[i].ports ≠ groups[j].ports := by
    intro i j hij hcard3 heq
    have hlen_c : (compSets.map compGroup).length = compSets.length := List.length_map _
    have hi_lt : i.1 < compSets.length := by
      by_contra hge
      have hi_mem : groups[i] ∈ truePairs.map trueGroup := by
        have hget : groups[i] = (truePairs.map trueGroup)[i.1 - compSets.length]'(by
          have := i.2; simp only [groups, List.length_append, List.length_map] at this ⊢; omega) := by
          simp only [groups, Fin.getElem_fin]
          rw [List.getElem_append_right (by simp; omega)]; congr 1; simp
        rw [hget]; exact List.getElem_mem _
      obtain ⟨e, he, hge'⟩ := List.mem_map.mp hi_mem
      have hle2 := (htrue_ports_spec e he).1
      rw [hge'] at hle2; omega
    have hj_lt : j.1 < compSets.length := by
      by_contra hge
      have hj_mem : groups[j] ∈ truePairs.map trueGroup := by
        have hget : groups[j] = (truePairs.map trueGroup)[j.1 - compSets.length]'(by
          have hj2 : j.1 < compSets.length + truePairs.length := by simpa [groups] using j.2
          simp; omega) := by
          simp only [groups, Fin.getElem_fin]
          rw [List.getElem_append_right (by simp; omega)]; congr 1; simp
        rw [hget]; exact List.getElem_mem _
      obtain ⟨e, he, hge'⟩ := List.mem_map.mp hj_mem
      have hle2 := (htrue_ports_spec e he).1
      rw [hge', ← heq] at hle2; omega
    have hgi : groups[i].ports = compSets[i.1]'hi_lt := by
      simp only [groups, Fin.getElem_fin]
      rw [List.getElem_append_left (by simp; exact hi_lt)]; simp [compGroup]
    have hgj : groups[j].ports = compSets[j.1]'hj_lt := by
      simp only [groups, Fin.getElem_fin]
      rw [List.getElem_append_left (by simp; exact hj_lt)]; simp [compGroup]
    rw [hgi, hgj] at heq
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hcomp_nd).mp heq))
  have hgrp_cell : ∀ g ∈ groups,
      (∀ v ∈ g.ports, v ∈ g.verts) ∧ (∀ v ∈ g.verts, v < S.graph.n) ∧
      (∀ j ∈ g.edges, ∃ h : j < S.graph.m,
        (S.graph.edge ⟨j, h⟩).1 ∈ g.verts ∧ (S.graph.edge ⟨j, h⟩).2 ∈ g.verts) ∧
      (∀ v ∈ g.verts, v ∈ B → v ∈ g.ports) := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨N, hN, rfl⟩ := List.mem_map.mp h
      have hNB : N ⊆ B := (hcomp_ports_spec N hN).2.1
      refine ⟨fun v hv => List.mem_append_left _ (Finset.mem_toList.mpr hv), fun v hv => ?_,
        fun j hj => ?_, fun v hv hvB => ?_⟩
      · rcases List.mem_append.mp hv with hv1 | hv2
        · exact Finset.mem_range.mp (hB_range (hNB (Finset.mem_toList.mp hv1)))
        · simp only [List.mem_filter, List.mem_range] at hv2; exact hv2.1
      · simp only [compGroup, List.mem_filter, List.mem_range] at hj
        obtain ⟨hjm, hcond⟩ := hj
        simp only [hjm, ↓reduceDIte, decide_eq_true_eq] at hcond
        refine ⟨hjm, ?_, ?_⟩
        · by_cases h1B : (S.graph.edge ⟨j, hjm⟩).1 ∈ B
          · rcases hcond with ⟨h1n, _⟩ | ⟨h2n, h2N⟩
            · exact (h1n h1B).elim
            · have hne : (S.graph.edge ⟨j, hjm⟩).2 ≠ (S.graph.edge ⟨j, hjm⟩).1 :=
                fun heq => h2n (heq ▸ h1B)
              have hadj : S.graph.adj.Adj (S.graph.edge ⟨j, hjm⟩).2 (S.graph.edge ⟨j, hjm⟩).1 :=
                ⟨hne, S.graph.edge ⟨j, hjm⟩, List.getElem_mem hjm, Or.inr ⟨rfl, rfl⟩⟩
              have hmN : (S.graph.edge ⟨j, hjm⟩).1 ∈ N := by
                rw [← h2N]
                exact (mem_omittedCompNbrs_iff ⟨(hS.1 _ (List.getElem_mem hjm)).2, h2n⟩).mpr
                  ⟨h1B, _, ⟨(hS.1 _ (List.getElem_mem hjm)).2, h2n⟩, SimpleGraph.Reachable.refl _, hadj⟩
              exact List.mem_append_left _ (Finset.mem_toList.mpr hmN)
          · have h1N : omittedCompNbrs S.graph B (S.graph.edge ⟨j, hjm⟩).1 = N := by
              rcases hcond with ⟨_, h⟩ | ⟨h2n, h2N⟩
              · exact h
              · exact (homit_edge_eq h1B h2n).trans h2N
            exact List.mem_append_right _ (List.mem_filter.mpr
              ⟨List.mem_range.mpr (hS.1 _ (List.getElem_mem hjm)).1, decide_eq_true ⟨h1B, h1N⟩⟩)
        · by_cases h2B : (S.graph.edge ⟨j, hjm⟩).2 ∈ B
          · rcases hcond with ⟨h1n, h1N⟩ | ⟨h2n, _⟩
            · have hne : (S.graph.edge ⟨j, hjm⟩).1 ≠ (S.graph.edge ⟨j, hjm⟩).2 :=
                fun heq => h1n (heq ▸ h2B)
              have hadj : S.graph.adj.Adj (S.graph.edge ⟨j, hjm⟩).1 (S.graph.edge ⟨j, hjm⟩).2 :=
                ⟨hne, S.graph.edge ⟨j, hjm⟩, List.getElem_mem hjm, Or.inl ⟨rfl, rfl⟩⟩
              have hmN : (S.graph.edge ⟨j, hjm⟩).2 ∈ N := by
                rw [← h1N]
                exact (mem_omittedCompNbrs_iff ⟨(hS.1 _ (List.getElem_mem hjm)).1, h1n⟩).mpr
                  ⟨h2B, _, ⟨(hS.1 _ (List.getElem_mem hjm)).1, h1n⟩, SimpleGraph.Reachable.refl _, hadj⟩
              exact List.mem_append_left _ (Finset.mem_toList.mpr hmN)
            · exact (h2n h2B).elim
          · have h2N : omittedCompNbrs S.graph B (S.graph.edge ⟨j, hjm⟩).2 = N := by
              rcases hcond with ⟨h1n, h1N⟩ | ⟨_, h⟩
              · exact (homit_edge_eq h1n h2B).symm.trans h1N
              · exact h
            exact List.mem_append_right _ (List.mem_filter.mpr
              ⟨List.mem_range.mpr (hS.1 _ (List.getElem_mem hjm)).2, decide_eq_true ⟨h2B, h2N⟩⟩)
      · rcases List.mem_append.mp hv with hv1 | hv2
        · exact Finset.mem_toList.mp hv1
        · simp only [List.mem_filter, decide_eq_true_eq] at hv2; exact (hv2.2.1 hvB).elim
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      refine ⟨fun v hv => Finset.mem_toList.mpr hv,
        fun v hv => Finset.mem_range.mp (hB_range (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1),
        fun j hj => ?_, fun v hv _ => Finset.mem_toList.mp hv⟩
      simp only [trueGroup, List.mem_filter, List.mem_range] at hj
      obtain ⟨hjm, hcond⟩ := hj
      simp only [hjm, ↓reduceDIte, decide_eq_true_eq] at hcond
      refine ⟨hjm, ?_, ?_⟩
      · exact Finset.mem_toList.mpr ((htrue_ports_eq e he _).mpr (by rw [← hcond]; simp))
      · exact Finset.mem_toList.mpr ((htrue_ports_eq e he _).mpr (by rw [← hcond]; simp))
  have hpart_edges : ∀ j < S.graph.m,
      (∃ i : Fin groups.length, j ∈ groups[i].edges ∧
        (∀ i' : Fin groups.length, j ∈ groups[i'].edges → i' = i) ∧
        (∀ cV cE, (none : Option (List ℕ × List ℕ)) = some (cV, cE) → j ∉ cE)) ∨
      (∃ cV cE, (none : Option (List ℕ × List ℕ)) = some (cV, cE) ∧ j ∈ cE ∧
        ∀ i : Fin groups.length, j ∉ groups[i].edges) := by
    intro j hjm
    left
    have huniq_idx : ∀ (i : Fin groups.length),
        (∀ hlt : i.1 < compSets.length,
          groups[i] = compGroup (compSets[i.1]'hlt)) ∧
        (compSets.length ≤ i.1 →
          ∃ h : i.1 - compSets.length < truePairs.length,
            groups[i] = trueGroup (truePairs[i.1 - compSets.length]'h)) := by
      intro i
      refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · simp only [groups, Fin.getElem_fin]
        rw [List.getElem_append_left (by simp; exact hlt)]; simp
      · have hsub : i.1 - compSets.length < truePairs.length := by
          have hi2 : i.1 < compSets.length + truePairs.length := by simpa [groups] using i.2
          omega
        refine ⟨hsub, ?_⟩
        simp only [groups, Fin.getElem_fin]
        rw [List.getElem_append_right (by simp; exact hge)]; simp
    by_cases hB12 : (S.graph.edge ⟨j, hjm⟩).1 ∈ B ∧ (S.graph.edge ⟨j, hjm⟩).2 ∈ B
    · -- True edge on `B`: belongs uniquely to `trueGroup s(u, v)`.
      let e := s((S.graph.edge ⟨j, hjm⟩).1, (S.graph.edge ⟨j, hjm⟩).2)
      have he : e ∈ truePairs := (hmem_truePairs e).mpr ⟨⟨j, hjm⟩, hB12.1, hB12.2, rfl⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp he
      let idx : Fin groups.length :=
        ⟨compSets.length + k, by simp [groups]; omega⟩
      have hg_idx : groups[idx] = trueGroup e := by
        obtain ⟨hsub, hg⟩ := (huniq_idx idx).2 (by simp [idx])
        rw [hg]; congr 1
        have : idx.1 - compSets.length = k := by simp [idx]
        simp only [this, hget]
      refine ⟨idx, ?_, fun i' hi' => ?_, fun _ _ h => by cases h⟩
      · rw [hg_idx]; simp [trueGroup, hjm, e]
      · by_cases hi'_lt : i'.1 < compSets.length
        · rw [(huniq_idx i').1 hi'_lt] at hi'
          simp only [compGroup, List.mem_filter, List.mem_range, hjm, ↓reduceDIte,
            decide_eq_true_eq] at hi'
          rcases hi'.2 with ⟨h1n, _⟩ | ⟨h2n, _⟩
          · exact (h1n hB12.1).elim
          · exact (h2n hB12.2).elim
        · obtain ⟨hsub, hg'⟩ := (huniq_idx i').2 (by omega)
          rw [hg'] at hi'
          simp only [trueGroup, List.mem_filter, List.mem_range, hjm, ↓reduceDIte,
            decide_eq_true_eq] at hi'
          have hEq : truePairs[i'.1 - compSets.length]'hsub = truePairs[k]'hk :=
            hi'.2.symm.trans hget.symm
          have hkEq := (List.Nodup.getElem_inj_iff htrue_nd).mp hEq
          exact Fin.ext (by simp [idx]; omega)
    · -- Edge with at least one endpoint outside `B`: belongs uniquely to `compGroup N`.
      have hne_out : ((S.graph.edge ⟨j, hjm⟩).1 ∉ B) ∨ ((S.graph.edge ⟨j, hjm⟩).2 ∉ B) := by
        by_contra h; push Not at h; exact hB12 h
      have hex_N : ∃ N ∈ compSets,
          (((S.graph.edge ⟨j, hjm⟩).1 ∉ B ∧ omittedCompNbrs S.graph B (S.graph.edge ⟨j, hjm⟩).1 = N) ∨
           ((S.graph.edge ⟨j, hjm⟩).2 ∉ B ∧ omittedCompNbrs S.graph B (S.graph.edge ⟨j, hjm⟩).2 = N)) ∧
          ∀ N', (((S.graph.edge ⟨j, hjm⟩).1 ∉ B ∧ omittedCompNbrs S.graph B (S.graph.edge ⟨j, hjm⟩).1 = N') ∨
                 ((S.graph.edge ⟨j, hjm⟩).2 ∉ B ∧ omittedCompNbrs S.graph B (S.graph.edge ⟨j, hjm⟩).2 = N')) →
            N' = N := by
        rcases hne_out with h1n | h2n
        · refine ⟨omittedCompNbrs S.graph B (S.graph.edge ⟨j, hjm⟩).1,
            (hmem_compSets _).mpr ⟨_, (hS.1 _ (List.getElem_mem hjm)).1, h1n, rfl⟩, Or.inl ⟨h1n, rfl⟩, fun N' hN' => ?_⟩
          rcases hN' with ⟨_, h⟩ | ⟨h2n, h⟩
          · exact h.symm
          · exact h.symm.trans (homit_edge_eq h1n h2n).symm
        · refine ⟨omittedCompNbrs S.graph B (S.graph.edge ⟨j, hjm⟩).2,
            (hmem_compSets _).mpr ⟨_, (hS.1 _ (List.getElem_mem hjm)).2, h2n, rfl⟩, Or.inr ⟨h2n, rfl⟩, fun N' hN' => ?_⟩
          rcases hN' with ⟨h1n, h⟩ | ⟨_, h⟩
          · exact h.symm.trans (homit_edge_eq h1n h2n)
          · exact h.symm
      obtain ⟨N, hN, hcondN, huniqN⟩ := hex_N
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hN
      let idx : Fin groups.length := ⟨k, by simp [groups]; omega⟩
      have hg_idx : groups[idx] = compGroup N := by
        rw [(huniq_idx idx).1 hk]; simp [idx, hget]
      refine ⟨idx, ?_, fun i' hi' => ?_, fun _ _ h => by cases h⟩
      · rw [hg_idx]
        simp only [compGroup, List.mem_filter, List.mem_range, hjm, ↓reduceDIte, decide_eq_true_eq]
        exact ⟨trivial, hcondN⟩
      · by_cases hi'_lt : i'.1 < compSets.length
        · rw [(huniq_idx i').1 hi'_lt] at hi'
          simp only [compGroup, List.mem_filter, List.mem_range, hjm, ↓reduceDIte,
            decide_eq_true_eq] at hi'
          have hEq : compSets[i'.1]'hi'_lt = compSets[k]'hk := (huniqN _ hi'.2).trans hget.symm
          exact Fin.ext ((List.Nodup.getElem_inj_iff hcomp_nd).mp hEq)
        · obtain ⟨hsub, hg'⟩ := (huniq_idx i').2 (by omega)
          rw [hg'] at hi'
          simp only [trueGroup, List.mem_filter, List.mem_range, hjm, ↓reduceDIte,
            decide_eq_true_eq] at hi'
          have he_mem : truePairs[i'.1 - compSets.length]'hsub ∈ truePairs := List.getElem_mem hsub
          have h1m : (S.graph.edge ⟨j, hjm⟩).1 ∈ truePairs[i'.1 - compSets.length]'hsub := by
            rw [← hi'.2]; exact Sym2.mem_mk_left _ _
          have h2m : (S.graph.edge ⟨j, hjm⟩).2 ∈ truePairs[i'.1 - compSets.length]'hsub := by
            rw [← hi'.2]; exact Sym2.mem_mk_right _ _
          have h1B := (Finset.mem_filter.mp ((htrue_ports_eq _ he_mem _).mpr h1m)).1
          have h2B := (Finset.mem_filter.mp ((htrue_ports_eq _ he_mem _).mpr h2m)).1
          exact (hB12 ⟨h1B, h2B⟩).elim
  have hpart_verts : ∀ v < S.graph.n,
      v ∈ B ∨ (∃ g ∈ groups, v ∈ g.verts) ∨
      (∃ cV cE, (none : Option (List ℕ × List ℕ)) = some (cV, cE) ∧ v ∈ cV) := by
    intro v hv
    by_cases hvB : v ∈ B
    · exact Or.inl hvB
    · right; left
      let N := omittedCompNbrs S.graph B v
      have hN : N ∈ compSets := (hmem_compSets N).mpr ⟨v, hv, hvB, rfl⟩
      refine ⟨compGroup N, List.mem_append_left _ (List.mem_map_of_mem hN), ?_⟩
      exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨List.mem_range.mpr hv, decide_eq_true ⟨hvB, rfl⟩⟩)
  have hdisj_gg : ∀ i j : Fin groups.length, i ≠ j →
      ∀ v ∈ groups[i].verts, v ∈ groups[j].verts → v ∈ B := by
    intro i j hij v hvi hvj
    by_contra hvnB
    have hcomp_of_notB : ∀ k : Fin groups.length, v ∈ groups[k].verts →
        ∃ hk : k.1 < compSets.length, omittedCompNbrs S.graph B v = compSets[k.1]'hk := by
      intro k hvk
      by_cases hk : k.1 < compSets.length
      · have hgk : groups[k] = compGroup (compSets[k.1]'hk) := by
          simp only [groups, Fin.getElem_fin]
          rw [List.getElem_append_left (by simp; exact hk)]; simp
        rw [hgk] at hvk
        rcases List.mem_append.mp hvk with h1 | h2
        · have hsub := (hcomp_ports_spec _ (List.getElem_mem hk)).2.1
          exact (hvnB (hsub (Finset.mem_toList.mp h1))).elim
        · simp only [List.mem_filter, decide_eq_true_eq] at h2
          exact ⟨hk, h2.2.2⟩
      · have hsub : k.1 - compSets.length < truePairs.length := by
          have := k.2; simp only [groups, List.length_append, List.length_map] at this; omega
        have hgk : groups[k] = trueGroup (truePairs[k.1 - compSets.length]'hsub) := by
          simp only [groups, Fin.getElem_fin]
          rw [List.getElem_append_right (by simp; omega)]; simp
        rw [hgk] at hvk
        exact (hvnB (Finset.mem_filter.mp (Finset.mem_toList.mp hvk)).1).elim
    obtain ⟨hi, hNi⟩ := hcomp_of_notB i hvi
    obtain ⟨hj, hNj⟩ := hcomp_of_notB j hvj
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hcomp_nd).mp (hNi.symm.trans hNj)))
  obtain ⟨R, hR_rend, hR_nodes, hR_len, hR_cells, hR_ord, _⟩ :=
    claim_8_A_rendition hS D h4_simple (fun v hv => Finset.mem_range.mp (hB_range hv))
      groups hgrp_ports hgrp_tri_nodup hgrp_cell none (fun _ => rfl) (fun _ h => by cases h)
      hpart_edges hpart_verts hdisj_gg (fun _ _ h => by cases h)
  have hRlen_eq : R.cells.length = groups.length := by simpa using hR_len
  -- Helper: match `R.cells[i]` with `compGroup` / `trueGroup` for `i : Fin R.cells.length`.
  have hcell_comp : ∀ (k : ℕ) (hk : k < compSets.length),
      let i : Fin R.cells.length := ⟨k, by rw [hRlen_eq]; simp [groups]; omega⟩
      IsCompGroupCell S B (compSets[k]'hk) R.cells[i] := by
    intro k hk i
    have hk_g : k < groups.length := by simp [groups]; omega
    obtain ⟨h1, hports, _, hverts, hedges⟩ := hR_cells ⟨k, hk_g⟩
    have hgk : groups[(⟨k, hk_g⟩ : Fin groups.length)] = compGroup (compSets[k]'hk) := by
      simp only [groups, Fin.getElem_fin]; rw [List.getElem_append_left (by simp; exact hk)]; simp
    refine ⟨by simpa [i, hgk, compGroup] using hports, fun v => ?_, fun j => ?_⟩
    · change v ∈ (R.cells[k]'h1).verts ↔ _
      rw [hverts, hgk]
      simp only [compGroup, List.mem_append, Finset.mem_toList, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
    · change j ∈ (R.cells[k]'h1).edges ↔ _
      rw [hedges, hgk]
      simp only [compGroup, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨hjm, hcond⟩; simp only [hjm, ↓reduceDIte, decide_eq_true_eq] at hcond; exact ⟨hjm, hcond⟩
      · rintro ⟨hjm, hcond⟩; exact ⟨hjm, by simp only [hjm, ↓reduceDIte, decide_eq_true_eq]; exact hcond⟩
  have hcell_true : ∀ (k : ℕ) (hk : k < truePairs.length),
      let i : Fin R.cells.length := ⟨compSets.length + k, by rw [hRlen_eq]; simp [groups]; omega⟩
      IsTrueAdjCell S (truePairs[k]'hk) R.cells[i] := by
    intro k hk i
    have hk_g : compSets.length + k < groups.length := by simp [groups]; omega
    obtain ⟨h1, hports, _, hverts, hedges⟩ := hR_cells ⟨compSets.length + k, hk_g⟩
    have hgk : groups[(⟨compSets.length + k, hk_g⟩ : Fin groups.length)] = trueGroup (truePairs[k]'hk) := by
      simp only [groups, Fin.getElem_fin]; rw [List.getElem_append_right (by simp)]; simp
    have he_mem : truePairs[k]'hk ∈ truePairs := List.getElem_mem hk
    refine ⟨fun x => ?_, fun x => ?_, fun j => ?_⟩
    · change x ∈ (R.cells[compSets.length + k]'h1).ports ↔ _
      rw [← List.mem_toFinset, hports, hgk]
      exact htrue_ports_eq _ he_mem x
    · change x ∈ (R.cells[compSets.length + k]'h1).verts ↔ _
      rw [hverts, hgk]
      exact Finset.mem_toList.trans (htrue_ports_eq _ he_mem x)
    · change j ∈ (R.cells[compSets.length + k]'h1).edges ↔ _
      rw [hedges, hgk]
      simp only [trueGroup, List.mem_filter, List.mem_range]
      constructor
      · rintro ⟨hjm, hcond⟩; simp only [hjm, ↓reduceDIte, decide_eq_true_eq] at hcond; exact ⟨hjm, hcond⟩
      · rintro ⟨hjm, hcond⟩; exact ⟨hjm, by simp only [hjm, ↓reduceDIte, decide_eq_true_eq]; exact hcond⟩
  refine ⟨R, hR_rend, hR_ord rfl, hR_nodes, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
    by_cases hlt : idx < compSets.length
    · left
      exact ⟨compSets[idx]'hlt, (hmem_compSets _).mp (List.getElem_mem hlt), hcell_comp idx hlt⟩
    · right
      have hsub : idx - compSets.length < truePairs.length := by
        have hidx' : idx < groups.length := hRlen_eq ▸ hidx
        simp only [groups, List.length_append, List.length_map] at hidx'; omega
      have hEq : compSets.length + (idx - compSets.length) = idx := by omega
      have hc' := hcell_true (idx - compSets.length) hsub
      refine ⟨truePairs[idx - compSets.length]'hsub, (hmem_truePairs _).mp (List.getElem_mem hsub), ?_⟩
      simpa [hEq] using hc'
  · intro N hN_ex
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ((hmem_compSets N).mpr hN_ex)
    let i₀ : Fin R.cells.length := ⟨k, by rw [hRlen_eq]; simp [groups]; omega⟩
    refine ⟨i₀, hget ▸ hcell_comp k hk, fun i hi => ?_⟩
    by_cases hi_lt : i.1 < compSets.length
    · have hci := hcell_comp i.1 hi_lt
      have hEqN : compSets[i.1]'hi_lt = N := hci.1.symm.trans hi.1
      have hEqk := (List.Nodup.getElem_inj_iff hcomp_nd).mp (hEqN.trans hget.symm)
      exact Fin.ext hEqk
    · exfalso
      have hsub : i.1 - compSets.length < truePairs.length := by
        have hi2 : i.1 < groups.length := hRlen_eq ▸ i.2
        simp only [groups, List.length_append, List.length_map] at hi2; omega
      have hEq : compSets.length + (i.1 - compSets.length) = i.1 := by omega
      have hti : IsTrueAdjCell S (truePairs[i.1 - compSets.length]'hsub) R.cells[i] := by
        simpa [hEq] using hcell_true (i.1 - compSets.length) hsub
      obtain ⟨w, hw, hwn, hwN⟩ := hN_ex
      have hw_in : w ∈ R.cells[i].verts := (hi.2.1 w).mpr (Or.inr ⟨hw, hwn, hwN⟩)
      have hw_e : w ∈ truePairs[i.1 - compSets.length]'hsub := (hti.2.1 w).mp hw_in
      have hw_B := (Finset.mem_filter.mp ((htrue_ports_eq _ (List.getElem_mem hsub) w).mpr hw_e)).1
      exact hwn hw_B
  · intro e he_ex
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ((hmem_truePairs e).mpr he_ex)
    let i₀ : Fin R.cells.length := ⟨compSets.length + k, by rw [hRlen_eq]; simp [groups]; omega⟩
    refine ⟨i₀, hget ▸ hcell_true k hk, fun i hi => ?_⟩
    by_cases hi_lt : i.1 < compSets.length
    · exfalso
      have hci := hcell_comp i.1 hi_lt
      obtain ⟨w, hw, hwn, hwN⟩ := (hmem_compSets _).mp (List.getElem_mem hi_lt)
      have hw_in : w ∈ R.cells[i].verts := (hci.2.1 w).mpr (Or.inr ⟨hw, hwn, hwN⟩)
      have hw_e : w ∈ e := (hi.2.1 w).mp hw_in
      have hw_B := (Finset.mem_filter.mp ((htrue_ports_eq e ((hmem_truePairs e).mpr he_ex) w).mpr hw_e)).1
      exact hwn hw_B
    · have hsub : i.1 - compSets.length < truePairs.length := by
        have hi2 : i.1 < groups.length := hRlen_eq ▸ i.2
        simp only [groups, List.length_append, List.length_map] at hi2; omega
      have hEq : compSets.length + (i.1 - compSets.length) = i.1 := by omega
      have hti : IsTrueAdjCell S (truePairs[i.1 - compSets.length]'hsub) R.cells[i] := by
        simpa [hEq] using hcell_true (i.1 - compSets.length) hsub
      obtain ⟨j, _, _, hj_eq⟩ := he_ex
      have hj_in : j.1 ∈ R.cells[i].edges := (hi.2.2 j.1).mpr ⟨j.2, hj_eq⟩
      obtain ⟨_, hj_eq'⟩ := (hti.2.2 j.1).mp hj_in
      have heEq : truePairs[i.1 - compSets.length]'hsub = truePairs[k]'hk :=
        hj_eq'.symm.trans (hj_eq.trans hget.symm)
      have hkEq := (List.Nodup.getElem_inj_iff htrue_nd).mp heEq
      exact Fin.ext (by simp [i₀]; omega)

/-! ## Section 4: Main statements of Lemma 8.3 -/

/-- **Lemma 8.3 (Bag guarantees and rendition construction):**
For every valid society `S`, there exists `B ⊇ S.sites.toFinset` such that:
1. `IsLinkedBag S.graph S.sites.toFinset B 4` (every component off `B` has at most three
   neighbours in `B`, and any at most four society vertices of `B` link disjointly to `Ω`, allowing
   trivial paths);
2. every nonempty subset `U ⊆ B \ Ω` has at least four neighbours in the torso on `B`;
3. if `¬ S.HasProperCross`, then `S` admits an vortex-free disk rendition `R` on exact node set `B`
   (with `B = Ω` and a single cell when `|Ω| ≤ 3`, and `DiskCellStructure S B R` when `|Ω| ≥ 4`). -/
theorem lemma_8_3_guarantees {S : Society} (hS : S.IsValid) :
    ∃ B : Finset ℕ,
      IsLinkedBag S.graph S.sites.toFinset B 4 ∧
      (∀ U : Finset ℕ, U.Nonempty → U ⊆ B → Disjoint U S.sites.toFinset →
        4 ≤ (torsoNbrs S.graph B U).card) ∧
      (¬ S.HasProperCross →
        ∃ R : Rendition,
          R.IsRendition S ∧ R.IsOrdinary ∧
          (∀ v, R.map.IsNode v ↔ v ∈ B) ∧
          (S.sites.length ≤ 3 → B = S.sites.toFinset ∧ R.cells.length = 1) ∧
          (4 ≤ S.sites.length → DiskCellStructure S B R)) := by
  by_cases hle : S.sites.length ≤ 3
  · obtain ⟨hlinked, h4, R, hR, hord, hnodes, hlen⟩ := singleCellRendition_of_length_le_three hS hle
    exact ⟨S.sites.toFinset, hlinked, h4, fun _ =>
      ⟨R, hR, hord, hnodes, fun _ => ⟨rfl, hlen⟩, fun h4' => by omega⟩⟩
  · have hΩ_sub : S.sites.toFinset ⊆ Finset.range S.graph.n := fun v hv =>
      Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))
    obtain ⟨B, hB⟩ := lemma_8_2_a hS.1 hΩ_sub (k := 4) (by decide)
    have h4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B → Disjoint U S.sites.toFinset →
        4 ≤ (torsoNbrs S.graph B U).card :=
      fun U hUne hUB hUΩ => lemma_8_2_c hS.1 hB.1 hB.2.1 hB.2.2.2 hUne hUB hUΩ
    refine ⟨B, hB, h4, fun hnc => ?_⟩
    obtain ⟨R, hR, hord, hstruct⟩ := lemma_8_3_supplied hS (by omega) hB hnc
    exact ⟨R, hR, hord, hstruct.1, fun hle' => by omega, fun _ => hstruct⟩

/-- **Lemma 8.3 (Equivalence):**
A valid society has an vortex-free disk rendition if and only if it has no proper cross. -/
theorem lemma_8_3_iff {S : Society} (hS : S.IsValid) :
    S.HasOrdinaryRendition ↔ ¬ S.HasProperCross := by
  constructor
  · rintro ⟨R, hR, hord⟩
    exact hord.not_hasProperCross hR
  · intro hnc
    obtain ⟨_, _, _, hrend⟩ := lemma_8_3_guarantees hS
    obtain ⟨R, hR, hord, _⟩ := hrend hnc
    exact ⟨R, hR, hord⟩

end

end MinorDecomp

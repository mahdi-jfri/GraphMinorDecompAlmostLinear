module

public import MinorDecomp.Nest.Lemma107LetterHandleCells
public import MinorDecomp.Nest.Lemma107LetterHandleSphereParts
public import MinorDecomp.Nest.Lemma107LetterCrossSphere
public import MinorDecomp.Nest.Lemma107LetterCrossFlags
public import MinorDecomp.Nest.Lemma107LetterCrossData
import all MinorDecomp.Nest.Lemma107LetterOfChords
import all MinorDecomp.Nest.Lemma107LetterRingCells
import MinorDecomp.Wram.FastArithHook

/-!
# The traced sphere of a handle band, from its three parts

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) reads the level
cycles of a handle band in the child sphere glued from its eight pieces. Here we prove
`LetterHandleSphereStatement` from the three parts stated in
`Nest/Lemma107LetterHandleSphereParts.lean` (`letterHandleSphere_of`), as for a crosscap
(`letterCrossSphere`).

The cells and their conditions come from `Nest/Lemma107LetterHandleCells.lean`. A level cycle
runs in the cells by `LetterHandleCovStatement`. Its trace comes from `letterTraceCycle`, through
the four restriction points of its first paths. The sides of the traces are
`LetterHandleSidesStatement`. What is left are the opening nodes and the order of the gap radial
paths on the top trace:

* the opening nodes are distinct, since they are labels of the octagon prism
  (`openPorts_nodup`);
* they miss the level cycles (`openPorts_off`). On `Ω_g` a level cycle meets only labels inside
  the seams (`LetterHandleSegStatement`), and the opening nodes on `Ω_g` are corners or nodes of
  the gaps. The other opening nodes are on the sides of the rectangles, which lie on the full
  paths `1` and `8n - 2` and inside `C_g`. The path middles of a level cycle lie on other full
  paths, and its arcs lie outside `C_g`;
* the contacts of the gap radial paths with the top level cycle lie on its last arc in gap order
  (`gap_sublist`).
-/

namespace MinorDecomp

@[expose] public section

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-! ## The parts of a level cycle -/

/-- The middle of path `k` of family `φ` at level `i`, as in the level cycles. -/
abbrev railMid (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) : Path :=
  letterHMid (fun φ k => radX₀ φ (su.ext.sel φ k)) (fun φ k => radY₀ φ (su.ext.sel φ k))
    (fun φ k => su.ext.rc.emb.pushPath ((su.ext.st φ).rails k))
    (fun φ k => su.ext.bX0 φ (su.ext.sel φ k)) (fun φ k => su.ext.bY0 φ (su.ext.sel φ k))
    (su.cyc.ax i) (su.cyc.ay i) φ k

/-- The two paths of a level are inner paths: path `2 + i` and path `8n - 3 - i`, with
`i ≤ 3n + 2` and `10 ≤ n`. -/
theorem level_inner (i : Fin (3 * n + 3)) {k : Fin (8 * n)}
    (hk : k ∈ [letterRailA hn i, letterRailB hn i]) : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3 := by
  have := i.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> simp only [letterRailA, letterRailB] <;> wr_omega

/-- A vertex of a path middle of a level is on the level cycle (`hD_verts`). -/
theorem mid_D (i : Fin (3 * n + 3)) (φ : Fin 2) {k : Fin (8 * n)}
    (hk : k ∈ [letterRailA hn i, letterRailB hn i]) {v : ℕ} (hv : v ∈ (su.railMid i φ k).verts) :
    v ∈ (su.cyc.D i).verts :=
  (su.cyc.hD_verts i v).mpr (Or.inl ⟨φ, k, hk, hv⟩)

/-- The restriction point of `radX` of a path of level `i` is on the level cycle. -/
theorem cX_D (i : Fin (3 * n + 3)) (φ : Fin 2) {k : Fin (8 * n)}
    (hk : k ∈ [letterRailA hn i, letterRailB hn i]) : su.cX φ k ∈ (su.cyc.D i).verts :=
  su.mid_D i φ hk ((su.cyc.hmid_verts i φ k _).mpr (Or.inl
    ((Path.mem_subpath_verts_iff (su.cyc.hax i φ k).le (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) _).mpr
      ⟨_, (su.cyc.hax i φ k).le, le_refl _, _, rfl⟩)))

/-- The restriction point of `radY` of a path of level `i` is on the level cycle. -/
theorem cY_D (i : Fin (3 * n + 3)) (φ : Fin 2) {k : Fin (8 * n)}
    (hk : k ∈ [letterRailA hn i, letterRailB hn i]) : su.cY φ k ∈ (su.cyc.D i).verts :=
  su.mid_D i φ hk ((su.cyc.hmid_verts i φ k _).mpr (Or.inr (Or.inr
    ((Path.mem_subpath_verts_iff (su.cyc.hay i φ k).le (Nat.lt_of_succ_lt (su.ext.hbY0 _ _)) _).mpr
      ⟨_, (su.cyc.hay i φ k).le, le_refl _, _, rfl⟩))))

/-- The boundaries `X` and `Y` of one family are disjoint, since the labels of its cap are distinct.
-/
theorem XY_disj (φ : Fin 2) {v : ℕ} (hX : v ∈ su.Xb φ) (hY : v ∈ su.Yb φ) : False := by
  have h := su.Λ_nodup φ
  simp only [Λ, List.nodup_append, List.mem_append] at h
  exact h.1.2.2 v (Or.inl hX) v hY rfl

/-- A vertex of a path middle is on the full path (`hfull_verts`). -/
theorem mid_full (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) {v : ℕ}
    (hv : v ∈ (su.railMid i φ k).verts) : v ∈ (P_paths φ (su.ext.sel φ k)).verts :=
  (su.prep.hfull_verts φ k v).mp (letterMid_mem_full (su.cyc.hax i φ k).le
    (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) (su.cyc.hay i φ k).le hv)

/-- Two different full paths are disjoint (`hP_disj`), since the selection of paths of a family
is strictly increasing. -/
theorem full_disj {φ ψ : Fin 2} {k k' : Fin (8 * n)} (h : φ ≠ ψ ∨ k ≠ k') {v : ℕ}
    (h1 : v ∈ (P_paths φ (su.ext.sel φ k)).verts)
    (h2 : v ∈ (P_paths ψ (su.ext.sel ψ k')).verts) : False :=
  Set.disjoint_left.mp (su.hP_disj φ ψ _ _ (su.sel_ne_of h)) h1 h2

/-- An inner vertex of path `k` of family `φ`, pushed to `S`, is on the full path: the full path
is the part of `radX` up to the restriction point, then the pushed path, and so on (`hfull_verts`).
-/
theorem rail_inner_full (φ : Fin 2) (k : Fin (8 * n)) {u : ℕ}
    (hu : u ∈ ((su.ext.st φ).rails k).inner) :
    su.ext.rc.emb.vEmb u ∈ (P_paths φ (su.ext.sel φ k)).verts := by
  have hP := su.ext.hst_paths φ k
  have huM := (Path.mem_inner_iff hP.2.1 hP.1 u).mp hu
  have hpush_tail : su.ext.rc.emb.vEmb u ∈
      (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).verts.tail := by
    change su.ext.rc.emb.vEmb u ∈ (((su.ext.st φ).rails k).verts.map su.ext.rc.emb.vEmb).tail
    rw [← List.map_tail]
    exact List.mem_map_of_mem (LetterCrossSetup.letterTail_of_ne_first huM.1 huM.2.1)
  exact (su.prep.hfull_verts φ k _).mp (by
    unfold Path.append; simp only [List.mem_append]; exact Or.inl (Or.inr hpush_tail))

/-- The side `R` of the rectangle of `φ` is on the full path `8n - 2` of `φ`, and the side `L`
on the full path `1`. -/
theorem side_full (φ : Fin 2) {v : ℕ} :
    (v ∈ su.Rs φ → v ∈ (P_paths φ (su.ext.sel φ ⟨8 * n - 2, by wr_omega⟩)).verts) ∧
    (v ∈ su.Ls φ → v ∈ (P_paths φ (su.ext.sel φ ⟨1, by wr_omega⟩)).verts) := by
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact su.rail_inner_full φ ⟨8 * n - 2, by wr_omega⟩ ((su.prep.rect φ).hR_sub u hu)
  · intro hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact su.rail_inner_full φ ⟨1, by wr_omega⟩ ((su.prep.rect φ).hL_sub u hu)

/-- The arcs of a level cycle are outside `C_g`: their edges are (`harc`), and so are their
ends. -/
theorem arc_out (i : Fin (3 * n + 3)) {P : Path}
    (hP : P ∈ [su.cyc.arc1 i, su.cyc.arc2 i, su.cyc.arc3 i, su.cyc.arc4 i]) {v : ℕ}
    (hv : v ∈ P.verts) : v ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).verts := by
  have hΓg_cyc : T.map.IsCycle su.ext.rc.Γ_g := su.ext.rc.hΓ_eq ▸
    T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded su.gR) (hN.avoids_center su.gR))
  have hΓg_sep : T.SeparatesCenter su.ext.rc.Γ_g := fun h =>
    hN.separates su.gR ((T.posTrace_sameFaceSide_iff _ _ _).mp (su.ext.rc.hΓ_eq ▸ h))
  have hO := (T.inner_outer_partition hR su.hCyl arcChoice hΓg_cyc hΓg_sep).2.1
  have h := su.cyc.harc i P hP
  exact letterPath_vert_sub hO h.1 h.2.1 h.2.2.2.2 hv

/-! ## The gap radial paths on a level cycle -/

/-- **The contacts of the gap radial paths are in gap order along a level cycle.** They lie on the
arc `arc4` in gap order (`hG_order`). The last vertex of `arc4` is on the full path `2 + i` of the
family `A`, which the cut gap radial paths miss (`hgap_miss`). So they lie on `arc4` without its
last vertex, which is the last part of the level cycle (`hD_eq`). -/
theorem gap_sublist (i : Fin (3 * n + 3)) (w : Fin g → ℕ)
    (hw : ∀ k, w k ∈ ((radG k).subpath 0 (su.cyc.fg k)).verts ∧ w k ∈ (su.cyc.D i).verts) :
    (List.ofFn w).Sublist (su.cyc.D i).verts := by
  have hsub := su.cyc.hG_order i w hw
  have harc := su.cyc.harc i (su.cyc.arc4 i) (by simp)
  have hne : (su.cyc.arc4 i).verts ≠ [] := by
    intro h
    have := harc.2.1
    rw [h] at this
    simp at this
  have hlast_not : (su.cyc.arc4 i).verts.getLast hne ∉ List.ofFn w := by
    intro hmem
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hmem
    have hlast_eq : (su.cyc.arc4 i).verts.getLast hne = (su.cyc.arc4 i).last := by
      unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
      rfl
    have hfull : (su.cyc.arc4 i).last ∈ (letterMid (radX₀ 0 (su.ext.sel 0 (letterRailA hn i))) 0
        (su.ext.bX0 0 (su.ext.sel 0 (letterRailA hn i)))
        (su.ext.rc.emb.pushPath ((su.ext.st 0).rails (letterRailA hn i)))
        (radY₀ 0 (su.ext.sel 0 (letterRailA hn i))) 0
        (su.ext.bY0 0 (su.ext.sel 0 (letterRailA hn i)))).verts := by
      rw [(su.cyc.harc4 i).2]
      exact letterMid_mem_full (su.cyc.hax i 0 _).le (Nat.lt_of_succ_lt (su.ext.hbX0 _ _))
        (su.cyc.hay i 0 _).le ((su.cyc.hmid_verts i 0 _ _).mpr (Or.inl
          ((Path.mem_subpath_verts_iff (su.cyc.hax i 0 _).le
            (Nat.lt_of_succ_lt (su.ext.hbX0 _ _)) _).mpr
              ⟨_, le_refl _, (su.cyc.hax i 0 _).le, _, rfl⟩)))
    rw [← hlast_eq, ← hk] at hfull
    exact Set.disjoint_left.mp (su.cyc.hgap_miss 0 (letterRailA hn i) k) hfull (hw k).1
  have hsub_dl := letterSublist_dropLast hne hsub hlast_not
  rw [su.cyc.hD_eq i]
  unfold gluePathsToCycle
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine hsub_dl.trans ?_
  repeat apply List.sublist_append_of_sublist_right
  exact List.Sublist.refl _

namespace Chords

variable {su} (ch : su.Chords)

/-! ## The opening nodes -/

include ch in
/-- The opening nodes are distinct: they are labels of the octagon prism (`labels_nodup`). -/
theorem openPorts_nodup : su.openPorts.Nodup := by
  have h8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hL := ch.labels_nodup
  rw [List.nodup_iff_count_le_one] at hL ⊢
  intro x
  have h := hL x
  simp only [LetterRingLabels.all, h8, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.count_append, List.count_cons, List.count_nil,
    labels, letterFin8] at h
  simp only [openPorts, List.count_append, List.count_singleton]
  wr_omega

include ch in
/-- **The opening nodes miss the level cycles.** An opening node on `Ω_g` on a level cycle is
inside a seam (`LetterHandleSegStatement`). But the opening nodes are corners `a j` or nodes of
`inI j`, and these are not inside a seam. The other opening nodes are on the sides `L` and `R`
of a rectangle, which are on the full paths `1` and `8n - 2` and inside `C_g`. The path middles
of the level cycle are on other full paths, and its arcs are outside `C_g`. -/
theorem openPorts_off (hSeg : LetterHandleSegStatement) (i : Fin (3 * n + 3))
    (hi : i.1 < 3 * n + 2) {v : ℕ} (hv : v ∈ su.openPorts) : v ∉ (su.cyc.D i).verts := by
  intro hvD
  obtain ⟨-, -, -, -, -, hRa, -, hIR, -, -, -⟩ := LetterRingLabels.blocks ch.labels_nodup
  have hv' := hv
  simp only [openPorts, List.mem_append, List.mem_singleton, or_assoc] at hv'
  by_cases hΩ : v ∈ su.ext.rc.Ω_g
  · obtain ⟨j₀, hj₀⟩ := hSeg _ _ _ _ _ _ _ _ _ _ _ su ch i hi v hvD hΩ
    have hport : ∃ j, v = ch.labels.a j ∨ v ∈ ch.labels.inI j := by
      rcases hv' with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩, ⟨2, Or.inl h⟩,
        ⟨2, Or.inr h⟩, ⟨3, Or.inl h⟩, ⟨3, Or.inr h⟩, ⟨4, Or.inl h⟩, ⟨4, Or.inr h⟩,
        ⟨5, Or.inl h⟩, ⟨5, Or.inr h⟩, ⟨6, Or.inl h⟩, ⟨6, Or.inr h⟩, ⟨7, Or.inl h⟩,
        ⟨7, Or.inr h⟩]
    obtain ⟨j, rfl | h⟩ := hport
    · exact (hRa j j₀ _ hj₀).1 rfl
    · exact hIR j j₀ v h hj₀
  · have hΩc : ∀ u ∈ su.Ωc, u ∈ su.ext.rc.Ω_g := fun _ h => su.mem_Ωc.mp h
    rw [su.Ωc_eq] at hΩc
    obtain ⟨φ, hside⟩ : ∃ φ, v ∈ su.Rs φ ∨ v ∈ su.Ls φ := by
      rcases hv' with rfl | h | rfl | h | rfl | h | rfl | h | rfl | h | rfl | h | rfl | h | rfl | h
      · exact (hΩ (hΩc _ (by simp [Xb]))).elim
      · exact (hΩ (hΩc _ (by simp [h]))).elim
      · exact (hΩ (hΩc _ (by simp [Xb]))).elim
      · exact ⟨1, Or.inr (List.mem_reverse.mp h)⟩
      · exact (hΩ (hΩc _ (by simp [Yb]))).elim
      · exact (hΩ (hΩc _ (by simp [h]))).elim
      · exact (hΩ (hΩc _ (by simp [Xb]))).elim
      · exact ⟨0, Or.inr (List.mem_reverse.mp h)⟩
      · exact (hΩ (hΩc _ (by simp [Yb]))).elim
      · exact (hΩ (hΩc _ (by simp [h]))).elim
      · exact (hΩ (hΩc _ (by simp [Yb]))).elim
      · exact ⟨1, Or.inl (List.mem_reverse.mp h)⟩
      · exact (hΩ (hΩc _ (by simp [Xb]))).elim
      · exact (hΩ (hΩc _ (by simp [h]))).elim
      · exact (hΩ (hΩc _ (by simp [Yb]))).elim
      · exact ⟨0, Or.inl (List.mem_reverse.mp h)⟩
    rcases (su.cyc.hD_verts i v).mp hvD with ⟨ψ, k, hk, hvk⟩ | ⟨P, hP, hvP⟩
    · have hk' := level_inner i hk
      have hfull := su.mid_full i ψ k hvk
      rcases hside with h | h
      · exact su.full_disj (Or.inr fun e => by
          have := congrArg Fin.val e; simp only at this; wr_omega) hfull ((su.side_full φ).1 h)
      · exact su.full_disj (Or.inr fun e => by
          have := congrArg Fin.val e; simp only at this; wr_omega) hfull ((su.side_full φ).2 h)
    · exact hΩ (su.inOut (su.side_inR hside).isIn.inner (su.arc_out i hP hvP))

/-- The opening face of the child sphere reads the opening nodes (`hfs0`). -/
theorem fo_labs (X : ch.PieceRing) :
    X.toChordRing.toRing.fin.A.faceLabs X.toChordRing.toRing.fo = su.openPorts.map some :=
  X.toChordRing.toRing.fo_faceLabs.trans X.hfs0

namespace PieceRing

variable {ch} (X : ch.PieceRing)

/-! ## The trace of a level cycle -/

/-- The edges of a level cycle below the extra level lie in the cells of the child sphere
(`LetterHandleCovStatement`). -/
theorem D_cov (hCov : LetterHandleCovStatement) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2) :
    ∀ e ∈ (su.cyc.D i).edges, ∃ t : Fin X.toChordRing.cells.length,
      e ∈ X.toChordRing.cells[t].edges :=
  hCov _ _ _ _ _ _ _ _ _ _ _ su ch X i hi

/-- A vertex of a cell of the child sphere on `Ω_g` is a node of the child sphere: it is a node
of the source of the cell, and so a terminal of the cell. -/
theorem Ω_node {t : Fin X.toChordRing.cells.length} {v : ℕ}
    (hv : v ∈ X.toChordRing.cells[t].verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    X.toChordRing.toRing.fin.A.IsNode v := by
  obtain ⟨i, τ, hτ, hc⟩ := X.toChordRing.mem_cells.mp (List.getElem_mem t.2)
  rw [Fin.getElem_fin, hc] at hv
  refine X.kept_node hτ hv ?_
  fin_cases i
  exacts [su.annNode_of_Ω hΩ, su.rectNode_of_Ω (List.getElem_mem _) hv hΩ, su.annNode_of_Ω hΩ,
    su.rectNode_of_Ω (List.getElem_mem _) hv hΩ, su.annNode_of_Ω hΩ,
    su.rectNode_of_Ω (List.getElem_mem _) hv hΩ, su.annNode_of_Ω hΩ,
    su.rectNode_of_Ω (List.getElem_mem _) hv hΩ]

/-- A vertex of a level cycle below the extra level on `Ω_g` is a node of the child sphere. -/
theorem D_Ω_node (hCov : LetterHandleCovStatement) (i : Fin (3 * n + 3)) (hi : i.1 < 3 * n + 2)
    {v : ℕ} (hv : v ∈ (su.cyc.D i).verts) (hΩ : v ∈ su.ext.rc.Ω_g) :
    X.toChordRing.toRing.fin.A.IsNode v := by
  obtain ⟨t, ht⟩ := letterCycle_vert_cell X.cell_edges (su.cyc.hD_cyc i) (X.D_cov hCov i hi) hv
  exact X.Ω_node ht hΩ

/-- **The trace of a level cycle** below the extra level, in the child sphere.
It has the facts of `letterTraceCycle` and at least four flags. The restriction points of the first
path of the level on the four boundaries are distinct nodes of the level cycle: the two families are
disjoint, and so are the two boundaries of one family. So the trace has at least four flags. -/
theorem level_trace (hCov : LetterHandleCovStatement) (i : Fin (3 * n + 3))
    (hi : i.1 < 3 * n + 2) :
    ∃ Γ : List (Fin X.toChordRing.toRing.fin.A.F),
      LetterTraceProps S.graph X.toChordRing.toRing.fin.A X.toChordRing.cells
        X.toChordRing.cellRefs (su.cyc.D i) Γ ∧ 4 ≤ Γ.length := by
  have hAm : letterRailA hn i ∈ [letterRailA hn i, letterRailB hn i] := by simp
  have hA := level_inner i hAm
  have hX0 := su.inX_inR (su.cX_inX 0 hA)
  have hX1 := su.inX_inR (su.cX_inX 1 hA)
  have hY0 := su.inY_inR (su.cY_inY 0 hA)
  have hY1 := su.inY_inR (su.cY_inY 1 hA)
  have hXY : ∀ φ : Fin 2, su.cX φ (letterRailA hn i) ≠ su.cY φ (letterRailA hn i) := by
    intro φ h
    refine su.XY_disj φ (su.mem_Xb_of_inX (su.cX_inX φ hA)) ?_
    rw [h]
    exact su.mem_Yb_of_inY (su.cY_inY φ hA)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hnd : [su.cX 0 (letterRailA hn i), su.cY 0 (letterRailA hn i),
      su.cX 1 (letterRailA hn i), su.cY 1 (letterRailA hn i)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    refine ⟨⟨hXY 0, fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, hXY 1, not_false⟩
    · rw [h] at hX0; exact su.IsInR_ne h01 hX0 hX1
    · rw [h] at hX0; exact su.IsInR_ne h01 hX0 hY1
    · rw [h] at hY0; exact su.IsInR_ne h01 hY0 hX1
    · rw [h] at hY0; exact su.IsInR_ne h01 hY0 hY1
  have hl₀ : ∀ v ∈ [su.cX 0 (letterRailA hn i), su.cY 0 (letterRailA hn i),
      su.cX 1 (letterRailA hn i), su.cY 1 (letterRailA hn i)],
      v ∈ (su.cyc.D i).verts ∧ X.toChordRing.toRing.fin.A.IsNode v := by
    intro v hv
    have hvD : v ∈ (su.cyc.D i).verts ∧ v ∈ su.ext.rc.Ω_g := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [⟨su.cX_D i 0 hAm, su.cX_Ω _ _⟩, ⟨su.cY_D i 0 hAm, su.cY_Ω _ _⟩,
        ⟨su.cX_D i 1 hAm, su.cX_Ω _ _⟩, ⟨su.cY_D i 1 hAm, su.cY_Ω _ _⟩]
    exact ⟨hvD.1, X.D_Ω_node hCov i hi hvD.1 hvD.2⟩
  obtain ⟨Γ, hΓ⟩ := letterTraceCycle X.toChordRing.toRing.fin.valid X.toChordRing.cellRefs
    X.cell_edges X.cell_edisj X.cell_np X.cell_sh (su.cyc.hD_cyc i) (X.D_cov hCov i hi) hnd
    (by simp) hl₀
  exact ⟨Γ, hΓ, by simpa using hΓ.2.1 _ hnd hl₀⟩

end PieceRing

end Chords

end LetterHandleSetup

/-! ## The traced sphere -/

/-- **The traced sphere of a handle, from its three parts** (Lemma 10.7). The map is the child
sphere of the cycle of pieces, with its cells (`Nest/Lemma107LetterHandleCells.lean`). The level
cycles are those of the restricted graph, and their edges are in the cells
(`LetterHandleCovStatement`). Their traces come from `level_trace`, and their sides from
`LetterHandleSidesStatement`. The opening nodes are read around the opening face (`hfs0`), are
distinct (`openPorts_nodup`) and miss the first level cycle (`openPorts_off`, with
`LetterHandleSegStatement`). The contacts of the gap radial paths with the top level cycle are in
gap order along it (`gap_sublist`), so they are in this order on its trace too. -/
theorem letterHandleSphere_of (hCov : LetterHandleCovStatement)
    (hSeg : LetterHandleSegStatement) (hSides : LetterHandleSidesStatement) :
    LetterHandleSphereStatement := by
  intro S R T hR arcChoice s p n c hn hs C hN hc_room mP g P_paths radX₀ radY₀ radG su ch X
  choose Γ hΓ hlen using fun l : Fin (3 * n + 2) => X.level_trace hCov ⟨l.1, by wr_omega⟩ l.2
  obtain ⟨hsep, hnest⟩ := hSides _ _ _ _ _ _ _ _ _ _ _ su ch X Γ hΓ
  refine ⟨{
    M := X.toChordRing.toRing.fin.A
    valid := X.toChordRing.toRing.fin.valid
    sphere := X.toChordRing.toRing.fin.euler
    fOpen := X.toChordRing.toRing.fo
    fOut := X.toChordRing.toRing.ft
    nodes_lt := X.nodes_lt
    cells := X.toChordRing.cells
    refs := X.toChordRing.cellRefs
    cell_ord := X.cell_ord
    cell_nd := X.cell_nd
    cell_faces := X.cell_faces
    cell_open := X.toChordRing.cells_open
    cell_chords := X.cell_chords
    cell_edges := X.cell_edges
    cell_edisj := X.cell_edisj
    cell_np := X.cell_np
    cell_sh := X.cell_sh
    ports := su.openPorts
    ports_nodup := ch.openPorts_nodup
    ports_app := NodeMap.appearsAround_of_faceLabs (ch.fo_labs X)
    D := fun i => su.cyc.D ⟨i.1, by wr_omega⟩
    Γ := Γ
    D_cyc := fun i => su.cyc.hD_cyc _
    D_disj := fun i j h => su.cyc.hD_disj _ _ (Fin.ne_of_val_ne fun e => h (Fin.ext e))
    D_cov := fun i => X.D_cov hCov _ i.2
    ports_off := fun v hv => ch.openPorts_off hSeg ⟨0, by wr_omega⟩ (by simp only; wr_omega) hv
    Γ_cyc := fun i => (hΓ i).1
    Γ_len := hlen
    Γ_lab := fun i => (hΓ i).2.2.1
    Γ_nodes := fun i => (hΓ i).2.2.2.1
    Γ_match := fun i => (hΓ i).2.2.2.2.1
    Γ_sep := hsep
    Γ_nested := hnest }, rfl, HEq.rfl, HEq.rfl, rfl, ?_, fun _ => rfl, rfl, ?_⟩
  · -- Reduce the projection first, so that the map of the sphere is not unfolded.
    dsimp only
    try exact HEq.rfl
  intro w hw
  have hsub := su.gap_sublist ⟨3 * n + 1, by wr_omega⟩ w fun k => ⟨(hw k).1, (hw k).2.1⟩
  refine (hΓ (BandSphere.top n)).2.2.2.2.2.1 _ hsub fun v hv => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
  exact (hw k).2.2

end

end MinorDecomp

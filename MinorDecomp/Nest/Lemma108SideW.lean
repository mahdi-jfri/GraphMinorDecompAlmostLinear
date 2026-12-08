module

public import MinorDecomp.Nest.Lemma108SepZ
public import MinorDecomp.Nest.Lemma108MarkOps
public import MinorDecomp.Wram.Components
public import MinorDecomp.Nest.Lemma108Contract
import MinorDecomp.Wram.FastArithHook

/-!
# The sides before the fans, from the components (a step of `splitEntry`, mathematics)

After the separation, the proof of Lemma 10.8 gives each vertex of the region at level `2x` the
opening it belongs to: a vertex of the annulus between `D_x` and `D_{2x}` of `o`
belongs to `o`, and a vertex of the region at level `x` belongs to the opening whose boundary cycle
`D_x` reaches it in `J - Z₂` (`preSide`). The program finds the reach by the components of one
graph: the region at level `x` with only the edges that miss `Z₂` (`GOff`). Each component that
meets a boundary cycle gets the side of that boundary cycle, and the program writes one word per
vertex.

* `l108SideWord`, `l108SideWs`: the side word of a vertex, from the masks of the two annuli, of the
  region and of `Z₂`, the component labels, and the side of each label.
* `Drawn.reachX_iff`: `v` is reached from the boundary cycle of `o` in `J - Z₂` when a vertex of
  that boundary cycle lies in the component of `v` in `GOff`.
* `Drawn.sideWords_eq`: the words are `sideWords n (preSide sp)`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## The side word of a vertex -/

/-- The side word of `v`: for a vertex of the region (positive word in `V`) off `Z₂` (word `0` in
`Zm`), the side `SL` of its label in `Lab`. Otherwise `1` or `2` in the annulus of opening `0` or
`1` (positive word in `A0` or `A1`), and `0` if it is in neither. -/
def l108SideWord (A0 A1 V Zm Lab SL : List ℕ) (v : ℕ) : ℕ :=
  if 0 < V.getD v 0 then (if Zm.getD v 0 = 0 then SL.getD (Lab.getD v 0) 0 else 0)
  else if 0 < A0.getD v 0 then 1 else if 0 < A1.getD v 0 then 2 else 0

/-- The side words of the vertices `v < n`. -/
def l108SideWs (n : ℕ) (A0 A1 V Zm Lab SL : List ℕ) : List ℕ :=
  List.ofFn fun v : Fin n => l108SideWord A0 A1 V Zm Lab SL v

@[sep_len] theorem l108SideWs_length (n : ℕ) (A0 A1 V Zm Lab SL : List ℕ) :
    (l108SideWs n A0 A1 V Zm Lab SL).length = n := by
  simp [l108SideWs]

/-- The side of each label: `2` on the labels of the boundary cycle `L1`, `1` on the other labels of
the boundary cycle `L0`, and `0` elsewhere. -/
def l108SideL (N : ℕ) (L0 L1 : List ℕ) : List ℕ :=
  l108Put (l108Put (List.replicate N 0) L0 1) L1 2

theorem l108SideL_getD {N : ℕ} (L0 L1 : List ℕ) {l : ℕ} (hl : l < N) :
    (l108SideL N L0 L1).getD l 0 = if l ∈ L1 then 2 else if l ∈ L0 then 1 else 0 := by
  unfold l108SideL
  rw [l108Put_getD _ _ _ (by rw [l108Put_length]; simpa using hl), l108Put_getD _ _ _ (by simpa)]
  simp [List.getD_eq_getElem?_getD, hl]

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable {dr : I.Drawn D} (sp : dr.Sep)

/-! ## The graph of the region without `Z₂` -/

/-- The edges of the region at level `x` with no end in `Z₂`. -/
def EOff : Set ℕ :=
  {j | j ∈ dr.pic.regionE x ∧ ∃ h : j < I.S.graph.m,
    (I.S.graph.edge ⟨j, h⟩).1 ∉ sp.Z ∧ (I.S.graph.edge ⟨j, h⟩).2 ∉ sp.Z}

/-- The region at level `x` with only the edges that miss `Z₂`. -/
noncomputable def GOff : Graph := I.S.graph.keepEdges (EOff sp)

/-- An edge of `GOff` is an edge of `J`, and both its ends lie in the region, off `Z₂`. -/
theorem GOff_adj {a b : ℕ} (h : (GOff sp).adj.Adj a b) :
    dr.Gx.Adj a b ∧ b ∈ dr.pic.regionV x ∧ b ∉ sp.Z := by
  obtain ⟨hne, j, ⟨hjE, hj, h1, h2⟩, hJ⟩ := Graph.keepEdges_adj.mp h
  obtain ⟨h', r1, r2⟩ := dr.pic.regionE_ends hjE
  refine ⟨Graph.keepEdges_adj.mpr ⟨hne, j, hjE, hJ⟩, ?_⟩
  rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact ⟨r2, h2⟩
  · exact ⟨r1, h1⟩

/-- A walk of `GOff` from a vertex of the region off `Z₂` stays in the region, off `Z₂`. -/
theorem GOff_walk {u v : ℕ} (w : (GOff sp).adj.Walk u v) (hu : u ∈ dr.pic.regionV x ∧ u ∉ sp.Z) :
    ∀ y ∈ w.support, y ∈ dr.pic.regionV x ∧ y ∉ sp.Z := by
  induction w with
  | nil => intro y hy; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy; exact hy ▸ hu
  | @cons a b c hab rest ih =>
    intro y hy
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hu
    · exact ih (GOff_adj sp hab).2 y hy

/-- **The reach from a boundary cycle is the component in `GOff`.** -/
theorem reachX_iff {o : Fin BandKind.planar.openings} {v : ℕ} :
    ReachX sp o v ↔ ∃ u ∈ (dr.pic.Dcyc o I.lvx).verts, (GOff sp).adj.Reachable u v := by
  constructor
  · rintro ⟨u, hu, w, hw⟩
    refine ⟨u, hu, ⟨w.transfer (GOff sp).adj fun e he => ?_⟩⟩
    induction e using Sym2.ind with
    | h a b =>
      have hab : dr.Gx.Adj a b := w.adj_of_mem_edges he
      have ha := hw a (w.fst_mem_support_of_mem_edges he)
      have hb := hw b (w.snd_mem_support_of_mem_edges he)
      obtain ⟨hne, j, hjE, hJ⟩ := Graph.keepEdges_adj.mp hab
      rw [SimpleGraph.mem_edgeSet]
      refine Graph.keepEdges_adj.mpr ⟨hne, j, ⟨hjE, j.2, ?_, ?_⟩, hJ⟩
      · rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
        · rw [e1]; exact ha.2
        · rw [e1]; exact hb.2
      · rcases hJ with ⟨_, e2⟩ | ⟨_, e2⟩
        · rw [e2]; exact hb.2
        · rw [e2]; exact ha.2
  · rintro ⟨u, hu, ⟨w⟩⟩
    have hu' := (reachX_mem sp (reachX_rim sp hu))
    have hw := GOff_walk sp w hu'
    refine ⟨u, hu, w.transfer dr.Gx fun e he => ?_, fun y hy => ?_⟩
    · induction e using Sym2.ind with
      | h a b => exact (GOff_adj sp (w.adj_of_mem_edges he)).1
    · rw [SimpleGraph.Walk.support_transfer] at hy
      exact hw y hy

/-! ## The side words -/

variable {sp}

/-- The labels of the boundary cycle `D_x` of `o`. -/
def rimLabs (Lab : List ℕ) (o : Fin BandKind.planar.openings) : List ℕ :=
  (dr.pic.Dcyc o I.lvx).verts.map (Lab.getD · 0)

/-- The label of a vertex of the region lies among the labels of a boundary cycle exactly when the
boundary cycle reaches it. -/
theorem mem_rimLabs {c : ℕ} {Lab : List ℕ} (hLab : Wram.IsCompLabels (GOff sp) c Lab)
    {o : Fin BandKind.planar.openings} {v : ℕ} (hv : v < I.S.graph.n) :
    Lab.getD v 0 ∈ rimLabs (dr := dr) Lab o ↔ ReachX sp o v := by
  rw [reachX_iff]
  unfold rimLabs
  rw [List.mem_map]
  constructor
  · rintro ⟨u, hu, he⟩
    have hun : u < I.S.graph.n :=
      dr.pic.regionV_lt (reachX_mem sp (reachX_rim sp hu)).1
    exact ⟨u, hu, (hLab.2.2.1 u hun v hv).mp he⟩
  · rintro ⟨u, hu, hr⟩
    have hun : u < I.S.graph.n :=
      dr.pic.regionV_lt (reachX_mem sp (reachX_rim sp hu)).1
    exact ⟨u, hu, (hLab.2.2.1 u hun v hv).mpr hr⟩

/-- The side word of the label of a vertex of the region off `Z₂` is its side at level `x`. -/
theorem sideL_label {c : ℕ} {Lab : List ℕ} (hLab : Wram.IsCompLabels (GOff sp) c Lab) {v : ℕ}
    (hv : v < I.S.graph.n) :
    (l108SideL I.S.graph.n (rimLabs (dr := dr) Lab opL) (rimLabs (dr := dr) Lab opR)).getD
        (Lab.getD v 0) 0 =
      match levelSide sp v with
      | none => 0
      | some o => o.1 + 1 := by
  have hl : Lab.getD v 0 < I.S.graph.n := lt_of_le_of_lt (hLab.getD_le hv) hv
  rw [l108SideL_getD _ _ hl]
  have hmR := mem_rimLabs hLab hv (o := opR)
  have hmL := mem_rimLabs hLab hv (o := opL)
  by_cases hR : ReachX sp opR v
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hmR.mpr hR)), levelSide_eq sp hR]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hR (hmR.mp h)))]
    by_cases hL : ReachX sp opL v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hmL.mpr hL)), levelSide_eq sp hL]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hL (hmL.mp h)))]
      cases hs : levelSide sp v with
      | none => rfl
      | some o =>
        rcases op_cases o with rfl | rfl
        · exact absurd (levelSide_some sp hs) hL
        · exact absurd (levelSide_some sp hs) hR

/-- **The side words are `sideWords n (preSide sp)`**, when the masks and the labels are those of
the drawing, of `Z₂` and of `GOff`. -/
theorem sideWords_eq {A0 A1 V Zm Lab : List ℕ} {c : ℕ}
    (hA0 : ∀ v < I.S.graph.n, (0 < A0.getD v 0 ↔ v ∈ (dr.pic.inside opL I.lv2).verts))
    (hA1 : ∀ v < I.S.graph.n, (0 < A1.getD v 0 ↔ v ∈ (dr.pic.inside opR I.lv2).verts))
    (hV : ∀ v < I.S.graph.n, (0 < V.getD v 0 ↔ v ∈ dr.pic.regionV x))
    (hZ : ∀ v < I.S.graph.n, (Zm.getD v 0 = 0 ↔ v ∉ sp.Z))
    (hLab : Wram.IsCompLabels (GOff sp) c Lab) :
    sideWords I.S.graph.n (preSide sp) = l108SideWs I.S.graph.n A0 A1 V Zm Lab
      (l108SideL I.S.graph.n (rimLabs (dr := dr) Lab opL) (rimLabs (dr := dr) Lab opR)) := by
  unfold sideWords l108SideWs
  congr 1
  funext ⟨v, hv⟩
  dsimp only
  unfold l108SideWord
  by_cases hvR : v ∈ dr.pic.regionV x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hV v hv).mpr hvR)), preSide_of_regionV sp hvR]
    by_cases hvZ : v ∈ sp.Z
    · have hz : ¬ Zm.getD v 0 = 0 := fun h => (hZ v hv).mp h hvZ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
      cases hs : levelSide sp v with
      | none => rfl
      | some o => exact absurd hvZ (reachX_mem sp (levelSide_some sp hs)).2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hZ v hv).mpr hvZ)), sideL_label hLab hv]
      cases levelSide sp v <;> rfl
  · have hV0 : ¬ 0 < V.getD v 0 := fun h => hvR ((hV v hv).mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hV0)]
    by_cases h0 : v ∈ (dr.pic.inside opL I.lv2).verts
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hA0 v hv).mpr h0)),
        preSide_annulus sp ⟨h0, hvR⟩]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h0 ((hA0 v hv).mp h)))]
      by_cases h1 : v ∈ (dr.pic.inside opR I.lv2).verts
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hA1 v hv).mpr h1)),
          preSide_annulus sp ⟨h1, hvR⟩]; rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 ((hA1 v hv).mp h)))]
        have hno : ¬ ∃ o, dr.Annulus o v := by
          rintro ⟨o, ho, _⟩
          rcases op_cases o with rfl | rfl
          · exact h0 ho
          · exact h1 ho
        have hps : preSide sp v = levelSide sp v := by
          classical
          unfold preSide
          simp only [hno, ↓reduceDIte]
        rw [hps]
        cases hs : levelSide sp v with
        | none => rfl
        | some o => exact absurd (reachX_mem sp (levelSide_some sp hs)).1 hvR

end Drawn

end SplitInput

end

end MinorDecomp

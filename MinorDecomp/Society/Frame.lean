module

public import MinorDecomp.Society.Cap
public import MinorDecomp.Society.FrameMap
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Marks in the exterior frame (Lemma 8.7, Step 5)

This file formalizes Step 5 of the proof of **Lemma 8.7 (Lifting through terminal partitions)**
(Section 8) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

* **Step 5 (`IsMark`, `marks_connected_to_C`):** Mark `C`, every node of a
  remaining piece, and all contacts of every non-vortex cell of `R_M` meeting a remaining piece
  (owning a remaining-piece edge or containing a remaining-piece vertex off its terminals). Every
  marked node in `V_ext` connects to `C` in `M.E_ext` using only marked nodes.
-/

namespace MinorDecomp

/-! ## Section 1: Remaining pieces, marks, and shortcutting walks in `M_graph` -/

@[expose] public section

/-- Vertices of `J` belonging to piece `i` (`I.A_J.emb i '' [0, (P_J i).graph.n)`). -/
def remVerts (I : LiftInput) (i : Fin I.k) : Set ℕ :=
  {w | ∃ x < (I.P_J i).graph.n, I.A_J.emb i x = w}

/-- The filtered list of `J`-edge indices kept in the mixed context `C_M_graph`. -/
noncomputable def mKeptEdgeList (I : LiftInput) : List (Fin I.J.m) :=
  (List.finRange I.J.m).filter I.keepMEdge

/-- `isRemEdgeM I i j` states that edge `j` of `I.M_graph` is a kept `J`-edge owned by piece `i`. -/
def isRemEdgeM (I : LiftInput) (i : Fin I.k) (j : ℕ) : Prop :=
  ∃ h : j < (mKeptEdgeList I).length, ∃ f : Fin (I.P_J i).graph.m,
    I.A_J.pieceEdge i f = (mKeptEdgeList I)[j]

/-- Non-vortex cell `idx` of `M.R_M` meets remaining piece `i` if it owns an edge of piece `i` or
contains a vertex of piece `i` outside `M.R_M.cells[idx].ports`. -/
def cellMeetsRemPiece (I : LiftInput) (M : MixedCylinder I)
    (idx : Fin M.R_M.cells.length) (i : Fin I.k) : Prop :=
  (∃ j ∈ M.R_M.cells[idx].edges, isRemEdgeM I i j) ∨
  (∃ w ∈ M.R_M.cells[idx].verts, w ∈ remVerts I i ∧ w ∉ M.R_M.cells[idx].ports)

/-- The marked vertex predicate `Mark`: `C`, every vertex of a remaining
piece, and all contacts of every non-vortex cell meeting a remaining piece. -/
def IsMark (I : LiftInput) (M : MixedCylinder I) (v : ℕ) : Prop :=
  v ∈ I.C ∨
  (∃ i : Fin I.k, ¬ I.IsExteriorPiece i ∧ v ∈ remVerts I i) ∨
  (∃ idx : Fin M.R_M.cells.length, idx.1 ≠ M.R_M.center ∧ v ∈ M.R_M.cells[idx].ports ∧
    ∃ i : Fin I.k, ¬ I.IsExteriorPiece i ∧ cellMeetsRemPiece I M idx i)

end

/-! ## Section 2: Shortcutting non-vortex walks in `M_graph` onto `M.E_ext` and Step 5 -/

public section

/-- **Shortcutting walks onto the frame `M.E_ext`:** any walk `p` in `I.M_graph` between two
exterior vertices `u, v ∈ M.V_ext` whose edges are all non-vortex edges (equivalently, all steps
are adjacent in `I.G_cap.adj`) shortcuts to a walk `q` in `M.E_ext` from `u` to `v` using ONLY
vertices of `p.support ∩ M.V_ext`. -/
theorem shortcut_G_cap_walk_to_E_ext (I : LiftInput) (M : MixedCylinder I)
    {u v : ℕ} (hu : u ∈ M.V_ext) (hv : v ∈ M.V_ext)
    (p : I.G_cap.adj.Walk u v) (hnoC' : ∀ x ∈ p.support, x ∉ I.C') :
    ∃ q : M.E_ext.Walk u v, ∀ x ∈ q.support, x ∈ p.support ∧ x ∈ M.V_ext := by
  -- Strong induction on `p.length`.
  have hmain : ∀ (n : ℕ) (u : ℕ) (hu : u ∈ M.V_ext) (p : I.G_cap.adj.Walk u v),
      p.length ≤ n → (∀ x ∈ p.support, x ∉ I.C') →
      ∃ q : M.E_ext.Walk u v, ∀ x ∈ q.support, x ∈ p.support ∧ x ∈ M.V_ext := by
    intro n
    induction n with
    | zero =>
      intro u hu p hlen _
      cases p with
      | nil =>
        exact ⟨.nil, fun x hx => by simp at hx; subst hx; exact ⟨by simp, hu⟩⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u hu p hlen hno
      cases p with
      | nil =>
        exact ⟨.nil, fun x hx => by simp at hx; subst hx; exact ⟨by simp, hu⟩⟩
      | @cons _ w _ huw rest =>
        by_cases hwV : w ∈ M.V_ext
        · have hE : M.E_ext.Adj u w :=
            ⟨hu, hwV, huw.ne, (Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hwV).1, Or.inl huw⟩
          obtain ⟨q, hq⟩ := ih w hwV rest (by simp at hlen; omega)
            (fun x hx => hno x (List.mem_cons_of_mem u hx))
          refine ⟨.cons hE q, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨List.mem_cons_self .., hu⟩
          · obtain ⟨h1, h2⟩ := hq x hx'
            exact ⟨List.mem_cons_of_mem u h1, h2⟩
        · -- `w ∉ M.V_ext`: split `rest` at its first vertex in `M.V_ext`!
          have hfirst : ∀ (a b : ℕ) (r : I.G_cap.adj.Walk a b),
              b ∈ M.V_ext → a ∉ M.V_ext → (∀ x ∈ r.support, x ∉ I.C') →
              ∃ (w' : ℕ) (r1 : I.G_cap.adj.Walk a w') (r2 : I.G_cap.adj.Walk w' b),
                w' ∈ M.V_ext ∧ r2.length ≤ r.length ∧
                (∀ x ∈ r1.support, x ∈ r.support) ∧
                (∀ x ∈ r2.support, x ∈ r.support) ∧
                (∀ x ∈ r1.support, x ≠ w' → x ∉ M.B_cap) := by
            intro a b r
            induction r with
            | nil => intro hbV haV _; exact (haV hbV).elim
            | @cons x y _ hxy tl ihr =>
              intro hbV hxV hno_r
              have hxB : x ∉ M.B_cap := fun hxB =>
                hxV (Finset.mem_sdiff.mpr ⟨hxB, fun hC' =>
                  hno_r x (List.mem_cons_self ..) (List.mem_toFinset.mp hC')⟩)
              by_cases hyV : y ∈ M.V_ext
              · refine ⟨y, .cons hxy .nil, tl, hyV, by simp, fun z hz => ?_,
                  fun z hz => List.mem_cons_of_mem x hz, fun z hz hzy => ?_⟩
                · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.mem_cons, List.not_mem_nil, or_false] at hz
                  rcases hz with rfl | rfl
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support tl)
                · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.mem_cons, List.not_mem_nil, or_false] at hz
                  rcases hz with rfl | rfl
                  · exact hxB
                  · exact (hzy rfl).elim
              · obtain ⟨w', r1, r2, hw'V, hr2len, hr1s, hr2s, hr1off⟩ :=
                  ihr hbV hyV (fun z hz => hno_r z (List.mem_cons_of_mem x hz))
                refine ⟨w', .cons hxy r1, r2, hw'V, by simp; omega, fun z hz => ?_,
                  fun z hz => List.mem_cons_of_mem x (hr2s z hz), fun z hz hzw' => ?_⟩
                · rcases List.mem_cons.mp hz with rfl | hz'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem x (hr1s z hz')
                · rcases List.mem_cons.mp hz with rfl | hz'
                  · exact hxB
                  · exact hr1off z hz' hzw'
          obtain ⟨w', r1, r2, hw'V, hr2len, hr1s, hr2s, hr1off⟩ :=
            hfirst w v rest hv hwV (fun x hx => hno x (List.mem_cons_of_mem u hx))
          obtain ⟨q2, hq2⟩ := ih w' hw'V r2 (by simp at hlen; omega)
            (fun x hx => hno x (List.mem_cons_of_mem u (hr2s x hx)))
          by_cases huw' : u = w'
          · subst huw'
            exact ⟨q2, fun x hx =>
              let ⟨h1, h2⟩ := hq2 x hx
              ⟨List.mem_cons_of_mem u (hr2s x h1), h2⟩⟩
          · -- Build a `setTorso` edge `(u, w')` through `w ⇝ r1 ⇝ w'`!
            have hreach_off : ∀ (a b : ℕ) (r : I.G_cap.adj.Walk a b),
                b ∈ M.B_cap → (ha_lt : a < I.G_cap.n) → (haB : a ∉ M.B_cap) →
                (∀ z ∈ r.support, z ≠ b → z ∉ M.B_cap) →
                ∃ (w₂ : ℕ) (hw₂ : w₂ < I.G_cap.n ∧ w₂ ∉ M.B_cap),
                  (I.G_cap.adj.induce {x : ℕ | x < I.G_cap.n ∧ x ∉ M.B_cap}).Reachable
                    ⟨a, ha_lt, haB⟩ ⟨w₂, hw₂⟩ ∧
                  I.G_cap.adj.Adj w₂ b := by
              intro a b r
              induction r with
              | nil => intro hbB _ haB _; exact (haB hbB).elim
              | @cons x y b0 hxy tl ihr =>
                intro hb0B hx_lt hxB hoff
                by_cases hyb : y = b0
                · subst hyb
                  exact ⟨x, ⟨hx_lt, hxB⟩, .refl _, hxy⟩
                · have hy_lt : y < I.G_cap.n := (I.G_cap_isValid.adj_lt hxy).2
                  have hyB : y ∉ M.B_cap :=
                    hoff y (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support tl)) hyb
                  obtain ⟨w₂, hw₂, hr, hadj⟩ :=
                    ihr hb0B hy_lt hyB (fun z hz => hoff z (List.mem_cons_of_mem x hz))
                  have hstep : (I.G_cap.adj.induce {t : ℕ | t < I.G_cap.n ∧ t ∉ M.B_cap}).Adj
                      ⟨x, hx_lt, hxB⟩ ⟨y, hy_lt, hyB⟩ := hxy
                  exact ⟨w₂, hw₂, (SimpleGraph.Adj.reachable hstep).trans hr, hadj⟩
            have hw_lt : w < I.G_cap.n := (I.G_cap_isValid.adj_lt huw).2
            have hwB : w ∉ M.B_cap := fun hwB =>
              hwV (Finset.mem_sdiff.mpr ⟨hwB, fun hC' =>
                hno w (List.mem_cons_of_mem u (SimpleGraph.Walk.start_mem_support rest))
                  (List.mem_toFinset.mp hC')⟩)
            obtain ⟨w₂, hw₂, hreach, hadj_w₂⟩ :=
              hreach_off w w' r1 (Finset.mem_sdiff.mp hw'V).1 hw_lt hwB hr1off
            have htorso : (setTorso I.G_cap M.B_cap).Adj u w' :=
              ⟨huw', (Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hw'V).1,
                Or.inr ⟨w, ⟨hw_lt, hwB⟩, w₂, hw₂, hreach, huw.symm, hadj_w₂⟩⟩
            have hE : M.E_ext.Adj u w' := ⟨hu, hw'V, htorso⟩
            refine ⟨.cons hE q2, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨List.mem_cons_self .., hu⟩
            · obtain ⟨h1, h2⟩ := hq2 x hx'
              exact ⟨List.mem_cons_of_mem u (hr2s x h1), h2⟩
  exact hmain p.length u hu p le_rfl hnoC'

/-- Every remaining piece `i` (`¬ I.IsExteriorPiece i`) meets `I.cH.verts`. -/
theorem remPiece_meets_cH (I : LiftInput) {i : Fin I.k} (hrem : ¬ I.IsExteriorPiece i) :
    ∃ x < (I.P_J i).graph.n, I.A_J.emb i x ∈ I.cH.verts := by
  unfold LiftInput.IsExteriorPiece at hrem
  push Not at hrem
  by_cases he : ∀ f : Fin (I.P_J i).graph.m, (I.A_J.pieceEdge i f).1 ∉ I.cH.edges
  · obtain ⟨v, hv, hvcH, _⟩ := hrem he
    exact ⟨v, hv, hvcH⟩
  · push Not at he
    obtain ⟨f, hf⟩ := he
    have he_eq := I.A_J.pieceEdge_eq i f
    have hvalid := (I.P_J i).valid _ (List.getElem_mem f.2)
    have hrend_e := I.hRJ_rend.2.2.2.2.2.2.2.1 I.cH I.cH_mem (I.A_J.pieceEdge i f).1 hf
    obtain ⟨hlt, h1, _⟩ := hrend_e
    have hfst : (I.J.edge (I.A_J.pieceEdge i f)).1 = I.A_J.emb i ((I.P_J i).graph.edge f).1 :=
      congrArg Prod.fst he_eq
    exact ⟨((I.P_J i).graph.edge f).1, hvalid.1, hfst ▸ h1⟩

/-- Every remaining-piece edge embeds as a non-vortex or vortex edge of `I.M_graph`; if an endpoint
is not in `I.cH.verts`, it is a non-vortex edge and hence an edge of `I.G_cap`. -/
theorem remPiece_adj_in_G_cap (I : LiftInput) {i : Fin I.k} (hrem : ¬ I.IsExteriorPiece i)
    {x y : ℕ} (hxy : (I.P_J i).graph.adj.Adj x y)
    (hnotcH : I.A_J.emb i x ∉ I.cH.verts ∨ I.A_J.emb i y ∉ I.cH.verts) :
    I.G_cap.adj.Adj (I.A_J.emb i x) (I.A_J.emb i y) := by
  have hxlt : x < (I.P_J i).graph.n := ((I.P_J i).valid.adj_lt hxy).1
  have hylt : y < (I.P_J i).graph.n := ((I.P_J i).valid.adj_lt hxy).2
  have hne : I.A_J.emb i x ≠ I.A_J.emb i y := fun h => hxy.ne (I.A_J.emb_inj i hxlt hylt h)
  rcases hxy with ⟨_, e, he, hj⟩
  obtain ⟨f_idx, hf_lt, hfe⟩ := List.mem_iff_getElem.mp he
  let f : Fin (I.P_J i).graph.m := ⟨f_idx, hf_lt⟩
  let eJ : Fin I.J.m := I.A_J.pieceEdge i f
  have hnot_cH_e : eJ.1 ∉ I.cH.edges := by
    intro hcHe
    obtain ⟨_, h1, h2⟩ := I.hRJ_rend.2.2.2.2.2.2.2.1 I.cH I.cH_mem eJ.1 hcHe
    have heq := I.A_J.pieceEdge_eq i f
    change I.J.edge eJ = (I.A_J.emb i ((I.P_J i).graph.edge f).1, I.A_J.emb i ((I.P_J i).graph.edge f).2) at heq
    have hf_eq : (I.P_J i).graph.edge f = e := hfe
    rw [hf_eq] at heq
    have h1' : I.A_J.emb i e.1 ∈ I.cH.verts := by
      have := congrArg Prod.fst heq; dsimp only at this; rw [← this]; exact h1
    have h2' : I.A_J.emb i e.2 ∈ I.cH.verts := by
      have := congrArg Prod.snd heq; dsimp only at this; rw [← this]; exact h2
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hnotcH with h | h; exact h h1'; exact h h2'
    · rcases hnotcH with h | h; exact h h2'; exact h h1'
  have hkeepCap : I.keepCapEdge eJ = true := by
    rw [I.keepCapEdge_eq_true_iff]
    refine ⟨hnot_cH_e, fun j f' heq => ?_⟩
    have hne_i : I.extList[j] ≠ i := fun h => hrem (h ▸ (I.mem_extList_iff _).mp (List.getElem_mem j.2))
    exact I.A_J.piece_edge_disjoint I.extList[j] i hne_i f' f heq
  have hmem_ctx : I.J.edge eJ ∈ I.C_cap_graph.edges := by
    simp only [LiftInput.C_cap_graph, LiftInput.capKeepEdges, List.mem_append, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨eJ, hkeepCap, rfl⟩))))
  have hj' : Joins (I.J.edge eJ) (I.A_J.emb i x) (I.A_J.emb i y) := by
    have heq := I.A_J.pieceEdge_eq i f
    change I.J.edge eJ = (I.A_J.emb i ((I.P_J i).graph.edge f).1, I.A_J.emb i ((I.P_J i).graph.edge f).2) at heq
    have hf_eq : (I.P_J i).graph.edge f = e := hfe
    rw [heq, hf_eq]
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
  refine ⟨hne, I.J.edge eJ, ?_, hj'⟩
  change I.J.edge eJ ∈ (assemble I.C_cap_graph I.portsExt I.PGext).edges
  simp only [assemble, List.mem_append]
  exact Or.inl hmem_ctx

/-- Every remaining piece `i` is connected in `(I.P_J i).graph.adj` on `{x | x < (I.P_J i).graph.n}`. -/
theorem remPiece_connected (I : LiftInput) (i : Fin I.k) {x y : ℕ}
    (hx : x < (I.P_J i).graph.n) (hy : y < (I.P_J i).graph.n) :
    Nonempty ((I.P_J i).graph.adj.Walk x y) := by
  rcases I.hcompact i with ⟨hports_all, hclique⟩ | ⟨hconn, _⟩
  · by_cases hxy : x = y
    · subst hxy; exact ⟨.nil⟩
    · obtain ⟨px, hpx, rfl⟩ := hports_all x hx
      obtain ⟨py, hpy, rfl⟩ := hports_all y hy
      have hne : px ≠ py := fun h => hxy (congrArg _ h)
      exact ⟨.cons (hclique px hpx py hpy hne) .nil⟩
  · obtain ⟨w⟩ := hconn.preconnected ⟨x, Finset.mem_range.mpr hx⟩ ⟨y, Finset.mem_range.mpr hy⟩
    exact ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩

/-- Truncating any walk in `(I.P_J i).graph.adj` from `x` to `h₀` (with `emb i h₀ ∈ I.cH.verts`)
at its first hit in `I.cH.verts` yields a `G_cap`-walk from `emb i x` to some `c₀ ∈ I.C` staying
inside `remVerts I i` and avoiding `I.C'`. -/
theorem remPiece_walk_to_C (I : LiftInput) {i : Fin I.k} (hrem : ¬ I.IsExteriorPiece i)
    {x h₀ : ℕ} (hx : x < (I.P_J i).graph.n) (hh₀ : I.A_J.emb i h₀ ∈ I.cH.verts)
    (w : (I.P_J i).graph.adj.Walk x h₀) :
    ∃ (c₀ : ℕ) (p : I.G_cap.adj.Walk (I.A_J.emb i x) c₀),
      (I.A_J.emb i x ∈ I.cH.verts → c₀ = I.A_J.emb i x) ∧
      (I.A_J.emb i x ∉ I.cH.verts → c₀ ∈ I.C) ∧
      (∀ z ∈ p.support, ∃ y ∈ w.support, I.A_J.emb i y = z) ∧
      (∀ z ∈ p.support, z ≠ c₀ → z ∉ I.cH.verts) ∧
      (∀ z ∈ p.support, z ∉ I.C') := by
  induction w with
  | @nil a =>
    refine ⟨I.A_J.emb i a, .nil, fun _ => rfl, fun h => (h hh₀).elim,
      fun z hz => by simp at hz; exact ⟨a, by simp, hz.symm⟩,
      fun z hz hne => by simp at hz; exact (hne hz).elim,
      fun z hz hC' => ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    have hge := (I.mem_C'_iff.mp hC').1
    have hlt := I.A_J.emb_lt i a hx
    omega
  | @cons a b _ hab rest ih =>
    by_cases ha : I.A_J.emb i a ∈ I.cH.verts
    · refine ⟨I.A_J.emb i a, .nil, fun _ => rfl, fun h => (h ha).elim,
        fun z hz => by simp at hz; exact ⟨a, List.mem_cons_self .., hz.symm⟩,
        fun z hz hne => by simp at hz; exact (hne hz).elim,
        fun z hz hC' => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      have hge := (I.mem_C'_iff.mp hC').1
      have hlt := I.A_J.emb_lt i a hx
      omega
    · have hb_lt : b < (I.P_J i).graph.n := ((I.P_J i).valid.adj_lt hab).2
      have hG_ab : I.G_cap.adj.Adj (I.A_J.emb i a) (I.A_J.emb i b) :=
        remPiece_adj_in_G_cap I hrem hab (Or.inl ha)
      have ha_noC' : I.A_J.emb i a ∉ I.C' := fun hC' => by
        have hge := (I.mem_C'_iff.mp hC').1
        have hlt := I.A_J.emb_lt i a hx; omega
      by_cases hb : I.A_J.emb i b ∈ I.cH.verts
      · have hbC : I.A_J.emb i b ∈ I.C := by
          by_contra hnotC
          rcases hG_ab with ⟨_, e, he, hj⟩
          have ⟨h1, h2⟩ := I.cH_interior_not_in_G_cap_edge hb hnotC he
          rcases hj with ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact h2 h2'
          · exact h1 h1'
        have hb_noC' : I.A_J.emb i b ∉ I.C' := fun hC' => by
          have hge := (I.mem_C'_iff.mp hC').1
          have hlt := I.A_J.emb_lt i b hb_lt; omega
        refine ⟨I.A_J.emb i b, .cons hG_ab .nil, fun h => (ha h).elim, fun _ => hbC,
          fun z hz => ?_, fun z hz hne => ?_, fun z hz => ?_⟩
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact ⟨a, List.mem_cons_self .., rfl⟩
          · exact ⟨b, List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support rest), rfl⟩
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl; exact ha; exact (hne rfl).elim
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl; exact ha_noC'; exact hb_noC'
      · obtain ⟨c₀, p, _, hc₀C, hpsupp, hpnotcH, hpnoC'⟩ := ih hb_lt hh₀
        refine ⟨c₀, .cons hG_ab p, fun h => (ha h).elim, fun _ => hc₀C hb,
          fun z hz => ?_, fun z hz hne => ?_, fun z hz => ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact ⟨a, List.mem_cons_self .., rfl⟩
          · obtain ⟨y, hy, rfl⟩ := hpsupp z hz'
            exact ⟨y, List.mem_cons_of_mem a hy, rfl⟩
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact ha
          · exact hpnotcH z hz' hne
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact ha_noC'
          · exact hpnoC' z hz'

/-- **Step 5:** Every marked exterior vertex `m ∈ M.V_ext` connects to some
society vertex `c₀ ∈ I.C` by a walk in `M.E_ext` staying entirely inside `IsMark I M`. -/
public theorem marks_connected_to_C (I : LiftInput) (M : MixedCylinder I)
    {m : ℕ} (hmV : m ∈ M.V_ext) (hm : IsMark I M m) :
    ∃ c₀ ∈ I.C, ∃ q : M.E_ext.Walk m c₀, ∀ x ∈ q.support, IsMark I M x := by
  have hfrom_rem : ∀ (i : Fin I.k), ¬ I.IsExteriorPiece i →
      ∀ (u : ℕ), u ∈ M.V_ext → u ∈ remVerts I i →
      ∃ c₀ ∈ I.C, ∃ q : M.E_ext.Walk u c₀, ∀ x ∈ q.support, IsMark I M x := by
    intro i hrem u huV hu_rem
    rcases hu_rem with ⟨xu, hxu, rfl⟩
    by_cases huC : I.A_J.emb i xu ∈ I.C
    · exact ⟨I.A_J.emb i xu, huC, .nil, fun x hx => by simp at hx; subst hx; exact Or.inl huC⟩
    · have hu_not_cH : I.A_J.emb i xu ∉ I.cH.verts := fun hcH =>
        huC (M.hRM_cH_cap _ hcH (Finset.mem_sdiff.mp huV).1)
      obtain ⟨h₀, hh₀_lt, hh₀_cH⟩ := remPiece_meets_cH I hrem
      obtain ⟨w⟩ := remPiece_connected I i hxu hh₀_lt
      obtain ⟨c₀, p, _, hc₀C, hpsupp, _, hpnoC'⟩ := remPiece_walk_to_C I hrem hxu hh₀_cH w
      have hc₀C' : c₀ ∈ I.C := hc₀C hu_not_cH
      obtain ⟨_, _, _, _, hC_sub, _, _, _, _⟩ := M.D_ext.f_in_some I.C rfl
      obtain ⟨q, hq⟩ := shortcut_G_cap_walk_to_E_ext I M huV (hC_sub c₀ hc₀C') p hpnoC'
      refine ⟨c₀, hc₀C', q, fun z hz => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hpsupp z (hq z hz).1
      have hylt : y < (I.P_J i).graph.n := by
        cases w with
        | nil => simp at hy; subst hy; exact hxu
        | cons hadj _ =>
          -- Every vertex of `w.support` has `< n`!
          have hsupp_lt : ∀ {a b : ℕ} (ww : (I.P_J i).graph.adj.Walk a b),
              a < (I.P_J i).graph.n → ∀ t ∈ ww.support, t < (I.P_J i).graph.n := by
            intro a b ww
            induction ww with
            | nil => intro ha t ht; simp at ht; exact ht ▸ ha
            | cons hadj' _ ihw =>
              intro ha t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact ha
              · exact ihw (((I.P_J i).valid.adj_lt hadj').2) t ht'
          exact hsupp_lt _ hxu y hy
      exact Or.inr (Or.inl ⟨i, hrem, y, hylt, rfl⟩)
  rcases hm with hmC | ⟨i, hrem, hm_rem⟩ | ⟨idx, hidx_ne, hm_port, i, hrem, hmeets⟩
  · exact ⟨m, hmC, .nil, fun x hx => by simp at hx; subst hx; exact Or.inl hmC⟩
  · exact hfrom_rem i hrem m hmV hm_rem
  · -- `m ∈ c.ports` for non-vortex cell `c = M.R_M.cells[idx]` meeting remaining piece `i`.
    let c := M.R_M.cells[idx]
    -- Find a vertex `w0 ∈ c.verts ∩ remVerts I i`:
    have hex_w0 : ∃ w0 ∈ c.verts, w0 ∈ remVerts I i := by
      rcases hmeets with ⟨j, hj_e, hj_lt, f, hf⟩ | ⟨w0, hw0v, hw0r, _⟩
      · have hjm : j < I.M_graph.m :=
          (M.hRM_rend.2.2.2.2.2.2.2.1 c (List.getElem_mem idx.2) j hj_e).1
        have h1v := (M.hRM_rend.2.2.2.2.2.2.2.1 c (List.getElem_mem idx.2) j hj_e).2.1
        have he_eq := I.M_graph_edge_of_lt_kept ⟨j, hjm⟩ hj_lt
        have hf_eq := I.A_J.pieceEdge_eq i f
        have hvalid := (I.P_J i).valid _ (List.getElem_mem f.2)
        have hfst : (I.M_graph.edge ⟨j, hjm⟩).1 = I.A_J.emb i ((I.P_J i).graph.edge f).1 := by
          have he_eq' : I.M_graph.edge ⟨j, hjm⟩ = I.J.edge ((mKeptEdgeList I)[j]'hj_lt) := he_eq
          rw [he_eq', ← hf]; exact congrArg Prod.fst hf_eq
        exact ⟨(I.M_graph.edge ⟨j, hjm⟩).1, h1v, ((I.P_J i).graph.edge f).1, hvalid.1, hfst.symm⟩
      · exact ⟨w0, hw0v, hw0r⟩
    obtain ⟨w0, hw0_c, x0, hx0_lt, rfl⟩ := hex_w0
    by_cases hw0_V : I.A_J.emb i x0 ∈ M.V_ext
    · have hw0_port : I.A_J.emb i x0 ∈ c.ports :=
        M.hRM_rend.2.2.2.2.2.2.2.2.2.2.1 c (List.getElem_mem idx.2) _ hw0_c
          ((M.hRM_nodes _).mpr hw0_V)
      obtain ⟨c₀, hc₀C, q, hq⟩ := hfrom_rem i hrem _ hw0_V ⟨x0, hx0_lt, rfl⟩
      by_cases hmw0 : m = I.A_J.emb i x0
      · subst hmw0; exact ⟨c₀, hc₀C, q, hq⟩
      · have hE : M.E_ext.Adj m (I.A_J.emb i x0) :=
          ⟨hmV, hw0_V, M.hRM_ord_clique idx hidx_ne m hm_port _ hw0_port hmw0⟩
        refine ⟨c₀, hc₀C, .cons hE q, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inr (Or.inr ⟨idx, hidx_ne, hm_port, i, hrem, hmeets⟩)
        · exact hq z hz'
    · -- `w0 ∉ M.V_ext` and `w0 ∈ c.verts`: follow a `P_J i`-walk from `w0` to `c₀ ∈ I.C` and hit
      -- its FIRST vertex `x₁ ∈ M.V_ext`; `x₁` must lie in `c.ports ∩ remVerts I i`!
      have hw0_not_cH : I.A_J.emb i x0 ∉ I.cH.verts := by
        intro hcH
        have hv_disj := M.hRM_rend.2.2.2.2.2.2.2.2.2.2.2 idx ⟨M.R_M.center, M.hRM_cyl.1⟩
          (fun h => hidx_ne (congrArg Fin.val h)) (I.A_J.emb i x0) hw0_c
          (by simpa [M.hRM_vortex.2.1] using hcH)
        exact hw0_V ((M.hRM_nodes _).mp hv_disj)
      obtain ⟨h₀, hh₀_lt, hh₀_cH⟩ := remPiece_meets_cH I hrem
      obtain ⟨w⟩ := remPiece_connected I i hx0_lt hh₀_lt
      obtain ⟨c₀, p, _, hc₀C, hpsupp, hpnotcH, hpnoC'⟩ := remPiece_walk_to_C I hrem hx0_lt hh₀_cH w
      have hc₀C' : c₀ ∈ I.C := hc₀C hw0_not_cH
      obtain ⟨_, _, _, _, hC_sub, _, _, _, _⟩ := M.D_ext.f_in_some I.C rfl
      -- Find first vertex `x₁ ∈ M.V_ext` on `p`; every vertex before `x₁` stays in `c.verts \ M.V_ext`,
      -- so `x₁ ∈ c.verts ∩ M.V_ext = c.ports`!
      have hfirst_c : ∀ (a b_end : ℕ) (r : I.G_cap.adj.Walk a b_end),
          b_end ∈ M.V_ext → a ∈ c.verts → a ∉ M.V_ext →
          (∀ z ∈ r.support, z ≠ b_end → z ∉ I.cH.verts) →
          (∀ z ∈ r.support, ∃ y ∈ w.support, I.A_J.emb i y = z) →
          ∃ x₁ ∈ c.ports, x₁ ∈ M.V_ext ∧ x₁ ∈ remVerts I i := by
        intro a b_end r
        induction r with
        | nil => intro hbV _ haV _ _; exact (haV hbV).elim
        | @cons a b _ hab tl ihr =>
          intro hb_endV ha_c haV hnotcH hrem_s
          have ha_r := hrem_s a (List.mem_cons_self ..)
          have hb_r := hrem_s b (List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support tl))
          have hM_ab : I.M_graph.adj.Adj a b := by
            rcases hab with ⟨hne, e, he, hj⟩
            have ha_noΩ : a ∉ I.Ω := fun h => haV (M.D_ext.hΩ_sub a h)
            have ha_noC : a ∉ I.C := fun h => haV (hC_sub a h)
            have ha_noC' : a ∉ I.C' := by
              obtain ⟨y, _, rfl⟩ := ha_r
              have hylt : y < (I.P_J i).graph.n := by
                have hsupp_lt : ∀ {u1 u2 : ℕ} (ww : (I.P_J i).graph.adj.Walk u1 u2),
                    u1 < (I.P_J i).graph.n → ∀ t ∈ ww.support, t < (I.P_J i).graph.n := by
                  intro u1 u2 ww; induction ww with
                  | nil => intro hu t ht; simp at ht; exact ht ▸ hu
                  | cons hadj' _ ihw =>
                    intro hu t ht; rcases List.mem_cons.mp ht with rfl | ht'
                    · exact hu
                    · exact ihw (((I.P_J i).valid.adj_lt hadj').2) t ht'
                exact hsupp_lt w hx0_lt y ‹_›
              intro hC'; have hge := (I.mem_C'_iff.mp hC').1
              have := I.A_J.emb_lt i y hylt; omega
            have ha_not_in_list : ∀ L : List (ℕ × ℕ),
                (∀ p ∈ L, (p.1 ∈ I.Ω ∨ p.1 ∈ I.C ∨ p.1 ∈ I.C') ∧ (p.2 ∈ I.Ω ∨ p.2 ∈ I.C ∨ p.2 ∈ I.C')) →
                e ∉ L := by
              intro L hL heL
              obtain ⟨h1, h2⟩ := hL e heL
              rcases hj with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · rcases h1 with h | h | h; exact ha_noΩ h; exact ha_noC h; exact ha_noC' h
              · rcases h2 with h | h | h; exact ha_noΩ h; exact ha_noC h; exact ha_noC' h
            have he_M : e ∈ I.M_graph.edges := by
              change e ∈ (assemble I.C_cap_graph I.portsExt I.PGext).edges at he
              change e ∈ (assemble I.C_M_graph I.portsExt I.PGext).edges
              simp only [assemble, List.mem_append] at he ⊢
              rcases he with hctx | hpiece
              · left
                simp only [LiftInput.C_cap_graph, List.mem_append] at hctx
                have hnot_Ω : e ∉ I.ΩRimEdges := ha_not_in_list _ fun p hp => by
                  simp only [LiftInput.ΩRimEdges, List.mem_map, List.mem_finRange, true_and] at hp
                  obtain ⟨t, rfl⟩ := hp
                  exact ⟨Or.inl (List.getElem_mem t.2), Or.inl (List.getElem_mem _)⟩
                have hnot_C : e ∉ I.CRimEdges := ha_not_in_list _ fun p hp => by
                  simp only [LiftInput.CRimEdges, List.mem_map, List.mem_finRange, true_and] at hp
                  obtain ⟨r0, rfl⟩ := hp
                  exact ⟨Or.inr (Or.inl (List.getElem_mem r0.2)), Or.inr (Or.inl (List.getElem_mem _))⟩
                have hnot_C' : e ∉ I.C'RimEdges := ha_not_in_list _ fun p hp => by
                  simp only [LiftInput.C'RimEdges, List.mem_map, List.mem_finRange, true_and] at hp
                  obtain ⟨r0, rfl⟩ := hp
                  have hlt_m : (r0.1 + 1) % I.C.length < I.C.length :=
                    Nat.mod_lt _ (by have := I.four_le_Ω_and_C.2; omega)
                  exact ⟨Or.inr (Or.inr (I.mem_C'_iff.mpr ⟨by omega, by have := r0.2; omega⟩)),
                    Or.inr (Or.inr (I.mem_C'_iff.mpr ⟨by omega, by omega⟩))⟩
                have hnot_s1 : e ∉ I.spoke1Edges := ha_not_in_list _ fun p hp => by
                  simp only [LiftInput.spoke1Edges, List.mem_map, List.mem_finRange, true_and] at hp
                  obtain ⟨r0, rfl⟩ := hp
                  exact ⟨Or.inr (Or.inr (I.mem_C'_iff.mpr ⟨by omega, by have := r0.2; omega⟩)),
                    Or.inr (Or.inl (List.getElem_mem r0.2))⟩
                have hnot_s2 : e ∉ I.spoke2Edges := ha_not_in_list _ fun p hp => by
                  simp only [LiftInput.spoke2Edges, List.mem_map, List.mem_finRange, true_and] at hp
                  obtain ⟨r0, rfl⟩ := hp
                  exact ⟨Or.inr (Or.inr (I.mem_C'_iff.mpr ⟨by omega, by have := r0.2; omega⟩)),
                    Or.inr (Or.inl (List.getElem_mem _))⟩
                rcases hctx with ((((hkeep | h) | h) | h) | h) | h
                · simp only [LiftInput.capKeepEdges, List.mem_map, List.mem_filter,
                    List.mem_finRange, true_and] at hkeep
                  obtain ⟨eJ, heJ_cap, rfl⟩ := hkeep
                  rw [I.keepCapEdge_eq_true_iff] at heJ_cap
                  simp only [LiftInput.C_M_graph, LiftInput.mKeepEdges, List.mem_map,
                    List.mem_filter, List.mem_finRange, true_and]
                  exact ⟨eJ, (I.keepMEdge_eq_true_iff eJ).mpr heJ_cap.2, rfl⟩
                · exact (hnot_Ω h).elim
                · exact (hnot_C h).elim
                · exact (hnot_C' h).elim
                · exact (hnot_s1 h).elim
                · exact (hnot_s2 h).elim
              · right; exact hpiece
            exact ⟨hne, e, he_M, hj⟩
          have hb_c : b ∈ c.verts := by
            rcases hM_ab with ⟨_, e, he, hj⟩
            obtain ⟨j, hjm, hje⟩ := List.mem_iff_getElem.mp he
            obtain ⟨idx', hj_in, _⟩ := M.hRM_rend.2.2.2.2.2.2.2.2.1 j hjm
            obtain ⟨_, hv1, hv2⟩ := M.hRM_rend.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx'.2) j hj_in
            have hje' : I.M_graph.edge ⟨j, hjm⟩ = e := hje
            have h1e : e.1 ∈ M.R_M.cells[idx'].verts := hje' ▸ hv1
            have h2e : e.2 ∈ M.R_M.cells[idx'].verts := hje' ▸ hv2
            have ha_in' : a ∈ M.R_M.cells[idx'].verts := by
              rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ h1e; exact h2 ▸ h2e
            have hb_in' : b ∈ M.R_M.cells[idx'].verts := by
              rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ h2e; exact h1 ▸ h1e
            have hidx_eq : idx' = idx := by
              by_contra hne
              exact haV ((M.hRM_nodes a).mp
                (M.hRM_rend.2.2.2.2.2.2.2.2.2.2.2 idx' idx hne a ha_in' ha_c))
            rw [hidx_eq] at hb_in'; exact hb_in'
          by_cases hbV : b ∈ M.V_ext
          · have hb_port : b ∈ c.ports :=
              M.hRM_rend.2.2.2.2.2.2.2.2.2.2.1 c (List.getElem_mem idx.2) b hb_c
                ((M.hRM_nodes b).mpr hbV)
            obtain ⟨y, hy, rfl⟩ := hb_r
            have hylt : y < (I.P_J i).graph.n := by
              have hsupp_lt : ∀ {u1 u2 : ℕ} (ww : (I.P_J i).graph.adj.Walk u1 u2),
                  u1 < (I.P_J i).graph.n → ∀ t ∈ ww.support, t < (I.P_J i).graph.n := by
                intro u1 u2 ww; induction ww with
                | nil => intro hu t ht; simp at ht; exact ht ▸ hu
                | cons hadj' _ ihw =>
                  intro hu t ht; rcases List.mem_cons.mp ht with rfl | ht'
                  · exact hu
                  · exact ihw (((I.P_J i).valid.adj_lt hadj').2) t ht'
              exact hsupp_lt w hx0_lt y hy
            exact ⟨I.A_J.emb i y, hb_port, hbV, y, hylt, rfl⟩
          · exact ihr hb_endV hb_c hbV (fun z hz => hnotcH z (List.mem_cons_of_mem a hz))
              (fun z hz => hrem_s z (List.mem_cons_of_mem a hz))
      obtain ⟨x₁, hx₁_port, hx₁V, hx₁_rem⟩ := hfirst_c _ c₀ p (hC_sub c₀ hc₀C') hw0_c hw0_V hpnotcH hpsupp
      obtain ⟨c₁, hc₁C, q, hq⟩ := hfrom_rem i hrem x₁ hx₁V hx₁_rem
      by_cases hmx₁ : m = x₁
      · subst hmx₁; exact ⟨c₁, hc₁C, q, hq⟩
      · have hE : M.E_ext.Adj m x₁ :=
          ⟨hmV, hx₁V, M.hRM_ord_clique idx hidx_ne m hm_port x₁ hx₁_port hmx₁⟩
        refine ⟨c₁, hc₁C, .cons hE q, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inr (Or.inr ⟨idx, hidx_ne, hm_port, i, hrem, hmeets⟩)
        · exact hq z hz'

end

public section

end

end MinorDecomp

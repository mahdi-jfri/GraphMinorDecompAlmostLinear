module

public import MinorDecomp.Nest.Lemma108LiftTx
public import MinorDecomp.Nest.Lemma108Fan
import MinorDecomp.Wram.FastArithHook

/-!
# Lifting child fans to the parent

Part of the derivation of `DiskSplitHyp` from `Lemma108Statement` (Lemma 10.8).
A fan of a child lifts to a fan of the parent (`Lemma108Out.lift_fan`).

* The union of the fan agrees with its radial paths outside the last child cycle, so it is supported
  at the last child cycle (`TracedMap.sub_supported`). Its extension by the legs is a subgraph of
  the parent that agrees with the parent radial paths (`Lemma108Out.extend_sub`), and it is the
  union of the lifted fan.
* A path of the fan union that starts in the connected set or on a tail stays there, and a path
  that starts on a path stays on that path: an edge of the union with one end in one of these
  parts has both ends in it (`Path.verts_closed`). So the prefix of a radial path used by a path
  lies on that path, and the paths form a supported child linkage, which lifts by the legs.
* The connected set lifts to its image together with the leg of its blue radial path, and each tail
  to its image followed by the leg of its red radial path, backwards.
* The break: a parent society vertex that is the end of the parent radial path of a child radial
  path takes the side of that child society vertex. Every other blue society vertex is put on the
  discarded side. Every other red society vertex `r` takes the side of a mapped red society vertex
  `R` with no mapped society vertex between `r` and `R`, so a path crosses a pair at `r` exactly
  when it crosses the pair at `R` (`Crosses.left_iff_of_gap`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Paths -/

/-- The prefix of a path through its first vertex on a cycle is a path. -/
theorem firstContactPrefix_isPathIn {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) (C : Cycle) : (firstContactPrefix P C).IsPathIn G V E := by
  obtain ⟨hne, hnd, hlen, hV, hE⟩ := hP
  have hg : ∀ j, j < P.verts.findIdx (fun v => decide (v ∈ C.verts)) + 1 →
      (P.verts.take (P.verts.findIdx (fun v => decide (v ∈ C.verts)) + 1)).getD j 0 =
        P.verts.getD j 0 := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, hj]
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_, fun v hv => hV v (List.mem_of_mem_take hv),
    ?_⟩
  · intro h
    simp only [firstContactPrefix, List.take_eq_nil_iff] at h
    rcases h with h | h
    · wr_omega
    · exact hne h
  · simp only [firstContactPrefix, List.length_take]
    wr_omega
  · rintro ⟨i, hi⟩
    simp only [firstContactPrefix, List.length_take] at hi
    obtain ⟨h1, h2, h3⟩ := hE ⟨i, by wr_omega⟩
    simp only [Fin.getElem_fin] at h1 h2 h3
    simp only [firstContactPrefix, Fin.getElem_fin, List.getElem_take]
    refine ⟨h1, h2, ?_⟩
    rw [hg i (by wr_omega), hg (i + 1) (by wr_omega)]
    exact h3

/-- An edge of a path has both ends on the path. -/
theorem Path.edge_ends_mem {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E)
    {e : ℕ} (he : e ∈ P.edges) :
    ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ P.verts ∧ (G.edge ⟨e, h⟩).2 ∈ P.verts := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  have hlen := hP.2.2.1
  obtain ⟨h1, -, hJ⟩ := hP.2.2.2.2 ⟨i, hi⟩
  simp only [Fin.getElem_fin] at h1 hJ
  refine ⟨h1, ?_⟩
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hJ
  rcases hJ with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]; exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  · rw [ha, hb]; exact ⟨List.getElem_mem _, List.getElem_mem _⟩

/-- **A path stays in a closed set.** If every edge of `F` with an end in `X` has both ends in
`X`, a path with edges in `F` that starts in `X` lies in `X`. -/
theorem Path.verts_closed {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E)
    {X F : Set ℕ} (hF : ∀ e ∈ P.edges, e ∈ F)
    (hcl : ∀ e ∈ F, ∀ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ X ∨ (G.edge ⟨e, h⟩).2 ∈ X →
      (G.edge ⟨e, h⟩).1 ∈ X ∧ (G.edge ⟨e, h⟩).2 ∈ X)
    (h0 : P.first ∈ X) : ∀ v ∈ P.verts, v ∈ X := by
  obtain ⟨hne, -, hlen, -, hE⟩ := hP
  have key : ∀ i (hi : i < P.verts.length), P.verts[i] ∈ X := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [← Path.first_eq_getElem_zero hi]
      exact h0
    | succ i ih =>
      intro hi
      obtain ⟨hlt, hmem, hJ⟩ := hE ⟨i, by wr_omega⟩
      simp only [Fin.getElem_fin] at hlt hJ
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hJ
      have hc := hcl _ (hF _ (List.getElem_mem _)) hlt
      have hi' := ih (by wr_omega)
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2] at hc
        exact (hc (Or.inl hi')).2
      · simp only [h1, h2] at hc
        exact (hc (Or.inr hi')).1
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact key i hi

/-- The image of a path of a child is a path of the host graph. -/
theorem SocietyEmbed.embed_isPathIn {Sc : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed Sc G V E Ω) {P : Path} {W F W' F' : Set ℕ}
    (hP : P.IsPathIn Sc.graph W F) (hW : ∀ v ∈ P.verts, v < Sc.graph.n)
    (hW' : ∀ v ∈ P.verts, emb.vEmb v ∈ W') (hF' : ∀ e ∈ P.edges, emb.eEmb e ∈ F') :
    (P.embed emb.vEmb emb.eEmb).IsPathIn G W' F' := by
  obtain ⟨hne, hnd, hlen, hV, hE⟩ := hP
  refine ⟨by simpa [Path.embed] using hne, ?_, by simp [Path.embed, hlen], ?_, ?_⟩
  · exact hnd.map_on fun a ha b hb hab => emb.hv_inj (hW a ha) (hW b hb) hab
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact hW' a ha
  · rintro ⟨i, hi⟩
    simp only [Path.embed, List.length_map] at hi
    obtain ⟨h1, -, hJ⟩ := hE ⟨i, hi⟩
    simp only [Fin.getElem_fin] at h1 hJ
    have hg : ∀ j, j < P.verts.length →
        (P.verts.map emb.vEmb).getD j 0 = emb.vEmb (P.verts.getD j 0) := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
        List.getElem_map]
    simp only [Path.embed, Fin.getElem_fin, List.getElem_map]
    refine ⟨emb.he_lt _ h1, hF' _ (List.getElem_mem _), ?_⟩
    rw [emb.he_ends _ h1, hg i (by wr_omega), hg (i + 1) (by wr_omega)]
    rcases hJ with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨by rw [ha], by rw [hb]⟩
    · exact Or.inr ⟨by rw [ha], by rw [hb]⟩

/-- A walk inside a set with edges in `E` gives a path with vertices in the set and edges in
`E`. -/
theorem WalkIn.exists_path {G : Graph} {E V : Set ℕ} {a b : ℕ}
    (h : WalkIn (G.keepEdges E).adj V a b) :
    ∃ P : Path, P.IsPathIn G V E ∧ P.first = a ∧ P.last = b := by
  classical
  obtain ⟨w, hw⟩ := h
  obtain ⟨P, hP, -, h1, h2⟩ := walk_to_pathE w.bypass w.bypass_isPath
    (fun y hy => hw y (w.support_bypass_subset_support hy))
  exact ⟨P, hP, h1, h2⟩

/-- The ends of a path whose edges lie in `E` are joined inside the path. -/
theorem Path.walkIn_ends {G : Graph} {V E' E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E')
    (hE : ∀ e ∈ P.edges, e ∈ E) {v : ℕ} (hv : v ∈ P.verts) :
    WalkIn (G.keepEdges E).adj {w | w ∈ P.verts} v P.last := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hl : P.last = P.verts[P.verts.length - 1]'(by wr_omega) := by
    unfold Path.last
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by wr_omega)]
    rfl
  rw [hl]
  exact Path.walkIn_keepEdges hP hE i _ hi (by wr_omega)

theorem firstContactPrefix_first (P : Path) (C : Cycle) :
    (firstContactPrefix P C).first = P.first := by
  unfold firstContactPrefix Path.first
  dsimp only
  generalize P.verts.findIdx _ = a
  cases P.verts with
  | nil => simp
  | cons y ys => simp

theorem Path.embed_last {P : Path} (h : P.verts ≠ []) (vEmb eEmb : ℕ → ℕ) :
    (P.embed vEmb eEmb).last = vEmb P.last := by
  unfold Path.embed Path.last
  dsimp only
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_map]
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr h)
  rw [ha]
  rfl

/-! ## The union of a fan -/

theorem Path.mem_append3_verts_iff {P₁ P₂ P₃ : Path} (h1 : P₁.verts ≠ []) (h2 : P₂.verts ≠ [])
    (h3 : P₃.verts ≠ []) (j1 : P₁.last = P₂.first) (j2 : P₂.last = P₃.first) (v : ℕ) :
    v ∈ ((P₁.append P₂).append P₃).verts ↔ v ∈ P₁.verts ∨ v ∈ P₂.verts ∨ v ∈ P₃.verts := by
  have h12 : (P₁.append P₂).verts ≠ [] := by simp [Path.append, h1]
  rw [Path.mem_append_verts_iff h12 h3 (by rw [Path.append_last h1 h2 j1, j2]),
    Path.mem_append_verts_iff h1 h2 j1, or_assoc]

theorem legAt_fin {n : ℕ} (legs : Fin n → Path) (k : Fin n) : legAt legs k.1 = legs k := by
  simp [legAt]

namespace FanWitness

variable {S : Society} {t B x' : ℕ} {cy : BankedCylinder S t} (fw : FanWitness S cy B x')

/-- The union of a fan: its set with the edges of the set, its paths, its tails, and the
attachment edges (the subgraph `H_fan` of `FanWitness.hunion_agree`). -/
def union : Subgraph where
  verts := {v | v ∈ fw.srcSet ∨ (∃ i : Fin x', v ∈ (fw.rails i).verts) ∨
    (∃ j : Fin (2 * B - 1), v ∈ (fw.tails j).verts)}
  edges := {e | ∃ _h : e < S.graph.m, e ∈ fw.srcEdges ∨ (∃ i : Fin x', e ∈ (fw.rails i).edges) ∨
    (∃ j : Fin (2 * B - 1), e ∈ (fw.tails j).edges) ∨ (∃ j : Fin (2 * B - 1), e = fw.attach j)}

theorem union_sub : fw.union.IsSubgraphOf S.graph := by
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · rcases hv with hv | ⟨i, hv⟩ | ⟨j, hv⟩
    · exact fw.hsrc_sub v hv
    · exact (fw.hrail_path i).2.2.2.1 v hv
    · exact (fw.htail_path j).2.2.2.1 v hv
  · obtain ⟨hlt, he | ⟨i, he⟩ | ⟨j, he⟩ | ⟨j, rfl⟩⟩ := he
    · obtain ⟨h, h1, h2⟩ := fw.hsrcE e he
      exact ⟨h, Or.inl h1, Or.inl h2⟩
    · obtain ⟨h, h1, h2⟩ := Path.edge_ends_mem (fw.hrail_path i) he
      exact ⟨h, Or.inr (Or.inl ⟨i, h1⟩), Or.inr (Or.inl ⟨i, h2⟩)⟩
    · obtain ⟨h, h1, h2⟩ := Path.edge_ends_mem (fw.htail_path j) he
      exact ⟨h, Or.inr (Or.inr ⟨j, h1⟩), Or.inr (Or.inr ⟨j, h2⟩)⟩
    · obtain ⟨h, a, ha, hJ⟩ := fw.hattach j
      have hf : (fw.tails j).first ∈ fw.union.verts :=
        Or.inr (Or.inr ⟨j, Path.first_mem_verts (fw.htail_path j).1⟩)
      refine ⟨h, ?_⟩
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨Or.inl ha, hf⟩
      · rw [h1, h2]; exact ⟨hf, Or.inl ha⟩

theorem union_agree (ht2 : 2 ≤ t) :
    fw.union.AgreesOn (raysOn cy.allRadials fw.usedRays) (cy.outerAt ⟨t - 2, by wr_omega⟩) := by
  have h := fw.hunion_agree ht2
  have e : unionPaths (fw.usedRays.toList.map cy.allRadials) =
      raysOn cy.allRadials fw.usedRays := by
    unfold unionPaths raysOn
    congr 1
    · ext v
      simp only [Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨P, ⟨k, hk, rfl⟩, hv⟩
        exact ⟨k, hk, hv⟩
      · rintro ⟨k, hk, hv⟩
        exact ⟨_, ⟨k, hk, rfl⟩, hv⟩
    · ext v
      simp only [Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨P, ⟨k, hk, rfl⟩, hv⟩
        exact ⟨k, hk, hv⟩
      · rintro ⟨k, hk, hv⟩
        exact ⟨_, ⟨k, hk, rfl⟩, hv⟩
  rw [← e]
  exact h

/-- **The union of a fan is supported at the last cycle**. -/
theorem union_supported (ht2 : 2 ≤ t) :
    SubgraphSupportedAt fw.union cy.allRadials fw.usedRays (cy.closedInnerAt ⟨t - 1, by wr_omega⟩)
      (cy.C ⟨t - 1, by wr_omega⟩) :=
  TracedMap.sub_supported cy.hCyl cy.isRays fw.union_sub (i := ⟨t - 2, by wr_omega⟩)
    (fw.union_agree ht2) (Fin.mk_le_mk.mpr (by wr_omega))

/-- The connected set and the tails. -/
def srcPart : Set ℕ := {v | v ∈ fw.srcSet ∨ ∃ j, v ∈ (fw.tails j).verts}

theorem not_rail_srcPart (i : Fin x') {v : ℕ} (hv : v ∈ (fw.rails i).verts) :
    v ∉ fw.srcPart := by
  rintro (h | ⟨j, h⟩)
  · exact fw.hsrc_off_rails i v hv h
  · exact Set.disjoint_left.mp (fw.htail_off_rails i j) hv h

/-- An edge of the union with an end in the set or on a tail has both ends there. -/
theorem srcPart_closed : ∀ e ∈ fw.union.edges, ∀ h : e < S.graph.m,
    (S.graph.edge ⟨e, h⟩).1 ∈ fw.srcPart ∨ (S.graph.edge ⟨e, h⟩).2 ∈ fw.srcPart →
    (S.graph.edge ⟨e, h⟩).1 ∈ fw.srcPart ∧ (S.graph.edge ⟨e, h⟩).2 ∈ fw.srcPart := by
  rintro e ⟨-, he | ⟨i, he⟩ | ⟨j, he⟩ | ⟨j, rfl⟩⟩ h hX
  · obtain ⟨_, h1, h2⟩ := fw.hsrcE e he
    exact ⟨Or.inl h1, Or.inl h2⟩
  · obtain ⟨_, h1, h2⟩ := Path.edge_ends_mem (fw.hrail_path i) he
    exfalso
    rcases hX with hX | hX
    · exact fw.not_rail_srcPart i h1 hX
    · exact fw.not_rail_srcPart i h2 hX
  · obtain ⟨_, h1, h2⟩ := Path.edge_ends_mem (fw.htail_path j) he
    exact ⟨Or.inr ⟨j, h1⟩, Or.inr ⟨j, h2⟩⟩
  · obtain ⟨_, a, ha, hJ⟩ := fw.hattach j
    have hf : (fw.tails j).first ∈ fw.srcPart :=
      Or.inr ⟨j, Path.first_mem_verts (fw.htail_path j).1⟩
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨Or.inl ha, hf⟩
    · rw [h1, h2]; exact ⟨hf, Or.inl ha⟩

/-- An edge of the union with an end on path `i` has both ends on it. -/
theorem rail_closed (i : Fin x') : ∀ e ∈ fw.union.edges, ∀ h : e < S.graph.m,
    (S.graph.edge ⟨e, h⟩).1 ∈ (fw.rails i).verts ∨ (S.graph.edge ⟨e, h⟩).2 ∈ (fw.rails i).verts →
    (S.graph.edge ⟨e, h⟩).1 ∈ (fw.rails i).verts ∧
      (S.graph.edge ⟨e, h⟩).2 ∈ (fw.rails i).verts := by
  rintro e ⟨-, he | ⟨i', he⟩ | ⟨j, he⟩ | ⟨j, rfl⟩⟩ h hX
  · obtain ⟨_, h1, h2⟩ := fw.hsrcE e he
    exfalso
    rcases hX with hX | hX
    · exact fw.hsrc_off_rails i _ hX h1
    · exact fw.hsrc_off_rails i _ hX h2
  · obtain ⟨_, h1, h2⟩ := Path.edge_ends_mem (fw.hrail_path i') he
    by_cases hii : i' = i
    · subst hii
      exact ⟨h1, h2⟩
    · exfalso
      rcases hX with hX | hX
      · exact Set.disjoint_left.mp (fw.hrail_disj i' i hii) h1 hX
      · exact Set.disjoint_left.mp (fw.hrail_disj i' i hii) h2 hX
  · obtain ⟨_, h1, h2⟩ := Path.edge_ends_mem (fw.htail_path j) he
    exfalso
    rcases hX with hX | hX
    · exact Set.disjoint_left.mp (fw.htail_off_rails i j) hX h1
    · exact Set.disjoint_left.mp (fw.htail_off_rails i j) hX h2
  · obtain ⟨_, a, ha, hJ⟩ := fw.hattach j
    have hf := Path.first_mem_verts (fw.htail_path j).1
    exfalso
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hX <;> rcases hX with hX | hX
    · exact fw.hsrc_off_rails i _ hX ha
    · exact Set.disjoint_left.mp (fw.htail_off_rails i j) hX hf
    · exact Set.disjoint_left.mp (fw.htail_off_rails i j) hX hf
    · exact fw.hsrc_off_rails i _ hX ha

/-- **The prefix of a used radial path stays in a closed part of the union that contains its end.**
-/
theorem prefix_in (ht2 : 2 ≤ t) {X : Set ℕ}
    (hcl : ∀ e ∈ fw.union.edges, ∀ h : e < S.graph.m,
      (S.graph.edge ⟨e, h⟩).1 ∈ X ∨ (S.graph.edge ⟨e, h⟩).2 ∈ X →
      (S.graph.edge ⟨e, h⟩).1 ∈ X ∧ (S.graph.edge ⟨e, h⟩).2 ∈ X)
    {k : Fin t} (hk : k ∈ fw.usedRays) (h0 : (cy.allRadials k).first ∈ X) :
    ∀ v ∈ (firstContactPrefix (cy.allRadials k) (cy.C ⟨t - 1, by wr_omega⟩)).verts, v ∈ X :=
  Path.verts_closed (firstContactPrefix_isPathIn (cy.isRays.isPath k) _)
    (fun e he => ((fw.union_supported ht2).2.2 k hk).2 e he) hcl
    (by rw [firstContactPrefix_first]; exact h0)

/-- **A used radial path is the radial path of the blue end, of a tail, or of a path end**: its end
is a society vertex of the union. -/
theorem used_cases (ht2 : 2 ≤ t) {k : Fin t} (hk : k ∈ fw.usedRays) :
    (cy.allRadials k).first = (cy.blue fw.blueIdx).first ∨
      (∃ j, (cy.allRadials k).first = (cy.red (fw.tailRed j)).first) ∨
      (∃ i, (cy.allRadials k).first = (cy.red (fw.railRed i)).first) ∨
      (∃ i, (cy.allRadials k).first = (cy.blue (fw.railBlue i)).first) := by
  have hv : (cy.allRadials k).first ∈ fw.union.verts :=
    ((fw.union_supported ht2).2.2 k hk).1 _ (by
      rw [← firstContactPrefix_first (cy.allRadials k) (cy.C ⟨t - 1, by wr_omega⟩)]
      exact Path.first_mem_verts (firstContactPrefix_isPathIn (cy.isRays.isPath k) _).1)
  have hs : (cy.allRadials k).first ∈ S.sites :=
    cy.isRays.2.2.subset _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  rcases hv with hv | ⟨i, hv⟩ | ⟨j, hv⟩
  · exact Or.inl (fw.hsrc_sites _ hv hs)
  · rcases Path.mem_verts_cases hv with h | h | h
    · exact Or.inr (Or.inr (Or.inr ⟨i, h.trans (fw.hrail_ends i).1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨i, h.trans (fw.hrail_ends i).2⟩))
    · exact absurd hs (fw.hrail_proper i _ h)
  · exact Or.inr (Or.inl ⟨j, (fw.htail_sites j _ hv hs).trans (fw.htail_end j)⟩)

/-- An edge of the union with an end on path `i` is an edge of path `i`. -/
theorem union_edge_rail (i : Fin x') {e : ℕ} (he : e ∈ fw.union.edges) (h : e < S.graph.m)
    (hX : (S.graph.edge ⟨e, h⟩).1 ∈ (fw.rails i).verts) : e ∈ (fw.rails i).edges := by
  obtain ⟨-, he | ⟨i', he⟩ | ⟨j, he⟩ | ⟨j, rfl⟩⟩ := he
  · obtain ⟨_, h1, -⟩ := fw.hsrcE e he
    exact absurd h1 (fw.hsrc_off_rails i _ hX)
  · obtain ⟨_, h1, -⟩ := Path.edge_ends_mem (fw.hrail_path i') he
    by_cases hii : i' = i
    · exact hii ▸ he
    · exact absurd hX (Set.disjoint_left.mp (fw.hrail_disj i' i hii) h1)
  · obtain ⟨_, h1, -⟩ := Path.edge_ends_mem (fw.htail_path j) he
    exact absurd hX (Set.disjoint_right.mp (fw.htail_off_rails i j) h1)
  · obtain ⟨_, a, ha, hJ⟩ := fw.hattach j
    have hf := Path.first_mem_verts (fw.htail_path j).1
    rcases hJ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at hX
    · exact absurd ha (fw.hsrc_off_rails i _ hX)
    · exact absurd hX (Set.disjoint_right.mp (fw.htail_off_rails i j) hf)

/-- The pairs of the paths: the blue end, then the red end. -/
def railPairs : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin x' => (t / 2 + (fw.railBlue i).1, (fw.railRed i).1)

theorem mem_railRays {ρ : Path} : ρ ∈ selectedRays cy.allRadials fw.railPairs ↔
    ∃ i, ρ = cy.blue (fw.railBlue i) ∨ ρ = cy.red (fw.railRed i) := by
  have he := cy.ht_even
  rw [mem_selectedRays_iff]
  constructor
  · rintro ⟨q, hq, h, hρ⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    refine ⟨i, ?_⟩
    rcases hρ with hρ | hρ
    · left; rw [hρ]; exact cy.allRadials_blue _
    · right; rw [hρ]; exact cy.allRadials_red _
  · rintro ⟨i, hρ⟩
    have h1 := (fw.railBlue i).2
    have h2 := (fw.railRed i).2
    refine ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ⟨by dsimp only; wr_omega, by dsimp only; wr_omega⟩, ?_⟩
    rcases hρ with rfl | rfl
    · left; exact (cy.allRadials_blue _).symm
    · right; exact (cy.allRadials_red _).symm

/-- **The paths are supported at the last cycle on their own radial paths.** A used radial path of
another kind has its prefix in the set and the tails, which miss the paths, and the prefix of a
radial path used by a path stays on that path. -/
theorem rails_supported (ht2 : 2 ≤ t) :
    IsSupportedAt (List.ofFn fw.rails) (selectedRays cy.allRadials fw.railPairs)
      (cy.closedInnerAt ⟨t - 1, by wr_omega⟩) (cy.C ⟨t - 1, by wr_omega⟩) := by
  have he := cy.ht_even
  have hsupp := fw.union_supported ht2
  have hpath : ∀ k : Fin t,
      (firstContactPrefix (cy.allRadials k) (cy.C ⟨t - 1, by wr_omega⟩)).IsPathIn S.graph
        {v | v < S.graph.n} {e | e < S.graph.m} :=
    fun k => firstContactPrefix_isPathIn (cy.isRays.isPath k) _
  have hcase : ∀ k ∈ fw.usedRays,
      (∀ v ∈ (firstContactPrefix (cy.allRadials k) (cy.C ⟨t - 1, by wr_omega⟩)).verts,
        v ∈ fw.srcPart) ∨ cy.allRadials k ∈ selectedRays cy.allRadials fw.railPairs := by
    intro k hk
    rcases fw.used_cases ht2 hk with h | ⟨j, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
    · left
      exact fw.prefix_in ht2 fw.srcPart_closed hk (h ▸ Or.inl fw.hblue_mem)
    · left
      refine fw.prefix_in ht2 fw.srcPart_closed hk ?_
      rw [h, ← fw.htail_end j]
      exact Or.inr ⟨j, Path.last_mem_verts (fw.htail_path j).1⟩
    · right
      have hk' : k = ⟨(fw.railRed i).1, by have := (fw.railRed i).2; wr_omega⟩ :=
        cy.isRays.first_injective (h.trans (by rw [cy.allRadials_red]))
      rw [hk', cy.allRadials_red]
      exact fw.mem_railRays.mpr ⟨i, Or.inr rfl⟩
    · right
      have hk' : k = ⟨t / 2 + (fw.railBlue i).1, by have := (fw.railBlue i).2; wr_omega⟩ :=
        cy.isRays.first_injective (h.trans (by rw [cy.allRadials_blue]))
      rw [hk', cy.allRadials_blue]
      exact fw.mem_railRays.mpr ⟨i, Or.inl rfl⟩
  -- The prefix of a radial path used by a path lies on that path.
  have hrail : ∀ ρ ∈ selectedRays cy.allRadials fw.railPairs, ∃ i, ∃ k ∈ fw.usedRays,
      ρ = cy.allRadials k ∧
      ∀ v ∈ (firstContactPrefix ρ (cy.C ⟨t - 1, by wr_omega⟩)).verts, v ∈ (fw.rails i).verts := by
    intro ρ hρ
    obtain ⟨i, hρ | hρ⟩ := fw.mem_railRays.mp hρ
    · refine ⟨i, _, fw.hused_rail_b i, hρ.trans (cy.allRadials_blue _).symm, ?_⟩
      rw [hρ, ← cy.allRadials_blue]
      refine fw.prefix_in ht2 (X := {v | v ∈ (fw.rails i).verts}) (fw.rail_closed i) (fw.hused_rail_b i) ?_
      rw [cy.allRadials_blue, ← (fw.hrail_ends i).1]
      exact Path.first_mem_verts (fw.hrail_path i).1
    · refine ⟨i, _, fw.hused_rail_r i, hρ.trans (cy.allRadials_red _).symm, ?_⟩
      rw [hρ, ← cy.allRadials_red]
      refine fw.prefix_in ht2 (X := {v | v ∈ (fw.rails i).verts}) (fw.rail_closed i) (fw.hused_rail_r i) ?_
      rw [cy.allRadials_red, ← (fw.hrail_ends i).2]
      exact Path.last_mem_verts (fw.hrail_path i).1
  refine ⟨fun v hv => ?_, fun e he => ?_, fun v hv => ?_, fun e he => ?_⟩
  · obtain ⟨P, hP, hvP⟩ := hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
    rcases hsupp.1 v (Or.inr (Or.inl ⟨i, hvP⟩)) with h | ⟨k, hk, hvk⟩
    · exact Or.inl h
    · rcases hcase k hk with h | h
      · exact absurd (h v hvk) (fw.not_rail_srcPart i hvP)
      · exact Or.inr ⟨_, List.mem_map.mpr ⟨_, h, rfl⟩, hvk⟩
  · obtain ⟨P, hP, heP⟩ := he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
    obtain ⟨hlt, h1, -⟩ := Path.edge_ends_mem (fw.hrail_path i) heP
    rcases hsupp.2.1 e ⟨hlt, Or.inr (Or.inl ⟨i, heP⟩)⟩ with h | ⟨k, hk, hek⟩
    · exact Or.inl h
    · rcases hcase k hk with h | h
      · obtain ⟨_, h1', -⟩ := Path.edge_ends_mem (hpath k) hek
        exact absurd (h _ h1') (fw.not_rail_srcPart i h1)
      · exact Or.inr ⟨_, List.mem_map.mpr ⟨_, h, rfl⟩, hek⟩
  · obtain ⟨Q, hQ, hvQ⟩ := hv
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hQ
    obtain ⟨i, k, -, -, hin⟩ := hrail ρ hρ
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hin v hvQ⟩
  · obtain ⟨Q, hQ, heQ⟩ := he
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hQ
    obtain ⟨i, k, hk, rfl, hin⟩ := hrail ρ hρ
    have heU := ((hsupp.2.2 k hk).2 e heQ)
    obtain ⟨hlt, h1, -⟩ := Path.edge_ends_mem (hpath k) heQ
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, fw.union_edge_rail i heU hlt (hin _ h1)⟩

end FanWitness

namespace Lemma108Out

variable {B x : ℕ} {S : Society} {t : ℕ} {cyl : BankedCylinder S t} {ht : 2 ≤ t} {hx : 1 ≤ x}
  {u : ℕ} {π : Equiv.Perm (Fin u)} {M : ℕ} (out : Lemma108Out B x cyl ht hx π M)

/-! ## Society vertices in a lift -/

/-- **The image of a supported vertex is a society vertex only at the end of a radial path**, by the
society vertex clause of the joint extension. -/
theorem img_site (c : Fin 2) {a : ℕ} (ha : a ∈ out.suppV c)
    (hs : (out.emb c).vEmb a ∈ S.sites) : ∃ idx, a = out.cfirst c idx := by
  rcases ha with ha | ⟨idx, ha⟩
  · obtain ⟨-, hsite, -⟩ := out.extend_sub c (ptSub a) ∅ (ptSub_sub (out.closedInner_lt c ha))
      (out.ptSub_supp c ha)
    obtain ⟨idx, hidx, -⟩ := hsite _ (Or.inl ⟨a, rfl, rfl⟩) hs
    simp at hidx
  · obtain ⟨-, hsite, -⟩ := out.extend_sub c (out.preSub c idx) {idx} (out.preSub_sub c idx)
      (out.preSub_supp c idx)
    obtain ⟨idx', hidx', he⟩ := hsite _ (Or.inl ⟨a, ha, rfl⟩) hs
    rw [Finset.mem_singleton] at hidx'
    subst hidx'
    refine ⟨idx', ?_⟩
    by_contra hne
    apply out.img_not_leg c (Or.inr ⟨idx', ha⟩) idx' hne
    rw [he]
    have h := Path.first_mem_verts (out.leg_path c idx').1
    rw [out.leg_first c idx'] at h
    exact h

/-- **A society vertex in the lift of a set is the end of the parent radial path of a radial path
whose end is in the set.** -/
theorem lift_site (c : Fin 2) {A : Set ℕ} {v : ℕ} (hv : v ∈ out.liftV c A) (hs : v ∈ S.sites) :
    ∃ idx, out.cfirst c idx ∈ A ∧ v = out.pfirst c idx := by
  rcases hv with ⟨a, ⟨haA, has⟩, rfl⟩ | ⟨idx, hA, hv⟩
  · obtain ⟨idx, rfl⟩ := out.img_site c has hs
    refine ⟨idx, haA, ?_⟩
    rw [← out.leg_last c idx] at hs ⊢
    exact cyl.isRays.eq_first_of_mem_sites cyl.hCyl ht _
      (out.leg_sub_ray c idx (Path.last_mem_verts (out.leg_path c idx).1)) hs
  · exact ⟨idx, hA, cyl.isRays.eq_first_of_mem_sites cyl.hCyl ht _ (out.leg_sub_ray c idx hv) hs⟩

/-! ## Ends of red and blue radial paths -/

include out in
theorem half_pos : 0 < x / 2 := by
  have := (out.cylc 0).ht_even
  wr_omega

theorem cfirst_red (c : Fin 2) (i : Fin (x / 2)) :
    out.cfirst c ⟨i.1, by have := i.2; wr_omega⟩ = ((out.cylc c).red i).first := by
  unfold cfirst
  rw [(out.cylc c).allRadials_red i]

theorem cfirst_blue (c : Fin 2) (j : Fin (x / 2)) :
    out.cfirst c ⟨x / 2 + j.1, by have := j.2; have := (out.cylc c).ht_even; wr_omega⟩ =
      ((out.cylc c).blue j).first := by
  unfold cfirst
  rw [(out.cylc c).allRadials_blue j]

theorem pfirst_red (c : Fin 2) (i : Fin (x / 2)) :
    out.pfirst c ⟨i.1, by have := i.2; wr_omega⟩ = (cyl.red (out.rMap c i)).first := by
  unfold pfirst
  rw [out.prad_red c i]

theorem pfirst_blue (c : Fin 2) (j : Fin (x / 2)) :
    out.pfirst c ⟨x / 2 + j.1, by have := j.2; have := (out.cylc c).ht_even; wr_omega⟩ =
      (cyl.blue (out.bMap c j)).first := by
  unfold pfirst
  rw [out.prad_blue c j]

/-- Each child radial path is red or blue. -/
theorem idx_cases (c : Fin 2) (idx : Fin x) :
    (∃ k : Fin (x / 2), idx = ⟨k.1, by have := k.2; wr_omega⟩) ∨
      ∃ k : Fin (x / 2), idx = ⟨x / 2 + k.1, by
        have := k.2; have := (out.cylc c).ht_even; wr_omega⟩ := by
  have he := (out.cylc c).ht_even
  by_cases h : idx.1 < x / 2
  · exact Or.inl ⟨⟨idx.1, h⟩, rfl⟩
  · right
    refine ⟨⟨idx.1 - x / 2, by have := idx.2; wr_omega⟩, Fin.ext ?_⟩
    dsimp only
    wr_omega

theorem red_first_inj {i i' : Fin (t / 2)} (h : (cyl.red i).first = (cyl.red i').first) :
    i = i' := by
  rw [← cyl.allRadials_red i, ← cyl.allRadials_red i'] at h
  have := congrArg Fin.val (cyl.isRays.first_injective h)
  exact Fin.ext this

theorem blue_first_inj {j j' : Fin (t / 2)} (h : (cyl.blue j).first = (cyl.blue j').first) :
    j = j' := by
  rw [← cyl.allRadials_blue j, ← cyl.allRadials_blue j'] at h
  have := congrArg Fin.val (cyl.isRays.first_injective h)
  dsimp only at this
  exact Fin.ext (by wr_omega)

theorem red_ne_blue (i j : Fin (t / 2)) : (cyl.red i).first ≠ (cyl.blue j).first := by
  intro h
  rw [← cyl.allRadials_red i, ← cyl.allRadials_blue j] at h
  have := congrArg Fin.val (cyl.isRays.first_injective h)
  dsimp only at this
  have := i.2
  wr_omega

/-- The end of a red radial path outside the image of `rMap` is not a parent end of a child radial
path. -/
theorem red_not_pfl (c : Fin 2) {i : Fin (t / 2)} (hi : ∀ k, out.rMap c k ≠ i) :
    (cyl.red i).first ∉ out.pfl c := by
  intro h
  obtain ⟨idx, hidx⟩ := List.mem_ofFn.mp h
  rcases out.idx_cases c idx with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [out.pfirst_red c k] at hidx
    exact hi k (red_first_inj hidx)
  · rw [out.pfirst_blue c k] at hidx
    exact red_ne_blue i _ hidx.symm

theorem blue_not_pfl (c : Fin 2) {j : Fin (t / 2)} (hj : ∀ k, out.bMap c k ≠ j) :
    (cyl.blue j).first ∉ out.pfl c := by
  intro h
  obtain ⟨idx, hidx⟩ := List.mem_ofFn.mp h
  rcases out.idx_cases c idx with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [out.pfirst_red c k] at hidx
    exact red_ne_blue _ j hidx
  · rw [out.pfirst_blue c k] at hidx
    exact hj k (blue_first_inj hidx)

/-! ## A mapped red society vertex next to a red society vertex -/

/-- For a red radial path `i`, a mapped red radial path: the first one after `i`, or, if there is
none, the last one. -/
theorem exists_nearRed (c : Fin 2) (i : Fin (t / 2)) : ∃ R : Fin (x / 2),
    (i < out.rMap c R ∧ ∀ k, i < out.rMap c k → out.rMap c R ≤ out.rMap c k) ∨
      ((∀ k, out.rMap c k ≤ i) ∧ ∀ k, out.rMap c k ≤ out.rMap c R) := by
  classical
  by_cases h : ∃ k, i < out.rMap c k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨R, hR, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun k => i < out.rMap c k)
      (out.rMap c) ⟨k, by simp [hk]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR hmin
    exact ⟨R, Or.inl ⟨hR, hmin⟩⟩
  · push Not at h
    have : Nonempty (Fin (x / 2)) := ⟨⟨0, half_pos out⟩⟩
    obtain ⟨R, -, hmax⟩ := Finset.exists_max_image Finset.univ (out.rMap c) Finset.univ_nonempty
    exact ⟨R, Or.inr ⟨h, fun k => hmax k (Finset.mem_univ _)⟩⟩

/-- The mapped red radial path next to red radial path `i`. -/
noncomputable def nearRed (c : Fin 2) (i : Fin (t / 2)) : Fin (x / 2) :=
  Classical.choose (out.exists_nearRed c i)

/-- **No parent end of a child radial path lies between a red society vertex and its mapped red
neighbour.** -/
theorem nearRed_gap (hS : S.sites.Nodup) (c : Fin 2) (i : Fin (t / 2))
    (hi : ∀ k, out.rMap c k ≠ i) :
    (∀ z ∈ out.pfl c, ¬ CyclicBetween (S.sites.idxOf (cyl.red i).first)
        (S.sites.idxOf (cyl.red (out.rMap c (out.nearRed c i))).first) (S.sites.idxOf z)) ∨
      (∀ z ∈ out.pfl c, ¬ CyclicBetween
        (S.sites.idxOf (cyl.red (out.rMap c (out.nearRed c i))).first)
        (S.sites.idxOf (cyl.red i).first) (S.sites.idxOf z)) := by
  have hev := cyl.ht_even
  wr_set A := List.ofFn fun k : Fin t => (cyl.allRadials k).first with hA
  have hAo : CyclicSublist A S.sites := cyl.isRays.2.2
  have hAn : A.Nodup := hAo.nodup hS
  have hidx : ∀ k : Fin t, A.idxOf (cyl.allRadials k).first = k.1 := by
    intro k
    have h := List.Nodup.idxOf_getElem hAn k.1 (by simp [hA])
    simpa [hA] using h
  have hmem : ∀ k : Fin t, (cyl.allRadials k).first ∈ A := fun k => List.mem_ofFn.mpr ⟨k, rfl⟩
  have hred : ∀ r : Fin (t / 2), (cyl.red r).first =
      (cyl.allRadials ⟨r.1, by have := r.2; wr_omega⟩).first := fun r => by
    rw [cyl.allRadials_red]
  wr_set R := out.rMap c (out.nearRed c i) with hR
  have hz : ∀ z ∈ out.pfl c, ∃ k : Fin t, z = (cyl.allRadials k).first ∧
      ((∃ m : Fin (x / 2), k.1 = (out.rMap c m).1) ∨ t / 2 ≤ k.1) := by
    intro z hz
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hz
    refine ⟨out.pray c idx, rfl, ?_⟩
    rcases out.idx_cases c idx with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; exact ⟨m, by rw [out.pray_red c m]⟩
    · right; rw [out.pray_blue c m]; dsimp only; wr_omega
  have htr : ∀ a b z : Fin t, CyclicBetween (S.sites.idxOf (cyl.allRadials a).first)
      (S.sites.idxOf (cyl.allRadials b).first) (S.sites.idxOf (cyl.allRadials z).first) ↔
      CyclicBetween a.1 b.1 z.1 := by
    intro a b z
    rw [← CyclicSublist.cyclicBetween_iff hS hAo (hmem a) (hmem b) (hmem z), hidx, hidx, hidx]
  rcases Classical.choose_spec (out.exists_nearRed c i) with ⟨hlt, hmin⟩ | ⟨hle, hmax⟩
  · left
    intro z hzm hb
    obtain ⟨k, rfl, hk⟩ := hz z hzm
    rw [hred i, hred R, htr] at hb
    have hlt' : i.1 < R.1 := hlt
    unfold CyclicBetween at hb
    simp only [hlt', ↓reduceIte] at hb
    rcases hk with ⟨m, hm⟩ | hk
    · have := hmin m (by
        show i.1 < (out.rMap c m).1
        wr_omega)
      have : R.1 ≤ (out.rMap c m).1 := this
      wr_omega
    · have := R.2
      wr_omega
  · right
    intro z hzm hb
    obtain ⟨k, rfl, hk⟩ := hz z hzm
    rw [hred i, hred R, htr] at hb
    have hlt' : R.1 < i.1 := by
      have h1 : R.1 ≤ i.1 := hle _
      have h2 : R ≠ i := hi _
      have h3 : R.1 ≠ i.1 := fun h => h2 (Fin.ext h)
      wr_omega
    unfold CyclicBetween at hb
    simp only [hlt', ↓reduceIte] at hb
    rcases hk with ⟨m, hm⟩ | hk
    · have : (out.rMap c m).1 ≤ R.1 := hmax m
      wr_omega
    · have := i.2
      wr_omega

/-! ## The break of a lifted fan -/

/-- **The break of a lifted fan.** A parent end of a child radial path takes the side of the child
society vertex. Every other blue society vertex is on the discarded side, and every other red
society vertex takes the side of its mapped red neighbour. -/
def liftDisc (c : Fin 2) (disc : ℕ → Prop) (v : ℕ) : Prop :=
  (∃ idx, v = out.pfirst c idx ∧ disc (out.cfirst c idx)) ∨
    (v ∉ out.pfl c ∧ ((∃ j, v = (cyl.blue j).first) ∨
      ∃ i, v = (cyl.red i).first ∧ disc ((out.cylc c).red (out.nearRed c i)).first))

theorem liftDisc_pfirst (c : Fin 2) (disc : ℕ → Prop) (idx : Fin x) :
    out.liftDisc c disc (out.pfirst c idx) ↔ disc (out.cfirst c idx) := by
  constructor
  · rintro (⟨idx', he, h⟩ | ⟨hn, -⟩)
    · rwa [out.pfirst_injective c he]
    · exact absurd (out.pfirst_mem c idx) hn
  · exact fun h => Or.inl ⟨idx, rfl, h⟩

theorem liftDisc_blue (c : Fin 2) (disc : ℕ → Prop) {j : Fin (t / 2)}
    (hj : ∀ k, out.bMap c k ≠ j) : out.liftDisc c disc (cyl.blue j).first :=
  Or.inr ⟨out.blue_not_pfl c hj, Or.inl ⟨j, rfl⟩⟩

theorem liftDisc_red (c : Fin 2) (disc : ℕ → Prop) {i : Fin (t / 2)}
    (hi : ∀ k, out.rMap c k ≠ i) :
    out.liftDisc c disc (cyl.red i).first ↔ disc ((out.cylc c).red (out.nearRed c i)).first := by
  constructor
  · rintro (⟨idx, he, -⟩ | ⟨-, ⟨j, he⟩ | ⟨i', he, h⟩⟩)
    · exact absurd (he ▸ out.pfirst_mem c idx) (out.red_not_pfl c hi)
    · exact absurd he (red_ne_blue i j)
    · rwa [red_first_inj he]
  · exact fun h => Or.inr ⟨out.red_not_pfl c hi, Or.inr ⟨i, rfl, h⟩⟩

/-! ## The paths of a lifted fan -/

/-- **Disjoint proper child paths between ends of radial paths, supported at the last cycle, form a
child linkage.** -/
theorem endPairs_childLinkage (c : Fin 2) {L : List Path}
    (hLp : ∀ P ∈ L, P.IsPathIn (out.Sc c).graph {v | v < (out.Sc c).graph.n}
      {j | j < (out.Sc c).graph.m} ∧ ∀ v ∈ P.inner, v ∉ (out.Sc c).sites)
    (hLdisj : ∀ i j : Fin L.length, i ≠ j → ∀ v ∈ L[i].verts, v ∉ L[j].verts)
    (hend : ∀ P ∈ L, ∀ v, v = P.first ∨ v = P.last → ∃ i, v = out.cfirst c i)
    (hne : ∀ P ∈ L, P.first ≠ P.last)
    (hsupp : IsSupportedAt L (selectedRays (out.cylc c).allRadials (out.endPairs c L))
      ((out.cylc c).closedInnerAt (lastIdx hx)) ((out.cylc c).C (lastIdx hx))) :
    out.ChildLinkage c (out.endPairs c L) L := by
  classical
  have hend' : ∀ P ∈ L, ∀ v, v = P.first ∨ v = P.last →
      ∃ i, v = out.cfirst c i ∧ (out.cfl c).idxOf v = i.1 := by
    intro P hP v hv
    obtain ⟨i, rfl⟩ := hend P hP v hv
    exact ⟨i, rfl, out.cfl_idxOf c i⟩
  have hPM : IsPartialMatching x (out.endPairs c L) := by
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp
      obtain ⟨i, hi, hi'⟩ := hend' P hP _ (Or.inl rfl)
      obtain ⟨j, hj, hj'⟩ := hend' P hP _ (Or.inr rfl)
      dsimp only
      rw [hi', hj']
      refine ⟨i.2, j.2, fun he => hne P hP ?_⟩
      rw [hi, hj, show i = j from Fin.ext he]
    · have e : ((out.endPairs c L).flatMap fun p => [p.1, p.2]) =
          (L.flatMap fun P => [P.first, P.last]).map (out.cfl c).idxOf := by
        simp [endPairs, List.flatMap_map, List.map_flatMap]
      rw [e]
      refine List.Nodup.map_on ?_ (ends_nodup hne hLdisj
        (fun P hP => Path.first_mem_verts (hLp P hP).1.1)
        (fun P hP => Path.last_mem_verts (hLp P hP).1.1))
      intro a ha b hb hab
      obtain ⟨P, hP, ha'⟩ := List.mem_flatMap.mp ha
      obtain ⟨i, hi, -⟩ := hend' P hP a (List.mem_pair.mp ha')
      rw [hi] at hab ⊢
      exact ((List.idxOf_inj (out.cfirst_mem c _)).mp hab)
  have hRM : RealizesMatching (out.Sc c).graph (out.cfl c) (out.endPairs c L) L := by
    refine ⟨by simp [endPairs], fun k hk => ?_, ?_⟩
    · have hkL : k < L.length := by simpa [endPairs] using hk
      dsimp only
      simp only [endPairs, List.getElem_map, List.getD_eq_getElem _ _ hkL]
      have hP := List.getElem_mem hkL
      obtain ⟨i, hi, hi'⟩ := hend' _ hP _ (Or.inl rfl)
      obtain ⟨j, hj, hj'⟩ := hend' _ hP _ (Or.inr rfl)
      refine ⟨(hLp _ hP).1, ?_, ?_, fun w hw hwX => (hLp _ hP).2 w hw
        ((out.cfl_order c).subset _ hwX)⟩
      · rw [hi', hi]; exact (out.cfl_getD c _).symm
      · rw [hj', hj]; exact (out.cfl_getD c _).symm
    · intro k₁ hk₁ k₂ hk₂ hk
      have h1 : k₁ < L.length := by simpa [endPairs] using hk₁
      have h2 : k₂ < L.length := by simpa [endPairs] using hk₂
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, Set.disjoint_left]
      exact fun v hv => hLdisj ⟨k₁, h1⟩ ⟨k₂, h2⟩ (fun h => hk (by simpa using h)) v hv
  have hin : ∀ j < (out.endPairs c L).length, ∀ v ∈ (L.getD j ⟨[], []⟩).inner,
      v ∉ (out.Sc c).sites := by
    intro k hk v hv
    have hkL : k < L.length := by simpa [endPairs] using hk
    rw [List.getD_eq_getElem _ _ hkL] at hv
    exact (hLp _ (List.getElem_mem hkL)).2 v hv
  exact ⟨hPM, hRM, hin, hsupp⟩

/-- The pairs of the paths of a child fan are the positions of their ends. -/
theorem endPairs_rails (c : Fin 2) {x' : ℕ} (fw : FanWitness (out.Sc c) (out.cylc c) B x') :
    out.endPairs c (List.ofFn fw.rails) = fw.railPairs := by
  unfold endPairs FanWitness.railPairs
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [(fw.hrail_ends i).1, (fw.hrail_ends i).2, ← out.cfirst_blue c, ← out.cfirst_red c,
    out.cfl_idxOf, out.cfl_idxOf]

/-- **The paths of a child fan form a supported child linkage.** -/
theorem fan_railLinkage (hx2 : 2 ≤ x) (c : Fin 2) {x' : ℕ}
    (fw : FanWitness (out.Sc c) (out.cylc c) B x') :
    out.ChildLinkage c fw.railPairs (List.ofFn fw.rails) := by
  rw [← out.endPairs_rails c fw]
  refine out.endPairs_childLinkage c (fun P hP => ?_) ?_ (fun P hP v hv => ?_) (fun P hP => ?_) ?_
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
    exact ⟨fw.hrail_path i, fw.hrail_proper i⟩
  · intro i j hij v hv hv'
    simp only [Fin.getElem_fin, List.getElem_ofFn] at hv hv'
    exact Set.disjoint_left.mp (fw.hrail_disj _ _
      (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))) hv hv'
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
    rcases hv with rfl | rfl
    · exact ⟨_, (fw.hrail_ends i).1.trans (out.cfirst_blue c _).symm⟩
    · exact ⟨_, (fw.hrail_ends i).2.trans (out.cfirst_red c _).symm⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
    rw [(fw.hrail_ends i).1, (fw.hrail_ends i).2, ← out.cfirst_blue c, ← out.cfirst_red c]
    intro h
    have := congrArg Fin.val (out.cfirst_injective c h)
    dsimp only at this
    have := (fw.railRed i).2
    wr_omega
  · rw [out.endPairs_rails c fw]
    exact fw.rails_supported hx2

/-! ## The pieces of a lifted fan -/

section FanPieces

variable (c : Fin 2) {x' : ℕ} (fw : FanWitness (out.Sc c) (out.cylc c) B x')

/-- The child radial path of the blue end of a fan. -/
def bI : Fin x :=
  ⟨x / 2 + fw.blueIdx.1, by have := fw.blueIdx.2; have := (out.cylc c).ht_even; wr_omega⟩

/-- The child radial path of the end of tail `j`. -/
def tI (j : Fin (2 * B - 1)) : Fin x :=
  ⟨(fw.tailRed j).1, by have := (fw.tailRed j).2; wr_omega⟩

/-- The lifted set: the image of the set and the leg of its blue radial path. -/
noncomputable def liftSrc : Finset ℕ := by
  classical
  exact fw.srcSet.image (out.emb c).vEmb ∪ (out.legs c (out.bI c fw)).verts.toFinset

/-- The edges of the lifted set. -/
def liftSrcEdges : Set ℕ :=
  (out.emb c).eEmb '' fw.srcEdges ∪ {e | e ∈ (out.legs c (out.bI c fw)).edges}

/-- The lifted path `i`. -/
def liftRail (i : Fin x') : Path :=
  (out.liftPaths c fw.railPairs (List.ofFn fw.rails)).getD i.1 ⟨[], []⟩

/-- The lifted tail `j`: the image of the tail, then the leg of its red radial path backwards. -/
def liftTail (j : Fin (2 * B - 1)) : Path :=
  ((fw.tails j).embed (out.emb c).vEmb (out.emb c).eEmb).append (out.legs c (out.tI c fw j)).reverse

theorem cfirst_bI : out.cfirst c (out.bI c fw) = ((out.cylc c).blue fw.blueIdx).first :=
  out.cfirst_blue c fw.blueIdx

theorem pfirst_bI : out.pfirst c (out.bI c fw) = (cyl.blue (out.bMap c fw.blueIdx)).first :=
  out.pfirst_blue c fw.blueIdx

theorem cfirst_tI (j : Fin (2 * B - 1)) :
    out.cfirst c (out.tI c fw j) = ((out.cylc c).red (fw.tailRed j)).first :=
  out.cfirst_red c _

theorem pfirst_tI (j : Fin (2 * B - 1)) :
    out.pfirst c (out.tI c fw j) = (cyl.red (out.rMap c (fw.tailRed j))).first :=
  out.pfirst_red c _

/-- A vertex of the union of a child fan lies in the supported region. -/
theorem union_suppV (hx2 : 2 ≤ x) {v : ℕ} (hv : v ∈ fw.union.verts) : v ∈ out.suppV c := by
  rcases (fw.union_supported hx2).1 v hv with h | ⟨k, -, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, h⟩

theorem liftV_lt {A : Set ℕ} {v : ℕ} (hv : v ∈ out.liftV c A) : v < S.graph.n := by
  rcases hv with ⟨a, ⟨-, ha⟩, rfl⟩ | ⟨idx, -, hv⟩
  · exact (out.emb c).hv_lt a (out.suppV_lt c ha)
  · exact (out.leg_path c idx).2.2.2.1 v hv

theorem liftSrc_sub (hx2 : 2 ≤ x) :
    (out.liftSrc c fw : Set ℕ) ⊆ out.liftV c (fw.srcSet : Set ℕ) := by
  classical
  intro v hv
  simp only [liftSrc, Finset.coe_union, Finset.coe_image, List.coe_toFinset] at hv
  rcases hv with ⟨a, ha, rfl⟩ | hv
  · exact Or.inl ⟨a, ⟨ha, out.union_suppV c fw hx2 (Or.inl ha)⟩, rfl⟩
  · exact Or.inr ⟨out.bI c fw, by rw [out.cfirst_bI]; exact fw.hblue_mem, hv⟩

theorem liftTail_sub (hx2 : 2 ≤ x) (j : Fin (2 * B - 1)) :
    {v | v ∈ (out.liftTail c fw j).verts} ⊆ out.liftV c {v | v ∈ (fw.tails j).verts} := by
  intro v hv
  rcases Path.mem_append_verts_sub hv with hv | hv
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl ⟨a, ⟨ha, out.union_suppV c fw hx2 (Or.inr (Or.inr ⟨j, ha⟩))⟩, rfl⟩
  · refine Or.inr ⟨out.tI c fw j, ?_, List.mem_reverse.mp hv⟩
    rw [out.cfirst_tI, ← fw.htail_end j]
    exact Path.last_mem_verts (fw.htail_path j).1

theorem tail_embed_path (j : Fin (2 * B - 1)) :
    ((fw.tails j).embed (out.emb c).vEmb (out.emb c).eEmb).IsPathIn S.graph
      {v | v < S.graph.n} {e | e < S.graph.m} := by
  have hP := fw.htail_path j
  exact (out.emb c).embed_isPathIn hP (fun v hv => hP.2.2.2.1 v hv)
    (fun v hv => (out.emb c).hv_lt v (hP.2.2.2.1 v hv))
    (fun e he => (out.emb c).he_lt e (Path.edge_ends_mem hP he).1)

theorem tail_join (j : Fin (2 * B - 1)) :
    ((fw.tails j).embed (out.emb c).vEmb (out.emb c).eEmb).last =
      (out.legs c (out.tI c fw j)).reverse.first := by
  rw [Path.embed_last (fw.htail_path j).1, Path.reverse_first (out.leg_path c _).1,
    out.leg_last, out.cfirst_tI, fw.htail_end j]

theorem liftTail_path (hx2 : 2 ≤ x) (j : Fin (2 * B - 1)) :
    (out.liftTail c fw j).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
  refine Path.append_isPathIn (out.tail_embed_path c fw j)
    (Path.reverse_isPathIn (out.leg_path c _)) (out.tail_join c fw j) (fun v hv hv' => ?_)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  have ha' := out.union_suppV c fw hx2 (Or.inr (Or.inr ⟨j, ha⟩))
  by_cases hae : a = out.cfirst c (out.tI c fw j)
  · rw [Path.embed_last (fw.htail_path j).1, hae, out.cfirst_tI, fw.htail_end j]
  · exact absurd (List.mem_reverse.mp hv') (out.img_not_leg c ha' _ hae)

theorem liftTail_first (j : Fin (2 * B - 1)) :
    (out.liftTail c fw j).first = (out.emb c).vEmb (fw.tails j).first := by
  unfold liftTail
  rw [Path.append_first (by simpa [Path.embed] using (fw.htail_path j).1),
    Path.embed_first (fw.htail_path j).1]

theorem liftTail_last (j : Fin (2 * B - 1)) :
    (out.liftTail c fw j).last = (cyl.red (out.rMap c (fw.tailRed j))).first := by
  unfold liftTail
  rw [Path.append_last (by simpa [Path.embed] using (fw.htail_path j).1)
    (Path.reverse_isPathIn (out.leg_path c _)).1 (out.tail_join c fw j),
    Path.reverse_last (out.leg_path c _).1, out.leg_first, out.pfirst_tI]

theorem Path.edges_mem {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E) {e : ℕ}
    (he : e ∈ P.edges) : e ∈ E := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact (hP.2.2.2.2 ⟨i, hi⟩).2.1

theorem liftSrc_conn {u v : ℕ} (hu : u ∈ out.liftSrc c fw) (hv : v ∈ out.liftSrc c fw) :
    ∃ P : Path, P.IsPathIn S.graph {w | w ∈ out.liftSrc c fw} (out.liftSrcEdges c fw) ∧
      P.first = u ∧ P.last = v := by
  classical
  have hwalk : ∀ w ∈ out.liftSrc c fw, WalkIn (S.graph.keepEdges (out.liftSrcEdges c fw)).adj
      {w | w ∈ out.liftSrc c fw} w ((out.emb c).vEmb (out.cfirst c (out.bI c fw))) := by
    intro w hw
    have hw' := hw
    simp only [liftSrc, Finset.mem_union, Finset.mem_image, List.mem_toFinset] at hw'
    rcases hw' with ⟨a, ha, rfl⟩ | hw'
    · obtain ⟨P, hP, h1, h2⟩ := fw.hsrc_conn a ha _ fw.hblue_mem
      have hP' : (P.embed (out.emb c).vEmb (out.emb c).eEmb).IsPathIn S.graph
          {w | w ∈ out.liftSrc c fw} (out.liftSrcEdges c fw) :=
        (out.emb c).embed_isPathIn hP (fun v hv => fw.hsrc_sub v (hP.2.2.2.1 v hv))
          (fun v hv => by
            simp only [liftSrc, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_image]
            exact Or.inl ⟨v, hP.2.2.2.1 v hv, rfl⟩)
          (fun e he => Or.inl ⟨e, Path.edges_mem hP he, rfl⟩)
      have hW := Path.walkIn_ends hP' (fun e he => Path.edges_mem hP' he)
        (v := (out.emb c).vEmb a) (by
          rw [← h1, ← Path.embed_first hP.1 (out.emb c).vEmb (out.emb c).eEmb]
          exact Path.first_mem_verts hP'.1)
      rw [Path.embed_last hP.1, h2, ← out.cfirst_bI] at hW
      exact WalkIn.mono le_rfl (fun y hy => hP'.2.2.2.1 y hy) hW
    · have hL := out.leg_path c (out.bI c fw)
      have hW := Path.walkIn_ends hL (E := out.liftSrcEdges c fw) (fun e he => Or.inr he) hw'
      rw [out.leg_last] at hW
      refine WalkIn.mono le_rfl (fun y hy => ?_) hW
      simp only [liftSrc, Set.mem_ofPred_eq, Finset.mem_union, List.mem_toFinset]
      exact Or.inr hy
  exact ((hwalk u hu).trans (hwalk v hv).symm).exists_path

theorem liftSrc_sites (hx2 : 2 ≤ x) {v : ℕ} (hv : v ∈ out.liftSrc c fw) (hs : v ∈ S.sites) :
    v = (cyl.blue (out.bMap c fw.blueIdx)).first := by
  obtain ⟨idx, hidx, rfl⟩ := out.lift_site c (out.liftSrc_sub c fw hx2 hv) hs
  have hcs : out.cfirst c idx ∈ (out.Sc c).sites :=
    (out.cfl_order c).subset _ (out.cfirst_mem c idx)
  have h1 := fw.hsrc_sites _ hidx hcs
  rw [← out.cfirst_bI] at h1
  rw [out.cfirst_injective c h1, out.pfirst_bI]

theorem liftTail_sites (hx2 : 2 ≤ x) (j : Fin (2 * B - 1)) {v : ℕ}
    (hv : v ∈ (out.liftTail c fw j).verts) (hs : v ∈ S.sites) :
    v = (out.liftTail c fw j).last := by
  obtain ⟨idx, hidx, rfl⟩ := out.lift_site c (out.liftTail_sub c fw hx2 j hv) hs
  have hcs : out.cfirst c idx ∈ (out.Sc c).sites :=
    (out.cfl_order c).subset _ (out.cfirst_mem c idx)
  have h1 := fw.htail_sites j _ hidx hcs
  rw [fw.htail_end j, ← out.cfirst_tI] at h1
  rw [out.cfirst_injective c h1, out.liftTail_last, out.pfirst_tI]

theorem railPairs_getElem (i : Fin x') (h : i.1 < fw.railPairs.length) :
    fw.railPairs[i.1] = (x / 2 + (fw.railBlue i).1, (fw.railRed i).1) := by
  simp [FanWitness.railPairs]

theorem liftRail_link (hx2 : 2 ≤ x) :
    IsRayLinkage S cyl.allRadials (out.liftPairs c fw.railPairs)
      (out.liftPaths c fw.railPairs (List.ofFn fw.rails)) (cyl.outerAt ⟨t - 2, by wr_omega⟩) :=
  out.lift_linkage c (out.fan_railLinkage hx2 c fw)

theorem liftRail_ends (hx2 : 2 ≤ x) (i : Fin x') :
    (out.liftRail c fw i).first = (cyl.blue (out.bMap c (fw.railBlue i))).first ∧
      (out.liftRail c fw i).last = (cyl.red (out.rMap c (fw.railRed i))).first := by
  have hl : i.1 < fw.railPairs.length := by simp [FanWitness.railPairs]
  obtain ⟨a, b, ha, hb, -, -, h1, h2⟩ := out.liftPaths_ends c (out.fan_railLinkage hx2 c fw) i.1 hl
  rw [out.railPairs_getElem c fw i hl] at ha hb
  have ea : a = ⟨x / 2 + (fw.railBlue i).1, by
      have := (fw.railBlue i).2; have := (out.cylc c).ht_even; wr_omega⟩ := Fin.ext ha.symm
  have eb : b = ⟨(fw.railRed i).1, by have := (fw.railRed i).2; wr_omega⟩ := Fin.ext hb.symm
  unfold liftRail
  rw [h1, h2, ea, eb, out.pfirst_blue, out.pfirst_red]
  exact ⟨rfl, rfl⟩

theorem liftRail_sub (hx2 : 2 ≤ x) (i : Fin x') :
    {v | v ∈ (out.liftRail c fw i).verts} ⊆ out.liftV c {v | v ∈ (fw.rails i).verts} := by
  have hl : i.1 < fw.railPairs.length := by simp [FanWitness.railPairs]
  have h := out.liftPaths_sub c (out.fan_railLinkage hx2 c fw) i.1 hl
  have e : (List.ofFn fw.rails).getD i.1 ⟨[], []⟩ = fw.rails i := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [e] at h
  exact h

theorem pfirst_site (c : Fin 2) (idx : Fin x) : out.pfirst c idx ∈ S.sites :=
  cyl.isRays.2.2.subset _ (List.mem_ofFn.mpr ⟨_, rfl⟩)

theorem red_site (i : Fin (t / 2)) : (cyl.red i).first ∈ S.sites := by
  rw [← cyl.allRadials_red]
  exact cyl.isRays.2.2.subset _ (List.mem_ofFn.mpr ⟨_, rfl⟩)

/-- **A crossing at the mapped red neighbour of a red society vertex holds at the society vertex**
(`Crosses.left_iff_of_gap`). -/
theorem cross_nearRed (hS : S.sites.Nodup) (c : Fin 2) {i : Fin (t / 2)}
    (hi : ∀ k, out.rMap c k ≠ i) {a c' d : Fin x}
    (hRa : (⟨(out.nearRed c i).1, by have := (out.nearRed c i).2; wr_omega⟩ : Fin x) ≠ a)
    (hRc : (⟨(out.nearRed c i).1, by have := (out.nearRed c i).2; wr_omega⟩ : Fin x) ≠ c')
    (hRd : (⟨(out.nearRed c i).1, by have := (out.nearRed c i).2; wr_omega⟩ : Fin x) ≠ d)
    (h : Crosses S.sites (out.pfirst c a) (cyl.red (out.rMap c (out.nearRed c i))).first
      (out.pfirst c c') (out.pfirst c d)) :
    Crosses S.sites (out.pfirst c a) (cyl.red i).first (out.pfirst c c') (out.pfirst c d) := by
  have hnot := out.red_not_pfl c hi
  have hRp : (cyl.red (out.rMap c (out.nearRed c i))).first ∈ out.pfl c := by
    rw [← out.pfirst_red]; exact out.pfirst_mem c _
  have hne : ∀ z ∈ out.pfl c, (cyl.red i).first ≠ z := fun z hz he => hnot (he ▸ hz)
  have hRne : ∀ b : Fin x, (⟨(out.nearRed c i).1, by have := (out.nearRed c i).2; wr_omega⟩ : Fin x) ≠
      b → (cyl.red (out.rMap c (out.nearRed c i))).first ≠ out.pfirst c b := by
    intro b hb he
    rw [← out.pfirst_red] at he
    exact hb (out.pfirst_injective c he)
  refine (Crosses.left_iff_of_gap (img := out.pfl c) (red_site i) (red_site _)
    (out.pfirst_mem c a) (out.pfirst_mem c c') (out.pfirst_mem c d) (fun z hz => ?_)
    (hne _ hRp) (hne _ (out.pfirst_mem c a)) (hne _ (out.pfirst_mem c c'))
    (hne _ (out.pfirst_mem c d)) (hRne a hRa) (hRne c' hRc) (hRne d hRd)
    (out.nearRed_gap hS c i hi)).mpr h
  obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hz
  exact out.pfirst_site c idx

theorem lift_cross_disc (hS : S.sites.Nodup) (hx2 : 2 ≤ x) (r : Fin (t / 2))
    (hr : ¬ out.liftDisc c fw.onDiscarded (cyl.red r).first) (i : Fin x') (hi : i.1 < x' / 2) :
    Crosses S.sites (cyl.blue (out.bMap c fw.blueIdx)).first (cyl.red r).first
      (out.liftRail c fw i).first (out.liftRail c fw i).last := by
  have hxe := (out.cylc c).ht_even
  obtain ⟨he1, he2⟩ := out.liftRail_ends c fw hx2 i
  rw [he1, he2, ← out.pfirst_bI, ← out.pfirst_blue c (fw.railBlue i),
    ← out.pfirst_red c (fw.railRed i)]
  have hpar : ∀ k : Fin (x / 2), ¬ fw.onDiscarded ((out.cylc c).red k).first →
      Crosses S.sites (out.pfirst c (out.bI c fw)) (out.pfirst c ⟨k.1, by wr_omega⟩)
        (out.pfirst c ⟨x / 2 + (fw.railBlue i).1, by wr_omega⟩)
        (out.pfirst c ⟨(fw.railRed i).1, by wr_omega⟩) := by
    intro k hk
    have h := fw.hcross_disc_blue k hk i hi
    rw [(fw.hrail_ends i).1, (fw.hrail_ends i).2, ← out.cfirst_bI, ← out.cfirst_red c k,
      ← out.cfirst_blue c (fw.railBlue i), ← out.cfirst_red c (fw.railRed i)] at h
    refine (out.cross_transfer hS c _ _ _ _ ?_).mp h
    intro he
    have := congrArg Fin.val he
    simp only [bI] at this
    wr_omega
  by_cases hm : ∃ k, out.rMap c k = r
  · obtain ⟨k, rfl⟩ := hm
    rw [← out.pfirst_red c k] at hr ⊢
    rw [out.liftDisc_pfirst, out.cfirst_red] at hr
    exact hpar k hr
  · push Not at hm
    rw [out.liftDisc_red c _ hm] at hr
    have h := hpar _ hr
    rw [out.pfirst_red] at h
    refine out.cross_nearRed hS c hm ?_ ?_ ?_ h
    · intro he
      have := congrArg Fin.val he
      simp only [bI] at this
      wr_omega
    · intro he
      have := congrArg Fin.val he
      dsimp only at this
      wr_omega
    · intro he
      have hrr : out.nearRed c r = fw.railRed i := Fin.ext (Fin.mk.inj_iff.mp he)
      apply hr
      rw [hrr]
      exact (fw.hrail_red_disc i).mpr hi

theorem lift_cross_cont (hS : S.sites.Nodup) (hx2 : 2 ≤ x) (b r : Fin (t / 2))
    (hb : ¬ out.liftDisc c fw.onDiscarded (cyl.blue b).first)
    (hbr : ∀ i : Fin x', b ≠ out.bMap c (fw.railBlue i))
    (hr : out.liftDisc c fw.onDiscarded (cyl.red r).first) (i : Fin x') (hi : x' / 2 ≤ i.1) :
    Crosses S.sites (cyl.blue b).first (cyl.red r).first
      (out.liftRail c fw i).first (out.liftRail c fw i).last := by
  have hxe := (out.cylc c).ht_even
  by_cases hbm : ∃ k, out.bMap c k = b
  swap
  · push Not at hbm
    exact absurd (out.liftDisc_blue c _ hbm) hb
  obtain ⟨kb, rfl⟩ := hbm
  rw [← out.pfirst_blue c kb, out.liftDisc_pfirst, out.cfirst_blue] at hb
  have hbr' : ∀ i, kb ≠ fw.railBlue i := fun i h => hbr i (by rw [h])
  obtain ⟨he1, he2⟩ := out.liftRail_ends c fw hx2 i
  rw [he1, he2, ← out.pfirst_blue c kb, ← out.pfirst_blue c (fw.railBlue i),
    ← out.pfirst_red c (fw.railRed i)]
  have hpar : ∀ k : Fin (x / 2), fw.onDiscarded ((out.cylc c).red k).first →
      Crosses S.sites (out.pfirst c ⟨x / 2 + kb.1, by wr_omega⟩) (out.pfirst c ⟨k.1, by wr_omega⟩)
        (out.pfirst c ⟨x / 2 + (fw.railBlue i).1, by wr_omega⟩)
        (out.pfirst c ⟨(fw.railRed i).1, by wr_omega⟩) := by
    intro k hk
    have h := fw.hcross_cont_blue kb k hb hbr' hk i hi
    rw [(fw.hrail_ends i).1, (fw.hrail_ends i).2, ← out.cfirst_blue c kb, ← out.cfirst_red c k,
      ← out.cfirst_blue c (fw.railBlue i), ← out.cfirst_red c (fw.railRed i)] at h
    refine (out.cross_transfer hS c _ _ _ _ ?_).mp h
    intro he
    have := congrArg Fin.val he
    dsimp only at this
    wr_omega
  by_cases hm : ∃ k, out.rMap c k = r
  · obtain ⟨k, rfl⟩ := hm
    rw [← out.pfirst_red c k] at hr ⊢
    rw [out.liftDisc_pfirst, out.cfirst_red] at hr
    exact hpar k hr
  · push Not at hm
    rw [out.liftDisc_red c _ hm] at hr
    have h := hpar _ hr
    rw [out.pfirst_red] at h
    refine out.cross_nearRed hS c hm ?_ ?_ ?_ h
    · intro he
      have := congrArg Fin.val he
      dsimp only at this
      wr_omega
    · intro he
      have := congrArg Fin.val he
      dsimp only at this
      wr_omega
    · intro he
      have hrr : out.nearRed c r = fw.railRed i := Fin.ext (Fin.mk.inj_iff.mp he)
      rw [hrr] at hr
      have := (fw.hrail_red_disc i).mp hr
      wr_omega

/-- The child radial path of the blue end of path `i`. -/
def railBI (i : Fin x') : Fin x :=
  ⟨x / 2 + (fw.railBlue i).1, by have := (fw.railBlue i).2; have := (out.cylc c).ht_even; wr_omega⟩

/-- The child radial path of the red end of path `i`. -/
def railRI (i : Fin x') : Fin x :=
  ⟨(fw.railRed i).1, by have := (fw.railRed i).2; wr_omega⟩

theorem cfirst_railBI (i : Fin x') :
    out.cfirst c (out.railBI c fw i) = ((out.cylc c).blue (fw.railBlue i)).first :=
  out.cfirst_blue c _

theorem cfirst_railRI (i : Fin x') :
    out.cfirst c (out.railRI c fw i) = ((out.cylc c).red (fw.railRed i)).first :=
  out.cfirst_red c _

theorem liftRail_eq (i : Fin x') :
    out.liftRail c fw i = legExtend (legAt (out.legs c)) (out.emb c).vEmb (out.emb c).eEmb
      (fw.rails i) ((out.railBI c fw i).1, (out.railRI c fw i).1) := by
  have hl : i.1 < fw.railPairs.length := by simp [FanWitness.railPairs]
  unfold liftRail
  rw [out.liftPaths_getD c (by simp [FanWitness.railPairs]) i.1 hl,
    out.railPairs_getElem c fw i hl]
  simp [railBI, railRI]

theorem liftRail_mem_verts (i : Fin x') (v : ℕ) :
    v ∈ (out.liftRail c fw i).verts ↔ v ∈ (out.legs c (out.railBI c fw i)).verts ∨
      (∃ a ∈ (fw.rails i).verts, (out.emb c).vEmb a = v) ∨
      v ∈ (out.legs c (out.railRI c fw i)).verts := by
  have hR := (fw.hrail_path i).1
  rw [out.liftRail_eq c fw i]
  unfold legExtend
  rw [legAt_fin, legAt_fin]
  rw [Path.mem_append3_verts_iff (out.leg_path c _).1 (by simpa [Path.embed] using hR)
    (Path.reverse_isPathIn (out.leg_path c _)).1]
  · simp only [Path.embed, Path.reverse, List.mem_map, List.mem_reverse]
  · rw [out.leg_last, Path.embed_first hR, (fw.hrail_ends i).1, out.cfirst_railBI]
  · rw [Path.embed_last hR, Path.reverse_first (out.leg_path c _).1, out.leg_last,
      (fw.hrail_ends i).2, out.cfirst_railRI]

theorem liftRail_mem_edges (i : Fin x') (e : ℕ) :
    e ∈ (out.liftRail c fw i).edges ↔ e ∈ (out.legs c (out.railBI c fw i)).edges ∨
      (∃ a ∈ (fw.rails i).edges, (out.emb c).eEmb a = e) ∨
      e ∈ (out.legs c (out.railRI c fw i)).edges := by
  rw [out.liftRail_eq c fw i]
  unfold legExtend
  rw [legAt_fin, legAt_fin]
  simp only [Path.append, Path.embed, Path.reverse, List.mem_append, List.mem_map,
    List.mem_reverse, or_assoc]

theorem liftTail_mem_verts (j : Fin (2 * B - 1)) (v : ℕ) :
    v ∈ (out.liftTail c fw j).verts ↔ (∃ a ∈ (fw.tails j).verts, (out.emb c).vEmb a = v) ∨
      v ∈ (out.legs c (out.tI c fw j)).verts := by
  unfold liftTail
  rw [Path.mem_append_verts_iff (by simpa [Path.embed] using (fw.htail_path j).1)
    (Path.reverse_isPathIn (out.leg_path c _)).1 (out.tail_join c fw j)]
  simp only [Path.embed, Path.reverse, List.mem_map, List.mem_reverse]

theorem liftTail_mem_edges (j : Fin (2 * B - 1)) (e : ℕ) :
    e ∈ (out.liftTail c fw j).edges ↔ (∃ a ∈ (fw.tails j).edges, (out.emb c).eEmb a = e) ∨
      e ∈ (out.legs c (out.tI c fw j)).edges := by
  simp only [liftTail, Path.append, Path.embed, Path.reverse, List.mem_append, List.mem_map,
    List.mem_reverse]

/-- A used radial path of a child fan is the radial path of its blue end, of a tail, or of a path
end. -/
theorem used_idx (hx2 : 2 ≤ x) {k : Fin x} (hk : k ∈ fw.usedRays) :
    k = out.bI c fw ∨ (∃ j, k = out.tI c fw j) ∨ (∃ i, k = out.railRI c fw i) ∨
      ∃ i, k = out.railBI c fw i := by
  have inj := out.cfirst_injective c
  rcases fw.used_cases hx2 hk with h | ⟨j, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
  · exact Or.inl (inj (h.trans (out.cfirst_bI c fw).symm))
  · exact Or.inr (Or.inl ⟨j, inj (h.trans (out.cfirst_tI c fw j).symm)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, inj (h.trans (out.cfirst_railRI c fw i).symm)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, inj (h.trans (out.cfirst_railBI c fw i).symm)⟩))

/-- The union of the lifted fan, in the form of `FanWitness.hunion_agree`. -/
def liftUnion : Subgraph where
  verts := {v | v ∈ out.liftSrc c fw ∨ (∃ i : Fin x', v ∈ (out.liftRail c fw i).verts) ∨
    (∃ j : Fin (2 * B - 1), v ∈ (out.liftTail c fw j).verts)}
  edges := {e | ∃ _h : e < S.graph.m, e ∈ out.liftSrcEdges c fw ∨
    (∃ i : Fin x', e ∈ (out.liftRail c fw i).edges) ∨
    (∃ j : Fin (2 * B - 1), e ∈ (out.liftTail c fw j).edges) ∨
    (∃ j : Fin (2 * B - 1), e = (out.emb c).eEmb (fw.attach j))}

theorem liftUnion_verts (hx2 : 2 ≤ x) :
    (out.liftUnion c fw).verts =
      (fw.union.extendByLegs (out.emb c).vEmb (out.emb c).eEmb (out.legs c) fw.usedRays).verts := by
  classical
  ext v
  simp only [liftUnion, Subgraph.extendByLegs, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
  constructor
  · rintro (hv | ⟨i, hv⟩ | ⟨j, hv⟩)
    · simp only [liftSrc, Finset.mem_union, Finset.mem_image, List.mem_toFinset] at hv
      rcases hv with ⟨a, ha, rfl⟩ | hv
      · exact Or.inl ⟨a, Or.inl ha, rfl⟩
      · exact Or.inr ⟨_, fw.hused_blue, hv⟩
    · rcases (out.liftRail_mem_verts c fw i v).mp hv with hv | ⟨a, ha, rfl⟩ | hv
      · exact Or.inr ⟨_, fw.hused_rail_b i, hv⟩
      · exact Or.inl ⟨a, Or.inr (Or.inl ⟨i, ha⟩), rfl⟩
      · exact Or.inr ⟨_, fw.hused_rail_r i, hv⟩
    · rcases (out.liftTail_mem_verts c fw j v).mp hv with ⟨a, ha, rfl⟩ | hv
      · exact Or.inl ⟨a, Or.inr (Or.inr ⟨j, ha⟩), rfl⟩
      · exact Or.inr ⟨_, fw.hused_tail j, hv⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨k, hk, hv⟩)
    · rcases ha with ha | ⟨i, ha⟩ | ⟨j, ha⟩
      · left
        simp only [liftSrc, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr (Or.inl ⟨i, (out.liftRail_mem_verts c fw i _).mpr
          (Or.inr (Or.inl ⟨a, ha, rfl⟩))⟩)
      · exact Or.inr (Or.inr ⟨j, (out.liftTail_mem_verts c fw j _).mpr (Or.inl ⟨a, ha, rfl⟩)⟩)
    · rcases out.used_idx c fw hx2 hk with rfl | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · left
        simp only [liftSrc, Finset.mem_union, List.mem_toFinset]
        exact Or.inr hv
      · exact Or.inr (Or.inr ⟨j, (out.liftTail_mem_verts c fw j _).mpr (Or.inr hv)⟩)
      · exact Or.inr (Or.inl ⟨i, (out.liftRail_mem_verts c fw i _).mpr (Or.inr (Or.inr hv))⟩)
      · exact Or.inr (Or.inl ⟨i, (out.liftRail_mem_verts c fw i _).mpr (Or.inl hv)⟩)

theorem liftUnion_edges (hx2 : 2 ≤ x) :
    (out.liftUnion c fw).edges =
      (fw.union.extendByLegs (out.emb c).vEmb (out.emb c).eEmb (out.legs c) fw.usedRays).edges := by
  ext e
  simp only [liftUnion, Subgraph.extendByLegs, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨-, he | ⟨i, he⟩ | ⟨j, he⟩ | ⟨j, rfl⟩⟩
    · rcases he with ⟨a, ha, rfl⟩ | he
      · exact Or.inl ⟨a, ⟨(fw.hsrcE a ha).fst, Or.inl ha⟩, rfl⟩
      · exact Or.inr ⟨_, fw.hused_blue, he⟩
    · rcases (out.liftRail_mem_edges c fw i e).mp he with he | ⟨a, ha, rfl⟩ | he
      · exact Or.inr ⟨_, fw.hused_rail_b i, he⟩
      · exact Or.inl ⟨a, ⟨Path.edges_mem (fw.hrail_path i) ha, Or.inr (Or.inl ⟨i, ha⟩)⟩, rfl⟩
      · exact Or.inr ⟨_, fw.hused_rail_r i, he⟩
    · rcases (out.liftTail_mem_edges c fw j e).mp he with ⟨a, ha, rfl⟩ | he
      · exact Or.inl ⟨a, ⟨Path.edges_mem (fw.htail_path j) ha,
          Or.inr (Or.inr (Or.inl ⟨j, ha⟩))⟩, rfl⟩
      · exact Or.inr ⟨_, fw.hused_tail j, he⟩
    · exact Or.inl ⟨_, ⟨(fw.hattach j).fst, Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))⟩, rfl⟩
  · rintro (⟨a, ⟨ha, hs⟩, rfl⟩ | ⟨k, hk, he⟩)
    · refine ⟨(out.emb c).he_lt a ha, ?_⟩
      rcases hs with hs | ⟨i, hs⟩ | ⟨j, hs⟩ | ⟨j, rfl⟩
      · exact Or.inl (Or.inl ⟨a, hs, rfl⟩)
      · exact Or.inr (Or.inl ⟨i, (out.liftRail_mem_edges c fw i _).mpr
          (Or.inr (Or.inl ⟨a, hs, rfl⟩))⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, (out.liftTail_mem_edges c fw j _).mpr
          (Or.inl ⟨a, hs, rfl⟩)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))
    · refine ⟨Path.edges_mem (out.leg_path c k) he, ?_⟩
      rcases out.used_idx c fw hx2 hk with rfl | ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl (Or.inr he)
      · exact Or.inr (Or.inr (Or.inl ⟨j, (out.liftTail_mem_edges c fw j _).mpr (Or.inr he)⟩))
      · exact Or.inr (Or.inl ⟨i, (out.liftRail_mem_edges c fw i _).mpr (Or.inr (Or.inr he))⟩)
      · exact Or.inr (Or.inl ⟨i, (out.liftRail_mem_edges c fw i _).mpr (Or.inl he)⟩)

/-- The used parent radial paths of a lifted fan. -/
def liftUsed : Finset (Fin t) := fw.usedRays.image (out.pray c)

/-- **The lifted fan agrees with its radial paths on `O_{t-2}`** (from `Lemma108Out.extend_sub`). -/
theorem liftUnion_agree (hx2 : 2 ≤ x) :
    (out.liftUnion c fw).AgreesOn (unionPaths ((out.liftUsed c fw).toList.map cyl.allRadials))
      (cyl.outerAt ⟨t - 2, by wr_omega⟩) := by
  classical
  have h := (out.extend_sub c fw.union fw.usedRays fw.union_sub (fw.union_supported hx2)).2.2
  have e : unionPaths ((out.liftUsed c fw).toList.map cyl.allRadials) =
      raysOn (fun idx => cyl.allRadials (out.pray c idx)) fw.usedRays := by
    unfold unionPaths raysOn liftUsed
    congr 1
    · ext v
      simp only [Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList, Finset.mem_image]
      constructor
      · rintro ⟨P, ⟨k, ⟨a, ha, rfl⟩, rfl⟩, hv⟩
        exact ⟨a, ha, hv⟩
      · rintro ⟨a, ha, hv⟩
        exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, hv⟩
    · ext v
      simp only [Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList, Finset.mem_image]
      constructor
      · rintro ⟨P, ⟨k, ⟨a, ha, rfl⟩, rfl⟩, hv⟩
        exact ⟨a, ha, hv⟩
      · rintro ⟨a, ha, hv⟩
        exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, hv⟩
  unfold Subgraph.AgreesOn
  rw [e, out.liftUnion_verts c fw hx2, out.liftUnion_edges c fw hx2]
  exact h

theorem liftDisc_red_iff (idx : Fin (x / 2)) :
    out.liftDisc c fw.onDiscarded (cyl.red (out.rMap c idx)).first ↔
      fw.onDiscarded ((out.cylc c).red idx).first := by
  rw [← out.pfirst_red, out.liftDisc_pfirst, out.cfirst_red]

theorem liftDisc_blue_iff (idx : Fin (x / 2)) :
    out.liftDisc c fw.onDiscarded (cyl.blue (out.bMap c idx)).first ↔
      fw.onDiscarded ((out.cylc c).blue idx).first := by
  rw [← out.pfirst_blue, out.liftDisc_pfirst, out.cfirst_blue]

/-- **A fan of child `c` lifts to a fan of the parent**: the paths,
the set and the tails are extended by the legs of their radial paths, and the break is moved to the
parent society vertices (`Lemma108Out.liftDisc`). -/
theorem lift_fan (hS : S.sites.Nodup) (hx2 : 2 ≤ x) :
    ∃ fw' : FanWitness S cyl B x',
      (∀ i, {v | v ∈ (fw'.rails i).verts} ⊆ out.liftV c {v | v ∈ (fw.rails i).verts} ∧
        fw'.railRed i = out.rMap c (fw.railRed i) ∧
        fw'.railBlue i = out.bMap c (fw.railBlue i)) ∧
      (fw'.srcSet : Set ℕ) ⊆ out.liftV c (fw.srcSet : Set ℕ) ∧
      fw'.blueIdx = out.bMap c fw.blueIdx ∧
      (∀ j, {v | v ∈ (fw'.tails j).verts} ⊆ out.liftV c {v | v ∈ (fw.tails j).verts} ∧
        fw'.tailRed j = out.rMap c (fw.tailRed j)) ∧
      (∀ idx : Fin (x / 2), fw'.onDiscarded (cyl.red (out.rMap c idx)).first ↔
        fw.onDiscarded ((out.cylc c).red idx).first) ∧
      (∀ idx : Fin (x / 2), fw'.onDiscarded (cyl.blue (out.bMap c idx)).first ↔
        fw.onDiscarded ((out.cylc c).blue idx).first) := by
  classical
  have hL := out.liftRail_link c fw hx2
  have hlen : ∀ i : Fin x', i.1 < (out.liftPairs c fw.railPairs).length := fun i => by
    simp [liftPairs, FanWitness.railPairs]
  have hdisj : ∀ {A A' : Set ℕ} {P P' : Path}, Disjoint A A' →
      {v | v ∈ P.verts} ⊆ out.liftV c A → {v | v ∈ P'.verts} ⊆ out.liftV c A' →
      Disjoint {v | v ∈ P.verts} {v | v ∈ P'.verts} := fun h h1 h2 =>
    (out.liftV_disj c h).mono h1 h2
  have hsrcR : ∀ i : Fin x', Disjoint {v | v ∈ (fw.rails i).verts} (fw.srcSet : Set ℕ) :=
    fun i => Set.disjoint_left.mpr fun v hv => fw.hsrc_off_rails i v hv
  have hsrcT : ∀ j, Disjoint {v | v ∈ (fw.tails j).verts} (fw.srcSet : Set ℕ) :=
    fun j => Set.disjoint_left.mpr fun v hv => fw.htail_off_src j v hv
  refine ⟨{
    hx_even := fw.hx_even
    rails := out.liftRail c fw
    railRed := fun i => out.rMap c (fw.railRed i)
    railBlue := fun i => out.bMap c (fw.railBlue i)
    hrail_path := fun i => (hL.2.1.2.1 i.1 (hlen i)).1
    hrail_ends := out.liftRail_ends c fw hx2
    hrail_proper := fun i => hL.2.2.1 i.1 (hlen i)
    hrail_disj := fun i₁ i₂ hne =>
      hL.2.1.2.2 i₁.1 (hlen i₁) i₂.1 (hlen i₂) (Fin.val_ne_of_ne hne)
    srcSet := out.liftSrc c fw
    srcEdges := out.liftSrcEdges c fw
    blueIdx := out.bMap c fw.blueIdx
    hsrc_sub := fun v hv => out.liftV_lt c (out.liftSrc_sub c fw hx2 hv)
    hsrcE := ?_
    hsrc_conn := fun u hu v hv => out.liftSrc_conn c fw hu hv
    hblue_mem := ?_
    hsrc_sites := fun v hv hs => out.liftSrc_sites c fw hx2 hv hs
    hsrc_off_rails := fun i v hv hv' => Set.disjoint_left.mp
      ((out.liftV_disj c (hsrcR i)).mono (out.liftRail_sub c fw hx2 i)
        (out.liftSrc_sub c fw hx2)) hv hv'
    tails := out.liftTail c fw
    tailRed := fun j => out.rMap c (fw.tailRed j)
    attach := fun j => (out.emb c).eEmb (fw.attach j)
    htail_path := out.liftTail_path c fw hx2
    htail_end := out.liftTail_last c fw
    htail_sites := fun j v hv hs => out.liftTail_sites c fw hx2 j hv hs
    htail_disj := fun j₁ j₂ hne => hdisj (fw.htail_disj j₁ j₂ hne)
      (out.liftTail_sub c fw hx2 j₁) (out.liftTail_sub c fw hx2 j₂)
    htail_off_src := fun j v hv hv' => Set.disjoint_left.mp
      ((out.liftV_disj c (hsrcT j)).mono (out.liftTail_sub c fw hx2 j)
        (out.liftSrc_sub c fw hx2)) hv hv'
    htail_off_rails := fun i j => hdisj (fw.htail_off_rails i j)
      (out.liftRail_sub c fw hx2 i) (out.liftTail_sub c fw hx2 j)
    hattach := ?_
    onDiscarded := out.liftDisc c fw.onDiscarded
    hblue_disc := (out.liftDisc_blue_iff c fw fw.blueIdx).mpr fw.hblue_disc
    htail_cont := fun j h => fw.htail_cont j ((out.liftDisc_red_iff c fw _).mp h)
    hrail_red_disc := fun i => (out.liftDisc_red_iff c fw _).trans (fw.hrail_red_disc i)
    hcross_disc_blue := fun r hr i hi => out.lift_cross_disc c fw hS hx2 r hr i hi
    hcross_cont_blue := fun b r hb hbr hr i hi => out.lift_cross_cont c fw hS hx2 b r hb hbr hr i hi
    usedRays := out.liftUsed c fw
    hused_blue := Finset.mem_image.mpr ⟨_, fw.hused_blue, out.pray_blue c fw.blueIdx⟩
    hused_tail := fun j => Finset.mem_image.mpr ⟨_, fw.hused_tail j, out.pray_red c (fw.tailRed j)⟩
    hused_rail_r := fun i =>
      Finset.mem_image.mpr ⟨_, fw.hused_rail_r i, out.pray_red c (fw.railRed i)⟩
    hused_rail_b := fun i =>
      Finset.mem_image.mpr ⟨_, fw.hused_rail_b i, out.pray_blue c (fw.railBlue i)⟩
    hunion_agree := fun _ => out.liftUnion_agree c fw hx2 }, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro e he
    rcases he with ⟨a, ha, rfl⟩ | he
    · obtain ⟨h, h1, h2⟩ := fw.hsrcE a ha
      refine ⟨(out.emb c).he_lt a h, ?_⟩
      rw [(out.emb c).he_ends a h]
      exact ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ h1)),
        Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ h2))⟩
    · obtain ⟨h, h1, h2⟩ := Path.edge_ends_mem (out.leg_path c (out.bI c fw)) he
      exact ⟨h, Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr h1)),
        Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr h2))⟩
  · show (cyl.blue (out.bMap c fw.blueIdx)).first ∈ out.liftSrc c fw
    rw [← out.pfirst_bI, ← out.leg_first]
    exact Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr
      (Path.first_mem_verts (out.leg_path c _).1)))
  · intro j
    obtain ⟨h, a, ha, hj⟩ := fw.hattach j
    refine ⟨(out.emb c).he_lt _ h, (out.emb c).vEmb a,
      Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ ha)), ?_⟩
    show Joins _ _ (out.liftTail c fw j).first
    rw [(out.emb c).he_ends _ h, out.liftTail_first]
    rcases hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨congrArg _ e1, congrArg _ e2⟩
    · exact Or.inr ⟨congrArg _ e1, congrArg _ e2⟩
  · exact fun i => ⟨out.liftRail_sub c fw hx2 i, rfl, rfl⟩
  · exact out.liftSrc_sub c fw hx2
  · exact fun j => ⟨out.liftTail_sub c fw hx2 j, rfl⟩
  · exact out.liftDisc_red_iff c fw
  · exact out.liftDisc_blue_iff c fw

end FanPieces

end Lemma108Out

end

end MinorDecomp

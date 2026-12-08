module

public import MinorDecomp.Bridge.GM13Wall
public import MinorDecomp.Grid.WallBuild
public import MinorDecomp.Wram.Incidence
public import WordRAM.Std.Adjacency

import GraphMinor.GM13.Section9Subwalls
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Wall Encoding, Concrete Spaced Candidate Subwalls, and Off-Wall Escape Paths for Claim 13.A

This file provides the pure layout and graph-theoretic bridges for the linear-time Word-RAM
implementation of **Claim 13.A** (`claim:flat-wall`, Section 13;
`[RS95, (9.4), (9.6)]`):

1. **Flat wall encoding** (`wallBranchTable`, `wallHorizVerts`, `wallVertVerts`, `wallHorizEdges`,
   `wallVertEdges`): represents a labelled `Q × Q` wall `W` in `G` by a flat branch-vertex table
   of length `2 * Q^2` and CSR arrays of the horizontal/vertical edge-subdivision paths, with
   linear total size (`≤ 2 * G.n + 2 * G.m + 4`).
2. **Concrete spaced candidate subwalls** (`claim13AT`, `claim13AR`, `claim13AStep`, `claim13AJ0`,
   `claim13AR0`, `candSubwall`): explicit runtime-computable coordinates `(r₀(a), j₀)` for the
   `t = p^2 + k₁ + k₂ + p.choose 2` proper `(2h + 3) × (2h + 3)` subwalls inside a
   `claim13AHeight p h × claim13AHeight p h` wall `W`, proved to match `GM13.Wall.subwallAt` at
   pairwise Fig. 1 distance `≥ claim13AR p`.
3. **Off-wall graph bridge** (`offWallGraph`, `isDividing_iff_no_offWall_escape`): characterizes
   dividing subwalls of `W` in `G' = (G \ Z) ∪ W` by absence of off-wall escape paths in
   `offWallGraph G W Z` (edges of `G \ E(W)` with both endpoints outside `Z`), enabling one BFS
   pass to simultaneously test dividingness and extract a shortest `H`-path witness.
-/

@[expose] public section

namespace MinorDecomp.Wall

open Set Function Classical
open GraphMinor GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM13
open WordRAM.Std MinorDecomp.Wram

local notation "V(" G ")" => _root_.Graph.vertexSet G
local notation "E(" G ")" => _root_.Graph.edgeSet G

/-! ## 1. Flat Word-RAM encoding of a `Q × Q` wall `W` in `G` -/

/-- Flat branch-vertex table of length `Q * (2 * Q)` for a `Q × Q` wall `W`: entry
`i * (2 * Q) + j` holds `W.subdiv.vertMap (gridVertex (2 * Q) i j)` for active coordinates and `0`
for the two deleted elementary corners. -/
def wallBranchTable {G : Graph} {Q : ℕ} (W : Wall G Q Q) : List ℕ :=
  (List.range (Q * (2 * Q))).map fun idx =>
    let i := idx / (2 * Q)
    let j := idx % (2 * Q)
    if isElemWallCorner Q Q i j then 0
    else W.subdiv.vertMap (gridVertex (2 * Q) i j)

/-- Horizontal edge-path vertex lists indexed by `e = i * (2 * Q - 1) + j < Q * (2 * Q - 1)`. -/
def wallHorizVerts {G : Graph} {Q : ℕ} (W : Wall G Q Q) (e : ℕ) : List ℕ :=
  let w := 2 * Q - 1
  if w = 0 then []
  else
    let i := e / w
    let j := e % w
    if i < Q ∧ j + 1 < 2 * Q ∧
        isElemWallCorner Q Q i j = false ∧ isElemWallCorner Q Q i (j + 1) = false then
      (W.subdiv.edgePath s(gridVertex (2 * Q) i j, gridVertex (2 * Q) i (j + 1))).verts
    else []

/-- Horizontal edge-path edge-ID lists indexed by `e = i * (2 * Q - 1) + j < Q * (2 * Q - 1)`. -/
def wallHorizEdges {G : Graph} {Q : ℕ} (W : Wall G Q Q) (e : ℕ) : List ℕ :=
  let w := 2 * Q - 1
  if w = 0 then []
  else
    let i := e / w
    let j := e % w
    if i < Q ∧ j + 1 < 2 * Q ∧
        isElemWallCorner Q Q i j = false ∧ isElemWallCorner Q Q i (j + 1) = false then
      (W.subdiv.edgePath s(gridVertex (2 * Q) i j, gridVertex (2 * Q) i (j + 1))).edges
    else []

/-- Vertical edge-path vertex lists indexed by `e = i * (2 * Q) + j < (Q - 1) * (2 * Q)`. -/
def wallVertVerts {G : Graph} {Q : ℕ} (W : Wall G Q Q) (e : ℕ) : List ℕ :=
  let w := 2 * Q
  if w = 0 then []
  else
    let i := e / w
    let j := e % w
    if i + 1 < Q ∧ j < 2 * Q ∧ i % 2 = j % 2 ∧
        isElemWallCorner Q Q i j = false ∧ isElemWallCorner Q Q (i + 1) j = false then
      (W.subdiv.edgePath s(gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j)).verts
    else []

/-- Vertical edge-path edge-ID lists indexed by `e = i * (2 * Q) + j < (Q - 1) * (2 * Q)`. -/
def wallVertEdges {G : Graph} {Q : ℕ} (W : Wall G Q Q) (e : ℕ) : List ℕ :=
  let w := 2 * Q
  if w = 0 then []
  else
    let i := e / w
    let j := e % w
    if i + 1 < Q ∧ j < 2 * Q ∧ i % 2 = j % 2 ∧
        isElemWallCorner Q Q i j = false ∧ isElemWallCorner Q Q (i + 1) j = false then
      (W.subdiv.edgePath s(gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j)).edges
    else []

theorem wallBranchTable_length {G : Graph} {Q : ℕ} (W : Wall G Q Q) :
    (wallBranchTable W).length = Q * (2 * Q) := by
  simp [wallBranchTable]

theorem wallBranchTable_getElem {G : Graph} {Q : ℕ} (W : Wall G Q Q)
    {i j : ℕ} (hi : i < Q) (hj : j < 2 * Q) (hnc : isElemWallCorner Q Q i j = false) :
    have hidx : i * (2 * Q) + j < (wallBranchTable W).length := by
      rw [wallBranchTable_length]
      have h1 : (i + 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (i + 1) * (2 * Q) = i * (2 * Q) + 2 * Q := by ring
      wr_omega
    (wallBranchTable W)[i * (2 * Q) + j]'hidx = W.subdiv.vertMap (gridVertex (2 * Q) i j) := by
  intro hidx
  have hpos : 0 < 2 * Q := by wr_omega
  have hdiv : (i * (2 * Q) + j) / (2 * Q) = i := by
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i * (2 * Q) + j) % (2 * Q) = j := by
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  simp only [wallBranchTable, List.getElem_map, List.getElem_range, hdiv, hmod, hnc, Bool.false_eq_true,
    ↓reduceIte]

/-- Active vertices of a `Q × Q` wall (`Q ≥ 2`) have cardinality `2 * Q * Q - 2 ≤ G.n`, so
`Q * (2 * Q) ≤ G.n + 2`. -/
theorem wall_grid_size_le {G : Graph} {Q : ℕ} (hQ : 2 ≤ Q) (W : Wall G Q Q) :
    Q * (2 * Q) ≤ G.n + 2 := by
  have hcard_le : (elemWallVerts Q Q).card ≤ G.n := by
    have himg : (elemWallVerts Q Q).image W.subdiv.vertMap ⊆ Finset.range G.n := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      exact Finset.mem_range.mpr (W.subdiv.vertMap_lt u hu)
    have hinj : Set.InjOn W.subdiv.vertMap (elemWallVerts Q Q : Set ℕ) :=
      fun u hu v hv h => W.subdiv.vertMap_inj u hu v hv h
    calc (elemWallVerts Q Q).card
        = ((elemWallVerts Q Q).image W.subdiv.vertMap).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range G.n).card := Finset.card_le_card himg
      _ = G.n := Finset.card_range G.n
  -- Every grid index `idx < Q * (2 * Q)` except the 2 corners lies in `elemWallVerts Q Q`.
  let c1 : ℕ := gridVertex (2 * Q) 0 (2 * Q - 1)
  let c2 : ℕ := gridVertex (2 * Q) (Q - 1) (if Q % 2 = 0 then 2 * Q - 1 else 0)
  have hsub : Finset.range (Q * (2 * Q)) ⊆ elemWallVerts Q Q ∪ {c1, c2} := by
    intro idx hidx
    have hlt : idx < Q * (2 * Q) := Finset.mem_range.mp hidx
    have hpos : 0 < 2 * Q := by wr_omega
    let i := idx / (2 * Q)
    let j := idx % (2 * Q)
    have hj : j < 2 * Q := Nat.mod_lt idx hpos
    have hi : i < Q := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [Nat.mul_comm] using hlt)
    have heq : idx = gridVertex (2 * Q) i j := by
      dsimp [gridVertex, i, j]
      have hdm := Nat.div_add_mod idx (2 * Q)
      rw [Nat.mul_comm] at hdm; wr_omega
    by_cases hc : isElemWallCorner Q Q i j = false
    · exact Finset.mem_union_left _ (heq ▸ gridVertex_mem_elemWallVerts hi hj hc)
    · apply Finset.mem_union_right
      have hct : isElemWallCorner Q Q i j = true := by cases h : isElemWallCorner Q Q i j <;> simp_all
      simp only [isElemWallCorner, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hct
      rcases hct with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.mem_insert_self _ _ |> fun h => by rwa [heq, h1, h2]
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun h => by rwa [heq, h1, h2]
  have h1 : (Finset.range (Q * (2 * Q))).card ≤ (elemWallVerts Q Q ∪ {c1, c2}).card :=
    Finset.card_le_card hsub
  have h2 : (elemWallVerts Q Q ∪ {c1, c2}).card ≤ (elemWallVerts Q Q).card + ({c1, c2} : Finset ℕ).card :=
    Finset.card_union_le _ _
  have h3 : ({c1, c2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_range] at h1
  wr_omega

/-- General sum-of-lengths bound for pairwise disjoint lists of elements in `Fin M`. -/
private lemma start_disjoint_nodup_le (K M : ℕ) (f : ℕ → List ℕ)
    (hnd : ∀ i < K, (f i).Nodup)
    (hlt : ∀ i < K, ∀ x ∈ f i, x < M)
    (hdisj : ∀ i < K, ∀ j < K, i ≠ j → ∀ x ∈ f i, x ∉ f j) :
    start f K ≤ M := by
  have haux : ∀ k ≤ K,
      ∃ S : Finset ℕ, S ⊆ Finset.range M ∧ S.card = start f k ∧
        ∀ x ∈ S, ∃ i < k, x ∈ f i := by
    intro k
    induction k with
    | zero =>
      intro _; exact ⟨∅, Finset.empty_subset _, by simp [start], by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨S, hSM, hScard, hSmem⟩ := ih (by wr_omega)
      have hdisjS : Disjoint S (f k).toFinset := by
        rw [Finset.disjoint_left]
        intro x hxS hxf
        obtain ⟨i, hik, hxi⟩ := hSmem x hxS
        exact hdisj i (by wr_omega) k (by wr_omega) (by wr_omega) x hxi (List.mem_toFinset.mp hxf)
      refine ⟨S ∪ (f k).toFinset, Finset.union_subset hSM (fun x hx => Finset.mem_range.mpr
        (hlt k (by wr_omega) x (List.mem_toFinset.mp hx))), ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisjS, hScard, List.toFinset_card_of_nodup (hnd k (by wr_omega))]
        simp [start, List.range_succ, List.map_append, List.sum_append]
      · intro x hx
        rcases Finset.mem_union.mp hx with hxS | hxf
        · obtain ⟨i, hik, hxi⟩ := hSmem x hxS; exact ⟨i, by wr_omega, hxi⟩
        · exact ⟨k, by wr_omega, List.mem_toFinset.mp hxf⟩
  obtain ⟨S, hSM, hScard, _⟩ := haux K le_rfl
  have := Finset.card_le_card hSM
  rw [Finset.card_range] at this
  wr_omega

/-- Distinct edge paths of a `Wall G Q Q` have nodup edge lists inside `Fin G.m`, pairwise disjoint. -/
private lemma wall_edgePath_edges_nodup {G : Graph} (_hG : G.IsValid) {P : Path}
    (hP : P.IsPathIn G {x | x < G.n} {e | e < G.m}) : P.edges.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  apply Fin.ext
  by_contra hne
  have hne_ab : a ≠ b := fun h => hne (by subst h; rfl)
  have hEL : P.edges.length + 1 = P.verts.length := hP.2.2.1
  obtain ⟨hma, _, hja⟩ := hP.2.2.2.2 ⟨a, ha⟩
  obtain ⟨hmb, _, hjb⟩ := hP.2.2.2.2 ⟨b, hb⟩
  have hed : G.edge ⟨P.edges[a]'ha, hma⟩ = G.edge ⟨P.edges[b]'hb, hmb⟩ := by
    congr 1; exact Fin.ext heq
  simp only [Fin.getElem_fin] at hja hjb
  rw [hed] at hja
  rw [List.getD_eq_getElem _ _ (by wr_omega : a < P.verts.length),
      List.getD_eq_getElem _ _ (by wr_omega : a + 1 < P.verts.length)] at hja
  rw [List.getD_eq_getElem _ _ (by wr_omega : b < P.verts.length),
      List.getD_eq_getElem _ _ (by wr_omega : b + 1 < P.verts.length)] at hjb
  rcases hja with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjb with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have := (List.Nodup.getElem_inj_iff hP.2.1).mp (h1.symm.trans h3); wr_omega
  · have ha1 := (List.Nodup.getElem_inj_iff hP.2.1).mp (h1.symm.trans h3)
    have ha2 := (List.Nodup.getElem_inj_iff hP.2.1).mp (h2.symm.trans h4); wr_omega
  · have ha1 := (List.Nodup.getElem_inj_iff hP.2.1).mp (h1.symm.trans h3)
    have ha2 := (List.Nodup.getElem_inj_iff hP.2.1).mp (h2.symm.trans h4); wr_omega
  · have := (List.Nodup.getElem_inj_iff hP.2.1).mp (h1.symm.trans h3); wr_omega

private lemma wall_edgePath_edges_disj_sym2 {G : Graph} {Q : ℕ} (W : Wall G Q Q)
    {u₁ v₁ u₂ v₂ : ℕ} (hu₁ : u₁ ∈ elemWallVerts Q Q) (hv₁ : v₁ ∈ elemWallVerts Q Q)
    (h1 : (elemWallAdj Q Q).Adj u₁ v₁)
    (hu₂ : u₂ ∈ elemWallVerts Q Q) (hv₂ : v₂ ∈ elemWallVerts Q Q)
    (h2 : (elemWallAdj Q Q).Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    {e : ℕ} (he₁ : e ∈ (W.subdiv.edgePath s(u₁, v₁)).edges) :
    e ∉ (W.subdiv.edgePath s(u₂, v₂)).edges := by
  intro he₂
  wr_set P₁ := W.subdiv.edgePath s(u₁, v₁)
  wr_set P₂ := W.subdiv.edgePath s(u₂, v₂)
  have hV₁ := W.subdiv.edgePath_valid u₁ hu₁ v₁ hv₁ h1
  have hV₂ := W.subdiv.edgePath_valid u₂ hu₂ v₂ hv₂ h2
  rcases List.mem_iff_getElem.mp he₁ with ⟨a, ha, rfl⟩
  rcases List.mem_iff_getElem.mp he₂ with ⟨b, hb, heq⟩
  obtain ⟨hma, _, hja⟩ := hV₁.1.2.2.2.2 ⟨a, ha⟩
  obtain ⟨hmb, _, hjb⟩ := hV₂.1.2.2.2.2 ⟨b, hb⟩
  have hed : G.edge ⟨P₁.edges[a]'ha, hma⟩ = G.edge ⟨P₂.edges[b]'hb, hmb⟩ := by
    congr 1; exact Fin.ext heq.symm
  have hEL₁ : P₁.edges.length + 1 = P₁.verts.length := hV₁.1.2.2.1
  have hEL₂ : P₂.edges.length + 1 = P₂.verts.length := hV₂.1.2.2.1
  simp only [Fin.getElem_fin] at hja hjb
  rw [hed] at hja
  rw [List.getD_eq_getElem _ _ (by wr_omega : a < P₁.verts.length),
      List.getD_eq_getElem _ _ (by wr_omega : a + 1 < P₁.verts.length)] at hja
  rw [List.getD_eq_getElem _ _ (by wr_omega : b < P₂.verts.length),
      List.getD_eq_getElem _ _ (by wr_omega : b + 1 < P₂.verts.length)] at hjb
  wr_set x₁ := P₁.verts[a]'(by wr_omega); wr_set x₂ := P₁.verts[a + 1]'(by wr_omega)
  have hx12_ne : x₁ ≠ x₂ := fun h => by
    have := (List.Nodup.getElem_inj_iff hV₁.1.2.1).mp h; wr_omega
  have hboth₂ : x₁ ∈ P₂.verts ∧ x₂ ∈ P₂.verts := by
    rcases hja with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> rcases hjb with ⟨h3', h4'⟩ | ⟨h3', h4'⟩
    · exact ⟨by rw [← h1', h3']; exact List.getElem_mem _, by rw [← h2', h4']; exact List.getElem_mem _⟩
    · exact ⟨by rw [← h1', h3']; exact List.getElem_mem _, by rw [← h2', h4']; exact List.getElem_mem _⟩
    · exact ⟨by rw [← h2', h4']; exact List.getElem_mem _, by rw [← h1', h3']; exact List.getElem_mem _⟩
    · exact ⟨by rw [← h2', h4']; exact List.getElem_mem _, by rw [← h1', h3']; exact List.getElem_mem _⟩
  have hmem_inner : ∀ {P : Path} (hP : P.verts ≠ []) {x : ℕ},
      x ∈ P.verts → x ≠ P.first → x ≠ P.last → x ∈ P.inner := by
    intro P hP x hx hf hl
    rcases List.mem_iff_getElem.mp hx with ⟨k, hk, hgk⟩
    have h0eq : P.verts[0]'(List.length_pos_of_ne_nil hP) = P.first := by
      have haux : ∀ (l : List ℕ) (hl : l ≠ []), l[0]'(List.length_pos_of_ne_nil hl) = l.headD 0 := by
        intro l hl; cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl
      exact haux P.verts hP
    have hleq : P.verts[P.verts.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hP) Nat.one_pos) = P.last := by
      unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hP) Nat.one_pos)]; rfl
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hf (by
      have : P.verts[0]'(List.length_pos_of_ne_nil hP) = P.verts[k]'hk := by congr 1; exact h0.symm
      exact (this.trans hgk).symm.trans h0eq)
    have hkl : k + 1 < P.verts.length := by
      by_contra hge; have hkeq : k = P.verts.length - 1 := by wr_omega
      exact hl ((by simpa [hkeq] using hgk : P.verts[P.verts.length - 1]'(by wr_omega) = x).symm.trans hleq)
    unfold Path.inner; rw [List.mem_iff_getElem]
    refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; wr_omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]
    have : k - 1 + 1 = k := by wr_omega
    simpa only [this] using hgk
  have hend₁ : ∀ {x : ℕ}, x ∈ P₁.verts → x ∈ P₂.verts → x = W.subdiv.vertMap u₁ ∨ x = W.subdiv.vertMap v₁ := by
    intro x hx1 hx2
    by_cases h1f : x = P₁.first
    · rcases hV₁.2 with ⟨hf, _⟩ | ⟨hf, _⟩
      · exact Or.inl (h1f.trans hf)
      · exact Or.inr (h1f.trans hf)
    · by_cases h1l : x = P₁.last
      · rcases hV₁.2 with ⟨_, hl⟩ | ⟨_, hl⟩
        · exact Or.inr (h1l.trans hl)
        · exact Or.inl (h1l.trans hl)
      · exact (W.subdiv.edgePath_disjoint u₁ hu₁ v₁ hv₁ h1 u₂ hu₂ v₂ hv₂ h2 hne x
          (hmem_inner hV₁.1.1 hx1 h1f h1l) hx2).elim
  have hend₂ : ∀ {x : ℕ}, x ∈ P₁.verts → x ∈ P₂.verts → x = W.subdiv.vertMap u₂ ∨ x = W.subdiv.vertMap v₂ := by
    intro x hx1 hx2
    by_cases h2f : x = P₂.first
    · rcases hV₂.2 with ⟨hf, _⟩ | ⟨hf, _⟩
      · exact Or.inl (h2f.trans hf)
      · exact Or.inr (h2f.trans hf)
    · by_cases h2l : x = P₂.last
      · rcases hV₂.2 with ⟨_, hl⟩ | ⟨_, hl⟩
        · exact Or.inr (h2l.trans hl)
        · exact Or.inl (h2l.trans hl)
      · exact (W.subdiv.edgePath_disjoint u₂ hu₂ v₂ hv₂ h2 u₁ hu₁ v₁ hv₁ h1 hne.symm x
          (hmem_inner hV₂.1.1 hx2 h2f h2l) hx1).elim
  have h1x₁ := hend₁ (List.getElem_mem _) hboth₂.1
  have h1x₂ := hend₁ (List.getElem_mem _) hboth₂.2
  have h2x₁ := hend₂ (List.getElem_mem _) hboth₂.1
  have h2x₂ := hend₂ (List.getElem_mem _) hboth₂.2
  rcases h1x₁ with h1a | h1a <;> rcases h1x₂ with h1b | h1b
  · exact hx12_ne (h1a.trans h1b.symm)
  · rcases h2x₁ with h2a | h2a <;> rcases h2x₂ with h2b | h2b
    · exact hx12_ne (h2a.trans h2b.symm)
    · have hu := W.subdiv.vertMap_inj u₁ hu₁ u₂ hu₂ (h1a.symm.trans h2a)
      have hv := W.subdiv.vertMap_inj v₁ hv₁ v₂ hv₂ (h1b.symm.trans h2b)
      exact hne (by rw [hu, hv])
    · have hu := W.subdiv.vertMap_inj u₁ hu₁ v₂ hv₂ (h1a.symm.trans h2a)
      have hv := W.subdiv.vertMap_inj v₁ hv₁ u₂ hu₂ (h1b.symm.trans h2b)
      exact hne (by rw [hu, hv, Sym2.eq_swap])
    · exact hx12_ne (h2a.trans h2b.symm)
  · rcases h2x₁ with h2a | h2a <;> rcases h2x₂ with h2b | h2b
    · exact hx12_ne (h2a.trans h2b.symm)
    · have hu := W.subdiv.vertMap_inj v₁ hv₁ u₂ hu₂ (h1a.symm.trans h2a)
      have hv := W.subdiv.vertMap_inj u₁ hu₁ v₂ hv₂ (h1b.symm.trans h2b)
      exact hne (by rw [hu, hv, Sym2.eq_swap])
    · have hu := W.subdiv.vertMap_inj v₁ hv₁ v₂ hv₂ (h1a.symm.trans h2a)
      have hv := W.subdiv.vertMap_inj u₁ hu₁ u₂ hu₂ (h1b.symm.trans h2b)
      exact hne (by rw [hu, hv])
    · exact hx12_ne (h2a.trans h2b.symm)
  · exact hx12_ne (h1a.trans h1b.symm)

/-- Total edge-ID count across all horizontal wall paths is at most `G.m`. -/
theorem start_wallHorizEdges_le {G : Graph} (hG : G.IsValid) {Q : ℕ} (hQ : 2 ≤ Q)
    (W : Wall G Q Q) :
    start (wallHorizEdges W) (Q * (2 * Q - 1)) ≤ G.m := by
  have hw0 : 2 * Q - 1 ≠ 0 := by wr_omega
  apply start_disjoint_nodup_le (Q * (2 * Q - 1)) G.m (wallHorizEdges W)
  · intro e _
    unfold wallHorizEdges; simp only [hw0, ↓reduceIte]
    split_ifs with hc
    · exact wall_edgePath_edges_nodup hG (W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts hc.1 (by wr_omega) hc.2.2.1)
        _ (gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2)
        ⟨_, _, _, _, rfl, rfl, hc.1, by wr_omega, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩).1
    · exact List.nodup_nil
  · intro e _ x hx
    unfold wallHorizEdges at hx; simp only [hw0, ↓reduceIte] at hx
    split_ifs at hx with hc
    · have hV := (W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts hc.1 (by wr_omega) hc.2.2.1)
        _ (gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2)
        ⟨_, _, _, _, rfl, rfl, hc.1, by wr_omega, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩).1
      rcases List.mem_iff_getElem.mp hx with ⟨a, ha, rfl⟩
      exact (hV.2.2.2.2 ⟨a, ha⟩).1
    · simp at hx
  · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
    unfold wallHorizEdges at hx₁ hx₂; simp only [hw0, ↓reduceIte] at hx₁ hx₂
    split_ifs at hx₁ with hc₁
    · split_ifs at hx₂ with hc₂
      · have hsym_ne : s(gridVertex (2 * Q) (e₁ / (2 * Q - 1)) (e₁ % (2 * Q - 1)),
            gridVertex (2 * Q) (e₁ / (2 * Q - 1)) (e₁ % (2 * Q - 1) + 1)) ≠
          s(gridVertex (2 * Q) (e₂ / (2 * Q - 1)) (e₂ % (2 * Q - 1)),
            gridVertex (2 * Q) (e₂ / (2 * Q - 1)) (e₂ % (2 * Q - 1) + 1)) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hg := gridVertex_inj (by wr_omega) (by wr_omega) h1
            have hdiv1 := Nat.div_add_mod e₁ (2 * Q - 1)
            have hdiv2 := Nat.div_add_mod e₂ (2 * Q - 1)
            rw [hg.1, hg.2] at hdiv1; exact hne (by wr_omega)
          · have hg1 := gridVertex_inj (by wr_omega) (by wr_omega) h1
            have hg2 := gridVertex_inj (by wr_omega) (by wr_omega) h2
            wr_omega
        exact wall_edgePath_edges_disj_sym2 W
          (gridVertex_mem_elemWallVerts hc₁.1 (by wr_omega) hc₁.2.2.1)
          (gridVertex_mem_elemWallVerts hc₁.1 hc₁.2.1 hc₁.2.2.2)
          ⟨_, _, _, _, rfl, rfl, hc₁.1, by wr_omega, hc₁.1, hc₁.2.1, hc₁.2.2.1, hc₁.2.2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩
          (gridVertex_mem_elemWallVerts hc₂.1 (by wr_omega) hc₂.2.2.1)
          (gridVertex_mem_elemWallVerts hc₂.1 hc₂.2.1 hc₂.2.2.2)
          ⟨_, _, _, _, rfl, rfl, hc₂.1, by wr_omega, hc₂.1, hc₂.2.1, hc₂.2.2.1, hc₂.2.2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩
          hsym_ne hx₁ hx₂
      · simp at hx₂
    · simp at hx₁

/-- Total edge-ID count across all vertical wall paths is at most `G.m`. -/
theorem start_wallVertEdges_le {G : Graph} (hG : G.IsValid) {Q : ℕ} (hQ : 2 ≤ Q)
    (W : Wall G Q Q) :
    start (wallVertEdges W) ((Q - 1) * (2 * Q)) ≤ G.m := by
  have hw0 : 2 * Q ≠ 0 := by wr_omega
  apply start_disjoint_nodup_le ((Q - 1) * (2 * Q)) G.m (wallVertEdges W)
  · intro e _
    unfold wallVertEdges; simp only [hw0, ↓reduceIte]
    split_ifs with hc
    · exact wall_edgePath_edges_nodup hG (W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts (by wr_omega) hc.2.1 hc.2.2.2.1)
        _ (gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2.2)
        ⟨_, _, _, _, rfl, rfl, by wr_omega, hc.2.1, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2,
          Or.inr ⟨rfl, Or.inl ⟨rfl, hc.2.2.1⟩⟩⟩).1
    · exact List.nodup_nil
  · intro e _ x hx
    unfold wallVertEdges at hx; simp only [hw0, ↓reduceIte] at hx
    split_ifs at hx with hc
    · have hV := (W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts (by wr_omega) hc.2.1 hc.2.2.2.1)
        _ (gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2.2)
        ⟨_, _, _, _, rfl, rfl, by wr_omega, hc.2.1, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2,
          Or.inr ⟨rfl, Or.inl ⟨rfl, hc.2.2.1⟩⟩⟩).1
      rcases List.mem_iff_getElem.mp hx with ⟨a, ha, rfl⟩
      exact (hV.2.2.2.2 ⟨a, ha⟩).1
    · simp at hx
  · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
    unfold wallVertEdges at hx₁ hx₂; simp only [hw0, ↓reduceIte] at hx₁ hx₂
    split_ifs at hx₁ with hc₁
    · split_ifs at hx₂ with hc₂
      · have hsym_ne : s(gridVertex (2 * Q) (e₁ / (2 * Q)) (e₁ % (2 * Q)),
            gridVertex (2 * Q) (e₁ / (2 * Q) + 1) (e₁ % (2 * Q))) ≠
          s(gridVertex (2 * Q) (e₂ / (2 * Q)) (e₂ % (2 * Q)),
            gridVertex (2 * Q) (e₂ / (2 * Q) + 1) (e₂ % (2 * Q))) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hg := gridVertex_inj hc₁.2.1 hc₂.2.1 h1
            have hdiv1 := Nat.div_add_mod e₁ (2 * Q)
            have hdiv2 := Nat.div_add_mod e₂ (2 * Q)
            rw [hg.1, hg.2] at hdiv1; exact hne (by wr_omega)
          · have hg1 := gridVertex_inj hc₁.2.1 hc₂.2.1 h1
            have hg2 := gridVertex_inj hc₁.2.1 hc₂.2.1 h2
            wr_omega
        exact wall_edgePath_edges_disj_sym2 W
          (gridVertex_mem_elemWallVerts (by wr_omega) hc₁.2.1 hc₁.2.2.2.1)
          (gridVertex_mem_elemWallVerts hc₁.1 hc₁.2.1 hc₁.2.2.2.2)
          ⟨_, _, _, _, rfl, rfl, by wr_omega, hc₁.2.1, hc₁.1, hc₁.2.1, hc₁.2.2.2.1, hc₁.2.2.2.2,
            Or.inr ⟨rfl, Or.inl ⟨rfl, hc₁.2.2.1⟩⟩⟩
          (gridVertex_mem_elemWallVerts (by wr_omega) hc₂.2.1 hc₂.2.2.2.1)
          (gridVertex_mem_elemWallVerts hc₂.1 hc₂.2.1 hc₂.2.2.2.2)
          ⟨_, _, _, _, rfl, rfl, by wr_omega, hc₂.2.1, hc₂.1, hc₂.2.1, hc₂.2.2.2.1, hc₂.2.2.2.2,
            Or.inr ⟨rfl, Or.inl ⟨rfl, hc₂.2.2.1⟩⟩⟩
          hsym_ne hx₁ hx₂
      · simp at hx₂
    · simp at hx₁

private lemma start_le_add_of_le (K : ℕ) (f g : ℕ → List ℕ)
    (hle : ∀ i < K, (f i).length ≤ (g i).length + 1) :
    start f K ≤ start g K + K := by
  induction K with
  | zero => simp [start]
  | succ k ih =>
    have h1 := ih (fun i hi => hle i (by wr_omega))
    have h2 := hle k (by wr_omega)
    simp only [start, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton] at h1 ⊢
    wr_omega

/-- Total vertex count across all horizontal wall paths is at most `G.m + G.n + 2`. -/
theorem start_wallHorizVerts_le {G : Graph} (hG : G.IsValid) {Q : ℕ} (hQ : 2 ≤ Q)
    (W : Wall G Q Q) :
    start (wallHorizVerts W) (Q * (2 * Q - 1)) ≤ G.m + G.n + 2 := by
  have hw0 : 2 * Q - 1 ≠ 0 := by wr_omega
  have h1 : start (wallHorizVerts W) (Q * (2 * Q - 1)) ≤
      start (wallHorizEdges W) (Q * (2 * Q - 1)) + Q * (2 * Q - 1) := by
    apply start_le_add_of_le
    intro e _
    unfold wallHorizVerts wallHorizEdges; simp only [hw0, ↓reduceIte]
    split_ifs with hc
    · have hV := (W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts hc.1 (by wr_omega) hc.2.2.1)
        _ (gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2)
        ⟨_, _, _, _, rfl, rfl, hc.1, by wr_omega, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩).1
      have hEL : (W.subdiv.edgePath s(gridVertex (2 * Q) (e / (2 * Q - 1)) (e % (2 * Q - 1)),
          gridVertex (2 * Q) (e / (2 * Q - 1)) (e % (2 * Q - 1) + 1))).edges.length + 1 =
        (W.subdiv.edgePath s(gridVertex (2 * Q) (e / (2 * Q - 1)) (e % (2 * Q - 1)),
          gridVertex (2 * Q) (e / (2 * Q - 1)) (e % (2 * Q - 1) + 1))).verts.length := hV.2.2.1
      wr_omega
    · simp
  have h2 := start_wallHorizEdges_le hG hQ W
  have h3 := wall_grid_size_le hQ W
  have h4 : Q * (2 * Q - 1) ≤ Q * (2 * Q) := Nat.mul_le_mul_left Q (by wr_omega)
  wr_omega

/-- Total vertex count across all vertical wall paths is at most `G.m + G.n + 2`. -/
theorem start_wallVertVerts_le {G : Graph} (hG : G.IsValid) {Q : ℕ} (hQ : 2 ≤ Q)
    (W : Wall G Q Q) :
    start (wallVertVerts W) ((Q - 1) * (2 * Q)) ≤ G.m + G.n + 2 := by
  have hw0 : 2 * Q ≠ 0 := by wr_omega
  have h1 : start (wallVertVerts W) ((Q - 1) * (2 * Q)) ≤
      start (wallVertEdges W) ((Q - 1) * (2 * Q)) + (Q - 1) * (2 * Q) := by
    apply start_le_add_of_le
    intro e _
    unfold wallVertVerts wallVertEdges; simp only [hw0, ↓reduceIte]
    split_ifs with hc
    · have hV := (W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts (by wr_omega) hc.2.1 hc.2.2.2.1)
        _ (gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2.2)
        ⟨_, _, _, _, rfl, rfl, by wr_omega, hc.2.1, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2,
          Or.inr ⟨rfl, Or.inl ⟨rfl, hc.2.2.1⟩⟩⟩).1
      have hEL : (W.subdiv.edgePath s(gridVertex (2 * Q) (e / (2 * Q)) (e % (2 * Q)),
          gridVertex (2 * Q) (e / (2 * Q) + 1) (e % (2 * Q)))).edges.length + 1 =
        (W.subdiv.edgePath s(gridVertex (2 * Q) (e / (2 * Q)) (e % (2 * Q)),
          gridVertex (2 * Q) (e / (2 * Q) + 1) (e % (2 * Q)))).verts.length := hV.2.2.1
      wr_omega
    · simp
  have h2 := start_wallVertEdges_le hG hQ W
  have h3 := wall_grid_size_le hQ W
  have h4 : (Q - 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right (2 * Q) (by wr_omega)
  wr_omega

/-! ## 2. Concrete spaced candidate subwall coordinates for Claim 13.A -/

/-- Number `t` of candidate `(2h + 3) × (2h + 3)` subwalls placed in `W` for Claim 13.A. -/
def claim13AT (p : ℕ) : ℕ :=
  p ^ 2 + GM13.theorem_9_3_boundK p + GM13.theorem_9_1_boundK p + p.choose 2

/-- Pairwise Fig. 1 separation distance `r` between candidate subwalls for Claim 13.A. -/
def claim13AR (p : ℕ) : ℕ :=
  max (GM13.theorem_9_3_boundR p) (max (GM13.theorem_9_1_boundR p) 1)

/-- Vertical step between consecutive candidate subwalls in `W`. -/
def claim13AStep (p h : ℕ) : ℕ :=
  4 * h + 2 * claim13AR p + 12

/-- Fixed horizontal grid column offset `j₀` of all `claim13AT p` candidate subwalls in `W`. -/
def claim13AJ0 (p h : ℕ) : ℕ :=
  2 * claim13AHeight p h - 2 * (2 * h + 3) - (2 * claim13AR p + 6)

/-- Vertical grid row offset `r₀(a)` of the `a`-th candidate subwall in `W`. -/
def claim13AR0 (p h a : ℕ) : ℕ :=
  (a + 1) * claim13AStep p h

theorem claim13AHeight_sub_one_ge (p h : ℕ) :
    (claim13AT p + 1) * claim13AStep p h ≤ claim13AHeight p h - 1 := by
  rw [claim13AHeight_eq]
  unfold GM13.theorem_9_6_boundH GM13.theorem_9_6_boundHOf
    claim13AT claim13AStep claim13AR GM13.theorem_9_3_boundR GM13.theorem_9_1_boundR
  dsimp only
  wr_set A := p ^ 2 + GM13.theorem_9_3_boundK p + GM13.theorem_9_1_boundK p + p.choose 2 + 1
  wr_set R := max (GM13.theorem_9_3_boundROf GM07.vModelExplicit p)
    (max (GM13.theorem_9_1_boundROf GM07.vModelExplicit p) 1)
  have heq : A * (4 * h + 2 * R + 12) = 2 * (A * (2 * (h + 1) + R + 4)) := by ring
  have hmul : 2 * (A * (2 * (h + 1) + R + 4) + p ^ 2 + 2) =
      2 * (A * (2 * (h + 1) + R + 4)) + 2 * p ^ 2 + 4 := by ring
  wr_omega

theorem claim13AR0_add_le (p h a : ℕ) (ha : a < claim13AT p) :
    claim13AR0 p h a + (2 * h + 3) ≤ claim13AHeight p h := by
  have hH := claim13AHeight_sub_one_ge p h
  have h1 : (a + 2) * claim13AStep p h ≤ (claim13AT p + 1) * claim13AStep p h :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have h2 : (a + 2) * claim13AStep p h = (a + 1) * claim13AStep p h + claim13AStep p h := by ring
  unfold claim13AR0 claim13AStep at *
  wr_omega

theorem claim13AJ0_add_le (p h : ℕ) :
    claim13AJ0 p h + 2 * (2 * h + 3) ≤ 2 * claim13AHeight p h := by
  have hH := claim13AHeight_sub_one_ge p h
  have h1 : 1 * claim13AStep p h ≤ (claim13AT p + 1) * claim13AStep p h :=
    Nat.mul_le_mul_right _ (by wr_omega)
  unfold claim13AJ0 claim13AStep at *
  wr_omega

theorem claim13AR0_j0_parity (p h a : ℕ) :
    claim13AR0 p h a % 2 = claim13AJ0 p h % 2 := by
  have h1 : claim13AStep p h % 2 = 0 := by unfold claim13AStep; wr_omega
  have h2 : claim13AR0 p h a % 2 = 0 := by
    unfold claim13AR0; rw [Nat.mul_mod, h1]; simp
  have h3 : claim13AJ0 p h % 2 = 0 := by
    have hH := claim13AHeight_sub_one_ge p h
    have h1' : 1 * claim13AStep p h ≤ (claim13AT p + 1) * claim13AStep p h :=
      Nat.mul_le_mul_right _ (by wr_omega)
    unfold claim13AJ0 claim13AStep at *; wr_omega
  wr_omega

/-- Non-corner preservation for the `a`-th candidate `(2h + 3) × (2h + 3)` subwall of `W`. -/
theorem candSubwall_nc {p h a : ℕ} (ha : a < claim13AT p) :
    ∀ i j, i < 2 * h + 3 → j < 2 * (2 * h + 3) →
      isElemWallCorner (2 * h + 3) (2 * h + 3) i j = false →
      isElemWallCorner (claim13AHeight p h) (claim13AHeight p h)
        (claim13AR0 p h a + i) (claim13AJ0 p h + j) = false := by
  intro i j hi hj _
  have hr0_pos : 0 < claim13AR0 p h a := by unfold claim13AR0 claim13AStep; positivity
  have hr0_hi : claim13AR0 p h a + (2 * h + 3) < claim13AHeight p h := by
    have hH := claim13AHeight_sub_one_ge p h
    have h1 : (a + 2) * claim13AStep p h ≤ (claim13AT p + 1) * claim13AStep p h :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (a + 2) * claim13AStep p h = (a + 1) * claim13AStep p h + claim13AStep p h := by ring
    unfold claim13AR0 claim13AStep at *; wr_omega
  rw [isElemWallCorner_eq_false_iff]
  split_ifs <;> refine ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩

/-- The `a`-th concrete `(2h + 3) × (2h + 3)` proper subwall of `W : Wall G Q Q`. -/
noncomputable def candSubwall {G : Graph} {p h : ℕ}
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h)) (a : Fin (claim13AT p)) :
    Wall G (2 * h + 3) (2 * h + 3) :=
  W.properSubwall (2 * h + 3) (2 * h + 3) (claim13AR0 p h a.1) (claim13AJ0 p h)
    (by wr_omega) (by wr_omega) (claim13AR0_j0_parity p h a.1)
    (claim13AR0_add_le p h a.1 a.2) (claim13AJ0_add_le p h) (candSubwall_nc a.2)

theorem candSubwall_isProper {G : Graph} {p h : ℕ}
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h)) (a : Fin (claim13AT p)) :
    (candSubwall W a).IsProperSubwall W :=
  W.properSubwall_isProperSubwall _ _ _ _ (by wr_omega) (by wr_omega) (claim13AR0_j0_parity p h a.1)
    (claim13AR0_add_le p h a.1 a.2) (claim13AJ0_add_le p h) (candSubwall_nc a.2)

/-- The concrete `claim13AT p` candidate subwalls correspond to a Fig. 1 `GM13.DrawnWall` drawing
`H_drawn` of `W` and concrete `GM13.Wall.subwallAt` subwalls `H_sub` at pairwise Fig. 1 distance
`≥ claim13AR p`, matching `candSubwall W a` in `verts`, `perimeterVerts`, `insideVerts`, and
rotated `corners`. -/
theorem candSubwalls_gm13_spec {G : Graph} (hG : G.IsValid) {p h : ℕ}
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h)) :
    ∃ (H_drawn : GM13.DrawnWall ℕ ℕ) (H_sub : Fin (claim13AT p) → GM13.Wall ℕ ℕ),
      H_drawn.IsFigure1 ∧
      H_drawn.graph ≤ G.toGMGraph hG ∧
      V(H_drawn.graph) = W.verts ∧
      E(H_drawn.graph) = W.edges ∧
      (∀ a : Fin (claim13AT p), GM13.IsProperSubwallOf (H_sub a) H_drawn.toWall) ∧
      (∀ a : Fin (claim13AT p), (H_sub a).height = 2 * (h + 1)) ∧
      (∀ a b : Fin (claim13AT p), a ≠ b →
        claim13AR p ≤ GM13.wallSubgraphDist H_drawn (H_sub a).graph (H_sub b).graph) ∧
      (∀ a : Fin (claim13AT p),
        (candSubwall W a).verts = V((H_sub a).graph) ∧
        (candSubwall W a).perimeterVerts = V((H_sub a).perimeter) ∧
        (candSubwall W a).insideVerts = (H_sub a).insideVerts ∧
        (candSubwall W a).corner 0 = (H_sub a).corner 3 ∧
        (candSubwall W a).corner 1 = (H_sub a).corner 0 ∧
        (candSubwall W a).corner 2 = (H_sub a).corner 1 ∧
        (candSubwall W a).corner 3 = (H_sub a).corner 2) := by
  let Q := claim13AHeight p h
  let Q' := 2 * h + 3
  let h_gm := 2 * (h + 1)
  let t := claim13AT p
  let r := claim13AR p
  let step := claim13AStep p h
  have hQ3 : 3 ≤ Q := claim13AHeight_ge_three p h
  have hQodd : Odd Q := claim13AHeight_odd p h
  have hQ'3 : 3 ≤ Q' := by dsimp [Q']; wr_omega
  have hQ'odd : Odd Q' := ⟨h + 1, by dsimp [Q']; wr_omega⟩
  obtain ⟨W_gm, hWgm_h, hWgm_le, hWgm_V, hWgm_E, hWgm_branch, hWgm_subP⟩ :=
    W.toGM13Wall hG hQ3 hQodd
  obtain ⟨H_drawn, hH_eq, hfig⟩ := W_gm.exists_drawnWall_isFigure1
  have hH_ht : H_drawn.height = Q - 1 := by rw [congrArg GM13.Wall.height hH_eq, hWgm_h]
  have hH_gr : H_drawn.graph = W_gm.graph := congrArg GM13.Wall.graph hH_eq
  have hheight : (t + 1) * (2 * h_gm + 2 * r + 8) ≤ H_drawn.height := by
    rw [hH_ht]
    have := claim13AHeight_sub_one_ge p h
    dsimp [t, h_gm, r, Q]; unfold claim13AStep at this
    simpa [show 2 * (2 * (h + 1)) + 2 * claim13AR p + 8 = 4 * h + 2 * claim13AR p + 12 by wr_omega] using this
  have h1_le : 2 * h_gm + 2 * r + 8 ≤ H_drawn.height := by
    have hmul : 1 * (2 * h_gm + 2 * r + 8) ≤ (t + 1) * (2 * h_gm + 2 * r + 8) :=
      Nat.mul_le_mul_right _ (Nat.succ_pos t)
    wr_omega
  have hle : h_gm ≤ H_drawn.height := by wr_omega
  let i_gm : ℕ := 2 * r + 6
  have hi_even : Even i_gm := ⟨r + 3, by dsimp [i_gm]; wr_omega⟩
  have hi_le : i_gm ≤ 2 * H_drawn.height - 2 * h_gm := by dsimp [i_gm]; wr_omega
  let j_gm (a : Fin t) : ℕ := (a.1 + 1) * step
  have hstep_eq : step = 2 * h_gm + 2 * r + 8 := by dsimp [step, h_gm, r]; unfold claim13AStep; wr_omega
  have hj_even (a : Fin t) : Even (j_gm a) :=
    ⟨(a.1 + 1) * (h_gm + r + 4), by dsimp [j_gm]; rw [hstep_eq]; ring⟩
  have hj_le (a : Fin t) : j_gm a ≤ H_drawn.height - h_gm := by
    have hmul : (a.1 + 2) * step ≤ (t + 1) * step := Nat.mul_le_mul_right step (by wr_omega)
    have hadd : (a.1 + 1) * step + step = (a.1 + 2) * step := by ring
    change (a.1 + 1) * step ≤ H_drawn.height - h_gm
    rw [hstep_eq] at hmul hadd ⊢; wr_omega
  let H_sub (a : Fin t) : GM13.Wall ℕ ℕ :=
    H_drawn.toWall.subwallAt i_gm (j_gm a) h_gm (by dsimp [h_gm]; wr_omega) ⟨h + 1, by dsimp [h_gm]; wr_omega⟩
      hle hi_even (hj_even a) hi_le (hj_le a)
  have hsub_of : ∀ a : Fin t, (H_sub a).IsSubwallOf H_drawn.toWall := fun a =>
    H_drawn.toWall.subwallAt_isSubwallOf _ _ _ _ _ _ _ _ _ _
  have hdist : ∀ a b : Fin t, a ≠ b → r ≤ GM13.wallSubgraphDist H_drawn (H_sub a).graph (H_sub b).graph := by
    have hdist_lt : ∀ a b : Fin t, a.1 < b.1 →
        ∀ u ∈ V((H_sub a).graph), ∀ v ∈ V((H_sub b).graph), r ≤ H_drawn.dist u v := by
      intro a b hab u hu v hv
      rcases hfig with ⟨φ, Γ, hΓ, hU, hV⟩
      have huH : u ∈ V(H_drawn.graph) := (hsub_of a).graph_le'.vertexSet_mono hu
      have hvH : v ∈ V(H_drawn.graph) := (hsub_of b).graph_le'.vertexSet_mono hv
      let su : ℝ × ℝ := fig1PlaneEquiv.symm (Γ.iso.vertexEquiv ⟨u, huH⟩).1
      let sv : ℝ × ℝ := fig1PlaneEquiv.symm (Γ.iso.vertexEquiv ⟨v, hvH⟩).1
      have hbounds_u := hΓ.subwallAt_cellCode_bounds i_gm (j_gm a) h_gm (by dsimp [h_gm]; wr_omega)
        ⟨h + 1, by dsimp [h_gm]; wr_omega⟩ hle hi_even (hj_even a) hi_le (hj_le a) hu huH
      have hbounds_v := hΓ.subwallAt_cellCode_bounds i_gm (j_gm b) h_gm (by dsimp [h_gm]; wr_omega)
        ⟨h + 1, by dsimp [h_gm]; wr_omega⟩ hle hi_even (hj_even b) hi_le (hj_le b) hv hvH
      let X₀ : ℤ := (i_gm : ℤ) - 2
      let X₁ : ℤ := (i_gm : ℤ) + 2 * (h_gm : ℤ) + 4
      let y₀ : ℤ := (j_gm a : ℤ) - 1
      let y₁ : ℤ := (j_gm a : ℤ) + (h_gm : ℤ) + 2
      have hcu_in : inBrickBox X₀ X₁ y₀ y₁ (cellCode su) := by
        have hbu1 := hbounds_u.1; have hbu2 := hbounds_u.2.1
        have hbu3 := hbounds_u.2.2.1; have hbu4 := hbounds_u.2.2.2
        unfold inBrickBox; dsimp only [X₀, X₁, y₀, y₁, su]; split_ifs <;> wr_omega
      have hjb_ge : j_gm a + h_gm + 2 + r ≤ j_gm b := by
        have hmul : (a.1 + 2) * step ≤ (b.1 + 1) * step := Nat.mul_le_mul_right step (by wr_omega)
        have hadd : (a.1 + 1) * step + step = (a.1 + 2) * step := by ring
        change (a.1 + 1) * step + h_gm + 2 + r ≤ (b.1 + 1) * step
        rw [hstep_eq] at hmul hadd ⊢; wr_omega
      have hcv_out : ¬ inBrickBox (X₀ - 2 * (r : ℤ)) (X₁ + 2 * (r : ℤ)) (y₀ - (r : ℤ)) (y₁ + (r : ℤ)) (cellCode sv) := by
        intro hmem
        have h2 : (j_gm a : ℤ) + (h_gm : ℤ) + 2 + (r : ℤ) ≤ (j_gm b : ℤ) := by exact_mod_cast hjb_ge
        have h3 := hbounds_v.2.2.1; have h4 := hmem.2.1; dsimp only [y₁, sv] at h4; wr_omega
      have hpot_u : brickBoxPotential X₀ X₁ y₀ y₁ (r + 1) (cellCode su) = 0 :=
        brickBoxPotential_eq_zero_of_mem X₀ X₁ y₀ y₁ (r + 1) hcu_in
      have hpot_v : brickBoxPotential X₀ X₁ y₀ y₁ (r + 1) (cellCode sv) = (r : ℤ) + 1 :=
        brickBoxPotential_eq_of_not_mem X₀ X₁ y₀ y₁ r hcv_out
      have hh'1 : 1 ≤ H_drawn.height := by have := H_drawn.two_le_height; wr_omega
      have hja_ge : (r : ℤ) + 2 ≤ (j_gm a : ℤ) := by
        have h1' : 1 * step ≤ (a.1 + 1) * step := Nat.mul_le_mul_right step (by wr_omega)
        have hnat : r + 2 ≤ j_gm a := by change r + 2 ≤ (a.1 + 1) * step; rw [hstep_eq] at h1' ⊢; wr_omega
        exact_mod_cast hnat
      have hja_hi : (j_gm a : ℤ) + (h_gm : ℤ) + 3 + (r : ℤ) ≤ (H_drawn.height : ℤ) := by
        have hmul : (a.1 + 2) * step ≤ (t + 1) * step := Nat.mul_le_mul_right step (by wr_omega)
        have hadd : (a.1 + 1) * step + step = (a.1 + 2) * step := by ring
        have hnat : j_gm a + h_gm + 3 + r ≤ H_drawn.height := by
          change (a.1 + 1) * step + h_gm + 3 + r ≤ H_drawn.height; rw [hstep_eq] at hmul hadd ⊢; wr_omega
        exact_mod_cast hnat
      have hX1_hi : X₁ + 2 * ((r + 1 : ℕ) : ℤ) ≤ 2 * (H_drawn.height : ℤ) - 1 := by
        have hnat : i_gm + 2 * h_gm + 4 + 2 * (r + 1) ≤ 2 * H_drawn.height - 1 := by dsimp [i_gm]; wr_omega
        dsimp [X₁]; wr_omega
      have hstep_pot := brickBoxPotential_step (h' := H_drawn.height) (X₀ := X₀) (X₁ := X₁)
        (y₀ := y₀) (y₁ := y₁) hh'1 (by dsimp [X₀, i_gm]; wr_omega) (by dsimp [X₁, i_gm]; wr_omega)
        (r + 1) (by dsimp [X₀, i_gm]; wr_omega) hX1_hi
        (by dsimp [y₀]; wr_omega) (by dsimp [y₁]; wr_omega)
      have hpot_le := potential_le_planeWallDist_cellSet
        (fig1WallCells_not_square H_drawn.height)
        (brickBoxPotential X₀ X₁ y₀ y₁ (r + 1)) hstep_pot su sv
      have hdist_eq : H_drawn.dist u v =
          planeWallDist (fig1PlaneEquiv '' cellSet (fig1WallCells H_drawn.height))
            (fig1PlaneEquiv su) (fig1PlaneEquiv sv) := by
        dsimp [DrawnWall.dist, DrawnWall.planeDist]
        rw [hU, hV u huH, hV v hvH, planeWallDist_image_homeomorph φ, hΓ.drawing_U_eq,
          fig1WallSet_eq_cellSet H_drawn.height]
        have hsu_eq : fig1PlaneEquiv su = (Γ.iso.vertexEquiv ⟨u, huH⟩).1 := fig1PlaneEquiv.apply_symm_apply _
        have hsv_eq : fig1PlaneEquiv sv = (Γ.iso.vertexEquiv ⟨v, hvH⟩).1 := fig1PlaneEquiv.apply_symm_apply _
        rw [hsu_eq, hsv_eq]
      rw [hdist_eq]; rw [hpot_u, hpot_v] at hpot_le
      have hci : cellInd (fig1WallCells H_drawn.height) (cellCode su) ≤ 1 := by
        unfold cellInd; split_ifs <;> wr_omega
      wr_omega
    intro a b hab
    apply le_csInf
    · obtain ⟨u, hu⟩ := (H_sub a).vertexSet_nonempty
      obtain ⟨v, hv⟩ := (H_sub b).vertexSet_nonempty
      exact ⟨H_drawn.dist u v, u, hu, v, hv, rfl⟩
    · rintro d ⟨u, hu, v, hv, rfl⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact hdist_lt a b hlt u hu v hv
      · rw [H_drawn.dist_comm]; exact hdist_lt b a hgt v hv u hu
  refine ⟨H_drawn, H_sub, hfig, hH_gr ▸ hWgm_le, hH_gr ▸ hWgm_V, hH_gr ▸ hWgm_E,
    fun a => (hsub_of a).toIsProperSubwallOf, fun _ => rfl, hdist, ?_⟩
  intro a
  let r₀ := claim13AR0 p h a.1
  let j₀ := claim13AJ0 p h
  have hr0_eq : r₀ = j_gm a := rfl
  have hj0_eq : j₀ = 2 * Q - 2 * Q' - i_gm := rfl
  have hbranch_a : ∀ (pt : ℕ × ℕ) (hp' : pt ∈ GM13.elementaryWallVerts (H_sub a).height)
      (hp : GM13.wallShift i_gm (j_gm a) pt ∈ GM13.elementaryWallVerts W_gm.height),
      (H_sub a).branchVertex pt hp' = W_gm.branchVertex (GM13.wallShift i_gm (j_gm a) pt) hp := by
    intro pt hp' hp
    have hbr_eq : ∀ (W₁ W₂ : GM13.Wall ℕ ℕ) (_hW : W₁ = W₂) (q : ℕ × ℕ)
        (h1 : q ∈ GM13.elementaryWallVerts W₁.height) (h2 : q ∈ GM13.elementaryWallVerts W₂.height),
        W₁.branchVertex q h1 = W₂.branchVertex q h2 := by rintro W₁ _ rfl _ _ _; rfl
    exact hbr_eq H_drawn.toWall W_gm hH_eq _ (by rw [hH_eq]; exact hp) hp
  have hsubP_a : (H_sub a).subdivisionPaths = W_gm.subdivisionPaths := by
    change H_drawn.toWall.subdivisionPaths = W_gm.subdivisionPaths; rw [hH_eq]
  have hbaseG_a : (H_sub a).baseGraph = W_gm.baseGraph.induce
      ((fun pt : GM13.elementaryWallVerts W_gm.height => (W_gm.baseIso.vertexEquiv pt).1) ''
        {pt : GM13.elementaryWallVerts W_gm.height |
          ∃ q ∈ GM13.elementaryWallVerts (H_sub a).height, pt.1 = GM13.wallShift i_gm (j_gm a) q}) := by
    dsimp only [H_sub, GM13.Wall.subwallAt]; rw [hH_eq]
  have hQ'_eq : Q' - 1 = (H_sub a).height := by dsimp [Q', H_sub, GM13.Wall.subwallAt, h_gm]; wr_omega
  have hi_le_W : i_gm ≤ 2 * W_gm.height - 2 * (H_sub a).height := by
    rw [hWgm_h]; dsimp [H_sub, GM13.Wall.subwallAt]; rw [← hH_ht]; exact hi_le
  have hj_le_W : j_gm a ≤ W_gm.height - (H_sub a).height := by
    rw [hWgm_h]; dsimp [H_sub, GM13.Wall.subwallAt]; rw [← hH_ht]; exact hj_le a
  have hh_le_W : (H_sub a).height ≤ W_gm.height := by
    rw [hWgm_h]; dsimp [H_sub, GM13.Wall.subwallAt]; rw [← hH_ht]; exact hle
  have hshift_coord : ∀ pt : ℕ × ℕ, pt.1 < 2 * Q' → pt.2 < Q' →
      gmToElem Q (GM13.wallShift i_gm (j_gm a) pt) =
        gridVertex (2 * Q) (r₀ + pt.2) (j₀ + (2 * Q' - 1 - pt.1)) := by
    intro pt hp1 hp2
    have h2Q : 2 * Q' + i_gm ≤ 2 * Q := by
      have := claim13AHeight_sub_one_ge p h
      have h1' : 1 * claim13AStep p h ≤ (claim13AT p + 1) * claim13AStep p h := Nat.mul_le_mul_right _ (by wr_omega)
      dsimp [Q, Q', i_gm, r]; unfold claim13AStep at h1'; wr_omega
    dsimp [gmToElem, GM13.wallShift, r₀, j₀, hr0_eq, hj0_eq]
    congr 1
    · wr_omega
    · wr_omega
  have hWmid_vert : ∀ (pt : ℕ × ℕ) (hp' : pt ∈ GM13.elementaryWallVerts (H_sub a).height),
      (candSubwall W a).subdiv.vertMap (gmToElem Q' pt) = (H_sub a).branchVertex pt hp' := by
    intro pt hp'
    have hp_shift : GM13.wallShift i_gm (j_gm a) pt ∈ GM13.elementaryWallVerts W_gm.height := by
      rw [hWgm_h]; rcases hp' with ⟨h1, h2, hne0, hnel⟩
      dsimp only [GM13.elementaryWallVerts, GM13.wallShift, Set.mem_ofPred_eq]
      refine ⟨by wr_omega, by wr_omega,
        fun h => hne0 (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
          (by have := congrArg Prod.snd h; dsimp at this; wr_omega)),
        fun h => hnel (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
          (by have := congrArg Prod.snd h; dsimp at this; wr_omega))⟩
    rw [hbranch_a pt hp' hp_shift, hWgm_branch _ hp_shift,
      hshift_coord pt (by have := hp'.1; wr_omega) (by have := hp'.2.1; wr_omega)]
    exact W.properSubwall_vertMap Q' Q' r₀ j₀ (by wr_omega) (by wr_omega) (claim13AR0_j0_parity p h a.1)
      (claim13AR0_add_le p h a.1 a.2) (claim13AJ0_add_le p h) (candSubwall_nc a.2)
      (by have := hp'.1; wr_omega)
  have hWmid_edgePath : ∀ (pt qt : ℕ × ℕ) (hadj : GM13.elementaryWallAdj (H_sub a).height pt qt),
      have he' : s(pt, qt) ∈ E(GM13.elementaryWall (H_sub a).height) := ⟨pt, qt, hadj, rfl⟩
      V((H_sub a).subdivisionPaths ((H_sub a).baseIso.edgeEquiv ⟨s(pt, qt), he'⟩).1) =
        {v | v ∈ ((candSubwall W a).subdiv.edgePath s(gmToElem Q' pt, gmToElem Q' qt)).verts} := by
    intro pt qt hadj he'
    have heq_e := gm13_subwall_branch_eq hi_even (hj_even a) hh_le_W hi_le_W hj_le_W hbranch_a hsubP_a hbaseG_a hadj
    rw [hsubP_a, heq_e]
    have hshift_p : GM13.wallShift i_gm (j_gm a) pt ∈ GM13.elementaryWallVerts W_gm.height := by
      rw [hWgm_h]; rcases hadj.1 with ⟨h1, h2, hne0, hnel⟩
      dsimp only [GM13.elementaryWallVerts, GM13.wallShift, Set.mem_ofPred_eq]
      refine ⟨by wr_omega, by wr_omega,
        fun h => hne0 (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
          (by have := congrArg Prod.snd h; dsimp at this; wr_omega)),
        fun h => hnel (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
          (by have := congrArg Prod.snd h; dsimp at this; wr_omega))⟩
    have hshift_q : GM13.wallShift i_gm (j_gm a) qt ∈ GM13.elementaryWallVerts W_gm.height := by
      rw [hWgm_h]; rcases hadj.2.1 with ⟨h1, h2, hne0, hnel⟩
      dsimp only [GM13.elementaryWallVerts, GM13.wallShift, Set.mem_ofPred_eq]
      refine ⟨by wr_omega, by wr_omega,
        fun h => hne0 (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
          (by have := congrArg Prod.snd h; dsimp at this; wr_omega)),
        fun h => hnel (Prod.ext (by have := congrArg Prod.fst h; dsimp at this; wr_omega)
          (by have := congrArg Prod.snd h; dsimp at this; wr_omega))⟩
    have hshift_adj : GM13.elementaryWallAdj W_gm.height (GM13.wallShift i_gm (j_gm a) pt) (GM13.wallShift i_gm (j_gm a) qt) := by
      refine ⟨hshift_p, hshift_q, ?_⟩
      rcases hi_even with ⟨ki, hki⟩; rcases hj_even a with ⟨kj, hkj⟩
      have hki' : i_gm = ki + ki := hki
      have hkj' : j_gm a = kj + kj := hkj
      rcases hadj.2.2 with ⟨hy, hx⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨by dsimp [GM13.wallShift]; wr_omega, by dsimp [GM13.wallShift]; wr_omega⟩
      · refine Or.inr ⟨by dsimp [GM13.wallShift]; wr_omega, ?_⟩
        rcases hy with ⟨hs, ⟨m, hm⟩⟩ | ⟨hs, ⟨m, hm⟩⟩
        · exact Or.inl ⟨by dsimp [GM13.wallShift]; wr_omega, ⟨m + ki + kj, by dsimp [GM13.wallShift]; wr_omega⟩⟩
        · exact Or.inr ⟨by dsimp [GM13.wallShift]; wr_omega, ⟨m + ki + kj, by dsimp [GM13.wallShift]; wr_omega⟩⟩
    have hsp := (hWgm_subP _ ⟨_, _, hshift_adj, rfl⟩ _ _ rfl hshift_adj).1
    rw [hsp, hshift_coord pt (by have := hadj.1.1; wr_omega) (by have := hadj.1.2.1; wr_omega),
      hshift_coord qt (by have := hadj.2.1.1; wr_omega) (by have := hadj.2.1.2.1; wr_omega)]
    have hpt1 : 2 * Q' - 1 - pt.1 < 2 * Q' := by have := hadj.1.1; wr_omega
    have hqt1 : 2 * Q' - 1 - qt.1 < 2 * Q' := by have := hadj.2.1.1; wr_omega
    exact congrArg (fun P => {v | v ∈ P.verts})
      (W.properSubwall_edgePath Q' Q' r₀ j₀ (by wr_omega) (by wr_omega) (claim13AR0_j0_parity p h a.1)
        (claim13AR0_add_le p h a.1 a.2) (claim13AJ0_add_le p h) (candSubwall_nc a.2)
        hpt1 hqt1).symm
  have hverts_eq : (candSubwall W a).verts = V((H_sub a).graph) := by
    rw [(H_sub a).vertexSet_eq]; ext v; simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, hadj, hv⟩)
      · left
        have hp := hQ'_eq ▸ elemToGM_mem hQ'3 hQ'odd hu
        have hbv := hWmid_vert (elemToGM Q' u) hp
        rw [gmToElem_elemToGM hQ'3 hu] at hbv
        rw [hbv]; exact ((H_sub a).baseIso.vertexEquiv ⟨elemToGM Q' u, hp⟩).2
      · right
        have hp := hQ'_eq ▸ elemToGM_mem hQ'3 hQ'odd hu
        have hq := hQ'_eq ▸ elemToGM_mem hQ'3 hQ'odd hw
        have hadj' : GM13.elementaryWallAdj (H_sub a).height (elemToGM Q' u) (elemToGM Q' w) := by
          rw [← hQ'_eq]; exact (gmToElem_adj_iff hQ'3 hQ'odd).mpr
            ⟨elemToGM_mem hQ'3 hQ'odd hu, elemToGM_mem hQ'3 hQ'odd hw,
             by rw [gmToElem_elemToGM hQ'3 hu, gmToElem_elemToGM hQ'3 hw]; exact hadj⟩
        let e' : E(GM13.elementaryWall (H_sub a).height) := ⟨s(elemToGM Q' u, elemToGM Q' w), ⟨_, _, hadj', rfl⟩⟩
        refine ⟨((H_sub a).baseIso.edgeEquiv e').1, ((H_sub a).baseIso.edgeEquiv e').2, ?_⟩
        rw [hWmid_edgePath _ _ hadj', gmToElem_elemToGM hQ'3 hu, gmToElem_elemToGM hQ'3 hw]
        exact hv
    · rintro (hvB | ⟨e, heB, hvP⟩)
      · left
        let pt := (H_sub a).baseIso.vertexEquiv.symm ⟨v, hvB⟩
        refine ⟨gmToElem Q' pt.1, gmToElem_mem hQ'3 hQ'odd (hQ'_eq.symm ▸ pt.2), ?_⟩
        rw [hWmid_vert pt.1 pt.2]; simp [GM13.Wall.branchVertex, pt]
      · right
        let e₀ := (H_sub a).baseIso.edgeEquiv.symm ⟨e, heB⟩
        obtain ⟨pt, qt, hadj', he₀_eq⟩ := e₀.2
        have he_eq : e = ((H_sub a).baseIso.edgeEquiv ⟨s(pt, qt), ⟨pt, qt, hadj', rfl⟩⟩).1 := by
          have hsub : (⟨s(pt, qt), ⟨pt, qt, hadj', rfl⟩⟩ : E(GM13.elementaryWall (H_sub a).height)) = e₀ :=
            Subtype.ext he₀_eq.symm
          simpa [e₀] using (congrArg (fun x => ((H_sub a).baseIso.edgeEquiv x).1) hsub).symm
        rw [he_eq, hWmid_edgePath pt qt hadj'] at hvP
        exact ⟨gmToElem Q' pt, gmToElem_mem hQ'3 hQ'odd (hQ'_eq ▸ hadj'.1),
          gmToElem Q' qt, gmToElem_mem hQ'3 hQ'odd (hQ'_eq ▸ hadj'.2.1),
          ((gmToElem_adj_iff hQ'3 hQ'odd).mp (hQ'_eq ▸ hadj')).2.2, hvP⟩
  have hperim_eq : (candSubwall W a).perimeterVerts = V((H_sub a).perimeter) := by
    unfold GM13.Wall.perimeter; rw [GM09.vertexSet_subgraphSUnion]; ext v
    simp only [Wall.perimeterVerts, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, hadj, hv⟩)
      · have huV := elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu
        obtain ⟨i, j, hu_eq, hi, hj, hnc, hbd⟩ := (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mp hu
        subst hu_eq
        have hnbr : ∃ w ∈ elemWallOuterBoundary Q' Q', (elemWallAdj Q' Q').Adj (gridVertex (2 * Q') i j) w := by
          have hQ'par : ¬ Q' % 2 = 0 := by dsimp [Q']; wr_omega
          by_cases hj1 : j + 1 < 2 * Q' ∧ isElemWallCorner Q' Q' i (j + 1) = false ∧
              (i = 0 ∨ i = Q' - 1 ∨ j + 1 ≤ 1 ∨ 2 * Q' - 2 ≤ j + 1)
          · exact ⟨gridVertex (2 * Q') i (j + 1),
              (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr ⟨i, j + 1, rfl, hi, hj1.1, hj1.2.1, hj1.2.2⟩,
              ⟨i, j, i, j + 1, rfl, rfl, hi, hj, hi, hj1.1, hnc, hj1.2.1, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
          · by_cases hj0 : 0 < j ∧ isElemWallCorner Q' Q' i (j - 1) = false ∧
                (i = 0 ∨ i = Q' - 1 ∨ j - 1 ≤ 1 ∨ 2 * Q' - 2 ≤ j - 1)
            · exact ⟨gridVertex (2 * Q') i (j - 1),
                (mem_elemWallOuterBoundary_iff (by wr_omega) (by wr_omega)).mpr ⟨i, j - 1, rfl, hi, by wr_omega, hj0.2.1, hj0.2.2⟩,
                ⟨i, j, i, j - 1, rfl, rfl, hi, hj, hi, by wr_omega, hnc, hj0.2.1, Or.inl ⟨rfl, Or.inr (by wr_omega)⟩⟩⟩
            · exfalso
              have hite0 : (if Q' % 2 = 0 then 2 * Q' - 1 else 0) = 0 := by simp [hQ'par]
              rw [isElemWallCorner_eq_false_iff, hite0] at hnc
              by_cases h0 : j = 0 ∨ (i = Q' - 1 ∧ j = 1) ∨ (j = 2 * Q' - 2 ∧ 0 < i ∧ i < Q' - 1)
              · rcases h0 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, _, _⟩ <;>
                  (apply hj1; refine ⟨by wr_omega, ?_, by wr_omega⟩; rw [isElemWallCorner_eq_false_iff, hite0];
                   exact ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩)
              · push Not at h0
                apply hj0; refine ⟨by wr_omega, ?_, ?_⟩
                · rw [isElemWallCorner_eq_false_iff, hite0]
                  exact ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨h1, h2⟩ => h0.2.1 h1 (by wr_omega)⟩
                · rcases hbd with rfl | rfl | hjle | hjge
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · wr_omega
                  · by_cases hje : j = 2 * Q' - 2
                    · by_cases hi0 : i = 0; · exact Or.inl hi0
                      by_cases hi1 : i = Q' - 1; · exact Or.inr (Or.inl hi1)
                      exact absurd (h0.2.2 hje (by wr_omega)) (by wr_omega)
                    · wr_omega
        obtain ⟨w, hw, hadj⟩ := hnbr
        have hwV := elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hw
        have hp := elemToGM_mem hQ'3 hQ'odd huV
        have hq := elemToGM_mem hQ'3 hQ'odd hwV
        have hper_p := (gmToElem_perimeter_iff hQ'3 hQ'odd hp).mpr (by rw [gmToElem_elemToGM hQ'3 huV]; exact hu)
        have hper_q := (gmToElem_perimeter_iff hQ'3 hQ'odd hq).mpr (by rw [gmToElem_elemToGM hQ'3 hwV]; exact hw)
        have hadj' : GM13.elementaryWallAdj (H_sub a).height (elemToGM Q' (gridVertex (2 * Q') i j)) (elemToGM Q' w) := by
          rw [← hQ'_eq]; exact (gmToElem_adj_iff hQ'3 hQ'odd).mpr
            ⟨hp, hq, by rw [gmToElem_elemToGM hQ'3 huV, gmToElem_elemToGM hQ'3 hwV]; exact hadj⟩
        have he_per : s(elemToGM Q' (gridVertex (2 * Q') i j), elemToGM Q' w) ∈ E(GM13.elementaryWallPerimeter (H_sub a).height) :=
          ⟨_, _, ⟨hadj', rfl⟩, hQ'_eq ▸ hper_p, hQ'_eq ▸ hper_q⟩
        refine ⟨_, ⟨_, he_per, rfl⟩, ?_⟩
        rw [hWmid_edgePath _ _ hadj', gmToElem_elemToGM hQ'3 huV, gmToElem_elemToGM hQ'3 hwV]
        have hV := (candSubwall W a).subdiv.edgePath_valid _ huV _ hwV hadj
        rcases hV.2 with ⟨hf, _⟩ | ⟨_, hl⟩
        · rw [← hf]
          have hfirst_mem : ∀ (P : Path), P.verts ≠ [] → P.first ∈ P.verts := fun P hne => by
            cases h : P.verts with | nil => exact (hne h).elim | cons x xs => simp [Path.first, h]
          exact hfirst_mem _ hV.1.1
        · rw [← hl]; have hne := hV.1.1
          have hle' : ((candSubwall W a).subdiv.edgePath s(gridVertex (2 * Q') i j, w)).verts.getLast hne =
              ((candSubwall W a).subdiv.edgePath s(gridVertex (2 * Q') i j, w)).last := by
            unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]; rfl
          exact hle' ▸ List.getLast_mem hne
      · have huV := elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hu
        have hwV := elemWallOuterBoundary_subset_verts (by wr_omega) (by wr_omega) hw
        have hp := elemToGM_mem hQ'3 hQ'odd huV
        have hq := elemToGM_mem hQ'3 hQ'odd hwV
        have hper_p := (gmToElem_perimeter_iff hQ'3 hQ'odd hp).mpr (by rw [gmToElem_elemToGM hQ'3 huV]; exact hu)
        have hper_q := (gmToElem_perimeter_iff hQ'3 hQ'odd hq).mpr (by rw [gmToElem_elemToGM hQ'3 hwV]; exact hw)
        have hadj' : GM13.elementaryWallAdj (H_sub a).height (elemToGM Q' u) (elemToGM Q' w) := by
          rw [← hQ'_eq]; exact (gmToElem_adj_iff hQ'3 hQ'odd).mpr
            ⟨hp, hq, by rw [gmToElem_elemToGM hQ'3 huV, gmToElem_elemToGM hQ'3 hwV]; exact hadj⟩
        have he_per : s(elemToGM Q' u, elemToGM Q' w) ∈ E(GM13.elementaryWallPerimeter (H_sub a).height) :=
          ⟨_, _, ⟨hadj', rfl⟩, hQ'_eq ▸ hper_p, hQ'_eq ▸ hper_q⟩
        refine ⟨_, ⟨_, he_per, rfl⟩, ?_⟩
        rw [hWmid_edgePath _ _ hadj', gmToElem_elemToGM hQ'3 huV, gmToElem_elemToGM hQ'3 hwV]
        exact hv
    · rintro ⟨P, ⟨e₀, he₀, rfl⟩, hvP⟩
      rcases he₀ with ⟨pt, qt, ⟨hadj', he₀_eq⟩, hp_per, hq_per⟩
      have he_sub : (⟨e₀, ⟨pt, qt, hadj', he₀_eq⟩⟩ : E(GM13.elementaryWall (H_sub a).height)) =
          ⟨s(pt, qt), ⟨pt, qt, hadj', rfl⟩⟩ := Subtype.ext he₀_eq
      have hsub_eq : (H_sub a).subdivisionPaths ((H_sub a).baseIso.edgeEquiv ⟨e₀, ⟨pt, qt, hadj', he₀_eq⟩⟩).1 =
          (H_sub a).subdivisionPaths ((H_sub a).baseIso.edgeEquiv ⟨s(pt, qt), ⟨pt, qt, hadj', rfl⟩⟩).1 := by
        rw [he_sub]
      rw [hsub_eq, hWmid_edgePath pt qt hadj'] at hvP
      exact Or.inr ⟨gmToElem Q' pt, (gmToElem_perimeter_iff hQ'3 hQ'odd (hQ'_eq ▸ hadj'.1)).mp (hQ'_eq ▸ hp_per),
        gmToElem Q' qt, (gmToElem_perimeter_iff hQ'3 hQ'odd (hQ'_eq ▸ hadj'.2.1)).mp (hQ'_eq ▸ hq_per),
        ((gmToElem_adj_iff hQ'3 hQ'odd).mp (hQ'_eq ▸ hadj')).2.2, hvP⟩
  have hQ'par : Q' % 2 ≠ 0 := by dsimp [Q']; wr_omega
  refine ⟨hverts_eq, hperim_eq, by unfold Wall.insideVerts GM13.Wall.insideVerts; rw [hverts_eq, hperim_eq],
    ?_, ?_, ?_, ?_⟩
  · have hp : GM13.elementaryWallCorner (H_sub a).height 3 ∈ GM13.elementaryWallVerts (H_sub a).height := by
      have := (H_sub a).two_le_height; simp [GM13.elementaryWallCorner, GM13.elementaryWallVerts]; wr_omega
    rw [GM13.Wall.corner, ← hWmid_vert _ hp]
    dsimp [Wall.corner, elemWallCorner, gmToElem, GM13.elementaryWallCorner]; congr 1; congr 1; wr_omega
  · have hp : GM13.elementaryWallCorner (H_sub a).height 0 ∈ GM13.elementaryWallVerts (H_sub a).height := by
      have := (H_sub a).two_le_height; simp [GM13.elementaryWallCorner, GM13.elementaryWallVerts]; wr_omega
    rw [GM13.Wall.corner, ← hWmid_vert _ hp]
    dsimp [Wall.corner, elemWallCorner, gmToElem, GM13.elementaryWallCorner]; congr 1
  · have hp : GM13.elementaryWallCorner (H_sub a).height 1 ∈ GM13.elementaryWallVerts (H_sub a).height := by
      have := (H_sub a).two_le_height; simp [GM13.elementaryWallCorner, GM13.elementaryWallVerts]; wr_omega
    rw [GM13.Wall.corner, ← hWmid_vert _ hp]
    dsimp [Wall.corner, elemWallCorner, gmToElem, GM13.elementaryWallCorner]
    have hpar2 : ¬ (2 * h + 3) % 2 = 0 := by wr_omega
    simp only [hpar2, ↓reduceIte]; congr 1
  · have hp : GM13.elementaryWallCorner (H_sub a).height 2 ∈ GM13.elementaryWallVerts (H_sub a).height := by
      have := (H_sub a).two_le_height; simp [GM13.elementaryWallCorner, GM13.elementaryWallVerts]; wr_omega
    rw [GM13.Wall.corner, ← hWmid_vert _ hp]
    dsimp [Wall.corner, elemWallCorner, gmToElem, GM13.elementaryWallCorner]
    have hpar2 : ¬ (2 * h + 3) % 2 = 0 := by wr_omega
    simp only [hpar2, ↓reduceIte]; congr 1; congr 1; wr_omega

/-! ## 3. Off-wall graph `offWallGraph G W Z` and dividing-subwall equivalence -/

/-- The off-wall graph `G_off(W, Z)`: vertex set `0 .. G.n - 1` and all edges `e ∈ E(G) \ E(W)`
with neither endpoint in `Z`. Its edge set is precisely `E((G \ Z) ∪ W) \ E(W)`. -/
def offWallGraph (G : Graph) (isWallEdge M_Z : List ℕ) : Graph where
  n := G.n
  edges := (List.finRange G.m).filterMap fun j =>
    let e := G.edge j
    if isWallEdge.getD j.1 0 = 0 ∧ M_Z.getD e.1 0 = 0 ∧ M_Z.getD e.2 0 = 0 then
      some e
    else none

theorem offWallGraph_isValid {G : Graph} (hG : G.IsValid) (isWallEdge M_Z : List ℕ) :
    (offWallGraph G isWallEdge M_Z).IsValid := by
  intro e he
  simp only [offWallGraph, List.mem_filterMap, List.mem_finRange, true_and] at he
  rcases he with ⟨j, hj⟩
  split_ifs at hj
  cases hj
  exact hG _ (List.getElem_mem j.2)

theorem offWallGraph_m_le (G : Graph) (isWallEdge M_Z : List ℕ) :
    (offWallGraph G isWallEdge M_Z).m ≤ G.m := by
  dsimp [offWallGraph, Graph.m]
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- Every edge of `offWallGraph G isWallEdge M_Z` comes from a valid edge of `G` outside `W.edges`
with both endpoints outside `markSet M_Z`. -/
theorem offWallGraph_edge_spec {G : Graph} {isWallEdge M_Z : List ℕ}
    {W_edges : Set ℕ} {Z : Set ℕ}
    (hWE : ∀ j < G.m, isWallEdge.getD j 0 ≠ 0 ↔ j ∈ W_edges)
    (hZ : ∀ v < G.n, M_Z.getD v 0 ≠ 0 ↔ v ∈ Z)
    (hG : G.IsValid)
    {j' : Fin (offWallGraph G isWallEdge M_Z).m} :
    ∃ j : Fin G.m,
      (offWallGraph G isWallEdge M_Z).edge j' = G.edge j ∧
      j.1 ∉ W_edges ∧ (G.edge j).1 ∉ Z ∧ (G.edge j).2 ∉ Z := by
  have hmem : (offWallGraph G isWallEdge M_Z).edge j' ∈ (offWallGraph G isWallEdge M_Z).edges :=
    List.getElem_mem j'.2
  simp only [offWallGraph, List.mem_filterMap, List.mem_finRange, true_and] at hmem
  rcases hmem with ⟨j, hj⟩
  split_ifs at hj with h
  have heq : G.edge j = (offWallGraph G isWallEdge M_Z).edge j' := Option.some.inj hj
  have hv := hG _ (List.getElem_mem j.2)
  refine ⟨j, heq.symm, ?_, ?_, ?_⟩
  · exact mt (hWE j.1 j.2).mpr (by simpa using h.1)
  · exact mt (hZ (G.edge j).1 hv.1).mpr (by simpa using h.2.1)
  · exact mt (hZ (G.edge j).2 hv.2).mpr (by simpa using h.2.2)

/-- Conversely, every edge `j < G.m` outside `W_edges` with both endpoints outside `Z` appears in
`offWallGraph G isWallEdge M_Z`. -/
theorem mem_offWallGraph_edges_of_not_wall {G : Graph} {isWallEdge M_Z : List ℕ}
    {W_edges : Set ℕ} {Z : Set ℕ}
    (hWE : ∀ j < G.m, isWallEdge.getD j 0 ≠ 0 ↔ j ∈ W_edges)
    (hZ : ∀ v < G.n, M_Z.getD v 0 ≠ 0 ↔ v ∈ Z)
    (hG : G.IsValid)
    {j : Fin G.m} (hnotW : j.1 ∉ W_edges) (h1 : (G.edge j).1 ∉ Z) (h2 : (G.edge j).2 ∉ Z) :
    G.edge j ∈ (offWallGraph G isWallEdge M_Z).edges := by
  have hv := hG _ (List.getElem_mem j.2)
  have c0 : isWallEdge.getD j.1 0 = 0 := by
    by_contra hne; exact hnotW ((hWE j.1 j.2).mp hne)
  have c1 : M_Z.getD (G.edge j).1 0 = 0 := by
    by_contra hne; exact h1 ((hZ _ hv.1).mp hne)
  have c2 : M_Z.getD (G.edge j).2 0 = 0 := by
    by_contra hne; exact h2 ((hZ _ hv.2).mp hne)
  simp only [offWallGraph, List.mem_filterMap, List.mem_finRange, true_and]
  exact ⟨j, by simp only [c0, c1, c2, and_self, ↓reduceIte]⟩

/-- An off-wall escape path in `offWallGraph G isWallEdge M_Z` from `a ∈ H_sub.insideVerts` to
`b ∈ V(H_drawn) \ V(H_sub)` with all internal vertices outside `V(H_drawn)` lifts directly to a
`GM13.IsHPathWithEnds G' H_drawn.graph P a b` in `G' = (G \ Z) ∪ H_drawn`. -/
theorem gm13_hPath_of_offWall_path {G : Graph} (hG : G.IsValid)
    {H_drawn : GM13.DrawnWall ℕ ℕ}
    (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    {isWallEdge M_Z : List ℕ} {Z : Set ℕ}
    (hWE : ∀ j < G.m, isWallEdge.getD j 0 ≠ 0 ↔ j ∈ E(H_drawn.graph))
    (hZ : ∀ v < G.n, M_Z.getD v 0 ≠ 0 ↔ v ∈ Z)
    {vs : List ℕ} (hne : vs ≠ []) (hnd : vs.Nodup) (hlen : 2 ≤ vs.length)
    (hfirst : vs.headD 0 ∈ V(H_drawn.graph))
    (hlast : vs.getLastD 0 ∈ V(H_drawn.graph))
    (hinner : ∀ k (hk : k < vs.length), 0 < k → k + 1 < vs.length → vs[k]'hk ∉ V(H_drawn.graph))
    (hstep : ∀ k (hk : k + 1 < vs.length),
      ∃ e' : Fin (offWallGraph G isWallEdge M_Z).m,
        Joins ((offWallGraph G isWallEdge M_Z).edge e') (vs[k]'(by wr_omega)) (vs[k + 1]'hk)) :
    let G' := GM09.subgraphUnion (G.toGMGraph hG) ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)) H_drawn.graph
    ∃ P : _root_.Graph ℕ ℕ,
      GM13.IsHPathWithEnds G' H_drawn.graph P (vs.headD 0) (vs.getLastD 0) ∧
      V(P) = {v | v ∈ vs} := by
  intro G'
  have hle_ind : (G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z) ≤ G.toGMGraph hG :=
    (G.toGMGraph hG).induce_le Set.sdiff_subset
  have hHG' : H_drawn.graph ≤ G' := GM09.le_subgraphUnion_right hle_ind hHG
  have hstepG : ∀ k : Fin (vs.length - 1),
      ∃ j : Fin G.m, Joins (G.edge j) (vs[k.1]'(by wr_omega)) (vs[k.1 + 1]'(by wr_omega)) ∧
        j.1 ∉ E(H_drawn.graph) ∧ (G.edge j).1 ∉ Z ∧ (G.edge j).2 ∉ Z := by
    intro k
    obtain ⟨e', hjoin⟩ := hstep k.1 (by wr_omega)
    obtain ⟨j, heq, hnotW, h1, h2⟩ := offWallGraph_edge_spec hWE hZ hG (j' := e')
    exact ⟨j, heq ▸ hjoin, hnotW, h1, h2⟩
  let P_md : Path := ⟨vs, List.ofFn fun k : Fin (vs.length - 1) => (hstepG k).choose.1⟩
  have hP_lt : ∀ v ∈ vs, v < G.n := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    by_cases hk1 : k + 1 < vs.length
    · obtain ⟨j, hjoin, _, _, _⟩ := hstepG ⟨k, by wr_omega⟩
      have hgv := hG _ (List.getElem_mem j.2)
      rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← h1]; exact hgv.1
      · rw [← h2]; exact hgv.2
    · have hk0 : 0 < k := by wr_omega
      obtain ⟨j, hjoin, _, _, _⟩ := hstepG ⟨k - 1, by wr_omega⟩
      have hgv := hG _ (List.getElem_mem j.2)
      have hsub : k - 1 + 1 = k := by wr_omega
      simp only [hsub] at hjoin
      rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [← h2]; exact hgv.2
      · rw [← h1]; exact hgv.1
  have hP_md : P_md.IsPathIn G {v | v < G.n} {e | e < G.m} := by
    refine ⟨hne, hnd, by simp [P_md]; wr_omega, hP_lt, ?_⟩
    intro ⟨k, hk⟩
    have hk' : k < vs.length - 1 := by simpa [P_md] using hk
    have hsp := (hstepG ⟨k, hk'⟩).choose_spec
    have hlt := (hstepG ⟨k, hk'⟩).choose.2
    have hget : P_md.edges[k]'hk = (hstepG ⟨k, hk'⟩).choose.1 := by simp [P_md, List.getElem_ofFn]
    refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
    have hed : G.edge ⟨P_md.edges[k]'hk, hget ▸ hlt⟩ = G.edge (hstepG ⟨k, hk'⟩).choose := by
      congr 1; exact Fin.ext hget
    change Joins (G.edge ⟨P_md.edges[k]'hk, hget ▸ hlt⟩) (vs.getD k 0) (vs.getD (k + 1) 0)
    rw [hed, List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    exact hsp.1
  let P_gm := P_md.toGMSubgraph G hG hP_md
  have hPgm_G := Path.toGMSubgraph_isGraphPathWithEnds hG hP_md
  have hPgm_V : V(P_gm) = {v | v ∈ vs} := Path.vertexSet_toGMSubgraph hG hP_md
  have hPgm_E : E(P_gm) = {e | e ∈ P_md.edges} := Path.edgeSet_toGMSubgraph hG hP_md
  have hPgm_le_G' : P_gm ≤ G' := by
    refine ⟨fun v hv => hPgm_G.1.vertexSet_mono hv |> fun hvG => by
        rw [hPgm_V] at hv
        rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
        by_cases hk0 : k = 0
        · subst hk0
          have : vs[0]'hk = vs.headD 0 := by cases vs with | nil => exact (hne rfl).elim | cons _ _ => rfl
          rw [this]; exact hHG'.vertexSet_mono hfirst
        · by_cases hkl : k + 1 = vs.length
          · have : vs[k]'hk = vs.getLastD 0 := by
              rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
                List.getElem?_eq_getElem (by wr_omega)]; congr 1; wr_omega
            rw [this]; exact hHG'.vertexSet_mono hlast
          · obtain ⟨j, hjoin, _, h1, h2⟩ := hstepG ⟨k, by wr_omega⟩
            have hnotZ : vs[k]'hk ∉ Z := by
              rcases hjoin with ⟨ha, _⟩ | ⟨_, hb⟩
              · rw [← ha]; exact h1
              · rw [← hb]; exact h2
            exact (GM09.le_subgraphUnion_left hle_ind hHG).vertexSet_mono ⟨hvG, hnotZ⟩,
      fun e x y hlink => ?_⟩
    have hlink_G : (G.toGMGraph hG).IsLink e x y := hlink.mono hPgm_G.1
    have he_mem : e ∈ P_md.edges := by have := hlink.edge_mem; rwa [hPgm_E] at this
    rcases List.mem_ofFn.mp he_mem with ⟨k, rfl⟩
    have hsp := (hstepG k).choose_spec
    have hnotZ_xy : x ∉ Z ∧ y ∉ Z := by
      rcases hlink_G with ⟨hm, hj⟩
      have hed : G.edge ⟨(hstepG k).choose.1, hm⟩ = G.edge (hstepG k).choose := rfl
      rw [hed] at hj
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hsp.2.2.1, hsp.2.2.2⟩
      · exact ⟨hsp.2.2.2, hsp.2.2.1⟩
    have hlink_ind : ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)).IsLink ((hstepG k).choose.1) x y := by
      rw [_root_.Graph.induce_isLink]
      exact ⟨hlink_G, ⟨hlink_G.left_mem, hnotZ_xy.1⟩, ⟨hlink_G.right_mem, hnotZ_xy.2⟩⟩
    exact hlink_ind.mono (GM09.le_subgraphUnion_left hle_ind hHG)
  have hfl_ne : vs.headD 0 ≠ vs.getLastD 0 := by
    have h0 : vs[0]'(by wr_omega) = vs.headD 0 := by cases vs with | nil => exact (hne rfl).elim | cons _ _ => rfl
    have hl : vs[vs.length - 1]'(by wr_omega) = vs.getLastD 0 := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; rfl
    rw [← h0, ← hl]
    intro h; have := (List.Nodup.getElem_inj_iff hnd).mp h; wr_omega
  have hinter : V(P_gm) ∩ V(H_drawn.graph) = {vs.headD 0, vs.getLastD 0} := by
    ext v; rw [hPgm_V]; simp only [mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hv, hvH⟩
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
      by_cases hk0 : k = 0
      · left; subst hk0; cases vs with | nil => exact (hne rfl).elim | cons _ _ => rfl
      · by_cases hkl : k + 1 = vs.length
        · right; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]
          congr 1; wr_omega
        · exact (hinner k hk (by wr_omega) (by wr_omega) hvH).elim
    · rintro (rfl | rfl)
      · exact ⟨by cases vs with | nil => exact (hne rfl).elim | cons _ _ => simp, hfirst⟩
      · exact ⟨by
          have : vs.getLastD 0 = vs.getLast hne := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]; rfl
          rw [this]; exact List.getLast_mem hne, hlast⟩
  have hEdisj : Disjoint E(P_gm) E(H_drawn.graph) := by
    rw [hPgm_E, Set.disjoint_left]
    intro e he
    rcases List.mem_ofFn.mp he with ⟨k, rfl⟩
    exact (hstepG k).choose_spec.2.1
  exact ⟨P_gm, ⟨hHG', ⟨hPgm_le_G', hPgm_G.2⟩, hfl_ne, hfirst, hlast, hinter, hEdisj⟩, hPgm_V⟩

private lemma graphWalk_support_getLast {P : _root_.Graph ℕ ℕ} {a b : ℕ}
    (w : GraphWalk P a b) : w.support.getLastD 0 = b := by
  induction w with
  | nil _ => rfl
  | @cons u v z e _ wt ih =>
    cases wt with
    | nil _ => rfl
    | cons _ _ => simpa [GraphWalk.support] using ih

/-- Conversely, if `H_sub` is non-dividing in `G' = (G \ Z) ∪ H_drawn`, then there exists a simple
path in `offWallGraph G isWallEdge M_Z` from `H_sub.insideVerts` to `V(H_drawn) \ V(H_sub)` with
all internal vertices outside `V(H_drawn)`. -/
theorem exists_offWall_escape_of_nonDividing {G : Graph} (hG : G.IsValid)
    {H_drawn : GM13.DrawnWall ℕ ℕ} {H_sub : GM13.Wall ℕ ℕ}
    (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    {isWallEdge M_Z : List ℕ} {Z : Set ℕ}
    (hWE : ∀ j < G.m, isWallEdge.getD j 0 ≠ 0 ↔ j ∈ E(H_drawn.graph))
    (hZ : ∀ v < G.n, M_Z.getD v 0 ≠ 0 ↔ v ∈ Z)
    (hndiv : GM13.IsNonDividingSubwall
      (GM09.subgraphUnion (G.toGMGraph hG) ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)) H_drawn.graph)
      H_drawn.toWall H_sub) :
    ∃ (vs : List ℕ), vs ≠ [] ∧ vs.Nodup ∧ 2 ≤ vs.length ∧
      vs.headD 0 ∈ H_sub.insideVerts ∧
      vs.getLastD 0 ∈ V(H_drawn.graph) \ V(H_sub.graph) ∧
      (∀ k (hk : k < vs.length), 0 < k → k + 1 < vs.length → vs[k]'hk ∉ V(H_drawn.graph)) ∧
      (∀ k (hk : k + 1 < vs.length),
        ∃ e' : Fin (offWallGraph G isWallEdge M_Z).m,
          Joins ((offWallGraph G isWallEdge M_Z).edge e') (vs[k]'(by wr_omega)) (vs[k + 1]'hk)) := by
  rcases hndiv with ⟨_, P, a, b, hHP, ha_in, hb_out⟩
  rcases hHP with ⟨_, ⟨hP_le, w, hw_simp, hVP, hEP⟩, hab, ha_H, hb_H, hP_inter, hP_Edisj⟩
  have hle_ind : (G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z) ≤ G.toGMGraph hG :=
    (G.toGMGraph hG).induce_le Set.sdiff_subset
  let vs := w.support
  have hne : vs ≠ [] := by cases w <;> simp [vs]
  have hhead : vs.headD 0 = a := by cases w <;> simp [vs]
  have hlast : vs.getLastD 0 = b := graphWalk_support_getLast w
  have hlen : 2 ≤ vs.length := by
    cases w with
    | nil _ => exact (hab rfl).elim
    | cons _ w' =>
      cases w' <;> simp [vs, GraphWalk.support]
  have h0_eq : vs[0]'(by wr_omega) = a := by
    have haux : ∀ (l : List ℕ) (hl : 0 < l.length), l[0]'hl = l.headD 0 := fun l hl => by
      cases l with | nil => simp at hl | cons _ _ => rfl
    exact (haux vs (by wr_omega)).trans hhead
  have hl_eq : vs[vs.length - 1]'(by wr_omega) = b := by
    have h1 : vs[vs.length - 1]'(by wr_omega) = vs.getLastD 0 := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; rfl
    exact h1.trans hlast
  have hinner : ∀ k (hk : k < vs.length), 0 < k → k + 1 < vs.length → vs[k]'hk ∉ V(H_drawn.graph) := by
    intro k hk hk0 hkl hvH
    have hvP : vs[k]'hk ∈ V(P) := by rw [hVP]; exact List.getElem_mem hk
    have hvab : vs[k]'hk = a ∨ vs[k]'hk = b := by
      have : vs[k]'hk ∈ V(P) ∩ V(H_drawn.graph) := ⟨hvP, hvH⟩
      rwa [hP_inter, mem_insert_iff, mem_singleton_iff] at this
    rcases hvab with heq | heq
    · have := (List.Nodup.getElem_inj_iff hw_simp).mp (heq.trans h0_eq.symm); wr_omega
    · have := (List.Nodup.getElem_inj_iff hw_simp).mp (heq.trans hl_eq.symm); wr_omega
  have hwalk_steps : ∀ {x y : ℕ} (w₀ : GraphWalk P x y) (k : ℕ) (hk : k + 1 < w₀.support.length),
      ∃ e : ℕ, P.IsLink e (w₀.support[k]'(by wr_omega)) (w₀.support[k + 1]'hk) := by
    intro x y w₀
    induction w₀ with
    | nil _ => intro k hk; simp [GraphWalk.support] at hk
    | @cons u v z e₀ hl₀ wt ih =>
      intro k hk
      cases k with
      | zero =>
        refine ⟨e₀, ?_⟩
        cases wt with
        | nil _ => simpa [GraphWalk.support] using hl₀
        | cons _ _ => simpa [GraphWalk.support] using hl₀
      | succ k' =>
        simpa [GraphWalk.support] using ih k' (by simpa [GraphWalk.support] using hk)
  refine ⟨vs, hne, hw_simp, hlen, hhead.symm ▸ ha_in, hlast.symm ▸ hb_out, hinner, ?_⟩
  intro k hk
  obtain ⟨e, hlink_P⟩ := hwalk_steps w k hk
  have hlink_G' := hlink_P.mono hP_le
  have he_notW : e ∉ E(H_drawn.graph) := Set.disjoint_left.mp hP_Edisj hlink_P.edge_mem
  rw [GM09.subgraphUnion_isLink hle_ind hHG] at hlink_G'
  rcases hlink_G' with hlink_ind | hlink_H
  · rw [_root_.Graph.induce_isLink] at hlink_ind
    rcases hlink_ind with ⟨⟨hm, hjoin⟩, ⟨_, hxZ⟩, ⟨_, hyZ⟩⟩
    have hnotZ1 : (G.edge ⟨e, hm⟩).1 ∉ Z ∧ (G.edge ⟨e, hm⟩).2 ∉ Z := by
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hxZ, h2 ▸ hyZ⟩
      · exact ⟨h1 ▸ hyZ, h2 ▸ hxZ⟩
    have hmem := mem_offWallGraph_edges_of_not_wall hWE hZ hG (j := ⟨e, hm⟩) he_notW hnotZ1.1 hnotZ1.2
    rcases List.mem_iff_getElem.mp hmem with ⟨e', he', hge'⟩
    exact ⟨⟨e', he'⟩, by change Joins ((offWallGraph G isWallEdge M_Z).edges[e']'he') _ _; rw [hge']; exact hjoin⟩
  · exact (he_notW hlink_H.edge_mem).elim

end MinorDecomp.Wall

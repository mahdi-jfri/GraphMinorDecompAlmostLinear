module

public import MinorDecomp.Nest.L107ChildSphereMath
public import MinorDecomp.Nest.L107ChildPeelLabN
public import MinorDecomp.Drivers.SmallSocietyCellMember
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Closed-Form Helpers for W2 Opening Sets, Radial Path Ends, and Inner Masks (`L107ChildPrepMath`)

Pure word-level and list-prefix lemmas supporting the Word-RAM procedures of the opening step
(`l107ChildBuildOpeningSets` and `l107ChildRayEndsAndInner`):

1. Exact `encParts` / `Cell.encode` / `NodeMap.encode` / `Graph.encode` indexing on
   `BandSphere.words` and `encodeCylinder`, plus size bounds (`B.ports.length ≤ G.n`,
   `(B.D i).verts.length ≤ G.n`, `(B.Γ i).length ≤ B.M.F`).
2. Characterizations of `B.rimN m` via `B.ports` (`m = 0`) and `B.Γ ⟨m - 1, _⟩` (`m > 0`), and
   bounds on `d.rimS m o` and gap radial path vertices.
3. Streaming prefix lemmas for building sorted lists `l107ChildSetList N A` together with their
   exact inverse tables `List.ofFn (fun v : Fin N => l107ChildVInv xs v.1)` via a `+1` pass.
4. Prefix lemmas for scanning `B.cells` and `B.refs` to build `B.l107PeelSurvKs m`,
   `B.l107PeelIsInt m hm`, boundary cell indices `(l107ChildBdryKs ...).idxOf`, and `outCellV`/
   `outCellE`.
5. Prefix lemmas for `l107ChildInnerMask` from `IsFaceSideArray` and `eCtrMask`.
-/

namespace MinorDecomp

open scoped Classical

/-! ## 1. `BandSphere.parts`, `BandSphere.words`, `Cell.encode`, and size bounds -/

public section

lemma l107p_cell_encode_getD_portsLen (c : Cell) : c.encode.getD 0 0 = c.ports.length := by
  simp [Cell.encode, encList]

lemma l107p_cell_encode_getD_vertsLen (c : Cell) :
    c.encode.getD (1 + c.ports.length) 0 = c.verts.length := by
  simp only [Cell.encode, encList, List.cons_append, List.append_assoc]
  rw [show 1 + c.ports.length = c.ports.length + 1 by wr_omega, List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

lemma l107p_cell_encode_getD_vert (c : Cell) {t : ℕ} (ht : t < c.verts.length) :
    c.encode.getD (2 + c.ports.length + t) 0 = c.verts[t]'ht := by
  simp only [Cell.encode, encList, List.cons_append, List.append_assoc]
  rw [show 2 + c.ports.length + t = (c.ports.length + t + 1) + 1 by wr_omega, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by wr_omega)]
  rw [show c.ports.length + t + 1 - c.ports.length = t + 1 by wr_omega, List.getD_cons_succ,
    List.getD_append _ _ _ _ ht, List.getD_eq_getElem _ _ ht]

lemma l107p_cell_encode_getD_edgesLen (c : Cell) :
    c.encode.getD (2 + c.ports.length + c.verts.length) 0 = c.edges.length := by
  simp only [Cell.encode, encList, List.cons_append, List.append_assoc]
  rw [show 2 + c.ports.length + c.verts.length = (c.ports.length + c.verts.length + 1) + 1 by wr_omega,
    List.getD_cons_succ, List.getD_append_right _ _ _ _ (by wr_omega)]
  rw [show c.ports.length + c.verts.length + 1 - c.ports.length = c.verts.length + 1 by wr_omega,
    List.getD_cons_succ, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

lemma l107p_cell_encode_getD_edge (c : Cell) {t : ℕ} (ht : t < c.edges.length) :
    c.encode.getD (3 + c.ports.length + c.verts.length + t) 0 = c.edges[t]'ht := by
  simp only [Cell.encode, encList, List.cons_append, List.append_assoc]
  rw [show 3 + c.ports.length + c.verts.length + t =
      (c.ports.length + c.verts.length + t + 2) + 1 by wr_omega,
    List.getD_cons_succ, List.getD_append_right _ _ _ _ (by wr_omega)]
  rw [show c.ports.length + c.verts.length + t + 2 - c.ports.length =
      (c.verts.length + t + 1) + 1 by wr_omega,
    List.getD_cons_succ, List.getD_append_right _ _ _ _ (by wr_omega)]
  rw [show c.verts.length + t + 1 - c.verts.length = t + 1 by wr_omega,
    List.getD_cons_succ, List.getD_append _ _ _ _ ht, List.getD_eq_getElem _ _ ht]

lemma l107p_graph_edgesFlat_length (G : Graph) :
    (G.edges.flatMap fun p => [p.1, p.2]).length = 2 * G.m := by
  unfold Graph.m
  induction G.edges with
  | nil => simp
  | cons p ps ih => simp [ih]; wr_omega

lemma l107p_graph_edgesFlat_getD_fst (G : Graph) {e : ℕ} (he : e < G.m) :
    (G.edges.flatMap fun p => [p.1, p.2]).getD (2 * e) 0 = (G.edge ⟨e, he⟩).1 := by
  cases G with | mk n edges =>
  unfold Graph.m at he
  unfold Graph.edge
  dsimp only at he ⊢
  induction edges generalizing e with
  | nil => simp at he
  | cons p ps ih =>
    cases e with
    | zero => rfl
    | succ e =>
      simp only [List.length_cons] at he
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      rw [show 2 * (e + 1) = (2 * e + 1) + 1 by wr_omega, List.getD_cons_succ, List.getD_cons_succ]
      exact ih (by wr_omega)

lemma l107p_graph_edgesFlat_getD_snd (G : Graph) {e : ℕ} (he : e < G.m) :
    (G.edges.flatMap fun p => [p.1, p.2]).getD (2 * e + 1) 0 = (G.edge ⟨e, he⟩).2 := by
  cases G with | mk n edges =>
  unfold Graph.m at he
  unfold Graph.edge
  dsimp only at he ⊢
  induction edges generalizing e with
  | nil => simp at he
  | cons p ps ih =>
    cases e with
    | zero => rfl
    | succ e =>
      simp only [List.length_cons] at he
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      rw [show 2 * (e + 1) + 1 = (2 * e + 2) + 1 by wr_omega, List.getD_cons_succ, List.getD_cons_succ]
      exact ih (by wr_omega)

lemma l107p_nodeMap_encode_length (M : NodeMap) : M.encode.length = 1 + 4 * M.F := by
  simp [NodeMap.encode, Map.encode]; wr_omega

lemma l107p_nodeMap_encode_getD_F (M : NodeMap) : M.encode.getD 0 0 = M.F := by
  simp [NodeMap.encode, Map.encode]

lemma l107p_nodeMap_encode_getD_t0 (M : NodeMap) (z : Fin M.F) :
    M.encode.getD (1 + z.1) 0 = (M.t0 z).1 := by
  rw [nodeMap_encode_eq_tables, show 1 + z.1 = z.1 + 1 by wr_omega, List.getD_cons_succ]
  simp only [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by rw [mapT0Table_length]; exact z.2),
    List.getD_eq_getElem _ _ (by rw [mapT0Table_length]; exact z.2)]
  simp [mapT0Table]

lemma l107p_nodeMap_encode_getD_t1 (M : NodeMap) (z : Fin M.F) :
    M.encode.getD (1 + M.F + z.1) 0 = (M.t1 z).1 := by
  rw [nodeMap_encode_eq_tables, show 1 + M.F + z.1 = (M.F + z.1) + 1 by wr_omega, List.getD_cons_succ]
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by rw [mapT0Table_length]; wr_omega)]
  rw [show M.F + z.1 - (mapT0Table M.toMap).length = z.1 by rw [mapT0Table_length]; wr_omega]
  rw [List.getD_append _ _ _ _ (by rw [mapT1Table_length]; exact z.2),
    List.getD_eq_getElem _ _ (by rw [mapT1Table_length]; exact z.2)]
  simp [mapT1Table]

lemma l107p_nodeMap_encode_getD_t2 (M : NodeMap) (z : Fin M.F) :
    M.encode.getD (1 + 2 * M.F + z.1) 0 = (M.t2 z).1 := by
  rw [nodeMap_encode_eq_tables, show 1 + 2 * M.F + z.1 = (2 * M.F + z.1) + 1 by wr_omega, List.getD_cons_succ]
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by rw [mapT0Table_length]; wr_omega)]
  rw [show 2 * M.F + z.1 - (mapT0Table M.toMap).length = M.F + z.1 by rw [mapT0Table_length]; wr_omega]
  rw [List.getD_append_right _ _ _ _ (by rw [mapT1Table_length]; wr_omega)]
  rw [show M.F + z.1 - (mapT1Table M.toMap).length = z.1 by rw [mapT1Table_length]; wr_omega]
  rw [List.getD_append _ _ _ _ (by rw [mapT2Table_length]; exact z.2),
    List.getD_eq_getElem _ _ (by rw [mapT2Table_length]; exact z.2)]
  simp [mapT2Table]

lemma l107p_nodeMap_encode_getD_lab (M : NodeMap) (z : Fin M.F) :
    M.encode.getD (1 + 3 * M.F + z.1) 0 = labCode (M.lab z) := by
  rw [nodeMap_encode_eq_tables, show 1 + 3 * M.F + z.1 = (3 * M.F + z.1) + 1 by wr_omega, List.getD_cons_succ]
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by rw [mapT0Table_length]; wr_omega)]
  rw [show 3 * M.F + z.1 - (mapT0Table M.toMap).length = 2 * M.F + z.1 by rw [mapT0Table_length]; wr_omega]
  rw [List.getD_append_right _ _ _ _ (by rw [mapT1Table_length]; wr_omega)]
  rw [show 2 * M.F + z.1 - (mapT1Table M.toMap).length = M.F + z.1 by rw [mapT1Table_length]; wr_omega]
  rw [List.getD_append_right _ _ _ _ (by rw [mapT2Table_length]; wr_omega)]
  rw [show M.F + z.1 - (mapT2Table M.toMap).length = z.1 by rw [mapT2Table_length]; wr_omega]
  rw [List.getD_eq_getElem _ _ (by rw [nodeMapLabEnc_length]; exact z.2), nodeMapLabEnc_getElem]

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

lemma l107p_parts_length : B.parts.length = 3 + 2 * B.cells.length + 3 * (3 * n + 2) := by
  simp [parts]; wr_omega

lemma l107p_parts_getD_map : B.parts.getD 0 [] = B.M.encode := by
  simp [parts]

lemma l107p_parts_getD_meta : B.parts.getD 1 [] = [B.fOpen.1, B.fOut.1, B.cells.length] := by
  simp [parts]

lemma l107p_parts_getD_ports : B.parts.getD 2 [] = B.ports := by
  simp [parts]

lemma l107p_parts_getD_cell (k : Fin B.cells.length) :
    B.parts.getD (3 + k.1) [] = B.cells[k].encode := by
  unfold parts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by simp [k.2]), List.getD_eq_getElem _ _ (by simp [k.2]),
    List.getElem_ofFn]

lemma l107p_parts_getD_ref (k : Fin B.cells.length) :
    B.parts.getD (3 + B.cells.length + k.1) [] = B.refWords k := by
  unfold parts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [show 3 + B.cells.length + k.1 - 3 = B.cells.length + k.1 by wr_omega]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by simp [k.2]), List.getD_eq_getElem _ _ (by simp [k.2]),
    List.getElem_ofFn]

lemma l107p_parts_getD_Dverts (i : Fin (3 * n + 2)) :
    B.parts.getD (3 + 2 * B.cells.length + i.1) [] = (B.D i).verts := by
  unfold parts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [show 3 + 2 * B.cells.length + i.1 - 3 = 2 * B.cells.length + i.1 by wr_omega]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_ofFn]
  rw [show 2 * B.cells.length + i.1 - B.cells.length = B.cells.length + i.1 by wr_omega]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by simp [i.2]), List.getD_eq_getElem _ _ (by simp [i.2]),
    List.getElem_ofFn]

lemma l107p_parts_getD_Gamma (i : Fin (3 * n + 2)) :
    B.parts.getD (3 + 2 * B.cells.length + 2 * (3 * n + 2) + i.1) [] = (B.Γ i).map Fin.val := by
  unfold parts
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [show 3 + 2 * B.cells.length + 2 * (3 * n + 2) + i.1 - 3 =
      2 * B.cells.length + 2 * (3 * n + 2) + i.1 by wr_omega]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_ofFn]
  rw [show 2 * B.cells.length + 2 * (3 * n + 2) + i.1 - B.cells.length =
      B.cells.length + 2 * (3 * n + 2) + i.1 by wr_omega]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_ofFn]
  rw [show B.cells.length + 2 * (3 * n + 2) + i.1 - B.cells.length =
      2 * (3 * n + 2) + i.1 by wr_omega]
  rw [List.getD_append_right _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_ofFn]
  rw [show 2 * (3 * n + 2) + i.1 - (3 * n + 2) = (3 * n + 2) + i.1 by wr_omega]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_ofFn]

lemma l107p_words_getD_faceA (k : Fin B.cells.length) :
    B.words.getD (partStart B.parts (3 + B.cells.length + k.1)) 0 = (B.refs k).faceA.1 := by
  unfold words
  have hlt : 3 + B.cells.length + k.1 < B.parts.length := by rw [l107p_parts_length]; wr_omega
  have h0 : 0 < (B.parts.getD (3 + B.cells.length + k.1) []).length := by
    rw [l107p_parts_getD_ref]; simp [refWords]
  have h := encParts_getD_part B.parts hlt h0
  rw [Nat.add_zero, l107p_parts_getD_ref] at h
  simpa [refWords] using h

lemma l107p_words_getD_faceB (k : Fin B.cells.length) :
    B.words.getD (partStart B.parts (3 + B.cells.length + k.1) + 1) 0 = (B.refs k).faceB.1 := by
  unfold words
  have hlt : 3 + B.cells.length + k.1 < B.parts.length := by rw [l107p_parts_length]; wr_omega
  have h1 : 1 < (B.parts.getD (3 + B.cells.length + k.1) []).length := by
    rw [l107p_parts_getD_ref]; simp [refWords]
  have h := encParts_getD_part B.parts hlt h1
  rw [l107p_parts_getD_ref] at h
  simpa [refWords] using h

lemma l107p_ports_lt : ∀ v ∈ B.ports, v < G.n := by
  intro v hv
  obtain ⟨r, _, hlab, hmem⟩ := B.ports_app
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  exact B.nodes_lt _ ⟨_, hmem.2.2 ⟨j, hj⟩⟩

lemma l107p_ports_length_le : B.ports.length ≤ G.n := by
  have hsub : B.ports.toFinset ⊆ Finset.range G.n := fun v hv =>
    Finset.mem_range.mpr (B.l107p_ports_lt v (List.mem_toFinset.mp hv))
  calc B.ports.length = B.ports.toFinset.card := (List.toFinset_card_of_nodup B.ports_nodup).symm
    _ ≤ (Finset.range G.n).card := Finset.card_le_card hsub
    _ = G.n := Finset.card_range G.n

lemma l107p_D_verts_length_le (i : Fin (3 * n + 2)) : (B.D i).verts.length ≤ G.n := by
  have hcyc := B.D_cyc i
  have hsub : (B.D i).verts.toFinset ⊆ Finset.range G.n := fun v hv =>
    Finset.mem_range.mpr (hcyc.2.2.2.2.1 v (List.mem_toFinset.mp hv))
  calc (B.D i).verts.length = (B.D i).verts.toFinset.card :=
        (List.toFinset_card_of_nodup hcyc.2.2.1).symm
    _ ≤ (Finset.range G.n).card := Finset.card_le_card hsub
    _ = G.n := Finset.card_range G.n

lemma l107p_Gamma_nodup (i : Fin (3 * n + 2)) : (B.Γ i).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro a b hab
  by_contra hne
  have hnv := (B.Γ_cyc i).2.1 a b hne
  exact hnv (by rw [show (B.Γ i)[a] = (B.Γ i)[b] from hab]; exact Map.sameVertex_refl _ _)

lemma l107p_Gamma_length_le (i : Fin (3 * n + 2)) : (B.Γ i).length ≤ B.M.F := by
  have hnd := B.l107p_Gamma_nodup i
  calc (B.Γ i).length = (B.Γ i).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ Fintype.card (Fin B.M.F) := Finset.card_le_univ _
    _ = B.M.F := Fintype.card_fin B.M.F

lemma l107p_cells_length_le_encode : B.cells.length ≤ (B.cells.flatMap Cell.encode).length := by
  induction B.cells with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, cell_encode_length]
    wr_omega

/-! ## 2. Characterizations of `rimN`, `rimS`, and gap radial path vertices -/

lemma l107p_rimN_iff_Gamma {m : ℕ} (hm0 : m ≠ 0) (hm : m - 1 < 3 * n + 2) (v : ℕ) :
    v ∈ B.rimN m ↔ ∃ c ∈ B.Γ ⟨m - 1, hm⟩, B.M.lab c = some v := by
  unfold rimN
  rw [ite_eq_right hm0]
  constructor
  · rintro ⟨_, hD, hN⟩
    exact (B.Γ_nodes ⟨m - 1, hm⟩ v).mpr ⟨hD, hN⟩
  · intro h
    obtain ⟨hD, hN⟩ := (B.Γ_nodes ⟨m - 1, hm⟩ v).mp h
    exact ⟨hm, hD, hN⟩

end BandSphere

lemma l107p_ray_vert_lt_of_isRays {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
    {C : Fin s → Cycle} {hN : T.IsNest hR C} {hs : 0 < s} {K : ℕ} {P : Fin K → Path}
    (hP : T.IsRays hR arcChoice hN hs P) (k : Fin K) {j : ℕ} (hj : j < (P k).verts.length) :
    (P k).verts[j]'hj < S.graph.n :=
  (hP.1 k).1.1.2.2.2.1 _ (List.getElem_mem hj)

end

/-! ## 3. Streaming filter with inverse table (`+1` encoding + fixup pass) -/

@[expose] public section

/-- Prefix of `l107ChildSetList N A` over `0 .. k - 1`. -/
noncomputable def l107FilterPref (k : ℕ) (A : Set ℕ) : List ℕ :=
  (List.range k).filter fun v => decide (v ∈ A)

/-- Prefix of the `+1`-encoded inverse table over `0 .. N - 1` after scanning `0 .. k - 1`:
entry `v` is `idx + 1` if `v < k` and `v ∈ A` (where `idx` is its position in `l107FilterPref k A`),
and `0` otherwise. -/
noncomputable def l107InvPlusPref (N k : ℕ) (A : Set ℕ) : List ℕ :=
  List.ofFn fun v : Fin N =>
    if v.1 < k ∧ v.1 ∈ A then (l107FilterPref k A).idxOf v.1 + 1 else 0

/-- Exact inverse table `List.ofFn (fun v : Fin N => l107ChildVInv xs v.1)`. -/
def l107ChildInvTable (N : ℕ) (xs : List ℕ) : List ℕ :=
  List.ofFn fun v : Fin N => l107ChildVInv xs v.1

end

public section

lemma l107FilterPref_zero (A : Set ℕ) : l107FilterPref 0 A = [] := rfl

lemma l107FilterPref_full (N : ℕ) (A : Set ℕ) : l107FilterPref N A = l107ChildSetList N A := rfl

lemma l107FilterPref_length_le (k : ℕ) (A : Set ℕ) : (l107FilterPref k A).length ≤ k :=
  le_trans (List.length_filter_le _ _) (by simp)

lemma l107FilterPref_succ_pos {k : ℕ} {A : Set ℕ} (hk : k ∈ A) :
    l107FilterPref (k + 1) A = l107FilterPref k A ++ [k] := by
  simp [l107FilterPref, List.range_succ, List.filter_append, hk]

lemma l107FilterPref_succ_neg {k : ℕ} {A : Set ℕ} (hk : k ∉ A) :
    l107FilterPref (k + 1) A = l107FilterPref k A := by
  simp [l107FilterPref, List.range_succ, List.filter_append, hk]

lemma l107FilterPref_lt {k : ℕ} {A : Set ℕ} {v : ℕ} (hv : v ∈ l107FilterPref k A) : v < k :=
  List.mem_range.mp (List.mem_filter.mp hv).1

lemma l107InvPlusPref_zero (N : ℕ) (A : Set ℕ) :
    l107InvPlusPref N 0 A = List.replicate N 0 := by
  apply List.ext_getElem (by simp [l107InvPlusPref])
  intro i h1 _
  simp [l107InvPlusPref]

lemma l107InvPlusPref_length (N k : ℕ) (A : Set ℕ) : (l107InvPlusPref N k A).length = N := by
  simp [l107InvPlusPref]

lemma l107InvPlusPref_succ_pos {N k : ℕ} (hkN : k < N) {A : Set ℕ} (hk : k ∈ A) :
    (l107InvPlusPref N k A).set k ((l107FilterPref k A).length + 1) =
      l107InvPlusPref N (k + 1) A := by
  apply List.ext_getElem (by simp [l107InvPlusPref])
  intro i h1 _
  have hi : i < N := by simpa [l107InvPlusPref] using h1
  by_cases hik : i = k
  · subst hik
    rw [List.getElem_set_self]
    simp only [l107InvPlusPref, List.getElem_ofFn]
    have hcond : i < i + 1 ∧ i ∈ A := ⟨by wr_omega, hk⟩
    rw [ite_eq_left hcond, l107FilterPref_succ_pos hk]
    have hnot : i ∉ l107FilterPref i A := fun h => Nat.lt_irrefl i (l107FilterPref_lt h)
    rw [List.idxOf_append_of_notMem hnot]
    simp
  · rw [List.getElem_set_ne (Ne.symm hik)]
    simp only [l107InvPlusPref, List.getElem_ofFn]
    have hcond_iff : (i < k ∧ i ∈ A) ↔ (i < k + 1 ∧ i ∈ A) :=
      ⟨fun ⟨h1, h2⟩ => ⟨by wr_omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by wr_omega, h2⟩⟩
    by_cases h : i < k ∧ i ∈ A
    · rw [ite_eq_left h, ite_eq_left (hcond_iff.mp h), l107FilterPref_succ_pos hk]
      have hmem : i ∈ l107FilterPref k A := by
        simp [l107FilterPref, h.1, h.2]
      rw [List.idxOf_append_of_mem hmem]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hcond_iff.mpr h'))]

lemma l107InvPlusPref_succ_neg {N k : ℕ} {A : Set ℕ} (hk : k ∉ A) :
    l107InvPlusPref N k A = l107InvPlusPref N (k + 1) A := by
  apply List.ext_getElem (by simp [l107InvPlusPref])
  intro i h1 _
  have hi : i < N := by simpa [l107InvPlusPref] using h1
  simp only [l107InvPlusPref, List.getElem_ofFn, l107FilterPref_succ_neg hk]
  have hcond_iff : (i < k ∧ i ∈ A) ↔ (i < k + 1 ∧ i ∈ A) := by
    constructor
    · intro ⟨h1, h2⟩; exact ⟨by wr_omega, h2⟩
    · intro ⟨h1, h2⟩
      have hne : i ≠ k := fun h => hk (h ▸ h2)
      exact ⟨by wr_omega, h2⟩
  by_cases h : i < k ∧ i ∈ A
  · rw [ite_eq_left h, ite_eq_left (hcond_iff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hcond_iff.mpr h'))]

lemma l107InvTable_fixup (N : ℕ) (A : Set ℕ) :
    (l107InvPlusPref N N A).map (fun x => if x = 0 then (l107ChildSetList N A).length else x - 1) =
      l107ChildInvTable N (l107ChildSetList N A) := by
  apply List.ext_getElem (by simp [l107InvPlusPref, l107ChildInvTable])
  intro i h1 _
  have hi : i < N := by simpa [l107InvPlusPref] using h1
  rw [List.getElem_map]
  simp only [l107InvPlusPref, l107ChildInvTable, List.getElem_ofFn]
  change (if (if i < N ∧ i ∈ A then (l107FilterPref N A).idxOf i + 1 else 0) = 0 then _ else _) =
    (l107ChildSetList N A).idxOf i
  by_cases hA : i ∈ A
  · have hc : i < N ∧ i ∈ A := ⟨hi, hA⟩
    rw [ite_eq_left hc]
    simp [l107FilterPref_full]
  · have hc : ¬ (i < N ∧ i ∈ A) := fun h => hA h.2
    rw [ite_eq_right hc]
    simp only [↓reduceIte]
    have hnot : i ∉ l107ChildSetList N A := by simp [l107ChildSetList, hA]
    exact (Nat.le_antisymm List.idxOf_le_length
      (Nat.not_lt.mp fun h => hnot (List.idxOf_lt_length_iff.mp h))).symm

lemma l107ChildInvTable_getD {N : ℕ} {xs : List ℕ} {v : ℕ} (hv : v < N) :
    (l107ChildInvTable N xs).getD v 0 = xs.idxOf v := by
  rw [l107ChildInvTable, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_ofFn]
  rfl

end

/-! ## 4. Surviving cells, `isInt`, `bdryIdx`, and `outCellV`/`outCellE` prefixes -/

@[expose] public section

/-- Setting `1` at every element of `xs` on a `0/1` mask. -/
def l107MarkListMask (mask xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc x => acc.set x 1) mask

end

public section

lemma l107MarkListMask_length (mask xs : List ℕ) : (l107MarkListMask mask xs).length = mask.length := by
  unfold l107MarkListMask
  induction xs generalizing mask with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma l107MarkListMask_getD (mask xs : List ℕ) {v : ℕ} (hv : v < mask.length) :
    (l107MarkListMask mask xs).getD v 0 = if v ∈ xs then 1 else mask.getD v 0 := by
  unfold l107MarkListMask
  induction xs generalizing mask with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (mask.set x 1) (by simp [hv])]
    by_cases hxs : v ∈ xs
    · simp [hxs]
    · simp only [hxs, ↓reduceIte, List.mem_cons, or_false]
      by_cases hvx : v = x
      · subst hvx
        rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_set_self]
      · rw [ite_eq_right hvx, List.getD_eq_getElem _ _ (by simp [hv]),
          List.getElem_set_ne (Ne.symm hvx), ← List.getD_eq_getElem _ _ hv]

lemma l107MarkListMask_append_singleton (mask xs : List ℕ) (x : ℕ) :
    l107MarkListMask mask (xs ++ [x]) = (l107MarkListMask mask xs).set x 1 := by
  simp [l107MarkListMask]

end


end MinorDecomp

module

public import MinorDecomp.Wall.L131CylSpec
public import MinorDecomp.Wall.Lemma131UnpackCells
import MinorDecomp.Wram.FastArithHook

/-!
# Table Bridges, Node Indicators, and Size Bounds for the Lemma 13.1 Cylinder Tables

This file provides the pure lemmas used by piece c-2 (`l131CylTables`) of the cylinder-words program
of Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

1. Exact bridges between the padded-table representation `tab cap M.*` used by
   `rectRefineOrdCells` (`Nest/BandAlgoRectProcs.lean`) and the tight tables
   `mapT0Table`, `mapT1Table`, `mapT2Table`, `nodeMapLabCodeTable`, `nodeMapLabTable`
   (`Wall/Lemma131MapTables.lean`).
2. `l131IsNodePrefix` and `l131IsNodeTable`: exact node-indicator table of length `n` for any
   `NodeMap` (including maps with unlabeled flags `M.lab z = none`), agreeing with
   `isNodeTablePrefix` whenever every flag is labeled.
3. Indexing of `Society.encode` and `Rendition.encode` cell slices.
4. Size bounds (`S.graph.n ≤ R.map.F + V_tot`, `(R.cells.flatMap Cell.ports).length ≤ 3 * nC + n`,
   space fits in `100 * (R.encode.length + S.encode.length + 1)`) and the `rectRefineOrdCellsSpec`
   and `edgeToCellPrefix` preconditions derived from `hR : R.IsRendition S` and
   `hCyl : R.IsCylindrical`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## 1. Table Bridges (`tab cap` vs `mapT*Table` / `nodeMapLab*Table`) -/

/-- Encoded label table `List.ofFn fun x => labCode (M.lab x)` of length `M.F`. -/
def nodeMapLabCodeTable (M : NodeMap) : List ℕ :=
  List.ofFn fun x : Fin M.F => labCode (M.lab x)

/-- Exact prefix of the `isNode` indicator array after processing the first `k` flags of `M`,
ignoring unlabeled flags (`M.lab z = none`). -/
def l131IsNodePrefix (M : NodeMap) (n : ℕ) : ℕ → List ℕ
  | 0 => List.replicate n 0
  | k + 1 =>
    let prev := l131IsNodePrefix M n k
    if hk : k < M.F then
      match M.lab ⟨k, hk⟩ with
      | none => prev
      | some v => prev.set v 1
    else prev

/-- Exact `isNode` indicator table of length `n`: entry `v` is `1` if `M.IsNode v` and `0`
otherwise. -/
def l131IsNodeTable (M : NodeMap) (n : ℕ) : List ℕ :=
  (List.range n).map fun v =>
    if (List.finRange M.F).any (fun z => M.lab z == some v) then 1 else 0

end

public section

lemma nodeMapLabCodeTable_length (M : NodeMap) : (nodeMapLabCodeTable M).length = M.F := by
  simp [nodeMapLabCodeTable]

lemma labCode_sub_one (o : Option ℕ) : labCode o - 1 = o.getD 0 := by
  cases o <;> rfl

private lemma tab_eq_append_zero (F cap : ℕ) (f : ℕ → ℕ) (l : List ℕ)
    (hF : F ≤ cap) (hlen : l.length = F)
    (hlt : ∀ i (hi : i < F), f i = l[i]'(by wr_omega))
    (hge : ∀ i, F ≤ i → f i = 0) :
    tab cap f = l ++ List.replicate (cap - F) 0 := by
  apply List.ext_getElem (by simp [hlen]; wr_omega)
  intro i h1 h2
  simp only [surf_getElem_tab]
  by_cases hi : i < F
  · rw [hlt i hi, List.getElem_append_left (by wr_omega)]
  · rw [hge i (by wr_omega), List.getElem_append_right (by wr_omega)]; simp

lemma tab_t0N_eq (M : Map) {cap : ℕ} (h : M.F ≤ cap) :
    tab cap M.t0N = mapT0Table M ++ List.replicate (cap - M.F) 0 :=
  tab_eq_append_zero M.F cap M.t0N (mapT0Table M) h (mapT0Table_length M)
    (fun i hi => by simp [Map.t0N, hi, mapT0Table]) (fun _ hi => surf_t0N_of_le M hi)

lemma tab_t1N_eq (M : Map) {cap : ℕ} (h : M.F ≤ cap) :
    tab cap M.t1N = mapT1Table M ++ List.replicate (cap - M.F) 0 :=
  tab_eq_append_zero M.F cap M.t1N (mapT1Table M) h (mapT1Table_length M)
    (fun i hi => by simp [Map.t1N, hi, mapT1Table]) (fun _ hi => surf_t1N_of_le M hi)

lemma tab_t2N_eq (M : Map) {cap : ℕ} (h : M.F ≤ cap) :
    tab cap M.t2N = mapT2Table M ++ List.replicate (cap - M.F) 0 :=
  tab_eq_append_zero M.F cap M.t2N (mapT2Table M) h (mapT2Table_length M)
    (fun i hi => by simp [Map.t2N, hi, mapT2Table]) (fun _ hi => surf_t2N_of_le M hi)

lemma tab_labN_eq (M : NodeMap) {cap : ℕ} (h : M.F ≤ cap) :
    tab cap M.labN = nodeMapLabCodeTable M ++ List.replicate (cap - M.F) 0 :=
  tab_eq_append_zero M.F cap M.labN (nodeMapLabCodeTable M) h (nodeMapLabCodeTable_length M)
    (fun i hi => by simp [NodeMap.labN, hi, nodeMapLabCodeTable]) (fun _ hi => surf_labN_of_le M hi)

lemma assn_tab_t0N_split (p : ℕ) (M : Map) {cap : ℕ} (h : M.F ≤ cap) :
    Assn.list p (tab cap M.t0N) =
      Assn.list p (mapT0Table M) * Assn.free (p + M.F) (cap - M.F) := by
  rw [tab_t0N_eq M h, Assn.list_append, mapT0Table_length]; rfl

lemma assn_tab_t1N_split (p : ℕ) (M : Map) {cap : ℕ} (h : M.F ≤ cap) :
    Assn.list p (tab cap M.t1N) =
      Assn.list p (mapT1Table M) * Assn.free (p + M.F) (cap - M.F) := by
  rw [tab_t1N_eq M h, Assn.list_append, mapT1Table_length]; rfl

lemma assn_tab_t2N_split (p : ℕ) (M : Map) {cap : ℕ} (h : M.F ≤ cap) :
    Assn.list p (tab cap M.t2N) =
      Assn.list p (mapT2Table M) * Assn.free (p + M.F) (cap - M.F) := by
  rw [tab_t2N_eq M h, Assn.list_append, mapT2Table_length]; rfl

lemma assn_tab_labN_split (p : ℕ) (M : NodeMap) {cap : ℕ} (h : M.F ≤ cap) :
    Assn.list p (tab cap M.labN) =
      Assn.list p (nodeMapLabCodeTable M) * Assn.free (p + M.F) (cap - M.F) := by
  rw [tab_labN_eq M h, Assn.list_append, nodeMapLabCodeTable_length]; rfl

/-! ## 2. Exact `isNode` Indicator Table -/

lemma l131IsNodePrefix_length (M : NodeMap) (n k : ℕ) :
    (l131IsNodePrefix M n k).length = n := by
  induction k with
  | zero => simp [l131IsNodePrefix]
  | succ k ih =>
    simp only [l131IsNodePrefix]
    split_ifs
    · cases M.lab ⟨k, by assumption⟩ <;> simp [ih]
    · exact ih

lemma l131IsNodeTable_length (M : NodeMap) (n : ℕ) :
    (l131IsNodeTable M n).length = n := by
  simp [l131IsNodeTable]

lemma l131IsNodePrefix_getElem (M : NodeMap) (n : ℕ) :
    ∀ k ≤ M.F, ∀ v (hv : v < n),
      (l131IsNodePrefix M n k)[v]'(by rw [l131IsNodePrefix_length]; exact hv) =
        if ∃ z : Fin M.F, z.1 < k ∧ M.lab z = some v then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro _ v hv
    simp [l131IsNodePrefix]
  | succ k ih =>
    intro hk v hv
    have hkF : k < M.F := by wr_omega
    have hlen : (l131IsNodePrefix M n k).length = n := l131IsNodePrefix_length M n k
    simp only [l131IsNodePrefix, dite_eq_left hkF]
    rcases Option.eq_none_or_eq_some (M.lab ⟨k, hkF⟩) with hlab | ⟨u, hlab⟩
    · simp only [hlab]
      rw [ih (by wr_omega) v hv]
      apply if_congr _ rfl rfl
      constructor
      · rintro ⟨z, hz, hl⟩; exact ⟨z, by wr_omega, hl⟩
      · rintro ⟨z, hz, hl⟩
        by_cases hzk : z.1 = k
        · have hz_eq : z = ⟨k, hkF⟩ := Fin.ext hzk
          rw [hz_eq, hlab] at hl; cases hl
        · exact ⟨z, by wr_omega, hl⟩
    · simp only [hlab]
      by_cases huv : u = v
      · subst huv
        rw [List.getElem_set_self (by rw [List.length_set, hlen]; exact hv),
            ite_eq_left ⟨⟨k, hkF⟩, Nat.lt_succ_self k, hlab⟩]
      · rw [List.getElem_set_ne huv (by rw [List.length_set, hlen]; exact hv), ih (by wr_omega) v hv]
        apply if_congr _ rfl rfl
        constructor
        · rintro ⟨z, hz, hl⟩; exact ⟨z, by wr_omega, hl⟩
        · rintro ⟨z, hz, hl⟩
          by_cases hzk : z.1 = k
          · have hz_eq : z = ⟨k, hkF⟩ := Fin.ext hzk
            rw [hz_eq, hlab] at hl
            exact absurd (Option.some.inj hl) huv
          · exact ⟨z, by wr_omega, hl⟩

lemma l131IsNodePrefix_eq_l131IsNodeTable (M : NodeMap) (n : ℕ) :
    l131IsNodePrefix M n M.F = l131IsNodeTable M n := by
  apply List.ext_getElem (by rw [l131IsNodePrefix_length, l131IsNodeTable_length])
  intro v h1 h2
  have hv : v < n := by rwa [l131IsNodePrefix_length] at h1
  rw [l131IsNodePrefix_getElem M n M.F le_rfl v hv]
  simp only [l131IsNodeTable, List.getElem_map, List.getElem_range]
  apply if_congr _ rfl rfl
  simp only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]
  exact ⟨fun ⟨z, _, hl⟩ => ⟨z, hl⟩, fun ⟨z, hl⟩ => ⟨z, z.2, hl⟩⟩

lemma l131IsNodeTable_getD_ne_zero (M : NodeMap) (n v : ℕ) (hv : v < n) :
    (l131IsNodeTable M n).getD v 0 ≠ 0 ↔ M.IsNode v := by
  rw [List.getD_eq_getElem _ _ (by rw [l131IsNodeTable_length]; exact hv)]
  simp only [l131IsNodeTable, List.getElem_map, List.getElem_range, List.any_eq_true,
    List.mem_finRange, true_and, beq_iff_eq, NodeMap.IsNode]
  split_ifs with h <;> simp [h]

/-! ## 3. Encoding Indexing and Cell Slicing -/

private lemma length_flatMap_pairs (ps : List (ℕ × ℕ)) :
    (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [List.flatMap_cons, ih]; wr_omega

lemma society_encode_length (S : Society) :
    S.encode.length = 3 + 2 * S.graph.m + S.sites.length := by
  simp only [Society.encode, Graph.encode, encPairs, encList, List.length_append, List.length_cons,
    length_flatMap_pairs, Graph.m]
  wr_omega

lemma society_encode_getElem_zero (S : Society) :
    S.encode[0]'(by rw [society_encode_length]; wr_omega) = S.graph.n := by
  simp [Society.encode, Graph.encode, encPairs]

lemma society_encode_getElem_one (S : Society) :
    S.encode[1]'(by rw [society_encode_length]; wr_omega) = S.graph.m := by
  simp [Society.encode, Graph.encode, encPairs, Graph.m]

lemma rendition_cells_encode_length (R : Rendition) :
    (R.cells.flatMap Cell.encode).length =
      (R.cells.flatMap Cell.ports).length + (R.cells.flatMap Cell.verts).length +
      (R.cells.flatMap Cell.edges).length + 4 * R.cells.length := by
  induction R.cells with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, cell_encode_length, ih]
    wr_omega

lemma rendition_targets_fP_eq (R : Rendition) :
    targets R.cells.length (fun k => (R.cells.getD k emptyCell).ports) =
      R.cells.flatMap Cell.ports := by
  have hgo : ∀ k ≤ R.cells.length,
      targets k (fun j => (R.cells.getD j emptyCell).ports) =
        (R.cells.take k).flatMap Cell.ports := by
    intro k; induction k with
    | zero => intro _; simp [targets]
    | succ k ih =>
      intro hk
      rw [targets_succ, ih (by wr_omega), List.take_succ_eq_append_getElem (by wr_omega),
          List.flatMap_append, List.flatMap_singleton, List.getD_eq_getElem _ _ (by wr_omega)]
  simpa using hgo R.cells.length le_rfl

lemma rendition_start_fP_eq (R : Rendition) :
    start (fun k => (R.cells.getD k emptyCell).ports) R.cells.length =
      (R.cells.flatMap Cell.ports).length := by
  rw [← length_targets, rendition_targets_fP_eq]

private lemma getD_append_mid' (a b c : List ℕ) (k : ℕ) (hk : k < b.length) :
    (a ++ b ++ c).getD (a.length + k) 0 = b[k]'hk := by
  rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp; wr_omega),
      List.getElem_append_right (by wr_omega)]
  simp [show a.length + k - a.length = k by wr_omega, List.getElem_append_left hk]

private lemma drop_take_append_mid' (a b c : List ℕ) :
    ((a ++ b ++ c).drop a.length).take b.length = b := by
  rw [List.append_assoc, List.drop_append_of_le_length le_rfl]
  simp

lemma c1_rendition_encode_cell_slice (R : Rendition) (i : ℕ) (hi : i < R.cells.length) :
    let c := R.cells[i]'hi
    let pos0 := cellEncOffset R i
    let pos1 := pos0 + 1 + c.ports.length
    let pos2 := pos1 + 1 + c.verts.length
    let pos3 := pos2 + 1 + c.edges.length
    pos3 + 1 = cellEncOffset R (i + 1) ∧
    pos3 + 1 < R.encode.length ∧
    R.encode.getD pos0 0 = c.ports.length ∧
    (R.encode.drop (pos0 + 1)).take c.ports.length = c.ports ∧
    R.encode.getD pos1 0 = c.verts.length ∧
    R.encode.getD pos2 0 = c.edges.length ∧
    (R.encode.drop (pos2 + 1)).take c.edges.length = c.edges ∧
    R.encode.getD pos3 0 = c.face := by
  intro c pos0 pos1 pos2 pos3
  have htake_succ : R.cells.take (i + 1) = R.cells.take i ++ [c] :=
    List.take_succ_eq_append_getElem hi
  have hfm_succ : ((R.cells.take (i + 1)).flatMap Cell.encode).length =
      ((R.cells.take i).flatMap Cell.encode).length + c.encode.length := by
    rw [htake_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
  have hpos3_eq : pos3 + 1 = cellEncOffset R (i + 1) := by
    simp only [pos3, pos2, pos1, pos0, cellEncOffset, hfm_succ, cell_encode_length]; wr_omega
  have hfm_split : R.cells.flatMap Cell.encode =
      (R.cells.take i).flatMap Cell.encode ++ c.encode ++ (R.cells.drop (i + 1)).flatMap Cell.encode := by
    have h1 : R.cells = R.cells.take i ++ c :: R.cells.drop (i + 1) := by
      have := List.take_append_drop i R.cells
      rw [← List.cons_getElem_drop_succ (h := hi)] at this
      exact this.symm
    conv_lhs => rw [h1]
    simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  let pref := R.map.encode ++ [R.outer, R.cells.length] ++ (R.cells.take i).flatMap Cell.encode
  let suff := (R.cells.drop (i + 1)).flatMap Cell.encode ++ [R.center]
  have hpref_len : pref.length = pos0 := by
    simp [pref, nodeMap_encode_length, pos0, cellEncOffset]; wr_omega
  have hsplit : R.encode = pref ++ c.encode ++ suff := by
    simp [pref, suff, Rendition.encode, hfm_split, List.append_assoc]
  have hpos3_lt : pos3 + 1 < R.encode.length := by
    rw [hsplit]
    simp only [List.length_append, hpref_len, cell_encode_length, suff, List.length_cons,
      List.length_nil, pos3, pos2, pos1]
    wr_omega
  have hc_eq : c.encode =
      [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
      [c.edges.length] ++ c.edges ++ [c.face] := by
    simp [Cell.encode, encList, List.append_assoc]
  have hsplit_eq : R.encode =
      pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
      [c.edges.length] ++ c.edges ++ [c.face] ++ suff := by
    rw [hsplit, hc_eq]; simp only [List.append_assoc]
  have hget : ∀ (p : List ℕ) (x : ℕ) (s : List ℕ) (pos : ℕ),
      R.encode = p ++ [x] ++ s → p.length = pos → R.encode.getD pos 0 = x := by
    intro p x s pos heq hpl
    have h := getD_append_mid' p [x] s 0 (by simp)
    rw [hpl, Nat.add_zero] at h; rw [heq]; simpa only [List.getElem_cons_zero] using h
  have hdt : ∀ (p b s : List ℕ) (pos : ℕ),
      R.encode = p ++ b ++ s → p.length = pos → (R.encode.drop pos).take b.length = b := by
    intro p b s pos heq hpl
    rw [heq, ← hpl]; exact drop_take_append_mid' p b s
  refine ⟨hpos3_eq, hpos3_lt,
    hget pref c.ports.length _ pos0 (by simpa only [List.append_assoc] using hsplit_eq) hpref_len,
    hdt (pref ++ [c.ports.length]) c.ports _ (pos0 + 1)
      (by simpa only [List.append_assoc] using hsplit_eq) (by simp [hpref_len]),
    hget (pref ++ [c.ports.length] ++ c.ports) c.verts.length _ pos1
      (by simpa only [List.append_assoc] using hsplit_eq) (by simp [hpref_len, pos1]; wr_omega),
    hget (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts) c.edges.length _ pos2
      (by simpa only [List.append_assoc] using hsplit_eq) (by simp [hpref_len, pos2, pos1]; wr_omega),
    hdt (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++ [c.edges.length])
      c.edges _ (pos2 + 1)
      (by simpa only [List.append_assoc] using hsplit_eq) (by simp [hpref_len, pos2, pos1]; wr_omega),
    hget (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
      [c.edges.length] ++ c.edges) c.face suff pos3
      (by simpa only [List.append_assoc] using hsplit_eq) (by simp [hpref_len, pos3, pos2, pos1]; wr_omega)⟩

/-! ## 4. Size Bounds and Preconditions from `hR` and `hCyl` -/

/-- Every vertex of `S` is either a node of `R.map` or a vertex of some cell, so
`S.graph.n ≤ R.map.F + (R.cells.flatMap Cell.verts).length`. -/
lemma rendition_n_le {S : Society} {R : Rendition} (hR : R.IsRendition S) :
    S.graph.n ≤ R.map.F + (R.cells.flatMap Cell.verts).length := by
  let L1 : List ℕ := (List.finRange R.map.F).filterMap R.map.lab
  let L2 : List ℕ := R.cells.flatMap Cell.verts
  have hsub : (Finset.range S.graph.n) ⊆ (L1 ++ L2).toFinset := by
    intro v hv
    rw [Finset.mem_range] at hv
    rw [List.mem_toFinset, List.mem_append]
    rcases hR.2.2.2.2.2.2.2.2.2.1 v hv with ⟨z, hz⟩ | ⟨c, hc, hvc⟩
    · left
      exact List.mem_filterMap.mpr ⟨z, List.mem_finRange z, hz⟩
    · right
      exact List.mem_flatMap.mpr ⟨c, hc, hvc⟩
  have hcard : S.graph.n ≤ (L1 ++ L2).length := by
    calc S.graph.n = (Finset.range S.graph.n).card := (Finset.card_range _).symm
      _ ≤ (L1 ++ L2).toFinset.card := Finset.card_le_card hsub
      _ ≤ (L1 ++ L2).length := List.toFinset_card_le _
  have hL1 : L1.length ≤ R.map.F := by
    simpa [L1] using List.length_filterMap_le R.map.lab (List.finRange R.map.F)
  rw [List.length_append] at hcard
  dsimp only [L2] at hcard
  wr_omega

/-- Every non-vortex cell has at most 3 terminals and the center cell has at most `S.graph.n`
terminals, so `(R.cells.flatMap Cell.ports).length ≤ 3 * R.cells.length + S.graph.n`. -/
lemma rendition_ports_total_le {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) :
    (R.cells.flatMap Cell.ports).length ≤ 3 * R.cells.length + S.graph.n := by
  have hcell_le : ∀ i : Fin R.cells.length,
      R.cells[i].ports.length ≤ if i.1 = R.center then S.graph.n else 3 := by
    intro i
    by_cases hic : i.1 = R.center
    · rw [ite_eq_left hic]
      obtain ⟨hnd, hpv, hvn, _⟩ := hR.2.2.2.2.1 R.cells[i] (List.getElem_mem i.2)
      have hsub : R.cells[i].ports.toFinset ⊆ Finset.range S.graph.n := by
        intro v hv
        rw [Finset.mem_range]
        exact hvn v (hpv v (List.mem_toFinset.mp hv))
      calc R.cells[i].ports.length = R.cells[i].ports.toFinset.card :=
            (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (Finset.range S.graph.n).card := Finset.card_le_card hsub
        _ = S.graph.n := Finset.card_range _
    · rw [ite_eq_right hic]
      exact hCyl.2 i hic
  have hsum_eq : (R.cells.flatMap Cell.ports).length =
      ((List.finRange R.cells.length).map fun i => R.cells[i].ports.length).sum := by
    rw [List.length_flatMap]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2; simp
  have hgo : ∀ (l : List (Fin R.cells.length)), l.Nodup →
      (l.map fun i => R.cells[i].ports.length).sum ≤
        3 * l.length + if ∃ i ∈ l, i.1 = R.center then S.graph.n else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have iht := ih hnd.2
      have ha_le := hcell_le a
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      by_cases ha : a.1 = R.center
      · have hnot : ¬ ∃ i ∈ tl, i.1 = R.center := by
          rintro ⟨i, hi, hic⟩
          have hia : i = a := Fin.ext (hic.trans ha.symm)
          exact hnd.1 (hia ▸ hi)
        rw [ite_eq_left ha] at ha_le
        rw [ite_eq_right hnot] at iht
        rw [ite_eq_left ⟨a, List.mem_cons_self .., ha⟩]
        wr_omega
      · rw [ite_eq_right ha] at ha_le
        split_ifs at iht ⊢ <;> first | wr_omega | (exfalso; rcases ‹∃ i ∈ tl, i.1 = R.center› with ⟨i, hi, hic⟩; exact ‹¬ ∃ i ∈ a :: tl, i.1 = R.center› ⟨i, List.mem_cons_of_mem a hi, hic⟩)
  have h1 := hgo (List.finRange R.cells.length) (List.nodup_finRange _)
  simp only [List.length_finRange] at h1
  split_ifs at h1 <;> wr_omega

/-- Preconditions of `rectRefineOrdCellsSpec` derived from `hR : R.IsRendition S` and
`hCyl : R.IsCylindrical`. -/
lemma rendition_refine_preconds {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) :
    R.map.IsValid ∧
    (∀ i : Fin R.cells.length, i.1 ≠ R.center →
      R.cells[i].ports.Nodup ∧ R.cells[i].ports.length ≤ 3 ∧
      ∃ h : R.cells[i].face < R.map.F, R.map.AppearsAround ⟨R.cells[i].face, h⟩ R.cells[i].ports) ∧
    (∀ i j : Fin R.cells.length, i ≠ j → i.1 ≠ R.center → j.1 ≠ R.center →
      ∀ (hi : R.cells[i].face < R.map.F) (hj : R.cells[j].face < R.map.F),
        ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩) := by
  refine ⟨hR.1, fun i hi => ?_, fun i j hij _ _ hi hj => hR.2.2.2.2.2.2.1 i j hij hi hj⟩
  obtain ⟨hnd, _, _, hf, happ⟩ := hR.2.2.2.2.1 R.cells[i] (List.getElem_mem i.2)
  exact ⟨hnd, hCyl.2 i hi, hf, happ⟩

/-- Properties of `edgeToCellPrefix R.cells S.graph.m R.cells.length` from `hR : R.IsRendition S`. -/
lemma rendition_edgeToCell_spec {S : Society} {R : Rendition} (hR : R.IsRendition S) :
    (∀ c ∈ R.cells, ∀ e ∈ c.edges, e < S.graph.m) ∧
    (∀ i : Fin R.cells.length, ∀ e ∈ R.cells[i].edges,
      (edgeToCellPrefix R.cells S.graph.m R.cells.length).getD e 0 = i.1) ∧
    (∀ e < S.graph.m,
      ∃ h : (edgeToCellPrefix R.cells S.graph.m R.cells.length).getD e 0 < R.cells.length,
        e ∈ (R.cells[(edgeToCellPrefix R.cells S.graph.m R.cells.length).getD e 0]'h).edges) := by
  have hlt : ∀ c ∈ R.cells, ∀ e ∈ c.edges, e < S.graph.m := fun c hc e he =>
    (hR.2.2.2.2.2.2.2.1 c hc e he).1
  have hdisj : ∀ i j : Fin R.cells.length, i ≠ j → ∀ e, e ∈ R.cells[i].edges → e ∉ R.cells[j].edges := by
    intro i j hij e hei hej
    obtain ⟨k, _, huniq⟩ := hR.2.2.2.2.2.2.2.2.1 e (hlt _ (List.getElem_mem i.2) e hei)
    exact hij ((huniq i hei).trans (huniq j hej).symm)
  have hget : ∀ i : Fin R.cells.length, ∀ e ∈ R.cells[i].edges,
      (edgeToCellPrefix R.cells S.graph.m R.cells.length).getD e 0 = i.1 := fun i e he =>
    edgeToCellPrefix_getD_eq hlt hdisj R.cells.length le_rfl i.1 i.2 i.2 e he
  refine ⟨hlt, hget, fun e he => ?_⟩
  obtain ⟨i, hei, _⟩ := hR.2.2.2.2.2.2.2.2.1 e he
  have hval := hget i e hei
  refine ⟨by rw [hval]; exact i.2, ?_⟩
  rw [Fin.getElem_fin] at hei
  simpa only [hval] using hei

lemma l131PinMap_F_le (R : Rendition) :
    (l131PinMap R).F ≤ R.map.F + 12 * R.cells.length := by
  have hF_le12 : ∀ (M0 : NodeMap) (l : List Cell),
      (refineCellsListDet M0 l).F ≤ M0.F + 12 * l.length := by
    intro M0 l; induction l generalizing M0 with
    | nil => simp [refineCellsListDet]
    | cons c l ih =>
      have hstep : (refineCellDet M0 c).F ≤ M0.F + 12 := by
        unfold refineCellDet; split_ifs
        · unfold refineCellAtCorners
          generalize (scanFaceCornersDet M0 _ _).map (fun t => t.2.1) = cs
          rcases cs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> dsimp only <;> wr_omega
        · wr_omega
      have := ih (refineCellDet M0 c)
      simp only [refineCellsListDet, List.length_cons] at this ⊢; wr_omega
  unfold l131PinMap refineOrdCellsDet
  have hlen : (((List.finRange R.cells.length).filter fun i => decide (i.1 ≠ R.center)).map
      fun i => R.cells[i]).length ≤ R.cells.length := by
    rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp)
  exact le_trans (hF_le12 R.map _) (by wr_omega)

end

end MinorDecomp.Wall

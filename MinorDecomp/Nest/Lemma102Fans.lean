module

public import MinorDecomp.Nest.DiskSplitHyp
public import MinorDecomp.Nest.FanReroute
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Witness-to-crossing reductions for Lemma 10.2 (`lem:classify-disk`)

This file proves the two branch-bounding reductions of **Lemma 10.2** (`lem:classify-disk`,
Section 10) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

1. **`crosses_to_hasDisjointCrossingPairs`:** `B` pairwise vertex-disjoint `CrossWitness`es in a
   root `BankedCylinder S t` (`2 ≤ t`) yield `HasDisjointCrossingPairs S cyl.allRadials
   (cyl.outerAt ⟨t - 1, _⟩) B`.
2. **`fans_to_hasDisjointCrossingPairs`:** `k = 2B - 1` nested `FanWitness`es in a root
   `BankedCylinder S t` (`2 ≤ t`, each with `x_i ≥ 2 (k^2 + B)`) yield `HasDisjointCrossingPairs
   S cyl.allRadials (cyl.outerAt ⟨t - 1, _⟩) B` via tail rerouting (`fan_reroute_rails_bound`),
   backwards status selection (`backwards_status_selection`), Menger extraction
   (`fan_menger_paths`), properness truncation, greedy path picking
   (`choose_distinct_from_finsets`), and cycle-contact transfer (`lemma_10_3_part3`).
-/

namespace MinorDecomp

public section

/-! ## 1. Basic path helpers and red–blue transaction builder -/

private lemma path_first_eq {P : Path} (h : 0 < P.verts.length) :
    P.first = P.verts[0]'h := by
  rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h) with ⟨x, xs, hvs⟩
  simp [Path.first, hvs]

private lemma path_last_eq {P : Path} (h : 0 < P.verts.length) :
    P.last = P.verts[P.verts.length - 1]'(by omega) := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have hlt : P.verts.length - 1 < P.verts.length := by omega
  rw [List.getElem?_eq_getElem hlt]
  rfl

/-- Truncating a simple path `Q` (with `Q.first ∉ redSet` and `Q.last ∈ redSet`) at its first hit
in `redSet` yields a simple path `Q'` inside `Q` with the same start, ending in `redSet`, and
avoiding `redSet` at all internal vertices. -/
private theorem path_truncate_at_finset {G : Graph} {V E : Set ℕ} {Q : Path}
    (hQ : Q.IsPathIn G V E) (redSet : Finset ℕ)
    (_hf : Q.first ∉ redSet) (hl : Q.last ∈ redSet) :
    ∃ Q' : Path,
      Q'.IsPathIn G V E ∧
      Q'.first = Q.first ∧
      Q'.last ∈ redSet ∧
      (∀ v ∈ Q'.verts, v ∈ Q.verts) ∧
      (∀ e ∈ Q'.edges, e ∈ Q.edges) ∧
      (∀ v ∈ Q'.inner, v ∉ redSet) := by
  classical
  have hpos : 0 < Q.verts.length := List.length_pos_iff.mpr hQ.1
  have hex : ∃ i : ℕ, ∃ hi : i < Q.verts.length, Q.verts[i]'hi ∈ redSet := by
    refine ⟨Q.verts.length - 1, by omega, ?_⟩
    rw [← path_last_eq hpos]; exact hl
  let m : ℕ := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_lt : m < Q.verts.length := hm_spec.1
  have hm_mem : Q.verts[m]'hm_lt ∈ redSet := hm_spec.2
  have hm_min : ∀ i < m, ∀ hi : i < Q.verts.length, Q.verts[i]'hi ∉ redSet := fun i hi hi' hmem =>
    Nat.find_min hex hi ⟨hi', hmem⟩
  let Q' : Path := Q.subpath 0 m
  have hQ'_p := Path.subpath_isPathIn hQ (lo := 0) (hi := m) (Nat.zero_le m) hm_lt
  have hQ'_f : Q'.first = Q.first := by
    rw [Path.subpath_first (P := Q) (lo := 0) (hi := m) (Nat.zero_le m) hm_lt, ← path_first_eq hpos]
  have hQ'_l : Q'.last = Q.verts[m]'hm_lt :=
    Path.subpath_last (P := Q) (lo := 0) (hi := m) (Nat.zero_le m) hm_lt
  refine ⟨Q', hQ'_p, hQ'_f, hQ'_l ▸ hm_mem, fun v hv => ?_, fun e he => ?_, ?_⟩
  · obtain ⟨q, _, _, hq_lt, rfl⟩ :=
      (Path.mem_subpath_verts_iff (P := Q) (lo := 0) (hi := m) (Nat.zero_le m) hm_lt v).mp hv
    exact List.getElem_mem hq_lt
  · simp only [Q', Path.subpath, List.mem_map, List.mem_range] at he
    obtain ⟨j, hj, rfl⟩ := he
    have hEL := hQ.2.2.1
    rw [List.getD_eq_getElem _ _ (by omega : 0 + j < Q.edges.length)]
    exact List.getElem_mem _
  · intro v hv hv_red
    have hv_tail : v ∈ Q'.verts.tail.dropLast := hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_tail
    have hQ'_len : Q'.verts.length = m + 1 := by
      simp only [Q', Path.subpath, List.length_map, List.length_range]; omega
    have htail_len : Q'.verts.tail.length = m := by rw [List.length_tail, hQ'_len]; omega
    have hk_lt : k + 1 < m := by
      rw [List.length_dropLast, htail_len] at hk; omega
    have hget : Q'.verts.tail.dropLast[k]'hk = Q.verts[k + 1]'(by omega) := by
      rw [List.getElem_dropLast, List.getElem_tail]
      simp only [Q', Path.subpath, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by omega : 0 + (k + 1) < Q.verts.length)]
      congr 1; omega
    rw [hget] at hv_red
    exact hm_min (k + 1) hk_lt (by omega) hv_red

/-- Pairwise vertex-disjoint proper red–blue paths in a `BankedCylinder` form a proper transaction. -/
private theorem redBlue_paths_isTransaction {S : Society} (hS : S.IsValid) {t : ℕ}
    (cyl : BankedCylinder S t) {n : ℕ} (Ps : Fin n → Path)
    (hpath : ∀ j : Fin n, (Ps j).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hproper : ∀ j : Fin n, ∀ v ∈ (Ps j).inner, v ∉ S.sites)
    (hdisj : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (Ps j₁).verts} {v | v ∈ (Ps j₂).verts})
    (hends : ∀ j : Fin n,
      (∃ r b : Fin (t / 2), (Ps j).first = (cyl.red r).first ∧ (Ps j).last = (cyl.blue b).first) ∨
      (∃ b r : Fin (t / 2), (Ps j).first = (cyl.blue b).first ∧ (Ps j).last = (cyl.red r).first)) :
    (Transaction.mk (List.ofFn Ps)).IsTransaction S := by
  obtain ⟨A, B, hA, hB, hAB, hredA, hblueB⟩ :=
    cyl.horder.exists_disjoint_segments hS.2.1
  refine ⟨fun P hP => ?_, fun i j hij v hvi hvj => ?_, A, B, hA, hB, hAB, fun P hP => ?_⟩
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hP
    exact ⟨hpath k, hproper k⟩
  · have hi : i.1 < n := by simpa using i.2
    have hj : j.1 < n := by simpa using j.2
    have hne : (⟨i.1, hi⟩ : Fin n) ≠ ⟨j.1, hj⟩ :=
      fun h => hij (Fin.ext (congrArg (Fin.val (n := n)) h))
    simp only [Fin.getElem_fin, List.getElem_ofFn] at hvi hvj
    exact Set.disjoint_left.mp (hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne) hvi hvj
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hP
    rcases hends k with ⟨r, b, hf, hl⟩ | ⟨b, r, hf, hl⟩
    · exact Or.inl ⟨hf ▸ hredA _ (List.mem_ofFn.mpr ⟨r, rfl⟩),
        hl ▸ hblueB _ (List.mem_ofFn.mpr ⟨b, rfl⟩)⟩
    · exact Or.inr ⟨hf ▸ hblueB _ (List.mem_ofFn.mpr ⟨b, rfl⟩),
        hl ▸ hredA _ (List.mem_ofFn.mpr ⟨r, rfl⟩)⟩

/-! ## Menger extraction inside the edges of the source sets -/

open Classical in
/-- The graph `G` with every edge outside `E` turned into a loop at its first end. The edge
numbers do not change, and a loop joins no two distinct vertices. -/
private noncomputable def loopOutside (G : Graph) (E : Set ℕ) : Graph :=
  ⟨G.n, List.ofFn fun e : Fin G.m => if e.1 ∈ E then G.edge e else ((G.edge e).1, (G.edge e).1)⟩

private theorem loopOutside_m (G : Graph) (E : Set ℕ) : (loopOutside G E).m = G.m := by
  simp [loopOutside, Graph.m]

private theorem loopOutside_edge_mem {G : Graph} {E : Set ℕ} {e : ℕ}
    (h : e < (loopOutside G E).m) (he : e ∈ E) :
    (loopOutside G E).edge ⟨e, h⟩ = G.edge ⟨e, loopOutside_m G E ▸ h⟩ := by
  classical
  simp [loopOutside, Graph.edge, he]

private theorem loopOutside_edge_not_mem {G : Graph} {E : Set ℕ} {e : ℕ}
    (h : e < (loopOutside G E).m) (he : e ∉ E) :
    ((loopOutside G E).edge ⟨e, h⟩).1 = ((loopOutside G E).edge ⟨e, h⟩).2 := by
  classical
  simp [loopOutside, Graph.edge, he]

private theorem loopOutside_valid {G : Graph} (hG : G.IsValid) (E : Set ℕ) :
    (loopOutside G E).IsValid := by
  classical
  intro e he
  simp only [loopOutside, List.mem_ofFn] at he
  obtain ⟨i, rfl⟩ := he
  have hi := hG (G.edge i) (List.getElem_mem i.2)
  split_ifs
  · exact hi
  · exact ⟨hi.1, hi.1⟩

/-- An edge of `loopOutside G E` between two distinct vertices lies in `E`. -/
private theorem loopOutside_joins {G : Graph} {E : Set ℕ} {e : ℕ} (h : e < (loopOutside G E).m)
    {u v : ℕ} (huv : u ≠ v) (hJ : Joins ((loopOutside G E).edge ⟨e, h⟩) u v) :
    e ∈ E ∧ Joins (G.edge ⟨e, loopOutside_m G E ▸ h⟩) u v := by
  by_cases he : e ∈ E
  · exact ⟨he, loopOutside_edge_mem h he ▸ hJ⟩
  · have hl := loopOutside_edge_not_mem h he
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (h1.symm.trans (hl.trans h2)) huv
    · exact absurd (h2.symm.trans (hl.symm.trans h1)) huv

/-- A path of `G` with its edges in `E` is a path of `loopOutside G E`. -/
private theorem isPathIn_loopOutside {G : Graph} {E V E' : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E') (hE : ∀ e ∈ P.edges, e ∈ E) :
    P.IsPathIn (loopOutside G E) V {e | e < (loopOutside G E).m} := by
  refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, fun i => ?_⟩
  obtain ⟨hlt, _, hJ⟩ := hP.2.2.2.2 i
  have hlt' : P.edges[i] < (loopOutside G E).m := by rw [loopOutside_m]; exact hlt
  refine ⟨hlt', hlt', ?_⟩
  rw [loopOutside_edge_mem hlt' (hE _ (List.getElem_mem _))]
  exact hJ

/-- A path of `loopOutside G E` is a path of `G` with its edges in `E`. -/
private theorem isPathIn_of_loopOutside {G : Graph} {E V E' : Set ℕ} {P : Path}
    (hP : P.IsPathIn (loopOutside G E) V E') :
    P.IsPathIn G V {e | e ∈ E ∧ e ∈ E'} := by
  refine ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, fun i => ?_⟩
  obtain ⟨hlt, hE', hJ⟩ := hP.2.2.2.2 i
  have hlen := hP.2.2.1
  have hne : P.verts.getD i 0 ≠ P.verts.getD (i + 1) 0 := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    intro h
    have := (List.Nodup.getElem_inj_iff hP.2.1).mp h
    omega
  obtain ⟨hE, hJ'⟩ := loopOutside_joins hlt hne hJ
  exact ⟨loopOutside_m G E ▸ hlt, ⟨hE, hE'⟩, hJ'⟩

/-- The vertices of a path whose edges give adjacencies of `G''` are joined in `G''` inside any
set holding the path. -/
private theorem path_reachable_induce {G : Graph} {s E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G s E) {G'' : SimpleGraph ℕ}
    (hadj : ∀ (e : ℕ) (h : e < G.m), e ∈ E → ∀ u v, u ≠ v → Joins (G.edge ⟨e, h⟩) u v →
      G''.Adj u v) :
    ∀ i (hi : i < P.verts.length), (G''.induce s).Reachable
      ⟨P.verts[0]'(by omega), hP.2.2.2.1 _ (List.getElem_mem _)⟩
      ⟨P.verts[i], hP.2.2.2.1 _ (List.getElem_mem _)⟩ := by
  intro i
  induction i with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ i ih =>
    intro hi
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    have hlen := hP.2.2.1
    obtain ⟨hlt, hE, hJ⟩ := hP.2.2.2.2 ⟨i, by omega⟩
    rw [SimpleGraph.induce_adj]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hJ
    refine hadj _ hlt hE _ _ (fun h => ?_) hJ
    have := (List.Nodup.getElem_inj_iff hP.2.1).mp h
    omega

/-- **Menger extraction with the source sets connected by given edges** (Lemma 10.2): the version of
`fan_menger_paths` whose paths use, inside the source sets, only the given edges `AE j`. It applies
`fan_menger_paths` to `G` with every other edge turned into a loop. -/
private theorem fan_menger_paths_edges {G : Graph} (hG : G.IsValid) {B : ℕ}
    (A : Fin B → Finset ℕ) (AE : Fin B → Set ℕ) (blue : Fin B → ℕ)
    (hA_sub : ∀ j : Fin B, ∀ v ∈ A j, v < G.n)
    (hA_conn : ∀ j : Fin B, ∀ u ∈ A j, ∀ v ∈ A j, ∃ P : Path,
      P.IsPathIn G {w | w ∈ A j} (AE j) ∧ P.first = u ∧ P.last = v)
    (hA_disj : ∀ j₁ j₂ : Fin B, j₁ ≠ j₂ → Disjoint (A j₁) (A j₂))
    (hblue_mem : ∀ j : Fin B, blue j ∈ A j)
    (tails : Fin B → Fin B → Path)
    (attach : Fin B → Fin B → ℕ)
    (redSet : Finset ℕ)
    (htails_path : ∀ j t : Fin B, (tails j t).IsPathIn G {v | v < G.n} {e | e < G.m})
    (htails_disj : ∀ j t₁ t₂ : Fin B, t₁ ≠ t₂ →
      Disjoint {v | v ∈ (tails j t₁).verts} {v | v ∈ (tails j t₂).verts})
    (htails_off_A : ∀ j t : Fin B, ∀ v ∈ (tails j t).verts, v ∉ A j)
    (htails_end : ∀ j t : Fin B, (tails j t).last ∈ redSet)
    (hattach : ∀ j t : Fin B, ∃ h : attach j t < G.m, ∃ a ∈ A j,
      Joins (G.edge ⟨attach j t, h⟩) a (tails j t).first) :
    ∃ Q : Fin B → Path,
      (∀ j : Fin B, (Q j).IsPathIn G
        {v | (∃ j : Fin B, v ∈ A j) ∨ (∃ j t : Fin B, v ∈ (tails j t).verts)}
        {e | ∃ _h : e < G.m, (∃ j : Fin B, e ∈ AE j) ∨
          (∃ j t : Fin B, e ∈ (tails j t).edges) ∨ (∃ j t : Fin B, e = attach j t)}) ∧
      (∀ j : Fin B, (Q j).first = blue j) ∧
      (∀ j : Fin B, (Q j).last ∈ redSet) ∧
      (∀ j₁ j₂ : Fin B, j₁ ≠ j₂ →
        Disjoint {v | v ∈ (Q j₁).verts} {v | v ∈ (Q j₂).verts}) := by
  classical
  let E : Set ℕ := {e | ∃ _h : e < G.m, (∃ j : Fin B, e ∈ AE j) ∨
    (∃ j t : Fin B, e ∈ (tails j t).edges) ∨ (∃ j t : Fin B, e = attach j t)}
  let G' := loopOutside G E
  have hG' : G'.IsValid := loopOutside_valid hG E
  have hm : G'.m = G.m := loopOutside_m G E
  have hA_conn' : ∀ j : Fin B, (G'.adj.induce (A j : Set ℕ)).Connected := by
    intro j
    have : Nonempty (A j : Set ℕ) := ⟨⟨blue j, hblue_mem j⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨P, hP, hPf, hPl⟩ := hA_conn j a.1 a.2 b.1 b.2
    have hpos : 0 < P.verts.length := List.length_pos_iff.mpr hP.1
    have hadj : ∀ (e : ℕ) (h : e < G.m), e ∈ AE j → ∀ u v, u ≠ v →
        Joins (G.edge ⟨e, h⟩) u v → G'.adj.Adj u v := by
      intro e h he u v huv hJ
      have h' : e < G'.m := by rw [hm]; exact h
      have heE : e ∈ E := ⟨h, Or.inl ⟨j, he⟩⟩
      refine ⟨huv, G'.edge ⟨e, h'⟩, List.getElem_mem _, ?_⟩
      rw [loopOutside_edge_mem h' heE]
      exact hJ
    have hr := path_reachable_induce hP hadj (P.verts.length - 1) (by omega)
    have ha : a = ⟨P.verts[0]'hpos, hP.2.2.2.1 _ (List.getElem_mem _)⟩ := by
      apply Subtype.ext
      rw [← hPf, path_first_eq hpos]
    have hb : b = ⟨P.verts[P.verts.length - 1]'(by omega), hP.2.2.2.1 _ (List.getElem_mem _)⟩ := by
      apply Subtype.ext
      rw [← hPl, path_last_eq hpos]
    rw [ha, hb]
    exact hr
  have htails' : ∀ j t : Fin B, (tails j t).IsPathIn G' {v | v < G'.n} {e | e < G'.m} := by
    intro j t
    refine isPathIn_loopOutside (htails_path j t) fun e he => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨((htails_path j t).2.2.2.2 ⟨i, hi⟩).1, Or.inr (Or.inl ⟨j, t, List.getElem_mem _⟩)⟩
  have hattach' : ∀ j t : Fin B, ∃ h : attach j t < G'.m, ∃ a ∈ A j,
      Joins (G'.edge ⟨attach j t, h⟩) a (tails j t).first := by
    intro j t
    obtain ⟨h, a, ha, hJ⟩ := hattach j t
    have h' : attach j t < G'.m := by rw [hm]; exact h
    refine ⟨h', a, ha, ?_⟩
    rw [loopOutside_edge_mem h' ⟨h, Or.inr (Or.inr ⟨j, t, rfl⟩)⟩]
    exact hJ
  obtain ⟨Q, hQp, hQf, hQl, hQd⟩ := fan_menger_paths hG' A blue hA_sub hA_conn' hA_disj
    hblue_mem tails attach redSet htails' htails_disj htails_off_A htails_end hattach'
  refine ⟨Q, fun j => ?_, hQf, hQl, hQd⟩
  have h := isPathIn_of_loopOutside (hQp j)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i => by
    obtain ⟨hlt, ⟨hE, _⟩, hJ⟩ := h.2.2.2.2 i
    exact ⟨hlt, hE, hJ⟩⟩

/-! ## 2. `B` disjoint crosses yield `HasDisjointCrossingPairs` -/

/-- `B` pairwise vertex-disjoint `CrossWitness`es in a `BankedCylinder S t` (`2 ≤ t`) yield
`HasDisjointCrossingPairs S cyl.allRadials (cyl.outerAt ⟨t - 1, _⟩) B`. -/
theorem crosses_to_hasDisjointCrossingPairs {S : Society} (hS : S.IsValid) {t B : ℕ}
    (ht2 : 2 ≤ t) (cyl : BankedCylinder S t)
    (cw : Fin B → CrossWitness S cyl)
    (hdisj : ∀ j₁ j₂ : Fin B, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (cw j₁).P₁.verts} {v | v ∈ (cw j₂).P₁.verts} ∧
      Disjoint {v | v ∈ (cw j₁).P₁.verts} {v | v ∈ (cw j₂).P₂.verts} ∧
      Disjoint {v | v ∈ (cw j₁).P₂.verts} {v | v ∈ (cw j₂).P₁.verts} ∧
      Disjoint {v | v ∈ (cw j₁).P₂.verts} {v | v ∈ (cw j₂).P₂.verts}) :
    HasDisjointCrossingPairs S cyl.allRadials (cyl.outerAt ⟨t - 1, by omega⟩) B := by
  let Q₁ : Fin B → Path := fun j => (cw j).P₁
  let Q₂ : Fin B → Path := fun j => (cw j).P₂
  have ht_even := cyl.ht_even
  let sel : Fin (4 * B) → Fin t := fun idx =>
    let j : Fin B := ⟨idx.1 / 4, by omega⟩
    match idx.1 % 4 with
    | 0 => ⟨((cw j).r₁).1, by omega⟩
    | 1 => ⟨t / 2 + ((cw j).b₁).1, by omega⟩
    | 2 => ⟨((cw j).r₂).1, by omega⟩
    | _ => ⟨t / 2 + ((cw j).b₂).1, by omega⟩
  have hsel_red : ∀ (r : Fin (t / 2)),
      cyl.allRadials ⟨r.1, by omega⟩ = cyl.red r := fun r => by
    unfold BankedCylinder.allRadials
    simp only [r.2, ↓reduceDIte]
  have hsel_blue : ∀ (b : Fin (t / 2)),
      cyl.allRadials ⟨t / 2 + b.1, by omega⟩ = cyl.blue b := fun b => by
    unfold BankedCylinder.allRadials
    have hnot : ¬ t / 2 + b.1 < t / 2 := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp only; omega)
  have hmem_first : ∀ {P : Path}, P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      P.first ∈ P.verts := fun hP => by
    rw [path_first_eq (List.length_pos_iff.mpr hP.1)]; exact List.getElem_mem _
  have hmem_last : ∀ {P : Path}, P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      P.last ∈ P.verts := fun hP => by
    rw [path_last_eq (List.length_pos_iff.mpr hP.1)]; exact List.getElem_mem _
  have hsel_first_in : ∀ idx : Fin (4 * B),
      let j : Fin B := ⟨idx.1 / 4, by omega⟩
      (idx.1 % 4 = 0 → (cyl.allRadials (sel idx)).first = (cw j).P₁.first) ∧
      (idx.1 % 4 = 1 → (cyl.allRadials (sel idx)).first = (cw j).P₁.last) ∧
      (idx.1 % 4 = 2 → (cyl.allRadials (sel idx)).first = (cw j).P₂.first) ∧
      (idx.1 % 4 = 3 → (cyl.allRadials (sel idx)).first = (cw j).P₂.last) := by
    intro idx
    dsimp only [sel]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h]; simp only [hsel_red]; exact (cw ⟨idx.1 / 4, by omega⟩).hP₁_ends.1.symm
    · rw [h]; simp only [hsel_blue]; exact (cw ⟨idx.1 / 4, by omega⟩).hP₁_ends.2.symm
    · rw [h]; simp only [hsel_red]; exact (cw ⟨idx.1 / 4, by omega⟩).hP₂_ends.1.symm
    · rw [h]; simp only [hsel_blue]; exact (cw ⟨idx.1 / 4, by omega⟩).hP₂_ends.2.symm
  have hsel_inj : Function.Injective sel := by
    intro a b heq
    by_contra hne
    have hfirst : (cyl.allRadials (sel a)).first = (cyl.allRadials (sel b)).first :=
      congrArg (fun idx => (cyl.allRadials idx).first) heq
    let ja : Fin B := ⟨a.1 / 4, by omega⟩
    let jb : Fin B := ⟨b.1 / 4, by omega⟩
    have hma := hsel_first_in a
    have hmb := hsel_first_in b
    by_cases hj : ja = jb
    · have ha4 : a.1 % 4 ≠ b.1 % 4 := by
        intro hm
        have hdiv : a.1 / 4 = b.1 / 4 := congrArg Fin.val hj
        exact hne (Fin.ext (by omega))
      have hsel_v : (sel a).1 = (sel b).1 := congrArg Fin.val heq
      have hdiv_eq : (⟨b.1 / 4, by omega⟩ : Fin B) = ja := hj.symm
      have hja_eq : (⟨a.1 / 4, by omega⟩ : Fin B) = ja := rfl
      have hm_lt_a : a.1 % 4 < 4 := Nat.mod_lt _ (by omega)
      have hm_lt_b : b.1 % 4 < 4 := Nat.mod_lt _ (by omega)
      interval_cases ha : a.1 % 4 <;> interval_cases hb : b.1 % 4
      all_goals try exact (ha4 (by omega)).elim
      all_goals
        simp only [sel, ha, hb, hdiv_eq, hja_eq] at hsel_v
        try (exact (cw ja).hr_ne (Fin.ext (by omega)))
        try (exact (cw ja).hb_ne (Fin.ext (by omega)))
    · have hpa : (cyl.allRadials (sel a)).first ∈ (cw ja).P₁.verts ∨
                 (cyl.allRadials (sel a)).first ∈ (cw ja).P₂.verts := by
        have : a.1 % 4 < 4 := Nat.mod_lt _ (by omega)
        interval_cases h : a.1 % 4
        · exact Or.inl (hma.1 rfl ▸ hmem_first (cw ja).hP₁)
        · exact Or.inl (hma.2.1 rfl ▸ hmem_last (cw ja).hP₁)
        · exact Or.inr (hma.2.2.1 rfl ▸ hmem_first (cw ja).hP₂)
        · exact Or.inr (hma.2.2.2 rfl ▸ hmem_last (cw ja).hP₂)
      have hpb : (cyl.allRadials (sel b)).first ∈ (cw jb).P₁.verts ∨
                 (cyl.allRadials (sel b)).first ∈ (cw jb).P₂.verts := by
        have : b.1 % 4 < 4 := Nat.mod_lt _ (by omega)
        interval_cases h : b.1 % 4
        · exact Or.inl (hmb.1 rfl ▸ hmem_first (cw jb).hP₁)
        · exact Or.inl (hmb.2.1 rfl ▸ hmem_last (cw jb).hP₁)
        · exact Or.inr (hmb.2.2.1 rfl ▸ hmem_first (cw jb).hP₂)
        · exact Or.inr (hmb.2.2.2 rfl ▸ hmem_last (cw jb).hP₂)
      have hd := hdisj ja jb hj
      rw [← hfirst] at hpb
      rcases hpa with ha1 | ha2 <;> rcases hpb with hb1 | hb2
      · exact Set.disjoint_left.mp hd.1 ha1 hb1
      · exact Set.disjoint_left.mp hd.2.1 ha1 hb2
      · exact Set.disjoint_left.mp hd.2.2.1 ha2 hb1
      · exact Set.disjoint_left.mp hd.2.2.2 ha2 hb2
  let Ps : Fin (B + B) → Path := fun idx =>
    if h : idx.1 < B then Q₁ ⟨idx.1, h⟩ else Q₂ ⟨idx.1 - B, by omega⟩
  have hPs_list : List.ofFn Ps = List.ofFn Q₁ ++ List.ofFn Q₂ := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [Ps, List.getElem_ofFn]
    by_cases h : i < B
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; exact h), List.getElem_ofFn]
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      simp
  have htx : (Transaction.mk (List.ofFn Q₁ ++ List.ofFn Q₂)).IsTransaction S := by
    rw [← hPs_list]
    refine redBlue_paths_isTransaction hS cyl Ps ?_ ?_ ?_ ?_
    · intro idx; unfold Ps; split_ifs with h
      · exact (cw ⟨idx.1, h⟩).hP₁
      · exact (cw ⟨idx.1 - B, by omega⟩).hP₂
    · intro idx; unfold Ps; split_ifs with h
      · exact (cw ⟨idx.1, h⟩).hP₁_proper
      · exact (cw ⟨idx.1 - B, by omega⟩).hP₂_proper
    · intro i₁ i₂ hne; unfold Ps; split_ifs with h1 h2 h2
      · exact (hdisj _ _ (fun h => hne (Fin.ext (congrArg (Fin.val (n := B)) h)))).1
      · by_cases heq : i₁.1 = i₂.1 - B
        · have hidx : (⟨i₁.1, h1⟩ : Fin B) = ⟨i₂.1 - B, by omega⟩ := Fin.ext heq
          rw [hidx]; exact (cw _).hdisj
        · exact (hdisj _ _ (fun h => heq (congrArg Fin.val h))).2.1
      · by_cases heq : i₁.1 - B = i₂.1
        · have hidx : (⟨i₁.1 - B, by omega⟩ : Fin B) = ⟨i₂.1, h2⟩ := Fin.ext heq
          rw [hidx]; exact (cw _).hdisj.symm
        · exact (hdisj _ _ (fun h => heq (congrArg Fin.val h))).2.2.1
      · exact (hdisj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))).2.2.2
    · intro idx; unfold Ps; split_ifs with h
      · exact Or.inl ⟨(cw _).r₁, (cw _).b₁, (cw _).hP₁_ends⟩
      · exact Or.inl ⟨(cw _).r₂, (cw _).b₂, (cw _).hP₂_ends⟩
  have hO_sub := cyl.hN.fullTrace_outer_anti cyl.arcChoice
    (show (⟨t - 2, by omega⟩ : Fin t) ≤ ⟨t - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
  have hcot_j : ∀ j : Fin B,
      IsCoterminal [(cw j).P₁, (cw j).P₂]
        [cyl.red (cw j).r₁, cyl.blue (cw j).b₁, cyl.red (cw j).r₂, cyl.blue (cw j).b₂]
        (cyl.outerAt ⟨t - 1, by omega⟩) := fun j =>
    isCoterminal_of_subset ((cw j).hcot ht2) hO_sub
  refine ⟨Q₁, Q₂, sel, hsel_inj, htx, fun j => (cw j).hcross, ?_⟩
  have hray_iff : ∀ R, R ∈ (List.ofFn fun i : Fin (4 * B) => cyl.allRadials (sel i)) ↔
      ∃ j : Fin B, R ∈ [cyl.red (cw j).r₁, cyl.blue (cw j).b₁, cyl.red (cw j).r₂, cyl.blue (cw j).b₂] := by
    intro R
    simp only [List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨idx, rfl⟩
      refine ⟨⟨idx.1 / 4, by omega⟩, ?_⟩
      dsimp only [sel]
      have : idx.1 % 4 < 4 := Nat.mod_lt _ (by omega)
      interval_cases h : idx.1 % 4
      · exact Or.inl (hsel_red _)
      · exact Or.inr (Or.inl (hsel_blue _))
      · exact Or.inr (Or.inr (Or.inl (hsel_red _)))
      · exact Or.inr (Or.inr (Or.inr (hsel_blue _)))
    · rintro ⟨j, rfl | rfl | rfl | rfl⟩
      · refine ⟨⟨4 * j.1, by omega⟩, ?_⟩
        dsimp only [sel]
        have h1 : 4 * j.1 % 4 = 0 := by omega
        have h2 : (⟨4 * j.1 / 4, by omega⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
        simp only [h1, h2, hsel_red]
      · refine ⟨⟨4 * j.1 + 1, by omega⟩, ?_⟩
        dsimp only [sel]
        have h1 : (4 * j.1 + 1) % 4 = 1 := by omega
        have h2 : (⟨(4 * j.1 + 1) / 4, by omega⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
        simp only [h1, h2, hsel_blue]
      · refine ⟨⟨4 * j.1 + 2, by omega⟩, ?_⟩
        dsimp only [sel]
        have h1 : (4 * j.1 + 2) % 4 = 2 := by omega
        have h2 : (⟨(4 * j.1 + 2) / 4, by omega⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
        simp only [h1, h2, hsel_red]
      · refine ⟨⟨4 * j.1 + 3, by omega⟩, ?_⟩
        dsimp only [sel]
        have h1 : (4 * j.1 + 3) % 4 = 3 := by omega
        have h2 : (⟨(4 * j.1 + 3) / 4, by omega⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
        simp only [h1, h2, hsel_blue]
  constructor
  · ext v
    simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq, List.mem_append]
    constructor
    · rintro ⟨⟨P, hPm, hvP⟩, hvO⟩
      rcases hPm with hPm | hPm
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hPm
        have h1 : v ∈ (unionPaths [(cw j).P₁, (cw j).P₂]).verts ∩ (cyl.outerAt ⟨t - 1, by omega⟩).verts :=
          ⟨⟨(cw j).P₁, List.mem_cons_self .., hvP⟩, hvO⟩
        rw [(hcot_j j).1] at h1
        obtain ⟨⟨R, hRm, hvR⟩, _⟩ := h1
        exact ⟨⟨R, (hray_iff R).mpr ⟨j, hRm⟩, hvR⟩, hvO⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hPm
        have h1 : v ∈ (unionPaths [(cw j).P₁, (cw j).P₂]).verts ∩ (cyl.outerAt ⟨t - 1, by omega⟩).verts :=
          ⟨⟨(cw j).P₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), hvP⟩, hvO⟩
        rw [(hcot_j j).1] at h1
        obtain ⟨⟨R, hRm, hvR⟩, _⟩ := h1
        exact ⟨⟨R, (hray_iff R).mpr ⟨j, hRm⟩, hvR⟩, hvO⟩
    · rintro ⟨⟨R, hRm, hvR⟩, hvO⟩
      obtain ⟨j, hRj⟩ := (hray_iff R).mp hRm
      have h1 : v ∈ (unionPaths [cyl.red (cw j).r₁, cyl.blue (cw j).b₁,
          cyl.red (cw j).r₂, cyl.blue (cw j).b₂]).verts ∩ (cyl.outerAt ⟨t - 1, by omega⟩).verts :=
        ⟨⟨R, hRj, hvR⟩, hvO⟩
      rw [← (hcot_j j).1] at h1
      obtain ⟨⟨P, hPm, hvP⟩, _⟩ := h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hPm
      rcases hPm with rfl | rfl
      · exact ⟨⟨(cw j).P₁, Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩), hvP⟩, hvO⟩
      · exact ⟨⟨(cw j).P₂, Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩), hvP⟩, hvO⟩
  · ext e
    simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq, List.mem_append]
    constructor
    · rintro ⟨⟨P, hPm, heP⟩, heO⟩
      rcases hPm with hPm | hPm
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hPm
        have h1 : e ∈ (unionPaths [(cw j).P₁, (cw j).P₂]).edges ∩ (cyl.outerAt ⟨t - 1, by omega⟩).edges :=
          ⟨⟨(cw j).P₁, List.mem_cons_self .., heP⟩, heO⟩
        rw [(hcot_j j).2] at h1
        obtain ⟨⟨R, hRm, heR⟩, _⟩ := h1
        exact ⟨⟨R, (hray_iff R).mpr ⟨j, hRm⟩, heR⟩, heO⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hPm
        have h1 : e ∈ (unionPaths [(cw j).P₁, (cw j).P₂]).edges ∩ (cyl.outerAt ⟨t - 1, by omega⟩).edges :=
          ⟨⟨(cw j).P₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), heP⟩, heO⟩
        rw [(hcot_j j).2] at h1
        obtain ⟨⟨R, hRm, heR⟩, _⟩ := h1
        exact ⟨⟨R, (hray_iff R).mpr ⟨j, hRm⟩, heR⟩, heO⟩
    · rintro ⟨⟨R, hRm, heR⟩, heO⟩
      obtain ⟨j, hRj⟩ := (hray_iff R).mp hRm
      have h1 : e ∈ (unionPaths [cyl.red (cw j).r₁, cyl.blue (cw j).b₁,
          cyl.red (cw j).r₂, cyl.blue (cw j).b₂]).edges ∩ (cyl.outerAt ⟨t - 1, by omega⟩).edges :=
        ⟨⟨R, hRj, heR⟩, heO⟩
      rw [← (hcot_j j).2] at h1
      obtain ⟨⟨P, hPm, heP⟩, _⟩ := h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hPm
      rcases hPm with rfl | rfl
      · exact ⟨⟨(cw j).P₁, Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩), heP⟩, heO⟩
      · exact ⟨⟨(cw j).P₂, Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩), heP⟩, heO⟩

/-! ## 3. `2B - 1` nested fans yield `HasDisjointCrossingPairs` -/

/-- `k = 2B - 1` nested `FanWitness`es in a `BankedCylinder S t` (`2 ≤ t`, `2 ≤ B`, each with
`2 * (k^2 + B) ≤ xs i`) yield `HasDisjointCrossingPairs S cyl.allRadials
(cyl.outerAt ⟨t - 1, _⟩) B` (Lemma 10.2). -/
theorem fans_to_hasDisjointCrossingPairs {S : Society} (hS : S.IsValid) {t B : ℕ}
    (ht2 : 2 ≤ t) (hB : 2 ≤ B) (cyl : BankedCylinder S t)
    (xs : Fin (2 * B - 1) → ℕ)
    (hxs_ge : ∀ i : Fin (2 * B - 1), 2 * ((2 * B - 1) ^ 2 + B) ≤ xs i)
    (fw : ∀ i : Fin (2 * B - 1), FanWitness S cyl B (xs i))
    (hsrc_disj : ∀ i₁ i₂ : Fin (2 * B - 1), i₁ ≠ i₂ →
      Disjoint (fw i₁).srcSet (fw i₂).srcSet)
    (hrail_off_later_src : ∀ i₁ i₂ : Fin (2 * B - 1), i₁.1 < i₂.1 →
      ∀ r : Fin (xs i₁), Disjoint {v | v ∈ ((fw i₁).rails r).verts} ((fw i₂).srcSet : Set ℕ))
    (hrail_off_earlier_src : ∀ i₁ i₂ : Fin (2 * B - 1), i₁.1 < i₂.1 →
      ∀ r : Fin (xs i₂), Disjoint {v | v ∈ ((fw i₂).rails r).verts} ((fw i₁).srcSet : Set ℕ))
    (hrail_off_later_rail : ∀ i₁ i₂ : Fin (2 * B - 1), i₁.1 < i₂.1 →
      ∀ (r₁ : Fin (xs i₁)) (r₂ : Fin (xs i₂)),
        Disjoint {v | v ∈ ((fw i₁).rails r₁).verts} {v | v ∈ ((fw i₂).rails r₂).verts})
    (hrail_off_later_tail : ∀ i₁ i₂ : Fin (2 * B - 1), i₁.1 < i₂.1 →
      ∀ (r : Fin (xs i₁)) (q : Fin (2 * B - 1)),
        Disjoint {v | v ∈ ((fw i₁).rails r).verts} {v | v ∈ ((fw i₂).tails q).verts})
    (hcont_blue : ∀ i₁ i₂ : Fin (2 * B - 1), i₁.1 < i₂.1 →
      ¬ (fw i₁).onDiscarded (cyl.blue (fw i₂).blueIdx).first)
    (hcont_tail : ∀ i₁ i₂ : Fin (2 * B - 1), i₁.1 < i₂.1 →
      ∀ q : Fin (2 * B - 1), ¬ (fw i₁).onDiscarded (cyl.red ((fw i₂).tailRed q)).first)
    (hcont_railRed : ∀ i₁ i₂ : Fin (2 * B - 1), i₁.1 < i₂.1 →
      ∀ r : Fin (xs i₂), ¬ (fw i₁).onDiscarded (cyl.red ((fw i₂).railRed r)).first)
    (hcont_blue_ne_rail : ∀ i₁ i₂ : Fin (2 * B - 1), i₁.1 < i₂.1 →
      ∀ r : Fin (xs i₁), (fw i₂).blueIdx ≠ (fw i₁).railBlue r) :
    HasDisjointCrossingPairs S cyl.allRadials (cyl.outerAt ⟨t - 1, by omega⟩) B := by
  classical
  let k := 2 * B - 1
  have ht_even := cyl.ht_even
  have hred_site : ∀ r : Fin (t / 2), (cyl.red r).first ∈ S.sites := fun r =>
    (cyl.hred_orth r).1.2.1
  have hblue_site : ∀ b : Fin (t / 2), (cyl.blue b).first ∈ S.sites := fun b =>
    (cyl.hblue_orth b).1.2.1
  have hred_ne_blue : ∀ (r b : Fin (t / 2)), (cyl.red r).first ≠ (cyl.blue b).first := fun r b heq => by
    have h1 : (cyl.red r).first ∈ (cyl.red r).verts := by
      rw [path_first_eq (List.length_pos_iff.mpr (cyl.hred_orth r).1.1.1)]; exact List.getElem_mem _
    have h2 : (cyl.blue b).first ∈ (cyl.blue b).verts := by
      rw [path_first_eq (List.length_pos_iff.mpr (cyl.hblue_orth b).1.1.1)]; exact List.getElem_mem _
    exact Set.disjoint_left.mp (cyl.hred_blue_disj r b) h1 (heq ▸ h2)
  have hrail_site_eq : ∀ (i : Fin k) (r : Fin (xs i)) (v : ℕ),
      v ∈ ((fw i).rails r).verts → v ∈ S.sites →
      v = (cyl.blue ((fw i).railBlue r)).first ∨ v = (cyl.red ((fw i).railRed r)).first := by
    intro i r v hv hvS
    by_cases hf : v = ((fw i).rails r).first
    · exact Or.inl (hf.trans ((fw i).hrail_ends r).1)
    · by_cases hl : v = ((fw i).rails r).last
      · exact Or.inr (hl.trans ((fw i).hrail_ends r).2)
      · exfalso
        have hpos : 0 < ((fw i).rails r).verts.length := List.length_pos_iff.mpr ((fw i).hrail_path r).1
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
        have hidx0 : idx ≠ 0 := fun h0 => hf (by subst h0; exact (path_first_eq hpos).symm)
        have hidxL : idx ≠ ((fw i).rails r).verts.length - 1 := fun hL =>
          hl (by subst hL; exact (path_last_eq hpos).symm)
        have hv_inn : ((fw i).rails r).verts[idx]'hidx ∈ ((fw i).rails r).inner := by
          unfold Path.inner
          have h1 : idx - 1 < ((fw i).rails r).verts.tail.dropLast.length := by
            rw [List.length_dropLast, List.length_tail]; omega
          have hget : ((fw i).rails r).verts.tail.dropLast[idx - 1]'h1 =
              ((fw i).rails r).verts[idx]'hidx := by
            rw [List.getElem_dropLast, List.getElem_tail]
            congr 1; omega
          exact hget ▸ List.getElem_mem h1
        exact (fw i).hrail_proper r _ hv_inn hvS
  -- Step 1: Tail rerouting for each fan `i : Fin k` against all later paths.
  have hreroute : ∀ i : Fin k,
      ∃ (tails' : Fin k → Path) (redIdx' : Fin k → Fin (t / 2)),
        (∀ q, (tails' q).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) ∧
        (∀ q, (tails' q).first = ((fw i).tails q).first) ∧
        (∀ q, (tails' q).last = (cyl.red (redIdx' q)).first) ∧
        (∀ q, (∃ q₀, redIdx' q = (fw i).tailRed q₀) ∨
          ∃ (j : Fin k) (_ : i.1 < j.1) (r : Fin (xs j)), redIdx' q = (fw j).railRed r) ∧
        (∀ q₁ q₂, q₁ ≠ q₂ → Disjoint {v | v ∈ (tails' q₁).verts} {v | v ∈ (tails' q₂).verts}) ∧
        (∀ q v, v ∈ (tails' q).verts →
          (∃ q₀, v ∈ ((fw i).tails q₀).verts) ∨
          (∃ (j : Fin k) (_ : i.1 < j.1) (r : Fin (xs j)), v ∈ ((fw j).rails r).verts)) ∧
        (∀ q e, e ∈ (tails' q).edges →
          (∃ q₀, e ∈ ((fw i).tails q₀).edges) ∨
          (∃ (j : Fin k) (_ : i.1 < j.1) (r : Fin (xs j)), e ∈ ((fw j).rails r).edges)) ∧
        (∀ q v, v ∈ (tails' q).verts → v ∈ S.sites → v = (tails' q).last) ∧
        ((Finset.univ.filter fun lr : (Σ j : {j : Fin k // i.1 < j.1}, Fin (xs j.1)) =>
          ∃ q : Fin k, ¬ Disjoint {v | v ∈ (tails' q).verts} {v | v ∈ ((fw lr.1.1).rails lr.2).verts}).card ≤ k) := by
    intro i
    let LaterIdx := Σ j : {j : Fin k // i.1 < j.1}, Fin (xs j.1)
    let eL := Fintype.equivFin LaterIdx
    let L := Fintype.card LaterIdx
    let laterRails : Fin L → Path := fun idx => (fw (eL.symm idx).1.1).rails (eL.symm idx).2
    let oldTargets : Set ℕ := Set.range fun q : Fin k => (cyl.red ((fw i).tailRed q)).first
    let allTargets : Set ℕ := oldTargets ∪ Set.range fun idx : Fin L => (laterRails idx).last
    have hallTargets_red : ∀ w ∈ allTargets, ∃ r : Fin (t / 2), w = (cyl.red r).first := by
      rintro w (⟨q, rfl⟩ | ⟨idx, rfl⟩)
      · exact ⟨(fw i).tailRed q, rfl⟩
      · exact ⟨(fw (eL.symm idx).1.1).railRed (eL.symm idx).2, ((fw (eL.symm idx).1.1).hrail_ends _).2⟩
    have hrails_disj : ∀ r₁ r₂ : Fin L, r₁ ≠ r₂ →
        Disjoint {v | v ∈ (laterRails r₁).verts} {v | v ∈ (laterRails r₂).verts} := by
      intro a b hne
      have hne' : eL.symm a ≠ eL.symm b := fun h => hne (eL.symm.injective h)
      dsimp only [laterRails]
      rcases ha : eL.symm a with ⟨⟨j₁, hj₁⟩, r₁⟩
      rcases hb : eL.symm b with ⟨⟨j₂, hj₂⟩, r₂⟩
      rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
      · exact hrail_off_later_rail j₁ j₂ hlt r₁ r₂
      · have hj_eq : j₁ = j₂ := Fin.ext heq
        subst hj_eq
        have hr_ne : r₁ ≠ r₂ := fun h => hne' (by rw [ha, hb, h])
        exact (fw j₁).hrail_disj r₁ r₂ hr_ne
      · exact (hrail_off_later_rail j₂ j₁ hgt r₂ r₁).symm
    obtain ⟨tails', ht'_H, ht'_f, ht'_l, ht'_d, ht'_targets, _, ht'_card⟩ :=
      fan_reroute_rails_bound (G := S.graph) (k := k) (L := L)
        (starts := fun q => ((fw i).tails q).first)
        (oldTargets := oldTargets)
        (tails := (fw i).tails)
        (laterRails := laterRails)
        (fw i).htail_path (fun _ => rfl)
        (fun q => ⟨q, ((fw i).htail_end q).symm⟩)
        (fw i).htail_disj
        (fun idx => (fw (eL.symm idx).1.1).hrail_path (eL.symm idx).2)
        hrails_disj
        (fun idx w hw hwm => by
          obtain ⟨r, rfl⟩ := hallTargets_red w hw
          rcases hrail_site_eq (eL.symm idx).1.1 (eL.symm idx).2 _ hwm (hred_site r) with hbad | hok
          · exact (hred_ne_blue r _ hbad).elim
          · exact hok.trans ((fw (eL.symm idx).1.1).hrail_ends _).2.symm)
        (fun q w hw hwm => by
          obtain ⟨r, rfl⟩ := hallTargets_red w hw
          exact (fw i).htail_sites q _ hwm (hred_site r))
    have ht'_p : ∀ q, (tails' q).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
      intro q
      have hp := ht'_H q
      refine ⟨hp.1, hp.2.1, hp.2.2.1, fun v hv => ?_, fun e => ?_⟩
      · rcases hp.2.2.2.1 v hv with ⟨q₀, hq₀⟩ | ⟨idx, hidx⟩
        · exact ((fw i).htail_path q₀).2.2.2.1 v hq₀
        · exact ((fw (eL.symm idx).1.1).hrail_path _).2.2.2.1 v hidx
      · obtain ⟨hm, _, hJ⟩ := hp.2.2.2.2 e
        exact ⟨hm, hm, hJ⟩
    have hex_red : ∀ q : Fin k, ∃ r : Fin (t / 2), (tails' q).last = (cyl.red r).first ∧
        ((∃ q₀, r = (fw i).tailRed q₀) ∨
         ∃ (j : Fin k) (_ : i.1 < j.1) (s : Fin (xs j)), r = (fw j).railRed s) := by
      intro q
      rcases ht'_l q with ⟨q₀, heq⟩ | ⟨idx, heq⟩
      · exact ⟨(fw i).tailRed q₀, heq.symm, Or.inl ⟨q₀, rfl⟩⟩
      · exact ⟨(fw (eL.symm idx).1.1).railRed (eL.symm idx).2,
          heq.symm.trans ((fw (eL.symm idx).1.1).hrail_ends _).2,
          Or.inr ⟨(eL.symm idx).1.1, (eL.symm idx).1.2, (eL.symm idx).2, rfl⟩⟩
    choose redIdx' hred'_eq hred'_src using hex_red
    -- No blue end of any later path can lie on `tails' q` (degree-1 argument).
    have ht'_no_blue : ∀ (q : Fin k) (idx : Fin L),
        (laterRails idx).first ∉ (tails' q).verts := by
      intro q idx hmem
      have hb_site : (laterRails idx).first ∈ S.sites := by
        rw [((fw (eL.symm idx).1.1).hrail_ends _).1]; exact hblue_site _
      have hb_not_old : ∀ q₀ : Fin k, (laterRails idx).first ∉ ((fw i).tails q₀).verts := by
        intro q₀ hm0
        have heq := (fw i).htail_sites q₀ _ hm0 hb_site
        rw [((fw (eL.symm idx).1.1).hrail_ends _).1, (fw i).htail_end q₀] at heq
        exact hred_ne_blue _ _ heq.symm
      have hb_ne_first : (laterRails idx).first ≠ (tails' q).first := by
        rw [ht'_f q]
        intro heq
        have hpos0 : 0 < ((fw i).tails q).verts.length := List.length_pos_iff.mpr ((fw i).htail_path q).1
        exact hb_not_old q (heq ▸ (path_first_eq hpos0 ▸ List.getElem_mem _))
      have hb_ne_last : (laterRails idx).first ≠ (tails' q).last := by
        rw [((fw (eL.symm idx).1.1).hrail_ends _).1, hred'_eq q]
        exact (hred_ne_blue _ _).symm
      obtain ⟨pos, hpos_v, hpos_eq⟩ := List.mem_iff_getElem.mp hmem
      have hpos_t : 0 < (tails' q).verts.length := List.length_pos_iff.mpr (ht'_p q).1
      have hpos_gt0 : 0 < pos := by
        by_contra h0; have : pos = 0 := by omega
        subst this; exact hb_ne_first (hpos_eq.symm.trans (path_first_eq hpos_t).symm)
      have hpos_lt : pos + 1 < (tails' q).verts.length := by
        by_contra hge; have : pos = (tails' q).verts.length - 1 := by omega
        subst this; exact hb_ne_last (hpos_eq.symm.trans (path_last_eq hpos_t).symm)
      have hEL_t := (ht'_p q).2.2.1
      have h_nbr : ∀ (p : ℕ) (hp_e : p < (tails' q).edges.length) (u : ℕ),
          Joins (S.graph.edge ⟨(tails' q).edges[p]'hp_e, ((ht'_p q).2.2.2.2 ⟨p, hp_e⟩).1⟩)
            (laterRails idx).first u →
          ∃ h1 : 1 < (laterRails idx).verts.length, u = (laterRails idx).verts[1]'h1 := by
        intro p hp_e u hJ
        have he_mem := ((ht'_H q).2.2.2.2 ⟨p, hp_e⟩).2.1
        rcases he_mem with ⟨q₀, hq₀⟩ | ⟨idx₂, hidx₂⟩
        · exfalso
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hq₀
          have hJ0 := ((fw i).htail_path q₀).2.2.2.2 ⟨j, hj⟩
          have he_eq : S.graph.edge ⟨(tails' q).edges[p]'hp_e, ((ht'_p q).2.2.2.2 ⟨p, hp_e⟩).1⟩ =
              S.graph.edge ⟨((fw i).tails q₀).edges[j]'hj, hJ0.1⟩ := by
            congr 1; exact Fin.ext hj_eq.symm
          rw [he_eq] at hJ
          have hEL0 := ((fw i).htail_path q₀).2.2.1
          rw [List.getD_eq_getElem _ _ (by omega : j < ((fw i).tails q₀).verts.length),
              List.getD_eq_getElem _ _ (by omega : j + 1 < ((fw i).tails q₀).verts.length)] at hJ0
          rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hJ0.2.2 with ⟨a, b⟩ | ⟨a, b⟩ <;>
            first | exact hb_not_old q₀ (h1 ▸ a ▸ List.getElem_mem _)
                  | exact hb_not_old q₀ (h2 ▸ b ▸ List.getElem_mem _)
        · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hidx₂
          have hJ2 := ((fw (eL.symm idx₂).1.1).hrail_path _).2.2.2.2 ⟨j, hj⟩
          have he_eq : S.graph.edge ⟨(tails' q).edges[p]'hp_e, ((ht'_p q).2.2.2.2 ⟨p, hp_e⟩).1⟩ =
              S.graph.edge ⟨(laterRails idx₂).edges[j]'hj, hJ2.1⟩ := by
            congr 1; exact Fin.ext hj_eq.symm
          rw [he_eq] at hJ
          have hEL2 : (laterRails idx₂).edges.length + 1 = (laterRails idx₂).verts.length :=
            ((fw (eL.symm idx₂).1.1).hrail_path (eL.symm idx₂).2).2.2.1
          rw [List.getD_eq_getElem _ _ (by omega : j < (laterRails idx₂).verts.length),
              List.getD_eq_getElem _ _ (by omega : j + 1 < (laterRails idx₂).verts.length)] at hJ2
          have hb_in2 : (laterRails idx).first ∈ (laterRails idx₂).verts := by
            rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hJ2.2.2 with ⟨a, b⟩ | ⟨a, b⟩ <;>
              first | exact h1 ▸ a ▸ List.getElem_mem _ | exact h2 ▸ b ▸ List.getElem_mem _
          have hidx_eq : idx₂ = idx := by
            by_contra hne
            have hpos_r : 0 < (laterRails idx).verts.length :=
              List.length_pos_iff.mpr ((fw (eL.symm idx).1.1).hrail_path _).1
            exact Set.disjoint_left.mp (hrails_disj idx idx₂ (Ne.symm hne))
              (path_first_eq hpos_r ▸ List.getElem_mem _) hb_in2
          subst idx₂
          have hpos_r : 0 < (laterRails idx).verts.length :=
            List.length_pos_iff.mpr ((fw (eL.symm idx).1.1).hrail_path _).1
          have hnd := ((fw (eL.symm idx).1.1).hrail_path (eL.symm idx).2).2.1
          have hfirst_eq : (laterRails idx).first = (laterRails idx).verts[0]'hpos_r :=
            path_first_eq hpos_r
          rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJ2.2.2 with ⟨a, b⟩ | ⟨a, b⟩
          · have hj0 : j = 0 := (List.Nodup.getElem_inj_iff hnd).mp (a.symm.trans (h1.trans hfirst_eq))
            subst hj0; exact ⟨by omega, h2.symm.trans b⟩
          · have hj1 : j + 1 = 0 := (List.Nodup.getElem_inj_iff hnd).mp (a.symm.trans (h1.trans hfirst_eq))
            omega
          · have hj1 : j + 1 = 0 := (List.Nodup.getElem_inj_iff hnd).mp (b.symm.trans (h2.trans hfirst_eq))
            omega
          · have hj0 : j = 0 := (List.Nodup.getElem_inj_iff hnd).mp (b.symm.trans (h2.trans hfirst_eq))
            subst hj0; exact ⟨by omega, h1.symm.trans a⟩
      have hJ1 := ((ht'_p q).2.2.2.2 ⟨pos - 1, by omega⟩).2.2
      rw [List.getD_eq_getElem _ _ (by omega : pos - 1 < (tails' q).verts.length),
          List.getD_eq_getElem _ _ (by omega : pos - 1 + 1 < (tails' q).verts.length)] at hJ1
      have hpos_eq' : (tails' q).verts[pos - 1 + 1]'(by omega) = (laterRails idx).first := by
        convert hpos_eq using 2; omega
      rw [hpos_eq'] at hJ1
      have hJ2 := ((ht'_p q).2.2.2.2 ⟨pos, by omega⟩).2.2
      rw [List.getD_eq_getElem _ _ hpos_v, List.getD_eq_getElem _ _ hpos_lt, hpos_eq] at hJ2
      obtain ⟨_, hu1⟩ := h_nbr (pos - 1) (by omega) _ hJ1.symm
      obtain ⟨_, hu2⟩ := h_nbr pos (by omega) _ hJ2
      have hne_u : (tails' q).verts[pos - 1]'(by omega) ≠ (tails' q).verts[pos + 1]'hpos_lt := fun h => by
        have := (List.Nodup.getElem_inj_iff (ht'_p q).2.1).mp h; omega
      exact hne_u (hu1.trans hu2.symm)
    refine ⟨tails', redIdx', ht'_p, ht'_f, hred'_eq, hred'_src, ht'_d, ?_, ?_, ?_, ?_⟩
    · intro q v hv
      rcases (ht'_H q).2.2.2.1 v hv with ⟨q₀, hq₀⟩ | ⟨idx, hidx⟩
      · exact Or.inl ⟨q₀, hq₀⟩
      · exact Or.inr ⟨(eL.symm idx).1.1, (eL.symm idx).1.2, (eL.symm idx).2, hidx⟩
    · intro q e he
      obtain ⟨pos, hpos, rfl⟩ := List.mem_iff_getElem.mp he
      rcases ((ht'_H q).2.2.2.2 ⟨pos, hpos⟩).2.1 with ⟨q₀, hq₀⟩ | ⟨idx, hidx⟩
      · exact Or.inl ⟨q₀, hq₀⟩
      · exact Or.inr ⟨(eL.symm idx).1.1, (eL.symm idx).1.2, (eL.symm idx).2, hidx⟩
    · intro q v hv hvS
      rcases (ht'_H q).2.2.2.1 v hv with ⟨q₀, hq₀⟩ | ⟨idx, hidx⟩
      · have hvt : v ∈ allTargets := Or.inl ⟨q₀, (((fw i).htail_sites q₀ v hq₀ hvS).trans ((fw i).htail_end q₀)).symm⟩
        exact ht'_targets q v hvt hv
      · rcases hrail_site_eq (eL.symm idx).1.1 (eL.symm idx).2 v hidx hvS with hbad | hok
        · exfalso
          exact ht'_no_blue q idx ((((fw (eL.symm idx).1.1).hrail_ends _).1.trans hbad.symm) ▸ hv)
        · have hvt : v ∈ allTargets := Or.inr ⟨idx, (((fw (eL.symm idx).1.1).hrail_ends _).2.trans hok.symm)⟩
          exact ht'_targets q v hvt hv
    · -- Transfer cardinality bound across `eL : LaterIdx ≃ Fin L`.
      have hcard_eq :
          (Finset.univ.filter fun lr : LaterIdx =>
            ∃ q : Fin k, ¬ Disjoint {v | v ∈ (tails' q).verts} {v | v ∈ ((fw lr.1.1).rails lr.2).verts}).card =
          (Finset.univ.filter fun idx : Fin L =>
            ∃ q : Fin k, ∃ v ∈ (tails' q).verts, v ∈ (laterRails idx).verts).card := by
        refine Finset.card_bij (fun lr _ => eL lr) (fun lr hlr => ?_)
          (fun a _ b _ h => eL.injective h) (fun idx hidx => ⟨eL.symm idx, ?_, eL.apply_symm_apply idx⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.not_disjoint_iff,
            Set.mem_ofPred_eq] at hlr ⊢
          have hsym : eL.symm (eL lr) = lr := eL.symm_apply_apply lr
          dsimp only [laterRails]
          rw [hsym]
          exact hlr
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.not_disjoint_iff,
            Set.mem_ofPred_eq] at hidx ⊢
          exact hidx
      exact hcard_eq.le.trans ht'_card
  choose tails' redIdx' ht'_p ht'_f ht'_l ht'_src ht'_d ht'_v ht'_e ht'_sites ht'_card using hreroute
  -- Step 2: Society vertex labels and backwards status selection.
  let siteLabel (v : ℕ) : ℕ :=
    if h : ∃ i : Fin k, (fw i).onDiscarded v then
      Nat.find (show ∃ n : ℕ, ∃ hn : n < k, (fw ⟨n, hn⟩).onDiscarded v from
        let ⟨i, hi⟩ := h; ⟨i.1, i.2, hi⟩)
    else k
  have hsiteLabel_blue : ∀ i : Fin k, siteLabel (cyl.blue (fw i).blueIdx).first = i.1 := by
    intro i
    have hex : ∃ n : ℕ, ∃ hn : n < k, (fw ⟨n, hn⟩).onDiscarded (cyl.blue (fw i).blueIdx).first :=
      ⟨i.1, i.2, (fw i).hblue_disc⟩
    have hcond : ∃ j : Fin k, (fw j).onDiscarded (cyl.blue (fw i).blueIdx).first :=
      ⟨i, (fw i).hblue_disc⟩
    simp only [siteLabel, hcond, ↓reduceDIte]
    apply le_antisymm
    · exact Nat.find_min' hex ⟨i.2, (fw i).hblue_disc⟩
    · by_contra hlt
      have hspec := Nat.find_spec hex
      exact hcont_blue ⟨Nat.find hex, hspec.1⟩ i (by dsimp only; omega) hspec.2
  have hsiteLabel_gt : ∀ (i q : Fin k), i.1 < siteLabel (cyl.red (redIdx' i q)).first := by
    intro i q
    have hnot : ∀ j : Fin k, j.1 ≤ i.1 → ¬ (fw j).onDiscarded (cyl.red (redIdx' i q)).first := by
      intro j hle
      rcases ht'_src i q with ⟨q₀, hq₀⟩ | ⟨j₂, hj₂, r, hr⟩
      · rw [hq₀]
        by_cases heq : j = i
        · subst heq; exact (fw j).htail_cont q₀
        · exact hcont_tail j i (by omega) q₀
      · rw [hr]
        exact hcont_railRed j j₂ (by omega) r
    unfold siteLabel
    split_ifs with h
    · by_contra hle
      have hspec := Nat.find_spec (show ∃ n : ℕ, ∃ hn : n < k,
        (fw ⟨n, hn⟩).onDiscarded (cyl.red (redIdx' i q)).first from
        let ⟨j, hj⟩ := h; ⟨j.1, j.2, hj⟩)
      exact hnot ⟨Nat.find _, hspec.1⟩ (by dsimp only; omega) hspec.2
    · exact i.2
  obtain ⟨sel, b, chosen, hchosen_inj, hchosen_b, hchosen_opp⟩ :=
    backwards_status_selection hB (fun i q => siteLabel (cyl.red (redIdx' i q)).first) hsiteLabel_gt
  have hex_tidx : ∀ j : Fin B, ∃ t_idx : Fin B → Fin k,
      Function.Injective t_idx ∧
      ∀ s : Fin B, sel (siteLabel (cyl.red (redIdx' (chosen j) (t_idx s))).first) = !b := by
    intro j
    let S_opp := Finset.univ.filter fun q : Fin k =>
      sel (siteLabel (cyl.red (redIdx' (chosen j) q)).first) = !b
    have hcard : B ≤ S_opp.card := hchosen_opp j
    let L := S_opp.toList
    have hL_len : B ≤ L.length := by rwa [Finset.length_toList]
    have hL_nd : L.Nodup := Finset.nodup_toList S_opp
    refine ⟨fun s => L[s.1]'(by omega), fun s₁ s₂ heq =>
      Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp heq), fun s => ?_⟩
    have hm : L[s.1]'(by omega) ∈ S_opp := Finset.mem_toList.mp (List.getElem_mem _)
    exact (Finset.mem_filter.mp hm).2
  choose t_idx ht_idx_inj ht_idx_opp using hex_tidx
  -- Step 3: Menger `B`-path extraction + properness truncation.
  let redSet : Finset ℕ := Finset.univ.biUnion fun j : Fin B =>
    Finset.univ.image fun s : Fin B => (cyl.red (redIdx' (chosen j) (t_idx j s))).first
  have hredSet_prop : ∀ v ∈ redSet, ∃ r : Fin (t / 2), v = (cyl.red r).first ∧
      sel (siteLabel v) = !b ∧
      ⟨r.1, by omega⟩ ∈ (Finset.univ.biUnion fun i : Fin k => (fw i).usedRays) := by
    intro v hv
    obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hvj
    refine ⟨redIdx' (chosen j) (t_idx j s), rfl, ht_idx_opp j s, ?_⟩
    rcases ht'_src (chosen j) (t_idx j s) with ⟨q₀, hq₀⟩ | ⟨j₂, _, r, hr⟩
    · exact Finset.mem_biUnion.mpr ⟨chosen j, Finset.mem_univ _, hq₀ ▸ (fw (chosen j)).hused_tail q₀⟩
    · exact Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, hr ▸ (fw j₂).hused_rail_r r⟩
  have htails_off_A : ∀ (j s : Fin B) (v : ℕ),
      v ∈ (tails' (chosen j) (t_idx j s)).verts → v ∉ (fw (chosen j)).srcSet := by
    intro j s v hv hvs
    rcases ht'_v (chosen j) (t_idx j s) v hv with ⟨q₀, hq₀⟩ | ⟨j₂, hj₂, r, hr⟩
    · exact (fw (chosen j)).htail_off_src q₀ v hq₀ hvs
    · exact Set.disjoint_left.mp (hrail_off_earlier_src (chosen j) j₂ hj₂ r) hr hvs
  obtain ⟨Q_raw, hQraw_p, hQraw_f, hQraw_l, hQraw_d⟩ :=
    fan_menger_paths_edges hS.1
      (A := fun j : Fin B => (fw (chosen j)).srcSet)
      (AE := fun j : Fin B => (fw (chosen j)).srcEdges)
      (blue := fun j : Fin B => (cyl.blue (fw (chosen j)).blueIdx).first)
      (fun j => (fw (chosen j)).hsrc_sub)
      (fun j => (fw (chosen j)).hsrc_conn)
      (fun j₁ j₂ hne => hsrc_disj _ _ (fun h => hne (hchosen_inj h)))
      (fun j => (fw (chosen j)).hblue_mem)
      (tails := fun j s => tails' (chosen j) (t_idx j s))
      (attach := fun j s => (fw (chosen j)).attach (t_idx j s))
      (redSet := redSet)
      (fun j s => ht'_p (chosen j) (t_idx j s))
      (fun j s₁ s₂ hne => ht'_d (chosen j) _ _ (fun h => hne (ht_idx_inj j h)))
      htails_off_A
      (fun j s => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨s, Finset.mem_univ _, (ht'_l (chosen j) (t_idx j s)).symm⟩⟩)
      (fun j s => by
        obtain ⟨h, a, ha, hJ⟩ := (fw (chosen j)).hattach (t_idx j s)
        exact ⟨h, a, ha, (ht'_f (chosen j) (t_idx j s)).symm ▸ hJ⟩)
  have htrunc : ∀ j : Fin B, ∃ Q : Path,
      Q.IsPathIn S.graph
        {v | (∃ j' : Fin B, v ∈ (fw (chosen j')).srcSet) ∨
             (∃ j' s : Fin B, v ∈ (tails' (chosen j') (t_idx j' s)).verts)}
        {e | ∃ _h : e < S.graph.m,
          (∃ j' : Fin B, e ∈ (fw (chosen j')).srcEdges) ∨
          (∃ j' s : Fin B, e ∈ (tails' (chosen j') (t_idx j' s)).edges) ∨
          (∃ j' s : Fin B, e = (fw (chosen j')).attach (t_idx j' s))} ∧
      Q.first = (cyl.blue (fw (chosen j)).blueIdx).first ∧
      Q.last ∈ redSet ∧
      (∀ v ∈ Q.verts, v ∈ (Q_raw j).verts) ∧
      (∀ v ∈ Q.inner, v ∉ redSet) := by
    intro j
    have hbf : (Q_raw j).first ∉ redSet := fun hmem => by
      obtain ⟨r, hr, _, _⟩ := hredSet_prop _ hmem
      exact hred_ne_blue r _ (hr.symm.trans (hQraw_f j))
    obtain ⟨Q, hQp, hQf, hQl, hQv, _, hQinn⟩ :=
      path_truncate_at_finset (hQraw_p j) redSet hbf (hQraw_l j)
    exact ⟨Q, hQp, hQf.trans (hQraw_f j), hQl, hQv, hQinn⟩
  choose Q₁ hQ₁_p hQ₁_f hQ₁_l hQ₁_sub hQ₁_inn_red using htrunc
  have hQ₁_disj : ∀ j₁ j₂ : Fin B, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (Q₁ j₁).verts} {v | v ∈ (Q₁ j₂).verts} := fun j₁ j₂ hne =>
    Set.disjoint_left.mpr fun v hv1 hv2 =>
      Set.disjoint_left.mp (hQraw_d j₁ j₂ hne) (hQ₁_sub j₁ v hv1) (hQ₁_sub j₂ v hv2)
  have hQ₁_proper : ∀ j : Fin B, ∀ v ∈ (Q₁ j).inner, v ∉ S.sites := by
    intro j v hv hvS
    have hvm : v ∈ (Q₁ j).verts := (List.tail_sublist _).subset ((List.dropLast_sublist _).subset hv)
    rcases (hQ₁_p j).2.2.2.1 v hvm with ⟨j', hj'⟩ | ⟨j', s', hjs'⟩
    · have hv_eq := (fw (chosen j')).hsrc_sites v hj' hvS
      by_cases hjj' : j' = j
      · subst hjj'
        have hpos : 0 < (Q₁ j').verts.length := List.length_pos_iff.mpr (hQ₁_p j').1
        have hv_td : v ∈ (Q₁ j').verts.tail.dropLast := hv
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hv_td
        have hidx_lt : idx + 1 < (Q₁ j').verts.length := by
          rw [List.length_dropLast, List.length_tail] at hidx; omega
        have hdl : (Q₁ j').verts.tail.dropLast[idx]'hidx = (Q₁ j').verts[idx + 1]'hidx_lt := by
          rw [List.getElem_dropLast, List.getElem_tail]
        have heq0 : (Q₁ j').verts[idx + 1]'hidx_lt = (Q₁ j').verts[0]'hpos := by
          rw [← hdl, hget, hv_eq, ← hQ₁_f j', path_first_eq hpos]
        have := (List.Nodup.getElem_inj_iff (hQ₁_p j').2.1).mp heq0
        omega
      · have hpos : 0 < (Q₁ j').verts.length := List.length_pos_iff.mpr (hQ₁_p j').1
        have hmem_j' : v ∈ (Q₁ j').verts := by
          rw [hv_eq, ← hQ₁_f j', path_first_eq hpos]; exact List.getElem_mem _
        exact Set.disjoint_left.mp (hQ₁_disj j j' (Ne.symm hjj')) hvm hmem_j'
    · have hv_last := ht'_sites (chosen j') (t_idx j' s') v hjs' hvS
      have hv_red : v ∈ redSet := by
        rw [hv_last, ht'_l (chosen j') (t_idx j' s')]
        exact Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _,
          Finset.mem_image.mpr ⟨s', Finset.mem_univ _, rfl⟩⟩
      exact hQ₁_inn_red j v hv hv_red
  -- Step 4: Count touched paths (`≤ k^2`) and greedily pick `B` distinct crossing paths.
  let RailIdx := Σ i : Fin k, Fin (xs i)
  let touchedBy (i : Fin k) : Finset RailIdx :=
    Finset.univ.filter fun ir : RailIdx =>
      i.1 < ir.1.1 ∧ ∃ q : Fin k, ¬ Disjoint {v | v ∈ (tails' i q).verts} {v | v ∈ ((fw ir.1).rails ir.2).verts}
  have htouchedBy_card : ∀ i : Fin k, (touchedBy i).card ≤ k := by
    intro i
    have heq : (touchedBy i).card =
        (Finset.univ.filter fun lr : (Σ j : {j : Fin k // i.1 < j.1}, Fin (xs j.1)) =>
          ∃ q : Fin k, ¬ Disjoint {v | v ∈ (tails' i q).verts} {v | v ∈ ((fw lr.1.1).rails lr.2).verts}).card := by
      refine Finset.card_bij
        (fun ir hir => ⟨⟨ir.1, (Finset.mem_filter.mp hir).2.1⟩, ir.2⟩)
        (fun ir hir => by
          simp only [touchedBy, Finset.mem_filter, Finset.mem_univ, true_and] at hir ⊢; exact hir.2)
        (fun ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ h => by
          cases h; rfl)
        (fun ⟨⟨j, hj⟩, r⟩ hlr => ⟨⟨j, r⟩, by
          simp only [touchedBy, Finset.mem_filter, Finset.mem_univ, true_and] at hlr ⊢
          exact ⟨hj, hlr⟩, rfl⟩)
    rw [heq]; exact ht'_card i
  let touchedAll : Finset RailIdx := Finset.univ.biUnion touchedBy
  have htouchedAll_card : touchedAll.card ≤ k ^ 2 := by
    calc touchedAll.card ≤ ∑ i : Fin k, (touchedBy i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, k := Finset.sum_le_sum fun i _ => htouchedBy_card i
      _ = k ^ 2 := by simp [sq]
  -- Every untouched path `(i₀, r₀) ∉ touchedAll` is vertex-disjoint from EVERY `Q₁ j`!
  have huntouched_disj : ∀ (ir : RailIdx), ir ∉ touchedAll → ∀ j : Fin B,
      Disjoint {v | v ∈ (Q₁ j).verts} {v | v ∈ ((fw ir.1).rails ir.2).verts} := by
    intro ⟨i₀, r₀⟩ hnot j
    rw [Set.disjoint_left]
    intro v hvQ hvR
    rcases (hQ₁_p j).2.2.2.1 v hvQ with ⟨j', hj'⟩ | ⟨j', s', hjs'⟩
    · rcases lt_trichotomy i₀.1 (chosen j').1 with hlt | heq | hgt
      · exact Set.disjoint_left.mp (hrail_off_later_src i₀ (chosen j') hlt r₀) hvR hj'
      · have hEq : i₀ = chosen j' := Fin.ext heq
        subst hEq
        exact (fw (chosen j')).hsrc_off_rails r₀ v hvR hj'
      · exact Set.disjoint_left.mp (hrail_off_earlier_src (chosen j') i₀ hgt r₀) hvR hj'
    · by_cases hlt : (chosen j').1 < i₀.1
      · apply hnot
        refine Finset.mem_biUnion.mpr ⟨chosen j', Finset.mem_univ _, ?_⟩
        simp only [touchedBy, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlt, t_idx j' s', Set.not_disjoint_iff.mpr ⟨v, hjs', hvR⟩⟩
      · rcases ht'_v (chosen j') (t_idx j' s') v hjs' with ⟨q₀, hq₀⟩ | ⟨j₂, hj₂, r₂, hr₂⟩
        · by_cases heq : i₀ = chosen j'
          · subst heq
            exact Set.disjoint_left.mp ((fw (chosen j')).htail_off_rails r₀ q₀) hvR hq₀
          · exact Set.disjoint_left.mp (hrail_off_later_tail i₀ (chosen j') (by omega) r₀ q₀) hvR hq₀
        · exact Set.disjoint_left.mp (hrail_off_later_rail i₀ j₂ (by omega) r₀ r₂) hvR hr₂
  -- For each `j : Fin B`, extract the red index `q1Red j` of `(Q₁ j).last` and build `avail j`!
  have hQ₁_red_ex : ∀ j : Fin B, ∃ r : Fin (t / 2), (Q₁ j).last = (cyl.red r).first ∧
      sel (siteLabel (Q₁ j).last) = !b ∧
      ⟨r.1, by omega⟩ ∈ (Finset.univ.biUnion fun i : Fin k => (fw i).usedRays) :=
    fun j => hredSet_prop _ (hQ₁_l j)
  choose q1Red hq1Red_eq hq1Red_opp hq1Red_used using hQ₁_red_ex
  have hl_ne : ∀ j : Fin B, (chosen j).1 ≠ siteLabel (Q₁ j).last := by
    intro j heq
    have h1 : sel (chosen j).1 = b := hchosen_b j
    have h2 : sel (siteLabel (Q₁ j).last) = !b := hq1Red_opp j
    rw [← heq, h1] at h2
    cases b <;> simp at h2
  let minFan (j : Fin B) : Fin k :=
    if h : (chosen j).1 < siteLabel (Q₁ j).last then chosen j
    else ⟨siteLabel (Q₁ j).last, by have := hl_ne j; have := (chosen j).2; omega⟩
  let avail (j : Fin B) : Finset RailIdx :=
    (Finset.univ.filter fun r : Fin (xs (minFan j)) =>
      (if (chosen j).1 < siteLabel (Q₁ j).last then r.1 < xs (minFan j) / 2
       else xs (minFan j) / 2 ≤ r.1) ∧
      (⟨minFan j, r⟩ : RailIdx) ∉ touchedAll).image fun r => ⟨minFan j, r⟩
  have havail_card : ∀ j : Fin B, B ≤ (avail j).card := by
    intro j
    let i₀ := minFan j
    let halfSet : Finset (Fin (xs i₀)) := Finset.univ.filter fun r : Fin (xs i₀) =>
      if (chosen j).1 < siteLabel (Q₁ j).last then r.1 < xs i₀ / 2 else xs i₀ / 2 ≤ r.1
    have hhalf_card : xs i₀ / 2 ≤ halfSet.card := by
      have hx_even := (fw i₀).hx_even
      by_cases hlt : (chosen j).1 < siteLabel (Q₁ j).last
      · let f1 : ℕ → Fin (xs i₀) := fun n =>
          if hn : n < xs i₀ then ⟨n, hn⟩ else ⟨0, by have := hxs_ge i₀; omega⟩
        have hsub : (Finset.range (xs i₀ / 2)).image f1 ⊆ halfSet := by
          intro r hr
          obtain ⟨n, hnr, rfl⟩ := Finset.mem_image.mp hr
          have hn_lt : n < xs i₀ / 2 := Finset.mem_range.mp hnr
          have hn_x : n < xs i₀ := by omega
          simp only [f1, hn_x, ↓reduceDIte, halfSet, Finset.mem_filter, Finset.mem_univ, true_and,
            hlt, ↓reduceIte, hn_lt]
        have hci : ((Finset.range (xs i₀ / 2)).image f1).card = xs i₀ / 2 := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro a ha b hb heq
          have ha' : a < xs i₀ := by have := Finset.mem_range.mp ha; omega
          have hb' : b < xs i₀ := by have := Finset.mem_range.mp hb; omega
          simp only [f1, ha', hb', ↓reduceDIte] at heq
          exact congrArg Fin.val heq
        exact hci ▸ Finset.card_le_card hsub
      · let f2 : ℕ → Fin (xs i₀) := fun n =>
          if hn : xs i₀ / 2 + n < xs i₀ then ⟨xs i₀ / 2 + n, hn⟩
          else ⟨0, by have := hxs_ge i₀; omega⟩
        have hsub : (Finset.range (xs i₀ / 2)).image f2 ⊆ halfSet := by
          intro r hr
          obtain ⟨n, hnr, rfl⟩ := Finset.mem_image.mp hr
          have hn_lt : n < xs i₀ / 2 := Finset.mem_range.mp hnr
          have hn_x : xs i₀ / 2 + n < xs i₀ := by omega
          simp only [f2, hn_x, ↓reduceDIte, halfSet, Finset.mem_filter, Finset.mem_univ, true_and,
            hlt, ↓reduceIte]
          omega
        have hci : ((Finset.range (xs i₀ / 2)).image f2).card = xs i₀ / 2 := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro a ha b hb heq
          have ha' : xs i₀ / 2 + a < xs i₀ := by have := Finset.mem_range.mp ha; omega
          have hb' : xs i₀ / 2 + b < xs i₀ := by have := Finset.mem_range.mp hb; omega
          simp only [f2, ha', hb', ↓reduceDIte] at heq
          have := congrArg Fin.val heq; dsimp only at this; omega
        exact hci ▸ Finset.card_le_card hsub
    have hcard_img : (avail j).card = (halfSet.filter fun r => (⟨i₀, r⟩ : RailIdx) ∉ touchedAll).card := by
      dsimp only [avail]
      rw [Finset.card_image_of_injOn]
      · congr 1; ext r; simp [halfSet, i₀]
      · intro a _ b _ h; cases h; rfl
    rw [hcard_img]
    have hbad_le : (halfSet.filter fun r => (⟨i₀, r⟩ : RailIdx) ∈ touchedAll).card ≤ touchedAll.card := by
      have hinj : Function.Injective (fun r : Fin (xs i₀) => (⟨i₀, r⟩ : RailIdx)) := fun a b h => by cases h; rfl
      calc (halfSet.filter fun r => (⟨i₀, r⟩ : RailIdx) ∈ touchedAll).card
          = ((halfSet.filter fun r => (⟨i₀, r⟩ : RailIdx) ∈ touchedAll).image (fun r => (⟨i₀, r⟩ : RailIdx))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ touchedAll.card := Finset.card_le_card fun x hx => by
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp hr).2
    have hpart := Finset.card_filter_add_card_filter_not (s := halfSet)
      (p := fun r => (⟨i₀, r⟩ : RailIdx) ∈ touchedAll)
    have hge_i₀ := hxs_ge i₀
    dsimp only [k] at htouchedAll_card
    omega
  obtain ⟨pick, hpick_inj, hpick_mem⟩ := choose_distinct_from_finsets avail havail_card
  let Q₂ : Fin B → Path := fun j => (fw (pick j).1).rails (pick j).2
  -- Verify crossing, pairwise disjointness, and coterminality via `lemma_10_3_part3`!
  have hpick_spec : ∀ j : Fin B,
      (pick j).1 = minFan j ∧
      (if (chosen j).1 < siteLabel (Q₁ j).last then (pick j).2.1 < xs (minFan j) / 2
       else xs (minFan j) / 2 ≤ (pick j).2.1) ∧
      pick j ∉ touchedAll := by
    intro j
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp (hpick_mem j)
    have hrf := (Finset.mem_filter.mp hr).2
    rw [← heq]
    exact ⟨rfl, hrf.1, hrf.2⟩
  have hcross : ∀ j : Fin B, Crosses S.sites (Q₁ j).first (Q₁ j).last (Q₂ j).first (Q₂ j).last := by
    intro j
    obtain ⟨hpi, hhalf, _⟩ := hpick_spec j
    dsimp only [Q₂]
    rw [hQ₁_f j, hq1Red_eq j]
    by_cases hlt : (chosen j).1 < siteLabel (Q₁ j).last
    · have hi₀ : (pick j).1 = chosen j := by rw [hpi]; simp [minFan, hlt]
      have hr_lt : (pick j).2.1 < xs (pick j).1 / 2 := by
        simpa [hlt, hpi] using hhalf
      have hnot_disc : ¬ (fw (pick j).1).onDiscarded (cyl.red (q1Red j)).first := by
        rw [hi₀, ← hq1Red_eq j]
        intro hdisc
        have hex : ∃ i : Fin k, (fw i).onDiscarded (Q₁ j).last := ⟨chosen j, hdisc⟩
        have hle : siteLabel (Q₁ j).last ≤ (chosen j).1 := by
          simp only [siteLabel, hex, ↓reduceDIte]
          exact Nat.find_min' _ ⟨(chosen j).2, hdisc⟩
        omega
      have hblue_eq : (fw (chosen j)).blueIdx = (fw (pick j).1).blueIdx := by rw [hi₀]
      rw [hblue_eq]
      exact (fw (pick j).1).hcross_disc_blue (q1Red j) hnot_disc (pick j).2 hr_lt
    · have hgt : siteLabel (Q₁ j).last < (chosen j).1 := by have := hl_ne j; omega
      have hlt_k : siteLabel (Q₁ j).last < k := by have := (chosen j).2; omega
      have hi₀_val : (pick j).1.1 = siteLabel (Q₁ j).last := by rw [hpi]; simp [minFan, hlt]
      have hr_ge : xs (pick j).1 / 2 ≤ (pick j).2.1 := by
        simpa [hlt, hpi] using hhalf
      have hdisc_red : (fw (pick j).1).onDiscarded (cyl.red (q1Red j)).first := by
        rw [← hq1Red_eq j]
        have hex : ∃ i : Fin k, (fw i).onDiscarded (Q₁ j).last := by
          by_contra hno
          have : siteLabel (Q₁ j).last = k := by simp [siteLabel, hno]
          omega
        have hspec := Nat.find_spec (show ∃ n : ℕ, ∃ hn : n < k,
          (fw ⟨n, hn⟩).onDiscarded (Q₁ j).last from let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩)
        have hidx_eq : (⟨Nat.find _, hspec.1⟩ : Fin k) = (pick j).1 := by
          apply Fin.ext; dsimp only; rw [hi₀_val]; simp [siteLabel, hex]
        exact hidx_eq ▸ hspec.2
      have hnot_blue : ¬ (fw (pick j).1).onDiscarded (cyl.blue (fw (chosen j)).blueIdx).first :=
        hcont_blue (pick j).1 (chosen j) (by omega)
      have hne_rail : ∀ r : Fin (xs (pick j).1), (fw (chosen j)).blueIdx ≠ (fw (pick j).1).railBlue r :=
        hcont_blue_ne_rail (pick j).1 (chosen j) (by omega)
      exact (fw (pick j).1).hcross_cont_blue (fw (chosen j)).blueIdx (q1Red j)
        hnot_blue hne_rail hdisc_red (pick j).2 hr_ge
  -- Disjointness among all `2B` paths `Q₁, Q₂`:
  have hQ₂_disj : ∀ j₁ j₂ : Fin B, j₁ ≠ j₂ →
      Disjoint {v | v ∈ (Q₂ j₁).verts} {v | v ∈ (Q₂ j₂).verts} := by
    intro j₁ j₂ hne
    have hne' : pick j₁ ≠ pick j₂ := fun h => hne (hpick_inj h)
    dsimp only [Q₂]
    rcases lt_trichotomy (pick j₁).1.1 (pick j₂).1.1 with hlt | heq | hgt
    · exact hrail_off_later_rail _ _ hlt _ _
    · have hi : (pick j₁).1 = (pick j₂).1 := Fin.ext heq
      rcases h1 : pick j₁ with ⟨i₁, r₁⟩
      rcases h2 : pick j₂ with ⟨i₂, r₂⟩
      simp only [h1, h2] at hi hne' ⊢
      subst hi
      exact (fw i₁).hrail_disj r₁ r₂ (fun h => hne' (by rw [h]))
    · exact (hrail_off_later_rail _ _ hgt _ _).symm
  have hQ₁_Q₂_disj : ∀ j₁ j₂ : Fin B,
      Disjoint {v | v ∈ (Q₁ j₁).verts} {v | v ∈ (Q₂ j₂).verts} := fun j₁ j₂ =>
    huntouched_disj (pick j₂) (hpick_spec j₂).2.2 j₁
  -- Build the `4B`-element radial path selection `sel_r : Fin (4 * B) → Fin t` and verify
  -- injectivity.
  let sel_r : Fin (4 * B) → Fin t := fun idx =>
    let j : Fin B := ⟨idx.1 / 4, by omega⟩
    match idx.1 % 4 with
    | 0 => ⟨t / 2 + ((fw (chosen j)).blueIdx).1, by omega⟩
    | 1 => ⟨(q1Red j).1, by omega⟩
    | 2 => ⟨t / 2 + ((fw (pick j).1).railBlue (pick j).2).1, by omega⟩
    | _ => ⟨((fw (pick j).1).railRed (pick j).2).1, by omega⟩
  have hsel_red : ∀ (r : Fin (t / 2)), cyl.allRadials ⟨r.1, by omega⟩ = cyl.red r := fun r => by
    unfold BankedCylinder.allRadials; simp only [r.2, ↓reduceDIte]
  have hsel_blue : ∀ (b : Fin (t / 2)), cyl.allRadials ⟨t / 2 + b.1, by omega⟩ = cyl.blue b := fun b => by
    unfold BankedCylinder.allRadials
    have hnot : ¬ t / 2 + b.1 < t / 2 := by omega
    simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hQ₁_pathG : ∀ j : Fin B, (Q₁ j).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
    intro j
    have hp := hQ₁_p j
    refine ⟨hp.1, hp.2.1, hp.2.2.1, fun v hv => ?_, fun e => ?_⟩
    · rcases hp.2.2.2.1 v hv with ⟨j', hj'⟩ | ⟨j', s', hjs'⟩
      · exact (fw (chosen j')).hsrc_sub v hj'
      · exact (ht'_p (chosen j') (t_idx j' s')).2.2.2.1 v hjs'
    · exact ⟨(hp.2.2.2.2 e).1, (hp.2.2.2.2 e).1, (hp.2.2.2.2 e).2.2⟩
  have hmem_first : ∀ {P : Path}, P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      P.first ∈ P.verts := fun hP => by
    rw [path_first_eq (List.length_pos_iff.mpr hP.1)]; exact List.getElem_mem _
  have hmem_last : ∀ {P : Path}, P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      P.last ∈ P.verts := fun hP => by
    rw [path_last_eq (List.length_pos_iff.mpr hP.1)]; exact List.getElem_mem _
  have hsel_r_first : ∀ idx : Fin (4 * B),
      let j : Fin B := ⟨idx.1 / 4, by omega⟩
      (idx.1 % 4 = 0 → (cyl.allRadials (sel_r idx)).first = (Q₁ j).first) ∧
      (idx.1 % 4 = 1 → (cyl.allRadials (sel_r idx)).first = (Q₁ j).last) ∧
      (idx.1 % 4 = 2 → (cyl.allRadials (sel_r idx)).first = (Q₂ j).first) ∧
      (idx.1 % 4 = 3 → (cyl.allRadials (sel_r idx)).first = (Q₂ j).last) := by
    intro idx
    dsimp only [sel_r]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h]; simp only [hsel_blue]; exact (hQ₁_f _).symm
    · rw [h]; simp only [hsel_red]; exact (hq1Red_eq _).symm
    · rw [h]; simp only [hsel_blue]; exact ((fw _).hrail_ends _).1.symm
    · rw [h]; simp only [hsel_red]; exact ((fw _).hrail_ends _).2.symm
  have hsel_r_inj : Function.Injective sel_r := by
    intro a b heq
    by_contra hne
    have hfirst : (cyl.allRadials (sel_r a)).first = (cyl.allRadials (sel_r b)).first :=
      congrArg (fun idx => (cyl.allRadials idx).first) heq
    let ja : Fin B := ⟨a.1 / 4, by omega⟩
    let jb : Fin B := ⟨b.1 / 4, by omega⟩
    have hma := hsel_r_first a
    have hmb := hsel_r_first b
    -- Map each `idx : Fin (4 * B)` to its path (`Q₁ j` for `%4 ∈ {0,1}`, `Q₂ j` for `%4 ∈ {2,3}`).
    have hin_a : (a.1 % 4 < 2 → (cyl.allRadials (sel_r a)).first ∈ (Q₁ ja).verts) ∧
                 (2 ≤ a.1 % 4 → (cyl.allRadials (sel_r a)).first ∈ (Q₂ ja).verts) := by
      have : a.1 % 4 < 4 := Nat.mod_lt _ (by omega)
      interval_cases h : a.1 % 4
      · exact ⟨fun _ => hma.1 rfl ▸ hmem_first (hQ₁_pathG ja), fun h2 => by omega⟩
      · exact ⟨fun _ => hma.2.1 rfl ▸ hmem_last (hQ₁_pathG ja), fun h2 => by omega⟩
      · exact ⟨fun h2 => by omega, fun _ => hma.2.2.1 rfl ▸ hmem_first ((fw _).hrail_path _)⟩
      · exact ⟨fun h2 => by omega, fun _ => hma.2.2.2 rfl ▸ hmem_last ((fw _).hrail_path _)⟩
    have hin_b : (b.1 % 4 < 2 → (cyl.allRadials (sel_r b)).first ∈ (Q₁ jb).verts) ∧
                 (2 ≤ b.1 % 4 → (cyl.allRadials (sel_r b)).first ∈ (Q₂ jb).verts) := by
      have : b.1 % 4 < 4 := Nat.mod_lt _ (by omega)
      interval_cases h : b.1 % 4
      · exact ⟨fun _ => hmb.1 rfl ▸ hmem_first (hQ₁_pathG jb), fun h2 => by omega⟩
      · exact ⟨fun _ => hmb.2.1 rfl ▸ hmem_last (hQ₁_pathG jb), fun h2 => by omega⟩
      · exact ⟨fun h2 => by omega, fun _ => hmb.2.2.1 rfl ▸ hmem_first ((fw _).hrail_path _)⟩
      · exact ⟨fun h2 => by omega, fun _ => hmb.2.2.2 rfl ▸ hmem_last ((fw _).hrail_path _)⟩
    by_cases h1 : a.1 % 4 < 2 <;> by_cases h2 : b.1 % 4 < 2
    · by_cases hj : ja = jb
      · have hne4 : a.1 % 4 ≠ b.1 % 4 := fun hm => hne (Fin.ext (by have := congrArg Fin.val hj; dsimp only [ja, jb] at this; omega))
        have : a.1 % 4 < 4 := Nat.mod_lt _ (by omega)
        have : b.1 % 4 < 4 := Nat.mod_lt _ (by omega)
        interval_cases ha : a.1 % 4 <;> interval_cases hb : b.1 % 4 <;> try omega
        · rw [hma.1 rfl, hmb.2.1 rfl, hQ₁_f, hq1Red_eq] at hfirst
          exact (hred_ne_blue _ _ hfirst.symm).elim
        · rw [hma.2.1 rfl, hmb.1 rfl, hq1Red_eq, hQ₁_f] at hfirst
          exact (hred_ne_blue _ _ hfirst).elim
      · exact Set.disjoint_left.mp (hQ₁_disj ja jb hj) (hin_a.1 h1) (hfirst ▸ hin_b.1 h2)
    · exact Set.disjoint_left.mp (hQ₁_Q₂_disj ja jb) (hin_a.1 h1) (hfirst ▸ hin_b.2 (by omega))
    · exact Set.disjoint_left.mp (hQ₁_Q₂_disj jb ja) (hfirst ▸ hin_b.1 h2) (hin_a.2 (by omega))
    · by_cases hj : ja = jb
      · have hne4 : a.1 % 4 ≠ b.1 % 4 := fun hm => hne (Fin.ext (by have := congrArg Fin.val hj; dsimp only [ja, jb] at this; omega))
        have : a.1 % 4 < 4 := Nat.mod_lt _ (by omega)
        have : b.1 % 4 < 4 := Nat.mod_lt _ (by omega)
        interval_cases ha : a.1 % 4 <;> interval_cases hb : b.1 % 4 <;> try omega
        · rw [hma.2.2.1 rfl, hmb.2.2.2 rfl, ((fw _).hrail_ends _).1, ((fw _).hrail_ends _).2] at hfirst
          exact (hred_ne_blue _ _ hfirst.symm).elim
        · rw [hma.2.2.2 rfl, hmb.2.2.1 rfl, ((fw _).hrail_ends _).2, ((fw _).hrail_ends _).1] at hfirst
          exact (hred_ne_blue _ _ hfirst).elim
      · exact Set.disjoint_left.mp (hQ₂_disj ja jb hj) (hin_a.2 (by omega)) (hfirst ▸ hin_b.2 (by omega))
  -- Build the proper transaction `Q₁ ++ Q₂`.
  let Ps : Fin (B + B) → Path := fun idx =>
    if h : idx.1 < B then Q₁ ⟨idx.1, h⟩ else Q₂ ⟨idx.1 - B, by omega⟩
  have hPs_list : List.ofFn Ps = List.ofFn Q₁ ++ List.ofFn Q₂ := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [Ps, List.getElem_ofFn]
    by_cases h : i < B
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; exact h), List.getElem_ofFn]
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]; simp
  have htx : (Transaction.mk (List.ofFn Q₁ ++ List.ofFn Q₂)).IsTransaction S := by
    rw [← hPs_list]
    refine redBlue_paths_isTransaction hS cyl Ps ?_ ?_ ?_ ?_
    · intro idx; unfold Ps; split_ifs with h
      · exact hQ₁_pathG ⟨idx.1, h⟩
      · exact (fw _).hrail_path _
    · intro idx; unfold Ps; split_ifs with h
      · exact hQ₁_proper ⟨idx.1, h⟩
      · exact (fw _).hrail_proper _
    · intro i₁ i₂ hne; unfold Ps; split_ifs with h1 h2 h2
      · exact hQ₁_disj _ _ (fun h => hne (Fin.ext (congrArg (Fin.val (n := B)) h)))
      · exact hQ₁_Q₂_disj _ _
      · exact (hQ₁_Q₂_disj _ _).symm
      · exact hQ₂_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
    · intro idx; unfold Ps; split_ifs with h
      · exact Or.inr ⟨(fw (chosen _)).blueIdx, q1Red _, hQ₁_f _, hq1Red_eq _⟩
      · exact Or.inr ⟨(fw _).railBlue _, (fw _).railRed _, (fw _).hrail_ends _⟩
  -- Step 5: Coterminality on `O_{t-1}` via `lemma_10_3_part3`!
  let H_fan (i : Fin k) : Subgraph :=
    { verts := {v | v ∈ (fw i).srcSet ∨ (∃ r : Fin (xs i), v ∈ ((fw i).rails r).verts) ∨
        (∃ q : Fin k, v ∈ ((fw i).tails q).verts)}
      edges := {e | ∃ _h : e < S.graph.m,
        e ∈ (fw i).srcEdges ∨
        (∃ r : Fin (xs i), e ∈ ((fw i).rails r).edges) ∨
        (∃ q : Fin k, e ∈ ((fw i).tails q).edges) ∨
        (∃ q : Fin k, e = (fw i).attach q)} }
  let H_all : Subgraph :=
    { verts := {v | ∃ i : Fin k, v ∈ (H_fan i).verts}
      edges := {e | ∃ i : Fin k, e ∈ (H_fan i).edges} }
  have hH_all_sub : H_all.IsSubgraphOf S.graph := by
    refine ⟨fun v ⟨i, hv⟩ => ?_, fun e ⟨i, hlt, he⟩ => ⟨hlt, ?_, ?_⟩⟩
    · rcases hv with h | ⟨r, h⟩ | ⟨q, h⟩
      · exact (fw i).hsrc_sub v h
      · exact ((fw i).hrail_path r).2.2.2.1 v h
      · exact ((fw i).htail_path q).2.2.2.1 v h
    · rcases he with hsE | ⟨r, hr⟩ | ⟨q, hq⟩ | ⟨q, rfl⟩
      · obtain ⟨h', h1, _⟩ := (fw i).hsrcE e hsE
        exact ⟨i, Or.inl h1⟩
      · obtain ⟨pos, hpos, hpe⟩ := List.mem_iff_getElem.mp hr
        have hJ := ((fw i).hrail_path r).2.2.2.2 ⟨pos, hpos⟩
        have hEL := ((fw i).hrail_path r).2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : pos < ((fw i).rails r).verts.length),
            List.getD_eq_getElem _ _ (by omega : pos + 1 < ((fw i).rails r).verts.length)] at hJ
        have hidx : (⟨e, hlt⟩ : Fin S.graph.m) = ⟨((fw i).rails r).edges[pos]'hpos, hJ.1⟩ := Fin.ext hpe.symm
        rw [hidx]
        rcases hJ.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ⟨i, Or.inr (Or.inl ⟨r, h1 ▸ List.getElem_mem _⟩)⟩
      · obtain ⟨pos, hpos, hpe⟩ := List.mem_iff_getElem.mp hq
        have hJ := ((fw i).htail_path q).2.2.2.2 ⟨pos, hpos⟩
        have hEL := ((fw i).htail_path q).2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : pos < ((fw i).tails q).verts.length),
            List.getD_eq_getElem _ _ (by omega : pos + 1 < ((fw i).tails q).verts.length)] at hJ
        have hidx : (⟨e, hlt⟩ : Fin S.graph.m) = ⟨((fw i).tails q).edges[pos]'hpos, hJ.1⟩ := Fin.ext hpe.symm
        rw [hidx]
        rcases hJ.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ⟨i, Or.inr (Or.inr ⟨q, h1 ▸ List.getElem_mem _⟩)⟩
      · obtain ⟨h_at, a, ha, hJ⟩ := (fw i).hattach q
        have hidx : (⟨(fw i).attach q, hlt⟩ : Fin S.graph.m) = ⟨(fw i).attach q, h_at⟩ := rfl
        rw [hidx]
        rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨i, Or.inl (h1 ▸ ha)⟩
        · exact ⟨i, Or.inr (Or.inr ⟨q, h1 ▸ hmem_first ((fw i).htail_path q)⟩)⟩
    · rcases he with hsE | ⟨r, hr⟩ | ⟨q, hq⟩ | ⟨q, rfl⟩
      · obtain ⟨h', _, h2⟩ := (fw i).hsrcE e hsE
        exact ⟨i, Or.inl h2⟩
      · obtain ⟨pos, hpos, hpe⟩ := List.mem_iff_getElem.mp hr
        have hJ := ((fw i).hrail_path r).2.2.2.2 ⟨pos, hpos⟩
        have hEL := ((fw i).hrail_path r).2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : pos < ((fw i).rails r).verts.length),
            List.getD_eq_getElem _ _ (by omega : pos + 1 < ((fw i).rails r).verts.length)] at hJ
        have hidx : (⟨e, hlt⟩ : Fin S.graph.m) = ⟨((fw i).rails r).edges[pos]'hpos, hJ.1⟩ := Fin.ext hpe.symm
        rw [hidx]
        rcases hJ.2.2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact ⟨i, Or.inr (Or.inl ⟨r, h2 ▸ List.getElem_mem _⟩)⟩
      · obtain ⟨pos, hpos, hpe⟩ := List.mem_iff_getElem.mp hq
        have hJ := ((fw i).htail_path q).2.2.2.2 ⟨pos, hpos⟩
        have hEL := ((fw i).htail_path q).2.2.1
        rw [List.getD_eq_getElem _ _ (by omega : pos < ((fw i).tails q).verts.length),
            List.getD_eq_getElem _ _ (by omega : pos + 1 < ((fw i).tails q).verts.length)] at hJ
        have hidx : (⟨e, hlt⟩ : Fin S.graph.m) = ⟨((fw i).tails q).edges[pos]'hpos, hJ.1⟩ := Fin.ext hpe.symm
        rw [hidx]
        rcases hJ.2.2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact ⟨i, Or.inr (Or.inr ⟨q, h2 ▸ List.getElem_mem _⟩)⟩
      · obtain ⟨h_at, a, ha, hJ⟩ := (fw i).hattach q
        have hidx : (⟨(fw i).attach q, hlt⟩ : Fin S.graph.m) = ⟨(fw i).attach q, h_at⟩ := rfl
        rw [hidx]
        rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ⟨i, Or.inr (Or.inr ⟨q, h2 ▸ hmem_first ((fw i).htail_path q)⟩)⟩
        · exact ⟨i, Or.inl (h2 ▸ ha)⟩
  let allUsed : Finset (Fin t) := Finset.univ.biUnion fun i : Fin k => (fw i).usedRays
  let uList : List (Fin t) := allUsed.toList
  let P_all : Fin uList.length → Path := fun idx => cyl.allRadials uList[idx]
  have huList_nd : uList.Nodup := Finset.nodup_toList allUsed
  have hH_all_agree : H_all.AgreesOn (unionPaths (List.ofFn P_all)) (cyl.outerAt ⟨t - 2, by omega⟩) := by
    constructor
    · ext v
      simp only [Set.mem_inter_iff, H_all, unionPaths, Set.mem_ofPred_eq, List.mem_ofFn]
      constructor
      · rintro ⟨⟨i, hvi⟩, hvO⟩
        have h1 : v ∈ (H_fan i).verts ∩ (cyl.outerAt ⟨t - 2, by omega⟩).verts := ⟨hvi, hvO⟩
        rw [((fw i).hunion_agree ht2).1] at h1
        obtain ⟨⟨R, hRm, hvR⟩, _⟩ := h1
        obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hRm
        have hr_all : r ∈ allUsed := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_toList.mp hr_mem⟩
        obtain ⟨pos, hpos, hpos_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hr_all)
        exact ⟨⟨cyl.allRadials r, ⟨⟨pos, hpos⟩, by simp only [P_all, Fin.getElem_fin, uList, hpos_eq]⟩, hvR⟩, hvO⟩
      · rintro ⟨⟨R, ⟨pos, rfl⟩, hvR⟩, hvO⟩
        have hr_all : uList[pos] ∈ allUsed := Finset.mem_toList.mp (List.getElem_mem pos.2)
        obtain ⟨i, _, hri⟩ := Finset.mem_biUnion.mp hr_all
        have h1 : v ∈ (unionPaths ((fw i).usedRays.toList.map cyl.allRadials)).verts ∩
            (cyl.outerAt ⟨t - 2, by omega⟩).verts :=
          ⟨⟨cyl.allRadials uList[pos], List.mem_map.mpr ⟨uList[pos], Finset.mem_toList.mpr hri, rfl⟩, hvR⟩, hvO⟩
        rw [← ((fw i).hunion_agree ht2).1] at h1
        exact ⟨⟨i, h1.1⟩, hvO⟩
    · ext e
      simp only [Set.mem_inter_iff, H_all, unionPaths, Set.mem_ofPred_eq, List.mem_ofFn]
      constructor
      · rintro ⟨⟨i, hei⟩, heO⟩
        have h1 : e ∈ (H_fan i).edges ∩ (cyl.outerAt ⟨t - 2, by omega⟩).edges := ⟨hei, heO⟩
        rw [((fw i).hunion_agree ht2).2] at h1
        obtain ⟨⟨R, hRm, heR⟩, _⟩ := h1
        obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hRm
        have hr_all : r ∈ allUsed := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_toList.mp hr_mem⟩
        obtain ⟨pos, hpos, hpos_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hr_all)
        exact ⟨⟨cyl.allRadials r, ⟨⟨pos, hpos⟩, by simp only [P_all, Fin.getElem_fin, uList, hpos_eq]⟩, heR⟩, heO⟩
      · rintro ⟨⟨R, ⟨pos, rfl⟩, heR⟩, heO⟩
        have hr_all : uList[pos] ∈ allUsed := Finset.mem_toList.mp (List.getElem_mem pos.2)
        obtain ⟨i, _, hri⟩ := Finset.mem_biUnion.mp hr_all
        have h1 : e ∈ (unionPaths ((fw i).usedRays.toList.map cyl.allRadials)).edges ∩
            (cyl.outerAt ⟨t - 2, by omega⟩).edges :=
          ⟨⟨cyl.allRadials uList[pos], List.mem_map.mpr ⟨uList[pos], Finset.mem_toList.mpr hri, rfl⟩, heR⟩, heO⟩
        rw [← ((fw i).hunion_agree ht2).2] at h1
        exact ⟨⟨i, h1.1⟩, heO⟩
  have hP_all_disj : ∀ a b : Fin uList.length, a ≠ b →
      Disjoint {v | v ∈ (P_all a).verts} {v | v ∈ (P_all b).verts} := by
    intro a b hne
    exact cyl.allRadials_disj uList[a] uList[b] fun heq =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff huList_nd).mp heq))
  -- Apply `lemma_10_3_part3` to any path in `H_all` between two distinct radial paths in `allUsed`.
  have hpart3_on : ∀ {P : Path} {r₁ r₂ : Fin t},
      r₁ ∈ allUsed → r₂ ∈ allUsed → r₁ ≠ r₂ →
      P.IsPathIn S.graph H_all.verts H_all.edges →
      P.first = (cyl.allRadials r₁).first → P.last = (cyl.allRadials r₂).first →
      P.toSubgraph.AgreesOn (unionPaths [cyl.allRadials r₁, cyl.allRadials r₂])
        (cyl.outerAt ⟨t - 1, by omega⟩) := by
    intro P r₁ r₂ hr₁ hr₂ hne hP hf hl
    obtain ⟨i₁, hi₁, h1_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hr₁)
    obtain ⟨i₂, hi₂, h2_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hr₂)
    have hi_ne : (⟨i₁, hi₁⟩ : Fin uList.length) ≠ ⟨i₂, hi₂⟩ := fun h => by
      have hv : i₁ = i₂ := congrArg Fin.val h
      subst hv
      exact hne (h1_eq.symm.trans h2_eq)
    have hP1 : P_all ⟨i₁, hi₁⟩ = cyl.allRadials r₁ := by simp only [P_all, Fin.getElem_fin, uList, h1_eq]
    have hP2 : P_all ⟨i₂, hi₂⟩ = cyl.allRadials r₂ := by simp only [P_all, Fin.getElem_fin, uList, h2_eq]
    have hres := cyl.T.lemma_10_3_part3 cyl.hR cyl.hCyl cyl.arcChoice cyl.ht_pos cyl.hN
      (show (⟨t - 2, by omega⟩ : Fin t) < ⟨t - 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      P_all (fun c => cyl.allRadials_orth _) hP_all_disj hH_all_sub hH_all_agree hi_ne hP
      (hP1.symm ▸ hf) (hP2.symm ▸ hl)
    rw [hP1, hP2] at hres
    exact hres
  have hQ₁_in_H : ∀ j : Fin B, (Q₁ j).IsPathIn S.graph H_all.verts H_all.edges := by
    intro j
    have hp := hQ₁_p j
    refine ⟨hp.1, hp.2.1, hp.2.2.1, fun v hv => ?_, fun e => ?_⟩
    · rcases hp.2.2.2.1 v hv with ⟨j', hj'⟩ | ⟨j', s', hjs'⟩
      · exact ⟨chosen j', Or.inl hj'⟩
      · rcases ht'_v (chosen j') (t_idx j' s') v hjs' with ⟨q₀, hq₀⟩ | ⟨j₂, _, r, hr⟩
        · exact ⟨chosen j', Or.inr (Or.inr ⟨q₀, hq₀⟩)⟩
        · exact ⟨j₂, Or.inr (Or.inl ⟨r, hr⟩)⟩
    · obtain ⟨hm, he_m, hJ⟩ := hp.2.2.2.2 e
      refine ⟨hm, ?_, hJ⟩
      rcases he_m with ⟨_, ⟨j', hsE⟩ | ⟨j', s', hes⟩ | ⟨j', s', hat⟩⟩
      · exact ⟨chosen j', hm, Or.inl hsE⟩
      · rcases ht'_e (chosen j') (t_idx j' s') _ hes with ⟨q₀, hq₀⟩ | ⟨j₂, _, r, hr⟩
        · exact ⟨chosen j', hm, Or.inr (Or.inr (Or.inl ⟨q₀, hq₀⟩))⟩
        · exact ⟨j₂, hm, Or.inr (Or.inl ⟨r, hr⟩)⟩
      · exact ⟨chosen j', hm, Or.inr (Or.inr (Or.inr ⟨t_idx j' s', hat⟩))⟩
  have hQ₂_in_H : ∀ j : Fin B, (Q₂ j).IsPathIn S.graph H_all.verts H_all.edges := by
    intro j
    have hp := (fw (pick j).1).hrail_path (pick j).2
    refine ⟨hp.1, hp.2.1, hp.2.2.1, fun v hv => ⟨(pick j).1, Or.inr (Or.inl ⟨(pick j).2, hv⟩)⟩, fun e => ?_⟩
    obtain ⟨hm, _, hJ⟩ := hp.2.2.2.2 e
    exact ⟨hm, ⟨(pick j).1, hm, Or.inr (Or.inl ⟨(pick j).2, List.getElem_mem e.2⟩)⟩, hJ⟩
  have hQ₁_agree : ∀ j : Fin B,
      (Q₁ j).toSubgraph.AgreesOn
        (unionPaths [cyl.blue (fw (chosen j)).blueIdx, cyl.red (q1Red j)])
        (cyl.outerAt ⟨t - 1, by omega⟩) := by
    intro j
    have h1 := hpart3_on
      (r₁ := ⟨t / 2 + ((fw (chosen j)).blueIdx).1, by omega⟩)
      (r₂ := ⟨(q1Red j).1, by omega⟩)
      (Finset.mem_biUnion.mpr ⟨chosen j, Finset.mem_univ _, (fw (chosen j)).hused_blue⟩)
      (hq1Red_used j)
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      (hQ₁_in_H j)
      (by rw [hsel_blue]; exact hQ₁_f j)
      (by rw [hsel_red]; exact hq1Red_eq j)
    simpa [hsel_blue, hsel_red] using h1
  have hQ₂_agree : ∀ j : Fin B,
      (Q₂ j).toSubgraph.AgreesOn
        (unionPaths [cyl.blue ((fw (pick j).1).railBlue (pick j).2),
                     cyl.red ((fw (pick j).1).railRed (pick j).2)])
        (cyl.outerAt ⟨t - 1, by omega⟩) := by
    intro j
    have h1 := hpart3_on
      (r₁ := ⟨t / 2 + ((fw (pick j).1).railBlue (pick j).2).1, by omega⟩)
      (r₂ := ⟨((fw (pick j).1).railRed (pick j).2).1, by omega⟩)
      (Finset.mem_biUnion.mpr ⟨(pick j).1, Finset.mem_univ _, (fw (pick j).1).hused_rail_b (pick j).2⟩)
      (Finset.mem_biUnion.mpr ⟨(pick j).1, Finset.mem_univ _, (fw (pick j).1).hused_rail_r (pick j).2⟩)
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      (hQ₂_in_H j)
      (by rw [hsel_blue]; exact ((fw _).hrail_ends _).1)
      (by rw [hsel_red]; exact ((fw _).hrail_ends _).2)
    simpa [hsel_blue, hsel_red] using h1
  refine ⟨Q₁, Q₂, sel_r, hsel_r_inj, htx, hcross, ?_⟩
  have hray_iff : ∀ R, R ∈ (List.ofFn fun i : Fin (4 * B) => cyl.allRadials (sel_r i)) ↔
      (∃ j : Fin B, R ∈ [cyl.blue (fw (chosen j)).blueIdx, cyl.red (q1Red j)]) ∨
      (∃ j : Fin B, R ∈ [cyl.blue ((fw (pick j).1).railBlue (pick j).2),
                         cyl.red ((fw (pick j).1).railRed (pick j).2)]) := by
    intro R
    simp only [List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨idx, rfl⟩
      let j : Fin B := ⟨idx.1 / 4, by omega⟩
      dsimp only [sel_r]
      have : idx.1 % 4 < 4 := Nat.mod_lt _ (by omega)
      interval_cases h : idx.1 % 4
      · exact Or.inl ⟨j, Or.inl (hsel_blue _)⟩
      · exact Or.inl ⟨j, Or.inr (hsel_red _)⟩
      · exact Or.inr ⟨j, Or.inl (hsel_blue _)⟩
      · exact Or.inr ⟨j, Or.inr (hsel_red _)⟩
    · rintro (⟨j, rfl | rfl⟩ | ⟨j, rfl | rfl⟩)
      · refine ⟨⟨4 * j.1, by omega⟩, ?_⟩
        have h1 : 4 * j.1 % 4 = 0 := by omega
        have h2 : (⟨4 * j.1 / 4, by omega⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
        have hse : sel_r ⟨4 * j.1, by omega⟩ = ⟨t / 2 + ((fw (chosen j)).blueIdx).1, by omega⟩ :=
          Fin.ext (by
            have : (sel_r ⟨4 * j.1, by omega⟩).1 = t / 2 + ((fw (chosen ⟨4 * j.1 / 4, by omega⟩)).blueIdx).1 := by
              simp only [sel_r, h1]
            rw [this, h2])
        rw [hse]; exact hsel_blue _
      · refine ⟨⟨4 * j.1 + 1, by omega⟩, ?_⟩
        have h1 : (4 * j.1 + 1) % 4 = 1 := by omega
        have h2 : (⟨(4 * j.1 + 1) / 4, by omega⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
        have hse : sel_r ⟨4 * j.1 + 1, by omega⟩ = ⟨(q1Red j).1, by omega⟩ :=
          Fin.ext (by
            have : (sel_r ⟨4 * j.1 + 1, by omega⟩).1 = (q1Red ⟨(4 * j.1 + 1) / 4, by omega⟩).1 := by
              simp only [sel_r, h1]
            rw [this, h2])
        rw [hse]; exact hsel_red _
      · refine ⟨⟨4 * j.1 + 2, by omega⟩, ?_⟩
        have h1 : (4 * j.1 + 2) % 4 = 2 := by omega
        have h2 : (⟨(4 * j.1 + 2) / 4, by omega⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
        have hse : sel_r ⟨4 * j.1 + 2, by omega⟩ =
            ⟨t / 2 + ((fw (pick j).1).railBlue (pick j).2).1, by omega⟩ :=
          Fin.ext (by
            have : (sel_r ⟨4 * j.1 + 2, by omega⟩).1 =
                t / 2 + ((fw (pick ⟨(4 * j.1 + 2) / 4, by omega⟩).1).railBlue
                  (pick ⟨(4 * j.1 + 2) / 4, by omega⟩).2).1 := by
              simp only [sel_r, h1]
            rw [this, h2])
        rw [hse]; exact hsel_blue _
      · refine ⟨⟨4 * j.1 + 3, by omega⟩, ?_⟩
        have h1 : (4 * j.1 + 3) % 4 = 3 := by omega
        have h2 : (⟨(4 * j.1 + 3) / 4, by omega⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
        have hse : sel_r ⟨4 * j.1 + 3, by omega⟩ =
            ⟨((fw (pick j).1).railRed (pick j).2).1, by omega⟩ :=
          Fin.ext (by
            have : (sel_r ⟨4 * j.1 + 3, by omega⟩).1 =
                ((fw (pick ⟨(4 * j.1 + 3) / 4, by omega⟩).1).railRed
                  (pick ⟨(4 * j.1 + 3) / 4, by omega⟩).2).1 := by
              simp only [sel_r, h1]
            rw [this, h2])
        rw [hse]; exact hsel_red _
  constructor
  · ext v
    simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq, List.mem_append]
    constructor
    · rintro ⟨⟨P, hPm, hvP⟩, hvO⟩
      rcases hPm with hPm | hPm
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hPm
        have h1 : v ∈ (Q₁ j).toSubgraph.verts ∩ (cyl.outerAt ⟨t - 1, by omega⟩).verts := ⟨hvP, hvO⟩
        rw [(hQ₁_agree j).1] at h1
        obtain ⟨⟨R, hRm, hvR⟩, _⟩ := h1
        exact ⟨⟨R, (hray_iff R).mpr (Or.inl ⟨j, hRm⟩), hvR⟩, hvO⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hPm
        have h1 : v ∈ (Q₂ j).toSubgraph.verts ∩ (cyl.outerAt ⟨t - 1, by omega⟩).verts := ⟨hvP, hvO⟩
        rw [(hQ₂_agree j).1] at h1
        obtain ⟨⟨R, hRm, hvR⟩, _⟩ := h1
        exact ⟨⟨R, (hray_iff R).mpr (Or.inr ⟨j, hRm⟩), hvR⟩, hvO⟩
    · rintro ⟨⟨R, hRm, hvR⟩, hvO⟩
      rcases (hray_iff R).mp hRm with ⟨j, hRj⟩ | ⟨j, hRj⟩
      · have h1 : v ∈ (unionPaths [cyl.blue (fw (chosen j)).blueIdx, cyl.red (q1Red j)]).verts ∩
            (cyl.outerAt ⟨t - 1, by omega⟩).verts := ⟨⟨R, hRj, hvR⟩, hvO⟩
        rw [← (hQ₁_agree j).1] at h1
        exact ⟨⟨Q₁ j, Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩), h1.1⟩, hvO⟩
      · have h1 : v ∈ (unionPaths [cyl.blue ((fw (pick j).1).railBlue (pick j).2),
            cyl.red ((fw (pick j).1).railRed (pick j).2)]).verts ∩
            (cyl.outerAt ⟨t - 1, by omega⟩).verts := ⟨⟨R, hRj, hvR⟩, hvO⟩
        rw [← (hQ₂_agree j).1] at h1
        exact ⟨⟨Q₂ j, Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩), h1.1⟩, hvO⟩
  · ext e
    simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq, List.mem_append]
    constructor
    · rintro ⟨⟨P, hPm, heP⟩, heO⟩
      rcases hPm with hPm | hPm
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hPm
        have h1 : e ∈ (Q₁ j).toSubgraph.edges ∩ (cyl.outerAt ⟨t - 1, by omega⟩).edges := ⟨heP, heO⟩
        rw [(hQ₁_agree j).2] at h1
        obtain ⟨⟨R, hRm, heR⟩, _⟩ := h1
        exact ⟨⟨R, (hray_iff R).mpr (Or.inl ⟨j, hRm⟩), heR⟩, heO⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hPm
        have h1 : e ∈ (Q₂ j).toSubgraph.edges ∩ (cyl.outerAt ⟨t - 1, by omega⟩).edges := ⟨heP, heO⟩
        rw [(hQ₂_agree j).2] at h1
        obtain ⟨⟨R, hRm, heR⟩, _⟩ := h1
        exact ⟨⟨R, (hray_iff R).mpr (Or.inr ⟨j, hRm⟩), heR⟩, heO⟩
    · rintro ⟨⟨R, hRm, heR⟩, heO⟩
      rcases (hray_iff R).mp hRm with ⟨j, hRj⟩ | ⟨j, hRj⟩
      · have h1 : e ∈ (unionPaths [cyl.blue (fw (chosen j)).blueIdx, cyl.red (q1Red j)]).edges ∩
            (cyl.outerAt ⟨t - 1, by omega⟩).edges := ⟨⟨R, hRj, heR⟩, heO⟩
        rw [← (hQ₁_agree j).2] at h1
        exact ⟨⟨Q₁ j, Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩), h1.1⟩, heO⟩
      · have h1 : e ∈ (unionPaths [cyl.blue ((fw (pick j).1).railBlue (pick j).2),
            cyl.red ((fw (pick j).1).railRed (pick j).2)]).edges ∩
            (cyl.outerAt ⟨t - 1, by omega⟩).edges := ⟨⟨R, hRj, heR⟩, heO⟩
        rw [← (hQ₂_agree j).2] at h1
        exact ⟨⟨Q₂ j, Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩), h1.1⟩, heO⟩

end

end MinorDecomp

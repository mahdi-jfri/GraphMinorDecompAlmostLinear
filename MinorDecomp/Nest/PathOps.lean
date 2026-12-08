module

public import MinorDecomp.Nest.Lemma103
public import MinorDecomp.Crooked.CyclicOrder
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Path surgery, edge subgraphs, and cyclic sorting

Shared path and cyclic-order utilities used by `[KTW, Lemma 4.6]` (`KTW46.lean`),
`[KTW, Lemma 4.5]` (`KTW45.lean`), crooked exchange (`CrookedExchange.lean`), and
Lemma 10.4 (`Lemma104.lean`):

* `Path.subpath`: contiguous subpath `P[lo .. hi]` of a `Path` (`lo ≤ hi < P.verts.length`).
* `Path.append`: concatenation of two `Path`s sharing only their junction vertex `P₁.last = P₂.first`.
* `Graph.edgeSubgraph G E_set`: subgraph of `G` keeping only edges in `E_set : Finset (Fin G.m)`,
  with `walk_to_path_in_edgeSubgraph` and `path_to_walk_in_edgeSubgraph`.
* `cyclicSort_distinct`: reorders `m` distinct elements of a `Nodup` cyclic order `Ω` in cyclic
  order starting at a chosen element `c0`, and transfers `CyclicSublist` into strict monotonicity.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. Subpath extraction and path concatenation -/

/-- Extract the contiguous subpath `P[lo .. hi]` (vertices at indices `lo, …, hi`, edges at indices
`lo, …, hi - 1`). -/
def Path.subpath (P : Path) (lo hi : ℕ) : Path where
  verts := (List.range (hi - lo + 1)).map (fun d => P.verts.getD (lo + d) 0)
  edges := (List.range (hi - lo)).map (fun d => P.edges.getD (lo + d) 0)

/-- Concatenate two paths `P₁` and `P₂` (assumed to satisfy `P₁.last = P₂.first` and to be
otherwise vertex-disjoint). -/
def Path.append (P₁ P₂ : Path) : Path where
  verts := P₁.verts ++ P₂.verts.tail
  edges := P₁.edges ++ P₂.edges

/-- The subgraph of `G` keeping only edges in `E_set : Finset (Fin G.m)`. -/
noncomputable def Graph.edgeSubgraph (G : Graph) (E_set : Finset (Fin G.m)) : Graph where
  n := G.n
  edges := E_set.toList.map fun e => G.edge e

end

public section

/-! ### Properties of `Path.subpath` -/

theorem Path.subpath_verts_length (P : Path) (lo hi : ℕ) :
    (P.subpath lo hi).verts.length = hi - lo + 1 := by
  simp [Path.subpath]

theorem Path.subpath_edges_length (P : Path) (lo hi : ℕ) :
    (P.subpath lo hi).edges.length = hi - lo := by
  simp [Path.subpath]

theorem Path.subpath_verts_getElem {P : Path} {lo hi d : ℕ} (hd : d < hi - lo + 1)
    (hlt : lo + d < P.verts.length) :
    (P.subpath lo hi).verts[d]'(by simp [Path.subpath, hd]) = P.verts[lo + d]'hlt := by
  simp only [Path.subpath, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ hlt

theorem Path.subpath_edges_getElem {P : Path} {lo hi d : ℕ} (hd : d < hi - lo)
    (hlt : lo + d < P.edges.length) :
    (P.subpath lo hi).edges[d]'(by simp [Path.subpath, hd]) = P.edges[lo + d]'hlt := by
  simp only [Path.subpath, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ hlt

theorem Path.mem_subpath_verts_iff {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi)
    (hhi : hi < P.verts.length) (v : ℕ) :
    v ∈ (P.subpath lo hi).verts ↔
      ∃ q, lo ≤ q ∧ q ≤ hi ∧ ∃ hq : q < P.verts.length, P.verts[q]'hq = v := by
  simp only [Path.subpath, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨lo + d, by omega, by omega, by omega, (List.getD_eq_getElem _ _ (by omega)).symm⟩
  · rintro ⟨q, h1, h2, hq, rfl⟩
    refine ⟨q - lo, by omega, ?_⟩
    have : lo + (q - lo) = q := by omega
    simp only [this, List.getD_eq_getElem _ _ hq]

theorem Path.mem_subpath_edges_iff {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi)
    (hhi : hi ≤ P.edges.length) (e : ℕ) :
    e ∈ (P.subpath lo hi).edges ↔
      ∃ q, lo ≤ q ∧ q < hi ∧ ∃ hq : q < P.edges.length, P.edges[q]'hq = e := by
  simp only [Path.subpath, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨lo + d, by omega, by omega, by omega, (List.getD_eq_getElem _ _ (by omega)).symm⟩
  · rintro ⟨q, h1, h2, hq, rfl⟩
    refine ⟨q - lo, by omega, ?_⟩
    have : lo + (q - lo) = q := by omega
    simp only [this, List.getD_eq_getElem _ _ hq]

theorem Path.subpath_first {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (P.subpath lo hi).first = P.verts[lo]'(by omega) := by
  unfold Path.first
  have hpos : 0 < (P.subpath lo hi).verts.length := by simp [Path.subpath]
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
  simp only [Option.getD_some]
  simpa using Path.subpath_verts_getElem (P := P) (lo := lo) (hi := hi) (d := 0) (by omega) (by omega)

theorem Path.subpath_last {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (P.subpath lo hi).last = P.verts[hi]'hhi := by
  unfold Path.last
  have hpos : 0 < (P.subpath lo hi).verts.length := by simp [Path.subpath]
  have hlen : (P.subpath lo hi).verts.length - 1 = hi - lo := by simp [Path.subpath]
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : (P.subpath lo hi).verts.length - 1 < (P.subpath lo hi).verts.length)]
  simp only [Option.getD_some]
  have hge : (P.subpath lo hi).verts[(P.subpath lo hi).verts.length - 1]'(by omega) =
      (P.subpath lo hi).verts[hi - lo]'(by simp [Path.subpath]) := by congr 1
  rw [hge, Path.subpath_verts_getElem (by omega) (by omega)]
  congr 1; omega

theorem Path.subpath_isPathIn {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (P.subpath lo hi).IsPathIn G V E := by
  have hEL := hP.2.2.1
  refine ⟨?_, ?_, by simp [Path.subpath], ?_, ?_⟩
  · intro hnil; have := congrArg List.length hnil; simp [Path.subpath] at this
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have ha' : a < hi - lo + 1 := by simpa [subpath_verts_length] using ha
    have hb' : b < hi - lo + 1 := by simpa [subpath_verts_length] using hb
    change (P.subpath lo hi).verts[a]'ha = (P.subpath lo hi).verts[b]'hb at heq
    rw [subpath_verts_getElem ha' (by omega), subpath_verts_getElem hb' (by omega)] at heq
    have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq
    exact Fin.ext (show a = b by omega)
  · intro v hv
    rcases (mem_subpath_verts_iff hlo hhi v).mp hv with ⟨q, _, _, hq, rfl⟩
    exact hP.2.2.2.1 _ (List.getElem_mem hq)
  · intro ⟨d, hd⟩
    simp only [subpath_edges_length] at hd
    have hlt_e : lo + d < P.edges.length := by omega
    obtain ⟨hlt, hmem, hJ⟩ := hP.2.2.2.2 ⟨lo + d, hlt_e⟩
    have hedge_eq : (P.subpath lo hi).edges[d]'(by simp [Path.subpath, hd]) = P.edges[lo + d]'hlt_e :=
      subpath_edges_getElem hd hlt_e
    refine ⟨hedge_eq ▸ hlt, hedge_eq ▸ hmem, ?_⟩
    have hge_e : G.edge ⟨(P.subpath lo hi).edges[(⟨d, by simp [Path.subpath, hd]⟩ : Fin (P.subpath lo hi).edges.length)],
        hedge_eq ▸ hlt⟩ = G.edge ⟨P.edges[(⟨lo + d, hlt_e⟩ : Fin P.edges.length)], hlt⟩ := by
      congr 1; exact Fin.ext hedge_eq
    rw [hge_e]
    rw [List.getD_eq_getElem _ _ (by simp [Path.subpath]; omega : d < (P.subpath lo hi).verts.length),
        List.getD_eq_getElem _ _ (by simp [Path.subpath]; omega : d + 1 < (P.subpath lo hi).verts.length),
        subpath_verts_getElem (by omega) (by omega),
        subpath_verts_getElem (by omega) (by omega)]
    rw [List.getD_eq_getElem _ _ (by omega : lo + d < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : lo + d + 1 < P.verts.length)] at hJ
    have hidx : P.verts[lo + (d + 1)]'(by omega) = P.verts[lo + d + 1]'(by omega) := by congr 1
    rw [hidx]; exact hJ

theorem Path.mem_inner_iff {P : Path} (hnd : P.verts.Nodup) (hne : P.verts ≠ []) (v : ℕ) :
    v ∈ P.inner ↔ v ∈ P.verts ∧ v ≠ P.first ∧ v ≠ P.last := by
  unfold Path.inner Path.first Path.last
  cases hv : P.verts with
  | nil => exact (hne hv).elim
  | cons a rest =>
    cases rest using List.reverseRecOn with
    | nil =>
      simp only [List.tail_cons, List.dropLast_nil, List.not_mem_nil, List.headD_cons,
        List.getLastD_eq_getLast?, List.getLast?_singleton, Option.getD_some,
        List.mem_singleton, false_iff, not_and, not_not]
      intro h _; exact h
    | append_singleton mid b =>
      have hlast_eq : (a :: (mid ++ [b])).getLastD 0 = b := by
        rw [← List.cons_append, List.getLastD_eq_getLast?,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simp
      rw [hlast_eq]
      simp only [List.tail_cons, List.dropLast_concat, List.headD_cons,
        List.mem_cons, List.mem_append, List.mem_singleton]
      rw [hv] at hnd
      have ha_not : a ∉ mid ++ [b] := (List.nodup_cons.mp hnd).1
      have hnd_mb : (mid ++ [b]).Nodup := (List.nodup_cons.mp hnd).2
      have hb_not : b ∉ mid := fun hb => by
        have := (List.nodup_append.mp hnd_mb).2.2 b hb b (List.mem_singleton_self b)
        exact this rfl
      constructor
      · intro hm
        refine ⟨Or.inr (Or.inl hm), ?_, ?_⟩
        · rintro rfl; exact ha_not (List.mem_append_left _ hm)
        · rintro rfl; exact hb_not hm
      · rintro ⟨rfl | hm | h, hna, hnb⟩
        · exact (hna rfl).elim
        · exact hm
        · simp at h; exact (hnb h).elim

theorem Path.subpath_inner_subset {P : Path} (hnd : P.verts.Nodup) {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    ∀ v ∈ (P.subpath lo hi).inner, v ∈ P.inner := by
  intro v hv
  have hsub_ne : (P.subpath lo hi).verts ≠ [] := by
    intro h; have := congrArg List.length h; simp [Path.subpath] at this
  have hsub_nd : (P.subpath lo hi).verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have ha' : a < hi - lo + 1 := by simpa [subpath_verts_length] using ha
    have hb' : b < hi - lo + 1 := by simpa [subpath_verts_length] using hb
    change (P.subpath lo hi).verts[a]'ha = (P.subpath lo hi).verts[b]'hb at heq
    rw [subpath_verts_getElem ha' (by omega), subpath_verts_getElem hb' (by omega)] at heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    exact Fin.ext (show a = b by omega)
  rcases (Path.mem_inner_iff hsub_nd hsub_ne v).mp hv with ⟨hmem, hnf, hnl⟩
  rcases (Path.mem_subpath_verts_iff hlo hhi v).mp hmem with ⟨q, hq1, hq2, hql, rfl⟩
  rw [Path.subpath_first hlo hhi] at hnf
  rw [Path.subpath_last hlo hhi] at hnl
  have hq_gt : lo < q := by
    by_contra h; have : q = lo := by omega
    subst this; exact hnf rfl
  have hq_lt : q < hi := by
    by_contra h; have : q = hi := by omega
    subst this; exact hnl rfl
  have hP_ne : P.verts ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [Path.mem_inner_iff hnd hP_ne]
  refine ⟨List.getElem_mem hql, ?_, ?_⟩
  · intro heq
    have h0 : P.first = P.verts[0]'(by omega) := by
      unfold Path.first; rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    rw [h0] at heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
  · intro heq
    have hl : P.last = P.verts[P.verts.length - 1]'(by omega) := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega)]; rfl
    rw [hl] at heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega

/-! ### Properties of `Path.append` -/

theorem Path.append_first {P₁ P₂ : Path} (h1 : P₁.verts ≠ []) : (P₁.append P₂).first = P₁.first := by
  unfold Path.append Path.first
  cases hv : P₁.verts with
  | nil => exact (h1 hv).elim
  | cons x xs => simp

theorem Path.append_last {P₁ P₂ : Path} (_h1 : P₁.verts ≠ []) (h2 : P₂.verts ≠ [])
    (hjoin : P₁.last = P₂.first) : (P₁.append P₂).last = P₂.last := by
  unfold Path.append Path.last
  cases hv2 : P₂.verts with
  | nil => exact (h2 hv2).elim
  | cons y ys =>
    cases ys with
    | nil =>
      simp only [List.tail_cons, List.append_nil]
      simpa [Path.first, Path.last, hv2] using hjoin
    | cons z zs =>
      simp only [List.tail_cons, List.getLastD_eq_getLast?,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons]

theorem Path.mem_append_verts_iff {P₁ P₂ : Path} (h1 : P₁.verts ≠ []) (h2 : P₂.verts ≠ [])
    (hjoin : P₁.last = P₂.first) (v : ℕ) :
    v ∈ (P₁.append P₂).verts ↔ v ∈ P₁.verts ∨ v ∈ P₂.verts := by
  unfold Path.append
  have h1_last : P₁.last ∈ P₁.verts := by
    unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil h1) Nat.one_pos)]
    exact List.getElem_mem _
  cases hv2 : P₂.verts with
  | nil => exact (h2 hv2).elim
  | cons y ys =>
    have hy : y = P₁.last := by simpa [Path.first, hv2] using hjoin.symm
    simp only [List.mem_append, List.tail_cons, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl (hy ▸ h1_last)
      · exact Or.inr h

theorem Path.mem_append_edges_iff (P₁ P₂ : Path) (e : ℕ) :
    e ∈ (P₁.append P₂).edges ↔ e ∈ P₁.edges ∨ e ∈ P₂.edges :=
  List.mem_append

theorem Path.append_isPathIn {G : Graph} {V E : Set ℕ} {P₁ P₂ : Path}
    (h1 : P₁.IsPathIn G V E) (h2 : P₂.IsPathIn G V E)
    (hjoin : P₁.last = P₂.first)
    (hdisj : ∀ v ∈ P₁.verts, v ∈ P₂.verts → v = P₁.last) :
    (P₁.append P₂).IsPathIn G V E := by
  have h1_pos : 0 < P₁.verts.length := List.length_pos_of_ne_nil h1.1
  have h2_pos : 0 < P₂.verts.length := List.length_pos_of_ne_nil h2.1
  have hEL1 := h1.2.2.1; have hEL2 := h2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hnil; simp [Path.append, h1.1] at hnil
  · unfold Path.append
    cases hv2 : P₂.verts with
    | nil => exact (h2.1 hv2).elim
    | cons y ys =>
      simp only [List.tail_cons]
      have hnd2 := h2.2.1
      rw [hv2] at hnd2
      obtain ⟨hy_not, hnd_ys⟩ := List.nodup_cons.mp hnd2
      rw [List.nodup_append]
      refine ⟨h1.2.1, hnd_ys, fun a ha b hb heq => ?_⟩
      subst heq
      have hmem2 : a ∈ P₂.verts := by rw [hv2]; exact List.mem_cons_of_mem _ hb
      have ha_eq : a = P₁.last := hdisj a ha hmem2
      have hy_eq : y = P₁.last := by simpa [Path.first, hv2] using hjoin.symm
      exact hy_not (hy_eq ▸ ha_eq ▸ hb)
  · simp [Path.append, List.length_tail]; omega
  · intro v hv
    rcases (mem_append_verts_iff h1.1 h2.1 hjoin v).mp hv with h | h
    · exact h1.2.2.2.1 v h
    · exact h2.2.2.2.1 v h
  · intro ⟨i, hi⟩
    have hi' : i < P₁.edges.length + P₂.edges.length := by simpa [Path.append] using hi
    have hVlen : (P₁.append P₂).verts.length = P₁.verts.length + P₂.verts.length - 1 := by
      simp [Path.append, List.length_tail]; omega
    by_cases hlt1 : i < P₁.edges.length
    · obtain ⟨hlt, hmem, hJ⟩ := h1.2.2.2.2 ⟨i, hlt1⟩
      have hedge_eq : (P₁.append P₂).edges[i]'hi = P₁.edges[i]'hlt1 :=
        List.getElem_append_left hlt1
      refine ⟨hedge_eq ▸ hlt, hedge_eq ▸ hmem, ?_⟩
      have hge : G.edge ⟨(P₁.append P₂).edges[(⟨i, hi⟩ : Fin (P₁.append P₂).edges.length)], hedge_eq ▸ hlt⟩ =
          G.edge ⟨P₁.edges[(⟨i, hlt1⟩ : Fin P₁.edges.length)], hlt⟩ := by
        congr 1; exact Fin.ext hedge_eq
      rw [hge]
      rw [List.getD_eq_getElem _ _ (by omega : i < (P₁.append P₂).verts.length),
          List.getD_eq_getElem _ _ (by omega : i + 1 < (P₁.append P₂).verts.length)]
      rw [List.getD_eq_getElem _ _ (by omega : i < P₁.verts.length),
          List.getD_eq_getElem _ _ (by omega : i + 1 < P₁.verts.length)] at hJ
      simp only [Path.append, List.getElem_append_left (by omega : i < P₁.verts.length),
          List.getElem_append_left (by omega : i + 1 < P₁.verts.length)]
      exact hJ
    · let j := i - P₁.edges.length
      have hj : j < P₂.edges.length := by omega
      obtain ⟨hlt, hmem, hJ⟩ := h2.2.2.2.2 ⟨j, hj⟩
      have hedge_eq : (P₁.append P₂).edges[i]'hi = P₂.edges[j]'hj := by
        simp only [Path.append, List.getElem_append_right (by omega : P₁.edges.length ≤ i)]; rfl
      refine ⟨hedge_eq ▸ hlt, hedge_eq ▸ hmem, ?_⟩
      have hge : G.edge ⟨(P₁.append P₂).edges[(⟨i, hi⟩ : Fin (P₁.append P₂).edges.length)], hedge_eq ▸ hlt⟩ =
          G.edge ⟨P₂.edges[(⟨j, hj⟩ : Fin P₂.edges.length)], hlt⟩ := by
        congr 1; exact Fin.ext hedge_eq
      rw [hge]
      rw [List.getD_eq_getElem _ _ (by omega : i < (P₁.append P₂).verts.length),
          List.getD_eq_getElem _ _ (by omega : i + 1 < (P₁.append P₂).verts.length)]
      rw [List.getD_eq_getElem _ _ (by omega : j < P₂.verts.length),
          List.getD_eq_getElem _ _ (by omega : j + 1 < P₂.verts.length)] at hJ
      have hv_right : ∀ k (hk : k < P₂.verts.length),
          (P₁.append P₂).verts[P₁.edges.length + k]'(by omega) = P₂.verts[k]'hk := by
        intro k hk
        cases k with
        | zero =>
          simp only [Path.append, List.getElem_append_left (by omega : P₁.edges.length + 0 < P₁.verts.length)]
          have h1l : P₁.verts[P₁.edges.length + 0]'(by omega) = P₁.last := by
            unfold Path.last
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
              List.getElem?_eq_getElem (by omega : P₁.verts.length - 1 < P₁.verts.length)]
            simp only [Option.getD_some]; congr 1; omega
          have h2f : P₂.verts[0]'hk = P₂.first := by
            unfold Path.first
            rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hk]; rfl
          exact h1l.trans (hjoin.trans h2f.symm)
        | succ k' =>
          simp only [Path.append, List.getElem_append_right (by omega : P₁.verts.length ≤ P₁.edges.length + (k' + 1)),
              List.getElem_tail]
          congr 1; omega
      have h1_idx : (P₁.append P₂).verts[i]'(by omega) = P₂.verts[j]'(by omega) := by
        have h := hv_right j (by omega)
        have hi_eq : P₁.edges.length + j = i := by omega
        simpa only [hi_eq] using h
      have h2_idx : (P₁.append P₂).verts[i + 1]'(by omega) = P₂.verts[j + 1]'(by omega) := by
        have h := hv_right (j + 1) (by omega)
        have hi_eq : P₁.edges.length + (j + 1) = i + 1 := by omega
        simpa only [hi_eq] using h
      rw [h1_idx, h2_idx]; exact hJ

/-! ## 2. Edge subgraphs and walk ↔ `Path` conversion -/

theorem Graph.edgeSubgraph_isValid {G : Graph} (hG : G.IsValid) (E_set : Finset (Fin G.m)) :
    (G.edgeSubgraph E_set).IsValid := by
  intro e he
  simp only [Graph.edgeSubgraph, List.mem_map, Finset.mem_toList] at he
  rcases he with ⟨idx, _, rfl⟩
  exact hG _ (List.getElem_mem idx.2)

theorem Graph.edgeSubgraph_adj_iff {G : Graph} (E_set : Finset (Fin G.m)) (u v : ℕ) :
    (G.edgeSubgraph E_set).adj.Adj u v ↔ u ≠ v ∧ ∃ e ∈ E_set, Joins (G.edge e) u v := by
  simp only [Graph.adj, Graph.edgeSubgraph, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨hne, ep, ⟨e, he, rfl⟩, hJ⟩
    exact ⟨hne, e, he, hJ⟩
  · rintro ⟨hne, e, he, hJ⟩
    exact ⟨hne, G.edge e, ⟨e, he, rfl⟩, hJ⟩

/-- Every simple walk in `G.edgeSubgraph E_set` (starting at a vertex `< G.n`) lifts to a `Path`
in `G` with `P.verts = w.support`, `P.first = u`, `P.last = v`, and all edges in `E_set`. -/
theorem walk_to_path_in_edgeSubgraph {G : Graph} (hG : G.IsValid) {E_set : Finset (Fin G.m)}
    {u v : ℕ} (hu : u < G.n) (w : (G.edgeSubgraph E_set).adj.Walk u v) (hw : w.IsPath) :
    ∃ P : Path,
      P.IsPathIn G {x | x < G.n} {e | ∃ h : e < G.m, ⟨e, h⟩ ∈ E_set} ∧
      P.verts = w.support ∧ P.first = u ∧ P.last = v := by
  classical
  induction w with
  | @nil u' =>
    refine ⟨⟨[u'], []⟩, ⟨by simp, by simp, rfl, fun x hx => by simp at hx; exact hx ▸ hu,
      fun ⟨i, hi⟩ => by simp at hi⟩, rfl, rfl, rfl⟩
  | @cons a b c hab rest ih =>
    have hrest_path : rest.IsPath := hw.of_cons
    have ha_not : a ∉ rest.support := by
      have hnd := hw.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    obtain ⟨hne, e, he_mem, hJ⟩ := (Graph.edgeSubgraph_adj_iff E_set a b).mp hab
    have hb_lt : b < G.n := by
      have hbe := hG _ (List.getElem_mem e.2)
      rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ hbe.2
      · exact h1 ▸ hbe.1
    obtain ⟨P_rest, hP_rest, hverts_r, hfirst_r, hlast_r⟩ := ih hb_lt hrest_path
    let P : Path := ⟨a :: P_rest.verts, e.1 :: P_rest.edges⟩
    have hEL := hP_rest.2.2.1
    refine ⟨P, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hverts_r ▸ ha_not, hP_rest.2.1⟩,
      by simp [P, hEL], fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hu
        · exact hP_rest.2.2.2.1 x hx', ?_⟩, by simp [P, hverts_r], rfl, ?_⟩
    · intro ⟨i, hi⟩
      cases i with
      | zero =>
        refine ⟨e.2, ⟨e.2, he_mem⟩, ?_⟩
        have hb0 : P_rest.verts.getD 0 0 = b := by
          cases hv : P_rest.verts with
          | nil => exact (hP_rest.1 hv).elim
          | cons y ys => simpa [Path.first, hv] using hfirst_r
        simp only [P, Fin.getElem_fin, List.getElem_cons_zero, List.getD_cons_zero,
          Nat.zero_add, List.getD_cons_succ, hb0]
        exact hJ
      | succ i' =>
        have hi' : i' < P_rest.edges.length := by simpa [P] using hi
        obtain ⟨hlt, hmem, hJ'⟩ := hP_rest.2.2.2.2 ⟨i', hi'⟩
        refine ⟨hlt, hmem, ?_⟩
        simpa [P, List.getD_cons_succ] using hJ'
    · unfold Path.last
      cases hv : P_rest.verts with
      | nil => exact (hP_rest.1 hv).elim
      | cons y ys =>
        have hlast_r' : (y :: ys).getLastD 0 = c := by simpa [Path.last, hv] using hlast_r
        simp only [P, hv, List.getLastD_eq_getLast?, List.getLast?_cons_cons]
        rwa [← List.getLastD_eq_getLast?]

/-- Conversely, every `Path` in `G` whose edges all belong to `E_set` gives a walk in
`G.edgeSubgraph E_set` from `P.first` to `P.last` with `support = P.verts`. -/
theorem path_to_walk_in_edgeSubgraph {G : Graph} {V : Set ℕ} {E_set : Finset (Fin G.m)}
    {P : Path} (hP : P.IsPathIn G V {e | ∃ h : e < G.m, ⟨e, h⟩ ∈ E_set}) :
    ∃ w : (G.edgeSubgraph E_set).adj.Walk P.first P.last, w.support = P.verts := by
  -- Induct on `P.verts.length` via subpaths `P[i .. L - 1]`.
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  have hEL := hP.2.2.1
  suffices h : ∀ d (hd : d < P.verts.length),
      ∃ w : (G.edgeSubgraph E_set).adj.Walk (P.verts[P.verts.length - 1 - d]'(by omega))
        (P.verts[P.verts.length - 1]'(by omega)),
        w.support = P.verts.drop (P.verts.length - 1 - d) by
    obtain ⟨w, hw⟩ := h (P.verts.length - 1) (by omega)
    have h0 : P.verts.length - 1 - (P.verts.length - 1) = 0 := by omega
    have hf : P.verts[P.verts.length - 1 - (P.verts.length - 1)]'(by omega) = P.first := by
      unfold Path.first
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
      simp only [Option.getD_some]; congr 1
    have hl : P.verts[P.verts.length - 1]'(by omega) = P.last := by
      unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
    refine ⟨w.copy hf hl, ?_⟩
    rw [SimpleGraph.Walk.support_copy, hw, h0, List.drop_zero]
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨SimpleGraph.Walk.nil, ?_⟩
    have hsub : P.verts.length - 1 - 0 = P.verts.length - 1 := by omega
    simp only [SimpleGraph.Walk.support_nil, hsub]
    apply List.ext_getElem
    · simp; omega
    · intro i hi _; simp [show i = 0 by simp at hi; omega]
  | succ d ih =>
    intro hd
    obtain ⟨w, hw⟩ := ih (by omega)
    let idx := P.verts.length - 1 - (d + 1)
    have hidx_e : idx < P.edges.length := by omega
    obtain ⟨hlt, ⟨_, hmem⟩, hJ⟩ := hP.2.2.2.2 ⟨idx, hidx_e⟩
    rw [List.getD_eq_getElem _ _ (by omega : idx < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : idx + 1 < P.verts.length)] at hJ
    have hidx1 : idx + 1 = P.verts.length - 1 - d := by omega
    have hge1 : P.verts[idx + 1]'(by omega) = P.verts[P.verts.length - 1 - d]'(by omega) := by congr 1
    rw [hge1] at hJ
    have hne : P.verts[idx]'(by omega) ≠ P.verts[P.verts.length - 1 - d]'(by omega) := fun heq => by
      have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq; omega
    have hadj : (G.edgeSubgraph E_set).adj.Adj (P.verts[idx]'(by omega))
        (P.verts[P.verts.length - 1 - d]'(by omega)) :=
      (Graph.edgeSubgraph_adj_iff E_set _ _).mpr ⟨hne, ⟨P.edges[idx]'hidx_e, hlt⟩, hmem, hJ⟩
    refine ⟨SimpleGraph.Walk.cons hadj w, ?_⟩
    rw [SimpleGraph.Walk.support_cons, hw, ← hidx1]
    exact List.cons_getElem_drop_succ (l := P.verts) (n := idx) (h := by omega)

/-! ## 3. Cyclic sorting of distinct society vertices in `Ω` -/

private theorem sublist_idxOf_lt {xs ys : List ℕ} (hsub : xs.Sublist ys) (hnd : ys.Nodup)
    {a b : ℕ} (ha : a < xs.length) (hb : b < xs.length) (hab : a < b) :
    ys.idxOf (xs[a]'ha) < ys.idxOf (xs[b]'hb) := by
  induction hsub generalizing a b with
  | slnil => simp at ha
  | cons y hsub ih =>
    obtain ⟨hy_not, hnd_ys⟩ := List.nodup_cons.mp hnd
    have ha_ne : y ≠ _ := fun h => hy_not (hsub.subset (h ▸ List.getElem_mem ha))
    have hb_ne : y ≠ _ := fun h => hy_not (hsub.subset (h ▸ List.getElem_mem hb))
    rw [List.idxOf_cons_ne _ ha_ne, List.idxOf_cons_ne _ hb_ne]
    exact Nat.succ_lt_succ (ih hnd_ys ha hb hab)
  | @cons_cons l₁ l₂ y hsub ih =>
    obtain ⟨hy_not, hnd_ys⟩ := List.nodup_cons.mp hnd
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        have hb' : b' < l₁.length := by simpa using hb
        have hb_ne : y ≠ l₁[b']'hb' := fun h => hy_not (hsub.subset (h ▸ List.getElem_mem hb'))
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.idxOf_cons_self,
          List.idxOf_cons_ne _ hb_ne]
        exact Nat.zero_lt_succ _
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have ha' : a' < l₁.length := by simpa using ha
        have hb' : b' < l₁.length := by simpa using hb
        have ha_ne : y ≠ l₁[a']'ha' := fun h => hy_not (hsub.subset (h ▸ List.getElem_mem ha'))
        have hb_ne : y ≠ l₁[b']'hb' := fun h => hy_not (hsub.subset (h ▸ List.getElem_mem hb'))
        simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ ha_ne, List.idxOf_cons_ne _ hb_ne]
        exact Nat.succ_lt_succ (ih hnd_ys ha' hb' (by omega))

/-- Reorder `m` distinct elements `f : Fin m → ℕ` of a `Nodup` cyclic list `Ω` in cyclic order
starting at a chosen element `c0 : Fin m`, yielding an equivalence `ord : Fin m ≃ Fin m` with:
1. `ord ⟨0, _⟩ = c0`;
2. `CyclicSublist (List.ofFn fun c => f (ord c)) Ω`;
3. For any injective `sel : Fin k → Fin m` (`0 < k`) whose image `List.ofFn (f ∘ sel)` is a
   `CyclicSublist` of `Ω`, letting `d := (ord.symm (sel ⟨0, hk⟩)).1`, the shifted positions
   `((ord.symm (sel i)).1 + m - d) % m` are strictly increasing in `i : Fin k`! -/
theorem cyclicSort_distinct {Ω : List ℕ} (hΩ : Ω.Nodup) {m : ℕ} (hm : 0 < m)
    (f : Fin m → ℕ) (hf_inj : Function.Injective f) (hf_mem : ∀ c : Fin m, f c ∈ Ω)
    (c0 : Fin m) :
    ∃ ord : Fin m ≃ Fin m,
      ord ⟨0, hm⟩ = c0 ∧
      CyclicSublist (List.ofFn fun c => f (ord c)) Ω ∧
      ∀ {k : ℕ} (hk : 0 < k) (sel : Fin k → Fin m),
        CyclicSublist (List.ofFn fun i => f (sel i)) Ω →
        let d := (ord.symm (sel ⟨0, hk⟩)).1
        ∀ i j : Fin k, i < j →
          ((ord.symm (sel i)).1 + m - d) % m < ((ord.symm (sel j)).1 + m - d) % m := by
  classical
  let rot0 := Ω.idxOf (f c0)
  let Ω' := Ω.rotate rot0
  have hΩ'_nd : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  have hΩ'_mem : ∀ c : Fin m, f c ∈ Ω' := fun c => List.mem_rotate.mpr (hf_mem c)
  -- Filter `Ω'` to the image of `f`.
  let S : Finset ℕ := Finset.univ.image f
  let L : List ℕ := Ω'.filter (fun v => decide (v ∈ S))
  have hL_sub : L.Sublist Ω' := List.filter_sublist
  have hL_nd : L.Nodup := hΩ'_nd.sublist hL_sub
  have hL_mem : ∀ v, v ∈ L ↔ ∃ c : Fin m, f c = v := by
    intro v
    simp only [L, S, List.mem_filter, decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun ⟨c, hc⟩ => ⟨hc ▸ hΩ'_mem c, c, hc⟩⟩
  have hL_len : L.length = m := by
    have hset : L.toFinset = S := by
      ext v; simp only [List.mem_toFinset, hL_mem, S, Finset.mem_image, Finset.mem_univ, true_and]
    have hc := congrArg Finset.card hset
    rw [List.toFinset_card_of_nodup hL_nd, Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hc
    exact hc
  -- `L[0] = f c0` because `Ω'[0] = f c0 ∈ S`!
  have hΩ'_pos : 0 < Ω'.length := by
    rw [List.length_rotate]
    exact List.length_pos_of_mem (hf_mem c0)
  have hΩ'_0 : Ω'[0]'hΩ'_pos = f c0 := by
    dsimp only [Ω', rot0]
    rw [List.getElem_rotate]
    have hlt : Ω.idxOf (f c0) < Ω.length := List.idxOf_lt_length_iff.mpr (hf_mem c0)
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hlt, List.getElem_idxOf]
  have hL_0 : L[0]'(by omega) = f c0 := by
    cases hΩ'_eq : Ω' with
    | nil => simp [hΩ'_eq] at hΩ'_pos
    | cons x xs =>
      have hx : x = f c0 := by simpa [hΩ'_eq] using hΩ'_0
      have hxS : x ∈ S := Finset.mem_image.mpr ⟨c0, Finset.mem_univ _, hx.symm⟩
      have hL_eq : L = x :: xs.filter (fun v => decide (v ∈ S)) := by
        simp [L, hΩ'_eq, hxS]
      simp [hL_eq, hx]
  -- Define `ordFun : Fin m → Fin m` via `f (ordFun i) = L[i]`.
  have hex : ∀ i : Fin m, ∃ c : Fin m, f c = L[i.1]'(by omega) := fun i =>
    (hL_mem _).mp (List.getElem_mem (by omega))
  let ordFun : Fin m → Fin m := fun i => (hex i).choose
  have hord_f : ∀ i : Fin m, f (ordFun i) = L[i.1]'(by omega) := fun i => (hex i).choose_spec
  have hord_inj : Function.Injective ordFun := by
    intro i j hij
    have h1 := (hord_f i).symm.trans ((congrArg f hij).trans (hord_f j))
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h1)
  let ord : Fin m ≃ Fin m := Equiv.ofBijective ordFun (Finite.injective_iff_bijective.mp hord_inj)
  have hord_apply : ∀ i : Fin m, f (ord i) = L[i.1]'(by omega) := hord_f
  have hofFn_eq : List.ofFn (fun c => f (ord c)) = L := by
    apply List.ext_getElem (by simp [hL_len])
    intro i hi _; simp [hord_apply]
  have hord0 : ord ⟨0, hm⟩ = c0 := hf_inj ((hord_apply ⟨0, hm⟩).trans hL_0)
  have hcyc_L : CyclicSublist (List.ofFn fun c => f (ord c)) Ω := by
    rw [hofFn_eq]; exact ⟨rot0, hL_sub⟩
  refine ⟨ord, hord0, hcyc_L, ?_⟩
  -- Transfer `CyclicSublist (List.ofFn (f ∘ sel)) Ω` into strict monotonicity of shifted `ord.symm ∘ sel`!
  intro k hk sel hsel d i j hij
  -- Every `f (sel t)` lies in `L`, so `List.ofFn (f ∘ sel)` is a `CyclicSublist` of `L`!
  rcases hsel with ⟨r, hr_sub⟩
  have hcyc_sel_L : CyclicSublist (List.ofFn fun t => f (sel t)) L := by
    have hrot0_lt : rot0 < Ω.length := List.idxOf_lt_length_iff.mpr (hf_mem c0)
    have hΩlen_pos : 0 < Ω.length := by omega
    let r' := (r % Ω.length + Ω.length - rot0) % Ω.length
    have hrot_eq : Ω'.rotate r' = Ω.rotate r := by
      dsimp only [Ω']
      rw [List.rotate_rotate]
      have hmod : (rot0 + r') % Ω.length = r % Ω.length := by
        dsimp only [r']
        rw [Nat.add_mod_mod]
        by_cases hle : rot0 ≤ r % Ω.length
        · have h1 : rot0 + (r % Ω.length + Ω.length - rot0) = r % Ω.length + Ω.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_mod]
        · have h1 : rot0 + (r % Ω.length + Ω.length - rot0) = r % Ω.length + Ω.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_mod]
      rw [← List.rotate_mod Ω (rot0 + r'), hmod, List.rotate_mod]
    let krot := ((Ω'.take (r' % Ω'.length)).filter (fun v => decide (v ∈ S))).length
    have hfilt_rot : (Ω'.rotate r').filter (fun v => decide (v ∈ S)) = L.rotate krot := by
      have hrm : r' % Ω'.length ≤ Ω'.length := le_of_lt (Nat.mod_lt _ hΩ'_pos)
      have hsplit : Ω' = Ω'.take (r' % Ω'.length) ++ Ω'.drop (r' % Ω'.length) := (List.take_append_drop _ _).symm
      have hrot_def : Ω'.rotate r' = Ω'.drop (r' % Ω'.length) ++ Ω'.take (r' % Ω'.length) := by
        rw [← List.rotate_mod, List.rotate_eq_drop_append_take hrm]
      rw [hrot_def, List.filter_append]
      have hL_split : L = (Ω'.take (r' % Ω'.length)).filter (fun v => decide (v ∈ S)) ++
          (Ω'.drop (r' % Ω'.length)).filter (fun v => decide (v ∈ S)) := by
        unfold L; conv_lhs => rw [hsplit]
        exact List.filter_append _ _
      have hkrot_le : krot ≤ L.length := by
        rw [hL_split, List.length_append]; exact Nat.le_add_right _ _
      rw [List.rotate_eq_drop_append_take hkrot_le]
      conv_rhs => rw [hL_split]
      dsimp only [krot]
      rw [List.drop_left, List.take_left]
    refine ⟨krot, ?_⟩
    rw [← hfilt_rot, hrot_eq]
    have hallS : ∀ v ∈ List.ofFn (fun t => f (sel t)), decide (v ∈ S) = true := by
      intro v hv
      rcases List.mem_ofFn.mp hv with ⟨t, rfl⟩
      simp [S]
    have hsub_f := hr_sub.filter (fun v => decide (v ∈ S))
    rwa [List.filter_eq_self.mpr hallS] at hsub_f
  -- Rotate `L` by `d` so `L.rotate d` starts at `f (sel 0)`!
  rcases hcyc_sel_L with ⟨rL, hrL_sub⟩
  have hpos_i : ∀ t : Fin k, (L.rotate d).idxOf (f (sel t)) = ((ord.symm (sel t)).1 + m - d) % m := by
    intro t
    have ht_mem : f (sel t) ∈ L := (hL_mem _).mpr ⟨sel t, rfl⟩
    have hidx_L : L.idxOf (f (sel t)) = (ord.symm (sel t)).1 := by
      have hget : L[(ord.symm (sel t)).1]'(by omega) = f (sel t) := by
        have := hord_apply (ord.symm (sel t))
        simpa using this.symm
      have h := List.Nodup.idxOf_getElem hL_nd (ord.symm (sel t)).1 (by omega)
      rwa [hget] at h
    rw [CyclicSublist.idxOf_rotate hL_nd d ht_mem, hidx_L, hL_len]
    have hd_lt : d < m := (ord.symm (sel ⟨0, hk⟩)).2
    rw [Nat.mod_eq_of_lt hd_lt]
    have h1 : (ord.symm (sel t)).1 + (m - d) = (ord.symm (sel t)).1 + m - d := by omega
    rw [h1]
  rw [← hpos_i i, ← hpos_i j]
  have hLr_nd : (L.rotate rL).Nodup := List.nodup_rotate.mpr hL_nd
  have hidx_lt_rL : ∀ a b : Fin k, a < b →
      (L.rotate rL).idxOf (f (sel a)) < (L.rotate rL).idxOf (f (sel b)) := by
    intro a b hab
    have h1 := sublist_idxOf_lt hrL_sub hLr_nd (a := a.1) (b := b.1) (by simp) (by simp) hab
    simpa only [List.getElem_ofFn] using h1
  have h0_pos_d : (L.rotate d).idxOf (f (sel ⟨0, hk⟩)) = 0 := by
    rw [hpos_i ⟨0, hk⟩]
    have hd_lt : d < m := (ord.symm (sel ⟨0, hk⟩)).2
    have h1 : d + m - d = m := by omega
    change (d + m - d) % m = 0
    rw [h1, Nat.mod_self]
  let p0 := (L.rotate rL).idxOf (f (sel ⟨0, hk⟩))
  have h0_mem_rL : f (sel ⟨0, hk⟩) ∈ L.rotate rL :=
    List.mem_rotate.mpr ((hL_mem _).mpr ⟨sel ⟨0, hk⟩, rfl⟩)
  have hp0_lt : p0 < m := by
    have h := List.idxOf_lt_length_iff.mpr h0_mem_rL
    rwa [List.length_rotate, hL_len] at h
  have hrot_d_eq : L.rotate d = (L.rotate rL).rotate p0 := by
    rw [List.rotate_rotate]
    have hp0_len : p0 < (L.rotate rL).length := List.idxOf_lt_length_iff.mpr h0_mem_rL
    have h1 : L[(rL + p0) % L.length]'(Nat.mod_lt _ (by omega)) = f (sel ⟨0, hk⟩) := by
      have hget : (L.rotate rL)[p0]'hp0_len = f (sel ⟨0, hk⟩) := List.getElem_idxOf hp0_len
      rw [List.getElem_rotate] at hget
      simpa [Nat.add_comm] using hget
    have h2 : L[d % L.length]'(Nat.mod_lt _ (by omega)) = f (sel ⟨0, hk⟩) := by
      have h0_mem : f (sel ⟨0, hk⟩) ∈ L.rotate d := List.mem_rotate.mpr ((hL_mem _).mpr ⟨sel ⟨0, hk⟩, rfl⟩)
      have h := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h0_mem)
      have h0' : (L.rotate d)[0]'(by rw [List.length_rotate, hL_len]; exact hm) = f (sel ⟨0, hk⟩) := by
        simpa only [h0_pos_d] using h
      simpa [List.getElem_rotate] using h0'
    have hmod_eq : d % L.length = (rL + p0) % L.length :=
      (List.Nodup.getElem_inj_iff hL_nd).mp (h2.trans h1.symm)
    rw [← List.rotate_mod L d, hmod_eq, List.rotate_mod]
  rw [hrot_d_eq]
  have hi_mem : f (sel i) ∈ L.rotate rL := List.mem_rotate.mpr ((hL_mem _).mpr ⟨sel i, rfl⟩)
  have hj_mem : f (sel j) ∈ L.rotate rL := List.mem_rotate.mpr ((hL_mem _).mpr ⟨sel j, rfl⟩)
  rw [CyclicSublist.idxOf_rotate hLr_nd p0 hi_mem, CyclicSublist.idxOf_rotate hLr_nd p0 hj_mem]
  have hlen_rL : (L.rotate rL).length = m := by rw [List.length_rotate, hL_len]
  rw [hlen_rL, Nat.mod_eq_of_lt hp0_lt]
  have hi_ge : p0 ≤ (L.rotate rL).idxOf (f (sel i)) := by
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have : i = ⟨0, hk⟩ := Fin.ext hi0; rw [this]
    · exact le_of_lt (hidx_lt_rL ⟨0, hk⟩ i hipos)
  have hij_rL : (L.rotate rL).idxOf (f (sel i)) < (L.rotate rL).idxOf (f (sel j)) := hidx_lt_rL i j hij
  have hj_lt : (L.rotate rL).idxOf (f (sel j)) < m := by
    have := List.idxOf_lt_length_iff.mpr hj_mem; rwa [hlen_rL] at this
  have hmod_i : ((L.rotate rL).idxOf (f (sel i)) + (m - p0)) % m = (L.rotate rL).idxOf (f (sel i)) - p0 := by
    have h1 : (L.rotate rL).idxOf (f (sel i)) + (m - p0) = ((L.rotate rL).idxOf (f (sel i)) - p0) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hmod_j : ((L.rotate rL).idxOf (f (sel j)) + (m - p0)) % m = (L.rotate rL).idxOf (f (sel j)) - p0 := by
    have h1 : (L.rotate rL).idxOf (f (sel j)) + (m - p0) = ((L.rotate rL).idxOf (f (sel j)) - p0) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_i, hmod_j]; omega

end

end MinorDecomp

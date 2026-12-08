module

public import MinorDecomp.Grid.WallFlat
import MinorDecomp.Wall.ElemWallSep
import MinorDecomp.Nest.GridNoCross
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Flat-wall facts of `[KKR, Section 3]` quoted in Claim 13.A

This file proves the two facts about flat walls from Kawarabayashi–Kobayashi–Reed (`[KKR, §3]`)
quoted in Section 13 ("The supplied-wall theorem") of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. **Fact 2 (`Wall.IsFlat.path_ends_per_or_brick`):**
   For any flat wall `W` of dimensions `h × r` (`3 ≤ h, 3 ≤ r`) in a valid graph `G`, any
   `W`-path `P` in `G` (distinct ends in `W`, interior and edges off `W`) has either both ends on
   `W.perimeterVerts` or both ends on a single brick of `W`.
2. **Fact 1 (`Wall.IsFlat.properSubwall_dividing` and
   `Wall.IsFlat.strictlyInteriorProperSubwall_flat_and_dividing`):**
   - Every proper subwall `W'` of a flat wall `W` is dividing (`W'.IsDividing W`, i.e., its compass
     misses `W - W'`).
   - Every *strictly interior* proper subwall `W'` of a flat wall `W` (`1 ≤ r₀`, `2 ≤ j₀`,
     `r₀ + h' ≤ h - 1`, `j₀ + 2 * r' ≤ 2 * r - 2`, matching the paper's actual call sites at) is
     both flat and dividing (`W'.IsFlat ∧ W'.IsDividing W`).
-/

namespace MinorDecomp

@[expose] public section

namespace Wall

/-- `W'` is a *strictly interior* proper subwall of `W`: a proper subwall at parity-preserving
shift `(r₀, j₀)` separated by at least one layer from all four sides of `per(W)` (`1 ≤ r₀`,
`2 ≤ j₀`, `r₀ + h' ≤ h - 1`, `j₀ + 2 * r' ≤ 2 * r - 2`). -/
def IsStrictlyInteriorProperSubwall {G : Graph} {h' r' h r : ℕ}
    (W' : Wall G h' r') (W : Wall G h r) : Prop :=
  ∃ r₀ j₀ : ℕ, r₀ % 2 = j₀ % 2 ∧
    1 ≤ r₀ ∧ 2 ≤ j₀ ∧ r₀ + h' + 1 ≤ h ∧ j₀ + 2 * r' + 2 ≤ 2 * r ∧
    (∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
      isElemWallCorner h r (r₀ + i) (j₀ + j) = false ∧
      W'.subdiv.vertMap (gridVertex (2 * r') i j) =
        W.subdiv.vertMap (gridVertex (2 * r) (r₀ + i) (j₀ + j))) ∧
    (∀ i₁ j₁ i₂ j₂, isElemWallEdge h' r' i₁ j₁ i₂ j₂ →
      W'.subdiv.edgePath s(gridVertex (2 * r') i₁ j₁, gridVertex (2 * r') i₂ j₂) =
        W.subdiv.edgePath s(gridVertex (2 * r) (r₀ + i₁) (j₀ + j₁),
          gridVertex (2 * r) (r₀ + i₂) (j₀ + j₂)))

lemma IsStrictlyInteriorProperSubwall.toIsProperSubwall {G : Graph} {h' r' h r : ℕ}
    {W' : Wall G h' r'} {W : Wall G h r} (h : W'.IsStrictlyInteriorProperSubwall W) :
    W'.IsProperSubwall W := by
  rcases h with ⟨r₀, j₀, hpar, _, _, hrh, hjr, hv, he⟩
  exact ⟨r₀, j₀, hpar, by omega, by omega, hv, he⟩

end Wall

end

/-! ## Section 3: Lifting elementary wall paths to `Wall G h r` and proving Fact 2 -/

private lemma path_first_eq_getElem_zero {P : Path} (hne : P.verts ≠ []) :
    P.first = P.verts[0]'(List.length_pos_of_ne_nil hne) := by
  rcases P with ⟨vs, es⟩
  cases vs with
  | nil => exact (hne rfl).elim
  | cons a l => rfl

private lemma path_last_eq_getElem_last {P : Path} (hne : P.verts ≠ []) :
    P.last = P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) := by
  unfold Path.last
  have hgd : ∀ l : List ℕ, (h : l ≠ []) →
      l.getLastD 0 = l[l.length - 1]'(by have := List.length_pos_of_ne_nil h; omega) := by
    intro l hl; induction l with
    | nil => exact (hl rfl).elim
    | cons z zs ih => cases zs with | nil => rfl | cons z2 zs2 => simpa [List.getLastD] using ih (List.cons_ne_nil _ _)
  exact hgd P.verts hne

private lemma path_first_mem {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts :=
  path_first_eq_getElem_zero hne ▸ List.getElem_mem _

private lemma path_last_mem {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts :=
  path_last_eq_getElem_last hne ▸ List.getElem_mem _

private lemma path_reverse_isPathIn {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) :
    let Q : Path := ⟨P.verts.reverse, P.edges.reverse⟩
    Q.IsPathIn G V E ∧ Q.verts = P.verts.reverse ∧ Q.edges = P.edges.reverse ∧
      Q.first = P.last ∧ Q.last = P.first ∧ (∀ v, v ∈ Q.inner ↔ v ∈ P.inner) := by
  intro Q
  have hneQ : Q.verts ≠ [] := List.reverse_ne_nil_iff.mpr hP.1
  have hlen : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have hlenQ : Q.edges.length + 1 = Q.verts.length := by simp [Q, hlen]
  have hfQ : Q.first = P.last := by
    rw [path_first_eq_getElem_zero hneQ, path_last_eq_getElem_last hP.1]
    simp [Q, List.getElem_reverse]
  have hlQ : Q.last = P.first := by
    rw [path_last_eq_getElem_last hneQ, path_first_eq_getElem_zero hP.1]
    simp [Q, List.getElem_reverse]
  refine ⟨⟨hneQ, List.nodup_reverse.mpr hP.2.1, hlenQ,
      fun v hv => hP.2.2.2.1 v (List.mem_reverse.mp hv), ?_⟩, rfl, rfl, hfQ, hlQ, ?_⟩
  · intro ⟨i, hi⟩
    have hiP : P.edges.length - 1 - i < P.edges.length := by simp only [Q, List.length_reverse] at hi; omega
    obtain ⟨hm, hE, hjoins⟩ := hP.2.2.2.2 ⟨P.edges.length - 1 - i, hiP⟩
    have heq_e : Q.edges[i]'hi = P.edges[P.edges.length - 1 - i]'hiP := by simp [Q, List.getElem_reverse]
    refine ⟨heq_e ▸ hm, heq_e ▸ hE, ?_⟩
    have hQv_len : Q.verts.length = P.verts.length := by simp [Q]
    have hv1 : Q.verts.getD i 0 = P.verts.getD (P.edges.length - 1 - i + 1) 0 := by
      rw [List.getD_eq_getElem _ _ (by omega : i < Q.verts.length),
          List.getD_eq_getElem _ _ (by omega : P.edges.length - 1 - i + 1 < P.verts.length)]
      simp only [Q, List.getElem_reverse]; congr 1; omega
    have hv2 : Q.verts.getD (i + 1) 0 = P.verts.getD (P.edges.length - 1 - i) 0 := by
      rw [List.getD_eq_getElem _ _ (by omega : i + 1 < Q.verts.length),
          List.getD_eq_getElem _ _ (by omega : P.edges.length - 1 - i < P.verts.length)]
      simp only [Q, List.getElem_reverse]; congr 1; omega
    have hed : G.edge ⟨Q.edges[i]'hi, heq_e ▸ hm⟩ = G.edge ⟨P.edges[P.edges.length - 1 - i]'hiP, hm⟩ := by
      congr 1; exact Fin.ext heq_e
    change Joins (G.edge ⟨Q.edges[i]'hi, heq_e ▸ hm⟩) (Q.verts.getD i 0) (Q.verts.getD (i + 1) 0)
    rw [hv1, hv2, hed]
    exact hjoins.symm
  · intro v
    have hmem_in : ∀ (R : Path), R.verts ≠ [] → R.verts.Nodup →
        (v ∈ R.inner ↔ v ∈ R.verts ∧ v ≠ R.first ∧ v ≠ R.last) := by
      intro R hne hnd
      constructor
      · intro hv
        unfold Path.inner at hv
        rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
        rw [List.length_dropLast, List.length_tail] at hk
        rw [List.getElem_dropLast, List.getElem_tail]
        refine ⟨List.getElem_mem _, ?_, ?_⟩
        · rw [path_first_eq_getElem_zero hne]; intro heq
          have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
        · rw [path_last_eq_getElem_last hne]; intro heq
          have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
      · rintro ⟨hm, hf, hl⟩
        rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hget⟩
        have hk0 : 0 < k := by
          by_contra h0
          have hk0' : k = 0 := by omega
          subst hk0'
          exact hf (hget.symm.trans (path_first_eq_getElem_zero hne).symm)
        have hkl : k + 1 < R.verts.length := by
          by_contra hge
          have hkeq : k = R.verts.length - 1 := by omega
          exact hl ((by simpa [hkeq] using hget : R.verts[R.verts.length - 1]'(by omega) = v).symm.trans
            (path_last_eq_getElem_last hne).symm)
        unfold Path.inner; rw [List.mem_iff_getElem]
        refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]
        have : k - 1 + 1 = k := by omega
        simpa [this] using hget
    rw [hmem_in Q hneQ (List.nodup_reverse.mpr hP.2.1), hmem_in P hP.1 hP.2.1, hfQ, hlQ]
    simp [Q, and_comm]

/-- Concatenate two paths `P₁` and `P₂` sharing only their junction vertex `P₁.last = P₂.first`. -/
private lemma path_concat {G : Graph} {V E : Set ℕ} {P₁ P₂ : Path}
    (hP₁ : P₁.IsPathIn G V E) (hP₂ : P₂.IsPathIn G V E)
    (hjoin : P₁.last = P₂.first)
    (hdisj : ∀ v ∈ P₁.verts, v ∈ P₂.verts → v = P₁.last) :
    let Q : Path := ⟨P₁.verts ++ P₂.verts.tail, P₁.edges ++ P₂.edges⟩
    Q.IsPathIn G V E ∧ Q.first = P₁.first ∧ Q.last = P₂.last ∧
      (∀ v, v ∈ Q.verts ↔ v ∈ P₁.verts ∨ v ∈ P₂.verts) := by
  intro Q
  have hneQ : Q.verts ≠ [] := by simp [Q, hP₁.1]
  have hlen1 := hP₁.2.2.1
  have hlen2 := hP₂.2.2.1
  have hlen1_pos : 0 < P₁.verts.length := List.length_pos_of_ne_nil hP₁.1
  have hlen2_pos : 0 < P₂.verts.length := List.length_pos_of_ne_nil hP₂.1
  have hlenQ : Q.edges.length + 1 = Q.verts.length := by
    simp only [Q, List.length_append, List.length_tail]; omega
  have hP2_cons : P₂.verts = P₂.first :: P₂.verts.tail := by
    cases hv : P₂.verts with
    | nil => exact (hP₂.1 hv).elim
    | cons a l => simp [Path.first, hv]
  have hmem_tail_ne : ∀ v ∈ P₂.verts.tail, v ≠ P₂.first := by
    intro v hv heq
    have hnd2 := hP₂.2.1
    rw [hP2_cons, List.nodup_cons] at hnd2
    exact hnd2.1 (heq ▸ hv)
  have hndQ : Q.verts.Nodup := by
    simp only [Q, List.nodup_append]
    refine ⟨hP₁.2.1, hP₂.2.1.tail, fun a ha b hb heq => ?_⟩
    subst heq
    have h1 := hdisj a ha (by rw [hP2_cons]; exact List.mem_cons_of_mem _ hb)
    exact hmem_tail_ne a hb (h1.trans hjoin)
  have hverts_iff : ∀ v, v ∈ Q.verts ↔ v ∈ P₁.verts ∨ v ∈ P₂.verts := by
    intro v; simp only [Q, List.mem_append]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by rw [hP2_cons]; exact List.mem_cons_of_mem _ h)
    · rintro (h | h)
      · exact Or.inl h
      · rw [hP2_cons, List.mem_cons] at h
        rcases h with rfl | ht
        · exact Or.inl (hjoin ▸ path_last_mem hP₁.1)
        · exact Or.inr ht
  have hfQ : Q.first = P₁.first := by
    rcases P₁ with ⟨vs1, es1⟩
    cases vs1 with
    | nil => exact (hP₁.1 rfl).elim
    | cons a l => rfl
  have hlQ : Q.last = P₂.last := by
    rw [path_last_eq_getElem_last hneQ, path_last_eq_getElem_last hP₂.1]
    by_cases ht : P₂.verts.tail = []
    · have hlen2_eq : P₂.verts.length = 1 := by
        rw [hP2_cons, ht]; rfl
      have hQeq : Q.verts = P₁.verts := by simp [Q, ht]
      have h1 : Q.verts[Q.verts.length - 1]'(by have := List.length_pos_of_ne_nil hneQ; omega) = P₁.last := by
        rw [← path_last_eq_getElem_last hneQ]; simp [Path.last, hQeq]
      rw [h1, hjoin, path_first_eq_getElem_zero hP₂.1]
      congr 1; omega
    · have hpos_t : 0 < P₂.verts.tail.length := List.length_pos_of_ne_nil ht
      have htail_len : P₂.verts.tail.length = P₂.verts.length - 1 := List.length_tail
      have hlen_app : (P₁.verts ++ P₂.verts.tail).length = P₁.verts.length + (P₂.verts.length - 1) := by
        rw [List.length_append, htail_len]
      simp only [Q]
      rw [List.getElem_append_right (by omega), List.getElem_tail]
      congr 1; omega
  refine ⟨⟨hneQ, hndQ, hlenQ, fun v hv => (hverts_iff v).mp hv |>.elim (hP₁.2.2.2.1 v) (hP₂.2.2.2.1 v), ?_⟩,
    hfQ, hlQ, hverts_iff⟩
  intro ⟨i, hi⟩
  by_cases hi1 : i < P₁.edges.length
  · obtain ⟨hm, hE, hjoins⟩ := hP₁.2.2.2.2 ⟨i, hi1⟩
    have heq_e : Q.edges[i]'hi = P₁.edges[i]'hi1 := List.getElem_append_left hi1
    have hv1 : Q.verts.getD i 0 = P₁.verts.getD i 0 := by
      rw [List.getD_eq_getElem _ _ (by omega : i < Q.verts.length),
          List.getD_eq_getElem _ _ (by omega : i < P₁.verts.length)]
      exact List.getElem_append_left (by omega)
    have hv2 : Q.verts.getD (i + 1) 0 = P₁.verts.getD (i + 1) 0 := by
      rw [List.getD_eq_getElem _ _ (by omega : i + 1 < Q.verts.length),
          List.getD_eq_getElem _ _ (by omega : i + 1 < P₁.verts.length)]
      exact List.getElem_append_left (by omega)
    refine ⟨heq_e ▸ hm, heq_e ▸ hE, ?_⟩
    have hed : G.edge ⟨Q.edges[i]'hi, heq_e ▸ hm⟩ = G.edge ⟨P₁.edges[i]'hi1, hm⟩ := by
      congr 1; exact Fin.ext heq_e
    change Joins (G.edge ⟨Q.edges[i]'hi, heq_e ▸ hm⟩) (Q.verts.getD i 0) (Q.verts.getD (i + 1) 0)
    rw [hv1, hv2, hed]; exact hjoins
  · have hi2 : i - P₁.edges.length < P₂.edges.length := by
      simp only [Q, List.length_append] at hi; omega
    obtain ⟨hm, hE, hjoins⟩ := hP₂.2.2.2.2 ⟨i - P₁.edges.length, hi2⟩
    have heq_e : Q.edges[i]'hi = P₂.edges[i - P₁.edges.length]'hi2 := List.getElem_append_right (by omega)
    have hv1 : Q.verts.getD i 0 = P₂.verts.getD (i - P₁.edges.length) 0 := by
      rw [List.getD_eq_getElem _ _ (by omega : i < Q.verts.length),
          List.getD_eq_getElem _ _ (by omega : i - P₁.edges.length < P₂.verts.length)]
      by_cases heq : i = P₁.edges.length
      · subst heq
        simp only [Nat.sub_self, Q]
        rw [List.getElem_append_left (by omega)]
        have h1 : P₁.verts[P₁.edges.length]'(by omega) = P₁.last := by
          rw [path_last_eq_getElem_last hP₁.1]; congr 1; omega
        rw [h1, hjoin, path_first_eq_getElem_zero hP₂.1]
      · simp only [Q]
        rw [List.getElem_append_right (by omega), List.getElem_tail]
        congr 1; omega
    have hv2 : Q.verts.getD (i + 1) 0 = P₂.verts.getD (i - P₁.edges.length + 1) 0 := by
      rw [List.getD_eq_getElem _ _ (by omega : i + 1 < Q.verts.length),
          List.getD_eq_getElem _ _ (by omega : i - P₁.edges.length + 1 < P₂.verts.length)]
      simp only [Q]
      rw [List.getElem_append_right (by omega), List.getElem_tail]
      congr 1; omega
    refine ⟨heq_e ▸ hm, heq_e ▸ hE, ?_⟩
    have hed : G.edge ⟨Q.edges[i]'hi, heq_e ▸ hm⟩ = G.edge ⟨P₂.edges[i - P₁.edges.length]'hi2, hm⟩ := by
      congr 1; exact Fin.ext heq_e
    change Joins (G.edge ⟨Q.edges[i]'hi, heq_e ▸ hm⟩) (Q.verts.getD i 0) (Q.verts.getD (i + 1) 0)
    rw [hv1, hv2, hed]; exact hjoins

/-- Oriented subdivision edge-path in `W` from `W.subdiv.vertMap u` to `W.subdiv.vertMap v`. -/
private lemma oriented_edgePath {G : Graph} {h r : ℕ} (W : Wall G h r)
    {u v : ℕ} (hu : u ∈ elemWallVerts h r) (hv : v ∈ elemWallVerts h r)
    (hadj : (elemWallAdj h r).Adj u v) :
    ∃ P : Path, P.IsPathIn G W.verts {e | e < G.m} ∧
      P.first = W.subdiv.vertMap u ∧ P.last = W.subdiv.vertMap v ∧
      (∀ x, x ∈ P.verts ↔ x ∈ (W.subdiv.edgePath s(u, v)).verts) ∧
      (∀ x, x ∈ P.inner ↔ x ∈ (W.subdiv.edgePath s(u, v)).inner) := by
  have hP := W.subdiv.edgePath_valid u hu v hv hadj
  have hPinW : (W.subdiv.edgePath s(u, v)).IsPathIn G W.verts {e | e < G.m} :=
    ⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, fun x hx => Or.inr ⟨u, hu, v, hv, hadj, hx⟩, hP.1.2.2.2.2⟩
  rcases hP.2 with ⟨hf, hl⟩ | ⟨hf, hl⟩
  · exact ⟨W.subdiv.edgePath s(u, v), hPinW, hf, hl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · obtain ⟨hQ, _, _, hQf, hQl, hQin⟩ := path_reverse_isPathIn hPinW
    exact ⟨⟨(W.subdiv.edgePath s(u, v)).verts.reverse, (W.subdiv.edgePath s(u, v)).edges.reverse⟩,
      hQ, hQf.trans hl, hQl.trans hf, fun x => by simp, hQin⟩

/-- Lift a simple path `p` in `(elemWallAdj h r).induce S` (`S ⊆ elemWallVerts h r`) to a `Path`
in `G` inside `W.verts` whose vertices all belong to `W.subdiv.vertMap '' S` plus internal
vertices of edge-paths whose both endpoints lie in `S`. -/
private lemma lift_elemPath {G : Graph} {h r : ℕ} (W : Wall G h r)
    {S : Set ℕ} (hS : S ⊆ elemWallVerts h r) {a b : S}
    (p : ((elemWallAdj h r).induce S).Path a b) :
    ∃ Q : Path, Q.IsPathIn G W.verts {e | e < G.m} ∧
      Q.first = W.subdiv.vertMap a.1 ∧ Q.last = W.subdiv.vertMap b.1 ∧
      ∀ x ∈ Q.verts,
        (∃ u ∈ p.1.support, x = W.subdiv.vertMap u.1) ∨
        (∃ u ∈ p.1.support, ∃ v ∈ p.1.support, (elemWallAdj h r).Adj u.1 v.1 ∧
          x ∈ (W.subdiv.edgePath s(u.1, v.1)).inner) := by
  rcases p with ⟨w, hw⟩
  induction w with
  | @nil u =>
    refine ⟨⟨[W.subdiv.vertMap u.1], []⟩,
      ⟨by simp, by simp, rfl, fun x hx => by simp at hx; subst hx; exact Or.inl ⟨u.1, hS u.2, rfl⟩,
        fun i => (Nat.not_lt_zero i.1 i.2).elim⟩,
      rfl, rfl, fun x hx => by simp at hx; exact Or.inl ⟨u, by simp, hx⟩⟩
  | @cons u v c huv rest ih =>
    have hw_nd : (SimpleGraph.Walk.cons huv rest).support.Nodup := hw.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hw_nd
    have hrest_p : rest.IsPath := SimpleGraph.Walk.IsPath.of_cons hw
    obtain ⟨Q₂, hQ₂, hQ₂f, hQ₂l, hQ₂v⟩ := ih hrest_p
    obtain ⟨Q₁, hQ₁, hQ₁f, hQ₁l, hQ₁v, hQ₁in⟩ := oriented_edgePath W (hS u.2) (hS v.2) huv
    have hdisj : ∀ x ∈ Q₁.verts, x ∈ Q₂.verts → x = Q₁.last := by
      intro x hx1 hx2
      by_contra hne
      have hx_in_or_u : x = W.subdiv.vertMap u.1 ∨ x ∈ (W.subdiv.edgePath s(u.1, v.1)).inner := by
        by_cases hxu : x = W.subdiv.vertMap u.1
        · exact Or.inl hxu
        · right
          have hP := W.subdiv.edgePath_valid u.1 (hS u.2) v.1 (hS v.2) huv
          rw [hQ₁v] at hx1
          have hne_f : x ≠ (W.subdiv.edgePath s(u.1, v.1)).first := by
            rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf]
            · exact hxu
            · exact hQ₁l ▸ hne
          have hne_l : x ≠ (W.subdiv.edgePath s(u.1, v.1)).last := by
            rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl]
            · exact hQ₁l ▸ hne
            · exact hxu
          have hmem_in : ∀ (P : Path), P.verts ≠ [] → x ∈ P.verts → x ≠ P.first → x ≠ P.last → x ∈ P.inner := by
            intro P hPne hm hf hl
            rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hget⟩
            have hk0 : 0 < k := by
              by_contra h0
              have hk0' : k = 0 := by omega
              subst hk0'
              exact hf (hget.symm.trans (path_first_eq_getElem_zero hPne).symm)
            have hkl : k + 1 < P.verts.length := by
              by_contra hge
              have hkeq : k = P.verts.length - 1 := by omega
              exact hl ((by simpa [hkeq] using hget : P.verts[P.verts.length - 1]'(by omega) = x).symm.trans
                (path_last_eq_getElem_last hPne).symm)
            unfold Path.inner; rw [List.mem_iff_getElem]
            refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
            rw [List.getElem_dropLast, List.getElem_tail]
            have : k - 1 + 1 = k := by omega
            simpa [this] using hget
          exact hmem_in _ hP.1.1 hx1 hne_f hne_l
      rcases hx_in_or_u with rfl | hx_in
      · rcases hQ₂v _ hx2 with ⟨w', hw', heq⟩ | ⟨w₁, hw₁, w₂, hw₂, hadj', hx_in'⟩
        · have huw : u.1 = w'.1 := W.subdiv.vertMap_inj u.1 (hS u.2) w'.1 (hS w'.2) heq
          exact hw_nd.1 (Subtype.ext huw ▸ hw')
        · exact W.subdiv.inner_disjoint_verts w₁.1 (hS w₁.2) w₂.1 (hS w₂.2) hadj' u.1 (hS u.2) hx_in'
      · rcases hQ₂v x hx2 with ⟨w', hw', rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, hadj', hx_in'⟩
        · exact W.subdiv.inner_disjoint_verts u.1 (hS u.2) v.1 (hS v.2) huv w'.1 (hS w'.2) hx_in
        · have hne_e : s(u.1, v.1) ≠ s(w₁.1, w₂.1) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hw_nd.1 (Subtype.ext h1 ▸ hw₁)
            · exact hw_nd.1 (Subtype.ext h1 ▸ hw₂)
          have hmem2 : x ∈ (W.subdiv.edgePath s(w₁.1, w₂.1)).verts := by
            unfold Path.inner at hx_in'
            exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hx_in')
          exact W.subdiv.edgePath_disjoint u.1 (hS u.2) v.1 (hS v.2) huv
            w₁.1 (hS w₁.2) w₂.1 (hS w₂.2) hadj' hne_e x hx_in hmem2
    obtain ⟨hQ, hQf, hQl, hQv⟩ := path_concat hQ₁ hQ₂ (hQ₁l.trans hQ₂f.symm) hdisj
    refine ⟨⟨Q₁.verts ++ Q₂.verts.tail, Q₁.edges ++ Q₂.edges⟩, hQ, hQf.trans hQ₁f, hQl.trans hQ₂l, fun x hx => ?_⟩
    rcases (hQv x).mp hx with hx1 | hx2
    · by_cases hxu : x = W.subdiv.vertMap u.1
      · exact Or.inl ⟨u, by simp, hxu⟩
      · by_cases hxv : x = W.subdiv.vertMap v.1
        · exact Or.inl ⟨v, by simp [SimpleGraph.Walk.start_mem_support], hxv⟩
        · right
          refine ⟨u, by simp, v, by simp [SimpleGraph.Walk.start_mem_support], huv, ?_⟩
          rw [hQ₁v] at hx1
          have hP := W.subdiv.edgePath_valid u.1 (hS u.2) v.1 (hS v.2) huv
          have hne_f : x ≠ (W.subdiv.edgePath s(u.1, v.1)).first := by
            rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
          have hne_l : x ≠ (W.subdiv.edgePath s(u.1, v.1)).last := by
            rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
          rcases List.mem_iff_getElem.mp hx1 with ⟨k, hk, hget⟩
          have hk0 : 0 < k := by
            by_contra h0
            have hk0' : k = 0 := by omega
            subst hk0'
            exact hne_f (hget.symm.trans (path_first_eq_getElem_zero hP.1.1).symm)
          have hkl : k + 1 < (W.subdiv.edgePath s(u.1, v.1)).verts.length := by
            by_contra hge
            have hkeq : k = (W.subdiv.edgePath s(u.1, v.1)).verts.length - 1 := by omega
            exact hne_l ((by simpa [hkeq] using hget : (W.subdiv.edgePath s(u.1, v.1)).verts[(W.subdiv.edgePath s(u.1, v.1)).verts.length - 1]'(by omega) = x).symm.trans
              (path_last_eq_getElem_last hP.1.1).symm)
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]
          have : k - 1 + 1 = k := by omega
          simpa [this] using hget
    · rcases hQ₂v x hx2 with ⟨w', hw', rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, hadj', hin'⟩
      · exact Or.inl ⟨w', by simp [hw'], rfl⟩
      · exact Or.inr ⟨w₁, by simp [hw₁], w₂, by simp [hw₂], hadj', hin'⟩

/-- Split a path `P` at an element `x ∈ P.verts` into a prefix from `P.first` to `x` and a suffix
from `x` to `P.last`. -/
private lemma path_prefix_to_mem {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) {x : ℕ} (hx : x ∈ P.verts) :
    ∃ Q : Path, Q.IsPathIn G V E ∧ Q.first = P.first ∧ Q.last = x ∧
      (∀ v ∈ Q.verts, v ∈ P.verts) ∧
      (x ≠ P.last → P.last ∉ Q.verts) := by
  rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
  let Q : Path := ⟨P.verts.take (k + 1), P.edges.take k⟩
  have hlenV : Q.verts.length = k + 1 := by simp [Q]; omega
  have hlenE : Q.edges.length = k := by simp [Q]; have := hP.2.2.1; omega
  have hneQ : Q.verts ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨Q, ⟨hneQ, hP.2.1.take, by omega, fun v hv => hP.2.2.2.1 v (List.mem_of_mem_take hv), ?_⟩,
    ?_, ?_, fun v hv => List.mem_of_mem_take hv, ?_⟩
  · intro ⟨i, hi⟩
    have hi' : i < k := hlenE ▸ hi
    have hiP : i < P.edges.length := by have := hP.2.2.1; omega
    obtain ⟨hm, hE, hjoins⟩ := hP.2.2.2.2 ⟨i, hiP⟩
    have heq_e : Q.edges[i]'hi = P.edges[i]'hiP := List.getElem_take
    have hv1 : Q.verts.getD i 0 = P.verts.getD i 0 := by
      rw [List.getD_eq_getElem _ _ (by omega : i < Q.verts.length),
          List.getD_eq_getElem _ _ (by omega : i < P.verts.length)]
      exact List.getElem_take
    have hv2 : Q.verts.getD (i + 1) 0 = P.verts.getD (i + 1) 0 := by
      rw [List.getD_eq_getElem _ _ (by omega : i + 1 < Q.verts.length),
          List.getD_eq_getElem _ _ (by omega : i + 1 < P.verts.length)]
      exact List.getElem_take
    refine ⟨heq_e ▸ hm, heq_e ▸ hE, ?_⟩
    have hed : G.edge ⟨Q.edges[i]'hi, heq_e ▸ hm⟩ = G.edge ⟨P.edges[i]'hiP, hm⟩ := by
      congr 1; exact Fin.ext heq_e
    change Joins (G.edge ⟨Q.edges[i]'hi, heq_e ▸ hm⟩) (Q.verts.getD i 0) (Q.verts.getD (i + 1) 0)
    rw [hv1, hv2, hed]; exact hjoins
  · rw [path_first_eq_getElem_zero hneQ, path_first_eq_getElem_zero hP.1]; exact List.getElem_take
  · rw [path_last_eq_getElem_last hneQ]; simp only [Q, hlenV, Nat.add_sub_cancel]; exact List.getElem_take
  · intro hne hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hget⟩
    have hj' : j ≤ k := by rw [hlenV] at hj; omega
    have hget' : P.verts[j]'(by omega) = P.verts[P.verts.length - 1]'(by omega) := by
      rw [← path_last_eq_getElem_last hP.1]; simpa [Q, List.getElem_take] using hget
    have hjlast := (List.Nodup.getElem_inj_iff hP.2.1).mp hget'
    have hkeq : k = P.verts.length - 1 := by omega
    apply hne; rw [path_last_eq_getElem_last hP.1]; congr 1

/-- Every vertex `x ∈ W.verts` has an elementary carrier `(u, v)` (`u = v` for branch vertices,
`(elemWallAdj h r).Adj u v` with `x ∈ (W.subdiv.edgePath s(u, v)).inner` for internal vertices). -/
private lemma exists_elem_carrier {G : Graph} {h r : ℕ} (W : Wall G h r) {x : ℕ}
    (hx : x ∈ W.verts) :
    ∃ u v, u ∈ elemWallVerts h r ∧ v ∈ elemWallVerts h r ∧
      ((u = v ∧ x = W.subdiv.vertMap u) ∨
       ((elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner)) := by
  rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hmem⟩
  · exact ⟨u, u, hu, hu, Or.inl ⟨rfl, rfl⟩⟩
  · by_cases hxu : x = W.subdiv.vertMap u
    · exact ⟨u, u, hu, hu, Or.inl ⟨rfl, hxu⟩⟩
    · by_cases hxv : x = W.subdiv.vertMap v
      · exact ⟨v, v, hv, hv, Or.inl ⟨rfl, hxv⟩⟩
      · refine ⟨u, v, hu, hv, Or.inr ⟨hadj, ?_⟩⟩
        have hP := W.subdiv.edgePath_valid u hu v hv hadj
        have hne_f : x ≠ (W.subdiv.edgePath s(u, v)).first := by
          rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
        have hne_l : x ≠ (W.subdiv.edgePath s(u, v)).last := by
          rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
        rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
        have hk0 : 0 < k := by
          by_contra h0
          have hk0' : k = 0 := by omega
          subst hk0'
          exact hne_f (hget.symm.trans (path_first_eq_getElem_zero hP.1.1).symm)
        have hkl : k + 1 < (W.subdiv.edgePath s(u, v)).verts.length := by
          by_contra hge
          have hkeq : k = (W.subdiv.edgePath s(u, v)).verts.length - 1 := by omega
          exact hne_l ((by simpa [hkeq] using hget : (W.subdiv.edgePath s(u, v)).verts[(W.subdiv.edgePath s(u, v)).verts.length - 1]'(by omega) = x).symm.trans
            (path_last_eq_getElem_last hP.1.1).symm)
        unfold Path.inner; rw [List.mem_iff_getElem]
        refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]
        have : k - 1 + 1 = k := by omega
        simpa [this] using hget

/-- Given a `W`-path `P` in `G` (`2 ≤ h, 2 ≤ r`) with at least one end in `W.insideVerts`, every
vertex of `P` lies in `W.compassVerts`. -/
private lemma wallPath_in_compass {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) {P : Path} (hP : W.IsWallPath P)
    (hinside : P.first ∈ W.insideVerts ∨ P.last ∈ W.insideVerts) :
    P.IsPathIn G W.compassVerts {e | e < G.m} := by
  have hper_sub := W.perimeterVerts_subset_verts hh hr
  have hwalk_from_first : ∀ (Q : Path), W.IsWallPath Q → Q.first ∈ W.insideVerts →
      ∀ v ∈ Q.verts, v ∈ W.compassVerts := by
    intro Q hQ hQf v hv
    have hnot_per : ∀ k (hk : k < Q.verts.length), k + 1 < Q.verts.length →
        Q.verts[k]'hk ∉ W.perimeterVerts := by
      intro k hk hkl hper
      by_cases hk0 : k = 0
      · subst hk0; rw [← path_first_eq_getElem_zero hQ.1.1] at hper; exact hQf.2 hper
      · have hin : Q.verts[k]'hk ∈ Q.inner := by
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]
          have : k - 1 + 1 = k := by omega
          simp [this]
        exact hQ.2.2.2.2.1 _ hin (hper_sub hper)
    have hreach_k : ∀ k (hk : k < Q.verts.length), k + 1 < Q.verts.length →
        Relation.ReflTransGen (Wall.OffPerAdj G W) Q.first (Q.verts[k]'hk) := by
      intro k
      induction k with
      | zero =>
        intro hk _
        exact (path_first_eq_getElem_zero hQ.1.1).symm ▸ Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk hkl
        have hk_lt : k < Q.verts.length := by omega
        have hprev := ih hk_lt (by omega)
        have hke : k < Q.edges.length := by have := hQ.1.2.2.1; omega
        obtain ⟨hm, _, hjoins⟩ := hQ.1.2.2.2.2 ⟨k, hke⟩
        rw [List.getD_eq_getElem _ _ hk_lt, List.getD_eq_getElem _ _ hk] at hjoins
        have hne : Q.verts[k]'hk_lt ≠ Q.verts[k + 1]'hk := fun heq => by
          have := (List.Nodup.getElem_inj_iff hQ.1.2.1).mp heq; omega
        have hadj : G.adj.Adj (Q.verts[k]'hk_lt) (Q.verts[k + 1]'hk) :=
          ⟨hne, G.edge ⟨Q.edges[k]'hke, hm⟩, List.getElem_mem hm, hjoins⟩
        exact hprev.tail ⟨hQ.1.2.2.2.1 _ (List.getElem_mem hk_lt),
          hQ.1.2.2.2.1 _ (List.getElem_mem hk), hnot_per k hk_lt (by omega),
          hnot_per (k + 1) hk hkl, hadj⟩
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    by_cases hlast : k + 1 = Q.verts.length
    · have : Q.verts[k]'hk = Q.last := by
        rw [path_last_eq_getElem_last hQ.1.1]; congr 1; omega
      rw [this]; exact W.verts_subset_compassVerts hQ.2.2.2.1
    · exact Or.inr ⟨hQ.1.2.2.2.1 _ (List.getElem_mem hk), hnot_per k hk (by omega),
        Q.first, hQf, hreach_k k hk (by omega)⟩
  refine ⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, fun v hv => ?_, hP.1.2.2.2.2⟩
  rcases hinside with hf | hl
  · exact hwalk_from_first P hP hf v hv
  · let Q : Path := ⟨P.verts.reverse, P.edges.reverse⟩
    obtain ⟨hQ, hQv, hQe, hQf, hQl, hQin⟩ := path_reverse_isPathIn hP.1
    have hQwall : W.IsWallPath Q :=
      ⟨hQ, hQf.symm ▸ hQl.symm ▸ hP.2.1.symm, hQf ▸ hP.2.2.2.1, hQl ▸ hP.2.2.1,
        fun x hx => hP.2.2.2.2.1 x ((hQin x).mp hx),
        fun e he => hP.2.2.2.2.2 e (by rw [hQe, List.mem_reverse] at he; exact he)⟩
    exact hwalk_from_first Q hQwall (hQf ▸ hl) v (by rw [hQv, List.mem_reverse]; exact hv)

/-- Truncate a walk in `G` at its first hit of a predicate `hit`, obtaining a simple path ending
at a vertex satisfying `hit` whose vertices all come from the original walk and whose non-final
vertices fail `hit`. -/
private lemma walk_prefix_first_hit {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hit : V → Prop) [DecidablePred hit] (hb : hit b) :
    ∃ (c : V) (p : G.Path a c), hit c ∧
      (∀ v ∈ p.1.support, v ∈ w.support) ∧
      (∀ v ∈ p.1.support, hit v → v = c) := by
  induction w with
  | @nil u =>
    exact ⟨u, SimpleGraph.Path.nil, hb,
      fun _ h => h, fun v hv _ => by simpa using hv⟩
  | @cons u v d huv rest ih =>
    by_cases hu : hit u
    · exact ⟨u, SimpleGraph.Path.nil, hu,
        fun x hx => by simp at hx; subst hx; simp,
        fun x hx _ => by simpa using hx⟩
    · obtain ⟨c, ⟨q, hq⟩, hc, hsub, hfirst⟩ := ih hb
      let r := (SimpleGraph.Walk.cons huv q).toPath
      refine ⟨c, r, hc, fun x hx => ?_, fun x hx hhit => ?_⟩
      · have h1 := SimpleGraph.Walk.support_toPath_subset_support (SimpleGraph.Walk.cons huv q) hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1
        rcases h1 with rfl | h2
        · simp
        · exact List.mem_cons_of_mem _ (hsub x h2)
      · have h1 := SimpleGraph.Walk.support_toPath_subset_support (SimpleGraph.Walk.cons huv q) hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1
        rcases h1 with rfl | h2
        · exact (hu hhit).elim
        · exact hfirst x h2 hhit

/-- Build a cross in `W.compassVerts` from `HasElemCrossSep h r p₁ p₂` and a `W`-path `P` in
`W.compassVerts` whose endpoints have carriers `(u₁, v₁)` (containing `p₁`) and `(u₂, v₂)`
(containing `p₂`). -/
private lemma hasCrossInCompass_of_sep {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) {P : Path} (hP_wall : W.IsWallPath P)
    (hP_comp : P.IsPathIn G W.compassVerts {e | e < G.m})
    {u₁ v₁ u₂ v₂ p₁ p₂ : ℕ}
    (hu₁ : u₁ ∈ elemWallVerts h r) (hv₁ : v₁ ∈ elemWallVerts h r)
    (hc₁ : (u₁ = v₁ ∧ P.first = W.subdiv.vertMap u₁) ∨
      ((elemWallAdj h r).Adj u₁ v₁ ∧ P.first ∈ (W.subdiv.edgePath s(u₁, v₁)).inner))
    (hu₂ : u₂ ∈ elemWallVerts h r) (hv₂ : v₂ ∈ elemWallVerts h r)
    (hc₂ : (u₂ = v₂ ∧ P.last = W.subdiv.vertMap u₂) ∨
      ((elemWallAdj h r).Adj u₂ v₂ ∧ P.last ∈ (W.subdiv.edgePath s(u₂, v₂)).inner))
    (hne_edges : u₁ ≠ v₁ → u₂ ≠ v₂ → s(u₁, v₁) ≠ s(u₂, v₂))
    (hp₁ : p₁ = u₁ ∨ p₁ = v₁) (hp₂ : p₂ = u₂ ∨ p₂ = v₂)
    (hsep : HasElemCrossSep h r p₁ p₂) :
    W.HasCrossInCompass := by
  classical
  rcases hsep with ⟨s₀, s₁, s₂, s₃, hor, S_A, S_B, S_Q, hAB, hAQ, hBQ,
    ⟨hc0_A, hp1_A, hrA⟩, ⟨hp2_B, hc2_B, hrB⟩, ⟨hc1_Q, hc3_Q, hrQ⟩⟩
  -- Restrict `S_A, S_B, S_Q` to `elemWallVerts h r` (every walk in `elemWallAdj h r` stays in it!).
  let S_A' : Set ℕ := S_A ∩ (elemWallVerts h r : Set ℕ)
  let S_B' : Set ℕ := S_B ∩ (elemWallVerts h r : Set ℕ)
  let S_Q' : Set ℕ := S_Q ∩ (elemWallVerts h r : Set ℕ)
  have hlift_walk : ∀ {S : Set ℕ} {x y : S} (hx : x.1 ∈ elemWallVerts h r) (hy : y.1 ∈ elemWallVerts h r),
      ((elemWallAdj h r).induce S).Reachable x y →
      ((elemWallAdj h r).induce (S ∩ (elemWallVerts h r : Set ℕ))).Reachable
        ⟨x.1, x.2, hx⟩ ⟨y.1, y.2, hy⟩ := by
    intro S x y hx hy ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab rest ih =>
      have hbV : b.1 ∈ elemWallVerts h r := by
        rcases hab with ⟨_, _, i2, j2, _, heqb, _, _, hi2, hj2, _, hcb, _⟩
        have h := gridVertex_mem_elemWallVerts hi2 hj2 hcb
        rwa [← heqb] at h
      have hadj' : ((elemWallAdj h r).induce (S ∩ (elemWallVerts h r : Set ℕ))).Adj
          ⟨a.1, a.2, hx⟩ ⟨b.1, b.2, hbV⟩ := hab
      exact hadj'.reachable.trans (ih hbV hy)
  have hp1V : p₁ ∈ elemWallVerts h r := hp₁.elim (fun h => h ▸ hu₁) (fun h => h ▸ hv₁)
  have hp2V : p₂ ∈ elemWallVerts h r := hp₂.elim (fun h => h ▸ hu₂) (fun h => h ▸ hv₂)
  obtain ⟨wA⟩ := hlift_walk (elemWallCorner_mem_verts hh hr s₀) hp1V hrA
  obtain ⟨wB⟩ := hlift_walk (elemWallCorner_mem_verts hh hr s₂) hp2V hrB.symm
  obtain ⟨wQ⟩ := hlift_walk (elemWallCorner_mem_verts hh hr s₁) (elemWallCorner_mem_verts hh hr s₃) hrQ
  -- Truncate `wA` at its first hit of `{u₁, v₁}` and `wB` at its first hit of `{u₂, v₂}`!
  obtain ⟨q₁, pA, hq1_hit, hpA_sub, hpA_first⟩ :=
    walk_prefix_first_hit wA (fun x : S_A' => x.1 = u₁ ∨ x.1 = v₁) hp₁
  obtain ⟨q₂, pB_rev, hq2_hit, hpB_sub, hpB_first⟩ :=
    walk_prefix_first_hit wB (fun x : S_B' => x.1 = u₂ ∨ x.1 = v₂) hp₂
  let pQ := wQ.toPath
  -- Lift `pA`, `pB_rev`, `pQ` to `W`:
  obtain ⟨LA, hLA, hLAf, hLAl, hLAv⟩ := lift_elemPath W Set.inter_subset_right pA
  obtain ⟨LB_rev, hLB_rev, hLB_revf, hLB_revl, hLB_revv⟩ := lift_elemPath W Set.inter_subset_right pB_rev
  let LB : Path := ⟨LB_rev.verts.reverse, LB_rev.edges.reverse⟩
  obtain ⟨hLB, hLBv_eq, _, hLBf, hLBl, _⟩ := path_reverse_isPathIn hLB_rev
  obtain ⟨LQ, hLQ, hLQf, hLQl, hLQv⟩ := lift_elemPath W Set.inter_subset_right pQ
  -- Helper: any two lifted paths from disjoint subsets of `elemWallVerts h r` are vertex-disjoint!
  have hdisj_lift : ∀ {T₁ T₂ : Set ℕ} (hT₁ : T₁ ⊆ elemWallVerts h r) (hT₂ : T₂ ⊆ elemWallVerts h r)
      (hdisjT : Disjoint T₁ T₂) {Q₁ Q₂ : Path}
      (hQ₁v : ∀ x ∈ Q₁.verts, (∃ u ∈ T₁, x = W.subdiv.vertMap u) ∨
        (∃ u ∈ T₁, ∃ v ∈ T₁, (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner))
      (hQ₂v : ∀ x ∈ Q₂.verts, (∃ u ∈ T₂, x = W.subdiv.vertMap u) ∨
        (∃ u ∈ T₂, ∃ v ∈ T₂, (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner)),
      ∀ x ∈ Q₁.verts, x ∉ Q₂.verts := by
    intro T₁ T₂ hT₁ hT₂ hdisjT Q₁ Q₂ hQ₁v hQ₂v x hx1 hx2
    rcases hQ₁v x hx1 with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hin⟩
    · rcases hQ₂v _ hx2 with ⟨w, hw, heq⟩ | ⟨w₁, hw₁, w₂, hw₂, hadj2, hin2⟩
      · have := W.subdiv.vertMap_inj u (hT₁ hu) w (hT₂ hw) heq
        exact Set.disjoint_left.mp hdisjT hu (this ▸ hw)
      · exact W.subdiv.inner_disjoint_verts w₁ (hT₂ hw₁) w₂ (hT₂ hw₂) hadj2 u (hT₁ hu) hin2
    · rcases hQ₂v x hx2 with ⟨w, hw, rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, hadj2, hin2⟩
      · exact W.subdiv.inner_disjoint_verts u (hT₁ hu) v (hT₁ hv) hadj w (hT₂ hw) hin
      · have hne_e : s(u, v) ≠ s(w₁, w₂) := by
          intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Set.disjoint_left.mp hdisjT hu hw₁
          · exact Set.disjoint_left.mp hdisjT hu hw₂
        have hmem2 : x ∈ (W.subdiv.edgePath s(w₁, w₂)).verts := by
          unfold Path.inner at hin2; exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hin2)
        exact W.subdiv.edgePath_disjoint u (hT₁ hu) v (hT₁ hv) hadj w₁ (hT₂ hw₁) w₂ (hT₂ hw₂)
          hadj2 hne_e x hin hmem2
  have hLA_T : ∀ x ∈ LA.verts, (∃ u ∈ S_A', x = W.subdiv.vertMap u) ∨
      (∃ u ∈ S_A', ∃ v ∈ S_A', (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner) := by
    intro x hx; rcases hLAv x hx with ⟨u, _, rfl⟩ | ⟨u, _, v, _, hadj, hin⟩
    · exact Or.inl ⟨u.1, u.2, rfl⟩
    · exact Or.inr ⟨u.1, u.2, v.1, v.2, hadj, hin⟩
  have hLB_T : ∀ x ∈ LB.verts, (∃ u ∈ S_B', x = W.subdiv.vertMap u) ∨
      (∃ u ∈ S_B', ∃ v ∈ S_B', (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner) := by
    intro x hx; rw [hLBv_eq, List.mem_reverse] at hx
    rcases hLB_revv x hx with ⟨u, _, rfl⟩ | ⟨u, _, v, _, hadj, hin⟩
    · exact Or.inl ⟨u.1, u.2, rfl⟩
    · exact Or.inr ⟨u.1, u.2, v.1, v.2, hadj, hin⟩
  have hLQ_T : ∀ x ∈ LQ.verts, (∃ u ∈ S_Q', x = W.subdiv.vertMap u) ∨
      (∃ u ∈ S_Q', ∃ v ∈ S_Q', (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner) := by
    intro x hx; rcases hLQv x hx with ⟨u, _, rfl⟩ | ⟨u, _, v, _, hadj, hin⟩
    · exact Or.inl ⟨u.1, u.2, rfl⟩
    · exact Or.inr ⟨u.1, u.2, v.1, v.2, hadj, hin⟩
  have hAB' : Disjoint S_A' S_B' := hAB.mono Set.inter_subset_left Set.inter_subset_left
  have hAQ' : Disjoint S_A' S_Q' := hAQ.mono Set.inter_subset_left Set.inter_subset_left
  have hBQ' : Disjoint S_B' S_Q' := hBQ.mono Set.inter_subset_left Set.inter_subset_left
  -- Build stub `E₁` from `W.subdiv.vertMap q₁.1` to `P.first` (all non-first vertices in `inner` of `s(u₁, v₁)`)
  have hstub1 : ∃ E₁ : Path, E₁.IsPathIn G W.verts {e | e < G.m} ∧
      E₁.first = W.subdiv.vertMap q₁.1 ∧ E₁.last = P.first ∧
      ∀ x ∈ E₁.verts, x = W.subdiv.vertMap q₁.1 ∨
        ((elemWallAdj h r).Adj u₁ v₁ ∧ x ∈ (W.subdiv.edgePath s(u₁, v₁)).inner) := by
    rcases hc₁ with ⟨rfl, hPf⟩ | ⟨hadj1, hPin1⟩
    · have hq1_eq : q₁.1 = u₁ := hq1_hit.elim id id
      refine ⟨⟨[P.first], []⟩,
        ⟨by simp, by simp, rfl, fun x hx => by simp at hx; subst hx; exact hP_wall.2.2.1,
          fun i => (Nat.not_lt_zero i.1 i.2).elim⟩,
        by change P.first = W.subdiv.vertMap q₁.1; rw [hq1_eq]; exact hPf, rfl,
        fun x hx => by simp at hx; exact Or.inl (hx.trans (hPf.trans (by rw [hq1_eq])))⟩
    · let other₁ := if q₁.1 = u₁ then v₁ else u₁
      have hsym1 : s(q₁.1, other₁) = s(u₁, v₁) := by
        rcases hq1_hit with h | h
        · simp [other₁, h]
        · have hne : u₁ ≠ v₁ := hadj1.ne
          simp [other₁, h, hne.symm, Sym2.eq_swap]
      have hothV : other₁ ∈ elemWallVerts h r := by dsimp [other₁]; split_ifs <;> assumption
      have hadj1' : (elemWallAdj h r).Adj q₁.1 other₁ := by
        rcases hq1_hit with h | h
        · simp [other₁, h]; exact hadj1
        · have hne : u₁ ≠ v₁ := hadj1.ne
          simp [other₁, h, hne.symm]; exact hadj1.symm
      obtain ⟨Ep, hEp, hEpf, hEpl, hEpv, hEpin⟩ := oriented_edgePath W q₁.2.2 hothV hadj1'
      have hPf_mem : P.first ∈ Ep.verts := by
        rw [hEpv, hsym1]; unfold Path.inner at hPin1
        exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hPin1)
      obtain ⟨E₁, hE₁, hE₁f, hE₁l, hE₁sub, hE₁notl⟩ := path_prefix_to_mem hEp hPf_mem
      have hPf_ne_l : P.first ≠ Ep.last := by
        intro heq; rw [hEpl] at heq
        exact W.subdiv.inner_disjoint_verts u₁ hu₁ v₁ hv₁ hadj1 other₁ hothV (heq ▸ hPin1)
      refine ⟨E₁, hE₁, hE₁f.trans hEpf, hE₁l, fun x hx => ?_⟩
      by_cases hxf : x = W.subdiv.vertMap q₁.1
      · exact Or.inl hxf
      · right; refine ⟨hadj1, ?_⟩
        have hxEp := hE₁sub x hx
        have hxl : x ≠ Ep.last := fun h => hE₁notl hPf_ne_l (h ▸ hx)
        have hx_in_Ep : x ∈ Ep.inner := by
          rcases List.mem_iff_getElem.mp hxEp with ⟨k, hk, hget⟩
          have hk0 : 0 < k := by
            by_contra h0
            have hk0' : k = 0 := by omega
            subst hk0'
            exact hxf (hget.symm.trans ((path_first_eq_getElem_zero hEp.1).symm.trans hEpf))
          have hkl : k + 1 < Ep.verts.length := by
            by_contra hge
            have hkeq : k = Ep.verts.length - 1 := by omega
            exact hxl ((by simpa [hkeq] using hget : Ep.verts[Ep.verts.length - 1]'(by omega) = x).symm.trans
              (path_last_eq_getElem_last hEp.1).symm)
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]
          have : k - 1 + 1 = k := by omega
          simpa [this] using hget
        rw [hEpin, hsym1] at hx_in_Ep; exact hx_in_Ep
  -- Build stub `E₂` from `P.last` to `W.subdiv.vertMap q₂.1` (all non-last vertices in `inner` of `s(u₂, v₂)`)
  have hstub2 : ∃ E₂ : Path, E₂.IsPathIn G W.verts {e | e < G.m} ∧
      E₂.first = P.last ∧ E₂.last = W.subdiv.vertMap q₂.1 ∧
      ∀ x ∈ E₂.verts, x = W.subdiv.vertMap q₂.1 ∨
        ((elemWallAdj h r).Adj u₂ v₂ ∧ x ∈ (W.subdiv.edgePath s(u₂, v₂)).inner) := by
    rcases hc₂ with ⟨rfl, hPl⟩ | ⟨hadj2, hPin2⟩
    · have hq2_eq : q₂.1 = u₂ := hq2_hit.elim id id
      refine ⟨⟨[P.last], []⟩,
        ⟨by simp, by simp, rfl, fun x hx => by simp at hx; subst hx; exact hP_wall.2.2.2.1,
          fun i => (Nat.not_lt_zero i.1 i.2).elim⟩,
        rfl, by change P.last = W.subdiv.vertMap q₂.1; rw [hq2_eq]; exact hPl,
        fun x hx => by simp at hx; exact Or.inl (hx.trans (hPl.trans (by rw [hq2_eq])))⟩
    · let other₂ := if q₂.1 = u₂ then v₂ else u₂
      have hsym2 : s(q₂.1, other₂) = s(u₂, v₂) := by
        rcases hq2_hit with h | h
        · simp [other₂, h]
        · have hne : u₂ ≠ v₂ := hadj2.ne
          simp [other₂, h, hne.symm, Sym2.eq_swap]
      have hothV : other₂ ∈ elemWallVerts h r := by dsimp [other₂]; split_ifs <;> assumption
      have hadj2' : (elemWallAdj h r).Adj q₂.1 other₂ := by
        rcases hq2_hit with h | h
        · simp [other₂, h]; exact hadj2
        · have hne : u₂ ≠ v₂ := hadj2.ne
          simp [other₂, h, hne.symm]; exact hadj2.symm
      obtain ⟨Ep, hEp, hEpf, hEpl, hEpv, hEpin⟩ := oriented_edgePath W q₂.2.2 hothV hadj2'
      have hPl_mem : P.last ∈ Ep.verts := by
        rw [hEpv, hsym2]; unfold Path.inner at hPin2
        exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hPin2)
      obtain ⟨E₂_rev, hE₂r, hE₂rf, hE₂rl, hE₂rsub, hE₂rnotl⟩ := path_prefix_to_mem hEp hPl_mem
      have hPl_ne_l : P.last ≠ Ep.last := by
        intro heq; rw [hEpl] at heq
        exact W.subdiv.inner_disjoint_verts u₂ hu₂ v₂ hv₂ hadj2 other₂ hothV (heq ▸ hPin2)
      let E₂ : Path := ⟨E₂_rev.verts.reverse, E₂_rev.edges.reverse⟩
      obtain ⟨hE₂, hE₂v, _, hE₂f, hE₂l, _⟩ := path_reverse_isPathIn hE₂r
      refine ⟨E₂, hE₂, hE₂f.trans hE₂rl, hE₂l.trans (hE₂rf.trans hEpf), fun x hx => ?_⟩
      rw [hE₂v, List.mem_reverse] at hx
      by_cases hxf : x = W.subdiv.vertMap q₂.1
      · exact Or.inl hxf
      · right; refine ⟨hadj2, ?_⟩
        have hxEp := hE₂rsub x hx
        have hxl : x ≠ Ep.last := fun h => hE₂rnotl hPl_ne_l (h ▸ hx)
        have hx_in_Ep : x ∈ Ep.inner := by
          rcases List.mem_iff_getElem.mp hxEp with ⟨k, hk, hget⟩
          have hk0 : 0 < k := by
            by_contra h0
            have hk0' : k = 0 := by omega
            subst hk0'
            exact hxf (hget.symm.trans ((path_first_eq_getElem_zero hEp.1).symm.trans hEpf))
          have hkl : k + 1 < Ep.verts.length := by
            by_contra hge
            have hkeq : k = Ep.verts.length - 1 := by omega
            exact hxl ((by simpa [hkeq] using hget : Ep.verts[Ep.verts.length - 1]'(by omega) = x).symm.trans
              (path_last_eq_getElem_last hEp.1).symm)
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]
          have : k - 1 + 1 = k := by omega
          simpa [this] using hget
        rw [hEpin, hsym2] at hx_in_Ep; exact hx_in_Ep
  obtain ⟨E₁, hE₁, hE₁f, hE₁l, hE₁v⟩ := hstub1
  obtain ⟨E₂, hE₂, hE₂f, hE₂l, hE₂v⟩ := hstub2
  -- Key non-collision facts for `s(u₁, v₁)` and `s(u₂, v₂)` against `LA, LB, LQ`:
  have hinner1_not_LA : ∀ x, (elemWallAdj h r).Adj u₁ v₁ →
      x ∈ (W.subdiv.edgePath s(u₁, v₁)).inner → x ∉ LA.verts := by
    intro x hadj1 hin1 hxLA
    rcases hLAv x hxLA with ⟨w, _, rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, hadjw, hinw⟩
    · exact W.subdiv.inner_disjoint_verts u₁ hu₁ v₁ hv₁ hadj1 w.1 w.2.2 hin1
    · have hne_s : s(u₁, v₁) ≠ s(w₁.1, w₂.1) := by
        intro heq
        have h1 : w₁.1 = u₁ ∨ w₁.1 = v₁ := by rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        have h2 : w₂.1 = u₁ ∨ w₂.1 = v₁ := by rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        have hw1q := hpA_first w₁ hw₁ h1
        have hw2q := hpA_first w₂ hw₂ h2
        exact hadjw.ne (congrArg Subtype.val (hw1q.trans hw2q.symm))
      have hmemw : x ∈ (W.subdiv.edgePath s(w₁.1, w₂.1)).verts := by
        unfold Path.inner at hinw; exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hinw)
      exact W.subdiv.edgePath_disjoint u₁ hu₁ v₁ hv₁ hadj1 w₁.1 w₁.2.2 w₂.1 w₂.2.2 hadjw hne_s x hin1 hmemw
  have hinner2_not_LB : ∀ x, (elemWallAdj h r).Adj u₂ v₂ →
      x ∈ (W.subdiv.edgePath s(u₂, v₂)).inner → x ∉ LB.verts := by
    intro x hadj2 hin2 hxLB
    rw [hLBv_eq, List.mem_reverse] at hxLB
    rcases hLB_revv x hxLB with ⟨w, _, rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, hadjw, hinw⟩
    · exact W.subdiv.inner_disjoint_verts u₂ hu₂ v₂ hv₂ hadj2 w.1 w.2.2 hin2
    · have hne_s : s(u₂, v₂) ≠ s(w₁.1, w₂.1) := by
        intro heq
        have h1 : w₁.1 = u₂ ∨ w₁.1 = v₂ := by rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        have h2 : w₂.1 = u₂ ∨ w₂.1 = v₂ := by rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        have hw1q := hpB_first w₁ hw₁ h1
        have hw2q := hpB_first w₂ hw₂ h2
        exact hadjw.ne (congrArg Subtype.val (hw1q.trans hw2q.symm))
      have hmemw : x ∈ (W.subdiv.edgePath s(w₁.1, w₂.1)).verts := by
        unfold Path.inner at hinw; exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hinw)
      exact W.subdiv.edgePath_disjoint u₂ hu₂ v₂ hv₂ hadj2 w₁.1 w₁.2.2 w₂.1 w₂.2.2 hadjw hne_s x hin2 hmemw
  have hinner1_not_disj : ∀ {T : Set ℕ}, T ⊆ elemWallVerts h r → Disjoint S_A' T →
      ∀ {Q : Path}, (∀ x ∈ Q.verts, (∃ u ∈ T, x = W.subdiv.vertMap u) ∨
        (∃ u ∈ T, ∃ v ∈ T, (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner)) →
      ∀ x, (elemWallAdj h r).Adj u₁ v₁ → x ∈ (W.subdiv.edgePath s(u₁, v₁)).inner → x ∉ Q.verts := by
    intro T hT hdisjT Q hQv x hadj1 hin1 hxQ
    rcases hQv x hxQ with ⟨w, hw, rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, hadjw, hinw⟩
    · exact W.subdiv.inner_disjoint_verts u₁ hu₁ v₁ hv₁ hadj1 w (hT hw) hin1
    · have hne_s : s(u₁, v₁) ≠ s(w₁, w₂) := by
        intro heq
        have hmem_q1 : q₁.1 ∈ T := by
          rcases hq1_hit with hq | hq <;> rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hq, h1]; exact hw₁
          · rw [hq, h1]; exact hw₂
          · rw [hq, h2]; exact hw₂
          · rw [hq, h2]; exact hw₁
        exact Set.disjoint_left.mp hdisjT q₁.2 hmem_q1
      have hmemw : x ∈ (W.subdiv.edgePath s(w₁, w₂)).verts := by
        unfold Path.inner at hinw; exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hinw)
      exact W.subdiv.edgePath_disjoint u₁ hu₁ v₁ hv₁ hadj1 w₁ (hT hw₁) w₂ (hT hw₂) hadjw hne_s x hin1 hmemw
  have hinner2_not_disj : ∀ {T : Set ℕ}, T ⊆ elemWallVerts h r → Disjoint S_B' T →
      ∀ {Q : Path}, (∀ x ∈ Q.verts, (∃ u ∈ T, x = W.subdiv.vertMap u) ∨
        (∃ u ∈ T, ∃ v ∈ T, (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner)) →
      ∀ x, (elemWallAdj h r).Adj u₂ v₂ → x ∈ (W.subdiv.edgePath s(u₂, v₂)).inner → x ∉ Q.verts := by
    intro T hT hdisjT Q hQv x hadj2 hin2 hxQ
    rcases hQv x hxQ with ⟨w, hw, rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, hadjw, hinw⟩
    · exact W.subdiv.inner_disjoint_verts u₂ hu₂ v₂ hv₂ hadj2 w (hT hw) hin2
    · have hne_s : s(u₂, v₂) ≠ s(w₁, w₂) := by
        intro heq
        have hmem_q2 : q₂.1 ∈ T := by
          rcases hq2_hit with hq | hq <;> rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hq, h1]; exact hw₁
          · rw [hq, h1]; exact hw₂
          · rw [hq, h2]; exact hw₂
          · rw [hq, h2]; exact hw₁
        exact Set.disjoint_left.mp hdisjT q₂.2 hmem_q2
      have hmemw : x ∈ (W.subdiv.edgePath s(w₁, w₂)).verts := by
        unfold Path.inner at hinw; exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hinw)
      exact W.subdiv.edgePath_disjoint u₂ hu₂ v₂ hv₂ hadj2 w₁ (hT hw₁) w₂ (hT hw₂) hadjw hne_s x hin2 hmemw
  -- Concatenate `LA ++ E₁ ++ P ++ E₂ ++ LB` inside `W.compassVerts`!
  have htoC : ∀ {R : Path}, R.IsPathIn G W.verts {e | e < G.m} →
      R.IsPathIn G W.compassVerts {e | e < G.m} := fun hR =>
    ⟨hR.1, hR.2.1, hR.2.2.1, fun v hv => W.verts_subset_compassVerts (hR.2.2.2.1 v hv), hR.2.2.2.2⟩
  -- 1. `LA` + `E₁`
  let M1 : Path := ⟨LA.verts ++ E₁.verts.tail, LA.edges ++ E₁.edges⟩
  obtain ⟨hM1, hM1f, hM1l, hM1v⟩ := path_concat (htoC hLA) (htoC hE₁) (hLAl.trans hE₁f.symm)
    (fun x hxLA hxE1 => by
      rcases hE₁v x hxE1 with rfl | ⟨hadj1, hin1⟩
      · exact hLAl.symm
      · exact (hinner1_not_LA x hadj1 hin1 hxLA).elim)
  -- 2. `E₂` + `LB`
  let M2 : Path := ⟨E₂.verts ++ LB.verts.tail, E₂.edges ++ LB.edges⟩
  obtain ⟨hM2, hM2f, hM2l, hM2v⟩ := path_concat (htoC hE₂) (htoC hLB) (hE₂l.trans (hLBf.trans hLB_revl).symm)
    (fun x hxE2 hxLB => by
      rcases hE₂v x hxE2 with rfl | ⟨hadj2, hin2⟩
      · exact hE₂l.symm
      · exact (hinner2_not_LB x hadj2 hin2 hxLB).elim)
  -- Helper: `M1` and `M2` are vertex-disjoint!
  have hM1M2_disj : ∀ x ∈ M1.verts, x ∉ M2.verts := by
    intro x hx1 hx2
    rcases (hM1v x).mp hx1 with hxLA | hxE1 <;> rcases (hM2v x).mp hx2 with hxE2 | hxLB
    · rcases hE₂v x hxE2 with rfl | ⟨hadj2, hin2⟩
      · exact hdisj_lift Set.inter_subset_right Set.inter_subset_right hAB' hLA_T hLB_T _ hxLA
          (by rw [← hLB_revl, ← hLBf]; exact path_first_mem hLB.1)
      · exact hinner2_not_disj Set.inter_subset_right hAB'.symm hLA_T x hadj2 hin2 hxLA
    · exact hdisj_lift Set.inter_subset_right Set.inter_subset_right hAB' hLA_T hLB_T x hxLA hxLB
    · rcases hE₁v x hxE1 with rfl | ⟨hadj1, hin1⟩
      · rcases hE₂v _ hxE2 with heq | ⟨hadj2, hin2⟩
        · have := W.subdiv.vertMap_inj q₁.1 q₁.2.2 q₂.1 q₂.2.2 heq
          exact Set.disjoint_left.mp hAB' q₁.2 (this ▸ q₂.2)
        · exact W.subdiv.inner_disjoint_verts u₂ hu₂ v₂ hv₂ hadj2 q₁.1 q₁.2.2 hin2
      · rcases hE₂v x hxE2 with rfl | ⟨hadj2, hin2⟩
        · exact W.subdiv.inner_disjoint_verts u₁ hu₁ v₁ hv₁ hadj1 q₂.1 q₂.2.2 hin1
        · have hmem2 : x ∈ (W.subdiv.edgePath s(u₂, v₂)).verts := by
            unfold Path.inner at hin2; exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hin2)
          exact W.subdiv.edgePath_disjoint u₁ hu₁ v₁ hv₁ hadj1 u₂ hu₂ v₂ hv₂ hadj2
            (hne_edges hadj1.ne hadj2.ne) x hin1 hmem2
    · rcases hE₁v x hxE1 with rfl | ⟨hadj1, hin1⟩
      · exact hdisj_lift Set.inter_subset_right Set.inter_subset_right hAB' hLA_T hLB_T _
          (by rw [← hLAl]; exact path_last_mem hLA.1) hxLB
      · exact hinner1_not_disj Set.inter_subset_right hAB' hLB_T x hadj1 hin1 hxLB
  -- Helper: every vertex of `M1` lies in `W.verts`, so `M1 ∩ P = {P.first}`!
  have hM1P_disj : ∀ x ∈ M1.verts, x ∈ P.verts → x = M1.last := by
    intro x hxM1 hxP
    have hxW : x ∈ W.verts := by
      rcases (hM1v x).mp hxM1 with hxLA | hxE1
      · exact hLA.2.2.2.1 x hxLA
      · exact hE₁.2.2.2.1 x hxE1
    by_contra hne
    rw [hM1l, hE₁l] at hne
    by_cases hxl : x = P.last
    · subst hxl; exact hM1M2_disj P.last hxM1 ((hM2v P.last).mpr (Or.inl (hE₂f ▸ path_first_mem hE₂.1)))
    · have hinP : x ∈ P.inner := by
        rcases List.mem_iff_getElem.mp hxP with ⟨k, hk, hget⟩
        have hk0 : 0 < k := by
          by_contra h0
          have hk0' : k = 0 := by omega
          subst hk0'
          exact hne (hget.symm.trans (path_first_eq_getElem_zero hP_wall.1.1).symm)
        have hkl : k + 1 < P.verts.length := by
          by_contra hge
          have hkeq : k = P.verts.length - 1 := by omega
          exact hxl ((by simpa [hkeq] using hget : P.verts[P.verts.length - 1]'(by omega) = x).symm.trans
            (path_last_eq_getElem_last hP_wall.1.1).symm)
        unfold Path.inner; rw [List.mem_iff_getElem]
        refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]
        have : k - 1 + 1 = k := by omega
        simpa [this] using hget
      exact hP_wall.2.2.2.2.1 x hinP hxW
  -- 3. `M1` + `P`
  let M1P : Path := ⟨M1.verts ++ P.verts.tail, M1.edges ++ P.edges⟩
  obtain ⟨hM1P, hM1Pf, hM1Pl, hM1Pv⟩ := path_concat hM1 hP_comp (hM1l.trans hE₁l) hM1P_disj
  -- 4. `M1P` + `M2`
  have hM1PM2_disj : ∀ x ∈ M1P.verts, x ∈ M2.verts → x = M1P.last := by
    intro x hx1 hx2
    rcases (hM1Pv x).mp hx1 with hxM1 | hxP
    · exact (hM1M2_disj x hxM1 hx2).elim
    · have hxW : x ∈ W.verts := by
        rcases (hM2v x).mp hx2 with hxE2 | hxLB
        · exact hE₂.2.2.2.1 x hxE2
        · exact hLB.2.2.2.1 x hxLB
      by_contra hne
      rw [hM1Pl] at hne
      by_cases hxf : x = P.first
      · subst hxf; exact hM1M2_disj P.first ((hM1v P.first).mpr (Or.inr (hE₁l ▸ path_last_mem hE₁.1))) hx2
      · have hinP : x ∈ P.inner := by
          rcases List.mem_iff_getElem.mp hxP with ⟨k, hk, hget⟩
          have hk0 : 0 < k := by
            by_contra h0
            have hk0' : k = 0 := by omega
            subst hk0'
            exact hxf (hget.symm.trans (path_first_eq_getElem_zero hP_wall.1.1).symm)
          have hkl : k + 1 < P.verts.length := by
            by_contra hge
            have hkeq : k = P.verts.length - 1 := by omega
            exact hne ((by simpa [hkeq] using hget : P.verts[P.verts.length - 1]'(by omega) = x).symm.trans
              (path_last_eq_getElem_last hP_wall.1.1).symm)
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]
          have : k - 1 + 1 = k := by omega
          simpa [this] using hget
        exact hP_wall.2.2.2.2.1 x hinP hxW
  let L_cross : Path := ⟨M1P.verts ++ M2.verts.tail, M1P.edges ++ M2.edges⟩
  obtain ⟨hLc, hLcf, hLcl, hLcv⟩ := path_concat hM1P hM2 (hM1Pl.trans (hM2f.trans hE₂f).symm) hM1PM2_disj
  -- 5. Show `L_cross` and `LQ` are vertex-disjoint!
  have hcross_disj : ∀ x ∈ L_cross.verts, x ∉ LQ.verts := by
    intro x hxL hxQ
    have hxW : x ∈ W.verts := hLQ.2.2.2.1 x hxQ
    rcases (hLcv x).mp hxL with hxM1P | hxM2
    · rcases (hM1Pv x).mp hxM1P with hxM1 | hxP
      · rcases (hM1v x).mp hxM1 with hxLA | hxE1
        · exact hdisj_lift Set.inter_subset_right Set.inter_subset_right hAQ' hLA_T hLQ_T x hxLA hxQ
        · rcases hE₁v x hxE1 with rfl | ⟨hadj1, hin1⟩
          · exact hdisj_lift Set.inter_subset_right Set.inter_subset_right hAQ' hLA_T hLQ_T _
              (by rw [← hLAl]; exact path_last_mem hLA.1) hxQ
          · exact hinner1_not_disj Set.inter_subset_right hAQ' hLQ_T x hadj1 hin1 hxQ
      · by_cases hxf : x = P.first
        · subst hxf
          have hxE1 : P.first ∈ E₁.verts := hE₁l ▸ path_last_mem hE₁.1
          rcases hE₁v P.first hxE1 with heq | ⟨hadj1, hin1⟩
          · exact hdisj_lift Set.inter_subset_right Set.inter_subset_right hAQ' hLA_T hLQ_T P.first
              (by rw [heq, ← hLAl]; exact path_last_mem hLA.1) hxQ
          · exact hinner1_not_disj Set.inter_subset_right hAQ' hLQ_T P.first hadj1 hin1 hxQ
        · by_cases hxl : x = P.last
          · subst hxl
            have hxE2 : P.last ∈ E₂.verts := hE₂f ▸ path_first_mem hE₂.1
            rcases hE₂v P.last hxE2 with heq | ⟨hadj2, hin2⟩
            · exact hdisj_lift Set.inter_subset_right Set.inter_subset_right hBQ' hLB_T hLQ_T P.last
                (by rw [heq, ← hLB_revl, ← hLBf]; exact path_first_mem hLB.1) hxQ
            · exact hinner2_not_disj Set.inter_subset_right hBQ' hLQ_T P.last hadj2 hin2 hxQ
          · have hinP : x ∈ P.inner := by
              rcases List.mem_iff_getElem.mp hxP with ⟨k, hk, hget⟩
              have hk0 : 0 < k := by
                by_contra h0
                have hk0' : k = 0 := by omega
                subst hk0'
                exact hxf (hget.symm.trans (path_first_eq_getElem_zero hP_wall.1.1).symm)
              have hkl : k + 1 < P.verts.length := by
                by_contra hge
                have hkeq : k = P.verts.length - 1 := by omega
                exact hxl ((by simpa [hkeq] using hget : P.verts[P.verts.length - 1]'(by omega) = x).symm.trans
                  (path_last_eq_getElem_last hP_wall.1.1).symm)
              unfold Path.inner; rw [List.mem_iff_getElem]
              refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
              rw [List.getElem_dropLast, List.getElem_tail]
              have : k - 1 + 1 = k := by omega
              simpa [this] using hget
            exact hP_wall.2.2.2.2.1 x hinP hxW
    · rcases (hM2v x).mp hxM2 with hxE2 | hxLB
      · rcases hE₂v x hxE2 with rfl | ⟨hadj2, hin2⟩
        · exact hdisj_lift Set.inter_subset_right Set.inter_subset_right hBQ' hLB_T hLQ_T _
            (by rw [← hLB_revl, ← hLBf]; exact path_first_mem hLB.1) hxQ
        · exact hinner2_not_disj Set.inter_subset_right hBQ' hLQ_T x hadj2 hin2 hxQ
      · exact hdisj_lift Set.inter_subset_right Set.inter_subset_right hBQ' hLB_T hLQ_T x hxLB hxQ
  -- 6. Conclude `W.HasCrossInCompass`!
  have hL_f : L_cross.first = W.corner s₀ := by
    rw [hLcf, hM1Pf, hM1f, hLAf]; rfl
  have hL_l : L_cross.last = W.corner s₂ := by
    rw [hLcl, hM2l, hLBl, hLB_revf]; rfl
  have hQ_f : LQ.first = W.corner s₁ := hLQf
  have hQ_l : LQ.last = W.corner s₃ := hLQl
  rcases hor with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨L_cross, LQ, hLc, htoC hLQ, hcross_disj, Or.inl ⟨hL_f, hL_l⟩, Or.inl ⟨hQ_f, hQ_l⟩⟩
  · exact ⟨LQ, L_cross, htoC hLQ, hLc, fun x hxQ hxL => hcross_disj x hxL hxQ,
      Or.inr ⟨hQ_f, hQ_l⟩, Or.inl ⟨hL_f, hL_l⟩⟩

/-! ## Section 4: Proof of Fact 2, Fact 1b and Fact 1a -/

public section

/-- **Fact 2 of `[KKR, Section 3]` (Section 13):**
In a valid graph `G`, if `W` is a flat `h × r`-wall (`3 ≤ h, 3 ≤ r`), then every `W`-path `P` in
`G` has either both ends on `W.perimeterVerts` or both ends on a single brick of `W`. -/
theorem Wall.IsFlat.path_ends_per_or_brick {G : Graph} (hG : G.IsValid)
    {h r : ℕ} (hh : 3 ≤ h) (hr : 3 ≤ r) {W : Wall G h r} (hflat : W.IsFlat)
    {P : Path} (hP : W.IsWallPath P) :
    (P.first ∈ W.perimeterVerts ∧ P.last ∈ W.perimeterVerts) ∨ W.OnSameBrick P.first P.last := by
  by_contra hbad
  push Not at hbad
  obtain ⟨hnot_per, hnot_br⟩ := hbad
  have hinside : P.first ∈ W.insideVerts ∨ P.last ∈ W.insideVerts := by
    by_cases hf : P.first ∈ W.perimeterVerts
    · exact Or.inr ⟨hP.2.2.2.1, fun hl => hnot_per hf hl⟩
    · exact Or.inl ⟨hP.2.2.1, hf⟩
  have hP_comp := wallPath_in_compass (by omega) (by omega) W hP hinside
  obtain ⟨u₁, v₁, hu₁, hv₁, hc₁⟩ := exists_elem_carrier W hP.2.2.1
  obtain ⟨u₂, v₂, hu₂, hv₂, hc₂⟩ := exists_elem_carrier W hP.2.2.2.1
  have he₁ : u₁ = v₁ ∨ (elemWallAdj h r).Adj u₁ v₁ := hc₁.imp And.left And.left
  have he₂ : u₂ = v₂ ∨ (elemWallAdj h r).Adj u₂ v₂ := hc₂.imp And.left And.left
  have hnot_per_e : ¬ ((u₁ ∈ elemWallOuterBoundary h r ∧ v₁ ∈ elemWallOuterBoundary h r) ∧
      (u₂ ∈ elemWallOuterBoundary h r ∧ v₂ ∈ elemWallOuterBoundary h r)) := by
    rintro ⟨⟨hu1p, hv1p⟩, ⟨hu2p, hv2p⟩⟩
    have hf_per : P.first ∈ W.perimeterVerts := by
      rcases hc₁ with ⟨_, h1⟩ | ⟨hadj1, hin1⟩
      · exact Or.inl ⟨u₁, hu1p, h1⟩
      · exact Or.inr ⟨u₁, hu1p, v₁, hv1p, hadj1, List.mem_of_mem_tail (List.mem_of_mem_dropLast hin1)⟩
    have hl_per : P.last ∈ W.perimeterVerts := by
      rcases hc₂ with ⟨_, h2⟩ | ⟨hadj2, hin2⟩
      · exact Or.inl ⟨u₂, hu2p, h2⟩
      · exact Or.inr ⟨u₂, hu2p, v₂, hv2p, hadj2, List.mem_of_mem_tail (List.mem_of_mem_dropLast hin2)⟩
    exact hnot_per hf_per hl_per
  have hnot_br_e : ¬ ∃ a b, a + 1 < h ∧ b + 1 < r ∧
      u₁ ∈ elemWallBrickVerts r a b ∧ v₁ ∈ elemWallBrickVerts r a b ∧
      u₂ ∈ elemWallBrickVerts r a b ∧ v₂ ∈ elemWallBrickVerts r a b := by
    rintro ⟨a, b, ha, hb, hu1b, hv1b, hu2b, hv2b⟩
    apply hnot_br
    refine ⟨a, b, ha, hb, ?_, ?_⟩
    · rcases hc₁ with ⟨_, h1⟩ | ⟨hadj1, hin1⟩
      · exact Or.inl ⟨u₁, hu1b, h1⟩
      · exact Or.inr ⟨u₁, hu1b, v₁, hv1b, hadj1, List.mem_of_mem_tail (List.mem_of_mem_dropLast hin1)⟩
    · rcases hc₂ with ⟨_, h2⟩ | ⟨hadj2, hin2⟩
      · exact Or.inl ⟨u₂, hu2b, h2⟩
      · exact Or.inr ⟨u₂, hu2b, v₂, hv2b, hadj2, List.mem_of_mem_tail (List.mem_of_mem_dropLast hin2)⟩
  have hne_edges : u₁ ≠ v₁ → u₂ ≠ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) := by
    intro hne1 hne2 heq
    obtain ⟨a, b, ha, hb, h1, h2⟩ := elemWallAdj_in_brick (by omega) (by omega) (he₁.resolve_left hne1)
    apply hnot_br_e
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, b, ha, hb, h1, h2, h1, h2⟩
    · exact ⟨a, b, ha, hb, h1, h2, h2, h1⟩
  obtain ⟨p₁, p₂, hp₁, hp₂, hsep⟩ := elemWall_exists_crossSep hh hr hu₁ hv₁ he₁ hu₂ hv₂ he₂ hnot_per_e hnot_br_e
  have hcross : W.HasCrossInCompass := by
    rcases hsep with hsep1 | hsep2
    · exact hasCrossInCompass_of_sep (by omega) (by omega) W hP hP_comp hu₁ hv₁ hc₁ hu₂ hv₂ hc₂
        hne_edges hp₁ hp₂ hsep1
    · let Q : Path := ⟨P.verts.reverse, P.edges.reverse⟩
      obtain ⟨hQ_comp, hQv, hQe, hQf, hQl, hQin⟩ := path_reverse_isPathIn hP_comp
      have hQ_wall : W.IsWallPath Q :=
        ⟨⟨hQ_comp.1, hQ_comp.2.1, hQ_comp.2.2.1,
            fun v hv => W.compassVerts_lt (by omega) (by omega) (hQ_comp.2.2.2.1 v hv),
            hQ_comp.2.2.2.2⟩,
          hQf.symm ▸ hQl.symm ▸ hP.2.1.symm, hQf ▸ hP.2.2.2.1, hQl ▸ hP.2.2.1,
          fun x hx => hP.2.2.2.2.1 x ((hQin x).mp hx),
          fun e he => hP.2.2.2.2.2 e (by rw [hQe, List.mem_reverse] at he; exact he)⟩
      exact hasCrossInCompass_of_sep (by omega) (by omega) W hQ_wall hQ_comp
        hu₂ hv₂ (hQf ▸ hc₂) hu₁ hv₁ (hQl ▸ hc₁)
        (fun h2 h1 heq => hne_edges h1 h2 heq.symm) hp₂ hp₁ hsep2
  exact ((W.isFlat_iff_no_cross hG (by omega) (by omega)).mp hflat) hcross

/-- No edge of `W` joins a vertex of `W'.insideVerts` to a vertex of `W.verts \ W'.verts`. -/
private lemma no_wall_edge_inside_to_outside {G : Graph} {h' r' h r : ℕ}
    (hh' : 2 ≤ h') (hr' : 2 ≤ r')
    {W' : Wall G h' r'} {W : Wall G h r} (hsub : W'.IsProperSubwall W)
    {e : ℕ} (he : e ∈ W.edges) (hlt : e < G.m) {x y : ℕ}
    (hjoins : Joins (G.edge ⟨e, hlt⟩) x y)
    (hx : x ∈ W'.insideVerts) (hy : y ∈ W.verts \ W'.verts) : False := by
  rcases he with ⟨u, hu, v, hv, hadj, heP⟩
  have hP := W.subdiv.edgePath_valid u hu v hv hadj
  rcases List.mem_iff_getElem.mp heP with ⟨k, hk, hkeq⟩
  obtain ⟨hm, _, hjk⟩ := hP.1.2.2.2.2 ⟨k, hk⟩
  simp only [Fin.getElem_fin] at hjk
  have hed_eq : G.edge ⟨e, hlt⟩ = G.edge ⟨(W.subdiv.edgePath s(u, v)).edges[k]'hk, hm⟩ := by
    congr 1; exact Fin.ext hkeq.symm
  rw [hed_eq] at hjoins
  have hvk1 : (W.subdiv.edgePath s(u, v)).verts.getD k 0 ∈ (W.subdiv.edgePath s(u, v)).verts := by
    have hk' : k < (W.subdiv.edgePath s(u, v)).verts.length := by have := hP.1.2.2.1; omega
    rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
  have hvk2 : (W.subdiv.edgePath s(u, v)).verts.getD (k + 1) 0 ∈ (W.subdiv.edgePath s(u, v)).verts := by
    have hk' : k + 1 < (W.subdiv.edgePath s(u, v)).verts.length := by have := hP.1.2.2.1; omega
    rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk'
  have hxy_on_P : x ∈ (W.subdiv.edgePath s(u, v)).verts ∧ y ∈ (W.subdiv.edgePath s(u, v)).verts := by
    rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjk with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨by rw [← h1, h3]; exact hvk1, by rw [← h2, h4]; exact hvk2⟩
    · exact ⟨by rw [← h1, h3]; exact hvk2, by rw [← h2, h4]; exact hvk1⟩
    · exact ⟨by rw [← h2, h4]; exact hvk2, by rw [← h1, h3]; exact hvk1⟩
    · exact ⟨by rw [← h2, h4]; exact hvk1, by rw [← h1, h3]; exact hvk2⟩
  have hhr : 2 ≤ h ∧ 2 ≤ r := by rcases hsub with ⟨r₀, j₀, _, hrh, hjr, _, _⟩; omega
  obtain ⟨a, b, ha, hb, h1b, h2b⟩ := elemWallAdj_in_brick hhr.1 hhr.2 hadj
  have hx_br : x ∈ W.brickVerts a b := Or.inr ⟨u, h1b, v, h2b, hadj, hxy_on_P.1⟩
  have hy_br : y ∈ W.brickVerts a b := Or.inr ⟨u, h1b, v, h2b, hadj, hxy_on_P.2⟩
  exact hy.2 (hsub.brick_subset_of_inter_inside hh' hr' ha hb hx hx_br hy_br)

/-- **Fact 1b of `[KKR, Section 3]` (Section 13):**
Every proper subwall `W'` of a flat wall `W` is dividing in `G` (its compass misses `W - W'`). -/
theorem Wall.IsFlat.properSubwall_dividing {G : Graph} (hG : G.IsValid)
    {h' r' h r : ℕ} (hh' : 3 ≤ h') (hr' : 3 ≤ r') (hh : 3 ≤ h) (hr : 3 ≤ r)
    {W' : Wall G h' r'} {W : Wall G h r} (hflat : W.IsFlat) (hsub : W'.IsProperSubwall W) :
    W'.IsDividing W := by
  refine ⟨hsub, ?_⟩
  rw [Set.disjoint_left]
  intro x hx_comp hx_out
  rcases hx_comp with hx_per' | ⟨hx_lt, hx_nper', u₀, hu₀, hreach⟩
  · exact hx_out.2 (W'.perimeterVerts_subset_verts (by omega) (by omega) hx_per')
  · -- Extract a shortest `OffPerAdj G W'`-chain from `W'.insideVerts` to `W.verts \ W'.verts`
    -- (using a `SimpleGraph.Walk.toPath` on `G.adj.induce {v | v < G.n ∧ v ∉ W'.perimeterVerts}`).
    let U : Set ℕ := {v | v < G.n ∧ v ∉ W'.perimeterVerts}
    have hreach_U_aux : ∀ y, Relation.ReflTransGen (Wall.OffPerAdj G W') u₀ y →
        ∀ (hy1 : y < G.n) (hy2 : y ∉ W'.perimeterVerts),
        (G.adj.induce U).Reachable ⟨u₀, W'.verts_lt hu₀.1, hu₀.2⟩ ⟨y, hy1, hy2⟩ := by
      intro y hr
      induction hr with
      | refl => intro _ _; exact SimpleGraph.Reachable.refl _
      | @tail a b _ hstep ih =>
        intro _ _
        exact (ih hstep.1 hstep.2.2.1).trans (SimpleGraph.Adj.reachable hstep.2.2.2.2)
    have hreach_U := hreach_U_aux x hreach hx_lt hx_nper'
    obtain ⟨w⟩ := hreach_U
    let p := w.toPath
    let vs : List ℕ := p.1.support.map Subtype.val
    have hvs_ne : vs ≠ [] := fun h => p.1.support_ne_nil (List.map_eq_nil_iff.mp h)
    have hvs_nd : vs.Nodup := p.2.support_nodup.map Subtype.val_injective
    have hvs_first : vs[0]'(List.length_pos_of_ne_nil hvs_ne) = u₀ := by simp [vs]
    have hvs_last : vs[vs.length - 1]'(by have := List.length_pos_of_ne_nil hvs_ne; omega) = x := by
      have hlen : vs.length = p.1.support.length := List.length_map _
      have hlen_pos : 0 < p.1.support.length := List.length_pos_of_ne_nil p.1.support_ne_nil
      simp only [vs, List.getElem_map]
      have hgl := p.1.getLast_support
      rw [List.getLast_eq_getElem] at hgl
      have heq : p.1.support[vs.length - 1]'(by omega) = p.1.support[p.1.support.length - 1]'(by omega) := by
        congr 1; omega
      rw [heq, hgl]
    have hvs_not_per' : ∀ k (hk : k < vs.length), vs[k]'hk ∉ W'.perimeterVerts := by
      intro k hk; simp only [vs, List.getElem_map]; exact (p.1.support[k]'(by simpa [vs] using hk)).2.2
    have hvs_lt : ∀ k (hk : k < vs.length), vs[k]'hk < G.n := by
      intro k hk; simp only [vs, List.getElem_map]; exact (p.1.support[k]'(by simpa [vs] using hk)).2.1
    have hwalk_adj : ∀ {V' : Type} {H' : SimpleGraph V'} {a' b' : V'} (ww : H'.Walk a' b')
        (k : ℕ) (hk : k + 1 < ww.support.length),
        H'.Adj (ww.support[k]'(by omega)) (ww.support[k + 1]'hk) := by
      intro V' H' a' b' ww
      induction ww with
      | nil => intro k hk; simp at hk
      | @cons u v d huv rest ih =>
        intro k hk
        cases k with
        | zero =>
          simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
          simpa using huv
        | succ k' =>
          simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
          exact ih k' (by simpa using hk)
    have hvs_adj : ∀ k (hk : k + 1 < vs.length), G.adj.Adj (vs[k]'(by omega)) (vs[k + 1]'hk) := by
      intro k hk
      simp only [vs, List.getElem_map]
      have hlt : k + 1 < p.1.support.length := by simpa [vs] using hk
      exact hwalk_adj p.1 k hlt
    -- Find the largest index `iMax < vs.length` with `vs[iMax] ∈ W'.insideVerts`:
    classical
    have hex_iMax : ∃ iMax : Fin vs.length, vs[iMax.1]'iMax.2 ∈ W'.insideVerts ∧
        ∀ k : Fin vs.length, vs[k.1]'k.2 ∈ W'.insideVerts → k.1 ≤ iMax.1 := by
      let S_in : Finset (Fin vs.length) := Finset.univ.filter fun i => vs[i.1]'i.2 ∈ W'.insideVerts
      have hSin_ne : S_in.Nonempty :=
        ⟨⟨0, List.length_pos_of_ne_nil hvs_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvs_first ▸ hu₀⟩⟩
      exact ⟨S_in.max' hSin_ne, (Finset.mem_filter.mp (Finset.max'_mem S_in hSin_ne)).2,
        fun k hk => Finset.le_max' S_in k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)⟩
    obtain ⟨iMax, hiMax_in, hiMax_max⟩ := hex_iMax
    have hiMax_lt_last : iMax.1 < vs.length - 1 := by
      by_contra hge
      have heq : iMax.1 = vs.length - 1 := by have := iMax.2; omega
      have hget : vs[vs.length - 1]'(by have := List.length_pos_of_ne_nil hvs_ne; omega) = vs[iMax.1]'iMax.2 := by
        congr 1; exact heq.symm
      have hxin : x ∈ W'.insideVerts := by rw [← hvs_last, hget]; exact hiMax_in
      exact hx_out.2 hxin.1
    -- Find the smallest index `jMin > iMax` with `vs[jMin] ∈ W.verts`:
    have hex_jMin : ∃ jMin : Fin vs.length, iMax.1 < jMin.1 ∧ vs[jMin.1]'jMin.2 ∈ W.verts ∧
        ∀ k : Fin vs.length, iMax.1 < k.1 → vs[k.1]'k.2 ∈ W.verts → jMin.1 ≤ k.1 := by
      let S_after : Finset (Fin vs.length) := Finset.univ.filter fun j => iMax.1 < j.1 ∧ vs[j.1]'j.2 ∈ W.verts
      have hSaft_ne : S_after.Nonempty :=
        ⟨⟨vs.length - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiMax_lt_last, hvs_last ▸ hx_out.1⟩⟩
      have hm := (Finset.mem_filter.mp (Finset.min'_mem S_after hSaft_ne)).2
      exact ⟨S_after.min' hSaft_ne, hm.1, hm.2,
        fun k hk1 hk2 => Finset.min'_le S_after k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hk2⟩)⟩
    obtain ⟨jMin, hjMin_gt, hjMin_W, hjMin_min⟩ := hex_jMin
    have hjMin_out : vs[jMin.1]'jMin.2 ∈ W.verts \ W'.verts := by
      refine ⟨hjMin_W, fun hW' => ?_⟩
      have hin' : vs[jMin.1]'jMin.2 ∈ W'.insideVerts := ⟨hW', hvs_not_per' jMin.1 jMin.2⟩
      have hle := hiMax_max jMin hin'
      omega
    -- Slice `vs` from `iMax` to `jMin` and build a `Path` `Q`!
    let sliceV : List ℕ := (vs.drop iMax.1).take (jMin.1 - iMax.1 + 1)
    have hslice_len : sliceV.length = jMin.1 - iMax.1 + 1 := by
      have := jMin.2; simp only [sliceV, List.length_take, List.length_drop]; omega
    have hslice_get : ∀ t (ht : t < sliceV.length), sliceV[t]'ht = vs[iMax.1 + t]'(by have := jMin.2; omega) := by
      intro t ht; simp only [sliceV, List.getElem_take, List.getElem_drop]
    have hstep_e : ∀ t : Fin (jMin.1 - iMax.1),
        ∃ e : ℕ, ∃ hm : e < G.m, Joins (G.edge ⟨e, hm⟩) (sliceV.getD t.1 0) (sliceV.getD (t.1 + 1) 0) := by
      intro ⟨t, ht⟩
      have hadj := hvs_adj (iMax.1 + t) (by have := jMin.2; omega)
      rcases hadj with ⟨_, ed, hed, hjoins⟩
      obtain ⟨e, he, heq⟩ := List.mem_iff_getElem.mp hed
      refine ⟨e, he, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega : t < sliceV.length),
          List.getD_eq_getElem _ _ (by omega : t + 1 < sliceV.length),
          hslice_get t (by omega), hslice_get (t + 1) (by omega)]
      have hv_eq : vs[iMax.1 + (t + 1)]'(by have := jMin.2; omega) =
          vs[iMax.1 + t + 1]'(by have := jMin.2; omega) := by congr 1
      rw [hv_eq]; change Joins (G.edges[e]'he) _ _; rw [heq]; exact hjoins
    choose ef hef_lt hef_joins using hstep_e
    have hexQ : ∃ Q : Path, Q.verts = sliceV ∧ Q.edges.length = jMin.1 - iMax.1 ∧
        Q.IsPathIn G {v | v < G.n} {e | e < G.m} := by
      let Q₀ : Path := ⟨sliceV, List.ofFn ef⟩
      have hQ₀ne : Q₀.verts ≠ [] := List.ne_nil_of_length_pos (by change sliceV.length > 0; omega)
      refine ⟨Q₀, rfl, List.length_ofFn, hQ₀ne,
        (hvs_nd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _),
        by change (List.ofFn ef).length + 1 = sliceV.length; rw [List.length_ofFn, hslice_len], ?_, ?_⟩
      · intro v hv
        rcases List.mem_iff_getElem.mp hv with ⟨t, ht, rfl⟩
        rw [hslice_get t ht]; exact hvs_lt _ _
      · intro ⟨t, ht⟩
        have ht' : t < jMin.1 - iMax.1 := by simpa [Q₀] using ht
        have hidx : Q₀.edges[t]'ht = ef ⟨t, ht'⟩ := by change (List.ofFn ef)[t]'ht = _; exact List.getElem_ofFn _
        have hlt_t : Q₀.edges[t]'ht < G.m := by rw [hidx]; exact hef_lt ⟨t, ht'⟩
        refine ⟨hlt_t, hlt_t, ?_⟩
        have hed : G.edge ⟨Q₀.edges[t]'ht, hlt_t⟩ = G.edge ⟨ef ⟨t, ht'⟩, hef_lt ⟨t, ht'⟩⟩ := by
          congr 1; exact Fin.ext hidx
        change Joins (G.edge ⟨Q₀.edges[t]'ht, hlt_t⟩) (sliceV.getD t 0) (sliceV.getD (t + 1) 0)
        rw [hed]; exact hef_joins ⟨t, ht'⟩
    obtain ⟨Q, hQv, hQe_len, hQ_path⟩ := hexQ
    have hQne : Q.verts ≠ [] := hQ_path.1
    have hQf : Q.first = vs[iMax.1]'iMax.2 := by
      have h0 : Q.verts[0]'(List.length_pos_of_ne_nil hQne) = sliceV[0]'(by omega) := by
        simp [hQv]
      rw [path_first_eq_getElem_zero hQne, h0, hslice_get 0 (by omega)]; simp
    have hQl : Q.last = vs[jMin.1]'jMin.2 := by
      have hlast_eq : Q.verts[Q.verts.length - 1]'(by have := List.length_pos_of_ne_nil hQne; omega) =
          sliceV[jMin.1 - iMax.1]'(by omega) := by
        simp [hQv, hslice_len]
      rw [path_last_eq_getElem_last hQne, hlast_eq, hslice_get (jMin.1 - iMax.1) (by omega)]
      congr 1; omega
    have hQ_inner_notW : ∀ v ∈ Q.inner, v ∉ W.verts := by
      intro v hv hvW
      unfold Path.inner at hv
      rw [hQv] at hv
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, hget⟩
      rw [List.length_dropLast, List.length_tail, hslice_len] at hk
      rw [List.getElem_dropLast, List.getElem_tail, hslice_get (k + 1) (by omega)] at hget
      have hjm := jMin.2
      have hle := hjMin_min ⟨iMax.1 + (k + 1), by omega⟩ (by dsimp; omega) (hget ▸ hvW)
      dsimp at hle; omega
    have hQ_edges_notW : ∀ e ∈ Q.edges, e ∉ W.edges := by
      intro e he heW
      rcases List.mem_iff_getElem.mp he with ⟨t, ht, rfl⟩
      have ht' : t < jMin.1 - iMax.1 := hQe_len ▸ ht
      obtain ⟨hm, _, hjoins⟩ := hQ_path.2.2.2.2 ⟨t, ht⟩
      have ht1 : Q.verts.getD t 0 = vs[iMax.1 + t]'(by have := jMin.2; omega) := by
        rw [hQv, List.getD_eq_getElem _ _ (by omega : t < sliceV.length)]
        exact hslice_get t (by omega)
      have ht2 : Q.verts.getD (t + 1) 0 = vs[iMax.1 + (t + 1)]'(by have := jMin.2; omega) := by
        rw [hQv, List.getD_eq_getElem _ _ (by omega : t + 1 < sliceV.length)]
        exact hslice_get (t + 1) (by omega)
      simp only [Fin.getElem_fin] at hjoins
      rw [ht1, ht2] at hjoins
      have hbothW : vs[iMax.1 + t]'(by have := jMin.2; omega) ∈ W.verts ∧
          vs[iMax.1 + (t + 1)]'(by have := jMin.2; omega) ∈ W.verts := by
        rcases heW with ⟨u, hu, v, hv, hadj, heP⟩
        have hP := W.subdiv.edgePath_valid u hu v hv hadj
        rcases List.mem_iff_getElem.mp heP with ⟨k, hk, hkeq⟩
        obtain ⟨hm', _, hjk⟩ := hP.1.2.2.2.2 ⟨k, hk⟩
        simp only [Fin.getElem_fin] at hjk
        have hed_eq : G.edge ⟨Q.edges[t]'ht, hm⟩ = G.edge ⟨(W.subdiv.edgePath s(u, v)).edges[k]'hk, hm'⟩ := by
          congr 1; exact Fin.ext hkeq.symm
        rw [hed_eq] at hjoins
        have h1 : (W.subdiv.edgePath s(u, v)).verts.getD k 0 ∈ W.verts := by
          have hk' : k < (W.subdiv.edgePath s(u, v)).verts.length := by have := hP.1.2.2.1; omega
          rw [List.getD_eq_getElem _ _ hk']; exact Or.inr ⟨u, hu, v, hv, hadj, List.getElem_mem hk'⟩
        have h2 : (W.subdiv.edgePath s(u, v)).verts.getD (k + 1) 0 ∈ W.verts := by
          have hk' : k + 1 < (W.subdiv.edgePath s(u, v)).verts.length := by have := hP.1.2.2.1; omega
          rw [List.getD_eq_getElem _ _ hk']; exact Or.inr ⟨u, hu, v, hv, hadj, List.getElem_mem hk'⟩
        rcases hjoins with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hjk with ⟨c, d⟩ | ⟨c, d⟩
        · exact ⟨by rw [← a, c]; exact h1, by rw [← b, d]; exact h2⟩
        · exact ⟨by rw [← a, c]; exact h2, by rw [← b, d]; exact h1⟩
        · exact ⟨by rw [← b, d]; exact h2, by rw [← a, c]; exact h1⟩
        · exact ⟨by rw [← b, d]; exact h1, by rw [← a, c]; exact h2⟩
      by_cases hlen1 : jMin.1 - iMax.1 = 1
      · have ht0 : t = 0 := by omega
        subst ht0
        have heq1 : vs[iMax.1 + 0]'(by have := jMin.2; omega) = vs[iMax.1]'iMax.2 := by congr 1
        have heq2 : vs[iMax.1 + (0 + 1)]'(by have := jMin.2; omega) = vs[jMin.1]'jMin.2 := by congr 1; omega
        rw [heq1, heq2] at hjoins
        exact no_wall_edge_inside_to_outside (by omega) (by omega) hsub heW hm hjoins hiMax_in hjMin_out
      · by_cases ht0 : t = 0
        · subst ht0
          have hin : vs[iMax.1 + 1]'(by have := jMin.2; omega) ∈ Q.inner := by
            unfold Path.inner; rw [hQv, List.mem_iff_getElem]
            refine ⟨0, by rw [List.length_dropLast, List.length_tail, hslice_len]; omega, ?_⟩
            rw [List.getElem_dropLast, List.getElem_tail]; exact hslice_get 1 (by omega)
          exact hQ_inner_notW _ hin hbothW.2
        · have hin : vs[iMax.1 + t]'(by have := jMin.2; omega) ∈ Q.inner := by
            unfold Path.inner; rw [hQv, List.mem_iff_getElem]
            refine ⟨t - 1, by rw [List.length_dropLast, List.length_tail, hslice_len]; omega, ?_⟩
            rw [List.getElem_dropLast, List.getElem_tail, hslice_get (t - 1 + 1) (by omega)]
            congr 1; omega
          exact hQ_inner_notW _ hin hbothW.1
    have hQ_wall : W.IsWallPath Q :=
      ⟨hQ_path, by rw [hQf, hQl]; intro heq; have := (List.Nodup.getElem_inj_iff hvs_nd).mp heq; omega,
        hQf ▸ hsub.verts_subset hiMax_in.1, hQl ▸ hjMin_W, hQ_inner_notW, hQ_edges_notW⟩
    -- Apply Fact 2 to `Q`!
    rcases hflat.path_ends_per_or_brick hG hh hr hQ_wall with ⟨hf_per, _⟩ | ⟨a, b, ha, hb, hf_br, hl_br⟩
    · rw [hQf] at hf_per
      exact (hsub.insideVerts_subset (by omega) (by omega) (by omega) (by omega) hiMax_in).2 hf_per
    · rw [hQf] at hf_br; rw [hQl] at hl_br
      exact hjMin_out.2 (hsub.brick_subset_of_inter_inside (by omega) (by omega) ha hb hiMax_in hf_br hl_br)

/-- Four pairwise disjoint elementary quadrant sets `T₀, T₁, T₂, T₃ ⊆ elemWallVerts h r` linking
the four corners of the outer `h × r` wall to the four shifted corners of a strictly interior
`h' × r'` subwall at `(r₀, j₀)`, meeting the shifted subwall rectangle only at those four corners. -/
private lemma elemWall_four_corner_quadrants {h' r' h r r₀ j₀ : ℕ}
    (hh' : 3 ≤ h') (hr' : 3 ≤ r') (hh : 3 ≤ h) (hr : 3 ≤ r)
    (hr0 : 1 ≤ r₀) (hj0 : 2 ≤ j₀) (hrh : r₀ + h' + 1 ≤ h) (hjr : j₀ + 2 * r' + 2 ≤ 2 * r) :
    let j₂' := j₀ + (if h' % 2 = 0 then 2 * r' - 2 else 2 * r' - 1)
    let j₃' := j₀ + (if h' % 2 = 0 then 0 else 1)
    let c'0 := gridVertex (2 * r) r₀ j₀
    let c'1 := gridVertex (2 * r) r₀ (j₀ + 2 * r' - 2)
    let c'2 := gridVertex (2 * r) (r₀ + h' - 1) j₂'
    let c'3 := gridVertex (2 * r) (r₀ + h' - 1) j₃'
    ∃ T₀ T₁ T₂ T₃ : Set ℕ,
      T₀ ⊆ elemWallVerts h r ∧ T₁ ⊆ elemWallVerts h r ∧
      T₂ ⊆ elemWallVerts h r ∧ T₃ ⊆ elemWallVerts h r ∧
      Disjoint T₀ T₁ ∧ Disjoint T₀ T₂ ∧ Disjoint T₀ T₃ ∧
      Disjoint T₁ T₂ ∧ Disjoint T₁ T₃ ∧ Disjoint T₂ T₃ ∧
      (∃ hc0 : elemWallCorner h r 0 ∈ T₀, ∃ hc'0 : c'0 ∈ T₀,
        ((elemWallAdj h r).induce T₀).Reachable ⟨elemWallCorner h r 0, hc0⟩ ⟨c'0, hc'0⟩) ∧
      (∃ hc1 : elemWallCorner h r 1 ∈ T₁, ∃ hc'1 : c'1 ∈ T₁,
        ((elemWallAdj h r).induce T₁).Reachable ⟨elemWallCorner h r 1, hc1⟩ ⟨c'1, hc'1⟩) ∧
      (∃ hc'2 : c'2 ∈ T₂, ∃ hc2 : elemWallCorner h r 2 ∈ T₂,
        ((elemWallAdj h r).induce T₂).Reachable ⟨c'2, hc'2⟩ ⟨elemWallCorner h r 2, hc2⟩) ∧
      (∃ hc'3 : c'3 ∈ T₃, ∃ hc3 : elemWallCorner h r 3 ∈ T₃,
        ((elemWallAdj h r).induce T₃).Reachable ⟨c'3, hc'3⟩ ⟨elemWallCorner h r 3, hc3⟩) ∧
      (∀ u ∈ T₀, u ≠ c'0 → ∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
        u ≠ gridVertex (2 * r) (r₀ + i) (j₀ + j)) ∧
      (∀ u ∈ T₁, u ≠ c'1 → ∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
        u ≠ gridVertex (2 * r) (r₀ + i) (j₀ + j)) ∧
      (∀ u ∈ T₂, u ≠ c'2 → ∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
        u ≠ gridVertex (2 * r) (r₀ + i) (j₀ + j)) ∧
      (∀ u ∈ T₃, u ≠ c'3 → ∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
        u ≠ gridVertex (2 * r) (r₀ + i) (j₀ + j)) := by
  intro j₂' j₃' c'0 c'1 c'2 c'3
  let T₀ : Set ℕ := {v | v ∈ elemWallVerts h r ∧ ∃ i j, v = gridVertex (2 * r) i j ∧ j < 2 * r ∧
    ((i < r₀ ∧ j ≤ 1) ∨ (i = r₀ ∧ j ≤ j₀))}
  let T₁ : Set ℕ := {v | v ∈ elemWallVerts h r ∧ ∃ i j, v = gridVertex (2 * r) i j ∧ j < 2 * r ∧
    ((i < r₀ ∧ 2 * r - 2 ≤ j) ∨ (i = r₀ ∧ j₀ + 2 * r' - 2 ≤ j))}
  let T₂ : Set ℕ := {v | v ∈ elemWallVerts h r ∧ ∃ i j, v = gridVertex (2 * r) i j ∧ j < 2 * r ∧
    ((r₀ + h' - 1 < i ∧ 2 * r - 2 ≤ j) ∨ (i = r₀ + h' - 1 ∧ j₂' ≤ j))}
  let T₃ : Set ℕ := {v | v ∈ elemWallVerts h r ∧ ∃ i j, v = gridVertex (2 * r) i j ∧ j < 2 * r ∧
    ((r₀ + h' - 1 < i ∧ j ≤ 1) ∨ (i = r₀ + h' - 1 ∧ j ≤ j₃'))}
  refine ⟨T₀, T₁, T₂, T₃, fun _ h => h.1, fun _ h => h.1, fun _ h => h.1, fun _ h => h.1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨_, i1, j1, rfl, hj1, h1⟩ ⟨_, i2, j2, heq, hj2, h2⟩
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hj1 hj2 heq; omega
  · rw [Set.disjoint_left]; rintro _ ⟨_, i1, j1, rfl, hj1, h1⟩ ⟨_, i2, j2, heq, hj2, h2⟩
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hj1 hj2 heq; omega
  · rw [Set.disjoint_left]; rintro _ ⟨_, i1, j1, rfl, hj1, h1⟩ ⟨_, i2, j2, heq, hj2, h2⟩
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hj1 hj2 heq; omega
  · rw [Set.disjoint_left]; rintro _ ⟨_, i1, j1, rfl, hj1, h1⟩ ⟨_, i2, j2, heq, hj2, h2⟩
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hj1 hj2 heq; omega
  · rw [Set.disjoint_left]; rintro _ ⟨_, i1, j1, rfl, hj1, h1⟩ ⟨_, i2, j2, heq, hj2, h2⟩
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hj1 hj2 heq; omega
  · rw [Set.disjoint_left]; rintro _ ⟨_, i1, j1, rfl, hj1, h1⟩ ⟨_, i2, j2, heq, hj2, h2⟩
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hj1 hj2 heq; dsimp only [j₂', j₃'] at h1 h2; split_ifs at h1 h2 <;> omega
  · have hc0 : elemWallCorner h r 0 ∈ T₀ :=
      ⟨elemWallCorner_mem_verts (by omega) (by omega) 0, 0, 0, rfl, by omega, Or.inl ⟨hr0, by omega⟩⟩
    have hc'0 : c'0 ∈ T₀ :=
      ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) (not_corner_of_inner_row hr0 (by omega)),
        r₀, j₀, rfl, by omega, Or.inr ⟨rfl, le_refl _⟩⟩
    refine ⟨hc0, hc'0, ?_⟩
    let jup := (r₀ - 1) % 2
    have h1 : ((elemWallAdj h r).induce T₀).Reachable ⟨c'0, hc'0⟩
        ⟨gridVertex (2 * r) r₀ jup,
          ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) (not_corner_of_inner_row hr0 (by omega)),
            r₀, jup, rfl, by omega, Or.inr ⟨rfl, by dsimp [jup]; omega⟩⟩⟩ :=
      reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 =>
        ⟨not_corner_of_inner_row hr0 (by omega),
          show gridVertex (2 * r) r₀ j ∈ T₀ from
            ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) (not_corner_of_inner_row hr0 (by omega)),
             r₀, j, rfl, by omega, Or.inr ⟨rfl, by dsimp [jup] at h1 h2 ⊢; omega⟩⟩⟩)
    have hnc_up : isElemWallCorner h r (r₀ - 1) jup = false := by
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega
    have h2 : ((elemWallAdj h r).induce T₀).Adj
        ⟨gridVertex (2 * r) r₀ jup, ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) (not_corner_of_inner_row hr0 (by omega)),
            r₀, jup, rfl, by omega, Or.inr ⟨rfl, by dsimp [jup]; omega⟩⟩⟩
        ⟨gridVertex (2 * r) (r₀ - 1) jup, ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) hnc_up,
            r₀ - 1, jup, rfl, by omega, Or.inl ⟨by omega, by dsimp [jup]; omega⟩⟩⟩ := by
      have := (elemWallAdj_vert (h := h) (r := r) (i := r₀ - 1) (j := jup) (by omega) (by omega) (by dsimp [jup]; omega)
        hnc_up (by simpa [show r₀ - 1 + 1 = r₀ by omega] using not_corner_of_inner_row hr0 (by omega : r₀ + 1 < h))).symm
      simpa [show r₀ - 1 + 1 = r₀ by omega] using this
    have h3 := reach_c0_left (h := h) (r := r) (by omega) (by omega) (S := T₀) (i := r₀ - 1) (j := jup) (by omega) (by dsimp [jup]; omega)
      (fun i' j' hi' hj' => ⟨gridVertex_mem_elemWallVerts (by omega) (by omega)
          (by rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega),
        i', j', rfl, by omega, Or.inl ⟨by omega, hj'⟩⟩)
    exact ((h1.trans h2.reachable).trans h3).symm
  · have hc1 : elemWallCorner h r 1 ∈ T₁ :=
      ⟨elemWallCorner_mem_verts (by omega) (by omega) 1, 0, 2 * r - 2, rfl, by omega, Or.inl ⟨hr0, le_refl _⟩⟩
    have hc'1 : c'1 ∈ T₁ :=
      ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) (not_corner_of_inner_row hr0 (by omega)),
        r₀, j₀ + 2 * r' - 2, rfl, by omega, Or.inr ⟨rfl, le_refl _⟩⟩
    refine ⟨hc1, hc'1, ?_⟩
    let jup := 2 * r - 2 + (r₀ - 1) % 2
    have h1 : ((elemWallAdj h r).induce T₁).Reachable ⟨c'1, hc'1⟩
        ⟨gridVertex (2 * r) r₀ jup,
          ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) (not_corner_of_inner_row hr0 (by omega)),
            r₀, jup, rfl, by omega, Or.inr ⟨rfl, by dsimp [jup]; omega⟩⟩⟩ :=
      reach_horiz (by omega) (by omega) (by omega) (fun j h1 h2 =>
        ⟨not_corner_of_inner_row hr0 (by omega),
          show gridVertex (2 * r) r₀ j ∈ T₁ from
            ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) (not_corner_of_inner_row hr0 (by omega)),
             r₀, j, rfl, by omega, Or.inr ⟨rfl, by dsimp [jup] at h1 h2 ⊢; omega⟩⟩⟩)
    have hnc_up : isElemWallCorner h r (r₀ - 1) jup = false := by
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega
    have h2 : ((elemWallAdj h r).induce T₁).Adj
        ⟨gridVertex (2 * r) r₀ jup, ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) (not_corner_of_inner_row hr0 (by omega)),
            r₀, jup, rfl, by omega, Or.inr ⟨rfl, by dsimp [jup]; omega⟩⟩⟩
        ⟨gridVertex (2 * r) (r₀ - 1) jup, ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) hnc_up,
            r₀ - 1, jup, rfl, by omega, Or.inl ⟨by omega, by dsimp [jup]; omega⟩⟩⟩ := by
      have := (elemWallAdj_vert (h := h) (r := r) (i := r₀ - 1) (j := jup) (by omega) (by omega) (by dsimp [jup]; omega)
        hnc_up (by simpa [show r₀ - 1 + 1 = r₀ by omega] using not_corner_of_inner_row hr0 (by omega : r₀ + 1 < h))).symm
      simpa [show r₀ - 1 + 1 = r₀ by omega] using this
    have h3 := reach_c1_right (h := h) (r := r) (by omega) (by omega) (S := T₁) (i := r₀ - 1) (j := jup)
      (by omega) (by dsimp [jup]; omega) (by omega) hnc_up
      (fun i' j' hi' h1 h2 hc => ⟨gridVertex_mem_elemWallVerts (by omega) h2 hc,
        i', j', rfl, h2, Or.inl ⟨by omega, h1⟩⟩)
    exact ((h1.trans h2.reachable).trans h3).symm
  · have hj2_lt : j₂' < 2 * r := by dsimp [j₂']; split_ifs <;> omega
    have hc'2 : c'2 ∈ T₂ :=
      ⟨gridVertex_mem_elemWallVerts (by omega) hj2_lt (not_corner_of_inner_row (by omega) (by omega)),
        r₀ + h' - 1, j₂', rfl, hj2_lt, Or.inr ⟨rfl, le_refl _⟩⟩
    have hc2 : elemWallCorner h r 2 ∈ T₂ := by
      refine ⟨elemWallCorner_mem_verts (by omega) (by omega) 2, ?_⟩
      dsimp [elemWallCorner]; split_ifs
      · exact ⟨h - 1, 2 * r - 2, rfl, by omega, Or.inl ⟨by omega, le_refl _⟩⟩
      · exact ⟨h - 1, 2 * r - 1, rfl, by omega, Or.inl ⟨by omega, by omega⟩⟩
    refine ⟨hc'2, hc2, ?_⟩
    let jdn := 2 * r - 2 + (r₀ + h' - 1) % 2
    have hj2_le_jdn : j₂' ≤ jdn := by dsimp [j₂', jdn]; split_ifs <;> omega
    have hjdn_lt : jdn < 2 * r := by dsimp [jdn]; omega
    have h1 : ((elemWallAdj h r).induce T₂).Reachable ⟨c'2, hc'2⟩
        ⟨gridVertex (2 * r) (r₀ + h' - 1) jdn,
          ⟨gridVertex_mem_elemWallVerts (by omega) hjdn_lt (not_corner_of_inner_row (by omega) (by omega)),
            r₀ + h' - 1, jdn, rfl, hjdn_lt, Or.inr ⟨rfl, hj2_le_jdn⟩⟩⟩ :=
      reach_horiz (by omega) hj2_lt hjdn_lt (fun j h1 h2 =>
        ⟨not_corner_of_inner_row (by omega) (by omega),
          show gridVertex (2 * r) (r₀ + h' - 1) j ∈ T₂ from
            ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) (not_corner_of_inner_row (by omega) (by omega)),
             r₀ + h' - 1, j, rfl, by omega, Or.inr ⟨rfl, by omega⟩⟩⟩)
    have hnc_dn : isElemWallCorner h r (r₀ + h') jdn = false := by
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega
    have h2 : ((elemWallAdj h r).induce T₂).Adj
        ⟨gridVertex (2 * r) (r₀ + h' - 1) jdn, ⟨gridVertex_mem_elemWallVerts (by omega) hjdn_lt (not_corner_of_inner_row (by omega) (by omega)),
            r₀ + h' - 1, jdn, rfl, hjdn_lt, Or.inr ⟨rfl, hj2_le_jdn⟩⟩⟩
        ⟨gridVertex (2 * r) (r₀ + h') jdn, ⟨gridVertex_mem_elemWallVerts (by omega) hjdn_lt hnc_dn,
            r₀ + h', jdn, rfl, hjdn_lt, Or.inl ⟨by omega, by dsimp [jdn]; omega⟩⟩⟩ := by
      have := elemWallAdj_vert (h := h) (r := r) (i := r₀ + h' - 1) (j := jdn) (by omega) hjdn_lt (by dsimp [jdn]; omega)
        (not_corner_of_inner_row (by omega) (by omega)) (by simpa [show r₀ + h' - 1 + 1 = r₀ + h' by omega] using hnc_dn)
      simpa [show r₀ + h' - 1 + 1 = r₀ + h' by omega] using this
    have h3 := reach_c2_right (h := h) (r := r) (by omega) (by omega) (S := T₂) (i := r₀ + h') (j := jdn)
      (by omega) (by omega) (by dsimp [jdn]; omega) hjdn_lt hnc_dn
      (fun i' j' h1 h2 h3 h4 hc => ⟨gridVertex_mem_elemWallVerts h2 h4 hc, i', j', rfl, h4, Or.inl ⟨by omega, h3⟩⟩)
    exact (h1.trans h2.reachable).trans h3
  · have hj3_lt : j₃' < 2 * r := by dsimp [j₃']; split_ifs <;> omega
    have hc'3 : c'3 ∈ T₃ :=
      ⟨gridVertex_mem_elemWallVerts (by omega) hj3_lt (not_corner_of_inner_row (by omega) (by omega)),
        r₀ + h' - 1, j₃', rfl, hj3_lt, Or.inr ⟨rfl, le_refl _⟩⟩
    have hc3 : elemWallCorner h r 3 ∈ T₃ := by
      refine ⟨elemWallCorner_mem_verts (by omega) (by omega) 3, ?_⟩
      dsimp [elemWallCorner]; split_ifs
      · exact ⟨h - 1, 0, rfl, by omega, Or.inl ⟨by omega, by omega⟩⟩
      · exact ⟨h - 1, 1, rfl, by omega, Or.inl ⟨by omega, by omega⟩⟩
    refine ⟨hc'3, hc3, ?_⟩
    let jdn := (r₀ + h' - 1) % 2
    have hjdn_le_j3 : jdn ≤ j₃' := by dsimp [j₃', jdn]; split_ifs <;> omega
    have hjdn_lt : jdn < 2 * r := by dsimp [jdn]; omega
    have h1 : ((elemWallAdj h r).induce T₃).Reachable ⟨c'3, hc'3⟩
        ⟨gridVertex (2 * r) (r₀ + h' - 1) jdn,
          ⟨gridVertex_mem_elemWallVerts (by omega) hjdn_lt (not_corner_of_inner_row (by omega) (by omega)),
            r₀ + h' - 1, jdn, rfl, hjdn_lt, Or.inr ⟨rfl, hjdn_le_j3⟩⟩⟩ :=
      reach_horiz (by omega) hj3_lt hjdn_lt (fun j h1 h2 =>
        ⟨not_corner_of_inner_row (by omega) (by omega),
          show gridVertex (2 * r) (r₀ + h' - 1) j ∈ T₃ from
            ⟨gridVertex_mem_elemWallVerts (by omega) (by omega) (not_corner_of_inner_row (by omega) (by omega)),
             r₀ + h' - 1, j, rfl, by omega, Or.inr ⟨rfl, by omega⟩⟩⟩)
    have hnc_dn : isElemWallCorner h r (r₀ + h') jdn = false := by
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega
    have h2 : ((elemWallAdj h r).induce T₃).Adj
        ⟨gridVertex (2 * r) (r₀ + h' - 1) jdn, ⟨gridVertex_mem_elemWallVerts (by omega) hjdn_lt (not_corner_of_inner_row (by omega) (by omega)),
            r₀ + h' - 1, jdn, rfl, hjdn_lt, Or.inr ⟨rfl, hjdn_le_j3⟩⟩⟩
        ⟨gridVertex (2 * r) (r₀ + h') jdn, ⟨gridVertex_mem_elemWallVerts (by omega) hjdn_lt hnc_dn,
            r₀ + h', jdn, rfl, hjdn_lt, Or.inl ⟨by omega, by dsimp [jdn]; omega⟩⟩⟩ := by
      have := elemWallAdj_vert (h := h) (r := r) (i := r₀ + h' - 1) (j := jdn) (by omega) hjdn_lt (by dsimp [jdn]; omega)
        (not_corner_of_inner_row (by omega) (by omega)) (by simpa [show r₀ + h' - 1 + 1 = r₀ + h' by omega] using hnc_dn)
      simpa [show r₀ + h' - 1 + 1 = r₀ + h' by omega] using this
    have h3 := reach_c3_left (h := h) (r := r) (by omega) (by omega) (S := T₃) (i := r₀ + h') (j := jdn)
      (by omega) (by omega) (by dsimp [jdn]; omega) hnc_dn
      (fun i' j' h1 h2 h3 hc => ⟨gridVertex_mem_elemWallVerts h2 (by omega) hc, i', j', rfl, by omega, Or.inl ⟨by omega, h3⟩⟩)
    exact (h1.trans h2.reachable).trans h3
  · rintro u ⟨_, iu, ju, rfl, hju, hT⟩ hne i j hi hj hc heq
    obtain ⟨rfl_i, rfl_j⟩ := gridVertex_inj hju (by omega) heq
    apply hne; dsimp [c'0]; congr 1 <;> omega
  · rintro u ⟨_, iu, ju, rfl, hju, hT⟩ hne i j hi hj hc heq
    obtain ⟨rfl_i, rfl_j⟩ := gridVertex_inj hju (by omega) heq
    rw [isElemWallCorner_eq_false_iff] at hc
    apply hne; dsimp [c'1]; congr 1 <;> omega
  · rintro u ⟨_, iu, ju, rfl, hju, hT⟩ hne i j hi hj hc heq
    obtain ⟨rfl_i, rfl_j⟩ := gridVertex_inj hju (by omega) heq
    rw [isElemWallCorner_eq_false_iff] at hc
    apply hne; dsimp only [c'2, j₂'] at *; split_ifs at * <;> (congr 1 <;> omega)
  · rintro u ⟨_, iu, ju, rfl, hju, hT⟩ hne i j hi hj hc heq
    obtain ⟨rfl_i, rfl_j⟩ := gridVertex_inj hju (by omega) heq
    rw [isElemWallCorner_eq_false_iff] at hc
    apply hne; dsimp only [c'3, j₃'] at *; split_ifs at * <;> (congr 1 <;> omega)

/-- **Fact 1a of `[KKR, Section 3]` (Section 13):**
Every strictly interior proper subwall `W'` of a flat wall `W` is both flat and dividing in `G`. -/
theorem Wall.IsFlat.strictlyInteriorProperSubwall_flat_and_dividing {G : Graph} (hG : G.IsValid)
    {h' r' h r : ℕ} (hh' : 3 ≤ h') (hr' : 3 ≤ r') (hh : 3 ≤ h) (hr : 3 ≤ r)
    {W' : Wall G h' r'} {W : Wall G h r} (hflat : W.IsFlat)
    (hsub : W'.IsStrictlyInteriorProperSubwall W) :
    W'.IsFlat ∧ W'.IsDividing W := by
  have hsubP := hsub.toIsProperSubwall
  have hdiv : W'.IsDividing W := hflat.properSubwall_dividing hG hh' hr' hh hr hsubP
  refine ⟨?_, hdiv⟩
  rw [W'.isFlat_iff_no_cross hG (by omega) (by omega)]
  intro hcross'
  rcases hcross' with ⟨P₁', P₂', hP₁', hP₂', hdisj', hend₁', hend₂'⟩
  -- Normalize orientations so `P₁'` goes `W'.corner 0 → W'.corner 2` and `P₂'` goes `W'.corner 1 → W'.corner 3`.
  have hnorm : ∃ P₁ P₂ : Path,
      P₁.IsPathIn G W'.compassVerts {e | e < G.m} ∧
      P₂.IsPathIn G W'.compassVerts {e | e < G.m} ∧
      (∀ v ∈ P₁.verts, v ∉ P₂.verts) ∧
      P₁.first = W'.corner 0 ∧ P₁.last = W'.corner 2 ∧
      P₂.first = W'.corner 1 ∧ P₂.last = W'.corner 3 := by
    have hnorm1 : ∃ P₁ : Path, P₁.IsPathIn G W'.compassVerts {e | e < G.m} ∧
        (∀ v, v ∈ P₁.verts ↔ v ∈ P₁'.verts) ∧ P₁.first = W'.corner 0 ∧ P₁.last = W'.corner 2 := by
      rcases hend₁' with ⟨hf, hl⟩ | ⟨hf, hl⟩
      · exact ⟨P₁', hP₁', fun _ => Iff.rfl, hf, hl⟩
      · obtain ⟨hQ, _, _, hQf, hQl, _⟩ := path_reverse_isPathIn hP₁'
        exact ⟨⟨P₁'.verts.reverse, P₁'.edges.reverse⟩, hQ, fun v => by simp, hQf.trans hl, hQl.trans hf⟩
    have hnorm2 : ∃ P₂ : Path, P₂.IsPathIn G W'.compassVerts {e | e < G.m} ∧
        (∀ v, v ∈ P₂.verts ↔ v ∈ P₂'.verts) ∧ P₂.first = W'.corner 1 ∧ P₂.last = W'.corner 3 := by
      rcases hend₂' with ⟨hf, hl⟩ | ⟨hf, hl⟩
      · exact ⟨P₂', hP₂', fun _ => Iff.rfl, hf, hl⟩
      · obtain ⟨hQ, _, _, hQf, hQl, _⟩ := path_reverse_isPathIn hP₂'
        exact ⟨⟨P₂'.verts.reverse, P₂'.edges.reverse⟩, hQ, fun v => by simp, hQf.trans hl, hQl.trans hf⟩
    obtain ⟨P₁, hP₁, hv₁, hf₁, hl₁⟩ := hnorm1
    obtain ⟨P₂, hP₂, hv₂, hf₂, hl₂⟩ := hnorm2
    exact ⟨P₁, P₂, hP₁, hP₂, fun v h1 h2 => hdisj' v ((hv₁ v).mp h1) ((hv₂ v).mp h2), hf₁, hl₁, hf₂, hl₂⟩
  obtain ⟨P₁, P₂, hP₁, hP₂, hdisjP, hf1, hl1, hf2, hl2⟩ := hnorm
  rcases hsub with ⟨r₀, j₀, hpar, hr0, hj0, hrh, hjr, hvmap, hemap⟩
  let j₂' := j₀ + (if h' % 2 = 0 then 2 * r' - 2 else 2 * r' - 1)
  let j₃' := j₀ + (if h' % 2 = 0 then 0 else 1)
  let c'0 := gridVertex (2 * r) r₀ j₀
  let c'1 := gridVertex (2 * r) r₀ (j₀ + 2 * r' - 2)
  let c'2 := gridVertex (2 * r) (r₀ + h' - 1) j₂'
  let c'3 := gridVertex (2 * r) (r₀ + h' - 1) j₃'
  have hr_eq : r₀ + (h' - 1) = r₀ + h' - 1 := by omega
  have hc'0_eq : W'.corner 0 = W.subdiv.vertMap c'0 := by
    have := (hvmap 0 0 (by omega) (by omega) (by rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega)).2
    simpa [Wall.corner, elemWallCorner, c'0] using this
  have hc'1_eq : W'.corner 1 = W.subdiv.vertMap c'1 := by
    have := (hvmap 0 (2 * r' - 2) (by omega) (by omega) (by rw [isElemWallCorner_eq_false_iff]; split_ifs <;> refine ⟨?_, ?_⟩ <;> intro ⟨_, _⟩ <;> omega)).2
    simpa [Wall.corner, elemWallCorner, c'1, show j₀ + (2 * r' - 2) = j₀ + 2 * r' - 2 by omega] using this
  have hc'2_eq : W'.corner 2 = W.subdiv.vertMap c'2 := by
    dsimp [Wall.corner, elemWallCorner, c'2, j₂']
    rw [← hr_eq]
    split_ifs with hp
    · exact (hvmap (h' - 1) (2 * r' - 2) (by omega) (by omega) (by rw [isElemWallCorner_eq_false_iff]; simp [hp]; omega)).2
    · exact (hvmap (h' - 1) (2 * r' - 1) (by omega) (by omega) (by rw [isElemWallCorner_eq_false_iff]; simp [hp]; omega)).2
  have hc'3_eq : W'.corner 3 = W.subdiv.vertMap c'3 := by
    dsimp [Wall.corner, elemWallCorner, c'3, j₃']
    rw [← hr_eq]
    split_ifs with hp
    · exact (hvmap (h' - 1) 0 (by omega) (by omega) (by rw [isElemWallCorner_eq_false_iff]; simp [hp]; omega)).2
    · exact (hvmap (h' - 1) 1 (by omega) (by omega) (by rw [isElemWallCorner_eq_false_iff]; simp [hp]; omega)).2
  obtain ⟨T₀, T₁, T₂, T₃, hT0_sub, hT1_sub, hT2_sub, hT3_sub,
    hT01, hT02, hT03, hT12, hT13, hT23,
    ⟨hc0, hc'0, ⟨w0⟩⟩, ⟨hc1, hc'1, ⟨w1⟩⟩, ⟨hc'2, hc2, ⟨w2⟩⟩, ⟨hc'3, hc3, ⟨w3⟩⟩,
    hT0_out, hT1_out, hT2_out, hT3_out⟩ :=
    elemWall_four_corner_quadrants hh' hr' hh hr hr0 hj0 hrh hjr
  obtain ⟨L0, hL0, hL0f, hL0l, hL0v⟩ := lift_elemPath W hT0_sub w0.toPath
  obtain ⟨L1, hL1, hL1f, hL1l, hL1v⟩ := lift_elemPath W hT1_sub w1.toPath
  obtain ⟨L2, hL2, hL2f, hL2l, hL2v⟩ := lift_elemPath W hT2_sub w2.toPath
  obtain ⟨L3, hL3, hL3f, hL3l, hL3v⟩ := lift_elemPath W hT3_sub w3.toPath
  -- Show each `L_k` meets `W'.compassVerts` ONLY at `W'.corner k` (since every vertex of `T_k \ {c'k}`
  -- lies outside `W'`'s shifted rectangle, so its image and all edges incident to it stay in `W.verts \ W'.verts`!).
  have hL_inter_comp : ∀ {T : Set ℕ} {c' : ℕ} {L : Path}
      (hT_sub : T ⊆ elemWallVerts h r)
      (hT_out : ∀ u ∈ T, u ≠ c' → ∀ i j, i < h' → j < 2 * r' → isElemWallCorner h' r' i j = false →
        u ≠ gridVertex (2 * r) (r₀ + i) (j₀ + j))
      (hLv : ∀ x ∈ L.verts, (∃ u ∈ T, x = W.subdiv.vertMap u) ∨
        (∃ u ∈ T, ∃ v ∈ T, (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner)),
      ∀ x ∈ L.verts, x ∈ W'.compassVerts → x = W.subdiv.vertMap c' := by
    intro T c' L hT_sub hT_out hLv x hxL hxC
    by_contra hne
    -- Show `x ∈ W.verts \ W'.verts`, contradicting `hdiv.2`!
    have hxW : x ∈ W.verts := by
      rcases hLv x hxL with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hin⟩
      · exact Or.inl ⟨u, hT_sub hu, rfl⟩
      · exact Or.inr ⟨u, hT_sub hu, v, hT_sub hv, hadj, List.mem_of_mem_tail (List.mem_of_mem_dropLast hin)⟩
    have hxnW' : x ∉ W'.verts := by
      intro hxW'
      rcases hLv x hxL with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hin⟩
      · have hune : u ≠ c' := fun h => hne (by rw [h])
        rcases hxW' with ⟨w', hw', heq⟩ | ⟨w₁', hw₁', w₂', hw₂', hadj', hmem'⟩
        · obtain ⟨i, j, rfl, hi, hj, hc⟩ := mem_elemWallVerts_iff.mp hw'
          obtain ⟨hc', hveq⟩ := hvmap i j hi hj hc
          have heq' := W.subdiv.vertMap_inj u (hT_sub hu) _ (gridVertex_mem_elemWallVerts (by omega) (by omega) hc')
            (heq.trans hveq)
          exact hT_out u hu hune i j hi hj hc heq'
        · rcases hadj' with ⟨i₁, j₁, i₂, j₂, rfl, rfl, hedge'⟩
          obtain ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩ := hedge'
          obtain ⟨hc₁', _⟩ := hvmap i₁ j₁ hi₁ hj₁ hc₁
          obtain ⟨hc₂', _⟩ := hvmap i₂ j₂ hi₂ hj₂ hc₂
          have heq_p := hemap i₁ j₁ i₂ j₂ ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩
          rw [heq_p] at hmem'
          have hadj_w : (elemWallAdj h r).Adj (gridVertex (2 * r) (r₀ + i₁) (j₀ + j₁))
              (gridVertex (2 * r) (r₀ + i₂) (j₀ + j₂)) := by
            refine ⟨r₀ + i₁, j₀ + j₁, r₀ + i₂, j₀ + j₂, rfl, rfl, by omega, by omega, by omega, by omega,
              hc₁', hc₂', ?_⟩
            rcases hdir with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
            · exact Or.inl ⟨rfl, by omega⟩
            · refine Or.inr ⟨rfl, ?_⟩
              rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
              · exact Or.inl ⟨by omega, by omega⟩
              · exact Or.inr ⟨by omega, by omega⟩
          -- `W.subdiv.vertMap u` on an edgePath must equal one of the two endpoints!
          set ep := W.subdiv.edgePath s(gridVertex (2 * r) (r₀ + i₁) (j₀ + j₁), gridVertex (2 * r) (r₀ + i₂) (j₀ + j₂))
          have hP := W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts (by omega) (by omega) hc₁')
            _ (gridVertex_mem_elemWallVerts (by omega) (by omega) hc₂') hadj_w
          by_cases h1 : u = gridVertex (2 * r) (r₀ + i₁) (j₀ + j₁)
          · exact hT_out u hu hune i₁ j₁ hi₁ hj₁ hc₁ h1
          · by_cases h2 : u = gridVertex (2 * r) (r₀ + i₂) (j₀ + j₂)
            · exact hT_out u hu hune i₂ j₂ hi₂ hj₂ hc₂ h2
            · have hnf : W.subdiv.vertMap u ≠ ep.first := by
                rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;>
                · intro h; first
                  | exact h1 (W.subdiv.vertMap_inj u (hT_sub hu) _ (gridVertex_mem_elemWallVerts (by omega) (by omega) hc₁') h)
                  | exact h2 (W.subdiv.vertMap_inj u (hT_sub hu) _ (gridVertex_mem_elemWallVerts (by omega) (by omega) hc₂') h)
              have hnl : W.subdiv.vertMap u ≠ ep.last := by
                rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;>
                · intro h; first
                  | exact h1 (W.subdiv.vertMap_inj u (hT_sub hu) _ (gridVertex_mem_elemWallVerts (by omega) (by omega) hc₁') h)
                  | exact h2 (W.subdiv.vertMap_inj u (hT_sub hu) _ (gridVertex_mem_elemWallVerts (by omega) (by omega) hc₂') h)
              rcases List.mem_iff_getElem.mp hmem' with ⟨k, hk, hget⟩
              have hk0 : 0 < k := by
                by_contra h0
                have hk0' : k = 0 := by omega
                subst hk0'
                exact hnf (hget.symm.trans (path_first_eq_getElem_zero hP.1.1).symm)
              have hkl : k + 1 < ep.verts.length := by
                by_contra hge
                have hkeq : k = ep.verts.length - 1 := by omega
                exact hnl ((by simpa [hkeq] using hget : ep.verts[ep.verts.length - 1]'(by omega) = _).symm.trans
                  (path_last_eq_getElem_last hP.1.1).symm)
              apply W.subdiv.inner_disjoint_verts _ (gridVertex_mem_elemWallVerts (by omega) (by omega) hc₁')
                _ (gridVertex_mem_elemWallVerts (by omega) (by omega) hc₂') hadj_w u (hT_sub hu)
              change W.subdiv.vertMap u ∈ ep.inner
              unfold Path.inner; rw [List.mem_iff_getElem]
              refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
              rw [List.getElem_dropLast, List.getElem_tail]
              have : k - 1 + 1 = k := by omega
              simpa [this] using hget
      · -- `x` is internal to `edgePath s(u, v)` (`u, v ∈ T`, `u ≠ v`, so at least one of `u, v` is `≠ c'`)!
        rcases hxW' with ⟨w', hw', rfl⟩ | ⟨w₁', hw₁', w₂', hw₂', hadj', hmem'⟩
        · obtain ⟨i, j, rfl, hi, hj, hc⟩ := mem_elemWallVerts_iff.mp hw'
          obtain ⟨hc', hveq⟩ := hvmap i j hi hj hc
          rw [hveq] at hin
          exact W.subdiv.inner_disjoint_verts u (hT_sub hu) v (hT_sub hv) hadj _
            (gridVertex_mem_elemWallVerts (by omega) (by omega) hc') hin
        · rcases hadj' with ⟨i₁, j₁, i₂, j₂, rfl, rfl, hedge'⟩
          obtain ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩ := hedge'
          obtain ⟨hc₁', _⟩ := hvmap i₁ j₁ hi₁ hj₁ hc₁
          obtain ⟨hc₂', _⟩ := hvmap i₂ j₂ hi₂ hj₂ hc₂
          have heq_p := hemap i₁ j₁ i₂ j₂ ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩
          rw [heq_p] at hmem'
          have hadj_w : (elemWallAdj h r).Adj (gridVertex (2 * r) (r₀ + i₁) (j₀ + j₁))
              (gridVertex (2 * r) (r₀ + i₂) (j₀ + j₂)) := by
            refine ⟨r₀ + i₁, j₀ + j₁, r₀ + i₂, j₀ + j₂, rfl, rfl, by omega, by omega, by omega, by omega,
              hc₁', hc₂', ?_⟩
            rcases hdir with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
            · exact Or.inl ⟨rfl, by omega⟩
            · refine Or.inr ⟨rfl, ?_⟩
              rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
              · exact Or.inl ⟨by omega, by omega⟩
              · exact Or.inr ⟨by omega, by omega⟩
          have heq_s : s(u, v) = s(gridVertex (2 * r) (r₀ + i₁) (j₀ + j₁), gridVertex (2 * r) (r₀ + i₂) (j₀ + j₂)) := by
            by_contra hne_s
            exact W.subdiv.edgePath_disjoint u (hT_sub hu) v (hT_sub hv) hadj
              _ (gridVertex_mem_elemWallVerts (by omega) (by omega) hc₁')
              _ (gridVertex_mem_elemWallVerts (by omega) (by omega) hc₂') hadj_w hne_s x hin hmem'
          have hne_uv : u ≠ v := hadj.ne
          rcases Sym2.eq_iff.mp heq_s with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hu_c : u = c'
            · exact hT_out v hv (fun hv_c => hne_uv (hu_c.trans hv_c.symm)) i₂ j₂ hi₂ hj₂ hc₂ h2
            · exact hT_out u hu hu_c i₁ j₁ hi₁ hj₁ hc₁ h1
          · by_cases hu_c : u = c'
            · exact hT_out v hv (fun hv_c => hne_uv (hu_c.trans hv_c.symm)) i₁ j₁ hi₁ hj₁ hc₁ h2
            · exact hT_out u hu hu_c i₂ j₂ hi₂ hj₂ hc₂ h1
    exact Set.disjoint_left.mp hdiv.2 hxC ⟨hxW, hxnW'⟩
  -- Helper: pairwise disjointness of lifted quadrant paths:
  have hL_disj : ∀ {A B : Set ℕ} (hA : A ⊆ elemWallVerts h r) (hB : B ⊆ elemWallVerts h r)
      (hAB : Disjoint A B) {LA LB : Path}
      (hLAv : ∀ x ∈ LA.verts, (∃ u ∈ A, x = W.subdiv.vertMap u) ∨
        (∃ u ∈ A, ∃ v ∈ A, (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner))
      (hLBv : ∀ x ∈ LB.verts, (∃ u ∈ B, x = W.subdiv.vertMap u) ∨
        (∃ u ∈ B, ∃ v ∈ B, (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner)),
      ∀ x ∈ LA.verts, x ∉ LB.verts := by
    intro A B hA hB hAB LA LB hLAv hLBv x hx1 hx2
    rcases hLAv x hx1 with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hin⟩
    · rcases hLBv _ hx2 with ⟨w, hw, heq⟩ | ⟨w₁, hw₁, w₂, hw₂, hadj2, hin2⟩
      · exact Set.disjoint_left.mp hAB hu (W.subdiv.vertMap_inj u (hA hu) w (hB hw) heq ▸ hw)
      · exact W.subdiv.inner_disjoint_verts w₁ (hB hw₁) w₂ (hB hw₂) hadj2 u (hA hu) hin2
    · rcases hLBv x hx2 with ⟨w, hw, rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, hadj2, hin2⟩
      · exact W.subdiv.inner_disjoint_verts u (hA hu) v (hA hv) hadj w (hB hw) hin
      · have hne_e : s(u, v) ≠ s(w₁, w₂) := by
          intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Set.disjoint_left.mp hAB hu hw₁
          · exact Set.disjoint_left.mp hAB hu hw₂
        exact W.subdiv.edgePath_disjoint u (hA hu) v (hA hv) hadj w₁ (hB hw₁) w₂ (hB hw₂) hadj2 hne_e x hin
          (List.mem_of_mem_tail (List.mem_of_mem_dropLast hin2))
  have hL0T : ∀ x ∈ L0.verts, (∃ u ∈ T₀, x = W.subdiv.vertMap u) ∨
      (∃ u ∈ T₀, ∃ v ∈ T₀, (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner) := by
    intro x hx; rcases hL0v x hx with ⟨u, _, rfl⟩ | ⟨u, _, v, _, hadj, hin⟩
    · exact Or.inl ⟨u.1, u.2, rfl⟩
    · exact Or.inr ⟨u.1, u.2, v.1, v.2, hadj, hin⟩
  have hL1T : ∀ x ∈ L1.verts, (∃ u ∈ T₁, x = W.subdiv.vertMap u) ∨
      (∃ u ∈ T₁, ∃ v ∈ T₁, (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner) := by
    intro x hx; rcases hL1v x hx with ⟨u, _, rfl⟩ | ⟨u, _, v, _, hadj, hin⟩
    · exact Or.inl ⟨u.1, u.2, rfl⟩
    · exact Or.inr ⟨u.1, u.2, v.1, v.2, hadj, hin⟩
  have hL2T : ∀ x ∈ L2.verts, (∃ u ∈ T₂, x = W.subdiv.vertMap u) ∨
      (∃ u ∈ T₂, ∃ v ∈ T₂, (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner) := by
    intro x hx; rcases hL2v x hx with ⟨u, _, rfl⟩ | ⟨u, _, v, _, hadj, hin⟩
    · exact Or.inl ⟨u.1, u.2, rfl⟩
    · exact Or.inr ⟨u.1, u.2, v.1, v.2, hadj, hin⟩
  have hL3T : ∀ x ∈ L3.verts, (∃ u ∈ T₃, x = W.subdiv.vertMap u) ∨
      (∃ u ∈ T₃, ∃ v ∈ T₃, (elemWallAdj h r).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).inner) := by
    intro x hx; rcases hL3v x hx with ⟨u, _, rfl⟩ | ⟨u, _, v, _, hadj, hin⟩
    · exact Or.inl ⟨u.1, u.2, rfl⟩
    · exact Or.inr ⟨u.1, u.2, v.1, v.2, hadj, hin⟩
  -- Lift `P₁, P₂, L0..L3` into `W.compassVerts`:
  have hCsub : W'.compassVerts ⊆ W.compassVerts :=
    W'.compassVerts_subset_of_dividing (by omega) (by omega) (by omega) (by omega) hdiv
  have htoW : ∀ {R : Path}, R.IsPathIn G W.verts {e | e < G.m} → R.IsPathIn G W.compassVerts {e | e < G.m} :=
    fun hR => ⟨hR.1, hR.2.1, hR.2.2.1, fun v hv => W.verts_subset_compassVerts (hR.2.2.2.1 v hv), hR.2.2.2.2⟩
  have htoWC : ∀ {R : Path}, R.IsPathIn G W'.compassVerts {e | e < G.m} → R.IsPathIn G W.compassVerts {e | e < G.m} :=
    fun hR => ⟨hR.1, hR.2.1, hR.2.2.1, fun v hv => hCsub (hR.2.2.2.1 v hv), hR.2.2.2.2⟩
  -- Concatenate `L0 + P₁ + L2` and `L1 + P₂ + L3`!
  let Q1a : Path := ⟨L0.verts ++ P₁.verts.tail, L0.edges ++ P₁.edges⟩
  obtain ⟨hQ1a, hQ1af, hQ1al, hQ1av⟩ := path_concat (htoW hL0) (htoWC hP₁)
    (hL0l.trans (hc'0_eq.symm.trans hf1.symm))
    (fun x hxL hxP => (hL_inter_comp hT0_sub hT0_out hL0T x hxL (hP₁.2.2.2.1 x hxP)).trans hL0l.symm)
  let Q1 : Path := ⟨Q1a.verts ++ L2.verts.tail, Q1a.edges ++ L2.edges⟩
  obtain ⟨hQ1, hQ1f, hQ1l, hQ1v⟩ := path_concat hQ1a (htoW hL2)
    (hQ1al.trans (hl1.trans (hc'2_eq.trans hL2f.symm)))
    (fun x hx1 hx2 => by
      rcases (hQ1av x).mp hx1 with hxL0 | hxP1
      · exact (hL_disj hT0_sub hT2_sub hT02 hL0T hL2T x hxL0 hx2).elim
      · exact (hL_inter_comp hT2_sub hT2_out hL2T x hx2 (hP₁.2.2.2.1 x hxP1)).trans
          (hc'2_eq.symm.trans (hl1.symm.trans hQ1al.symm)))
  let Q2a : Path := ⟨L1.verts ++ P₂.verts.tail, L1.edges ++ P₂.edges⟩
  obtain ⟨hQ2a, hQ2af, hQ2al, hQ2av⟩ := path_concat (htoW hL1) (htoWC hP₂)
    (hL1l.trans (hc'1_eq.symm.trans hf2.symm))
    (fun x hxL hxP => (hL_inter_comp hT1_sub hT1_out hL1T x hxL (hP₂.2.2.2.1 x hxP)).trans hL1l.symm)
  let Q2 : Path := ⟨Q2a.verts ++ L3.verts.tail, Q2a.edges ++ L3.edges⟩
  obtain ⟨hQ2, hQ2f, hQ2l, hQ2v⟩ := path_concat hQ2a (htoW hL3)
    (hQ2al.trans (hl2.trans (hc'3_eq.trans hL3f.symm)))
    (fun x hx1 hx2 => by
      rcases (hQ2av x).mp hx1 with hxL1 | hxP2
      · exact (hL_disj hT1_sub hT3_sub hT13 hL1T hL3T x hxL1 hx2).elim
      · exact (hL_inter_comp hT3_sub hT3_out hL3T x hx2 (hP₂.2.2.2.1 x hxP2)).trans
          (hc'3_eq.symm.trans (hl2.symm.trans hQ2al.symm)))
  -- Verify `Q1` and `Q2` are vertex-disjoint!
  have hQ12_disj : ∀ x ∈ Q1.verts, x ∉ Q2.verts := by
    intro x hx1 hx2
    rcases (hQ1v x).mp hx1 with hx1a | hxL2 <;> rcases (hQ2v x).mp hx2 with hx2a | hxL3
    · rcases (hQ1av x).mp hx1a with hxL0 | hxP1 <;> rcases (hQ2av x).mp hx2a with hxL1 | hxP2
      · exact hL_disj hT0_sub hT1_sub hT01 hL0T hL1T x hxL0 hxL1
      · have hxc := hL_inter_comp hT0_sub hT0_out hL0T x hxL0 (hP₂.2.2.2.1 x hxP2)
        exact hdisjP x (by rw [hxc, ← hc'0_eq, ← hf1]; exact path_first_mem hP₁.1) hxP2
      · have hxc := hL_inter_comp hT1_sub hT1_out hL1T x hxL1 (hP₁.2.2.2.1 x hxP1)
        exact hdisjP x hxP1 (by rw [hxc, ← hc'1_eq, ← hf2]; exact path_first_mem hP₂.1)
      · exact hdisjP x hxP1 hxP2
    · rcases (hQ1av x).mp hx1a with hxL0 | hxP1
      · exact hL_disj hT0_sub hT3_sub hT03 hL0T hL3T x hxL0 hxL3
      · have hxc := hL_inter_comp hT3_sub hT3_out hL3T x hxL3 (hP₁.2.2.2.1 x hxP1)
        exact hdisjP x hxP1 (by rw [hxc, ← hc'3_eq, ← hl2]; exact path_last_mem hP₂.1)
    · rcases (hQ2av x).mp hx2a with hxL1 | hxP2
      · exact hL_disj hT1_sub hT2_sub hT12 hL1T hL2T x hxL1 hxL2
      · have hxc := hL_inter_comp hT2_sub hT2_out hL2T x hxL2 (hP₂.2.2.2.1 x hxP2)
        exact hdisjP x (by rw [hxc, ← hc'2_eq, ← hl1]; exact path_last_mem hP₁.1) hxP2
    · exact hL_disj hT2_sub hT3_sub hT23 hL2T hL3T x hxL2 hxL3
  -- Contradicts `W.IsFlat`!
  exact ((W.isFlat_iff_no_cross hG (by omega) (by omega)).mp hflat)
    ⟨Q1, Q2, hQ1, hQ2, hQ12_disj,
      Or.inl ⟨hQ1f.trans (hQ1af.trans hL0f), hQ1l.trans hL2l⟩,
      Or.inl ⟨hQ2f.trans (hQ2af.trans hL1f), hQ2l.trans hL3l⟩⟩

end

end MinorDecomp

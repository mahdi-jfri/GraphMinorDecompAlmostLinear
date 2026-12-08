module

public import MinorDecomp.Dyn.ClosureAutomaton
public import MinorDecomp.Dyn.WramBK
import MinorDecomp.Wram.FastArithHook

/-!
# Flat Representation and Mathematical Characterizations for the Closure Automaton `R_{c,ℓ}`

This file establishes the flat fixed-stride encoding and mathematical equivalences used by the
deterministic Word-RAM evaluator of `closureAutomaton c ℓ` (`[Dyn2023, App. A.2, Lemma A.4]`):

* `clMaxVerts`, `clEntryWords`, `clMaxStates`, `encodeClVerts`, `encodeClAdj`, `encodeClEntry`,
  `encodeClState`, `ClEntryValid`, `ClStateRep`, and `clStateRep_length_le`.
* Sorted-list difference (`finset_sdiff_sort_eq_filter`), sorted-list union (`sortedMerge`,
  `finset_union_sort_eq_merge`), and lexicographic comparison (`listLexLe_iff_common_prefix`).
* Permutation characterization of `FixBndIso` (`IsIsoPerm`, `fixBndIso_iff_exists_isIsoPerm`).
* Restricted Floyd–Warshall characterization of `torso` (`fwRel`, `FwWalk`, `torso_adj_iff_fwRel`).
* Online `filterCandidates` insertion (`CandUniqOnClass`, `clInsertModel`,
  `clStateRep_clInsertModel`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open scoped Classical

/-! ## Flat Fixed-Stride Representation of `ClosureState` -/

/-- Maximum number of vertices in a canonical `c`-small torso graph over a boundary of size
at most `ℓ + 1`. -/
def clMaxVerts (c ell : ℕ) : ℕ := c + ell + 1

/-- Fixed number of words per encoded `(p, H)` entry: `[p, k] ++ verts[M] ++ adj[M * M]`. -/
def clEntryWords (c ell : ℕ) : ℕ :=
  let M := clMaxVerts c ell
  2 + M + M * M

/-- Cardinality upper bound `(c + 1) * 2 ^ ((c + ℓ + 1) ^ 2)` on `ClosureState` representatives. -/
def clMaxStates (c ell : ℕ) : ℕ :=
  (c + 1) * 2 ^ (clMaxVerts c ell ^ 2)

lemma clMaxVerts_pos (c ell : ℕ) : 0 < clMaxVerts c ell := by
  unfold clMaxVerts; wr_omega

lemma clEntryWords_pos (c ell : ℕ) : 0 < clEntryWords c ell := by
  unfold clEntryWords; dsimp only; wr_omega

lemma clMaxStates_pos (c ell : ℕ) : 0 < clMaxStates c ell :=
  Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (by decide))

/-- Padded sorted vertex array of length `M` for a `FinGraph` with `H.verts.card ≤ M`. -/
def encodeClVerts (M : ℕ) (H : FinGraph) : List ℕ :=
  let vs := H.verts.sort (· ≤ ·)
  vs ++ List.replicate (M - vs.length) 0

/-- Flat `M × M` 0/1 adjacency matrix of `H.toSimpleGraph` indexed by `H.verts.sort (· ≤ ·)`. -/
noncomputable def encodeClAdj (M : ℕ) (H : FinGraph) : List ℕ :=
  let vs := H.verts.sort (· ≤ ·)
  (List.range (M * M)).map fun idx =>
    match vs[idx / M]?, vs[idx % M]? with
    | some u, some v => if H.toSimpleGraph.Adj u v then 1 else 0
    | _, _ => 0

/-- Fixed-stride flat encoding of a pair `(p, H) : ℕ × FinGraph`. -/
noncomputable def encodeClEntry (c ell : ℕ) (q : ℕ × FinGraph) : List ℕ :=
  let M := clMaxVerts c ell
  [q.1, q.2.verts.card] ++ encodeClVerts M q.2 ++ encodeClAdj M q.2

/-- Flat encoding of a list of closure-automaton entries. -/
noncomputable def encodeClState (c ell : ℕ) (qs : List (ℕ × FinGraph)) : List ℕ :=
  qs.flatMap (encodeClEntry c ell)

lemma encodeClVerts_length {M : ℕ} {H : FinGraph} (h : H.verts.card ≤ M) :
    (encodeClVerts M H).length = M := by
  unfold encodeClVerts
  simp only [List.length_append, List.length_replicate, Finset.length_sort]
  wr_omega

lemma encodeClAdj_length (M : ℕ) (H : FinGraph) :
    (encodeClAdj M H).length = M * M := by
  unfold encodeClAdj
  simp

lemma encodeClEntry_length {c ell : ℕ} {q : ℕ × FinGraph} (h : q.2.verts.card ≤ clMaxVerts c ell) :
    (encodeClEntry c ell q).length = clEntryWords c ell := by
  unfold encodeClEntry clEntryWords
  simp only [List.length_append, List.length_cons, List.length_nil,
    encodeClVerts_length h, encodeClAdj_length]

lemma encodeClState_length {c ell : ℕ} {qs : List (ℕ × FinGraph)}
    (h : ∀ q ∈ qs, q.2.verts.card ≤ clMaxVerts c ell) :
    (encodeClState c ell qs).length = qs.length * clEntryWords c ell := by
  unfold encodeClState
  induction qs with
  | nil => simp
  | cons q rest ih =>
    simp only [List.flatMap_cons, List.length_append,
      encodeClEntry_length (h q List.mem_cons_self),
      ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')), List.length_cons]
    ring

lemma encodeClAdj_getD {M : ℕ} {H : FinGraph} {i j : ℕ} (hi : i < M) (hj : j < M) :
    (encodeClAdj M H).getD (i * M + j) 0 =
      match (H.verts.sort (· ≤ ·))[i]?, (H.verts.sort (· ≤ ·))[j]? with
      | some u, some v => if H.toSimpleGraph.Adj u v then 1 else 0
      | _, _ => 0 := by
  unfold encodeClAdj
  have hMpos : 0 < M := by wr_omega
  have hidx : i * M + j < M * M := by wr_nlinarith
  rw [List.getD_eq_getElem _ 0 (by simp [hidx])]
  simp only [List.getElem_map, List.getElem_range]
  have hdiv : (i * M + j) / M = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * M + j) % M = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod]

lemma encodeClAdj_getD_lt {M : ℕ} {H : FinGraph} (hM : H.verts.card ≤ M) {i j : ℕ}
    (hi : i < H.verts.card) (hj : j < H.verts.card) :
    (encodeClAdj M H).getD (i * M + j) 0 =
      if H.toSimpleGraph.Adj ((H.verts.sort (· ≤ ·)).getD i 0) ((H.verts.sort (· ≤ ·)).getD j 0)
      then 1 else 0 := by
  have hlen : (H.verts.sort (· ≤ ·)).length = H.verts.card := Finset.length_sort _
  rw [encodeClAdj_getD (by wr_omega) (by wr_omega)]
  rw [List.getElem?_eq_getElem (by wr_omega), List.getElem?_eq_getElem (by wr_omega),
    List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 (by wr_omega)]

/-- Validity of a closure-automaton entry `(p, H)` with respect to parameter `c` and
boundary `X`: `H` is canonical, `X ⊆ H.verts`, and `|H.verts \ X| ≤ c`. -/
def ClEntryValid (c _ell : ℕ) (X : Finset ℕ) (q : ℕ × FinGraph) : Prop :=
  q.2.IsCanonical ∧ X ⊆ q.2.verts ∧ (q.2.verts \ X).card ≤ c

lemma clEntryValid_card_le {c ell : ℕ} {X : Finset ℕ} {q : ℕ × FinGraph}
    (hX : X.card ≤ ell + 1) (hv : ClEntryValid c ell X q) :
    q.2.verts.card ≤ clMaxVerts c ell := by
  have h1 := Finset.card_sdiff_add_card_eq_card hv.2.1
  unfold clMaxVerts
  have := hv.2.2
  wr_omega

/-- List representation of a `ClosureState` `S` with boundary `X`: pairwise non-`FixBndIso X`,
exact membership in `S`, and every entry satisfies `ClEntryValid c ell X`. -/
def ClStateRep (c ell : ℕ) (X : Finset ℕ) (qs : List (ℕ × FinGraph)) (S : ClosureState) : Prop :=
  qs.Pairwise (fun a b => ¬ FixBndIso X a.2 b.2) ∧
  (∀ q, q ∈ qs ↔ q ∈ S) ∧
  (∀ q ∈ qs, ClEntryValid c ell X q)

lemma clStateRep_nodup {c ell : ℕ} {X : Finset ℕ} {qs : List (ℕ × FinGraph)} {S : ClosureState}
    (hrep : ClStateRep c ell X qs S) : qs.Nodup := by
  refine List.Pairwise.imp_of_mem ?_ hrep.1
  intro a b ha _ hnot heq
  subst heq
  exact hnot (fixBndIso_refl (hrep.2.2 a ha).2.1)

/-- Cardinality bound on any `ClStateRep` with `|X| ≤ ℓ + 1`: `qs.length ≤ clMaxStates c ell`. -/
theorem clStateRep_length_le {c ell : ℕ} {X : Finset ℕ} {qs : List (ℕ × FinGraph)}
    {S : ClosureState} (hX : X.card ≤ ell + 1) (hrep : ClStateRep c ell X qs S) :
    qs.length ≤ clMaxStates c ell := by
  let M := clMaxVerts c ell
  let bList := X.sort (· ≤ ·)
  let enc : ℕ × FinGraph → Fin (c + 1) × (Fin M → Fin M → Bool) := fun q =>
    let H := q.2
    let Y := H.verts \ X
    let k : Fin (c + 1) := if hk : Y.card ≤ c then ⟨Y.card, by wr_omega⟩ else ⟨0, by wr_omega⟩
    let vList := bList ++ Y.sort (· ≤ ·)
    let adj : Fin M → Fin M → Bool := fun i j =>
      match vList[i.1]?, vList[j.1]? with
      | some u, some v => decide (H.toSimpleGraph.Adj u v)
      | _, _ => false
    (k, adj)
  have hnodup_map : (qs.map enc).Nodup := by
    rw [List.nodup_map_iff_inj_on (clStateRep_nodup hrep)]
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    have hnotIso : ¬ FixBndIso X q₁.2 q₂.2 := by
      have hpw := hrep.1
      have : ∀ l : List (ℕ × FinGraph), l.Pairwise (fun a b => ¬ FixBndIso X a.2 b.2) →
          q₁ ∈ l → q₂ ∈ l → q₁ ≠ q₂ → ¬ FixBndIso X q₁.2 q₂.2 := by
        intro l; induction l with
        | nil => intro _ h; cases h
        | cons x xs ih =>
          intro hpw h1 h2 hne'
          rw [List.pairwise_cons] at hpw
          rcases List.mem_cons.mp h1 with rfl | h1'
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact absurd rfl hne'
            · exact hpw.1 q₂ h2'
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact fun h => hpw.1 q₁ h1' (fixBndIso_symm h)
            · exact ih hpw.2 h1' h2' hne'
      exact this qs hpw hq₁ hq₂ hne
    have hv1 := hrep.2.2 q₁ hq₁
    have hv2 := hrep.2.2 q₂ hq₂
    wr_set Y₁ := q₁.2.verts \ X
    wr_set Y₂ := q₂.2.verts \ X
    have hk_eq : Y₁.card = Y₂.card := by
      have h1 : (enc q₁).1.1 = Y₁.card := by simp [enc, Y₁, hv1.2.2]
      have h2 : (enc q₂).1.1 = Y₂.card := by simp [enc, Y₂, hv2.2.2]
      rw [← h1, ← h2, heq]
    have hadj_eq : ∀ i j : Fin M, (enc q₁).2 i j = (enc q₂).2 i j := fun i j =>
      congrFun (congrFun (congrArg Prod.snd heq) i) j
    let vList₁ := bList ++ Y₁.sort (· ≤ ·)
    let vList₂ := bList ++ Y₂.sort (· ≤ ·)
    have hnodup₁ : vList₁.Nodup := by
      rw [List.nodup_append]
      refine ⟨X.sort_nodup _, Y₁.sort_nodup _, fun a ha b' hb' he => ?_⟩
      subst he
      exact (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hb')).2 ((Finset.mem_sort _).mp ha)
    have hnodup₂ : vList₂.Nodup := by
      rw [List.nodup_append]
      refine ⟨X.sort_nodup _, Y₂.sort_nodup _, fun a ha b' hb' he => ?_⟩
      subst he
      exact (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hb')).2 ((Finset.mem_sort _).mp ha)
    have hlen₁ : vList₁.length = X.card + Y₁.card := by simp [vList₁, bList, Finset.length_sort]
    have hlen₂ : vList₂.length = X.card + Y₁.card := by simp [vList₂, bList, Finset.length_sort, hk_eq]
    have hmem₁ : ∀ u, u ∈ vList₁ ↔ u ∈ q₁.2.verts := fun u => by
      simp only [vList₁, bList, List.mem_append, Finset.mem_sort, Y₁, Finset.mem_sdiff]
      constructor
      · rintro (hu | ⟨hu, _⟩); exact hv1.2.1 hu; exact hu
      · intro hu; by_cases hx : u ∈ X; exact Or.inl hx; exact Or.inr ⟨hu, hx⟩
    have hmem₂ : ∀ u, u ∈ vList₂ ↔ u ∈ q₂.2.verts := fun u => by
      simp only [vList₂, bList, List.mem_append, Finset.mem_sort, Y₂, Finset.mem_sdiff]
      constructor
      · rintro (hu | ⟨hu, _⟩); exact hv2.2.1 hu; exact hu
      · intro hu; by_cases hx : u ∈ X; exact Or.inl hx; exact Or.inr ⟨hu, hx⟩
    let idx₁ : q₁.2.verts → Fin (X.card + Y₁.card) := fun u =>
      ⟨vList₁.idxOf u.1, by rw [← hlen₁]; exact List.idxOf_lt_length_iff.mpr ((hmem₁ u.1).mpr u.2)⟩
    let idx₂ : q₂.2.verts → Fin (X.card + Y₁.card) := fun u =>
      ⟨vList₂.idxOf u.1, by rw [← hlen₂]; exact List.idxOf_lt_length_iff.mpr ((hmem₂ u.1).mpr u.2)⟩
    let toF : q₁.2.verts → q₂.2.verts := fun u =>
      ⟨vList₂[(idx₁ u).1]'(by rw [hlen₂]; exact (idx₁ u).2), (hmem₂ _).mp (List.getElem_mem _)⟩
    let invF : q₂.2.verts → q₁.2.verts := fun u =>
      ⟨vList₁[(idx₂ u).1]'(by rw [hlen₁]; exact (idx₂ u).2), (hmem₁ _).mp (List.getElem_mem _)⟩
    have hleft : Function.LeftInverse invF toF := fun u => by
      apply Subtype.ext
      have hi : vList₂.idxOf (vList₂[(idx₁ u).1]'(by rw [hlen₂]; exact (idx₁ u).2)) = (idx₁ u).1 :=
        List.Nodup.idxOf_getElem hnodup₂ (idx₁ u).1 (by rw [hlen₂]; exact (idx₁ u).2)
      have hget : vList₁[(idx₁ u).1]'(by rw [hlen₁]; exact (idx₁ u).2) = u.1 :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem₁ u.1).mpr u.2))
      change vList₁[vList₂.idxOf (vList₂[(idx₁ u).1]'_)]'_ = u.1
      simp only [hi]; exact hget
    have hright : Function.RightInverse invF toF := fun u => by
      apply Subtype.ext
      have hi : vList₁.idxOf (vList₁[(idx₂ u).1]'(by rw [hlen₁]; exact (idx₂ u).2)) = (idx₂ u).1 :=
        List.Nodup.idxOf_getElem hnodup₁ (idx₂ u).1 (by rw [hlen₁]; exact (idx₂ u).2)
      have hget : vList₂[(idx₂ u).1]'(by rw [hlen₂]; exact (idx₂ u).2) = u.1 :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem₂ u.1).mpr u.2))
      change vList₂[vList₁.idxOf (vList₁[(idx₂ u).1]'_)]'_ = u.1
      simp only [hi]; exact hget
    let e : q₁.2.verts ≃ q₂.2.verts := ⟨toF, invF, hleft, hright⟩
    apply hnotIso
    refine ⟨hv1.2.1, hv2.2.1, e, ?_, ?_⟩
    · intro v hv _
      have hvb : v ∈ bList := (Finset.mem_sort _).mpr hv
      have hidx_lt : bList.idxOf v < bList.length := List.idxOf_lt_length_iff.mpr hvb
      have hidx_eq : vList₁.idxOf v = bList.idxOf v := List.idxOf_append_of_mem hvb
      change (bList ++ Y₂.sort (· ≤ ·))[vList₁.idxOf v]'_ = v
      simp only [hidx_eq]
      rw [List.getElem_append_left hidx_lt]
      exact List.getElem_idxOf hidx_lt
    · intro u₁ u₂
      have hM_ge : X.card + Y₁.card ≤ M := by
        have := hv1.2.2; dsimp only [Y₁]; unfold M clMaxVerts; wr_omega
      have hEq_b := hadj_eq ⟨(idx₁ u₁).1, by have := (idx₁ u₁).2; wr_omega⟩ ⟨(idx₁ u₂).1, by have := (idx₁ u₂).2; wr_omega⟩
      have hget1_1 : vList₁[(idx₁ u₁).1]? = some u₁.1 := by
        rw [List.getElem?_eq_getElem (by rw [hlen₁]; exact (idx₁ u₁).2)]
        congr 1; exact List.getElem_idxOf _
      have hget1_2 : vList₁[(idx₁ u₂).1]? = some u₂.1 := by
        rw [List.getElem?_eq_getElem (by rw [hlen₁]; exact (idx₁ u₂).2)]
        congr 1; exact List.getElem_idxOf _
      have hget2_1 : vList₂[(idx₁ u₁).1]? = some (e u₁).1 :=
        List.getElem?_eq_getElem (by rw [hlen₂]; exact (idx₁ u₁).2)
      have hget2_2 : vList₂[(idx₁ u₂).1]? = some (e u₂).1 :=
        List.getElem?_eq_getElem (by rw [hlen₂]; exact (idx₁ u₂).2)
      change (match vList₁[(idx₁ u₁).1]?, vList₁[(idx₁ u₂).1]? with
        | some u, some v => decide (q₁.2.toSimpleGraph.Adj u v) | _, _ => false) =
        (match vList₂[(idx₁ u₁).1]?, vList₂[(idx₁ u₂).1]? with
        | some u, some v => decide (q₂.2.toSimpleGraph.Adj u v) | _, _ => false) at hEq_b
      rw [hget1_1, hget1_2, hget2_1, hget2_2] at hEq_b
      simpa using hEq_b
  calc qs.length = (qs.map enc).length := (List.length_map _).symm
    _ = (qs.map enc).toFinset.card := (List.toFinset_card_of_nodup hnodup_map).symm
    _ ≤ Fintype.card (Fin (c + 1) × (Fin M → Fin M → Bool)) := Finset.card_le_univ _
    _ = clMaxStates c ell := by
        unfold clMaxStates M
        simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, pow_mul, sq]

/-! ## Sorted-List Helpers (`Pairwise (· < ·)`, diff, merge, lex order) -/

lemma finset_sort_pairwise_lt (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  (List.pairwise_and_iff.mpr ⟨S.pairwise_sort (· ≤ ·), S.sort_nodup (· ≤ ·)⟩).imp
    fun h => lt_of_le_of_ne h.1 h.2

lemma list_eq_of_pairwise_lt_mem_iff {l₁ l₂ : List ℕ}
    (hp₁ : l₁.Pairwise (· < ·)) (hp₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      have ⟨ha, has⟩ := List.pairwise_cons.mp hp₁
      have ⟨hb, hbs⟩ := List.pairwise_cons.mp hp₂
      have hab : a = b := by
        have ha2 : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb1 : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha2 with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb1 with rfl | hb'
          · rfl
          · have h1 := hb a ha'; have h2 := ha b hb'; wr_omega
      subst hab
      congr 1
      refine ih has hbs (fun x => ?_)
      constructor
      · intro hx
        have hxa : x ≠ a := fun h => lt_irrefl a (h ▸ ha x hx)
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem _ hx)) with rfl | hx'
        · exact absurd rfl hxa
        · exact hx'
      · intro hx
        have hxa : x ≠ a := fun h => lt_irrefl a (h ▸ hb x hx)
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem _ hx)) with rfl | hx'
        · exact absurd rfl hxa
        · exact hx'

lemma finset_sdiff_sort_eq_filter (A B : Finset ℕ) :
    (A \ B).sort (· ≤ ·) = (A.sort (· ≤ ·)).filter (fun x => decide (x ∉ B)) := by
  apply list_eq_of_pairwise_lt_mem_iff (finset_sort_pairwise_lt _)
    ((finset_sort_pairwise_lt A).filter _)
  intro x
  simp [Finset.mem_sort, Finset.mem_sdiff]

/-- Functional sorted deduplicating merge of two lists. -/
def sortedMergeAux : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _ + 1, [], bs => bs
  | _ + 1, as, [] => as
  | fuel + 1, a :: as, b :: bs =>
    if a < b then a :: sortedMergeAux fuel as (b :: bs)
    else if b < a then b :: sortedMergeAux fuel (a :: as) bs
    else a :: sortedMergeAux fuel as bs

/-- Sorted deduplicating merge of two lists `as` and `bs`. -/
def sortedMerge (as bs : List ℕ) : List ℕ :=
  sortedMergeAux (as.length + bs.length + 1) as bs

private lemma sortedMergeAux_spec : ∀ fuel as bs, as.length + bs.length < fuel →
    as.Pairwise (· < ·) → bs.Pairwise (· < ·) →
    (sortedMergeAux fuel as bs).Pairwise (· < ·) ∧
    ∀ x, x ∈ sortedMergeAux fuel as bs ↔ x ∈ as ∨ x ∈ bs := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; wr_omega
  | succ fuel ih =>
    intro as bs hlt hpa hpb
    cases as with
    | nil => simp [sortedMergeAux, hpb]
    | cons a as =>
      cases bs with
      | nil => simp [sortedMergeAux, hpa]
      | cons b bs =>
        have ⟨ha, has⟩ := List.pairwise_cons.mp hpa
        have ⟨hb, hbs⟩ := List.pairwise_cons.mp hpb
        simp only [sortedMergeAux]
        split_ifs with h1 h2
        · obtain ⟨hp', hm'⟩ := ih as (b :: bs) (by simp only [List.length_cons] at hlt ⊢; wr_omega) has hpb
          refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, hp'⟩, fun x => ?_⟩
          · rcases (hm' y).mp hy with hy1 | hy2
            · exact ha y hy1
            · rcases List.mem_cons.mp hy2 with rfl | hy2'
              · exact h1
              · exact lt_trans h1 (hb y hy2')
          · simp [hm', or_assoc]
        · obtain ⟨hp', hm'⟩ := ih (a :: as) bs (by simp only [List.length_cons] at hlt ⊢; wr_omega) hpa hbs
          refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, hp'⟩, fun x => ?_⟩
          · rcases (hm' y).mp hy with hy1 | hy2
            · rcases List.mem_cons.mp hy1 with rfl | hy1'
              · exact h2
              · exact lt_trans h2 (ha y hy1')
            · exact hb y hy2
          · simp only [List.mem_cons, hm']
            tauto
        · have hab : a = b := by wr_omega
          subst hab
          obtain ⟨hp', hm'⟩ := ih as bs (by simp only [List.length_cons] at hlt ⊢; wr_omega) has hbs
          refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, hp'⟩, fun x => ?_⟩
          · rcases (hm' y).mp hy with hy1 | hy2
            · exact ha y hy1
            · exact hb y hy2
          · simp only [List.mem_cons, hm']
            tauto

lemma finset_union_sort_eq_merge (A B : Finset ℕ) :
    (A ∪ B).sort (· ≤ ·) = sortedMerge (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) := by
  have ⟨hp, hm⟩ := sortedMergeAux_spec ((A.sort (· ≤ ·)).length + (B.sort (· ≤ ·)).length + 1)
    (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) (by wr_omega)
    (finset_sort_pairwise_lt A) (finset_sort_pairwise_lt B)
  apply list_eq_of_pairwise_lt_mem_iff (finset_sort_pairwise_lt _) hp
  intro x
  rw [Finset.mem_sort, Finset.mem_union, hm, Finset.mem_sort, Finset.mem_sort]

lemma sortedMergeAux_eq_of_lt {f1 f2 : ℕ} {as bs : List ℕ}
    (h1 : as.length + bs.length < f1) (h2 : as.length + bs.length < f2) :
    sortedMergeAux f1 as bs = sortedMergeAux f2 as bs := by
  induction f1 generalizing f2 as bs with
  | zero => wr_omega
  | succ f1 ih =>
    cases f2 with
    | zero => wr_omega
    | succ f2 =>
      cases as with
      | nil => rfl
      | cons a as =>
        cases bs with
        | nil => rfl
        | cons b bs =>
          simp only [sortedMergeAux]
          split_ifs
          · congr 1; exact ih (by simp only [List.length_cons] at h1 ⊢; wr_omega) (by simp only [List.length_cons] at h2 ⊢; wr_omega)
          · congr 1; exact ih (by simp only [List.length_cons] at h1 ⊢; wr_omega) (by simp only [List.length_cons] at h2 ⊢; wr_omega)
          · congr 1; exact ih (by simp only [List.length_cons] at h1 ⊢; wr_omega) (by simp only [List.length_cons] at h2 ⊢; wr_omega)

lemma sortedMerge_nil_left (bs : List ℕ) : sortedMerge [] bs = bs := by
  unfold sortedMerge; simp [sortedMergeAux]

lemma sortedMerge_nil_right (as : List ℕ) : sortedMerge as [] = as := by
  unfold sortedMerge; cases as <;> simp [sortedMergeAux]

lemma sortedMerge_cons_cons (a b : ℕ) (as bs : List ℕ) :
    sortedMerge (a :: as) (b :: bs) =
      if a < b then a :: sortedMerge as (b :: bs)
      else if b < a then b :: sortedMerge (a :: as) bs
      else a :: sortedMerge as bs := by
  unfold sortedMerge
  simp only [List.length_cons]
  have hstep : sortedMergeAux (as.length + 1 + (bs.length + 1) + 1) (a :: as) (b :: bs) =
      if a < b then a :: sortedMergeAux (as.length + 1 + (bs.length + 1)) as (b :: bs)
      else if b < a then b :: sortedMergeAux (as.length + 1 + (bs.length + 1)) (a :: as) bs
      else a :: sortedMergeAux (as.length + 1 + (bs.length + 1)) as bs := rfl
  rw [hstep]
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte]
    congr 1
    exact sortedMergeAux_eq_of_lt (by simp only [List.length_cons]; wr_omega)
      (by simp only [List.length_cons]; wr_omega)
  · by_cases hba : b < a
    · simp only [hab, hba, ↓reduceIte]
      rfl
    · simp only [hab, hba, ↓reduceIte]
      congr 1
      exact sortedMergeAux_eq_of_lt (by wr_omega) (by wr_omega)

lemma listLexLe_iff_common_prefix (l₁ l₂ : List ℕ) :
    (l₁ = l₂ ∨ List.Lex (· < ·) l₁ l₂) ↔
      (∃ i, i < l₁.length ∧ i < l₂.length ∧
        (∀ j < i, l₁.getD j 0 = l₂.getD j 0) ∧ l₁.getD i 0 < l₂.getD i 0) ∨
      ((∀ j < min l₁.length l₂.length, l₁.getD j 0 = l₂.getD j 0) ∧ l₁.length ≤ l₂.length) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons b bs =>
      constructor
      · intro _; right; simp
      · intro _; exact Or.inr List.Lex.nil
  | cons a as ih =>
    cases l₂ with
    | nil =>
      constructor
      · rintro (h | h) <;> cases h
      · rintro (⟨i, _, hlt, _⟩ | ⟨_, hle⟩) <;> simp at *
    | cons b bs =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · constructor
        · intro _
          left; refine ⟨0, by simp, by simp, fun j hj => by wr_omega, by simpa using hab⟩
        · intro _; exact Or.inr (.rel hab)
      · have ih' := ih bs
        constructor
        · intro h
          have hsub : as = bs ∨ List.Lex (· < ·) as bs := by
            rcases h with heq | hlex
            · left; exact (List.cons.inj heq).2
            · cases hlex with
              | rel hlt => exact absurd hlt (lt_irrefl _)
              | cons h' => exact Or.inr h'
          rcases ih'.mp hsub with ⟨i, hi1, hi2, hpre, hlt⟩ | ⟨hpre, hle⟩
          · left
            refine ⟨i + 1, by simp; wr_omega, by simp; wr_omega, fun j hj => ?_, ?_⟩
            · cases j with
              | zero => simp
              | succ j => simpa using hpre j (by wr_omega)
            · simpa using hlt
          · right
            refine ⟨fun j hj => ?_, by simp; wr_omega⟩
            cases j with
            | zero => simp
            | succ j =>
              have hj' : j < min as.length bs.length := by simp only [List.length_cons] at hj; wr_omega
              simpa using hpre j hj'
        · intro h
          have hsub : as = bs ∨ List.Lex (· < ·) as bs := ih'.mpr (by
            rcases h with ⟨i, hi1, hi2, hpre, hlt⟩ | ⟨hpre, hle⟩
            · cases i with
              | zero => simp at hlt
              | succ i =>
                left
                refine ⟨i, by simp at hi1; wr_omega, by simp at hi2; wr_omega, fun j hj => ?_, by simpa using hlt⟩
                simpa using hpre (j + 1) (by wr_omega)
            · right
              refine ⟨fun j hj => ?_, by simp at hle; wr_omega⟩
              have hj' : j + 1 < min (a :: as).length (a :: bs).length := by
                simp only [List.length_cons]; wr_omega
              simpa using hpre (j + 1) hj')
          rcases hsub with rfl | hlex
          · exact Or.inl rfl
          · exact Or.inr (.cons hlex)
      · constructor
        · rintro (heq | hlex)
          · cases heq; exact absurd rfl (ne_of_gt hba)
          · cases hlex with
            | rel hlt => wr_omega
            | cons _ => exact absurd rfl (ne_of_gt hba)
        · rintro (⟨i, _, _, hpre, hlt⟩ | ⟨hpre, _⟩)
          · cases i with
            | zero => simp at hlt; wr_omega
            | succ i => have := hpre 0 (by wr_omega); simp at this; wr_omega
          · have := hpre 0 (by simp); simp at this; wr_omega

/-! ## Permutation Characterization of `FixBndIso` -/

/-- Check whether `π : List ℕ` (length `r`) encodes a valid boundary-fixing isomorphism between
`H₁` and `H₂` with boundary `X`. -/
def IsIsoPerm (X : Finset ℕ) (H₁ H₂ : FinGraph) (π : List ℕ) : Prop :=
  let xList := X.sort (· ≤ ·)
  let y1 := (H₁.verts \ X).sort (· ≤ ·)
  let y2 := (H₂.verts \ X).sort (· ≤ ·)
  let lx := xList.length
  let r := y1.length
  OdoValid π (List.replicate r r) ∧ π.Nodup ∧
  ∀ a b, a < lx + r → b < lx + r →
    (H₁.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD b 0) ↔
     H₂.toSimpleGraph.Adj
       ((xList ++ y2).getD (if a < lx then a else lx + π.getD (a - lx) 0) 0)
       ((xList ++ y2).getD (if b < lx then b else lx + π.getD (b - lx) 0) 0))

lemma fixBndIso_iff_exists_isIsoPerm {X : Finset ℕ} {H₁ H₂ : FinGraph}
    (hb₁ : X ⊆ H₁.verts) (hb₂ : X ⊆ H₂.verts) :
    FixBndIso X H₁ H₂ ↔
      H₁.verts.card = H₂.verts.card ∧ ∃ π : List ℕ, IsIsoPerm X H₁ H₂ π := by
  let xList := X.sort (· ≤ ·)
  let y1 := (H₁.verts \ X).sort (· ≤ ·)
  let y2 := (H₂.verts \ X).sort (· ≤ ·)
  let lx := xList.length
  let r := y1.length
  have hlx : lx = X.card := Finset.length_sort _
  have hr1 : r = (H₁.verts \ X).card := Finset.length_sort _
  have hr2 : y2.length = (H₂.verts \ X).card := Finset.length_sort _
  have hnodup1 : (xList ++ y1).Nodup := by
    rw [List.nodup_append]
    refine ⟨X.sort_nodup _, (H₁.verts \ X).sort_nodup _, fun a ha b hb he => ?_⟩
    subst he
    exact (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hb)).2 ((Finset.mem_sort _).mp ha)
  have hnodup2 : (xList ++ y2).Nodup := by
    rw [List.nodup_append]
    refine ⟨X.sort_nodup _, (H₂.verts \ X).sort_nodup _, fun a ha b hb he => ?_⟩
    subst he
    exact (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hb)).2 ((Finset.mem_sort _).mp ha)
  have hmem1 : ∀ u, u ∈ xList ++ y1 ↔ u ∈ H₁.verts := fun u => by
    simp only [xList, y1, List.mem_append, Finset.mem_sort, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩); exact hb₁ h; exact h
    · intro h; by_cases hx : u ∈ X; exact Or.inl hx; exact Or.inr ⟨h, hx⟩
  have hmem2 : ∀ u, u ∈ xList ++ y2 ↔ u ∈ H₂.verts := fun u => by
    simp only [xList, y2, List.mem_append, Finset.mem_sort, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩); exact hb₂ h; exact h
    · intro h; by_cases hx : u ∈ X; exact Or.inl hx; exact Or.inr ⟨h, hx⟩
  constructor
  · intro hiso
    have hcard := fixBndIso_card_verts hiso
    have hr_eq : y2.length = r := by
      have := fixBndIso_card_sdiff hiso; wr_omega
    refine ⟨hcard, ?_⟩
    obtain ⟨_, _, e, hfix, hadj⟩ := hiso
    let π' : List ℕ := (List.finRange r).map fun j =>
      let u : H₁.verts := ⟨y1[j.1]'j.2, (hmem1 _).mp (List.mem_append_right _ (List.getElem_mem _))⟩
      y2.idxOf (e u).1
    have he_y : ∀ (j : Fin r), (e ⟨y1[j.1]'j.2, (hmem1 _).mp (List.mem_append_right _ (List.getElem_mem _))⟩).1 ∈ y2 := by
      intro j
      have hu_sdiff : y1[j.1]'j.2 ∈ H₁.verts \ X := (Finset.mem_sort _).mp (List.getElem_mem _)
      have hu_mem : y1[j.1]'j.2 ∈ H₁.verts := (Finset.mem_sdiff.mp hu_sdiff).1
      have hnotX : (e ⟨y1[j.1]'j.2, hu_mem⟩).1 ∉ X := by
        intro hmemX
        wr_set w := (e ⟨y1[j.1]'j.2, hu_mem⟩).1
        have he1 : e ⟨w, hb₁ hmemX⟩ = ⟨w, hb₂ hmemX⟩ := Subtype.ext (hfix w hmemX _)
        have hinj := e.injective (he1.trans (Subtype.ext rfl))
        have hwu : w = y1[j.1]'j.2 := congrArg Subtype.val hinj
        exact (Finset.mem_sdiff.mp hu_sdiff).2 (hwu ▸ hmemX)
      exact (Finset.mem_sort _).mpr (Finset.mem_sdiff.mpr ⟨(e _).2, hnotX⟩)
    refine ⟨π', ?_, ?_, ?_⟩
    · refine ⟨by simp only [π', List.length_map, List.length_finRange, List.length_replicate]; rfl, fun i hi => ?_⟩
      simp only [π', List.length_map, List.length_finRange] at hi
      simp only [π', List.getElem_map, List.getElem_finRange, List.getElem_replicate]
      exact lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr (he_y ⟨i, hi⟩)) hr_eq
    · rw [List.nodup_map_iff_inj_on (List.nodup_finRange r)]
      intro j₁ _ j₂ _ heq
      have hget1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (he_y j₁))
      have hget2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (he_y j₂))
      have hmem_j1 : y1[j₁.1]'j₁.2 ∈ H₁.verts := (hmem1 _).mp (List.mem_append_right _ (List.getElem_mem _))
      have hmem_j2 : y1[j₂.1]'j₂.2 ∈ H₁.verts := (hmem1 _).mp (List.mem_append_right _ (List.getElem_mem _))
      have hval : (e ⟨y1[j₁.1]'j₁.2, hmem_j1⟩).1 = (e ⟨y1[j₂.1]'j₂.2, hmem_j2⟩).1 := by
        rw [← hget1, ← hget2]; simp only [heq]
      have hu_eq : y1[j₁.1]'j₁.2 = y1[j₂.1]'j₂.2 := congrArg Subtype.val (e.injective (Subtype.ext hval))
      have h1 := List.Nodup.idxOf_getElem ((H₁.verts \ X).sort_nodup _) j₁.1 j₁.2
      have h2 := List.Nodup.idxOf_getElem ((H₁.verts \ X).sort_nodup _) j₂.1 j₂.2
      ext; rw [← h1, ← h2, hu_eq]
    · intro a b ha hb
      have hmap : ∀ c (hc : c < lx + r),
          (xList ++ y2).getD (if c < lx then c else lx + π'.getD (c - lx) 0) 0 =
          (e ⟨(xList ++ y1).getD c 0, (hmem1 _).mp (by
            rw [List.getD_eq_getElem _ 0 (by simp only [List.length_append]; wr_omega)]; exact List.getElem_mem _)⟩).1 := by
        intro c hc
        by_cases hcl : c < lx
        · simp only [hcl, ↓reduceIte]
          have h1 : (xList ++ y1).getD c 0 = xList[c]'hcl := by
            rw [List.getD_eq_getElem _ 0 (by simp only [List.length_append]; wr_omega), List.getElem_append_left hcl]
          have h2 : (xList ++ y2).getD c 0 = xList[c]'hcl := by
            rw [List.getD_eq_getElem _ 0 (by simp only [List.length_append, hr_eq]; wr_omega), List.getElem_append_left hcl]
          rw [h2]
          have hmemX : xList[c]'hcl ∈ X := (Finset.mem_sort _).mp (List.getElem_mem _)
          have hmem_c : (xList ++ y1).getD c 0 ∈ H₁.verts := h1 ▸ hb₁ hmemX
          have hfix_c := hfix (xList[c]'hcl) hmemX (hb₁ hmemX)
          have hsub : (⟨(xList ++ y1).getD c 0, hmem_c⟩ : H₁.verts) = ⟨xList[c]'hcl, hb₁ hmemX⟩ :=
            Subtype.ext h1
          rw [hsub, hfix_c]
        · simp only [hcl, ↓reduceIte]
          have hc_lt : c - lx < r := by wr_omega
          have h1 : (xList ++ y1).getD c 0 = y1[c - lx]'hc_lt := by
            rw [List.getD_eq_getElem _ 0 (by simp only [List.length_append]; wr_omega), List.getElem_append_right (by wr_omega)]
          have hmem_y : y1[c - lx]'hc_lt ∈ H₁.verts :=
            (hmem1 _).mp (List.mem_append_right _ (List.getElem_mem _))
          have hpi : π'.getD (c - lx) 0 = y2.idxOf (e ⟨y1[c - lx]'hc_lt, hmem_y⟩).1 := by
            rw [List.getD_eq_getElem _ 0 (by simp [π', hc_lt])]
            simp [π']
          have hidx_lt : y2.idxOf (e ⟨y1[c - lx]'hc_lt, hmem_y⟩).1 < y2.length :=
            List.idxOf_lt_length_iff.mpr (he_y ⟨c - lx, hc_lt⟩)
          rw [hpi, List.getD_eq_getElem _ 0 (by simp [lx]; wr_omega),
            List.getElem_append_right (by wr_omega)]
          simp only [lx, Nat.add_sub_cancel_left]
          rw [List.getElem_idxOf hidx_lt]
          congr 2; exact Subtype.ext h1.symm
      change H₁.toSimpleGraph.Adj ((xList ++ y1).getD a 0) ((xList ++ y1).getD b 0) ↔
        H₂.toSimpleGraph.Adj ((xList ++ y2).getD (if a < lx then a else lx + π'.getD (a - lx) 0) 0)
          ((xList ++ y2).getD (if b < lx then b else lx + π'.getD (b - lx) 0) 0)
      have ha1 : (xList ++ y1).getD a 0 ∈ H₁.verts :=
        (hmem1 _).mp (by rw [List.getD_eq_getElem _ 0 (by simp only [List.length_append]; wr_omega)]; exact List.getElem_mem _)
      have hb1' : (xList ++ y1).getD b 0 ∈ H₁.verts :=
        (hmem1 _).mp (by rw [List.getD_eq_getElem _ 0 (by simp only [List.length_append]; wr_omega)]; exact List.getElem_mem _)
      rw [hmap a ha, hmap b hb]
      exact hadj ⟨(xList ++ y1).getD a 0, ha1⟩ ⟨(xList ++ y1).getD b 0, hb1'⟩
  · rintro ⟨hcard, π, hval, hnd, hadj⟩
    have hr_eq : y2.length = r := by
      have h1 := Finset.card_sdiff_add_card_eq_card hb₁
      have h2 := Finset.card_sdiff_add_card_eq_card hb₂
      wr_omega
    have hpi_len : π.length = r := by
      have := hval.1; rw [List.length_replicate] at this; exact this
    have hpi_lt : ∀ j (hj : j < r), π[j]'(by wr_omega) < r := fun j hj => by
      have := hval.2 j (by wr_omega)
      rw [List.getElem_replicate] at this
      exact this
    let fFin : Fin r → Fin r := fun j => ⟨π[j.1]'(by wr_omega), hpi_lt j.1 j.2⟩
    have hf_inj : Function.Injective fFin := by
      intro j₁ j₂ heq
      have hveq : π[j₁.1]'(by wr_omega) = π[j₂.1]'(by wr_omega) := congrArg Fin.val heq
      have h1 := List.Nodup.idxOf_getElem hnd j₁.1 (by wr_omega)
      have h2 := List.Nodup.idxOf_getElem hnd j₂.1 (by wr_omega)
      ext; rw [← h1, ← h2, hveq]
    let eFin : Fin r ≃ Fin r := Equiv.ofBijective fFin (Finite.injective_iff_bijective.mp hf_inj)
    let mapIdx : Fin (lx + r) ≃ Fin (lx + r) :=
      { toFun := fun a => if ha : a.1 < lx then a else ⟨lx + (eFin ⟨a.1 - lx, by wr_omega⟩).1, by wr_omega⟩
        invFun := fun b => if hb : b.1 < lx then b else ⟨lx + (eFin.symm ⟨b.1 - lx, by wr_omega⟩).1, by wr_omega⟩
        left_inv := fun a => by
          ext; dsimp only
          by_cases ha : a.1 < lx
          · simp [ha]
          · simp only [ha, ↓reduceDIte, show ¬ (lx + (eFin ⟨a.1 - lx, by wr_omega⟩).1 < lx) by wr_omega,
              Nat.add_sub_cancel_left]
            have h1 : (⟨(eFin ⟨a.1 - lx, by wr_omega⟩).1, (eFin ⟨a.1 - lx, by wr_omega⟩).2⟩ : Fin r) =
                eFin ⟨a.1 - lx, by wr_omega⟩ := rfl
            rw [h1, Equiv.symm_apply_apply]; dsimp only; wr_omega
        right_inv := fun b => by
          ext; dsimp only
          by_cases hb : b.1 < lx
          · simp [hb]
          · simp only [hb, ↓reduceDIte, show ¬ (lx + (eFin.symm ⟨b.1 - lx, by wr_omega⟩).1 < lx) by wr_omega,
              Nat.add_sub_cancel_left]
            have h1 : (⟨(eFin.symm ⟨b.1 - lx, by wr_omega⟩).1, (eFin.symm ⟨b.1 - lx, by wr_omega⟩).2⟩ : Fin r) =
                eFin.symm ⟨b.1 - lx, by wr_omega⟩ := rfl
            rw [h1, Equiv.apply_symm_apply]; dsimp only; wr_omega }
    have hlen1 : (xList ++ y1).length = lx + r := by simp [lx, r]
    have hlen2 : (xList ++ y2).length = lx + r := by simp [lx, hr_eq]
    let toIdx1 : H₁.verts ≃ Fin (lx + r) :=
      { toFun := fun u => ⟨(xList ++ y1).idxOf u.1, by rw [← hlen1]; exact List.idxOf_lt_length_iff.mpr ((hmem1 u.1).mpr u.2)⟩
        invFun := fun i => ⟨(xList ++ y1)[i.1]'(by wr_omega), (hmem1 _).mp (List.getElem_mem _)⟩
        left_inv := fun u => Subtype.ext (List.getElem_idxOf _)
        right_inv := fun i => Fin.ext (List.Nodup.idxOf_getElem hnodup1 i.1 (by wr_omega)) }
    let toIdx2 : H₂.verts ≃ Fin (lx + r) :=
      { toFun := fun u => ⟨(xList ++ y2).idxOf u.1, by rw [← hlen2]; exact List.idxOf_lt_length_iff.mpr ((hmem2 u.1).mpr u.2)⟩
        invFun := fun i => ⟨(xList ++ y2)[i.1]'(by wr_omega), (hmem2 _).mp (List.getElem_mem _)⟩
        left_inv := fun u => Subtype.ext (List.getElem_idxOf _)
        right_inv := fun i => Fin.ext (List.Nodup.idxOf_getElem hnodup2 i.1 (by wr_omega)) }
    let e : H₁.verts ≃ H₂.verts := (toIdx1.trans mapIdx).trans toIdx2.symm
    refine ⟨hb₁, hb₂, e, ?_, ?_⟩
    · intro v hv h1
      have hvx : v ∈ xList := (Finset.mem_sort _).mpr hv
      have hi_lt : xList.idxOf v < lx := List.idxOf_lt_length_iff.mpr hvx
      have hi_eq : (xList ++ y1).idxOf v = xList.idxOf v := List.idxOf_append_of_mem hvx
      change (xList ++ y2)[(mapIdx (toIdx1 ⟨v, h1⟩)).1]'_ = v
      have hmi : (mapIdx (toIdx1 ⟨v, h1⟩)).1 = xList.idxOf v := by
        simp [mapIdx, toIdx1, hi_eq, hi_lt]
      simp only [hmi]
      rw [List.getElem_append_left hi_lt]
      exact List.getElem_idxOf hi_lt
    · intro u₁ u₂
      wr_set a := (toIdx1 u₁).1
      wr_set b := (toIdx1 u₂).1
      have ha : a < lx + r := (toIdx1 u₁).2
      have hb : b < lx + r := (toIdx1 u₂).2
      have hu1 : (xList ++ y1).getD a 0 = u₁.1 := by
        rw [List.getD_eq_getElem _ 0 (by wr_omega)]; exact List.getElem_idxOf _
      have hu2 : (xList ++ y1).getD b 0 = u₂.1 := by
        rw [List.getD_eq_getElem _ 0 (by wr_omega)]; exact List.getElem_idxOf _
      have hm_eq : ∀ (c : Fin (lx + r)),
          (mapIdx c).1 = if c.1 < lx then c.1 else lx + π.getD (c.1 - lx) 0 := fun c => by
        by_cases hc : c.1 < lx
        · simp [mapIdx, hc]
        · simp only [hc, ↓reduceIte]
          change (if ha : c.1 < lx then c else ⟨lx + (eFin ⟨c.1 - lx, by wr_omega⟩).1, by wr_omega⟩).1 = _
          simp only [hc, ↓reduceDIte, eFin, Equiv.ofBijective_apply, fFin]
          rw [List.getD_eq_getElem _ 0 (by wr_omega)]
      have he1 : (e u₁).1 = (xList ++ y2).getD (if a < lx then a else lx + π.getD (a - lx) 0) 0 := by
        change (xList ++ y2)[(mapIdx (toIdx1 u₁)).1]'_ = _
        rw [List.getD_eq_getElem _ 0 (by rw [← hm_eq (toIdx1 u₁)]; wr_omega)]
        congr 1; exact hm_eq (toIdx1 u₁)
      have he2 : (e u₂).1 = (xList ++ y2).getD (if b < lx then b else lx + π.getD (b - lx) 0) 0 := by
        change (xList ++ y2)[(mapIdx (toIdx1 u₂)).1]'_ = _
        rw [List.getD_eq_getElem _ 0 (by rw [← hm_eq (toIdx1 u₂)]; wr_omega)]
        congr 1; exact hm_eq (toIdx1 u₂)
      rw [he1, he2, ← hu1, ← hu2]
      exact hadj a b ha hb

/-! ## Restricted Floyd–Warshall Characterization of `torso` -/

/-- Restricted Floyd–Warshall reachability relation `fwRel G vList A w i j`:
`true` iff there is a nontrivial walk in `G[vList]` from `vList[i]` to `vList[j]` whose strict
internal vertices all lie in `{vList[t] | t < w} \ A`. -/
noncomputable def fwRel (G : SimpleGraph ℕ) (vList : List ℕ) (A : Finset ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, i, j =>
      decide (i < vList.length ∧ j < vList.length ∧ G.Adj (vList.getD i 0) (vList.getD j 0))
  | w + 1, i, j =>
      if vList.getD w 0 ∈ A then fwRel G vList A w i j
      else fwRel G vList A w i j || (fwRel G vList A w i w && fwRel G vList A w w j)

/-- Walk predicate corresponding to `fwRel G vList A w i j`: a walk of length `≥ 1` in `G` whose
vertices lie in `vList` and whose strict internal vertices (`support.tail.dropLast`) all appear at
some index `< w` in `vList` and lie outside `A`. -/
def FwWalk (G : SimpleGraph ℕ) (vList : List ℕ) (A : Finset ℕ) (w i j : ℕ) : Prop :=
  i < vList.length ∧ j < vList.length ∧
  ∃ p : G.Walk (vList.getD i 0) (vList.getD j 0),
    1 ≤ p.length ∧
    (∀ u ∈ p.support, u ∈ vList) ∧
    (∀ u ∈ p.support.tail.dropLast, ∃ t < w, vList.getD t 0 = u ∧ u ∉ A)

private lemma walk_support_eq_dropLast_append_end {G : SimpleGraph ℕ} {a b : ℕ} (p : G.Walk a b) :
    p.support = p.support.dropLast ++ [b] := by
  have h := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil p)
  rw [SimpleGraph.Walk.getLast_support p] at h
  exact h.symm

private lemma walk_adj_of_length_ge_one_empty_int {G : SimpleGraph ℕ} {s t : ℕ}
    (p : G.Walk s t) (hp1 : 1 ≤ p.length) (hint : p.support.tail.dropLast = []) : G.Adj s t := by
  cases p with
  | nil => simp at hp1
  | @cons _ b _ hab p' =>
    cases p' with
    | nil => exact hab
    | cons _ p'' =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons,
        List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil p'')] at hint
      cases hint

private lemma walk_internal_mem_or_end {G : SimpleGraph ℕ} {s t u : ℕ}
    (p : G.Walk s t) (hp1 : 1 ≤ p.length) (hu : u ∈ p.support) :
    u = s ∨ u = t ∨ u ∈ p.support.tail.dropLast := by
  cases p with
  | nil => simp at hp1
  | @cons _ b _ hab p' =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact Or.inl rfl
    · rw [walk_support_eq_dropLast_append_end p', List.mem_append, List.mem_singleton] at hu'
      rcases hu' with hdl | rfl
      · exact Or.inr (Or.inr (by simpa [SimpleGraph.Walk.support_cons] using hdl))
      · exact Or.inr (Or.inl rfl)

private lemma walk_toPath_internal_ne_ends {G : SimpleGraph ℕ} {s t : ℕ}
    (q : G.Walk s t) (hnd : q.support.Nodup) {u : ℕ} (hu : u ∈ q.support.tail.dropLast) :
    u ∈ q.support ∧ u ≠ s ∧ u ≠ t := by
  cases q with
  | nil => simp at hu
  | @cons _ b _ hab r =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hu
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hu_r : u ∈ r.support := List.dropLast_subset _ hu
    have hnd_r := hnd.2
    rw [walk_support_eq_dropLast_append_end r, List.nodup_append] at hnd_r
    refine ⟨by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hu_r,
      fun heq => hnd.1 (heq ▸ hu_r),
      fun heq => hnd_r.2.2 u hu t (List.mem_singleton_self t) heq⟩

private lemma walk_length_pos_of_ne {G : SimpleGraph ℕ} {s t : ℕ} (q : G.Walk s t) (hne : s ≠ t) :
    1 ≤ q.length := by
  cases q with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

private lemma mem_support_tail_dropLast_append {G : SimpleGraph ℕ} {a b c : ℕ}
    (p : G.Walk a b) (q : G.Walk b c) (hp : 1 ≤ p.length) (hq : 1 ≤ q.length) {u : ℕ} :
    u ∈ (p.append q).support.tail.dropLast →
      u ∈ p.support.tail.dropLast ∨ u = b ∨ u ∈ q.support.tail.dropLast := by
  intro hu
  have h1 : (p.append q).support = p.support.dropLast ++ q.support := by
    rw [SimpleGraph.Walk.support_append]
    cases p with
    | nil => simp at hp
    | cons _ p' =>
      cases q with
      | nil => simp at hq
      | cons _ q' =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        have hdrop_cons : (a :: p'.support).dropLast = a :: p'.support.dropLast :=
          List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil p')
        rw [hdrop_cons, List.cons_append, List.cons_append]
        congr 1
        conv_lhs => rw [walk_support_eq_dropLast_append_end p']
        rw [List.append_assoc, List.singleton_append]
  rw [h1] at hu
  cases p with
  | nil => simp at hp
  | cons _ p' =>
    have hdrop_cons : (a :: p'.support).dropLast = a :: p'.support.dropLast :=
      List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil p')
    rw [SimpleGraph.Walk.support_cons, hdrop_cons, List.cons_append, List.tail_cons,
      List.dropLast_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil q)] at hu
    rcases List.mem_append.mp hu with hu1 | hu2
    · left; simpa [SimpleGraph.Walk.support_cons] using hu1
    · cases q with
      | nil => simp at hq
      | cons _ q' =>
        rw [SimpleGraph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q')] at hu2
        rcases List.mem_cons.mp hu2 with rfl | hu2'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simpa [SimpleGraph.Walk.support_cons] using hu2'))

private lemma split_walk_at_internal {G : SimpleGraph ℕ} {s t v : ℕ} (p : G.Walk s t)
    (hp1 : 1 ≤ p.length) (hv : v ∈ p.support.tail.dropLast) :
    ∃ (p1 : G.Walk s v) (p2 : G.Walk v t),
      1 ≤ p1.length ∧ 1 ≤ p2.length ∧ p1.length + p2.length = p.length ∧
      (∀ u ∈ p1.support, u ∈ p.support) ∧
      (∀ u ∈ p2.support, u ∈ p.support) ∧
      (∀ u ∈ p1.support.tail.dropLast, u ∈ p.support.tail.dropLast ∧ u ≠ v) ∧
      (∀ u ∈ p2.support.tail.dropLast, u ∈ p.support.tail.dropLast) := by
  cases p with
  | nil => simp at hp1
  | @cons _ b _ hab p' =>
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hv
    have hv_p' : v ∈ p'.support := List.dropLast_subset _ hv
    let p1' := p'.takeUntil v hv_p'
    let p2 := p'.dropUntil v hv_p'
    let p1 : G.Walk s v := .cons hab p1'
    have hspec : p1'.append p2 = p' := SimpleGraph.Walk.take_spec p' hv_p'
    have hlen_sum : p1'.length + p2.length = p'.length := by
      rw [← SimpleGraph.Walk.length_append, hspec]
    have hp2_pos : 1 ≤ p2.length := by
      by_contra h0
      have h0' : p2.length = 0 := by wr_omega
      have hp2_nil : p2.support = [v] := by
        cases hq : p2 with
        | nil => simp
        | cons _ _ => rw [hq] at h0'; simp at h0'
      have hsupp_eq : p1'.support = p'.support := by
        have h1 := congrArg SimpleGraph.Walk.support hspec
        rw [SimpleGraph.Walk.support_append, hp2_nil, List.tail_cons, List.append_nil] at h1
        exact h1
      have hcnt := SimpleGraph.Walk.count_support_takeUntil_eq_one p' hv_p'
      rw [walk_support_eq_dropLast_append_end p1', List.count_append, List.count_singleton_self] at hcnt
      have hpos : 0 < List.count v p1'.support.dropLast :=
        List.count_pos_iff.mpr (by rw [hsupp_eq]; exact hv)
      wr_omega
    have hsp_split : p'.support = p1'.support.dropLast ++ p2.support := by
      have h1 := congrArg SimpleGraph.Walk.support hspec
      rw [SimpleGraph.Walk.support_append] at h1
      cases hp2_eq : p2 with
      | nil => rw [hp2_eq] at hp2_pos; simp at hp2_pos
      | cons _ q' =>
        rw [← h1, hp2_eq, SimpleGraph.Walk.support_cons, List.tail_cons]
        conv_lhs => rw [walk_support_eq_dropLast_append_end p1']
        rw [List.append_assoc, List.singleton_append]
    refine ⟨p1, p2, by simp [p1], hp2_pos, by simp [p1]; wr_omega, ?_, ?_, ?_, ?_⟩
    · intro u hu
      simp only [p1, SimpleGraph.Walk.support_cons, List.mem_cons] at hu ⊢
      rcases hu with rfl | hu'
      · exact Or.inl rfl
      · exact Or.inr (SimpleGraph.Walk.support_takeUntil_subset_support p' hv_p' hu')
    · intro u hu
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.support_dropUntil_subset_support p' hv_p' hu)
    · intro u hu
      simp only [p1, SimpleGraph.Walk.support_cons, List.tail_cons] at hu ⊢
      refine ⟨?_, ?_⟩
      · rw [hsp_split, List.dropLast_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil p2)]
        exact List.mem_append_left _ hu
      · intro rfl
        have hcnt := SimpleGraph.Walk.count_support_takeUntil_eq_one p' hv_p'
        rw [walk_support_eq_dropLast_append_end p1', List.count_append, List.count_singleton_self] at hcnt
        have hpos : 0 < List.count u p1'.support.dropLast := List.count_pos_iff.mpr hu
        wr_omega
    · intro u hu
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      rw [hsp_split, List.dropLast_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil p2)]
      refine List.mem_append_right _ ?_
      cases hp2_eq : p2 with
      | nil => rw [hp2_eq] at hp2_pos; simp at hp2_pos
      | cons _ q' =>
        rw [hp2_eq, SimpleGraph.Walk.support_cons, List.tail_cons] at hu
        rw [SimpleGraph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q')]
        exact List.mem_cons_of_mem _ hu

private lemma fwWalk_iff_split_last {G : SimpleGraph ℕ} {vList : List ℕ} {A : Finset ℕ}
    {w i j : ℕ} (hw : w < vList.length) (hwA : vList.getD w 0 ∉ A) :
    FwWalk G vList A (w + 1) i j ↔
      FwWalk G vList A w i j ∨ (FwWalk G vList A w i w ∧ FwWalk G vList A w w j) := by
  constructor
  · rintro ⟨hi, hj, p, hp1, hpV, hpInt⟩
    wr_set v := vList.getD w 0
    have hreduce_wj : ∀ m : ℕ, ∀ (q : G.Walk v (vList.getD j 0)), q.length ≤ m →
        1 ≤ q.length → (∀ u ∈ q.support, u ∈ vList) →
        (∀ u ∈ q.support.tail.dropLast, ∃ t < w + 1, vList.getD t 0 = u ∧ u ∉ A) →
        FwWalk G vList A w w j := by
      intro m; induction m with
      | zero => intro q h0 h1; wr_omega
      | succ m ihm =>
        intro q hql hq1 hqV hqInt
        by_cases hvq : v ∈ q.support.tail.dropLast
        · obtain ⟨_, q2, hq1_pos, hq2_pos, hq_sum, _, hq2V, _, hq2Int⟩ :=
            split_walk_at_internal q hq1 hvq
          exact ihm q2 (by wr_omega) hq2_pos
            (fun u hu => hqV u (hq2V u hu))
            (fun u hu => hqInt u (hq2Int u hu))
        · refine ⟨hw, hj, q, hq1, hqV, fun u hu => ?_⟩
          obtain ⟨t, ht, htv, htA⟩ := hqInt u hu
          have hne_w : t ≠ w := fun h => hvq (by
            have hv_u : v = u := by dsimp only [v]; rw [← h, htv]
            exact (congrArg (· ∈ q.support.tail.dropLast) hv_u.symm).mp hu)
          exact ⟨t, by wr_omega, htv, htA⟩
    by_cases hv : v ∈ p.support.tail.dropLast
    · obtain ⟨p1, p2, hp1_pos, hp2_pos, _, hp1V, hp2V, hp1Int, hp2Int⟩ :=
        split_walk_at_internal p hp1 hv
      right
      refine ⟨⟨hi, hw, p1, hp1_pos, fun u hu => hpV u (hp1V u hu), fun u hu => ?_⟩,
        hreduce_wj p2.length p2 le_rfl hp2_pos (fun u hu => hpV u (hp2V u hu))
          (fun u hu => hpInt u (hp2Int u hu))⟩
      obtain ⟨hu_p, hu_nev⟩ := hp1Int u hu
      obtain ⟨t, ht, htv, htA⟩ := hpInt u hu_p
      have hne_w : t ≠ w := fun h => hu_nev (by subst h; exact htv.symm)
      exact ⟨t, by wr_omega, htv, htA⟩
    · left
      refine ⟨hi, hj, p, hp1, hpV, fun u hu => ?_⟩
      obtain ⟨t, ht, htv, htA⟩ := hpInt u hu
      have hne_w : t ≠ w := fun h => hv (by have hv_u : v = u := by dsimp only [v]; rw [← h, htv]
                                            exact hv_u.symm ▸ hu)
      exact ⟨t, by wr_omega, htv, htA⟩
  · rintro (⟨hi, hj, p, hp1, hpV, hpInt⟩ | ⟨⟨hi, _, p1, hp1, hp1V, hp1Int⟩, ⟨_, hj, p2, hp2, hp2V, hp2Int⟩⟩)
    · exact ⟨hi, hj, p, hp1, hpV, fun u hu => by
        obtain ⟨t, ht, htv, htA⟩ := hpInt u hu
        exact ⟨t, by wr_omega, htv, htA⟩⟩
    · refine ⟨hi, hj, p1.append p2, by rw [SimpleGraph.Walk.length_append]; wr_omega, fun u hu => ?_, fun u hu => ?_⟩
      · rw [SimpleGraph.Walk.support_append, List.mem_append] at hu
        rcases hu with h | h
        · exact hp1V u h
        · exact hp2V u (List.mem_of_mem_tail h)
      · rcases mem_support_tail_dropLast_append p1 p2 hp1 hp2 hu with h1 | rfl | h2
        · obtain ⟨t, ht, htv, htA⟩ := hp1Int u h1; exact ⟨t, by wr_omega, htv, htA⟩
        · exact ⟨w, by wr_omega, rfl, hwA⟩
        · obtain ⟨t, ht, htv, htA⟩ := hp2Int u h2; exact ⟨t, by wr_omega, htv, htA⟩

lemma fwRel_eq_true_iff_fwWalk {G : SimpleGraph ℕ} {vList : List ℕ} {A : Finset ℕ} :
    ∀ w ≤ vList.length, ∀ i j, fwRel G vList A w i j = true ↔ FwWalk G vList A w i j := by
  intro w
  induction w with
  | zero =>
    intro _ i j
    simp only [fwRel, decide_eq_true_eq, FwWalk]
    constructor
    · rintro ⟨hi, hj, hadj⟩
      refine ⟨hi, hj, .cons hadj .nil, by simp, fun u hu => ?_, fun u hu => by simp at hu⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · rw [List.getD_eq_getElem _ 0 hi]; exact List.getElem_mem _
      · rw [List.getD_eq_getElem _ 0 hj]; exact List.getElem_mem _
    · rintro ⟨hi, hj, p, hp1, _, hpInt⟩
      refine ⟨hi, hj, walk_adj_of_length_ge_one_empty_int p hp1 ?_⟩
      cases hdl : p.support.tail.dropLast with
      | nil => rfl
      | cons u _ =>
        obtain ⟨t, ht, _⟩ := hpInt u (by rw [hdl]; exact List.mem_cons_self)
        wr_omega
  | succ w ih =>
    intro hw i j
    have hw_lt : w < vList.length := by wr_omega
    by_cases hwA : vList.getD w 0 ∈ A
    · simp only [fwRel, hwA, ↓reduceIte, ih (by wr_omega)]
      constructor
      · rintro ⟨hi, hj, p, hp1, hpV, hpInt⟩
        exact ⟨hi, hj, p, hp1, hpV, fun u hu => by
          obtain ⟨t, ht, htv, htA⟩ := hpInt u hu; exact ⟨t, by wr_omega, htv, htA⟩⟩
      · rintro ⟨hi, hj, p, hp1, hpV, hpInt⟩
        exact ⟨hi, hj, p, hp1, hpV, fun u hu => by
          obtain ⟨t, ht, htv, htA⟩ := hpInt u hu
          have hne : t ≠ w := fun h => htA (by subst h; exact htv ▸ hwA)
          exact ⟨t, by wr_omega, htv, htA⟩⟩
    · simp only [fwRel, hwA, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, ih (by wr_omega)]
      exact (fwWalk_iff_split_last hw_lt hwA).symm

/-- **Restricted Floyd–Warshall Torso Theorem:** after running `fwRel` over all `w < vList.length`
(relaxing only `vList[w] ∉ A`), for any `i ≠ j` with `vList[i], vList[j] ∈ A`,
`fwRel G vList A vList.length i j = true ↔ (torso G vList.toFinset A).Adj vList[i] vList[j]`. -/
theorem torso_adj_iff_fwRel {G : SimpleGraph ℕ} {vList : List ℕ} {A : Finset ℕ}
    (hnd : vList.Nodup) {i j : ℕ} (hi : i < vList.length) (hj : j < vList.length)
    (hne : i ≠ j) (hiA : vList.getD i 0 ∈ A) (hjA : vList.getD j 0 ∈ A) :
    fwRel G vList A vList.length i j = true ↔
      (torso G vList.toFinset A).Adj (vList.getD i 0) (vList.getD j 0) := by
  rw [fwRel_eq_true_iff_fwWalk vList.length le_rfl i j]
  have hne_v : vList.getD i 0 ≠ vList.getD j 0 := by
    rw [List.getD_eq_getElem _ 0 hi, List.getD_eq_getElem _ 0 hj]
    intro heq
    have h1 := List.Nodup.idxOf_getElem hnd i hi
    have h2 := List.Nodup.idxOf_getElem hnd j hj
    exact hne (by rw [← h1, ← h2, heq])
  unfold FwWalk torso
  constructor
  · rintro ⟨_, _, p, hp1, hpV, hpInt⟩
    refine ⟨hne_v, hiA, hjA, p, fun w hw => List.mem_toFinset.mpr (hpV w hw), fun w hw hwA => ?_⟩
    rcases walk_internal_mem_or_end p hp1 hw with rfl | rfl | hint
    · exact Or.inl rfl
    · exact Or.inr rfl
    · obtain ⟨_, _, _, hnotA⟩ := hpInt w hint
      exact absurd hwA hnotA
  · rintro ⟨_, _, _, p, hpV, hpA⟩
    let q := p.toPath
    have hq_nd : q.1.support.Nodup := q.2.support_nodup
    have hq_pos : 1 ≤ q.1.length := walk_length_pos_of_ne q.1 hne_v
    refine ⟨hi, hj, q.1, hq_pos,
      fun u hu => List.mem_toFinset.mp (hpV u (SimpleGraph.Walk.support_toPath_subset_support p hu)),
      fun u hu => ?_⟩
    obtain ⟨hu_mem, hu_nes, hu_net⟩ := walk_toPath_internal_ne_ends q.1 hq_nd hu
    have hu_vList : u ∈ vList :=
      List.mem_toFinset.mp (hpV u (SimpleGraph.Walk.support_toPath_subset_support p hu_mem))
    have hu_notA : u ∉ A := by
      intro huA
      rcases hpA u (SimpleGraph.Walk.support_toPath_subset_support p hu_mem) huA with h | h
      · exact hu_nes h
      · exact hu_net h
    refine ⟨vList.idxOf u, List.idxOf_lt_length_iff.mpr hu_vList, ?_, hu_notA⟩
    rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hu_vList)]
    exact List.getElem_idxOf _

/-! ## Online `filterCandidates` Insertion Model -/

/-- A candidate set `C` is **unique on `candLe X` ties** if two `FixBndIso X`-equivalent candidates
with mutual `candLe X` are equal (holds for `closureAutomaton.init` and for `closureCandidates` on
any `BoundariedTD`). -/
def CandUniqOnClass (X : Finset ℕ) (C : ClosureState) : Prop :=
  ∀ q₁ ∈ C, ∀ q₂ ∈ C, FixBndIso X q₁.2 q₂.2 → candLe X q₁ q₂ → candLe X q₂ q₁ → q₁ = q₂

lemma candLe_refl (X : Finset ℕ) (q : ℕ × FinGraph) : candLe X q q :=
  Or.inr ⟨rfl, finsetLexLe_refl _⟩

lemma candLe_trans {X : Finset ℕ} {q₁ q₂ q₃ : ℕ × FinGraph}
    (h1 : candLe X q₁ q₂) (h2 : candLe X q₂ q₃) : candLe X q₁ q₃ := by
  rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, finsetLexLe_trans hl1 hl2⟩

lemma candLe_total (X : Finset ℕ) (q₁ q₂ : ℕ × FinGraph) :
    candLe X q₁ q₂ ∨ candLe X q₂ q₁ := by
  rcases lt_trichotomy q₁.1 q₂.1 with h | heq | h
  · exact Or.inl (Or.inl h)
  · rcases finsetLexLe_total (q₁.2.verts \ X) (q₂.2.verts \ X) with hl | hl
    · exact Or.inl (Or.inr ⟨heq, hl⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hl⟩)
  · exact Or.inr (Or.inl h)

/-- Functional model of online `FixBndIso X` + `candLe X` deduplication into a representative list. -/
noncomputable def clInsertModel (X : Finset ℕ) (qs : List (ℕ × FinGraph)) (cand : ℕ × FinGraph) :
    List (ℕ × FinGraph) :=
  match qs.findIdx? (fun q => decide (FixBndIso X q.2 cand.2)) with
  | some i =>
      if candLe X cand (qs.getD i (0, ⟨∅, ∅⟩)) then qs.set i cand else qs
  | none => qs ++ [cand]

/-- Online insertion preserves `ClStateRep c ell X _ (filterCandidates X _)` under `CandUniqOnClass`. -/
theorem clStateRep_clInsertModel {c ell : ℕ} {X : Finset ℕ} {qs : List (ℕ × FinGraph)}
    {C : ClosureState} {cand : ℕ × FinGraph}
    (hrep : ClStateRep c ell X qs (filterCandidates X C))
    (hC_sub : ∀ q ∈ C, X ⊆ q.2.verts)
    (huniq : CandUniqOnClass X (insert cand C))
    (hvc : ClEntryValid c ell X cand) :
    ClStateRep c ell X (clInsertModel X qs cand) (filterCandidates X (insert cand C)) := by
  have hmem_filt : ∀ S q, q ∈ filterCandidates X S ↔
      q ∈ S ∧ ∀ q' ∈ S, FixBndIso X q.2 q'.2 → candLe X q q' := fun S q => by
    simp [filterCandidates]
  have hsub_C : ∀ q ∈ qs, q ∈ C := fun q hq => ((hmem_filt C q).mp ((hrep.2.1 q).mp hq)).1
  have hmin_qs : ∀ q ∈ qs, ∀ q' ∈ C, FixBndIso X q.2 q'.2 → candLe X q q' := fun q hq =>
    ((hmem_filt C q).mp ((hrep.2.1 q).mp hq)).2
  have hex_candLe_min : ∀ S : ClosureState, S.Nonempty → ∃ r ∈ S, ∀ s ∈ S, candLe X r s := by
    intro S hne
    induction S using Finset.induction_on with
    | empty => exact absurd hne Finset.not_nonempty_empty
    | @insert a S' ha ih =>
      by_cases hS' : S'.Nonempty
      · obtain ⟨r, hr, hmin⟩ := ih hS'
        rcases candLe_total X a r with har | hra
        · refine ⟨a, Finset.mem_insert_self a S', fun s hs => ?_⟩
          rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact candLe_refl X s
          · exact candLe_trans har (hmin s hs')
        · refine ⟨r, Finset.mem_insert_of_mem hr, fun s hs => ?_⟩
          rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact hra
          · exact hmin s hs'
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'; subst hS'
        exact ⟨a, Finset.mem_singleton_self a, fun s hs => by rw [Finset.mem_singleton.mp hs]; exact candLe_refl X a⟩
  have hex_rep_C : ∀ q' ∈ C, ∃ q ∈ qs, FixBndIso X q.2 q'.2 ∧ candLe X q q' := by
    intro q' hq'
    let cls : ClosureState := C.filter fun r => FixBndIso X r.2 q'.2
    have hq'_cls : q' ∈ cls := Finset.mem_filter.mpr ⟨hq', fixBndIso_refl (hC_sub q' hq')⟩
    obtain ⟨r, hr_cls, hr_min⟩ := hex_candLe_min cls ⟨q', hq'_cls⟩
    have ⟨hrC, hriso⟩ := Finset.mem_filter.mp hr_cls
    have hr_filt : r ∈ filterCandidates X C := by
      rw [hmem_filt]
      refine ⟨hrC, fun s hs hsr => hr_min s (Finset.mem_filter.mpr ⟨hs, fixBndIso_trans (fixBndIso_symm hsr) hriso⟩)⟩
    exact ⟨r, (hrep.2.1 r).mpr hr_filt, hriso, hr_min q' hq'_cls⟩
  have hpw_ne : ∀ {a b : ℕ × FinGraph}, a ∈ qs → b ∈ qs → a ≠ b → ¬ FixBndIso X a.2 b.2 := by
    intro a b ha hb hne
    have : ∀ l : List (ℕ × FinGraph), l.Pairwise (fun u v => ¬ FixBndIso X u.2 v.2) →
        a ∈ l → b ∈ l → a ≠ b → ¬ FixBndIso X a.2 b.2 := by
      intro l; induction l with
      | nil => intro _ h; cases h
      | cons x xs ih =>
        intro hpw h1 h2 hne'
        rw [List.pairwise_cons] at hpw
        rcases List.mem_cons.mp h1 with rfl | h1'
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact absurd rfl hne'
          · exact hpw.1 b h2'
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact fun h => hpw.1 a h1' (fixBndIso_symm h)
          · exact ih hpw.2 h1' h2' hne'
    exact this qs hrep.1 ha hb hne
  unfold clInsertModel
  cases hfind : qs.findIdx? (fun q => decide (FixBndIso X q.2 cand.2)) with
  | none =>
    dsimp only
    have hno_iso : ∀ q ∈ qs, ¬ FixBndIso X q.2 cand.2 := fun q hq => by
      have := List.findIdx?_eq_none_iff.mp hfind q hq
      simpa using this
    have hno_iso_C : ∀ q' ∈ C, ¬ FixBndIso X q'.2 cand.2 := by
      intro q' hq' hiso
      obtain ⟨q, hq, hqq', _⟩ := hex_rep_C q' hq'
      exact hno_iso q hq (fixBndIso_trans hqq' hiso)
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hrep.1, by simp, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]; exact hno_iso a ha
    · intro q
      rw [List.mem_append, List.mem_singleton, hmem_filt, Finset.mem_insert]
      constructor
      · rintro (hq | rfl)
        · refine ⟨Or.inr (hsub_C q hq), fun q' hq' hiso => ?_⟩
          rcases Finset.mem_insert.mp hq' with rfl | hq'C
          · exact absurd hiso (hno_iso q hq)
          · exact hmin_qs q hq q' hq'C hiso
        · refine ⟨Or.inl rfl, fun q' hq' hiso => ?_⟩
          rcases Finset.mem_insert.mp hq' with rfl | hq'C
          · exact candLe_refl X q'
          · exact absurd (fixBndIso_symm hiso) (hno_iso_C q' hq'C)
      · rintro ⟨rfl | hqC, hmin⟩
        · exact Or.inr rfl
        · left; exact (hrep.2.1 q).mpr ((hmem_filt C q).mpr ⟨hqC, fun q' hq' => hmin q' (Finset.mem_insert_of_mem hq')⟩)
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hrep.2.2 q hq
      · rw [List.mem_singleton.mp hq]; exact hvc
  | some i =>
    dsimp only
    have hi_lt : i < qs.length := (List.findIdx?_eq_some_iff_getElem.mp hfind).1
    have hi_iso : FixBndIso X (qs[i]'hi_lt).2 cand.2 := by
      have := (List.findIdx?_eq_some_iff_getElem.mp hfind).2.1
      simpa using this
    wr_set qi := qs[i]'hi_lt
    have hqi_mem : qi ∈ qs := List.getElem_mem hi_lt
    have hgetD : qs.getD i (0, ⟨∅, ∅⟩) = qi := List.getD_eq_getElem _ _ hi_lt
    rw [hgetD]
    have hother_no_iso : ∀ j (hj : j < qs.length), j ≠ i → ¬ FixBndIso X (qs[j]'hj).2 cand.2 := by
      intro j hj hne hiso
      have hnd := clStateRep_nodup hrep
      have hne_q : qs[j]'hj ≠ qi := by
        intro heq
        have h1 := List.Nodup.idxOf_getElem hnd j hj
        have h2 := List.Nodup.idxOf_getElem hnd i hi_lt
        exact hne (by rw [← h1, ← h2, heq])
      exact hpw_ne (List.getElem_mem hj) hqi_mem hne_q (fixBndIso_trans hiso (fixBndIso_symm hi_iso))
    split_ifs with hle
    · refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        have ha' : a < qs.length := by simpa using ha
        have hb' : b < qs.length := by simpa using hb
        by_cases hai : a = i
        · subst hai
          have hbi : b ≠ a := by wr_omega
          rw [List.getElem_set_self ha, List.getElem_set_ne (Ne.symm hbi) hb]
          exact fun h => hother_no_iso b hb' hbi (fixBndIso_symm h)
        · by_cases hbi : b = i
          · subst hbi
            rw [List.getElem_set_ne (Ne.symm hai) ha, List.getElem_set_self hb]
            exact hother_no_iso a ha' hai
          · rw [List.getElem_set_ne (Ne.symm hai) ha, List.getElem_set_ne (Ne.symm hbi) hb]
            exact (List.pairwise_iff_getElem.mp hrep.1) a b ha' hb' hab
      · intro q
        rw [hmem_filt, Finset.mem_insert]
        constructor
        · intro hq
          obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq
          have hj' : j < qs.length := by simpa using hj
          by_cases hji : j = i
          · subst hji
            rw [List.getElem_set_self hj] at hqj; subst hqj
            refine ⟨Or.inl rfl, fun q' hq' hiso => ?_⟩
            rcases Finset.mem_insert.mp hq' with rfl | hq'C
            · exact candLe_refl X q'
            · exact candLe_trans hle (hmin_qs qi hqi_mem q' hq'C (fixBndIso_trans hi_iso hiso))
          · rw [List.getElem_set_ne (Ne.symm hji) hj] at hqj; subst hqj
            refine ⟨Or.inr (hsub_C _ (List.getElem_mem hj')), fun q' hq' hiso => ?_⟩
            rcases Finset.mem_insert.mp hq' with rfl | hq'C
            · exact absurd hiso (hother_no_iso j hj' hji)
            · exact hmin_qs _ (List.getElem_mem hj') q' hq'C hiso
        · rintro ⟨rfl | hqC, hmin⟩
          · have hmem := List.getElem_mem (l := qs.set i q) (n := i) (by simp [hi_lt])
            rwa [List.getElem_set_self (by simp [hi_lt])] at hmem
          · have hq_qs : q ∈ qs := (hrep.2.1 q).mpr ((hmem_filt C q).mpr ⟨hqC, fun q' hq' => hmin q' (Finset.mem_insert_of_mem hq')⟩)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_qs
            by_cases hji : j = i
            · subst hji
              have hq_cand : qs[j]'hj = cand := huniq (qs[j]'hj) (Finset.mem_insert_of_mem hqC) cand (Finset.mem_insert_self _ _)
                hi_iso (hmin cand (Finset.mem_insert_self _ _) hi_iso) hle
              rw [hq_cand]
              have hmem := List.getElem_mem (l := qs.set j cand) (n := j) (by simp [hj])
              rwa [List.getElem_set_self (by simp [hj])] at hmem
            · have hmem := List.getElem_mem (l := qs.set i cand) (n := j) (by simp [hj])
              rwa [List.getElem_set_ne (Ne.symm hji) (by simp [hj])] at hmem
      · intro q hq
        obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq
        have hj' : j < qs.length := by simpa using hj
        by_cases hji : j = i
        · subst hji; rw [List.getElem_set_self hj] at hqj; subst hqj; exact hvc
        · rw [List.getElem_set_ne (Ne.symm hji) hj] at hqj; subst hqj; exact hrep.2.2 _ (List.getElem_mem hj')
    · have hqi_le : candLe X qi cand := by
        rcases candLe_total X cand qi with h | h
        · exact absurd h hle
        · exact h
      refine ⟨hrep.1, ?_, hrep.2.2⟩
      intro q
      rw [hmem_filt, Finset.mem_insert]
      constructor
      · intro hq
        refine ⟨Or.inr (hsub_C q hq), fun q' hq' hiso => ?_⟩
        rcases Finset.mem_insert.mp hq' with rfl | hq'C
        · by_cases hqq : q = qi
          · subst hqq; exact hqi_le
          · exact absurd (fixBndIso_trans hiso (fixBndIso_symm hi_iso)) (hpw_ne hq hqi_mem hqq)
        · exact hmin_qs q hq q' hq'C hiso
      · rintro ⟨rfl | hqC, hmin⟩
        · exact absurd (hmin qi (Finset.mem_insert_of_mem (hsub_C qi hqi_mem)) (fixBndIso_symm hi_iso)) hle
        · exact (hrep.2.1 q).mpr ((hmem_filt C q).mpr ⟨hqC, fun q' hq' => hmin q' (Finset.mem_insert_of_mem hq')⟩)

end MinorDecomp.Dyn

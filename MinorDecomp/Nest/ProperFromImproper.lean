module

public import MinorDecomp.Crooked.Crop
public import MinorDecomp.Nest.PathOps
public import MinorDecomp.Society.Improper
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Proper crooked transactions from improper crooked transactions (Lemma 11.5 / Lemma 12.1)

This file derives a proper crooked transaction of order `q` (`q ≥ 4`) from an improper crooked
transaction of order `u = 2q - 2` in any valid society `(G, Ω)`, implementing the internal-visit
restricting step of **Lemma 12.1** via **Lemma 11.5** (`MinorDecomp.lemma_11_5`,
`MinorDecomp/Crooked/Crop.lean`):

> `exists_proper_crooked_of_improper_crooked`: if a valid society `S` has an improper crooked
> transaction of order `2q - 2` (`q ≥ 4`), then `S` has a proper crooked transaction of order `q`.

This bridges the miss certificate of Lemma 10.4 (`lemma_10_4_crop_miss`, excluding proper crooked
transactions of order `u`) to the improper-transaction precondition of Lemma 8.1
(`CylinderContract`, Lemma 8.1).
-/

namespace MinorDecomp

/-! ## 1. Internal-visit helpers and subpath restricting -/

private lemma path_first_eq_getElem {P : Path} (h : 0 < P.verts.length) :
    P.first = P.verts[0]'h := by
  unfold Path.first
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h]; rfl

private lemma path_last_eq_getElem {P : Path} (h : 0 < P.verts.length) :
    P.last = P.verts[P.verts.length - 1]'(by omega) := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : P.verts.length - 1 < P.verts.length)]; rfl

private lemma path_first_mem {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  have h := List.length_pos_of_ne_nil hne
  rw [path_first_eq_getElem h]; exact List.getElem_mem h

private lemma path_last_mem {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  have h := List.length_pos_of_ne_nil hne
  rw [path_last_eq_getElem h]; exact List.getElem_mem _

private lemma mem_inner_iff {P : Path} (_hnd : P.verts.Nodup) (hne : P.verts ≠ []) (x : ℕ) :
    x ∈ P.inner ↔ ∃ (i : ℕ) (hi : i < P.verts.length), 0 < i ∧ i + 1 < P.verts.length ∧ P.verts[i]'hi = x := by
  unfold Path.inner
  cases h : P.verts with
  | nil => exact absurd h hne
  | cons a tl =>
    simp only [List.tail_cons, List.length_cons]
    constructor
    · intro hx
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hx
      have hlen : tl.dropLast.length = tl.length - 1 := List.length_dropLast
      have hj_tl : j < tl.length := by omega
      have hget : tl[j]'hj_tl = x := by
        have := List.getElem_dropLast (xs := tl) (i := j) (h := hj)
        exact this.symm.trans hj_eq
      refine ⟨j + 1, by omega, by omega, by omega, ?_⟩
      simpa using hget
    · rintro ⟨i, _, hi0, hi_lt, hi_eq⟩
      cases i with
      | zero => omega
      | succ j =>
        have hj_dl : j < tl.dropLast.length := by rw [List.length_dropLast]; omega
        refine List.mem_iff_getElem.mpr ⟨j, hj_dl, ?_⟩
        rw [List.getElem_dropLast]
        simpa using hi_eq

private lemma mem_inner_ne_first_last {P : Path} (hnd : P.verts.Nodup) (hne : P.verts ≠ [])
    {x : ℕ} (hx : x ∈ P.inner) : x ≠ P.first ∧ x ≠ P.last := by
  obtain ⟨i, hi, hi0, hi_lt, rfl⟩ := (mem_inner_iff hnd hne x).mp hx
  have hlen : 0 < P.verts.length := by omega
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  rw [path_first_eq_getElem hlen, path_last_eq_getElem hlen]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨0, hlen⟩) h
    have := congrArg Fin.val this; dsimp only at this; omega
  · have := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨P.verts.length - 1, by omega⟩) h
    have := congrArg Fin.val this; dsimp only at this; omega

private lemma subpath_verts_nodup {P : Path} (hnd : P.verts.Nodup) {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (P.subpath lo hi).verts.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
  have ha' : a < hi - lo + 1 := by simpa [Path.subpath_verts_length] using ha
  have hb' : b < hi - lo + 1 := by simpa [Path.subpath_verts_length] using hb
  change (P.subpath lo hi).verts[a]'ha = (P.subpath lo hi).verts[b]'hb at hEq
  rw [Path.subpath_verts_getElem (P := P) ha' (by omega),
      Path.subpath_verts_getElem (P := P) hb' (by omega)] at hEq
  have hinj := (List.Nodup.getElem_inj_iff hnd).mp hEq
  exact Fin.ext (show a = b by omega)

private lemma subpath_inner_subset {P : Path} (hnd : P.verts.Nodup) {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    ∀ y ∈ (P.subpath lo hi).inner,
      ∃ (q : ℕ) (hq : q < P.verts.length), lo < q ∧ q < hi ∧ P.verts[q]'hq = y := by
  intro y hy
  have hsub_ne : (P.subpath lo hi).verts ≠ [] := by
    intro h; have := congrArg List.length h; simp [Path.subpath_verts_length] at this
  have hsub_nd := subpath_verts_nodup hnd hlo hhi
  obtain ⟨d, _, hd0, hd_lt, hd_eq⟩ := (mem_inner_iff hsub_nd hsub_ne y).mp hy
  have hd_len : (P.subpath lo hi).verts.length = hi - lo + 1 := Path.subpath_verts_length P lo hi
  have hd1 : d < hi - lo + 1 := by omega
  rw [Path.subpath_verts_getElem (P := P) hd1 (by omega)] at hd_eq
  exact ⟨lo + d, by omega, by omega, by omega, hd_eq⟩

private lemma subpath_inner_nodup {P : Path} (hnd : P.verts.Nodup) {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : hi < P.verts.length) :
    (P.subpath lo hi).inner.Nodup :=
  (List.dropLast_sublist _).nodup ((subpath_verts_nodup hnd hlo hhi).sublist (List.tail_sublist _))

private lemma path_inner_nodup {P : Path} (hnd : P.verts.Nodup) : P.inner.Nodup :=
  (List.dropLast_sublist _).nodup (hnd.sublist (List.tail_sublist _))

private def countVisits (Ω : List ℕ) (P : Path) : ℕ :=
  (P.inner.filter fun v => decide (v ∈ Ω)).length

private def totalVisits (Ω : List ℕ) (Ps : List Path) : ℕ :=
  (Ps.map (countVisits Ω)).sum

private lemma countVisits_subpath_lt {P : Path} {Ω : List ℕ} (hnd : P.verts.Nodup) (hne : P.verts ≠ [])
    {lo hi idx : ℕ} (hlo : lo ≤ hi) (hhi : hi < P.verts.length)
    (hidx0 : 0 < idx) (hidx_lt : idx + 1 < P.verts.length)
    (hidx_out : idx ≤ lo ∨ hi ≤ idx) (hmem : P.verts[idx]'(by omega) ∈ Ω) :
    countVisits Ω (P.subpath lo hi) < countVisits Ω P := by
  classical
  let A := ((P.subpath lo hi).inner.filter fun v => decide (v ∈ Ω)).toFinset
  let B := (P.inner.filter fun v => decide (v ∈ Ω)).toFinset
  have hndA : ((P.subpath lo hi).inner.filter fun v => decide (v ∈ Ω)).Nodup :=
    (subpath_inner_nodup hnd hlo hhi).filter _
  have hndB : (P.inner.filter fun v => decide (v ∈ Ω)).Nodup :=
    (path_inner_nodup hnd).filter _
  have hcardA : A.card = countVisits Ω (P.subpath lo hi) := List.toFinset_card_of_nodup hndA
  have hcardB : B.card = countVisits Ω P := List.toFinset_card_of_nodup hndB
  rw [← hcardA, ← hcardB]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨P.verts[idx]'(by omega), ?_, ?_⟩
    · simp only [B, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨(mem_inner_iff hnd hne _).mpr ⟨idx, by omega, hidx0, hidx_lt, rfl⟩, hmem⟩
    · simp only [A, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, not_and]
      intro hin _
      obtain ⟨q, hq, hq1, hq2, hq_eq⟩ := subpath_inner_subset hnd hlo hhi _ hin
      have := (List.Nodup.getElem_inj_iff hnd).mp hq_eq
      omega
  · intro y hy
    simp only [A, B, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy ⊢
    obtain ⟨q, hq, hq1, hq2, rfl⟩ := subpath_inner_subset hnd hlo hhi y hy.1
    exact ⟨(mem_inner_iff hnd hne _).mpr ⟨q, hq, by omega, by omega, rfl⟩, hy.2⟩

private lemma countVisits_double_lt {P : Path} {Ω : List ℕ} (hnd : P.verts.Nodup) (hne : P.verts ≠ [])
    {i₁ i₂ : ℕ} (hi1 : 0 < i₁) (h12 : i₁ < i₂) (hi2 : i₂ + 1 < P.verts.length)
    (hm1 : P.verts[i₁]'(by omega) ∈ Ω) :
    countVisits Ω (P.subpath 0 i₁) + countVisits Ω (P.subpath i₂ (P.verts.length - 1)) <
      countVisits Ω P := by
  classical
  let A₁ := ((P.subpath 0 i₁).inner.filter fun v => decide (v ∈ Ω)).toFinset
  let A₂ := ((P.subpath i₂ (P.verts.length - 1)).inner.filter fun v => decide (v ∈ Ω)).toFinset
  let B := (P.inner.filter fun v => decide (v ∈ Ω)).toFinset
  have hc1 : A₁.card = countVisits Ω (P.subpath 0 i₁) :=
    List.toFinset_card_of_nodup ((subpath_inner_nodup hnd (by omega) (by omega)).filter _)
  have hc2 : A₂.card = countVisits Ω (P.subpath i₂ (P.verts.length - 1)) :=
    List.toFinset_card_of_nodup ((subpath_inner_nodup hnd (by omega) (by omega)).filter _)
  have hcb : B.card = countVisits Ω P :=
    List.toFinset_card_of_nodup ((path_inner_nodup hnd).filter _)
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [A₁, A₂, List.mem_toFinset, List.mem_filter] at hy1 hy2
    obtain ⟨q1, _, _, hq1, heq1⟩ := subpath_inner_subset hnd (by omega) (by omega) y hy1.1
    obtain ⟨q2, _, hq2, _, heq2⟩ := subpath_inner_subset hnd (by omega) (by omega) y hy2.1
    have := (List.Nodup.getElem_inj_iff hnd).mp (heq1.trans heq2.symm)
    omega
  have hsub : A₁ ∪ A₂ ⊆ B := by
    intro y hy
    simp only [Finset.mem_union, A₁, A₂, B, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy ⊢
    rcases hy with ⟨hin, hm⟩ | ⟨hin, hm⟩
    · obtain ⟨q, hq, hq1, hq2, rfl⟩ := subpath_inner_subset hnd (by omega) (by omega) y hin
      exact ⟨(mem_inner_iff hnd hne _).mpr ⟨q, hq, by omega, by omega, rfl⟩, hm⟩
    · obtain ⟨q, hq, hq1, hq2, rfl⟩ := subpath_inner_subset hnd (by omega) (by omega) y hin
      exact ⟨(mem_inner_iff hnd hne _).mpr ⟨q, hq, by omega, by omega, rfl⟩, hm⟩
  have hlt : (A₁ ∪ A₂).card < B.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨P.verts[i₁]'(by omega), ?_, ?_⟩
    · simp only [B, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨(mem_inner_iff hnd hne _).mpr ⟨i₁, by omega, hi1, by omega, rfl⟩, hm1⟩
    · simp only [Finset.mem_union, A₁, A₂, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        not_or, not_and]
      refine ⟨fun hin _ => ?_, fun hin _ => ?_⟩
      · obtain ⟨q, _, _, hq2, hq_eq⟩ := subpath_inner_subset hnd (by omega) (by omega) _ hin
        have := (List.Nodup.getElem_inj_iff hnd).mp hq_eq; omega
      · obtain ⟨q, _, hq1, _, hq_eq⟩ := subpath_inner_subset hnd (by omega) (by omega) _ hin
        have := (List.Nodup.getElem_inj_iff hnd).mp hq_eq; omega
  rw [Finset.card_union_of_disjoint hdisj, hc1, hc2, hcb] at hlt
  exact hlt

private lemma totalVisits_set_lt {Ω : List ℕ} {Ps : List Path} {i : ℕ} (hi : i < Ps.length)
    {P' : Path} (hlt : countVisits Ω P' < countVisits Ω (Ps[i]'hi)) :
    totalVisits Ω (Ps.set i P') < totalVisits Ω Ps := by
  induction Ps generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero =>
      simp only [totalVisits, List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero] at hlt ⊢
      omega
    | succ i =>
      simp only [totalVisits, List.set_cons_succ, List.map_cons, List.sum_cons]
      have h := ih (by simp at hi; omega) (by simpa using hlt)
      unfold totalVisits at h; omega

private lemma totalVisits_eraseIdx_le {Ω : List ℕ} (Ps : List Path) (d : ℕ) :
    totalVisits Ω (Ps.eraseIdx d) ≤ totalVisits Ω Ps := by
  induction Ps generalizing d with
  | nil => simp [totalVisits]
  | cons a tl ih =>
    cases d with
    | zero => simp [totalVisits]
    | succ d =>
      simp only [totalVisits, List.eraseIdx_cons_succ, List.map_cons, List.sum_cons]
      have := ih d; unfold totalVisits at this; omega

private lemma totalVisits_double_lt {Ω : List ℕ} {Ps : List Path} {p d : Fin Ps.length}
    (_hpd : d ≠ p) {P₁ P₂ : Path}
    (hlt : countVisits Ω P₁ + countVisits Ω P₂ < countVisits Ω Ps[p]) :
    totalVisits Ω ((Ps.set p.1 P₁).eraseIdx d.1 ++ [P₂]) < totalVisits Ω Ps := by
  have hsum_set : ∀ (L : List Path) (k : ℕ) (hk : k < L.length) (Q : Path),
      totalVisits Ω (L.set k Q) + countVisits Ω (L[k]'hk) = totalVisits Ω L + countVisits Ω Q := by
    intro L; induction L with
    | nil => intro _ hk; simp at hk
    | cons a tl ih =>
      intro k hk Q; cases k with
      | zero => simp [totalVisits]; omega
      | succ k =>
        simp only [totalVisits, List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        have := ih k (by simp at hk; omega) Q
        unfold totalVisits at this; omega
  have h1 := totalVisits_eraseIdx_le (Ω := Ω) (Ps.set p.1 P₁) d.1
  have h2 := hsum_set Ps p.1 p.2 P₁
  have h3 : totalVisits Ω ((Ps.set p.1 P₁).eraseIdx d.1 ++ [P₂]) =
      totalVisits Ω ((Ps.set p.1 P₁).eraseIdx d.1) + countVisits Ω P₂ := by
    simp [totalVisits]
  simp only [Fin.getElem_fin] at hlt
  omega

/-! ## 2. Bridge between `IsImproperTransaction ∧ IsCrooked` and `IsCrookedPairing` -/

private lemma ends_eq_pairEnds (T : Transaction) :
    T.ends = pairEnds (T.paths.map fun P => (P.first, P.last)) := by
  simp [Transaction.ends, pairEnds, List.flatMap_map]

private lemma isCrookedPairing_of_improper {S : Society} {T : Transaction}
    (hT : T.IsImproperTransaction S) (hC : T.IsCrooked S.sites) :
    IsCrookedPairing S.sites (T.paths.map fun P => (P.first, P.last)) := by
  obtain ⟨hP, hdisj, A, B, hA, hB, hAB, hAB_ends⟩ := hT
  have hnd : (pairEnds (T.paths.map fun P => (P.first, P.last))).Nodup := by
    rw [← ends_eq_pairEnds, Transaction.ends]
    have haux : ∀ (L : List Path),
        (∀ P ∈ L, P.verts ≠ [] ∧ P.first ≠ P.last) →
        (∀ i j : Fin L.length, i ≠ j → ∀ v ∈ L[i].verts, v ∉ L[j].verts) →
        (L.flatMap fun P => [P.first, P.last]).Nodup := by
      intro L; induction L with
      | nil => intros; simp
      | cons P tl ih =>
        intro hfl hd
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        have hPfl := hfl P (List.mem_cons_self ..)
        have hnot_tl : ∀ v ∈ P.verts, v ∉ tl.flatMap fun Q => [Q.first, Q.last] := by
          intro v hv hmem
          obtain ⟨Q, hQ, hvQ⟩ := List.mem_flatMap.mp hmem
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hQ
          have hne : (⟨0, by simp⟩ : Fin (P :: tl).length) ≠ ⟨j + 1, by simp; omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          have hQne := (hfl _ (List.mem_cons_of_mem _ (List.getElem_mem hj))).1
          have hmemQ : v ∈ tl[j].verts := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ
            rcases hvQ with rfl | rfl
            · exact path_first_mem hQne
            · exact path_last_mem hQne
          exact hd ⟨0, by simp⟩ ⟨j + 1, by simp; omega⟩ hne v hv hmemQ
        refine ⟨fun h => ?_, hnot_tl P.last (path_last_mem hPfl.1),
          ih (fun Q hQ => hfl Q (List.mem_cons_of_mem _ hQ)) fun i j hij v hvi hvj =>
            hd ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))) v hvi hvj⟩
        rcases List.mem_cons.mp h with heq | hmem
        · exact hPfl.2 heq
        · exact hnot_tl P.first (path_first_mem hPfl.1) hmem
    apply haux T.paths
    · intro P hPm
      refine ⟨(hP P hPm).1, fun hEq => ?_⟩
      rcases hAB_ends P hPm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.disjoint_left.mp hAB h1 (hEq ▸ h2)
      · exact Set.disjoint_left.mp hAB h2 (hEq ▸ h1)
    · exact hdisj
  refine ⟨⟨hnd, A, B, hA, hB, hAB, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨P, hPm, rfl⟩ := List.mem_map.mp hp
    exact hAB_ends P hPm
  · intro p hp
    obtain ⟨P, hPm, rfl⟩ := List.mem_map.mp hp
    rw [← ends_eq_pairEnds]
    exact hC P hPm

private lemma improper_crooked_of_pairing {S : Society} {T : Transaction}
    (hP : ∀ P ∈ T.paths, P.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m})
    (hdisj : ∀ i j : Fin T.paths.length, i ≠ j → ∀ v ∈ T.paths[i].verts, v ∉ T.paths[j].verts)
    (hcr : IsCrookedPairing S.sites (T.paths.map fun P => (P.first, P.last))) :
    T.IsImproperTransaction S ∧ T.IsCrooked S.sites := by
  obtain ⟨⟨_, A, B, hA, hB, hAB, hAB_p⟩, hcrp⟩ := hcr
  refine ⟨⟨hP, hdisj, A, B, hA, hB, hAB, fun P hPm => hAB_p _ (List.mem_map.mpr ⟨P, hPm, rfl⟩)⟩, ?_⟩
  intro P hPm
  rw [ends_eq_pairEnds]
  exact hcrp _ (List.mem_map.mpr ⟨P, hPm, rfl⟩)

/-! ## 3. Shrinking a proper crooked transaction of order `m ≥ q ≥ 4` to order `q` -/

private lemma nodup_sym2_of_pairEnds_nodup {L : List (ℕ × ℕ)} (hnd : (pairEnds L).Nodup) :
    (L.map fun p => s(p.1, p.2)).Nodup := by
  induction L with
  | nil => simp
  | cons p tl ih =>
    simp only [pairEnds, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2.2⟩
    rintro ⟨q, hq, heq⟩
    have hp1 : p.1 ∈ [q.1, q.2] := by
      have : p.1 ∈ s(q.1, q.2) := heq ▸ Sym2.mem_mk_left p.1 p.2
      simp only [Sym2.mem_iff] at this
      rcases this with h1 | h2
      · simp [h1]
      · simp [h2]
    exact hnd.1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, hq, hp1⟩))

private lemma shrink_proper_crooked {S : Society} (hS : S.IsValid) {q : ℕ} (hq : 4 ≤ q)
    {T : Transaction} (hT : T.IsTransaction S) (hC : T.IsCrooked S.sites)
    (hord : q ≤ T.paths.length) :
    ∃ T' : Transaction, T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧ T'.paths.length = q := by
  classical
  let pairs := T.paths.map fun P => (P.first, P.last)
  set m := pairs.length with hm_def
  have hcr : IsCrookedPairing S.sites pairs := isCrookedPairing_of_improper hT.toImproper hC
  have hm_eq : m = T.paths.length := by simp [m, pairs]
  have hm : 4 ≤ m := by omega
  obtain ⟨a, b, π, e, hord_ab, hmatch⟩ := hcr.1.exists_banks_perm hS.2.1
  have hπ_cr : π ⟨0, by omega⟩ ≠ ⟨m - 1, by omega⟩ ∧ π ⟨m - 1, by omega⟩ ≠ ⟨0, by omega⟩ := by
    have htb := isTwoBankPairing_bijection hS.2.1 a b hord_ab π
    have hperm : (pairs.map fun p => s(p.1, p.2)).Perm ((bijectionPairs a b π).map fun p => s(p.1, p.2)) := by
      rw [List.perm_ext_iff_of_nodup (nodup_sym2_of_pairEnds_nodup hcr.1.1)
        (nodup_sym2_of_pairEnds_nodup htb.1)]
      intro s; simp only [List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
        refine ⟨(bijectionPairs a b π)[(e ⟨k, hk⟩).1]'(by simp [bijectionPairs]),
          List.mem_iff_getElem.mpr ⟨(e ⟨k, hk⟩).1, by simp [bijectionPairs], rfl⟩, ?_⟩
        simp only [bijectionPairs, List.getElem_ofFn]
        rcases hmatch ⟨k, hk⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2]
        · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, Sym2.eq_swap]
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
        have hkm : k < m := by simpa [bijectionPairs] using hk
        let k' : Fin pairs.length := e.symm ⟨k, hkm⟩
        refine ⟨pairs[k'.1]'k'.2, List.mem_iff_getElem.mpr ⟨k'.1, k'.2, rfl⟩, ?_⟩
        simp only [bijectionPairs, List.getElem_ofFn]
        have hek : e k' = ⟨k, hkm⟩ := Equiv.apply_symm_apply e ⟨k, hkm⟩
        rcases hmatch k' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, hek]
        · simp only [Fin.getElem_fin] at h1 h2; rw [h1, h2, hek, Sym2.eq_swap]
    have hcr_bp := (IsCrookedPairing.of_unordered_perm hperm).mp hcr
    exact (isCrookedPairing_bijection_iff (by omega) hS.2.1 a b hord_ab π).mp hcr_bp
  -- Pick `K : Finset (Fin m)` of cardinality `q` containing the 4 extreme paths!
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨m - 1, by omega⟩
  let base : Finset (Fin m) := {i0, i1, π.symm i0, π.symm i1}
  have hbase_card : base.card ≤ q := by
    have h1 : base.card ≤ 4 :=
      le_trans (Finset.card_insert_le ..) (Nat.add_le_add_right
        (le_trans (Finset.card_insert_le ..) (Nat.add_le_add_right
          (le_trans (Finset.card_insert_le ..) (by simp)) 1)) 1)
    omega
  have hq_le_univ : q ≤ (Finset.univ : Finset (Fin m)).card := by simp [hm_eq]; omega
  obtain ⟨K, hbase_K, hK_card⟩ : ∃ K : Finset (Fin m), base ⊆ K ∧ K.card = q := by
    have hdiff : q - base.card ≤ (Finset.univ \ base).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hdiff
    refine ⟨base ∪ E, Finset.subset_union_left, ?_⟩
    have hdisj : Disjoint base E := Finset.disjoint_left.mpr fun x hx hxe =>
      (Finset.mem_sdiff.mp (hE_sub hxe)).2 hx
    rw [Finset.card_union_of_disjoint hdisj, hE_card]; omega
  let Klist := K.sort (· ≤ ·)
  let Lset := K.image π
  let Llist := Lset.sort (· ≤ ·)
  have hKlen : Klist.length = q := by rw [Finset.length_sort, hK_card]
  have hLcard : Lset.card = q := by rw [Finset.card_image_of_injective K π.injective, hK_card]
  have hLlen : Llist.length = q := by rw [Finset.length_sort, hLcard]
  let idxK : Fin q → Fin m := fun i => Klist[i.1]'(by omega)
  let idxL : Fin q → Fin m := fun i => Llist[i.1]'(by omega)
  have hidxK_strict : StrictMono idxK := by
    intro i j hij
    have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort K (· ≤ ·)) i.1 j.1
      (by rw [hKlen]; exact i.2) (by rw [hKlen]; exact j.2) hij
    have hne : Klist[i.1]'(by omega) ≠ Klist[j.1]'(by omega) := fun h =>
      ne_of_lt hij (by have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup K (· ≤ ·))).mp h; exact Fin.ext this)
    exact lt_of_le_of_ne hle hne
  have hidxL_strict : StrictMono idxL := by
    intro i j hij
    have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort Lset (· ≤ ·)) i.1 j.1
      (by rw [hLlen]; exact i.2) (by rw [hLlen]; exact j.2) hij
    have hne : Llist[i.1]'(by omega) ≠ Llist[j.1]'(by omega) := fun h =>
      ne_of_lt hij (by have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup Lset (· ≤ ·))).mp h; exact Fin.ext this)
    exact lt_of_le_of_ne hle hne
  have hidxK_mem : ∀ i : Fin q, idxK i ∈ K := fun i =>
    (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
  have hidxL_mem : ∀ i : Fin q, idxL i ∈ Lset := fun i =>
    (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
  have hidxK_0 : idxK ⟨0, by omega⟩ = i0 := by
    have hmem : i0 ∈ Klist :=
      (Finset.mem_sort (r := (· ≤ ·))).mpr (hbase_K (by simp [base]))
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
    by_cases hj0 : j = 0
    · subst hj0; exact hj_eq
    · have hlt := hidxK_strict (show (⟨0, by omega⟩ : Fin q) < ⟨j, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      change (idxK ⟨0, by omega⟩).1 < (Klist[j]'hj).1 at hlt
      rw [hj_eq] at hlt; simp [i0] at hlt
  have hidxK_last : idxK ⟨q - 1, by omega⟩ = i1 := by
    have hmem : i1 ∈ Klist :=
      (Finset.mem_sort (r := (· ≤ ·))).mpr (hbase_K (by simp [base]))
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
    by_cases hjl : j = q - 1
    · subst hjl; exact hj_eq
    · have hlt := hidxK_strict (show (⟨j, by omega⟩ : Fin q) < ⟨q - 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      change (Klist[j]'hj).1 < (idxK ⟨q - 1, by omega⟩).1 at hlt
      rw [hj_eq] at hlt
      have hlt_m : (idxK ⟨q - 1, by omega⟩).1 < m := (idxK ⟨q - 1, by omega⟩).2
      change m - 1 < (idxK ⟨q - 1, by omega⟩).1 at hlt
      omega
  have hidxL_0 : idxL ⟨0, by omega⟩ = i0 := by
    have hmem : i0 ∈ Llist := by
      rw [Finset.mem_sort]
      exact Finset.mem_image.mpr ⟨π.symm i0, hbase_K (by simp [base]), Equiv.apply_symm_apply _ _⟩
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
    by_cases hj0 : j = 0
    · subst hj0; exact hj_eq
    · have hlt := hidxL_strict (show (⟨0, by omega⟩ : Fin q) < ⟨j, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      change (idxL ⟨0, by omega⟩).1 < (Llist[j]'hj).1 at hlt
      rw [hj_eq] at hlt; simp [i0] at hlt
  have hidxL_last : idxL ⟨q - 1, by omega⟩ = i1 := by
    have hmem : i1 ∈ Llist := by
      rw [Finset.mem_sort]
      exact Finset.mem_image.mpr ⟨π.symm i1, hbase_K (by simp [base]), Equiv.apply_symm_apply _ _⟩
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
    by_cases hjl : j = q - 1
    · subst hjl; exact hj_eq
    · have hlt := hidxL_strict (show (⟨j, by omega⟩ : Fin q) < ⟨q - 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      change (Llist[j]'hj).1 < (idxL ⟨q - 1, by omega⟩).1 at hlt
      rw [hj_eq] at hlt
      have hlt_m : (idxL ⟨q - 1, by omega⟩).1 < m := (idxL ⟨q - 1, by omega⟩).2
      change m - 1 < (idxL ⟨q - 1, by omega⟩).1 at hlt
      omega
  -- Construct `π' : Equiv.Perm (Fin q)` such that `idxL (π' i) = π (idxK i)`!
  have hex_L : ∀ i : Fin q, ∃ j : Fin q, idxL j = π (idxK i) := fun i => by
    have hmem : π (idxK i) ∈ Llist := (Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_image_of_mem π (hidxK_mem i))
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨j, by omega⟩, hj_eq⟩
  let fπ : Fin q → Fin q := fun i => (hex_L i).choose
  have hfπ_spec : ∀ i : Fin q, idxL (fπ i) = π (idxK i) := fun i => (hex_L i).choose_spec
  have hfπ_inj : Function.Injective fπ := fun i₁ i₂ hEq =>
    hidxK_strict.injective (π.injective ((hfπ_spec i₁).symm.trans ((congrArg idxL hEq).trans (hfπ_spec i₂))))
  let π' : Equiv.Perm (Fin q) := Equiv.ofBijective fπ (Finite.injective_iff_bijective.mp hfπ_inj)
  have hπ'_0 : π' ⟨0, by omega⟩ ≠ ⟨q - 1, by omega⟩ := fun h => by
    have h1 := hfπ_spec ⟨0, by omega⟩
    change idxL (π' ⟨0, by omega⟩) = π (idxK ⟨0, by omega⟩) at h1
    rw [h, hidxL_last, hidxK_0] at h1
    exact hπ_cr.1 h1.symm
  have hπ'_last : π' ⟨q - 1, by omega⟩ ≠ ⟨0, by omega⟩ := fun h => by
    have h1 := hfπ_spec ⟨q - 1, by omega⟩
    change idxL (π' ⟨q - 1, by omega⟩) = π (idxK ⟨q - 1, by omega⟩) at h1
    rw [h, hidxL_0, hidxK_last] at h1
    exact hπ_cr.2 h1.symm
  let a' : Fin q → ℕ := fun i => a (idxK i)
  let b' : Fin q → ℕ := fun i => b (idxL i)
  have hord' : CyclicSublist (List.ofFn a' ++ List.ofFn b') S.sites := by
    have hsubA : (List.ofFn a').Sublist (List.ofFn a) := by
      have hsub_idx : (List.ofFn idxK).Sublist (List.finRange m) := by
        have h1 : ∀ (l : List (Fin m)), l.Pairwise (· < ·) → l.Sublist (List.finRange m) := by
          intro l hpw
          have hsub : ∀ (k : ℕ) (l : List (Fin m)), l.Pairwise (· < ·) → (∀ x ∈ l, x.1 < k) →
              l.Sublist ((List.finRange m).take k) := by
            intro k; induction k with
            | zero =>
              intro l _ hlt; cases l with
              | nil => simp
              | cons x _ => exfalso; have := hlt x (List.mem_cons_self ..); omega
            | succ k ih =>
              intro l hpw hlt
              by_cases hkm : k < m
              · have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hkm⟩] := by
                  rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
                rw [htake]
                by_cases hmem : (⟨k, hkm⟩ : Fin m) ∈ l
                · obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hmem
                  have hl2_nil : l₂ = [] := by
                    cases l₂ with
                    | nil => rfl
                    | cons y _ =>
                      rw [hl_eq, List.pairwise_append] at hpw
                      have hy := hpw.2.1
                      rw [List.pairwise_cons] at hy
                      have hky := hy.1 y (List.mem_cons_self ..)
                      have hylt := hlt y (by rw [hl_eq]; simp)
                      exact absurd hky (by change ¬ k < y.1; omega)
                  rw [hl_eq, hl2_nil]
                  have hpw1 : l₁.Pairwise (· < ·) := by
                    rw [hl_eq, hl2_nil, List.pairwise_append] at hpw; exact hpw.1
                  have hlt1 : ∀ x ∈ l₁, x.1 < k := fun x hx => by
                    rw [hl_eq, hl2_nil, List.pairwise_append] at hpw
                    exact hpw.2.2 x hx ⟨k, hkm⟩ (List.mem_cons_self ..)
                  exact (ih l₁ hpw1 hlt1).append (List.Sublist.refl _)
                · exact (ih l hpw fun x hx => by
                    have := hlt x hx
                    have hne : x ≠ ⟨k, hkm⟩ := fun h => hmem (h ▸ hx)
                    have : x.1 ≠ k := fun h => hne (Fin.ext h)
                    omega).trans (List.sublist_append_left _ _)
              · have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k := by
                  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
                rw [htake]
                exact ih l hpw fun x hx => by have := x.2; omega
          simpa [List.take_of_length_le (show (List.finRange m).length ≤ m by simp)] using
            hsub m l hpw (fun x _ => x.2)
        have hpw : (List.ofFn idxK).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [List.getElem_ofFn]
          exact hidxK_strict (Fin.mk_lt_mk.mpr hij)
        exact h1 _ hpw
      have hmap := hsub_idx.map a
      simpa [List.map_ofFn, List.ofFn_eq_map, a', Function.comp_def] using hmap
    have hsubB : (List.ofFn b').Sublist (List.ofFn b) := by
      have hsub_idx : (List.ofFn idxL).Sublist (List.finRange m) := by
        have h1 : ∀ (l : List (Fin m)), l.Pairwise (· < ·) → l.Sublist (List.finRange m) := by
          intro l hpw
          have hsub : ∀ (k : ℕ) (l : List (Fin m)), l.Pairwise (· < ·) → (∀ x ∈ l, x.1 < k) →
              l.Sublist ((List.finRange m).take k) := by
            intro k; induction k with
            | zero =>
              intro l _ hlt; cases l with
              | nil => simp
              | cons x _ => exfalso; have := hlt x (List.mem_cons_self ..); omega
            | succ k ih =>
              intro l hpw hlt
              by_cases hkm : k < m
              · have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hkm⟩] := by
                  rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
                rw [htake]
                by_cases hmem : (⟨k, hkm⟩ : Fin m) ∈ l
                · obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hmem
                  have hl2_nil : l₂ = [] := by
                    cases l₂ with
                    | nil => rfl
                    | cons y _ =>
                      rw [hl_eq, List.pairwise_append] at hpw
                      have hy := hpw.2.1; rw [List.pairwise_cons] at hy
                      have hky := hy.1 y (List.mem_cons_self ..)
                      have hylt := hlt y (by rw [hl_eq]; simp)
                      exact absurd hky (by change ¬ k < y.1; omega)
                  rw [hl_eq, hl2_nil]
                  have hpw1 : l₁.Pairwise (· < ·) := by
                    rw [hl_eq, hl2_nil, List.pairwise_append] at hpw; exact hpw.1
                  have hlt1 : ∀ x ∈ l₁, x.1 < k := fun x hx => by
                    rw [hl_eq, hl2_nil, List.pairwise_append] at hpw
                    exact hpw.2.2 x hx ⟨k, hkm⟩ (List.mem_cons_self ..)
                  exact (ih l₁ hpw1 hlt1).append (List.Sublist.refl _)
                · exact (ih l hpw fun x hx => by
                    have := hlt x hx
                    have hne : x ≠ ⟨k, hkm⟩ := fun h => hmem (h ▸ hx)
                    have : x.1 ≠ k := fun h => hne (Fin.ext h)
                    omega).trans (List.sublist_append_left _ _)
              · have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k := by
                  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
                rw [htake]
                exact ih l hpw fun x hx => by have := x.2; omega
          simpa [List.take_of_length_le (show (List.finRange m).length ≤ m by simp)] using
            hsub m l hpw (fun x _ => x.2)
        have hpw : (List.ofFn idxL).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [List.getElem_ofFn]
          exact hidxL_strict (Fin.mk_lt_mk.mpr hij)
        exact h1 _ hpw
      have hmap := hsub_idx.map b
      simpa [List.map_ofFn, List.ofFn_eq_map, b', Function.comp_def] using hmap
    obtain ⟨rot, hrot⟩ := hord_ab
    exact ⟨rot, (hsubA.append hsubB).trans hrot⟩
  let T' : Transaction := ⟨List.ofFn fun i : Fin q => T.paths[(e.symm (idxK i)).1]'(by omega)⟩
  have hT'_len : T'.paths.length = q := by simp [T']
  have hT'_cr_bp : IsCrookedPairing S.sites (bijectionPairs a' b' π') :=
    (isCrookedPairing_bijection_iff (by omega) hS.2.1 a' b' hord' π').mpr ⟨hπ'_0, hπ'_last⟩
  have hT'_perm : ((T'.paths.map fun P => (P.first, P.last)).map fun p => s(p.1, p.2)).Perm
      ((bijectionPairs a' b' π').map fun p => s(p.1, p.2)) := by
    apply List.Perm.of_eq
    apply List.ext_getElem (by simp [T', bijectionPairs])
    intro i hi1 hi2
    have hiq : i < q := by simpa [T'] using hi1
    simp only [T', bijectionPairs, List.getElem_map, List.getElem_ofFn]
    have hm_i := hmatch (e.symm (idxK ⟨i, hiq⟩))
    simp only [pairs, Fin.getElem_fin, List.getElem_map, Equiv.apply_symm_apply] at hm_i
    have hpi : b (π (idxK ⟨i, hiq⟩)) = b' (π' ⟨i, hiq⟩) := by
      dsimp only [b']; rw [← hfπ_spec ⟨i, hiq⟩]; rfl
    rw [hpi] at hm_i
    rcases hm_i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
  have hT'_cr : IsCrookedPairing S.sites (T'.paths.map fun P => (P.first, P.last)) :=
    (IsCrookedPairing.of_unordered_perm hT'_perm).mpr hT'_cr_bp
  have hT'_disj : ∀ i j : Fin T'.paths.length, i ≠ j → ∀ v ∈ T'.paths[i].verts, v ∉ T'.paths[j].verts := by
    intro i j hij v hvi hvj
    have hiq : i.1 < q := by simpa [T'] using i.2
    have hjq : j.1 < q := by simpa [T'] using j.2
    simp only [T', Fin.getElem_fin, List.getElem_ofFn] at hvi hvj
    have hne : (⟨(e.symm (idxK ⟨i.1, hiq⟩)).1, by omega⟩ : Fin T.paths.length) ≠
        ⟨(e.symm (idxK ⟨j.1, hjq⟩)).1, by omega⟩ := fun h => by
      have hval : (e.symm (idxK ⟨i.1, hiq⟩)).1 = (e.symm (idxK ⟨j.1, hjq⟩)).1 := Fin.mk.inj h
      have h1 : e.symm (idxK ⟨i.1, hiq⟩) = e.symm (idxK ⟨j.1, hjq⟩) := Fin.ext hval
      have h2 : (⟨i.1, hiq⟩ : Fin q) = ⟨j.1, hjq⟩ := hidxK_strict.injective (e.symm.injective h1)
      exact hij (Fin.ext (Fin.mk.inj h2))
    exact hT.2.1 _ _ hne v hvi hvj
  have hT'_imp_cr := improper_crooked_of_pairing
    (fun P hPm => by
      simp only [T', List.mem_ofFn] at hPm
      obtain ⟨i, rfl⟩ := hPm
      exact (hT.1 _ (List.getElem_mem _)).1)
    hT'_disj hT'_cr
  refine ⟨T', ⟨fun P hPm => ?_, hT'_disj, hT'_imp_cr.1.2.2⟩, hT'_imp_cr.2, hT'_len⟩
  simp only [T', List.mem_ofFn] at hPm
  obtain ⟨i, rfl⟩ := hPm
  exact hT.1 _ (List.getElem_mem _)

/-! ## 4. Last-visit case (`totalVisits = 1` with obstructed single restrictions) -/

private lemma crosses_implies_not_consecutive {Ω ends : List ℕ}
    {a b c d : ℕ} (hcr : Crosses Ω a b c d) (hc : c ∈ ends) (hd : d ∈ ends) :
    ¬ ConsecutiveIn Ω ends a b := by
  rintro (h1 | h2)
  · rcases hcr with ⟨h, _⟩ | ⟨h, _⟩
    · exact h1 c hc h
    · exact h1 d hd h
  · rcases hcr with ⟨_, h⟩ | ⟨_, h⟩
    · exact h2 d hd h
    · exact h2 c hc h

private lemma cyclicBetween_rotate_iff {Ω : List ℕ} (hΩ : Ω.Nodup) (r : ℕ)
    {u v t : ℕ} (hu : u ∈ Ω) (hv : v ∈ Ω) (ht : t ∈ Ω) :
    CyclicBetween ((Ω.rotate r).idxOf u) ((Ω.rotate r).idxOf v) ((Ω.rotate r).idxOf t) ↔
      CyclicBetween (Ω.idxOf u) (Ω.idxOf v) (Ω.idxOf t) := by
  have hshift := fun (z : ℕ) (hz : z ∈ Ω) => CyclicSublist.idxOf_rotate hΩ r hz
  rw [hshift u hu, hshift v hv, hshift t ht]
  have huL : Ω.idxOf u < Ω.length := List.idxOf_lt_length_iff.mpr hu
  have hvL : Ω.idxOf v < Ω.length := List.idxOf_lt_length_iff.mpr hv
  have htL : Ω.idxOf t < Ω.length := List.idxOf_lt_length_iff.mpr ht
  set L := Ω.length
  set d := (L - r % L) % L
  have hdL : d < L := Nat.mod_lt _ (by omega)
  have heq_d : ∀ k, (k + (L - r % L)) % L = (k + d) % L := fun k => by
    dsimp only [d]; rw [Nat.add_mod, Nat.add_mod k ((L - r % L) % L), Nat.mod_mod]
  have hmod : ∀ k < L, (k + d) % L = if k + d < L then k + d else k + d - L := fun k hk => by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [heq_d, heq_d, heq_d, hmod _ huL, hmod _ hvL, hmod _ htL]
  unfold CyclicBetween
  split_ifs <;> omega

private lemma crosses_rotate_iff {Ω : List ℕ} (hΩ : Ω.Nodup) (r : ℕ)
    {a b c d : ℕ} (ha : a ∈ Ω) (hb : b ∈ Ω) (hc : c ∈ Ω) (hd : d ∈ Ω) :
    Crosses (Ω.rotate r) a b c d ↔ Crosses Ω a b c d := by
  unfold Crosses
  rw [cyclicBetween_rotate_iff hΩ r ha hb hc, cyclicBetween_rotate_iff hΩ r hb ha hd,
      cyclicBetween_rotate_iff hΩ r ha hb hd, cyclicBetween_rotate_iff hΩ r hb ha hc]

private lemma crosses_swap_pairs {Ω : List ℕ} {a b c d : ℕ}
    (hab : Ω.idxOf a ≠ Ω.idxOf b) (h : Crosses Ω a b c d) :
    Crosses Ω c d a b := by
  unfold Crosses CyclicBetween at h ⊢
  split_ifs at h ⊢ <;> omega

private lemma isSegment_rotate_range {Ω : List ℕ} (r lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ Ω.length) :
    IsSegment Ω {v | ∃ j, lo ≤ j ∧ j < hi ∧ (Ω.rotate r).getD j 0 = v} := by
  by_cases hL : Ω.length = 0
  · refine ⟨0, 0, by omega, ?_⟩
    ext v; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨j, _, _, _⟩; omega
    · rintro ⟨j, hj, _⟩; omega
  · refine ⟨(r + lo) % Ω.length, hi - lo, by omega, ?_⟩
    ext v; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj1, hj2, rfl⟩
      refine ⟨j - lo, by omega, ?_⟩
      have hmod_lt : ((r + lo) % Ω.length + (j - lo)) % Ω.length < Ω.length :=
        Nat.mod_lt _ (by omega)
      rw [List.getD_eq_getElem _ _ hmod_lt, List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_rotate]
      congr 1
      have h1 : ((r + lo) % Ω.length + (j - lo)) % Ω.length = (r + j) % Ω.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [h1]; exact (Nat.add_comm j r) ▸ rfl
    · rintro ⟨t, ht, rfl⟩
      refine ⟨lo + t, by omega, by omega, ?_⟩
      have hmod_lt : ((r + lo) % Ω.length + t) % Ω.length < Ω.length :=
        Nat.mod_lt _ (by omega)
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hmod_lt,
        List.getElem_rotate]
      congr 1
      have h1 : ((r + lo) % Ω.length + t) % Ω.length = (lo + t + r) % Ω.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      exact h1.symm

private lemma last_visit_proper_crooked {S : Society} (hS : S.IsValid) {q : ℕ} (hq : 4 ≤ q)
    {T : Transaction} (hT : T.IsImproperTransaction S) (hC : T.IsCrooked S.sites)
    (hlen : T.paths.length = 2 * q - 2)
    (i : Fin T.paths.length) (idx : ℕ)
    (hidx0 : 0 < idx) (hidx_lt : idx + 1 < T.paths[i].verts.length)
    (hx_mem : T.paths[i].verts[idx]'(by omega) ∈ S.sites)
    (huniq_i : ∀ q' : ℕ, 0 < q' → ∀ hq'_lt : q' + 1 < T.paths[i].verts.length,
      T.paths[i].verts[q']'(by omega) ∈ S.sites → q' = idx)
    (hproper_other : ∀ j : Fin T.paths.length, j ≠ i → ∀ v ∈ T.paths[j].inner, v ∉ S.sites)
    (hcross_all : ∀ j : Fin T.paths.length, j ≠ i →
      Crosses S.sites T.paths[i].first T.paths[i].last T.paths[j].first T.paths[j].last) :
    ∃ T' : Transaction, T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧ T'.paths.length = q := by
  classical
  let P := T.paths[i]
  have hP_len : P.verts.length = T.paths[i].verts.length := rfl
  let a := P.first
  let b := P.last
  let x := P.verts[idx]'(by omega)
  have hP := hT.1 P (List.getElem_mem i.2)
  have hcr := isCrookedPairing_of_improper hT hC
  have ha_mem : a ∈ S.sites := hcr.1.mem_sites (mem_pairEnds_iff.mpr
    ⟨(a, b), List.mem_map.mpr ⟨P, List.getElem_mem i.2, rfl⟩, Or.inl rfl⟩)
  have hb_mem : b ∈ S.sites := hcr.1.mem_sites (mem_pairEnds_iff.mpr
    ⟨(a, b), List.mem_map.mpr ⟨P, List.getElem_mem i.2, rfl⟩, Or.inr rfl⟩)
  let r := S.sites.idxOf a
  let Ω' := S.sites.rotate r
  have hΩ'_nd : Ω'.Nodup := List.nodup_rotate.mpr hS.2.1
  have hΩ'_len : Ω'.length = S.sites.length := List.length_rotate S.sites r
  have ha_idx : Ω'.idxOf a = 0 := by
    have h := CyclicSublist.idxOf_rotate hS.2.1 r ha_mem
    have hr_lt : r < S.sites.length := List.idxOf_lt_length_iff.mpr ha_mem
    rw [h, Nat.mod_eq_of_lt hr_lt, Nat.add_sub_of_le hr_lt.le, Nat.mod_self]
  have hx_ne_ab : x ≠ a ∧ x ≠ b :=
    mem_inner_ne_first_last hP.2.1 hP.1 ((mem_inner_iff hP.2.1 hP.1 x).mpr ⟨idx, by omega, hidx0, by omega, rfl⟩)
  have hab_ne : a ≠ b := by
    obtain ⟨_, _, A, B, _, _, hAB, hAB_e⟩ := hT
    intro h
    have h' : P.first = P.last := h
    rcases hAB_e P (List.getElem_mem i.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.disjoint_left.mp hAB h1 (h' ▸ h2)
    · exact Set.disjoint_left.mp hAB h2 (h' ▸ h1)
  have hb_idx_pos : 0 < Ω'.idxOf b := by
    by_contra h0; push Not at h0
    have hEq := (List.idxOf_inj (List.mem_rotate.mpr hb_mem)).mp (by omega : Ω'.idxOf b = Ω'.idxOf a)
    exact hab_ne hEq.symm
  have hb_idx_lt : Ω'.idxOf b < Ω'.length := List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr hb_mem)
  have hx_idx_pos : 0 < Ω'.idxOf x := by
    by_contra h0; push Not at h0
    have hEq := (List.idxOf_inj (List.mem_rotate.mpr hx_mem)).mp (by omega : Ω'.idxOf x = Ω'.idxOf a)
    exact hx_ne_ab.1 hEq
  have hx_idx_ne_b : Ω'.idxOf x ≠ Ω'.idxOf b := fun h =>
    hx_ne_ab.2 ((List.idxOf_inj (List.mem_rotate.mpr hx_mem)).mp h)
  have hx_idx_lt : Ω'.idxOf x < Ω'.length := List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr hx_mem)
  have hbuild : ∀ (Ph : Path) (p1 p2 : ℕ),
      Ph.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} →
      (∀ v ∈ Ph.inner, v ∉ S.sites) →
      (∀ v ∈ Ph.verts, v ∈ P.verts) →
      Ph.first ∈ S.sites → Ph.last ∈ S.sites →
      Ω'.idxOf Ph.first = p1 → Ω'.idxOf Ph.last = p2 → p1 < p2 → p2 < Ω'.length →
      ∀ (J : Finset (Fin T.paths.length)), i ∉ J → J.card = q - 1 →
        (∀ j ∈ J,
          (T.paths[j].first ∈ S.sites ∧ T.paths[j].last ∈ S.sites) ∧
          ((p1 < Ω'.idxOf T.paths[j].first ∧ Ω'.idxOf T.paths[j].first < p2 ∧
            (Ω'.idxOf T.paths[j].last < p1 ∨ p2 < Ω'.idxOf T.paths[j].last)) ∨
           (p1 < Ω'.idxOf T.paths[j].last ∧ Ω'.idxOf T.paths[j].last < p2 ∧
            (Ω'.idxOf T.paths[j].first < p1 ∨ p2 < Ω'.idxOf T.paths[j].first)))) →
        ∃ T' : Transaction, T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧ T'.paths.length = q := by
    intro Ph p1 p2 hPh hPh_in hPh_sub hPhf hPhl hp1 hp2 hp12 hp2L J hiJ hJcard hJspec
    let Jlist := J.toList
    have hJlen : Jlist.length = q - 1 := by simp [Jlist, hJcard]
    let T' : Transaction := ⟨Ph :: Jlist.map (fun j => T.paths[j])⟩
    have hT'_len : T'.paths.length = q := by simp [T', hJlen]; omega
    let A : Set ℕ := {v | ∃ k, p1 ≤ k ∧ k < p2 ∧ Ω'.getD k 0 = v}
    let B : Set ℕ := {v | ∃ k, p2 ≤ k ∧ k < Ω'.length + p1 ∧ (Ω'.rotate p2).getD (k - p2) 0 = v}
    have hA_seg : IsSegment S.sites A := isSegment_rotate_range (Ω := S.sites) r p1 p2 (by omega) (by omega)
    have hB_seg : IsSegment S.sites B := by
      have h := isSegment_rotate_range (Ω := S.sites) (r + p2) 0 (Ω'.length - (p2 - p1))
        (by omega) (by rw [hΩ'_len]; omega)
      have hEq : B = {v | ∃ j, 0 ≤ j ∧ j < Ω'.length - (p2 - p1) ∧ (S.sites.rotate (r + p2)).getD j 0 = v} := by
        ext v
        change (∃ k, p2 ≤ k ∧ k < Ω'.length + p1 ∧ (Ω'.rotate p2).getD (k - p2) 0 = v) ↔ _
        rw [show Ω'.rotate p2 = S.sites.rotate (r + p2) from List.rotate_rotate S.sites r p2]
        constructor
        · rintro ⟨k, hk1, hk2, rfl⟩; exact ⟨k - p2, by omega, by omega, rfl⟩
        · rintro ⟨j, _, hj2, rfl⟩; exact ⟨p2 + j, by omega, by omega, by simp⟩
      rwa [hEq]
    have hA_iff : ∀ v ∈ S.sites, v ∈ A ↔ p1 ≤ Ω'.idxOf v ∧ Ω'.idxOf v < p2 := fun v hv => by
      have hv' : v ∈ Ω' := List.mem_rotate.mpr hv
      constructor
      · rintro ⟨k, hk1, hk2, rfl⟩
        rw [List.getD_eq_getElem _ _ (by omega), hΩ'_nd.idxOf_getElem]; exact ⟨hk1, hk2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Ω'.idxOf v, h1, h2, ?_⟩
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_idxOf]
    have hB_iff : ∀ v ∈ S.sites, v ∈ B ↔ Ω'.idxOf v < p1 ∨ p2 ≤ Ω'.idxOf v := fun v hv => by
      have hv' : v ∈ Ω' := List.mem_rotate.mpr hv
      have hidx_lt : Ω'.idxOf v < Ω'.length := List.idxOf_lt_length_iff.mpr hv'
      constructor
      · rintro ⟨k, hk1, hk2, rfl⟩
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_rotate, hΩ'_nd.idxOf_getElem]
        by_cases hlt : k < Ω'.length
        · right
          have h1 : (k - p2 + p2) % Ω'.length = k := by rw [Nat.sub_add_cancel hk1, Nat.mod_eq_of_lt hlt]
          omega
        · left
          have h1 : (k - p2 + p2) % Ω'.length = k - Ω'.length := by
            rw [Nat.sub_add_cancel hk1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      · intro h
        rcases h with h | h
        · refine ⟨Ω'.length + Ω'.idxOf v, by omega, by omega, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_rotate]
          have h1 : (Ω'.length + Ω'.idxOf v - p2 + p2) % Ω'.length = Ω'.idxOf v := by
            rw [Nat.sub_add_cancel (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hidx_lt]
          simp only [h1, List.getElem_idxOf]
        · refine ⟨Ω'.idxOf v, h, by omega, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_rotate]
          have h1 : (Ω'.idxOf v - p2 + p2) % Ω'.length = Ω'.idxOf v := by
            rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hidx_lt]
          simp only [h1, List.getElem_idxOf]
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_left]; intro v hvA hvB
      have hvS : v ∈ S.sites := hA_seg.mem_sites hvA
      have h1 := (hA_iff v hvS).mp hvA
      have h2 := (hB_iff v hvS).mp hvB
      omega
    have hcross_j : ∀ j ∈ J, Crosses S.sites Ph.first Ph.last T.paths[j].first T.paths[j].last := by
      intro j hj
      obtain ⟨⟨hjf, hjl⟩, hord_j⟩ := hJspec j hj
      rw [← crosses_rotate_iff hS.2.1 r hPhf hPhl hjf hjl]
      change Crosses Ω' Ph.first Ph.last T.paths[j].first T.paths[j].last
      unfold Crosses CyclicBetween
      rw [hp1, hp2]
      rcases hord_j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; split_ifs <;> omega
      · right; split_ifs <;> omega
    refine ⟨T', ⟨?_, ?_, A, B, hA_seg, hB_seg, hAB_disj, ?_⟩, ?_, hT'_len⟩
    · intro Q hQm
      simp only [T', List.mem_cons, List.mem_map] at hQm
      rcases hQm with rfl | ⟨j, hj, rfl⟩
      · exact ⟨hPh, hPh_in⟩
      · have hjJ : j ∈ J := Finset.mem_toList.mp hj
        exact ⟨hT.1 _ (List.getElem_mem j.2), hproper_other j (fun h => hiJ (h ▸ hjJ))⟩
    · intro u v huv w hwu hwv
      have hJnd : Jlist.Nodup := Finset.nodup_toList J
      rcases u with ⟨_ | k₁, hu⟩ <;> rcases v with ⟨_ | k₂, hv⟩
      · exact huv (Fin.ext rfl)
      · have hk : k₂ < Jlist.length := by simp [T'] at hv; omega
        have hwu' : w ∈ Ph.verts := hwu
        have hwv' : w ∈ T.paths[Jlist[k₂]'hk].verts := by simpa [T'] using hwv
        have hne_i : i ≠ Jlist[k₂]'hk := fun h => hiJ (h ▸ Finset.mem_toList.mp (List.getElem_mem hk))
        exact hT.2.1 i (Jlist[k₂]'hk) hne_i w (hPh_sub w hwu') hwv'
      · have hk1 : k₁ < Jlist.length := by simp [T'] at hu; omega
        have hwu' : w ∈ T.paths[Jlist[k₁]'hk1].verts := by simpa [T'] using hwu
        have hwv' : w ∈ Ph.verts := hwv
        have hne_i : Jlist[k₁]'hk1 ≠ i := fun h => hiJ (h ▸ Finset.mem_toList.mp (List.getElem_mem hk1))
        exact hT.2.1 (Jlist[k₁]'hk1) i hne_i w hwu' (hPh_sub w hwv')
      · have hk1 : k₁ < Jlist.length := by simp [T'] at hu; omega
        have hk2 : k₂ < Jlist.length := by simp [T'] at hv; omega
        have hwu' : w ∈ T.paths[Jlist[k₁]'hk1].verts := by simpa [T'] using hwu
        have hwv' : w ∈ T.paths[Jlist[k₂]'hk2].verts := by simpa [T'] using hwv
        have hne_k : Jlist[k₁]'hk1 ≠ Jlist[k₂]'hk2 := fun h => by
          have hk12 := (List.Nodup.getElem_inj_iff hJnd).mp h
          exact huv (Fin.ext (by dsimp only; omega))
        exact hT.2.1 _ _ hne_k w hwu' hwv'
    · intro Q hQm
      simp only [T', List.mem_cons, List.mem_map] at hQm
      rcases hQm with rfl | ⟨j, hj, rfl⟩
      · left; exact ⟨(hA_iff _ hPhf).mpr ⟨by omega, by omega⟩, (hB_iff _ hPhl).mpr (Or.inr (by omega))⟩
      · obtain ⟨⟨hjf, hjl⟩, hord_j⟩ := hJspec j (Finset.mem_toList.mp hj)
        rcases hord_j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · left; exact ⟨(hA_iff _ hjf).mpr ⟨by omega, by omega⟩, (hB_iff _ hjl).mpr (by omega)⟩
        · right; exact ⟨(hB_iff _ hjf).mpr (by omega), (hA_iff _ hjl).mpr ⟨by omega, by omega⟩⟩
    · intro Q hQm
      have hmem_ends : ∀ R ∈ T'.paths, R.first ∈ T'.ends ∧ R.last ∈ T'.ends := fun R hRm => by
        simp only [Transaction.ends, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨⟨R, hRm, Or.inl rfl⟩, ⟨R, hRm, Or.inr rfl⟩⟩
      simp only [T', List.mem_cons, List.mem_map] at hQm
      rcases hQm with rfl | ⟨j, hj, rfl⟩
      · have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨j₀, hj₀⟩ := hJne
        have hmem_j0 : T.paths[j₀] ∈ T'.paths :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j₀, Finset.mem_toList.mpr hj₀, rfl⟩)
        exact crosses_implies_not_consecutive (hcross_j j₀ hj₀)
          (hmem_ends _ hmem_j0).1 (hmem_ends _ hmem_j0).2
      · have hne_Ph : S.sites.idxOf Ph.first ≠ S.sites.idxOf Ph.last := fun h => by
          have heq := (List.idxOf_inj hPhf).mp h
          have : p1 = p2 := hp1.symm.trans ((congrArg (fun v => Ω'.idxOf v) heq).trans hp2)
          omega
        have hcr_sym := crosses_swap_pairs hne_Ph (hcross_j j (Finset.mem_toList.mp hj))
        have hmem_Ph : Ph ∈ T'.paths := List.mem_cons_self ..
        exact crosses_implies_not_consecutive hcr_sym
          (hmem_ends _ hmem_Ph).1 (hmem_ends _ hmem_Ph).2
  let others : Finset (Fin T.paths.length) := Finset.univ.erase i
  have hothers_card : others.card = 2 * q - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hothers_cross : ∀ j ∈ others,
      (T.paths[j].first ∈ S.sites ∧ T.paths[j].last ∈ S.sites) ∧
      ((0 < Ω'.idxOf T.paths[j].first ∧ Ω'.idxOf T.paths[j].first < Ω'.idxOf b ∧
        Ω'.idxOf b < Ω'.idxOf T.paths[j].last) ∨
       (0 < Ω'.idxOf T.paths[j].last ∧ Ω'.idxOf T.paths[j].last < Ω'.idxOf b ∧
        Ω'.idxOf b < Ω'.idxOf T.paths[j].first)) := by
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hcrj := hcross_all j hne
    have hjf : T.paths[j].first ∈ S.sites := hcr.1.mem_sites (mem_pairEnds_iff.mpr
      ⟨(T.paths[j].first, T.paths[j].last), List.mem_map.mpr ⟨T.paths[j], List.getElem_mem j.2, rfl⟩, Or.inl rfl⟩)
    have hjl : T.paths[j].last ∈ S.sites := hcr.1.mem_sites (mem_pairEnds_iff.mpr
      ⟨(T.paths[j].first, T.paths[j].last), List.mem_map.mpr ⟨T.paths[j], List.getElem_mem j.2, rfl⟩, Or.inr rfl⟩)
    refine ⟨⟨hjf, hjl⟩, ?_⟩
    have hcr' : Crosses Ω' a b T.paths[j].first T.paths[j].last :=
      (crosses_rotate_iff hS.2.1 r ha_mem hb_mem hjf hjl).mpr hcrj
    unfold Crosses CyclicBetween at hcr'
    rw [ha_idx] at hcr'
    split_ifs at hcr' <;> omega
  have hP1_path : (P.subpath 0 idx).IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} :=
    Path.subpath_isPathIn hP (lo := 0) (hi := idx) (by omega) (by omega)
  have hP2_path : (P.subpath idx (P.verts.length - 1)).IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} :=
    Path.subpath_isPathIn hP (lo := idx) (hi := P.verts.length - 1) (by omega) (by omega)
  have hP1_in : ∀ v ∈ (P.subpath 0 idx).inner, v ∉ S.sites := fun v hv hvS => by
    obtain ⟨q', _, hq1, hq2, rfl⟩ := subpath_inner_subset hP.2.1 (by omega) (by omega) v hv
    have := huniq_i q' hq1 (by omega) hvS; omega
  have hP2_in : ∀ v ∈ (P.subpath idx (P.verts.length - 1)).inner, v ∉ S.sites := fun v hv hvS => by
    obtain ⟨q', _, hq1, hq2, rfl⟩ := subpath_inner_subset hP.2.1 (by omega) (by omega) v hv
    have := huniq_i q' (by omega) (by omega) hvS; omega
  have hP1_sub : ∀ v ∈ (P.subpath 0 idx).verts, v ∈ P.verts := fun v hv => by
    obtain ⟨q', _, _, hq, rfl⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv
    exact List.getElem_mem hq
  have hP2_sub : ∀ v ∈ (P.subpath idx (P.verts.length - 1)).verts, v ∈ P.verts := fun v hv => by
    obtain ⟨q', _, _, hq, rfl⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) v).mp hv
    exact List.getElem_mem hq
  have hP1_first : (P.subpath 0 idx).first = a := by
    rw [Path.subpath_first (by omega) (by omega)]
    exact (path_first_eq_getElem (by omega)).symm
  have hP1_last : (P.subpath 0 idx).last = x := Path.subpath_last (by omega) (by omega)
  have hP2_first : (P.subpath idx (P.verts.length - 1)).first = x := Path.subpath_first (by omega) (by omega)
  have hP2_last : (P.subpath idx (P.verts.length - 1)).last = b := by
    rw [Path.subpath_last (by omega) (by omega)]
    exact (path_last_eq_getElem (by omega)).symm
  have hne_x : ∀ j ∈ others, T.paths[j].first ≠ x ∧ T.paths[j].last ≠ x := fun j hj => by
    have hne := (Finset.mem_erase.mp hj).1
    have hPj := hT.1 T.paths[j] (List.getElem_mem j.2)
    have hxm : x ∈ P.verts := List.getElem_mem (by omega)
    exact ⟨fun h => hT.2.1 j i hne x (h ▸ path_first_mem hPj.1) hxm,
           fun h => hT.2.1 j i hne x (h ▸ path_last_mem hPj.1) hxm⟩
  -- Use decidable integer comparisons directly (avoiding `Classical.propDecidable` on `Finset.filter`).
  let posF : Fin T.paths.length → ℕ := fun j => Ω'.idxOf T.paths[j].first
  let posL : Fin T.paths.length → ℕ := fun j => Ω'.idxOf T.paths[j].last
  let ix : ℕ := Ω'.idxOf x
  let ib : ℕ := Ω'.idxOf b
  by_cases hx_lt_b : ix < ib
  · let J1 := others.filter fun j => decide (posF j < ix ∨ posL j < ix)
    let J2 := others.filter fun j => decide ((ix < posF j ∧ posF j < ib) ∨ (ix < posL j ∧ posL j < ib))
    have hcov : others ⊆ J1 ∪ J2 := by
      intro j hj
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, decide_eq_true_eq, decide_eq_true_eq]
      obtain ⟨⟨hjf, hjl⟩, hord_j⟩ := hothers_cross j hj
      have ⟨hfx, hlx⟩ := hne_x j hj
      have hfx' : posF j ≠ ix := fun h => hfx ((List.idxOf_inj (List.mem_rotate.mpr hjf)).mp h)
      have hlx' : posL j ≠ ix := fun h => hlx ((List.idxOf_inj (List.mem_rotate.mpr hjl)).mp h)
      rcases hord_j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · by_cases hlt : posF j < ix
        · exact Or.inl ⟨hj, Or.inl hlt⟩
        · exact Or.inr ⟨hj, Or.inl ⟨by omega, h2⟩⟩
      · by_cases hlt : posL j < ix
        · exact Or.inl ⟨hj, Or.inr hlt⟩
        · exact Or.inr ⟨hj, Or.inr ⟨by omega, h2⟩⟩
    have hsum : 2 * q - 3 ≤ J1.card + J2.card := by
      calc 2 * q - 3 = others.card := hothers_card.symm
        _ ≤ (J1 ∪ J2).card := Finset.card_le_card hcov
        _ ≤ J1.card + J2.card := Finset.card_union_le J1 J2
    by_cases h1 : q - 1 ≤ J1.card
    · obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq h1
      refine hbuild (P.subpath 0 idx) 0 ix hP1_path hP1_in hP1_sub (hP1_first ▸ ha_mem)
        (hP1_last ▸ hx_mem) (by rw [hP1_first, ha_idx]) (by rw [hP1_last]) hx_idx_pos hx_idx_lt
        J (fun hi => (Finset.mem_erase.mp (Finset.mem_filter.mp (hJsub hi)).1).1 rfl) hJcard ?_
      intro j hj
      have ⟨hj_o, hj_p⟩ := Finset.mem_filter.mp (hJsub hj)
      rw [decide_eq_true_eq] at hj_p
      dsimp only [posF, posL, ix, ib] at hj_p
      obtain ⟨hmem_j, hord_j⟩ := hothers_cross j hj_o
      refine ⟨hmem_j, ?_⟩
      rcases hord_j with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
      · rcases hj_p with hp | hp
        · exact Or.inl ⟨h1', hp, Or.inr (by omega)⟩
        · omega
      · rcases hj_p with hp | hp
        · omega
        · exact Or.inr ⟨h1', hp, Or.inr (by omega)⟩
    · have h2 : q - 1 ≤ J2.card := by omega
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq h2
      refine hbuild (P.subpath idx (P.verts.length - 1)) ix ib hP2_path hP2_in hP2_sub
        (hP2_first ▸ hx_mem) (hP2_last ▸ hb_mem) (by rw [hP2_first]) (by rw [hP2_last]) hx_lt_b hb_idx_lt
        J (fun hi => (Finset.mem_erase.mp (Finset.mem_filter.mp (hJsub hi)).1).1 rfl) hJcard ?_
      intro j hj
      have ⟨hj_o, hj_p⟩ := Finset.mem_filter.mp (hJsub hj)
      rw [decide_eq_true_eq] at hj_p
      dsimp only [posF, posL, ix, ib] at hj_p
      obtain ⟨hmem_j, hord_j⟩ := hothers_cross j hj_o
      refine ⟨hmem_j, ?_⟩
      rcases hord_j with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
      · rcases hj_p with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · exact Or.inl ⟨hp1, hp2, Or.inr h3'⟩
        · omega
      · rcases hj_p with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · omega
        · exact Or.inr ⟨hp1, hp2, Or.inr h3'⟩
  · have hb_lt_x : ib < ix := by omega
    let J1 := others.filter fun j => decide ((ib < posF j ∧ posF j < ix) ∨ (ib < posL j ∧ posL j < ix))
    let J2 := others.filter fun j => decide (ix < posF j ∨ ix < posL j)
    have hcov : others ⊆ J1 ∪ J2 := by
      intro j hj
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, decide_eq_true_eq, decide_eq_true_eq]
      obtain ⟨⟨hjf, hjl⟩, hord_j⟩ := hothers_cross j hj
      have ⟨hfx, hlx⟩ := hne_x j hj
      have hfx' : posF j ≠ ix := fun h => hfx ((List.idxOf_inj (List.mem_rotate.mpr hjf)).mp h)
      have hlx' : posL j ≠ ix := fun h => hlx ((List.idxOf_inj (List.mem_rotate.mpr hjl)).mp h)
      rcases hord_j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · by_cases hlt : posL j < ix
        · exact Or.inl ⟨hj, Or.inr ⟨h3, hlt⟩⟩
        · exact Or.inr ⟨hj, Or.inr (by omega)⟩
      · by_cases hlt : posF j < ix
        · exact Or.inl ⟨hj, Or.inl ⟨h3, hlt⟩⟩
        · exact Or.inr ⟨hj, Or.inl (by omega)⟩
    have hsum : 2 * q - 3 ≤ J1.card + J2.card := by
      calc 2 * q - 3 = others.card := hothers_card.symm
        _ ≤ (J1 ∪ J2).card := Finset.card_le_card hcov
        _ ≤ J1.card + J2.card := Finset.card_union_le J1 J2
    by_cases h1 : q - 1 ≤ J1.card
    · obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq h1
      let P2rev : Path := ⟨(P.subpath idx (P.verts.length - 1)).verts.reverse,
        (P.subpath idx (P.verts.length - 1)).edges.reverse⟩
      have hP2rev_path : P2rev.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} := by
        obtain ⟨hne, hnd, hlen_e, hV, hE⟩ := hP2_path
        refine ⟨by simp [P2rev, hne], List.nodup_reverse.mpr hnd, by simp [P2rev, hlen_e],
          fun v hv => hV v (List.mem_reverse.mp hv), fun k => ?_⟩
        have hk : k.1 < (P.subpath idx (P.verts.length - 1)).edges.length := by simpa [P2rev] using k.2
        let k' : Fin (P.subpath idx (P.verts.length - 1)).edges.length :=
          ⟨(P.subpath idx (P.verts.length - 1)).edges.length - 1 - k.1, by omega⟩
        obtain ⟨hm, he_mem, hjoins⟩ := hE k'
        have he_eq : P2rev.edges[k.1]'k.2 = (P.subpath idx (P.verts.length - 1)).edges[k'.1]'k'.2 := by
          simp [P2rev, k', List.getElem_reverse]
        refine ⟨he_eq ▸ hm, he_eq ▸ he_mem, ?_⟩
        have hge : S.graph.edge ⟨P2rev.edges[k.1]'k.2, he_eq ▸ hm⟩ =
            S.graph.edge ⟨(P.subpath idx (P.verts.length - 1)).edges[k'.1]'k'.2, hm⟩ :=
          congrArg S.graph.edge (Fin.ext he_eq)
        change Joins (S.graph.edge ⟨P2rev.edges[k.1]'k.2, he_eq ▸ hm⟩) _ _
        rw [hge]
        have hv1 : P2rev.verts.getD k.1 0 = (P.subpath idx (P.verts.length - 1)).verts.getD (k'.1 + 1) 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [P2rev]; omega),
            List.getD_eq_getElem _ _ (by dsimp only [k']; omega)]
          simp only [P2rev, List.getElem_reverse]
          congr 1; dsimp only [k']; omega
        have hv2 : P2rev.verts.getD (k.1 + 1) 0 = (P.subpath idx (P.verts.length - 1)).verts.getD k'.1 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [P2rev]; omega),
            List.getD_eq_getElem _ _ (by dsimp only [k']; omega)]
          simp only [P2rev, List.getElem_reverse]
          congr 1; dsimp only [k']; omega
        rw [hv1, hv2]
        rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
      have hP2rev_first : P2rev.first = b := by
        rw [path_first_eq_getElem (List.length_pos_of_ne_nil hP2rev_path.1)]
        simp only [P2rev, List.getElem_reverse, Nat.sub_zero]
        rw [← path_last_eq_getElem (List.length_pos_of_ne_nil hP2_path.1), hP2_last]
      have hP2rev_last : P2rev.last = x := by
        rw [path_last_eq_getElem (List.length_pos_of_ne_nil hP2rev_path.1)]
        simp only [P2rev, List.length_reverse, List.getElem_reverse]
        have h0 : (P.subpath idx (P.verts.length - 1)).verts.length - 1 -
            ((P.subpath idx (P.verts.length - 1)).verts.length - 1) = 0 := by omega
        simp only [h0, ← path_first_eq_getElem (List.length_pos_of_ne_nil hP2_path.1), hP2_first]
      have hP2rev_in : ∀ v ∈ P2rev.inner, v ∉ S.sites := fun v hv hvS => by
        obtain ⟨q', _, hq1, hq2, hq_eq⟩ := (mem_inner_iff hP2rev_path.2.1 hP2rev_path.1 v).mp hv
        simp only [P2rev, List.length_reverse, List.getElem_reverse] at hq2 hq_eq
        apply hP2_in v ((mem_inner_iff hP2_path.2.1 hP2_path.1 v).mpr ⟨_, by omega, by omega, by omega, hq_eq⟩) hvS
      have hP2rev_sub : ∀ v ∈ P2rev.verts, v ∈ P.verts := fun v hv => hP2_sub v (List.mem_reverse.mp hv)
      refine hbuild P2rev ib ix hP2rev_path hP2rev_in hP2rev_sub
        (hP2rev_first ▸ hb_mem) (hP2rev_last ▸ hx_mem) (by rw [hP2rev_first]) (by rw [hP2rev_last])
        hb_lt_x hx_idx_lt J (fun hi => (Finset.mem_erase.mp (Finset.mem_filter.mp (hJsub hi)).1).1 rfl) hJcard ?_
      intro j hj
      have ⟨hj_o, hj_p⟩ := Finset.mem_filter.mp (hJsub hj)
      rw [decide_eq_true_eq] at hj_p
      dsimp only [posF, posL, ix, ib] at hj_p
      obtain ⟨hmem_j, hord_j⟩ := hothers_cross j hj_o
      refine ⟨hmem_j, ?_⟩
      rcases hord_j with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
      · rcases hj_p with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · omega
        · exact Or.inr ⟨hp1, hp2, Or.inl h2'⟩
      · rcases hj_p with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · exact Or.inl ⟨hp1, hp2, Or.inl h2'⟩
        · omega
    · have h2 : q - 1 ≤ J2.card := by omega
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq h2
      refine hbuild (P.subpath 0 idx) 0 ix hP1_path hP1_in hP1_sub (hP1_first ▸ ha_mem)
        (hP1_last ▸ hx_mem) (by rw [hP1_first, ha_idx]) (by rw [hP1_last]) hx_idx_pos hx_idx_lt
        J (fun hi => (Finset.mem_erase.mp (Finset.mem_filter.mp (hJsub hi)).1).1 rfl) hJcard ?_
      intro j hj
      have ⟨hj_o, hj_p⟩ := Finset.mem_filter.mp (hJsub hj)
      rw [decide_eq_true_eq] at hj_p
      dsimp only [posF, posL, ix, ib] at hj_p
      obtain ⟨hmem_j, hord_j⟩ := hothers_cross j hj_o
      refine ⟨hmem_j, ?_⟩
      rcases hord_j with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
      · rcases hj_p with hp | hp
        · omega
        · exact Or.inl ⟨h1', by omega, Or.inr hp⟩
      · rcases hj_p with hp | hp
        · exact Or.inr ⟨h1', by omega, Or.inr hp⟩
        · omega

private lemma map_eraseIdx_eq {α β : Type} (f : α → β) (l : List α) (idx : ℕ) :
    (l.eraseIdx idx).map f = (l.map f).eraseIdx idx := by
  induction l generalizing idx with
  | nil => simp
  | cons x xs ih =>
    cases idx with
    | zero => simp
    | succ idx => simp [ih]

private lemma double_crop_step {S : Society} {q : ℕ} {T : Transaction}
    (hT : T.IsImproperTransaction S) (hlen : T.paths.length = 2 * q - 2)
    (a₁ : Fin T.paths.length) {k₁ k₂ : ℕ} (hk1_0 : 0 < k₁) (hk12 : k₁ < k₂)
    (hk2_lt : k₂ + 1 < T.paths[a₁].verts.length)
    (hv1_S : T.paths[a₁].verts[k₁]'(by omega) ∈ S.sites)
    (d : Fin (T.paths.map fun P => (P.first, P.last)).length)
    (hda : d ≠ ⟨a₁.1, by simp [a₁.2]⟩)
    (hdbl : IsCrookedPairing S.sites
      (doubleCropDiscard (T.paths.map fun P => (P.first, P.last)) ⟨a₁.1, by simp [a₁.2]⟩ d
        (T.paths[a₁].verts[k₁]'(by omega)) (T.paths[a₁].verts[k₂]'(by omega)))) :
    ∃ T₁ : Transaction,
      totalVisits S.sites T₁.paths < totalVisits S.sites T.paths ∧
      T₁.IsImproperTransaction S ∧ T₁.IsCrooked S.sites ∧ T₁.paths.length = 2 * q - 2 := by
  have hPa1 := hT.1 T.paths[a₁] (List.getElem_mem a₁.2)
  have hlenP : T.paths[a₁].verts.length > 0 := by omega
  let P₁ := T.paths[a₁].subpath 0 k₁
  let P₂ := T.paths[a₁].subpath k₂ (T.paths[a₁].verts.length - 1)
  have hd_lt : d.1 < T.paths.length := by simpa using d.2
  let d' : Fin T.paths.length := ⟨d.1, hd_lt⟩
  have hda' : d' ≠ a₁ := fun h => hda (Fin.ext (show d.1 = a₁.1 from congrArg Fin.val h))
  let T₁ : Transaction := ⟨(T.paths.set a₁.1 P₁).eraseIdx d'.1 ++ [P₂]⟩
  have hP1_p : P₁.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} :=
    Path.subpath_isPathIn hPa1 (lo := 0) (hi := k₁) (by omega) (by omega)
  have hP2_p : P₂.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} :=
    Path.subpath_isPathIn hPa1 (lo := k₂) (hi := T.paths[a₁].verts.length - 1) (by omega) (by omega)
  have hP1_f : P₁.first = T.paths[a₁].first :=
    (Path.subpath_first (P := T.paths[a₁]) (lo := 0) (hi := k₁) (by omega) (by omega)).trans
      (path_first_eq_getElem hlenP).symm
  have hP1_l : P₁.last = T.paths[a₁].verts[k₁]'(by omega) :=
    Path.subpath_last (P := T.paths[a₁]) (lo := 0) (hi := k₁) (by omega) (by omega)
  have hP2_f : P₂.first = T.paths[a₁].verts[k₂]'(by omega) :=
    Path.subpath_first (P := T.paths[a₁]) (lo := k₂) (hi := T.paths[a₁].verts.length - 1) (by omega) (by omega)
  have hP2_l : P₂.last = T.paths[a₁].last :=
    (Path.subpath_last (P := T.paths[a₁]) (lo := k₂) (hi := T.paths[a₁].verts.length - 1) (by omega) (by omega)).trans
      (path_last_eq_getElem hlenP).symm
  have hmap_eq : T₁.paths.map (fun P => (P.first, P.last)) =
      doubleCropDiscard (T.paths.map fun P => (P.first, P.last)) ⟨a₁.1, by simp [a₁.2]⟩ d
        (T.paths[a₁].verts[k₁]'(by omega)) (T.paths[a₁].verts[k₂]'(by omega)) := by
    simp only [T₁, doubleCropDiscard, List.map_append, map_eraseIdx_eq, List.map_set,
      List.map_cons, List.map_nil, Fin.getElem_fin, List.getElem_map, hP1_f, hP1_l, hP2_f, hP2_l]
    rfl
  have hT₁_len : T₁.paths.length = 2 * q - 2 := by
    simp only [T₁, List.length_append, List.length_eraseIdx, List.length_set, List.length_cons,
      List.length_nil, d'.2, ↓reduceIte]; omega
  have hP12_disj : ∀ w ∈ P₁.verts, w ∉ P₂.verts := fun w hw1 hw2 => by
    obtain ⟨q1, _, hq1, _, h1eq⟩ := (Path.mem_subpath_verts_iff (P := T.paths[a₁]) (lo := 0) (hi := k₁) (by omega) (by omega) w).mp hw1
    obtain ⟨q2, hq2, _, _, h2eq⟩ := (Path.mem_subpath_verts_iff (P := T.paths[a₁]) (lo := k₂) (hi := T.paths[a₁].verts.length - 1) (by omega) (by omega) w).mp hw2
    have := (List.Nodup.getElem_inj_iff hPa1.2.1).mp (h1eq.trans h2eq.symm)
    omega
  have hbody_len : ((T.paths.set a₁.1 P₁).eraseIdx d'.1).length = T.paths.length - 1 := by
    rw [List.length_eraseIdx_of_lt (by simp [d'.2]), List.length_set]
  have horig : ∀ j (hj : j < ((T.paths.set a₁.1 P₁).eraseIdx d'.1).length),
      let k_orig := if j < d'.1 then j else j + 1
      ∃ hk : k_orig < T.paths.length,
        ((T.paths.set a₁.1 P₁).eraseIdx d'.1)[j]'hj =
          if k_orig = a₁.1 then P₁ else T.paths[k_orig]'hk := fun j hj => by
    have hk_lt : (if j < d'.1 then j else j + 1) < T.paths.length := by split_ifs <;> omega
    refine ⟨hk_lt, ?_⟩
    rw [List.getElem_eraseIdx]
    split_ifs with h1 h2 h3
    · simp [h2]
    · exact List.getElem_set_ne (Ne.symm h2) _
    · simp [h3]
    · exact List.getElem_set_ne (Ne.symm h3) _
  have hT₁_disj : ∀ u v : Fin T₁.paths.length, u ≠ v → ∀ w ∈ T₁.paths[u].verts, w ∉ T₁.paths[v].verts := by
    intro u v huv w hwu hwv
    by_cases hu_last : u.1 < ((T.paths.set a₁.1 P₁).eraseIdx d'.1).length <;>
    by_cases hv_last : v.1 < ((T.paths.set a₁.1 P₁).eraseIdx d'.1).length
    · obtain ⟨hku, hgu⟩ := horig u.1 hu_last
      obtain ⟨hkv, hgv⟩ := horig v.1 hv_last
      simp only [T₁, Fin.getElem_fin, List.getElem_append_left hu_last,
        List.getElem_append_left hv_last, hgu, hgv] at hwu hwv
      let ku := if u.1 < d'.1 then u.1 else u.1 + 1
      let kv := if v.1 < d'.1 then v.1 else v.1 + 1
      have hne_k : ku ≠ kv := by
        have hne_uv : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
        dsimp only [ku, kv]; split_ifs <;> omega
      have hwu' : w ∈ (T.paths[ku]'hku).verts := by
        by_cases heq : ku = a₁.1
        · simp only [ku, heq, ↓reduceIte] at hwu
          obtain ⟨q', _, _, hq', rfl⟩ := (Path.mem_subpath_verts_iff (P := T.paths[a₁]) (lo := 0) (hi := k₁) (by omega) (by omega) w).mp hwu
          simpa only [Fin.getElem_fin, heq] using List.getElem_mem hq'
        · simpa only [ku, heq, ↓reduceIte] using hwu
      have hwv' : w ∈ (T.paths[kv]'hkv).verts := by
        by_cases heq : kv = a₁.1
        · simp only [kv, heq, ↓reduceIte] at hwv
          obtain ⟨q', _, _, hq', rfl⟩ := (Path.mem_subpath_verts_iff (P := T.paths[a₁]) (lo := 0) (hi := k₁) (by omega) (by omega) w).mp hwv
          simpa only [Fin.getElem_fin, heq] using List.getElem_mem hq'
        · simpa only [kv, heq, ↓reduceIte] using hwv
      exact hT.2.1 ⟨ku, hku⟩ ⟨kv, hkv⟩ (fun h => hne_k (Fin.mk.inj h)) w hwu' hwv'
    · obtain ⟨hku, hgu⟩ := horig u.1 hu_last
      have hv_eq : v.1 - ((T.paths.set a₁.1 P₁).eraseIdx d'.1).length = 0 := by
        have := v.2; simp only [T₁, List.length_append, List.length_cons, List.length_nil] at this; omega
      simp only [T₁, Fin.getElem_fin, List.getElem_append_left hu_last,
        List.getElem_append_right (Nat.not_lt.mp hv_last), hgu, hv_eq, List.getElem_cons_zero] at hwu hwv
      let ku := if u.1 < d'.1 then u.1 else u.1 + 1
      by_cases heq : ku = a₁.1
      · simp only [ku, heq, ↓reduceIte] at hwu
        exact hP12_disj w hwu hwv
      · simp only [ku, heq, ↓reduceIte] at hwu
        obtain ⟨q', _, _, hq', rfl⟩ := (Path.mem_subpath_verts_iff (P := T.paths[a₁]) (lo := k₂) (hi := T.paths[a₁].verts.length - 1) (by omega) (by omega) w).mp hwv
        exact hT.2.1 ⟨ku, hku⟩ a₁ (fun h => heq (congrArg Fin.val h)) _ hwu (List.getElem_mem hq')
    · obtain ⟨hkv, hgv⟩ := horig v.1 hv_last
      have hu_eq : u.1 - ((T.paths.set a₁.1 P₁).eraseIdx d'.1).length = 0 := by
        have := u.2; simp only [T₁, List.length_append, List.length_cons, List.length_nil] at this; omega
      simp only [T₁, Fin.getElem_fin, List.getElem_append_right (Nat.not_lt.mp hu_last),
        List.getElem_append_left hv_last, hgv, hu_eq, List.getElem_cons_zero] at hwu hwv
      let kv := if v.1 < d'.1 then v.1 else v.1 + 1
      by_cases heq : kv = a₁.1
      · simp only [kv, heq, ↓reduceIte] at hwv
        exact hP12_disj w hwv hwu
      · simp only [kv, heq, ↓reduceIte] at hwv
        obtain ⟨q', _, _, hq', rfl⟩ := (Path.mem_subpath_verts_iff (P := T.paths[a₁]) (lo := k₂) (hi := T.paths[a₁].verts.length - 1) (by omega) (by omega) w).mp hwu
        exact hT.2.1 a₁ ⟨kv, hkv⟩ (fun h => heq (congrArg Fin.val h).symm) _ (List.getElem_mem hq') hwv
    · exfalso
      have := u.2; have := v.2
      simp only [T₁, List.length_append, List.length_cons, List.length_nil] at *
      exact huv (Fin.ext (by omega))
  have hT₁_ok := improper_crooked_of_pairing (fun P hPm => by
    simp only [T₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hPm
    rcases hPm with h1 | rfl
    · have h2 := List.mem_of_mem_eraseIdx h1
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h2
      by_cases hja : j = a₁.1
      · subst hja; simpa using hP1_p
      · rw [List.getElem_set_ne (Ne.symm hja)]; exact hT.1 _ (List.getElem_mem _)
    · exact hP2_p) hT₁_disj (hmap_eq ▸ hdbl)
  have hlt := totalVisits_double_lt hda'
    (countVisits_double_lt hPa1.2.1 hPa1.1 hk1_0 hk12 hk2_lt hv1_S)
  exact ⟨T₁, hlt, hT₁_ok.1, hT₁_ok.2, hT₁_len⟩

/-! ## 5. Main theorem: proper crooked `q`-transaction from improper crooked `(2q - 2)`-transaction -/

public section

/-- **Internal-visit elimination (Lemma 11.5 / Lemma 12.1):**
If a valid society `S` has an improper crooked transaction of order `2 * q - 2` (`q ≥ 4`), then `S`
has a proper crooked transaction of order `q`. -/
theorem exists_proper_crooked_of_improper_crooked {S : Society} (hS : S.IsValid) {q : ℕ}
    (hq : 4 ≤ q) {T₀ : Transaction} (hT₀ : T₀.IsImproperTransaction S)
    (hC₀ : T₀.IsCrooked S.sites) (hlen₀ : T₀.paths.length = 2 * q - 2) :
    ∃ T : Transaction, T.IsTransaction S ∧ T.IsCrooked S.sites ∧ T.paths.length = q := by
  classical
  suffices hrec : ∀ k : ℕ, ∀ T : Transaction,
      totalVisits S.sites T.paths = k →
      T.IsImproperTransaction S → T.IsCrooked S.sites → T.paths.length = 2 * q - 2 →
      ∃ T' : Transaction, T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧ T'.paths.length = q from
    hrec (totalVisits S.sites T₀.paths) T₀ rfl hT₀ hC₀ hlen₀
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hk hT hC hlen
    by_cases hk0 : k = 0
    · -- Zero internal visits: `T` is already proper! Shrink from `2q - 2` to `q`.
      have hproper : T.IsTransaction S := by
        refine ⟨fun P hPm => ⟨hT.1 P hPm, fun v hv hvS => ?_⟩, hT.2.1, hT.2.2⟩
        have hcnt0 : countVisits S.sites P = 0 := by
          have hsum0 : (T.paths.map (countVisits S.sites)).sum = 0 := hk.trans hk0
          have hle : countVisits S.sites P ≤ (T.paths.map (countVisits S.sites)).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨P, hPm, rfl⟩)
          omega
        have hmem_f : v ∈ P.inner.filter (fun w => decide (w ∈ S.sites)) :=
          List.mem_filter.mpr ⟨hv, decide_eq_true hvS⟩
        have hpos : 0 < countVisits S.sites P := List.length_pos_of_mem hmem_f
        omega
      exact shrink_proper_crooked hS hq hproper hC (by omega)
    · -- At least one internal visit!
      have hcr := isCrookedPairing_of_improper hT hC
      let pairs := T.paths.map fun P => (P.first, P.last)
      have hpairs_len : pairs.length = T.paths.length := List.length_map ..
      have hnot_end : ∀ (i : Fin T.paths.length) (x : ℕ), x ∈ T.paths[i].inner → x ∉ pairEnds pairs := by
        intro i x hxin hxend
        obtain ⟨p, hp, hpx⟩ := mem_pairEnds_iff.mp hxend
        obtain ⟨P', hP'm, rfl⟩ := List.mem_map.mp hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hP'm
        have hPi := hT.1 T.paths[i] (List.getElem_mem i.2)
        have hPj := hT.1 T.paths[j] (List.getElem_mem hj)
        by_cases hij : i = ⟨j, hj⟩
        · subst hij
          have ⟨h1, h2⟩ := mem_inner_ne_first_last hPi.2.1 hPi.1 hxin
          rcases hpx with h | h <;> [exact h1 h; exact h2 h]
        · have hx_in_i : x ∈ T.paths[i].verts :=
            (List.tail_sublist _).subset ((List.dropLast_sublist _).subset hxin)
          have hx_in_j : x ∈ T.paths[j].verts := by
            rcases hpx with rfl | rfl
            · exact path_first_mem hPj.1
            · exact path_last_mem hPj.1
          exact hT.2.1 i ⟨j, hj⟩ hij x hx_in_i hx_in_j
      -- Helper for a single restriction step (reduces `totalVisits` strictly and applies `ih`!)
      have hsingle_crop : ∀ (i : Fin T.paths.length) (idx : ℕ) (hidx0 : 0 < idx)
          (hidx_lt : idx + 1 < T.paths[i].verts.length)
          (hx_mem : T.paths[i].verts[idx]'(by omega) ∈ S.sites),
          (IsCrookedPairing S.sites (cropFirst pairs ⟨i.1, by omega⟩ (T.paths[i].verts[idx]'(by omega))) ∨
           IsCrookedPairing S.sites (cropSecond pairs ⟨i.1, by omega⟩ (T.paths[i].verts[idx]'(by omega)))) →
          ∃ T' : Transaction, T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧ T'.paths.length = q := by
        intro i idx hidx0 hidx_lt hx_mem hcr_step
        have hPi := hT.1 T.paths[i] (List.getElem_mem i.2)
        rcases hcr_step with hcf | hcs
        · let P' := T.paths[i].subpath 0 idx
          let T₁ : Transaction := ⟨T.paths.set i.1 P'⟩
          have hP'_p : P'.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} :=
            Path.subpath_isPathIn hPi (lo := 0) (hi := idx) (by omega) (by omega)
          have hP'_f : P'.first = T.paths[i].first := by
            rw [Path.subpath_first (by omega) (by omega)]; exact (path_first_eq_getElem (by omega)).symm
          have hP'_l : P'.last = T.paths[i].verts[idx]'(by omega) := Path.subpath_last (by omega) (by omega)
          have hmap_eq : T₁.paths.map (fun P => (P.first, P.last)) =
              cropFirst pairs ⟨i.1, by omega⟩ (T.paths[i].verts[idx]'(by omega)) := by
            simp only [T₁, cropFirst, pairs, List.map_set, Fin.getElem_fin, List.getElem_map, hP'_f, hP'_l]
          have hT₁_disj : ∀ a b : Fin T₁.paths.length, a ≠ b → ∀ v ∈ T₁.paths[a].verts, v ∉ T₁.paths[b].verts := by
            intro a b hab v hva hvb
            have ha : a.1 < T.paths.length := by simpa [T₁] using a.2
            have hb : b.1 < T.paths.length := by simpa [T₁] using b.2
            have hsub : ∀ c (hc : c < T.paths.length) w, w ∈ ((T.paths.set i.1 P')[c]'(by simpa using hc)).verts →
                w ∈ (T.paths[c]'hc).verts := fun c hc w hw => by
              by_cases hci : c = i.1
              · subst hci; simp only [List.getElem_set_self] at hw
                obtain ⟨q', _, _, hq', rfl⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) w).mp hw
                exact List.getElem_mem hq'
              · rwa [List.getElem_set_ne (Ne.symm hci)] at hw
            exact hT.2.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Fin.ext (Fin.mk.inj h))) v
              (hsub a.1 ha v hva) (hsub b.1 hb v hvb)
          have hT₁_ok := improper_crooked_of_pairing (fun P hPm => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hPm
            by_cases hji : j = i.1
            · subst hji; simpa [T₁] using hP'_p
            · simp only [T₁, List.getElem_set_ne (Ne.symm hji)]; exact hT.1 _ (List.getElem_mem _))
            hT₁_disj (hmap_eq ▸ hcf)
          have hlt := totalVisits_set_lt i.2 (countVisits_subpath_lt hPi.2.1 hPi.1 (lo := 0) (hi := idx)
            (by omega) (by omega) hidx0 hidx_lt (Or.inr le_rfl) hx_mem)
          exact ih _ (hk ▸ hlt) T₁ rfl hT₁_ok.1 hT₁_ok.2 (by simp [T₁, hlen])
        · let P' := T.paths[i].subpath idx (T.paths[i].verts.length - 1)
          let T₁ : Transaction := ⟨T.paths.set i.1 P'⟩
          have hP'_p : P'.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} :=
            Path.subpath_isPathIn hPi (lo := idx) (hi := T.paths[i].verts.length - 1) (by omega) (by omega)
          have hP'_f : P'.first = T.paths[i].verts[idx]'(by omega) := Path.subpath_first (by omega) (by omega)
          have hP'_l : P'.last = T.paths[i].last := by
            rw [Path.subpath_last (by omega) (by omega)]; exact (path_last_eq_getElem (by omega)).symm
          have hmap_eq : T₁.paths.map (fun P => (P.first, P.last)) =
              cropSecond pairs ⟨i.1, by omega⟩ (T.paths[i].verts[idx]'(by omega)) := by
            simp only [T₁, cropSecond, pairs, List.map_set, Fin.getElem_fin, List.getElem_map, hP'_f, hP'_l]
          have hT₁_disj : ∀ a b : Fin T₁.paths.length, a ≠ b → ∀ v ∈ T₁.paths[a].verts, v ∉ T₁.paths[b].verts := by
            intro a b hab v hva hvb
            have ha : a.1 < T.paths.length := by simpa [T₁] using a.2
            have hb : b.1 < T.paths.length := by simpa [T₁] using b.2
            have hsub : ∀ c (hc : c < T.paths.length) w, w ∈ ((T.paths.set i.1 P')[c]'(by simpa using hc)).verts →
                w ∈ (T.paths[c]'hc).verts := fun c hc w hw => by
              by_cases hci : c = i.1
              · subst hci; simp only [List.getElem_set_self] at hw
                obtain ⟨q', _, _, hq', rfl⟩ := (Path.mem_subpath_verts_iff (by omega) (by omega) w).mp hw
                exact List.getElem_mem hq'
              · rwa [List.getElem_set_ne (Ne.symm hci)] at hw
            exact hT.2.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Fin.ext (Fin.mk.inj h))) v
              (hsub a.1 ha v hva) (hsub b.1 hb v hvb)
          have hT₁_ok := improper_crooked_of_pairing (fun P hPm => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hPm
            by_cases hji : j = i.1
            · subst hji; simpa [T₁] using hP'_p
            · simp only [T₁, List.getElem_set_ne (Ne.symm hji)]; exact hT.1 _ (List.getElem_mem _))
            hT₁_disj (hmap_eq ▸ hcs)
          have hlt := totalVisits_set_lt i.2 (countVisits_subpath_lt hPi.2.1 hPi.1 (lo := idx)
            (hi := T.paths[i].verts.length - 1) (by omega) (by omega) hidx0 hidx_lt (Or.inl le_rfl) hx_mem)
          exact ih _ (hk ▸ hlt) T₁ rfl hT₁_ok.1 hT₁_ok.2 (by simp [T₁, hlen])
      -- Pick a first internal visit `(i₁, idx₁)`!
      have hex1 : ∃ i₁ : Fin T.paths.length, 0 < countVisits S.sites T.paths[i₁] := by
        by_contra hall; push Not at hall
        have hzero : totalVisits S.sites T.paths = 0 := by
          unfold totalVisits
          rw [List.sum_eq_zero_iff]
          intro n hn
          obtain ⟨P, hPm, rfl⟩ := List.mem_map.mp hn
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hPm
          have := hall ⟨j, hj⟩
          simp only [Fin.getElem_fin] at this; omega
        omega
      obtain ⟨i₁, hi1_pos⟩ := hex1
      have hPi1 := hT.1 T.paths[i₁] (List.getElem_mem i₁.2)
      obtain ⟨x₁, hx1_f⟩ := List.exists_mem_of_length_pos hi1_pos
      have ⟨hx1_in, hx1_S⟩ := List.mem_filter.mp hx1_f
      have hx1_Sm : x₁ ∈ S.sites := of_decide_eq_true hx1_S
      obtain ⟨idx₁, _, hidx1_0, hidx1_lt, hidx1_eq⟩ := (mem_inner_iff hPi1.2.1 hPi1.1 x₁).mp hx1_in
      by_cases hk1 : k = 1
      · -- Exactly one internal visit!
        have hcnt_i1 : countVisits S.sites T.paths[i₁] = 1 := by
          have hle : countVisits S.sites T.paths[i₁] ≤ totalVisits S.sites T.paths :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨T.paths[i₁], List.getElem_mem i₁.2, rfl⟩)
          omega
        have hproper_other : ∀ j : Fin T.paths.length, j ≠ i₁ → ∀ v ∈ T.paths[j].inner, v ∉ S.sites := by
          intro j hne v hv hvS
          have hpos_j : 0 < countVisits S.sites T.paths[j] :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hv, decide_eq_true hvS⟩)
          have hsum_ge : countVisits S.sites T.paths[i₁] + countVisits S.sites T.paths[j] ≤ totalVisits S.sites T.paths := by
            have haux : ∀ (L : List Path) (a b : Fin L.length), a ≠ b →
                countVisits S.sites L[a] + countVisits S.sites L[b] ≤ totalVisits S.sites L := by
              intro L; induction L with
              | nil => intro a; exact Fin.elim0 a
              | cons hd tl ihL =>
                intro a b hab
                rcases a with ⟨_ | k₁, ha⟩ <;> rcases b with ⟨_ | k₂, hb⟩
                · exact absurd (Fin.ext rfl) hab
                · simp only [totalVisits, List.map_cons, List.sum_cons, Fin.getElem_fin,
                    List.getElem_cons_zero, List.getElem_cons_succ]
                  have hle : countVisits S.sites (tl[k₂]'(by simp at hb; omega)) ≤
                      (tl.map (countVisits S.sites)).sum :=
                    List.le_sum_of_mem (List.mem_map.mpr ⟨tl[k₂]'(by simp at hb; omega),
                      List.getElem_mem _, rfl⟩)
                  omega
                · simp only [totalVisits, List.map_cons, List.sum_cons, Fin.getElem_fin,
                    List.getElem_cons_zero, List.getElem_cons_succ]
                  have hle : countVisits S.sites (tl[k₁]'(by simp at ha; omega)) ≤
                      (tl.map (countVisits S.sites)).sum :=
                    List.le_sum_of_mem (List.mem_map.mpr ⟨tl[k₁]'(by simp at ha; omega),
                      List.getElem_mem _, rfl⟩)
                  omega
                · simp only [totalVisits, List.map_cons, List.sum_cons, Fin.getElem_fin,
                    List.getElem_cons_succ]
                  have h := ihL ⟨k₁, by simp at ha; omega⟩ ⟨k₂, by simp at hb; omega⟩
                    (fun heq => hab (Fin.ext (by have := Fin.mk.inj heq; dsimp only; omega)))
                  simp only [totalVisits, Fin.getElem_fin] at h; omega
            exact haux T.paths i₁ j hne.symm
          omega
        have huniq_i1 : ∀ q' : ℕ, 0 < q' → ∀ hq_lt : q' + 1 < T.paths[i₁].verts.length,
            T.paths[i₁].verts[q']'(by omega) ∈ S.sites → q' = idx₁ := by
          intro q' hq0 hq_lt hqS
          by_contra hne_q
          have hmem1 : T.paths[i₁].verts[idx₁]'(by omega) ∈ T.paths[i₁].inner.filter (fun v => decide (v ∈ S.sites)) :=
            List.mem_filter.mpr ⟨(mem_inner_iff hPi1.2.1 hPi1.1 _).mpr ⟨idx₁, by omega, hidx1_0, hidx1_lt, rfl⟩,
              decide_eq_true (hidx1_eq ▸ hx1_Sm)⟩
          have hmem2 : T.paths[i₁].verts[q']'(by omega) ∈ T.paths[i₁].inner.filter (fun v => decide (v ∈ S.sites)) :=
            List.mem_filter.mpr ⟨(mem_inner_iff hPi1.2.1 hPi1.1 _).mpr ⟨q', by omega, hq0, hq_lt, rfl⟩, decide_eq_true hqS⟩
          have hne_v : T.paths[i₁].verts[idx₁]'(by omega) ≠ T.paths[i₁].verts[q']'(by omega) := fun h =>
            hne_q ((List.Nodup.getElem_inj_iff hPi1.2.1).mp h).symm
          have hle2 : 2 ≤ countVisits S.sites T.paths[i₁] := by
            let F := (T.paths[i₁].inner.filter fun v => decide (v ∈ S.sites)).toFinset
            have hfc : F.card = countVisits S.sites T.paths[i₁] :=
              List.toFinset_card_of_nodup ((path_inner_nodup hPi1.2.1).filter _)
            have hpair : ({T.paths[i₁].verts[idx₁]'(by omega), T.paths[i₁].verts[q']'(by omega)} : Finset ℕ) ⊆ F := by
              intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
            have := Finset.card_le_card hpair
            rw [Finset.card_pair hne_v, hfc] at this; exact this
          omega
        have hpairs_len' : pairs.length = 2 * q - 2 := hpairs_len.trans hlen
        by_cases hcan : IsCrookedPairing S.sites (cropFirst pairs ⟨i₁.1, by rw [hpairs_len]; exact i₁.2⟩ (T.paths[i₁].verts[idx₁]'(by omega))) ∨
            IsCrookedPairing S.sites (cropSecond pairs ⟨i₁.1, by rw [hpairs_len]; exact i₁.2⟩ (T.paths[i₁].verts[idx₁]'(by omega)))
        · exact hsingle_crop i₁ idx₁ hidx1_0 hidx1_lt (hidx1_eq ▸ hx1_Sm) hcan
        · push Not at hcan
          have hcross := (lemma_11_5 hS.2.1 (by rw [hpairs_len']; omega) hcr).1
            ⟨i₁.1, by rw [hpairs_len]; exact i₁.2⟩ (hidx1_eq ▸ hx1_Sm)
            (hnot_end i₁ _ (hidx1_eq ▸ hx1_in)) hcan.1 hcan.2
          refine last_visit_proper_crooked hS hq hT hC hlen i₁ idx₁ hidx1_0 hidx1_lt (hidx1_eq ▸ hx1_Sm)
            huniq_i1 hproper_other (fun j hne => ?_)
          have h := hcross ⟨j.1, by rw [hpairs_len]; exact j.2⟩ (fun heq => hne (Fin.ext (Fin.mk.inj heq)))
          simpa [pairs] using h
      · have hex2 : ∃ (i₂ : Fin T.paths.length) (idx₂ : ℕ) (hidx2_lt : idx₂ + 1 < T.paths[i₂].verts.length),
            0 < idx₂ ∧ T.paths[i₂].verts[idx₂]'(by omega) ∈ S.sites ∧
            (i₂ ≠ i₁ ∨ idx₂ ≠ idx₁) := by
          by_cases hgt1 : 1 < countVisits S.sites T.paths[i₁]
          · let filt := T.paths[i₁].inner.filter fun v => decide (v ∈ S.sites)
            have hnd_f : filt.Nodup := (path_inner_nodup hPi1.2.1).filter _
            have hlen_f : 2 ≤ filt.length := hgt1
            have hne01 : filt[0]'(by omega) ≠ filt[1]'(by omega) := fun h => by
              have := (List.Nodup.getElem_inj_iff hnd_f).mp h; omega
            have hpick : ∃ x₂ ∈ filt, x₂ ≠ x₁ := by
              by_cases h0 : filt[0]'(by omega) = x₁
              · exact ⟨filt[1]'(by omega), List.getElem_mem _, fun h => hne01 (h0.trans h.symm)⟩
              · exact ⟨filt[0]'(by omega), List.getElem_mem _, h0⟩
            obtain ⟨x₂, hx2_f, hx2_ne⟩ := hpick
            have ⟨hx2_in, hx2_S⟩ := List.mem_filter.mp hx2_f
            obtain ⟨idx₂, _, hidx2_0, hidx2_lt, hidx2_eq⟩ := (mem_inner_iff hPi1.2.1 hPi1.1 x₂).mp hx2_in
            exact ⟨i₁, idx₂, hidx2_lt, hidx2_0, hidx2_eq ▸ of_decide_eq_true hx2_S,
              Or.inr fun h => hx2_ne (hidx2_eq.symm.trans (by subst h; exact hidx1_eq))⟩
          · have hex_o : ∃ i₂ : Fin T.paths.length, i₂ ≠ i₁ ∧ 0 < countVisits S.sites T.paths[i₂] := by
              by_contra hno; push Not at hno
              have hsum_eq : totalVisits S.sites T.paths = countVisits S.sites T.paths[i₁] := by
                have haux : ∀ (L : List Path) (j : Fin L.length),
                    (∀ j' : Fin L.length, j' ≠ j → countVisits S.sites L[j'] = 0) →
                    totalVisits S.sites L = countVisits S.sites L[j] := by
                  intro L; induction L with
                  | nil => intro j; exact Fin.elim0 j
                  | cons hd tl ihL =>
                    intro j hj
                    rcases j with ⟨_ | j', hjlt⟩
                    · simp only [totalVisits, List.map_cons, List.sum_cons, Fin.getElem_fin, List.getElem_cons_zero]
                      have htl0 : (tl.map (countVisits S.sites)).sum = 0 := by
                        rw [List.sum_eq_zero_iff]; intro n hn
                        obtain ⟨Q, hQm, rfl⟩ := List.mem_map.mp hn
                        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hQm
                        exact hj ⟨t + 1, Nat.succ_lt_succ ht⟩ (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega)
                      omega
                    · simp only [totalVisits, List.map_cons, List.sum_cons, Fin.getElem_fin, List.getElem_cons_succ]
                      have hhd0 : countVisits S.sites hd = 0 :=
                        hj ⟨0, Nat.zero_lt_succ _⟩ (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega)
                      have htl := ihL ⟨j', Nat.lt_of_succ_lt_succ hjlt⟩ (fun t ht =>
                        hj ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ (fun heq => ht (Fin.ext (Nat.succ_inj.mp (Fin.mk.inj heq)))))
                      simp only [totalVisits, Fin.getElem_fin] at htl; omega
                exact haux T.paths i₁ (fun j hne => by have := hno j hne; omega)
              omega
            obtain ⟨i₂, hne12, hi2_pos⟩ := hex_o
            have hPi2 := hT.1 T.paths[i₂] (List.getElem_mem i₂.2)
            obtain ⟨x₂, hx2_f⟩ := List.exists_mem_of_length_pos hi2_pos
            have ⟨hx2_in, hx2_S⟩ := List.mem_filter.mp hx2_f
            obtain ⟨idx₂, _, hidx2_0, hidx2_lt, hidx2_eq⟩ := (mem_inner_iff hPi2.2.1 hPi2.1 x₂).mp hx2_in
            exact ⟨i₂, idx₂, hidx2_lt, hidx2_0, hidx2_eq ▸ of_decide_eq_true hx2_S, Or.inl hne12⟩
        obtain ⟨i₂, idx₂, hidx2_lt, hidx2_0, hx2_Sm, hdiff⟩ := hex2
        suffices htwo : ∀ (a₁ a₂ : Fin T.paths.length) (k₁ k₂ : ℕ),
            0 < k₁ → ∀ hk1_lt : k₁ + 1 < T.paths[a₁].verts.length, T.paths[a₁].verts[k₁]'(by omega) ∈ S.sites →
            0 < k₂ → ∀ hk2_lt : k₂ + 1 < T.paths[a₂].verts.length, T.paths[a₂].verts[k₂]'(by omega) ∈ S.sites →
            (a₁ ≠ a₂ ∨ k₁ < k₂) →
            ∃ T' : Transaction, T'.IsTransaction S ∧ T'.IsCrooked S.sites ∧ T'.paths.length = q by
          by_cases heq : i₁ = i₂
          · subst heq
            rcases lt_or_gt_of_ne (hdiff.resolve_left (fun h => h rfl)) with hlt | hlt
            · exact htwo i₁ i₁ idx₂ idx₁ hidx2_0 hidx2_lt hx2_Sm hidx1_0 hidx1_lt (hidx1_eq ▸ hx1_Sm) (Or.inr hlt)
            · exact htwo i₁ i₁ idx₁ idx₂ hidx1_0 hidx1_lt (hidx1_eq ▸ hx1_Sm) hidx2_0 hidx2_lt hx2_Sm (Or.inr hlt)
          · exact htwo i₁ i₂ idx₁ idx₂ hidx1_0 hidx1_lt (hidx1_eq ▸ hx1_Sm) hidx2_0 hidx2_lt hx2_Sm (Or.inl heq)
        intro a₁ a₂ k₁ k₂ hk1_0 hk1_lt hv1_S hk2_0 hk2_lt hv2_S hord12
        have hPa1 := hT.1 T.paths[a₁] (List.getElem_mem a₁.2)
        have hPa2 := hT.1 T.paths[a₂] (List.getElem_mem a₂.2)
        let v₁ := T.paths[a₁].verts[k₁]'(by omega)
        let v₂ := T.paths[a₂].verts[k₂]'(by omega)
        have hv1_in : v₁ ∈ T.paths[a₁].inner := (mem_inner_iff hPa1.2.1 hPa1.1 v₁).mpr ⟨k₁, by omega, hk1_0, hk1_lt, rfl⟩
        have hv2_in : v₂ ∈ T.paths[a₂].inner := (mem_inner_iff hPa2.2.1 hPa2.1 v₂).mpr ⟨k₂, by omega, hk2_0, hk2_lt, rfl⟩
        have hv12_ne : v₁ ≠ v₂ := by
          rcases hord12 with hne | hlt
          · exact fun h => hT.2.1 a₁ a₂ hne v₁ (List.getElem_mem _) (h ▸ List.getElem_mem _)
          · by_cases heq : a₁ = a₂
            · subst heq
              exact fun h => by have := (List.Nodup.getElem_inj_iff hPa1.2.1).mp h; omega
            · exact fun h => hT.2.1 a₁ a₂ heq v₁ (List.getElem_mem _) (h ▸ List.getElem_mem _)
        have hpairs_len' : pairs.length = 2 * q - 2 := hpairs_len.trans hlen
        have h5 := (lemma_11_5 hS.2.1 (by rw [hpairs_len']; omega) hcr).2
          ⟨a₁.1, by rw [hpairs_len]; exact a₁.2⟩ ⟨a₂.1, by rw [hpairs_len]; exact a₂.2⟩
          hv1_S hv2_S (hnot_end a₁ v₁ hv1_in) (hnot_end a₂ v₂ hv2_in) hv12_ne
        rcases h5 with h1 | h2 | h3 | h4 | ⟨ha_eq, d, hda, hdbl⟩
        · exact hsingle_crop a₁ k₁ hk1_0 hk1_lt hv1_S (Or.inl h1)
        · exact hsingle_crop a₁ k₁ hk1_0 hk1_lt hv1_S (Or.inr h2)
        · exact hsingle_crop a₂ k₂ hk2_0 hk2_lt hv2_S (Or.inl h3)
        · exact hsingle_crop a₂ k₂ hk2_0 hk2_lt hv2_S (Or.inr h4)
        · have ha12 : a₁ = a₂ := Fin.ext (Fin.mk.inj ha_eq)
          subst ha12
          have hk12 : k₁ < k₂ := hord12.resolve_left (fun h => h rfl)
          obtain ⟨T₁, hlt, hT₁_imp, hT₁_cr, hT₁_len⟩ :=
            double_crop_step hT hlen a₁ hk1_0 hk12 hk2_lt hv1_S d hda hdbl
          exact ih _ (hk ▸ hlt) T₁ rfl hT₁_imp hT₁_cr hT₁_len

end

end MinorDecomp

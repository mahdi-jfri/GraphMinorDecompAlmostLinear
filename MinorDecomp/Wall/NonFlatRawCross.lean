module

public import MinorDecomp.Wall.BlockSubtrans
public import MinorDecomp.Wall.RerouteCrosses
public import MinorDecomp.Wall.RestrictRendition
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of `[GSW, Lemma 7.1]`: crossing pair from a non-flat isolated block

Given `D : OrthTransData` on `s ≥ 17` cycles (`r₀ = 15`, cycles `C 1 .. C 16` for
`[GSW, Lemma 3.5]`), a deletion set `Z ⊆ CI_0.verts`, and a clean block `[sk .. sk + w' + 39]`
avoiding `𝒴` whose inner `w'`-path subtransaction `Q` (`L = sk + 20 .. Rf = sk + 20 + w' - 1`,
`w' ≥ 2`) is **isolated** but **not flat** in `SZ := deleteVertsSociety S Z`, this file constructs
two vertex-disjoint simple paths `X1, X2 ⊆ CI_{15}` linking
`(pO (L - 3))[xLo 15] ↔ (pO (Rf + 2))[yHi 15]` and `(pO (Rf + 2))[xLo 15] ↔ (pO (L - 3))[yHi 15]`,
such that every vertex of `X1 ∪ X2` lies in `(stripSubgraph SZ Q XQ YQ).verts`, on `D.pO col`
(`sk + 2 ≤ col ≤ Rf + 17`), or on the `[sk + 2 .. Rf + 17]` sub-arcs of `C 1 .. C 15`.
-/

namespace MinorDecomp

namespace Wall

/-! ## Private path, cycle-arc, and bare-chain detour helpers -/

public lemma path_verts_zero_nf {P : Path} (hne : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
  have h0 : ∀ (l : List ℕ) (hl : l ≠ []), l[0]'(List.length_pos_of_ne_nil hl) = l.headD 0 :=
    fun l hl => by cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl
  exact h0 P.verts hne

public lemma path_verts_last_nf {P : Path} (hne : P.verts ≠ []) :
    P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = P.last := by
  have hgl : ∀ (l : List ℕ) (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a t ih =>
      intro _
      cases t with
      | nil => rfl
      | cons b t' => exact ih (List.cons_ne_nil b t')
  unfold Path.last
  rw [hgl P.verts hne, List.getLast_eq_getElem]

public lemma path_first_mem_nf {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  rw [← path_verts_zero_nf hne]; exact List.getElem_mem _

public lemma path_head_eq_nf {P : Path} (hne : P.verts ≠ []) : P.verts.head? = some P.first := by
  rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, path_verts_zero_nf hne]

public lemma path_getLast_eq_nf {P : Path} (hne : P.verts ≠ []) : P.verts.getLast? = some P.last := by
  rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem, path_verts_last_nf hne]

public lemma path_isSimplePath_nf {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) : IsSimplePath G.adj P.verts := by
  refine ⟨hP.1, hP.2.1, fun k hk => ?_⟩
  have hke : k < P.edges.length := by have := hP.2.2.1; omega
  obtain ⟨hlt, _, hjo⟩ := hP.2.2.2.2 ⟨k, hke⟩
  have hne : P.verts[k]'(by omega) ≠ P.verts[k + 1]'hk := fun h => by
    have := (hP.2.1.getElem_inj_iff).mp h; omega
  rw [List.getD_eq_getElem P.verts 0 (n := k) (by omega), List.getD_eq_getElem P.verts 0 (n := k + 1) hk] at hjo
  exact ⟨hne, G.edge ⟨P.edges[k]'hke, hlt⟩, List.getElem_mem hlt, hjo⟩

public lemma isSimplePath_reverse_nf {G : SimpleGraph ℕ} {L : List ℕ}
    (h : IsSimplePath G L) : IsSimplePath G L.reverse := by
  refine ⟨by simpa using h.1, List.nodup_reverse.mpr h.2.1, fun k hk => ?_⟩
  rw [List.length_reverse] at hk
  rw [List.getElem_reverse, List.getElem_reverse]
  have h1 : L.length - 1 - (k + 1) + 1 = L.length - 1 - k := by omega
  have hadj : G.Adj (L[L.length - 1 - (k + 1)]'(by omega)) (L[L.length - 1 - k]'(by omega)) := by
    simpa only [h1] using h.2.2 (L.length - 1 - (k + 1)) (by omega)
  exact hadj.symm

public lemma mem_pathInner_iff_nf {α : Type*} [DecidableEq α] {J : List α} (hnd : J.Nodup)
    {u v : α} (hh : J.head? = some u) (ht : J.getLast? = some v) (x : α) :
    x ∈ pathInner J ↔ x ∈ J ∧ x ≠ u ∧ x ≠ v := by
  unfold pathInner
  have hne : J ≠ [] := by intro h; rw [h] at hh; simp at hh
  have h0 : J[0]'(List.length_pos_of_ne_nil hne) = u := by
    rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero] at hh; exact Option.some.inj hh
  have hl : J[J.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = v := by
    rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem] at ht; exact Option.some.inj ht
  constructor
  · intro hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    rw [List.length_dropLast, List.length_tail] at hi
    rw [List.getElem_dropLast, List.getElem_tail]
    have hlt : i + 1 < J.length := by omega
    refine ⟨List.getElem_mem hlt, ?_, ?_⟩
    · intro heq; rw [← h0] at heq; have := (hnd.getElem_inj_iff).mp heq; omega
    · intro heq; rw [← hl] at heq; have := (hnd.getElem_inj_iff).mp heq; omega
  · rintro ⟨hx, hxu, hxv⟩
    rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hxu (by subst h; exact h0)
    have hkl : k + 1 < J.length := by
      by_contra hge
      exact hxv (by rw [← hl]; congr 1; omega)
    rw [List.mem_iff_getElem]
    refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega

public lemma simplePath_splice_nf {G : SimpleGraph ℕ} {P Q : List ℕ} {m : ℕ}
    (hP : IsSimplePath G P) (hQ : IsSimplePath G Q)
    (hPt : P.getLast? = some m) (hQh : Q.head? = some m)
    (hinter : ∀ x ∈ P, x ∈ Q → x = m) :
    IsSimplePath G (P ++ Q.tail) ∧
    (P ++ Q.tail).head? = P.head? ∧
    (P ++ Q.tail).getLast? = Q.getLast? ∧
    (∀ x, x ∈ P ++ Q.tail ↔ x ∈ P ∨ x ∈ Q) ∧
    (∀ k (hk : k + 1 < (P ++ Q.tail).length),
      (∃ (i : ℕ) (hi : i + 1 < P.length),
        (P ++ Q.tail)[k]'(by omega) = P[i]'(by omega) ∧ (P ++ Q.tail)[k + 1]'hk = P[i + 1]'hi) ∨
      (∃ (i : ℕ) (hi : i + 1 < Q.length),
        (P ++ Q.tail)[k]'(by omega) = Q[i]'(by omega) ∧ (P ++ Q.tail)[k + 1]'hk = Q[i + 1]'hi)) := by
  cases hQeq : Q with
  | nil => rw [hQeq] at hQh; simp at hQh
  | cons q0 qs =>
    rw [hQeq] at hQh hQ hinter
    have hq0 : q0 = m := Option.some.inj hQh
    subst q0
    have hneP : P ≠ [] := hP.1
    have hPlast : P[P.length - 1]'(by have := List.length_pos_of_ne_nil hneP; omega) = m := by
      rw [List.getLast?_eq_getLast_of_ne_nil hneP, List.getLast_eq_getElem] at hPt
      exact Option.some.inj hPt
    have hmP : m ∈ P := hPlast ▸ List.getElem_mem _
    obtain ⟨hmqs, hnd_qs⟩ := List.nodup_cons.mp hQ.2.1
    have hdisj : ∀ x ∈ P, x ∉ qs := fun x hxP hxqs =>
      hmqs ((hinter x hxP (List.mem_cons_of_mem _ hxqs)) ▸ hxqs)
    have hstep : ∀ k (hk : k + 1 < (P ++ (m :: qs).tail).length),
        (∃ (i : ℕ) (hi : i + 1 < P.length),
          (P ++ (m :: qs).tail)[k]'(by omega) = P[i]'(by omega) ∧ (P ++ (m :: qs).tail)[k + 1]'hk = P[i + 1]'hi) ∨
        (∃ (i : ℕ) (hi : i + 1 < (m :: qs).length),
          (P ++ (m :: qs).tail)[k]'(by omega) = (m :: qs)[i]'(by omega) ∧ (P ++ (m :: qs).tail)[k + 1]'hk = (m :: qs)[i + 1]'hi) := by
      intro k hk
      simp only [List.tail_cons, List.length_append] at hk
      by_cases h1 : k + 1 < P.length
      · left; refine ⟨k, h1, ?_, ?_⟩
        · rw [List.getElem_append_left (by omega)]
        · rw [List.getElem_append_left h1]
      · by_cases h2 : k + 1 = P.length
        · right
          have hkP : k = P.length - 1 := by omega
          refine ⟨0, by simp; omega, ?_, ?_⟩
          · rw [List.getElem_append_left (by omega)]
            simp only [List.getElem_cons_zero]
            rw [← hPlast]; congr 1
          · rw [List.getElem_append_right (by omega)]
            have h0 : k + 1 - P.length = 0 := by omega
            simp only [List.tail_cons, h0, List.getElem_cons_succ]
        · right
          refine ⟨k - P.length + 1, by simp; omega, ?_, ?_⟩
          · rw [List.getElem_append_right (by omega)]
            simp only [List.tail_cons, List.getElem_cons_succ]
          · rw [List.getElem_append_right (by omega)]
            have hidx : k + 1 - P.length = (k - P.length) + 1 := by omega
            simp only [List.tail_cons, hidx, List.getElem_cons_succ]
    refine ⟨⟨List.append_ne_nil_of_left_ne_nil hneP _,
      List.nodup_append.mpr ⟨hP.2.1, hnd_qs, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩, fun k hk => ?_⟩,
      by simp [List.head?_append_of_ne_nil _ hneP], ?_, fun x => ?_, hstep⟩
    · rcases hstep k hk with ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩
      · rw [h1, h2]; exact hP.2.2 i hi
      · rw [h1, h2]; exact hQ.2.2 i hi
    · cases qs with
      | nil => simp [hPt]
      | cons b bs => simp [List.getLast?_append_of_ne_nil P (List.cons_ne_nil b bs)]
    · simp only [List.tail_cons, List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hmP
        · exact Or.inr h

public lemma cycle_adj_rot_nf {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (hL2 : 2 ≤ C.verts.length) (rot k : ℕ) :
    G.adj.Adj ((C.verts.rotate rot)[k % C.verts.length]'(by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)))
      ((C.verts.rotate rot)[(k + 1) % C.verts.length]'(by rw [List.length_rotate]; exact Nat.mod_lt _ (by omega))) := by
  rw [List.getElem_rotate, List.getElem_rotate]
  have hlen : C.verts.length = C.edges.length := hC.2.1.symm
  let idx := (k % C.verts.length + rot) % C.verts.length
  have hidx_lt : idx < C.edges.length := by rw [← hlen]; exact Nat.mod_lt _ (by omega)
  obtain ⟨hlt, hjo⟩ := hC.2.2.2.2.2 ⟨idx, hidx_lt⟩
  have h1 : C.verts.getD idx 0 = C.verts[idx]'(Nat.mod_lt _ (by omega)) := List.getD_eq_getElem _ _ _
  have h2 : C.verts.getD ((idx + 1) % C.verts.length) 0 =
      C.verts[(idx + 1) % C.verts.length]'(Nat.mod_lt _ (by omega)) := List.getD_eq_getElem _ _ _
  have hnext : (idx + 1) % C.verts.length = ((k + 1) % C.verts.length + rot) % C.verts.length := by
    dsimp only [idx]
    calc ((k % C.verts.length + rot) % C.verts.length + 1) % C.verts.length
        = (k % C.verts.length + rot + 1) % C.verts.length := Nat.mod_add_mod _ _ _
      _ = (k % C.verts.length + (rot + 1)) % C.verts.length := by rw [Nat.add_assoc]
      _ = (k + (rot + 1)) % C.verts.length := Nat.mod_add_mod _ _ _
      _ = (k + 1 + rot) % C.verts.length := by congr 1; omega
      _ = ((k + 1) % C.verts.length + rot) % C.verts.length := (Nat.mod_add_mod _ _ _).symm
  have hne : C.verts[idx]'(Nat.mod_lt _ (by omega)) ≠
      C.verts[(idx + 1) % C.verts.length]'(Nat.mod_lt _ (by omega)) := by
    intro heq
    have hidx_eq := (hC.2.2.1.getElem_inj_iff).mp heq
    have hidx_b : idx < C.verts.length := Nat.mod_lt _ (by omega)
    by_cases hlast : idx + 1 < C.verts.length
    · rw [Nat.mod_eq_of_lt hlast] at hidx_eq; omega
    · have : idx + 1 = C.verts.length := by omega
      rw [this, Nat.mod_self] at hidx_eq; omega
  rw [h1, h2] at hjo
  refine ⟨by simpa only [hnext] using hne, G.edge ⟨C.edges[idx]'hidx_lt, hlt⟩, List.getElem_mem hlt, ?_⟩
  change Joins (G.edge ⟨C.edges[idx]'hidx_lt, hlt⟩) (C.verts[idx]'(Nat.mod_lt _ (by omega))) _
  simpa only [hnext, Fin.getElem_fin] using hjo

public lemma cycle_arc_simplePath {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    (hL2 : 2 ≤ C.verts.length) (rot lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < C.verts.length) :
    let ov := C.verts.rotate rot
    let arc : List ℕ := List.ofFn fun d : Fin (hi - lo + 1) => ov[lo + d.1]'(by rw [List.length_rotate]; omega)
    IsSimplePath G.adj arc ∧
    arc.head? = some (ov[lo]'(by rw [List.length_rotate]; omega)) ∧
    arc.getLast? = some (ov[hi]'(by rw [List.length_rotate]; omega)) ∧
    ∀ x, x ∈ arc ↔ ∃ t, lo ≤ t ∧ t ≤ hi ∧ ∃ ht : t < ov.length, ov[t]'ht = x := by
  intro ov arc
  have hov_nd : ov.Nodup := List.nodup_rotate.mpr hC.2.2.1
  have harc_ne : arc ≠ [] := List.ne_nil_of_length_pos (by simp [arc])
  refine ⟨⟨harc_ne, ?_, ?_⟩, ?_, ?_, fun x => ?_⟩
  · rw [List.nodup_ofFn]
    intro a b hab
    have := (hov_nd.getElem_inj_iff).mp hab
    exact Fin.ext (by omega)
  · intro k hk
    simp only [arc, List.length_ofFn] at hk
    simp only [arc, List.getElem_ofFn]
    have hstep := cycle_adj_rot_nf hC hL2 rot (lo + k)
    have hm1 : (lo + k) % C.verts.length = lo + k := Nat.mod_eq_of_lt (by omega)
    have hm2 : (lo + k + 1) % C.verts.length = lo + (k + 1) := by
      rw [show lo + k + 1 = lo + (k + 1) by omega]; exact Nat.mod_eq_of_lt (by omega)
    simpa only [hm1, hm2] using hstep
  · rw [List.head?_eq_some_head harc_ne, List.head_eq_getElem_zero]
    simp [arc]
  · rw [List.getLast?_eq_getLast_of_ne_nil harc_ne, List.getLast_eq_getElem]
    simp only [arc, List.length_ofFn, List.getElem_ofFn]
    congr 2; omega
  · simp only [arc, List.mem_ofFn]
    constructor
    · rintro ⟨⟨d, hd⟩, rfl⟩
      exact ⟨lo + d, by omega, by omega, by rw [List.length_rotate]; omega, rfl⟩
    · rintro ⟨t, h1, h2, _, rfl⟩
      exact ⟨⟨t - lo, by omega⟩, by congr 1; dsimp only; omega⟩

/-- One-step bare-chain detour replacement on a pair of vertex-disjoint simple paths `(A₀, A₁)`.
If every transition in or out of `Bad` along `A₀` or `A₁` goes through `{uEnd, vEnd}` (`uEnd ≠ vEnd`,
neither in `Bad`), and neither path starts or ends in `Bad`, then at most one of `A₀, A₁` enters
`Bad` and does so in a single contiguous run between `uEnd` and `vEnd`; replacing that run with
`Det` (or `Det.reverse`) produces two vertex-disjoint simple paths with the exact same endpoints
that avoid `Bad \ pathInner Det` and keep all steps outside `Det` unchanged. -/
public lemma reroute_one_bad_arc {G : SimpleGraph ℕ}
    {A₀ A₁ Det : List ℕ} {Bad : Set ℕ} {uEnd vEnd : ℕ}
    (hA0 : IsSimplePath G A₀) (hA1 : IsSimplePath G A₁)
    (hdisj : ∀ x ∈ A₀, x ∉ A₁)
    (hDet : IsSimplePath G Det)
    (hDet_h : Det.head? = some uEnd) (hDet_t : Det.getLast? = some vEnd)
    (_huv : uEnd ≠ vEnd) (_hu_nb : uEnd ∉ Bad) (_hv_nb : vEnd ∉ Bad)
    (hA0_ends : (∀ x, A₀.head? = some x → x ∉ Bad) ∧ (∀ x, A₀.getLast? = some x → x ∉ Bad))
    (hA1_ends : (∀ x, A₁.head? = some x → x ∉ Bad) ∧ (∀ x, A₁.getLast? = some x → x ∉ Bad))
    (hA0_iso : ∀ k (hk : k + 1 < A₀.length),
      (A₀[k]'(by omega) ∈ Bad → A₀[k + 1]'hk ∉ Bad → A₀[k + 1]'hk = uEnd ∨ A₀[k + 1]'hk = vEnd) ∧
      (A₀[k]'(by omega) ∉ Bad → A₀[k + 1]'hk ∈ Bad → A₀[k]'(by omega) = uEnd ∨ A₀[k]'(by omega) = vEnd))
    (hA1_iso : ∀ k (hk : k + 1 < A₁.length),
      (A₁[k]'(by omega) ∈ Bad → A₁[k + 1]'hk ∉ Bad → A₁[k + 1]'hk = uEnd ∨ A₁[k + 1]'hk = vEnd) ∧
      (A₁[k]'(by omega) ∉ Bad → A₁[k + 1]'hk ∈ Bad → A₁[k]'(by omega) = uEnd ∨ A₁[k]'(by omega) = vEnd))
    (hDet_in_disj : ∀ x ∈ pathInner Det, (x ∈ A₀ → x ∈ Bad) ∧ (x ∈ A₁ → x ∈ Bad)) :
    ∃ A₀' A₁' : List ℕ,
      IsSimplePath G A₀' ∧ IsSimplePath G A₁' ∧
      (∀ x ∈ A₀', x ∉ A₁') ∧
      A₀'.head? = A₀.head? ∧ A₀'.getLast? = A₀.getLast? ∧
      A₁'.head? = A₁.head? ∧ A₁'.getLast? = A₁.getLast? ∧
      (∀ x ∈ A₀', (x ∈ A₀ ∧ x ∉ Bad) ∨ x ∈ Det) ∧
      (∀ x ∈ A₁', (x ∈ A₁ ∧ x ∉ Bad) ∨ x ∈ Det) ∧
      (∀ k (hk : k + 1 < A₀'.length),
        (A₀'[k]'(by omega) ∈ Det ∧ A₀'[k + 1]'hk ∈ Det) ∨
        ∃ (i : ℕ) (hi : i + 1 < A₀.length), A₀'[k]'(by omega) = A₀[i]'(by omega) ∧ A₀'[k + 1]'hk = A₀[i + 1]'hi) ∧
      (∀ k (hk : k + 1 < A₁'.length),
        (A₁'[k]'(by omega) ∈ Det ∧ A₁'[k + 1]'hk ∈ Det) ∨
        ∃ (i : ℕ) (hi : i + 1 < A₁.length), A₁'[k]'(by omega) = A₁[i]'(by omega) ∧ A₁'[k + 1]'hk = A₁[i + 1]'hi) := by
  classical
  -- Helper: if a simple path `P` enters `Bad` (with endpoints outside `Bad` and boundary `{uEnd, vEnd}`),
  -- then BOTH `uEnd` and `vEnd` lie in `P`, and `P` can be replaced cleanly by `P'`.
  have hone : ∀ (P : List ℕ), IsSimplePath G P →
      (∀ x, P.head? = some x → x ∉ Bad) → (∀ x, P.getLast? = some x → x ∉ Bad) →
      (∀ k (hk : k + 1 < P.length),
        (P[k]'(by omega) ∈ Bad → P[k + 1]'hk ∉ Bad → P[k + 1]'hk = uEnd ∨ P[k + 1]'hk = vEnd) ∧
        (P[k]'(by omega) ∉ Bad → P[k + 1]'hk ∈ Bad → P[k]'(by omega) = uEnd ∨ P[k]'(by omega) = vEnd)) →
      (∀ x ∈ pathInner Det, x ∈ P → x ∈ Bad) →
      (∃ x ∈ P, x ∈ Bad) →
      uEnd ∈ P ∧ vEnd ∈ P ∧
      ∃ P' : List ℕ, IsSimplePath G P' ∧ P'.head? = P.head? ∧ P'.getLast? = P.getLast? ∧
        (∀ x ∈ P', (x ∈ P ∧ x ∉ Bad) ∨ x ∈ Det) ∧
        (∀ k (hk : k + 1 < P'.length),
          (P'[k]'(by omega) ∈ Det ∧ P'[k + 1]'hk ∈ Det) ∨
          ∃ (i : ℕ) (hi : i + 1 < P.length), P'[k]'(by omega) = P[i]'(by omega) ∧ P'[k + 1]'hk = P[i + 1]'hi) := by
    intro P hP hPh hPt hPiso hDetP hhit
    have hP0_nb : P[0]'(List.length_pos_of_ne_nil hP.1) ∉ Bad :=
      hPh _ (by rw [List.head?_eq_some_head hP.1, List.head_eq_getElem_zero])
    have hPl_nb : P[P.length - 1]'(by have := List.length_pos_of_ne_nil hP.1; omega) ∉ Bad :=
      hPt _ (by rw [List.getLast?_eq_getLast_of_ne_nil hP.1, List.getLast_eq_getElem])
    have hex_k : ∃ k : ℕ, ∃ hk : k < P.length, P[k]'hk ∈ Bad := by
      rcases hhit with ⟨x, hxP, hxB⟩
      rcases List.mem_iff_getElem.mp hxP with ⟨k, hk, rfl⟩
      exact ⟨k, hk, hxB⟩
    let k1 := Nat.find hex_k
    obtain ⟨hk1_lt, hk1_bad⟩ := Nat.find_spec hex_k
    have hk1_pos : 0 < k1 := Nat.pos_of_ne_zero fun h0 => hP0_nb (by
      have heq : P[k1]'hk1_lt = P[0]'(List.length_pos_of_ne_nil hP.1) := by congr 1
      exact heq ▸ hk1_bad)
    have hk1_prev_nb : P[k1 - 1]'(by omega) ∉ Bad := by
      have hmin := Nat.find_min hex_k (show k1 - 1 < k1 by omega)
      push Not at hmin; exact hmin (by omega)
    have hpre_nb : ∀ t (ht : t < k1), P[t]'(by omega) ∉ Bad := by
      intro t ht; have hmin := Nat.find_min hex_k ht; push Not at hmin; exact hmin (by omega)
    have hport1 : P[k1 - 1]'(by omega) = uEnd ∨ P[k1 - 1]'(by omega) = vEnd := by
      have hstep := (hPiso (k1 - 1) (by omega)).2 hk1_prev_nb
      have hidx : k1 - 1 + 1 = k1 := by omega
      exact hstep (by simpa only [hidx] using hk1_bad)
    -- First index `k2 > k1` outside `Bad`!
    have hex_k2 : ∃ k : ℕ, k1 < k ∧ ∃ hk : k < P.length, P[k]'hk ∉ Bad :=
      ⟨P.length - 1, by
        by_contra hge
        have heq : k1 = P.length - 1 := by omega
        exact hPl_nb (by
          have : P[k1]'hk1_lt = P[P.length - 1]'(by omega) := by congr 1
          exact this ▸ hk1_bad),
       by omega, hPl_nb⟩
    let k2 := Nat.find hex_k2
    obtain ⟨hk12, hk2_lt, hk2_nb⟩ := Nat.find_spec hex_k2
    have hk2_prev_bad : P[k2 - 1]'(by omega) ∈ Bad := by
      by_cases he : k2 - 1 = k1
      · have : P[k2 - 1]'(by omega) = P[k1]'hk1_lt := by congr 1
        exact this ▸ hk1_bad
      · by_contra hnb
        exact Nat.find_min hex_k2 (show k2 - 1 < k2 by omega) ⟨by omega, by omega, hnb⟩
    have hport2 : P[k2]'hk2_lt = uEnd ∨ P[k2]'hk2_lt = vEnd := by
      have hstep := (hPiso (k2 - 1) (by omega)).1 hk2_prev_bad
      have hidx : k2 - 1 + 1 = k2 := by omega
      have := hstep (by simpa only [hidx] using hk2_nb)
      simpa only [hidx] using this
    have hp12_ne : P[k1 - 1]'(by omega) ≠ P[k2]'hk2_lt := fun h => by
      have := (hP.2.1.getElem_inj_iff).mp h; omega
    have hu_in_P : uEnd ∈ P := by
      rcases hport1 with h1 | h1 <;> rcases hport2 with h2 | h2
      · exact (hp12_ne (h1.trans h2.symm)).elim
      · exact h1 ▸ List.getElem_mem _
      · exact h2 ▸ List.getElem_mem _
      · exact (hp12_ne (h1.trans h2.symm)).elim
    have hv_in_P : vEnd ∈ P := by
      rcases hport1 with h1 | h1 <;> rcases hport2 with h2 | h2
      · exact (hp12_ne (h1.trans h2.symm)).elim
      · exact h2 ▸ List.getElem_mem _
      · exact h1 ▸ List.getElem_mem _
      · exact (hp12_ne (h1.trans h2.symm)).elim
    -- No index `t ≥ k2` can be in `Bad` (otherwise entry before it would be a 3rd occurrence in `{uEnd, vEnd}`)!
    have hsuf_nb : ∀ t (ht : t < P.length), k2 ≤ t → P[t]'ht ∉ Bad := by
      intro t ht hge htB
      have hex_t : ∃ m : ℕ, k2 ≤ m ∧ ∃ hm : m < P.length, P[m]'hm ∈ Bad := ⟨t, hge, ht, htB⟩
      let m := Nat.find hex_t
      obtain ⟨hm_ge, hm_lt, hm_bad⟩ := Nat.find_spec hex_t
      have hm_gt : k2 < m := lt_of_le_of_ne hm_ge fun heq => hk2_nb (by
        have : P[k2]'hk2_lt = P[m]'hm_lt := by congr 1
        exact this ▸ hm_bad)
      have hm_prev_nb : P[m - 1]'(by omega) ∉ Bad := by
        by_contra hb
        exact Nat.find_min hex_t (show m - 1 < m by omega) ⟨by omega, by omega, hb⟩
      have hport3 : P[m - 1]'(by omega) = uEnd ∨ P[m - 1]'(by omega) = vEnd := by
        have hstep := (hPiso (m - 1) (by omega)).2 hm_prev_nb
        have hidx : m - 1 + 1 = m := by omega
        exact hstep (by simpa only [hidx] using hm_bad)
      have hne1 : P[m - 1]'(by omega) ≠ P[k1 - 1]'(by omega) := fun h => by
        have := (hP.2.1.getElem_inj_iff).mp h; omega
      rcases hport1 with h1 | h1 <;> rcases hport2 with h2 | h2 <;> rcases hport3 with h3 | h3
      · exact hp12_ne (h1.trans h2.symm)
      · exact hp12_ne (h1.trans h2.symm)
      · exact hne1 (h3.trans h1.symm)
      · have heq : m - 1 = k2 := (hP.2.1.getElem_inj_iff).mp (h3.trans h2.symm)
        have hidx : k2 + 1 = m := by omega
        have hstep := (hPiso k2 (by omega)).2 hk2_nb (by simpa only [hidx] using hm_bad)
        have hex_m2 : ∃ m2 : ℕ, m < m2 ∧ ∃ hm2 : m2 < P.length, P[m2]'hm2 ∉ Bad :=
          ⟨P.length - 1, by
            by_contra hge2
            have hm_end : m = P.length - 1 := by omega
            have hpeq : P[m]'hm_lt = P[P.length - 1]'(by omega) := by congr 1
            exact hPl_nb (hpeq ▸ hm_bad),
           by omega, hPl_nb⟩
        let m2 := Nat.find hex_m2
        obtain ⟨hm_m2, hm2_lt, hm2_nb⟩ := Nat.find_spec hex_m2
        have hm2_prev : P[m2 - 1]'(by omega) ∈ Bad := by
          by_cases he : m2 - 1 = m
          · have hpeq : P[m2 - 1]'(by omega) = P[m]'hm_lt := by congr 1
            exact hpeq ▸ hm_bad
          · by_contra hnb; exact Nat.find_min hex_m2 (show m2 - 1 < m2 by omega) ⟨by omega, by omega, hnb⟩
        have hport4 : P[m2]'hm2_lt = uEnd ∨ P[m2]'hm2_lt = vEnd := by
          have hstep2 := (hPiso (m2 - 1) (by omega)).1 hm2_prev
          have hidx2 : m2 - 1 + 1 = m2 := by omega
          simpa only [hidx2] using hstep2 (by simpa only [hidx2] using hm2_nb)
        rcases hport4 with h4 | h4
        · have := (hP.2.1.getElem_inj_iff).mp (h4.trans h1.symm); omega
        · have := (hP.2.1.getElem_inj_iff).mp (h4.trans h2.symm); omega
      · have heq : m - 1 = k2 := (hP.2.1.getElem_inj_iff).mp (h3.trans h2.symm)
        have hex_m2 : ∃ m2 : ℕ, m < m2 ∧ ∃ hm2 : m2 < P.length, P[m2]'hm2 ∉ Bad :=
          ⟨P.length - 1, by
            by_contra hge2
            have hm_end : m = P.length - 1 := by omega
            have hpeq : P[m]'hm_lt = P[P.length - 1]'(by omega) := by congr 1
            exact hPl_nb (hpeq ▸ hm_bad),
           by omega, hPl_nb⟩
        let m2 := Nat.find hex_m2
        obtain ⟨hm_m2, hm2_lt, hm2_nb⟩ := Nat.find_spec hex_m2
        have hm2_prev : P[m2 - 1]'(by omega) ∈ Bad := by
          by_cases he : m2 - 1 = m
          · have hpeq : P[m2 - 1]'(by omega) = P[m]'hm_lt := by congr 1
            exact hpeq ▸ hm_bad
          · by_contra hnb; exact Nat.find_min hex_m2 (show m2 - 1 < m2 by omega) ⟨by omega, by omega, hnb⟩
        have hport4 : P[m2]'hm2_lt = uEnd ∨ P[m2]'hm2_lt = vEnd := by
          have hstep2 := (hPiso (m2 - 1) (by omega)).1 hm2_prev
          have hidx2 : m2 - 1 + 1 = m2 := by omega
          simpa only [hidx2] using hstep2 (by simpa only [hidx2] using hm2_nb)
        rcases hport4 with h4 | h4
        · have := (hP.2.1.getElem_inj_iff).mp (h4.trans h2.symm); omega
        · have := (hP.2.1.getElem_inj_iff).mp (h4.trans h1.symm); omega
      · exact hne1 (h3.trans h1.symm)
      · exact hp12_ne (h1.trans h2.symm)
      · exact hp12_ne (h1.trans h2.symm)
    -- Build prefix `Pre = P[0 .. k1 - 1]`, middle `Mid = Det` or `Det.reverse`, suffix `Suf = P[k2 .. end]`!
    let Pre : List ℕ := List.ofFn fun d : Fin k1 => P[d.1]'(by have := d.2; omega)
    let Suf : List ℕ := List.ofFn fun d : Fin (P.length - k2) => P[k2 + d.1]'(by have := d.2; omega)
    let Mid : List ℕ := if P[k1 - 1]'(by omega) = uEnd then Det else Det.reverse
    have hPre_p : IsSimplePath G Pre := by
      refine ⟨List.ne_nil_of_length_pos (by simp [Pre]; omega), ?_, fun i hi => ?_⟩
      · rw [List.nodup_ofFn]; intro a b hab; exact Fin.ext ((hP.2.1.getElem_inj_iff).mp hab)
      · simp only [Pre, List.length_ofFn] at hi; simp only [Pre, List.getElem_ofFn]; exact hP.2.2 i (by omega)
    have hPre_h : Pre.head? = P.head? := by
      rw [List.head?_eq_some_head hPre_p.1, List.head_eq_getElem_zero,
          List.head?_eq_some_head hP.1, List.head_eq_getElem_zero]
      simp [Pre]
    have hPre_t : Pre.getLast? = some (P[k1 - 1]'(by omega)) := by
      rw [List.getLast?_eq_getLast_of_ne_nil hPre_p.1, List.getLast_eq_getElem]
      simp only [Pre, List.length_ofFn, List.getElem_ofFn]
    have hSuf_p : IsSimplePath G Suf := by
      refine ⟨List.ne_nil_of_length_pos (by simp [Suf]; omega), ?_, fun i hi => ?_⟩
      · rw [List.nodup_ofFn]; intro a b hab; have := (hP.2.1.getElem_inj_iff).mp hab; exact Fin.ext (by omega)
      · simp only [Suf, List.length_ofFn] at hi; simp only [Suf, List.getElem_ofFn]
        have hstep := hP.2.2 (k2 + i) (by omega)
        have hidx : k2 + (i + 1) = k2 + i + 1 := by omega
        simpa only [hidx] using hstep
    have hSuf_h : Suf.head? = some (P[k2]'hk2_lt) := by
      rw [List.head?_eq_some_head hSuf_p.1, List.head_eq_getElem_zero]; simp [Suf]
    have hSuf_t : Suf.getLast? = P.getLast? := by
      rw [List.getLast?_eq_getLast_of_ne_nil hSuf_p.1, List.getLast_eq_getElem,
          List.getLast?_eq_getLast_of_ne_nil hP.1, List.getLast_eq_getElem]
      simp only [Suf, List.length_ofFn, List.getElem_ofFn]; congr 2; omega
    have hMid_p : IsSimplePath G Mid := by
      dsimp only [Mid]; split_ifs; exact hDet; exact isSimplePath_reverse_nf hDet
    have hMid_h : Mid.head? = some (P[k1 - 1]'(by omega)) := by
      dsimp only [Mid]; split_ifs with h
      · rw [hDet_h, h]
      · rw [List.head?_reverse, hDet_t]
        rcases hport1 with h1 | h1
        · exact (h h1).elim
        · rw [h1]
    have hMid_t : Mid.getLast? = some (P[k2]'hk2_lt) := by
      dsimp only [Mid]; split_ifs with h
      · rw [hDet_t]
        rcases hport2 with h2 | h2
        · exact (hp12_ne (h.trans h2.symm)).elim
        · rw [h2]
      · rw [List.getLast?_reverse, hDet_h]
        rcases hport1 with h1 | h1
        · exact (h h1).elim
        · rcases hport2 with h2 | h2
          · rw [h2]
          · exact (hp12_ne (h1.trans h2.symm)).elim
    have hMid_mem : ∀ x, x ∈ Mid ↔ x ∈ Det := fun x => by
      dsimp only [Mid]
      split_ifs
      · exact Iff.rfl
      · exact List.mem_reverse
    have hPre_nb_all : ∀ x ∈ Pre, x ∈ P ∧ x ∉ Bad := fun x hx => by
      simp only [Pre, List.mem_ofFn] at hx; rcases hx with ⟨⟨d, hd⟩, rfl⟩
      exact ⟨List.getElem_mem _, hpre_nb d hd⟩
    have hSuf_nb_all : ∀ x ∈ Suf, x ∈ P ∧ x ∉ Bad := fun x hx => by
      simp only [Suf, List.mem_ofFn] at hx; rcases hx with ⟨⟨d, hd⟩, rfl⟩
      exact ⟨List.getElem_mem _, hsuf_nb (k2 + d) (by omega) (by omega)⟩
    have hPre_Suf_disj : ∀ x ∈ Pre, x ∉ Suf := fun x hx1 hx2 => by
      simp only [Pre, Suf, List.mem_ofFn] at hx1 hx2
      rcases hx1 with ⟨⟨d1, hd1⟩, rfl⟩; rcases hx2 with ⟨⟨d2, hd2⟩, heq⟩
      have := (hP.2.1.getElem_inj_iff).mp heq; omega
    have hDet_Pre : ∀ x ∈ Pre, x ∈ Mid → x = P[k1 - 1]'(by omega) := fun x hxP hxM => by
      have hxD := (hMid_mem x).mp hxM
      have hnb := hPre_nb_all x hxP
      by_contra hne
      have hx_ne2 : x ≠ P[k2]'hk2_lt := fun h => hPre_Suf_disj x hxP (by
        simp only [Suf, List.mem_ofFn]; exact ⟨⟨0, by omega⟩, by simp [h]⟩)
      have hx_in : x ∈ pathInner Det := (mem_pathInner_iff_nf hDet.2.1 hDet_h hDet_t x).mpr ⟨hxD,
        by rcases hport1 with h1 | h1 <;> rcases hport2 with h2 | h2
           · exact (hp12_ne (h1.trans h2.symm)).elim
           · exact h1 ▸ hne
           · exact h2 ▸ hx_ne2
           · exact (hp12_ne (h1.trans h2.symm)).elim,
        by rcases hport1 with h1 | h1 <;> rcases hport2 with h2 | h2
           · exact (hp12_ne (h1.trans h2.symm)).elim
           · exact h2 ▸ hx_ne2
           · exact h1 ▸ hne
           · exact (hp12_ne (h1.trans h2.symm)).elim⟩
      exact hnb.2 (hDetP x hx_in hnb.1)
    obtain ⟨hPM_p, hPM_h, hPM_t, hPM_mem, hPM_step⟩ :=
      simplePath_splice_nf hPre_p hMid_p hPre_t hMid_h hDet_Pre
    have hPM_Suf : ∀ x ∈ Pre ++ Mid.tail, x ∈ Suf → x = P[k2]'hk2_lt := fun x hxPM hxS => by
      rcases (hPM_mem x).mp hxPM with hxP | hxM
      · exact (hPre_Suf_disj x hxP hxS).elim
      · have hxD := (hMid_mem x).mp hxM
        have hnb := hSuf_nb_all x hxS
        by_contra hne
        have hx_ne1 : x ≠ P[k1 - 1]'(by omega) := fun h => hPre_Suf_disj x (by
          simp only [Pre, List.mem_ofFn]; exact ⟨⟨k1 - 1, by omega⟩, by simp [h]⟩) hxS
        have hx_in : x ∈ pathInner Det := (mem_pathInner_iff_nf hDet.2.1 hDet_h hDet_t x).mpr ⟨hxD,
          by rcases hport1 with h1 | h1 <;> rcases hport2 with h2 | h2
             · exact (hp12_ne (h1.trans h2.symm)).elim
             · exact h1 ▸ hx_ne1
             · exact h2 ▸ hne
             · exact (hp12_ne (h1.trans h2.symm)).elim,
          by rcases hport1 with h1 | h1 <;> rcases hport2 with h2 | h2
             · exact (hp12_ne (h1.trans h2.symm)).elim
             · exact h2 ▸ hne
             · exact h1 ▸ hx_ne1
             · exact (hp12_ne (h1.trans h2.symm)).elim⟩
        exact hnb.2 (hDetP x hx_in hnb.1)
    obtain ⟨hAll_p, hAll_h, hAll_t, hAll_mem, hAll_step⟩ :=
      simplePath_splice_nf hPM_p hSuf_p (hPM_t.trans hMid_t) hSuf_h hPM_Suf
    refine ⟨hu_in_P, hv_in_P, (Pre ++ Mid.tail) ++ Suf.tail, hAll_p, hAll_h.trans (hPM_h.trans hPre_h),
      hAll_t.trans hSuf_t, fun x hx => ?_, fun k hk => ?_⟩
    · rcases (hAll_mem x).mp hx with hxPM | hxS
      · rcases (hPM_mem x).mp hxPM with hxP | hxM
        · exact Or.inl (hPre_nb_all x hxP)
        · exact Or.inr ((hMid_mem x).mp hxM)
      · exact Or.inl (hSuf_nb_all x hxS)
    · rcases hAll_step k hk with ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩
      · rcases hPM_step i hi with ⟨j, hj, h3, h4⟩ | ⟨j, hj, h3, h4⟩
        · right; simp only [Pre, List.length_ofFn] at hj; simp only [Pre, List.getElem_ofFn] at h3 h4
          exact ⟨j, by omega, h1.trans h3, h2.trans h4⟩
        · left; rw [h1, h2, h3, h4]
          exact ⟨(hMid_mem _).mp (List.getElem_mem _), (hMid_mem _).mp (List.getElem_mem _)⟩
      · right; simp only [Suf, List.length_ofFn] at hi; simp only [Suf, List.getElem_ofFn] at h1 h2
        refine ⟨k2 + i, by omega, h1, ?_⟩
        have hidx : k2 + (i + 1) = k2 + i + 1 := by omega
        simpa only [hidx] using h2
  -- Now split on whether `A₀` hits `Bad` or `A₁` hits `Bad` (at most one can, since both need `uEnd`!).
  by_cases h0 : ∃ x ∈ A₀, x ∈ Bad
  · obtain ⟨hu0, hv0, A₀', hA0'p, hA0'h, hA0't, hA0'm, hA0'st⟩ :=
      hone A₀ hA0 hA0_ends.1 hA0_ends.2 hA0_iso (fun x hx hx0 => (hDet_in_disj x hx).1 hx0) h0
    have h1_no : ∀ x ∈ A₁, x ∉ Bad := fun x hx1 hxB => by
      obtain ⟨hu1, _, _⟩ := hone A₁ hA1 hA1_ends.1 hA1_ends.2 hA1_iso
        (fun y hy hy1 => (hDet_in_disj y hy).2 hy1) ⟨x, hx1, hxB⟩
      exact hdisj uEnd hu0 hu1
    have hdisj' : ∀ x ∈ A₀', x ∉ A₁ := fun x hx0' hx1 => by
      rcases hA0'm x hx0' with ⟨hx0, _⟩ | hxD
      · exact hdisj x hx0 hx1
      · by_cases hxu : x = uEnd
        · exact hdisj uEnd hu0 (hxu ▸ hx1)
        · by_cases hxv : x = vEnd
          · exact hdisj vEnd hv0 (hxv ▸ hx1)
          · exact h1_no x hx1 ((hDet_in_disj x ((mem_pathInner_iff_nf hDet.2.1 hDet_h hDet_t x).mpr ⟨hxD, hxu, hxv⟩)).2 hx1)
    exact ⟨A₀', A₁, hA0'p, hA1, hdisj', hA0'h, hA0't, rfl, rfl, hA0'm,
      fun x hx => Or.inl ⟨hx, h1_no x hx⟩, hA0'st, fun k hk => Or.inr ⟨k, hk, rfl, rfl⟩⟩
  · push Not at h0
    by_cases h1 : ∃ x ∈ A₁, x ∈ Bad
    · obtain ⟨hu1, hv1, A₁', hA1'p, hA1'h, hA1't, hA1'm, hA1'st⟩ :=
        hone A₁ hA1 hA1_ends.1 hA1_ends.2 hA1_iso (fun x hx hx1 => (hDet_in_disj x hx).2 hx1) h1
      have hdisj' : ∀ x ∈ A₀, x ∉ A₁' := fun x hx0 hx1' => by
        rcases hA1'm x hx1' with ⟨hx1, _⟩ | hxD
        · exact hdisj x hx0 hx1
        · by_cases hxu : x = uEnd
          · exact hdisj uEnd (hxu ▸ hx0) hu1
          · by_cases hxv : x = vEnd
            · exact hdisj vEnd (hxv ▸ hx0) hv1
            · exact h0 x hx0 ((hDet_in_disj x ((mem_pathInner_iff_nf hDet.2.1 hDet_h hDet_t x).mpr ⟨hxD, hxu, hxv⟩)).1 hx0)
      exact ⟨A₀, A₁', hA0, hA1'p, hdisj', rfl, rfl, hA1'h, hA1't,
        fun x hx => Or.inl ⟨hx, h0 x hx⟩, hA1'm, fun k hk => Or.inr ⟨k, hk, rfl, rfl⟩, hA1'st⟩
    · push Not at h1
      exact ⟨A₀, A₁, hA0, hA1, hdisj, rfl, rfl, rfl, rfl,
        fun x hx => Or.inl ⟨hx, h0 x hx⟩, fun x hx => Or.inl ⟨hx, h1 x hx⟩,
        fun k hk => Or.inr ⟨k, hk, rfl, rfl⟩, fun k hk => Or.inr ⟨k, hk, rfl, rfl⟩⟩

/-! ## Step 1: Non-flatness of `Q` yields `¬ (restrictSociety S keep).HasOrdinaryRendition` -/

private lemma restrict_not_ordinary_of_nonFlat {S : Society} (hS : S.IsValid)
    {Z : Finset ℕ} {Q : Transaction} {XQ YQ : List ℕ}
    (hQ_planar : IsPlanarWithSegments (deleteVertsSociety S Z) Q XQ YQ)
    (hnotFlat : ¬ IsFlatTransaction (deleteVertsSociety S Z) Q XQ YQ)
    (keep : Fin S.graph.m → Bool)
    (hkeep_strip : ∀ (j : Fin S.graph.m) (idx : Fin (deleteVertsSociety S Z).graph.m),
      idx.1 ∈ (stripSubgraph (deleteVertsSociety S Z) Q XQ YQ).edges →
      S.graph.edge j = (deleteVertsSociety S Z).graph.edge idx → keep j = true) :
    ¬ (restrictSociety S keep).HasOrdinaryRendition := by
  classical
  let SZ := deleteVertsSociety S Z
  have hSZ_valid : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hcross : (stripSociety SZ Q XQ YQ).HasProperCross := by
    by_contra hno
    exact hnotFlat ((isFlatTransaction_iff_no_properCross hSZ_valid hQ_planar).mpr hno)
  rcases hcross with ⟨K₁, K₂, hK1, hK2, hK_disj, hK1_ne, hK2_ne, hK1f, hK1l, hK2f, hK2l, hK_cr⟩
  -- Helper: lift any proper path `K` of `stripSociety SZ Q XQ YQ` into `restrictSociety S keep`.
  have hliftK : ∀ {K : Path},
      (K.IsPathIn (stripSociety SZ Q XQ YQ).graph
        {v | v < (stripSociety SZ Q XQ YQ).graph.n} {j | j < (stripSociety SZ Q XQ YQ).graph.m} ∧
       ∀ v ∈ K.inner, v ∉ (stripSociety SZ Q XQ YQ).sites) →
      ∃ K' : Path,
        (K'.IsPathIn (restrictSociety S keep).graph
          {v | v < (restrictSociety S keep).graph.n} {j | j < (restrictSociety S keep).graph.m} ∧
         ∀ v ∈ K'.inner, v ∉ (restrictSociety S keep).sites) ∧
        K'.verts = K.verts ∧ K'.first = K.first ∧ K'.last = K.last := by
    intro K ⟨hKp, hKin⟩
    have hstep : ∀ i : Fin K.edges.length,
        ∃ (idx : Fin SZ.graph.m) (j : Fin S.graph.m),
          idx.1 ∈ (stripSubgraph SZ Q XQ YQ).edges ∧
          S.graph.edge j = SZ.graph.edge idx ∧
          SZ.graph.edge idx = (stripSociety SZ Q XQ YQ).graph.edge ⟨K.edges[i], (hKp.2.2.2.2 i).1⟩ := by
      intro i
      have he_mem : (stripSociety SZ Q XQ YQ).graph.edge ⟨K.edges[i], (hKp.2.2.2.2 i).1⟩ ∈
          (stripSociety SZ Q XQ YQ).graph.edges := List.getElem_mem _
      simp only [stripSociety, List.mem_filterMap, List.mem_finRange, true_and] at he_mem
      rcases he_mem with ⟨idx, hidx⟩
      split_ifs at hidx with hdec
      have hidx_e : idx.1 ∈ (stripSubgraph SZ Q XQ YQ).edges := of_decide_eq_true hdec
      have heq1 : SZ.graph.edge idx = (stripSociety SZ Q XQ YQ).graph.edge ⟨K.edges[i], (hKp.2.2.2.2 i).1⟩ :=
        Option.some.inj hidx
      have he_S : SZ.graph.edge idx ∈ S.graph.edges := by
        have hm := List.getElem_mem idx.2
        simp only [SZ, deleteVertsSociety, deleteVertsGraph, List.mem_filter] at hm
        exact hm.1
      rcases List.mem_iff_getElem.mp he_S with ⟨j, hj, hgj⟩
      exact ⟨idx, ⟨j, hj⟩, hidx_e, hgj, heq1⟩
    have hkeep_i : ∀ i : Fin K.edges.length, keep (hstep i).choose_spec.choose = true := fun i =>
      hkeep_strip _ _ (hstep i).choose_spec.choose_spec.1 (hstep i).choose_spec.choose_spec.2.1
    let K_S : Path := ⟨K.verts, List.ofFn fun i : Fin K.edges.length => (hstep i).choose_spec.choose.1⟩
    have hK_S_p : K_S.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
      refine ⟨hKp.1, hKp.2.1, by simp [K_S, hKp.2.2.1], hKp.2.2.2.1, fun ⟨i, hi⟩ => ?_⟩
      have hi' : i < K.edges.length := by simpa [K_S] using hi
      have hget : K_S.edges[i]'hi = (hstep ⟨i, hi'⟩).choose_spec.choose.1 := by simp [K_S]
      have hlt := (hstep ⟨i, hi'⟩).choose_spec.choose.2
      refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
      have hge : S.graph.edge ⟨K_S.edges[i]'hi, hget ▸ hlt⟩ = S.graph.edge (hstep ⟨i, hi'⟩).choose_spec.choose := by
        congr 1; exact Fin.ext hget
      change Joins (S.graph.edge ⟨K_S.edges[i]'hi, hget ▸ hlt⟩) (K.verts.getD i 0) (K.verts.getD (i + 1) 0)
      rw [hge, (hstep ⟨i, hi'⟩).choose_spec.choose_spec.2.1, (hstep ⟨i, hi'⟩).choose_spec.choose_spec.2.2]
      exact (hKp.2.2.2.2 ⟨i, hi'⟩).2.2
    obtain ⟨K', hK'p, hK'v, hK'f, hK'l, hK'in, _, _⟩ := liftPath_restrict (keep := keep) hK_S_p fun ⟨i, hi⟩ => by
      have hi' : i < K.edges.length := by simpa [K_S] using hi
      have hget : K_S.edges[i]'hi = (hstep ⟨i, hi'⟩).choose_spec.choose.1 := by simp [K_S]
      have hfeq : (⟨K_S.edges[i]'hi, (hK_S_p.2.2.2.2 ⟨i, hi⟩).1⟩ : Fin S.graph.m) = (hstep ⟨i, hi'⟩).choose_spec.choose :=
        Fin.ext hget
      simp only [Fin.getElem_fin]; rw [hfeq]; exact hkeep_i ⟨i, hi'⟩
    have hK'_in : ∀ v ∈ K'.inner, v ∉ (restrictSociety S keep).sites := by
      intro v hv hvS
      rw [hK'in] at hv
      have hv_in_K : v ∈ K.verts := by
        unfold Path.inner at hv
        exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
      have hlen2 : 2 ≤ K.verts.length := by
        unfold Path.inner at hv
        have hpos_in : 0 < K.verts.tail.dropLast.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hv)
        rw [List.length_dropLast, List.length_tail] at hpos_in; omega
      have hv_strip : v ∈ (stripSubgraph SZ Q XQ YQ).verts := by
        rcases List.mem_iff_getElem.mp hv_in_K with ⟨k, hk, rfl⟩
        have hsub := stripSubgraph_isSubgraphOf hSZ_valid hQ_planar
        by_cases hk1 : k + 1 < K.verts.length
        · have he_lt : k < K.edges.length := by have := hKp.2.2.1; omega
          have hjo := (hKp.2.2.2.2 ⟨k, he_lt⟩).2.2
          rw [← (hstep ⟨k, he_lt⟩).choose_spec.choose_spec.2.2,
              List.getD_eq_getElem K.verts 0 (n := k) hk, List.getD_eq_getElem K.verts 0 (n := k + 1) hk1] at hjo
          obtain ⟨_, h1, h2⟩ := hsub.2 _ (hstep ⟨k, he_lt⟩).choose_spec.choose_spec.1
          rcases hjo with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact ha ▸ h1
          · exact hb ▸ h2
        · have hk_pos : 0 < k := by omega
          have he_lt : k - 1 < K.edges.length := by have := hKp.2.2.1; omega
          have hjo := (hKp.2.2.2.2 ⟨k - 1, he_lt⟩).2.2
          rw [← (hstep ⟨k - 1, he_lt⟩).choose_spec.choose_spec.2.2,
              List.getD_eq_getElem K.verts 0 (n := k - 1) (by omega),
              List.getD_eq_getElem K.verts 0 (n := k - 1 + 1) (by omega)] at hjo
          obtain ⟨_, h1, h2⟩ := hsub.2 _ (hstep ⟨k - 1, he_lt⟩).choose_spec.choose_spec.1
          have hidx : k - 1 + 1 = k := by omega
          simp only [hidx] at hjo
          rcases hjo with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact hb ▸ h2
          · exact ha ▸ h1
      have hv_XY : v ∈ XQ ∨ v ∈ YQ := stripSubgraph_sites_subset hQ_planar hv_strip hvS
      exact hKin v hv (List.mem_append.mpr hv_XY)
    exact ⟨K', ⟨hK'p, hK'_in⟩, hK'v, hK'f, hK'l⟩
  obtain ⟨K₁', hK1', hK1v, hK1f', hK1l'⟩ := hliftK hK1
  obtain ⟨K₂', hK2', hK2v, hK2f', hK2l'⟩ := hliftK hK2
  have hXY_sub_S : ∀ v ∈ XQ ++ YQ, v ∈ S.sites := fun v hv => by
    rcases List.mem_append.mp hv with h | h
    · exact isSegmentList_subset hQ_planar.2.2.1 _ h
    · exact isSegmentList_subset hQ_planar.2.2.2.1 _ h
  have hK_cr_S : Crosses S.sites K₁.first K₁.last K₂.first K₂.last := by
    rcases hQ_planar.2.2.2.2.2.1 with hcyc | hcyc
    · exact (Crosses.cyclicSublist_iff hS.2.1 hcyc hK1f hK1l hK2f hK2l).mp hK_cr
    · have hrev := (Crosses.cyclicSublist_iff (List.nodup_reverse.mpr hS.2.1) hcyc hK1f hK1l hK2f hK2l).mp hK_cr
      exact (Crosses.reverse_iff hS.2.1 (hXY_sub_S _ hK1f) (hXY_sub_S _ hK1l)
        (hXY_sub_S _ hK2f) (hXY_sub_S _ hK2l) hK1_ne).mp hrev
  have hproper : (restrictSociety S keep).HasProperCross :=
    ⟨K₁', K₂', hK1', hK2', fun v h1 h2 => hK_disj v (hK1v ▸ h1) (hK2v ▸ h2),
      by rw [hK1f', hK1l']; exact hK1_ne, by rw [hK2f', hK2l']; exact hK2_ne,
      hK1f' ▸ hXY_sub_S _ hK1f, hK1l' ▸ hXY_sub_S _ hK1l,
      hK2f' ▸ hXY_sub_S _ hK2f, hK2l' ▸ hXY_sub_S _ hK2l,
      by rw [hK1f', hK1l', hK2f', hK2l']; exact hK_cr_S⟩
  exact ((lemma_8_3_iff (restrictSociety_isValid hS keep)).mp · hproper)

/-! ## Step 2: Truncated radial paths to cycle `C 1` and `reroute_crosses_inner` -/

@[expose] public def truncX1 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (col : Fin w) : Path :=
  pathSlice (D.pO col) 0 (D.xHi col ⟨1, by omega⟩) (Nat.zero_le _)
    (by have := D.hxy_ord col ⟨1, by omega⟩; omega)

@[expose] public def truncY1 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (col : Fin w) : Path :=
  (pathSlice (D.pO col) (D.yLo col ⟨1, by omega⟩) ((D.pO col).verts.length - 1)
    (by have := D.hxy_ord col ⟨1, by omega⟩; omega)
    (by have := D.hxy_ord col ⟨1, by omega⟩; omega)).reverse

public lemma truncX1_props {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (col : Fin w) :
    let r1 : Fin s := ⟨1, by omega⟩
    let Q := truncX1 hs17 D col
    Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    Q.first = D.xs col ∧
    Q.last = (D.pO col).verts[D.xHi col r1]'(by have := D.hxy_ord col r1; omega) ∧
    (∀ v ∈ Q.inner, v ∉ S.sites) ∧
    (∀ v ∈ Q.verts, v ∈ (D.truncX col).verts) ∧
    (∀ m : Fin 16, IsOrthogonalToCycle Q (C ⟨m.1 + 1, by omega⟩)) := by
  intro r1 Q
  have hord1 := D.hxy_ord col r1
  have hord0 := D.hxy_ord col ⟨0, hs⟩
  have h10 := D.hxy_ring_ord col (show (⟨0, hs⟩ : Fin s) < r1 from Fin.mk_lt_mk.mpr (by omega))
  have hQp := pathSlice_isPathIn (D.hpO_path col).1 (Nat.zero_le _) (by omega : D.xHi col r1 < (D.pO col).verts.length)
  have hQf : Q.first = D.xs col := by
    rw [show Q = pathSlice _ _ _ _ _ from rfl, pathSlice_first, path_verts_zero_nf (D.hpO_path col).1.1, D.hpO_first]
  have hQl : Q.last = (D.pO col).verts[D.xHi col r1]'(by omega) := pathSlice_last _ _
  have hQin : ∀ v ∈ Q.inner, v ∉ S.sites := fun v hv => (D.hpO_path col).2 v (pathSlice_inner_subset _ _ hv)
  have hQsub : ∀ v ∈ Q.verts, v ∈ (D.truncX col).verts := fun v hv => by
    rw [D.htruncX_eq col]
    dsimp only [Q, truncX1] at hv
    rcases (pathSlice_verts_mem _ _ v).mp hv with ⟨k, hk1, hk2, hklt, rfl⟩
    exact (pathSlice_verts_mem _ _ _).mpr ⟨k, hk1, by dsimp only [r1] at h10 hord0; omega, hklt, rfl⟩
  refine ⟨hQp, hQf, hQl, hQin, hQsub, fun m => ?_⟩
  let rm : Fin s := ⟨m.1 + 1, by omega⟩
  obtain ⟨a₀, a₁, ha01, ha1lt, hVo, hEo⟩ := (D.htruncX_orth col).2 rm
  have hrm_le : D.xHi col rm ≤ D.xHi col r1 := by
    by_cases hm0 : m.1 = 0
    · have : rm = r1 := Fin.ext (by dsimp only [rm, r1]; omega); rw [this]
    · have := D.hxy_ring_ord col (show r1 < rm from Fin.mk_lt_mk.mpr (by omega))
      have := D.hxy_ord col rm; omega
  have hTlen : (D.truncX col).verts.length = D.xHi col ⟨0, hs⟩ + 1 := by rw [D.htruncX_eq col, pathSlice_length]; omega
  have hTget : ∀ j (hj : j < (D.truncX col).verts.length),
      (D.truncX col).verts[j]'hj = (D.pO col).verts[j]'(by omega) := by
    intro j hj
    have hj' : j < (pathSlice (D.pO col) 0 (D.xHi col ⟨0, hs⟩) (Nat.zero_le _) (by omega)).verts.length := by
      rw [← D.htruncX_eq col]; exact hj
    have hcong : ∀ {P₁ P₂ : Path} (h : P₁ = P₂) (i : ℕ) (h1 : i < P₁.verts.length) (h2 : i < P₂.verts.length),
        P₁.verts[i]'h1 = P₂.verts[i]'h2 := by rintro _ _ rfl _ _ _; rfl
    rw [hcong (D.htruncX_eq col) j hj hj', pathSlice_getElem]; simp
  have ha1_le : a₁ ≤ D.xHi col r1 := by
    have hmem : (D.truncX col).verts[a₁]'ha1lt ∈ (C rm).verts := (hVo ⟨a₁, ha1lt⟩).mpr ⟨ha01, le_rfl⟩
    rw [hTget a₁ ha1lt] at hmem
    rcases (D.hxy_mem_C col rm a₁ (by omega)).mp hmem with hX | hY
    · omega
    · have := D.hxy_ord col rm; omega
  have hQlen : Q.verts.length = D.xHi col r1 + 1 := by
    simp only [Q, truncX1, pathSlice_length]; dsimp only [r1]; omega
  refine ⟨a₀, a₁, ha01, by omega, ?_, ?_⟩
  · intro k
    have hk_lt : k.1 < (D.truncX col).verts.length := by have := k.2; omega
    have hgv : Q.verts[k] = (D.truncX col).verts[k.1]'hk_lt := by
      rw [Fin.getElem_fin, hTget k.1 hk_lt]; simp only [Q, truncX1, pathSlice_getElem, Nat.zero_add]
    rw [hgv]; exact hVo ⟨k.1, hk_lt⟩
  · intro k
    have hk_lt : k.1 < (D.truncX col).edges.length := by
      rw [D.htruncX_eq col]; simp only [pathSlice, List.length_ofFn]
      have hk2 : k.1 < D.xHi col r1 := by simpa [Q, truncX1, pathSlice] using k.2
      omega
    have hge : Q.edges[k] = (D.truncX col).edges[k.1]'hk_lt := by
      have hk' : k.1 < (pathSlice (D.pO col) 0 (D.xHi col ⟨0, hs⟩) (Nat.zero_le _) (by omega)).edges.length := by
        rw [← D.htruncX_eq col]; exact hk_lt
      have hcong : ∀ {P₁ P₂ : Path} (h : P₁ = P₂) (i : ℕ) (h1 : i < P₁.edges.length) (h2 : i < P₂.edges.length),
          P₁.edges[i]'h1 = P₂.edges[i]'h2 := by rintro _ _ rfl _ _ _; rfl
      rw [Fin.getElem_fin, hcong (D.htruncX_eq col) k.1 hk_lt hk']; simp [Q, truncX1, pathSlice]
    rw [hge]; exact hEo ⟨k.1, hk_lt⟩

public lemma truncY1_props {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (col : Fin w) :
    let r1 : Fin s := ⟨1, by omega⟩
    let Q := truncY1 hs17 D col
    Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    Q.first = D.ys col ∧
    Q.last = (D.pO col).verts[D.yLo col r1]'(by have := D.hxy_ord col r1; omega) ∧
    (∀ v ∈ Q.inner, v ∉ S.sites) ∧
    (∀ v ∈ Q.verts, v ∈ (D.truncY col).verts) ∧
    (∀ m : Fin 16, IsOrthogonalToCycle Q (C ⟨m.1 + 1, by omega⟩)) := by
  intro r1 Q
  have hord1 := D.hxy_ord col r1
  have hord0 := D.hxy_ord col ⟨0, hs⟩
  have h10 := D.hxy_ring_ord col (show (⟨0, hs⟩ : Fin s) < r1 from Fin.mk_lt_mk.mpr (by omega))
  let S1 := pathSlice (D.pO col) (D.yLo col r1) ((D.pO col).verts.length - 1) (by omega) (by omega)
  have hS1p := pathSlice_isPathIn (D.hpO_path col).1 (by omega : D.yLo col r1 ≤ (D.pO col).verts.length - 1) (by omega)
  have hQp : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
    refine ⟨by simpa [Q, truncY1, Path.reverse] using hS1p.1,
      List.nodup_reverse.mpr hS1p.2.1, by simp only [Q, truncY1, Path.reverse, List.length_reverse]; exact hS1p.2.2.1,
      fun v hv => hS1p.2.2.2.1 v (List.mem_reverse.mp hv), fun ⟨i, hi⟩ => ?_⟩
    have hi' : i < S1.edges.length := by simpa [Q, truncY1, Path.reverse] using hi
    have hidx : S1.edges.length - 1 - i < S1.edges.length := by omega
    obtain ⟨hm, heE, hjo⟩ := hS1p.2.2.2.2 ⟨S1.edges.length - 1 - i, hidx⟩
    have hget : Q.edges[i]'hi = S1.edges[S1.edges.length - 1 - i]'hidx := List.getElem_reverse hi
    refine ⟨hget ▸ hm, hget ▸ heE, ?_⟩
    have hge : S.graph.edge ⟨Q.edges[i]'hi, hget ▸ hm⟩ = S.graph.edge ⟨S1.edges[S1.edges.length - 1 - i]'hidx, hm⟩ := by
      congr 1; exact Fin.ext hget
    change Joins (S.graph.edge ⟨Q.edges[i]'hi, hget ▸ hm⟩) (S1.verts.reverse.getD i 0) (S1.verts.reverse.getD (i + 1) 0)
    have hlen : S1.edges.length + 1 = S1.verts.length := hS1p.2.2.1
    rw [hge, List.getD_eq_getElem _ 0 (n := i) (by rw [List.length_reverse]; omega),
        List.getD_eq_getElem _ 0 (n := i + 1) (by rw [List.length_reverse]; omega),
        List.getElem_reverse, List.getElem_reverse]
    have hjo' : Joins (S.graph.edge ⟨S1.edges[S1.edges.length - 1 - i]'hidx, hm⟩)
        (S1.verts.getD (S1.edges.length - 1 - i) 0) (S1.verts.getD (S1.edges.length - 1 - i + 1) 0) := hjo
    rw [List.getD_eq_getElem S1.verts 0 (n := S1.edges.length - 1 - i) (by omega),
        List.getD_eq_getElem S1.verts 0 (n := S1.edges.length - 1 - i + 1) (by omega)] at hjo'
    have ha : S1.verts.length - 1 - i = S1.edges.length - 1 - i + 1 := by omega
    have hb : S1.verts.length - 1 - (i + 1) = S1.edges.length - 1 - i := by omega
    unfold Joins; simpa only [ha, hb] using hjo'.symm
  have hQlen : Q.verts.length = (D.pO col).verts.length - D.yLo col r1 := by
    have h1 := pathSlice_length (P := D.pO col) (lo := D.yLo col r1) (hi := (D.pO col).verts.length - 1) (by omega) (by omega)
    change S1.verts.reverse.length = _; rw [List.length_reverse]; dsimp only [S1]; rw [h1]; omega
  have hQget : ∀ k (hk : k < Q.verts.length),
      Q.verts[k]'hk = (D.pO col).verts[(D.pO col).verts.length - 1 - k]'(by omega) := by
    intro k hk
    have hk' : k < S1.verts.reverse.length := hk
    change S1.verts.reverse[k]'hk' = _
    rw [List.getElem_reverse hk', pathSlice_getElem]
    congr 1; simp only [S1, pathSlice_length]; omega
  have hQelen : Q.edges.length = (D.pO col).verts.length - 1 - D.yLo col r1 := by
    change S1.edges.reverse.length = _; rw [List.length_reverse]; simp only [S1, pathSlice, List.length_ofFn]
  have hQeget : ∀ k (hk : k < Q.edges.length),
      Q.edges[k]'hk = (D.pO col).edges.getD ((D.pO col).verts.length - 2 - k) 0 := by
    intro k hk
    have hk' : k < S1.edges.reverse.length := hk
    change S1.edges.reverse[k]'hk' = _
    rw [List.getElem_reverse hk']
    simp only [S1, pathSlice, List.length_ofFn, List.getElem_ofFn]
    congr 1; omega
  have hTlen : (D.truncY col).verts.length = (D.pO col).verts.length - D.yLo col ⟨0, hs⟩ := by
    rw [D.htruncY_eq col]; simp only [Path.reverse, List.length_reverse, pathSlice_length]; omega
  have hTget : ∀ k (hk : k < (D.truncY col).verts.length),
      (D.truncY col).verts[k]'hk = (D.pO col).verts[(D.pO col).verts.length - 1 - k]'(by omega) := by
    intro k hk
    let S0 := pathSlice (D.pO col) (D.yLo col ⟨0, hs⟩) ((D.pO col).verts.length - 1) (by omega) (by omega)
    have hk' : k < S0.reverse.verts.length := by rw [← D.htruncY_eq col]; exact hk
    have hcong : ∀ {P₁ P₂ : Path} (h : P₁ = P₂) (i : ℕ) (h1 : i < P₁.verts.length) (h2 : i < P₂.verts.length),
        P₁.verts[i]'h1 = P₂.verts[i]'h2 := by rintro _ _ rfl _ _ _; rfl
    rw [hcong (D.htruncY_eq col) k hk hk']
    change S0.verts.reverse[k]'hk' = _
    rw [List.getElem_reverse hk', pathSlice_getElem]
    congr 1; simp only [S0, pathSlice_length]; omega
  have hTelen : (D.truncY col).edges.length = (D.pO col).verts.length - 1 - D.yLo col ⟨0, hs⟩ := by
    rw [D.htruncY_eq col]; simp only [Path.reverse, List.length_reverse, pathSlice, List.length_ofFn]
  have hTeget : ∀ k (hk : k < (D.truncY col).edges.length),
      (D.truncY col).edges[k]'hk = (D.pO col).edges.getD ((D.pO col).verts.length - 2 - k) 0 := by
    intro k hk
    let S0 := pathSlice (D.pO col) (D.yLo col ⟨0, hs⟩) ((D.pO col).verts.length - 1) (by omega) (by omega)
    have hk' : k < S0.reverse.edges.length := by rw [← D.htruncY_eq col]; exact hk
    have hcong : ∀ {P₁ P₂ : Path} (h : P₁ = P₂) (i : ℕ) (h1 : i < P₁.edges.length) (h2 : i < P₂.edges.length),
        P₁.edges[i]'h1 = P₂.edges[i]'h2 := by rintro _ _ rfl _ _ _; rfl
    rw [hcong (D.htruncY_eq col) k hk hk']
    change S0.edges.reverse[k]'hk' = _
    rw [List.getElem_reverse hk']; simp only [S0, pathSlice, List.length_ofFn, List.getElem_ofFn]; congr 1; omega
  have hQf : Q.first = D.ys col := by
    rw [← path_verts_zero_nf hQp.1, hQget 0 (by omega)]
    have hidx : (D.pO col).verts.length - 1 - 0 = (D.pO col).verts.length - 1 := by omega
    simp only [hidx, path_verts_last_nf (D.hpO_path col).1.1, D.hpO_last]
  have hQl : Q.last = (D.pO col).verts[D.yLo col r1]'(by omega) := by
    rw [← path_verts_last_nf hQp.1, hQget (Q.verts.length - 1) (by omega)]
    congr 1; omega
  have hQin : ∀ v ∈ Q.inner, v ∉ S.sites := fun v hv => by
    have hv' : v ∈ S1.inner := by
      unfold Path.inner at hv ⊢
      change v ∈ S1.verts.reverse.tail.dropLast at hv
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
      rw [List.length_dropLast, List.length_tail, List.length_reverse] at hk
      rw [List.getElem_dropLast, List.getElem_tail, List.getElem_reverse]
      rw [List.mem_iff_getElem]
      refine ⟨S1.verts.length - 1 - (k + 1) - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
      rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
    exact (D.hpO_path col).2 v (pathSlice_inner_subset _ _ hv')
  have hQsub : ∀ v ∈ Q.verts, v ∈ (D.truncY col).verts := fun v hv => by
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    rw [hQget k hk, ← hTget k (by omega)]; exact List.getElem_mem _
  refine ⟨hQp, hQf, hQl, hQin, hQsub, fun m => ?_⟩
  let rm : Fin s := ⟨m.1 + 1, by omega⟩
  obtain ⟨a₀, a₁, ha01, ha1lt, hVo, hEo⟩ := (D.htruncY_orth col).2 rm
  have hrm_ge : D.yLo col r1 ≤ D.yLo col rm := by
    by_cases hm0 : m.1 = 0
    · have : rm = r1 := Fin.ext (by dsimp only [rm, r1]; omega); rw [this]
    · have := D.hxy_ring_ord col (show r1 < rm from Fin.mk_lt_mk.mpr (by omega))
      have := D.hxy_ord col rm; omega
  have ha1_lt : a₁ < Q.verts.length := by
    have hmem : (D.truncY col).verts[a₁]'ha1lt ∈ (C rm).verts := (hVo ⟨a₁, ha1lt⟩).mpr ⟨ha01, le_rfl⟩
    rw [hTget a₁ ha1lt] at hmem
    rcases (D.hxy_mem_C col rm _ _).mp hmem with hX | hY
    · have := D.hxy_ord col rm; omega
    · omega
  refine ⟨a₀, a₁, ha01, ha1_lt, ?_, ?_⟩
  · intro k
    have hk_lt : k.1 < (D.truncY col).verts.length := by have := k.2; omega
    have hgv : Q.verts[k] = (D.truncY col).verts[k.1]'hk_lt := by
      rw [Fin.getElem_fin, hQget k.1 k.2, hTget k.1 hk_lt]
    rw [hgv]; exact hVo ⟨k.1, hk_lt⟩
  · intro k
    have hk_lt : k.1 < (D.truncY col).edges.length := by have := k.2; omega
    have hge : Q.edges[k] = (D.truncY col).edges[k.1]'hk_lt := by
      rw [Fin.getElem_fin, hQeget k.1 k.2, hTeget k.1 hk_lt]
    rw [hge]; exact hEo ⟨k.1, hk_lt⟩

public lemma nonFlat_raw_cross {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {Z : Finset ℕ}
    {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    {Q : Transaction}
    (hQ_planar : IsPlanarWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hnotFlat : ¬ IsFlatTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (radCol : Fin 5 → Fin w)
    (hradCol0 : radCol 0 = ⟨sk + 17, by omega⟩)
    (hradCol4 : radCol 4 = ⟨sk + 20 + w' + 1, by omega⟩)
    (hradCol_inj : Function.Injective radCol)
    (keep : Fin S.graph.m → Bool)
    (hkeep_strip : ∀ j : Fin S.graph.m,
      (∃ idx : Fin (deleteVertsSociety S Z).graph.m,
        idx.1 ∈ (stripSubgraph (deleteVertsSociety S Z) Q
          (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
          (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)).edges ∧
        S.graph.edge j = (deleteVertsSociety S Z).graph.edge idx) → keep j = true)
    (hkeep_rings : ∀ (m : Fin 16) (j : Fin S.graph.m), j.1 ∈ (C ⟨m.1 + 1, by omega⟩).edges → keep j = true)
    (hkeep_rads : ∀ (i : Fin 5) (j : Fin S.graph.m),
      (j.1 ∈ (truncX1 hs17 D (radCol i)).edges ∨ j.1 ∈ (truncY1 hs17 D (radCol i)).edges) → keep j = true) :
    let r15 : Fin s := ⟨15, by omega⟩
    let CI15 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
    let colL0 : Fin w := ⟨sk + 17, by omega⟩
    let colR0 : Fin w := ⟨sk + 20 + w' + 1, by omega⟩
    ∃ A₀ A₁ : Path,
      A₀.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      A₁.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      (∀ v ∈ A₀.verts, v ∉ A₁.verts) ∧
      (∀ v ∈ A₀.verts, v ∈ CI15.verts) ∧ (∀ v ∈ A₁.verts, v ∈ CI15.verts) ∧
      (∀ e ∈ A₀.edges, ∃ h : e < S.graph.m, keep ⟨e, h⟩ = true) ∧
      (∀ e ∈ A₁.edges, ∃ h : e < S.graph.m, keep ⟨e, h⟩ = true) ∧
      A₀.first = (D.pO colL0).verts[D.xLo colL0 r15]'(by have := D.hxy_ord colL0 r15; omega) ∧
      A₀.last = (D.pO colR0).verts[D.yHi colR0 r15]'(D.hxy_ord colR0 r15).2.2.2.2 ∧
      A₁.first = (D.pO colR0).verts[D.xLo colR0 r15]'(by have := D.hxy_ord colR0 r15; omega) ∧
      A₁.last = (D.pO colL0).verts[D.yHi colL0 r15]'(D.hxy_ord colL0 r15).2.2.2.2 := by
  classical
  intro r15 CI15 colL0 colR0
  let r1 : Fin s := ⟨1, by omega⟩
  have hnot_ord : ¬ (restrictSociety S keep).HasOrdinaryRendition :=
    restrict_not_ordinary_of_nonFlat hS hQ_planar hnotFlat keep fun j idx hidx heq =>
      hkeep_strip j ⟨idx, hidx, heq⟩
  let S_k := restrictSociety S keep
  let R_k := restrictRendition S R keep
  let T_k := restrictTracedMap S R T keep
  let hR_k := restrictRendition_isRendition hR keep
  let hCyl_k := restrictRendition_isCylindrical hCyl keep
  let ac_k := restrictArcChoice S R keep arcChoice
  let shift : Fin 16 → Fin s := fun m => ⟨m.1 + 1, by omega⟩
  have hshift_sm : StrictMono shift := fun a b hab => Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; omega)
  obtain ⟨C', hN', hC'V, hC'E, hC'ft⟩ := restrictTracedMap_isNest T hR keep hN shift hshift_sm fun m i =>
    hkeep_rings m _ (List.getElem_mem i.2)
  have hliftX : ∀ i : Fin 5, ∃ P' : Path,
      P'.verts = (truncX1 hs17 D (radCol i)).verts ∧ P'.first = D.xs (radCol i) ∧
      T_k.IsOrthogonal ac_k (by omega)
        (fun m => T_k.fullTrace hR_k (hN'.grounded m) (hN'.avoids_center m)) C' P' := by
    intro i
    have hpr := truncX1_props hs17 D (radCol i)
    have hlast_in : (truncX1 hs17 D (radCol i)).last ∈
        (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded (shift ⟨0, by omega⟩)) (hN.avoids_center (shift ⟨0, by omega⟩)))).verts := by
      rw [hpr.2.2.1]; exact D.hxy_inner (radCol i) r1 _ _ ⟨le_rfl, by have := D.hxy_ord (radCol i) r1; dsimp only [r1] at *; omega⟩
    obtain ⟨P', hV, hF, _, hO⟩ := restrictTracedMap_isOrthogonal T hR keep arcChoice (by omega) hN shift hN'
      hC'V hC'E hC'ft hpr.1 (hpr.2.1 ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X _)) hlast_in hpr.2.2.2.1 hpr.2.2.2.2.2
      (fun k => hkeep_rads i _ (Or.inl (List.getElem_mem k.2)))
    exact ⟨P', hV, hF.trans hpr.2.1, hO⟩
  have hliftY : ∀ i : Fin 5, ∃ P' : Path,
      P'.verts = (truncY1 hs17 D (radCol i)).verts ∧ P'.first = D.ys (radCol i) ∧
      T_k.IsOrthogonal ac_k (by omega)
        (fun m => T_k.fullTrace hR_k (hN'.grounded m) (hN'.avoids_center m)) C' P' := by
    intro i
    have hpr := truncY1_props hs17 D (radCol i)
    have hlast_in : (truncY1 hs17 D (radCol i)).last ∈
        (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded (shift ⟨0, by omega⟩)) (hN.avoids_center (shift ⟨0, by omega⟩)))).verts := by
      rw [hpr.2.2.1]; exact D.hxy_inner (radCol i) r1 _ _ ⟨by have := D.hxy_ord (radCol i) r1; dsimp only [r1] at *; omega, le_rfl⟩
    obtain ⟨P', hV, hF, _, hO⟩ := restrictTracedMap_isOrthogonal T hR keep arcChoice (by omega) hN shift hN'
      hC'V hC'E hC'ft hpr.1 (hpr.2.1 ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y _)) hlast_in hpr.2.2.2.1 hpr.2.2.2.2.2
      (fun k => hkeep_rads i _ (Or.inr (List.getElem_mem k.2)))
    exact ⟨P', hV, hF.trans hpr.2.1, hO⟩
  let PX : Fin 5 → Path := fun i => (hliftX i).choose
  let PY : Fin 5 → Path := fun i => (hliftY i).choose
  let P10 : Fin 10 → Path := fun j => if h : j.1 < 5 then PX ⟨j.1, h⟩ else PY ⟨j.1 - 5, by omega⟩
  have hP10_orth : ∀ j : Fin 10, T_k.IsOrthogonal ac_k (by omega)
      (fun m => T_k.fullTrace hR_k (hN'.grounded m) (hN'.avoids_center m)) C' (P10 j) := by
    intro j; dsimp only [P10]; split_ifs with h
    · exact (hliftX ⟨j.1, h⟩).choose_spec.2.2
    · exact (hliftY ⟨j.1 - 5, by omega⟩).choose_spec.2.2
  have hPX_disj_PX : ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → Disjoint {v | v ∈ (PX i₁).verts} {v | v ∈ (PX i₂).verts} := by
    intro i₁ i₂ hne; rw [Set.disjoint_left]; intro v h1 h2
    rw [(hliftX i₁).choose_spec.1] at h1; rw [(hliftX i₂).choose_spec.1] at h2
    rcases (pathSlice_verts_mem _ _ v).mp h1 with ⟨_, _, _, hk1, rfl⟩
    rcases (pathSlice_verts_mem _ _ _).mp h2 with ⟨_, _, _, hk2, heq⟩
    exact Set.disjoint_left.mp (D.hpO_disj _ _ (hradCol_inj.ne hne)) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
  have hPY_disj_PY : ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → Disjoint {v | v ∈ (PY i₁).verts} {v | v ∈ (PY i₂).verts} := by
    intro i₁ i₂ hne; rw [Set.disjoint_left]; intro v h1 h2
    rw [(hliftY i₁).choose_spec.1] at h1; rw [(hliftY i₂).choose_spec.1] at h2
    have h1' : v ∈ (D.pO (radCol i₁)).verts := by
      rcases (pathSlice_verts_mem _ _ v).mp (List.mem_reverse.mp h1) with ⟨_, _, _, hk, rfl⟩; exact List.getElem_mem hk
    have h2' : v ∈ (D.pO (radCol i₂)).verts := by
      rcases (pathSlice_verts_mem _ _ v).mp (List.mem_reverse.mp h2) with ⟨_, _, _, hk, rfl⟩; exact List.getElem_mem hk
    exact Set.disjoint_left.mp (D.hpO_disj _ _ (hradCol_inj.ne hne)) h1' h2'
  have hPX_disj_PY : ∀ i₁ i₂ : Fin 5, Disjoint {v | v ∈ (PX i₁).verts} {v | v ∈ (PY i₂).verts} := by
    intro i₁ i₂; rw [Set.disjoint_left]; intro v h1 h2
    rw [(hliftX i₁).choose_spec.1] at h1; rw [(hliftY i₂).choose_spec.1] at h2
    exact Set.disjoint_left.mp (D.htrunc_disj_XY (radCol i₁) (radCol i₂))
      ((truncX1_props hs17 D (radCol i₁)).2.2.2.2.1 v h1) ((truncY1_props hs17 D (radCol i₂)).2.2.2.2.1 v h2)
  have hP10_disj : ∀ j₁ j₂ : Fin 10, j₁ ≠ j₂ → Disjoint {v | v ∈ (P10 j₁).verts} {v | v ∈ (P10 j₂).verts} := by
    intro j₁ j₂ hne; dsimp only [P10]; split_ifs with h1 h2
    · exact hPX_disj_PX _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
    · exact hPX_disj_PY _ _
    · exact (hPX_disj_PY _ _).symm
    · exact hPY_disj_PY _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
  have hsub2 : ∀ {B : List ℕ} {a b : ℕ} (ha : a ∈ B) (hb : b ∈ B), B.idxOf a < B.idxOf b → [a, b].Sublist B := by
    intro B a b ha hb hlt
    have ha_lt := List.idxOf_lt_length_iff.mpr ha; have hb_lt := List.idxOf_lt_length_iff.mpr hb
    induction B with
    | nil => simp at ha
    | cons x xs ih =>
      by_cases hax : a = x
      · subst hax
        have hbx : b ≠ a := fun h => by subst h; simp at hlt
        exact List.Sublist.cons_cons a (List.singleton_sublist.mpr ((List.mem_cons.mp hb).resolve_left hbx))
      · have hbx : b ≠ x := fun h => by
          subst h; rw [List.idxOf_cons_ne _ (Ne.symm hax), List.idxOf_cons_self] at hlt; omega
        rw [List.idxOf_cons_ne _ (Ne.symm hax), List.idxOf_cons_ne _ (Ne.symm hbx)] at hlt
        exact List.Sublist.cons x (ih ((List.mem_cons.mp ha).resolve_left hax) ((List.mem_cons.mp hb).resolve_left hbx)
          (by omega) (by simpa using List.idxOf_lt_length_iff.mpr ((List.mem_cons.mp ha).resolve_left hax))
          (by simpa using List.idxOf_lt_length_iff.mpr ((List.mem_cons.mp hb).resolve_left hbx)))
  have hcol_lt : colL0 < colR0 := Fin.mk_lt_mk.mpr (by omega)
  have hsub_4 : [D.xs colL0, D.xs colR0, D.ys colR0, D.ys colL0].Sublist (X ++ Y) := by
    have h1 := hsub2 (D.xs_mem_X colL0) (D.xs_mem_X colR0) (D.xs_idxOf_strictMono hS hP hcol_lt)
    have h2 := hsub2 (D.ys_mem_Y colR0) (D.ys_mem_Y colL0) (D.ys_idxOf_strictAnti hS hP hcol_lt)
    exact List.Sublist.append h1 h2
  have hqA_X : ∀ (i : Fin 5) (q : ℕ) (hq : q < (PX i).verts.length),
      (PX i).verts[q]'hq ∈ (C r15).verts →
      (∀ t (ht : t < q), (PX i).verts[t]'(by omega) ∉ CI15.verts) →
      (PX i).verts[q]'hq = (D.pO (radCol i)).verts[D.xLo (radCol i) r15]'(by have := D.hxy_ord (radCol i) r15; omega) := by
    intro i q hq hqC hqmin
    have hV := (hliftX i).choose_spec.1
    have hq' : q < (truncX1 hs17 D (radCol i)).verts.length := hV ▸ hq
    have hqlen : (truncX1 hs17 D (radCol i)).verts.length = D.xHi (radCol i) r1 + 1 := by
      simp only [truncX1, pathSlice_length]; dsimp only [r1]; omega
    have hget_q : (PX i).verts[q]'hq = (D.pO (radCol i)).verts[q]'(by have := D.hxy_ord (radCol i) r1; omega) := by
      have h1 : ∀ {l₁ l₂ : List ℕ} (h : l₁ = l₂) (k : ℕ) (h1 : k < l₁.length) (h2 : k < l₂.length), l₁[k]'h1 = l₂[k]'h2 := by
        rintro _ _ rfl _ _ _; rfl
      rw [h1 hV q hq hq']; simp only [truncX1, pathSlice_getElem, Nat.zero_add]
    rw [hget_q] at hqC ⊢
    have hord15 := D.hxy_ord (radCol i) r15
    have h15_1 := D.hxy_ring_ord (radCol i) (show r1 < r15 from Fin.mk_lt_mk.mpr (by omega))
    have hq_ge : D.xLo (radCol i) r15 ≤ q := by
      rcases (D.hxy_mem_C (radCol i) r15 q _).mp hqC with hX | hY
      · exact hX.1
      · omega
    have hq_le : q ≤ D.xLo (radCol i) r15 := by
      by_contra hgt
      have h1 : ∀ {l₁ l₂ : List ℕ} (h : l₁ = l₂) (k : ℕ) (h1 : k < l₁.length) (h2 : k < l₂.length), l₁[k]'h1 = l₂[k]'h2 := by
        rintro _ _ rfl _ _ _; rfl
      have hget_lo : (PX i).verts[D.xLo (radCol i) r15]'(by omega) = (D.pO (radCol i)).verts[D.xLo (radCol i) r15]'(by omega) := by
        rw [h1 hV _ _ (by omega : D.xLo (radCol i) r15 < (truncX1 hs17 D (radCol i)).verts.length)]
        simp only [truncX1, pathSlice_getElem, Nat.zero_add]
      exact hqmin (D.xLo (radCol i) r15) (by omega) (hget_lo ▸ D.hxy_closedInner (radCol i) r15 _ _ ⟨le_rfl, by omega⟩)
    congr 1; omega
  have hqA_Y : ∀ (i : Fin 5) (q : ℕ) (hq : q < (PY i).verts.length),
      (PY i).verts[q]'hq ∈ (C r15).verts →
      (∀ t (ht : t < q), (PY i).verts[t]'(by omega) ∉ CI15.verts) →
      (PY i).verts[q]'hq = (D.pO (radCol i)).verts[D.yHi (radCol i) r15]'(D.hxy_ord (radCol i) r15).2.2.2.2 := by
    intro i q hq hqC hqmin
    have hV := (hliftY i).choose_spec.1
    have hq' : q < (truncY1 hs17 D (radCol i)).verts.length := hV ▸ hq
    have hord1 := D.hxy_ord (radCol i) r1
    have hord15 := D.hxy_ord (radCol i) r15
    have h15_1 := D.hxy_ring_ord (radCol i) (show r1 < r15 from Fin.mk_lt_mk.mpr (by omega))
    have hqlen : (truncY1 hs17 D (radCol i)).verts.length = (D.pO (radCol i)).verts.length - D.yLo (radCol i) r1 := by
      simp only [truncY1, Path.reverse, List.length_reverse, pathSlice_length]
      dsimp only [r1] at hord1 ⊢; omega
    have hget : ∀ k (hk : k < (PY i).verts.length),
        (PY i).verts[k]'hk = (D.pO (radCol i)).verts[(D.pO (radCol i)).verts.length - 1 - k]'(by omega) := by
      intro k hk
      let S1 := pathSlice (D.pO (radCol i)) (D.yLo (radCol i) ⟨1, by omega⟩) ((D.pO (radCol i)).verts.length - 1)
        (by have := D.hxy_ord (radCol i) ⟨1, by omega⟩; omega) (by have := D.hxy_ord (radCol i) ⟨1, by omega⟩; omega)
      have hk' : k < S1.verts.reverse.length := by simpa only [truncY1, Path.reverse, S1] using (hV ▸ hk : k < (truncY1 hs17 D (radCol i)).verts.length)
      have h1 : ∀ {l₁ l₂ : List ℕ} (h : l₁ = l₂) (j : ℕ) (h1 : j < l₁.length) (h2 : j < l₂.length), l₁[j]'h1 = l₂[j]'h2 := by
        rintro _ _ rfl _ _ _; rfl
      rw [h1 hV k hk hk']
      change S1.verts.reverse[k]'hk' = _
      rw [List.getElem_reverse hk', pathSlice_getElem]
      congr 1; simp only [S1, List.length_reverse, pathSlice_length] at hk' ⊢; dsimp only [r1] at hord1; omega
    rw [hget q hq] at hqC ⊢
    have hk_le : (D.pO (radCol i)).verts.length - 1 - q ≤ D.yHi (radCol i) r15 := by
      rcases (D.hxy_mem_C (radCol i) r15 _ _).mp hqC with hX | hY
      · omega
      · exact hY.2
    have hk_ge : D.yHi (radCol i) r15 ≤ (D.pO (radCol i)).verts.length - 1 - q := by
      by_contra hlt
      let t0 := (D.pO (radCol i)).verts.length - 1 - D.yHi (radCol i) r15
      have ht0_lt : t0 < q := by dsimp only [t0]; omega
      have hget_t0 := hget t0 (by omega)
      have hidx : (D.pO (radCol i)).verts.length - 1 - t0 = D.yHi (radCol i) r15 := by dsimp only [t0]; omega
      simp only [hidx] at hget_t0
      exact hqmin t0 ht0_lt (hget_t0 ▸ D.hxy_closedInner (radCol i) r15 _ _ ⟨by omega, le_rfl⟩)
    congr 1; omega
  have hCI14_eq : (T_k.closedInnerSubgraph ac_k
      (T_k.fullTrace hR_k (hN'.grounded ⟨14, by omega⟩) (hN'.avoids_center ⟨14, by omega⟩))
      (C' ⟨14, by omega⟩)).verts = CI15.verts := by
    rw [hC'ft ⟨14, by omega⟩, restrictTracedMap_closedInner_verts_eq T keep arcChoice _ (hC'V ⟨14, by omega⟩)]
  rcases hP.2.2.2.2.2.1 with ⟨rS, hrS⟩ | ⟨rS, hrS⟩
  · let Q4 : Fin 4 → Path := fun j => match j.1 with
      | 0 => PX 0
      | 1 => PX 4
      | 2 => PY 4
      | _ => PY 0
    have hQ4_orth : ∀ j : Fin 4, T_k.IsOrthogonal ac_k (by omega)
        (fun m => T_k.fullTrace hR_k (hN'.grounded m) (hN'.avoids_center m)) C' (Q4 j) := by
      intro j; fin_cases j
      · exact (hliftX 0).choose_spec.2.2
      · exact (hliftX 4).choose_spec.2.2
      · exact (hliftY 4).choose_spec.2.2
      · exact (hliftY 0).choose_spec.2.2
    have hQ4_disj : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → Disjoint {v | v ∈ (Q4 j₁).verts} {v | v ∈ (Q4 j₂).verts} := by
      intro j₁ j₂ hne; fin_cases j₁ <;> fin_cases j₂
      all_goals try exact (hne rfl).elim
      · exact hPX_disj_PX 0 4 (by decide)
      · exact hPX_disj_PY 0 4
      · exact hPX_disj_PY 0 0
      · exact hPX_disj_PX 4 0 (by decide)
      · exact hPX_disj_PY 4 4
      · exact hPX_disj_PY 4 0
      · exact (hPX_disj_PY 0 4).symm
      · exact (hPX_disj_PY 4 4).symm
      · exact hPY_disj_PY 4 0 (by decide)
      · exact (hPX_disj_PY 0 0).symm
      · exact (hPX_disj_PY 4 0).symm
      · exact hPY_disj_PY 0 4 (by decide)
    have hQ4_cyc : CyclicSublist (List.ofFn fun j : Fin 4 => (Q4 j).first) S_k.sites := by
      refine ⟨rS, ?_⟩
      have hlist : (List.ofFn fun j : Fin 4 => (Q4 j).first) = [D.xs colL0, D.xs colR0, D.ys colR0, D.ys colL0] := by
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        change [(PX 0).first, (PX 4).first, (PY 4).first, (PY 0).first] = _
        rw [(hliftX 0).choose_spec.2.1, (hliftX 4).choose_spec.2.1,
            (hliftY 4).choose_spec.2.1, (hliftY 0).choose_spec.2.1, hradCol0, hradCol4]
      rw [hlist]; exact hsub_4.trans hrS
    obtain ⟨qA0, hq0lt, A₀', A₁', hq14, hA0'p, hA1'p, hA'disj, hA0'CI, hA1'CI, hA0'f, hA0'l, hA1'f, hA1'l⟩ :=
      reroute_crosses_inner T_k (restrictSociety_isValid hS keep) hR_k hCyl_k ac_k le_rfl hN'
        P10 hP10_orth hP10_disj Q4 hQ4_orth hQ4_disj hQ4_cyc hnot_ord
    obtain ⟨A₀, hA0p, hA0v, hA0f, hA0l, _, hA0e⟩ := projectPath_restrict_simple hA0'p
    obtain ⟨A₁, hA1p, hA1v, hA1f, hA1l, _, hA1e⟩ := projectPath_restrict_simple hA1'p
    have hq_eq0 : (Q4 0).verts[qA0 0]'(hq0lt 0) = (D.pO colL0).verts[D.xLo colL0 r15]'(by have := D.hxy_ord colL0 r15; omega) := by
      have h := hqA_X 0 (qA0 0) (hq0lt 0) (by rw [← hC'V ⟨14, by omega⟩]; exact (hq14 0).1)
        (fun t ht hCI => (hq14 0).2 t ht (hCI14_eq.symm ▸ hCI))
      change (PX 0).verts[qA0 0]'(hq0lt 0) = _
      rw [h]; simp only [hradCol0, colL0]
    have hq_eq1 : (Q4 1).verts[qA0 1]'(hq0lt 1) = (D.pO colR0).verts[D.xLo colR0 r15]'(by have := D.hxy_ord colR0 r15; omega) := by
      have h := hqA_X 4 (qA0 1) (hq0lt 1) (by rw [← hC'V ⟨14, by omega⟩]; exact (hq14 1).1)
        (fun t ht hCI => (hq14 1).2 t ht (hCI14_eq.symm ▸ hCI))
      change (PX 4).verts[qA0 1]'(hq0lt 1) = _
      rw [h]; simp only [hradCol4, colR0]
    have hq_eq2 : (Q4 2).verts[qA0 2]'(hq0lt 2) = (D.pO colR0).verts[D.yHi colR0 r15]'(D.hxy_ord colR0 r15).2.2.2.2 := by
      have h := hqA_Y 4 (qA0 2) (hq0lt 2) (by rw [← hC'V ⟨14, by omega⟩]; exact (hq14 2).1)
        (fun t ht hCI => (hq14 2).2 t ht (hCI14_eq.symm ▸ hCI))
      change (PY 4).verts[qA0 2]'(hq0lt 2) = _
      rw [h]; simp only [hradCol4, colR0]
    have hq_eq3 : (Q4 3).verts[qA0 3]'(hq0lt 3) = (D.pO colL0).verts[D.yHi colL0 r15]'(D.hxy_ord colL0 r15).2.2.2.2 := by
      have h := hqA_Y 0 (qA0 3) (hq0lt 3) (by rw [← hC'V ⟨14, by omega⟩]; exact (hq14 3).1)
        (fun t ht hCI => (hq14 3).2 t ht (hCI14_eq.symm ▸ hCI))
      change (PY 0).verts[qA0 3]'(hq0lt 3) = _
      rw [h]; simp only [hradCol0, colL0]
    exact ⟨A₀, A₁, hA0p, hA1p, fun v h1 h2 => hA'disj v (hA0v ▸ h1) (hA1v ▸ h2),
      fun v h => hCI14_eq ▸ hA0'CI v (hA0v ▸ h), fun v h => hCI14_eq ▸ hA1'CI v (hA1v ▸ h),
      hA0e, hA1e, hA0f.trans (hA0'f.trans hq_eq0), hA0l.trans (hA0'l.trans hq_eq2),
      hA1f.trans (hA1'f.trans hq_eq1), hA1l.trans (hA1'l.trans hq_eq3)⟩
  · let Q4 : Fin 4 → Path := fun j => match j.1 with
      | 0 => PY 0
      | 1 => PY 4
      | 2 => PX 4
      | _ => PX 0
    have hQ4_orth : ∀ j : Fin 4, T_k.IsOrthogonal ac_k (by omega)
        (fun m => T_k.fullTrace hR_k (hN'.grounded m) (hN'.avoids_center m)) C' (Q4 j) := by
      intro j; fin_cases j
      · exact (hliftY 0).choose_spec.2.2
      · exact (hliftY 4).choose_spec.2.2
      · exact (hliftX 4).choose_spec.2.2
      · exact (hliftX 0).choose_spec.2.2
    have hQ4_disj : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → Disjoint {v | v ∈ (Q4 j₁).verts} {v | v ∈ (Q4 j₂).verts} := by
      intro j₁ j₂ hne; fin_cases j₁ <;> fin_cases j₂
      all_goals try exact (hne rfl).elim
      · exact hPY_disj_PY 0 4 (by decide)
      · exact (hPX_disj_PY 4 0).symm
      · exact (hPX_disj_PY 0 0).symm
      · exact hPY_disj_PY 4 0 (by decide)
      · exact (hPX_disj_PY 4 4).symm
      · exact (hPX_disj_PY 0 4).symm
      · exact hPX_disj_PY 4 0
      · exact hPX_disj_PY 4 4
      · exact hPX_disj_PX 4 0 (by decide)
      · exact hPX_disj_PY 0 0
      · exact hPX_disj_PY 0 4
      · exact hPX_disj_PX 0 4 (by decide)
    have hQ4_cyc : CyclicSublist (List.ofFn fun j : Fin 4 => (Q4 j).first) S_k.sites := by
      have hlist : (List.ofFn fun j : Fin 4 => (Q4 j).first) = [D.xs colL0, D.xs colR0, D.ys colR0, D.ys colL0].reverse := by
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        change [(PY 0).first, (PY 4).first, (PX 4).first, (PX 0).first] = _
        rw [(hliftX 0).choose_spec.2.1, (hliftX 4).choose_spec.2.1,
            (hliftY 4).choose_spec.2.1, (hliftY 0).choose_spec.2.1, hradCol0, hradCol4]
      rw [hlist]
      have hsub_rev : [D.xs colL0, D.xs colR0, D.ys colR0, D.ys colL0].reverse.Sublist (S.sites.reverse.rotate rS).reverse :=
        List.reverse_sublist.mpr (hsub_4.trans hrS)
      have hrot_rev : (S.sites.reverse.rotate rS).reverse = S.sites.rotate (S.sites.length - rS % S.sites.length) := by
        by_cases hl : S.sites.length = 0
        · have hnil : S.sites = [] := List.eq_nil_of_length_eq_zero hl
          rw [hnil]; simp
        · have hpos : 0 < S.sites.length := Nat.pos_of_ne_zero hl
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          simp only [List.length_reverse, List.length_rotate] at hi1 hi2
          rw [List.getElem_reverse, List.getElem_rotate, List.getElem_reverse, List.getElem_rotate]
          congr 1; simp only [List.length_reverse, List.length_rotate]
          set n := S.sites.length
          have hr : rS % n < n := Nat.mod_lt rS hpos
          have hmod_r : (n - 1 - i + rS) % n = (n - 1 - i + rS % n) % n := by rw [Nat.add_mod_mod]
          rw [hmod_r]
          set r := rS % n
          by_cases hc : i + (n - r) < n
          · rw [Nat.mod_eq_of_lt hc]
            have heq : n - 1 - i + r = (n - 1 - (i + (n - r))) + n := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · have hge : n ≤ i + (n - r) := by omega
            have hlt_sub : i + (n - r) - n < n := by omega
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt_sub]
            have hlt_lhs : n - 1 - i + r < n := by omega
            rw [Nat.mod_eq_of_lt hlt_lhs]; omega
      exact ⟨S.sites.length - rS % S.sites.length, hrot_rev ▸ hsub_rev⟩
    obtain ⟨qA0, hq0lt, B₀', B₁', hq14, hB0'p, hB1'p, hB'disj, hB0'CI, hB1'CI, hB0'f, hB0'l, hB1'f, hB1'l⟩ :=
      reroute_crosses_inner T_k (restrictSociety_isValid hS keep) hR_k hCyl_k ac_k le_rfl hN'
        P10 hP10_orth hP10_disj Q4 hQ4_orth hQ4_disj hQ4_cyc hnot_ord
    obtain ⟨B₀, hB0p, hB0v, hB0f, hB0l, _, hB0e⟩ := projectPath_restrict_simple hB0'p
    obtain ⟨B₁, hB1p, hB1v, hB1f, hB1l, _, hB1e⟩ := projectPath_restrict_simple hB1'p
    have hrev_in : ∀ {P0 : Path}, P0.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
        P0.reverse.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
        P0.reverse.first = P0.last ∧ P0.reverse.last = P0.first := by
      intro P0 hP0
      have hlen := hP0.2.2.1
      refine ⟨⟨by simpa [Path.reverse] using hP0.1, List.nodup_reverse.mpr hP0.2.1,
        by simp [Path.reverse, hlen], fun v hv => hP0.2.2.2.1 v (List.mem_reverse.mp hv), fun ⟨i, hi⟩ => ?_⟩, ?_, ?_⟩
      · have hi' : i < P0.edges.length := by simpa [Path.reverse] using hi
        have hidx : P0.edges.length - 1 - i < P0.edges.length := by omega
        obtain ⟨hm, heE, hjo⟩ := hP0.2.2.2.2 ⟨P0.edges.length - 1 - i, hidx⟩
        have hget : P0.reverse.edges[i]'hi = P0.edges[P0.edges.length - 1 - i]'hidx := List.getElem_reverse hi
        refine ⟨hget ▸ hm, hget ▸ heE, ?_⟩
        have hge : S.graph.edge ⟨P0.reverse.edges[i]'hi, hget ▸ hm⟩ = S.graph.edge ⟨P0.edges[P0.edges.length - 1 - i]'hidx, hm⟩ := by
          congr 1; exact Fin.ext hget
        change Joins (S.graph.edge ⟨P0.reverse.edges[i]'hi, hget ▸ hm⟩)
          (P0.verts.reverse.getD i 0) (P0.verts.reverse.getD (i + 1) 0)
        rw [hge, List.getD_eq_getElem _ _ (n := i) (by rw [List.length_reverse]; omega),
            List.getD_eq_getElem _ _ (n := i + 1) (by rw [List.length_reverse]; omega),
            List.getElem_reverse, List.getElem_reverse]
        have hjo' : Joins (S.graph.edge ⟨P0.edges[P0.edges.length - 1 - i]'hidx, hm⟩)
            (P0.verts.getD (P0.edges.length - 1 - i) 0) (P0.verts.getD (P0.edges.length - 1 - i + 1) 0) := hjo
        rw [List.getD_eq_getElem P0.verts _ (n := P0.edges.length - 1 - i) (by omega),
            List.getD_eq_getElem P0.verts _ (n := P0.edges.length - 1 - i + 1) (by omega)] at hjo'
        have ha : P0.verts.length - 1 - i = P0.edges.length - 1 - i + 1 := by omega
        have hb : P0.verts.length - 1 - (i + 1) = P0.edges.length - 1 - i := by omega
        unfold Joins; simpa only [ha, hb] using hjo'.symm
      · rw [← path_verts_zero_nf (by simpa [Path.reverse] using hP0.1)]
        have hpos0 : 0 < P0.verts.reverse.length := by rw [List.length_reverse]; exact List.length_pos_of_ne_nil hP0.1
        change P0.verts.reverse[0]'hpos0 = P0.last
        rw [List.getElem_reverse hpos0]; simp only [Nat.sub_zero, path_verts_last_nf hP0.1]
      · rw [← path_verts_last_nf (by simpa [Path.reverse] using hP0.1)]
        have hpos1 : P0.verts.reverse.length - 1 < P0.verts.reverse.length := by
          rw [List.length_reverse]; have := List.length_pos_of_ne_nil hP0.1; omega
        change P0.verts.reverse[P0.verts.reverse.length - 1]'hpos1 = P0.first
        rw [List.getElem_reverse hpos1]; simp only [List.length_reverse]
        have h0 : P0.verts.length - 1 - (P0.verts.length - 1) = 0 := by omega
        simp only [h0, path_verts_zero_nf hP0.1]
    have hB0r := hrev_in hB0p; have hB1r := hrev_in hB1p
    have hq_eq0 : (Q4 0).verts[qA0 0]'(hq0lt 0) = (D.pO colL0).verts[D.yHi colL0 r15]'(D.hxy_ord colL0 r15).2.2.2.2 := by
      have h := hqA_Y 0 (qA0 0) (hq0lt 0) (by rw [← hC'V ⟨14, by omega⟩]; exact (hq14 0).1)
        (fun t ht hCI => (hq14 0).2 t ht (hCI14_eq.symm ▸ hCI))
      change (PY 0).verts[qA0 0]'(hq0lt 0) = _
      rw [h]; simp only [hradCol0, colL0]
    have hq_eq1 : (Q4 1).verts[qA0 1]'(hq0lt 1) = (D.pO colR0).verts[D.yHi colR0 r15]'(D.hxy_ord colR0 r15).2.2.2.2 := by
      have h := hqA_Y 4 (qA0 1) (hq0lt 1) (by rw [← hC'V ⟨14, by omega⟩]; exact (hq14 1).1)
        (fun t ht hCI => (hq14 1).2 t ht (hCI14_eq.symm ▸ hCI))
      change (PY 4).verts[qA0 1]'(hq0lt 1) = _
      rw [h]; simp only [hradCol4, colR0]
    have hq_eq2 : (Q4 2).verts[qA0 2]'(hq0lt 2) = (D.pO colR0).verts[D.xLo colR0 r15]'(by have := D.hxy_ord colR0 r15; omega) := by
      have h := hqA_X 4 (qA0 2) (hq0lt 2) (by rw [← hC'V ⟨14, by omega⟩]; exact (hq14 2).1)
        (fun t ht hCI => (hq14 2).2 t ht (hCI14_eq.symm ▸ hCI))
      change (PX 4).verts[qA0 2]'(hq0lt 2) = _
      rw [h]; simp only [hradCol4, colR0]
    have hq_eq3 : (Q4 3).verts[qA0 3]'(hq0lt 3) = (D.pO colL0).verts[D.xLo colL0 r15]'(by have := D.hxy_ord colL0 r15; omega) := by
      have h := hqA_X 0 (qA0 3) (hq0lt 3) (by rw [← hC'V ⟨14, by omega⟩]; exact (hq14 3).1)
        (fun t ht hCI => (hq14 3).2 t ht (hCI14_eq.symm ▸ hCI))
      change (PX 0).verts[qA0 3]'(hq0lt 3) = _
      rw [h]; simp only [hradCol0, colL0]
    exact ⟨B₁.reverse, B₀.reverse, hB1r.1, hB0r.1,
      fun v h1 h2 => hB'disj v (hB0v ▸ List.mem_reverse.mp h2) (hB1v ▸ List.mem_reverse.mp h1),
      fun v h => hCI14_eq ▸ hB1'CI v (hB1v ▸ List.mem_reverse.mp h),
      fun v h => hCI14_eq ▸ hB0'CI v (hB0v ▸ List.mem_reverse.mp h),
      fun e h => hB1e e (List.mem_reverse.mp h), fun e h => hB0e e (List.mem_reverse.mp h),
      hB1r.2.1.trans (hB1l.trans (hB1'l.trans hq_eq3)), hB1r.2.2.trans (hB1f.trans (hB1'f.trans hq_eq1)),
      hB0r.2.1.trans (hB0l.trans (hB0'l.trans hq_eq2)), hB0r.2.2.trans (hB0f.trans (hB0'f.trans hq_eq0))⟩


end Wall

end MinorDecomp

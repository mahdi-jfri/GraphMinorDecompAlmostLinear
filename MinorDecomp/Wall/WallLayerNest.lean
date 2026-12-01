module

public import MinorDecomp.Wall.WallLayers
public import MinorDecomp.Wall.PeelSide
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Grounding, separation, and nesting of flat-wall layers

This file proves the planar-layer separation and nesting claims in the proof of **Lemma 13.1**
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

Given a valid graph `G`, `σ ≥ 10`, `h := 6 * σ + 21`, an `h × h` wall `B` flat in `G`, and an
vortex-free disk rendition `R` of `B.compassSociety`:
* `Wall.four_top_branch_not_single_cell`: no single cell of `R` can contain four branch vertices on
  top row `ℓ` with adjacent middle parities (via `Wall.four_disjoint_paths_from_layer_top`).
* `Wall.layer_grounded`: every layer `ℓ` (`1 ≤ ℓ ≤ σ + 7`) lifted to `B.compassGraph` is grounded
  in `R`.
-/

namespace MinorDecomp

/-! ## General path and cycle subpath helpers -/

public lemma path_verts_getElem_zero' {P : Path} (hne : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
  rcases P with ⟨vs, es⟩
  rcases vs with _ | ⟨a, t⟩
  · exact (hne rfl).elim
  · rfl

public lemma path_verts_getElem_last' {P : Path} (hne : P.verts ≠ []) :
    P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = P.last := by
  have hgl : ∀ (l : List ℕ) (hl : l ≠ []), l.getLastD 0 = l.getLast hl := by
    intro l; induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a t ih =>
      intro _; cases t with | nil => rfl | cons b s => exact ih (List.cons_ne_nil _ _)
  unfold Path.last
  rw [hgl P.verts hne, List.getLast_eq_getElem]

private lemma path_rev_isPathIn' {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) : P.rev.IsPathIn G V E := by
  refine ⟨by simp [Path.rev, hP.1], by simp [Path.rev, hP.2.1],
    by simp [Path.rev, hP.2.2.1], fun v hv => hP.2.2.2.1 v (by simpa [Path.rev] using hv), ?_⟩
  intro ⟨i, hi⟩
  have hEL : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have hi' : i < P.edges.length := by simpa [Path.rev] using hi
  let j := P.edges.length - 1 - i
  have hj : j < P.edges.length := by omega
  obtain ⟨hm, hE, hjoin⟩ := hP.2.2.2.2 ⟨j, hj⟩
  have hget : P.rev.edges[i]'hi = P.edges[j]'hj := by simp [Path.rev, j]
  refine ⟨hget ▸ hm, hget ▸ hE, ?_⟩
  simp only [Fin.getElem_fin] at hjoin ⊢
  have hfin : (⟨P.rev.edges[i]'hi, hget ▸ hm⟩ : Fin G.m) = ⟨P.edges[j]'hj, hm⟩ := Fin.ext hget
  rw [hfin]
  have hd0 : P.rev.verts.getD i 0 = P.verts.getD (j + 1) 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [Path.rev]; omega),
      List.getD_eq_getElem _ _ (by omega)]
    simp only [Path.rev, List.getElem_reverse]; congr 1; omega
  have hd1 : P.rev.verts.getD (i + 1) 0 = P.verts.getD j 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [Path.rev]; omega),
      List.getD_eq_getElem _ _ (by omega)]
    simp only [Path.rev, List.getElem_reverse]; congr 1; omega
  rw [hd0, hd1]
  exact hjoin.symm

/-- Subpath of a simple cycle `C` from vertex index `i₀` to `i₁` (`i₀ ≤ i₁ < C.verts.length`). -/
private def cycleSubpath (C : Cycle) (i₀ i₁ : ℕ) : Path where
  verts := (C.verts.drop i₀).take (i₁ - i₀ + 1)
  edges := (C.edges.drop i₀).take (i₁ - i₀)

private lemma cycleSubpath_spec {G : Graph} {C : Cycle} (hC : C.IsCycleIn G)
    {i₀ i₁ : ℕ} (hle : i₀ ≤ i₁) (hi1 : i₁ < C.verts.length) :
    let P := cycleSubpath C i₀ i₁
    P.IsPathIn G {v | v < G.n} {e | e < G.m} ∧
    P.verts.length = i₁ - i₀ + 1 ∧
    P.first = C.verts[i₀]'(by omega) ∧
    P.last = C.verts[i₁]'hi1 ∧
    (∀ k (hk : k < P.verts.length), P.verts[k]'hk = C.verts[i₀ + k]'(by simp [P, cycleSubpath] at hk; omega)) ∧
    (∀ v, v ∈ P.verts ↔ ∃ k, i₀ ≤ k ∧ k ≤ i₁ ∧ ∃ hk : k < C.verts.length, C.verts[k]'hk = v) := by
  have hEL : C.edges.length = C.verts.length := hC.2.1
  let P := cycleSubpath C i₀ i₁
  have hlenV : P.verts.length = i₁ - i₀ + 1 := by
    simp only [P, cycleSubpath, List.length_take, List.length_drop]; omega
  have hlenE : P.edges.length = i₁ - i₀ := by
    simp only [P, cycleSubpath, List.length_take, List.length_drop, hEL]; omega
  have hgetV : ∀ k (hk : k < P.verts.length), P.verts[k]'hk = C.verts[i₀ + k]'(by omega) := by
    intro k hk; simp [P, cycleSubpath]
  have hgetE : ∀ k (hk : k < P.edges.length), P.edges[k]'hk = C.edges[i₀ + k]'(by omega) := by
    intro k hk; simp [P, cycleSubpath]
  have hne : P.verts ≠ [] := by intro h; rw [h] at hlenV; simp at hlenV
  have hnd : P.verts.Nodup := (hC.2.2.1.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hPin : P.IsPathIn G {v | v < G.n} {e | e < G.m} := by
    refine ⟨hne, hnd, by omega, ?_, ?_⟩
    · intro v hv
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
      rw [hgetV k hk]
      exact hC.2.2.2.2.1 _ (List.getElem_mem _)
    · intro k
      have hkE : k.1 < P.edges.length := k.2
      have hce := hC.2.2.2.2.2 ⟨i₀ + k.1, by omega⟩
      have heq : P.edges[k] = C.edges[i₀ + k.1]'(by omega) := hgetE k.1 hkE
      refine ⟨heq ▸ hce.1, heq ▸ hce.1, ?_⟩
      have hdk : P.verts.getD k.1 0 = C.verts.getD (i₀ + k.1) 0 := by
        rw [List.getD_eq_getElem _ _ (by omega), hgetV k.1 (by omega),
          List.getD_eq_getElem _ _ (by omega)]
      have hdk1 : P.verts.getD (k.1 + 1) 0 = C.verts.getD ((i₀ + k.1 + 1) % C.verts.length) 0 := by
        have hlt1 : i₀ + k.1 + 1 < C.verts.length := by omega
        rw [List.getD_eq_getElem _ _ (by omega), hgetV (k.1 + 1) (by omega),
          Nat.mod_eq_of_lt hlt1, List.getD_eq_getElem _ _ hlt1]
        congr 1
      rw [hdk, hdk1]
      have hfin : (⟨P.edges[k], heq ▸ hce.1⟩ : Fin G.m) = ⟨C.edges[i₀ + k.1]'(by omega), hce.1⟩ :=
        Fin.ext heq
      rw [hfin]; exact hce.2
  refine ⟨hPin, hlenV, ?_, ?_, hgetV, ?_⟩
  · rw [← path_verts_getElem_zero' hne, hgetV 0 (by omega)]; simp
  · rw [← path_verts_getElem_last' hne, hgetV (P.verts.length - 1) (by omega)]
    congr 1; omega
  · intro v
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
      have hk' : k < P.verts.length := hk
      exact ⟨i₀ + k, by omega, by omega, by omega, (hgetV k hk').symm⟩
    · rintro ⟨k, h1, h2, _, rfl⟩
      rw [List.mem_iff_getElem]
      have hlt : k - i₀ < P.verts.length := by omega
      refine ⟨k - i₀, hlt, ?_⟩
      rw [hgetV (k - i₀) hlt]; congr 1; omega

/-- Concatenate two simple paths sharing only their meeting endpoint (`P.last = Q.first`). -/
private def pathAppend (P Q : Path) : Path where
  verts := P.verts ++ Q.verts.tail
  edges := P.edges ++ Q.edges

private lemma pathAppend_spec {G : Graph} {V E : Set ℕ} {P Q : Path}
    (hP : P.IsPathIn G V E) (hQ : Q.IsPathIn G V E)
    (hjoin : P.last = Q.first)
    (hdisj : ∀ v ∈ P.verts, v ∈ Q.verts → v = P.last) :
    let R := pathAppend P Q
    R.IsPathIn G V E ∧
    R.first = P.first ∧ R.last = Q.last ∧
    (∀ v, v ∈ R.verts ↔ v ∈ P.verts ∨ v ∈ Q.verts) := by
  have hQne := hQ.1
  obtain ⟨q0, qt, hQv⟩ := List.exists_cons_of_ne_nil hQne
  have hq0_eq : q0 = Q.first := by simp [Path.first, hQv]
  have hPne := hP.1
  have hPL : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have hQL : Q.edges.length + 1 = Q.verts.length := hQ.2.2.1
  have hqt_len : qt.length = Q.edges.length := by rw [hQv, List.length_cons] at hQL; omega
  have hRv : (pathAppend P Q).verts = P.verts ++ qt := by simp [pathAppend, hQv]
  have hnd : (P.verts ++ qt).Nodup := by
    rw [List.nodup_append]
    have hQnd : q0 ∉ qt ∧ qt.Nodup := by have := hQ.2.1; rw [hQv, List.nodup_cons] at this; exact this
    refine ⟨hP.2.1, hQnd.2, fun a ha b hb hab => ?_⟩
    subst hab
    have hq_mem : a ∈ Q.verts := by rw [hQv]; exact List.mem_cons_of_mem _ hb
    have ha_q0 : a = q0 := ((hdisj a ha hq_mem).trans hjoin).trans hq0_eq.symm
    exact hQnd.1 (ha_q0 ▸ hb)
  have hmem_iff : ∀ v, v ∈ (pathAppend P Q).verts ↔ v ∈ P.verts ∨ v ∈ Q.verts := by
    intro v; rw [hRv, List.mem_append, hQv, List.mem_cons]
    constructor
    · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl h
      · left; rw [hq0_eq, ← hjoin]
        rw [← path_verts_getElem_last' hPne]; exact List.getElem_mem _
      · exact Or.inr h
  have hfirst : (pathAppend P Q).first = P.first := by
    cases hPv : P.verts with
    | nil => exact (hPne hPv).elim
    | cons a t => simp [Path.first, hRv, hPv]
  have hlast : (pathAppend P Q).last = Q.last := by
    have hgl_app : ∀ (l₁ l₂ : List ℕ), l₂ ≠ [] → (l₁ ++ l₂).getLastD 0 = l₂.getLastD 0 := by
      intro l₁ l₂ h2
      induction l₁ with
      | nil => simp
      | cons a t ih =>
        have hne : t ++ l₂ ≠ [] := by simp [h2]
        cases h : t ++ l₂ with
        | nil => exact (hne h).elim
        | cons b s =>
          have h1 : ((a :: t) ++ l₂).getLastD 0 = (b :: s).getLastD 0 := by
            rw [List.cons_append, h]; rfl
          rw [h1, ← h]; exact ih
    cases qt with
    | nil =>
      simp only [Path.last, hRv, List.append_nil, hQv]
      exact hjoin.trans hq0_eq.symm
    | cons b s =>
      simp only [Path.last, hRv, hQv]
      rw [hgl_app P.verts (b :: s) (List.cons_ne_nil _ _)]; rfl
  have hPin : (pathAppend P Q).IsPathIn G V E := by
    refine ⟨by rw [hRv]; simp [hPne], by rw [hRv]; exact hnd,
      by simp [hRv, pathAppend]; omega,
      fun v hv => by rcases (hmem_iff v).mp hv with h | h; exact hP.2.2.2.1 v h; exact hQ.2.2.2.1 v h,
      ?_⟩
    intro ⟨k, hk⟩
    have hk' : k < P.edges.length + Q.edges.length := by simpa [pathAppend] using hk
    by_cases h1 : k < P.edges.length
    · have hgetE : (pathAppend P Q).edges[k]'hk = P.edges[k]'h1 := by
        simp [pathAppend, List.getElem_append_left h1]
      obtain ⟨hm, hE, hj⟩ := hP.2.2.2.2 ⟨k, h1⟩
      refine ⟨hgetE ▸ hm, hgetE ▸ hE, ?_⟩
      have hdk : (pathAppend P Q).verts.getD k 0 = P.verts.getD k 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [hRv, List.length_append]; omega),
          List.getD_eq_getElem _ _ (by omega)]
        simp [hRv, List.getElem_append_left (show k < P.verts.length by omega)]
      have hdk1 : (pathAppend P Q).verts.getD (k + 1) 0 = P.verts.getD (k + 1) 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [hRv, List.length_append]; omega),
          List.getD_eq_getElem _ _ (by omega)]
        simp [hRv, List.getElem_append_left (show k + 1 < P.verts.length by omega)]
      rw [hdk, hdk1]
      simp only [Fin.getElem_fin] at hj ⊢
      have hfin : (⟨(pathAppend P Q).edges[k]'hk, hgetE ▸ hm⟩ : Fin G.m) = ⟨P.edges[k]'h1, hm⟩ :=
        Fin.ext hgetE
      rw [hfin]; exact hj
    · have hk2 : k - P.edges.length < Q.edges.length := by omega
      have hgetE : (pathAppend P Q).edges[k]'hk = Q.edges[k - P.edges.length]'hk2 := by
        simp [pathAppend, List.getElem_append_right (show P.edges.length ≤ k by omega)]
      obtain ⟨hm, hE, hj⟩ := hQ.2.2.2.2 ⟨k - P.edges.length, hk2⟩
      refine ⟨hgetE ▸ hm, hgetE ▸ hE, ?_⟩
      have hdk : (pathAppend P Q).verts.getD k 0 = Q.verts.getD (k - P.edges.length) 0 := by
        by_cases hke : k = P.edges.length
        · subst hke
          rw [Nat.sub_self, List.getD_eq_getElem _ _ (by rw [hRv, List.length_append]; omega),
            List.getD_eq_getElem _ _ (by omega)]
          have h1' : (P.verts ++ qt)[P.edges.length]'(by rw [List.length_append]; omega) = P.last := by
            rw [List.getElem_append_left (by omega)]
            have : P.edges.length = P.verts.length - 1 := by omega
            simp only [this, path_verts_getElem_last' hPne]
          have h2' : Q.verts[0]'(by omega) = Q.first := path_verts_getElem_zero' hQne
          simpa [hRv, h1', h2'] using hjoin
        · rw [List.getD_eq_getElem _ _ (by rw [hRv, List.length_append]; omega),
            List.getD_eq_getElem _ _ (by omega)]
          have hgt : P.verts.length ≤ k := by omega
          simp only [hRv, List.getElem_append_right hgt, hQv]
          have hidx : k - P.edges.length = (k - P.verts.length) + 1 := by omega
          simp [hidx]
      have hdk1 : (pathAppend P Q).verts.getD (k + 1) 0 = Q.verts.getD (k - P.edges.length + 1) 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [hRv, List.length_append]; omega),
          List.getD_eq_getElem _ _ (by omega)]
        have hgt : P.verts.length ≤ k + 1 := by omega
        simp only [hRv, List.getElem_append_right hgt, hQv]
        have hidx : k - P.edges.length + 1 = (k + 1 - P.verts.length) + 1 := by omega
        simp [hidx]
      rw [hdk, hdk1]
      simp only [Fin.getElem_fin] at hj ⊢
      have hfin : (⟨(pathAppend P Q).edges[k]'hk, hgetE ▸ hm⟩ : Fin G.m) =
          ⟨Q.edges[k - P.edges.length]'hk2, hm⟩ := Fin.ext hgetE
      rw [hfin]; exact hj
  exact ⟨hPin, hfirst, hlast, hmem_iff⟩

/-! ## Elementary zigzag paths for vertical strips -/

@[expose] public def elemStep (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ ((a.1 + 1 = b.1 ∧ a.1 % 2 = a.2 % 2) ∨ (b.1 + 1 = a.1 ∧ b.1 % 2 = a.2 % 2)))

public lemma elemStep_symm {a b : ℕ × ℕ} (h : elemStep a b) : elemStep b a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, by rw [← h1]; exact h2.symm⟩

/-- Vertical zigzag path staying strictly inside columns `{cEven, cEven + 1}` (`cEven % 2 = 0`),
starting at `(rLo, cEven + rLo % 2)` and ending at `(rLo + d, cEven + (rLo + d) % 2)`. -/
private def zigDownFull (cEven rLo : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(rLo, cEven + rLo % 2)]
  | d + 1 =>
    let r := rLo + d
    zigDownFull cEven rLo d ++ [(r + 1, cEven + r % 2), (r + 1, cEven + (r + 1) % 2)]

private lemma zigDownFull_spec (cEven rLo d : ℕ) (heven : cEven % 2 = 0) :
    let cs := zigDownFull cEven rLo d
    cs ≠ [] ∧
    cs.headD (0, 0) = (rLo, cEven + rLo % 2) ∧
    cs.getLastD (0, 0) = (rLo + d, cEven + (rLo + d) % 2) ∧
    cs.Nodup ∧
    (∀ p ∈ cs, rLo ≤ p.1 ∧ p.1 ≤ rLo + d ∧ (p.2 = cEven ∨ p.2 = cEven + 1) ∧
      (p.1 = rLo → p = (rLo, cEven + rLo % 2))) ∧
    ∀ k (hk : k + 1 < cs.length), elemStep (cs[k]'(by omega)) (cs[k + 1]'hk) := by
  induction d with
  | zero =>
    refine ⟨List.cons_ne_nil _ _, rfl, rfl, List.nodup_singleton _, ?_, fun k hk => by simp [zigDownFull] at hk⟩
    intro p hp; simp only [zigDownFull, List.mem_singleton] at hp; subst hp
    exact ⟨le_rfl, le_rfl, by omega, fun _ => rfl⟩
  | succ d ih =>
    rcases ih with ⟨hne, hhd, hgl, hnd, hmem, hstep⟩
    set r := rLo + d
    set tail2 : List (ℕ × ℕ) := [(r + 1, cEven + r % 2), (r + 1, cEven + (r + 1) % 2)]
    have hne_app : zigDownFull cEven rLo d ++ tail2 ≠ [] := by simp [hne]
    have hhd' : (zigDownFull cEven rLo d ++ tail2).headD (0, 0) = (rLo, cEven + rLo % 2) := by
      cases h : zigDownFull cEven rLo d with
      | nil => exact (hne h).elim
      | cons a t => simp only [List.cons_append, List.headD_cons]; rw [h] at hhd; exact hhd
    have hgl' : (zigDownFull cEven rLo d ++ tail2).getLastD (0, 0) = (r + 1, cEven + (r + 1) % 2) := by
      have happ : ∀ l : List (ℕ × ℕ), (l ++ tail2).getLastD (0, 0) = (r + 1, cEven + (r + 1) % 2) := by
        intro l; induction l with
        | nil => rfl
        | cons a t iht =>
          have hne2 : t ++ tail2 ≠ [] := by simp [tail2]
          cases h : t ++ tail2 with
          | nil => exact (hne2 h).elim
          | cons b s =>
            have : ((a :: t) ++ tail2).getLastD (0, 0) = (b :: s).getLastD (0, 0) := by
              rw [List.cons_append, h]; rfl
            rw [this, ← h]; exact iht
      exact happ _
    have hnd' : (zigDownFull cEven rLo d ++ tail2).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd, by simp [tail2, List.nodup_cons]; omega, fun a ha b hb hab => ?_⟩
      subst hab
      have ha' := hmem a ha
      simp only [tail2, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> omega
    have hmem' : ∀ p ∈ zigDownFull cEven rLo d ++ tail2,
        rLo ≤ p.1 ∧ p.1 ≤ rLo + (d + 1) ∧ (p.2 = cEven ∨ p.2 = cEven + 1) ∧
        (p.1 = rLo → p = (rLo, cEven + rLo % 2)) := by
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · have h := hmem p h1; exact ⟨h.1, by omega, h.2.2.1, h.2.2.2⟩
      · simp only [tail2, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl <;> exact ⟨by omega, by omega, by omega, fun h => by omega⟩
    have hstep' : ∀ k (hk : k + 1 < (zigDownFull cEven rLo d ++ tail2).length),
        elemStep ((zigDownFull cEven rLo d ++ tail2)[k]'(by omega))
          ((zigDownFull cEven rLo d ++ tail2)[k + 1]'hk) := by
      intro k hk
      set L := (zigDownFull cEven rLo d).length
      have hLpos : 0 < L := List.length_pos_of_ne_nil hne
      by_cases h1 : k + 1 < L
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact hstep k h1
      · by_cases h1e : k + 1 = L
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hlast_eq : (zigDownFull cEven rLo d)[k]'(by omega) = (r, cEven + r % 2) := by
            have hgl2 : ∀ (l : List (ℕ × ℕ)) (hl : l ≠ []), l.getLastD (0, 0) = l.getLast hl := by
              intro l; induction l with
              | nil => intro h; exact (h rfl).elim
              | cons a t iht => intro _; cases t with | nil => rfl | cons b s => exact iht (List.cons_ne_nil _ _)
            have hk_eq : k = L - 1 := by omega
            have := (List.getLast_eq_getElem hne).symm.trans ((hgl2 _ hne).symm.trans hgl)
            simpa [hk_eq, L, r] using this
          have hsub0 : k + 1 - (zigDownFull cEven rLo d).length = 0 := by omega
          simp only [hlast_eq, hsub0, tail2, List.getElem_cons_zero]
          exact Or.inr ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩
        · have hkL : k = L := by rw [List.length_append] at hk; simp [tail2] at hk; omega
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hs0 : k - (zigDownFull cEven rLo d).length = 0 := by omega
          have hs1 : k + 1 - (zigDownFull cEven rLo d).length = 1 := by omega
          simp only [hs0, hs1, tail2, List.getElem_cons_zero, List.getElem_cons_succ]
          refine Or.inl ⟨rfl, ?_⟩
          rcases Nat.mod_two_eq_zero_or_one r with hr | hr
          · left; omega
          · right; omega
    exact ⟨hne_app, hhd', by dsimp only [zigDownFull]; simpa only [tail2, r, Nat.add_assoc] using hgl', hnd', hmem', hstep'⟩

/-- Lift a valid coordinate list (avoiding corners) into a path in `W.verts` and `W.compassGraph`. -/
public lemma lift_coords_to_compass {G : Graph} {h : ℕ} (hh : 2 ≤ h) (W : Wall G h h)
    (cs : List (ℕ × ℕ)) (c₀ c_end : ℕ × ℕ)
    (hne : cs ≠ []) (hhd : cs.headD (0, 0) = c₀) (hgl : cs.getLastD (0, 0) = c_end)
    (hnd : cs.Nodup)
    (hvalid : ∀ p ∈ cs, p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false)
    (hstep : ∀ k (hk : k + 1 < cs.length), elemStep (cs[k]'(by omega)) (cs[k + 1]'hk)) :
    let vs := cs.map fun c => gridVertex (2 * h) c.1 c.2
    let P_G := W.subdiv.liftElemPath vs
    ∃ P : Path,
      P.verts = P_G.verts ∧
      P.IsPathIn W.compassGraph {v | v < W.compassGraph.n} {e | e < W.compassGraph.m} ∧
      P.first = W.subdiv.vertMap (gridVertex (2 * h) c₀.1 c₀.2) ∧
      P.last = W.subdiv.vertMap (gridVertex (2 * h) c_end.1 c_end.2) ∧
      (∀ x, x ∈ P.verts ↔
        (∃ p ∈ cs, x = W.subdiv.vertMap (gridVertex (2 * h) p.1 p.2)) ∨
        ∃ (k : ℕ) (hk : k + 1 < cs.length),
          x ∈ (W.subdiv.edgePath s(gridVertex (2 * h) (cs[k]'(by omega)).1 (cs[k]'(by omega)).2,
            gridVertex (2 * h) (cs[k + 1]'hk).1 (cs[k + 1]'hk).2)).verts) := by
  intro vs P_G
  have hneV : vs ≠ [] := by simp [vs, hne]
  have hmemV : ∀ u ∈ vs, u ∈ elemWallVerts h h := by
    intro u hu; simp only [vs, List.mem_map] at hu; rcases hu with ⟨p, hp, rfl⟩
    have hv := hvalid p hp; exact gridVertex_mem_elemWallVerts hv.1 hv.2.1 hv.2.2
  have hndV : vs.Nodup := hnd.map_on fun a ha b hb hab => by
    obtain ⟨h1, h2⟩ := gridVertex_inj (hvalid a ha).2.1 (hvalid b hb).2.1 hab
    exact Prod.ext h1 h2
  have hadjV : ∀ i (hi : i + 1 < vs.length),
      (elemWallAdj h h).Adj (vs[i]'(by omega)) (vs[i + 1]'hi) := by
    intro i hi
    have hi' : i + 1 < cs.length := by simpa [vs] using hi
    simp only [vs, List.getElem_map]
    have ha := hvalid _ (List.getElem_mem (by omega : i < cs.length))
    have hb := hvalid _ (List.getElem_mem hi')
    exact ⟨_, _, _, _, rfl, rfl, ha.1, ha.2.1, hb.1, hb.2.1, ha.2.2, hb.2.2, hstep i hi'⟩
  have hspec := W.subdiv.liftElemPath_spec vs hneV hmemV hndV hadjV
  have hP_G_comp : P_G.IsPathIn G W.compassVerts {e | e < G.m} := by
    refine ⟨hspec.1.1, hspec.1.2.1, hspec.1.2.2.1, ?_, hspec.1.2.2.2.2⟩
    intro x hx
    apply W.verts_subset_compassVerts
    rw [hspec.2.2.2.1] at hx
    rcases hx with ⟨u, hu, rfl⟩ | ⟨i, hi, hm⟩
    · exact Or.inl ⟨u, hmemV u hu, rfl⟩
    · exact Or.inr ⟨_, hmemV _ (List.getElem_mem _), _, hmemV _ (List.getElem_mem hi), hadjV i hi, hm⟩
  obtain ⟨P, hPv, hPin⟩ := W.path_to_compassGraph hh hh hP_G_comp
  have hf_eq : P.first = W.subdiv.vertMap (gridVertex (2 * h) c₀.1 c₀.2) := by
    change P.verts.headD 0 = _; rw [hPv]; change P_G.first = _
    rw [hspec.2.1]; congr 1
    have h0 : cs[0]'(List.length_pos_of_ne_nil hne) = c₀ := by
      rcases cs with _ | ⟨a, t⟩
      · exact (hne rfl).elim
      · exact hhd
    simp only [vs, List.getElem_map, h0]
  have hl_eq : P.last = W.subdiv.vertMap (gridVertex (2 * h) c_end.1 c_end.2) := by
    change P.verts.getLastD 0 = _; rw [hPv]; change P_G.last = _
    rw [hspec.2.2.1]; congr 1
    have hgl_eq : ∀ (l : List (ℕ × ℕ)) (hl : l ≠ []), l.getLastD (0, 0) = l.getLast hl := by
      intro l; induction l with
      | nil => intro h; exact (h rfl).elim
      | cons a t iht => intro _; cases t with | nil => rfl | cons b s => exact iht (List.cons_ne_nil _ _)
    have hl' : cs[cs.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = c_end := by
      rw [← List.getLast_eq_getElem hne, ← hgl_eq cs hne]; exact hgl
    simp only [vs, List.length_map, List.getElem_map, hl']
  refine ⟨P, hPv, hPin, hf_eq, hl_eq, fun x => ?_⟩
  rw [hPv, hspec.2.2.2.1]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨i, hi, hm⟩)
    · simp only [vs, List.mem_map] at hu; rcases hu with ⟨p, hp, rfl⟩
      exact Or.inl ⟨p, hp, rfl⟩
    · have hi' : i + 1 < cs.length := by simpa [vs] using hi
      exact Or.inr ⟨i, hi', by simpa [vs] using hm⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨i, hi, hm⟩)
    · exact Or.inl ⟨gridVertex (2 * h) p.1 p.2, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
    · exact Or.inr ⟨i, by simpa [vs] using hi, by simpa [vs] using hm⟩

/-! ## Grounding of wall layers in an vortex-free disk rendition of the compass -/

public section

/-- In an vortex-free disk rendition `R` of `B.compassSociety` (odd `h × h` wall `B`), no single
cell can contain four top-row branch vertices of layer `ℓ` with distinct middle parities. -/
theorem Wall.four_top_branch_not_single_cell {G : Graph} {h ℓ j₀ j₁ j₂ j₃ : ℕ}
    (hodd : Odd h) (hl1 : 1 ≤ ℓ) (hl : 2 * ℓ + 2 < h)
    (hj0 : 2 * ℓ + 1 ≤ j₀) (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hj3 : j₃ ≤ 2 * (h - 1 - ℓ) - 1) (hpar : j₁ % 2 ≠ j₂ % 2)
    (B : Wall G h h) {R : Rendition} (hR : R.IsRendition B.compassSociety) (hOrd : R.IsOrdinary)
    {c : Cell} (hc : c ∈ R.cells)
    (hv0 : B.subdiv.vertMap (gridVertex (2 * h) ℓ j₀) ∈ c.verts)
    (hv1 : B.subdiv.vertMap (gridVertex (2 * h) ℓ j₁) ∈ c.verts)
    (hv2 : B.subdiv.vertMap (gridVertex (2 * h) ℓ j₂) ∈ c.verts)
    (hv3 : B.subdiv.vertMap (gridVertex (2 * h) ℓ j₃) ∈ c.verts) : False := by
  classical
  have hh2 : 2 ≤ h := by omega
  obtain ⟨Ps, hPs_in, hf0, hf1, hf2, hf3, hlast, hdisj⟩ :=
    B.four_disjoint_paths_from_layer_top hodd hl1 hl hj0 h01 h12 h23 hj3 hpar
  -- Lift each of the 4 paths into `B.compassGraph`.
  have hlift : ∀ k : Fin 4, ∃ Q : Path, Q.verts = (Ps k).verts ∧
      Q.IsPathIn B.compassGraph {v | v < B.compassGraph.n} {e | e < B.compassGraph.m} := by
    intro k
    have hP := hPs_in k
    exact B.path_to_compassGraph hh2 hh2
      ⟨hP.1, hP.2.1, hP.2.2.1, fun v hv => B.verts_subset_compassVerts (hP.2.2.2.1 v hv), hP.2.2.2.2⟩
  choose Qs hQv hQ_in using hlift
  have hsite_node : ∀ v ∈ B.cornerList, R.map.IsNode v := by
    intro v hv
    obtain ⟨_, x, _, pos, _, _, hlab⟩ := hR.outer_appears
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
    exact ⟨R.map.faceStep^[pos ⟨i, hi⟩] x, hlab ⟨i, hi⟩⟩
  rcases List.mem_iff_getElem.mp hc with ⟨ic, hic, rfl⟩
  -- For each `k : Fin 4`, the first node along `Qs k` is a terminal of `R.cells[ic]`.
  have hport_on : ∀ k : Fin 4, ∃ w ∈ (Qs k).verts, w ∈ R.cells[ic].ports := by
    intro k
    have hQk := hQ_in k
    have hne := hQk.1
    have hfirst_c : (Qs k).verts[0]'(List.length_pos_of_ne_nil hne) ∈ R.cells[ic].verts := by
      have h0 : (Qs k).verts[0]'(List.length_pos_of_ne_nil hne) = (Ps k).first := by
        rw [path_verts_getElem_zero' hne]; change (Qs k).verts.headD 0 = _; rw [hQv k]; rfl
      rw [h0]; fin_cases k
      · change (Ps 0).first ∈ _; rw [hf0]; exact hv0
      · change (Ps 1).first ∈ _; rw [hf1]; exact hv1
      · change (Ps 2).first ∈ _; rw [hf2]; exact hv2
      · change (Ps 3).first ∈ _; rw [hf3]; exact hv3
    have hex_node : ∃ t, ∃ ht : t < (Qs k).verts.length, R.map.IsNode ((Qs k).verts[t]'ht) := by
      refine ⟨(Qs k).verts.length - 1, by have := List.length_pos_of_ne_nil hne; omega, ?_⟩
      have hl_eq : (Qs k).verts[(Qs k).verts.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) =
          (Ps k).last := by
        rw [path_verts_getElem_last' hne]; change (Qs k).verts.getLastD 0 = _; rw [hQv k]; rfl
      rw [hl_eq]; exact hsite_node _ (hlast k)
    let t := Nat.find hex_node
    have ht_spec := Nat.find_spec hex_node
    have ht_lt : t < (Qs k).verts.length := ht_spec.1
    have ht_min : ∀ j < t, ∀ hj : j < (Qs k).verts.length, ¬ R.map.IsNode ((Qs k).verts[j]'hj) := by
      intro j hj hjl hnj
      exact Nat.find_min hex_node hj ⟨hjl, hnj⟩
    have hin_c : ∀ j (hj : j ≤ t), (Qs k).verts[j]'(by omega) ∈ R.cells[ic].verts := by
      intro j
      induction j with
      | zero => intro _; exact hfirst_c
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hnn := ht_min j (by omega) (by omega)
        have hjE : j < (Qs k).edges.length := by have := hQk.2.2.1; omega
        obtain ⟨hm, _, hjoins⟩ := hQk.2.2.2.2 ⟨j, hjE⟩
        let i_e := Rendition.cellOfEdge hR hm
        have hends := hR.edge_ends_in_cell (List.getElem_mem i_e.2) (Rendition.cellOfEdge_mem hR hm)
        have hdk : (Qs k).verts.getD j 0 = (Qs k).verts[j]'(by omega) :=
          List.getD_eq_getElem _ _ (by omega)
        have hdk1 : (Qs k).verts.getD (j + 1) 0 = (Qs k).verts[j + 1]'(by omega) :=
          List.getD_eq_getElem _ _ (by omega)
        rw [hdk, hdk1] at hjoins
        have hboth : (Qs k).verts[j]'(by omega) ∈ R.cells[i_e].verts ∧
            (Qs k).verts[j + 1]'(by omega) ∈ R.cells[i_e].verts := by
          rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ hends.2.1, h2 ▸ hends.2.2⟩
          · exact ⟨h2 ▸ hends.2.2, h1 ▸ hends.2.1⟩
        have hieq : i_e = ⟨ic, hic⟩ := by
          by_contra hne_i
          exact hnn (hR.shared_vert_is_node hne_i hboth.1 hprev)
        simpa [hieq] using hboth.2
    exact ⟨(Qs k).verts[t]'ht_spec.1, List.getElem_mem ht_spec.1,
      hR.node_in_cell_is_port (List.getElem_mem hic) (hin_c t le_rfl) ht_spec.2⟩
  choose ws hws_mem hws_port using hport_on
  have hws_inj : Function.Injective ws := by
    intro a b hab
    by_contra hne
    have h1 : ws a ∈ (Ps a).verts := by rw [← hQv a]; exact hws_mem a
    have h2 : ws a ∈ (Ps b).verts := by rw [hab, ← hQv b]; exact hws_mem b
    exact Set.disjoint_left.mp (hdisj hne) h1 h2
  have hsub : (Finset.univ.image ws) ⊆ R.cells[ic].ports.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact List.mem_toFinset.mpr (hws_port k)
  have h4 : 4 ≤ R.cells[ic].ports.length := calc
    4 = (Finset.univ : Finset (Fin 4)).card := by simp
    _ = (Finset.univ.image ws).card := (Finset.card_image_of_injective _ hws_inj).symm
    _ ≤ R.cells[ic].ports.toFinset.card := Finset.card_le_card hsub
    _ ≤ R.cells[ic].ports.length := List.toFinset_card_le _
  have hle3 := hOrd R.cells[ic] (List.getElem_mem hic)
  omega

/-- Every layer `ℓ` (`1 ≤ ℓ`, `2 * ℓ + 3 < h`) of an odd flat `h × h` wall `B`, lifted to
`B.compassGraph`, is grounded in any vortex-free disk rendition `R` of `B.compassSociety`. -/
theorem Wall.layer_grounded {G : Graph} {h ℓ : ℕ} (hodd : Odd h) (hl1 : 1 ≤ ℓ)
    (hl : 2 * ℓ + 3 < h) (B : Wall G h h) {R : Rendition}
    (hR : R.IsRendition B.compassSociety) (hOrd : R.IsOrdinary)
    {C : Cycle} (hCv : C.verts = (B.layerCycle ℓ).verts) (hC : C.IsCycleIn B.compassGraph) :
    Rendition.IsGrounded B.compassSociety R C := by
  have hl2 : 2 * ℓ + 2 < h := by omega
  refine ⟨hC, fun _ _ c hc _ => hOrd c hc, ?_⟩
  by_contra hnot
  push Not at hnot
  -- Pick the cell `i₀` owning edge `0` of `C`; every edge of `C` must lie in `i₀`.
  have hEpos : 0 < C.edges.length := by rw [hC.2.1]; exact hC.1
  have he0_lt : C.edges[0]'hEpos < B.compassGraph.m := (hC.2.2.2.2.2 ⟨0, hEpos⟩).1
  let i₀ := Rendition.cellOfEdge hR he0_lt
  have hall_i0 : ∀ v ∈ C.verts, v ∈ R.cells[i₀].verts := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    have hkE : k < C.edges.length := hC.2.1.symm ▸ hk
    have hke_lt : C.edges[k]'hkE < B.compassGraph.m := (hC.2.2.2.2.2 ⟨k, hkE⟩).1
    let ik := Rendition.cellOfEdge hR hke_lt
    have hik : ik = i₀ := by
      by_contra hne
      exact hnot i₀ ik (Ne.symm hne) ⟨C.edges[0]'hEpos, List.getElem_mem hEpos, Rendition.cellOfEdge_mem hR he0_lt⟩
        (C.edges[k]'hkE) (List.getElem_mem hkE) (Rendition.cellOfEdge_mem hR hke_lt)
    have hmem_k : C.edges[k]'hkE ∈ R.cells[i₀].edges := by
      have h1 : C.edges[k]'hkE ∈ R.cells[ik].edges := Rendition.cellOfEdge_mem hR hke_lt
      exact congrArg (fun idx : Fin R.cells.length => C.edges[k]'hkE ∈ R.cells[idx].edges) hik |>.mp h1
    have hends := hR.edge_ends_in_cell (List.getElem_mem i₀.2) hmem_k
    have hjoins := (hC.2.2.2.2.2 ⟨k, hkE⟩).2
    have hdk : C.verts.getD k 0 = C.verts[k]'hk := List.getD_eq_getElem _ _ hk
    rw [hdk] at hjoins
    rcases hjoins with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ hends.2.1
    · exact h2 ▸ hends.2.2
  have hmem_top : ∀ j, 2 * ℓ + 1 ≤ j → j ≤ 2 * (h - 1 - ℓ) - 1 →
      B.subdiv.vertMap (gridVertex (2 * h) ℓ j) ∈ C.verts := by
    intro j hj1 hj2
    rw [hCv, (B.layerCycle_spec hodd hl2).2.1]
    left
    refine ⟨gridVertex (2 * h) ℓ j, ?_, rfl⟩
    simp only [elemWallLayerVerts, List.mem_map, elemWallLayerCoords, List.mem_append, List.mem_range]
    exact ⟨(ℓ, j), Or.inl (Or.inl (Or.inl ⟨j - (2 * ℓ + ℓ % 2), by omega, by congr 1; omega⟩)), rfl⟩
  exact B.four_top_branch_not_single_cell hodd hl1 hl2 (le_refl _) (by omega) (by omega) (by omega)
    (by omega) (by omega) hR hOrd (List.getElem_mem i₀.2)
    (hall_i0 _ (hmem_top (2 * ℓ + 1) (by omega) (by omega)))
    (hall_i0 _ (hmem_top (2 * ℓ + 2) (by omega) (by omega)))
    (hall_i0 _ (hmem_top (2 * ℓ + 3) (by omega) (by omega)))
    (hall_i0 _ (hmem_top (2 * ℓ + 4) (by omega) (by omega)))

end

/-! ## Ordering of top-row branch vertices and side propagation along paths -/

private lemma idxOf_lt_of_append_nodup {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {a b : α}
    (hnd : (l₁ ++ l₂).Nodup) (ha : a ∈ l₁) (hb : b ∈ l₂) :
    (l₁ ++ l₂).idxOf a < (l₁ ++ l₂).idxOf b := by
  have h1 : (l₁ ++ l₂).idxOf a = l₁.idxOf a := List.idxOf_append_of_mem ha
  have hna : b ∉ l₁ := fun hb1 => (List.nodup_append.mp hnd).2.2 b hb1 b hb rfl
  have h2 : (l₁ ++ l₂).idxOf b = l₁.length + l₂.idxOf b := List.idxOf_append_of_notMem hna
  have hlt : l₁.idxOf a < l₁.length := List.idxOf_lt_length_iff.mpr ha
  omega

/-- Along `(B.layerCycle ℓ).verts`, the top-row branch vertices `vertMap (ℓ, j)` for
`2 * ℓ + 1 ≤ j ≤ 2 * (h - 1 - ℓ) - 1` appear in strictly increasing index order. -/
public lemma layerCycle_top_idxOf_mono {G : Graph} {h ℓ : ℕ} (hodd : Odd h) (hl : 2 * ℓ + 2 < h)
    (B : Wall G h h) {j₁ j₂ : ℕ}
    (hj1 : 2 * ℓ + 1 ≤ j₁) (h12 : j₁ < j₂) (hj2 : j₂ ≤ 2 * (h - 1 - ℓ) - 1) :
    (B.layerCycle ℓ).verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ j₁)) <
      (B.layerCycle ℓ).verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ j₂)) := by
  let vs := elemWallLayerVerts h ℓ
  have hvs_len : vs.length = 8 * (h - 1 - 2 * ℓ) - 2 := by
    simp [vs, elemWallLayerVerts, elemWallLayerCoords_length hl]
  let k₁ := j₁ - (2 * ℓ + ℓ % 2)
  let k₂ := j₂ - (2 * ℓ + ℓ % 2)
  have hk1_lt : k₁ < k₂ := by omega
  have hk2_lt : k₂ < vs.length := by omega
  have hvs_top : ∀ k (hk : k < 2 * (h - 1 - ℓ) - 2 * ℓ + 1),
      vs[k]'(by omega) = gridVertex (2 * h) ℓ (2 * ℓ + ℓ % 2 + k) := by
    intro k hk
    have hcs_top : (elemWallLayerCoords h ℓ)[k]'(by rw [elemWallLayerCoords_length hl]; omega) =
        (ℓ, 2 * ℓ + ℓ % 2 + k) := by
      unfold elemWallLayerCoords
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]
      simp
    simp only [vs, elemWallLayerVerts, List.getElem_map, hcs_top]
  have hv1_eq : vs[k₁]'(by omega) = gridVertex (2 * h) ℓ j₁ := by
    have := hvs_top k₁ (by omega); simpa [k₁, show 2 * ℓ + ℓ % 2 + (j₁ - (2 * ℓ + ℓ % 2)) = j₁ by omega] using this
  have hv2_eq : vs[k₂]'hk2_lt = gridVertex (2 * h) ℓ j₂ := by
    have := hvs_top k₂ (by omega); simpa [k₂, show 2 * ℓ + ℓ % 2 + (j₂ - (2 * ℓ + ℓ % 2)) = j₂ by omega] using this
  let seg (i : Fin vs.length) : Path :=
    B.subdiv.orientEdgePath vs[i.1] (vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ (Fin.pos i)))
  have hverts_eq : (B.layerCycle ℓ).verts =
      (List.finRange vs.length).flatMap (fun i => (seg i).verts.dropLast) := rfl
  have hsplit : List.finRange vs.length =
      (List.finRange vs.length).take k₂ ++ (List.finRange vs.length).drop k₂ :=
    (List.take_append_drop k₂ _).symm
  have hnd : (B.layerCycle ℓ).verts.Nodup := (B.layerCycle_spec hodd hl).1.2.2.1
  have hseg_first : ∀ i : Fin vs.length, B.subdiv.vertMap vs[i.1] ∈ (seg i).verts.dropLast := by
    intro i
    have hspec := B.subdiv.orientEdgePath_spec
      (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem i.2))
      (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem (Nat.mod_lt _ (Fin.pos i))))
      (elemWallLayerVerts_adj hodd hl i.1 i.2)
    have hlen : 2 ≤ (seg i).verts.length := by
      have h1 := hspec.2.2.2.1; have h2 := hspec.1.2.2.1; dsimp [seg] at *; omega
    have hdl : 0 < (seg i).verts.dropLast.length := by rw [List.length_dropLast]; omega
    have h0 : (seg i).verts.dropLast[0]'hdl = (seg i).first := by
      rw [List.getElem_dropLast]; exact path_verts_getElem_zero' hspec.1.1
    rw [← hspec.2.1, ← h0]
    exact List.getElem_mem hdl
  have hmem1 : B.subdiv.vertMap (gridVertex (2 * h) ℓ j₁) ∈
      ((List.finRange vs.length).take k₂).flatMap (fun i => (seg i).verts.dropLast) := by
    rw [List.mem_flatMap]
    refine ⟨⟨k₁, by omega⟩, ?_, ?_⟩
    · rw [List.mem_iff_getElem]
      exact ⟨k₁, by simp; omega, by simp⟩
    · rw [← hv1_eq]; exact hseg_first ⟨k₁, by omega⟩
  have hmem2 : B.subdiv.vertMap (gridVertex (2 * h) ℓ j₂) ∈
      ((List.finRange vs.length).drop k₂).flatMap (fun i => (seg i).verts.dropLast) := by
    rw [List.mem_flatMap]
    refine ⟨⟨k₂, hk2_lt⟩, ?_, ?_⟩
    · rw [List.mem_iff_getElem]
      exact ⟨0, by simp; omega, by simp⟩
    · rw [← hv2_eq]; exact hseg_first ⟨k₂, hk2_lt⟩
  rw [hverts_eq, hsplit, List.flatMap_append] at hnd ⊢
  exact idxOf_lt_of_append_nodup hnd hmem1 hmem2

/-- On top row `ℓ` (`1 ≤ ℓ`, `2 * ℓ + 2 < h`), any four consecutive branch vertices
`(ℓ, a), …, (ℓ, a + 3)` span at least one node of `R.map` along `C`. -/
public lemma top_row_segment_has_node {G : Graph} {h ℓ a : ℕ}
    (hodd : Odd h) (hl1 : 1 ≤ ℓ) (hl : 2 * ℓ + 2 < h)
    (ha1 : 2 * ℓ + 1 ≤ a) (ha2 : a + 3 ≤ 2 * (h - 1 - ℓ) - 1)
    (B : Wall G h h) {R : Rendition} (hR : R.IsRendition B.compassSociety) (hOrd : R.IsOrdinary)
    {C : Cycle} (hCv : C.verts = (B.layerCycle ℓ).verts) (hC : C.IsCycleIn B.compassGraph) :
    ∃ k : ℕ, ∃ hk : k < C.verts.length,
      C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ a)) ≤ k ∧
      k ≤ C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ (a + 3))) ∧
      R.map.IsNode (C.verts[k]'hk) := by
  have hmem_top : ∀ j, 2 * ℓ + 1 ≤ j → j ≤ 2 * (h - 1 - ℓ) - 1 →
      B.subdiv.vertMap (gridVertex (2 * h) ℓ j) ∈ C.verts := by
    intro j hj1 hj2
    rw [hCv, (B.layerCycle_spec hodd hl).2.1]
    left; refine ⟨gridVertex (2 * h) ℓ j, ?_, rfl⟩
    simp only [elemWallLayerVerts, List.mem_map, elemWallLayerCoords, List.mem_append, List.mem_range]
    exact ⟨(ℓ, j), Or.inl (Or.inl (Or.inl ⟨j - (2 * ℓ + ℓ % 2), by omega, by congr 1; omega⟩)), rfl⟩
  let p (j : ℕ) := C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ j))
  have hp_mono : ∀ {j₁ j₂}, 2 * ℓ + 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ 2 * (h - 1 - ℓ) - 1 → p j₁ < p j₂ := by
    intro j₁ j₂ h1 h12 h2; dsimp only [p]; rw [hCv]
    exact layerCycle_top_idxOf_mono hodd hl B h1 h12 h2
  have hp01 : p a < p (a + 1) := hp_mono ha1 (by omega) (by omega)
  have hp12 : p (a + 1) < p (a + 2) := hp_mono (by omega) (by omega) (by omega)
  have hp23 : p (a + 2) < p (a + 3) := hp_mono (by omega) (by omega) ha2
  have hp3_lt : p (a + 3) < C.verts.length :=
    List.idxOf_lt_length_iff.mpr (hmem_top (a + 3) (by omega) ha2)
  by_contra hno
  push Not at hno
  -- No vertex at index `k ∈ [p a, p (a + 3)]` is a node, so all edges in `cycleSubpath C (p a) (p (a + 3))`
  -- lie in the SAME single cell `i₀`!
  set P := cycleSubpath C (p a) (p (a + 3))
  have hsub := cycleSubpath_spec hC (by omega : p a ≤ p (a + 3)) hp3_lt
  dsimp only at hsub
  change P.IsPathIn B.compassGraph {v | v < B.compassGraph.n} {e | e < B.compassGraph.m} ∧
      P.verts.length = p (a + 3) - p a + 1 ∧
      P.first = C.verts[p a]'(by omega) ∧ P.last = C.verts[p (a + 3)]'hp3_lt ∧
      (∀ k (hk : k < P.verts.length), P.verts[k]'hk = C.verts[p a + k]'(by simp [P, cycleSubpath] at hk; omega)) ∧
      (∀ v, v ∈ P.verts ↔ ∃ k, p a ≤ k ∧ k ≤ p (a + 3) ∧ ∃ hk : k < C.verts.length, C.verts[k]'hk = v) at hsub
  have hEpos : 0 < P.edges.length := by have := hsub.1.2.2.1; have := hsub.2.1; omega
  have he0_lt : P.edges[0]'hEpos < B.compassGraph.m := (hsub.1.2.2.2.2 ⟨0, hEpos⟩).1
  let i₀ := Rendition.cellOfEdge hR he0_lt
  have hall : ∀ t (ht : t < P.verts.length), P.verts[t]'ht ∈ R.cells[i₀].verts := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hends := hR.edge_ends_in_cell (List.getElem_mem i₀.2) (Rendition.cellOfEdge_mem hR he0_lt)
      have hjoins := (hsub.1.2.2.2.2 ⟨0, hEpos⟩).2.2
      rw [List.getD_eq_getElem _ _ ht] at hjoins
      rcases hjoins with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 ▸ hends.2.1
      · exact h2 ▸ hends.2.2
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have htE : t < P.edges.length := by have := hsub.1.2.2.1; omega
      obtain ⟨hm, _, hjoins⟩ := hsub.1.2.2.2.2 ⟨t, htE⟩
      let ie := Rendition.cellOfEdge hR hm
      have hends := hR.edge_ends_in_cell (List.getElem_mem ie.2) (Rendition.cellOfEdge_mem hR hm)
      rw [List.getD_eq_getElem _ _ (by omega : t < P.verts.length),
          List.getD_eq_getElem _ _ ht] at hjoins
      have hboth : P.verts[t]'(by omega) ∈ R.cells[ie].verts ∧ P.verts[t + 1]'ht ∈ R.cells[ie].verts := by
        rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hends.2.1, h2 ▸ hends.2.2⟩
        · exact ⟨h2 ▸ hends.2.2, h1 ▸ hends.2.1⟩
      have hnn : ¬ R.map.IsNode (P.verts[t]'(by omega)) := by
        rw [hsub.2.2.2.2.1 t (by omega)]
        have hPlen : P.verts.length = p (a + 3) - p a + 1 := hsub.2.1
        have hpa : p a = C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ a)) := rfl
        have hpa3 : p (a + 3) = C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ (a + 3))) := rfl
        exact hno (p a + t) (by omega) (by omega) (by omega)
      have hie : ie = i₀ := by
        by_contra hne; exact hnn (hR.shared_vert_is_node hne hboth.1 hprev)
      simpa [hie] using hboth.2
  have hmem_c : ∀ j, a ≤ j → j ≤ a + 3 → B.subdiv.vertMap (gridVertex (2 * h) ℓ j) ∈ R.cells[i₀].verts := by
    intro j hj1 hj2
    have hge : p a ≤ p j := by
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hp_mono ha1 hlt (by omega))
    have hle : p j ≤ p (a + 3) := by
      rcases eq_or_lt_of_le hj2 with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hp_mono (by omega) hlt ha2)
    have hm : B.subdiv.vertMap (gridVertex (2 * h) ℓ j) ∈ P.verts :=
      (hsub.2.2.2.2.2 _).mpr ⟨p j, hge, hle, List.idxOf_lt_length_iff.mpr (hmem_top j (by omega) (by omega)),
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem_top j (by omega) (by omega)))⟩
    rcases List.mem_iff_getElem.mp hm with ⟨t, ht, ht_eq⟩
    exact ht_eq ▸ hall t ht
  exact B.four_top_branch_not_single_cell hodd hl1 hl ha1 (by omega) (by omega) (by omega) ha2
    (by omega) hR hOrd (List.getElem_mem i₀.2)
    (hmem_c a (by omega) (by omega))
    (hmem_c (a + 1) (by omega) (by omega))
    (hmem_c (a + 2) (by omega) (by omega))
    (hmem_c (a + 3) (by omega) (by omega))

/-- Along any path `P` whose internal vertices avoid `T.trackNodes Γ`, every edge of `P` lies in a
cell whose shrunk face is on the same side of `Γ`. -/
public lemma path_edges_same_side {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (arcChoice : Fin R.cells.length → Bool)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hinner : ∀ v ∈ P.inner, v ∉ T.trackNodes Γ)
    {i j : ℕ} (hi : i < P.edges.length) (hj : j < P.edges.length) :
    T.map.SameFaceSide Γ
      (T.shrunkFace arcChoice (Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨i, hi⟩).1))
      (T.shrunkFace arcChoice (Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨j, hj⟩).1)) := by
  have hstep : ∀ k (hk : k + 1 < P.edges.length),
      T.map.SameFaceSide Γ
        (T.shrunkFace arcChoice (Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨k, by omega⟩).1))
        (T.shrunkFace arcChoice (Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨k + 1, hk⟩).1)) := by
    intro k hk
    let c1 := Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨k, by omega⟩).1
    let c2 := Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨k + 1, hk⟩).1
    by_cases hcc : c1 = c2
    · change T.map.SameFaceSide Γ (T.shrunkFace arcChoice c1) (T.shrunkFace arcChoice c2)
      rw [hcc]; exact .refl _
    · have hEL := hP.2.2.1
      have hvk_in : P.verts[k + 1]'(by omega) ∈ P.inner := by
        unfold Path.inner; rw [List.mem_iff_getElem]
        refine ⟨k, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]
      have h1 := hR.edge_ends_in_cell (List.getElem_mem c1.2) (Rendition.cellOfEdge_mem hR (hP.2.2.2.2 ⟨k, by omega⟩).1)
      have h2 := hR.edge_ends_in_cell (List.getElem_mem c2.2) (Rendition.cellOfEdge_mem hR (hP.2.2.2.2 ⟨k + 1, hk⟩).1)
      have hj1 := (hP.2.2.2.2 ⟨k, by omega⟩).2.2
      have hj2 := (hP.2.2.2.2 ⟨k + 1, hk⟩).2.2
      rw [List.getD_eq_getElem _ _ (by omega : k + 1 < P.verts.length)] at hj1 hj2
      have hvc1 : P.verts[k + 1]'(by omega) ∈ R.cells[c1].verts := by
        rcases hj1 with ⟨_, h⟩ | ⟨h, _⟩; exact h ▸ h1.2.2; exact h ▸ h1.2.1
      have hvc2 : P.verts[k + 1]'(by omega) ∈ R.cells[c2].verts := by
        rcases hj2 with ⟨h, _⟩ | ⟨_, h⟩; exact h ▸ h2.2.1; exact h ▸ h2.2.2
      have hnode : R.map.IsNode (P.verts[k + 1]'(by omega)) :=
        hR.shared_vert_is_node hcc hvc1 hvc2
      obtain ⟨z, hlz⟩ := (T.isNode_iff _).mpr hnode
      have hs1 := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓ
        (hR.node_in_cell_is_port (List.getElem_mem c1.2) hvc1 hnode) (hinner _ hvk_in) hlz
      have hs2 := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓ
        (hR.node_in_cell_is_port (List.getElem_mem c2.2) hvc2 hnode) (hinner _ hvk_in) hlz
      exact Relation.EqvGen.trans _ z _ hs1 hs2.symm
  have hfrom0 : ∀ m (hm : m < P.edges.length),
      T.map.SameFaceSide Γ
        (T.shrunkFace arcChoice (Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨0, by omega⟩).1))
        (T.shrunkFace arcChoice (Rendition.cellOfEdge hR (hP.2.2.2.2 ⟨m, hm⟩).1)) := by
    intro m
    induction m with
    | zero => intro _; exact .refl _
    | succ m ih => intro hm; exact Relation.EqvGen.trans _ _ _ (ih (by omega)) (hstep m hm)
  exact Relation.EqvGen.trans _ _ _ (hfrom0 i hi).symm (hfrom0 j hj)

/-- If a path `P` (`P.edges ≠ []`) has internal vertices avoiding `T.trackNodes Γ`, and some vertex
`x ∈ P.verts` is a non-track node with flag `z` on the `f_side`-side, then every edge of `P` lies in
a cell on the `f_side`-side. -/
public lemma path_edges_on_side_of_node {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (arcChoice : Fin R.cells.length → Bool)
    {f_side : Fin T.map.F}
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hPne : P.edges ≠ [])
    (hinner : ∀ v ∈ P.inner, v ∉ T.trackNodes Γ)
    {x : ℕ} (hxP : x ∈ P.verts) (hx_nt : x ∉ T.trackNodes Γ)
    {z : Fin T.map.F} (hlz : T.map.lab z = some x) (hzs : T.map.SameFaceSide Γ f_side z) :
    ∀ e ∈ P.edges, ∃ he : e < S.graph.m,
      T.map.SameFaceSide Γ f_side (T.shrunkFace arcChoice (Rendition.cellOfEdge hR he)) := by
  have hEL := hP.2.2.1
  have hEpos : 0 < P.edges.length := List.length_pos_of_ne_nil hPne
  -- Find an edge index `k₀ < P.edges.length` incident to `x`.
  rcases List.mem_iff_getElem.mp hxP with ⟨t, ht, rfl⟩
  have hex_inc : ∃ k₀ : Fin P.edges.length,
      P.verts[t]'ht ∈ R.cells[Rendition.cellOfEdge hR (hP.2.2.2.2 k₀).1].verts := by
    by_cases hlt : t < P.edges.length
    · refine ⟨⟨t, hlt⟩, ?_⟩
      have hends := hR.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR (hP.2.2.2.2 ⟨t, hlt⟩).1)
      have hj := (hP.2.2.2.2 ⟨t, hlt⟩).2.2
      rw [List.getD_eq_getElem _ _ ht] at hj
      rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hends.2.1; exact h2 ▸ hends.2.2
    · have ht1 : t - 1 < P.edges.length := by omega
      refine ⟨⟨t - 1, ht1⟩, ?_⟩
      have hends := hR.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR (hP.2.2.2.2 ⟨t - 1, ht1⟩).1)
      have hj := (hP.2.2.2.2 ⟨t - 1, ht1⟩).2.2
      have heq : t - 1 + 1 = t := by omega
      rw [heq, List.getD_eq_getElem _ _ ht] at hj
      rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hends.2.2; exact h1 ▸ hends.2.1
  obtain ⟨k₀, hk0_v⟩ := hex_inc
  have hnode : R.map.IsNode (P.verts[t]'ht) := (T.isNode_iff _).mp ⟨z, hlz⟩
  have hk0_side : T.map.SameFaceSide Γ f_side
      (T.shrunkFace arcChoice (Rendition.cellOfEdge hR (hP.2.2.2.2 k₀).1)) :=
    Relation.EqvGen.trans _ z _ hzs
      (T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓ
        (hR.node_in_cell_is_port (List.getElem_mem _) hk0_v hnode) hx_nt hlz).symm
  intro e he
  rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
  exact ⟨(hP.2.2.2.2 ⟨j, hj⟩).1,
    Relation.EqvGen.trans _ _ _ hk0_side (path_edges_same_side hR hCyl T hΓ arcChoice hP hinner k₀.2 hj)⟩

/-- If `P` (`P.edges ≠ []`) has `P.inner` disjoint from `T.trackNodes Γ`, and a path `Q` completely
avoiding `T.trackNodes Γ` connects a node `w` on `f_side` to a vertex `q ∈ P.inner`, then every
edge of `P` lies in a cell on `f_side`. -/
public lemma path_edges_on_side_of_connecting_path {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (arcChoice : Fin R.cells.length → Bool)
    {f_side : Fin T.map.F}
    {P Q : Path}
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}) (hPne : P.edges ≠ [])
    (hPinner : ∀ v ∈ P.inner, v ∉ T.trackNodes Γ)
    (hQ : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ_nt : ∀ v ∈ Q.verts, v ∉ T.trackNodes Γ)
    {z_w : Fin T.map.F} (hlw : T.map.lab z_w = some Q.first) (hws : T.map.SameFaceSide Γ f_side z_w)
    (hqP : Q.last ∈ P.inner) :
    ∀ e ∈ P.edges, ∃ he : e < S.graph.m,
      T.map.SameFaceSide Γ f_side (T.shrunkFace arcChoice (Rendition.cellOfEdge hR he)) := by
  have hEL := hP.2.2.1
  have hEpos : 0 < P.edges.length := List.length_pos_of_ne_nil hPne
  have hqP_v : Q.last ∈ P.verts :=
    List.mem_of_mem_tail (List.dropLast_subset _ hqP)
  have hQf_mem : Q.first ∈ Q.verts := by rw [← path_verts_getElem_zero' hQ.1]; exact List.getElem_mem _
  have hQl_mem : Q.last ∈ Q.verts := by rw [← path_verts_getElem_last' hQ.1]; exact List.getElem_mem _
  by_cases hQ0 : Q.edges = []
  · have hlen1 : Q.verts.length = 1 := by have := hQ.2.2.1; rw [hQ0] at this; simpa using this.symm
    have hfl : Q.first = Q.last := by
      rcases Q with ⟨vs, es⟩
      rcases vs with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> simp at hlen1
      rfl
    exact path_edges_on_side_of_node hR hCyl T hΓ arcChoice hP hPne hPinner
      (hfl ▸ hqP_v) (hQ_nt _ hQf_mem) hlw hws
  · have hQ_inner : ∀ v ∈ Q.inner, v ∉ T.trackNodes Γ := fun v hv =>
      hQ_nt v (List.mem_of_mem_tail (List.dropLast_subset _ hv))
    have hQ_side := path_edges_on_side_of_node hR hCyl T hΓ arcChoice hQ hQ0 hQ_inner
      hQf_mem (hQ_nt _ hQf_mem) hlw hws
    -- Last edge of `Q` is incident to `Q.last` and on `f_side`.
    have hQpos : 0 < Q.edges.length := List.length_pos_of_ne_nil hQ0
    have hQlast_e := hQ_side (Q.edges[Q.edges.length - 1]'(by omega)) (List.getElem_mem _)
    obtain ⟨hmQ, hQlast_side⟩ := hQlast_e
    let cQ := Rendition.cellOfEdge hR hmQ
    have hq_in_cQ : Q.last ∈ R.cells[cQ].verts := by
      have hends := hR.edge_ends_in_cell (List.getElem_mem cQ.2) (Rendition.cellOfEdge_mem hR hmQ)
      have hj := (hQ.2.2.2.2 ⟨Q.edges.length - 1, by omega⟩).2.2
      have hQL := hQ.2.2.1
      have hidx : Q.edges.length - 1 + 1 = Q.verts.length - 1 := by omega
      rw [hidx, List.getD_eq_getElem _ _ (by omega : Q.verts.length - 1 < Q.verts.length),
          path_verts_getElem_last' hQ.1] at hj
      simp only [Fin.getElem_fin] at hj
      have hfin : (⟨Q.edges[Q.edges.length - 1]'(by omega), (hQ.2.2.2.2 ⟨Q.edges.length - 1, by omega⟩).1⟩ : Fin S.graph.m) =
          ⟨Q.edges[Q.edges.length - 1]'(by omega), hmQ⟩ := Fin.ext rfl
      rw [hfin] at hj
      rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hends.2.2; exact h1 ▸ hends.2.1
    -- Pick an edge index `k₀` of `P` incident to `Q.last`.
    rcases List.mem_iff_getElem.mp hqP_v with ⟨t, ht, ht_eq⟩
    have hex_inc : ∃ k₀ : Fin P.edges.length,
        Q.last ∈ R.cells[Rendition.cellOfEdge hR (hP.2.2.2.2 k₀).1].verts := by
      by_cases hlt : t < P.edges.length
      · refine ⟨⟨t, hlt⟩, ?_⟩
        have hends := hR.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR (hP.2.2.2.2 ⟨t, hlt⟩).1)
        have hj := (hP.2.2.2.2 ⟨t, hlt⟩).2.2
        rw [List.getD_eq_getElem _ _ ht, ht_eq] at hj
        rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hends.2.1; exact h2 ▸ hends.2.2
      · have ht1 : t - 1 < P.edges.length := by omega
        refine ⟨⟨t - 1, ht1⟩, ?_⟩
        have hends := hR.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR (hP.2.2.2.2 ⟨t - 1, ht1⟩).1)
        have hj := (hP.2.2.2.2 ⟨t - 1, ht1⟩).2.2
        have heq : t - 1 + 1 = t := by omega
        rw [heq, List.getD_eq_getElem _ _ ht, ht_eq] at hj
        rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hends.2.2; exact h1 ▸ hends.2.1
    obtain ⟨k₀, hk0_v⟩ := hex_inc
    let cP := Rendition.cellOfEdge hR (hP.2.2.2.2 k₀).1
    have hcP_side : T.map.SameFaceSide Γ f_side (T.shrunkFace arcChoice cP) := by
      by_cases hcc : cP = cQ
      · rw [hcc]; exact hQlast_side
      · have hnode : R.map.IsNode Q.last := hR.shared_vert_is_node hcc hk0_v hq_in_cQ
        obtain ⟨zq, hlzq⟩ := (T.isNode_iff _).mpr hnode
        have hsP := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓ
          (hR.node_in_cell_is_port (List.getElem_mem cP.2) hk0_v hnode) (hQ_nt _ hQl_mem) hlzq
        have hsQ := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓ
          (hR.node_in_cell_is_port (List.getElem_mem cQ.2) hq_in_cQ hnode) (hQ_nt _ hQl_mem) hlzq
        exact Relation.EqvGen.trans _ _ _ hQlast_side (Relation.EqvGen.trans _ zq _ hsQ hsP.symm)
    intro e he
    rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
    exact ⟨(hP.2.2.2.2 ⟨j, hj⟩).1,
      Relation.EqvGen.trans _ _ _ hcP_side (path_edges_same_side hR hCyl T hΓ arcChoice hP hPinner k₀.2 hj)⟩

/-! ## Reachability side propagation and bridge paths -/

/-- One-step adjacency in `S.graph` between two vertices outside `T.trackNodes Γ`. -/
@[expose] public def AdjAvoid {S : Society} {R : Rendition} (T : TracedMap S R)
    (Γ : List (Fin T.map.F)) (u v : ℕ) : Prop :=
  u ∉ T.trackNodes Γ ∧ v ∉ T.trackNodes Γ ∧ ∃ e : Fin S.graph.m, Joins (S.graph.edge e) u v

public lemma adjAvoid_symm {S : Society} {R : Rendition} {T : TracedMap S R}
    {Γ : List (Fin T.map.F)} {a b : ℕ} (h : AdjAvoid T Γ a b) : AdjAvoid T Γ b a :=
  ⟨h.2.1, h.1, h.2.2.choose, h.2.2.choose_spec.symm⟩

public lemma adjAvoid_rtg_symm {S : Society} {R : Rendition} {T : TracedMap S R}
    {Γ : List (Fin T.map.F)} {a b : ℕ}
    (h : Relation.ReflTransGen (AdjAvoid T Γ) a b) :
    Relation.ReflTransGen (AdjAvoid T Γ) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (adjAvoid_symm hbc) ih

public lemma adjAvoid_of_path {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} {P : Path}
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hnt : ∀ v ∈ P.verts, v ∉ T.trackNodes Γ)
    {i j : ℕ} (hi : i < P.verts.length) (hj : j < P.verts.length) :
    Relation.ReflTransGen (AdjAvoid T Γ) (P.verts[i]'hi) (P.verts[j]'hj) := by
  have hEL := hP.2.2.1
  have hstep : ∀ k (hk : k + 1 < P.verts.length),
      AdjAvoid T Γ (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) := by
    intro k hk
    have hkE : k < P.edges.length := by omega
    obtain ⟨hm, _, hjoins⟩ := hP.2.2.2.2 ⟨k, hkE⟩
    rw [List.getD_eq_getElem _ _ (by omega : k < P.verts.length),
        List.getD_eq_getElem _ _ hk] at hjoins
    exact ⟨hnt _ (List.getElem_mem _), hnt _ (List.getElem_mem hk), ⟨P.edges[k]'hkE, hm⟩, hjoins⟩
  have hle : ∀ a b (ha : a < P.verts.length) (hb : b < P.verts.length), a ≤ b →
      Relation.ReflTransGen (AdjAvoid T Γ) (P.verts[a]'ha) (P.verts[b]'hb) := by
    intro a b ha hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact .refl
    | succ d ih =>
      exact .tail (ih (by omega) (by omega)) (hstep (a + d) hb)
  by_cases hij : i ≤ j
  · exact hle i j hi hj hij
  · exact adjAvoid_rtg_symm (hle j i hj hi (by omega))

public lemma adjAvoid_of_cycle {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} {C : Cycle} (hC : C.IsCycleIn S.graph)
    (hnt : ∀ v ∈ C.verts, v ∉ T.trackNodes Γ)
    {u v : ℕ} (hu : u ∈ C.verts) (hv : v ∈ C.verts) :
    Relation.ReflTransGen (AdjAvoid T Γ) u v := by
  rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
  have hElen := hC.2.1
  have hstep : ∀ k (hk : k + 1 < C.verts.length),
      AdjAvoid T Γ (C.verts[k]'(by omega)) (C.verts[k + 1]'hk) := by
    intro k hk
    have hkE : k < C.edges.length := by omega
    obtain ⟨hm, hjoins⟩ := hC.2.2.2.2.2 ⟨k, hkE⟩
    have hmod : (k + 1) % C.verts.length = k + 1 := Nat.mod_eq_of_lt hk
    rw [List.getD_eq_getElem _ _ (by omega : k < C.verts.length), hmod,
        List.getD_eq_getElem _ _ hk] at hjoins
    exact ⟨hnt _ (List.getElem_mem _), hnt _ (List.getElem_mem hk), ⟨C.edges[k]'hkE, hm⟩, hjoins⟩
  have hle : ∀ a b (ha : a < C.verts.length) (hb : b < C.verts.length), a ≤ b →
      Relation.ReflTransGen (AdjAvoid T Γ) (C.verts[a]'ha) (C.verts[b]'hb) := by
    intro a b ha hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact .refl
    | succ d ih => exact .tail (ih (by omega) (by omega)) (hstep (a + d) hb)
  by_cases hij : i ≤ j
  · exact hle i j hi hj hij
  · exact adjAvoid_rtg_symm (hle j i hj hi (by omega))

/-- Reachability avoiding `T.trackNodes Γ` propagates side membership for both flags and cells. -/
public lemma reach_avoids_track_on_side {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ) (arcChoice : Fin R.cells.length → Bool)
    {f_side : Fin T.map.F} {x y : ℕ}
    (hx_nt : x ∉ T.trackNodes Γ)
    {zx : Fin T.map.F} (hlx : T.map.lab zx = some x) (hxs : T.map.SameFaceSide Γ f_side zx)
    (hreach : Relation.ReflTransGen (AdjAvoid T Γ) x y) :
    y ∉ T.trackNodes Γ ∧
    (∀ z : Fin T.map.F, T.map.lab z = some y → T.map.SameFaceSide Γ f_side z) ∧
    (∀ c : Fin R.cells.length, y ∈ R.cells[c].verts →
      T.map.SameFaceSide Γ f_side (T.shrunkFace arcChoice c)) := by
  let OnSide (v : ℕ) : Prop :=
    v ∉ T.trackNodes Γ ∧
    ((∃ z, T.map.lab z = some v ∧ T.map.SameFaceSide Γ f_side z) ∨
     (∃ c : Fin R.cells.length, v ∈ R.cells[c].verts ∧
       T.map.SameFaceSide Γ f_side (T.shrunkFace arcChoice c)))
  have hcell_from_onSide : ∀ {v}, OnSide v → ∀ c : Fin R.cells.length, v ∈ R.cells[c].verts →
      T.map.SameFaceSide Γ f_side (T.shrunkFace arcChoice c) := by
    intro v ⟨hv_nt, hv_s⟩ c hvc
    rcases hv_s with ⟨z, hlz, hzs⟩ | ⟨c0, hvc0, hc0s⟩
    · have hn : R.map.IsNode v := (T.isNode_iff v).mp ⟨z, hlz⟩
      exact Relation.EqvGen.trans _ z _ hzs
        (T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓ
          (hR.node_in_cell_is_port (List.getElem_mem c.2) hvc hn) hv_nt hlz).symm
    · by_cases hcc : c = c0
      · exact hcc ▸ hc0s
      · have hn : R.map.IsNode v := hR.shared_vert_is_node hcc hvc hvc0
        obtain ⟨z, hlz⟩ := (T.isNode_iff v).mpr hn
        have hs0 := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓ
          (hR.node_in_cell_is_port (List.getElem_mem c0.2) hvc0 hn) hv_nt hlz
        have hs1 := T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓ
          (hR.node_in_cell_is_port (List.getElem_mem c.2) hvc hn) hv_nt hlz
        exact Relation.EqvGen.trans _ _ _ hc0s (Relation.EqvGen.trans _ z _ hs0 hs1.symm)
  have hstep : ∀ {a b}, OnSide a → AdjAvoid T Γ a b → OnSide b := by
    intro a b ha ⟨_, hb_nt, e, hjoins⟩
    let ce := Rendition.cellOfEdge hR e.2
    have hends := hR.edge_ends_in_cell (List.getElem_mem ce.2) (Rendition.cellOfEdge_mem hR e.2)
    have ha_ce : a ∈ R.cells[ce].verts := by
      rcases hjoins with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hends.2.1; exact h2 ▸ hends.2.2
    have hb_ce : b ∈ R.cells[ce].verts := by
      rcases hjoins with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hends.2.2; exact h1 ▸ hends.2.1
    exact ⟨hb_nt, Or.inr ⟨ce, hb_ce, hcell_from_onSide ha ce ha_ce⟩⟩
  have hy_on : OnSide y := by
    induction hreach with
    | refl => exact ⟨hx_nt, Or.inl ⟨zx, hlx, hxs⟩⟩
    | tail _ hab ih => exact hstep ih hab
  refine ⟨hy_on.1, ?_, fun c hvc => hcell_from_onSide hy_on c hvc⟩
  intro z hlz
  rcases hy_on.2 with ⟨z0, hlz0, hz0s⟩ | ⟨c0, hvc0, hc0s⟩
  · exact Relation.EqvGen.trans _ z0 _ hz0s
      (T.non_track_node_same_side hR hCyl arcChoice hΓ hy_on.1 hlz0 hlz)
  · have hn : R.map.IsNode y := (T.isNode_iff y).mp ⟨z, hlz⟩
    exact Relation.EqvGen.trans _ _ _ hc0s
      (T.cell_same_side_as_non_track_port hR hCyl arcChoice hΓ
        (hR.node_in_cell_is_port (List.getElem_mem c0.2) hvc0 hn) hy_on.1 hlz)

public lemma idxOf_sublist_mono {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hsub : l₁.Sublist l₂) (hnd : l₂.Nodup) {a b : α}
    (ha : a ∈ l₁) (hb : b ∈ l₁) (hlt : l₂.idxOf a < l₂.idxOf b) :
    l₁.idxOf a < l₁.idxOf b := by
  induction hsub with
  | slnil => simp at ha
  | @cons l₁ l₂ x hs ih =>
    have hnd2 : l₂.Nodup := (List.nodup_cons.mp hnd).2
    have hnx : ∀ y ∈ l₁, y ≠ x := fun y hy h => (List.nodup_cons.mp hnd).1 (h ▸ hs.subset hy)
    have ha' : x ≠ a := fun h => hnx a ha h.symm
    have hb' : x ≠ b := fun h => hnx b hb h.symm
    rw [List.idxOf_cons_ne _ ha', List.idxOf_cons_ne _ hb'] at hlt
    exact ih hnd2 ha hb (by omega)
  | @cons_cons l₁ l₂ x _ ih =>
    have hnd2 : l₂.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hxa : x = a
    · subst hxa
      have hxb : x ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hxb]; omega
    · have ha1 : a ∈ l₁ := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      by_cases hxb : x = b
      · subst hxb; rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_self] at hlt; omega
      · have hb1 : b ∈ l₁ := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
        rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb] at hlt ⊢
        exact Nat.succ_lt_succ (ih hnd2 ha1 hb1 (by omega))

/-- Vertical zigzag ending with a single vertex on row `rLo + d` (`1 ≤ d`, `cEven % 2 = 0`). -/
public def zigDown (cEven rLo d : ℕ) : List (ℕ × ℕ) :=
  zigDownFull cEven rLo (d - 1) ++ [(rLo + d, cEven + (rLo + d - 1) % 2)]

public lemma zigDown_spec (cEven rLo d : ℕ) (hd : 1 ≤ d) (heven : cEven % 2 = 0) :
    let cs := zigDown cEven rLo d
    cs ≠ [] ∧
    cs.headD (0, 0) = (rLo, cEven + rLo % 2) ∧
    cs.getLastD (0, 0) = (rLo + d, cEven + (rLo + d - 1) % 2) ∧
    cs.Nodup ∧
    (∀ p ∈ cs, rLo ≤ p.1 ∧ p.1 ≤ rLo + d ∧ (p.2 = cEven ∨ p.2 = cEven + 1) ∧
      (p.1 = rLo → p = (rLo, cEven + rLo % 2)) ∧
      (p.1 = rLo + d → p = (rLo + d, cEven + (rLo + d - 1) % 2))) ∧
    ∀ k (hk : k + 1 < cs.length), elemStep (cs[k]'(by omega)) (cs[k + 1]'hk) := by
  obtain ⟨hne, hhd, hgl, hnd, hmem, hstep⟩ := zigDownFull_spec cEven rLo (d - 1) heven
  set pre := zigDownFull cEven rLo (d - 1)
  set lastP : ℕ × ℕ := (rLo + d, cEven + (rLo + d - 1) % 2)
  have hne' : pre ++ [lastP] ≠ [] := by simp
  have hhd' : (pre ++ [lastP]).headD (0, 0) = (rLo, cEven + rLo % 2) := by
    cases h : pre with
    | nil => exact (hne h).elim
    | cons a t => simp only [List.cons_append, List.headD_cons]; rw [h] at hhd; exact hhd
  have hgl' : (pre ++ [lastP]).getLastD (0, 0) = lastP := by
    have : ∀ l : List (ℕ × ℕ), (l ++ [lastP]).getLastD (0, 0) = lastP := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        cases h : t ++ [lastP] with
        | nil => simp at h
        | cons b s =>
          have : ((a :: t) ++ [lastP]).getLastD (0, 0) = (b :: s).getLastD (0, 0) := by
            rw [List.cons_append, h]; rfl
          rw [this, ← h]; exact ih
    exact this pre
  have hnd' : (pre ++ [lastP]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
    subst hab; simp only [List.mem_singleton] at hb; subst hb
    have := hmem lastP ha; dsimp [lastP] at this; omega
  have hmem' : ∀ p ∈ pre ++ [lastP], rLo ≤ p.1 ∧ p.1 ≤ rLo + d ∧ (p.2 = cEven ∨ p.2 = cEven + 1) ∧
      (p.1 = rLo → p = (rLo, cEven + rLo % 2)) ∧ (p.1 = rLo + d → p = lastP) := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · have h := hmem p h1; exact ⟨h.1, by omega, h.2.2.1, h.2.2.2, fun heq => by omega⟩
    · simp only [List.mem_singleton] at h2; subst h2
      dsimp only [lastP]
      exact ⟨by omega, le_rfl, by omega, fun heq => by omega, fun _ => rfl⟩
  have hstep' : ∀ k (hk : k + 1 < (pre ++ [lastP]).length),
      elemStep ((pre ++ [lastP])[k]'(by omega)) ((pre ++ [lastP])[k + 1]'hk) := by
    intro k hk
    have hLpos : 0 < pre.length := List.length_pos_of_ne_nil hne
    rw [List.length_append, List.length_singleton] at hk
    by_cases h1 : k + 1 < pre.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hstep k h1
    · have hk_eq : k = pre.length - 1 := by omega
      have hsub0 : k + 1 - pre.length = 0 := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [hsub0, List.getElem_singleton]
      have hgl2 : ∀ (l : List (ℕ × ℕ)) (hl : l ≠ []), l.getLastD (0, 0) = l.getLast hl := by
        intro l; induction l with
        | nil => intro h; exact (h rfl).elim
        | cons a t iht => intro _; cases t with | nil => rfl | cons b s => exact iht (List.cons_ne_nil _ _)
      have hpre_last : pre[k]'(by omega) = (rLo + (d - 1), cEven + (rLo + (d - 1)) % 2) := by
        have := (List.getLast_eq_getElem hne).symm.trans ((hgl2 _ hne).symm.trans hgl)
        simpa [hk_eq] using this
      rw [hpre_last]
      exact Or.inr ⟨by dsimp [lastP]; congr 1; omega, Or.inl ⟨by dsimp [lastP]; omega, by omega⟩⟩
  exact ⟨hne', hhd', hgl', hnd', hmem', hstep'⟩

/-- Upper bridge coordinates connecting `(ℓ, cA + (ℓ - 1) % 2)` to `(ℓ, cB + (ℓ - 1) % 2)` through
row `0` (all internal vertices have row `< ℓ`, contains `(0, cA)`). -/
private def upBridgeCoords (cA cB ℓ : ℕ) : List (ℕ × ℕ) :=
  (zigDown cA 0 ℓ).reverse ++
  ((List.range (cB - cA)).map fun k => (0, cA + 1 + k)) ++
  (zigDown cB 0 ℓ).tail

private lemma upBridgeCoords_spec {cA cB ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hA : cA % 2 = 0) (hB : cB % 2 = 0) (hAB : cA + 2 ≤ cB) :
    let cs := upBridgeCoords cA cB ℓ
    cs ≠ [] ∧
    cs.headD (0, 0) = (ℓ, cA + (ℓ - 1) % 2) ∧
    cs.getLastD (0, 0) = (ℓ, cB + (ℓ - 1) % 2) ∧
    (0, cA) ∈ cs ∧
    cs.Nodup ∧
    (∀ p ∈ cs, p.1 ≤ ℓ ∧ cA ≤ p.2 ∧ p.2 ≤ cB + 1 ∧
      (p.1 = ℓ → p = (ℓ, cA + (ℓ - 1) % 2) ∨ p = (ℓ, cB + (ℓ - 1) % 2))) ∧
    ∀ k (hk : k + 1 < cs.length), elemStep (cs[k]'(by omega)) (cs[k + 1]'hk) := by
  obtain ⟨hneA, hhdA, hglA, hndA, hmemA, hstepA⟩ := zigDown_spec cA 0 ℓ hℓ hA
  obtain ⟨hneB, hhdB, hglB, hndB, hmemB, hstepB⟩ := zigDown_spec cB 0 ℓ hℓ hB
  set p1 := (zigDown cA 0 ℓ).reverse
  set p2 := (List.range (cB - cA)).map fun k => (0, cA + 1 + k)
  set p3 := (zigDown cB 0 ℓ).tail
  have hgl_eq : ∀ (l : List (ℕ × ℕ)) (hl : l ≠ []), l.getLastD (0, 0) = l.getLast hl := by
    intro l; induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a t iht => intro _; cases t with | nil => rfl | cons b s => exact iht (List.cons_ne_nil _ _)
  have hhd_eq : ∀ (l : List (ℕ × ℕ)) (hl : l ≠ []), l.headD (0, 0) = l[0]'(List.length_pos_of_ne_nil hl) := by
    intro l; cases l with | nil => intro h; exact (h rfl).elim | cons _ _ => intro _; rfl
  have hp1_ne : p1 ≠ [] := by simp [p1, hneA]
  have hp2_ne : p2 ≠ [] := by simp [p2]; omega
  have hzB_len : 2 ≤ (zigDown cB 0 ℓ).length := by
    have h0 := (hhd_eq _ hneB).symm.trans hhdB
    have hL := (List.getLast_eq_getElem hneB).symm.trans ((hgl_eq _ hneB).symm.trans hglB)
    have hne0L : (0, cB + 0 % 2) ≠ (0 + ℓ, cB + (0 + ℓ - 1) % 2) := fun h => by
      have := congrArg Prod.fst h; dsimp at this; omega
    have hpos := List.length_pos_of_ne_nil hneB
    by_contra hlt; have h1 : (zigDown cB 0 ℓ).length = 1 := by omega
    have : (zigDown cB 0 ℓ)[0] = (zigDown cB 0 ℓ)[(zigDown cB 0 ℓ).length - 1] := by congr 1; omega
    rw [h0, hL] at this; exact hne0L this
  have hp3_ne : p3 ≠ [] := by
    have hlen : p3.length = (zigDown cB 0 ℓ).length - 1 := by simp [p3]
    intro h; rw [h] at hlen; simp at hlen; omega
  have hp1_hd : p1.headD (0, 0) = (ℓ, cA + (ℓ - 1) % 2) := by
    rw [hhd_eq p1 hp1_ne]; simp only [p1, List.getElem_reverse, Nat.sub_zero]
    simpa using (List.getLast_eq_getElem hneA).symm.trans ((hgl_eq _ hneA).symm.trans hglA)
  have hp1_last : p1.getLastD (0, 0) = (0, cA) := by
    rw [hgl_eq p1 hp1_ne, List.getLast_eq_getElem hp1_ne]
    simp only [p1, List.length_reverse, List.getElem_reverse]
    have h0 : (zigDown cA 0 ℓ).length - 1 - ((zigDown cA 0 ℓ).length - 1) = 0 := Nat.sub_self _
    simp only [h0]; simpa using (hhd_eq _ hneA).symm.trans hhdA
  have hp3_last : p3.getLastD (0, 0) = (ℓ, cB + (ℓ - 1) % 2) := by
    rw [hgl_eq p3 hp3_ne, List.getLast_eq_getElem hp3_ne]
    simp only [p3, List.length_tail, List.getElem_tail]
    have hidx : (zigDown cB 0 ℓ).length - 1 - 1 + 1 = (zigDown cB 0 ℓ).length - 1 := by omega
    simp only [hidx]
    simpa using (List.getLast_eq_getElem hneB).symm.trans ((hgl_eq _ hneB).symm.trans hglB)
  have hne_all : p1 ++ p2 ++ p3 ≠ [] := by simp [hp1_ne]
  have hhd_all : (p1 ++ p2 ++ p3).headD (0, 0) = (ℓ, cA + (ℓ - 1) % 2) := by
    cases h : p1 with
    | nil => exact (hp1_ne h).elim
    | cons a t => simp only [List.cons_append, List.headD_cons]; rw [h] at hp1_hd; exact hp1_hd
  have hgl_all : (p1 ++ p2 ++ p3).getLastD (0, 0) = (ℓ, cB + (ℓ - 1) % 2) := by
    rw [hgl_eq _ hne_all, List.getLast_append_of_ne_nil _ hp3_ne, ← hgl_eq p3 hp3_ne]
    exact hp3_last
  have h0cA_mem : (0, cA) ∈ p1 ++ p2 ++ p3 := by
    apply List.mem_append_left; apply List.mem_append_left
    rw [← hp1_last, hgl_eq p1 hp1_ne]; exact List.getLast_mem hp1_ne
  have hp3_row_pos : ∀ q ∈ p3, 1 ≤ q.1 := by
    intro q hq
    have hqm : q ∈ zigDown cB 0 ℓ := List.mem_of_mem_tail hq
    have hm := hmemB q hqm
    by_contra h0; have hq0 : q.1 = 0 := by omega
    have hq_eq : q = (0, cB) := by simpa using hm.2.2.2.1 hq0
    have hzB0 : (zigDown cB 0 ℓ)[0]'(List.length_pos_of_ne_nil hneB) = (0, cB) := by
      simpa using (hhd_eq _ hneB).symm.trans hhdB
    cases h : zigDown cB 0 ℓ with
    | nil => exact (hneB h).elim
    | cons a t =>
      simp only [h, List.getElem_cons_zero] at hzB0
      simp only [p3, h, List.tail_cons] at hq
      rw [h, List.nodup_cons] at hndB
      exact hndB.1 (hzB0 ▸ hq_eq ▸ hq)
  have hnd_all : (p1 ++ p2 ++ p3).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨List.nodup_reverse.mpr hndA, ?_, fun a ha b hb hab => ?_⟩,
      hndB.sublist (List.tail_sublist _), fun a ha b hb hab => ?_⟩
    · exact List.nodup_range.map fun x y hxy => by injection hxy with _ h2; omega
    · subst hab
      have h1 := hmemA a (List.mem_reverse.mp ha)
      simp only [p2, List.mem_map, List.mem_range] at hb
      rcases hb with ⟨k, hk, hka⟩
      have ha0 : a.1 = 0 := by rw [← hka]
      have ha_eq : a = (0, cA) := by simpa using h1.2.2.2.1 ha0
      rw [ha_eq] at hka; injection hka with _ h2; omega
    · subst hab
      have h3m := hmemB a (List.mem_of_mem_tail hb)
      have h3r := hp3_row_pos a hb
      rcases List.mem_append.mp ha with ha1 | ha2
      · have h1 := hmemA a (List.mem_reverse.mp ha1); omega
      · simp only [p2, List.mem_map, List.mem_range] at ha2
        rcases ha2 with ⟨k, _, hka⟩; rw [← hka] at h3r; simp at h3r
  have hmem_all : ∀ p ∈ p1 ++ p2 ++ p3, p.1 ≤ ℓ ∧ cA ≤ p.2 ∧ p.2 ≤ cB + 1 ∧
      (p.1 = ℓ → p = (ℓ, cA + (ℓ - 1) % 2) ∨ p = (ℓ, cB + (ℓ - 1) % 2)) := by
    intro p hp
    rcases List.mem_append.mp hp with hp12 | hp3
    · rcases List.mem_append.mp hp12 with hp1 | hp2
      · have h := hmemA p (List.mem_reverse.mp hp1)
        exact ⟨by omega, by omega, by omega, fun h1 => Or.inl (by simpa using h.2.2.2.2 (by omega))⟩
      · simp only [p2, List.mem_map, List.mem_range] at hp2
        rcases hp2 with ⟨k, hk, rfl⟩
        exact ⟨by omega, by omega, by omega, fun h1 => by omega⟩
    · have h := hmemB p (List.mem_of_mem_tail hp3)
      exact ⟨by omega, by omega, by omega, fun h1 => Or.inr (by simpa using h.2.2.2.2 (by omega))⟩
  have hstep_all : ∀ k (hk : k + 1 < (p1 ++ p2 ++ p3).length),
      elemStep ((p1 ++ p2 ++ p3)[k]'(by omega)) ((p1 ++ p2 ++ p3)[k + 1]'hk) := by
    intro k hk
    have hlen12 : (p1 ++ p2).length = p1.length + p2.length := List.length_append
    have hp1_pos : 0 < p1.length := List.length_pos_of_ne_nil hp1_ne
    have hp2_pos : 0 < p2.length := List.length_pos_of_ne_nil hp2_ne
    have hp3_pos : 0 < p3.length := List.length_pos_of_ne_nil hp3_ne
    by_cases h1 : k + 1 < p1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by omega), List.getElem_append_left h1]
      simp only [p1, List.getElem_reverse]
      have hidx : (zigDown cA 0 ℓ).length - 1 - (k + 1) + 1 = (zigDown cA 0 ℓ).length - 1 - k := by
        simp only [p1, List.length_reverse] at h1; omega
      have hs := hstepA ((zigDown cA 0 ℓ).length - 1 - (k + 1)) (by simp only [p1, List.length_reverse] at h1; omega)
      simp only [hidx] at hs; exact elemStep_symm hs
    · by_cases h1e : k + 1 = p1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hk_last : p1[k]'(by omega) = (0, cA) := by
          have := (List.getLast_eq_getElem hp1_ne).symm.trans ((hgl_eq p1 hp1_ne).symm.trans hp1_last)
          simpa [show k = p1.length - 1 by omega] using this
        have hsub0 : k + 1 - p1.length = 0 := by omega
        simp only [hk_last, hsub0, p2, List.getElem_map, List.getElem_range, Nat.add_zero]
        exact Or.inl ⟨rfl, Or.inl rfl⟩
      · by_cases h2 : k + 1 < p1.length + p2.length
        · rw [List.getElem_append_left (show k < (p1 ++ p2).length by rw [hlen12]; omega),
              List.getElem_append_left (show k + 1 < (p1 ++ p2).length by rw [hlen12]; omega),
              List.getElem_append_right (show p1.length ≤ k by omega),
              List.getElem_append_right (show p1.length ≤ k + 1 by omega)]
          simp only [p2, List.getElem_map, List.getElem_range]
          exact Or.inl ⟨rfl, Or.inl (by omega)⟩
        · by_cases h2e : k + 1 = p1.length + p2.length
          · rw [List.getElem_append_left (by rw [hlen12]; omega),
                List.getElem_append_right (by omega),
                List.getElem_append_right (by rw [hlen12]; omega)]
            have hsub2 : k - p1.length = cB - cA - 1 := by simp only [p2, List.length_map, List.length_range] at h2e; omega
            have hsub3 : k + 1 - (p1 ++ p2).length = 0 := by rw [hlen12]; omega
            simp only [hsub2, hsub3, p2, List.getElem_map, List.getElem_range,
              show cA + 1 + (cB - cA - 1) = cB by omega, p3, List.getElem_tail, Nat.zero_add]
            have hs0 := hstepB 0 (by omega)
            have hzB0 : (zigDown cB 0 ℓ)[0]'(by omega) = (0, cB) := by
              simpa using (hhd_eq _ hneB).symm.trans hhdB
            rw [hzB0] at hs0; exact hs0
          · rw [List.getElem_append_right (by rw [hlen12]; omega),
                List.getElem_append_right (by rw [hlen12]; omega)]
            simp only [p3, List.getElem_tail]
            have hidx : k + 1 - (p1 ++ p2).length + 1 = k - (p1 ++ p2).length + 1 + 1 := by omega
            simp only [hidx]
            exact hstepB (k - (p1 ++ p2).length + 1) (by
              rw [List.length_append, hlen12] at hk; simp only [p3, List.length_tail] at hk; omega)
  exact ⟨hne_all, hhd_all, hgl_all, h0cA_mem, hnd_all, hmem_all, hstep_all⟩

/-- Lower bridge coordinates connecting `(ℓ, cA + ℓ % 2)` to `(ℓ, cB + ℓ % 2)` through row `rBot`
(`ℓ < rBot`, all internal vertices have `ℓ < row ≤ rBot`, contains `(rBot, cA + (rBot - 1) % 2)`). -/
public def downBridgeCoords (cA cB ℓ rBot : ℕ) : List (ℕ × ℕ) :=
  zigDown cA ℓ (rBot - ℓ) ++
  ((List.range (cB - cA)).map fun k => (rBot, cA + (rBot - 1) % 2 + 1 + k)) ++
  (zigDown cB ℓ (rBot - ℓ)).reverse.tail

public lemma downBridgeCoords_spec {cA cB ℓ rBot : ℕ} (hℓr : ℓ < rBot)
    (hA : cA % 2 = 0) (hB : cB % 2 = 0) (hAB : cA + 2 ≤ cB) :
    let cs := downBridgeCoords cA cB ℓ rBot
    cs ≠ [] ∧
    cs.headD (0, 0) = (ℓ, cA + ℓ % 2) ∧
    cs.getLastD (0, 0) = (ℓ, cB + ℓ % 2) ∧
    (rBot, cA + (rBot - 1) % 2) ∈ cs ∧
    cs.Nodup ∧
    (∀ p ∈ cs, ℓ ≤ p.1 ∧ p.1 ≤ rBot ∧ cA ≤ p.2 ∧ p.2 ≤ cB + 1 ∧
      (p.1 = ℓ → p = (ℓ, cA + ℓ % 2) ∨ p = (ℓ, cB + ℓ % 2))) ∧
    ∀ k (hk : k + 1 < cs.length), elemStep (cs[k]'(by omega)) (cs[k + 1]'hk) := by
  have hd : 1 ≤ rBot - ℓ := by omega
  have hrBot : ℓ + (rBot - ℓ) = rBot := by omega
  obtain ⟨hneA, hhdA, hglA, hndA, hmemA, hstepA⟩ := zigDown_spec cA ℓ (rBot - ℓ) hd hA
  obtain ⟨hneB, hhdB, hglB, hndB, hmemB, hstepB⟩ := zigDown_spec cB ℓ (rBot - ℓ) hd hB
  rw [hrBot] at hglA hmemA hglB hmemB
  set p1 := zigDown cA ℓ (rBot - ℓ)
  set p2 := (List.range (cB - cA)).map fun k => (rBot, cA + (rBot - 1) % 2 + 1 + k)
  set p3 := (zigDown cB ℓ (rBot - ℓ)).reverse.tail
  have hgl_eq : ∀ (l : List (ℕ × ℕ)) (hl : l ≠ []), l.getLastD (0, 0) = l.getLast hl := by
    intro l; induction l with
    | nil => intro h; exact (h rfl).elim
    | cons a t iht => intro _; cases t with | nil => rfl | cons b s => exact iht (List.cons_ne_nil _ _)
  have hhd_eq : ∀ (l : List (ℕ × ℕ)) (hl : l ≠ []), l.headD (0, 0) = l[0]'(List.length_pos_of_ne_nil hl) := by
    intro l; cases l with | nil => intro h; exact (h rfl).elim | cons _ _ => intro _; rfl
  have hzB_len : 2 ≤ (zigDown cB ℓ (rBot - ℓ)).length := by
    have h0 := (hhd_eq _ hneB).symm.trans hhdB
    have hL := (List.getLast_eq_getElem hneB).symm.trans ((hgl_eq _ hneB).symm.trans hglB)
    have hne0L : (ℓ, cB + ℓ % 2) ≠ (rBot, cB + (rBot - 1) % 2) := fun h => by
      have := congrArg Prod.fst h; dsimp at this; omega
    have hpos := List.length_pos_of_ne_nil hneB
    by_contra hlt; have h1 : (zigDown cB ℓ (rBot - ℓ)).length = 1 := by omega
    have : (zigDown cB ℓ (rBot - ℓ))[0] = (zigDown cB ℓ (rBot - ℓ))[(zigDown cB ℓ (rBot - ℓ)).length - 1] := by
      congr 1; omega
    rw [h0, hL] at this; exact hne0L this
  have hp3_ne : p3 ≠ [] := by
    have hlen : p3.length = (zigDown cB ℓ (rBot - ℓ)).length - 1 := by simp [p3]
    intro h; rw [h] at hlen; simp at hlen; omega
  have hp3_last : p3.getLastD (0, 0) = (ℓ, cB + ℓ % 2) := by
    rw [hgl_eq p3 hp3_ne, List.getLast_eq_getElem hp3_ne]
    simp only [p3, List.length_tail, List.length_reverse, List.getElem_tail, List.getElem_reverse]
    have hidx : (zigDown cB ℓ (rBot - ℓ)).length - 1 - ((zigDown cB ℓ (rBot - ℓ)).length - 1 - 1 + 1) = 0 := by omega
    simp only [hidx]; exact (hhd_eq _ hneB).symm.trans hhdB
  have hne_all : p1 ++ p2 ++ p3 ≠ [] := by simp [p1, hneA]
  have hhd_all : (p1 ++ p2 ++ p3).headD (0, 0) = (ℓ, cA + ℓ % 2) := by
    cases h : p1 with
    | nil => exact (hneA h).elim
    | cons a t => simp only [List.cons_append, List.headD_cons]; rw [h] at hhdA; exact hhdA
  have hgl_all : (p1 ++ p2 ++ p3).getLastD (0, 0) = (ℓ, cB + ℓ % 2) := by
    rw [hgl_eq _ hne_all, List.getLast_append_of_ne_nil _ hp3_ne, ← hgl_eq p3 hp3_ne]
    exact hp3_last
  have hrBot_mem : (rBot, cA + (rBot - 1) % 2) ∈ p1 ++ p2 ++ p3 := by
    apply List.mem_append_left; apply List.mem_append_left
    rw [← hglA, hgl_eq p1 hneA]; exact List.getLast_mem hneA
  have hp3_row_lt : ∀ q ∈ p3, q.1 < rBot := by
    intro q hq
    have hqm : q ∈ zigDown cB ℓ (rBot - ℓ) := List.mem_reverse.mp (List.mem_of_mem_tail hq)
    have hm := hmemB q hqm
    by_contra hge; have hqr : q.1 = rBot := by omega
    have hq_eq : q = (rBot, cB + (rBot - 1) % 2) := hm.2.2.2.2 hqr
    have hzBr0 : (zigDown cB ℓ (rBot - ℓ)).reverse[0]'(by simp; omega) = (rBot, cB + (rBot - 1) % 2) := by
      simp only [List.getElem_reverse, Nat.sub_zero]
      exact (List.getLast_eq_getElem hneB).symm.trans ((hgl_eq _ hneB).symm.trans hglB)
    have hndBr : (zigDown cB ℓ (rBot - ℓ)).reverse.Nodup := List.nodup_reverse.mpr hndB
    cases h : (zigDown cB ℓ (rBot - ℓ)).reverse with
    | nil => exact hneB (List.reverse_eq_nil_iff.mp h)
    | cons a t =>
      simp only [h, List.getElem_cons_zero] at hzBr0
      simp only [p3, h, List.tail_cons] at hq
      rw [h, List.nodup_cons] at hndBr
      exact hndBr.1 (hzBr0 ▸ hq_eq ▸ hq)
  have hnd_all : (p1 ++ p2 ++ p3).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hndA, ?_, fun a ha b hb hab => ?_⟩,
      (List.nodup_reverse.mpr hndB).sublist (List.tail_sublist _), fun a ha b hb hab => ?_⟩
    · exact List.nodup_range.map fun x y hxy => by injection hxy with _ h2; omega
    · subst hab
      have h1 := hmemA a ha
      simp only [p2, List.mem_map, List.mem_range] at hb
      rcases hb with ⟨k, _, hka⟩
      have har : a.1 = rBot := by rw [← hka]
      have ha_eq := h1.2.2.2.2 har
      rw [ha_eq] at hka; injection hka with _ h2; omega
    · subst hab
      have h3m := hmemB a (List.mem_reverse.mp (List.mem_of_mem_tail hb))
      have h3r := hp3_row_lt a hb
      rcases List.mem_append.mp ha with ha1 | ha2
      · have h1 := hmemA a ha1; omega
      · simp only [p2, List.mem_map, List.mem_range] at ha2
        rcases ha2 with ⟨k, _, hka⟩; rw [← hka] at h3r; simp at h3r
  have hmem_all : ∀ p ∈ p1 ++ p2 ++ p3, ℓ ≤ p.1 ∧ p.1 ≤ rBot ∧ cA ≤ p.2 ∧ p.2 ≤ cB + 1 ∧
      (p.1 = ℓ → p = (ℓ, cA + ℓ % 2) ∨ p = (ℓ, cB + ℓ % 2)) := by
    intro p hp
    rcases List.mem_append.mp hp with hp12 | hp3
    · rcases List.mem_append.mp hp12 with hp1 | hp2
      · have h := hmemA p hp1; exact ⟨h.1, h.2.1, by omega, by omega, fun h1 => Or.inl (h.2.2.2.1 h1)⟩
      · simp only [p2, List.mem_map, List.mem_range] at hp2
        rcases hp2 with ⟨k, hk, rfl⟩
        exact ⟨by omega, le_rfl, by omega, by omega, fun h1 => by omega⟩
    · have h := hmemB p (List.mem_reverse.mp (List.mem_of_mem_tail hp3))
      exact ⟨h.1, h.2.1, by omega, by omega, fun h1 => Or.inr (h.2.2.2.1 h1)⟩
  have hstep_all : ∀ k (hk : k + 1 < (p1 ++ p2 ++ p3).length),
      elemStep ((p1 ++ p2 ++ p3)[k]'(by omega)) ((p1 ++ p2 ++ p3)[k + 1]'hk) := by
    intro k hk
    have hlen12 : (p1 ++ p2).length = p1.length + p2.length := List.length_append
    have hp1_pos : 0 < p1.length := List.length_pos_of_ne_nil hneA
    have hp2_pos : 0 < p2.length := by simp [p2]; omega
    by_cases h1 : k + 1 < p1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact hstepA k h1
    · by_cases h1e : k + 1 = p1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hk_last : p1[k]'(by omega) = (rBot, cA + (rBot - 1) % 2) := by
          have := (List.getLast_eq_getElem hneA).symm.trans ((hgl_eq p1 hneA).symm.trans hglA)
          simpa [show k = p1.length - 1 by omega] using this
        have hsub0 : k + 1 - p1.length = 0 := by omega
        simp only [hk_last, hsub0, p2, List.getElem_map, List.getElem_range, Nat.add_zero]
        exact Or.inl ⟨rfl, Or.inl rfl⟩
      · by_cases h2 : k + 1 < p1.length + p2.length
        · rw [List.getElem_append_left (show k < (p1 ++ p2).length by rw [hlen12]; omega),
              List.getElem_append_left (show k + 1 < (p1 ++ p2).length by rw [hlen12]; omega),
              List.getElem_append_right (show p1.length ≤ k by omega),
              List.getElem_append_right (show p1.length ≤ k + 1 by omega)]
          simp only [p2, List.getElem_map, List.getElem_range]
          exact Or.inl ⟨rfl, Or.inl (by omega)⟩
        · by_cases h2e : k + 1 = p1.length + p2.length
          · rw [List.getElem_append_left (by rw [hlen12]; omega),
                List.getElem_append_right (by omega),
                List.getElem_append_right (by rw [hlen12]; omega)]
            have hsub2 : k - p1.length = cB - cA - 1 := by simp only [p2, List.length_map, List.length_range] at h2e; omega
            have hsub3 : k + 1 - (p1 ++ p2).length = 0 := by rw [hlen12]; omega
            simp only [hsub2, hsub3, p2, List.getElem_map, List.getElem_range,
              show cA + (rBot - 1) % 2 + 1 + (cB - cA - 1) = cB + (rBot - 1) % 2 by omega,
              p3, List.getElem_tail, List.getElem_reverse, Nat.zero_add]
            have hsL := hstepB ((zigDown cB ℓ (rBot - ℓ)).length - 2) (by omega)
            have hlastB : (zigDown cB ℓ (rBot - ℓ))[(zigDown cB ℓ (rBot - ℓ)).length - 2 + 1]'(by omega) =
                (rBot, cB + (rBot - 1) % 2) := by
              have hidx : (zigDown cB ℓ (rBot - ℓ)).length - 2 + 1 = (zigDown cB ℓ (rBot - ℓ)).length - 1 := by omega
              simp only [hidx]
              exact (List.getLast_eq_getElem hneB).symm.trans ((hgl_eq _ hneB).symm.trans hglB)
            rw [hlastB] at hsL
            have hidx2 : (zigDown cB ℓ (rBot - ℓ)).length - 1 - 1 = (zigDown cB ℓ (rBot - ℓ)).length - 2 := by omega
            simp only [hidx2]; exact elemStep_symm hsL
          · rw [List.getElem_append_right (by rw [hlen12]; omega),
                List.getElem_append_right (by rw [hlen12]; omega)]
            simp only [p3, List.getElem_tail, List.getElem_reverse]
            have hrem : k + 1 - (p1 ++ p2).length < p3.length := by
              rw [List.length_append] at hk; omega
            simp only [p3, List.length_tail, List.length_reverse] at hrem
            set j := (zigDown cB ℓ (rBot - ℓ)).length - 1 - (k + 1 - (p1 ++ p2).length + 1)
            have hj1 : j + 1 = (zigDown cB ℓ (rBot - ℓ)).length - 1 - (k - (p1 ++ p2).length + 1) := by omega
            have hs := hstepB j (by omega)
            simp only [hj1] at hs; exact elemStep_symm hs
  exact ⟨hne_all, hhd_all, hgl_all, hrBot_mem, hnd_all, hmem_all, hstep_all⟩

private lemma subdiv_vertMap_on_edgePath_eq_ends {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) {u v w : ℕ} (hu : u ∈ VH) (hv : v ∈ VH) (hadj : H.Adj u v)
    (hw : w ∈ VH) (hmem : S.vertMap w ∈ (S.edgePath s(u, v)).verts) : w = u ∨ w = v := by
  by_contra hne
  push Not at hne
  have hP := S.edgePath_valid u hu v hv hadj
  have hnf : S.vertMap w ≠ (S.edgePath s(u, v)).first := by
    rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩
    · rw [hf]; exact fun h => hne.1 (S.vertMap_inj w hw u hu h)
    · rw [hf]; exact fun h => hne.2 (S.vertMap_inj w hw v hv h)
  have hnl : S.vertMap w ≠ (S.edgePath s(u, v)).last := by
    rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩
    · rw [hl]; exact fun h => hne.2 (S.vertMap_inj w hw v hv h)
    · rw [hl]; exact fun h => hne.1 (S.vertMap_inj w hw u hu h)
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
  have hk0 : 0 < k := by
    by_contra h0; exact hnf (by rw [← hget, ← path_verts_getElem_zero' hP.1.1]; congr 1; omega)
  have hkl : k + 1 < (S.edgePath s(u, v)).verts.length := by
    by_contra hge; exact hnl (by rw [← hget, ← path_verts_getElem_last' hP.1.1]; congr 1; omega)
  have hxin : S.vertMap w ∈ (S.edgePath s(u, v)).inner := by
    unfold Path.inner; rw [List.mem_iff_getElem]
    refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]; simpa [show k - 1 + 1 = k by omega] using hget
  exact S.inner_disjoint_verts u hu v hv hadj w hw hxin

private lemma elemWallLayerCoords_not_corner {h ℓ : ℕ} (hodd : Odd h) (hl : 2 * ℓ + 2 < h)
    {p : ℕ × ℕ} (hp : p ∈ elemWallLayerCoords h ℓ) :
    p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false ∧
    ℓ ≤ p.1 ∧ p.1 ≤ h - 1 - ℓ ∧ 2 * ℓ ≤ p.2 ∧ p.2 ≤ 2 * (h - 1 - ℓ) + 1 := by
  have hmod : h % 2 = 1 := by rcases hodd with ⟨r, rfl⟩; omega
  have hnc : ∀ i j, i < h → j < 2 * h →
      (i = 0 → j ≠ 2 * h - 1) → (i = h - 1 → j ≠ 0) → isElemWallCorner h h i j = false := by
    intro i j _ _ h1 h2
    rw [isElemWallCorner_eq_false_iff]; split_ifs
    · omega
    · exact ⟨fun ⟨a, b⟩ => h1 a b, fun ⟨a, b⟩ => h2 a b⟩
  unfold elemWallLayerCoords at hp
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hp
  rcases hp with ((⟨k, hk, rfl⟩ | ⟨k, hk, hmem⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, hmem⟩
  · exact ⟨by omega, by omega, hnc _ _ (by omega) (by omega) (fun _ => by omega) (fun _ => by omega),
      by omega, by omega, by omega, by omega⟩
  · split_ifs at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem <;>
      rcases hmem with rfl | rfl <;>
      exact ⟨by omega, by omega, hnc _ _ (by omega) (by omega) (fun _ => by omega) (fun _ => by omega),
        by omega, by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, hnc _ _ (by omega) (by omega) (fun _ => by omega) (fun _ => by omega),
      by omega, by omega, by omega, by omega⟩
  · split_ifs at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem <;>
      rcases hmem with rfl | rfl <;>
      exact ⟨by omega, by omega, hnc _ _ (by omega) (by omega) (fun _ => by omega) (fun _ => by omega),
        by omega, by omega, by omega, by omega⟩

/-- Any vertex shared between a lifted coordinate path and `(W.layerCycle ℓ).verts` is either a
branch vertex in `cs ∩ elemWallLayerCoords h ℓ`, or lies on an edge whose BOTH endpoints are in
`cs ∩ elemWallLayerCoords h ℓ`. -/
public lemma lifted_path_inter_layerCycle {G : Graph} {h ℓ : ℕ} (hodd : Odd h) (hl : 2 * ℓ + 2 < h)
    (W : Wall G h h) (cs : List (ℕ × ℕ))
    (hvalid : ∀ p ∈ cs, p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false)
    (hstep : ∀ k (hk : k + 1 < cs.length), elemStep (cs[k]'(by omega)) (cs[k + 1]'hk))
    {P : Path}
    (hPv : ∀ x, x ∈ P.verts ↔
      (∃ p ∈ cs, x = W.subdiv.vertMap (gridVertex (2 * h) p.1 p.2)) ∨
      ∃ (k : ℕ) (hk : k + 1 < cs.length),
        x ∈ (W.subdiv.edgePath s(gridVertex (2 * h) (cs[k]'(by omega)).1 (cs[k]'(by omega)).2,
          gridVertex (2 * h) (cs[k + 1]'hk).1 (cs[k + 1]'hk).2)).verts)
    {x : ℕ} (hxP : x ∈ P.verts) (hxL : x ∈ (W.layerCycle ℓ).verts) :
    (∃ p ∈ cs, p ∈ elemWallLayerCoords h ℓ ∧ x = W.subdiv.vertMap (gridVertex (2 * h) p.1 p.2)) ∨
    (∃ (k : ℕ) (hk : k + 1 < cs.length),
      cs[k]'(by omega) ∈ elemWallLayerCoords h ℓ ∧ cs[k + 1]'hk ∈ elemWallLayerCoords h ℓ) := by
  have hL := (W.layerCycle_spec hodd hl).2.1 x |>.mp hxL
  have hcoord_of_vert : ∀ p ∈ cs, W.subdiv.vertMap (gridVertex (2 * h) p.1 p.2) ∈ (W.layerCycle ℓ).verts →
      p ∈ elemWallLayerCoords h ℓ := by
    intro p hp hmp
    have hv := hvalid p hp
    have hu : gridVertex (2 * h) p.1 p.2 ∈ elemWallVerts h h := gridVertex_mem_elemWallVerts hv.1 hv.2.1 hv.2.2
    have hmem_v : gridVertex (2 * h) p.1 p.2 ∈ elemWallLayerVerts h ℓ := by
      rcases (W.layerCycle_spec hodd hl).2.1 _ |>.mp hmp with ⟨u, huL, heq⟩ | ⟨i, hi, hme⟩
      · exact W.subdiv.vertMap_inj _ hu _ (elemWallLayerVerts_mem_verts hodd hl huL) heq ▸ huL
      · rcases subdiv_vertMap_on_edgePath_eq_ends W.subdiv
            (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem hi))
            (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem _))
            (elemWallLayerVerts_adj hodd hl i hi) hu hme with h1 | h1
        · exact h1 ▸ List.getElem_mem hi
        · exact h1 ▸ List.getElem_mem _
    simp only [elemWallLayerVerts, List.mem_map] at hmem_v
    rcases hmem_v with ⟨q, hq, heq⟩
    have hqc := elemWallLayerCoords_not_corner hodd hl hq
    obtain ⟨h1, h2⟩ := gridVertex_inj hqc.2.1 hv.2.1 heq
    exact Prod.ext h1 h2 ▸ hq
  rcases (hPv x).mp hxP with ⟨p, hp, rfl⟩ | ⟨k, hk, hme⟩
  · exact Or.inl ⟨p, hp, hcoord_of_vert p hp hxL, rfl⟩
  · set p1 := cs[k]'(by omega); set p2 := cs[k + 1]'hk
    set u1 := gridVertex (2 * h) p1.1 p1.2; set u2 := gridVertex (2 * h) p2.1 p2.2
    have hv1 := hvalid p1 (List.getElem_mem (by omega)); have hv2 := hvalid p2 (List.getElem_mem hk)
    have hu1 : u1 ∈ elemWallVerts h h := gridVertex_mem_elemWallVerts hv1.1 hv1.2.1 hv1.2.2
    have hu2 : u2 ∈ elemWallVerts h h := gridVertex_mem_elemWallVerts hv2.1 hv2.2.1 hv2.2.2
    have hadj : (elemWallAdj h h).Adj u1 u2 :=
      ⟨p1.1, p1.2, p2.1, p2.2, rfl, rfl, hv1.1, hv1.2.1, hv2.1, hv2.2.1, hv1.2.2, hv2.2.2, hstep k hk⟩
    by_cases hx1 : x = W.subdiv.vertMap u1
    · subst hx1; exact Or.inl ⟨p1, List.getElem_mem _, hcoord_of_vert p1 (List.getElem_mem _) hxL, rfl⟩
    · by_cases hx2 : x = W.subdiv.vertMap u2
      · subst hx2; exact Or.inl ⟨p2, List.getElem_mem hk, hcoord_of_vert p2 (List.getElem_mem hk) hxL, rfl⟩
      · have hP := W.subdiv.edgePath_valid u1 hu1 u2 hu2 hadj
        have hxin : x ∈ (W.subdiv.edgePath s(u1, u2)).inner := by
          rcases List.mem_iff_getElem.mp hme with ⟨m, hm, rfl⟩
          have hnf : (W.subdiv.edgePath s(u1, u2)).verts[m]'hm ≠ (W.subdiv.edgePath s(u1, u2)).first := by
            rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
          have hnl : (W.subdiv.edgePath s(u1, u2)).verts[m]'hm ≠ (W.subdiv.edgePath s(u1, u2)).last := by
            rcases hP.2 with ⟨_, hl'⟩ | ⟨_, hl'⟩ <;> rw [hl'] <;> assumption
          have hm0 : 0 < m := by
            by_contra h0; have hm0' : m = 0 := by omega
            exact hnf (by rw [← path_verts_getElem_zero' hP.1.1]; simp [hm0'])
          have hml : m + 1 < (W.subdiv.edgePath s(u1, u2)).verts.length := by
            by_contra hge; have hm' : m = (W.subdiv.edgePath s(u1, u2)).verts.length - 1 := by omega
            exact hnl (by rw [← path_verts_getElem_last' hP.1.1]; simp [hm'])
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
        rcases hL with ⟨u, huL, rfl⟩ | ⟨i, hi, hmeL⟩
        · rcases subdiv_vertMap_on_edgePath_eq_ends W.subdiv hu1 hu2 hadj
              (elemWallLayerVerts_mem_verts hodd hl huL) hme with h1 | h1
          · exact (hx1 (congrArg W.subdiv.vertMap h1)).elim
          · exact (hx2 (congrArg W.subdiv.vertMap h1)).elim
        · have heq_s : s(u1, u2) = s((elemWallLayerVerts h ℓ)[i]'hi,
              (elemWallLayerVerts h ℓ)[(i + 1) % (elemWallLayerVerts h ℓ).length]'(Nat.mod_lt _ (by omega))) := by
            by_contra hne
            exact W.subdiv.edgePath_disjoint u1 hu1 u2 hu2 hadj _
              (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem hi)) _
              (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem _))
              (elemWallLayerVerts_adj hodd hl i hi) hne x hxin hmeL
          have hboth : u1 ∈ elemWallLayerVerts h ℓ ∧ u2 ∈ elemWallLayerVerts h ℓ := by
            rcases Sym2.eq_iff.mp heq_s with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1 ▸ List.getElem_mem hi, h2 ▸ List.getElem_mem _⟩
            · exact ⟨h1 ▸ List.getElem_mem _, h2 ▸ List.getElem_mem hi⟩
          have hc_of : ∀ p (hv : p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false),
              gridVertex (2 * h) p.1 p.2 ∈ elemWallLayerVerts h ℓ → p ∈ elemWallLayerCoords h ℓ := by
            intro p hv hmp
            simp only [elemWallLayerVerts, List.mem_map] at hmp
            rcases hmp with ⟨q, hq, heq⟩
            have hqc := elemWallLayerCoords_not_corner hodd hl hq
            obtain ⟨h1, h2⟩ := gridVertex_inj hqc.2.1 hv.2.1 heq
            exact Prod.ext h1 h2 ▸ hq
          exact Or.inr ⟨k, hk, hc_of p1 hv1 hboth.1, hc_of p2 hv2 hboth.2⟩

/-- Extend a bridge path `Q` between `C.verts[ia]` and `C.verts[ib]` (with `Q.inner` disjoint from
`C.verts`) backward along `C` to `C.verts[ka]` and `C.verts[kb]`, yielding a simple path `P'` whose
internal vertices avoid `T.trackNodes Γ` and whose vertex set is covered by `C[ka..ia] ∪ Q ∪ C[kb..ib]`. -/
public lemma extend_bridge_to_track_nodes {S : Society} {R : Rendition} (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} {C : Cycle} (hCc : C.IsCycleIn S.graph)
    {ka ia kb ib : ℕ} (ha_le : ka ≤ ia) (hb_le : kb ≤ ib) (hia_kb : ia < kb)
    (hib_lt : ib < C.verts.length)
    (hka_max : ∀ m (hm : m < C.verts.length), ka < m → m ≤ ia → C.verts[m]'hm ∉ T.trackNodes Γ)
    (hkb_max : ∀ m (hm : m < C.verts.length), kb < m → m ≤ ib → C.verts[m]'hm ∉ T.trackNodes Γ)
    (htrack_sub : T.trackNodes Γ ⊆ {v | v ∈ C.verts})
    {Q : Path} (hQ : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQf : Q.first = C.verts[ia]'(by omega)) (hQl : Q.last = C.verts[ib]'hib_lt)
    (hQ_ne : Q.edges ≠ [])
    (hQ_in : ∀ x ∈ Q.inner, x ∉ C.verts) :
    ∃ P' : Path,
      P'.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      P'.edges ≠ [] ∧
      P'.first = C.verts[ka]'(by omega) ∧ P'.last = C.verts[kb]'(by omega) ∧
      (∀ v ∈ P'.inner, v ∉ T.trackNodes Γ) ∧
      (∀ x ∈ Q.inner, x ∈ P'.inner) ∧
      (∀ v ∈ P'.verts,
        (∃ m, ka ≤ m ∧ m ≤ ia ∧ ∃ hm : m < C.verts.length, v = C.verts[m]'hm) ∨
        v ∈ Q.inner ∨
        (∃ m, kb ≤ m ∧ m ≤ ib ∧ ∃ hm : m < C.verts.length, v = C.verts[m]'hm)) := by
  let Sa := cycleSubpath C ka ia
  let Sb := (cycleSubpath C kb ib).rev
  have hSa := cycleSubpath_spec hCc ha_le (by omega : ia < C.verts.length)
  have hSb0 := cycleSubpath_spec hCc hb_le hib_lt
  have hSb_in : Sb.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    path_rev_isPathIn' hSb0.1
  have hSb_f : Sb.first = C.verts[ib]'hib_lt := by
    have := path_verts_getElem_zero' hSb_in.1
    rw [← this]; simp only [Sb, Path.rev, List.getElem_reverse, Nat.sub_zero]
    rw [path_verts_getElem_last' hSb0.1.1]; exact hSb0.2.2.2.1
  have hSb_l : Sb.last = C.verts[kb]'(by omega) := by
    have := path_verts_getElem_last' hSb_in.1
    rw [← this]; simp only [Sb, Path.rev, List.length_reverse, List.getElem_reverse, Nat.sub_self]
    rw [path_verts_getElem_zero' hSb0.1.1]; exact hSb0.2.2.1
  have hSa_disj_Q : ∀ v ∈ Sa.verts, v ∈ Q.verts → v = Sa.last := by
    intro v hvS hvQ
    have hvC : v ∈ C.verts := by
      obtain ⟨m, _, _, hmlt, rfl⟩ := (hSa.2.2.2.2.2 v).mp hvS; exact List.getElem_mem hmlt
    by_contra hne
    have hv_ne_f : v ≠ Q.first := by rw [hQf, ← hSa.2.2.2.1]; exact hne
    have hv_ne_l : v ≠ Q.last := by
      rw [hQl]; intro heq
      obtain ⟨m, _, hm2, _, hm_eq⟩ := (hSa.2.2.2.2.2 v).mp hvS
      have := (List.Nodup.getElem_inj_iff hCc.2.2.1).mp (hm_eq.trans heq); omega
    have hvin : v ∈ Q.inner := by
      rcases List.mem_iff_getElem.mp hvQ with ⟨m, hm, rfl⟩
      have hm0 : 0 < m := by by_contra h0; exact hv_ne_f (by rw [← path_verts_getElem_zero' hQ.1]; congr 1; omega)
      have hml : m + 1 < Q.verts.length := by
        by_contra hge; exact hv_ne_l (by rw [← path_verts_getElem_last' hQ.1]; congr 1; omega)
      unfold Path.inner; rw [List.mem_iff_getElem]
      refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
      rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
    exact hQ_in v hvin hvC
  have hP1 := pathAppend_spec hSa.1 hQ (hSa.2.2.2.1.trans hQf.symm) hSa_disj_Q
  set P1 := pathAppend Sa Q
  have hP1_disj_Sb : ∀ v ∈ P1.verts, v ∈ Sb.verts → v = P1.last := by
    intro v hv1 hvSb
    have hvSb0 : v ∈ (cycleSubpath C kb ib).verts := by simpa [Sb, Path.rev] using hvSb
    obtain ⟨m, hm1, hm2, hmlt, rfl⟩ := (hSb0.2.2.2.2.2 v).mp hvSb0
    have hvC : C.verts[m]'hmlt ∈ C.verts := List.getElem_mem hmlt
    rw [hP1.2.2.1, hQl]
    rcases (hP1.2.2.2 _).mp hv1 with hvSa | hvQ
    · obtain ⟨m', _, hm'2, _, heq⟩ := (hSa.2.2.2.2.2 _).mp hvSa
      have := (List.Nodup.getElem_inj_iff hCc.2.2.1).mp heq; omega
    · by_contra hne
      have hv_ne_f : C.verts[m]'hmlt ≠ Q.first := by
        rw [hQf]; intro heq
        have := (List.Nodup.getElem_inj_iff hCc.2.2.1).mp heq; omega
      have hvin : C.verts[m]'hmlt ∈ Q.inner := by
        rcases List.mem_iff_getElem.mp hvQ with ⟨t, ht, ht_eq⟩
        have ht0 : 0 < t := by by_contra h0; exact hv_ne_f (by rw [← ht_eq, ← path_verts_getElem_zero' hQ.1]; congr 1; omega)
        have htl : t + 1 < Q.verts.length := by
          by_contra hge; exact hne (by rw [← ht_eq, ← hQl, ← path_verts_getElem_last' hQ.1]; congr 1; omega)
        unfold Path.inner; rw [List.mem_iff_getElem]
        refine ⟨t - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
        rw [List.getElem_dropLast, List.getElem_tail]; simpa [show t - 1 + 1 = t by omega] using ht_eq
      exact hQ_in _ hvin hvC
  have hP2 := pathAppend_spec hP1.1 hSb_in (hP1.2.2.1.trans (hQl.trans hSb_f.symm)) hP1_disj_Sb
  set P2 := pathAppend P1 Sb
  have hP2_ne : P2.edges ≠ [] := by
    intro h0; simp only [P2, P1, pathAppend, List.append_eq_nil_iff] at h0; exact hQ_ne h0.1.2
  refine ⟨P2, hP2.1, hP2_ne, hP2.2.1.trans (hP1.2.1.trans hSa.2.2.1), hP2.2.2.1.trans hSb_l, ?_, ?_, ?_⟩
  · intro v hv_in htr
    have hv_v : v ∈ P2.verts := List.mem_of_mem_tail (List.dropLast_subset _ hv_in)
    have hv_ne_f : v ≠ C.verts[ka]'(by omega) := fun heq => by
      rw [heq, ← hSa.2.2.1, ← hP1.2.1, ← hP2.2.1] at hv_in
      unfold Path.inner at hv_in
      rcases List.mem_iff_getElem.mp hv_in with ⟨m, hm, hm_eq⟩
      rw [List.getElem_dropLast, List.getElem_tail] at hm_eq
      have := (List.Nodup.getElem_inj_iff hP2.1.2.1).mp (hm_eq.trans (path_verts_getElem_zero' hP2.1.1).symm); omega
    have hv_ne_l : v ≠ C.verts[kb]'(by omega) := fun heq => by
      rw [heq, ← hSb_l, ← hP2.2.2.1] at hv_in
      unfold Path.inner at hv_in
      rcases List.mem_iff_getElem.mp hv_in with ⟨m, hm, hm_eq⟩
      rw [List.length_dropLast, List.length_tail] at hm
      rw [List.getElem_dropLast, List.getElem_tail] at hm_eq
      have := (List.Nodup.getElem_inj_iff hP2.1.2.1).mp (hm_eq.trans (path_verts_getElem_last' hP2.1.1).symm); omega
    rcases (hP2.2.2.2 v).mp hv_v with hv1 | hvSb
    · rcases (hP1.2.2.2 v).mp hv1 with hvSa | hvQ
      · obtain ⟨m, hm1, hm2, hmlt, rfl⟩ := (hSa.2.2.2.2.2 v).mp hvSa
        exact hka_max m hmlt (by by_contra hle; exact hv_ne_f (by congr 1; omega)) hm2 htr
      · have hvC := htrack_sub htr
        by_cases h1 : v = Q.first
        · rw [h1, hQf] at hv_ne_f htr
          exact hka_max ia (by omega) (by by_contra hle; exact hv_ne_f (by congr 1; omega)) le_rfl htr
        · by_cases h2 : v = Q.last
          · rw [h2, hQl] at hv_ne_l htr
            exact hkb_max ib hib_lt (by by_contra hle; exact hv_ne_l (by congr 1; omega)) le_rfl htr
          · rcases List.mem_iff_getElem.mp hvQ with ⟨m, hm, rfl⟩
            have hm0 : 0 < m := by by_contra h0; exact h1 (by rw [← path_verts_getElem_zero' hQ.1]; congr 1; omega)
            have hml : m + 1 < Q.verts.length := by
              by_contra hge; exact h2 (by rw [← path_verts_getElem_last' hQ.1]; congr 1; omega)
            exact hQ_in _ (by
              unfold Path.inner; rw [List.mem_iff_getElem]
              refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
              rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega) hvC
    · have hvSb0 : v ∈ (cycleSubpath C kb ib).verts := by simpa [Sb, Path.rev] using hvSb
      obtain ⟨m, hm1, hm2, hmlt, rfl⟩ := (hSb0.2.2.2.2.2 v).mp hvSb0
      exact hkb_max m hmlt (by by_contra hle; exact hv_ne_l (by congr 1; omega)) hm2 htr
  · intro x hxQ
    have hxQ_v : x ∈ Q.verts := List.mem_of_mem_tail (List.dropLast_subset _ hxQ)
    have hxP2 : x ∈ P2.verts := (hP2.2.2.2 x).mpr (Or.inl ((hP1.2.2.2 x).mpr (Or.inr hxQ_v)))
    have hx_nf : x ≠ P2.first := fun heq => hQ_in x hxQ (by
      rw [heq, hP2.2.1, hP1.2.1, hSa.2.2.1]; exact List.getElem_mem _)
    have hx_nl : x ≠ P2.last := fun heq => hQ_in x hxQ (by
      rw [heq, hP2.2.2.1, hSb_l]; exact List.getElem_mem _)
    rcases List.mem_iff_getElem.mp hxP2 with ⟨m, hm, rfl⟩
    have hm0 : 0 < m := by by_contra h0; exact hx_nf (by rw [← path_verts_getElem_zero' hP2.1.1]; congr 1; omega)
    have hml : m + 1 < P2.verts.length := by
      by_contra hge; exact hx_nl (by rw [← path_verts_getElem_last' hP2.1.1]; congr 1; omega)
    unfold Path.inner; rw [List.mem_iff_getElem]
    refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
  · intro v hv
    rcases (hP2.2.2.2 v).mp hv with hv1 | hvSb
    · rcases (hP1.2.2.2 v).mp hv1 with hvSa | hvQ
      · obtain ⟨m, hm1, hm2, hmlt, rfl⟩ := (hSa.2.2.2.2.2 v).mp hvSa
        exact Or.inl ⟨m, hm1, hm2, hmlt, rfl⟩
      · by_cases h1 : v = Q.first
        · exact Or.inl ⟨ia, ha_le, le_rfl, by omega, h1.trans hQf⟩
        · by_cases h2 : v = Q.last
          · exact Or.inr (Or.inr ⟨ib, hb_le, le_rfl, hib_lt, h2.trans hQl⟩)
          · rcases List.mem_iff_getElem.mp hvQ with ⟨m, hm, rfl⟩
            have hm0 : 0 < m := by by_contra h0; exact h1 (by rw [← path_verts_getElem_zero' hQ.1]; congr 1; omega)
            have hml : m + 1 < Q.verts.length := by
              by_contra hge; exact h2 (by rw [← path_verts_getElem_last' hQ.1]; congr 1; omega)
            refine Or.inr (Or.inl ?_)
            unfold Path.inner; rw [List.mem_iff_getElem]
            refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
            rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
    · have hvSb0 : v ∈ (cycleSubpath C kb ib).verts := by simpa [Sb, Path.rev] using hvSb
      obtain ⟨m, hm1, hm2, hmlt, rfl⟩ := (hSb0.2.2.2.2.2 v).mp hvSb0
      exact Or.inr (Or.inr ⟨m, hm1, hm2, hmlt, rfl⟩)

private lemma wall_layer_up_down_bridges {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 6)
    {C : Cycle} (hCv : C.verts = (B.layerCycle ℓ).verts) :
    let h := 6 * σ + 21
    let c0 := 2 * (σ + 7) + 8
    let c1 := c0 + 10
    let c2 := c0 + 20
    let c3 := c0 + 30
    let j0 := c0 + (ℓ - 1) % 2
    let j1 := c1 + ℓ % 2
    let j2 := c2 + (ℓ - 1) % 2
    let j3 := c3 + ℓ % 2
    ∃ P_up P_dn : Path,
      P_up.IsPathIn B.compassGraph {v | v < B.compassGraph.n} {e | e < B.compassGraph.m} ∧
      P_up.edges ≠ [] ∧
      P_up.first = B.subdiv.vertMap (gridVertex (2 * h) ℓ j0) ∧
      P_up.last = B.subdiv.vertMap (gridVertex (2 * h) ℓ j2) ∧
      (∀ x ∈ P_up.inner, x ∉ C.verts) ∧
      B.subdiv.vertMap (gridVertex (2 * h) 0 c0) ∈ P_up.inner ∧
      P_dn.IsPathIn B.compassGraph {v | v < B.compassGraph.n} {e | e < B.compassGraph.m} ∧
      P_dn.edges ≠ [] ∧
      P_dn.first = B.subdiv.vertMap (gridVertex (2 * h) ℓ j1) ∧
      P_dn.last = B.subdiv.vertMap (gridVertex (2 * h) ℓ j3) ∧
      (∀ x ∈ P_dn.inner, x ∉ C.verts) ∧
      B.subdiv.vertMap (gridVertex (2 * h) (σ + 7) (c1 + (σ + 7 - 1) % 2)) ∈ P_dn.inner ∧
      (∀ x ∈ P_up.inner, x ∉ P_dn.inner) := by
  let h := 6 * σ + 21
  have hh2 : 2 ≤ h := by omega
  have hodd : Odd h := ⟨3 * σ + 10, by omega⟩
  have hnc_int : ∀ r c, 1 ≤ r → r + 1 < h → c < 2 * h → isElemWallCorner h h r c = false := by
    intro r c _ _ _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨h1', _⟩ => by omega, fun ⟨h1', _⟩ => by omega⟩
  have hnc_row0 : ∀ c, c + 1 < 2 * h → isElemWallCorner h h 0 c = false := by
    intro c _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨_, h2'⟩ => by omega, fun ⟨h1', _⟩ => by omega⟩
  set c0 := 2 * (σ + 7) + 8
  set c1 := c0 + 10
  set c2 := c0 + 20
  set c3 := c0 + 30
  have hc0_ev : c0 % 2 = 0 := by omega
  have hc1_ev : c1 % 2 = 0 := by omega
  have hc2_ev : c2 % 2 = 0 := by omega
  have hc3_ev : c3 % 2 = 0 := by omega
  set j0 := c0 + (ℓ - 1) % 2
  set j1 := c1 + ℓ % 2
  set j2 := c2 + (ℓ - 1) % 2
  set j3 := c3 + ℓ % 2
  have hupS := upBridgeCoords_spec h1 hc0_ev hc2_ev (by omega)
  have hup_valid : ∀ p ∈ upBridgeCoords c0 c2 ℓ, p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
    intro p hp; have hm := hupS.2.2.2.2.2.1 p hp
    refine ⟨by omega, by omega, ?_⟩
    by_cases hp0 : p.1 = 0
    · rw [hp0]; exact hnc_row0 p.2 (by omega)
    · exact hnc_int p.1 p.2 (by omega) (by omega) (by omega)
  obtain ⟨P_up, _, hPup_in, hPup_f, hPup_l, hPup_v⟩ :=
    lift_coords_to_compass hh2 B (upBridgeCoords c0 c2 ℓ) (ℓ, j0) (ℓ, j2)
      hupS.1 hupS.2.1 hupS.2.2.1 hupS.2.2.2.2.1 hup_valid hupS.2.2.2.2.2.2
  have hdnS := downBridgeCoords_spec (by omega : ℓ < σ + 7) hc1_ev hc3_ev (by omega)
  have hdn_valid : ∀ p ∈ downBridgeCoords c1 c3 ℓ (σ + 7), p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
    intro p hp; have hm := hdnS.2.2.2.2.2.1 p hp
    exact ⟨by omega, by omega, hnc_int p.1 p.2 (by omega) (by omega) (by omega)⟩
  obtain ⟨P_dn, _, hPdn_in, hPdn_f, hPdn_l, hPdn_v⟩ :=
    lift_coords_to_compass hh2 B (downBridgeCoords c1 c3 ℓ (σ + 7)) (ℓ, j1) (ℓ, j3)
      hdnS.1 hdnS.2.1 hdnS.2.2.1 hdnS.2.2.2.2.1 hdn_valid hdnS.2.2.2.2.2.2
  have hPup_inner_av : ∀ x ∈ P_up.inner, x ∉ C.verts := by
    intro x hx hmem
    have hxV : x ∈ P_up.verts := List.mem_of_mem_tail (List.dropLast_subset _ hx)
    have hx_ne_f : x ≠ P_up.first := fun heq => by
      rw [heq] at hx; unfold Path.inner at hx
      rcases List.mem_iff_getElem.mp hx with ⟨m, hm, hm_eq⟩
      rw [List.getElem_dropLast, List.getElem_tail] at hm_eq
      have h0 := path_verts_getElem_zero' hPup_in.1
      have := (List.Nodup.getElem_inj_iff hPup_in.2.1).mp (hm_eq.trans h0.symm); omega
    have hx_ne_l : x ≠ P_up.last := fun heq => by
      rw [heq] at hx; unfold Path.inner at hx
      rcases List.mem_iff_getElem.mp hx with ⟨m, hm, hm_eq⟩
      rw [List.length_dropLast, List.length_tail] at hm
      rw [List.getElem_dropLast, List.getElem_tail] at hm_eq
      have hL := path_verts_getElem_last' hPup_in.1
      have := (List.Nodup.getElem_inj_iff hPup_in.2.1).mp (hm_eq.trans hL.symm); omega
    rw [hCv] at hmem
    rcases lifted_path_inter_layerCycle hodd (by omega : 2 * ℓ + 2 < h) B _ hup_valid
        hupS.2.2.2.2.2.2 hPup_v hxV hmem with ⟨p, hp, hpL, rfl⟩ | ⟨k, hk, hp1, hp2⟩
    · have hnc := elemWallLayerCoords_not_corner hodd (by omega : 2 * ℓ + 2 < h) hpL
      have hm := hupS.2.2.2.2.2.1 p hp
      rcases hm.2.2.2 (by omega) with rfl | rfl
      · exact hx_ne_f hPup_f.symm
      · exact hx_ne_l hPup_l.symm
    · have h1' := elemWallLayerCoords_not_corner hodd (by omega : 2 * ℓ + 2 < h) hp1
      have h2' := elemWallLayerCoords_not_corner hodd (by omega : 2 * ℓ + 2 < h) hp2
      have hm1 := hupS.2.2.2.2.2.1 _ (List.getElem_mem (show k < (upBridgeCoords c0 c2 ℓ).length by omega))
      have hm2 := hupS.2.2.2.2.2.1 _ (List.getElem_mem hk)
      have hst := hupS.2.2.2.2.2.2 k hk
      rcases hm1.2.2.2 (by omega) with he1 | he1 <;> rcases hm2.2.2.2 (by omega) with he2 | he2 <;>
        rw [he1, he2] at hst <;> unfold elemStep at hst <;> omega
  have hPdn_inner_av : ∀ x ∈ P_dn.inner, x ∉ C.verts := by
    intro x hx hmem
    have hxV : x ∈ P_dn.verts := List.mem_of_mem_tail (List.dropLast_subset _ hx)
    have hx_ne_f : x ≠ P_dn.first := fun heq => by
      rw [heq] at hx; unfold Path.inner at hx
      rcases List.mem_iff_getElem.mp hx with ⟨m, hm, hm_eq⟩
      rw [List.getElem_dropLast, List.getElem_tail] at hm_eq
      have h0 := path_verts_getElem_zero' hPdn_in.1
      have := (List.Nodup.getElem_inj_iff hPdn_in.2.1).mp (hm_eq.trans h0.symm); omega
    have hx_ne_l : x ≠ P_dn.last := fun heq => by
      rw [heq] at hx; unfold Path.inner at hx
      rcases List.mem_iff_getElem.mp hx with ⟨m, hm, hm_eq⟩
      rw [List.length_dropLast, List.length_tail] at hm
      rw [List.getElem_dropLast, List.getElem_tail] at hm_eq
      have hL := path_verts_getElem_last' hPdn_in.1
      have := (List.Nodup.getElem_inj_iff hPdn_in.2.1).mp (hm_eq.trans hL.symm); omega
    have hr_of : ∀ p, p ∈ elemWallLayerCoords h ℓ → ℓ ≤ p.1 → p.1 ≤ σ + 7 → c1 ≤ p.2 → p.2 ≤ c3 + 1 → p.1 = ℓ := by
      intro p hpL _ _ _ _
      unfold elemWallLayerCoords at hpL
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hpL
      rcases hpL with ((⟨k, _, heq⟩ | ⟨k, _, heq⟩) | ⟨k, _, heq⟩) | ⟨k, _, heq⟩
      · cases heq; rfl
      · split_ifs at heq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at heq <;>
          rcases heq with rfl | rfl <;> omega
      · cases heq; omega
      · split_ifs at heq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at heq <;>
          rcases heq with rfl | rfl <;> omega
    rw [hCv] at hmem
    rcases lifted_path_inter_layerCycle hodd (by omega : 2 * ℓ + 2 < h) B _ hdn_valid
        hdnS.2.2.2.2.2.2 hPdn_v hxV hmem with ⟨p, hp, hpL, rfl⟩ | ⟨k, hk, hp1, hp2⟩
    · have hm := hdnS.2.2.2.2.2.1 p hp
      rcases hm.2.2.2.2 (hr_of p hpL hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1) with rfl | rfl
      · exact hx_ne_f hPdn_f.symm
      · exact hx_ne_l hPdn_l.symm
    · have hm1 := hdnS.2.2.2.2.2.1 _ (List.getElem_mem (show k < (downBridgeCoords c1 c3 ℓ (σ + 7)).length by omega))
      have hm2 := hdnS.2.2.2.2.2.1 _ (List.getElem_mem hk)
      have hst := hdnS.2.2.2.2.2.2 k hk
      have hr1 := hr_of _ hp1 hm1.1 hm1.2.1 hm1.2.2.1 hm1.2.2.2.1
      have hr2 := hr_of _ hp2 hm2.1 hm2.2.1 hm2.2.2.1 hm2.2.2.2.1
      rcases hm1.2.2.2.2 hr1 with he1 | he1 <;> rcases hm2.2.2.2.2 hr2 with he2 | he2 <;>
        rw [he1, he2] at hst <;> unfold elemStep at hst <;> omega
  have hPup_ne : P_up.edges ≠ [] := by
    intro h0; have hlen1 : P_up.verts.length = 1 := by have := hPup_in.2.2.1; rw [h0] at this; simpa using this.symm
    have hfl : P_up.first = P_up.last := by
      rcases P_up with ⟨vs, es⟩; rcases vs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hlen1; rfl
    rw [hPup_f, hPup_l] at hfl
    have := B.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_int ℓ j0 (by omega) (by omega) (by omega)))
      _ (gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_int ℓ j2 (by omega) (by omega) (by omega))) hfl
    have := gridVertex_inj (by omega : j0 < 2 * h) (by omega : j2 < 2 * h) this; omega
  have hPdn_ne : P_dn.edges ≠ [] := by
    intro h0; have hlen1 : P_dn.verts.length = 1 := by have := hPdn_in.2.2.1; rw [h0] at this; simpa using this.symm
    have hfl : P_dn.first = P_dn.last := by
      rcases P_dn with ⟨vs, es⟩; rcases vs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hlen1; rfl
    rw [hPdn_f, hPdn_l] at hfl
    have := B.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_int ℓ j1 (by omega) (by omega) (by omega)))
      _ (gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_int ℓ j3 (by omega) (by omega) (by omega))) hfl
    have := gridVertex_inj (by omega : j1 < 2 * h) (by omega : j3 < 2 * h) this; omega
  have h0c0_up : B.subdiv.vertMap (gridVertex (2 * h) 0 c0) ∈ P_up.inner := by
    have hm : B.subdiv.vertMap (gridVertex (2 * h) 0 c0) ∈ P_up.verts :=
      (hPup_v _).mpr (Or.inl ⟨(0, c0), hupS.2.2.2.1, rfl⟩)
    have hnf : B.subdiv.vertMap (gridVertex (2 * h) 0 c0) ≠ P_up.first := by
      rw [hPup_f]; intro heq
      have := B.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_row0 c0 (by omega)))
        _ (gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_int ℓ j0 (by omega) (by omega) (by omega))) heq
      have := gridVertex_inj (by omega : c0 < 2 * h) (by omega : j0 < 2 * h) this; omega
    have hnl : B.subdiv.vertMap (gridVertex (2 * h) 0 c0) ≠ P_up.last := by
      rw [hPup_l]; intro heq
      have := B.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_row0 c0 (by omega)))
        _ (gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_int ℓ j2 (by omega) (by omega) (by omega))) heq
      have := gridVertex_inj (by omega : c0 < 2 * h) (by omega : j2 < 2 * h) this; omega
    rcases List.mem_iff_getElem.mp hm with ⟨m, hm', hmeq⟩
    have hm0 : 0 < m := by by_contra h0; exact hnf (by rw [← hmeq, ← path_verts_getElem_zero' hPup_in.1]; congr 1; omega)
    have hml : m + 1 < P_up.verts.length := by
      by_contra hge; exact hnl (by rw [← hmeq, ← path_verts_getElem_last' hPup_in.1]; congr 1; omega)
    unfold Path.inner; rw [List.mem_iff_getElem]
    exact ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega,
      by rw [List.getElem_dropLast, List.getElem_tail, ← hmeq]; congr 1; omega⟩
  have ht_dn : B.subdiv.vertMap (gridVertex (2 * h) (σ + 7) (c1 + (σ + 7 - 1) % 2)) ∈ P_dn.inner := by
    set target := B.subdiv.vertMap (gridVertex (2 * h) (σ + 7) (c1 + (σ + 7 - 1) % 2))
    have hm : target ∈ P_dn.verts := (hPdn_v _).mpr (Or.inl ⟨(σ + 7, c1 + (σ + 7 - 1) % 2), hdnS.2.2.2.1, rfl⟩)
    have hnf : target ≠ P_dn.first := by
      rw [hPdn_f]; intro heq
      have := B.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_int (σ + 7) _ (by omega) (by omega) (by omega)))
        _ (gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_int ℓ j1 (by omega) (by omega) (by omega))) heq
      have := gridVertex_inj (by omega : c1 + (σ + 7 - 1) % 2 < 2 * h) (by omega : j1 < 2 * h) this; omega
    have hnl : target ≠ P_dn.last := by
      rw [hPdn_l]; intro heq
      have := B.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_int (σ + 7) _ (by omega) (by omega) (by omega)))
        _ (gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc_int ℓ j3 (by omega) (by omega) (by omega))) heq
      have := gridVertex_inj (by omega : c1 + (σ + 7 - 1) % 2 < 2 * h) (by omega : j3 < 2 * h) this; omega
    rcases List.mem_iff_getElem.mp hm with ⟨m, hm', hmeq⟩
    have hm0 : 0 < m := by by_contra h0; exact hnf (by rw [← hmeq, ← path_verts_getElem_zero' hPdn_in.1]; congr 1; omega)
    have hml : m + 1 < P_dn.verts.length := by
      by_contra hge; exact hnl (by rw [← hmeq, ← path_verts_getElem_last' hPdn_in.1]; congr 1; omega)
    unfold Path.inner; rw [List.mem_iff_getElem]
    exact ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega,
      by rw [List.getElem_dropLast, List.getElem_tail, ← hmeq]; congr 1; omega⟩
  have hdisj_inner : ∀ x ∈ P_up.inner, x ∉ P_dn.inner := by
    intro x hx1 hx2
    have hx1V : x ∈ P_up.verts := List.mem_of_mem_tail (List.dropLast_subset _ hx1)
    have hx2V : x ∈ P_dn.verts := List.mem_of_mem_tail (List.dropLast_subset _ hx2)
    have hcs_disj : ∀ p ∈ upBridgeCoords c0 c2 ℓ, ∀ q ∈ downBridgeCoords c1 c3 ℓ (σ + 7), p ≠ q := by
      intro p hp q hq heq; subst heq
      have h1' := hupS.2.2.2.2.2.1 p hp
      have h2' := hdnS.2.2.2.2.2.1 p hq
      have hr : p.1 = ℓ := by omega
      rcases h1'.2.2.2 hr with h'1 | h'1 <;> rcases h2'.2.2.2.2 hr with h'2 | h'2 <;>
        (have := congrArg Prod.snd (h'1.symm.trans h'2); dsimp only at this; omega)
    have hvs_disj : ∀ u ∈ (upBridgeCoords c0 c2 ℓ).map (fun c => gridVertex (2 * h) c.1 c.2),
        u ∉ (downBridgeCoords c1 c3 ℓ (σ + 7)).map (fun c => gridVertex (2 * h) c.1 c.2) := by
      intro u hu1 hu2
      simp only [List.mem_map] at hu1 hu2
      rcases hu1 with ⟨p, hp, rfl⟩; rcases hu2 with ⟨q, hq, heq⟩
      obtain ⟨h1', h2'⟩ := gridVertex_inj (hup_valid p hp).2.1 (hdn_valid q hq).2.1 heq.symm
      exact hcs_disj p hp q hq (Prod.ext h1' h2')
    have hne_end1 : ∀ u ∈ (upBridgeCoords c0 c2 ℓ).map (fun c => gridVertex (2 * h) c.1 c.2),
        u ∈ elemWallVerts h h := fun u hu => by
      simp only [List.mem_map] at hu; rcases hu with ⟨p, hp, rfl⟩
      have hv := hup_valid p hp; exact gridVertex_mem_elemWallVerts hv.1 hv.2.1 hv.2.2
    have hne_end2 : ∀ u ∈ (downBridgeCoords c1 c3 ℓ (σ + 7)).map (fun c => gridVertex (2 * h) c.1 c.2),
        u ∈ elemWallVerts h h := fun u hu => by
      simp only [List.mem_map] at hu; rcases hu with ⟨p, hp, rfl⟩
      have hv := hdn_valid p hp; exact gridVertex_mem_elemWallVerts hv.1 hv.2.1 hv.2.2
    have hnd1 : ((upBridgeCoords c0 c2 ℓ).map fun c => gridVertex (2 * h) c.1 c.2).Nodup :=
      hupS.2.2.2.2.1.map_on fun a ha b hb heq => by
        obtain ⟨h1', h2'⟩ := gridVertex_inj (hup_valid a ha).2.1 (hup_valid b hb).2.1 heq; exact Prod.ext h1' h2'
    have hnd2 : ((downBridgeCoords c1 c3 ℓ (σ + 7)).map fun c => gridVertex (2 * h) c.1 c.2).Nodup :=
      hdnS.2.2.2.2.1.map_on fun a ha b hb heq => by
        obtain ⟨h1', h2'⟩ := gridVertex_inj (hdn_valid a ha).2.1 (hdn_valid b hb).2.1 heq; exact Prod.ext h1' h2'
    have hadj1 : ∀ i (hi : i + 1 < ((upBridgeCoords c0 c2 ℓ).map fun c => gridVertex (2 * h) c.1 c.2).length),
        (elemWallAdj h h).Adj
          (((upBridgeCoords c0 c2 ℓ).map fun c => gridVertex (2 * h) c.1 c.2)[i]'(by omega))
          (((upBridgeCoords c0 c2 ℓ).map fun c => gridVertex (2 * h) c.1 c.2)[i + 1]'hi) := fun i hi => by
      have hi' : i + 1 < (upBridgeCoords c0 c2 ℓ).length := by simpa using hi
      simp only [List.getElem_map]
      have ha := hup_valid _ (List.getElem_mem (show i < (upBridgeCoords c0 c2 ℓ).length by omega))
      have hb := hup_valid _ (List.getElem_mem hi')
      exact ⟨_, _, _, _, rfl, rfl, ha.1, ha.2.1, hb.1, hb.2.1, ha.2.2, hb.2.2, hupS.2.2.2.2.2.2 i hi'⟩
    have hadj2 : ∀ i (hi : i + 1 < ((downBridgeCoords c1 c3 ℓ (σ + 7)).map fun c => gridVertex (2 * h) c.1 c.2).length),
        (elemWallAdj h h).Adj
          (((downBridgeCoords c1 c3 ℓ (σ + 7)).map fun c => gridVertex (2 * h) c.1 c.2)[i]'(by omega))
          (((downBridgeCoords c1 c3 ℓ (σ + 7)).map fun c => gridVertex (2 * h) c.1 c.2)[i + 1]'hi) := fun i hi => by
      have hi' : i + 1 < (downBridgeCoords c1 c3 ℓ (σ + 7)).length := by simpa using hi
      simp only [List.getElem_map]
      have ha := hdn_valid _ (List.getElem_mem (show i < (downBridgeCoords c1 c3 ℓ (σ + 7)).length by omega))
      have hb := hdn_valid _ (List.getElem_mem hi')
      exact ⟨_, _, _, _, rfl, rfl, ha.1, ha.2.1, hb.1, hb.2.1, ha.2.2, hb.2.2, hdnS.2.2.2.2.2.2 i hi'⟩
    have hdisjP := B.subdiv.liftElemPath_disjoint
      (by simp [hupS.1]) hne_end1 hnd1 hadj1
      (by simp [hdnS.1]) hne_end2 hnd2 hadj2 hvs_disj
    have hx1L : x ∈ (B.subdiv.liftElemPath ((upBridgeCoords c0 c2 ℓ).map fun c => gridVertex (2 * h) c.1 c.2)).verts := by
      rw [(B.subdiv.liftElemPath_spec _ (by simp [hupS.1]) hne_end1 hnd1 hadj1).2.2.2.1]
      rcases (hPup_v x).mp hx1V with ⟨p, hp, rfl⟩ | ⟨k, hk, hme⟩
      · exact Or.inl ⟨gridVertex (2 * h) p.1 p.2, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
      · exact Or.inr ⟨k, by simpa using hk, by simpa using hme⟩
    have hx2L : x ∈ (B.subdiv.liftElemPath ((downBridgeCoords c1 c3 ℓ (σ + 7)).map fun c => gridVertex (2 * h) c.1 c.2)).verts := by
      rw [(B.subdiv.liftElemPath_spec _ (by simp [hdnS.1]) hne_end2 hnd2 hadj2).2.2.2.1]
      rcases (hPdn_v x).mp hx2V with ⟨p, hp, rfl⟩ | ⟨k, hk, hme⟩
      · exact Or.inl ⟨gridVertex (2 * h) p.1 p.2, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
      · exact Or.inr ⟨k, by simpa using hk, by simpa using hme⟩
    exact Set.disjoint_left.mp hdisjP hx1L hx2L
  exact ⟨P_up, P_dn, hPup_in, hPup_ne, hPup_f, hPup_l, hPup_inner_av, h0c0_up,
    hPdn_in, hPdn_ne, hPdn_f, hPdn_l, hPdn_inner_av, ht_dn, hdisj_inner⟩

public lemma elemWallLayerCoords_mem_top {h ℓ j : ℕ} (hl : 2 * ℓ + 2 < h)
    (hj1 : 2 * ℓ + ℓ % 2 ≤ j) (hj2 : j ≤ 2 * (h - 1 - ℓ) + ℓ % 2) :
    (ℓ, j) ∈ elemWallLayerCoords h ℓ := by
  unfold elemWallLayerCoords
  simp only [List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨j - (2 * ℓ + ℓ % 2), by omega, Prod.ext rfl (by omega)⟩))

private lemma wall_pout_on_outer {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition B.compassSociety) (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap B.compassSociety R_cyl)
    {z_out : Fin T.map.F} (hz_out_sf : T.map.SameFace z_out T.outerFlag)
    (hz_out_lab : T.map.lab z_out = some (B.corner 0))
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 6)
    {C : Cycle} (hCv : C.verts = (B.layerCycle ℓ).verts)
    (hG : Rendition.IsGrounded B.compassSociety R_cyl C)
    (hAv : Rendition.AvoidsCenter R_cyl C)
    (arcChoice : Fin R_cyl.cells.length → Bool)
    {P_out' : Path}
    (hPout_in : P_out'.IsPathIn B.compassGraph {v | v < B.compassGraph.n} {e | e < B.compassGraph.m})
    (hPout_ne : P_out'.edges ≠ [])
    (hPout_inner : ∀ v ∈ P_out'.inner, v ∉ T.trackNodes (T.fullTrace hR_cyl hG hAv))
    (h0c0_Pout : B.subdiv.vertMap (gridVertex (2 * (6 * σ + 21)) 0 (2 * (σ + 7) + 8)) ∈ P_out'.inner) :
    ∀ e ∈ P_out'.edges, ∃ he : e < B.compassGraph.m,
      T.map.SameFaceSide (T.fullTrace hR_cyl hG hAv) T.outerFlag
        (T.shrunkFace arcChoice (Rendition.cellOfEdge hR_cyl he)) := by
  let h := 6 * σ + 21
  have hh2 : 2 ≤ h := by omega
  have hodd : Odd h := ⟨3 * σ + 10, by omega⟩
  have hnc_row0 : ∀ c, c + 1 < 2 * h → isElemWallCorner h h 0 c = false := by
    intro c _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨_, h2'⟩ => by omega, fun ⟨h1', _⟩ => by omega⟩
  set c0 := 2 * (σ + 7) + 8
  set Γ := T.fullTrace hR_cyl hG hAv
  have hΓ_cyc : T.map.IsCycle Γ := T.fullTrace_isCycle hR_cyl hG hAv
  let row0cs : List (ℕ × ℕ) := (List.range (c0 + 1)).map fun k => (0, k)
  have hrow0_valid : ∀ p ∈ row0cs, p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
    intro p hp; simp only [row0cs, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩; exact ⟨by omega, by omega, hnc_row0 k (by omega)⟩
  have hrow0_step : ∀ k (hk : k + 1 < row0cs.length), elemStep (row0cs[k]'(by omega)) (row0cs[k + 1]'hk) := by
    intro k hk; simp only [row0cs, List.getElem_map, List.getElem_range]; exact Or.inl ⟨rfl, Or.inl rfl⟩
  obtain ⟨Q0, _, hQ0_in, hQ0_f, hQ0_l, hQ0_v⟩ := lift_coords_to_compass hh2 B row0cs (0, 0) (0, c0)
    (by simp [row0cs])
    (by simp [row0cs, List.range_succ_eq_map])
    (by have : row0cs.getLastD (0, 0) = (0, c0) := by
          have hne : row0cs ≠ [] := by simp [row0cs]
          have hgl2 : ∀ (l : List (ℕ × ℕ)) (hl : l ≠ []), l.getLastD (0, 0) = l.getLast hl := by
            intro l; induction l with
            | nil => intro h; exact (h rfl).elim
            | cons a t iht => intro _; cases t with | nil => rfl | cons b s => exact iht (List.cons_ne_nil _ _)
          rw [hgl2 _ hne, List.getLast_eq_getElem hne]; simp [row0cs]
        exact this)
    (List.nodup_range.map fun x y hxy => by injection hxy) hrow0_valid hrow0_step
  have hQ0_nt : ∀ v ∈ Q0.verts, v ∉ T.trackNodes Γ := fun v hv htr => by
    have hmem := T.trackNodes_fullTrace_subset hR_cyl hG hAv htr
    rw [hCv] at hmem
    rcases lifted_path_inter_layerCycle hodd (by omega : 2 * ℓ + 2 < h) B row0cs hrow0_valid hrow0_step hQ0_v hv hmem with
        ⟨p, hp, hpL, _⟩ | ⟨k, hk, hp1, _⟩
    · have hnc := elemWallLayerCoords_not_corner hodd (by omega : 2 * ℓ + 2 < h) hpL
      simp only [row0cs, List.mem_map, List.mem_range] at hp; rcases hp with ⟨_, _, rfl⟩; omega
    · have hnc := elemWallLayerCoords_not_corner hodd (by omega : 2 * ℓ + 2 < h) hp1
      have hm := List.getElem_mem (show k < row0cs.length by omega)
      simp only [row0cs, List.mem_map, List.mem_range] at hm; rcases hm with ⟨_, _, hEq⟩; rw [← hEq] at hnc; omega
  exact path_edges_on_side_of_connecting_path hR_cyl hCyl T hΓ_cyc arcChoice hPout_in hPout_ne hPout_inner
    hQ0_in hQ0_nt (hQ0_f.symm ▸ hz_out_lab)
    ((Map.sameFace_iff_eqvGen.mp hz_out_sf.symm).mono fun _ _ h => Or.inl h)
    (hQ0_l.symm ▸ h0c0_Pout)

private lemma wall_pin_on_outer {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition B.compassSociety) (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap B.compassSociety R_cyl)
    {C_core : Cycle} (hC_core_v : C_core.verts = (B.layerCycle (σ + 7)).verts)
    (hC_core_c : C_core.IsCycleIn B.compassGraph)
    {w_core : ℕ} (hw_core_C : w_core ∈ C_core.verts)
    {z_core : Fin T.map.F} (hz_core_sf : T.map.SameFace z_core T.centerFlag)
    (hz_core_lab : T.map.lab z_core = some w_core)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 6)
    {C : Cycle} (hCv : C.verts = (B.layerCycle ℓ).verts)
    (hG : Rendition.IsGrounded B.compassSociety R_cyl C)
    (hAv : Rendition.AvoidsCenter R_cyl C)
    (hco : T.map.SameFaceSide (T.fullTrace hR_cyl hG hAv) T.outerFlag T.centerFlag)
    (arcChoice : Fin R_cyl.cells.length → Bool)
    {P_in' : Path}
    (hPin_in : P_in'.IsPathIn B.compassGraph {v | v < B.compassGraph.n} {e | e < B.compassGraph.m})
    (hPin_ne : P_in'.edges ≠ [])
    (hPin_inner : ∀ v ∈ P_in'.inner, v ∉ T.trackNodes (T.fullTrace hR_cyl hG hAv))
    (ht_Pin_in : B.subdiv.vertMap (gridVertex (2 * (6 * σ + 21)) (σ + 7)
        ((2 * (σ + 7) + 8 + 10) + (σ + 7 - 1) % 2)) ∈ P_in'.inner) :
    ∀ e ∈ P_in'.edges, ∃ he : e < B.compassGraph.m,
      T.map.SameFaceSide (T.fullTrace hR_cyl hG hAv) T.outerFlag
        (T.shrunkFace arcChoice (Rendition.cellOfEdge hR_cyl he)) := by
  let h := 6 * σ + 21
  have hodd : Odd h := ⟨3 * σ + 10, by omega⟩
  set c1 := 2 * (σ + 7) + 8 + 10
  set Γ := T.fullTrace hR_cyl hG hAv
  have hΓ_cyc : T.map.IsCycle Γ := T.fullTrace_isCycle hR_cyl hG hAv
  set target := B.subdiv.vertMap (gridVertex (2 * h) (σ + 7) (c1 + (σ + 7 - 1) % 2))
  have ht_core : target ∈ C_core.verts := by
    dsimp only [target]
    rw [hC_core_v, (B.layerCycle_spec hodd (by omega : 2 * (σ + 7) + 2 < h)).2.1]
    left; refine ⟨gridVertex (2 * h) (σ + 7) (c1 + (σ + 7 - 1) % 2), ?_, rfl⟩
    exact List.mem_map.mpr ⟨(σ + 7, c1 + (σ + 7 - 1) % 2),
      elemWallLayerCoords_mem_top (by omega) (by omega) (by omega), rfl⟩
  have hCcore_nt : ∀ v ∈ C_core.verts, v ∉ T.trackNodes Γ := fun v hv htr => by
    have hdisj := Set.disjoint_left.mp (B.layerCycle_disjoint hodd (by omega : 2 * ℓ + 2 < h) (by omega : 2 * (σ + 7) + 2 < h) (by omega))
    exact hdisj (hCv ▸ T.trackNodes_fullTrace_subset hR_cyl hG hAv htr) (hC_core_v ▸ hv)
  have hreach_core := adjAvoid_of_cycle T hC_core_c hCcore_nt hw_core_C ht_core
  have hcore_on_out := reach_avoids_track_on_side hR_cyl hCyl T hΓ_cyc arcChoice (hCcore_nt w_core hw_core_C)
    hz_core_lab (Relation.EqvGen.trans _ T.centerFlag _ hco
      ((Map.sameFace_iff_eqvGen.mp hz_core_sf.symm).mono fun _ _ h => Or.inl h)) hreach_core
  have ht_Pin : target ∈ P_in'.verts := List.mem_of_mem_tail (List.dropLast_subset _ ht_Pin_in)
  rcases List.mem_iff_getElem.mp ht_Pin with ⟨t, ht, ht_eq⟩
  have hEL := hPin_in.2.2.1
  have hEpos : 0 < P_in'.edges.length := List.length_pos_of_ne_nil hPin_ne
  have hex_inc : ∃ k_inc : Fin P_in'.edges.length,
      target ∈ R_cyl.cells[Rendition.cellOfEdge hR_cyl (hPin_in.2.2.2.2 k_inc).1].verts := by
    by_cases hlt : t < P_in'.edges.length
    · refine ⟨⟨t, hlt⟩, ?_⟩
      have hends := hR_cyl.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR_cyl (hPin_in.2.2.2.2 ⟨t, hlt⟩).1)
      have hj := (hPin_in.2.2.2.2 ⟨t, hlt⟩).2.2
      rw [List.getD_eq_getElem _ _ ht, ht_eq] at hj
      rcases hj with ⟨h1', _⟩ | ⟨_, h2'⟩; exact h1' ▸ hends.2.1; exact h2' ▸ hends.2.2
    · have ht1 : t - 1 < P_in'.edges.length := by omega
      refine ⟨⟨t - 1, ht1⟩, ?_⟩
      have hends := hR_cyl.edge_ends_in_cell (List.getElem_mem _) (Rendition.cellOfEdge_mem hR_cyl (hPin_in.2.2.2.2 ⟨t - 1, ht1⟩).1)
      have hj := (hPin_in.2.2.2.2 ⟨t - 1, ht1⟩).2.2
      have heq : t - 1 + 1 = t := by omega
      rw [heq, List.getD_eq_getElem _ _ ht, ht_eq] at hj
      rcases hj with ⟨_, h2'⟩ | ⟨h1', _⟩; exact h2' ▸ hends.2.2; exact h1' ▸ hends.2.1
  obtain ⟨k_inc, hk_inc⟩ := hex_inc
  have hk_side := hcore_on_out.2.2 _ hk_inc
  intro e he
  rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
  exact ⟨(hPin_in.2.2.2.2 ⟨j, hj⟩).1,
    Relation.EqvGen.trans _ _ _ hk_side (path_edges_same_side hR_cyl hCyl T hΓ_cyc arcChoice hPin_in hPin_inner k_inc.2 hj)⟩

private lemma wall_layer_separates_center {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition B.compassSociety) (hCyl : R_cyl.IsCylindrical) (hOrd : R_cyl.IsOrdinary)
    (T : TracedMap B.compassSociety R_cyl)
    {C_core : Cycle} (hC_core_v : C_core.verts = (B.layerCycle (σ + 7)).verts)
    (hC_core_c : C_core.IsCycleIn B.compassGraph)
    {w_core : ℕ} (hw_core_C : w_core ∈ C_core.verts)
    {z_core : Fin T.map.F} (hz_core_sf : T.map.SameFace z_core T.centerFlag)
    (hz_core_lab : T.map.lab z_core = some w_core)
    {z_out : Fin T.map.F} (hz_out_sf : T.map.SameFace z_out T.outerFlag)
    (hz_out_lab : T.map.lab z_out = some (B.corner 0))
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 6)
    {C : Cycle} (hCv : C.verts = (B.layerCycle ℓ).verts) (hCc : C.IsCycleIn B.compassGraph)
    (hG : Rendition.IsGrounded B.compassSociety R_cyl C)
    (hAv : Rendition.AvoidsCenter R_cyl C) :
    T.SeparatesCenter (T.fullTrace hR_cyl hG hAv) := by
  classical
  let h := 6 * σ + 21
  have hh2 : 2 ≤ h := by omega
  have hodd : Odd h := ⟨3 * σ + 10, by omega⟩
  have hnc_int : ∀ r c, 1 ≤ r → r + 1 < h → c < 2 * h → isElemWallCorner h h r c = false := by
    intro r c _ _ _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨h1, _⟩ => by omega, fun ⟨h1, _⟩ => by omega⟩
  have hnc_row0 : ∀ c, c + 1 < 2 * h → isElemWallCorner h h 0 c = false := by
    intro c _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨_, h2⟩ => by omega, fun ⟨h1, _⟩ => by omega⟩
  set c0 := 2 * (σ + 7) + 8
  set c1 := c0 + 10
  set c2 := c0 + 20
  set c3 := c0 + 30
  have hc0_ev : c0 % 2 = 0 := by omega
  have hc1_ev : c1 % 2 = 0 := by omega
  have hc2_ev : c2 % 2 = 0 := by omega
  have hc3_ev : c3 % 2 = 0 := by omega
  set Γ := T.fullTrace hR_cyl hG hAv
  have hΓ_cyc : T.map.IsCycle Γ := T.fullTrace_isCycle hR_cyl hG hAv
  have hΓ_labs := T.fullTrace_labs hR_cyl hG hAv
  have hΓ_track := T.trackNodes_fullTrace hR_cyl hG hAv
  have hΓ_lab_ex : ∀ c ∈ Γ, ∃ v, T.map.lab c = some v := by
    intro c hc
    have hmem : T.map.lab c ∈ (Rendition.cycleNodes R_cyl C).map some :=
      hΓ_labs.1 ▸ List.mem_map.mpr ⟨c, hc, rfl⟩
    rcases List.mem_map.mp hmem with ⟨v, _, hv⟩
    exact ⟨v, hv.symm⟩
  intro hnot_sep
  have hco : T.map.SameFaceSide Γ T.outerFlag T.centerFlag := hnot_sep.symm
  set j0 := c0 + (ℓ - 1) % 2
  set j1 := c1 + ℓ % 2
  set j2 := c2 + (ℓ - 1) % 2
  set j3 := c3 + ℓ % 2
  obtain ⟨P_up, P_dn, hPup_in, hPup_ne, hPup_f, hPup_l, hPup_inner_av, h0c0_up,
      hPdn_in, hPdn_ne, hPdn_f, hPdn_l, hPdn_inner_av, ht_dn, hdisj_inner⟩ :=
    wall_layer_up_down_bridges hσ B h1 h2 hCv
  have hmem_top_C : ∀ j, 2 * ℓ + 1 ≤ j → j ≤ 2 * (h - 1 - ℓ) - 1 →
      B.subdiv.vertMap (gridVertex (2 * h) ℓ j) ∈ C.verts := by
    intro j hj1 hj2
    rw [hCv, (B.layerCycle_spec hodd (by omega : 2 * ℓ + 2 < h)).2.1]
    left; refine ⟨gridVertex (2 * h) ℓ j, ?_, rfl⟩
    simp only [elemWallLayerVerts, List.mem_map, elemWallLayerCoords, List.mem_append, List.mem_range]
    exact ⟨(ℓ, j), Or.inl (Or.inl (Or.inl ⟨j - (2 * ℓ + ℓ % 2), by omega, by congr 1; omega⟩)), rfl⟩
  have hfind_last : ∀ a j, 2 * ℓ + 1 ≤ a → a + 3 ≤ j → j ≤ 2 * (h - 1 - ℓ) - 1 →
      ∃ k : ℕ, ∃ hk : k < C.verts.length,
        C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ a)) ≤ k ∧
        k ≤ C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ j)) ∧
        C.verts[k]'hk ∈ T.trackNodes Γ ∧
        ∀ m (hm : m < C.verts.length), k < m →
          m ≤ C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ j)) →
          C.verts[m]'hm ∉ T.trackNodes Γ := by
    intro a j ha1 haj hj2
    set iLo := C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ a))
    set iHi := C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ j))
    have hle_a3 : C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ (a + 3))) ≤ iHi := by
      by_cases hEq : a + 3 = j
      · rw [hEq]
      · apply Nat.le_of_lt
        dsimp only [iHi]
        rw [hCv]
        exact layerCycle_top_idxOf_mono hodd (by omega) B (by omega) (by omega) hj2
    obtain ⟨kn, hkn_lt, hkn_lo, hkn_hi, hkn_node⟩ := top_row_segment_has_node hodd h1 (by omega)
      ha1 (by omega : a + 3 ≤ 2 * (h - 1 - ℓ) - 1) B hR_cyl hOrd hCv hCc
    have hkn_tr : C.verts[kn]'hkn_lt ∈ T.trackNodes Γ := by
      rw [hΓ_track]; simp only [Rendition.cycleNodes, List.mem_filter, decide_eq_true_eq]
      exact ⟨List.getElem_mem hkn_lt, hkn_node⟩
    let S_idx : Finset ℕ := (Finset.Icc iLo iHi).filter fun m =>
      ∃ hm : m < C.verts.length, C.verts[m]'hm ∈ T.trackNodes Γ
    have hne_S : S_idx.Nonempty :=
      ⟨kn, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkn_lo, hkn_hi.trans hle_a3⟩, hkn_lt, hkn_tr⟩⟩
    let k := S_idx.max' hne_S
    have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S_idx hne_S)
    obtain ⟨hk_lt, hk_tr⟩ := hk_mem.2
    have hk_lo : iLo ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
    have hk_hi : k ≤ iHi := (Finset.mem_Icc.mp hk_mem.1).2
    refine ⟨k, hk_lt, hk_lo, hk_hi, hk_tr, fun m hm hkm hmhi hmtr => ?_⟩
    have hle := Finset.le_max' S_idx m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmhi⟩, hm, hmtr⟩)
    omega
  obtain ⟨k0, hk0_lt, hk0_lo, hk0_hi, hk0_tr, hk0_max⟩ := hfind_last (c0 - 5) j0 (by omega) (by omega) (by omega)
  obtain ⟨k1, hk1_lt, hk1_lo, hk1_hi, hk1_tr, hk1_max⟩ := hfind_last (c1 - 5) j1 (by omega) (by omega) (by omega)
  obtain ⟨k2, hk2_lt, hk2_lo, hk2_hi, hk2_tr, hk2_max⟩ := hfind_last (c2 - 5) j2 (by omega) (by omega) (by omega)
  obtain ⟨k3, hk3_lt, hk3_lo, hk3_hi, hk3_tr, hk3_max⟩ := hfind_last (c3 - 5) j3 (by omega) (by omega) (by omega)
  have hmono : ∀ a b, 2 * ℓ + 1 ≤ a → a < b → b ≤ 2 * (h - 1 - ℓ) - 1 →
      C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ a)) <
      C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ b)) := fun a b ha hab hb => by
    rw [hCv]; exact layerCycle_top_idxOf_mono hodd (by omega) B ha hab hb
  have hlt_j0_k1 : C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ j0)) < k1 :=
    lt_of_lt_of_le (hmono j0 (c1 - 5) (by omega) (by omega) (by omega)) hk1_lo
  have hlt_j1_k2 : C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ j1)) < k2 :=
    lt_of_lt_of_le (hmono j1 (c2 - 5) (by omega) (by omega) (by omega)) hk2_lo
  have hlt_j2_k3 : C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ j2)) < k3 :=
    lt_of_lt_of_le (hmono j2 (c3 - 5) (by omega) (by omega) (by omega)) hk3_lo
  have hk01 : k0 < k1 := lt_of_le_of_lt hk0_hi hlt_j0_k1
  have hk12 : k1 < k2 := lt_of_le_of_lt hk1_hi hlt_j1_k2
  have hk23 : k2 < k3 := lt_of_le_of_lt hk2_hi hlt_j2_k3
  have hidx_eq : ∀ j, 2 * ℓ + 1 ≤ j → j ≤ 2 * (h - 1 - ℓ) - 1 →
      ∃ hj : C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ j)) < C.verts.length,
        C.verts[C.verts.idxOf (B.subdiv.vertMap (gridVertex (2 * h) ℓ j))]'hj =
          B.subdiv.vertMap (gridVertex (2 * h) ℓ j) := fun j hj1 hj2 =>
    ⟨List.idxOf_lt_length_iff.mpr (hmem_top_C j hj1 hj2), List.getElem_idxOf _⟩
  obtain ⟨hj0_lt, hj0_eq⟩ := hidx_eq j0 (by omega) (by omega)
  obtain ⟨hj1_lt, hj1_eq⟩ := hidx_eq j1 (by omega) (by omega)
  obtain ⟨hj2_lt, hj2_eq⟩ := hidx_eq j2 (by omega) (by omega)
  obtain ⟨hj3_lt, hj3_eq⟩ := hidx_eq j3 (by omega) (by omega)
  obtain ⟨P_out', hPout_in, hPout_ne, hPout_f, hPout_l, hPout_inner, hPout_up, hPout_mem⟩ :=
    extend_bridge_to_track_nodes T hCc hk0_hi hk2_hi
      (lt_of_lt_of_le (hmono j0 (c2 - 5) (by omega) (by omega) (by omega)) hk2_lo) hj2_lt
      hk0_max hk2_max (T.trackNodes_fullTrace_subset hR_cyl hG hAv) hPup_in
      (hPup_f.trans hj0_eq.symm) (hPup_l.trans hj2_eq.symm) hPup_ne hPup_inner_av
  obtain ⟨P_in', hPin_in, hPin_ne, hPin_f, hPin_l, hPin_inner, hPin_dn, hPin_mem⟩ :=
    extend_bridge_to_track_nodes T hCc hk1_hi hk3_hi
      (lt_of_lt_of_le (hmono j1 (c3 - 5) (by omega) (by omega) (by omega)) hk3_lo) hj3_lt
      hk1_max hk3_max (T.trackNodes_fullTrace_subset hR_cyl hG hAv) hPdn_in
      (hPdn_f.trans hj1_eq.symm) (hPdn_l.trans hj3_eq.symm) hPdn_ne hPdn_inner_av
  let arcChoice : Fin R_cyl.cells.length → Bool := fun _ => false
  have hPout_side : ∀ e ∈ P_out'.edges, ∃ he : e < B.compassGraph.m,
      T.map.SameFaceSide Γ T.outerFlag (T.shrunkFace arcChoice (Rendition.cellOfEdge hR_cyl he)) :=
    wall_pout_on_outer hσ B hR_cyl hCyl T hz_out_sf hz_out_lab h1 h2 hCv hG hAv arcChoice
      hPout_in hPout_ne hPout_inner (hPout_up _ h0c0_up)
  have hPin_side : ∀ e ∈ P_in'.edges, ∃ he : e < B.compassGraph.m,
      T.map.SameFaceSide Γ T.outerFlag (T.shrunkFace arcChoice (Rendition.cellOfEdge hR_cyl he)) :=
    wall_pin_on_outer hσ B hR_cyl hCyl T hC_core_v hC_core_c hw_core_C hz_core_sf hz_core_lab
      h1 h2 hCv hG hAv hco arcChoice hPin_in hPin_ne hPin_inner (hPin_dn _ ht_dn)
  have hcn_sub : (Rendition.cycleNodes R_cyl C).Sublist C.verts := Rendition.cycleNodes_sublist_verts R_cyl C
  have hcn_len : (Rendition.cycleNodes R_cyl C).length = Γ.length := (T.fullTrace_length hR_cyl hG hAv).symm
  have hidx_Γ : ∀ (k : ℕ) (hk : k < C.verts.length) (htr : C.verts[k]'hk ∈ T.trackNodes Γ),
      let idx := (Rendition.cycleNodes R_cyl C).idxOf (C.verts[k]'hk)
      ∃ hlt : idx < Γ.length, T.map.lab (Γ[idx]'hlt) = some (C.verts[k]'hk) := by
    intro k hk htr
    have hmem : C.verts[k]'hk ∈ Rendition.cycleNodes R_cyl C := by rwa [hΓ_track] at htr
    have hlt' : (Rendition.cycleNodes R_cyl C).idxOf (C.verts[k]'hk) < (Rendition.cycleNodes R_cyl C).length :=
      List.idxOf_lt_length_iff.mpr hmem
    refine ⟨hcn_len ▸ hlt', ?_⟩
    have hget := congrArg (fun l => l[(Rendition.cycleNodes R_cyl C).idxOf (C.verts[k]'hk)]?) hΓ_labs.1
    rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hcn_len ▸ hlt'),
        List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt')] at hget
    simp only [List.getElem_map, Option.some.injEq] at hget
    rw [hget, List.getElem_idxOf hlt']
  obtain ⟨hi0, hl0⟩ := hidx_Γ k0 hk0_lt hk0_tr
  obtain ⟨hi1, hl1⟩ := hidx_Γ k1 hk1_lt hk1_tr
  obtain ⟨hi2, hl2⟩ := hidx_Γ k2 hk2_lt hk2_tr
  obtain ⟨hi3, hl3⟩ := hidx_Γ k3 hk3_lt hk3_tr
  have hidx_mono : ∀ {a b : ℕ} (ha : a < C.verts.length) (hb : b < C.verts.length),
      C.verts[a]'ha ∈ T.trackNodes Γ → C.verts[b]'hb ∈ T.trackNodes Γ → a < b →
      (Rendition.cycleNodes R_cyl C).idxOf (C.verts[a]'ha) <
      (Rendition.cycleNodes R_cyl C).idxOf (C.verts[b]'hb) := by
    intro a b ha hb hta htb hab
    rw [hΓ_track] at hta htb
    exact idxOf_sublist_mono hcn_sub hCc.2.2.1 hta htb
      (by rw [List.Nodup.idxOf_getElem hCc.2.2.1 a ha, List.Nodup.idxOf_getElem hCc.2.2.1 b hb]; exact hab)
  have hdisj_up_dn : ∀ v ∈ P_out'.verts, v ∉ P_in'.verts := by
    intro v hv1 hv2
    rcases hPout_mem v hv1 with ⟨m1, hm1a, hm1b, hm1lt, rfl⟩ | hv_up | ⟨m1, hm1a, hm1b, hm1lt, rfl⟩ <;>
    rcases hPin_mem _ hv2 with ⟨m2, hm2a, hm2b, hm2lt, heq⟩ | hv_dn | ⟨m2, hm2a, hm2b, hm2lt, heq⟩
    · have := (List.Nodup.getElem_inj_iff hCc.2.2.1).mp heq; omega
    · exact hPdn_inner_av _ hv_dn (List.getElem_mem hm1lt)
    · have := (List.Nodup.getElem_inj_iff hCc.2.2.1).mp heq; omega
    · exact hPup_inner_av _ hv_up (heq ▸ List.getElem_mem hm2lt)
    · exact hdisj_inner v hv_up hv_dn
    · exact hPup_inner_av _ hv_up (heq ▸ List.getElem_mem hm2lt)
    · have := (List.Nodup.getElem_inj_iff hCc.2.2.1).mp heq; omega
    · exact hPdn_inner_av _ hv_dn (List.getElem_mem hm1lt)
    · have := (List.Nodup.getElem_inj_iff hCc.2.2.1).mp heq; omega
  exact T.no_alternating_side_paths hR_cyl hCyl hOrd hΓ_cyc hΓ_lab_ex T.outerFlag arcChoice
    (hidx_mono hk0_lt hk1_lt hk0_tr hk1_tr hk01)
    (hidx_mono hk1_lt hk2_lt hk1_tr hk2_tr hk12)
    (hidx_mono hk2_lt hk3_lt hk2_tr hk3_tr hk23) hi3
    hl0 hl1 hl2 hl3
    hPout_in hPin_in hdisj_up_dn
    hPout_f hPout_l hPin_f hPin_l
    hPout_side hPin_side

private lemma wall_layer_nested_side {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition B.compassSociety) (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap B.compassSociety R_cyl)
    {C_core : Cycle} (hC_core_v : C_core.verts = (B.layerCycle (σ + 7)).verts)
    (hC_core_c : C_core.IsCycleIn B.compassGraph)
    {w_core : ℕ} (hw_core_C : w_core ∈ C_core.verts)
    {z_core : Fin T.map.F} (hz_core_sf : T.map.SameFace z_core T.centerFlag)
    (hz_core_lab : T.map.lab z_core = some w_core)
    {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (h12 : ℓ₁ < ℓ₂) (h2 : ℓ₂ ≤ σ + 6)
    {C₁ C₂ : Cycle} (hC1_v : C₁.verts = (B.layerCycle ℓ₁).verts)
    (hC2_v : C₂.verts = (B.layerCycle ℓ₂).verts) (hC2_c : C₂.IsCycleIn B.compassGraph)
    (hG₁ : Rendition.IsGrounded B.compassSociety R_cyl C₁)
    (hAv₁ : Rendition.AvoidsCenter R_cyl C₁)
    (hG₂ : Rendition.IsGrounded B.compassSociety R_cyl C₂)
    (hAv₂ : Rendition.AvoidsCenter R_cyl C₂)
    (z : Fin T.map.F) (hz : z ∈ T.fullTrace hR_cyl hG₂ hAv₂) :
    T.onDiskSide (T.fullTrace hR_cyl hG₁ hAv₁) z := by
  let h := 6 * σ + 21
  have hh2 : 2 ≤ h := by omega
  have hodd : Odd h := ⟨3 * σ + 10, by omega⟩
  have hnc_int : ∀ r c, 1 ≤ r → r + 1 < h → c < 2 * h → isElemWallCorner h h r c = false := by
    intro r c _ _ _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨h1', _⟩ => by omega, fun ⟨h1', _⟩ => by omega⟩
  set c1 : ℕ := 2 * (σ + 7) + 2
  have hc1_ev : c1 % 2 = 0 := by omega
  set Γ₁ := T.fullTrace hR_cyl hG₁ hAv₁
  set Γ₂ := T.fullTrace hR_cyl hG₂ hAv₂
  have hΓ₁_cyc := T.fullTrace_isCycle hR_cyl hG₁ hAv₁
  have hmem_z : T.map.lab z ∈ (Rendition.cycleNodes R_cyl C₂).map some :=
    (T.fullTrace_labs hR_cyl hG₂ hAv₂).1 ▸ List.mem_map.mpr ⟨z, hz, rfl⟩
  rcases List.mem_map.mp hmem_z with ⟨v, hv_cn, hv_lab⟩
  have hv_C2 : v ∈ C₂.verts := (Rendition.cycleNodes_sublist_verts R_cyl _).subset hv_cn
  set midBot := B.subdiv.vertMap (gridVertex (2 * h) (σ + 7) (c1 + (σ + 7 - 1) % 2))
  set midTop := B.subdiv.vertMap (gridVertex (2 * h) ℓ₂ (c1 + ℓ₂ % 2))
  have hCcore_nt : ∀ x ∈ C_core.verts, x ∉ T.trackNodes Γ₁ := fun x hx htr =>
    Set.disjoint_left.mp (B.layerCycle_disjoint hodd (by omega : 2 * ℓ₁ + 2 < h) (by omega : 2 * (σ + 7) + 2 < h) (by omega))
      (hC1_v ▸ T.trackNodes_fullTrace_subset hR_cyl hG₁ hAv₁ htr) (hC_core_v ▸ hx)
  have hC2_nt : ∀ x ∈ C₂.verts, x ∉ T.trackNodes Γ₁ := fun x hx htr =>
    Set.disjoint_left.mp (B.layerCycle_disjoint hodd (by omega : 2 * ℓ₁ + 2 < h) (by omega : 2 * ℓ₂ + 2 < h) (by omega))
      (hC1_v ▸ T.trackNodes_fullTrace_subset hR_cyl hG₁ hAv₁ htr) (hC2_v ▸ hx)
  have hmidBot_core : midBot ∈ C_core.verts := by
    rw [hC_core_v, (B.layerCycle_spec hodd (by omega : 2 * (σ + 7) + 2 < h)).2.1]
    left; refine ⟨gridVertex (2 * h) (σ + 7) (c1 + (σ + 7 - 1) % 2), ?_, rfl⟩
    simp only [elemWallLayerVerts, List.mem_map, elemWallLayerCoords, List.mem_append, List.mem_range]
    exact ⟨(σ + 7, c1 + (σ + 7 - 1) % 2), Or.inl (Or.inl (Or.inl ⟨c1 + (σ + 7 - 1) % 2 - (2 * (σ + 7) + (σ + 7) % 2),
      by omega, by congr 1; omega⟩)), rfl⟩
  have hmidTop_C2 : midTop ∈ C₂.verts := by
    rw [hC2_v, (B.layerCycle_spec hodd (by omega : 2 * ℓ₂ + 2 < h)).2.1]
    left; refine ⟨gridVertex (2 * h) ℓ₂ (c1 + ℓ₂ % 2), ?_, rfl⟩
    simp only [elemWallLayerVerts, List.mem_map, elemWallLayerCoords, List.mem_append, List.mem_range]
    exact ⟨(ℓ₂, c1 + ℓ₂ % 2), Or.inl (Or.inl (Or.inl ⟨c1 + ℓ₂ % 2 - (2 * ℓ₂ + ℓ₂ % 2),
      by omega, by congr 1; omega⟩)), rfl⟩
  have hzdS := zigDown_spec c1 ℓ₂ (σ + 7 - ℓ₂) (by omega) hc1_ev
  have hzd_valid : ∀ p ∈ zigDown c1 ℓ₂ (σ + 7 - ℓ₂), p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false := by
    intro p hp; have hm := hzdS.2.2.2.2.1 p hp
    exact ⟨by omega, by omega, hnc_int p.1 p.2 (by omega) (by omega) (by omega)⟩
  obtain ⟨P_zd, _, hPzd_in, hPzd_f, hPzd_l, hPzd_v⟩ :=
    lift_coords_to_compass hh2 B (zigDown c1 ℓ₂ (σ + 7 - ℓ₂))
      (ℓ₂, c1 + ℓ₂ % 2) (σ + 7, c1 + (σ + 7 - 1) % 2)
      hzdS.1 hzdS.2.1 (by simpa [show ℓ₂ + (σ + 7 - ℓ₂) = σ + 7 by omega] using hzdS.2.2.1)
      hzdS.2.2.2.1 hzd_valid hzdS.2.2.2.2.2
  have hPzd_nt : ∀ x ∈ P_zd.verts, x ∉ T.trackNodes Γ₁ := fun x hx htr => by
    have hxC1 : x ∈ (B.layerCycle ℓ₁).verts :=
      hC1_v ▸ T.trackNodes_fullTrace_subset hR_cyl hG₁ hAv₁ htr
    have hnot_in_L1 : ∀ p ∈ zigDown c1 ℓ₂ (σ + 7 - ℓ₂), p ∉ elemWallLayerCoords h ℓ₁ := by
      intro p hp hpL
      have hm := hzdS.2.2.2.2.1 p hp
      unfold elemWallLayerCoords at hpL
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hpL
      rcases hpL with ((⟨k, _, heq⟩ | ⟨k, _, heq⟩) | ⟨k, _, heq⟩) | ⟨k, _, heq⟩
      · cases heq; omega
      · split_ifs at heq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at heq <;>
          rcases heq with rfl | rfl <;> omega
      · cases heq; omega
      · split_ifs at heq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at heq <;>
          rcases heq with rfl | rfl <;> omega
    rcases lifted_path_inter_layerCycle hodd (by omega : 2 * ℓ₁ + 2 < h) B _ hzd_valid
        hzdS.2.2.2.2.2 hPzd_v hx hxC1 with ⟨p, hp, hpL, _⟩ | ⟨k, hk, hp1, _⟩
    · exact hnot_in_L1 p hp hpL
    · exact hnot_in_L1 _ (List.getElem_mem (show k < (zigDown c1 ℓ₂ (σ + 7 - ℓ₂)).length by omega)) hp1
  have hreach_zd : Relation.ReflTransGen (AdjAvoid T Γ₁) midBot midTop := by
    have hf : P_zd.verts[0]'(List.length_pos_of_ne_nil hPzd_in.1) = midTop :=
      (path_verts_getElem_zero' hPzd_in.1).trans hPzd_f
    have hl : P_zd.verts[P_zd.verts.length - 1]'(by have := List.length_pos_of_ne_nil hPzd_in.1; omega) = midBot :=
      (path_verts_getElem_last' hPzd_in.1).trans hPzd_l
    rw [← hf, ← hl]
    exact adjAvoid_of_path T hPzd_in hPzd_nt _ _
  have hreach_all : Relation.ReflTransGen (AdjAvoid T Γ₁) w_core v :=
    ((adjAvoid_of_cycle T hC_core_c hCcore_nt hw_core_C hmidBot_core).trans hreach_zd).trans
      (adjAvoid_of_cycle T hC2_c hC2_nt hmidTop_C2 hv_C2)
  have hres := reach_avoids_track_on_side hR_cyl hCyl T hΓ₁_cyc (fun _ => false)
    (hCcore_nt w_core hw_core_C) hz_core_lab
    ((Map.sameFace_iff_eqvGen.mp hz_core_sf.symm).mono fun _ _ h => Or.inl h) hreach_all
  exact (hres.2.1 z hv_lab.symm).symm

/-- **Main separation & nesting theorem for flat-wall layers given an arbitrary `TracedMap`
`T` and concrete layer lifts `C_comp` (Lemma 13.1 core)**:
For `σ ≥ 10`, `h := 6 * σ + 21`, an `h × h` wall `B`, an vortex-free disk rendition `R` of
`B.compassSociety`, lifted layer cycles `C_comp ℓ` (`1 ≤ ℓ ≤ σ + 7`), `i_core` owning edge `0`
of `C_comp (σ + 7)`, `R_cyl := { R with center := i_core.1 }`, and ANY `T : TracedMap B.compassSociety R_cyl`:
1. Every layer `1 ≤ ℓ ≤ σ + 6` avoids `R_cyl.center`, and its trace `Γ ℓ := T.fullTrace ...`
   separates `T.centerFlag` from `T.outerFlag`, carries a label on every flag, and places every
   vertex (and incident cell) of `B.perimeterVerts` on `T.outerFlag`-side.
2. For `1 ≤ ℓ₁ < ℓ₂ ≤ σ + 6`, every flag of `Γ ℓ₂` lies on the disk (`T.centerFlag`) side of `Γ ℓ₁`. -/
public theorem Wall.layer_nest_in_compass_of_tracedMap {G : Graph} {σ : ℕ} (hσ : 10 ≤ σ)
    (B : Wall G (6 * σ + 21) (6 * σ + 21)) {R : Rendition}
    (hR : R.IsRendition B.compassSociety) (hOrd : R.IsOrdinary)
    (C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle)
    (hC_spec : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      (C_comp ℓ h1 h2).verts = (B.layerCycle ℓ).verts ∧
      (C_comp ℓ h1 h2).IsCycleIn B.compassGraph ∧
      Rendition.IsGrounded B.compassSociety R (C_comp ℓ h1 h2))
    (i_core : Fin R.cells.length)
    (hi_core : ∀ hpos : 0 < (C_comp (σ + 7) (by omega) le_rfl).edges.length,
      (C_comp (σ + 7) (by omega) le_rfl).edges[0]'hpos ∈ R.cells[i_core].edges)
    (T : TracedMap B.compassSociety { R with center := i_core.1 }) :
    let R_cyl : Rendition := { R with center := i_core.1 }
    let hR_cyl : R_cyl.IsRendition B.compassSociety := hR
    (∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 6),
      ∃ (hG : Rendition.IsGrounded B.compassSociety R_cyl (C_comp ℓ h1 (by omega)))
        (hAv : Rendition.AvoidsCenter R_cyl (C_comp ℓ h1 (by omega))),
        let Γ := T.fullTrace hR_cyl hG hAv
        T.SeparatesCenter Γ ∧
        (∀ c ∈ Γ, ∃ v, T.map.lab c = some v) ∧
        (∀ v ∈ B.perimeterVerts, v ∉ T.trackNodes Γ ∧
          (∀ z : Fin T.map.F, T.map.lab z = some v → T.onOuterSide Γ z) ∧
          (∀ arcChoice (c : Fin R_cyl.cells.length), v ∈ R_cyl.cells[c].verts →
            T.onOuterSide Γ (T.shrunkFace arcChoice c)))) ∧
    (∀ ℓ₁ ℓ₂ (h1 : 1 ≤ ℓ₁) (h12 : ℓ₁ < ℓ₂) (h2 : ℓ₂ ≤ σ + 6)
      (hG₁ : Rendition.IsGrounded B.compassSociety R_cyl (C_comp ℓ₁ h1 (by omega)))
      (hAv₁ : Rendition.AvoidsCenter R_cyl (C_comp ℓ₁ h1 (by omega)))
      (hG₂ : Rendition.IsGrounded B.compassSociety R_cyl (C_comp ℓ₂ (by omega) (by omega)))
      (hAv₂ : Rendition.AvoidsCenter R_cyl (C_comp ℓ₂ (by omega) (by omega))),
      ∀ z ∈ T.fullTrace hR_cyl hG₂ hAv₂,
        T.onDiskSide (T.fullTrace hR_cyl hG₁ hAv₁) z) := by
  classical
  let h := 6 * σ + 21
  have hh2 : 2 ≤ h := by omega
  have hodd : Odd h := ⟨3 * σ + 10, by omega⟩
  have hnc_int : ∀ r c, 1 ≤ r → r + 1 < h → c < 2 * h → isElemWallCorner h h r c = false := by
    intro r c _ _ _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨h1, _⟩ => by omega, fun ⟨h1, _⟩ => by omega⟩
  have hnc_row0 : ∀ c, c + 1 < 2 * h → isElemWallCorner h h 0 c = false := by
    intro c _; rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
      exact ⟨fun ⟨_, h2⟩ => by omega, fun ⟨h1, _⟩ => by omega⟩
  have hlayer_sub_verts : ∀ ℓ (hl : 2 * ℓ + 2 < h), ∀ v ∈ (B.layerCycle ℓ).verts, v ∈ B.verts := by
    intro ℓ hl v hv
    rcases (B.layerCycle_spec hodd hl).2.1 v |>.mp hv with ⟨u, hu, rfl⟩ | ⟨i, hi, hme⟩
    · exact Or.inl ⟨u, elemWallLayerVerts_mem_verts hodd hl hu, rfl⟩
    · exact Or.inr ⟨_, elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem hi),
        _, elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem _),
        elemWallLayerVerts_adj hodd hl i hi, hme⟩
  let C_core := C_comp (σ + 7) (by omega) le_rfl
  have hC_core := hC_spec (σ + 7) (by omega) le_rfl
  have hcore_Epos : 0 < C_core.edges.length := by rw [hC_core.2.1.2.1]; exact hC_core.2.1.1
  have he0_lt : C_core.edges[0]'hcore_Epos < B.compassGraph.m := (hC_core.2.1.2.2.2.2.2 ⟨0, hcore_Epos⟩).1
  have hi_core_eq : i_core = Rendition.cellOfEdge hR he0_lt :=
    Rendition.cellOfEdge_unique hR he0_lt (hi_core hcore_Epos)
  let R_cyl : Rendition := { R with center := i_core.1 }
  have hR_cyl : R_cyl.IsRendition B.compassSociety := hR
  have hCyl : R_cyl.IsCylindrical := ⟨i_core.2, fun i _ => hOrd R.cells[i] (List.getElem_mem i.2)⟩
  -- `C_core` meets `R_cyl.cells[i_core]` in at least one terminal `w_core` (hence on
  -- `T.centerFlag`).
  obtain ⟨w_core, hw_core_C, hw_core_port⟩ :
      ∃ w, w ∈ C_core.verts ∧ w ∈ R_cyl.cells[R_cyl.center].ports := by
    have h2 := hC_core.2.2.two_ports_of_mem_cell hR_cyl
      (List.getElem_mem hcore_Epos) (hi_core hcore_Epos)
    rcases h2 with ⟨a, _, _, haC, _, haP, _⟩
    exact ⟨a, haC, haP⟩
  obtain ⟨z_core, hz_core_sf, hz_core_lab⟩ :
      ∃ z : Fin T.map.F, T.map.SameFace z T.centerFlag ∧ T.map.lab z = some w_core := by
    rcases T.center_appears hCyl.1 with ⟨f0, hf0, idx, _, _, hstep⟩
    rcases List.mem_iff_getElem.mp hw_core_port with ⟨k, hk, hk_eq⟩
    exact ⟨T.map.faceStep^[idx ⟨k, hk⟩] f0,
      T.map.sameFace_trans (T.map.sameFace_faceStep_iterate _ _).symm hf0.symm, hk_eq ▸ hstep ⟨k, hk⟩⟩
  -- `B.corner 0` is on `T.outerFlag`.
  have hcorner0_site : B.corner 0 ∈ B.compassSociety.sites := by simp [Wall.compassSociety, Wall.cornerList]
  obtain ⟨z_out, hz_out_sf, hz_out_lab⟩ :
      ∃ z : Fin T.map.F, T.map.SameFace z T.outerFlag ∧ T.map.lab z = some (B.corner 0) := by
    rcases T.outer_appears with ⟨f0, hf0, idx, _, _, hstep⟩
    rcases List.mem_iff_getElem.mp hcorner0_site with ⟨k, hk, hk_eq⟩
    exact ⟨T.map.faceStep^[idx ⟨k, hk⟩] f0,
      T.map.sameFace_trans (T.map.sameFace_faceStep_iterate _ _).symm hf0.symm, hk_eq ▸ hstep ⟨k, hk⟩⟩
  have hAvoids : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 6),
      Rendition.AvoidsCenter R_cyl (C_comp ℓ h1 (by omega)) := by
    intro ℓ h1 h2 _ e heC he_core
    have hG_ℓ := (hC_spec ℓ h1 (by omega)).2.2
    obtain ⟨a1, a2, ha_ne, ha1C, ha2C, ha1P, ha2P⟩ :=
      hG_ℓ.two_ports_of_mem_cell hR_cyl heC he_core
    obtain ⟨b1, b2, hb_ne, hb1C, hb2C, hb1P, hb2P⟩ :=
      hC_core.2.2.two_ports_of_mem_cell hR_cyl
        (List.getElem_mem hcore_Epos) (hi_core hcore_Epos)
    have hdisj := Set.disjoint_left.mp (B.layerCycle_disjoint hodd (by omega : 2 * ℓ + 2 < h) (by omega : 2 * (σ + 7) + 2 < h) (by omega : ℓ ≠ σ + 7))
    have hne1 : a1 ≠ b1 := fun heq => hdisj ((hC_spec ℓ h1 (by omega)).1 ▸ ha1C) (hC_core.1 ▸ (heq ▸ hb1C))
    have hne2 : a1 ≠ b2 := fun heq => hdisj ((hC_spec ℓ h1 (by omega)).1 ▸ ha1C) (hC_core.1 ▸ (heq ▸ hb2C))
    have hne3 : a2 ≠ b1 := fun heq => hdisj ((hC_spec ℓ h1 (by omega)).1 ▸ ha2C) (hC_core.1 ▸ (heq ▸ hb1C))
    have hne4 : a2 ≠ b2 := fun heq => hdisj ((hC_spec ℓ h1 (by omega)).1 ▸ ha2C) (hC_core.1 ▸ (heq ▸ hb2C))
    have hsub : ({a1, a2, b1, b2} : Finset ℕ) ⊆ R_cyl.cells[i_core].ports.toFinset := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
    have h4 : 4 ≤ R_cyl.cells[i_core].ports.length := by
      have hcard : ({a1, a2, b1, b2} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [ha_ne, hne1, hne2]),
            Finset.card_insert_of_notMem (by simp [hne3, hne4]),
            Finset.card_insert_of_notMem (by simp [hb_ne]), Finset.card_singleton]
      exact hcard ▸ (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    have hle3 : R_cyl.cells[i_core].ports.length ≤ 3 := hOrd R.cells[i_core] (List.getElem_mem i_core.2)
    omega
  -- Fixed even columns for bridges (uniform for all `1 ≤ ℓ ≤ σ + 6`).
  set c0 := 2 * (σ + 7) + 8
  set c1 := c0 + 10
  set c2 := c0 + 20
  set c3 := c0 + 30
  have hc0_ev : c0 % 2 = 0 := by omega
  have hc1_ev : c1 % 2 = 0 := by omega
  have hc2_ev : c2 % 2 = 0 := by omega
  have hc3_ev : c3 % 2 = 0 := by omega
  -- Helper: any vertex of `B.perimeterVerts` is reachable from `B.corner 0` avoiding `C_ℓ` (`1 ≤ ℓ ≤ σ + 6`).
  have hper_disj : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 6),
      ∀ v ∈ B.perimeterVerts, v ∉ (C_comp ℓ h1 (by omega)).verts := by
    intro ℓ h1 h2 v hv hmem
    rw [(hC_spec ℓ h1 (by omega)).1] at hmem
    have h0_sub : ∀ x ∈ B.perimeterVerts, x ∈ (B.layerCycle 0).verts ∨
        ∃ u ∈ elemWallOuterBoundary h h, ∃ w ∈ elemWallOuterBoundary h h,
          (elemWallAdj h h).Adj u w ∧ x ∈ (B.subdiv.edgePath s(u, w)).verts := by
      intro x hx
      rcases hx with ⟨u, hu, rfl⟩ | h2
      · left; rw [(B.layerCycle_spec hodd (by omega : 2 * 0 + 2 < h)).2.1]
        exact Or.inl ⟨u, mem_elemWallLayerVerts_zero_of_outerBoundary hodd (by omega) hu, rfl⟩
      · exact Or.inr h2
    -- Every vertex in `B.perimeterVerts` comes from vertices/edges of `elemWallOuterBoundary h h`,
    -- which is disjoint from `elemWallLayerVerts h ℓ` (`ℓ ≥ 1`).
    have hob_disj : ∀ u ∈ elemWallOuterBoundary h h, u ∉ elemWallLayerVerts h ℓ := by
      intro u hu hml
      obtain ⟨i, j, rfl, hi, hj, _, hside⟩ := (mem_elemWallOuterBoundary_iff hh2 hh2).mp hu
      simp only [elemWallLayerVerts, List.mem_map] at hml
      rcases hml with ⟨⟨i', j'⟩, hm, heq⟩
      have hnc := elemWallLayerCoords_not_corner hodd (by omega : 2 * ℓ + 2 < h) hm
      obtain ⟨rfl, rfl⟩ := gridVertex_inj hnc.2.1 hj heq
      rcases hside with rfl | rfl | hj1 | hj2 <;> omega
    rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, hadj, hme⟩
    · rcases (B.layerCycle_spec hodd (by omega : 2 * ℓ + 2 < h)).2.1 _ |>.mp hmem with
          ⟨u', hu', heq⟩ | ⟨i, hi, hme⟩
      · exact hob_disj u hu (B.subdiv.vertMap_inj _ (elemWallOuterBoundary_subset_verts hh2 hh2 hu)
            _ (elemWallLayerVerts_mem_verts hodd (by omega) hu') heq ▸ hu')
      · rcases subdiv_vertMap_on_edgePath_eq_ends B.subdiv
            (elemWallLayerVerts_mem_verts hodd (by omega) (List.getElem_mem hi))
            (elemWallLayerVerts_mem_verts hodd (by omega) (List.getElem_mem _))
            (elemWallLayerVerts_adj hodd (by omega) i hi)
            (elemWallOuterBoundary_subset_verts hh2 hh2 hu) hme with h1 | h1
        · exact hob_disj u hu (h1 ▸ List.getElem_mem hi)
        · exact hob_disj u hu (h1 ▸ List.getElem_mem _)
    · have huV := elemWallOuterBoundary_subset_verts hh2 hh2 hu
      have hwV := elemWallOuterBoundary_subset_verts hh2 hh2 hw
      by_cases hxu : v = B.subdiv.vertMap u
      · subst hxu
        rcases (B.layerCycle_spec hodd (by omega : 2 * ℓ + 2 < h)).2.1 _ |>.mp hmem with
            ⟨u', hu', heq⟩ | ⟨i, hi, hme'⟩
        · exact hob_disj u hu (B.subdiv.vertMap_inj _ huV _ (elemWallLayerVerts_mem_verts hodd (by omega) hu') heq ▸ hu')
        · rcases subdiv_vertMap_on_edgePath_eq_ends B.subdiv
              (elemWallLayerVerts_mem_verts hodd (by omega) (List.getElem_mem hi))
              (elemWallLayerVerts_mem_verts hodd (by omega) (List.getElem_mem _))
              (elemWallLayerVerts_adj hodd (by omega) i hi) huV hme' with h1 | h1
          · exact hob_disj u hu (h1 ▸ List.getElem_mem hi)
          · exact hob_disj u hu (h1 ▸ List.getElem_mem _)
      · by_cases hxw : v = B.subdiv.vertMap w
        · subst hxw
          rcases (B.layerCycle_spec hodd (by omega : 2 * ℓ + 2 < h)).2.1 _ |>.mp hmem with
              ⟨u', hu', heq⟩ | ⟨i, hi, hme'⟩
          · exact hob_disj w hw (B.subdiv.vertMap_inj _ hwV _ (elemWallLayerVerts_mem_verts hodd (by omega) hu') heq ▸ hu')
          · rcases subdiv_vertMap_on_edgePath_eq_ends B.subdiv
                (elemWallLayerVerts_mem_verts hodd (by omega) (List.getElem_mem hi))
                (elemWallLayerVerts_mem_verts hodd (by omega) (List.getElem_mem _))
                (elemWallLayerVerts_adj hodd (by omega) i hi) hwV hme' with h1 | h1
            · exact hob_disj w hw (h1 ▸ List.getElem_mem hi)
            · exact hob_disj w hw (h1 ▸ List.getElem_mem _)
        · have hP := B.subdiv.edgePath_valid u huV w hwV hadj
          have hxin : v ∈ (B.subdiv.edgePath s(u, w)).inner := by
            rcases List.mem_iff_getElem.mp hme with ⟨m, hm, rfl⟩
            have hnf : (B.subdiv.edgePath s(u, w)).verts[m]'hm ≠ (B.subdiv.edgePath s(u, w)).first := by
              rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
            have hnl : (B.subdiv.edgePath s(u, w)).verts[m]'hm ≠ (B.subdiv.edgePath s(u, w)).last := by
              rcases hP.2 with ⟨_, hl'⟩ | ⟨_, hl'⟩ <;> rw [hl'] <;> assumption
            have hm0 : 0 < m := by
              by_contra h0; have hm0' : m = 0 := by omega
              exact hnf (by rw [← path_verts_getElem_zero' hP.1.1]; simp [hm0'])
            have hml : m + 1 < (B.subdiv.edgePath s(u, w)).verts.length := by
              by_contra hge; have hm' : m = (B.subdiv.edgePath s(u, w)).verts.length - 1 := by omega
              exact hnl (by rw [← path_verts_getElem_last' hP.1.1]; simp [hm'])
            unfold Path.inner; rw [List.mem_iff_getElem]
            refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
            rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
          rcases (B.layerCycle_spec hodd (by omega : 2 * ℓ + 2 < h)).2.1 _ |>.mp hmem with
              ⟨u', hu', heq⟩ | ⟨i, hi, hme'⟩
          · rcases subdiv_vertMap_on_edgePath_eq_ends B.subdiv huV hwV hadj
                (elemWallLayerVerts_mem_verts hodd (by omega) hu') (heq ▸ hme) with h1 | h1
            · exact hxu (heq.trans (congrArg B.subdiv.vertMap h1))
            · exact hxw (heq.trans (congrArg B.subdiv.vertMap h1))
          · have hne : s(u, w) ≠ s((elemWallLayerVerts h ℓ)[i]'hi,
                (elemWallLayerVerts h ℓ)[(i + 1) % (elemWallLayerVerts h ℓ).length]'(Nat.mod_lt _ (by omega))) := by
              intro hs; rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hob_disj u hu (h1 ▸ List.getElem_mem hi)
              · exact hob_disj u hu (h1 ▸ List.getElem_mem _)
            exact B.subdiv.edgePath_disjoint u huV w hwV hadj _
              (elemWallLayerVerts_mem_verts hodd (by omega) (List.getElem_mem hi)) _
              (elemWallLayerVerts_mem_verts hodd (by omega) (List.getElem_mem _))
              (elemWallLayerVerts_adj hodd (by omega) i hi) hne v hxin hme'
  -- Lift `B.layerCycle 0` into `B.compassGraph` for perimeter connectivity.
  obtain ⟨C0_comp, hC0v, hC0c⟩ := B.cycle_to_compassGraph hh2 hh2
    (B.layerCycle_spec hodd (by omega : 2 * 0 + 2 < h)).1
    (fun v hv => B.verts_subset_compassVerts (hlayer_sub_verts 0 (by omega) v hv))
  have hC0_sub_per : ∀ v ∈ C0_comp.verts, v ∈ B.perimeterVerts := by
    intro v hv; rw [hC0v, (B.layerCycle_spec hodd (by omega)).2.1] at hv
    have hob : ∀ u ∈ elemWallLayerVerts h 0, u ∈ elemWallOuterBoundary h h := by
      intro u hu; simp only [elemWallLayerVerts, List.mem_map] at hu
      rcases hu with ⟨⟨i, j⟩, hm, rfl⟩
      have hnc := elemWallLayerCoords_not_corner hodd (by omega : 2 * 0 + 2 < h) hm
      have hside : i = 0 ∨ i = h - 1 ∨ j ≤ 1 ∨ 2 * h - 2 ≤ j := by
        unfold elemWallLayerCoords at hm
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hm
        rcases hm with ((⟨k, _, heq⟩ | ⟨k, _, heq⟩) | ⟨k, _, heq⟩) | ⟨k, _, heq⟩
        · cases heq; left; rfl
        · split_ifs at heq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at heq <;>
            rcases heq with heq | heq <;> cases heq <;> right <;> right <;> right <;> omega
        · cases heq; right; left; omega
        · split_ifs at heq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at heq <;>
            rcases heq with heq | heq <;> cases heq <;> right <;> right <;> left <;> omega
      exact (mem_elemWallOuterBoundary_iff hh2 hh2).mpr ⟨i, j, rfl, hnc.1, hnc.2.1, hnc.2.2.1, hside⟩
    rcases hv with ⟨u, hu, rfl⟩ | ⟨i, hi, hme⟩
    · exact Or.inl ⟨u, hob u hu, rfl⟩
    · exact Or.inr ⟨_, hob _ (List.getElem_mem hi), _, hob _ (List.getElem_mem _),
        elemWallLayerVerts_adj hodd (by omega) i hi, hme⟩
  have hper_reach : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 6)
      (hG : Rendition.IsGrounded B.compassSociety R_cyl (C_comp ℓ h1 (by omega)))
      (hAv : Rendition.AvoidsCenter R_cyl (C_comp ℓ h1 (by omega))),
      ∀ v ∈ B.perimeterVerts,
        Relation.ReflTransGen (AdjAvoid T (T.fullTrace hR_cyl hG hAv)) (B.corner 0) v := by
    intro ℓ h1 h2 hG hAv v hv
    have hC0_nt : ∀ x ∈ C0_comp.verts, x ∉ T.trackNodes (T.fullTrace hR_cyl hG hAv) := fun x hx htr =>
      hper_disj ℓ h1 h2 x (hC0_sub_per x hx) (T.trackNodes_fullTrace_subset hR_cyl hG hAv htr)
    have hcor0_C0 : B.corner 0 ∈ C0_comp.verts := by
      rw [hC0v, (B.layerCycle_spec hodd (by omega)).2.1]
      exact Or.inl ⟨gridVertex (2 * h) 0 0,
        mem_elemWallLayerVerts_zero_of_outerBoundary hodd (by omega)
          ((mem_elemWallOuterBoundary_iff hh2 hh2).mpr ⟨0, 0, rfl, by omega, by omega, hnc_row0 0 (by omega), Or.inl rfl⟩), rfl⟩
    rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, w, hw, hadj, hme⟩
    · have hu_C0 : B.subdiv.vertMap u ∈ C0_comp.verts := by
        rw [hC0v, (B.layerCycle_spec hodd (by omega)).2.1]
        exact Or.inl ⟨u, mem_elemWallLayerVerts_zero_of_outerBoundary hodd (by omega) hu, rfl⟩
      exact adjAvoid_of_cycle T hC0c hC0_nt hcor0_C0 hu_C0
    · have hu_C0 : B.subdiv.vertMap u ∈ C0_comp.verts := by
        rw [hC0v, (B.layerCycle_spec hodd (by omega)).2.1]
        exact Or.inl ⟨u, mem_elemWallLayerVerts_zero_of_outerBoundary hodd (by omega) hu, rfl⟩
      have hP_uw := B.subdiv.edgePath_valid u (elemWallOuterBoundary_subset_verts hh2 hh2 hu)
        w (elemWallOuterBoundary_subset_verts hh2 hh2 hw) hadj
      have hP_sub : ∀ x ∈ (B.subdiv.edgePath s(u, w)).verts, x ∈ B.perimeterVerts := fun x hx =>
        Or.inr ⟨u, hu, w, hw, hadj, hx⟩
      obtain ⟨P_c, hPcv, hPcin⟩ := B.path_to_compassGraph hh2 hh2
        ⟨hP_uw.1.1, hP_uw.1.2.1, hP_uw.1.2.2.1,
         fun x hx => B.verts_subset_compassVerts (Or.inr ⟨u, elemWallOuterBoundary_subset_verts hh2 hh2 hu,
           w, elemWallOuterBoundary_subset_verts hh2 hh2 hw, hadj, hx⟩),
         hP_uw.1.2.2.2.2⟩
      have hP_nt : ∀ x ∈ P_c.verts, x ∉ T.trackNodes (T.fullTrace hR_cyl hG hAv) := fun x hx htr =>
        hper_disj ℓ h1 h2 x (hP_sub x (hPcv ▸ hx)) (T.trackNodes_fullTrace_subset hR_cyl hG hAv htr)
      have hu_in_P : B.subdiv.vertMap u ∈ P_c.verts := by
        rw [hPcv]; rcases hP_uw.2 with ⟨hf, _⟩ | ⟨_, hl'⟩
        · rw [← hf, ← path_verts_getElem_zero' hP_uw.1.1]; exact List.getElem_mem _
        · rw [← hl', ← path_verts_getElem_last' hP_uw.1.1]; exact List.getElem_mem _
      have hv_in_P : v ∈ P_c.verts := hPcv.symm ▸ hme
      rcases List.mem_iff_getElem.mp hu_in_P with ⟨i1, hi1, heq1⟩
      rcases List.mem_iff_getElem.mp hv_in_P with ⟨i2, hi2, heq2⟩
      exact (adjAvoid_of_cycle T hC0c hC0_nt hcor0_C0 hu_C0).trans
        (heq1 ▸ heq2 ▸ adjAvoid_of_path T hPcin hP_nt hi1 hi2)
  -- Assemble all conclusions of `Wall.layer_nest_in_compass_of_tracedMap`!
  refine ⟨?_, ?_⟩
  · -- For each `1 ≤ ℓ ≤ σ + 6`: separation, labels, and perimeter on outer side.
    intro ℓ h1 h2
    have hG := (hC_spec ℓ h1 (by omega)).2.2
    have hAv := hAvoids ℓ h1 h2
    refine ⟨hG, hAv,
      wall_layer_separates_center hσ B hR_cyl hCyl hOrd T hC_core.1 hC_core.2.1 hw_core_C
        hz_core_sf hz_core_lab hz_out_sf hz_out_lab h1 h2
        (hC_spec ℓ h1 (by omega)).1 (hC_spec ℓ h1 (by omega)).2.1 hG hAv, ?_, ?_⟩
    · intro c hc
      have hmem : T.map.lab c ∈ (Rendition.cycleNodes R_cyl (C_comp ℓ h1 (by omega))).map some :=
        (T.fullTrace_labs hR_cyl hG hAv).1 ▸ List.mem_map.mpr ⟨c, hc, rfl⟩
      rcases List.mem_map.mp hmem with ⟨v, _, hv⟩
      exact ⟨v, hv.symm⟩
    · intro v hv
      have hΓ_cyc := T.fullTrace_isCycle hR_cyl hG hAv
      have hcor0_nt : B.corner 0 ∉ T.trackNodes (T.fullTrace hR_cyl hG hAv) := fun htr =>
        hper_disj ℓ h1 h2 (B.corner 0)
          (Or.inl ⟨gridVertex (2 * h) 0 0,
            (mem_elemWallOuterBoundary_iff hh2 hh2).mpr ⟨0, 0, rfl, by omega, by omega, hnc_row0 0 (by omega), Or.inl rfl⟩, rfl⟩)
          (T.trackNodes_fullTrace_subset hR_cyl hG hAv htr)
      have hres := fun arcChoice =>
        reach_avoids_track_on_side hR_cyl hCyl T hΓ_cyc arcChoice hcor0_nt hz_out_lab
          ((Map.sameFace_iff_eqvGen.mp hz_out_sf.symm).mono fun _ _ h => Or.inl h)
          (hper_reach ℓ h1 h2 hG hAv v hv)
      refine ⟨(hres fun _ => false).1, fun z hlz => ((hres fun _ => false).2.1 z hlz).symm,
        fun arcChoice c hvc => ((hres arcChoice).2.2 c hvc).symm⟩
  · -- Nesting: for `1 ≤ ℓ₁ < ℓ₂ ≤ σ + 6`, every flag of `Γ ℓ₂` is on `T.centerFlag`-side of `Γ ℓ₁`.
    intro ℓ₁ ℓ₂ h1 h12 h2 hG₁ hAv₁ hG₂ hAv₂ z hz
    exact wall_layer_nested_side hσ B hR_cyl hCyl T hC_core.1 hC_core.2.1 hw_core_C
      hz_core_sf hz_core_lab h1 h12 h2 (hC_spec ℓ₁ h1 (by omega)).1
      (hC_spec ℓ₂ (by omega) (by omega)).1 (hC_spec ℓ₂ (by omega) (by omega)).2.1
      hG₁ hAv₁ hG₂ hAv₂ z hz

end MinorDecomp

module

public import MinorDecomp.Wall.Lemma131AlgoSpec
public import MinorDecomp.Lean.Reclaim
import MinorDecomp.Wram.FastArithHook

/-!
# The outputs of the top of Lemma 13.1 are not longer than its budget

The program of Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
runs its top (`l131TopSpec`) and then reads the outputs of the top: it collapses the working disk
and writes the working cylinder as words. The time of these later steps grows with the lengths
of the outputs of the top. So the entry needs these lengths to be at most the budget
`B = lemma131Budget C_disk p σ G` of the top.

The post of `l131TopSpec` says that each output array ends below the returned pointer
`v ≤ hp + B`. It does not say that the arrays start at or after `hp`. But they do, for a reason
that holds for every procedure: a run never owns a cell that it did not own at the start
(`c1b_meets_dom`). At the start, the top owns the words of `G`, the wall and the free words from
`hp` on. At the end it still owns the words of `G` and the wall, so an output array, which is
disjoint from them, lies in the free words from `hp` on (`c1b_len_le`).

* `c1b_tri_dom`, `c1b_meets_dom`: the cells of the post are cells of the pre.
* `L131TopLens`, `l131TopSpecB`: `l131TopSpec` with the eight lengths at most `B`.
* `l131TopB_of_meets`: a procedure that meets `l131TopSpec` meets `l131TopSpecB`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

/-! ## The cells of the post are cells of the pre -/

private theorem c1b_union_ne_none {h₁ h₂ : Heap} {a : ℕ} (h : (h₁.union h₂) a ≠ none) :
    h₁ a ≠ none ∨ h₂ a ≠ none := by
  rw [Heap.union_apply] at h
  cases e : h₁ a with
  | some v => exact Or.inl (by simp)
  | none => rw [e] at h; exact Or.inr (by simpa using h)

private theorem c1b_ne_none_union_left {h₁ h₂ : Heap} {a : ℕ} (h : h₁ a ≠ none) :
    (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]
  cases e : h₁ a with
  | none => exact absurd e h
  | some v => simp

private theorem c1b_ne_none_union_right {h₁ h₂ : Heap} {a : ℕ} (h : h₂ a ≠ none) :
    (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]
  cases e : h₁ a with
  | none => simpa using h
  | some v => simp


/-- **A run owns no new cell.** If every heap of the pre owns only cells of `D`, then so does
every heap of the post. The reason: the frame may own every word address that the pre does not
own, and the heap of the post is disjoint from the frame and owns only word addresses. -/
public theorem c1b_tri_dom {w : ℕ} {p : Program} {P : Regs → Assn} {s : Stmt}
    {Q : Outcome → Regs → Assn} {D : Set ℕ} (ht : Tri w p P s Q)
    (hD : ∀ ρ h c, P ρ h c → ∀ a, h a ≠ none → a ∈ D) :
    Tri w p P s (fun o ρ h c => Q o ρ h c ∧ ∀ a, h a ≠ none → a ∈ D) := by
  classical
  intro st ω h hf c hP hd hin hok hwo
  let hf' : Heap := fun a =>
    if h a = none ∧ hf a = none ∧ a < 2 ^ w then some (st.mem a) else hf a
  have hf'_of : ∀ a, hf a ≠ none → hf' a = hf a := fun a ha => ite_eq_right (fun hc => ha hc.2.1)
  have hd' : h.Disjoint hf' := fun a => by
    by_cases ha : h a = none
    · exact Or.inl ha
    · right
      rw [show hf' a = hf a from ite_eq_right (fun hc => ha hc.1)]
      exact (hd a).resolve_left ha
  have hin' : (h.union hf').In st.mem := fun a v hv => by
    by_cases hc : h a = none ∧ hf a = none ∧ a < 2 ^ w
    · rw [Heap.union_apply_of_none hc.1, show hf' a = some (st.mem a) from ite_eq_left hc] at hv
      exact Option.some.inj hv
    · have e : hf' a = hf a := ite_eq_right hc
      apply hin a v
      rw [Heap.union_apply] at hv ⊢
      rw [e] at hv
      exact hv
  obtain ⟨o, st', k, h', c', hrun, hQ, hdj, hin2, hok', hk⟩ :=
    ht st ω h hf' c hP hd' hin' hok hwo
  have hnone : ∀ a, hf' a = none → hf a = none := fun a ha => by
    by_contra hne
    rw [hf'_of a hne] at ha
    exact hne ha
  have hdom : ∀ a, h' a ≠ none → a ∈ D := fun a ha => by
    have hfa : hf' a = none := (hdj a).resolve_left ha
    have hfa0 : hf a = none := hnone a hfa
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ha
    have hlt : a < 2 ^ w := hok' a v hv
    have hh : h a ≠ none := by
      intro hh
      rw [show hf' a = some (st.mem a) from ite_eq_left ⟨hh, hfa0, hlt⟩] at hfa
      exact Option.some_ne_none _ hfa
    exact hD _ _ _ hP a hh
  refine ⟨o, st', k, h', c', hrun, ?_, fun a => (hdj a).imp id (hnone a), ?_, hok', hk⟩
  · obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hq, hg⟩ := hQ
    exact ⟨h1, h2, c1, c2, hd12, rfl, rfl, ⟨hq, fun a ha => hdom a (c1b_ne_none_union_left ha)⟩,
      hg⟩
  · intro a v hv
    apply hin2 a v
    rw [Heap.union_apply] at hv ⊢
    cases e : h' a with
    | some u => rw [e] at hv; simpa using hv
    | none =>
      rw [e] at hv
      simp only [Option.none_or] at hv ⊢
      rw [hf'_of a (by rw [hv]; exact Option.some_ne_none _)]
      exact hv

/-- **A procedure owns no new cell** (`c1b_tri_dom` for a procedure). -/
public theorem c1b_meets_dom {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {D : α → List ℕ → Set ℕ} (hS : Meets w p f S)
    (hD : ∀ x args h c, S.pre x args h c → ∀ a, h a ≠ none → a ∈ D x args) :
    Meets w p f ⟨S.pre, fun x args v h c =>
      S.post x args v h c ∧ ∀ a, h a ≠ none → a ∈ D x args⟩ := by
  obtain ⟨body, hb, ht⟩ := hS
  refine ⟨body, hb, fun x args => c1b_tri_dom (ht x args) (fun ρ h c hP => ?_)⟩
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  exact hD x args h c hpre

/-! ## Which cells an assertion may own -/

@[expose] public section

/-- Every heap of `P` owns only cells of `D`. -/
def L131Within (D : Set ℕ) (P : Assn) : Prop := ∀ h c, P h c → ∀ a, h a ≠ none → a ∈ D

/-- All heaps of `P` own the same cells. -/
def L131SameDom (P : Assn) : Prop :=
  ∀ h c h' c', P h c → P h' c' → ∀ a, h a ≠ none → h' a ≠ none

/-- The cells that some heap of `P` owns. -/
def c1bDom (P : Assn) : Set ℕ := {a | ∃ h c, P h c ∧ h a ≠ none}

end

public theorem c1b_within_mul {D E : Set ℕ} {P Q : Assn} (hP : L131Within D P)
    (hQ : L131Within E Q) : L131Within (D ∪ E) (P * Q) := by
  rintro h c ⟨h1, h2, c1, c2, -, rfl, -, hp, hq⟩ a ha
  rcases c1b_union_ne_none ha with ha | ha
  · exact Or.inl (hP _ _ hp a ha)
  · exact Or.inr (hQ _ _ hq a ha)

public theorem c1b_within_mono {D E : Set ℕ} {P : Assn} (hP : L131Within D P) (hDE : D ⊆ E) :
    L131Within E P := fun h c hh a ha => hDE (hP h c hh a ha)

public theorem c1b_within_list (a : ℕ) (l : List ℕ) :
    L131Within (Set.Ico a (a + l.length)) (Assn.list a l) := fun _ _ hl _ hb =>
  Set.mem_Ico.mpr (Assn.list_dom hl hb)

public theorem c1b_within_pure (φ : Prop) : L131Within ∅ ⌜φ⌝ := by
  rintro h c ⟨-, rfl, -⟩ a ha
  exact absurd rfl ha

public theorem c1b_within_credits (z : ℤ) : L131Within ∅ ($ z) := by
  rintro h c ⟨rfl, -⟩ a ha
  exact absurd rfl ha

public theorem c1b_within_dom (P : Assn) : L131Within (c1bDom P) P :=
  fun h c hh _ ha => ⟨h, c, hh, ha⟩

public theorem c1b_owns_mul {D E : Set ℕ} {P Q : Assn} (hP : Owns D P) (hQ : Owns E Q) :
    Owns (D ∪ E) (P * Q) := by
  rintro h c ⟨h1, h2, c1, c2, -, rfl, -, hp, hq⟩ a (ha | ha)
  · exact c1b_ne_none_union_left (hP _ _ hp a ha)
  · exact c1b_ne_none_union_right (hQ _ _ hq a ha)

public theorem c1b_owns_dom {P : Assn} (hP : L131SameDom P) : Owns (c1bDom P) P := by
  rintro h c hh a ⟨h', c', hh', ha⟩
  exact hP h' c' h c hh' hh a ha

public theorem c1b_sameDom_list (a : ℕ) (l : List ℕ) : L131SameDom (Assn.list a l) :=
  fun _ _ _ _ hl hl' b hb => owns_list a l _ _ hl' b (Set.mem_Ico.mpr (Assn.list_dom hl hb))

public theorem c1b_sameDom_mul {P Q : Assn} (hP : L131SameDom P) (hQ : L131SameDom Q) :
    L131SameDom (P * Q) := by
  rintro h c h' c' ⟨h1, h2, c1, c2, -, rfl, -, hp, hq⟩ ⟨h1', h2', c1', c2', -, rfl, -, hp', hq'⟩
    a ha
  rcases c1b_union_ne_none ha with ha | ha
  · exact c1b_ne_none_union_left (hP _ _ _ _ hp hp' a ha)
  · exact c1b_ne_none_union_right (hQ _ _ _ _ hq hq' a ha)

/-- The wall in memory owns the same cells in every heap. -/
public theorem c1b_sameDom_wall (x : L131TopInput) : L131SameDom x.wallAssn := by
  unfold L131TopInput.wallAssn wallReadAssn Assn.adj
  refine c1b_sameDom_mul (c1b_sameDom_mul (c1b_sameDom_mul (c1b_sameDom_mul ?_ ?_) ?_) ?_)
    (c1b_sameDom_list _ _) <;>
  exact c1b_sameDom_mul (c1b_sameDom_list _ _) (c1b_sameDom_list _ _)

/-- **The length bound.** Suppose that the heap of `(A * O) * F` owns only cells of `E` and of
`[hp, N)`, that `A` owns every cell of `E`, and that `O` owns the cells of a list `l` at `a`. If
`l` ends below `v ≤ hp + B`, then `l` has at most `B` words: `l` is disjoint from `E`, so it
starts at `hp` or later. -/
public theorem c1b_len_le {A O F : Assn} {E : Set ℕ} {h : Heap} {c : ℤ} {a hp N B v : ℕ}
    {l : List ℕ} (hA : Owns E A) (hO : Owns (Set.Ico a (a + l.length)) O)
    (hh : ((A * O) * F) h c) (hdom : ∀ b, h b ≠ none → b ∈ E ∪ Set.Ico hp N)
    (hav : a + l.length ≤ v) (hv : v ≤ hp + B) : l.length ≤ B := by
  rcases Nat.eq_zero_or_pos l.length with hl | hl
  · wr_omega
  have haX : a ∈ Set.Ico a (a + l.length) := Set.mem_Ico.mpr ⟨le_rfl, by wr_omega⟩
  have hown : h a ≠ none := Owns.mul_left (Owns.mul_right hO A) F h c hh a haX
  obtain ⟨h12, h3, c12, c3, -, -, -, hAO, -⟩ := hh
  have hdis := disjoint_of_owns hA hO hAO
  rcases hdom a hown with hE | hI
  · exact absurd haX (Set.disjoint_left.mp hdis hE)
  · have := (Set.mem_Ico.mp hI).1
    wr_omega

/-- **A free block after the call starts at `hp` or later.** The same argument as
`c1b_len_le`, for a block `F` of `n > 0` cells at `a` that the heap owns apart from `A`. -/
public theorem c1b_start_ge {A O F : Assn} {E : Set ℕ} {h : Heap} {c : ℤ} {a hp N n : ℕ}
    (hA : Owns E A) (hF : Owns (Set.Ico a (a + n)) F)
    (hh : ((A * O) * F) h c) (hdom : ∀ b, h b ≠ none → b ∈ E ∪ Set.Ico hp N) (hn : 0 < n) :
    hp ≤ a := by
  have haX : a ∈ Set.Ico a (a + n) := Set.mem_Ico.mpr ⟨le_rfl, by wr_omega⟩
  have hown : h a ≠ none := Owns.mul_right hF (A * O) h c hh a haX
  have hdis := disjoint_of_owns (Owns.mul_left hA O) hF hh
  rcases hdom a hown with hE | hI
  · exact absurd haX (Set.disjoint_left.mp hdis hE)
  · exact (Set.mem_Ico.mp hI).1

/-! ## The top with the length bounds -/

@[expose] public section

/-- The lengths of the eight outputs of the top that the later steps read are at most `B`. -/
def L131TopLens {x : L131TopInput} (r : L131TopRes x) (B : ℕ) : Prop :=
  r.R_sph.encode.length ≤ B ∧ r.Γ_work_sph.length ≤ B ∧ r.S_work.encode.length ≤ B ∧
  r.R_work.encode.length ≤ B ∧ r.vs_work.length ≤ B ∧ r.edges_work.length ≤ B ∧
  r.encC.length ≤ B ∧ r.encP.length ≤ B

/-- `l131TopSpec` with the lengths of the outputs at most the budget (`L131TopLens`), and with the
returned pointer at `x.hp` or later when `x.rem > 0`. -/
def l131TopSpecB (w C_disk : ℕ) : Spec L131TopInput where
  pre := (l131TopSpec w C_disk).pre
  post := fun x args v =>
    ⨆ (r : L131TopRes x) (pZList : ℕ) (pMz : ℕ) (pRsph : ℕ) (pGws : ℕ) (pSwork : ℕ) (pRwork : ℕ)
      (pVsW : ℕ) (pEW : ℕ) (pCwork : ℕ) (pPwork : ℕ) (pRows : ℕ),
      ⌜args = [x.g, x.p, x.σ, x.H, wallStateHeight x.p x.σ, claim13AT x.p,
          claim13AStep x.p (6 * x.σ + 21), claim13AJ0 x.p (6 * x.σ + 21),
          GM13.theorem_9_3_boundK x.p, GM13.theorem_7_7_boundL x.p,
          x.oh, x.vh, x.ov, x.vv, x.ohe, x.hE, x.ove, x.vE, x.bt, x.hp] ∧
        v ≤ x.hp + lemma131Budget C_disk x.p x.σ x.G ∧
        pZList + r.zList.length < 2 ^ w ∧ r.zCnt ≤ r.zList.length ∧
        pRsph + r.R_sph.encode.length ≤ v ∧ pGws + r.Γ_work_sph.length ≤ v ∧
        pSwork + r.S_work.encode.length ≤ v ∧ pRwork + r.R_work.encode.length ≤ v ∧
        pVsW + r.vs_work.length ≤ v ∧ pEW + r.edges_work.length ≤ v ∧
        pCwork + r.encC.length ≤ v ∧ pPwork + r.encP.length ≤ v ∧
        pRows + r.encR.length ≤ v ∧ L131TopLens r (lemma131Budget C_disk x.p x.σ x.G) ∧
        (0 < x.rem → x.hp ≤ v)⌝ *
      Assn.list x.g x.G.encode * x.wallAssn *
      l131TopOutAssn r pZList pMz pRsph pGws pSwork pRwork pVsW pEW pCwork pPwork pRows *
      Assn.free v x.rem

/-- The cells that the top may own: the words of `G`, the wall, and the free words. -/
def c1bTopDom (C_disk : ℕ) (x : L131TopInput) : Set ℕ :=
  (Set.Ico x.g (x.g + x.G.encode.length) ∪ c1bDom x.wallAssn) ∪
    Set.Ico x.hp (x.hp + lemma131Budget C_disk x.p x.σ x.G + x.rem)

end

private theorem c1b_pre_within (w C_disk : ℕ) (x : L131TopInput) (args : List ℕ) :
    L131Within (c1bTopDom C_disk x) ((l131TopSpec w C_disk).pre x args) := by
  unfold l131TopSpec
  dsimp only
  refine c1b_within_mono (c1b_within_mul (c1b_within_mul (c1b_within_mul (c1b_within_mul
    (c1b_within_pure _) (c1b_within_list x.g x.G.encode)) (c1b_within_dom x.wallAssn))
    (c1b_within_list x.hp (List.replicate (lemma131Budget C_disk x.p x.σ x.G + x.rem) 0)))
    (c1b_within_credits _)) ?_
  intro a ha
  simp only [Set.mem_union, Set.mem_empty_iff_false, false_or, or_false, List.length_replicate,
    c1bTopDom] at ha ⊢
  rcases ha with (ha | ha) | ha
  · exact Or.inl (Or.inl ha)
  · exact Or.inl (Or.inr ha)
  · exact Or.inr (by simpa [Nat.add_assoc] using ha)

/-- Prove that a product of atoms owns the cells of one of its lists. -/
syntax "c1b_owns" : tactic
macro_rules
  | `(tactic| c1b_owns) => `(tactic| first
      | with_reducible exact owns_list _ _
      | (with_reducible refine Owns.mul_left ?_ _); c1b_owns
      | (with_reducible refine Owns.mul_right ?_ _); c1b_owns)

/-- **The top with the length bounds.** A procedure that meets `l131TopSpec` meets
`l131TopSpecB`: the lengths are at most the budget, and the free block after the call starts at
`x.hp` or later. -/
public theorem l131TopB_of_meets {w C_disk : ℕ} {p : Program} {f : ℕ}
    (hS : Meets w p f (l131TopSpec w C_disk)) : Meets w p f (l131TopSpecB w C_disk) := by
  have hD := c1b_meets_dom (D := fun x _ => c1bTopDom C_disk x) hS
    (fun x args h c hpre a ha => c1b_pre_within w C_disk x args h c hpre a ha)
  refine Meets.conseq hD (fun x args => Assn.le_mul_gc _) ?_
  intro x args v h c ⟨hpost, hdom⟩
  refine Assn.le_mul_gc _ h c ?_
  simp only [l131TopSpec, Assn.iSup_apply] at hpost
  obtain ⟨r, pZ, pMz, pR, pG, pS, pRw, pV, pE, pC, pP, pRo, hpost⟩ := hpost
  simp only [l131TopSpecB, Assn.iSup_apply]
  refine ⟨r, pZ, pMz, pR, pG, pS, pRw, pV, pE, pC, pP, pRo, ?_⟩
  simp only [mul_assoc] at hpost ⊢
  obtain ⟨hφ, hrest⟩ := Assn.pure_mul_apply.mp hpost
  obtain ⟨h1, hv, h3, h4, hR, hG, hS, hRw, hV, hE, hC, hP, h13⟩ := hφ
  refine Assn.pure_mul_apply.mpr
    ⟨⟨h1, hv, h3, h4, hR, hG, hS, hRw, hV, hE, hC, hP, h13, ?_⟩, hrest⟩
  wr_set B := lemma131Budget C_disk x.p x.σ x.G
  wr_set E := Set.Ico x.g (x.g + x.G.encode.length) ∪ c1bDom x.wallAssn
  have hA : Owns E (Assn.list x.g x.G.encode * x.wallAssn) :=
    c1b_owns_mul (owns_list _ _) (c1b_owns_dom (c1b_sameDom_wall x))
  have hdom' : ∀ b, h b ≠ none → b ∈ E ∪ Set.Ico x.hp (x.hp + B + x.rem) := hdom
  -- regroup the atoms as `((G * wall) * out) * free`
  have hh : (((Assn.list x.g x.G.encode * x.wallAssn) *
      l131TopOutAssn r pZ pMz pR pG pS pRw pV pE pC pP pRo) * Assn.free v x.rem) h c := by
    simpa only [mul_assoc] using hrest
  have key : ∀ (a : ℕ) (l : List ℕ),
      Owns (Set.Ico a (a + l.length)) (l131TopOutAssn r pZ pMz pR pG pS pRw pV pE pC pP pRo) →
      a + l.length ≤ v → l.length ≤ B :=
    fun a l hO hal => c1b_len_le hA hO hh hdom' hal hv
  unfold l131TopOutAssn at key
  refine ⟨⟨key _ _ (by c1b_owns) hR, ?_, key _ _ (by c1b_owns) hS, key _ _ (by c1b_owns) hRw,
    key _ _ (by c1b_owns) hV, ?_, key _ _ (by c1b_owns) hC, key _ _ (by c1b_owns) hP⟩, ?_⟩
  · simpa using key _ (r.Γ_work_sph.map Fin.val) (by c1b_owns) (by simpa using hG)
  · simpa using key _ (r.edges_work.map Fin.val) (by c1b_owns) (by simpa using hE)
  · intro hrem
    refine c1b_start_ge (O := l131TopOutAssn r pZ pMz pR pG pS pRw pV pE pC pP pRo) hA ?_ hh hdom'
      hrem
    simpa only [Assn.free, List.length_replicate] using owns_list v (List.replicate x.rem 0)

end MinorDecomp.Wall

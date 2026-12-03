/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunCrop
public import MinorDecomp.Nest.BandAlgoLetterCrossRunStrip
public import MinorDecomp.Nest.BandAlgoLetterCrossRunRect
public import MinorDecomp.Nest.BandAlgoLetterCrossRunRefine
public import MinorDecomp.Nest.BandAlgoLetterCrossRunTabs2
public import MinorDecomp.Lean.Reclaim
import WordRAM.Sep.Tactic

/-!
# Heap Footprint Primitives for Crosscap Stage Bounds (`BandAlgoLetterCrossRunMainFootprintBase`)

Generic Word-RAM heap-footprint machinery used by `BandAlgoLetterCrossRunMainFootprint`:

- `tri_dom_sub`: any Word-RAM `Tri` preserves the owned heap domain (`dom h' ⊆ dom h`).
- `LcFixedDom`, `LcHeapCard`, `LcAddrLt`: deterministic-domain, finite-cardinality, and strict
  address-bound predicates on separation-logic assertions.
- `lcCropTabs_fits_of_addrLt`, `lcRectTabs_fits_of_addrLt`: recover `.Fits` from `LcAddrLt` and
  `WordsOk` on the post-state memory.
- `lcHeapCard_cropTabs`, `lcHeapCard_stripHitMem`, `lcHeapCard_rectTabs`: exact owned-cell counts
  for Stage (a), Stage 2a, and Stage (b) tables.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- `P` owns the exact deterministic address set `D`. -/
def LcFixedDom (D : Set ℕ) (P : Assn) : Prop :=
  ∀ h c, P h c → ∀ a, h a ≠ none ↔ a ∈ D

/-- Every heap satisfying `P` has a finite domain of exact cardinality `n`. -/
def LcHeapCard (n : ℕ) (P : Assn) : Prop :=
  ∀ h c, P h c → ∃ S : Finset ℕ, (∀ a, h a ≠ none ↔ a ∈ S) ∧ S.card = n

/-- Every cell owned by a heap satisfying `P` has address `< 2 ^ w - 1`. -/
def LcAddrLt (w : ℕ) (P : Assn) : Prop :=
  ∀ h c, P h c → ∀ a, h a ≠ none → a + 1 < 2 ^ w

/-- Exact owned-cell count of `lcRunCropTabs idx pt` (independent of `pt`). -/
noncomputable def lcCropTabsCard (idx : Lemma107Idx) : ℕ :=
  let cr := letterCrossCropDet idx
  let r0 := idx.c + 1
  let r0Verts := (if h : r0 < idx.s then (idx.C ⟨r0, h⟩).verts else []).map fun v => cr.vInv.getD v 0
  let ops := cr.outerCells.map Cell.ports
  let ovs := cr.outerCells.map Cell.verts
  let oes := cr.outerCells.map Cell.edges
  46 + cr.Ω_g.length + cr.vMask_g.length + cr.eMask_g.length +
  cr.M_out.F + cr.M_out.F + cr.M_out.F + cr.M_out.F +
  cr.outerCells.length + cr.outerCells.length +
  ops.flatten.length + (cr.outerCells.length + 1) +
  ovs.flatten.length + (cr.outerCells.length + 1) +
  oes.flatten.length + (cr.outerCells.length + 1) +
  cr.S_g.graph.encode.length + cr.S_g.sites.length + r0Verts.length +
  cr.keptV.length + cr.keptE.length + cr.bX0.length + cr.bY0.length +
  cr.X_sub.length + cr.Y_sub.length + cr.P_crop.encode.length + cr.mCI0.length

/-- Exact owned-cell count of `lcRunStripHitMem outBuf newHp S st rPtr` (independent of pointers). -/
noncomputable def lcStripHitCard (S : Society) (st : LetterCrossStripOut) : ℕ :=
  let n := S.graph.n; let m := S.graph.m; let sLen := S.sites.length
  let origV := subOrigV n (markPred st.M_V); let origE := maskOrigE S.graph st.M_E
  1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  st.XQ.length + (sLen - st.XQ.length) + st.YQ.reverse.length + (sLen - st.YQ.reverse.length) +
  st.M_V.length + st.M_E.length +
  origV.length + (n - origV.length) + origE.length + (m - origE.length) + st.R_st.encode.length

/-- Exact owned-cell count of `lcRunRectTabs idx st pt` (independent of `pt`). -/
noncomputable def lcRectTabsCard (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rps := rc2.rectCells.map Cell.ports
  let rvs := rc2.rectCells.map Cell.verts
  let res := rc2.rectCells.map Cell.edges
  38 + rc2.Zl.length + idx.S.graph.n + rc2.selAll.length +
  (Transaction.mk rc2.rails_S).encode.length +
  rc2.M_rect.F + rc2.M_rect.F + rc2.M_rect.F + rc2.M_rect.F +
  rc2.rectCells.length + rc2.rectCells.length +
  rps.flatten.length + (rc2.rectCells.length + 1) +
  rvs.flatten.length + (rc2.rectCells.length + 1) +
  res.flatten.length + (rc2.rectCells.length + 1) +
  rc2.rectVMask.length + rc2.rectEMask.length +
  rc2.inX.length + rc2.inR.length + rc2.inY.length + rc2.inL.length

/-- Exact owned-cell count of `lcRunInputTabs idx pt` (independent of `pt`). -/
noncomputable def lcInputTabsCard (idx : Lemma107Idx) : ℕ :=
  idx.cylEnc.length + idx.linkEnc.length + idx.gapEnc.length

/-- Exact owned-cell count of `lcRunRefineTabs idx st pt` (independent of `pt`). -/
noncomputable def lcRefineTabsCard (idx : Lemma107Idx) (st : LetterCrossStripOut) : ℕ :=
  let cr := letterCrossCropDet idx
  let rc2 := letterCrossRectDet idx cr st
  let rf := letterCrossRefineDet cr rc2
  16 + rf.M_A.F + rf.M_A.F + rf.M_A.F + rf.M_A.F +
  rf.faceAs_A.length + rf.faceBs_A.length +
  (lcRefineChordTabDet cr.M_out.F rf.M_A cr.outerCells cr.outerCells.length).length +
  rf.M_R.F + rf.M_R.F + rf.M_R.F + rf.M_R.F +
  rf.faceAs_R.length + rf.faceBs_R.length +
  (lcRefineChordTabDet rc2.M_rect.F rf.M_R rc2.rectCells rc2.rectCells.length).length

end

/-! ## 1. Domain Preservation and Generic Footprint Combinators -/

/-- Any Word-RAM triple preserves the owned heap domain: strengthening the frame to the full
complement of `h` shows every cell owned by `h'` was already owned by `h`. -/
public theorem tri_dom_sub {w : ℕ} {p : Program} {P : Regs → Assn} {s : Stmt}
    {Q : Outcome → Regs → Assn} (ht : Tri w p P s Q) :
    ∀ (st : State) (ω : ℕ → Bool) (h hf : Heap) (c : ℤ),
      P st.regs h c → h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
      ∃ o st' k h' c', Runs w p ω s st o st' k ∧ (Q o st'.regs * Assn.gc) h' c' ∧
        h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOk w ∧ (k : ℤ) + c' ≤ c ∧
        (∀ a, h' a ≠ none → h a ≠ none) := by
  classical
  intro st ω h hf c hP hd hin hok hw
  let hfBig : Heap := fun a => if h a = none then some (st.mem a) else none
  have hdBig : h.Disjoint hfBig := fun a => by
    by_cases ha : h a = none
    · exact Or.inl ha
    · exact Or.inr (by simp [hfBig, ha])
  have hinBig : (h.union hfBig).In st.mem := fun a v hv => by
    rw [Heap.union_apply] at hv
    cases ha : h a with
    | none =>
      simp only [ha, hfBig, ite_true, Option.none_or, Option.some.injEq] at hv; exact hv
    | some u =>
      simp only [ha, Option.some_or, Option.some.injEq] at hv; subst hv
      exact hin a u (by rw [Heap.union_apply, ha]; rfl)
  obtain ⟨o, st', k, h', c', hrun, hq, hd'Big, hin'Big, hok', hk⟩ :=
    ht st ω h hfBig c hP hdBig hinBig hok hw
  have hsub : ∀ a, h' a ≠ none → h a ≠ none := fun a ha' ha => by
    rcases hd'Big a with h1 | h2
    · exact ha' h1
    · simp [hfBig, ha] at h2
  have hd' : h'.Disjoint hf := fun a => by
    rcases hd a with h1 | h2
    · rcases hd'Big a with h3 | h4
      · exact Or.inl h3
      · simp [hfBig, h1] at h4
    · exact Or.inr h2
  have hin' : (h'.union hf).In st'.mem := fun a v hv => by
    rw [Heap.union_apply] at hv
    cases ha' : h' a with
    | none =>
      rw [ha', Option.none_or] at hv
      have ha : h a = none := (hd a).resolve_right (by simp [hv])
      have hv0 : st.mem a = v := hin a v (by rw [Heap.union_apply, ha, Option.none_or, hv])
      exact hin'Big a v (by rw [Heap.union_apply, ha', Option.none_or]; simp [hfBig, ha, hv0])
    | some u =>
      rw [ha', Option.some_or] at hv; cases hv
      exact hin'Big a v (by rw [Heap.union_apply, ha', Option.some_or])
  exact ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk, hsub⟩

public lemma lcFixedDom_list (p : ℕ) (xs : List ℕ) :
    LcFixedDom (Set.Ico p (p + xs.length)) (Assn.list p xs) := by
  intro h c hh a; rw [Assn.list_eq_cells] at hh; obtain ⟨rfl, -⟩ := hh
  by_cases ha : a ∈ Set.Ico p (p + xs.length)
  · simp [Heap.restrict_apply_of_mem ha, ha]
  · simp [Heap.restrict_apply_of_not_mem ha, ha]

public lemma lcFixedDom_free (p n : ℕ) : LcFixedDom (Set.Ico p (p + n)) (Assn.free p n) := by
  simpa [Assn.free] using lcFixedDom_list p (List.replicate n 0)

public lemma lcFixedDom_mul {D E : Set ℕ} {P Q : Assn}
    (hP : LcFixedDom D P) (hQ : LcFixedDom E Q) : LcFixedDom (D ∪ E) (P * Q) := by
  rintro h c ⟨h₁, h₂, c₁, c₂, -, rfl, -, h1, h2⟩ a
  rw [Heap.union_apply, Set.mem_union]
  cases ha1 : h₁ a with
  | none =>
    have hna : a ∉ D := fun ha => ((hP h₁ c₁ h1 a).mpr ha) ha1
    simpa [hna] using hQ h₂ c₂ h2 a
  | some v =>
    have ha : a ∈ D := (hP h₁ c₁ h1 a).mp (by simp [ha1]); simp [ha]

public lemma lcFixedDom_exists_mul {P Q : Assn}
    (hP : ∃ D, LcFixedDom D P) (hQ : ∃ E, LcFixedDom E Q) : ∃ F, LcFixedDom F (P * Q) := by
  obtain ⟨D, hD⟩ := hP; obtain ⟨E, hE⟩ := hQ; exact ⟨D ∪ E, lcFixedDom_mul hD hE⟩

public lemma lcHeapCard_list (p : ℕ) (xs : List ℕ) : LcHeapCard xs.length (Assn.list p xs) := by
  intro h c hh
  refine ⟨Finset.Ico p (p + xs.length), fun a => ?_, by simp⟩
  simpa [Finset.mem_Ico] using lcFixedDom_list p xs h c hh a

public lemma lcHeapCard_free (p n : ℕ) : LcHeapCard n (Assn.free p n) := by
  simpa [Assn.free] using lcHeapCard_list p (List.replicate n 0)

public lemma lcHeapCard_pointsTo (p v : ℕ) : LcHeapCard 1 (p ↦ v) := by
  rintro h c ⟨rfl, -⟩
  refine ⟨{p}, fun a => ?_, by simp⟩
  by_cases ha : a = p <;> simp [Heap.single, ha]

public lemma lcHeapCard_block (p n : ℕ) : LcHeapCard n (Assn.block p n) := by
  intro h c hh
  obtain ⟨l, hl⟩ := (Assn.iSup_apply _ _ _).mp hh
  obtain ⟨hlen, hlist⟩ := Assn.pure_mul_apply.mp hl
  simpa [hlen] using lcHeapCard_list p l h c hlist

public lemma lcHeapCard_mul {m n : ℕ} {P Q : Assn} (hP : LcHeapCard m P) (hQ : LcHeapCard n Q) :
    LcHeapCard (m + n) (P * Q) := by
  classical
  rintro h c ⟨h₁, h₂, c₁, c₂, hd, rfl, -, h1, h2⟩
  obtain ⟨S₁, hS₁, hc₁⟩ := hP h₁ c₁ h1
  obtain ⟨S₂, hS₂, hc₂⟩ := hQ h₂ c₂ h2
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun a ha1 ha2 => by
    rcases hd a with h | h
    · exact ((hS₁ a).mpr ha1) h
    · exact ((hS₂ a).mpr ha2) h
  refine ⟨S₁ ∪ S₂, fun a => ?_, by rw [Finset.card_union_of_disjoint hdisj, hc₁, hc₂]⟩
  rw [Heap.union_apply, Finset.mem_union]
  cases ha1 : h₁ a with
  | none =>
    have hna : a ∉ S₁ := fun ha => ((hS₁ a).mpr ha) ha1
    simpa [hna] using hS₂ a
  | some v =>
    have ha : a ∈ S₁ := (hS₁ a).mp (by simp [ha1]); simp [ha]

public lemma lcHeapCard_le_of_sub {m n : ℕ} {P Q : Assn} {h₁ h₂ : Heap} {c₁ c₂ : ℤ}
    (hP : LcHeapCard m P) (hQ : LcHeapCard n Q) (h1 : P h₁ c₁) (h2 : Q h₂ c₂)
    (hsub : ∀ a, h₁ a ≠ none → h₂ a ≠ none) : m ≤ n := by
  obtain ⟨S₁, hS₁, hc₁⟩ := hP h₁ c₁ h1
  obtain ⟨S₂, hS₂, hc₂⟩ := hQ h₂ c₂ h2
  have hS : S₁ ⊆ S₂ := fun a ha => (hS₂ a).mp (hsub a ((hS₁ a).mpr ha))
  rw [← hc₁, ← hc₂]; exact Finset.card_le_card hS

public lemma lcAddrLt_list {w p : ℕ} {xs : List ℕ} (h : p + xs.length < 2 ^ w) :
    LcAddrLt w (Assn.list p xs) := by
  intro h0 c0 hh a ha
  have hm := (lcFixedDom_list p xs h0 c0 hh a).mp ha
  simp only [Set.mem_Ico] at hm; wr_omega

public lemma lcAddrLt_free {w p n : ℕ} (h : p + n < 2 ^ w) : LcAddrLt w (Assn.free p n) := by
  simpa [Assn.free] using lcAddrLt_list (xs := List.replicate n 0) (by simpa using h)

public lemma lcAddrLt_pointsTo {w p v : ℕ} (h : p + 1 < 2 ^ w) : LcAddrLt w (p ↦ v) := by
  rintro h0 c0 ⟨rfl, -⟩ a ha
  by_cases hap : a = p
  · subst hap; exact h
  · simp [Heap.single, hap] at ha

public lemma lcAddrLt_block {w p n : ℕ} (h : p + n < 2 ^ w) : LcAddrLt w (Assn.block p n) := by
  intro h0 c0 hh a ha
  obtain ⟨l, hl⟩ := (Assn.iSup_apply _ _ _).mp hh
  obtain ⟨hlen, hlist⟩ := Assn.pure_mul_apply.mp hl
  exact lcAddrLt_list (by rw [hlen]; exact h) h0 c0 hlist a ha

public lemma lcAddrLt_mul {w : ℕ} {P Q : Assn} (hP : LcAddrLt w P) (hQ : LcAddrLt w Q) :
    LcAddrLt w (P * Q) := by
  rintro h c ⟨h₁, h₂, c₁, c₂, -, rfl, -, h1, h2⟩ a ha
  rw [Heap.union_apply] at ha
  cases ha1 : h₁ a with
  | none => rw [ha1] at ha; exact hQ h₂ c₂ h2 a ha
  | some v => exact hP h₁ c₁ h1 a (by simp [ha1])

public lemma lcUnion_ne_none_left {h₁ h₂ : Heap} {a : ℕ} (h : h₁ a ≠ none) :
    (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]; cases h₁a : h₁ a with | none => exact absurd h₁a h | some v => simp

public lemma lcUnion_ne_none_right {h₁ h₂ : Heap} {a : ℕ} (h : h₂ a ≠ none) :
    (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]; cases h₁a : h₁ a with | none => simpa using h | some v => simp

public lemma lcOwns_mul {D E : Set ℕ} {P Q : Assn} (hP : Owns D P) (hQ : Owns E Q) :
    Owns (D ∪ E) (P * Q) := by
  rintro h c ⟨h₁, h₂, c₁, c₂, -, rfl, -, h1, h2⟩ a (haD | haE)
  · exact lcUnion_ne_none_left (hP h₁ c₁ h1 a haD)
  · exact lcUnion_ne_none_right (hQ h₂ c₂ h2 a haE)

public lemma lcOwns_free (a n : ℕ) : Owns (Set.Ico a (a + n)) (Assn.free a n) := by
  simpa [Assn.free] using owns_list a (List.replicate n 0)

public lemma lcFixedDom_in_free {D : Set ℕ} {A B C : Assn} {hp L : ℕ} {h h' : Heap} {c c' : ℤ}
    (hA : LcFixedDom D A) (hpre : (A * Assn.free hp L) h c)
    (hpost : (A * B * C) h' c') (hsub : ∀ a, h' a ≠ none → h a ≠ none)
    {E : Set ℕ} (hB : Owns E B) :
    E ⊆ Set.Ico hp (hp + L) := by
  obtain ⟨hA0, hFr0, cA0, cFr0, -, rfl, -, hhA0, hhFr0⟩ := hpre
  obtain ⟨hAB, hC, cAB, cC, -, rfl, -, ⟨hA1, hB1, cA1, cB1, hdAB, rfl, -, hhA1, hhB1⟩, -⟩ := hpost
  intro a haE
  have hb : hB1 a ≠ none := hB hB1 cB1 hhB1 a haE
  have ha1 : hA1 a = none := (hdAB a).resolve_right hb
  have hnaD : a ∉ D := fun haD => ((hA hA1 cA1 hhA1 a).mpr haD) ha1
  have ha0 : hA0 a = none := by by_contra hne; exact hnaD ((hA hA0 cA0 hhA0 a).mp hne)
  have hmem : (hA0.union hFr0) a ≠ none :=
    hsub a (lcUnion_ne_none_left (lcUnion_ne_none_right hb))
  rw [Heap.union_apply, ha0] at hmem
  exact (lcFixedDom_free hp L hFr0 cFr0 hhFr0 a).mp hmem

public lemma lcFinset_Ico_card_disj2 {a₁ n₁ a₂ n₂ hp L : ℕ}
    (h1 : Set.Ico a₁ (a₁ + n₁) ⊆ Set.Ico hp (hp + L))
    (h2 : Set.Ico a₂ (a₂ + n₂) ⊆ Set.Ico hp (hp + L))
    (hd : Disjoint (Set.Ico a₁ (a₁ + n₁)) (Set.Ico a₂ (a₂ + n₂))) :
    n₁ + n₂ ≤ L := by
  have hsub : Finset.Ico a₁ (a₁ + n₁) ∪ Finset.Ico a₂ (a₂ + n₂) ⊆ Finset.Ico hp (hp + L) := by
    intro x hx; simp only [Finset.mem_union, Finset.mem_Ico] at hx ⊢
    rcases hx with hx | hx; exact h1 hx; exact h2 hx
  have hdisj : Disjoint (Finset.Ico a₁ (a₁ + n₁)) (Finset.Ico a₂ (a₂ + n₂)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Set.disjoint_left.mp hd (Finset.mem_Ico.mp hx1) (Finset.mem_Ico.mp hx2)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico, Nat.card_Ico] at hcard
  wr_omega

public lemma lcPeel_mul {w : ℕ} {P Q : Assn} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hh : (P * Q) h c) (hAddr : ∀ a, h a ≠ none → a + 1 < 2 ^ w) (hin : h.In mem) :
    ∃ h1 h2 c1 c2, P h1 c1 ∧ Q h2 c2 ∧
      (∀ a, h1 a ≠ none → a + 1 < 2 ^ w) ∧ (∀ a, h2 a ≠ none → a + 1 < 2 ^ w) ∧
      h1.In mem ∧ h2.In mem := by
  obtain ⟨h1, h2, c1, c2, hd, rfl, -, hP, hQ⟩ := hh
  refine ⟨h1, h2, c1, c2, hP, hQ, fun a ha => hAddr a (lcUnion_ne_none_left ha),
    fun a ha => hAddr a (lcUnion_ne_none_right ha),
    fun a v hv => hin a v (by rw [Heap.union_apply, hv]; rfl),
    fun a v hv => hin a v (by rw [Heap.union_apply, (hd a).resolve_right (by simp [hv])]; exact hv)⟩

private lemma list_end_lt_single {w p : ℕ} {xs : List ℕ} {h : Heap} {c : ℤ}
    (hh : Assn.list p xs h c) (hAddr : ∀ a, h a ≠ none → a + 1 < 2 ^ w)
    (hp : p < 2 ^ w) : p + xs.length < 2 ^ w := by
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · wr_omega
  · have hmem : p + xs.length - 1 ∈ Set.Ico p (p + xs.length) := by simp only [Set.mem_Ico]; wr_omega
    have := hAddr (p + xs.length - 1) (owns_list p xs h c hh _ hmem); wr_omega

private lemma list_elem_lt_single {w p : ℕ} {xs : List ℕ} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hh : Assn.list p xs h c) (hin : h.In mem) (hwo : ∀ a, mem a < 2 ^ w)
    {i : ℕ} (hi : i < xs.length) : xs[i] < 2 ^ w := by
  rw [Assn.list_eq_cells] at hh; obtain ⟨rfl, -⟩ := hh
  have hmem : p + i ∈ Set.Ico p (p + xs.length) := by simp only [Set.mem_Ico]; wr_omega
  have heq : Heap.restrict (Set.Ico p (p + xs.length)) (fun a => xs.getD (a - p) 0) (p + i) =
      some (xs[i]) := by
    rw [Heap.restrict_apply_of_mem hmem]; simp [hi]
  rw [← hin (p + i) (xs[i]) heq]; exact hwo (p + i)

public lemma lcRend_encode_pos (R : Rendition) : 0 < R.encode.length := by
  simp [Rendition.encode]

private lemma cropTabs_len_facts (idx : Lemma107Idx) (hf : LcRunCropFacts idx) :
    let cr := letterCrossCropDet idx
    cr.vMask_g.length = idx.S.graph.n ∧ cr.eMask_g.length = idx.S.graph.m ∧
    cr.bX0.length = idx.r ∧ cr.bY0.length = idx.r := by
  have hraw := hf.hRawG_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hraw.2.2.2.2.2.2.2.1]; simp [innerSideVertMask, markListMask_length]
  · rw [hraw.2.2.2.2.2.2.2.2.1]; simp [innerSideEdgeMask, markListMask_length]
  · rw [hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp
  · rw [hraw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp

/-! ## 2. Stage (a), Stage 2a, and Stage (b) Table Footprint Lemmas -/

section TabFootprints

attribute [local irreducible] letterCrossCropDet letterCrossRectDet letterCrossRefineDet
  cylParts encParts Lemma107Idx.cylEnc

public lemma lcFixedDom_inputTabs (idx : Lemma107Idx) (pt : LcRunInputPtrs) :
    ∃ D, LcFixedDom D (lcRunInputTabs idx pt) := by
  unfold lcRunInputTabs; repeat first | exact ⟨_, lcFixedDom_list _ _⟩ | apply lcFixedDom_exists_mul

public lemma lcFixedDom_cropTabs (idx : Lemma107Idx) (pt : LcRunCropPtrs) :
    ∃ D, LcFixedDom D (lcRunCropTabs idx pt) := by
  unfold lcRunCropTabs; repeat first | exact ⟨_, lcFixedDom_list _ _⟩ | apply lcFixedDom_exists_mul

public lemma lcAddrLt_cropTabs {w : ℕ} {idx : Lemma107Idx} {pt : LcRunCropPtrs}
    (hf : LcRunCropFacts idx) (hF : pt.Fits idx w) : LcAddrLt w (lcRunCropTabs idx pt) := by
  obtain ⟨hvL, heL, hbXL, hbYL⟩ := cropTabs_len_facts idx hf
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26⟩ := hF
  have hDL : (lcRunCropDesc idx pt).length = 46 := rfl
  unfold lcRunCropTabs; dsimp only
  repeat first
    | (apply lcAddrLt_list; first
        | (rw [hDL]; exact h0)
        | exact h1 | (rw [hvL]; exact h2) | (rw [heL]; exact h3)
        | (rw [mapT0Table_length]; exact h4) | (rw [mapT1Table_length]; exact h5)
        | (rw [mapT2Table_length]; exact h6) | (rw [nodeMapLabEnc_length]; exact h7)
        | (rw [List.length_map]; exact h8) | (rw [List.length_map]; exact h9)
        | exact h10 | (simp only [csrListOffs, List.length_ofFn, List.length_map]; wr_omega)
        | exact h12 | exact h14 | exact h16 | exact h17
        | (simp only [List.length_map]; split_ifs at h18 ⊢ <;> simpa using h18)
        | exact h19 | exact h20 | (rw [hbXL]; exact h21) | (rw [hbYL]; exact h22)
        | exact h23 | exact h24 | exact h25 | exact h26)
    | apply lcAddrLt_mul

/-- Recover `pt.Fits idx w` for `lcRunCropTabs` from strict address bounds and `WordsOk`. -/
public lemma lcCropTabs_fits_of_addrLt {w : ℕ} {idx : Lemma107Idx} {pt : LcRunCropPtrs}
    {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hf : LcRunCropFacts idx) (hh : lcRunCropTabs idx pt h c)
    (hAddr : ∀ a, h a ≠ none → a + 1 < 2 ^ w)
    (hin : h.In mem) (hwo : ∀ a, mem a < 2 ^ w) : pt.Fits idx w := by
  obtain ⟨hvL, heL, hbXL, hbYL⟩ := cropTabs_len_facts idx hf
  unfold lcRunCropTabs at hh
  obtain ⟨h, h26, c, c26, hh, hh26, hAddr, hA26, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h25, c, c25, hh, hh25, hAddr, hA25, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h24, c, c24, hh, hh24, hAddr, hA24, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h23, c, c23, hh, hh23, hAddr, hA23, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h22, c, c22, hh, hh22, hAddr, hA22, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h21, c, c21, hh, hh21, hAddr, hA21, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h20, c, c20, hh, hh20, hAddr, hA20, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h19, c, c19, hh, hh19, hAddr, hA19, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h18, c, c18, hh, hh18, hAddr, hA18, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h17, c, c17, hh, hh17, hAddr, hA17, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h16, c, c16, hh, hh16, hAddr, hA16, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h15, c, c15, hh, hh15, hAddr, hA15, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h14, c, c14, hh, hh14, hAddr, hA14, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h13, c, c13, hh, hh13, hAddr, hA13, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h12, c, c12, hh, hh12, hAddr, hA12, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h11, c, c11, hh, hh11, hAddr, hA11, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h10, c, c10, hh, hh10, hAddr, hA10, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h9, c, c9, hh, hh9, hAddr, hA9, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h8, c, c8, hh, hh8, hAddr, hA8, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h7, c, c7, hh, hh7, hAddr, hA7, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h6, c, c6, hh, hh6, hAddr, hA6, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h5, c, c5, hh, hh5, hAddr, hA5, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h4, c, c4, hh, hh4, hAddr, hA4, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h3, c, c3, hh, hh3, hAddr, hA3, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h2, c, c2, hh, hh2, hAddr, hA2, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h0, h1, c0, c1, hh0, hh1, hA0, hA1, hin0, -⟩ := lcPeel_mul hh hAddr hin
  have hDL : (lcRunCropDesc idx pt).length = 46 := rfl
  have hpD : pt.pDesc + 46 < 2 ^ w := by
    have hmem : pt.pDesc + 45 ∈ Set.Ico pt.pDesc (pt.pDesc + (lcRunCropDesc idx pt).length) := by
      simp only [Set.mem_Ico, hDL]; wr_omega
    have := hA0 (pt.pDesc + 45) (owns_list _ _ h0 c0 hh0 _ hmem); wr_omega
  have hs : ∀ i (hi : i < 46), (lcRunCropDesc idx pt)[i]'(by wr_omega) < 2 ^ w := fun i hi =>
    list_elem_lt_single hh0 hin0 hwo (by wr_omega)
  dsimp only [LcRunCropPtrs.Fits]
  refine ⟨hpD,
    list_end_lt_single hh1 hA1 (hs 0 (by wr_omega)),
    by rw [← hvL]; exact list_end_lt_single hh2 hA2 (hs 1 (by wr_omega)),
    by rw [← heL]; exact list_end_lt_single hh3 hA3 (hs 2 (by wr_omega)),
    by rw [← mapT0Table_length]; exact list_end_lt_single hh4 hA4 (hs 3 (by wr_omega)),
    by rw [← mapT1Table_length]; exact list_end_lt_single hh5 hA5 (hs 4 (by wr_omega)),
    by rw [← mapT2Table_length]; exact list_end_lt_single hh6 hA6 (hs 5 (by wr_omega)),
    by rw [← nodeMapLabEnc_length]; exact list_end_lt_single hh7 hA7 (hs 6 (by wr_omega)),
    by simpa using list_end_lt_single hh8 hA8 (hs 7 (by wr_omega)),
    by simpa using list_end_lt_single hh9 hA9 (hs 8 (by wr_omega)),
    list_end_lt_single hh10 hA10 (hs 9 (by wr_omega)),
    by have := list_end_lt_single hh11 hA11 (hs 10 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    list_end_lt_single hh12 hA12 (hs 11 (by wr_omega)),
    by have := list_end_lt_single hh13 hA13 (hs 12 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    list_end_lt_single hh14 hA14 (hs 13 (by wr_omega)),
    by have := list_end_lt_single hh15 hA15 (hs 14 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    list_end_lt_single hh16 hA16 (hs 15 (by wr_omega)),
    list_end_lt_single hh17 hA17 (hs 16 (by wr_omega)),
    by have := list_end_lt_single hh18 hA18 (hs 17 (by wr_omega)); simp only [List.length_map] at this; split_ifs at this ⊢ <;> simpa using this,
    list_end_lt_single hh19 hA19 (hs 18 (by wr_omega)),
    list_end_lt_single hh20 hA20 (hs 19 (by wr_omega)),
    by rw [← hbXL]; exact list_end_lt_single hh21 hA21 (hs 20 (by wr_omega)),
    by rw [← hbYL]; exact list_end_lt_single hh22 hA22 (hs 21 (by wr_omega)),
    list_end_lt_single hh23 hA23 (hs 22 (by wr_omega)),
    list_end_lt_single hh24 hA24 (hs 23 (by wr_omega)),
    list_end_lt_single hh25 hA25 (hs 24 (by wr_omega)),
    list_end_lt_single hh26 hA26 (hs 25 (by wr_omega))⟩

public lemma lcAddrLt_rectTabs {w : ℕ} {idx : Lemma107Idx} {st : LetterCrossStripOut}
    {pt : LcRunRectPtrs}
    (hrm : (letterCrossRectDet idx (letterCrossCropDet idx) st).rectVMask.length = idx.S.graph.n ∧
      (letterCrossRectDet idx (letterCrossCropDet idx) st).rectEMask.length = idx.S.graph.m)
    (hF : pt.Fits idx st w) : LcAddrLt w (lcRunRectTabs idx st pt) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ := hF
  have hDL : (lcRunRectDesc idx st pt).length = 38 := rfl
  unfold lcRunRectTabs; dsimp only
  repeat first
    | (apply lcAddrLt_list; first
        | (rw [hDL]; exact h0)
        | exact h1 | (rw [markListMask_length]; exact h2)
        | exact h3 | exact h4
        | (rw [mapT0Table_length]; exact h5) | (rw [mapT1Table_length]; exact h6)
        | (rw [mapT2Table_length]; exact h7) | (rw [nodeMapLabEnc_length]; exact h8)
        | (rw [List.length_map]; exact h9) | (rw [List.length_map]; exact h10)
        | exact h11 | (simp only [csrListOffs, List.length_ofFn, List.length_map]; wr_omega)
        | exact h13 | exact h15
        | (rw [hrm.1]; exact h17) | (rw [hrm.2]; exact h18)
        | exact h19 | exact h20 | exact h21 | exact h22)
    | apply lcAddrLt_mul

/-- Recover `pt.Fits idx st w` for `lcRunRectTabs` from strict address bounds and `WordsOk`. -/
public lemma lcRectTabs_fits_of_addrLt {w : ℕ} {idx : Lemma107Idx} {st : LetterCrossStripOut}
    {pt : LcRunRectPtrs} {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hrm : (letterCrossRectDet idx (letterCrossCropDet idx) st).rectVMask.length = idx.S.graph.n ∧
      (letterCrossRectDet idx (letterCrossCropDet idx) st).rectEMask.length = idx.S.graph.m)
    (hh : lcRunRectTabs idx st pt h c)
    (hAddr : ∀ a, h a ≠ none → a + 1 < 2 ^ w)
    (hin : h.In mem) (hwo : ∀ a, mem a < 2 ^ w) : pt.Fits idx st w := by
  unfold lcRunRectTabs at hh
  obtain ⟨h, h22, c, c22, hh, hh22, hAddr, hA22, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h21, c, c21, hh, hh21, hAddr, hA21, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h20, c, c20, hh, hh20, hAddr, hA20, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h19, c, c19, hh, hh19, hAddr, hA19, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h18, c, c18, hh, hh18, hAddr, hA18, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h17, c, c17, hh, hh17, hAddr, hA17, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h16, c, c16, hh, hh16, hAddr, hA16, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h15, c, c15, hh, hh15, hAddr, hA15, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h14, c, c14, hh, hh14, hAddr, hA14, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h13, c, c13, hh, hh13, hAddr, hA13, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h12, c, c12, hh, hh12, hAddr, hA12, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h11, c, c11, hh, hh11, hAddr, hA11, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h10, c, c10, hh, hh10, hAddr, hA10, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h9, c, c9, hh, hh9, hAddr, hA9, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h8, c, c8, hh, hh8, hAddr, hA8, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h7, c, c7, hh, hh7, hAddr, hA7, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h6, c, c6, hh, hh6, hAddr, hA6, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h5, c, c5, hh, hh5, hAddr, hA5, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h4, c, c4, hh, hh4, hAddr, hA4, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h3, c, c3, hh, hh3, hAddr, hA3, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h, h2, c, c2, hh, hh2, hAddr, hA2, hin, -⟩ := lcPeel_mul hh hAddr hin
  obtain ⟨h0, h1, c0, c1, hh0, hh1, hA0, hA1, hin0, -⟩ := lcPeel_mul hh hAddr hin
  have hDL : (lcRunRectDesc idx st pt).length = 38 := rfl
  have hpD : pt.pDesc + 38 < 2 ^ w := by
    have hmem : pt.pDesc + 37 ∈ Set.Ico pt.pDesc (pt.pDesc + (lcRunRectDesc idx st pt).length) := by
      simp only [Set.mem_Ico, hDL]; wr_omega
    have := hA0 (pt.pDesc + 37) (owns_list _ _ h0 c0 hh0 _ hmem); wr_omega
  have hs : ∀ i (hi : i < 38), (lcRunRectDesc idx st pt)[i]'(by wr_omega) < 2 ^ w := fun i hi =>
    list_elem_lt_single hh0 hin0 hwo (by wr_omega)
  dsimp only [LcRunRectPtrs.Fits]
  refine ⟨hpD,
    list_end_lt_single hh1 hA1 (hs 0 (by wr_omega)),
    by rw [← markListMask_length idx.S.graph.n]; exact list_end_lt_single hh2 hA2 (hs 1 (by wr_omega)),
    list_end_lt_single hh3 hA3 (hs 2 (by wr_omega)),
    list_end_lt_single hh4 hA4 (hs 3 (by wr_omega)),
    by rw [← mapT0Table_length]; exact list_end_lt_single hh5 hA5 (hs 4 (by wr_omega)),
    by rw [← mapT1Table_length]; exact list_end_lt_single hh6 hA6 (hs 5 (by wr_omega)),
    by rw [← mapT2Table_length]; exact list_end_lt_single hh7 hA7 (hs 6 (by wr_omega)),
    by rw [← nodeMapLabEnc_length]; exact list_end_lt_single hh8 hA8 (hs 7 (by wr_omega)),
    by simpa using list_end_lt_single hh9 hA9 (hs 8 (by wr_omega)),
    by simpa using list_end_lt_single hh10 hA10 (hs 9 (by wr_omega)),
    list_end_lt_single hh11 hA11 (hs 10 (by wr_omega)),
    by have := list_end_lt_single hh12 hA12 (hs 11 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    list_end_lt_single hh13 hA13 (hs 12 (by wr_omega)),
    by have := list_end_lt_single hh14 hA14 (hs 13 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    list_end_lt_single hh15 hA15 (hs 14 (by wr_omega)),
    by have := list_end_lt_single hh16 hA16 (hs 15 (by wr_omega)); simp [csrListOffs] at this; wr_omega,
    by rw [← hrm.1]; exact list_end_lt_single hh17 hA17 (hs 16 (by wr_omega)),
    by rw [← hrm.2]; exact list_end_lt_single hh18 hA18 (hs 17 (by wr_omega)),
    list_end_lt_single hh19 hA19 (hs 18 (by wr_omega)),
    list_end_lt_single hh20 hA20 (hs 19 (by wr_omega)),
    list_end_lt_single hh21 hA21 (hs 20 (by wr_omega)),
    list_end_lt_single hh22 hA22 (hs 21 (by wr_omega))⟩

public lemma lcHeapCard_cropTabs (idx : Lemma107Idx) (pt : LcRunCropPtrs) :
    LcHeapCard (lcCropTabsCard idx) (lcRunCropTabs idx pt) := by
  unfold lcRunCropTabs lcCropTabsCard; dsimp only
  have hL : (lcRunCropDesc idx pt).length = 46 := rfl
  have h0 := lcHeapCard_list pt.pDesc (lcRunCropDesc idx pt); rw [hL] at h0
  repeat apply lcHeapCard_mul
  all_goals
    first
    | exact h0
    | exact lcHeapCard_list _ _
    | (convert lcHeapCard_list _ _ using 1;
       simp only [mapT0Table_length, mapT1Table_length, mapT2Table_length, nodeMapLabEnc_length,
         List.length_map, csrListOffs, List.length_ofFn])

public lemma lcHeapCard_stripHitMem (outBuf newHp : ℕ) (S : Society) (st : LetterCrossStripOut)
    (rPtr : ℕ) : LcHeapCard (lcStripHitCard S st) (lcRunStripHitMem outBuf newHp S st rPtr) := by
  unfold lcRunStripHitMem lcStripHitCard; dsimp only
  repeat first
    | apply lcHeapCard_pointsTo
    | apply lcHeapCard_list
    | apply lcHeapCard_block
    | apply lcHeapCard_mul

public lemma lcHeapCard_rectTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRectPtrs) : LcHeapCard (lcRectTabsCard idx st) (lcRunRectTabs idx st pt) := by
  unfold lcRunRectTabs lcRectTabsCard; dsimp only
  have hL : (lcRunRectDesc idx st pt).length = 38 := rfl
  have h0 := lcHeapCard_list pt.pDesc (lcRunRectDesc idx st pt); rw [hL] at h0
  repeat apply lcHeapCard_mul
  all_goals
    first
    | exact h0
    | exact lcHeapCard_list _ _
    | (convert lcHeapCard_list _ _ using 1;
       simp only [mapT0Table_length, mapT1Table_length, mapT2Table_length, nodeMapLabEnc_length,
         List.length_map, csrListOffs, List.length_ofFn, markListMask_length])

public lemma lcHeapCard_inputTabs (idx : Lemma107Idx) (pt : LcRunInputPtrs) :
    LcHeapCard (lcInputTabsCard idx) (lcRunInputTabs idx pt) := by
  unfold lcRunInputTabs lcInputTabsCard
  exact lcHeapCard_mul (lcHeapCard_mul (lcHeapCard_list _ _) (lcHeapCard_list _ _))
    (lcHeapCard_list _ _)

public lemma lcHeapCard_refineTabs (idx : Lemma107Idx) (st : LetterCrossStripOut)
    (pt : LcRunRefinePtrs) : LcHeapCard (lcRefineTabsCard idx st) (lcRunRefineTabs idx st pt) := by
  unfold lcRunRefineTabs lcRefineTabsCard; dsimp only
  have hL : (lcRunRefineDesc idx st pt).length = 16 := rfl
  have h0 := lcHeapCard_list pt.pDesc (lcRunRefineDesc idx st pt); rw [hL] at h0
  repeat apply lcHeapCard_mul
  all_goals
    first
    | exact h0
    | exact lcHeapCard_list _ _
    | (convert lcHeapCard_list _ _ using 1;
       simp only [mapT0Table_length, mapT1Table_length, mapT2Table_length, nodeMapLabEnc_length])

end TabFootprints

end MinorDecomp

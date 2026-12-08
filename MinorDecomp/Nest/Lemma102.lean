module

public import MinorDecomp.Nest.Lemma102Fans
public import MinorDecomp.Drivers.Contracts
import WordRAM.Entry
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.2 (Mathematics): Fill a disk with few disjoint crossing pairs (`lem:classify-disk`)

This file formalizes the mathematical proof of **Lemma 10.2** ("Fill a disk with few disjoint
crossing pairs", `\label{lem:classify-disk}`, Section 10) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026), parameterized by `DiskSplitHyp` (Lemma 10.8, instantiated in
`Lemma108.lean`) and Lemma 8.1 (`CylinderContract` / `exists_cylinder`).

## The order of the crooked transactions

`Cylinder` (Lemma 8.1 / Graph Minors IX (6.1)) excludes *improper* crooked transactions of order
`u_cyl` and returns a cylindrical rendition of depth `≤ 18 u_cyl + 4`, whereas Lemma 10.4 tests
*proper* crooked transactions of order `u`. By `exists_proper_crooked_of_improper_crooked`
(`ProperFromImproper.lean`), excluding proper crooked `u`-transactions excludes improper crooked
`(2u - 2)`-transactions, giving terminal depth `≤ 18 (2u - 2) + 4 = 36u - 32`. Taking
`fillOrderBound m p B = 2 * (m p B) ^ (3 * B - 2)` (with `t₀ = T / 2 = m ^ (3 * B - 2)`) and
running the recursion on the inner `t₀` cycles and first `t₀` radial paths ensures
`36 * (t₀ / 32) - 32 < 2 * t₀ = T`, deletions `≤ t₀ < T`, and breadth `≤ 2 ^ (3 * B - 2) ≤ T`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. Order bound `T(p, B)` -/

/-- The computable order bound `T(p, B) = 2 * m(p, B) ^ (3 * B - 2)` for Lemma 10.2. -/
def fillOrderBound (m : ℕ → ℕ → ℕ) (p B : ℕ) : ℕ :=
  2 * (m p B) ^ (3 * B - 2)

end

public section

theorem fillOrderBound_computable {m : ℕ → ℕ → ℕ} (hm : Computable₂ m) :
    Computable₂ (fillOrderBound m) := by
  unfold fillOrderBound
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h1 : Computable₂ (fun (_p B : ℕ) => 3 * B - 2) :=
    Primrec.nat_sub.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 3) Computable.snd)
      (Computable.const 2)
  have h2 : Computable₂ (fun p B : ℕ => (m p B) ^ (3 * B - 2)) :=
    hpow.to_comp.comp hm h1
  exact Primrec.nat_mul.to_comp.comp (Computable.const 2) h2

/-! ## 2. Cylindrical terminal helpers and `CylinderContract` extractor -/

theorem isCylindrical_breadth_le_one {R : Rendition} (hCyl : R.IsCylindrical) :
    R.breadth ≤ 1 := by
  unfold Rendition.breadth
  have haux : ∀ (L : List Cell) (k : ℕ),
      (∀ i : Fin L.length, i.1 ≠ k → L[i].ports.length ≤ 3) →
      (L.filter fun c => decide (4 ≤ c.ports.length)).length ≤ 1 := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons a tl ih =>
      intro k hk
      simp only [List.filter_cons]
      cases k with
      | zero =>
        have htl : (tl.filter fun c => decide (4 ≤ c.ports.length)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro c hc
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          have hle := hk ⟨i + 1, by rw [List.length_cons]; omega⟩ (by dsimp only; omega)
          simp only [Fin.getElem_fin, List.getElem_cons_succ] at hle
          simp only [decide_eq_true_eq]; omega
        cases decide (4 ≤ a.ports.length) <;> simp [htl]
      | succ k' =>
        have ha : a.ports.length ≤ 3 := by
          have := hk ⟨0, by rw [List.length_cons]; omega⟩ (by dsimp only; omega)
          simpa using this
        have hdec : decide (4 ≤ a.ports.length) = false := by simp; omega
        rw [hdec]
        exact ih k' fun i hi => by
          have := hk ⟨i.1 + 1, by rw [List.length_cons]; omega⟩ (by dsimp only; omega)
          simpa using this
  exact haux R.cells R.center hCyl.2

theorem isCylindrical_closedVortexDisksDisjoint {R : Rendition} (hCyl : R.IsCylindrical) :
    R.ClosedVortexDisksDisjoint := by
  intro i j hij hi4 hj4
  exfalso
  by_cases hi : i.1 = R.center
  · have hj : j.1 ≠ R.center := fun h => hij (Fin.ext (hi.trans h.symm))
    have := hCyl.2 j hj; omega
  · have := hCyl.2 i hi; omega

theorem isRenditionAfterDelete_empty_of_isRendition {S : Society} {R : Rendition}
    (hR : R.IsRendition S) :
    R.IsRenditionAfterDelete S ∅ := by
  refine ⟨hR.1, hR.2.1, fun v hv => ⟨hR.2.2.1 v hv, Finset.notMem_empty v⟩,
    hR.2.2.2.1, fun c hc => ?_, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1,
    fun c hc j hj => ?_, fun j ⟨hjm, _, _⟩ => hR.2.2.2.2.2.2.2.2.1 j hjm,
    fun v ⟨hv, _⟩ => hR.2.2.2.2.2.2.2.2.2.1 v hv,
    hR.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2⟩
  · have h := hR.2.2.2.2.1 c hc
    exact ⟨h.1, h.2.1, fun v hv => ⟨h.2.2.1 v hv, Finset.notMem_empty v⟩, h.2.2.2⟩
  · obtain ⟨hjm, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 c hc j hj
    exact ⟨hjm, ⟨hjm, Finset.notMem_empty _, Finset.notMem_empty _⟩, h1, h2⟩

theorem depthAtMostOn_of_depthAtMost {S : Society} {R : Rendition} {d : ℕ}
    (hd : R.DepthAtMost S d) :
    R.DepthAtMostOn S.graph d :=
  hd

/-! ## 3. Root branch state and recursive `Fill` proof -/

/-- State carried along one root-to-node branch of the Lemma 10.2 recursion:
records all lifted `CrossWitness`es and `FanWitness`es in `(S_root, cyl_root)` accumulated on
ancestor splits, together with the disjointness-preserving lifting map `(contV, liftV, rMap, bMap)`
from the current node `(S, cyl)` back to `(S_root, cyl_root)`. -/
structure RootBranchState (S_root : Society) {t₀ : ℕ} (cyl_root : BankedCylinder S_root t₀)
    (B m : ℕ) (S : Society) {t : ℕ} (cyl : BankedCylinder S t) where
  crossCount : ℕ
  fanCount : ℕ
  contV : Set ℕ
  liftV : Set ℕ → Set ℕ
  hliftV_sub : ∀ A, liftV A ⊆ contV
  hliftV_mono : ∀ A B, A ⊆ B → liftV A ⊆ liftV B
  hliftV_disj : ∀ A B, Disjoint A B → Disjoint (liftV A) (liftV B)
  rMap : Fin (t / 2) → Fin (t₀ / 2)
  bMap : Fin (t / 2) → Fin (t₀ / 2)
  hrMap_inj : Function.Injective rMap
  hbMap_inj : Function.Injective bMap
  hlift_tx : ∀ (ht1 : 1 ≤ t) (ht01 : 1 ≤ t₀) (q : ℕ) (Q₁ Q₂ : Fin q → Path) (sel : Fin (4 * q) → Fin t),
    let allMap : Fin t → Fin t₀ := fun idx =>
      if h : idx.1 < t / 2 then ⟨(rMap ⟨idx.1, h⟩).1, by have := cyl_root.ht_even; omega⟩
      else ⟨t₀ / 2 + (bMap ⟨idx.1 - t / 2, by have := cyl.ht_even; omega⟩).1,
        by have := cyl_root.ht_even; omega⟩
    Function.Injective sel →
    (Transaction.mk (List.ofFn Q₁ ++ List.ofFn Q₂)).IsTransaction S →
    (∀ j : Fin q, Crosses S.sites (Q₁ j).first (Q₁ j).last (Q₂ j).first (Q₂ j).last) →
    IsCoterminal (List.ofFn Q₁ ++ List.ofFn Q₂)
      (List.ofFn fun i : Fin (4 * q) => cyl.allRadials (sel i))
      (cyl.outerAt ⟨t - 1, by omega⟩) →
    ∃ (Q₁' Q₂' : Fin q → Path),
      (Transaction.mk (List.ofFn Q₁' ++ List.ofFn Q₂')).IsTransaction S_root ∧
      (∀ j : Fin q, {v | v ∈ (Q₁' j).verts} ⊆ liftV {v | v ∈ (Q₁ j).verts} ∧
        {v | v ∈ (Q₂' j).verts} ⊆ liftV {v | v ∈ (Q₂ j).verts}) ∧
      (∀ j : Fin q, Crosses S_root.sites (Q₁' j).first (Q₁' j).last (Q₂' j).first (Q₂' j).last) ∧
      IsCoterminal (List.ofFn Q₁' ++ List.ofFn Q₂')
        (List.ofFn fun i : Fin (4 * q) => cyl_root.allRadials (allMap (sel i)))
        (cyl_root.outerAt ⟨t₀ - 1, by omega⟩)
  hlift_cw : ∀ (cw : CrossWitness S cyl),
    ∃ cw' : CrossWitness S_root cyl_root,
      {v | v ∈ cw'.P₁.verts} ⊆ liftV {v | v ∈ cw.P₁.verts} ∧
      {v | v ∈ cw'.P₂.verts} ⊆ liftV {v | v ∈ cw.P₂.verts} ∧
      cw'.r₁ = rMap cw.r₁ ∧ cw'.r₂ = rMap cw.r₂ ∧
      cw'.b₁ = bMap cw.b₁ ∧ cw'.b₂ = bMap cw.b₂
  hlift_fw : ∀ {x' : ℕ} (fw : FanWitness S cyl B x'),
    ∃ fw' : FanWitness S_root cyl_root B x',
      (∀ i, {v | v ∈ (fw'.rails i).verts} ⊆ liftV {v | v ∈ (fw.rails i).verts} ∧
            fw'.railRed i = rMap (fw.railRed i) ∧ fw'.railBlue i = bMap (fw.railBlue i)) ∧
      (fw'.srcSet : Set ℕ) ⊆ liftV (fw.srcSet : Set ℕ) ∧
      fw'.blueIdx = bMap fw.blueIdx ∧
      (∀ j, {v | v ∈ (fw'.tails j).verts} ⊆ liftV {v | v ∈ (fw.tails j).verts} ∧
            fw'.tailRed j = rMap (fw.tailRed j)) ∧
      (∀ idx : Fin (t / 2), fw'.onDiscarded (cyl_root.red (rMap idx)).first ↔
        fw.onDiscarded (cyl.red idx).first) ∧
      (∀ idx : Fin (t / 2), fw'.onDiscarded (cyl_root.blue (bMap idx)).first ↔
        fw.onDiscarded (cyl.blue idx).first)
  -- Accumulated crosses in `S_root`:
  crosses : Fin crossCount → CrossWitness S_root cyl_root
  hcross_disj : ∀ j₁ j₂ : Fin crossCount, j₁ ≠ j₂ →
    Disjoint {v | v ∈ (crosses j₁).P₁.verts} {v | v ∈ (crosses j₂).P₁.verts} ∧
    Disjoint {v | v ∈ (crosses j₁).P₁.verts} {v | v ∈ (crosses j₂).P₂.verts} ∧
    Disjoint {v | v ∈ (crosses j₁).P₂.verts} {v | v ∈ (crosses j₂).P₁.verts} ∧
    Disjoint {v | v ∈ (crosses j₁).P₂.verts} {v | v ∈ (crosses j₂).P₂.verts}
  hcross_off_cont : ∀ j : Fin crossCount,
    Disjoint {v | v ∈ (crosses j).P₁.verts} contV ∧
    Disjoint {v | v ∈ (crosses j).P₂.verts} contV
  -- Accumulated fans in `S_root` (bundled as sigma to avoid dependent casts):
  fans : Fin fanCount → Σ x : ℕ, FanWitness S_root cyl_root B x
  hfanXs_ge : ∀ i : Fin fanCount, m ≤ (fans i).1
  hsrc_disj : ∀ i₁ i₂ : Fin fanCount, i₁ ≠ i₂ →
    Disjoint (fans i₁).2.srcSet (fans i₂).2.srcSet
  hrail_off_later_src : ∀ i₁ i₂ : Fin fanCount, i₁.1 < i₂.1 →
    ∀ r : Fin (fans i₁).1, Disjoint {v | v ∈ ((fans i₁).2.rails r).verts} ((fans i₂).2.srcSet : Set ℕ)
  hrail_off_earlier_src : ∀ i₁ i₂ : Fin fanCount, i₁.1 < i₂.1 →
    ∀ r : Fin (fans i₂).1, Disjoint {v | v ∈ ((fans i₂).2.rails r).verts} ((fans i₁).2.srcSet : Set ℕ)
  hrail_off_later_rail : ∀ i₁ i₂ : Fin fanCount, i₁.1 < i₂.1 →
    ∀ (r₁ : Fin (fans i₁).1) (r₂ : Fin (fans i₂).1),
      Disjoint {v | v ∈ ((fans i₁).2.rails r₁).verts} {v | v ∈ ((fans i₂).2.rails r₂).verts}
  hrail_off_later_tail : ∀ i₁ i₂ : Fin fanCount, i₁.1 < i₂.1 →
    ∀ (r : Fin (fans i₁).1) (q : Fin (2 * B - 1)),
      Disjoint {v | v ∈ ((fans i₁).2.rails r).verts} {v | v ∈ ((fans i₂).2.tails q).verts}
  hcont_blue : ∀ i₁ i₂ : Fin fanCount, i₁.1 < i₂.1 →
    ¬ (fans i₁).2.onDiscarded (cyl_root.blue (fans i₂).2.blueIdx).first
  hcont_tail : ∀ i₁ i₂ : Fin fanCount, i₁.1 < i₂.1 →
    ∀ q : Fin (2 * B - 1), ¬ (fans i₁).2.onDiscarded (cyl_root.red ((fans i₂).2.tailRed q)).first
  hcont_railRed : ∀ i₁ i₂ : Fin fanCount, i₁.1 < i₂.1 →
    ∀ r : Fin (fans i₂).1, ¬ (fans i₁).2.onDiscarded (cyl_root.red ((fans i₂).2.railRed r)).first
  hcont_blue_ne_rail : ∀ i₁ i₂ : Fin fanCount, i₁.1 < i₂.1 →
    ∀ r : Fin (fans i₁).1, (fans i₂).2.blueIdx ≠ (fans i₁).2.railBlue r
  hfan_rail_off_cont : ∀ i : Fin fanCount, ∀ r : Fin (fans i).1,
    Disjoint {v | v ∈ ((fans i).2.rails r).verts} contV
  hfan_src_off_cont : ∀ i : Fin fanCount, Disjoint ((fans i).2.srcSet : Set ℕ) contV
  hfan_red_cont : ∀ i : Fin fanCount, ∀ idx : Fin (t / 2),
    ¬ (fans i).2.onDiscarded (cyl_root.red (rMap idx)).first
  hfan_blue_cont : ∀ i : Fin fanCount, ∀ idx : Fin (t / 2),
    ¬ (fans i).2.onDiscarded (cyl_root.blue (bMap idx)).first
  hfan_blue_ne_rail : ∀ i : Fin fanCount, ∀ idx : Fin (t / 2), ∀ r : Fin (fans i).1,
    bMap idx ≠ (fans i).2.railBlue r

/-- Initial root state (0 crosses, 0 fans, identity lifter). -/
@[expose] def RootBranchState.root {S_root : Society} {t₀ : ℕ} (cyl_root : BankedCylinder S_root t₀)
    (B m : ℕ) : RootBranchState S_root cyl_root B m S_root cyl_root where
  crossCount := 0
  fanCount := 0
  contV := Set.univ
  liftV := _root_.id
  hliftV_sub := fun _ _ _ => trivial
  hliftV_mono := fun _ _ h => h
  hliftV_disj := fun _ _ h => h
  rMap := _root_.id
  bMap := _root_.id
  hrMap_inj := Function.injective_id
  hbMap_inj := Function.injective_id
  hlift_tx := fun _ _ _ Q₁ Q₂ sel _ htx hcr hcot => by
    refine ⟨Q₁, Q₂, htx, fun _ => ⟨subset_rfl, subset_rfl⟩, hcr, ?_⟩
    convert hcot using 2
    funext i
    congr 1
    by_cases h : (sel i).1 < t₀ / 2
    · simp only [h, ↓reduceDIte]; exact Fin.ext rfl
    · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp only [_root_.id]; omega)
  hlift_cw := fun cw => ⟨cw, subset_rfl, subset_rfl, rfl, rfl, rfl, rfl⟩
  hlift_fw := fun fw => ⟨fw, fun _ => ⟨subset_rfl, rfl, rfl⟩, subset_rfl, rfl,
    fun _ => ⟨subset_rfl, rfl⟩, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  crosses := fun j => Fin.elim0 j
  hcross_disj := fun j => Fin.elim0 j
  hcross_off_cont := fun j => Fin.elim0 j
  fans := fun i => Fin.elim0 i
  hfanXs_ge := fun i => Fin.elim0 i
  hsrc_disj := fun i => Fin.elim0 i
  hrail_off_later_src := fun i => Fin.elim0 i
  hrail_off_earlier_src := fun i => Fin.elim0 i
  hrail_off_later_rail := fun i => Fin.elim0 i
  hrail_off_later_tail := fun i => Fin.elim0 i
  hcont_blue := fun i => Fin.elim0 i
  hcont_tail := fun i => Fin.elim0 i
  hcont_railRed := fun i => Fin.elim0 i
  hcont_blue_ne_rail := fun i => Fin.elim0 i
  hfan_rail_off_cont := fun i => Fin.elim0 i
  hfan_src_off_cont := fun i => Fin.elim0 i
  hfan_red_cont := fun i => Fin.elim0 i
  hfan_blue_cont := fun i => Fin.elim0 i
  hfan_blue_ne_rail := fun i => Fin.elim0 i

/-- Advancing `RootBranchState` across one `DiskSplitChildWitness` step (`(S, cyl) → (Sc, cylc)`),
incrementing either `crossCount` or `fanCount` by 1. -/
theorem RootBranchState.step {S_root : Society} {t₀ : ℕ}
    {cyl_root : BankedCylinder S_root t₀} {B m : ℕ}
    {S Sc : Society} {t x : ℕ} {cyl : BankedCylinder S t} {cylc : BankedCylinder Sc x}
    (ht2 : 2 ≤ t) (hx1 : 1 ≤ x) (hx_ge : m ≤ x)
    (st : RootBranchState S_root cyl_root B m S cyl)
    {rStep bStep : Fin (x / 2) → Fin (t / 2)}
    (hr_inj : Function.Injective rStep) (hb_inj : Function.Injective bStep)
    (hw : DiskSplitChildWitness (B := B) ht2 hx1 cyl cylc rStep bStep) :
    ∃ st' : RootBranchState S_root cyl_root B m Sc cylc,
      st'.crossCount + st'.fanCount = st.crossCount + st.fanCount + 1 := by
  obtain ⟨contStep, liftStep, hsub_s, hmono_s, hdisj_s, htx_s, hcw_s, hfw_s, hwit⟩ := hw
  let contV' : Set ℕ := st.liftV contStep
  let liftV' : Set ℕ → Set ℕ := fun A => st.liftV (liftStep A)
  let rMap' : Fin (x / 2) → Fin (t₀ / 2) := st.rMap ∘ rStep
  let bMap' : Fin (x / 2) → Fin (t₀ / 2) := st.bMap ∘ bStep
  have hcont_sub : contV' ⊆ st.contV := st.hliftV_sub contStep
  have hliftV'_sub : ∀ A, liftV' A ⊆ contV' := fun A => st.hliftV_mono _ _ (hsub_s A)
  have hliftV'_mono : ∀ A B, A ⊆ B → liftV' A ⊆ liftV' B := fun A B h =>
    st.hliftV_mono _ _ (hmono_s A B h)
  have hliftV'_disj : ∀ A B, Disjoint A B → Disjoint (liftV' A) (liftV' B) := fun A B h =>
    st.hliftV_disj _ _ (hdisj_s A B h)
  have hallMap_comp : ∀ (idx : Fin x),
      (if h : idx.1 < x / 2 then (⟨(rMap' ⟨idx.1, h⟩).1, by have := cyl_root.ht_even; omega⟩ : Fin t₀)
       else ⟨t₀ / 2 + (bMap' ⟨idx.1 - x / 2, by have := cylc.ht_even; omega⟩).1,
         by have := cyl_root.ht_even; omega⟩) =
      (let idxP : Fin t := if h : idx.1 < x / 2 then ⟨(rStep ⟨idx.1, h⟩).1, by have := cyl.ht_even; omega⟩
         else ⟨t / 2 + (bStep ⟨idx.1 - x / 2, by have := cylc.ht_even; omega⟩).1,
           by have := cyl.ht_even; omega⟩
       if h : idxP.1 < t / 2 then ⟨(st.rMap ⟨idxP.1, h⟩).1, by have := cyl_root.ht_even; omega⟩
       else ⟨t₀ / 2 + (st.bMap ⟨idxP.1 - t / 2, by have := cyl.ht_even; omega⟩).1,
         by have := cyl_root.ht_even; omega⟩) := by
    intro idx
    by_cases h : idx.1 < x / 2
    · simp only [h, ↓reduceDIte, rMap', Function.comp_apply]
      have h1 : (rStep ⟨idx.1, h⟩).1 < t / 2 := (rStep ⟨idx.1, h⟩).2
      simp only [h1, ↓reduceDIte]
    · simp only [h, ↓reduceDIte, bMap', Function.comp_apply]
      have h1 : ¬ t / 2 + (bStep ⟨idx.1 - x / 2, by have := cylc.ht_even; omega⟩).1 < t / 2 := by omega
      simp only [h1, ↓reduceDIte]
      congr 1; congr 1
      have hsub_eq : (⟨t / 2 + (bStep ⟨idx.1 - x / 2, by have := cylc.ht_even; omega⟩).1 - t / 2,
          by have := cyl.ht_even; omega⟩ : Fin (t / 2)) =
          bStep ⟨idx.1 - x / 2, by have := cylc.ht_even; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hsub_eq]
  have htx' : ∀ (hx1' : 1 ≤ x) (ht01 : 1 ≤ t₀) (q : ℕ) (Q₁ Q₂ : Fin q → Path) (sel : Fin (4 * q) → Fin x),
      let allMap : Fin x → Fin t₀ := fun idx =>
        if h : idx.1 < x / 2 then ⟨(rMap' ⟨idx.1, h⟩).1, by have := cyl_root.ht_even; omega⟩
        else ⟨t₀ / 2 + (bMap' ⟨idx.1 - x / 2, by have := cylc.ht_even; omega⟩).1,
          by have := cyl_root.ht_even; omega⟩
      Function.Injective sel →
      (Transaction.mk (List.ofFn Q₁ ++ List.ofFn Q₂)).IsTransaction Sc →
      (∀ j : Fin q, Crosses Sc.sites (Q₁ j).first (Q₁ j).last (Q₂ j).first (Q₂ j).last) →
      IsCoterminal (List.ofFn Q₁ ++ List.ofFn Q₂)
        (List.ofFn fun i : Fin (4 * q) => cylc.allRadials (sel i))
        (cylc.outerAt ⟨x - 1, by omega⟩) →
      ∃ (Q₁' Q₂' : Fin q → Path),
        (Transaction.mk (List.ofFn Q₁' ++ List.ofFn Q₂')).IsTransaction S_root ∧
        (∀ j : Fin q, {v | v ∈ (Q₁' j).verts} ⊆ liftV' {v | v ∈ (Q₁ j).verts} ∧
          {v | v ∈ (Q₂' j).verts} ⊆ liftV' {v | v ∈ (Q₂ j).verts}) ∧
        (∀ j : Fin q, Crosses S_root.sites (Q₁' j).first (Q₁' j).last (Q₂' j).first (Q₂' j).last) ∧
        IsCoterminal (List.ofFn Q₁' ++ List.ofFn Q₂')
          (List.ofFn fun i : Fin (4 * q) => cyl_root.allRadials (allMap (sel i)))
          (cyl_root.outerAt ⟨t₀ - 1, by omega⟩) := by
    intro _ ht01 q Q₁ Q₂ sel allMap hsel_inj htx hcr hcot
    obtain ⟨Q₁p, Q₂p, htxp, hvp, hcrp, hcotp⟩ := htx_s q Q₁ Q₂ sel hsel_inj htx hcr hcot
    have hO_sub := cyl.hN.fullTrace_outer_anti cyl.arcChoice
      (show (⟨t - 2, by omega⟩ : Fin t) ≤ ⟨t - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    have hcotp' := isCoterminal_of_subset hcotp hO_sub
    let stepAllMap : Fin x → Fin t := fun idx =>
      if h : idx.1 < x / 2 then ⟨(rStep ⟨idx.1, h⟩).1, by have := cyl.ht_even; omega⟩
      else ⟨t / 2 + (bStep ⟨idx.1 - x / 2, by have := cylc.ht_even; omega⟩).1,
        by have := cyl.ht_even; omega⟩
    have hstepAll_inj : Function.Injective stepAllMap := by
      intro a b heq
      dsimp only [stepAllMap] at heq
      by_cases ha : a.1 < x / 2 <;> by_cases hb : b.1 < x / 2
      · simp only [ha, hb, ↓reduceDIte] at heq
        have hv : (rStep ⟨a.1, ha⟩).1 = (rStep ⟨b.1, hb⟩).1 := congrArg (Fin.val (n := t)) heq
        have h1 : (⟨a.1, ha⟩ : Fin (x / 2)) = ⟨b.1, hb⟩ := hr_inj (Fin.ext hv)
        exact Fin.ext (congrArg (Fin.val (n := x / 2)) h1)
      · simp only [ha, hb, ↓reduceDIte] at heq
        have hv := congrArg (Fin.val (n := t)) heq; dsimp only at hv
        have := (rStep ⟨a.1, ha⟩).2; omega
      · simp only [ha, hb, ↓reduceDIte] at heq
        have hv := congrArg (Fin.val (n := t)) heq; dsimp only at hv
        have := (rStep ⟨b.1, hb⟩).2; omega
      · simp only [ha, hb, ↓reduceDIte] at heq
        have hv := congrArg (Fin.val (n := t)) heq; dsimp only at hv
        have h1 : bStep ⟨a.1 - x / 2, by have := cylc.ht_even; omega⟩ =
            bStep ⟨b.1 - x / 2, by have := cylc.ht_even; omega⟩ := Fin.ext (by omega)
        have h2 := congrArg (Fin.val (n := x / 2)) (hb_inj h1); dsimp only at h2
        exact Fin.ext (by omega)
    obtain ⟨Q₁r, Q₂r, htxr, hvr, hcrr, hcotr⟩ :=
      st.hlift_tx (by omega) ht01 q Q₁p Q₂p (stepAllMap ∘ sel)
        (hstepAll_inj.comp hsel_inj) htxp hcrp hcotp'
    refine ⟨Q₁r, Q₂r, htxr, fun j => ⟨(hvr j).1.trans (st.hliftV_mono _ _ (hvp j).1),
      (hvr j).2.trans (st.hliftV_mono _ _ (hvp j).2)⟩, hcrr, ?_⟩
    convert hcotr using 2
    funext i
    simp only [Function.comp_apply]
    congr 1
    exact hallMap_comp (sel i)
  have hcw' : ∀ (cw : CrossWitness Sc cylc),
      ∃ cw' : CrossWitness S_root cyl_root,
        {v | v ∈ cw'.P₁.verts} ⊆ liftV' {v | v ∈ cw.P₁.verts} ∧
        {v | v ∈ cw'.P₂.verts} ⊆ liftV' {v | v ∈ cw.P₂.verts} ∧
        cw'.r₁ = rMap' cw.r₁ ∧ cw'.r₂ = rMap' cw.r₂ ∧
        cw'.b₁ = bMap' cw.b₁ ∧ cw'.b₂ = bMap' cw.b₂ := by
    intro cw
    obtain ⟨cwp, h1, h2, hr1, hr2, hb1, hb2⟩ := hcw_s cw
    obtain ⟨cwr, h1r, h2r, hr1r, hr2r, hb1r, hb2r⟩ := st.hlift_cw cwp
    exact ⟨cwr, h1r.trans (st.hliftV_mono _ _ h1), h2r.trans (st.hliftV_mono _ _ h2),
      hr1r.trans (congrArg st.rMap hr1), hr2r.trans (congrArg st.rMap hr2),
      hb1r.trans (congrArg st.bMap hb1), hb2r.trans (congrArg st.bMap hb2)⟩
  have hfw' : ∀ {x' : ℕ} (fw : FanWitness Sc cylc B x'),
      ∃ fw' : FanWitness S_root cyl_root B x',
        (∀ i, {v | v ∈ (fw'.rails i).verts} ⊆ liftV' {v | v ∈ (fw.rails i).verts} ∧
              fw'.railRed i = rMap' (fw.railRed i) ∧ fw'.railBlue i = bMap' (fw.railBlue i)) ∧
        (fw'.srcSet : Set ℕ) ⊆ liftV' (fw.srcSet : Set ℕ) ∧
        fw'.blueIdx = bMap' fw.blueIdx ∧
        (∀ j, {v | v ∈ (fw'.tails j).verts} ⊆ liftV' {v | v ∈ (fw.tails j).verts} ∧
              fw'.tailRed j = rMap' (fw.tailRed j)) ∧
        (∀ idx : Fin (x / 2), fw'.onDiscarded (cyl_root.red (rMap' idx)).first ↔
          fw.onDiscarded (cylc.red idx).first) ∧
        (∀ idx : Fin (x / 2), fw'.onDiscarded (cyl_root.blue (bMap' idx)).first ↔
          fw.onDiscarded (cylc.blue idx).first) := by
    intro x' fw
    obtain ⟨fwp, hrp, hsp, hbp, htp, hrdp, hbdp⟩ := hfw_s fw
    obtain ⟨fwr, hrr, hsr, hbr, htr, hrdr, hbdr⟩ := st.hlift_fw fwp
    refine ⟨fwr, fun i => ⟨(hrr i).1.trans (st.hliftV_mono _ _ (hrp i).1),
        (hrr i).2.1.trans (congrArg st.rMap (hrp i).2.1),
        (hrr i).2.2.trans (congrArg st.bMap (hrp i).2.2)⟩,
      hsr.trans (st.hliftV_mono _ _ hsp),
      hbr.trans (congrArg st.bMap hbp),
      fun j => ⟨(htr j).1.trans (st.hliftV_mono _ _ (htp j).1),
        (htr j).2.trans (congrArg st.rMap (htp j).2)⟩,
      fun idx => (hrdr (rStep idx)).trans (hrdp idx),
      fun idx => (hbdr (bStep idx)).trans (hbdp idx)⟩
  rcases hwit with ⟨cw_s, hcw1_d, hcw2_d⟩ | ⟨fw_s, hfr_d, hfs_d, hfr_c, hfb_c, hfb_ne, _⟩
  · -- Branch A: new opposite cross witness!
    obtain ⟨cw_new, h1sub, h2sub, _, _, _, _⟩ := st.hlift_cw cw_s
    let crosses' : Fin (st.crossCount + 1) → CrossWitness S_root cyl_root := fun j =>
      if h : j.1 < st.crossCount then st.crosses ⟨j.1, h⟩ else cw_new
    refine ⟨{
      crossCount := st.crossCount + 1
      fanCount := st.fanCount
      contV := contV'
      liftV := liftV'
      hliftV_sub := hliftV'_sub
      hliftV_mono := hliftV'_mono
      hliftV_disj := hliftV'_disj
      rMap := rMap'
      bMap := bMap'
      hrMap_inj := st.hrMap_inj.comp hr_inj
      hbMap_inj := st.hbMap_inj.comp hb_inj
      hlift_tx := htx'
      hlift_cw := hcw'
      hlift_fw := hfw'
      crosses := crosses'
      hcross_disj := fun j₁ j₂ hne => by
        dsimp only [crosses']
        by_cases h1 : j₁.1 < st.crossCount <;> by_cases h2 : j₂.1 < st.crossCount
        · simp only [h1, h2, ↓reduceDIte]
          exact st.hcross_disj ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩
            (fun h => hne (Fin.ext (congrArg (Fin.val (n := st.crossCount)) h)))
        · simp only [h1, h2, ↓reduceDIte]
          have hd := st.hcross_off_cont ⟨j₁.1, h1⟩
          exact ⟨Disjoint.mono_right (h1sub.trans (st.hliftV_sub _)) hd.1,
                 Disjoint.mono_right (h2sub.trans (st.hliftV_sub _)) hd.1,
                 Disjoint.mono_right (h1sub.trans (st.hliftV_sub _)) hd.2,
                 Disjoint.mono_right (h2sub.trans (st.hliftV_sub _)) hd.2⟩
        · simp only [h1, h2, ↓reduceDIte]
          have hd := st.hcross_off_cont ⟨j₂.1, h2⟩
          exact ⟨(Disjoint.mono_right (h1sub.trans (st.hliftV_sub _)) hd.1).symm,
                 (Disjoint.mono_right (h1sub.trans (st.hliftV_sub _)) hd.2).symm,
                 (Disjoint.mono_right (h2sub.trans (st.hliftV_sub _)) hd.1).symm,
                 (Disjoint.mono_right (h2sub.trans (st.hliftV_sub _)) hd.2).symm⟩
        · exact (hne (Fin.ext (by omega))).elim
      hcross_off_cont := fun j => by
        dsimp only [crosses']
        by_cases h : j.1 < st.crossCount
        · simp only [h, ↓reduceDIte]
          exact ⟨Disjoint.mono_right hcont_sub (st.hcross_off_cont ⟨j.1, h⟩).1,
                 Disjoint.mono_right hcont_sub (st.hcross_off_cont ⟨j.1, h⟩).2⟩
        · simp only [h, ↓reduceDIte]
          exact ⟨Disjoint.mono_left h1sub (st.hliftV_disj _ _ hcw1_d),
                 Disjoint.mono_left h2sub (st.hliftV_disj _ _ hcw2_d)⟩
      fans := st.fans
      hfanXs_ge := st.hfanXs_ge
      hsrc_disj := st.hsrc_disj
      hrail_off_later_src := st.hrail_off_later_src
      hrail_off_earlier_src := st.hrail_off_earlier_src
      hrail_off_later_rail := st.hrail_off_later_rail
      hrail_off_later_tail := st.hrail_off_later_tail
      hcont_blue := st.hcont_blue
      hcont_tail := st.hcont_tail
      hcont_railRed := st.hcont_railRed
      hcont_blue_ne_rail := st.hcont_blue_ne_rail
      hfan_rail_off_cont := fun i r => Disjoint.mono_right hcont_sub (st.hfan_rail_off_cont i r)
      hfan_src_off_cont := fun i => Disjoint.mono_right hcont_sub (st.hfan_src_off_cont i)
      hfan_red_cont := fun i idx => st.hfan_red_cont i (rStep idx)
      hfan_blue_cont := fun i idx => st.hfan_blue_cont i (bStep idx)
      hfan_blue_ne_rail := fun i idx r => st.hfan_blue_ne_rail i (bStep idx) r
    }, by dsimp only; omega⟩
  · -- Branch B: new fan witness (non-dependent sigma `fans'` — zero casts!)
    obtain ⟨fw_new, hfr_sub, hfs_sub, hfb_eq, hft_sub, hfd_r, hfd_b⟩ := st.hlift_fw fw_s
    let fans' : Fin (st.fanCount + 1) → Σ n : ℕ, FanWitness S_root cyl_root B n := fun i =>
      if h : i.1 < st.fanCount then st.fans ⟨i.1, h⟩ else ⟨x, fw_new⟩
    have hfan_lt : ∀ (i : Fin (st.fanCount + 1)) (h : i.1 < st.fanCount),
        fans' i = st.fans ⟨i.1, h⟩ := fun i h => by simp only [fans', h, ↓reduceDIte]
    have hfan_ge : ∀ (i : Fin (st.fanCount + 1)) (h : ¬ i.1 < st.fanCount),
        fans' i = ⟨x, fw_new⟩ := fun i h => by simp only [fans', h, ↓reduceDIte]
    have hsrc_new_in : (fw_new.srcSet : Set ℕ) ⊆ st.contV := hfs_sub.trans (st.hliftV_sub _)
    have hrail_new_in : ∀ r : Fin x, {v | v ∈ (fw_new.rails r).verts} ⊆ st.contV := fun r =>
      (hfr_sub r).1.trans (st.hliftV_sub _)
    have htail_new_in : ∀ q : Fin (2 * B - 1), {v | v ∈ (fw_new.tails q).verts} ⊆ st.contV := fun q =>
      (hft_sub q).1.trans (st.hliftV_sub _)
    refine ⟨{
      crossCount := st.crossCount
      fanCount := st.fanCount + 1
      contV := contV'
      liftV := liftV'
      hliftV_sub := hliftV'_sub
      hliftV_mono := hliftV'_mono
      hliftV_disj := hliftV'_disj
      rMap := rMap'
      bMap := bMap'
      hrMap_inj := st.hrMap_inj.comp hr_inj
      hbMap_inj := st.hbMap_inj.comp hb_inj
      hlift_tx := htx'
      hlift_cw := hcw'
      hlift_fw := hfw'
      crosses := st.crosses
      hcross_disj := st.hcross_disj
      hcross_off_cont := fun j =>
        ⟨Disjoint.mono_right hcont_sub (st.hcross_off_cont j).1,
         Disjoint.mono_right hcont_sub (st.hcross_off_cont j).2⟩
      fans := fans'
      hfanXs_ge := fun i => by
        by_cases h : i.1 < st.fanCount
        · rw [hfan_lt i h]; exact st.hfanXs_ge ⟨i.1, h⟩
        · rw [hfan_ge i h]; exact hx_ge
      hsrc_disj := fun i₁ i₂ hne => by
        by_cases h1 : i₁.1 < st.fanCount <;> by_cases h2 : i₂.1 < st.fanCount
        · rw [hfan_lt i₁ h1, hfan_lt i₂ h2]
          exact st.hsrc_disj ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩
            (fun h => hne (Fin.ext (congrArg (Fin.val (n := st.fanCount)) h)))
        · rw [hfan_lt i₁ h1, hfan_ge i₂ h2]
          exact Finset.disjoint_coe.mp (Disjoint.mono_right hsrc_new_in (st.hfan_src_off_cont ⟨i₁.1, h1⟩))
        · rw [hfan_ge i₁ h1, hfan_lt i₂ h2]
          exact (Finset.disjoint_coe.mp (Disjoint.mono_right hsrc_new_in (st.hfan_src_off_cont ⟨i₂.1, h2⟩))).symm
        · exact (hne (Fin.ext (by omega))).elim
      hrail_off_later_src := fun i₁ i₂ hlt => by
        have h1 : i₁.1 < st.fanCount := by omega
        by_cases h2 : i₂.1 < st.fanCount
        · rw [hfan_lt i₁ h1, hfan_lt i₂ h2]
          exact fun r => st.hrail_off_later_src ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ hlt r
        · rw [hfan_lt i₁ h1, hfan_ge i₂ h2]
          exact fun r => Disjoint.mono_right hsrc_new_in (st.hfan_rail_off_cont ⟨i₁.1, h1⟩ r)
      hrail_off_earlier_src := fun i₁ i₂ hlt => by
        have h1 : i₁.1 < st.fanCount := by omega
        by_cases h2 : i₂.1 < st.fanCount
        · rw [hfan_lt i₁ h1, hfan_lt i₂ h2]
          exact fun r => st.hrail_off_earlier_src ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ hlt r
        · rw [hfan_lt i₁ h1, hfan_ge i₂ h2]
          exact fun r => (Disjoint.mono_right (hrail_new_in r) (st.hfan_src_off_cont ⟨i₁.1, h1⟩)).symm
      hrail_off_later_rail := fun i₁ i₂ hlt => by
        have h1 : i₁.1 < st.fanCount := by omega
        by_cases h2 : i₂.1 < st.fanCount
        · rw [hfan_lt i₁ h1, hfan_lt i₂ h2]
          exact fun r₁ r₂ => st.hrail_off_later_rail ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ hlt r₁ r₂
        · rw [hfan_lt i₁ h1, hfan_ge i₂ h2]
          exact fun r₁ r₂ => Disjoint.mono_right (hrail_new_in r₂) (st.hfan_rail_off_cont ⟨i₁.1, h1⟩ r₁)
      hrail_off_later_tail := fun i₁ i₂ hlt => by
        have h1 : i₁.1 < st.fanCount := by omega
        by_cases h2 : i₂.1 < st.fanCount
        · rw [hfan_lt i₁ h1, hfan_lt i₂ h2]
          exact fun r q => st.hrail_off_later_tail ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ hlt r q
        · rw [hfan_lt i₁ h1, hfan_ge i₂ h2]
          exact fun r q => Disjoint.mono_right (htail_new_in q) (st.hfan_rail_off_cont ⟨i₁.1, h1⟩ r)
      hcont_blue := fun i₁ i₂ hlt => by
        have h1 : i₁.1 < st.fanCount := by omega
        by_cases h2 : i₂.1 < st.fanCount
        · rw [hfan_lt i₁ h1, hfan_lt i₂ h2]
          exact st.hcont_blue ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ hlt
        · rw [hfan_lt i₁ h1, hfan_ge i₂ h2]
          dsimp only; rw [hfb_eq]; exact st.hfan_blue_cont ⟨i₁.1, h1⟩ fw_s.blueIdx
      hcont_tail := fun i₁ i₂ hlt q => by
        have h1 : i₁.1 < st.fanCount := by omega
        by_cases h2 : i₂.1 < st.fanCount
        · rw [hfan_lt i₁ h1, hfan_lt i₂ h2]
          exact st.hcont_tail ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ hlt q
        · rw [hfan_lt i₁ h1, hfan_ge i₂ h2]
          dsimp only; rw [(hft_sub q).2]; exact st.hfan_red_cont ⟨i₁.1, h1⟩ (fw_s.tailRed q)
      hcont_railRed := fun i₁ i₂ hlt => by
        have h1 : i₁.1 < st.fanCount := by omega
        by_cases h2 : i₂.1 < st.fanCount
        · rw [hfan_lt i₁ h1, hfan_lt i₂ h2]
          exact fun r => st.hcont_railRed ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ hlt r
        · rw [hfan_lt i₁ h1, hfan_ge i₂ h2]
          exact fun r => by dsimp only; rw [(hfr_sub r).2.1]; exact st.hfan_red_cont ⟨i₁.1, h1⟩ (fw_s.railRed r)
      hcont_blue_ne_rail := fun i₁ i₂ hlt => by
        have h1 : i₁.1 < st.fanCount := by omega
        by_cases h2 : i₂.1 < st.fanCount
        · rw [hfan_lt i₁ h1, hfan_lt i₂ h2]
          exact fun r => st.hcont_blue_ne_rail ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ hlt r
        · rw [hfan_lt i₁ h1, hfan_ge i₂ h2]
          exact fun r => by dsimp only; rw [hfb_eq]; exact st.hfan_blue_ne_rail ⟨i₁.1, h1⟩ fw_s.blueIdx r
      hfan_rail_off_cont := fun i => by
        by_cases h : i.1 < st.fanCount
        · rw [hfan_lt i h]
          exact fun r => Disjoint.mono_right hcont_sub (st.hfan_rail_off_cont ⟨i.1, h⟩ r)
        · rw [hfan_ge i h]
          exact fun r => Disjoint.mono_left (hfr_sub r).1 (st.hliftV_disj _ _ (hfr_d r))
      hfan_src_off_cont := fun i => by
        by_cases h : i.1 < st.fanCount
        · rw [hfan_lt i h]
          exact Disjoint.mono_right hcont_sub (st.hfan_src_off_cont ⟨i.1, h⟩)
        · rw [hfan_ge i h]
          exact Disjoint.mono_left hfs_sub (st.hliftV_disj _ _ hfs_d)
      hfan_red_cont := fun i idx => by
        by_cases h : i.1 < st.fanCount
        · rw [hfan_lt i h]; exact st.hfan_red_cont ⟨i.1, h⟩ (rStep idx)
        · rw [hfan_ge i h]; exact mt (hfd_r (rStep idx)).mp (hfr_c idx)
      hfan_blue_cont := fun i idx => by
        by_cases h : i.1 < st.fanCount
        · rw [hfan_lt i h]; exact st.hfan_blue_cont ⟨i.1, h⟩ (bStep idx)
        · rw [hfan_ge i h]; exact mt (hfd_b (bStep idx)).mp (hfb_c idx)
      hfan_blue_ne_rail := fun i idx => by
        by_cases h : i.1 < st.fanCount
        · rw [hfan_lt i h]; exact fun r => st.hfan_blue_ne_rail ⟨i.1, h⟩ (bStep idx) r
        · rw [hfan_ge i h]
          exact fun r => by
            dsimp only; rw [(hfr_sub r).2.2]
            exact fun heq => hfb_ne idx r (st.hbMap_inj heq)
    }, by dsimp only; omega⟩

/-- Fan count bound: `st.fanCount < 2 * B - 1` whenever the root excludes `B` crossing pairs. -/
theorem RootBranchState.fanCount_lt {S_root : Society} (hS_root : S_root.IsValid)
    {t₀ B m : ℕ} (ht02 : 2 ≤ t₀) (hB : 2 ≤ B)
    (hm_ge : 2 * ((2 * B - 1) ^ 2 + B) ≤ m)
    {cyl_root : BankedCylinder S_root t₀}
    (hno_cross : ¬ HasDisjointCrossingPairs S_root cyl_root.allRadials
      (cyl_root.outerAt ⟨t₀ - 1, by omega⟩) B)
    {S : Society} {t : ℕ} {cyl : BankedCylinder S t}
    (st : RootBranchState S_root cyl_root B m S cyl) :
    st.fanCount < 2 * B - 1 := by
  by_contra hge
  have hle : 2 * B - 1 ≤ st.fanCount := by omega
  let emb : Fin (2 * B - 1) → Fin st.fanCount := fun i => ⟨i.1, by omega⟩
  exact hno_cross (fans_to_hasDisjointCrossingPairs hS_root ht02 hB cyl_root
    (fun i => (st.fans (emb i)).1)
    (fun i => le_trans hm_ge (st.hfanXs_ge (emb i)))
    (fun i => (st.fans (emb i)).2)
    (fun i₁ i₂ hne => st.hsrc_disj (emb i₁) (emb i₂)
      (fun h => hne (Fin.ext (congrArg (Fin.val (n := st.fanCount)) h))))
    (fun i₁ i₂ hlt r => st.hrail_off_later_src (emb i₁) (emb i₂) hlt r)
    (fun i₁ i₂ hlt r => st.hrail_off_earlier_src (emb i₁) (emb i₂) hlt r)
    (fun i₁ i₂ hlt r₁ r₂ => st.hrail_off_later_rail (emb i₁) (emb i₂) hlt r₁ r₂)
    (fun i₁ i₂ hlt r q => st.hrail_off_later_tail (emb i₁) (emb i₂) hlt r q)
    (fun i₁ i₂ hlt => st.hcont_blue (emb i₁) (emb i₂) hlt)
    (fun i₁ i₂ hlt q => st.hcont_tail (emb i₁) (emb i₂) hlt q)
    (fun i₁ i₂ hlt r => st.hcont_railRed (emb i₁) (emb i₂) hlt r)
    (fun i₁ i₂ hlt r => st.hcont_blue_ne_rail (emb i₁) (emb i₂) hlt r))

/-- Extract a single `CrossWitness S cyl` from a crooked `u`-transaction returned by Lemma 10.4,
using `crooked_perm_has_cross` and `lemma_10_3_part3`. -/
theorem crossWitness_of_lemma104_hit {S : Society} (hS : S.IsValid) {t u off : ℕ}
    (hu : 2 ≤ u) (ht2 : 2 ≤ t) (hoff : off + u ≤ t / 2) (h6u : 6 * u + 12 < t - 2)
    (cyl : BankedCylinder S t)
    {Q : Transaction} {π : Equiv.Perm (Fin u)}
    (hQ : Q.IsTransaction S) (hlen : Q.paths.length = u)
    (hcr : π ⟨0, by omega⟩ ≠ ⟨u - 1, by omega⟩)
    (hmap : (Q.paths.map fun P => (P.first, P.last)) =
      bijectionPairs
        (fun i : Fin u => (cyl.red ⟨off + i.1, by omega⟩).first)
        (fun j : Fin u => (cyl.blue ⟨off + j.1, by omega⟩).first) π)
    (hcot : IsCoterminal Q.paths
      (List.ofFn (fun i : Fin u => cyl.red ⟨off + i.1, by omega⟩) ++
       List.ofFn (fun j : Fin u => cyl.blue ⟨off + j.1, by omega⟩))
      (cyl.outerAt ⟨6 * u + 12, by omega⟩)) :
    Nonempty (CrossWitness S cyl) := by
  let a : Fin u → ℕ := fun i => (cyl.red ⟨off + i.1, by omega⟩).first
  let b : Fin u → ℕ := fun j => (cyl.blue ⟨off + j.1, by omega⟩).first
  have hord : CyclicSublist (List.ofFn a ++ List.ofFn b) S.sites := by
    have hsub_r : (List.ofFn a).Sublist (List.ofFn fun i : Fin (t / 2) => (cyl.red i).first) := by
      have h1 : List.ofFn a = ((List.ofFn fun i : Fin (t / 2) => (cyl.red i).first).drop off).take u := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        simp [a, List.getElem_take, List.getElem_drop]
      rw [h1]
      exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have hsub_b : (List.ofFn b).Sublist (List.ofFn fun j : Fin (t / 2) => (cyl.blue j).first) := by
      have h1 : List.ofFn b = ((List.ofFn fun j : Fin (t / 2) => (cyl.blue j).first).drop off).take u := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2
        simp [b, List.getElem_take, List.getElem_drop]
      rw [h1]
      exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
    obtain ⟨r, hr⟩ := cyl.horder
    exact ⟨r, (hsub_r.append hsub_b).trans hr⟩
  obtain ⟨i₁, i₂, hi_ne, hcross⟩ := crooked_perm_has_cross hu hS.2.1 a b hord π hcr
  let P₁ : Path := Q.paths[i₁.1]'(by omega)
  let P₂ : Path := Q.paths[i₂.1]'(by omega)
  let r₁ : Fin (t / 2) := ⟨off + i₁.1, by omega⟩
  let r₂ : Fin (t / 2) := ⟨off + i₂.1, by omega⟩
  let b₁ : Fin (t / 2) := ⟨off + (π i₁).1, by omega⟩
  let b₂ : Fin (t / 2) := ⟨off + (π i₂).1, by omega⟩
  have hends_at : ∀ i : Fin u,
      (Q.paths[i.1]'(by omega)).first = a i ∧ (Q.paths[i.1]'(by omega)).last = b (π i) := by
    intro i
    have hget := congrArg (fun l => l[i.1]?) hmap
    rw [List.getElem?_eq_getElem (by simp [hlen]), List.getElem_map,
        List.getElem?_eq_getElem (by simp [bijectionPairs])] at hget
    have hpair := Option.some.inj hget
    simp only [bijectionPairs, List.getElem_ofFn] at hpair
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  have hP₁_ends := hends_at i₁
  have hP₂_ends := hends_at i₂
  let Ps_crop : Fin (2 * u) → Path := fun idx =>
    if h : idx.1 < u then cyl.red ⟨off + idx.1, by omega⟩
    else cyl.blue ⟨off + (idx.1 - u), by omega⟩
  have hPs_list : List.ofFn Ps_crop =
      List.ofFn (fun i : Fin u => cyl.red ⟨off + i.1, by omega⟩) ++
      List.ofFn (fun j : Fin u => cyl.blue ⟨off + j.1, by omega⟩) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    simp only [Ps_crop, List.getElem_ofFn]
    by_cases h : i < u
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; exact h), List.getElem_ofFn]
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]; simp
  have hH_sub : (unionPaths Q.paths).IsSubgraphOf S.graph := by
    refine ⟨fun v ⟨P, hPm, hvP⟩ => (hQ.1 P hPm).1.2.2.2.1 v hvP,
      fun e ⟨P, hPm, heP⟩ => ?_⟩
    obtain ⟨pos, hpos, rfl⟩ := List.mem_iff_getElem.mp heP
    have hPp := (hQ.1 P hPm).1
    have hJ := hPp.2.2.2.2 ⟨pos, hpos⟩
    have hEL := hPp.2.2.1
    rw [List.getD_eq_getElem _ _ (by omega : pos < P.verts.length),
        List.getD_eq_getElem _ _ (by omega : pos + 1 < P.verts.length)] at hJ
    refine ⟨hJ.1, ?_, ?_⟩
    · rcases hJ.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ⟨P, hPm, h1 ▸ List.getElem_mem _⟩
    · rcases hJ.2.2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact ⟨P, hPm, h2 ▸ List.getElem_mem _⟩
  have hH_agree : (unionPaths Q.paths).AgreesOn (unionPaths (List.ofFn Ps_crop))
      (cyl.outerAt ⟨6 * u + 12, by omega⟩) := hPs_list.symm ▸ hcot
  have hPs_orth : ∀ c : Fin (2 * u), cyl.T.IsOrthogonal cyl.arcChoice cyl.ht_pos
      (fun k => cyl.T.fullTrace cyl.hR (cyl.hN.grounded k) (cyl.hN.avoids_center k)) cyl.C (Ps_crop c) := by
    intro c; dsimp only [Ps_crop]; split_ifs
    · exact cyl.hred_orth _
    · exact cyl.hblue_orth _
  have hPs_disj : ∀ c₁ c₂ : Fin (2 * u), c₁ ≠ c₂ →
      Disjoint {v | v ∈ (Ps_crop c₁).verts} {v | v ∈ (Ps_crop c₂).verts} := by
    intro c₁ c₂ hne; dsimp only [Ps_crop]; split_ifs with h1 h2 h2
    · exact cyl.hred_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
    · exact cyl.hred_blue_disj _ _
    · exact (cyl.hred_blue_disj _ _).symm
    · exact cyl.hblue_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)))
  have hP_in_H : ∀ (P : Path), P ∈ Q.paths →
      P.IsPathIn S.graph (unionPaths Q.paths).verts (unionPaths Q.paths).edges := fun P hPm => by
    have hPp := (hQ.1 P hPm).1
    exact ⟨hPp.1, hPp.2.1, hPp.2.2.1, fun v hv => ⟨P, hPm, hv⟩, fun e =>
      ⟨(hPp.2.2.2.2 e).1, ⟨P, hPm, List.getElem_mem e.2⟩, (hPp.2.2.2.2 e).2.2⟩⟩
  have hagree_at : ∀ i : Fin u,
      (Q.paths[i.1]'(by omega)).toSubgraph.AgreesOn
        (unionPaths [cyl.red ⟨off + i.1, by omega⟩, cyl.blue ⟨off + (π i).1, by omega⟩])
        (cyl.outerAt ⟨t - 2, by omega⟩) := by
    intro i
    have hPc1 : Ps_crop ⟨i.1, by omega⟩ = cyl.red ⟨off + i.1, by omega⟩ := by
      simp only [Ps_crop, i.2, ↓reduceDIte]
    have hPc2 : Ps_crop ⟨u + (π i).1, by omega⟩ = cyl.blue ⟨off + (π i).1, by omega⟩ := by
      have hnot : ¬ u + (π i).1 < u := by omega
      have hsub : u + (π i).1 - u = (π i).1 := by omega
      simp only [Ps_crop, hnot, ↓reduceDIte, hsub]
    have hres := cyl.T.lemma_10_3_part3 cyl.hR cyl.hCyl cyl.arcChoice cyl.ht_pos cyl.hN
      (show (⟨6 * u + 12, by omega⟩ : Fin t) < ⟨t - 2, by omega⟩ from Fin.mk_lt_mk.mpr h6u)
      Ps_crop hPs_orth hPs_disj hH_sub hH_agree
      (a := ⟨i.1, by omega⟩) (b := ⟨u + (π i).1, by omega⟩)
      (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      (Q := Q.paths[i.1]'(by omega))
      (hP_in_H _ (List.getElem_mem (by omega)))
      (by rw [hPc1]; exact (hends_at i).1)
      (by rw [hPc2]; exact (hends_at i).2)
    rw [hPc1, hPc2] at hres
    exact hres
  have hag1 := hagree_at i₁
  have hag2 := hagree_at i₂
  refine ⟨{
    P₁ := P₁
    P₂ := P₂
    r₁ := r₁
    r₂ := r₂
    b₁ := b₁
    b₂ := b₂
    hr_ne := fun h => hi_ne (Fin.ext (by have := congrArg Fin.val h; dsimp only [r₁, r₂] at this; omega))
    hb_ne := fun h => hi_ne (π.injective (Fin.ext (by have := congrArg Fin.val h; dsimp only [b₁, b₂] at this; omega)))
    hP₁ := (hQ.1 P₁ (List.getElem_mem _)).1
    hP₂ := (hQ.1 P₂ (List.getElem_mem _)).1
    hP₁_ends := hP₁_ends
    hP₂_ends := hP₂_ends
    hP₁_proper := (hQ.1 P₁ (List.getElem_mem _)).2
    hP₂_proper := (hQ.1 P₂ (List.getElem_mem _)).2
    hdisj := Set.disjoint_left.mpr fun v hv1 hv2 =>
      hQ.2.1 ⟨i₁.1, by omega⟩ ⟨i₂.1, by omega⟩
        (fun h => hi_ne (Fin.ext (congrArg (Fin.val (n := Q.paths.length)) h))) v hv1 hv2
    hcross := by rw [hP₁_ends.1, hP₁_ends.2, hP₂_ends.1, hP₂_ends.2]; exact hcross
    hcot := fun _ => by
      constructor
      · ext v
        simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro ⟨⟨P, rfl | rfl, hvP⟩, hvO⟩
          · have h1 : v ∈ P₁.toSubgraph.verts ∩ (cyl.outerAt ⟨t - 2, by omega⟩).verts := ⟨hvP, hvO⟩
            rw [hag1.1] at h1
            obtain ⟨⟨R, hRm, hvR⟩, _⟩ := h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hRm
            rcases hRm with rfl | rfl
            · exact ⟨⟨_, Or.inl rfl, hvR⟩, hvO⟩
            · exact ⟨⟨_, Or.inr (Or.inl rfl), hvR⟩, hvO⟩
          · have h1 : v ∈ P₂.toSubgraph.verts ∩ (cyl.outerAt ⟨t - 2, by omega⟩).verts := ⟨hvP, hvO⟩
            rw [hag2.1] at h1
            obtain ⟨⟨R, hRm, hvR⟩, _⟩ := h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hRm
            rcases hRm with rfl | rfl
            · exact ⟨⟨_, Or.inr (Or.inr (Or.inl rfl)), hvR⟩, hvO⟩
            · exact ⟨⟨_, Or.inr (Or.inr (Or.inr rfl)), hvR⟩, hvO⟩
        · rintro ⟨⟨R, rfl | rfl | rfl | rfl, hvR⟩, hvO⟩
          · have h1 : v ∈ (unionPaths [cyl.red r₁, cyl.blue b₁]).verts ∩
                (cyl.outerAt ⟨t - 2, by omega⟩).verts := ⟨⟨_, List.mem_cons_self .., hvR⟩, hvO⟩
            rw [← hag1.1] at h1; exact ⟨⟨P₁, Or.inl rfl, h1.1⟩, hvO⟩
          · have h1 : v ∈ (unionPaths [cyl.red r₁, cyl.blue b₁]).verts ∩
                (cyl.outerAt ⟨t - 2, by omega⟩).verts :=
              ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hvR⟩, hvO⟩
            rw [← hag1.1] at h1; exact ⟨⟨P₁, Or.inl rfl, h1.1⟩, hvO⟩
          · have h1 : v ∈ (unionPaths [cyl.red r₂, cyl.blue b₂]).verts ∩
                (cyl.outerAt ⟨t - 2, by omega⟩).verts := ⟨⟨_, List.mem_cons_self .., hvR⟩, hvO⟩
            rw [← hag2.1] at h1; exact ⟨⟨P₂, Or.inr rfl, h1.1⟩, hvO⟩
          · have h1 : v ∈ (unionPaths [cyl.red r₂, cyl.blue b₂]).verts ∩
                (cyl.outerAt ⟨t - 2, by omega⟩).verts :=
              ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hvR⟩, hvO⟩
            rw [← hag2.1] at h1; exact ⟨⟨P₂, Or.inr rfl, h1.1⟩, hvO⟩
      · ext e
        simp only [Set.mem_inter_iff, unionPaths, Set.mem_ofPred_eq, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro ⟨⟨P, rfl | rfl, heP⟩, heO⟩
          · have h1 : e ∈ P₁.toSubgraph.edges ∩ (cyl.outerAt ⟨t - 2, by omega⟩).edges := ⟨heP, heO⟩
            rw [hag1.2] at h1
            obtain ⟨⟨R, hRm, heR⟩, _⟩ := h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hRm
            rcases hRm with rfl | rfl
            · exact ⟨⟨_, Or.inl rfl, heR⟩, heO⟩
            · exact ⟨⟨_, Or.inr (Or.inl rfl), heR⟩, heO⟩
          · have h1 : e ∈ P₂.toSubgraph.edges ∩ (cyl.outerAt ⟨t - 2, by omega⟩).edges := ⟨heP, heO⟩
            rw [hag2.2] at h1
            obtain ⟨⟨R, hRm, heR⟩, _⟩ := h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hRm
            rcases hRm with rfl | rfl
            · exact ⟨⟨_, Or.inr (Or.inr (Or.inl rfl)), heR⟩, heO⟩
            · exact ⟨⟨_, Or.inr (Or.inr (Or.inr rfl)), heR⟩, heO⟩
        · rintro ⟨⟨R, rfl | rfl | rfl | rfl, heR⟩, heO⟩
          · have h1 : e ∈ (unionPaths [cyl.red r₁, cyl.blue b₁]).edges ∩
                (cyl.outerAt ⟨t - 2, by omega⟩).edges := ⟨⟨_, List.mem_cons_self .., heR⟩, heO⟩
            rw [← hag1.2] at h1; exact ⟨⟨P₁, Or.inl rfl, h1.1⟩, heO⟩
          · have h1 : e ∈ (unionPaths [cyl.red r₁, cyl.blue b₁]).edges ∩
                (cyl.outerAt ⟨t - 2, by omega⟩).edges :=
              ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), heR⟩, heO⟩
            rw [← hag1.2] at h1; exact ⟨⟨P₁, Or.inl rfl, h1.1⟩, heO⟩
          · have h1 : e ∈ (unionPaths [cyl.red r₂, cyl.blue b₂]).edges ∩
                (cyl.outerAt ⟨t - 2, by omega⟩).edges := ⟨⟨_, List.mem_cons_self .., heR⟩, heO⟩
            rw [← hag2.2] at h1; exact ⟨⟨P₂, Or.inr rfl, h1.1⟩, heO⟩
          · have h1 : e ∈ (unionPaths [cyl.red r₂, cyl.blue b₂]).edges ∩
                (cyl.outerAt ⟨t - 2, by omega⟩).edges :=
              ⟨⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), heR⟩, heO⟩
            rw [← hag2.2] at h1; exact ⟨⟨P₂, Or.inr rfl, h1.1⟩, heO⟩
  }⟩

/-- Cross count bound on a Lemma 10.4 hit: `st.crossCount + 1 < B`, hence `st.crossCount ≤ B - 2`.
-/
theorem RootBranchState.crossCount_lt_on_hit {S_root : Society} (hS_root : S_root.IsValid)
    {t₀ B m : ℕ} (ht02 : 2 ≤ t₀) (hB : 2 ≤ B)
    {cyl_root : BankedCylinder S_root t₀}
    (hno_cross : ¬ HasDisjointCrossingPairs S_root cyl_root.allRadials
      (cyl_root.outerAt ⟨t₀ - 1, by omega⟩) B)
    {S : Society} {t : ℕ} {cyl : BankedCylinder S t}
    (st : RootBranchState S_root cyl_root B m S cyl)
    (cw_hit : CrossWitness S cyl) :
    st.crossCount + 1 < B := by
  by_contra hge
  have hle : B - 1 ≤ st.crossCount := by omega
  obtain ⟨cw_root, h1sub, h2sub, _, _, _, _⟩ := st.hlift_cw cw_hit
  let cws : Fin B → CrossWitness S_root cyl_root := fun j =>
    if h : j.1 < B - 1 then st.crosses ⟨j.1, by omega⟩ else cw_root
  refine hno_cross (crosses_to_hasDisjointCrossingPairs hS_root ht02 cyl_root cws fun j₁ j₂ hne => ?_)
  dsimp only [cws]
  by_cases h1 : j₁.1 < B - 1 <;> by_cases h2 : j₂.1 < B - 1
  · simp only [h1, h2, ↓reduceDIte]
    exact st.hcross_disj _ _ (fun h => hne (Fin.ext (congrArg (Fin.val (n := st.crossCount)) h)))
  · simp only [h1, h2, ↓reduceDIte]
    have hd := st.hcross_off_cont ⟨j₁.1, by omega⟩
    exact ⟨Disjoint.mono_right (h1sub.trans (st.hliftV_sub _)) hd.1,
           Disjoint.mono_right (h2sub.trans (st.hliftV_sub _)) hd.1,
           Disjoint.mono_right (h1sub.trans (st.hliftV_sub _)) hd.2,
           Disjoint.mono_right (h2sub.trans (st.hliftV_sub _)) hd.2⟩
  · simp only [h1, h2, ↓reduceDIte]
    have hd := st.hcross_off_cont ⟨j₂.1, by omega⟩
    exact ⟨(Disjoint.mono_right (h1sub.trans (st.hliftV_sub _)) hd.1).symm,
           (Disjoint.mono_right (h1sub.trans (st.hliftV_sub _)) hd.2).symm,
           (Disjoint.mono_right (h2sub.trans (st.hliftV_sub _)) hd.1).symm,
           (Disjoint.mono_right (h2sub.trans (st.hliftV_sub _)) hd.2).symm⟩
  · exact (hne (Fin.ext (by omega))).elim

end

end MinorDecomp

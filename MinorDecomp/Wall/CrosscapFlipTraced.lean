module

public import MinorDecomp.Wall.CrosscapFlipMapAssemble
public import MinorDecomp.Nest.InnerCrop
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of `[GSW, Lemma 7.1]` for crosscap transactions: traced map `M_tr`

Given `fm : FlipMapData hs18 ctx dX dY` from `CrosscapFlipMapAssemble.lean`, this file constructs
the refined sphere map `M_tr` supporting the traced flip cylinder `T_flip`:
1. `cc_cellRef_of_ports_eq`, `cc_lift_cellRef`: cell-refinement transport across terminal-equal
   cells and face-preserving embeddings.
2. `cc_addTwoGon_cellRef`, `cc_addTwoGon_sameFaceSide`, `cc_addTwoGonList`: iterative 2-gon chord
   addition on pairwise distinct simple faces, with exact `SameFaceSide` transfer for both
   untouched cycles and cycles swapping a boundary edge for its parallel 2-gon chord.
3. `cc_embX_sameEdge_iff` / `cc_embY_sameEdge_iff` / `cc_embX_embY_not_sameEdge`: unconditional
   edge preservation on `ccMRecX` / `ccMRecY` (even on `ccBX` / `ccBY` boundary flags).
4. `FlipTracedMapData` and `cc_build_flipTracedMap`: applies `refineTwoPortList` to boundary-split
   2-terminal cells of `inRecX ∪ inRecY`, then `cc_addTwoGonList` to the 32 rung chords
   `rungChordL/R`, lifts all `CellRefinement` records, and transfers the 16 cycle separation,
   nesting, and `InDisk` invariants from `fm.Γ_base` to `Γ_tr`.
-/

namespace MinorDecomp

namespace Wall

/-! ## 1. Cell-refinement lifting and iterated 2-gon chord addition -/

section TwoGonList

/-- `CellRefinement` depends only on `c.ports`, so any two cells with identical terminal lists share
their `CellRefinement`s. -/
public def cc_cellRef_of_ports_eq {M : NodeMap} {c₁ c₂ : Cell} (hp : c₁.ports = c₂.ports)
    (ref : CellRefinement M c₁) : CellRefinement M c₂ where
  faceA := ref.faceA
  faceB := ref.faceB
  chord := ref.chord
  faceB_eq_of_ne_two h := ref.faceB_eq_of_ne_two (hp.symm ▸ h)
  faceA_ne_faceB_of_two h := ref.faceA_ne_faceB_of_two (hp.symm ▸ h)
  port_in_faceA p h := ref.port_in_faceA p (hp ▸ h)
  port_in_faceB p h := ref.port_in_faceB p (hp ▸ h)
  chord_lab a ha b hb hne := ref.chord_lab a (hp ▸ ha) b (hp ▸ hb) hne
  chord_t0 a ha b hb hne := ref.chord_t0 a (hp ▸ ha) b (hp ▸ hb) hne
  chord_sameFace_faceA a ha b hb hne := ref.chord_sameFace_faceA a (hp ▸ ha) b (hp ▸ hb) hne
  chord_t2_faceB_of_two h a ha b hb hne := ref.chord_t2_faceB_of_two (hp.symm ▸ h) a (hp ▸ ha) b (hp ▸ hb) hne
  chord_sameEdge_iff a ha b hb hne a' ha' b' hb' hne' :=
    ref.chord_sameEdge_iff a (hp ▸ ha) b (hp ▸ hb) hne a' (hp ▸ ha') b' (hp ▸ hb') hne'
  tri_boundary h z hz := by
    obtain ⟨a, ha, b, hb, hne, hse⟩ := ref.tri_boundary (hp.symm ▸ h) z hz
    exact ⟨a, hp ▸ ha, b, hp ▸ hb, hne, hse⟩
  tri_t2_ne h a ha b hb hne := ref.tri_t2_ne (hp.symm ▸ h) a (hp ▸ ha) b (hp ▸ hb) hne

/-- Lift a `CellRefinement M c` across an embedding `emb : Fin M.F → Fin M'.F` that preserves
`lab`, `t0`, untouched faces `faceA`/`faceB`, `SameEdge`, and (for cells with two or three
terminals) `t2`. -/
public def cc_lift_cellRef {M M' : NodeMap} {c : Cell} (ref : CellRefinement M c)
    (emb : Fin M.F → Fin M'.F)
    (hlab : ∀ z, M'.lab (emb z) = M.lab z)
    (ht0 : ∀ z, M'.t0 (emb z) = emb (M.t0 z))
    (hsfA : ∀ z, M'.SameFace (emb ref.faceA) (emb z) ↔ M.SameFace ref.faceA z)
    (hsfB : ∀ z, M'.SameFace (emb ref.faceB) (emb z) ↔ M.SameFace ref.faceB z)
    (hsfA_mem : ∀ z : Fin M'.F, M'.SameFace (emb ref.faceA) z →
      ∃ w : Fin M.F, z = emb w ∧ M.SameFace ref.faceA w)
    (hse_ch : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
      ∀ a' ∈ c.ports, ∀ b' ∈ c.ports, a' ≠ b' →
        (M'.SameEdge (emb (ref.chord a b)) (emb (ref.chord a' b')) ↔
          M.SameEdge (ref.chord a b) (ref.chord a' b')))
    (hse_emb : ∀ u v : Fin M.F, M.SameEdge u v → M'.SameEdge (emb u) (emb v))
    (ht2_two : c.ports.length = 2 →
      ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
        M'.SameFace (M'.t2 (emb (ref.chord a b))) (emb ref.faceB))
    (htri_t2 : c.ports.length = 3 →
      ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
        ¬ M'.SameFace (M'.t2 (emb (ref.chord a b))) (emb ref.faceA)) :
    CellRefinement M' c where
  faceA := emb ref.faceA
  faceB := emb ref.faceB
  chord a b := emb (ref.chord a b)
  faceB_eq_of_ne_two h := congrArg emb (ref.faceB_eq_of_ne_two h)
  faceA_ne_faceB_of_two h hs := ref.faceA_ne_faceB_of_two h ((hsfA ref.faceB).mp hs)
  port_in_faceA p hp :=
    let ⟨z, hzf, hzl⟩ := ref.port_in_faceA p hp
    ⟨emb z, ((hsfA z).mpr hzf.symm).symm, (hlab z).trans hzl⟩
  port_in_faceB p hp :=
    let ⟨z, hzf, hzl⟩ := ref.port_in_faceB p hp
    ⟨emb z, ((hsfB z).mpr hzf.symm).symm, (hlab z).trans hzl⟩
  chord_lab a ha b hb hne :=
    ⟨(hlab _).trans (ref.chord_lab a ha b hb hne).1,
     by rw [ht0, hlab]; exact (ref.chord_lab a ha b hb hne).2⟩
  chord_t0 a ha b hb hne := by rw [ht0, ref.chord_t0 a ha b hb hne]
  chord_sameFace_faceA a ha b hb hne :=
    ((hsfA _).mpr (ref.chord_sameFace_faceA a ha b hb hne).symm).symm
  chord_t2_faceB_of_two := ht2_two
  chord_sameEdge_iff a ha b hb hne a' ha' b' hb' hne' :=
    (hse_ch a ha b hb hne a' ha' b' hb' hne').trans
      (ref.chord_sameEdge_iff a ha b hb hne a' ha' b' hb' hne')
  tri_boundary h3 z hz := by
    obtain ⟨w, rfl, hw⟩ := hsfA_mem z hz.symm
    obtain ⟨a, ha, b, hb, hne, hse⟩ := ref.tri_boundary h3 w hw.symm
    exact ⟨a, ha, b, hb, hne, hse_emb w _ hse⟩
  tri_t2_ne := htri_t2

/-- Build a 2-terminal `CellRefinement M' c` (`c.ports = [a, b]`) from an `addTwoGonChord` output
`(M', emb, ch)` on `r`, with `faceA = emb (M.faceStep r)` (the outer complement containing `ch`)
and `faceB = emb r` (the 2-gon containing `M'.t2 ch`). -/
private def cc_addTwoGon_cellRef {M M' : NodeMap} (hM' : M'.IsValid)
    {r : Fin M.F} {emb : Fin M.F → Fin M'.F} {ch : Fin M'.F}
    {a b : ℕ} (hab : a ≠ b)
    (hnot_sf : ¬ M'.SameFace (emb r) (emb (M.faceStep r)))
    (hch_A : M'.SameFace (emb (M.faceStep r)) ch)
    (hch_B : M'.SameFace (emb r) (M'.t2 ch))
    (hla : M'.lab ch = some a) (hlb : M'.lab (M'.t0 ch) = some b)
    {c : Cell} (hc : c.ports = [a, b]) : CellRefinement M' c where
  faceA := emb (M.faceStep r)
  faceB := emb r
  chord x _ := if x = a then ch else M'.t0 ch
  faceB_eq_of_ne_two h := by simp [hc] at h
  faceA_ne_faceB_of_two _ h := hnot_sf h.symm
  port_in_faceA p hp := by
    rw [hc] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨ch, hch_A.symm, hla⟩
    · exact ⟨M'.t0 ch, (hch_A.trans (M'.toMap.sameFace_t0 ch)).symm, hlb⟩
  port_in_faceB p hp := by
    rw [hc] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨M'.t2 ch, hch_B.symm, (hM'.2.1 ch).2.trans hla⟩
    · refine ⟨M'.t0 (M'.t2 ch), (hch_B.trans (M'.toMap.sameFace_t0 _)).symm, ?_⟩
      rw [hM'.1.t0_t2]; exact (hM'.2.1 (M'.t0 ch)).2.trans hlb
  chord_lab x hx y hy hne := by
    rw [hc] at hx hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · simp only [↓reduceIte]; exact ⟨hla, hlb⟩
    · simp only [Ne.symm hab, ↓reduceIte, hM'.1.t0_t0]; exact ⟨hlb, hla⟩
    · exact (hne rfl).elim
  chord_t0 x hx y hy hne := by
    rw [hc] at hx hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · simp [Ne.symm hab]
    · simp [Ne.symm hab, hM'.1.t0_t0]
    · exact (hne rfl).elim
  chord_sameFace_faceA x hx y hy hne := by
    rw [hc] at hx hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · simp only [↓reduceIte]; exact hch_A.symm
    · simp only [Ne.symm hab, ↓reduceIte]; exact (hch_A.trans (M'.toMap.sameFace_t0 ch)).symm
    · exact (hne rfl).elim
  chord_t2_faceB_of_two _ x hx y hy hne := by
    rw [hc] at hx hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · simp only [↓reduceIte]; exact hch_B.symm
    · simp only [Ne.symm hab, ↓reduceIte, ← hM'.1.t0_t2]
      exact (hch_B.trans (M'.toMap.sameFace_t0 _)).symm
    · exact (hne rfl).elim
  chord_sameEdge_iff x hx y hy hne x' hx' y' hy' hne' := by
    rw [hc] at hx hy hx' hy'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hx' hy'
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    all_goals try exact (hne rfl).elim
    all_goals try exact (hne' rfl).elim
    all_goals simp only [hab, Ne.symm hab, ↓reduceIte, true_and, and_true, true_or, or_true, iff_true]
    all_goals first | exact M'.toMap.sameEdge_refl _ | exact M'.toMap.sameEdge_t0 ch | exact (M'.toMap.sameEdge_t0 ch).symm
  tri_boundary h := by simp [hc] at h
  tri_t2_ne h := by simp [hc] at h

/-- Unified `SameFaceSide` transfer for a single `addTwoGonChord` step `(M', emb, ch)` on `r`. -/
private lemma cc_addTwoGon_sameFaceSide {M M' : NodeMap} (hM : M.IsValid) (hM' : M'.IsValid)
    {r : Fin M.F} (hSr : M.IsSimpleFace r) (hfl2 : 2 ≤ M.faceLength r)
    {emb : Fin M.F → Fin M'.F} {ch : Fin M'.F}
    (ht0 : ∀ u, M'.t0 (emb u) = emb (M.t0 u))
    (ht2 : ∀ u, M'.t2 (emb u) = emb (M.t2 u))
    (hse : ∀ u v, M'.SameEdge (emb u) (emb v) ↔ M.SameEdge u v)
    (hch_new : ∀ u, ¬ M'.SameEdge ch (emb u))
    (hunt : ∀ f, ¬ M.SameFace r f →
      ¬ M'.SameFace (emb r) (emb f) ∧ ¬ M'.SameFace (emb (M.faceStep r)) (emb f) ∧
      (∀ g, M'.SameFace (emb f) (emb g) ↔ M.SameFace f g))
    (hnot_sf : ¬ M'.SameFace (emb r) (emb (M.faceStep r)))
    (hch_A : M'.SameFace (emb (M.faceStep r)) ch)
    (hch_B : M'.SameFace (emb r) (M'.t2 ch))
    (htwogon : ∀ z : Fin M'.F, M'.SameFace (emb r) z ↔
      z = emb r ∨ z = M'.t0 (emb r) ∨ z = M'.t2 ch ∨ z = M'.t0 (M'.t2 ch))
    (hallz : ∀ z : Fin M'.F,
      (∃ w : Fin M.F, z = emb w ∧ ¬ M.SameFace r w) ∨ M'.SameFace (emb r) z ∨ M'.SameFace (emb (M.faceStep r)) z)
    (hall_emb : ∀ z : Fin M'.F, (∃ w : Fin M.F, z = emb w) ∨ M'.SameEdge z ch)
    {Γ : List (Fin M.F)} (hΓ_r : ∀ c ∈ Γ, M.SameEdge c r → c = r) :
    let Γ' : List (Fin M'.F) := Γ.map (fun c => if c = r then ch else emb c)
    (∀ u v : Fin M.F, u ≠ r → u ≠ M.t0 r → v ≠ r → v ≠ M.t0 r →
      (M'.SameFaceSide Γ' (emb u) (emb v) ↔ M.SameFaceSide Γ u v)) ∧
    M'.SameFaceSide Γ' ch (emb (M.faceStep r)) ∧
    (∀ v : Fin M.F, v ≠ r → v ≠ M.t0 r →
      (M'.SameFaceSide Γ' (emb (M.faceStep r)) (emb v) ↔ M.SameFaceSide Γ r v)) ∧
    (∀ v : Fin M.F, v ≠ r → v ≠ M.t0 r →
      (M'.SameFaceSide Γ' (emb r) (emb v) ↔
        if r ∈ Γ then M.SameFaceSide Γ (M.t2 r) v else M.SameFaceSide Γ r v)) := by
  classical
  intro Γ'
  have hemb_inj : Function.Injective emb := by
    intro u v huv
    have hse' : M.SameEdge u v := (hse u v).mp (huv ▸ M'.toMap.sameEdge_refl _)
    rcases (M.toMap.sameEdge_iff hM.1).mp hse'.symm with rfl | h | h | h
    · rfl
    · exfalso; rw [h, ← ht0] at huv; exact hM'.1.t0_ne _ huv
    · exfalso; rw [h, ← ht2] at huv; exact hM'.1.t2_ne _ huv
    · exfalso; rw [h, ← ht0, ← ht2] at huv; exact hM'.1.t0_t2_ne _ huv
  have hr_ne_step : M.faceStep r ≠ r ∧ M.faceStep r ≠ M.t0 r := by
    refine ⟨fun h => hnot_sf (h.symm ▸ M'.toMap.sameFace_refl _), fun h => ?_⟩
    have hsf := M'.toMap.sameFace_t0 (emb r)
    rw [ht0, ← h] at hsf; exact hnot_sf hsf
  have hr_not_t2 : ¬ M.SameFace r (M.t2 r) := fun h => hSr.1 r (M.toMap.sameFace_refl r) h
  have hr_not_t0t2 : ¬ M.SameFace r (M.t0 (M.t2 r)) := fun h =>
    hr_not_t2 (h.trans (M.toMap.sameFace_t0 _).symm)
  have hemb_not_2gon : ∀ u : Fin M.F, u ≠ r → u ≠ M.t0 r → ¬ M'.SameFace (emb r) (emb u) := by
    intro u h1 h2 hs
    rcases (htwogon (emb u)).mp hs with h | h | h | h
    · exact h1 (hemb_inj h)
    · rw [ht0] at h; exact h2 (hemb_inj h)
    · exact hch_new u ((M'.toMap.sameEdge_t2 ch).trans (h ▸ M'.toMap.sameEdge_refl _))
    · exact hch_new u (((M'.toMap.sameEdge_t2 ch).trans (M'.toMap.sameEdge_t0 _)).trans (h ▸ M'.toMap.sameEdge_refl _))
  have hemb_inA_of_sf : ∀ u : Fin M.F, M.SameFace r u → u ≠ r → u ≠ M.t0 r →
      M'.SameFace (emb (M.faceStep r)) (emb u) := by
    intro u hsf h1 h2
    rcases hallz (emb u) with ⟨w, hw, hnw⟩ | hB | hA
    · exact (hnw ((hemb_inj hw) ▸ hsf)).elim
    · exact (hemb_not_2gon u h1 h2 hB).elim
    · exact hA
  have hon_iff_ch : M'.OnCycle Γ' ch ↔ r ∈ Γ := by
    constructor
    · rintro ⟨c', hc', hse'⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      split_ifs at hse' with hcr
      · exact hcr ▸ hc
      · exact (hch_new c hse'.symm).elim
    · intro hr
      exact ⟨ch, List.mem_map.mpr ⟨r, hr, by simp⟩, M'.toMap.sameEdge_refl _⟩
  have hon_iff_emb : ∀ u : Fin M.F, M'.OnCycle Γ' (emb u) ↔ M.OnCycle Γ u ∧ ¬ M.SameEdge u r := by
    intro u
    constructor
    · rintro ⟨c', hc', hse'⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      split_ifs at hse' with hcr
      · exact (hch_new u hse').elim
      · have hseu : M.SameEdge c u := (hse c u).mp hse'
        refine ⟨⟨c, hc, hseu⟩, fun hur => hcr (hΓ_r c hc (hseu.trans hur))⟩
    · rintro ⟨⟨c, hc, hseu⟩, hnur⟩
      have hcr : c ≠ r := fun h => hnur (hseu.symm.trans (h ▸ M.toMap.sameEdge_refl _))
      exact ⟨emb c, List.mem_map.mpr ⟨c, hc, by simp [hcr]⟩, (hse c u).mpr hseu⟩
  have hch_A_sfs : M'.SameFaceSide Γ' ch (emb (M.faceStep r)) :=
    (Map.sameFace_iff_eqvGen.mp hch_A.symm).mono fun _ _ f => Or.inl f
  -- Projection `proj : Fin M'.F → Fin M.F`
  let proj : Fin M'.F → Fin M.F := fun z =>
    if M'.SameFace (emb r) z then (if r ∈ Γ then M.t2 r else r)
    else if M'.SameFace (emb (M.faceStep r)) z then r
    else if h : ∃ w : Fin M.F, z = emb w then h.choose else r
  have hproj_emb : ∀ u : Fin M.F, u ≠ r → u ≠ M.t0 r → M.SameFace (proj (emb u)) u := by
    intro u h1 h2
    have hnB : ¬ M'.SameFace (emb r) (emb u) := hemb_not_2gon u h1 h2
    by_cases hru : M.SameFace r u
    · have hA : M'.SameFace (emb (M.faceStep r)) (emb u) := hemb_inA_of_sf u hru h1 h2
      dsimp only [proj]; rw [if_neg hnB, if_pos hA]; exact hru
    · have hnA : ¬ M'.SameFace (emb (M.faceStep r)) (emb u) := (hunt u hru).2.1
      dsimp only [proj]; rw [if_neg hnB, if_neg hnA, dif_pos ⟨u, rfl⟩]
      have : (⟨u, rfl⟩ : ∃ w, emb u = emb w).choose = u :=
        hemb_inj (Exists.choose_spec (⟨u, rfl⟩ : ∃ w, emb u = emb w)).symm
      rw [this]; exact M.toMap.sameFace_refl u
  have hproj_eq_unt : ∀ u : Fin M.F, ¬ M.SameFace r u → proj (emb u) = u := by
    intro u hru
    dsimp only [proj]
    rw [if_neg (hunt u hru).1, if_neg (hunt u hru).2.1, dif_pos ⟨u, rfl⟩]
    exact hemb_inj (Exists.choose_spec (⟨u, rfl⟩ : ∃ w, emb u = emb w)).symm
  have hproj_inv : ∀ a b : Fin M'.F, M'.SameFaceSide Γ' a b → M.SameFaceSide Γ (proj a) (proj b) := by
    intro a b hs
    induction hs with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    | rel x y hxy =>
      rcases hxy with hf | ⟨rfl, hnot⟩
      · have hsf : M'.SameFace x y := Quot.sound hf
        by_cases hB : M'.SameFace (emb r) x
        · have hBy : M'.SameFace (emb r) y := hB.trans hsf
          dsimp only [proj]; rw [if_pos hB, if_pos hBy]; exact Relation.EqvGen.refl _
        · have hnBy : ¬ M'.SameFace (emb r) y := fun h => hB (h.trans hsf.symm)
          by_cases hA : M'.SameFace (emb (M.faceStep r)) x
          · have hAy : M'.SameFace (emb (M.faceStep r)) y := hA.trans hsf
            dsimp only [proj]; rw [if_neg hB, if_neg hnBy, if_pos hA, if_pos hAy]; exact Relation.EqvGen.refl _
          · have hnAy : ¬ M'.SameFace (emb (M.faceStep r)) y := fun h => hA (h.trans hsf.symm)
            rcases hallz x with ⟨wx, rfl, hnwx⟩ | h | h
            · rcases hallz y with ⟨wy, rfl, hnwy⟩ | h | h
              · rw [hproj_eq_unt wx hnwx, hproj_eq_unt wy hnwy]
                have hsf_M : M.SameFace wx wy := ((hunt wx hnwx).2.2 wy).mp hsf
                exact (Map.sameFace_iff_eqvGen.mp hsf_M).mono fun _ _ f => Or.inl f
              · exact (hnBy h).elim
              · exact (hnAy h).elim
            · exact (hB h).elim
            · exact (hA h).elim
      · by_cases hse_ch : M'.SameEdge x ch
        · have hr_not : r ∉ Γ := fun hr =>
            hnot ⟨ch, List.mem_map.mpr ⟨r, hr, by simp⟩, hse_ch.symm⟩
          have hch_proj : ∀ z : Fin M'.F, M'.SameEdge z ch → proj z = r := fun z hsez => by
            rcases (M'.toMap.sameEdge_iff hM'.1).mp hsez.symm with rfl | rfl | rfl | rfl
            · dsimp only [proj]; rw [if_neg (fun h => hnot_sf (h.trans hch_A.symm)), if_pos hch_A]
            · have hAt0 : M'.SameFace (emb (M.faceStep r)) (M'.t0 ch) := hch_A.trans (M'.toMap.sameFace_t0 ch)
              dsimp only [proj]; rw [if_neg (fun h => hnot_sf (h.trans hAt0.symm)), if_pos hAt0]
            · dsimp only [proj]; rw [if_pos hch_B, if_neg hr_not]
            · have hBt0 : M'.SameFace (emb r) (M'.t0 (M'.t2 ch)) := hch_B.trans (M'.toMap.sameFace_t0 _)
              dsimp only [proj]; rw [if_pos hBt0, if_neg hr_not]
          rw [hch_proj x hse_ch, hch_proj (M'.t2 x) ((M'.toMap.sameEdge_t2 x).symm.trans hse_ch)]
          exact Relation.EqvGen.refl _
        · obtain ⟨u, rfl⟩ := (hall_emb x).resolve_right hse_ch
          by_cases hur : M.SameEdge u r
          · rw [ht2 u]
            have hsf_t2 : M.SameFace (M.t2 r) (M.t0 (M.t2 r)) := M.toMap.sameFace_t0 _
            have hpair : (proj (emb u) = (if r ∈ Γ then M.t2 r else r) ∧ M.SameFace (proj (emb (M.t2 u))) (M.t2 r)) ∨
                (M.SameFace (proj (emb u)) (M.t2 r) ∧ proj (emb (M.t2 u)) = (if r ∈ Γ then M.t2 r else r)) := by
              rcases (M.toMap.sameEdge_iff hM.1).mp hur.symm with rfl | rfl | rfl | rfl
              · left
                refine ⟨by dsimp only [proj]; rw [if_pos (M'.toMap.sameFace_refl _)],
                  by rw [hproj_eq_unt _ hr_not_t2]; exact M.toMap.sameFace_refl _⟩
              · left
                refine ⟨by dsimp only [proj]; rw [← ht0, if_pos (M'.toMap.sameFace_t0 _)],
                  by rw [← hM.1.t0_t2, hproj_eq_unt _ hr_not_t0t2]; exact hsf_t2.symm⟩
              · right
                refine ⟨by rw [hproj_eq_unt _ hr_not_t2]; exact M.toMap.sameFace_refl _,
                  by rw [hM.1.t2_t2]; dsimp only [proj]; rw [if_pos (M'.toMap.sameFace_refl _)]⟩
              · right
                refine ⟨by rw [hproj_eq_unt _ hr_not_t0t2]; exact hsf_t2.symm,
                  by rw [← hM.1.t0_t2, hM.1.t2_t2]; dsimp only [proj]; rw [← ht0, if_pos (M'.toMap.sameFace_t0 _)]⟩
            by_cases hrΓ : r ∈ Γ
            · rcases hpair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
              · rw [hp1, if_pos hrΓ]
                exact (Map.sameFace_iff_eqvGen.mp hp2.symm).mono fun _ _ f => Or.inl f
              · rw [hp2, if_pos hrΓ]
                exact (Map.sameFace_iff_eqvGen.mp hp1).mono fun _ _ f => Or.inl f
            · have hnotΓr : ¬ M.OnCycle Γ r := fun ⟨c, hc, hsec⟩ => hrΓ (hΓ_r c hc hsec ▸ hc)
              have hs_r : M.SameFaceSide Γ r (M.t2 r) := Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnotΓr⟩)
              rcases hpair with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
              · rw [hp1, if_neg hrΓ]
                exact Relation.EqvGen.trans _ _ _ hs_r
                  ((Map.sameFace_iff_eqvGen.mp hp2.symm).mono fun _ _ f => Or.inl f)
              · rw [hp2, if_neg hrΓ]
                exact Relation.EqvGen.trans _ _ _
                  ((Map.sameFace_iff_eqvGen.mp hp1).mono fun _ _ f => Or.inl f)
                  (Relation.EqvGen.symm _ _ hs_r)
          · have hnotΓu : ¬ M.OnCycle Γ u := fun hu => hnot ((hon_iff_emb u).mpr ⟨hu, hur⟩)
            have hu_ne : u ≠ r ∧ u ≠ M.t0 r :=
              ⟨fun h => hur (h ▸ M.toMap.sameEdge_refl r), fun h => hur (h ▸ (M.toMap.sameEdge_t0 r).symm)⟩
            have hu2_ne : M.t2 u ≠ r ∧ M.t2 u ≠ M.t0 r :=
              ⟨fun h => hur ((M.toMap.sameEdge_t2 u).trans (h ▸ M.toMap.sameEdge_refl r)),
               fun h => hur ((M.toMap.sameEdge_t2 u).trans (h ▸ (M.toMap.sameEdge_t0 r).symm))⟩
            rw [ht2 u]
            exact Relation.EqvGen.trans _ _ _
              ((Map.sameFace_iff_eqvGen.mp (hproj_emb u hu_ne.1 hu_ne.2)).mono fun _ _ f => Or.inl f)
              (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnotΓu⟩))
                ((Map.sameFace_iff_eqvGen.mp (hproj_emb (M.t2 u) hu2_ne.1 hu2_ne.2).symm).mono fun _ _ f => Or.inl f))
  -- Lift `lift : Fin M.F → Fin M'.F`
  let lift : Fin M.F → Fin M'.F := fun w => if w = r ∨ w = M.t0 r then ch else emb w
  have hlift_inA : ∀ w : Fin M.F, M.SameFace r w → M'.SameFace (emb (M.faceStep r)) (lift w) := by
    intro w hsf
    dsimp only [lift]
    split_ifs with h
    · exact hch_A
    · push_neg at h; exact hemb_inA_of_sf w hsf h.1 h.2
  have hlift_inv : ∀ a b : Fin M.F, M.SameFaceSide Γ a b → M'.SameFaceSide Γ' (lift a) (lift b) := by
    intro a b hs
    induction hs with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    | rel x y hxy =>
      rcases hxy with hf | ⟨rfl, hnot⟩
      · have hsf : M.SameFace x y := Quot.sound hf
        by_cases hrx : M.SameFace r x
        · have h1 := hlift_inA x hrx
          have h2 := hlift_inA y (hrx.trans hsf)
          exact (Map.sameFace_iff_eqvGen.mp (h1.symm.trans h2)).mono fun _ _ f => Or.inl f
        · have hry : ¬ M.SameFace r y := fun h => hrx (h.trans hsf.symm)
          have hnx : ¬ (x = r ∨ x = M.t0 r) := by
            rintro (h | h)
            · exact hrx (h.symm ▸ M.toMap.sameFace_refl r)
            · exact hrx (h.symm ▸ M.toMap.sameFace_t0 r)
          have hny : ¬ (y = r ∨ y = M.t0 r) := by
            rintro (h | h)
            · exact hry (h.symm ▸ M.toMap.sameFace_refl r)
            · exact hry (h.symm ▸ M.toMap.sameFace_t0 r)
          dsimp only [lift]; rw [if_neg hnx, if_neg hny]
          exact (Map.sameFace_iff_eqvGen.mp (((hunt x hrx).2.2 y).mpr hsf)).mono fun _ _ f => Or.inl f
      · by_cases hxr : M.SameEdge x r
        · have hr_not : r ∉ Γ := fun hr => hnot ⟨r, hr, hxr.symm⟩
          have hnot_ch : ¬ M'.OnCycle Γ' ch := fun h => hr_not (hon_iff_ch.mp h)
          have hnot_er : ¬ M'.OnCycle Γ' (emb r) := fun h => (hon_iff_emb r).mp h |>.2 (M.toMap.sameEdge_refl r)
          have hch_er : M'.SameFaceSide Γ' ch (emb r) :=
            Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_ch⟩))
              ((Map.sameFace_iff_eqvGen.mp hch_B.symm).mono fun _ _ f => Or.inl f)
          have her_t2 : M'.SameFaceSide Γ' (emb r) (emb (M.t2 r)) := by
            rw [← ht2 r]; exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_er⟩)
          have hch_t2 : M'.SameFaceSide Γ' ch (emb (M.t2 r)) :=
            Relation.EqvGen.trans _ _ _ hch_er her_t2
          have hne_t2 : ¬ (M.t2 r = r ∨ M.t2 r = M.t0 r) := by
            rintro (h | h)
            · exact hr_not_t2 (h.symm ▸ M.toMap.sameFace_refl r)
            · exact hr_not_t2 (h.symm ▸ M.toMap.sameFace_t0 r)
          have hne_t0t2 : ¬ (M.t0 (M.t2 r) = r ∨ M.t0 (M.t2 r) = M.t0 r) := by
            rintro (h | h)
            · exact hr_not_t0t2 (h.symm ▸ M.toMap.sameFace_refl r)
            · exact hr_not_t0t2 (h.symm ▸ M.toMap.sameFace_t0 r)
          rcases (M.toMap.sameEdge_iff hM.1).mp hxr.symm with rfl | rfl | rfl | rfl
          · dsimp only [lift]; rw [if_pos (Or.inl rfl), if_neg hne_t2]; exact hch_t2
          · dsimp only [lift]; rw [if_pos (Or.inr rfl), ← hM.1.t0_t2, if_neg hne_t0t2, ← ht0]
            exact Relation.EqvGen.trans _ _ _ hch_t2
              ((Map.sameFace_iff_eqvGen.mp (M'.toMap.sameFace_t0 _)).mono fun _ _ f => Or.inl f)
          · dsimp only [lift]; rw [if_neg hne_t2, hM.1.t2_t2, if_pos (Or.inl rfl)]
            exact Relation.EqvGen.symm _ _ hch_t2
          · dsimp only [lift]; rw [if_neg hne_t0t2, ← hM.1.t0_t2, hM.1.t2_t2, if_pos (Or.inr rfl), ← ht0]
            exact Relation.EqvGen.trans _ _ _
              ((Map.sameFace_iff_eqvGen.mp (M'.toMap.sameFace_t0 _).symm).mono fun _ _ f => Or.inl f)
              (Relation.EqvGen.symm _ _ hch_t2)
        · have hnx : ¬ (x = r ∨ x = M.t0 r) := by
            rintro (h | h)
            · exact hxr (h ▸ M.toMap.sameEdge_refl r)
            · exact hxr (h ▸ (M.toMap.sameEdge_t0 r).symm)
          have hnx2 : ¬ (M.t2 x = r ∨ M.t2 x = M.t0 r) := by
            rintro (h | h)
            · exact hxr ((M.toMap.sameEdge_t2 x).trans (h ▸ M.toMap.sameEdge_refl r))
            · exact hxr ((M.toMap.sameEdge_t2 x).trans (h ▸ (M.toMap.sameEdge_t0 r).symm))
          have hnot' : ¬ M'.OnCycle Γ' (emb x) := fun h => hnot ((hon_iff_emb x).mp h).1
          dsimp only [lift]; rw [if_neg hnx, if_neg hnx2, ← ht2 x]
          exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot'⟩)
  -- Assemble all 4 consequences:
  have h1 : ∀ u v : Fin M.F, u ≠ r → u ≠ M.t0 r → v ≠ r → v ≠ M.t0 r →
      (M'.SameFaceSide Γ' (emb u) (emb v) ↔ M.SameFaceSide Γ u v) := by
    intro u v hu1 hu2 hv1 hv2
    constructor
    · intro h
      exact Relation.EqvGen.trans _ _ _
        ((Map.sameFace_iff_eqvGen.mp (hproj_emb u hu1 hu2).symm).mono fun _ _ f => Or.inl f)
        (Relation.EqvGen.trans _ _ _ (hproj_inv _ _ h)
          ((Map.sameFace_iff_eqvGen.mp (hproj_emb v hv1 hv2)).mono fun _ _ f => Or.inl f))
    · intro h
      have hl := hlift_inv u v h
      dsimp only [lift] at hl
      rwa [if_neg (not_or.mpr ⟨hu1, hu2⟩), if_neg (not_or.mpr ⟨hv1, hv2⟩)] at hl
  have h3 : ∀ v : Fin M.F, v ≠ r → v ≠ M.t0 r →
      (M'.SameFaceSide Γ' (emb (M.faceStep r)) (emb v) ↔ M.SameFaceSide Γ r v) := by
    intro v hv1 hv2
    rw [h1 (M.faceStep r) v hr_ne_step.1 hr_ne_step.2 hv1 hv2]
    have hsf_step : M.SameFace r (M.faceStep r) := M.toMap.sameFace_faceStep r
    exact ⟨fun h => Relation.EqvGen.trans _ _ _
        ((Map.sameFace_iff_eqvGen.mp hsf_step).mono fun _ _ f => Or.inl f) h,
      fun h => Relation.EqvGen.trans _ _ _
        ((Map.sameFace_iff_eqvGen.mp hsf_step.symm).mono fun _ _ f => Or.inl f) h⟩
  refine ⟨h1, hch_A_sfs, h3, fun v hv1 hv2 => ?_⟩
  constructor
  · intro h
    have hp := hproj_inv _ _ h
    have hpr : proj (emb r) = if r ∈ Γ then M.t2 r else r := by
      dsimp only [proj]; rw [if_pos (M'.toMap.sameFace_refl _)]
    rw [hpr] at hp
    split_ifs at hp ⊢ with hrΓ
    · exact Relation.EqvGen.trans _ _ _ hp
        ((Map.sameFace_iff_eqvGen.mp (hproj_emb v hv1 hv2)).mono fun _ _ f => Or.inl f)
    · exact Relation.EqvGen.trans _ _ _ hp
        ((Map.sameFace_iff_eqvGen.mp (hproj_emb v hv1 hv2)).mono fun _ _ f => Or.inl f)
  · intro h
    split_ifs at h with hrΓ
    · have hnot_er : ¬ M'.OnCycle Γ' (emb r) := fun h' => (hon_iff_emb r).mp h' |>.2 (M.toMap.sameEdge_refl r)
      have her_t2 : M'.SameFaceSide Γ' (emb r) (emb (M.t2 r)) := by
        rw [← ht2 r]; exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_er⟩)
      have hne_t2 : M.t2 r ≠ r ∧ M.t2 r ≠ M.t0 r :=
        ⟨fun e => hr_not_t2 (e.symm ▸ M.toMap.sameFace_refl r), fun e => hr_not_t2 (e.symm ▸ M.toMap.sameFace_t0 r)⟩
      exact Relation.EqvGen.trans _ _ _ her_t2 ((h1 (M.t2 r) v hne_t2.1 hne_t2.2 hv1 hv2).mpr h)
    · have hnot_ch : ¬ M'.OnCycle Γ' ch := fun h' => hrΓ (hon_iff_ch.mp h')
      have her_ch : M'.SameFaceSide Γ' (emb r) ch :=
        Relation.EqvGen.trans _ _ _
          ((Map.sameFace_iff_eqvGen.mp hch_B).mono fun _ _ f => Or.inl f)
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_ch⟩)))
      exact Relation.EqvGen.trans _ _ _ her_ch
        (Relation.EqvGen.trans _ _ _ hch_A_sfs ((h3 v hv1 hv2).mpr h))

/-- Iterated 2-gon chord addition on `k` pairwise-distinct-face, pairwise-distinct-edge simple
faces `r : Fin k → Fin M.F`, producing `M'`, `emb`, `ch`, `refs`, full face/chord disjointness,
and exact `SameFaceSide` transfer for every cycle `Γ` of `M` whose only `SameEdge`-occurrences of
`r j` are `r j` itself. -/
private theorem cc_addTwoGonList :
    ∀ (k : ℕ) {M : NodeMap} (_hM : M.IsValid)
      (r : Fin k → Fin M.F) (a b : Fin k → ℕ) (cells : Fin k → Cell)
      (_hS : ∀ j, M.IsSimpleFace (r j))
      (_hfl2 : ∀ j, 2 ≤ M.faceLength (r j))
      (_hla : ∀ j, M.lab (r j) = some (a j))
      (_hlb : ∀ j, M.lab (M.faceStep (r j)) = some (b j))
      (_hab : ∀ j, a j ≠ b j)
      (_hports : ∀ j, (cells j).ports = [a j, b j])
      (_hdisj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ¬ M.SameFace (r j₁) (r j₂))
      (_hse_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ¬ M.SameEdge (r j₁) (r j₂)),
    ∃ (M' : NodeMap) (emb : Fin M.F → Fin M'.F) (ch : Fin k → Fin M'.F)
      (refs : ∀ j : Fin k, CellRefinement M' (cells j)),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ u, M'.IsNode u ↔ M.IsNode u) ∧
      (∀ u, M'.lab (emb u) = M.lab u) ∧
      (∀ u, M'.t0 (emb u) = emb (M.t0 u)) ∧
      (∀ u, M'.t2 (emb u) = emb (M.t2 u)) ∧
      (∀ u v, M'.SameEdge (emb u) (emb v) ↔ M.SameEdge u v) ∧
      (∀ j u, ¬ M'.SameEdge (ch j) (emb u)) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ¬ M'.SameEdge (ch j₁) (ch j₂)) ∧
      (∀ j, (refs j).chord (a j) (b j) = ch j) ∧
      (∀ f, (∀ j, ¬ M.SameFace (r j) f) →
        (∀ j, ¬ M'.SameFace (refs j).faceA (emb f) ∧ ¬ M'.SameFace (refs j).faceB (emb f)) ∧
        (∀ g, M'.SameFace (emb f) (emb g) ↔ M.SameFace f g) ∧
        (∀ z : Fin M'.F, M'.SameFace (emb f) z → ∃ w : Fin M.F, z = emb w ∧ M.SameFace f w) ∧
        M'.faceLabs (emb f) = M.faceLabs f ∧
        (M.IsSimpleFace f → M'.IsSimpleFace (emb f)) ∧
        (∀ ps, M.AppearsAround f ps → M'.AppearsAround (emb f) ps)) ∧
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
        ¬ M'.SameFace (refs j₁).faceA (refs j₂).faceA ∧ ¬ M'.SameFace (refs j₁).faceA (refs j₂).faceB ∧
        ¬ M'.SameFace (refs j₁).faceB (refs j₂).faceA ∧ ¬ M'.SameFace (refs j₁).faceB (refs j₂).faceB) ∧
      (∀ (Γ : List (Fin M.F)),
        (∀ j, ∀ c ∈ Γ, M.SameEdge c (r j) → c = r j) →
        let Γ' : List (Fin M'.F) := Γ.map fun c =>
          if h : ∃ j : Fin k, c = r j then ch h.choose else emb c
        (∀ u v : Fin M.F, (∀ j, ¬ M.SameFace (r j) u) → (∀ j, ¬ M.SameFace (r j) v) →
          (M'.SameFaceSide Γ' (emb u) (emb v) ↔ M.SameFaceSide Γ u v)) ∧
        (∀ (j : Fin k) (v : Fin M.F), (∀ j', ¬ M.SameFace (r j') v) →
          (M'.SameFaceSide Γ' (refs j).faceA (emb v) ↔ M.SameFaceSide Γ (r j) v) ∧
          (M'.SameFaceSide Γ' (refs j).faceB (emb v) ↔
            if r j ∈ Γ then M.SameFaceSide Γ (M.t2 (r j)) v else M.SameFaceSide Γ (r j) v) ∧
          M'.SameFaceSide Γ' (ch j) (refs j).faceA)) := by
  intro k
  induction k with
  | zero =>
    intro M hM r a b cells _ _ _ _ _ _ _ _
    refine ⟨M, id, Fin.elim0, fun j => Fin.elim0 j, hM, rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ _ => Iff.rfl, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun f _ => ⟨fun j => Fin.elim0 j, fun _ => Iff.rfl, fun z hz => ⟨z, rfl, hz⟩, rfl, id, fun _ h => h⟩,
      fun j => Fin.elim0 j, fun Γ _ => ⟨fun u v _ _ => by simp, fun j => Fin.elim0 j⟩⟩
  | succ k ih =>
    classical
    intro M hM r a b cells hS hfl2 hla hlb hab hports hdisj hse_disj
    -- Step 1: Add 2-gon chord on `r 0`:
    obtain ⟨M1, emb1, ch0, hM1, hχ1, hN1, h1_lab, h1_t0, h1_t2, h1_se, h1_ch_new, h1_unt,
      h1_not_sf, h1_chA, h1_chB, h1_la, h1_lb, h1_twogon, _, h1_allz, h1_emb_or_ch⟩ :=
      addTwoGonChord hM (hS 0) (hfl2 0) (hla 0) (hlb 0) (hab 0)
    have h1_emb_inj : Function.Injective emb1 := by
      intro u v huv
      rcases (M.toMap.sameEdge_iff hM.1).mp ((h1_se u v).mp (huv ▸ M1.toMap.sameEdge_refl _)).symm with
        rfl | h | h | h
      · rfl
      · exfalso; rw [h, ← h1_t0] at huv; exact hM1.1.t0_ne _ huv
      · exfalso; rw [h, ← h1_t2] at huv; exact hM1.1.t2_ne _ huv
      · exfalso; rw [h, ← h1_t0, ← h1_t2] at huv; exact hM1.1.t0_t2_ne _ huv
    let ref0 : CellRefinement M1 (cells 0) :=
      cc_addTwoGon_cellRef hM1 (hab 0) h1_not_sf h1_chA h1_chB h1_la h1_lb (hports 0)
    -- Step 2: Apply `ih` to `r_tl j = emb1 (r j.succ)` in `M1`:
    let r_tl : Fin k → Fin M1.F := fun j => emb1 (r j.succ)
    have hne0 : ∀ j : Fin k, ¬ M.SameFace (r 0) (r j.succ) := fun j =>
      hdisj 0 j.succ (Fin.succ_ne_zero j).symm
    have hS_tl : ∀ j : Fin k, M1.IsSimpleFace (r_tl j) := fun j =>
      (h1_unt _ (hne0 j)).2.2.2.2.1 (hS j.succ)
    have hfl_tl : ∀ j : Fin k, 2 ≤ M1.faceLength (r_tl j) := fun j => by
      have hl : M1.faceLabs (r_tl j) = M.faceLabs (r j.succ) := (h1_unt _ (hne0 j)).2.2.2.1
      have hlen := congrArg List.length hl
      simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn] at hlen
      exact hlen.symm ▸ hfl2 j.succ
    have hlb_tl : ∀ j : Fin k, M1.lab (M1.faceStep (r_tl j)) = some (b j.succ) := fun j => by
      change M1.lab (M1.t1 (M1.t0 (emb1 (r j.succ)))) = some (b j.succ)
      rw [(hM1.2.1 _).1, h1_t0, h1_lab]
      have := hlb j.succ
      change M.lab (M.t1 (M.t0 (r j.succ))) = some (b j.succ) at this
      rwa [(hM.2.1 _).1] at this
    obtain ⟨M', emb2, ch_tl, refs_tl, hM', hχ', hN', h2_lab, h2_t0, h2_t2, h2_se,
      h2_ch_new, h2_ch_disj, h2_ch_eq, h2_unt, h2_refs_disj, h2_sfs⟩ :=
      ih hM1 r_tl (fun j => a j.succ) (fun j => b j.succ) (fun j => cells j.succ)
        hS_tl hfl_tl (fun j => (h1_lab _).trans (hla j.succ)) hlb_tl (fun j => hab j.succ)
        (fun j => hports j.succ)
        (fun j₁ j₂ hne h => hdisj j₁.succ j₂.succ (fun e => hne (Fin.succ_inj.mp e)) (((h1_unt _ (hne0 j₁)).2.2.1 _).mp h))
        (fun j₁ j₂ hne h => hse_disj j₁.succ j₂.succ (fun e => hne (Fin.succ_inj.mp e)) ((h1_se _ _).mp h))
    -- Lift `ref0` through `emb2`:
    have href0A_unt : ∀ j : Fin k, ¬ M1.SameFace (r_tl j) ref0.faceA := fun j h =>
      (h1_unt _ (hne0 j)).2.1 h.symm
    have href0B_unt : ∀ j : Fin k, ¬ M1.SameFace (r_tl j) ref0.faceB := fun j h =>
      (h1_unt _ (hne0 j)).1 h.symm
    let ref0' : CellRefinement M' (cells 0) :=
      cc_lift_cellRef ref0 emb2 h2_lab h2_t0
        (fun z => (h2_unt ref0.faceA href0A_unt).2.1 z)
        (fun z => (h2_unt ref0.faceB href0B_unt).2.1 z)
        (fun z hz => (h2_unt ref0.faceA href0A_unt).2.2.1 z hz)
        (fun _ _ _ _ _ _ _ _ _ _ => h2_se _ _)
        (fun u v h => (h2_se u v).mpr h)
        (fun h2 x hx y hy hxy => by
          rw [h2_t2]; exact ((h2_unt ref0.faceB href0B_unt).2.1 _).mpr (ref0.chord_t2_faceB_of_two h2 x hx y hy hxy).symm |>.symm)
        (fun h3 => by simp [hports 0] at h3)
    let emb : Fin M.F → Fin M'.F := fun u => emb2 (emb1 u)
    let ch : Fin (k + 1) → Fin M'.F := Fin.cons (emb2 ch0) ch_tl
    let refs : ∀ j : Fin (k + 1), CellRefinement M' (cells j) := Fin.cases ref0' refs_tl
    refine ⟨M', emb, ch, refs, hM', hχ'.trans hχ1, fun u => (hN' u).trans (hN1 u),
      fun u => (h2_lab _).trans (h1_lab u),
      fun u => (h2_t0 _).trans (congrArg emb2 (h1_t0 u)),
      fun u => (h2_t2 _).trans (congrArg emb2 (h1_t2 u)),
      fun u v => (h2_se _ _).trans (h1_se u v), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j u
      refine Fin.cases ?_ ?_ j
      · exact fun h => h1_ch_new u ((h2_se _ _).mp h)
      · intro j'; exact h2_ch_new j' (emb1 u)
    · intro j₁ j₂
      refine Fin.cases ?_ (fun j₁' => ?_) j₁ <;> refine Fin.cases ?_ (fun j₂' => ?_) j₂ <;> intro hne
      · exact (hne rfl).elim
      · exact fun h => h2_ch_new j₂' ch0 h.symm
      · exact fun h => h2_ch_new j₁' ch0 h
      · exact h2_ch_disj j₁' j₂' (fun e => hne (congrArg Fin.succ e))
    · intro j
      refine Fin.cases ?_ (fun j' => h2_ch_eq j') j
      show emb2 (ref0.chord (a 0) (b 0)) = emb2 ch0
      dsimp only [ref0, cc_addTwoGon_cellRef]; simp
    · -- Untouched faces:
      intro f hf
      have hf0 : ¬ M.SameFace (r 0) f := hf 0
      have hft : ∀ j : Fin k, ¬ M1.SameFace (r_tl j) (emb1 f) := fun j h =>
        hf j.succ (((h1_unt _ (hne0 j)).2.2.1 f).mp h)
      have h2f := h2_unt (emb1 f) hft
      have h1f := h1_unt f hf0
      refine ⟨fun j => ?_, fun g => (h2f.2.1 (emb1 g)).trans (h1f.2.2.1 g), fun z hz => ?_,
        h2f.2.2.2.1.trans h1f.2.2.2.1, fun hSf => h2f.2.2.2.2.1 (h1f.2.2.2.2.1 hSf),
        fun ps happ => h2f.2.2.2.2.2 ps (h1f.2.2.2.2.2 ps happ)⟩
      · refine Fin.cases ?_ (fun j' => h2f.1 j') j
        exact ⟨fun h => h1f.2.1 ((h2f.2.1 _).mp h.symm).symm,
               fun h => h1f.1 ((h2f.2.1 _).mp h.symm).symm⟩
      · obtain ⟨w1, rfl, hw1⟩ := h2f.2.2.1 z hz
        rcases h1_allz w1 with ⟨w, rfl, _⟩ | hB | hA
        · exact ⟨w, rfl, (h1f.2.2.1 w).mp hw1⟩
        · exact (h1f.1 (hB.trans hw1.symm)).elim
        · exact (h1f.2.1 (hA.trans hw1.symm)).elim
    · -- Pairwise disjoint `refs` faces:
      intro j₁ j₂
      refine Fin.cases ?_ (fun j₁' => ?_) j₁ <;> refine Fin.cases ?_ (fun j₂' => ?_) j₂ <;> intro hne
      · exact (hne rfl).elim
      · have hA := (h2_unt ref0.faceA href0A_unt).1 j₂'
        have hB := (h2_unt ref0.faceB href0B_unt).1 j₂'
        exact ⟨fun h => hA.1 h.symm, fun h => hA.2 h.symm, fun h => hB.1 h.symm, fun h => hB.2 h.symm⟩
      · have hA := (h2_unt ref0.faceA href0A_unt).1 j₁'
        have hB := (h2_unt ref0.faceB href0B_unt).1 j₁'
        exact ⟨hA.1, hB.1, hA.2, hB.2⟩
      · exact h2_refs_disj j₁' j₂' (fun e => hne (congrArg Fin.succ e))
    · -- `SameFaceSide` transfer:
      intro Γ hΓ_r
      let Γ1 : List (Fin M1.F) := Γ.map fun c => if c = r 0 then ch0 else emb1 c
      have hΓ1_r : ∀ j : Fin k, ∀ c ∈ Γ1, M1.SameEdge c (r_tl j) → c = r_tl j := by
        intro j c hc hsec
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        split_ifs at hsec ⊢ with h0
        · exact (h1_ch_new _ hsec).elim
        · have heq := hΓ_r j.succ c0 hc0 ((h1_se c0 (r j.succ)).mp hsec)
          exact congrArg emb1 heq
      have hΓ'_eq : (Γ.map fun c => if h : ∃ j : Fin (k + 1), c = r j then ch h.choose else emb c) =
          (Γ1.map fun c => if h : ∃ j : Fin k, c = r_tl j then ch_tl h.choose else emb2 c) := by
        dsimp only [Γ1]; rw [List.map_map]
        apply List.map_congr_left
        intro c _
        dsimp only [Function.comp_apply]
        by_cases hc0 : c = r 0
        · have hex : ∃ j : Fin (k + 1), c = r j := ⟨0, hc0⟩
          have hch : hex.choose = 0 := by
            by_contra hne
            exact hdisj hex.choose 0 hne ((hex.choose_spec.symm.trans hc0) ▸ M.toMap.sameFace_refl _)
          have hnot_tl : ¬ ∃ j : Fin k, ch0 = r_tl j := fun ⟨j, hj⟩ =>
            h1_ch_new (r j.succ) (hj ▸ M1.toMap.sameEdge_refl _)
          rw [dif_pos hex, if_pos hc0, dif_neg hnot_tl, hch]; rfl
        · rw [if_neg hc0]
          by_cases hext : ∃ j : Fin k, emb1 c = r_tl j
          · obtain ⟨j, hj⟩ := hext
            have hcj : c = r j.succ := h1_emb_inj hj
            have hex : ∃ j' : Fin (k + 1), c = r j' := ⟨j.succ, hcj⟩
            have hch : hex.choose = j.succ := by
              by_contra hne
              exact hdisj hex.choose j.succ hne ((hex.choose_spec.symm.trans hcj) ▸ M.toMap.sameFace_refl _)
            have hch2 : (⟨j, hj⟩ : ∃ j : Fin k, emb1 c = r_tl j).choose = j := by
              by_contra hne
              have hj2 := h1_emb_inj (Exists.choose_spec (⟨j, hj⟩ : ∃ j : Fin k, emb1 c = r_tl j))
              exact hdisj (Exists.choose (⟨j, hj⟩ : ∃ j : Fin k, emb1 c = r_tl j)).succ j.succ
                (fun e => hne (Fin.succ_inj.mp e)) ((hj2.symm.trans hcj) ▸ M.toMap.sameFace_refl _)
            rw [dif_pos hex, dif_pos ⟨j, hj⟩, hch, hch2]; rfl
          · have hnot : ¬ ∃ j : Fin (k + 1), c = r j := by
              rintro ⟨j, hcj⟩
              refine Fin.cases ?_ (fun j' => ?_) j hcj
              · intro h; exact hc0 h
              · intro h; exact hext ⟨j', congrArg emb1 h⟩
            rw [dif_neg hnot, dif_neg hext]
      rw [hΓ'_eq]
      have hs1 := cc_addTwoGon_sameFaceSide hM hM1 (hS 0) (hfl2 0) h1_t0 h1_t2 h1_se h1_ch_new
        (fun f hnf => ⟨(h1_unt f hnf).1, (h1_unt f hnf).2.1, (h1_unt f hnf).2.2.1⟩)
        h1_not_sf h1_chA h1_chB h1_twogon h1_allz h1_emb_or_ch (hΓ_r 0)
      have hs2 := h2_sfs Γ1 hΓ1_r
      have hne_r0_of_nsf : ∀ u : Fin M.F, ¬ M.SameFace (r 0) u → u ≠ r 0 ∧ u ≠ M.t0 (r 0) := fun u hnu =>
        ⟨fun h => hnu (h ▸ M.toMap.sameFace_refl _), fun h => hnu (h ▸ M.toMap.sameFace_t0 _)⟩
      have hunt1_of_all : ∀ u : Fin M.F, (∀ j : Fin (k + 1), ¬ M.SameFace (r j) u) →
          ∀ j : Fin k, ¬ M1.SameFace (r_tl j) (emb1 u) := fun u hu j h =>
        hu j.succ (((h1_unt _ (hne0 j)).2.2.1 u).mp h)
      refine ⟨fun u v hu hv => ?_, fun j v hv => ?_⟩
      · exact (hs2.1 (emb1 u) (emb1 v) (hunt1_of_all u hu) (hunt1_of_all v hv)).trans
          (hs1.1 u v (hne_r0_of_nsf u (hu 0)).1 (hne_r0_of_nsf u (hu 0)).2
            (hne_r0_of_nsf v (hv 0)).1 (hne_r0_of_nsf v (hv 0)).2)
      · have hv0 := hne_r0_of_nsf v (hv 0)
        have hvt := hunt1_of_all v hv
        refine Fin.cases ?_ (fun j' => ?_) j
        · refine ⟨?_, ?_, ?_⟩
          · exact (hs2.1 ref0.faceA (emb1 v) href0A_unt hvt).trans (hs1.2.2.1 v hv0.1 hv0.2)
          · exact (hs2.1 ref0.faceB (emb1 v) href0B_unt hvt).trans (hs1.2.2.2 v hv0.1 hv0.2)
          · have hsf : M'.SameFace (emb2 ch0) (emb2 ref0.faceA) :=
              ((h2_unt ref0.faceA href0A_unt).2.1 ch0).mpr h1_chA |>.symm
            exact (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ f => Or.inl f
        · have hne_j' := hne_r0_of_nsf (r j'.succ) (hne0 j')
          have hmem_iff : r_tl j' ∈ Γ1 ↔ r j'.succ ∈ Γ := by
            constructor
            · intro h; obtain ⟨c, hc, heq⟩ := List.mem_map.mp h
              split_ifs at heq with h0
              · exact (h1_ch_new (r j'.succ) (heq ▸ M1.toMap.sameEdge_refl (r_tl j'))).elim
              · exact (h1_emb_inj heq) ▸ hc
            · intro h; exact List.mem_map.mpr ⟨r j'.succ, h, by simp [hne_j'.1, r_tl]⟩
          have ht2_j' : M.t2 (r j'.succ) ≠ r 0 ∧ M.t2 (r j'.succ) ≠ M.t0 (r 0) :=
            ⟨fun h => hse_disj 0 j'.succ (Fin.succ_ne_zero j').symm
                (h ▸ (M.toMap.sameEdge_t2 (r j'.succ)).symm),
             fun h => hse_disj 0 j'.succ (Fin.succ_ne_zero j').symm
                ((M.toMap.sameEdge_t0 (r 0)).trans (h ▸ (M.toMap.sameEdge_t2 (r j'.succ)).symm))⟩
          have h2j := hs2.2 j' (emb1 v) hvt
          refine ⟨h2j.1.trans (hs1.1 _ v hne_j'.1 hne_j'.2 hv0.1 hv0.2), ?_, h2j.2.2⟩
          change M'.SameFaceSide _ (refs_tl j').faceB (emb2 (emb1 v)) ↔ _
          simp only [h2j.2.1, hmem_iff]
          split_ifs with hmem
          · rw [h1_t2]; exact hs1.1 _ v ht2_j'.1 ht2_j'.2 hv0.1 hv0.2
          · exact hs1.1 _ v hne_j'.1 hne_j'.2 hv0.1 hv0.2

end TwoGonList

/-! ## 2. Unconditional edge preservation for `fm.embX` and `fm.embY` -/

section FlipEdgePres

/-- On a simple face `f` with `Nodup` labels `L` (`3 ≤ L.length`), two flags on `f` with identical
`lab` and `lab ∘ t0` are equal. -/
private lemma cc_simpleFace_eq_of_labs {M : NodeMap} (hM : M.IsValid) {f : Fin M.F}
    {L : List ℕ} (hlabs : M.faceLabs f = L.map some) (hnd : L.Nodup) (hL3 : 3 ≤ L.length)
    {x y : Fin M.F} (hx : M.SameFace f x) (hy : M.SameFace f y)
    (hl1 : M.lab x = M.lab y) (hl2 : M.lab (M.t0 x) = M.lab (M.t0 y)) : x = y := by
  obtain ⟨j₁, hj1, hc1⟩ := cc_simpleFace_flag_cases hM hlabs hx
  obtain ⟨j₂, hj2, hc2⟩ := cc_simpleFace_flag_cases hM hlabs hy
  have hinj : ∀ a b, (ha : a < L.length) → (hb : b < L.length) → L[a]'ha = L[b]'hb → a = b :=
    fun a b ha hb h => (hnd.getElem_inj_iff).mp h
  have hmod_ne : ∀ (j₁ j₂ : ℕ), j₁ < L.length → j₂ < L.length →
      j₁ = (j₂ + 1) % L.length → (j₁ + 1) % L.length = j₂ → False := by
    intro a b ha hb h1 h2
    by_cases ca : a + 1 < L.length <;> by_cases cb : b + 1 < L.length
    · rw [Nat.mod_eq_of_lt ca] at h2; rw [Nat.mod_eq_of_lt cb] at h1; omega
    · rw [Nat.mod_eq_of_lt ca] at h2; rw [show b + 1 = L.length by omega, Nat.mod_self] at h1; omega
    · rw [show a + 1 = L.length by omega, Nat.mod_self] at h2; rw [Nat.mod_eq_of_lt cb] at h1; omega
    · rw [show a + 1 = L.length by omega, Nat.mod_self] at h2; rw [show b + 1 = L.length by omega, Nat.mod_self] at h1; omega
  rcases hc1 with ⟨rfl, h1a, h1b⟩ | ⟨rfl, h1a, h1b⟩ <;>
  rcases hc2 with ⟨rfl, h2a, h2b⟩ | ⟨rfl, h2a, h2b⟩
  · have e1 := hinj j₁ j₂ hj1 hj2 (Option.some.inj (h1a.symm.trans (hl1.trans h2a)))
    subst e1; rfl
  · have e1 := hinj j₁ ((j₂ + 1) % L.length) hj1 (Nat.mod_lt _ (by omega))
      (Option.some.inj (h1a.symm.trans (hl1.trans h2a)))
    have e2 := hinj ((j₁ + 1) % L.length) j₂ (Nat.mod_lt _ (by omega)) hj2
      (Option.some.inj (h1b.symm.trans (hl2.trans h2b)))
    exact (hmod_ne j₁ j₂ hj1 hj2 e1 e2).elim
  · have e1 := hinj ((j₁ + 1) % L.length) j₂ (Nat.mod_lt _ (by omega)) hj2
      (Option.some.inj (h1a.symm.trans (hl1.trans h2a)))
    have e2 := hinj j₁ ((j₂ + 1) % L.length) hj1 (Nat.mod_lt _ (by omega))
      (Option.some.inj (h1b.symm.trans (hl2.trans h2b)))
    exact (hmod_ne j₁ j₂ hj1 hj2 e2 e1).elim
  · have e1 := hinj j₁ j₂ hj1 hj2 (Option.some.inj (h1b.symm.trans (hl2.trans h2b)))
    subst e1; rfl

/-- Boundary `t2`-opposites of `fm.embX` never land back inside `fm.embX`, giving unconditional
`SameEdge` preservation on `fm.embX`. -/
private lemma cc_embX_bdry_and_se {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY) :
    (∀ a ha, (ccMRecX ctx).SameFace (ccBX ctx) ((ccMRecX ctx).t2 a) →
      ∀ a' ha', fm.M_flip.t2 (fm.embX a ha) ≠ fm.embX a' ha') ∧
    (∀ a ha b hb, fm.M_flip.SameEdge (fm.embX a ha) (fm.embX b hb) ↔ (ccMRecX ctx).SameEdge a b) := by
  let MX := ccMRecX ctx; let bX := ccBX ctx
  have hMX_val : MX.IsValid := NodeMap.splitSide_isValid ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle
  let bdryX : List ℕ :=
    [ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse
  have hnd_bX : bdryX.Nodup := (cc_bdryXY_nodup ctx).1
  have hL3_bX : 3 ≤ bdryX.length := by dsimp only [bdryX]; simp; omega
  have hlabs_bX : MX.faceLabs bX = bdryX.map some := by
    have hfl : MX.faceLength bX = ctx.Γ_RecX.length :=
      Map.splitSide_bdryFace_length (side := ctx.side_X) ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle
    have h1 : MX.faceLabs bX = ctx.Γ_RecX.map ctx.rim.M_rim.lab := by
      apply List.ext_getElem (by simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn]; exact hfl)
      intro k hk1 _
      have hk : k < ctx.Γ_RecX.length := by
        simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn] at hk1; exact hfl ▸ hk1
      simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn]
      change ctx.rim.M_rim.lab (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
        (MX.faceStep^[k] bX)) = ctx.rim.M_rim.lab (ctx.Γ_RecX[k]'hk)
      rw [show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (MX.faceStep^[k] bX) =
          ctx.rim.M_rim.t2 (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X ⟨k % ctx.Γ_RecX.length, Nat.mod_lt _ ctx.hΓX_cycle.1⟩)
        from Map.splitSide_bdryFace_iterate ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle k]
      have hmod : (⟨k % ctx.Γ_RecX.length, Nat.mod_lt _ ctx.hΓX_cycle.1⟩ : Fin ctx.Γ_RecX.length) = ⟨k, hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk)
      rw [hmod]
      have hsv : ctx.rim.M_rim.toMap.SameVertex (ctx.Γ_RecX[k]'hk) (ctx.rim.M_rim.t2 (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X ⟨k, hk⟩)) := by
        have h1 : ctx.rim.M_rim.toMap.SameVertex (ctx.Γ_RecX[k]'hk) (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X ⟨k, hk⟩) := by
          unfold normCycleFlag; split_ifs; exact ctx.rim.M_rim.toMap.sameVertex_refl _; exact ctx.rim.M_rim.toMap.sameVertex_t2 _
        exact h1.trans (ctx.rim.M_rim.toMap.sameVertex_t2 _)
      exact (ctx.rim.hMr_val.lab_eq_of_sameVertex hsv).symm
    exact h1.trans ctx.hΓX_labs
  have hbdry : ∀ a ha, MX.SameFace bX (MX.t2 a) → ∀ a' ha', fm.M_flip.t2 (fm.embX a ha) ≠ fm.embX a' ha' := by
    intro a ha ha2 a' ha' heq
    have ha_t0 : ¬ MX.SameFace bX (MX.t0 a) := fun s => ha (s.trans (MX.toMap.sameFace_t0 a).symm)
    have ha'_t0 : ¬ MX.SameFace bX (MX.t0 a') := fun s => ha' (s.trans (MX.toMap.sameFace_t0 a').symm)
    by_cases ha'2 : MX.SameFace bX (MX.t2 a')
    · have hl1 : MX.lab (MX.t2 a) = MX.lab (MX.t2 a') := by
        rw [(hMX_val.2.1 a).2, (hMX_val.2.1 a').2, ← fm.hembX_lab a ha, ← fm.hembX_lab a' ha', ← heq]
        exact (fm.hMf_val.2.1 _).2.symm
      have hl2 : MX.lab (MX.t0 (MX.t2 a)) = MX.lab (MX.t0 (MX.t2 a')) := by
        rw [hMX_val.1.t0_t2, hMX_val.1.t0_t2, (hMX_val.2.1 _).2, (hMX_val.2.1 _).2,
          ← fm.hembX_lab _ ha_t0, ← fm.hembX_lab _ ha'_t0, ← fm.hembX_t0 a ha, ← fm.hembX_t0 a' ha', ← heq,
          fm.hMf_val.1.t0_t2]
        exact (fm.hMf_val.2.1 _).2.symm
      have hteq : MX.t2 a = MX.t2 a' := cc_simpleFace_eq_of_labs hMX_val hlabs_bX hnd_bX hL3_bX ha2 ha'2 hl1 hl2
      have haeq : a = a' := by have := congrArg MX.t2 hteq; rwa [hMX_val.1.t2_t2, hMX_val.1.t2_t2] at this
      subst haeq; exact fm.hMf_val.1.t2_ne _ heq
    · have h2 : fm.embX a ha = fm.embX (MX.t2 a') ha'2 := by
        have := congrArg fm.M_flip.t2 heq
        rw [fm.hMf_val.1.t2_t2, fm.hembX_t2_int a' ha' ha'2] at this; exact this
      have hse := (fm.hembX_se_int (MX.t2 a') ha'2 a ha (by rw [hMX_val.1.t2_t2]; exact ha')).mp
        (h2.symm ▸ fm.M_flip.toMap.sameEdge_refl _)
      rcases (MX.toMap.sameEdge_iff hMX_val.1).mp hse with h | h | h | h
      · exact ha' (by rw [← hMX_val.1.t2_t2 a', ← h]; exact ha2)
      · exact ha' (by
          have ht : a' = MX.t0 (MX.t2 a) := by
            have h1 := congrArg MX.t2 h
            rw [← hMX_val.1.t0_t2, hMX_val.1.t2_t2] at h1
            have h2 := congrArg MX.t0 h1
            rw [hMX_val.1.t0_t0] at h2
            exact h2.symm
          rw [ht]; exact ha2.trans (MX.toMap.sameFace_t0 _))
      · rw [hMX_val.1.t2_t2] at h; subst h; exact fm.hMf_val.1.t2_ne _ heq
      · rw [hMX_val.1.t2_t2] at h
        have ha'_eq : a' = MX.t0 a := (hMX_val.1.t0_t0 a').symm.trans (congrArg MX.t0 h).symm
        have hsub : ∀ u v (hu : ¬ MX.SameFace bX u) (hv : ¬ MX.SameFace bX v), u = v → fm.embX u hu = fm.embX v hv := by
          rintro u _ hu hv rfl; rfl
        have h1 : fm.M_flip.t2 (fm.embX a ha) = fm.M_flip.t0 (fm.embX a ha) := by
          rw [heq, fm.hembX_t0 a ha]; exact hsub _ _ ha' ha_t0 ha'_eq
        exact fm.hMf_val.1.t0_t2_ne (fm.embX a ha) (Eq.symm (by rw [h1, fm.hMf_val.1.t0_t0]))
  refine ⟨hbdry, fun a ha b hb => ?_⟩
  have ha_t0 : ¬ MX.SameFace bX (MX.t0 a) := fun s => ha (s.trans (MX.toMap.sameFace_t0 a).symm)
  have hb_t0 : ¬ MX.SameFace bX (MX.t0 b) := fun s => hb (s.trans (MX.toMap.sameFace_t0 b).symm)
  by_cases ha2 : MX.SameFace bX (MX.t2 a)
  · constructor
    · intro hse
      rcases (fm.M_flip.toMap.sameEdge_iff fm.hMf_val.1).mp hse with h | h | h | h
      · by_cases hb2 : MX.SameFace bX (MX.t2 b)
        · have hl1 : MX.lab (MX.t2 a) = MX.lab (MX.t2 b) := by
            rw [(hMX_val.2.1 a).2, (hMX_val.2.1 b).2, ← fm.hembX_lab a ha, ← fm.hembX_lab b hb, h]
          have hl2 : MX.lab (MX.t0 (MX.t2 a)) = MX.lab (MX.t0 (MX.t2 b)) := by
            rw [hMX_val.1.t0_t2, hMX_val.1.t0_t2, (hMX_val.2.1 _).2, (hMX_val.2.1 _).2,
              ← fm.hembX_lab _ ha_t0, ← fm.hembX_lab _ hb_t0, ← fm.hembX_t0 a ha, ← fm.hembX_t0 b hb, h]
          have hteq := cc_simpleFace_eq_of_labs hMX_val hlabs_bX hnd_bX hL3_bX ha2 hb2 hl1 hl2
          have haeq : a = b := by have := congrArg MX.t2 hteq; rwa [hMX_val.1.t2_t2, hMX_val.1.t2_t2] at this
          exact haeq ▸ MX.toMap.sameEdge_refl _
        · exact ((fm.hembX_se_int b hb a ha hb2).mp (h.symm ▸ fm.M_flip.toMap.sameEdge_refl _)).symm
      · rw [fm.hembX_t0 a ha] at h
        have ha2t : MX.SameFace bX (MX.t2 (MX.t0 a)) := by
          rw [← hMX_val.1.t0_t2]; exact ha2.trans (MX.toMap.sameFace_t0 _)
        by_cases hb2 : MX.SameFace bX (MX.t2 b)
        · have hl1 : MX.lab (MX.t2 (MX.t0 a)) = MX.lab (MX.t2 b) := by
            rw [(hMX_val.2.1 _).2, (hMX_val.2.1 b).2, ← fm.hembX_lab _ ha_t0, ← fm.hembX_lab b hb, h.symm]
          have hl2 : MX.lab (MX.t0 (MX.t2 (MX.t0 a))) = MX.lab (MX.t0 (MX.t2 b)) := by
            have ha_t00 : ¬ MX.SameFace bX (MX.t0 (MX.t0 a)) := by rwa [hMX_val.1.t0_t0]
            rw [hMX_val.1.t0_t2, hMX_val.1.t0_t2, (hMX_val.2.1 _).2, (hMX_val.2.1 _).2,
              ← fm.hembX_lab _ ha_t00, ← fm.hembX_lab _ hb_t0, ← fm.hembX_t0 _ ha_t0, ← fm.hembX_t0 b hb, h.symm]
          have hteq := cc_simpleFace_eq_of_labs hMX_val hlabs_bX hnd_bX hL3_bX ha2t hb2 hl1 hl2
          have haeq : MX.t0 a = b := by have := congrArg MX.t2 hteq; rwa [hMX_val.1.t2_t2, hMX_val.1.t2_t2] at this
          exact haeq ▸ MX.toMap.sameEdge_t0 a
        · exact (MX.toMap.sameEdge_t0 a).trans ((fm.hembX_se_int b hb (MX.t0 a) ha_t0 hb2).mp (h ▸ fm.M_flip.toMap.sameEdge_refl _)).symm
      · exact (hbdry a ha ha2 b hb h.symm).elim
      · have h' : fm.M_flip.t2 (fm.embX a ha) = fm.embX (MX.t0 b) hb_t0 := by
          have h1 := congrArg fm.M_flip.t0 h
          rw [fm.hMf_val.1.t0_t0, fm.hembX_t0 b hb] at h1
          exact h1.symm
        exact (hbdry a ha ha2 _ _ h').elim
    · intro hse
      rcases (MX.toMap.sameEdge_iff hMX_val.1).mp hse with h | h | h | h
      · subst h; exact fm.M_flip.toMap.sameEdge_refl _
      · subst h; rw [← fm.hembX_t0 a ha]; exact fm.M_flip.toMap.sameEdge_t0 _
      · exact (hb (h ▸ ha2)).elim
      · exact (hb (h ▸ ha2.trans (MX.toMap.sameFace_t0 _))).elim
  · exact fm.hembX_se_int a ha b hb ha2

/-- Symmetric counterpart of `cc_embX_bdry_and_se` for `fm.embY`. -/
private lemma cc_embY_bdry_and_se {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY) :
    (∀ b hb, (ccMRecY ctx).SameFace (ccBY ctx) ((ccMRecY ctx).t2 b) →
      ∀ b' hb', fm.M_flip.t2 (fm.embY b hb) ≠ fm.embY b' hb') ∧
    (∀ a ha b hb, fm.M_flip.SameEdge (fm.embY a ha) (fm.embY b hb) ↔ (ccMRecY ctx).SameEdge a b) := by
  let MY := ccMRecY ctx; let bY := ccBY ctx
  have hMY_val : MY.IsValid := NodeMap.splitSide_isValid ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle
  let bdryY : List ℕ :=
    [ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse
  have hnd_bY : bdryY.Nodup := (cc_bdryXY_nodup ctx).2
  have hL3_bY : 3 ≤ bdryY.length := by dsimp only [bdryY]; simp; omega
  have hlabs_bY : MY.faceLabs bY = bdryY.map some := by
    have hfl : MY.faceLength bY = ctx.Γ_RecY.length :=
      Map.splitSide_bdryFace_length (side := ctx.side_Y) ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle
    have h1 : MY.faceLabs bY = ctx.Γ_RecY.map ctx.rim.M_rim.lab := by
      apply List.ext_getElem (by simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn]; exact hfl)
      intro k hk1 _
      have hk : k < ctx.Γ_RecY.length := by
        simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn] at hk1; exact hfl ▸ hk1
      simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn]
      change ctx.rim.M_rim.lab (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
        (MY.faceStep^[k] bY)) = ctx.rim.M_rim.lab (ctx.Γ_RecY[k]'hk)
      rw [show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (MY.faceStep^[k] bY) =
          ctx.rim.M_rim.t2 (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y ⟨k % ctx.Γ_RecY.length, Nat.mod_lt _ ctx.hΓY_cycle.1⟩)
        from Map.splitSide_bdryFace_iterate ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle k]
      have hmod : (⟨k % ctx.Γ_RecY.length, Nat.mod_lt _ ctx.hΓY_cycle.1⟩ : Fin ctx.Γ_RecY.length) = ⟨k, hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk)
      rw [hmod]
      have hsv : ctx.rim.M_rim.toMap.SameVertex (ctx.Γ_RecY[k]'hk) (ctx.rim.M_rim.t2 (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y ⟨k, hk⟩)) := by
        have h1 : ctx.rim.M_rim.toMap.SameVertex (ctx.Γ_RecY[k]'hk) (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y ⟨k, hk⟩) := by
          unfold normCycleFlag; split_ifs; exact ctx.rim.M_rim.toMap.sameVertex_refl _; exact ctx.rim.M_rim.toMap.sameVertex_t2 _
        exact h1.trans (ctx.rim.M_rim.toMap.sameVertex_t2 _)
      exact (ctx.rim.hMr_val.lab_eq_of_sameVertex hsv).symm
    exact h1.trans ctx.hΓY_labs
  have hbdry : ∀ a ha, MY.SameFace bY (MY.t2 a) → ∀ a' ha', fm.M_flip.t2 (fm.embY a ha) ≠ fm.embY a' ha' := by
    intro a ha ha2 a' ha' heq
    have ha_t0 : ¬ MY.SameFace bY (MY.t0 a) := fun s => ha (s.trans (MY.toMap.sameFace_t0 a).symm)
    have ha'_t0 : ¬ MY.SameFace bY (MY.t0 a') := fun s => ha' (s.trans (MY.toMap.sameFace_t0 a').symm)
    by_cases ha'2 : MY.SameFace bY (MY.t2 a')
    · have hl1 : MY.lab (MY.t2 a) = MY.lab (MY.t2 a') := by
        rw [(hMY_val.2.1 a).2, (hMY_val.2.1 a').2, ← fm.hembY_lab a ha, ← fm.hembY_lab a' ha', ← heq]
        exact (fm.hMf_val.2.1 _).2.symm
      have hl2 : MY.lab (MY.t0 (MY.t2 a)) = MY.lab (MY.t0 (MY.t2 a')) := by
        rw [hMY_val.1.t0_t2, hMY_val.1.t0_t2, (hMY_val.2.1 _).2, (hMY_val.2.1 _).2,
          ← fm.hembY_lab _ ha_t0, ← fm.hembY_lab _ ha'_t0, ← fm.hembY_t0 a ha, ← fm.hembY_t0 a' ha', ← heq,
          fm.hMf_val.1.t0_t2]
        exact (fm.hMf_val.2.1 _).2.symm
      have hteq : MY.t2 a = MY.t2 a' := cc_simpleFace_eq_of_labs hMY_val hlabs_bY hnd_bY hL3_bY ha2 ha'2 hl1 hl2
      have haeq : a = a' := by have := congrArg MY.t2 hteq; rwa [hMY_val.1.t2_t2, hMY_val.1.t2_t2] at this
      subst haeq; exact fm.hMf_val.1.t2_ne _ heq
    · have h2 : fm.embY a ha = fm.embY (MY.t2 a') ha'2 := by
        have := congrArg fm.M_flip.t2 heq
        rw [fm.hMf_val.1.t2_t2, fm.hembY_t2_int a' ha' ha'2] at this; exact this
      have hse := (fm.hembY_se_int (MY.t2 a') ha'2 a ha (by rw [hMY_val.1.t2_t2]; exact ha')).mp
        (h2.symm ▸ fm.M_flip.toMap.sameEdge_refl _)
      rcases (MY.toMap.sameEdge_iff hMY_val.1).mp hse with h | h | h | h
      · exact ha' (by rw [← hMY_val.1.t2_t2 a', ← h]; exact ha2)
      · exact ha' (by
          have ht : a' = MY.t0 (MY.t2 a) := by
            have h1 := congrArg MY.t2 h
            rw [← hMY_val.1.t0_t2, hMY_val.1.t2_t2] at h1
            have h2 := congrArg MY.t0 h1
            rw [hMY_val.1.t0_t0] at h2
            exact h2.symm
          rw [ht]; exact ha2.trans (MY.toMap.sameFace_t0 _))
      · rw [hMY_val.1.t2_t2] at h; subst h; exact fm.hMf_val.1.t2_ne _ heq
      · rw [hMY_val.1.t2_t2] at h
        have ha'_eq : a' = MY.t0 a := (hMY_val.1.t0_t0 a').symm.trans (congrArg MY.t0 h).symm
        have hsub : ∀ u v (hu : ¬ MY.SameFace bY u) (hv : ¬ MY.SameFace bY v), u = v → fm.embY u hu = fm.embY v hv := by
          rintro u _ hu hv rfl; rfl
        have h1 : fm.M_flip.t2 (fm.embY a ha) = fm.M_flip.t0 (fm.embY a ha) := by
          rw [heq, fm.hembY_t0 a ha]; exact hsub _ _ ha' ha_t0 ha'_eq
        exact fm.hMf_val.1.t0_t2_ne (fm.embY a ha) (Eq.symm (by rw [h1, fm.hMf_val.1.t0_t0]))
  refine ⟨hbdry, fun a ha b hb => ?_⟩
  have ha_t0 : ¬ MY.SameFace bY (MY.t0 a) := fun s => ha (s.trans (MY.toMap.sameFace_t0 a).symm)
  have hb_t0 : ¬ MY.SameFace bY (MY.t0 b) := fun s => hb (s.trans (MY.toMap.sameFace_t0 b).symm)
  by_cases ha2 : MY.SameFace bY (MY.t2 a)
  · constructor
    · intro hse
      rcases (fm.M_flip.toMap.sameEdge_iff fm.hMf_val.1).mp hse with h | h | h | h
      · by_cases hb2 : MY.SameFace bY (MY.t2 b)
        · have hl1 : MY.lab (MY.t2 a) = MY.lab (MY.t2 b) := by
            rw [(hMY_val.2.1 a).2, (hMY_val.2.1 b).2, ← fm.hembY_lab a ha, ← fm.hembY_lab b hb, h]
          have hl2 : MY.lab (MY.t0 (MY.t2 a)) = MY.lab (MY.t0 (MY.t2 b)) := by
            rw [hMY_val.1.t0_t2, hMY_val.1.t0_t2, (hMY_val.2.1 _).2, (hMY_val.2.1 _).2,
              ← fm.hembY_lab _ ha_t0, ← fm.hembY_lab _ hb_t0, ← fm.hembY_t0 a ha, ← fm.hembY_t0 b hb, h]
          have hteq := cc_simpleFace_eq_of_labs hMY_val hlabs_bY hnd_bY hL3_bY ha2 hb2 hl1 hl2
          have haeq : a = b := by have := congrArg MY.t2 hteq; rwa [hMY_val.1.t2_t2, hMY_val.1.t2_t2] at this
          exact haeq ▸ MY.toMap.sameEdge_refl _
        · exact ((fm.hembY_se_int b hb a ha hb2).mp (h.symm ▸ fm.M_flip.toMap.sameEdge_refl _)).symm
      · rw [fm.hembY_t0 a ha] at h
        have ha2t : MY.SameFace bY (MY.t2 (MY.t0 a)) := by
          rw [← hMY_val.1.t0_t2]; exact ha2.trans (MY.toMap.sameFace_t0 _)
        by_cases hb2 : MY.SameFace bY (MY.t2 b)
        · have hl1 : MY.lab (MY.t2 (MY.t0 a)) = MY.lab (MY.t2 b) := by
            rw [(hMY_val.2.1 _).2, (hMY_val.2.1 b).2, ← fm.hembY_lab _ ha_t0, ← fm.hembY_lab b hb, h.symm]
          have hl2 : MY.lab (MY.t0 (MY.t2 (MY.t0 a))) = MY.lab (MY.t0 (MY.t2 b)) := by
            have ha_t00 : ¬ MY.SameFace bY (MY.t0 (MY.t0 a)) := by rwa [hMY_val.1.t0_t0]
            rw [hMY_val.1.t0_t2, hMY_val.1.t0_t2, (hMY_val.2.1 _).2, (hMY_val.2.1 _).2,
              ← fm.hembY_lab _ ha_t00, ← fm.hembY_lab _ hb_t0, ← fm.hembY_t0 _ ha_t0, ← fm.hembY_t0 b hb, h.symm]
          have hteq := cc_simpleFace_eq_of_labs hMY_val hlabs_bY hnd_bY hL3_bY ha2t hb2 hl1 hl2
          have haeq : MY.t0 a = b := by have := congrArg MY.t2 hteq; rwa [hMY_val.1.t2_t2, hMY_val.1.t2_t2] at this
          exact haeq ▸ MY.toMap.sameEdge_t0 a
        · exact (MY.toMap.sameEdge_t0 a).trans ((fm.hembY_se_int b hb (MY.t0 a) ha_t0 hb2).mp (h ▸ fm.M_flip.toMap.sameEdge_refl _)).symm
      · exact (hbdry a ha ha2 b hb h.symm).elim
      · have h' : fm.M_flip.t2 (fm.embY a ha) = fm.embY (MY.t0 b) hb_t0 := by
          have h1 := congrArg fm.M_flip.t0 h
          rw [fm.hMf_val.1.t0_t0, fm.hembY_t0 b hb] at h1
          exact h1.symm
        exact (hbdry a ha ha2 _ _ h').elim
    · intro hse
      rcases (MY.toMap.sameEdge_iff hMY_val.1).mp hse with h | h | h | h
      · subst h; exact fm.M_flip.toMap.sameEdge_refl _
      · subst h; rw [← fm.hembY_t0 a ha]; exact fm.M_flip.toMap.sameEdge_t0 _
      · exact (hb (h ▸ ha2)).elim
      · exact (hb (h ▸ ha2.trans (MY.toMap.sameFace_t0 _))).elim
  · exact fm.hembY_se_int a ha b hb ha2

/-- `ccMRecX ctx` and `ccMRecY ctx` have disjoint node sets. -/
public lemma cc_recX_recY_nodes_disj {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) :
    ∀ u, (ccMRecX ctx).IsNode u → (ccMRecY ctx).IsNode u → False := by
  let bdryX : List ℕ :=
    [ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse
  let bdryY : List ℕ :=
    [ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse
  have hbdry_disj : ∀ u ∈ bdryX, u ∉ bdryY := by
    have hperm : (bdryX ++ bdryY).Perm
        ([ctx.xXL, ctx.xXR, ctx.yYR, ctx.yYL, ctx.vXL, ctx.vXR, ctx.vYR, ctx.vYL] ++
          ctx.inX ++ ctx.inY ++ ctx.inG0X ++ ctx.inG0Y ++ ctx.inXL ++ ctx.inXR ++ ctx.inYR ++ ctx.inYL) := by
      have h1 : bdryX.Perm ([ctx.xXL, ctx.xXR, ctx.vXL, ctx.vXR] ++ ctx.inX ++ ctx.inG0X ++ ctx.inXL ++ ctx.inXR) := by
        dsimp only [bdryX]
        refine (List.Perm.append_left _ (List.reverse_perm ctx.inX)).trans ?_
        refine (List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_left _ (List.reverse_perm ctx.inXR)))).trans ?_
        rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
      have h2 : bdryY.Perm ([ctx.yYR, ctx.yYL, ctx.vYR, ctx.vYL] ++ ctx.inY ++ ctx.inG0Y ++ ctx.inYR ++ ctx.inYL) := by
        dsimp only [bdryY]
        refine (List.Perm.append_left _ (List.reverse_perm ctx.inY)).trans ?_
        refine (List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_left _ (List.reverse_perm ctx.inYL)))).trans ?_
        rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
      refine (h1.append h2).trans ?_
      rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
    exact fun u huX huY => (List.nodup_append.mp (hperm.nodup_iff.mpr ctx.hall_nodup)).2.2 u huX u huY rfl
  intro u hX hY
  obtain ⟨zX, hzX_in, hzX_lab⟩ := (NodeMap.splitSide_isNode_iff ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle u).mp hX
  obtain ⟨zY, hzY_in, hzY_lab⟩ := (NodeMap.splitSide_isNode_iff ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle u).mp hY
  by_cases huX : u ∈ bdryX
  · have huY_not : u ∉ bdryY := hbdry_disj u huX
    have hzY_side : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y zY :=
      hzY_in.resolve_right fun ⟨c, hc, hse⟩ => by
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩ := ctx.hΓY_step_labs ⟨q, hq⟩
        rcases (ctx.rim.M_rim.toMap.sameEdge_iff ctx.rim.hMr_val.1).mp hse with h | h | h | h
        · exact huY_not (Option.some.inj (hl1.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzY_lab)) ▸ List.getElem_mem h1)
        · exact huY_not (Option.some.inj (hl2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzY_lab)) ▸ List.getElem_mem h2)
        · exact huY_not (Option.some.inj (hl1.symm.trans ((ctx.rim.hMr_val.2.1 _).2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzY_lab))) ▸ List.getElem_mem h1)
        · rw [ctx.rim.hMr_val.1.t0_t2] at h
          exact huY_not (Option.some.inj (hl2.symm.trans ((ctx.rim.hMr_val.2.1 _).2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzY_lab))) ▸ List.getElem_mem h2)
    have hconn := cc_node_sameSide_off_bdry ctx.rim.hMr_val ctx.hΓY_step_labs u zX zY hzX_lab hzY_lab huY_not
    exact ctx.hsides_disj zX hzX_in (Or.inl (Relation.EqvGen.trans _ _ _ hconn hzY_side))
  · have hzX_side : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X zX :=
      hzX_in.resolve_right fun ⟨c, hc, hse⟩ => by
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩ := ctx.hΓX_step_labs ⟨q, hq⟩
        rcases (ctx.rim.M_rim.toMap.sameEdge_iff ctx.rim.hMr_val.1).mp hse with h | h | h | h
        · exact huX (Option.some.inj (hl1.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzX_lab)) ▸ List.getElem_mem h1)
        · exact huX (Option.some.inj (hl2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzX_lab)) ▸ List.getElem_mem h2)
        · exact huX (Option.some.inj (hl1.symm.trans ((ctx.rim.hMr_val.2.1 _).2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzX_lab))) ▸ List.getElem_mem h1)
        · rw [ctx.rim.hMr_val.1.t0_t2] at h
          exact huX (Option.some.inj (hl2.symm.trans ((ctx.rim.hMr_val.2.1 _).2.symm.trans ((congrArg ctx.rim.M_rim.lab h.symm).trans hzX_lab))) ▸ List.getElem_mem h2)
    have hconn := cc_node_sameSide_off_bdry ctx.rim.hMr_val ctx.hΓX_step_labs u zY zX hzY_lab hzX_lab huX
    exact ctx.hsides_disj zY (Or.inl (Relation.EqvGen.trans _ _ _ hconn hzX_side)) hzY_in

/-- No labeled `embX` flag ever shares an edge of `fm.M_flip` with any `embY` flag, because
`ccMRecX ctx` and `ccMRecY ctx` have disjoint node sets. -/
private lemma cc_embX_embY_not_sameEdge {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY)
    {a : Fin (ccMRecX ctx).F} (ha : ¬ (ccMRecX ctx).SameFace (ccBX ctx) a)
    {b : Fin (ccMRecY ctx).F} (hb : ¬ (ccMRecY ctx).SameFace (ccBY ctx) b)
    {u : ℕ} (hlu : (ccMRecX ctx).lab a = some u) :
    ¬ fm.M_flip.SameEdge (fm.embX a ha) (fm.embY b hb) := by
  intro hse
  have hX_u : (ccMRecX ctx).IsNode u := ⟨a, hlu⟩
  have hY_u : (ccMRecY ctx).IsNode u := by
    have hlab_a : fm.M_flip.lab (fm.embX a ha) = some u := (fm.hembX_lab a ha).trans hlu
    have hb_t0 : ¬ (ccMRecY ctx).SameFace (ccBY ctx) ((ccMRecY ctx).t0 b) :=
      fun s => hb (s.trans ((ccMRecY ctx).toMap.sameFace_t0 b).symm)
    rcases (fm.M_flip.toMap.sameEdge_iff fm.hMf_val.1).mp hse.symm with h | h | h | h
    · exact ⟨b, (fm.hembY_lab b hb).symm.trans (h ▸ hlab_a)⟩
    · exact ⟨(ccMRecY ctx).t0 b, (fm.hembY_lab _ hb_t0).symm.trans (by rw [← fm.hembY_t0 b hb, ← h]; exact hlab_a)⟩
    · exact ⟨b, (fm.hembY_lab b hb).symm.trans ((fm.hMf_val.2.1 _).2.symm.trans (h ▸ hlab_a))⟩
    · exact ⟨(ccMRecY ctx).t0 b, (fm.hembY_lab _ hb_t0).symm.trans
        (by rw [← fm.hembY_t0 b hb]; exact (fm.hMf_val.2.1 _).2.symm.trans (by rw [← fm.hMf_val.1.t0_t2, ← h]; exact hlab_a))⟩
  exact cc_recX_recY_nodes_disj ctx u hX_u hY_u

end FlipEdgePres

/-! ## 3. Building the traced flip map `M_tr` (`FlipTracedMapData`) -/

section FlipTracedMap

/-- Unified index type for all non-vortex cells of `R_flip`: retained X-rectangle cells, retained
Y-rectangle cells, 16 left rung cells, and 16 right rung cells. -/
public inductive FlipOrdIdx {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) where
  | inX (i : Fin R.cells.length) (hi : inRecX ctx i)
  | inY (i : Fin R.cells.length) (hi : inRecY ctx i)
  | rungL (j : Fin 16)
  | rungR (j : Fin 16)

/-- Terminal list of an non-vortex cell of `R_flip`. -/
@[expose] public def FlipOrdIdx.ports {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx) : FlipOrdIdx ctx → List ℕ
  | .inX i _ => R.cells[i].ports
  | .inY i _ => R.cells[i].ports
  | .rungL j => [dY.vL ⟨15 - j.1, by omega⟩, dX.uL ⟨15 - j.1, by omega⟩]
  | .rungR j => [dX.uR ⟨15 - j.1, by omega⟩, dY.vR ⟨15 - j.1, by omega⟩]

/-- Bundled traced flip-cylinder map `M_tr` extending `fm.M_flip` with all non-vortex cell
refinements (`inRecX`, `inRecY`, and the 32 rung cells) and exact 16-cycle `SameFaceSide`
transfer. -/
public structure FlipTracedMapData {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY) where
  M_tr : NodeMap
  hMtr_val : M_tr.IsValid
  hMtr_chi : M_tr.eulerChar = 2
  emb : Fin fm.M_flip.F → Fin M_tr.F
  hnode_iff : ∀ u, M_tr.IsNode u ↔ fm.M_flip.IsNode u
  hlab : ∀ z, M_tr.lab (emb z) = fm.M_flip.lab z
  ht0 : ∀ z, M_tr.t0 (emb z) = emb (fm.M_flip.t0 z)
  ht2 : ∀ z, M_tr.t2 (emb z) = emb (fm.M_flip.t2 z)
  hse : ∀ u v, M_tr.SameEdge (emb u) (emb v) ↔ fm.M_flip.SameEdge u v
  f_out_tr : Fin M_tr.F
  f_ctr_tr : Fin M_tr.F
  hf_out_eq : f_out_tr = emb fm.f_out
  hf_ctr_eq : f_ctr_tr = emb fm.f_center
  hf_out_app : M_tr.AppearsAround f_out_tr ([ctx.xXL] ++ ctx.inX ++ [ctx.xXR, ctx.yYR] ++ ctx.inY ++ [ctx.yYL])
  hf_ctr_app : M_tr.AppearsAround f_ctr_tr ([ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse)
  hout_ne_ctr : ¬ M_tr.SameFace f_out_tr f_ctr_tr
  chL : Fin 16 → Fin M_tr.F
  chR : Fin 16 → Fin M_tr.F
  ref : ∀ idx : FlipOrdIdx ctx, CellRefinement M_tr ⟨idx.ports dX dY, [], [], 0⟩
  hchL_eq : ∀ j : Fin 16,
    (ref (.rungL j)).chord (dY.vL ⟨15 - j.1, by omega⟩) (dX.uL ⟨15 - j.1, by omega⟩) = chL j
  hchR_eq : ∀ j : Fin 16,
    (ref (.rungR j)).chord (dX.uR ⟨15 - j.1, by omega⟩) (dY.vR ⟨15 - j.1, by omega⟩) = chR j
  href_ne_oc : ∀ idx : FlipOrdIdx ctx,
    ¬ M_tr.SameFace (ref idx).faceA f_out_tr ∧ ¬ M_tr.SameFace (ref idx).faceB f_out_tr ∧
    ¬ M_tr.SameFace (ref idx).faceA f_ctr_tr ∧ ¬ M_tr.SameFace (ref idx).faceB f_ctr_tr
  href_disj : ∀ idx₁ idx₂ : FlipOrdIdx ctx, idx₁ ≠ idx₂ →
    ¬ M_tr.SameFace (ref idx₁).faceA (ref idx₂).faceA ∧
    ¬ M_tr.SameFace (ref idx₁).faceA (ref idx₂).faceB ∧
    ¬ M_tr.SameFace (ref idx₁).faceB (ref idx₂).faceA ∧
    ¬ M_tr.SameFace (ref idx₁).faceB (ref idx₂).faceB
  hch_disj : ∀ idx₁ idx₂ : FlipOrdIdx ctx, idx₁ ≠ idx₂ →
    ∀ a ∈ idx₁.ports dX dY, ∀ b ∈ idx₁.ports dX dY, a ≠ b →
    ∀ a' ∈ idx₂.ports dX dY, ∀ b' ∈ idx₂.ports dX dY, a' ≠ b' →
      ¬ M_tr.SameEdge ((ref idx₁).chord a b) ((ref idx₂).chord a' b')
  Γ_tr : Fin 16 → List (Fin M_tr.F)
  hΓ_tr_eq : ∀ m : Fin 16,
    Γ_tr m =
      List.ofFn (fun k : Fin (dX.Φ_AX m).length =>
        emb (fm.embX ((dX.Φ_AX m)[k.1]'k.2) (dX.hΦ_off_b m _ (List.getElem_mem k.2)).1)) ++
      [chR ⟨15 - m.1, by omega⟩] ++
      List.ofFn (fun k : Fin (dY.Φ_AY m).length =>
        emb (fm.embY ((dY.Φ_AY m)[k.1]'k.2) (dY.hΦ_off_b m _ (List.getElem_mem k.2)).1)) ++
      [chL ⟨15 - m.1, by omega⟩]
  hΓ_tr_chordX : ∀ (m : Fin 16) (k : ℕ) (hk : k < (dX.Φ_AX m).length)
      (hkT : k < (dX.Φ_AX_T m).length) (hk1 : k < (dX.nds_AX m).length) (hk2 : k + 1 < (dX.nds_AX m).length)
      (i : Fin R.cells.length) (hi : inRecX ctx i),
      (dX.Φ_AX_T m)[k]'hkT = (T.cellData i hi.1).chord ((dX.nds_AX m)[k]'hk1) ((dX.nds_AX m)[k + 1]'hk2) →
      (dX.nds_AX m)[k]'hk1 ∈ R.cells[i].ports → (dX.nds_AX m)[k + 1]'hk2 ∈ R.cells[i].ports →
      (ref (.inX i hi)).chord ((dX.nds_AX m)[k]'hk1) ((dX.nds_AX m)[k + 1]'hk2) =
        emb (fm.embX ((dX.Φ_AX m)[k]'hk) (dX.hΦ_off_b m _ (List.getElem_mem hk)).1)
  hΓ_tr_chordY : ∀ (m : Fin 16) (k : ℕ) (hk : k < (dY.Φ_AY m).length)
      (hkT : k < (dY.Φ_AY_T m).length) (hk1 : k < (dY.nds_AY m).length) (hk2 : k + 1 < (dY.nds_AY m).length)
      (i : Fin R.cells.length) (hi : inRecY ctx i),
      (dY.Φ_AY_T m)[k]'hkT = (T.cellData i hi.1).chord ((dY.nds_AY m)[k]'hk1) ((dY.nds_AY m)[k + 1]'hk2) →
      (dY.nds_AY m)[k]'hk1 ∈ R.cells[i].ports → (dY.nds_AY m)[k + 1]'hk2 ∈ R.cells[i].ports →
      (ref (.inY i hi)).chord ((dY.nds_AY m)[k]'hk1) ((dY.nds_AY m)[k + 1]'hk2) =
        emb (fm.embY ((dY.Φ_AY m)[k]'hk) (dY.hΦ_off_b m _ (List.getElem_mem hk)).1)
  hΓ_tr_sep : ∀ m : Fin 16, ¬ M_tr.SameFaceSide (Γ_tr m) f_ctr_tr f_out_tr
  hΓ_tr_nested : ∀ m₁ m₂ : Fin 16, m₁ < m₂ → ∀ c ∈ Γ_tr m₁, M_tr.SameFaceSide (Γ_tr m₂) c f_ctr_tr
  hΓ_tr_X_disk : ∀ (m : Fin 16) (i : Fin R.cells.length) (hi : inRecX ctx i),
    M_tr.SameFaceSide (Γ_tr m) (if arcChoice i then (ref (.inX i hi)).faceB else (ref (.inX i hi)).faceA) f_ctr_tr ↔
      dX.InDiskX m (ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
        (ctx.rim.embR (T.shrunkFace arcChoice i)) (Or.inl hi.2))
  hΓ_tr_Y_disk : ∀ (m : Fin 16) (i : Fin R.cells.length) (hi : inRecY ctx i),
    M_tr.SameFaceSide (Γ_tr m) (if arcChoice i then (ref (.inY i hi)).faceB else (ref (.inY i hi)).faceA) f_ctr_tr ↔
      dY.InDiskY m (ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
        (ctx.rim.embR (T.shrunkFace arcChoice i)) (Or.inl hi.2))
  hΓ_tr_L_disk : ∀ (m : Fin 16) (j : Fin 16), M_tr.SameFaceSide (Γ_tr m) (ref (.rungL j)).faceA f_ctr_tr ↔ 15 - m.1 < j.1
  hΓ_tr_R_disk : ∀ (m : Fin 16) (j : Fin 16), M_tr.SameFaceSide (Γ_tr m) (ref (.rungR j)).faceA f_ctr_tr ↔ 15 - m.1 < j.1

/-- If `M.faceLabs f = L.map some`, then `L` appears in order around face `f`. -/
private lemma cc_appearsAround_of_faceLabs {M : NodeMap} {f : Fin M.F} {L : List ℕ}
    (h : M.faceLabs f = L.map some) : M.AppearsAround f L := by
  have hlen : M.faceLength f = L.length := by
    have := congrArg List.length h
    simpa [NodeMap.faceLabs, Map.faceFlags] using this
  refine ⟨f, M.toMap.sameFace_refl f, fun i => i.1, fun _ _ hij => hij, fun i => by dsimp only; have := i.2; omega, fun i => ?_⟩
  have hget := congrArg (fun l => l[i.1]?) h
  have hiL : i.1 < L.length := i.2
  have hiF : i.1 < M.faceLength f := by omega
  simpa [NodeMap.faceLabs, Map.faceFlags, hiL, hiF] using hget

private noncomputable def cc_toMX {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (z : Fin T.map.F)
    (hz : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR z)) :
    Fin (ccMRecX ctx).F :=
  ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
    (ctx.rim.embR z) (Or.inl hz)

private noncomputable def cc_toMY {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (z : Fin T.map.F)
    (hz : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR z)) :
    Fin (ccMRecY ctx).F :=
  ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
    (ctx.rim.embR z) (Or.inl hz)

private lemma cc_toMX_off {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (z : Fin T.map.F) (hz : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR z)) :
    ¬ (ccMRecX ctx).SameFace (ccBX ctx) (cc_toMX ctx z hz) := fun h =>
  ((Map.splitSide_bdryFace_iff ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle _).mp h)
    (by dsimp only [cc_toMX]; rw [Map.splitOut_splitIn]; exact hz)

private lemma cc_toMY_off {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (z : Fin T.map.F) (hz : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR z)) :
    ¬ (ccMRecY ctx).SameFace (ccBY ctx) (cc_toMY ctx z hz) := fun h =>
  ((Map.splitSide_bdryFace_iff ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle _).mp h)
    (by dsimp only [cc_toMY]; rw [Map.splitOut_splitIn]; exact hz)

private noncomputable def cc_toFlipX {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY)
    (z : Fin T.map.F) (hz : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR z)) :
    Fin fm.M_flip.F := fm.embX (cc_toMX ctx z hz) (cc_toMX_off ctx z hz)

private noncomputable def cc_toFlipY {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY)
    (z : Fin T.map.F) (hz : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR z)) :
    Fin fm.M_flip.F := fm.embY (cc_toMY ctx z hz) (cc_toMY_off ctx z hz)

private lemma cc_embR_sf_mem {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (z : Fin T.map.F) (hno : ¬ T.map.SameFace T.outerFlag z)
    (u : Fin ctx.rim.M_rim.F) (hsf : ctx.rim.M_rim.SameFace (ctx.rim.embR z) u) :
    ∃ w : Fin T.map.F, u = ctx.rim.embR w ∧ T.map.SameFace z w := by
  have hiter : ∀ k : ℕ, ctx.rim.M_rim.faceStep^[k] (ctx.rim.embR z) = ctx.rim.embR (T.map.faceStep^[k] z) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (ctx.rim.hMr_unt _ (fun h => hno (h.trans (T.map.toMap.sameFace_faceStep_iterate z k).symm))).1
  rcases ctx.rim.hMr_val.1.sameFace_iff_orbits.mp hsf with ho1 | ho2
  · obtain ⟨k, _, rfl⟩ := ctx.rim.hMr_val.1.exists_lt_faceLength_of_sameFaceOrbit ho1
    exact ⟨T.map.faceStep^[k] z, hiter k, T.map.toMap.sameFace_faceStep_iterate z k⟩
  · have ho1 := ctx.rim.hMr_val.1.sameFaceOrbit_t0_iff.mp ho2
    obtain ⟨k, _, hkeq⟩ := ctx.rim.hMr_val.1.exists_lt_faceLength_of_sameFaceOrbit ho1
    have hu : u = ctx.rim.embR (T.map.t0 (T.map.faceStep^[k] z)) := by
      rw [← ctx.rim.hMr_t0, ← hiter k, hkeq, ctx.rim.hMr_val.1.t0_t0]
    exact ⟨T.map.t0 (T.map.faceStep^[k] z), hu, (T.map.toMap.sameFace_faceStep_iterate z k).trans (T.map.toMap.sameFace_t0 _)⟩

private lemma cc_toFlipX_props {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY) :
    (∀ z hz, fm.M_flip.lab (cc_toFlipX fm z hz) = T.map.lab z) ∧
    (∀ z hz (hz' : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.map.t0 z))),
      fm.M_flip.t0 (cc_toFlipX fm z hz) = cc_toFlipX fm (T.map.t0 z) hz') ∧
    (∀ z hz w hw, ¬ T.map.SameFace T.outerFlag z →
      (fm.M_flip.SameFace (cc_toFlipX fm z hz) (cc_toFlipX fm w hw) ↔ T.map.SameFace z w)) ∧
    (∀ z hz w hw, fm.M_flip.SameEdge (cc_toFlipX fm z hz) (cc_toFlipX fm w hw) ↔ T.map.SameEdge z w) := by
  let MX := ccMRecX ctx; let bX := ccBX ctx
  have hMX_val : MX.IsValid := NodeMap.splitSide_isValid ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle
  obtain ⟨_, hembX_se⟩ := cc_embX_bdry_and_se fm
  refine ⟨fun z hz => ?_, fun z hz hz' => ?_, fun z hz w hw hno => ?_, fun z hz w hw => ?_⟩
  · dsimp only [cc_toFlipX]
    rw [fm.hembX_lab]
    dsimp only [cc_toMX]
    change ctx.rim.M_rim.lab (ctx.rim.M_rim.toMap.splitOut _ _ _ _ _ _) = _
    rw [Map.splitOut_splitIn, ctx.rim.hMr_lab]
  · dsimp only [cc_toFlipX]
    rw [fm.hembX_t0]
    have hmeq : MX.t0 (cc_toMX ctx z hz) = cc_toMX ctx (T.map.t0 z) hz' := by
      apply Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle
      dsimp only [cc_toMX]
      rw [show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (MX.t0 _) =
            ctx.rim.M_rim.t0 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X _)
          from Map.splitSide_t0_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle _,
          Map.splitOut_splitIn, Map.splitOut_splitIn, ctx.rim.hMr_t0]
    have hsub : ∀ u v (hu : ¬ MX.SameFace bX u) (hv : ¬ MX.SameFace bX v), u = v → fm.embX u hu = fm.embX v hv := by
      rintro u _ hu hv rfl; rfl
    exact hsub _ _ _ _ hmeq
  · dsimp only [cc_toFlipX]
    rw [fm.hembX_sf]
    dsimp only [cc_toMX]
    rw [show MX.SameFace (ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (ctx.rim.embR z) (Or.inl hz))
          (ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (ctx.rim.embR w) (Or.inl hw)) ↔
        ctx.rim.M_rim.SameFace
          (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
            (ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (ctx.rim.embR z) (Or.inl hz)))
          (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
            (ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (ctx.rim.embR w) (Or.inl hw)))
        from Map.splitSide_sameFace_inSide ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle (by rw [Map.splitOut_splitIn]; exact hz),
      Map.splitOut_splitIn, Map.splitOut_splitIn, (ctx.rim.hMr_unt z hno).2.2.1 w]
  · dsimp only [cc_toFlipX]
    rw [hembX_se, Map.sameEdge_iff hMX_val.1, Map.sameEdge_iff T.valid.1]
    have hso : ∀ u hu, ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (cc_toMX ctx u hu) = ctx.rim.embR u :=
      fun u hu => Map.splitOut_splitIn _ _ _ _ _
    have hinjR : Function.Injective ctx.rim.embR := fun a b hab => by
      have hse := (ctx.rim.hMr_se a b).mp (hab ▸ ctx.rim.M_rim.toMap.sameEdge_refl _)
      rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse.symm with rfl | h | h | h
      · rfl
      · exfalso; rw [h, ← ctx.rim.hMr_t0] at hab; exact ctx.rim.hMr_val.1.t0_ne _ hab
      · exfalso; rw [h, ← ctx.rim.hMr_t2] at hab; exact ctx.rim.hMr_val.1.t2_ne _ hab
      · exfalso; rw [h, ← ctx.rim.hMr_t0, ← ctx.rim.hMr_t2] at hab; exact ctx.rim.hMr_val.1.t0_t2_ne _ hab
    have hsplit_eq : ∀ u v : Fin MX.F, u = v ↔
        ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X u =
        ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X v :=
      fun u v => ⟨congrArg _, fun h => Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle h⟩
    have ht0o : ∀ u : Fin MX.F, ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (MX.t0 u) =
        ctx.rim.M_rim.t0 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X u) :=
      fun u => Map.splitSide_t0_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle u
    have ht2o : ∀ u : Fin MX.F, ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (MX.t2 u) =
        ctx.rim.M_rim.t2 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X u) :=
      fun u => Map.splitSide_t2_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle u
    simp only [hsplit_eq, ht0o, ht2o, hso, ctx.rim.hMr_t0, ctx.rim.hMr_t2, hinjR.eq_iff]

private lemma cc_toFlipY_props {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY) :
    (∀ z hz, fm.M_flip.lab (cc_toFlipY fm z hz) = T.map.lab z) ∧
    (∀ z hz (hz' : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.map.t0 z))),
      fm.M_flip.t0 (cc_toFlipY fm z hz) = cc_toFlipY fm (T.map.t0 z) hz') ∧
    (∀ z hz w hw, ¬ T.map.SameFace T.outerFlag z →
      (fm.M_flip.SameFace (cc_toFlipY fm z hz) (cc_toFlipY fm w hw) ↔ T.map.SameFace z w)) ∧
    (∀ z hz w hw, fm.M_flip.SameEdge (cc_toFlipY fm z hz) (cc_toFlipY fm w hw) ↔ T.map.SameEdge z w) := by
  let MY := ccMRecY ctx; let bY := ccBY ctx
  have hMY_val : MY.IsValid := NodeMap.splitSide_isValid ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle
  obtain ⟨_, hembY_se⟩ := cc_embY_bdry_and_se fm
  refine ⟨fun z hz => ?_, fun z hz hz' => ?_, fun z hz w hw hno => ?_, fun z hz w hw => ?_⟩
  · dsimp only [cc_toFlipY]
    rw [fm.hembY_lab]
    dsimp only [cc_toMY]
    change ctx.rim.M_rim.lab (ctx.rim.M_rim.toMap.splitOut _ _ _ _ _ _) = _
    rw [Map.splitOut_splitIn, ctx.rim.hMr_lab]
  · dsimp only [cc_toFlipY]
    rw [fm.hembY_t0]
    have hmeq : MY.t0 (cc_toMY ctx z hz) = cc_toMY ctx (T.map.t0 z) hz' := by
      apply Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle
      dsimp only [cc_toMY]
      rw [show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (MY.t0 _) =
            ctx.rim.M_rim.t0 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y _)
          from Map.splitSide_t0_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle _,
          Map.splitOut_splitIn, Map.splitOut_splitIn, ctx.rim.hMr_t0]
    have hsub : ∀ u v (hu : ¬ MY.SameFace bY u) (hv : ¬ MY.SameFace bY v), u = v → fm.embY u hu = fm.embY v hv := by
      rintro u _ hu hv rfl; rfl
    exact hsub _ _ _ _ hmeq
  · dsimp only [cc_toFlipY]
    rw [fm.hembY_sf]
    dsimp only [cc_toMY]
    rw [show MY.SameFace (ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (ctx.rim.embR z) (Or.inl hz))
          (ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (ctx.rim.embR w) (Or.inl hw)) ↔
        ctx.rim.M_rim.SameFace
          (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
            (ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (ctx.rim.embR z) (Or.inl hz)))
          (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
            (ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (ctx.rim.embR w) (Or.inl hw)))
        from Map.splitSide_sameFace_inSide ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle (by rw [Map.splitOut_splitIn]; exact hz),
      Map.splitOut_splitIn, Map.splitOut_splitIn, (ctx.rim.hMr_unt z hno).2.2.1 w]
  · dsimp only [cc_toFlipY]
    rw [hembY_se, Map.sameEdge_iff hMY_val.1, Map.sameEdge_iff T.valid.1]
    have hso : ∀ u hu, ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (cc_toMY ctx u hu) = ctx.rim.embR u :=
      fun u hu => Map.splitOut_splitIn _ _ _ _ _
    have hinjR : Function.Injective ctx.rim.embR := fun a b hab => by
      have hse := (ctx.rim.hMr_se a b).mp (hab ▸ ctx.rim.M_rim.toMap.sameEdge_refl _)
      rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse.symm with rfl | h | h | h
      · rfl
      · exfalso; rw [h, ← ctx.rim.hMr_t0] at hab; exact ctx.rim.hMr_val.1.t0_ne _ hab
      · exfalso; rw [h, ← ctx.rim.hMr_t2] at hab; exact ctx.rim.hMr_val.1.t2_ne _ hab
      · exfalso; rw [h, ← ctx.rim.hMr_t0, ← ctx.rim.hMr_t2] at hab; exact ctx.rim.hMr_val.1.t0_t2_ne _ hab
    have hsplit_eq : ∀ u v : Fin MY.F, u = v ↔
        ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y u =
        ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y v :=
      fun u v => ⟨congrArg _, fun h => Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle h⟩
    have ht0o : ∀ u : Fin MY.F, ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (MY.t0 u) =
        ctx.rim.M_rim.t0 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y u) :=
      fun u => Map.splitSide_t0_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle u
    have ht2o : ∀ u : Fin MY.F, ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (MY.t2 u) =
        ctx.rim.M_rim.t2 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y u) :=
      fun u => Map.splitSide_t2_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle u
    simp only [hsplit_eq, ht0o, ht2o, hso, ctx.rim.hMr_t0, ctx.rim.hMr_t2, hinjR.eq_iff]

/-- Direct lift of a non-boundary-split `inRecX` cell refinement from `T` into `M_tr`. -/
private noncomputable def cc_mkDirectX {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY)
    {M_tr : NodeMap} (emb : Fin fm.M_flip.F → Fin M_tr.F)
    (hlab : ∀ z, M_tr.lab (emb z) = fm.M_flip.lab z)
    (ht0 : ∀ z, M_tr.t0 (emb z) = emb (fm.M_flip.t0 z))
    (ht2 : ∀ z, M_tr.t2 (emb z) = emb (fm.M_flip.t2 z))
    (hse : ∀ u v, M_tr.SameEdge (emb u) (emb v) ↔ fm.M_flip.SameEdge u v)
    (i : Fin R.cells.length) (hi : inRecX ctx i)
    (hA_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.cellData i hi.1).faceA))
    (hB_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.cellData i hi.1).faceB))
    (hA_sf : ∀ v, M_tr.SameFace (emb (cc_toFlipX fm (T.cellData i hi.1).faceA hA_in)) (emb v) ↔
      fm.M_flip.SameFace (cc_toFlipX fm (T.cellData i hi.1).faceA hA_in) v)
    (hA_mem : ∀ z, M_tr.SameFace (emb (cc_toFlipX fm (T.cellData i hi.1).faceA hA_in)) z →
      ∃ w, z = emb w ∧ fm.M_flip.SameFace (cc_toFlipX fm (T.cellData i hi.1).faceA hA_in) w)
    (hB_sf : ∀ v, M_tr.SameFace (emb (cc_toFlipX fm (T.cellData i hi.1).faceB hB_in)) (emb v) ↔
      fm.M_flip.SameFace (cc_toFlipX fm (T.cellData i hi.1).faceB hB_in) v) :
    CellRefinement M_tr R.cells[i] :=
  let cd := T.cellData i hi.1
  let fA0 := cc_toFlipX fm cd.faceA hA_in
  let fB0 := cc_toFlipX fm cd.faceB hB_in
  let emb_i : Fin T.map.F → Fin M_tr.F := fun z =>
    letI := Classical.dec (onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR z))
    if hz : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR z) then emb (cc_toFlipX fm z hz) else emb fA0
  have hemb_i_eq : ∀ z hz, emb_i z = emb (cc_toFlipX fm z hz) := fun z hz => by
    dsimp only [emb_i]; exact dite_eq_left hz
  have hA_no : ¬ T.map.SameFace T.outerFlag cd.faceA := fun h => (T.cell_ne_outer i hi.1).1 h.symm
  have hB_no : ¬ T.map.SameFace T.outerFlag cd.faceB := fun h => (T.cell_ne_outer i hi.1).2 h.symm
  have hsideX_sf : ∀ {z w : Fin T.map.F}, ¬ T.map.SameFace T.outerFlag z → T.map.SameFace z w →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR z) →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR w) := fun {z w} hno hsf hz => by
    have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR z) (ctx.rim.embR w) := ((ctx.rim.hMr_unt z hno).2.2.1 w).mpr hsf
    exact Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsfR.symm).mono fun _ _ f => Or.inl f) hz
  have hX_p := cc_toFlipX_props fm
  have hbdryX_t2 := (cc_embX_bdry_and_se fm).1
  { faceA := emb fA0
    faceB := emb fB0
    chord := fun a b => emb_i (cd.chord a b)
    faceB_eq_of_ne_two := fun h => by
      have hfeq := cd.faceB_eq_of_ne_two h
      have hsub : ∀ u v (hu : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR u))
          (hv : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR v)),
          u = v → emb (cc_toFlipX fm u hu) = emb (cc_toFlipX fm v hv) := by rintro u _ hu hv rfl; rfl
      exact hsub _ _ hB_in hA_in hfeq
    faceA_ne_faceB_of_two := fun h hsf =>
      cd.faceA_ne_faceB_of_two h ((hX_p.2.2.1 cd.faceA hA_in cd.faceB hB_in hA_no).mp ((hA_sf fB0).mp hsf))
    port_in_faceA := fun p hp => by
      obtain ⟨z, hzf, hzl⟩ := cd.port_in_faceA p hp
      have hz_in := hsideX_sf hA_no hzf.symm hA_in
      refine ⟨emb (cc_toFlipX fm z hz_in), ?_, (hlab _).trans ((hX_p.1 z hz_in).trans hzl)⟩
      exact ((hA_sf _).mpr ((hX_p.2.2.1 cd.faceA hA_in z hz_in hA_no).mpr hzf.symm)).symm
    port_in_faceB := fun p hp => by
      obtain ⟨z, hzf, hzl⟩ := cd.port_in_faceB p hp
      have hz_in := hsideX_sf hB_no hzf.symm hB_in
      refine ⟨emb (cc_toFlipX fm z hz_in), ?_, (hlab _).trans ((hX_p.1 z hz_in).trans hzl)⟩
      exact ((hB_sf _).mpr ((hX_p.2.2.1 cd.faceB hB_in z hz_in hB_no).mpr hzf.symm)).symm
    chord_lab := fun a ha b hb hne => by
      have hc_in := hsideX_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      have hct0_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.map.t0 (cd.chord a b))) := by
        have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR (cd.chord a b)) (ctx.rim.embR (T.map.t0 (cd.chord a b))) := by
          rw [← ctx.rim.hMr_t0]; exact ctx.rim.M_rim.toMap.sameFace_t0 _
        exact Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsfR.symm).mono fun _ _ f => Or.inl f) hc_in
      rw [hemb_i_eq _ hc_in, ht0, hX_p.2.1 _ hc_in hct0_in, hlab, hlab, hX_p.1 _ hc_in, hX_p.1 _ hct0_in]
      exact cd.chord_lab a ha b hb hne
    chord_t0 := fun a ha b hb hne => by
      have hc_in := hsideX_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      have hc_in' := hsideX_sf hA_no (cd.chord_sameFace_faceA b hb a ha hne.symm).symm hA_in
      have hct0_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.map.t0 (cd.chord a b))) := by
        have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR (cd.chord a b)) (ctx.rim.embR (T.map.t0 (cd.chord a b))) := by
          rw [← ctx.rim.hMr_t0]; exact ctx.rim.M_rim.toMap.sameFace_t0 _
        exact Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsfR.symm).mono fun _ _ f => Or.inl f) hc_in
      rw [hemb_i_eq _ hc_in, hemb_i_eq _ hc_in', ht0, hX_p.2.1 _ hc_in hct0_in]
      have hsub : ∀ u v (hu : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR u))
          (hv : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR v)),
          u = v → emb (cc_toFlipX fm u hu) = emb (cc_toFlipX fm v hv) := by rintro u _ hu hv rfl; rfl
      exact hsub _ _ hct0_in hc_in' (cd.chord_t0 a ha b hb hne)
    chord_sameFace_faceA := fun a ha b hb hne => by
      have hc_in := hsideX_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      rw [hemb_i_eq _ hc_in]
      exact ((hA_sf _).mpr ((hX_p.2.2.1 cd.faceA hA_in (cd.chord a b) hc_in hA_no).mpr
        (cd.chord_sameFace_faceA a ha b hb hne).symm)).symm
    chord_t2_faceB_of_two := fun h2 a ha b hb hne => by
      have hc_in := hsideX_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      have hc2_in := hsideX_sf hB_no (cd.chord_t2_faceB_of_two h2 a ha b hb hne).symm hB_in
      have ht2_eq : fm.M_flip.t2 (cc_toFlipX fm (cd.chord a b) hc_in) = cc_toFlipX fm (T.map.t2 (cd.chord a b)) hc2_in := by
        have ht2_mx : (ccMRecX ctx).t2 (cc_toMX ctx (cd.chord a b) hc_in) = cc_toMX ctx (T.map.t2 (cd.chord a b)) hc2_in := by
          apply Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle
          dsimp only [cc_toMX]
          rw [show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X ((ccMRecX ctx).t2 _) =
                ctx.rim.M_rim.t2 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X _)
              from Map.splitSide_t2_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle _,
              Map.splitOut_splitIn, Map.splitOut_splitIn, ctx.rim.hMr_t2]
        dsimp only [cc_toFlipX]
        rw [fm.hembX_t2_int _ _ (ht2_mx ▸ cc_toMX_off ctx _ hc2_in)]
        have hsub : ∀ u v (hu : ¬ (ccMRecX ctx).SameFace (ccBX ctx) u) (hv : ¬ (ccMRecX ctx).SameFace (ccBX ctx) v),
            u = v → fm.embX u hu = fm.embX v hv := by rintro u _ hu hv rfl; rfl
        exact hsub _ _ _ _ ht2_mx
      rw [hemb_i_eq _ hc_in, ht2, ht2_eq]
      exact ((hB_sf _).mpr ((hX_p.2.2.1 cd.faceB hB_in (T.map.t2 (cd.chord a b)) hc2_in hB_no).mpr
        (cd.chord_t2_faceB_of_two h2 a ha b hb hne).symm)).symm
    chord_sameEdge_iff := fun a ha b hb hne a' ha' b' hb' hne' => by
      have hc1 := hsideX_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      have hc2 := hsideX_sf hA_no (cd.chord_sameFace_faceA a' ha' b' hb' hne').symm hA_in
      rw [hemb_i_eq _ hc1, hemb_i_eq _ hc2, hse, hX_p.2.2.2 _ hc1 _ hc2]
      exact cd.chord_sameEdge_iff a ha b hb hne a' ha' b' hb' hne'
    tri_boundary := fun h3 z hz => by
      obtain ⟨z0, rfl, hz0⟩ := hA_mem z hz.symm
      obtain ⟨wX, hwX, rfl, hsfX⟩ := fm.hembX_sf_mem _ _ z0 hz0
      have hwX_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X
          (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X wX) := by
        by_contra hnot
        exact hwX ((Map.splitSide_bdryFace_iff ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle _).mpr hnot)
      have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR cd.faceA)
          (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X wX) := by
        have := (Map.splitSide_sameFace_inSide ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle
          (by dsimp only [cc_toMX]; rw [Map.splitOut_splitIn]; exact hA_in)).mp hsfX
        dsimp only [cc_toMX] at this; rwa [Map.splitOut_splitIn] at this
      obtain ⟨wT, hwT_eq, hsfT⟩ := cc_embR_sf_mem ctx cd.faceA hA_no _ hsfR
      obtain ⟨a, ha, b, hb, hne, hseT⟩ := cd.tri_boundary h3 wT hsfT.symm
      have hc_in := hsideX_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      have hwT_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR wT) := hwT_eq ▸ hwX_in
      have hwX_eq : wX = cc_toMX ctx wT hwT_in :=
        Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle
          (hwT_eq.trans (Map.splitOut_splitIn _ _ _ _ _).symm)
      refine ⟨a, ha, b, hb, hne, ?_⟩
      rw [hemb_i_eq _ hc_in]
      have hsub : ∀ u v (hu : ¬ (ccMRecX ctx).SameFace (ccBX ctx) u) (hv : ¬ (ccMRecX ctx).SameFace (ccBX ctx) v),
          u = v → fm.embX u hu = fm.embX v hv := by rintro u _ hu hv rfl; rfl
      have hzeq : fm.embX wX hwX = cc_toFlipX fm wT hwT_in := hsub _ _ hwX (cc_toMX_off ctx wT hwT_in) hwX_eq
      rw [hzeq]
      exact (hse (cc_toFlipX fm wT hwT_in) (cc_toFlipX fm (cd.chord a b) hc_in)).mpr ((hX_p.2.2.2 wT hwT_in (cd.chord a b) hc_in).mpr hseT)
    tri_t2_ne := fun h3 a ha b hb hne hsf => by
      have hc_in := hsideX_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      rw [hemb_i_eq _ hc_in, ht2] at hsf
      have hsf0 : fm.M_flip.SameFace (fm.M_flip.t2 (cc_toFlipX fm (cd.chord a b) hc_in)) fA0 :=
        ((hA_sf _).mp hsf.symm).symm
      by_cases hbd : (ccMRecX ctx).SameFace (ccBX ctx) ((ccMRecX ctx).t2 (cc_toMX ctx (cd.chord a b) hc_in))
      · obtain ⟨wX, hwX, hweq, _⟩ := fm.hembX_sf_mem _ _ _ hsf0.symm
        exact hbdryX_t2 _ _ hbd wX hwX hweq
      · have ht2_eq : fm.M_flip.t2 (cc_toFlipX fm (cd.chord a b) hc_in) =
            fm.embX ((ccMRecX ctx).t2 (cc_toMX ctx (cd.chord a b) hc_in)) hbd := fm.hembX_t2_int _ _ hbd
        rw [ht2_eq] at hsf0
        have hsfX : (ccMRecX ctx).SameFace ((ccMRecX ctx).t2 (cc_toMX ctx (cd.chord a b) hc_in)) (cc_toMX ctx cd.faceA hA_in) :=
          (fm.hembX_sf _ _ _ _).mp hsf0
        have hsfR := (Map.splitSide_sameFace_inSide ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle
          (by dsimp only [cc_toMX]; rw [Map.splitOut_splitIn]; exact hA_in)).mp hsfX.symm
        dsimp only [cc_toMX] at hsfR
        rw [Map.splitOut_splitIn, show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
          ((ccMRecX ctx).t2 _) = ctx.rim.M_rim.t2 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X _)
          from Map.splitSide_t2_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle _,
          Map.splitOut_splitIn, ctx.rim.hMr_t2] at hsfR
        exact cd.tri_t2_ne h3 a ha b hb hne (((ctx.rim.hMr_unt cd.faceA hA_no).2.2.1 _).mp hsfR).symm }

/-- Direct lift of a non-boundary-split `inRecY` cell refinement from `T` into `M_tr`. -/
private noncomputable def cc_mkDirectY {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY)
    {M_tr : NodeMap} (emb : Fin fm.M_flip.F → Fin M_tr.F)
    (hlab : ∀ z, M_tr.lab (emb z) = fm.M_flip.lab z)
    (ht0 : ∀ z, M_tr.t0 (emb z) = emb (fm.M_flip.t0 z))
    (ht2 : ∀ z, M_tr.t2 (emb z) = emb (fm.M_flip.t2 z))
    (hse : ∀ u v, M_tr.SameEdge (emb u) (emb v) ↔ fm.M_flip.SameEdge u v)
    (i : Fin R.cells.length) (hi : inRecY ctx i)
    (hA_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.cellData i hi.1).faceA))
    (hB_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.cellData i hi.1).faceB))
    (hA_sf : ∀ v, M_tr.SameFace (emb (cc_toFlipY fm (T.cellData i hi.1).faceA hA_in)) (emb v) ↔
      fm.M_flip.SameFace (cc_toFlipY fm (T.cellData i hi.1).faceA hA_in) v)
    (hA_mem : ∀ z, M_tr.SameFace (emb (cc_toFlipY fm (T.cellData i hi.1).faceA hA_in)) z →
      ∃ w, z = emb w ∧ fm.M_flip.SameFace (cc_toFlipY fm (T.cellData i hi.1).faceA hA_in) w)
    (hB_sf : ∀ v, M_tr.SameFace (emb (cc_toFlipY fm (T.cellData i hi.1).faceB hB_in)) (emb v) ↔
      fm.M_flip.SameFace (cc_toFlipY fm (T.cellData i hi.1).faceB hB_in) v) :
    CellRefinement M_tr R.cells[i] :=
  let cd := T.cellData i hi.1
  let fA0 := cc_toFlipY fm cd.faceA hA_in
  let fB0 := cc_toFlipY fm cd.faceB hB_in
  let emb_i : Fin T.map.F → Fin M_tr.F := fun z =>
    letI := Classical.dec (onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR z))
    if hz : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR z) then emb (cc_toFlipY fm z hz) else emb fA0
  have hemb_i_eq : ∀ z hz, emb_i z = emb (cc_toFlipY fm z hz) := fun z hz => by
    dsimp only [emb_i]; exact dite_eq_left hz
  have hA_no : ¬ T.map.SameFace T.outerFlag cd.faceA := fun h => (T.cell_ne_outer i hi.1).1 h.symm
  have hB_no : ¬ T.map.SameFace T.outerFlag cd.faceB := fun h => (T.cell_ne_outer i hi.1).2 h.symm
  have hsideY_sf : ∀ {z w : Fin T.map.F}, ¬ T.map.SameFace T.outerFlag z → T.map.SameFace z w →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR z) →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR w) := fun {z w} hno hsf hz => by
    have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR z) (ctx.rim.embR w) := ((ctx.rim.hMr_unt z hno).2.2.1 w).mpr hsf
    exact Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsfR.symm).mono fun _ _ f => Or.inl f) hz
  have hY_p := cc_toFlipY_props fm
  have hbdryY_t2 := (cc_embY_bdry_and_se fm).1
  { faceA := emb fA0
    faceB := emb fB0
    chord := fun a b => emb_i (cd.chord a b)
    faceB_eq_of_ne_two := fun h => by
      have hfeq := cd.faceB_eq_of_ne_two h
      have hsub : ∀ u v (hu : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR u))
          (hv : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR v)),
          u = v → emb (cc_toFlipY fm u hu) = emb (cc_toFlipY fm v hv) := by rintro u _ hu hv rfl; rfl
      exact hsub _ _ hB_in hA_in hfeq
    faceA_ne_faceB_of_two := fun h hsf =>
      cd.faceA_ne_faceB_of_two h ((hY_p.2.2.1 cd.faceA hA_in cd.faceB hB_in hA_no).mp ((hA_sf fB0).mp hsf))
    port_in_faceA := fun p hp => by
      obtain ⟨z, hzf, hzl⟩ := cd.port_in_faceA p hp
      have hz_in := hsideY_sf hA_no hzf.symm hA_in
      refine ⟨emb (cc_toFlipY fm z hz_in), ?_, (hlab _).trans ((hY_p.1 z hz_in).trans hzl)⟩
      exact ((hA_sf _).mpr ((hY_p.2.2.1 cd.faceA hA_in z hz_in hA_no).mpr hzf.symm)).symm
    port_in_faceB := fun p hp => by
      obtain ⟨z, hzf, hzl⟩ := cd.port_in_faceB p hp
      have hz_in := hsideY_sf hB_no hzf.symm hB_in
      refine ⟨emb (cc_toFlipY fm z hz_in), ?_, (hlab _).trans ((hY_p.1 z hz_in).trans hzl)⟩
      exact ((hB_sf _).mpr ((hY_p.2.2.1 cd.faceB hB_in z hz_in hB_no).mpr hzf.symm)).symm
    chord_lab := fun a ha b hb hne => by
      have hc_in := hsideY_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      have hct0_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.map.t0 (cd.chord a b))) := by
        have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR (cd.chord a b)) (ctx.rim.embR (T.map.t0 (cd.chord a b))) := by
          rw [← ctx.rim.hMr_t0]; exact ctx.rim.M_rim.toMap.sameFace_t0 _
        exact Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsfR.symm).mono fun _ _ f => Or.inl f) hc_in
      rw [hemb_i_eq _ hc_in, ht0, hY_p.2.1 _ hc_in hct0_in, hlab, hlab, hY_p.1 _ hc_in, hY_p.1 _ hct0_in]
      exact cd.chord_lab a ha b hb hne
    chord_t0 := fun a ha b hb hne => by
      have hc_in := hsideY_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      have hc_in' := hsideY_sf hA_no (cd.chord_sameFace_faceA b hb a ha hne.symm).symm hA_in
      have hct0_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.map.t0 (cd.chord a b))) := by
        have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR (cd.chord a b)) (ctx.rim.embR (T.map.t0 (cd.chord a b))) := by
          rw [← ctx.rim.hMr_t0]; exact ctx.rim.M_rim.toMap.sameFace_t0 _
        exact Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsfR.symm).mono fun _ _ f => Or.inl f) hc_in
      rw [hemb_i_eq _ hc_in, hemb_i_eq _ hc_in', ht0, hY_p.2.1 _ hc_in hct0_in]
      have hsub : ∀ u v (hu : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR u))
          (hv : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR v)),
          u = v → emb (cc_toFlipY fm u hu) = emb (cc_toFlipY fm v hv) := by rintro u _ hu hv rfl; rfl
      exact hsub _ _ hct0_in hc_in' (cd.chord_t0 a ha b hb hne)
    chord_sameFace_faceA := fun a ha b hb hne => by
      have hc_in := hsideY_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      rw [hemb_i_eq _ hc_in]
      exact ((hA_sf _).mpr ((hY_p.2.2.1 cd.faceA hA_in (cd.chord a b) hc_in hA_no).mpr
        (cd.chord_sameFace_faceA a ha b hb hne).symm)).symm
    chord_t2_faceB_of_two := fun h2 a ha b hb hne => by
      have hc_in := hsideY_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      have hc2_in := hsideY_sf hB_no (cd.chord_t2_faceB_of_two h2 a ha b hb hne).symm hB_in
      have ht2_eq : fm.M_flip.t2 (cc_toFlipY fm (cd.chord a b) hc_in) = cc_toFlipY fm (T.map.t2 (cd.chord a b)) hc2_in := by
        have ht2_my : (ccMRecY ctx).t2 (cc_toMY ctx (cd.chord a b) hc_in) = cc_toMY ctx (T.map.t2 (cd.chord a b)) hc2_in := by
          apply Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle
          dsimp only [cc_toMY]
          rw [show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y ((ccMRecY ctx).t2 _) =
                ctx.rim.M_rim.t2 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y _)
              from Map.splitSide_t2_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle _,
              Map.splitOut_splitIn, Map.splitOut_splitIn, ctx.rim.hMr_t2]
        dsimp only [cc_toFlipY]
        rw [fm.hembY_t2_int _ _ (ht2_my ▸ cc_toMY_off ctx _ hc2_in)]
        have hsub : ∀ u v (hu : ¬ (ccMRecY ctx).SameFace (ccBY ctx) u) (hv : ¬ (ccMRecY ctx).SameFace (ccBY ctx) v),
            u = v → fm.embY u hu = fm.embY v hv := by rintro u _ hu hv rfl; rfl
        exact hsub _ _ _ _ ht2_my
      rw [hemb_i_eq _ hc_in, ht2, ht2_eq]
      exact ((hB_sf _).mpr ((hY_p.2.2.1 cd.faceB hB_in (T.map.t2 (cd.chord a b)) hc2_in hB_no).mpr
        (cd.chord_t2_faceB_of_two h2 a ha b hb hne).symm)).symm
    chord_sameEdge_iff := fun a ha b hb hne a' ha' b' hb' hne' => by
      have hc1 := hsideY_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      have hc2 := hsideY_sf hA_no (cd.chord_sameFace_faceA a' ha' b' hb' hne').symm hA_in
      rw [hemb_i_eq _ hc1, hemb_i_eq _ hc2, hse, hY_p.2.2.2 _ hc1 _ hc2]
      exact cd.chord_sameEdge_iff a ha b hb hne a' ha' b' hb' hne'
    tri_boundary := fun h3 z hz => by
      obtain ⟨z0, rfl, hz0⟩ := hA_mem z hz.symm
      obtain ⟨wY, hwY, rfl, hsfY⟩ := fm.hembY_sf_mem _ _ z0 hz0
      have hwY_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y
          (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y wY) := by
        by_contra hnot
        exact hwY ((Map.splitSide_bdryFace_iff ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle _).mpr hnot)
      have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR cd.faceA)
          (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y wY) := by
        have := (Map.splitSide_sameFace_inSide ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle
          (by dsimp only [cc_toMY]; rw [Map.splitOut_splitIn]; exact hA_in)).mp hsfY
        dsimp only [cc_toMY] at this; rwa [Map.splitOut_splitIn] at this
      obtain ⟨wT, hwT_eq, hsfT⟩ := cc_embR_sf_mem ctx cd.faceA hA_no _ hsfR
      obtain ⟨a, ha, b, hb, hne, hseT⟩ := cd.tri_boundary h3 wT hsfT.symm
      have hc_in := hsideY_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      have hwT_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR wT) := hwT_eq ▸ hwY_in
      have hwY_eq : wY = cc_toMY ctx wT hwT_in :=
        Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle
          (hwT_eq.trans (Map.splitOut_splitIn _ _ _ _ _).symm)
      refine ⟨a, ha, b, hb, hne, ?_⟩
      rw [hemb_i_eq _ hc_in]
      have hsub : ∀ u v (hu : ¬ (ccMRecY ctx).SameFace (ccBY ctx) u) (hv : ¬ (ccMRecY ctx).SameFace (ccBY ctx) v),
          u = v → fm.embY u hu = fm.embY v hv := by rintro u _ hu hv rfl; rfl
      have hzeq : fm.embY wY hwY = cc_toFlipY fm wT hwT_in := hsub _ _ hwY (cc_toMY_off ctx wT hwT_in) hwY_eq
      rw [hzeq]
      exact (hse (cc_toFlipY fm wT hwT_in) (cc_toFlipY fm (cd.chord a b) hc_in)).mpr ((hY_p.2.2.2 wT hwT_in (cd.chord a b) hc_in).mpr hseT)
    tri_t2_ne := fun h3 a ha b hb hne hsf => by
      have hc_in := hsideY_sf hA_no (cd.chord_sameFace_faceA a ha b hb hne).symm hA_in
      rw [hemb_i_eq _ hc_in, ht2] at hsf
      have hsf0 : fm.M_flip.SameFace (fm.M_flip.t2 (cc_toFlipY fm (cd.chord a b) hc_in)) fA0 :=
        ((hA_sf _).mp hsf.symm).symm
      by_cases hbd : (ccMRecY ctx).SameFace (ccBY ctx) ((ccMRecY ctx).t2 (cc_toMY ctx (cd.chord a b) hc_in))
      · obtain ⟨wY, hwY, hweq, _⟩ := fm.hembY_sf_mem _ _ _ hsf0.symm
        exact hbdryY_t2 _ _ hbd wY hwY hweq
      · have ht2_eq : fm.M_flip.t2 (cc_toFlipY fm (cd.chord a b) hc_in) =
            fm.embY ((ccMRecY ctx).t2 (cc_toMY ctx (cd.chord a b) hc_in)) hbd := fm.hembY_t2_int _ _ hbd
        rw [ht2_eq] at hsf0
        have hsfY : (ccMRecY ctx).SameFace ((ccMRecY ctx).t2 (cc_toMY ctx (cd.chord a b) hc_in)) (cc_toMY ctx cd.faceA hA_in) :=
          (fm.hembY_sf _ _ _ _).mp hsf0
        have hsfR := (Map.splitSide_sameFace_inSide ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle
          (by dsimp only [cc_toMY]; rw [Map.splitOut_splitIn]; exact hA_in)).mp hsfY.symm
        dsimp only [cc_toMY] at hsfR
        rw [Map.splitOut_splitIn, show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
          ((ccMRecY ctx).t2 _) = ctx.rim.M_rim.t2 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y _)
          from Map.splitSide_t2_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle _,
          Map.splitOut_splitIn, ctx.rim.hMr_t2] at hsfR
        exact cd.tri_t2_ne h3 a ha b hb hne (((ctx.rim.hMr_unt cd.faceA hA_no).2.2.1 _).mp hsfR).symm }

private def cc_r32_0 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY) (t : Fin 32) : Fin fm.M_flip.F :=
  if ht : t.1 < 16 then fm.rungChordL ⟨t.1, ht⟩ else fm.rungChordR ⟨t.1 - 16, by omega⟩

private def cc_a32 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx) (t : Fin 32) : ℕ :=
  if ht : t.1 < 16 then dY.vL ⟨15 - t.1, by omega⟩ else dX.uR ⟨15 - (t.1 - 16), by omega⟩

private def cc_b32 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx) (t : Fin 32) : ℕ :=
  if ht : t.1 < 16 then dX.uL ⟨15 - t.1, by omega⟩ else dY.vR ⟨15 - (t.1 - 16), by omega⟩

private def cc_cells32 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    (dX : RecDivDataX hs18 ctx) (dY : RecDivDataY hs18 ctx) (t : Fin 32) : Cell :=
  ⟨[cc_a32 dX dY t, cc_b32 dX dY t], [], [], 0⟩

private def cc_isSplit2X {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) (i : Fin R.cells.length) : Prop :=
  ∃ hi : inRecX ctx i, R.cells[i].ports.length = 2 ∧
    ¬ onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X
      (ctx.rim.embR (if arcChoice i then (T.cellData i hi.1).faceA else (T.cellData i hi.1).faceB))

private def cc_isSplit2Y {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) (i : Fin R.cells.length) : Prop :=
  ∃ hi : inRecY ctx i, R.cells[i].ports.length = 2 ∧
    ¬ onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y
      (ctx.rim.embR (if arcChoice i then (T.cellData i hi.1).faceA else (T.cellData i hi.1).faceB))

private structure FlipStep12Data {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY) where
  M1 : NodeMap
  hM1_val : M1.IsValid
  emb1 : Fin fm.M_flip.F → Fin M1.F
  ch32_1 : Fin 32 → Fin M1.F
  refs32_1 : ∀ t : Fin 32, CellRefinement M1 (cc_cells32 dX dY t)
  ha32_ne_b32 : ∀ t : Fin 32, cc_a32 dX dY t ≠ cc_b32 dX dY t
  hr32_se_disj0 : ∀ t₁ t₂ : Fin 32, t₁ ≠ t₂ → ¬ fm.M_flip.SameEdge (cc_r32_0 fm t₁) (cc_r32_0 fm t₂)
  h1_ch_new : ∀ (t : Fin 32) (u : Fin fm.M_flip.F), ¬ M1.SameEdge (ch32_1 t) (emb1 u)
  h1_ch_disj : ∀ t₁ t₂ : Fin 32, t₁ ≠ t₂ → ¬ M1.SameEdge (ch32_1 t₁) (ch32_1 t₂)
  h1_ch_eq : ∀ t : Fin 32, (refs32_1 t).chord (cc_a32 dX dY t) (cc_b32 dX dY t) = ch32_1 t
  h1_unt : ∀ f, (∀ t, ¬ fm.M_flip.SameFace (cc_r32_0 fm t) f) →
    (∀ t, ¬ M1.SameFace (refs32_1 t).faceA (emb1 f) ∧ ¬ M1.SameFace (refs32_1 t).faceB (emb1 f)) ∧
    (∀ g, M1.SameFace (emb1 f) (emb1 g) ↔ fm.M_flip.SameFace f g) ∧
    (∀ z : Fin M1.F, M1.SameFace (emb1 f) z → ∃ w : Fin fm.M_flip.F, z = emb1 w ∧ fm.M_flip.SameFace f w) ∧
    M1.faceLabs (emb1 f) = fm.M_flip.faceLabs f ∧
    (fm.M_flip.IsSimpleFace f → M1.IsSimpleFace (emb1 f)) ∧
    (∀ ps, fm.M_flip.AppearsAround f ps → M1.AppearsAround (emb1 f) ps)
  h1_refs_disj : ∀ t₁ t₂ : Fin 32, t₁ ≠ t₂ →
    ¬ M1.SameFace (refs32_1 t₁).faceA (refs32_1 t₂).faceA ∧ ¬ M1.SameFace (refs32_1 t₁).faceA (refs32_1 t₂).faceB ∧
    ¬ M1.SameFace (refs32_1 t₁).faceB (refs32_1 t₂).faceA ∧ ¬ M1.SameFace (refs32_1 t₁).faceB (refs32_1 t₂).faceB
  h1_sfs : ∀ (Γ : List (Fin fm.M_flip.F)),
    (∀ t, ∀ c ∈ Γ, fm.M_flip.SameEdge c (cc_r32_0 fm t) → c = cc_r32_0 fm t) →
    let Γ' : List (Fin M1.F) := Γ.map fun c =>
      if h : ∃ t : Fin 32, c = cc_r32_0 fm t then ch32_1 h.choose else emb1 c
    (∀ u v : Fin fm.M_flip.F, (∀ t, ¬ fm.M_flip.SameFace (cc_r32_0 fm t) u) → (∀ t, ¬ fm.M_flip.SameFace (cc_r32_0 fm t) v) →
      (M1.SameFaceSide Γ' (emb1 u) (emb1 v) ↔ fm.M_flip.SameFaceSide Γ u v)) ∧
    (∀ (t : Fin 32) (v : Fin fm.M_flip.F), (∀ t', ¬ fm.M_flip.SameFace (cc_r32_0 fm t') v) →
      (M1.SameFaceSide Γ' (refs32_1 t).faceA (emb1 v) ↔ fm.M_flip.SameFaceSide Γ (cc_r32_0 fm t) v) ∧
      (M1.SameFaceSide Γ' (refs32_1 t).faceB (emb1 v) ↔
        if cc_r32_0 fm t ∈ Γ then fm.M_flip.SameFaceSide Γ (fm.M_flip.t2 (cc_r32_0 fm t)) v else fm.M_flip.SameFaceSide Γ (cc_r32_0 fm t) v) ∧
      M1.SameFaceSide Γ' (ch32_1 t) (refs32_1 t).faceA)
  hnot_r32_out : ∀ t : Fin 32, ¬ fm.M_flip.SameFace (cc_r32_0 fm t) fm.f_out
  hnot_r32_ctr : ∀ t : Fin 32, ¬ fm.M_flip.SameFace (cc_r32_0 fm t) fm.f_center
  hnot_r32_embX : ∀ t a ha, ¬ fm.M_flip.SameFace (cc_r32_0 fm t) (fm.embX a ha)
  hnot_r32_embY : ∀ t b hb, ¬ fm.M_flip.SameFace (cc_r32_0 fm t) (fm.embY b hb)
  split2Idxs : List (Fin R.cells.length)
  split2Cells : List Cell
  hsp2_nd : split2Idxs.Nodup
  hsp2_mem : ∀ i : Fin R.cells.length, i ∈ split2Idxs ↔ cc_isSplit2X ctx i ∨ cc_isSplit2Y ctx i
  hsp2_len : split2Cells.length = split2Idxs.length
  split2Face : Fin split2Cells.length → Fin fm.M_flip.F
  hnot_r32_sp2 : ∀ (k : Fin split2Cells.length) (t : Fin 32), ¬ fm.M_flip.SameFace (cc_r32_0 fm t) (split2Face k)
  M_tr : NodeMap
  hF2 : M1.F ≤ M_tr.F
  refs2 : ∀ k : Fin split2Cells.length, CellRefinement M_tr split2Cells[k]
  hMtr_val : M_tr.IsValid
  hMtr_chi : M_tr.eulerChar = 2
  h2_lab : ∀ u : Fin M1.F, M_tr.lab ⟨u.1, Nat.lt_of_lt_of_le u.2 hF2⟩ = M1.lab u
  h2_t0 : ∀ u : Fin M1.F, M_tr.t0 ⟨u.1, Nat.lt_of_lt_of_le u.2 hF2⟩ = ⟨(M1.t0 u).1, Nat.lt_of_lt_of_le (M1.t0 u).2 hF2⟩
  h2_t2 : ∀ u : Fin M1.F, M_tr.t2 ⟨u.1, Nat.lt_of_lt_of_le u.2 hF2⟩ = ⟨(M1.t2 u).1, Nat.lt_of_lt_of_le (M1.t2 u).2 hF2⟩
  h2_se : ∀ u v : Fin M1.F, M_tr.SameEdge ⟨u.1, Nat.lt_of_lt_of_le u.2 hF2⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF2⟩ ↔ M1.SameEdge u v
  h2_unt : ∀ u : Fin M1.F, (∀ k : Fin split2Cells.length, ¬ M1.SameFace (emb1 (split2Face k)) u) →
    (∀ v : Fin M1.F, M_tr.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF2⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF2⟩ ↔ M1.SameFace u v) ∧
    (∀ z : Fin M_tr.F, M_tr.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF2⟩ z → ∃ w : Fin M1.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF2⟩ ∧ M1.SameFace u w) ∧
    (∀ ω : List ℕ, M1.AppearsAround u ω → M_tr.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF2⟩ ω)
  h2_refs_unt : ∀ (k : Fin split2Cells.length) (u : Fin M1.F),
    (∀ k' : Fin split2Cells.length, ¬ M1.SameFace (emb1 (split2Face k')) u) →
    ¬ M_tr.SameFace (refs2 k).faceA ⟨u.1, Nat.lt_of_lt_of_le u.2 hF2⟩ ∧ ¬ M_tr.SameFace (refs2 k).faceB ⟨u.1, Nat.lt_of_lt_of_le u.2 hF2⟩
  h2_refs_disj : ∀ k₁ k₂ : Fin split2Cells.length, k₁ ≠ k₂ →
    ¬ M_tr.SameFace (refs2 k₁).faceA (refs2 k₂).faceA ∧ ¬ M_tr.SameFace (refs2 k₁).faceA (refs2 k₂).faceB ∧
    ¬ M_tr.SameFace (refs2 k₁).faceB (refs2 k₂).faceA ∧ ¬ M_tr.SameFace (refs2 k₁).faceB (refs2 k₂).faceB
  h2_ch_old : ∀ (k : Fin split2Cells.length) a (_ : a ∈ split2Cells[k].ports) b (_ : b ∈ split2Cells[k].ports) (_ : a ≠ b) (u : Fin M1.F),
    ¬ M_tr.SameEdge ((refs2 k).chord a b) ⟨u.1, Nat.lt_of_lt_of_le u.2 hF2⟩
  h2_ch_disj : ∀ k₁ k₂ : Fin split2Cells.length, k₁ ≠ k₂ →
    ∀ a ∈ split2Cells[k₁].ports, ∀ b ∈ split2Cells[k₁].ports, a ≠ b →
    ∀ a' ∈ split2Cells[k₂].ports, ∀ b' ∈ split2Cells[k₂].ports, a' ≠ b' →
    ¬ M_tr.SameEdge ((refs2 k₁).chord a b) ((refs2 k₂).chord a' b')
  h2_sfs : ∀ (Γ : List (Fin M1.F)) (u v : Fin M1.F),
    M_tr.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF2⟩)
      ⟨u.1, Nat.lt_of_lt_of_le u.2 hF2⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF2⟩ ↔ M1.SameFaceSide Γ u v
  h2_refs_sfs : ∀ (k : Fin split2Cells.length) (Γ : List (Fin M1.F)),
    M_tr.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF2⟩) (refs2 k).faceA ⟨(emb1 (split2Face k)).1, Nat.lt_of_lt_of_le (emb1 (split2Face k)).2 hF2⟩ ∧
    M_tr.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF2⟩) (refs2 k).faceB ⟨(emb1 (split2Face k)).1, Nat.lt_of_lt_of_le (emb1 (split2Face k)).2 hF2⟩
  hnode_iff : ∀ u, M_tr.IsNode u ↔ fm.M_flip.IsNode u
  hlab : ∀ z : Fin fm.M_flip.F, M_tr.lab ⟨(emb1 z).1, Nat.lt_of_lt_of_le (emb1 z).2 hF2⟩ = fm.M_flip.lab z
  ht0 : ∀ z : Fin fm.M_flip.F, M_tr.t0 ⟨(emb1 z).1, Nat.lt_of_lt_of_le (emb1 z).2 hF2⟩ = ⟨(emb1 (fm.M_flip.t0 z)).1, Nat.lt_of_lt_of_le (emb1 (fm.M_flip.t0 z)).2 hF2⟩
  ht2 : ∀ z : Fin fm.M_flip.F, M_tr.t2 ⟨(emb1 z).1, Nat.lt_of_lt_of_le (emb1 z).2 hF2⟩ = ⟨(emb1 (fm.M_flip.t2 z)).1, Nat.lt_of_lt_of_le (emb1 (fm.M_flip.t2 z)).2 hF2⟩
  hse : ∀ u v : Fin fm.M_flip.F, M_tr.SameEdge ⟨(emb1 u).1, Nat.lt_of_lt_of_le (emb1 u).2 hF2⟩ ⟨(emb1 v).1, Nat.lt_of_lt_of_le (emb1 v).2 hF2⟩ ↔ fm.M_flip.SameEdge u v
  hnot_sp2_out1 : ∀ k, ¬ M1.SameFace (emb1 (split2Face k)) (emb1 fm.f_out)
  hnot_sp2_ctr1 : ∀ k, ¬ M1.SameFace (emb1 (split2Face k)) (emb1 fm.f_center)
  hnot_sp2_refs32 : ∀ (t : Fin 32) (k : Fin split2Cells.length),
    ¬ M1.SameFace (emb1 (split2Face k)) (refs32_1 t).faceA ∧ ¬ M1.SameFace (emb1 (split2Face k)) (refs32_1 t).faceB
  hf_out_app : M_tr.AppearsAround ⟨(emb1 fm.f_out).1, Nat.lt_of_lt_of_le (emb1 fm.f_out).2 hF2⟩
    ([ctx.xXL] ++ ctx.inX ++ [ctx.xXR, ctx.yYR] ++ ctx.inY ++ [ctx.yYL])
  hf_ctr_app : M_tr.AppearsAround ⟨(emb1 fm.f_center).1, Nat.lt_of_lt_of_le (emb1 fm.f_center).2 hF2⟩
    ([ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse)
  hout_ne_ctr : ¬ M_tr.SameFace ⟨(emb1 fm.f_out).1, Nat.lt_of_lt_of_le (emb1 fm.f_out).2 hF2⟩ ⟨(emb1 fm.f_center).1, Nat.lt_of_lt_of_le (emb1 fm.f_center).2 hF2⟩
  hdirectX_both : ∀ (i : Fin R.cells.length) (hi : inRecX ctx i), ¬ cc_isSplit2X ctx i →
    onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.cellData i hi.1).faceA) ∧
    onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.cellData i hi.1).faceB)
  hdirectY_both : ∀ (i : Fin R.cells.length) (hi : inRecY ctx i), ¬ cc_isSplit2Y ctx i →
    onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.cellData i hi.1).faceA) ∧
    onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.cellData i hi.1).faceB)
  hdirectX_not_sp2_1 : ∀ (i : Fin R.cells.length) (hi : inRecX ctx i) (hnsp : ¬ cc_isSplit2X ctx i) (k : Fin split2Cells.length),
    ¬ M1.SameFace (emb1 (split2Face k)) (emb1 (cc_toFlipX fm (T.cellData i hi.1).faceA (hdirectX_both i hi hnsp).1)) ∧
    ¬ M1.SameFace (emb1 (split2Face k)) (emb1 (cc_toFlipX fm (T.cellData i hi.1).faceB (hdirectX_both i hi hnsp).2))
  hdirectY_not_sp2_1 : ∀ (i : Fin R.cells.length) (hi : inRecY ctx i) (hnsp : ¬ cc_isSplit2Y ctx i) (k : Fin split2Cells.length),
    ¬ M1.SameFace (emb1 (split2Face k)) (emb1 (cc_toFlipY fm (T.cellData i hi.1).faceA (hdirectY_both i hi hnsp).1)) ∧
    ¬ M1.SameFace (emb1 (split2Face k)) (emb1 (cc_toFlipY fm (T.cellData i hi.1).faceB (hdirectY_both i hi hnsp).2))
  hsp2_face_X : ∀ (k : Fin split2Cells.length) (i : Fin R.cells.length) (hi : inRecX ctx i),
    split2Idxs[k.1]'(hsp2_len ▸ k.2) = i → split2Face k = cc_toFlipX fm (T.shrunkFace arcChoice i) hi.2
  hsp2_face_Y : ∀ (k : Fin split2Cells.length) (i : Fin R.cells.length) (hi : inRecY ctx i),
    split2Idxs[k.1]'(hsp2_len ▸ k.2) = i → split2Face k = cc_toFlipY fm (T.shrunkFace arcChoice i) hi.2
  hsp2_ports : ∀ k : Fin split2Cells.length,
    split2Cells[k].ports = R.cells[split2Idxs[k.1]'(hsp2_len ▸ k.2)].ports

private theorem cc_build_flipStep12 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY) :
    Nonempty (FlipStep12Data hs18 fm) := by
  classical
  let MX := ccMRecX ctx; let MY := ccMRecY ctx
  have hMX_MY_disj := cc_recX_recY_nodes_disj ctx
  let toFlipX := cc_toFlipX fm; let toFlipY := cc_toFlipY fm
  obtain ⟨_, _, htoFlipX_sf, _⟩ := cc_toFlipX_props fm
  obtain ⟨_, _, htoFlipY_sf, _⟩ := cc_toFlipY_props fm
  let r32_0 := cc_r32_0 fm; let a32 := cc_a32 dX dY; let b32 := cc_b32 dX dY; let cells32 := cc_cells32 dX dY
  have hr32_simple0 : ∀ t : Fin 32, fm.M_flip.IsSimpleFace (r32_0 t) := fun t => by
    dsimp only [r32_0, cc_r32_0]; split_ifs with ht
    · exact cc_isSimpleFace_of_sameFace fm.hMf_val (fm.hstripL_simple _) (fm.hrungL_props ⟨t.1, ht⟩).1
    · exact cc_isSimpleFace_of_sameFace fm.hMf_val (fm.hstripR_simple _) (fm.hrungR_props ⟨t.1 - 16, by omega⟩).1
  have hr32_labs0 : ∀ t : Fin 32,
      fm.M_flip.lab (r32_0 t) = some (a32 t) ∧ fm.M_flip.lab (fm.M_flip.t0 (r32_0 t)) = some (b32 t) := fun t => by
    dsimp only [r32_0, cc_r32_0, a32, cc_a32, b32, cc_b32]; split_ifs with ht
    · exact ⟨(fm.hrungL_props ⟨t.1, ht⟩).2.2.1, (fm.hrungL_props ⟨t.1, ht⟩).2.2.2.1⟩
    · exact ⟨(fm.hrungR_props ⟨t.1 - 16, by omega⟩).2.2.1, (fm.hrungR_props ⟨t.1 - 16, by omega⟩).2.2.2.1⟩
  have ha32_ne_b32 : ∀ t : Fin 32, a32 t ≠ b32 t := fun t heq => by
    dsimp only [a32, cc_a32, b32, cc_b32] at heq; split_ifs at heq with ht
    · have hY : MY.IsNode (dY.vL ⟨15 - t.1, by omega⟩) := by
        have hpos := dY.hΦ_pos ⟨15 - t.1, by omega⟩
        have hnl := dY.hnds_len ⟨15 - t.1, by omega⟩
        have hst := (dY.hΦ_st ⟨15 - t.1, by omega⟩ ((dY.Φ_AY ⟨15 - t.1, by omega⟩).length - 1)
          (by omega) (by omega) (by omega)).2
        have hlast := (dY.hnds_ends ⟨15 - t.1, by omega⟩).2
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
        have hidx : (dY.Φ_AY ⟨15 - t.1, by omega⟩).length - 1 + 1 = (dY.nds_AY ⟨15 - t.1, by omega⟩).length - 1 := by omega
        exact ⟨_, hst.trans (congrArg some (by simp only [hidx]; exact Option.some.inj hlast))⟩
      have hX : MX.IsNode (dX.uL ⟨15 - t.1, by omega⟩) := by
        have hpos := dX.hΦ_pos ⟨15 - t.1, by omega⟩
        have hnl := dX.hnds_len ⟨15 - t.1, by omega⟩
        have hst := (dX.hΦ_st ⟨15 - t.1, by omega⟩ 0 hpos (by omega) (by omega)).1
        have h0 := (dX.hnds_ends ⟨15 - t.1, by omega⟩).1
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h0
        exact ⟨_, hst.trans (congrArg some (Option.some.inj h0))⟩
      exact hMX_MY_disj _ (heq ▸ hX) hY
    · have hX : MX.IsNode (dX.uR ⟨15 - (t.1 - 16), by omega⟩) := by
        have hpos := dX.hΦ_pos ⟨15 - (t.1 - 16), by omega⟩
        have hnl := dX.hnds_len ⟨15 - (t.1 - 16), by omega⟩
        have hst := (dX.hΦ_st ⟨15 - (t.1 - 16), by omega⟩ ((dX.Φ_AX ⟨15 - (t.1 - 16), by omega⟩).length - 1)
          (by omega) (by omega) (by omega)).2
        have hl := (dX.hnds_ends ⟨15 - (t.1 - 16), by omega⟩).2
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
        have hidx : (dX.Φ_AX ⟨15 - (t.1 - 16), by omega⟩).length - 1 + 1 = (dX.nds_AX ⟨15 - (t.1 - 16), by omega⟩).length - 1 := by omega
        exact ⟨_, hst.trans (congrArg some (by simp only [hidx]; exact Option.some.inj hl))⟩
      have hY : MY.IsNode (dY.vR ⟨15 - (t.1 - 16), by omega⟩) := by
        have hpos := dY.hΦ_pos ⟨15 - (t.1 - 16), by omega⟩
        have hnl := dY.hnds_len ⟨15 - (t.1 - 16), by omega⟩
        have hst := (dY.hΦ_st ⟨15 - (t.1 - 16), by omega⟩ 0 hpos (by omega) (by omega)).1
        have h0 := (dY.hnds_ends ⟨15 - (t.1 - 16), by omega⟩).1
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h0
        exact ⟨_, hst.trans (congrArg some (Option.some.inj h0))⟩
      exact hMX_MY_disj _ hX (heq ▸ hY)
  have hr32_lab_step0 : ∀ t : Fin 32, fm.M_flip.lab (fm.M_flip.faceStep (r32_0 t)) = some (b32 t) := fun t => by
    change fm.M_flip.lab (fm.M_flip.t1 (fm.M_flip.t0 (r32_0 t))) = some (b32 t)
    rw [(fm.hMf_val.2.1 _).1]; exact (hr32_labs0 t).2
  have hr32_fl2 : ∀ t : Fin 32, 2 ≤ fm.M_flip.faceLength (r32_0 t) := fun t => by
    have hpos : 0 < fm.M_flip.faceLength (r32_0 t) := fm.hMf_val.1.faceLength_pos (r32_0 t)
    by_contra hlt
    have h1 : fm.M_flip.faceLength (r32_0 t) = 1 := by omega
    have hst : fm.M_flip.faceStep (r32_0 t) = r32_0 t := by
      have := fm.M_flip.toMap.faceStep_iterate_faceLength (r32_0 t); rwa [h1, Function.iterate_one] at this
    have := (hr32_labs0 t).1.symm.trans (hst ▸ hr32_lab_step0 t)
    exact ha32_ne_b32 t (Option.some.inj this)
  have hr32_disj0 : ∀ t₁ t₂ : Fin 32, t₁ ≠ t₂ → ¬ fm.M_flip.SameFace (r32_0 t₁) (r32_0 t₂) := by
    intro t₁ t₂ hne hsf
    dsimp only [r32_0, cc_r32_0] at hsf
    split_ifs at hsf with h1 h2 h2
    · exact fm.hstripL_disj (⟨t₁.1, h1⟩ : Fin 16).castSucc (⟨t₂.1, h2⟩ : Fin 16).castSucc
        (fun e => hne (Fin.ext (by simpa using congrArg Fin.val e)))
        ((fm.hrungL_props _).1.trans (hsf.trans (fm.hrungL_props _).1.symm))
    · exact fm.hstripL_R _ _ ((fm.hrungL_props _).1.trans (hsf.trans (fm.hrungR_props _).1.symm))
    · exact fm.hstripL_R _ _ ((fm.hrungL_props _).1.trans (hsf.symm.trans (fm.hrungR_props _).1.symm))
    · exact fm.hstripR_disj (⟨t₁.1 - 16, by omega⟩ : Fin 16).castSucc (⟨t₂.1 - 16, by omega⟩ : Fin 16).castSucc
        (fun e => hne (Fin.ext (by have := congrArg Fin.val e; simp at this; omega)))
        ((fm.hrungR_props _).1.trans (hsf.trans (fm.hrungR_props _).1.symm))
  have hr32_se_disj0 : ∀ t₁ t₂ : Fin 32, t₁ ≠ t₂ → ¬ fm.M_flip.SameEdge (r32_0 t₁) (r32_0 t₂) := by
    intro t₁ t₂ hne hse
    dsimp only [r32_0, cc_r32_0] at hse
    split_ifs at hse with h1 h2 h2
    · exact fm.hrung_se_disj.2.2.2.2.1 ⟨t₁.1, h1⟩ ⟨t₂.1, h2⟩
        (fun e => by have := congrArg Fin.val e; exact hne (Fin.ext this)) hse
    · exact fm.hrung_se_disj.2.2.2.2.2.2 ⟨t₁.1, h1⟩ ⟨t₂.1 - 16, by omega⟩ hse
    · exact fm.hrung_se_disj.2.2.2.2.2.2 ⟨t₂.1, h2⟩ ⟨t₁.1 - 16, by omega⟩ hse.symm
    · exact fm.hrung_se_disj.2.2.2.2.2.1 ⟨t₁.1 - 16, by omega⟩ ⟨t₂.1 - 16, by omega⟩
        (fun e => hne (Fin.ext (by have := congrArg Fin.val e; simp at this; omega))) hse
  obtain ⟨M1, emb1, ch32_1, refs32_1, hM1_val, hM1_chi_eq, h1_node, h1_lab, h1_t0, h1_t2, h1_se,
    h1_ch_new, h1_ch_disj, h1_ch_eq, h1_unt, h1_refs_disj, h1_sfs⟩ :=
    cc_addTwoGonList 32 fm.hMf_val r32_0 a32 b32 cells32 hr32_simple0 hr32_fl2
      (fun t => (hr32_labs0 t).1) hr32_lab_step0 ha32_ne_b32 (fun _ => rfl) hr32_disj0 hr32_se_disj0
  have hM1_chi : M1.eulerChar = 2 := hM1_chi_eq.trans fm.hMf_chi
  -- Faces of `fm.M_flip` untouched by `r32_0`:
  have hnot_r32_out : ∀ t : Fin 32, ¬ fm.M_flip.SameFace (r32_0 t) fm.f_out := fun t h => by
    dsimp only [r32_0, cc_r32_0] at h; split_ifs at h
    · exact (fm.hstripL_out_ctr _).1 ((fm.hrungL_props _).1.trans h)
    · exact (fm.hstripR_out_ctr _).1 ((fm.hrungR_props _).1.trans h)
  have hnot_r32_ctr : ∀ t : Fin 32, ¬ fm.M_flip.SameFace (r32_0 t) fm.f_center := fun t h => by
    dsimp only [r32_0, cc_r32_0] at h; split_ifs at h
    · exact (fm.hstripL_out_ctr _).2 ((fm.hrungL_props _).1.trans h)
    · exact (fm.hstripR_out_ctr _).2 ((fm.hrungR_props _).1.trans h)
  have hnot_r32_embX : ∀ t a ha, ¬ fm.M_flip.SameFace (r32_0 t) (fm.embX a ha) := fun t a ha h => by
    dsimp only [r32_0, cc_r32_0] at h; split_ifs at h
    · exact (fm.hstripL_XY _).1 a ha ((fm.hrungL_props _).1.trans h)
    · exact (fm.hstripR_XY _).1 a ha ((fm.hrungR_props _).1.trans h)
  have hnot_r32_embY : ∀ t b hb, ¬ fm.M_flip.SameFace (r32_0 t) (fm.embY b hb) := fun t b hb h => by
    dsimp only [r32_0, cc_r32_0] at h; split_ifs at h
    · exact (fm.hstripL_XY _).2 b hb ((fm.hrungL_props _).1.trans h)
    · exact (fm.hstripR_XY _).2 b hb ((fm.hrungR_props _).1.trans h)
  -- Step 2: Identify boundary-split 2-terminal cells of `inRecX ∪ inRecY` and apply
  -- `refineTwoPortList` on `M1` (`M1 → M_tr`):
  let isSplit2X := cc_isSplit2X ctx
  let isSplit2Y := cc_isSplit2Y ctx
  let split2Idxs : List (Fin R.cells.length) :=
    (List.finRange R.cells.length).filter fun i => decide (isSplit2X i ∨ isSplit2Y i)
  have hsp2_nd : split2Idxs.Nodup := (List.nodup_finRange _).filter _
  have hsp2_mem : ∀ i : Fin R.cells.length, i ∈ split2Idxs ↔ isSplit2X i ∨ isSplit2Y i := fun i => by
    simp [split2Idxs]
  let split2Cells : List Cell := split2Idxs.map fun i => R.cells[i]
  have hsp2_len : split2Cells.length = split2Idxs.length := by simp [split2Cells]
  let split2Face : Fin split2Cells.length → Fin fm.M_flip.F := fun k =>
    let i := split2Idxs[k.1]'(hsp2_len ▸ k.2)
    if hiX : inRecX ctx i then toFlipX (T.shrunkFace arcChoice i) hiX.2
    else
      have hiY : inRecY ctx i := by
        rcases (hsp2_mem i).mp (List.getElem_mem _) with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hiX h).elim
        · exact h
      toFlipY (T.shrunkFace arcChoice i) hiY.2
  let split2Face1 : Fin split2Cells.length → Fin M1.F := fun k => emb1 (split2Face k)
  have hnot_r32_sp2 : ∀ (k : Fin split2Cells.length) (t : Fin 32), ¬ fm.M_flip.SameFace (r32_0 t) (split2Face k) := by
    intro k t
    by_cases hiX : inRecX ctx (split2Idxs[k.1]'(hsp2_len ▸ k.2))
    · simp only [split2Face, dite_eq_left hiX]; exact hnot_r32_embX t _ _
    · simp only [split2Face, dite_eq_right hiX]; exact hnot_r32_embY t _ _
  have hsp2_cs : ∀ k : Fin split2Cells.length,
      split2Cells[k].ports.length = 2 ∧ split2Cells[k].ports.Nodup ∧
      fm.M_flip.AppearsAround (split2Face k) split2Cells[k].ports := by
    intro k
    have hck : split2Cells[k] = R.cells[split2Idxs[k.1]'(hsp2_len ▸ k.2)] := by simp [split2Cells]
    rw [hck]
    have hmem := (hsp2_mem (split2Idxs[k.1]'(hsp2_len ▸ k.2))).mp (List.getElem_mem (hsp2_len ▸ k.2))
    have hlen2 : R.cells[split2Idxs[k.1]'(hsp2_len ▸ k.2)].ports.length = 2 := by
      rcases hmem with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
    refine ⟨hlen2, (hR.cell_props (List.getElem_mem (split2Idxs[k.1]'(hsp2_len ▸ k.2)).2)).1, ?_⟩
    have happT := cc_shrunkFace_appearsAround T hR hCyl arcChoice (split2Idxs[k.1]'(hsp2_len ▸ k.2))
    have hno_out : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice (split2Idxs[k.1]'(hsp2_len ▸ k.2))) :=
      fun h => cc_shrunkFace_ne_outer T arcChoice _ h.symm
    have happR := (ctx.rim.hMr_unt _ hno_out).2.2.2 _ happT
    by_cases hiX : inRecX ctx (split2Idxs[k.1]'(hsp2_len ▸ k.2))
    · simp only [split2Face, dite_eq_left hiX]
      exact fm.hembX_app _ _ _ (NodeMap.splitSide_appearsAround_inSide ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle hiX.2 happR)
    · have hiY : inRecY ctx (split2Idxs[k.1]'(hsp2_len ▸ k.2)) := by
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hiX h).elim
        · exact h
      simp only [split2Face, dite_eq_right hiX]
      exact fm.hembY_app _ _ _ (NodeMap.splitSide_appearsAround_inSide ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle hiY.2 happR)
  have hsp2_cs1 : ∀ k : Fin split2Cells.length,
      split2Cells[k].ports.length = 2 ∧ split2Cells[k].ports.Nodup ∧
      M1.AppearsAround (split2Face1 k) split2Cells[k].ports := fun k =>
    ⟨(hsp2_cs k).1, (hsp2_cs k).2.1, (h1_unt _ (hnot_r32_sp2 k)).2.2.2.2.2 _ (hsp2_cs k).2.2⟩
  have hsp2_disj : ∀ k₁ k₂ : Fin split2Cells.length, k₁ ≠ k₂ →
      ¬ fm.M_flip.SameFace (split2Face k₁) (split2Face k₂) := by
    intro k₁ k₂ hne
    have hi_ne : split2Idxs[k₁.1]'(hsp2_len ▸ k₁.2) ≠ split2Idxs[k₂.1]'(hsp2_len ▸ k₂.2) :=
      fun h => hne (Fin.ext ((hsp2_nd.getElem_inj_iff).mp h))
    have hno1 : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice (split2Idxs[k₁.1]'(hsp2_len ▸ k₁.2))) :=
      fun h => cc_shrunkFace_ne_outer T arcChoice _ h.symm
    by_cases h1 : inRecX ctx (split2Idxs[k₁.1]'(hsp2_len ▸ k₁.2)) <;>
    by_cases h2 : inRecX ctx (split2Idxs[k₂.1]'(hsp2_len ▸ k₂.2))
    · simp only [split2Face, dite_eq_left h1, dite_eq_left h2]
      rw [htoFlipX_sf _ h1.2 _ h2.2 hno1]; exact cc_shrunkFace_disj T arcChoice hi_ne
    · simp only [split2Face, dite_eq_left h1, dite_eq_right h2]; exact fm.hdisj_X_Y _ _ _ _
    · simp only [split2Face, dite_eq_right h1, dite_eq_left h2]; exact fun h => fm.hdisj_X_Y _ _ _ _ h.symm
    · have h1Y : inRecY ctx (split2Idxs[k₁.1]'(hsp2_len ▸ k₁.2)) := by
        have hk1 : k₁.1 < split2Idxs.length := hsp2_len ▸ k₁.2
        rcases (hsp2_mem _).mp (List.getElem_mem hk1) with ⟨h, _⟩ | ⟨h, _⟩
        · exact (h1 h).elim
        · exact h
      have h2Y : inRecY ctx (split2Idxs[k₂.1]'(hsp2_len ▸ k₂.2)) := by
        have hk2 : k₂.1 < split2Idxs.length := hsp2_len ▸ k₂.2
        rcases (hsp2_mem _).mp (List.getElem_mem hk2) with ⟨h, _⟩ | ⟨h, _⟩
        · exact (h2 h).elim
        · exact h
      simp only [split2Face, dite_eq_right h1, dite_eq_right h2]
      rw [htoFlipY_sf _ h1Y.2 _ h2Y.2 hno1]; exact cc_shrunkFace_disj T arcChoice hi_ne
  have hsp2_disj1 : ∀ k₁ k₂ : Fin split2Cells.length, k₁ ≠ k₂ →
      ¬ M1.SameFace (split2Face1 k₁) (split2Face1 k₂) := fun k₁ k₂ hne h =>
    hsp2_disj k₁ k₂ hne (((h1_unt _ (hnot_r32_sp2 k₁)).2.1 _).mp h)
  obtain ⟨M_tr, hF2, refs2, hMtr_val, hMtr_chi, h2_lab, h2_node, h2_t0, h2_t2, h2_se, h2_unt,
    h2_refs_unt, h2_refs_disj, h2_ch_old, h2_ch_disj, h2_sfs, h2_refs_sfs⟩ :=
    refineTwoPortList split2Cells hM1_val hM1_chi split2Face1 hsp2_cs1 hsp2_disj1
  let emb2 : Fin M1.F → Fin M_tr.F := fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF2⟩
  let emb : Fin fm.M_flip.F → Fin M_tr.F := fun z => emb2 (emb1 z)
  have hnode_iff : ∀ u, M_tr.IsNode u ↔ fm.M_flip.IsNode u := fun u => (h2_node u).trans (h1_node u)
  have hlab : ∀ z, M_tr.lab (emb z) = fm.M_flip.lab z := fun z => (h2_lab _).trans (h1_lab z)
  have ht0 : ∀ z, M_tr.t0 (emb z) = emb (fm.M_flip.t0 z) := fun z => (h2_t0 _).trans (congrArg emb2 (h1_t0 z))
  have ht2 : ∀ z, M_tr.t2 (emb z) = emb (fm.M_flip.t2 z) := fun z => (h2_t2 _).trans (congrArg emb2 (h1_t2 z))
  have hse : ∀ u v, M_tr.SameEdge (emb u) (emb v) ↔ fm.M_flip.SameEdge u v := fun u v => (h2_se _ _).trans (h1_se u v)
  -- Helper: faces untouched by `split2Face1` in `M1`:
  have hnot_sp2_out : ∀ k, ¬ fm.M_flip.SameFace (split2Face k) fm.f_out := fun k => by
    by_cases hiX : inRecX ctx (split2Idxs[k.1]'(hsp2_len ▸ k.2))
    · simp only [split2Face, dite_eq_left hiX]; exact fm.hdisj_X_out _ _
    · simp only [split2Face, dite_eq_right hiX]; exact fm.hdisj_Y_out _ _
  have hnot_sp2_ctr : ∀ k, ¬ fm.M_flip.SameFace (split2Face k) fm.f_center := fun k => by
    by_cases hiX : inRecX ctx (split2Idxs[k.1]'(hsp2_len ▸ k.2))
    · simp only [split2Face, dite_eq_left hiX]; exact fm.hdisj_X_ctr _ _
    · simp only [split2Face, dite_eq_right hiX]; exact fm.hdisj_Y_ctr _ _
  have hnot_sp2_out1 : ∀ k, ¬ M1.SameFace (split2Face1 k) (emb1 fm.f_out) := fun k h =>
    hnot_sp2_out k (((h1_unt _ (hnot_r32_sp2 k)).2.1 _).mp h)
  have hnot_sp2_ctr1 : ∀ k, ¬ M1.SameFace (split2Face1 k) (emb1 fm.f_center) := fun k h =>
    hnot_sp2_ctr k (((h1_unt _ (hnot_r32_sp2 k)).2.1 _).mp h)
  have hnot_sp2_refs32 : ∀ (t : Fin 32) (k : Fin split2Cells.length),
      ¬ M1.SameFace (split2Face1 k) (refs32_1 t).faceA ∧ ¬ M1.SameFace (split2Face1 k) (refs32_1 t).faceB :=
    fun t k => ⟨fun h => ((h1_unt _ (hnot_r32_sp2 k)).1 t).1 h.symm,
                fun h => ((h1_unt _ (hnot_r32_sp2 k)).1 t).2 h.symm⟩
  -- Helper: outer & center `AppearsAround` and disjointness in `M_tr`:
  have hf_out_app : M_tr.AppearsAround (emb fm.f_out) ([ctx.xXL] ++ ctx.inX ++ [ctx.xXR, ctx.yYR] ++ ctx.inY ++ [ctx.yYL]) := by
    have h0 : fm.M_flip.AppearsAround fm.f_out ([ctx.xXL] ++ ctx.inX ++ [ctx.xXR, ctx.yYR] ++ ctx.inY ++ [ctx.yYL]) :=
      cc_appearsAround_of_faceLabs fm.hlabs_out
    exact (h2_unt _ hnot_sp2_out1).2.2 _ ((h1_unt fm.f_out hnot_r32_out).2.2.2.2.2 _ h0)
  have hf_ctr_app : M_tr.AppearsAround (emb fm.f_center) ([ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse) := by
    have h0 : fm.M_flip.AppearsAround fm.f_center ([ctx.vXL, ctx.vYL] ++ ctx.inG0Y.reverse ++ [ctx.vYR, ctx.vXR] ++ ctx.inG0X.reverse) :=
      cc_appearsAround_of_faceLabs fm.hlabs_ctr
    exact (h2_unt _ hnot_sp2_ctr1).2.2 _ ((h1_unt fm.f_center hnot_r32_ctr).2.2.2.2.2 _ h0)
  have hout_ne_ctr : ¬ M_tr.SameFace (emb fm.f_out) (emb fm.f_center) := fun h =>
    fm.hout_ne_ctr (((h1_unt fm.f_out hnot_r32_out).2.1 _).mp (((h2_unt _ hnot_sp2_out1).1 _).mp h))
  -- Step 3: Build `CellRefinement` for every `idx : FlipOrdIdx ctx` in `M_tr`!
  -- 3a. Direct lift for `i ∈ inRecX` with `¬ isSplit2X i`:
  have hdirectX_both : ∀ (i : Fin R.cells.length) (hi : inRecX ctx i), ¬ isSplit2X i →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.cellData i hi.1).faceA) ∧
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.cellData i hi.1).faceB) := by
    intro i hi hnsp
    have hs := hi.2
    simp only [TracedMap.shrunkFace, dite_eq_right hi.1] at hs
    by_cases hlen2 : R.cells[i].ports.length = 2
    · have hother : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X
          (ctx.rim.embR (if arcChoice i then (T.cellData i hi.1).faceA else (T.cellData i hi.1).faceB)) := by
        by_contra hno; exact hnsp ⟨hi, hlen2, hno⟩
      cases harc : arcChoice i <;> simp only [harc, Bool.false_eq_true, ↓reduceIte] at hs hother
      · exact ⟨hs, hother⟩
      · exact ⟨hother, hs⟩
    · have hfeq := (T.cellData i hi.1).faceB_eq_of_ne_two hlen2
      cases harc : arcChoice i <;> simp only [harc, Bool.false_eq_true, ↓reduceIte, hfeq] at hs ⊢
      · exact ⟨hs, hs⟩
      · exact ⟨hs, hs⟩
  have hdirectY_both : ∀ (i : Fin R.cells.length) (hi : inRecY ctx i), ¬ isSplit2Y i →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.cellData i hi.1).faceA) ∧
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.cellData i hi.1).faceB) := by
    intro i hi hnsp
    have hs := hi.2
    simp only [TracedMap.shrunkFace, dite_eq_right hi.1] at hs
    by_cases hlen2 : R.cells[i].ports.length = 2
    · have hother : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y
          (ctx.rim.embR (if arcChoice i then (T.cellData i hi.1).faceA else (T.cellData i hi.1).faceB)) := by
        by_contra hno; exact hnsp ⟨hi, hlen2, hno⟩
      cases harc : arcChoice i <;> simp only [harc, Bool.false_eq_true, ↓reduceIte] at hs hother
      · exact ⟨hs, hother⟩
      · exact ⟨hother, hs⟩
    · have hfeq := (T.cellData i hi.1).faceB_eq_of_ne_two hlen2
      cases harc : arcChoice i <;> simp only [harc, Bool.false_eq_true, ↓reduceIte, hfeq] at hs ⊢
      · exact ⟨hs, hs⟩
      · exact ⟨hs, hs⟩
  -- Non-split2 `inRecX` / `inRecY` faces are untouched by `split2Face1` in `M1`:
  have hdirectX_not_sp2 : ∀ (i : Fin R.cells.length) (hi : inRecX ctx i) (hnsp : ¬ isSplit2X i) (k : Fin split2Cells.length),
      ¬ fm.M_flip.SameFace (split2Face k) (toFlipX (T.cellData i hi.1).faceA (hdirectX_both i hi hnsp).1) ∧
      ¬ fm.M_flip.SameFace (split2Face k) (toFlipX (T.cellData i hi.1).faceB (hdirectX_both i hi hnsp).2) := by
    intro i hi hnsp k
    have hik_ne : split2Idxs[k.1]'(hsp2_len ▸ k.2) ≠ i := fun heq => by
      rcases (hsp2_mem _).mp (List.getElem_mem _) with h | ⟨hY, _⟩
      · exact hnsp (heq ▸ h)
      · exact inRecX_disj_inRecY ctx hi (heq ▸ hY)
    have hik_ctr : (split2Idxs[k.1]'(hsp2_len ▸ k.2)).1 ≠ R.center := by
      rcases (hsp2_mem _).mp (List.getElem_mem _) with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.1
    have hno_k : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice (split2Idxs[k.1]'(hsp2_len ▸ k.2))) :=
      fun h => cc_shrunkFace_ne_outer T arcChoice _ h.symm
    have hdj := T.cells_face_disjoint (split2Idxs[k.1]'(hsp2_len ▸ k.2)) i hik_ctr hi.1 hik_ne
    by_cases hkX : inRecX ctx (split2Idxs[k.1]'(hsp2_len ▸ k.2))
    · simp only [split2Face, dite_eq_left hkX]
      rw [htoFlipX_sf _ hkX.2 _ (hdirectX_both i hi hnsp).1 hno_k,
          htoFlipX_sf _ hkX.2 _ (hdirectX_both i hi hnsp).2 hno_k]
      simp only [TracedMap.shrunkFace, dite_eq_right hik_ctr]
      split_ifs
      · exact ⟨hdj.2.2.1, hdj.2.2.2⟩
      · exact ⟨hdj.1, hdj.2.1⟩
    · simp only [split2Face, dite_eq_right hkX]
      exact ⟨fun h => fm.hdisj_X_Y _ _ _ _ h.symm, fun h => fm.hdisj_X_Y _ _ _ _ h.symm⟩
  have hdirectY_not_sp2 : ∀ (i : Fin R.cells.length) (hi : inRecY ctx i) (hnsp : ¬ isSplit2Y i) (k : Fin split2Cells.length),
      ¬ fm.M_flip.SameFace (split2Face k) (toFlipY (T.cellData i hi.1).faceA (hdirectY_both i hi hnsp).1) ∧
      ¬ fm.M_flip.SameFace (split2Face k) (toFlipY (T.cellData i hi.1).faceB (hdirectY_both i hi hnsp).2) := by
    intro i hi hnsp k
    have hik_ne : split2Idxs[k.1]'(hsp2_len ▸ k.2) ≠ i := fun heq => by
      rcases (hsp2_mem _).mp (List.getElem_mem _) with ⟨hX, _⟩ | h
      · exact inRecX_disj_inRecY ctx (heq ▸ hX) hi
      · exact hnsp (heq ▸ h)
    have hik_ctr : (split2Idxs[k.1]'(hsp2_len ▸ k.2)).1 ≠ R.center := by
      rcases (hsp2_mem _).mp (List.getElem_mem _) with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.1
    have hno_k : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice (split2Idxs[k.1]'(hsp2_len ▸ k.2))) :=
      fun h => cc_shrunkFace_ne_outer T arcChoice _ h.symm
    have hdj := T.cells_face_disjoint (split2Idxs[k.1]'(hsp2_len ▸ k.2)) i hik_ctr hi.1 hik_ne
    by_cases hkX : inRecX ctx (split2Idxs[k.1]'(hsp2_len ▸ k.2))
    · simp only [split2Face, dite_eq_left hkX]
      exact ⟨fm.hdisj_X_Y _ _ _ _, fm.hdisj_X_Y _ _ _ _⟩
    · have hkY : inRecY ctx (split2Idxs[k.1]'(hsp2_len ▸ k.2)) := by
        have hklt : k.1 < split2Idxs.length := hsp2_len ▸ k.2
        rcases (hsp2_mem _).mp (List.getElem_mem hklt) with ⟨h, _⟩ | ⟨h, _⟩
        · exact (hkX h).elim
        · exact h
      simp only [split2Face, dite_eq_right hkX]
      rw [htoFlipY_sf _ hkY.2 _ (hdirectY_both i hi hnsp).1 hno_k,
          htoFlipY_sf _ hkY.2 _ (hdirectY_both i hi hnsp).2 hno_k]
      simp only [TracedMap.shrunkFace, dite_eq_right hik_ctr]
      split_ifs
      · exact ⟨hdj.2.2.1, hdj.2.2.2⟩
      · exact ⟨hdj.1, hdj.2.1⟩
  have hdirectX_not_sp2_1 : ∀ (i : Fin R.cells.length) (hi : inRecX ctx i) (hnsp : ¬ isSplit2X i) (k : Fin split2Cells.length),
      ¬ M1.SameFace (split2Face1 k) (emb1 (toFlipX (T.cellData i hi.1).faceA (hdirectX_both i hi hnsp).1)) ∧
      ¬ M1.SameFace (split2Face1 k) (emb1 (toFlipX (T.cellData i hi.1).faceB (hdirectX_both i hi hnsp).2)) :=
    fun i hi hnsp k =>
      ⟨fun h => (hdirectX_not_sp2 i hi hnsp k).1 (((h1_unt _ (hnot_r32_sp2 k)).2.1 _).mp h),
       fun h => (hdirectX_not_sp2 i hi hnsp k).2 (((h1_unt _ (hnot_r32_sp2 k)).2.1 _).mp h)⟩
  have hdirectY_not_sp2_1 : ∀ (i : Fin R.cells.length) (hi : inRecY ctx i) (hnsp : ¬ isSplit2Y i) (k : Fin split2Cells.length),
      ¬ M1.SameFace (split2Face1 k) (emb1 (toFlipY (T.cellData i hi.1).faceA (hdirectY_both i hi hnsp).1)) ∧
      ¬ M1.SameFace (split2Face1 k) (emb1 (toFlipY (T.cellData i hi.1).faceB (hdirectY_both i hi hnsp).2)) :=
    fun i hi hnsp k =>
      ⟨fun h => (hdirectY_not_sp2 i hi hnsp k).1 (((h1_unt _ (hnot_r32_sp2 k)).2.1 _).mp h),
       fun h => (hdirectY_not_sp2 i hi hnsp k).2 (((h1_unt _ (hnot_r32_sp2 k)).2.1 _).mp h)⟩
  refine ⟨⟨M1, hM1_val, emb1, ch32_1, refs32_1, ha32_ne_b32, hr32_se_disj0,
    h1_ch_new, h1_ch_disj, h1_ch_eq, h1_unt, h1_refs_disj, h1_sfs,
    hnot_r32_out, hnot_r32_ctr, hnot_r32_embX, hnot_r32_embY,
    split2Idxs, split2Cells, hsp2_nd, hsp2_mem, hsp2_len, split2Face, hnot_r32_sp2,
    M_tr, hF2, refs2, hMtr_val, hMtr_chi, h2_lab, h2_t0, h2_t2, h2_se, h2_unt,
    h2_refs_unt, h2_refs_disj, h2_ch_old, h2_ch_disj, h2_sfs, h2_refs_sfs,
    hnode_iff, hlab, ht0, ht2, hse, hnot_sp2_out1, hnot_sp2_ctr1, hnot_sp2_refs32,
    hf_out_app, hf_ctr_app, hout_ne_ctr,
    hdirectX_both, hdirectY_both, hdirectX_not_sp2_1, hdirectY_not_sp2_1,
    fun k i hi hgk => by dsimp only [split2Face]; subst hgk; exact dite_eq_left hi,
    fun k i hi hgk => by
      dsimp only [split2Face]; subst hgk
      exact dite_eq_right (fun hX => inRecX_disj_inRecY ctx hX hi),
    fun k => congrArg Cell.ports (List.getElem_map _)⟩⟩

private noncomputable def cc_flipRef {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY}
    (s12 : FlipStep12Data hs18 fm) :
    ∀ idx : FlipOrdIdx ctx, CellRefinement s12.M_tr ⟨idx.ports dX dY, [], [], 0⟩ :=
  let emb2 : Fin s12.M1.F → Fin s12.M_tr.F := fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 s12.hF2⟩
  let emb : Fin fm.M_flip.F → Fin s12.M_tr.F := fun z => emb2 (s12.emb1 z)
  let mkDirectX (i : Fin R.cells.length) (hi : inRecX ctx i) (hnsp : ¬ cc_isSplit2X ctx i) :
      CellRefinement s12.M_tr R.cells[i] :=
    cc_mkDirectX fm emb s12.hlab s12.ht0 s12.ht2 s12.hse i hi (s12.hdirectX_both i hi hnsp).1 (s12.hdirectX_both i hi hnsp).2
      (fun v => ((s12.h2_unt _ fun k => (s12.hdirectX_not_sp2_1 i hi hnsp k).1).1 (s12.emb1 v)).trans
        ((s12.h1_unt _ fun t => s12.hnot_r32_embX t _ _).2.1 v))
      (fun z hz => by
        obtain ⟨z1, rfl, hz1⟩ := (s12.h2_unt _ fun k => (s12.hdirectX_not_sp2_1 i hi hnsp k).1).2.1 z hz
        obtain ⟨z0, rfl, hz0⟩ := (s12.h1_unt _ fun t => s12.hnot_r32_embX t _ _).2.2.1 z1 hz1
        exact ⟨z0, rfl, hz0⟩)
      (fun v => ((s12.h2_unt _ fun k => (s12.hdirectX_not_sp2_1 i hi hnsp k).2).1 (s12.emb1 v)).trans
        ((s12.h1_unt _ fun t => s12.hnot_r32_embX t _ _).2.1 v))
  let mkDirectY (i : Fin R.cells.length) (hi : inRecY ctx i) (hnsp : ¬ cc_isSplit2Y ctx i) :
      CellRefinement s12.M_tr R.cells[i] :=
    cc_mkDirectY fm emb s12.hlab s12.ht0 s12.ht2 s12.hse i hi (s12.hdirectY_both i hi hnsp).1 (s12.hdirectY_both i hi hnsp).2
      (fun v => ((s12.h2_unt _ fun k => (s12.hdirectY_not_sp2_1 i hi hnsp k).1).1 (s12.emb1 v)).trans
        ((s12.h1_unt _ fun t => s12.hnot_r32_embY t _ _).2.1 v))
      (fun z hz => by
        obtain ⟨z1, rfl, hz1⟩ := (s12.h2_unt _ fun k => (s12.hdirectY_not_sp2_1 i hi hnsp k).1).2.1 z hz
        obtain ⟨z0, rfl, hz0⟩ := (s12.h1_unt _ fun t => s12.hnot_r32_embY t _ _).2.2.1 z1 hz1
        exact ⟨z0, rfl, hz0⟩)
      (fun v => ((s12.h2_unt _ fun k => (s12.hdirectY_not_sp2_1 i hi hnsp k).2).1 (s12.emb1 v)).trans
        ((s12.h1_unt _ fun t => s12.hnot_r32_embY t _ _).2.1 v))
  let mkRung32 (t : Fin 32) : CellRefinement s12.M_tr (cc_cells32 dX dY t) :=
    cc_lift_cellRef (s12.refs32_1 t) emb2 s12.h2_lab s12.h2_t0
      (fun z => (s12.h2_unt _ fun k => (s12.hnot_sp2_refs32 t k).1).1 z)
      (fun z => (s12.h2_unt _ fun k => (s12.hnot_sp2_refs32 t k).2).1 z)
      (fun z hz => (s12.h2_unt _ fun k => (s12.hnot_sp2_refs32 t k).1).2.1 z hz)
      (fun _ _ _ _ _ _ _ _ _ _ => s12.h2_se _ _)
      (fun u v h => (s12.h2_se u v).mpr h)
      (fun h2 a ha b hb hne => by
        rw [s12.h2_t2]
        exact ((s12.h2_unt _ fun k => (s12.hnot_sp2_refs32 t k).2).1 _).mpr
          ((s12.refs32_1 t).chord_t2_faceB_of_two h2 a ha b hb hne).symm |>.symm)
      (fun h3 => by simp [cc_cells32] at h3)
  fun idx =>
    match idx with
    | .inX i hi =>
      letI := Classical.dec (cc_isSplit2X ctx i)
      if hsp : cc_isSplit2X ctx i then
        have hmem : i ∈ s12.split2Idxs := (s12.hsp2_mem i).mpr (Or.inl hsp)
        let k : Fin s12.split2Cells.length := ⟨s12.split2Idxs.idxOf i, s12.hsp2_len.symm ▸ List.idxOf_lt_length_iff.mpr hmem⟩
        have hpeq : s12.split2Cells[k].ports = R.cells[i].ports :=
          (s12.hsp2_ports k).trans (congrArg (fun j : Fin R.cells.length => R.cells[j].ports)
            (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)))
        cc_cellRef_of_ports_eq hpeq (s12.refs2 k)
      else
        cc_cellRef_of_ports_eq (c₁ := R.cells[i]) rfl (mkDirectX i hi hsp)
    | .inY i hi =>
      letI := Classical.dec (cc_isSplit2Y ctx i)
      if hsp : cc_isSplit2Y ctx i then
        have hmem : i ∈ s12.split2Idxs := (s12.hsp2_mem i).mpr (Or.inr hsp)
        let k : Fin s12.split2Cells.length := ⟨s12.split2Idxs.idxOf i, s12.hsp2_len.symm ▸ List.idxOf_lt_length_iff.mpr hmem⟩
        have hpeq : s12.split2Cells[k].ports = R.cells[i].ports :=
          (s12.hsp2_ports k).trans (congrArg (fun j : Fin R.cells.length => R.cells[j].ports)
            (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)))
        cc_cellRef_of_ports_eq hpeq (s12.refs2 k)
      else
        cc_cellRef_of_ports_eq (c₁ := R.cells[i]) rfl (mkDirectY i hi hsp)
    | .rungL j =>
      cc_cellRef_of_ports_eq (by dsimp only [cc_cells32, cc_a32, cc_b32, FlipOrdIdx.ports]; simp [j.2])
        (mkRung32 ⟨j.1, by omega⟩)
    | .rungR j =>
      cc_cellRef_of_ports_eq (by
        have hj := j.2
        have hnot : ¬ (16 + j.1 < 16) := by omega
        have hsub : 16 + j.1 - 16 = j.1 := by omega
        dsimp only [cc_cells32, cc_a32, cc_b32, FlipOrdIdx.ports]; simp [hnot, hsub])
        (mkRung32 ⟨16 + j.1, by omega⟩)

private lemma cc_flipRef_prov {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY}
    (s12 : FlipStep12Data hs18 fm) (idx : FlipOrdIdx ctx) :
    let emb2 : Fin s12.M1.F → Fin s12.M_tr.F := fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 s12.hF2⟩
    let emb : Fin fm.M_flip.F → Fin s12.M_tr.F := fun z => emb2 (s12.emb1 z)
    let ref := cc_flipRef s12
    (∃ (i : Fin R.cells.length) (hi : inRecX ctx i) (hnsp : ¬ cc_isSplit2X ctx i),
      idx = .inX i hi ∧
      (ref idx).faceA = emb (cc_toFlipX fm (T.cellData i hi.1).faceA (s12.hdirectX_both i hi hnsp).1) ∧
      (ref idx).faceB = emb (cc_toFlipX fm (T.cellData i hi.1).faceB (s12.hdirectX_both i hi hnsp).2) ∧
      (∀ a ∈ idx.ports dX dY, ∀ b ∈ idx.ports dX dY, a ≠ b →
        ∃ hc_in, (ref idx).chord a b = emb (cc_toFlipX fm ((T.cellData i hi.1).chord a b) hc_in))) ∨
    (∃ (i : Fin R.cells.length) (hi : inRecY ctx i) (hnsp : ¬ cc_isSplit2Y ctx i),
      idx = .inY i hi ∧
      (ref idx).faceA = emb (cc_toFlipY fm (T.cellData i hi.1).faceA (s12.hdirectY_both i hi hnsp).1) ∧
      (ref idx).faceB = emb (cc_toFlipY fm (T.cellData i hi.1).faceB (s12.hdirectY_both i hi hnsp).2) ∧
      (∀ a ∈ idx.ports dX dY, ∀ b ∈ idx.ports dX dY, a ≠ b →
        ∃ hc_in, (ref idx).chord a b = emb (cc_toFlipY fm ((T.cellData i hi.1).chord a b) hc_in))) ∨
    (∃ (k : Fin s12.split2Cells.length),
      ((∃ (i : Fin R.cells.length) (hi : inRecX ctx i), idx = .inX i hi ∧ s12.split2Idxs[k.1]'(s12.hsp2_len ▸ k.2) = i) ∨
       (∃ (i : Fin R.cells.length) (hi : inRecY ctx i), idx = .inY i hi ∧ s12.split2Idxs[k.1]'(s12.hsp2_len ▸ k.2) = i)) ∧
      (ref idx).faceA = (s12.refs2 k).faceA ∧ (ref idx).faceB = (s12.refs2 k).faceB ∧
      (∀ a ∈ idx.ports dX dY, ∀ b ∈ idx.ports dX dY, a ≠ b →
        a ∈ s12.split2Cells[k].ports ∧ b ∈ s12.split2Cells[k].ports ∧ (ref idx).chord a b = (s12.refs2 k).chord a b)) ∨
    (∃ (t : Fin 32),
      ((∃ (j : Fin 16), idx = .rungL j ∧ t.1 = j.1) ∨ (∃ (j : Fin 16), idx = .rungR j ∧ t.1 = 16 + j.1)) ∧
      (ref idx).faceA = emb2 (s12.refs32_1 t).faceA ∧ (ref idx).faceB = emb2 (s12.refs32_1 t).faceB ∧
      (∀ a ∈ idx.ports dX dY, ∀ b ∈ idx.ports dX dY, a ≠ b → s12.M_tr.SameEdge ((ref idx).chord a b) (emb2 (s12.ch32_1 t)))) := by
  classical
  have hsideX_sf : ∀ {z w : Fin T.map.F}, ¬ T.map.SameFace T.outerFlag z → T.map.SameFace z w →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR z) →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR w) := fun {z w} hno hsf hz => by
    have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR z) (ctx.rim.embR w) := ((ctx.rim.hMr_unt z hno).2.2.1 w).mpr hsf
    exact Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsfR.symm).mono fun _ _ f => Or.inl f) hz
  have hsideY_sf : ∀ {z w : Fin T.map.F}, ¬ T.map.SameFace T.outerFlag z → T.map.SameFace z w →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR z) →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR w) := fun {z w} hno hsf hz => by
    have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR z) (ctx.rim.embR w) := ((ctx.rim.hMr_unt z hno).2.2.1 w).mpr hsf
    exact Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsfR.symm).mono fun _ _ f => Or.inl f) hz
  cases idx with
  | inX i hi =>
    by_cases hsp : cc_isSplit2X ctx i
    · right; right; left
      have hmem : i ∈ s12.split2Idxs := (s12.hsp2_mem i).mpr (Or.inl hsp)
      let k : Fin s12.split2Cells.length := ⟨s12.split2Idxs.idxOf i, s12.hsp2_len.symm ▸ List.idxOf_lt_length_iff.mpr hmem⟩
      have hgk : s12.split2Idxs[k.1]'(s12.hsp2_len ▸ k.2) = i := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
      have hpeq : s12.split2Cells[k].ports = R.cells[i].ports :=
        (s12.hsp2_ports k).trans (congrArg (fun j : Fin R.cells.length => R.cells[j].ports) hgk)
      refine ⟨k, Or.inl ⟨i, hi, rfl, hgk⟩,
        by dsimp only [cc_flipRef, cc_cellRef_of_ports_eq]; rw [dite_eq_left hsp],
        by dsimp only [cc_flipRef, cc_cellRef_of_ports_eq]; rw [dite_eq_left hsp],
        fun a ha b hb _ => ⟨hpeq.symm ▸ ha, hpeq.symm ▸ hb,
          by dsimp only [cc_flipRef, cc_cellRef_of_ports_eq]; rw [dite_eq_left hsp]⟩⟩
    · left
      have hA_no : ¬ T.map.SameFace T.outerFlag (T.cellData i hi.1).faceA := fun h => (T.cell_ne_outer i hi.1).1 h.symm
      refine ⟨i, hi, hsp, rfl,
        by dsimp only [cc_flipRef, cc_mkDirectX, cc_cellRef_of_ports_eq]; rw [dite_eq_right hsp],
        by dsimp only [cc_flipRef, cc_mkDirectX, cc_cellRef_of_ports_eq]; rw [dite_eq_right hsp],
        fun a ha b hb hne => ?_⟩
      have hc_in := hsideX_sf hA_no ((T.cellData i hi.1).chord_sameFace_faceA a ha b hb hne).symm (s12.hdirectX_both i hi hsp).1
      exact ⟨hc_in, by
        dsimp only [cc_flipRef, cc_mkDirectX, cc_cellRef_of_ports_eq]
        rw [dite_eq_right hsp]; dsimp only; rw [dite_eq_left hc_in]⟩
  | inY i hi =>
    by_cases hsp : cc_isSplit2Y ctx i
    · right; right; left
      have hmem : i ∈ s12.split2Idxs := (s12.hsp2_mem i).mpr (Or.inr hsp)
      let k : Fin s12.split2Cells.length := ⟨s12.split2Idxs.idxOf i, s12.hsp2_len.symm ▸ List.idxOf_lt_length_iff.mpr hmem⟩
      have hgk : s12.split2Idxs[k.1]'(s12.hsp2_len ▸ k.2) = i := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
      have hpeq : s12.split2Cells[k].ports = R.cells[i].ports :=
        (s12.hsp2_ports k).trans (congrArg (fun j : Fin R.cells.length => R.cells[j].ports) hgk)
      refine ⟨k, Or.inr ⟨i, hi, rfl, hgk⟩,
        by dsimp only [cc_flipRef, cc_cellRef_of_ports_eq]; rw [dite_eq_left hsp],
        by dsimp only [cc_flipRef, cc_cellRef_of_ports_eq]; rw [dite_eq_left hsp],
        fun a ha b hb _ => ⟨hpeq.symm ▸ ha, hpeq.symm ▸ hb,
          by dsimp only [cc_flipRef, cc_cellRef_of_ports_eq]; rw [dite_eq_left hsp]⟩⟩
    · right; left
      have hA_no : ¬ T.map.SameFace T.outerFlag (T.cellData i hi.1).faceA := fun h => (T.cell_ne_outer i hi.1).1 h.symm
      refine ⟨i, hi, hsp, rfl,
        by dsimp only [cc_flipRef, cc_mkDirectY, cc_cellRef_of_ports_eq]; rw [dite_eq_right hsp],
        by dsimp only [cc_flipRef, cc_mkDirectY, cc_cellRef_of_ports_eq]; rw [dite_eq_right hsp],
        fun a ha b hb hne => ?_⟩
      have hc_in := hsideY_sf hA_no ((T.cellData i hi.1).chord_sameFace_faceA a ha b hb hne).symm (s12.hdirectY_both i hi hsp).1
      exact ⟨hc_in, by
        dsimp only [cc_flipRef, cc_mkDirectY, cc_cellRef_of_ports_eq]
        rw [dite_eq_right hsp]; dsimp only; rw [dite_eq_left hc_in]⟩
  | rungL j =>
    right; right; right
    let t : Fin 32 := ⟨j.1, by omega⟩
    refine ⟨t, Or.inl ⟨j, rfl, rfl⟩, rfl, rfl, fun a ha b hb hne => ?_⟩
    have hpeq : (cc_cells32 dX dY t).ports = [dY.vL ⟨15 - j.1, by omega⟩, dX.uL ⟨15 - j.1, by omega⟩] := by
      dsimp only [cc_cells32, cc_a32, cc_b32, t]; simp [j.2]
    have ha' : a ∈ (cc_cells32 dX dY t).ports := hpeq.symm ▸ ha
    have hb' : b ∈ (cc_cells32 dX dY t).ports := hpeq.symm ▸ hb
    have hch_t : (s12.refs32_1 t).chord (cc_a32 dX dY t) (cc_b32 dX dY t) = s12.ch32_1 t := s12.h1_ch_eq t
    have ha32m : cc_a32 dX dY t ∈ (cc_cells32 dX dY t).ports := by simp [cc_cells32]
    have hb32m : cc_b32 dX dY t ∈ (cc_cells32 dX dY t).ports := by simp [cc_cells32]
    have hse_ch := ((s12.refs32_1 t).chord_sameEdge_iff a ha' b hb' hne _ ha32m _ hb32m (s12.ha32_ne_b32 t)).mpr
      (by
        simp only [cc_cells32, List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact (hne rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hne rfl).elim)
    exact (s12.h2_se _ _).mpr (hch_t ▸ hse_ch)
  | rungR j =>
    right; right; right
    let t : Fin 32 := ⟨16 + j.1, by omega⟩
    refine ⟨t, Or.inr ⟨j, rfl, rfl⟩, rfl, rfl, fun a ha b hb hne => ?_⟩
    have hpeq : (cc_cells32 dX dY t).ports = [dX.uR ⟨15 - j.1, by omega⟩, dY.vR ⟨15 - j.1, by omega⟩] := by
      have hj := j.2
      have hnot : ¬ (16 + j.1 < 16) := by omega
      have hsub : 16 + j.1 - 16 = j.1 := by omega
      dsimp only [cc_cells32, cc_a32, cc_b32, t]; simp [hnot, hsub]
    have ha' : a ∈ (cc_cells32 dX dY t).ports := hpeq.symm ▸ ha
    have hb' : b ∈ (cc_cells32 dX dY t).ports := hpeq.symm ▸ hb
    have hch_t : (s12.refs32_1 t).chord (cc_a32 dX dY t) (cc_b32 dX dY t) = s12.ch32_1 t := s12.h1_ch_eq t
    have ha32m : cc_a32 dX dY t ∈ (cc_cells32 dX dY t).ports := by simp [cc_cells32]
    have hb32m : cc_b32 dX dY t ∈ (cc_cells32 dX dY t).ports := by simp [cc_cells32]
    have hse_ch := ((s12.refs32_1 t).chord_sameEdge_iff a ha' b hb' hne _ ha32m _ hb32m (s12.ha32_ne_b32 t)).mpr
      (by
        simp only [cc_cells32, List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact (hne rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hne rfl).elim)
    exact (s12.h2_se _ _).mpr (hch_t ▸ hse_ch)

private lemma cc_flipRef_ne_oc {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY}
    (s12 : FlipStep12Data hs18 fm) (idx : FlipOrdIdx ctx) :
    let emb : Fin fm.M_flip.F → Fin s12.M_tr.F := fun z => ⟨(s12.emb1 z).1, Nat.lt_of_lt_of_le (s12.emb1 z).2 s12.hF2⟩
    ¬ s12.M_tr.SameFace (cc_flipRef s12 idx).faceA (emb fm.f_out) ∧
    ¬ s12.M_tr.SameFace (cc_flipRef s12 idx).faceB (emb fm.f_out) ∧
    ¬ s12.M_tr.SameFace (cc_flipRef s12 idx).faceA (emb fm.f_center) ∧
    ¬ s12.M_tr.SameFace (cc_flipRef s12 idx).faceB (emb fm.f_center) := by
  have ho1 := s12.h1_unt fm.f_out s12.hnot_r32_out
  have hc1 := s12.h1_unt fm.f_center s12.hnot_r32_ctr
  have ho2 := s12.h2_unt (s12.emb1 fm.f_out) s12.hnot_sp2_out1
  have hc2 := s12.h2_unt (s12.emb1 fm.f_center) s12.hnot_sp2_ctr1
  rcases cc_flipRef_prov s12 idx with ⟨i, hi, hnsp, _, hA, hB, _⟩ | ⟨i, hi, hnsp, _, hA, hB, _⟩ |
    ⟨k, _, hA, hB, _⟩ | ⟨t, _, hA, hB, _⟩
  · rw [hA, hB]
    refine ⟨fun h => fm.hdisj_X_out _ _ ((ho1.2.1 _).mp ((ho2.1 _).mp h.symm)).symm,
            fun h => fm.hdisj_X_out _ _ ((ho1.2.1 _).mp ((ho2.1 _).mp h.symm)).symm,
            fun h => fm.hdisj_X_ctr _ _ ((hc1.2.1 _).mp ((hc2.1 _).mp h.symm)).symm,
            fun h => fm.hdisj_X_ctr _ _ ((hc1.2.1 _).mp ((hc2.1 _).mp h.symm)).symm⟩
  · rw [hA, hB]
    refine ⟨fun h => fm.hdisj_Y_out _ _ ((ho1.2.1 _).mp ((ho2.1 _).mp h.symm)).symm,
            fun h => fm.hdisj_Y_out _ _ ((ho1.2.1 _).mp ((ho2.1 _).mp h.symm)).symm,
            fun h => fm.hdisj_Y_ctr _ _ ((hc1.2.1 _).mp ((hc2.1 _).mp h.symm)).symm,
            fun h => fm.hdisj_Y_ctr _ _ ((hc1.2.1 _).mp ((hc2.1 _).mp h.symm)).symm⟩
  · rw [hA, hB]
    exact ⟨(s12.h2_refs_unt k _ s12.hnot_sp2_out1).1, (s12.h2_refs_unt k _ s12.hnot_sp2_out1).2,
           (s12.h2_refs_unt k _ s12.hnot_sp2_ctr1).1, (s12.h2_refs_unt k _ s12.hnot_sp2_ctr1).2⟩
  · rw [hA, hB]
    exact ⟨fun h => (ho1.1 t).1 ((ho2.1 _).mp h.symm).symm,
           fun h => (ho1.1 t).2 ((ho2.1 _).mp h.symm).symm,
           fun h => (hc1.1 t).1 ((hc2.1 _).mp h.symm).symm,
           fun h => (hc1.1 t).2 ((hc2.1 _).mp h.symm).symm⟩

private lemma cc_flipRef_disj {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY}
    (s12 : FlipStep12Data hs18 fm) {idx₁ idx₂ : FlipOrdIdx ctx} (hne : idx₁ ≠ idx₂) :
    ¬ s12.M_tr.SameFace (cc_flipRef s12 idx₁).faceA (cc_flipRef s12 idx₂).faceA ∧
    ¬ s12.M_tr.SameFace (cc_flipRef s12 idx₁).faceA (cc_flipRef s12 idx₂).faceB ∧
    ¬ s12.M_tr.SameFace (cc_flipRef s12 idx₁).faceB (cc_flipRef s12 idx₂).faceA ∧
    ¬ s12.M_tr.SameFace (cc_flipRef s12 idx₁).faceB (cc_flipRef s12 idx₂).faceB := by
  have htoFlipX_sf := (cc_toFlipX_props fm).2.2.1
  have htoFlipY_sf := (cc_toFlipY_props fm).2.2.1
  have hsp2_ne : ∀ (k₁ k₂ : Fin s12.split2Cells.length),
      ((∃ i hi, idx₁ = .inX i hi ∧ s12.split2Idxs[k₁.1]'(s12.hsp2_len ▸ k₁.2) = i) ∨
       (∃ i hi, idx₁ = .inY i hi ∧ s12.split2Idxs[k₁.1]'(s12.hsp2_len ▸ k₁.2) = i)) →
      ((∃ i hi, idx₂ = .inX i hi ∧ s12.split2Idxs[k₂.1]'(s12.hsp2_len ▸ k₂.2) = i) ∨
       (∃ i hi, idx₂ = .inY i hi ∧ s12.split2Idxs[k₂.1]'(s12.hsp2_len ▸ k₂.2) = i)) → k₁ ≠ k₂ := by
    intro k₁ k₂ h1 h2 hk; subst hk
    rcases h1 with ⟨i₁, hi₁, rfl, hg1⟩ | ⟨i₁, hi₁, rfl, hg1⟩ <;>
    rcases h2 with ⟨i₂, hi₂, rfl, hg2⟩ | ⟨i₂, hi₂, rfl, hg2⟩
    · have : i₁ = i₂ := hg1.symm.trans hg2; subst this; exact hne rfl
    · exact inRecX_disj_inRecY ctx hi₁ ((hg1.symm.trans hg2) ▸ hi₂)
    · exact inRecX_disj_inRecY ctx ((hg2.symm.trans hg1) ▸ hi₂) hi₁
    · have : i₁ = i₂ := hg1.symm.trans hg2; subst this; exact hne rfl
  have hr32_ne : ∀ (t₁ t₂ : Fin 32),
      ((∃ j : Fin 16, idx₁ = .rungL j ∧ t₁.1 = j.1) ∨ (∃ j : Fin 16, idx₁ = .rungR j ∧ t₁.1 = 16 + j.1)) →
      ((∃ j : Fin 16, idx₂ = .rungL j ∧ t₂.1 = j.1) ∨ (∃ j : Fin 16, idx₂ = .rungR j ∧ t₂.1 = 16 + j.1)) → t₁ ≠ t₂ := by
    intro t₁ t₂ h1 h2 ht; subst ht
    rcases h1 with ⟨j₁, rfl, e1⟩ | ⟨j₁, rfl, e1⟩ <;> rcases h2 with ⟨j₂, rfl, e2⟩ | ⟨j₂, rfl, e2⟩
    · exact hne (congrArg FlipOrdIdx.rungL (Fin.ext (by omega)))
    · have := j₁.2; omega
    · have := j₂.2; omega
    · exact hne (congrArg FlipOrdIdx.rungR (Fin.ext (by omega)))
  rcases cc_flipRef_prov s12 idx₁ with ⟨i₁, hi₁, hnsp₁, rfl, hA₁, hB₁, _⟩ | ⟨i₁, hi₁, hnsp₁, rfl, hA₁, hB₁, _⟩ |
    ⟨k₁, hk₁, hA₁, hB₁, _⟩ | ⟨t₁, ht₁, hA₁, hB₁, _⟩ <;>
  rcases cc_flipRef_prov s12 idx₂ with ⟨i₂, hi₂, hnsp₂, rfl, hA₂, hB₂, _⟩ | ⟨i₂, hi₂, hnsp₂, rfl, hA₂, hB₂, _⟩ |
    ⟨k₂, hk₂, hA₂, hB₂, _⟩ | ⟨t₂, ht₂, hA₂, hB₂, _⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have hine : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
    have hdj := T.cells_face_disjoint i₁ i₂ hi₁.1 hi₂.1 hine
    have hnoA : ¬ T.map.SameFace T.outerFlag (T.cellData i₁ hi₁.1).faceA := fun h => (T.cell_ne_outer i₁ hi₁.1).1 h.symm
    have hnoB : ¬ T.map.SameFace T.outerFlag (T.cellData i₁ hi₁.1).faceB := fun h => (T.cell_ne_outer i₁ hi₁.1).2 h.symm
    have uA1 := s12.h1_unt (cc_toFlipX fm (T.cellData i₁ hi₁.1).faceA (s12.hdirectX_both i₁ hi₁ hnsp₁).1) fun t => s12.hnot_r32_embX t _ _
    have uB1 := s12.h1_unt (cc_toFlipX fm (T.cellData i₁ hi₁.1).faceB (s12.hdirectX_both i₁ hi₁ hnsp₁).2) fun t => s12.hnot_r32_embX t _ _
    have uA2 := s12.h2_unt _ fun k => (s12.hdirectX_not_sp2_1 i₁ hi₁ hnsp₁ k).1
    have uB2 := s12.h2_unt _ fun k => (s12.hdirectX_not_sp2_1 i₁ hi₁ hnsp₁ k).2
    exact ⟨fun h => hdj.1 ((htoFlipX_sf _ _ _ _ hnoA).mp ((uA1.2.1 _).mp ((uA2.1 _).mp h))),
           fun h => hdj.2.1 ((htoFlipX_sf _ _ _ _ hnoA).mp ((uA1.2.1 _).mp ((uA2.1 _).mp h))),
           fun h => hdj.2.2.1 ((htoFlipX_sf _ _ _ _ hnoB).mp ((uB1.2.1 _).mp ((uB2.1 _).mp h))),
           fun h => hdj.2.2.2 ((htoFlipX_sf _ _ _ _ hnoB).mp ((uB1.2.1 _).mp ((uB2.1 _).mp h)))⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have uA1 := s12.h1_unt (cc_toFlipX fm (T.cellData i₁ hi₁.1).faceA (s12.hdirectX_both i₁ hi₁ hnsp₁).1) fun t => s12.hnot_r32_embX t _ _
    have uB1 := s12.h1_unt (cc_toFlipX fm (T.cellData i₁ hi₁.1).faceB (s12.hdirectX_both i₁ hi₁ hnsp₁).2) fun t => s12.hnot_r32_embX t _ _
    have uA2 := s12.h2_unt _ fun k => (s12.hdirectX_not_sp2_1 i₁ hi₁ hnsp₁ k).1
    have uB2 := s12.h2_unt _ fun k => (s12.hdirectX_not_sp2_1 i₁ hi₁ hnsp₁ k).2
    exact ⟨fun h => fm.hdisj_X_Y _ _ _ _ ((uA1.2.1 _).mp ((uA2.1 _).mp h)),
           fun h => fm.hdisj_X_Y _ _ _ _ ((uA1.2.1 _).mp ((uA2.1 _).mp h)),
           fun h => fm.hdisj_X_Y _ _ _ _ ((uB1.2.1 _).mp ((uB2.1 _).mp h)),
           fun h => fm.hdisj_X_Y _ _ _ _ ((uB1.2.1 _).mp ((uB2.1 _).mp h))⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have rA := s12.h2_refs_unt k₂ _ fun k => (s12.hdirectX_not_sp2_1 i₁ hi₁ hnsp₁ k).1
    have rB := s12.h2_refs_unt k₂ _ fun k => (s12.hdirectX_not_sp2_1 i₁ hi₁ hnsp₁ k).2
    exact ⟨fun h => rA.1 h.symm, fun h => rA.2 h.symm, fun h => rB.1 h.symm, fun h => rB.2 h.symm⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have uA1 := s12.h1_unt (cc_toFlipX fm (T.cellData i₁ hi₁.1).faceA (s12.hdirectX_both i₁ hi₁ hnsp₁).1) fun t => s12.hnot_r32_embX t _ _
    have uB1 := s12.h1_unt (cc_toFlipX fm (T.cellData i₁ hi₁.1).faceB (s12.hdirectX_both i₁ hi₁ hnsp₁).2) fun t => s12.hnot_r32_embX t _ _
    have uA2 := s12.h2_unt _ fun k => (s12.hdirectX_not_sp2_1 i₁ hi₁ hnsp₁ k).1
    have uB2 := s12.h2_unt _ fun k => (s12.hdirectX_not_sp2_1 i₁ hi₁ hnsp₁ k).2
    exact ⟨fun h => (uA1.1 t₂).1 ((uA2.1 _).mp h).symm, fun h => (uA1.1 t₂).2 ((uA2.1 _).mp h).symm,
           fun h => (uB1.1 t₂).1 ((uB2.1 _).mp h).symm, fun h => (uB1.1 t₂).2 ((uB2.1 _).mp h).symm⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have uA1 := s12.h1_unt (cc_toFlipY fm (T.cellData i₁ hi₁.1).faceA (s12.hdirectY_both i₁ hi₁ hnsp₁).1) fun t => s12.hnot_r32_embY t _ _
    have uB1 := s12.h1_unt (cc_toFlipY fm (T.cellData i₁ hi₁.1).faceB (s12.hdirectY_both i₁ hi₁ hnsp₁).2) fun t => s12.hnot_r32_embY t _ _
    have uA2 := s12.h2_unt _ fun k => (s12.hdirectY_not_sp2_1 i₁ hi₁ hnsp₁ k).1
    have uB2 := s12.h2_unt _ fun k => (s12.hdirectY_not_sp2_1 i₁ hi₁ hnsp₁ k).2
    exact ⟨fun h => fm.hdisj_X_Y _ _ _ _ ((uA1.2.1 _).mp ((uA2.1 _).mp h)).symm,
           fun h => fm.hdisj_X_Y _ _ _ _ ((uA1.2.1 _).mp ((uA2.1 _).mp h)).symm,
           fun h => fm.hdisj_X_Y _ _ _ _ ((uB1.2.1 _).mp ((uB2.1 _).mp h)).symm,
           fun h => fm.hdisj_X_Y _ _ _ _ ((uB1.2.1 _).mp ((uB2.1 _).mp h)).symm⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have hine : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
    have hdj := T.cells_face_disjoint i₁ i₂ hi₁.1 hi₂.1 hine
    have hnoA : ¬ T.map.SameFace T.outerFlag (T.cellData i₁ hi₁.1).faceA := fun h => (T.cell_ne_outer i₁ hi₁.1).1 h.symm
    have hnoB : ¬ T.map.SameFace T.outerFlag (T.cellData i₁ hi₁.1).faceB := fun h => (T.cell_ne_outer i₁ hi₁.1).2 h.symm
    have uA1 := s12.h1_unt (cc_toFlipY fm (T.cellData i₁ hi₁.1).faceA (s12.hdirectY_both i₁ hi₁ hnsp₁).1) fun t => s12.hnot_r32_embY t _ _
    have uB1 := s12.h1_unt (cc_toFlipY fm (T.cellData i₁ hi₁.1).faceB (s12.hdirectY_both i₁ hi₁ hnsp₁).2) fun t => s12.hnot_r32_embY t _ _
    have uA2 := s12.h2_unt _ fun k => (s12.hdirectY_not_sp2_1 i₁ hi₁ hnsp₁ k).1
    have uB2 := s12.h2_unt _ fun k => (s12.hdirectY_not_sp2_1 i₁ hi₁ hnsp₁ k).2
    exact ⟨fun h => hdj.1 ((htoFlipY_sf _ _ _ _ hnoA).mp ((uA1.2.1 _).mp ((uA2.1 _).mp h))),
           fun h => hdj.2.1 ((htoFlipY_sf _ _ _ _ hnoA).mp ((uA1.2.1 _).mp ((uA2.1 _).mp h))),
           fun h => hdj.2.2.1 ((htoFlipY_sf _ _ _ _ hnoB).mp ((uB1.2.1 _).mp ((uB2.1 _).mp h))),
           fun h => hdj.2.2.2 ((htoFlipY_sf _ _ _ _ hnoB).mp ((uB1.2.1 _).mp ((uB2.1 _).mp h)))⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have rA := s12.h2_refs_unt k₂ _ fun k => (s12.hdirectY_not_sp2_1 i₁ hi₁ hnsp₁ k).1
    have rB := s12.h2_refs_unt k₂ _ fun k => (s12.hdirectY_not_sp2_1 i₁ hi₁ hnsp₁ k).2
    exact ⟨fun h => rA.1 h.symm, fun h => rA.2 h.symm, fun h => rB.1 h.symm, fun h => rB.2 h.symm⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have uA1 := s12.h1_unt (cc_toFlipY fm (T.cellData i₁ hi₁.1).faceA (s12.hdirectY_both i₁ hi₁ hnsp₁).1) fun t => s12.hnot_r32_embY t _ _
    have uB1 := s12.h1_unt (cc_toFlipY fm (T.cellData i₁ hi₁.1).faceB (s12.hdirectY_both i₁ hi₁ hnsp₁).2) fun t => s12.hnot_r32_embY t _ _
    have uA2 := s12.h2_unt _ fun k => (s12.hdirectY_not_sp2_1 i₁ hi₁ hnsp₁ k).1
    have uB2 := s12.h2_unt _ fun k => (s12.hdirectY_not_sp2_1 i₁ hi₁ hnsp₁ k).2
    exact ⟨fun h => (uA1.1 t₂).1 ((uA2.1 _).mp h).symm, fun h => (uA1.1 t₂).2 ((uA2.1 _).mp h).symm,
           fun h => (uB1.1 t₂).1 ((uB2.1 _).mp h).symm, fun h => (uB1.1 t₂).2 ((uB2.1 _).mp h).symm⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have rA := s12.h2_refs_unt k₁ _ fun k => (s12.hdirectX_not_sp2_1 i₂ hi₂ hnsp₂ k).1
    have rB := s12.h2_refs_unt k₁ _ fun k => (s12.hdirectX_not_sp2_1 i₂ hi₂ hnsp₂ k).2
    exact ⟨rA.1, rB.1, rA.2, rB.2⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have rA := s12.h2_refs_unt k₁ _ fun k => (s12.hdirectY_not_sp2_1 i₂ hi₂ hnsp₂ k).1
    have rB := s12.h2_refs_unt k₁ _ fun k => (s12.hdirectY_not_sp2_1 i₂ hi₂ hnsp₂ k).2
    exact ⟨rA.1, rB.1, rA.2, rB.2⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    exact s12.h2_refs_disj k₁ k₂ (hsp2_ne k₁ k₂ hk₁ hk₂)
  · rw [hA₁, hB₁, hA₂, hB₂]
    have rA := s12.h2_refs_unt k₁ _ fun k => (s12.hnot_sp2_refs32 t₂ k).1
    have rB := s12.h2_refs_unt k₁ _ fun k => (s12.hnot_sp2_refs32 t₂ k).2
    exact ⟨rA.1, rB.1, rA.2, rB.2⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have uA1 := s12.h1_unt (cc_toFlipX fm (T.cellData i₂ hi₂.1).faceA (s12.hdirectX_both i₂ hi₂ hnsp₂).1) fun t => s12.hnot_r32_embX t _ _
    have uB1 := s12.h1_unt (cc_toFlipX fm (T.cellData i₂ hi₂.1).faceB (s12.hdirectX_both i₂ hi₂ hnsp₂).2) fun t => s12.hnot_r32_embX t _ _
    have uA2 := s12.h2_unt _ fun k => (s12.hdirectX_not_sp2_1 i₂ hi₂ hnsp₂ k).1
    have uB2 := s12.h2_unt _ fun k => (s12.hdirectX_not_sp2_1 i₂ hi₂ hnsp₂ k).2
    exact ⟨fun h => (uA1.1 t₁).1 ((uA2.1 _).mp h.symm).symm, fun h => (uB1.1 t₁).1 ((uB2.1 _).mp h.symm).symm,
           fun h => (uA1.1 t₁).2 ((uA2.1 _).mp h.symm).symm, fun h => (uB1.1 t₁).2 ((uB2.1 _).mp h.symm).symm⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have uA1 := s12.h1_unt (cc_toFlipY fm (T.cellData i₂ hi₂.1).faceA (s12.hdirectY_both i₂ hi₂ hnsp₂).1) fun t => s12.hnot_r32_embY t _ _
    have uB1 := s12.h1_unt (cc_toFlipY fm (T.cellData i₂ hi₂.1).faceB (s12.hdirectY_both i₂ hi₂ hnsp₂).2) fun t => s12.hnot_r32_embY t _ _
    have uA2 := s12.h2_unt _ fun k => (s12.hdirectY_not_sp2_1 i₂ hi₂ hnsp₂ k).1
    have uB2 := s12.h2_unt _ fun k => (s12.hdirectY_not_sp2_1 i₂ hi₂ hnsp₂ k).2
    exact ⟨fun h => (uA1.1 t₁).1 ((uA2.1 _).mp h.symm).symm, fun h => (uB1.1 t₁).1 ((uB2.1 _).mp h.symm).symm,
           fun h => (uA1.1 t₁).2 ((uA2.1 _).mp h.symm).symm, fun h => (uB1.1 t₁).2 ((uB2.1 _).mp h.symm).symm⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have rA := s12.h2_refs_unt k₂ _ fun k => (s12.hnot_sp2_refs32 t₁ k).1
    have rB := s12.h2_refs_unt k₂ _ fun k => (s12.hnot_sp2_refs32 t₁ k).2
    exact ⟨fun h => rA.1 h.symm, fun h => rA.2 h.symm, fun h => rB.1 h.symm, fun h => rB.2 h.symm⟩
  · rw [hA₁, hB₁, hA₂, hB₂]
    have hd := s12.h1_refs_disj t₁ t₂ (hr32_ne t₁ t₂ ht₁ ht₂)
    have uA2 := s12.h2_unt _ fun k => (s12.hnot_sp2_refs32 t₁ k).1
    have uB2 := s12.h2_unt _ fun k => (s12.hnot_sp2_refs32 t₁ k).2
    exact ⟨fun h => hd.1 ((uA2.1 _).mp h), fun h => hd.2.1 ((uA2.1 _).mp h),
           fun h => hd.2.2.1 ((uB2.1 _).mp h), fun h => hd.2.2.2 ((uB2.1 _).mp h)⟩

private lemma cc_flipRef_ch_disj {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {hs18 : 18 ≤ s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    {fm : FlipMapData hs18 ctx dX dY}
    (s12 : FlipStep12Data hs18 fm) {idx₁ idx₂ : FlipOrdIdx ctx} (hne : idx₁ ≠ idx₂)
    {a b : ℕ} (ha : a ∈ idx₁.ports dX dY) (hb : b ∈ idx₁.ports dX dY) (hab : a ≠ b)
    {a' b' : ℕ} (ha' : a' ∈ idx₂.ports dX dY) (hb' : b' ∈ idx₂.ports dX dY) (hab' : a' ≠ b') :
    ¬ s12.M_tr.SameEdge ((cc_flipRef s12 idx₁).chord a b) ((cc_flipRef s12 idx₂).chord a' b') := by
  obtain ⟨htoFlipX_lab, _, _, htoFlipX_se⟩ := cc_toFlipX_props fm
  obtain ⟨_, _, _, htoFlipY_se⟩ := cc_toFlipY_props fm
  have hsp2_ne : ∀ (k₁ k₂ : Fin s12.split2Cells.length),
      ((∃ i hi, idx₁ = .inX i hi ∧ s12.split2Idxs[k₁.1]'(s12.hsp2_len ▸ k₁.2) = i) ∨
       (∃ i hi, idx₁ = .inY i hi ∧ s12.split2Idxs[k₁.1]'(s12.hsp2_len ▸ k₁.2) = i)) →
      ((∃ i hi, idx₂ = .inX i hi ∧ s12.split2Idxs[k₂.1]'(s12.hsp2_len ▸ k₂.2) = i) ∨
       (∃ i hi, idx₂ = .inY i hi ∧ s12.split2Idxs[k₂.1]'(s12.hsp2_len ▸ k₂.2) = i)) → k₁ ≠ k₂ := by
    intro k₁ k₂ h1 h2 hk; subst hk
    rcases h1 with ⟨i₁, hi₁, rfl, hg1⟩ | ⟨i₁, hi₁, rfl, hg1⟩ <;>
    rcases h2 with ⟨i₂, hi₂, rfl, hg2⟩ | ⟨i₂, hi₂, rfl, hg2⟩
    · have : i₁ = i₂ := hg1.symm.trans hg2; subst this; exact hne rfl
    · exact inRecX_disj_inRecY ctx hi₁ ((hg1.symm.trans hg2) ▸ hi₂)
    · exact inRecX_disj_inRecY ctx ((hg2.symm.trans hg1) ▸ hi₂) hi₁
    · have : i₁ = i₂ := hg1.symm.trans hg2; subst this; exact hne rfl
  have hr32_ne : ∀ (t₁ t₂ : Fin 32),
      ((∃ j : Fin 16, idx₁ = .rungL j ∧ t₁.1 = j.1) ∨ (∃ j : Fin 16, idx₁ = .rungR j ∧ t₁.1 = 16 + j.1)) →
      ((∃ j : Fin 16, idx₂ = .rungL j ∧ t₂.1 = j.1) ∨ (∃ j : Fin 16, idx₂ = .rungR j ∧ t₂.1 = 16 + j.1)) → t₁ ≠ t₂ := by
    intro t₁ t₂ h1 h2 ht; subst ht
    rcases h1 with ⟨j₁, rfl, e1⟩ | ⟨j₁, rfl, e1⟩ <;> rcases h2 with ⟨j₂, rfl, e2⟩ | ⟨j₂, rfl, e2⟩
    · exact hne (congrArg FlipOrdIdx.rungL (Fin.ext (by omega)))
    · have := j₁.2; omega
    · have := j₂.2; omega
    · exact hne (congrArg FlipOrdIdx.rungR (Fin.ext (by omega)))
  rcases cc_flipRef_prov s12 idx₁ with ⟨i₁, hi₁, _, rfl, _, _, hc₁⟩ | ⟨i₁, hi₁, _, rfl, _, _, hc₁⟩ |
    ⟨k₁, hk₁, _, _, hc₁⟩ | ⟨t₁, ht₁, _, _, hc₁⟩ <;>
  rcases cc_flipRef_prov s12 idx₂ with ⟨i₂, hi₂, _, rfl, _, _, hc₂⟩ | ⟨i₂, hi₂, _, rfl, _, _, hc₂⟩ |
    ⟨k₂, hk₂, _, _, hc₂⟩ | ⟨t₂, ht₂, _, _, hc₂⟩
  · obtain ⟨h1, heq1⟩ := hc₁ a ha b hb hab; obtain ⟨h2, heq2⟩ := hc₂ a' ha' b' hb' hab'
    rw [heq1, heq2, s12.hse, htoFlipX_se]
    exact T.chords_disjoint_cells i₁ i₂ hi₁.1 hi₂.1 (fun h => hne (by subst h; rfl)) a ha b hb hab a' ha' b' hb' hab'
  · obtain ⟨h1, heq1⟩ := hc₁ a ha b hb hab; obtain ⟨h2, heq2⟩ := hc₂ a' ha' b' hb' hab'
    rw [heq1, heq2, s12.hse]
    have hlu : (ccMRecX ctx).lab (cc_toMX ctx ((T.cellData i₁ hi₁.1).chord a b) h1) = some a := by
      have := htoFlipX_lab ((T.cellData i₁ hi₁.1).chord a b) h1
      dsimp only [cc_toFlipX] at this; rw [fm.hembX_lab] at this
      exact this.trans ((T.cellData i₁ hi₁.1).chord_lab a ha b hb hab).1
    exact cc_embX_embY_not_sameEdge fm _ _ hlu
  · obtain ⟨h1, heq1⟩ := hc₁ a ha b hb hab; obtain ⟨ha'2, hb'2, heq2⟩ := hc₂ a' ha' b' hb' hab'
    rw [heq1, heq2]; intro h; exact s12.h2_ch_old k₂ a' ha'2 b' hb'2 hab' _ h.symm
  · obtain ⟨h1, heq1⟩ := hc₁ a ha b hb hab; have hse2 := hc₂ a' ha' b' hb' hab'
    rw [heq1]; intro h; exact s12.h1_ch_new t₂ _ ((s12.h2_se _ _).mp (hse2.symm.trans h.symm))
  · obtain ⟨h1, heq1⟩ := hc₁ a ha b hb hab; obtain ⟨h2, heq2⟩ := hc₂ a' ha' b' hb' hab'
    rw [heq1, heq2, s12.hse]
    have hlu : (ccMRecX ctx).lab (cc_toMX ctx ((T.cellData i₂ hi₂.1).chord a' b') h2) = some a' := by
      have := htoFlipX_lab ((T.cellData i₂ hi₂.1).chord a' b') h2
      dsimp only [cc_toFlipX] at this; rw [fm.hembX_lab] at this
      exact this.trans ((T.cellData i₂ hi₂.1).chord_lab a' ha' b' hb' hab').1
    exact fun h => cc_embX_embY_not_sameEdge fm _ _ hlu h.symm
  · obtain ⟨h1, heq1⟩ := hc₁ a ha b hb hab; obtain ⟨h2, heq2⟩ := hc₂ a' ha' b' hb' hab'
    rw [heq1, heq2, s12.hse, htoFlipY_se]
    exact T.chords_disjoint_cells i₁ i₂ hi₁.1 hi₂.1 (fun h => hne (by subst h; rfl)) a ha b hb hab a' ha' b' hb' hab'
  · obtain ⟨h1, heq1⟩ := hc₁ a ha b hb hab; obtain ⟨ha'2, hb'2, heq2⟩ := hc₂ a' ha' b' hb' hab'
    rw [heq1, heq2]; intro h; exact s12.h2_ch_old k₂ a' ha'2 b' hb'2 hab' _ h.symm
  · obtain ⟨h1, heq1⟩ := hc₁ a ha b hb hab; have hse2 := hc₂ a' ha' b' hb' hab'
    rw [heq1]; intro h; exact s12.h1_ch_new t₂ _ ((s12.h2_se _ _).mp (hse2.symm.trans h.symm))
  · obtain ⟨ha1, hb1, heq1⟩ := hc₁ a ha b hb hab; obtain ⟨h2, heq2⟩ := hc₂ a' ha' b' hb' hab'
    rw [heq1, heq2]; intro h; exact s12.h2_ch_old k₁ a ha1 b hb1 hab _ h
  · obtain ⟨ha1, hb1, heq1⟩ := hc₁ a ha b hb hab; obtain ⟨h2, heq2⟩ := hc₂ a' ha' b' hb' hab'
    rw [heq1, heq2]; intro h; exact s12.h2_ch_old k₁ a ha1 b hb1 hab _ h
  · obtain ⟨ha1, hb1, heq1⟩ := hc₁ a ha b hb hab; obtain ⟨ha'2, hb'2, heq2⟩ := hc₂ a' ha' b' hb' hab'
    rw [heq1, heq2]; exact s12.h2_ch_disj k₁ k₂ (hsp2_ne k₁ k₂ hk₁ hk₂) a ha1 b hb1 hab a' ha'2 b' hb'2 hab'
  · obtain ⟨ha1, hb1, heq1⟩ := hc₁ a ha b hb hab; have hse2 := hc₂ a' ha' b' hb' hab'
    rw [heq1]; intro h; exact s12.h2_ch_old k₁ a ha1 b hb1 hab (s12.ch32_1 t₂) (h.trans hse2)
  · have hse1 := hc₁ a ha b hb hab; obtain ⟨h2, heq2⟩ := hc₂ a' ha' b' hb' hab'
    rw [heq2]; intro h; exact s12.h1_ch_new t₁ _ ((s12.h2_se _ _).mp (hse1.symm.trans h))
  · have hse1 := hc₁ a ha b hb hab; obtain ⟨h2, heq2⟩ := hc₂ a' ha' b' hb' hab'
    rw [heq2]; intro h; exact s12.h1_ch_new t₁ _ ((s12.h2_se _ _).mp (hse1.symm.trans h))
  · have hse1 := hc₁ a ha b hb hab; obtain ⟨ha'2, hb'2, heq2⟩ := hc₂ a' ha' b' hb' hab'
    rw [heq2]; intro h; exact s12.h2_ch_old k₂ a' ha'2 b' hb'2 hab' (s12.ch32_1 t₁) (h.symm.trans hse1)
  · have hse1 := hc₁ a ha b hb hab; have hse2 := hc₂ a' ha' b' hb' hab'
    intro h; exact s12.h1_ch_disj t₁ t₂ (hr32_ne t₁ t₂ ht₁ ht₂) ((s12.h2_se _ _).mp ((hse1.symm.trans h).trans hse2))

/-- Build `FlipTracedMapData` on top of `fm : FlipMapData hs18 ctx dX dY`. -/
public theorem cc_build_flipTracedMap {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    {ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR}
    {dX : RecDivDataX hs18 ctx} {dY : RecDivDataY hs18 ctx}
    (fm : FlipMapData hs18 ctx dX dY) :
    Nonempty (FlipTracedMapData hs18 fm) := by
  classical
  obtain ⟨s12⟩ := cc_build_flipStep12 hCyl hs18 fm
  let MX := ccMRecX ctx; let MY := ccMRecY ctx
  let toMX := cc_toMX ctx; let toMY := cc_toMY ctx
  let toFlipX := cc_toFlipX fm; let toFlipY := cc_toFlipY fm
  let emb2 : Fin s12.M1.F → Fin s12.M_tr.F := fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 s12.hF2⟩
  let emb : Fin fm.M_flip.F → Fin s12.M_tr.F := fun z => emb2 (s12.emb1 z)
  let ref := cc_flipRef s12
  have hsideX_sf : ∀ {z w : Fin T.map.F}, ¬ T.map.SameFace T.outerFlag z → T.map.SameFace z w →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR z) →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR w) := fun {z w} hno hsf hz => by
    have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR z) (ctx.rim.embR w) := ((ctx.rim.hMr_unt z hno).2.2.1 w).mpr hsf
    exact Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsfR.symm).mono fun _ _ f => Or.inl f) hz
  have hsideY_sf : ∀ {z w : Fin T.map.F}, ¬ T.map.SameFace T.outerFlag z → T.map.SameFace z w →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR z) →
      onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR w) := fun {z w} hno hsf hz => by
    have hsfR : ctx.rim.M_rim.SameFace (ctx.rim.embR z) (ctx.rim.embR w) := ((ctx.rim.hMr_unt z hno).2.2.1 w).mpr hsf
    exact Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsfR.symm).mono fun _ _ f => Or.inl f) hz
  -- Step 4: Cycle trace `Γ_tr m` and `SameFaceSide` transfer from `fm.Γ_base m`:
  let ch32 : Fin 32 → Fin s12.M_tr.F := fun t => emb2 (s12.ch32_1 t)
  let chL : Fin 16 → Fin s12.M_tr.F := fun j => ch32 ⟨j.1, by omega⟩
  let chR : Fin 16 → Fin s12.M_tr.F := fun j => ch32 ⟨16 + j.1, by omega⟩
  let Γ1 (m : Fin 16) : List (Fin s12.M1.F) :=
    (fm.Γ_base m).map fun c => if h : ∃ t : Fin 32, c = cc_r32_0 fm t then s12.ch32_1 h.choose else s12.emb1 c
  let Γ_tr (m : Fin 16) : List (Fin s12.M_tr.F) :=
    List.ofFn (fun k : Fin (dX.Φ_AX m).length =>
      emb (fm.embX ((dX.Φ_AX m)[k.1]'k.2) (dX.hΦ_off_b m _ (List.getElem_mem k.2)).1)) ++
    [chR ⟨15 - m.1, by omega⟩] ++
    List.ofFn (fun k : Fin (dY.Φ_AY m).length =>
      emb (fm.embY ((dY.Φ_AY m)[k.1]'k.2) (dY.hΦ_off_b m _ (List.getElem_mem k.2)).1)) ++
    [chL ⟨15 - m.1, by omega⟩]
  have hΓ_tr_map : ∀ m : Fin 16, (Γ1 m).map emb2 = Γ_tr m := by
    intro m
    dsimp only [Γ1]
    rw [fm.hΓ_base_eq m, List.map_append, List.map_append, List.map_append,
        List.map_append, List.map_append, List.map_append]
    have hm := m.2
    have hXmap : ((List.ofFn fun k : Fin (dX.Φ_AX m).length =>
          fm.embX (dX.Φ_AX m)[k.1] (dX.hΦ_off_b m _ (List.getElem_mem k.2)).1).map
          (fun c => if h : ∃ t : Fin 32, c = cc_r32_0 fm t then s12.ch32_1 h.choose else s12.emb1 c)).map emb2 =
        List.ofFn fun k : Fin (dX.Φ_AX m).length =>
          emb (fm.embX (dX.Φ_AX m)[k.1] (dX.hΦ_off_b m _ (List.getElem_mem k.2)).1) := by
      rw [List.map_map, List.map_ofFn]
      congr 1; funext k; dsimp only [Function.comp_apply]
      have hnot : ¬ ∃ t : Fin 32, fm.embX (dX.Φ_AX m)[k.1] (dX.hΦ_off_b m _ (List.getElem_mem k.2)).1 = cc_r32_0 fm t := by
        rintro ⟨t, ht⟩
        exact s12.hnot_r32_embX t _ _ (by rw [← ht]; exact fm.M_flip.toMap.sameFace_refl _)
      rw [dite_eq_right hnot]
    have hYmap : ((List.ofFn fun k : Fin (dY.Φ_AY m).length =>
          fm.embY (dY.Φ_AY m)[k.1] (dY.hΦ_off_b m _ (List.getElem_mem k.2)).1).map
          (fun c => if h : ∃ t : Fin 32, c = cc_r32_0 fm t then s12.ch32_1 h.choose else s12.emb1 c)).map emb2 =
        List.ofFn fun k : Fin (dY.Φ_AY m).length =>
          emb (fm.embY (dY.Φ_AY m)[k.1] (dY.hΦ_off_b m _ (List.getElem_mem k.2)).1) := by
      rw [List.map_map, List.map_ofFn]
      congr 1; funext k; dsimp only [Function.comp_apply]
      have hnot : ¬ ∃ t : Fin 32, fm.embY (dY.Φ_AY m)[k.1] (dY.hΦ_off_b m _ (List.getElem_mem k.2)).1 = cc_r32_0 fm t := by
        rintro ⟨t, ht⟩
        exact s12.hnot_r32_embY t _ _ (by rw [← ht]; exact fm.M_flip.toMap.sameFace_refl _)
      rw [dite_eq_right hnot]
    have hRmap : (([fm.rungChordR ⟨15 - m.1, by omega⟩].map
          (fun c => if h : ∃ t : Fin 32, c = cc_r32_0 fm t then s12.ch32_1 h.choose else s12.emb1 c)).map emb2) =
        [chR ⟨15 - m.1, by omega⟩] := by
      simp only [List.map_cons, List.map_nil]
      let tR : Fin 32 := ⟨16 + (15 - m.1), by omega⟩
      have heqR : fm.rungChordR ⟨15 - m.1, by omega⟩ = cc_r32_0 fm tR := by
        have hnot : ¬ (16 + (15 - m.1) < 16) := by omega
        have hsub : 16 + (15 - m.1) - 16 = 15 - m.1 := by omega
        dsimp only [cc_r32_0, tR]; simp [hnot, hsub]
      have hex : ∃ t : Fin 32, fm.rungChordR ⟨15 - m.1, by omega⟩ = cc_r32_0 fm t := ⟨tR, heqR⟩
      have hch : hex.choose = tR := by
        by_contra hne
        exact s12.hr32_se_disj0 hex.choose tR hne ((hex.choose_spec.symm.trans heqR) ▸ fm.M_flip.toMap.sameEdge_refl _)
      rw [dite_eq_left hex, hch]
    have hLmap : (([fm.rungChordL ⟨15 - m.1, by omega⟩].map
          (fun c => if h : ∃ t : Fin 32, c = cc_r32_0 fm t then s12.ch32_1 h.choose else s12.emb1 c)).map emb2) =
        [chL ⟨15 - m.1, by omega⟩] := by
      simp only [List.map_cons, List.map_nil]
      let tL : Fin 32 := ⟨15 - m.1, by omega⟩
      have heqL : fm.rungChordL ⟨15 - m.1, by omega⟩ = cc_r32_0 fm tL := by
        have hlt : 15 - m.1 < 16 := by omega
        dsimp only [cc_r32_0, tL]; simp [hlt]
      have hex : ∃ t : Fin 32, fm.rungChordL ⟨15 - m.1, by omega⟩ = cc_r32_0 fm t := ⟨tL, heqL⟩
      have hch : hex.choose = tL := by
        by_contra hne
        exact s12.hr32_se_disj0 hex.choose tL hne ((hex.choose_spec.symm.trans heqL) ▸ fm.M_flip.toMap.sameEdge_refl _)
      rw [dite_eq_left hex, hch]
    dsimp only [Γ_tr]; rw [hXmap, hYmap, hRmap, hLmap]
  have hΓ_r32_uniq : ∀ (m : Fin 16) (t : Fin 32), ∀ c ∈ fm.Γ_base m, fm.M_flip.SameEdge c (cc_r32_0 fm t) → c = cc_r32_0 fm t := by
    intro m t c hc hse0
    rw [fm.hΓ_base_eq m] at hc
    simp only [List.mem_append, List.mem_ofFn, List.mem_singleton] at hc
    have hnotX : ∀ a ha, ¬ fm.M_flip.SameEdge (fm.embX a ha) (cc_r32_0 fm t) := fun a ha h => by
      dsimp only [cc_r32_0] at h; split_ifs at h
      · exact fm.hrung_se_disj.1 _ a ha h.symm
      · exact fm.hrung_se_disj.2.2.1 _ a ha h.symm
    have hnotY : ∀ b hb, ¬ fm.M_flip.SameEdge (fm.embY b hb) (cc_r32_0 fm t) := fun b hb h => by
      dsimp only [cc_r32_0] at h; split_ifs at h
      · exact fm.hrung_se_disj.2.1 _ b hb h.symm
      · exact fm.hrung_se_disj.2.2.2.1 _ b hb h.symm
    rcases hc with ((⟨k, rfl⟩ | rfl) | ⟨k, rfl⟩) | rfl
    · exact (hnotX _ _ hse0).elim
    · dsimp only [cc_r32_0] at hse0 ⊢; split_ifs at hse0 ⊢ with ht
      · exact (fm.hrung_se_disj.2.2.2.2.2.2 _ _ hse0.symm).elim
      · have hjeq : (⟨15 - m.1, by omega⟩ : Fin 16) = ⟨t.1 - 16, by omega⟩ := by
          by_contra hne; exact fm.hrung_se_disj.2.2.2.2.2.1 _ _ hne hse0
        rw [hjeq]
    · exact (hnotY _ _ hse0).elim
    · dsimp only [cc_r32_0] at hse0 ⊢; split_ifs at hse0 ⊢ with ht
      · have hjeq : (⟨15 - m.1, by omega⟩ : Fin 16) = ⟨t.1, ht⟩ := by
          by_contra hne; exact fm.hrung_se_disj.2.2.2.2.1 _ _ hne hse0
        rw [hjeq]
      · exact (fm.hrung_se_disj.2.2.2.2.2.2 _ _ hse0).elim
  have hsfs_unt : ∀ (m : Fin 16) (u : Fin fm.M_flip.F), (∀ t, ¬ fm.M_flip.SameFace (cc_r32_0 fm t) u) →
      (s12.M_tr.SameFaceSide (Γ_tr m) (emb u) (emb fm.f_center) ↔ fm.M_flip.SameFaceSide (fm.Γ_base m) u fm.f_center) := by
    intro m u hu
    rw [← hΓ_tr_map m, s12.h2_sfs (Γ1 m)]
    exact (s12.h1_sfs (fm.Γ_base m) (hΓ_r32_uniq m)).1 u fm.f_center hu s12.hnot_r32_ctr
  have hΓ_tr_chordX : ∀ (m : Fin 16) (k : ℕ) (hk : k < (dX.Φ_AX m).length)
      (hkT : k < (dX.Φ_AX_T m).length) (hk1 : k < (dX.nds_AX m).length) (hk2 : k + 1 < (dX.nds_AX m).length)
      (i : Fin R.cells.length) (hi : inRecX ctx i),
      (dX.Φ_AX_T m)[k]'hkT = (T.cellData i hi.1).chord ((dX.nds_AX m)[k]'hk1) ((dX.nds_AX m)[k + 1]'hk2) →
      (dX.nds_AX m)[k]'hk1 ∈ R.cells[i].ports → (dX.nds_AX m)[k + 1]'hk2 ∈ R.cells[i].ports →
      (ref (.inX i hi)).chord ((dX.nds_AX m)[k]'hk1) ((dX.nds_AX m)[k + 1]'hk2) =
        emb (fm.embX ((dX.Φ_AX m)[k]'hk) (dX.hΦ_off_b m _ (List.getElem_mem hk)).1) := by
    intro m k hk hkT hk1 hk2 i hi hch hp1 hp2
    have hne : (dX.nds_AX m)[k]'hk1 ≠ (dX.nds_AX m)[k + 1]'hk2 := fun h => by
      have := ((dX.hnds_nd m).getElem_inj_iff).mp h; omega
    have hnoA : ¬ T.map.SameFace T.outerFlag (T.cellData i hi.1).faceA := fun h => (T.cell_ne_outer i hi.1).1 h.symm
    have hnoB : ¬ T.map.SameFace T.outerFlag (T.cellData i hi.1).faceB := fun h => (T.cell_ne_outer i hi.1).2 h.symm
    have hΦ_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR ((dX.Φ_AX_T m)[k]'hkT)) := by
      rw [← dX.hΦ_out m k hk hkT]
      by_contra hnot
      exact (dX.hΦ_off_b m _ (List.getElem_mem hk)).1
        ((Map.splitSide_bdryFace_iff ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle _).mpr hnot)
    have hΦ2_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.map.t2 ((dX.Φ_AX_T m)[k]'hkT))) := by
      rw [← ctx.rim.hMr_t2, ← dX.hΦ_out m k hk hkT,
        ← (Map.splitSide_t2_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle ((dX.Φ_AX m)[k]'hk))]
      by_contra hnot
      exact (dX.hΦ_off_b m _ (List.getElem_mem hk)).2
        ((Map.splitSide_bdryFace_iff ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle _).mpr hnot)
    have hnsp : ¬ cc_isSplit2X ctx i := by
      rintro ⟨hi', hlen2, hnot_other⟩
      have hA_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.cellData i hi.1).faceA) :=
        hsideX_sf (fun h => hnoA (h.trans ((T.cellData i hi.1).chord_sameFace_faceA _ hp1 _ hp2 hne)))
          ((T.cellData i hi.1).chord_sameFace_faceA _ hp1 _ hp2 hne) (hch ▸ hΦ_in)
      have hB_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (T.cellData i hi.1).faceB) :=
        hsideX_sf (fun h => hnoB (h.trans ((T.cellData i hi.1).chord_t2_faceB_of_two hlen2 _ hp1 _ hp2 hne)))
          ((T.cellData i hi.1).chord_t2_faceB_of_two hlen2 _ hp1 _ hp2 hne) (hch ▸ hΦ2_in)
      cases harc : arcChoice i <;> simp only [harc, Bool.false_eq_true, ↓reduceIte] at hnot_other
      · exact hnot_other hB_in
      · exact hnot_other hA_in
    have hceq : toMX ((T.cellData i hi.1).chord _ _) (hch ▸ hΦ_in) = (dX.Φ_AX m)[k]'hk :=
      Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle
        ((Map.splitOut_splitIn _ _ _ _ _).trans (by rw [← hch, dX.hΦ_out m k hk hkT]))
    dsimp only [ref, cc_flipRef, cc_mkDirectX, cc_cellRef_of_ports_eq]
    rw [dite_eq_right hnsp]; dsimp only; rw [dite_eq_left (hch ▸ hΦ_in)]
    dsimp only [cc_toFlipX]
    have hsubX : ∀ u v (hu : ¬ MX.SameFace (ccBX ctx) u) (hv : ¬ MX.SameFace (ccBX ctx) v),
        u = v → emb (fm.embX u hu) = emb (fm.embX v hv) := by rintro u _ hu hv rfl; rfl
    exact hsubX _ _ _ _ hceq
  have hΓ_tr_chordY : ∀ (m : Fin 16) (k : ℕ) (hk : k < (dY.Φ_AY m).length)
      (hkT : k < (dY.Φ_AY_T m).length) (hk1 : k < (dY.nds_AY m).length) (hk2 : k + 1 < (dY.nds_AY m).length)
      (i : Fin R.cells.length) (hi : inRecY ctx i),
      (dY.Φ_AY_T m)[k]'hkT = (T.cellData i hi.1).chord ((dY.nds_AY m)[k]'hk1) ((dY.nds_AY m)[k + 1]'hk2) →
      (dY.nds_AY m)[k]'hk1 ∈ R.cells[i].ports → (dY.nds_AY m)[k + 1]'hk2 ∈ R.cells[i].ports →
      (ref (.inY i hi)).chord ((dY.nds_AY m)[k]'hk1) ((dY.nds_AY m)[k + 1]'hk2) =
        emb (fm.embY ((dY.Φ_AY m)[k]'hk) (dY.hΦ_off_b m _ (List.getElem_mem hk)).1) := by
    intro m k hk hkT hk1 hk2 i hi hch hp1 hp2
    have hne : (dY.nds_AY m)[k]'hk1 ≠ (dY.nds_AY m)[k + 1]'hk2 := fun h => by
      have := ((dY.hnds_nd m).getElem_inj_iff).mp h; omega
    have hnoA : ¬ T.map.SameFace T.outerFlag (T.cellData i hi.1).faceA := fun h => (T.cell_ne_outer i hi.1).1 h.symm
    have hnoB : ¬ T.map.SameFace T.outerFlag (T.cellData i hi.1).faceB := fun h => (T.cell_ne_outer i hi.1).2 h.symm
    have hΦ_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR ((dY.Φ_AY_T m)[k]'hkT)) := by
      rw [← dY.hΦ_out m k hk hkT]
      by_contra hnot
      exact (dY.hΦ_off_b m _ (List.getElem_mem hk)).1
        ((Map.splitSide_bdryFace_iff ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle _).mpr hnot)
    have hΦ2_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.map.t2 ((dY.Φ_AY_T m)[k]'hkT))) := by
      rw [← ctx.rim.hMr_t2, ← dY.hΦ_out m k hk hkT,
        ← (Map.splitSide_t2_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle ((dY.Φ_AY m)[k]'hk))]
      by_contra hnot
      exact (dY.hΦ_off_b m _ (List.getElem_mem hk)).2
        ((Map.splitSide_bdryFace_iff ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle _).mpr hnot)
    have hnsp : ¬ cc_isSplit2Y ctx i := by
      rintro ⟨hi', hlen2, hnot_other⟩
      have hA_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.cellData i hi.1).faceA) :=
        hsideY_sf (fun h => hnoA (h.trans ((T.cellData i hi.1).chord_sameFace_faceA _ hp1 _ hp2 hne)))
          ((T.cellData i hi.1).chord_sameFace_faceA _ hp1 _ hp2 hne) (hch ▸ hΦ_in)
      have hB_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (T.cellData i hi.1).faceB) :=
        hsideY_sf (fun h => hnoB (h.trans ((T.cellData i hi.1).chord_t2_faceB_of_two hlen2 _ hp1 _ hp2 hne)))
          ((T.cellData i hi.1).chord_t2_faceB_of_two hlen2 _ hp1 _ hp2 hne) (hch ▸ hΦ2_in)
      cases harc : arcChoice i <;> simp only [harc, Bool.false_eq_true, ↓reduceIte] at hnot_other
      · exact hnot_other hB_in
      · exact hnot_other hA_in
    have hceq : toMY ((T.cellData i hi.1).chord _ _) (hch ▸ hΦ_in) = (dY.Φ_AY m)[k]'hk :=
      Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle
        ((Map.splitOut_splitIn _ _ _ _ _).trans (by rw [← hch, dY.hΦ_out m k hk hkT]))
    dsimp only [ref, cc_flipRef, cc_mkDirectY, cc_cellRef_of_ports_eq]
    rw [dite_eq_right hnsp]; dsimp only; rw [dite_eq_left (hch ▸ hΦ_in)]
    dsimp only [cc_toFlipY]
    have hsubY : ∀ u v (hu : ¬ MY.SameFace (ccBY ctx) u) (hv : ¬ MY.SameFace (ccBY ctx) v),
        u = v → emb (fm.embY u hu) = emb (fm.embY v hv) := by rintro u _ hu hv rfl; rfl
    exact hsubY _ _ _ _ hceq
  -- Assemble `FlipTracedMapData`:
  refine ⟨⟨s12.M_tr, s12.hMtr_val, s12.hMtr_chi, emb, s12.hnode_iff, s12.hlab, s12.ht0, s12.ht2, s12.hse,
    emb fm.f_out, emb fm.f_center, rfl, rfl, s12.hf_out_app, s12.hf_ctr_app, s12.hout_ne_ctr,
    chL, chR, ref, ?_, ?_, fun idx => cc_flipRef_ne_oc s12 idx,
    fun _ _ hne => cc_flipRef_disj s12 hne,
    fun _ _ hne _ ha _ hb hab _ ha' _ hb' hab' => cc_flipRef_ch_disj s12 hne ha hb hab ha' hb' hab',
    Γ_tr, fun _ => rfl, hΓ_tr_chordX, hΓ_tr_chordY, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    have hch := congrArg emb2 (s12.h1_ch_eq ⟨j.1, by omega⟩)
    dsimp only [cc_a32, cc_b32] at hch; simp only [j.2, ↓reduceDIte] at hch
    exact hch
  · intro j
    have hj := j.2
    have hnot : ¬ (16 + j.1 < 16) := by omega
    have hsub : 16 + j.1 - 16 = j.1 := by omega
    have hch := congrArg emb2 (s12.h1_ch_eq ⟨16 + j.1, by omega⟩)
    dsimp only [cc_a32, cc_b32] at hch; simp only [hnot, ↓reduceDIte, hsub] at hch
    exact hch
  · -- `hΓ_tr_sep`:
    intro m h
    exact fm.hΓ_base_sep m ((hsfs_unt m fm.f_out s12.hnot_r32_out).mp h.symm)
  · -- `hΓ_tr_nested`:
    intro m₁ m₂ h12 c hc
    dsimp only [Γ_tr] at hc
    simp only [List.mem_append, List.mem_ofFn, List.mem_singleton] at hc
    rcases hc with ((⟨k, rfl⟩ | rfl) | ⟨k, rfl⟩) | rfl
    · rw [hsfs_unt m₂ _ (fun t => s12.hnot_r32_embX t _ _), fm.hΓ_base_X_iff]
      exact (dX.hInDisk_nested m₁ m₂ h12 _ (List.getElem_mem k.2)).1
    · let tR : Fin 32 := ⟨16 + (15 - m₁.1), by omega⟩
      have hm1 := m₁.2
      have hnot : ¬ (16 + (15 - m₁.1) < 16) := by omega
      have hsub : 16 + (15 - m₁.1) - 16 = 15 - m₁.1 := by omega
      have h1 := (s12.h1_sfs (fm.Γ_base m₂) (hΓ_r32_uniq m₂)).2 tR fm.f_center s12.hnot_r32_ctr
      rw [← hΓ_tr_map m₂, s12.h2_sfs (Γ1 m₂)]
      refine Relation.EqvGen.trans _ _ _ h1.2.2 (h1.1.mpr ?_)
      dsimp only [cc_r32_0, tR]; simp only [hnot, ↓reduceDIte, hsub]
      refine Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp (fm.hrungR_props ⟨15 - m₁.1, by omega⟩).1.symm).mono fun _ _ f => Or.inl f) ?_
      exact (fm.hΓ_base_stripR_iff m₂ (⟨15 - m₁.1, by omega⟩ : Fin 16).castSucc).mpr (by
        simp only [Fin.val_castSucc]; have : m₁.1 < m₂.1 := h12; omega)
    · rw [hsfs_unt m₂ _ (fun t => s12.hnot_r32_embY t _ _), fm.hΓ_base_Y_iff]
      exact (dY.hInDisk_nested m₁ m₂ h12 _ (List.getElem_mem k.2)).1
    · let tL : Fin 32 := ⟨15 - m₁.1, by omega⟩
      have hm1 := m₁.2
      have hlt : 15 - m₁.1 < 16 := by omega
      have h1 := (s12.h1_sfs (fm.Γ_base m₂) (hΓ_r32_uniq m₂)).2 tL fm.f_center s12.hnot_r32_ctr
      rw [← hΓ_tr_map m₂, s12.h2_sfs (Γ1 m₂)]
      refine Relation.EqvGen.trans _ _ _ h1.2.2 (h1.1.mpr ?_)
      dsimp only [cc_r32_0, tL]; simp only [hlt, ↓reduceDIte]
      refine Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp (fm.hrungL_props ⟨15 - m₁.1, by omega⟩).1.symm).mono fun _ _ f => Or.inl f) ?_
      exact (fm.hΓ_base_stripL_iff m₂ (⟨15 - m₁.1, by omega⟩ : Fin 16).castSucc).mpr (by
        simp only [Fin.val_castSucc]; have : m₁.1 < m₂.1 := h12; omega)
  · -- `hΓ_tr_X_disk`:
    intro m i hi
    by_cases hsp : cc_isSplit2X ctx i
    · have hmem : i ∈ s12.split2Idxs := (s12.hsp2_mem i).mpr (Or.inl hsp)
      let k : Fin s12.split2Cells.length := ⟨s12.split2Idxs.idxOf i, s12.hsp2_len.symm ▸ List.idxOf_lt_length_iff.mpr hmem⟩
      have hgk : s12.split2Idxs[k.1]'(s12.hsp2_len ▸ k.2) = i := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
      have hfk : s12.split2Face k = toFlipX (T.shrunkFace arcChoice i) hi.2 := s12.hsp2_face_X k i hi hgk
      have hrf : (if arcChoice i then (ref (.inX i hi)).faceB else (ref (.inX i hi)).faceA) =
          (if arcChoice i then (s12.refs2 k).faceB else (s12.refs2 k).faceA) := by
        cases harc : arcChoice i <;>
          (dsimp only [ref, cc_flipRef, cc_cellRef_of_ports_eq]; rw [dite_eq_left hsp])
      rw [hrf, ← hΓ_tr_map m]
      have hsame : s12.M_tr.SameFaceSide ((Γ1 m).map emb2)
          (if arcChoice i then (s12.refs2 k).faceB else (s12.refs2 k).faceA) (emb (s12.split2Face k)) := by
        cases arcChoice i
        · exact (s12.h2_refs_sfs k (Γ1 m)).1
        · exact (s12.h2_refs_sfs k (Γ1 m)).2
      have hsfs_sp := (s12.h2_sfs (Γ1 m) (s12.emb1 (s12.split2Face k)) (s12.emb1 fm.f_center)).trans
        ((s12.h1_sfs (fm.Γ_base m) (hΓ_r32_uniq m)).1 (s12.split2Face k) fm.f_center (s12.hnot_r32_sp2 k) s12.hnot_r32_ctr)
      exact ⟨fun h => (fm.hΓ_base_X_iff m _ _).mp (hfk ▸ hsfs_sp.mp (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsame) h)),
             fun h => Relation.EqvGen.trans _ _ _ hsame (hsfs_sp.mpr (hfk.symm ▸ (fm.hΓ_base_X_iff m _ _).mpr h))⟩
    · have hsubFX : ∀ u v hu hv, u = v → emb (toFlipX u hu) = emb (toFlipX v hv) := by rintro u _ hu hv rfl; rfl
      have hshr : (if arcChoice i then (ref (.inX i hi)).faceB else (ref (.inX i hi)).faceA) =
          emb (toFlipX (T.shrunkFace arcChoice i) hi.2) := by
        cases harc : arcChoice i <;>
          (dsimp only [ref, cc_flipRef, cc_mkDirectX, cc_cellRef_of_ports_eq]
           rw [dite_eq_right hsp]; dsimp only
           exact hsubFX _ _ _ _ (by simp [TracedMap.shrunkFace, hi.1, harc]))
      rw [hshr]; dsimp only [toFlipX, cc_toFlipX]
      rw [hsfs_unt m _ (fun t => s12.hnot_r32_embX t _ _), fm.hΓ_base_X_iff]; exact Iff.rfl
  · -- `hΓ_tr_Y_disk`:
    intro m i hi
    by_cases hsp : cc_isSplit2Y ctx i
    · have hmem : i ∈ s12.split2Idxs := (s12.hsp2_mem i).mpr (Or.inr hsp)
      let k : Fin s12.split2Cells.length := ⟨s12.split2Idxs.idxOf i, s12.hsp2_len.symm ▸ List.idxOf_lt_length_iff.mpr hmem⟩
      have hgk : s12.split2Idxs[k.1]'(s12.hsp2_len ▸ k.2) = i := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
      have hfk : s12.split2Face k = toFlipY (T.shrunkFace arcChoice i) hi.2 := s12.hsp2_face_Y k i hi hgk
      have hrf : (if arcChoice i then (ref (.inY i hi)).faceB else (ref (.inY i hi)).faceA) =
          (if arcChoice i then (s12.refs2 k).faceB else (s12.refs2 k).faceA) := by
        cases harc : arcChoice i <;>
          (dsimp only [ref, cc_flipRef, cc_cellRef_of_ports_eq]; rw [dite_eq_left hsp])
      rw [hrf, ← hΓ_tr_map m]
      have hsame : s12.M_tr.SameFaceSide ((Γ1 m).map emb2)
          (if arcChoice i then (s12.refs2 k).faceB else (s12.refs2 k).faceA) (emb (s12.split2Face k)) := by
        cases arcChoice i
        · exact (s12.h2_refs_sfs k (Γ1 m)).1
        · exact (s12.h2_refs_sfs k (Γ1 m)).2
      have hsfs_sp := (s12.h2_sfs (Γ1 m) (s12.emb1 (s12.split2Face k)) (s12.emb1 fm.f_center)).trans
        ((s12.h1_sfs (fm.Γ_base m) (hΓ_r32_uniq m)).1 (s12.split2Face k) fm.f_center (s12.hnot_r32_sp2 k) s12.hnot_r32_ctr)
      exact ⟨fun h => (fm.hΓ_base_Y_iff m _ _).mp (hfk ▸ hsfs_sp.mp (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsame) h)),
             fun h => Relation.EqvGen.trans _ _ _ hsame (hsfs_sp.mpr (hfk.symm ▸ (fm.hΓ_base_Y_iff m _ _).mpr h))⟩
    · have hsubFY : ∀ u v hu hv, u = v → emb (toFlipY u hu) = emb (toFlipY v hv) := by rintro u _ hu hv rfl; rfl
      have hshr : (if arcChoice i then (ref (.inY i hi)).faceB else (ref (.inY i hi)).faceA) =
          emb (toFlipY (T.shrunkFace arcChoice i) hi.2) := by
        cases harc : arcChoice i <;>
          (dsimp only [ref, cc_flipRef, cc_mkDirectY, cc_cellRef_of_ports_eq]
           rw [dite_eq_right hsp]; dsimp only
           exact hsubFY _ _ _ _ (by simp [TracedMap.shrunkFace, hi.1, harc]))
      rw [hshr]; dsimp only [toFlipY, cc_toFlipY]
      rw [hsfs_unt m _ (fun t => s12.hnot_r32_embY t _ _), fm.hΓ_base_Y_iff]; exact Iff.rfl
  · -- `hΓ_tr_L_disk`:
    intro m j
    let tL : Fin 32 := ⟨j.1, by omega⟩
    rw [← hΓ_tr_map m]
    have h1 := (s12.h1_sfs (fm.Γ_base m) (hΓ_r32_uniq m)).2 tL fm.f_center s12.hnot_r32_ctr
    have heq : (ref (.rungL j)).faceA = emb2 (s12.refs32_1 tL).faceA := rfl
    rw [heq, s12.h2_sfs (Γ1 m), h1.1]
    dsimp only [cc_r32_0, tL]; simp only [j.2, ↓reduceDIte]
    have hsf : fm.M_flip.SameFaceSide (fm.Γ_base m) (fm.stripL j.castSucc) (fm.rungChordL j) :=
      (Map.sameFace_iff_eqvGen.mp (fm.hrungL_props j).1).mono fun _ _ f => Or.inl f
    have hiff : fm.M_flip.SameFaceSide (fm.Γ_base m) (fm.rungChordL j) fm.f_center ↔
        fm.M_flip.SameFaceSide (fm.Γ_base m) (fm.stripL j.castSucc) fm.f_center :=
      ⟨fun h => Relation.EqvGen.trans _ _ _ hsf h, fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsf) h⟩
    exact hiff.trans ((fm.hΓ_base_stripL_iff m j.castSucc).trans (by simp [Fin.val_castSucc]))
  · -- `hΓ_tr_R_disk`:
    intro m j
    let tR : Fin 32 := ⟨16 + j.1, by omega⟩
    have hj := j.2
    have hnot : ¬ (16 + j.1 < 16) := by omega
    have hsub : 16 + j.1 - 16 = j.1 := by omega
    rw [← hΓ_tr_map m]
    have h1 := (s12.h1_sfs (fm.Γ_base m) (hΓ_r32_uniq m)).2 tR fm.f_center s12.hnot_r32_ctr
    have heq : (ref (.rungR j)).faceA = emb2 (s12.refs32_1 tR).faceA := rfl
    rw [heq, s12.h2_sfs (Γ1 m), h1.1]
    dsimp only [cc_r32_0, tR]; simp only [hnot, ↓reduceDIte, hsub]
    have hsf : fm.M_flip.SameFaceSide (fm.Γ_base m) (fm.stripR j.castSucc) (fm.rungChordR j) :=
      (Map.sameFace_iff_eqvGen.mp (fm.hrungR_props j).1).mono fun _ _ f => Or.inl f
    have hiff : fm.M_flip.SameFaceSide (fm.Γ_base m) (fm.rungChordR j) fm.f_center ↔
        fm.M_flip.SameFaceSide (fm.Γ_base m) (fm.stripR j.castSucc) fm.f_center :=
      ⟨fun h => Relation.EqvGen.trans _ _ _ hsf h, fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsf) h⟩
    exact hiff.trans ((fm.hΓ_base_stripR_iff m j.castSucc).trans (by simp [Fin.val_castSucc]))

end FlipTracedMap

end Wall

end MinorDecomp


module

public import MinorDecomp.Dyn.WramDynOpsMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Root-Path Rebuild Bridges (`WramDynOpsRebuild`)

Builds on `WramDynOpsMath.lean` to provide the generic root-path bottom-up rebuild bridges
(`dynSlotRun`, `dynPathRebuild_pre`, `dynPathRebuild_post`, `dynPathRebuild_clExtraPre`,
`dynPathRebuild_witExtraPre`) and the `DynTDCoreValid` assembly lemmas (`dynDelEdge_coreValid`,
`dynFlipColor_coreValid`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Generic Root-Path Rebuild Bridge and `DynTDCoreValid` Assembly -/

section PathRebuildBridge

/-- Slot-indexed automaton target run for `D : AnnotatedTD (Fin m)` embedded via `nid`. -/
noncomputable def dynSlotRun {m ell : ℕ} {Q : Type*}
    {G : SimpleGraph ℕ} {n : ℕ} {D : AnnotatedTD (Fin m)}
    (hD : D.IsAnnotatedTD G (Finset.range n)) (hbin : D.tree.IsBinary)
    (A : DetTDAutomaton ell Q) (hsym : A.IsSymmetric) (nid : Fin m → ℕ) (idx : ℕ) : Q :=
  if h : ∃ v : Fin m, nid v = idx then
    A.run hsym (BoundariedTD.ofAnnotatedTD D)
      (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
      ⟨hD, Finset.empty_subset _, rfl⟩ hbin (Classical.choose h)
  else
    A.init ⟨⊥, ∅, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩

lemma dynSlotRun_nid {m ell : ℕ} {Q : Type*}
    {G : SimpleGraph ℕ} {n : ℕ} {D : AnnotatedTD (Fin m)}
    (hD : D.IsAnnotatedTD G (Finset.range n)) (hbin : D.tree.IsBinary)
    (A : DetTDAutomaton ell Q) (hsym : A.IsSymmetric) {nid : Fin m → ℕ}
    (hinj : Function.Injective nid) (v : Fin m) :
    dynSlotRun hD hbin A hsym nid (nid v) =
      A.run hsym (BoundariedTD.ofAnnotatedTD D)
        (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
        ⟨hD, Finset.empty_subset _, rfl⟩ hbin v := by
  unfold dynSlotRun
  have hex : ∃ w : Fin m, nid w = nid v := ⟨v, rfl⟩
  rw [dite_eq_left hex, hinj (Classical.choose_spec hex)]

/-- Helper: at any step `i` of `TdRebuildInv` on a fixed annotated tree `D` whose initial stats
match `D`, every live node `v` keeps exact cached `height`, `size`, and `cmpsize`. -/
private lemma dynPathRebuild_stats_eq {m cap ell S n i : ℕ} {Q : Type*}
    {G : SimpleGraph ℕ} {D : AnnotatedTD (Fin m)}
    (hD : D.IsAnnotatedTD G (Finset.range n)) (hbin : D.tree.IsBinary)
    (A : ∀ ell' : ℕ, DetTDAutomaton ell' Q)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    {parL leftL rightL ord : List ℕ} {qOf : ℕ → Q} {dyn0 dyn : TdDynArrays}
    {nid : Fin m → ℕ}
    (hnid_lt : ∀ v : Fin m, nid v < cap) (hnid_inj : Function.Injective nid)
    (hpar_eq : ∀ v : Fin m, parL.getD (nid v) cap =
      match D.tree.parent v with | none => cap | some p => nid p)
    (hch_eq : ∀ v : Fin m,
      let l := leftL.getD (nid v) cap
      let r := rightL.getD (nid v) cap
      (l = cap → r = cap → D.tree.children v = ∅) ∧
      (l < cap → r = cap → ∃ y : Fin m, nid y = l ∧ D.tree.children v = {y}) ∧
      (l = cap → r < cap → ∃ z : Fin m, nid z = r ∧ D.tree.children v = {z}) ∧
      (l < cap → r < cap → ∃ y z : Fin m, y ≠ z ∧ nid y = l ∧ nid z = r ∧
        D.tree.children v = {y, z}) ∧
      l ≤ cap ∧ r ≤ cap)
    (hht_eq : ∀ v : Fin m, dyn0.hList.getD (nid v) 0 = D.tree.height v)
    (hsz_eq : ∀ v : Fin m, dyn0.sList.getD (nid v) 0 = D.tree.size v)
    (hcmp_eq : ∀ v : Fin m, dyn0.cList.getD (nid v) 0 = (D.component v).card)
    (hinv : TdRebuildInv A StateRep cap ell S parL leftL rightL
      (annSlotFinGraph D nid) qOf dyn0 ord i dyn) (v : Fin m) :
    dyn.hList.getD (nid v) 0 = D.tree.height v ∧
    dyn.sList.getD (nid v) 0 = D.tree.size v ∧
    dyn.cList.getD (nid v) 0 = (D.component v).card := by
  induction hszv : D.tree.size v using Nat.strongRecOn generalizing v with
  | ind szv ihv =>
    rw [← hszv]
    by_cases hrebuilt : ∃ j < i, ord.getD j 0 = nid v
    · obtain ⟨j, hji, hjv⟩ := hrebuilt
      have hstep := hinv.2.2.2.2.2.2 j hji
      dsimp only at hstep
      rw [hjv] at hstep
      have hch_v := hch_eq v; dsimp only at hch_v
      have hcomp_rec := annotatedTD_card_component_rec hD hbin v
      have hadh_v := annSlotFinGraph_adhesion_eq hnid_inj hnid_lt hpar_eq v
      have hsz_ch : ∀ c ∈ D.tree.children v, D.tree.size c < szv := fun c hc => by
        have h1 := D.tree.size_eq_one_add_sum_children v
        have h2 := Finset.single_le_sum (f := D.tree.size) (fun _ _ => Nat.zero_le _) hc
        wr_omega
      wr_set lv := leftL.getD (nid v) cap
      wr_set rv := rightL.getD (nid v) cap
      by_cases hlv : lv < cap
      · by_cases hrv : rv < cap
        · obtain ⟨y, z, hyz, hy, hz, hch2⟩ := hch_v.2.2.2.1 hlv hrv
          have ihy := ihv (D.tree.size y) (hsz_ch y (by rw [hch2]; simp)) y rfl
          have ihz := ihv (D.tree.size z) (hsz_ch z (by rw [hch2]; simp)) z rfl
          have hht_v : D.tree.height v = 1 + max (D.tree.height y) (D.tree.height z) := by
            rw [D.tree.height_eq_succ_sup_children ⟨y, by rw [hch2]; simp⟩, hch2]; simp
          have hsz_v : D.tree.size v = 1 + D.tree.size y + D.tree.size z := by
            rw [D.tree.size_eq_one_add_sum_children, hch2, Finset.sum_pair hyz]; wr_omega
          rw [hstep.1, hstep.2.1, hstep.2.2.1, hht_v, hsz_v, hcomp_rec.2.2 y z hyz hch2,
            hadh_v, annSlotFinGraph_nid hnid_inj v]
          simp only [hlv, hrv, ↓reduceIte]
          rw [← hy, ← hz, ihy.1, ihy.2.1, ihy.2.2, ihz.1, ihz.2.1, ihz.2.2]
          exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨y, hy, hch1⟩ := hch_v.2.1 hlv (by wr_omega)
          have ihy := ihv (D.tree.size y) (hsz_ch y (by rw [hch1]; simp)) y rfl
          have hht_v : D.tree.height v = 1 + D.tree.height y := by
            rw [D.tree.height_eq_succ_sup_children ⟨y, by rw [hch1]; simp⟩, hch1]; simp
          have hsz_v : D.tree.size v = 1 + D.tree.size y := by
            rw [D.tree.size_eq_one_add_sum_children, hch1, Finset.sum_singleton]
          rw [hstep.1, hstep.2.1, hstep.2.2.1, hht_v, hsz_v, hcomp_rec.2.1 y hch1,
            hadh_v, annSlotFinGraph_nid hnid_inj v]
          simp only [hlv, hrv, ↓reduceIte]
          rw [← hy, ihy.1, ihy.2.1, ihy.2.2]
          dsimp only [bagFinGraph]
          exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
      · by_cases hrv : rv < cap
        · obtain ⟨z, hz, hch1⟩ := hch_v.2.2.1 (by wr_omega) hrv
          have ihz := ihv (D.tree.size z) (hsz_ch z (by rw [hch1]; simp)) z rfl
          have hht_v : D.tree.height v = 1 + D.tree.height z := by
            rw [D.tree.height_eq_succ_sup_children ⟨z, by rw [hch1]; simp⟩, hch1]; simp
          have hsz_v : D.tree.size v = 1 + D.tree.size z := by
            rw [D.tree.size_eq_one_add_sum_children, hch1, Finset.sum_singleton]
          rw [hstep.1, hstep.2.1, hstep.2.2.1, hht_v, hsz_v, hcomp_rec.2.1 z hch1,
            hadh_v, annSlotFinGraph_nid hnid_inj v]
          simp only [hlv, hrv, ↓reduceIte]
          rw [← hz, ihz.1, ihz.2.1, ihz.2.2]
          dsimp only [bagFinGraph]
          exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
        · have hch0 := hch_v.1 (by wr_omega) (by wr_omega)
          have hht_v : D.tree.height v = 1 := D.tree.height_leaf hch0
          have hsz_v : D.tree.size v = 1 := by
            rw [D.tree.size_eq_one_add_sum_children, hch0, Finset.sum_empty]
            rfl
          rw [hstep.1, hstep.2.1, hstep.2.2.1, hht_v, hsz_v, hcomp_rec.1 hch0,
            hadh_v, annSlotFinGraph_nid hnid_inj v]
          dsimp only [lv, rv] at hlv hrv ⊢
          simp only [hlv, hrv, ↓reduceIte, bagFinGraph]
          exact ⟨by simp, by simp, by simp⟩
    · have hpres := hinv.2.2.2.2.2.1 (nid v) (hnid_lt v) (fun j hj heq => hrebuilt ⟨j, hj, heq⟩)
      exact ⟨hpres.1.trans (hht_eq v), hpres.2.1.trans (hsz_eq v), hpres.2.2.1.trans (hcmp_eq v)⟩

/-- Generic `TdRebuildPre` for rebuilding any symmetric `DetTDAutomaton` along the root path
`(dynNodePath D.tree x).map nid` when all off-path nodes already hold valid states and all
cached tree statistics (`height`, `size`, `cmpsize`) already match `D`. -/
theorem dynPathRebuild_pre {m ws cap ell S scrWords n : ℕ} {Q : Type*}
    {G : SimpleGraph ℕ} {D : AnnotatedTD (Fin m)}
    (hD : D.IsAnnotatedTD G (Finset.range n)) (hbin : D.tree.IsBinary)
    (hw : D.toRootedTD.WidthAtMost ell)
    (A : ∀ ell' : ℕ, DetTDAutomaton ell' Q) (hsym : (A ell).IsSymmetric)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    (CtxOk : ∀ _ell : ℕ, List ℕ → Prop)
    (ExtraPre : TDAutEvalIn Q → Prop)
    {parL leftL rightL blL bagF edgesF ctx : List ℕ} {dyn0 : TdDynArrays}
    {nid : Fin m → ℕ} (x : Fin m)
    (hm_le : m ≤ cap) (hnid_lt : ∀ v : Fin m, nid v < cap) (hnid_inj : Function.Injective nid)
    (hpar_len : parL.length = cap) (hleft_len : leftL.length = cap)
    (hright_len : rightL.length = cap) (hbl_len : blL.length = cap)
    (hbag_len : bagF.length = cap * (ell + 1))
    (hedges_len : edgesF.length = cap * ((ell + 1) * (ell + 1)))
    (hh_len : dyn0.hList.length = cap) (hs_len : dyn0.sList.length = cap)
    (hc_len : dyn0.cList.length = cap) (hst_len : dyn0.stateFlat.length = cap * S)
    (hpar_eq : ∀ v : Fin m, parL.getD (nid v) cap =
      match D.tree.parent v with | none => cap | some p => nid p)
    (hch_eq : ∀ v : Fin m,
      let l := leftL.getD (nid v) cap
      let r := rightL.getD (nid v) cap
      (l = cap → r = cap → D.tree.children v = ∅) ∧
      (l < cap → r = cap → ∃ y : Fin m, nid y = l ∧ D.tree.children v = {y}) ∧
      (l = cap → r < cap → ∃ z : Fin m, nid z = r ∧ D.tree.children v = {z}) ∧
      (l < cap → r < cap → ∃ y z : Fin m, y ≠ z ∧ nid y = l ∧ nid z = r ∧
        D.tree.children v = {y, z}) ∧
      l ≤ cap ∧ r ≤ cap)
    (hbl_eq : ∀ v : Fin m, blL.getD (nid v) 0 = (D.bag v).card)
    (hbag_eq : ∀ v : Fin m, flatRow bagF (ell + 1) (nid v) = encodeBagRow (ell + 1) (D.bag v))
    (hedge_eq : ∀ v : Fin m, flatRow edgesF ((ell + 1) * (ell + 1)) (nid v) =
      encodeClAdj (ell + 1) (bagFinGraph (D.bag v) (D.edges v)))
    (hht_eq : ∀ v : Fin m, dyn0.hList.getD (nid v) 0 = D.tree.height v)
    (hsz_eq : ∀ v : Fin m, dyn0.sList.getD (nid v) 0 = D.tree.size v)
    (hcmp_eq : ∀ v : Fin m, dyn0.cList.getD (nid v) 0 = (D.component v).card)
    (hoff_state : ∀ v : Fin m, ¬ D.tree.Ancestor v x →
      StateRep ell (D.adhesion v) (dynSlotRun hD hbin (A ell) hsym nid (nid v))
        (flatRow dyn0.stateFlat S (nid v)))
    (hctx : CtxOk ell ctx) (hscr : 1 ≤ scrWords)
    (hws : cap + cap * ((ell + 1) * (ell + 1)) + cap * S + 3 * (ell + 1) + scrWords +
      (dynNodePath D.tree x).length + 64 < 2 ^ ws)
    (hws_cmp : 2 * n + (ell + 1) < 2 ^ ws)
    (hExtra : ∀ (w : Fin m) (dyn : TdDynArrays),
      let d : TdRebuildIn Q := {
        cap := cap, ell := ell, S := S, scrWords := scrWords,
        order := (dynNodePath D.tree x).map nid,
        parList := parL, leftList := leftL, rightList := rightL,
        blList := blL, bagFlat := bagF, edgesFlat := edgesF,
        dyn0 := dyn0, hbOf := annSlotFinGraph D nid,
        qOf := dynSlotRun hD hbin (A ell) hsym nid, ctx := ctx }
      ExtraPre (d.nodeAt dyn (nid w)).toEvalIn) :
    let d : TdRebuildIn Q := {
      cap := cap, ell := ell, S := S, scrWords := scrWords,
      order := (dynNodePath D.tree x).map nid,
      parList := parL, leftList := leftL, rightList := rightL,
      blList := blL, bagFlat := bagF, edgesFlat := edgesF,
      dyn0 := dyn0, hbOf := annSlotFinGraph D nid,
      qOf := dynSlotRun hD hbin (A ell) hsym nid, ctx := ctx }
    TdRebuildPre ws A StateRep CtxOk ExtraPre d := by
  intro d
  wr_set B := ell + 1
  wr_set path := dynNodePath D.tree x
  have hord_nodup : d.order.Nodup := (dynNodePath_nodup D.tree x).map hnid_inj
  have hord_len : d.order.length = path.length := List.length_map _
  have hord_get : ∀ i (hi : i < d.order.length), d.order[i]'hi = nid (path[i]'(by wr_omega)) :=
    fun i hi => by simp [d, path]
  have hord_getD : ∀ i (hi : i < d.order.length), d.order.getD i 0 = nid (path[i]'(by wr_omega)) :=
    fun i hi => by rw [List.getD_eq_getElem _ _ hi]; exact hord_get i hi
  have hcard_le : ∀ v : Fin m, (D.bag v).card ≤ B := fun v => hw v
  refine ⟨hord_nodup, hpar_len, hleft_len, hright_len, hbl_len, hbag_len, hedges_len,
    hh_len, hs_len, hc_len, hst_len, hctx, hscr, by rw [hord_len]; exact hws, ?_⟩
  intro i hi
  wr_set w := path[i]'(by wr_omega)
  have hxi : d.order[i]'hi = nid w := hord_get i hi
  rw [hxi]
  have hw_lt : nid w < cap := hnid_lt w
  have hpar_le : parL.getD (nid w) cap ≤ cap := by
    rw [hpar_eq w]; cases D.tree.parent w with
    | none => exact le_rfl
    | some p => exact le_of_lt (hnid_lt p)
  have hch_w := hch_eq w
  dsimp only at hch_w
  wr_set l := leftL.getD (nid w) cap
  wr_set r := rightL.getD (nid w) cap
  have hch_par : ∀ c : Fin m, c ∈ D.tree.children w → parL.getD (nid c) cap = nid w := fun c hc => by
    rw [hpar_eq c, (D.tree.mem_children_iff).mp hc]
  have hch_not_after : ∀ c : Fin m, c ∈ D.tree.children w →
      ∀ j, i ≤ j → j < d.order.length → d.order.getD j 0 ≠ nid c := by
    intro c hc j hij hjl heq
    rw [hord_getD j hjl] at heq
    have hj_p : j < path.length := by wr_omega
    have hi_p : i < path.length := by wr_omega
    have hcj : path[j]'hj_p = c := hnid_inj heq
    have hpj : D.tree.parent (path[j]'hj_p) = some (path[i]'hi_p) := by
      rw [hcj]; exact (D.tree.mem_children_iff).mp hc
    have := dynNodePath_child_not_after D.tree x hi_p hj_p hpj
    wr_omega
  have hch_off_rep : ∀ c : Fin m, c ∈ D.tree.children w →
      (∀ j < i, d.order.getD j 0 ≠ nid c) →
      StateRep ell ((annSlotFinGraph D nid (nid c)).verts ∩ (annSlotFinGraph D nid (nid w)).verts)
        (dynSlotRun hD hbin (A ell) hsym nid (nid c)) (flatRow dyn0.stateFlat S (nid c)) := by
    intro c hc hnot_bef
    have hc_not_path : c ∉ path := by
      intro hmem
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmem
      have hj_ord : j < d.order.length := by wr_omega
      have hge := hord_getD j hj_ord
      rw [hje] at hge
      by_cases hji : j < i
      · exact hnot_bef j hji hge
      · exact hch_not_after c hc j (by wr_omega) hj_ord hge
    have hc_not_anc : ¬ D.tree.Ancestor c x := fun ha =>
      hc_not_path ((dynNodePath_mem_iff D.tree x c).mpr ha)
    have hadh_c : (annSlotFinGraph D nid (nid c)).verts ∩ (annSlotFinGraph D nid (nid w)).verts =
        D.adhesion c := by
      rw [annSlotFinGraph_nid hnid_inj c, annSlotFinGraph_nid hnid_inj w]
      unfold RootedTD.adhesion; rw [(D.tree.mem_children_iff).mp hc]; rfl
    rw [hadh_c]
    exact hoff_state c hc_not_anc
  have hord1_child : (tdChildOrder cap l r).1 ≥ 1 →
      ∃ y : Fin m, nid y = (tdChildOrder cap l r).2.1 ∧ y ∈ D.tree.children w := by
    intro h1
    unfold tdChildOrder at h1 ⊢
    by_cases hl : l < cap
    · by_cases hr : r < cap
      · simp only [hl, hr, ↓reduceIte]
        obtain ⟨y, _, _, hy, _, hch⟩ := hch_w.2.2.2.1 hl hr
        exact ⟨y, hy, by rw [hch]; simp⟩
      · simp only [hl, hr, ↓reduceIte]
        obtain ⟨y, hy, hch⟩ := hch_w.2.1 hl (by wr_omega)
        exact ⟨y, hy, by rw [hch]; simp⟩
    · by_cases hr : r < cap
      · simp only [hl, hr, ↓reduceIte]
        obtain ⟨z, hz, hch⟩ := hch_w.2.2.1 (by wr_omega) hr
        exact ⟨z, hz, by rw [hch]; simp⟩
      · simp [hl, hr] at h1
  have hord2_child : (tdChildOrder cap l r).1 = 2 →
      ∃ y z : Fin m, y ≠ z ∧ nid y = (tdChildOrder cap l r).2.1 ∧
        nid z = (tdChildOrder cap l r).2.2 ∧ D.tree.children w = {y, z} := by
    intro h2
    unfold tdChildOrder at h2 ⊢
    by_cases hl : l < cap
    · by_cases hr : r < cap
      · simp only [hl, hr, ↓reduceIte]
        exact hch_w.2.2.2.1 hl hr
      · simp [hl, hr] at h2
    · by_cases hr : r < cap <;> simp [hl, hr] at h2
  dsimp only [d]
  refine ⟨hw_lt, hpar_le, annSlotFinGraph_isCanonical D nid (nid w),
    by rw [annSlotFinGraph_nid hnid_inj w]; exact hcard_le w,
    by rw [annSlotFinGraph_nid hnid_inj w]; exact hbl_eq w,
    by rw [annSlotFinGraph_nid hnid_inj w]; exact hbag_eq w,
    by rw [annSlotFinGraph_nid hnid_inj w]; exact hedge_eq w,
    ?_, ?_, ?_, ?_⟩
  · intro hp_lt
    have hpar_w := hpar_eq w
    cases hp : D.tree.parent w with
    | none => rw [hp] at hpar_w; change parL.getD (nid w) cap = cap at hpar_w; wr_omega
    | some p =>
      rw [hp] at hpar_w
      change parL.getD (nid w) cap = nid p at hpar_w
      rw [hpar_w, annSlotFinGraph_nid hnid_inj p]
      exact ⟨fun h => D.tree.parent_ne_self w ((hnid_inj h).symm ▸ hp),
        hbl_eq p, hcard_le p, hbag_eq p⟩
  · intro h1
    obtain ⟨y, hy_eq, hy_ch⟩ := hord1_child h1
    rw [← hy_eq, annSlotFinGraph_nid hnid_inj y]
    refine ⟨hnid_lt y, fun h => D.tree.parent_ne_self y (by rw [(D.tree.mem_children_iff).mp hy_ch, hnid_inj h]),
      hch_par y hy_ch, hbl_eq y, hcard_le y, hbag_eq y,
      hch_not_after y hy_ch, ?_⟩
    intro hnb
    have := hch_off_rep y hy_ch hnb
    rwa [annSlotFinGraph_nid hnid_inj y] at this
  · intro h2
    obtain ⟨y, z, hyz, hy_eq, hz_eq, hch_yz⟩ := hord2_child h2
    have hz_ch : z ∈ D.tree.children w := by rw [hch_yz]; simp
    rw [← hy_eq, ← hz_eq, annSlotFinGraph_nid hnid_inj z]
    refine ⟨hnid_lt z,
      fun h => D.tree.parent_ne_self z (by rw [(D.tree.mem_children_iff).mp hz_ch, hnid_inj h]),
      fun h => hyz (hnid_inj h).symm,
      hch_par z hz_ch, hbl_eq z, hcard_le z, hbag_eq z,
      hch_not_after z hz_ch, ?_⟩
    intro hnb
    have := hch_off_rep z hz_ch hnb
    rwa [annSlotFinGraph_nid hnid_inj z] at this
  · intro dyn hinv
    have hstats_all : ∀ v : Fin m,
        dyn.hList.getD (nid v) 0 = D.tree.height v ∧
        dyn.sList.getD (nid v) 0 = D.tree.size v ∧
        dyn.cList.getD (nid v) 0 = (D.component v).card :=
      dynPathRebuild_stats_eq hD hbin A StateRep hnid_lt hnid_inj hpar_eq hch_eq
        hht_eq hsz_eq hcmp_eq hinv
    have hl_eq : leftL.getD (nid w) cap = l := rfl
    have hr_eq : rightL.getD (nid w) cap = r := rfl
    have heval : tdAutEvalResult A (d.nodeAt dyn (nid w)).toEvalIn = d.qOf (nid w) := by
      have hnd_HB : (d.nodeAt dyn (nid w)).toEvalIn.HB = bagFinGraph (D.bag w) (D.edges w) := by
        simp [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, annSlotFinGraph_nid hnid_inj w]
      have hnd_X : (d.nodeAt dyn (nid w)).toEvalIn.X = D.adhesion w :=
        annSlotFinGraph_adhesion_eq hnid_inj hnid_lt hpar_eq w
      have har_le : (d.nodeAt dyn (nid w)).toEvalIn.arity ≤ 2 := by
        unfold TdRebuildIn.nodeAt TdRecomputeNodeIn.toEvalIn tdChildOrder; dsimp only; split_ifs <;> wr_omega
      rw [show d.qOf (nid w) = (A ell).run hsym (BoundariedTD.ofAnnotatedTD D)
          (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hD, Finset.empty_subset _, rfl⟩ hbin w from dynSlotRun_nid hD hbin (A ell) hsym hnid_inj w]
      refine tdAutEvalResult_eq_run hD hbin A hsym w _ rfl hnd_HB hnd_X ?_ ?_ ?_ har_le
      · intro har0
        by_cases hl : leftL.getD (nid w) cap < cap
        · by_cases hr : rightL.getD (nid w) cap < cap <;>
            (simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte] at har0; wr_omega)
        · by_cases hr : rightL.getD (nid w) cap < cap
          · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte] at har0; wr_omega
          · exact hch_w.1 (by wr_omega) (by wr_omega)
      · intro har1
        by_cases hl : leftL.getD (nid w) cap < cap
        · by_cases hr : rightL.getD (nid w) cap < cap
          · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte] at har1; wr_omega
          · obtain ⟨y, hy, hch1⟩ := hch_w.2.1 hl (by wr_omega)
            dsimp only [l] at hy
            refine ⟨y, hch1, ?_, ?_⟩
            · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte, le_refl]
              rw [← hy, annSlotFinGraph_nid hnid_inj y, annSlotFinGraph_nid hnid_inj w]
              unfold RootedTD.adhesion; rw [(D.tree.mem_children_iff).mp (by rw [hch1]; simp)]; rfl
            · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte]
              rw [← hy]; exact dynSlotRun_nid hD hbin (A ell) hsym hnid_inj y
        · by_cases hr : rightL.getD (nid w) cap < cap
          · obtain ⟨z, hz, hch1⟩ := hch_w.2.2.1 (by wr_omega) hr
            dsimp only [r] at hz
            refine ⟨z, hch1, ?_, ?_⟩
            · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte, le_refl]
              rw [← hz, annSlotFinGraph_nid hnid_inj z, annSlotFinGraph_nid hnid_inj w]
              unfold RootedTD.adhesion; rw [(D.tree.mem_children_iff).mp (by rw [hch1]; simp)]; rfl
            · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte]
              rw [← hz]; exact dynSlotRun_nid hD hbin (A ell) hsym hnid_inj z
          · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte] at har1; wr_omega
      · intro har2
        by_cases hl : leftL.getD (nid w) cap < cap
        · by_cases hr : rightL.getD (nid w) cap < cap
          · obtain ⟨y, z, hyz, hy, hz, hch2⟩ := hch_w.2.2.2.1 hl hr
            dsimp only [l] at hy; dsimp only [r] at hz
            refine ⟨y, z, hyz, hch2, ?_, ?_, ?_, ?_⟩
            · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte,
                show (2 : ℕ) ≥ 1 by wr_omega]
              rw [← hy, annSlotFinGraph_nid hnid_inj y, annSlotFinGraph_nid hnid_inj w]
              unfold RootedTD.adhesion; rw [(D.tree.mem_children_iff).mp (by rw [hch2]; simp)]; rfl
            · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte]
              rw [← hz, annSlotFinGraph_nid hnid_inj z, annSlotFinGraph_nid hnid_inj w]
              unfold RootedTD.adhesion; rw [(D.tree.mem_children_iff).mp (by rw [hch2]; simp)]; rfl
            · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte]
              rw [← hy]; exact dynSlotRun_nid hD hbin (A ell) hsym hnid_inj y
            · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte]
              rw [← hz]; exact dynSlotRun_nid hD hbin (A ell) hsym hnid_inj z
          · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte] at har2; wr_omega
        · by_cases hr : rightL.getD (nid w) cap < cap <;>
            (simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte] at har2; wr_omega)
    have hch_bounds : ∀ c : Fin m, D.tree.height c ≤ m ∧ D.tree.size c ≤ m ∧ (D.component c).card ≤ n :=
      fun c =>
        have hsz_le : D.tree.size c ≤ m := by
          have := Finset.card_le_univ (D.tree.subtree c)
          simpa [RootedTree.size] using this
        have hcmp_le : (D.component c).card ≤ n := by
          have := Finset.card_le_card (D.toRootedTD.component_subset_of_isRootedTD hD.1 c)
          simpa using this
        ⟨le_trans (D.tree.height_le_size c) hsz_le, hsz_le, hcmp_le⟩
    have hl_b : (if l < cap then dyn.hList.getD l 0 else 0) ≤ m ∧
        (if l < cap then dyn.sList.getD l 0 else 0) ≤ m ∧
        (if l < cap then dyn.cList.getD l 0 else 0) ≤ n := by
      by_cases hl : l < cap
      · simp only [hl, ↓reduceIte]
        have ⟨y, hy⟩ : ∃ y : Fin m, nid y = l := by
          by_cases hr : r < cap
          · obtain ⟨y, _, _, hy, _, _⟩ := hch_w.2.2.2.1 hl hr; exact ⟨y, hy⟩
          · obtain ⟨y, hy, _⟩ := hch_w.2.1 hl (by wr_omega); exact ⟨y, hy⟩
        rw [← hy, (hstats_all y).1, (hstats_all y).2.1, (hstats_all y).2.2]
        exact hch_bounds y
      · simp [hl]
    have hr_b : (if r < cap then dyn.hList.getD r 0 else 0) ≤ m ∧
        (if r < cap then dyn.sList.getD r 0 else 0) ≤ m ∧
        (if r < cap then dyn.cList.getD r 0 else 0) ≤ n := by
      by_cases hr : r < cap
      · simp only [hr, ↓reduceIte]
        have ⟨z, hz⟩ : ∃ z : Fin m, nid z = r := by
          by_cases hl : l < cap
          · obtain ⟨_, z, _, _, hz, _⟩ := hch_w.2.2.2.1 hl hr; exact ⟨z, hz⟩
          · obtain ⟨z, hz, _⟩ := hch_w.2.2.1 (by wr_omega) hr; exact ⟨z, hz⟩
        rw [← hz, (hstats_all z).1, (hstats_all z).2.1, (hstats_all z).2.2]
        exact hch_bounds z
      · simp [hr]
    have hsz_sum : (if l < cap then dyn.sList.getD l 0 else 0) +
        (if r < cap then dyn.sList.getD r 0 else 0) < m := by
      have hszw : D.tree.size w ≤ m := (hch_bounds w).2.1
      by_cases hl : l < cap
      · by_cases hr : r < cap
        · obtain ⟨y, z, hyz, hy, hz, hch2⟩ := hch_w.2.2.2.1 hl hr
          have h1 := D.tree.size_eq_one_add_sum_children w
          rw [hch2, Finset.sum_pair hyz] at h1
          have hy_s := (hstats_all y).2.1
          have hz_s := (hstats_all z).2.1
          simp only [hl, hr, ↓reduceIte]
          rw [← hy, ← hz]
          wr_omega
        · obtain ⟨y, hy, hch1⟩ := hch_w.2.1 hl (by wr_omega)
          have h1 := D.tree.size_eq_one_add_sum_children w
          rw [hch1, Finset.sum_singleton] at h1
          have hy_s := (hstats_all y).2.1
          simp only [hl, hr, ↓reduceIte]
          rw [← hy]
          wr_omega
      · by_cases hr : r < cap
        · obtain ⟨z, hz, hch1⟩ := hch_w.2.2.1 (by wr_omega) hr
          have h1 := D.tree.size_eq_one_add_sum_children w
          rw [hch1, Finset.sum_singleton] at h1
          have hz_s := (hstats_all z).2.1
          simp only [hl, hr, ↓reduceIte]
          rw [← hz]
          wr_omega
        · simp only [hl, hr, ↓reduceIte]; have := D.tree.size_pos w; wr_omega
    refine ⟨heval, hExtra w dyn, ?_, ?_, ?_⟩
    · rw [hl_eq, hr_eq]; wr_omega
    · rw [hl_eq, hr_eq]; wr_omega
    · rw [hl_eq, hr_eq]; wr_omega

/-- Postcondition upgrade for `tdRebuildBottomUp` along `(dynNodePath D.tree x).map nid`:
every live node `v : Fin m` keeps exact `height`, `size`, `cmpsize`, and gains exact `StateRep`
for `A ell`. -/
theorem dynPathRebuild_post {m cap ell S n : ℕ} {Q : Type*}
    {G : SimpleGraph ℕ} {D : AnnotatedTD (Fin m)}
    (hD : D.IsAnnotatedTD G (Finset.range n)) (hbin : D.tree.IsBinary)
    (A : ∀ ell' : ℕ, DetTDAutomaton ell' Q) (hsym : (A ell).IsSymmetric)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    {parL leftL rightL : List ℕ} {dyn0 dyn : TdDynArrays}
    {nid : Fin m → ℕ} (x : Fin m)
    (hnid_lt : ∀ v : Fin m, nid v < cap) (hnid_inj : Function.Injective nid)
    (hpar_eq : ∀ v : Fin m, parL.getD (nid v) cap =
      match D.tree.parent v with | none => cap | some p => nid p)
    (hch_eq : ∀ v : Fin m,
      let l := leftL.getD (nid v) cap
      let r := rightL.getD (nid v) cap
      (l = cap → r = cap → D.tree.children v = ∅) ∧
      (l < cap → r = cap → ∃ y : Fin m, nid y = l ∧ D.tree.children v = {y}) ∧
      (l = cap → r < cap → ∃ z : Fin m, nid z = r ∧ D.tree.children v = {z}) ∧
      (l < cap → r < cap → ∃ y z : Fin m, y ≠ z ∧ nid y = l ∧ nid z = r ∧
        D.tree.children v = {y, z}) ∧
      l ≤ cap ∧ r ≤ cap)
    (hht_eq : ∀ v : Fin m, dyn0.hList.getD (nid v) 0 = D.tree.height v)
    (hsz_eq : ∀ v : Fin m, dyn0.sList.getD (nid v) 0 = D.tree.size v)
    (hcmp_eq : ∀ v : Fin m, dyn0.cList.getD (nid v) 0 = (D.component v).card)
    (hoff_state : ∀ v : Fin m, ¬ D.tree.Ancestor v x →
      StateRep ell (D.adhesion v) (dynSlotRun hD hbin (A ell) hsym nid (nid v))
        (flatRow dyn0.stateFlat S (nid v)))
    (hinv : TdRebuildInv A StateRep cap ell S parL leftL rightL
      (annSlotFinGraph D nid) (dynSlotRun hD hbin (A ell) hsym nid) dyn0
      ((dynNodePath D.tree x).map nid) ((dynNodePath D.tree x).map nid).length dyn) :
    dyn.hList.length = cap ∧ dyn.sList.length = cap ∧ dyn.cList.length = cap ∧
    dyn.stateFlat.length = cap * S ∧
    (∀ v : Fin m,
      dyn.hList.getD (nid v) 0 = D.tree.height v ∧
      dyn.sList.getD (nid v) 0 = D.tree.size v ∧
      dyn.cList.getD (nid v) 0 = (D.component v).card ∧
      StateRep ell (D.adhesion v)
        ((A ell).run hsym (BoundariedTD.ofAnnotatedTD D)
          (BG := ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hD, Finset.empty_subset _, rfl⟩ hbin v)
        (flatRow dyn.stateFlat S (nid v))) := by
  wr_set ord := (dynNodePath D.tree x).map nid
  refine ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, ?_⟩
  intro v
  have hst := dynPathRebuild_stats_eq hD hbin A StateRep hnid_lt hnid_inj hpar_eq hch_eq
    hht_eq hsz_eq hcmp_eq hinv v
  refine ⟨hst.1, hst.2.1, hst.2.2, ?_⟩
  rw [← dynSlotRun_nid hD hbin (A ell) hsym hnid_inj v]
  by_cases hanc : D.tree.Ancestor v x
  · have hv_mem : v ∈ dynNodePath D.tree x := (dynNodePath_mem_iff D.tree x v).mpr hanc
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv_mem
    have hj_ord : j < ord.length := by simpa [ord] using hj
    have hord_j : ord.getD j 0 = nid v := by
      rw [List.getD_eq_getElem _ _ hj_ord]; simp [ord, hjv]
    have hstep := hinv.2.2.2.2.2.2 j hj_ord
    dsimp only at hstep
    rw [hord_j, annSlotFinGraph_adhesion_eq hnid_inj hnid_lt hpar_eq v] at hstep
    exact hstep.2.2.2
  · have hnot_ord : ∀ j < ord.length, ord.getD j 0 ≠ nid v := fun j hj heq => by
      rw [List.getD_eq_getElem _ _ hj] at heq
      simp only [ord, List.getElem_map] at heq
      have hve := hnid_inj heq
      have hmem : v ∈ dynNodePath D.tree x := hve ▸ List.getElem_mem (by simpa [ord] using hj)
      exact hanc ((dynNodePath_mem_iff D.tree x v).mp hmem)
    have hpres := hinv.2.2.2.2.2.1 (nid v) (hnid_lt v) hnot_ord
    exact hpres.2.2.2.symm ▸ hoff_state v hanc

/-- Generic `clAutExtraPre` discharge for any node `w` inside `dynPathRebuild_pre` when
`2 * c * (cap + 1) < 2 ^ ws` and `Scl + clScr + 64 < 2 ^ ws`. -/
lemma dynPathRebuild_clExtraPre {m ws cap ell n c : ℕ}
    {G : SimpleGraph ℕ} {D : AnnotatedTD (Fin m)}
    (hD : D.IsAnnotatedTD G (Finset.range n)) (hbin : D.tree.IsBinary)
    {parL leftL rightL blL bagF edgesF ctx : List ℕ} {dyn0 : TdDynArrays}
    {nid : Fin m → ℕ} (x : Fin m)
    (hm_le : m ≤ cap) (hnid_lt : ∀ v : Fin m, nid v < cap) (hnid_inj : Function.Injective nid)
    (hpar_eq : ∀ v : Fin m, parL.getD (nid v) cap =
      match D.tree.parent v with | none => cap | some p => nid p)
    (hch_eq : ∀ v : Fin m,
      let l := leftL.getD (nid v) cap
      let r := rightL.getD (nid v) cap
      (l = cap → r = cap → D.tree.children v = ∅) ∧
      (l < cap → r = cap → ∃ y : Fin m, nid y = l ∧ D.tree.children v = {y}) ∧
      (l = cap → r < cap → ∃ z : Fin m, nid z = r ∧ D.tree.children v = {z}) ∧
      (l < cap → r < cap → ∃ y z : Fin m, y ≠ z ∧ nid y = l ∧ nid z = r ∧
        D.tree.children v = {y, z}) ∧
      l ≤ cap ∧ r ≤ cap)
    (hws_c : 2 * c * (cap + 1) < 2 ^ ws)
    (hws_scr : clStateRowWords c ell + clAutWrapScrWords c ell + 64 < 2 ^ ws)
    (w : Fin m) (dyn : TdDynArrays) :
    let d : TdRebuildIn ClosureState := {
      cap := cap, ell := ell, S := clStateRowWords c ell, scrWords := clAutWrapScrWords c ell,
      order := (dynNodePath D.tree x).map nid,
      parList := parL, leftList := leftL, rightList := rightL,
      blList := blL, bagFlat := bagF, edgesFlat := edgesF,
      dyn0 := dyn0, hbOf := annSlotFinGraph D nid,
      qOf := dynSlotRun hD hbin (closureAutomaton c ell) (closureAutomaton_isSymmetric c ell) nid,
      ctx := ctx }
    clAutExtraPre c ws (d.nodeAt dyn (nid w)).toEvalIn := by
  intro d
  have hch_w := hch_eq w; dsimp only at hch_w
  wr_set l := leftL.getD (nid w) cap
  wr_set r := rightL.getD (nid w) cap
  have hht_le : D.tree.height w ≤ cap := by
    have h1 := D.tree.height_le_size w
    have h2 : D.tree.size w ≤ m := by
      have := Finset.card_le_univ (D.tree.subtree w); simpa [RootedTree.size] using this
    wr_omega
  have hws_w : 2 * c * (D.tree.height w + 1) < 2 ^ ws := by
    have := Nat.mul_le_mul_left (2 * c) (Nat.add_le_add_right hht_le 1); wr_omega
  refine clAutExtraPre_of_annotatedTD hD hbin w _ rfl rfl rfl
    (by simp [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, annSlotFinGraph_nid hnid_inj w])
    (annSlotFinGraph_adhesion_eq hnid_inj hnid_lt hpar_eq w)
    hws_w hws_scr ?_ ?_ ?_ ?_
  · intro har0
    by_cases hl : leftL.getD (nid w) cap < cap
    · by_cases hr : rightL.getD (nid w) cap < cap <;>
        (simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte] at har0; wr_omega)
    · by_cases hr : rightL.getD (nid w) cap < cap
      · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte] at har0; wr_omega
      · exact hch_w.1 (by wr_omega) (by wr_omega)
  · intro har1
    by_cases hl : leftL.getD (nid w) cap < cap
    · by_cases hr : rightL.getD (nid w) cap < cap
      · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte] at har1; wr_omega
      · obtain ⟨y, hy, hch1⟩ := hch_w.2.1 hl (by wr_omega)
        dsimp only [l] at hy
        refine ⟨y, by rw [hch1]; simp, ?_, ?_⟩
        · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte, le_refl]
          rw [← hy, annSlotFinGraph_nid hnid_inj y, annSlotFinGraph_nid hnid_inj w]
          unfold RootedTD.adhesion; rw [(D.tree.mem_children_iff).mp (by rw [hch1]; simp)]; rfl
        · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte]
          rw [← hy]; exact dynSlotRun_nid hD hbin _ _ hnid_inj y
    · by_cases hr : rightL.getD (nid w) cap < cap
      · obtain ⟨z, hz, hch1⟩ := hch_w.2.2.1 (by wr_omega) hr
        dsimp only [r] at hz
        refine ⟨z, by rw [hch1]; simp, ?_, ?_⟩
        · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte, le_refl]
          rw [← hz, annSlotFinGraph_nid hnid_inj z, annSlotFinGraph_nid hnid_inj w]
          unfold RootedTD.adhesion; rw [(D.tree.mem_children_iff).mp (by rw [hch1]; simp)]; rfl
        · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte]
          rw [← hz]; exact dynSlotRun_nid hD hbin _ _ hnid_inj z
      · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte] at har1; wr_omega
  · intro har2
    by_cases hl : leftL.getD (nid w) cap < cap
    · by_cases hr : rightL.getD (nid w) cap < cap
      · obtain ⟨y, z, hyz, hy, hz, hch2⟩ := hch_w.2.2.2.1 hl hr
        dsimp only [l] at hy; dsimp only [r] at hz
        refine ⟨y, z, hyz, by rw [hch2]; simp, by rw [hch2]; simp, ?_, ?_, ?_, ?_⟩
        · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte,
            show (2 : ℕ) ≥ 1 by wr_omega]
          rw [← hy, annSlotFinGraph_nid hnid_inj y, annSlotFinGraph_nid hnid_inj w]
          unfold RootedTD.adhesion; rw [(D.tree.mem_children_iff).mp (by rw [hch2]; simp)]; rfl
        · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte]
          rw [← hz, annSlotFinGraph_nid hnid_inj z, annSlotFinGraph_nid hnid_inj w]
          unfold RootedTD.adhesion; rw [(D.tree.mem_children_iff).mp (by rw [hch2]; simp)]; rfl
        · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte]
          rw [← hy]; exact dynSlotRun_nid hD hbin _ _ hnid_inj y
        · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte]
          rw [← hz]; exact dynSlotRun_nid hD hbin _ _ hnid_inj z
      · simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte] at har2; wr_omega
    · by_cases hr : rightL.getD (nid w) cap < cap <;>
        (simp only [TdRebuildIn.nodeAt, TdRecomputeNodeIn.toEvalIn, d, tdChildOrder, hl, hr, ↓reduceIte] at har2; wr_omega)
  · unfold TdRebuildIn.nodeAt TdRecomputeNodeIn.toEvalIn tdChildOrder; dsimp only; split_ifs <;> wr_omega

/-- Generic `witExtraPre` discharge for any node `w` inside `dynPathRebuild_pre`. -/
lemma dynPathRebuild_witExtraPre {m ws cap ell n numColors : ℕ}
    {G : SimpleGraph ℕ} {D : AnnotatedTD (Fin m)}
    (hD : D.IsAnnotatedTD G (Finset.range n)) (hbin : D.tree.IsBinary)
    {vcol : ℕ → Fin (2 ^ numColors)}
    (A : Mso.DTA (Fin (treeAlphabetSize ell (2 ^ numColors) 1) × (Fin 1 → Bool)))
    {parL leftL rightL blL bagF edgesF ctx : List ℕ} {dyn0 : TdDynArrays}
    {nid : Fin m → ℕ} (x : Fin m) (hnid_inj : Function.Injective nid)
    (hws : n + localColCount ell * (1 + A.numStates) +
      treeAlphabetSize ell (2 ^ numColors) 1 * 2 * A.numStates * A.numStates +
      witEvalScrWords ell + 64 < 2 ^ ws)
    (w : Fin m) (dyn : TdDynArrays) :
    let d : TdRebuildIn (WitnessStateOf ell A.numStates) := {
      cap := cap, ell := ell, S := localColCount ell * (1 + A.numStates),
      scrWords := witEvalScrWords ell,
      order := (dynNodePath D.tree x).map nid,
      parList := parL, leftList := leftL, rightList := rightL,
      blList := blL, bagFlat := bagF, edgesFlat := edgesF,
      dyn0 := dyn0, hbOf := annSlotFinGraph D nid,
      qOf := dynSlotRun hD hbin (hornerWitnessAutomatonOf ell numColors vcol A)
        (hornerWitnessAutomatonOf_isSymmetric ell numColors vcol A) nid,
      ctx := ctx }
    witExtraPre ell n numColors A ws (d.nodeAt dyn (nid w)).toEvalIn := by
  intro d
  refine ⟨rfl, rfl, fun v hv => ?_, hws⟩
  change v ∈ (annSlotFinGraph D nid (nid w)).verts at hv
  rw [annSlotFinGraph_nid hnid_inj w] at hv
  exact Finset.mem_range.mp (hD.1.1 w hv)

/-- `DynTDCoreValid` assembly after `dynDelEdge` (edge cleared at `x = topEdgeNode u v`, then
closure and witness automata rebuilt along `dynNodePath D.tree x`). -/
theorem dynDelEdge_coreValid {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n)
    {hL' sL' cL' clF' witF' : List ℕ}
    (hhl : hL'.length = h.cap) (hsl : sL'.length = h.cap) (hcl : cL'.length = h.cap)
    (hcll : clF'.length = h.cap * dynScl k)
    (hwitl : witF'.length = h.cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates)
    (hstats : ∀ w : Fin m,
      hL'.getD (nid w) 0 = D.tree.height w ∧
      sL'.getD (nid w) 0 = D.tree.size w ∧
      cL'.getD (nid w) 0 = (D.component w).card)
    (hcl_st : ∀ w : Fin m,
      let x := D.toRootedTD.topEdgeNode hv.isAnn.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv_lt)
      let D' := dynDelEdgeTD D x u v
      let hD' := dynDelEdgeTD_isAnnotatedTD hv.isAnn hu hv_lt
      clStateRowRep (leanSmallClosureC k) (dynEllAut k) (D'.adhesion w)
        ((closureAutomaton (leanSmallClosureC k) (dynEllAut k)).run
          (closureAutomaton_isSymmetric _ _) (BoundariedTD.ofAnnotatedTD D')
          (BG := ⟨(s.delEdge u v).adj, Finset.range s.n, ∅, Finset.empty_subset _,
            fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hD', Finset.empty_subset _, rfl⟩ hv.isBin w)
        (flatRow clF' (dynScl k) (nid w)))
    (hwit_st : ∀ w : Fin m,
      let x := D.toRootedTD.topEdgeNode hv.isAnn.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv_lt)
      let D' := dynDelEdgeTD D x u v
      let hD' := dynDelEdgeTD_isAnnotatedTD hv.isAnn hu hv_lt
      witStateRep (dynEllAut k) s.n (witnessDTA (dynEllAut k) numColors φ).numStates (D'.adhesion w)
        ((hornerWitnessAutomaton (dynEllAut k) numColors (s.delEdge u v).colorMask φ).run
          (hornerWitnessAutomaton_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD D')
          (BG := ⟨(s.delEdge u v).adj, Finset.range s.n, ∅, Finset.empty_subset _,
            fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hD', Finset.empty_subset _, rfl⟩ hv.isBin w)
        (flatRow witF' (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) (nid w))) :
    let x := D.toRootedTD.topEdgeNode hv.isAnn.1 (Finset.mem_range.mpr hu) (Finset.mem_range.mpr hv_lt)
    let D' := dynDelEdgeTD D x u v
    let edges' := flatSetRow a.edges (h.B * h.B) (nid x)
      (encodeClAdj h.B ⟨D.bag x, (D.edges x).erase s(u, v)⟩)
    let a' : DynTDArrays :=
      { a with edges := edges', height := hL', size := sL', cmp := cL',
               clState := clF', witState := witF' }
    DynTDCoreValid M k φ h a' (s.delEdge u v) D' nid := by
  intro x D' edges' a'
  have hB : h.B = dynBagCap k := hv.params.2.2.2.2.1
  have hedges_len_old : a.edges.length = h.cap * (dynBagCap k * dynBagCap k) :=
    hv.clRep.wellSized.2.2.2.2.2.2.1
  have hedges_len : edges'.length = h.cap * (dynBagCap k * dynBagCap k) := by
    dsimp only [edges']; rw [hB]
    exact flatSetRow_length hedges_len_old (encodeClAdj_length _ _) (hv.clRep.nid_lt x)
  have hedge_row : ∀ w : Fin m,
      flatRow edges' ((dynEllAut k + 1) * (dynEllAut k + 1)) (nid w) =
        encodeClAdj (dynEllAut k + 1) (bagFinGraph (D'.bag w) (D'.edges w)) := fun w => by
    have hD' := dynDelEdgeTD_isAnnotatedTD hv.isAnn hu hv_lt
    change flatRow edges' (dynBagCap k * dynBagCap k) (nid w) = _
    by_cases hwx : w = x
    · rw [hwx]
      dsimp only [edges']; rw [hB]
      rw [flatRow_flatSetRow_self hedges_len_old (encodeClAdj_length _ _) (hv.clRep.nid_lt x)]
      rw [bagFinGraph_eq_mk_of_isAnnotatedTD hD' x]
      simp [dynDelEdgeTD, x, dynBagCap]
    · dsimp only [edges']; rw [hB]
      rw [flatRow_flatSetRow_ne hedges_len_old (encodeClAdj_length _ _) (hv.clRep.nid_lt x)
        (hv.clRep.nid_lt w) (fun heq => hwx (hv.clRep.nid_inj heq))]
      have hrow : flatRow a.edges (dynBagCap k * dynBagCap k) (nid w) =
          encodeClAdj (dynEllAut k + 1) (bagFinGraph (D.bag w) (D.edges w)) := hv.clRep.edgeMat_eq w
      simpa [D', dynDelEdgeTD, hwx] using hrow
  have hcl_ws : (a'.toClFlatTD k (s.delEdge u v).n h).WellSized :=
    ⟨hv.clRep.wellSized.1, hv.clRep.wellSized.2.1, hv.clRep.wellSized.2.2.1,
     hv.clRep.wellSized.2.2.2.1, hv.clRep.wellSized.2.2.2.2.1, hv.clRep.wellSized.2.2.2.2.2.1,
     hedges_len, hhl, hsl, hcl, hv.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.1, hcll⟩
  have hwit_ws : (a'.toWitFlatTD k (witnessDTA (dynEllAut k) numColors φ).numStates
      (s.delEdge u v).n h).WellSized :=
    ⟨hv.witRep.wellSized.1, hv.witRep.wellSized.2.1, hv.witRep.wellSized.2.2.1,
     hv.witRep.wellSized.2.2.2.1, hv.witRep.wellSized.2.2.2.2.1, hv.witRep.wellSized.2.2.2.2.2.1,
     hedges_len, hhl, hsl, hcl, hv.witRep.wellSized.2.2.2.2.2.2.2.2.2.2.1, hwitl⟩
  refine ⟨hv.one_le_M, hv.params, hv.mLive_eq, hv.free_sum,
    dynDelEdgeTD_isAnnotatedTD hv.isAnn hu hv_lt, hv.isBin, hv.width_le,
    ⟨hcl_ws, hv.clRep.nid_lt, hv.clRep.nid_inj, hv.clRep.root_eq, hv.clRep.parent_eq,
     hv.clRep.children_eq, hv.clRep.bagLen_eq, hv.clRep.bag_eq, hedge_row,
     fun w => (hstats w).1, fun w => (hstats w).2.1, fun w => (hstats w).2.2,
     hv.clRep.top_eq, hcl_st⟩,
    ⟨hwit_ws, hv.witRep.nid_lt, hv.witRep.nid_inj, hv.witRep.root_eq, hv.witRep.parent_eq,
     hv.witRep.children_eq, hv.witRep.bagLen_eq, hv.witRep.bag_eq, hedge_row,
     fun w => (hstats w).1, fun w => (hstats w).2.1, fun w => (hstats w).2.2,
     hv.witRep.top_eq, hwit_st⟩,
    hv.dep_len, hv.free_len, hv.free_nodup, hv.free_lt, hv.free_partition, hv.retired_zero⟩

/-- `DynTDCoreValid` assembly after `dynFlipColor` (colour bit flipped, witness automaton rebuilt
along `dynNodePath D.tree (topNode u)`). -/
theorem dynFlipColor_coreValid {numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u : ℕ} (hu : u < s.n) (col : Fin numColors)
    {hL' sL' cL' witF' : List ℕ}
    (hhl : hL'.length = h.cap) (hsl : sL'.length = h.cap) (hcl : cL'.length = h.cap)
    (hwitl : witF'.length = h.cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates)
    (hstats : ∀ w : Fin m,
      hL'.getD (nid w) 0 = D.tree.height w ∧
      sL'.getD (nid w) 0 = D.tree.size w ∧
      cL'.getD (nid w) 0 = (D.component w).card)
    (hwit_st : ∀ w : Fin m,
      witStateRep (dynEllAut k) s.n (witnessDTA (dynEllAut k) numColors φ).numStates (D.adhesion w)
        ((hornerWitnessAutomaton (dynEllAut k) numColors (s.flipColor hu col).colorMask φ).run
          (hornerWitnessAutomaton_isSymmetric _ _ _ _) (BoundariedTD.ofAnnotatedTD D)
          (BG := ⟨(s.flipColor hu col).adj, Finset.range s.n, ∅, Finset.empty_subset _,
            fun _ h => absurd h (Finset.notMem_empty _)⟩)
          ⟨hv.isAnn, Finset.empty_subset _, rfl⟩ hv.isBin w)
        (flatRow witF' (dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates) (nid w))) :
    let a' : DynTDArrays :=
      { a with height := hL', size := sL', cmp := cL', witState := witF' }
    DynTDCoreValid M k φ h a' (s.flipColor hu col) D nid := by
  intro a'
  have hcl_ws : (a'.toClFlatTD k (s.flipColor hu col).n h).WellSized :=
    ⟨hv.clRep.wellSized.1, hv.clRep.wellSized.2.1, hv.clRep.wellSized.2.2.1,
     hv.clRep.wellSized.2.2.2.1, hv.clRep.wellSized.2.2.2.2.1, hv.clRep.wellSized.2.2.2.2.2.1,
     hv.clRep.wellSized.2.2.2.2.2.2.1, hhl, hsl, hcl,
     hv.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.1, hv.clRep.wellSized.2.2.2.2.2.2.2.2.2.2.2⟩
  have hwit_ws : (a'.toWitFlatTD k (witnessDTA (dynEllAut k) numColors φ).numStates
      (s.flipColor hu col).n h).WellSized :=
    ⟨hv.witRep.wellSized.1, hv.witRep.wellSized.2.1, hv.witRep.wellSized.2.2.1,
     hv.witRep.wellSized.2.2.2.1, hv.witRep.wellSized.2.2.2.2.1, hv.witRep.wellSized.2.2.2.2.2.1,
     hv.witRep.wellSized.2.2.2.2.2.2.1, hhl, hsl, hcl,
     hv.witRep.wellSized.2.2.2.2.2.2.2.2.2.2.1, hwitl⟩
  refine ⟨hv.one_le_M, hv.params, hv.mLive_eq, hv.free_sum,
    hv.isAnn, hv.isBin, hv.width_le,
    ⟨hcl_ws, hv.clRep.nid_lt, hv.clRep.nid_inj, hv.clRep.root_eq, hv.clRep.parent_eq,
     hv.clRep.children_eq, hv.clRep.bagLen_eq, hv.clRep.bag_eq, hv.clRep.edgeMat_eq,
     fun w => (hstats w).1, fun w => (hstats w).2.1, fun w => (hstats w).2.2,
     hv.clRep.top_eq, hv.clRep.state_eq⟩,
    ⟨hwit_ws, hv.witRep.nid_lt, hv.witRep.nid_inj, hv.witRep.root_eq, hv.witRep.parent_eq,
     hv.witRep.children_eq, hv.witRep.bagLen_eq, hv.witRep.bag_eq, hv.witRep.edgeMat_eq,
     fun w => (hstats w).1, fun w => (hstats w).2.1, fun w => (hstats w).2.2,
     hv.witRep.top_eq, hwit_st⟩,
    hv.dep_len, hv.free_len, hv.free_nodup, hv.free_lt, hv.free_partition, hv.retired_zero⟩

end PathRebuildBridge

end MinorDecomp.Dyn

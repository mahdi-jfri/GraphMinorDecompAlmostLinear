module

public import MinorDecomp.Folio.RootedMinorRecValMath
public import MinorDecomp.Folio.RootedMinorCompModelAlgo
public import MinorDecomp.Folio.RootedMinorCliqueAlgo
public import MinorDecomp.Folio.LiftAlgo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure Math and `AlmostLinear` Budget for Model-Mode Recursion of Lemma 14.1
(`RootedMinorRecFullMath`)

Supplies the pure mathematical bridges, linear bounds, and `AlmostLinear` recursive budget for
model mode (`rootedFolioSpec w T_full`) of **Lemma 14.1 (`RootedMinor`)** (Section 14):
1. Base case `a = 0` (`isWellLinkedClique_base0`) and inductive step `a ≥ 1`
   (`groupedClique_isWellLinked_compact_full`, `folioTable_lift_of_compact_full`).
2. Computable linear bounds on `folioTableEncBound`, `rmModLoopTblRem`, `cliqueToTableSpace`,
   `cliqueToTableCost`, `liftEntriesOutNeed`, `liftOneWitnessWorkSize`, `liftFolioTableCost`,
   and `rmModRealSpaceBase` / `rmModRealCostBase`.
3. `rmFullLocalLinConst`, `rmFullBaseWitness`, and the `AlmostLinear` budget `rmFullRecBudget`
   with base-case (`a = 0`), monotonicity-in-arity, and recursive-step (`a ≥ 1`) inequalities.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: Pure math bridges for model mode (`a = 0` and `a ≥ 1`) -/

/-- Base case `a = 0` (`X = []`): with `groupSize = 1` and `g = h = max 2 d`, every `K_h`-model
in `G` groups to a well-linked `K_g`-model for `X = ∅`. -/
theorem isWellLinkedClique_base0 {G : Graph} {d : ℕ} {M : MinorModel}
    (hM : M.IsModel (completeGraph (max 2 d)) G) :
    IsWellLinkedClique G ([] : List ℕ).toFinset (max 2 d)
      (groupCliqueModel (max 2 d) 1 (max 2 d) M) := by
  have hMod : (groupCliqueModel (max 2 d) 1 (max 2 d) M).IsModel (completeGraph (max 2 d)) G :=
    groupCliqueModel_isModel (by wr_omega) (by wr_omega) hM
  simpa only [List.toFinset_nil] using isWellLinkedClique_empty hMod

private lemma embR_helpers_full {G : Graph} {M : List ℕ} {R : Finset ℕ}
    (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ)) :
    let C_R := Wram.inducedGraph G M
    let uList := Wram.inducedOrigV G M
    let embR := fun v => (embRListStep uList G.n C_R.n).getD v 0
    (∀ v ∈ R, embR v < C_R.n) ∧
    (∀ v ∈ R, uList.getD (embR v) 0 = v) ∧
    (∀ i < C_R.n, uList.getD i 0 ∈ R) ∧
    (∀ i < C_R.n, embR (uList.getD i 0) = i) := by
  intro C_R uList embR
  have hmemR : ∀ v, v ∈ uList ↔ v ∈ R := fun v => by
    rw [show uList = Wram.inducedOrigV G M from rfl, Wram.inducedOrigV, Wram.mem_subOrigV_iff]
    have h := Set.ext_iff.mp hM_set v
    simp only [Wram.markSet, Set.mem_ofPred_eq, Finset.mem_coe, hM_len, Wram.markPred,
      decide_eq_true_eq] at h ⊢
    exact h
  have hu_lt : ∀ v ∈ uList, v < G.n := fun v hv => (Wram.mem_subOrigV_iff.mp hv).1
  have hu_nd : uList.Nodup := Wram.subOrigV_nodup G.n _
  have hu_len : uList.length = C_R.n := rfl
  have hget : ∀ i < C_R.n, embR (uList.getD i 0) = i := fun i hi =>
    embRListStep_getD_of_nodup hu_nd
      (fun j hj => hu_lt _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))
      (r := C_R.n) le_rfl (hu_len.symm ▸ hi)
  have hemb_lt : ∀ v ∈ R, embR v < C_R.n := fun v hv => by
    obtain ⟨i, hi, hv_eq⟩ := List.getElem_of_mem ((hmemR v).mpr hv)
    have hi' : i < C_R.n := hu_len ▸ hi
    have hgetD : uList.getD i 0 = v := by rwa [List.getD_eq_getElem _ _ hi]
    rw [← hgetD, hget i hi']; exact hi'
  have hu_emb : ∀ v ∈ R, uList.getD (embR v) 0 = v := fun v hv => by
    obtain ⟨i, hi, hv_eq⟩ := List.getElem_of_mem ((hmemR v).mpr hv)
    have hi' : i < C_R.n := hu_len ▸ hi
    have hgetD : uList.getD i 0 = v := by rwa [List.getD_eq_getElem _ _ hi]
    rw [← hgetD, hget i hi', hgetD]
  have horig_mem : ∀ i < C_R.n, uList.getD i 0 ∈ R := fun i hi => by
    have hi' : i < uList.length := hu_len.symm ▸ hi
    rw [List.getD_eq_getElem _ _ hi']
    exact (hmemR _).mp (List.getElem_mem hi')
  exact ⟨hemb_lt, hu_emb, horig_mem, hget⟩

private lemma isLinkedBag_of_iso_full {G G_asm : Graph} {R X R_asm X_asm : Finset ℕ} {k : ℕ}
    {φ : ℕ → ℕ}
    (hφ_lt : ∀ v < G.n, φ v < G_asm.n)
    (hφ_inj : Set.InjOn φ (Finset.range G.n : Set ℕ))
    (hφ_surj : ∀ w < G_asm.n, ∃ v < G.n, φ v = w)
    (hφ_adj : ∀ u < G.n, ∀ v < G.n, G.adj.Adj u v ↔ G_asm.adj.Adj (φ u) (φ v))
    (hR_img : R_asm = R.image φ) (hX_img : X_asm = X.image φ)
    (hG_valid : G.IsValid)
    (hlinked : IsLinkedBag G X R k) :
    IsLinkedBag G_asm X_asm R_asm k := by
  have hR_sub : R ⊆ Finset.range G.n := hlinked.2.1
  have hmem_R_iff : ∀ v < G.n, φ v ∈ R_asm ↔ v ∈ R := fun v hv => by
    rw [hR_img, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, hEq⟩
      have := hφ_inj (hR_sub hu) (Finset.mem_range.mpr hv) hEq
      rwa [← this]
    · exact fun hvR => ⟨v, hvR, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hX_img, hR_img]; exact Finset.image_subset_image hlinked.1
  · intro w hw
    rw [hR_img] at hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_range.mpr (hφ_lt v (Finset.mem_range.mp (hR_sub hv)))
  · intro w hw_lt hw_notR
    obtain ⟨v₀, hv₀_lt, rfl⟩ := hφ_surj w hw_lt
    have hv₀_notR : v₀ ∉ R := fun h => hw_notR ((hmem_R_iff v₀ hv₀_lt).mpr h)
    have hsub : omittedCompNbrs G_asm R_asm (φ v₀) ⊆ (omittedCompNbrs G R v₀).image φ := by
      intro x hx
      rw [mem_omittedCompNbrs_iff ⟨hw_lt, hw_notR⟩] at hx
      obtain ⟨hxR, w', hw', ⟨wk⟩, hadj⟩ := hx
      rw [hR_img] at hxR
      obtain ⟨u, huR, rfl⟩ := Finset.mem_image.mp hxR
      have hu_lt : u < G.n := Finset.mem_range.mp (hR_sub huR)
      have hpull : ∀ {a b : {z : ℕ // z < G_asm.n ∧ z ∉ R_asm}}
          (p : (G_asm.adj.induce {z : ℕ | z < G_asm.n ∧ z ∉ R_asm}).Walk a b)
          (va : ℕ) (hva_lt : va < G.n) (hva_eq : φ va = a.1),
          ∃ (vb : ℕ) (hvb : vb < G.n ∧ vb ∉ R), φ vb = b.1 ∧
            (G.adj.induce {z : ℕ | z < G.n ∧ z ∉ R}).Reachable
              ⟨va, ⟨hva_lt, fun h => a.2.2 (hva_eq ▸ (hmem_R_iff va hva_lt).mpr h)⟩⟩
              ⟨vb, hvb⟩ := by
        intro a b p
        induction p with
        | @nil a =>
          intro va hva_lt hva_eq
          have hva_notR : va ∉ R := fun h => a.2.2 (hva_eq ▸ (hmem_R_iff va hva_lt).mpr h)
          exact ⟨va, ⟨hva_lt, hva_notR⟩, hva_eq, SimpleGraph.Reachable.refl _⟩
        | @cons a c b hac _ ih =>
          intro va hva_lt hva_eq
          obtain ⟨vc, hvc_lt, hvc_eq⟩ := hφ_surj c.1 c.2.1
          have hva_notR : va ∉ R := fun h => a.2.2 (hva_eq ▸ (hmem_R_iff va hva_lt).mpr h)
          have hvc_notR : vc ∉ R := fun h => c.2.2 (hvc_eq ▸ (hmem_R_iff vc hvc_lt).mpr h)
          have hstep : (G.adj.induce {z : ℕ | z < G.n ∧ z ∉ R}).Adj
              ⟨va, ⟨hva_lt, hva_notR⟩⟩ ⟨vc, ⟨hvc_lt, hvc_notR⟩⟩ := by
            change G.adj.Adj va vc
            rw [hφ_adj va hva_lt vc hvc_lt, hva_eq, hvc_eq]; exact hac
          obtain ⟨vb, hvb, hvb_eq, hreach⟩ := ih vc hvc_lt hvc_eq
          exact ⟨vb, hvb, hvb_eq, hstep.reachable.trans hreach⟩
      obtain ⟨v', hv', hv'_eq, hreach⟩ := hpull wk v₀ hv₀_lt rfl
      have hadjG : G.adj.Adj v' u := by
        rw [hφ_adj v' hv'.1 u hu_lt, hv'_eq]; exact hadj
      exact Finset.mem_image.mpr ⟨u, (mem_omittedCompNbrs_iff ⟨hv₀_lt, hv₀_notR⟩).mpr
        ⟨huR, v', hv', hreach, hadjG⟩, rfl⟩
    exact lt_of_le_of_lt (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
      (hlinked.2.2.1 v₀ hv₀_lt hv₀_notR)
  · intro S_asm hS_sub hS_le
    classical
    let S : Finset ℕ := R.filter fun v => φ v ∈ S_asm
    have hS_img : S.image φ = S_asm := by
      ext w; simp only [S, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hw
        have hwR : w ∈ R.image φ := hR_img ▸ hS_sub hw
        obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.mp hwR
        exact ⟨v, ⟨hvR, hw⟩, rfl⟩
    have hS_card_eq : S.card = S_asm.card := by
      rw [← hS_img]
      exact (Finset.card_image_of_injOn (hφ_inj.mono (Finset.coe_subset.mpr
        (Finset.Subset.trans (Finset.filter_subset _ _) hR_sub)))).symm
    obtain ⟨P, hPdisj⟩ := hlinked.2.2.2 S (Finset.filter_subset _ _) (hS_card_eq.symm ▸ hS_le)
    have hwalk_map : ∀ {u v : ℕ} (wk : G.adj.Walk u v), u < G.n →
        ∃ wk' : G_asm.adj.Walk (φ u) (φ v), wk'.support = wk.support.map φ := by
      intro u v wk
      induction wk with
      | nil => intro _; exact ⟨.nil, rfl⟩
      | @cons a b c hab _ ih =>
        intro ha
        have hb : b < G.n := (hG_valid.adj_lt hab).2
        obtain ⟨wk', hsupp⟩ := ih hb
        exact ⟨.cons ((hφ_adj a ha b hb).mp hab) wk', by simp [hsupp]⟩
    have hpath_ex : ∀ i : Fin S_asm.card, ∃ q : G_asm.XYPath S_asm X_asm,
        ∀ w ∈ q.walk.support, ∃ v ∈ (P ⟨i.1, hS_card_eq.symm ▸ i.2⟩).walk.support, v < G.n ∧ φ v = w := by
      intro i
      let pi := P ⟨i.1, hS_card_eq.symm ▸ i.2⟩
      have hstart_lt : pi.start < G.n := Finset.mem_range.mp (hR_sub ((Finset.filter_subset _ _) pi.start_mem))
      have hall_lt : ∀ {a b : ℕ} (wk : G.adj.Walk a b), a < G.n → ∀ z ∈ wk.support, z < G.n := by
        intro a b wk
        induction wk with
        | nil => intro ha z hz; simp at hz; exact hz ▸ ha
        | @cons x y _ hxy _ ih =>
          intro _ z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact (hG_valid.adj_lt hxy).1
          · exact ih (hG_valid.adj_lt hxy).2 z hz'
      obtain ⟨wk', hsupp'⟩ := hwalk_map pi.walk hstart_lt
      have hs_mem : φ pi.start ∈ S_asm := (Finset.mem_filter.mp pi.start_mem).2
      have hf_mem : φ pi.finish ∈ X_asm := hX_img ▸ Finset.mem_image.mpr ⟨pi.finish, pi.finish_mem, rfl⟩
      refine ⟨⟨φ pi.start, φ pi.finish, hs_mem, hf_mem, wk'.toPath.1, wk'.toPath.2⟩, fun w hw => ?_⟩
      have hw' : w ∈ wk'.support := wk'.support_toPath_subset_support hw
      rw [hsupp', List.mem_map] at hw'
      obtain ⟨v, hv, rfl⟩ := hw'
      exact ⟨v, hv, hall_lt pi.walk hstart_lt v hv, rfl⟩
    choose Q hQ using hpath_ex
    refine ⟨Q, fun i j hij w hwi hwj => ?_⟩
    obtain ⟨v₁, hv₁, hv₁_lt, hv₁_eq⟩ := hQ i w hwi
    obtain ⟨v₂, hv₂, hv₂_lt, hv₂_eq⟩ := hQ j w hwj
    have hv_eq : v₁ = v₂ := hφ_inj (Finset.mem_range.mpr hv₁_lt) (Finset.mem_range.mpr hv₂_lt) (hv₁_eq.trans hv₂_eq.symm)
    subst hv_eq
    exact hPdisj ⟨i.1, hS_card_eq.symm ▸ i.2⟩ ⟨j.1, hS_card_eq.symm ▸ j.2⟩
      (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) v₁ hv₁ hv₂

/-- Model-mode clique-grouping bridge (`a ≥ 1`): in `J = compactGraph C_R numC N embR H_rep` built
from detail-`d` folio-equivalent replacements of order `≤ e`, any `K_h`-model `M` with `e < h` and
`(3 * a + d) * a ≤ h` groups to a well-linked `K_{3a+d}`-model for `X_J = X.map embR`. -/
theorem groupedClique_isWellLinked_compact_full {G : Graph} (hG : G.IsValid)
    {X : List ℕ} (hX_nd : X.Nodup) {M_1 : List ℕ} {R : Finset ℕ}
    (hM_len : M_1.length = G.n) (hM_set : Wram.markSet M_1 = (R : Set ℕ))
    (hXR : X.toFinset ⊆ R)
    {numC d e h : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    {H_rep : ℕ → Graph}
    (hH_simp : ∀ c < numC, (H_rep c).IsSimple)
    (hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n)
    (hH_le : ∀ c < numC, (H_rep c).n ≤ e)
    (hH_fol : ∀ c < numC,
      folio (H_rep c) (Finset.range (N c).length) d =
        folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d)
    (ha : 1 ≤ X.length)
    (hlinked : IsLinkedBag G X.toFinset R X.length)
    (hlth : e < h) (hge : (3 * X.length + d) * X.length ≤ h)
    {M : MinorModel}
    (hM : M.IsModel (completeGraph h)
      (compactGraph (Wram.inducedGraph G M_1) numC N
        (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0) H_rep)) :
    let C_R := Wram.inducedGraph G M_1
    let embR := fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n C_R.n).getD v 0
    let J := compactGraph C_R numC N embR H_rep
    IsWellLinkedClique J (X.map embR).toFinset (3 * X.length + d)
      (groupCliqueModel h X.length (3 * X.length + d) M) := by
  intro C_R embR J
  obtain ⟨hemb_lt, hu_emb, horig_mem, hemb_orig⟩ := embR_helpers_full hM_len hM_set
  obtain ⟨hCR_valid, G_asm, hG_asm, ports_reidx, P_G_reidx, P_J, φ,
    ⟨A_asm⟩, ⟨A_J⟩, hPG_g, hPJ_g, hPV_eq, hrep_pv_range,
    hφ_lt, hφ_R, hφ_inj, hφ_surj, hφ_adj⟩ :=
    compactGraph_assemblies_geom hG hM_len hM_set hComp hH_simp hH_ge
  have hJ_valid : J.IsValid := (concreteGlueOfCompact hG hM_len hM_set hComp hH_simp hH_ge).J_valid
  have hR_img : (Context.ofGraph C_R hCR_valid).verts = R.image φ := by
    ext q; simp only [Context.ofGraph, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hq
      exact ⟨(Wram.inducedOrigV G M_1).getD q 0, horig_mem q hq,
        (hφ_R _ (horig_mem q hq)).trans (hemb_orig q hq)⟩
    · rintro ⟨v, hv, rfl⟩; rw [hφ_R v hv]; exact hemb_lt v hv
  have hX_img : (X.map embR).toFinset = X.toFinset.image φ := by
    ext q; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, hφ_R v (hXR (List.mem_toFinset.mpr hv))⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (hφ_R v (hXR (List.mem_toFinset.mpr hv))).symm⟩
  have hX_map_nd : (X.map embR).Nodup := List.Nodup.map_on (fun x hx y hy hxy => by
    have h1 := hu_emb x (hXR (List.mem_toFinset.mpr hx))
    have h2 := hu_emb y (hXR (List.mem_toFinset.mpr hy))
    dsimp only at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fun z => (Wram.inducedOrigV G M_1).getD z 0) hxy) hX_nd
  have hX_card : (X.map embR).toFinset.card = X.length := by
    rw [List.toFinset_card_of_nodup hX_map_nd, List.length_map]
  have hlinked_asm : IsLinkedBag G_asm (X.map embR).toFinset (Context.ofGraph C_R hCR_valid).verts
      (X.map embR).toFinset.card := by
    rw [hX_card]
    exact isLinkedBag_of_iso_full hφ_lt hφ_inj hφ_surj hφ_adj hR_img hX_img hG hlinked
  have hterm : ∀ c : Fin numC, (P_G_reidx c).terminalFolio = (P_J c).terminalFolio := fun c => by
    simp only [Piece.terminalFolio, terminalFolioVia_eq_iff]
    intro Rq hRq
    have hfol_c := hH_fol c.1 c.2
    rw [bucketPieceGraph_eq_compPieceGraph hG hComp c.2, folio_eq_iff] at hfol_c
    let R' : Row (Finset.range (N c.1).length) :=
      { n := Rq.n, graph := Rq.graph
        label := fun u => (Rq.label u).image (P_J c).portVert
        label_subset := fun u i hi => by
          rw [← hrep_pv_range c]
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_image.mpr ⟨q, Rq.label_subset u hq, rfl⟩
        label_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]; intro i hiu hiv
          obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hiu
          obtain ⟨q₂, hq₂, hEq⟩ := Finset.mem_image.mp hiv
          have := (P_J c).portVert_inj (Rq.label_subset v hq₂) (Rq.label_subset u hq₁) hEq
          subst this; exact Finset.disjoint_left.mp (Rq.label_disjoint u v huv) hq₁ hq₂ }
    have hR'_det : R'.detail ≤ d := by
      have : R'.detail = Rq.detail := by unfold Row.detail; congr 1; ext u; simp [R']
      rw [this, hRq.2]; exact Nat.zero_le d
    have h1 : (Rq.map (P_J c).portVert (P_J c).portVert_inj).HasModel (P_J c).graph ↔ R'.HasModel (H_rep c.1) := by
      rw [hPJ_g c]
      constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
        branch := M0.branch, branch_subset := M0.branch_subset,
        branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
        branch_inter_names := fun u => by
          have := M0.branch_inter_names u
          first | exact (congrArg (M0.branch u ∩ ·) (hrep_pv_range c).symm).trans this
                | exact (congrArg (M0.branch u ∩ ·) (hrep_pv_range c)).trans this,
        has_join := M0.has_join }⟩
    have h2 : (Rq.map (P_G_reidx c).portVert (P_G_reidx c).portVert_inj).HasModel (P_G_reidx c).graph ↔
        R'.HasModel (compPieceGraph G (N c.1) (pieceVerts L G.n numC c.1)) := by
      rw [hPG_g c]
      have hpv : (P_G_reidx c).portVert = (P_J c).portVert := (hPV_eq c).symm
      have himg_g : (ports_reidx c).image (P_G_reidx c).portVert = Finset.range (N c.1).length := by
        rw [hpv]; exact hrep_pv_range c
      have hlbl_g : ∀ u, (Rq.label u).image (P_G_reidx c).portVert = R'.label u := fun u => by
        simp only [R', hpv]
      constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
        branch := M0.branch, branch_subset := M0.branch_subset,
        branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
        branch_inter_names := fun u => by
          have h := M0.branch_inter_names u
          first | exact (congrArg (M0.branch u ∩ ·) himg_g.symm).trans (h.trans (hlbl_g u))
                | exact (congrArg (M0.branch u ∩ ·) himg_g).trans (h.trans (hlbl_g u).symm),
        has_join := M0.has_join }⟩
    rw [h1, h2]; exact (hfol_c R' hR'_det).symm
  have hPJ_le : ∀ c : Fin numC, (P_J c).graph.n ≤ e := fun c => by rw [hPJ_g c]; exact hH_le c.1 c.2
  have hwl := groupedClique_isWellLinked A_asm A_J hG_asm hJ_valid hterm
    (d := d) (by wr_omega) hlinked_asm hPJ_le hlth (by rw [hX_card]; exact hge) hM
  simpa only [hX_card] using hwl

/-- Connects `liftFolioTableSpec.post` on `gl = mkGlueLayoutOfCompModel ...` directly to
`IsFolioTable G X hX_nd d entries_G`. -/
theorem folioTable_lift_of_compact_full {G : Graph} (hG : G.IsValid)
    {X : List ℕ} (hX_nd : X.Nodup) {M_1 : List ℕ} {R : Finset ℕ}
    (hM_len : M_1.length = G.n) (hM_set : Wram.markSet M_1 = (R : Set ℕ))
    (hXR : X.toFinset ⊆ R)
    {numC a d eBound tblCap : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    (hNlt_a : ∀ c < numC, (N c).length < a)
    {H_rep : ℕ → Graph} {entries : ℕ → List (ConcreteRow × RowWitness)}
    (hH_simp : ∀ c < numC, (H_rep c).IsSimple)
    (hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n)
    (hH_le : ∀ c < numC, (H_rep c).n ≤ eBound)
    (hH_fol : ∀ c < numC,
      folio (H_rep c) (Finset.range (N c).length) d =
        folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d)
    (hH_tbl : ∀ c < numC,
      IsFolioTable (bucketPieceGraph G L N numC c) (List.range (N c).length) List.nodup_range d (entries c))
    (htbl_le : (tblDataPrefix entries numC).length ≤ tblCap)
    {entries_J entries_G : List (ConcreteRow × RowWitness)} :
    let gl := mkGlueLayoutOfCompModel hG hM_len hM_set hComp hNlt_a hH_simp hH_ge hH_le hH_fol hH_tbl htbl_le
    let embR := fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0
    let X_J := X.map embR
    ∀ (hXJ_nd : X_J.Nodup),
      IsFolioTable gl.CG.J X_J hXJ_nd d entries_J →
      entries_G.map Prod.fst = entries_J.map Prod.fst →
      (∀ e ∈ entries_G, e.2.IsValid gl.G (X_J.map fun v => gl.uList.getD v 0) e.1) →
      IsFolioTable G X hX_nd d entries_G := by
  intro gl embR X_J hXJ_nd hTblJ hrows hvalG
  obtain ⟨hemb_lt, hu_emb, _, _⟩ := embR_helpers_full hM_len hM_set
  have hXJ_lt : ∀ v ∈ X_J, v < gl.uList.length := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact hemb_lt x (hXR (List.mem_toFinset.mpr hx))
  have hXG_eq : (X_J.map fun v => gl.uList.getD v 0) = X := by
    simp only [X_J, List.map_map]
    conv_rhs => rw [← List.map_id X]
    refine List.map_congr_left fun x hx => ?_
    exact hu_emb x (hXR (List.mem_toFinset.mpr hx))
  have hfol_iff := folio_compactGraph_eq hG hX_nd hM_len hM_set hXR hComp hH_simp hH_ge hH_fol
  have hHasModel_iff : ∀ (Rrow : ConcreteRow) (hR : Rrow.IsValid X_J.length), Rrow.detail ≤ gl.d →
      ((Rrow.toRow X_J hXJ_nd hR).HasModel gl.CG.J ↔
        (Rrow.toRow (X_J.map fun v => gl.uList.getD v 0) (X_G_nodup hXJ_nd hXJ_lt)
          (by simpa using hR)).HasModel gl.G) := by
    intro Rrow hR hdet
    have hR' : Rrow.IsValid X.length := by simpa [X_J] using hR
    have h1 := hfol_iff Rrow hR' hdet
    have h_r : (Rrow.toRow (X_J.map fun v => gl.uList.getD v 0) (X_G_nodup hXJ_nd hXJ_lt)
          (by simpa using hR)).HasModel gl.G ↔ (Rrow.toRow X hX_nd hR').HasModel G := by
      change (Rrow.toRow (X_J.map fun v => gl.uList.getD v 0) (X_G_nodup hXJ_nd hXJ_lt)
          (by simpa using hR)).HasModel G ↔ (Rrow.toRow X hX_nd hR').HasModel G
      have hcast : ∀ (Y : List ℕ) (hY : Y.Nodup) (hRY : Rrow.IsValid Y.length), Y = X →
          ((Rrow.toRow Y hY hRY).HasModel G ↔ (Rrow.toRow X hX_nd hR').HasModel G) := by
        intro Y hY hRY hEq; subst hEq; exact Iff.rfl
      exact hcast _ _ _ hXG_eq
    exact h1.trans h_r.symm
  have hft := folioTable_lift_isValid hXJ_nd hXJ_lt hTblJ hHasModel_iff hrows hvalG
  have hcast_ft : ∀ (Y : List ℕ) (hY : Y.Nodup), Y = X →
      IsFolioTable G Y hY d entries_G → IsFolioTable G X hX_nd d entries_G := by
    intro Y hY hEq h; subst hEq; exact h
  exact hcast_ft _ _ hXG_eq hft

/-! ## Section 2: Computable linear bounds for model-mode sub-procedures -/

/-- General computability of `(Finset.range p.1).sup (fun s => g (s, p.2))` for `g : ℕ × ℕ → ℕ`. -/
theorem computable_finset_range_sup {g : ℕ × ℕ → ℕ} (hg : Computable g) :
    Computable (fun p : ℕ × ℕ => (Finset.range p.1).sup fun s => g (s, p.2)) := by
  have hstep : Computable₂ (fun (p : ℕ × ℕ) (y : ℕ × ℕ) => max y.2 (g (y.1, p.2))) := by
    have h1 : Computable (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.2.2) := Computable.snd.comp Computable.snd
    have h2 : Computable (fun t : (ℕ × ℕ) × (ℕ × ℕ) => g (t.2.1, t.1.2)) :=
      hg.comp (Computable.pair (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst))
    have hsub := Primrec.nat_sub.to_comp.comp h2 h1
    have hadd := Primrec.nat_add.to_comp.comp h1 hsub
    exact hadd.of_eq fun t => by dsimp only; wr_omega
  have hrec := Computable.nat_rec Computable.fst (Computable.const 0) hstep
  refine hrec.of_eq fun p => ?_
  rcases p with ⟨a, x⟩
  induction a with
  | zero => simp
  | succ k ih =>
    simp only [Finset.range_add_one, Finset.sup_insert]
    change max (Nat.rec 0 (fun s acc => max acc (g (s, x))) k) (g (k, x)) = _
    rw [ih]; exact Nat.max_comm _ _

theorem computable_rmModMaxBound {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : ℕ × ℕ => rmModMaxBound f p.1 p.2) :=
  computable_finset_range_sup hf

/-- Linear factor bounding `folioTableEncBound a d sz ≤ folioTableEncConst a d * (sz + 1)`. -/
def folioTableEncConst (a d : ℕ) : ℕ :=
  1 + gfNumRowsBound a d * (maxRowBufLen a d + 4 + 2 * (a + d) + (a + d) * (a + d))

theorem folioTableEncBound_le_const (a d sz : ℕ) :
    folioTableEncBound a d sz ≤ folioTableEncConst a d * (sz + 1) := by
  unfold folioTableEncBound folioTableEncConst
  wr_set K := maxRowBufLen a d + 3 + 2 * (a + d) + (a + d) * (a + d)
  have h1 : K + sz ≤ (K + 1) * (sz + 1) := by
    have : (K + 1) * (sz + 1) = K * sz + K + sz + 1 := by ring
    wr_omega
  have h2 : gfNumRowsBound a d * (K + sz) ≤ gfNumRowsBound a d * ((K + 1) * (sz + 1)) :=
    Nat.mul_le_mul_left _ h1
  have h3 : (1 + gfNumRowsBound a d * (K + 1)) * (sz + 1) =
      (sz + 1) + gfNumRowsBound a d * ((K + 1) * (sz + 1)) := by ring
  have h4 : K + 1 = maxRowBufLen a d + 4 + 2 * (a + d) + (a + d) * (a + d) := by dsimp only [K]; wr_omega
  rw [← h4, h3]
  wr_omega

/-- Runtime-computable linear factor for `tblCap = rmModTblCapConst a d * (G.size + 1)`. -/
def rmModTblCapConst (a d : ℕ) : ℕ :=
  (a + 3) * folioTableEncConst a d

theorem computable_folioTableEncConst :
    Computable (fun p : ℕ × ℕ => folioTableEncConst p.1 p.2) := by
  have had : Computable (fun p : ℕ × ℕ => p.1 + p.2) :=
    Primrec.nat_add.to_comp.comp Computable.fst Computable.snd
  have had2 : Computable (fun p : ℕ × ℕ => (p.1 + p.2) * (p.1 + p.2)) :=
    Primrec.nat_mul.to_comp.comp had had
  have hmb : Computable (fun p : ℕ × ℕ => maxRowBufLen p.1 p.2) := by
    have h := Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp (Computable.const 2)
            (Primrec.nat_mul.to_comp.comp (Computable.const 2) had2))
          (Computable.const 1))
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) had))
      Computable.fst
    exact h.of_eq fun p => by unfold maxRowBufLen; ring
  have hnr : Computable (fun p : ℕ × ℕ => gfNumRowsBound p.1 p.2) :=
    primrec_gfNumRowsBound.to_comp
  have hper := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp hmb (Computable.const 4))
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) had))
    had2
  exact Primrec.nat_add.to_comp.comp (Computable.const 1)
    (Primrec.nat_mul.to_comp.comp hnr hper)

theorem computable_rmModTblCapConst :
    Computable (fun p : ℕ × ℕ => rmModTblCapConst p.1 p.2) :=
  Primrec.nat_mul.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 3))
    computable_folioTableEncConst

/-- Total `folioTableEncBound` across all `numC` component pieces is bounded by
`rmModTblCapConst a d * (G.size + 1)`. -/
theorem rmModLoopTblRem_le_const {G : Graph} (hG : G.IsValid) {R : Finset ℕ} {numC a d : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    (hNlt : ∀ c < numC, (N c).length < a) :
    rmModLoopTblRem (folioTableEncBound a d) G L N numC 0 ≤
      rmModTblCapConst a d * (G.size + 1) := by
  rw [rmModLoopTblRem_zero_eq]
  have hsz_sum := (pieceSizes_sum_le_compact hG hComp hNlt).2
  have haux : ∀ l : List ℕ,
      (l.map fun i => folioTableEncBound a d (bucketPieceGraph G L N numC i).size).sum ≤
        folioTableEncConst a d * (l.map fun i => (bucketPieceGraph G L N numC i).size + 1).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add]
      have hx := folioTableEncBound_le_const a d (bucketPieceGraph G L N numC x).size
      wr_omega
  have h1 := haux (List.range numC)
  have h2 := Nat.mul_le_mul_left (folioTableEncConst a d) hsz_sum
  have h3 : folioTableEncConst a d * ((a + 3) * (G.size + 1)) =
      rmModTblCapConst a d * (G.size + 1) := by
    unfold rmModTblCapConst; ring
  wr_omega

/-- Maximum clique order `h` passed to the rows-or-clique step of Lemma 14.1 in model mode (covers
both `a = 0` and `a ≥ 1`). -/
def rmFullHMax (f : ℕ × ℕ → ℕ) (a d : ℕ) : ℕ :=
  max (rmModMaxBound f a d + 1) (max 2 ((3 * a + d) * max 1 a))

/-- Scale factor bounding `J.size ≤ rmFullJScale f a d * (G.size + 1)` (covers both `a = 0` and `a ≥ 1`). -/
def rmFullJScale (f : ℕ × ℕ → ℕ) (a d : ℕ) : ℕ :=
  rmModMaxBound f a d * rmModMaxBound f a d + rmModMaxBound f a d + 1

theorem computable_rmFullHMax {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : ℕ × ℕ => rmFullHMax f p.1 p.2) := by
  have hmax : ∀ {g₁ g₂ : ℕ × ℕ → ℕ}, Computable g₁ → Computable g₂ →
      Computable (fun p => max (g₁ p) (g₂ p)) := fun {g₁ g₂} hg₁ hg₂ => by
    have heq : (fun p => max (g₁ p) (g₂ p)) = fun p => g₁ p + (g₂ p - g₁ p) := by funext p; wr_omega
    rw [heq]; exact Primrec.nat_add.to_comp.comp hg₁ (Primrec.nat_sub.to_comp.comp hg₂ hg₁)
  unfold rmFullHMax
  exact hmax
    (Primrec.nat_add.to_comp.comp (computable_rmModMaxBound hf) (Computable.const 1))
    (hmax (Computable.const 2)
      (Primrec.nat_mul.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 3) Computable.fst) Computable.snd)
        (hmax (Computable.const 1) Computable.fst)))

theorem computable_rmFullJScale {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : ℕ × ℕ => rmFullJScale f p.1 p.2) := by
  unfold rmFullJScale
  have hM := computable_rmModMaxBound hf
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hM hM) hM)
    (Computable.const 1)

/-- Linear space factor for `cliqueToTableSpace C_gf a d g J.n J.size`. -/
def rmCliqueSpaceConst (C_gf : ℕ × ℕ → ℕ) (a d g : ℕ) : ℕ :=
  let K := a + d
  g * g + g + 2 * C_gf (a, d) +
  gfRowGenScratch a d + gfRowTblBound a d +
  (2 + 2 * K * K + 1 + 2 * K + a) + (1 + 2 * K + a) + rowIsoScratch a K + K +
  gfNumRowsBound a d * (2 + 2 * K * K + 1 + 2 * K + a) + 30

theorem cliqueToTableSpace_le_const (C_gf : ℕ × ℕ → ℕ) (a d g gn jSize : ℕ) (hgn : gn ≤ jSize) :
    cliqueToTableSpace C_gf a d g gn jSize ≤ rmCliqueSpaceConst C_gf a d g * (jSize + 1) := by
  have hnr := allCanonicalRowSpecs_length_le_bound a d
  have hrt := rowTable_length_le_bound a d
  have hmul_nr : (allCanonicalRowSpecs a d).length * (2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) + a) ≤
      gfNumRowsBound a d * (2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) + a) := Nat.mul_le_mul_right _ hnr
  unfold cliqueToTableSpace cliqueRunGfSpace cliquePackTblSpace cliqueGenTblSpace
    genericToTableScratch genericToTableOutCap rmCliqueSpaceConst
  dsimp only at hmul_nr ⊢
  wr_set B := g * g + g + gfRowGenScratch a d + gfRowTblBound a d +
    (2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) + a) + (1 + 2 * (a + d) + a) + rowIsoScratch a (a + d) + (a + d) +
    gfNumRowsBound a d * (2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) + a) + 20
  have hB : B ≤ B * (jSize + 1) := Nat.le_mul_of_pos_right B (Nat.succ_pos _)
  have hdist : (B + 2 * C_gf (a, d) + 10) * (jSize + 1) =
      B * (jSize + 1) + 2 * C_gf (a, d) * (jSize + 1) + 10 * (jSize + 1) := by ring
  have h2C : 2 * C_gf (a, d) * (jSize + 1) = C_gf (a, d) * (jSize + 1) + C_gf (a, d) * (jSize + 1) := by ring
  have hB_eq : g * g + g + 2 * C_gf (a, d) +
      gfRowGenScratch a d + gfRowTblBound a d +
      (2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) + a) + (1 + 2 * (a + d) + a) + rowIsoScratch a (a + d) + (a + d) +
      gfNumRowsBound a d * (2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) + a) + 30 =
      B + 2 * C_gf (a, d) + 10 := by dsimp only [B]; wr_omega
  rw [hB_eq, hdist, h2C]
  wr_omega

/-- Linear cost factor for `cliqueToTableCost C_gf a d h g J.n J.size mEncLen` (excluding `120 * mEncLen`). -/
def rmCliqueCostConst (C_gf : ℕ × ℕ → ℕ) (a d h g : ℕ) : ℕ :=
  let K := a + d
  let numC := gfNumRowsBound a d
  let perSrc :=
    (20 * (K * K) + 80 * (K * K) + 100) * 2 +
    (20 * a + 50 * (K + a + 2) + 60 * K + 100) * 2 +
    20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
    3 * rmSkipEncListsCost K + 500
  let rowCap := 2 + 2 * K * K + 1 + 2 * K + a
  60 * (g * g) + 260 * h + 80 * g + 60 * a +
  261 * C_gf (a, d) +
  gfGenRowTableCost a d +
  numC * (numC * perSrc + 3 * rmSkipEncListsCost K + 115 * (K * K) + 40 * rowCap + 600) + 2000

private lemma genericToTableCost_le_poly (a d gn outLen : ℕ) :
    let K := a + d
    let perSrc :=
      (20 * (K * K) + 80 * (K * K) + 100) * 2 +
      (20 * a + 50 * (K + a + 2) + 60 * K + 100) * 2 +
      20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
      3 * rmSkipEncListsCost K + 500
    let rowCap := 2 + 2 * K * K + 1 + 2 * K + a
    genericToTableCost a d gn outLen ≤
      20 * gn + 60 * a + 260 * outLen +
      gfNumRowsBound a d * (gfNumRowsBound a d * perSrc + 3 * rmSkipEncListsCost K + 115 * (K * K) + 40 * rowCap + 600) + 400 := by
  intro K perSrc rowCap
  have hnr := allCanonicalRowSpecs_length_le_bound a d
  unfold genericToTableCost
  dsimp only
  gcongr

theorem cliqueToTableCost_le_const (C_gf : ℕ × ℕ → ℕ) (a d h g gn jSize mEncLen : ℕ)
    (hgn : gn ≤ jSize) :
    cliqueToTableCost C_gf a d h g gn jSize mEncLen ≤
      rmCliqueCostConst C_gf a d h g * (jSize + 1) + 120 * mEncLen := by
  have hgtt := genericToTableCost_le_poly a d gn (C_gf (a, d) * (jSize + 1))
  dsimp only at hgtt
  wr_set K := a + d
  wr_set perSrc :=
    (20 * (K * K) + 80 * (K * K) + 100) * 2 +
    (20 * a + 50 * (K + a + 2) + 60 * K + 100) * 2 +
    20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
    3 * rmSkipEncListsCost K + 500
  wr_set rowCap := 2 + 2 * K * K + 1 + 2 * K + a
  wr_set gttC := gfNumRowsBound a d * (gfNumRowsBound a d * perSrc + 3 * rmSkipEncListsCost K + 115 * (K * K) + 40 * rowCap + 600)
  have hgtt' : genericToTableCost a d gn (C_gf (a, d) * (jSize + 1)) ≤
      20 * gn + 60 * a + 260 * (C_gf (a, d) * (jSize + 1)) + gttC + 400 := hgtt
  unfold cliqueToTableCost cliqueRunGfCost groupCliqueCost groupCliqueBranchesCost groupCliqueEdgesCost
    cliquePackTblCost cliqueGenTblCost rmCliqueCostConst
  change (20 * gn + 120 * mEncLen + 220 * h + 200 + (60 * (g * g) + 40 * h + 80 * g + 80) + 80 +
      C_gf (a, d) * (jSize + 1) + 160) +
      (gfGenRowTableCost a d + 80 + genericToTableCost a d gn (C_gf (a, d) * (jSize + 1)) + 280) + 80 ≤
    (60 * (g * g) + 260 * h + 80 * g + 60 * a + 261 * C_gf (a, d) + gfGenRowTableCost a d + gttC + 2000) *
      (jSize + 1) + 120 * mEncLen
  wr_set B := 60 * (g * g) + 260 * h + 80 * g + 60 * a + gfGenRowTableCost a d + gttC + 1500
  have hB : B ≤ B * (jSize + 1) := Nat.le_mul_of_pos_right B (Nat.succ_pos _)
  have hB_def : B = 60 * (g * g) + 260 * h + 80 * g + 60 * a + gfGenRowTableCost a d + gttC + 1500 := rfl
  have hdist : (60 * (g * g) + 260 * h + 80 * g + 60 * a + 261 * C_gf (a, d) + gfGenRowTableCost a d + gttC + 2000) *
      (jSize + 1) = B * (jSize + 1) + 261 * (C_gf (a, d) * (jSize + 1)) + 500 * (jSize + 1) := by
    dsimp only [B]; ring
  rw [hdist]
  wr_linarith only [hgtt', hB, hB_def, hgn]

/-- Linear factor bounding `1 + liftEntriesOutNeed G.n entries_J ≤ rmLiftOutConst a d * (G.size + 1)`. -/
def rmLiftOutConst (a d : ℕ) : ℕ :=
  1 + gfNumRowsBound a d * (maxRowBufLen a d + 2 * (a + d) + (a + d) * (a + d) + 6)

theorem liftEntriesOutNeed_le_const {J : Graph} {X_J : List ℕ} {hXJ_nd : X_J.Nodup} {a d gN : ℕ}
    {entries_J : List (ConcreteRow × RowWitness)}
    (hXlen : X_J.length = a) (hTblJ : IsFolioTable J X_J hXJ_nd d entries_J) :
    1 + liftEntriesOutNeed gN entries_J ≤ rmLiftOutConst a d * (gN + 1) := by
  have hlen : entries_J.length ≤ gfNumRowsBound a d := by
    have h1 := isFolioTable_length_le hTblJ
    rw [hXlen] at h1
    exact le_trans h1 (allCanonicalRowSpecs_length_le_bound a d)
  wr_set per := maxRowBufLen a d + 2 * (a + d) + (a + d) * (a + d) + 6
  have hper : ∀ e ∈ entries_J, liftEntryOutNeed gN e.1 ≤ per * (gN + 1) := fun e he => by
    obtain ⟨hR, hdet, _⟩ := hTblJ.1 e he
    rw [hXlen] at hR
    have hn := concreteRow_n_le hR hdet
    have hm := concreteRow_m_le hR hdet
    have henc := concreteRow_encode_length_le hR hdet
    unfold liftEntryOutNeed
    have h1 : maxRowBufLen a d + 2 * (a + d) + (a + d) * (a + d) + 4 ≤
        (maxRowBufLen a d + 2 * (a + d) + (a + d) * (a + d) + 4) * (gN + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2 : per * (gN + 1) = (maxRowBufLen a d + 2 * (a + d) + (a + d) * (a + d) + 4) * (gN + 1) + 2 * (gN + 1) := by
      dsimp only [per]; ring
    rw [h2]; wr_omega
  have hsum : ∀ ls : List (ConcreteRow × RowWitness),
      (∀ e ∈ ls, liftEntryOutNeed gN e.1 ≤ per * (gN + 1)) →
      liftEntriesOutNeed gN ls ≤ ls.length * (per * (gN + 1)) := by
    intro ls; induction ls with
    | nil => intro _; simp [liftEntriesOutNeed]
    | cons e t ih =>
      intro hall
      unfold liftEntriesOutNeed at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hall e List.mem_cons_self
      have h2 := ih (fun x hx => hall x (List.mem_cons_of_mem e hx))
      have h3 : (t.length + 1) * (per * (gN + 1)) = t.length * (per * (gN + 1)) + per * (gN + 1) := by ring
      wr_omega
  have h1 := hsum entries_J hper
  have h2 := Nat.mul_le_mul_right (per * (gN + 1)) hlen
  have h3 : rmLiftOutConst a d * (gN + 1) = (gN + 1) + gfNumRowsBound a d * (per * (gN + 1)) := by
    unfold rmLiftOutConst; dsimp only [per]; ring
  rw [h3]; wr_omega

/-- `rmLiftOutConst a d ≤ rmModTblCapConst a d`, so allocating `tblCap = rmModTblCapConst a d * (G.size + 1)`
already suffices for `liftFolioTableProg`'s output buffer `1 + liftEntriesOutNeed G.n entries_J`. -/
theorem rmLiftOutConst_le_rmModTblCapConst (a d : ℕ) :
    rmLiftOutConst a d ≤ rmModTblCapConst a d := by
  unfold rmLiftOutConst rmModTblCapConst folioTableEncConst
  have h1 : 2 * (maxRowBufLen a d + 4 + 2 * (a + d) + (a + d) * (a + d)) ≥
      maxRowBufLen a d + 2 * (a + d) + (a + d) * (a + d) + 6 := by wr_omega
  have h2 : (a + 3) * (1 + gfNumRowsBound a d * (maxRowBufLen a d + 4 + 2 * (a + d) + (a + d) * (a + d))) =
      (a + 3) + (a + 3) * (gfNumRowsBound a d * (maxRowBufLen a d + 4 + 2 * (a + d) + (a + d) * (a + d))) := by ring
  have h3 : gfNumRowsBound a d * (maxRowBufLen a d + 2 * (a + d) + (a + d) * (a + d) + 6) ≤
      gfNumRowsBound a d * (2 * (maxRowBufLen a d + 4 + 2 * (a + d) + (a + d) * (a + d))) :=
    Nat.mul_le_mul_left _ h1
  have h4 : gfNumRowsBound a d * (2 * (maxRowBufLen a d + 4 + 2 * (a + d) + (a + d) * (a + d))) =
      2 * (gfNumRowsBound a d * (maxRowBufLen a d + 4 + 2 * (a + d) + (a + d) * (a + d))) := by ring
  have h5 : 2 * (gfNumRowsBound a d * (maxRowBufLen a d + 4 + 2 * (a + d) + (a + d) * (a + d))) ≤
      (a + 3) * (gfNumRowsBound a d * (maxRowBufLen a d + 4 + 2 * (a + d) + (a + d) * (a + d))) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  wr_omega

/-- Linear factor bounding `liftOneWitnessWorkSize` when `J.n ≤ (eB + 1) * G.n`,
`trCap = 1 + (a + d) + J.m`, `jnCap = (a + d)^2`, `eCap = trCap + tblCap`,
`wLocCap = tblCap = rmModTblCapConst a d * (G.size + 1)`. -/
def rmLiftWorkConst (f : ℕ × ℕ → ℕ) (a d : ℕ) : ℕ :=
  let eB := rmModMaxBound f a d
  let K := a + d
  let maxRepN := max a eB
  let jScale := rmFullJScale f a d
  let tc := rmModTblCapConst a d
  let trC := 1 + K + jScale
  let eC := trC + tc
  (jScale + 20) + 12 * eC + 10 * trC + 8 * (K * K) + 6 * K +
  6 * (maxRepN * maxRepN) + 20 * maxRepN + 10 * a +
  tableLookupScratch a maxRepN + tc + 100

theorem liftOneWitnessWorkSize_le_const (f : ℕ × ℕ → ℕ) (a d gN gM numC jN jM : ℕ)
    (hnumC : numC ≤ gN) (hjN : jN ≤ rmFullJScale f a d * (gN + gM + 1))
    (hjM : jM ≤ rmFullJScale f a d * (gN + gM + 1)) :
    let eB := rmModMaxBound f a d
    let K := a + d
    let maxRepN := max a eB
    let tblCap := rmModTblCapConst a d * (gN + gM + 1)
    let trCap := 1 + K + jM
    let jnCap := K * K
    let eCap := trCap + tblCap
    liftOneWitnessWorkSize jN gN numC K (K * K) trCap jnCap eCap a maxRepN tblCap ≤
      rmLiftWorkConst f a d * (gN + gM + 1) := by
  intro eB K maxRepN tblCap trCap jnCap eCap
  wr_set S := gN + gM + 1
  wr_set jScale := rmFullJScale f a d
  wr_set tc := rmModTblCapConst a d
  wr_set trC := 1 + K + jScale
  wr_set eC := trC + tc
  have hS_pos : 1 ≤ S := by dsimp only [S]; wr_omega
  have htr_le : trCap ≤ trC * S := by
    have h1 : 1 + K ≤ (1 + K) * S := Nat.le_mul_of_pos_right _ hS_pos
    have h2 : trC * S = (1 + K) * S + jScale * S := by dsimp only [trC]; ring
    dsimp only [trCap] at *; wr_omega
  have htbl_eq : tblCap = tc * S := rfl
  have he_le : eCap ≤ eC * S := by
    have h2 : eC * S = trC * S + tc * S := by dsimp only [eC]; ring
    dsimp only [eCap]; rw [htbl_eq]; wr_omega
  unfold liftOneWitnessWorkSize liftWorkP1Size liftWorkA liftWorkB liftWorkC liftWorkP2Size
    pieceP1BufSize pieceP2BufSize extractLocalRowOutCap extractLocalRowScratch trimBranchTreeScratch
  dsimp only [jnCap]
  wr_set C0 := 8 * (K * K) + 6 * K + 6 * (maxRepN * maxRepN) + 20 * maxRepN + 10 * a +
    tableLookupScratch a maxRepN + 100
  have hC0_le : C0 ≤ C0 * S := Nat.le_mul_of_pos_right C0 hS_pos
  have hrm_eq : rmLiftWorkConst f a d * S =
      (jScale + 20) * S + 12 * (eC * S) + 10 * (trC * S) + tc * S + C0 * S := by
    unfold rmLiftWorkConst
    dsimp only [eB, K, maxRepN, jScale, tc, trC, eC, C0]
    ring
  have hgn_le : gN ≤ S := by dsimp only [S]; wr_omega
  rw [hrm_eq, htbl_eq]
  have h1 : jN + gN + numC + numC + 1 ≤ (jScale + 4) * S := by
    have : (jScale + 4) * S = jScale * S + 4 * S := by ring
    wr_omega
  have h2 : 2 * gN + 1 + 2 * eCap + 1 + 2 * trCap + 1 + 2 * (K * K) + 1 ≤
      2 * S + 2 * (eC * S) + 2 * (trC * S) + 2 * (K * K) + 4 := by wr_omega
  have h3 : K * K + (numC + 1 + trCap) + (numC + 1 + K * K) ≤
      2 * S + trC * S + 2 * (K * K) + 2 := by wr_omega
  have h4 : (K + 1 + gN) + (K + 1 + eCap) + gN ≤ 2 * S + eC * S + 2 * K + 2 := by wr_omega
  have h2m : 2 * maxRepN * maxRepN = 2 * (maxRepN * maxRepN) := by ring
  have h5 : maxRepN + 2 * trCap + 2 * (K * K) + maxRepN + maxRepN + a +
      (2 + 2 * maxRepN * maxRepN + 1 + 2 * maxRepN + a) +
      (maxRepN * maxRepN + maxRepN + maxRepN * maxRepN) ≤
      2 * (trC * S) + 2 * (K * K) + 4 * (maxRepN * maxRepN) + 6 * maxRepN + 2 * a + 3 := by wr_omega
  have h6 : 5 * gN + 1 + 2 * eCap + 2 * eCap ≤ 5 * S + 4 * (eC * S) + 1 := by wr_omega
  have h7 : (jScale + 20) * S = (jScale + 4) * S + 16 * S := by ring
  have h8 : 11 * S + 10 ≤ 16 * S + 5 := by wr_linarith only [hS_pos]
  have h9 : 6 * (K * K) + 2 * K + 4 * (maxRepN * maxRepN) + 6 * maxRepN + 2 * a +
      tableLookupScratch a maxRepN + 15 ≤ C0 := by dsimp only [C0]; wr_omega
  wr_linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hC0_le, hS_pos]

/-- Per-piece lookup+apply linear constant for `liftOnePieceCostBound gl 0 0 i + 60`. -/
def rmLiftPieceConst (a d eB : ℕ) : ℕ :=
  let maxRepN := max a eB
  let M := max maxRepN (a + d)
  let nr := gfNumRowsBound a d
  let fc := folioTableEncConst a d
  let luPer :=
    (20 * (M * M) + 80 * (M * M) + 100) * 2 +
    (20 * a + 50 * (M + a + 2) + 60 * M + 100) * 2 +
    20 * maxRepN + maxRepN ^ maxRepN * (isRowIsoPermCost a maxRepN + gfOdomNextCost maxRepN + 50) +
    3 * rmSkipEncListsCost M +
    2 * indexEncListsCost maxRepN + 50 * fc + 120 * maxRepN + (maxRepN * maxRepN) * (80 * (M * M) + 90) + 1500
  120 * (maxRepN * maxRepN * maxRepN) + 120 * (maxRepN * maxRepN) + 120 * maxRepN * a +
  300 * maxRepN + 120 * a + 2 * rmSkipEncListsCost maxRepN +
  (pushVertPairCost + pushPairCost + 240) * fc + nr * luPer + 2500

private lemma foldl_max_le_bound {α : Type*} (f : α → ℕ) (xs : List α) (init B : ℕ)
    (hinit : init ≤ B) (hall : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x t ih =>
    simp only [List.foldl_cons]
    exact ih (max init (f x)) (max_le hinit (hall x List.mem_cons_self))
      (fun y hy => hall y (List.mem_cons_of_mem x hy))

private lemma tableLookupCost_le_piece (a d eB sz : ℕ) (P : Graph) {s : ℕ}
    {entries : List (ConcreteRow × RowWitness)}
    (hs : s ≤ a) (hP : P.size = sz)
    (hft : IsFolioTable P (List.range s) List.nodup_range d entries) :
    let maxRepN := max a eB
    let M := max maxRepN (a + d)
    let fc := folioTableEncConst a d
    let luPer :=
      (20 * (M * M) + 80 * (M * M) + 100) * 2 +
      (20 * a + 50 * (M + a + 2) + 60 * M + 100) * 2 +
      20 * maxRepN + maxRepN ^ maxRepN * (isRowIsoPermCost a maxRepN + gfOdomNextCost maxRepN + 50) +
      3 * rmSkipEncListsCost M +
      2 * indexEncListsCost maxRepN + 50 * fc + 120 * maxRepN + (maxRepN * maxRepN) * (80 * (M * M) + 90) + 1500
    tableLookupCost s (maxLocalRow maxRepN) entries ≤ gfNumRowsBound a d * luPer * (sz + 1) + 200 := by
  intro maxRepN M fc luPer
  have hlen : entries.length ≤ gfNumRowsBound a d := by
    have h1 := isFolioTable_length_le hft
    rw [List.length_range] at h1
    exact le_trans (le_trans h1 (allCanonicalRowSpecs_length_le_bound s d)) (gfNumRowsBound_mono_a hs)
  have hrm_eq : (maxLocalRow maxRepN).graph.m = maxRepN * maxRepN := by
    simp [maxLocalRow, Graph.m]
  have hrn_eq : (maxLocalRow maxRepN).graph.n = maxRepN := rfl
  have hmaxN : entries.foldl (fun acc e => max acc e.1.graph.n) maxRepN ≤ M := by
    refine foldl_max_le_bound _ entries _ M (le_max_left _ _) fun e he => ?_
    obtain ⟨hR, hdet, _⟩ := hft.1 e he
    rw [List.length_range] at hR
    exact le_trans (concreteRow_n_le hR hdet) (le_trans (by wr_omega) (le_max_right _ _))
  have hmaxM : entries.foldl (fun acc e => max acc e.1.graph.m) (maxRepN * maxRepN) ≤ M * M := by
    refine foldl_max_le_bound _ entries _ (M * M)
      (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)) fun e he => ?_
    obtain ⟨hR, hdet, _⟩ := hft.1 e he
    rw [List.length_range] at hR
    have hm := concreteRow_m_le hR hdet
    exact le_trans hm (Nat.mul_le_mul (le_trans (by wr_omega) (le_max_right _ _)) (le_trans (by wr_omega) (le_max_right _ _)))
  have hmaxW : entries.foldl (fun acc e => max acc e.2.encode.length) 0 ≤ fc * (sz + 1) := by
    refine foldl_max_le_bound _ entries _ (fc * (sz + 1)) (Nat.zero_le _) fun e he => ?_
    have h1 : e.2.encode.length ≤ (encodeFolioTable entries).length := by
      unfold encodeFolioTable
      rw [List.length_cons, List.length_flatMap]
      have hmem : (e.1.encode ++ e.2.encode).length ∈ entries.map fun p => (p.1.encode ++ p.2.encode).length :=
        List.mem_map.mpr ⟨e, he, rfl⟩
      have hle := List.le_sum_of_mem hmem
      rw [List.length_append] at hle; wr_omega
    have h2 : (encodeFolioTable entries).length ≤ folioTableEncBound a d sz := by
      rw [← hP]; exact encodeFolioTable_length_le_bound (by rw [List.length_range]; exact hs) hft
    exact le_trans (le_trans h1 h2) (folioTableEncBound_le_const a d sz)
  have hiso_mono : isRowIsoPermCost s maxRepN ≤ isRowIsoPermCost a maxRepN := by
    unfold isRowIsoPermCost; wr_omega
  have hskip_mono : rmSkipEncListsCost (entries.foldl (fun acc e => max acc e.1.graph.n) maxRepN) ≤
      rmSkipEncListsCost M := by unfold rmSkipEncListsCost; wr_omega
  have hsq_mono : entries.foldl (fun acc e => max acc e.1.graph.n) maxRepN *
      entries.foldl (fun acc e => max acc e.1.graph.n) maxRepN ≤ M * M :=
    Nat.mul_le_mul hmaxN hmaxN
  have hper_le : tableLookupMaxPer s (maxLocalRow maxRepN) entries ≤ luPer * (sz + 1) := by
    unfold tableLookupMaxPer
    dsimp only
    rw [hrn_eq, hrm_eq]
    have hpow_le : maxRepN ^ maxRepN * (isRowIsoPermCost s maxRepN + gfOdomNextCost maxRepN + 50) ≤
        maxRepN ^ maxRepN * (isRowIsoPermCost a maxRepN + gfOdomNextCost maxRepN + 50) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have hmul_m : maxRepN * maxRepN * (80 * entries.foldl (fun acc e => max acc e.1.graph.m) (maxRepN * maxRepN) + 90) ≤
        maxRepN * maxRepN * (80 * (M * M) + 90) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    wr_set baseLu := (20 * (M * M) + 80 * (M * M) + 100) * 2 +
      (20 * a + 50 * (M + a + 2) + 60 * M + 100) * 2 +
      20 * maxRepN + maxRepN ^ maxRepN * (isRowIsoPermCost a maxRepN + gfOdomNextCost maxRepN + 50) +
      3 * rmSkipEncListsCost M +
      2 * indexEncListsCost maxRepN + 120 * maxRepN + (maxRepN * maxRepN) * (80 * (M * M) + 90) + 1500
    have hlu0 : luPer = baseLu + 50 * fc := by dsimp only [luPer, baseLu]; wr_omega
    have hbase_le : baseLu ≤ baseLu * (sz + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hdist : luPer * (sz + 1) = baseLu * (sz + 1) + 50 * (fc * (sz + 1)) := by
      rw [hlu0]; ring
    rw [hdist]
    have hstep1 :
        (20 * (entries.foldl (fun acc e => max acc e.1.graph.n) maxRepN *
              entries.foldl (fun acc e => max acc e.1.graph.n) maxRepN) +
          80 * entries.foldl (fun acc e => max acc e.1.graph.m) (maxRepN * maxRepN) + 100) * 2 +
        (20 * s + 50 * (entries.foldl (fun acc e => max acc e.1.graph.n) maxRepN + s + 2) +
          60 * entries.foldl (fun acc e => max acc e.1.graph.n) maxRepN + 100) * 2 +
        20 * maxRepN + maxRepN ^ maxRepN * (isRowIsoPermCost s maxRepN + gfOdomNextCost maxRepN + 50) +
        3 * rmSkipEncListsCost (entries.foldl (fun acc e => max acc e.1.graph.n) maxRepN) +
        2 * indexEncListsCost maxRepN +
        50 * entries.foldl (fun acc e => max acc e.2.encode.length) 0 +
        120 * maxRepN +
        maxRepN * maxRepN * (80 * entries.foldl (fun acc e => max acc e.1.graph.m) (maxRepN * maxRepN) + 90) +
        1500 ≤ baseLu + 50 * (fc * (sz + 1)) := by
      dsimp only [baseLu]
      wr_linarith only [hs, hmaxN, hmaxM, hmaxW, hsq_mono, hskip_mono, hpow_le, hmul_m]
    wr_linarith only [hstep1, hbase_le]
  unfold tableLookupCost
  have hm := Nat.mul_le_mul hlen hper_le
  have hassoc : gfNumRowsBound a d * (luPer * (sz + 1)) = gfNumRowsBound a d * luPer * (sz + 1) := by ring
  wr_linarith only [hm, hassoc]

/-- Total linear cost factor for `liftFolioTableCost gl entries_J eCap` over all entries of
`entries_J`. -/
def rmLiftCostConst (f : ℕ × ℕ → ℕ) (a d : ℕ) : ℕ :=
  let eB := rmModMaxBound f a d
  let K := a + d
  let maxRepN := max a eB
  let jScale := rmFullJScale f a d
  let tc := rmModTblCapConst a d
  let trC := 1 + K + jScale
  let eC := trC + tc
  let perEnt :=
    3 * rmSkipEncListsCost K + 17 * maxRowBufLen a d +
    (a + 3) * rmLiftPieceConst a d eB +
    600 * (K * K) + (295 + 50 * (maxRepN * maxRepN)) * (K * K) +
    700 * K + 1000 * eC + 1000 * trC + 1000 * jScale + 5000
  gfNumRowsBound a d * perEnt + 200

theorem liftFolioTableCost_le_const
    {G : Graph} (hG : G.IsValid)
    {M_1 : List ℕ} {R : Finset ℕ} (hM_len : M_1.length = G.n) (hM_set : Wram.markSet M_1 = (R : Set ℕ))
    {numC a d : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    (hNlt_a : ∀ c < numC, (N c).length < a)
    {f : ℕ × ℕ → ℕ} {H_rep : ℕ → Graph} {entries : ℕ → List (ConcreteRow × RowWitness)}
    (hH_simp : ∀ c < numC, (H_rep c).IsSimple)
    (hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n)
    (hH_le : ∀ c < numC, (H_rep c).n ≤ rmModMaxBound f a d)
    (hH_fol : ∀ c < numC,
      folio (H_rep c) (Finset.range (N c).length) d =
        folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d)
    (hH_tbl : ∀ c < numC,
      IsFolioTable (bucketPieceGraph G L N numC c) (List.range (N c).length) List.nodup_range d (entries c))
    (htbl_le : (tblDataPrefix entries numC).length ≤ rmModTblCapConst a d * (G.size + 1))
    {X_J : List ℕ} {hXJ_nd : X_J.Nodup} {entries_J : List (ConcreteRow × RowWitness)}
    (hXlen : X_J.length = a) :
    let gl := mkGlueLayoutOfCompModel hG hM_len hM_set hComp hNlt_a hH_simp hH_ge hH_le hH_fol hH_tbl htbl_le
    let eCap := (1 + (a + d) + gl.CG.J.m) + rmModTblCapConst a d * (G.size + 1)
    IsFolioTable gl.CG.J X_J hXJ_nd d entries_J →
      liftFolioTableCost gl entries_J eCap ≤ rmLiftCostConst f a d * (G.size + 1) := by
  intro gl eCap hTblJ
  wr_set S := G.size + 1
  wr_set eB := rmModMaxBound f a d
  wr_set K := a + d
  wr_set maxRepN := max a eB
  wr_set jScale := rmFullJScale f a d
  wr_set tc := rmModTblCapConst a d
  wr_set trC := 1 + K + jScale
  wr_set eC := trC + tc
  have hS_pos : 1 ≤ S := by dsimp only [S]; wr_omega
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hGn_le : G.n ≤ S := by dsimp only [S]; unfold Graph.size; wr_omega
  have hCR_n : (Wram.inducedGraph G M_1).n ≤ G.n := by
    simp only [Wram.inducedGraph, Wram.subGraph, Wram.subOrigV]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hCR_m : (Wram.inducedGraph G M_1).m ≤ G.m := by
    simp only [Wram.inducedGraph, Wram.subGraph, Graph.m, Wram.subEdges, List.length_map, Wram.subOrigE]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
  have hJn_le : gl.CG.J.n ≤ jScale * S := by
    have h1 := privOff_le_add_mul (H_rep := H_rep) (N := N) (base := (Wram.inducedGraph G M_1).n)
      (M := eB) (c := numC) hH_le
    have h2 : numC * eB ≤ G.n * eB := Nat.mul_le_mul_right eB hnumC_le
    have h3 : gl.CG.J.n = privOff H_rep N (Wram.inducedGraph G M_1).n numC := rfl
    have h4 : G.n + G.n * eB ≤ (1 + eB) * S := by
      have : (1 + eB) * S = S + eB * S := by ring
      have := Nat.mul_le_mul_left eB hGn_le
      have : G.n * eB = eB * G.n := Nat.mul_comm _ _
      wr_omega
    have h5 : 1 + eB ≤ jScale := by dsimp only [jScale, rmFullJScale, eB]; wr_omega
    exact le_trans (by wr_omega) (le_trans h4 (Nat.mul_le_mul_right S h5))
  have hJm_le : gl.CG.J.m ≤ jScale * S := by
    have h1 := compactEdgesPrefix_length_le (C_R := Wram.inducedGraph G M_1) (N := N)
      (embR := fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0)
      (H_rep := H_rep) (M := eB) (c := numC) (fun c hc => ⟨hH_simp c hc, hH_le c hc⟩)
    have h2 : numC * (eB * eB) ≤ G.n * (eB * eB) := Nat.mul_le_mul_right _ hnumC_le
    have h3 : gl.CG.J.m = (compactEdgesPrefix (Wram.inducedGraph G M_1) N
        (fun v => (embRListStep (Wram.inducedOrigV G M_1) G.n (Wram.inducedGraph G M_1).n).getD v 0)
        H_rep numC).length := rfl
    have hGm_le : G.m ≤ S := by dsimp only [S]; unfold Graph.size; wr_omega
    have h4 : G.m + G.n * (eB * eB) ≤ (1 + eB * eB) * S := by
      have : (1 + eB * eB) * S = S + (eB * eB) * S := by ring
      have := Nat.mul_le_mul_left (eB * eB) hGn_le
      have : G.n * (eB * eB) = (eB * eB) * G.n := Nat.mul_comm _ _
      wr_omega
    have h5 : 1 + eB * eB ≤ jScale := by dsimp only [jScale, rmFullJScale, eB]; wr_omega
    exact le_trans (by wr_omega) (le_trans h4 (Nat.mul_le_mul_right S h5))
  have htr_le : 1 + K + gl.CG.J.m ≤ trC * S := by
    have h1 : 1 + K ≤ (1 + K) * S := Nat.le_mul_of_pos_right _ hS_pos
    have h2 : trC * S = (1 + K) * S + jScale * S := by dsimp only [trC]; ring
    wr_omega
  have heCap_le : eCap ≤ eC * S := by
    have h2 : eC * S = trC * S + tc * S := by dsimp only [eC]; ring
    dsimp only [eCap, tc, S] at *; wr_omega
  -- Bound the sum of `liftOnePieceCostBound gl 0 0 i + 60` across all `numC` pieces
  have hpiece_i : ∀ i < numC,
      liftOnePieceCostBound gl 0 0 i + 60 ≤
        rmLiftPieceConst a d eB * ((bucketPieceGraph G L N numC i).size + 1) := by
    intro i hi
    wr_set Pi := bucketPieceGraph G L N numC i
    have hsi : (N i).length ≤ a := Nat.le_of_lt (hNlt_a i hi)
    have hni : (H_rep i).n ≤ maxRepN := le_trans (hH_le i hi) (le_max_right a eB)
    have hports_len : (gl.portsFn i).length = (N i).length := by
      simp [gl, mkGlueLayoutOfCompModel, GlueLayout.portsFn, hi, concreteGlueOfCompact]
    have hrepN_get : gl.repN.getD i 0 = (H_rep i).n := by
      have := gl.repN_eq ⟨i, hi⟩
      simpa [gl, mkGlueLayoutOfCompModel, concreteGlueOfCompact] using this
    have htbl_len : (gl.tblFn i).length ≤ folioTableEncConst a d * (Pi.size + 1) := by
      have h1 : gl.tblFn i = encodeFolioTable (entries i) := by
        simp [gl, mkGlueLayoutOfCompModel, GlueLayout.tblFn, hi]
      rw [h1]
      exact le_trans (encodeFolioTable_length_le_bound (by rw [List.length_range]; exact hsi) (hH_tbl i hi))
        (folioTableEncBound_le_const a d Pi.size)
    have hlu := tableLookupCost_le_piece a d eB Pi.size Pi hsi rfl (hH_tbl i hi)
    have hlu_eq : liftOnePieceP2LookupCost gl (maxLocalRow gl.maxRepN) i =
        tableLookupCost (N i).length (maxLocalRow maxRepN) (entries i) + 120 := by
      unfold liftOnePieceP2LookupCost
      have hic : i < gl.c := hi
      have hplen : (gl.CG.ports ⟨i, hic⟩).length = (N i).length := by
        simp [gl, mkGlueLayoutOfCompModel, concreteGlueOfCompact]
      simp only [hic, ↓reduceDIte, hplen]
      rfl
    unfold liftOnePieceCostBound liftOnePieceP1Cost liftOnePieceP1PrepCost liftOnePieceP1FillBrCost
      fillBrOfLocCost liftOnePieceP1ExtPairsCost extractLocalEdgePairsCost extractLocalJoinPairsCost
      liftOnePieceP1RunExtCost extractLocalRowDecompCost liftOnePieceP2BrTrCost
      liftOnePieceP2JoinsCost applyLocalJoinsCost
    rw [hports_len, hrepN_get, hlu_eq]
    have hmaxRep_eq : gl.maxRepN = maxRepN := rfl
    rw [hmaxRep_eq]
    have hni2 : (H_rep i).n * (H_rep i).n ≤ maxRepN * maxRepN := Nat.mul_le_mul hni hni
    have hni3 : (H_rep i).n * (H_rep i).n * (H_rep i).n ≤ maxRepN * maxRepN * maxRepN :=
      Nat.mul_le_mul hni2 hni
    have hnia : (H_rep i).n * (N i).length ≤ maxRepN * a := Nat.mul_le_mul hni hsi
    have hbrtr : (pushVertPairCost + pushPairCost + 240) * (gl.tblFn i).length ≤
        (pushVertPairCost + pushPairCost + 240) * (folioTableEncConst a d * (Pi.size + 1)) :=
      Nat.mul_le_mul_left _ htbl_len
    wr_set Cfix := 120 * (maxRepN * maxRepN * maxRepN) + 120 * (maxRepN * maxRepN) +
      120 * maxRepN * a + 300 * maxRepN + 120 * a + 2 * rmSkipEncListsCost maxRepN + 2500
    have hCfix_le : Cfix ≤ Cfix * (Pi.size + 1) := Nat.le_mul_of_pos_right Cfix (Nat.succ_pos _)
    wr_set luPer :=
      (20 * (max maxRepN (a + d) * max maxRepN (a + d)) + 80 * (max maxRepN (a + d) * max maxRepN (a + d)) + 100) * 2 +
      (20 * a + 50 * (max maxRepN (a + d) + a + 2) + 60 * max maxRepN (a + d) + 100) * 2 +
      20 * maxRepN + maxRepN ^ maxRepN * (isRowIsoPermCost a maxRepN + gfOdomNextCost maxRepN + 50) +
      3 * rmSkipEncListsCost (max maxRepN (a + d)) +
      2 * indexEncListsCost maxRepN + 50 * folioTableEncConst a d + 120 * maxRepN +
      maxRepN * maxRepN * (80 * (max maxRepN (a + d) * max maxRepN (a + d)) + 90) + 1500
    have hlu' : tableLookupCost (N i).length (maxLocalRow maxRepN) (entries i) ≤
        gfNumRowsBound a d * luPer * (Pi.size + 1) + 200 := hlu
    have hdist : rmLiftPieceConst a d eB * (Pi.size + 1) =
        Cfix * (Pi.size + 1) +
        (pushVertPairCost + pushPairCost + 240) * (folioTableEncConst a d * (Pi.size + 1)) +
        gfNumRowsBound a d * luPer * (Pi.size + 1) := by
      unfold rmLiftPieceConst; dsimp only [Cfix, luPer, maxRepN]; ring
    have h120_a : 120 * (H_rep i).n * (N i).length ≤ 120 * maxRepN * a := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 120 hnia
    rw [hdist]
    have hCfix_body : 45 * (H_rep i).n + 40 + 60 + (55 * 0 + 45 + (65 * 0 + 45) + 80) + 60 +
        (120 * ((H_rep i).n * (H_rep i).n * (H_rep i).n) + 120 * ((H_rep i).n * (H_rep i).n) +
          120 * (H_rep i).n * (N i).length + 250 * (H_rep i).n + 120 * (N i).length + 80 * 0 + 120 * 0 + 600 + 100) +
        100 + 120 + 200 + 2 * rmSkipEncListsCost maxRepN + 260 + (0 * (findEdgeIdxCost (maxRepN * maxRepN) + 70) + 50 + 80) +
        250 + 60 ≤ Cfix := by
      have h0 : 0 * (findEdgeIdxCost (maxRepN * maxRepN) + 70) = 0 := Nat.zero_mul _
      rw [h0]; dsimp only [Cfix]
      wr_linarith only [hni, hsi, hni2, hni3, h120_a]
    wr_linarith only [hCfix_body, hCfix_le, hbrtr, hlu']
  have hsum_pieces : ((List.range gl.c).map fun i => liftOnePieceCostBound gl 0 0 i + 60).sum ≤
      (a + 3) * rmLiftPieceConst a d eB * S := by
    have haux : ∀ l : List ℕ, (∀ i ∈ l, i < numC) →
        (l.map fun i => liftOnePieceCostBound gl 0 0 i + 60).sum ≤
          rmLiftPieceConst a d eB * (l.map fun i => (bucketPieceGraph G L N numC i).size + 1).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hall
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add]
        have hx := hpiece_i x (hall x List.mem_cons_self)
        have hxs := ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
        wr_linarith only [hx, hxs]
    have h1 := haux (List.range numC) (fun i hi => List.mem_range.mp hi)
    have h2 : rmLiftPieceConst a d eB * ((List.range numC).map fun i => (bucketPieceGraph G L N numC i).size + 1).sum ≤
        rmLiftPieceConst a d eB * ((a + 3) * S) :=
      Nat.mul_le_mul_left (rmLiftPieceConst a d eB) (pieceSizes_sum_le_compact hG hComp hNlt_a).2
    have h3 : rmLiftPieceConst a d eB * ((a + 3) * S) = (a + 3) * rmLiftPieceConst a d eB * S := by ring
    change ((List.range numC).map _).sum ≤ _
    wr_linarith only [h1, h2, h3]
  -- Bound each entry's `liftOneTableEntryCost gl e.1 e.2 eCap + 50`
  wr_set perEnt :=
    3 * rmSkipEncListsCost K + 17 * maxRowBufLen a d +
    (a + 3) * rmLiftPieceConst a d eB +
    600 * (K * K) + (295 + 50 * (maxRepN * maxRepN)) * (K * K) +
    700 * K + 1000 * eC + 1000 * trC + 1000 * jScale + 5000
  have hent_le : ∀ e ∈ entries_J, liftOneTableEntryCost gl e.1 e.2 eCap + 50 ≤ perEnt * S := by
    intro e he
    obtain ⟨hR, hdet, hW⟩ := hTblJ.1 e he
    rw [hXlen] at hR
    have hn := concreteRow_n_le hR hdet
    have hm := concreteRow_m_le hR hdet
    have hencR := concreteRow_encode_length_le hR hdet
    have hWenc := rowWitness_encode_length_le hR hdet hW
    have hbr_le : (encLists e.2.branches).length ≤ 1 + K + gl.CG.J.n := by
      have hfm : ∀ ls : List (List ℕ), (ls.flatMap encList).length = ls.length + (ls.map List.length).sum := by
        intro ls; induction ls with | nil => simp | cons l t ih => simp [encList, ih]; wr_omega
      have hWbr : (encLists e.2.branches).length ≤ e.2.encode.length := by
        simp [RowWitness.encode]
      -- tighter: from `hW`, branches sum ≤ J.n
      have hsum_br : (e.2.branches.map List.length).sum ≤ gl.CG.J.n := by
        have hdisj : ∀ k ≤ e.1.graph.n,
            ((List.range k).map fun u => (e.2.branches.getD u []).length).sum =
            ((Finset.range k).biUnion fun u => (e.2.branches.getD u []).toFinset).card := by
          intro k hk; induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
              ih (by wr_omega), Finset.range_add_one, Finset.biUnion_insert, Finset.card_union_of_disjoint,
              List.toFinset_card_of_nodup (hW.2.2.2.1 k (by wr_omega)).1]
            · wr_omega
            · rw [Finset.disjoint_biUnion_right]
              intro u hu; exact hW.2.2.2.2.1 k (by wr_omega) u (by have := Finset.mem_range.mp hu; wr_omega)
                (by have := Finset.mem_range.mp hu; wr_omega)
        have hsub : ((Finset.range e.1.graph.n).biUnion fun u => (e.2.branches.getD u []).toFinset) ⊆
            Finset.range gl.CG.J.n := by
          intro v hv
          obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hv
          exact Finset.mem_range.mpr ((hW.2.2.2.1 u (Finset.mem_range.mp hu)).2.1 v hvu)
        have hcard := Finset.card_le_card hsub; rw [Finset.card_range] at hcard
        have hmap : e.2.branches.map List.length =
            (List.range e.1.graph.n).map fun u => (e.2.branches.getD u []).length := by
          apply List.ext_getElem (by simp [hW.1])
          intro u hu _
          have hu' : u < e.2.branches.length := by simpa using hu
          simp only [List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ hu']
        rw [hmap, hdisj e.1.graph.n le_rfl]; exact hcard
      unfold encLists; rw [List.length_cons, hfm, hW.1]; wr_omega
    have htr_e_le : (encLists e.2.branchTrees).length ≤ 1 + K + gl.CG.J.m := by
      have hfm : ∀ ls : List (List ℕ), (ls.flatMap encList).length = ls.length + (ls.map List.length).sum := by
        intro ls; induction ls with | nil => simp | cons l t ih => simp [encList, ih]; wr_omega
      have hsum_tr : (e.2.branchTrees.map List.length).sum ≤ gl.CG.J.m := by
        have htr_disj : ∀ u < e.1.graph.n, ∀ v < e.1.graph.n, u ≠ v →
            Disjoint (e.2.branchTrees.getD u []).toFinset (e.2.branchTrees.getD v []).toFinset := by
          intro u hu v hv huv; rw [Finset.disjoint_left]; intro eid he1 he2
          exact Finset.disjoint_left.mp (hW.2.2.2.2.1 u hu v hv huv)
            ((hW.2.2.2.1 u hu).2.2.2.2.1 eid (List.mem_toFinset.mp he1)).2.1
            ((hW.2.2.2.1 v hv).2.2.2.2.1 eid (List.mem_toFinset.mp he2)).2.1
        have hdisj : ∀ k ≤ e.1.graph.n,
            ((List.range k).map fun u => (e.2.branchTrees.getD u []).length).sum =
            ((Finset.range k).biUnion fun u => (e.2.branchTrees.getD u []).toFinset).card := by
          intro k hk; induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
              ih (by wr_omega), Finset.range_add_one, Finset.biUnion_insert, Finset.card_union_of_disjoint,
              List.toFinset_card_of_nodup (hW.2.2.2.1 k (by wr_omega)).2.2.2.1]
            · wr_omega
            · rw [Finset.disjoint_biUnion_right]
              intro u hu; exact htr_disj k (by wr_omega) u (by have := Finset.mem_range.mp hu; wr_omega)
                (by have := Finset.mem_range.mp hu; wr_omega)
        have hsub : ((Finset.range e.1.graph.n).biUnion fun u => (e.2.branchTrees.getD u []).toFinset) ⊆
            Finset.range gl.CG.J.m := by
          intro eid heid
          obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp heid
          exact Finset.mem_range.mpr ((hW.2.2.2.1 u (Finset.mem_range.mp hu)).2.2.2.2.1 eid (List.mem_toFinset.mp heu)).1
        have hcard := Finset.card_le_card hsub; rw [Finset.card_range] at hcard
        have hmap : e.2.branchTrees.map List.length =
            (List.range e.1.graph.n).map fun u => (e.2.branchTrees.getD u []).length := by
          apply List.ext_getElem (by simp [hW.2.1])
          intro u hu _
          have hu' : u < e.2.branchTrees.length := by simpa using hu
          simp only [List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ hu']
        rw [hmap, hdisj e.1.graph.n le_rfl]; exact hcard
      unfold encLists; rw [List.length_cons, hfm, hW.2.1]; wr_omega
    have hbr_le_S : (encLists e.2.branches).length ≤ trC * S := by
      have h1 : 1 + K ≤ (1 + K) * S := Nat.le_mul_of_pos_right _ hS_pos
      have h2 : trC * S = (1 + K) * S + jScale * S := by dsimp only [trC]; ring
      wr_omega
    have htr_le_S : (encLists e.2.branchTrees).length ≤ trC * S := le_trans htr_e_le htr_le
    have hskip_le : rmSkipEncListsCost e.1.graph.n ≤ rmSkipEncListsCost K := by
      unfold rmSkipEncListsCost; wr_omega
    have hjn_mul : (295 + 50 * (maxRepN * maxRepN)) * e.1.graph.m ≤
        (295 + 50 * (maxRepN * maxRepN)) * (K * K) := Nat.mul_le_mul_left _ hm
    unfold liftOneTableEntryCost liftOneWitnessCost liftOneWitnessP1WrapCost liftWitnessPhase1Cost
      liftPhase1ScanCost liftPhase1InitCost scanAllBranchVertsCost scanAllBranchTreesCost
      scanJoinEdgesCost buildCSRFromBlockCost WordRAM.Std.adjBuildCost
      liftOneWitnessP2WrapCost liftWitnessPhase2EmitCost emitTrimmedWitnessCost
      emitEncListsFromCSRCost emitTrimmedTreesCost markUsedCost pushPairCost pushVertPairCost
    change 3 * rmSkipEncListsCost e.1.graph.n + (17 * e.1.encode.length + 10) +
      ((14 * gl.CG.J.n + 14 * G.n + 14 * numC + 80 +
        ((max (50 + 45) 60 + 130) * (encLists e.2.branches).length + 80) +
        ((60 + 50 + 140) * (encLists e.2.branchTrees).length + 80) +
        (e.2.joinEdges.length * (60 + 50 + 65) + 120) + 100 +
        (15 * (numC + 1 + (encLists e.2.branchTrees).length) +
          (94 * (encLists e.2.branchTrees).length + 30 * numC + 120) + 40) +
        (15 * (numC + 1 + e.1.graph.m) + (94 * e.1.graph.m + 30 * numC + 120) + 40) + 100 + 120) +
       (((List.range numC).map fun i => liftOnePieceCostBound gl 0 0 i + 60).sum +
        135 * (encLists e.2.branchTrees).length +
        (295 + 50 * (maxRepN * maxRepN)) * e.1.graph.m + 60 +
        ((15 * (e.1.graph.n + 1 + G.n) + (94 * G.n + 30 * e.1.graph.n + 120) + 40) +
         (15 * (e.1.graph.n + 1 + eCap) + (94 * eCap + 30 * e.1.graph.n + 120) + 40) +
         14 * G.n +
         ((70 * e.1.graph.n + 35 * G.n + 60) + (480 * e.1.graph.n + 400 * G.n + 500 * eCap + 80) +
          20 * e.1.graph.m + 80) + 100) + 300) + 80) + 220 + 50 ≤ perEnt * S
    rw [hW.2.2.1]
    wr_set Cfix := 3 * rmSkipEncListsCost K + 17 * maxRowBufLen a d +
      600 * (K * K) + (295 + 50 * (maxRepN * maxRepN)) * (K * K) + 700 * K + 3000
    have hCfix_def : Cfix = 3 * rmSkipEncListsCost K + 17 * maxRowBufLen a d +
        600 * (K * K) + (295 + 50 * (maxRepN * maxRepN)) * (K * K) + 700 * K + 3000 := rfl
    have hCfix_le : Cfix ≤ Cfix * S := Nat.le_mul_of_pos_right Cfix hS_pos
    have hper_eq : perEnt * S = Cfix * S + (a + 3) * rmLiftPieceConst a d eB * S +
        1000 * (eC * S) + 1000 * (trC * S) + 1000 * (jScale * S) + 2000 * S := by
      dsimp only [perEnt, Cfix]; ring
    rw [hper_eq]
    have hmax_c : max (50 + 45) 60 = 95 := by decide
    rw [hmax_c]
    change ((List.range numC).map fun i => liftOnePieceCostBound gl 0 0 i + 60).sum ≤
      (a + 3) * rmLiftPieceConst a d eB * S at hsum_pieces
    have hK_def : K = a + d := rfl
    rw [← hK_def] at hn hm
    wr_linarith only [hCfix_def, hCfix_le, hsum_pieces, hJn_le, hGn_le, hnumC_le,
      hbr_le_S, htr_le_S, heCap_le, hn, hm, hencR, hskip_le, hjn_mul, hS_pos]
  have hlen : entries_J.length ≤ gfNumRowsBound a d := by
    have h1 := isFolioTable_length_le hTblJ
    rw [hXlen] at h1
    exact le_trans h1 (allCanonicalRowSpecs_length_le_bound a d)
  have hsum : ∀ ls : List (ConcreteRow × RowWitness),
      (∀ e ∈ ls, liftOneTableEntryCost gl e.1 e.2 eCap + 50 ≤ perEnt * S) →
      (ls.map fun e => liftOneTableEntryCost gl e.1 e.2 eCap + 50).sum ≤ ls.length * (perEnt * S) := by
    intro ls; induction ls with
    | nil => intro _; simp
    | cons e t ih =>
      intro hall
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hall e List.mem_cons_self
      have h2 := ih (fun x hx => hall x (List.mem_cons_of_mem e hx))
      have h3 : (t.length + 1) * (perEnt * S) = t.length * (perEnt * S) + perEnt * S := by ring
      wr_omega
  have h1 := hsum entries_J hent_le
  have h2 := Nat.mul_le_mul_right (perEnt * S) hlen
  unfold liftFolioTableCost rmLiftCostConst
  have h3 : (gfNumRowsBound a d * perEnt + 200) * S = gfNumRowsBound a d * (perEnt * S) + 200 * S := by ring
  dsimp only [perEnt, eB, K, maxRepN, jScale, tc, trC, eC] at h1 h2 h3 ⊢
  wr_omega

/-- Closed-form computable upper bound on `rmModRealSpaceBase a d eB`. -/
def rmModRealSpaceBound (a d eB : ℕ) : ℕ :=
  (Finset.range a).sup fun s => realizeSpaceBound s d eB

theorem rmModRealSpaceBase_le_bound (a d eB : ℕ) :
    rmModRealSpaceBase a d eB ≤ rmModRealSpaceBound a d eB := by
  unfold rmModRealSpaceBase rmModRealSpaceBound
  refine Finset.sup_le fun s hs => ?_
  have h1 := realizeFromSrcSpace_le_bound s d eB 0
  have h2 : realizeSpaceBound s d eB ≤ (Finset.range a).sup (fun i => realizeSpaceBound i d eB) :=
    Finset.le_sup (f := fun i => realizeSpaceBound i d eB) hs
  wr_omega

/-- Closed-form computable upper bound on `rmModRealCostBase a d eB`. -/
def rmModRealCostBound (a d eB : ℕ) : ℕ :=
  (Finset.range a).sup fun s => realizeCostBound s d eB + 500

theorem rmModRealCostBase_le_bound (a d eB : ℕ) :
    rmModRealCostBase a d eB ≤ rmModRealCostBound a d eB := by
  unfold rmModRealCostBase rmModRealCostBound
  refine Finset.sup_le fun s hs => ?_
  have h1 : gfGenRowTableCost s d + (17 * (s * s) + 10) + 10 + initXIdxCost s + 45 + 90 +
      extractFolioVecCostBound s d + findRealizingGraphBumpCost s d eB + 500 ≤
      realizeCostBound s d eB + 500 := by
    have hext := extractFolioVecCostBound_le_poly s d
    have hf := findRealizingGraphBumpCost_le_poly s d eB
    unfold realizeCostBound
    wr_omega
  exact le_trans h1 (Finset.le_sup (f := fun i => realizeCostBound i d eB + 500) hs)

/-- Unified local linear constant (per `G.size + 1`) for model mode of Lemma 14.1 at `(a, d)`. -/
def rmFullLocalLinConst (f C_gf : ℕ × ℕ → ℕ) (T_eb T_tc tLb : ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  let a := p.1; let d := p.2
  let eB := rmModMaxBound f a d
  let hMax := rmFullHMax f a d
  let jScale := rmFullJScale f a d
  let tc := rmModTblCapConst a d
  T_eb (Nat.pair a d) + T_tc (Nat.pair a d) + tLb a +
  jScale * (rmCliqueSpaceConst C_gf a d hMax + rmCliqueCostConst C_gf a d hMax hMax) +
  rmLiftOutConst a d + rmLiftWorkConst f a d + rmLiftCostConst f a d +
  rmModRealSpaceBound a d eB + rmModRealCostBound a d eB +
  30 * tc +
  300 * (eB * eB) + 300 * eB + 200 * (hMax * hMax) + 200 * hMax +
  gfNumRowsBound a d + 2 ^ ((a + d) * (a + d)) + gfRowTblBound a d + maxRowBufLen a d +
  500 * ((a + d) * (a + d)) + 500 * (a + d) + 50000

/-! ### Computability of `rmFullLocalLinConst` -/

private lemma comp_add {α : Type} [Primcodable α] {g₁ g₂ : α → ℕ}
    (h₁ : Computable g₁) (h₂ : Computable g₂) : Computable (fun x => g₁ x + g₂ x) :=
  Primrec.nat_add.to_comp.comp h₁ h₂

private lemma comp_mul {α : Type} [Primcodable α] {g₁ g₂ : α → ℕ}
    (h₁ : Computable g₁) (h₂ : Computable g₂) : Computable (fun x => g₁ x * g₂ x) :=
  Primrec.nat_mul.to_comp.comp h₁ h₂

private lemma comp_max {α : Type} [Primcodable α] {g₁ g₂ : α → ℕ}
    (h₁ : Computable g₁) (h₂ : Computable g₂) : Computable (fun x => max (g₁ x) (g₂ x)) := by
  have heq : (fun x => max (g₁ x) (g₂ x)) = fun x => g₁ x + (g₂ x - g₁ x) := by funext x; wr_omega
  rw [heq]; exact comp_add h₁ (Primrec.nat_sub.to_comp.comp h₂ h₁)

private lemma comp_pow {α : Type} [Primcodable α] {g₁ g₂ : α → ℕ}
    (h₁ : Computable g₁) (h₂ : Computable g₂) : Computable (fun x => g₁ x ^ g₂ x) :=
  primrec_nat_pow.to_comp.comp h₁ h₂

private lemma comp_maxRowBufLen : Computable (fun p : ℕ × ℕ => maxRowBufLen p.1 p.2) := by
  have had := comp_add Computable.fst Computable.snd
  have had2 := comp_mul had had
  refine (comp_add (comp_add (comp_add (comp_add (Computable.const 2) (comp_mul (Computable.const 2) had2))
    (Computable.const 1)) (comp_mul (Computable.const 2) had)) Computable.fst).of_eq fun p => ?_
  unfold maxRowBufLen; ring

private lemma comp_skipEncListsCost {α : Type} [Primcodable α] {g : α → ℕ} (hg : Computable g) :
    Computable (fun x => rmSkipEncListsCost (g x)) := by
  unfold rmSkipEncListsCost
  exact comp_add (comp_mul (Computable.const 35) hg) (Computable.const 60)

private lemma comp_indexEncListsCost {α : Type} [Primcodable α] {g : α → ℕ} (hg : Computable g) :
    Computable (fun x => indexEncListsCost (g x)) := by
  unfold indexEncListsCost
  exact comp_add (comp_mul (Computable.const 40) hg) (Computable.const 60)

private lemma comp_isRowIsoPermCost {α : Type} [Primcodable α] {g₁ g₂ : α → ℕ}
    (h₁ : Computable g₁) (h₂ : Computable g₂) :
    Computable (fun x => isRowIsoPermCost (g₁ x) (g₂ x)) := by
  unfold isRowIsoPermCost
  exact comp_add (comp_add (comp_add (comp_mul (Computable.const 160) (comp_mul h₂ h₂))
    (comp_mul (Computable.const 80) h₂))
    (comp_mul (Computable.const 60) h₁)) (Computable.const 150)

private lemma comp_gfOdomNextCost {α : Type} [Primcodable α] {g : α → ℕ} (hg : Computable g) :
    Computable (fun x => gfOdomNextCost (g x)) := by
  unfold gfOdomNextCost
  exact comp_add (comp_mul (Computable.const 70) hg) (Computable.const 70)

private lemma comp_rowIsoScratch {α : Type} [Primcodable α] {g₁ g₂ : α → ℕ}
    (h₁ : Computable g₁) (h₂ : Computable g₂) :
    Computable (fun x => rowIsoScratch (g₁ x) (g₂ x)) := by
  unfold rowIsoScratch
  have h2sq := comp_mul h₂ h₂
  exact comp_add (comp_add (comp_add h2sq h2sq) h₁) h₁

private lemma comp_tableLookupScratch {α : Type} [Primcodable α] {g₁ g₂ : α → ℕ}
    (h₁ : Computable g₁) (h₂ : Computable g₂) :
    Computable (fun x => tableLookupScratch (g₁ x) (g₂ x)) := by
  unfold tableLookupScratch
  exact comp_add (comp_add (comp_rowIsoScratch h₁ h₂) h₂) (comp_add h₂ h₂)

private lemma comp_gfRowGenScratch : Computable (fun p : ℕ × ℕ => gfRowGenScratch p.1 p.2) := by
  have had := comp_add Computable.fst Computable.snd
  have had2 := comp_mul had had
  refine (comp_add (comp_add (comp_add (comp_mul (Computable.const 3) had2)
    (comp_mul (Computable.const 2) had)) Computable.fst) (Computable.const 4)).of_eq fun p => ?_
  unfold gfRowGenScratch; dsimp only; ring

private lemma comp_gfGenRowTableCost : Computable (fun p : ℕ × ℕ => gfGenRowTableCost p.1 p.2) :=
  primrec_gfGenRowTableCost.to_comp

private lemma comp_rmCliqueSpaceConst {C_gf : ℕ × ℕ → ℕ} {hMax : ℕ × ℕ → ℕ}
    (hCgf : Computable C_gf) (hhMax : Computable hMax) :
    Computable (fun p : ℕ × ℕ => rmCliqueSpaceConst C_gf p.1 p.2 (hMax p)) := by
  unfold rmCliqueSpaceConst
  have had := comp_add Computable.fst Computable.snd
  have had2 := comp_mul had had
  have hrowCap := comp_add (comp_add (comp_add (comp_add (Computable.const 2)
    (comp_mul (Computable.const 2) had2)) (Computable.const 1)) (comp_mul (Computable.const 2) had)) Computable.fst
  have hlblCap := comp_add (comp_add (Computable.const 1) (comp_mul (Computable.const 2) had)) Computable.fst
  have h1 := comp_add (comp_mul hhMax hhMax) hhMax
  have h2 := comp_add (comp_add h1 (comp_mul (Computable.const 2) hCgf)) comp_gfRowGenScratch
  have h3 := comp_add (comp_add h2 primrec_gfRowTblBound.to_comp) hrowCap
  have h4 := comp_add (comp_add h3 hlblCap) (comp_rowIsoScratch Computable.fst had)
  have h5 := comp_add (comp_add h4 had) (comp_mul primrec_gfNumRowsBound.to_comp hrowCap)
  refine (comp_add h5 (Computable.const 30)).of_eq fun p => ?_
  dsimp only; ring

private lemma comp_rmCliqueCostConst {C_gf : ℕ × ℕ → ℕ} {hMax : ℕ × ℕ → ℕ}
    (hCgf : Computable C_gf) (hhMax : Computable hMax) :
    Computable (fun p : ℕ × ℕ => rmCliqueCostConst C_gf p.1 p.2 (hMax p) (hMax p)) := by
  unfold rmCliqueCostConst
  have had := comp_add Computable.fst Computable.snd
  have had2 := comp_mul had had
  have hnr := primrec_gfNumRowsBound.to_comp
  have hrowCap := comp_add (comp_add (comp_add (comp_add (Computable.const 2)
    (comp_mul (Computable.const 2) had2)) (Computable.const 1)) (comp_mul (Computable.const 2) had)) Computable.fst
  have hper1 := comp_mul (comp_add (comp_add (comp_mul (Computable.const 20) had2)
    (comp_mul (Computable.const 80) had2)) (Computable.const 100)) (Computable.const 2)
  have hper2 := comp_mul (comp_add (comp_add (comp_add (comp_mul (Computable.const 20) Computable.fst)
    (comp_mul (Computable.const 50) (comp_add (comp_add had Computable.fst) (Computable.const 2))))
    (comp_mul (Computable.const 60) had)) (Computable.const 100)) (Computable.const 2)
  have hper3 := comp_mul (comp_pow had had)
    (comp_add (comp_add (comp_isRowIsoPermCost Computable.fst had) (comp_gfOdomNextCost had)) (Computable.const 50))
  have hper := comp_add (comp_add (comp_add (comp_add (comp_add hper1 hper2)
    (comp_mul (Computable.const 20) had)) hper3)
    (comp_mul (Computable.const 3) (comp_skipEncListsCost had))) (Computable.const 500)
  have hinner := comp_add (comp_add (comp_add (comp_add (comp_mul hnr hper)
    (comp_mul (Computable.const 3) (comp_skipEncListsCost had)))
    (comp_mul (Computable.const 115) had2)) (comp_mul (Computable.const 40) hrowCap)) (Computable.const 600)
  have htop1 := comp_add (comp_add (comp_add (comp_mul (Computable.const 60) (comp_mul hhMax hhMax))
    (comp_mul (Computable.const 260) hhMax)) (comp_mul (Computable.const 80) hhMax))
    (comp_mul (Computable.const 60) Computable.fst)
  have htop2 := comp_add (comp_add (comp_add htop1 (comp_mul (Computable.const 261) hCgf))
    comp_gfGenRowTableCost) (comp_mul hnr hinner)
  refine (comp_add htop2 (Computable.const 2000)).of_eq fun p => ?_
  dsimp only; ring

private lemma comp_rmLiftOutConst : Computable (fun p : ℕ × ℕ => rmLiftOutConst p.1 p.2) := by
  unfold rmLiftOutConst
  have had := comp_add Computable.fst Computable.snd
  have had2 := comp_mul had had
  exact comp_add (Computable.const 1) (comp_mul primrec_gfNumRowsBound.to_comp
    (comp_add (comp_add (comp_add comp_maxRowBufLen (comp_mul (Computable.const 2) had)) had2) (Computable.const 6)))

private lemma comp_rmLiftWorkConst {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : ℕ × ℕ => rmLiftWorkConst f p.1 p.2) := by
  unfold rmLiftWorkConst
  have hM := computable_rmModMaxBound hf
  have had := comp_add Computable.fst Computable.snd
  have had2 := comp_mul had had
  have hmaxRepN := comp_max Computable.fst hM
  have hjS := computable_rmFullJScale hf
  have htc := computable_rmModTblCapConst
  have htrC := comp_add (comp_add (Computable.const 1) had) hjS
  have heC := comp_add htrC htc
  have h1 := comp_add (comp_add (comp_add (comp_add hjS (Computable.const 20))
    (comp_mul (Computable.const 12) heC)) (comp_mul (Computable.const 10) htrC))
    (comp_add (comp_mul (Computable.const 8) had2) (comp_mul (Computable.const 6) had))
  have h2 := comp_add (comp_add (comp_add h1
    (comp_mul (Computable.const 6) (comp_mul hmaxRepN hmaxRepN)))
    (comp_mul (Computable.const 20) hmaxRepN)) (comp_mul (Computable.const 10) Computable.fst)
  have h3 := comp_add (comp_add (comp_add h2 (comp_tableLookupScratch Computable.fst hmaxRepN)) htc)
    (Computable.const 100)
  exact h3.of_eq fun p => by dsimp only; ring

private lemma comp_rmLiftPieceConst {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : ℕ × ℕ => rmLiftPieceConst p.1 p.2 (rmModMaxBound f p.1 p.2)) := by
  unfold rmLiftPieceConst
  have hM := computable_rmModMaxBound hf
  have had := comp_add Computable.fst Computable.snd
  have hmaxRepN := comp_max Computable.fst hM
  have hMx := comp_max hmaxRepN had
  have hMx2 := comp_mul hMx hMx
  have hmr2 := comp_mul hmaxRepN hmaxRepN
  have hmr3 := comp_mul hmr2 hmaxRepN
  have hnr := primrec_gfNumRowsBound.to_comp
  have hfc := computable_folioTableEncConst
  have hlu1 := comp_mul (comp_add (comp_add (comp_mul (Computable.const 20) hMx2)
    (comp_mul (Computable.const 80) hMx2)) (Computable.const 100)) (Computable.const 2)
  have hlu2 := comp_mul (comp_add (comp_add (comp_add (comp_mul (Computable.const 20) Computable.fst)
    (comp_mul (Computable.const 50) (comp_add (comp_add hMx Computable.fst) (Computable.const 2))))
    (comp_mul (Computable.const 60) hMx)) (Computable.const 100)) (Computable.const 2)
  have hlu3 := comp_mul (comp_pow hmaxRepN hmaxRepN)
    (comp_add (comp_add (comp_isRowIsoPermCost Computable.fst hmaxRepN) (comp_gfOdomNextCost hmaxRepN))
      (Computable.const 50))
  have hlu4 := comp_add (comp_add (comp_add (comp_add (comp_add hlu1 hlu2)
    (comp_mul (Computable.const 20) hmaxRepN)) hlu3)
    (comp_mul (Computable.const 3) (comp_skipEncListsCost hMx)))
    (comp_add (comp_add (comp_add (comp_mul (Computable.const 2) (comp_indexEncListsCost hmaxRepN))
      (comp_mul (Computable.const 50) hfc)) (comp_mul (Computable.const 120) hmaxRepN))
      (comp_add (comp_mul hmr2 (comp_add (comp_mul (Computable.const 80) hMx2) (Computable.const 90)))
        (Computable.const 1500)))
  have htop1 := comp_add (comp_add (comp_add (comp_mul (Computable.const 120) hmr3)
    (comp_mul (Computable.const 120) hmr2)) (comp_mul (comp_mul (Computable.const 120) hmaxRepN) Computable.fst))
    (comp_add (comp_mul (Computable.const 300) hmaxRepN) (comp_mul (Computable.const 120) Computable.fst))
  have htop2 := comp_add (comp_add (comp_add htop1 (comp_mul (Computable.const 2) (comp_skipEncListsCost hmaxRepN)))
    (comp_mul (Computable.const (pushVertPairCost + pushPairCost + 240)) hfc))
    (comp_add (comp_mul hnr hlu4) (Computable.const 2500))
  exact htop2.of_eq fun p => by dsimp only; ring

private lemma comp_rmLiftCostConst {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : ℕ × ℕ => rmLiftCostConst f p.1 p.2) := by
  unfold rmLiftCostConst
  have hM := computable_rmModMaxBound hf
  have had := comp_add Computable.fst Computable.snd
  have had2 := comp_mul had had
  have hmaxRepN := comp_max Computable.fst hM
  have hmr2 := comp_mul hmaxRepN hmaxRepN
  have hjS := computable_rmFullJScale hf
  have htc := computable_rmModTblCapConst
  have htrC := comp_add (comp_add (Computable.const 1) had) hjS
  have heC := comp_add htrC htc
  have hp1 := comp_add (comp_add (comp_mul (Computable.const 3) (comp_skipEncListsCost had))
    (comp_mul (Computable.const 17) comp_maxRowBufLen))
    (comp_mul (comp_add Computable.fst (Computable.const 3)) (comp_rmLiftPieceConst hf))
  have hp2 := comp_add (comp_add hp1 (comp_mul (Computable.const 600) had2))
    (comp_mul (comp_add (Computable.const 295) (comp_mul (Computable.const 50) hmr2)) had2)
  have hp3 := comp_add (comp_add (comp_add (comp_add (comp_add hp2 (comp_mul (Computable.const 700) had))
    (comp_mul (Computable.const 1000) heC)) (comp_mul (Computable.const 1000) htrC))
    (comp_mul (Computable.const 1000) hjS)) (Computable.const 5000)
  exact (comp_add (comp_mul primrec_gfNumRowsBound.to_comp hp3) (Computable.const 200)).of_eq fun p => by
    ring

private lemma comp_nat_pair : Computable (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := by
  have hlt : Computable (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
    (Primrec₂.to_comp Primrec.nat_lt.decide).comp Computable.fst Computable.snd
  exact (Computable.cond hlt
    (comp_add (comp_mul Computable.snd Computable.snd) Computable.fst)
    (comp_add (comp_add (comp_mul Computable.fst Computable.fst) Computable.fst) Computable.snd)).of_eq
    fun p => by simp [Nat.pair]

private lemma comp_rmModRealSpaceBound {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : ℕ × ℕ => rmModRealSpaceBound p.1 p.2 (rmModMaxBound f p.1 p.2)) := by
  have h0 : Computable (fun q : ℕ × ℕ => (q.1, q.2.unpair)) :=
    Computable.pair Computable.fst (Computable.unpair.comp Computable.snd)
  have hg : Computable (fun q : ℕ × ℕ => realizeSpaceBound q.1 q.2.unpair.1 q.2.unpair.2) :=
    (primrec_realizeSpaceBound.to_comp.comp h0).of_eq fun _ => rfl
  have hsup := computable_finset_range_sup hg
  have hcomp := hsup.comp (Computable.pair Computable.fst
    (comp_nat_pair.comp (Computable.pair Computable.snd (computable_rmModMaxBound hf))))
  exact hcomp.of_eq fun p => by simp only [rmModRealSpaceBound, Nat.unpair_pair]

private lemma comp_rmModRealCostBound {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun p : ℕ × ℕ => rmModRealCostBound p.1 p.2 (rmModMaxBound f p.1 p.2)) := by
  have h0 : Computable (fun q : ℕ × ℕ => (q.1, q.2.unpair)) :=
    Computable.pair Computable.fst (Computable.unpair.comp Computable.snd)
  have hg0 : Computable (fun q : ℕ × ℕ => realizeCostBound q.1 q.2.unpair.1 q.2.unpair.2) :=
    (primrec_realizeCostBound.to_comp.comp h0).of_eq fun _ => rfl
  have hg : Computable (fun q : ℕ × ℕ => realizeCostBound q.1 q.2.unpair.1 q.2.unpair.2 + 500) :=
    comp_add hg0 (Computable.const 500)
  have hsup := computable_finset_range_sup hg
  have hcomp := hsup.comp (Computable.pair Computable.fst
    (comp_nat_pair.comp (Computable.pair Computable.snd (computable_rmModMaxBound hf))))
  exact hcomp.of_eq fun p => by simp only [rmModRealCostBound, Nat.unpair_pair]

theorem computable_rmFullLocalLinConst {f C_gf : ℕ × ℕ → ℕ} {T_eb T_tc tLb : ℕ → ℕ}
    (hf : Computable f) (hCgf : Computable C_gf)
    (hTeb : Computable T_eb) (hTtc : Computable T_tc) (htLb : Computable tLb) :
    Computable (rmFullLocalLinConst f C_gf T_eb T_tc tLb) := by
  unfold rmFullLocalLinConst
  have hpair := comp_nat_pair
  have hM := computable_rmModMaxBound hf
  have hhM := computable_rmFullHMax hf
  have hjS := computable_rmFullJScale hf
  have htc := computable_rmModTblCapConst
  have had := comp_add Computable.fst Computable.snd
  have had2 := comp_mul had had
  have hp1 := comp_add (comp_add (hTeb.comp hpair) (hTtc.comp hpair)) (htLb.comp Computable.fst)
  have hp2 := comp_mul hjS (comp_add (comp_rmCliqueSpaceConst hCgf hhM) (comp_rmCliqueCostConst hCgf hhM))
  have hp3 := comp_add (comp_add comp_rmLiftOutConst (comp_rmLiftWorkConst hf)) (comp_rmLiftCostConst hf)
  have hp4 := comp_add (comp_rmModRealSpaceBound hf) (comp_rmModRealCostBound hf)
  have hp5 := comp_add (comp_add (comp_add (comp_mul (Computable.const 30) htc)
    (comp_mul (Computable.const 300) (comp_mul hM hM))) (comp_mul (Computable.const 300) hM))
    (comp_add (comp_mul (Computable.const 200) (comp_mul hhM hhM)) (comp_mul (Computable.const 200) hhM))
  have hp6 := comp_add (comp_add (comp_add primrec_gfNumRowsBound.to_comp
    (comp_pow (Computable.const 2) had2)) primrec_gfRowTblBound.to_comp) comp_maxRowBufLen
  have hp7 := comp_add (comp_add (comp_mul (Computable.const 500) had2) (comp_mul (Computable.const 500) had))
    (Computable.const 50000)
  exact (comp_add (comp_add (comp_add (comp_add (comp_add (comp_add hp1 hp2) hp3) hp4) hp5) hp6) hp7).of_eq
    fun p => by dsimp only; wr_omega

/-! ## Section 3: Model-mode `AlmostLinear` recursive budget (`rmFullRecBudget`) -/

/-- Local non-recursive `AlmostLinear` witness for model mode at `(a, d)` and exponent index `k`. -/
def rmFullBaseWitness (f C_gf : ℕ × ℕ → ℕ) (T_eb T_tc tLb : ℕ → ℕ)
    (C_roc : ℕ × ℕ × ℕ → ℕ → ℕ) (p : ℕ × ℕ) (k : ℕ) : ℕ :=
  2 * rmFullLocalLinConst f C_gf T_eb T_tc tLb p +
    250 * rocSupWitness C_roc (fun q => rmFullHMax f q.1 q.2) (fun q => rmFullJScale f q.1 q.2) p k

theorem computable₂_rmFullBaseWitness {f C_gf : ℕ × ℕ → ℕ} {T_eb T_tc tLb : ℕ → ℕ}
    {C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hf : Computable f) (hCgf : Computable C_gf)
    (hTeb : Computable T_eb) (hTtc : Computable T_tc) (htLb : Computable tLb)
    (hC : Computable₂ C_roc) :
    Computable₂ (rmFullBaseWitness f C_gf T_eb T_tc tLb C_roc) := by
  unfold rmFullBaseWitness
  have h1 : Computable₂ (fun (p : ℕ × ℕ) (_ : ℕ) => 2 * rmFullLocalLinConst f C_gf T_eb T_tc tLb p) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      ((computable_rmFullLocalLinConst hf hCgf hTeb hTtc htLb).comp Computable.fst)
  have hroc := computable₂_rocSupWitness hC (computable_rmFullHMax hf) (computable_rmFullJScale hf)
  have h2 : Computable₂ (fun (p : ℕ × ℕ) (k : ℕ) =>
      250 * rocSupWitness C_roc (fun q => rmFullHMax f q.1 q.2) (fun q => rmFullJScale f q.1 q.2) p k) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 250) (hroc.comp Computable.fst Computable.snd)
  exact Primrec.nat_add.to_comp.comp h1 h2

/-- Full recursive `AlmostLinear` budget for model mode (`rootedFolioSpec w T_full`). -/
noncomputable def rmFullRecBudget (f C_gf : ℕ × ℕ → ℕ) (T_eb T_tc tLb : ℕ → ℕ)
    (C_roc : ℕ × ℕ × ℕ → ℕ → ℕ) : ℕ × ℕ → ℕ → ℕ :=
  rmRecBudget (rmFullBaseWitness f C_gf T_eb T_tc tLb C_roc)

theorem almostLinear_rmFullRecBudget {f C_gf : ℕ × ℕ → ℕ} {T_eb T_tc tLb : ℕ → ℕ}
    {C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hf : Computable f) (hCgf : Computable C_gf)
    (hTeb : Computable T_eb) (hTtc : Computable T_tc) (htLb : Computable tLb)
    (hC : Computable₂ C_roc) :
    AlmostLinear (rmFullRecBudget f C_gf T_eb T_tc tLb C_roc) :=
  almostLinear_rmRecBudget (computable₂_rmFullBaseWitness hf hCgf hTeb hTtc htLb hC)

/-- Monotonicity of `rmFullRecBudget` in arity `a` at fixed detail `d`. -/
theorem rmFullRecBudget_mono_arity (f C_gf : ℕ × ℕ → ℕ) (T_eb T_tc tLb : ℕ → ℕ)
    (C_roc : ℕ × ℕ × ℕ → ℕ → ℕ) {a₁ a₂ d N : ℕ} (ha : a₁ ≤ a₂) :
    rmFullRecBudget f C_gf T_eb T_tc tLb C_roc (a₁, d) N ≤
      rmFullRecBudget f C_gf T_eb T_tc tLb C_roc (a₂, d) N := by
  unfold rmFullRecBudget rmRecBudget
  have hsc : rmScale a₁ ≤ rmScale a₂ := by
    induction ha with
    | refl => exact le_rfl
    | @step k _ ih =>
      have hk : rmScale (k + 1) = (2 * k + 6) * rmScale k := rfl
      rw [hk]; wr_nlinarith
  have h1 : alEnvNat (maxWitnessBelow (rmFullBaseWitness f C_gf T_eb T_tc tLb C_roc)) (a₁, d) (rmScale a₁ * (N + 1)) ≤
      alEnvNat (maxWitnessBelow (rmFullBaseWitness f C_gf T_eb T_tc tLb C_roc)) (a₂, d) (rmScale a₂ * (N + 1)) := by
    refine le_trans (alEnvNat_mono _ _ (Nat.mul_le_mul_right (N + 1) hsc)) ?_
    refine Nat.ceil_mono ?_
    change _ ≤ ⨅ k : ℕ, (maxWitnessBelow (rmFullBaseWitness f C_gf T_eb T_tc tLb C_roc) (a₂, d) k : ℝ) *
      ((rmScale a₂ * (N + 1) : ℕ) + (1 : ℝ)) ^ (1 + 1 / ((k : ℝ) + 1))
    apply le_ciInf; intro k
    refine le_trans (alSupEnv_le_term _ (a₁, d) (by positivity) k) ?_
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (maxWitnessBelow_mono _ ha)) (Real.rpow_nonneg (by positivity) _)
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right ha 1)) h1
  have h3 := Nat.mul_le_mul_right (N + 1) (Nat.mul_le_mul_left 8 hsc)
  dsimp only
  wr_omega

/-- Base-case budget guarantee at `a = 0`: covers `rmFullLocalLinConst ... (0, d) * (N + 1) +
125 * T_roc (max 2 d, 0, d) N` inside `rmFullRecBudget ... (0, d) N`. -/
theorem rmFullRecBudget_base_ge {f C_gf : ℕ × ℕ → ℕ} {T_eb T_tc tLb : ℕ → ℕ}
    {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hroc : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    (d N : ℕ) :
    rmFullLocalLinConst f C_gf T_eb T_tc tLb (0, d) * (N + 1) + 125 * T_roc (max 2 d, 0, d) N ≤
      rmFullRecBudget f C_gf T_eb T_tc tLb C_roc (0, d) N := by
  let W := rmFullBaseWitness f C_gf T_eb T_tc tLb C_roc
  let W' := maxWitnessBelow W
  have hh_le : max 2 d ≤ rmFullHMax f 0 d := by unfold rmFullHMax; simp
  have hJ_le : N ≤ rmFullJScale f 0 d * (N + 1) := by
    have h1 : 1 ≤ rmFullJScale f 0 d := by unfold rmFullJScale; wr_omega
    have h2 : N + 1 ≤ rmFullJScale f 0 d * (N + 1) := Nat.le_mul_of_pos_left _ h1
    wr_omega
  let T_loc : ℕ × ℕ → ℕ → ℕ := fun p M =>
    if p = (0, d) ∧ M = N then
      rmFullLocalLinConst f C_gf T_eb T_tc tLb (0, d) * (N + 1) + 125 * T_roc (max 2 d, 0, d) N
    else 0
  have hloc_le : ∀ p M k, (T_loc p M : ℝ) ≤
      (W' p k : ℝ) * ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    intro p M k
    simp only [T_loc]
    split_ifs with hpM
    · rcases hpM with ⟨rfl, rfl⟩
      have hW_le : (W (0, d) k : ℝ) ≤ (W' (0, d) k : ℝ) := Nat.cast_le.mpr (le_maxWitnessBelow W le_rfl)
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hbase : (1 : ℝ) ≤ (M : ℝ) + 2 := by wr_linarith
      have hexp : (1 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by
        have hk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        wr_linarith
      have hr1 : ((M : ℝ) + 2) ≤ ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
        calc ((M : ℝ) + 2) = ((M : ℝ) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := Real.rpow_le_rpow_of_exponent_le hbase hexp
      have h1 : (rmFullLocalLinConst f C_gf T_eb T_tc tLb (0, d) * (M + 1) : ℝ) ≤
          (2 * rmFullLocalLinConst f C_gf T_eb T_tc tLb (0, d) : ℝ) * ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
        have hc0 : (0 : ℝ) ≤ (rmFullLocalLinConst f C_gf T_eb T_tc tLb (0, d) : ℝ) := Nat.cast_nonneg _
        wr_nlinarith
      have h2 := roc_le_rocSupWitness hroc (hMax := fun q => rmFullHMax f q.1 q.2)
        (scale := fun q => rmFullJScale f q.1 q.2) (a := 0) (d := d) hh_le hJ_le k
      have hr0 : (0 : ℝ) ≤ ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := Real.rpow_nonneg (by wr_linarith) _
      have hstep : ((rmFullLocalLinConst f C_gf T_eb T_tc tLb (0, d) * (M + 1) +
          125 * T_roc (max 2 d, 0, d) M : ℕ) : ℝ) ≤
          (W (0, d) k : ℝ) * ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
        unfold W rmFullBaseWitness; push_cast; wr_nlinarith
      exact le_trans hstep (mul_le_mul_of_nonneg_right hW_le hr0)
    · rw [Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (by wr_linarith [Nat.cast_nonneg (α := ℝ) M]) _)
  have hfour := le_four_mul_alEnvNat hloc_le (0, d) N
  simp only [T_loc, and_self, ↓reduceIte] at hfour
  have hmono : alEnvNat W' (0, d) N ≤ alEnvNat W' (0, d) (N + 1) :=
    alEnvNat_mono W' (0, d) (Nat.le_succ N)
  unfold rmFullRecBudget rmRecBudget rmScale
  have h1 : 4 * (0 + 1) * alEnvNat W' (0, d) (1 * (N + 1)) = 4 * alEnvNat W' (0, d) (N + 1) := by
    simp only [Nat.zero_add, mul_one, one_mul]
  change _ ≤ 4 * (0 + 1) * alEnvNat W' (0, d) (1 * (N + 1)) + 8 * 1 * (N + 1)
  rw [h1]; wr_omega

/-- Key recursive-step inequality for model mode (`a ≥ 1`):
for `h ≤ rmFullHMax f a d`, `J_sz ≤ rmFullJScale f a d * (N + 1)`, and any component sizes `ss`
with `ss.length ≤ N + 1` and `(ss.map (· + 1)).sum ≤ (a + 2) * (N + 1)`,
`rmFullLocalLinConst ... (a, d) * (N + 1) + 125 * T_roc (h, a, d) J_sz +
  (ss.map (rmModSubBudget T_full a d)).sum ≤ T_full (a, d) N`. -/
theorem rmFullRecBudget_step_ge {f C_gf : ℕ × ℕ → ℕ} {T_eb T_tc tLb : ℕ → ℕ}
    {T_roc C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hroc : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    {a d N h J_sz : ℕ} (ha : 1 ≤ a) (hh : h ≤ rmFullHMax f a d)
    (hJ : J_sz ≤ rmFullJScale f a d * (N + 1))
    (ss : List ℕ) (hlen : ss.length ≤ N + 1) (hsum : (ss.map (· + 1)).sum ≤ (a + 2) * (N + 1)) :
    let T_full := rmFullRecBudget f C_gf T_eb T_tc tLb C_roc
    rmFullLocalLinConst f C_gf T_eb T_tc tLb (a, d) * (N + 1) + 125 * T_roc (h, a, d) J_sz +
      (ss.map (rmModSubBudget T_full a d)).sum ≤ T_full (a, d) N := by
  intro T_full
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by wr_omega⟩
  have hsub_le : ∀ sz, rmModSubBudget T_full (a' + 1) d sz ≤ T_full (a', d) sz := fun sz => by
    unfold rmModSubBudget
    refine Finset.sup_le fun s hs => ?_
    exact rmFullRecBudget_mono_arity f C_gf T_eb T_tc tLb C_roc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  have hsum_sub : (ss.map (rmModSubBudget T_full (a' + 1) d)).sum ≤ (ss.map (T_full (a', d))).sum :=
    List.sum_le_sum fun s _ => hsub_le s
  let T_loc : ℕ × ℕ → ℕ → ℕ := fun p M =>
    if p = (a' + 1, d) ∧ M = N then
      rmFullLocalLinConst f C_gf T_eb T_tc tLb (a' + 1, d) * (N + 1) + 125 * T_roc (h, a' + 1, d) J_sz
    else 0
  have hT_loc_le : ∀ p M k, (T_loc p M : ℝ) ≤
      (rmFullBaseWitness f C_gf T_eb T_tc tLb C_roc p k : ℝ) * ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    intro p M k
    simp only [T_loc]
    split_ifs with hpM
    · rcases hpM with ⟨rfl, rfl⟩
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hbase : (1 : ℝ) ≤ (M : ℝ) + 2 := by wr_linarith
      have hexp : (1 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by
        have hk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        wr_linarith
      have h1 : (rmFullLocalLinConst f C_gf T_eb T_tc tLb (a' + 1, d) * (M + 1) : ℝ) ≤
          (2 * rmFullLocalLinConst f C_gf T_eb T_tc tLb (a' + 1, d) : ℝ) *
            ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
        have hr1 : ((M : ℝ) + 2) ≤ ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
          calc ((M : ℝ) + 2) = ((M : ℝ) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := Real.rpow_le_rpow_of_exponent_le hbase hexp
        have hc0 : (0 : ℝ) ≤ (rmFullLocalLinConst f C_gf T_eb T_tc tLb (a' + 1, d) : ℝ) := Nat.cast_nonneg _
        wr_nlinarith
      have h2 := roc_le_rocSupWitness hroc (hMax := fun q => rmFullHMax f q.1 q.2)
        (scale := fun q => rmFullJScale f q.1 q.2) (a := a' + 1) (d := d) hh hJ k
      have hr0 : (0 : ℝ) ≤ ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := Real.rpow_nonneg (by wr_linarith) _
      unfold rmFullBaseWitness; push_cast; wr_nlinarith
    · rw [Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (by wr_linarith [Nat.cast_nonneg (α := ℝ) M]) _)
  have hstep := rmRecBudget_step hT_loc_le a' d N ss hlen (by wr_omega)
  simp only [T_loc, and_self, ↓reduceIte] at hstep
  exact le_trans (Nat.add_le_add_left hsum_sub _) hstep

end MinorDecomp


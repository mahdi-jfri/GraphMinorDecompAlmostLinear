module

public import MinorDecomp.Nest.LetterCrossHostExcl
public import MinorDecomp.Nest.BandSurface
import MinorDecomp.Nest.Lemma107LetterRev
import all MinorDecomp.Nest.CycleSplit
import MinorDecomp.Wram.FastArithHook

/-!
# Near split and three-way paste for the crosscap host (Lemma 10.7)

Given `I : LetterCrossHostInput S Z Vout Eout sph`, this file performs:
1. The near split `M_near := sph.M.splitSide ... (sph.Γ top) ... sph.fOut`, producing a sphere with
   sealing face `b_near` carrying `sph.topList` and an aligned simple face `fOut_aligned` matching
   the opening face `f_open` of `crosscapBandSkeleton_full`;
2. Three successive `NodeMap.pasteSimpleFace_by_faceLabs` pastes gluing `I.farA.farMap`,
   `I.farR.farMap`, and `M_near` onto the crosscap skeleton `B`;
3. Packaging the resulting projective-plane host map (`eulerChar = 1`, `¬ IsOrientable`) and its
   three face embeddings into `CrossHostMapData I`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Existential wrapper for `pasteSimpleFace` -/

private theorem pasteSimpleFace_appearsAround_R {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid) (hS₂ : M₂.IsSimpleFace x₂)
    (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    {f : Fin M₂.F} (hf : ¬ M₂.SameFace x₂ f) {ps : List ℕ} (happ : M₂.AppearsAround f ps) :
    let P := M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂
    let inR := Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
    P.AppearsAround (inR f hf) ps := by
  intro P inR
  obtain ⟨r, hsf, pos, hsm, hlt, hlab⟩ := happ
  have hr : ¬ M₂.SameFace x₂ r := fun h => hf (h.trans hsf.symm)
  obtain ⟨_, hSFR, _⟩ := pasteFace_sameFace_characterization h1.1 h2.1 hL hS₂
  have hR_eq := Map.pasteInR_eq M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂
  have hstepR : ∀ z hz, P.faceStep (inR z hz) =
      inR (M₂.faceStep z) (fun h => hz (h.trans (M₂.toMap.sameFace_faceStep z).symm)) := fun z hz => by
    unfold Map.faceStep; rw [Map.pasteFace_t0_R, Map.pasteFace_t1_R]
  have hiterR : ∀ (a : Fin M₂.F) (ha : ¬ M₂.SameFace x₂ a) (k : ℕ),
      P.faceStep^[k] (inR a ha) =
        inR (M₂.faceStep^[k] a) (fun h => ha (h.trans (M₂.toMap.sameFace_faceStep_iterate a k).symm)) := by
    intro a ha k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hstepR]
      dsimp only [inR]; rw [hR_eq, hR_eq]
      congr 1; exact congrArg Sum.inr (Subtype.ext (Function.iterate_succ_apply' M₂.faceStep k a).symm)
  have hflR : P.faceLength (inR r hr) = M₂.faceLength r := by
    unfold Map.faceLength; rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro k; change P.faceStep^[k] (inR r hr) = inR r hr ↔ M₂.faceStep^[k] r = r
    rw [hiterR r hr k]
    exact ⟨fun hEq => by
        dsimp only [inR] at hEq; rw [hR_eq, hR_eq] at hEq
        exact congrArg Subtype.val (Sum.inr.inj ((Map.pasteEquiv M₁.toMap M₂.toMap x₁ x₂).symm.injective hEq)),
      fun hEq => by
        dsimp only [inR]; rw [hR_eq, hR_eq]
        have hsub : (⟨M₂.faceStep^[k] r, fun h => hr (h.trans (M₂.toMap.sameFace_faceStep_iterate r k).symm)⟩ :
            { z : Fin M₂.F // ¬ M₂.SameFace x₂ z }) = ⟨r, hr⟩ := Subtype.ext hEq
        rw [hsub]⟩
  refine ⟨inR r hr, (hSFR f hf r hr).mpr hsf, pos, hsm, fun i => hflR.symm ▸ hlt i, fun i => ?_⟩
  rw [hiterR r hr (pos i)]
  have hlabR : P.lab (inR (M₂.faceStep^[pos i] r)
      (fun h => hr (h.trans (M₂.toMap.sameFace_faceStep_iterate r (pos i)).symm))) =
      M₂.lab (M₂.faceStep^[pos i] r) := by
    simp [P, inR, hR_eq]
  rw [hlabR, hlab i]

theorem pasteSimpleFace_ex {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hlabs : M₁.faceLabs x₁ = M₂.faceLabs x₂)
    (hdisj_nodes : ∀ v, M₁.IsNode v → M₂.IsNode v → some v ∈ M₁.faceLabs x₁) :
    ∃ (P : NodeMap) (inL : ∀ f : Fin M₁.F, ¬ M₁.SameFace x₁ f → Fin P.F)
      (inR : ∀ f : Fin M₂.F, ¬ M₂.SameFace x₂ f → Fin P.F),
      P.IsValid ∧
      P.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 ∧
      (P.IsOrientable ↔ M₁.IsOrientable ∧ M₂.IsOrientable) ∧
      (∀ v, P.IsNode v ↔ M₁.IsNode v ∨ M₂.IsNode v) ∧
      (∀ f hf, P.faceLabs (inL f hf) = M₁.faceLabs f ∧ (M₁.IsSimpleFace f → P.IsSimpleFace (inL f hf)) ∧
        ∀ ps, M₁.AppearsAround f ps → P.AppearsAround (inL f hf) ps) ∧
      (∀ f hf, P.faceLabs (inR f hf) = M₂.faceLabs f ∧ (M₂.IsSimpleFace f → P.IsSimpleFace (inR f hf)) ∧
        ∀ ps, M₂.AppearsAround f ps → P.AppearsAround (inR f hf) ps) ∧
      (∀ a ha b hb, P.SameFace (inL a ha) (inL b hb) ↔ M₁.SameFace a b) ∧
      (∀ a ha b hb, P.SameFace (inR a ha) (inR b hb) ↔ M₂.SameFace a b) ∧
      (∀ a ha b hb, ¬ P.SameFace (inL a ha) (inR b hb)) := by
  have hL : M₁.faceLength x₁ = M₂.faceLength x₂ := by
    have := congrArg List.length hlabs; simpa [NodeMap.faceLabs, Map.faceFlags] using this
  obtain ⟨hval, hchi, hori, hnode, hfL, hfR, hSFL, hSFR, hSFLR, _, _⟩ :=
    NodeMap.pasteSimpleFace_by_faceLabs h1 h2 hS₁ hS₂ hlabs hdisj_nodes
  exact ⟨M₁.pasteSimpleFace M₂ x₁ x₂ h1.1 h2.1 hL hS₂,
    Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂,
    Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂,
    hval, hchi, hori, hnode,
    fun f hf => ⟨(hfL f hf).1, (hfL f hf).2,
      fun _ ha => pasteSimpleFace_appearsAround_L_aux h1 h2 hS₂ hL hf ha⟩,
    fun f hf => ⟨(hfR f hf).1, (hfR f hf).2,
      fun _ ha => pasteSimpleFace_appearsAround_R h1 h2 hS₂ hL hf ha⟩,
    hSFL, hSFR, hSFLR⟩

theorem list_rotate_reverse {α : Type*} (L : List α) (k : ℕ) :
    (L.rotate k).reverse = L.reverse.rotate (L.length - k % L.length) := by
  by_cases hL : L.length = 0
  · rw [List.length_eq_zero_iff.mp hL]; simp
  · have hpos : 0 < L.length := by wr_omega
    let m := k % L.length
    have hlt : m < L.length := Nat.mod_lt k hpos
    let A := L.take m
    let B := L.drop m
    have hAB : L = A ++ B := (List.take_append_drop m L).symm
    have hA_len : A.length = m := by simp [A]; wr_omega
    have hB_len : B.reverse.length = L.length - m := by simp [B]
    have hrot : L.rotate k = B ++ A := by
      rw [← List.rotate_mod L k]
      change L.rotate m = B ++ A
      rw [hAB, ← hA_len]
      exact List.rotate_append_length_eq A B
    rw [hrot, List.reverse_append]
    change A.reverse ++ B.reverse = L.reverse.rotate (L.length - m)
    rw [← hB_len, hAB, List.reverse_append]
    exact (List.rotate_append_length_eq B.reverse A.reverse).symm

theorem list_rotate_mod_eq {α : Type*} (L : List α) {a b : ℕ}
    (hab : a % L.length = b % L.length) : L.rotate a = L.rotate b := by
  rw [← List.rotate_mod L a, ← List.rotate_mod L b, hab]

/-! ## Shared near-split lemmas for any `BandSphere` -/

noncomputable abbrev bandSphere_nearMap {G : Graph} {n : ℕ} (sph : BandSphere G n) : NodeMap :=
  sph.M.splitSide sph.valid sph.sphere (sph.Γ (BandSphere.top n))
    (sph.Γ_cyc (BandSphere.top n)) sph.fOut

noncomputable abbrev bandSphere_nearBdry {G : Graph} {n : ℕ} (sph : BandSphere G n) :
    Fin (bandSphere_nearMap sph).F :=
  sph.M.toMap.splitBdryFlag sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
    (sph.Γ_cyc (BandSphere.top n)) sph.fOut

theorem bandSphere_nearMap_valid {G : Graph} {n : ℕ} (sph : BandSphere G n) :
    (bandSphere_nearMap sph).IsValid :=
  NodeMap.splitSide_isValid sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n))

theorem bandSphere_nearMap_euler {G : Graph} {n : ℕ} (sph : BandSphere G n) :
    (bandSphere_nearMap sph).eulerChar = 2 :=
  NodeMap.splitSide_eulerChar_eq_two sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n))

theorem bandSphere_nearMap_isNode_imp {G : Graph} {n : ℕ} (sph : BandSphere G n)
    {v : ℕ} (hv : (bandSphere_nearMap sph).IsNode v) : sph.M.IsNode v := by
  obtain ⟨z, _, hlz⟩ := (NodeMap.splitSide_isNode_iff sph.valid sph.sphere
    (sph.Γ_cyc (BandSphere.top n)) v).mp hv
  exact ⟨z, hlz⟩

theorem bandSphere_nearMap_isNode_not_ports {G : Graph} {n : ℕ} (sph : BandSphere G n)
    {v : ℕ} (hv : (bandSphere_nearMap sph).IsNode v) : v ∉ sph.ports := by
  intro hp
  have hoff := sph.ports_off_D hp (BandSphere.top n)
  obtain ⟨z, hz, hlz⟩ := (NodeMap.splitSide_isNode_iff sph.valid sph.sphere
    (sph.Γ_cyc (BandSphere.top n)) v).mp hv
  rcases hz with hout | hon
  · obtain ⟨w, hw, hlw⟩ := sph.port_flag hp
    have hw_in0 : onChosenSide sph.M.toMap (sph.Γ ⟨0, by wr_omega⟩) sph.fOpen w :=
      bs_symm (bs_of_sameFace hw)
    have hw_in : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOpen w := by
      rcases lt_or_eq_of_le (BandSphere.le_top (⟨0, by wr_omega⟩ : Fin (3 * n + 2))) with hlt | heq
      · exact sph.Γ_nested _ _ hlt w hw_in0
      · exact heq ▸ hw_in0
    exact sph.not_both (BandSphere.top n) hw_in (bs_trans (sph.side_of_lab hlw hlz hoff) hout)
  · exact sph.not_onCycle_of_lab hlz hoff hon

theorem bandSphere_nearMap_isNode_coreV_imp_topList {G : Graph} {n : ℕ} (sph : BandSphere G n)
    {v : ℕ} (hv : (bandSphere_nearMap sph).IsNode v)
    (hcore : v ∈ sph.coreV) : v ∈ sph.topList := by
  obtain ⟨z, hz, hlz⟩ := (NodeMap.splitSide_isNode_iff sph.valid sph.sphere
    (sph.Γ_cyc (BandSphere.top n)) v).mp hv
  by_cases hvD : v ∈ (sph.D (BandSphere.top n)).verts
  · obtain ⟨c, hc, hlc⟩ := (sph.Γ_nodes (BandSphere.top n) v).mpr ⟨hvD, z, hlz⟩
    exact List.mem_map.mpr ⟨c, hc, by rw [hlc]; rfl⟩
  · have hout : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut z :=
      hz.resolve_right (sph.not_onCycle_of_lab hlz hvD)
    rcases sph.coreV_sub_insideV hcore with ⟨w, hw_in, hlw⟩ | ⟨k, hk_in, hvk⟩ | hD
    · exact absurd (bs_trans (sph.side_of_lab hlw hlz hvD) hout)
        (fun h => sph.not_both (BandSphere.top n) hw_in h)
    · obtain ⟨w, hw, hlw⟩ := bs_port_flag (sph.refs k)
        (sph.cell_np _ (List.getElem_mem k.2) v hvk ⟨z, hlz⟩)
      exact absurd (bs_trans (sph.side_of_lab hlw hlz hvD) hout)
        (fun h => sph.not_both (BandSphere.top n) (bs_trans (bs_symm (bs_of_sameFace hw)) hk_in) h)
    · exact absurd hD hvD

theorem bandSphere_topList_nodup {G : Graph} {n : ℕ} (sph : BandSphere G n) : sph.topList.Nodup := by
  unfold BandSphere.topList
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  simp only [List.getElem_map] at hij
  have hi : i.1 < (sph.Γ (BandSphere.top n)).length := by simpa [BandSphere.topList] using i.2
  have hj : j.1 < (sph.Γ (BandSphere.top n)).length := by simpa [BandSphere.topList] using j.2
  obtain ⟨vi, _, hli⟩ := sph.lab_of_trace (List.getElem_mem hi)
  obtain ⟨vj, _, hlj⟩ := sph.lab_of_trace (List.getElem_mem hj)
  rw [hli, hlj] at hij
  simp only [Option.getD_some] at hij
  subst hij
  have hsv := sph.valid.2.2 _ _ vi hli hlj
  have hcyc := sph.Γ_cyc (BandSphere.top n)
  have heq : (⟨i.1, hi⟩ : Fin (sph.Γ (BandSphere.top n)).length) = ⟨j.1, hj⟩ := by
    by_contra hne
    exact hcyc.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne hsv
  exact Fin.ext (Fin.mk.inj heq)

theorem bandSphere_nearBdry_appearsAround {G : Graph} {n : ℕ} (sph : BandSphere G n) :
    (bandSphere_nearMap sph).AppearsAround (bandSphere_nearBdry sph) sph.topList := by
  refine NodeMap.splitSide_appearsAround_bdry sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n))
    sph.topList (by simp [BandSphere.topList]) fun i => ?_
  obtain ⟨v, _, hlv⟩ := sph.lab_of_trace (List.getElem_mem i.2)
  simp only [BandSphere.topList, List.getElem_map, Fin.getElem_fin, hlv, Option.getD_some]

theorem bandSphere_mem_topList_isNode_nearMap {G : Graph} {n : ℕ} (sph : BandSphere G n)
    {v : ℕ} (hv : v ∈ sph.topList) : (bandSphere_nearMap sph).IsNode v := by
  obtain ⟨z, _, hlz⟩ := bs_flag_of_appearsAround (bandSphere_nearBdry_appearsAround sph) hv
  exact ⟨z, hlz⟩

theorem bandSphere_exists_fOut_aligned {G : Graph} {n : ℕ} (sph : BandSphere G n)
    {ft fOpenLabs : List ℕ}
    (hS : sph.M.IsSimpleFace sph.fOut)
    (hft_labs : ∃ r, sph.M.faceLabs sph.fOut = (ft.rotate r).map some ∨
      sph.M.faceLabs sph.fOut = (ft.rotate r).reverse.map some)
    (hopen : ∃ r0, fOpenLabs = ft.reverse.rotate r0)
    (hpos_ft : 0 < ft.length) :
    ∃ fOut_aligned : Fin (bandSphere_nearMap sph).F,
      (bandSphere_nearMap sph).SameFace
        (sph.M.toMap.splitIn sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
          (sph.Γ_cyc (BandSphere.top n)) sph.fOut sph.fOut (Or.inl (Relation.EqvGen.refl _)))
        fOut_aligned ∧
      (bandSphere_nearMap sph).IsSimpleFace fOut_aligned ∧
      (bandSphere_nearMap sph).faceLabs fOut_aligned = fOpenLabs.map some := by
  let e := letterSplitLift sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) sph.fOut
  have hOut_in : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut sph.fOut :=
    Relation.EqvGen.refl _
  have hf_eq : e.f sph.fOut =
      sph.M.toMap.splitIn sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
        (sph.Γ_cyc (BandSphere.top n)) sph.fOut sph.fOut (Or.inl hOut_in) := by
    apply Map.splitOut_injective sph.valid.1 sph.sphere (sph.Γ_cyc (BandSphere.top n))
    rw [Map.splitOut_splitIn]
    exact letterSplitIn_out sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) sph.fOut hOut_in
  have hlab_all : ∀ m : ℕ, ∃ v, sph.M.lab (sph.M.faceStep^[m] sph.fOut) = some v := by
    intro m
    have hfl := sph.valid.1.faceLength_pos sph.fOut
    have hmem : sph.M.lab (sph.M.faceStep^[m % sph.M.faceLength sph.fOut] sph.fOut) ∈
        sph.M.faceLabs sph.fOut := by
      refine List.mem_map.mpr ⟨_, ?_, rfl⟩
      unfold Map.faceFlags
      exact List.mem_ofFn.mpr ⟨⟨m % sph.M.faceLength sph.fOut, Nat.mod_lt _ hfl⟩, rfl⟩
    rw [sph.M.toMap.faceStep_iterate_mod_faceLength] at hmem
    obtain ⟨r, hr | hr⟩ := hft_labs
    · rw [hr] at hmem; obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem; exact ⟨v, hv.symm⟩
    · rw [hr] at hmem; obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem; exact ⟨v, hv.symm⟩
  have hfOut_simple : (bandSphere_nearMap sph).IsSimpleFace (e.f sph.fOut) := by
    refine e.isSimpleFace sph.valid (bandSphere_nearMap_valid sph) (not_not.mpr hOut_in) hS hlab_all ?_
    intro b hab hU hsf
    have hb_in : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut b :=
      (Map.onChosenSide_of_sameFace hab).mp hOut_in
    have hbdry := letterSplitLift_t2_bdry sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n))
      sph.fOut hb_in hU
    exact letterSplitLift_not_bdry sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) sph.fOut
      hOut_in (hbdry.trans hsf.symm)
  have hfOut_labs : (bandSphere_nearMap sph).faceLabs (e.f sph.fOut) = sph.M.faceLabs sph.fOut :=
    e.faceLabs_eq (not_not.mpr hOut_in)
  obtain ⟨r0, hr0⟩ := hopen
  have halign_from_rev : ∀ (f1 : Fin (bandSphere_nearMap sph).F),
      (bandSphere_nearMap sph).SameFace (e.f sph.fOut) f1 →
      (bandSphere_nearMap sph).IsSimpleFace f1 →
      ∀ m1, (bandSphere_nearMap sph).faceLabs f1 = (ft.reverse.rotate m1).map some →
      ∃ f2, (bandSphere_nearMap sph).SameFace (e.f sph.fOut) f2 ∧
        (bandSphere_nearMap sph).IsSimpleFace f2 ∧
        (bandSphere_nearMap sph).faceLabs f2 = fOpenLabs.map some := fun f1 hsf1 hS1 m1 hl1 => by
    let s := (ft.length - m1 % ft.length) + r0
    refine ⟨(bandSphere_nearMap sph).faceStep^[s] f1,
      hsf1.trans ((bandSphere_nearMap sph).toMap.sameFace_faceStep_iterate f1 s),
      isSimpleFace_rotate' (bandSphere_nearMap_valid sph) hS1 s, ?_⟩
    rw [faceLabs_rotate' (bandSphere_nearMap_valid sph) f1 s, hl1, ← List.map_rotate, List.rotate_rotate]
    refine congrArg (List.map some) ?_
    rw [hr0]
    refine list_rotate_mod_eq ft.reverse ?_
    rw [List.length_reverse]
    have hlt := Nat.mod_lt m1 hpos_ft
    have hdiv := Nat.mod_add_div m1 ft.length
    have heq : m1 + s = (ft.length * (m1 / ft.length + 1)) + r0 := by
      dsimp only [s]; rw [Nat.mul_add, Nat.mul_one]; wr_omega
    rw [heq, Nat.mul_add_mod]
  obtain ⟨r1, hr1 | hr1⟩ := hft_labs
  · let f1 := (bandSphere_nearMap sph).t1 (e.f sph.fOut)
    have hsf1 : (bandSphere_nearMap sph).SameFace (e.f sph.fOut) f1 :=
      (bandSphere_nearMap sph).toMap.sameFace_t1 _
    have hS1 : (bandSphere_nearMap sph).IsSimpleFace f1 :=
      letterSimpleFace_t1 (bandSphere_nearMap_valid sph) hfOut_simple
    have hl1 : (bandSphere_nearMap sph).faceLabs f1 =
        (ft.reverse.rotate (ft.length - (r1 + 1) % ft.length)).map some := by
      rw [letterFaceLabs_t1 (bandSphere_nearMap_valid sph), hfOut_labs, hr1, ← List.map_rotate,
        ← List.map_reverse, List.rotate_rotate, list_rotate_reverse]
    obtain ⟨f2, hsf2, hS2, hl2⟩ := halign_from_rev f1 hsf1 hS1 _ hl1
    exact ⟨f2, hf_eq ▸ hsf2, hS2, hl2⟩
  · have hl1 : (bandSphere_nearMap sph).faceLabs (e.f sph.fOut) =
        (ft.reverse.rotate (ft.length - r1 % ft.length)).map some := by
      rw [hfOut_labs, hr1, list_rotate_reverse]
    obtain ⟨f2, hsf2, hS2, hl2⟩ := halign_from_rev (e.f sph.fOut)
      ((bandSphere_nearMap sph).sameFace_refl _) hfOut_simple _ hl1
    exact ⟨f2, hf_eq ▸ hsf2, hS2, hl2⟩

namespace LetterCrossHostInput

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterCrossHostInput S Z Vout Eout sph)

/-! ## Step 1: the near split `M_near` of `sph` along `sph.Γ (top n)` -/

/-- The near piece cut from `sph` along the top trace `Γ (top n)` on the `fOut` side. -/
noncomputable abbrev nearMap (_I : LetterCrossHostInput S Z Vout Eout sph) : NodeMap :=
  bandSphere_nearMap sph

/-- The sealing face of `nearMap` (bound to `sph.topList`). -/
noncomputable abbrev nearBdry (_I : LetterCrossHostInput S Z Vout Eout sph) : Fin (bandSphere_nearMap sph).F :=
  bandSphere_nearBdry sph

theorem nearMap_valid : I.nearMap.IsValid := bandSphere_nearMap_valid sph
theorem nearMap_euler : I.nearMap.eulerChar = 2 := bandSphere_nearMap_euler sph
theorem nearMap_isNode_imp {v : ℕ} (hv : I.nearMap.IsNode v) : sph.M.IsNode v :=
  bandSphere_nearMap_isNode_imp sph hv
theorem nearMap_isNode_not_ports {v : ℕ} (hv : I.nearMap.IsNode v) : v ∉ sph.ports :=
  bandSphere_nearMap_isNode_not_ports sph hv
theorem nearMap_isNode_coreV_imp_topList {v : ℕ} (hv : I.nearMap.IsNode v)
    (hcore : v ∈ sph.coreV) : v ∈ sph.topList :=
  bandSphere_nearMap_isNode_coreV_imp_topList sph hv hcore
theorem topList_nodup (_I : LetterCrossHostInput S Z Vout Eout sph) : sph.topList.Nodup :=
  bandSphere_topList_nodup sph
theorem nearBdry_appearsAround : I.nearMap.AppearsAround I.nearBdry sph.topList :=
  bandSphere_nearBdry_appearsAround sph
theorem mem_topList_isNode_nearMap {v : ℕ} (hv : v ∈ sph.topList) : I.nearMap.IsNode v :=
  bandSphere_mem_topList_isNode_nearMap sph hv

/-- There is a simple flag `fOut_aligned` in `I.nearMap` in the same face as `splitIn sph.fOut`
whose `faceLabs` match `I.fOpenLabs.map some`. -/
theorem exists_fOut_aligned :
    ∃ fOut_aligned : Fin I.nearMap.F,
      I.nearMap.SameFace
        (sph.M.toMap.splitIn sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
          (sph.Γ_cyc (BandSphere.top n)) sph.fOut sph.fOut (Or.inl (Relation.EqvGen.refl _)))
        fOut_aligned ∧
      I.nearMap.IsSimpleFace fOut_aligned ∧
      I.nearMap.faceLabs fOut_aligned = I.fOpenLabs.map some :=
  bandSphere_exists_fOut_aligned sph I.sph_fOut_simple I.ft_labs I.open_face_eq_ft_reverse <| by
    simp only [letterCrossFt, List.length_append, List.length_dropLast, List.length_reverse, I.W1.hlen]
    have := I.W1.hΦ; wr_omega

/-! ## Step 4: the three-way paste packaging `CrossHostMapData` -/

/-- The assembled projective-plane host map and its three source-face embeddings. -/
structure CrossHostMapData (I : LetterCrossHostInput S Z Vout Eout sph) where
  M : NodeMap
  valid : M.IsValid
  euler : M.eulerChar = 1
  nonorient : ¬ M.IsOrientable
  outer : Fin M.F
  outer_app : M.AppearsAround outer S.sites
  hole : Fin M.F
  hole_app : M.AppearsAround hole sph.topList
  hole_ne_outer : ¬ M.SameFace hole outer
  isNode_iff : ∀ v, M.IsNode v ↔
    I.farA.farMap.IsNode v ∨ I.farR.farMap.IsNode v ∨ I.nearMap.IsNode v
  embNear : ∀ f : Fin sph.M.F,
    onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut f →
    ¬ sph.M.SameFace sph.fOut f → Fin M.F
  embNear_ne_outer : ∀ f h1 h2, ¬ M.SameFace (embNear f h1 h2) outer
  embNear_ne_hole : ∀ f h1 h2, ¬ M.SameFace (embNear f h1 h2) hole
  embNear_sameFace : ∀ f1 h1a h1b f2 h2a h2b,
    M.SameFace (embNear f1 h1a h1b) (embNear f2 h2a h2b) ↔ sph.M.SameFace f1 f2
  embNear_cell_app : ∀ (t : Fin sph.cells.length)
    (ht : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA),
    M.AppearsAround (embNear (sph.refs t).faceA ht (I.sph_cell_ne_fOut t).1) sph.cells[t].ports
  embFarA : ∀ f : Fin I.Ma.M.F,
    onChosenSide I.Ma.M.toMap I.farA.C I.farA.side f → Fin M.F
  embFarA_ne_outer : ∀ f hf, ¬ I.Ma.M.SameFace f I.fsite → ¬ M.SameFace (embFarA f hf) outer
  embFarA_ne_hole : ∀ f hf, ¬ M.SameFace (embFarA f hf) hole
  embFarA_sameFace : ∀ f1 h1 f2 h2,
    M.SameFace (embFarA f1 h1) (embFarA f2 h2) ↔ I.Ma.M.SameFace f1 f2
  embFarA_cell_appA : ∀ (k : Fin I.Ma.cells.length)
    (hA : onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceA),
    M.AppearsAround (embFarA (I.Ma.refs k).faceA hA) I.Ma.cells[k].ports
  embFarA_cell_appB : ∀ (k : Fin I.Ma.cells.length)
    (hB : onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceB),
    M.AppearsAround (embFarA (I.Ma.refs k).faceB hB) I.Ma.cells[k].ports
  embFarR : ∀ f : Fin I.Mr.M.F,
    onChosenSide I.Mr.M.toMap I.farR.C I.farR.side f → Fin M.F
  embFarR_ne_outer : ∀ f hf, ¬ M.SameFace (embFarR f hf) outer
  embFarR_ne_hole : ∀ f hf, ¬ M.SameFace (embFarR f hf) hole
  embFarR_sameFace : ∀ f1 h1 f2 h2,
    M.SameFace (embFarR f1 h1) (embFarR f2 h2) ↔ I.Mr.M.SameFace f1 f2
  embFarR_cell_appA : ∀ (k : Fin I.Mr.cells.length)
    (hA : onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceA),
    M.AppearsAround (embFarR (I.Mr.refs k).faceA hA) I.Mr.cells[k].ports
  embFarR_cell_appB : ∀ (k : Fin I.Mr.cells.length)
    (hB : onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceB),
    M.AppearsAround (embFarR (I.Mr.refs k).faceB hB) I.Mr.cells[k].ports
  embNear_ne_embFarA : ∀ f1 h1a h1b f2 h2, ¬ M.SameFace (embNear f1 h1a h1b) (embFarA f2 h2)
  embNear_ne_embFarR : ∀ f1 h1a h1b f2 h2, ¬ M.SameFace (embNear f1 h1a h1b) (embFarR f2 h2)
  embFarA_ne_embFarR : ∀ f1 h1 f2 h2, ¬ M.SameFace (embFarA f1 h1) (embFarR f2 h2)

/-- Build `CrossHostMapData I` by gluing `farA.farMap`, `farR.farMap`, and `nearMap` onto
`crosscapBandSkeleton_full`. -/
theorem buildCrossHostMap : Nonempty (CrossHostMapData I) := by
  -- 0. Crosscap skeleton B
  obtain ⟨B, f_outer, f_rect, f_open, hB_val, hB_chi, hB_nonori, hB_node,
    hS_outer, hS_rect, hS_open, hne_or, hne_oo, hne_ro, hl_outer, hl_rect, hl_open, _⟩ :=
    crosscapBandSkeleton_full I.c0 I.c1 I.c2 I.c3 I.sX I.sG1 I.sY I.sG2 I.sR I.sL I.skel_nodup
  -- 1. Paste 1: B (at f_outer) + farA.farMap (at rotated bdry)
  let rA := (letterSeg I.Xb I.W2.startLab I.c0).length
  let xA : Fin I.farA.farMap.F := I.farA.farMap.faceStep^[rA] I.farA.bdry
  have hxA_S : I.farA.farMap.IsSimpleFace xA := (I.farA.farMap_bdry_rotate rA).1
  have hxA_labs : B.faceLabs f_outer = I.farA.farMap.faceLabs xA := by
    rw [hl_outer, (I.farA.farMap_bdry_rotate rA).2, I.farA_ν_rotate]
  have hxA_sf : I.farA.farMap.SameFace I.farA.bdry xA :=
    I.farA.farMap.toMap.sameFace_faceStep_iterate I.farA.bdry rA
  have hdisj1 : ∀ v, B.IsNode v → I.farA.farMap.IsNode v → some v ∈ B.faceLabs f_outer := by
    intro v hBv hAv
    rw [hl_outer]
    exact List.mem_map.mpr ⟨v, I.paste1_disj ((hB_node v).mp hBv) hAv, rfl⟩
  obtain ⟨P1, inL1, inR1, hP1_val, hP1_chi, hP1_ori, hP1_node, hP1_L, hP1_R,
    hSF1_L, hSF1_R, hSF1_LR⟩ :=
    pasteSimpleFace_ex hB_val I.farA.farMap_valid hS_outer hxA_S hxA_labs hdisj1
  -- 2. Paste 2: P1 (at inL1 f_rect) + farR.farMap (at rotated bdry)
  let f_rect1 : Fin P1.F := inL1 f_rect hne_or
  let rR := (letterSeg I.Xb I.S1.startLab I.c0).length
  let xR : Fin I.farR.farMap.F := I.farR.farMap.faceStep^[rR] I.farR.bdry
  have hxR_S : I.farR.farMap.IsSimpleFace xR := (I.farR.farMap_bdry_rotate rR).1
  have hxR_labs : P1.faceLabs f_rect1 = I.farR.farMap.faceLabs xR := by
    rw [(hP1_L f_rect hne_or).1, hl_rect, (I.farR.farMap_bdry_rotate rR).2, I.farR_ν_rotate]
  have hxR_sf : I.farR.farMap.SameFace I.farR.bdry xR :=
    I.farR.farMap.toMap.sameFace_faceStep_iterate I.farR.bdry rR
  have hdisj2 : ∀ v, P1.IsNode v → I.farR.farMap.IsNode v → some v ∈ P1.faceLabs f_rect1 := by
    intro v h1v hRv
    rw [(hP1_L f_rect hne_or).1, hl_rect]
    have h1' : v ∈ I.skelLabs ∨ I.farA.farMap.IsNode v :=
      ((hP1_node v).mp h1v).imp (hB_node v).mp id
    exact List.mem_map.mpr ⟨v, I.paste2_disj h1' hRv, rfl⟩
  obtain ⟨P2, inL2, inR2, hP2_val, hP2_chi, hP2_ori, hP2_node, hP2_L, hP2_R,
    hSF2_L, hSF2_R, hSF2_LR⟩ :=
    pasteSimpleFace_ex hP1_val I.farR.farMap_valid ((hP1_L f_rect hne_or).2.1 hS_rect)
      hxR_S hxR_labs hdisj2
  -- 3. Paste 3: P2 (at inL2 (inL1 f_open)) + nearMap (at fOut_aligned)
  let f_open1 : Fin P1.F := inL1 f_open hne_oo
  have hf_open1_ne : ¬ P1.SameFace f_rect1 f_open1 := fun h =>
    hne_ro ((hSF1_L f_rect hne_or f_open hne_oo).mp h)
  let f_open2 : Fin P2.F := inL2 f_open1 hf_open1_ne
  obtain ⟨fOut_al, hfOut_al_sf, hfOut_al_S, hfOut_al_labs⟩ := I.exists_fOut_aligned
  have hfOut_labs_eq : P2.faceLabs f_open2 = I.nearMap.faceLabs fOut_al := by
    rw [(hP2_L f_open1 hf_open1_ne).1, (hP1_L f_open hne_oo).1, hl_open, hfOut_al_labs]; rfl
  have hdisj3 : ∀ v, P2.IsNode v → I.nearMap.IsNode v → some v ∈ P2.faceLabs f_open2 := by
    intro v h2v hNv
    rw [(hP2_L f_open1 hf_open1_ne).1, (hP1_L f_open hne_oo).1, hl_open]
    have h2' : v ∈ I.skelLabs ∨ I.farA.farMap.IsNode v ∨ I.farR.farMap.IsNode v := by
      rcases (hP2_node v).mp h2v with h1v | hRv
      · rcases (hP1_node v).mp h1v with hBv | hAv
        · exact Or.inl ((hB_node v).mp hBv)
        · exact Or.inr (Or.inl hAv)
      · exact Or.inr (Or.inr hRv)
    exact List.mem_map.mpr ⟨v, I.paste3_disj h2' (I.nearMap_isNode_imp hNv), rfl⟩
  obtain ⟨P3, inL3, inR3, hP3_val, hP3_chi, hP3_ori, hP3_node, hP3_L, hP3_R,
    hSF3_L, hSF3_R, hSF3_LR⟩ :=
    pasteSimpleFace_ex hP2_val I.nearMap_valid
      ((hP2_L f_open1 hf_open1_ne).2.1 ((hP1_L f_open hne_oo).2.1 hS_open))
      hfOut_al_S hfOut_labs_eq hdisj3
  -- 4. Build the three embeddings and verify all properties.
  have hfsite_far : onChosenSide I.Ma.M.toMap I.farA.C I.farA.side I.fsite :=
    I.farA.onChosenSide_of_far I.fa_fsite I.far_W1 I.far_W2
  let embA : ∀ f : Fin I.Ma.M.F, onChosenSide I.Ma.M.toMap I.farA.C I.farA.side f → Fin P3.F :=
    fun f hf =>
      let fA := I.Ma.M.toMap.splitIn I.farA.hM.1 I.farA.hχ I.farA.C I.farA.isCycle I.farA.side f (Or.inl hf)
      have hfA_ne : ¬ I.farA.farMap.SameFace xA fA := fun h =>
        (Map.splitSide_bdryFace_iff I.farA.hM.1 I.farA.hχ I.farA.isCycle fA).mp (hxA_sf.trans h)
          (by rw [Map.splitOut_splitIn]; exact hf)
      let fA1 := inR1 fA hfA_ne
      have hfA1_ne : ¬ P1.SameFace f_rect1 fA1 := hSF1_LR f_rect hne_or fA hfA_ne
      let fA2 := inL2 fA1 hfA1_ne
      have hfA2_ne : ¬ P2.SameFace f_open2 fA2 := fun h =>
        hSF1_LR f_open hne_oo fA hfA_ne ((hSF2_L f_open1 hf_open1_ne fA1 hfA1_ne).mp h)
      inL3 fA2 hfA2_ne
  let embR : ∀ f : Fin I.Mr.M.F, onChosenSide I.Mr.M.toMap I.farR.C I.farR.side f → Fin P3.F :=
    fun f hf =>
      let fR := I.Mr.M.toMap.splitIn I.farR.hM.1 I.farR.hχ I.farR.C I.farR.isCycle I.farR.side f (Or.inl hf)
      have hfR_ne : ¬ I.farR.farMap.SameFace xR fR := fun h =>
        (Map.splitSide_bdryFace_iff I.farR.hM.1 I.farR.hχ I.farR.isCycle fR).mp (hxR_sf.trans h)
          (by rw [Map.splitOut_splitIn]; exact hf)
      let fR2 := inR2 fR hfR_ne
      have hfR2_ne : ¬ P2.SameFace f_open2 fR2 := hSF2_LR f_open1 hf_open1_ne fR hfR_ne
      inL3 fR2 hfR2_ne
  let embN : ∀ f : Fin sph.M.F,
      onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut f →
      ¬ sph.M.SameFace sph.fOut f → Fin P3.F :=
    fun f hf1 hf2 =>
      let fN := sph.M.toMap.splitIn sph.valid.1 sph.sphere (sph.Γ (BandSphere.top n))
        (sph.Γ_cyc (BandSphere.top n)) sph.fOut f (Or.inl hf1)
      have hfN_ne : ¬ I.nearMap.SameFace fOut_al fN := fun h => by
        have hsf := hfOut_al_sf.trans h
        have hsf' := (Map.splitSide_sameFace_inSide sph.valid.1 sph.sphere
          (sph.Γ_cyc (BandSphere.top n))
          (by rw [Map.splitOut_splitIn]; exact Relation.EqvGen.refl _)).mp hsf
        rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at hsf'
        exact hf2 hsf'
      inR3 fN hfN_ne
  have hhole_ne : ¬ I.nearMap.SameFace fOut_al I.nearBdry := fun h => by
    have hsf := hfOut_al_sf.trans h
    exact (Map.splitSide_bdryFace_iff sph.valid.1 sph.sphere (sph.Γ_cyc (BandSphere.top n)) _).mp
      hsf.symm (by rw [Map.splitOut_splitIn]; exact Relation.EqvGen.refl _)
  let outer3 : Fin P3.F := embA I.fsite hfsite_far
  let hole3 : Fin P3.F := inR3 I.nearBdry hhole_ne
  have hP3_chi_eq : P3.eulerChar = 1 := by
    rw [hP3_chi, hP2_chi, hP1_chi, hB_chi, I.farA.farMap_euler, I.farR.farMap_euler, I.nearMap_euler]
    rfl
  have hP3_nonori : ¬ P3.IsOrientable := fun h =>
    hB_nonori ((hP1_ori.mp ((hP2_ori.mp ((hP3_ori.mp h).1)).1)).1)
  have hP3_nodes : ∀ v, P3.IsNode v ↔
      I.farA.farMap.IsNode v ∨ I.farR.farMap.IsNode v ∨ I.nearMap.IsNode v := by
    intro v
    rw [hP3_node, hP2_node, hP1_node]
    constructor
    · rintro (((hB | hA) | hR) | hN)
      · rcases I.mem_skelLabs_imp_far ((hB_node v).mp hB) with hO | hRe
        · exact Or.inl (I.farA_isNode_of_mem_ν (I.mem_fOuterLabs_iff.mp hO))
        · exact Or.inr (Or.inl (I.farR_isNode_of_mem_ν (I.mem_fRectLabs_iff.mp hRe)))
      · exact Or.inl hA
      · exact Or.inr (Or.inl hR)
      · exact Or.inr (Or.inr hN)
    · rintro (hA | hR | hN)
      · exact Or.inl (Or.inl (Or.inr hA))
      · exact Or.inl (Or.inr hR)
      · exact Or.inr hN
  refine ⟨{
    M := P3
    valid := hP3_val
    euler := hP3_chi_eq
    nonorient := hP3_nonori
    outer := outer3
    outer_app := (hP3_L _ _).2.2 _ ((hP2_L _ _).2.2 _ ((hP1_R _ _).2.2 _
      (NodeMap.splitSide_appearsAround_inSide I.farA.hM I.farA.hχ I.farA.isCycle hfsite_far I.fsite_sites)))
    hole := hole3
    hole_app := (hP3_R _ _).2.2 _ I.nearBdry_appearsAround
    hole_ne_outer := fun h => hSF3_LR _ _ _ _ h.symm
    isNode_iff := hP3_nodes
    embNear := embN
    embNear_ne_outer := fun f h1 h2 h => hSF3_LR _ _ _ _ h.symm
    embNear_ne_hole := fun f h1 h2 h => by
      have hsf := (hSF3_R _ _ _ _).mp h
      exact (Map.splitSide_bdryFace_iff sph.valid.1 sph.sphere (sph.Γ_cyc (BandSphere.top n)) _).mp
        hsf.symm (by rw [Map.splitOut_splitIn]; exact h1)
    embNear_sameFace := fun f1 h1a h1b f2 h2a h2b =>
      (hSF3_R _ _ _ _).trans <|
        (Map.splitSide_sameFace_inSide sph.valid.1 sph.sphere (sph.Γ_cyc (BandSphere.top n))
          (by rw [Map.splitOut_splitIn]; exact h1a)).trans (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn])
    embNear_cell_app := fun t ht =>
      (hP3_R _ _).2.2 _ (NodeMap.splitSide_cell_appearsAround sph.valid sph.sphere
        (sph.Γ_cyc (BandSphere.top n)) (sph.refs t) (sph.cell_ord _ (List.getElem_mem t.2))
        (sph.cell_nd _ (List.getElem_mem t.2)).1 ht)
    embFarA := embA
    embFarA_ne_outer := fun f hf hne h => by
      have h1 := (hSF1_R _ _ _ _).mp ((hSF2_L _ _ _ _).mp ((hSF3_L _ _ _ _).mp h))
      have h2 := (Map.splitSide_sameFace_inSide I.farA.hM.1 I.farA.hχ I.farA.isCycle
        (by rw [Map.splitOut_splitIn]; exact hf)).mp h1
      rw [Map.splitOut_splitIn, Map.splitOut_splitIn] at h2
      exact hne h2
    embFarA_ne_hole := fun f hf => hSF3_LR _ _ _ _
    embFarA_sameFace := fun f1 h1 f2 h2 =>
      (hSF3_L _ _ _ _).trans <| (hSF2_L _ _ _ _).trans <| (hSF1_R _ _ _ _).trans <|
        (Map.splitSide_sameFace_inSide I.farA.hM.1 I.farA.hχ I.farA.isCycle
          (by rw [Map.splitOut_splitIn]; exact h1)).trans (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn])
    embFarA_cell_appA := fun k hA =>
      (hP3_L _ _).2.2 _ ((hP2_L _ _).2.2 _ ((hP1_R _ _).2.2 _
        (NodeMap.splitSide_cell_appearsAround I.farA.hM I.farA.hχ I.farA.isCycle (I.Ma.refs k)
          (I.Ma.cell_ord _ (List.getElem_mem k.2)) (I.Ma.cell_nd _ (List.getElem_mem k.2)).1 hA)))
    embFarA_cell_appB := fun k hB =>
      (hP3_L _ _).2.2 _ ((hP2_L _ _).2.2 _ ((hP1_R _ _).2.2 _
        (I.farA.splitSide_cell_appearsAround_B (I.Ma.refs k)
          (I.Ma.cell_ord _ (List.getElem_mem k.2)) (I.Ma.cell_nd _ (List.getElem_mem k.2)).1 hB)))
    embFarR := embR
    embFarR_ne_outer := fun f hf h => hSF2_LR _ _ _ _ ((hSF3_L _ _ _ _).mp h).symm
    embFarR_ne_hole := fun f hf => hSF3_LR _ _ _ _
    embFarR_sameFace := fun f1 h1 f2 h2 =>
      (hSF3_L _ _ _ _).trans <| (hSF2_R _ _ _ _).trans <|
        (Map.splitSide_sameFace_inSide I.farR.hM.1 I.farR.hχ I.farR.isCycle
          (by rw [Map.splitOut_splitIn]; exact h1)).trans (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn])
    embFarR_cell_appA := fun k hA =>
      (hP3_L _ _).2.2 _ ((hP2_R _ _).2.2 _
        (NodeMap.splitSide_cell_appearsAround I.farR.hM I.farR.hχ I.farR.isCycle (I.Mr.refs k)
          (I.Mr.cell_ord _ (List.getElem_mem k.2)) (I.Mr.cell_nd _ (List.getElem_mem k.2)).1 hA))
    embFarR_cell_appB := fun k hB =>
      (hP3_L _ _).2.2 _ ((hP2_R _ _).2.2 _
        (I.farR.splitSide_cell_appearsAround_B (I.Mr.refs k)
          (I.Mr.cell_ord _ (List.getElem_mem k.2)) (I.Mr.cell_nd _ (List.getElem_mem k.2)).1 hB))
    embNear_ne_embFarA := fun f1 h1a h1b f2 h2 h => hSF3_LR _ _ _ _ h.symm
    embNear_ne_embFarR := fun f1 h1a h1b f2 h2 h => hSF3_LR _ _ _ _ h.symm
    embFarA_ne_embFarR := fun f1 h1 f2 h2 h => hSF2_LR _ _ _ _ ((hSF3_L _ _ _ _).mp h)
  }⟩

end LetterCrossHostInput

end

end MinorDecomp

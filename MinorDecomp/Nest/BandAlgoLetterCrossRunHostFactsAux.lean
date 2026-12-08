/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunHostDefs
public import MinorDecomp.Nest.BandAlgoLetterHostCertCrossMap
import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts2
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Pure Mathematical Helper Lemmas (`BandAlgoLetterCrossRunHostFactsAux`)

Size, index, and paste-cycle validity helper lemmas used by `lcRunHostFacts_of_pre`
(`BandAlgoLetterCrossRunHostFacts.lean`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind
  MinorDecomp.LetterHostCert MinorDecomp.CrossHostCert

public section

lemma lcRunHost_isCycle_length_le {M : Map} {C : List (Fin M.F)} (hC : M.IsCycle C) :
    C.length ≤ M.F := by
  have hnd : C.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hEq : C[i] = C[j] := hij
    exact hC.2.1 i j hne (by rw [hEq]; exact M.sameVertex_refl _)
  calc C.length = C.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = M.F := by simp

lemma lcRunHost_letterChord_nds_isNode {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (W : LetterChord M f Ω) : ∀ v ∈ W.nds, M.IsNode v := by
  intro v hv
  rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
  by_cases hlt : i < W.Φ.length
  · exact ⟨W.Φ[i], (W.hlab ⟨i, hlt⟩).1⟩
  · have hi_eq : i = W.Φ.length := by have := W.hlen; wr_omega
    have hpos := W.hΦ
    have hk : W.Φ.length - 1 < W.Φ.length := by wr_omega
    have hlab := (W.hlab ⟨W.Φ.length - 1, hk⟩).2
    have hidx : W.Φ.length - 1 + 1 = i := by wr_omega
    exact ⟨M.t0 W.Φ[W.Φ.length - 1], by simpa [hidx] using hlab⟩

lemma lcRunHost_peelDet_F_le {M : NodeMap} {C : List (Fin M.F)} {f : Fin M.F} :
    (lcPeelDet M C f).1.F ≤ M.F := by
  unfold lcPeelDet
  dsimp only [concretePeelMap]
  rw [← keptFlagsPrefix_full]
  exact keptFlagsPrefix_length_le M.toMap _ M.F

lemma lcRunHost_splitSide_F_le {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.toMap.IsCycle C) (side : Fin M.F) :
    (M.splitSide hM hχ C hC side).F ≤ M.F := by
  obtain ⟨-, ψ, -, -⟩ := lcPeelDet_spec hM hχ hC side
  have hcard : (M.splitSide hM hχ C hC side).F = (lcPeelDet M C side).1.F := by
    simpa using Fintype.card_congr ψ.toMapIso.equiv
  rw [hcard]
  exact lcRunHost_peelDet_F_le

lemma lcRunHost_isCycle_cast {M₁ M₂ : NodeMap} (hM : M₁ = M₂) {C : List (Fin M₂.F)}
    (hC : M₂.toMap.IsCycle C) :
    M₁.toMap.IsCycle (C.map fun z => ⟨z.1, hM.symm ▸ z.2⟩) := by
  subst hM; simpa using hC

lemma lcRunHost_isCycle_lcFlagsFin_cast {M₁ M₂ : NodeMap} (hM : M₁ = M₂) {C : List (Fin M₂.F)}
    (hC : M₂.toMap.IsCycle C) :
    M₁.toMap.IsCycle (lcFlagsFin M₁ (C.map Fin.val)) := by
  subst hM; rw [lcFlagsFin_map_val]; exact hC

lemma lcRunHost_letterChord_phi_len_le {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (W : LetterChord M f Ω) : W.Φ.length ≤ M.F := by
  have hC := lcRunHost_isCycle_length_le W.isCycle
  have hsub : W.Φ.length ≤ W.C.length := by
    change W.Φ.length ≤ (W.Φ ++ _).length
    simp
  wr_omega

lemma lcRunHost_bankSeg_length_le (b : List ℕ) (u v : ℕ) : (lcBankSeg b u v).length ≤ b.length := by
  unfold lcBankSeg; dsimp only
  split_ifs <;> simp

lemma lcRunHost_bankSeg_mem {b : List ℕ} {u v x : ℕ} (hx : x ∈ lcBankSeg b u v) : x ∈ b := by
  unfold lcBankSeg at hx; dsimp only at hx
  split_ifs at hx
  · exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hx))

lemma lcRunHost_hostSide_tail_mem {b1 : List ℕ} {a1 a2 : ℕ} {nds b2 : List ℕ} {c1 c2 x : ℕ}
    (hx : x ∈ (letterSeg b1 a1 a2 ++ nds.reverse.dropLast ++ letterSeg b2 c1 c2).tail) :
    x ∈ b1 ∨ x ∈ nds ∨ x ∈ b2 := by
  have hx' := List.mem_of_mem_tail hx
  simp only [List.mem_append] at hx'
  rcases hx' with (h1 | h2) | h3
  · exact Or.inl (lcRunHost_bankSeg_mem h1)
  · exact Or.inr (Or.inl (List.mem_reverse.mp (List.mem_of_mem_dropLast h2)))
  · exact Or.inr (Or.inr (lcRunHost_bankSeg_mem h3))

lemma lcRunHost_peelDet_otn_len (M : NodeMap) (C : List (Fin M.F)) (f : Fin M.F) :
    (lcPeelDet M C f).2.2.1.length = M.F := by
  unfold lcPeelDet
  exact oldToNewPrefix_length M.toMap _ M.F

lemma lcRunHost_peelDet_side_len (M : NodeMap) (C : List (Fin M.F)) (f : Fin M.F) :
    (lcPeelDet M C f).2.1.length = M.F := by
  unfold lcPeelDet
  simp [lcSideMaskDet]

private lemma oldToNewPrefix_mem_lt (M : Map) (side : List ℕ) {k : ℕ} (hk : k ≤ M.F)
    (hpos : 0 < (keptFlagsBySide M side).length) :
    ∀ u ∈ oldToNewPrefix M side k, u < (keptFlagsBySide M side).length := by
  induction k with
  | zero =>
    intro u hu
    simp only [oldToNewPrefix, List.mem_replicate] at hu
    wr_omega
  | succ m ih =>
    intro u hu
    have hml : m < M.F := by wr_omega
    rw [oldToNewPrefix, dite_eq_left hml] at hu
    dsimp only at hu
    split_ifs at hu with hc
    · rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
      by_cases him : i = m
      · subst him
        rw [List.getElem_set_self]
        have hsucc := keptFlagsPrefix_succ M side hml
        dsimp only at hsucc
        simp only [hc, ↓reduceIte] at hsucc
        have hle : (keptFlagsPrefix M side (i + 1)).length ≤ (keptFlagsBySide M side).length := by
          rw [← keptFlagsPrefix_full]
          have hsub : (keptFlagsPrefix M side (i + 1)).Sublist (keptFlagsPrefix M side M.F) := by
            unfold keptFlagsPrefix
            exact List.Sublist.filter _ (List.take_sublist_take_left (by wr_omega))
          exact hsub.length_le
        rw [hsucc, List.length_append, List.length_singleton] at hle
        wr_omega
      · rw [List.getElem_set_ne (Ne.symm him)]
        exact ih (by wr_omega) _ (List.getElem_mem _)
    · exact ih (by wr_omega) u hu

lemma lcRunHost_peelDet_otn_lt {M : NodeMap} {C : List (Fin M.F)} {f : Fin M.F}
    (hM : M.IsValid) (hχ : M.eulerChar = 2) (hC : M.toMap.IsCycle C)
    (u : ℕ) (hu : u ∈ (lcPeelDet M C f).2.2.1) : u < (lcPeelDet M C f).1.F := by
  have hFpos : 0 < (lcPeelDet M C f).1.F := by
    obtain ⟨-, ψ, -, -⟩ := lcPeelDet_spec hM hχ hC f
    exact Nat.zero_lt_of_lt (ψ.e (M.toMap.splitBdryFlag hM.1 hχ C hC f)).2
  unfold lcPeelDet at hu hFpos ⊢
  dsimp only [concretePeelMap, oldToNewTable] at hu hFpos ⊢
  exact oldToNewPrefix_mem_lt M.toMap _ le_rfl hFpos u hu

lemma lcRunHost_cell_encode_len_eq (c : Cell) :
    c.encode.length = 4 + c.ports.length + c.verts.length + c.edges.length := by
  rw [cell_encode_eq_parts]
  simp only [List.length_append, List.length_cons, List.length_nil]
  wr_omega

lemma lcRunHost_flatMap_cell_encode_len (cs : List Cell) :
    (cs.flatMap Cell.encode).length =
      4 * cs.length + (cs.map Cell.ports).flatten.length +
      (cs.map Cell.verts).flatten.length + (cs.map Cell.edges).flatten.length := by
  induction cs with
  | nil => simp
  | cons c tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      List.flatten_cons, lcRunHost_cell_encode_len_eq, ih]
    wr_omega

lemma lcRunHost_lhFarCells_encode_len_le (cs : List Cell) (fAs fBs side otn : List ℕ) (mp : ℕ → ℕ) :
    ((lhFarCells cs fAs fBs side otn mp).flatMap Cell.encode).length ≤
      4 * cs.length + (cs.map Cell.ports).flatten.length +
      (cs.map Cell.verts).flatten.length + (cs.map Cell.edges).flatten.length := by
  have h1 : ∀ (l : List ℕ),
      ((l.map fun k =>
        Cell.mk (cs.getD k emptyCell).ports (cs.getD k emptyCell).verts (cs.getD k emptyCell).edges
          (mp (otn.getD (if side.getD (fAs.getD k 0) 0 = 1 then fAs.getD k 0 else fBs.getD k 0) 0))).flatMap
          Cell.encode).length ≤
      ((l.map fun k => cs.getD k emptyCell).flatMap Cell.encode).length := by
    intro l
    induction l with
    | nil => simp
    | cons k tl ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, lcRunHost_cell_encode_len_eq]
      wr_omega
  have hsub : ∀ (p : ℕ → Bool),
      (((List.range cs.length).filter p).map fun k => cs.getD k emptyCell).Sublist cs := by
    intro p
    have hfull : (List.range cs.length).map (fun k => cs.getD k emptyCell) = cs := by
      apply List.ext_getElem (by simp)
      intro i _ h2
      simpa using List.getD_eq_getElem cs emptyCell h2
    have hsub0 : (((List.range cs.length).filter p).map fun k => cs.getD k emptyCell).Sublist
        ((List.range cs.length).map fun k => cs.getD k emptyCell) :=
      List.Sublist.map _ List.filter_sublist
    rwa [hfull] at hsub0
  have hsub_len : ∀ {A B : List Cell}, A.Sublist B →
      (A.flatMap Cell.encode).length ≤ (B.flatMap Cell.encode).length := by
    intro A B h
    induction h with
    | slnil => simp
    | cons _ _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
    | cons_cons _ _ ih => simp only [List.flatMap_cons, List.length_append]; wr_omega
  calc ((lhFarCells cs fAs fBs side otn mp).flatMap Cell.encode).length
      ≤ ((((List.range cs.length).filter fun k =>
          decide (side.getD (fAs.getD k 0) 0 = 1 ∨ side.getD (fBs.getD k 0) 0 = 1)).map
            fun k => cs.getD k emptyCell).flatMap Cell.encode).length := h1 _
    _ ≤ (cs.flatMap Cell.encode).length := hsub_len (hsub _)
    _ = _ := lcRunHost_flatMap_cell_encode_len cs

lemma lcRunHost_letterPasteRingDet_three (B M1 M2 M3 : NodeMap) (q1 x1 q2 x2 q3 x3 : ℕ) :
    let (Q1, l1, r1) := lcPasteNDet B M1 q1 x1
    let (Q2, l2, r2) := lcPasteNDet Q1 M2 (l1 q2) x2
    let (Q3, l3, r3) := lcPasteNDet Q2 M3 (l2 (l1 q3)) x3
    letterPasteRingDet B [(q1, M1, x1), (q2, M2, x2), (q3, M3, x3)] =
      (Q3, l3 ∘ l2 ∘ l1, [l3 ∘ l2 ∘ r1, l3 ∘ r2, r3]) := by
  simp only [letterPasteRingDet, List.foldl_cons, List.foldl_nil, letterPasteStepDet, id_eq]
  rfl

lemma lcRunHost_pasteNDet_F_le (M₁ M₂ : NodeMap) (x₁ x₂ : ℕ) :
    (lcPasteNDet M₁ M₂ x₁ x₂).1.F ≤ M₁.F + M₂.F := by
  unfold lcPasteNDet
  split_ifs with h
  · rcases h with ⟨hx1, hx2, h1, h2, hL, hS₂⟩
    exact lcRun_pasteN_F_le h1 h2 hL hS₂
  · dsimp only; wr_omega

lemma lcRunHost_lhKeepFrom_size_le (cs : List Cell) (fAs fBs side : List ℕ)
    (mp : ℕ → ℕ) (ch : ℕ → ℕ → ℕ → ℕ) :
    let K := lhKeepFrom cs fAs fBs side mp ch
    K.length ≤ cs.length ∧
    ((K.map (·.1)).map Cell.ports).flatten.length ≤ (cs.map Cell.ports).flatten.length ∧
    ((K.map (·.1)).map Cell.verts).flatten.length ≤ (cs.map Cell.verts).flatten.length ∧
    ((K.map (·.1)).map Cell.edges).flatten.length ≤ (cs.map Cell.edges).flatten.length := by
  have hsub : ((lhKeepFrom cs fAs fBs side mp ch).map (·.1)).Sublist cs := by
    have hfull : (List.range cs.length).map (fun k => cs.getD k emptyCell) = cs := by
      apply List.ext_getElem (by simp)
      intro i _ h2
      simpa using List.getD_eq_getElem cs emptyCell h2
    have h1 : (((List.range cs.length).filter fun k =>
          decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map
            fun k => cs.getD k emptyCell).Sublist
        ((List.range cs.length).map fun k => cs.getD k emptyCell) :=
      List.Sublist.map _ List.filter_sublist
    have heq : (lhKeepFrom cs fAs fBs side mp ch).map (·.1) =
        ((List.range cs.length).filter fun k =>
          decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)).map
            fun k => cs.getD k emptyCell := by
      simp [lhKeepFrom, List.map_map]
    rw [heq]; rwa [hfull] at h1
  have hfl : ∀ (f : Cell → List ℕ) {A B : List Cell}, A.Sublist B →
      (A.map f).flatten.length ≤ (B.map f).flatten.length := by
    intro f A B h
    induction h with
    | slnil => simp
    | cons _ _ ih => simp only [List.map_cons, List.flatten_cons, List.length_append]; wr_omega
    | cons_cons _ _ ih => simp only [List.map_cons, List.flatten_cons, List.length_append]; wr_omega
  refine ⟨?_, hfl Cell.ports hsub, hfl Cell.verts hsub, hfl Cell.edges hsub⟩
  have hlen := hsub.length_le
  simpa using hlen

/-! ## Paste-Cycle Validity from `LetterCrossHostInput` -/

attribute [local irreducible] lcPeelDet lcPasteNDet crosscapBandSkelDet

private lemma pasteRing_step_valid {M₁ M₂ : NodeMap} {q x : ℕ}
    {f₁ : Fin M₁.F} {f₂ : Fin M₂.F} (hq : f₁.1 = q) (hx : f₂.1 = x)
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed)
    (hL : M₁.faceLength f₁ = M₂.faceLength f₂)
    (hS₁ : M₁.IsSimpleFace f₁) (hS₂ : M₂.IsSimpleFace f₂) :
    ∃ (hq' : q < M₁.F) (hx' : x < M₂.F),
      M₁.IsClosed ∧ M₂.IsClosed ∧
      M₁.faceLength ⟨q, hq'⟩ = M₂.faceLength ⟨x, hx'⟩ ∧
      M₁.IsSimpleFace ⟨q, hq'⟩ ∧ M₂.IsSimpleFace ⟨x, hx'⟩ := by
  subst hq; subst hx
  exact ⟨f₁.2, f₂.2, h1, h2, hL, hS₁, hS₂⟩

theorem lcRunHost_pasteRing_valid
    {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
    {A : NodeMap} {e : NodeMapIso sph.M A}
    (I : LetterCrossHostInput S Z Vout Eout (sph.transportIso e)) :
    let B := skel I
    let pA := peelA I; let pR := peelR I; let pN := peelN sph
    let xA := lhcRot pA (letterSeg I.Xb I.W2.startLab I.c0).length
    let xR := lhcRot pR (letterSeg I.Xb I.S1.startLab I.c0).length
    let xN := flagN I
    LhRunPasteRingValid B [(0, pA.1, xA), (2, pR.1, xR), (16, pN.1, xN)] ∧
    (st3 I).2.1 ((st2 I).2.1 ((st1 I).2.2 (pA.2.2.1.getD I.fsite.1 0))) < (st3 I).1.F ∧
    (st3 I).2.2 pN.2.2.2 < (st3 I).1.F ∧
    pA.2.2.2 < pA.1.F ∧ pR.2.2.2 < pR.1.F ∧
    pN.2.2.1.getD sph.fOut.1 0 < pN.1.F ∧ pN.2.2.2 < pN.1.F := by
  obtain ⟨-, ψA, hψA, hψAb⟩ :=
    lcPeelDet_spec I.farA.hM I.farA.hχ I.farA.isCycle I.farA.side
  obtain ⟨-, ψR, hψR, hψRb⟩ :=
    lcPeelDet_spec I.farR.hM I.farR.hχ I.farR.isCycle I.farR.side
  obtain ⟨-, ψN, hψN, hψNb⟩ :=
    lcPeelDet_spec sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n)) sph.fOut
  have hNval : (nearOrig sph).IsValid :=
    NodeMap.splitSide_isValid sph.valid sph.sphere (sph.Γ_cyc (BandSphere.top n))
  have hA_val : (peelA I).1.IsValid := ψA.isValid_of I.farA.farMap_valid
  have hR_val : (peelR I).1.IsValid := ψR.isValid_of I.farR.farMap_valid
  have hN_val : (peelN sph).1.IsValid := ψN.isValid_of hNval
  obtain ⟨f_outer, f_rect, f_open, hfo, hfr, hfop, hB_val, _, _, hB_node,
    hS_outer, hS_rect, hS_open, hne_or, hne_oo, hne_ro, hl_outer, hl_rect, hl_open, _⟩ :=
    crosscapBandSkelDet_spec I.c0 I.c1 I.c2 I.c3 I.sX I.sG1 I.sY I.sG2 I.sR I.sL I.skel_nodup
  -- Paste 1
  let rA := (letterSeg I.Xb I.W2.startLab I.c0).length
  let xA : Fin I.farA.farMap.F := I.farA.farMap.faceStep^[rA] I.farA.bdry
  have hxA_val : (ψA.e xA).1 = lhcRot (peelA I) rA := (lhcRot_eq ψA hψAb rA).symm
  have hxA_labs : (skel I).faceLabs f_outer = (peelA I).1.faceLabs (ψA.e xA) := by
    rw [ψA.faceLabs_eq xA, hl_outer, (I.farA.farMap_bdry_rotate rA).2, I.farA_ν_rotate]
  have hL1 : (skel I).faceLength f_outer = (peelA I).1.faceLength (ψA.e xA) := by
    have := congrArg List.length hxA_labs
    simpa [NodeMap.faceLabs, Map.faceFlags] using this
  have hS1_R : (peelA I).1.IsSimpleFace (ψA.e xA) :=
    (ψA.isSimpleFace_iff xA).mpr (I.farA.farMap_bdry_rotate rA).1
  have hdisj1 : ∀ v, (skel I).IsNode v → (peelA I).1.IsNode v →
      some v ∈ (skel I).faceLabs f_outer := fun v hBv hAv => by
    rw [hl_outer]
    exact List.mem_map.mpr ⟨v, I.paste1_disj ((hB_node v).mp hBv) ((ψA.isNode_iff v).mp hAv), rfl⟩
  obtain ⟨inL1, inR1, hvL1, hvR1, hP1_val, _, _, hP1_node, hP1_L, _, hSF1_L, _, _⟩ :=
    lcPasteNDet_spec (r := st1 I) (by rw [hfo, hxA_val]; rfl) hB_val hA_val hS_outer hS1_R
      hxA_labs hdisj1
  -- Paste 2
  let f_rect1 := inL1 f_rect hne_or
  have hf_rect1_val : f_rect1.1 = (st1 I).2.1 2 := (hvL1 _ _).trans (congrArg _ hfr)
  let rR := (letterSeg I.Xb I.S1.startLab I.c0).length
  let xR : Fin I.farR.farMap.F := I.farR.farMap.faceStep^[rR] I.farR.bdry
  have hxR_val : (ψR.e xR).1 = lhcRot (peelR I) rR := (lhcRot_eq ψR hψRb rR).symm
  have hxR_labs : (st1 I).1.faceLabs f_rect1 = (peelR I).1.faceLabs (ψR.e xR) := by
    rw [ψR.faceLabs_eq xR, (hP1_L f_rect hne_or).1, hl_rect, (I.farR.farMap_bdry_rotate rR).2,
      I.farR_ν_rotate]
  have hL2 : (st1 I).1.faceLength f_rect1 = (peelR I).1.faceLength (ψR.e xR) := by
    have := congrArg List.length hxR_labs
    simpa [NodeMap.faceLabs, Map.faceFlags] using this
  have hS2_L : (st1 I).1.IsSimpleFace f_rect1 := (hP1_L f_rect hne_or).2.1 hS_rect
  have hS2_R : (peelR I).1.IsSimpleFace (ψR.e xR) :=
    (ψR.isSimpleFace_iff xR).mpr (I.farR.farMap_bdry_rotate rR).1
  have hdisj2 : ∀ v, (st1 I).1.IsNode v → (peelR I).1.IsNode v →
      some v ∈ (st1 I).1.faceLabs f_rect1 := fun v h1v hRv => by
    rw [(hP1_L f_rect hne_or).1, hl_rect]
    have h1' : v ∈ I.skelLabs ∨ I.farA.farMap.IsNode v :=
      ((hP1_node v).mp h1v).imp (hB_node v).mp (ψA.isNode_iff v).mp
    exact List.mem_map.mpr ⟨v, I.paste2_disj h1' ((ψR.isNode_iff v).mp hRv), rfl⟩
  obtain ⟨inL2, _, hvL2, _, hP2_val, _, _, _, hP2_L, _, _, _, _⟩ :=
    lcPasteNDet_spec (r := st2 I) (by rw [hf_rect1_val, hxR_val]; rfl)
      hP1_val hR_val hS2_L hS2_R hxR_labs hdisj2
  -- Paste 3
  let f_open1 := inL1 f_open hne_oo
  have hf_open1_ne : ¬ (st1 I).1.SameFace f_rect1 f_open1 := fun h =>
    hne_ro ((hSF1_L f_rect hne_or f_open hne_oo).mp h)
  let f_open2 := inL2 f_open1 hf_open1_ne
  have hf_open2_val : f_open2.1 = (st2 I).2.1 ((st1 I).2.1 16) :=
    (hvL2 _ _).trans (congrArg _ ((hvL1 _ _).trans (congrArg _ hfop)))
  obtain ⟨xN, hxN_val, _, hxN_S, hxN_labs⟩ := exists_nearFlag (fOut_simple_orig I)
    (ft_labs_orig I) (T := I.fOpenLabs) I.open_face_eq_ft_reverse (three_le_fOpen I) ψN
    (hψN _ _)
  rw [← flagN_eq] at hxN_val
  have hfOut_labs_eq : (st2 I).1.faceLabs f_open2 = (peelN sph).1.faceLabs xN := by
    rw [(hP2_L f_open1 hf_open1_ne).1, (hP1_L f_open hne_oo).1, hl_open, hxN_labs]; rfl
  have hL3 : (st2 I).1.faceLength f_open2 = (peelN sph).1.faceLength xN := by
    have := congrArg List.length hfOut_labs_eq
    simpa [NodeMap.faceLabs, Map.faceFlags] using this
  have hS3_L : (st2 I).1.IsSimpleFace f_open2 :=
    (hP2_L f_open1 hf_open1_ne).2.1 ((hP1_L f_open hne_oo).2.1 hS_open)
  obtain ⟨D, hDM, hDout, hDhole, _, _, _⟩ := exists_crossHostMapData I
  refine ⟨⟨hB_val.1, fun i hi => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · match i with
    | 0 =>
      exact pasteRing_step_valid hfo hxA_val hB_val.1 hA_val.1 hL1 hS_outer hS1_R
    | 1 =>
      change ∃ (hq' : (st1 I).2.1 2 < (st1 I).1.F) (hx' : lhcRot (peelR I) rR < (peelR I).1.F), _
      exact pasteRing_step_valid hf_rect1_val hxR_val hP1_val.1 hR_val.1 hL2 hS2_L hS2_R
    | 2 =>
      change ∃ (hq' : (st2 I).2.1 ((st1 I).2.1 16) < (st2 I).1.F) (hx' : flagN I < (peelN sph).1.F), _
      exact pasteRing_step_valid hf_open2_val hxN_val hP2_val.1 hN_val.1 hL3 hS3_L hxN_S
    | i + 3 => simp at hi
  · rw [← hDout, ← hDM]; exact D.outer.2
  · rw [← hDhole, ← hDM]; exact D.hole.2
  · rw [← hψAb]; exact (ψA.e I.farA.bdry).2
  · rw [← hψRb]; exact (ψR.e I.farR.bdry).2
  · rw [← hψN sph.fOut (Or.inl (Relation.EqvGen.refl _))]; exact (ψN.e _).2
  · rw [← hψNb]; exact (ψN.e _).2

end

end MinorDecomp

module

public import MinorDecomp.Society.DiskSuppliedDefs
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (`Disk`, supplied `B`) — Planar boundary cycle finding and rendition emission

Implements `diskSuppliedPlanar`: unpacks `posRotBufAssn`, invokes `findOuterRim` (Claim 8.A) and
`diskPlanEmit` (Lemma 8.3) on the hub-filtered spherical rotation system `P_0`, and
collapses `p0Buf` back into an `Assn.block`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

namespace MinorDecomp

/-- Pure mathematical invariants passed into `diskSuppliedPlanar`, bundled into one `Prop` so
`sep_step` stays fast. -/
structure DiskSuppliedPlanarPure (S : Society) (B : Finset ℕ) (M_B : List ℕ) (numC : ℕ)
    (L : List ℕ) (N : ℕ → List ℕ) (origV origE embR : List ℕ) (C_B H_test : Graph)
    (P_0 : PosRot) (R_rot : RotationSystem) (kept : List ℕ) (eIdx : ℕ → Option ℕ) : Prop where
  hS : S.IsValid
  hΩ4 : 4 ≤ S.sites.length
  hB : IsLinkedBag S.graph S.sites.toFinset B 4
  hM_len : M_B.length = S.graph.n
  hM_set : Wram.markSet M_B = (B : Set ℕ)
  hComp : Wram.IsCompOff S.graph (B : Set ℕ) numC L N
  horigV : origV = Wram.subOrigV S.graph.n (fun v => decide (M_B.getD v 0 ≠ 0))
  horigE : origE = Wram.subOrigE S.graph (fun e => decide (M_B.getD e.1 0 ≠ 0 ∧ M_B.getD e.2 0 ≠ 0))
  hCB : C_B = Wram.inducedGraph S.graph M_B
  hembR : embR = embRListStep origV S.graph.n origV.length
  hH : IsDiskTestGraph S B origV.length (fun i => origV.getD i 0) (fun v => embR.getD v 0) H_test
  hHm_le : H_test.m ≤ S.graph.m + 5 * S.graph.n
  hRC : R_rot.Contains H_test
  hRSph : R_rot.IsSphereEmbedding
  hkept_nd : kept.Nodup
  hkept_iff : ∀ e, e ∈ kept ↔
    e < H_test.m ∧ (R_rot.ends.getD e (0, 0)).1 < origV.length ∧ (R_rot.ends.getD e (0, 0)).2 < origV.length
  heIdx : ∀ e j, eIdx e = some j ↔ ∃ hj : j < kept.length, kept[j]'hj = e
  hP0_eq : P_0 = R_rot.toPosRot.filterEdges origV.length id id kept eIdx
  hP0_m_le : P_0.m ≤ H_test.m

/-- Unpack `posRotBufAssn`, run `findOuterRim` and `diskPlanEmit` on the hub-filtered spherical
rotation system `P_0`, and collapse `p0Buf` into `Assn.block`, returning `outPtr + R.encode.length`
for `DiskSuppliedResult S B (some R)`. -/
wram_def diskSuppliedPlanar (findRimP planEmitP : ℕ)
    (p0Buf, mH, nB, m0, omPtr, omLen,
     cPtr, mB, origV, origE, no, nl, numC, er, vO, vL, eO, eL, scr, outPtr) {
  p0Off := p0Buf + mH + mH
  p0Rot := p0Off + nB + 1
  p0Next := p0Rot + mH + mH
  p0Orig := p0Next + 4 * mH
  rimCode := findRimP(p0Off, p0Rot, p0Next, p0Orig, er, omPtr, omLen)
  d0 := rimCode / 2
  isEven := rimCode % 2
  outEnd := planEmitP(p0Off, p0Rot, p0Next, p0Orig, nB, m0, d0, isEven, omLen,
                      cPtr, mB, origV, origE, no, nl, numC, er, vO, vL, eO, eL, scr, outPtr)
  return outEnd
}

def diskSuppliedPlanarSpec (w : ℕ) :
    Spec (Society × Finset ℕ × List ℕ × ℕ × List ℕ × (ℕ → List ℕ) ×
          List ℕ × List ℕ × List ℕ × Graph × Graph × PosRot ×
          RotationSystem × List ℕ × (ℕ → Option ℕ)) where
  pre := fun (S, B, M_B, numC, L, N, origV, origE, embR, C_B, H_test, P_0, R_rot, kept, eIdx) args =>
    ⨆ (p0Buf : ℕ) (omPtr : ℕ) (cPtr : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ)
      (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (scr : ℕ) (outPtr : ℕ),
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    ⌜args = [p0Buf, H_test.m, C_B.n, P_0.m, omPtr, S.sites.length,
             cPtr, C_B.m, ovPtr, oePtr, no, nl, numC, er, vO, vL, eO, eL, scr, outPtr] ∧
      DiskSuppliedPlanarPure S B M_B numC L N origV origE embR C_B H_test P_0 R_rot kept eIdx ∧
      p0Buf + (2 * C_B.n + 11 * H_test.m + 5) < 2 ^ w ∧
      omPtr + S.sites.length < 2 ^ w ∧ er + embR.length < 2 ^ w ∧
      cPtr + 2 + 2 * C_B.m < 2 ^ w ∧ ovPtr + origV.length < 2 ^ w ∧ oePtr + origE.length < 2 ^ w ∧
      vO + numC + 1 < 2 ^ w ∧ vL + start V numC < 2 ^ w ∧
      eO + numC + 1 < 2 ^ w ∧ eL + start E numC < 2 ^ w ∧
      scr + diskPlanScrSpace P_0.n P_0.m numC C_B.m + 4 < 2 ^ w ∧
      outPtr + diskOutCap S.graph.n S.graph.m + 4 < 2 ^ w ∧
      diskOutCap S.graph.n S.graph.m + 4 < 2 ^ w ∧ 4 * P_0.m + 4 < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    posRotBufAssn p0Buf C_B.n H_test.m P_0 *
    Assn.list omPtr S.sites *
    Assn.list cPtr C_B.encode * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj no nl numC N * Assn.list er embR *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E *
    Assn.free scr (diskPlanScrSpace P_0.n P_0.m numC C_B.m) *
    Assn.free outPtr (diskOutCap S.graph.n S.graph.m)
  post := fun (S, B, _M_B, numC, L, N, origV, origE, embR, C_B, H_test, P_0, _R_rot, _kept, _eIdx) args v =>
    ⨆ (p0Buf : ℕ) (omPtr : ℕ) (cPtr : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (no : ℕ) (nl : ℕ) (er : ℕ)
      (vO : ℕ) (vL : ℕ) (eO : ℕ) (eL : ℕ) (scr : ℕ) (outPtr : ℕ) (R : Rendition),
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    ⌜args = [p0Buf, H_test.m, C_B.n, P_0.m, omPtr, S.sites.length,
             cPtr, C_B.m, ovPtr, oePtr, no, nl, numC, er, vO, vL, eO, eL, scr, outPtr] ∧
      v = outPtr + R.encode.length ∧ R.encode.length ≤ diskOutCap S.graph.n S.graph.m ∧
      DiskSuppliedResult S B (some R)⌝ *
    Assn.block p0Buf (p0BufSpace C_B.n H_test.m) *
    Assn.list omPtr S.sites *
    Assn.list cPtr C_B.encode * Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.adj no nl numC N * Assn.list er embR *
    Assn.adj vO vL numC V * Assn.adj eO eL numC E *
    Assn.block scr (diskPlanScrSpace P_0.n P_0.m numC C_B.m) *
    Assn.list outPtr R.encode *
    Assn.free (outPtr + R.encode.length) (diskOutCap S.graph.n S.graph.m - R.encode.length)

theorem diskSuppliedPlanar_meets {w : ℕ} {p : Program} {f findRimP planEmitP : ℕ}
    (hproc : p.procs[f]? = some (diskSuppliedPlanar findRimP planEmitP))
    (hrim : Meets w p findRimP ((findOuterRimSpec w).withCost fun x _ =>
      120 * x.2.2.2.2.2.2.m + 95 * x.1.sites.length + 120))
    (hemit : Meets w p planEmitP ((diskPlanEmitSpec w).withCost fun x _ =>
      135000 * (x.1.size + 1))) :
    Meets w p f ((diskSuppliedPlanarSpec w).withCost fun x _ =>
      136000 * (x.1.size + 1)) := by
  sep_enter ⟨S, B, M_B, numC, L, N, origV, origE, embR, C_B, H_test, P_0, R_rot, kept, eIdx⟩ with
    hpure hp0_hi homP her hcPtr hovP hoeP hvO hvL heO heL hscr hout houtCap h4m hw6
  have hS := hpure.hS; have hΩ4 := hpure.hΩ4; have hB := hpure.hB
  have hCBn : C_B.n = origV.length := by rw [hpure.hCB, hpure.horigV]; rfl
  have hfh :
      P_0.IsValid ∧ P_0.toMap.IsClosed ∧ P_0.toMap.eulerChar = 2 ∧
      P_0.n = origV.length ∧
      (∀ e < P_0.m,
        (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 ∧
        ((S.graph.torso B).Adj (origV.getD (P_0.ends.getD e (0, 0)).1 0) (origV.getD (P_0.ends.getD e (0, 0)).2 0) ∨
          ConsecutiveOnSites S.sites (origV.getD (P_0.ends.getD e (0, 0)).1 0) (origV.getD (P_0.ends.getD e (0, 0)).2 0))) ∧
      (∀ e₁ < P_0.m, ∀ e₂ < P_0.m,
        s((P_0.ends.getD e₁ (0, 0)).1, (P_0.ends.getD e₁ (0, 0)).2) =
        s((P_0.ends.getD e₂ (0, 0)).1, (P_0.ends.getD e₂ (0, 0)).2) → e₁ = e₂) ∧
      (∀ u < origV.length, ∀ v < origV.length,
        ((S.graph.torso B).Adj (origV.getD u 0) (origV.getD v 0) ∨ ConsecutiveOnSites S.sites (origV.getD u 0) (origV.getD v 0)) →
        ∃ d < 2 * P_0.m, P_0.origin d = u ∧ P_0.target d = v) ∧
      (∀ d_0 (hd_0 : d_0 < 2 * P_0.m),
        P_0.origin d_0 = embR.getD (S.sites[0]'(by wr_omega)) 0 →
        P_0.target d_0 = embR.getD (S.sites[1]'(by wr_omega)) 0 →
        ∃ isEven : Bool,
          let f_out : Fin P_0.toMap.F :=
            if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
            else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
          P_0.toMap.faceLength f_out = S.sites.length ∧
          ∀ i : Fin S.sites.length,
            origV.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) 0 = S.sites[i]) := by
    rw [hpure.hP0_eq]
    exact diskTestGraph_filter_hub hS hΩ4 hB hpure.hH hpure.hRC hpure.hRSph
      hpure.hkept_nd hpure.hkept_iff hpure.heIdx
  obtain ⟨hP0_val, hP0_cl, hP0_χ, hP0_n, hP0_edge, hP0_simple, hP0_complete, hP0_outer⟩ := hfh
  have hP0_nC : P_0.n = C_B.n := hP0_n.trans hCBn.symm
  have hP0_mH : P_0.m ≤ H_test.m := hpure.hP0_m_le
  -- Compute `p0Off, p0Rot, p0Next, p0Orig` and unpack `posRotBufAssn`.
  obtain ⟨p0OffV, hp0OffV⟩ : ∃ x, x = p0Buf + 2 * H_test.m := ⟨_, rfl⟩
  obtain ⟨p0RotV, hp0RotV⟩ : ∃ x, x = p0Buf + 2 * H_test.m + C_B.n + 1 := ⟨_, rfl⟩
  obtain ⟨p0NextV, hp0NextV⟩ : ∃ x, x = p0Buf + 4 * H_test.m + C_B.n + 1 := ⟨_, rfl⟩
  obtain ⟨p0OrigV, hp0OrigV⟩ : ∃ x, x = p0Buf + 8 * H_test.m + C_B.n + 1 := ⟨_, rfl⟩
  sep_step; have hp0O_eq : p0Off = p0OffV := by wr_linarith only [hp0Off, hp0OffV]
  subst hp0O_eq; clear hp0Off
  sep_step; have hp0R_eq : p0Rot = p0RotV := by wr_linarith only [hp0Rot, hp0OffV, hp0RotV]
  subst hp0R_eq; clear hp0Rot
  sep_step; have hp0N_eq : p0Next = p0NextV := by wr_linarith only [hp0Next, hp0RotV, hp0NextV]
  subst hp0N_eq; clear hp0Next
  sep_step; have hp0Og_eq : p0Orig = p0OrigV := by wr_linarith only [hp0Orig, hp0NextV, hp0OrigV]
  subst hp0Og_eq; clear hp0Orig
  have hsplit_p0 : posRotBufAssn p0Buf C_B.n H_test.m P_0 =
      Assn.list p0Off (posRotOffsets P_0) *
      Assn.list p0Rot P_0.rot.flatten *
      Assn.list p0Next (posRotNextList P_0) *
      Assn.list p0Orig (posRotOrigList P_0) *
      posRotBufRestAssn p0Buf C_B.n H_test.m P_0 := by
    rw [posRotBufAssn_split_4 hP0_nC hP0_mH, ← hp0RotV, ← hp0OffV, ← hp0NextV, ← hp0OrigV]
  sep_apply hsplit_p0; clear hsplit_p0
  -- Invoke `findOuterRim`.
  have hH_vOld_mem := hpure.hH.2.2.1
  have hH_vNew_vOld := hpure.hH.2.2.2.1
  have hH_vOld_vNew := hpure.hH.2.2.2.2.1
  have hemb_len : embR.length = S.graph.n := hpure.hembR ▸ length_embRListStep ..
  have hemb_sites : ∀ v ∈ S.sites, v < embR.length ∧ embR.getD v 0 = embR.getD v 0 :=
    fun v hv => ⟨by rw [hemb_len]; exact hS.2.2 v hv, rfl⟩
  have hgd0 : S.sites.getD 0 0 = S.sites[0]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  have hgd1 : S.sites.getD 1 0 = S.sites[1]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  have hex_d0 : ∃ d_0, d_0 < 2 * P_0.m ∧ P_0.origin d_0 = embR.getD (S.sites.getD 0 0) 0 ∧
      P_0.target d_0 = embR.getD (S.sites.getD 1 0) 0 := by
    have h0B : S.sites.getD 0 0 ∈ B := hB.1 (List.mem_toFinset.mpr (by rw [hgd0]; exact List.getElem_mem _))
    have h1B : S.sites.getD 1 0 ∈ B := hB.1 (List.mem_toFinset.mpr (by rw [hgd1]; exact List.getElem_mem _))
    have hu0 := hH_vOld_vNew _ h0B; dsimp only at hu0
    have hu1 := hH_vOld_vNew _ h1B; dsimp only at hu1
    apply hP0_complete _ hu0.1 _ hu1.1
    right
    rw [hu0.2, hu1.2]
    refine ⟨⟨0, by wr_omega⟩, Or.inl ⟨hgd0, ?_⟩⟩
    have hmod : (0 + 1) % S.sites.length = 1 := Nat.mod_eq_of_lt (by wr_omega)
    rw [hgd1]; simp [hmod]
  have houter_gd : ∀ d_0 (hd_0 : d_0 < 2 * P_0.m),
      P_0.origin d_0 = embR.getD (S.sites.getD 0 0) 0 →
      P_0.target d_0 = embR.getD (S.sites.getD 1 0) 0 →
      ∃ isEven : Bool,
        let f_out : Fin P_0.toMap.F :=
          if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_out = S.sites.length ∧
        ∀ i : Fin S.sites.length,
          origV.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) 0 = S.sites[i] := by
    intro d_0 hd_0 ho ht
    rw [hgd0] at ho; rw [hgd1] at ht
    exact hP0_outer d_0 hd_0 ho ht
  have hp0O : p0Off + P_0.n + 1 < 2 ^ w := by wr_linarith only [hp0_hi, hp0OffV, hP0_nC]
  have hp0O' : p0Off + origV.length + 1 < 2 ^ w := hP0_n ▸ hp0O
  have hp0R : p0Rot + 2 * P_0.m < 2 ^ w := by wr_linarith only [hp0_hi, hp0RotV, hP0_mH]
  have hp0N : p0Next + 2 * P_0.m < 2 ^ w := by wr_linarith only [hp0_hi, hp0NextV, hP0_mH]
  have hp0Og : p0Orig + 2 * P_0.m < 2 ^ w := by wr_linarith only [hp0_hi, hp0OrigV, hP0_mH]
  sep_step from (S, B, origV.length, fun i => origV.getD i 0, fun v => embR.getD v 0, embR, P_0)
    with hrim_ex
  clear hrim hex_d0 houter_gd hH_vOld_mem hH_vNew_vOld hH_vOld_vNew hemb_sites hgd0 hgd1 hp0O' hP0_outer
  obtain ⟨hd0_lt, _, _, hf_len, hf_sites⟩ := hrim_ex
  sep_step -- d0 := rimCode / 2
  sep_step -- isEven := rimCode % 2
  rw [hrimCode,
      show (2 * d_0 + isEven.toNat) / 2 = d_0 by cases isEven with | false => simp | true => simp; wr_omega,
      show (2 * d_0 + isEven.toNat) % 2 = isEven.toNat by cases isEven <;> simp]
  clear hrimCode
  -- Invoke `diskPlanEmit`.
  have hP0_m_le : P_0.m ≤ S.graph.m + 5 * S.graph.n := le_trans hP0_mH hpure.hHm_le
  have hM_len := hpure.hM_len; have hM_set := hpure.hM_set; have hComp := hpure.hComp
  have horigV := hpure.horigV; have horigE := hpure.horigE
  have hCB := hpure.hCB; have hembR := hpure.hembR
  have hfout_ex : ∃ hd0 : d_0 < 2 * P_0.m,
      let f_out0 : Fin P_0.toMap.F :=
        if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_out0 = S.sites.length ∧
      ∀ i : Fin S.sites.length,
        origV.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out0).1 / 2)) 0 = S.sites[i] :=
    ⟨hd0_lt, hf_len, hf_sites⟩
  clear hpure
  sep_step from (S, B, M_B, numC, L, N, origV, origE, embR, C_B, P_0, d_0, isEven)
    with hR_len_le hR_val
  clear hemit hp0O hp0R hp0N hp0Og hfout_ex hd0_lt hf_len hf_sites
  -- Collapse `p0Buf` back into `Assn.block`.
  have hrepack_p0 :
      Assn.list p0Off (posRotOffsets P_0) *
      Assn.list p0Rot P_0.rot.flatten *
      Assn.list p0Next (posRotNextList P_0) *
      Assn.list p0Orig (posRotOrigList P_0) *
      posRotBufRestAssn p0Buf C_B.n H_test.m P_0 ≤
      Assn.block p0Buf (p0BufSpace C_B.n H_test.m) := by
    refine le_trans ?_ (posRotBufAssn_le_block hP0_val)
    rw [posRotBufAssn_split_4 hP0_nC hP0_mH, ← hp0RotV, ← hp0OffV, ← hp0NextV, ← hp0OrigV]
  sep_apply hrepack_p0; clear hrepack_p0
  have hom_le : S.sites.length ≤ S.graph.n := by
    have hsub : S.sites.toFinset ⊆ Finset.range S.graph.n := fun v hv =>
      Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hS.2.1, Finset.card_range] at hcard
    exact hcard
  have hsz : S.size = S.graph.n + S.graph.m := rfl
  sep_step -- return outEnd

end MinorDecomp

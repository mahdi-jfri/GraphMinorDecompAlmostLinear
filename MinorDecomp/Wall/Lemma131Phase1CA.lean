module

public import MinorDecomp.Wall.Lemma131PrepDriver
public import MinorDecomp.Wall.Lemma131Concrete
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Phase-1 Claim 13.A Composed Drivers for Lemma 13.1

Composes the verified Claim 13.A descriptor-building and invocation drivers for Phase 1 of
**Lemma 13.1** (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

- `claim13AFromDesc`: 1-argument descriptor wrapper unpacking the 19 arguments of `claim13AMain`.
- `l131FillCADescHead`, `l131FillCADescTail`, `l131Phase1RunCA`: build the 19-word Claim 13.A
  descriptor for the sliced `Q × Q` subwall `W₀` and invoke `claim13AFromDesc`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

private lemma free_split_p1ca (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

/-! ## 1. `claim13AFromDesc`: 1-Argument Descriptor Wrapper Around `claim13AMain` -/

@[expose] public section

/-- Unpack the 19-word Claim 13.A descriptor `pD` and call `claim13AP`, returning `vEnd`. -/
wram_def claim13AFromDesc (claim13AP : ℕ) (pD) {
  a0 := mem[pD + 0]; a1 := mem[pD + 1]; a2 := mem[pD + 2]; a3 := mem[pD + 3]
  a4 := mem[pD + 4]; a5 := mem[pD + 5]; a6 := mem[pD + 6]; a7 := mem[pD + 7]
  a8 := mem[pD + 8]; a9 := mem[pD + 9]; a10 := mem[pD + 10]; a11 := mem[pD + 11]
  a12 := mem[pD + 12]; a13 := mem[pD + 13]; a14 := mem[pD + 14]; a15 := mem[pD + 15]
  a16 := mem[pD + 16]; a17 := mem[pD + 17]; a18 := mem[pD + 18]
  res := claim13AP(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18)
  return res
}

structure Claim13ADesc where
  a : Claim13AInput
  (g oh vh ov vv ohe hE ove vE bt hp : ℕ)

def Claim13ADesc.words (d : Claim13ADesc) : List ℕ :=
  let Q := claim13AHeight d.a.p d.a.h
  [d.g, d.a.p, d.a.h, Q, claim13AT d.a.p, claim13AStep d.a.p d.a.h, claim13AJ0 d.a.p d.a.h,
   GM13.theorem_9_3_boundK d.a.p, GM13.theorem_7_7_boundL d.a.p,
   d.oh, d.vh, d.ov, d.vv, d.ohe, d.hE, d.ove, d.vE, d.bt, d.hp]

def claim13AFromDescSpec (w C_disk : ℕ) : Spec (ℕ × Claim13ADesc) where
  pre := fun (pD, d) args =>
    let Q := claim13AHeight d.a.p d.a.h
    let B := claim13ABudget C_disk d.a.p d.a.G
    ⌜args = [pD] ∧ pD + 19 < 2 ^ w ∧
      d.g + d.a.G.encode.length < 2 ^ w ∧
      Q < 2 ^ w ∧ claim13AT d.a.p < 2 ^ w ∧ GM13.theorem_7_7_boundL d.a.p < 2 ^ w ∧
      d.oh + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
      d.vh + start (wallHorizVerts d.a.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
      d.ov + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
      d.vv + start (wallVertVerts d.a.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
      d.ohe + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
      d.hE + start (wallHorizEdges d.a.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
      d.ove + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
      d.vE + start (wallVertEdges d.a.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
      d.bt + Q * (2 * Q) < 2 ^ w ∧
      d.hp + B + d.a.rem < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pD d.words * Assn.list d.g d.a.G.encode *
    wallReadAssn d.oh d.vh d.ohe d.hE d.ov d.vv d.ove d.vE d.bt Q
      (wallHorizVerts d.a.W) (wallHorizEdges d.a.W) (wallVertVerts d.a.W) (wallVertEdges d.a.W)
      (wallBranchTable d.a.W) *
    Assn.free d.hp (B + d.a.rem) * $ ((B + 220 : ℕ) : ℤ)
  post := fun (pD, d) args vEnd =>
    let Q := claim13AHeight d.a.p d.a.h
    let B := claim13ABudget C_disk d.a.p d.a.G
    ⨆ (zCnt : ℕ) (pZList : ℕ) (pMz : ℕ) (flatCnt : ℕ) (pOutTbl : ℕ)
      (Z : Finset ℕ) (zList : List ℕ) (mz : List ℕ) (outTbl : List ℕ) (slots : List FlatRendSlot),
      ⌜args = [pD] ∧
        vEnd ≤ d.hp + B ∧
        pZList + zList.length < 2 ^ w ∧ pMz + d.a.G.n < 2 ^ w ∧ pOutTbl + outTbl.length < 2 ^ w ∧
        zCnt ≤ d.a.p.choose 2 ∧ Z.card = zCnt ∧ (∀ v ∈ Z, v < d.a.G.n) ∧
        zList.length = d.a.p.choose 2 ∧
        (∀ i : Fin zCnt, zList.getD i.1 0 ∈ Z) ∧
        Function.Injective (fun i : Fin zCnt => zList.getD i.1 0) ∧
        mz.length = d.a.G.n ∧ (∀ v < d.a.G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z) ∧
        markSet mz = (Z : Set ℕ) ∧
        flatCnt ≤ d.a.p * d.a.p ∧ outTbl.length = 4 * (d.a.p * d.a.p) ∧
        ∃ sel : Fin flatCnt → Fin (claim13AT d.a.p),
          StrictMono sel ∧
          FlatOutTblValid d.a.p d.a.h flatCnt sel slots outTbl ∧
          (∀ (i : Fin flatCnt) (hi : i.1 < slots.length),
            ∃ hdz_int : Disjoint (candSubwallInterior d.a.hh d.a.W (sel i)).verts (Z : Set ℕ),
              FlatRendSlotValid w C_disk d.a.hh d.a.W Z (sel i) hdz_int (slots[i.1]'hi)) ∧
          (¬ (Wall.completeGraph d.a.p).HasMinor d.a.G →
            ∃ (hfc : flatCnt = d.a.p ^ 2),
              let W_sub : Fin (d.a.p ^ 2) → Wall d.a.G d.a.h d.a.h :=
                fun i => candSubwallInterior d.a.hh d.a.W (sel (i.cast hfc.symm))
              ∃ hdisjZ : ∀ i : Fin (d.a.p ^ 2), Disjoint (W_sub i).verts (Z : Set ℕ),
                Pairwise (fun i j : Fin (d.a.p ^ 2) => Disjoint (W_sub i).verts (W_sub j).verts) ∧
                (∀ i : Fin (d.a.p ^ 2), (W_sub i).IsProperSubwall d.a.W) ∧
                (∀ i : Fin (d.a.p ^ 2), ((W_sub i).toDeleteVerts (hdisjZ i)).IsFlat) ∧
                (∀ i : Fin (d.a.p ^ 2),
                  ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts ∩ d.a.W.verts ⊆ (W_sub i).verts) ∧
                Pairwise (fun i j : Fin (d.a.p ^ 2) =>
                  Disjoint ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts
                           ((W_sub j).toDeleteVerts (hdisjZ j)).compassVerts))⌝ *
      Assn.list pD d.words * Assn.list d.g d.a.G.encode *
      wallReadAssn d.oh d.vh d.ohe d.hE d.ov d.vv d.ove d.vE d.bt Q
        (wallHorizVerts d.a.W) (wallHorizEdges d.a.W) (wallVertVerts d.a.W) (wallVertEdges d.a.W)
        (wallBranchTable d.a.W) *
      (d.hp ↦ zCnt) * (d.hp + 1 ↦ pZList) * (d.hp + 2 ↦ pMz) *
      (d.hp + 3 ↦ flatCnt) * (d.hp + 4 ↦ pOutTbl) *
      Assn.list pZList zList * Assn.list pMz mz * Assn.list pOutTbl outTbl *
      flatRenditionsAssn (deleteVertsGraph d.a.G Z) slots *
      Assn.free vEnd d.a.rem

end

public theorem claim13AFromDesc_meets {w C_disk : ℕ} {p : Program} {f claim13AP : ℕ}
    (hp : p.procs[f]? = some (claim13AFromDesc claim13AP))
    (hCA : Meets w p claim13AP (claim13ASpec w C_disk)) :
    Meets w p f (claim13AFromDescSpec w C_disk) := by
  sep_enter ⟨pD, ⟨a, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp0⟩⟩ with
    hpD hg hQ ht hl h1 h2 h3 h4 h5 h6 h7 h8 h9 hhp hw4
  let Q := claim13AHeight a.p a.h
  have hwra : wallReadAssn oh vh ohe hE ov vv ove vE bt Q
      (wallHorizVerts a.W) (wallHorizEdges a.W) (wallVertVerts a.W) (wallVertEdges a.W)
      (wallBranchTable a.W) =
      Assn.adj oh vh (Q * (2 * Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ohe hE (Q * (2 * Q - 1)) (wallHorizEdges a.W) *
      Assn.adj ov vv ((Q - 1) * (2 * Q)) (wallVertVerts a.W) *
      Assn.adj ove vE ((Q - 1) * (2 * Q)) (wallVertEdges a.W) *
      Assn.list bt (wallBranchTable a.W) := rfl
  sep_apply hwra
  have hdw : (Claim13ADesc.mk a g oh vh ov vv ohe hE ove vE bt hp0).words =
      [g, a.p, a.h, Q, claim13AT a.p, claim13AStep a.p a.h, claim13AJ0 a.p a.h,
       GM13.theorem_9_3_boundK a.p, GM13.theorem_7_7_boundL a.p,
       oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp0] := rfl
  sep_apply (congrArg (Assn.list pD) hdw)
  sep_step; try subst a0; sep_step; try subst a1; sep_step; try subst a2; sep_step; try subst a3
  sep_step; try subst a4; sep_step; try subst a5; sep_step; try subst a6; sep_step; try subst a7
  sep_step; try subst a8; sep_step; try subst a9; sep_step; try subst a10; sep_step; try subst a11
  sep_step; try subst a12; sep_step; try subst a13; sep_step; try subst a14; sep_step; try subst a15
  sep_step; try subst a16; sep_step; try subst a17; sep_step; try subst a18
  sep_step from a
  sep_apply (congrArg (Assn.list pD) hdw.symm)
  sep_apply hwra.symm
  sep_step

/-! ## 3. Running Claim 13.A: `l131FillCADescHead`, `l131FillCADescTail`, `l131Phase1RunCA` -/

@[expose] public section

/-- Copy `[g, p, 6σ+21, Q, t, step, j0, k, l]` from `pIn` into `pCADesc[0..8]`. -/
wram_def l131FillCADescHead (pIn, pCADesc) {
  a := mem[pIn + 0]; mem[pCADesc + 0] := a
  a := mem[pIn + 1]; mem[pCADesc + 1] := a
  s := mem[pIn + 2]; a := s + s + s + s + s + s + 21; mem[pCADesc + 2] := a
  a := mem[pIn + 4]; mem[pCADesc + 3] := a
  a := mem[pIn + 5]; mem[pCADesc + 4] := a
  a := mem[pIn + 6]; mem[pCADesc + 5] := a
  a := mem[pIn + 7]; mem[pCADesc + 6] := a
  a := mem[pIn + 8]; mem[pCADesc + 7] := a
  a := mem[pIn + 9]; mem[pCADesc + 8] := a
  return 0
}

/-- Copy `[dOH, dVH, dOV, dVV, dOHE, dHE, dOVE, dVE, dBT, pCADesc + 19]` from `pW0` into `pCADesc[9..18]`. -/
wram_def l131FillCADescTail (pW0, pCADesc) {
  pT := pCADesc + 9
  a := mem[pW0 + 0]; mem[pT + 0] := a; a := mem[pW0 + 1]; mem[pT + 1] := a
  a := mem[pW0 + 4]; mem[pT + 2] := a; a := mem[pW0 + 5]; mem[pT + 3] := a
  a := mem[pW0 + 2]; mem[pT + 4] := a; a := mem[pW0 + 3]; mem[pT + 5] := a
  a := mem[pW0 + 6]; mem[pT + 6] := a; a := mem[pW0 + 7]; mem[pT + 7] := a
  a := mem[pW0 + 8]; mem[pT + 8] := a
  a := pCADesc + 19; mem[pT + 9] := a
  return a
}

/-- Build the 19-word Claim 13.A descriptor at `pW0[9]` and invoke `caDescP`, writing
`[pCAHp, vEnd]` to `pOut` and returning `vEnd`. -/
wram_def l131Phase1RunCA (fillHeadP fillTailP caDescP : ℕ) (pIn, pW0, pOut) {
  pCADesc := mem[pW0 + 9]
  tmp := fillHeadP(pIn, pCADesc)
  pCAHp := fillTailP(pW0, pCADesc)
  vEnd := caDescP(pCADesc)
  mem[pOut + 0] := pCAHp; mem[pOut + 1] := vEnd
  return vEnd
}

structure L131RunCAInput where
  G : Graph
  hG : G.IsValid
  (p σ H : ℕ)
  hσ : 10 ≤ σ
  W₀ : Wall G (wallStateHeight p σ) (wallStateHeight p σ)
  (g oh vh ov vv ohe hE ove vE bt pBase : ℕ)
  (dOH dVH dOHE dHE dOV dVV dOVE dVE dBT pBufCA remAfter : ℕ)

def L131RunCAInput.inWords (s : L131RunCAInput) : List ℕ :=
  let h := 6 * s.σ + 21
  let Q := claim13AHeight s.p h
  [s.g, s.p, s.σ, s.H, Q, claim13AT s.p, claim13AStep s.p h, claim13AJ0 s.p h,
   GM13.theorem_9_3_boundK s.p, GM13.theorem_7_7_boundL s.p,
   s.oh, s.vh, s.ov, s.vv, s.ohe, s.hE, s.ove, s.vE, s.bt, s.pBase]

def L131RunCAInput.w0Words (s : L131RunCAInput) : List ℕ :=
  [s.dOH, s.dVH, s.dOHE, s.dHE, s.dOV, s.dVV, s.dOVE, s.dVE, s.dBT, s.pBufCA]

def l131FillCADescHeadSpec (w : ℕ) : Spec (L131RunCAInput × ℕ) where
  pre := fun (s, pIn) args =>
    let Q := wallStateHeight s.p s.σ
    ⌜args = [pIn, s.pBufCA] ∧ pIn + 20 < 2 ^ w ∧ s.pBufCA + 9 < 2 ^ w ∧ Q < 2 ^ w⌝ *
    Assn.list pIn s.inWords * Assn.free s.pBufCA 9
  post := fun (s, pIn) args ret =>
    let h := 6 * s.σ + 21
    let Q := wallStateHeight s.p s.σ
    ⌜args = [pIn, s.pBufCA] ∧ ret = 0⌝ *
    Assn.list pIn s.inWords *
    Assn.list s.pBufCA [s.g, s.p, h, Q, claim13AT s.p, claim13AStep s.p h, claim13AJ0 s.p h,
      GM13.theorem_9_3_boundK s.p, GM13.theorem_7_7_boundL s.p]

def l131FillCADescTailSpec (w : ℕ) : Spec (L131RunCAInput × ℕ) where
  pre := fun (s, pW0) args =>
    ⌜args = [pW0, s.pBufCA] ∧ pW0 + 10 < 2 ^ w ∧ s.pBufCA + 19 < 2 ^ w⌝ *
    Assn.list pW0 s.w0Words * Assn.free (s.pBufCA + 9) 10
  post := fun (s, pW0) args ret =>
    ⌜args = [pW0, s.pBufCA] ∧ ret = s.pBufCA + 19⌝ *
    Assn.list pW0 s.w0Words *
    Assn.list (s.pBufCA + 9) [s.dOH, s.dVH, s.dOV, s.dVV, s.dOHE, s.dHE, s.dOVE, s.dVE, s.dBT, s.pBufCA + 19]

def l131Phase1RunCASpec (w C_disk : ℕ) : Spec L131RunCAInput where
  pre := fun s args =>
    let Q := wallStateHeight s.p s.σ
    let B := claim13ABudget C_disk s.p s.G
    ⨆ (pIn : ℕ) (pW0 : ℕ) (pOut : ℕ),
      ⌜args = [pIn, pW0, pOut] ∧
        pIn + 20 < 2 ^ w ∧ pW0 + 10 < 2 ^ w ∧ pOut + 2 < 2 ^ w ∧
        s.g + s.G.encode.length < 2 ^ w ∧
        Q < 2 ^ w ∧ claim13AT s.p < 2 ^ w ∧ GM13.theorem_7_7_boundL s.p < 2 ^ w ∧
        s.dOH + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        s.dVH + start (wallHorizVerts s.W₀) (Q * (2 * Q - 1)) < 2 ^ w ∧
        s.dOV + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        s.dVV + start (wallVertVerts s.W₀) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        s.dOHE + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        s.dHE + start (wallHorizEdges s.W₀) (Q * (2 * Q - 1)) < 2 ^ w ∧
        s.dOVE + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
        s.dVE + start (wallVertEdges s.W₀) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
        s.dBT + Q * (2 * Q) < 2 ^ w ∧
        s.pBufCA + 19 + B + s.remAfter < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list pIn s.inWords * Assn.list pW0 s.w0Words * Assn.free pOut 2 *
      Assn.list s.g s.G.encode *
      wallReadAssn s.dOH s.dVH s.dOHE s.dHE s.dOV s.dVV s.dOVE s.dVE s.dBT Q
        (wallHorizVerts s.W₀) (wallHorizEdges s.W₀) (wallVertVerts s.W₀) (wallVertEdges s.W₀)
        (wallBranchTable s.W₀) *
      Assn.free s.pBufCA (19 + B + s.remAfter) * $ ((B + 700 : ℕ) : ℤ)
  post := fun s args vEnd =>
    let h := 6 * s.σ + 21
    let Q := wallStateHeight s.p s.σ
    let B := claim13ABudget C_disk s.p s.G
    let pCAHp := s.pBufCA + 19
    ⨆ (pIn : ℕ) (pW0 : ℕ) (pOut : ℕ)
      (zCnt : ℕ) (pZList : ℕ) (pMz : ℕ) (flatCnt : ℕ) (pOutTbl : ℕ)
      (Z : Finset ℕ) (zList : List ℕ) (mz : List ℕ) (outTbl : List ℕ) (slots : List FlatRendSlot),
      ⌜args = [pIn, pW0, pOut] ∧
        vEnd ≤ pCAHp + B ∧
        pZList + zList.length < 2 ^ w ∧ pMz + s.G.n < 2 ^ w ∧ pOutTbl + outTbl.length < 2 ^ w ∧
        zCnt ≤ s.p.choose 2 ∧ Z.card = zCnt ∧ (∀ v ∈ Z, v < s.G.n) ∧
        zList.length = s.p.choose 2 ∧
        (∀ i : Fin zCnt, zList.getD i.1 0 ∈ Z) ∧
        Function.Injective (fun i : Fin zCnt => zList.getD i.1 0) ∧
        mz.length = s.G.n ∧ (∀ v < s.G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z) ∧
        markSet mz = (Z : Set ℕ) ∧
        flatCnt ≤ s.p * s.p ∧ outTbl.length = 4 * (s.p * s.p) ∧
        ∃ sel : Fin flatCnt → Fin (claim13AT s.p),
          StrictMono sel ∧
          FlatOutTblValid s.p h flatCnt sel slots outTbl ∧
          (∀ (i : Fin flatCnt) (hi : i.1 < slots.length),
            ∃ hdz_int : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ h) s.W₀ (sel i)).verts (Z : Set ℕ),
              FlatRendSlotValid w C_disk (by wr_omega : 3 ≤ h) s.W₀ Z (sel i) hdz_int (slots[i.1]'hi)) ∧
          (¬ (Wall.completeGraph s.p).HasMinor s.G → flatCnt = s.p ^ 2)⌝ *
      Assn.list pIn s.inWords * Assn.list pW0 s.w0Words * Assn.list pOut [pCAHp, vEnd] *
      Assn.list s.g s.G.encode *
      wallReadAssn s.dOH s.dVH s.dOHE s.dHE s.dOV s.dVV s.dOVE s.dVE s.dBT Q
        (wallHorizVerts s.W₀) (wallHorizEdges s.W₀) (wallVertVerts s.W₀) (wallVertEdges s.W₀)
        (wallBranchTable s.W₀) *
      (pCAHp ↦ zCnt) * (pCAHp + 1 ↦ pZList) * (pCAHp + 2 ↦ pMz) *
      (pCAHp + 3 ↦ flatCnt) * (pCAHp + 4 ↦ pOutTbl) *
      Assn.list pZList zList * Assn.list pMz mz * Assn.list pOutTbl outTbl *
      flatRenditionsAssn (deleteVertsGraph s.G Z) slots *
      Assn.free vEnd s.remAfter

end

public theorem l131FillCADescHead_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillCADescHead) :
    Meets w p f ((l131FillCADescHeadSpec w).withCost fun _ _ => 200) := by
  sep_enter ⟨s, pIn⟩ with hpIn hpB hQ
  wr_set h := 6 * s.σ + 21; wr_set Q := wallStateHeight s.p s.σ
  have hh_lt : h < 2 ^ w := by
    have h1 := claim13AHeight_sub_one_ge s.p h
    have h2 : h ≤ claim13AStep s.p h := by unfold claim13AStep; wr_omega
    have h3 : h ≤ (claim13AT s.p + 1) * claim13AStep s.p h := le_trans h2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hQeq : Q = claim13AHeight s.p h := rfl; wr_omega
  have hW : s.inWords =
      [s.g, s.p, s.σ, s.H, Q, claim13AT s.p, claim13AStep s.p h, claim13AJ0 s.p h,
       GM13.theorem_9_3_boundK s.p, GM13.theorem_7_7_boundL s.p,
       s.oh, s.vh, s.ov, s.vv, s.ohe, s.hE, s.ove, s.vE, s.bt, s.pBase] := rfl
  sep_apply (congrArg (Assn.list pIn) hW)
  sep_apply (show Assn.free s.pBufCA 9 = Assn.list s.pBufCA (List.replicate 9 0) from rfl)
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst s_1); sep_step; subst a; rw [show s.σ + s.σ + s.σ + s.σ + s.σ + s.σ + 21 = h by wr_omega]; sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_apply (congrArg (Assn.list pIn) hW.symm)
  sep_step

public theorem l131FillCADescTail_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillCADescTail) :
    Meets w p f ((l131FillCADescTailSpec w).withCost fun _ _ => 200) := by
  sep_enter ⟨s, pW0⟩ with hpW0 hpB
  have hW : s.w0Words = [s.dOH, s.dVH, s.dOHE, s.dHE, s.dOV, s.dVV, s.dOVE, s.dVE, s.dBT, s.pBufCA] := rfl
  sep_apply (congrArg (Assn.list pW0) hW)
  sep_apply (show Assn.free (s.pBufCA + 9) 10 = Assn.list (s.pBufCA + 9) (List.replicate 10 0) from rfl)
  sep_step; (try subst pT)
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_step; (try subst a); sep_step; sep_step; (try subst a); sep_step
  sep_apply (congrArg (Assn.list pW0) hW.symm)
  sep_step

public theorem l131Phase1RunCA_meets {w C_disk : ℕ} {p : Program} {f fillHeadP fillTailP caDescP : ℕ}
    (hp : p.procs[f]? = some (l131Phase1RunCA fillHeadP fillTailP caDescP))
    (hFH : Meets w p fillHeadP ((l131FillCADescHeadSpec w).withCost fun _ _ => 200))
    (hFT : Meets w p fillTailP ((l131FillCADescTailSpec w).withCost fun _ _ => 200))
    (hCA : Meets w p caDescP (claim13AFromDescSpec w C_disk)) :
    Meets w p f (l131Phase1RunCASpec w C_disk) := by
  sep_enter s with hpIn hpW0 hpOut hg hQ ht hl h1 h2 h3 h4 h5 h6 h7 h8 h9 hpB hw4
  wr_set h := 6 * s.σ + 21; wr_set Q := wallStateHeight s.p s.σ
  wr_set B := claim13ABudget C_disk s.p s.G; wr_set pCAHp := s.pBufCA + 19
  have hsp : Assn.free s.pBufCA (19 + B + s.remAfter) =
      Assn.free s.pBufCA 9 * Assn.free (s.pBufCA + 9) 10 * Assn.free pCAHp (B + s.remAfter) := by
    have h1 := free_split_p1ca s.pBufCA 9 (10 + (B + s.remAfter))
    have h2 := free_split_p1ca (s.pBufCA + 9) 10 (B + s.remAfter)
    rw [show 19 + B + s.remAfter = 9 + (10 + (B + s.remAfter)) by wr_omega, h1, h2]
    simp only [pCAHp, Nat.add_assoc, mul_assoc]
  sep_apply hsp
  have hW0 : s.w0Words = [s.dOH, s.dVH, s.dOHE, s.dHE, s.dOV, s.dVV, s.dOVE, s.dVE, s.dBT, s.pBufCA] := rfl
  sep_apply (congrArg (Assn.list pW0) hW0)
  sep_step; try subst pCADesc
  sep_apply (congrArg (Assn.list pW0) hW0.symm)
  sep_step from (s, pIn)
  sep_step from (s, pW0)
  try subst pCAHp_1
  let caDesc : Claim13ADesc :=
    ⟨⟨s.G, s.hG, s.p, h, by wr_omega, s.W₀, s.remAfter⟩,
      s.g, s.dOH, s.dVH, s.dOV, s.dVV, s.dOHE, s.dHE, s.dOVE, s.dVE, s.dBT, pCAHp⟩
  have hjoin : Assn.list s.pBufCA [s.g, s.p, h, Q, claim13AT s.p, claim13AStep s.p h, claim13AJ0 s.p h,
        GM13.theorem_9_3_boundK s.p, GM13.theorem_7_7_boundL s.p] *
      Assn.list (s.pBufCA + 9) [s.dOH, s.dVH, s.dOV, s.dVV, s.dOHE, s.dHE, s.dOVE, s.dVE, s.dBT, pCAHp] =
      Assn.list s.pBufCA caDesc.words := by
    rw [show s.pBufCA + 9 = s.pBufCA + ([s.g, s.p, h, Q, claim13AT s.p, claim13AStep s.p h, claim13AJ0 s.p h,
        GM13.theorem_9_3_boundK s.p, GM13.theorem_7_7_boundL s.p] : List ℕ).length from rfl,
      ← Assn.list_append]; rfl
  have hwra_eq : wallReadAssn s.dOH s.dVH s.dOHE s.dHE s.dOV s.dVV s.dOVE s.dVE s.dBT Q
        (wallHorizVerts s.W₀) (wallHorizEdges s.W₀) (wallVertVerts s.W₀) (wallVertEdges s.W₀)
        (wallBranchTable s.W₀) =
      wallReadAssn caDesc.oh caDesc.vh caDesc.ohe caDesc.hE caDesc.ov caDesc.vv caDesc.ove caDesc.vE caDesc.bt
        (claim13AHeight caDesc.a.p caDesc.a.h) (wallHorizVerts caDesc.a.W) (wallHorizEdges caDesc.a.W)
        (wallVertVerts caDesc.a.W) (wallVertEdges caDesc.a.W) (wallBranchTable caDesc.a.W) := rfl
  sep_apply hjoin; sep_apply hwra_eq
  -- wall bounds in the form expected by Claim 13.A
  have hQ' : claim13AHeight caDesc.a.p caDesc.a.h < 2 ^ w := hQ
  have h1' : caDesc.oh + claim13AHeight caDesc.a.p caDesc.a.h * (2 * claim13AHeight caDesc.a.p caDesc.a.h - 1) + 1 < 2 ^ w := h1
  have h2' : caDesc.vh + start (wallHorizVerts caDesc.a.W) (claim13AHeight caDesc.a.p caDesc.a.h * (2 * claim13AHeight caDesc.a.p caDesc.a.h - 1)) < 2 ^ w := h2
  have h3' : caDesc.ov + (claim13AHeight caDesc.a.p caDesc.a.h - 1) * (2 * claim13AHeight caDesc.a.p caDesc.a.h) + 1 < 2 ^ w := h3
  have h4' : caDesc.vv + start (wallVertVerts caDesc.a.W) ((claim13AHeight caDesc.a.p caDesc.a.h - 1) * (2 * claim13AHeight caDesc.a.p caDesc.a.h)) < 2 ^ w := h4
  have h5' : caDesc.ohe + claim13AHeight caDesc.a.p caDesc.a.h * (2 * claim13AHeight caDesc.a.p caDesc.a.h - 1) + 1 < 2 ^ w := h5
  have h6' : caDesc.hE + start (wallHorizEdges caDesc.a.W) (claim13AHeight caDesc.a.p caDesc.a.h * (2 * claim13AHeight caDesc.a.p caDesc.a.h - 1)) < 2 ^ w := h6
  have h7' : caDesc.ove + (claim13AHeight caDesc.a.p caDesc.a.h - 1) * (2 * claim13AHeight caDesc.a.p caDesc.a.h) + 1 < 2 ^ w := h7
  have h8' : caDesc.vE + start (wallVertEdges caDesc.a.W) ((claim13AHeight caDesc.a.p caDesc.a.h - 1) * (2 * claim13AHeight caDesc.a.p caDesc.a.h)) < 2 ^ w := h8
  have h9' : caDesc.bt + claim13AHeight caDesc.a.p caDesc.a.h * (2 * claim13AHeight caDesc.a.p caDesc.a.h) < 2 ^ w := h9
  sep_step from (s.pBufCA, caDesc)
  sep_apply hwra_eq.symm
  sep_apply (show Assn.free pOut 2 = Assn.list pOut (List.replicate 2 0) from rfl)
  sep_step; sep_step
  sep_apply (show Assn.list pOut (((List.replicate 2 0).set 0 pCAHp).set 1 vEnd) =
      Assn.list pOut [pCAHp, vEnd] from rfl)
  sep_step
  · dsimp only [B, caDesc]; wr_omega
  · rcases h_16 with ⟨sel, hs1, hs2, hs3, hs4⟩
    exact ⟨sel, hs1, hs2, hs3, fun hnk => by rcases hs4 hnk with ⟨hfc, _⟩; exact hfc⟩

end MinorDecomp.Wall

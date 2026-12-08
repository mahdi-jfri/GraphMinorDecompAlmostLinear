module

public import MinorDecomp.Nest.L107ChildPrepSetsV
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# W2 Edge Opening-Set Loop Builders (`L107ChildPrepSets`)

Verified deterministic Word-RAM edge-set loop helpers for `l107ChildBuildOpeningSets`:

1. `l107BuildHoleE`: builds `eList = l107ChildSetList G.m A` and its exact inverse table
   `eInv = l107ChildInvTable G.m eList`.
2. `l107BuildCtrE`: builds `E_ctr = setList G.m A` and its `0/1` mask `eCtrMask`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep
open scoped Classical

/-! ## 4. `l107BuildHoleE` -/

@[expose] public section

/-- Build `eList = l107ChildSetList G.m A` and its exact inverse table `eInv` for a hole-edge set.
-/
wram_def l107BuildHoleE (checkHoleP fixupP : ℕ) (nE, o1, gEdgesP, regEP, coreEP, z2P, sideP, eListP, eInvP) {
  len := 0
  for e in 0 .. nE {
    r := mem[regEP + e]
    keep := 0
    if r == 0 {
      keep := mem[coreEP + e]
    } else {
      e2 := e + e
      u := mem[gEdgesP + e2]
      v := mem[gEdgesP + (e2 + 1)]
      zu := mem[z2P + u]
      zv := mem[z2P + v]
      su := mem[sideP + u]
      keep := checkHoleP(1, 0, zu, zv, su, o1)
    }
    if keep == 1 {
      mem[eListP + len] := e
      len := len + 1
      mem[eInvP + e] := len
    }
  }
  tmp := fixupP(eInvP, nE, len)
  return len
}

def l107BuildHoleECost (nE : ℕ) : ℕ := 200 * nE + 100

structure L107HoleEInput where
  G : Graph
  o1 : ℕ
  regE : List ℕ
  coreE : List ℕ
  z2 : List ℕ
  side : List ℕ
  A : Set ℕ

def l107BuildHoleESpec (w : ℕ) : Spec L107HoleEInput where
  pre := fun s args =>
    let gFlat := s.G.edges.flatMap fun p => [p.1, p.2]
    ⨆ (pEdges : ℕ) (pReg : ℕ) (pCore : ℕ) (pZ2 : ℕ) (pSide : ℕ) (pList : ℕ) (pInv : ℕ),
      ⌜args = [s.G.m, s.o1, pEdges, pReg, pCore, pZ2, pSide, pList, pInv] ∧ 4 < 2 ^ w ∧
        s.o1 < 2 ^ w ∧
        s.regE.length = s.G.m ∧ (∀ e < s.G.m, s.regE.getD e 0 = 0 ∨ s.regE.getD e 0 = 1) ∧
        s.coreE.length = s.G.m ∧ (∀ e < s.G.m, s.coreE.getD e 0 = 0 ∨ s.coreE.getD e 0 = 1) ∧
        s.z2.length = s.G.n ∧ (∀ v < s.G.n, s.z2.getD v 0 = 0 ∨ s.z2.getD v 0 = 1) ∧
        s.side.length = s.G.n ∧
        (∀ e (he : e < s.G.m), s.regE.getD e 0 = 1 →
          (s.G.edge ⟨e, he⟩).1 < s.G.n ∧ (s.G.edge ⟨e, he⟩).2 < s.G.n) ∧
        (∀ e (he : e < s.G.m), e ∈ s.A ↔
          (s.regE.getD e 0 = 0 ∧ s.coreE.getD e 0 = 1) ∨
          (s.regE.getD e 0 = 1 ∧ s.z2.getD (s.G.edge ⟨e, he⟩).1 0 = 0 ∧
            s.z2.getD (s.G.edge ⟨e, he⟩).2 0 = 0 ∧
            s.side.getD (s.G.edge ⟨e, he⟩).1 0 = s.o1)) ∧
        pEdges + 2 * s.G.m < 2 ^ w ∧ pReg + s.G.m < 2 ^ w ∧ pCore + s.G.m < 2 ^ w ∧
        pZ2 + s.G.n < 2 ^ w ∧ pSide + s.G.n < 2 ^ w ∧
        pList + s.G.m < 2 ^ w ∧ pInv + s.G.m < 2 ^ w⌝ *
      Assn.list pEdges gFlat * Assn.list pReg s.regE * Assn.list pCore s.coreE *
      Assn.list pZ2 s.z2 * Assn.list pSide s.side * Assn.free pList s.G.m * Assn.free pInv s.G.m
  post := fun s args ret =>
    let gFlat := s.G.edges.flatMap fun p => [p.1, p.2]
    let xs := l107ChildSetList s.G.m s.A
    ⨆ (pEdges : ℕ) (pReg : ℕ) (pCore : ℕ) (pZ2 : ℕ) (pSide : ℕ) (pList : ℕ) (pInv : ℕ),
      ⌜args = [s.G.m, s.o1, pEdges, pReg, pCore, pZ2, pSide, pList, pInv] ∧ ret = xs.length⌝ *
      Assn.list pEdges gFlat * Assn.list pReg s.regE * Assn.list pCore s.coreE *
      Assn.list pZ2 s.z2 * Assn.list pSide s.side *
      Assn.list pList xs * Assn.free (pList + xs.length) (s.G.m - xs.length) *
      Assn.list pInv (l107ChildInvTable s.G.m xs)

end

set_option maxHeartbeats 400000 in
public theorem l107BuildHoleE_meets {w : ℕ} {p : Program} {f checkHoleP fixupP : ℕ}
    (hp : p.procs[f]? = some (l107BuildHoleE checkHoleP fixupP))
    (hChk : Meets w p checkHoleP ((l107CheckHoleSpec w).withCost fun _ _ => l107CheckHoleCost))
    (hFix : Meets w p fixupP ((l107FixupInvSpec w).withCost fun s _ => l107FixupInvCost s.1.length)) :
    Meets w p f ((l107BuildHoleESpec w).withCost fun s _ => l107BuildHoleECost s.G.m) := by
  sep_enter s with hw4 ho1 hregL hregB hcoreL hcoreB hz2L hz2B hsideL hends hAiff
    hpEdges hpReg hpCore hpZ2 hpSide hpList hpInv
  rcases s with ⟨G, o1, regE, coreE, z2, side, A⟩
  dsimp only [l107BuildHoleECost] at *
  have hgLen := l107p_graph_edgesFlat_length G
  sep_step
  have hinitL : Assn.free pList G.m =
      Assn.list pList (l107FilterPref 0 A) * Assn.free (pList + (l107FilterPref 0 A).length) (G.m - (l107FilterPref 0 A).length) := by
    simp [l107FilterPref_zero]
  have hinitI : Assn.free pInv G.m = Assn.list pInv (l107InvPlusPref G.m 0 A) := by
    rw [l107InvPlusPref_zero]; rfl
  sep_apply hinitL; sep_apply hinitI
  sep_for (fun e (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[G.m, o1, pEdges, pReg, pCore, pZ2, pSide, pList, pInv, (l107FilterPref e A).length, e,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
      st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2, 0],
     e ≤ G.m,
     130 * (G.m - e) + 55 * G.m + 60,
     [Assn.list pEdges (G.edges.flatMap fun p => [p.1, p.2]),
      Assn.list pReg regE, Assn.list pCore coreE, Assn.list pZ2 z2, Assn.list pSide side,
      Assn.list pList (l107FilterPref e A),
      Assn.free (pList + (l107FilterPref e A).length) (G.m - (l107FilterPref e A).length),
      Assn.list pInv (l107InvPlusPref G.m e A)]⟩) with st
  · have he : e < G.m := by wr_omega
    have hflen := l107FilterPref_length_le e A
    have hinvL := l107InvPlusPref_length G.m e A
    have hrb := hregB e he; have hcb := hcoreB e he; have heA_iff := hAiff e he
    rw [List.getD_eq_getElem regE 0 (by wr_omega)] at hrb heA_iff
    rw [List.getD_eq_getElem coreE 0 (by wr_omega)] at hcb heA_iff
    sep_step; sep_step
    sep_step
    · sep_step
      sep_step
      · have heA : e ∈ A := heA_iff.mpr (Or.inl ⟨hcond, hcond_1⟩)
        have hrem : 0 < G.m - (l107FilterPref e A).length := by wr_omega
        sep_apply (l107p_list_extend_zero pList (l107FilterPref e A) (G.m - (l107FilterPref e A).length) hrem)
        sep_step; sep_step; (try subst len)
        rw [l107p_set_snoc_zero, ← l107FilterPref_succ_pos heA]
        have hlen_next : (l107FilterPref (e + 1) A).length = (l107FilterPref e A).length + 1 := by
          rw [l107FilterPref_succ_pos heA]; simp
        rw [show pList + (l107FilterPref e A).length + 1 = pList + (l107FilterPref (e + 1) A).length by wr_omega,
          show G.m - (l107FilterPref e A).length - 1 = G.m - (l107FilterPref (e + 1) A).length by wr_omega]
        sep_step
        exact l107InvPlusPref_succ_pos he heA
      · have heNotA : e ∉ A := by
          intro h; rcases heA_iff.mp h with ⟨_, hc1⟩ | ⟨hr1, _⟩ <;> wr_omega
        rw [← l107FilterPref_succ_neg heNotA, l107InvPlusPref_succ_neg heNotA]
        sep_step
    · have hr1 : regE[e]'(by wr_omega) = 1 := by wr_omega
      have hr1D : regE.getD e 0 = 1 := by rwa [List.getD_eq_getElem regE 0 (by wr_omega)]
      have ⟨hu_lt, hv_lt⟩ := hends e he hr1D
      have hfst : (G.edges.flatMap fun p => [p.1, p.2])[e + e]'(by wr_omega) = (G.edge ⟨e, he⟩).1 := by
        rw [← List.getD_eq_getElem _ 0 (by wr_omega), show e + e = 2 * e by wr_omega]
        exact l107p_graph_edgesFlat_getD_fst G he
      have hsnd : (G.edges.flatMap fun p => [p.1, p.2])[e + e + 1]'(by wr_omega) = (G.edge ⟨e, he⟩).2 := by
        rw [← List.getD_eq_getElem _ 0 (by wr_omega), show e + e = 2 * e by wr_omega]
        exact l107p_graph_edgesFlat_getD_snd G he
      have hzub := hz2B _ hu_lt; have hzvb := hz2B _ hv_lt
      rw [List.getD_eq_getElem z2 0 (by wr_omega)] at hzub heA_iff
      rw [List.getD_eq_getElem z2 0 (by wr_omega)] at hzvb heA_iff
      rw [List.getD_eq_getElem side 0 (by wr_omega)] at heA_iff
      sep_step; sep_step
      sep_step; sep_step; (try subst u); rw [hfst]
      sep_step; sep_step; (try subst v); rw [hsnd]
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      sep_step from ((1, 0, z2[(G.edge ⟨e, he⟩).1]'(by wr_omega), z2[(G.edge ⟨e, he⟩).2]'(by wr_omega),
        side[(G.edge ⟨e, he⟩).1]'(by wr_omega), o1) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
      (try subst keep)
      dsimp only [l107CheckHoleCost]
      sep_step
      · have heA : e ∈ A := heA_iff.mpr (by
          by_cases hc : ((1 : ℕ) = 0 ∧ (0 : ℕ) = 1) ∨
              ((1 : ℕ) = 1 ∧ z2[(G.edge ⟨e, he⟩).1]'(by wr_omega) = 0 ∧
               z2[(G.edge ⟨e, he⟩).2]'(by wr_omega) = 0 ∧ side[(G.edge ⟨e, he⟩).1]'(by wr_omega) = o1)
          · rcases hc with ⟨h0, _⟩ | ⟨_, h1, h2, h3⟩
            · wr_omega
            · exact Or.inr ⟨hr1, h1, h2, h3⟩
          · rw [ite_eq_right hc] at hcond_1; wr_omega)
        have hrem : 0 < G.m - (l107FilterPref e A).length := by wr_omega
        sep_apply (l107p_list_extend_zero pList (l107FilterPref e A) (G.m - (l107FilterPref e A).length) hrem)
        sep_step; sep_step; (try subst len)
        rw [l107p_set_snoc_zero, ← l107FilterPref_succ_pos heA]
        have hlen_next : (l107FilterPref (e + 1) A).length = (l107FilterPref e A).length + 1 := by
          rw [l107FilterPref_succ_pos heA]; simp
        rw [show pList + (l107FilterPref e A).length + 1 = pList + (l107FilterPref (e + 1) A).length by wr_omega,
          show G.m - (l107FilterPref e A).length - 1 = G.m - (l107FilterPref (e + 1) A).length by wr_omega]
        sep_step
        exact l107InvPlusPref_succ_pos he heA
      · have heNotA : e ∉ A := by
          intro h
          rcases heA_iff.mp h with ⟨h0, _⟩ | ⟨_, h1, h2, h3⟩
          · wr_omega
          · have htrue : ((1 : ℕ) = 0 ∧ (0 : ℕ) = 1) ∨
                ((1 : ℕ) = 1 ∧ z2[(G.edge ⟨e, he⟩).1]'(by wr_omega) = 0 ∧
                 z2[(G.edge ⟨e, he⟩).2]'(by wr_omega) = 0 ∧ side[(G.edge ⟨e, he⟩).1]'(by wr_omega) = o1) :=
              Or.inr ⟨rfl, h1, h2, h3⟩
            rw [ite_eq_left htrue] at hcond_1; exact hcond_1 rfl
        rw [← l107FilterPref_succ_neg heNotA, l107InvPlusPref_succ_neg heNotA]
        sep_step
  · have hflen := l107FilterPref_length_le G.m A
    have hinvL := l107InvPlusPref_length G.m G.m A
    rw [l107FilterPref_full] at hflen ⊢
    sep_step from ((l107InvPlusPref G.m G.m A, (l107ChildSetList G.m A).length) : List ℕ × ℕ)
    rw [l107InvTable_fixup G.m A]
    dsimp only [l107FixupInvCost]
    sep_step

/-! ## 5. `l107BuildCtrE` -/

@[expose] public section

/-- Build `E_ctr = setList G.m A` and its `0/1` mask `eCtrMask` for the center-edge set of `o`. -/
wram_def l107BuildCtrE (checkCtrP : ℕ) (nE, o1, gEdgesP, regEP, outCellEP, z2P, sideP, eCtrP, eCtrMaskP) {
  len := 0
  for e in 0 .. nE {
    r := mem[regEP + e]
    oe := mem[outCellEP + e]
    keep := 0
    if r == 1 {
      e2 := e + e
      u := mem[gEdgesP + e2]
      v := mem[gEdgesP + (e2 + 1)]
      zu := mem[z2P + u]
      zv := mem[z2P + v]
      su := mem[sideP + u]
      keep := checkCtrP(1, zu, zv, su, oe, 0, o1)
    }
    mem[eCtrMaskP + e] := keep
    if keep == 1 {
      mem[eCtrP + len] := e
      len := len + 1
    }
  }
  return len
}

def l107BuildCtrECost (nE : ℕ) : ℕ := 155 * nE + 60

structure L107CtrEInput where
  G : Graph
  o1 : ℕ
  regE : List ℕ
  outCellE : List ℕ
  z2 : List ℕ
  side : List ℕ
  A : Set ℕ

def l107BuildCtrESpec (w : ℕ) : Spec L107CtrEInput where
  pre := fun s args =>
    let gFlat := s.G.edges.flatMap fun p => [p.1, p.2]
    ⨆ (pEdges : ℕ) (pReg : ℕ) (pOutE : ℕ) (pZ2 : ℕ) (pSide : ℕ) (pCtr : ℕ) (pMask : ℕ),
      ⌜args = [s.G.m, s.o1, pEdges, pReg, pOutE, pZ2, pSide, pCtr, pMask] ∧ 4 < 2 ^ w ∧
        s.o1 < 2 ^ w ∧
        s.regE.length = s.G.m ∧ (∀ e < s.G.m, s.regE.getD e 0 = 0 ∨ s.regE.getD e 0 = 1) ∧
        s.outCellE.length = s.G.m ∧ (∀ e < s.G.m, s.outCellE.getD e 0 = 0 ∨ s.outCellE.getD e 0 = 1) ∧
        s.z2.length = s.G.n ∧ (∀ v < s.G.n, s.z2.getD v 0 = 0 ∨ s.z2.getD v 0 = 1) ∧
        s.side.length = s.G.n ∧
        (∀ e (he : e < s.G.m), s.regE.getD e 0 = 1 →
          (s.G.edge ⟨e, he⟩).1 < s.G.n ∧ (s.G.edge ⟨e, he⟩).2 < s.G.n) ∧
        (∀ e (he : e < s.G.m), e ∈ s.A ↔
          s.regE.getD e 0 = 1 ∧ s.outCellE.getD e 0 = 0 ∧
          s.z2.getD (s.G.edge ⟨e, he⟩).1 0 = 0 ∧ s.z2.getD (s.G.edge ⟨e, he⟩).2 0 = 0 ∧
          s.side.getD (s.G.edge ⟨e, he⟩).1 0 = s.o1) ∧
        pEdges + 2 * s.G.m < 2 ^ w ∧ pReg + s.G.m < 2 ^ w ∧ pOutE + s.G.m < 2 ^ w ∧
        pZ2 + s.G.n < 2 ^ w ∧ pSide + s.G.n < 2 ^ w ∧
        pCtr + s.G.m < 2 ^ w ∧ pMask + s.G.m < 2 ^ w⌝ *
      Assn.list pEdges gFlat * Assn.list pReg s.regE * Assn.list pOutE s.outCellE *
      Assn.list pZ2 s.z2 * Assn.list pSide s.side * Assn.free pCtr s.G.m * Assn.free pMask s.G.m
  post := fun s args ret =>
    let gFlat := s.G.edges.flatMap fun p => [p.1, p.2]
    let xs := setList s.G.m s.A
    ⨆ (pEdges : ℕ) (pReg : ℕ) (pOutE : ℕ) (pZ2 : ℕ) (pSide : ℕ) (pCtr : ℕ) (pMask : ℕ)
      (mask : List ℕ),
      ⌜args = [s.G.m, s.o1, pEdges, pReg, pOutE, pZ2, pSide, pCtr, pMask] ∧
        ret = xs.length ∧ L107RimMaskValid s.G.m s.A mask⌝ *
      Assn.list pEdges gFlat * Assn.list pReg s.regE * Assn.list pOutE s.outCellE *
      Assn.list pZ2 s.z2 * Assn.list pSide s.side *
      Assn.list pCtr xs * Assn.free (pCtr + xs.length) (s.G.m - xs.length) *
      Assn.list pMask mask

end

set_option maxHeartbeats 400000 in
public theorem l107BuildCtrE_meets {w : ℕ} {p : Program} {f checkCtrP : ℕ}
    (hp : p.procs[f]? = some (l107BuildCtrE checkCtrP))
    (hChk : Meets w p checkCtrP ((l107CheckCtrSpec w).withCost fun _ _ => l107CheckCtrCost)) :
    Meets w p f ((l107BuildCtrESpec w).withCost fun s _ => l107BuildCtrECost s.G.m) := by
  sep_enter s with hw4 ho1 hregL hregB houtL houtB hz2L hz2B hsideL hends hAiff
    hpEdges hpReg hpOutE hpZ2 hpSide hpCtr hpMask
  rcases s with ⟨G, o1, regE, outCellE, z2, side, A⟩
  dsimp only [l107BuildCtrECost] at *
  have hgLen := l107p_graph_edgesFlat_length G
  sep_step
  have hinitC : Assn.free pCtr G.m =
      Assn.list pCtr (l107FilterPref 0 A) * Assn.free (pCtr + (l107FilterPref 0 A).length) (G.m - (l107FilterPref 0 A).length) := by
    simp [l107FilterPref_zero]
  have hinitM : Assn.free pMask G.m = Assn.list pMask (l107MaskPref G.m 0 A) := by
    rw [l107MaskPref_zero]; rfl
  sep_apply hinitC; sep_apply hinitM
  sep_for (fun e (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[G.m, o1, pEdges, pReg, pOutE, pZ2, pSide, pCtr, pMask, (l107FilterPref e A).length, e,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1,
      st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2],
     e ≤ G.m,
     140 * (G.m - e) + 25,
     [Assn.list pEdges (G.edges.flatMap fun p => [p.1, p.2]),
      Assn.list pReg regE, Assn.list pOutE outCellE, Assn.list pZ2 z2, Assn.list pSide side,
      Assn.list pCtr (l107FilterPref e A),
      Assn.free (pCtr + (l107FilterPref e A).length) (G.m - (l107FilterPref e A).length),
      Assn.list pMask (l107MaskPref G.m e A)]⟩) with st
  · have he : e < G.m := by wr_omega
    have hflen := l107FilterPref_length_le e A
    have hmL := l107MaskPref_length G.m e A
    have hrb := hregB e he; have hob := houtB e he; have heA_iff := hAiff e he
    rw [List.getD_eq_getElem regE 0 (by wr_omega)] at hrb heA_iff
    rw [List.getD_eq_getElem outCellE 0 (by wr_omega)] at hob heA_iff
    sep_step; sep_step; sep_step
    sep_step
    · have hr1D : regE.getD e 0 = 1 := by rwa [List.getD_eq_getElem regE 0 (by wr_omega)]
      have ⟨hu_lt, hv_lt⟩ := hends e he hr1D
      have hfst : (G.edges.flatMap fun p => [p.1, p.2])[e + e]'(by wr_omega) = (G.edge ⟨e, he⟩).1 := by
        rw [← List.getD_eq_getElem _ 0 (by wr_omega), show e + e = 2 * e by wr_omega]
        exact l107p_graph_edgesFlat_getD_fst G he
      have hsnd : (G.edges.flatMap fun p => [p.1, p.2])[e + e + 1]'(by wr_omega) = (G.edge ⟨e, he⟩).2 := by
        rw [← List.getD_eq_getElem _ 0 (by wr_omega), show e + e = 2 * e by wr_omega]
        exact l107p_graph_edgesFlat_getD_snd G he
      have hzub := hz2B _ hu_lt; have hzvb := hz2B _ hv_lt
      rw [List.getD_eq_getElem z2 0 (by wr_omega)] at hzub heA_iff
      rw [List.getD_eq_getElem z2 0 (by wr_omega)] at hzvb heA_iff
      rw [List.getD_eq_getElem side 0 (by wr_omega)] at heA_iff
      sep_step; sep_step
      sep_step; sep_step; (try subst u); rw [hfst]
      sep_step; sep_step; (try subst v); rw [hsnd]
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      sep_step from ((1, z2[(G.edge ⟨e, he⟩).1]'(by wr_omega), z2[(G.edge ⟨e, he⟩).2]'(by wr_omega),
        side[(G.edge ⟨e, he⟩).1]'(by wr_omega), outCellE[e]'(by wr_omega), 0, o1) :
        ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
      (try subst keep)
      dsimp only [l107CheckCtrCost]
      sep_step; sep_step
      · have heA : e ∈ A := heA_iff.mpr (by
          by_cases hc : (1 : ℕ) = 1 ∧ z2[(G.edge ⟨e, he⟩).1]'(by wr_omega) = 0 ∧
              z2[(G.edge ⟨e, he⟩).2]'(by wr_omega) = 0 ∧
              side[(G.edge ⟨e, he⟩).1]'(by wr_omega) = o1 ∧
              (outCellE[e]'(by wr_omega) = 0 ∨ (0 : ℕ) = 1)
          · rcases hc.2.2.2.2 with hoe0 | h01
            · exact ⟨hcond, hoe0, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
            · wr_omega
          · rw [ite_eq_right hc] at hcond_1; wr_omega)
        have hmask_next : (l107MaskPref G.m e A).set e
            (if (1 : ℕ) = 1 ∧ z2[(G.edge ⟨e, he⟩).1]'(by wr_omega) = 0 ∧
                z2[(G.edge ⟨e, he⟩).2]'(by wr_omega) = 0 ∧
                side[(G.edge ⟨e, he⟩).1]'(by wr_omega) = o1 ∧
                (outCellE[e]'(by wr_omega) = 0 ∨ (0 : ℕ) = 1) then 1 else 0) =
            l107MaskPref G.m (e + 1) A := by
          rw [hcond_1]; simpa [heA] using l107MaskPref_succ he A
        have hrem : 0 < G.m - (l107FilterPref e A).length := by wr_omega
        sep_apply (l107p_list_extend_zero pCtr (l107FilterPref e A) (G.m - (l107FilterPref e A).length) hrem)
        sep_step
        rw [l107p_set_snoc_zero, hmask_next, ← l107FilterPref_succ_pos heA]
        have hlen_next : (l107FilterPref (e + 1) A).length = (l107FilterPref e A).length + 1 := by
          rw [l107FilterPref_succ_pos heA]; simp
        rw [show pCtr + (l107FilterPref e A).length + 1 = pCtr + (l107FilterPref (e + 1) A).length by wr_omega,
          show G.m - (l107FilterPref e A).length - 1 = G.m - (l107FilterPref (e + 1) A).length by wr_omega]
        sep_step
      · have heNotA : e ∉ A := by
          intro h
          have ⟨_, hoe0, hzu0, hzv0, hsu⟩ := heA_iff.mp h
          have htrue : (1 : ℕ) = 1 ∧ z2[(G.edge ⟨e, he⟩).1]'(by wr_omega) = 0 ∧
              z2[(G.edge ⟨e, he⟩).2]'(by wr_omega) = 0 ∧
              side[(G.edge ⟨e, he⟩).1]'(by wr_omega) = o1 ∧
              (outCellE[e]'(by wr_omega) = 0 ∨ (0 : ℕ) = 1) :=
            ⟨rfl, hzu0, hzv0, hsu, Or.inl hoe0⟩
          rw [ite_eq_left htrue] at hcond_1
          exact hcond_1 rfl
        have hmask_next : (l107MaskPref G.m e A).set e
            (if (1 : ℕ) = 1 ∧ z2[(G.edge ⟨e, he⟩).1]'(by wr_omega) = 0 ∧
                z2[(G.edge ⟨e, he⟩).2]'(by wr_omega) = 0 ∧
                side[(G.edge ⟨e, he⟩).1]'(by wr_omega) = o1 ∧
                (outCellE[e]'(by wr_omega) = 0 ∨ (0 : ℕ) = 1) then 1 else 0) =
            l107MaskPref G.m (e + 1) A := by
          have hk0 : (if (1 : ℕ) = 1 ∧ z2[(G.edge ⟨e, he⟩).1]'(by wr_omega) = 0 ∧
              z2[(G.edge ⟨e, he⟩).2]'(by wr_omega) = 0 ∧
              side[(G.edge ⟨e, he⟩).1]'(by wr_omega) = o1 ∧
              (outCellE[e]'(by wr_omega) = 0 ∨ (0 : ℕ) = 1) then 1 else 0) = 0 := by
            by_cases hc : (1 : ℕ) = 1 ∧ z2[(G.edge ⟨e, he⟩).1]'(by wr_omega) = 0 ∧
                z2[(G.edge ⟨e, he⟩).2]'(by wr_omega) = 0 ∧
                side[(G.edge ⟨e, he⟩).1]'(by wr_omega) = o1 ∧
                (outCellE[e]'(by wr_omega) = 0 ∨ (0 : ℕ) = 1)
            · rw [ite_eq_left hc] at hcond_1; exact absurd rfl hcond_1
            · rw [ite_eq_right hc]
          rw [hk0, show (0 : ℕ) = if e ∈ A then 1 else 0 by rw [ite_eq_right heNotA]]
          exact l107MaskPref_succ he A
        rw [hmask_next, ← l107FilterPref_succ_neg heNotA]
        sep_step
    · have heNotA : e ∉ A := fun h => hcond (heA_iff.mp h).1
      have hmask_next : (l107MaskPref G.m e A).set e 0 = l107MaskPref G.m (e + 1) A := by
        rw [show (0 : ℕ) = if e ∈ A then 1 else 0 by rw [ite_eq_right heNotA]]
        exact l107MaskPref_succ he A
      sep_step; sep_step; sep_step
      rw [hmask_next, ← l107FilterPref_succ_neg heNotA]
      sep_step
  · rw [l107FilterPref_full, l107ChildSetList_eq_setList]
    have hval := l107MaskPref_full_valid G.m A
    generalize l107MaskPref G.m G.m A = maskOut at hval ⊢
    sep_step

end MinorDecomp

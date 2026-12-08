module

public import MinorDecomp.Nest.L107ChildPeelLabN
public import MinorDecomp.Nest.L107ChildPeelBuild
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic 1-Cut / 2-Cut Sphere Peeling Driver (`L107ChildPeelAlgo`)

Implements and verifies `l107ChildPeel1Or2` (`O(B.M.F + |Γ_top| + |Γ_{m-1}| + 1)`):
- For `m = 0`: peels `B.M` along `B.Γ (BandSphere.top n)` toward `B.fOpen`, producing
  `B.l107PeelMap 0 hm`, `outM` (all `1`), `inTop`, `otn`, and `[M_c.F, outerF, centerF]`.
- For `m > 0`: peels `B.M` along `B.Γ ⟨m - 1, _⟩` toward `B.fOut`, lifts `Γ_top`, peels `M₁` along
  lifted `Γ_top` toward `f_m`, composes `otn`, and scans `inTop` on `B.M`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

/-! ## 1. Pure helpers and small loop sub-procedures -/

public lemma l107_free_split (a n₁ n₂ : ℕ) :
    Assn.free a (n₁ + n₂) = Assn.free a n₁ * Assn.free (a + n₁) n₂ :=
  Assn.free_add' a n₁ n₂

public lemma l107_free_to_tank (a n : ℕ) :
    Assn.free a n = Assn.tank a (n + 0) * $ (-(n : ℤ)) := by
  rw [Nat.add_zero, Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]

public lemma l107_tank_zero (a : ℕ) : Assn.tank a 0 = 1 := by
  simp [Assn.tank, Assn.free]

public lemma l107_block_merge {a n₁ n₂ : ℕ} :
    Assn.block a n₁ * Assn.block (a + n₁) n₂ = Assn.block a (n₁ + n₂) :=
  (Assn.block_add a n₁ n₂).symm

public lemma l107_eqRec_fin_val {a b : ℕ} (h : a = b) (x : Fin a) :
    (h ▸ x : Fin b).1 = x.1 := by
  subst h; rfl

public lemma peelMapSideCost_mono {F₁ F₂ len : ℕ} (h : F₁ ≤ F₂) :
    peelMapSideCost F₁ len ≤ peelMapSideCost F₂ len := by
  unfold peelMapSideCost peelMapScanCost peelMapBuildCost traceSideScanCost
    collectKeptFlagsCost copyPeeledTablesCost
  wr_omega

public lemma onCycle_side_or_kept {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) (f_side z : Fin M.F) (hz : M.OnCycle C z) :
    M.SameFaceSide C f_side z ∨ M.SameFaceSide C f_side (M.t2 z) := by
  obtain ⟨c, hc, hse⟩ := hz
  obtain ⟨_, _, hcov⟩ := M.cycle_two_sides hM hχ hC
  have hcov' : M.SameFaceSide C f_side c ∨ M.SameFaceSide C f_side (M.t2 c) := hcov c hc f_side
  rcases (M.sameEdge_iff hM).mp hse with h1 | h1 | h1 | h1
  · rw [h1]; exact hcov'
  · subst h1
    rcases hcov' with hs1 | hs2
    · exact Or.inl (Relation.EqvGen.trans _ c _ hs1 (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
    · refine Or.inr ?_
      rw [← hM.t0_t2]
      exact Relation.EqvGen.trans _ (M.t2 c) _ hs2 (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
  · subst h1
    rw [hM.t2_t2]; exact hcov'.symm
  · subst h1
    rcases hcov' with hs1 | hs2
    · refine Or.inr ?_
      rw [← hM.t0_t2, hM.t2_t2]
      exact Relation.EqvGen.trans _ c _ hs1 (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
    · exact Or.inl (Relation.EqvGen.trans _ (M.t2 c) _ hs2
        (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))

@[expose] public section

/-- Fill `outM[0..F-1]` with `1` and copy `side[0..F-1]` into `inTop[0..F-1]`. -/
wram_def l107FillAndCopy (F, side, outM, inTop) {
  for z in 0 .. F {
    mem[outM + z] := 1
    sv := mem[side + z]
    mem[inTop + z] := sv
  }
  return 0
}

def l107FillAndCopyCost (F : ℕ) : ℕ := 55 * F + 30

def l107FillAndCopySpec (w : ℕ) : Spec (List ℕ) where
  pre := fun side args => ⨆ (pSide : ℕ) (pOutM : ℕ) (pInTop : ℕ),
    ⌜args = [side.length, pSide, pOutM, pInTop] ∧ 1 < 2 ^ w ∧
      pSide + side.length < 2 ^ w ∧ pOutM + side.length < 2 ^ w ∧ pInTop + side.length < 2 ^ w⌝ *
    Assn.list pSide side * Assn.free pOutM side.length * Assn.free pInTop side.length
  post := fun side args ret => ⨆ (pSide : ℕ) (pOutM : ℕ) (pInTop : ℕ),
    ⌜args = [side.length, pSide, pOutM, pInTop] ∧ ret = 0⌝ *
    Assn.list pSide side * Assn.list pOutM (List.replicate side.length 1) * Assn.list pInTop side

/-- Lift a flag list `cyc[0..len-1]` through `otn1`: `dst[i] := otn1[cyc[i]]`. -/
wram_def l107LiftCycle (cyc, len, otn1, dst) {
  for i in 0 .. len {
    a := mem[cyc + i]
    b := mem[otn1 + a]
    mem[dst + i] := b
  }
  return 0
}

def l107LiftCycleCost (len : ℕ) : ℕ := 45 * len + 30

def l107LiftCycleSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (cyc, otn1) args => ⨆ (pCyc : ℕ) (pOtn1 : ℕ) (pDst : ℕ),
    ⌜args = [pCyc, cyc.length, pOtn1, pDst] ∧ 1 < 2 ^ w ∧
      (∀ x ∈ cyc, x < otn1.length) ∧
      pCyc + cyc.length < 2 ^ w ∧ pOtn1 + otn1.length < 2 ^ w ∧ pDst + cyc.length < 2 ^ w⌝ *
    Assn.list pCyc cyc * Assn.list pOtn1 otn1 * Assn.free pDst cyc.length
  post := fun (cyc, otn1) args ret => ⨆ (pCyc : ℕ) (pOtn1 : ℕ) (pDst : ℕ),
    ⌜args = [pCyc, cyc.length, pOtn1, pDst] ∧ ret = 0⌝ *
    Assn.list pCyc cyc * Assn.list pOtn1 otn1 *
    Assn.list pDst (cyc.map fun x => otn1.getD x 0)

/-- Copy `side1 -> outM`, `sideT -> inTop`, and compose `otn[z] := otn2[otn1[z]]` over `0..F-1`. -/
wram_def l107CopyCompose (F, side1, sideT, otn1, otn2, outM, inTop, otn) {
  for z in 0 .. F {
    s1 := mem[side1 + z]
    mem[outM + z] := s1
    st := mem[sideT + z]
    mem[inTop + z] := st
    u := mem[otn1 + z]
    v := mem[otn2 + u]
    mem[otn + z] := v
  }
  return 0
}

def l107CopyComposeCost (F : ℕ) : ℕ := 85 * F + 30

structure L107CopyComposeInput where
  side1 : List ℕ
  sideT : List ℕ
  otn1 : List ℕ
  otn2 : List ℕ

def l107CopyComposeSpec (w : ℕ) : Spec L107CopyComposeInput where
  pre := fun s args => ⨆ (pS1 : ℕ) (pST : ℕ) (pO1 : ℕ) (pO2 : ℕ)
      (pOutM : ℕ) (pInTop : ℕ) (pOtn : ℕ),
    ⌜args = [s.side1.length, pS1, pST, pO1, pO2, pOutM, pInTop, pOtn] ∧ 1 < 2 ^ w ∧
      s.sideT.length = s.side1.length ∧ s.otn1.length = s.side1.length ∧
      (∀ u ∈ s.otn1, u < s.otn2.length) ∧
      pS1 + s.side1.length < 2 ^ w ∧ pST + s.side1.length < 2 ^ w ∧
      pO1 + s.side1.length < 2 ^ w ∧ pO2 + s.otn2.length < 2 ^ w ∧
      pOutM + s.side1.length < 2 ^ w ∧ pInTop + s.side1.length < 2 ^ w ∧
      pOtn + s.side1.length < 2 ^ w⌝ *
    Assn.list pS1 s.side1 * Assn.list pST s.sideT * Assn.list pO1 s.otn1 * Assn.list pO2 s.otn2 *
    Assn.free pOutM s.side1.length * Assn.free pInTop s.side1.length * Assn.free pOtn s.side1.length
  post := fun s args ret => ⨆ (pS1 : ℕ) (pST : ℕ) (pO1 : ℕ) (pO2 : ℕ)
      (pOutM : ℕ) (pInTop : ℕ) (pOtn : ℕ),
    ⌜args = [s.side1.length, pS1, pST, pO1, pO2, pOutM, pInTop, pOtn] ∧ ret = 0⌝ *
    Assn.list pS1 s.side1 * Assn.list pST s.sideT * Assn.list pO1 s.otn1 * Assn.list pO2 s.otn2 *
    Assn.list pOutM s.side1 * Assn.list pInTop s.sideT *
    Assn.list pOtn (s.otn1.map fun u => s.otn2.getD u 0)

end

public theorem l107FillAndCopy_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107FillAndCopy) :
    Meets w p f ((l107FillAndCopySpec w).withCost fun side _ => l107FillAndCopyCost side.length) := by
  sep_enter side with hw1 hpS hpO hpI
  dsimp only [l107FillAndCopyCost]
  let D := List.replicate side.length 0
  have hDlen : D.length = side.length := List.length_replicate
  have hinitO : Assn.free pOutM side.length = Assn.list pOutM (List.replicate 0 1 ++ D.drop 0) := by
    simp [Assn.free, D]
  have hinitI : Assn.free pInTop side.length = Assn.list pInTop (side.take 0 ++ D.drop 0) := by
    simp [Assn.free, D]
  sep_apply hinitO; sep_apply hinitI
  sep_for (fun z (sv : ℕ) =>
    ⟨[side.length, pSide, pOutM, pInTop, z, sv],
     z ≤ side.length,
     45 * (side.length - z) + 12,
     [Assn.list pSide side,
      Assn.list pOutM (List.replicate z 1 ++ D.drop z),
      Assn.list pInTop (side.take z ++ D.drop z)]⟩) with sv
  · have hz : z < side.length := by wr_omega
    have hsetO : (List.replicate z 1 ++ D.drop z).set z 1 =
        List.replicate (z + 1) 1 ++ D.drop (z + 1) := by
      rw [list_set_pref_at_peel (by simp) (by rw [hDlen]; exact hz)]
      rw [List.replicate_succ', List.append_assoc]
    have hsetI : (side.take z ++ D.drop z).set z (side[z]'hz) =
        side.take (z + 1) ++ D.drop (z + 1) := by
      rw [list_set_pref_at_peel (by simp; wr_omega) (by rw [hDlen]; exact hz)]
      rw [List.take_succ_eq_append_getElem hz]
    sep_step; rw [hsetO]
    sep_step
    sep_step
  · simp only [D, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil,
      List.take_length]
    sep_step

public theorem l107LiftCycle_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107LiftCycle) :
    Meets w p f ((l107LiftCycleSpec w).withCost fun x _ => l107LiftCycleCost x.1.length) := by
  sep_enter ⟨cyc, otn1⟩ with hw1 hlt hpC hpO hpD
  dsimp only [l107LiftCycleCost]
  let out := cyc.map fun x => otn1.getD x 0
  have houtL : out.length = cyc.length := List.length_map _
  let D := List.replicate cyc.length 0
  have hDlen : D.length = cyc.length := List.length_replicate
  have hinitD : Assn.free pDst cyc.length = Assn.list pDst (out.take 0 ++ D.drop 0) := by
    simp [Assn.free, D]
  sep_apply hinitD
  sep_for (fun i (st : ℕ × ℕ) =>
    ⟨[pCyc, cyc.length, pOtn1, pDst, i, st.1, st.2],
     i ≤ cyc.length,
     35 * (cyc.length - i) + 12,
     [Assn.list pCyc cyc, Assn.list pOtn1 otn1, Assn.list pDst (out.take i ++ D.drop i)]⟩) with st
  · have hi : i < cyc.length := by wr_omega
    have hci_lt : cyc[i]'hi < otn1.length := hlt _ (List.getElem_mem hi)
    have hget : otn1[cyc[i]'hi]'hci_lt = out[i]'(by wr_omega) := by
      dsimp only [out]; rw [List.getElem_map, List.getD_eq_getElem _ _ hci_lt]
    have hset : (out.take i ++ D.drop i).set i (out[i]'(by wr_omega)) =
        out.take (i + 1) ++ D.drop (i + 1) := by
      rw [list_set_pref_at_peel (by simp; wr_omega) (by rw [hDlen]; exact hi)]
      rw [List.take_succ_eq_append_getElem (by wr_omega)]
    sep_step
    sep_step; (try subst b); rw [hget]
    sep_step
  · simp only [D, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil,
      List.take_of_length_le (le_of_eq houtL)]
    sep_step

public theorem l107CopyCompose_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107CopyCompose) :
    Meets w p f ((l107CopyComposeSpec w).withCost fun s _ => l107CopyComposeCost s.side1.length) := by
  sep_enter s with hw1 hSTL hO1L hO1lt hpS1 hpST hpO1 hpO2 hpOutM hpInTop hpOtn
  rcases s with ⟨side1, sideT, otn1, otn2⟩
  dsimp only [l107CopyComposeCost] at *
  let F := side1.length
  let comp := otn1.map fun u => otn2.getD u 0
  have hcompL : comp.length = F := by simp [comp, hO1L, F]
  let D := List.replicate F 0
  have hDlen : D.length = F := List.length_replicate
  have hinitO : Assn.free pOutM F = Assn.list pOutM (side1.take 0 ++ D.drop 0) := by simp [Assn.free, D]
  have hinitI : Assn.free pInTop F = Assn.list pInTop (sideT.take 0 ++ D.drop 0) := by simp [Assn.free, D]
  have hinitC : Assn.free pOtn F = Assn.list pOtn (comp.take 0 ++ D.drop 0) := by simp [Assn.free, D]
  sep_apply hinitO; sep_apply hinitI; sep_apply hinitC
  sep_for (fun z (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[F, pS1, pST, pO1, pO2, pOutM, pInTop, pOtn, z, st.1, st.2.1, st.2.2.1, st.2.2.2],
     z ≤ F,
     72 * (F - z) + 12,
     [Assn.list pS1 side1, Assn.list pST sideT, Assn.list pO1 otn1, Assn.list pO2 otn2,
      Assn.list pOutM (side1.take z ++ D.drop z),
      Assn.list pInTop (sideT.take z ++ D.drop z),
      Assn.list pOtn (comp.take z ++ D.drop z)]⟩) with st
  · have hz : z < F := by wr_omega
    have hu_lt : otn1[z]'(by wr_omega) < otn2.length := hO1lt _ (List.getElem_mem (by wr_omega))
    have hv_eq : otn2[otn1[z]'(by wr_omega)]'hu_lt = comp[z]'(by wr_omega) := by
      dsimp only [comp]; rw [List.getElem_map, List.getD_eq_getElem _ _ hu_lt]
    have hsetO : (side1.take z ++ D.drop z).set z (side1[z]'hz) =
        side1.take (z + 1) ++ D.drop (z + 1) := by
      rw [list_set_pref_at_peel (by simp; wr_omega) (by rw [hDlen]; exact hz)]
      rw [List.take_succ_eq_append_getElem hz]
    have hsetI : (sideT.take z ++ D.drop z).set z (sideT[z]'(by wr_omega)) =
        sideT.take (z + 1) ++ D.drop (z + 1) := by
      rw [list_set_pref_at_peel (by simp; wr_omega) (by rw [hDlen]; exact hz)]
      rw [List.take_succ_eq_append_getElem (by wr_omega)]
    have hsetC : (comp.take z ++ D.drop z).set z (comp[z]'(by wr_omega)) =
        comp.take (z + 1) ++ D.drop (z + 1) := by
      rw [list_set_pref_at_peel (by simp; wr_omega) (by rw [hDlen]; exact hz)]
      rw [List.take_succ_eq_append_getElem (by wr_omega)]
    sep_step; sep_step; rw [hsetO]
    sep_step; sep_step; rw [hsetI]
    sep_step
    sep_step; (try subst v); rw [hv_eq]
    sep_step
  · have ht1 : side1.take F ++ D.drop F = side1 := by simp [F, D]
    have ht2 : sideT.take F ++ D.drop F = sideT := by
      simp [D, List.take_of_length_le (show sideT.length ≤ F from le_of_eq hSTL)]
    have ht3 : comp.take F ++ D.drop F = comp := by
      simp [D, List.take_of_length_le (show comp.length ≤ F from le_of_eq hcompL)]
    rw [ht1, ht2, ht3]
    sep_step

/-! ## 2. 1-cut (`m = 0`), 2-cut (`m > 0`), and combined dispatcher `l107ChildPeel1Or2` -/

@[expose] public section

/-- Logical input for `l107ChildPeel1Or2`. -/
structure L107PeelInput where
  G : Graph
  n : ℕ
  B : BandSphere G n
  m : ℕ
  hm : m ≤ 3 * n

/-- Canonical proof of `s.m - 1 < 3 * s.n + 2` (reused verbatim across specs to avoid `isDefEq`
unfolding `l107Peel1Map`). -/
lemma L107PeelInput.hm1 (s : L107PeelInput) : s.m - 1 < 3 * s.n + 2 := by
  have := s.hm; wr_omega

/-- Cycle words for `Γ_{m-1}` when `m > 0`, or empty list when `m = 0`. -/
def L107PeelInput.mCycWords (s : L107PeelInput) : List ℕ :=
  if _ : s.m = 0 then [] else (s.B.Γ ⟨s.m - 1, s.hm1⟩).map Fin.val

/-- Semantic predicate certifying the output `otn` array of `l107ChildPeel1Or2`. -/
def L107PeelOtnValid (s : L107PeelInput) (otn : List ℕ) : Prop :=
  otn.length = s.B.M.F ∧
  (∀ z < s.B.M.F, otn.getD z 0 < (s.B.l107PeelMap s.m s.hm).F) ∧
  (∀ z : Fin s.B.M.F, s.B.outM s.m z →
    (s.B.inTop z ∨ s.B.M.OnCycle (s.B.Γ (BandSphere.top s.n)) z) →
    otn.getD z.1 0 = (s.B.l107PeelOtn s.m s.hm z).1)

/-- Scratch size needed by `l107PeelOneCut`: `4 * F + topLen`. -/
def l107PeelOneScratch (F topLen : ℕ) : ℕ := 4 * F + topLen

/-- Scratch size needed by `l107PeelTwoCut` / `l107ChildPeel1Or2`: `17 * F + 2 * topLen + mLen`. -/
def l107PeelTwoScratch (F topLen mLen : ℕ) : ℕ := 17 * F + 2 * topLen + mLen

/-- 1-cut sphere peeling (`m = 0`) along `B.Γ (BandSphere.top n)` toward `B.fOpen`. -/
wram_def l107PeelOneCut (peelP fillP : ℕ)
    (t0, t1, t2, lb, F, topCyc, topLen, fOpen,
     outM, inTop, otn, nt0, nt1, nt2, nlab, res, scratch) {
  onC := scratch
  sideTank := scratch + F
  cycA := sideTank + F + F
  kept := cycA + topLen
  Fc := peelP(t0, t1, t2, lb, F, topCyc, topLen, fOpen,
    onC, sideTank, cycA, kept, otn, nt0, nt1, nt2, nlab)
  tmp := fillP(F, sideTank, outM, inTop)
  c0 := mem[cycA]
  c02 := mem[t2 + c0]
  outF := mem[otn + c02]
  ctrF := mem[otn + fOpen]
  mem[res] := Fc
  mem[res + 1] := outF
  mem[res + 2] := ctrF
  return 0
}

def l107PeelOneCutCost (F topLen : ℕ) : ℕ :=
  peelMapSideCost F topLen + l107FillAndCopyCost F + 2 * F + 120

def l107PeelOneCutSpec (w : ℕ) : Spec L107PeelInput where
  pre := fun s args =>
    let F := s.B.M.F
    let topCyc := s.B.Γ (BandSphere.top s.n)
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pTop : ℕ)
      (pOutM : ℕ) (pInTop : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pRes : ℕ) (pScr : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pTop, topCyc.length, s.B.fOpen.1,
               pOutM, pInTop, pOTN, pNT0, pNT1, pNT2, pNLab, pRes, pScr] ∧
        s.m = 0 ∧ 2 < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧
        pTop + topCyc.length < 2 ^ w ∧
        pOutM + F < 2 ^ w ∧ pInTop + F < 2 ^ w ∧ pOTN + F < 2 ^ w ∧
        pNT0 + F < 2 ^ w ∧ pNT1 + F < 2 ^ w ∧ pNT2 + F < 2 ^ w ∧ pNLab + F < 2 ^ w ∧
        pRes + 3 < 2 ^ w ∧ pScr + l107PeelOneScratch F topCyc.length < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table s.B.M.toMap) * Assn.list pT1 (mapT1Table s.B.M.toMap) *
      Assn.list pT2 (mapT2Table s.B.M.toMap) * Assn.list pLab (nodeMapLabEnc s.B.M) *
      Assn.list pTop (topCyc.map Fin.val) *
      Assn.free pOutM F * Assn.free pInTop F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F *
      Assn.free pRes 3 * Assn.free pScr (l107PeelOneScratch F topCyc.length)
  post := fun s args ret =>
    let F := s.B.M.F
    let topCyc := s.B.Γ (BandSphere.top s.n)
    let M_c := s.B.l107PeelMap s.m s.hm
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pTop : ℕ)
      (pOutM : ℕ) (pInTop : ℕ) (pOTN : ℕ)
      (pNT0 : ℕ) (pNT1 : ℕ) (pNT2 : ℕ) (pNLab : ℕ) (pRes : ℕ) (pScr : ℕ)
      (outM : List ℕ) (inTop : List ℕ) (otn : List ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, F, pTop, topCyc.length, s.B.fOpen.1,
               pOutM, pInTop, pOTN, pNT0, pNT1, pNT2, pNLab, pRes, pScr] ∧
        ret = 0 ∧
        outM.length = F ∧ (∀ z : Fin F, outM.getD z.1 0 = 1 ↔ s.B.outM s.m z) ∧
        (∀ z < F, outM.getD z 0 = 0 ∨ outM.getD z 0 = 1) ∧
        inTop.length = F ∧ (∀ z : Fin F, inTop.getD z.1 0 = 1 ↔ s.B.inTop z) ∧
        (∀ z < F, inTop.getD z 0 = 0 ∨ inTop.getD z 0 = 1) ∧
        L107PeelOtnValid s otn⌝ *
      Assn.list pT0 (mapT0Table s.B.M.toMap) * Assn.list pT1 (mapT1Table s.B.M.toMap) *
      Assn.list pT2 (mapT2Table s.B.M.toMap) * Assn.list pLab (nodeMapLabEnc s.B.M) *
      Assn.list pTop (topCyc.map Fin.val) *
      Assn.list pOutM outM * Assn.list pInTop inTop * Assn.list pOTN otn *
      Assn.list pNT0 (mapT0Table M_c.toMap) * Assn.free (pNT0 + M_c.F) (F - M_c.F) *
      Assn.list pNT1 (mapT1Table M_c.toMap) * Assn.free (pNT1 + M_c.F) (F - M_c.F) *
      Assn.list pNT2 (mapT2Table M_c.toMap) * Assn.free (pNT2 + M_c.F) (F - M_c.F) *
      Assn.list pNLab (nodeMapLabEnc M_c) * Assn.free (pNLab + M_c.F) (F - M_c.F) *
      Assn.list pRes [M_c.F, (s.B.l107PeelOuterF s.m s.hm).1, (s.B.l107PeelCenterF s.m s.hm).1] *
      Assn.block pScr (l107PeelOneScratch F topCyc.length)

end

public lemma l107_free_split_one (p F topLen : ℕ) :
    Assn.free p (4 * F + topLen) =
      Assn.free p F * Assn.free (p + F) (F + F) *
      Assn.free (p + F + F + F) topLen * Assn.free (p + F + F + F + topLen) F := by
  have h1 : 4 * F + topLen = F + ((F + F) + (topLen + F)) := by wr_omega
  rw [h1, l107_free_split p F, l107_free_split (p + F) (F + F), l107_free_split (p + F + (F + F)) topLen]
  simp only [← Nat.add_assoc, mul_assoc]

public theorem l107PeelOneCut_meets {w : ℕ} {p : Program} {f peelP fillP : ℕ}
    (hp : p.procs[f]? = some (l107PeelOneCut peelP fillP))
    (hPeel : Meets w p peelP ((peelMapSideLabNSpec w).withCost fun s _ => peelMapSideCost s.M.F s.C.length))
    (hFill : Meets w p fillP ((l107FillAndCopySpec w).withCost fun side _ => l107FillAndCopyCost side.length)) :
    Meets w p f ((l107PeelOneCutSpec w).withCost fun s _ =>
      l107PeelOneCutCost s.B.M.F (s.B.Γ (BandSphere.top s.n)).length) := by
  sep_enter s with hm0 hw2 hpT0 hpT1 hpT2 hpLab hpTop hpOutM hpInTop hpOTN hpNT0 hpNT1 hpNT2 hpNLab hpRes hpScr
  rcases s with ⟨G, n, B, m, hm⟩
  dsimp only [l107PeelOneCutCost, l107PeelOneScratch] at *
  subst hm0
  let F := B.M.F
  let topCyc := B.Γ (BandSphere.top n)
  sep_apply (l107_free_split_one pScr F topCyc.length)
  sep_step; sep_step; sep_step; sep_step
  subst sideTank cycA kept
  sep_apply (l107_free_to_tank (pScr + F) (F + F))
  have hM_v : B.M.IsValid := B.valid
  have hM_s : B.M.eulerChar = 2 := B.sphere
  have htop_c : B.M.toMap.IsCycle topCyc := B.Γ_cyc (BandSphere.top n)
  sep_step from (⟨B.M, topCyc, B.fOpen, 0⟩ : PeelMapInput)
  have hsideL : side.length = F := by assumption
  have hside_iff : ∀ z : Fin F, side.getD z.1 0 = 1 ↔ B.M.toMap.SameFaceSide topCyc B.fOpen z := by assumption
  have hsideB : ∀ z < F, side.getD z 0 = 0 ∨ side.getD z 0 = 1 := by assumption
  try subst Fc
  sep_apply (l107_tank_zero (pScr + F + (F + F)))
  have ht2_len : (mapT2Table B.M.toMap).length = F := mapT2Table_length B.M.toMap
  have hc0_lt : 0 < (List.map Fin.val (B.M.toMap.alignCycleToSide topCyc B.fOpen)).length := by
    simp [Map.alignCycleToSide_length, htop_c.1]
  have hkept_eq : keptFlagsBySide B.M.toMap side = B.l107Peel0Kept := by
    unfold BandSphere.l107Peel0Kept BandSphere.l107Peel0Side
    exact keptFlagsBySide_congr B.M.toMap (fun z => (hside_iff z).trans (l107ChildSideMask_getD _ _ _ z).symm)
  have hMc_eq : concretePeelMap B.M (B.M.toMap.alignCycleToSide topCyc B.fOpen) (keptFlagsBySide B.M.toMap side) =
      B.l107PeelMap 0 hm := by
    simp only [BandSphere.l107PeelMap, ↓reduceDIte, BandSphere.l107Peel0Map, BandSphere.l107Peel0Align,
      hkept_eq, topCyc]
  have hMcF_eq : (keptFlagsBySide B.M.toMap side).length = (B.l107PeelMap 0 hm).F := by
    rw [hkept_eq]; simp [BandSphere.l107PeelMap, BandSphere.l107Peel0Map, concretePeelMap]
  rw [← hsideL]
  sep_step from side
  rw [hsideL]
  let C' := B.M.toMap.alignCycleToSide topCyc B.fOpen
  have hC'_pos : 0 < C'.length := by
    dsimp only [C']; rw [Map.alignCycleToSide_length]; exact htop_c.1
  let c0 := C'[0]'hC'_pos
  have hc0_g : (C'.map Fin.val)[0]'(by simp [hC'_pos]) = c0.1 := by simp [c0]
  have ht2_c0 : (mapT2Table B.M.toMap)[c0.1]'(by rw [mapT2Table_length]; exact c0.2) = (B.M.t2 c0).1 := by
    simp [mapT2Table]
  have hotnL : (oldToNewTable B.M.toMap side).length = F := oldToNewPrefix_length B.M.toMap side F
  have hotn_eq := oldToNewTable_getD_eq B.M.toMap side
  have hc02_mem : B.M.t2 c0 ∈ keptFlagsBySide B.M.toMap side := by
    have hcs := B.M.toMap.alignCycleToSide_on_side B.valid.1 B.sphere htop_c B.fOpen c0 (List.getElem_mem hC'_pos)
    have hsf := (B.M.toMap.alignCycleToSide_sameFaceSide_iff topCyc B.fOpen _ _).mp hcs
    exact ((keptFlagsBySide_spec topCyc B.fOpen side hside_iff).2 _).mpr (Or.inr (by rw [B.valid.1.t2_t2]; exact hsf))
  have hfOpen_mem : B.fOpen ∈ keptFlagsBySide B.M.toMap side :=
    ((keptFlagsBySide_spec topCyc B.fOpen side hside_iff).2 B.fOpen).mpr (Or.inl (Relation.EqvGen.refl _))
  have houtF_eq : (oldToNewTable B.M.toMap side)[(B.M.t2 c0).1]'(by rw [hotnL]; exact (B.M.t2 c0).2) =
      (B.l107PeelOuterF 0 hm).1 := by
    rw [← List.getD_eq_getElem _ _ (by rw [hotnL]; exact (B.M.t2 c0).2), hotn_eq _ hc02_mem]
    simp only [BandSphere.l107PeelOuterF, ↓reduceDIte, BandSphere.l107Peel0Align, hkept_eq]
    exact ((l107_eqRec_fin_val (hkept_eq ▸ hMcF_eq) _).trans
      (BandSphere.l107IdxFin_val_of_mem B.l107Peel0Kept_pos (hkept_eq ▸ hc02_mem))).symm
  have hctrF_eq : (oldToNewTable B.M.toMap side)[B.fOpen.1]'(by rw [hotnL]; exact B.fOpen.2) =
      (B.l107PeelCenterF 0 hm).1 := by
    rw [← List.getD_eq_getElem _ _ (by rw [hotnL]; exact B.fOpen.2), hotn_eq _ hfOpen_mem]
    simp only [BandSphere.l107PeelCenterF, ↓reduceDIte, hkept_eq]
    exact ((l107_eqRec_fin_val (hkept_eq ▸ hMcF_eq) _).trans
      (BandSphere.l107IdxFin_val_of_mem B.l107Peel0Kept_pos (hkept_eq ▸ hfOpen_mem))).symm
  have hotnValid : L107PeelOtnValid ⟨G, n, B, 0, hm⟩ (oldToNewTable B.M.toMap side) := by
    refine ⟨hotnL, fun z _ => ?_, fun z _ hz => ?_⟩
    · rw [← hMcF_eq]
      exact oldToNewTable_lt (hkept_eq ▸ B.l107Peel0Kept_pos) z
    · have hz_mem : z ∈ keptFlagsBySide B.M.toMap side := by
        rcases hz with hin | hon
        · exact ((keptFlagsBySide_spec topCyc B.fOpen side hside_iff).2 z).mpr
            (Or.inl (Relation.EqvGen.symm _ _ hin))
        · exact ((keptFlagsBySide_spec topCyc B.fOpen side hside_iff).2 z).mpr
            (onCycle_side_or_kept B.valid.1 B.sphere htop_c B.fOpen z hon)
      rw [hotn_eq z hz_mem, hkept_eq]
      change B.l107Peel0Kept.idxOf z = (B.l107PeelOtn 0 hm z).1
      rw [BandSphere.l107PeelOtn, dite_eq_left rfl]
      exact ((l107_eqRec_fin_val (hkept_eq ▸ hMcF_eq) _).trans
        (BandSphere.l107IdxFin_val_of_mem B.l107Peel0Kept_pos (hkept_eq ▸ hz_mem))).symm
  let M' := concretePeelMap B.M (B.M.toMap.alignCycleToSide topCyc B.fOpen) (keptFlagsBySide B.M.toMap side)
  have hM'F : M'.F = (keptFlagsBySide B.M.toMap side).length := rfl
  have hblk_scr :
      Assn.list pScr (cycleMarkArray B.M.toMap topCyc) *
      Assn.list (pScr + F) side * Assn.block (pScr + F + F) F *
      Assn.list (pScr + F + F + F) (C'.map Fin.val) *
      (Assn.list (pScr + F + F + F + topCyc.length) ((keptFlagsBySide B.M.toMap side).map Fin.val) *
       Assn.free (pScr + F + F + F + topCyc.length + M'.F) (F - M'.F))
      ≤ Assn.block pScr (4 * F + topCyc.length) := by
    have hkl : M'.F ≤ F := keptFlagsBySide_length_le B.M.toMap side
    have h4 : Assn.list (pScr + F + F + F + topCyc.length) ((keptFlagsBySide B.M.toMap side).map Fin.val) *
        Assn.free (pScr + F + F + F + topCyc.length + M'.F) (F - M'.F)
        ≤ Assn.block (pScr + F + F + F + topCyc.length) F := by
      calc _ ≤ Assn.block (pScr + F + F + F + topCyc.length) M'.F *
            Assn.block (pScr + F + F + F + topCyc.length + M'.F) (F - M'.F) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block (by simp [hM'F])) (Assn.free_le_block _ _)
        _ = Assn.block (pScr + F + F + F + topCyc.length) F := by
            rw [l107_block_merge, show M'.F + (F - M'.F) = F by wr_omega]
    calc _ ≤ Assn.block pScr F * Assn.block (pScr + F) F * Assn.block (pScr + F + F) F *
          Assn.block (pScr + F + F + F) topCyc.length *
          Assn.block (pScr + F + F + F + topCyc.length) F := by
          gcongr
          · exact Assn.list_le_block (cycleMarkArray_spec B.valid.1 topCyc).1
          · exact Assn.list_le_block hsideL
          · exact Assn.list_le_block (by simp [C', Map.alignCycleToSide_length])
      _ = Assn.block pScr (4 * F + topCyc.length) := by
          rw [l107_block_merge, show pScr + F + F = pScr + (F + F) by wr_omega, l107_block_merge,
              show pScr + (F + F) + F = pScr + (F + F + F) by wr_omega, l107_block_merge,
              show pScr + (F + F + F) + topCyc.length = pScr + (F + F + F + topCyc.length) by wr_omega,
              l107_block_merge]
          congr 1; wr_omega
  have hc0_val_lt : c0.1 < F := c0.2
  have hc02_val_lt : (B.M.t2 c0).1 < F := (B.M.t2 c0).2
  have hfOpen_lt : B.fOpen.1 < F := B.fOpen.2
  sep_step; (try subst c0_1); rw [hc0_g]
  sep_step; (try subst c02); rw [ht2_c0]
  sep_step; (try subst outF); rw [houtF_eq]
  sep_step; (try subst ctrF); rw [hctrF_eq]
  sep_step; sep_step; sep_step
  sep_apply hblk_scr
  rw [hMc_eq]
  have hres3 : (((List.replicate 3 0).set 0 (B.l107PeelMap 0 hm).F).set 1 (B.l107PeelOuterF 0 hm).1).set 2
      (B.l107PeelCenterF 0 hm).1 =
      [(B.l107PeelMap 0 hm).F, (B.l107PeelOuterF 0 hm).1, (B.l107PeelCenterF 0 hm).1] := rfl
  rw [hres3]
  have hout1 : ∀ z0 : Fin F, (List.replicate F 1).getD z0.1 0 = 1 ↔ B.outM 0 z0 := fun z0 => by
    have hz0 : z0.1 < (List.replicate F 1).length := by simp [z0.2]
    rw [List.getD_eq_getElem _ _ hz0]; simp [BandSphere.outM]
  have houtB : ∀ z0 < F, (List.replicate F 1).getD z0 0 = 0 ∨ (List.replicate F 1).getD z0 0 = 1 :=
    fun z0 hz => by
      have hz0 : z0 < (List.replicate F 1).length := by simp [hz]
      rw [List.getD_eq_getElem _ _ hz0]; simp
  have hinT : ∀ z0 : Fin F, side.getD z0.1 0 = 1 ↔ B.inTop z0 := fun z0 =>
    (hside_iff z0).trans ⟨fun h => Relation.EqvGen.symm _ _ h, fun h => Relation.EqvGen.symm _ _ h⟩
  sep_run
  rw [mul_comm]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by dsimp only [F, topCyc]; wr_omega))


end MinorDecomp

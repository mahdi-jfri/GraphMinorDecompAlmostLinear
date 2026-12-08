module

public import MinorDecomp.Dyn.WramRefineGraftSpec
public import MinorDecomp.Dyn.WramRefineDriverCfg
public import MinorDecomp.Dyn.WramRefineDriverPrep

import Mathlib.Tactic.Linarith
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The graft call of `refRefine` (`refGraftStage`)

Step 6 of `refRefine` calls the graft `refGraftComponents` (`refGraftComponentsSpec`). The graft
reads two mark arrays of `cap` words that the steady state keeps zero: `inF`, which marks the
slots of the exploration of `X`, and `inBlk`, which the graft fills itself. So `refGraftStage`
does three things around the call.

* Before the call it writes the marks `inF` with `tdSetMarks`: `1` at the slots of `W` and of
  `EV`, and then `0` at the slots of `BV`. These are the slots of the exploration
  (`refInFMarks_eq`): `W` lies in the exploration, `EV` is the rest of the exploration with the
  blockages, and no blockage is in the exploration. It also writes the 6-word configuration of
  the graft.
* After the call it clears the marks: `inF` at the slots of `W` and of `EV`, and `inBlk` at the
  slots of `BV`. The post of the graft says that the marks are zero at all other slots, so both
  arrays are zero again (`refClear_two`, `refClear_one`).

The time of the marks is `O(|W| + |EV| + |BV| + 1)`, which the cost of the graft covers.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD
open scoped Classical

section RefGraftStage

/-! ## The marks -/

/-- The marks `inF` that `refGraftStage` writes: `1` at the slots in `Wn` and `EVn`, and then
`0` at the slots in `BVn`. -/
def refInFMarks (cap : ℕ) (Wn EVn BVn : List ℕ) : List ℕ :=
  setMarksModel BVn (setMarksModel EVn (setMarksModel Wn (List.replicate cap 0) 1 Wn.length) 1
    EVn.length) 0 BVn.length

/-- The marks of a list of slots: the slot `x` is set when it is in the list. -/
lemma setMarksModel_getD_mem {nodes mark : List ℕ} {val x : ℕ} (hx : x < mark.length) :
    (setMarksModel nodes mark val nodes.length).getD x 0 =
      if x ∈ nodes then val else mark.getD x 0 := by
  rw [setMarksModel_getD hx]
  have : (∃ j < nodes.length, nodes.getD j 0 = x) ↔ x ∈ nodes := exists_getD_eq_iff_mem
  by_cases h : x ∈ nodes
  · rw [ite_eq_left (this.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]

lemma refInFMarks_length (cap : ℕ) (Wn EVn BVn : List ℕ) :
    (refInFMarks cap Wn EVn BVn).length = cap := by
  simp only [refInFMarks, setMarksModel_length, List.length_replicate]

/-- An entry of `refInFMarks`: `0` at the slots in `BVn`, and else `1` exactly at the slots in
`Wn` or `EVn`. -/
lemma refInFMarks_getD {cap : ℕ} {Wn EVn BVn : List ℕ} {s : ℕ} (hs : s < cap) :
    (refInFMarks cap Wn EVn BVn).getD s 0 =
      if s ∈ BVn then 0 else if s ∈ Wn ∨ s ∈ EVn then 1 else 0 := by
  unfold refInFMarks
  rw [setMarksModel_getD_mem (by simp only [setMarksModel_length, List.length_replicate]; exact hs),
    setMarksModel_getD_mem (by simp only [setMarksModel_length, List.length_replicate]; exact hs),
    setMarksModel_getD_mem (by simp only [List.length_replicate]; exact hs),
    List.getD_eq_getElem _ 0 (by simp only [List.length_replicate]; exact hs),
    List.getElem_replicate]
  by_cases hB : s ∈ BVn
  · simp only [hB, ↓reduceIte]
  · by_cases hE : s ∈ EVn <;> by_cases hW : s ∈ Wn <;> simp [hB, hE, hW]

/-- **The marks of `refInFMarks` are the marks of the exploration** (`RefGraftPre.inF_eq`), for
the slots of `W`, of the reached nodes `EV` and of the blockages `BV`. A blockage is not in the
exploration, since it is its own ancestor; the nodes of `W` are in it
(`pref_subset_exploration`); and the other nodes of `EV` are in it by the choice of `EV`. -/
lemma refInFMarks_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} {W EV BV : List V} {X : Finset ℕ} {nid : V → ℕ} {cap : ℕ}
    (hinj : Function.Injective nid) (hpref : D.tree.IsPrefix W.toFinset)
    (hEV : ∀ y, y ∈ EV ↔
      y ∈ (exploration G VG D W.toFinset X \ W.toFinset) ∪ blockages G VG D W.toFinset X)
    (hBV : ∀ y, y ∈ BV ↔ y ∈ blockages G VG D W.toFinset X) :
    ∀ s < cap, (refInFMarks cap (W.map nid) (EV.map nid) (BV.map nid)).getD s 0 =
      if ∃ x ∈ exploration G VG D W.toFinset X, nid x = s then 1 else 0 := by
  intro s hs
  rw [refInFMarks_getD hs]
  have hblk_out : ∀ x, x ∈ blockages G VG D W.toFinset X → x ∉ exploration G VG D W.toFinset X :=
    fun x hx hxE => (mem_exploration_iff.mp hxE) x (D.tree.ancestor_refl x)
      (mem_blockages_iff.mp hx)
  have hWsub := pref_subset_exploration (G := G) (VG := VG) hpref X
  by_cases hB : s ∈ BV.map nid
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hB
    rw [ite_eq_left hB, ite_eq_right]
    rintro ⟨y, hy, hyx⟩
    rw [hinj hyx] at hy
    exact hblk_out x ((hBV x).mp hx) hy
  · rw [ite_eq_right hB]
    by_cases hWE : s ∈ W.map nid ∨ s ∈ EV.map nid
    · rw [ite_eq_left hWE, ite_eq_left]
      rcases hWE with h | h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        exact ⟨x, hWsub (List.mem_toFinset.mpr hx), rfl⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        refine ⟨x, ?_, rfl⟩
        rcases Finset.mem_union.mp ((hEV x).mp hx) with h1 | h1
        · exact (Finset.mem_sdiff.mp h1).1
        · exact absurd (List.mem_map.mpr ⟨x, (hBV x).mpr h1, rfl⟩) hB
    · rw [ite_eq_right hWE, ite_eq_right]
      rintro ⟨x, hx, rfl⟩
      by_cases hxW : x ∈ W
      · exact hWE (Or.inl (List.mem_map.mpr ⟨x, hxW, rfl⟩))
      · exact hWE (Or.inr (List.mem_map.mpr ⟨x, (hEV x).mpr (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hx, fun h => hxW (List.mem_toFinset.mp h)⟩)), rfl⟩))

/-- Clearing the slots in `L₁` and then in `L₂` gives the zero array, when the marks are zero
at every other slot. -/
lemma refClear_two {cap : ℕ} {mark L₁ L₂ : List ℕ} (hlen : mark.length = cap)
    (hz : ∀ s < cap, s ∉ L₁ ++ L₂ → mark.getD s 0 = 0) :
    setMarksModel L₂ (setMarksModel L₁ mark 0 L₁.length) 0 L₂.length = List.replicate cap 0 := by
  apply List.ext_getElem
  · simp only [setMarksModel_length, hlen, List.length_replicate]
  · intro s h1 h2
    have hs : s < cap := by simpa using h2
    rw [List.getElem_replicate, ← List.getD_eq_getElem _ 0 h1,
      setMarksModel_getD_mem (by simp only [setMarksModel_length, hlen]; exact hs),
      setMarksModel_getD_mem (by rw [hlen]; exact hs)]
    by_cases h₂ : s ∈ L₂
    · rw [ite_eq_left h₂]
    · rw [ite_eq_right h₂]
      by_cases h₁ : s ∈ L₁
      · rw [ite_eq_left h₁]
      · rw [ite_eq_right h₁]
        exact hz s hs (by simp [h₁, h₂])

/-- Clearing the slots in `L` gives the zero array, when the marks are zero at every other
slot. -/
lemma refClear_one {cap : ℕ} {mark L : List ℕ} (hlen : mark.length = cap)
    (hz : ∀ s < cap, s ∉ L → mark.getD s 0 = 0) :
    setMarksModel L mark 0 L.length = List.replicate cap 0 := by
  have h := refClear_two (L₁ := []) (L₂ := L) hlen (fun s hs hsL => hz s hs (by simpa using hsL))
  simpa [setMarksModel] using h

/-! ## The configuration block -/

lemma refBlock6 (p : ℕ) :
    Assn.block p 6 =
      (⨆ v, p ↦ v) * (⨆ v, p + 1 ↦ v) * (⨆ v, p + 2 ↦ v) * (⨆ v, p + 3 ↦ v) *
      (⨆ v, p + 4 ↦ v) * (⨆ v, p + 5 ↦ v) := by
  have h6 : (6 : ℕ) = (((((1 + 1) + 1) + 1) + 1) + 1) := rfl
  conv_lhs => rw [h6]
  simp only [Assn.block_add, block_one_lb]

lemma refCells6 (p a b c d e f : ℕ) :
    (p ↦ a) * (p + 1 ↦ b) * (p + 2 ↦ c) * (p + 3 ↦ d) * (p + 4 ↦ e) * (p + 5 ↦ f) =
      Assn.list p [a, b, c, d, e, f] := by
  simp [Assn.list, mul_assoc]

/-! ## The stage -/

/-- The graft call of `refRefine`: writes the marks `inF` with `marksP`, writes the configuration
of the graft, calls the graft `graftP`, and clears the marks `inF` and `inBlk`. Returns the number
of new nodes. -/
wram_def refGraftStage (marksP graftP : ℕ)
    (pCfgG, pInX, pInF, pInBlk, pProfFlat, pMapV, pCompBuf, pPref, kW, pExp, nEV, pBlk, nBV,
     pDXHdr, pActiveHdr, pOrderOut, pScr) {
  _a := marksP(pPref, kW, pInF, 1)
  _b := marksP(pExp, nEV, pInF, 1)
  _c := marksP(pBlk, nBV, pInF, 0)
  mem[pCfgG] := pInX
  mem[pCfgG + 1] := pInF
  mem[pCfgG + 2] := pInBlk
  mem[pCfgG + 3] := pProfFlat
  mem[pCfgG + 4] := pMapV
  mem[pCfgG + 5] := pCompBuf
  kNew := graftP(pCfgG, pPref, kW, pExp, nEV, pBlk, nBV, pDXHdr, pActiveHdr, pOrderOut, pScr)
  _d := marksP(pPref, kW, pInF, 0)
  _e := marksP(pExp, nEV, pInF, 0)
  _f := marksP(pBlk, nBV, pInBlk, 0)
  return kNew
}

/-- The arrays of `D_X` at `hpX`, in the layout of `refXHdrList`. -/
def refDXArrays (ms ell hpX : ℕ) (xPar xLeft xRight xBL xBag subBase : List ℕ) : Assn :=
  Assn.list hpX xPar *
    Assn.list (hpX + refExpandCap ms ell) xLeft *
    Assn.list (hpX + refExpandCap ms ell + refExpandCap ms ell) xRight *
    Assn.list (hpX + refExpandCap ms ell + refExpandCap ms ell + refExpandCap ms ell) xBL *
    Assn.list (hpX + refExpandCap ms ell + refExpandCap ms ell + refExpandCap ms ell +
      refExpandCap ms ell) xBag *
    Assn.list (hpX + refExpandCap ms ell + refExpandCap ms ell + refExpandCap ms ell +
      refExpandCap ms ell + refExpandCap ms ell * ell) subBase

/-- The arrays of the active decomposition that the graft owns, at the pointers of `h`. -/
def refGraftActive (h : DynHdr) (a : DynTDArrays) : Assn :=
  Assn.list h.pPar a.par * Assn.list h.pLeft a.left *
    Assn.list h.pRight a.right * Assn.list h.pBagLen a.bagLen *
    Assn.list h.pBag a.bag * Assn.list h.pEdges a.edges *
    Assn.list h.pDep a.dep * Assn.list h.pHeight a.height *
    Assn.list h.pTop a.top * Assn.list h.pFree a.freeStack

/-- **Specification of `refGraftStage`**, with the arguments `[pCfgG, pInX, pInF, pInBlk,
pProfFlat, pMapV, pCompBuf, pPref, |W|, pExp, |EV|, pBlk, |BV|, pDXHdr, pActiveHdr, pOrderOut,
pScr]`. It is `refGraftComponentsSpec`, with three changes: the 6 words at `pCfgG` are a block
on entry, the marks at `pInF` are zero on entry and the input `d` holds the marks
`refInFMarks` of the slots of `W`, `EV` and `BV`, and both mark arrays at `pInF` and `pInBlk`
are zero on exit. -/
noncomputable def refGraftStageSpec (ws : ℕ) : Spec RefGraftIn where
  pre := fun d args =>
    ⨆ (pCfgG : ℕ) (pPref : ℕ) (pExp : ℕ) (pBlk : ℕ) (pDXHdr : ℕ) (pActiveHdr : ℕ)
      (pOrderOut : ℕ) (pScr : ℕ),
      ⌜args = [pCfgG, d.pInX, d.pInF, d.pInBlk, d.pProfFlat, d.pMapV, d.pCompBuf, pPref,
          d.W.length, pExp, d.EV.length, pBlk, d.BV.length, pDXHdr, pActiveHdr, pOrderOut,
          pScr] ∧
        RefGraftPre d ∧
        d.inF = refInFMarks d.h.cap (d.W.map d.nid) (d.EV.map d.nid) (d.BV.map d.nid) ∧
        pScr + refGraftWordNeed d < 2 ^ ws⌝ *
      Assn.block pCfgG 6 *
      Assn.list pPref (d.W.map d.nid) * Assn.list pExp d.expL * Assn.list pBlk d.blkL *
      Assn.list pDXHdr (refXHdrList d.rootX d.mX d.ms (dynEllAut d.k) d.hpX) *
      refDXArrays d.ms (dynEllAut d.k) d.hpX d.xPar d.xLeft d.xRight d.xBL d.xBag d.subBase *
      Assn.list pActiveHdr d.h.toList * refGraftActive d.h d.a *
      Assn.list d.pInX d.inX * Assn.list d.pInF (List.replicate d.h.cap 0) *
      Assn.list d.pInBlk (List.replicate d.h.cap 0) * Assn.list d.pProfFlat d.profF *
      Assn.list d.pMapV (List.replicate d.n 0) * Assn.block d.pCompBuf d.h.cap *
      Assn.block pOrderOut d.h.cap *
      Assn.block pScr (refGraftScrWords d)
  post := fun d args r =>
    ⨆ (pCfgG : ℕ) (pPref : ℕ) (pExp : ℕ) (pBlk : ℕ) (pDXHdr : ℕ) (pActiveHdr : ℕ)
      (pOrderOut : ℕ) (pScr : ℕ) (h' : DynHdr) (a' : DynTDArrays) (m' : ℕ)
      (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ) (ordF : List ℕ)
      (xPar' : List ℕ) (xLeft' : List ℕ) (xRight' : List ℕ) (xBL' : List ℕ)
      (xBag' : List ℕ) (subBase' : List ℕ),
      ⌜args = [pCfgG, d.pInX, d.pInF, d.pInBlk, d.pProfFlat, d.pMapV, d.pCompBuf, pPref,
          d.W.length, pExp, d.EV.length, pBlk, d.BV.length, pDXHdr, pActiveHdr, pOrderOut,
          pScr] ∧
        r ≤ d.h.cap ∧ ordF.length = d.h.cap ∧
        RefGraftOut d h' a' D' nid' (ordF.take r) ∧
        xPar'.length = d.xPar.length ∧ xLeft'.length = d.xLeft.length ∧
        xRight'.length = d.xRight.length ∧ xBL'.length = d.xBL.length ∧
        xBag'.length = d.xBag.length ∧ subBase'.length = d.subBase.length⌝ *
      Assn.list pCfgG [d.pInX, d.pInF, d.pInBlk, d.pProfFlat, d.pMapV, d.pCompBuf] *
      Assn.list pPref (d.W.map d.nid) * Assn.list pExp d.expL * Assn.list pBlk d.blkL *
      Assn.list pDXHdr (refXHdrList d.rootX d.mX d.ms (dynEllAut d.k) d.hpX) *
      refDXArrays d.ms (dynEllAut d.k) d.hpX xPar' xLeft' xRight' xBL' xBag' subBase' *
      Assn.list pActiveHdr h'.toList * refGraftActive d.h a' *
      Assn.list d.pInX d.inX * Assn.list d.pInF (List.replicate d.h.cap 0) *
      Assn.list d.pInBlk (List.replicate d.h.cap 0) * Assn.list d.pProfFlat d.profF *
      Assn.list d.pMapV (List.replicate d.n 0) * Assn.block d.pCompBuf d.h.cap *
      Assn.list pOrderOut ordF *
      Assn.block pScr (refGraftScrWords d)

/-- The lists of the reached nodes and of the blockages are at most `cap` long, since their
slots start the arrays of the search, of `cap` words. The prefix is too, by the room of the
graft. -/
lemma RefGraftPre.lengths_le {d : RefGraftIn} (hp : RefGraftPre d) :
    d.W.length ≤ d.h.cap ∧ d.EV.length ≤ d.h.cap ∧ d.BV.length ≤ d.h.cap := by
  have h1 : (d.expL.take d.EV.length).length = d.EV.length := by
    rw [hp.exp_take, List.length_map]
  have h2 : (d.blkL.take d.BV.length).length = d.BV.length := by
    rw [hp.blk_take, List.length_map]
  rw [List.length_take, hp.exp_len] at h1
  rw [List.length_take, hp.blk_len] at h2
  have := hp.room
  refine ⟨?_, by wr_omega, by wr_omega⟩
  have : d.W.length ≤ (2 * dynBagCap d.k + 2) * (d.W.length + d.EV.length) :=
    le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by wr_omega))
  wr_omega

/-- The slots of the nodes of the decomposition are below `cap` (`RefActiveRep.nid_lt`). -/
lemma RefGraftPre.slots_lt {d : RefGraftIn} (hp : RefGraftPre d) (L : List (Fin d.m)) :
    ∀ i (hi : i < (L.map d.nid).length), (L.map d.nid)[i]'hi < d.h.cap := by
  intro i hi
  rw [List.getElem_map]
  exact hp.rep.nid_lt _

set_option maxHeartbeats 2000000 in
/-- `refGraftStage` meets `refGraftStageSpec`. Its cost is the cost of the graft, six runs of
`tdSetMarks` and a constant. -/
theorem refGraftStage_meets {ws : ℕ} {prog : Program} {f marksP graftP : ℕ} {Kg : ℕ}
    (hf : prog.procs[f]? = some (refGraftStage marksP graftP))
    (hmarks : Meets ws prog marksP ((tdSetMarksSpec ws).withCost fun (nodes, _, _) _ =>
      40 * nodes.length + 30))
    (hgraft : Meets ws prog graftP ((refGraftComponentsSpec ws).withCost fun d _ =>
      Kg * refGraftCost d)) :
    Meets ws prog f ((refGraftStageSpec ws).withCost fun d _ =>
      Kg * refGraftCost d + 80 * (d.W.length + d.EV.length + d.BV.length) + 300) := by
  sep_enter d with hpre hinF hws
  sep_words
  obtain ⟨hWle, hEVle, hBVle⟩ := hpre.lengths_le
  have hneed : 64 * (d.h.cap + 1) ≤ refGraftWordNeed d := by
    unfold refGraftWordNeed
    have := Nat.le_mul_of_pos_right (64 * (d.h.cap + d.n + refExpandCap d.ms (dynEllAut d.k) + 1))
      (by wr_omega : 0 < dynBagCap d.k * dynBagCap d.k + 1)
    have : 64 * (d.h.cap + 1) ≤
        64 * (d.h.cap + d.n + refExpandCap d.ms (dynEllAut d.k) + 1) := by
      wr_omega
    wr_omega
  have hcap_ws : 2 * d.h.cap + 32 < 2 ^ ws := by wr_omega
  have hWs := hpre.slots_lt d.W
  have hEVs := hpre.slots_lt d.EV
  have hBVs := hpre.slots_lt d.BV
  -- The arrays of the search start with the slots of `EV` and `BV`.
  have hexp : d.expL = d.EV.map d.nid ++ d.expL.drop d.EV.length := by
    rw [← hpre.exp_take, List.take_append_drop]
  have hblk : d.blkL = d.BV.map d.nid ++ d.blkL.drop d.BV.length := by
    rw [← hpre.blk_take, List.take_append_drop]
  sep_apply (show Assn.list pExp d.expL = Assn.list pExp (d.EV.map d.nid) *
      Assn.list (pExp + (d.EV.map d.nid).length) (d.expL.drop d.EV.length) from by
    conv_lhs => rw [hexp]
    exact Assn.list_append _ _ _)
  sep_apply (show Assn.list pBlk d.blkL = Assn.list pBlk (d.BV.map d.nid) *
      Assn.list (pBlk + (d.BV.map d.nid).length) (d.blkL.drop d.BV.length) from by
    conv_lhs => rw [hblk]
    exact Assn.list_append _ _ _)
  -- The marks of the exploration.
  have hlen0 : (List.replicate d.h.cap 0).length = d.h.cap := List.length_replicate
  have hm1 : ∀ i (hi : i < (d.W.map d.nid).length),
      (d.W.map d.nid)[i]'hi < (List.replicate d.h.cap 0).length := by
    intro i hi; rw [hlen0]; exact hWs i hi
  sep_step from ((d.W.map d.nid, List.replicate d.h.cap 0, 1) : List ℕ × List ℕ × ℕ)
  wr_set mk1 := setMarksModel (d.W.map d.nid) (List.replicate d.h.cap 0) 1 (d.W.map d.nid).length
    with hmk1
  have hmk1L : mk1.length = d.h.cap := by rw [hmk1, setMarksModel_length, hlen0]
  have hm2 : ∀ i (hi : i < (d.EV.map d.nid).length), (d.EV.map d.nid)[i]'hi < mk1.length := by
    intro i hi; rw [hmk1L]; exact hEVs i hi
  sep_step from ((d.EV.map d.nid, mk1, 1) : List ℕ × List ℕ × ℕ)
  wr_set mk2 := setMarksModel (d.EV.map d.nid) mk1 1 (d.EV.map d.nid).length with hmk2
  have hmk2L : mk2.length = d.h.cap := by rw [hmk2, setMarksModel_length, hmk1L]
  have hm3 : ∀ i (hi : i < (d.BV.map d.nid).length), (d.BV.map d.nid)[i]'hi < mk2.length := by
    intro i hi; rw [hmk2L]; exact hBVs i hi
  sep_step from ((d.BV.map d.nid, mk2, 0) : List ℕ × List ℕ × ℕ)
  have hmk3 : setMarksModel (d.BV.map d.nid) mk2 0 (d.BV.map d.nid).length = d.inF := by
    rw [hinF]; rfl
  rw [hmk3]
  -- The configuration of the graft.
  sep_apply refBlock6 pCfgG
  have hpC : pCfgG + 5 < 2 ^ ws := by
    have := hwords (by simp); wr_omega
  sep_step -- mem[pCfgG] := d.pInX
  sep_step -- mem[pCfgG + 1] := d.pInF
  sep_step -- mem[pCfgG + 2] := d.pInBlk
  sep_step -- mem[pCfgG + 3] := d.pProfFlat
  sep_step -- mem[pCfgG + 4] := d.pMapV
  sep_step -- mem[pCfgG + 5] := d.pCompBuf
  sep_apply refCells6 pCfgG d.pInX d.pInF d.pInBlk d.pProfFlat d.pMapV d.pCompBuf
  sep_apply (show Assn.list pExp (d.EV.map d.nid) *
      Assn.list (pExp + (d.EV.map d.nid).length) (d.expL.drop d.EV.length) =
      Assn.list pExp d.expL from by
    conv_rhs => rw [hexp]
    exact (Assn.list_append _ _ _).symm)
  sep_apply (show Assn.list pBlk (d.BV.map d.nid) *
      Assn.list (pBlk + (d.BV.map d.nid).length) (d.blkL.drop d.BV.length) =
      Assn.list pBlk d.blkL from by
    conv_rhs => rw [hblk]
    exact (Assn.list_append _ _ _).symm)
  unfold refDXArrays refGraftActive
  sep_step from d with hr hordL hout hinFl hinFz hblkl hblkz hxP hxL hxR hxB hxG hxS
  -- Clear the marks.
  sep_apply (show Assn.list pExp d.expL = Assn.list pExp (d.EV.map d.nid) *
      Assn.list (pExp + (d.EV.map d.nid).length) (d.expL.drop d.EV.length) from by
    conv_lhs => rw [hexp]
    exact Assn.list_append _ _ _)
  sep_apply (show Assn.list pBlk d.blkL = Assn.list pBlk (d.BV.map d.nid) *
      Assn.list (pBlk + (d.BV.map d.nid).length) (d.blkL.drop d.BV.length) from by
    conv_lhs => rw [hblk]
    exact Assn.list_append _ _ _)
  have hc1 : ∀ i (hi : i < (d.W.map d.nid).length), (d.W.map d.nid)[i]'hi < inF'.length := by
    intro i hi; rw [hinFl]; exact hWs i hi
  sep_step from ((d.W.map d.nid, inF', 0) : List ℕ × List ℕ × ℕ)
  have hc2 : ∀ i (hi : i < (d.EV.map d.nid).length), (d.EV.map d.nid)[i]'hi <
      (setMarksModel (d.W.map d.nid) inF' 0 (d.W.map d.nid).length).length := by
    intro i hi; rw [setMarksModel_length, hinFl]; exact hEVs i hi
  have hc2L : (setMarksModel (d.W.map d.nid) inF' 0 (d.W.map d.nid).length).length = d.h.cap := by
    rw [setMarksModel_length, hinFl]
  sep_step from ((d.EV.map d.nid, setMarksModel (d.W.map d.nid) inF' 0 (d.W.map d.nid).length, 0) :
    List ℕ × List ℕ × ℕ)
  rw [refClear_two hinFl (fun s hs h => hinFz s hs (by rwa [List.map_append]))]
  have hc3 : ∀ i (hi : i < (d.BV.map d.nid).length), (d.BV.map d.nid)[i]'hi < inBlk'.length := by
    intro i hi; rw [hblkl]; exact hBVs i hi
  sep_step from ((d.BV.map d.nid, inBlk', 0) : List ℕ × List ℕ × ℕ)
  rw [refClear_one hblkl hblkz]
  sep_apply (show Assn.list pExp (d.EV.map d.nid) *
      Assn.list (pExp + (d.EV.map d.nid).length) (d.expL.drop d.EV.length) =
      Assn.list pExp d.expL from by
    conv_rhs => rw [hexp]
    exact (Assn.list_append _ _ _).symm)
  sep_apply (show Assn.list pBlk (d.BV.map d.nid) *
      Assn.list (pBlk + (d.BV.map d.nid).length) (d.blkL.drop d.BV.length) =
      Assn.list pBlk d.blkL from by
    conv_rhs => rw [hblk]
    exact (Assn.list_append _ _ _).symm)
  sep_step -- return kNew
  sep_exists pCfgG, pPref, pExp, pBlk, pDXHdr, pActiveHdr, pOrderOut, pScr, h', a', m', D', nid',
    ordF, xPar', xLeft', xRight', xBL', xBag', subBase'

end RefGraftStage

end MinorDecomp.Dyn

module

public import MinorDecomp.Lean.DownWLCase3
import MinorDecomp.Wram.FastArithHook

/-!
# The hypotheses of the calls in one turn of the loop of Lemma 9.9

In the turn of the node `y = q[i]`, the program contracts the children of `y` in `P_s` into `y`
(`dwKids`), then runs Case 3 (`dwCase3`). This file proves the hypotheses of these calls from
the invariant of the loop (`DwInv`), the room of the loop (`DwCtx`) and the resources used so
far (`DwRes`), and turns their outputs back into the invariant at `i`.

All sizes are bounded through `s`, the size of the torso of `y` at the start. The children of
`y` in `P_s` have at most `2^{2k} + 1` hyperedges of at most `2k` vertices, so there are at most
`deg(y) ≤ s` of them, and their torsos have size at most `(2k + 1) (2^{2k} + 1)` each. After
Case 2, the torso of `y` has size at most `dwE k s`.
-/

public section

namespace MinorDecomp

open DownWL

namespace SBDState

variable {G : HGraph ℕ ℕ} {L : SBDLayout} {w k : ℕ} {S0 : SBDState} {q : List ℕ} {M i : ℕ}
  {S : SBDState} {ps : List ℕ} {sideP : Finset ℕ → Prop} {unbrA : ℕ}
  {psProp : SBDState → ℕ → Prop}

/-- The sizes at the start of the turn of `y = q[i]`, for an internal node `y`. -/
structure TurnSizes (G : HGraph ℕ ℕ) (k : ℕ) (S0 S : SBDState) (y : ℕ) (ps : List ℕ) : Prop where
  size : S.nSize.getD y 0 = saF S0 y
  deg : (S.nodeHalfEdges y).length ≤ saF S0 y
  kids_len : (S.psKids y ps).length ≤ saF S0 y
  kSize : saF S0 y + S.kSize (S.psKids y ps) ≤ dwE k (saF S0 y)
  kDeg : S.kDeg (S.psKids y ps) ≤ dwE k (saF S0 y)

/-- The budget of the turns from `i` on fits in `M`. -/
lemma DwCtx.budget (hC : DwCtx w k S0 q M) (hi : i < q.length) :
    dwSum S0 k (q.drop (i + 1)) + dwStepCost k (saF S0 (q.getD i 0)) ≤ M := by
  have h1 := dwSum_drop S0 k hi
  have h2 := dwSum_drop_le S0 k q i
  have h3 := hC.sum_le
  wr_omega
where
  dwSum_drop_le (S0 : SBDState) (k : ℕ) (q : List ℕ) (i : ℕ) :
      dwSum S0 k (q.drop i) ≤ dwSum S0 k q := by
    have := dwSum_take_add_drop S0 k q i; wr_omega

/-- **Generic sizes at the start of the turn.** -/
theorem LoopInv.turnSizes (hP : LoopPre G k S0 q)
    (hI : LoopInv G k S0 q (i + 1) S ps sideP unbrA psProp)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) :
    TurnSizes G k S0 S (q.getD i 0) ps := by
  wr_set y := q.getD i 0 with hy_def
  have hyq : y ∈ q.take (i + 1) := (mem_take_succ hi).mpr (Or.inr rfl)
  obtain ⟨hya, hyl, -, -, hdeg, hsz, -⟩ := hI.unr y hyq
  have hVA := hI.va
  have hV := hVA.1
  have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
  have hyc : y < S.capN := by rw [hI.capN]; exact hyS0.1
  have hyl' : S.nIsLeaf.getD y 0 = 0 := by rw [hyl]; exact hint
  let yN : S.ActiveNode := ⟨y, hyc, hya⟩
  have hs : S.nSize.getD y 0 = saF S0 y := by
    unfold saF; rw [if_pos hint]; exact hsz
  have hdl : (S.nodeHalfEdges y).length = S.nDeg.getD y 0 := (hV.node_dll y hyc hya).2.1
  have hds : S.nDeg.getD y 0 ≤ saF S0 y := by rw [← hs]; exact nDeg_le_nSize hV yN hyl'
  have hkl : (S.psKids y ps).length ≤ saF S0 y :=
    (psKids_length_le hV hyc hya ps).trans hds
  have hkid : ∀ h ∈ S.psKids y ps, S.nDeg.getD (S.kidOf h) 0 ≤ 2 ^ (2 * k) + 1 ∧
      S.nSize.getD (S.kidOf h) 0 ≤ (2 * k + 1) * (2 ^ (2 * k) + 1) := by
    intro h hh
    have hm : S.kidOf h ∈ (S.psKids y ps).map S.kidOf := List.mem_map_of_mem hh
    obtain ⟨hch, hpc⟩ := (mem_psKids_iff hV hyc hya ps _).mp hm
    have hpn := hI.ps_node _ hch.1 hch.2.1 hpc
    have hd := hpn.2.2.1
    refine ⟨hd, ?_⟩
    have := nSize_le_deg hVA ⟨_, hch.1, hch.2.1⟩ hpn.1 (hI.adh hV)
    exact this.trans (Nat.mul_le_mul_left _ hd)
  have hks := kSize_le_mul (S := S) (hs := S.psKids y ps) (fun h hh => (hkid h hh).2)
  have hkd := kDeg_le_mul (S := S) (hs := S.psKids y ps) (fun h hh => (hkid h hh).1)
  have hE : dwE k (saF S0 y) = saF S0 y * ((2 * k + 1) * (2 ^ (2 * k) + 1)) + saF S0 y := by
    unfold dwE; ring
  have hm1 := Nat.mul_le_mul_right ((2 * k + 1) * (2 ^ (2 * k) + 1)) hkl
  have hm2 := Nat.mul_le_mul_right (2 ^ (2 * k) + 1) hkl
  have hm3 : saF S0 y * (2 ^ (2 * k) + 1) ≤ saF S0 y * ((2 * k + 1) * (2 ^ (2 * k) + 1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by wr_omega))
  exact ⟨hs, hdl ▸ hds, hkl, by wr_omega, by wr_omega⟩

/-- **Generic hypotheses of `dwKids`** in the turn of `y = q[i]`. -/
theorem LoopInv.kidsCtx (hP : LoopPre G k S0 q) (hC : DwCtx w k S0 q M)
    (hI : LoopInv G k S0 q (i + 1) S ps sideP unbrA psProp)
    (hR : DwRes L w S0 (dwSum S0 k (q.drop (i + 1))) S)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) {tcLen : ℕ}
    (htc : 2 * M ≤ tcLen) :
    KidsCtx w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen := by
  have hT := LoopInv.turnSizes hP hI hi hint
  have hB := hC.budget hi
  have hc1 := dwE_le_dwStepCost k (saF S0 (q.getD i 0))
  wr_set y := q.getD i 0 with hy_def
  have hyq : y ∈ q.take (i + 1) := (mem_take_succ hi).mpr (Or.inr rfl)
  obtain ⟨hya, -, -, -, -, -, -⟩ := hI.unr y hyq
  have hV := hI.va.1
  have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
  have hyc : y < S.capN := by rw [hI.capN]; exact hyS0.1
  have hok := psKids_ok hV hyc hya ps (fun c hc hpc => (hI.ps_node c hc.1 hc.2.1 hpc).1)
  have hk1 := hT.kSize; have hk2 := hT.kDeg
  have r1 := hR.vNext; have r2 := hR.edgeNext; have r3 := hR.incNext; have r4 := hR.numEdges
  have r5 := hR.totalInc
  have c1 := hC.vCap; have c2 := hC.eCap; have c3 := hC.iCap; have c4 := hC.wV
  have c5 := hC.wNum; have c6 := hC.wTot; have c7 := hC.wI; have c8 := hC.wM
  have hsz := hT.size
  exact ⟨hok.nodup, hok.mem, hok.leaf, by rw [hR.capV]; wr_omega, by rw [hR.capE]; wr_omega,
    by rw [hR.capI]; wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by rw [hR.capI]; wr_omega, by wr_omega⟩

/-- The sizes after Case 2 of the turn of `y = q[i]`. -/
structure Case2Sizes (k : ℕ) (S0 S1 : SBDState) (y : ℕ) : Prop where
  n_le : (S1.childArena y).length ≤ dwE k (saF S0 y)
  e_le : lsSumInc S1.hg.toHGraph (S1.childArena y) ≤ dwE k (saF S0 y)
  deg_le : (S1.nodeHalfEdges y).length ≤ dwE k (saF S0 y)
  size_le : S1.nSize.getD y 0 ≤ dwE k (saF S0 y)

/-- **Generic sizes after Case 2.** -/
theorem LoopMid.case2Sizes {S1 : SBDState} {tcLen : ℕ} {tc : List ℕ}
    (hP : LoopPre G k S0 q) (hI : LoopInv G k S0 q (i + 1) S ps sideP unbrA psProp)
    (hM : LoopMid G k S0 q i S1 ps sideP unbrA psProp)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    (hyr : q.getD i 0 ≠ S0.root)
    (hK : KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
      (S.psKids (q.getD i 0) ps).length S1 tc) :
    Case2Sizes k S0 S1 (q.getD i 0) := by
  have hT := LoopInv.turnSizes hP hI hi hint
  wr_set y := q.getD i 0 with hy_def
  have hV1 := hM.va.1
  have hyc : y < S1.capN := hK.yc
  let yN : S1.ActiveNode := ⟨y, hyc, hK.ya⟩
  have hyr' : y ≠ S1.root := by rw [hM.root]; exact hyr
  have hsz := hK.ySize
  rw [List.take_length] at hsz
  have hk := hT.kSize
  rw [hT.size] at hsz
  have h1 : S1.nSize.getD y 0 ≤ dwE k (saF S0 y) := by wr_omega
  have h2 := nDeg_le_nSize hV1 yN hK.yl
  have h3 := childArena_length hV1 yN hyr' hK.yl
  have h4 := lsSumInc_childArena_le hV1 yN hK.yl
  have h5 : (S1.nodeHalfEdges y).length = S1.nDeg.getD y 0 := (hV1.node_dll y hyc hK.ya).2.1
  change S1.nDeg.getD y 0 ≤ S1.nSize.getD y 0 at h2
  change (S1.childArena y).length + 1 = S1.nDeg.getD y 0 at h3
  change lsSumInc S1.hg.toHGraph (S1.childArena y) ≤ S1.nSize.getD y 0 at h4
  exact ⟨by wr_omega, by wr_omega, by wr_omega, h1⟩

/-- **Generic hypotheses of the split of Lemma 8.3** in Case 3 of the turn of `y = q[i]`. -/
theorem LoopMid.famCtx {S1 : SBDState} {tcLen : ℕ} {tc : List ℕ}
    (hP : LoopPre G k S0 q) (hC : DwCtx w k S0 q M)
    (hI : LoopInv G k S0 q (i + 1) S ps sideP unbrA psProp)
    (hM : LoopMid G k S0 q i S1 ps sideP unbrA psProp) (hi : i < q.length)
    (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) (hyr : q.getD i 0 ≠ S0.root)
    (hK : KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
      (S.psKids (q.getD i 0) ps).length S1 tc)
    (hR1 : DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
      S.kDeg (S.psKids (q.getD i 0) ps)) S1) :
    DwFamCtx w S1 (q.getD i 0) (S1.childArena (q.getD i 0)).length
      (lsSumInc S1.hg.toHGraph (S1.childArena (q.getD i 0))) := by
  have hT := LoopInv.turnSizes hP hI hi hint
  have hZ := LoopMid.case2Sizes hP hI hM hi hint hyr hK
  have hB := hC.budget hi
  have hc1 := dwE_le_dwStepCost k (saF S0 (q.getD i 0))
  wr_set y := q.getD i 0 with hy_def
  have hk1 := hT.kSize; have hk2 := hT.kDeg
  have n1 := hZ.n_le; have n2 := hZ.e_le; have n3 := hZ.size_le
  have r0 := hR1.nodeNext; have r0' := hR1.teNext; have r0'' := hR1.adhNext
  have r1 := hR1.vNext; have r2 := hR1.edgeNext; have r3 := hR1.incNext
  have r4 := hR1.numEdges; have r5 := hR1.totalInc
  have c0 := hC.nCap; have c0' := hC.teCap; have c0'' := hC.aCap
  have c1 := hC.vCap; have c2 := hC.eCap; have c3 := hC.iCap; have c4 := hC.wV
  have c5 := hC.wNum; have c6 := hC.wTot; have c7 := hC.wI; have c8 := hC.wM
  have c9 := hC.wN; have c10 := hC.wTE; have c11 := hC.wA
  have hcapN : S1.capN = S0.capN := hM.capN
  have hvd : ∀ lv < S1.hg.capV, S1.hg.vDeg.getD lv 0 ≤ S1.hg.capI := fun lv hlv =>
    vDeg_le_capI' hM.va.1.hg_valid hlv
  have hnN := hM.va.1.nodeNext_le
  have htN := hM.va.1.teNext_le
  refine ⟨by rw [hcapN]; wr_omega, by rw [hR1.capTE]; wr_omega, by rw [hR1.capA]; wr_omega,
    by rw [hR1.capV]; wr_omega, by rw [hR1.capE]; wr_omega, by rw [hR1.capI]; wr_omega, by wr_omega,
    by rw [hcapN] at hnN; wr_omega, by rw [hR1.capTE] at htN; wr_omega, ?_, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, fun lv hlv => ?_, by wr_omega, by wr_omega⟩
  · have := hM.va.1.adhNext_le; rw [hR1.capA] at this; wr_omega
  · have := hvd lv hlv; rw [hR1.capI] at this; wr_omega

/-- **The sizes at the start of the turn** (Lemma 9.9). -/
theorem DwInv.turnSizes (hP : DwPre G k S0 q) (hI : DwInv G k S0 q (i + 1) S ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) :
    TurnSizes G k S0 S (q.getD i 0) ps :=
  LoopInv.turnSizes hP.toLoop hI hi hint

/-- **The hypotheses of `dwKids`** (Lemma 9.9). -/
theorem DwInv.kidsCtx (hP : DwPre G k S0 q) (hC : DwCtx w k S0 q M)
    (hI : DwInv G k S0 q (i + 1) S ps) (hR : DwRes L w S0 (dwSum S0 k (q.drop (i + 1))) S)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) {tcLen : ℕ}
    (htc : 2 * M ≤ tcLen) :
    KidsCtx w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen :=
  LoopInv.kidsCtx hP.toLoop hC hI hR hi hint htc

/-- **The sizes after Case 2** (Lemma 9.9). -/
theorem DwMid.case2Sizes {S1 : SBDState} {tcLen : ℕ} {tc : List ℕ}
    (hP : DwPre G k S0 q) (hI : DwInv G k S0 q (i + 1) S ps) (hM : DwMid G k S0 q i S1 ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    (hyr : q.getD i 0 ≠ S0.root)
    (hK : KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
      (S.psKids (q.getD i 0) ps).length S1 tc) :
    Case2Sizes k S0 S1 (q.getD i 0) :=
  LoopMid.case2Sizes hP.toLoop hI hM hi hint hyr hK

/-- **The hypotheses of the split of Lemma 8.3** (Lemma 9.9). -/
theorem DwMid.famCtx {S1 : SBDState} {tcLen : ℕ} {tc : List ℕ}
    (hP : DwPre G k S0 q) (hC : DwCtx w k S0 q M) (hI : DwInv G k S0 q (i + 1) S ps)
    (hM : DwMid G k S0 q i S1 ps) (hi : i < q.length)
    (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) (hyr : q.getD i 0 ≠ S0.root)
    (hK : KidsInv G L w S (q.getD i 0) (S.psKids (q.getD i 0) ps) tcLen
      (S.psKids (q.getD i 0) ps).length S1 tc)
    (hR1 : DwRes L w S0 (dwSum S0 k (q.drop (i + 1)) + S.kSize (S.psKids (q.getD i 0) ps) +
      S.kDeg (S.psKids (q.getD i 0) ps)) S1) :
    DwFamCtx w S1 (q.getD i 0) (S1.childArena (q.getD i 0)).length
      (lsSumInc S1.hg.toHGraph (S1.childArena (q.getD i 0))) :=
  LoopMid.famCtx hP.toLoop hC hI hM hi hint hyr hK hR1

end SBDState

end MinorDecomp

module

public import MinorDecomp.Lean.DownWLChain
import MinorDecomp.Wram.FastArithHook

/-!
# The invariant of the contractions into one node (Lemma 9.9, Case 2)

In Case 2 of Lemma 9.9, the node `y` absorbs its children `c` in `P_s`, one after the other, by
the directed form of Lemma 8.1. The program has the half-edges `hs` of `y` towards these
children in a buffer, written before the first contraction. This file proves that the buffer
stays right: a contraction into `y` keeps the other half-edges of `y`, their other ends, and the
data of these other ends (`IsContractedState.kid_keep`). The invariant `KidsInv` of the loop
holds at the start (`KidsInv.init`), gives the inputs of Lemma 8.1 (`KidsInv.pre`), and goes on
to the next half-edge (`KidsInv.step`).
-/

public section

namespace MinorDecomp

namespace SBDState

/-- The other end of the half-edge `h`. -/
@[expose] def kidOf (S : SBDState) (h : ℕ) : ℕ := S.hNode.getD (S.hOpp.getD h 0) 0

/-- The total size of the torsos at the other ends of `hs`. -/
@[expose] def kSize (S : SBDState) (hs : List ℕ) : ℕ :=
  (hs.map fun h => S.nSize.getD (S.kidOf h) 0).sum

/-- The total degree of the other ends of `hs`. -/
@[expose] def kDeg (S : SBDState) (hs : List ℕ) : ℕ :=
  (hs.map fun h => S.nDeg.getD (S.kidOf h) 0).sum

private lemma sum_take_succ (f : ℕ → ℕ) (hs : List ℕ) {i : ℕ} (hi : i < hs.length) :
    ((hs.take (i + 1)).map f).sum = ((hs.take i).map f).sum + f (hs.getD i 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton, List.getD_eq_getElem _ _ hi]

private lemma sum_take_le (f : ℕ → ℕ) (hs : List ℕ) (j : ℕ) :
    ((hs.take j).map f).sum ≤ (hs.map f).sum := by
  conv_rhs => rw [← List.take_append_drop j hs]
  rw [List.map_append, List.sum_append]
  wr_omega

lemma kSize_take_succ (S : SBDState) (hs : List ℕ) {i : ℕ} (hi : i < hs.length) :
    S.kSize (hs.take (i + 1)) = S.kSize (hs.take i) + S.nSize.getD (S.kidOf (hs.getD i 0)) 0 :=
  sum_take_succ _ hs hi

lemma kDeg_take_succ (S : SBDState) (hs : List ℕ) {i : ℕ} (hi : i < hs.length) :
    S.kDeg (hs.take (i + 1)) = S.kDeg (hs.take i) + S.nDeg.getD (S.kidOf (hs.getD i 0)) 0 :=
  sum_take_succ _ hs hi

lemma kSize_take_le (S : SBDState) (hs : List ℕ) (j : ℕ) : S.kSize (hs.take j) ≤ S.kSize hs :=
  sum_take_le _ hs j

lemma kDeg_take_le (S : SBDState) (hs : List ℕ) (j : ℕ) : S.kDeg (hs.take j) ≤ S.kDeg hs :=
  sum_take_le _ hs j

lemma kSize_take_zero (S : SBDState) (hs : List ℕ) : S.kSize (hs.take 0) = 0 := by
  simp [kSize]

lemma kDeg_take_zero (S : SBDState) (hs : List ℕ) : S.kDeg (hs.take 0) = 0 := by
  simp [kDeg]

/-- **A contraction into `v` keeps the other half-edges of `v`.** Let `S'` come from `S` by
contracting the node `u` into `v`, and let `h` be a half-edge of `v` whose other end is not `u`.
Then `h` is still a half-edge of `v`, with the same opposite half-edge and the same other end.
This other end is not `v`, because the tree has no loops. -/
theorem _root_.MinorDecomp.IsContractedState.kid_keep {G : HGraph ℕ ℕ} {S S' : SBDState} {te u v : ℕ}
    (hC : IsContractedState S S' te u v) (hV : S.Valid G) (hvc : v < S.capN)
    (hva : S.nActive.getD v 0 = 1) {h : ℕ} (hh : h ∈ S.nodeHalfEdges v) (hcu : S.kidOf h ≠ u) :
    h ∈ S'.nodeHalfEdges v ∧ S'.hOpp.getD h 0 = S.hOpp.getD h 0 ∧ S'.kidOf h = S.kidOf h ∧
      S.kidOf h ≠ v := by
  obtain ⟨⟨hact, hpar⟩, hhv⟩ := ((hV.node_dll v hvc hva).2.2.1 h).mp hh
  obtain ⟨t, ht⟩ : ∃ t, S.hEdge.getD h 0 = t := ⟨_, rfl⟩
  rw [ht] at hact hpar
  have htv := hV.te_valid t hact
  have hlt : h < 2 * S.teNext := by have := hact.2.1; wr_omega
  -- The opposite half-edge `ho` of `h`.
  obtain ⟨ho, hho, hho_mem, hh_mem, hne_n, hpair⟩ : ∃ ho, S.hOpp.getD h 0 = ho ∧
      ho ∈ [2 * t, 2 * t + 1] ∧ h ∈ [2 * t, 2 * t + 1] ∧
      S.hNode.getD h 0 ≠ S.hNode.getD ho 0 ∧
      ((S.hNode.getD (2 * t) 0 = S.hNode.getD h 0 ∧
          S.hNode.getD (2 * t + 1) 0 = S.hNode.getD ho 0) ∨
        (S.hNode.getD (2 * t) 0 = S.hNode.getD ho 0 ∧
          S.hNode.getD (2 * t + 1) 0 = S.hNode.getD h 0)) := by
    rcases hpar with rfl | rfl
    · exact ⟨2 * t + 1, htv.2.2.2.2.2.1, by simp, by simp, htv.2.2.2.2.1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2 * t, htv.2.2.2.2.2.2.1, by simp, by simp, fun e => htv.2.2.2.2.1 e.symm,
        Or.inr ⟨rfl, rfl⟩⟩
  have hkid : S.kidOf h = S.hNode.getD ho 0 := by unfold kidOf; rw [hho]
  rw [hkid] at hcu ⊢
  -- The edge of `h` is not the contracted edge.
  have hne : t ≠ te := by
    intro e
    subst e
    rcases hC.uv_end with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> wr_omega
  have hact' : S'.isActiveTE t :=
    ⟨hact.1, hC.teNext_eq ▸ hact.2.1, (hC.teActive_other t hne).trans hact.2.2⟩
  have hE' : S'.hEdge.getD h 0 = t := (hC.hEdge_eq h hlt).trans ht
  have hO' : S'.hOpp.getD h 0 = ho := (hC.hOpp_eq h hlt).trans hho
  have hN' : S'.hNode.getD h 0 = v := by
    rw [hC.hNode_eq t hact' h hh_mem, hhv]; split_ifs with e
    · rfl
    · rfl
  have hNo' : S'.hNode.getD ho 0 = S.hNode.getD ho 0 := by
    rw [hC.hNode_eq t hact' ho hho_mem, ite_eq_right_iff.mpr fun e => absurd e hcu]
  refine ⟨(hC.dll_v.2 h).mpr ⟨⟨by rw [hE']; exact hact', ?_⟩, hN'⟩, by rw [hO', hho], ?_, ?_⟩
  · rw [hE']; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh_mem
    exact hh_mem
  · unfold kidOf; rw [hO', hNo']
  · intro e; exact hne_n (hhv.trans e.symm)

lemma vDeg_le_capI' {H : HGState} (hV : H.Valid) {v : ℕ} (hv : v < H.capV) :
    H.vDeg.getD v 0 ≤ H.capI := by
  obtain ⟨hdll, hlen, -⟩ := hV.vDLL v hv
  rw [← hlen]
  have h := hdll.toValidSLL
  refine le_trans ?_ hV.incNext_le
  classical
  rw [← List.toFinset_card_of_nodup h.nodup]
  calc (H.vSlots v).toFinset.card ≤ (Finset.range H.incNext).card :=
        Finset.card_le_card fun s hs => Finset.mem_range.mpr (h.bounds s (List.mem_toFinset.mp hs)).2
    _ = H.incNext := Finset.card_range _

/-- The facts on the whole list `hs` that the contractions into `y` need: the other ends are
distinct and internal, and the store has room for all the contractions. -/
structure KidsCtx (w : ℕ) (S0 : SBDState) (y : ℕ) (hs : List ℕ) (tcLen : ℕ) : Prop where
  nodup : (hs.map S0.kidOf).Nodup
  mem : ∀ h ∈ hs, h ∈ S0.nodeHalfEdges y
  leaf : ∀ h ∈ hs, S0.nIsLeaf.getD (S0.kidOf h) 0 = 0
  vCap : S0.vNext + S0.kSize hs ≤ S0.hg.capV
  eCap : S0.hg.edgeNext + S0.kDeg hs ≤ S0.hg.capE
  iCap : S0.hg.incNext + S0.kSize hs ≤ S0.hg.capI
  tc : S0.kSize hs ≤ tcLen
  vW : S0.vNext + S0.kSize hs + 1 < 2 ^ w
  numW : S0.hg.numEdges + 2 < 2 ^ w
  totW : S0.hg.totalInc + S0.kSize hs < 2 ^ w
  degW : S0.hg.capI + S0.kDeg hs < 2 ^ w
  szW : S0.nSize.getD y 0 + S0.kSize hs + 1 < 2 ^ w

/-- The invariant before the contraction of the other end of `hs[i]` into `y`: the store `S`
comes from `S0` by the first `i` contractions, and the later half-edges of `hs` are as in
`S0`. -/
structure KidsInv (G : HGraph ℕ ℕ) (L : SBDLayout) (w : ℕ) (S0 : SBDState) (y : ℕ)
    (hs : List ℕ) (tcLen i : ℕ) (S : SBDState) (tc : List ℕ) : Prop where
  ctx : KidsCtx w S0 y hs tcLen
  i_le : i ≤ hs.length
  chain : ContractChain G S0 y (hs.take i) S
  va : S.ValidAdh G
  addrs : L.AddrsOk S w
  capN : S.capN = S0.capN
  capV : S.hg.capV = S0.hg.capV
  capE : S.hg.capE = S0.hg.capE
  capI : S.hg.capI = S0.hg.capI
  vNext : S.vNext ≤ S0.vNext + S0.kSize (hs.take i)
  edgeNext : S.hg.edgeNext ≤ S0.hg.edgeNext + S0.kDeg (hs.take i)
  incNext : S.hg.incNext ≤ S0.hg.incNext + S0.kSize (hs.take i)
  numEdges : S.hg.numEdges ≤ S0.hg.numEdges
  totalInc : S.hg.totalInc ≤ S0.hg.totalInc
  ySize : S.nSize.getD y 0 ≤ S0.nSize.getD y 0 + S0.kSize (hs.take i)
  yc : y < S.capN
  ya : S.nActive.getD y 0 = 1
  yl : S.nIsLeaf.getD y 0 = 0
  later : ∀ h ∈ hs.drop i, h ∈ S.nodeHalfEdges y ∧ S.kidOf h = S0.kidOf h ∧
    S.nIsLeaf.getD (S0.kidOf h) 0 = 0 ∧
    S.nSize.getD (S0.kidOf h) 0 = S0.nSize.getD (S0.kidOf h) 0 ∧
    S.nDeg.getD (S0.kidOf h) 0 = S0.nDeg.getD (S0.kidOf h) 0
  tc_len : tc.length = tcLen

variable {G : HGraph ℕ ℕ} {L : SBDLayout} {w : ℕ} {S0 : SBDState} {y : ℕ} {hs : List ℕ}
  {tcLen : ℕ}

/-- The invariant holds before the first contraction. -/
theorem KidsInv.init (hctx : KidsCtx w S0 y hs tcLen) (hVA : S0.ValidAdh G)
    (hAd : L.AddrsOk S0 w) (hyc : y < S0.capN) (hya : S0.nActive.getD y 0 = 1)
    (hyl : S0.nIsLeaf.getD y 0 = 0) {tc : List ℕ} (htc : tc.length = tcLen) :
    KidsInv G L w S0 y hs tcLen 0 S0 tc := by
  refine ⟨hctx, Nat.zero_le _, by simpa using ContractChain.nil S0 y, hVA, hAd, rfl, rfl, rfl,
    rfl, ?_, ?_, ?_, le_rfl, le_rfl, ?_, hyc, hya, hyl, ?_, htc⟩
  · rw [kSize_take_zero]; wr_omega
  · rw [kDeg_take_zero]; wr_omega
  · rw [kSize_take_zero]; wr_omega
  · rw [kSize_take_zero]; wr_omega
  · intro h hh
    rw [List.drop_zero] at hh
    exact ⟨hctx.mem h hh, rfl, hctx.leaf h hh, rfl, rfl⟩

private lemma drop_getD_cons {hs : List ℕ} {i : ℕ} (hi : i < hs.length) :
    hs.drop i = hs.getD i 0 :: hs.drop (i + 1) := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.drop_eq_getElem_cons hi

private lemma take_succ_getD {hs : List ℕ} {i : ℕ} (hi : i < hs.length) :
    hs.take (i + 1) = hs.take i ++ [hs.getD i 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]; rfl

/-- **The inputs of Lemma 8.1.** Before the contraction of the other end `c` of `hv = hs[i]`
into `y`, with `hu` the opposite half-edge of `hv` and `te` their edge, the store meets the
precondition of `sbdContractInto` for `(te, c, y, hu, hv)`. -/
theorem KidsInv.pre {i : ℕ} {S : SBDState} {tc : List ℕ}
    (hI : KidsInv G L w S0 y hs tcLen i S tc) (hi : i < hs.length) {hv hu te c : ℕ}
    (ehv : hs.getD i 0 = hv) (ehu : S.hOpp.getD hv 0 = hu) (ete : S.hEdge.getD hv 0 = te)
    (ec : S.hNode.getD hu 0 = c) :
    S.isActiveTE te ∧ ((hu = 2 * te ∧ hv = 2 * te + 1) ∨ (hu = 2 * te + 1 ∧ hv = 2 * te)) ∧
      S.hNode.getD hv 0 = y ∧ c ≠ y ∧ c = S0.kidOf hv ∧
      S.nIsLeaf.getD c 0 = 0 ∧ S.nIsLeaf.getD y 0 = 0 ∧
      S.vNext + S.nSize.getD c 0 ≤ S.hg.capV ∧
      S.hg.edgeNext + S.nDeg.getD c 0 ≤ S.hg.capE ∧
      S.hg.incNext + S.nSize.getD c 0 ≤ S.hg.capI ∧
      S.nSize.getD c 0 ≤ tc.length ∧
      S.vNext + S.nSize.getD c 0 + 1 < 2 ^ w ∧
      S.hg.numEdges + 2 < 2 ^ w ∧
      S.hg.totalInc + S.nSize.getD c 0 < 2 ^ w ∧
      (∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + S.nDeg.getD c 0 < 2 ^ w) ∧
      S.nSize.getD c 0 + S.nSize.getD y 0 < 2 ^ w ∧
      S.nSize.getD c 0 + 1 < 2 ^ w := by
  subst ehv
  have hV := hI.va.1
  have hX := hI.ctx
  have hmem : hs.getD i 0 ∈ hs.drop i := by rw [drop_getD_cons hi]; exact List.mem_cons_self ..
  obtain ⟨hhy, hkid, hleaf, hsize, hdeg⟩ := hI.later _ hmem
  have hc : c = S0.kidOf (hs.getD i 0) := by rw [← ec, ← ehu]; exact hkid
  subst hc
  obtain ⟨⟨hact, hpar⟩, hhv⟩ := ((hV.node_dll y hI.yc hI.ya).2.2.1 _).mp hhy
  rw [ete] at hact hpar
  have htv := hV.te_valid te hact
  have hc1 : hu = 2 * te ∧ hs.getD i 0 = 2 * te + 1 ∨ hu = 2 * te + 1 ∧ hs.getD i 0 = 2 * te := by
    rcases hpar with e | e
    · right
      refine ⟨?_, e⟩
      rw [← ehu, e]; exact htv.2.2.2.2.2.1
    · left
      refine ⟨?_, e⟩
      rw [← ehu, e]; exact htv.2.2.2.2.2.2.1
  have hcy : S0.kidOf (hs.getD i 0) ≠ y := by
    intro e
    rcases hc1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have h1 : S.hNode.getD (2 * te) 0 = S0.kidOf (hs.getD i 0) := by rw [← e1]; exact ec
      have h2 : S.hNode.getD (2 * te + 1) 0 = y := by rw [← e2]; exact hhv
      exact htv.2.2.2.2.1 (h1.trans (e.trans h2.symm))
    · have h1 : S.hNode.getD (2 * te + 1) 0 = S0.kidOf (hs.getD i 0) := by rw [← e1]; exact ec
      have h2 : S.hNode.getD (2 * te) 0 = y := by rw [← e2]; exact hhv
      exact htv.2.2.2.2.1 (h2.trans (e.symm.trans h1.symm))
  have hS1 := S0.kSize_take_succ hs hi
  have hS2 := S0.kSize_take_le hs (i + 1)
  have hD1 := S0.kDeg_take_succ hs hi
  have hD2 := S0.kDeg_take_le hs (i + 1)
  have hI1 := hI.vNext; have hI2 := hI.edgeNext; have hI3 := hI.incNext
  have hI4 := hI.numEdges; have hI5 := hI.totalInc; have hI6 := hI.ySize
  have hvd : ∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 ≤ S.hg.capI := fun lv hlv =>
    vDeg_le_capI' hV.hg_valid hlv
  have hcV := hI.capV; have hcE := hI.capE; have hcI := hI.capI; have htc := hI.tc_len
  have x1 := hX.vCap; have x2 := hX.eCap; have x3 := hX.iCap; have x4 := hX.tc
  have x5 := hX.vW; have x6 := hX.numW; have x7 := hX.totW; have x8 := hX.degW
  have x9 := hX.szW
  refine ⟨hact, hc1, hhv, hcy, rfl, hleaf, hI.yl, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, fun lv hlv => by have := hvd lv hlv; wr_omega, by wr_omega,
    by wr_omega⟩

/-- **One contraction.** After the contraction of the other end of `hs[i]` into `y`, the
invariant holds before `hs[i + 1]`. -/
theorem KidsInv.step {i : ℕ} {S S' : SBDState} {tc tc' : List ℕ}
    (hI : KidsInv G L w S0 y hs tcLen i S tc) (hi : i < hs.length)
    (hC : IsContractedState S S' (S.hEdge.getD (hs.getD i 0) 0)
      (S.hNode.getD (S.hOpp.getD (hs.getD i 0) 0) 0) y)
    (hVA' : S'.ValidAdh G) (hcV : S'.hg.capV = S.hg.capV) (hcE : S'.hg.capE = S.hg.capE)
    (hcI : S'.hg.capI = S.hg.capI)
    (hvN : S'.vNext ≤ S.vNext + S.nSize.getD (S.hNode.getD (S.hOpp.getD (hs.getD i 0) 0) 0) 0)
    (heN : S'.hg.edgeNext ≤
      S.hg.edgeNext + S.nDeg.getD (S.hNode.getD (S.hOpp.getD (hs.getD i 0) 0) 0) 0)
    (hiN : S'.hg.incNext ≤
      S.hg.incNext + S.nSize.getD (S.hNode.getD (S.hOpp.getD (hs.getD i 0) 0) 0) 0)
    (hnE : S'.hg.numEdges ≤ S.hg.numEdges) (htI : S'.hg.totalInc ≤ S.hg.totalInc)
    (hAd' : L.AddrsOk S' w) (htc' : tc'.length = tc.length) :
    KidsInv G L w S0 y hs tcLen (i + 1) S' tc' := by
  have hV := hI.va.1
  obtain ⟨-, -, -, hcy, hcK, -⟩ := hI.pre hi rfl rfl rfl rfl
  wr_set u := S.hNode.getD (S.hOpp.getD (hs.getD i 0) 0) 0 with hu_def
  have hmem : hs.getD i 0 ∈ hs.drop i := by rw [drop_getD_cons hi]; exact List.mem_cons_self ..
  obtain ⟨-, -, -, hsize, hdeg⟩ := hI.later _ hmem
  rw [← hcK] at hsize hdeg
  have hS1 := S0.kSize_take_succ hs hi
  have hD1 := S0.kDeg_take_succ hs hi
  rw [← hcK] at hS1 hD1
  have hI1 := hI.vNext; have hI2 := hI.edgeNext; have hI3 := hI.incNext
  have hI4 := hI.numEdges; have hI5 := hI.totalInc; have hI6 := hI.ySize
  have hyS := hC.nSize_v
  have hyu : y ≠ u := fun e => hcy e.symm
  refine ⟨hI.ctx, by wr_omega, ?_, hVA', hAd', ?_, ?_, ?_, ?_, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, ?_, ?_, ?_, ?_, by rw [htc']; exact hI.tc_len⟩
  · rw [take_succ_getD hi]; exact hI.chain.snoc hC hVA'
  · rw [hC.capN_eq]; exact hI.capN
  · rw [hcV]; exact hI.capV
  · rw [hcE]; exact hI.capE
  · rw [hcI]; exact hI.capI
  · rw [hC.capN_eq]; exact hI.yc
  · rw [hC.nActive_other y hyu]; exact hI.ya
  · rw [hC.nIsLeaf_eq y hyu]; exact hI.yl
  · intro h hh
    have hh' : h ∈ hs.drop i := by
      rw [drop_getD_cons hi]; exact List.mem_cons_of_mem _ hh
    obtain ⟨hhy, hkid, hleaf, hsz, hdg⟩ := hI.later h hh'
    -- The other end of `h` is not the contracted node.
    have hnd := hI.ctx.nodup
    have hnd' : ((hs.drop i).map S0.kidOf).Nodup := (List.drop_sublist i hs).map _ |>.nodup hnd
    rw [drop_getD_cons hi, List.map_cons, List.nodup_cons] at hnd'
    have hne0 : S0.kidOf h ≠ S0.kidOf (hs.getD i 0) := by
      intro e; exact hnd'.1 (e ▸ List.mem_map_of_mem hh)
    have hcu : S.kidOf h ≠ u := by rw [hkid, hcK]; exact hne0
    obtain ⟨hhy', -, hkid', hcv⟩ := hC.kid_keep hV hI.yc hI.ya hhy hcu
    rw [hkid] at hcu hcv
    refine ⟨hhy', hkid'.trans hkid, ?_, ?_, ?_⟩
    · rw [hC.nIsLeaf_eq _ hcu]; exact hleaf
    · rw [hC.nSize_other _ hcu hcv]; exact hsz
    · rw [hC.nDeg_other _ hcu hcv]; exact hdg

end SBDState

end MinorDecomp

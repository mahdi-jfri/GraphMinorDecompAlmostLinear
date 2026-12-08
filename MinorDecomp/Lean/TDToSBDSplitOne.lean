module

public import MinorDecomp.Lean.TDToSBDBuckets
public import MinorDecomp.Lean.SBDSplit
import MinorDecomp.Wram.FastArithHook

/-!
# One split of the builder of Main Lemma 4.2

At a branching node `b` other than the center, the builder copies the arena edges of the bucket
of `b` into a buffer `C`, splits the center along `C` (Korhonen, Lemma 8.2, `sbdSplit`), and
records the new arena edge at the center as the arena edge of `b`. The new edge has half-edge
`2 * teNext` at the center, so the program reads `teNext` before the split and `hTorsoE` after
it.

`tdsSplitOne` does these steps. Its specification is that of `sbdSplit` with `C` the copied
edges, plus the new entry of the arena array.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def tdsSplitOne (copyP splitP : ℕ)
    (descP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P, b) {
  len := copyP(hdP, nxP, arP, cP, b)
  hdrP := mem[descP]
  te := mem[hdrP + 1]
  x := splitP(descP, 0, cP, len, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
  hTP := mem[descP + 17]
  v := mem[hTP + te + te]
  return v
}

/-- `tdsSplitOne` makes no random choice. -/
theorem tdsSplitOne_noRand (copyP splitP : ℕ) :
    (tdsSplitOne copyP splitP).NoRand := by
  wram_no_rand

/-- Input of `tdsSplitOne`. -/
structure OneIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  hd : List ℕ
  nx : List ℕ
  ar : List ℕ
  cbuf : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ
  slots : List ℕ
  b : ℕ
  cap : ℕ

/-- The edges that `tdsSplitOne` splits off: the arena edges of the slots. -/
@[expose] def OneIn.C (x : OneIn) : List ℕ := copyVals x.ar x.slots

/-- The sum of the sizes of the edges of `C` in the arena of `S`. -/
@[expose] def sumInc (S : SBDState) (C : List ℕ) : ℕ := (C.map fun e => (S.hg.toHGraph.inc e).card).sum

/-- What `sbdSplit` needs to know about the store for the split of the center `0` along `C`,
when the five scratch buffers have lengths `nv`, `nb`, `ng`, `nt` and `nm`. -/
@[expose] def SplitReady (w : ℕ) (G : HGraph ℕ ℕ) (L : SBDLayout) (S : SBDState) (C : List ℕ)
    (nv nb ng nt nm : ℕ) : Prop :=
  S.ValidAdh G ∧ 0 < S.capN ∧ S.nActive.getD 0 0 = 1 ∧ S.nIsLeaf.getD 0 0 = 0 ∧
  C.Nodup ∧ (∀ e ∈ C, e ∈ S.torsoEdgeSet 0) ∧ 2 ≤ C.length ∧ C.length + 2 ≤ S.nDeg.getD 0 0 ∧
  S.nodeNext + 1 ≤ S.capN ∧ S.teNext + 1 ≤ S.capTE ∧
  S.adhNext + sumInc S C ≤ S.capA ∧ S.vNext + 2 * sumInc S C ≤ S.hg.capV ∧
  S.hg.edgeNext + C.length + 2 ≤ S.hg.capE ∧ S.hg.incNext + 3 * sumInc S C ≤ S.hg.capI ∧
  sumInc S C ≤ nv ∧ sumInc S C ≤ nb ∧ sumInc S C ≤ ng ∧ 2 * sumInc S C ≤ nt ∧ C.length ≤ nm ∧
  S.nodeNext + 1 < 2 ^ w ∧ 2 * (S.teNext + 1) < 2 ^ w ∧
  S.adhNext + sumInc S C < 2 ^ w ∧ S.vNext + 2 * sumInc S C + 1 < 2 ^ w ∧
  2 * sumInc S C + 1 < 2 ^ w ∧ S.hg.numEdges + 4 < 2 ^ w ∧
  S.hg.totalInc + 3 * sumInc S C < 2 ^ w ∧
  (∀ lv < S.hg.capV, S.hg.vDeg.getD lv 0 + C.length + 3 < 2 ^ w) ∧
  S.nSize.getD 0 0 + sumInc S C + 2 < 2 ^ w ∧ C.length + 2 * sumInc S C + 2 < 2 ^ w ∧
  L.AddrsOk S w

/-- What `sbdSplit` guarantees about the new store `S'` after the split of the center `0` along
`C`. -/
@[expose] def SplitDone (G : HGraph ℕ ℕ) (S S' : SBDState) (C mapOut' : List ℕ) : Prop :=
  IsSplitState S S' 0 C mapOut' ∧ S'.ValidAdh G ∧
  S'.hg.capV = S.hg.capV ∧ S'.hg.capE = S.hg.capE ∧ S'.hg.capI = S.hg.capI ∧
  S'.adhNext ≤ S.adhNext + sumInc S C ∧ S'.vNext ≤ S.vNext + 2 * sumInc S C ∧
  S'.hg.edgeNext = S.hg.edgeNext + C.length + 2 ∧
  S'.hg.incNext ≤ S.hg.incNext + 3 * sumInc S C ∧
  S'.hg.numEdges = S.hg.numEdges + 2 ∧
  S'.hg.totalInc = S.hg.totalInc + 2 * S.hg.toHGraph.lam C.toFinset

/-- **One split.** `tdsSplitOne` copies the arena edges `C` of the slots of bucket `b`, splits the
center `0` along `C` as `sbdSplit` does, and returns the new arena edge at the center. -/
@[expose] def tdsSplitOneSpec (w : ℕ) : Spec OneIn where
  pre := fun x args => ⨆ (hdP : ℕ) (nxP : ℕ) (arP : ℕ) (cP : ℕ) (vOutP : ℕ) (bdOutP : ℕ)
      (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
    ⌜args = [x.L.descP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
        x.b] ∧
      ValidSLL (x.hd.getD x.b 0) x.nx x.cap x.slots ∧ x.b < x.hd.length ∧
      x.cap ≤ x.nx.length ∧ (∀ s ∈ x.slots, s ≤ x.ar.length) ∧
      x.slots.length ≤ x.cbuf.length ∧ x.cbuf.length < 2 ^ w ∧ arP + x.ar.length < 2 ^ w ∧
      SplitReady w x.G x.L x.S x.C x.vOut.length x.bdOut.length x.gBdOut.length
        x.touched.length x.mapOut.length ∧
      cP + x.cbuf.length < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ gBdOutP + x.gBdOut.length < 2 ^ w ∧
      tcP + x.touched.length < 2 ^ w ∧ moP + x.mapOut.length < 2 ^ w ∧
      ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list hdP x.hd * Assn.list nxP x.nx * Assn.list arP x.ar *
    Assn.list cP x.cbuf * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
    Assn.list gBdOutP x.gBdOut * Assn.list tcP x.touched * Assn.list moP x.mapOut *
    (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)
  post := fun x args r => ⨆ (hdP : ℕ) (nxP : ℕ) (arP : ℕ) (cP : ℕ) (vOutP : ℕ) (bdOutP : ℕ)
      (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (S' : SBDState) (vOut' : List ℕ) (bdOut' : List ℕ) (gBdOut' : List ℕ)
      (touched' : List ℕ) (mapOut' : List ℕ)
      (a0' : ℕ) (a1' : ℕ) (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ),
    ⌜args = [x.L.descP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
        x.b] ∧ r = S'.hTorsoE.getD (2 * x.S.teNext) 0 ∧
      SplitDone x.G x.S S' x.C mapOut' ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      gBdOut'.length = x.gBdOut.length ∧ touched'.length = x.touched.length ∧
      mapOut'.length = x.mapOut.length ∧ x.L.AddrsOk S' w⌝ *
    sbdAssn x.L S' * Assn.list hdP x.hd * Assn.list nxP x.nx *
    Assn.list arP x.ar *
    Assn.list cP (x.C ++ x.cbuf.drop x.slots.length) * Assn.list vOutP vOut' *
    Assn.list bdOutP bdOut' * Assn.list gBdOutP gBdOut' * Assn.list tcP touched' *
    Assn.list moP mapOut' *
    (ohP ↦ a0') * (ohP + 1 ↦ a1') * (o2P ↦ b0') * (o2P + 1 ↦ b1') * (om2P ↦ c0') * (om2P + 1 ↦ c1')

lemma length_copyVals (ar slots : List ℕ) : (copyVals ar slots).length = slots.length := by
  simp [copyVals]

theorem tdsSplitOne_meets {w : ℕ} {p : Program} {f copyP splitP : ℕ}
    (hp : p.procs[f]? = some (tdsSplitOne copyP splitP))
    (hcopy : Meets w p copyP ((tdsCopySpec w).withCost fun x _ => 40 * x.slots.length + 30))
    (hsplit : Meets w p splitP ((sbdSplitSpec w).withCost fun x _ =>
      1700 * edgeSetWork x.2.2.1.hg.toHGraph x.2.2.2.2.1 + 2200)) :
    Meets w p f ((tdsSplitOneSpec w).withCost fun x _ =>
      40 * x.slots.length + 1700 * edgeSetWork x.S.hg.toHGraph x.C + 2300) := by
  sep_enter ⟨G, L, S, hd, nx, ar, cbuf, vOut, bdOut, gBdOut, touched, mapOut, slots, b, cap⟩
    with hsll hb hcap har hbuf hbw hwa hR a1 a2 a3 a4 a5 a6 a7 a8 a9
  simp only [OneIn.C] at *
  simp only [SplitReady, sumInc] at hR
  obtain ⟨hVA, hc0, hact, hint, hCnd, hCsub, hC2, hCdeg, hnCap, hteCap, haCap, hvCap, heCap,
    hiCap, hvO, hbdO, hgbdO, htc, hmo, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, hAd⟩ := hR
  have hlC := length_copyVals ar slots
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step from (CopyIn.mk hd nx ar cbuf slots b cap)
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  have hD := hAd.descP
  have hH := hAd.hdrP
  sep_step
  sep_step with hte
  have hte' : te = S.teNext := hte
  clear hte
  subst hte'
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_apply (Assn.list_append cP (copyVals ar slots) (cbuf.drop slots.length))
  sep_step from (G, L, S, 0, copyVals ar slots, vOut, bdOut, gBdOut, touched, mapOut)
  have hsv' := h_1.struct'
  have hcTE := h_1.capTE_eq
  have hlT := hsv'.len_hTorsoE
  have hTE' := h_21.hTorsoEP
  sep_apply (sbdAssn_unfold L S')
  sep_apply (sbd_list_23_eq L)
  have hD' := h_21.descP
  sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdEdgeAssn_unfold L S')
  have hgT : S'.hTorsoE[S.teNext + S.teNext]'(by wr_omega) = S'.hTorsoE.getD (2 * S.teNext) 0 :=
    getElem_eq_of_getD _ (by rw [two_mul])
  sep_step
  sep_apply (sbdEdgeAssn_unfold L S').symm
  sep_apply (sbdAssn_unfold L S').symm
  sep_apply (Assn.list_append cP (copyVals ar slots) (cbuf.drop slots.length)).symm
  have hDone : SplitDone G S S' (copyVals ar slots) mapOut' :=
    ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, by assumption⟩
  sep_run

end MinorDecomp

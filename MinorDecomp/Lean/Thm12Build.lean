module

public import MinorDecomp.Lean.TDToSBDBuild
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.2 with the room it leaves

`thTdsBuildSpec` says what Main Lemma 4.2 leaves in the store: a superbranch decomposition with
the properties of the lemma. Theorem 1.2 then runs Main Lemmas 4.3 to 4.7 on the same store, and
they need room in its arrays. So we also need to know how full the store is after Main Lemma 4.2.

The post of `thTdsBuildSpec` therefore has two more facts: the capacities of the store do not
change, and every counter of the store is at most `4 room + 1`, where `room` is the room of the
builder (`buildRoom`). The counters come from the invariant of the split loop at its end
(`LoopInv` at place `0`). The builder is `thTdsBuild`, which calls `thTdsMain`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- **The store after Main Lemma 4.2:** the capacities are the given ones, and every counter is at
most `U`. -/
structure BuildRes (capN capTE capA capV capE capI U : ℕ) (S : SBDState) : Prop where
  capN : S.capN = capN
  capTE : S.capTE = capTE
  capA : S.capA = capA
  capV : S.hg.capV = capV
  capE : S.hg.capE = capE
  capI : S.hg.capI = capI
  nodeNext : S.nodeNext ≤ U
  teNext : S.teNext ≤ U
  adhNext : S.adhNext ≤ U
  vNext : S.vNext ≤ U
  edgeNext : S.hg.edgeNext ≤ U
  incNext : S.hg.incNext ≤ U
  numEdges : S.hg.numEdges ≤ U
  totalInc : S.hg.totalInc ≤ U

/-- **The second part of the builder of Main Lemma 4.2.** From the attachment nodes, it computes
the tables and the center (`tdsPrep`), builds the star (`tdsStore`) and splits it (`tdsLoop`). -/
wram_def thTdsMain (prepP storeP loopP : ℕ)
    (atP, oneP, acP, cntP, ordP, parP, dP, brP, zP, nbP, hdP, nxP, descP, eP, hasP, wP, arP,
      cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P, n, m, k) {
  nn := n + m
  c := prepP(atP, oneP, acP, cntP, ordP, parP, dP, brP, zP, nbP, hdP, nxP, nn, k)
  len := nn + k
  x := storeP(descP, eP, hasP, wP, arP, n, m, nn, len)
  x := loopP(descP, ordP, brP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P,
    om2P, nn, c, k)
  return 0
}

/-- **The builder of Main Lemma 4.2.** It builds the data structure of Lemma 3.16, finds the
attachment nodes, and calls `thTdsMain` through `mainP`. -/
wram_def thTdsBuild (cliqP attP mainP : ℕ)
    (o, b, bo, bb, h, eP, wP, atP, oneP, acP, cntP, dP, brP, zP, nbP, hdP, nxP, descP, hasP,
      arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P, n, m, k) {
  x := cliqP(o, b, k, bo, bb, n, h)
  nn := n + m
  topP := h + k + k
  x := attP(topP, h, eP, n, nn, wP, atP)
  parP := h + k
  x := mainP(atP, oneP, acP, cntP, h, parP, dP, brP, zP, nbP, hdP, nxP, descP, eP, hasP, wP,
    arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P, n, m, k)
  return 0
}

/-- The specification of `thTdsMain`, with the room the builder leaves in the store. -/
@[expose] def tdsMainSpecU (w : ℕ) : Spec MainIn where
  pre := fun x args => ⨆ (atP : ℕ) (oneP : ℕ) (acP : ℕ) (cntP : ℕ) (ordP : ℕ) (parP : ℕ)
      (dP : ℕ) (brP : ℕ) (zP : ℕ) (nbP : ℕ) (hdP : ℕ) (nxP : ℕ) (eP : ℕ) (hasP : ℕ) (wP : ℕ)
      (arP : ℕ) (cP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ)
      (o2P : ℕ) (om2P : ℕ) (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
    ⌜args = [atP, oneP, acP, cntP, ordP, parP, dP, brP, zP, nbP, hdP, nxP, x.L.descP, eP, hasP,
        wP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P, x.G.n, x.G.m, x.X.D.k] ∧
      x.Ok w ∧
      hdP + x.X.D.k + 1 < 2 ^ w ∧ nxP + x.X.N + x.X.D.k + 1 < 2 ^ w ∧
      eP + 2 * x.G.m < 2 ^ w ∧ hasP + x.G.n < 2 ^ w ∧ wP + 2 < 2 ^ w ∧
      arP + (x.X.N + x.X.D.k) < 2 ^ w ∧ ordP + x.X.D.k < 2 ^ w ∧ brP + x.X.D.k < 2 ^ w ∧
      cP + x.cb.length < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ gBdOutP + x.gBdOut.length < 2 ^ w ∧
      tcP + x.touched.length < 2 ^ w ∧ moP + x.mapOut.length < 2 ^ w ∧
      ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
    Assn.list atP x.attL * Assn.list oneP x.one * Assn.list acP (List.replicate x.X.D.k 0) *
    Assn.list cntP (List.replicate x.X.D.k 0) * Assn.list ordP x.X.ord *
    Assn.list parP x.X.par * Assn.list dP (List.replicate x.X.D.k 0) *
    Assn.list brP (List.replicate x.X.D.k 0) * Assn.list zP (List.replicate x.X.D.k 0) *
    Assn.list nbP (List.replicate x.X.D.k 0) * Assn.list hdP (List.replicate (x.X.D.k + 1) 0) *
    Assn.list nxP (List.replicate (x.X.N + x.X.D.k + 1) 0) *
    sbdAssn x.L (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG) *
    Assn.list eP (edgeWords x.G) * Assn.list hasP x.hs * Assn.list wP x.wb *
    Assn.list arP x.ar * Assn.list cP x.cb * Assn.list vOutP x.vOut *
    Assn.list bdOutP x.bdOut * Assn.list gBdOutP x.gBdOut * Assn.list tcP x.touched *
    Assn.list moP x.mapOut *
    (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)
  post := fun x _args r => ⨆ (S : SBDState),
    ⌜r = 0 ∧ (∃ hVA : S.ValidAdh (HGraph.ofGraphNat x.G),
      (hVA.1.toSBD).IsUnbreakable (2 * x.kp) x.kp ∧ (hVA.1.toSBD).adhSize ≤ 2 * x.kp) ∧
      x.L.AddrsOk S w ∧
      BuildRes x.capN x.capTE x.capA x.capV x.capE x.capI (4 * x.room + 1) S⌝ *
    sbdAssn x.L S * Assn.gc

namespace LeafCtx

variable {G : Graph} {X : LeafCtx} {z c : Fin X.D.k}

/-- **The counters at the end of the split loop**, from the invariant at place `0`. -/
theorem buildRes_of_loopInv (hG : G.IsValid) (hD : X.D.IsTreeDecomposition G)
    (hN : X.N = G.n + G.m)
    (hatt : ∀ e < X.N, (HGraph.ofGraphNat G).inc e ⊆ X.D.bag (X.att e)) {a : ℕ}
    (hadh : ∀ s t : Fin X.D.k, X.D.tree.Adj s t → (X.D.bag s ∩ X.D.bag t).card ≤ a)
    {capN capTE capA capV capE capI capVG : ℕ} {hg : HGState} {aH aL aV aN : List ℕ}
    (hout : StarHGOut G (emptySBDState capN capTE capA capV capE capI capVG).hg hg aH aL aV aN
      (1 + bdSum G (G.n + G.m)))
    {S : SBDState} {ar : List ℕ}
    (hI : LoopInv G X z c
      (starFin (emptySBDState capN capTE capA capV capE capI capVG) G hg aH aL aV aN) 0 S ar) :
    BuildRes capN capTE capA capV capE capI (4 * buildRoom X.N X.D.k a + 1) S := by
  have h0 : ∀ g, X.remW c g 0 = 0 := fun g => by simp [remW]
  have hW := X.remW_wB_le (c := c) hG hD hN hatt hadh
  have h1 := X.remW_one_le (c := c)
  have h2 := X.remW_kids_le (c := c)
  have h2' : X.remW c (fun b => (X.kidsI b).card + 2) X.D.k = X.remW c (fun b => (X.kidsI b).card)
      X.D.k + X.remW c (fun _ => 2) X.D.k := remW_add _ _ _
  have h3 : X.remW c (fun _ => 2) X.D.k = X.remW c (fun _ => 1) X.D.k + X.remW c (fun _ => 1)
      X.D.k := remW_add (fun _ => 1) (fun _ => 1) _
  have hbs := bdSum_le G (G.n + G.m)
  have e1 := hout.capV
  have e2 := hout.capE
  have e3 := hout.capI
  have e4 := hout.edgeNext
  have e5 := hout.incNext
  have e6 := hout.totalInc
  have e7 := hout.numEdges
  simp only [emptySBDState, emptyHGState] at e1 e2 e3 e5
  have i1 := hI.nodeNext
  have i2 := hI.teNext
  have i3 := hI.adhNext
  have i4 := hI.vNext
  have i5 := hI.edgeNext
  have i6 := hI.incNext
  have i7 := hI.numEdges
  have i8 := hI.totalInc
  simp only [h0, starFin] at i1 i2 i3 i4 i5 i6 i7 i8
  have hka : X.D.k * (a + 1) = X.D.k * a + X.D.k := by ring
  have hc1 := hI.capN
  have hc2 := hI.capTE
  have hc3 := hI.capA
  have hc4 := hI.capV
  have hc5 := hI.capE
  have hc6 := hI.capI
  simp only [starFin, starArr, emptySBDState] at hc1 hc2 hc3 hc4 hc5 hc6
  unfold buildRoom
  refine ⟨hc1, hc2, hc3, by rw [hc4, e1], by rw [hc5, e2], by rw [hc6, e3], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;> wr_omega

end LeafCtx

theorem thTdsMain_meets {w : ℕ} {p : Program} {f prepP storeP loopP : ℕ}
    (hp : p.procs[f]? = some (thTdsMain prepP storeP loopP))
    (hprep : Meets w p prepP ((tdsPrepSpec w).withCost fun x _ =>
      190 * x.1.N + 370 * x.1.D.k + 500))
    (hstore : Meets w p storeP ((tdsStoreSpec w).withCost fun x _ =>
      1640 * (x.G.n + x.G.m) + 25 * x.ar.length + 800))
    (hloop : Meets w p loopP ((tdsLoopSpec w).withCost fun x _ =>
      1740 * x.X.remW x.c (fun b => x.X.wB x.G b + (x.X.kidsI b).card) x.X.D.k +
        4200 * x.X.D.k + 30)) :
    Meets w p f ((tdsMainSpecU w).withCost fun x _ =>
      1900 * x.X.N + 4600 * x.X.D.k + 1740 * x.room + 1500) := by
  sep_enter ⟨G, X, kp, L, capN, capTE, capA, capV, capE, capI, capVG, attL, one, hs, wb, ar, cb,
    vOut, bdOut, gBdOut, touched, mapOut⟩ with hOk w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14
    w15 w16 w17
  obtain ⟨hN, hG, hGs, hN3, hD, hunbr, hkp, hadh, hattL, hatt, hcap, hw, hsv, hAd, hone, hhs, hwb,
    har, hcb, hvO, hbO, hgO, htO, hmO⟩ := hOk
  simp only [MainIn.room] at *
  have hw' := hw
  obtain ⟨wN, wTE, wA, wV, wNE, wTI, wI, wEI, wNS⟩ := hw'
  have hcap' := hcap
  obtain ⟨cN, cTE, cA, cV, cE, cI, cVG⟩ := hcap'
  unfold buildRoom at cA cV cE cI wTI wI wNS
  sep_step
  sep_step from (X, attL, one)
  subst h_12
  obtain ⟨hck, z, hzc⟩ := h
  have hs1 : 1 ≤ G.n + G.m := by wr_omega
  have hsN : G.n + G.m + 1 ≤ capN := by wr_omega
  have hsTE : G.n + G.m + 2 ≤ capTE := by wr_omega
  have hsA : 2 * (G.n + G.m) + 1 ≤ capA := by wr_omega
  have hsV : G.n ≤ capV := by wr_omega
  have hsE : G.n + G.m ≤ capE := by wr_omega
  have hsI : 1 + 2 * (G.n + G.m) ≤ capI := by wr_omega
  have hs5 : 2 * (G.n + G.m) + 5 < 2 ^ w := by wr_omega
  sep_step
  sep_step from (StoreIn.mk G L capN capTE capA capV capE capI capVG wb hs ar)
  subst h_8
  have hLC := LeafCtx.loopCaps_star hG hD hN hatt hadh ⟨c, hck⟩ hcap hw h_2
  have hI0 : LeafCtx.LoopInv G X z ⟨c, hck⟩
      (starFin (emptySBDState capN capTE capA capV capE capI capVG) G hg aH aL aV aN) X.D.k
      (starFin (emptySBDState capN capTE capA capV capE capI capVG) G hg aH aL aV aN)
      (List.range ar.length) := by
    rw [har]; exact LeafCtx.loopInv_init h_1 hG (by wr_omega) hN
  have hrc := LeafCtx.remW_cost_le hG hD hN hatt hadh ⟨c, hck⟩ (a := 2 * kp)
  sep_step from (LoopIn.mk G X z ⟨c, hck⟩ L
    (starFin (emptySBDState capN capTE capA capV capE capI capVG) G hg aH aL aV aN)
    (starFin (emptySBDState capN capTE capA capV capE capI capVG) G hg aH aL aV aN)
    (List.range ar.length) cb vOut bdOut gBdOut touched mapOut (buildRoom X.N X.D.k (2 * kp)))
  have hfin := LeafCtx.loopInv_final hG hkp hD hunbr hadh hzc hN hatt h_4
  have hres := LeafCtx.buildRes_of_loopInv hG hD hN hatt hadh h_2 h_4
  sep_run

/-- The specification of `thTdsBuild`, with the room the builder leaves in the store. -/
@[expose] def thTdsBuildSpec (w : ℕ) : Spec BuildIn where
  pre := fun x args => ⨆ (o : ℕ) (b : ℕ) (bo : ℕ) (bb : ℕ) (h : ℕ) (eP : ℕ) (wP : ℕ) (atP : ℕ)
      (oneP : ℕ) (acP : ℕ) (cntP : ℕ) (dP : ℕ) (brP : ℕ) (zP : ℕ) (nbP : ℕ) (hdP : ℕ) (nxP : ℕ)
      (hasP : ℕ) (arP : ℕ) (cP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ)
      (ohP : ℕ) (o2P : ℕ) (om2P : ℕ) (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
    ⌜args = [o, b, bo, bb, h, eP, wP, atP, oneP, acP, cntP, dP, brP, zP, nbP, hdP, nxP,
        x.L.descP, hasP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P, x.G.n, x.G.m,
        x.D.k] ∧
      x.Ok w ∧
      h + x.D.k + x.D.k + x.G.n < 2 ^ w ∧ eP + 2 * x.G.m < 2 ^ w ∧ wP + 2 < 2 ^ w ∧
      atP + x.G.n + x.G.m < 2 ^ w ∧
      hdP + x.D.k + 1 < 2 ^ w ∧ nxP + x.N + x.D.k + 1 < 2 ^ w ∧ hasP + x.G.n < 2 ^ w ∧
      arP + (x.N + x.D.k) < 2 ^ w ∧ brP + x.D.k < 2 ^ w ∧
      cP + x.cb.length < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ gBdOutP + x.gBdOut.length < 2 ^ w ∧
      tcP + x.touched.length < 2 ^ w ∧ moP + x.mapOut.length < 2 ^ w ∧
      ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
    Assn.adj o b x.D.k x.Tadj * Assn.adj bo bb x.D.k (cliqBags x.D) *
    Assn.tank h (x.D.k + x.D.k + x.G.n + x.r) *
    Assn.list eP (edgeWords x.G) * Assn.list wP x.wb * Assn.list atP x.att *
    Assn.list oneP x.one * Assn.list acP (List.replicate x.D.k 0) *
    Assn.list cntP (List.replicate x.D.k 0) * Assn.list dP (List.replicate x.D.k 0) *
    Assn.list brP (List.replicate x.D.k 0) * Assn.list zP (List.replicate x.D.k 0) *
    Assn.list nbP (List.replicate x.D.k 0) * Assn.list hdP (List.replicate (x.D.k + 1) 0) *
    Assn.list nxP (List.replicate (x.N + x.D.k + 1) 0) *
    sbdAssn x.L (emptySBDState x.capN x.capTE x.capA x.capV x.capE x.capI x.capVG) *
    Assn.list hasP x.hs * Assn.list arP x.ar * Assn.list cP x.cb * Assn.list vOutP x.vOut *
    Assn.list bdOutP x.bdOut * Assn.list gBdOutP x.gBdOut * Assn.list tcP x.touched *
    Assn.list moP x.mapOut *
    (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)
  post := fun x _args r => ⨆ (S : SBDState),
    ⌜r = 0 ∧ (∃ hVA : S.ValidAdh (HGraph.ofGraphNat x.G),
      (hVA.1.toSBD).IsUnbreakable (2 * x.kp) x.kp ∧ (hVA.1.toSBD).adhSize ≤ 2 * x.kp) ∧
      x.L.AddrsOk S w ∧
      BuildRes x.capN x.capTE x.capA x.capV x.capE x.capI (4 * x.room + 1) S⌝ *
    sbdAssn x.L S * Assn.gc

/-- The attachment node of hyperedge `e`, read from the list `att`. -/
def thAttFn (D : TreeDecomp) (hk : 0 < D.k) (att : List ℕ) (e : ℕ) : Fin D.k :=
  if h : att.getD e 0 < D.k then ⟨_, h⟩ else ⟨0, hk⟩

private lemma thAttFn_val {D : TreeDecomp} {hk : 0 < D.k} {att : List ℕ} {e : ℕ}
    (h : att.getD e 0 < D.k) : (thAttFn D hk att e).1 = att.getD e 0 := by
  unfold thAttFn; rw [dite_eq_left_of_eq_true (eq_true h)]

/-- The cost of `thTdsBuild`. -/
def thTdsBuildCost (x : BuildIn) : ℕ :=
  2120 * x.N + 4870 * x.D.k + 35 * start (cliqBags x.D) x.D.k + 1740 * x.room + 1700

/-- **Main Lemma 4.2, with the room it leaves**: `thTdsBuild` meets `thTdsBuildSpec` in the time
`thTdsBuildCost`. -/
theorem thTdsBuild_meets {w : ℕ} {p : Program} {f cliqP attP mainP : ℕ}
    (hp : p.procs[f]? = some (thTdsBuild cliqP attP mainP))
    (hcliq : Meets w p cliqP ((cliqInitSpec w).withCost fun x _ =>
      cliqInitCost x.G.n x.D.k (start (cliqBags x.D) x.D.k)))
    (hatt : Meets w p attP ((tdsAttSpec w).withCost fun x _ => 200 * (x.1.n + x.1.m) + 20))
    (hmain : Meets w p mainP ((tdsMainSpecU w).withCost fun x _ =>
      1900 * x.X.N + 4600 * x.X.D.k + 1740 * x.room + 1500)) :
    Meets w p f ((thTdsBuildSpec w).withCost fun x _ => thTdsBuildCost x) := by
  sep_enter ⟨G, D, Tadj, kp, r, L, capN, capTE, capA, capV, capE, capI, capVG, att, one, hs, wb,
    ar, cb, vOut, bdOut, gBdOut, touched, mapOut⟩ with hOk w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11
    w12 w13 w14 w15 w16 w17 w18
  simp only [thTdsBuildCost, BuildIn.room, BuildIn.N] at *
  have hD := hOk.hD
  have hT : D.tree.IsTree := hD.2.2.1
  have hk : 0 < D.k := RootedOrder.k_pos hT
  have hw1 : 1 < 2 ^ w := by have := hOk.hw.wNE; wr_omega
  have hadj := hOk.hadj
  have hN1 : G.n + G.m + 1 < 2 ^ w := by have := hOk.hw.wNE; wr_omega
  have hlatt := hOk.hatt
  have hwb := hOk.hwb
  have hG := hOk.hG
  sep_step from (CliqInitIn.mk G D Tadj r)
  sep_step
  sep_step
  sep_step from (G, D, ord, top, wb, att)
  obtain ⟨hal, hag⟩ := h_5
  have hOk' : MainIn.Ok w (MainIn.mk G ⟨D, ord, par, hT, h_2, G.n + G.m, thAttFn D hk att'⟩ kp L
      capN capTE capA capV capE capI capVG att' one hs buf' ar cb vOut bdOut gBdOut touched
      mapOut) :=
    { hN := rfl, hG := hG, hGs := hOk.hGs, hN3 := hOk.hN3, hD := hD, hunbr := hOk.hunbr,
      hkp := hOk.hkp, hadh := hOk.hadh,
      hattL := ⟨hal, fun e he => (thAttFn_val (hag e he).1).symm⟩
      hatt := fun e he => by
        have h1 := (hag e he).2
        dsimp only
        rw [thAttFn_val (hag e he).1]
        exact h1
      hcap := hOk.hcap, hw := hOk.hw, hsv := hOk.hsv, hAd := hOk.hAd, hone := hOk.hone,
      hhs := hOk.hhs, hwb := h_4, har := hOk.har, hcb := hOk.hcb, hvO := hOk.hvO,
      hbO := hOk.hbO, hgO := hOk.hgO, htO := hOk.htO, hmO := hOk.hmO }
  have hrm : (MainIn.mk G ⟨D, ord, par, hT, h_2, G.n + G.m, thAttFn D hk att'⟩ kp L
      capN capTE capA capV capE capI capVG att' one hs buf' ar cb vOut bdOut gBdOut touched
      mapOut).room = buildRoom (G.n + G.m) D.k (2 * kp) := rfl
  have hcc : cliqInitCost G.n D.k (start (cliqBags D) D.k) =
      14 * G.n + 270 * D.k + 35 * start (cliqBags D) D.k + 110 := rfl
  sep_step
  sep_step from (MainIn.mk G ⟨D, ord, par, hT, h_2, G.n + G.m, thAttFn D hk att'⟩ kp L
      capN capTE capA capV capE capI capVG att' one hs buf' ar cb vOut bdOut gBdOut touched
      mapOut)
  sep_run

/-- The layout that `sbdInit` carves out of a tank of `sbdSpace` words below `2 ^ w` meets the
address bounds of the empty store (as the private `mkSBDLayout_addrsOk` of `TDToSBDBuild`). -/
lemma th_mkSBDLayout_addrsOk {h capN capTE capA capV capE capI capVG w : ℕ}
    (hw : h + sbdSpace capN capTE capA capV capE capI capVG < 2 ^ w) :
    (mkSBDLayout h capN capTE capA capV capE capI capVG).AddrsOk
      (emptySBDState capN capTE capA capV capE capI capVG) w := by
  unfold sbdSpace hgSpace at hw
  constructor <;> simp only [mkSBDLayout, mkHGLayout, emptySBDState, emptyHGState, hgSpace] <;>
    wr_omega

end MinorDecomp

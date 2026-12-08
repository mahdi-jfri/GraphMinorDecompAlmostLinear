module

public import MinorDecomp.Lean.TDToSBDLoopInv
import MinorDecomp.Wram.FastArithHook

/-!
# One place of the split loop of Main Lemma 4.2

At place `j` of `ord`, the builder reads the node `b = ord[j]`. If `b` is a branching node other
than the center `c`, it splits the center along the arena edges of the bucket of `b`
(`tdsSplitOne`) and records the new arena edge at the center as the arena edge of `b`, at place
`N + b` of the table. Otherwise it does nothing.

`tdsStep` does this. Its specification takes the invariant of the loop before place `j`
(`LoopInv … (j + 1)`) to the invariant before place `j - 1` (`LoopInv … j`), by `loopInv_split`
and `loopInv_skip`. A split at `b` costs `O(wB b + |children of b|)`, where `wB b` is the
boundary size of the children of `b`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

private lemma edgeSetWork_eq (H : HGraph ℕ ℕ) (C : List ℕ) :
    edgeSetWork H C = (C.map fun e => (H.inc e).card).sum + C.length + 1 := by
  unfold edgeSetWork
  induction C with
  | nil => simp
  | cons e C ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at *; wr_omega

wram_def tdsStep (oneP : ℕ)
    (descP, ordP, brP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P,
      nn, c, j) {
  b := mem[ordP + j]
  f := mem[brP + b]
  if f == 0 {
  } else {
    if b == c {
    } else {
      v := oneP(descP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P, b)
      mem[arP + nn + b] := v
    }
  }
  return 0
}

/-- `tdsStep` makes no random choice. -/
theorem tdsStep_noRand (oneP : ℕ) :
    (tdsStep oneP).NoRand := by
  wram_no_rand

/-- Input of `tdsStep`. -/
structure StepIn where
  G : Graph
  X : LeafCtx
  z : Fin X.D.k
  c : Fin X.D.k
  L : SBDLayout
  S0 : SBDState
  S : SBDState
  ar : List ℕ
  cb : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ
  M : ℕ
  j : ℕ

/-- The cost of `tdsStep`: a split at the node `b` of place `j` costs `O(wB b + |children of b|)`,
and every place costs a constant more. -/
@[expose] noncomputable def StepIn.cost (x : StepIn) : ℕ :=
  1740 * x.X.splitW x.c (fun b => x.X.wB x.G b + (x.X.kidsI b).card) x.j + 4100

/-- **One place of the split loop.** `tdsStep` takes the invariant of the split loop before
place `j` to the invariant before place `j - 1`. -/
@[expose] def tdsStepSpec (w : ℕ) : Spec StepIn where
  pre := fun x args => ⨆ (ordP : ℕ) (brP : ℕ) (hdP : ℕ) (nxP : ℕ) (arP : ℕ) (cP : ℕ)
      (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (a0 : ℕ) (a1 : ℕ) (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
    ⌜args = [x.L.descP, ordP, brP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP,
        o2P, om2P, x.X.N, x.c.1, x.j] ∧
      x.X.IsCenter x.z x.c ∧ x.X.N = x.G.n + x.G.m ∧ LeafCtx.LoopCaps x.G x.X x.c w x.M x.S0 ∧
      x.j < x.X.D.k ∧ LeafCtx.LoopInv x.G x.X x.z x.c x.S0 (x.j + 1) x.S x.ar ∧ x.L.AddrsOk x.S w ∧
      x.M ≤ x.cb.length ∧ x.M ≤ x.vOut.length ∧ x.M ≤ x.bdOut.length ∧
      x.M ≤ x.gBdOut.length ∧ 2 * x.M ≤ x.touched.length ∧ x.M ≤ x.mapOut.length ∧
      ordP + x.X.D.k < 2 ^ w ∧ brP + x.X.D.k < 2 ^ w ∧ arP + (x.X.N + x.X.D.k) < 2 ^ w ∧
      cP + x.cb.length < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ gBdOutP + x.gBdOut.length < 2 ^ w ∧
      tcP + x.touched.length < 2 ^ w ∧ moP + x.mapOut.length < 2 ^ w ∧
      ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list ordP x.X.ord * Assn.list brP x.X.brL *
    Assn.list hdP x.X.bk.1 * Assn.list nxP x.X.bk.2 * Assn.list arP x.ar *
    Assn.list cP x.cb * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
    Assn.list gBdOutP x.gBdOut * Assn.list tcP x.touched * Assn.list moP x.mapOut *
    (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)
  post := fun x args r => ⨆ (ordP : ℕ) (brP : ℕ) (hdP : ℕ) (nxP : ℕ) (arP : ℕ) (cP : ℕ)
      (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ) (o2P : ℕ) (om2P : ℕ)
      (S' : SBDState) (ar' : List ℕ) (cb' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ)
      (gBdOut' : List ℕ) (touched' : List ℕ) (mapOut' : List ℕ)
      (a0' : ℕ) (a1' : ℕ) (b0' : ℕ) (b1' : ℕ) (c0' : ℕ) (c1' : ℕ),
    ⌜args = [x.L.descP, ordP, brP, hdP, nxP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP,
        o2P, om2P, x.X.N, x.c.1, x.j] ∧ r = 0 ∧
      LeafCtx.LoopInv x.G x.X x.z x.c x.S0 x.j S' ar' ∧ x.L.AddrsOk S' w ∧
      cb'.length = x.cb.length ∧ vOut'.length = x.vOut.length ∧
      bdOut'.length = x.bdOut.length ∧ gBdOut'.length = x.gBdOut.length ∧
      touched'.length = x.touched.length ∧ mapOut'.length = x.mapOut.length⌝ *
    sbdAssn x.L S' * Assn.list ordP x.X.ord * Assn.list brP x.X.brL *
    Assn.list hdP x.X.bk.1 * Assn.list nxP x.X.bk.2 * Assn.list arP ar' *
    Assn.list cP cb' * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
    Assn.list gBdOutP gBdOut' * Assn.list tcP touched' * Assn.list moP mapOut' *
    (ohP ↦ a0') * (ohP + 1 ↦ a1') * (o2P ↦ b0') * (o2P + 1 ↦ b1') * (om2P ↦ c0') * (om2P + 1 ↦ c1')

theorem tdsStep_meets {w : ℕ} {p : Program} {f oneP : ℕ}
    (hp : p.procs[f]? = some (tdsStep oneP))
    (hone : Meets w p oneP ((tdsSplitOneSpec w).withCost fun x _ =>
      40 * x.slots.length + 1700 * edgeSetWork x.S.hg.toHGraph x.C + 2300)) :
    Meets w p f ((tdsStepSpec w).withCost fun x _ => x.cost) := by
  sep_enter ⟨G, X, z, c, L, S0, S, ar, cb, vOut, bdOut, gBdOut, touched, mapOut, M, j⟩
    with hC hN hcap hj hI hL hcb hvO hbO hgO htO hmO w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
  simp only [StepIn.cost]
  have hol := X.hR.ord_len
  have hbl : X.brL.length = X.D.k := length_fnL _ _
  have hal : ar.length = X.N + X.D.k := by obtain ⟨_, hst⟩ := hI.st; exact hst.len
  have huk : X.ord.getD j 0 < X.D.k := X.ordAt_lt hj
  have hu : X.ord[j]'(by wr_omega) = X.ord.getD j 0 := getElem_eq_of_getD _ rfl
  have hbr : X.brL[X.ord[j]'(by wr_omega)]'(by wr_omega) = X.flagF X.IsBr ⟨_, huk⟩ :=
    getElem_eq_of_getD _ (by rw [hu]; exact X.getD_brL ⟨_, huk⟩)
  sep_step with hb
  have hbv : b = (X.ordNode hj).1 := hb.trans hu
  clear hb
  have hbk : b < X.D.k := by rw [hbv]; exact (X.ordNode hj).2
  have hbr' : X.brL[b]'(by wr_omega) = X.flagF X.IsBr (X.ordNode hj) :=
    getElem_eq_of_getD _ (by rw [hbv]; exact X.getD_brL (X.ordNode hj))
  clear hbr
  have hfl := X.flagF_le X.IsBr (X.ordNode hj)
  by_cases hsp : X.IsBr (X.ordNode hj) ∧ X.ordNode hj ≠ c
  · have hf : X.brL[b]'(by wr_omega) ≠ 0 := by
      rw [hbr']; exact Nat.pos_iff_ne_zero.mp (X.flagF_pos.mpr hsp.1)
    have hbc : b ≠ c.1 := by rw [hbv]; exact fun h => hsp.2 (Fin.ext h)
    subst hbv
    have hsll := X.validSLL_bk (X.ordNode hj).1 (by wr_omega)
    have hbk1 := X.length_bk
    have hsb : ∀ s ∈ bucketSlots X.allPush (X.ordNode hj).1, s ≤ ar.length := fun s hs => by
      have := (X.allPush_bounds _ (mem_bucketSlots.mp hs)).2
      dsimp only at this
      wr_omega
    have hsl' : (bucketSlots X.allPush (X.ordNode hj).1).length = (X.kidsI (X.ordNode hj)).card :=
      LeafCtx.length_slots
    have hkb := X.card_kidsI_le (X.ordNode hj)
    have hK := hcap.hK
    have hRd := LeafCtx.loopInv_ready hC hj hsp hI hcap hL hvO hbO hgO htO hmO
    have hsw : X.splitW c (fun b => X.wB G b + (X.kidsI b).card) j =
        X.wB G (X.ordNode hj) + (X.kidsI (X.ordNode hj)).card := LeafCtx.splitW_split hj hsp
    have hes : edgeSetWork S.hg.toHGraph (copyVals ar (bucketSlots X.allPush (X.ordNode hj).1)) =
        X.wB G (X.ordNode hj) + (X.kidsI (X.ordNode hj)).card + 1 := by
      have h1 := LeafCtx.loopInv_sumInc hC hj hsp hI
      rw [sumInc] at h1
      rw [edgeSetWork_eq, h1, LeafCtx.loopInv_length (ar := ar) hj]
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step from (OneIn.mk (HGraph.ofGraphNat G) L S X.bk.1 X.bk.2 ar cb vOut bdOut gBdOut touched
      mapOut (bucketSlots X.allPush (X.ordNode hj).1) (X.ordNode hj).1 (X.N + X.D.k + 1))
    simp only [OneIn.C] at h_1 ⊢
    subst hv
    have hI' := LeafCtx.loopInv_split hC hN hj hsp hI h_1
    have hcbl : (copyVals ar (bucketSlots X.allPush (X.ordNode hj).1) ++
        cb.drop (bucketSlots X.allPush (X.ordNode hj).1).length).length = cb.length := by
      rw [List.length_append, length_copyVals, List.length_drop]
      wr_omega
    have hNb : X.N + (X.ordNode hj).1 < ar.length := by wr_omega
    sep_run
  · have hI' := LeafCtx.loopInv_skip hj hsp hI
    by_cases hbz : X.IsBr (X.ordNode hj)
    · have hbc : b = c.1 := by
        rw [hbv]; by_contra h; exact hsp ⟨hbz, fun h' => h (congrArg Fin.val h')⟩
      have hf : X.brL[b]'(by wr_omega) ≠ 0 := by
        rw [hbr']; exact Nat.pos_iff_ne_zero.mp (X.flagF_pos.mpr hbz)
      sep_run
    · have hf : X.brL[b]'(by wr_omega) = 0 := by rw [hbr']; exact X.flagF_eq_zero.mpr hbz
      sep_run

end MinorDecomp

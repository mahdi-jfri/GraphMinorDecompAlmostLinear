module

public import MinorDecomp.Lean.DownWLKidsInv
public import MinorDecomp.Lean.SBDContract
import MinorDecomp.Wram.FastArithHook

/-!
# Contracting the children in `P_s` into a node (Lemma 9.9, Case 2)

In Case 2 of Lemma 9.9, the node `y` absorbs its children in `P_s`. The half-edges `hs` of `y`
towards these children are in a buffer (written by `dwPsKids`). For each `hv` in `hs`, the step
`dwKidStep` reads the opposite half-edge `hu`, the child `c` at `hu` and the edge `te`, and
contracts `c` into `y` by the directed form of Lemma 8.1 (`sbdContractInto`). The loop `dwKids`
runs the step for all of `hs`. It costs `O(Σ_c ‖torso(c)‖ + |hs|)`, with the torsos in the store
at the start: the torso of a child does not change before its turn (`KidsInv`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Contract the other end of the half-edge `hs[i]` of `y` into `y`. -/
wram_def dwKidStep (contractP : ℕ) (sbdDescP, y, bufP, i, tcP, o2P) {
  hNodeP := mem[sbdDescP + 12]
  hOppP := mem[sbdDescP + 13]
  hEdgeP := mem[sbdDescP + 14]
  hv := mem[bufP + i]
  hu := mem[hOppP + hv]
  c := mem[hNodeP + hu]
  te := mem[hEdgeP + hv]
  z := contractP(sbdDescP, te, c, y, hu, hv, tcP, o2P)
  return 0
}

/-- `dwKidStep` makes no random choice. -/
theorem dwKidStep_noRand (contractP : ℕ) :
    (dwKidStep contractP).NoRand := by
  wram_no_rand

/-- Contract the other ends of the half-edges `hs` of `y` into `y`, one after the other. -/
wram_def dwKids (stepP : ℕ) (sbdDescP, y, bufP, m, tcP, o2P) {
  i := 0
  z := 0
  while i < m {
    z := stepP(sbdDescP, y, bufP, i, tcP, o2P)
    i := i + 1
  }
  return 0
}

/-- `dwKids` makes no random choice. -/
theorem dwKids_noRand (stepP : ℕ) :
    (dwKids stepP).NoRand := by
  wram_no_rand

namespace SBDState

variable {G : HGraph ℕ ℕ} {L : SBDLayout} {w : ℕ} {S0 : SBDState} {y : ℕ} {hs : List ℕ}
  {tcLen : ℕ}

/-- The torso of the next child has its size at the start. -/
lemma KidsInv.size_eq {i : ℕ} {S : SBDState} {tc : List ℕ}
    (hI : KidsInv G L w S0 y hs tcLen i S tc) (hi : i < hs.length) :
    S.nSize.getD (S.hNode.getD (S.hOpp.getD (hs.getD i 0) 0) 0) 0 =
      S0.nSize.getD (S0.kidOf (hs.getD i 0)) 0 := by
  have hmem : hs.getD i 0 ∈ hs.drop i := by
    rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem _ _ hi]
    exact List.mem_cons_self ..
  obtain ⟨-, -, -, hsize, -⟩ := hI.later _ hmem
  obtain ⟨-, -, -, -, hcK, -⟩ := hI.pre hi rfl rfl rfl rfl
  rw [hcK]; exact hsize

/-- The input of `dwKidStep`: the invariant data before `hs[i]`, and the buffer `B`. -/
structure DwKidStepIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S0 : SBDState
  y : ℕ
  hs : List ℕ
  tcLen : ℕ
  i : ℕ
  S : SBDState
  tc : List ℕ
  B : List ℕ

/-- **One contraction into `y`.** -/
@[expose] def dwKidStepSpec (w : ℕ) : Spec DwKidStepIn where
  pre := fun x args => ⨆ (bufP : ℕ) (tcP : ℕ) (o2P : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, x.y, bufP, x.i, tcP, o2P] ∧
      KidsInv x.G x.L w x.S0 x.y x.hs x.tcLen x.i x.S x.tc ∧ x.i < x.hs.length ∧
      x.B.take x.hs.length = x.hs ∧ x.hs.length ≤ x.B.length ∧ bufP + x.B.length < 2 ^ w ∧
      tcP + x.tcLen < 2 ^ w ∧ o2P + 2 < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list bufP x.B * Assn.list tcP x.tc * (o2P ↦ a0) * (o2P + 1 ↦ a1)
  post := fun x args _ => ⨆ (bufP : ℕ) (tcP : ℕ) (o2P : ℕ) (S' : SBDState) (tc' : List ℕ)
      (b0 : ℕ) (b1 : ℕ),
    ⌜args = [x.L.descP, x.y, bufP, x.i, tcP, o2P] ∧
      KidsInv x.G x.L w x.S0 x.y x.hs x.tcLen (x.i + 1) S' tc'⌝ *
    sbdAssn x.L S' * Assn.list bufP x.B * Assn.list tcP tc' * (o2P ↦ b0) * (o2P + 1 ↦ b1)

set_option maxHeartbeats 2000000 in
theorem dwKidStep_meets {w : ℕ} {p : Program} {f contractP : ℕ}
    (hp : p.procs[f]? = some (dwKidStep contractP))
    (hcon : Meets w p contractP ((sbdContractIntoSpec w).withCost fun x _ =>
      700 * x.2.2.1.nSize.getD x.2.2.2.2.1 0 + 1100)) :
    Meets w p f ((dwKidStepSpec w).withCost fun x _ =>
      700 * x.S0.nSize.getD (x.S0.kidOf (x.hs.getD x.i 0)) 0 + 1300) := by
  sep_enter ⟨G, L, S0, y, hs, tcLen, i, S, tc, B⟩ with hI hi hB hBl hbufP htcP ho2P
  have hVA := hI.va
  have hV := hVA.1
  have hAd := hI.addrs
  obtain ⟨hact, hc1, hhv, hcy, hcK, hlc, hly, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    hI.pre hi rfl rfl rfl rfl
  have hsz := hI.size_eq hi
  have hteN := hV.teNext_le
  have hte_lt := hact.2.1
  have hBi : B.getD i 0 = hs.getD i 0 := by
    rw [← hB]; simp [List.getD_eq_getElem?_getD, hi]
  have hiB : i < B.length := by wr_omega
  have hBi_g : B[i]'hiB = hs.getD i 0 := by rw [← hBi, List.getD_eq_getElem]
  have hv_lt : hs.getD i 0 < 2 * S.capTE := by wr_omega
  have hu_lt : S.hOpp.getD (hs.getD i 0) 0 < 2 * S.capTE := by wr_omega
  have hu_g : S.hOpp[hs.getD i 0]'(by rw [hV.len_hOpp]; exact hv_lt) =
      S.hOpp.getD (hs.getD i 0) 0 := (List.getD_eq_getElem _ _ _).symm
  have hc_g : S.hNode[S.hOpp.getD (hs.getD i 0) 0]'(by rw [hV.len_hNode]; exact hu_lt) =
      S.hNode.getD (S.hOpp.getD (hs.getD i 0) 0) 0 := (List.getD_eq_getElem _ _ _).symm
  have he_g : S.hEdge[hs.getD i 0]'(by rw [hV.len_hEdge]; exact hv_lt) =
      S.hEdge.getD (hs.getD i 0) 0 := (List.getD_eq_getElem _ _ _).symm
  have hD := hAd.descP; have hHN := hAd.hNodeP; have hHO := hAd.hOppP; have hHE := hAd.hEdgeP
  have hlN := hV.len_hNode; have hlO := hV.len_hOpp; have hlE := hV.len_hEdge
  have htc' : tcP + tc.length < 2 ^ w := by rw [hI.tc_len]; exact htcP
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_step; rw [hBi_g] at *; try subst hv
  sep_step; rw [hu_g] at *; try subst hu
  sep_step; rw [hc_g] at *; try subst c
  sep_step; rw [he_g] at *; try subst te
  sep_apply (sbdEdgeAssn_unfold L S).symm
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_step from (G, L, S, S.hEdge.getD (hs.getD i 0) 0,
    S.hNode.getD (S.hOpp.getD (hs.getD i 0) 0) 0, y, S.hOpp.getD (hs.getD i 0) 0,
    hs.getD i 0, tc)
  sep_run
  exact hI.step hi (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption)

/-- The input of `dwKids`: the store `S0`, the node `y`, the half-edges `hs`, the buffer `B`
that starts with `hs`, and the scratch list `tc` of Lemma 8.1. -/
structure DwKidsLoopIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S0 : SBDState
  y : ℕ
  hs : List ℕ
  tc : List ℕ
  B : List ℕ

/-- **Case 2 of Lemma 9.9, the contractions.** `dwKids` contracts the other ends of `hs` into
`y`, one after the other, and keeps the store valid. -/
@[expose] def dwKidsSpec (w : ℕ) : Spec DwKidsLoopIn where
  pre := fun x args => ⨆ (bufP : ℕ) (tcP : ℕ) (o2P : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, x.y, bufP, x.hs.length, tcP, o2P] ∧
      KidsCtx w x.S0 x.y x.hs x.tc.length ∧ x.S0.ValidAdh x.G ∧ x.L.AddrsOk x.S0 w ∧
      x.y < x.S0.capN ∧ x.S0.nActive.getD x.y 0 = 1 ∧ x.S0.nIsLeaf.getD x.y 0 = 0 ∧
      x.B.take x.hs.length = x.hs ∧ x.hs.length ≤ x.B.length ∧ bufP + x.B.length < 2 ^ w ∧
      tcP + x.tc.length < 2 ^ w ∧ o2P + 2 < 2 ^ w⌝ *
    sbdAssn x.L x.S0 * Assn.list bufP x.B * Assn.list tcP x.tc * (o2P ↦ a0) * (o2P + 1 ↦ a1)
  post := fun x args _ => ⨆ (bufP : ℕ) (tcP : ℕ) (o2P : ℕ) (S' : SBDState) (tc' : List ℕ)
      (b0 : ℕ) (b1 : ℕ),
    ⌜args = [x.L.descP, x.y, bufP, x.hs.length, tcP, o2P] ∧
      ContractChain x.G x.S0 x.y x.hs S' ∧
      KidsInv x.G x.L w x.S0 x.y x.hs x.tc.length x.hs.length S' tc'⌝ *
    sbdAssn x.L S' * Assn.list bufP x.B * Assn.list tcP tc' * (o2P ↦ b0) * (o2P + 1 ↦ b1)

theorem dwKids_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hp : p.procs[f]? = some (dwKids stepP))
    (hstep : Meets w p stepP ((dwKidStepSpec w).withCost fun x _ =>
      700 * x.S0.nSize.getD (x.S0.kidOf (x.hs.getD x.i 0)) 0 + 1300)) :
    Meets w p f ((dwKidsSpec w).withCost fun x _ =>
      700 * x.S0.kSize x.hs + 1400 * x.hs.length + 30) := by
  sep_enter ⟨G, L, S0, y, hs, tc, B⟩ with hX hVA hAd hyc hya hyl hB hBl hbufP htcP ho2P
  have hI0 := KidsInv.init (L := L) hX hVA hAd hyc hya hyl (tc := tc) rfl
  have hlen : hs.length < 2 ^ w := by wr_omega
  sep_step -- i := 0
  sep_step -- z := 0
  sep_while (fun (a : ℕ × SBDState × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, y, bufP, hs.length, tcP, o2P, a.1, a.2.2.2.2.2],
      KidsInv G L w S0 y hs tc.length a.1 a.2.1 a.2.2.1,
      700 * (S0.kSize hs - S0.kSize (hs.take a.1)) + 1400 * (hs.length - a.1) + 20,
      [sbdAssn L a.2.1, Assn.list bufP B, Assn.list tcP a.2.2.1, o2P ↦ a.2.2.2.1,
        o2P + 1 ↦ a.2.2.2.2.1]⟩ : SInv))
    (fun a => hs.length - a.1)
    from (0, S0, tc, a0, a1, 0)
    with ⟨i, S, tcc, c0, c1, zz⟩
  · have hi : i < hs.length := by wr_omega
    have hsucc := S0.kSize_take_succ hs hi
    have hle := S0.kSize_take_le hs (i + 1)
    sep_step from (⟨G, L, S0, y, hs, tc.length, i, S, tcc, B⟩ : DwKidStepIn)
    sep_step
  · have hin : i = hs.length := by have := hinv.i_le; wr_omega
    subst hin
    have hch : ContractChain G S0 y hs S := by
      have := hinv.chain; rwa [List.take_length] at this
    have hk : S0.kSize (hs.take hs.length) = S0.kSize hs := by rw [List.take_length]
    sep_run
  all_goals first
    | wr_omega
    | exact hI0
    | (rw [kSize_take_zero]; wr_omega)

end SBDState

end MinorDecomp

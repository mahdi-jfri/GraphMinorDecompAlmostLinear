module

public import MinorDecomp.Lean.SmallAdhesionLoopInv
public import MinorDecomp.Lean.SBDContract
import MinorDecomp.Wram.FastArithHook

/-!
# One turn of the contraction loop (Main Lemma 4.6)

`saStep` does the turn of the node `y = q[i]` of the contraction loop. It reads the parent edge
`te` of `y`, finds the half-edge `hu` of `te` at `y` and the other end `c`, and moves `y` into `c`
with Lemma 8.1 (`sbdContractInto`) when `y` and `c` are internal and `|adh(te)| ≥ k`.

Its specification takes the invariant `SAInv` of the loop before place `i` to the invariant
before place `i + 1` (`SAInv.step_contract`, `SAInv.step_skip`). The turn costs
`O(‖torso(y)‖ + 1)`, with the torso of `y` in the decomposition at the start of the loop. This is
the cost of Lemma 8.1, because nothing has been merged into `y` before its turn.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The turn of `y = q[i]`: contract the parent edge of `y` when both ends are internal and its
adhesion has at least `k` vertices. -/
wram_def saStep (contractP : ℕ) (descP, qP, i, k, tcP, o2P) {
  nIsLeafP := mem[descP + 3]
  nParEdgeP := mem[descP + 7]
  teAdhLenP := mem[descP + 11]
  hNodeP := mem[descP + 12]
  y := mem[qP + i]
  te := mem[nParEdgeP + y]
  h0 := 2 * te
  a := mem[hNodeP + h0]
  e := a == y
  hu := h0 + 1 - e
  hv := h0 + e
  c := mem[hNodeP + hv]
  ly := mem[nIsLeafP + y]
  lc := mem[nIsLeafP + c]
  len := mem[teAdhLenP + te]
  if ly == 0 {
    if lc == 0 {
      if len < k {
      } else {
        z := contractP(descP, te, y, c, hu, hv, tcP, o2P)
      }
    }
  }
  return 0
}

/-- `saStep` makes no random choice. -/
theorem saStep_noRand (contractP : ℕ) :
    (saStep contractP).NoRand := by
  wram_no_rand

namespace SBDState

/-- The input of `saStep`: the start `S0` of the loop with its order `q`, and the store `S` and
the touched buffer `tc` before place `i`. -/
structure SAStepIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  M : ℕ
  S0 : SBDState
  q : List ℕ
  n : ℕ
  tcLen : ℕ
  i : ℕ
  S : SBDState
  tc : List ℕ

/-- **One turn.** `saStep` takes the invariant of the contraction loop before place `i` to the
invariant before place `i + 1`. -/
@[expose] def saStepSpec (w : ℕ) : Spec SAStepIn where
  pre := fun x args => ⨆ (qP : ℕ) (tcP : ℕ) (o2P : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, qP, x.i, x.k, tcP, o2P] ∧
      SACtx x.G w x.M x.S0 x.q x.n x.tcLen ∧
      SAInv x.G x.L w x.k x.S0 x.q x.n x.tcLen x.i x.S x.tc ∧ x.i < x.n ∧
      qP + x.q.length < 2 ^ w ∧ tcP + x.tcLen < 2 ^ w ∧ o2P + 2 < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list qP x.q * Assn.list tcP x.tc * (o2P ↦ a0) * (o2P + 1 ↦ a1)
  post := fun x args r => ⨆ (qP : ℕ) (tcP : ℕ) (o2P : ℕ) (S' : SBDState) (tc' : List ℕ)
      (b0 : ℕ) (b1 : ℕ),
    ⌜args = [x.L.descP, qP, x.i, x.k, tcP, o2P] ∧ r = 0 ∧
      SAInv x.G x.L w x.k x.S0 x.q x.n x.tcLen (x.i + 1) S' tc'⌝ *
    sbdAssn x.L S' * Assn.list qP x.q * Assn.list tcP tc' * (o2P ↦ b0) * (o2P + 1 ↦ b1)

set_option maxHeartbeats 1000000 in
theorem saStep_meets {w : ℕ} {p : Program} {f contractP : ℕ}
    (hp : p.procs[f]? = some (saStep contractP))
    (hcon : Meets w p contractP ((sbdContractIntoSpec w).withCost fun x _ =>
      700 * x.2.2.1.nSize.getD x.2.2.2.2.1 0 + 1100)) :
    Meets w p f ((saStepSpec w).withCost fun x _ => 700 * saF x.S0 (x.q.getD x.i 0) + 1300) := by
  sep_enter ⟨G, L, k, M, S0, q, n, tcLen, i, S, tc⟩ with hC hI hi hqP htcP ho2P
  obtain ⟨hVA, -, -⟩ := hI.good
  have hV : S.Valid G := hVA.1
  have hAd := hI.addrs
  obtain ⟨yv, eq_y⟩ : ∃ yv, q.getD i 0 = yv := ⟨_, rfl⟩
  obtain ⟨tev, eq_te⟩ : ∃ tev, S.nParEdge.getD yv 0 = tev := ⟨_, rfl⟩
  obtain ⟨hyc, hya, hyr, hyq, hte0, hteS, hcq, hends⟩ := hI.cur hC hi eq_y eq_te
  have htev := hteS.2.1
  have hteN := hV.teNext_le
  have hi_q : i < q.length := by have := hC.n_le; wr_omega
  have hq_g : q[i]'hi_q = yv := by rw [← eq_y, List.getD_eq_getElem _ _ hi_q]
  have hy_par : yv < S.nParEdge.length := by rw [hV.len_nParEdge]; exact hyc
  have hpe_g : S.nParEdge[yv]'hy_par = tev := by rw [← eq_te, List.getD_eq_getElem]
  have h0_n : 2 * tev < S.hNode.length := by rw [hV.len_hNode]; wr_omega
  have h1_n : 2 * tev + 1 < S.hNode.length := by rw [hV.len_hNode]; wr_omega
  have ha_g : S.hNode[2 * tev]'h0_n = S.hNode.getD (2 * tev) 0 :=
    (List.getD_eq_getElem _ _ _).symm
  have hD := hAd.descP; have hNL := hAd.nIsLeafP; have hNP := hAd.nParEdgeP
  have hTL := hAd.teAdhLenP; have hHN := hAd.hNodeP
  have hA_q : qP + q.length < 2 ^ w := hqP
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbdNodeAssn_unfold L S)
  sep_apply (sbdEdgeAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step; sep_step; sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_step; rw [hq_g] at *
  sep_step; rw [hpe_g] at *; try subst te
  sep_step
  sep_step; rw [ha_g] at *; try subst a
  sep_step
  have he1 : e ≤ 1 := by rw [he]; split_ifs <;> wr_omega
  have h2w : 2 * tev + 1 < 2 ^ w := by wr_omega
  sep_step
  sep_step
  obtain ⟨cv, eq_c⟩ : ∃ cv, S.otherEnd tev yv = cv := ⟨_, rfl⟩
  rw [eq_c] at hcq hends
  have hhu' : hu = if S.hNode.getD (2 * tev) 0 = yv then 2 * tev else 2 * tev + 1 := by
    rw [hhu, he]; split_ifs <;> wr_omega
  have hhv' : hv = if S.hNode.getD (2 * tev) 0 = yv then 2 * tev + 1 else 2 * tev := by
    rw [hhv, he]; split_ifs <;> wr_omega
  have hv_lt : hv < S.hNode.length := by rw [hhv']; split_ifs <;> wr_omega
  have hc_eq : S.hNode.getD hv 0 = cv := by
    rw [← eq_c, hhv']; unfold otherEnd; split_ifs <;> rfl
  have hc_g : S.hNode[hv]'hv_lt = cv := by rw [← hc_eq, List.getD_eq_getElem]
  have hcact : cv < S.capN ∧ S.nActive.getD cv 0 = 1 := by
    rcases hends with ⟨-, e1⟩ | ⟨e0, -⟩
    · rw [← e1]; exact hV.end_active hteS (Or.inr rfl)
    · rw [← e0]; exact hV.end_active hteS (Or.inl rfl)
  have hy_l : yv < S.nIsLeaf.length := by rw [hV.len_nIsLeaf]; exact hyc
  have hc_l : cv < S.nIsLeaf.length := by rw [hV.len_nIsLeaf]; exact hcact.1
  have hte_l : tev < S.teAdhLen.length := by rw [hV.len_teAdhLen]; wr_omega
  have hly_g : S.nIsLeaf[yv]'hy_l = S.nIsLeaf.getD yv 0 := (List.getD_eq_getElem _ _ _).symm
  have hlc_g : S.nIsLeaf[cv]'hc_l = S.nIsLeaf.getD cv 0 := (List.getD_eq_getElem _ _ _).symm
  have hlen_g : S.teAdhLen[tev]'hte_l = S.teAdhLen.getD tev 0 :=
    (List.getD_eq_getElem _ _ _).symm
  sep_step; rw [hc_g] at *; try subst c
  sep_step; rw [hly_g] at *; try subst ly
  sep_step; rw [hlc_g] at *; try subst lc
  sep_step; rw [hlen_g] at *; try subst len
  sep_apply (sbdEdgeAssn_unfold L S).symm
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  have hskip := fun h => hI.step_skip hC hi eq_y eq_te (k := k) (by rw [eq_c]; exact h)
  sep_step -- if ly == 0
  · sep_step -- if lc == 0
    · sep_step -- if len < k
      · -- The adhesion is small: no contraction.
        sep_run
        exact hskip fun h => by wr_omega
      · -- The contraction of `te`.
        have hy0 : S.nIsLeaf.getD yv 0 = 0 := by assumption
        have hc0 : S.nIsLeaf.getD cv 0 = 0 := by assumption
        have hk : k ≤ S.teAdhLen.getD tev 0 := by wr_omega
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
          hI.pre hC hi eq_y hy0 hcact.1 hcact.2 hc0
        have huv : (hu = 2 * tev ∧ hv = 2 * tev + 1) ∨ (hu = 2 * tev + 1 ∧ hv = 2 * tev) := by
          rw [hhu', hhv']; split_ifs <;> simp
        have hu_y : S.hNode.getD hu 0 = yv := by
          rw [hhu']; split_ifs with hA
          · exact hA
          · rcases hends with ⟨h0, -⟩ | ⟨-, h1⟩
            · exact absurd h0 hA
            · exact h1
        have htc' : tcP + tc.length < 2 ^ w := by rw [hI.tc_len]; exact htcP
        obtain ⟨-, hleaf, hsize, -⟩ := hI.later i le_rfl hi
        rw [eq_y] at hleaf hsize
        have hcost : S0.saF (q.getD i 0) = S.nSize.getD yv 0 := by
          rw [eq_y, hsize]; unfold saF; rw [← hleaf]; simp only [hy0, ↓reduceIte]
        sep_step from (G, L, S, tev, yv, cv, hu, hv, tc)
        sep_run
        exact hI.step_contract hC hi eq_y eq_te eq_c hy0 hc0 hk (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption) (by assumption)
    · -- The other end is a leaf: no contraction.
      sep_run
      exact hskip fun h => by wr_omega
  · -- `y` is a leaf: no contraction.
    sep_run
    exact hskip fun h => by wr_omega

end SBDState

end MinorDecomp

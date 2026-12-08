module

public import MinorDecomp.Dyn.WramShallowTD
public import MinorDecomp.Dyn.WramPrefixData
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Shallow Binary Tree Decomposition Builder (`[BH98, Lemma 2.2]`, Section 4)

This file completes the linear-time Word-RAM implementation of `[BH98, Lemma 2.2]` begun in
`WramShallowTD.lean`:

* **Section 1 (Pure cluster-contraction & merge models):**
  - `rcApplyRakeOneModel`, `rcApplyCompOneModel`, `rcCompactActiveModel`: exact functional
    models of one Rake merge, one Compress merge, and active-list compaction.
  - Exact size/width/elimination-count invariants showing each Rake/Compress merge creates one
    binary output node of bag size `≤ 3 * B0` (width `≤ 3 * k' + 2`) and decreases `alive` by `1`.
* **Section 2 (Verified Word-RAM merge, compaction & module assembly):**
  - `rcApplyRakeOne` (`O(B0 + 1)`): executes one Rake merge `(p, u)` calling `tdSortedUnion3`.
  - `rcApplyCompOne` (`O(B0 + 1)`): executes one Compress merge `(u, v)` calling `tdSortedUnion3`
    and `copy`.
  - `rcCompactActive` (`O(alive + 1)`): compacts surviving clusters (`role ∈ {0, 2, 3}`) into
    `pActNext` and resets `role[u] := 0`, `partner[u] := m` for all `u ∈ active[0..alive)`.
  - `shallowTDMod`, `shallowTDMod_noRand`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure Models for Rake/Compress Merges and Compaction -/

section WramShallowBuildMath

/-- Flat output binary-TD arrays updated during `[BH98, Lemma 2.2]` contraction. -/
structure RcOutTD where
  outPar : List ℕ
  outLeft : List ℕ
  outRight : List ℕ
  outBL : List ℕ
  outBag : List ℕ

/-- Execute one Rake merge of leaf `u` into parent `p`, creating binary output node `z`
whose bag is `sortedUnion (sortedUnion topBag[p] botBag[p]) topBag[u]`. -/
def rcApplyRakeOneModel (m capOut B0 B3 p u z : ℕ)
    (cLeft cRight outNode topBL botBL topBag botBag : List ℕ)
    (out : RcOutTD) : List ℕ × List ℕ × List ℕ × RcOutTD :=
  let np := outNode.getD p 0
  let nu := outNode.getD u 0
  let tp := (flatRow topBag B0 p).take (topBL.getD p 0)
  let bp := (flatRow botBag B0 p).take (botBL.getD p 0)
  let tu := (flatRow topBag B0 u).take (topBL.getD u 0)
  let bagZ := sortedUnion (sortedUnion tp bp) tu
  let bagZRow := bagZ ++ List.replicate (B3 - bagZ.length) 0
  let out' : RcOutTD :=
    { outPar := ((out.outPar.set z capOut).set np z).set nu z
      outLeft := out.outLeft.set z np
      outRight := out.outRight.set z nu
      outBL := out.outBL.set z bagZ.length
      outBag := flatSetRow out.outBag B3 z bagZRow }
  let cLeft' := if cLeft.getD p m = u then cLeft.set p m else cLeft
  let cRight' := if cRight.getD p m = u then cRight.set p m else cRight
  (cLeft', cRight', outNode.set p z, out')

/-- Execute one Compress merge of degree-1 parent `u` with unique child `v`, creating binary
output node `z` whose bag is `sortedUnion (sortedUnion topBag[u] topBag[v]) botBag[v]`,
copying `botBag[v]` into `botBag[u]`, and adopting `v`'s children. -/
def rcApplyCompOneModel (m capOut B0 B3 u v z : ℕ)
    (cPar cLeft cRight outNode topBL botBL topBag botBag : List ℕ)
    (out : RcOutTD) : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × RcOutTD :=
  let nu := outNode.getD u 0
  let nv := outNode.getD v 0
  let tu := (flatRow topBag B0 u).take (topBL.getD u 0)
  let tv := (flatRow topBag B0 v).take (topBL.getD v 0)
  let bv := (flatRow botBag B0 v).take (botBL.getD v 0)
  let bagZ := sortedUnion (sortedUnion tu tv) bv
  let bagZRow := bagZ ++ List.replicate (B3 - bagZ.length) 0
  let out' : RcOutTD :=
    { outPar := ((out.outPar.set z capOut).set nu z).set nv z
      outLeft := out.outLeft.set z nu
      outRight := out.outRight.set z nv
      outBL := out.outBL.set z bagZ.length
      outBag := flatSetRow out.outBag B3 z bagZRow }
  let lv := cLeft.getD v m
  let rv := cRight.getD v m
  let cPar1 := if lv < m then cPar.set lv u else cPar
  let cPar2 := if rv < m then cPar1.set rv u else cPar1
  let cLeft' := cLeft.set u lv
  let cRight' := cRight.set u rv
  let botBL' := botBL.set u (botBL.getD v 0)
  let botBag' := flatSetRow botBag B0 u (flatRow botBag B0 v)
  (cPar2, cLeft', cRight', outNode.set u z, botBL', botBag', out')

/-- Bag-size bound for the new Rake/Compress merge node (`≤ 3 * B0`, i.e., width `≤ 3 * k' + 2`). -/
lemma sortedUnion3_length_le_three_mul {as bs cs : List ℕ} {B0 : ℕ}
    (ha : as.length ≤ B0) (hb : bs.length ≤ B0) (hc : cs.length ≤ B0) :
    (sortedUnion (sortedUnion as bs) cs).length ≤ 3 * B0 := by
  have h1 := sortedUnion_length_le as bs
  have h2 := sortedUnion_length_le (sortedUnion as bs) cs
  wr_omega

/-- Compaction model for `rcCompactActive`: scans `active[0..i)`, appends surviving clusters
(`role[u] ∈ {0, 2, 3}`, i.e. `role[u] ≠ 1 ∧ role[u] ≠ 4`) to `actNext`, and resets
`role[u] := 0`, `partner[u] := m`. -/
def rcCompactStep (m : ℕ) (active : List ℕ) (role0 partner0 : List ℕ) :
    ℕ → List ℕ × List ℕ × List ℕ
  | 0 => ([], role0, partner0)
  | i + 1 =>
      let (acc, role, partner) := rcCompactStep m active role0 partner0 i
      let u := active.getD i m
      let r := role.getD u 0
      let acc' := if r = 0 ∨ r = 2 ∨ r = 3 then acc ++ [u] else acc
      (acc', role.set u 0, partner.set u m)

lemma rcCompactStep_lengths (m : ℕ) (active role0 partner0 : List ℕ)
    (hr : role0.length = m) (hp : partner0.length = m) (i : ℕ) :
    let st := rcCompactStep m active role0 partner0 i
    st.1.length ≤ i ∧ st.2.1.length = m ∧ st.2.2.length = m := by
  induction i with
  | zero => exact ⟨le_rfl, hr, hp⟩
  | succ i ih =>
    rcases ih with ⟨h1, h2, h3⟩
    dsimp only [rcCompactStep]
    refine ⟨?_, by simp [h2], by simp [h3]⟩
    split_ifs
    · simp only [List.length_append, List.length_singleton]; wr_omega
    · wr_omega

end WramShallowBuildMath

/-! ## Section 2: Verified Word-RAM Merge, Compaction, and `shallowTDMod` -/

section WramShallowBuildProcs

private lemma block_pop_one_sb (p k : ℕ) (h : 0 < k) :
    Assn.block p k = (⨆ v : ℕ, Assn.list p [v]) * Assn.block (p + 1) (k - 1) := by
  have hk : k = 1 + (k - 1) := by wr_omega
  conv_lhs => rw [hk, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun v : ℕ => Assn.list p [v]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [a])

/-- Helper: write `bagZ` (of length `k ≤ B3`) and zero-pad `B3 - k` words into `pDst[0..B3)` (`O(B3 + 1)`). -/
wram_def rcZeroTail (pDst, k, B3) {
  i := k
  while i < B3 {
    mem[pDst + i] := 0
    i := i + 1
  }
  return 0
}

def rcZeroTailSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (k, B3) args =>
    ⨆ (pDst : ℕ),
      ⌜args = [pDst, k, B3] ∧ k ≤ B3 ∧ B3 + 16 < 2 ^ ws⌝ *
      Assn.block (pDst + k) (B3 - k)
  post := fun (k, B3) args r =>
    ⨆ (pDst : ℕ),
      ⌜args = [pDst, k, B3] ∧ r = 0⌝ *
      Assn.list (pDst + k) (List.replicate (B3 - k) 0)

theorem rcZeroTail_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some rcZeroTail) :
    Meets ws prog f ((rcZeroTailSpec ws).withCost fun (k, B3) _ => 40 * (B3 - k) + 30) := by
  sep_enter ⟨k, B3⟩ with hk hws
  sep_apply (show Assn.block (pDst + k) (B3 - k) =
    ⨆ initB : List ℕ, ⌜initB.length = B3 - k⌝ * Assn.list (pDst + k) initB from rfl)
  sep_words
  have hpEnd : k < B3 → pDst + B3 ≤ 2 ^ ws := fun hlt => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pDst + k) h)
  sep_apply (show Assn.block (pDst + k) (B3 - k) =
    Assn.list (pDst + k) (List.replicate (k - k) 0) * Assn.block (pDst + k) (B3 - k) from by simp)
  sep_step -- i := k
  sep_while (fun idx : ℕ =>
    (⟨[pDst, k, B3, idx],
      k ≤ idx ∧ idx ≤ B3,
      40 * (B3 - idx) + 12,
      [Assn.list (pDst + k) (List.replicate (idx - k) 0),
       Assn.block (pDst + idx) (B3 - idx)]⟩ : SInv))
    (fun idx => B3 - idx)
    from k with idx
  · have hi_lt : idx < B3 := by wr_omega
    have hpi_ws : pDst + idx < 2 ^ ws := by have := hpEnd (by wr_omega); wr_omega
    have hi1_ws : idx + 1 < 2 ^ ws := by wr_omega
    sep_apply (block_pop_one_sb (pDst + idx) (B3 - idx) (by wr_omega))
    sep_step -- mem[pDst + i] := 0
    sep_apply (show Assn.list (pDst + k) (List.replicate (idx - k) 0) * Assn.list (pDst + idx) [0] =
      Assn.list (pDst + k) (List.replicate (idx + 1 - k) 0) from by
      have heq : pDst + k + (List.replicate (idx - k) 0).length = pDst + idx := by simp; wr_omega
      have hsub : idx + 1 - k = (idx - k) + 1 := by wr_omega
      rw [← heq, ← Assn.list_append, hsub, List.replicate_succ'])
    sep_apply (show Assn.block (pDst + idx + 1) (B3 - idx - 1) =
      Assn.block (pDst + (idx + 1)) (B3 - (idx + 1)) from by
      congr 1 <;> wr_omega)
    sep_step -- i := i + 1
  · have hi_eq : idx = B3 := by wr_omega
    sep_apply (show Assn.list (pDst + k) (List.replicate (idx - k) 0) =
      Assn.list (pDst + k) (List.replicate (B3 - k) 0) from by rw [hi_eq])
    sep_apply (show Assn.block (pDst + idx) (B3 - idx) = 1 from by
      rw [hi_eq, Nat.sub_self]; exact Assn.block_zero _)
    sep_step -- return 0

/-- Executes one Rake merge (`role[p] = 2`, `u = partner[p]`) in `O(B0 + 1)` time:
creates binary merge node `z` in `outPar/outLeft/outRight/outBL/outBag`, updates `outNode[p] := z`,
and detaches `u` from `cLeft[p]`/`cRight[p]`. -/
wram_def rcApplyRakeOne (u3P zeroP : ℕ)
    (pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
     pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, p, u, z) {
  B3 := 3 * B0
  np := mem[pOutNode + p]
  nu := mem[pOutNode + u]
  mem[pOutPar + z] := capOut
  mem[pOutPar + np] := z
  mem[pOutPar + nu] := z
  mem[pOutLeft + z] := np
  mem[pOutRight + z] := nu
  ltp := mem[pTopBL + p]
  lbp := mem[pBotBL + p]
  ltu := mem[pTopBL + u]
  ptp := pTopBag + p * B0
  pbp := pBotBag + p * B0
  ptu := pTopBag + u * B0
  pDst := pOutBag + z * B3
  k := u3P(ptp, ltp, pbp, lbp, ptu, ltu, pTmp, pDst)
  _z0 := zeroP(pDst, k, B3)
  mem[pOutBL + z] := k
  mem[pOutNode + p] := z
  lp := mem[pCLeft + p]
  if lp == u {
    mem[pCLeft + p] := m
  }
  rp := mem[pCRight + p]
  if rp == u {
    mem[pCRight + p] := m
  }
  return 0
}

/-- Input bundle for `rcApplyRakeOneSpec`. -/
structure RcRakeOneIn where
  m : ℕ
  capOut : ℕ
  B0 : ℕ
  p : ℕ
  u : ℕ
  z : ℕ
  cLeft : List ℕ
  cRight : List ℕ
  outNode : List ℕ
  topBL : List ℕ
  botBL : List ℕ
  topBag : List ℕ
  botBag : List ℕ
  out : RcOutTD
  capTmp : ℕ

def rcApplyRakeOneSpec (ws : ℕ) : Spec RcRakeOneIn where
  pre := fun d args =>
    ⨆ (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ) (pTopBL : ℕ) (pBotBL : ℕ)
      (pTopBag : ℕ) (pBotBag : ℕ) (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ)
      (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ),
      let B3 := 3 * d.B0
      let np := d.outNode.getD d.p 0
      let nu := d.outNode.getD d.u 0
      let tp := (flatRow d.topBag d.B0 d.p).take (d.topBL.getD d.p 0)
      let bp := (flatRow d.botBag d.B0 d.p).take (d.botBL.getD d.p 0)
      let tu := (flatRow d.topBag d.B0 d.u).take (d.topBL.getD d.u 0)
      ⌜args = [pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp,
               d.m, d.capOut, d.B0, d.p, d.u, d.z] ∧
        d.p < d.m ∧ d.u < d.m ∧ d.p ≠ d.u ∧ d.z < d.capOut ∧
        np < d.capOut ∧ nu < d.capOut ∧
        d.cLeft.length = d.m ∧ d.cRight.length = d.m ∧ d.outNode.length = d.m ∧
        d.topBL.length = d.m ∧ d.botBL.length = d.m ∧
        d.topBag.length = d.m * d.B0 ∧ d.botBag.length = d.m * d.B0 ∧
        d.out.outPar.length = d.capOut ∧ d.out.outLeft.length = d.capOut ∧
        d.out.outRight.length = d.capOut ∧ d.out.outBL.length = d.capOut ∧
        d.out.outBag.length = d.capOut * B3 ∧
        d.topBL.getD d.p 0 ≤ d.B0 ∧ d.botBL.getD d.p 0 ≤ d.B0 ∧ d.topBL.getD d.u 0 ≤ d.B0 ∧
        tp.Pairwise (· < ·) ∧ bp.Pairwise (· < ·) ∧ tu.Pairwise (· < ·) ∧
        2 * d.B0 ≤ d.capTmp ∧
        d.m * d.B0 + d.capOut * B3 + d.capTmp + B3 + 64 < 2 ^ ws⌝ *
      Assn.list pCLeft d.cLeft * Assn.list pCRight d.cRight * Assn.list pOutNode d.outNode *
      Assn.list pTopBL d.topBL * Assn.list pBotBL d.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag d.botBag *
      Assn.list pOutPar d.out.outPar * Assn.list pOutLeft d.out.outLeft *
      Assn.list pOutRight d.out.outRight * Assn.list pOutBL d.out.outBL *
      Assn.list pOutBag d.out.outBag * Assn.block pTmp d.capTmp
  post := fun d args r =>
    ⨆ (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ) (pTopBL : ℕ) (pBotBL : ℕ)
      (pTopBag : ℕ) (pBotBag : ℕ) (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ)
      (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ),
      let res := rcApplyRakeOneModel d.m d.capOut d.B0 (3 * d.B0) d.p d.u d.z
        d.cLeft d.cRight d.outNode d.topBL d.botBL d.topBag d.botBag d.out
      ⌜args = [pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp,
               d.m, d.capOut, d.B0, d.p, d.u, d.z] ∧ r = 0⌝ *
      Assn.list pCLeft res.1 * Assn.list pCRight res.2.1 * Assn.list pOutNode res.2.2.1 *
      Assn.list pTopBL d.topBL * Assn.list pBotBL d.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag d.botBag *
      Assn.list pOutPar res.2.2.2.outPar * Assn.list pOutLeft res.2.2.2.outLeft *
      Assn.list pOutRight res.2.2.2.outRight * Assn.list pOutBL res.2.2.2.outBL *
      Assn.list pOutBag res.2.2.2.outBag * Assn.block pTmp d.capTmp

private lemma assn_list_take_drop (p : ℕ) (xs : List ℕ) (k : ℕ) (hk : k ≤ xs.length) :
    Assn.list p xs = Assn.list p (xs.take k) * Assn.list (p + k) (xs.drop k) := by
  conv_lhs => rw [← List.take_append_drop k xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hk]

set_option maxHeartbeats 500000 in
theorem rcApplyRakeOne_meets {ws : ℕ} {prog : Program} {f u3P zeroP : ℕ}
    {Tu3 : ℕ → ℕ → ℕ → ℕ} {Tzero : ℕ → ℕ}
    (hp : prog.procs[f]? = some (rcApplyRakeOne u3P zeroP))
    (hu3 : Meets ws prog u3P ((tdSortedUnion3Spec ws).withCost fun (as, bs, cs, _, _) _ =>
      Tu3 as.length bs.length cs.length))
    (hu3_mono : ∀ a₁ a₂ b₁ b₂ c₁ c₂, a₁ ≤ a₂ → b₁ ≤ b₂ → c₁ ≤ c₂ → Tu3 a₁ b₁ c₁ ≤ Tu3 a₂ b₂ c₂)
    (hzero : Meets ws prog zeroP ((rcZeroTailSpec ws).withCost fun (k, B3) _ => Tzero (B3 - k)))
    (hzero_mono : ∀ a b, a ≤ b → Tzero a ≤ Tzero b) :
    Meets ws prog f ((rcApplyRakeOneSpec ws).withCost fun d _ =>
      Tu3 d.B0 d.B0 d.B0 + Tzero (3 * d.B0) + 180) := by
  sep_enter d with hp_m hu_m hne hz hnp hnu hcl hcr hon htbl hbbl htbag hbbag hop hol hor hobl hobag
    htp_le hbp_le htu_le htp_pw hbp_pw htu_pw htmp hws
  sep_words
  wr_set B3 := 3 * d.B0
  wr_set np := d.outNode.getD d.p 0
  wr_set nu := d.outNode.getD d.u 0
  wr_set ltp := d.topBL.getD d.p 0
  wr_set lbp := d.botBL.getD d.p 0
  wr_set ltu := d.topBL.getD d.u 0
  wr_set tp := (flatRow d.topBag d.B0 d.p).take ltp
  wr_set bp := (flatRow d.botBag d.B0 d.p).take lbp
  wr_set tu := (flatRow d.topBag d.B0 d.u).take ltu
  wr_set bagZ := sortedUnion (sortedUnion tp bp) tu
  have hnp_get : d.outNode[d.p]'(by wr_omega) = np := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hnu_get : d.outNode[d.u]'(by wr_omega) = nu := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hltp_get : d.topBL[d.p]'(by wr_omega) = ltp := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hlbp_get : d.botBL[d.p]'(by wr_omega) = lbp := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hltu_get : d.topBL[d.u]'(by wr_omega) = ltu := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hcl_get : d.cLeft[d.p]'(by wr_omega) = d.cLeft.getD d.p d.m := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hcr_get : d.cRight[d.p]'(by wr_omega) = d.cRight.getD d.p d.m := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have htp_len : tp.length = ltp := by
    rw [List.length_take, flatRow_length htbag hp_m, Nat.min_eq_left htp_le]
  have hbp_len : bp.length = lbp := by
    rw [List.length_take, flatRow_length hbbag hp_m, Nat.min_eq_left hbp_le]
  have htu_len : tu.length = ltu := by
    rw [List.length_take, flatRow_length htbag hu_m, Nat.min_eq_left htu_le]
  have hbagZ_le : bagZ.length ≤ B3 := sortedUnion3_length_le_three_mul (by wr_omega) (by wr_omega) (by wr_omega)
  have hB3_ws : B3 < 2 ^ ws := by wr_omega
  have h3_ws : 3 < 2 ^ ws := by wr_omega
  have hm_pos : 0 < d.m := by wr_omega
  have hcap_pos : 0 < d.capOut := by wr_omega
  have hpon_p : pOutNode + d.p < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpon_u : pOutNode + d.u < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpop_z : pOutPar + d.z < 2 ^ ws := by have := hwords_8 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpop_np : pOutPar + np < 2 ^ ws := by have := hwords_8 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpop_nu : pOutPar + nu < 2 ^ ws := by have := hwords_8 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpol_z : pOutLeft + d.z < 2 ^ ws := by have := hwords_9 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpor_z : pOutRight + d.z < 2 ^ ws := by have := hwords_10 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpobl_z : pOutBL + d.z < 2 ^ ws := by have := hwords_11 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hptbl_p : pTopBL + d.p < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpbbl_p : pBotBL + d.p < 2 ^ ws := by have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hptbl_u : pTopBL + d.u < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpcl_p : pCLeft + d.p < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpcr_p : pCRight + d.p < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpB0_ws : d.p * d.B0 < 2 ^ ws := by have := Nat.mul_le_mul_right d.B0 (le_of_lt hp_m); wr_omega
  have huB0_ws : d.u * d.B0 < 2 ^ ws := by have := Nat.mul_le_mul_right d.B0 (le_of_lt hu_m); wr_omega
  have hzB3_ws : d.z * B3 < 2 ^ ws := by have := Nat.mul_le_mul_right B3 (le_of_lt hz); wr_omega
  have hptp_ws : pTopBag + d.p * d.B0 < 2 ^ ws := by
    by_cases h0 : d.B0 = 0
    · simp [h0]; exact hwords_18
    · have := hwords_6 (List.ne_nil_of_length_pos (by rw [htbag]; exact Nat.mul_pos hm_pos (by wr_omega)))
      have : d.p * d.B0 < d.m * d.B0 := Nat.mul_lt_mul_of_pos_right hp_m (by wr_omega); wr_omega
  have hpbp_ws : pBotBag + d.p * d.B0 < 2 ^ ws := by
    by_cases h0 : d.B0 = 0
    · simp [h0]; exact hwords_19
    · have := hwords_7 (List.ne_nil_of_length_pos (by rw [hbbag]; exact Nat.mul_pos hm_pos (by wr_omega)))
      have : d.p * d.B0 < d.m * d.B0 := Nat.mul_lt_mul_of_pos_right hp_m (by wr_omega); wr_omega
  have hptu_ws : pTopBag + d.u * d.B0 < 2 ^ ws := by
    by_cases h0 : d.B0 = 0
    · simp [h0]; exact hwords_18
    · have := hwords_6 (List.ne_nil_of_length_pos (by rw [htbag]; exact Nat.mul_pos hm_pos (by wr_omega)))
      have : d.u * d.B0 < d.m * d.B0 := Nat.mul_lt_mul_of_pos_right hu_m (by wr_omega); wr_omega
  have hpDst_ws : pOutBag + d.z * B3 < 2 ^ ws := by
    by_cases h0 : B3 = 0
    · simp [h0]; exact hwords_24
    · have := hwords_12 (List.ne_nil_of_length_pos (by rw [hobag]; exact Nat.mul_pos hcap_pos (by wr_omega)))
      have : d.z * B3 < d.capOut * B3 := Nat.mul_lt_mul_of_pos_right hz (by wr_omega); wr_omega
  sep_step -- B3 := 3 * B0
  have hB31 : B3_1 = B3 := hB3_1
  subst hB31
  sep_step -- np := mem[pOutNode + p]
  have hnp1 : np_1 = np := by rw [hnp_1, hnp_get]
  subst hnp1
  sep_step -- nu := mem[pOutNode + u]
  have hnu1 : nu_1 = nu := by rw [hnu_1, hnu_get]
  subst hnu1
  sep_step -- mem[pOutPar + z] := capOut
  sep_step -- mem[pOutPar + np] := z
  sep_step -- mem[pOutPar + nu] := z
  sep_step -- mem[pOutLeft + z] := np
  sep_step -- mem[pOutRight + z] := nu
  sep_step -- ltp := mem[pTopBL + p]
  have hltp1 : ltp_1 = ltp := by rw [hltp_1, hltp_get]
  subst hltp1
  sep_step -- lbp := mem[pBotBL + p]
  have hlbp1 : lbp_1 = lbp := by rw [hlbp_1, hlbp_get]
  subst hlbp1
  sep_step -- ltu := mem[pTopBL + u]
  have hltu1 : ltu_1 = ltu := by rw [hltu_1, hltu_get]
  subst hltu1
  sep_step -- ptp := pTopBag + p * B0
  try subst ptp
  sep_step -- pbp := pBotBag + p * B0
  try subst pbp
  sep_step -- ptu := pTopBag + u * B0
  try subst ptu
  sep_step -- pDst := pOutBag + z * B3
  try subst pDst
  obtain ⟨Ftop, hFtop⟩ := exists_frame_flat_two_rows pTopBag htbag hp_m hu_m hne
  sep_apply hFtop
  sep_apply (assn_list_take_drop (pTopBag + d.p * d.B0) (flatRow d.topBag d.B0 d.p) ltp
    (by rw [flatRow_length htbag hp_m]; exact htp_le))
  sep_apply (assn_list_take_drop (pTopBag + d.u * d.B0) (flatRow d.topBag d.B0 d.u) ltu
    (by rw [flatRow_length htbag hu_m]; exact htu_le))
  sep_apply (assn_flat_split_row pBotBag hbbag hp_m)
  sep_apply (assn_list_take_drop (pBotBag + d.p * d.B0) (flatRow d.botBag d.B0 d.p) lbp
    (by rw [flatRow_length hbbag hp_m]; exact hbp_le))
  sep_apply (assn_flat_split_row pOutBag hobag hz)
  sep_apply (Assn.list_le_block (a := pOutBag + d.z * B3) (flatRow_length hobag hz))
  have hTu3_le : (Tu3 tp.length bp.length tu.length : ℤ) ≤ Tu3 d.B0 d.B0 d.B0 :=
    Nat.cast_le.mpr (hu3_mono _ _ _ _ _ _ (by wr_omega) (by wr_omega) (by wr_omega))
  sep_step from (tp, bp, tu, d.capTmp, B3)
  have hk' : k = bagZ.length := hk
  subst hk'
  have hTzero_le : (Tzero (B3 - bagZ.length) : ℤ) ≤ Tzero B3 :=
    Nat.cast_le.mpr (hzero_mono _ _ (Nat.sub_le _ _))
  sep_step from (bagZ.length, B3)
  sep_apply (show Assn.list (pOutBag + d.z * B3) bagZ *
      Assn.list (pOutBag + d.z * B3 + bagZ.length) (List.replicate (B3 - bagZ.length) 0) =
    Assn.list (pOutBag + d.z * B3) (bagZ ++ List.replicate (B3 - bagZ.length) 0) from
    (Assn.list_append _ _ _).symm)
  have hbagZRow_len : (bagZ ++ List.replicate (B3 - bagZ.length) 0).length = B3 := by
    simp; wr_omega
  sep_apply (assn_flat_set_row pOutBag hobag hbagZRow_len hz).symm
  sep_apply (assn_list_take_drop (pBotBag + d.p * d.B0) (flatRow d.botBag d.B0 d.p) lbp
    (by rw [flatRow_length hbbag hp_m]; exact hbp_le)).symm
  sep_apply (assn_flat_split_row pBotBag hbbag hp_m).symm
  sep_apply (assn_list_take_drop (pTopBag + d.u * d.B0) (flatRow d.topBag d.B0 d.u) ltu
    (by rw [flatRow_length htbag hu_m]; exact htu_le)).symm
  sep_apply (assn_list_take_drop (pTopBag + d.p * d.B0) (flatRow d.topBag d.B0 d.p) ltp
    (by rw [flatRow_length htbag hp_m]; exact htp_le)).symm
  sep_apply hFtop.symm
  sep_step -- mem[pOutBL + z] := k
  sep_step -- mem[pOutNode + p] := z
  wr_set res := rcApplyRakeOneModel d.m d.capOut d.B0 B3 d.p d.u d.z
    d.cLeft d.cRight d.outNode d.topBL d.botBL d.topBag d.botBag d.out
  sep_apply (show Assn.list pOutNode (d.outNode.set d.p d.z) = Assn.list pOutNode res.2.2.1 from rfl)
  sep_apply (show Assn.list pOutPar (((d.out.outPar.set d.z d.capOut).set np d.z).set nu d.z) =
    Assn.list pOutPar res.2.2.2.outPar from rfl)
  sep_apply (show Assn.list pOutLeft (d.out.outLeft.set d.z np) =
    Assn.list pOutLeft res.2.2.2.outLeft from rfl)
  sep_apply (show Assn.list pOutRight (d.out.outRight.set d.z nu) =
    Assn.list pOutRight res.2.2.2.outRight from rfl)
  sep_apply (show Assn.list pOutBL (d.out.outBL.set d.z bagZ.length) =
    Assn.list pOutBL res.2.2.2.outBL from rfl)
  sep_apply (show Assn.list pOutBag (flatSetRow d.out.outBag B3 d.z (bagZ ++ List.replicate (B3 - bagZ.length) 0)) =
    Assn.list pOutBag res.2.2.2.outBag from rfl)
  sep_step -- lp := mem[pCLeft + p]
  have hlp' : lp = d.cLeft.getD d.p d.m := by rw [hlp, hcl_get]
  subst hlp'
  sep_step -- if lp == u
  · sep_step -- mem[pCLeft + p] := m
    sep_step -- rp := mem[pCRight + p]
    have hrp' : rp = d.cRight.getD d.p d.m := by rw [hrp, hcr_get]
    subst hrp'
    sep_step -- if rp == u
    · sep_step -- mem[pCRight + p] := m
      sep_apply (show Assn.list pCLeft (d.cLeft.set d.p d.m) = Assn.list pCLeft res.1 from by
        change Assn.list pCLeft _ = Assn.list pCLeft (if d.cLeft.getD d.p d.m = d.u then d.cLeft.set d.p d.m else d.cLeft)
        simp only [hcond, ↓reduceIte])
      sep_apply (show Assn.list pCRight (d.cRight.set d.p d.m) = Assn.list pCRight res.2.1 from by
        change Assn.list pCRight _ = Assn.list pCRight (if d.cRight.getD d.p d.m = d.u then d.cRight.set d.p d.m else d.cRight)
        simp only [hcond_1, ↓reduceIte])
      sep_step -- return 0
    · sep_step -- skip
      sep_apply (show Assn.list pCLeft (d.cLeft.set d.p d.m) = Assn.list pCLeft res.1 from by
        change Assn.list pCLeft _ = Assn.list pCLeft (if d.cLeft.getD d.p d.m = d.u then d.cLeft.set d.p d.m else d.cLeft)
        simp only [hcond, ↓reduceIte])
      sep_apply (show Assn.list pCRight d.cRight = Assn.list pCRight res.2.1 from by
        change Assn.list pCRight _ = Assn.list pCRight (if d.cRight.getD d.p d.m = d.u then d.cRight.set d.p d.m else d.cRight)
        simp only [hcond_1, ↓reduceIte])
      sep_step -- return 0
  · sep_step -- skip
    sep_step -- rp := mem[pCRight + p]
    have hrp' : rp = d.cRight.getD d.p d.m := by rw [hrp, hcr_get]
    subst hrp'
    sep_step -- if rp == u
    · sep_step -- mem[pCRight + p] := m
      sep_apply (show Assn.list pCLeft d.cLeft = Assn.list pCLeft res.1 from by
        change Assn.list pCLeft _ = Assn.list pCLeft (if d.cLeft.getD d.p d.m = d.u then d.cLeft.set d.p d.m else d.cLeft)
        simp only [hcond, ↓reduceIte])
      sep_apply (show Assn.list pCRight (d.cRight.set d.p d.m) = Assn.list pCRight res.2.1 from by
        change Assn.list pCRight _ = Assn.list pCRight (if d.cRight.getD d.p d.m = d.u then d.cRight.set d.p d.m else d.cRight)
        simp only [hcond_1, ↓reduceIte])
      sep_step -- return 0
    · sep_step -- skip
      sep_apply (show Assn.list pCLeft d.cLeft = Assn.list pCLeft res.1 from by
        change Assn.list pCLeft _ = Assn.list pCLeft (if d.cLeft.getD d.p d.m = d.u then d.cLeft.set d.p d.m else d.cLeft)
        simp only [hcond, ↓reduceIte])
      sep_apply (show Assn.list pCRight d.cRight = Assn.list pCRight res.2.1 from by
        change Assn.list pCRight _ = Assn.list pCRight (if d.cRight.getD d.p d.m = d.u then d.cRight.set d.p d.m else d.cRight)
        simp only [hcond_1, ↓reduceIte])
      sep_step -- return 0

/-- Executes one Compress merge (`role[u] = 3`, `v = partner[u]`) in `O(B0 + 1)` time:
creates binary merge node `z` in `outPar/outLeft/outRight/outBL/outBag`, copies `botBag[v]`
into `botBag[u]`, updates `outNode[u] := z`, and adopts `v`'s children into `u`. -/
wram_def rcApplyCompOne (u3P zeroP copyP : ℕ)
    (pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
     pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp, m, capOut, B0, u, v, z) {
  B3 := 3 * B0
  nu := mem[pOutNode + u]
  nv := mem[pOutNode + v]
  mem[pOutPar + z] := capOut
  mem[pOutPar + nu] := z
  mem[pOutPar + nv] := z
  mem[pOutLeft + z] := nu
  mem[pOutRight + z] := nv
  ltu := mem[pTopBL + u]
  ltv := mem[pTopBL + v]
  lbv := mem[pBotBL + v]
  ptu := pTopBag + u * B0
  ptv := pTopBag + v * B0
  pbv := pBotBag + v * B0
  pDst := pOutBag + z * B3
  k := u3P(ptu, ltu, ptv, ltv, pbv, lbv, pTmp, pDst)
  _z0 := zeroP(pDst, k, B3)
  mem[pOutBL + z] := k
  mem[pOutNode + u] := z
  mem[pBotBL + u] := lbv
  pbu := pBotBag + u * B0
  _c0 := copyP(pbv, pbu, B0)
  lv := mem[pCLeft + v]
  rv := mem[pCRight + v]
  mem[pCLeft + u] := lv
  mem[pCRight + u] := rv
  if lv < m {
    mem[pCPar + lv] := u
  }
  if rv < m {
    mem[pCPar + rv] := u
  }
  return 0
}

/-- Input bundle for `rcApplyCompOneSpec`. -/
structure RcCompOneIn where
  m : ℕ
  capOut : ℕ
  B0 : ℕ
  u : ℕ
  v : ℕ
  z : ℕ
  cPar : List ℕ
  cLeft : List ℕ
  cRight : List ℕ
  outNode : List ℕ
  topBL : List ℕ
  botBL : List ℕ
  topBag : List ℕ
  botBag : List ℕ
  out : RcOutTD
  capTmp : ℕ

def rcApplyCompOneSpec (ws : ℕ) : Spec RcCompOneIn where
  pre := fun d args =>
    ⨆ (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ) (pTopBL : ℕ) (pBotBL : ℕ)
      (pTopBag : ℕ) (pBotBag : ℕ) (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ)
      (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ),
      let B3 := 3 * d.B0
      let nu := d.outNode.getD d.u 0
      let nv := d.outNode.getD d.v 0
      let tu := (flatRow d.topBag d.B0 d.u).take (d.topBL.getD d.u 0)
      let tv := (flatRow d.topBag d.B0 d.v).take (d.topBL.getD d.v 0)
      let bv := (flatRow d.botBag d.B0 d.v).take (d.botBL.getD d.v 0)
      ⌜args = [pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp,
               d.m, d.capOut, d.B0, d.u, d.v, d.z] ∧
        d.u < d.m ∧ d.v < d.m ∧ d.u ≠ d.v ∧ d.z < d.capOut ∧
        nu < d.capOut ∧ nv < d.capOut ∧
        d.cPar.length = d.m ∧ d.cLeft.length = d.m ∧ d.cRight.length = d.m ∧
        d.outNode.length = d.m ∧ d.topBL.length = d.m ∧ d.botBL.length = d.m ∧
        d.topBag.length = d.m * d.B0 ∧ d.botBag.length = d.m * d.B0 ∧
        d.out.outPar.length = d.capOut ∧ d.out.outLeft.length = d.capOut ∧
        d.out.outRight.length = d.capOut ∧ d.out.outBL.length = d.capOut ∧
        d.out.outBag.length = d.capOut * B3 ∧
        d.topBL.getD d.u 0 ≤ d.B0 ∧ d.topBL.getD d.v 0 ≤ d.B0 ∧ d.botBL.getD d.v 0 ≤ d.B0 ∧
        tu.Pairwise (· < ·) ∧ tv.Pairwise (· < ·) ∧ bv.Pairwise (· < ·) ∧
        2 * d.B0 ≤ d.capTmp ∧
        d.m * d.B0 + d.capOut * B3 + d.capTmp + B3 + 64 < 2 ^ ws⌝ *
      Assn.list pCPar d.cPar * Assn.list pCLeft d.cLeft * Assn.list pCRight d.cRight *
      Assn.list pOutNode d.outNode * Assn.list pTopBL d.topBL * Assn.list pBotBL d.botBL *
      Assn.list pTopBag d.topBag * Assn.list pBotBag d.botBag *
      Assn.list pOutPar d.out.outPar * Assn.list pOutLeft d.out.outLeft *
      Assn.list pOutRight d.out.outRight * Assn.list pOutBL d.out.outBL *
      Assn.list pOutBag d.out.outBag * Assn.block pTmp d.capTmp
  post := fun d args r =>
    ⨆ (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (pOutNode : ℕ) (pTopBL : ℕ) (pBotBL : ℕ)
      (pTopBag : ℕ) (pBotBag : ℕ) (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ)
      (pOutBL : ℕ) (pOutBag : ℕ) (pTmp : ℕ),
      let res := rcApplyCompOneModel d.m d.capOut d.B0 (3 * d.B0) d.u d.v d.z
        d.cPar d.cLeft d.cRight d.outNode d.topBL d.botBL d.topBag d.botBag d.out
      ⌜args = [pCPar, pCLeft, pCRight, pOutNode, pTopBL, pBotBL, pTopBag, pBotBag,
               pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, pTmp,
               d.m, d.capOut, d.B0, d.u, d.v, d.z] ∧ r = 0⌝ *
      Assn.list pCPar res.1 * Assn.list pCLeft res.2.1 * Assn.list pCRight res.2.2.1 *
      Assn.list pOutNode res.2.2.2.1 * Assn.list pTopBL d.topBL * Assn.list pBotBL res.2.2.2.2.1 *
      Assn.list pTopBag d.topBag * Assn.list pBotBag res.2.2.2.2.2.1 *
      Assn.list pOutPar res.2.2.2.2.2.2.outPar * Assn.list pOutLeft res.2.2.2.2.2.2.outLeft *
      Assn.list pOutRight res.2.2.2.2.2.2.outRight * Assn.list pOutBL res.2.2.2.2.2.2.outBL *
      Assn.list pOutBag res.2.2.2.2.2.2.outBag * Assn.block pTmp d.capTmp

set_option maxHeartbeats 600000 in
theorem rcApplyCompOne_meets {ws : ℕ} {prog : Program} {f u3P zeroP copyP : ℕ}
    {Tu3 : ℕ → ℕ → ℕ → ℕ} {Tzero Tcopy : ℕ → ℕ}
    (hp : prog.procs[f]? = some (rcApplyCompOne u3P zeroP copyP))
    (hu3 : Meets ws prog u3P ((tdSortedUnion3Spec ws).withCost fun (as, bs, cs, _, _) _ =>
      Tu3 as.length bs.length cs.length))
    (hu3_mono : ∀ a₁ a₂ b₁ b₂ c₁ c₂, a₁ ≤ a₂ → b₁ ≤ b₂ → c₁ ≤ c₂ → Tu3 a₁ b₁ c₁ ≤ Tu3 a₂ b₂ c₂)
    (hzero : Meets ws prog zeroP ((rcZeroTailSpec ws).withCost fun (k, B3) _ => Tzero (B3 - k)))
    (hzero_mono : ∀ a b, a ≤ b → Tzero a ≤ Tzero b)
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Tcopy x.1.length)) :
    Meets ws prog f ((rcApplyCompOneSpec ws).withCost fun d _ =>
      Tu3 d.B0 d.B0 d.B0 + Tzero (3 * d.B0) + Tcopy d.B0 + 220) := by
  sep_enter d with hu_m hv_m hne hz hnu hnv hcp hcl hcr hon htbl hbbl htbag hbbag hop hol hor hobl hobag
    htu_le htv_le hbv_le htu_pw htv_pw hbv_pw htmp hws
  sep_words
  wr_set B3 := 3 * d.B0
  wr_set nu := d.outNode.getD d.u 0
  wr_set nv := d.outNode.getD d.v 0
  wr_set ltu := d.topBL.getD d.u 0
  wr_set ltv := d.topBL.getD d.v 0
  wr_set lbv := d.botBL.getD d.v 0
  wr_set tu := (flatRow d.topBag d.B0 d.u).take ltu
  wr_set tv := (flatRow d.topBag d.B0 d.v).take ltv
  wr_set bv := (flatRow d.botBag d.B0 d.v).take lbv
  wr_set bagZ := sortedUnion (sortedUnion tu tv) bv
  wr_set lv := d.cLeft.getD d.v d.m
  wr_set rv := d.cRight.getD d.v d.m
  have hnu_get : d.outNode[d.u]'(by wr_omega) = nu := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hnv_get : d.outNode[d.v]'(by wr_omega) = nv := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hltu_get : d.topBL[d.u]'(by wr_omega) = ltu := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hltv_get : d.topBL[d.v]'(by wr_omega) = ltv := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hlbv_get : d.botBL[d.v]'(by wr_omega) = lbv := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hlv_get : d.cLeft[d.v]'(by wr_omega) = lv := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hrv_get : d.cRight[d.v]'(by wr_omega) = rv := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have htu_len : tu.length = ltu := by rw [List.length_take, flatRow_length htbag hu_m, Nat.min_eq_left htu_le]
  have htv_len : tv.length = ltv := by rw [List.length_take, flatRow_length htbag hv_m, Nat.min_eq_left htv_le]
  have hbv_len : bv.length = lbv := by rw [List.length_take, flatRow_length hbbag hv_m, Nat.min_eq_left hbv_le]
  have hbagZ_le : bagZ.length ≤ B3 := sortedUnion3_length_le_three_mul (by wr_omega) (by wr_omega) (by wr_omega)
  have hB3_ws : B3 < 2 ^ ws := by wr_omega
  have h3_ws : 3 < 2 ^ ws := by wr_omega
  have hm_pos : 0 < d.m := by wr_omega
  have hcap_pos : 0 < d.capOut := by wr_omega
  have hpon_u : pOutNode + d.u < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpon_v : pOutNode + d.v < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpop_z : pOutPar + d.z < 2 ^ ws := by have := hwords_9 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpop_nu : pOutPar + nu < 2 ^ ws := by have := hwords_9 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpop_nv : pOutPar + nv < 2 ^ ws := by have := hwords_9 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpol_z : pOutLeft + d.z < 2 ^ ws := by have := hwords_10 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpor_z : pOutRight + d.z < 2 ^ ws := by have := hwords_11 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpobl_z : pOutBL + d.z < 2 ^ ws := by have := hwords_12 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hptbl_u : pTopBL + d.u < 2 ^ ws := by have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hptbl_v : pTopBL + d.v < 2 ^ ws := by have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpbbl_u : pBotBL + d.u < 2 ^ ws := by have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpbbl_v : pBotBL + d.v < 2 ^ ws := by have := hwords_6 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpcl_u : pCLeft + d.u < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpcl_v : pCLeft + d.v < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpcr_u : pCRight + d.u < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpcr_v : pCRight + d.v < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have huB0_ws : d.u * d.B0 < 2 ^ ws := by have := Nat.mul_le_mul_right d.B0 (le_of_lt hu_m); wr_omega
  have hvB0_ws : d.v * d.B0 < 2 ^ ws := by have := Nat.mul_le_mul_right d.B0 (le_of_lt hv_m); wr_omega
  have hzB3_ws : d.z * B3 < 2 ^ ws := by have := Nat.mul_le_mul_right B3 (le_of_lt hz); wr_omega
  have hptu_ws : pTopBag + d.u * d.B0 < 2 ^ ws := by
    by_cases h0 : d.B0 = 0
    · simp [h0]; exact hwords_20
    · have := hwords_7 (List.ne_nil_of_length_pos (by rw [htbag]; exact Nat.mul_pos hm_pos (by wr_omega)))
      have : d.u * d.B0 < d.m * d.B0 := Nat.mul_lt_mul_of_pos_right hu_m (by wr_omega); wr_omega
  have hptv_ws : pTopBag + d.v * d.B0 < 2 ^ ws := by
    by_cases h0 : d.B0 = 0
    · simp [h0]; exact hwords_20
    · have := hwords_7 (List.ne_nil_of_length_pos (by rw [htbag]; exact Nat.mul_pos hm_pos (by wr_omega)))
      have : d.v * d.B0 < d.m * d.B0 := Nat.mul_lt_mul_of_pos_right hv_m (by wr_omega); wr_omega
  have hpbu_ws : pBotBag + d.u * d.B0 < 2 ^ ws := by
    by_cases h0 : d.B0 = 0
    · simp [h0]; exact hwords_21
    · have := hwords_8 (List.ne_nil_of_length_pos (by rw [hbbag]; exact Nat.mul_pos hm_pos (by wr_omega)))
      have : d.u * d.B0 < d.m * d.B0 := Nat.mul_lt_mul_of_pos_right hu_m (by wr_omega); wr_omega
  have hpbv_ws : pBotBag + d.v * d.B0 < 2 ^ ws := by
    by_cases h0 : d.B0 = 0
    · simp [h0]; exact hwords_21
    · have := hwords_8 (List.ne_nil_of_length_pos (by rw [hbbag]; exact Nat.mul_pos hm_pos (by wr_omega)))
      have : d.v * d.B0 < d.m * d.B0 := Nat.mul_lt_mul_of_pos_right hv_m (by wr_omega); wr_omega
  have hpDst_ws : pOutBag + d.z * B3 < 2 ^ ws := by
    by_cases h0 : B3 = 0
    · simp [h0]; exact hwords_26
    · have := hwords_13 (List.ne_nil_of_length_pos (by rw [hobag]; exact Nat.mul_pos hcap_pos (by wr_omega)))
      have : d.z * B3 < d.capOut * B3 := Nat.mul_lt_mul_of_pos_right hz (by wr_omega); wr_omega
  sep_step -- B3 := 3 * B0
  have hB31 : B3_1 = B3 := hB3_1
  subst hB31
  sep_step -- nu := mem[pOutNode + u]
  have hnu1 : nu_1 = nu := by rw [hnu_1, hnu_get]
  subst hnu1
  sep_step -- nv := mem[pOutNode + v]
  have hnv1 : nv_1 = nv := by rw [hnv_1, hnv_get]
  subst hnv1
  sep_step -- mem[pOutPar + z] := capOut
  sep_step -- mem[pOutPar + nu] := z
  sep_step -- mem[pOutPar + nv] := z
  sep_step -- mem[pOutLeft + z] := nu
  sep_step -- mem[pOutRight + z] := nv
  sep_step -- ltu := mem[pTopBL + u]
  have hltu1 : ltu_1 = ltu := by rw [hltu_1, hltu_get]
  subst hltu1
  sep_step -- ltv := mem[pTopBL + v]
  have hltv1 : ltv_1 = ltv := by rw [hltv_1, hltv_get]
  subst hltv1
  sep_step -- lbv := mem[pBotBL + v]
  have hlbv1 : lbv_1 = lbv := by rw [hlbv_1, hlbv_get]
  subst hlbv1
  sep_step -- ptu := pTopBag + u * B0
  try subst ptu
  sep_step -- ptv := pTopBag + v * B0
  try subst ptv
  sep_step -- pbv := pBotBag + v * B0
  try subst pbv
  sep_step -- pDst := pOutBag + z * B3
  try subst pDst
  obtain ⟨Ftop, hFtop⟩ := exists_frame_flat_two_rows pTopBag htbag hu_m hv_m hne
  obtain ⟨Fbot, hFbot_in, hFbot_out⟩ := exists_frame_flat_two_rows_rw pBotBag hbbag hu_m hv_m hne
  sep_apply hFtop
  sep_apply (assn_list_take_drop (pTopBag + d.u * d.B0) (flatRow d.topBag d.B0 d.u) ltu
    (by rw [flatRow_length htbag hu_m]; exact htu_le))
  sep_apply (assn_list_take_drop (pTopBag + d.v * d.B0) (flatRow d.topBag d.B0 d.v) ltv
    (by rw [flatRow_length htbag hv_m]; exact htv_le))
  sep_apply hFbot_in
  sep_apply (assn_list_take_drop (pBotBag + d.v * d.B0) (flatRow d.botBag d.B0 d.v) lbv
    (by rw [flatRow_length hbbag hv_m]; exact hbv_le))
  sep_apply (assn_flat_split_row pOutBag hobag hz)
  sep_apply (Assn.list_le_block (a := pOutBag + d.z * B3) (flatRow_length hobag hz))
  have hTu3_le : (Tu3 tu.length tv.length bv.length : ℤ) ≤ Tu3 d.B0 d.B0 d.B0 :=
    Nat.cast_le.mpr (hu3_mono _ _ _ _ _ _ (by wr_omega) (by wr_omega) (by wr_omega))
  sep_step from (tu, tv, bv, d.capTmp, B3)
  have hk' : k = bagZ.length := hk
  subst hk'
  have hTzero_le : (Tzero (B3 - bagZ.length) : ℤ) ≤ Tzero B3 :=
    Nat.cast_le.mpr (hzero_mono _ _ (Nat.sub_le _ _))
  sep_step from (bagZ.length, B3)
  sep_apply (show Assn.list (pOutBag + d.z * B3) bagZ *
      Assn.list (pOutBag + d.z * B3 + bagZ.length) (List.replicate (B3 - bagZ.length) 0) =
    Assn.list (pOutBag + d.z * B3) (bagZ ++ List.replicate (B3 - bagZ.length) 0) from
    (Assn.list_append _ _ _).symm)
  have hbagZRow_len : (bagZ ++ List.replicate (B3 - bagZ.length) 0).length = B3 := by
    simp; wr_omega
  sep_apply (assn_flat_set_row pOutBag hobag hbagZRow_len hz).symm
  sep_apply (assn_list_take_drop (pBotBag + d.v * d.B0) (flatRow d.botBag d.B0 d.v) lbv
    (by rw [flatRow_length hbbag hv_m]; exact hbv_le)).symm
  sep_apply (assn_list_take_drop (pTopBag + d.v * d.B0) (flatRow d.topBag d.B0 d.v) ltv
    (by rw [flatRow_length htbag hv_m]; exact htv_le)).symm
  sep_apply (assn_list_take_drop (pTopBag + d.u * d.B0) (flatRow d.topBag d.B0 d.u) ltu
    (by rw [flatRow_length htbag hu_m]; exact htu_le)).symm
  sep_apply hFtop.symm
  sep_step -- mem[pOutBL + z] := k
  sep_step -- mem[pOutNode + u] := z
  sep_step -- mem[pBotBL + u] := lbv
  sep_step -- pbu := pBotBag + u * B0
  try subst pbu
  have hlen_bv : (flatRow d.botBag d.B0 d.v).length = d.B0 := flatRow_length hbbag hv_m
  have hlen_bu : (flatRow d.botBag d.B0 d.u).length = d.B0 := flatRow_length hbbag hu_m
  sep_step from (flatRow d.botBag d.B0 d.v, flatRow d.botBag d.B0 d.u)
  have hTcopy_eq : Tcopy (flatRow d.botBag d.B0 d.v).length = Tcopy d.B0 := congrArg Tcopy hlen_bv
  sep_apply (hFbot_out (flatRow d.botBag d.B0 d.v) hlen_bv).symm
  sep_step -- lv := mem[pCLeft + v]
  have hlv1 : lv_1 = lv := by rw [hlv_1, hlv_get]
  subst hlv1
  sep_step -- rv := mem[pCRight + v]
  have hrv1 : rv_1 = rv := by rw [hrv_1, hrv_get]
  subst hrv1
  sep_step -- mem[pCLeft + u] := lv
  sep_step -- mem[pCRight + u] := rv
  wr_set res := rcApplyCompOneModel d.m d.capOut d.B0 B3 d.u d.v d.z
    d.cPar d.cLeft d.cRight d.outNode d.topBL d.botBL d.topBag d.botBag d.out
  sep_apply (show Assn.list pCLeft (d.cLeft.set d.u lv) = Assn.list pCLeft res.2.1 from rfl)
  sep_apply (show Assn.list pCRight (d.cRight.set d.u rv) = Assn.list pCRight res.2.2.1 from rfl)
  sep_apply (show Assn.list pOutNode (d.outNode.set d.u d.z) = Assn.list pOutNode res.2.2.2.1 from rfl)
  sep_apply (show Assn.list pBotBL (d.botBL.set d.u lbv) = Assn.list pBotBL res.2.2.2.2.1 from rfl)
  sep_apply (show Assn.list pBotBag (flatSetRow d.botBag d.B0 d.u (flatRow d.botBag d.B0 d.v)) =
    Assn.list pBotBag res.2.2.2.2.2.1 from rfl)
  sep_apply (show Assn.list pOutPar (((d.out.outPar.set d.z d.capOut).set nu d.z).set nv d.z) =
    Assn.list pOutPar res.2.2.2.2.2.2.outPar from rfl)
  sep_apply (show Assn.list pOutLeft (d.out.outLeft.set d.z nu) =
    Assn.list pOutLeft res.2.2.2.2.2.2.outLeft from rfl)
  sep_apply (show Assn.list pOutRight (d.out.outRight.set d.z nv) =
    Assn.list pOutRight res.2.2.2.2.2.2.outRight from rfl)
  sep_apply (show Assn.list pOutBL (d.out.outBL.set d.z bagZ.length) =
    Assn.list pOutBL res.2.2.2.2.2.2.outBL from rfl)
  sep_apply (show Assn.list pOutBag (flatSetRow d.out.outBag B3 d.z (bagZ ++ List.replicate (B3 - bagZ.length) 0)) =
    Assn.list pOutBag res.2.2.2.2.2.2.outBag from rfl)
  sep_step -- if lv < m
  · have hpcp_lv : pCPar + lv < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    sep_step -- mem[pCPar + lv] := u
    sep_step -- if rv < m
    · have hpcp_rv : pCPar + rv < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      sep_step -- mem[pCPar + rv] := u
      sep_apply (show Assn.list pCPar ((d.cPar.set lv d.u).set rv d.u) = Assn.list pCPar res.1 from by
        change Assn.list pCPar _ = Assn.list pCPar (if rv < d.m then (if lv < d.m then d.cPar.set lv d.u else d.cPar).set rv d.u
          else (if lv < d.m then d.cPar.set lv d.u else d.cPar))
        simp only [hcond, hcond_1, ↓reduceIte])
      sep_step -- return 0
    · sep_step -- skip
      sep_apply (show Assn.list pCPar (d.cPar.set lv d.u) = Assn.list pCPar res.1 from by
        change Assn.list pCPar _ = Assn.list pCPar (if rv < d.m then (if lv < d.m then d.cPar.set lv d.u else d.cPar).set rv d.u
          else (if lv < d.m then d.cPar.set lv d.u else d.cPar))
        simp only [hcond, show ¬ rv < d.m by wr_omega, ↓reduceIte])
      sep_step -- return 0
  · sep_step -- skip
    sep_step -- if rv < m
    · have hpcp_rv : pCPar + rv < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      sep_step -- mem[pCPar + rv] := u
      sep_apply (show Assn.list pCPar (d.cPar.set rv d.u) = Assn.list pCPar res.1 from by
        change Assn.list pCPar _ = Assn.list pCPar (if rv < d.m then (if lv < d.m then d.cPar.set lv d.u else d.cPar).set rv d.u
          else (if lv < d.m then d.cPar.set lv d.u else d.cPar))
        simp only [show ¬ lv < d.m by wr_omega, hcond_1, ↓reduceIte])
      sep_step -- return 0
    · sep_step -- skip
      sep_apply (show Assn.list pCPar d.cPar = Assn.list pCPar res.1 from by
        change Assn.list pCPar _ = Assn.list pCPar (if rv < d.m then (if lv < d.m then d.cPar.set lv d.u else d.cPar).set rv d.u
          else (if lv < d.m then d.cPar.set lv d.u else d.cPar))
        simp only [show ¬ lv < d.m by wr_omega, show ¬ rv < d.m by wr_omega, ↓reduceIte])
      sep_step -- return 0

/-- Compacts surviving clusters (`role[u] ∈ {0, 2, 3}`) from `pAct[0..alive)` into `pActNext`,
resetting `role[u] := 0` and `partner[u] := m` for all `u ∈ active[0..alive)`, and returns
`newAlive` (`O(alive + 1)`). -/
wram_def rcCompactActive (pAct, alive, m, pRole, pPartner, pActNext) {
  out := 0
  i := 0
  while i < alive {
    u := mem[pAct + i]
    r := mem[pRole + u]
    if (r == 0) + (r == 2) + (r == 3) {
      mem[pActNext + out] := u
      out := out + 1
    }
    mem[pRole + u] := 0
    mem[pPartner + u] := m
    i := i + 1
  }
  return out
}

structure RcCompactIn where
  m : ℕ
  alive : ℕ
  active : List ℕ
  role0 : List ℕ
  partner0 : List ℕ
  capNext : ℕ

def rcCompactActiveSpec (ws : ℕ) : Spec RcCompactIn where
  pre := fun d args =>
    ⨆ (pAct : ℕ) (pRole : ℕ) (pPartner : ℕ) (pActNext : ℕ),
      ⌜args = [pAct, d.alive, d.m, pRole, pPartner, pActNext] ∧
        d.alive ≤ d.active.length ∧ d.alive ≤ d.capNext ∧
        d.role0.length = d.m ∧ d.partner0.length = d.m ∧
        (∀ i < d.alive, d.active.getD i d.m < d.m) ∧
        d.m + d.capNext + 32 < 2 ^ ws⌝ *
      Assn.list pAct d.active * Assn.list pRole d.role0 * Assn.list pPartner d.partner0 *
      Assn.block pActNext d.capNext
  post := fun d args newAlive =>
    ⨆ (pAct : ℕ) (pRole : ℕ) (pPartner : ℕ) (pActNext : ℕ),
      let res := rcCompactStep d.m d.active d.role0 d.partner0 d.alive
      ⌜args = [pAct, d.alive, d.m, pRole, pPartner, pActNext] ∧ newAlive = res.1.length⌝ *
      Assn.list pAct d.active * Assn.list pRole res.2.1 * Assn.list pPartner res.2.2 *
      Assn.list pActNext res.1 * Assn.block (pActNext + res.1.length) (d.capNext - res.1.length)

theorem rcCompactActive_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some rcCompactActive) :
    Meets ws prog f ((rcCompactActiveSpec ws).withCost fun d _ => 80 * d.alive + 40) := by
  sep_enter d with halive hcapN hrl hpl hact hws
  sep_apply (show Assn.block pActNext d.capNext =
    ⨆ initA : List ℕ, ⌜initA.length = d.capNext⌝ * Assn.list pActNext initA from rfl)
  sep_words
  have hcapN_end : 0 < d.capNext → pActNext + d.capNext ≤ 2 ^ ws := fun hpos => by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pActNext) h)
  sep_apply (show Assn.block pActNext d.capNext =
    Assn.list pActNext (rcCompactStep d.m d.active d.role0 d.partner0 0).1 *
    Assn.block (pActNext + (rcCompactStep d.m d.active d.role0 d.partner0 0).1.length)
      (d.capNext - (rcCompactStep d.m d.active d.role0 d.partner0 0).1.length) from by simp [rcCompactStep])
  sep_step -- out := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ =>
    (⟨[pAct, d.alive, d.m, pRole, pPartner, pActNext,
        (rcCompactStep d.m d.active d.role0 d.partner0 st.1).1.length, st.1, st.2.1, st.2.2],
      st.1 ≤ d.alive,
      80 * (d.alive - st.1) + 12,
      [Assn.list pAct d.active,
       Assn.list pRole (rcCompactStep d.m d.active d.role0 d.partner0 st.1).2.1,
       Assn.list pPartner (rcCompactStep d.m d.active d.role0 d.partner0 st.1).2.2,
       Assn.list pActNext (rcCompactStep d.m d.active d.role0 d.partner0 st.1).1,
       Assn.block (pActNext + (rcCompactStep d.m d.active d.role0 d.partner0 st.1).1.length)
         (d.capNext - (rcCompactStep d.m d.active d.role0 d.partner0 st.1).1.length)]⟩ : SInv))
    (fun st => d.alive - st.1)
    from (0, 0, 0)
    with ⟨i, u0, r0⟩
  · have hi_lt : i < d.alive := by wr_omega
    have hi_act : i < d.active.length := by wr_omega
    wr_set cur := rcCompactStep d.m d.active d.role0 d.partner0 i
    obtain ⟨hacc_le, hrc_len, hpc_len⟩ := rcCompactStep_lengths d.m d.active d.role0 d.partner0 hrl hpl i
    have hacc_le' : cur.1.length ≤ i := hacc_le
    have hrc_len' : cur.2.1.length = d.m := hrc_len
    have hpc_len' : cur.2.2.length = d.m := hpc_len
    wr_set u := d.active.getD i d.m
    have hu_get : d.active[i]'hi_act = u := (List.getD_eq_getElem _ _ hi_act).symm
    have hu_lt : u < d.m := hact i hi_lt
    wr_set r := cur.2.1.getD u 0
    have hr_get : cur.2.1[u]'(by wr_omega) = r := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hpA_i : pAct + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpR_u : pRole + u < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpP_u : pPartner + u < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    have hsum1_ws : (if r = 0 then 1 else 0) + (if r = 2 then 1 else 0) < 2 ^ ws := by split_ifs <;> wr_omega
    have hsum2_ws : (if r = 0 then 1 else 0) + (if r = 2 then 1 else 0) + (if r = 3 then 1 else 0) < 2 ^ ws := by
      split_ifs <;> wr_omega
    sep_step -- u := mem[pAct + i]
    have hu1 : u_1 = u := by rw [hu_1, hu_get]
    subst hu1
    sep_step -- r := mem[pRole + u]
    have hr1 : r_1 = r := by rw [hr_1, hr_get]
    subst hr1
    sep_step -- if (r == 0) + (r == 2) + (r == 3)
    · have hkeep : r = 0 ∨ r = 2 ∨ r = 3 := by
        by_contra hnot; push Not at hnot
        rcases hnot with ⟨h0, h2, h3⟩
        simp [h0, h2, h3] at hcond_1
      have hpAN_o : pActNext + cur.1.length < 2 ^ ws := by have := hcapN_end (by wr_omega); wr_omega
      have ho1_ws : cur.1.length + 1 < 2 ^ ws := by wr_omega
      sep_step -- seq_assoc
      sep_apply (block_pop_one_sb (pActNext + cur.1.length) (d.capNext - cur.1.length) (by wr_omega))
      sep_step -- mem[pActNext + out] := u
      sep_apply (show Assn.list pActNext cur.1 * Assn.list (pActNext + cur.1.length) [u] =
        Assn.list pActNext (cur.1 ++ [u]) from (Assn.list_append _ _ _).symm)
      sep_apply (show Assn.block (pActNext + cur.1.length + 1) (d.capNext - cur.1.length - 1) =
        Assn.block (pActNext + (cur.1 ++ [u]).length) (d.capNext - (cur.1 ++ [u]).length) from by
        simp [Nat.add_assoc, Nat.sub_sub])
      sep_step -- out := out + 1
      sep_step -- mem[pRole + u] := 0
      sep_step -- mem[pPartner + u] := m
      have hnxt : rcCompactStep d.m d.active d.role0 d.partner0 (i + 1) =
          (cur.1 ++ [u], cur.2.1.set u 0, cur.2.2.set u d.m) := by
        dsimp only [rcCompactStep]; simp only [cur, u, r, hkeep, ↓reduceIte]
      sep_apply (show Assn.list pRole (cur.2.1.set u 0) =
        Assn.list pRole (rcCompactStep d.m d.active d.role0 d.partner0 (i + 1)).2.1 from by rw [hnxt])
      sep_apply (show Assn.list pPartner (cur.2.2.set u d.m) =
        Assn.list pPartner (rcCompactStep d.m d.active d.role0 d.partner0 (i + 1)).2.2 from by rw [hnxt])
      sep_apply (show Assn.list pActNext (cur.1 ++ [u]) =
        Assn.list pActNext (rcCompactStep d.m d.active d.role0 d.partner0 (i + 1)).1 from by rw [hnxt])
      sep_apply (show Assn.block (pActNext + (cur.1 ++ [u]).length) (d.capNext - (cur.1 ++ [u]).length) =
        Assn.block (pActNext + (rcCompactStep d.m d.active d.role0 d.partner0 (i + 1)).1.length)
          (d.capNext - (rcCompactStep d.m d.active d.role0 d.partner0 (i + 1)).1.length) from by rw [hnxt])
      have hout_eq : cur.1.length + 1 = (rcCompactStep d.m d.active d.role0 d.partner0 (i + 1)).1.length := by
        rw [hnxt]; simp
      sep_step -- i := i + 1
    · have hdrop : ¬ (r = 0 ∨ r = 2 ∨ r = 3) := by
        rintro (h | h | h) <;> simp [h] at hcond_1
      sep_step -- skip
      sep_step -- mem[pRole + u] := 0
      sep_step -- mem[pPartner + u] := m
      have hnxt : rcCompactStep d.m d.active d.role0 d.partner0 (i + 1) =
          (cur.1, cur.2.1.set u 0, cur.2.2.set u d.m) := by
        dsimp only [rcCompactStep]; simp only [cur, u, r, hdrop, ↓reduceIte]
      sep_apply (show Assn.list pRole (cur.2.1.set u 0) =
        Assn.list pRole (rcCompactStep d.m d.active d.role0 d.partner0 (i + 1)).2.1 from by rw [hnxt])
      sep_apply (show Assn.list pPartner (cur.2.2.set u d.m) =
        Assn.list pPartner (rcCompactStep d.m d.active d.role0 d.partner0 (i + 1)).2.2 from by rw [hnxt])
      sep_apply (show Assn.list pActNext cur.1 =
        Assn.list pActNext (rcCompactStep d.m d.active d.role0 d.partner0 (i + 1)).1 from by rw [hnxt])
      sep_apply (show Assn.block (pActNext + cur.1.length) (d.capNext - cur.1.length) =
        Assn.block (pActNext + (rcCompactStep d.m d.active d.role0 d.partner0 (i + 1)).1.length)
          (d.capNext - (rcCompactStep d.m d.active d.role0 d.partner0 (i + 1)).1.length) from by rw [hnxt])
      have hout_eq : cur.1.length = (rcCompactStep d.m d.active d.role0 d.partner0 (i + 1)).1.length := by
        rw [hnxt]
      sep_step -- i := i + 1
  · have hi_eq : i = d.alive := by wr_omega
    subst hi_eq
    sep_step -- return out

/-- Complete deterministic Word-RAM module for `[BH98, Lemma 2.2]` (`shallowTDMod`). -/
def shallowTDMod : Module String :=
  ⟨[
    ("tdSortedUnion2", fun _ => tdSortedUnion2),
    ("tdSortedUnion3", fun i => tdSortedUnion3 (i "tdSortedUnion2")),
    ("rcUniqueChild", fun _ => rcUniqueChild),
    ("rcPassRake", fun _ => rcPassRake),
    ("rcPassCompress", fun i => rcPassCompress (i "rcUniqueChild")),
    ("rcZeroTail", fun _ => rcZeroTail),
    ("rcApplyRakeOne", fun i => rcApplyRakeOne (i "tdSortedUnion3") (i "rcZeroTail")),
    ("rcApplyCompOne", fun i => rcApplyCompOne (i "tdSortedUnion3") (i "rcZeroTail") (i "copy")),
    ("rcCompactActive", fun _ => rcCompactActive)
  ]⟩

theorem shallowTDMod_noRand : shallowTDMod.NoRand := by
  wram_no_rand

end WramShallowBuildProcs

end MinorDecomp.Dyn

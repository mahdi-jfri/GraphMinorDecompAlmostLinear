module

public import MinorDecomp.Wall.Lemma131AlgoOut
public import MinorDecomp.Wall.Lemma131AlgoBound
public import MinorDecomp.Wall.Lemma131AlgoConst
public import MinorDecomp.Wall.Lemma131Read
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The entry of the program of Lemma 13.1

The entry of the program of Lemma 13.1 (`lem:wall-state`, Section 13) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026) takes the arguments of `lemma131Spec`: `p`, `σ`, the words of `G` and
of the wall, and the free memory at `hp`. The procedure `c1eMain` runs four steps, one after the
other in the free memory after `hp + 2`:

1. it writes the six numbers that the top takes (`c1eConsts`): the height `Q`, and the numbers
   `t`, `step`, `j₀`, `k` and `l` of Claim 13.A;
2. it reads the wall words into the nine arrays of the top (`c1rRead`);
3. it runs the top (`l131TopSpecB`);
4. it runs the last steps (`c1eOut`), which write the output words and their pointer and length at
   `hp`.

The time and memory are `c (p, σ) · (n + |G| + |wall| + 1)` for `c = c1eC C_disk T_D`. The bound
of each step by this budget is `c1e_budget`: the top uses `lemma131Budget`, which is linear in
`n + m + 1` (`lemma131Budget_le`), and the last steps read outputs of the top that are not longer
than this budget (`L131TopLens`), so they use at most `c1eOutB σ p B` (`c1eOut_le`).

This file proves the spec `c1eMainSpec`, which is `lemma131Spec` with the cells between `hp + 2`
and the output thrown away. The file `Lemma131AlgoEntry.lean` takes them back. The main result is
`c1eMain_meets`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep GraphMinor

@[expose] public section

/-- The entry of the program of Lemma 13.1. -/
wram_def c1eMain (constsP readP topP outP : ℕ) (p, σ, g, gLen, wP, wLen, hp) {
  n := mem[g + 0]
  H := mem[wP + 0]
  L1 := mem[wP + 1]
  c := hp + 2
  b := constsP(p, σ, c)
  q := mem[hp + 2]
  t := mem[hp + 3]
  st := mem[hp + 4]
  j := mem[hp + 5]
  k := mem[hp + 6]
  l := mem[hp + 7]
  e := readP(wP, n, H, L1, b)
  oh := mem[b + 0]
  vh := mem[b + 1]
  ov := mem[b + 2]
  vv := mem[b + 3]
  ohe := mem[b + 4]
  hE := mem[b + 5]
  ove := mem[b + 6]
  vE := mem[b + 7]
  bt := mem[b + 8]
  f := topP(g, p, σ, H, q, t, st, j, k, l, oh, vh, ov, vv, ohe, hE, ove, vE, bt, e)
  r := outP(σ, e, f, hp)
  return r
}

/-- A bound on the memory and the time of `c1eOut` when the outputs of the top have at most `B`
words each. -/
def c1eOutB (σ p B : ℕ) : ℕ := 1000000 * ((σ + 1) * (B + 1)) + 100 * (p * p)

/-- The constant of the time and memory of the program of Lemma 13.1, for the constant `C_disk`
of Claim 13.A and the time `T_D` of the evaluator of the six numbers. -/
def c1eC (C_disk : ℕ) (T_D : ℕ → ℕ) (x : ℕ × ℕ) : ℕ :=
  c1eConstCost T_D x.1 x.2 + 10000 + lemma131Const C_disk x.1 x.2 +
    1000000 * ((x.2 + 1) * (lemma131Const C_disk x.1 x.2 + 2)) + 100 * (x.1 * x.1)

/-- `lemma131Spec` with the cells between `hp + 2` and the output thrown away. -/
def c1eMainSpec (w : ℕ) (c : ℕ × ℕ → ℕ) : Spec Lemma131Idx where
  pre := (MinorDecomp.lemma131Spec w c).pre
  post := fun idx args v => ⨆ (gPtr : ℕ) (wPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [idx.p, idx.σ, gPtr, idx.G.encode.length, wPtr, idx.wallEnc.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length = v ∧ v ≤ hp + lemma131Cost c idx ∧
      IsLemma131Answer idx.G idx.p idx.σ idx.W out⌝ *
    Assn.list gPtr idx.G.encode * Assn.list wPtr idx.wallEnc * Assn.list hp [outPtr, out.length] *
    Assn.list outPtr out * Assn.free v idx.rem * Assn.gc

end

/-- `p choose 2` is at most `p * p`. -/
private lemma c1e_choose_le (p : ℕ) : p.choose 2 ≤ p * p := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- **The memory and the time of `c1eOut` are at most `c1eOutB σ p B`** when the outputs of the
top have at most `B` words each. -/
public theorem c1eOut_le (y : C1eOutIn) {B : ℕ} (hL : L131TopLens y.r B) :
    c1eOutSpace y ≤ c1eOutB y.x.σ y.x.p B ∧ c1eOutCost y ≤ c1eOutB y.x.σ y.x.p B := by
  obtain ⟨hR, hG, hS, hW, hV, hE, hC, hP⟩ := hL
  have hz := (y.r.hzCnt).trans (c1e_choose_le y.x.p)
  have hlen : y.cylLen ≤ 4 * B := by unfold C1eOutIn.cylLen; wr_omega
  have h1 : (y.x.σ + 1) * (y.cylLen + 1) ≤ 4 * ((y.x.σ + 1) * (B + 1)) := by
    calc (y.x.σ + 1) * (y.cylLen + 1) ≤ (y.x.σ + 1) * (4 * (B + 1)) :=
          Nat.mul_le_mul_left _ (by wr_omega)
      _ = 4 * ((y.x.σ + 1) * (B + 1)) := by ring
  have h2 : B + 1 ≤ (y.x.σ + 1) * (B + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have e1 : 200 * (y.x.σ + 1) * (y.cylLen + 1) = 200 * ((y.x.σ + 1) * (y.cylLen + 1)) := by
    ring
  have e2 : 100000 * (y.x.σ + 1) * (y.cylLen + 1) =
      100000 * ((y.x.σ + 1) * (y.cylLen + 1)) := by ring
  simp only [c1eOutSpace, c1eOutCost, c1eOutWords, c1eOutColl, c1eOutCyl, c1eOutB,
    l131CollapseSpace, l131CollapseCost, l131CollapseInLen, C1eOutIn.coll]
  wr_omega

/-- **The budget of the program of Lemma 13.1.** The four steps and the calls fit in
`c1eC C_disk T_D (p, σ) · N`, for `N = n + |G| + |wall| + 1`. Here `Kc` is the time of the six
numbers, `K1` the constant of `lemma131Budget_le`, and `B ≤ K1 · (n + m + 1)` the budget of the
top. -/
public theorem c1e_budget (Kc K1 B σ p n m L Ge : ℕ) (hB : B ≤ K1 * (n + m + 1)) (hm : m ≤ Ge) :
    1000 + Kc + (600 * (n + m + L) + 2000) + B + c1eOutB σ p B ≤
      (Kc + 10000 + K1 + 1000000 * ((σ + 1) * (K1 + 2)) + 100 * (p * p)) *
        (n + Ge + L + 1) := by
  wr_set N := n + Ge + L + 1 with hN
  have h1 : Kc ≤ Kc * N := Nat.le_mul_of_pos_right _ (by wr_omega)
  have h2 : B ≤ K1 * N := hB.trans (Nat.mul_le_mul_left _ (by wr_omega))
  have h3 : (σ + 1) * (B + 1) ≤ (σ + 1) * (K1 + 2) * N := by
    have e : (K1 + 2) * N = K1 * N + 2 * N := by ring
    calc (σ + 1) * (B + 1) ≤ (σ + 1) * ((K1 + 2) * N) := Nat.mul_le_mul_left _ (by wr_omega)
      _ = (σ + 1) * (K1 + 2) * N := by ring
  have h4 : p * p ≤ p * p * N := Nat.le_mul_of_pos_right _ (by wr_omega)
  have e : (Kc + 10000 + K1 + 1000000 * ((σ + 1) * (K1 + 2)) + 100 * (p * p)) * N =
      Kc * N + 10000 * N + K1 * N + 1000000 * ((σ + 1) * (K1 + 2) * N) +
        100 * (p * p * N) := by ring
  rw [e]
  unfold c1eOutB
  wr_omega

/-- `c1eC C_disk T_D` is computable when `T_D` is. -/
public theorem c1eC_computable (C_disk : ℕ) {T_D : ℕ → ℕ} (hT : Computable T_D) :
    Computable (c1eC C_disk T_D) := by
  have hadd : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g →
      Computable fun x => f x + g x :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g →
      Computable fun x => f x * g x :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have hK := c1eConstCost_computable hT
  have hK1 := lemma131Const_computable C_disk
  have hc : ∀ k : ℕ, Computable fun _ : ℕ × ℕ => k := fun k => Computable.const k
  have h1 : Computable fun x : ℕ × ℕ => x.1 := Computable.fst
  have h2 : Computable fun x : ℕ × ℕ => x.2 := Computable.snd
  exact hadd (hadd (hadd (hadd hK (hc 10000)) hK1)
    (hmul (hc 1000000) (hmul (hadd h2 (hc 1)) (hadd hK1 (hc 2)))))
    (hmul (hc 100) (hmul h1 h1))

/-- The wall arrays hold no debt, so they can be dropped at the end. -/
private theorem c1e_noDebt_wall (x : L131TopInput) : Assn.NoDebt x.wallAssn :=
  (((((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul
    ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _))).mul
    ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _))).mul
    ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _))).mul (Assn.noDebt_list _ _)

private instance {x : L131TopInput} : Affine x.wallAssn := ⟨c1e_noDebt_wall x⟩

/-- The wall arrays as the wall of the input of the top. -/
private lemma c1e_wallAssn_mk (G : Graph) (hG : G.IsValid) (p : ℕ) (hp5 : 5 ≤ p) (σ : ℕ)
    (hσ : 10 ≤ σ) (H : ℕ) (hH : wallStateHeight p σ ≤ H) (W : Wall G H H)
    (rem g oh vh ov vv ohe hE ove vE bt hp : ℕ) :
    wallReadAssn oh vh ohe hE ov vv ove vE bt H (wallHorizVerts W) (wallHorizEdges W)
      (wallVertVerts W) (wallVertEdges W) (wallBranchTable W) =
      (⟨G, hG, p, hp5, σ, hσ, H, hH, W, rem, g, oh, vh, ov, vv, ohe, hE, ove, vE, bt, hp⟩ :
        L131TopInput).wallAssn := rfl

set_option maxHeartbeats 2000000 in
/-- `c1eMain` meets `c1eMainSpec` with the constant `c1eC C_disk T_D`, given the six numbers, the
reader, the top and the last steps. -/
public theorem c1eMain_meets {w C_disk : ℕ} {T_D : ℕ → ℕ} {p : Program}
    {f constsP readP topP outP : ℕ}
    (hproc : p.procs[f]? = some (c1eMain constsP readP topP outP))
    (hconsts : Meets w p constsP (c1eConstSpec w T_D))
    (hread : Meets w p readP ((c1rReadSpec w).withCost fun x _ => c1rReadCost x.G x.enc.length))
    (htop : Meets w p topP (l131TopSpecB w C_disk))
    (hout : Meets w p outP (c1eOutSpec w)) :
    Meets w p f (c1eMainSpec w (c1eC C_disk T_D)) := by
  sep_enter ⟨G, q, σ, H, W, enc, rem⟩ with hG h5 h10 hQ hnoK hWW hgw hww hfit
  obtain ⟨vm, eps, henc, -⟩ := id hWW
  have hQ3 := wallStateHeight_ge_three q σ
  have hm : G.m ≤ G.encode.length := by rw [graph_encode_length]; wr_omega
  have hbud := c1e_budget (c1eConstCost T_D q σ) (lemma131Const C_disk q σ)
    (lemma131Budget C_disk q σ G) σ q G.n G.m enc.length G.encode.length
    (lemma131Budget_le C_disk q σ G) hm
  have hC : lemma131Cost (c1eC C_disk T_D) ⟨G, q, σ, H, W, enc, rem⟩ =
      (c1eConstCost T_D q σ + 10000 + lemma131Const C_disk q σ +
        1000000 * ((σ + 1) * (lemma131Const C_disk q σ + 2)) + 100 * (q * q)) *
        (G.n + G.encode.length + enc.length + 1) := rfl
  have eRC : c1rReadCost G enc.length = 600 * (G.n + G.m + enc.length) + 2000 := rfl
  have eRS : c1rReadSpace G = 20 * (G.n + G.m) + 60 := rfl
  have hB1000 : 1000 ≤ lemma131Budget C_disk q σ G := by
    unfold lemma131Budget lemma131BudgetNM; wr_omega
  have hOB : 1 ≤ c1eOutB σ q (lemma131Budget C_disk q σ G) := by
    have := Nat.mul_pos (by wr_omega : 0 < σ + 1) (by wr_omega : 0 < lemma131Budget C_disk q σ G + 1)
    unfold c1eOutB; wr_omega
  have hGl : 0 < G.encode.length := by rw [graph_encode_length]; wr_omega
  have hel : 1 < enc.length := by rw [henc]; simp [encList]
  have hn0 : G.encode.getD 0 0 = G.n := rfl
  have he0 : enc.getD 0 0 = H := by rw [henc]; rfl
  have he0' : enc[0] = H := by rw [← List.getD_eq_getElem _ 0]; exact he0
  have he1 : enc[1] = enc.getD 1 0 := (List.getD_eq_getElem _ 0 hel).symm
  -- name the numbers of the budget
  obtain ⟨C, hCd⟩ : ∃ C, lemma131Cost (c1eC C_disk T_D) ⟨G, q, σ, H, W, enc, rem⟩ = C :=
    ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, lemma131Budget C_disk q σ G = B := ⟨_, rfl⟩
  obtain ⟨Kc, hKd⟩ : ∃ Kc, c1eConstCost T_D q σ = Kc := ⟨_, rfl⟩
  obtain ⟨OB, hOBd⟩ : ∃ OB, c1eOutB σ q B = OB := ⟨_, rfl⟩
  rw [hCd] at hfit hC ⊢
  rw [hBd] at hbud hB1000 hOB
  rw [hOBd] at hbud hOB
  rw [hKd] at hbud hC
  obtain ⟨S, hSd⟩ : ∃ S, S = C - (2 + Kc + c1rReadSpace G + B + OB) := ⟨_, rfl⟩
  rw [show C + rem = 2 + (Kc + (c1rReadSpace G + (B + (OB + (rem + S))))) by wr_omega,
    c1r_free_add hp 2]
  sep_step
  rw [← List.getD_eq_getElem _ 0, hn0] at hn
  subst hn
  sep_step
  sep_step
  sep_step
  sep_step from (q, σ, c1rReadSpace G + (B + (OB + (rem + S))))
  simp only [c1eConstVals]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hq_1 ht hst hj hk hl
  subst hq_1 ht hst hj hk hl
  sep_step from (⟨G, H, W, enc, B + (OB + (rem + S))⟩ : C1rReadIn)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hH2 : H ≤ H * (2 * H) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hHH : 2 * H ≤ H * (2 * H - 1) + 1 := by
    have := Nat.le_mul_of_pos_left (2 * H - 1) (by wr_omega : 0 < H)
    wr_omega
  sep_apply c1e_wallAssn_mk G hG q h5 σ h10 H hQ W (OB + (rem + S)) gPtr oh vh ov vv ohe hE ove vE
    bt e
  sep_step from (⟨G, hG, q, h5, σ, h10, H, hQ, W, OB + (rem + S), gPtr, oh, vh, ov, vv, ohe, hE,
    ove, vE, bt, e⟩ : L131TopInput)
  obtain ⟨hsp, hco⟩ := c1eOut_le ⟨_, r, pZList, pMz, pRsph, pGws, pSwork, pRwork, pVsW, pEW,
    pCwork, pPwork, pRows, 0⟩ h_36
  dsimp only at hsp hco
  rw [hBd, hOBd] at hsp hco
  obtain ⟨Sp, hSp⟩ : ∃ Sp, c1eOutSpace ⟨_, r, pZList, pMz, pRsph, pGws, pSwork, pRwork, pVsW,
      pEW, pCwork, pPwork, pRows, 0⟩ = Sp := ⟨_, rfl⟩
  obtain ⟨Co, hCo⟩ : ∃ Co, c1eOutCost ⟨_, r, pZList, pMz, pRsph, pGws, pSwork, pRwork, pVsW,
      pEW, pCwork, pPwork, pRows, 0⟩ = Co := ⟨_, rfl⟩
  rw [hSp] at hsp
  rw [hCo] at hco
  obtain ⟨R', hR'⟩ : ∃ R', R' = rem + (S + (OB - Sp)) := ⟨_, rfl⟩
  have eSp : c1eOutSpace ⟨_, r, pZList, pMz, pRsph, pGws, pSwork, pRwork, pVsW, pEW, pCwork,
      pPwork, pRows, R'⟩ = Sp := hSp
  have eCo : c1eOutCost ⟨_, r, pZList, pMz, pRsph, pGws, pSwork, pRwork, pVsW, pEW, pCwork,
      pPwork, pRows, R'⟩ = Co := hCo
  sep_step from (⟨_, r, pZList, pMz, pRsph, pGws, pSwork, pRwork, pVsW, pEW, pCwork, pPwork, pRows,
    R'⟩ : C1eOutIn)
  subst hR'
  sep_apply c1r_free_add (outPtr + out.length) rem (S + (OB - Sp))
  sep_step

end MinorDecomp.Wall

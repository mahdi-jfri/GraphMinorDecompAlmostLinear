module

public import MinorDecomp.Dyn.WramZetaNode0
public import MinorDecomp.Dyn.WramLeanBinStage

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The configuration block of the closure stage (`refZetaCfgBuild`)

The closure stage of `refRefine` runs the tree DP `zetaDPOnTD` and its traceback, which read a
22-word configuration block (`encodeZetaCfg`). The block holds the sizes of the DP tables, which
depend only on `k`, `c` and `ℓ`, and the places of the arrays of the active decomposition.
`DynHdr` does not store the sizes, so `refRefine` computes them in each call, in time
`O_k(1)`. `refZetaCfgBuild` does this and writes the block. It returns the number of scratch
words the DP needs (`zetaCfgScrWords`).

All sizes are polynomials in `bkMaxNodes (c + ℓ)` and `2k + 1`, except the two table capacities
`bkMaxStates` and `zetaMaxEntries`, which need one power (`powP`, `refPow`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

section RefZetaCfg

/-! ## Powers -/

/-- Computes `base ^ exp` in `O(exp + 1)` time. -/
wram_def refPow (base, exp) {
  acc := 1
  i := 0
  while i < exp {
    acc := acc * base
    i := i + 1
  }
  return acc
}

def refPowSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (b, e) args =>
    ⌜args = [b, e] ∧ b ^ e + e + 16 < 2 ^ ws ∧ b < 2 ^ ws⌝
  post := fun (b, e) args r =>
    ⌜args = [b, e] ∧ r = b ^ e⌝

theorem refPow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refPow) :
    Meets ws prog f ((refPowSpec ws).withCost fun (_, e) _ => 30 * e + 25) := by
  sep_enter ⟨b, e⟩ with hpow_ws hb_ws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step -- acc := 1
  sep_step -- i := 0
  sep_while (fun i : ℕ =>
    (⟨[b, e, b ^ i, i], i ≤ e, 30 * (e - i) + 12, []⟩ : SInv))
    (fun i => e - i)
    from 0 with i
  · have hi_lt : i < e := hcond
    have hpow_le : b ^ (i + 1) ≤ b ^ e := by
      by_cases hb0 : b = 0
      · subst hb0; simp [Nat.zero_pow (by wr_omega : 0 < i + 1)]
      · exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    have hmul_eq : b ^ i * b = b ^ (i + 1) := (Nat.pow_succ b i).symm
    have hmul_ws : b ^ i * b < 2 ^ ws := by rw [hmul_eq]; wr_omega
    sep_step -- acc := acc * base
    subst hacc; rw [hmul_eq]
    sep_step -- i := i + 1
  · have hi_eq : i = e := by wr_omega
    subst hi_eq
    sep_step -- return acc

/-! ## The configuration -/

/-- The input of `refZetaCfgBuild`: `k`, the closure constant `c`, the width bound `ℓ`, the
capacity of the decomposition, the row size `scl` of its closure states, and the places of its
arrays and of the appendix marks. -/
structure RefZetaCfgIn where
  k : ℕ
  c : ℕ
  ell : ℕ
  cap : ℕ
  scl : ℕ
  pPar : ℕ
  pLeft : ℕ
  pRight : ℕ
  pBagLen : ℕ
  pBag : ℕ
  pEdges : ℕ
  pDep : ℕ
  pClState : ℕ
  pIsApp : ℕ

/-- The configuration that `refZetaCfgBuild` writes: DP width `2k + 1`, closure width `c + ℓ`,
and the exact table sizes. -/
def RefZetaCfgIn.cfg (d : RefZetaCfgIn) : ZetaCfg :=
  { tw := 2 * d.k + 1, W := d.c + d.ell, c := d.c, ell := d.ell, cap := d.cap,
    tabCap := zetaMaxEntries (2 * d.k + 1) (d.c + d.ell) d.ell,
    Z := zetaEntryWords (2 * d.k + 1) (d.c + d.ell) d.ell,
    qW := bkStateWords (2 * d.k + 1) (d.c + d.ell),
    E := clEntryWords d.c d.ell, clRowW := d.scl,
    capOut := bkMaxStates (2 * d.k + 1) (d.c + d.ell),
    evalScrW := zetaEvalScrWords (2 * d.k + 1) (d.c + d.ell),
    insScrW := zetaInsScrWords (2 * d.k + 1) (d.c + d.ell),
    pPar := d.pPar, pLeft := d.pLeft, pRight := d.pRight, pBagLen := d.pBagLen, pBag := d.pBag,
    pEdges := d.pEdges, pDep := d.pDep, pClState := d.pClState, pIsApp := d.pIsApp }

/-- The sizes of the configuration are the ones the DP expects, when `scl` is the row size of a
closure state. -/
lemma RefZetaCfgIn.cfg_dimsValid {d : RefZetaCfgIn} (hscl : d.scl = clStateRowWords d.c d.ell) :
    d.cfg.DimsValid :=
  ⟨rfl, rfl, rfl, hscl, le_rfl, rfl, rfl, le_rfl⟩

/-- The scratch size of the DP in the form `refZetaCfgBuild` computes it. -/
lemma zetaEvalScrWords_eq (tw W : ℕ) :
    zetaEvalScrWords tw W =
      (W + 1) * (W + 1) + 3 * (W + 1) + 4 * bkStateWords tw W +
      bkMaxNodes W * bkNodeWords tw W + 4 * (bkMaxNodes W * (2 * tw + 4)) +
      2 * (bkMaxNodes W * bkMaxNodes W) + 9 * bkMaxNodes W +
      3 * (bkMaxNodes W * (2 * tw + 3)) + (2 * tw + 3) * (2 * tw + 3) +
      8 * (2 * tw + 3) + 20 * tw + 29 := by
  simp only [zetaEvalScrWords, bkEvalScrWords, bkCheckYZScrWords, bkCheckZScrWords,
    bkWorkScrWords, bkProjScratchWords, bkCharScrWords, bkJoinScrWords, bkValidScrWords]
  ring

/-- A fact kept out of sight of `omega` and of the side goals of `sep_step`. -/
structure RefKeep (p : Prop) : Prop where
  intro ::
  get : p

/-- Hide the postcondition `Q` of `SE` behind a 1-node fvar across intermediate `sep_step`s. -/
lemma ref_se_hide_Q {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, (Q' = Q ∧ True) → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q :=
  h Q ⟨rfl, trivial⟩

/-- Hide the entire heap list `Hs` of `SE` behind a single 1-node fvar `[H]` across pure steps. -/
lemma ref_se_hide_Hs {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ H : Assn, (H = Hs.prod ∧ True) → SE w p names l c [H] s Q) :
    SE w p names l c Hs s Q := by
  have := h Hs.prod ⟨rfl, trivial⟩
  simpa only [SE, List.prod_cons, List.prod_nil, mul_one] using this

/-- Restore the original heap list `Hs` after `ref_se_hide_Hs`. -/
lemma ref_se_unhide_Hs {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {H : Assn} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hEq : H = Hs.prod ∧ True) (h : SE w p names l c Hs s Q) :
    SE w p names l c [H] s Q := by
  simpa only [SE, List.prod_cons, List.prod_nil, mul_one, hEq.1] using h

/-- Focus on the first atom `a`, hiding `bs` behind a 1-node fvar `F`. -/
lemma ref_se_focus1 {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a : Assn} {bs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ F : Assn, (F = bs.prod ∧ True) → SE w p names l c [a, F] s Q) :
    SE w p names l c (a :: bs) s Q := by
  have := h bs.prod ⟨rfl, trivial⟩
  simpa only [SE, List.prod_cons, List.prod_nil, mul_one] using this

/-- Restore `a :: bs` after `ref_se_focus1`. -/
lemma ref_se_unfocus1 {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a F : Assn} {bs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hF : F = bs.prod ∧ True) (h : SE w p names l c (a :: bs) s Q) :
    SE w p names l c [a, F] s Q := by
  simpa only [SE, List.prod_cons, List.prod_nil, mul_one, hF.1] using h

/-- Open a leading `Assn.block a n` into a single `Assn.list a xs` with `xs.length = n`. -/
lemma ref_se_block_head {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {a n : ℕ} {rest : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ xs : List ℕ, xs.length = n → SE w p names l c (Assn.list a xs :: rest) s Q) :
    SE w p names l c (Assn.block a n :: rest) s Q := by
  rw [Assn.block]
  exact SE.norm_iSup (pre := []) fun xs =>
    SE.norm_mul (pre := []) (SE.norm_pure (pre := []) (h xs))

/-! ## The scratch size of the DP -/

/-- Computes `zetaEvalScrWords tw W` from `tw`, `W`, `M = bkMaxNodes W` and the state size
`Q = bkStateWords tw W`, in the closed form `zetaEvalScrWords_eq`. -/
wram_def refEvalScr (tw, wW, mN, qW) {
  w1 := wW + 1
  s := 2 * tw + 3
  return w1 * w1 + 3 * w1 + 4 * qW + mN * (wW + 2 * tw + 6) + 4 * (mN * (2 * tw + 4)) +
    2 * (mN * mN) + 9 * mN + 3 * (mN * s) + s * s + 8 * s + 20 * tw + 29
}

/-- Specification of `refEvalScr`. -/
def refEvalScrSpec (ws : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (tw, W) args =>
    ⌜args = [tw, W, bkMaxNodes W, bkStateWords tw W] ∧ zetaEvalScrWords tw W < 2 ^ ws⌝
  post := fun (tw, W) args r =>
    ⌜args = [tw, W, bkMaxNodes W, bkStateWords tw W] ∧ r = zetaEvalScrWords tw W⌝

/-- `refEvalScr` meets its specification in constant time. -/
theorem refEvalScr_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some refEvalScr) :
    Meets ws prog f ((refEvalScrSpec ws).withCost fun _ _ => 80) := by
  sep_enter ⟨tw, W⟩ with hlt
  sep_words
  have hEv := zetaEvalScrWords_eq tw W
  have hN : bkNodeWords tw W = W + 2 * tw + 6 := rfl
  rw [hN] at hEv
  sep_step -- w1
  sep_step -- s
  subst_vars
  sep_step -- return

/-! ## The procedure -/

/-- Computes the sizes of the closure DP for `k`, `c` and `ℓ`, writes the configuration block
`encodeZetaCfg` at `pCfg`, and returns the scratch size `zetaCfgScrWords` of the DP. -/
wram_def refZetaCfgBuild (powP evalP : ℕ)
    (k, c, ell, cap, scl, pPar, pLeft, pRight, pBagLen, pBag, pEdges, pDep, pClState, pIsApp,
     pCfg) {
  tw := 2 * k + 1
  wW := c + ell
  w1 := wW + 1
  w1sq := w1 * w1
  mN := 2 * w1sq + 7 * w1
  nodeW := wW + 2 * tw + 6
  mq := mN * nodeW
  qW := 1 + mq
  b := ell + 1
  bb := b * b
  qOff := 3 + bb
  z := qOff + qW
  mv := c + ell + 1
  mv2 := mv * mv
  e := 2 + mv + mv2
  m1 := mN + 1
  p1 := 1 <<< w1
  t1 := m1 * p1
  p2 := 1 <<< (2 * tw + 4)
  base := t1 * p2
  pw := powP(base, mN)
  capOut := m1 * pw
  p3 := 1 <<< bb
  tabCap := p3 * capOut
  evalW := evalP(tw, wW, mN, qW)
  s := 2 * tw + 3
  ins := 3 * mN + 2 * s + s * s
  capQ := capOut * qW
  mem[pCfg] := tw
  mem[pCfg + 1] := wW
  mem[pCfg + 2] := c
  mem[pCfg + 3] := ell
  mem[pCfg + 4] := cap
  mem[pCfg + 5] := tabCap
  mem[pCfg + 6] := z
  mem[pCfg + 7] := qOff
  mem[pCfg + 8] := qW
  mem[pCfg + 9] := e
  mem[pCfg + 10] := scl
  mem[pCfg + 11] := capQ
  mem[pCfg + 12] := evalW
  mem[pCfg + 13] := pPar
  mem[pCfg + 14] := pLeft
  mem[pCfg + 15] := pRight
  mem[pCfg + 16] := pBagLen
  mem[pCfg + 17] := pBag
  mem[pCfg + 18] := pEdges
  mem[pCfg + 19] := pDep
  mem[pCfg + 20] := pClState
  mem[pCfg + 21] := pIsApp
  return 3 * b + bb + capQ + z + evalW + ins
}

/-- Specification of `refZetaCfgBuild`. The one size fact `hbig` bounds every value the
procedure computes. -/
def refZetaCfgBuildSpec (ws : ℕ) : Spec RefZetaCfgIn where
  pre := fun d args =>
    ⨆ (pCfg : ℕ),
      ⌜args = [d.k, d.c, d.ell, d.cap, d.scl, d.pPar, d.pLeft, d.pRight, d.pBagLen, d.pBag,
          d.pEdges, d.pDep, d.pClState, d.pIsApp, pCfg] ∧
        d.scl = clStateRowWords d.c d.ell ∧
        zetaMaxEntries (2 * d.k + 1) (d.c + d.ell) d.ell + zetaCfgScrWords d.cfg +
          clStateRowWords d.c d.ell + bkMaxNodes (d.c + d.ell) + 64 < 2 ^ ws ∧
        pCfg + 22 < 2 ^ ws⌝ *
      Assn.block pCfg 22
  post := fun d args r =>
    ⨆ (pCfg : ℕ),
      ⌜args = [d.k, d.c, d.ell, d.cap, d.scl, d.pPar, d.pLeft, d.pRight, d.pBagLen, d.pBag,
          d.pEdges, d.pDep, d.pClState, d.pIsApp, pCfg] ∧ r = zetaCfgScrWords d.cfg⌝ *
      Assn.list pCfg (encodeZetaCfg d.cfg)

private lemma refCfg_list22 {l : List ℕ} (h : l.length = 22) :
    l = [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0,
      l.getD 6 0, l.getD 7 0, l.getD 8 0, l.getD 9 0, l.getD 10 0, l.getD 11 0,
      l.getD 12 0, l.getD 13 0, l.getD 14 0, l.getD 15 0, l.getD 16 0, l.getD 17 0,
      l.getD 18 0, l.getD 19 0, l.getD 20 0, l.getD 21 0] := by
  iterate 22 (rcases l with _ | ⟨_, l⟩ <;>
    first | cases h | simp only [List.length_cons, Nat.succ.injEq] at h)
  rcases l with _ | _ <;> first | rfl | cases h

private lemma cfg_capEq (k c ell : ℕ) :
    bkMaxStates (2 * k + 1) (c + ell) =
      (bkMaxNodes (c + ell) + 1) *
        ((bkMaxNodes (c + ell) + 1) * 2 ^ (c + ell + 1) * 2 ^ (2 * (2 * k + 1) + 4)) ^
          bkMaxNodes (c + ell) := rfl

private lemma cfg_tabEq (k c ell : ℕ) :
    zetaMaxEntries (2 * k + 1) (c + ell) ell =
      2 ^ ((ell + 1) * (ell + 1)) * bkMaxStates (2 * k + 1) (c + ell) := rfl

private lemma cfg_scrEq (d : RefZetaCfgIn) :
    zetaCfgScrWords d.cfg = 3 * (d.ell + 1) + (d.ell + 1) * (d.ell + 1) +
      bkMaxStates (2 * d.k + 1) (d.c + d.ell) * bkStateWords (2 * d.k + 1) (d.c + d.ell) +
      zetaEntryWords (2 * d.k + 1) (d.c + d.ell) d.ell +
      zetaEvalScrWords (2 * d.k + 1) (d.c + d.ell) +
      zetaInsScrWords (2 * d.k + 1) (d.c + d.ell) := rfl

private lemma cfg_encodeEq (d : RefZetaCfgIn) :
    [2 * d.k + 1, d.c + d.ell, d.c, d.ell, d.cap,
      zetaMaxEntries (2 * d.k + 1) (d.c + d.ell) d.ell,
      zetaEntryWords (2 * d.k + 1) (d.c + d.ell) d.ell, 3 + (d.ell + 1) * (d.ell + 1),
      bkStateWords (2 * d.k + 1) (d.c + d.ell), clEntryWords d.c d.ell, d.scl,
      bkMaxStates (2 * d.k + 1) (d.c + d.ell) * bkStateWords (2 * d.k + 1) (d.c + d.ell),
      zetaEvalScrWords (2 * d.k + 1) (d.c + d.ell), d.pPar, d.pLeft, d.pRight,
      d.pBagLen, d.pBag, d.pEdges, d.pDep, d.pClState, d.pIsApp] = encodeZetaCfg d.cfg := rfl

section BuildMeets
attribute [local irreducible] bkMaxStates zetaMaxEntries zetaCfgScrWords

/-- `refZetaCfgBuild` meets its specification. Its cost is one call of `refPow` and a constant. -/
theorem refZetaCfgBuild_meets {ws : ℕ} {prog : Program} {f powP evalP : ℕ} {Kpow : ℕ}
    (hf : prog.procs[f]? = some (refZetaCfgBuild powP evalP))
    (hpow : Meets ws prog powP ((refPowSpec ws).withCost fun (_, e) _ => Kpow * (e + 1)))
    (hev : Meets ws prog evalP ((refEvalScrSpec ws).withCost fun _ _ => 80)) :
    Meets ws prog f ((refZetaCfgBuildSpec ws).withCost fun d _ =>
      Kpow * (bkMaxNodes (d.c + d.ell) + 1) + 450) := by
  sep_enter d with hscl hbig hpC
  sep_words
  apply ref_se_hide_Q; intro Qpost hQpost
  -- The sizes as sums of a few products, so that `omega` bounds every value from `hbig`.
  have hM : bkMaxNodes (d.c + d.ell) =
      2 * ((d.c + d.ell + 1) * (d.c + d.ell + 1)) + 7 * (d.c + d.ell + 1) := by
    unfold bkMaxNodes; ring
  have hN : bkNodeWords (2 * d.k + 1) (d.c + d.ell) = d.c + d.ell + 2 * (2 * d.k + 1) + 6 := rfl
  have hQ : bkStateWords (2 * d.k + 1) (d.c + d.ell) =
      1 + bkMaxNodes (d.c + d.ell) * bkNodeWords (2 * d.k + 1) (d.c + d.ell) := rfl
  have hX := cfg_scrEq d
  have hZ : zetaEntryWords (2 * d.k + 1) (d.c + d.ell) d.ell =
      3 + (d.ell + 1) * (d.ell + 1) + bkStateWords (2 * d.k + 1) (d.c + d.ell) := rfl
  have hIns : zetaInsScrWords (2 * d.k + 1) (d.c + d.ell) = 3 * bkMaxNodes (d.c + d.ell) +
      2 * (2 * (2 * d.k + 1) + 3) + (2 * (2 * d.k + 1) + 3) * (2 * (2 * d.k + 1) + 3) := rfl
  have hE : clEntryWords d.c d.ell =
      2 + (d.c + d.ell + 1) + (d.c + d.ell + 1) * (d.c + d.ell + 1) := rfl
  have hEle : clEntryWords d.c d.ell ≤ clStateRowWords d.c d.ell := by
    unfold clStateRowWords
    have := Nat.le_mul_of_pos_left (clEntryWords d.c d.ell) (clMaxStates_pos d.c d.ell)
    wr_omega
  have hM1 : 1 ≤ bkMaxNodes (d.c + d.ell) := by rw [hM]; wr_omega
  -- The chain of the exponential sizes.
  have hcapEq := cfg_capEq d.k d.c d.ell
  have htabEq := cfg_tabEq d.k d.c d.ell
  have hpos1 : 0 < 2 ^ (d.c + d.ell + 1) := Nat.two_pow_pos _
  have hpos2 : 0 < 2 ^ (2 * (2 * d.k + 1) + 4) := Nat.two_pow_pos _
  have hpos3 : 0 < 2 ^ ((d.ell + 1) * (d.ell + 1)) := Nat.two_pow_pos _
  have hM0 : 0 < bkMaxNodes (d.c + d.ell) + 1 := Nat.succ_pos _
  have hT1a := Nat.le_mul_of_pos_right (bkMaxNodes (d.c + d.ell) + 1) hpos1
  have hT1b := Nat.le_mul_of_pos_left (2 ^ (d.c + d.ell + 1)) hM0
  have hBa := Nat.le_mul_of_pos_right
    ((bkMaxNodes (d.c + d.ell) + 1) * 2 ^ (d.c + d.ell + 1)) hpos2
  have hBb := Nat.le_mul_of_pos_left (2 ^ (2 * (2 * d.k + 1) + 4)) (Nat.mul_pos hM0 hpos1)
  have hBpow := Nat.le_self_pow (n := bkMaxNodes (d.c + d.ell)) (by wr_omega)
    ((bkMaxNodes (d.c + d.ell) + 1) * 2 ^ (d.c + d.ell + 1) * 2 ^ (2 * (2 * d.k + 1) + 4))
  have hPowCap : ((bkMaxNodes (d.c + d.ell) + 1) * 2 ^ (d.c + d.ell + 1) *
        2 ^ (2 * (2 * d.k + 1) + 4)) ^ bkMaxNodes (d.c + d.ell) ≤
      bkMaxStates (2 * d.k + 1) (d.c + d.ell) := by
    rw [hcapEq]
    exact Nat.le_mul_of_pos_left _ hM0
  have hCapTab : bkMaxStates (2 * d.k + 1) (d.c + d.ell) ≤
      zetaMaxEntries (2 * d.k + 1) (d.c + d.ell) d.ell := by
    rw [htabEq]
    exact Nat.le_mul_of_pos_left _ hpos3
  have hP3Tab : 2 ^ ((d.ell + 1) * (d.ell + 1)) ≤
      zetaMaxEntries (2 * d.k + 1) (d.c + d.ell) d.ell := by
    rw [htabEq]
    exact Nat.le_mul_of_pos_right _ (bkMaxStates_pos _ _)
  have hsh1 : 1 <<< (d.c + d.ell + 1) = 2 ^ (d.c + d.ell + 1) := Nat.one_shiftLeft _
  have hsh2 : 1 <<< (2 * (2 * d.k + 1) + 4) = 2 ^ (2 * (2 * d.k + 1) + 4) :=
    Nat.one_shiftLeft _
  have hsh3 : 1 <<< ((d.ell + 1) * (d.ell + 1)) = 2 ^ ((d.ell + 1) * (d.ell + 1)) :=
    Nat.one_shiftLeft _
  sep_step -- tw
  subst htw
  sep_step -- wW
  subst hwW
  sep_step -- w1
  subst hw1
  sep_step -- w1sq
  subst hw1sq
  sep_step -- mN
  rw [← hM] at hmN
  subst hmN
  sep_step -- nodeW
  rw [← hN] at hnodeW
  subst hnodeW
  sep_step -- mq
  subst hmq
  sep_step -- qW
  rw [← hQ] at hqW
  subst hqW
  sep_step -- b
  subst hb
  sep_step -- bb
  subst hbb
  sep_step -- qOff
  subst hqOff
  sep_step -- z
  rw [← hZ] at hz
  subst hz
  sep_step -- mv
  subst hmv
  sep_step -- mv2
  subst hmv2
  sep_step -- e
  rw [← hE] at he
  subst he
  sep_step -- m1
  subst hm1
  sep_step -- p1
  rw [hsh1] at hp1
  subst hp1
  sep_step -- t1
  subst ht1
  sep_step -- p2
  rw [hsh2] at hp2
  subst hp2
  sep_step -- base
  subst hbase
  sep_step from (((bkMaxNodes (d.c + d.ell) + 1) * 2 ^ (d.c + d.ell + 1) *
      2 ^ (2 * (2 * d.k + 1) + 4), bkMaxNodes (d.c + d.ell)) : ℕ × ℕ) with hpw
  subst hpw
  sep_step -- capOut
  rw [← hcapEq] at hcapOut
  subst hcapOut
  sep_step -- p3
  rw [hsh3] at hp3
  subst hp3
  sep_step -- tabCap
  rw [← htabEq] at htabCap
  subst htabCap
  -- The facts on the powers are not needed any more. The sizes with powers become variables,
  -- so that no later step unfolds them, and their equations are kept out of sight of the side
  -- goals.
  have hYb : zetaCfgScrWords d.cfg + bkMaxNodes (d.c + d.ell) + 64 < 2 ^ ws := by wr_omega
  clear hT1a hT1b hBa hBb hBpow hPowCap hCapTab hP3Tab hcapEq htabEq hpos1 hpos2 hpos3 hM0 hEle
    hsh1 hsh2 hsh3 hbig hscl
  sep_step from ((2 * d.k + 1, d.c + d.ell) : ℕ × ℕ) with hevW
  subst hevW
  sep_step -- s
  subst hs
  sep_step -- ins
  rw [← hIns] at hins
  subst hins
  sep_step -- capQ
  subst hcapQ
  have hKeep := RefKeep.intro (And.intro hX hYb)
  clear * - hpC hKeep hQpost
  apply ref_se_block_head; intro xs hxs
  rw [refCfg_list22 hxs]
  sep_step
  simp only [List.set_cons_zero]
  iterate 21 (sep_step; simp only [List.set_cons_succ, List.set_cons_zero])
  rw [cfg_encodeEq d]
  obtain ⟨hX, hYb⟩ := hKeep.get
  rw [hQpost.1]; clear hQpost hKeep
  sep_step -- return

end BuildMeets

/-- The cost of `refZetaCfgBuild` up to a constant: the call of `refPow` with the exponent
`bkMaxNodes (c + ℓ)`. The constant is the same for every word size and program. -/
theorem refZetaCfgBuild_meetsO :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f powP evalP : ℕ},
      prog.procs[f]? = some (refZetaCfgBuild powP evalP) →
      prog.procs[powP]? = some refPow → prog.procs[evalP]? = some refEvalScr →
      Meets ws prog f ((refZetaCfgBuildSpec ws).withCost fun d _ =>
        K * (bkMaxNodes (d.c + d.ell) + 1)) :=
  ⟨480, fun hf hpow hev => (refZetaCfgBuild_meets (Kpow := 30) hf
    ((refPow_meets hpow).withCost_mono fun _ _ => by dsimp only; wr_omega)
    (refEvalScr_meets hev)).withCost_mono fun _ _ => by wr_omega⟩

end RefZetaCfg

end MinorDecomp.Dyn

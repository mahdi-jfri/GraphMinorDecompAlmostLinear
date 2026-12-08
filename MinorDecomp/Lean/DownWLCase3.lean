module

public import MinorDecomp.Lean.DownWLSplitNode
public import MinorDecomp.Lean.DownWLTurn
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Case 3 of Lemma 9.9 inside the loop

`dwSplitNode` needs work areas of the exact size `n = |A|` (with `A = childArena S y`) and a
tank of `NB` blocks of Lemma 9.6 for this `n`. The loop of Lemma 9.9 has work areas of a fixed
size bundled in `DwScr` (`Assn.block` assertions) and one tank for all turns. The program
`dwCase3` reads `n` from the degree of `y`, cuts the work areas and the blocks to size, calls
`dwSplitNode` (or `scSplitNode`), moves the pointer of the tank past the blocks it used, and sets
`ps[y] = 1` when `y` was split.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

/-- Case 3 of Lemma 9.9 at the node `y`, with the work areas of the loop. -/
wram_def dwCase3 (splitP : ℕ)
    (sbdDescP, y, psP, kk, nb, hpP, aP, fP, tP, stP, outP, hP,
     nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  nDegP := mem[sbdDescP + 5]
  d := mem[nDegP + y]
  n := d - 1
  sI := kk * n
  sQ := sI * kk
  blkP := mem[hpP]
  h := splitP(sbdDescP, y, kk, aP, fP, tP, stP, outP, hP, sI, sQ, blkP,
    nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P)
  u := 23 * sI + 6 * sQ + 10
  v := nb * u
  mem[hpP] := blkP + v
  if 1 < h {
    mem[psP + y] := 1
  } else {
  }
  return h
}

namespace SBDState

/-! ## Case 3 specification and unified proof -/

/-- The input of `dwCase3`: the store `S`, the node `y`, the bound `kk` on the adhesion size,
the number `NB` of blocks of Lemma 9.6, a bound `E` on `|A|`, the flags `ps`, the tank at `b`
of `R` words, and the scratch work areas `dw`. -/
structure DwCase3In where
  G : HGraph ℕ ℕ
  L : SBDLayout
  S : SBDState
  y : ℕ
  kk : ℕ
  NB : ℕ
  E : ℕ
  ps : List ℕ
  b : ℕ
  R : ℕ
  dw : DwScr

/-- The words of the blocks of Lemma 9.6 for `n` hyperedges. -/
def dwBlkWords (NB kk n : ℕ) : ℕ := NB * pwBlk (kk * n) (kk * n * kk)

/-- Generic Case-3 specification shared by Lemma 9.9 and Lemma 9.2, with scratch bundled in
`x.dw.c3Assn`. -/
def dwCase3SpecGen (w : ℕ) (Extra : ℕ → Prop)
    (PostOk : DwSplitIn → List (List ℕ) → SBDState → List ℕ → Prop) : Spec DwCase3In where
  pre := fun x args =>
    ⨆ (psP : ℕ) (hpP : ℕ),
      ⌜args = [x.L.descP, x.y, psP, x.kk, x.NB, hpP, x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP,
          x.dw.outP, x.dw.hP, x.dw.nodeOutP, x.dw.vOutP, x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP,
          x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P] ∧
        x.S.ValidAdh x.G ∧ x.y < x.S.capN ∧ x.S.nActive.getD x.y 0 = 1 ∧
        x.S.nIsLeaf.getD x.y 0 = 0 ∧ x.y ≠ x.S.root ∧
        (∀ hV : x.S.Valid x.G, hV.toSBD.adhSize ≤ x.kk) ∧ Extra x.kk ∧ x.NB = 2 * 2 ^ x.kk ∧
        x.ps.length = x.S.capN ∧ (x.S.childArena x.y).length ≤ x.E ∧
        DwFamCtx w x.S x.y (x.S.childArena x.y).length
          (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)) ∧
        dwBlkWords x.NB x.kk x.E ≤ x.R ∧
        (x.S.nodeHalfEdges x.y).length ≤ x.dw.M ∧ x.E ≤ x.dw.M ∧
        lsSumInc x.S.hg.toHGraph (x.S.childArena x.y) ≤ x.dw.M ∧
        x.L.AddrsOk x.S w ∧ x.E + dwBlkWords x.NB x.kk x.E + 23 < 2 ^ w ∧ x.b + x.R < 2 ^ w ∧
        psP + x.S.capN < 2 ^ w ∧ hpP < 2 ^ w ∧ x.dw.Ok w⌝ *
      sbdAssn x.L x.S * Assn.list psP x.ps * (hpP ↦ x.b) * Assn.tank x.b x.R * x.dw.c3Assn
  post := fun x args v =>
    ⨆ (psP : ℕ) (hpP : ℕ) (D : List (List ℕ)) (S' : SBDState) (ps' : List ℕ),
      ⌜args = [x.L.descP, x.y, psP, x.kk, x.NB, hpP, x.dw.aP, x.dw.fP, x.dw.tP, x.dw.stP,
          x.dw.outP, x.dw.hP, x.dw.nodeOutP, x.dw.vOutP, x.dw.bdOutP, x.dw.gBdOutP, x.dw.tcP,
          x.dw.moP, x.dw.ohP, x.dw.o2P, x.dw.om2P] ∧
        v = D.length ∧
        (∃ (xs : DwSplitIn) (nodeOut' : List ℕ),
          xs.G = x.G ∧ xs.L = x.L ∧ xs.S = x.S ∧ xs.y = x.y ∧ xs.kk = x.kk ∧
          PostOk xs D S' nodeOut') ∧
        (2 ≤ D.length → ps' = x.ps.set x.y 1) ∧ (D.length ≤ 1 → ps' = x.ps)⌝ *
      sbdAssn x.L S' * Assn.list psP ps' *
      (hpP ↦ x.b + dwBlkWords x.NB x.kk (x.S.childArena x.y).length) *
      Assn.tank (x.b + dwBlkWords x.NB x.kk (x.S.childArena x.y).length)
        (x.R - dwBlkWords x.NB x.kk (x.S.childArena x.y).length) * x.dw.c3Assn

/-- **Case 3 of Lemma 9.9 in the loop.** -/
abbrev dwCase3Spec (w : ℕ) : Spec DwCase3In :=
  dwCase3SpecGen w (fun _ => True) (DwSplitOk w)

lemma dwBlkWords_mono {NB kk n n' : ℕ} (h : n ≤ n') : dwBlkWords NB kk n ≤ dwBlkWords NB kk n' := by
  unfold dwBlkWords pwBlk
  gcongr

set_option maxHeartbeats 1000000 in
theorem dwCase3_meets_gen {w : ℕ} {p : Program} {f splitP : ℕ}
    {Extra : ℕ → Prop} {PostOk : DwSplitIn → List (List ℕ) → SBDState → List ℕ → Prop}
    {costFn : SBDState → ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (dwCase3 splitP))
    (hsplit : Meets w p splitP ((dwSplitNodeSpecGen w Extra PostOk).withCost fun x _ =>
      costFn x.S x.y x.kk)) :
    Meets w p f ((dwCase3SpecGen w Extra PostOk).withCost fun x _ =>
      costFn x.S x.y x.kk + 100) := by
  sep_enter ⟨G, L, S, y, kk, NB, E, ps, b, R, dw⟩ with hVA hyc hya hyl hyr hadh hEx hNB hps hnE
    hFam hR hA0M hEM hSumM hAd hwE hbR hpsP hhpP hdwOk
  have hV := hVA.1
  wr_set nA := (S.childArena y).length with hn_def
  have hlen := childArena_length hV ⟨y, hyc, hya⟩ hyr hyl
  change (S.childArena y).length + 1 = S.nDeg.getD y 0 at hlen
  have hy_d : y < S.nDeg.length := by rw [hV.len_nDeg]; exact hyc
  have hd_g : S.nDeg[y]'hy_d = S.nDeg.getD y 0 := (List.getD_eq_getElem _ _ _).symm
  have hblk := dwBlkWords_mono (NB := NB) (kk := kk) hnE
  have hNB1 : 1 ≤ NB := by rw [hNB]; have := Nat.one_le_two_pow (n := kk); wr_omega
  have hu1 : pwBlk (kk * nA) (kk * nA * kk) ≤ dwBlkWords NB kk nA := by
    unfold dwBlkWords; exact Nat.le_mul_of_pos_left _ hNB1
  have hu2 : 23 * (kk * nA) + 6 * (kk * nA * kk) + 10 = pwBlk (kk * nA) (kk * nA * kk) := rfl
  have hw_sI : kk * nA < 2 ^ w := by unfold pwBlk at hu1; wr_omega
  have hw_sQ : kk * nA * kk < 2 ^ w := by unfold pwBlk at hu1; wr_omega
  have hw_u : 23 * (kk * nA) + 6 * (kk * nA * kk) + 10 < 2 ^ w := by unfold pwBlk at hu1; wr_omega
  have hw_v : NB * (23 * (kk * nA) + 6 * (kk * nA * kk) + 10) < 2 ^ w := by
    rw [hu2]; unfold dwBlkWords at hblk hR; wr_omega
  have hw_bv : b + NB * (23 * (kk * nA) + 6 * (kk * nA * kk) + 10) < 2 ^ w := by
    rw [hu2]; unfold dwBlkWords at hblk hR; wr_omega
  have hD := hAd.descP; have hND := hAd.nDegP
  have hdl : L.descList.length = 23 := rfl
  sep_apply (dwSbd_nDeg_split L S)
  sep_step
  change nDegP = L.nDegP at hnDegP
  subst hnDegP
  sep_step; rw [hd_g] at *; subst d
  sep_apply (dwSbd_nDeg_split L S).symm
  have hdA : S.nDeg.getD y 0 - 1 = nA := by wr_omega
  sep_step; rw [hdA] at *; subst n
  sep_step
  sep_step; subst sQ
  sep_step
  have hsQ : kk * kk * nA = kk * nA * kk := by ring
  have h23 : kk * nA ≤ pwBlk (kk * nA) (kk * nA * kk) := by unfold pwBlk; wr_omega
  have hw1 : nA + kk * nA + 2 < 2 ^ w := by wr_omega
  have hsQ' : kk * kk * (S.childArena y).length ≤ kk * nA * kk := by rw [← hn_def, hsQ]
  have hw_bu : b + NB * pwBlk (kk * nA) (kk * nA * kk) < 2 ^ w := by
    unfold dwBlkWords at hblk hR; wr_omega
  have htank : Assn.tank b R = Assn.tank b (NB * pwBlk (kk * nA) (kk * nA * kk)) *
      Assn.tank (b + dwBlkWords NB kk nA) (R - dwBlkWords NB kk nA) := by
    rw [show NB * pwBlk (kk * nA) (kk * nA * kk) = dwBlkWords NB kk nA from rfl, ← tank_add]
    congr 1; wr_omega
  sep_apply htank
  sep_step from (⟨G, L, S, y, kk, NB, dw⟩ : DwSplitNodeIn)
  have hbv : b + NB * (23 * (kk * nA) + 6 * (kk * nA * kk) + 10) =
      b + dwBlkWords NB kk (S.childArena y).length := rfl
  sep_step; subst u
  sep_step; subst v
  sep_step
  rw [hbv] at *
  sep_step
  · have hyps : y < ps.length := by wr_omega
    sep_step
    sep_run
  · sep_run

theorem dwCase3_meets {w : ℕ} {p : Program} {f splitP : ℕ}
    (hp : p.procs[f]? = some (dwCase3 splitP))
    (hsplit : Meets w p splitP ((dwSplitNodeSpec w).withCost fun x _ =>
      dwSplitCost (x.S.hg.toHGraph.lam (x.S.childArena x.y).toFinset) x.kk
        (x.S.childArena x.y).length (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)))) :
    Meets w p f ((dwCase3Spec w).withCost fun x _ =>
      dwSplitCost (x.S.hg.toHGraph.lam (x.S.childArena x.y).toFinset) x.kk
        (x.S.childArena x.y).length (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)) + 100) :=
  dwCase3_meets_gen (costFn := fun S y kk =>
    dwSplitCost (S.hg.toHGraph.lam (S.childArena y).toFinset) kk
      (S.childArena y).length (lsSumInc S.hg.toHGraph (S.childArena y)))
    hp hsplit

end SBDState

end MinorDecomp

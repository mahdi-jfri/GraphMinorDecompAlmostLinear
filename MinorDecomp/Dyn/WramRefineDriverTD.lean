module

public import MinorDecomp.Dyn.WramLeanShallow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The shallow stage of the refinement driver (`refShallowStage`)

After the closure stage, the refinement driver `refRefine` holds
the torso of the closure `X` as a graph `G` on `Fin |X|`, of treewidth at most `2k + 1`. Its third
step builds a shallow binary tree decomposition of `G` with `tdLeanToShallow`.

`tdLeanToShallow` needs its work space to be zero, and its size depends on the coefficients `C`
and `C'` of the lean algorithm, which the program does not know. The driver knows a bound `M` on
both (word `35` of the dynamic header). So `refShallowStage` reads the size of `G`, computes the
space `refShallowSpace M w G` (the space of `tdLeanToShallow` with `M` for both coefficients),
clears it with `fill`, and calls `tdLeanToShallow`. Clearing costs `O(M (|G| + 1) (w + 1))`, the
same order as the lean call.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp
open scoped Classical

section RefShallowStage

/-! ## The space -/

/-- The space that `refShallowStage` clears: the space of `tdLeanToShallow`, with the bound `M`
in place of both coefficients of the lean algorithm. -/
def refShallowSpace (M w : ℕ) (G : Graph) : ℕ :=
  leanShallowSpace M M w G

/-- The space of `tdLeanToShallow` grows with the coefficients. -/
lemma leanShallowSpace_mono {cV cE cV' cE' : ℕ} (hV : cV ≤ cV') (hE : cE ≤ cE') (w : ℕ)
    (G : Graph) : leanShallowSpace cV cE w G ≤ leanShallowSpace cV' cE' w G := by
  have hB : leanBudget cV cE G ≤ leanBudget cV' cE' G := by
    unfold leanBudget
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hV) (Nat.mul_le_mul_right _ hE)
  unfold leanShallowSpace leanBinStageSpace leanCallDecodeSpace leanBfsBinSpace leanRcStageSpace
  dsimp only
  have h1 := Nat.mul_le_mul_right (3 * w + 3 + 4) (Nat.mul_le_mul_left 3 hB)
  have h2 := Nat.mul_le_mul_right (14 + 7 * (3 * w + 3)) (Nat.mul_le_mul_left 2 hB)
  wr_omega

/-- The space in the form that `refShallowStage` computes it. -/
lemma refShallowSpace_eq (M w : ℕ) (G : Graph) :
    refShallowSpace M w G =
      8 + (8 + (leanBudget M M G + 3 * leanBudget M M G * (3 * w + 3 + 4) + 8) +
        (12 * leanBudget M M G + 16)) +
      (2 * leanBudget M M G * (14 + 7 * (3 * w + 3)) + 6 * (3 * w + 3) + 32) := by
  unfold refShallowSpace leanShallowSpace leanBinStageSpace leanCallDecodeSpace leanBfsBinSpace
    leanRcStageSpace
  ring

/-! ## The procedure -/

/-- The shallow stage of `refRefine`: clear the space at `hp` with `fillP` (`fill`), then build a
shallow binary tree decomposition of the graph at `pG` with `leanP` (`tdLeanToShallow`) at width
`w`. Returns the new heap pointer of `tdLeanToShallow`. -/
wram_def refShallowStage (fillP leanP : ℕ) (w, M, pG, lenG, hp, pOutHdr) {
  nG := mem[pG]
  mG := mem[pG + 1]
  bud := M * (nG + 1) + M * (mG + 1)
  b0 := 3 * w + 3
  t1 := 3 * bud * (b0 + 4)
  t2 := 2 * bud * (14 + 7 * b0)
  sz := 8 + (8 + (bud + t1 + 8) + (12 * bud + 16)) + (t2 + 6 * b0 + 32)
  _r := fillP(hp, sz, 0)
  hpEnd := leanP(w, pG, lenG, hp, pOutHdr)
  return hpEnd
}

/-- Input of `refShallowStage`: the width `w`, the bound `M` on the lean coefficients, and the
graph `G`. -/
structure RefShallowIn where
  w : ℕ
  M : ℕ
  G : Graph

/-- The space left free after `tdLeanToShallow`. -/
def refShallowRest (C : ℕ → ℕ) (C' : ℕ) (d : RefShallowIn) : ℕ :=
  refShallowSpace d.M d.w d.G - leanShallowSpace (C (d.w + 2)) C' d.w d.G

/-- The tree decomposition that `tdLeanToShallow` writes, in the flat arrays `out` of capacity
`capOut` with root `rootOut`: a binary tree decomposition of `G` of width at most `9w + 8`, of
height `O(log K)`, with the potential bound of `tdLeanToShallowSpec`. -/
def RefShallowTD (w : ℕ) (G : Graph) (K_orig rootOut ms capOut : ℕ) (out : RcOutTD) : Prop :=
  ∃ D_out : RootedTD (Fin ms),
    D_out.IsRootedTD G.adj (Finset.range G.n) ∧
    D_out.tree.IsBinary ∧
    D_out.WidthAtMost (9 * w + 8) ∧
    D_out.tree.height D_out.tree.root ≤ 24 * Nat.log 2 K_orig + 25 ∧
    (∀ ℓ : ℕ, tdPotential ℓ D_out ≤ gFun ℓ (9 * w + 9) * (18 * K_orig)) ∧
    D_out.tree.root.1 = rootOut ∧
    FlatOutTDMatches D_out out capOut (9 * w + 9)

/-- Specification of `refShallowStage`. The pre owns the graph, the space at `hp` (of any
content) and the header at `pOutHdr`. The post is the post of `tdLeanToShallowSpec`, with the
space after `hpEnd` left zero. -/
def refShallowStageSpec (ws : ℕ) (C : ℕ → ℕ) (C' : ℕ) : Spec RefShallowIn where
  pre := fun d args =>
    ⨆ (pG : ℕ) (hp : ℕ) (pOutHdr : ℕ),
      ⌜args = [d.w, d.M, pG, d.G.encode.length, hp, pOutHdr] ∧
        d.G.IsSimple ∧ ¬ d.G.TreewidthGt d.w ∧
        1 ≤ d.M ∧ C (d.w + 2) ≤ d.M ∧ C' ≤ d.M ∧
        pG + d.G.encode.length < 2 ^ ws ∧
        pOutHdr + 9 < 2 ^ ws ∧
        hp + refShallowSpace d.M d.w d.G + 256 < 2 ^ ws ∧
        refShallowSpace d.M d.w d.G + 3 * d.w + 256 < 2 ^ ws⌝ *
      Assn.list pG d.G.encode *
      Assn.block hp (refShallowSpace d.M d.w d.G) *
      Assn.block pOutHdr 9
  post := fun d args hpEnd =>
    ⨆ (pG : ℕ) (hp : ℕ) (pOutHdr : ℕ)
      (K_orig : ℕ) (rootOut : ℕ) (ms : ℕ) (capOut : ℕ) (pOutPar : ℕ) (out : RcOutTD),
      ⌜args = [d.w, d.M, pG, d.G.encode.length, hp, pOutHdr] ∧
        1 ≤ K_orig ∧ K_orig ≤ leanBudget (C (d.w + 2)) C' d.G ∧
        1 ≤ ms ∧ ms ≤ 4 * K_orig ∧ ms ≤ capOut ∧ capOut ≤ 4 * K_orig ∧
        out.outPar.getD rootOut capOut = capOut ∧
        hp ≤ pOutPar ∧ pOutPar + 4 * capOut + capOut * (9 * d.w + 9) ≤ hpEnd ∧
        hpEnd ≤ hp + leanShallowSpace (C (d.w + 2)) C' d.w d.G ∧
        hpEnd + refShallowRest C C' d ≤ hp + refShallowSpace d.M d.w d.G ∧
        RefShallowTD d.w d.G K_orig rootOut ms capOut out⌝ *
      Assn.list pG d.G.encode *
      Assn.block hp (pOutPar - hp) *
      rcOutArraysAssn pOutPar capOut out *
      Assn.block (pOutPar + 4 * capOut + capOut * (9 * d.w + 9))
        (hpEnd - (pOutPar + 4 * capOut + capOut * (9 * d.w + 9))) *
      Assn.free hpEnd (refShallowRest C C' d) *
      Assn.list pOutHdr [rootOut, ms, capOut, pOutPar, pOutPar + capOut,
        pOutPar + capOut + capOut, pOutPar + capOut + capOut + capOut,
        pOutPar + capOut + capOut + capOut + capOut, hpEnd]

/-- `refShallowStage` meets `refShallowStageSpec`, with the costs of its two calls and a
constant. -/
theorem refShallowStage_meets {ws : ℕ} {prog : Program} {f fillP leanP : ℕ}
    {C : ℕ → ℕ} {C' Kfill Klean : ℕ}
    (hf : prog.procs[f]? = some (refShallowStage fillP leanP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun (xs, _) _ =>
      Kfill * (xs.length + 1)))
    (hlean : Meets ws prog leanP ((tdLeanToShallowSpec ws C C').withCost fun d _ =>
      Klean * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4)))) :
    Meets ws prog f ((refShallowStageSpec ws C C').withCost fun d _ =>
      Kfill * (refShallowSpace d.M d.w d.G + 1) +
      Klean * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4)) + 100) := by
  sep_enter d with hsimp htw hM1 hCM hC'M hpG hpOut hhp hsp_ws
  sep_apply (show Assn.block hp (refShallowSpace d.M d.w d.G) =
    ⨆ scr0 : List ℕ, ⌜scr0.length = refShallowSpace d.M d.w d.G⌝ * Assn.list hp scr0 from rfl)
  sep_apply (show Assn.list pG d.G.encode =
    Assn.list pG (d.G.n :: d.G.m :: d.G.edges.flatMap fun p => [p.1, p.2]) from rfl)
  sep_words
  have hspace := refShallowSpace_eq d.M d.w d.G
  unfold leanBudget at hspace
  sep_step -- nG := mem[pG]
  sep_step -- mG := mem[pG + 1]
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hnG hmG
  subst hnG hmG
  have hA1 : d.M * (d.G.n + 1) + d.M * (d.G.m + 1) ≤ refShallowSpace d.M d.w d.G := by
    rw [hspace]; wr_omega
  have hn1 : d.G.n + 1 ≤ d.M * (d.G.n + 1) := Nat.le_mul_of_pos_left _ hM1
  have hm1 : d.G.m + 1 ≤ d.M * (d.G.m + 1) := Nat.le_mul_of_pos_left _ hM1
  sep_step -- bud
  rw [← hbud] at hspace
  sep_step -- b0
  rw [← hb0] at hspace
  have hbud1 : 1 ≤ bud := by wr_omega
  have h3b : 3 * bud ≤ 3 * bud * (b0 + 4) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have h2b : 2 * bud ≤ 2 * bud * (14 + 7 * b0) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have h7b : 14 + 7 * b0 ≤ 2 * bud * (14 + 7 * b0) := Nat.le_mul_of_pos_left _ (by wr_omega)
  sep_step -- t1
  sep_step -- t2
  sep_step -- sz
  have hsz_eq : sz = scr0.length := by wr_omega
  clear hsz ht1 ht2 hspace h3b h2b h7b
  have hcost : Kfill * (scr0.length + 1) = Kfill * (refShallowSpace d.M d.w d.G + 1) := by rw [h]
  sep_step from (scr0, 0) -- fill
  have hle := leanShallowSpace_mono hCM hC'M d.w d.G
  have hrest : scr0.length = leanShallowSpace (C (d.w + 2)) C' d.w d.G + refShallowRest C C' d := by
    unfold refShallowRest refShallowSpace at *; wr_omega
  sep_apply (show Assn.list hp (List.replicate scr0.length 0) =
    Assn.free hp (leanShallowSpace (C (d.w + 2)) C' d.w d.G + refShallowRest C C' d) by
      rw [hrest]; rfl)
  sep_apply (show Assn.list pG (d.G.n :: d.G.m :: d.G.edges.flatMap fun p => [p.1, p.2]) =
    Assn.list pG d.G.encode from rfl)
  sep_step from (⟨d.w, d.G, refShallowRest C C' d⟩ : LeanBinStageIn) with hK1 hKle hms1 hms4
    hmsc hcap4 hroot hhpo hpo_end hpEnd_le hTD
  have hend : hpEnd + refShallowRest C C' d ≤ hp + refShallowSpace d.M d.w d.G := by wr_omega
  have hTD' : RefShallowTD d.w d.G K_orig rootOut ms capOut out := hTD
  clear hTD
  sep_step -- return hpEnd
  sep_exists pG, hp, pOutHdr, K_orig

/-- The cost of `refShallowStage` up to a constant, for callees with the given constants `Kf`
and `Kl` (the lean decomposition as `leanShallowMod_meetsO` gives it). The constant is the same
for every word size and program. -/
theorem refShallowStage_meetsO (Kf Kl : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f fillP leanP : ℕ} {C : ℕ → ℕ} {C' : ℕ},
      prog.procs[f]? = some (refShallowStage fillP leanP) →
      Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kf * (x.1.length + 1)) →
      Meets ws prog leanP ((tdLeanToShallowSpec ws C C').withCost fun d _ =>
        Kl * ((leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4))) →
      Meets ws prog f ((refShallowStageSpec ws C C').withCost fun d _ =>
        K * (refShallowSpace d.M d.w d.G + (leanBudget (C (d.w + 2)) C' d.G + 1) *
          (3 * d.w + 4) + 1)) := by
  refine ⟨Kf + Kl + 100, fun {ws prog f fillP leanP C C'} hf hKf hKl =>
    (refShallowStage_meets hf hKf hKl).withCost_mono fun d _ => ?_⟩
  wr_set S := refShallowSpace d.M d.w d.G
  wr_set L := (leanBudget (C (d.w + 2)) C' d.G + 1) * (3 * d.w + 4)
  have h1 : Kf * (S + 1) ≤ Kf * (S + L + 1) := Nat.mul_le_mul_left Kf (by wr_omega)
  have h2 : Kl * L ≤ Kl * (S + L + 1) := Nat.mul_le_mul_left Kl (by wr_omega)
  have h3 : 100 ≤ 100 * (S + L + 1) := by wr_nlinarith
  wr_nlinarith

end RefShallowStage

end MinorDecomp.Dyn

module

public import MinorDecomp.Lean.BodlRec
public import MinorDecomp.Lean.BodlRecMatch
public import MinorDecomp.Lean.BodlRecIndep
public import MinorDecomp.Lean.BodlRecJoin
public import MinorDecomp.Lean.BodlRecSplit
public import MinorDecomp.Lean.BodlMatchMod
public import MinorDecomp.Lean.BodlShrinkMod
public import MinorDecomp.Lean.BodlUnc
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1 as a program

`ml41` is the algorithm of Main Lemma 4.1 (`the:highlevel:bodl`). Given a graph `G` and `k ≥ 1`,
it first computes a `k`-sparsifier `G'` of
`G` with at most `k |V(G)|` edges (Lemma 3.7, `niSparsifier`), then runs the recursive driver
`bodlRec` on `G'`. By Lemma 5.2 (`TreeDecomp.IsLean.of_isSparsifier`) the `k`-lean tree
decomposition of `G'` is also one of `G`.

Main Lemma 4.1 assumes an algorithm `𝒜` that, given a `(2k, k)`-unbreakable tree decomposition `T`
of `G` with adhesion size at most `2k`, returns a `k`-lean tree decomposition of `G` in time
`RT(k) (‖G‖ + ‖T‖)`. Here `𝒜` is the procedure `imp` of the program, and its spec `impSpec` is a
hypothesis of `ml41_meets_of_imp` (the contract of the main lemma).

`bodlRecMod` holds the procedures of the driver. `ml41_meets_of_imp` is the module theorem: in
every program that places `bodlRecMod` with the modules it uses and a procedure `imp` that meets
`impSpec`, `ml41` returns a `k`-lean tree decomposition `D` of `G` with `‖D‖ ≤ (k + 4)(n + 1)`
in `ml41Cost` steps, which is `RT(k) · k^O(1) · |V(G)| + O(‖G‖)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- Main Lemma 4.1: the sparsifier, then the recursive driver on the sparsifier. -/
wram_def ml41 (spar br : ℕ) (ge, k, rt, W, ob) {
  n := mem[ge]
  m := mem[ge + 1]
  z := spar(ge, k, W)
  r := br(W, k, rt, W + 13 * m + 8 * n + 8, ob)
  return r
}

/-- The work area of `ml41`: the area of the sparsifier, then the area of `bodlRec`. -/
def ml41Z (R k : ℕ) (G : Graph) : ℕ := niSparsifierTank G.n G.m + brZ R k G.n

/-- The cost of `ml41`. -/
def ml41Cost (R k : ℕ) (G : Graph) : ℕ :=
  niSparsifierTank G.n G.m + niSparsifierCost G.n G.m + brCost R k G.n + 200

/-- The spec of `ml41` (Main Lemma 4.1). Pre: a graph `G` (loops and parallel edges allowed),
`k ≥ 1`, the value `RT k`, a clear work area of `ml41Z` words and a clear output area of `L ≥
(k + 4)(n + 1)` words. Post: a `k`-lean tree decomposition `D` of `G` with
`‖D‖ ≤ (k + 4)(n + 1)` at `ob`. -/
def ml41Spec (w : ℕ) (RT : ℕ → ℕ) : Spec BrArg where
  pre := fun x args => ⨆ (ge : ℕ) (W : ℕ) (ob : ℕ),
    ⌜args = [ge, x.k, RT x.k, W, ob] ∧ x.G.IsValid ∧ 1 ≤ x.k ∧
      (x.k + 4) * (x.G.n + 1) ≤ x.L ∧ ge + 2 < 2 ^ w ∧ W + ml41Z (RT x.k) x.k x.G < 2 ^ w ∧
      ob + x.L < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list W (List.replicate (ml41Z (RT x.k) x.k x.G) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ge : ℕ) (W : ℕ) (ob : ℕ) (D : TreeDecomp),
    ⌜args = [ge, x.k, RT x.k, W, ob] ∧ r = D.encode.length ∧ D.IsLean x.G x.k ∧
      D.encode.length ≤ (x.k + 4) * (x.G.n + 1)⌝ *
    Assn.list ge x.G.encode *
      Assn.list ob (D.encode ++ List.replicate (x.L - D.encode.length) 0) * Assn.gc

set_option maxHeartbeats 4000000 in
/-- **Main Lemma 4.1**, given the driver `bodlRec`. -/
theorem ml41_meets {w : ℕ} {RT : ℕ → ℕ} {p : Program} {f spar br : ℕ}
    (hp : p.procs[f]? = some (ml41 spar br))
    (hspar : Meets w p spar ((niSparsifierSpec w).withCost fun x _ =>
      niSparsifierCost x.1.n x.1.m))
    (hbr : Meets w p br (brSpecC w RT)) :
    Meets w p f ((ml41Spec w RT).withCost fun x _ => ml41Cost (RT x.k) x.k x.G) := by
  sep_enter x with hG hk hL hgew hWw hobw
  have hT : niSparsifierTank x.G.n x.G.m = 13 * x.G.m + 8 * x.G.n + 8 := by
    unfold niSparsifierTank; wr_omega
  unfold ml41Z at hWw
  have hk4 : x.k + 4 ≤ (x.k + 4) * (x.G.n + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  -- the constant `13` of the program fits in a word, since `2 ^ w > 8`
  have h13 : 13 < 2 ^ w := by
    have h8 : 8 < 2 ^ w := by wr_omega
    rcases Nat.lt_or_ge w 4 with hw4 | hw4
    · have : 2 ^ w ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
      norm_num at this; wr_omega
    · have : 2 ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw4
      norm_num at this; wr_omega
  sep_apply rb_rep W (show ml41Z (RT x.k) x.k x.G =
    niSparsifierTank x.G.n x.G.m + brZ (RT x.k) x.k x.G.n from rfl)
  sep_apply rb_split W (niSparsifierTank x.G.n x.G.m) (brZ (RT x.k) x.k x.G.n)
  sep_apply list_encode_two ge x.G
  sep_step
  try subst n
  sep_step
  try subst m
  sep_apply (list_encode_two ge x.G).symm
  rb_tank W (niSparsifierTank x.G.n x.G.m)
  sep_apply (show Assn.tank W (niSparsifierTank x.G.n x.G.m) =
    Assn.tank W (niSparsifierTank x.G.n x.G.m + 0) from rfl)
  -- the sparsifier (Lemma 3.7)
  sep_step from ((x.G, x.k, 0) : Graph × ℕ × ℕ)
  rb_side wr_omega
  rb_side (exact hG)
  clear hspar
  sep_apply tl_tank_zero (W + niSparsifierTank x.G.n x.G.m)
  simp only [niSparsifierAssn]
  sep_norm
  have hG's := h
  have hG'p := h_1
  have hG'm := h_2
  clear h h_1 h_2 h_3
  have hG'n : G'.n = x.G.n := hG'p.1.1
  have hGm : G'.m ≤ x.k * G'.n := by rw [hG'n]; exact hG'm
  have hLe : (x.k + 4) * (G'.n + 1) ≤ x.L := by rw [hG'n]; exact hL
  sep_apply rb_at (show W + niSparsifierTank x.G.n x.G.m = W + 13 * x.G.m + 8 * x.G.n + 8 by
    wr_omega) (List.replicate (brZ (RT x.k) x.k x.G.n) 0)
  sep_apply rb_rep (W + 13 * x.G.m + 8 * x.G.n + 8)
    (show brZ (RT x.k) x.k x.G.n = brZ (RT x.k) x.k G'.n by rw [hG'n])
  -- the recursive driver
  sep_step from (⟨G', x.k, x.L⟩ : BrArg)
  rb_side wr_omega
  rb_side (exact hG's)
  rb_side (exact hGm)
  rb_side (exact hLe)
  rb_side (rw [hG'n]; wr_omega)
  clear hbr
  have hD : D.IsLean G' x.k := by with_reducible assumption
  have hDx : D.IsLean x.G x.k := TreeDecomp.IsLean.of_isSparsifier hG hG'p hD
  have hDL : D.encode.length ≤ (x.k + 4) * (x.G.n + 1) := by
    have : D.encode.length ≤ (x.k + 4) * (G'.n + 1) := by with_reducible assumption
    rw [← hG'n]; exact this
  have hc : niSparsifierTank x.G.n x.G.m + niSparsifierCost x.G.n x.G.m +
      brCost (RT x.k) x.k G'.n + 150 ≤ ml41Cost (RT x.k) x.k x.G := by
    rw [hG'n]; unfold ml41Cost; wr_omega
  sep_run
  all_goals try sep_entail
  all_goals try (refine ms_le_gc ?_)
  all_goals wr_omega

/-- The procedures of Main Lemma 4.1 besides those of Lemmas 3.7, 5.4, 5.5, 5.7, 5.8 and 5.11 and
the step `imp` (`𝒜`). -/
def bodlRecMod : WordRAM.Module String :=
  ⟨[("cmPiP", fun _ => cmPiP),
    ("cmEdges", fun _ => cmEdges),
    ("cmBuild", fun idx => cmBuild (idx "cmPiP") (idx "cmEdges")),
    ("elMark", fun _ => elMark),
    ("elPhiP", fun _ => elPhiP),
    ("elBuild", fun idx => elBuild (idx "elMark") (idx "elPhiP") (idx "gsBuild")),
    ("ipSplit", fun _ => ipSplit),
    ("lfAny", fun idx => lfAny (idx "smLift") (idx "bgLift")),
    ("bodlTail", fun idx => bodlTail (idx "imp") (idx "shrink") (idx "copy")),
    ("bmt", fun idx => bmt (idx "ucTD") (idx "bodlTail")),
    ("brM", fun idx => brM (idx "cmBuild") (idx "niSparsifier") (idx "bodlRec") (idx "bmt")),
    ("bjt", fun idx => bjt (idx "lfAny") (idx "bodlTail")),
    ("brJ", fun idx => brJ (idx "elBuild") (idx "niSparsifier") (idx "bodlRec") (idx "bjt")),
    ("brI", fun idx => brI (idx "ipSplit") (idx "brJ")),
    ("bodlRec", fun idx => bodlRec (idx "mos") (idx "brM") (idx "brI")),
    ("ml41", fun idx => ml41 (idx "niSparsifier") (idx "bodlRec"))]⟩

theorem bodlRecMod_noRand : bodlRecMod.NoRand := by
  unfold bodlRecMod
  wram_no_rand

/-- **Korhonen, Main Lemma 4.1**, in every program that places `bodlRecMod` with the modules of
Lemmas 3.7, 5.4, 5.5, 5.7, 5.8 and 5.11 (`niSparsifierMod`, `lfMod`, `ucMod`, `mosMod`,
`shMod`), the modules they use, and a procedure `imp` that meets `impSpec` (the step `𝒜` of the
paper, the contract). -/
theorem ml41_meets_of_imp {w : ℕ} {RT : ℕ → ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (hsp : niSparsifierMod.Placed p idx) (hg : wramGraphMod.Placed p idx)
    (ha : arrayMod.Placed p idx) (hcen : centroidMod.Placed p idx)
    (hmo : mosMod.Placed p idx) (hlf : lfMod.Placed p idx) (hsh : shMod.Placed p idx)
    (huc : ucMod.Placed p idx) (hp : bodlRecMod.Placed p idx)
    (himp : Meets w p (idx "imp") ((impSpec w RT).withCost fun x _ =>
      RT x.k * impSize x.G x.T)) :
    Meets w p (idx "ml41") ((ml41Spec w RT).withCost fun x _ => ml41Cost (RT x.k) x.k x.G) := by
  -- Lemma 3.7
  have hincP := wramGraphMod_placed_inc hg
  have hshP := wramGraphMod_placed_simpleShadow hg
  have hc := hincP.get (n := "incCount") (b := fun _ => incCount) (by first | mem_step | simp [incMod])
  have hpre := arrayMod_get ha (n := "prefixSums") (s := prefixSums) (by first | mem_step | simp [arrayMod])
  have hfill := hincP.get (n := "incFill") (b := fun _ => incFill) (by first | mem_step | simp [incMod])
  have hincB := hincP.get (n := "incBuild")
    (b := fun idx => incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
    (by first | mem_step | simp [incMod])
  have hinc := incBuild_meets hw hincB (incCount_meets hw hc) (prefixSums_meets hpre)
    (incFill_meets hw hfill)
  have hscS := hshP.get (n := "shadowScan") (b := fun _ => shadowScan) (by first | mem_step | simp [simpleShadowMod])
  have hshB := hshP.get (n := "simpleShadow")
    (b := fun idx => simpleShadow (idx "shadowScan")) (by first | mem_step | simp [simpleShadowMod])
  have hinit := hsp.get (n := "niInit") (b := fun _ => niInit) (by first | mem_step | simp [niSparsifierMod])
  have hmove := hsp.get (n := "niMoveBucket") (b := fun _ => niMoveBucket)
    (by first | mem_step | simp [niSparsifierMod])
  have hscan := hsp.get (n := "niScan") (b := fun idx => niScan (idx "niMoveBucket"))
    (by first | mem_step | simp [niSparsifierMod])
  have hmain := hsp.get (n := "niMain") (b := fun idx => niMain (idx "niInit") (idx "niScan"))
    (by first | mem_step | simp [niSparsifierMod])
  have htop := hsp.get (n := "niSparsifier")
    (b := fun idx => niSparsifier (idx "incBuild") (idx "simpleShadow") (idx "niMain"))
    (by first | mem_step | simp [niSparsifierMod])
  have hspar := niSparsifier_meets hw htop hinc
    (simpleShadow_meets hw hshB (shadowScan_meets hw hscS))
    (niMain_meets hw hmain (niInit_meets hw hinit)
      (niScan_meets hw hscan (niMoveBucket_meets hw hmove)))
  -- Lemma 5.8, and `G★` for `G * I'`
  have hmos := mosMod_meets hw hsp hg ha hmo
  have hcol := gsCol_meets (w := w) (hmo.get (n := "gsCol") (b := fun _ => gsCol)
    (by first | mem_step | simp [mosMod]))
  have hrow := gsRow_meets (hmo.get (n := "gsRow") (b := fun idx => gsRow (idx "gsCol"))
    (by first | mem_step | simp [mosMod])) hcol
  have htris := gsTris_meets (hmo.get (n := "gsTris") (b := fun idx => gsTris (idx "gsRow"))
    (by first | mem_step | simp [mosMod])) hrow
  have hold := gsOldE_meets (w := w) (hmo.get (n := "gsOldE") (b := fun _ => gsOldE)
    (by first | mem_step | simp [mosMod]))
  have hgsb := gsBuild_meets (hmo.get (n := "gsBuild")
    (b := fun idx => gsBuild (idx "gsTris") (idx "gsOldE")) (by first | mem_step | simp [mosMod])) htris hold
  -- Lemmas 5.4, 5.5, 5.7 and 5.11
  obtain ⟨hsm, hbg⟩ := lfMod_meets hw ha hincP hcen hlf
  have hshr := shMod_meets hw ha hincP hcen hlf hsh
  have huct := ucMod_meets (w := w) ha huc
  have hcp := copy_meets (w := w) (arrayMod_get ha (n := "copy") (by first | mem_step | simp [arrayMod]))
  -- the procedures of the driver
  have hcpi := cmPiP_meets (w := w) (hp.get (n := "cmPiP") (b := fun _ => cmPiP)
    (by first | mem_step | simp [bodlRecMod]))
  have hced := cmEdges_meets (w := w) (hp.get (n := "cmEdges") (b := fun _ => cmEdges)
    (by first | mem_step | simp [bodlRecMod]))
  have hcmb := cmBuild_meets (hp.get (n := "cmBuild")
    (b := fun idx => cmBuild (idx "cmPiP") (idx "cmEdges")) (by first | mem_step | simp [bodlRecMod])) hcpi hced
  have hmark := elMark_meets (w := w) (hp.get (n := "elMark") (b := fun _ => elMark)
    (by first | mem_step | simp [bodlRecMod]))
  have hphi := elPhiP_meets (w := w) (hp.get (n := "elPhiP") (b := fun _ => elPhiP)
    (by first | mem_step | simp [bodlRecMod]))
  have helb := elBuild_meets (hp.get (n := "elBuild")
    (b := fun idx => elBuild (idx "elMark") (idx "elPhiP") (idx "gsBuild"))
    (by first | mem_step | simp [bodlRecMod])) hmark hphi hgsb
  have hips := ipSplit_meets (w := w) (hp.get (n := "ipSplit") (b := fun _ => ipSplit)
    (by first | mem_step | simp [bodlRecMod]))
  have hlfa := lfAny_meets (hp.get (n := "lfAny")
    (b := fun idx => lfAny (idx "smLift") (idx "bgLift")) (by first | mem_step | simp [bodlRecMod])) hsm hbg
  have htl := bodlTail_meets (hp.get (n := "bodlTail")
    (b := fun idx => bodlTail (idx "imp") (idx "shrink") (idx "copy")) (by first | mem_step | simp [bodlRecMod]))
    himp hshr hcp
  have hbmt := bmt_meets (hp.get (n := "bmt") (b := fun idx => bmt (idx "ucTD") (idx "bodlTail"))
    (by first | mem_step | simp [bodlRecMod])) huct htl
  have hbjt := bjt_meets (hp.get (n := "bjt") (b := fun idx => bjt (idx "lfAny") (idx "bodlTail"))
    (by first | mem_step | simp [bodlRecMod])) hlfa htl
  have hrec := bodlRec_meets (hp.get (n := "bodlRec")
    (b := fun idx => bodlRec (idx "mos") (idx "brM") (idx "brI")) (by first | mem_step | simp [bodlRecMod])) hmos
    (fun N ih => brM_meets (hp.get (n := "brM")
      (b := fun idx => brM (idx "cmBuild") (idx "niSparsifier") (idx "bodlRec") (idx "bmt"))
      (by first | mem_step | simp [bodlRecMod])) hcmb hspar ih hbmt)
    (fun N ih => brI_meets (hp.get (n := "brI") (b := fun idx => brI (idx "ipSplit") (idx "brJ"))
      (by first | mem_step | simp [bodlRecMod])) hips
      (brJ_meets (hp.get (n := "brJ")
        (b := fun idx => brJ (idx "elBuild") (idx "niSparsifier") (idx "bodlRec") (idx "bjt"))
        (by first | mem_step | simp [bodlRecMod])) helb hspar ih hbjt))
  exact ml41_meets (hp.get (n := "ml41") (b := fun idx => ml41 (idx "niSparsifier") (idx "bodlRec"))
    (by first | mem_step | simp [bodlRecMod])) hspar hrec

end MinorDecomp

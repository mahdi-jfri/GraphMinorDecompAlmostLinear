module

public import MinorDecomp.Lean.ML44Bound
public import MinorDecomp.Lean.MainLemmaSpecs
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.4 in the form of a stage

The stage spec of Main Lemma 4.4 (`ml44Spec`, `MainLemmaSpecs.lean`) gives the store, `k`, `s`,
`capN` and a scratch area of `R` zero words. The program `upMain` (`UpWLMain.lean`) needs its
work areas laid out, two arrays of `capN` words, a scratch list of at least `saBound` words, and a
tank of `tk (4|E(G)| + 1)` words. The program `ml44Wrap` lays them out in the scratch area, in this
order:

* the descriptor and the arrays of the work areas (`ml44Lay`, from `sc` to `e`);
* the order of the nodes and the marks of `P` (`capN` words each), and two words;
* half of the rest for the scratch list, and the other half for the tank.

The halves are long enough once `R` exceeds twice the tank and the scratch list, which the time
bound of the stage gives. This file proves the step from `upMain` to `ml44Wrap`
(`ml44Wrap_meets`), with the sizes as hypotheses; `ML44Main.lean` checks the sizes.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState DownWL HGraph

/-! ## The work areas meet `UpWd.Ok` -/

lemma ml44Wd_nrS (k s E sc : ℕ) : (ml44Wd k s E sc).nrS = ml44nrS k s := rfl
lemma ml44Wd_niS (k s E sc : ℕ) : (ml44Wd k s E sc).niS = ml44niS k s := rfl
lemma ml44Wd_nvS (k s E sc : ℕ) : (ml44Wd k s E sc).nvS = ml44nvS k s := rfl
lemma ml44Wd_noS (k s E sc : ℕ) : (ml44Wd k s E sc).noS = ml44noS k s := rfl
lemma ml44Wd_AM (k s E sc : ℕ) : (ml44Wd k s E sc).AM = ml44AM k s := rfl
lemma ml44Wd_L (k s E sc : ℕ) : (ml44Wd k s E sc).L = ml44L k := rfl
lemma ml44Wd_T (k s E sc : ℕ) : (ml44Wd k s E sc).T = ml44T k s := rfl
lemma ml44Wd_s1 (k s E sc : ℕ) : (ml44Wd k s E sc).s1 = upBound s k := rfl
lemma ml44L_mul_T (k s : ℕ) : ml44L k * ml44T k s = ml44LT k s := rfl

/-- **The work areas of `ml44Wd` are right** (`UpWd.Ok`) when the sizes fit (`ml44Fits`). -/
lemma ml44Wd_ok {w k s E sc : ℕ} (hfit : ml44Fits w k s E sc) :
    (ml44Wd k s E sc).Ok w k s sc E := by
  obtain ⟨hbig, -, -, htop⟩ := hfit
  have hend := ml44Wd_end k s E sc
  simp only [ml44Wd] at hend
  rw [← ml44Wd_big k s E sc] at hbig
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, hbig, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · show ml44sQ k s = 2 * k * (2 * k) * ml44T k s
    unfold ml44sQ ml44sI; ring
  all_goals
    try simp only [ml44Wd_nrS, ml44Wd_niS, ml44Wd_nvS, ml44Wd_noS, ml44Wd_AM,
      ml44Wd_L, ml44Wd_T, ml44Wd_s1, ml44L_mul_T]
    try simp only [ml44Wd]
    wr_omega

/-! ## The scratch area cut into parts -/

/-- The scratch area of the stage, cut into the parts that `ml44Wrap` uses: the descriptor (43
words), the cell `frP`, the work areas (`a` words), the arrays `q` and `ps` (`n` words each), the
two words `o2`, the scratch list (`H` words) and the tank of `upMain` (`Rt` words). The credits of
the cells before the tank go to the garbage. -/
lemma ml44_tank_split (sc a n H Rt R : ℕ) (hR : 44 + a + n + n + 2 + H + Rt = R) :
    Assn.tank sc R ≤ Assn.free sc 43 * (sc + 43 ↦ 0) * Assn.free (sc + 44) a *
      Assn.list (sc + 44 + a) (List.replicate n 0) *
      Assn.list (sc + 44 + a + n) (List.replicate n 0) *
      ((sc + 44 + a + n + n ↦ 0) * (sc + 44 + a + n + n + 1 ↦ 0)) *
      Assn.list (sc + 44 + a + n + n + 2) (List.replicate H 0) *
      Assn.tank (sc + 44 + a + n + n + 2 + H) Rt * Assn.gc := by
  subst hR
  refine le_trans (Assn.tank_take sc (44 + a + n + n + 2 + H) Rt) (le_of_eq ?_)
  have e44 : Assn.free sc 44 = Assn.free sc 43 * Assn.free (sc + 43) 1 := Assn.free_add' sc 43 1
  rw [show Assn.list sc (List.replicate (44 + a + n + n + 2 + H) 0) =
      Assn.free sc (44 + a + n + n + 2 + H) from rfl, Assn.free_add' sc (44 + a + n + n + 2) H,
    Assn.free_add' sc (44 + a + n + n) 2, Assn.free_add' sc (44 + a + n) n,
    Assn.free_add' sc (44 + a) n, Assn.free_add' sc 44 a, e44, ml44_free_one, ml44_free_two]
  simp only [Assn.free, Nat.add_assoc]

/-- The work areas hold no debt. -/
instance Affine.upWdAreas {wd : UpWd} {E : ℕ} : Affine (wd.areas E) := by
  constructor
  unfold UpWd.areas UpWd.areasK UpWd.sharedBufs UpWd.kpOnlyBufs UpWd.splitCommonBufs UpWd.partOnlyBufs
  repeat' (first
    | (apply Assn.noDebt_iSup; intro _)
    | apply Assn.NoDebt.mul
    | exact Assn.noDebt_pure _
    | exact Assn.noDebt_list _ _
    | exact Assn.noDebt_pointsTo _ _)

/-! ## The program -/

/-- **The stage of Main Lemma 4.4.** It lays out the work areas of `upMain` at the start of the
scratch area (`layP`), puts the arrays `q` and `ps` and the two words `o2` after them, cuts the
rest in two halves, a scratch list and a tank, and runs `upMain` (`upP`). -/
wram_def ml44Wrap (layP upP : ℕ) (descP, k, s, capN, sc, R) {
  e := layP(k, s, capN, sc)
  psP := e + capN
  o2P := psP + capN
  tcP := o2P + 2
  rem := (sc + R) - tcP
  h := rem / 2
  fr := tcP + h
  mem[sc + 43] := fr
  z := upP(descP, e, psP, sc, tcP, o2P)
  return 0
}

/-- `upBound (dwBound k) k ≤ ml44S 300 k`: the bound on the torsos of the output. -/
lemma ml44_upBound_le (k : ℕ) : upBound (dwBound k) k ≤ ml44S 300 k := by
  have h := upBound_add_two_le (c := 6) (by norm_num) (dwBound_add_two_le k)
  have h2 : 2 ^ ((6 + 3) * (k + 1)) ≤ 2 ^ (300 * (k + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by wr_omega)
  unfold ml44S; wr_omega

set_option maxHeartbeats 2000000 in
/-- **Main Lemma 4.4 as a stage**: `ml44Wrap` meets the stage spec `ml44Spec` with the input of
Main Lemma 4.3 (`dwBound`) and the constant `300`, given the layout and `upMain`. -/
theorem ml44Wrap_meets {w : ℕ} {p : Program} {f layP upP : ℕ}
    (hp : p.procs[f]? = some (ml44Wrap layP upP))
    (hlay : Meets w p layP ((ml44LaySpec w).withCost fun x _ => 100 * x.1 + 700))
    (hup : 1 < 2 ^ w →
      Meets w p upP ((upMainSpec w).withCost fun x _ => upMainCost x.k x.G x.wd)) :
    Meets w p f ((ml44Spec w dwBound 300).withCost fun x _ => ml44Bound 300 x) := by
  sep_enter ⟨G, L, k, s, S, M, R⟩ with hk h3 hs hpre hAd hU hcap hBM hBR hsc
  subst hs
  have hw : 1 < 2 ^ w := by have := hcap.wN; wr_omega
  have hupM := hup hw
  clear hup
  have hUE : S.hg.capE = S.capN := hU.2.2.2.1
  have hcs : S.capSum = 6 * S.capN := hU.capSum_eq
  have hnc := hcap.nCap
  have hwN := hcap.wN
  have hdw := dwBound_add_two_le k
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ml44_sizes hk (dwBound k) S.capN
  have hY := ml44_pow_le k
  have hsplit := ml44_exp_split k
  have hEs : G.edges.card ≤ G.size := Nat.le_add_right _ _
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ (288 * (k + 1) ^ 2) * (G.edges.card + 1) := ⟨_, rfl⟩
  have hYW : 2 ^ (288 * (k + 1) ^ 2) ≤ W := by
    rw [hW]; exact Nat.le_mul_of_pos_right _ (by wr_omega)
  have hBW : 4096 * W ≤ ml44Bound 300 ⟨G, L, k, dwBound k, S, M, R⟩ := by
    rw [hW]
    calc 4096 * (2 ^ (288 * (k + 1) ^ 2) * (G.edges.card + 1))
        = (4096 * 2 ^ (288 * (k + 1) ^ 2)) * (G.edges.card + 1) := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 ^ (300 * (k + 1) ^ 2) * (G.size + 1) := Nat.mul_le_mul hsplit (by wr_omega)
  generalize hBe : ml44Bound 300 ⟨G, L, k, dwBound k, S, M, R⟩ = B at hBW hBM hBR ⊢
  have hfit : ml44Fits w k (dwBound k) S.capN sc := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> wr_omega
  have hOk : (ml44Wd k (dwBound k) S.capN sc).Ok w k (dwBound k) sc S.hg.capE := by
    rw [hUE]; exact ml44Wd_ok hfit
  have e288 : 32 * (6 + 3) * (k + 1) ^ 2 = 288 * (k + 1) ^ 2 := by ring
  have hcost := upMainCost_le_exp (c := 6) G hOk hk (by norm_num) hdw
  have hroom := upRoomAll_le_exp (c := 6) G hOk hk (by norm_num) hdw
  have htank := upTank_le_exp (c := 6) G hOk hk (by norm_num) hdw
  rw [e288, ← hW] at hcost hroom htank
  have hsa : saBound k G ≤ W := by
    unfold saBound; rw [hW]
    exact Nat.mul_le_mul (b6.trans hY) (by wr_omega)
  have hpre' : UpPre G k (dwBound k) S := hpre
  have hAr : Assn.free (sc + 44) (ml44AS k (dwBound k) S.capN) ≤
      (ml44Wd k (dwBound k) S.capN sc).areas S.hg.capE := by
    rw [hUE]; exact ml44_areas _ _ _ _
  have hRsum : 44 + ml44AS k (dwBound k) S.capN + S.capN + S.capN + 2 +
      (sc + R - (sc + 44 + ml44AS k (dwBound k) S.capN + S.capN + S.capN + 2)) / 2 +
      ((sc + R - (sc + 44 + ml44AS k (dwBound k) S.capN + S.capN + S.capN + 2)) -
        (sc + R - (sc + 44 + ml44AS k (dwBound k) S.capN + S.capN + S.capN + 2)) / 2) = R := by
    wr_omega
  sep_apply (ml44_tank_split sc _ _ _ _ R hRsum)
  sep_apply hAr
  sep_step from ((k, dwBound k, S.capN, sc) : ℕ × ℕ × ℕ × ℕ)
  subst_vars
  iterate 6 sep_step
  subst_vars
  sep_step
  have hfrP : ∀ v, ((sc + 43 ↦ v) : Assn) ≤ ((ml44Wd k (dwBound k) S.capN sc).frP ↦ v) :=
    fun _ => le_rfl
  sep_apply (hfrP (sc + 44 + ml44AS k (dwBound k) S.capN + S.capN + S.capN + 2 +
      (sc + R - (sc + 44 + ml44AS k (dwBound k) S.capN + S.capN + S.capN + 2)) / 2))
  sep_step from (⟨G, L, k, dwBound k, S, List.replicate S.capN 0, ml44Wd k (dwBound k) S.capN sc,
    M, sc + 44 + ml44AS k (dwBound k) S.capN + S.capN + S.capN + 2 +
      (sc + R - (sc + 44 + ml44AS k (dwBound k) S.capN + S.capN + S.capN + 2)) / 2,
    sc + R - (sc + 44 + ml44AS k (dwBound k) S.capN + S.capN + S.capN + 2) -
      (sc + R - (sc + 44 + ml44AS k (dwBound k) S.capN + S.capN + S.capN + 2)) / 2,
    List.replicate ((sc + R - (sc + 44 + ml44AS k (dwBound k) S.capN + S.capN + S.capN + 2)) / 2)
      0⟩ : UpMainIn)
  have hmix : MixedOut G k (ml44S 300 k) S' := by
    obtain ⟨hVA, hO⟩ := h_1; exact hO.mixedOut (ml44_upBound_le k)
  have hres : DwRes L w S (ml44Bound 300 ⟨G, L, k, dwBound k, S, M, R⟩) S' :=
    h_2.mono (by wr_omega)
  sep_run

end MinorDecomp

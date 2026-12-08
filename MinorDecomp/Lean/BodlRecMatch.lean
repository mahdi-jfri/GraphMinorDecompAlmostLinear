module

public import MinorDecomp.Lean.BodlRecSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1, Case 1: a large matching

`brM` is Case 1 of one round of Main Lemma 4.1 (proof of `the:highlevel:bodl`). Lemma
5.8 found the matching `M = mmRun E(G)` with `n ≤ 64 k³ |V(M)|`. The program
1. writes `π` and `G' = G / M` (`cmBuild`),
2. computes a `k`-sparsifier `G''` of `G'` with at most `k |V(G')|` edges (`niSparsifier`),
3. calls `bodlRec` on `G''`, which has `n - |M|` vertices, for a `k`-lean tree decomposition
   `T'` of `G''`; by Lemma 5.2 it is also one of `G'`,
4. lifts `T'` to a `(2k, k)`-unbreakable tree decomposition `T` of `G` with adhesion size
   `≤ 2k` (Lemma 5.7, `ucTD`),
5. runs `𝒜` on `G` and `T`, then Lemma 5.11 (`bodlTail`).

The graph `G / M` keeps loops and parallel edges, so it is built without the radix sort of the
paper: the sparsifier accepts such graphs.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

set_option maxHeartbeats 4000000 in
/-- The end of Case 1: Lemma 5.7, `𝒜` and Lemma 5.11. -/
theorem bmt_meets {w : ℕ} {RT : ℕ → ℕ} {p : Program} {f uct tl : ℕ}
    (hp : p.procs[f]? = some (bmt uct tl))
    (huct : Meets w p uct ((ucTDSpec w).withCost fun x _ =>
      ucTDCost x.G.n x.G'.n x.D.encode.length))
    (htl : Meets w p tl ((tlSpec w RT).withCost fun x _ => tlCost (RT x.k) x.G x.T x.k)) :
    Meets w p f ((bmtSpec w RT).withCost fun x _ => bmtCost (RT x.k) x.k x.G.n x.G.m
      (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2)) := by
  sep_enter x with hG hk hL hDl hDL hgew hpmw hdw huw hobw hXw
  have hE : ∀ e ∈ x.G.edges, e.1 ≠ e.2 := hG.2.1
  obtain ⟨hMG, hnd, -⟩ := mmRun_spec hE
  have hM : x.G.IsMatching (mmRun x.G.edges).toFinset :=
    isMatching_of_mmVerts hMG (fun e he => hE e (hMG e he)) hnd
  have hvlt := mmVerts_lt hG.1 hMG
  have hcm := cm_isContractMatching hG.1 hnd hvlt
  have hG'n : (cmGraph x.G (mmVerts (mmRun x.G.edges))).n = x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 := rfl
  have hk4 : x.k + 4 ≤ (x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hW0 : u + ((x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) +
      1) + 2 * ((x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1)) +
      (22 * RT x.k * (x.G.n + x.G.m + 2 * ((x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1))) +
        2 * x.G.n + 10)) < 2 ^ w := huw
  sep_apply list_encode_two ge x.G
  sep_step
  try subst n
  sep_step
  try subst m
  sep_step
  rb_side wr_omega
  have h22 : 22 * RT x.k ≤ 22 * RT x.k * (x.G.n + x.G.m + 2 * L1) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hW1 : u + ((x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) +
      1) + 2 * L1 + (22 * RT x.k * (x.G.n + x.G.m + 2 * L1) + 2 * x.G.n + 10)) < 2 ^ w := by
    rw [hL1]; exact hW0
  sep_step
  rb_side wr_omega
  sep_step
  rb_side wr_omega
  sep_apply (list_encode_two ge x.G).symm
  -- Lemma 5.7
  sep_apply rb_rep u (show bmtZ (RT x.k) x.k x.G.n x.G.m (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) =
      (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 1) +
      2 * L1 + (22 * RT x.k * (x.G.n + x.G.m + 2 * L1) + 2 * x.G.n + 10) by
    rw [hL1]; rfl)
  sep_apply rb_cut3 (W := u)
    (a1 := x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 1)
    (a2 := 2 * L1) (a3 := 22 * RT x.k * (x.G.n + x.G.m + 2 * L1) + 2 * x.G.n + 10)
    (b2 := t) (b3 := a) (by wr_omega) (by wr_omega)
  sep_apply rb_rep u (show x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) +
      (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 1 = (cmGraph x.G (mmVerts (mmRun x.G.edges))).n + (cmGraph x.G (mmVerts (mmRun x.G.edges))).n +
      (cmGraph x.G (mmVerts (mmRun x.G.edges))).n + 1 from rfl)
  sep_apply Assn.list_append d x.D.encode (List.replicate
    ((x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1) - x.D.encode.length) 0)
  sep_step from (⟨x.G, (mmRun x.G.edges).toFinset, cmGraph x.G (mmVerts (mmRun x.G.edges)), cmPiL x.G.n (mmVerts (mmRun x.G.edges)), x.k, x.D,
    2 * L1⟩ : UcTDArg)
  rb_side rfl
  rb_side (exact length_cmPiL _ _)
  rb_side (exact hG.1)
  rb_side (exact hM)
  rb_side (exact hcm)
  rb_side (exact hDl)
  rb_side (rw [hG'n]; wr_omega)
  rb_side wr_omega
  clear huct
  have hTt : (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D).IsTreeDecomposition x.G := by
    with_reducible assumption
  have hTu : (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D).IsUnbreakable x.G (2 * x.k) x.k := by
    with_reducible assumption
  have hTa : ∀ s t : Fin (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D).k,
      (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D).tree.Adj s t →
      ((uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D).bag s ∩
        (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D).bag t).card ≤ 2 * (x.k - 1) := by
    with_reducible assumption
  have hTs : (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D).encode.length ≤ 2 * x.D.encode.length := by
    with_reducible assumption
  have hq : q = (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D).encode.length := by
    with_reducible assumption
  subst hq
  -- `𝒜` and Lemma 5.11
  have hsz : impSize x.G (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D) =
      x.G.n + x.G.m + (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D).encode.length := by
    simp [impSize, Graph.size]
  have hQle : RT x.k * impSize x.G (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D) ≤
      RT x.k * (x.G.n + x.G.m + 2 * L1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h22' : 22 * RT x.k * (x.G.n + x.G.m + 2 * L1) =
      22 * (RT x.k * (x.G.n + x.G.m + 2 * L1)) := by ring
  have htlZ : tlZ (RT x.k) x.G (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D) ≤
      22 * RT x.k * (x.G.n + x.G.m + 2 * L1) + 2 * x.G.n + 10 := by
    unfold tlZ; wr_omega
  sep_apply Assn.list_append t (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D).encode
    (List.replicate (2 * L1 - (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D).encode.length) 0)
  sep_apply rb_cut2 (W := a) htlZ
  sep_step from (⟨x.G, uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D, x.k, x.L⟩ : TlArg)
  rb_side (exact hG)
  rb_side (exact hTt)
  rb_side (exact hTu)
  rb_side (exact fun s t' hst => (hTa s t' hst).trans (by wr_omega))
  rb_side (rw [hsz]; wr_omega)
  rb_side wr_omega
  clear htl
  have hc : ucTDCost x.G.n (cmGraph x.G (mmVerts (mmRun x.G.edges))).n x.D.encode.length +
      tlCost (RT x.k) x.G (uncTD (cmPiL x.G.n (mmVerts (mmRun x.G.edges))) x.G.n x.D) x.k + 100 ≤
      bmtCost (RT x.k) x.k x.G.n x.G.m (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) := by
    unfold bmtCost tlCost ucTDCost
    rw [hG'n, ← hL1]
    wr_omega
  sep_run
  all_goals try sep_entail
  all_goals try (refine ms_le_gc ?_)
  all_goals wr_omega

set_option maxHeartbeats 8000000 in
/-- Case 1 of one round of Main Lemma 4.1, for the calls of `bodlRec` on graphs with fewer than
`N` vertices. -/
theorem brM_meets {w : ℕ} {RT : ℕ → ℕ} {N : ℕ} {p : Program} {f cmb spar rec bt : ℕ}
    (hp : p.procs[f]? = some (brM cmb spar rec bt))
    (hcmb : Meets w p cmb ((cmBuildSpec w).withCost fun x _ => 50 * x.1.n + 80 * x.1.m + 100))
    (hspar : Meets w p spar ((niSparsifierSpec w).withCost fun x _ =>
      niSparsifierCost x.1.n x.1.m))
    (hrec : Meets w p rec ((brSpecC w RT).below brMeasure N))
    (hbt : Meets w p bt ((bmtSpec w RT).withCost fun x _ => bmtCost (RT x.k) x.k x.G.n x.G.m
      (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2))) :
    Meets w p f ((bmSpec w RT N).withCost fun x _ => bmCost (RT x.k) x.k x.G) := by
  sep_enter x with hG hk hm hL hc2 hN hgew hmtw hWw hobw
  have hE : ∀ e ∈ x.G.edges, e.1 ≠ e.2 := hG.2.1
  obtain ⟨hMG, hnd, -⟩ := mmRun_spec hE
  have hvlt := mmVerts_lt hG.1 hMG
  have hvn := length_le_of_nodup hnd hvlt
  have hcm := cm_isContractMatching hG.1 hnd hvlt
  have hG'v : (cmGraph x.G (mmVerts (mmRun x.G.edges))).IsValid := hcm.1
  have hG'm := cmGraph_m x.G (mmVerts (mmRun x.G.edges))
  have hG'n : (cmGraph x.G (mmVerts (mmRun x.G.edges))).n = x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 := rfl
  clear hcm hMG hnd hvlt hE
  have hk4 : x.k + 4 ≤ (x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hA : bmZ (RT x.k) x.k x.G.n x.G.m (mmVerts (mmRun x.G.edges)).length =
      x.G.n + (2 + (x.G.m + x.G.m)) + (13 * x.G.m + 8 * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 8) +
      (x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1) +
      bmtZ (RT x.k) x.k x.G.n x.G.m (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) +
      brZ (RT x.k) x.k (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) := by
    unfold bmZ bmA bmL1 bmtZ niSparsifierTank; wr_omega
  rw [hA] at hWw
  have hW0 : W + (x.G.n + (2 + (x.G.m + x.G.m)) + (13 * x.G.m + 8 * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 8) +
      (x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1) +
      ((x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 1) +
        2 * ((x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1)) +
        (22 * RT x.k * (x.G.n + x.G.m + 2 * ((x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1))) +
          2 * x.G.n + 10)) +
      brZ (RT x.k) x.k (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2)) < 2 ^ w := hWw
  sep_apply rb_rep W hA
  sep_apply list_encode_two ge x.G
  sep_step
  try subst n
  sep_step
  try subst m
  sep_step
  rb_side wr_omega
  try subst n2
  sep_step
  rb_side wr_omega
  have h22 : 22 * RT x.k ≤ 22 * RT x.k * (x.G.n + x.G.m + 2 * L1) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hW1 : W + (x.G.n + (2 + (x.G.m + x.G.m)) + (13 * x.G.m + 8 * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 8) +
      L1 + ((x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 1) +
        2 * L1 + (22 * RT x.k * (x.G.n + x.G.m + 2 * L1) + 2 * x.G.n + 10)) +
      brZ (RT x.k) x.k (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2)) < 2 ^ w := by
    rw [hL1]; exact hW0
  sep_step
  rb_side wr_omega
  sep_step
  rb_side wr_omega
  sep_step
  rb_side wr_omega
  try subst u
  sep_step
  rb_side wr_omega
  have hB : bmtZ (RT x.k) x.k x.G.n x.G.m (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) =
      (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 1) +
        2 * L1 + (22 * RT x.k * (x.G.n + x.G.m + 2 * L1) + 2 * x.G.n + 10) := by
    rw [hL1]; rfl
  sep_apply rb_cut6 (W := W) (a1 := x.G.n) (a2 := 2 + (x.G.m + x.G.m))
    (a3 := 13 * x.G.m + 8 * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 8)
    (a4 := (x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1))
    (a5 := bmtZ (RT x.k) x.k x.G.n x.G.m (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2))
    (a6 := brZ (RT x.k) x.k (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2)) (b2 := W + x.G.n) (b3 := sp) (b4 := d)
    (b5 := d + L1) (b6 := b) rfl (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
  sep_apply (list_encode_two ge x.G).symm
  -- `G / M`
  sep_step from ((x.G, (mmVerts (mmRun x.G.edges))) : Graph × List ℕ)
  rb_side wr_omega
  rb_side (exact hG.1)
  clear hcmb
  -- the sparsifier
  rb_tank sp (13 * x.G.m + 8 * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 8)
  sep_apply (show Assn.tank sp (13 * x.G.m + 8 * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 8) =
      Assn.tank sp (niSparsifierTank (cmGraph x.G (mmVerts (mmRun x.G.edges))).n (cmGraph x.G (mmVerts (mmRun x.G.edges))).m + 0) by
    congr 1; rw [hG'n, hG'm]; unfold niSparsifierTank; wr_omega)
  sep_step from ((cmGraph x.G (mmVerts (mmRun x.G.edges)), x.k, 0) : Graph × ℕ × ℕ)
  rb_side wr_omega
  rb_side (exact hG'v)
  rb_side (rw [hG'n, hG'm]; unfold niSparsifierTank; wr_omega)
  clear hspar
  sep_apply tl_tank_zero (sp + niSparsifierTank (cmGraph x.G (mmVerts (mmRun x.G.edges))).n (cmGraph x.G (mmVerts (mmRun x.G.edges))).m)
  simp only [niSparsifierAssn]
  sep_norm
  have hG''s := h
  have hG''p := h_1
  have hG''m := h_2
  clear h h_1 h_2 h_3
  have hG''n : G'.n = x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 := by rw [hG''p.1.1, hG'n]
  -- the recursive call
  sep_apply rb_rep b (show brZ (RT x.k) x.k (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) = brZ (RT x.k) x.k G'.n by
    rw [hG''n])
  have hLe : (x.k + 4) * (G'.n + 1) ≤ (x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1) := by
    rw [hG''n]
  have hGm : G'.m ≤ x.k * G'.n := by rw [hG''n]; exact hG''m
  sep_step from (⟨G', x.k, (x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1)⟩ : BrArg)
  rb_side (show G'.n < N; wr_omega)
  rb_side (exact hG''s)
  rb_side (exact hLe)
  rb_side (exact hGm)
  rb_side (rw [hG''n]; wr_omega)
  rb_side wr_omega
  clear hrec
  have hDl : D.IsLean (cmGraph x.G (mmVerts (mmRun x.G.edges))) x.k :=
    TreeDecomp.IsLean.of_isSparsifier hG'v hG''p (by with_reducible assumption)
  have hDL : D.encode.length ≤ (x.k + 4) * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2 + 1) := by
    have : D.encode.length ≤ (x.k + 4) * (G'.n + 1) := by with_reducible assumption
    rw [← hG''n]; exact this
  -- the end of Case 1
  sep_step from (⟨x.G, x.k, D, x.L⟩ : BmtArg)
  rb_side (exact hG)
  rb_side (exact hDl)
  rb_side wr_omega
  clear hbt
  have hc : (50 * x.G.n + 80 * x.G.m + 100) +
      niSparsifierTank (cmGraph x.G (mmVerts (mmRun x.G.edges))).n (cmGraph x.G (mmVerts (mmRun x.G.edges))).m +
      niSparsifierCost (cmGraph x.G (mmVerts (mmRun x.G.edges))).n (cmGraph x.G (mmVerts (mmRun x.G.edges))).m + brCost (RT x.k) x.k G'.n +
      bmtCost (RT x.k) x.k x.G.n x.G.m (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 900 ≤
      bmCost (RT x.k) x.k x.G := by
    rw [hG'n, hG'm, hG''n]
    unfold bmCost bmC bmL1 bmtCost
    wr_omega
  have hT : niSparsifierTank (cmGraph x.G (mmVerts (mmRun x.G.edges))).n (cmGraph x.G (mmVerts (mmRun x.G.edges))).m =
      13 * x.G.m + 8 * (x.G.n - (mmVerts (mmRun x.G.edges)).length / 2) + 8 := by
    rw [hG'n, hG'm]; unfold niSparsifierTank; wr_omega
  sep_run
  all_goals try sep_entail
  all_goals try (refine ms_le_gc ?_)
  all_goals wr_omega

end MinorDecomp

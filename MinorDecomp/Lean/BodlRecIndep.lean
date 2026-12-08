module

public import MinorDecomp.Lean.BodlRecSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1, Case 2: many simplicial vertices

Lemma 5.8 found an independent set `I` of `I_k`-simplicial vertices of degree at most `4k`, with
`n ≤ 4 |I|` (proof of `the:highlevel:bodl`, Case 2). The program `brI` splits `I`
into the vertices of degree `< k` and the others (`ipSplit`), and keeps the larger part `I'`.
Then `brJ`
1. builds `G' = G * I'` and its two maps (`elBuild`),
2. computes a `k`-sparsifier `G''` of `G'` with at most `k |V(G')|` edges (`niSparsifier`),
3. calls `bodlRec` on `G''`, which has `n - |I'|` vertices, for a `k`-lean tree decomposition
   `T'` of `G''`; by Lemma 5.2 it is also one of `G'`,
4. lifts `T'` to a `(k, k)`-unbreakable tree decomposition `T` of `G` with adhesion size `< k`
   (Lemma 5.4 or 5.5, `lfAny`),
5. runs `𝒜` on `G` and `T`, then Lemma 5.11 (`bodlTail`).

As in Lemma 5.8, the graph `G * I'` has an edge for each ordered pair of neighbours of a vertex of
`I'`, so it is built without the radix sort of the paper.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

set_option maxHeartbeats 4000000 in
/-- The end of Case 2: Lemma 5.4 or 5.5, `𝒜` and Lemma 5.11. -/
theorem bjt_meets {w : ℕ} {RT : ℕ → ℕ} {p : Program} {f lfa tl : ℕ}
    (hp : p.procs[f]? = some (bjt lfa tl))
    (hlfa : Meets w p lfa ((lfAnySpec w).withCost fun x _ => lfAnyCost x.1))
    (htl : Meets w p tl ((tlSpec w RT).withCost fun x _ => tlCost (RT x.k) x.G x.T x.k)) :
    Meets w p f ((bjtSpec w RT).withCost fun x _ =>
      bjtCost (RT x.k) x.k x.G.n x.G.m x.I.length) := by
  sep_enter x with hG hk hL hnd hind hsimp hsm hbg hDl hDL hgew hWw hdw huw hobw hXw
  have hIn := lt_of_indep hind
  have hlen := length_elPhi hnd hIn
  have hKn : x.I.length ≤ x.G.n := length_le_of_nodup hnd hIn
  have hdeg : ∀ v ∈ x.I, (incNbrList x.G v).length ≤ 4 * x.k := fun v hv => by
    rw [← card_nbrFinset_eq hG (hIn v hv)]; exact (hsimp v hv).2
  have hGsn : (gsGraph x.G (elPhi x.G.n x.I) x.k).n = (x.G.n - x.I.length) := by rw [← hlen]; rfl
  have hDk := TreeDecomp.k_le_encode x.D
  have hk4 : x.k + 4 ≤ (x.k + 4) * (x.G.n - x.I.length + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hW0 : u + ((x.G.n + 6 * x.G.m + 21 * ((x.k + 4) * (x.G.n - x.I.length + 1)) + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15) +
      ((x.k + 4) * (x.G.n - x.I.length + 1) + 2 * x.G.m + 4 * x.I.length) +
      (22 * RT x.k * (x.G.n + x.G.m + ((x.k + 4) * (x.G.n - x.I.length + 1) + 2 * x.G.m + 4 * x.I.length)) + 2 * x.G.n + 10)) <
      2 ^ w := huw
  sep_apply list_encode_two ge x.G
  sep_step
  try subst n
  sep_step
  try subst m
  sep_step
  rb_side wr_omega
  sep_step
  rb_side wr_omega
  have h22 : 22 * RT x.k ≤ 22 * RT x.k * (x.G.n + x.G.m + L3) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hW1 : u + ((x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15) + L3 +
      (22 * RT x.k * (x.G.n + x.G.m + L3) + 2 * x.G.n + 10)) < 2 ^ w := by
    rw [hL3, hL1]; wr_omega
  sep_step
  rb_side wr_omega
  sep_step
  rb_side wr_omega
  sep_apply (list_encode_two ge x.G).symm
  -- Lemma 5.4 or 5.5
  sep_apply rb_rep u (show bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length =
      (x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15) + L3 +
      (22 * RT x.k * (x.G.n + x.G.m + L3) + 2 * x.G.n + 10) by
    rw [hL3, hL1]; rfl)
  sep_apply rb_cut3 (W := u)
    (a1 := x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15) (a2 := L3)
    (a3 := 22 * RT x.k * (x.G.n + x.G.m + L3) + 2 * x.G.n + 10) (b2 := t) (b3 := t + L3)
    (by wr_omega) (by wr_omega)
  have hbz := bgLiftZ_le x.G x.D (gsGraph x.G (elPhi x.G.n x.I) x.k).n x.I.length
  have hle : bgLiftZ x.G x.D (gsGraph x.G (elPhi x.G.n x.I) x.k).n x.I.length ≤
      x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15 := by wr_omega
  sep_apply rb_cut2 (W := u) hle
  sep_apply Assn.list_append (W + x.G.n + x.G.n + x.G.n) (elPhi x.G.n x.I)
    (List.replicate (x.G.n - elCnt x.I x.G.n) 0)
  sep_apply Assn.list_append d x.D.encode
    (List.replicate ((x.k + 4) * (x.G.n - x.I.length + 1) - x.D.encode.length) 0)
  sep_step from ((⟨x.G, (gsGraph x.G (elPhi x.G.n x.I) x.k), elPhi x.G.n x.I, elPsiL x.G.n x.I, x.I, x.k, x.D, L3⟩ : SmLiftArg),
    x.fl)
  rb_side wr_omega
  rb_side (exact ⟨hG, hnd, hind, fun v hv => (hsimp v hv).1, hsm, hbg,
    el_isElimIndep hG hind hdeg, hDl, rfl, length_elPsiL _ _, fun v hv hvI => el_psi hv hvI⟩)
  clear hlfa
  have hTt : D'.IsTreeDecomposition x.G := by with_reducible assumption
  have hTu : D'.IsUnbreakable x.G x.k x.k := by with_reducible assumption
  have hTa : ∀ s t : Fin D'.k, D'.tree.Adj s t → (D'.bag s ∩ D'.bag t).card < x.k := by
    with_reducible assumption
  have hTs : D'.encode.length ≤ x.D.encode.length + 2 * x.G.m + 4 * x.I.length := by
    with_reducible assumption
  have hq : q = D'.encode.length := by with_reducible assumption
  subst hq
  -- `𝒜` and Lemma 5.11
  have hsz : impSize x.G D' = x.G.n + x.G.m + D'.encode.length := by
    simp [impSize, Graph.size]
  have hQle : RT x.k * impSize x.G D' ≤ RT x.k * (x.G.n + x.G.m + L3) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h22' : 22 * RT x.k * (x.G.n + x.G.m + L3) = 22 * (RT x.k * (x.G.n + x.G.m + L3)) := by
    ring
  have htlZ : tlZ (RT x.k) x.G D' ≤ 22 * RT x.k * (x.G.n + x.G.m + L3) + 2 * x.G.n + 10 := by
    unfold tlZ; wr_omega
  sep_apply Assn.list_append t D'.encode (List.replicate (L3 - D'.encode.length) 0)
  sep_apply rb_cut2 (W := t + L3) htlZ
  have hTu2 : D'.IsUnbreakable x.G (2 * x.k) x.k := fun t' =>
    (hTu t').mono (by wr_omega) le_rfl subset_rfl
  have hTa2 : ∀ s t : Fin D'.k, D'.tree.Adj s t → (D'.bag s ∩ D'.bag t).card ≤ 2 * x.k :=
    fun s t' hst => by have := hTa s t' hst; wr_omega
  have hIw : impSize x.G D' < 2 ^ w := by rw [hsz]; wr_omega
  have hQle2 : RT x.k * impSize x.G D' ≤ RT x.k * (x.G.n + x.G.m +
      ((x.k + 4) * (x.G.n - x.I.length + 1) + 2 * x.G.m + 4 * x.I.length)) :=
    Nat.mul_le_mul_left _ (by rw [hsz]; wr_omega)
  sep_step from (⟨x.G, D', x.k, x.L⟩ : TlArg)
  rb_side (exact hG)
  rb_side (exact hTt)
  rb_side (exact hTu2)
  rb_side (exact hTa2)
  rb_side (exact hIw)
  rb_side wr_omega
  clear htl
  have hc : lfAnyCost ⟨x.G, (gsGraph x.G (elPhi x.G.n x.I) x.k), elPhi x.G.n x.I, elPsiL x.G.n x.I, x.I, x.k, x.D, L3⟩ +
      tlCost (RT x.k) x.G D' x.k + 100 ≤ bjtCost (RT x.k) x.k x.G.n x.G.m x.I.length := by
    simp only [bjtCost, tlCost, lfAnyCost, smLiftCost, bgLiftCost, hGsn]
    wr_omega
  sep_run
  all_goals try sep_entail
  all_goals try (refine ms_le_gc ?_)
  all_goals wr_omega

end MinorDecomp

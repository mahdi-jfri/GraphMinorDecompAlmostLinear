module

public import MinorDecomp.Lean.BodlRecSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1: the recursive driver

`bodlRec` is the recursive algorithm of the proof of Main Lemma 4.1 (`the:highlevel:bodl`): given a
simple graph `G` with at most `k n` edges, it returns a `k`-lean tree decomposition `D` of `G` with
`‖D‖ ≤ (k + 4)(n + 1)`. When `n = 0` it writes the tree decomposition with one empty bag. Otherwise
it runs Lemma 5.8 (`mos`) and then Case 1 (`brM`) or Case 2 (`brI`), which call `bodlRec` on a graph
with fewer vertices.

The cost satisfies the recurrence of the paper,
`T(n, k) ≤ RT(k) · O(kn) + O(k² n) + T(n (1 - 1 / O(k³)), k)`: one round costs at most
`brS R k * n` steps besides the recursive call (`bm_cost`, `bj_cost`), and the new graph has
`n - d` vertices with `n ≤ 128 k³ d`. The bound `brCost R k n = 128 k³ · brS R k · n + 100`
then holds by `brCost_step`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

set_option maxHeartbeats 8000000 in
/-- **Main Lemma 4.1, the recursive driver**, given Lemma 5.8 and the two cases of one round for
the calls on smaller graphs. -/
theorem bodlRec_meets {w : ℕ} {RT : ℕ → ℕ} {p : Program} {f mo bm bi : ℕ}
    (hp : p.procs[f]? = some (bodlRec mo bm bi))
    (hmo : Meets w p mo ((mosSpec w).withCost fun x _ => mosCost x.1 x.2))
    (hbm : ∀ N, Meets w p f ((brSpecC w RT).below brMeasure N) →
      Meets w p bm ((bmSpec w RT N).withCost fun x _ => bmCost (RT x.k) x.k x.G))
    (hbi : ∀ N, Meets w p f ((brSpecC w RT).below brMeasure N) →
      Meets w p bi ((biSpec w RT N).withCost fun x _ => biCost (RT x.k) x.k x.G x.I)) :
    Meets w p f (brSpecC w RT) := by
  refine meets_of_below brMeasure hp fun N ih => ?_
  have hBM := hbm N ih
  have hBI := hbi N ih
  clear hbm hbi ih
  sep_enter x with hμ hG hk hm hL hgew hWw hobw
  simp only [brMeasure] at hμ
  have hE : ∀ e ∈ x.G.edges, e.1 ≠ e.2 := hG.2.1
  obtain ⟨hMG, hnd, hcov⟩ := mmRun_spec hE
  have hvlt := mmVerts_lt hG.1 hMG
  have hvn := length_le_of_nodup hnd hvlt
  have hev := length_mmVerts (mmRun x.G.edges)
  have hL5 : x.k + 4 ≤ x.L := le_trans (Nat.le_mul_of_pos_right _ (by wr_omega)) hL
  sep_apply list_encode_two ge x.G
  sep_step
  try subst n
  sep_step
  sep_step
  · -- `n = 0`: the tree decomposition with one empty bag
    have hn0 : x.G.n = 0 := by simpa using hcond
    have hG0 : x.G = emptyGraph := eq_emptyGraph hG.1 hn0
    sep_apply (list_encode_two ge x.G).symm
    sep_apply rb_rep ob (show x.L = 3 + (x.L - 3) by wr_omega)
    sep_apply rb_split3 ob (x.L - 3)
    have h3 : 3 ≤ (x.k + 4) * (x.G.n + 1) :=
      le_trans (by wr_omega : 3 ≤ x.k + 4) (Nat.le_mul_of_pos_right _ (by wr_omega))
    have hb100 : 100 ≤ brCost (RT x.k) x.k x.G.n := by unfold brCost; wr_omega
    sep_run
    sep_exists ge, W, ob, emptyTreeDecomp
    rw [← rb_out3 ob, emptyTreeDecomp_encode_length]
    all_goals try sep_entail
    all_goals try (refine ms_le_gc ?_)
    all_goals try (rw [hG0]; exact emptyTreeDecomp_isLean hk)
    all_goals try (rw [emptyTreeDecomp_encode_length]; wr_omega)
    all_goals wr_omega
  · -- one round
    have hn1 : 1 ≤ x.G.n := by
      rcases Nat.eq_zero_or_pos x.G.n with h0 | h0
      · exact absurd (by simpa using h0) hcond
      · exact h0
    have hZ := brZ_ge (R := RT x.k) hk hn1
    have hRk : RoundOk x.k x.G.n x.G.m := ⟨hk, hn1, hm⟩
    have hMW : mosWork x.G.n x.G.m x.k =
        192 * x.k * x.G.m + 27 * x.G.m + 16 * x.G.n + 13 := by
      unfold mosWork mosZ mosY niSparsifierTank; ring
    have hPZ : mosWork x.G.n x.G.m x.k ≤ brZ (RT x.k) x.k x.G.n := by
      have h1 := bm_area (R := RT x.k) hRk (le_refl 2)
      have h2 := brZ_step (R := RT x.k) (k := x.k) (n := x.G.n) (n' := 0) (d := x.G.n)
        (by wr_omega) (Nat.le_mul_of_pos_left _ (by positivity))
      wr_omega
    sep_apply rb_cut2 (W := W) hPZ
    sep_step
    sep_step
    try subst m
    sep_apply (list_encode_two ge x.G).symm
    -- Lemma 5.8
    sep_step
    sep_step from ((x.G, x.k) : Graph × ℕ)
    rb_side wr_omega
    rb_side (exact hG)
    clear hmo
    have hs : s = (if I = [] then x.G.n + 1 + (mmVerts (mmRun x.G.edges)).length
        else I.length) := by with_reducible assumption
    have hMC : MosCase x.G x.k I := by with_reducible assumption
    have hIle : I ≠ [] → I.length ≤ x.G.n := fun hI => by
      rcases hMC with ⟨h1, _⟩ | ⟨_, hnd', hind', _, _⟩
      · exact absurd h1 hI
      · exact length_le_of_nodup hnd' (lt_of_indep hind')
    sep_step
    sep_step
    rb_side wr_omega
    try subst X
    sep_step
    sep_step
    rb_side wr_omega
    try subst V
    sep_apply rb_at (show W + mosWork x.G.n x.G.m x.k =
      W + 192 * x.k * x.G.m + 27 * x.G.m + 16 * x.G.n + 13 by wr_omega)
      (List.replicate (brZ (RT x.k) x.k x.G.n - mosWork x.G.n x.G.m x.k) 0)
    sep_step
    · -- Case 1: a large matching
      have hI0 : I = [] := by
        by_contra hI
        rw [ite_eq_right hI] at hs
        have := hIle hI
        wr_omega
      rw [ite_eq_left hI0] at hs
      have hvl : x.G.n ≤ 64 * x.k ^ 3 * (mmVerts (mmRun x.G.edges)).length := by
        rcases hMC with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact h1
        · rw [hI0] at h1; simp at h1
      have hc2 : 2 ≤ (mmVerts (mmRun x.G.edges)).length := by
        by_contra hlt
        have h0 : (mmVerts (mmRun x.G.edges)).length = 0 := by wr_omega
        rw [h0, Nat.mul_zero] at hvl
        wr_omega
      have hhalf : (mmVerts (mmRun x.G.edges)).length / 2 = (mmRun x.G.edges).length := by
        wr_omega
      have hd : x.G.n ≤ 128 * x.k ^ 3 * ((mmVerts (mmRun x.G.edges)).length / 2) := by
        rw [hhalf]
        have : 64 * x.k ^ 3 * (mmVerts (mmRun x.G.edges)).length =
            128 * x.k ^ 3 * (mmRun x.G.edges).length := by rw [hev]; ring
        wr_omega
      have hA := bm_area (R := RT x.k) hRk hc2
      have hZs := brZ_step (R := RT x.k) (k := x.k) (n := x.G.n)
        (n' := x.G.n - (mmVerts (mmRun x.G.edges)).length / 2)
        (d := (mmVerts (mmRun x.G.edges)).length / 2) (by wr_omega) hd
      have hC := bm_cost (R := RT x.k) hG.1 hRk hc2 hvn
      have hCs := brCost_step (R := RT x.k) (k := x.k) (n := x.G.n)
        (n' := x.G.n - (mmVerts (mmRun x.G.edges)).length / 2)
        (d := (mmVerts (mmRun x.G.edges)).length / 2) (by wr_omega) hd
      have hbZ : bmZ (RT x.k) x.k x.G.n x.G.m (mmVerts (mmRun x.G.edges)).length ≤
          brZ (RT x.k) x.k x.G.n - mosWork x.G.n x.G.m x.k := by
        unfold bmZ; wr_omega
      sep_apply rb_cut2 (W := W + 192 * x.k * x.G.m + 27 * x.G.m + 16 * x.G.n + 13) hbZ
      sep_apply rb_at (show W + (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)) =
        W + x.G.n + 1 + x.G.m + x.G.m + x.G.m + x.G.m by wr_omega)
        (mmIdx x.G.n (mmVerts (mmRun x.G.edges)))
      sep_step from (⟨x.G, x.k, x.L⟩ : BrArg)
      rb_side wr_omega
      rb_side (exact hG)
      clear hBM hBI
      have hc : mosCost x.G x.k + bmCost (RT x.k) x.k x.G + 1000 ≤ brCost (RT x.k) x.k x.G.n := by
        unfold bmCost; wr_omega
      sep_run
      all_goals try sep_entail
      all_goals try (refine ms_le_gc ?_)
      all_goals wr_omega
    · -- Case 2: many simplicial vertices
      have hI0 : I ≠ [] := by
        rintro rfl
        rw [ite_eq_left rfl] at hs
        wr_omega
      rw [ite_eq_right hI0] at hs
      obtain ⟨hIpos, hInd, hInd', hIsimp, hn4⟩ : 0 < I.length ∧ I.Nodup ∧
          x.G.IsIndepSet I.toFinset ∧
          (∀ v ∈ I, x.G.IsIkSimplicial x.k v ∧ (x.G.nbrFinset v).card ≤ 4 * x.k) ∧
          x.G.n ≤ 4 * I.length := by
        rcases hMC with ⟨h1, _⟩ | h1
        · exact absurd h1 hI0
        · exact h1
      have hKI : I.length ≤ x.G.n := hIle hI0
      have hSB := ipS_add_ipB x.G x.k I
      have hJ2 : I.length ≤ 2 * (ipPick x.G x.k I).length := by
        unfold ipPick; split_ifs <;> wr_omega
      have hJn : (ipPick x.G x.k I).length ≤ x.G.n := by
        unfold ipPick; split_ifs <;> wr_omega
      have hJ1 : 1 ≤ (ipPick x.G x.k I).length := by wr_omega
      have hk3 : 1 ≤ x.k ^ 3 := Nat.one_le_pow _ _ hk
      have hd : x.G.n ≤ 128 * x.k ^ 3 * (ipPick x.G x.k I).length := by
        have : 8 * (ipPick x.G x.k I).length ≤ 128 * x.k ^ 3 * (ipPick x.G x.k I).length :=
          Nat.mul_le_mul_right _ (by wr_omega)
        wr_omega
      have hms := gsGraph_m_le hG.1 (elPhi x.G.n (ipPick x.G x.k I)) x.k
      have hA := bj_area (R := RT x.k) (KI := I.length) hRk hJ1 hJn hKI hms
      have hZs := brZ_step (R := RT x.k) (k := x.k) (n := x.G.n)
        (n' := x.G.n - (ipPick x.G x.k I).length) (d := (ipPick x.G x.k I).length) (by wr_omega) hd
      have hC := bj_cost (R := RT x.k) (KI := I.length) hG.1 hRk hJ1 hJn hKI hvn
      have hCs := brCost_step (R := RT x.k) (k := x.k) (n := x.G.n)
        (n' := x.G.n - (ipPick x.G x.k I).length) (d := (ipPick x.G x.k I).length) (by wr_omega) hd
      have hbZ : biZ (RT x.k) x.k x.G I ≤ brZ (RT x.k) x.k x.G.n - mosWork x.G.n x.G.m x.k := by
        unfold biZ bjZ; wr_omega
      sep_apply rb_cut2 (W := W + 192 * x.k * x.G.m + 27 * x.G.m + 16 * x.G.n + 13) hbZ
      sep_apply incAssn_eq W (W + x.G.n + 1) (W + x.G.n + 1 + (x.G.m + x.G.m)) x.G
      sep_apply Assn.list_append (W + (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)) + x.G.n +
        x.G.n) I (List.replicate (x.G.n - I.length) 0)
      sep_apply rb_at (show W + (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m)) + x.G.n + x.G.n =
        W + x.G.n + 1 + x.G.m + x.G.m + x.G.m + x.G.m + x.G.n + x.G.n by wr_omega) I
      sep_step from (⟨x.G, x.k, I, x.L⟩ : BiArg)
      rb_side wr_omega
      rb_side (exact hG)
      rb_side (exact hInd)
      rb_side (exact hInd')
      rb_side (exact hIsimp)
      clear hBM hBI
      have hc : mosCost x.G x.k + biCost (RT x.k) x.k x.G I + 600 ≤
          brCost (RT x.k) x.k x.G.n := by
        unfold biCost bjCost; wr_omega
      sep_run
      all_goals try sep_entail
      all_goals try (refine ms_le_gc ?_)
      all_goals wr_omega

end MinorDecomp

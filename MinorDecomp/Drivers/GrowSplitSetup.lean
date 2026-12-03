module

public import MinorDecomp.Drivers.GrowNodeSetup
public import MinorDecomp.Drivers.GrowSplit
import MinorDecomp.Society.CompactAlgoLoop
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Splitting a node and preparing its child buckets

Write the weights and call Split before the component scan. A two-word
header gives the split record and the base of the space used by setup.
The caller receives the component count and the free space after setup.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- Run Split and group the components off the returned centre and boundary. -/
wram_def growSplitSetup (splitP setupP : ℕ)
    (a, alen, j, jlen, x, b, priv, u, R, h) {
  n := mem[j]
  work := splitP(a, alen, j, jlen, x, b, priv, u, R, h + 2)
  record := mem[h + 2 + n]
  count := setupP(j, record, x, b, work)
  mem[h] := record
  mem[h + 1] := work
  return count
}

def growSplitSetupSpec (w : ℕ) (R β L : List ℕ → ℕ) (T : List ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (H, J, X, marks, m, r) args =>
    ⨆ (a : ℕ) (j : ℕ) (x : ℕ) (ms : ℕ) (h : ℕ),
      let limit := R H.encode
      let weights := growWeightWords marks limit m
      let budget := T H.encode J.size
      let space := growNodeSetupSpace J
      ⌜args = [a, H.encode.length, j, J.encode.length, x, X.length, ms, m, limit, h] ∧
        H.IsSimple ∧ ¬ H.EmbedsIn 2 True ∧ J.IsSimple ∧ ¬ H.HasMinor J ∧
        X.Nodup ∧ X.toFinset ⊆ Finset.range J.n ∧ X.length ≤ 6 * limit ∧
        marks.length = J.n ∧ weights.sum < 2 ^ w ∧ 4 < 2 ^ w ∧
        4 * limit < 2 ^ w ∧ m < 2 ^ w ∧
        a + H.encode.length < 2 ^ w ∧ j + J.encode.length < 2 ^ w ∧
        x + X.length < 2 ^ w ∧ ms + J.n < 2 ^ w ∧
        h + 2 + J.n + budget + space + r < 2 ^ w⌝ *
      Assn.list a H.encode * Assn.list j J.encode * Assn.list x X * Assn.list ms marks *
      (h ↦ 0) * (h + 1 ↦ 0) * Assn.free (h + 2) (J.n + (budget + (space + r)))
  post := fun (H, J, X, marks, m, r) args count =>
    ⨆ (a : ℕ) (j : ℕ) (x : ℕ) (ms : ℕ) (h : ℕ) (s : ℕ) (work : ℕ)
      (K : List ℕ) (edges : List (ℕ × ℕ)) (E : Option AlmostEmbedding)
      (L_comp : List ℕ) (N : ℕ → List ℕ) (Dead : Assn),
    let limit := R H.encode
    ⌜args = [a, H.encode.length, j, J.encode.length, x, X.length, ms, m, limit, h] ∧
      h + 2 + J.n + 2 ≤ s ∧ s + (splitWords K edges E).length ≤ work ∧
      work ≤ h + 2 + J.n + T H.encode J.size ∧
      SplitResult H J X (growWeightWords marks limit m) limit (β H.encode) K edges E ∧
      (∀ A ∈ E, A.encode.length ≤
        L H.encode * ((K.toFinset ∪ X.toFinset).card + edges.length + 1)) ∧
      IsCompOff J (↑(K.toFinset ∪ X.toFinset) : Set ℕ) count L_comp N ∧
      Dead.NoDebt ∧
      Dead * (h ↦ s) * (h + 1 ↦ work) * (h + 2 + J.n + 1 ↦ (splitWords K edges E).length) *
        Assn.block s (splitWords K edges E).length * Assn.list work (growCentreMask J.n K X) *
        growBucketArrays (work + J.n + growNodeIncSpace J) J count L_comp N ≤
      Assn.block h (work + growNodeSetupSpace J - h)⌝ *
    Assn.list a H.encode * Assn.list j J.encode * Assn.list x X * Assn.list ms marks *
    (h ↦ s) * (h + 1 ↦ work) * (h + 2 + J.n + 1 ↦ (splitWords K edges E).length) *
    Assn.list s (splitWords K edges E) * Assn.list work (growCentreMask J.n K X) *
    growBucketArrays (work + J.n + growNodeIncSpace J) J count L_comp N *
    growDead Dead *
    Assn.free (work + growNodeSetupSpace J) r

/-- A split and the child bucket setup cost one split call plus linear work. -/
theorem growSplitSetup_meets {w : ℕ} {p : Program} {f splitP setupP : ℕ}
    {R β L : List ℕ → ℕ} {T : List ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (growSplitSetup splitP setupP))
    (hs : Meets w p splitP (growSplitSpec w R β L T))
    (hu : Meets w p setupP ((growNodeSetupSpec w).withCost fun (J, K, X, _, _) _ =>
      growNodeSetupCost J K X)) :
    Meets w p f ((growSplitSetupSpec w R β L T).withCost fun (H, J, X, _, _, _) _ =>
      T H.encode J.size + 135 * J.n + 40 * X.length + incBuildCost J.n J.m +
        growBucketsCost J + growNodeSetupTank J + 600) := by
  sep_enter ⟨H, J, X, marks, m, r⟩ with hH hnonplan hJ hno hXnd hXsub hXlen hmarks
    hsum hw hR hm ha hj hx hms hspace
  let B := T H.encode J.size
  let S := growNodeSetupSpace J
  let A := growNodeSetupTank J
  let D := bucketSpace J.n J.m J.n
  have hS : S = A + D := rfl
  have hj0 : 0 < J.encode.length := by simp [Graph.encode]
  have hfirst : J.encode[0]'hj0 = J.n := rfl
  sep_step
  rw [hfirst] at hn
  rw [hn]
  unfold growSplitSpec splitSpec at hs
  sep_step from (H, J, X, marks, m, S + r) with hlo hhi hused hresult hdrawLen
  have hbound : ∀ v ∈ K, v < J.n := fun v hv =>
    Finset.mem_range.mp (hresult.2.1 (List.mem_toFinset.mpr hv))
  have hvalid : J.IsValid := hJ.1
  have hXbound : ∀ v ∈ X, v < J.n := fun v hv =>
    Finset.mem_range.mp (hXsub (List.mem_toFinset.mpr hv))
  have hKlen : K.length ≤ J.n := by
    rw [← List.toFinset_card_of_nodup hresult.1, ← Finset.card_range J.n]
    exact Finset.card_le_card hresult.2.1
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hhead : h + 2 + J.n < 2 ^ w := by wr_omega
  have hrecord : p_1 + (splitWords K edges E).length < 2 ^ w := by wr_omega
  have hsetup : work + A + D < 2 ^ w := by wr_omega
  sep_step
  sep_apply Assn.free_add' work S r
  sep_apply (congrArg (Assn.free work) hS)
  sep_apply Assn.free_add' work A D
  apply SE.pull_free_to_tank (a := work) (n := A)
  sep_step from (J, K, X, edges, E)
  sep_step
  sep_step
  have hcost : growNodeSetupCost J K X ≤
      incBuildCost J.n J.m + growBucketsCost J + 40 * (J.n + X.length) + 350 := by
    unfold growNodeSetupCost
    wr_omega
  obtain ⟨DeadSS, hDeadSS_eq⟩ : ∃ DeadSS : Assn,
      DeadSS =
        Assn.list (h + 2) (growWeightWords marks (R H.encode) m) *
        (h + 2 + J.n ↦ p_1) *
        Assn.block (h + 2 + J.n + 2) (p_1 - (h + 2 + J.n + 2)) *
        Assn.block (p_1 + (splitWords K edges E).length)
          (work - (p_1 + (splitWords K edges E).length)) *
        Dead := ⟨_, rfl⟩
  have hDead_u_nd : Dead.NoDebt := by assumption
  have hDead_u_le : Dead * Assn.list work (growCentreMask J.n K X) *
      growBucketArrays (work + J.n + growNodeIncSpace J) J count L_1 N ≤
      Assn.block work (growNodeSetupSpace J) := by assumption
  have hDeadSS_nd : DeadSS.NoDebt := by
    rw [hDeadSS_eq]
    exact ((((Assn.noDebt_list _ _).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul hDead_u_nd
  have hDeadSS_le :
      DeadSS * (h ↦ p_1) * (h + 1 ↦ work) * (h + 2 + J.n + 1 ↦ (splitWords K edges E).length) *
        Assn.block p_1 (splitWords K edges E).length * Assn.list work (growCentreMask J.n K X) *
        growBucketArrays (work + J.n + growNodeIncSpace J) J count L_1 N ≤
      Assn.block h (work + growNodeSetupSpace J - h) := by
    have hw_len : (growWeightWords marks (R H.encode) m).length = J.n := by
      simp [growWeightWords, hmarks]
    have hhdr : (h ↦ p_1) * (h + 1 ↦ work) ≤ Assn.block h 2 :=
      le_trans (Assn.mul_le_mul_of_le (pt_le_block _ _) (pt_le_block _ _))
        (le_of_eq (block_merge_eq rfl))
    have hwt_blk : Assn.list (h + 2) (growWeightWords marks (R H.encode) m) ≤
        Assn.block (h + 2) J.n := Assn.list_le_block hw_len
    have hsp_blk : (h + 2 + J.n ↦ p_1) * (h + 2 + J.n + 1 ↦ (splitWords K edges E).length) *
        Assn.block (h + 2 + J.n + 2) (p_1 - (h + 2 + J.n + 2)) *
        Assn.block p_1 (splitWords K edges E).length *
        Assn.block (p_1 + (splitWords K edges E).length) (work - (p_1 + (splitWords K edges E).length)) ≤
        Assn.block (h + 2 + J.n) (work - (h + 2 + J.n)) := by
      have h12 : (h + 2 + J.n ↦ p_1) * (h + 2 + J.n + 1 ↦ (splitWords K edges E).length) ≤
          Assn.block (h + 2 + J.n) 2 :=
        le_trans (Assn.mul_le_mul_of_le (pt_le_block _ _) (pt_le_block _ _))
          (le_of_eq (block_merge_eq rfl))
      calc _ ≤ Assn.block (h + 2 + J.n) 2 * Assn.block (h + 2 + J.n + 2) (p_1 - (h + 2 + J.n + 2)) *
                Assn.block p_1 (splitWords K edges E).length *
                Assn.block (p_1 + (splitWords K edges E).length) (work - (p_1 + (splitWords K edges E).length)) := by gcongr
        _ = Assn.block (h + 2 + J.n) (work - (h + 2 + J.n)) := by
            rw [block_merge_eq rfl, block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
            exact congrArg (Assn.block _) (by wr_omega)
    have hrearr : DeadSS * (h ↦ p_1) * (h + 1 ↦ work) *
          (h + 2 + J.n + 1 ↦ (splitWords K edges E).length) *
          Assn.block p_1 (splitWords K edges E).length * Assn.list work (growCentreMask J.n K X) *
          growBucketArrays (work + J.n + growNodeIncSpace J) J count L_1 N =
        ((h ↦ p_1) * (h + 1 ↦ work)) *
        Assn.list (h + 2) (growWeightWords marks (R H.encode) m) *
        ((h + 2 + J.n ↦ p_1) * (h + 2 + J.n + 1 ↦ (splitWords K edges E).length) *
          Assn.block (h + 2 + J.n + 2) (p_1 - (h + 2 + J.n + 2)) *
          Assn.block p_1 (splitWords K edges E).length *
          Assn.block (p_1 + (splitWords K edges E).length) (work - (p_1 + (splitWords K edges E).length))) *
        (Dead * Assn.list work (growCentreMask J.n K X) *
          growBucketArrays (work + J.n + growNodeIncSpace J) J count L_1 N) := by
      rw [hDeadSS_eq]; ac_rfl
    rw [hrearr]
    calc _ ≤ Assn.block h 2 * Assn.block (h + 2) J.n *
              Assn.block (h + 2 + J.n) (work - (h + 2 + J.n)) *
              Assn.block work (growNodeSetupSpace J) := by gcongr
      _ = Assn.block h (work + growNodeSetupSpace J - h) := by
          rw [block_merge_eq rfl, block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
          exact congrArg (Assn.block h) (by wr_omega)
  sep_apply (show Assn.list (h + 2) (growWeightWords marks (R H.encode) m) *
      (h + 2 + J.n ↦ p_1) *
      Assn.block (h + 2 + J.n + 2) (p_1 - (h + 2 + J.n + 2)) *
      Assn.block (p_1 + (splitWords K edges E).length)
        (work - (p_1 + (splitWords K edges E).length)) *
      growDead Dead = growDead DeadSS from hDeadSS_eq.symm)
  sep_run

end MinorDecomp

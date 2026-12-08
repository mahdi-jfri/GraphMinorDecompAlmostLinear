module

public import MinorDecomp.Drivers.GrowNodeSetup
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Preparing the initial private components

At the top of Decompose the centre and boundary are empty. The same
component scan therefore finds the components of the whole graph.
The initial vertex table is the identity.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Wram

/-- Group the nonempty components of the original graph (Section 2). -/
wram_def growRootSetup (rangeP setupP : ℕ) (j, h) {
  n := mem[j]
  table := h + 3
  tmp := rangeP(table, n)
  count := setupP(j, h, h, 0, table + n)
  return count
}

def growRootSetupSpec (w : ℕ) : Spec Graph where
  pre := fun J args => ⨆ (j : ℕ) (h : ℕ),
    let mask := h + 3 + J.n
    ⌜args = [j, h] ∧ J.IsValid ∧ 3 < 2 ^ w ∧ j + J.encode.length < 2 ^ w ∧
      mask + growNodeSetupSpace J < 2 ^ w⌝ *
    Assn.list j J.encode * Assn.list h (splitWords [] [] none) *
    Assn.list (h + 3) (List.replicate J.n 0) *
    Assn.tank mask (growNodeSetupTank J) *
    Assn.free (mask + growNodeSetupTank J) (bucketSpace J.n J.m J.n)
  post := fun J args count => ⨆ (j : ℕ) (h : ℕ) (L : List ℕ) (N : ℕ → List ℕ) (Dead : Assn),
    let mask := h + 3 + J.n
    let cp := mask + J.n + growNodeIncSpace J
    ⌜args = [j, h] ∧ IsCompOff J (∅ : Set ℕ) count L N ∧
      Dead.NoDebt ∧
      Dead * Assn.list (h + 3) (List.range J.n) * growBucketArrays cp J count L N ≤
      Assn.block h (3 + J.n + growNodeSetupSpace J)⌝ *
    Assn.list j J.encode * Assn.list (h + 3) (List.range J.n) *
    growBucketArrays cp J count L N * growDead Dead

/-- Initializing the labels and finding the components costs linear time. -/
theorem growRootSetup_meets {w : ℕ} {p : Program} {f rangeP setupP : ℕ}
    (hp : p.procs[f]? = some (growRootSetup rangeP setupP))
    (hr : p.procs[rangeP]? = some ordInitRange)
    (hs : Meets w p setupP ((growNodeSetupSpec w).withCost fun (J, K, X, _, _) _ =>
      growNodeSetupCost J K X)) :
    Meets w p f ((growRootSetupSpec w).withCost fun J _ =>
      growNodeSetupCost J [] [] + 25 * J.n + 130) := by
  have hrange := ordInitRange_meets (w := w) hr
  sep_enter J with hJ hw hj hspace
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hj0 : 0 < J.encode.length := by simp [Graph.encode]
  have hhead : J.encode[0]'hj0 = J.n := rfl
  have hm : h + 3 + J.n + growNodeSetupTank J + bucketSpace J.n J.m J.n < 2 ^ w := by
    simpa only [growNodeSetupSpace, Nat.add_assoc] using hspace
  have hsfit : h + (splitWords [] [] none).length < 2 ^ w := by
    change h + 3 < 2 ^ w
    wr_omega
  have hempty : ∀ v ∈ ([] : List ℕ), v < J.n := fun _ hv => (List.not_mem_nil hv).elim
  have hset : (↑(([] : List ℕ).toFinset ∪ ([] : List ℕ).toFinset) : Set ℕ) = ∅ := by simp
  sep_step
  rw [hhead] at hn
  rw [hn]
  sep_step
  sep_step from (List.replicate J.n 0)
  simp only [List.length_replicate]
  sep_apply (show Assn.list h (splitWords [] [] none) =
      Assn.list h (splitWords [] [] none) * Assn.list h [] by simp)
  sep_step from (J, [], [], [], none)
  rw [hset] at *
  obtain ⟨DeadRoot, hDeadRoot_eq⟩ : ∃ DeadRoot : Assn,
      DeadRoot =
        Assn.list h (splitWords [] [] none) *
        Assn.list (h + 3 + J.n) (growCentreMask J.n [] []) * Dead := ⟨_, rfl⟩
  have hDead_s_nd : Dead.NoDebt := by assumption
  have hDead_s_le : Dead * Assn.list (h + 3 + J.n) (growCentreMask J.n [] []) *
      growBucketArrays (h + 3 + J.n + J.n + growNodeIncSpace J) J count L N ≤
      Assn.block (h + 3 + J.n) (growNodeSetupSpace J) := by assumption
  have hDeadRoot_nd : DeadRoot.NoDebt := by
    rw [hDeadRoot_eq]; exact ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul hDead_s_nd
  have hDeadRoot_le : DeadRoot * Assn.list (h + 3) (List.range J.n) *
      growBucketArrays (h + 3 + J.n + J.n + growNodeIncSpace J) J count L N ≤
      Assn.block h (3 + J.n + growNodeSetupSpace J) := by
    have h3_blk : Assn.list h (splitWords [] [] none) ≤ Assn.block h 3 :=
      Assn.list_le_block (by rfl)
    have hr_blk : Assn.list (h + 3) (List.range J.n) ≤ Assn.block (h + 3) J.n :=
      Assn.list_le_block (List.length_range)
    have hrearr : DeadRoot * Assn.list (h + 3) (List.range J.n) *
        growBucketArrays (h + 3 + J.n + J.n + growNodeIncSpace J) J count L N =
        Assn.list h (splitWords [] [] none) * Assn.list (h + 3) (List.range J.n) *
        (Dead * Assn.list (h + 3 + J.n) (growCentreMask J.n [] []) *
          growBucketArrays (h + 3 + J.n + J.n + growNodeIncSpace J) J count L N) := by
      rw [hDeadRoot_eq]; ac_rfl
    rw [hrearr]
    calc _ ≤ Assn.block h 3 * Assn.block (h + 3) J.n *
              Assn.block (h + 3 + J.n) (growNodeSetupSpace J) := by gcongr
      _ = Assn.block h (3 + J.n + growNodeSetupSpace J) := by
          rw [block_merge_eq rfl, block_merge_eq (by wr_omega)]
  sep_apply (show Assn.list h (splitWords [] [] none) *
      Assn.list (h + 3 + J.n) (growCentreMask J.n [] []) * growDead Dead = growDead DeadRoot from
    hDeadRoot_eq.symm)
  sep_run

end MinorDecomp

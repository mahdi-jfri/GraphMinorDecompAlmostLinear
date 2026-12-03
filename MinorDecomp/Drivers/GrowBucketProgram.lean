module

public import MinorDecomp.Drivers.GrowBuckets
public import MinorDecomp.Society.CompactAlgo
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Finding and grouping the children of Grow

Run the component pass off the centre and its incoming boundary. Then group
vertices and original edge IDs by component in a single bucket pass. The
result lets the child builder work on one bucket without rescanning the parent.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- Space used by the component pass before the edge and vertex buckets. -/
def growCompSpace (n m : ℕ) : ℕ :=
  n + (n + 1) + (m + m) + n + n + 1

/-- Group the children in the local numbering of the Grow call. -/
wram_def growBuckets (compP bucketP : ℕ) (e, offsetsPtr, nbrPtr, n, m, mask, h) {
  count := compP(offsetsPtr, nbrPtr, n, mask, h)
  b := h + n + n + 1 + m + m + n + n + 1
  last := bucketP(e, n, m, h, count, b)
  return count
}

/-- The two passes take linear time in the local graph size. -/
def growBucketsCost (G : Graph) : ℕ :=
  compOffCost G.n G.m + growCompSpace G.n G.m + bucketCost G.n G.m G.n + 150

/-- Named wrapper for discarded workspace assertions so `sep_apply`/`sep_entail` can match them
by head constant. -/
def growDead (P : Assn) : Assn := P

/-- The components, boundary lists and the two bucket arrays of Lemma 5.2. -/
def growBucketsSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (J, M) args => ⨆ (e : ℕ) (o : ℕ) (nb : ℕ) (mx : ℕ) (h : ℕ),
    ⌜args = [e, o, nb, J.n, J.m, mx, h] ∧ J.IsValid ∧ M.length = J.n ∧ 2 < 2 ^ w ∧
      h + growCompSpace J.n J.m + bucketSpace J.n J.m J.n < 2 ^ w⌝ *
    Assn.list e (edgeCells J.edges) * Assn.adj o nb J.n (incNbrList J) * Assn.list mx M *
    Assn.tank h (growCompSpace J.n J.m) *
    Assn.free (h + growCompSpace J.n J.m) (bucketSpace J.n J.m J.n) *
    $ ((growBucketsCost J - growCompSpace J.n J.m : ℕ) : ℤ)
  post := fun (J, M) args c => ⨆ (e : ℕ) (o : ℕ) (nb : ℕ) (mx : ℕ) (h : ℕ)
      (L : List ℕ) (N : ℕ → List ℕ) (Dead : Assn),
    let b := h + growCompSpace J.n J.m
    let v := b + (J.n + J.n)
    let g := v + (c + 1 + 1 + J.n)
    let f := g + (J.m + J.m)
    ⌜args = [e, o, nb, J.n, J.m, mx, h] ∧ IsCompOff J (markSet M) c L N ∧
      Dead.NoDebt ∧
      Dead * Assn.list h L * Assn.adj (h + J.n) (h + J.n + J.n + 1) c N *
        Assn.adj v (v + c + 2) (c + 1) (adjOf (vertPairs L J.n c)) *
        Assn.adj f (f + c + 2) (c + 1) (adjOf (edgePairs J L c)) ≤
      Assn.block h (growCompSpace J.n J.m + bucketSpace J.n J.m J.n)⌝ *
    Assn.list e (edgeCells J.edges) * Assn.adj o nb J.n (incNbrList J) * Assn.list mx M *
    Assn.list h L * Assn.adj (h + J.n) (h + J.n + J.n + 1) c N *
    Assn.adj v (v + c + 2) (c + 1) (adjOf (vertPairs L J.n c)) *
    Assn.adj f (f + c + 2) (c + 1) (adjOf (edgePairs J L c)) * growDead Dead

/-- This is the component and bucket step of Lemma 5.2, using the shared
component pass and the shared bucket procedure. -/
theorem growBuckets_meets {w : ℕ} {p : Program} {f compP bucketP : ℕ}
    (hp : p.procs[f]? = some (growBuckets compP bucketP))
    (hc : Meets w p compP ((compOffSpec w).withCost fun x _ => compOffCost x.1.n x.1.m))
    (hb : Meets w p bucketP (compactBucketSpec w)) :
    Meets w p f (growBucketsSpec w) := by
  sep_enter ⟨J, M⟩ with hJ hM hw hfit
  have hcs : h + J.n + (J.n + 1) + (J.m + J.m) + J.n + J.n + 1 < 2 ^ w := by
    unfold growCompSpace at hfit
    wr_omega
  sep_apply (show Assn.tank h (growCompSpace J.n J.m) =
      Assn.tank h (J.n + (J.n + 1) + (J.m + J.m) + J.n + J.n + 1 + 0) from rfl)
  sep_step from (J, M, 0)
  have hpack : compOffAssn h J (markSet M) count =
      ⨆ (L : List ℕ) (N : ℕ → List ℕ),
        ⌜IsCompOff J (markSet M) count L N ∧ start N count ≤ J.m + J.m⌝ *
        Assn.list h L * Assn.adj (h + J.n) (h + J.n + J.n + 1) count N *
        Assn.block (h + J.n + (count + 1)) (J.n - count) *
        Assn.block (h + J.n + J.n + 1 + start N count) (J.m + J.m - start N count) := rfl
  sep_apply hpack
  have hCount : count ≤ J.n := h_1.2.1
  have hLs : L.length = J.n := h_1.1
  have hstartN : start N count ≤ J.m + J.m := by assumption
  have hspaceLE : bucketSpace J.n J.m count ≤ bucketSpace J.n J.m J.n := by
    unfold bucketSpace
    wr_omega
  have hcostLE : bucketCost J.n J.m count ≤ bucketCost J.n J.m J.n := by
    unfold bucketCost adjBuildCost
    wr_omega
  have hfree : bucketSpace J.n J.m J.n =
      bucketSpace J.n J.m count + (bucketSpace J.n J.m J.n - bucketSpace J.n J.m count) := by wr_omega
  have hsum : h + J.n + J.n + 1 + J.m + J.m + J.n + J.n + 1 =
      h + growCompSpace J.n J.m := by unfold growCompSpace; wr_omega
  have hcost : growBucketsCost J - growCompSpace J.n J.m =
      compOffCost J.n J.m + bucketCost J.n J.m J.n + 150 := by
    unfold growBucketsCost
    wr_omega
  rw [hcost]
  sep_step
  rw [hb_1, hsum, hfree]
  sep_apply Assn.free_add' (h + growCompSpace J.n J.m) (bucketSpace J.n J.m count) _
  sep_step from (J, L, count, h + growCompSpace J.n J.m)
  let b := h + growCompSpace J.n J.m
  let v := b + (J.n + J.n)
  let g := v + (count + 1 + 1 + J.n)
  let f := g + (J.m + J.m)
  obtain ⟨Dead, hDead_eq⟩ : ∃ Dead : Assn,
      Dead =
        Assn.block (h + J.n + (count + 1)) (J.n - count) *
        Assn.block (h + J.n + J.n + 1 + start N count) (J.m + J.m - start N count) *
        Assn.block (h + J.n + J.n + 1 + (J.m + J.m)) (J.n + J.n + 1) *
        Assn.block b (J.n + J.n) *
        Assn.block g (J.m + J.m) *
        Assn.free (b + bucketSpace J.n J.m count)
          (bucketSpace J.n J.m J.n - bucketSpace J.n J.m count) := ⟨_, rfl⟩
  have hDead_nd : Dead.NoDebt := by
    rw [hDead_eq]
    exact (((((Assn.noDebt_block _ _).mul (Assn.noDebt_block _ _)).mul
      (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul
      (Assn.noDebt_block _ _)).mul (Assn.noDebt_free _ _)
  have hDead_le :
      Dead * Assn.list h L * Assn.adj (h + J.n) (h + J.n + J.n + 1) count N *
        Assn.adj v (v + count + 2) (count + 1) (adjOf (vertPairs L J.n count)) *
        Assn.adj f (f + count + 2) (count + 1) (adjOf (edgePairs J L count)) ≤
      Assn.block h (growCompSpace J.n J.m + bucketSpace J.n J.m J.n) := by
    have hvp_len : (vertPairs L J.n count).length = J.n := by simp [vertPairs]
    have hvp_keys : ∀ x ∈ vertPairs L J.n count, x.1 < count + 1 := fun x hx => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp only; split_ifs <;> wr_omega
    have hep_len : (edgePairs J L count).length = J.m := by simp [edgePairs]
    have hep_keys : ∀ x ∈ edgePairs J L count, x.1 < count + 1 := fun x hx => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; dsimp only [edgeOwner]; split_ifs <;> wr_omega
    have hL_blk : Assn.list h L ≤ Assn.block h J.n := Assn.list_le_block hLs
    have hN_blk : Assn.adj (h + J.n) (h + J.n + J.n + 1) count N *
        Assn.block (h + J.n + (count + 1)) (J.n - count) *
        Assn.block (h + J.n + J.n + 1 + start N count) (J.m + J.m - start N count) ≤
        Assn.block (h + J.n) ((J.n + 1) + (J.m + J.m)) := by
      rw [← adj_eq]
      have h1 : Assn.list (h + J.n) (offsets count N) ≤ Assn.block (h + J.n) (count + 1) :=
        Assn.list_le_block (length_offsets count N)
      have h2 : Assn.list (h + J.n + J.n + 1) (targets count N) ≤
          Assn.block (h + J.n + J.n + 1) (start N count) :=
        Assn.list_le_block (length_targets count N)
      calc Assn.list (h + J.n) (offsets count N) * Assn.list (h + J.n + J.n + 1) (targets count N) *
            Assn.block (h + J.n + (count + 1)) (J.n - count) *
            Assn.block (h + J.n + J.n + 1 + start N count) (J.m + J.m - start N count)
          = (Assn.list (h + J.n) (offsets count N) * Assn.block (h + J.n + (count + 1)) (J.n - count)) *
            (Assn.list (h + J.n + J.n + 1) (targets count N) *
              Assn.block (h + J.n + J.n + 1 + start N count) (J.m + J.m - start N count)) := by ac_rfl
        _ ≤ (Assn.block (h + J.n) (count + 1) * Assn.block (h + J.n + (count + 1)) (J.n - count)) *
            (Assn.block (h + J.n + J.n + 1) (start N count) *
              Assn.block (h + J.n + J.n + 1 + start N count) (J.m + J.m - start N count)) := by gcongr
        _ = Assn.block (h + J.n) (J.n + 1) * Assn.block (h + J.n + (J.n + 1)) (J.m + J.m) := by
            rw [block_merge_eq rfl, block_merge_eq rfl]
            congr 1
            · exact congrArg (Assn.block _) (by wr_omega)
            · rw [show h + J.n + J.n + 1 = h + J.n + (J.n + 1) by wr_omega]
              exact congrArg (Assn.block _) (by wr_omega)
        _ = Assn.block (h + J.n) ((J.n + 1) + (J.m + J.m)) := block_merge_eq rfl
    have hv_blk : Assn.adj v (v + count + 2) (count + 1) (adjOf (vertPairs L J.n count)) ≤
        Assn.block v (count + 1 + 1 + J.n) :=
      adj_le_block (by wr_omega) (by rw [start_adjOf_eq hvp_keys, hvp_len])
    have hf_blk : Assn.adj f (f + count + 2) (count + 1) (adjOf (edgePairs J L count)) ≤
        Assn.block f (count + 1 + 1 + J.m) :=
      adj_le_block (by wr_omega) (by rw [start_adjOf_eq hep_keys, hep_len])
    have htail_blk : Assn.free (b + bucketSpace J.n J.m count)
          (bucketSpace J.n J.m J.n - bucketSpace J.n J.m count) ≤
        Assn.block (b + bucketSpace J.n J.m count)
          (bucketSpace J.n J.m J.n - bucketSpace J.n J.m count) := free_le_block _ _
    have hrearr : Dead * Assn.list h L * Assn.adj (h + J.n) (h + J.n + J.n + 1) count N *
          Assn.adj v (v + count + 2) (count + 1) (adjOf (vertPairs L J.n count)) *
          Assn.adj f (f + count + 2) (count + 1) (adjOf (edgePairs J L count)) =
        Assn.list h L *
        (Assn.adj (h + J.n) (h + J.n + J.n + 1) count N *
          Assn.block (h + J.n + (count + 1)) (J.n - count) *
          Assn.block (h + J.n + J.n + 1 + start N count) (J.m + J.m - start N count)) *
        Assn.block (h + J.n + J.n + 1 + (J.m + J.m)) (J.n + J.n + 1) *
        Assn.block b (J.n + J.n) *
        Assn.adj v (v + count + 2) (count + 1) (adjOf (vertPairs L J.n count)) *
        Assn.block g (J.m + J.m) *
        Assn.adj f (f + count + 2) (count + 1) (adjOf (edgePairs J L count)) *
        Assn.free (b + bucketSpace J.n J.m count)
          (bucketSpace J.n J.m J.n - bucketSpace J.n J.m count) := by
      rw [hDead_eq]; ac_rfl
    rw [hrearr]
    calc _ ≤ Assn.block h J.n * Assn.block (h + J.n) ((J.n + 1) + (J.m + J.m)) *
              Assn.block (h + J.n + J.n + 1 + (J.m + J.m)) (J.n + J.n + 1) *
              Assn.block b (J.n + J.n) * Assn.block v (count + 1 + 1 + J.n) *
              Assn.block g (J.m + J.m) * Assn.block f (count + 1 + 1 + J.m) *
              Assn.block (b + bucketSpace J.n J.m count)
                (bucketSpace J.n J.m J.n - bucketSpace J.n J.m count) := by gcongr
      _ = Assn.block h (growCompSpace J.n J.m + bucketSpace J.n J.m J.n) := by
          rw [block_merge_eq rfl,
              block_merge_eq (by wr_omega),
              block_merge_eq (by dsimp only [b, growCompSpace]; wr_omega),
              block_merge_eq (by dsimp only [v, b, growCompSpace]; wr_omega),
              block_merge_eq (by dsimp only [g, v, b, growCompSpace]; wr_omega),
              block_merge_eq (by dsimp only [f, g, v, b, growCompSpace]; wr_omega),
              block_merge_eq (by dsimp only [b, growCompSpace, bucketSpace]; wr_omega)]
          exact congrArg (Assn.block h) (by unfold growCompSpace bucketSpace; wr_omega)
  sep_apply (show Assn.tank (h + (J.n + (J.n + 1) + (J.m + J.m) + J.n + J.n + 1)) 0 = 1 by
    simp [Assn.tank])
  sep_apply (show Assn.block (h + J.n + (count + 1)) (J.n - count) *
      Assn.block (h + J.n + J.n + 1 + start N count) (J.m + J.m - start N count) *
      Assn.block (h + J.n + J.n + 1 + (J.m + J.m)) (J.n + J.n + 1) *
      Assn.block b (J.n + J.n) *
      Assn.block g (J.m + J.m) *
      Assn.free (b + bucketSpace J.n J.m count)
        (bucketSpace J.n J.m J.n - bucketSpace J.n J.m count) = growDead Dead from hDead_eq.symm)
  sep_run

end MinorDecomp

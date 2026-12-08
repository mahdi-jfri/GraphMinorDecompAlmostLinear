module

public import MinorDecomp.Drivers.GrowBuckets
import Mathlib.Data.Nat.Log
import MinorDecomp.Wram.FastArithHook

/-!
# Credits for recursive Grow calls

The private vertex and edge count can fund one traversal level at a
time. A binary logarithm of the cube of the paper's potential drops at
every recursive call, so the credits for the remaining levels can be
split among the children.
-/

@[expose] public section

namespace MinorDecomp

/-- A logarithmic rank for the potential of Lemma 5.2. -/
def growCreditRank (potential : ℕ) : ℕ :=
  Nat.log 2 (potential ^ 3)

/-- Cubing turns the factor of three quarters in Lemma 5.2 into a
factor below one half. The rank therefore drops at every child. -/
theorem growCreditRank_lt {parent child : ℕ} (hc : 0 < child) (h : 4 * child ≤ 3 * parent) :
    growCreditRank child < growCreditRank parent := by
  have hp : (4 * child) ^ 3 ≤ (3 * parent) ^ 3 := Nat.pow_le_pow_left h _
  rw [mul_pow, mul_pow] at hp
  norm_num at hp
  have hhalf : child ^ 3 * 2 ≤ parent ^ 3 := by wr_omega
  have hl := Nat.log_mono_right (b := 2) hhalf
  rw [Nat.log_mul_base (by decide) (pow_ne_zero _ hc.ne')] at hl
  exact hl

/-- The rank has logarithmic size in the potential. -/
theorem growCreditRank_add_one_le (potential : ℕ) :
    growCreditRank potential + 1 ≤ 3 * (Nat.log 2 potential + 1) := by
  by_cases h : potential = 0
  · simp [h, growCreditRank]
  have hp : potential < 2 ^ (Nat.log 2 potential + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  have hc := Nat.pow_lt_pow_left hp (show 3 ≠ 0 by decide)
  rw [← pow_mul, Nat.mul_comm _ 3] at hc
  exact Nat.log_lt_of_lt_pow (pow_ne_zero _ h) hc

/-- Apply the logarithmic rank to the exact lengths of the two arrays
passed to a bucketed Grow child in Lemma 5.2. -/
theorem grow_bucket_creditRank_lt {H J : Graph} {U : Finset ℕ} {K X marks L : List ℕ}
    {edges : List (ℕ × ℕ)} {E : Option AlmostEmbedding} {N : ℕ → List ℕ}
    {count c R β : ℕ} (hR : 0 < R) (hJ : J.IsValid)
    (hcomp : Wram.IsCompOff J (↑(K.toFinset ∪ X.toFinset) : Set ℕ) count L N)
    (hc : c < count) (hmarks : marks.length = J.n)
    (hprivate : ∀ v < J.n, marks.getD v 0 ≠ 0 ↔ v ∈ U)
    (hcover : U ∪ X.toFinset = Finset.range J.n) (hdisj : Disjoint U X.toFinset)
    (hb : X.toFinset.card ≤ 6 * R)
    (hsplit : SplitResult H J X (growWeightWords marks R U.card) R β K edges E) :
    growCreditRank ((pieceVerts L J.n count c).length * (3 * R + (N c).length)) <
      growCreditRank (U.card * (3 * R + X.toFinset.card)) := by
  obtain ⟨hu, _, hpot⟩ := grow_bucket_of_split hJ hcomp hc hmarks hprivate hcover hdisj hb hsplit
  exact growCreditRank_lt (Nat.mul_pos hu (by wr_omega)) hpot

/-- Give the current node one level of credits and pass the rest to the
children. Their private vertices and original edges are counted at most once. -/
theorem grow_bucket_credits_le {J : Graph} {P U : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count coefficient parentRank localCost : ℕ}
    (rank : ℕ → ℕ)
    (hJ : J.IsValid) (h : Wram.IsCompOff J (P : Set ℕ) count L N)
    (hU : Finset.range J.n \ P ⊆ U)
    (hlocal : localCost ≤ coefficient * (U.card + J.m))
    (hrank : ∀ c < count, rank c < parentRank) :
    localCost + ((List.range count).map fun c =>
      coefficient * ((pieceVerts L J.n count c).length + (bucketPieceGraph J L N count c).m) *
        (rank c + 1)).sum ≤
      coefficient * (U.card + J.m) * (parentRank + 1) := by
  let mass c := (pieceVerts L J.n count c).length + (bucketPieceGraph J L N count c).m
  have hs (cs : List ℕ) (hcs : ∀ c ∈ cs, c < count) :
      (cs.map fun c => coefficient * mass c * (rank c + 1)).sum ≤
        coefficient * (cs.map mass).sum * parentRank := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hc := Nat.mul_le_mul_left (coefficient * mass c) (hrank c (hcs c (by simp)))
      have ht := ih (fun j hj => hcs j (List.mem_cons_of_mem _ hj))
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.mul_add coefficient (mass c), Nat.add_mul]
      exact Nat.add_le_add hc ht
  have hchildren := (hs (List.range count) (fun _ hc => List.mem_range.mp hc)).trans
    (Nat.mul_le_mul_right parentRank
      (Nat.mul_le_mul_left coefficient (grow_bucket_private_edge_sum_le hJ h hU)))
  rw [Nat.mul_succ]
  exact (Nat.add_le_add hlocal hchildren).trans_eq (Nat.add_comm _ _)

end MinorDecomp

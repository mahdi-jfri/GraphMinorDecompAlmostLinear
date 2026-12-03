module

public import MinorDecomp.Dyn.WramRefineGraftModStage2

import WordRAM.Sep.Bridge

/-!
# The buffers of the scratch of the graft

The scratch of the graft is one block. The stages of `refGraftComponents` see it as `53`
buffers of `L` words each and the rest. `refGraftScrBufs_of_block` cuts the block into buffers
with some contents, and `refGraftScrBlocks_eq` puts blocks of the buffers back together.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep

/-- The buffers `0` to `n - 1` of `L` words each at `p`, with the contents `s i`. -/
def refGraftScrBufs (p L : ℕ) (s : ℕ → List ℕ) : ℕ → Assn
  | 0 => 1
  | n + 1 => refGraftScrBufs p L s n * Assn.list (p + n * L) (s n)

/-- The buffers below `n` depend only on the contents below `n`. -/
lemma refGraftScrBufs_congr {p L : ℕ} {s s' : ℕ → List ℕ} :
    ∀ {n : ℕ}, (∀ i < n, s i = s' i) → refGraftScrBufs p L s n = refGraftScrBufs p L s' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [refGraftScrBufs]
    rw [refGraftScrBufs_congr (fun i hi => h i (by wr_omega)), h n (by wr_omega)]

/-- **A block is `n` buffers.** A block of `n * L` words at `p` is `n` buffers of `L` words each,
with some contents. -/
theorem refGraftScrBufs_of_block (p L : ℕ) : ∀ n : ℕ,
    Assn.block p (n * L) ≤
      ⨆ s : ℕ → List ℕ, ⌜∀ i < n, (s i).length = L⌝ * refGraftScrBufs p L s n
  | 0 => by
    rw [Nat.zero_mul, Assn.block_zero]
    exact Assn.le_iSup_of (fun _ => []) (Assn.le_pure_mul (fun i hi => absurd hi (by wr_omega))
      le_rfl)
  | n + 1 => by
    rw [Nat.succ_mul, Assn.block_add]
    refine le_trans (Assn.mul_le_mul_of_le (refGraftScrBufs_of_block p L n) le_rfl) ?_
    rw [Assn.iSup_mul]
    refine iSup_le fun s => ?_
    rw [Assn.block, Assn.mul_iSup]
    refine iSup_le fun l => ?_
    rw [mul_assoc, Assn.pure_mul_le]
    intro hs
    rw [mul_left_comm, Assn.pure_mul_le]
    intro hl
    refine Assn.le_iSup_of (fun i => if i = n then l else s i) (Assn.le_pure_mul ?_ ?_)
    · intro i hi
      by_cases h : i = n
      · subst h
        simpa using hl
      · simpa [h] using hs i (by wr_omega)
    · simp only [refGraftScrBufs, ↓reduceIte]
      exact le_of_eq (congrArg (· * Assn.list (p + n * L) l)
        (refGraftScrBufs_congr (fun i hi => by simp [Nat.ne_of_lt hi])).symm)

/-- The blocks of the buffers `0` to `n - 1` of `L` words each at `p`. -/
def refGraftScrBlocks (p L : ℕ) : ℕ → Assn
  | 0 => 1
  | n + 1 => refGraftScrBlocks p L n * Assn.block (p + n * L) L

/-- **`n` blocks of buffers are a block.** -/
theorem refGraftScrBlocks_eq (p L : ℕ) : ∀ n : ℕ,
    refGraftScrBlocks p L n = Assn.block p (n * L)
  | 0 => by rw [Nat.zero_mul, Assn.block_zero]; rfl
  | n + 1 => by rw [refGraftScrBlocks, refGraftScrBlocks_eq p L n, Nat.succ_mul, Assn.block_add]

/-- The `53` buffers of a run, written out. -/
lemma refGraftScrBufs_53 (p L : ℕ) (s : ℕ → List ℕ) :
    refGraftScrBufs p L s 53 =
      Assn.list (p) (s 0) *
      Assn.list (p + L) (s 1) *
      Assn.list (p + 2 * L) (s 2) *
      Assn.list (p + 3 * L) (s 3) *
      Assn.list (p + 4 * L) (s 4) *
      Assn.list (p + 5 * L) (s 5) *
      Assn.list (p + 6 * L) (s 6) *
      Assn.list (p + 7 * L) (s 7) *
      Assn.list (p + 8 * L) (s 8) *
      Assn.list (p + 9 * L) (s 9) *
      Assn.list (p + 10 * L) (s 10) *
      Assn.list (p + 11 * L) (s 11) *
      Assn.list (p + 12 * L) (s 12) *
      Assn.list (p + 13 * L) (s 13) *
      Assn.list (p + 14 * L) (s 14) *
      Assn.list (p + 15 * L) (s 15) *
      Assn.list (p + 16 * L) (s 16) *
      Assn.list (p + 17 * L) (s 17) *
      Assn.list (p + 18 * L) (s 18) *
      Assn.list (p + 19 * L) (s 19) *
      Assn.list (p + 20 * L) (s 20) *
      Assn.list (p + 21 * L) (s 21) *
      Assn.list (p + 22 * L) (s 22) *
      Assn.list (p + 23 * L) (s 23) *
      Assn.list (p + 24 * L) (s 24) *
      Assn.list (p + 25 * L) (s 25) *
      Assn.list (p + 26 * L) (s 26) *
      Assn.list (p + 27 * L) (s 27) *
      Assn.list (p + 28 * L) (s 28) *
      Assn.list (p + 29 * L) (s 29) *
      Assn.list (p + 30 * L) (s 30) *
      Assn.list (p + 31 * L) (s 31) *
      Assn.list (p + 32 * L) (s 32) *
      Assn.list (p + 33 * L) (s 33) *
      Assn.list (p + 34 * L) (s 34) *
      Assn.list (p + 35 * L) (s 35) *
      Assn.list (p + 36 * L) (s 36) *
      Assn.list (p + 37 * L) (s 37) *
      Assn.list (p + 38 * L) (s 38) *
      Assn.list (p + 39 * L) (s 39) *
      Assn.list (p + 40 * L) (s 40) *
      Assn.list (p + 41 * L) (s 41) *
      Assn.list (p + 42 * L) (s 42) *
      Assn.list (p + 43 * L) (s 43) *
      Assn.list (p + 44 * L) (s 44) *
      Assn.list (p + 45 * L) (s 45) *
      Assn.list (p + 46 * L) (s 46) *
      Assn.list (p + 47 * L) (s 47) *
      Assn.list (p + 48 * L) (s 48) *
      Assn.list (p + 49 * L) (s 49) *
      Assn.list (p + 50 * L) (s 50) *
      Assn.list (p + 51 * L) (s 51) *
      Assn.list (p + 52 * L) (s 52) := by
  have h : refGraftScrBufs p L s 53 =
      1 * Assn.list (p + 0 * L) (s 0) *
      Assn.list (p + 1 * L) (s 1) *
      Assn.list (p + 2 * L) (s 2) *
      Assn.list (p + 3 * L) (s 3) *
      Assn.list (p + 4 * L) (s 4) *
      Assn.list (p + 5 * L) (s 5) *
      Assn.list (p + 6 * L) (s 6) *
      Assn.list (p + 7 * L) (s 7) *
      Assn.list (p + 8 * L) (s 8) *
      Assn.list (p + 9 * L) (s 9) *
      Assn.list (p + 10 * L) (s 10) *
      Assn.list (p + 11 * L) (s 11) *
      Assn.list (p + 12 * L) (s 12) *
      Assn.list (p + 13 * L) (s 13) *
      Assn.list (p + 14 * L) (s 14) *
      Assn.list (p + 15 * L) (s 15) *
      Assn.list (p + 16 * L) (s 16) *
      Assn.list (p + 17 * L) (s 17) *
      Assn.list (p + 18 * L) (s 18) *
      Assn.list (p + 19 * L) (s 19) *
      Assn.list (p + 20 * L) (s 20) *
      Assn.list (p + 21 * L) (s 21) *
      Assn.list (p + 22 * L) (s 22) *
      Assn.list (p + 23 * L) (s 23) *
      Assn.list (p + 24 * L) (s 24) *
      Assn.list (p + 25 * L) (s 25) *
      Assn.list (p + 26 * L) (s 26) *
      Assn.list (p + 27 * L) (s 27) *
      Assn.list (p + 28 * L) (s 28) *
      Assn.list (p + 29 * L) (s 29) *
      Assn.list (p + 30 * L) (s 30) *
      Assn.list (p + 31 * L) (s 31) *
      Assn.list (p + 32 * L) (s 32) *
      Assn.list (p + 33 * L) (s 33) *
      Assn.list (p + 34 * L) (s 34) *
      Assn.list (p + 35 * L) (s 35) *
      Assn.list (p + 36 * L) (s 36) *
      Assn.list (p + 37 * L) (s 37) *
      Assn.list (p + 38 * L) (s 38) *
      Assn.list (p + 39 * L) (s 39) *
      Assn.list (p + 40 * L) (s 40) *
      Assn.list (p + 41 * L) (s 41) *
      Assn.list (p + 42 * L) (s 42) *
      Assn.list (p + 43 * L) (s 43) *
      Assn.list (p + 44 * L) (s 44) *
      Assn.list (p + 45 * L) (s 45) *
      Assn.list (p + 46 * L) (s 46) *
      Assn.list (p + 47 * L) (s 47) *
      Assn.list (p + 48 * L) (s 48) *
      Assn.list (p + 49 * L) (s 49) *
      Assn.list (p + 50 * L) (s 50) *
      Assn.list (p + 51 * L) (s 51) *
      Assn.list (p + 52 * L) (s 52) := rfl
  rw [h, Nat.zero_mul, Nat.add_zero, Nat.one_mul, one_mul]

/-- The blocks of the `53` buffers of a run, written out, are one block. -/
lemma refGraftScrBlocks_53 (p L : ℕ) :
      Assn.block (p) L *
      Assn.block (p + L) L *
      Assn.block (p + 2 * L) L *
      Assn.block (p + 3 * L) L *
      Assn.block (p + 4 * L) L *
      Assn.block (p + 5 * L) L *
      Assn.block (p + 6 * L) L *
      Assn.block (p + 7 * L) L *
      Assn.block (p + 8 * L) L *
      Assn.block (p + 9 * L) L *
      Assn.block (p + 10 * L) L *
      Assn.block (p + 11 * L) L *
      Assn.block (p + 12 * L) L *
      Assn.block (p + 13 * L) L *
      Assn.block (p + 14 * L) L *
      Assn.block (p + 15 * L) L *
      Assn.block (p + 16 * L) L *
      Assn.block (p + 17 * L) L *
      Assn.block (p + 18 * L) L *
      Assn.block (p + 19 * L) L *
      Assn.block (p + 20 * L) L *
      Assn.block (p + 21 * L) L *
      Assn.block (p + 22 * L) L *
      Assn.block (p + 23 * L) L *
      Assn.block (p + 24 * L) L *
      Assn.block (p + 25 * L) L *
      Assn.block (p + 26 * L) L *
      Assn.block (p + 27 * L) L *
      Assn.block (p + 28 * L) L *
      Assn.block (p + 29 * L) L *
      Assn.block (p + 30 * L) L *
      Assn.block (p + 31 * L) L *
      Assn.block (p + 32 * L) L *
      Assn.block (p + 33 * L) L *
      Assn.block (p + 34 * L) L *
      Assn.block (p + 35 * L) L *
      Assn.block (p + 36 * L) L *
      Assn.block (p + 37 * L) L *
      Assn.block (p + 38 * L) L *
      Assn.block (p + 39 * L) L *
      Assn.block (p + 40 * L) L *
      Assn.block (p + 41 * L) L *
      Assn.block (p + 42 * L) L *
      Assn.block (p + 43 * L) L *
      Assn.block (p + 44 * L) L *
      Assn.block (p + 45 * L) L *
      Assn.block (p + 46 * L) L *
      Assn.block (p + 47 * L) L *
      Assn.block (p + 48 * L) L *
      Assn.block (p + 49 * L) L *
      Assn.block (p + 50 * L) L *
      Assn.block (p + 51 * L) L *
      Assn.block (p + 52 * L) L = Assn.block p (53 * L) := by
  have h : refGraftScrBlocks p L 53 =
      1 * Assn.block (p + 0 * L) L *
      Assn.block (p + 1 * L) L *
      Assn.block (p + 2 * L) L *
      Assn.block (p + 3 * L) L *
      Assn.block (p + 4 * L) L *
      Assn.block (p + 5 * L) L *
      Assn.block (p + 6 * L) L *
      Assn.block (p + 7 * L) L *
      Assn.block (p + 8 * L) L *
      Assn.block (p + 9 * L) L *
      Assn.block (p + 10 * L) L *
      Assn.block (p + 11 * L) L *
      Assn.block (p + 12 * L) L *
      Assn.block (p + 13 * L) L *
      Assn.block (p + 14 * L) L *
      Assn.block (p + 15 * L) L *
      Assn.block (p + 16 * L) L *
      Assn.block (p + 17 * L) L *
      Assn.block (p + 18 * L) L *
      Assn.block (p + 19 * L) L *
      Assn.block (p + 20 * L) L *
      Assn.block (p + 21 * L) L *
      Assn.block (p + 22 * L) L *
      Assn.block (p + 23 * L) L *
      Assn.block (p + 24 * L) L *
      Assn.block (p + 25 * L) L *
      Assn.block (p + 26 * L) L *
      Assn.block (p + 27 * L) L *
      Assn.block (p + 28 * L) L *
      Assn.block (p + 29 * L) L *
      Assn.block (p + 30 * L) L *
      Assn.block (p + 31 * L) L *
      Assn.block (p + 32 * L) L *
      Assn.block (p + 33 * L) L *
      Assn.block (p + 34 * L) L *
      Assn.block (p + 35 * L) L *
      Assn.block (p + 36 * L) L *
      Assn.block (p + 37 * L) L *
      Assn.block (p + 38 * L) L *
      Assn.block (p + 39 * L) L *
      Assn.block (p + 40 * L) L *
      Assn.block (p + 41 * L) L *
      Assn.block (p + 42 * L) L *
      Assn.block (p + 43 * L) L *
      Assn.block (p + 44 * L) L *
      Assn.block (p + 45 * L) L *
      Assn.block (p + 46 * L) L *
      Assn.block (p + 47 * L) L *
      Assn.block (p + 48 * L) L *
      Assn.block (p + 49 * L) L *
      Assn.block (p + 50 * L) L *
      Assn.block (p + 51 * L) L *
      Assn.block (p + 52 * L) L := rfl
  rw [← refGraftScrBlocks_eq p L 53, h, Nat.zero_mul, Nat.add_zero, Nat.one_mul, one_mul]

/-! ## From the spec of the graft to the spec on runs -/

/-- **Weakening with a named value.** A procedure that meets `S` with the cost `T (g x)` meets
`S'` with the cost `T`, when each pre of `S'` at `y` is a pre of `S` at some `x` with `g x = y`,
and the post of `S` at `x` gives the post of `S'` at `g x`. -/
theorem refGraftMod_weaken_ex {α β : Type} {ws : ℕ} {prog : Program} {f : ℕ} {S : Spec α}
    {S' : Spec β} (g : α → β) {T : β → List ℕ → ℕ}
    (h : Meets ws prog f (S.withCost fun x args => T (g x) args))
    (hpre : ∀ y args, S'.pre y args ≤ ⨆ x, ⌜g x = y⌝ * S.pre x args)
    (hpost : ∀ x args v, S.post x args v ≤ S'.post (g x) args v) :
    Meets ws prog f (S'.withCost T) := by
  refine Meets.weaken h fun y args _ hh c _ hy => ?_
  have h1 := Assn.mul_le_mul_of_le (hpre y args) le_rfl hh c hy
  rw [Assn.iSup_mul] at h1
  obtain ⟨x, hx⟩ := (Assn.iSup_apply _ _ _).mp h1
  rw [mul_assoc] at hx
  obtain ⟨rfl, hx⟩ := Assn.pure_mul_apply.mp hx
  exact ⟨x, hx, fun v => le_trans (hpost x args v) (Assn.le_mul_gc _)⟩

/-- **The scratch and the order of a graft are the buffers and the content of a run.** For an
input `d` with the pre of the graft, a block of `cap` words and a block of `53` buffers are a
run `(R, ord0)` with `R.d = d`: the content `ord0` of the order and the contents `R.s i` of the
buffers. -/
lemma refGraftMod_pre_ex {ws : ℕ} {d : RefGraftIn} (hp : RefGraftPre d)
    (hws : refGraftWordNeed d < 2 ^ ws) {P Rst : Assn} {a p : ℕ}
    {Q : RefGraftRun ws × List ℕ → Assn}
    (h : ∀ x : RefGraftRun ws × List ℕ, x.1.d = d → x.2.length = d.h.cap →
      P * Assn.list a x.2 * refGraftScrBufs p d.bufLen x.1.s 53 * Rst ≤ Q x) :
    P * Assn.block a d.h.cap * Assn.block p (53 * d.bufLen) * Rst ≤
      ⨆ x : RefGraftRun ws × List ℕ, ⌜x.1.d = d⌝ * Q x := by
  refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
    (refGraftScrBufs_of_block p d.bufLen 53)) le_rfl) ?_
  rw [Assn.block, Assn.mul_iSup, Assn.iSup_mul]
  refine iSup_le fun s => ?_
  rw [Assn.mul_iSup, Assn.iSup_mul, Assn.iSup_mul]
  refine iSup_le fun l => ?_
  have e : P * (⌜l.length = d.h.cap⌝ * Assn.list a l) *
      (⌜∀ i < 53, (s i).length = d.bufLen⌝ * refGraftScrBufs p d.bufLen s 53) * Rst =
      ⌜l.length = d.h.cap⌝ * (⌜∀ i < 53, (s i).length = d.bufLen⌝ *
        (P * Assn.list a l * refGraftScrBufs p d.bufLen s 53 * Rst)) := by ac_rfl
  rw [e, Assn.pure_mul_le]
  intro hl
  rw [Assn.pure_mul_le]
  intro hs
  exact Assn.le_iSup_of (⟨d, s, hp, hs, hws⟩, l)
    (Assn.le_pure_mul rfl (h (⟨d, s, hp, hs, hws⟩, l) rfl hl))

end MinorDecomp.Dyn

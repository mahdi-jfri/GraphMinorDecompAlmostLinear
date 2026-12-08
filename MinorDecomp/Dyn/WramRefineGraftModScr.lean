module

public import MinorDecomp.Dyn.WramRefineGraftModStage2

import WordRAM.Sep.Bridge
import MinorDecomp.Wram.FastArithHook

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

/-- Buffers `a` through `a + n - 1` of `L` words each at `p`, with contents `s i`. -/
def refGraftScrSeg (p L : ℕ) (s : ℕ → List ℕ) (a : ℕ) : ℕ → Assn
  | 0 => 1
  | n + 1 => refGraftScrSeg p L s a n * Assn.list (p + (a + n) * L) (s (a + n))

/-- Splitting `refGraftScrBufs` at `a + b`. -/
lemma refGraftScrBufs_split (p L : ℕ) (s : ℕ → List ℕ) (a : ℕ) :
    ∀ b : ℕ, refGraftScrBufs p L s (a + b) = refGraftScrBufs p L s a * refGraftScrSeg p L s a b
  | 0 => by simp [refGraftScrSeg]
  | b + 1 => by
    rw [← Nat.add_assoc, refGraftScrBufs, refGraftScrBufs_split p L s a b, refGraftScrSeg,
      mul_assoc]

/-- Splitting a segment `refGraftScrSeg` at `b + c`. -/
lemma refGraftScrSeg_split (p L : ℕ) (s : ℕ → List ℕ) (a b : ℕ) :
    ∀ c : ℕ, refGraftScrSeg p L s a (b + c) =
      refGraftScrSeg p L s a b * refGraftScrSeg p L s (a + b) c
  | 0 => by simp [refGraftScrSeg]
  | c + 1 => by
    rw [← Nat.add_assoc, refGraftScrSeg, refGraftScrSeg_split p L s a b c, refGraftScrSeg,
      mul_assoc, Nat.add_assoc]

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

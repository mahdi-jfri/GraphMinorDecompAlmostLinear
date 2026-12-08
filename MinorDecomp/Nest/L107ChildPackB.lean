module

public import MinorDecomp.Nest.L107ChildPackFacts
public import MinorDecomp.Nest.L107ChildHost
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The last four parts of the answer

`l107ChildPackB` copies the last four parts of the answer of the children step: the child
cylinders of the two openings, then the ends of the gap radial paths of the two openings. They are
read from the words of the two openings (`l107ChildOpenWords`), and copied one after the other at
the end of the filled part of a list at `q`.

`l107ChildPackB_meets` proves the spec `l107ChildPackBSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Copy the two child cylinders and the two lists of ends of gap radial paths to `q`, from place
`k` on. -/
wram_def l107ChildPackB (copyP : ℕ) (c0, c1, q, k) {
  lv0 := mem[c0 + 5]
  le0 := mem[c0 + 7]
  lr0 := mem[c0 + 3]
  lc0 := mem[c0 + 1]
  lv1 := mem[c1 + 5]
  le1 := mem[c1 + 7]
  lr1 := mem[c1 + 3]
  lc1 := mem[c1 + 1]
  t := copyP(c0, 8 + lv0 + le0 + lr0, q, k, lc0)
  t := copyP(c1, 8 + lv1 + le1 + lr1, q, k + lc0, lc1)
  t := copyP(c0, 8 + lv0 + le0, q, k + lc0 + lc1, lr0)
  t := copyP(c1, 8 + lv1 + le1, q, k + lc0 + lc1 + lr0, lr1)
  return 0
}

/-- The four parts that `l107ChildPackB` writes, one after the other. -/
noncomputable abbrev L107ChildIn2.packB {D : ℕ → ℕ} (y : L107ChildIn2 D) : List ℕ :=
  ((l107CoreChildCyl (y.x.core l107Op0) y.c0 ++ l107CoreChildCyl (y.x.core l107Op1) y.c1) ++
    l107CoreRayEnds (y.x.core l107Op0)) ++ l107CoreRayEnds (y.x.core l107Op1)

/-- The number of words of the four parts. -/
noncomputable abbrev L107ChildIn2.packBLen {D : ℕ → ℕ} (y : L107ChildIn2 D) : ℕ :=
  (l107CoreChildCyl (y.x.core l107Op0) y.c0).length +
    (l107CoreChildCyl (y.x.core l107Op1) y.c1).length +
    (l107CoreRayEnds (y.x.core l107Op0)).length + (l107CoreRayEnds (y.x.core l107Op1)).length

/-- The time of `l107ChildPackB`. -/
noncomputable abbrev L107ChildIn2.packBCost {D : ℕ → ℕ} (y : L107ChildIn2 D) : ℕ :=
  21 * y.packBLen + 200

/-- **The spec of `l107ChildPackB`**, for a list `P` already written at `q` and `R` zeros after
it.

* **Arguments:** `[c0, c1, q, |P|]`.
* **Precondition:** the words of the two openings at `c0` and `c1`, and `P` then `R` zeros at
  `q`, with `y.packBLen ≤ R`.
* **Postcondition:** the words of the two openings are kept, and `P` then the four parts
  `y.packB` are at `q`, followed by zeros. -/
noncomputable def l107ChildPackBSpec (w : ℕ) (D : ℕ → ℕ) :
    Spec (L107ChildIn2 D × List ℕ × ℕ) where
  pre := fun (y, P, R) args => ⨆ (c0 : ℕ) (c1 : ℕ) (q : ℕ),
    ⌜args = [c0, c1, q, P.length] ∧
      c0 + (l107ChildOpenWords y.x l107Op0 c0 y.c0).length < 2 ^ w ∧
      c1 + (l107ChildOpenWords y.x l107Op1 c1 y.c1).length < 2 ^ w ∧ q + P.length + R < 2 ^ w ∧
      y.packBLen ≤ R⌝ *
    Assn.list c0 (l107ChildOpenWords y.x l107Op0 c0 y.c0) *
    Assn.list c1 (l107ChildOpenWords y.x l107Op1 c1 y.c1) *
    Assn.list q (P ++ List.replicate R 0)
  post := fun (y, P, R) args v => ⨆ (c0 : ℕ) (c1 : ℕ) (q : ℕ),
    ⌜args = [c0, c1, q, P.length] ∧ v = 0⌝ *
    Assn.list c0 (l107ChildOpenWords y.x l107Op0 c0 y.c0) *
    Assn.list c1 (l107ChildOpenWords y.x l107Op1 c1 y.c1) *
    Assn.list q ((P ++ y.packB) ++ List.replicate (R - y.packBLen) 0)

end

public section

variable {D : ℕ → ℕ}

set_option hygiene false in
/-- The vertices of the vortex cell of an opening, in the proof below. -/
local notation "xvL" o => (l107CoreVList (x.core o))
set_option hygiene false in
/-- The edges of the vortex cell of an opening, in the proof below. -/
local notation "xeL" o => (l107CoreEList (x.core o))
set_option hygiene false in
/-- The ends of the gap radial paths of an opening, in the proof below. -/
local notation "xre" o => (l107CoreRayEnds (x.core o))
set_option hygiene false in
/-- The child cylinder of the first opening, in the proof below. -/
local notation "xcy0" => (l107CoreChildCyl (x.core l107Op0) ch0)
set_option hygiene false in
/-- The child cylinder of the second opening, in the proof below. -/
local notation "xcy1" => (l107CoreChildCyl (x.core l107Op1) ch1)
set_option hygiene false in
/-- The words of the first opening, in the proof below. -/
local notation "xW0" => (l107ChildOpenWords x l107Op0 c0 ch0)
set_option hygiene false in
/-- The words of the second opening, in the proof below. -/
local notation "xW1" => (l107ChildOpenWords x l107Op1 c1 ch1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- `l107ChildPackB` meets its spec. -/
theorem l107ChildPackB_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l107ChildPackB copyP))
    (hC : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((l107ChildPackBSpec w D).withCost fun yPR _ => yPR.1.packBCost) := by
  sep_enter ⟨y, P, R⟩ with hc0 hc1 hq hR
  rcases y with ⟨x, ch0, ch1⟩
  dsimp only [L107ChildIn2.packBCost, L107ChildIn2.packBLen, L107ChildIn2.packB] at *
  have hl0 : (xW0).length = 8 + (xvL l107Op0).length + (xeL l107Op0).length +
      (xre l107Op0).length + (xcy0).length := l107RegionWords_length _ _ _ _ _
  have hl1 : (xW1).length = 8 + (xvL l107Op1).length + (xeL l107Op1).length +
      (xre l107Op1).length + (xcy1).length := l107RegionWords_length _ _ _ _ _
  -- The lengths of the four lists of each opening.
  sep_step
  obtain rfl : lv0 = (xvL l107Op0).length := hlv0.trans rfl
  sep_step
  obtain rfl : le0 = (xeL l107Op0).length := hle0.trans rfl
  sep_step
  obtain rfl : lr0 = (xre l107Op0).length := hlr0.trans rfl
  sep_step
  obtain rfl : lc0 = (xcy0).length := hlc0.trans rfl
  sep_step
  obtain rfl : lv1 = (xvL l107Op1).length := hlv1.trans rfl
  sep_step
  obtain rfl : le1 = (xeL l107Op1).length := hle1.trans rfl
  sep_step
  obtain rfl : lr1 = (xre l107Op1).length := hlr1.trans rfl
  sep_step
  obtain rfl : lc1 = (xcy1).length := hlc1.trans rfl
  -- The four copies.
  sep_step from (xW0, P ++ List.replicate R 0,
    8 + (xvL l107Op0).length + (xeL l107Op0).length + (xre l107Op0).length, P.length,
    (xcy0).length)
  rw [l107cm_copy_append, show ((xW0).drop (8 + (xvL l107Op0).length + (xeL l107Op0).length +
    (xre l107Op0).length)).take (xcy0).length = xcy0 from l107RegionWords_slice_cy _ _ _ _ _]
  sep_step from (xW1, (P ++ xcy0) ++ List.replicate (R - (xcy0).length) 0,
    8 + (xvL l107Op1).length + (xeL l107Op1).length + (xre l107Op1).length,
    (P ++ xcy0).length, (xcy1).length)
  rw [l107cm_copy_append, show ((xW1).drop (8 + (xvL l107Op1).length + (xeL l107Op1).length +
    (xre l107Op1).length)).take (xcy1).length = xcy1 from l107RegionWords_slice_cy _ _ _ _ _]
  sep_step from (xW0, ((P ++ xcy0) ++ xcy1) ++
    List.replicate (R - (xcy0).length - (xcy1).length) 0,
    8 + (xvL l107Op0).length + (xeL l107Op0).length, ((P ++ xcy0) ++ xcy1).length,
    (xre l107Op0).length)
  rw [l107cm_copy_append, show ((xW0).drop (8 + (xvL l107Op0).length +
    (xeL l107Op0).length)).take (xre l107Op0).length = xre l107Op0 from
    l107RegionWords_slice_re _ _ _ _ _]
  sep_step from (xW1, (((P ++ xcy0) ++ xcy1) ++ xre l107Op0) ++
    List.replicate (R - (xcy0).length - (xcy1).length - (xre l107Op0).length) 0,
    8 + (xvL l107Op1).length + (xeL l107Op1).length,
    (((P ++ xcy0) ++ xcy1) ++ xre l107Op0).length, (xre l107Op1).length)
  rw [l107cm_copy_append, show ((xW1).drop (8 + (xvL l107Op1).length +
    (xeL l107Op1).length)).take (xre l107Op1).length = xre l107Op1 from
    l107RegionWords_slice_re _ _ _ _ _]
  sep_apply (l107cm_list_eq (a := q) (l' := (P ++ (((xcy0 ++ xcy1) ++ xre l107Op0) ++
    xre l107Op1)) ++ List.replicate (R - ((xcy0).length + (xcy1).length +
      (xre l107Op0).length + (xre l107Op1).length)) 0))
  on_goal 2 => simp only [Nat.sub_sub, List.append_assoc]
  sep_run
  all_goals simp only [List.append_assoc]

end

end MinorDecomp

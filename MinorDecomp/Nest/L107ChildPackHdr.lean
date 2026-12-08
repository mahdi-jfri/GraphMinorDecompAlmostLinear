module

public import MinorDecomp.Nest.L107ChildPackFacts
public import MinorDecomp.Nest.L107ChildHost
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The header of the answer

`l107ChildPackHdr` writes the twelve words of the header of the answer of the children step
(`l107PackHdr`): the number of parts, then where each of the ten parts starts and where the last
one ends. It reads the lengths of the parts from the headers of the words of the two openings
(`l107ChildOpenWords`), and takes the length of the filled host as an argument.

`l107ChildPackHdr_meets` proves the spec `l107ChildPackHdrSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Write the header of the answer at `q`, for the filled host of length `hl`. It returns the
length of the answer. -/
wram_def l107ChildPackHdr (c0, c1, hl, q) {
  lv0 := mem[c0 + 5]
  lv1 := mem[c1 + 5]
  le0 := mem[c0 + 7]
  le1 := mem[c1 + 7]
  lc0 := mem[c0 + 1]
  lc1 := mem[c1 + 1]
  lr0 := mem[c0 + 3]
  lr1 := mem[c1 + 3]
  mem[q] := 10
  mem[q + 1] := 12
  s := 12 + hl
  mem[q + 2] := s
  s := s + 2
  mem[q + 3] := s
  s := s + lv0
  mem[q + 4] := s
  s := s + lv1
  mem[q + 5] := s
  s := s + le0
  mem[q + 6] := s
  s := s + le1
  mem[q + 7] := s
  s := s + lc0
  mem[q + 8] := s
  s := s + lc1
  mem[q + 9] := s
  s := s + lr0
  mem[q + 10] := s
  s := s + lr1
  mem[q + 11] := s
  return s
}

/-- The header of the answer for `y`. -/
noncomputable abbrev L107ChildIn2.ansHdr {D : ℕ → ℕ} (y : L107ChildIn2 D) : List ℕ :=
  l107PackHdr y.x.hostEnc.length (l107CoreVList (y.x.core l107Op0)).length
    (l107CoreVList (y.x.core l107Op1)).length (l107CoreEList (y.x.core l107Op0)).length
    (l107CoreEList (y.x.core l107Op1)).length (l107CoreChildCyl (y.x.core l107Op0) y.c0).length
    (l107CoreChildCyl (y.x.core l107Op1) y.c1).length (l107CoreRayEnds (y.x.core l107Op0)).length
    (l107CoreRayEnds (y.x.core l107Op1)).length

/-- The length of the answer for `y`: the last word of its header. -/
noncomputable abbrev L107ChildIn2.ansLen {D : ℕ → ℕ} (y : L107ChildIn2 D) : ℕ :=
  12 + y.x.hostEnc.length + 2 + (l107CoreVList (y.x.core l107Op0)).length +
    (l107CoreVList (y.x.core l107Op1)).length + (l107CoreEList (y.x.core l107Op0)).length +
    (l107CoreEList (y.x.core l107Op1)).length + (l107CoreChildCyl (y.x.core l107Op0) y.c0).length +
    (l107CoreChildCyl (y.x.core l107Op1) y.c1).length + (l107CoreRayEnds (y.x.core l107Op0)).length +
    (l107CoreRayEnds (y.x.core l107Op1)).length

/-- **The spec of `l107ChildPackHdr`.**

* **Arguments:** `[c0, c1, |y.x.hostEnc|, q]`.
* **Precondition:** the words of the two openings at `c0` and `c1`, and twelve free words at `q`.
* **Postcondition:** the words of the two openings are kept, and the header `y.ansHdr` is at
  `q`. The value is the length of the answer. -/
noncomputable def l107ChildPackHdrSpec (w : ℕ) (D : ℕ → ℕ) : Spec (L107ChildIn2 D) where
  pre := fun y args => ⨆ (c0 : ℕ) (c1 : ℕ) (q : ℕ),
    ⌜args = [c0, c1, y.x.hostEnc.length, q] ∧
      c0 + (l107ChildOpenWords y.x l107Op0 c0 y.c0).length < 2 ^ w ∧
      c1 + (l107ChildOpenWords y.x l107Op1 c1 y.c1).length < 2 ^ w ∧ q + 12 < 2 ^ w ∧
      y.ansLen < 2 ^ w⌝ *
    Assn.list c0 (l107ChildOpenWords y.x l107Op0 c0 y.c0) *
    Assn.list c1 (l107ChildOpenWords y.x l107Op1 c1 y.c1) * Assn.free q 12
  post := fun y args v => ⨆ (c0 : ℕ) (c1 : ℕ) (q : ℕ),
    ⌜args = [c0, c1, y.x.hostEnc.length, q] ∧ v = y.ansLen⌝ *
    Assn.list c0 (l107ChildOpenWords y.x l107Op0 c0 y.c0) *
    Assn.list c1 (l107ChildOpenWords y.x l107Op1 c1 y.c1) * Assn.list q y.ansHdr

end

public section

variable {D : ℕ → ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- `l107ChildPackHdr` meets its spec. -/
theorem l107ChildPackHdr_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107ChildPackHdr) :
    Meets w p f ((l107ChildPackHdrSpec w D).withCost fun _ _ => 300) := by
  sep_enter y with hc0 hc1 hq hlen
  rcases y with ⟨x, ch0, ch1⟩
  dsimp only [L107ChildIn2.ansLen, L107ChildIn2.ansHdr] at *
  have hl0 := l107RegionWords_length c0 (l107CoreVList (x.core l107Op0))
    (l107CoreEList (x.core l107Op0)) (l107CoreRayEnds (x.core l107Op0))
    (l107CoreChildCyl (x.core l107Op0) ch0)
  have hl1 := l107RegionWords_length c1 (l107CoreVList (x.core l107Op1))
    (l107CoreEList (x.core l107Op1)) (l107CoreRayEnds (x.core l107Op1))
    (l107CoreChildCyl (x.core l107Op1) ch1)
  rw [show l107RegionWords c0 (l107CoreVList (x.core l107Op0)) (l107CoreEList (x.core l107Op0))
    (l107CoreRayEnds (x.core l107Op0)) (l107CoreChildCyl (x.core l107Op0) ch0) =
    l107ChildOpenWords x l107Op0 c0 ch0 from rfl] at hl0
  rw [show l107RegionWords c1 (l107CoreVList (x.core l107Op1)) (l107CoreEList (x.core l107Op1))
    (l107CoreRayEnds (x.core l107Op1)) (l107CoreChildCyl (x.core l107Op1) ch1) =
    l107ChildOpenWords x l107Op1 c1 ch1 from rfl] at hl1
  sep_step
  obtain rfl : lv0 = (l107CoreVList (x.core l107Op0)).length := hlv0.trans rfl
  sep_step
  obtain rfl : lv1 = (l107CoreVList (x.core l107Op1)).length := hlv1.trans rfl
  sep_step
  obtain rfl : le0 = (l107CoreEList (x.core l107Op0)).length := hle0.trans rfl
  sep_step
  obtain rfl : le1 = (l107CoreEList (x.core l107Op1)).length := hle1.trans rfl
  sep_step
  obtain rfl : lc0 = (l107CoreChildCyl (x.core l107Op0) ch0).length := hlc0.trans rfl
  sep_step
  obtain rfl : lc1 = (l107CoreChildCyl (x.core l107Op1) ch1).length := hlc1.trans rfl
  sep_step
  obtain rfl : lr0 = (l107CoreRayEnds (x.core l107Op0)).length := hlr0.trans rfl
  sep_step
  obtain rfl : lr1 = (l107CoreRayEnds (x.core l107Op1)).length := hlr1.trans rfl
  sep_apply (show Assn.free q 12 = Assn.list q (List.replicate 12 0) from rfl)
  iterate 22 sep_step
  subst_vars
  sep_apply (l107cm_list_eq (a := q) (l' := l107PackHdr x.hostEnc.length
    (l107CoreVList (x.core l107Op0)).length (l107CoreVList (x.core l107Op1)).length
    (l107CoreEList (x.core l107Op0)).length (l107CoreEList (x.core l107Op1)).length
    (l107CoreChildCyl (x.core l107Op0) ch0).length (l107CoreChildCyl (x.core l107Op1) ch1).length
    (l107CoreRayEnds (x.core l107Op0)).length (l107CoreRayEnds (x.core l107Op1)).length))
  on_goal 2 => rfl
  sep_run

end

end MinorDecomp

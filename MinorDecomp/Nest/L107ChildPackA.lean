module

public import MinorDecomp.Nest.L107ChildPackFacts
public import MinorDecomp.Nest.L107ChildHost
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The first five parts after the host

`l107ChildPackA` copies the first five parts that follow the filled host in the answer of the
children step: the two holes (from the drawing), the vertices of the two vortex cells and the
edges of the two vortex cells (from the words of the two openings, `l107ChildOpenWords`). It
copies them one after the other into the free memory at `q`.

`l107ChildPackA_meets` proves the spec `l107ChildPackASpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Copy the holes and the four lists of the two vortex cells to `q`. It returns the number of
words copied. -/
wram_def l107ChildPackA (copyP : ℕ) (n, drP, c0, c1, q) {
  L := 3 * n + 2
  hE := mem[drP + 19 + 4 * L]
  t := copyP(drP, hE, q, 0, 2)
  lv0 := mem[c0 + 5]
  lv1 := mem[c1 + 5]
  le0 := mem[c0 + 7]
  le1 := mem[c1 + 7]
  t := copyP(c0, 8, q, 2, lv0)
  t := copyP(c1, 8, q, 2 + lv0, lv1)
  t := copyP(c0, 8 + lv0, q, 2 + lv0 + lv1, le0)
  t := copyP(c1, 8 + lv1, q, 2 + lv0 + lv1 + le0, le1)
  return 2 + lv0 + lv1 + le0 + le1
}

/-- The five parts that `l107ChildPackA` writes, one after the other. -/
noncomputable abbrev L107ChildIn2.packA {D : ℕ → ℕ} (y : L107ChildIn2 D) : List ℕ :=
  ((((List.ofFn fun o => (y.x.idx.d.hole o).1) ++ l107CoreVList (y.x.core l107Op0)) ++
    l107CoreVList (y.x.core l107Op1)) ++ l107CoreEList (y.x.core l107Op0)) ++
    l107CoreEList (y.x.core l107Op1)

/-- The number of words of the five parts. -/
noncomputable abbrev L107ChildIn2.packALen {D : ℕ → ℕ} (y : L107ChildIn2 D) : ℕ :=
  2 + (l107CoreVList (y.x.core l107Op0)).length + (l107CoreVList (y.x.core l107Op1)).length +
    (l107CoreEList (y.x.core l107Op0)).length + (l107CoreEList (y.x.core l107Op1)).length

/-- The time of `l107ChildPackA`. -/
noncomputable abbrev L107ChildIn2.packACost {D : ℕ → ℕ} (y : L107ChildIn2 D) : ℕ :=
  21 * y.packALen + 200

/-- **The spec of `l107ChildPackA`**, for the free memory of `R` words at `q`.

* **Arguments:** `[n, drP, c0, c1, q]`.
* **Precondition:** the drawing at `drP`, the words of the two openings at `c0` and `c1`, and
  `R` free words at `q`, with `y.packALen ≤ R`.
* **Postcondition:** the lists are kept, and the five parts `y.packA` are at `q`, followed by
  zeros. The value is their number of words, `y.packALen`. -/
noncomputable def l107ChildPackASpec (w : ℕ) (D : ℕ → ℕ) : Spec (L107ChildIn2 D × ℕ) where
  pre := fun (y, R) args => ⨆ (drP : ℕ) (c0 : ℕ) (c1 : ℕ) (q : ℕ),
    ⌜args = [y.x.idx.I.n, drP, c0, c1, q] ∧ drP + y.x.idx.d.words.length < 2 ^ w ∧
      c0 + (l107ChildOpenWords y.x l107Op0 c0 y.c0).length < 2 ^ w ∧
      c1 + (l107ChildOpenWords y.x l107Op1 c1 y.c1).length < 2 ^ w ∧ q + R < 2 ^ w ∧
      y.packALen ≤ R⌝ *
    Assn.list drP y.x.idx.d.words * Assn.list c0 (l107ChildOpenWords y.x l107Op0 c0 y.c0) *
    Assn.list c1 (l107ChildOpenWords y.x l107Op1 c1 y.c1) * Assn.free q R
  post := fun (y, R) args v => ⨆ (drP : ℕ) (c0 : ℕ) (c1 : ℕ) (q : ℕ),
    ⌜args = [y.x.idx.I.n, drP, c0, c1, q] ∧ v = y.packALen⌝ *
    Assn.list drP y.x.idx.d.words * Assn.list c0 (l107ChildOpenWords y.x l107Op0 c0 y.c0) *
    Assn.list c1 (l107ChildOpenWords y.x l107Op1 c1 y.c1) *
    Assn.list q (y.packA ++ List.replicate (R - y.packALen) 0)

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
/-- The words of an opening, in the proof below. -/
local notation "xW0" => (l107ChildOpenWords x l107Op0 c0 ch0)
set_option hygiene false in
/-- The words of an opening, in the proof below. -/
local notation "xW1" => (l107ChildOpenWords x l107Op1 c1 ch1)
set_option hygiene false in
/-- The holes, in the proof below. -/
local notation "xHo" => (List.ofFn fun o => (x.idx.d.hole o).1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- `l107ChildPackA` meets its spec. -/
theorem l107ChildPackA_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l107ChildPackA copyP))
    (hC : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((l107ChildPackASpec w D).withCost fun yR _ => yR.1.packACost) := by
  sep_enter ⟨y, R⟩ with hdr hc0 hc1 hq hR
  rcases y with ⟨x, ch0, ch1⟩
  dsimp only [L107ChildIn2.packACost, L107ChildIn2.packALen, L107ChildIn2.packA] at *
  -- The facts about the lists.
  have hpl := x.dr_parts_length
  have hWl : x.idx.d.parts.length + 2 ≤ x.idx.d.words.length := by
    have := encParts_length x.idx.d.parts
    rw [show x.idx.d.words = encParts x.idx.d.parts from rfl, this]
    wr_omega
  have hholefit : partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2) + 1) + 2 ≤
      x.idx.d.words.length := by
    have h := partStart_add_le x.idx.d.parts (i := 18 + 4 * (3 * x.idx.I.n + 2)) (by wr_omega)
    rw [x.dr_getD_holes, List.length_ofFn] at h
    rw [show 17 + 4 * (3 * x.idx.I.n + 2) + 1 = 18 + 4 * (3 * x.idx.I.n + 2) by wr_omega]
    exact h
  have hgE : ∀ h, x.idx.d.words[4 * (3 * x.idx.I.n + 2) + 19]'h =
      partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2) + 1) :=
    fun h => x.dr_get (by wr_omega) (by wr_omega) h
  have hslO := x.holes_slice
  have hho : (xHo).length = 2 := List.length_ofFn
  have hl0 : (xW0).length = 8 + (xvL l107Op0).length + (xeL l107Op0).length +
      (l107CoreRayEnds (x.core l107Op0)).length + (l107CoreChildCyl (x.core l107Op0) ch0).length :=
    l107RegionWords_length _ _ _ _ _
  have hl1 : (xW1).length = 8 + (xvL l107Op1).length + (xeL l107Op1).length +
      (l107CoreRayEnds (x.core l107Op1)).length + (l107CoreChildCyl (x.core l107Op1) ch1).length :=
    l107RegionWords_length _ _ _ _ _
  -- The words of the drawing and the start of the holes are not unfolded below.
  generalize hWd : x.idx.d.words = W at *
  generalize partStart x.idx.d.parts (17 + 4 * (3 * x.idx.I.n + 2) + 1) = s18 at *
  sep_apply (show Assn.free q R = Assn.list q (List.replicate R 0) from rfl)
  -- The holes.
  sep_step
  subst hL
  sep_step
  obtain rfl : hE = s18 := hhE.trans (hgE _)
  sep_step from (W, List.replicate R 0, hE, 0, 2)
  rw [l107cm_copy_first, hslO]
  -- The lengths of the four lists.
  sep_step
  obtain rfl : lv0 = (xvL l107Op0).length := hlv0.trans rfl
  sep_step
  obtain rfl : lv1 = (xvL l107Op1).length := hlv1.trans rfl
  sep_step
  obtain rfl : le0 = (xeL l107Op0).length := hle0.trans rfl
  sep_step
  obtain rfl : le1 = (xeL l107Op1).length := hle1.trans rfl
  -- The four lists.
  sep_step from (xW0, xHo ++ List.replicate (R - 2) 0, 8, (xHo).length, (xvL l107Op0).length)
  rw [l107cm_copy_append, show ((xW0).drop 8).take (xvL l107Op0).length = xvL l107Op0 from
    l107RegionWords_slice_v _ _ _ _ _]
  sep_step from (xW1, (xHo ++ xvL l107Op0) ++ List.replicate (R - 2 - (xvL l107Op0).length) 0, 8,
    (xHo ++ xvL l107Op0).length, (xvL l107Op1).length)
  rw [l107cm_copy_append, show ((xW1).drop 8).take (xvL l107Op1).length = xvL l107Op1 from
    l107RegionWords_slice_v _ _ _ _ _]
  sep_step from (xW0, ((xHo ++ xvL l107Op0) ++ xvL l107Op1) ++
    List.replicate (R - 2 - (xvL l107Op0).length - (xvL l107Op1).length) 0,
    8 + (xvL l107Op0).length, ((xHo ++ xvL l107Op0) ++ xvL l107Op1).length, (xeL l107Op0).length)
  rw [l107cm_copy_append, show ((xW0).drop (8 + (xvL l107Op0).length)).take
    (xeL l107Op0).length = xeL l107Op0 from l107RegionWords_slice_e _ _ _ _ _]
  sep_step from (xW1, (((xHo ++ xvL l107Op0) ++ xvL l107Op1) ++ xeL l107Op0) ++
    List.replicate (R - 2 - (xvL l107Op0).length - (xvL l107Op1).length -
      (xeL l107Op0).length) 0,
    8 + (xvL l107Op1).length, (((xHo ++ xvL l107Op0) ++ xvL l107Op1) ++ xeL l107Op0).length,
    (xeL l107Op1).length)
  rw [l107cm_copy_append, show ((xW1).drop (8 + (xvL l107Op1).length)).take
    (xeL l107Op1).length = xeL l107Op1 from l107RegionWords_slice_e _ _ _ _ _]
  sep_apply (l107cm_list_eq (a := q) (l' := ((((xHo ++ xvL l107Op0) ++ xvL l107Op1) ++
    xeL l107Op0) ++ xeL l107Op1) ++ List.replicate (R - (2 + (xvL l107Op0).length +
      (xvL l107Op1).length + (xeL l107Op0).length + (xeL l107Op1).length)) 0))
  on_goal 2 => simp only [Nat.sub_sub]
  subst hWd
  sep_run
  all_goals rfl

end

end MinorDecomp

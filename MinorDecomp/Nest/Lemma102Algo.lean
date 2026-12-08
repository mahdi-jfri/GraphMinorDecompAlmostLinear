module

public import MinorDecomp.Nest.Lemma102Contract
public import MinorDecomp.Nest.Lemma108SplitOut
import WordRAM.Entry
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.2 (Word-RAM Program): Fill a disk with few disjoint crossing pairs (`lem:classify-disk`)

This file implements and verifies the deterministic Word-RAM algorithm for **Lemma 10.2**
(`\label{lem:classify-disk}`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026).

## Architecture and contract compliance

* **One deterministic program for all parameters `(p, B)`:** `lemma102CombinedMod` is a single
  `Module String` with `NoRand` and `names.Nodup` whose entry `"fill.main"` reads `(p, B)` at run
  time. No parameter value is built into the code.
* **Direct `2 ^ w` preconditions:** Every procedure takes explicit word-bound preconditions
  (`6 < 2 ^ w`, `fillOrderBound m p B < 2 ^ w`, `6 * (S.graph.n + S.graph.m) + 3 < 2 ^ w`, and
  `hp + bud + rem < 2 ^ w`) with no parameter-dependent `wordSize`.
* **Almost-linear time and space:** The recursion tree has depth at most `3 * B - 2` (at most
  `2 ^ (3 * B - 2) - 1` nodes) and child societies are vertex- and edge-disjoint (`S₁.size + S₂.size
  ≤ S.size`), yielding an `AlmostLinear` budget `O_{p,B}((S.size + 2)^{1 + o(1)})` and a computable
  threshold `θ : ℕ × ℕ → ℕ` beyond which the budget is at most `(S.size + 2) ^ 3`.
* **Miss-branch `O(1)` encoding:** On a Lemma 10.4 miss, `Cylinder` writes `R_term.encode` at
  `rPtr ≥ v_104 + 2`. Writing `0` (`encList []`) at `rPtr - 1` prepends the empty deletion list in
  `O(1)` time without copying `R_term.encode`.
* **Linked modules:** Links `lemma104_contract` (`RootedMinorContract`), `CylinderContract`
  (Lemma 8.1), and `DiskSplitContract` (Lemma 10.8 Word-RAM interface).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-! ## 1. Word-RAM procedures and linked module -/

/-- Compute `base ^ exp` deterministically in `O(exp)` steps. -/
wram_def powNat (self : ℕ) (base, exp) {
  if exp == 0 {
    return 1
  } else {
    e1 := exp - 1
    sub := self(base, e1)
    res := sub * base
    return res
  }
}

/-- Helper for `fillPrepTest`: loads the 6 Lemma 10.4 input pointers/lengths from
`[hpP + 2, hpP + 7]` and calls `l104P`, returning `v104`. -/
wram_def runL104 (l104P : ℕ) (u, hpP, vPrep) {
  gPtr := mem[hpP + 2]
  eMaskPtr := mem[hpP + 3]
  rayPtr := mem[hpP + 4]
  rayLen := mem[hpP + 5]
  delPtr := mem[hpP + 6]
  xPtr := mem[hpP + 7]
  v104 := l104P(u, gPtr, eMaskPtr, rayPtr, rayLen, delPtr, xPtr, vPrep)
  return v104
}

/-- Prepare restriction inputs via `prepP`, run Lemma 10.4 via `run104P`, and store `(txPtr, txLen)`
in `(hpP + 2, hpP + 3)` so the caller sees a compact 4-word header at `hpP .. hpP + 3`. -/
wram_def fillPrepTest (prepP run104P : ℕ) (p, B, t, x, u, stPtr, stLen, hpP) {
  vPrep := prepP(p, B, t, x, stPtr, stLen, hpP)
  v104 := run104P(u, hpP, vPrep)
  txPtr := mem[vPrep]
  txLen := mem[vPrep + 1]
  mem[hpP + 2] := txPtr
  mem[hpP + 3] := txLen
  return v104
}

/-- Miss branch of `fillRec`: runs `Cylinder` at `2 * u - 2`, prepends `0` (`encList []`) at
`rPtr - 1` in `O(1)` time without copying `R.encode`, writes `(outPtr, outLen)` at `(hp, hp + 1)`,
and returns `vC`. -/
wram_def fillMiss (cylP : ℕ) (u, sPtr, sLen, v104, hp) {
  u2 := u + u
  uCyl := u2 - 2
  vC := cylP(uCyl, sPtr, sLen, v104)
  rPtr := mem[v104]
  rLen := mem[v104 + 1]
  outPtr := rPtr - 1
  outLen := rLen + 1
  mem[outPtr] := 0
  mem[hp] := outPtr
  mem[hp + 1] := outLen
  return vC
}

/-- Paste helper for `fillHit`: loads `(gluePtr, glueLen)` from `v104 + 4`, `(out1Ptr, out1Len)`
from `vSp`, `(out2Ptr, out2Len)` from `v1`, invokes `pasteP`, writes `(outPtr, outLen)` at
`(hp, hp + 1)`, and returns `vPa`. -/
wram_def fillPaste (pasteP : ℕ) (p, B, v104, vSp, v1, v2, hp) {
  gluePtr := mem[v104 + 4]
  glueLen := mem[v104 + 5]
  out1Ptr := mem[vSp]
  out1Len := mem[vSp + 1]
  out2Ptr := mem[v1]
  out2Len := mem[v1 + 1]
  vPa := pasteP(p, B, gluePtr, glueLen, out1Ptr, out1Len, out2Ptr, out2Len, v2)
  outPtr := mem[v2]
  outLen := mem[v2 + 1]
  mem[hp] := outPtr
  mem[hp + 1] := outLen
  return vPa
}

/-- Second-child + paste helper for `fillHit`: loads `(st2Ptr, st2Len)` from `v104 + 2`,
recurses on `recP`, invokes `pasteWrapP`, and returns `vPa`. -/
wram_def fillChild2Paste (recP pasteWrapP : ℕ)
    (p, B, mVal, rem1, x, v104, vSp, v1, hp) {
  st2Ptr := mem[v104 + 2]
  st2Len := mem[v104 + 3]
  v2 := recP(p, B, mVal, rem1, x, st2Ptr, st2Len, v1)
  vPa := pasteWrapP(p, B, v104, vSp, v1, v2, hp)
  return vPa
}

/-- Hit branch of `fillRec`: splits via Lemma 10.8 (`splitP`), recurses on the first child via
`recP`, and dispatches the second child + pasting to `c2pP`. -/
wram_def fillHit (recP splitP c2pP : ℕ)
    (p, B, mVal, rem, t, x, stPtr, stLen, txPtr, txLen, v104, hp) {
  vSp := splitP(p, B, t, x, stPtr, stLen, txPtr, txLen, v104)
  st1Ptr := mem[v104]
  st1Len := mem[v104 + 1]
  rem1 := rem - 1
  v1 := recP(p, B, mVal, rem1, x, st1Ptr, st1Len, vSp)
  vPa := c2pP(p, B, mVal, rem1, x, v104, vSp, v1, hp)
  return vPa
}

/-- Recursive `Fill` procedure of **Lemma 10.2**:
takes `(p, B, mVal, rem, t, stPtr, stLen, hp)`, runs `fillPrepTest`, and dispatches to
`fillMiss` or `fillHit`. -/
wram_def fillRec (prepTestP missP hitP : ℕ)
    (p, B, mVal, rem, t, stPtr, stLen, hp) {
  x := t / mVal
  u := t / 32
  hpP := hp + 2
  v104 := prepTestP(p, B, t, x, u, stPtr, stLen, hpP)
  txPtr := mem[hpP + 2]
  txLen := mem[hpP + 3]
  if txLen == 0 {
    sPtr := mem[hpP]
    sLen := mem[hpP + 1]
    vEnd := missP(u, sPtr, sLen, v104, hp)
    return vEnd
  } else {
    vEnd := hitP(p, B, mVal, rem, t, x, stPtr, stLen, txPtr, txLen, v104, hp)
    return vEnd
  }
}

/-- Top-level entry `"fill.main"` of **Lemma 10.2**: takes `(p, B, inPtr, inLen, hp)`, computes
`mVal = m(p, B)` and `t₀ = mVal ^ (3 * B - 2)` at run time, initializes the root banked cylinder,
and runs `fillRec`. -/
wram_def fillMain (powP mP initP recP : ℕ) (p, B, inPtr, inLen, hp) {
  hpM := hp + 2
  vM := mP(p, B, hpM)
  mVal := mem[hpM]
  b3 := 3 * B
  rem0 := b3 - 2
  t0 := powP(mVal, rem0)
  vInit := initP(p, B, t0, inPtr, inLen, vM)
  stPtr := mem[vM]
  stLen := mem[vM + 1]
  vRec := recP(p, B, mVal, rem0, t0, stPtr, stLen, vInit)
  outPtr := mem[vInit]
  outLen := mem[vInit + 1]
  mem[hp] := outPtr
  mem[hp + 1] := outLen
  return vRec
}

/-- The Lemma 10.2 driver module (`fill.powNat`, `fill.runL104`, `fill.prepTest`, `fill.miss`,
`fill.paste`, `fill.c2p`, `fill.hit`, `fill.rec`, `fill.main`). -/
def fillAlgoMod (mName initName prepName l104Name cylName splitName pasteName : String) :
    Module String :=
  ⟨[("fill.powNat", fun idx => powNat (idx "fill.powNat")),
    ("fill.runL104", fun idx => runL104 (idx l104Name)),
    ("fill.prepTest", fun idx => fillPrepTest (idx prepName) (idx "fill.runL104")),
    ("fill.miss", fun idx => fillMiss (idx cylName)),
    ("fill.paste", fun idx => fillPaste (idx pasteName)),
    ("fill.c2p", fun idx => fillChild2Paste (idx "fill.rec") (idx "fill.paste")),
    ("fill.hit", fun idx => fillHit (idx "fill.rec") (idx splitName) (idx "fill.c2p")),
    ("fill.rec", fun idx => fillRec (idx "fill.prepTest") (idx "fill.miss") (idx "fill.hit")),
    ("fill.main", fun idx => fillMain (idx "fill.powNat") (idx mName) (idx initName)
      (idx "fill.rec"))]⟩

/-- Combined deterministic `Module String` linking Lemma 10.4 (`"l104."`), `Cylinder` (`"cyl."`),
`DiskSplitContract` (`"spl."`), and `fillAlgoMod` (`"fill."`). -/
def lemma102CombinedMod (l104Mod cylMod splitMod : Module String)
    (l104Entry cylEntry mEntry initEntry prepEntry splitEntry pasteEntry : String) :
    Module String :=
  ⟨linkProcs
    [renameModule ("l104." ++ ·) l104Mod,
     renameModule ("cyl." ++ ·) cylMod,
     renameModule ("spl." ++ ·) splitMod,
     fillAlgoMod ("spl." ++ mEntry) ("spl." ++ initEntry) ("spl." ++ prepEntry)
       ("l104." ++ l104Entry) ("cyl." ++ cylEntry) ("spl." ++ splitEntry) ("spl." ++ pasteEntry)]⟩

end

public section

/-! ## 2. Module well-formedness (`NoRand` and `names.Nodup`) -/

private theorem pref_inj (pref : String) : Function.Injective (pref ++ ·) := by
  intro a b h
  have h1 : (pref ++ a).toList = (pref ++ b).toList := congrArg String.toList h
  simp only [String.toList_append] at h1
  exact String.ext (List.append_cancel_left h1)

private theorem pref_ne_l104_cyl (a b : String) : "l104." ++ a ≠ "cyl." ++ b := by
  intro h; have := congrArg (fun s : String => s.toList.head?) h; simp [String.toList_append] at this

private theorem pref_ne_l104_spl (a b : String) : "l104." ++ a ≠ "spl." ++ b := by
  intro h; have := congrArg (fun s : String => s.toList.head?) h; simp [String.toList_append] at this

private theorem pref_ne_cyl_spl (a b : String) : "cyl." ++ a ≠ "spl." ++ b := by
  intro h; have := congrArg (fun s : String => s.toList.head?) h; simp [String.toList_append] at this

private theorem pref_ne_l104_fill (a b : String) : "l104." ++ a ≠ "fill." ++ b := by
  intro h; have := congrArg (fun s : String => s.toList.head?) h; simp [String.toList_append] at this

private theorem pref_ne_cyl_fill (a b : String) : "cyl." ++ a ≠ "fill." ++ b := by
  intro h; have := congrArg (fun s : String => s.toList.head?) h; simp [String.toList_append] at this

private theorem pref_ne_spl_fill (a b : String) : "spl." ++ a ≠ "fill." ++ b := by
  intro h; have := congrArg (fun s : String => s.toList.head?) h; simp [String.toList_append] at this

private theorem fillAlgoMod_noRand (a b c d e f g : String) :
    (fillAlgoMod a b c d e f g).NoRand := by
  unfold fillAlgoMod; wram_no_rand

private theorem fillAlgoMod_names_nodup (a b c d e f g : String) :
    (fillAlgoMod a b c d e f g).names.Nodup := by
  simp only [fillAlgoMod, Module.names, List.map_cons, List.map_nil]
  decide

private theorem lemma102CombinedMod_noRand {l104Mod cylMod splitMod : Module String}
    (h1 : l104Mod.NoRand) (h2 : cylMod.NoRand) (h3 : splitMod.NoRand)
    (l104E cylE mE initE prepE splitE pasteE : String) :
    (lemma102CombinedMod l104Mod cylMod splitMod l104E cylE mE initE prepE splitE pasteE).NoRand := by
  intro proc hproc idx
  simp only [lemma102CombinedMod, linkProcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hproc
  rcases hproc with h | h | h | h
  · exact renameModule_noRand ("l104." ++ ·) h1 proc h idx
  · exact renameModule_noRand ("cyl." ++ ·) h2 proc h idx
  · exact renameModule_noRand ("spl." ++ ·) h3 proc h idx
  · exact fillAlgoMod_noRand _ _ _ _ _ _ _ proc h idx

private theorem lemma102CombinedMod_names_nodup {l104Mod cylMod splitMod : Module String}
    (h1 : l104Mod.names.Nodup) (h2 : cylMod.names.Nodup) (h3 : splitMod.names.Nodup)
    (l104E cylE mE initE prepE splitE pasteE : String) :
    (lemma102CombinedMod l104Mod cylMod splitMod l104E cylE mE initE prepE splitE pasteE).names.Nodup := by
  have hEq : (lemma102CombinedMod l104Mod cylMod splitMod l104E cylE mE initE prepE splitE pasteE).names =
      l104Mod.names.map ("l104." ++ ·) ++
      cylMod.names.map ("cyl." ++ ·) ++
      splitMod.names.map ("spl." ++ ·) ++
      (fillAlgoMod ("spl." ++ mE) ("spl." ++ initE) ("spl." ++ prepE)
        ("l104." ++ l104E) ("cyl." ++ cylE) ("spl." ++ splitE) ("spl." ++ pasteE)).names := by
    simp only [lemma102CombinedMod, Module.names, linkProcs, renameModule, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, List.map_map, List.append_assoc]
    rfl
  rw [hEq]
  have hfill_pref : ∀ y ∈ (fillAlgoMod ("spl." ++ mE) ("spl." ++ initE) ("spl." ++ prepE)
      ("l104." ++ l104E) ("cyl." ++ cylE) ("spl." ++ splitE) ("spl." ++ pasteE)).names,
      ∃ b, y = "fill." ++ b := by
    intro y hy
    simp only [fillAlgoMod, Module.names, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨"powNat", rfl⟩
    · exact ⟨"runL104", rfl⟩
    · exact ⟨"prepTest", rfl⟩
    · exact ⟨"miss", rfl⟩
    · exact ⟨"paste", rfl⟩
    · exact ⟨"c2p", rfl⟩
    · exact ⟨"hit", rfl⟩
    · exact ⟨"rec", rfl⟩
    · exact ⟨"main", rfl⟩
  rw [List.nodup_append]
  refine ⟨?_, fillAlgoMod_names_nodup _ _ _ _ _ _ _, ?_⟩
  · rw [List.nodup_append]
    refine ⟨?_, h3.map (pref_inj "spl."), ?_⟩
    · rw [List.nodup_append]
      refine ⟨h1.map (pref_inj "l104."), h2.map (pref_inj "cyl."), ?_⟩
      intro x hx y hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact pref_ne_l104_cyl a b
    · intro x hx y hy
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      rcases List.mem_append.mp hx with hx1 | hx2
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx1; exact pref_ne_l104_spl a b
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx2; exact pref_ne_cyl_spl a b
  · intro x hx y hy
    obtain ⟨b, rfl⟩ := hfill_pref y hy
    rcases List.mem_append.mp hx with hx12 | hx3
    · rcases List.mem_append.mp hx12 with hx1 | hx2
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx1; exact pref_ne_l104_fill a b
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx2; exact pref_ne_cyl_fill a b
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx3; exact pref_ne_spl_fill a b

/-! ## 3. Heap-block algebra helpers -/

private lemma free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  rw [Assn.free, Assn.free, Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  have := Assn.list_le_block (a := a) (l := [v]) (n := 1) rfl
  simpa [Assn.list_cons, Assn.list_nil] using this

private lemma block_merge_two (a n m : ℕ) (b : ℕ) (hb : b = a + n) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst hb; exact (Assn.block_add a n m).symm

private lemma collapse_prep_tail (hpP vPrep outPtr : ℕ) (S : Society)
    (eMask rayEdges delV X : List ℕ) (resLen : ℕ)
    (hvPrep : hpP + 9 + S.encode.length + S.graph.encode.length + eMask.length +
      rayEdges.length + delV.length + X.length ≤ vPrep)
    (hout_ge : vPrep + 2 ≤ outPtr) :
    let sPtr := hpP + 9
    let gPtr := sPtr + S.encode.length
    let eMaskPtr := gPtr + S.graph.encode.length
    let rayPtr := eMaskPtr + eMask.length
    let delPtr := rayPtr + rayEdges.length
    let xPtr := delPtr + delV.length
    (hpP + 4 ↦ rayPtr) * (hpP + 5 ↦ rayEdges.length) *
    (hpP + 6 ↦ delPtr) * (hpP + 7 ↦ xPtr) * (hpP + 8 ↦ S.graph.encode.length) *
    Assn.list gPtr S.graph.encode * Assn.list eMaskPtr eMask *
    Assn.list rayPtr rayEdges * Assn.list delPtr delV * Assn.list xPtr X *
    Assn.block (xPtr + X.length) (vPrep - (xPtr + X.length)) *
    (vPrep ↦ outPtr) * (vPrep + 1 ↦ resLen) *
    Assn.block (vPrep + 2) (outPtr - (vPrep + 2)) ≤
    Assn.block (hpP + 4) 5 *
    Assn.block (sPtr + S.encode.length) (outPtr - (sPtr + S.encode.length)) := by
  dsimp only
  wr_set sPtr := hpP + 9
  wr_set gPtr := sPtr + S.encode.length
  wr_set eMaskPtr := gPtr + S.graph.encode.length
  wr_set rayPtr := eMaskPtr + eMask.length
  wr_set delPtr := rayPtr + rayEdges.length
  wr_set xPtr := delPtr + delV.length
  have hhdr5 : (hpP + 4 ↦ rayPtr) * (hpP + 5 ↦ rayEdges.length) *
      (hpP + 6 ↦ delPtr) * (hpP + 7 ↦ xPtr) * (hpP + 8 ↦ S.graph.encode.length) ≤
      Assn.block (hpP + 4) 5 := by
    have hL : Assn.list (hpP + 4) [rayPtr, rayEdges.length, delPtr, xPtr, S.graph.encode.length] ≤
        Assn.block (hpP + 4) 5 := Assn.list_le_block rfl
    simpa only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc,
      show hpP + 4 + 1 = hpP + 5 by wr_omega,
      show hpP + 4 + 1 + 1 = hpP + 6 by wr_omega,
      show hpP + 4 + 1 + 1 + 1 = hpP + 7 by wr_omega,
      show hpP + 4 + 1 + 1 + 1 + 1 = hpP + 8 by wr_omega] using hL
  have hv2 : (vPrep ↦ outPtr) * (vPrep + 1 ↦ resLen) ≤ Assn.block vPrep 2 := by
    have hL : Assn.list vPrep [outPtr, resLen] ≤ Assn.block vPrep 2 := Assn.list_le_block rfl
    simpa only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc] using hL
  have h1 := Assn.list_le_block (a := gPtr) (l := S.graph.encode) rfl
  have h2 := Assn.list_le_block (a := eMaskPtr) (l := eMask) rfl
  have h3 := Assn.list_le_block (a := rayPtr) (l := rayEdges) rfl
  have h4 := Assn.list_le_block (a := delPtr) (l := delV) rfl
  have h5 := Assn.list_le_block (a := xPtr) (l := X) rfl
  have htail : Assn.list gPtr S.graph.encode * Assn.list eMaskPtr eMask *
      Assn.list rayPtr rayEdges * Assn.list delPtr delV * Assn.list xPtr X *
      Assn.block (xPtr + X.length) (vPrep - (xPtr + X.length)) *
      ((vPrep ↦ outPtr) * (vPrep + 1 ↦ resLen)) *
      Assn.block (vPrep + 2) (outPtr - (vPrep + 2)) ≤
      Assn.block gPtr (outPtr - gPtr) := by
    calc _ ≤ Assn.block gPtr S.graph.encode.length * Assn.block eMaskPtr eMask.length *
        Assn.block rayPtr rayEdges.length * Assn.block delPtr delV.length *
        Assn.block xPtr X.length * Assn.block (xPtr + X.length) (vPrep - (xPtr + X.length)) *
        Assn.block vPrep 2 * Assn.block (vPrep + 2) (outPtr - (vPrep + 2)) := by gcongr
      _ = Assn.block gPtr (outPtr - gPtr) := by
        rw [block_merge_two gPtr S.graph.encode.length eMask.length eMaskPtr rfl,
          block_merge_two gPtr _ rayEdges.length rayPtr (by wr_omega),
          block_merge_two gPtr _ delV.length delPtr (by wr_omega),
          block_merge_two gPtr _ X.length xPtr (by wr_omega),
          block_merge_two gPtr _ (vPrep - (xPtr + X.length)) (xPtr + X.length) (by wr_omega),
          block_merge_two gPtr _ 2 vPrep (by wr_omega),
          block_merge_two gPtr _ (outPtr - (vPrep + 2)) (vPrep + 2) (by wr_omega)]
        congr 1; wr_omega
  have hreassoc : (hpP + 4 ↦ rayPtr) * (hpP + 5 ↦ rayEdges.length) *
      (hpP + 6 ↦ delPtr) * (hpP + 7 ↦ xPtr) * (hpP + 8 ↦ S.graph.encode.length) *
      Assn.list gPtr S.graph.encode * Assn.list eMaskPtr eMask *
      Assn.list rayPtr rayEdges * Assn.list delPtr delV * Assn.list xPtr X *
      Assn.block (xPtr + X.length) (vPrep - (xPtr + X.length)) *
      (vPrep ↦ outPtr) * (vPrep + 1 ↦ resLen) *
      Assn.block (vPrep + 2) (outPtr - (vPrep + 2)) =
      ((hpP + 4 ↦ rayPtr) * (hpP + 5 ↦ rayEdges.length) *
        (hpP + 6 ↦ delPtr) * (hpP + 7 ↦ xPtr) * (hpP + 8 ↦ S.graph.encode.length)) *
      (Assn.list gPtr S.graph.encode * Assn.list eMaskPtr eMask *
        Assn.list rayPtr rayEdges * Assn.list delPtr delV * Assn.list xPtr X *
        Assn.block (xPtr + X.length) (vPrep - (xPtr + X.length)) *
        ((vPrep ↦ outPtr) * (vPrep + 1 ↦ resLen)) *
        Assn.block (vPrep + 2) (outPtr - (vPrep + 2))) := by
    simp only [mul_assoc]
  rw [hreassoc]
  exact mul_le_mul' hhdr5 htail

private lemma collapse_prepTest_block (hpP outPtr v104 : ℕ) (sEnc txEnc : List ℕ)
    (hs_le_out : hpP + 9 + sEnc.length ≤ outPtr)
    (hout_le_v104 : outPtr + txEnc.length ≤ v104) :
    (hpP ↦ hpP + 9) * (hpP + 1 ↦ sEnc.length) *
    (hpP + 2 ↦ outPtr) * (hpP + 3 ↦ txEnc.length) *
    Assn.block (hpP + 4) 5 *
    Assn.list (hpP + 9) sEnc *
    Assn.block (hpP + 9 + sEnc.length) (outPtr - (hpP + 9 + sEnc.length)) *
    Assn.list outPtr txEnc *
    Assn.block (outPtr + txEnc.length) (v104 - (outPtr + txEnc.length)) ≤
    Assn.block hpP (v104 - hpP) := by
  have hhdr4 : (hpP ↦ hpP + 9) * (hpP + 1 ↦ sEnc.length) *
      (hpP + 2 ↦ outPtr) * (hpP + 3 ↦ txEnc.length) ≤ Assn.block hpP 4 := by
    have hL : Assn.list hpP [hpP + 9, sEnc.length, outPtr, txEnc.length] ≤ Assn.block hpP 4 :=
      Assn.list_le_block rfl
    simpa only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc] using hL
  have h1 := Assn.list_le_block (a := hpP + 9) (l := sEnc) rfl
  have h2 := Assn.list_le_block (a := outPtr) (l := txEnc) rfl
  calc _ ≤ Assn.block hpP 4 * Assn.block (hpP + 4) 5 * Assn.block (hpP + 9) sEnc.length *
      Assn.block (hpP + 9 + sEnc.length) (outPtr - (hpP + 9 + sEnc.length)) *
      Assn.block outPtr txEnc.length *
      Assn.block (outPtr + txEnc.length) (v104 - (outPtr + txEnc.length)) := by gcongr
    _ = Assn.block hpP (v104 - hpP) := by
      rw [block_merge_two hpP 4 5 (hpP + 4) rfl,
        block_merge_two hpP _ sEnc.length (hpP + 9) (by wr_omega),
        block_merge_two hpP _ (outPtr - (hpP + 9 + sEnc.length)) (hpP + 9 + sEnc.length) (by wr_omega),
        block_merge_two hpP _ txEnc.length outPtr (by wr_omega),
        block_merge_two hpP _ (v104 - (outPtr + txEnc.length)) (outPtr + txEnc.length) (by wr_omega)]
      congr 1; wr_omega

private lemma collapse_hdr2_block (h outPtr v : ℕ) (l : List ℕ)
    (h1 : h + 2 ≤ outPtr) (h2 : outPtr + l.length ≤ v) :
    (h ↦ outPtr) * (h + 1 ↦ l.length) *
    Assn.block (h + 2) (outPtr - (h + 2)) *
    Assn.list outPtr l *
    Assn.block (outPtr + l.length) (v - (outPtr + l.length)) ≤
    Assn.block h (v - h) := by
  have hhdr : (h ↦ outPtr) * (h + 1 ↦ l.length) ≤ Assn.block h 2 := by
    have hL : Assn.list h [outPtr, l.length] ≤ Assn.block h 2 := Assn.list_le_block rfl
    simpa only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc] using hL
  have hl := Assn.list_le_block (a := outPtr) (l := l) rfl
  calc _ ≤ Assn.block h 2 * Assn.block (h + 2) (outPtr - (h + 2)) *
      Assn.block outPtr l.length * Assn.block (outPtr + l.length) (v - (outPtr + l.length)) := by
        gcongr
    _ = Assn.block h (v - h) := by
        rw [block_merge_two h 2 (outPtr - (h + 2)) (h + 2) rfl,
          block_merge_two h _ l.length outPtr (by wr_omega),
          block_merge_two h _ (v - (outPtr + l.length)) (outPtr + l.length) (by wr_omega)]
        congr 1; wr_omega

private lemma collapse_split_block (v104 vSp : ℕ) (st1 st2 gl : List ℕ)
    (hv : v104 + 6 + st1.length + st2.length + gl.length ≤ vSp) :
    let st1Ptr := v104 + 6
    let st2Ptr := st1Ptr + st1.length
    let gluePtr := st2Ptr + st2.length
    (v104 ↦ st1Ptr) * (v104 + 1 ↦ st1.length) *
    (v104 + 2 ↦ st2Ptr) * (v104 + 3 ↦ st2.length) *
    (v104 + 4 ↦ gluePtr) * (v104 + 5 ↦ gl.length) *
    Assn.list st1Ptr st1 * Assn.list st2Ptr st2 * Assn.list gluePtr gl *
    Assn.block (gluePtr + gl.length) (vSp - (gluePtr + gl.length)) ≤
    Assn.block v104 (vSp - v104) := by
  dsimp only
  wr_set st1Ptr := v104 + 6
  wr_set st2Ptr := st1Ptr + st1.length
  wr_set gluePtr := st2Ptr + st2.length
  have hhdr : (v104 ↦ st1Ptr) * (v104 + 1 ↦ st1.length) *
      (v104 + 2 ↦ st2Ptr) * (v104 + 3 ↦ st2.length) *
      (v104 + 4 ↦ gluePtr) * (v104 + 5 ↦ gl.length) ≤ Assn.block v104 6 := by
    have hL : Assn.list v104 [st1Ptr, st1.length, st2Ptr, st2.length, gluePtr, gl.length] ≤
        Assn.block v104 6 := Assn.list_le_block rfl
    simpa only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc] using hL
  have h1 := Assn.list_le_block (a := st1Ptr) (l := st1) rfl
  have h2 := Assn.list_le_block (a := st2Ptr) (l := st2) rfl
  have h3 := Assn.list_le_block (a := gluePtr) (l := gl) rfl
  calc _ ≤ Assn.block v104 6 * Assn.block st1Ptr st1.length *
      Assn.block st2Ptr st2.length * Assn.block gluePtr gl.length *
      Assn.block (gluePtr + gl.length) (vSp - (gluePtr + gl.length)) := by gcongr
    _ = Assn.block v104 (vSp - v104) := by
        rw [block_merge_two v104 6 st1.length st1Ptr rfl,
          block_merge_two v104 _ st2.length st2Ptr (by wr_omega),
          block_merge_two v104 _ gl.length gluePtr (by wr_omega),
          block_merge_two v104 _ (vSp - (gluePtr + gl.length)) (gluePtr + gl.length) (by wr_omega)]
        congr 1; wr_omega

private lemma miss_prepend_prep (h outPtr l : ℕ) (hge : h + 2 ≤ outPtr) :
    (h ↦ outPtr) * (h + 1 ↦ l) * Assn.block (h + 2) (outPtr - (h + 2)) ≤
    Assn.block h (outPtr - 1 - h) * (⨆ y : ℕ, (outPtr - 1 ↦ y)) := by
  have hhdr : (h ↦ outPtr) * (h + 1 ↦ l) ≤ Assn.block h 2 := by
    have hL : Assn.list h [outPtr, l] ≤ Assn.block h 2 := Assn.list_le_block rfl
    simpa only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc] using hL
  have h1 : Assn.block (outPtr - 1) 1 = ⨆ y : ℕ, (outPtr - 1 ↦ y) := by
    rw [Assn.block_succ]; simp
  calc _ ≤ Assn.block h 2 * Assn.block (h + 2) (outPtr - (h + 2)) := by gcongr
    _ = Assn.block h (outPtr - h) := by rw [← Assn.block_add]; congr 1; wr_omega
    _ = Assn.block h ((outPtr - 1 - h) + 1) := by congr 1; wr_omega
    _ = Assn.block h (outPtr - 1 - h) * Assn.block (outPtr - 1) 1 := by
        rw [Assn.block_add, show h + (outPtr - 1 - h) = outPtr - 1 by wr_omega]
    _ = Assn.block h (outPtr - 1 - h) * (⨆ y : ℕ, (outPtr - 1 ↦ y)) := by rw [h1]

/-! ## 4. Separation-logic verification of helper procedures -/

private theorem powNat_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some (powNat f)) :
    Meets w p f (powNatSpec w) := by
  refine meets_of_below (fun x _ => x.2) hproc fun N ih => ?_
  sep_enter ⟨base, exp⟩ with hlt hbase hpow hw
  sep_step -- if exp == 0
  · subst hcond
    sep_step -- return 1
  · have hexp_pos : 1 ≤ exp := by wr_omega
    have hsub_pow : base ^ (exp - 1) ≤ base ^ exp :=
      Nat.pow_le_pow_right hbase (by wr_omega)
    have hsub_fit : base ^ (exp - 1) < 2 ^ w := by wr_omega
    sep_step -- e1 := exp - 1
    sep_step from (base, exp - 1) -- sub := self(base, e1)
    subst hsub
    have hmul_eq : base ^ (exp - 1) * base = base ^ exp := by
      have heq : exp = (exp - 1) + 1 := by wr_omega
      conv_rhs => rw [heq, pow_succ]
    have hmul_fit : base ^ (exp - 1) * base < 2 ^ w := by rw [hmul_eq]; exact hpow
    sep_step -- res := sub * base
    sep_step -- return res

private structure RunL104Idx where
  u : ℕ
  G : Graph
  eMask : List ℕ
  rayEdges : List ℕ
  delV : List ℕ
  X : List ℕ
  gPtr : ℕ
  eMaskPtr : ℕ
  rayPtr : ℕ
  delPtr : ℕ
  xPtr : ℕ
  remFree : ℕ

private def runL104Spec (w : ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ) : Spec RunL104Idx where
  pre := fun idx args =>
    ⨆ (hpP : ℕ) (vPrep : ℕ),
      let bud := lemma104Budget T_RM idx.u (idx.G.size + idx.rayEdges.length)
      ⌜args = [idx.u, hpP, vPrep] ∧
        4 ≤ idx.u ∧ idx.X.length = 2 * idx.u ∧
        idx.G.IsValid ∧ idx.eMask.length = idx.G.m ∧ idx.delV.length = idx.G.n ∧
        idx.X.Nodup ∧ (∀ v ∈ idx.X, v < idx.G.n) ∧
        6 * (idx.G.n + idx.G.m) + 3 < 2 ^ w ∧
        idx.gPtr + idx.G.encode.length < 2 ^ w ∧
        idx.xPtr + idx.X.length < 2 ^ w ∧
        vPrep + bud + idx.remFree < 2 ^ w⌝ *
      (hpP + 2 ↦ idx.gPtr) * (hpP + 3 ↦ idx.eMaskPtr) *
      (hpP + 4 ↦ idx.rayPtr) * (hpP + 5 ↦ idx.rayEdges.length) *
      (hpP + 6 ↦ idx.delPtr) * (hpP + 7 ↦ idx.xPtr) *
      Assn.list idx.gPtr idx.G.encode * Assn.list idx.eMaskPtr idx.eMask *
      Assn.list idx.rayPtr idx.rayEdges * Assn.list idx.delPtr idx.delV *
      Assn.list idx.xPtr idx.X *
      Assn.free vPrep (bud + idx.remFree) * $ ((bud + 80 : ℕ) : ℤ)
  post := fun idx args v =>
    ⨆ (hpP : ℕ) (vPrep : ℕ) (outPtr : ℕ) (res : Option Transaction),
      let bud := lemma104Budget T_RM idx.u (idx.G.size + idx.rayEdges.length)
      ⌜args = [idx.u, hpP, vPrep] ∧
        vPrep + 2 ≤ outPtr ∧ outPtr + (allowedPairsWords res).length ≤ v ∧
        v ≤ vPrep + bud ∧
        CropTestResult idx.G idx.eMask idx.rayEdges idx.delV idx.X (crookedBankMatchings idx.u) res⌝ *
      (hpP + 2 ↦ idx.gPtr) * (hpP + 3 ↦ idx.eMaskPtr) *
      (hpP + 4 ↦ idx.rayPtr) * (hpP + 5 ↦ idx.rayEdges.length) *
      (hpP + 6 ↦ idx.delPtr) * (hpP + 7 ↦ idx.xPtr) *
      Assn.list idx.gPtr idx.G.encode * Assn.list idx.eMaskPtr idx.eMask *
      Assn.list idx.rayPtr idx.rayEdges * Assn.list idx.delPtr idx.delV *
      Assn.list idx.xPtr idx.X *
      (vPrep ↦ outPtr) * (vPrep + 1 ↦ (allowedPairsWords res).length) *
      Assn.block (vPrep + 2) (outPtr - (vPrep + 2)) *
      Assn.list outPtr (allowedPairsWords res) *
      Assn.block (outPtr + (allowedPairsWords res).length)
        (v - (outPtr + (allowedPairsWords res).length)) *
      Assn.free v idx.remFree

private theorem runL104_meets {w : ℕ} {p_prog : Program} {f l104P : ℕ}
    {T_RM : ℕ × ℕ → ℕ → ℕ}
    (hproc : p_prog.procs[f]? = some (runL104 l104P))
    (h104 : Meets w p_prog l104P (lemma104Spec w T_RM)) :
    Meets w p_prog f (runL104Spec w T_RM) := by
  sep_enter ⟨u, G, eMask, rayEdges, delV, X, gPtr, eMaskPtr, rayPtr, delPtr, xPtr, remFree⟩ with
    hu4 hXlen hG heMask hdelV hXnd hXlt hGfit hgfit hxfit hvfit
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (u, G, eMask, rayEdges, delV, X, remFree)
  sep_step

private structure PrepTestIdx where
  p : ℕ
  B : ℕ
  t : ℕ
  x : ℕ
  S : Society
  cyl : BankedCylinder S t
  stEnc : List ℕ
  budPT : ℕ
  remFree : ℕ

private def fillPrepTestSpec (w : ℕ) (m : ℕ → ℕ → ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ)
    (T_prep : ℕ × ℕ → ℕ → ℕ)
    (StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop) :
    Spec PrepTestIdx where
  pre := fun idx args => ⨆ (stPtr : ℕ) (hpP : ℕ),
    let u := idx.t / 32
    ⌜args = [idx.p, idx.B, idx.t, idx.x, u, stPtr, idx.stEnc.length, hpP] ∧
      5 ≤ idx.p ∧ 2 ≤ idx.B ∧ idx.S.IsValid ∧
      4 ≤ u ∧ idx.x + 2 * u ≤ idx.t / 2 ∧ 6 * u + 13 ≤ idx.t ∧
      u ≤ maxCylOrder m (idx.p, idx.B) ∧
      StateRep idx.p idx.B idx.t idx.S idx.cyl idx.stEnc ∧
      monoSize2 T_prep (idx.p, idx.B) (idx.S.size + idx.stEnc.length) +
        supParamMono (maxCylOrder m) (lemma104Budget T_RM) (idx.p, idx.B)
          (2 * (idx.S.size + idx.stEnc.length)) +
        160 ≤ idx.budPT ∧
      6 * (idx.S.graph.n + idx.S.graph.m) + 3 < 2 ^ w ∧
      stPtr + idx.stEnc.length < 2 ^ w ∧
      hpP + idx.budPT + idx.remFree < 2 ^ w⌝ *
    Assn.list stPtr idx.stEnc *
    Assn.free hpP (idx.budPT + idx.remFree) * $ (idx.budPT : ℤ)
  post := fun idx args v => ⨆ (stPtr : ℕ) (hpP : ℕ) (outPtr : ℕ) (res : Option Transaction),
    let u := idx.t / 32
    let sPtr := hpP + 9
    ⌜args = [idx.p, idx.B, idx.t, idx.x, u, stPtr, idx.stEnc.length, hpP] ∧
      sPtr + idx.S.encode.length ≤ outPtr ∧
      outPtr + (allowedPairsWords res).length ≤ v ∧
      v ≤ hpP + idx.budPT ∧
      (match res with
        | some Q => IsCrookedHitWitness idx.cyl idx.x Q
        | none => ¬ ∃ Q_imp : Transaction,
            Q_imp.IsImproperTransaction idx.S ∧ Q_imp.IsCrooked idx.S.sites ∧
            Q_imp.paths.length = 2 * u - 2)⌝ *
    Assn.list stPtr idx.stEnc *
    (hpP ↦ sPtr) * (hpP + 1 ↦ idx.S.encode.length) *
    (hpP + 2 ↦ outPtr) * (hpP + 3 ↦ (allowedPairsWords res).length) *
    Assn.block (hpP + 4) 5 *
    Assn.list sPtr idx.S.encode *
    Assn.block (sPtr + idx.S.encode.length) (outPtr - (sPtr + idx.S.encode.length)) *
    Assn.list outPtr (allowedPairsWords res) *
    Assn.block (outPtr + (allowedPairsWords res).length)
      (v - (outPtr + (allowedPairsWords res).length)) *
    Assn.free v idx.remFree

private theorem fillPrepTest_meets {w : ℕ} {p_prog : Program} {f prepP run104P : ℕ}
    {m : ℕ → ℕ → ℕ} {T_RM : ℕ × ℕ → ℕ → ℕ} {T_prep : ℕ × ℕ → ℕ → ℕ}
    {StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop}
    (hproc : p_prog.procs[f]? = some (fillPrepTest prepP run104P))
    (hprep : Meets w p_prog prepP (prepEntrySpec w T_prep StateRep))
    (hrun104 : Meets w p_prog run104P (runL104Spec w T_RM)) :
    Meets w p_prog f (fillPrepTestSpec w m T_RM T_prep StateRep) := by
  sep_enter ⟨p, B, t, x, S, cyl, stEnc, budPT, remFree⟩ with
    hp5 hB hS hu4 h4u h6u hu_max hStRep hbud_ge hGfit hstfit hhpfit
  obtain ⟨Mprep, hMprep⟩ : ∃ n, n = monoSize2 T_prep (p, B) (S.size + stEnc.length) := ⟨_, rfl⟩
  obtain ⟨M104, hM104⟩ : ∃ n, n = supParamMono (maxCylOrder m) (lemma104Budget T_RM) (p, B)
    (2 * (S.size + stEnc.length)) := ⟨_, rfl⟩
  rw [← hMprep, ← hM104] at hbud_ge
  obtain ⟨bPrep, hbPrep_eq⟩ : ∃ n, n = T_prep (p, B) (S.size + stEnc.length) := ⟨_, rfl⟩
  have hbPrep_le : bPrep ≤ Mprep := by rw [hbPrep_eq, hMprep]; exact le_monoSize2 le_rfl
  clear hMprep
  obtain ⟨remAfterPrep, hremPrep_def⟩ : ∃ r, r = budPT - bPrep := ⟨_, rfl⟩
  have hsp1 : budPT + remFree = bPrep + (remAfterPrep + remFree) := by wr_omega
  sep_apply (congrArg (Assn.free hpP) hsp1)
  have hprep_fit : hpP + bPrep + (remAfterPrep + remFree) < 2 ^ w := by wr_omega
  rw [hbPrep_eq] at hprep_fit ⊢
  sep_step from ⟨p, B, t, x, S, cyl, stEnc, remAfterPrep + remFree⟩
  have hvPrep_le : vPrep ≤ hpP + bPrep := by rwa [hbPrep_eq]
  have hxPtr_le_vPrep : hpP + 9 + S.encode.length + S.graph.encode.length + eMask.length +
      rayEdges.length + delV.length + X.length ≤ vPrep := by assumption
  have hCropEx : ∃ (hxu : x + t / 32 ≤ t / 2) (h6u : 6 * (t / 32) + 13 ≤ t),
      IsNodeCropInput cyl x (t / 32) hxu h6u eMask rayEdges delV X := by assumption
  obtain ⟨hxu_p, h6u_p, hCropIn⟩ := hCropEx
  obtain ⟨hX_len, hX_nd, hX_lt⟩ := nodeCropInput_X_props hS hxu_p h6u_p cyl hCropIn
  have hray_le_m : rayEdges.length ≤ S.graph.m := hCropIn.2.2.1
  have heMask_len : eMask.length = S.graph.m := hCropIn.1
  have hdelV_len : delV.length = S.graph.n := hCropIn.2.1
  have hray_sz : S.graph.size + rayEdges.length ≤ 2 * (S.size + stEnc.length) := by
    simp only [Society.size, Graph.size] at *; wr_omega
  obtain ⟨b104, hb104_eq⟩ : ∃ n, n = lemma104Budget T_RM (t / 32) (S.graph.size + rayEdges.length) := ⟨_, rfl⟩
  have hb104_le : b104 ≤ M104 := by
    rw [hb104_eq, hM104]; exact le_supParamMono (T := lemma104Budget T_RM) hu_max hray_sz
  clear hM104
  obtain ⟨remAfter104, hrem104_def⟩ : ∃ r, r = remAfterPrep - b104 := ⟨_, rfl⟩
  have hsp2 : remAfterPrep + remFree = b104 + (remAfter104 + remFree) := by wr_omega
  sep_apply (congrArg (Assn.free vPrep) hsp2)
  have hgPtr_fit : hpP + 9 + S.encode.length + S.graph.encode.length < 2 ^ w := by wr_omega
  have hxPtr_fit : hpP + 9 + S.encode.length + S.graph.encode.length + eMask.length +
      rayEdges.length + delV.length + X.length < 2 ^ w := by wr_omega
  have hG_valid : S.graph.IsValid := hS.1
  have hv104_fit : vPrep + b104 + (remAfter104 + remFree) < 2 ^ w := by wr_omega
  rw [hb104_eq] at hv104_fit ⊢
  sep_step from ⟨t / 32, S.graph, eMask, rayEdges, delV, X,
    hpP + 9 + S.encode.length,
    hpP + 9 + S.encode.length + S.graph.encode.length,
    hpP + 9 + S.encode.length + S.graph.encode.length + eMask.length,
    hpP + 9 + S.encode.length + S.graph.encode.length + eMask.length + rayEdges.length,
    hpP + 9 + S.encode.length + S.graph.encode.length + eMask.length + rayEdges.length + delV.length,
    remAfter104 + remFree⟩
  have hv104_le : v104 ≤ vPrep + b104 := by rwa [hb104_eq]
  have hout_ge : vPrep + 2 ≤ outPtr := by assumption
  have hout_le : outPtr + (allowedPairsWords res).length ≤ v104 := by assumption
  have hCropRes : CropTestResult S.graph eMask rayEdges delV X (crookedBankMatchings (t / 32)) res := by
    assumption
  have hInterp := nodeCropInput_interp hS hu4 h4u h6u cyl hCropIn hCropRes
  clear hCropIn hX_len hX_nd hX_lt heMask_len hdelV_len hray_le_m hray_sz
  sep_step; sep_step -- txPtr, txLen
  sep_step; sep_step -- mem[hpP + 2] := txPtr, mem[hpP + 3] := txLen
  sep_apply (collapse_prep_tail hpP vPrep outPtr S eMask rayEdges delV X
    (allowedPairsWords res).length hxPtr_le_vPrep hout_ge)
  have hfree_end : Assn.free v104 (remAfter104 + remFree) =
      Assn.free v104 remFree * Assn.free (v104 + remFree) remAfter104 := by
    rw [Nat.add_comm remAfter104 remFree, free_split]
  sep_apply hfree_end
  sep_step -- return v104
  cases res <;> exact hInterp

private structure FillMissIdx where
  u : ℕ
  S : Society
  remFree : ℕ

private def fillMissSpec (w : ℕ) (T_cyl : ℕ → ℕ → ℕ) : Spec FillMissIdx where
  pre := fun idx args => ⨆ (sPtr : ℕ) (v104 : ℕ) (hp : ℕ),
    let bCyl := T_cyl (2 * idx.u - 2) idx.S.size
    ⌜args = [idx.u, sPtr, idx.S.encode.length, v104, hp] ∧
      4 ≤ idx.u ∧ idx.S.IsValid ∧
      (¬ ∃ Q_imp : Transaction, Q_imp.IsImproperTransaction idx.S ∧
        Q_imp.IsCrooked idx.S.sites ∧ Q_imp.paths.length = 2 * idx.u - 2) ∧
      idx.u + idx.u < 2 ^ w ∧
      sPtr + idx.S.encode.length < 2 ^ w ∧
      v104 + bCyl + idx.remFree < 2 ^ w⌝ *
    (hp ↦ 0) * (hp + 1 ↦ 0) *
    Assn.list sPtr idx.S.encode *
    Assn.free v104 (bCyl + idx.remFree) * $ ((bCyl + 80 : ℕ) : ℤ)
  post := fun idx args v => ⨆ (sPtr : ℕ) (v104 : ℕ) (hp : ℕ) (outPtr : ℕ) (R : Rendition),
    let bCyl := T_cyl (2 * idx.u - 2) idx.S.size
    let outEnc := encodeDeletedRendition [] R
    ⌜args = [idx.u, sPtr, idx.S.encode.length, v104, hp] ∧
      v104 + 1 ≤ outPtr ∧ outPtr + outEnc.length ≤ v ∧ v ≤ v104 + bCyl ∧
      R.IsRendition idx.S ∧ R.IsCylindrical ∧ R.DepthAtMost idx.S (18 * (2 * idx.u - 2) + 4)⌝ *
    (hp ↦ outPtr) * (hp + 1 ↦ outEnc.length) *
    Assn.list sPtr idx.S.encode *
    Assn.block v104 (outPtr - v104) *
    Assn.list outPtr outEnc *
    Assn.block (outPtr + outEnc.length) (v - (outPtr + outEnc.length)) *
    Assn.free v idx.remFree

private theorem fillMiss_meets {w : ℕ} {p_prog : Program} {f cylP : ℕ}
    {T_cyl : ℕ → ℕ → ℕ}
    (hproc : p_prog.procs[f]? = some (fillMiss cylP))
    (hcyl : Meets w p_prog cylP (cylinderSpec w T_cyl)) :
    Meets w p_prog f (fillMissSpec w T_cyl) := by
  sep_enter ⟨u, S, remFree⟩ with hu4 hS hno_imp hu2_fit hsPtr_fit hv104_fit
  sep_step -- u2 := u + u
  sep_step -- uCyl := u2 - 2
  have huCyl_eq : uCyl = 2 * u - 2 := by wr_omega
  subst huCyl_eq
  sep_step from (2 * u - 2, S, remFree) -- vC := cylP(...)
  have hvC_le : vC ≤ v104 + T_cyl (2 * u - 2) S.size := by assumption
  have hrPtr_ge : v104 + 2 ≤ outPtr := by assumption
  have hrPtr_le : outPtr + R.encode.length ≤ vC := by assumption
  sep_step; sep_step; sep_step -- rPtr, rLen, outPtr
  have houtLen_fit : R.encode.length + 1 < 2 ^ w := by wr_omega
  sep_step -- outLen := rLen + 1
  sep_apply (miss_prepend_prep v104 outPtr R.encode.length hrPtr_ge)
  sep_step -- mem[outPtr] := 0
  have hlist_out : (outPtr - 1 ↦ 0) * Assn.list outPtr R.encode =
      Assn.list (outPtr - 1) (encodeDeletedRendition [] R) := by
    unfold encodeDeletedRendition encList
    simp only [List.length_nil, List.cons_append, List.nil_append, Assn.list_cons]
    rw [show outPtr - 1 + 1 = outPtr by wr_omega]
  sep_apply hlist_out
  have hlen_enc : (encodeDeletedRendition [] R).length = R.encode.length + 1 := by
    simp [encodeDeletedRendition, encList]
  have hblk_tail : Assn.block (outPtr + R.encode.length) (vC - (outPtr + R.encode.length)) =
      Assn.block ((outPtr - 1) + (encodeDeletedRendition [] R).length)
        (vC - ((outPtr - 1) + (encodeDeletedRendition [] R).length)) := by
    congr 1 <;> wr_omega
  sep_apply hblk_tail
  sep_step -- mem[hp] := outPtr
  sep_step -- mem[hp + 1] := outLen
  sep_step -- return vC

private structure FillPasteIdx where
  inner : PasteEntryIdx
  gluePtr : ℕ
  out1Ptr : ℕ
  out2Ptr : ℕ

private def fillPasteSpec (w : ℕ) (T_paste : ℕ × ℕ → ℕ → ℕ)
    (GlueRep : ∀ (S S₁ S₂ : Society) (Z_del : Finset ℕ)
      {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ},
      SocietyEmbed S₁ S.graph V₁ E₁ Ω₁ → SocietyEmbed S₂ S.graph V₂ E₂ Ω₂ →
      TwoHoleDisk S.graph
        {v | v < S.graph.n ∧ v ∉ Z_del}
        {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
        S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂ → List ℕ → Prop) :
    Spec FillPasteIdx where
  pre := fun fi args =>
    let idx := fi.inner
    let sz := idx.S.size + idx.glueEnc.length + idx.out1Enc.length + idx.out2Enc.length
    ⨆ (v104 : ℕ) (vSp : ℕ) (v1 : ℕ) (v2 : ℕ) (hp : ℕ),
      ⌜args = [idx.p, idx.B, v104, vSp, v1, v2, hp] ∧
        idx.S₁.IsValid ∧ idx.S₂.IsValid ∧
        (∀ z ∈ idx.Z_del, z < idx.S.graph.n ∧ z ∉ idx.S.sites) ∧
        GlueRep idx.S idx.S₁ idx.S₂ idx.Z_del idx.emb₁ idx.emb₂ idx.D idx.glueEnc ∧
        IsNodeAnswer idx.S₁ idx.del1 idx.br1 idx.dep idx.out1Enc ∧
        IsNodeAnswer idx.S₂ idx.del2 idx.br2 idx.dep idx.out2Enc ∧
        fi.gluePtr + idx.glueEnc.length < 2 ^ w ∧
        fi.out1Ptr + idx.out1Enc.length < 2 ^ w ∧
        fi.out2Ptr + idx.out2Enc.length < 2 ^ w ∧
        v2 + T_paste (idx.p, idx.B) sz + idx.rem < 2 ^ w⌝ *
      (hp ↦ 0) * (hp + 1 ↦ 0) *
      (v104 + 4 ↦ fi.gluePtr) * (v104 + 5 ↦ idx.glueEnc.length) *
      (vSp ↦ fi.out1Ptr) * (vSp + 1 ↦ idx.out1Enc.length) *
      (v1 ↦ fi.out2Ptr) * (v1 + 1 ↦ idx.out2Enc.length) *
      Assn.list fi.gluePtr idx.glueEnc * Assn.list fi.out1Ptr idx.out1Enc *
      Assn.list fi.out2Ptr idx.out2Enc *
      Assn.free v2 (T_paste (idx.p, idx.B) sz + idx.rem) *
      $ ((T_paste (idx.p, idx.B) sz + 100 : ℕ) : ℤ)
  post := fun fi args v =>
    let idx := fi.inner
    let sz := idx.S.size + idx.glueEnc.length + idx.out1Enc.length + idx.out2Enc.length
    ⨆ (v104 : ℕ) (vSp : ℕ) (v1 : ℕ) (v2 : ℕ) (hp : ℕ) (outPtr : ℕ) (outEnc : List ℕ),
      ⌜args = [idx.p, idx.B, v104, vSp, v1, v2, hp] ∧
        v2 + 2 ≤ outPtr ∧ outPtr + outEnc.length ≤ v ∧
        v ≤ v2 + T_paste (idx.p, idx.B) sz ∧
        IsNodeAnswer idx.S (idx.Z_del.card + idx.del1 + idx.del2) (idx.br1 + idx.br2) idx.dep outEnc⌝ *
      (hp ↦ outPtr) * (hp + 1 ↦ outEnc.length) *
      (v104 + 4 ↦ fi.gluePtr) * (v104 + 5 ↦ idx.glueEnc.length) *
      (vSp ↦ fi.out1Ptr) * (vSp + 1 ↦ idx.out1Enc.length) *
      (v1 ↦ fi.out2Ptr) * (v1 + 1 ↦ idx.out2Enc.length) *
      Assn.list fi.gluePtr idx.glueEnc * Assn.list fi.out1Ptr idx.out1Enc *
      Assn.list fi.out2Ptr idx.out2Enc *
      Assn.block v2 (outPtr - v2) *
      Assn.list outPtr outEnc *
      Assn.block (outPtr + outEnc.length) (v - (outPtr + outEnc.length)) *
      Assn.free v idx.rem

private theorem fillPaste_meets {w : ℕ} {p_prog : Program} {f pasteP : ℕ}
    {T_paste : ℕ × ℕ → ℕ → ℕ}
    {GlueRep : ∀ (S S₁ S₂ : Society) (Z_del : Finset ℕ)
      {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ},
      SocietyEmbed S₁ S.graph V₁ E₁ Ω₁ → SocietyEmbed S₂ S.graph V₂ E₂ Ω₂ →
      TwoHoleDisk S.graph
        {v | v < S.graph.n ∧ v ∉ Z_del}
        {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
        S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂ → List ℕ → Prop}
    (hproc : p_prog.procs[f]? = some (fillPaste pasteP))
    (hpaste : Meets w p_prog pasteP (pasteEntrySpec w T_paste GlueRep)) :
    Meets w p_prog f (fillPasteSpec w T_paste GlueRep) := by
  sep_enter ⟨⟨p, B, del1, del2, br1, br2, dep, S, S₁, S₂, Z_del, V₁, E₁, V₂, E₂, Ω₁, Ω₂,
    emb₁, emb₂, D, glueEnc, out1Enc, out2Enc, rem⟩, gluePtr, out1Ptr, out2Ptr⟩ with
    hS₁ hS₂ hZdel hGlue hA1 hA2 hgl_fit ho1_fit ho2_fit hv2_fit
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from ⟨p, B, del1, del2, br1, br2, dep, S, S₁, S₂, Z_del, V₁, E₁, V₂, E₂, Ω₁, Ω₂,
    emb₁, emb₂, D, glueEnc, out1Enc, out2Enc, rem⟩
  have houtP_ge : v2 + 2 ≤ outPtr := by assumption
  sep_step; sep_step -- outPtr, outLen
  have hpa_hdr : (v2 ↦ outPtr) * (v2 + 1 ↦ outEnc.length) *
      Assn.block (v2 + 2) (outPtr - (v2 + 2)) ≤ Assn.block v2 (outPtr - v2) := by
    have hL : Assn.list v2 [outPtr, outEnc.length] ≤ Assn.block v2 2 := Assn.list_le_block rfl
    have hhdr : (v2 ↦ outPtr) * (v2 + 1 ↦ outEnc.length) ≤ Assn.block v2 2 := by
      simpa only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc] using hL
    calc _ ≤ Assn.block v2 2 * Assn.block (v2 + 2) (outPtr - (v2 + 2)) := by gcongr
      _ = Assn.block v2 (outPtr - v2) := by rw [← Assn.block_add]; congr 1; wr_omega
  sep_apply hpa_hdr
  sep_step -- mem[hp] := outPtr
  sep_step -- mem[hp + 1] := outLen
  sep_step -- return vPa

private structure FillC2PIdx (m : ℕ → ℕ → ℕ) where
  p : ℕ
  B : ℕ
  rem1 : ℕ
  tParent : ℕ
  S_root : Society
  S : Society
  cyl_root : BankedCylinder S_root ((m p B) ^ (3 * B - 2))
  cyl : BankedCylinder S tParent
  ht2 : 2 ≤ tParent
  hx1 : 1 ≤ (m p B) ^ rem1
  out : SplitOutput p B ((m p B) ^ rem1) (m p B) cyl ht2 hx1
  st₂ : RootBranchState S_root cyl_root B (m p B) out.S₂ out.cyl₂
  st2Ptr : ℕ
  st2Enc : List ℕ
  gluePtr : ℕ
  glueEnc : List ℕ
  out1Ptr : ℕ
  out1Enc : List ℕ
  remFree : ℕ

private def fillChild2PasteSpec (w N : ℕ) (m : ℕ → ℕ → ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ)
    (T_cyl : ℕ → ℕ → ℕ) (T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ)
    (StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop)
    (GlueRep : ∀ (S S₁ S₂ : Society) (Z_del : Finset ℕ)
      {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ},
      SocietyEmbed S₁ S.graph V₁ E₁ Ω₁ → SocietyEmbed S₂ S.graph V₂ E₂ Ω₂ →
      TwoHoleDisk S.graph
        {v | v < S.graph.n ∧ v ∉ Z_del}
        {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
        S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂ → List ℕ → Prop) :
    Spec (FillC2PIdx m) where
  pre := fun idx args =>
    let x := (m idx.p idx.B) ^ idx.rem1
    let bRec2 := fillRecBud m T_RM T_cyl T_prep T_split T_paste (idx.p, idx.B) idx.rem1
      (idx.out.S₂.size + idx.st2Enc.length)
    let bPa := monoSize2 T_paste (idx.p, idx.B)
      (idx.S.size + idx.glueEnc.length + idx.out1Enc.length + bRec2)
    ⨆ (v104 : ℕ) (vSp : ℕ) (v1 : ℕ) (hp : ℕ),
      ⌜args = [idx.p, idx.B, m idx.p idx.B, idx.rem1, x, v104, vSp, v1, hp] ∧
        idx.rem1 < N ∧ 5 ≤ idx.p ∧ 2 ≤ idx.B ∧ 1 ≤ idx.rem1 ∧ idx.rem1 ≤ 3 * idx.B - 2 ∧
        idx.S_root.IsValid ∧ ¬ (completeGraph idx.p).HasMinor idx.out.S₂.graph ∧
        (∃ ht01 : 1 ≤ (m idx.p idx.B) ^ (3 * idx.B - 2),
          ¬ HasDisjointCrossingPairs idx.S_root idx.cyl_root.allRadials
            (idx.cyl_root.outerAt ⟨(m idx.p idx.B) ^ (3 * idx.B - 2) - 1, by wr_omega⟩) idx.B) ∧
        idx.st₂.crossCount + idx.st₂.fanCount + idx.rem1 = 3 * idx.B - 2 ∧
        StateRep idx.p idx.B x idx.out.S₂ idx.out.cyl₂ idx.st2Enc ∧
        GlueRep idx.S idx.out.S₁ idx.out.S₂ idx.out.Z_del idx.out.emb₁ idx.out.emb₂ idx.out.D idx.glueEnc ∧
        IsNodeAnswer idx.out.S₁ x (2 ^ idx.rem1) (36 * (x / 32) - 32) idx.out1Enc ∧
        6 < 2 ^ w ∧
        fillOrderBound m idx.p idx.B < 2 ^ w ∧
        6 * (idx.out.S₂.graph.n + idx.out.S₂.graph.m) + 3 < 2 ^ w ∧
        idx.st2Ptr + idx.st2Enc.length < 2 ^ w ∧
        idx.gluePtr + idx.glueEnc.length < 2 ^ w ∧
        idx.out1Ptr + idx.out1Enc.length < 2 ^ w ∧
        v1 + (bRec2 + bPa) + idx.remFree < 2 ^ w⌝ *
      (hp ↦ 0) * (hp + 1 ↦ 0) *
      (v104 + 2 ↦ idx.st2Ptr) * (v104 + 3 ↦ idx.st2Enc.length) *
      (v104 + 4 ↦ idx.gluePtr) * (v104 + 5 ↦ idx.glueEnc.length) *
      (vSp ↦ idx.out1Ptr) * (vSp + 1 ↦ idx.out1Enc.length) *
      Assn.list idx.st2Ptr idx.st2Enc * Assn.list idx.gluePtr idx.glueEnc *
      Assn.list idx.out1Ptr idx.out1Enc *
      Assn.free v1 (bRec2 + bPa + idx.remFree) * $ ((bRec2 + bPa + 160 : ℕ) : ℤ)
  post := fun idx args v =>
    let x := (m idx.p idx.B) ^ idx.rem1
    let bRec2 := fillRecBud m T_RM T_cyl T_prep T_split T_paste (idx.p, idx.B) idx.rem1
      (idx.out.S₂.size + idx.st2Enc.length)
    let bPa := monoSize2 T_paste (idx.p, idx.B)
      (idx.S.size + idx.glueEnc.length + idx.out1Enc.length + bRec2)
    ⨆ (v104 : ℕ) (vSp : ℕ) (v1 : ℕ) (hp : ℕ) (outPtr : ℕ) (outEnc : List ℕ),
      ⌜args = [idx.p, idx.B, m idx.p idx.B, idx.rem1, x, v104, vSp, v1, hp] ∧
        v1 + 2 ≤ outPtr ∧ outPtr + outEnc.length ≤ v ∧ v ≤ v1 + bRec2 + bPa ∧
        IsNodeAnswer idx.S (idx.out.Z_del.card + x + x) (2 ^ idx.rem1 + 2 ^ idx.rem1)
          (36 * (x / 32) - 32) outEnc⌝ *
      (hp ↦ outPtr) * (hp + 1 ↦ outEnc.length) *
      (v104 + 2 ↦ idx.st2Ptr) * (v104 + 3 ↦ idx.st2Enc.length) *
      (v104 + 4 ↦ idx.gluePtr) * (v104 + 5 ↦ idx.glueEnc.length) *
      (vSp ↦ idx.out1Ptr) * (vSp + 1 ↦ idx.out1Enc.length) *
      Assn.list idx.st2Ptr idx.st2Enc * Assn.list idx.gluePtr idx.glueEnc *
      Assn.list idx.out1Ptr idx.out1Enc *
      Assn.block v1 (outPtr - v1) *
      Assn.list outPtr outEnc *
      Assn.block (outPtr + outEnc.length) (v - (outPtr + outEnc.length)) *
      Assn.free v idx.remFree

private theorem fillChild2Paste_meets {w N : ℕ} {p_prog : Program} {f recP pasteWrapP : ℕ}
    {m : ℕ → ℕ → ℕ} {T_RM : ℕ × ℕ → ℕ → ℕ} {T_cyl : ℕ → ℕ → ℕ}
    {T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ}
    {StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop}
    {GlueRep : ∀ (S S₁ S₂ : Society) (Z_del : Finset ℕ)
      {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ},
      SocietyEmbed S₁ S.graph V₁ E₁ Ω₁ → SocietyEmbed S₂ S.graph V₂ E₂ Ω₂ →
      TwoHoleDisk S.graph
        {v | v < S.graph.n ∧ v ∉ Z_del}
        {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
        S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂ → List ℕ → Prop}
    (hproc : p_prog.procs[f]? = some (fillChild2Paste recP pasteWrapP))
    (ih : Meets w p_prog recP
      ((fillRecSpec w m T_RM T_cyl T_prep T_split T_paste StateRep).below (fun idx _ => idx.rem) N))
    (hpasteW : Meets w p_prog pasteWrapP (fillPasteSpec w T_paste GlueRep)) :
    Meets w p_prog f (fillChild2PasteSpec w N m T_RM T_cyl T_prep T_split T_paste StateRep GlueRep) := by
  sep_enter ⟨p, B, rem1, tParent, S_root, S, cyl_root, cyl, ht2, hx1, out, st₂,
    st2Ptr, st2Enc, gluePtr, glueEnc, out1Ptr, out1Enc, remFree⟩ with
    hlt hp5 hB hrem1 hrem_le hS_root hKp₂ hno_root hsum hStRep hGlue hA1
    hw6 hTfit hG2fit hst2fit hglfit ho1fit hv1fit
  have hS₁ := out.hS₁
  have hS₂ := out.hS₂
  have hZdel := out.hZdel_ok
  obtain ⟨bRec2, hbRec2_eq⟩ : ∃ n, n = fillRecBud m T_RM T_cyl T_prep T_split T_paste (p, B) rem1
    (out.S₂.size + st2Enc.length) := ⟨_, rfl⟩
  obtain ⟨bPa, hbPa_eq⟩ : ∃ n, n = monoSize2 T_paste (p, B)
    (S.size + glueEnc.length + out1Enc.length + bRec2) := ⟨_, rfl⟩
  rw [← hbRec2_eq, ← hbPa_eq] at hv1fit ⊢
  sep_step; sep_step -- st2Ptr, st2Len
  have hsp_free : bRec2 + bPa + remFree = bRec2 + (bPa + remFree) := by wr_omega
  sep_apply (congrArg (Assn.free v1) hsp_free)
  have hr2_fit : v1 + bRec2 + (bPa + remFree) < 2 ^ w := by wr_omega
  rw [hbRec2_eq] at hr2_fit ⊢
  sep_step from ⟨p, B, rem1, S_root, out.S₂, cyl_root, out.cyl₂, st₂, st2Enc, bPa + remFree⟩
  have hv2_le : v2 ≤ v1 + bRec2 := by rwa [hbRec2_eq]
  have hout2_ge : v1 + 2 ≤ outPtr := by assumption
  have hout2_le : outPtr + outEnc.length ≤ v2 := by assumption
  have ho2_fit : outPtr + outEnc.length < 2 ^ w := by wr_omega
  -- the paste reads the child answers, whose lengths are within their budgets
  obtain ⟨bPaAct, hbPaAct_eq⟩ : ∃ n, n = T_paste (p, B)
    (S.size + glueEnc.length + out1Enc.length + outEnc.length) := ⟨_, rfl⟩
  have hPaAct_le : bPaAct ≤ bPa := by
    rw [hbPaAct_eq, hbPa_eq]; exact le_monoSize2 (by wr_omega)
  have hsp_pa : bPa + remFree = bPaAct + (bPa - bPaAct + remFree) := by wr_omega
  sep_apply (congrArg (Assn.free v2) hsp_pa)
  have hpa_fit : v2 + bPaAct + (bPa - bPaAct + remFree) < 2 ^ w := by wr_omega
  rw [hbPaAct_eq] at hpa_fit ⊢
  sep_step from ⟨⟨p, B, (m p B) ^ rem1, (m p B) ^ rem1, 2 ^ rem1, 2 ^ rem1,
    36 * ((m p B) ^ rem1 / 32) - 32, S, out.S₁, out.S₂, out.Z_del, out.V₁, out.E₁, out.V₂, out.E₂,
    out.Ω₁, out.Ω₂, out.emb₁, out.emb₂, out.D, glueEnc, out1Enc, outEnc, bPa - bPaAct + remFree⟩,
    gluePtr, out1Ptr, outPtr⟩
  have hvPa_le : vPa ≤ v2 + bPaAct := by rwa [hbPaAct_eq]
  have houtP_ge : v2 + 2 ≤ outPtr_1 := by assumption
  have hfree_pa : Assn.free vPa (bPa - bPaAct + remFree) =
      Assn.free vPa remFree * Assn.free (vPa + remFree) (bPa - bPaAct) := by
    rw [Nat.add_comm (bPa - bPaAct) remFree, free_split]
  sep_apply hfree_pa
  sep_apply (collapse_hdr2_block v1 outPtr v2 outEnc hout2_ge hout2_le)
  have hmerge : Assn.block v1 (v2 - v1) * Assn.block v2 (outPtr_1 - v2) =
      Assn.block v1 (outPtr_1 - v1) := by
    rw [block_merge_two v1 (v2 - v1) (outPtr_1 - v2) v2 (by wr_omega)]
    congr 1; wr_omega
  sep_apply hmerge
  rw [← hbRec2_eq]
  sep_step -- return vPa

private structure FillHitIdx (m : ℕ → ℕ → ℕ) where
  p : ℕ
  B : ℕ
  rem : ℕ
  S_root : Society
  S : Society
  cyl_root : BankedCylinder S_root ((m p B) ^ (3 * B - 2))
  cyl : BankedCylinder S ((m p B) ^ rem)
  st : RootBranchState S_root cyl_root B (m p B) S cyl
  Q : Transaction
  stEnc : List ℕ
  budHit : ℕ
  remFree : ℕ

private def fillHitSpec (w N : ℕ) (m : ℕ → ℕ → ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ) (T_cyl : ℕ → ℕ → ℕ)
    (T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ)
    (StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop) :
    Spec (FillHitIdx m) where
  pre := fun idx args => ⨆ (stPtr : ℕ) (txPtr : ℕ) (v104 : ℕ) (hp : ℕ),
    let t := (m idx.p idx.B) ^ idx.rem
    let x := (m idx.p idx.B) ^ (idx.rem - 1)
    ⌜args = [idx.p, idx.B, m idx.p idx.B, idx.rem, t, x, stPtr, idx.stEnc.length,
        txPtr, idx.Q.encode.length, v104, hp] ∧
      idx.rem < N + 1 ∧ 5 ≤ idx.p ∧ 2 ≤ idx.B ∧ 2 ≤ idx.rem ∧ idx.rem ≤ 3 * idx.B - 2 ∧
      idx.S_root.IsValid ∧ idx.S.IsValid ∧
      ¬ (completeGraph idx.p).HasMinor idx.S.graph ∧
      (∃ ht01 : 1 ≤ (m idx.p idx.B) ^ (3 * idx.B - 2),
        ¬ HasDisjointCrossingPairs idx.S_root idx.cyl_root.allRadials
          (idx.cyl_root.outerAt ⟨(m idx.p idx.B) ^ (3 * idx.B - 2) - 1, by wr_omega⟩) idx.B) ∧
      (∃ ht1 : 1 ≤ t, ¬ HasDisjointCrossingPairs idx.S idx.cyl.allRadials
        (idx.cyl.outerAt ⟨t - 1, by wr_omega⟩) idx.B) ∧
      idx.st.crossCount + idx.st.fanCount + idx.rem = 3 * idx.B - 2 ∧
      IsCrookedHitWitness idx.cyl x idx.Q ∧
      StateRep idx.p idx.B t idx.S idx.cyl idx.stEnc ∧
      monoSize2 T_split (idx.p, idx.B) (idx.S.size + idx.stEnc.length) +
        2 * fillRecBud m T_RM T_cyl T_prep T_split T_paste (idx.p, idx.B) (idx.rem - 1)
          (childSize T_split (idx.p, idx.B) (idx.S.size + idx.stEnc.length)) +
        monoSize2 T_paste (idx.p, idx.B)
          (childSize T_split (idx.p, idx.B) (idx.S.size + idx.stEnc.length) +
            2 * fillRecBud m T_RM T_cyl T_prep T_split T_paste (idx.p, idx.B) (idx.rem - 1)
              (childSize T_split (idx.p, idx.B) (idx.S.size + idx.stEnc.length))) +
        250 ≤ idx.budHit ∧
      6 < 2 ^ w ∧
      fillOrderBound m idx.p idx.B < 2 ^ w ∧
      6 * (idx.S.graph.n + idx.S.graph.m) + 3 < 2 ^ w ∧
      stPtr + idx.stEnc.length < 2 ^ w ∧
      txPtr + idx.Q.encode.length < 2 ^ w ∧
      v104 + idx.budHit + idx.remFree < 2 ^ w⌝ *
    (hp ↦ 0) * (hp + 1 ↦ 0) *
    Assn.list stPtr idx.stEnc * Assn.list txPtr idx.Q.encode *
    Assn.free v104 (idx.budHit + idx.remFree) * $ (idx.budHit : ℤ)
  post := fun idx args v => ⨆ (stPtr : ℕ) (txPtr : ℕ) (v104 : ℕ) (hp : ℕ)
      (outPtr : ℕ) (outEnc : List ℕ),
    let t := (m idx.p idx.B) ^ idx.rem
    let x := (m idx.p idx.B) ^ (idx.rem - 1)
    ⌜args = [idx.p, idx.B, m idx.p idx.B, idx.rem, t, x, stPtr, idx.stEnc.length,
        txPtr, idx.Q.encode.length, v104, hp] ∧
      v104 + 2 ≤ outPtr ∧ outPtr + outEnc.length ≤ v ∧ v ≤ v104 + idx.budHit ∧
      IsNodeAnswer idx.S t (2 ^ idx.rem) (36 * (t / 32) - 32) outEnc⌝ *
    (hp ↦ outPtr) * (hp + 1 ↦ outEnc.length) *
    Assn.list stPtr idx.stEnc * Assn.list txPtr idx.Q.encode *
    Assn.block v104 (outPtr - v104) *
    Assn.list outPtr outEnc *
    Assn.block (outPtr + outEnc.length) (v - (outPtr + outEnc.length)) *
    Assn.free v idx.remFree

private theorem fillHit_meets {w N : ℕ} {p_prog : Program} {f recP splitP c2pP : ℕ}
    {m : ℕ → ℕ → ℕ} {T_RM : ℕ × ℕ → ℕ → ℕ} {T_cyl : ℕ → ℕ → ℕ}
    {T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ}
    {StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop}
    {GlueRep : ∀ (S S₁ S₂ : Society) (Z_del : Finset ℕ)
      {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ},
      SocietyEmbed S₁ S.graph V₁ E₁ Ω₁ → SocietyEmbed S₂ S.graph V₂ E₂ Ω₂ →
      TwoHoleDisk S.graph
        {v | v < S.graph.n ∧ v ∉ Z_del}
        {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
        S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂ → List ℕ → Prop}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ m p B)
    (hm_div32 : ∀ p B, 5 ≤ p → 2 ≤ B → 32 ∣ m p B)
    (hproc : p_prog.procs[f]? = some (fillHit recP splitP c2pP))
    (ih : Meets w p_prog recP
      ((fillRecSpec w m T_RM T_cyl T_prep T_split T_paste StateRep).below (fun idx _ => idx.rem) N))
    {T_split3 : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hT3 : ∀ p B rem s, 5 ≤ p → 2 ≤ B → 2 ≤ rem → rem ≤ 3 * B - 2 →
      T_split3 (p, B, (m p B) ^ (rem - 1)) s ≤ T_split (p, B) s)
    (hsplit : Meets w p_prog splitP (splitOutSpec w m T_split3 StateRep GlueRep))
    (hc2p : Meets w p_prog c2pP
      (fillChild2PasteSpec w N m T_RM T_cyl T_prep T_split T_paste StateRep GlueRep)) :
    Meets w p_prog f (fillHitSpec w N m T_RM T_cyl T_prep T_split T_paste StateRep) := by
  sep_enter ⟨p, B, rem, S_root, S, cyl_root, cyl, st, Q, stEnc, budHit, remFree⟩ with
    hlt hp5 hB hrem2 hrem_le hS_root hS hKp hno_root_ex hno_cross_S_ex hsum
    hQ_wit hStRep hbudHit_ge hw6 hTfit hGfit hstfit htxfit hv104fit
  have hm_g := hm_ge p B hp5 hB
  have hm_d := hm_div32 p B hp5 hB
  have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) hm_g
  have ht_eq : (m p B) ^ rem = m p B * (m p B) ^ (rem - 1) := by
    have h1 : rem = (rem - 1) + 1 := by wr_omega
    conv_lhs => rw [h1, pow_succ, mul_comm]
  have hx_ge : m p B ≤ (m p B) ^ (rem - 1) := by
    calc m p B = (m p B) ^ 1 := (pow_one _).symm
      _ ≤ (m p B) ^ (rem - 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hx_even : 2 ∣ (m p B) ^ (rem - 1) := by
    obtain ⟨r0, hr0⟩ : ∃ r0, rem - 1 = r0 + 1 := ⟨rem - 2, by wr_omega⟩
    have hEq : (m p B) ^ (rem - 1) = m p B * (m p B) ^ r0 := by rw [hr0, pow_succ, mul_comm]
    rw [hEq]
    exact dvd_mul_of_dvd_left (dvd_trans (show 2 ∣ 32 from ⟨16, rfl⟩) hm_d) _
  have hT3le := hT3 p B rem (S.size + stEnc.length) hp5 hB hrem2 hrem_le
  have hTsp_mono : T_split (p, B) (S.size + stEnc.length) ≤
      monoSize2 T_split (p, B) (S.size + stEnc.length) := le_monoSize2 le_rfl
  have hsp_le : T_split3 (p, B, (m p B) ^ (rem - 1)) (S.size + stEnc.length) ≤ budHit := by
    wr_omega
  obtain ⟨bSp, hbSp_eq⟩ : ∃ n, n = T_split3 (p, B, (m p B) ^ (rem - 1))
    (S.size + stEnc.length) := ⟨_, rfl⟩
  rw [← hbSp_eq] at hsp_le
  obtain ⟨remAfterSp, hremSp_def⟩ : ∃ r, r = budHit - bSp := ⟨_, rfl⟩
  have hremSp_eq : budHit + remFree = bSp + (remAfterSp + remFree) := by wr_omega
  sep_apply (congrArg (Assn.free v104) hremSp_eq)
  have hsp_fit : v104 + bSp + (remAfterSp + remFree) < 2 ^ w := by wr_omega
  rw [hbSp_eq] at hsp_fit ⊢
  sep_step from ⟨p, B, (m p B) ^ rem, (m p B) ^ (rem - 1), S, cyl, Q, stEnc, remAfterSp + remFree⟩
  have hvSp_le : vSp ≤ v104 + bSp := by rwa [hbSp_eq]
  have hgl_le_vSp : v104 + 6 + st1Enc.length + st2Enc.length + glueEnc.length ≤ vSp := by assumption
  clear hQ_wit hStRep hno_cross_S_ex hstfit htxfit hm_g hm_d
  sep_step; sep_step; sep_step -- st1Ptr, st1Len, rem1
  obtain ⟨⟨st₁, hst₁⟩, ⟨st₂, hst₂⟩, hKp₁, hKp₂, hsz_sum⟩ := fillHit_split_math st out hx_ge hKp
  have hS₁ := out.hS₁
  clear hKp hx_ge hx_even ht_eq
  -- the sizes of the children are at most `childSize` of the size of the node
  obtain ⟨R, hR_eq⟩ : ∃ n, n = fillRecBud m T_RM T_cyl T_prep T_split T_paste (p, B) (rem - 1)
    (childSize T_split (p, B) (S.size + stEnc.length)) := ⟨_, rfl⟩
  obtain ⟨cS, hcS_eq⟩ : ∃ n, n = childSize T_split (p, B) (S.size + stEnc.length) := ⟨_, rfl⟩
  rw [← hR_eq, ← hcS_eq] at hbudHit_ge
  rw [← hcS_eq] at hR_eq
  have hsplit_le : bSp ≤ T_split (p, B) (S.size + stEnc.length) := by rw [hbSp_eq]; exact hT3le
  have hS1_le : out.S₁.size + st1Enc.length ≤ cS := by
    rw [hcS_eq]; exact le_childSize (by wr_omega) (by wr_omega)
  have hS2_le : out.S₂.size + st2Enc.length ≤ cS := by
    rw [hcS_eq]; exact le_childSize (by wr_omega) (by wr_omega)
  have hglue_le : S.size + glueEnc.length ≤ cS := by
    rw [hcS_eq]; exact le_childSize (by wr_omega) (by wr_omega)
  obtain ⟨bRec1, hbRec1_eq⟩ : ∃ n, n = fillRecBud m T_RM T_cyl T_prep T_split T_paste (p, B)
    (rem - 1) (out.S₁.size + st1Enc.length) := ⟨_, rfl⟩
  obtain ⟨bRec2, hbRec2_eq⟩ : ∃ n, n = fillRecBud m T_RM T_cyl T_prep T_split T_paste (p, B)
    (rem - 1) (out.S₂.size + st2Enc.length) := ⟨_, rfl⟩
  have hbRec1_le : bRec1 ≤ R := by rw [hbRec1_eq, hR_eq]; exact fillRecBud_mono _ hS1_le
  have hbRec2_le : bRec2 ≤ R := by rw [hbRec2_eq, hR_eq]; exact fillRecBud_mono _ hS2_le
  clear hS1_le hS2_le hR_eq hcS_eq
  obtain ⟨PB, hPB_eq⟩ : ∃ n, n = monoSize2 T_paste (p, B) (cS + 2 * R) := ⟨_, rfl⟩
  rw [← hPB_eq] at hbudHit_ge
  obtain ⟨remAfterR1, hremR1_def⟩ : ∃ r, r = remAfterSp - bRec1 := ⟨_, rfl⟩
  have hremR1_eq : remAfterSp + remFree = bRec1 + (remAfterR1 + remFree) := by wr_omega
  sep_apply (congrArg (Assn.free vSp) hremR1_eq)
  have hG1_fit : 6 * (out.S₁.graph.n + out.S₁.graph.m) + 3 < 2 ^ w := by
    simp only [Society.size, Graph.size] at hsz_sum; wr_omega
  have hG2_fit : 6 * (out.S₂.graph.n + out.S₂.graph.m) + 3 < 2 ^ w := by
    simp only [Society.size, Graph.size] at hsz_sum; wr_omega
  have hst1_fit : v104 + 6 + st1Enc.length < 2 ^ w := by wr_omega
  have hr1_fit : vSp + bRec1 + (remAfterR1 + remFree) < 2 ^ w := by wr_omega
  rw [hbRec1_eq] at hr1_fit ⊢
  sep_step from ⟨p, B, rem - 1, S_root, out.S₁, cyl_root, out.cyl₁, st₁, st1Enc, remAfterR1 + remFree⟩
  have hv1_le : v1 ≤ vSp + bRec1 := by rwa [hbRec1_eq]
  clear hKp₁ hS₁ hst₁ hG1_fit hst1_fit hsz_sum
  have hout1_ge : vSp + 2 ≤ outPtr := by assumption
  have hout1_le : outPtr + outEnc.length ≤ v1 := by assumption
  -- the paste reads the glue and the two child answers
  obtain ⟨bPa, hbPa_eq⟩ : ∃ n, n = monoSize2 T_paste (p, B)
    (S.size + glueEnc.length + outEnc.length + bRec2) := ⟨_, rfl⟩
  have hbPa_le : bPa ≤ PB := by
    rw [hbPa_eq, hPB_eq]; exact monoSize2_mono (by wr_omega)
  obtain ⟨remEnd, hremEnd_def⟩ : ∃ r, r = remAfterR1 - (bRec2 + bPa) := ⟨_, rfl⟩
  have hremC2P_eq : remAfterR1 + remFree = bRec2 + bPa + (remEnd + remFree) := by wr_omega
  sep_apply (congrArg (Assn.free v1) hremC2P_eq)
  have hst2_fit : v104 + 6 + st1Enc.length + st2Enc.length < 2 ^ w := by wr_omega
  have hgl_fit : v104 + 6 + st1Enc.length + st2Enc.length + glueEnc.length < 2 ^ w := by wr_omega
  have ho1_fit : outPtr + outEnc.length < 2 ^ w := by wr_omega
  have hc2p_fit : v1 + (bRec2 + bPa) + (remEnd + remFree) < 2 ^ w := by wr_omega
  rw [hbPa_eq, hbRec2_eq] at hc2p_fit ⊢
  sep_step from ⟨p, B, rem - 1, (m p B) ^ rem, S_root, S, cyl_root, cyl, ht2, hx1, out, st₂,
    v104 + 6 + st1Enc.length, st2Enc, v104 + 6 + st1Enc.length + st2Enc.length, glueEnc,
    outPtr, outEnc, remEnd + remFree⟩
  have hvPa_le : vPa ≤ v1 + bRec2 + bPa := by rwa [hbPa_eq, hbRec2_eq]
  clear hKp₂ hst₂ hG2_fit hst2_fit hgl_fit ho1_fit
  have houtP_ge : v1 + 2 ≤ outPtr_1 := by assumption
  have houtP_le : outPtr_1 + outEnc_1.length ≤ vPa := by assumption
  have hAnsPa : IsNodeAnswer S (out.Z_del.card + (m p B) ^ (rem - 1) + (m p B) ^ (rem - 1))
      (2 ^ (rem - 1) + 2 ^ (rem - 1)) (36 * ((m p B) ^ (rem - 1) / 32) - 32) outEnc_1 := by
    assumption
  sep_apply (collapse_split_block v104 vSp st1Enc st2Enc glueEnc hgl_le_vSp)
  sep_apply (collapse_hdr2_block vSp outPtr v1 outEnc hout1_ge hout1_le)
  have hmerge_hit : Assn.block v104 (vSp - v104) *
      Assn.block vSp (v1 - vSp) *
      Assn.block v1 (outPtr_1 - v1) =
      Assn.block v104 (outPtr_1 - v104) := by
    rw [block_merge_two v104 (vSp - v104) (v1 - vSp) vSp (by wr_omega),
      block_merge_two v104 _ (outPtr_1 - v1) v1 (by wr_omega)]
    congr 1; wr_omega
  sep_apply hmerge_hit
  have hfree_hit : Assn.free vPa (remEnd + remFree) =
      Assn.free vPa remFree * Assn.free (vPa + remFree) remEnd := by
    rw [Nat.add_comm remEnd remFree, free_split]
  sep_apply hfree_hit
  sep_step -- return vPa
  exact hit_nodeAnswer hm128 hrem2 out.hZdel_card hAnsPa

/-! ## 5. Verification of `fillRec` and `fillMain` -/

private theorem fillRec_meets {w : ℕ} {p_prog : Program}
    {f prepTestP missP hitP prepP run104P l104P cylP splitP pasteWrapP c2pP pasteP : ℕ}
    {m : ℕ → ℕ → ℕ} {T_RM : ℕ × ℕ → ℕ → ℕ} {T_cyl : ℕ → ℕ → ℕ}
    {T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ}
    {StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop}
    {GlueRep : ∀ (S S₁ S₂ : Society) (Z_del : Finset ℕ)
      {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ},
      SocietyEmbed S₁ S.graph V₁ E₁ Ω₁ → SocietyEmbed S₂ S.graph V₂ E₂ Ω₂ →
      TwoHoleDisk S.graph
        {v | v < S.graph.n ∧ v ∉ Z_del}
        {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
        S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂ → List ℕ → Prop}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ m p B)
    (hm_div32 : ∀ p B, 5 ≤ p → 2 ≤ B → 32 ∣ m p B)
    (hproc : p_prog.procs[f]? = some (fillRec prepTestP missP hitP))
    (hrun104_proc : p_prog.procs[run104P]? = some (runL104 l104P))
    (hpt_proc : p_prog.procs[prepTestP]? = some (fillPrepTest prepP run104P))
    (hmiss_proc : p_prog.procs[missP]? = some (fillMiss cylP))
    (hpasteW_proc : p_prog.procs[pasteWrapP]? = some (fillPaste pasteP))
    (hc2p_proc : p_prog.procs[c2pP]? = some (fillChild2Paste f pasteWrapP))
    (hhit_proc : p_prog.procs[hitP]? = some (fillHit f splitP c2pP))
    (hprep : Meets w p_prog prepP (prepEntrySpec w T_prep StateRep))
    (h104 : Meets w p_prog l104P (lemma104Spec w T_RM))
    (hcyl : Meets w p_prog cylP (cylinderSpec w T_cyl))
    {T_split3 : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hT3 : ∀ p B rem s, 5 ≤ p → 2 ≤ B → 2 ≤ rem → rem ≤ 3 * B - 2 →
      T_split3 (p, B, (m p B) ^ (rem - 1)) s ≤ T_split (p, B) s)
    (hsplit : Meets w p_prog splitP (splitOutSpec w m T_split3 StateRep GlueRep))
    (hpaste : Meets w p_prog pasteP (pasteEntrySpec w T_paste GlueRep)) :
    Meets w p_prog f (fillRecSpec w m T_RM T_cyl T_prep T_split T_paste StateRep) := by
  have hrun104 : Meets w p_prog run104P (runL104Spec w T_RM) := runL104_meets hrun104_proc h104
  have hpt : Meets w p_prog prepTestP (fillPrepTestSpec w m T_RM T_prep StateRep) :=
    fillPrepTest_meets hpt_proc hprep hrun104
  have hmiss : Meets w p_prog missP (fillMissSpec w T_cyl) := fillMiss_meets hmiss_proc hcyl
  have hpasteW : Meets w p_prog pasteWrapP (fillPasteSpec w T_paste GlueRep) :=
    fillPaste_meets hpasteW_proc hpaste
  refine meets_of_below (fun idx _ => idx.rem) hproc fun N ih => ?_
  have hc2p : Meets w p_prog c2pP
      (fillChild2PasteSpec w N m T_RM T_cyl T_prep T_split T_paste StateRep GlueRep) :=
    fillChild2Paste_meets hc2p_proc ih hpasteW
  have hhit : Meets w p_prog hitP (fillHitSpec w N m T_RM T_cyl T_prep T_split T_paste StateRep) :=
    fillHit_meets hm_ge hm_div32 hhit_proc ih hT3 hsplit hc2p
  sep_enter ⟨p, B, rem, S_root, S, cyl_root, cyl, st, stEnc, remFree⟩ with
    hlt hp5 hB hrem1 hrem_le hS_root hS hKp hno_root_ex hsum hStRep hw6 hTfit hGfit hstfit hhpfit
  obtain ⟨ht01, hno_root⟩ := hno_root_ex
  let mVal := m p B
  let t := mVal ^ rem
  let x := mVal ^ (rem - 1)
  let u := t / 32
  have hm_g := hm_ge p B hp5 hB
  have hm_d := hm_div32 p B hp5 hB
  have hm128 : 128 ≤ mVal := le_trans (le_max_left _ _) hm_g
  have hm_fans : 2 * ((2 * B - 1) ^ 2 + B) ≤ mVal :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_g
  have ht_eq : t = mVal * x := by
    have h1 : rem = (rem - 1) + 1 := by wr_omega
    dsimp only [t, x]
    conv_lhs => rw [h1, pow_succ, mul_comm]
  have hx_pos : 1 ≤ x := Nat.one_le_pow _ _ (by wr_omega)
  have h128x : 128 * x ≤ t := by rw [ht_eq]; exact Nat.mul_le_mul_right x hm128
  have ht_div32 : 32 ∣ t := by rw [ht_eq]; exact dvd_mul_of_dvd_left hm_d _
  have hu_ge4 : 4 ≤ u := by wr_omega
  have h4u_le : x + 2 * u ≤ t / 2 := by wr_omega
  have h6u_le : 6 * u + 13 ≤ t := by wr_omega
  have ht_le_t0 : t ≤ mVal ^ (3 * B - 2) := Nat.pow_le_pow_right (by wr_omega) hrem_le
  have hu_le_max : u ≤ maxCylOrder m (p, B) := by
    unfold maxCylOrder
    have hdiv : t / 32 ≤ mVal ^ (3 * B - 2) / 32 := Nat.div_le_div_right ht_le_t0
    dsimp only [u, mVal] at hdiv ⊢; wr_omega
  have h2u_le_max : 2 * u - 2 ≤ maxCylOrder m (p, B) := by
    unfold maxCylOrder
    have hdiv : t / 32 ≤ mVal ^ (3 * B - 2) / 32 := Nat.div_le_div_right ht_le_t0
    dsimp only [u, mVal] at hdiv ⊢; wr_omega
  have hx_div : t / mVal = x := by rw [ht_eq, Nat.mul_div_cancel_left x (by wr_omega)]
  -- the budgets of the node, at the size of the society plus the length of the state
  obtain ⟨Mprep, hMprep⟩ : ∃ n, n = monoSize2 T_prep (p, B) (S.size + stEnc.length) := ⟨_, rfl⟩
  obtain ⟨M104, hM104⟩ : ∃ n, n = supParamMono (maxCylOrder m) (lemma104Budget T_RM) (p, B)
    (2 * (S.size + stEnc.length)) := ⟨_, rfl⟩
  obtain ⟨Mcyl, hMcyl⟩ : ∃ n, n = supParamMono (maxCylOrder m) T_cyl (p, B)
    (S.size + stEnc.length) := ⟨_, rfl⟩
  obtain ⟨Msp, hMsp⟩ : ∃ n, n = monoSize2 T_split (p, B) (S.size + stEnc.length) := ⟨_, rfl⟩
  obtain ⟨Mpa, hMpa⟩ : ∃ n, n = monoSize2 T_paste (p, B) (S.size + stEnc.length) := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ n, n = fillRecBud m T_RM T_cyl T_prep T_split T_paste (p, B) (rem - 1)
    (childSize T_split (p, B) (S.size + stEnc.length)) := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ n, n = monoSize2 T_paste (p, B)
    (childSize T_split (p, B) (S.size + stEnc.length) + 2 * RB) := ⟨_, rfl⟩
  have hbud_ge : 2 + Mprep + M104 + Mcyl + Msp + Mpa + 800 + 2 * RB + PB ≤
      fillRecBud m T_RM T_cyl T_prep T_split T_paste (p, B) rem (S.size + stEnc.length) := by
    have hrem_eq : rem = (rem - 1) + 1 := by wr_omega
    rw [hMprep, hM104, hMcyl, hMsp, hMpa, hPB, hRB]
    conv_rhs => rw [hrem_eq]
    exact le_of_eq rfl
  generalize hbud_eq : fillRecBud m T_RM T_cyl T_prep T_split T_paste (p, B) rem
    (S.size + stEnc.length) = bud at *
  sep_step -- x := t / mVal
  sep_step -- u := t / 32
  have hhp2_fit : hp + 2 < 2 ^ w := by wr_omega
  sep_step -- hpP := hp + 2
  have hx_1_eq : x_1 = x := by
    have : x_1 = t / mVal := by assumption
    rw [this]; exact hx_div
  have hu_1_eq : u_1 = u := by assumption
  subst hx_1_eq; subst hu_1_eq
  obtain ⟨budPT, hbudPT_def⟩ : ∃ r, r = Mprep + M104 + 160 := ⟨_, rfl⟩
  obtain ⟨remAfterPT, hremPT_def⟩ : ∃ r, r = bud - 2 - budPT := ⟨_, rfl⟩
  have hbud_sp1 : bud + remFree = 2 + (budPT + (remAfterPT + remFree)) := by wr_omega
  sep_apply (congrArg (Assn.free hp) hbud_sp1)
  sep_apply free_split hp 2 (budPT + (remAfterPT + remFree))
  have hhdr0 : Assn.free hp 2 = (hp ↦ 0) * (hp + 1 ↦ 0) := by
    simp [Assn.free, Assn.list_cons, Assn.list_nil]
  sep_apply hhdr0
  have hpt_bud : monoSize2 T_prep (p, B) (S.size + stEnc.length) +
      supParamMono (maxCylOrder m) (lemma104Budget T_RM) (p, B) (2 * (S.size + stEnc.length)) +
        160 ≤ budPT := by
    rw [← hMprep, ← hM104]; wr_omega
  have hpt_fit : hp + 2 + budPT + (remAfterPT + remFree) < 2 ^ w := by wr_omega
  sep_step from ⟨p, B, t, x, S, cyl, stEnc, budPT, remAfterPT + remFree⟩
  clear hMprep hM104 hpt_bud hpt_fit
  have hv104_le : v104 ≤ hp + 2 + budPT := by assumption
  have hs_le_out : hp + 2 + 9 + S.encode.length ≤ outPtr := by assumption
  have hout_le_v104 : outPtr + (allowedPairsWords res).length ≤ v104 := by assumption
  sep_step; sep_step -- txPtr, txLen
  sep_step -- if txLen == 0
  · -- MISS BRANCH: dispatch to `fillMiss`!
    clear hMsp hMpa hRB hPB
    have hres_none : res = none := by
      cases res with
      | none => rfl
      | some Q =>
        exfalso
        have hpos : 0 < (allowedPairsWords (some Q)).length := by
          simp [allowedPairsWords, Transaction.encode]
        wr_omega
    subst hres_none
    sep_step; sep_step -- sPtr, sLen
    have hu2_fit : u + u < 2 ^ w := by
      have : fillOrderBound m p B = 2 * mVal ^ (3 * B - 2) := rfl
      wr_omega
    obtain ⟨bCyl, hbCyl_eq⟩ : ∃ n, n = T_cyl (2 * u - 2) S.size := ⟨_, rfl⟩
    have hbCyl_le : bCyl ≤ Mcyl := by
      rw [hbCyl_eq, hMcyl]; exact le_supParamMono h2u_le_max (Nat.le_add_right _ _)
    clear hMcyl
    obtain ⟨remAfterCyl, hremCyl_def⟩ : ∃ r, r = remAfterPT - bCyl := ⟨_, rfl⟩
    have hremCyl_eq : remAfterPT + remFree = bCyl + (remAfterCyl + remFree) := by wr_omega
    sep_apply (congrArg (Assn.free v104) hremCyl_eq)
    have hsPtr_fit : hp + 2 + 9 + S.encode.length < 2 ^ w := by wr_omega
    have hcyl_fit : v104 + bCyl + (remAfterCyl + remFree) < 2 ^ w := by wr_omega
    rw [hbCyl_eq] at hcyl_fit ⊢
    sep_step from ⟨u, S, remAfterCyl + remFree⟩ -- vEnd := missP(...)
    have hvEnd_le : vEnd ≤ v104 + bCyl := by rwa [hbCyl_eq]
    have houtM_ge : v104 + 1 ≤ outPtr_1 := by assumption
    have houtM_le : outPtr_1 + (encodeDeletedRendition [] R).length ≤ vEnd := by assumption
    have hRt : R.IsRendition S := by assumption
    have hCyl_t : R.IsCylindrical := by assumption
    have hd_t : R.DepthAtMost S (18 * (2 * u - 2) + 4) := by assumption
    sep_apply (collapse_prepTest_block (hp + 2) outPtr v104 S.encode (allowedPairsWords none)
      hs_le_out hout_le_v104)
    have hmerge_miss : Assn.block (hp + 2) (v104 - (hp + 2)) *
        Assn.block v104 (outPtr_1 - v104) =
        Assn.block (hp + 2) (outPtr_1 - (hp + 2)) := by
      rw [block_merge_two (hp + 2) (v104 - (hp + 2)) (outPtr_1 - v104) v104 (by wr_omega)]
      congr 1; wr_omega
    sep_apply hmerge_miss
    have hfree_miss : Assn.free vEnd (remAfterCyl + remFree) =
        Assn.free vEnd remFree * Assn.free (vEnd + remFree) remAfterCyl := by
      rw [Nat.add_comm remAfterCyl remFree, free_split]
    sep_apply hfree_miss
    sep_step -- return vEnd
    exact miss_nodeAnswer hRt hCyl_t hd_t hu_ge4
  · -- HIT BRANCH: dispatch to `fillHit`!
    obtain ⟨Q, rfl⟩ : ∃ Q, res = some Q := by
      cases res with
      | none =>
        exfalso
        have htl : txLen = (allowedPairsWords none).length := by assumption
        have hne : txLen ≠ 0 := by assumption
        simp [allowedPairsWords] at htl
        exact hne htl
      | some Q => exact ⟨Q, rfl⟩
    have hHit : IsCrookedHitWitness cyl x Q := by assumption
    obtain ⟨hrem2, hno_cross_S⟩ := hit_branch_derive st hB hrem1 hrem_le hm128 hm_fans hm_d
      hS_root hS ht01 hno_root hsum hHit
    obtain ⟨budHit, hbudHit_def⟩ : ∃ r, r = remAfterPT - 200 := ⟨_, rfl⟩
    have hbudHit_ge : monoSize2 T_split (p, B) (S.size + stEnc.length) +
        2 * fillRecBud m T_RM T_cyl T_prep T_split T_paste (p, B) (rem - 1)
          (childSize T_split (p, B) (S.size + stEnc.length)) +
        monoSize2 T_paste (p, B)
          (childSize T_split (p, B) (S.size + stEnc.length) +
            2 * fillRecBud m T_RM T_cyl T_prep T_split T_paste (p, B) (rem - 1)
              (childSize T_split (p, B) (S.size + stEnc.length))) +
        250 ≤ budHit := by
      rw [← hRB, ← hPB, ← hMsp]; wr_omega
    clear hMsp hMpa hMcyl hRB hPB
    have hrem_hit_eq : remAfterPT + remFree = budHit + (200 + remFree) := by wr_omega
    sep_apply (congrArg (Assn.free v104) hrem_hit_eq)
    have htxPtr_fit : outPtr + Q.encode.length < 2 ^ w := by
      have : (allowedPairsWords (some Q)).length = Q.encode.length := rfl
      wr_omega
    -- transaction length equals the encoding length of Q
    have htxLen_eq : txLen = Q.encode.length := by
      change txLen = (allowedPairsWords (some Q)).length; assumption
    have hno_root_ex' : ∃ ht01 : 1 ≤ (m p B) ^ (3 * B - 2),
        ¬ HasDisjointCrossingPairs S_root cyl_root.allRadials
          (cyl_root.outerAt ⟨(m p B) ^ (3 * B - 2) - 1, by wr_omega⟩) B := ⟨ht01, hno_root⟩
    have hhit_fit : v104 + budHit + (200 + remFree) < 2 ^ w := by wr_omega
    sep_step from ⟨p, B, rem, S_root, S, cyl_root, cyl, st, Q, stEnc, budHit, 200 + remFree⟩
    have hvEnd_le : vEnd ≤ v104 + budHit := by assumption
    have houtH_ge : v104 + 2 ≤ outPtr_1 := by assumption
    have houtH_le : outPtr_1 + outEnc.length ≤ vEnd := by assumption
    sep_apply (collapse_prepTest_block (hp + 2) outPtr v104 S.encode (allowedPairsWords (some Q))
      hs_le_out hout_le_v104)
    have hmerge_hit : Assn.block (hp + 2) (v104 - (hp + 2)) *
        Assn.block v104 (outPtr_1 - v104) =
        Assn.block (hp + 2) (outPtr_1 - (hp + 2)) := by
      rw [block_merge_two (hp + 2) (v104 - (hp + 2)) (outPtr_1 - v104) v104 (by wr_omega)]
      congr 1; wr_omega
    sep_apply hmerge_hit
    have hfree_hit : Assn.free vEnd (200 + remFree) =
        Assn.free vEnd remFree * Assn.free (vEnd + remFree) 200 := by
      rw [Nat.add_comm 200 remFree, free_split]
    sep_apply hfree_hit
    sep_step -- return vEnd

private theorem fillMain_meets {w : ℕ} {p_prog : Program}
    {f powP mP initP recP : ℕ}
    {m : ℕ → ℕ → ℕ} {T_m : ℕ × ℕ → ℕ} {T_RM : ℕ × ℕ → ℕ → ℕ} {T_cyl : ℕ → ℕ → ℕ}
    {T_init T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ}
    {RootRep : ∀ (p B : ℕ) (S : Society),
      BankedCylinder S ((m p B) ^ (3 * B - 2)) → List ℕ → Prop}
    {StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop}
    (hm_ge : ∀ p B, 5 ≤ p → 2 ≤ B → max 128 (max p (2 * ((2 * B - 1) ^ 2 + B))) ≤ m p B)
    (hproc : p_prog.procs[f]? = some (fillMain powP mP initP recP))
    (hpow : Meets w p_prog powP (powNatSpec w))
    (hm : Meets w p_prog mP (mEntrySpec w m T_m))
    (hinit : Meets w p_prog initP (initEntrySpec w m T_init RootRep StateRep))
    (hrec : Meets w p_prog recP (fillRecSpec w m T_RM T_cyl T_prep T_split T_paste StateRep)) :
    Meets w p_prog f (fillMainSpec w m T_m T_RM T_cyl T_init T_prep T_split T_paste RootRep) := by
  sep_enter ⟨p, B, S, cyl₀, inEnc, remFree⟩ with
    hp5 hB hS hKp hno_root_ex hRootRep hw6 hTfit hGfit hinfit hhpfit
  wr_set bud := fillMainBud m T_m T_RM T_cyl T_init T_prep T_split T_paste (p, B)
    (S.size + inEnc.length)
  wr_set bM := T_m (p, B)
  wr_set bInit := T_init (p, B) (S.size + inEnc.length)
  -- the budget of the recursion, for a root state of length at most `monoSize2 T_init`
  wr_set bRecM := fillRecBud m T_RM T_cyl T_prep T_split T_paste (p, B) (3 * B - 2)
    (S.size + inEnc.length + monoSize2 T_init (p, B) (S.size + inEnc.length)) with hbRecM
  have hm128 : 128 ≤ m p B := le_trans (le_max_left _ _) (hm_ge p B hp5 hB)
  have ht0_lt : (m p B) ^ (3 * B - 2) < 2 ^ w := by
    have : fillOrderBound m p B = 2 * (m p B) ^ (3 * B - 2) := rfl
    wr_omega
  have hB3_lt : 3 * B < 2 ^ w := by
    have h2 : m p B ≤ (m p B) ^ (3 * B - 2) := by
      calc m p B = (m p B) ^ 1 := (pow_one _).symm
        _ ≤ (m p B) ^ (3 * B - 2) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    have h3 : 3 * B ≤ m p B := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hm_ge p B hp5 hB)
      have hsq2 : B ≤ (2 * B - 1) ^ 2 := by
        rw [sq]
        calc B = 1 * B := (one_mul B).symm
          _ ≤ (2 * B - 1) * (2 * B - 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      wr_omega
    wr_omega
  wr_set remAfterM := bud - 2 - bM
  wr_set remAfterInit := remAfterM - bInit
  wr_set remAfterRec := remAfterInit - bRecM
  have hfree1 : Assn.free hp (bud + remFree) =
      (hp ↦ 0) * (hp + 1 ↦ 0) * Assn.free (hp + 2) (bM + (remAfterM + remFree)) := by
    have h1 : bud + remFree = 2 + (bM + (remAfterM + remFree)) := by
      dsimp only [remAfterM, bud, fillMainBud]; wr_omega
    rw [h1, free_split]
    simp [Assn.free, Assn.list_cons, Assn.list_nil, mul_assoc]
  sep_apply hfree1
  have hhp2_fit : hp + 2 < 2 ^ w := by dsimp only [bud, fillMainBud] at hhpfit; wr_omega
  sep_step -- hpM := hp + 2
  have hm_fit : hp + 2 + bM + (remAfterM + remFree) < 2 ^ w := by
    dsimp only [remAfterM, bud, fillMainBud] at hhpfit ⊢; wr_omega
  sep_step from (p, B, remAfterM + remFree) -- vM := mP(p, B, hpM)
  have hvM_le : vM ≤ hp + 2 + bM := by assumption
  have hvM_ge : hp + 2 + 1 ≤ vM := by assumption
  sep_step -- mVal := mem[hpM]
  sep_step -- b3 := 3 * B
  sep_step -- rem0 := b3 - 2
  sep_step from (m p B, 3 * B - 2) -- t0 := powP(mVal, rem0)
  subst ht0
  have hfree_init : Assn.free vM (remAfterM + remFree) =
      Assn.free vM (bInit + (remAfterInit + remFree)) := by
    congr 1; dsimp only [remAfterInit, remAfterM, bud, fillMainBud]; wr_omega
  sep_apply hfree_init
  have hinit_fit : vM + bInit + (remAfterInit + remFree) < 2 ^ w := by
    dsimp only [remAfterInit, remAfterM, bud, fillMainBud] at hhpfit ⊢; wr_omega
  sep_step from ⟨p, B, S, cyl₀, inEnc, remAfterInit + remFree⟩ -- vInit := initP(...)
  have hvInit_le : vInit ≤ vM + bInit := by assumption
  have hstPtr_ge : vM + 2 ≤ stPtr := by assumption
  have hstPtr_le : stPtr + stEnc.length ≤ vInit := by assumption
  sep_step; sep_step -- stPtr, stLen
  -- the root state is written by the init, so its length is at most the time of the init
  have hstLen_le : stEnc.length ≤ monoSize2 T_init (p, B) (S.size + inEnc.length) := by
    have : bInit ≤ monoSize2 T_init (p, B) (S.size + inEnc.length) := le_monoSize2 le_rfl
    wr_omega
  obtain ⟨bRec, hbRec_eq⟩ : ∃ n, n = fillRecBud m T_RM T_cyl T_prep T_split T_paste (p, B)
    (3 * B - 2) (S.size + stEnc.length) := ⟨_, rfl⟩
  have hbRec_le : bRec ≤ bRecM := by
    rw [hbRec_eq, hbRecM]; exact fillRecBud_mono _ (by wr_omega)
  have hfree_rec : Assn.free vInit (remAfterInit + remFree) =
      Assn.free vInit (bRec + (bRecM - bRec + remAfterRec + remFree)) := by
    congr 1; dsimp only [remAfterRec, remAfterInit, remAfterM, bud, fillMainBud]; wr_omega
  sep_apply hfree_rec
  have hst_fit : stPtr + stEnc.length < 2 ^ w := by wr_omega
  have hrec_fit : vInit + bRec + (bRecM - bRec + remAfterRec + remFree) < 2 ^ w := by
    dsimp only [remAfterRec, remAfterInit, remAfterM, bud, fillMainBud] at hhpfit ⊢; wr_omega
  have hroot_sum : (RootBranchState.root cyl₀ B (m p B)).crossCount +
      (RootBranchState.root cyl₀ B (m p B)).fanCount + (3 * B - 2) = 3 * B - 2 := by
    simp [RootBranchState.root]
  rw [hbRec_eq] at hrec_fit ⊢
  sep_step from ⟨p, B, 3 * B - 2, S, S, cyl₀, cyl₀,
    RootBranchState.root cyl₀ B (m p B), stEnc, bRecM - bRec + remAfterRec + remFree⟩
  have hvRec_le : vRec ≤ vInit + bRec := by rwa [hbRec_eq]
  have hout_ge : vInit + 2 ≤ outPtr := by assumption
  have hout_le : outPtr + outEnc.length ≤ vRec := by assumption
  have hAnsRec : IsNodeAnswer S ((m p B) ^ (3 * B - 2)) (2 ^ (3 * B - 2))
      (36 * ((m p B) ^ (3 * B - 2) / 32) - 32) outEnc := by assumption
  sep_step; sep_step -- outPtr, outLen
  have hm_blk : (hp + 2 ↦ m p B) * Assn.block (hp + 2 + 1) (vM - (hp + 2 + 1)) ≤
      Assn.block (hp + 2) (vM - (hp + 2)) := by
    calc _ ≤ Assn.block (hp + 2) 1 * Assn.block (hp + 2 + 1) (vM - (hp + 2 + 1)) := by
            gcongr; exact pt_le_block _ _
      _ = Assn.block (hp + 2) (vM - (hp + 2)) := by rw [← Assn.block_add]; congr 1; wr_omega
  sep_apply hm_blk
  sep_apply (collapse_hdr2_block vM stPtr vInit stEnc hstPtr_ge hstPtr_le)
  have hrec_hdr : (vInit ↦ outPtr) * (vInit + 1 ↦ outEnc.length) *
      Assn.block (vInit + 2) (outPtr - (vInit + 2)) ≤ Assn.block vInit (outPtr - vInit) := by
    have hL : Assn.list vInit [outPtr, outEnc.length] ≤ Assn.block vInit 2 := Assn.list_le_block rfl
    have hhdr : (vInit ↦ outPtr) * (vInit + 1 ↦ outEnc.length) ≤ Assn.block vInit 2 := by
      simpa only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc] using hL
    calc _ ≤ Assn.block vInit 2 * Assn.block (vInit + 2) (outPtr - (vInit + 2)) := by gcongr
      _ = Assn.block vInit (outPtr - vInit) := by rw [← Assn.block_add]; congr 1; wr_omega
  sep_apply hrec_hdr
  have hmerge_main : Assn.block (hp + 2) (vM - (hp + 2)) *
      Assn.block vM (vInit - vM) *
      Assn.block vInit (outPtr - vInit) =
      Assn.block (hp + 2) (outPtr - (hp + 2)) := by
    have hvInit_ge : vM ≤ vInit := by wr_omega
    rw [block_merge_two (hp + 2) (vM - (hp + 2)) (vInit - vM) vM (by wr_omega),
      block_merge_two (hp + 2) _ (outPtr - vInit) vInit (by wr_omega)]
    congr 1; wr_omega
  sep_apply hmerge_main
  have hfree_fin : Assn.free vRec (bRecM - bRec + remAfterRec + remFree) =
      Assn.free vRec remFree * Assn.free (vRec + remFree) (bRecM - bRec + remAfterRec) := by
    rw [show bRecM - bRec + remAfterRec + remFree = remFree + (bRecM - bRec + remAfterRec) by
      wr_omega, free_split]
  sep_apply hfree_fin
  sep_step -- mem[hp] := outPtr
  sep_step -- mem[hp + 1] := outLen
  sep_step -- return vRec
  · have hcr_nat : bM + (30 * (3 * B - 2) + 30) + bInit + bRec + 200 ≤ bud := by
      dsimp only [bud, fillMainBud]; wr_omega
    have hcr_int : (bM : ℤ) + ((30 * (3 * B - 2) + 30 : ℕ) : ℤ) + (bInit : ℤ) + (bRec : ℤ) + 200 ≤
        (bud : ℤ) := by exact_mod_cast hcr_nat
    wr_linarith
  · dsimp only [bud, fillMainBud] at *; wr_omega
  · obtain ⟨Zl, R', hout_eq, hZl_nd, hZl_card, hZl_ok, hR', hb', hd', hdisj'⟩ := hAnsRec
    have hT_eq : fillOrderBound m p B = 2 * (m p B) ^ (3 * B - 2) := rfl
    have h2pow_le : 2 ^ (3 * B - 2) ≤ fillOrderBound m p B := by
      have : 2 ^ (3 * B - 2) ≤ (m p B) ^ (3 * B - 2) := Nat.pow_le_pow_left (by wr_omega) _
      wr_omega
    have hdepth_le : 36 * ((m p B) ^ (3 * B - 2) / 32) - 32 ≤ fillOrderBound m p B := by wr_omega
    exact ⟨Zl, R', hout_eq, hZl_nd, le_trans hZl_card (by wr_omega), hZl_ok, hR',
      le_trans hb' h2pow_le, fun c hc h4 T hT => le_trans (hd' c hc h4 T hT) hdepth_le, hdisj'⟩

/-! ## 6. Main Word-RAM theorem for Lemma 10.2 (`lem:classify-disk`) -/

/-- **Main Word-RAM theorem for Lemma 10.2 (`lem:classify-disk`, Section 10):**
Assuming `RootedMinorContract` (Lemma 14.1), `CylinderContract` (Lemma 8.1), and
`DiskSplitContract` (Lemma 10.8), there exist:
* a computable order bound `T_ord = fillOrderBound m` (`2 * m(p, B) ^ (3 * B - 2)`),
* an `AlmostLinear` time/space budget `T_run : ℕ × ℕ → ℕ → ℕ` (`O_{p,B}((s + 2)^{1 + o(1)})`),
* a computable threshold `θ : ℕ × ℕ → ℕ` beyond which `T_run (p, B) s ≤ (s + 2) ^ 3`, and
* **one deterministic linkable `Module String` `mod`** (`mod.NoRand ∧ mod.names.Nodup`, independent
  of `(p, B)`) with entry `"fill.main"`,
such that in every program placing `mod` and at every word size `w` with `6 < 2 ^ w`,
`"fill.main"` meets `fillMainSpec` and produces an encoded deleted disk rendition `(Zlist, R')` of
order at most `T_ord p B` with pairwise disjoint closed vortex disks. -/
theorem lemma102_contract (hRM : RootedMinorContract) (hCyl : CylinderContract)
    (hSplitH : DiskSplitHyp) (hSplit : DiskSplitContract hSplitH) :
    ∃ (T_m : ℕ × ℕ → ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ) (T_cyl : ℕ → ℕ → ℕ)
      (T_init T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ)
      (θ : ℕ × ℕ → ℕ) (mod : Module String),
      Computable₂ (fillOrderBound hSplitH.m) ∧
      AlmostLinear (fillMainBud hSplitH.m T_m T_RM T_cyl T_init T_prep T_split T_paste) ∧
      Computable θ ∧
      (∀ pb s, θ pb ≤ s →
        fillMainBud hSplitH.m T_m T_RM T_cyl T_init T_prep T_split T_paste pb s ≤ (s + 2) ^ 3) ∧
      mod.NoRand ∧ mod.names.Nodup ∧
      "fill.main" ∈ mod.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), 6 < 2 ^ w → mod.Placed p idx →
        Meets w p (idx "fill.main")
          (fillMainSpec w hSplitH.m T_m T_RM T_cyl T_init T_prep T_split T_paste
            (bankedRootRep hSplitH.m)) := by
  obtain ⟨T_RM, _, l104Mod, h104_al, _, _, hl104_nr, hl104_nd, _, _, _, hl104_meets⟩ :=
    lemma104_contract hRM
  obtain ⟨T_cyl, _, _, _, _, _, hcyl_al, _, _, _, _, cylMod, cylEntry, _,
    hcyl_nr, hcyl_nd, _, _, hcyl_meets⟩ := hCyl
  obtain ⟨T_m, T_init, T_prep, T_split3, T_paste, _, GlueRep,
    hTm_comp, hInit_lin, hPrep_lin, ⟨c3, hc3, hc3_le⟩, hPaste_lin,
    splitMod, mEntry, initEntry, prepEntry, splitEntry, pasteEntry,
    hsp_nr, hsp_nd, _, _, _, _, _, hsp_meets⟩ := hSplit
  have hm_comp := hSplitH.hm_comp
  have hm_ge := hSplitH.hm_ge
  have hm_div32 := hSplitH.hm_div32
  -- The cost of `splitEntry` at any node, where `x = m ^ (rem - 1) ≤ m ^ (3B - 2)`.
  let T_split : ℕ × ℕ → ℕ → ℕ := fun pb s => splitNodeConst hSplitH.m c3 pb * (s + 1)
  have hT3 : ∀ p B rem s, 5 ≤ p → 2 ≤ B → 2 ≤ rem → rem ≤ 3 * B - 2 →
      T_split3 (p, B, (hSplitH.m p B) ^ (rem - 1)) s ≤ T_split (p, B) s := by
    intro p B rem s hp hB _ hrem
    have hm1 : 1 ≤ hSplitH.m p B := le_trans (by wr_omega) (le_trans (le_max_left _ _) (hm_ge p B hp hB))
    have hx : (hSplitH.m p B) ^ (rem - 1) ≤ (hSplitH.m p B) ^ (3 * B - 2) :=
      Nat.pow_le_pow_right hm1 (by wr_omega)
    exact le_trans (hc3_le _ s) (Nat.mul_le_mul_right _ (le_splitNodeConst hx))
  have hMain_al := almostLinear_fillMainBud hm_comp hTm_comp h104_al hcyl_al
    hInit_lin hPrep_lin.almostLinear
    ⟨_, computable_splitNodeConst hm_comp hc3, fun _ _ => le_rfl⟩ hPaste_lin
  obtain ⟨θ, hθ_comp, hθ_bound⟩ := hMain_al.exists_threshold
  let mod := lemma102CombinedMod l104Mod cylMod splitMod "crop.lemma104Main" cylEntry
    mEntry initEntry prepEntry splitEntry pasteEntry
  refine ⟨T_m, T_RM, T_cyl, T_init, T_prep, T_split, T_paste, θ, mod,
    fillOrderBound_computable hm_comp, hMain_al, hθ_comp, hθ_bound,
    lemma102CombinedMod_noRand hl104_nr hcyl_nr hsp_nr _ _ _ _ _ _ _,
    lemma102CombinedMod_names_nodup hl104_nd hcyl_nd hsp_nd _ _ _ _ _ _ _,
    ?_, ?_⟩
  · simp [mod, lemma102CombinedMod, Module.names, linkProcs, renameModule, fillAlgoMod]
  · intro w p idx hw6 hpl
    have hsub : ∀ mod' ∈ [renameModule ("l104." ++ ·) l104Mod,
        renameModule ("cyl." ++ ·) cylMod,
        renameModule ("spl." ++ ·) splitMod,
        fillAlgoMod ("spl." ++ mEntry) ("spl." ++ initEntry) ("spl." ++ prepEntry)
          ("l104." ++ "crop.lemma104Main") ("cyl." ++ cylEntry)
          ("spl." ++ splitEntry) ("spl." ++ pasteEntry)], mod'.Placed p idx := by
      intro mod' hm' n b hq
      exact hpl n b (List.mem_flatMap.mpr ⟨mod', hm', hq⟩)
    have hpl_104 := placed_of_renameModule (hsub (renameModule ("l104." ++ ·) l104Mod) (by simp))
    have hpl_cyl := placed_of_renameModule (hsub (renameModule ("cyl." ++ ·) cylMod) (by simp))
    have hpl_sp := placed_of_renameModule (hsub (renameModule ("spl." ++ ·) splitMod) (by simp))
    have hpl_fill := hsub (fillAlgoMod ("spl." ++ mEntry) ("spl." ++ initEntry) ("spl." ++ prepEntry)
      ("l104." ++ "crop.lemma104Main") ("cyl." ++ cylEntry)
      ("spl." ++ splitEntry) ("spl." ++ pasteEntry)) (by simp)
    have h104_m := (hl104_meets w p (idx ∘ ("l104." ++ ·)) hw6 hpl_104).2.2
    have hcyl_m := (hcyl_meets w p (idx ∘ ("cyl." ++ ·)) hpl_cyl).1
    obtain ⟨hm_m, hinit_m, hprep_m, hsplit_m, hpaste_m⟩ :=
      hsp_meets w p (idx ∘ ("spl." ++ ·)) hw6 hpl_sp
    have hpow_proc : p.procs[idx "fill.powNat"]? = some (powNat (idx "fill.powNat")) :=
      hpl_fill "fill.powNat" (fun idx => powNat (idx "fill.powNat")) (by first | mem_step | simp [fillAlgoMod])
    have hrun104_proc : p.procs[idx "fill.runL104"]? = some (runL104 (idx ("l104." ++ "crop.lemma104Main"))) :=
      hpl_fill "fill.runL104" (fun idx => runL104 (idx ("l104." ++ "crop.lemma104Main"))) (by first | mem_step | simp [fillAlgoMod])
    have hpt_proc : p.procs[idx "fill.prepTest"]? =
        some (fillPrepTest (idx ("spl." ++ prepEntry)) (idx "fill.runL104")) :=
      hpl_fill "fill.prepTest" (fun idx => fillPrepTest (idx ("spl." ++ prepEntry)) (idx "fill.runL104"))
        (by first | mem_step | simp [fillAlgoMod])
    have hmiss_proc : p.procs[idx "fill.miss"]? = some (fillMiss (idx ("cyl." ++ cylEntry))) :=
      hpl_fill "fill.miss" (fun idx => fillMiss (idx ("cyl." ++ cylEntry))) (by first | mem_step | simp [fillAlgoMod])
    have hpasteW_proc : p.procs[idx "fill.paste"]? = some (fillPaste (idx ("spl." ++ pasteEntry))) :=
      hpl_fill "fill.paste" (fun idx => fillPaste (idx ("spl." ++ pasteEntry))) (by first | mem_step | simp [fillAlgoMod])
    have hc2p_proc : p.procs[idx "fill.c2p"]? =
        some (fillChild2Paste (idx "fill.rec") (idx "fill.paste")) :=
      hpl_fill "fill.c2p" (fun idx => fillChild2Paste (idx "fill.rec") (idx "fill.paste")) (by first | mem_step | simp [fillAlgoMod])
    have hhit_proc : p.procs[idx "fill.hit"]? =
        some (fillHit (idx "fill.rec") (idx ("spl." ++ splitEntry)) (idx "fill.c2p")) :=
      hpl_fill "fill.hit" (fun idx => fillHit (idx "fill.rec") (idx ("spl." ++ splitEntry))
        (idx "fill.c2p")) (by first | mem_step | simp [fillAlgoMod])
    have hrec_proc : p.procs[idx "fill.rec"]? =
        some (fillRec (idx "fill.prepTest") (idx "fill.miss") (idx "fill.hit")) :=
      hpl_fill "fill.rec" (fun idx => fillRec (idx "fill.prepTest")
          (idx "fill.miss") (idx "fill.hit")) (by first | mem_step | simp [fillAlgoMod])
    have hmain_proc : p.procs[idx "fill.main"]? =
        some (fillMain (idx "fill.powNat") (idx ("spl." ++ mEntry))
          (idx ("spl." ++ initEntry)) (idx "fill.rec")) :=
      hpl_fill "fill.main" (fun idx => fillMain (idx "fill.powNat") (idx ("spl." ++ mEntry))
          (idx ("spl." ++ initEntry)) (idx "fill.rec")) (by first | mem_step | simp [fillAlgoMod])
    have hpow_m := powNat_meets (w := w) hpow_proc
    have hrec_m := fillRec_meets hm_ge hm_div32 hrec_proc hrun104_proc hpt_proc hmiss_proc
      hpasteW_proc hc2p_proc hhit_proc hprep_m h104_m hcyl_m hT3
      (splitOutSpec_of_entry (fun p B hp hB => le_trans (le_max_left _ _) (hm_ge p B hp hB))
        hsplit_m) hpaste_m
    exact fillMain_meets hm_ge hmain_proc hpow_m hm_m hinit_m hrec_m

end

end MinorDecomp

module

public import MinorDecomp.Nest.L108OutMath
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM helper builders for the output of `splitEntry`

This file defines and verifies the linear-time Word-RAM building blocks used by `L108Out.lean`:

* `l108OutMatchRange` (`l108OutMatchRange_meets`): scans a list of distinct words `G` and records,
  for every `j < cnt`, the unique index `k < G.length` with `G[k] = lo + j`. Used four times to
  build `dr.kmap opL` and `dr.kmap opR` in `O(nG o)` time.
* `l108OutMarkList` (`l108OutMarkList_meets`): marks every vertex of `Z₂l` in the mask array
  initialized from `setMask n d.Z`.
* `l108OutCollectMask` (`l108OutCollectMask_meets`): scans the combined mask `0 .. n - 1` and
  collects `l108OutZl n d.Z Z₂l`.
* `l108OutFindHole` (`l108OutFindHole_meets`): locates the offset of cell `h` in `R.encode`.
* `l108OutCopyOrdCells` (`l108OutCopyOrdCells_meets`): copies all cells of `R.encode` except `h0`
  and `h1` verbatim in order (`l108OutOrdCellsOf`).
* `l108OutWriteOuterCell` (`l108OutWriteOuterCell_meets`): writes
  `(l108OuterCell sites outerF).encode`.
* `l108OutWriteHoleCell` (`l108OutWriteHoleCell_meets`): writes
  `Cell.encode ⟨c.ports, vl, el, c.face⟩`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## Matching a consecutive range in a list of distinct values -/

/-- Scan `G` at `gapP` (length `nG`); whenever `lo ≤ mem[gapP + k] < lo + cnt`, write `k` at
`dst + (mem[gapP + k] - lo)`. -/
wram_def l108OutMatchRange (gapP, nG, lo, cnt, dst) {
  hi := lo + cnt
  for k in 0 .. nG {
    v := mem[gapP + k]
    if v < lo {
      d := 0
    } else {
      if v < hi {
        d := v - lo
        mem[dst + d] := k
      }
    }
  }
  return 0
}

/-- Logical index for `l108OutMatchRange`: a list `G` of distinct words, a target range
`[lo, lo + cnt)`, and the index map `tgt : Fin cnt → Fin G.length` hitting `lo + j`. -/
structure L108OutMatchIdx where
  G : List ℕ
  lo : ℕ
  cnt : ℕ
  tgt : Fin cnt → Fin G.length

/-- Specification of `l108OutMatchRange`. -/
def l108OutMatchRangeSpec (w : ℕ) : Spec L108OutMatchIdx where
  pre := fun I args => ⨆ (gapP : ℕ) (dst : ℕ),
    ⌜args = [gapP, I.G.length, I.lo, I.cnt, dst] ∧ 1 < 2 ^ w ∧
      gapP + I.G.length < 2 ^ w ∧ dst + I.cnt < 2 ^ w ∧ I.lo + I.cnt < 2 ^ w ∧
      (∀ j : Fin I.cnt, I.G[(I.tgt j).1]'(I.tgt j).2 = I.lo + j.1) ∧
      (∀ k₁ k₂ : Fin I.G.length, I.G[k₁.1]'k₁.2 = I.G[k₂.1]'k₂.2 → k₁ = k₂)⌝ *
    Assn.list gapP I.G * Assn.free dst I.cnt
  post := fun I args v => ⨆ (gapP : ℕ) (dst : ℕ),
    ⌜args = [gapP, I.G.length, I.lo, I.cnt, dst] ∧ v = 0⌝ *
    Assn.list gapP I.G * Assn.list dst (List.ofFn (fun j : Fin I.cnt => (I.tgt j).1))

/-- Partial output of `l108OutMatchRange` after scanning the first `k` entries of `G`. -/
private def l108OutMatchArr (I : L108OutMatchIdx) (k : ℕ) : List ℕ :=
  List.ofFn (fun j : Fin I.cnt => if (I.tgt j).1 < k then (I.tgt j).1 else 0)

private theorem l108OutMatchArr_zero (I : L108OutMatchIdx) :
    l108OutMatchArr I 0 = List.replicate I.cnt 0 := by
  apply List.ext_getElem <;> simp [l108OutMatchArr]

private theorem l108OutMatchArr_end (I : L108OutMatchIdx) :
    l108OutMatchArr I I.G.length = List.ofFn (fun j : Fin I.cnt => (I.tgt j).1) := by
  apply List.ext_getElem
  · simp [l108OutMatchArr]
  · intro j h1 h2
    simp only [l108OutMatchArr, List.getElem_ofFn,
      (I.tgt ⟨j, by simpa [l108OutMatchArr] using h1⟩).2, ↓reduceIte]

private theorem l108OutMatchArr_unchanged (I : L108OutMatchIdx) {k : ℕ}
    (hmiss : ∀ j : Fin I.cnt, (I.tgt j).1 ≠ k) :
    l108OutMatchArr I k = l108OutMatchArr I (k + 1) := by
  apply List.ext_getElem
  · simp [l108OutMatchArr]
  · intro j h1 h2
    simp only [l108OutMatchArr, List.getElem_ofFn]
    have hne := hmiss ⟨j, by simpa [l108OutMatchArr] using h1⟩
    by_cases hlt : (I.tgt ⟨j, by simpa [l108OutMatchArr] using h1⟩).1 < k
    · have hlt2 : (I.tgt ⟨j, by simpa [l108OutMatchArr] using h1⟩).1 < k + 1 := by wr_omega
      simp only [hlt, hlt2, ↓reduceIte]
    · have hlt2 : ¬ (I.tgt ⟨j, by simpa [l108OutMatchArr] using h1⟩).1 < k + 1 := by wr_omega
      simp only [hlt, hlt2, ↓reduceIte]

private theorem l108OutMatchArr_hit (I : L108OutMatchIdx) {k d : ℕ}
    (hd : d < I.cnt) (heq : (I.tgt ⟨d, hd⟩).1 = k)
    (huniq : ∀ j : Fin I.cnt, (I.tgt j).1 = k → j.1 = d) :
    (l108OutMatchArr I k).set d k = l108OutMatchArr I (k + 1) := by
  apply List.ext_getElem
  · simp [l108OutMatchArr]
  · intro j h1 h2
    have hj : j < I.cnt := by simpa [l108OutMatchArr] using h2
    by_cases hjd : j = d
    · subst hjd
      rw [List.getElem_set_self]
      simp only [l108OutMatchArr, List.getElem_ofFn, heq, Nat.lt_succ_self, ↓reduceIte]
    · rw [List.getElem_set_ne (Ne.symm hjd)]
      simp only [l108OutMatchArr, List.getElem_ofFn]
      have hne : (I.tgt ⟨j, hj⟩).1 ≠ k := fun h => hjd (huniq ⟨j, hj⟩ h)
      by_cases hlt : (I.tgt ⟨j, hj⟩).1 < k
      · have hlt2 : (I.tgt ⟨j, hj⟩).1 < k + 1 := by wr_omega
        simp only [hlt, hlt2, ↓reduceIte]
      · have hlt2 : ¬ (I.tgt ⟨j, hj⟩).1 < k + 1 := by wr_omega
        simp only [hlt, hlt2, ↓reduceIte]

/-- `l108OutMatchRange` meets `l108OutMatchRangeSpec` in time `65 * I.G.length + 30`. -/
theorem l108OutMatchRange_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l108OutMatchRange) :
    Meets w p f ((l108OutMatchRangeSpec w).withCost fun I _ => 65 * I.G.length + 30) := by
  sep_enter I with hw hgap hdst hlo hhit hinj
  sep_apply (show Assn.free dst I.cnt = Assn.list dst (l108OutMatchArr I 0) by
    rw [l108OutMatchArr_zero, Assn.free])
  sep_step
  sep_for (fun k (st : ℕ × ℕ) =>
      ⟨[gapP, I.G.length, I.lo, I.cnt, dst, I.lo + I.cnt, k, st.1, st.2],
        k ≤ I.G.length, 50 * (I.G.length - k) + 2,
        [Assn.list gapP I.G, Assn.list dst (l108OutMatchArr I k)]⟩)
    with ⟨v0, d0⟩
  · have harrLen : (l108OutMatchArr I k).length = I.cnt := by simp [l108OutMatchArr]
    sep_step
    sep_step
    · have hmiss : ∀ j : Fin I.cnt, (I.tgt j).1 ≠ k := by
        intro j hjk
        have h1 := hhit j
        simp only [hjk] at h1
        wr_omega
      rw [l108OutMatchArr_unchanged I hmiss]
      sep_step
    · sep_step
      · have hdlt : I.G[k]'(by wr_omega) - I.lo < I.cnt := by wr_omega
        have heq : (I.tgt ⟨I.G[k]'(by wr_omega) - I.lo, hdlt⟩).1 = k := by
          have h1 := hhit ⟨I.G[k]'(by wr_omega) - I.lo, hdlt⟩
          dsimp only [] at h1
          have h2 : I.G[(I.tgt ⟨I.G[k]'(by wr_omega) - I.lo, hdlt⟩).1]'(I.tgt _).2 =
              I.G[k]'(by wr_omega) := by wr_omega
          exact congrArg Fin.val (hinj _ ⟨k, by wr_omega⟩ h2)
        have huniq : ∀ j : Fin I.cnt, (I.tgt j).1 = k → j.1 = I.G[k]'(by wr_omega) - I.lo := by
          intro j hjk
          have h1 := hhit j
          simp only [hjk] at h1
          wr_omega
        sep_step
        obtain rfl : d = I.G[k]'(by wr_omega) - I.lo := by rw [hd, hv]
        sep_step
        rw [l108OutMatchArr_hit I hdlt heq huniq]
      · have hmiss : ∀ j : Fin I.cnt, (I.tgt j).1 ≠ k := by
          intro j hjk
          have h1 := hhit j
          have h2 := j.2
          simp only [hjk] at h1
          wr_omega
        rw [l108OutMatchArr_unchanged I hmiss]
        sep_step
  · rw [l108OutMatchArr_end I]
    sep_step

/-! ## Building the deletion list `l108OutZl` -/

/-- Mark every vertex in `srcP[0 .. len - 1]` with `1` in the mask array at `mskP`. -/
wram_def l108OutMarkList (srcP, len, mskP) {
  for k in 0 .. len {
    v := mem[srcP + k]
    mem[mskP + v] := 1
  }
  return 0
}

/-- Specification of `l108OutMarkList`. -/
def l108OutMarkListSpec (w : ℕ) : Spec (ℕ × Finset ℕ × List ℕ) where
  pre := fun ⟨n, Z₁, Z₂l⟩ args => ⨆ (srcP : ℕ) (mskP : ℕ),
    ⌜args = [srcP, Z₂l.length, mskP] ∧ 1 < 2 ^ w ∧
      srcP + Z₂l.length < 2 ^ w ∧ mskP + n < 2 ^ w ∧
      (∀ z ∈ Z₂l, z < n)⌝ *
    Assn.list srcP Z₂l * Assn.list mskP (setMask n (Z₁ : Set ℕ))
  post := fun ⟨n, Z₁, Z₂l⟩ args v => ⨆ (srcP : ℕ) (mskP : ℕ),
    ⌜args = [srcP, Z₂l.length, mskP] ∧ v = 0⌝ *
    Assn.list srcP Z₂l * Assn.list mskP (l108OutMask n Z₁ Z₂l)

/-- `l108OutMarkList` meets `l108OutMarkListSpec` in time `50 * Z₂l.length + 25`. -/
theorem l108OutMarkList_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l108OutMarkList) :
    Meets w p f ((l108OutMarkListSpec w).withCost fun ⟨_, _, Z₂l⟩ _ => 50 * Z₂l.length + 25) := by
  sep_enter ⟨n, Z₁, Z₂l⟩ with hw hsrc hmsk hlt
  sep_apply (show Assn.list mskP (setMask n (Z₁ : Set ℕ)) =
      Assn.list mskP (l108OutMask n Z₁ (Z₂l.take 0)) by rw [List.take_zero, l108OutMask_zero])
  sep_for (fun k (v0 : ℕ) =>
      ⟨[srcP, Z₂l.length, mskP, k, v0],
        k ≤ Z₂l.length, 35 * (Z₂l.length - k) + 2,
        [Assn.list srcP Z₂l, Assn.list mskP (l108OutMask n Z₁ (Z₂l.take k))]⟩)
    with v0
  · have hvlt : Z₂l[k]'hhi < n := hlt _ (List.getElem_mem hhi)
    have hmlen : (l108OutMask n Z₁ (Z₂l.take k)).length = n := l108OutMask_length n Z₁ _
    sep_step
    sep_step
    rw [l108OutMask_set_step hhi hvlt]
  · rw [List.take_length]
    sep_step

/-- Scan a 0/1 mask of length `n` at `mskP` and write all indices `v < n` with `mem[mskP + v] == 1`
consecutively into `dst`, returning the count written. -/
wram_def l108OutCollectMask (mskP, n, dst) {
  cnt := 0
  for v in 0 .. n {
    b := mem[mskP + v]
    if b == 1 {
      mem[dst + cnt] := v
      cnt := cnt + 1
    }
  }
  return cnt
}

/-- Specification of `l108OutCollectMask`. -/
def l108OutCollectMaskSpec (w : ℕ) : Spec (ℕ × Finset ℕ × List ℕ) where
  pre := fun ⟨n, Z₁, Z₂l⟩ args => ⨆ (mskP : ℕ) (dst : ℕ),
    ⌜args = [mskP, n, dst] ∧ 1 < 2 ^ w ∧
      mskP + n < 2 ^ w ∧ dst + (l108OutZl n Z₁ Z₂l).length < 2 ^ w⌝ *
    Assn.list mskP (l108OutMask n Z₁ Z₂l) * Assn.free dst (l108OutZl n Z₁ Z₂l).length
  post := fun ⟨n, Z₁, Z₂l⟩ args v => ⨆ (mskP : ℕ) (dst : ℕ),
    ⌜args = [mskP, n, dst] ∧ v = (l108OutZl n Z₁ Z₂l).length⌝ *
    Assn.list mskP (l108OutMask n Z₁ Z₂l) * Assn.list dst (l108OutZl n Z₁ Z₂l)

private theorem l108OutZl_succ (k : ℕ) (Z₁ : Finset ℕ) (Z₂l : List ℕ) :
    l108OutZl (k + 1) Z₁ Z₂l =
      if k ∈ Z₁ ∨ k ∈ Z₂l then l108OutZl k Z₁ Z₂l ++ [k] else l108OutZl k Z₁ Z₂l := by
  unfold l108OutZl
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : k ∈ Z₁ ∨ k ∈ Z₂l
  · simp [h]
  · simp [h]

private theorem l108OutZl_mono_len {k n : ℕ} (hk : k ≤ n) (Z₁ : Finset ℕ) (Z₂l : List ℕ) :
    (l108OutZl k Z₁ Z₂l).length ≤ (l108OutZl n Z₁ Z₂l).length := by
  induction hk with
  | refl => exact le_rfl
  | @step m hm ih =>
    rw [l108OutZl_succ]
    split_ifs
    · simp; wr_omega
    · exact ih

/-- `l108OutCollectMask` meets `l108OutCollectMaskSpec` in time `60 * n + 25`. -/
theorem l108OutCollectMask_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l108OutCollectMask) :
    Meets w p f ((l108OutCollectMaskSpec w).withCost fun ⟨n, _, _⟩ _ => 60 * n + 25) := by
  sep_enter ⟨n, Z₁, Z₂l⟩ with hw hmsk hdst
  let total := (l108OutZl n Z₁ Z₂l).length
  sep_apply (show Assn.free dst total =
      Assn.list dst (l108OutZl 0 Z₁ Z₂l) *
        Assn.free (dst + (l108OutZl 0 Z₁ Z₂l).length) (total - (l108OutZl 0 Z₁ Z₂l).length) by
    simp [l108OutZl])
  sep_step
  sep_for (fun v (b0 : ℕ) =>
      ⟨[mskP, n, dst, (l108OutZl v Z₁ Z₂l).length, v, b0],
        v ≤ n, 45 * (n - v) + 2,
        [Assn.list mskP (l108OutMask n Z₁ Z₂l),
          Assn.list dst (l108OutZl v Z₁ Z₂l),
          Assn.free (dst + (l108OutZl v Z₁ Z₂l).length) (total - (l108OutZl v Z₁ Z₂l).length)]⟩)
    with b0
  · have hmlen : (l108OutMask n Z₁ Z₂l).length = n := l108OutMask_length n Z₁ Z₂l
    have hmelem : (l108OutMask n Z₁ Z₂l)[v]'(by wr_omega) = if v ∈ Z₁ ∨ v ∈ Z₂l then 1 else 0 :=
      l108OutMask_getElem hhi
    have hle1 := l108OutZl_mono_len (show v + 1 ≤ n by wr_omega) Z₁ Z₂l
    have hsucc := l108OutZl_succ v Z₁ Z₂l
    sep_step
    sep_step
    · have hvmem : v ∈ Z₁ ∨ v ∈ Z₂l := by
        by_contra hnot
        simp only [hmelem, hnot, ↓reduceIte] at *
        wr_omega
      have hZsucc : l108OutZl (v + 1) Z₁ Z₂l = l108OutZl v Z₁ Z₂l ++ [v] := by
        simp only [hsucc, hvmem, ↓reduceIte]
      have hlenSucc : (l108OutZl (v + 1) Z₁ Z₂l).length = (l108OutZl v Z₁ Z₂l).length + 1 := by
        rw [hZsucc]; simp
      sep_apply (show Assn.free (dst + (l108OutZl v Z₁ Z₂l).length)
            (total - (l108OutZl v Z₁ Z₂l).length) =
          (dst + (l108OutZl v Z₁ Z₂l).length ↦ 0) *
            Assn.free (dst + (l108OutZl (v + 1) Z₁ Z₂l).length)
              (total - (l108OutZl (v + 1) Z₁ Z₂l).length) by
        rw [show total - (l108OutZl v Z₁ Z₂l).length =
            1 + (total - (l108OutZl (v + 1) Z₁ Z₂l).length) by wr_omega,
          Assn.free_add', show Assn.free (dst + (l108OutZl v Z₁ Z₂l).length) 1 =
            (dst + (l108OutZl v Z₁ Z₂l).length ↦ 0) by simp [Assn.free], hlenSucc, Nat.add_assoc])
      sep_step
      sep_apply (show Assn.list dst (l108OutZl v Z₁ Z₂l) *
            (dst + (l108OutZl v Z₁ Z₂l).length ↦ v) =
          Assn.list dst (l108OutZl (v + 1) Z₁ Z₂l) by
        rw [hZsucc, Assn.list_append, Assn.list_singleton])
      sep_step
    · have hnot : ¬ (v ∈ Z₁ ∨ v ∈ Z₂l) := by
        intro hmem
        simp only [hmelem, hmem, ↓reduceIte] at *
        wr_omega
      have hZsucc : l108OutZl (v + 1) Z₁ Z₂l = l108OutZl v Z₁ Z₂l := by
        simp only [hsucc, hnot, ↓reduceIte]
      rw [← hZsucc]
      sep_step
  · rw [show total - (l108OutZl n Z₁ Z₂l).length = 0 from Nat.sub_self _, Assn.free_zero]
    sep_step

/-! ## Locating and copying cells in `Rendition.encode` -/

/-- Find the word offset of cell `h` inside `R.encode` starting from `startOff = 3 + 4 * R.map.F`. -/
wram_def l108OutFindHole (bP, startOff, h) {
  off := startOff
  for k in 0 .. h {
    pL := mem[bP + off]
    vL := mem[bP + off + 1 + pL]
    eL := mem[bP + off + 2 + pL + vL]
    off := off + 4 + pL + vL + eL
  }
  return off
}

/-- Specification of `l108OutFindHole`. -/
def l108OutFindHoleSpec (w : ℕ) : Spec (Rendition × ℕ) where
  pre := fun ⟨R, h⟩ args => ⨆ (bP : ℕ),
    ⌜args = [bP, 3 + 4 * R.map.F, h] ∧ 1 < 2 ^ w ∧
      h < R.cells.length ∧ bP + R.encode.length < 2 ^ w⌝ *
    Assn.list bP R.encode
  post := fun ⟨R, h⟩ args v => ⨆ (bP : ℕ),
    ⌜args = [bP, 3 + 4 * R.map.F, h] ∧ v = 3 + 4 * R.map.F + l108OutCellOff R.cells h⌝ *
    Assn.list bP R.encode

/-- `l108OutFindHole` meets `l108OutFindHoleSpec` in time `70 * h + 25`. -/
theorem l108OutFindHole_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l108OutFindHole) :
    Meets w p f ((l108OutFindHoleSpec w).withCost fun ⟨_, h⟩ _ => 70 * h + 25) := by
  sep_enter ⟨R, h⟩ with hw hlt hbP
  sep_step
  have hco0 : l108OutCellOff R.cells 0 = 0 := by simp [l108OutCellOff]
  sep_for (fun k (st : ℕ × ℕ × ℕ) =>
      ⟨[bP, 3 + 4 * R.map.F, h, 3 + 4 * R.map.F + l108OutCellOff R.cells k, k, st.1, st.2.1, st.2.2],
        k ≤ h, 55 * (h - k) + 2,
        [Assn.list bP R.encode]⟩)
    with ⟨pL0, vL0, eL0⟩
  · have hkR : k < R.cells.length := by wr_omega
    have hfields := l108Out_rend_cell_fields R hkR
    have hclen := l108Out_cell_encode_length (R.cells[k]'hkR)
    have hsucc := l108OutCellOff_succ R.cells hkR
    dsimp only [] at hfields
    sep_step
    obtain rfl : pL = (R.cells[k]'hkR).ports.length := by
      rw [hpL]; exact hfields.2.1
    sep_step
    obtain rfl : vL = (R.cells[k]'hkR).verts.length := by
      rw [hvL]; convert hfields.2.2.2.1 using 2; wr_omega
    sep_step
    obtain rfl : eL = (R.cells[k]'hkR).edges.length := by
      rw [heL]; convert hfields.2.2.2.2.1 using 2; wr_omega
    sep_step
  · sep_step

/-- Copy all cells `k < nc` of `R.encode` (starting at `startOff`) with `k ≠ h0` and `k ≠ h1`
verbatim into `dst`, returning the total words written. -/
wram_def l108OutCopyOrdCells (copyP : ℕ) (bP, startOff, nc, h0, h1, dst) {
  off := startOff
  cur := 0
  for k in 0 .. nc {
    pL := mem[bP + off]
    vL := mem[bP + off + 1 + pL]
    eL := mem[bP + off + 2 + pL + vL]
    cL := 4 + pL + vL + eL
    if k == h0 {
      off := off + cL
    } else {
      if k == h1 {
        off := off + cL
      } else {
        z := copyP(bP, off, dst + cur, 0, cL)
        cur := cur + cL
        off := off + cL
      }
    }
  }
  return cur
}

/-- Specification of `l108OutCopyOrdCells`. -/
def l108OutCopyOrdCellsSpec (w : ℕ) : Spec (Rendition × ℕ × ℕ) where
  pre := fun ⟨R, h0, h1⟩ args => ⨆ (bP : ℕ) (dst : ℕ),
    let ordFlat := (l108OutOrdCellsOf R.cells h0 h1).flatMap Cell.encode
    ⌜args = [bP, 3 + 4 * R.map.F, R.cells.length, h0, h1, dst] ∧ 1 < 2 ^ w ∧
      bP + R.encode.length < 2 ^ w ∧ dst + ordFlat.length < 2 ^ w⌝ *
    Assn.list bP R.encode * Assn.free dst ordFlat.length
  post := fun ⟨R, h0, h1⟩ args v => ⨆ (bP : ℕ) (dst : ℕ),
    let ordFlat := (l108OutOrdCellsOf R.cells h0 h1).flatMap Cell.encode
    ⌜args = [bP, 3 + 4 * R.map.F, R.cells.length, h0, h1, dst] ∧ v = ordFlat.length⌝ *
    Assn.list bP R.encode * Assn.list dst ordFlat

/-- Prefix of `l108OutOrdCellsOf R.cells h0 h1` from indices `< k`. -/
private def l108OutOrdPref (cells : List Cell) (h0 h1 k : ℕ) : List ℕ :=
  (((List.range k).filter (fun i => decide (i ≠ h0 ∧ i ≠ h1))).map
    (fun i => cells.getD i ⟨[], [], [], 0⟩)).flatMap Cell.encode

/-- Suffix of `l108OutOrdCellsOf R.cells h0 h1` from indices `k .. cells.length - 1`. -/
private def l108OutOrdSuff (cells : List Cell) (h0 h1 k : ℕ) : List ℕ :=
  (((List.range' k (cells.length - k)).filter (fun i => decide (i ≠ h0 ∧ i ≠ h1))).map
    (fun i => cells.getD i ⟨[], [], [], 0⟩)).flatMap Cell.encode

private theorem l108OutOrdPref_append_suff (cells : List Cell) (h0 h1 : ℕ) {k : ℕ}
    (hk : k ≤ cells.length) :
    l108OutOrdPref cells h0 h1 k ++ l108OutOrdSuff cells h0 h1 k =
      (l108OutOrdCellsOf cells h0 h1).flatMap Cell.encode := by
  unfold l108OutOrdPref l108OutOrdSuff l108OutOrdCellsOf
  rw [← List.flatMap_append, ← List.map_append, ← List.filter_append]
  have hr : List.range k ++ List.range' k (cells.length - k) = List.range cells.length := by
    apply List.ext_getElem
    · simp; wr_omega
    · intro i h1 h2
      by_cases hi : i < k
      · rw [List.getElem_append_left (by simp; wr_omega)]; simp
      · rw [List.getElem_append_right (by simp; wr_omega)]; simp; wr_omega
  rw [hr]

private theorem l108OutOrdPref_succ (cells : List Cell) (h0 h1 : ℕ) {k : ℕ} (hk : k < cells.length) :
    l108OutOrdPref cells h0 h1 (k + 1) =
      if k ≠ h0 ∧ k ≠ h1 then l108OutOrdPref cells h0 h1 k ++ (cells[k]'hk).encode
      else l108OutOrdPref cells h0 h1 k := by
  unfold l108OutOrdPref
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : k ≠ h0 ∧ k ≠ h1
  · rw [decide_eq_true h]
    simp [h, List.getElem?_eq_getElem hk]
  · rw [decide_eq_false h]
    simp [h]

private theorem l108OutOrdSuff_step (cells : List Cell) (h0 h1 : ℕ) {k : ℕ} (hk : k < cells.length) :
    l108OutOrdSuff cells h0 h1 k =
      if k ≠ h0 ∧ k ≠ h1 then (cells[k]'hk).encode ++ l108OutOrdSuff cells h0 h1 (k + 1)
      else l108OutOrdSuff cells h0 h1 (k + 1) := by
  unfold l108OutOrdSuff
  have hr : List.range' k (cells.length - k) = k :: List.range' (k + 1) (cells.length - (k + 1)) := by
    rw [show cells.length - k = (cells.length - (k + 1)) + 1 by wr_omega, List.range'_succ]
  rw [hr, List.filter_cons]
  by_cases h : k ≠ h0 ∧ k ≠ h1
  · rw [decide_eq_true h]
    simp [h, List.getElem?_eq_getElem hk]
  · rw [decide_eq_false h]
    simp [h]

/-- `l108OutCopyOrdCells` meets `l108OutCopyOrdCellsSpec` in time
`21 * ordFlat.length + 120 * R.cells.length + 35`. -/
theorem l108OutCopyOrdCells_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l108OutCopyOrdCells copyP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((l108OutCopyOrdCellsSpec w).withCost fun ⟨R, h0, h1⟩ _ =>
      21 * ((l108OutOrdCellsOf R.cells h0 h1).flatMap Cell.encode).length +
        120 * R.cells.length + 35) := by
  sep_enter ⟨R, h0, h1⟩ with hw hbP hdst
  let ordFlat := (l108OutOrdCellsOf R.cells h0 h1).flatMap Cell.encode
  have h0eq : l108OutOrdSuff R.cells h0 h1 0 = ordFlat := by
    have := l108OutOrdPref_append_suff R.cells h0 h1 (k := 0) (Nat.zero_le _)
    simpa [l108OutOrdPref] using this
  sep_apply (show Assn.free dst ordFlat.length =
      Assn.list dst (l108OutOrdPref R.cells h0 h1 0) *
        Assn.free (dst + (l108OutOrdPref R.cells h0 h1 0).length)
          (l108OutOrdSuff R.cells h0 h1 0).length by
    rw [h0eq]; simp [l108OutOrdPref])
  sep_step
  sep_step
  have hco0 : l108OutCellOff R.cells 0 = 0 := by simp [l108OutCellOff]
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[bP, 3 + 4 * R.map.F, R.cells.length, h0, h1, dst,
          3 + 4 * R.map.F + l108OutCellOff R.cells k,
          (l108OutOrdPref R.cells h0 h1 k).length, k,
          st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
        k ≤ R.cells.length,
        21 * (l108OutOrdSuff R.cells h0 h1 k).length + 105 * (R.cells.length - k) + 2,
        [Assn.list bP R.encode,
          Assn.list dst (l108OutOrdPref R.cells h0 h1 k),
          Assn.free (dst + (l108OutOrdPref R.cells h0 h1 k).length)
            (l108OutOrdSuff R.cells h0 h1 k).length]⟩)
    with ⟨pL0, vL0, eL0, cL0, z0⟩
  · have hfields := l108Out_rend_cell_fields R hhi
    have hclen := l108Out_cell_encode_length (R.cells[k]'hhi)
    have hsucc := l108OutCellOff_succ R.cells hhi
    have hslice := l108Out_rend_cell_slice R hhi
    have htot : (l108OutOrdPref R.cells h0 h1 k).length + (l108OutOrdSuff R.cells h0 h1 k).length =
        ordFlat.length := by
      rw [← List.length_append, l108OutOrdPref_append_suff R.cells h0 h1 (le_of_lt hhi)]
    dsimp only [] at hfields hslice
    sep_step
    obtain rfl : pL = (R.cells[k]'hhi).ports.length := by rw [hpL]; exact hfields.2.1
    sep_step
    obtain rfl : vL = (R.cells[k]'hhi).verts.length := by
      rw [hvL]; convert hfields.2.2.2.1 using 2; wr_omega
    sep_step
    obtain rfl : eL = (R.cells[k]'hhi).edges.length := by
      rw [heL]; convert hfields.2.2.2.2.1 using 2; wr_omega
    sep_step
    obtain rfl : cL = (R.cells[k]'hhi).encode.length := by rw [hcL]; wr_omega
    sep_step
    · have hnot : ¬ (k ≠ h0 ∧ k ≠ h1) := by wr_omega
      have hPeq : l108OutOrdPref R.cells h0 h1 (k + 1) = l108OutOrdPref R.cells h0 h1 k := by
        simp only [l108OutOrdPref_succ R.cells h0 h1 hhi, hnot, ↓reduceIte]
      have hSeq : l108OutOrdSuff R.cells h0 h1 k = l108OutOrdSuff R.cells h0 h1 (k + 1) := by
        simp only [l108OutOrdSuff_step R.cells h0 h1 hhi, hnot, ↓reduceIte]
      rw [hPeq, hSeq]
      sep_step
    · sep_step
      · have hnot : ¬ (k ≠ h0 ∧ k ≠ h1) := by wr_omega
        have hPeq : l108OutOrdPref R.cells h0 h1 (k + 1) = l108OutOrdPref R.cells h0 h1 k := by
          simp only [l108OutOrdPref_succ R.cells h0 h1 hhi, hnot, ↓reduceIte]
        have hSeq : l108OutOrdSuff R.cells h0 h1 k = l108OutOrdSuff R.cells h0 h1 (k + 1) := by
          simp only [l108OutOrdSuff_step R.cells h0 h1 hhi, hnot, ↓reduceIte]
        rw [hPeq, hSeq]
        sep_step
      · have hkeep : k ≠ h0 ∧ k ≠ h1 := ⟨by wr_omega, by wr_omega⟩
        have hPsucc : l108OutOrdPref R.cells h0 h1 (k + 1) =
            l108OutOrdPref R.cells h0 h1 k ++ (R.cells[k]'hhi).encode := by
          rw [l108OutOrdPref_succ R.cells h0 h1 hhi]; simp [hkeep]
        have hSsucc : l108OutOrdSuff R.cells h0 h1 k =
            (R.cells[k]'hhi).encode ++ l108OutOrdSuff R.cells h0 h1 (k + 1) := by
          rw [l108OutOrdSuff_step R.cells h0 h1 hhi]; simp [hkeep]
        have hdst' : dst + ordFlat.length < 2 ^ w := hdst
        have hSlen : (l108OutOrdSuff R.cells h0 h1 k).length =
            (R.cells[k]'hhi).encode.length + (l108OutOrdSuff R.cells h0 h1 (k + 1)).length := by
          rw [hSsucc, List.length_append]
        have hPlen : (l108OutOrdPref R.cells h0 h1 (k + 1)).length =
            (l108OutOrdPref R.cells h0 h1 k).length + (R.cells[k]'hhi).encode.length := by
          rw [hPsucc, List.length_append]
        let ce := (R.cells[k]'hhi).encode
        have hceLen : ce.length = (R.cells[k]'hhi).encode.length := rfl
        sep_apply (show Assn.free (dst + (l108OutOrdPref R.cells h0 h1 k).length)
              (l108OutOrdSuff R.cells h0 h1 k).length =
            Assn.list (dst + (l108OutOrdPref R.cells h0 h1 k).length) (List.replicate ce.length 0) *
              Assn.free (dst + (l108OutOrdPref R.cells h0 h1 (k + 1)).length)
                (l108OutOrdSuff R.cells h0 h1 (k + 1)).length by
          rw [hSsucc, List.length_append, Assn.free_add', Assn.free, hPsucc, List.length_append,
            Nat.add_assoc])
        sep_step from (R.encode, List.replicate ce.length 0,
          3 + 4 * R.map.F + l108OutCellOff R.cells k, 0, ce.length)
        have hcopied : (List.replicate ce.length 0).take 0 ++
            ((R.encode.drop (3 + 4 * R.map.F + l108OutCellOff R.cells k)).take ce.length ++
              (List.replicate ce.length 0).drop (0 + ce.length)) = ce := by
          simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate,
            Nat.sub_self, List.replicate_zero, List.append_nil]
          exact hslice
        rw [hcopied]
        sep_apply (show Assn.list dst (l108OutOrdPref R.cells h0 h1 k) *
              Assn.list (dst + (l108OutOrdPref R.cells h0 h1 k).length) ce =
            Assn.list dst (l108OutOrdPref R.cells h0 h1 (k + 1)) by
          rw [hPsucc, Assn.list_append])
        sep_step
        sep_step
  · have hendP : l108OutOrdPref R.cells h0 h1 R.cells.length = ordFlat := by
      have := l108OutOrdPref_append_suff R.cells h0 h1 (k := R.cells.length) le_rfl
      simpa [l108OutOrdSuff] using this
    have hendS : l108OutOrdSuff R.cells h0 h1 R.cells.length = [] := by
      simp [l108OutOrdSuff]
    rw [hendP, hendS, List.length_nil, Assn.free_zero]
    sep_step
  · dsimp only [ordFlat] at h0eq; rw [h0eq]; wr_omega

/-! ## Writing the outer cell and hole cells -/

/-- Write `(l108OuterCell sites outerF).encode` at `dst`, returning its length `4 + 2 * sL`. -/
wram_def l108OutWriteOuterCell (copyP : ℕ) (sitesP, sL, outerF, dst) {
  mem[dst] := sL
  z1 := copyP(sitesP, 0, dst + 1, 0, sL)
  mem[dst + 1 + sL] := sL
  z2 := copyP(sitesP, 0, dst + 2 + sL, 0, sL)
  mem[dst + 2 + sL + sL] := 0
  mem[dst + 3 + sL + sL] := outerF
  return 4 + sL + sL
}

/-- Specification of `l108OutWriteOuterCell`. -/
def l108OutWriteOuterCellSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun ⟨sites, outerF⟩ args => ⨆ (sitesP : ℕ) (dst : ℕ),
    ⌜args = [sitesP, sites.length, outerF, dst] ∧ 1 < 2 ^ w ∧
      sitesP + sites.length < 2 ^ w ∧ outerF < 2 ^ w ∧
      dst + (l108OuterCell sites outerF).encode.length < 2 ^ w⌝ *
    Assn.list sitesP sites * Assn.free dst (l108OuterCell sites outerF).encode.length
  post := fun ⟨sites, outerF⟩ args v => ⨆ (sitesP : ℕ) (dst : ℕ),
    ⌜args = [sitesP, sites.length, outerF, dst] ∧
      v = (l108OuterCell sites outerF).encode.length⌝ *
    Assn.list sitesP sites * Assn.list dst (l108OuterCell sites outerF).encode

/-- `l108OutWriteOuterCell` meets `l108OutWriteOuterCellSpec` in time `42 * sites.length + 120`. -/
theorem l108OutWriteOuterCell_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l108OutWriteOuterCell copyP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((l108OutWriteOuterCellSpec w).withCost fun ⟨sites, _⟩ _ =>
      42 * sites.length + 120) := by
  sep_enter ⟨sites, outerF⟩ with hw hsites hof hdst
  have hlen : (l108OuterCell sites outerF).encode.length = 4 + sites.length + sites.length := by
    rw [l108Out_cell_encode_length]
    simp only [l108OuterCell, List.length_nil]
    wr_omega
  have e1 : ∀ a, Assn.free a 1 = (a ↦ 0) := fun a => by simp [Assn.free]
  sep_apply (show Assn.free dst (l108OuterCell sites outerF).encode.length =
      (dst ↦ 0) * Assn.list (dst + 1) (List.replicate sites.length 0) *
      (dst + 1 + sites.length ↦ 0) *
      Assn.list (dst + 2 + sites.length) (List.replicate sites.length 0) *
      (dst + 2 + sites.length + sites.length ↦ 0) *
      (dst + 3 + sites.length + sites.length ↦ 0) by
    rw [hlen, show 4 + sites.length + sites.length =
        1 + sites.length + 1 + sites.length + 1 + 1 by wr_omega,
      Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
      e1, e1, e1, e1, Assn.free, Assn.free]
    simp only [show dst + (1 + sites.length) = dst + 1 + sites.length by wr_omega,
      show dst + (1 + sites.length + 1) = dst + 2 + sites.length by wr_omega,
      show dst + (1 + sites.length + 1 + sites.length) =
        dst + 2 + sites.length + sites.length by wr_omega,
      show dst + (1 + sites.length + 1 + sites.length + 1) =
        dst + 3 + sites.length + sites.length by wr_omega])
  sep_step
  sep_step from (sites, List.replicate sites.length 0, 0, 0, sites.length)
  rw [List.take_zero, List.nil_append, List.drop_zero, Nat.zero_add, List.drop_replicate,
    Nat.sub_self, List.replicate_zero, List.append_nil, List.take_length]
  sep_step
  sep_step from (sites, List.replicate sites.length 0, 0, 0, sites.length)
  rw [List.take_zero, List.nil_append, List.drop_zero, Nat.zero_add, List.drop_replicate,
    Nat.sub_self, List.replicate_zero, List.append_nil, List.take_length]
  sep_step
  sep_step
  sep_apply (show (dst ↦ sites.length) * Assn.list (dst + 1) sites *
      (dst + 1 + sites.length ↦ sites.length) * Assn.list (dst + 2 + sites.length) sites *
      (dst + 2 + sites.length + sites.length ↦ 0) *
      (dst + 3 + sites.length + sites.length ↦ outerF) =
      Assn.list dst (l108OuterCell sites outerF).encode by
    simp only [l108OuterCell, Cell.encode, encList, List.cons_append, List.nil_append,
      List.append_assoc, Assn.list_cons, Assn.list_append, Assn.list_nil, mul_one,
      show dst + 1 + sites.length + 1 = dst + 2 + sites.length by wr_omega,
      show dst + 2 + sites.length + sites.length + 1 =
        dst + 3 + sites.length + sites.length by wr_omega]
    ac_rfl)
  sep_step

/-- Write `Cell.encode ⟨c.ports, vl, el, c.face⟩` at `dst`, reading `c.ports` and `c.face` from
cell `h` of `R.encode` at `bP + hOff`, and returning the cell's encoded length. -/
wram_def l108OutWriteHoleCell (copyP : ℕ) (bP, hOff, vP, vL, eP, eL, dst) {
  pL := mem[bP + hOff]
  mem[dst] := pL
  z1 := copyP(bP, hOff + 1, dst + 1, 0, pL)
  mem[dst + 1 + pL] := vL
  z2 := copyP(vP, 0, dst + 2 + pL, 0, vL)
  mem[dst + 2 + pL + vL] := eL
  z3 := copyP(eP, 0, dst + 3 + pL + vL, 0, eL)
  hVL := mem[bP + hOff + 1 + pL]
  hEL := mem[bP + hOff + 2 + pL + hVL]
  face := mem[bP + hOff + 3 + pL + hVL + hEL]
  mem[dst + 3 + pL + vL + eL] := face
  return 4 + pL + vL + eL
}

/-- Logical index for `l108OutWriteHoleCell`. -/
structure L108OutHoleCellIdx where
  R : Rendition
  h : ℕ
  hh : h < R.cells.length
  vl : List ℕ
  el : List ℕ

/-- The hole cell built by `l108OutWriteHoleCell`. -/
def L108OutHoleCellIdx.cell (I : L108OutHoleCellIdx) : Cell :=
  ⟨(I.R.cells[I.h]'I.hh).ports, I.vl, I.el, (I.R.cells[I.h]'I.hh).face⟩

/-- Specification of `l108OutWriteHoleCell`. -/
def l108OutWriteHoleCellSpec (w : ℕ) : Spec L108OutHoleCellIdx where
  pre := fun I args => ⨆ (bP : ℕ) (vP : ℕ) (eP : ℕ) (dst : ℕ),
    ⌜args = [bP, 3 + 4 * I.R.map.F + l108OutCellOff I.R.cells I.h, vP, I.vl.length,
        eP, I.el.length, dst] ∧ 1 < 2 ^ w ∧
      bP + I.R.encode.length < 2 ^ w ∧ vP + I.vl.length < 2 ^ w ∧
      eP + I.el.length < 2 ^ w ∧ dst + I.cell.encode.length < 2 ^ w⌝ *
    Assn.list bP I.R.encode * Assn.list vP I.vl * Assn.list eP I.el *
    Assn.free dst I.cell.encode.length
  post := fun I args v => ⨆ (bP : ℕ) (vP : ℕ) (eP : ℕ) (dst : ℕ),
    ⌜args = [bP, 3 + 4 * I.R.map.F + l108OutCellOff I.R.cells I.h, vP, I.vl.length,
        eP, I.el.length, dst] ∧ v = I.cell.encode.length⌝ *
    Assn.list bP I.R.encode * Assn.list vP I.vl * Assn.list eP I.el *
    Assn.list dst I.cell.encode

/-- `l108OutWriteHoleCell` meets `l108OutWriteHoleCellSpec` in time
`21 * I.cell.encode.length + 180`. -/
theorem l108OutWriteHoleCell_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l108OutWriteHoleCell copyP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((l108OutWriteHoleCellSpec w).withCost fun I _ => 21 * I.cell.encode.length + 180) := by
  sep_enter I with hw hbP hvP heP hdst
  let c := I.R.cells[I.h]'I.hh
  let hOff := 3 + 4 * I.R.map.F + l108OutCellOff I.R.cells I.h
  have hfields := l108Out_rend_cell_fields I.R I.hh
  have hclen : (I.R.cells[I.h]'I.hh).encode.length = 4 + c.ports.length + c.verts.length + c.edges.length :=
    l108Out_cell_encode_length c
  have hnewLen : I.cell.encode.length = 4 + c.ports.length + I.vl.length + I.el.length :=
    l108Out_cell_encode_length I.cell
  dsimp only [] at hfields
  have e1 : ∀ a, Assn.free a 1 = (a ↦ 0) := fun a => by simp [Assn.free]
  sep_apply (show Assn.free dst I.cell.encode.length =
      (dst ↦ 0) * Assn.list (dst + 1) (List.replicate c.ports.length 0) *
      (dst + 1 + c.ports.length ↦ 0) *
      Assn.list (dst + 2 + c.ports.length) (List.replicate I.vl.length 0) *
      (dst + 2 + c.ports.length + I.vl.length ↦ 0) *
      Assn.list (dst + 3 + c.ports.length + I.vl.length) (List.replicate I.el.length 0) *
      (dst + 3 + c.ports.length + I.vl.length + I.el.length ↦ 0) by
    rw [hnewLen, show 4 + c.ports.length + I.vl.length + I.el.length =
        1 + c.ports.length + 1 + I.vl.length + 1 + I.el.length + 1 by wr_omega,
      Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
      Assn.free_add', e1, e1, e1, e1, Assn.free, Assn.free, Assn.free]
    simp only [show dst + (1 + c.ports.length) = dst + 1 + c.ports.length by wr_omega,
      show dst + (1 + c.ports.length + 1) = dst + 2 + c.ports.length by wr_omega,
      show dst + (1 + c.ports.length + 1 + I.vl.length) =
        dst + 2 + c.ports.length + I.vl.length by wr_omega,
      show dst + (1 + c.ports.length + 1 + I.vl.length + 1) =
        dst + 3 + c.ports.length + I.vl.length by wr_omega,
      show dst + (1 + c.ports.length + 1 + I.vl.length + 1 + I.el.length) =
        dst + 3 + c.ports.length + I.vl.length + I.el.length by wr_omega])
  sep_step
  obtain rfl : pL = c.ports.length := by rw [hpL]; exact hfields.2.1
  sep_step
  sep_step from (I.R.encode, List.replicate c.ports.length 0, hOff + 1, 0, c.ports.length)
  have hportsCopy : (List.replicate c.ports.length 0).take 0 ++
      ((I.R.encode.drop (hOff + 1)).take c.ports.length ++
        (List.replicate c.ports.length 0).drop (0 + c.ports.length)) = c.ports := by
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
      List.replicate_zero, List.append_nil]
    exact hfields.2.2.1
  rw [hportsCopy]
  sep_step
  sep_step from (I.vl, List.replicate I.vl.length 0, 0, 0, I.vl.length)
  rw [List.take_zero, List.nil_append, List.drop_zero, Nat.zero_add, List.drop_replicate,
    Nat.sub_self, List.replicate_zero, List.append_nil, List.take_length]
  sep_step
  sep_step from (I.el, List.replicate I.el.length 0, 0, 0, I.el.length)
  rw [List.take_zero, List.nil_append, List.drop_zero, Nat.zero_add, List.drop_replicate,
    Nat.sub_self, List.replicate_zero, List.append_nil, List.take_length]
  sep_step
  obtain rfl : hVL = c.verts.length := by
    rw [hhVL]; convert hfields.2.2.2.1 using 2; dsimp only [c]; wr_omega
  sep_step
  obtain rfl : hEL = c.edges.length := by
    rw [hhEL]; convert hfields.2.2.2.2.1 using 2; dsimp only [c]; wr_omega
  sep_step
  obtain rfl : face = c.face := by
    rw [hface]; convert hfields.2.2.2.2.2 using 2; dsimp only [c]; wr_omega
  sep_step
  sep_apply (show (dst ↦ c.ports.length) * Assn.list (dst + 1) c.ports *
      (dst + 1 + c.ports.length ↦ I.vl.length) * Assn.list (dst + 2 + c.ports.length) I.vl *
      (dst + 2 + c.ports.length + I.vl.length ↦ I.el.length) *
      Assn.list (dst + 3 + c.ports.length + I.vl.length) I.el *
      (dst + 3 + c.ports.length + I.vl.length + I.el.length ↦ c.face) =
      Assn.list dst I.cell.encode by
    dsimp only [L108OutHoleCellIdx.cell, c]
    simp only [Cell.encode, encList, List.cons_append, List.append_assoc, Assn.list_cons,
      Assn.list_append, Assn.list_nil, mul_one]
    have ea1 : dst + 1 + (I.R.cells[I.h]'I.hh).ports.length + 1 =
        dst + 2 + (I.R.cells[I.h]'I.hh).ports.length := by wr_omega
    have ea2 : dst + 2 + (I.R.cells[I.h]'I.hh).ports.length + I.vl.length + 1 =
        dst + 3 + (I.R.cells[I.h]'I.hh).ports.length + I.vl.length := by wr_omega
    rw [ea1, ea2]
    ac_rfl)
  sep_step

end

end MinorDecomp

module

public import MinorDecomp.Surface.PasteMain
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# The program of the paste into a cell

The paste of Lemma 10.1 (M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)) puts a rendition into a
cell of a surface rendition. This file gives its program, and `cellPasteContract` proves that it
meets `cellPasteSpec w 10000`: time and memory `10000` times the length of the input plus the
size of the table of labels.

The program has four procedures of its own.

* `pcPaste` reads the sizes: the number of flags of the host, the position of the cell
  (`pcLocate`), its number of terminals and its face, its largest terminal (`pcMax`), and the number
  of flags, the outer flag and the number of cells of the rendition to paste.
* `pcPasteBack` builds the table of keys of the terminals (`pcDict`), prepares both maps
  (`pcPrepAt`), and calls `pcPasteTail`.
* `pcPrepAt` loads one map into tables of size `F + 4m` and adds the boundary cycle (`pcPrep`).
* `pcPasteTail` writes the words of the pasted map and of its cells (`pcEmitMap`,
  `pcHostCells`, `pcChildCells`).

The free memory is cut as in `surf_free_layout2`: two words for the answer, the table of keys,
the tables of the two maps, the output, and the rest.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-- The index of `pcPasteTail`: the two sides with their numbers `n1`, `n2` of flags off the
boundary cycle face, the words `RW` of the host with its cells from position `p1` on, the cell `i₀`
to drop and the face map `fm` of the host, the words `BW` of the child with its cells from position
`p2` on, the tables `vE`, `eE` and the face map `cm` of the child, and the free words for the
output. -/
structure PcTailIdx where
  /-- The host side. -/
  s1 : PcSide
  /-- The child side. -/
  s2 : PcSide
  /-- The number of flags of the host off the boundary cycle face. -/
  n1 : ℕ
  /-- The number of flags of the child off the boundary cycle face. -/
  n2 : ℕ
  /-- The words of the host. -/
  RW : List ℕ
  /-- The position of the first cell of the host. -/
  p1 : ℕ
  /-- The cells of the host. -/
  cells1 : List Cell
  /-- The cell of the host to drop. -/
  i₀ : ℕ
  /-- The new face of each face of the host. -/
  fm : ℕ → ℕ
  /-- The words of the child. -/
  BW : List ℕ
  /-- The position of the first cell of the child. -/
  p2 : ℕ
  /-- The cells of the child. -/
  cells2 : List Cell
  /-- The vertex of `G` of each vertex of the child. -/
  vE : List ℕ
  /-- The edge of `G` of each edge of the child. -/
  eE : List ℕ
  /-- The new face of each face of the child. -/
  cm : ℕ → ℕ
  /-- The number of flags of the host. -/
  F1 : ℕ
  /-- The number of flags of the child. -/
  F2 : ℕ
  /-- The number of terminals. -/
  m : ℕ
  /-- The free words for the output. -/
  r : ℕ

/-- The words that `pcPasteTail` writes: the pasted map, the number of cells, the cells of the
host other than `i₀`, and the cells of the child. -/
def PcTailIdx.out (x : PcTailIdx) : List ℕ :=
  surfMapOut x.s1 x.s2 x.n1 x.n2 ++ [x.cells1.length - 1 + x.cells2.length] ++
    surfHostOut x.cells1 x.i₀ x.fm x.cells1.length ++
    surfChildOut x.cells2 x.vE x.eE x.cm x.cells2.length

/-- Write the words of the pasted map (`pcEmitMap`), the number of cells, the cells of the host
other than `i₀` (`pcHostCells`) and the cells of the child (`pcChildCells`) from `out` on, and
return their number. The tables of each side start at `a1` and `a2` (`pcPrepAt`). -/
wram_def pcPasteTail (emitMap hostCells childCells : ℕ)
    (a1, f1, a2, f2, m, n1, n2, out, rp, p1, nc1, i0, bp, p2, nc2, vp, vlen, ep, elen) {
  k1 := f1 + 4 * m
  k2 := f2 + 4 * m
  mk1 := a1 + 4 * k1 + 4 * m + 8 * f1 + m
  wl1 := mk1 + k1
  rk1 := wl1 + k1
  mk2 := a2 + 4 * k2 + 4 * m + 8 * f2 + m
  wl2 := mk2 + k2
  rk2 := wl2 + k2
  k := emitMap(a1, mk1, wl1, rk1, k1, a2, mk2, wl2, rk2, k2, n1, n2, out, 0)
  mem[out + k] := nc1 - 1 + nc2
  k := k + 1
  k := hostCells(rp, p1, nc1, i0, rk1, k1, n1, out, k)
  k := childCells(bp, p2, nc2, vp, vlen, ep, elen, rk2, k2, n1, n2, out, k)
  return k
}

/-- `pcPasteTail` writes `PcTailIdx.out` into the free words at `out`. -/
def pcTailSpec (w : ℕ) : Spec PcTailIdx where
  pre := fun x args => ⨆ (a1 : ℕ) (a2 : ℕ) (out : ℕ) (rp : ℕ) (bp : ℕ) (vp : ℕ) (ep : ℕ),
    ⌜args = [a1, x.F1, a2, x.F2, x.m, x.n1, x.n2, out, rp, x.p1, x.cells1.length, x.i₀, bp,
        x.p2, x.cells2.length, vp, x.vE.length, ep, x.eE.length] ∧
      4 ≤ x.m ∧ x.s1.K = x.F1 + 4 * x.m ∧ x.s2.K = x.F2 + 4 * x.m ∧
      x.s1.Bounded x.s2.K ∧ x.s2.Bounded x.s1.K ∧ x.n1 + x.n2 + x.s1.K + x.s2.K < 2 ^ w ∧
      a1 + 15 * x.F1 + 33 * x.m + 1 < 2 ^ w ∧ a2 + 15 * x.F2 + 33 * x.m + 1 < 2 ^ w ∧
      (∃ rest, x.RW.drop x.p1 = x.cells1.flatMap Cell.encode ++ rest) ∧
      (∀ z < x.s1.K, x.s1.rk z = x.fm z) ∧ (∀ z, x.s1.K ≤ z → x.fm z = x.n1) ∧
      rp + x.RW.length < 2 ^ w ∧
      (∃ rest, x.BW.drop x.p2 = x.cells2.flatMap Cell.encode ++ rest) ∧
      (∀ z < x.s2.K, x.n1 + x.s2.rk z = x.cm z) ∧ (∀ z, x.s2.K ≤ z → x.cm z = x.n1 + x.n2) ∧
      (∀ z, x.cm z < 2 ^ w) ∧ bp + x.BW.length < 2 ^ w ∧
      1 + 4 * (x.s1.K + x.s2.K) + 1 + (surfHostOut x.cells1 x.i₀ x.fm x.cells1.length).length +
        (surfChildOut x.cells2 x.vE x.eE x.cm x.cells2.length).length ≤ x.r ∧
      out + x.r < 2 ^ w ∧ x.cells1.length + x.cells2.length < 2 ^ w⌝ *
    Assn.list a1 (tab x.s1.K x.s1.t0) * Assn.list (a1 + x.s1.K) (tab x.s1.K x.s1.t1) *
    Assn.list (a1 + x.s1.K + x.s1.K) (tab x.s1.K x.s1.t2) *
    Assn.list (a1 + x.s1.K + x.s1.K + x.s1.K) (tab x.s1.K x.s1.lb) *
    Assn.list (a1 + 4 * x.s1.K + (4 * x.m + 8 * x.F1) + x.m) (tab x.s1.K x.s1.mr) *
    Assn.list (a1 + 4 * x.s1.K + (4 * x.m + 8 * x.F1) + x.m + x.s1.K) (tab x.s1.K x.s1.wl) *
    Assn.list (a1 + 4 * x.s1.K + (4 * x.m + 8 * x.F1) + x.m + x.s1.K + x.s1.K)
      (tab (x.s1.K + 1) x.s1.rk) *
    Assn.list a2 (tab x.s2.K x.s2.t0) * Assn.list (a2 + x.s2.K) (tab x.s2.K x.s2.t1) *
    Assn.list (a2 + x.s2.K + x.s2.K) (tab x.s2.K x.s2.t2) *
    Assn.list (a2 + x.s2.K + x.s2.K + x.s2.K) (tab x.s2.K x.s2.lb) *
    Assn.list (a2 + 4 * x.s2.K + (4 * x.m + 8 * x.F2) + x.m) (tab x.s2.K x.s2.mr) *
    Assn.list (a2 + 4 * x.s2.K + (4 * x.m + 8 * x.F2) + x.m + x.s2.K) (tab x.s2.K x.s2.wl) *
    Assn.list (a2 + 4 * x.s2.K + (4 * x.m + 8 * x.F2) + x.m + x.s2.K + x.s2.K)
      (tab (x.s2.K + 1) x.s2.rk) *
    Assn.list rp x.RW * Assn.list bp x.BW * Assn.list vp x.vE * Assn.list ep x.eE *
    Assn.free out x.r
  post := fun x args v => ⨆ (a1 : ℕ) (a2 : ℕ) (out : ℕ) (rp : ℕ) (bp : ℕ) (vp : ℕ) (ep : ℕ),
    ⌜args = [a1, x.F1, a2, x.F2, x.m, x.n1, x.n2, out, rp, x.p1, x.cells1.length, x.i₀, bp,
        x.p2, x.cells2.length, vp, x.vE.length, ep, x.eE.length] ∧ v = x.out.length⌝ *
    Assn.list a1 (tab x.s1.K x.s1.t0) * Assn.list (a1 + x.s1.K) (tab x.s1.K x.s1.t1) *
    Assn.list (a1 + x.s1.K + x.s1.K) (tab x.s1.K x.s1.t2) *
    Assn.list (a1 + x.s1.K + x.s1.K + x.s1.K) (tab x.s1.K x.s1.lb) *
    Assn.list (a1 + 4 * x.s1.K + (4 * x.m + 8 * x.F1) + x.m) (tab x.s1.K x.s1.mr) *
    Assn.list (a1 + 4 * x.s1.K + (4 * x.m + 8 * x.F1) + x.m + x.s1.K) (tab x.s1.K x.s1.wl) *
    Assn.list (a1 + 4 * x.s1.K + (4 * x.m + 8 * x.F1) + x.m + x.s1.K + x.s1.K)
      (tab (x.s1.K + 1) x.s1.rk) *
    Assn.list a2 (tab x.s2.K x.s2.t0) * Assn.list (a2 + x.s2.K) (tab x.s2.K x.s2.t1) *
    Assn.list (a2 + x.s2.K + x.s2.K) (tab x.s2.K x.s2.t2) *
    Assn.list (a2 + x.s2.K + x.s2.K + x.s2.K) (tab x.s2.K x.s2.lb) *
    Assn.list (a2 + 4 * x.s2.K + (4 * x.m + 8 * x.F2) + x.m) (tab x.s2.K x.s2.mr) *
    Assn.list (a2 + 4 * x.s2.K + (4 * x.m + 8 * x.F2) + x.m + x.s2.K) (tab x.s2.K x.s2.wl) *
    Assn.list (a2 + 4 * x.s2.K + (4 * x.m + 8 * x.F2) + x.m + x.s2.K + x.s2.K)
      (tab (x.s2.K + 1) x.s2.rk) *
    Assn.list rp x.RW * Assn.list bp x.BW * Assn.list vp x.vE * Assn.list ep x.eE *
    Assn.list out (x.out ++ List.replicate (x.r - x.out.length) 0)

theorem surf_tail_out (x : PcTailIdx) {M H C : List ℕ} {v n : ℕ}
    (hM : M = surfMapOut x.s1 x.s2 x.n1 x.n2) (hv : v = x.cells1.length - 1 + x.cells2.length)
    (hH : H = surfHostOut x.cells1 x.i₀ x.fm x.cells1.length)
    (hC : C = surfChildOut x.cells2 x.vE x.eE x.cm x.cells2.length)
    (hn : n = x.r - x.out.length) :
    (M ++ [v] ++ H ++ C) ++ List.replicate n 0 =
      x.out ++ List.replicate (x.r - x.out.length) 0 := by
  subst hM hv hH hC hn
  rfl

set_option maxHeartbeats 400000 in
theorem pcPasteTail_meets {w : ℕ} {p : Program} {f emitMap hostCells childCells : ℕ}
    (hp : p.procs[f]? = some (pcPasteTail emitMap hostCells childCells))
    (hemit : Meets w p emitMap ((pcEmitMapSpec w).withCost fun x _ =>
      300 * (x.1.K + x.2.1.K) + 300))
    (hhost : Meets w p hostCells ((pcHostCellsSpec w).withCost fun x _ =>
      40 * (x.cells.flatMap Cell.encode).length + 70 * x.cells.length + 20))
    (hchild : Meets w p childCells ((pcChildCellsSpec w).withCost fun x _ =>
      40 * (x.cells.flatMap Cell.encode).length + 300 * x.cells.length + 20)) :
    Meets w p f ((pcTailSpec w).withCost fun x _ => 300 * (x.s1.K + x.s2.K) +
      40 * (x.cells1.flatMap Cell.encode).length + 70 * x.cells1.length +
      40 * (x.cells2.flatMap Cell.encode).length + 300 * x.cells2.length + 500) := by
  sep_enter x with hm4 hK1 hK2 hb1 hb2 hnw ha1 ha2 hR1 hfm1 hfm2 hRw hR2 hcm1 hcm2 hcmw hBw hr hout
    hncw
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  obtain ⟨rest1, hR1⟩ := hR1
  obtain ⟨rest2, hR2⟩ := hR2
  have hML := surfMapOut_length x.s1 x.s2 x.n1 x.n2
  have hc1 := surfCount_le (fun z => x.s1.mr z == 0) x.s1.K
  have hc2 := surfCount_le (fun z => x.s2.mr z == 0) x.s2.K
  sep_apply (surf_free_acc out x.r)
  sep_step from (x.s1, x.s2, x.n1, x.n2, ([] : List ℕ), x.r)
  subst hk
  simp only [List.length_nil, Nat.zero_add]
  sep_step
  rw [surf_set_acc (surfMapOut x.s1 x.s2 x.n1 x.n2) (by wr_omega)
    (x.cells1.length - 1 + x.cells2.length)]
  sep_step
  have hHl := surfHostOut_length_le x.cells1 x.i₀ x.fm
  have hCl := surfChildOut_length x.cells2 x.vE x.eE x.cm
  have hol : x.out.length = (surfMapOut x.s1 x.s2 x.n1 x.n2).length + 1 +
      (surfHostOut x.cells1 x.i₀ x.fm x.cells1.length).length +
      (surfChildOut x.cells2 x.vE x.eE x.cm x.cells2.length).length := by
    simp [PcTailIdx.out]
    wr_omega
  sep_step from (⟨x.RW, x.p1, x.cells1, x.i₀, x.s1.rk, x.s1.K, x.s1.K, x.n1, x.fm,
    surfMapOut x.s1 x.s2 x.n1 x.n2 ++ [x.cells1.length - 1 + x.cells2.length],
    x.r - (surfMapOut x.s1 x.s2 x.n1 x.n2).length - 1⟩ : PcHostIdx)
  sep_step from (⟨x.BW, x.p2, x.cells2, x.vE, x.eE, x.s2.rk, x.s2.K, x.s2.K, x.n1, x.n2, x.cm,
    surfMapOut x.s1 x.s2 x.n1 x.n2 ++ [x.cells1.length - 1 + x.cells2.length] ++
      surfHostOut x.cells1 x.i₀ x.fm x.cells1.length,
    x.r - (surfMapOut x.s1 x.s2 x.n1 x.n2).length - 1 -
      (surfHostOut x.cells1 x.i₀ x.fm x.cells1.length).length⟩ : PcChildIdx)
  rw [surf_tail_out x rfl rfl rfl rfl (by wr_omega)]
  sep_step
  all_goals first | exact hR1 | exact hR2

/-- The face maps of the paste agree with the ranks of the two sides: below `K₁` the face map of
the host is the rank of the host, and from `K₁` on it is `n1`, the number of flags of the host
off its boundary cycle face. The face map of the child is `n1` plus the rank of the child below
`K₂`, and `n1 + n2` from `K₂` on. -/
theorem surf_tail_maps {N₁ N₂ : NodeMap} (x₁ : Fin N₁.F) (x₂ : Fin N₂.F) {m K₁ K₂ : ℕ}
    (h₁ : N₁.IsClosed) (h₂ : N₂.IsClosed) (hL₁ : N₁.faceLength x₁ = m)
    (hL₂ : N₂.faceLength x₂ = m) (hK₁ : N₁.F = K₁) (hK₂ : N₂.F = K₂) :
    (∀ z < K₁, (surfSide N₁ x₁.1 m K₁).rk z = NodeMap.pasteInLN N₁ x₁ z) ∧
    (∀ z, K₁ ≤ z → NodeMap.pasteInLN N₁ x₁ z =
      surfCount (fun u => surfMarkAt N₁.toMap x₁.1 m u == 0) K₁) ∧
    (∀ z < K₂, surfCount (fun u => surfMarkAt N₁.toMap x₁.1 m u == 0) K₁ +
      (surfSide N₂ x₂.1 m K₂).rk z = NodeMap.pasteInRN N₁ N₂ x₁ x₂ z) ∧
    (∀ z, K₂ ≤ z → NodeMap.pasteInRN N₁ N₂ x₁ x₂ z =
      surfCount (fun u => surfMarkAt N₁.toMap x₁.1 m u == 0) K₁ +
      surfCount (fun u => surfMarkAt N₂.toMap x₂.1 m u == 0) K₂) ∧
    ∀ z, NodeMap.pasteInRN N₁ N₂ x₁ x₂ z ≤
      surfCount (fun u => surfMarkAt N₁.toMap x₁.1 m u == 0) K₁ + K₂ := by
  subst hK₁ hK₂
  obtain ⟨a1, a2⟩ := surf_rank_eq h₁ x₁ hL₁
  obtain ⟨b1, b2⟩ := surf_rank_eq h₂ x₂ hL₂
  have e1 : surfCount (N₁.outFace x₁) N₁.F =
      surfCount (fun u => surfMarkAt N₁.toMap x₁.1 m u == 0) N₁.F := (a1 _ le_rfl).symm
  refine ⟨fun z hz => ?_, fun z hz => a2 z hz, fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · show (if z ≤ N₁.F then _ else 0) = surfCount (N₁.outFace x₁) z
    rw [ite_eq_left (by wr_omega)]
    exact a1 z (by wr_omega)
  · show _ + (if z ≤ N₂.F then _ else 0) =
      surfCount (N₁.outFace x₁) N₁.F + surfCount (N₂.outFace x₂) z
    rw [ite_eq_left (by wr_omega), e1, b1 z (by wr_omega)]
  · show surfCount (N₁.outFace x₁) N₁.F + surfCount (N₂.outFace x₂) z = _
    rw [e1, b2 z hz]
  · show surfCount (N₁.outFace x₁) N₁.F + surfCount (N₂.outFace x₂) z ≤ _
    rw [e1]
    rcases Nat.lt_or_ge z N₂.F with h | h
    · have := surfCount_le (N₂.outFace x₂) z
      wr_omega
    · rw [b2 z h]
      have := surfCount_le (fun u => surfMarkAt N₂.toMap x₂.1 m u == 0) N₂.F
      wr_omega

/-- The free words of one side split into the areas of `pcPrep`. -/
theorem surf_free_side {a K F m wk cs mk wl rk : ℕ} (hK : K = F + 4 * m) (hwk : wk = a + 4 * K)
    (hcs : cs = wk + 4 * m + 8 * F) (hmk : mk = cs + m) (hwl : wl = mk + K) (hrk : rk = wl + K) :
    Assn.free a (15 * F + 33 * m + 1) = Assn.free a (4 * K) * Assn.free wk (4 * m + 8 * F) *
      Assn.free cs m * Assn.free mk K * Assn.free wl K * Assn.free rk (K + 1) := by
  subst hK hwk hcs hmk hwl hrk
  rw [show 15 * F + 33 * m + 1 = 4 * (F + 4 * m) + ((4 * m + 8 * F) + (m + ((F + 4 * m) +
    ((F + 4 * m) + (F + 4 * m + 1))))) by wr_omega]
  simp only [Assn.free_add', mul_assoc, Nat.add_assoc]

/-- Prepare one map (`pcPrep`) with its tables in the `15F + 33m + 1` free words from `a` on,
where `F` is its number of flags and `m` the number of terminals: the four tables of the map, a work
area, the corners, the marks, the walk and the ranks. -/
wram_def pcPrepAt (prep : ℕ) (src, mode, vt, vlen, f0, dict, dsz, m, F, a) {
  k := F + 4 * m
  wk := a + 4 * k
  cs := wk + 4 * m + 8 * F
  mk := cs + m
  wl := mk + k
  rk := wl + k
  n := prep(src, mode, vt, vlen, f0, dict, dsz, m, a, wk, cs, mk, wl, rk)
  return n
}

/-- `pcPrepAt` is `pcPrep` with the areas in one run of free words. The work area and the
corners are given back as one block. -/
def pcPrepAtSpec (w : ℕ) :
    Spec ((M : NodeMap) × List ℕ × List ℕ × ℕ × Fin M.F × List ℕ × ℕ) where
  pre := fun ⟨M, W, vE, mode, f0, ω, dsz⟩ args => ⨆ (src : ℕ) (vt : ℕ) (dict : ℕ) (a : ℕ),
    ⌜args = [src, mode, vt, vE.length, f0.1, dict, dsz, ω.length, M.F, a] ∧
      SurfMapWords M W vE mode ∧ M.IsValid ∧ 4 ≤ ω.length ∧ ω.Nodup ∧ (∀ v ∈ ω, v + 2 ≤ dsz) ∧
      M.AppearsAround f0 ω ∧ (∀ x ∈ vE, x + 1 < 2 ^ w) ∧
      a + (15 * M.F + 33 * ω.length + 1) < 2 ^ w⌝ *
    Assn.list src W * Assn.list vt vE * Assn.list dict (tab dsz (surfDictKey ω)) *
    Assn.free a (15 * M.F + 33 * ω.length + 1)
  post := fun ⟨M, W, vE, mode, f0, ω, dsz⟩ args v => ⨆ (src : ℕ) (vt : ℕ) (dict : ℕ) (a : ℕ)
      (csL : List ℕ),
    ⌜args = [src, mode, vt, vE.length, f0.1, dict, dsz, ω.length, M.F, a] ∧
      M.IsRimCorners f0 ω csL ∧ (M.rimFold csL).F = M.F + 4 * ω.length ∧
      v = surfCount (fun u => surfMarkAt (M.rimFold csL).toMap (M.F + 2) ω.length u == 0)
        (M.F + 4 * ω.length)⌝ *
    Assn.list src W * Assn.list vt vE * Assn.list dict (tab dsz (surfDictKey ω)) *
    Assn.list a (tab (M.F + 4 * ω.length) (M.rimFold csL).t0N) *
    Assn.list (a + (M.F + 4 * ω.length)) (tab (M.F + 4 * ω.length) (M.rimFold csL).t1N) *
    Assn.list (a + (M.F + 4 * ω.length) + (M.F + 4 * ω.length))
      (tab (M.F + 4 * ω.length) (M.rimFold csL).t2N) *
    Assn.list (a + (M.F + 4 * ω.length) + (M.F + 4 * ω.length) + (M.F + 4 * ω.length))
      (tab (M.F + 4 * ω.length) (M.rimFold csL).labN) *
    Assn.block (a + 4 * (M.F + 4 * ω.length)) (4 * ω.length + 8 * M.F + ω.length) *
    Assn.list (a + 4 * (M.F + 4 * ω.length) + (4 * ω.length + 8 * M.F) + ω.length)
      (tab (M.F + 4 * ω.length) (surfMarkAt (M.rimFold csL).toMap (M.F + 2) ω.length)) *
    Assn.list (a + 4 * (M.F + 4 * ω.length) + (4 * ω.length + 8 * M.F) + ω.length +
        (M.F + 4 * ω.length))
      (tab (M.F + 4 * ω.length) (surfWalkAt (M.rimFold csL).toMap (M.F + 2) ω.length)) *
    Assn.list (a + 4 * (M.F + 4 * ω.length) + (4 * ω.length + 8 * M.F) + ω.length +
        (M.F + 4 * ω.length) + (M.F + 4 * ω.length))
      (tab (M.F + 4 * ω.length + 1) fun z => if z ≤ M.F + 4 * ω.length then
        surfCount (fun u => surfMarkAt (M.rimFold csL).toMap (M.F + 2) ω.length u == 0) z
      else 0)

theorem pcPrepAt_meets {w : ℕ} {p : Program} {f prep : ℕ}
    (hp : p.procs[f]? = some (pcPrepAt prep))
    (hprep : Meets w p prep ((pcPrepSpec w).withCost fun x _ =>
      pcPrepCost x.1.F x.2.2.2.2.2.1.length)) :
    Meets w p f ((pcPrepAtSpec w).withCost fun x _ =>
      pcPrepCost x.1.F x.2.2.2.2.2.1.length + 100) := by
  sep_enter ⟨M, W, vE, mode, f0, ω, dsz⟩ with hW hM h4 hnd hsz happ hvE ha
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (surf_free_side (wl := mk + k) hk hwk hcs hmk rfl (by wr_omega))
  sep_step from (⟨M, W, vE, mode, f0, ω, dsz⟩ :
    (M : NodeMap) × List ℕ × List ℕ × ℕ × Fin M.F × List ℕ × ℕ)
  have hcl := h.length_eq
  sep_apply (surf_list_after (P := Assn.block wk (4 * ω.length + 8 * M.F)) (b := cs) (l := csL)
    le_rfl (by wr_omega))
  rw [hcl]
  sep_step

/-- The cells of a side make one block. -/
theorem surf_side_block {a K F m : ℕ} {l0 l1 l2 l3 lm lw lr : List ℕ}
    (h0 : l0.length = K) (h1 : l1.length = K) (h2 : l2.length = K) (h3 : l3.length = K)
    (hm : lm.length = K) (hw : lw.length = K) (hr : lr.length = K + 1) (hK : K = F + 4 * m) :
    Assn.list a l0 * Assn.list (a + K) l1 * Assn.list (a + K + K) l2 *
        Assn.list (a + K + K + K) l3 * Assn.block (a + 4 * K) (4 * m + 8 * F + m) *
        Assn.list (a + 4 * K + (4 * m + 8 * F) + m) lm *
        Assn.list (a + 4 * K + (4 * m + 8 * F) + m + K) lw *
        Assn.list (a + 4 * K + (4 * m + 8 * F) + m + K + K) lr ≤
      Assn.block a (15 * F + 33 * m + 1) := by
  have e : 15 * F + 33 * m + 1 = l0.length + l1.length + l2.length + l3.length +
      (4 * m + 8 * F + m) + lm.length + lw.length + lr.length := by wr_omega
  rw [e]
  refine surf_list_after (surf_list_after (surf_list_after (surf_block_after
    (surf_list_after (surf_list_after (surf_list_after (Assn.list_le_block rfl) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_ <;> wr_omega

/-- The header, the table of keys and the two sides make one block before the output. -/
theorem surf_head_block {d a1 a2 out S1 S2 : ℕ} {D : List ℕ} (ha1 : a1 = d + D.length)
    (ha2 : a2 = a1 + S1) (hout : out = a2 + S2) :
    Assn.list d D * Assn.block a1 S1 * Assn.block a2 S2 ≤ Assn.block d (out - d) := by
  rw [show out - d = D.length + S1 + S2 by wr_omega]
  exact surf_block_after (surf_block_after (Assn.list_le_block rfl) ha1) (by wr_omega)

/-- The output words, then a block. -/
theorem surf_out_block (out : ℕ) (W : List ℕ) (n : ℕ) :
    Assn.list out (W ++ List.replicate n 0) ≤ Assn.list out W * Assn.block (out + W.length) n := by
  rw [Assn.list_append]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp))

/-- The free words of the paste: the header, the table of keys, the two sides, the output, the
free words of the caller, and the rest. -/
theorem surf_free_layout2 {hp X dsz S1 S2 r rem a1 a2 out : ℕ} (ha1 : a1 = hp + 2 + dsz)
    (ha2 : a2 = a1 + S1) (hout : out = a2 + S2) (hX : out + r + rem ≤ hp + X) :
    Assn.free hp X = Assn.free hp 2 * Assn.free (hp + 2) dsz * Assn.free a1 S1 *
      Assn.free a2 S2 * Assn.free out r * Assn.free (out + r) rem *
      Assn.free (out + r + rem) (hp + X - (out + r + rem)) := by
  subst ha1 ha2 hout
  conv_lhs => rw [show X = 2 + (dsz + (S1 + (S2 + (r + (rem + (hp + X -
    (hp + 2 + dsz + S1 + S2 + r + rem))))))) by wr_omega]
  simp only [Assn.free_add', mul_assoc, Nat.add_assoc]

/-- The side of `pcPaste` for the map `N` with its boundary cycle face at the flag `x`, `m`
terminals and `K` flags: the tables that `pcPrepAt` writes. It is `surfSide` with its fields in
view. -/
noncomputable abbrev pcSideOf (N : NodeMap) (x m K : ℕ) : PcSide :=
  ⟨N.t0N, N.t1N, N.t2N, N.labN, surfMarkAt N.toMap x m, surfWalkAt N.toMap x m,
    fun z => if z ≤ K then surfCount (fun u => surfMarkAt N.toMap x m u == 0) z else 0, K⟩

/-- The index of the call of `pcPasteTail` in `pcPaste`, for the corners `cs₀` of the face of the
cell in the host, the corners `cs_c` of the outer face of the child, `m` terminals and `r` words for
the output. -/
noncomputable abbrev pcTailIdxOf (idx : CellPasteIdx) (cs₀ cs_c : List ℕ) (m : ℕ)
    (hx₁ : idx.R.map.F + 2 < (idx.R.map.rimFold cs₀).F)
    (hx₂ : idx.child.map.F + 2 < (idx.child.map.rimFold cs_c).F) (r : ℕ) : PcTailIdx :=
  ⟨pcSideOf (idx.R.map.rimFold cs₀) (idx.R.map.F + 2) m (idx.R.map.F + 4 * m),
    pcSideOf (idx.child.map.rimFold cs_c) (idx.child.map.F + 2) m (idx.child.map.F + 4 * m),
    surfCount (fun u => surfMarkAt (idx.R.map.rimFold cs₀).toMap (idx.R.map.F + 2) m u == 0)
      (idx.R.map.F + 4 * m),
    surfCount (fun u =>
        surfMarkAt (idx.child.map.rimFold cs_c).toMap (idx.child.map.F + 2) m u == 0)
      (idx.child.map.F + 4 * m),
    idx.R.words, 4 * idx.R.map.F + 2, idx.R.cells, idx.i₀,
    NodeMap.pasteInLN (idx.R.map.rimFold cs₀) ⟨_, hx₁⟩,
    idx.B.encode, 4 * idx.child.map.F + 3, idx.B.cells, idx.vEmb, idx.eEmb,
    NodeMap.pasteInRN (idx.R.map.rimFold cs₀) (idx.child.map.rimFold cs_c) ⟨_, hx₁⟩ ⟨_, hx₂⟩,
    idx.R.map.F, idx.child.map.F, m, r⟩

/-- The words that the tail writes are the words of the paste. -/
theorem pcTailIdxOf_out {idx : CellPasteIdx} (hi : idx.i₀ < idx.R.cells.length)
    {cs₀ cs_c : List ℕ} {m : ℕ}
    (hx₁ : idx.R.map.F + 2 < (idx.R.map.rimFold cs₀).F)
    (hx₂ : idx.child.map.F + 2 < (idx.child.map.rimFold cs_c).F)
    (hc₁ : (idx.R.map.rimFold cs₀).IsClosed) (hc₂ : (idx.child.map.rimFold cs_c).IsClosed)
    (hL₁ : (idx.R.map.rimFold cs₀).faceLength ⟨_, hx₁⟩ = m)
    (hL₂ : (idx.child.map.rimFold cs_c).faceLength ⟨_, hx₂⟩ = m)
    (hK₁ : (idx.R.map.rimFold cs₀).F = idx.R.map.F + 4 * m)
    (hK₂ : (idx.child.map.rimFold cs_c).F = idx.child.map.F + 4 * m) (r : ℕ) :
    (pcTailIdxOf idx cs₀ cs_c m hx₁ hx₂ r).out = cellPasteWords idx cs₀ cs_c :=
  surf_paste_words hi hx₁ hx₂ hc₁ hc₂ hL₁ hL₂ hK₁.symm hK₂.symm

/-- The words that the tail writes fit in its free words: at most `4` words for each flag of the
two sides, two more, and the cells. -/
theorem pcTailIdx_out_length_le (x : PcTailIdx) :
    x.out.length ≤ 1 + 4 * (x.s1.K + x.s2.K) + 1 +
      (surfHostOut x.cells1 x.i₀ x.fm x.cells1.length).length +
      (surfChildOut x.cells2 x.vE x.eE x.cm x.cells2.length).length := by
  have h1 := surfCount_le (fun z => x.s1.mr z == 0) x.s1.K
  have h2 := surfCount_le (fun z => x.s2.mr z == 0) x.s2.K
  simp only [PcTailIdx.out, List.length_append, List.length_cons, List.length_nil,
    surfMapOut_length]
  wr_omega

/-- The tables of one side, as `pcPrepAt` leaves them, make one block. -/
theorem pc_side_block (N : NodeMap) (x m F a : ℕ) :
    Assn.list a (tab (F + 4 * m) N.t0N) * Assn.list (a + (F + 4 * m)) (tab (F + 4 * m) N.t1N) *
      Assn.list (a + (F + 4 * m) + (F + 4 * m)) (tab (F + 4 * m) N.t2N) *
      Assn.list (a + (F + 4 * m) + (F + 4 * m) + (F + 4 * m)) (tab (F + 4 * m) N.labN) *
      Assn.block (a + 4 * (F + 4 * m)) (4 * m + 8 * F + m) *
      Assn.list (a + 4 * (F + 4 * m) + (4 * m + 8 * F) + m)
        (tab (F + 4 * m) (surfMarkAt N.toMap x m)) *
      Assn.list (a + 4 * (F + 4 * m) + (4 * m + 8 * F) + m + (F + 4 * m))
        (tab (F + 4 * m) (surfWalkAt N.toMap x m)) *
      Assn.list (a + 4 * (F + 4 * m) + (4 * m + 8 * F) + m + (F + 4 * m) + (F + 4 * m))
        (tab (F + 4 * m + 1) fun z => if z ≤ F + 4 * m then
          surfCount (fun u => surfMarkAt N.toMap x m u == 0) z else 0) ≤
    Assn.block a (15 * F + 33 * m + 1) :=
  surf_side_block (by simp [tab]) (by simp [tab]) (by simp [tab]) (by simp [tab]) (by simp [tab])
    (by simp [tab]) (by simp [tab]) rfl

/-- The second half of the paste into a cell: build the table of keys of the terminals (`pcDict`),
prepare both maps (`pcPrepAt`), write the words of the pasted map and of its cells
(`pcPasteTail`) in a fresh area after the tables, and write `(out, length)` to `hp`. The first
half (`pcPaste`) reads the sizes that it takes as arguments. -/
wram_def pcPasteBack (dict prepAt tail : ℕ)
    (rp, rlen, i0, bp, blen, vp, vlen, ep, elen, hp, f1, nc1, q, m, f0, mx, f2, ou, nc2) {
  dsz := mx + 2
  a1 := hp + 2 + dsz
  a2 := a1 + 15 * f1 + 33 * m + 1
  out := a2 + 15 * f2 + 33 * m + 1
  r := dict(rp + q + 1, m, hp + 2)
  n1 := prepAt(rp, 0, vp, vlen, f0, hp + 2, dsz, m, f1, a1)
  n2 := prepAt(bp, 1, vp, vlen, ou, hp + 2, dsz, m, f2, a2)
  k := tail(a1, f1, a2, f2, m, n1, n2, out, rp, 4 * f1 + 2, nc1, i0, bp, 4 * f2 + 3, nc2, vp,
    vlen, ep, elen)
  mem[hp] := out
  mem[hp + 1] := k
  return out + 4 * (f1 + 4 * m + (f2 + 4 * m)) + rlen + blen + 2
}

/-- `pcPasteBack` does the paste once the sizes are read: `cellPasteSpec` without the list `Z`,
with the sizes that the first half reads as arguments. -/
def pcBackSpec (w : ℕ) : Spec CellPasteIdx where
  pre := fun idx args => ⨆ (rPtr : ℕ) (bPtr : ℕ) (vPtr : ℕ) (ePtr : ℕ) (hp : ℕ),
    ⌜args = [rPtr, idx.R.words.length, idx.i₀, bPtr, idx.B.encode.length, vPtr,
        idx.vEmb.length, ePtr, idx.eEmb.length, hp, idx.R.map.F, idx.R.cells.length,
        4 * idx.R.map.F + 2 + ((idx.R.cells.take idx.i₀).flatMap Cell.encode).length,
        idx.cell.ports.length, idx.cell.face, idx.cell.ports.foldl max 0, idx.child.map.F,
        idx.B.outer, idx.B.cells.length] ∧ CellPastePre idx ∧
      rPtr + idx.R.words.length < 2 ^ w ∧ bPtr + idx.B.encode.length < 2 ^ w ∧
      vPtr + idx.vEmb.length < 2 ^ w ∧ ePtr + idx.eEmb.length < 2 ^ w ∧
      hp + idx.cost 10000 + idx.rem < 2 ^ w⌝ *
    Assn.list rPtr idx.R.words * Assn.list bPtr idx.B.encode * Assn.list vPtr idx.vEmb *
    Assn.list ePtr idx.eEmb * Assn.free hp (idx.cost 10000 + idx.rem)
  post := fun idx args v => ⨆ (rPtr : ℕ) (bPtr : ℕ) (vPtr : ℕ) (ePtr : ℕ) (hp : ℕ)
      (outPtr : ℕ) (out : List ℕ),
    ⌜args = [rPtr, idx.R.words.length, idx.i₀, bPtr, idx.B.encode.length, vPtr,
        idx.vEmb.length, ePtr, idx.eEmb.length, hp, idx.R.map.F, idx.R.cells.length,
        4 * idx.R.map.F + 2 + ((idx.R.cells.take idx.i₀).flatMap Cell.encode).length,
        idx.cell.ports.length, idx.cell.face, idx.cell.ports.foldl max 0, idx.child.map.F,
        idx.B.outer, idx.B.cells.length] ∧ hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧
      v ≤ hp + idx.cost 10000 ∧ IsCellPasteAnswer idx out⌝ *
    Assn.list rPtr idx.R.words * Assn.list bPtr idx.B.encode * Assn.list vPtr idx.vEmb *
    Assn.list ePtr idx.eEmb * (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) * Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) * Assn.free v idx.rem

attribute [local irreducible] surfCount surfMarkAt surfWalkAt NodeMap.rimFold NodeMap.pasteInLN
  NodeMap.pasteInRN surfHostOut surfChildOut surfMapOut cellPasteWords surfDictKey in
set_option maxHeartbeats 2000000 in
theorem pcPasteBack_meets {w : ℕ} {p : Program} {f dict prepAt tail : ℕ}
    (hp : p.procs[f]? = some (pcPasteBack dict prepAt tail))
    (hdict : Meets w p dict ((pcDictSpec w).withCost fun x _ => 26 * x.2.2.1 + 12))
    (hprep : Meets w p prepAt ((pcPrepAtSpec w).withCost fun x _ =>
      pcPrepCost x.1.F x.2.2.2.2.2.1.length + 100))
    (htail : Meets w p tail ((pcTailSpec w).withCost fun x _ => 300 * (x.s1.K + x.s2.K) +
      40 * (x.cells1.flatMap Cell.encode).length + 70 * x.cells1.length +
      40 * (x.cells2.flatMap Cell.encode).length + 300 * x.cells2.length + 500)) :
    Meets w p f ((pcBackSpec w).withCost fun idx _ => idx.cost 9500) := by
  sep_enter idx with hpre hrw hbw hvw hew hcw
  obtain ⟨hR, hi, h4, -, hB⟩ := id hpre
  obtain ⟨hRv, -, hRcell, -⟩ := id hR
  obtain ⟨hnd, -, -, hface, happ⟩ := hRcell _ (List.getElem_mem hi)
  obtain ⟨hBv, -, ⟨hBo, hBapp⟩, -⟩ := id hB
  have hce := idx.cell_eq hi
  rw [← hce] at h4 hnd hBapp
  obtain ⟨hface, happ⟩ : ∃ h : idx.cell.face < idx.R.map.F,
      idx.R.map.AppearsAround ⟨idx.cell.face, h⟩ idx.cell.ports := hce ▸ ⟨hface, happ⟩
  obtain ⟨hRW, -, hRdrop⟩ := surf_rwords idx.R idx.vEmb
  obtain ⟨hBW, -, -, hBdrop⟩ := surf_bwords idx.B idx.vEmb idx.eEmb
  have hBW' : SurfMapWords idx.child.map idx.B.encode idx.vEmb 1 := hBW
  clear hBW
  have hpt2 : ∀ v ∈ idx.cell.ports, v + 2 ≤ List.foldl max 0 idx.cell.ports + 2 :=
    fun v hv => Nat.add_le_add_right (surf_le_foldl_max hv 0) 2
  have hRl := surf_encode_length idx.R.map
  have hBl := surf_encode_length idx.B.map
  have hRwl : idx.R.words.length = 1 + 4 * idx.R.map.F + 1 +
      (idx.R.cells.flatMap Cell.encode).length := by
    simp [SurfaceRendition.words, hRl]
    wr_omega
  have hBwl : idx.B.encode.length = 1 + 4 * idx.B.map.F + 2 +
      (idx.B.cells.flatMap Cell.encode).length + 1 := by
    simp [Rendition.encode, hBl]
    wr_omega
  have hFc : idx.child.map.F = idx.B.map.F := rfl
  have hcost : idx.cost 10000 = 10000 * (idx.R.words.length + idx.Z.length +
      idx.B.encode.length + idx.vEmb.length + idx.eEmb.length + idx.labBound + 1) := rfl
  have hcost' : idx.cost 9500 = 9500 * (idx.R.words.length + idx.Z.length +
      idx.B.encode.length + idx.vEmb.length + idx.eEmb.length + idx.labBound + 1) := rfl
  have hport : ∀ v ∈ idx.cell.ports, v + 1 ≤ idx.labBound :=
    fun v hv => idx.port_le_labBound hRv.1 happ hv
  have hmxb : idx.cell.ports.foldl max 0 + 1 ≤ idx.labBound := by
    have := surf_foldl_max_le (l := idx.cell.ports) (B := idx.labBound - 1)
      (fun v hv => by have := hport v hv; wr_omega) (a := 0) (Nat.zero_le _)
    have := hport _ (List.getElem_mem (show 0 < idx.cell.ports.length by wr_omega))
    wr_omega
  have hvE : ∀ x ∈ idx.vEmb, x + 1 < 2 ^ w := fun x hx => by
    have := idx.vEmb_le_labBound hx; wr_omega
  have hfl1 := surf_cells_length_le idx.R.cells
  have hfl2 := surf_cells_length_le idx.B.cells
  have hq := surf_drop_cells hRdrop idx.i₀
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc, ← hce] at hq
  obtain ⟨-, -, -, -, -, g6, -, -, -, g10⟩ := surf_cell_read hq
  clear hq hRcell hR hB
  have hnd' : (List.take idx.cell.ports.length (List.drop (4 * idx.R.map.F + 2 +
      (List.flatMap Cell.encode (List.take idx.i₀ idx.R.cells)).length + 1)
        idx.R.words)).Nodup := by
    rw [g6]; exact hnd
  have hpt2' : ∀ v ∈ List.take idx.cell.ports.length (List.drop (4 * idx.R.map.F + 2 +
      (List.flatMap Cell.encode (List.take idx.i₀ idx.R.cells)).length + 1) idx.R.words),
      v + 2 ≤ List.foldl max 0 idx.cell.ports + 2 := by
    rw [g6]; exact hpt2
  sep_step
  subst hdsz
  sep_step
  sep_step
  sep_step
  sep_apply (surf_free_layout2 (a2 := a2) (out := out)
    (S1 := 15 * idx.R.map.F + 33 * idx.cell.ports.length + 1)
    (S2 := 15 * idx.child.map.F + 33 * idx.cell.ports.length + 1) ha1 (by wr_omega) (by wr_omega)
    (X := idx.cost 10000 + idx.rem) (rem := idx.rem)
    (r := 4 * (idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length)) + idx.R.words.length +
      idx.B.encode.length + 2) (by wr_omega))
  sep_apply (surf_free_two hp_1)
  sep_step from (idx.R.words, 4 * idx.R.map.F + 2 +
      ((idx.R.cells.take idx.i₀).flatMap Cell.encode).length + 1,
    idx.cell.ports.length, List.foldl max 0 idx.cell.ports + 2)
  obtain rfl : rPtr = base := by wr_omega
  rw [g6]
  sep_step from (⟨idx.R.map, idx.R.words, idx.vEmb, 0, ⟨idx.cell.face, hface⟩,
    idx.cell.ports, List.foldl max 0 idx.cell.ports + 2⟩ :
    (M : NodeMap) × List ℕ × List ℕ × ℕ × Fin M.F × List ℕ × ℕ)
  sep_step from (⟨idx.child.map, idx.B.encode, idx.vEmb, 1, ⟨idx.child.outer, hBo⟩,
    idx.cell.ports, List.foldl max 0 idx.cell.ports + 2⟩ :
    (M : NodeMap) × List ℕ × List ℕ × ℕ × Fin M.F × List ℕ × ℕ)
  subst hn1 hn2
  obtain ⟨hx₁, hc₁, hL₁⟩ := surf_rim_facts hRv h4 hnd h_1
  obtain ⟨hx₂, hc₂, hL₂⟩ := surf_rim_facts hBv h4 hnd h_3
  have hb1 : (surfSide (idx.R.map.rimFold csL) (idx.R.map.F + 2) idx.cell.ports.length
      (idx.R.map.F + 4 * idx.cell.ports.length)).Bounded
        (idx.child.map.F + 4 * idx.cell.ports.length) := by
    rw [← h_2]; exact surfSide_bounded hL₁ (by wr_omega)
  have hb2 : (surfSide (idx.child.map.rimFold csL_1) (idx.child.map.F + 2) idx.cell.ports.length
      (idx.child.map.F + 4 * idx.cell.ports.length)).Bounded
        (idx.R.map.F + 4 * idx.cell.ports.length) := by
    rw [← h_4]; exact surfSide_bounded hL₂ (by wr_omega)
  have hn1le := surfCount_le (fun u => surfMarkAt (idx.R.map.rimFold csL).toMap
    (idx.R.map.F + 2) idx.cell.ports.length u == 0) (idx.R.map.F + 4 * idx.cell.ports.length)
  have hn2le := surfCount_le (fun u => surfMarkAt (idx.child.map.rimFold csL_1).toMap
    (idx.child.map.F + 2) idx.cell.ports.length u == 0)
    (idx.child.map.F + 4 * idx.cell.ports.length)
  obtain ⟨t1, t2, t3, t4, t5⟩ := surf_tail_maps ⟨_, hx₁⟩ ⟨_, hx₂⟩ hc₁ hc₂ hL₁ hL₂ h_2 h_4
  have hHl := surfHostOut_length_le idx.R.cells idx.i₀
    (NodeMap.pasteInLN (idx.R.map.rimFold csL) ⟨_, hx₁⟩)
  have hCl := surfChildOut_length idx.B.cells idx.vEmb idx.eEmb
    (NodeMap.pasteInRN (idx.R.map.rimFold csL) (idx.child.map.rimFold csL_1) ⟨_, hx₁⟩ ⟨_, hx₂⟩)
  have hans := isCellPasteAnswer_cellPasteWords hpre ⟨hface, h_1⟩ ⟨hBo, h_3⟩
  have hwords := pcTailIdxOf_out hi hx₁ hx₂ hc₁ hc₂ hL₁ hL₂ h_2 h_4
    (4 * (idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length)) + idx.R.words.length +
      idx.B.encode.length + 2)
  dsimp only at t1 t2 t3 t4 t5
  have hRex : ∃ rest, List.drop (4 * idx.R.map.F + 2) idx.R.words =
      List.flatMap Cell.encode idx.R.cells ++ rest := ⟨_, hRdrop⟩
  have hBex : ∃ rest, List.drop (4 * idx.child.map.F + 3) idx.B.encode =
      List.flatMap Cell.encode idx.B.cells ++ rest := ⟨_, hBdrop⟩
  have hK : idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length) + idx.R.words.length +
      idx.B.encode.length < 2 ^ w := by
    clear * - hcw hcost hRwl hBwl hFc g10; wr_omega
  have t6 : ∀ z, NodeMap.pasteInRN (idx.R.map.rimFold csL) (idx.child.map.rimFold csL_1)
      ⟨_, hx₁⟩ ⟨_, hx₂⟩ z < 2 ^ w := fun z => (t5 z).trans_lt (by clear * - hn1le hK; wr_omega)
  have hN : surfCount (fun u => surfMarkAt (idx.R.map.rimFold csL).toMap (idx.R.map.F + 2)
        idx.cell.ports.length u == 0) (idx.R.map.F + 4 * idx.cell.ports.length) +
      surfCount (fun u => surfMarkAt (idx.child.map.rimFold csL_1).toMap (idx.child.map.F + 2)
        idx.cell.ports.length u == 0) (idx.child.map.F + 4 * idx.cell.ports.length) +
      (idx.R.map.F + 4 * idx.cell.ports.length) + (idx.child.map.F + 4 * idx.cell.ports.length) <
      2 ^ w := by
    clear * - hn1le hn2le hcw hcost hRwl hBwl hFc g10; wr_omega
  have hA1 : a1 + 15 * idx.R.map.F + 33 * idx.cell.ports.length + 1 < 2 ^ w := by
    clear * - ha1 hcw hcost hRwl hBwl hFc hmxb g10; wr_omega
  have hA2 : a2 + 15 * idx.child.map.F + 33 * idx.cell.ports.length + 1 < 2 ^ w := by
    clear * - ha1 ha2 hcw hcost hRwl hBwl hFc hmxb g10; wr_omega
  have hlen : 1 + 4 * (idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length)) + 1 +
      (surfHostOut idx.R.cells idx.i₀ (NodeMap.pasteInLN (idx.R.map.rimFold csL) ⟨_, hx₁⟩)
        idx.R.cells.length).length +
      (surfChildOut idx.B.cells idx.vEmb idx.eEmb (NodeMap.pasteInRN (idx.R.map.rimFold csL)
        (idx.child.map.rimFold csL_1) ⟨_, hx₁⟩ ⟨_, hx₂⟩) idx.B.cells.length).length ≤
      4 * (idx.R.map.F + 4 * idx.cell.ports.length +
        (idx.child.map.F + 4 * idx.cell.ports.length)) + idx.R.words.length +
        idx.B.encode.length + 2 := by
    clear * - hHl hCl hRwl hBwl hFc; wr_omega
  have hO : out + (4 * (idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length)) + idx.R.words.length +
      idx.B.encode.length + 2) < 2 ^ w := by
    clear * - ha1 ha2 hout hcw hcost hRwl hBwl hFc hmxb g10; wr_omega
  have hC : idx.R.cells.length + idx.B.cells.length < 2 ^ w := by
    clear * - hfl1 hfl2 hRwl hBwl hcw hcost; wr_omega
  sep_step from (pcTailIdxOf idx csL csL_1 idx.cell.ports.length hx₁ hx₂
    (4 * (idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length)) + idx.R.words.length +
      idx.B.encode.length + 2))
  rw [hwords] at hk ⊢
  have hWl := pcTailIdx_out_length_le (pcTailIdxOf idx csL csL_1 idx.cell.ports.length hx₁ hx₂
    (4 * (idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length)) + idx.R.words.length +
      idx.B.encode.length + 2))
  rw [hwords] at hWl
  dsimp only [pcTailIdxOf, pcSideOf] at hWl
  sep_step
  sep_step
  subst hk
  have hW2 : out + (cellPasteWords idx csL csL_1).length ≤ out + 4 * (idx.R.map.F +
      4 * idx.cell.ports.length + (idx.child.map.F + 4 * idx.cell.ports.length)) +
      idx.R.words.length + idx.B.encode.length + 2 := by
    clear * - hWl hlen; wr_omega
  -- drop large hypotheses no longer needed before the final arithmetic steps
  clear hwords hWl hlen hRex hBex hK hN hA1 hA2 hO hC t1 t2 t3 t4 t5 t6 hb1 hb2 hn1le hn2le
    hHl hCl hx₁ hx₂ hc₁ hc₂ hL₁ hL₂ h_1 h_2 h_3 h_4 hRW hBW' hRdrop hBdrop hRv hBv
    hnd' hpt2' hnd hpt2 hport hvE hface happ hBo hBapp hpre hce
  sep_apply (pc_side_block (idx.R.map.rimFold csL) (idx.R.map.F + 2) idx.cell.ports.length
    idx.R.map.F a1)
  sep_apply (pc_side_block (idx.child.map.rimFold csL_1) (idx.child.map.F + 2)
    idx.cell.ports.length idx.child.map.F a2)
  sep_apply (surf_head_block (d := hp_1 + 2) (a1 := a1) (a2 := a2) (out := out)
    (D := tab (List.foldl max 0 idx.cell.ports + 2) (surfDictKey idx.cell.ports))
    (S1 := 15 * idx.R.map.F + 33 * idx.cell.ports.length + 1)
    (S2 := 15 * idx.child.map.F + 33 * idx.cell.ports.length + 1)
    (by simp only [tab, List.length_map, List.length_range]; wr_omega) (by wr_omega) (by wr_omega))
  sep_apply (surf_out_block out (cellPasteWords idx csL csL_1) _)
  have hW3 : out + 4 * (idx.R.map.F + 4 * idx.cell.ports.length + (idx.child.map.F +
      4 * idx.cell.ports.length)) + idx.R.words.length + idx.B.encode.length + 2 ≤
      hp_1 + idx.cost 10000 := by wr_omega
  have hpc1 : pcPrepCost idx.R.map.F idx.cell.ports.length =
      2000 * idx.R.map.F + 2000 * idx.cell.ports.length + 2000 := rfl
  have hpc2 : pcPrepCost idx.child.map.F idx.cell.ports.length =
      2000 * idx.child.map.F + 2000 * idx.cell.ports.length + 2000 := rfl
  sep_step

/-- The paste into a cell (`cellPasteSpec`): read the number of flags of the host, find the cell
`i0` (`pcLocate`), read its number of terminals and its face, find its largest terminal (`pcMax`),
read the number of flags, the outer flag and the number of cells of the child, and do the rest in
`pcPasteBack`. -/
wram_def pcPaste (locate maxp back : ℕ)
    (rp, rlen, i0, zp, zlen, bp, blen, vp, vlen, ep, elen, hp) {
  f1 := mem[rp]
  nc1 := mem[rp + 1 + 4 * f1]
  q := locate(rp, 4 * f1 + 2, i0)
  m := mem[rp + q]
  b := mem[rp + q + m + 1]
  c := mem[rp + q + m + b + 2]
  f0 := mem[rp + q + m + b + c + 3]
  mx := maxp(rp + q + 1, m)
  f2 := mem[bp]
  ou := mem[bp + 1 + 4 * f2]
  nc2 := mem[bp + 2 + 4 * f2]
  v := back(rp, rlen, i0, bp, blen, vp, vlen, ep, elen, hp, f1, nc1, q, m, f0, mx, f2, ou, nc2)
  return v
}

set_option maxHeartbeats 2000000 in
theorem pcPaste_meets {w : ℕ} {p : Program} {f locate maxp back : ℕ}
    (hp : p.procs[f]? = some (pcPaste locate maxp back))
    (hloc : Meets w p locate ((pcLocateSpec w).withCost fun x _ => 60 * x.2.2.2 + 10))
    (hmax : Meets w p maxp ((pcMaxSpec w).withCost fun x _ => 22 * x.2.2 + 15))
    (hback : Meets w p back ((pcBackSpec w).withCost fun idx _ => idx.cost 9500)) :
    Meets w p f (cellPasteSpec w 10000) := by
  sep_enter idx with hpre hrw hzw hbw hvw hew hcw
  obtain ⟨-, hi, h4, -, -⟩ := id hpre
  have hce := idx.cell_eq hi
  rw [← hce] at h4
  obtain ⟨hRW, hnc1, hRdrop⟩ := surf_rwords idx.R idx.vEmb
  obtain ⟨hBW, hou, hnc2, -⟩ := surf_bwords idx.B idx.vEmb idx.eEmb
  have hRl := surf_encode_length idx.R.map
  have hBl := surf_encode_length idx.B.map
  have hRwl : idx.R.words.length = 1 + 4 * idx.R.map.F + 1 +
      (idx.R.cells.flatMap Cell.encode).length := by
    simp [SurfaceRendition.words, hRl]
    wr_omega
  have hBwl : idx.B.encode.length = 1 + 4 * idx.B.map.F + 2 +
      (idx.B.cells.flatMap Cell.encode).length + 1 := by
    simp [Rendition.encode, hBl]
    wr_omega
  have hFc : idx.child.map.F = idx.B.map.F := rfl
  have hcost : idx.cost 10000 = 10000 * (idx.R.words.length + idx.Z.length +
      idx.B.encode.length + idx.vEmb.length + idx.eEmb.length + idx.labBound + 1) := rfl
  have hcost' : idx.cost 9500 = 9500 * (idx.R.words.length + idx.Z.length +
      idx.B.encode.length + idx.vEmb.length + idx.eEmb.length + idx.labBound + 1) := rfl
  have hfl1 := surf_cells_length_le idx.R.cells
  have hq := surf_drop_cells hRdrop idx.i₀
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc, ← hce] at hq
  obtain ⟨g1, g2, g3, g4, -, g6, -, -, -, g10⟩ := surf_cell_read hq
  clear hq
  sep_step
  obtain rfl : f1 = idx.R.map.F := hf1.trans (surf_getElem_of_getD hRW.1 rfl (by wr_omega))
  sep_step
  obtain rfl : nc1 = idx.R.cells.length :=
    hnc1_1.trans (surf_getElem_of_getD hnc1 (by wr_omega) (by wr_omega))
  sep_step from (idx.R.words, 4 * idx.R.map.F + 2, idx.R.cells, idx.i₀)
  subst hq
  sep_step
  obtain rfl : m = idx.cell.ports.length := hm.trans (surf_getElem_of_getD g1 rfl (by wr_omega))
  sep_step
  obtain rfl : b = idx.cell.verts.length :=
    hb.trans (surf_getElem_of_getD g2 (by wr_omega) (by wr_omega))
  sep_step
  obtain rfl : c = idx.cell.edges.length :=
    hc.trans (surf_getElem_of_getD g3 (by wr_omega) (by wr_omega))
  sep_step
  obtain rfl : f0 = idx.cell.face := hf0.trans (surf_getElem_of_getD g4 (by wr_omega) (by wr_omega))
  sep_step from (idx.R.words, 4 * idx.R.map.F + 2 +
    ((idx.R.cells.take idx.i₀).flatMap Cell.encode).length + 1, idx.cell.ports.length)
  obtain rfl : rPtr = base := by wr_omega
  rw [g6] at hmx
  subst hmx
  sep_step
  obtain rfl : f2 = idx.child.map.F := hf2.trans (surf_getElem_of_getD hBW.1 rfl (by wr_omega))
  sep_step
  obtain rfl : ou = idx.B.outer := hou_1.trans (surf_getElem_of_getD hou (by wr_omega) (by wr_omega))
  sep_step
  obtain rfl : nc2 = idx.B.cells.length :=
    hnc2_1.trans (surf_getElem_of_getD hnc2 (by wr_omega) (by wr_omega))
  sep_step from idx
  sep_step
  all_goals wr_omega

/-! ### The module -/

/-- The procedures of the paste into a cell, with names that start with `pc:`. The entry is
`"pc:paste"`. -/
def cellPasteMod : Module String :=
  ⟨[("pc:paste", fun i => pcPaste (i "pc:locate") (i "pc:max") (i "pc:back")),
    ("pc:back", fun i => pcPasteBack (i "pc:dict") (i "pc:prepAt") (i "pc:tail")),
    ("pc:locate", fun _ => pcLocate),
    ("pc:max", fun _ => pcMax),
    ("pc:dict", fun _ => pcDict),
    ("pc:prepAt", fun i => pcPrepAt (i "pc:prep")),
    ("pc:prep", fun i => pcPrep (i "pc:load") (i "pc:corners") (i "pc:rimfold") (i "pc:mark")
      (i "pc:rank")),
    ("pc:load", fun _ => pcLoad),
    ("pc:corners", fun i => pcCorners (i "pc:period") (i "pc:scan")),
    ("pc:period", fun _ => pcPeriod),
    ("pc:scan", fun i => pcScan (i "pc:key") (i "pc:step") (i "pc:chain")),
    ("pc:key", fun _ => pcKey),
    ("pc:step", fun _ => pcStep),
    ("pc:chain", fun _ => pcChain),
    ("pc:rimfold", fun i => pcRimFold (i "pc:addEdge")),
    ("pc:addEdge", fun _ => pcAddEdge),
    ("pc:mark", fun _ => pcMark),
    ("pc:rank", fun _ => pcRank),
    ("pc:tail", fun i => pcPasteTail (i "pc:emitMap") (i "pc:hostCells") (i "pc:childCells")),
    ("pc:emitMap", fun i => pcEmitMap (i "pc:emitA") (i "pc:emitT2") (i "pc:emitL")),
    ("pc:emitA", fun _ => pcEmitA),
    ("pc:emitT2", fun _ => pcEmitT2),
    ("pc:emitL", fun _ => pcEmitL),
    ("pc:hostCells", fun i => pcHostCells (i "pc:copy")),
    ("pc:copy", fun _ => WordRAM.Std.copySlice),
    ("pc:childCells", fun i => pcChildCells (i "pc:encmap")),
    ("pc:encmap", fun i => pcEncMap (i "pc:mapcopy")),
    ("pc:mapcopy", fun _ => pcMapCopy)]⟩

theorem cellPasteMod_noRand : cellPasteMod.NoRand := by
  unfold cellPasteMod; wram_no_rand

theorem cellPasteMod_names_nodup : cellPasteMod.names.Nodup := by
  fast_names_nodup

/-- The preparation of one map (`pcPrepAt`) in a program that places `cellPasteMod`. -/
theorem cellPasteMod_prepAt_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : cellPasteMod.Placed p idx) :
    Meets w p (idx "pc:prepAt") ((pcPrepAtSpec w).withCost fun x _ =>
      pcPrepCost x.1.F x.2.2.2.2.2.1.length + 100) := by
  have hKey := pcKey_meets (w := w)
    (hpl.get (n := "pc:key") (b := fun _ => pcKey) (by first | mem_step | simp [cellPasteMod]))
  have hStep := pcStep_meets (w := w)
    (hpl.get (n := "pc:step") (b := fun _ => pcStep) (by first | mem_step | simp [cellPasteMod]))
  have hChain := pcChain_meets (w := w)
    (hpl.get (n := "pc:chain") (b := fun _ => pcChain) (by first | mem_step | simp [cellPasteMod]))
  have hScan := pcScan_meets (hpl.get (n := "pc:scan")
    (b := fun i => pcScan (i "pc:key") (i "pc:step") (i "pc:chain")) (by first | mem_step | simp [cellPasteMod]))
    hKey hStep hChain
  have hPeriod := pcPeriod_meets (w := w)
    (hpl.get (n := "pc:period") (b := fun _ => pcPeriod) (by first | mem_step | simp [cellPasteMod]))
  have hCorners := pcCorners_meets (hpl.get (n := "pc:corners")
    (b := fun i => pcCorners (i "pc:period") (i "pc:scan")) (by first | mem_step | simp [cellPasteMod]))
    hPeriod hScan
  have hLoad := pcLoad_meets (w := w)
    (hpl.get (n := "pc:load") (b := fun _ => pcLoad) (by first | mem_step | simp [cellPasteMod]))
  have hAdd := pcAddEdge_meets (w := w)
    (hpl.get (n := "pc:addEdge") (b := fun _ => pcAddEdge) (by first | mem_step | simp [cellPasteMod]))
  have hRim := pcRimFold_meets (hpl.get (n := "pc:rimfold")
    (b := fun i => pcRimFold (i "pc:addEdge")) (by first | mem_step | simp [cellPasteMod])) hAdd
  have hMark := pcMark_meets (w := w)
    (hpl.get (n := "pc:mark") (b := fun _ => pcMark) (by first | mem_step | simp [cellPasteMod]))
  have hRank := pcRank_meets (w := w)
    (hpl.get (n := "pc:rank") (b := fun _ => pcRank) (by first | mem_step | simp [cellPasteMod]))
  have hPrep := pcPrep_meets (hpl.get (n := "pc:prep")
    (b := fun i => pcPrep (i "pc:load") (i "pc:corners") (i "pc:rimfold") (i "pc:mark")
      (i "pc:rank")) (by first | mem_step | simp [cellPasteMod])) hLoad hCorners hRim hMark hRank
  exact pcPrepAt_meets (hpl.get (n := "pc:prepAt") (b := fun i => pcPrepAt (i "pc:prep"))
    (by first | mem_step | simp [cellPasteMod])) hPrep

/-- The tail (`pcPasteTail`) in a program that places `cellPasteMod`. -/
theorem cellPasteMod_tail_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : cellPasteMod.Placed p idx) :
    Meets w p (idx "pc:tail") ((pcTailSpec w).withCost fun x _ => 300 * (x.s1.K + x.s2.K) +
      40 * (x.cells1.flatMap Cell.encode).length + 70 * x.cells1.length +
      40 * (x.cells2.flatMap Cell.encode).length + 300 * x.cells2.length + 500) := by
  have hA := pcEmitA_meets (w := w)
    (hpl.get (n := "pc:emitA") (b := fun _ => pcEmitA) (by first | mem_step | simp [cellPasteMod]))
  have hT := pcEmitT2_meets (w := w)
    (hpl.get (n := "pc:emitT2") (b := fun _ => pcEmitT2) (by first | mem_step | simp [cellPasteMod]))
  have hL := pcEmitL_meets (w := w)
    (hpl.get (n := "pc:emitL") (b := fun _ => pcEmitL) (by first | mem_step | simp [cellPasteMod]))
  have hEmit := pcEmitMap_meets (hpl.get (n := "pc:emitMap")
    (b := fun i => pcEmitMap (i "pc:emitA") (i "pc:emitT2") (i "pc:emitL"))
    (by first | mem_step | simp [cellPasteMod])) hA hT hL
  have hCopy := WordRAM.Std.copySlice_meets (w := w)
    (hpl.get (n := "pc:copy") (b := fun _ => WordRAM.Std.copySlice) (by first | mem_step | simp [cellPasteMod]))
  have hHost := pcHostCells_meets (hpl.get (n := "pc:hostCells")
    (b := fun i => pcHostCells (i "pc:copy")) (by first | mem_step | simp [cellPasteMod])) hCopy
  have hMapCopy := pcMapCopy_meets (w := w)
    (hpl.get (n := "pc:mapcopy") (b := fun _ => pcMapCopy) (by first | mem_step | simp [cellPasteMod]))
  have hEnc := pcEncMap_meets (hpl.get (n := "pc:encmap")
    (b := fun i => pcEncMap (i "pc:mapcopy")) (by first | mem_step | simp [cellPasteMod])) hMapCopy
  have hChild := pcChildCells_meets (hpl.get (n := "pc:childCells")
    (b := fun i => pcChildCells (i "pc:encmap")) (by first | mem_step | simp [cellPasteMod])) hEnc
  exact pcPasteTail_meets (hpl.get (n := "pc:tail")
    (b := fun i => pcPasteTail (i "pc:emitMap") (i "pc:hostCells") (i "pc:childCells"))
    (by first | mem_step | simp [cellPasteMod])) hEmit hHost hChild

/-- **The program of the paste into a cell** (Lemma 10.1): the
module `cellPasteMod` with the entry `"pc:paste"` meets `cellPasteSpec w 10000`, so it pastes in
time and space `10000` times the length of the input plus the size of the table of labels. -/
theorem cellPasteContract : CellPasteContract := by
  refine ⟨10000, cellPasteMod, "pc:paste", cellPasteMod_noRand, cellPasteMod_names_nodup,
    by simp [cellPasteMod, Module.names], fun w p idx hpl => ?_⟩
  exact pcPaste_meets (hpl.get (n := "pc:paste")
    (b := fun i => pcPaste (i "pc:locate") (i "pc:max") (i "pc:back")) (by first | mem_step | simp [cellPasteMod]))
    (pcLocate_meets (hpl.get (n := "pc:locate") (b := fun _ => pcLocate) (by first | mem_step | simp [cellPasteMod])))
    (pcMax_meets (hpl.get (n := "pc:max") (b := fun _ => pcMax) (by first | mem_step | simp [cellPasteMod])))
    (pcPasteBack_meets (hpl.get (n := "pc:back")
      (b := fun i => pcPasteBack (i "pc:dict") (i "pc:prepAt") (i "pc:tail"))
      (by first | mem_step | simp [cellPasteMod]))
      (pcDict_meets (hpl.get (n := "pc:dict") (b := fun _ => pcDict) (by first | mem_step | simp [cellPasteMod])))
      (cellPasteMod_prepAt_meets hpl) (cellPasteMod_tail_meets hpl))

end MinorDecomp

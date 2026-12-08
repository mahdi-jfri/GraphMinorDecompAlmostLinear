module

public import MinorDecomp.Dyn.WramDynLayout
public import MinorDecomp.Dyn.WramDynInitMath
import MinorDecomp.Wram.FastArithHook

/-!
# The representation of a colored graph in memory

`DynMSO2Contract` (`Dyn/Contract.lean`) asks for an assertion `Rep hp cap b s rem` that holds the
colored graph `s` in the block `[hp, hp + cap)`, with handle `b`. It must not owe credits, and it
must own the whole block. This file defines it as `dynRep`.

The structure keeps the steady-state invariant for some valid tree decomposition `D` of `s`: the
memory `DynTDCoreHeap` with valid contents (`DynTDCoreValid`, `WramDynLayout.lean`), fewer than
`leanShrinkThreshLin M k s.n` nodes, height less than `leanHeightLimitLin M k s.n`, and a zero
prefix of the scratch arena. It owns the header, the arrays and the scratch arena, and the cells
between them. It also holds `C_pot * tdPotential ℓ D` credits, which pay for the slow operations
later, and `Assn.gc`, which takes the credits an operation does not use.

To show that `dynRep` owns the whole block, we fix where the arrays lie. The layout is the one
of `dynInit`:

* the 36-word header at `b = hp`;
* the output of the compiler of the formula, with the acceptance table of the automaton at
  `pWitAcc` inside it;
* the arrays from `pPar` on, one after another in the order of the header, each of the size the
  invariant gives;
* the scratch arena at `pScr`, then the rest of the block.

`DynHdr.PackedAt hp cap` says this, using only the fields of the header. Since an operation keeps
these fields (`DynHdr.FixedEq`), it keeps the layout (`DynHdr.PackedAt.of_fixedEq`). The three
results used later are `dynRep_noDebt`, `dynRep_le_block` and `dynRep_intro`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD MinorDecomp.Mso

/-! ## The layout -/

/-- The length of the context of the witness automaton at `pWitCtx` (`witCtxList`): eight
numbers, the colors of the `n` vertices, and the table of the automaton. -/
def dynWitCtxWords (h : DynHdr) : ℕ :=
  8 + h.n + treeAlphabetSize h.ell_aut (2 ^ h.numColors) 1 * 2 * h.Q * h.Q

/-- The layout of the structure in the block `[hp, hp + cap)`, after the 36-word header at `hp`.
The acceptance table (`h.Q` words) lies after the header and before `pPar`. The arrays follow one
another from `pPar` to the end of the scratch arena, which lies in the block. -/
structure DynHdr.PackedAt (h : DynHdr) (hp cap : ℕ) : Prop where
  acc_lo : hp + 36 ≤ h.pWitAcc
  acc_hi : h.pWitAcc + h.Q ≤ h.pPar
  left : h.pLeft = h.pPar + h.cap
  right : h.pRight = h.pLeft + h.cap
  bagLen : h.pBagLen = h.pRight + h.cap
  bag : h.pBag = h.pBagLen + h.cap
  edges : h.pEdges = h.pBag + h.cap * h.B
  dep : h.pDep = h.pEdges + h.cap * (h.B * h.B)
  height : h.pHeight = h.pDep + h.cap
  size : h.pSize = h.pHeight + h.cap
  cmp : h.pCmp = h.pSize + h.cap
  top : h.pTop = h.pCmp + h.cap
  clState : h.pClState = h.pTop + h.n
  witState : h.pWitState = h.pClState + h.cap * h.Scl
  clCtx : h.pClCtx = h.pWitState + h.cap * h.Swit
  witCtx : h.pWitCtx = h.pClCtx + 2
  free : h.pFree = h.pWitCtx + dynWitCtxWords h
  scr : h.pScr = h.pFree + h.cap
  zero_le : dynScrZeroWords h ≤ h.scrSize
  end_le : h.pScr + h.scrSize ≤ hp + cap

/-- An operation keeps the fixed fields of the header, so it keeps the layout. -/
theorem DynHdr.PackedAt.of_fixedEq {h h' : DynHdr} {hp cap : ℕ} (hf : h'.FixedEq h)
    (hpk : h.PackedAt hp cap) : h'.PackedAt hp cap := by
  obtain ⟨hn, -, hnc, hell, hB, -, hcap, -, -, -, hScl, hSwit, hQ, hPar, hLeft, hRight, hBagLen,
    hBag, hEdges, hDep, hHeight, hSize, hCmp, hTop, hClState, hWitState, hClCtx, hWitCtx,
    hWitAcc, hFree, hScr, hScrSize, -⟩ := hf
  have hz : dynScrZeroWords h' = dynScrZeroWords h := by
    unfold dynScrZeroWords; rw [hn, hcap]
  have hw : dynWitCtxWords h' = dynWitCtxWords h := by
    unfold dynWitCtxWords; rw [hn, hell, hnc, hQ]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20⟩ := hpk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← hn, ← hB, ← hcap, ← hScl, ← hSwit, ← hQ, ← hPar, ← hLeft,
      ← hRight, ← hBagLen, ← hBag, ← hEdges, ← hDep, ← hHeight, ← hSize, ← hCmp, ← hTop,
      ← hClState, ← hWitState, ← hClCtx, ← hWitCtx, ← hWitAcc, ← hFree, ← hScr, ← hScrSize,
      hz, hw] <;>
    assumption

/-- The cells of the block that the invariant does not own: the output of the compiler around
the acceptance table, and the rest of the block after the scratch arena. -/
def dynRepGaps (hp cap : ℕ) (h : DynHdr) : Assn :=
  Assn.block (hp + 36) (h.pWitAcc - (hp + 36)) *
  Assn.block (h.pWitAcc + h.Q) (h.pPar - (h.pWitAcc + h.Q)) *
  Assn.block (h.pScr + h.scrSize) (hp + cap - (h.pScr + h.scrSize))

/-! ## The representation -/

/-- **The representation of the colored graph `s` in the block `[hp, hp + cap)`**, with handle
`b`, for the formula `φ`, the treewidth bound `k`, the linear factor `M` of `[Lean]` and the
word size `w`. It is the steady-state invariant for some decomposition `D` (with its parts
written out, so that the layout can name the arrays), the cells of `dynRepGaps`, the credits
`Cpot * tdPotential ℓ D` for `ℓ = leanDynWidth k`, and `Assn.gc`. The handle is `hp`, the layout
is `DynHdr.PackedAt hp cap`, the scratch arena has the size `h.scrSize = dynInitScrSize M k s.n`
and end `h.pScr + h.scrSize ≤ hp + dynInitSpace M k numColors φ s.n` allocated by `dynInit`, and
`hp + wsNeed s.n` fits in a word, for the bound `wsNeed` that the operations need. The number `_rem`
of operations left does not matter, since the space does not grow. -/
noncomputable def dynRep {numColors : ℕ} (w M k Cpot : ℕ) (φ : MSO2Formula numColors)
    (wsNeed : ℕ → ℕ) (hp cap b : ℕ) (s : ColoredGraph numColors) (_rem : ℕ) : Assn :=
  ⨆ (m : ℕ) (D : AnnotatedTD (Fin m)) (h : DynHdr) (a : DynTDArrays) (nid : Fin m → ℕ),
    ⌜b = hp ∧ hp + wsNeed s.n < 2 ^ w ∧ h.PackedAt hp cap ∧
      h.scrSize = dynInitScrSize M k s.n ∧
      h.pScr + h.scrSize ≤ hp + dynInitSpace M k numColors φ s.n ∧
      DynTDCoreValid M k φ h a s D nid ∧
      m < leanShrinkThreshLin M k s.n ∧
      D.tree.height D.tree.root < leanHeightLimitLin M k s.n⌝ *
    DynTDCoreHeap b h a s φ *
    Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
    Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
    dynRepGaps hp cap h *
    $ ((Cpot * tdPotential (leanDynWidth k) D.toRootedTD : ℕ) : ℤ) *
    Assn.gc

/-- **Making the representation.** The memory of the steady-state invariant for `D` at `hp`, the
cells of `dynRepGaps` and the credits give `dynRep`, when the facts of `dynRep` hold. -/
theorem dynRep_intro {numColors : ℕ} {w M k Cpot : ℕ} {φ : MSO2Formula numColors}
    {wsNeed : ℕ → ℕ} {hp cap : ℕ} {s : ColoredGraph numColors} {rem m : ℕ}
    {D : AnnotatedTD (Fin m)} {h : DynHdr} {a : DynTDArrays} {nid : Fin m → ℕ}
    (hws : hp + wsNeed s.n < 2 ^ w) (hpk : h.PackedAt hp cap)
    (hscr : h.scrSize = dynInitScrSize M k s.n)
    (hend : h.pScr + h.scrSize ≤ hp + dynInitSpace M k numColors φ s.n)
    (hv : DynTDCoreValid M k φ h a s D nid) (hm : m < leanShrinkThreshLin M k s.n)
    (hh : D.tree.height D.tree.root < leanHeightLimitLin M k s.n) :
    DynTDCoreHeap hp h a s φ * Assn.list h.pScr (List.replicate (dynScrZeroWords h) 0) *
        Assn.block (h.pScr + dynScrZeroWords h) (h.scrSize - dynScrZeroWords h) *
        dynRepGaps hp cap h * $ ((Cpot * tdPotential (leanDynWidth k) D.toRootedTD : ℕ) : ℤ) ≤
      dynRep w M k Cpot φ wsNeed hp cap hp s rem := by
  unfold dynRep
  refine le_trans ?_ (le_iSup_of_le m (le_iSup_of_le D (le_iSup_of_le h
    (le_iSup_of_le a (le_iSup_of_le nid le_rfl)))))
  rw [show (hp = hp ∧ hp + wsNeed s.n < 2 ^ w ∧ h.PackedAt hp cap ∧
      h.scrSize = dynInitScrSize M k s.n ∧
      h.pScr + h.scrSize ≤ hp + dynInitSpace M k numColors φ s.n ∧
      DynTDCoreValid M k φ h a s D nid ∧ m < leanShrinkThreshLin M k s.n ∧
      D.tree.height D.tree.root < leanHeightLimitLin M k s.n) ↔ True from
    iff_true_intro ⟨rfl, hws, hpk, hscr, hend, hv, hm, hh⟩, Assn.pure_true, one_mul]
  exact Assn.le_mul_gc _

/-! ## The representation owns the block -/

/-- A product of blocks, one for each pair `(address, size)`. -/
private def dynBlocks : List (ℕ × ℕ) → Assn
  | [] => 1
  | (a, n) :: ps => Assn.block a n * dynBlocks ps

/-- Each block starts where the one before it ends. -/
private def dynAdj : List (ℕ × ℕ) → Prop
  | [] => True
  | [_] => True
  | (a, n) :: (b, k) :: ps => b = a + n ∧ dynAdj ((b, k) :: ps)

/-- The end of the last block, for the first block `(a, n)` and the blocks `ps` after it. -/
private def dynEnd : ℕ → ℕ → List (ℕ × ℕ) → ℕ
  | a, n, [] => a + n
  | _, _, (b, k) :: ps => dynEnd b k ps

/-- The last block does not end before the first one starts. -/
private theorem le_dynEnd : ∀ (ps : List (ℕ × ℕ)) (a n : ℕ), dynAdj ((a, n) :: ps) →
    a + n ≤ dynEnd a n ps
  | [], _, _, _ => le_rfl
  | (b, k) :: ps, a, n, h => by
    obtain ⟨hb, hps⟩ := h
    have := le_dynEnd ps b k hps
    simp only [dynEnd]
    wr_omega

/-- **Blocks that follow one another make one block**, from the start of the first to the end of
the last, by `Assn.block_add` on each step. -/
private theorem dynBlocks_eq : ∀ (ps : List (ℕ × ℕ)) (a n : ℕ), dynAdj ((a, n) :: ps) →
    dynBlocks ((a, n) :: ps) = Assn.block a (dynEnd a n ps - a)
  | [], a, n, _ => by simp [dynBlocks, dynEnd]
  | (b, k) :: ps, a, n, h => by
    obtain ⟨hb, hps⟩ := h
    have hle := le_dynEnd ps b k hps
    subst hb
    rw [dynBlocks.eq_2, dynBlocks_eq ps (a + n) k hps, ← Assn.block_add]
    simp only [dynEnd]
    exact congrArg (Assn.block a) (by wr_omega)

/-- The blocks of the layout, in the order of the memory. -/
private def dynLayoutBlocks (hp cap : ℕ) (h : DynHdr) : List (ℕ × ℕ) :=
  [(hp, 36), (hp + 36, h.pWitAcc - (hp + 36)), (h.pWitAcc, h.Q),
    (h.pWitAcc + h.Q, h.pPar - (h.pWitAcc + h.Q)), (h.pPar, h.cap), (h.pLeft, h.cap),
    (h.pRight, h.cap), (h.pBagLen, h.cap), (h.pBag, h.cap * h.B),
    (h.pEdges, h.cap * (h.B * h.B)), (h.pDep, h.cap), (h.pHeight, h.cap), (h.pSize, h.cap),
    (h.pCmp, h.cap), (h.pTop, h.n), (h.pClState, h.cap * h.Scl),
    (h.pWitState, h.cap * h.Swit), (h.pClCtx, 2), (h.pWitCtx, dynWitCtxWords h),
    (h.pFree, h.cap), (h.pScr, dynScrZeroWords h),
    (h.pScr + dynScrZeroWords h, h.scrSize - dynScrZeroWords h),
    (h.pScr + h.scrSize, hp + cap - (h.pScr + h.scrSize))]

/-- The blocks of the layout make the block `[hp, hp + cap)`: they follow one another from `hp`
by `DynHdr.PackedAt`, and their sizes add up to `cap`. -/
private theorem dynLayoutBlocks_eq {hp cap : ℕ} {h : DynHdr} (hpk : h.PackedAt hp cap) :
    dynBlocks (dynLayoutBlocks hp cap h) = Assn.block hp cap := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20⟩ := hpk
  unfold dynLayoutBlocks
  refine (dynBlocks_eq _ hp 36 ?_).trans ?_
  · simp only [dynAdj, and_true]
    generalize dynWitCtxWords h = cw at h17 ⊢
    generalize dynScrZeroWords h = zw at h19 ⊢
    exact ⟨trivial, by wr_omega, trivial, by wr_omega, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, trivial, by wr_omega⟩
  · simp only [dynEnd]
    exact congrArg (Assn.block hp) (by wr_omega)

/-- **The representation owns the block `[hp, hp + cap)`.** Each array has the size that the
invariant gives (`FlatTD.WellSized` and the parameters of the header), so it lies in the block
that the layout gives it. These blocks and the gaps follow one another from `hp`, so they make
the block `[hp, hp + cap)` (`dynLayoutBlocks_eq`). The credits are not negative, so `Assn.gc` takes
them. -/
theorem dynRep_le_block {numColors : ℕ} (w M k Cpot : ℕ) (φ : MSO2Formula numColors)
    (wsNeed : ℕ → ℕ) (hp cap b : ℕ) (s : ColoredGraph numColors) (rem : ℕ) :
    dynRep w M k Cpot φ wsNeed hp cap b s rem ≤ Assn.block hp cap * Assn.gc := by
  unfold dynRep
  refine iSup_le fun m => iSup_le fun D => iSup_le fun h => iSup_le fun a => iSup_le fun nid => ?_
  simp only [mul_assoc]
  rw [Assn.pure_mul_le]
  rintro ⟨hb, -, hpk, -, -, hv, -, -⟩
  subst b
  obtain ⟨hn, hk, hnc, hell, hB, -, -, -, -, -, hScl, hSwit, hQ, -⟩ := hv.params
  have hcl := hv.clRep.wellSized
  have hwl := hv.witRep.wellSized
  have hpar : a.par.length = h.cap := hcl.2.1
  have hleft : a.left.length = h.cap := hcl.2.2.1
  have hright : a.right.length = h.cap := hcl.2.2.2.1
  have hbagLen : a.bagLen.length = h.cap := hcl.2.2.2.2.1
  have hbag : a.bag.length = h.cap * h.B := by
    rw [hB]; exact hcl.2.2.2.2.2.1
  have hedges : a.edges.length = h.cap * (h.B * h.B) := by
    rw [hB]; exact hcl.2.2.2.2.2.2.1
  have hheight : a.height.length = h.cap := hcl.2.2.2.2.2.2.2.1
  have hsize : a.size.length = h.cap := hcl.2.2.2.2.2.2.2.2.1
  have hcmp : a.cmp.length = h.cap := hcl.2.2.2.2.2.2.2.2.2.1
  have htop : a.top.length = h.n := by
    rw [hn]; exact hcl.2.2.2.2.2.2.2.2.2.2.1
  have hclS : a.clState.length = h.cap * h.Scl := by
    rw [hScl]; exact hcl.2.2.2.2.2.2.2.2.2.2.2
  have hwitS : a.witState.length = h.cap * h.Swit := by
    rw [hSwit]; exact hwl.2.2.2.2.2.2.2.2.2.2.2
  have hctx : (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
      (witnessDTA (dynEllAut h.k) numColors φ)).length =
      dynWitCtxWords h := by
    unfold dynWitCtxWords
    rw [hk, hn, hell, hnc, hQ]
    simp [witCtxList, encodeWitDelta_length]
    wr_omega
  have hacc : (acceptTableList (witnessDTA (dynEllAut h.k) numColors φ)).length = h.Q := by
    rw [hk, hQ]; simp [acceptTableList]
  have hcred : $ ((Cpot * tdPotential (leanDynWidth k) D.toRootedTD : ℕ) : ℤ) * Assn.gc ≤
      Assn.gc :=
    le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by positivity)) le_rfl)
      Assn.gc_mul_gc_le
  unfold DynTDCoreHeap dynRepGaps
  dsimp only
  simp only [mul_assoc]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.list_le_block (DynHdr.toList_length h)) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hpar) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hleft) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hright) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hbagLen) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hbag) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hedges) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hv.dep_len) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hheight) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hsize) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hcmp) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block htop) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hclS) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hwitS) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block (l := [h.cCl, h.ell_aut]) rfl) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hctx) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hacc) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block hv.free_len) <|
    Assn.mul_le_mul_of_le (Assn.list_le_block (List.length_replicate ..)) <|
    Assn.mul_le_mul_of_le le_rfl <| Assn.mul_le_mul_of_le le_rfl <|
    Assn.mul_le_mul_of_le le_rfl <| Assn.mul_le_mul_of_le le_rfl hcred) ?_
  rw [← dynLayoutBlocks_eq hpk]
  apply le_of_eq
  simp only [dynLayoutBlocks, dynBlocks, mul_one]
  ac_rfl

/-- **The representation owes no credits**, since it lies below `Assn.block hp cap * Assn.gc`
(`dynRep_le_block`), which owes none. -/
theorem dynRep_noDebt {numColors : ℕ} (w M k Cpot : ℕ) (φ : MSO2Formula numColors)
    (wsNeed : ℕ → ℕ) (hp cap b : ℕ) (s : ColoredGraph numColors) (rem : ℕ) :
    Assn.NoDebt (dynRep w M k Cpot φ wsNeed hp cap b s rem) :=
  Assn.le_gc_iff.mp <| le_trans (dynRep_le_block w M k Cpot φ wsNeed hp cap b s rem) <|
    le_trans (Assn.mul_le_mul_of_le (Assn.le_gc_iff.mpr (Assn.noDebt_block _ _)) le_rfl)
      Assn.gc_mul_gc_le

end MinorDecomp.Dyn

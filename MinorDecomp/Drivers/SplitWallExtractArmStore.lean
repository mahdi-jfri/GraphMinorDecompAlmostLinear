module

public import MinorDecomp.Drivers.SplitWallExtractFill
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Branch arm storage and degree-2/3 extraction (`SplitWallExtractBranches`)

Implements and verifies `weStoreArm`, `weBranchDeg2`, and `weBranchDeg3` for wall-subdivision
extraction in **Lemma 5.1** (`SplitWallExtractAlgo`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## Section 2: Arm storage and per-branch median/arm computation -/

/-- State of the arm-offset/length tables and flat arm pool. -/
structure WeArmTables where
  a1Off : List ℕ
  a1Len : List ℕ
  a2Off : List ℕ
  a2Len : List ℕ
  pool : List ℕ

/-- Store one arm `(vBuf[0..vLen-1], eBuf[0..vLen-2])` (forward if `revFlag = 0`, reversed otherwise)
into `pool` at `poolPos`, and record `(poolPos, vLen)` into `(a1Off[eIdx], a1Len[eIdx])` if
`side = 0` or `(a2Off[eIdx], a2Len[eIdx])` otherwise. Returns updated `poolPos'`. -/
wram_def weStoreArm (copyP : ℕ)
    (eIdx, side, vBufP, eBufP, vLen, revFlag, poolP, poolPos, a1OffP, a1LenP, a2OffP, a2LenP) {
  if side == 0 {
    mem[a1OffP + eIdx] := poolPos
    mem[a1LenP + eIdx] := vLen
  } else {
    mem[a2OffP + eIdx] := poolPos
    mem[a2LenP + eIdx] := vLen
  }
  poolPos := copyP(vBufP, eBufP, vLen, revFlag, poolP, poolPos)
  return poolPos
}

/-- Input bundle for `weStoreArm`. -/
structure WeStoreArmInput where
  eIdx : ℕ
  side : ℕ
  vBuf : List ℕ
  eBuf : List ℕ
  vLen : ℕ
  revFlag : ℕ
  poolPos : ℕ
  arms : WeArmTables

/-- Specification of `weStoreArm`. -/
def weStoreArmSpec (w : ℕ) : Spec WeStoreArmInput where
  pre := fun s args =>
    ⨆ (vBufP : ℕ) (eBufP : ℕ) (poolP : ℕ) (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ),
      ⌜args = [s.eIdx, s.side, vBufP, eBufP, s.vLen, s.revFlag, poolP, s.poolPos,
          a1OffP, a1LenP, a2OffP, a2LenP] ∧
        s.eIdx < s.arms.a1Off.length ∧
        s.arms.a1Len.length = s.arms.a1Off.length ∧
        s.arms.a2Off.length = s.arms.a1Off.length ∧
        s.arms.a2Len.length = s.arms.a1Off.length ∧
        1 ≤ s.vLen ∧ s.vLen ≤ s.vBuf.length ∧ s.vLen - 1 ≤ s.eBuf.length ∧
        s.poolPos + s.vLen + (s.vLen - 1) ≤ s.arms.pool.length ∧
        s.arms.pool.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list vBufP s.vBuf *
      Assn.list eBufP s.eBuf *
      Assn.list poolP s.arms.pool *
      Assn.list a1OffP s.arms.a1Off *
      Assn.list a1LenP s.arms.a1Len *
      Assn.list a2OffP s.arms.a2Off *
      Assn.list a2LenP s.arms.a2Len
  post := fun s args ret =>
    ⨆ (vBufP : ℕ) (eBufP : ℕ) (poolP : ℕ) (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ)
      (pool' : List ℕ),
      let a1Off' := if s.side = 0 then s.arms.a1Off.set s.eIdx s.poolPos else s.arms.a1Off
      let a1Len' := if s.side = 0 then s.arms.a1Len.set s.eIdx s.vLen else s.arms.a1Len
      let a2Off' := if s.side = 0 then s.arms.a2Off else s.arms.a2Off.set s.eIdx s.poolPos
      let a2Len' := if s.side = 0 then s.arms.a2Len else s.arms.a2Len.set s.eIdx s.vLen
      let stored : Path :=
        if s.revFlag = 0 then ⟨s.vBuf.take s.vLen, s.eBuf.take (s.vLen - 1)⟩
        else reversePath ⟨s.vBuf.take s.vLen, s.eBuf.take (s.vLen - 1)⟩
      ⌜args = [s.eIdx, s.side, vBufP, eBufP, s.vLen, s.revFlag, poolP, s.poolPos,
          a1OffP, a1LenP, a2OffP, a2LenP] ∧
        ret = s.poolPos + s.vLen + (s.vLen - 1) ∧
        pool'.length = s.arms.pool.length ∧
        pool'.take s.poolPos = s.arms.pool.take s.poolPos ∧
        decodePoolArm pool' s.poolPos s.vLen = stored⌝ *
      Assn.list vBufP s.vBuf *
      Assn.list eBufP s.eBuf *
      Assn.list poolP pool' *
      Assn.list a1OffP a1Off' *
      Assn.list a1LenP a1Len' *
      Assn.list a2OffP a2Off' *
      Assn.list a2LenP a2Len'

theorem weStoreArm_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (weStoreArm copyP))
    (hcopy : Meets w p copyP ((weCopyArmFlatSpec w).withCost fun s _ => 130 * s.vLen + 65)) :
    Meets w p f ((weStoreArmSpec w).withCost fun s _ => 135 * s.vLen + 110) := by
  sep_enter s with heIdx ha1L ha2O ha2L hv1 hvB heB hpool hpoolF hw1
  sep_step -- if side == 0
  · sep_step; sep_step; sep_step -- seq_assoc; mem[a1OffP + eIdx] := poolPos; mem[a1LenP + eIdx] := vLen
    sep_step from ⟨s.vBuf, s.eBuf, s.vLen, s.revFlag, s.arms.pool, s.poolPos⟩
      with hlen htake hv he
    sep_run
    simp only [decodePoolArm, reversePath, hv, he]; split_ifs <;> rfl
  · sep_step; sep_step; sep_step -- seq_assoc; mem[a2OffP + eIdx] := poolPos; mem[a2LenP + eIdx] := vLen
    sep_step from ⟨s.vBuf, s.eBuf, s.vLen, s.revFlag, s.arms.pool, s.poolPos⟩
      with hlen htake hv he
    sep_run
    simp only [decodePoolArm, reversePath, hv, he]; split_ifs <;> rfl

/-- What it means for a single branch `u` to have its median and all `cnt` arms validly stored. -/
def BranchSlotOk (J : Graph) (W_row : RowWitness) (Q u : ℕ)
    (_st : WeIncState) (c1Of c2Of : ℕ → ℕ) (med : ℕ) (arms : WeArmTables) (poolPos : ℕ) : Prop :=
  let numE := (elemWallEdgePairs Q).length
  let incU := weIncList Q numE u
  med ∈ (W_row.branches.getD u []).toFinset ∧
  (∀ r (hr : r < incU.length),
    let eIdx := incU[r]'hr
    let uv := (elemWallEdgePairs Q).getD eIdx (0, 0)
    let off := if uv.1 = u then arms.a1Off.getD eIdx 0 else arms.a2Off.getD eIdx 0
    let vLen := if uv.1 = u then arms.a1Len.getD eIdx 0 else arms.a2Len.getD eIdx 0
    let arm := decodePoolArm arms.pool off vLen
    1 ≤ vLen ∧ off + vLen + (vLen - 1) ≤ poolPos ∧
    arm.IsPathIn J {x | x < J.n} {e | e < J.m} ∧
    arm.first = med ∧
    arm.last = (if uv.1 = u then c1Of eIdx else c2Of eIdx) ∧
    ∀ v ∈ arm.verts, v ∈ (W_row.branches.getD u []).toFinset) ∧
  (∀ r₁ (hr₁ : r₁ < incU.length) r₂ (hr₂ : r₂ < incU.length), r₁ ≠ r₂ →
    let e1 := incU[r₁]'hr₁
    let e2 := incU[r₂]'hr₂
    let arm1 := decodePoolArm arms.pool
      (if ((elemWallEdgePairs Q).getD e1 (0, 0)).1 = u then arms.a1Off.getD e1 0 else arms.a2Off.getD e1 0)
      (if ((elemWallEdgePairs Q).getD e1 (0, 0)).1 = u then arms.a1Len.getD e1 0 else arms.a2Len.getD e1 0)
    let arm2 := decodePoolArm arms.pool
      (if ((elemWallEdgePairs Q).getD e2 (0, 0)).1 = u then arms.a1Off.getD e2 0 else arms.a2Off.getD e2 0)
      (if ((elemWallEdgePairs Q).getD e2 (0, 0)).1 = u then arms.a1Len.getD e2 0 else arms.a2Len.getD e2 0)
    ∀ v ∈ arm1.verts, v ∈ arm2.verts → v = med)

/-- Helper: `BranchSlotOk` is preserved when `pool` only changes at `≥ poolPos`, and `(a1, a2)`
only change on entries `(eIdx, side)` NOT belonging to branch `u`. -/
lemma branchSlotOk_mono {J : Graph} {W_row : RowWitness} {Q u : ℕ}
    {st : WeIncState} {c1Of c2Of : ℕ → ℕ} {med : ℕ} {arms arms' : WeArmTables}
    {poolPos poolPos' : ℕ}
    (hok : BranchSlotOk J W_row Q u st c1Of c2Of med arms poolPos)
    (hle : poolPos ≤ poolPos')
    (htake : arms'.pool.take poolPos = arms.pool.take poolPos)
    (ha1 : ∀ eIdx < (elemWallEdgePairs Q).length,
      ((elemWallEdgePairs Q).getD eIdx (0, 0)).1 = u →
      arms'.a1Off.getD eIdx 0 = arms.a1Off.getD eIdx 0 ∧
      arms'.a1Len.getD eIdx 0 = arms.a1Len.getD eIdx 0)
    (ha2 : ∀ eIdx < (elemWallEdgePairs Q).length,
      ((elemWallEdgePairs Q).getD eIdx (0, 0)).1 ≠ u →
      ((elemWallEdgePairs Q).getD eIdx (0, 0)).2 = u →
      arms'.a2Off.getD eIdx 0 = arms.a2Off.getD eIdx 0 ∧
      arms'.a2Len.getD eIdx 0 = arms.a2Len.getD eIdx 0) :
    BranchSlotOk J W_row Q u st c1Of c2Of med arms' poolPos' := by
  have heq_slot : ∀ r (hr : r < (weIncList Q (elemWallEdgePairs Q).length u).length),
      let eIdx := (weIncList Q (elemWallEdgePairs Q).length u)[r]'hr
      let uv := (elemWallEdgePairs Q).getD eIdx (0, 0)
      (if uv.1 = u then arms'.a1Off.getD eIdx 0 else arms'.a2Off.getD eIdx 0) =
        (if uv.1 = u then arms.a1Off.getD eIdx 0 else arms.a2Off.getD eIdx 0) ∧
      (if uv.1 = u then arms'.a1Len.getD eIdx 0 else arms'.a2Len.getD eIdx 0) =
        (if uv.1 = u then arms.a1Len.getD eIdx 0 else arms.a2Len.getD eIdx 0) := by
    intro r hr
    have hmem := List.mem_filter.mp (List.getElem_mem hr)
    have hlt := List.mem_range.mp hmem.1
    have hor : ((elemWallEdgePairs Q).getD ((weIncList Q (elemWallEdgePairs Q).length u)[r]'hr) (0, 0)).1 = u ∨
        ((elemWallEdgePairs Q).getD ((weIncList Q (elemWallEdgePairs Q).length u)[r]'hr) (0, 0)).2 = u := by
      simpa [Bool.or_eq_true, beq_iff_eq] using hmem.2
    dsimp only
    split_ifs with h1
    · exact ha1 _ hlt h1
    · exact ha2 _ hlt h1 (hor.resolve_left h1)
  have harm_eq : ∀ r (hr : r < (weIncList Q (elemWallEdgePairs Q).length u).length),
      let eIdx := (weIncList Q (elemWallEdgePairs Q).length u)[r]'hr
      let uv := (elemWallEdgePairs Q).getD eIdx (0, 0)
      decodePoolArm arms'.pool
        (if uv.1 = u then arms'.a1Off.getD eIdx 0 else arms'.a2Off.getD eIdx 0)
        (if uv.1 = u then arms'.a1Len.getD eIdx 0 else arms'.a2Len.getD eIdx 0) =
      decodePoolArm arms.pool
        (if uv.1 = u then arms.a1Off.getD eIdx 0 else arms.a2Off.getD eIdx 0)
        (if uv.1 = u then arms.a1Len.getD eIdx 0 else arms.a2Len.getD eIdx 0) := by
    intro r hr
    obtain ⟨ho, hl⟩ := heq_slot r hr
    have hb := (hok.2.1 r hr).2.1
    dsimp only at ho hl hb ⊢
    rw [ho, hl]
    exact decodePoolArm_eq_of_take_eq htake hb
  refine ⟨hok.1, fun r hr => ?_, fun r₁ hr₁ r₂ hr₂ hne v hv1 hv2 => ?_⟩
  · obtain ⟨ho, hl⟩ := heq_slot r hr
    have h1 := hok.2.1 r hr
    have ha := harm_eq r hr
    dsimp only at ho hl h1 ha ⊢
    rw [ha, ho, hl]
    exact ⟨h1.1, h1.2.1.trans hle, h1.2.2⟩
  · have ha1' := harm_eq r₁ hr₁
    have ha2' := harm_eq r₂ hr₂
    dsimp only at ha1' ha2' hv1 hv2
    rw [ha1'] at hv1; rw [ha2'] at hv2
    exact hok.2.2 r₁ hr₁ r₂ hr₂ hne v hv1 hv2

/-- Helper: trivial 1-vertex path `⟨[c], []⟩` is a valid path in `J`. -/
lemma trivial_path_ok {J : Graph} {c : ℕ} (hc : c < J.n) :
    (⟨[c], []⟩ : Path).IsPathIn J {x | x < J.n} {e | e < J.m} :=
  ⟨by simp, by simp, rfl, fun v hv => by simp at hv; exact hv ▸ hc, fun i => Fin.elim0 i⟩

/-- Handle a branch `u` of degree `2` after BFS from `r0 = locId[c0]`. -/
wram_def weBranchDeg2 (traceVertP storeP : ℕ)
    (u, bPtr, locIdP, parVP, parEP, vBufP, eBufP, incEP, incSdP, incCP, medP,
     a1OffP, a1LenP, a2OffP, a2LenP, poolP, poolPos) {
  s := u + u + u
  c0 := mem[incCP + s]
  e0 := mem[incEP + s]
  sd0 := mem[incSdP + s]
  mem[medP + u] := c0
  mem[vBufP] := c0
  poolPos := storeP(e0, sd0, vBufP, eBufP, 1, 0, poolP, poolPos, a1OffP, a1LenP, a2OffP, a2LenP)
  c1 := mem[incCP + s + 1]
  e1 := mem[incEP + s + 1]
  sd1 := mem[incSdP + s + 1]
  r0 := mem[locIdP + c0]
  r1 := mem[locIdP + c1]
  vLen := traceVertP(r1, r0, bPtr, parVP, parEP, vBufP, eBufP)
  poolPos := storeP(e1, sd1, vBufP, eBufP, vLen, 1, poolP, poolPos, a1OffP, a1LenP, a2OffP, a2LenP)
  return poolPos
}

/-- Input bundle for `weBranchDeg2` and `weBranchDeg3`. -/
structure WeBranchDegInput where
  J : Graph
  W_row : RowWitness
  Q : ℕ
  u : ℕ
  st : WeIncState
  joinIds : List ℕ
  c1Of : ℕ → ℕ
  c2Of : ℕ → ℕ
  locId : List ℕ
  r0 : ℕ
  vis : List ℕ
  dist : List ℕ
  parV : List ℕ
  parE : List ℕ
  meds : List ℕ
  arms : WeArmTables
  poolPos : ℕ

/-- Specification of `weBranchDeg2`. -/
def weBranchDeg2Spec (w : ℕ) : Spec WeBranchDegInput where
  pre := fun s args =>
    ⨆ (bPtr : ℕ) (locIdP : ℕ) (parVP : ℕ) (parEP : ℕ) (vBufP : ℕ) (eBufP : ℕ)
      (incEP : ℕ) (incSdP : ℕ) (incCP : ℕ) (medP : ℕ)
      (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ) (poolP : ℕ),
      let B := s.W_row.branches.getD s.u []
      ⌜args = [s.u, bPtr, locIdP, parVP, parEP, vBufP, eBufP, incEP, incSdP, incCP, medP,
          a1OffP, a1LenP, a2OffP, a2LenP, poolP, s.poolPos] ∧
        2 ≤ s.Q ∧ s.u < 2 * s.Q * s.Q ∧
        WallEdgeRecInv s.J s.W_row s.Q (elemWallEdgePairs s.Q).length s.st s.joinIds s.c1Of s.c2Of ∧
        (weIncList s.Q (elemWallEdgePairs s.Q).length s.u).length = 2 ∧
        IsBranchLocId s.J.n B s.locId ∧
        s.r0 = s.locId.getD (s.st.incC.getD (3 * s.u) 0) 0 ∧
        IsBranchBfsTree s.J B s.r0 s.vis s.dist s.parV s.parE ∧
        s.meds.length = 2 * s.Q * s.Q ∧
        s.arms.a1Off.length = 3 * s.Q * s.Q ∧ s.arms.a1Len.length = 3 * s.Q * s.Q ∧
        s.arms.a2Off.length = 3 * s.Q * s.Q ∧ s.arms.a2Len.length = 3 * s.Q * s.Q ∧
        s.poolPos + 6 * B.length ≤ s.arms.pool.length ∧
        s.arms.pool.length < 2 ^ w ∧ 8 * s.Q * s.Q < 2 ^ w ∧ B.length + 1 < 2 ^ w⌝ *
      Assn.list bPtr (encList B) *
      Assn.list locIdP s.locId *
      Assn.list parVP s.parV *
      Assn.list parEP s.parE *
      Assn.block vBufP B.length *
      Assn.block eBufP B.length *
      Assn.list incEP s.st.incE *
      Assn.list incSdP s.st.incSide *
      Assn.list incCP s.st.incC *
      Assn.list medP s.meds *
      Assn.list a1OffP s.arms.a1Off *
      Assn.list a1LenP s.arms.a1Len *
      Assn.list a2OffP s.arms.a2Off *
      Assn.list a2LenP s.arms.a2Len *
      Assn.list poolP s.arms.pool
  post := fun s args poolPos' =>
    ⨆ (bPtr : ℕ) (locIdP : ℕ) (parVP : ℕ) (parEP : ℕ) (vBufP : ℕ) (eBufP : ℕ)
      (incEP : ℕ) (incSdP : ℕ) (incCP : ℕ) (medP : ℕ)
      (a1OffP : ℕ) (a1LenP : ℕ) (a2OffP : ℕ) (a2LenP : ℕ) (poolP : ℕ)
      (med : ℕ) (a1Off' : List ℕ) (a1Len' : List ℕ) (a2Off' : List ℕ) (a2Len' : List ℕ)
      (pool' : List ℕ),
      let B := s.W_row.branches.getD s.u []
      let arms' : WeArmTables := ⟨a1Off', a1Len', a2Off', a2Len', pool'⟩
      ⌜args = [s.u, bPtr, locIdP, parVP, parEP, vBufP, eBufP, incEP, incSdP, incCP, medP,
          a1OffP, a1LenP, a2OffP, a2LenP, poolP, s.poolPos] ∧
        s.poolPos ≤ poolPos' ∧ poolPos' ≤ s.poolPos + 6 * B.length ∧
        a1Off'.length = 3 * s.Q * s.Q ∧ a1Len'.length = 3 * s.Q * s.Q ∧
        a2Off'.length = 3 * s.Q * s.Q ∧ a2Len'.length = 3 * s.Q * s.Q ∧
        pool'.length = s.arms.pool.length ∧
        pool'.take s.poolPos = s.arms.pool.take s.poolPos ∧
        (∀ eIdx < (elemWallEdgePairs s.Q).length,
          ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).1 ≠ s.u →
          a1Off'.getD eIdx 0 = s.arms.a1Off.getD eIdx 0 ∧
          a1Len'.getD eIdx 0 = s.arms.a1Len.getD eIdx 0) ∧
        (∀ eIdx < (elemWallEdgePairs s.Q).length,
          ((elemWallEdgePairs s.Q).getD eIdx (0, 0)).2 ≠ s.u →
          a2Off'.getD eIdx 0 = s.arms.a2Off.getD eIdx 0 ∧
          a2Len'.getD eIdx 0 = s.arms.a2Len.getD eIdx 0) ∧
        BranchSlotOk s.J s.W_row s.Q s.u s.st s.c1Of s.c2Of med arms' poolPos'⌝ *
      Assn.list bPtr (encList B) *
      Assn.list locIdP s.locId *
      Assn.list parVP s.parV *
      Assn.list parEP s.parE *
      Assn.block vBufP B.length *
      Assn.block eBufP B.length *
      Assn.list incEP s.st.incE *
      Assn.list incSdP s.st.incSide *
      Assn.list incCP s.st.incC *
      Assn.list medP (s.meds.set s.u med) *
      Assn.list a1OffP a1Off' *
      Assn.list a1LenP a1Len' *
      Assn.list a2OffP a2Off' *
      Assn.list a2LenP a2Len' *
      Assn.list poolP pool'

lemma we_slot_info {J : Graph} {W_row : RowWitness} {Q u r : ℕ}
    {st : WeIncState} {joinIds : List ℕ} {c1Of c2Of : ℕ → ℕ}
    (hinv : WallEdgeRecInv J W_row Q (elemWallEdgePairs Q).length st joinIds c1Of c2Of)
    (hu : u < 2 * Q * Q)
    (hr : r < (weIncList Q (elemWallEdgePairs Q).length u).length) :
    let eIdx := (weIncList Q (elemWallEdgePairs Q).length u)[r]'hr
    let uv := (elemWallEdgePairs Q).getD eIdx (0, 0)
    eIdx < (elemWallEdgePairs Q).length ∧
    eIdx < 3 * Q * Q ∧
    (uv.1 = u ∨ uv.2 = u) ∧ uv.1 ≠ uv.2 ∧
    st.incE.getD (3 * u + r) 0 = eIdx ∧
    st.incSide.getD (3 * u + r) 0 = (if uv.1 = u then 0 else 1) ∧
    st.incC.getD (3 * u + r) 0 = (if uv.1 = u then c1Of eIdx else c2Of eIdx) ∧
    st.incC.getD (3 * u + r) 0 < J.n ∧
    st.incC.getD (3 * u + r) 0 ∈ W_row.branches.getD u [] := by
  have hmem := List.mem_filter.mp (List.getElem_mem hr)
  have he_lt : (weIncList Q (elemWallEdgePairs Q).length u)[r]'hr < (elemWallEdgePairs Q).length :=
    List.mem_range.mp hmem.1
  have he_3QQ : (weIncList Q (elemWallEdgePairs Q).length u)[r]'hr < 3 * Q * Q :=
    lt_of_lt_of_le he_lt (elemWallEdgePairs_length_le_3QQ Q)
  have hor : ((elemWallEdgePairs Q).getD ((weIncList Q (elemWallEdgePairs Q).length u)[r]'hr) (0, 0)).1 = u ∨
      ((elemWallEdgePairs Q).getD ((weIncList Q (elemWallEdgePairs Q).length u)[r]'hr) (0, 0)).2 = u := by
    simpa [Bool.or_eq_true, beq_iff_eq] using hmem.2
  have hne : ((elemWallEdgePairs Q).getD ((weIncList Q (elemWallEdgePairs Q).length u)[r]'hr) (0, 0)).1 ≠
      ((elemWallEdgePairs Q).getD ((weIncList Q (elemWallEdgePairs Q).length u)[r]'hr) (0, 0)).2 := by
    rw [we_getD_lt he_lt]; exact ne_of_lt (elemWallEdgePairs_lt (List.getElem_mem he_lt))
  have hsl := hinv.2.2.2.2.2.2.2.1 u hu r hr
  wr_set eIdx := (weIncList Q (elemWallEdgePairs Q).length u)[r]'hr
  obtain ⟨_, hc1n, hc2n, hc1B, hc2B, _⟩ := hinv.2.2.2.2.2.2.2.2 eIdx he_lt
  refine ⟨he_lt, he_3QQ, hor, hne, hsl.1, hsl.2.1, hsl.2.2, ?_, ?_⟩
  · rw [hsl.2.2]; split_ifs <;> assumption
  · rw [hsl.2.2]
    split_ifs with h1
    · rwa [← h1]
    · have h2 := hor.resolve_left h1; rwa [← h2]

lemma we_locId_of_mem {n : ℕ} {B locId : List ℕ}
    (hloc : IsBranchLocId n B locId) {c : ℕ} (hc : c ∈ B) :
    locId.getD c 0 < B.length ∧ B.getD (locId.getD c 0) 0 = c := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hc
  have hl := hloc.2.1 i hi
  rw [we_getD_lt hi, hget] at hl
  rw [hl]
  exact ⟨hi, (we_getD_lt hi).trans hget⟩

lemma we_cond_set_getD {l : List ℕ} {P : Prop} [Decidable P] {idx val j : ℕ}
    (hj : j < l.length) :
    (if P then l.set idx val else l).getD j 0 =
      if P ∧ j = idx then val else l.getD j 0 := by
  split_ifs with hP h1 h2
  · rcases h1 with ⟨_, rfl⟩; rw [we_getD_lt (by simp [hj]), List.getElem_set_self]
  · rw [we_getD_lt (by simp [hj]), List.getElem_set_ne (by tauto), ← we_getD_lt hj]
  · exact absurd h2.1 hP
  · rfl

lemma we_cond_set_else_getD {l : List ℕ} {P : Prop} [Decidable P] {idx val j : ℕ}
    (hj : j < l.length) :
    (if P then l else l.set idx val).getD j 0 =
      if ¬P ∧ j = idx then val else l.getD j 0 := by
  split_ifs with hP h1 h2
  · exact absurd hP h1.1
  · rfl
  · rcases h2 with ⟨_, rfl⟩; rw [we_getD_lt (by simp [hj]), List.getElem_set_self]
  · rw [we_getD_lt (by simp [hj]), List.getElem_set_ne (by tauto), ← we_getD_lt hj]

lemma we_arm2_update {a1O a1L a2O a2L : List ℕ} {N e0 e1 sd0 sd1 p0 l0 p1 l1 : ℕ}
    {P0 P1 : Prop} [Decidable P0] [Decidable P1]
    (ha1O : a1O.length = N) (ha1L : a1L.length = N)
    (ha2O : a2O.length = N) (ha2L : a2L.length = N)
    (he0 : e0 < N) (he1 : e1 < N) (hne01 : e0 ≠ e1)
    (hsd0 : sd0 = 0 ↔ P0) (hsd1 : sd1 = 0 ↔ P1) :
    let a1O1 := if sd0 = 0 then a1O.set e0 p0 else a1O
    let a1L1 := if sd0 = 0 then a1L.set e0 l0 else a1L
    let a2O1 := if sd0 = 0 then a2O else a2O.set e0 p0
    let a2L1 := if sd0 = 0 then a2L else a2L.set e0 l0
    let a1O2 := if sd1 = 0 then a1O1.set e1 p1 else a1O1
    let a1L2 := if sd1 = 0 then a1L1.set e1 l1 else a1L1
    let a2O2 := if sd1 = 0 then a2O1 else a2O1.set e1 p1
    let a2L2 := if sd1 = 0 then a2L1 else a2L1.set e1 l1
    a1O2.length = N ∧ a1L2.length = N ∧ a2O2.length = N ∧ a2L2.length = N ∧
    ((if P0 then a1O2.getD e0 0 else a2O2.getD e0 0) = p0 ∧
     (if P0 then a1L2.getD e0 0 else a2L2.getD e0 0) = l0) ∧
    ((if P1 then a1O2.getD e1 0 else a2O2.getD e1 0) = p1 ∧
     (if P1 then a1L2.getD e1 0 else a2L2.getD e1 0) = l1) ∧
    (∀ idx < N, ¬ (sd0 = 0 ∧ idx = e0) → ¬ (sd1 = 0 ∧ idx = e1) →
      a1O2.getD idx 0 = a1O.getD idx 0 ∧ a1L2.getD idx 0 = a1L.getD idx 0) ∧
    (∀ idx < N, ¬ (sd0 ≠ 0 ∧ idx = e0) → ¬ (sd1 ≠ 0 ∧ idx = e1) →
      a2O2.getD idx 0 = a2O.getD idx 0 ∧ a2L2.getD idx 0 = a2L.getD idx 0) := by
  intro a1O1 a1L1 a2O1 a2L1 a1O2 a1L2 a2O2 a2L2
  have h1O1 : a1O1.length = N := by dsimp [a1O1]; split_ifs <;> simp [ha1O]
  have h1L1 : a1L1.length = N := by dsimp [a1L1]; split_ifs <;> simp [ha1L]
  have h2O1 : a2O1.length = N := by dsimp [a2O1]; split_ifs <;> simp [ha2O]
  have h2L1 : a2L1.length = N := by dsimp [a2L1]; split_ifs <;> simp [ha2L]
  refine ⟨by dsimp [a1O2]; split_ifs <;> simp [h1O1],
    by dsimp [a1L2]; split_ifs <;> simp [h1L1],
    by dsimp [a2O2]; split_ifs <;> simp [h2O1],
    by dsimp [a2L2]; split_ifs <;> simp [h2L1], ?_, ?_, ?_, ?_⟩
  · split_ifs with h0
    · have hs : sd0 = 0 := hsd0.mpr h0
      constructor
      · dsimp only [a1O2]; rw [we_cond_set_getD (by wr_omega), ite_eq_right (fun h => hne01 h.2)]
        dsimp only [a1O1]; rw [ite_eq_left hs, we_getD_lt (by simp [ha1O, he0]), List.getElem_set_self]
      · dsimp only [a1L2]; rw [we_cond_set_getD (by wr_omega), ite_eq_right (fun h => hne01 h.2)]
        dsimp only [a1L1]; rw [ite_eq_left hs, we_getD_lt (by simp [ha1L, he0]), List.getElem_set_self]
    · have hs : sd0 ≠ 0 := fun h => h0 (hsd0.mp h)
      constructor
      · dsimp only [a2O2]; rw [we_cond_set_else_getD (by wr_omega), ite_eq_right (fun h => hne01 h.2)]
        dsimp only [a2O1]; rw [ite_eq_right hs, we_getD_lt (by simp [ha2O, he0]), List.getElem_set_self]
      · dsimp only [a2L2]; rw [we_cond_set_else_getD (by wr_omega), ite_eq_right (fun h => hne01 h.2)]
        dsimp only [a2L1]; rw [ite_eq_right hs, we_getD_lt (by simp [ha2L, he0]), List.getElem_set_self]
  · split_ifs with h1
    · have hs : sd1 = 0 := hsd1.mpr h1
      dsimp only [a1O2, a1L2]
      rw [ite_eq_left hs, ite_eq_left hs, we_getD_lt (by simp [h1O1, he1]), List.getElem_set_self,
          we_getD_lt (by simp [h1L1, he1]), List.getElem_set_self]
      exact ⟨rfl, rfl⟩
    · have hs : sd1 ≠ 0 := fun h => h1 (hsd1.mp h)
      dsimp only [a2O2, a2L2]
      rw [ite_eq_right hs, ite_eq_right hs, we_getD_lt (by simp [h2O1, he1]), List.getElem_set_self,
          we_getD_lt (by simp [h2L1, he1]), List.getElem_set_self]
      exact ⟨rfl, rfl⟩
  · intro idx hidx h0 h1
    constructor
    · dsimp only [a1O2]; rw [we_cond_set_getD (by wr_omega), ite_eq_right h1]
      dsimp only [a1O1]; rw [we_cond_set_getD (by wr_omega), ite_eq_right h0]
    · dsimp only [a1L2]; rw [we_cond_set_getD (by wr_omega), ite_eq_right h1]
      dsimp only [a1L1]; rw [we_cond_set_getD (by wr_omega), ite_eq_right h0]
  · intro idx hidx h0 h1
    constructor
    · dsimp only [a2O2]; rw [we_cond_set_else_getD (by wr_omega), ite_eq_right h1]
      dsimp only [a2O1]; rw [we_cond_set_else_getD (by wr_omega), ite_eq_right h0]
    · dsimp only [a2L2]; rw [we_cond_set_else_getD (by wr_omega), ite_eq_right h1]
      dsimp only [a2L1]; rw [we_cond_set_else_getD (by wr_omega), ite_eq_right h0]

lemma we_arm3_update {a1O a1L a2O a2L : List ℕ} {N e0 e1 e2 sd0 sd1 sd2 p0 l0 p1 l1 p2 l2 : ℕ}
    {P0 P1 P2 : Prop} [Decidable P0] [Decidable P1] [Decidable P2]
    (ha1O : a1O.length = N) (ha1L : a1L.length = N)
    (ha2O : a2O.length = N) (ha2L : a2L.length = N)
    (he0 : e0 < N) (he1 : e1 < N) (he2 : e2 < N)
    (hne01 : e0 ≠ e1) (hne02 : e0 ≠ e2) (hne12 : e1 ≠ e2)
    (hsd0 : sd0 = 0 ↔ P0) (hsd1 : sd1 = 0 ↔ P1) (hsd2 : sd2 = 0 ↔ P2) :
    let a1O1 := if sd2 = 0 then a1O.set e2 p2 else a1O
    let a1L1 := if sd2 = 0 then a1L.set e2 l2 else a1L
    let a2O1 := if sd2 = 0 then a2O else a2O.set e2 p2
    let a2L1 := if sd2 = 0 then a2L else a2L.set e2 l2
    let a1O2 := if sd1 = 0 then a1O1.set e1 p1 else a1O1
    let a1L2 := if sd1 = 0 then a1L1.set e1 l1 else a1L1
    let a2O2 := if sd1 = 0 then a2O1 else a2O1.set e1 p1
    let a2L2 := if sd1 = 0 then a2L1 else a2L1.set e1 l1
    let a1O3 := if sd0 = 0 then a1O2.set e0 p0 else a1O2
    let a1L3 := if sd0 = 0 then a1L2.set e0 l0 else a1L2
    let a2O3 := if sd0 = 0 then a2O2 else a2O2.set e0 p0
    let a2L3 := if sd0 = 0 then a2L2 else a2L2.set e0 l0
    a1O3.length = N ∧ a1L3.length = N ∧ a2O3.length = N ∧ a2L3.length = N ∧
    ((if P0 then a1O3.getD e0 0 else a2O3.getD e0 0) = p0 ∧
     (if P0 then a1L3.getD e0 0 else a2L3.getD e0 0) = l0) ∧
    ((if P1 then a1O3.getD e1 0 else a2O3.getD e1 0) = p1 ∧
     (if P1 then a1L3.getD e1 0 else a2L3.getD e1 0) = l1) ∧
    ((if P2 then a1O3.getD e2 0 else a2O3.getD e2 0) = p2 ∧
     (if P2 then a1L3.getD e2 0 else a2L3.getD e2 0) = l2) ∧
    (∀ idx < N, ¬ (sd0 = 0 ∧ idx = e0) → ¬ (sd1 = 0 ∧ idx = e1) → ¬ (sd2 = 0 ∧ idx = e2) →
      a1O3.getD idx 0 = a1O.getD idx 0 ∧ a1L3.getD idx 0 = a1L.getD idx 0) ∧
    (∀ idx < N, ¬ (sd0 ≠ 0 ∧ idx = e0) → ¬ (sd1 ≠ 0 ∧ idx = e1) → ¬ (sd2 ≠ 0 ∧ idx = e2) →
      a2O3.getD idx 0 = a2O.getD idx 0 ∧ a2L3.getD idx 0 = a2L.getD idx 0) := by
  intro a1O1 a1L1 a2O1 a2L1 a1O2 a1L2 a2O2 a2L2 a1O3 a1L3 a2O3 a2L3
  have h1O1 : a1O1.length = N := by dsimp [a1O1]; split_ifs <;> simp [ha1O]
  have h1L1 : a1L1.length = N := by dsimp [a1L1]; split_ifs <;> simp [ha1L]
  have h2O1 : a2O1.length = N := by dsimp [a2O1]; split_ifs <;> simp [ha2O]
  have h2L1 : a2L1.length = N := by dsimp [a2L1]; split_ifs <;> simp [ha2L]
  have h1O2 : a1O2.length = N := by dsimp [a1O2]; split_ifs <;> simp [h1O1]
  have h1L2 : a1L2.length = N := by dsimp [a1L2]; split_ifs <;> simp [h1L1]
  have h2O2 : a2O2.length = N := by dsimp [a2O2]; split_ifs <;> simp [h2O1]
  have h2L2 : a2L2.length = N := by dsimp [a2L2]; split_ifs <;> simp [h2L1]
  refine ⟨by dsimp [a1O3]; split_ifs <;> simp [h1O2],
    by dsimp [a1L3]; split_ifs <;> simp [h1L2],
    by dsimp [a2O3]; split_ifs <;> simp [h2O2],
    by dsimp [a2L3]; split_ifs <;> simp [h2L2], ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs with h0
    · have hs : sd0 = 0 := hsd0.mpr h0
      dsimp only [a1O3, a1L3]
      rw [ite_eq_left hs, ite_eq_left hs, we_getD_lt (by simp [h1O2, he0]), List.getElem_set_self,
          we_getD_lt (by simp [h1L2, he0]), List.getElem_set_self]
      exact ⟨rfl, rfl⟩
    · have hs : sd0 ≠ 0 := fun h => h0 (hsd0.mp h)
      dsimp only [a2O3, a2L3]
      rw [ite_eq_right hs, ite_eq_right hs, we_getD_lt (by simp [h2O2, he0]), List.getElem_set_self,
          we_getD_lt (by simp [h2L2, he0]), List.getElem_set_self]
      exact ⟨rfl, rfl⟩
  · split_ifs with h1
    · have hs : sd1 = 0 := hsd1.mpr h1
      constructor
      · dsimp only [a1O3]; rw [we_cond_set_getD (by rw [h1O2]; exact he1), ite_eq_right (fun h => hne01 h.2.symm)]
        dsimp only [a1O2]; rw [ite_eq_left hs, we_getD_lt (by simp [h1O1, he1]), List.getElem_set_self]
      · dsimp only [a1L3]; rw [we_cond_set_getD (by rw [h1L2]; exact he1), ite_eq_right (fun h => hne01 h.2.symm)]
        dsimp only [a1L2]; rw [ite_eq_left hs, we_getD_lt (by simp [h1L1, he1]), List.getElem_set_self]
    · have hs : sd1 ≠ 0 := fun h => h1 (hsd1.mp h)
      constructor
      · dsimp only [a2O3]; rw [we_cond_set_else_getD (by rw [h2O2]; exact he1), ite_eq_right (fun h => hne01 h.2.symm)]
        dsimp only [a2O2]; rw [ite_eq_right hs, we_getD_lt (by simp [h2O1, he1]), List.getElem_set_self]
      · dsimp only [a2L3]; rw [we_cond_set_else_getD (by rw [h2L2]; exact he1), ite_eq_right (fun h => hne01 h.2.symm)]
        dsimp only [a2L2]; rw [ite_eq_right hs, we_getD_lt (by simp [h2L1, he1]), List.getElem_set_self]
  · split_ifs with h2
    · have hs : sd2 = 0 := hsd2.mpr h2
      constructor
      · dsimp only [a1O3]; rw [we_cond_set_getD (by rw [h1O2]; exact he2), ite_eq_right (fun h => hne02 h.2.symm)]
        dsimp only [a1O2]; rw [we_cond_set_getD (by rw [h1O1]; exact he2), ite_eq_right (fun h => hne12 h.2.symm)]
        dsimp only [a1O1]; rw [ite_eq_left hs, we_getD_lt (by simp [ha1O, he2]), List.getElem_set_self]
      · dsimp only [a1L3]; rw [we_cond_set_getD (by rw [h1L2]; exact he2), ite_eq_right (fun h => hne02 h.2.symm)]
        dsimp only [a1L2]; rw [we_cond_set_getD (by rw [h1L1]; exact he2), ite_eq_right (fun h => hne12 h.2.symm)]
        dsimp only [a1L1]; rw [ite_eq_left hs, we_getD_lt (by simp [ha1L, he2]), List.getElem_set_self]
    · have hs : sd2 ≠ 0 := fun h => h2 (hsd2.mp h)
      constructor
      · dsimp only [a2O3]; rw [we_cond_set_else_getD (by rw [h2O2]; exact he2), ite_eq_right (fun h => hne02 h.2.symm)]
        dsimp only [a2O2]; rw [we_cond_set_else_getD (by rw [h2O1]; exact he2), ite_eq_right (fun h => hne12 h.2.symm)]
        dsimp only [a2O1]; rw [ite_eq_right hs, we_getD_lt (by simp [ha2O, he2]), List.getElem_set_self]
      · dsimp only [a2L3]; rw [we_cond_set_else_getD (by rw [h2L2]; exact he2), ite_eq_right (fun h => hne02 h.2.symm)]
        dsimp only [a2L2]; rw [we_cond_set_else_getD (by rw [h2L1]; exact he2), ite_eq_right (fun h => hne12 h.2.symm)]
        dsimp only [a2L1]; rw [ite_eq_right hs, we_getD_lt (by simp [ha2L, he2]), List.getElem_set_self]
  · intro idx hidx h0 h1 h2
    constructor
    · dsimp only [a1O3]; rw [we_cond_set_getD (by rw [h1O2]; exact hidx), ite_eq_right h0]
      dsimp only [a1O2]; rw [we_cond_set_getD (by rw [h1O1]; exact hidx), ite_eq_right h1]
      dsimp only [a1O1]; rw [we_cond_set_getD (by rw [ha1O]; exact hidx), ite_eq_right h2]
    · dsimp only [a1L3]; rw [we_cond_set_getD (by rw [h1L2]; exact hidx), ite_eq_right h0]
      dsimp only [a1L2]; rw [we_cond_set_getD (by rw [h1L1]; exact hidx), ite_eq_right h1]
      dsimp only [a1L1]; rw [we_cond_set_getD (by rw [ha1L]; exact hidx), ite_eq_right h2]
  · intro idx hidx h0 h1 h2
    constructor
    · dsimp only [a2O3]; rw [we_cond_set_else_getD (by rw [h2O2]; exact hidx), ite_eq_right h0]
      dsimp only [a2O2]; rw [we_cond_set_else_getD (by rw [h2O1]; exact hidx), ite_eq_right h1]
      dsimp only [a2O1]; rw [we_cond_set_else_getD (by rw [ha2O]; exact hidx), ite_eq_right h2]
    · dsimp only [a2L3]; rw [we_cond_set_else_getD (by rw [h2L2]; exact hidx), ite_eq_right h0]
      dsimp only [a2L2]; rw [we_cond_set_else_getD (by rw [h2L1]; exact hidx), ite_eq_right h1]
      dsimp only [a2L1]; rw [we_cond_set_else_getD (by rw [ha2L]; exact hidx), ite_eq_right h2]


end MinorDecomp

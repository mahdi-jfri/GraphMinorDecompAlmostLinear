module

public import MinorDecomp.Drivers.GrowScan
public import MinorDecomp.Drivers.GrowOutputStreams
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Emitting a node before visiting its children

Read the split header and save the node, assign its number, and open
a frame whose parent number is that new number.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Wram

/-- Space for writing one node and opening its child frame. -/
def growEmitSpace (J : Graph) (len : ℕ) : ℕ :=
  growRecordSpace J.n len + (J.n + (growChildBufferCapacity J.n J.m + 3))

theorem growNodeSetupSpace_eq (J : Graph) :
    growNodeSetupSpace J = 11 * J.n + 9 * J.m + 7 := by
  unfold growNodeSetupSpace growNodeSetupTank growNodeIncSpace growCompSpace bucketSpace
  wr_omega

/-- Emit the prepared node and return the child context pointer. -/
wram_def growEmit (saveP appendP frameP : ℕ) (j, labels, h, cfg, state, parent) {
  n := mem[j]
  m := mem[j + 1]
  split := mem[h]
  mask := mem[h + 1]
  len := mem[h + 2 + n + 1]
  out := mask + (11 * n + 9 * m + 7)
  next := saveP(labels, mask, n, split, len, out, parent)
  node := appendP(state, out)
  context := frameP(next, n, m, cfg, state, node)
  return context
}

/-- The data used to emit one node and account for its words. -/
structure GrowEmitInput where
  graph : Graph
  labels : List ℕ
  marks : List ℕ
  centre : List ℕ
  torsoEdges : List (ℕ × ℕ)
  drawing : Option AlmostEmbedding
  parent : ℕ
  counts : GrowOutputCounts
  reserve : ℕ
  splitPtr : ℕ
  maskPtr : ℕ
  lastPtr : ℕ

def growEmitSpec (w : ℕ) : Spec GrowEmitInput where
  pre := fun x args => ⨆ (j : ℕ) (a : ℕ) (h : ℕ) (cfg : ℕ) (state : ℕ) (old : ℕ),
    let J := x.graph
    let len := (splitWords x.centre x.torsoEdges x.drawing).length
    let out := x.maskPtr + growNodeSetupSpace J
    let bag := encList ((growCentreVertices x.marks).map fun v => x.labels.getD v 0)
    let words := splitDrawingWords x.drawing
    ⌜args = [j, a, h, cfg, state, x.parent] ∧
      2 < 2 ^ w ∧ j + J.encode.length < 2 ^ w ∧ a + x.labels.length < 2 ^ w ∧
      x.marks.length = J.n ∧ J.n ≤ x.labels.length ∧
      h + 2 + J.n + 1 < 2 ^ w ∧ x.splitPtr + len < 2 ^ w ∧
      out + growEmitSpace J len < 2 ^ w ∧ state + 4 < 2 ^ w ∧
      x.counts.nodes + 1 < 2 ^ w ∧ x.counts.bags + bag.length < 2 ^ w ∧
      x.counts.drawings + words.length < 2 ^ w ∧
      (∀ v ∈ x.labels, v + 1 < 2 ^ w) ∧
      (∀ A ∈ x.drawing, (∀ v ∈ A.apex, v < x.labels.length) ∧
        (∀ f v, A.map.lab f = some v → v < x.labels.length) ∧
        (∀ W ∈ A.vortices, W.labelsFit x.labels.length))⌝ *
    Assn.list j J.encode * Assn.list a x.labels *
    (h ↦ x.splitPtr) * (h + 1 ↦ x.maskPtr) * (h + 2 + J.n + 1 ↦ len) *
    Assn.list x.maskPtr x.marks * Assn.list x.splitPtr (splitWords x.centre x.torsoEdges x.drawing) *
    (state ↦ old) * growOutputCounters state x.lastPtr x.counts * (x.lastPtr ↦ 0) *
    Assn.free out (growEmitSpace J len + x.reserve)
  post := fun x args ret => ⨆ (j : ℕ) (a : ℕ) (h : ℕ) (cfg : ℕ) (state : ℕ) (Dead : Assn),
    let J := x.graph
    let len := (splitWords x.centre x.torsoEdges x.drawing).length
    let out := x.maskPtr + growNodeSetupSpace J
    let next := out + growRecordSpace J.n len
    let cap := growChildBufferCapacity J.n J.m
    let context := next + J.n + cap
    let labels := fun v => x.labels.getD v 0
    let bag := encList ((growCentreVertices x.marks).map labels)
    let D := x.drawing.map fun A => A.relabel labels
    let words := splitDrawingWords D
    ⌜args = [j, a, h, cfg, state, x.parent] ∧ ret = context ∧
      Dead.NoDebt ∧
      (∀ nxt : ℕ, Dead * growRecordMemory out x.parent (out + 5 + 1 + J.n) nxt bag words ≤
        Assn.block out (growRecordSpace J.n len))⌝ *
    Assn.list j J.encode * Assn.list a x.labels *
    (h ↦ x.splitPtr) * (h + 1 ↦ x.maskPtr) * (h + 2 + J.n + 1 ↦ len) *
    Assn.list x.maskPtr x.marks * Assn.list x.splitPtr (splitWords x.centre x.torsoEdges D) *
    growRecordMemory out x.parent (out + 5 + 1 + J.n) 0 bag words *
    growRecDead Dead *
    (x.lastPtr ↦ out) * (state ↦ (context + 3)) *
    growOutputCounters state (out + 4)
      ⟨x.counts.nodes + 1, x.counts.bags + bag.length, x.counts.drawings + words.length⟩ *
    Assn.list next (List.replicate J.n 0) * Assn.free (next + J.n) cap *
    Assn.list context [cfg, state, x.counts.nodes] * Assn.free (context + 3) x.reserve

/-- Emitting a prepared node takes linear time in its bag workspace and drawing. -/
theorem growEmit_meets {w : ℕ} {p : Program} {f saveP appendP frameP : ℕ}
    (hp : p.procs[f]? = some (growEmit saveP appendP frameP))
    (hsave : Meets w p saveP ((saveGrowRecordSpec w).withCost fun (_, marks, _, _, E, _, _) _ =>
      90 * marks.length + 427 * (splitDrawingWords E).length + 680))
    (happend : Meets w p appendP ((appendGrowRecordSpec w).withCost fun _ _ => 150))
    (hframe : Meets w p frameP ((openGrowFrameSpec w).withCost fun _ _ => 70)) :
    Meets w p f ((growEmitSpec w).withCost fun x _ =>
      90 * x.graph.n + 427 * (splitDrawingWords x.drawing).length + 1050) := by
  sep_enter x with hw hj ha hmarks hlabels hh hs hspace hstate hn hb hd hvals hdraw
  let J := x.graph
  let len := (splitWords x.centre x.torsoEdges x.drawing).length
  let cap := growChildBufferCapacity J.n J.m
  let out := x.maskPtr + growNodeSetupSpace J
  let r := J.n + (cap + (3 + x.reserve))
  let bag := encList ((growCentreVertices x.marks).map fun v => x.labels.getD v 0)
  let D := x.drawing.map fun A => A.relabel fun v => x.labels.getD v 0
  let words := splitDrawingWords D
  have hwlen : words.length = (splitDrawingWords x.drawing).length := by
    change (splitDrawingWords D).length = _
    dsimp only [D]
    cases x.drawing <;> simp [splitDrawingWords, AlmostEmbedding.relabel_encode_length]
  have hwords : x.counts.drawings + words.length < 2 ^ w := hwlen.symm ▸ hd
  have hnlen : x.marks.length ≤ x.labels.length := hmarks.symm ▸ hlabels
  have hsetup := growNodeSetupSpace_eq J
  have hfit : out + growRecordSpace J.n len + (J.n + cap + 3) < 2 ^ w := by
    change out + growEmitSpace J len < 2 ^ w at hspace
    unfold growEmitSpace at hspace
    wr_omega
  have hframeFit : out + growRecordSpace J.n len + J.n + cap + 3 < 2 ^ w := by wr_omega
  have hheaderFit : out + 5 < 2 ^ w := by
    unfold growRecordSpace at hfit
    wr_omega
  have hrecordFit : out + growRecordSpace x.marks.length len < 2 ^ w := by
    have heq : x.marks.length = J.n := hmarks
    rw [heq]
    wr_omega
  have hcalc : x.maskPtr + (11 * J.n + 9 * J.m + 7) = out := by
    dsimp only [out]
    rw [hsetup]
  have hmarksEq : x.marks.length = J.n := hmarks
  have hfree : growEmitSpace J len + x.reserve =
      growRecordSpace x.marks.length len + r := by
    unfold growEmitSpace
    rw [hmarksEq]
    dsimp only [r, cap]
    wr_omega
  sep_apply list_encode_eq j J
  sep_step
  sep_step
  sep_apply (list_encode_eq j J).symm
  sep_step
  sep_step
  sep_step
  rw [hlen_1]
  have hw11 : 11 < 2 ^ w := by
    have hh := hfit
    dsimp only [out, cap] at hh
    rw [hsetup, growRecordSpace, growChildBufferCapacity] at hh
    wr_omega
  have hfit' : x.maskPtr + (11 * J.n + 9 * J.m + 7) < 2 ^ w := by rw [hcalc]; wr_omega
  sep_step
  rw [hout_1, hcalc, hfree]
  sep_step from (x.labels, x.marks, x.centre, x.torsoEdges, x.drawing, x.parent, r)
  have hDead_nd : Dead.NoDebt := by assumption
  have hDead_le : ∀ nxt : ℕ, Dead * growRecordMemory out x.parent (out + 5 + 1 + J.n) nxt bag words ≤
      Assn.block out (growRecordSpace J.n len) := by
    have h1 : ∀ nxt : ℕ, Dead * growRecordMemory out x.parent (out + 5 + 1 + x.marks.length) nxt bag words ≤
        Assn.block out (growRecordSpace x.marks.length len) := by assumption
    simpa only [hmarksEq] using h1
  rw [hmarksEq] at hnext ⊢
  rw [hnext]
  sep_step from (x.counts, x.lastPtr, x.parent, out + 5 + 1 + J.n, bag, words)
  rw [hnode]
  sep_step from (J.n, J.m, x.reserve)
  sep_run

end MinorDecomp

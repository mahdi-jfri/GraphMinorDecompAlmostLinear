module

public import MinorDecomp.Drivers.GrowMark
public import MinorDecomp.Drivers.GrowVertexWords
public import MinorDecomp.Drivers.GrowSplitDrawing
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Wram

wram_def emitGrowCentre (collectP verticesP : ℕ) (table, mask, n, out) {
  count := collectP(mask, n, out + 1)
  tmp := verticesP(table, out + 1, count)
  mem[out] := count
  return out + 1 + count
}

def growCentreVertices (mask : List ℕ) : List ℕ :=
  subOrigV mask.length (markPred mask)

/-- The centre bag entries enumerate exactly the vertices marked for deletion. -/
theorem growCentreVertices_toFinset (mask : List ℕ) :
    ↑(growCentreVertices mask).toFinset = markSet mask := by
  ext v
  change v ∈ (growCentreVertices mask).toFinset ↔ v ∈ markSet mask
  rw [List.mem_toFinset, growCentreVertices, mem_subOrigV_iff, markPred_eq_true_iff]
  rfl

def emitGrowCentreSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (labels, mask) args => ⨆ (a : ℕ) (m : ℕ) (out : ℕ) (old : ℕ),
    ⌜args = [a, m, mask.length, out] ∧ 1 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      out + 1 + mask.length < 2 ^ w ∧ mask.length ≤ labels.length⌝ *
    Assn.list a labels * Assn.list m mask * (out ↦ old) *
    Assn.list (out + 1) (List.replicate mask.length 0)
  post := fun (labels, mask) args finish => ⨆ (a : ℕ) (m : ℕ) (out : ℕ),
    let xs := growCentreVertices mask
    let bag := encList (xs.map fun v => labels.getD v 0)
    ⌜args = [a, m, mask.length, out] ∧ finish = out + 1 + xs.length⌝ *
    Assn.list a labels * Assn.list m mask * Assn.list out bag *
    Assn.block finish (mask.length - xs.length)

/-- Writing the centre bag takes linear time in the local graph order. -/
theorem emitGrowCentre_meets {w : ℕ} {p : Program} {f collectP verticesP : ℕ}
    (hp : p.procs[f]? = some (emitGrowCentre collectP verticesP))
    (hc : p.procs[collectP]? = some ordCollectMarked)
    (hv : p.procs[verticesP]? = some restoreGrowVertices) :
    Meets w p f ((emitGrowCentreSpec w).withCost fun x _ => 90 * x.2.length + 120) := by
  have hcollect := ordCollectMarked_meets (w := w) hc
  have hvertices := restoreGrowVertices_meets (w := w) hv
  sep_enter ⟨labels, mask⟩ with hw ha hout hn
  let xs := growCentreVertices mask
  have hxs : xs.length ≤ mask.length := subOrigV_length_le _ _
  have hxfit : out + 1 + xs.length < 2 ^ w := by wr_omega
  have hx : ∀ v ∈ xs, v < labels.length :=
    fun _ hv => (mem_subOrigV_iff.mp hv).1.trans_le hn
  sep_step from mask
  change count = xs.length at hcount
  rw [hcount]
  sep_step from (labels, xs)
  sep_step
  let g := fun v => labels.getD v 0
  have hmerge : Assn.list out (encList (xs.map g)) =
      (out ↦ xs.length) * Assn.list (out + 1) (xs.map g) := by
    rw [encList, List.length_map, Assn.list_cons]
  sep_apply hmerge.symm
  sep_run
  change _ * Assn.block (out + 1 + xs.length) (mask.length - xs.length) ≤
    Assn.block (out + 1 + xs.length) (mask.length - xs.length) * Assn.gc
  sep_entail

wram_def emitGrowNode (bagP drawingP : ℕ) (table, mask, n, bag, split, len, drawing, cursors) {
  nextBag := bagP(table, mask, n, bag)
  nextDrawing := drawingP(table, split, drawing, len)
  mem[cursors] := nextBag
  mem[cursors + 1] := nextDrawing
  return 0
}

def emitGrowNodeSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ) × Option AlmostEmbedding × List ℕ) where
  pre := fun (labels, marks, K, edges, E, old) args =>
    ⨆ (a : ℕ) (m : ℕ) (b : ℕ) (s : ℕ) (d : ℕ) (c : ℕ)
      (oldCount : ℕ) (oldBag : ℕ) (oldDrawing : ℕ),
    ⌜args = [a, m, marks.length, b, s, (splitWords K edges E).length, d, c] ∧
      2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧ marks.length ≤ labels.length ∧
      b + 1 + marks.length < 2 ^ w ∧ s + (splitWords K edges E).length < 2 ^ w ∧
      d + old.length < 2 ^ w ∧ old.length = (splitDrawingWords E).length ∧
      (∀ v ∈ labels, v + 1 < 2 ^ w) ∧
      (∀ A ∈ E, (∀ v ∈ A.apex, v < labels.length) ∧
        (∀ x v, A.map.lab x = some v → v < labels.length) ∧
        (∀ W ∈ A.vortices, W.labelsFit labels.length))⌝ *
    Assn.list a labels * Assn.list m marks * (b ↦ oldCount) *
    Assn.list (b + 1) (List.replicate marks.length 0) *
    Assn.list s (splitWords K edges E) * Assn.list d old *
    (c ↦ oldBag) * ((c + 1) ↦ oldDrawing)
  post := fun (labels, marks, K, edges, E, _) args ret =>
    ⨆ (a : ℕ) (m : ℕ) (b : ℕ) (s : ℕ) (d : ℕ) (c : ℕ),
    let xs := growCentreVertices marks
    let g := fun v => labels.getD v 0
    let E' := E.map fun A => A.relabel g
    ⌜args = [a, m, marks.length, b, s, (splitWords K edges E).length, d, c] ∧ ret = 0⌝ *
    Assn.list a labels * Assn.list m marks * Assn.list b (encList (xs.map g)) *
    Assn.block (b + 1 + xs.length) (marks.length - xs.length) *
    Assn.list s (splitWords K edges E') * Assn.list d (splitDrawingWords E') *
    (c ↦ (b + 1 + xs.length)) * ((c + 1) ↦ (d + (splitDrawingWords E).length))

/-- The centre bag and its tagged drawing are written with linear credits. -/
theorem emitGrowNode_meets {w : ℕ} {p : Program} {f bagP drawingP : ℕ}
    (hp : p.procs[f]? = some (emitGrowNode bagP drawingP))
    (hb : Meets w p bagP ((emitGrowCentreSpec w).withCost fun x _ => 90 * x.2.length + 120))
    (hd : Meets w p drawingP ((emitSplitDrawingSpec w).withCost
      fun x _ => 427 * (splitDrawingWords x.2.2.2.1).length + 420)) :
    Meets w p f ((emitGrowNodeSpec w).withCost
      fun x _ => 90 * x.2.1.length + 427 * (splitDrawingWords x.2.2.2.2.1).length + 580) := by
  sep_enter ⟨labels, marks, K, edges, E, old⟩ with hw ha hn hbag hs hout hlen hvals hlabels
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hlenFit : (splitWords K edges E).length < 2 ^ w := by wr_omega
  have hxs : (growCentreVertices marks).length ≤ marks.length :=
    Wram.subOrigV_length_le _ _
  sep_step from (labels, marks)
  sep_step from (labels, K, edges, E, old)
  have hnextBagFit : nextBag < 2 ^ w := by wr_omega
  have hnextDrawingFit : nextDrawing < 2 ^ w := by wr_omega
  rw [hnextBag, hnextDrawing]
  sep_run

/-- Write the child node and the tree edge from its parent to its root. -/
wram_def emitGrowChildNode (nodeP : ℕ)
    (table, mask, n, bag, split, len, drawing, cursors, edge, parent, child) {
  tmp := nodeP(table, mask, n, bag, split, len, drawing, cursors)
  mem[edge] := parent
  mem[edge + 1] := child
  return edge + 2
}

/-- Write a Grow node at the free-space cursor. -/
wram_def saveGrowRecord (nodeP : ℕ) (labels, mask, n, split, len, out, parent) {
  bag := out + 5
  drawing := bag + 1 + n
  tmp := nodeP(labels, mask, n, bag, split, len, drawing, out)
  mem[out + 2] := drawing
  mem[out + 3] := parent
  return drawing + len
}

def growRecordSpace (n len : ℕ) : ℕ :=
  5 + (1 + n) + len

/-- Named wrapper for dead record-tail cells so `sep_apply`/`sep_entail` can match by head constant. -/
def growRecDead (P : Assn) : Assn := P

/-- A saved node owns the bag and drawing records and the next-node link. -/
def growRecordMemory (out parent drawing next : ℕ) (bag words : List ℕ) : Assn :=
  (out ↦ (out + 5 + bag.length)) * (out + 1 ↦ (drawing + words.length)) *
  (out + 2 ↦ drawing) * (out + 3 ↦ parent) * (out + 4 ↦ next) *
  Assn.list (out + 5) bag * Assn.list drawing words

def saveGrowRecordSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ) × Option AlmostEmbedding × ℕ × ℕ) where
  pre := fun (labels, marks, K, edges, E, parent, r) args =>
    ⨆ (a : ℕ) (m : ℕ) (s : ℕ) (out : ℕ),
    let len := (splitWords K edges E).length
    ⌜args = [a, m, marks.length, s, len, out, parent] ∧
      2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧ marks.length ≤ labels.length ∧
      s + len < 2 ^ w ∧ out + growRecordSpace marks.length len < 2 ^ w ∧ parent < 2 ^ w ∧
      (∀ v ∈ labels, v + 1 < 2 ^ w) ∧
      (∀ A ∈ E, (∀ v ∈ A.apex, v < labels.length) ∧
        (∀ x v, A.map.lab x = some v → v < labels.length) ∧
        (∀ W ∈ A.vortices, W.labelsFit labels.length))⌝ *
    Assn.list a labels * Assn.list m marks * Assn.list s (splitWords K edges E) *
    Assn.free out (growRecordSpace marks.length len + r)
  post := fun (labels, marks, K, edges, E, parent, r) args ret =>
    ⨆ (a : ℕ) (m : ℕ) (s : ℕ) (out : ℕ) (Dead : Assn),
    let len := (splitWords K edges E).length
    let relabel := fun v => labels.getD v 0
    let drawing := out + 5 + 1 + marks.length
    let bag := encList ((growCentreVertices marks).map relabel)
    let E' := E.map fun A => A.relabel relabel
    ⌜args = [a, m, marks.length, s, len, out, parent] ∧
      ret = out + growRecordSpace marks.length len ∧
      Dead.NoDebt ∧
      (∀ nxt : ℕ, Dead * growRecordMemory out parent drawing nxt bag (splitDrawingWords E') ≤
        Assn.block out (growRecordSpace marks.length len))⌝ *
    Assn.list a labels * Assn.list m marks * Assn.list s (splitWords K edges E') *
    growRecordMemory out parent drawing 0 bag (splitDrawingWords E') *
    growRecDead Dead *
    Assn.free (out + growRecordSpace marks.length len) r

private theorem growRecordHeader (a : ℕ) :
    Assn.free a 5 =
      (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) * (a + 4 ↦ 0) := by
  simp only [Assn.free_succ, Assn.free_zero, mul_one, mul_assoc]

private theorem drawing_length_le_split (K : List ℕ) (edges : List (ℕ × ℕ))
    (E : Option AlmostEmbedding) : (splitDrawingWords E).length ≤ (splitWords K edges E).length := by
  cases E <;> simp [splitDrawingWords, splitWords] <;> wr_omega

private theorem drawing_length_relabel (E : Option AlmostEmbedding) (f : ℕ → ℕ) :
    (splitDrawingWords (E.map fun A => A.relabel f)).length = (splitDrawingWords E).length := by
  cases E <;> simp [splitDrawingWords, AlmostEmbedding.relabel_encode_length]

/-- Saving a node adds constant overhead to the writer. -/
theorem saveGrowRecord_meets {w : ℕ} {p : Program} {f nodeP : ℕ}
    (hp : p.procs[f]? = some (saveGrowRecord nodeP))
    (hn : Meets w p nodeP ((emitGrowNodeSpec w).withCost
      fun x _ => 90 * x.2.1.length + 427 * (splitDrawingWords x.2.2.2.2.1).length + 580)) :
    Meets w p f ((saveGrowRecordSpec w).withCost
      fun (_, marks, _, _, E, _, _) _ =>
        90 * marks.length + 427 * (splitDrawingWords E).length + 680) := by
  sep_enter ⟨labels, marks, K, edges, E, parent, r⟩ with hw ha hnlen hs hfit hparent hvals hlabels
  let len := (splitWords K edges E).length
  let D := (splitDrawingWords E).length
  have hD := drawing_length_le_split K edges E
  change D ≤ len at hD
  have hb : out + 5 + 1 + marks.length + len < 2 ^ w := by
    unfold growRecordSpace at hfit
    wr_omega
  let b := out + 5
  let d := b + 1 + marks.length
  have hspace : growRecordSpace marks.length len + r =
      5 + (1 + (marks.length + (D + (len - D + r)))) := by
    unfold growRecordSpace
    wr_omega
  rw [hspace]
  sep_apply Assn.free_add' out 5 (1 + (marks.length + (D + (len - D + r))))
  sep_apply growRecordHeader out
  sep_apply Assn.free_add' b 1 (marks.length + (D + (len - D + r)))
  sep_apply (show Assn.free b 1 = (b ↦ 0) from by simp [Assn.free_succ])
  sep_apply Assn.free_add' (b + 1) marks.length (D + (len - D + r))
  sep_apply Assn.free_add' d D (len - D + r)
  sep_step
  sep_step
  rw [hdrawing]
  sep_apply (show Assn.free (b + 1) marks.length =
    Assn.list (b + 1) (List.replicate marks.length 0) from rfl)
  sep_apply (show Assn.free d D = Assn.list d (List.replicate D 0) from rfl)
  sep_step from (labels, marks, K, edges, E, List.replicate D 0)
  sep_step
  sep_step
  let xs := growCentreVertices marks
  let relabel := fun v => labels.getD v 0
  let B := encList (xs.map relabel)
  let W := splitDrawingWords (E.map fun A => A.relabel relabel)
  have hB : B.length = 1 + xs.length := by simp [B, encList, Nat.add_comm]
  have hW : W.length = D := drawing_length_relabel E relabel
  have hpack : growRecordMemory out parent d 0 B W =
      (out ↦ (b + 1 + xs.length)) * (out + 1 ↦ (d + D)) *
      (out + 2 ↦ d) * (out + 3 ↦ parent) * (out + 4 ↦ 0) *
      Assn.list b B * Assn.list d W := by
    unfold growRecordMemory
    rw [hB, hW, ← Nat.add_assoc]
  sep_apply hpack.symm
  sep_apply (Assn.free_add' (d + D) (len - D) r)
  have hdlen : d + D + (len - D) = out + growRecordSpace marks.length len := by
    dsimp [d, b, growRecordSpace]
    wr_omega
  rw [hdlen]
  obtain ⟨DeadRec, hDeadRec_eq⟩ : ∃ DeadRec : Assn,
      DeadRec =
        Assn.block (b + 1 + xs.length) (marks.length - xs.length) *
        Assn.free (d + D) (len - D) := ⟨_, rfl⟩
  have hDeadRec_nd : DeadRec.NoDebt := by
    rw [hDeadRec_eq]; exact (Assn.noDebt_block _ _).mul (Assn.noDebt_free _ _)
  have hxs_le : xs.length ≤ marks.length := Wram.subOrigV_length_le _ _
  have hDeadRec_le : ∀ nxt : ℕ, DeadRec * growRecordMemory out parent d nxt B W ≤
      Assn.block out (growRecordSpace marks.length len) := by
    intro nxt
    have hhdr : (out ↦ (out + 5 + B.length)) * (out + 1 ↦ (d + W.length)) *
        (out + 2 ↦ d) * (out + 3 ↦ parent) * (out + 4 ↦ nxt) ≤ Assn.block out 5 := by
      have hl : (out ↦ (out + 5 + B.length)) * (out + 1 ↦ (d + W.length)) *
          (out + 2 ↦ d) * (out + 3 ↦ parent) * (out + 4 ↦ nxt) =
          Assn.list out [out + 5 + B.length, d + W.length, d, parent, nxt] := by
        simp [Assn.list_cons, mul_assoc]
      rw [hl]
      exact Assn.list_le_block rfl
    have hB_blk : Assn.list (out + 5) B ≤ Assn.block b (1 + xs.length) :=
      Assn.list_le_block hB
    have hW_blk : Assn.list d W ≤ Assn.block d D :=
      Assn.list_le_block hW
    have htail_blk : Assn.free (d + D) (len - D) ≤ Assn.block (d + D) (len - D) :=
      Assn.free_le_block _ _
    have hrearr : DeadRec * growRecordMemory out parent d nxt B W =
        ((out ↦ (out + 5 + B.length)) * (out + 1 ↦ (d + W.length)) *
          (out + 2 ↦ d) * (out + 3 ↦ parent) * (out + 4 ↦ nxt)) *
        (Assn.list (out + 5) B * Assn.block (b + 1 + xs.length) (marks.length - xs.length)) *
        (Assn.list d W * Assn.free (d + D) (len - D)) := by
      rw [hDeadRec_eq]; dsimp only [growRecordMemory]; ac_rfl
    rw [hrearr]
    calc _ ≤ Assn.block out 5 *
              (Assn.block b (1 + xs.length) * Assn.block (b + 1 + xs.length) (marks.length - xs.length)) *
              (Assn.block d D * Assn.block (d + D) (len - D)) := by gcongr
      _ = Assn.block out 5 * Assn.block (out + 5) (1 + marks.length) *
            Assn.block (out + 5 + (1 + marks.length)) len := by
          congr 1
          · congr 1
            rw [show b + 1 + xs.length = b + (1 + xs.length) by wr_omega, ← Assn.block_add]
            dsimp only [b]
            exact congrArg (Assn.block _) (by wr_omega)
          · rw [← Assn.block_add, show d = out + 5 + (1 + marks.length) by dsimp only [d, b]; wr_omega]
            exact congrArg (Assn.block _) (by wr_omega)
      _ = Assn.block out (growRecordSpace marks.length len) := by
          rw [← Assn.block_add,
            show out + 5 + (1 + marks.length) = out + (5 + (1 + marks.length)) by wr_omega,
            ← Assn.block_add]
          rfl
  sep_apply (show Assn.block (b + 1 + xs.length) (marks.length - xs.length) *
      Assn.free (d + D) (len - D) = growRecDead DeadRec from hDeadRec_eq.symm)
  sep_run
  unfold growRecordSpace
  wr_omega

end MinorDecomp

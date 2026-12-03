module

public import MinorDecomp.Drivers.GrowNodeWords
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Saving a Grow node for output

Keep each bag and drawing where the node writes it. A short header gives
their ends, the drawing's start, the parent index, and a link word for
the next node. The final output pass can copy the two streams separately.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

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

module

public import MinorDecomp.Drivers.GrowDrawingWords
public import MinorDecomp.Drivers.DecomposeContracts
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Finding the drawing in the Split result

Skip the counted centre and torso edge records, then inspect the drawing
tag. A bounded torso has no drawing to relabel.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

wram_def restoreSplitDrawing (drawingP : ℕ) (table, a) {
  numCentre := mem[a]
  edgePtr := a + 1 + numCentre
  numEdges := mem[edgePtr]
  tagPtr := edgePtr + 1 + numEdges + numEdges
  flag := mem[tagPtr]
  if flag {
    finish := drawingP(table, tagPtr + 1)
    return finish
  } else {
    return tagPtr + 1
  }
}

def restoreSplitDrawingSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List (ℕ × ℕ) × Option AlmostEmbedding) where
  pre := fun (labels, K, edges, E) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ 2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      b + (splitWords K edges E).length < 2 ^ w ∧
      (∀ v ∈ labels, v + 1 < 2 ^ w) ∧
      (∀ A ∈ E, (∀ v ∈ A.apex, v < labels.length) ∧
        (∀ x v, A.map.lab x = some v → v < labels.length) ∧
        (∀ W ∈ A.vortices, W.labelsFit labels.length))⌝ *
    Assn.list a labels * Assn.list b (splitWords K edges E)
  post := fun (labels, K, edges, E) args finish => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ finish = b + (splitWords K edges E).length⌝ *
    Assn.list a labels *
    Assn.list b (splitWords K edges (E.map fun A => A.relabel fun v => labels.getD v 0))

/-- A table covering the local graph covers every label in its Split drawing. -/
theorem SplitResult.drawingLabelsFit {H J : Graph} {X weights K labels : List ℕ}
    {R β : ℕ} {edges : List (ℕ × ℕ)} {E : Option AlmostEmbedding}
    (h : SplitResult H J X weights R β K edges E)
    (hX : X.toFinset ⊆ Finset.range J.n) (hsize : J.n ≤ labels.length) :
    ∀ A ∈ E, (∀ v ∈ A.apex, v < labels.length) ∧
      (∀ x v, A.map.lab x = some v → v < labels.length) ∧
      (∀ W ∈ A.vortices, W.labelsFit labels.length) := by
  obtain ⟨_, hK, _, _, _, _, hA⟩ := h
  intro A hmem
  cases E with
  | none => simp at hmem
  | some B =>
    have hEq : B = A := by simpa using hmem
    subst A
    exact hA.1.labelsFit fun v hv =>
      (Finset.mem_range.mp ((Finset.union_subset hK hX) hv)).trans_le hsize

private theorem pair_body_length (es : List (ℕ × ℕ)) :
    (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    wr_omega

/-- Relabel the drawing suffix of a Split result, when present. -/
theorem restoreSplitDrawing_meets {w : ℕ} {p : Program} {f drawingP : ℕ}
    (hp : p.procs[f]? = some (restoreSplitDrawing drawingP))
    (hd : Meets w p drawingP ((restoreGrowDrawingSpec w).withCost
      fun x _ => 410 * x.2.encode.length + 250)) :
    Meets w p f ((restoreSplitDrawingSpec w).withCost
      fun x _ => 410 * (x.2.2.2.elim 0 fun A => A.encode.length) + 320) := by
  sep_enter ⟨labels, K, edges, E⟩ with hw ha hfit hvals hlabels
  let C := encList K
  let D := encPairs edges
  let tail := match E with | none => [0] | some A => 1 :: A.encode
  have hf : splitWords K edges E = (C ++ D) ++ tail := rfl
  have hC : C.length = 1 + K.length := by simp [C, encList, Nat.add_comm]
  have hD : D.length = 1 + edges.length + edges.length := by
    simp only [D, encPairs, List.length_cons, pair_body_length]
    wr_omega
  have hcpos : 0 < C.length := by wr_omega
  have hdpos : 0 < D.length := by wr_omega
  have hc0 : C[0]'hcpos = K.length := rfl
  have hd0 : D[0]'hdpos = edges.length := rfl
  have htotal : (splitWords K edges E).length = C.length + D.length + tail.length := by
    rw [hf, List.length_append, List.length_append]
  have hbC : b + C.length < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  rw [hf]
  sep_apply Assn.list_append b (C ++ D) tail
  sep_apply Assn.list_append b C D
  simp only [List.length_append]
  sep_step
  rw [hc0]
  sep_step
  have hePtr : edgePtr = b + C.length := by wr_omega
  rw [hePtr]
  sep_step
  rw [hd0]
  sep_step
  have htPtr : tagPtr = b + (C.length + D.length) := by wr_omega
  rw [htPtr]
  cases E with
  | none =>
    have ht : tail = 0 :: [] := rfl
    have htlen : tail.length = 1 := rfl
    rw [ht]
    sep_apply Assn.list_cons (b + (C.length + D.length)) 0 []
    sep_step
    have hret : b + (C.length + D.length) + 1 = b + (splitWords K edges none).length := by wr_omega
    have hmerge : Assn.list b (splitWords K edges none) =
        Assn.list b C * Assn.list (b + C.length) D *
          ((b + (C.length + D.length)) ↦ 0) *
          Assn.list (b + (C.length + D.length) + 1) [] := by
      rw [hf, ht, Assn.list_append, Assn.list_append, List.length_append, Assn.list_cons]
      ac_rfl
    sep_apply hmerge.symm
    sep_run
  | some A =>
    have ht : tail = 1 :: A.encode := rfl
    have htlen : tail.length = A.encode.length + 1 := rfl
    obtain ⟨hA, hM, hV⟩ := hlabels A (by simp)
    have hdrawFit : b + (C.length + D.length) + 1 + A.encode.length < 2 ^ w := by wr_omega
    rw [ht]
    sep_apply Assn.list_cons (b + (C.length + D.length)) 1 A.encode
    sep_step
    sep_step
    sep_step from (labels, A)
    have hret : finish = b + (splitWords K edges (some A)).length := by wr_omega
    have hretFit : finish < 2 ^ w := by wr_omega
    let B := A.relabel fun v => labels.getD v 0
    have hmerge : Assn.list b (splitWords K edges (some B)) =
        Assn.list b C * Assn.list (b + C.length) D *
          ((b + (C.length + D.length)) ↦ 1) *
          Assn.list (b + (C.length + D.length) + 1) B.encode := by
      change Assn.list b ((C ++ D) ++ 1 :: B.encode) = _
      rw [Assn.list_append, Assn.list_append, List.length_append, Assn.list_cons]
      ac_rfl
    sep_apply hmerge.symm
    sep_run
    change (0 : ℤ) ≤ ((410 * A.encode.length + 320 : ℕ) : ℤ) - 30 -
      ((410 * A.encode.length + 250 : ℕ) : ℤ) - 8
    wr_omega

/-- Copy the tagged embedding record to its place in the decomposition. -/
wram_def copySplitDrawing (copyP : ℕ) (a, out, len) {
  n := mem[a]
  edgePtr := a + 1 + n
  m := mem[edgePtr]
  tagPtr := edgePtr + 1 + m + m
  words := len - (tagPtr - a)
  tmp := copyP(tagPtr, out, words)
  return out + words
}

def splitDrawingWords (E : Option AlmostEmbedding) : List ℕ :=
  E.elim [0] fun A => 1 :: A.encode

def copySplitDrawingSpec (w : ℕ) :
    Spec (List ℕ × List (ℕ × ℕ) × Option AlmostEmbedding × List ℕ) where
  pre := fun (K, edges, E, old) args => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, out, (splitWords K edges E).length] ∧
      1 < 2 ^ w ∧ a + (splitWords K edges E).length < 2 ^ w ∧
      (splitWords K edges E).length < 2 ^ w ∧
      out + old.length < 2 ^ w ∧ old.length = (splitDrawingWords E).length⌝ *
    Assn.list a (splitWords K edges E) * Assn.list out old
  post := fun (K, edges, E, _) args finish => ⨆ (a : ℕ) (out : ℕ),
    ⌜args = [a, out, (splitWords K edges E).length] ∧
      finish = out + (splitDrawingWords E).length⌝ *
    Assn.list a (splitWords K edges E) * Assn.list out (splitDrawingWords E)

/-- Only the tagged embedding is copied. The centre and torso lists stay in place. -/
theorem copySplitDrawing_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (copySplitDrawing copyP))
    (hc : p.procs[copyP]? = some WordRAM.Std.copy) :
    Meets w p f ((copySplitDrawingSpec w).withCost
      fun x _ => 17 * (splitDrawingWords x.2.2.1).length + 80) := by
  have hcopy := WordRAM.Std.copy_meets (w := w) hc
  sep_enter ⟨K, edges, E, old⟩ with hw ha hlen hout hold
  let C := encList K
  let D := encPairs edges
  let W := splitDrawingWords E
  have hf : splitWords K edges E = (C ++ D) ++ W := by cases E <;> rfl
  have hC : C.length = 1 + K.length := by simp [C, encList, Nat.add_comm]
  have hD : D.length = 1 + edges.length + edges.length := by
    simp only [D, encPairs, List.length_cons, pair_body_length]
    wr_omega
  have hcpos : 0 < C.length := by wr_omega
  have hdpos : 0 < D.length := by wr_omega
  have hc0 : C[0]'hcpos = K.length := rfl
  have hd0 : D[0]'hdpos = edges.length := rfl
  have htotal : (splitWords K edges E).length = C.length + D.length + W.length := by
    rw [hf, List.length_append, List.length_append]
  have hbC : a + C.length < 2 ^ w := by wr_omega
  have hW : W.length = old.length := hold.symm
  have hout' : out + W.length < 2 ^ w := by wr_omega
  rw [hf]
  sep_apply Assn.list_append a (C ++ D) W
  sep_apply Assn.list_append a C D
  simp only [List.length_append]
  sep_step
  rw [hc0]
  sep_step
  have hePtr : edgePtr = a + C.length := by wr_omega
  rw [hePtr]
  sep_step
  rw [hd0]
  sep_step
  have htPtr : tagPtr = a + (C.length + D.length) := by wr_omega
  rw [htPtr]
  sep_step
  have hwords : words = W.length := by wr_omega
  rw [hwords]
  sep_step from (W, old)
  have hmerge : Assn.list a ((C ++ D) ++ W) =
      Assn.list a C * Assn.list (a + C.length) D *
        Assn.list (a + (C.length + D.length)) W := by
    rw [Assn.list_append, Assn.list_append, List.length_append]
  sep_apply hmerge.symm
  sep_run

/-- Restore the original labels and emit the tagged drawing record. -/
wram_def emitSplitDrawing (restoreP copyP : ℕ) (table, a, out, len) {
  tmp := restoreP(table, a)
  finish := copyP(a, out, len)
  return finish
}

def emitSplitDrawingSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List (ℕ × ℕ) × Option AlmostEmbedding × List ℕ) where
  pre := fun (labels, K, edges, E, old) args => ⨆ (a : ℕ) (b : ℕ) (out : ℕ),
    ⌜args = [a, b, out, (splitWords K edges E).length] ∧
      2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧ b + (splitWords K edges E).length < 2 ^ w ∧
      out + old.length < 2 ^ w ∧ old.length = (splitDrawingWords E).length ∧
      (∀ v ∈ labels, v + 1 < 2 ^ w) ∧
      (∀ A ∈ E, (∀ v ∈ A.apex, v < labels.length) ∧
        (∀ x v, A.map.lab x = some v → v < labels.length) ∧
        (∀ W ∈ A.vortices, W.labelsFit labels.length))⌝ *
    Assn.list a labels * Assn.list b (splitWords K edges E) * Assn.list out old
  post := fun (labels, K, edges, E, _) args finish => ⨆ (a : ℕ) (b : ℕ) (out : ℕ),
    let E' := E.map fun A => A.relabel fun v => labels.getD v 0
    ⌜args = [a, b, out, (splitWords K edges E).length] ∧ finish = out + (splitDrawingWords E).length⌝ *
    Assn.list a labels * Assn.list b (splitWords K edges E') *
    Assn.list out (splitDrawingWords E')

private theorem splitDrawingWords_relabel_length (E : Option AlmostEmbedding) (g : ℕ → ℕ) :
    (splitDrawingWords (E.map fun A => A.relabel g)).length = (splitDrawingWords E).length := by
  cases E with
  | none => rfl
  | some A =>
    simp only [Option.map_some, splitDrawingWords, Option.elim_some, List.length_cons,
      AlmostEmbedding.relabel_encode_length]

/-- Emit the relabeled drawing in time linear in its encoded length. -/
theorem emitSplitDrawing_meets {w : ℕ} {p : Program} {f restoreP copyP : ℕ}
    (hp : p.procs[f]? = some (emitSplitDrawing restoreP copyP))
    (hr : Meets w p restoreP ((restoreSplitDrawingSpec w).withCost
      fun x _ => 410 * (x.2.2.2.elim 0 fun A => A.encode.length) + 320))
    (hc : Meets w p copyP ((copySplitDrawingSpec w).withCost
      fun x _ => 17 * (splitDrawingWords x.2.2.1).length + 80)) :
    Meets w p f ((emitSplitDrawingSpec w).withCost
      fun x _ => 427 * (splitDrawingWords x.2.2.2.1).length + 420) := by
  sep_enter ⟨labels, K, edges, E, old⟩ with hw ha hb hout hlen hvals hlabels
  let E' := E.map fun A => A.relabel fun v => labels.getD v 0
  have hW : (splitDrawingWords E').length = (splitDrawingWords E).length :=
    splitDrawingWords_relabel_length E _
  have hS : (splitWords K edges E').length = (splitWords K edges E).length := by
    cases E with
    | none => rfl
    | some A =>
      simp only [E', Option.map_some, splitWords, List.length_append, List.length_cons,
        AlmostEmbedding.relabel_encode_length]
  have hb' : b + (splitWords K edges E').length < 2 ^ w := hS.symm ▸ hb
  have hSfit : (splitWords K edges E').length < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hlen' : old.length = (splitDrawingWords E').length := hlen.trans hW.symm
  have hcost : E.elim 0 (fun A => A.encode.length) ≤ (splitDrawingWords E).length := by
    cases E <;> simp [splitDrawingWords]
  sep_step from (labels, K, edges, E)
  rw [← hS]
  sep_step from (K, edges, E', old)
  rw [hS]
  have hret : finish = out + (splitDrawingWords E).length := by wr_omega
  have hretFit : finish < 2 ^ w := by wr_omega
  sep_run

end MinorDecomp

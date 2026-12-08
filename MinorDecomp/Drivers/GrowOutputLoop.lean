module

public import MinorDecomp.Drivers.GrowOutputStreams
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Flattening the saved Grow nodes

The output pass follows the saved links. Its invariant records which
prefix of each of the three streams has already been copied.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Copy the list of saved nodes into the three output streams. -/
wram_def copyGrowOutput (recordP : ℕ) (first, count, cursor) {
  record := first
  for i in 0 .. count {
    next := recordP(record, cursor, i)
    record := next
  }
  return 0
}

def copyGrowOutputSpec (w : ℕ) : Spec (List GrowSavedNode × ℕ × ℕ × ℕ) where
  pre := fun (xs, b, e, d) args => ⨆ (a : ℕ),
    ⌜args = [growSavedHead xs, xs.length, a] ∧ 5 < 2 ^ w ∧ a + 2 < 2 ^ w ∧
      b + (growBagStream xs).length < 2 ^ w ∧ e + (growEdgeStream 0 xs).length < 2 ^ w ∧
      d + (growDrawingStream xs).length < 2 ^ w ∧
      (∀ x ∈ xs, x.address + 5 + (encList x.bag).length < 2 ^ w ∧
        x.drawingAddress + (splitDrawingWords x.drawing).length < 2 ^ w)⌝ *
    growOutputCursor a b e d * growSavedRecords xs *
    Assn.free b (growBagStream xs).length * Assn.free e (growEdgeStream 0 xs).length *
    Assn.free d (growDrawingStream xs).length
  post := fun (xs, b, e, d) args ret => ⨆ (a : ℕ),
    ⌜args = [growSavedHead xs, xs.length, a] ∧ ret = 0⌝ *
    Assn.list b (growBagStream xs) * Assn.list e (growEdgeStream 0 xs) *
    Assn.list d (growDrawingStream xs) *
    growSavedBlocks xs * Assn.block a 3

private theorem stream_fit {w a : ℕ} {past next rest full : List ℕ}
    (h : past ++ (next ++ rest) = full) (hf : a + full.length < 2 ^ w) :
    a + past.length + next.length < 2 ^ w := by
  rw [← h, List.length_append, List.length_append] at hf
  wr_omega

/-- The output pass costs linear time in the node count and output length. -/
theorem copyGrowOutput_meets {w : ℕ} {p : Program} {f recordP : ℕ}
    (hp : p.procs[f]? = some (copyGrowOutput recordP))
    (hr : Meets w p recordP ((copyGrowSavedNodeSpec w).withCost fun (x, _, _, _, _, _) _ =>
      17 * ((encList x.bag).length + (splitDrawingWords x.drawing).length) + 150)) :
    Meets w p f ((copyGrowOutputSpec w).withCost fun (xs, _, _, _) _ =>
      17 * ((growBagStream xs).length + (growDrawingStream xs).length) + 200 * xs.length + 40) := by
  sep_enter ⟨xs, b, e, d⟩ with hw ha hb he hd hrecords
  let B := growBagStream xs
  let E := growEdgeStream 0 xs
  let D := growDrawingStream xs
  let bs i := growBagStream (xs.drop i)
  let es i := growEdgeStream i (xs.drop i)
  let ds i := growDrawingStream (xs.drop i)
  sep_step
  sep_apply (show Assn.free b B.length = Assn.list b [] * Assn.free (b + ([] : List ℕ).length) B.length by simp)
  sep_apply (show Assn.free e E.length = Assn.list e [] * Assn.free (e + ([] : List ℕ).length) E.length by simp)
  sep_apply (show Assn.free d D.length = Assn.list d [] * Assn.free (d + ([] : List ℕ).length) D.length by simp)
  sep_apply (show growSavedRecords xs = growSavedBlocks (xs.take 0) * growSavedRecords xs by
    simp [growSavedBlocks])
  sep_for (fun i (st : ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
    ⟨[growSavedHead xs, xs.length, a, st.1, i, st.2.1], i ≤ xs.length ∧
      st.1 = growSavedHead (xs.drop i) ∧
      st.2.2.1 ++ bs i = B ∧ st.2.2.2.1 ++ es i = E ∧ st.2.2.2.2 ++ ds i = D,
      17 * ((bs i).length + (ds i).length) + 180 * (xs.length - i) + 5,
      [growSavedBlocks (xs.take i), growSavedRecords (xs.drop i),
        growOutputCursor a (b + st.2.2.1.length) (e + st.2.2.2.1.length) (d + st.2.2.2.2.length),
        Assn.list b st.2.2.1, Assn.list e st.2.2.2.1, Assn.list d st.2.2.2.2,
        Assn.free (b + st.2.2.1.length) (bs i).length,
        Assn.free (e + st.2.2.2.1.length) (es i).length,
        Assn.free (d + st.2.2.2.2.length) (ds i).length]⟩) with ⟨cur, prev, doneB, doneE, doneD⟩
  · let x := xs[i]
    let rest := xs.drop (i + 1)
    let xb := encList x.bag
    let xe := growParentWords x.parent i
    let xd := splitDrawingWords x.drawing
    have hdrop : xs.drop i = x :: rest := List.drop_eq_getElem_cons hhi
    have hbs : bs i = xb ++ bs (i + 1) := by
      unfold bs
      rw [hdrop]
      rfl
    have hes : es i = xe ++ es (i + 1) := by
      unfold es
      rw [hdrop]
      rfl
    have hds : ds i = xd ++ ds (i + 1) := by
      unfold ds
      rw [hdrop]
      rfl
    have hB : doneB ++ (xb ++ bs (i + 1)) = B := hbs ▸ hinv_2
    have hE : doneE ++ (xe ++ es (i + 1)) = E := hes ▸ hinv_3
    have hD : doneD ++ (xd ++ ds (i + 1)) = D := hds ▸ hinv_4
    have hbfit := stream_fit hB hb
    have hefit := stream_fit hE he
    have hdfit := stream_fit hD hd
    obtain ⟨hxbag, hxdraw⟩ := hrecords x (List.getElem_mem hhi)
    have hcur : cur = x.address := by rw [hinv_1, hdrop]; rfl
    rw [hcur, hbs, hes, hds, hdrop]
    simp only [List.length_append]
    sep_apply (show growSavedRecords (x :: rest) =
      growSavedBody x * (x.address + 4 ↦ growSavedHead rest) * growSavedRecords rest from rfl)
    sep_apply Assn.free_add (b + doneB.length) xb.length (bs (i + 1)).length
    sep_apply Assn.free_add' (e + doneE.length) xe.length (es (i + 1)).length
    sep_apply Assn.free_add (d + doneD.length) xd.length (ds (i + 1)).length
    sep_step from (x, i, growSavedHead rest, b + doneB.length, e + doneE.length, d + doneD.length)
    sep_apply (Assn.list_append b doneB xb).symm
    sep_apply (Assn.list_append e doneE xe).symm
    sep_apply (Assn.list_append d doneD xd).symm
    have htake_succ : growSavedBlocks (xs.take i) * growSavedBody x *
        (x.address + 4 ↦ growSavedHead rest) ≤ growSavedBlocks (xs.take (i + 1)) := by
      rw [List.take_succ_eq_append_getElem hhi, growSavedBlocks_append]
      simp only [growSavedBlocks, mul_one]
      have hlink : (x.address + 4 ↦ growSavedHead rest) ≤ Assn.block (x.address + 4) 1 := by
        simpa [Assn.list_singleton] using Assn.list_le_block (a := x.address + 4) (l := [growSavedHead rest]) rfl
      rw [mul_assoc]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl hlink)
    sep_apply htake_succ
    simp only [Nat.add_assoc]
    have hB' : (doneB ++ xb) ++ bs (i + 1) = B := by simpa only [List.append_assoc] using hB
    have hE' : (doneE ++ xe) ++ es (i + 1) = E := by simpa only [List.append_assoc] using hE
    have hD' : (doneD ++ xd) ++ ds (i + 1) = D := by simpa only [List.append_assoc] using hD
    sep_run
    simp only [List.length_append]
    dsimp only [xb, xe, xd]
    sep_entail
  · have hnil : xs.drop xs.length = [] := List.drop_eq_nil_of_le le_rfl
    have htake_all : xs.take xs.length = xs := List.take_length
    have hbs : bs xs.length = [] := by unfold bs; rw [hnil]; rfl
    have hes : es xs.length = [] := by unfold es; rw [hnil]; rfl
    have hds : ds xs.length = [] := by unfold ds; rw [hnil]; rfl
    rw [hbs] at hinv_2
    rw [hes] at hinv_3
    rw [hds] at hinv_4
    simp only [List.append_nil] at hinv_2 hinv_3 hinv_4
    rw [hbs, hes, hds, hnil, htake_all, hinv_2, hinv_3, hinv_4]
    simp only [List.length_nil, growSavedRecords, Assn.free_zero]
    sep_apply cursor_split a (b + B.length) (e + E.length) (d + D.length)
    have hcur_blk : (a ↦ (b + B.length)) * (a + 1 ↦ (e + E.length)) * (a + 2 ↦ (d + D.length)) ≤
        Assn.block a 3 := by
      have hlist : (a ↦ (b + B.length)) * (a + 1 ↦ (e + E.length)) * (a + 2 ↦ (d + D.length)) =
          Assn.list a [b + B.length, e + E.length, d + D.length] := by
        simp [Assn.list_cons, mul_assoc]
      rw [hlist]
      exact Assn.list_le_block rfl
    sep_apply hcur_blk
    sep_run
  · simp only [bs, es, ds, List.drop_zero, List.length_nil, Nat.add_zero]
    sep_entail

end MinorDecomp

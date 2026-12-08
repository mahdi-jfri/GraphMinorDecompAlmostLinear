module

public import MinorDecomp.Lean.ML48One
import MinorDecomp.Wram.FastArithHook

/-!
# The output of Main Lemma 4.8 as `D.encode`

`combineMain` writes the tree decomposition `D` that it finds as offsets and bags
(`Assn.adj`) and its tree edges as `edgeCells`. The stage spec `ml48Spec` asks for `D.encode`:
the number of bags, each bag with its length first, then the number of tree edges and the
cells of the edges. The program `ml48Out` writes this from the first form, in time linear in
the size of `D`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The bag `G i` is the slice of the targets from `start G i` on, of its length. -/
lemma ml48_targets_slice (G : ℕ → List ℕ) {i K : ℕ} (hi : i < K) :
    ((targets K G).drop (start G i)).take (G i).length = G i := by
  have h1 := ml48_targets_take G (show i + 1 ≤ K by wr_omega)
  have h2 := ml48_targets_take G hi.le
  rw [List.take_drop, ← start_succ, h1, targets_succ,
    List.drop_left' (by rw [length_targets])]

/-- The words of the first `i` bags with their lengths, after the number of bags. -/
def ml48EncPre (D : TreeDecomp) (i : ℕ) : List ℕ :=
  D.bags.length :: (D.bags.take i).flatMap encList

lemma ml48_length_encPre (D : TreeDecomp) {i : ℕ} (hi : i ≤ D.bags.length) :
    (ml48EncPre D i).length = 1 + i + start (cliqBags D) i := by
  rw [ml48EncPre, List.length_cons, ml48_take_flatMap_length D hi]; ring

lemma ml48_encPre_step (D : TreeDecomp) {i : ℕ} (hi : i < D.bags.length) :
    ml48EncPre D (i + 1) = ml48EncPre D i ++ (D.bags[i].length :: D.bags[i]) := by
  rw [ml48EncPre, ml48EncPre, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.flatMap_append]
  simp [encList]

/-- One more bag in the output: its length, then its words. -/
lemma ml48_out_step (D : TreeDecomp) (Y : List ℕ) {i : ℕ} (hi : i < D.bags.length)
    (hY : 1 + i + start (cliqBags D) (i + 1) + 1 ≤ Y.length + 0) :
    let P := ml48EncPre D i ++ Y.drop (1 + i + start (cliqBags D) i)
    let P' := P.set (1 + i + start (cliqBags D) i) D.bags[i].length
    P'.take (1 + i + start (cliqBags D) i + 1) ++
        (D.bags[i] ++ P'.drop (1 + i + start (cliqBags D) i + 1 + D.bags[i].length)) =
      ml48EncPre D (i + 1) ++ Y.drop (1 + (i + 1) + start (cliqBags D) (i + 1)) := by
  intro P P'
  have hl := ml48_length_encPre D hi.le
  have hs := start_succ (cliqBags D) i
  rw [ml48_cliqBags_eq D hi] at hs
  have hP' : P' = ml48EncPre D i ++ (D.bags[i].length ::
      Y.drop (1 + i + start (cliqBags D) i + 1)) := by
    simp only [P', P]
    rw [List.set_append_right _ _ (by wr_omega), hl, Nat.sub_self,
      ← List.drop_drop, List.drop_eq_getElem_cons (by simp; wr_omega), List.set_cons_zero,
      List.drop_drop,
      show 1 + i + (start (cliqBags D) i + 1) = 1 + i + start (cliqBags D) i + 1 by wr_omega]
  rw [hP', ml48_encPre_step D hi]
  have e1 : 1 + i + start (cliqBags D) i + 1 =
      (ml48EncPre D i ++ [D.bags[i].length]).length := by simp [hl]
  rw [show ml48EncPre D i ++ D.bags[i].length :: Y.drop (1 + i + start (cliqBags D) i + 1) =
    (ml48EncPre D i ++ [D.bags[i].length]) ++ Y.drop (1 + i + start (cliqBags D) i + 1) by simp,
    e1, List.take_left, ← e1, ml48_drop_add (by rw [e1]), List.drop_drop]
  rw [show 1 + (i + 1) + start (cliqBags D) (i + 1) =
    1 + i + start (cliqBags D) i + 1 + D.bags[i].length by wr_omega]
  simp

lemma ml48_set_zero (Y : List ℕ) (v : ℕ) (h : 0 < Y.length) : Y.set 0 v = v :: Y.drop 1 := by
  cases Y with
  | nil => simp at h
  | cons y Y => simp

/-- The last part of the output: the number of tree edges and their cells. -/
lemma ml48_out_last (A C Y : List ℕ) (m : ℕ) (hY : A.length + 1 + C.length ≤ Y.length) :
    ((A ++ Y.drop A.length).set A.length m).take (A.length + 1) ++
        ((C.drop 0).take C.length ++
          ((A ++ Y.drop A.length).set A.length m).drop (A.length + 1 + C.length)) =
      A ++ (m :: C) ++ Y.drop (A.length + 1 + C.length) := by
  have hP : (A ++ Y.drop A.length).set A.length m = (A ++ [m]) ++ Y.drop (A.length + 1) := by
    rw [List.set_append_right _ _ (le_refl _), Nat.sub_self,
      List.drop_eq_getElem_cons (by wr_omega), List.set_cons_zero]
    simp
  have hl : (A ++ [m]).length = A.length + 1 := by simp
  rw [hP, List.take_left' hl, ml48_drop_add hl, List.drop_drop, List.drop_zero,
    List.take_of_length_le (le_refl _)]
  simp [Nat.add_comm C.length]

/-- Write `D.encode` at `dst`, from the bags of `D` as offsets at `bo` and targets at `bb` and
the cells of its `K - 1` tree edges at `eP`. The result is the length of `D.encode`. -/
wram_def ml48Out (sliceP : ℕ) (bo, bb, K, eP, dst) {
  mem[dst] := K
  o := 1
  for i in 0 .. K {
    a := mem[bo + i]
    b := mem[(bo + i) + 1]
    len := b - a
    mem[dst + o] := len
    z := sliceP(bb, a, dst, o + 1, len)
    o := (o + len) + 1
  }
  m := K - 1
  mem[dst + o] := m
  z := sliceP(eP, 0, dst, o + 1, 2 * m)
  return (o + 1) + 2 * m
}

/-- `ml48Out`: from `D` in the form of `combineMain`, write `D.encode` over the first words of
the list `Y` at `dst`. The tree of `D` has one edge less than it has nodes. -/
def ml48OutSpec (w : ℕ) : Spec (TreeDecomp × List ℕ) where
  pre := fun (D, Y) args => ⨆ (bo : ℕ) (bb : ℕ) (eP : ℕ) (dst : ℕ),
    ⌜args = [bo, bb, D.bags.length, eP, dst] ∧ D.treeEdges.length + 1 = D.bags.length ∧
      D.encode.length ≤ Y.length ∧ 1 < 2 ^ w ∧ bo + D.bags.length + 1 < 2 ^ w ∧
      bb + start (cliqBags D) D.bags.length < 2 ^ w ∧ eP + 2 * D.treeEdges.length < 2 ^ w ∧
      dst + Y.length < 2 ^ w⌝ *
    Assn.adj bo bb D.bags.length (cliqBags D) * Assn.list eP (edgeCells D.treeEdges) *
      Assn.list dst Y
  post := fun (D, Y) args r => ⨆ (bo : ℕ) (bb : ℕ) (eP : ℕ) (dst : ℕ),
    ⌜args = [bo, bb, D.bags.length, eP, dst] ∧ r = D.encode.length⌝ *
    Assn.adj bo bb D.bags.length (cliqBags D) * Assn.list eP (edgeCells D.treeEdges) *
      Assn.list dst (D.encode ++ Y.drop D.encode.length)

lemma ml48_encode_length (D : TreeDecomp) :
    D.encode.length = 1 + D.bags.length + start (cliqBags D) D.bags.length + 1 +
      2 * D.treeEdges.length := by
  rw [TreeDecomp.encode, List.length_append, ml48_enc_length]
  simp only [encPairs, List.length_cons]
  rw [show D.treeEdges.flatMap (fun p => [p.1, p.2]) = edgeCells D.treeEdges from rfl,
    length_edgeCells]
  ring

theorem ml48Out_meets {w : ℕ} {p : Program} {f sliceP : ℕ}
    (hp : p.procs[f]? = some (ml48Out sliceP))
    (hsl : Meets w p sliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((ml48OutSpec w).withCost fun x _ =>
      80 * x.1.bags.length + 30 * start (cliqBags x.1) x.1.bags.length +
        50 * x.1.treeEdges.length + 100) := by
  sep_enter ⟨D, Y⟩ with hm hY hw hbo hbb heP hdst
  have hel := ml48_encode_length D
  have hlE : (edgeCells D.treeEdges).length = 2 * D.treeEdges.length := by
    rw [length_edgeCells]; ring
  sep_apply (adj_eq bo bb D.bags.length (cliqBags D)).symm
  sep_step
  rw [ml48_set_zero Y _ (by wr_omega), show D.bags.length :: Y.drop 1 =
    ml48EncPre D 0 ++ Y.drop (1 + 0 + start (cliqBags D) 0) by simp [ml48EncPre, start_zero]]
  sep_step
  have hs0 : start (cliqBags D) 0 = 0 := start_zero _
  sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ) => ⟨[bo, bb, D.bags.length, eP, dst,
      1 + i + start (cliqBags D) i, i, t.1, t.2.1, t.2.2.1, t.2.2.2, 0], i ≤ D.bags.length,
    70 * (D.bags.length - i) + 30 * (start (cliqBags D) D.bags.length - start (cliqBags D) i) +
      50 * D.treeEdges.length + 60,
    [Assn.list bo (offsets D.bags.length (cliqBags D)),
      Assn.list bb (targets D.bags.length (cliqBags D)), Assn.list eP (edgeCells D.treeEdges),
      Assn.list dst (ml48EncPre D i ++ Y.drop (1 + i + start (cliqBags D) i))]⟩) with
    ⟨ta, tb, tl, tz⟩
  · have hK : i < D.bags.length := hhi
    have hcl := ml48_cliqBags_eq D hK
    have hs1 := start_succ (cliqBags D) i
    rw [hcl] at hs1
    have hm1 := start_mono (cliqBags D) (show i + 1 ≤ D.bags.length by wr_omega)
    have ho0 := ml48_offsets_getElem (cliqBags D) (n := D.bags.length) hK.le
    have ho1 := ml48_offsets_getElem (cliqBags D) (n := D.bags.length)
      (show i + 1 ≤ D.bags.length by wr_omega)
    have hlo := length_offsets D.bags.length (cliqBags D)
    have hlt := length_targets D.bags.length (cliqBags D)
    have hlP := ml48_length_encPre D hK.le
    have hlD : (ml48EncPre D i ++ Y.drop (1 + i + start (cliqBags D) i)).length = Y.length := by
      simp only [List.length_append, List.length_drop, hlP]; wr_omega
    have hsl := ml48_targets_slice (cliqBags D) hK
    rw [hcl] at hsl
    have hst := ml48_out_step D Y hK (by wr_omega)
    sep_step
    sep_step
    obtain rfl : a = start (cliqBags D) i := ha.trans ho0
    obtain rfl : b = start (cliqBags D) (i + 1) := hb.trans ho1
    sep_step
    obtain rfl : len = D.bags[i].length := by wr_omega
    sep_step
    sep_step from (targets D.bags.length (cliqBags D),
      (ml48EncPre D i ++ Y.drop (1 + i + start (cliqBags D) i)).set
        (1 + i + start (cliqBags D) i) D.bags[i].length,
      start (cliqBags D) i, 1 + i + start (cliqBags D) i + 1, D.bags[i].length)
    rw [hsl, hst]
    sep_run
  · have hEnc : ml48EncPre D D.bags.length = encLists D.bags := by
      simp [ml48EncPre, encLists]
    have hel2 := ml48_enc_length D
    have hD : D.encode = encLists D.bags ++ (D.treeEdges.length :: edgeCells D.treeEdges) := rfl
    rw [hEnc, show 1 + D.bags.length + start (cliqBags D) D.bags.length =
      (encLists D.bags).length by rw [hel2]]
    sep_step
    obtain rfl : m = D.treeEdges.length := by wr_omega
    sep_step
    sep_step from (edgeCells D.treeEdges, (encLists D.bags ++
        Y.drop (encLists D.bags).length).set (encLists D.bags).length D.treeEdges.length,
      0, (encLists D.bags).length + 1, (edgeCells D.treeEdges).length)
    rw [ml48_out_last _ _ _ _ (by wr_omega), ← hD,
      show (encLists D.bags).length + 1 + (edgeCells D.treeEdges).length = D.encode.length by
        wr_omega]
    sep_run
    rw [← adj_eq]
    sep_entail

end MinorDecomp

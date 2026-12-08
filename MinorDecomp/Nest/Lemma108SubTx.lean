module

public import MinorDecomp.Crooked.SegAlgo
public import WordRAM.Std.Array
public import WordRAM.Std.ListFacts
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# A part of a transaction as words (a step of `splitEntry`)

The input of Lemma 10.7 in the split holds two transactions made of paths of `Q`: the group and
the guards (`SplitInput.in107_enc`). This file writes such a transaction from the words of `Q`
and the list `idx` of the places of its paths.

* `l108Offs`: the place `pathWordOff Ps k` of each path `k` in the words of the transaction, and
  the length of the words at the end.
* `l108SubTx`: the words of `⟨idx.map (Ps.getD · ⟨[], []⟩)⟩`, one path copied at a time, from
  these places.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The places of the paths -/

/-- The places of the paths of `Ps` in the words of `⟨Ps⟩`, and the length of these words. -/
def l108OffWords (Ps : List Path) : List ℕ :=
  List.ofFn fun k : Fin (Ps.length + 1) => pathWordOff Ps k

theorem l108OffWords_length (Ps : List Path) : (l108OffWords Ps).length = Ps.length + 1 := by
  simp [l108OffWords]

theorem l108OffWords_getElem (Ps : List Path) {k : ℕ} (hk : k < (l108OffWords Ps).length) :
    (l108OffWords Ps)[k] = pathWordOff Ps k := by
  simp only [l108OffWords, List.getElem_ofFn]

/-- For each path `k < u` of a transaction, write its place at `dst + k`, and the length of the
words at `dst + u`. -/
wram_def l108Offs (tx, u, dst) {
  off := 1
  for k in 0 .. u {
    mem[dst + k] := off
    vl := mem[tx + off]
    el := mem[tx + off + 1 + vl]
    off := off + 2 + vl + el
  }
  mem[dst + u] := off
  return 0
}

/-- `l108Offs` writes the places of the paths of `⟨Ps⟩` in a free block of `|Ps| + 1` words. -/
def l108OffsSpec (w : ℕ) : Spec (List Path) where
  pre := fun Ps args => ⨆ (tx : ℕ) (dst : ℕ),
    ⌜args = [tx, Ps.length, dst] ∧ 1 < 2 ^ w ∧ tx + (Transaction.mk Ps).encode.length < 2 ^ w ∧
      dst + Ps.length + 1 < 2 ^ w⌝ *
    Assn.list tx (Transaction.mk Ps).encode * Assn.free dst (Ps.length + 1)
  post := fun Ps args v => ⨆ (tx : ℕ) (dst : ℕ),
    ⌜args = [tx, Ps.length, dst] ∧ v = 0⌝ *
    Assn.list tx (Transaction.mk Ps).encode * Assn.list dst (l108OffWords Ps)

theorem pathWordOff_length (Ps : List Path) :
    pathWordOff Ps Ps.length = (Transaction.mk Ps).encode.length := by
  simp [pathWordOff, Transaction.encode]; wr_omega

/-- `l108Offs` meets `l108OffsSpec` in time `60 u + 30`. -/
theorem l108Offs_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108Offs) :
    Meets w p f ((l108OffsSpec w).withCost fun Ps _ => 60 * Ps.length + 30) := by
  sep_enter Ps with hw htx hdst
  have hLl := l108OffWords_length Ps
  sep_apply (show Assn.free dst (Ps.length + 1) = Assn.list dst
      ((l108OffWords Ps).take 0 ++ (List.replicate (Ps.length + 1) 0).drop 0) by simp [Assn.free])
  sep_step
  sep_for (fun k (st : ℕ × ℕ) => ⟨[tx, Ps.length, dst, pathWordOff Ps k, k, st.1, st.2],
    k ≤ Ps.length, 45 * (Ps.length - k) + 10,
    [Assn.list tx (Transaction.mk Ps).encode,
      Assn.list dst ((l108OffWords Ps).take k ++ (List.replicate (Ps.length + 1) 0).drop k)]⟩)
    with ⟨vl0, el0⟩
  · have hb := pathWordOff_add_le_tx_length hhi
    have hl := path_encode_length (Ps[k]'hhi)
    have hVL := tx_encode_getElem_vLen hhi
    have hEL := tx_encode_getElem_eLen hhi
    have hll : ((l108OffWords Ps).take k ++ (List.replicate (Ps.length + 1) 0).drop k).length =
        Ps.length + 1 := by simp [hLl]; wr_omega
    sep_step
    sep_step
    obtain rfl : vl = (Ps[k]'hhi).verts.length := by rw [hvl]; exact hVL
    sep_step
    obtain rfl : el = (Ps[k]'hhi).edges.length := by
      rw [hel, ← List.getD_eq_getElem _ 0, show pathWordOff Ps k + (Ps[k]'hhi).verts.length + 1 =
        pathWordOff Ps k + 1 + (Ps[k]'hhi).verts.length by wr_omega,
        List.getD_eq_getElem _ _ (by wr_omega)]
      exact hEL
    sep_step
    all_goals first
      | wr_omega
      | (rw [pathWordOff_succ hhi, hl]; wr_omega)
      | exact set_take_append_drop (by wr_omega) (by simp [hLl]) (l108OffWords_getElem Ps _)
  · have hlast := pathWordOff_length Ps
    sep_run
    rw [set_take_append_drop (by wr_omega) (by simp [hLl]) (l108OffWords_getElem Ps _)]
    rw [show Ps.length + 1 = (l108OffWords Ps).length from hLl.symm, List.take_length]
    simp

/-! ## The paths at given places -/

/-- The paths of `Ps` at the places `idx`. -/
def l108Sub (Ps : List Path) (idx : List ℕ) : List Path :=
  idx.map fun a => Ps.getD a ⟨[], []⟩

/-- The words of the first `j` paths of `l108Sub Ps idx`. -/
def l108SubPre (Ps : List Path) (idx : List ℕ) (j : ℕ) : List ℕ :=
  (l108Sub Ps (idx.take j)).flatMap Path.encode

theorem l108SubPre_succ {Ps : List Path} {idx : List ℕ} {j : ℕ} (hj : j < idx.length)
    (ha : idx[j] < Ps.length) :
    l108SubPre Ps idx (j + 1) = l108SubPre Ps idx j ++ (Ps[idx[j]]'ha).encode := by
  unfold l108SubPre l108Sub
  rw [List.take_succ_eq_append_getElem hj, List.map_append, List.flatMap_append]
  simp [List.getElem?_eq_getElem ha]

theorem l108SubPre_le {Ps : List Path} {idx : List ℕ} {j : ℕ} :
    (l108SubPre Ps idx j).length ≤ (l108SubPre Ps idx idx.length).length := by
  unfold l108SubPre l108Sub
  conv_rhs => rw [List.take_length, ← List.take_append_drop j idx]
  simp only [List.map_append, List.flatMap_append, List.length_append]
  wr_omega

theorem l108Sub_encode (Ps : List Path) (idx : List ℕ) :
    (Transaction.mk (l108Sub Ps idx)).encode = idx.length :: l108SubPre Ps idx idx.length := by
  simp [Transaction.encode, l108SubPre, l108Sub]

/-- The words of path `a` of a transaction. -/
theorem l108_tx_slice {Ps : List Path} {a : ℕ} (ha : a < Ps.length) :
    ((Transaction.mk Ps).encode.drop (pathWordOff Ps a)).take (Ps[a]'ha).encode.length =
      (Ps[a]'ha).encode := by
  have hsp := tx_encode_split_at ha
  have hpre : (Ps.length :: (Ps.take a).flatMap Path.encode).length = pathWordOff Ps a := by
    simp [pathWordOff]; wr_omega
  rw [hsp, List.append_assoc, ← hpre, List.drop_left, List.take_left]

theorem l108_copy_step (n : ℕ) (pre X : List ℕ) (R : ℕ) :
    ((n :: pre) ++ List.replicate R 0).take (1 + pre.length) ++
      (X ++ ((n :: pre) ++ List.replicate R 0).drop (1 + pre.length + X.length)) =
    (n :: (pre ++ X)) ++ List.replicate (R - X.length) 0 := by
  rw [show 1 + pre.length = (n :: pre).length by simp; wr_omega, List.take_left, List.drop_append,
    List.drop_replicate]
  simp

/-- The words of the transaction of the paths of `⟨Ps⟩` at the places `idx`, from the words of
`⟨Ps⟩` at `tx` and the places of its paths at `oP`. -/
wram_def l108SubTx (copyP : ℕ) (tx, oP, iP, m, dst) {
  mem[dst] := m
  pos := 1
  for j in 0 .. m {
    a := mem[iP + j]
    o := mem[oP + a]
    e := mem[oP + a + 1]
    len := e - o
    z2 := copyP(tx, o, dst, pos, len)
    pos := pos + len
  }
  return pos
}

/-- `l108SubTx` writes the words of `⟨l108Sub Ps idx⟩` and returns their number. -/
def l108SubTxSpec (w : ℕ) : Spec (List Path × List ℕ) where
  pre := fun (Ps, idx) args => ⨆ (tx : ℕ) (oP : ℕ) (iP : ℕ) (dst : ℕ),
    ⌜args = [tx, oP, iP, idx.length, dst] ∧ 1 < 2 ^ w ∧ (∀ a ∈ idx, a < Ps.length) ∧
      tx + (Transaction.mk Ps).encode.length < 2 ^ w ∧ oP + Ps.length + 1 < 2 ^ w ∧
      iP + idx.length < 2 ^ w ∧ dst + (Transaction.mk (l108Sub Ps idx)).encode.length < 2 ^ w⌝ *
    Assn.list tx (Transaction.mk Ps).encode * Assn.list oP (l108OffWords Ps) * Assn.list iP idx *
    Assn.free dst (Transaction.mk (l108Sub Ps idx)).encode.length
  post := fun (Ps, idx) args v => ⨆ (tx : ℕ) (oP : ℕ) (iP : ℕ) (dst : ℕ),
    ⌜args = [tx, oP, iP, idx.length, dst] ∧
      v = (Transaction.mk (l108Sub Ps idx)).encode.length⌝ *
    Assn.list tx (Transaction.mk Ps).encode * Assn.list oP (l108OffWords Ps) * Assn.list iP idx *
    Assn.list dst (Transaction.mk (l108Sub Ps idx)).encode

/-- `l108SubTx` meets `l108SubTxSpec` in time `25 L + 60 |idx| + 30`, where `L` is the length of
the words written, when `copyP` is `copySlice`. -/
theorem l108SubTx_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l108SubTx copyP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((l108SubTxSpec w).withCost fun x _ =>
      25 * (Transaction.mk (l108Sub x.1 x.2)).encode.length + 60 * x.2.length + 30) := by
  sep_enter ⟨Ps, idx⟩ with hw hidx htx hoP hiP hdst
  have hL := l108Sub_encode Ps idx
  wr_set L := (Transaction.mk (l108Sub Ps idx)).encode.length with hL_def
  have hLl : L = 1 + (l108SubPre Ps idx idx.length).length := by rw [hL_def, hL]; simp; wr_omega
  sep_apply (show Assn.free dst L = Assn.list dst (List.replicate L 0) from rfl)
  sep_step
  sep_step
  sep_apply (show Assn.list dst ((List.replicate L 0).set 0 idx.length) = Assn.list dst
      ((idx.length :: l108SubPre Ps idx 0) ++
        List.replicate (L - 1 - (l108SubPre Ps idx 0).length) 0) by
    conv_lhs => rw [show L = (L - 1) + 1 by wr_omega]
    simp [l108SubPre, l108Sub, List.replicate_succ])
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ) => ⟨[tx, oP, iP, idx.length, dst,
      1 + (l108SubPre Ps idx j).length, j, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
    j ≤ idx.length, 25 * (L - 1 - (l108SubPre Ps idx j).length) + 51 * (idx.length - j) + 10,
    [Assn.list tx (Transaction.mk Ps).encode, Assn.list iP idx, Assn.list oP (l108OffWords Ps),
      Assn.list dst ((idx.length :: l108SubPre Ps idx j) ++
        List.replicate (L - 1 - (l108SubPre Ps idx j).length) 0)]⟩) with ⟨a0, o0, e0, len0, z20⟩
  · have hIa : idx[j] < Ps.length := hidx _ (List.getElem_mem hhi)
    have hsucc := l108SubPre_succ hhi hIa
    have hle := l108SubPre_le (Ps := Ps) (idx := idx) (j := j + 1)
    have hb := pathWordOff_add_le_tx_length hIa
    have hoff := pathWordOff_succ hIa
    have hOl := l108OffWords_length Ps
    have hO := l108OffWords_getElem Ps (k := idx[j]) (by wr_omega)
    have hO1 := l108OffWords_getElem Ps (k := idx[j] + 1) (by wr_omega)
    have hslice := l108_tx_slice hIa
    have hX : (Ps[idx[j]]'hIa).encode.length ≤ L - 1 - (l108SubPre Ps idx j).length := by
      rw [hsucc, List.length_append] at hle; wr_omega
    have hcs := l108_copy_step idx.length (l108SubPre Ps idx j) (Ps[idx[j]]'hIa).encode
      (L - 1 - (l108SubPre Ps idx j).length)
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step from ((Transaction.mk Ps).encode, (idx.length :: l108SubPre Ps idx j) ++
        List.replicate (L - 1 - (l108SubPre Ps idx j).length) 0, pathWordOff Ps idx[j],
      1 + (l108SubPre Ps idx j).length, (Ps[idx[j]]'hIa).encode.length)
    sep_apply (show Assn.list dst (List.take (1 + (l108SubPre Ps idx j).length)
          ((idx.length :: l108SubPre Ps idx j) ++
            List.replicate (L - 1 - (l108SubPre Ps idx j).length) 0) ++
        (List.take (Ps[idx[j]]'hIa).encode.length
            (List.drop (pathWordOff Ps idx[j]) (Transaction.mk Ps).encode) ++
          List.drop (1 + (l108SubPre Ps idx j).length + (Ps[idx[j]]'hIa).encode.length)
            ((idx.length :: l108SubPre Ps idx j) ++
              List.replicate (L - 1 - (l108SubPre Ps idx j).length) 0))) =
        Assn.list dst ((idx.length :: l108SubPre Ps idx (j + 1)) ++
          List.replicate (L - 1 - (l108SubPre Ps idx (j + 1)).length) 0) by
      rw [hslice, hcs, hsucc, List.length_append, Nat.sub_sub])
    sep_run
    all_goals simp only [ho, he, hO, hO1, hoff, hsucc, List.length_append]
    all_goals wr_omega
  · sep_apply (show Assn.list dst ((idx.length :: l108SubPre Ps idx idx.length) ++
        List.replicate (L - 1 - (l108SubPre Ps idx idx.length).length) 0) =
        Assn.list dst (Transaction.mk (l108Sub Ps idx)).encode by
      rw [hL, show L - 1 - (l108SubPre Ps idx idx.length).length = 0 by wr_omega]
      simp)
    sep_run

end

end MinorDecomp

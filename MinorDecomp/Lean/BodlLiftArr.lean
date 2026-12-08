module

public import MinorDecomp.Lean.BodlLiftBags
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# The bags as adjacency arrays

The data structure of Lemma 3.16 (`cliqInit`, `CliqTD.lean`) reads the bags of a tree
decomposition from adjacency arrays: the bag of node `t` is the list `D.bags[t]`, at the place
`start t` of one array, and the places are in a second array. `tdBagArr` builds these two arrays
from the bags `encLists ls` as they are written in `D.encode`, in `O(|encLists ls|)` time. It
also returns the length of `encLists ls`, which is where the tree edges start.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The adjacency function of a list of bags. -/
def bagFn (ls : List (List ℕ)) (t : ℕ) : List ℕ := ls.getD t []

/-- Build the adjacency arrays of the `K` bags at `dd`, with offsets at `bo` and the words at
`bb`. -/
wram_def tdBagArr (cp : ℕ) (dd, K, bo, bb) {
  p := 1
  q := 0
  for t in 0 .. K {
    l := mem[dd + p]
    mem[bo + t] := q
    z := cp(dd + p + 1, bb + q, l)
    p := p + l + 1
    q := q + l
    l := 0
  }
  mem[bo + K] := q
  return p
}

/-- The spec of `tdBagArr`: the bags `ls` with the words `E` after them. -/
def tdBagArrSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ) where
  pre := fun (ls, E) args => ⨆ (dd : ℕ) (bo : ℕ) (bb : ℕ),
    ⌜args = [dd, ls.length, bo, bb] ∧ dd + (encLists ls ++ E).length < 2 ^ w ∧
      bo + ls.length + 1 < 2 ^ w ∧ bb + start (bagFn ls) ls.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list dd (encLists ls ++ E) * Assn.list bo (List.replicate (ls.length + 1) 0) *
      Assn.list bb (List.replicate (start (bagFn ls) ls.length) 0)
  post := fun (ls, E) args r => ⨆ (dd : ℕ) (bo : ℕ) (bb : ℕ),
    ⌜args = [dd, ls.length, bo, bb] ∧ r = (encLists ls).length⌝ *
    Assn.list dd (encLists ls ++ E) * Assn.adj bo bb ls.length (bagFn ls)

lemma bagFn_eq {ls : List (List ℕ)} {t : ℕ} (ht : t < ls.length) : bagFn ls t = ls[t] :=
  List.getD_eq_getElem _ _ ht

lemma start_bagFn_take (ls : List (List ℕ)) {t : ℕ} (ht : t ≤ ls.length) :
    start (bagFn ls) t + t = ((ls.take t).flatMap encList).length := by
  induction t with
  | zero => simp [start_zero]
  | succ t ih =>
    rw [start_succ, length_flatMap_encList_take_succ ls (by wr_omega), bagFn_eq (by wr_omega),
      ← ih (by wr_omega)]
    wr_omega

private lemma tb_getElem_last (a : ℕ) (P : List ℕ) (l : ℕ)
    (h : 1 + P.length < (a :: (P ++ [l])).length) : (a :: (P ++ [l]))[1 + P.length] = l := by
  simp [show 1 + P.length = P.length + 1 by wr_omega]

/-- The store of the bags, cut around bag `t`, as three atoms. -/
lemma tb_split3 (dd : ℕ) (P b R : List ℕ) (c : ℕ) (hc : P.length = c + 1) :
    Assn.list dd (P ++ b ++ R) =
      Assn.list dd P * Assn.list (dd + c + 1) b * Assn.list (dd + c + 1 + b.length) R := by
  rw [Assn.list_append, Assn.list_append, hc, List.length_append, hc, Nat.add_assoc dd c 1,
    Nat.add_assoc dd (c + 1)]

private lemma tb_offsets_succ (F : ℕ → List ℕ) (t r : ℕ) (hr : 0 < r) :
    ((List.range t).map (start F) ++ List.replicate r 0).set t (start F t) =
      (List.range (t + 1)).map (start F) ++ List.replicate (r - 1) 0 := by
  rw [lf_set_append_zeros' _ _ _ _ (by simp) hr, List.range_succ, List.map_append]
  simp

set_option maxHeartbeats 2000000 in
theorem tdBagArr_meets {w : ℕ} {p : Program} {f cp : ℕ} (hp : p.procs[f]? = some (tdBagArr cp))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((tdBagArrSpec w).withCost fun x _ => 60 * (encLists x.1).length + 30) := by
  sep_enter ⟨ls, E⟩ with hdd hbo hbb hw1
  have hEl : (encLists ls).length = 1 + (ls.flatMap encList).length := by
    simp [encLists]; wr_omega
  have hSK := start_bagFn_take ls (le_refl ls.length)
  rw [List.take_length] at hSK
  sep_apply (show Assn.list bo (List.replicate (ls.length + 1) 0) =
    Assn.list bo ((List.range 0).map (start (bagFn ls)) ++ List.replicate (ls.length + 1 - 0) 0)
    by simp)
  sep_apply (show Assn.list bb (List.replicate (start (bagFn ls) ls.length) 0) =
    Assn.list bb (targets 0 (bagFn ls) ++
      List.replicate (start (bagFn ls) ls.length - start (bagFn ls) 0) 0) by
    simp [targets, start_zero])
  sep_step
  sep_step
  sep_for fun t => ⟨[dd, ls.length, bo, bb, 1 + ((ls.take t).flatMap encList).length,
      start (bagFn ls) t, t, 0, 0],
    t ≤ ls.length,
    50 * ((ls.flatMap encList).length - ((ls.take t).flatMap encList).length) + 20,
    [Assn.list dd (encLists ls ++ E),
      Assn.list bo ((List.range t).map (start (bagFn ls)) ++
        List.replicate (ls.length + 1 - t) 0),
      Assn.list bb (targets t (bagFn ls) ++
        List.replicate (start (bagFn ls) ls.length - start (bagFn ls) t) 0)]⟩
  · have ht : t < ls.length := by wr_omega
    have hsplit := encLists_split ls ht E
    have hPs := length_flatMap_encList_take_succ ls ht
    have hPle := length_flatMap_encList_take_le ls (t + 1)
    have hst := start_bagFn_take ls (le_of_lt ht)
    have hst1 := start_bagFn_take ls (Nat.succ_le_of_lt ht)
    have hsu := start_succ (bagFn ls) t
    have hbf := bagFn_eq ht
    have hsm := start_mono (bagFn ls) (show t + 1 ≤ ls.length by wr_omega)
    have hread : ((ls.length :: ((ls.take t).flatMap encList ++ [ls[t].length])) ++ ls[t] ++
          ((ls.drop (t + 1)).flatMap encList ++ E))[1 +
            ((ls.take t).flatMap encList).length]'(by simp; wr_omega) = ls[t].length := by
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      exact tb_getElem_last _ _ _ _
    rw [hsplit]
    sep_step
    rw [hread] at hl
    subst hl
    sep_step
    rw [tb_offsets_succ _ _ _ (by wr_omega), show ls.length + 1 - t - 1 = ls.length + 1 - (t + 1) by
      wr_omega]
    rw [hbf] at hsu
    sep_apply (show Assn.list bb (targets t (bagFn ls) ++
        List.replicate (start (bagFn ls) ls.length - start (bagFn ls) t) 0) =
      Assn.list bb (targets t (bagFn ls)) *
        Assn.list (bb + start (bagFn ls) t) (List.replicate ls[t].length 0) *
        Assn.list (bb + start (bagFn ls) t + ls[t].length)
          (List.replicate (start (bagFn ls) ls.length - start (bagFn ls) (t + 1)) 0) by
      rw [show start (bagFn ls) ls.length - start (bagFn ls) t =
          ls[t].length + (start (bagFn ls) ls.length - start (bagFn ls) (t + 1)) by wr_omega,
        List.replicate_add, Assn.list_append, Assn.list_append, length_targets,
        List.length_replicate, mul_assoc])
    have hP : (ls.length :: ((ls.take t).flatMap encList ++ [ls[t].length])).length =
        (1 + ((ls.take t).flatMap encList).length) + 1 := by simp; wr_omega
    sep_apply tb_split3 dd (ls.length :: ((ls.take t).flatMap encList ++ [ls[t].length])) ls[t]
      ((ls.drop (t + 1)).flatMap encList ++ E) _ hP
    sep_step from ((ls[t], List.replicate ls[t].length 0) : List ℕ × List ℕ)
    sep_apply (tb_split3 dd (ls.length :: ((ls.take t).flatMap encList ++ [ls[t].length])) ls[t]
      ((ls.drop (t + 1)).flatMap encList ++ E) _ hP).symm
    rw [← hsplit]
    have jb : Assn.list bb (targets t (bagFn ls)) * Assn.list (bb + start (bagFn ls) t) ls[t] *
        Assn.list (bb + start (bagFn ls) t + ls[t].length)
          (List.replicate (start (bagFn ls) ls.length - start (bagFn ls) (t + 1)) 0) =
        Assn.list bb (targets (t + 1) (bagFn ls) ++
          List.replicate (start (bagFn ls) ls.length - start (bagFn ls) (t + 1)) 0) := by
      rw [targets_succ, hbf, List.append_assoc, Assn.list_append, Assn.list_append,
        length_targets, mul_assoc]
    sep_apply jb
    sep_step
    sep_step
    sep_step
  · rw [List.take_length]
    sep_step
    rw [show ls.length + 1 - ls.length = 1 by wr_omega,
      lf_set_append_zeros' _ _ _ _ (by simp) (by wr_omega), Nat.sub_self, List.replicate_zero,
      List.append_nil, Nat.sub_self, List.replicate_zero, List.append_nil]
    have e : (List.range ls.length).map (start (bagFn ls)) ++ [start (bagFn ls) ls.length] =
        offsets ls.length (bagFn ls) := by
      rw [offsets, List.range_succ, List.map_append]; simp
    rw [e]
    sep_apply adj_eq bo bb ls.length (bagFn ls)
    sep_step

end MinorDecomp

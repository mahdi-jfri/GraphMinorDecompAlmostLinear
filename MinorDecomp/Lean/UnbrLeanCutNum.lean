module

public import MinorDecomp.Lean.UnbrLeanCutMath
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Std.Adjacency
import MinorDecomp.Wram.FastArithHook

/-!
# Numbering the vertices of `N[C]` (for Korhonen, Lemma 15.18)

The proof of Lemma 15.18 (`lem:alinkedwitness`) builds the graph `G[N[C]]`
in time `(|C| + k)^{O(1)}`. Its first step gives the vertices of `N[C]` the numbers
`0, …, |N[C]| - 1`: the vertices of `C` get `0, …, |C| - 1` in the order of the list `Cl`, and the
vertices of `N(C)` get the next numbers in the order in which the neighbour lists of `C` meet them.

* `alNumNbr` scans the neighbour list of one vertex `c` and gives each new neighbour the next
  number.
* `alNum` copies `Cl` into the list of numbered vertices, gives the vertices of `C` their numbers,
  and then calls `alNumNbr` for each vertex of `C`.

The number of `v` sits at `nm[v]` as `idx(v) + 1` (`alIdx`), and the numbered vertices are listed
at `vl`. Both procedures work in `O(|C| + ∑_{c ∈ C} deg(c))` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The degree sum `∑_{c ∈ Cl} deg(c)`. -/
def alDeg (N : ℕ → List ℕ) (Cl : List ℕ) : ℕ :=
  (Cl.map fun c => (N c).length).sum

lemma alDeg_drop {N : ℕ → List ℕ} {Cl : List ℕ} {j : ℕ} (hj : j < Cl.length) :
    alDeg N (Cl.drop j) = (N Cl[j]).length + alDeg N (Cl.drop (j + 1)) := by
  rw [alDeg, List.drop_eq_getElem_cons hj, List.map_cons, List.sum_cons]; rfl

/-! ## The neighbours of one vertex -/

/-- Give each neighbour of `c` without a number the next number `cnt`, and list it at `vl`. -/
wram_def alNumNbr (o, nb, nm, vl, c, cnt) {
  lo := mem[o + c]
  hi := mem[o + c + 1]
  for j in lo .. hi {
    if mem[nm + mem[nb + j]] == 0 {
      mem[vl + cnt] := mem[nb + j]
      cnt := cnt + 1
      mem[nm + mem[nb + j]] := cnt
    }
  }
  return cnt
}

/-- `alNumNbr` on the numbering list `L`: it extends `L` by the new neighbours of `c`
(`alExt L (N c)`). The scratch array `vb` must have room for the result. -/
def alNumNbrSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ) where
  pre := fun (n, N, L, vb, c) args => ⨆ (o : ℕ) (nb : ℕ) (nm : ℕ) (vl : ℕ),
    ⌜args = [o, nb, nm, vl, c, L.length] ∧ c < n ∧ (∀ x < n, ∀ y ∈ N x, y < n) ∧
      (alExt L (N c)).length ≤ vb.length ∧ vb.length < 2 ^ w⌝ *
    Assn.adj o nb n N * Assn.list nm (alIdx n L 0) * Assn.list vl (L ++ vb.drop L.length)
  post := fun (n, N, L, vb, c) args r => ⨆ (o : ℕ) (nb : ℕ) (nm : ℕ) (vl : ℕ),
    ⌜args = [o, nb, nm, vl, c, L.length] ∧ r = (alExt L (N c)).length⌝ *
    Assn.adj o nb n N * Assn.list nm (alIdx n (alExt L (N c)) 0) *
      Assn.list vl (alExt L (N c) ++ vb.drop (alExt L (N c)).length)

theorem alNumNbr_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some alNumNbr) :
    Meets w p f ((alNumNbrSpec w).withCost fun x _ => 50 * (x.2.1 x.2.2.2.2).length + 30) := by
  sep_enter ⟨n, N, L, vb, c⟩ with hc hNn hfit hw
  sep_apply (adj_eq o nb n N).symm
  have hlo := length_offsets n N
  have hO0 : (offsets n N)[c]'(by wr_omega) = start N c := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega)]
  have hO1 : (offsets n N)[c + 1]'(by wr_omega) = start N c + (N c).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD N (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have e0 : alExt L ((N c).take (start N c - start N c)) = L := by simp [alExt_nil]
  sep_apply (show Assn.list nm (alIdx n L 0) =
    Assn.list nm (alIdx n (alExt L ((N c).take (start N c - start N c))) 0) by rw [e0])
  sep_apply (show Assn.list vl (L ++ vb.drop L.length) =
    Assn.list vl (alExt L ((N c).take (start N c - start N c)) ++
      vb.drop (alExt L ((N c).take (start N c - start N c))).length) by rw [e0])
  sep_for fun j => ⟨[o, nb, nm, vl, c, (alExt L ((N c).take (j - start N c))).length,
      start N c, start N c + (N c).length, j], start N c ≤ j,
    35 * (start N c + (N c).length - j) + 5,
    [Assn.list o (offsets n N), Assn.list nb (targets n N),
      Assn.list nm (alIdx n (alExt L ((N c).take (j - start N c))) 0),
      Assn.list vl (alExt L ((N c).take (j - start N c)) ++
        vb.drop (alExt L ((N c).take (j - start N c))).length)]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start N c + r := ⟨j - start N c, by wr_omega⟩
    have hr : r < (N c).length := by wr_omega
    rw [Nat.add_sub_cancel_left, show start N c + r + 1 - start N c = r + 1 by wr_omega]
    have hlt := length_targets n N
    have hsu := start_succ N c
    have hsn := start_mono N (show c + 1 ≤ n by wr_omega)
    have hT : (targets n N)[start N c + r]'(by wr_omega) = (N c)[r] := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hc hr, List.getD_eq_getElem _ _ hr]
    have hx : (N c)[r] < n := hNn c hc _ (List.getElem_mem hr)
    have htk : (N c).take (r + 1) = (N c).take r ++ [(N c)[r]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some]
    rw [htk, alExt_concat]
    generalize hM : alExt L ((N c).take r) = M
    -- the current list is a prefix of the final one
    have hpre : alExt M [(N c)[r]] <+: alExt L (N c) := by
      rw [← hM, ← alExt_append, ← htk]
      conv_rhs => rw [← List.take_append_drop (r + 1) (N c)]
      rw [alExt_append]
      exact prefix_alExt _ _
    have hx' : (targets n N)[start N c + r] < (alIdx n M 0).length := by
      rw [hT, length_alIdx]; exact hx
    sep_step
    · rw [getElem_alIdx, hT] at hcond
      have hyM : (N c)[r] ∉ M := by
        intro h; simp only [List.drop_zero, h, ↓reduceIte] at hcond; exact absurd hcond (by wr_omega)
      simp only [hyM, ↓reduceIte]
      have hlen : M.length + 1 ≤ vb.length := by
        have h1 := hpre.length_le
        have h2 : alExt M [(N c)[r]] = M ++ [(N c)[r]] := by simp [alExt, hyM]
        rw [h2, List.length_append, List.length_singleton] at h1
        wr_omega
      sep_step
      rw [alPad_set (by wr_omega)]
      sep_step
      sep_step
      rw [hT, hcnt, alIdx_set_new hyM]
    · rw [getElem_alIdx, hT] at hcond
      have hyM : (N c)[r] ∈ M := by
        by_contra h; simp only [List.drop_zero, h, ↓reduceIte] at hcond; exact hcond rfl
      simp only [hyM, ↓reduceIte]
      sep_run
  · rw [show start N c + (N c).length - start N c = (N c).length by wr_omega, List.take_length]
    sep_apply (adj_eq o nb n N)
    sep_run
  all_goals rw [e0]

/-! ## All vertices of `C` -/

/-- Number the vertices of `N[C]`: copy the list `Cl` of `C` (at `cP`) to `vl`, give `Cl[i]` the
number `i`, and then number the new neighbours of each vertex of `C`. Returns `|N[C]|`. -/
wram_def alNum (nbr : ℕ) (o, nb, nm, cP, r, vl) {
  for i in 0 .. r {
    mem[vl + i] := mem[cP + i]
    mem[nm + mem[cP + i]] := i + 1
  }
  cnt := r
  for j in 0 .. r {
    cnt := nbr(o, nb, nm, vl, mem[vl + j], cnt)
  }
  return cnt
}

/-- `alNum` on the list `Cl` of `C` (followed by `cb` in its array) and the scratch array `vb`: it
returns `|N[C]|`, leaves the numbers of the final list `alNumList N Cl |Cl|` at `nm`, and lists
that list at `vl`. -/
def alNumSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, N, Cl, cb, vb) args => ⨆ (o : ℕ) (nb : ℕ) (nm : ℕ) (cP : ℕ) (vl : ℕ),
    ⌜args = [o, nb, nm, cP, Cl.length, vl] ∧ Cl.Nodup ∧ (∀ c ∈ Cl, c < n) ∧
      (∀ x < n, ∀ y ∈ N x, y < n) ∧ (alNumList N Cl Cl.length).length ≤ vb.length ∧
      vb.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj o nb n N * Assn.list nm (wsMarks n ∅) * Assn.list cP (Cl ++ cb) * Assn.list vl vb
  post := fun (n, N, Cl, cb, vb) args r => ⨆ (o : ℕ) (nb : ℕ) (nm : ℕ) (cP : ℕ) (vl : ℕ),
    ⌜args = [o, nb, nm, cP, Cl.length, vl] ∧ r = (alNumList N Cl Cl.length).length⌝ *
    Assn.adj o nb n N * Assn.list nm (alIdx n (alNumList N Cl Cl.length) 0) *
      Assn.list cP (Cl ++ cb) *
      Assn.list vl (alNumList N Cl Cl.length ++ vb.drop (alNumList N Cl Cl.length).length)

/-- The cost of `alNum`. -/
def alNumCost (N : ℕ → List ℕ) (Cl : List ℕ) : ℕ := 50 * alDeg N Cl + 100 * Cl.length + 40

theorem alNum_meets {w : ℕ} {p : Program} {f nbr : ℕ} (hp : p.procs[f]? = some (alNum nbr))
    (hnbr : Meets w p nbr ((alNumNbrSpec w).withCost fun x _ => 50 * (x.2.1 x.2.2.2.2).length + 30)) :
    Meets w p f ((alNumSpec w).withCost fun x _ => alNumCost x.2.1 x.2.2.1) := by
  sep_enter ⟨n, N, Cl, cb, vb⟩ with hCl hCn hNn hfit hw hw1
  have hrv : Cl.length ≤ vb.length := le_trans (prefix_alNumList N Cl _).length_le hfit
  rw [← alIdx_nil]
  have e0 : vb = List.take 0 Cl ++ vb.drop 0 := by simp
  rw [e0]
  sep_for fun i => ⟨[o, nb, nm, cP, Cl.length, vl, i, 0, 0], i ≤ Cl.length,
    20 * (Cl.length - i) + (50 * alDeg N Cl + 70 * Cl.length + 20),
    [Assn.adj o nb n N, Assn.list nm (alIdx n (Cl.take i) 0), Assn.list cP (Cl ++ cb),
      Assn.list vl (Cl.take i ++ vb.drop i)]⟩
  · have hi : i < Cl.length := hhi
    have hget : (Cl ++ cb)[i]'(by simp; wr_omega) = Cl[i] := List.getElem_append_left hi
    have htk : Cl.take (i + 1) = Cl.take i ++ [Cl[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    have hnot : Cl[i] ∉ Cl.take i := by
      intro h
      obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp h
      rw [List.getElem_take] at hji
      have := (hCl.getElem_inj_iff).mp hji
      simp at hj; wr_omega
    have hlen : (Cl.take i).length = i := by simp; wr_omega
    sep_step
    rw [hget]
    have := alPad_set (L := Cl.take i) (vb := vb) (by wr_omega) Cl[i]
    rw [hlen] at this
    rw [this, ← htk]
    have hcn : (Cl ++ cb)[i]'(by simp; wr_omega) < (alIdx n (Cl.take i) 0).length := by
      rw [hget, length_alIdx]; exact hCn _ (List.getElem_mem hi)
    sep_step
    rw [hget]
    have h2 := alIdx_set_new (n := n) hnot
    rw [hlen] at h2
    rw [h2, ← htk]
  · rw [List.take_length]
    sep_step
    sep_apply (show Assn.list nm (alIdx n Cl 0) = Assn.list nm (alIdx n (alNumList N Cl 0) 0) by
      rw [alNumList_zero])
    sep_apply (show Assn.list vl (Cl ++ vb.drop Cl.length) =
      Assn.list vl (alNumList N Cl 0 ++ vb.drop (alNumList N Cl 0).length) by rw [alNumList_zero])
    sep_for fun j => ⟨[o, nb, nm, cP, Cl.length, vl, Cl.length, (alNumList N Cl j).length, j],
      j ≤ Cl.length, 50 * alDeg N (Cl.drop j) + 55 * (Cl.length - j) + 3,
      [Assn.adj o nb n N, Assn.list nm (alIdx n (alNumList N Cl j) 0), Assn.list cP (Cl ++ cb),
        Assn.list vl (alNumList N Cl j ++ vb.drop (alNumList N Cl j).length)]⟩
    · have hj : j < Cl.length := hhi
      have hpj := prefix_alNumList N Cl j
      have hget : (alNumList N Cl j ++ vb.drop (alNumList N Cl j).length)[j]'(by
          simp; have := hpj.length_le; wr_omega) = Cl[j] := by
        rw [List.getElem_append_left (by have := hpj.length_le; wr_omega), ← hpj.getElem hj]
      have hfit' : (alExt (alNumList N Cl j) (N Cl[j])).length ≤ vb.length := by
        rw [← alNumList_succ N hj]
        exact le_trans (alNumList_prefix_final N (by wr_omega)).length_le hfit
      have hdeg := alDeg_drop (N := N) hj
      rw [alNumList_succ N hj]
      sep_step from (n, N, alNumList N Cl j, vb, Cl[j])
      exact hCn _ (List.getElem_mem hj)
    · rw [List.drop_length]
      sep_run
    all_goals (simp only [List.drop_zero]; wr_omega)
  all_goals (simp only [alNumCost]; wr_omega)

end MinorDecomp

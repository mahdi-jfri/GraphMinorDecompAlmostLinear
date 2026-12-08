module

public import MinorDecomp.Lean.BodlUncBags
public import WordRAM.Std.Adjacency
import MinorDecomp.Wram.FastArithHook

/-!
# One bag of Lemmas 5.4 and 5.5

The programs of Lemmas 5.4 and 5.5 write the bags of `G` from the bags of a decomposition of
`G * I`. For node `t` with bag `b`, they write `lfOut phl Il ex b t`: each vertex `y` of `b` is
mapped to `phl[y]`, its name in `G`, and then the vertices `Il[j]` for `j ∈ ex t` are added. In
Lemma 5.5 the list `ex t` holds the places in `I` of the vertices that go into bag `t`. In
Lemma 5.4 it is empty.

`lfBag` writes one such bag in `O(|b| + |ex t|)` time. The lists `ex` are read from adjacency
arrays.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The bag that the programs of Lemmas 5.4 and 5.5 write for node `t` with old bag `b`. -/
def lfOut (phl Il : List ℕ) (ex : ℕ → List ℕ) (b : List ℕ) (t : ℕ) : List ℕ :=
  b.map (fun y => phl.getD y 0) ++ (ex t).map (fun j => Il.getD j 0)

lemma length_lfOut (phl Il : List ℕ) (ex : ℕ → List ℕ) (b : List ℕ) (t : ℕ) :
    (lfOut phl Il ex b t).length = b.length + (ex t).length := by
  simp [lfOut]

/-- Writing the next word into a zero area. -/
lemma lf_set_append_zeros (P : List ℕ) (x r : ℕ) (hr : 0 < r) :
    (P ++ List.replicate r 0).set P.length x = (P ++ [x]) ++ List.replicate (r - 1) 0 := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by wr_omega⟩
  rw [List.set_append_right _ _ (by simp), Nat.sub_self, List.replicate_succ, List.set_cons_zero]
  simp

lemma lf_set_append_zeros' (P : List ℕ) (x r j : ℕ) (hj : P.length = j) (hr : 0 < r) :
    (P ++ List.replicate r 0).set j x = (P ++ [x]) ++ List.replicate (r - 1) 0 := by
  subst hj; exact lf_set_append_zeros P x r hr

/-- Write the bag for node `t`: the bag of length `l` at `a` mapped by `phl`, then `Il[j]` for
the `j` of `ex t`. -/
wram_def lfBag (ph, a, l, eo, eb, pI, t, ob) {
  for j in 0 .. l {
    y := mem[a + j]
    mem[ob + j] := mem[ph + y]
    y := 0
  }
  lo := mem[eo + t]
  hi := mem[eo + t + 1]
  r := l
  for i in lo .. hi {
    y := mem[eb + i]
    mem[ob + r] := mem[pI + y]
    r := r + 1
    y := 0
  }
  return r
}

/-- The argument of `lfBag`: the map `phl`, the list `Il`, the lists `ex` on `K2` nodes, the
node `t`, the words `A ++ b ++ C` of the store with the bag `b` in the middle, and the size `L`
of the output area. -/
structure LfBagArg where
  phl : List ℕ
  Il : List ℕ
  ex : ℕ → List ℕ
  K2 : ℕ
  t : ℕ
  A : List ℕ
  b : List ℕ
  C : List ℕ
  L : ℕ

/-- The spec of `lfBag`. -/
def lfBagSpec (w : ℕ) : Spec LfBagArg where
  pre := fun x args => ⨆ (ph : ℕ) (dd : ℕ) (eo : ℕ) (eb : ℕ) (pI : ℕ) (ob : ℕ),
    ⌜args = [ph, dd + x.A.length, x.b.length, eo, eb, pI, x.t, ob] ∧
      (∀ y ∈ x.b, y < x.phl.length) ∧ x.t < x.K2 ∧ (∀ j ∈ x.ex x.t, j < x.Il.length) ∧
      x.b.length + (x.ex x.t).length ≤ x.L ∧ ob + x.L < 2 ^ w ∧
      dd + (x.A ++ x.b ++ x.C).length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ph x.phl * Assn.list dd (x.A ++ x.b ++ x.C) * Assn.adj eo eb x.K2 x.ex *
      Assn.list pI x.Il * Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ph : ℕ) (dd : ℕ) (eo : ℕ) (eb : ℕ) (pI : ℕ) (ob : ℕ),
    ⌜args = [ph, dd + x.A.length, x.b.length, eo, eb, pI, x.t, ob] ∧
      r = (lfOut x.phl x.Il x.ex x.b x.t).length⌝ *
    Assn.list ph x.phl * Assn.list dd (x.A ++ x.b ++ x.C) * Assn.adj eo eb x.K2 x.ex *
      Assn.list pI x.Il * Assn.list ob (lfOut x.phl x.Il x.ex x.b x.t ++
        List.replicate (x.L - (lfOut x.phl x.Il x.ex x.b x.t).length) 0)

set_option maxHeartbeats 1000000 in
theorem lfBag_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lfBag) :
    Meets w p f ((lfBagSpec w).withCost fun x _ =>
      50 * (x.b.length + (x.ex x.t).length) + 60) := by
  sep_enter x with hb ht hex hL hob hdd hw1
  sep_apply (show Assn.list ob (List.replicate x.L 0) =
    Assn.list ob ((x.b.take 0).map (fun y => x.phl.getD y 0) ++ List.replicate (x.L - 0) 0) by
      simp)
  sep_for fun j => ⟨[ph, dd + x.A.length, x.b.length, eo, eb, pI, x.t, ob, j, 0, 0, 0, 0, 0],
    j ≤ x.b.length,
    20 * (x.b.length - j) + 40 * (x.ex x.t).length + 40,
    [Assn.list ph x.phl, Assn.list dd (x.A ++ x.b ++ x.C), Assn.adj eo eb x.K2 x.ex,
      Assn.list pI x.Il,
      Assn.list ob ((x.b.take j).map (fun y => x.phl.getD y 0) ++ List.replicate (x.L - j) 0)]⟩
  · have hj : j < x.b.length := by wr_omega
    have hX : (x.A ++ x.b ++ x.C)[x.A.length + j]'(by simp; wr_omega) = x.b[j] := by
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp)]
      simp
    have hyn : x.b[j] < x.phl.length := hb _ (List.getElem_mem hj)
    have hph : x.phl[x.b[j]] = x.phl.getD x.b[j] 0 := (List.getD_eq_getElem _ _ hyn).symm
    have htk : ((x.b.take j).map (fun y => x.phl.getD y 0)).length = j := by simp; wr_omega
    have hnext : (x.b.take (j + 1)).map (fun y => x.phl.getD y 0) =
        (x.b.take j).map (fun y => x.phl.getD y 0) ++ [x.phl.getD x.b[j] 0] := by
      rw [List.take_succ_eq_append_getElem hj, List.map_append]; simp
    sep_step
    rw [hX] at hy
    subst hy
    have hU : j < ((x.b.take j).map (fun y => x.phl.getD y 0) ++
        List.replicate (x.L - j) 0).length := by simp; wr_omega
    sep_step
    sep_step
    rw [hph, lf_set_append_zeros' _ _ _ _ htk (by wr_omega), ← hnext,
      show x.L - j - 1 = x.L - (j + 1) by wr_omega]
  · rw [List.take_length]
    sep_apply (adj_eq eo eb x.K2 x.ex).symm
    have hlo := length_offsets x.K2 x.ex
    have hO0 : (offsets x.K2 x.ex)[x.t]'(by wr_omega) = start x.ex x.t := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD x.ex (by wr_omega)]
    have hO1 : (offsets x.K2 x.ex)[x.t + 1]'(by wr_omega) = start x.ex x.t + (x.ex x.t).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD x.ex (by wr_omega), start_succ]
    sep_step
    sep_step
    rw [hO0] at hlo_1; rw [hO1] at hhi
    subst hlo_1 hhi
    sep_step
    subst hr
    sep_apply (show Assn.list ob (x.b.map (fun y => x.phl.getD y 0) ++
        List.replicate (x.L - x.b.length) 0) =
      Assn.list ob (x.b.map (fun y => x.phl.getD y 0) ++
        ((x.ex x.t).take (start x.ex x.t - start x.ex x.t)).map (fun j => x.Il.getD j 0) ++
        List.replicate (x.L - x.b.length - (start x.ex x.t - start x.ex x.t)) 0) by simp)
    sep_for fun i => ⟨[ph, dd + x.A.length, x.b.length, eo, eb, pI, x.t, ob, x.b.length, 0,
        start x.ex x.t, start x.ex x.t + (x.ex x.t).length,
        x.b.length + (i - start x.ex x.t), i], start x.ex x.t ≤ i,
      30 * (start x.ex x.t + (x.ex x.t).length - i) + 5,
      [Assn.list ph x.phl, Assn.list dd (x.A ++ x.b ++ x.C), Assn.list eo (offsets x.K2 x.ex),
        Assn.list eb (targets x.K2 x.ex), Assn.list pI x.Il,
        Assn.list ob (x.b.map (fun y => x.phl.getD y 0) ++
          ((x.ex x.t).take (i - start x.ex x.t)).map (fun j => x.Il.getD j 0) ++
          List.replicate (x.L - x.b.length - (i - start x.ex x.t)) 0)]⟩
    · obtain ⟨r, rfl⟩ : ∃ r, i = start x.ex x.t + r := ⟨i - start x.ex x.t, by wr_omega⟩
      have hr : r < (x.ex x.t).length := by wr_omega
      rw [Nat.add_sub_cancel_left, show start x.ex x.t + r + 1 - start x.ex x.t = r + 1 by wr_omega]
      have hlt := length_targets x.K2 x.ex
      have hsu := start_succ x.ex x.t
      have hsn := start_mono x.ex (show x.t + 1 ≤ x.K2 by wr_omega)
      have hT : (targets x.K2 x.ex)[start x.ex x.t + r]'(by wr_omega) = (x.ex x.t)[r] := by
        rw [← List.getD_eq_getElem _ 0, targets_getD ht hr, List.getD_eq_getElem _ _ hr]
      have hel : (x.ex x.t)[r] < x.Il.length := hex _ (List.getElem_mem hr)
      have hIl : x.Il[(x.ex x.t)[r]] = x.Il.getD (x.ex x.t)[r] 0 :=
        (List.getD_eq_getElem _ _ hel).symm
      have hlen : (x.b.map (fun y => x.phl.getD y 0) ++
          ((x.ex x.t).take r).map (fun j => x.Il.getD j 0)).length = x.b.length + r := by
        simp; wr_omega
      have hnext : ((x.ex x.t).take (r + 1)).map (fun j => x.Il.getD j 0) =
          ((x.ex x.t).take r).map (fun j => x.Il.getD j 0) ++ [x.Il.getD (x.ex x.t)[r] 0] := by
        rw [List.take_succ_eq_append_getElem hr, List.map_append]; simp
      sep_step
      rw [hT] at hy
      subst hy
      have hU : x.b.length + r < (x.b.map (fun y => x.phl.getD y 0) ++
          ((x.ex x.t).take r).map (fun j => x.Il.getD j 0) ++
          List.replicate (x.L - x.b.length - r) 0).length := by simp; wr_omega
      sep_step
      sep_step
      have hnext2 : x.b.map (fun y => x.phl.getD y 0) ++
          ((x.ex x.t).take r).map (fun j => x.Il.getD j 0) ++ [x.Il.getD (x.ex x.t)[r] 0] =
          x.b.map (fun y => x.phl.getD y 0) ++
            ((x.ex x.t).take (r + 1)).map (fun j => x.Il.getD j 0) := by
        rw [hnext, List.append_assoc]
      rw [hIl, lf_set_append_zeros' _ _ _ _ hlen (by wr_omega), hnext2,
        show x.L - x.b.length - r - 1 = x.L - x.b.length - (r + 1) by wr_omega]
      sep_run
    · rw [Nat.add_sub_cancel_left, List.take_length]
      sep_apply adj_eq eo eb x.K2 x.ex
      have e : x.b.map (fun y => x.phl.getD y 0) ++
          (x.ex x.t).map (fun j => x.Il.getD j 0) ++
          List.replicate (x.L - x.b.length - (x.ex x.t).length) 0 =
          lfOut x.phl x.Il x.ex x.b x.t ++
            List.replicate (x.L - (lfOut x.phl x.Il x.ex x.b x.t).length) 0 := by
        rw [length_lfOut, Nat.sub_sub]; rfl
      rw [e]
      sep_run
      · rw [length_lfOut]

end MinorDecomp

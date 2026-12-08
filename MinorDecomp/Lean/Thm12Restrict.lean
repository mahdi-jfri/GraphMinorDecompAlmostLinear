module

public import MinorDecomp.Lean.BodlLiftArr
public import MinorDecomp.Lean.BodlMatchRow
public import MinorDecomp.Lean.Thm12StripMath
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: the decomposition without the vertices without edges, as a program

Before Main Lemma 4.2, the proof of Theorem 1.2 removes the vertices without edges
(`Thm12StripMath.lean`). The graph `stripG G k` is written by `elBuild`. This file writes the
bags of `stripT G T` in the form that Lemma 3.16 reads (`cliqInit`, through `thTdsBuild`): the
offsets and the words of the bags as adjacency arrays.

`thFilterBag` keeps the vertices of one bag that have edges, renamed by `ψ`. A vertex `v` has
edges when its neighbour list is not empty, that is, when the offsets of the incidence lists of
`G` grow at `v`. `thRestrict` runs it on every bag of `T`, read from `T.encode`, as `tdBagArr` does
with a copy.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The vertices `v` of `b` with `F v ≠ []`, renamed by `psl`. -/
def fbList (F : ℕ → List ℕ) (psl b : List ℕ) : List ℕ :=
  (b.filter fun v => decide (F v ≠ [])).map fun v => psl.getD v 0

lemma fbList_take_succ (F : ℕ → List ℕ) (psl b : List ℕ) {i : ℕ} (hi : i < b.length) :
    fbList F psl (b.take (i + 1)) = fbList F psl (b.take i) ++
      (if F b[i] ≠ [] then [psl.getD b[i] 0] else []) := by
  rw [List.take_succ_eq_append_getElem hi]
  unfold fbList
  rw [List.filter_append, List.map_append]
  congr 1
  by_cases h : F b[i] ≠ []
  · simp [h]
  · simp only [ne_eq, Decidable.not_not] at h
    simp [h]

lemma length_fbList_le (F : ℕ → List ℕ) (psl b : List ℕ) : (fbList F psl b).length ≤ b.length := by
  unfold fbList; rw [List.length_map]; exact List.length_filter_le _ _

/-- The bags of `stripT G T` are the bags of `T` through `fbList`. -/
lemma stripT_bags (G : Graph) (T : TreeDecomp) :
    (stripT G T).bags = T.bags.map (fbList (incNbrList G) (elPsiL G.n (isoList G))) := rfl

/-! ## One bag -/

/-- Keep the `l` vertices at `src` that have edges (`off[v] < off[v + 1]`), renamed by `ps`, and
write them at `dst`. Returns the number of words written. -/
wram_def thFilterBag (src, l, off, ps, dst) {
  q := 0
  for i in 0 .. l {
    v := mem[src + i]
    a := mem[off + v]
    c := mem[off + v + 1]
    if a < c {
      x := mem[ps + v]
      mem[dst + q] := x
      q := q + 1
      x := 0
    } else {
    }
    v := 0
    a := 0
    c := 0
  }
  return q
}

/-- The argument of `thFilterBag`: the bag `b`, the neighbour lists `F` on `n` vertices, the
names `psl`, and the size `R` of the output area. -/
structure FbIn where
  b : List ℕ
  F : ℕ → List ℕ
  n : ℕ
  psl : List ℕ
  R : ℕ

/-- The spec of `thFilterBag`. -/
def thFilterBagSpec (w : ℕ) : Spec FbIn where
  pre := fun x args => ⨆ (src : ℕ) (off : ℕ) (ps : ℕ) (dst : ℕ),
    ⌜args = [src, x.b.length, off, ps, dst] ∧ (∀ v ∈ x.b, v < x.n) ∧ x.n ≤ x.psl.length ∧
      (fbList x.F x.psl x.b).length ≤ x.R ∧ src + x.b.length < 2 ^ w ∧ off + x.n + 1 < 2 ^ w ∧
      ps + x.n < 2 ^ w ∧ dst + x.R < 2 ^ w⌝ *
    Assn.list src x.b * Assn.list off (offsets x.n x.F) * Assn.list ps x.psl *
      Assn.list dst (List.replicate x.R 0)
  post := fun x args r => ⨆ (src : ℕ) (off : ℕ) (ps : ℕ) (dst : ℕ),
    ⌜args = [src, x.b.length, off, ps, dst] ∧ r = (fbList x.F x.psl x.b).length⌝ *
    Assn.list src x.b * Assn.list off (offsets x.n x.F) * Assn.list ps x.psl *
      Assn.list dst (fbList x.F x.psl x.b ++
        List.replicate (x.R - (fbList x.F x.psl x.b).length) 0)

set_option maxHeartbeats 2000000 in
theorem thFilterBag_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some thFilterBag) :
    Meets w p f ((thFilterBagSpec w).withCost fun x _ => 70 * x.b.length + 30) := by
  sep_enter ⟨b, F, n, psl, R⟩ with hbn hpsl hR hsrc hoff hps hdst
  have hol : (offsets n F).length = n + 1 := length_offsets n F
  sep_apply (show Assn.list dst (List.replicate R 0) =
    Assn.list dst (fbList F psl (b.take 0) ++
      List.replicate (R - (fbList F psl (b.take 0)).length) 0) by simp [fbList])
  sep_step
  sep_for fun i => ⟨[src, b.length, off, ps, dst, (fbList F psl (b.take i)).length, i, 0, 0, 0,
      0],
    i ≤ b.length,
    60 * (b.length - i) + 10,
    [Assn.list src b, Assn.list off (offsets n F), Assn.list ps psl,
      Assn.list dst (fbList F psl (b.take i) ++
        List.replicate (R - (fbList F psl (b.take i)).length) 0)]⟩
  · have hi : i < b.length := by wr_omega
    have hv : b[i] < n := hbn _ (List.getElem_mem hi)
    have hsucc := fbList_take_succ F psl b hi
    have hle1 : (fbList F psl (b.take (i + 1))).length ≤ (fbList F psl b).length := by
      have h1 := length_fbList_le F psl (b.drop (i + 1))
      have h2 : fbList F psl b = fbList F psl (b.take (i + 1)) ++
          fbList F psl (b.drop (i + 1)) := by
        conv_lhs => rw [← List.take_append_drop (i + 1) b]
        unfold fbList; rw [List.filter_append, List.map_append]
      rw [h2, List.length_append]; wr_omega
    have ho1 : (offsets n F)[b[i]]'(by wr_omega) = start F b[i] := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD F (by wr_omega)]
    have ho2 : (offsets n F)[b[i] + 1]'(by wr_omega) = start F b[i] + (F b[i]).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD F (by wr_omega), start_succ]
    sep_step
    sep_step
    sep_step
    sep_step
    · rw [ha, hc, ho1, ho2] at hcond
      have hne : F b[i] ≠ [] := by
        intro h; rw [h] at hcond; simp at hcond
      rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at hsucc
      have hlen : (fbList F psl (b.take i)).length < R := by
        rw [hsucc, List.length_append] at hle1; simp at hle1; wr_omega
      have hps' : psl[b[i]]'(by wr_omega) = psl.getD b[i] 0 := (List.getD_eq_getElem _ _ _).symm
      sep_step
      sep_step
      rw [hps'] at hx
      subst hx
      sep_step
      sep_step
      rw [gs_wf_write _ _ rfl (by wr_omega), ← hsucc,
        show R - (fbList F psl (b.take i)).length - 1 =
          R - (fbList F psl (b.take (i + 1))).length by
          rw [hsucc, List.length_append]; simp; wr_omega]
      sep_run
    · rw [ha, hc, ho1, ho2] at hcond
      have he : F b[i] = [] := by
        by_contra h
        have : 0 < (F b[i]).length := List.length_pos_iff.mpr h
        wr_omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using he)), List.append_nil] at hsucc
      rw [← hsucc]
      sep_run
  · rw [List.take_length]
    sep_step

/-! ## All bags -/

/-- Write the bags of `T` (at `dd`, `K` of them) through `thFilterBag` as adjacency arrays: the
offsets at `bo` and the words at `bb`. Returns the length of the bags part of `T.encode`, where
the tree edges start. -/
wram_def thRestrict (fbP : ℕ) (dd, K, off, ps, bo, bb) {
  p := 1
  q := 0
  for t in 0 .. K {
    l := mem[dd + p]
    mem[bo + t] := q
    c := fbP(dd + p + 1, l, off, ps, bb + q)
    q := q + c
    p := p + l + 1
    l := 0
    c := 0
  }
  mem[bo + K] := q
  return p
}

/-- The argument of `thRestrict`: the bags `ls`, the words `E` after them, the neighbour lists `F`
on `n` vertices, and the names `psl`. -/
structure RsIn where
  ls : List (List ℕ)
  E : List ℕ
  F : ℕ → List ℕ
  n : ℕ
  psl : List ℕ

/-- The new bags. -/
abbrev RsIn.out (x : RsIn) : List (List ℕ) := x.ls.map (fbList x.F x.psl)

/-- The spec of `thRestrict`. -/
def thRestrictSpec (w : ℕ) : Spec RsIn where
  pre := fun x args => ⨆ (dd : ℕ) (off : ℕ) (ps : ℕ) (bo : ℕ) (bb : ℕ),
    ⌜args = [dd, x.ls.length, off, ps, bo, bb] ∧ (∀ b ∈ x.ls, ∀ v ∈ b, v < x.n) ∧
      x.n ≤ x.psl.length ∧ dd + (encLists x.ls ++ x.E).length < 2 ^ w ∧
      off + x.n + 1 < 2 ^ w ∧ ps + x.n < 2 ^ w ∧ bo + x.ls.length + 1 < 2 ^ w ∧
      bb + start (bagFn x.out) x.ls.length < 2 ^ w⌝ *
    Assn.list dd (encLists x.ls ++ x.E) * Assn.list off (offsets x.n x.F) *
      Assn.list ps x.psl * Assn.list bo (List.replicate (x.ls.length + 1) 0) *
      Assn.list bb (List.replicate (start (bagFn x.out) x.ls.length) 0)
  post := fun x args r => ⨆ (dd : ℕ) (off : ℕ) (ps : ℕ) (bo : ℕ) (bb : ℕ),
    ⌜args = [dd, x.ls.length, off, ps, bo, bb] ∧ r = (encLists x.ls).length⌝ *
    Assn.list dd (encLists x.ls ++ x.E) * Assn.list off (offsets x.n x.F) *
      Assn.list ps x.psl * Assn.adj bo bb x.ls.length (bagFn x.out)

private lemma rs_getElem_last (a : ℕ) (P : List ℕ) (l : ℕ)
    (h : 1 + P.length < (a :: (P ++ [l])).length) : (a :: (P ++ [l]))[1 + P.length] = l := by
  simp [show 1 + P.length = P.length + 1 by wr_omega]

private lemma rs_offsets_succ (F : ℕ → List ℕ) (t r : ℕ) (hr : 0 < r) :
    ((List.range t).map (start F) ++ List.replicate r 0).set t (start F t) =
      (List.range (t + 1)).map (start F) ++ List.replicate (r - 1) 0 := by
  rw [lf_set_append_zeros' _ _ _ _ (by simp) hr, List.range_succ, List.map_append]
  simp

set_option maxHeartbeats 2000000 in
theorem thRestrict_meets {w : ℕ} {p : Program} {f fbP : ℕ}
    (hp : p.procs[f]? = some (thRestrict fbP))
    (hfb : Meets w p fbP ((thFilterBagSpec w).withCost fun x _ => 70 * x.b.length + 30)) :
    Meets w p f ((thRestrictSpec w).withCost fun x _ => 110 * (encLists x.ls).length + 40) := by
  sep_enter ⟨ls, E, F, n, psl⟩ with hbn hpsl hdd hoff hps hbo hbb
  wr_set out := ls.map (fbList F psl) with hout
  have hEl : (encLists ls).length = 1 + (ls.flatMap encList).length := by
    simp [encLists]; wr_omega
  have hSK := start_bagFn_take ls (le_refl ls.length)
  rw [List.take_length] at hSK
  have hbb' : bb + start (bagFn out) ls.length < 2 ^ w := hbb
  have hbfo : ∀ t (ht : t < ls.length), bagFn out t = fbList F psl (ls[t]'ht) := fun t ht => by
    simp [bagFn, hout, List.getD_eq_getElem?_getD, ht]
  sep_apply (show Assn.list bo (List.replicate (ls.length + 1) 0) =
    Assn.list bo ((List.range 0).map (start (bagFn out)) ++ List.replicate (ls.length + 1 - 0) 0)
    by simp)
  sep_apply (show Assn.list bb (List.replicate (start (bagFn out) ls.length) 0) =
    Assn.list bb (targets 0 (bagFn out) ++
      List.replicate (start (bagFn out) ls.length - start (bagFn out) 0) 0) by
    simp [targets, start_zero])
  sep_step
  sep_step
  sep_for fun t => ⟨[dd, ls.length, off, ps, bo, bb, 1 + ((ls.take t).flatMap encList).length,
      start (bagFn out) t, t, 0, 0],
    t ≤ ls.length,
    100 * ((ls.flatMap encList).length - ((ls.take t).flatMap encList).length) + 20,
    [Assn.list dd (encLists ls ++ E), Assn.list off (offsets n F), Assn.list ps psl,
      Assn.list bo ((List.range t).map (start (bagFn out)) ++
        List.replicate (ls.length + 1 - t) 0),
      Assn.list bb (targets t (bagFn out) ++
        List.replicate (start (bagFn out) ls.length - start (bagFn out) t) 0)]⟩
  · have ht : t < ls.length := by wr_omega
    have hsplit := encLists_split ls ht E
    have hPs := length_flatMap_encList_take_succ ls ht
    have hPle := length_flatMap_encList_take_le ls (t + 1)
    have hsu := start_succ (bagFn out) t
    have hbf := hbfo t ht
    have hsm := start_mono (bagFn out) (show t + 1 ≤ ls.length by wr_omega)
    have hfl := length_fbList_le F psl ls[t]
    have hread : ((ls.length :: ((ls.take t).flatMap encList ++ [ls[t].length])) ++ ls[t] ++
          ((ls.drop (t + 1)).flatMap encList ++ E))[1 +
            ((ls.take t).flatMap encList).length]'(by simp; wr_omega) = ls[t].length := by
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      exact rs_getElem_last _ _ _ _
    rw [hsplit]
    sep_step
    rw [hread] at hl
    subst hl
    sep_step
    rw [rs_offsets_succ _ _ _ (by wr_omega), show ls.length + 1 - t - 1 = ls.length + 1 - (t + 1) by
      wr_omega]
    rw [hbf] at hsu
    sep_apply (show Assn.list bb (targets t (bagFn out) ++
        List.replicate (start (bagFn out) ls.length - start (bagFn out) t) 0) =
      Assn.list bb (targets t (bagFn out)) *
        Assn.list (bb + start (bagFn out) t)
          (List.replicate (start (bagFn out) ls.length - start (bagFn out) t) 0) by
      rw [Assn.list_append, length_targets])
    have hP : (ls.length :: ((ls.take t).flatMap encList ++ [ls[t].length])).length =
        (1 + ((ls.take t).flatMap encList).length) + 1 := by simp; wr_omega
    sep_apply tb_split3 dd (ls.length :: ((ls.take t).flatMap encList ++ [ls[t].length])) ls[t]
      ((ls.drop (t + 1)).flatMap encList ++ E) _ hP
    have hbn' : ∀ v ∈ ls[t], v < n := hbn _ (List.getElem_mem ht)
    sep_step from (FbIn.mk ls[t] F n psl (start (bagFn out) ls.length - start (bagFn out) t))
    sep_apply (tb_split3 dd (ls.length :: ((ls.take t).flatMap encList ++ [ls[t].length])) ls[t]
      ((ls.drop (t + 1)).flatMap encList ++ E) _ hP).symm
    rw [← hsplit]
    have jb : Assn.list bb (targets t (bagFn out)) *
        Assn.list (bb + start (bagFn out) t) (fbList F psl ls[t] ++
          List.replicate (start (bagFn out) ls.length - start (bagFn out) t -
            (fbList F psl ls[t]).length) 0) =
        Assn.list bb (targets (t + 1) (bagFn out) ++
          List.replicate (start (bagFn out) ls.length - start (bagFn out) (t + 1)) 0) := by
      rw [targets_succ, hbf, List.append_assoc, Assn.list_append, Assn.list_append,
        length_targets, show start (bagFn out) ls.length - start (bagFn out) t -
          (fbList F psl ls[t]).length = start (bagFn out) ls.length - start (bagFn out) (t + 1) by
          wr_omega, Assn.list_append]
    sep_apply jb
    sep_step
    sep_step
    sep_step
    sep_step
  · rw [List.take_length]
    sep_step
    rw [show ls.length + 1 - ls.length = 1 by wr_omega,
      lf_set_append_zeros' _ _ _ _ (by simp) (by wr_omega), Nat.sub_self, List.replicate_zero,
      List.append_nil, Nat.sub_self, List.replicate_zero, List.append_nil]
    have e : (List.range ls.length).map (start (bagFn out)) ++ [start (bagFn out) ls.length] =
        offsets ls.length (bagFn out) := by
      rw [offsets, List.range_succ, List.map_append]; simp
    rw [e]
    sep_apply adj_eq bo bb ls.length (bagFn out)
    sep_step

end MinorDecomp

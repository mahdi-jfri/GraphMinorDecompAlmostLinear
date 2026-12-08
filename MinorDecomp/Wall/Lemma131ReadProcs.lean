module

public import MinorDecomp.Wall.Lemma131ReadMath
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Reading the wall words of Lemma 13.1: the passes

The procedures of the reader of the wall words (`Lemma131Read.lean`), each with its
specification:

* `c1rFirst`, the first pass: the table `c1rInv` of the images of the grid vertices, and the
  branch table (`c1rBt`);
* `c1rSlot`, the slot of the edge between two grid vertices (`c1rSlotOfPair`);
* `c1rSecond`, the second pass: the table `c1rTab` with four words per slot;
* `c1rGather`, which turns one column of the table into adjacency arrays (`Assn.adj`): the
  offsets, then the words of each slot, copied from the words of the wall.

The facts behind them are in `Lemma131ReadMath.lean`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The branch table of the first pass after the grid indices below `k`: `0` at a corner, else
the word `vm.getD u 0`. -/
def c1rBt (Q : ℕ) (vm : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun u =>
    if isElemWallCorner Q Q (u / (2 * Q)) (u % (2 * Q)) then 0 else vm.getD u 0

/-- **The first pass.** For each grid index `u < Q (2Q)`: at a corner (the indices `k₁` and
`k₂`), write `0` in the branch table; else read the image `x` of `u` (`0` past the end of `vm`),
write `u + 1` at `x` in the table `inv`, and `x` in the branch table. -/
wram_def c1rFirst (wP, Q, L, invP, btP) {
  tq := 2 * Q
  nb := Q * tq
  k1 := tq - 1
  par := Q % 2
  par := 1 - par
  k2 := Q - 1
  k2 := k2 * tq
  c2 := par * k1
  k2 := k2 + c2
  for u in 0 .. nb {
    if u == k1 {
      mem[btP + u] := 0
    } else {
      if u == k2 {
        mem[btP + u] := 0
      } else {
        x := 0
        if u < L {
          x := mem[wP + 2 + u]
        }
        mem[invP + x] := u + 1
        mem[btP + u] := x
      }
    }
  }
  return 0
}

/-- The slot of the edge between the grid vertices `u₁` and `u₂` (`c1rSlotOfPair`). -/
wram_def c1rSlot (Q, u1, u2) {
  tq := 2 * Q
  i1 := u1 / tq
  j1 := u1 % tq
  i2 := u2 / tq
  j2 := u2 % tq
  w1 := tq - 1
  if i1 == i2 {
    s := i1 * w1
    if j1 < j2 {
      s := s + j1
    } else {
      s := s + j2
    }
    return s
  } else {
    s := Q * w1
    if i1 < i2 {
      t := i1 * tq
    } else {
      t := i2 * tq
    }
    s := s + t
    s := s + j1
    return s
  }
}

/-- **The second pass.** For each path of the words, at the place `a`: read the number `nv` of
its vertices, its two ends, and the number `ne` of its edges; find the grid vertices of the ends
in the table `inv`, then the slot `s`; write `a + 1`, `nv`, `a + 2 + nv`, `ne` at the four words
of `s`; go to the next path. -/
wram_def c1rSecond (slotP : ℕ) (wP, Q, L, invP, tabP) {
  k := mem[wP + 2 + L]
  a := 3 + L
  for t in 0 .. k {
    nv := mem[wP + a]
    f := mem[wP + a + 1]
    l := mem[wP + a + nv]
    ne := mem[wP + a + 1 + nv]
    u1 := mem[invP + f]
    u1 := u1 - 1
    u2 := mem[invP + l]
    u2 := u2 - 1
    s := slotP(Q, u1, u2)
    b := 4 * s
    mem[tabP + b] := a + 1
    mem[tabP + b + 1] := nv
    mem[tabP + b + 2] := a + 2 + nv
    mem[tabP + b + 3] := ne
    a := a + 2 + nv
    a := a + ne
  }
  return 0
}

/-- **Adjacency arrays from a column of the table.** For the `n` slots whose place and length
are at `c + 4e` and `c + 4e + 1` in the table at `tP`: write the offsets at `out`, then copy the
words of each slot from the words at `wP` to `out + n + 1`. Returns the end. -/
wram_def c1rGather (copyP : ℕ) (wP, tP, c, n, out) {
  acc := 0
  for e in 0 .. n {
    l := mem[tP + c + 4 * e + 1]
    acc := acc + l
    mem[out + e + 1] := acc
  }
  b := out + n + 1
  acc := 0
  for e in 0 .. n {
    q := mem[tP + c + 4 * e]
    l := mem[tP + c + 4 * e + 1]
    z := copyP(wP, q, b, acc, l)
    acc := acc + l
  }
  r := b + acc
  return r
}

/-! ## Specifications -/

/-- Logical index of `c1rGatherSpec`: the words `enc` of the wall, the table `T`, the column `c`,
the number `n` of slots, their words `G`, and the free memory `rem` left to the caller. -/
structure C1rGatherIn where
  /-- The words of the wall. -/
  enc : List ℕ
  /-- The table. -/
  T : List ℕ
  /-- The column. -/
  c : ℕ
  /-- The number of slots. -/
  n : ℕ
  /-- The words of each slot. -/
  G : ℕ → List ℕ
  /-- The free memory left to the caller. -/
  rem : ℕ

/-- Word-RAM specification of `c1rGather`.

* **Arguments:** `[wP, tP, c, n, out]`.
* **Precondition:** for each slot `e < n`, the words `T[c + 4e]` and `T[c + 4e + 1]` are the
  place and the length of `G e` in `enc`.
* **Postcondition:** the adjacency arrays of `G` on `n` slots at `out` and `out + n + 1`; the
  returned end is `out + n + 1 + start G n`. -/
def c1rGatherSpec (w : ℕ) : Spec C1rGatherIn where
  pre := fun x args => ⨆ (wP : ℕ) (tP : ℕ) (out : ℕ),
    ⌜args = [wP, tP, x.c, x.n, out] ∧ x.c + 4 * x.n ≤ x.T.length + 2 ∧
      (∀ e < x.n, x.T.getD (x.c + 4 * e) 0 + x.T.getD (x.c + 4 * e + 1) 0 ≤ x.enc.length ∧
        (x.enc.drop (x.T.getD (x.c + 4 * e) 0)).take (x.T.getD (x.c + 4 * e + 1) 0) = x.G e) ∧
      wP + x.enc.length < 2 ^ w ∧ tP + x.T.length < 2 ^ w ∧
      out + x.n + 1 + start x.G x.n + x.rem < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list wP x.enc * Assn.list tP x.T * Assn.free out (x.n + 1 + start x.G x.n + x.rem)
  post := fun x args v => ⨆ (wP : ℕ) (tP : ℕ) (out : ℕ),
    ⌜args = [wP, tP, x.c, x.n, out] ∧ v = out + x.n + 1 + start x.G x.n⌝ *
    Assn.list wP x.enc * Assn.list tP x.T * Assn.adj out (out + x.n + 1) x.n x.G *
    Assn.free v x.rem

/-- The time of `c1rGather` for `n` slots with `s` words in all. -/
def c1rGatherCost (n s : ℕ) : ℕ := 100 * n + 30 * s + 80

/-- Word-RAM specification of `c1rSlot`: the slot of the edge between two grid vertices of the
grid of a wall of height `Q`. -/
def c1rSlotSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (Q, u₁, u₂) args =>
    ⌜args = [Q, u₁, u₂] ∧ 1 ≤ Q ∧ u₁ < Q * (2 * Q) ∧ u₂ < Q * (2 * Q) ∧
      4 * (Q * (2 * Q)) < 2 ^ w⌝
  post := fun (Q, u₁, u₂) args v =>
    ⌜args = [Q, u₁, u₂] ∧ v = c1rSlotOfPair Q u₁ u₂⌝

/-- Logical index of `c1rFirstSpec`: the words `enc` of the wall, the images `vm` of the grid
vertices, the height `Q`, and the number `n` of vertices of the graph. -/
structure C1rFirstIn where
  /-- The words of the wall. -/
  enc : List ℕ
  /-- The images of the grid vertices. -/
  vm : List ℕ
  /-- The height of the wall. -/
  Q : ℕ
  /-- The number of vertices of the graph. -/
  n : ℕ

/-- Word-RAM specification of `c1rFirst`.

* **Arguments:** `[wP, Q, vm.length, invP, btP]`.
* **Precondition:** the words of `vm` are at `wP + 2`; the image of every grid vertex of the wall
  is below `n`; the table at `invP` (`n` words) and the branch table at `btP` (`Q (2Q)` words)
  are `0`.
* **Postcondition:** the tables `c1rInv Q vm n (Q (2Q))` and `c1rBt Q vm (Q (2Q))`. -/
def c1rFirstSpec (w : ℕ) : Spec C1rFirstIn where
  pre := fun x args => ⨆ (wP : ℕ) (invP : ℕ) (btP : ℕ),
    ⌜args = [wP, x.Q, x.vm.length, invP, btP] ∧ 1 ≤ x.Q ∧
      2 + x.vm.length ≤ x.enc.length ∧
      (∀ u < x.vm.length, x.enc.getD (2 + u) 0 = x.vm.getD u 0) ∧
      (∀ u < x.Q * (2 * x.Q), isElemWallCorner x.Q x.Q (u / (2 * x.Q)) (u % (2 * x.Q)) = false →
        x.vm.getD u 0 < x.n) ∧
      wP + x.enc.length < 2 ^ w ∧ invP + x.n < 2 ^ w ∧ btP + x.Q * (2 * x.Q) + 1 < 2 ^ w⌝ *
    Assn.list wP x.enc * Assn.list invP (List.replicate x.n 0) *
    Assn.list btP (List.replicate (x.Q * (2 * x.Q)) 0)
  post := fun x args v => ⨆ (wP : ℕ) (invP : ℕ) (btP : ℕ),
    ⌜args = [wP, x.Q, x.vm.length, invP, btP] ∧ v = 0⌝ *
    Assn.list wP x.enc * Assn.list invP (c1rInv x.Q x.vm x.n (x.Q * (2 * x.Q))) *
    Assn.list btP (c1rBt x.Q x.vm (x.Q * (2 * x.Q)))

/-- The time of `c1rFirst` for a wall of height `Q`. -/
def c1rFirstCost (Q : ℕ) : ℕ := 50 * (Q * (2 * Q)) + 60

/-- Logical index of `c1rSecondSpec`: the words `enc` of the wall, the images `vm` of the grid
vertices, the paths `eps`, the table `inv` of the first pass, the height `Q`, and the number `N`
of slots. -/
structure C1rSecondIn where
  /-- The words of the wall. -/
  enc : List ℕ
  /-- The images of the grid vertices. -/
  vm : List ℕ
  /-- The paths of the wall. -/
  eps : List Path
  /-- The table of the first pass. -/
  inv : List ℕ
  /-- The height of the wall. -/
  Q : ℕ
  /-- The number of slots. -/
  N : ℕ

/-- Word-RAM specification of `c1rSecond`.

* **Arguments:** `[wP, Q, vm.length, invP, tabP]`.
* **Precondition:** the words of the wall are `Q`, `vm` and the paths `eps`; each path has a
  vertex, its ends are below the length of `inv`, the words of `inv` at its ends are at most
  `Q (2Q)`, and its slot is below `N`; the table at `tabP` (`4N` words) is `0`.
* **Postcondition:** the table `c1rTab Q vm.length inv eps N eps.length`. -/
def c1rSecondSpec (w : ℕ) : Spec C1rSecondIn where
  pre := fun x args => ⨆ (wP : ℕ) (invP : ℕ) (tabP : ℕ),
    ⌜args = [wP, x.Q, x.vm.length, invP, tabP] ∧
      x.enc = x.Q :: encList x.vm ++ x.eps.length :: x.eps.flatMap Path.encode ∧ 1 ≤ x.Q ∧
      (∀ P ∈ x.eps, P.verts ≠ [] ∧ P.first < x.inv.length ∧ P.last < x.inv.length ∧
        x.inv.getD P.first 0 ≤ x.Q * (2 * x.Q) ∧ x.inv.getD P.last 0 ≤ x.Q * (2 * x.Q) ∧
        c1rSlotOf x.Q x.inv P < x.N) ∧
      wP + x.enc.length < 2 ^ w ∧ invP + x.inv.length < 2 ^ w ∧ tabP + 4 * x.N < 2 ^ w ∧
      4 * (x.Q * (2 * x.Q)) < 2 ^ w⌝ *
    Assn.list wP x.enc * Assn.list invP x.inv * Assn.list tabP (List.replicate (4 * x.N) 0)
  post := fun x args v => ⨆ (wP : ℕ) (invP : ℕ) (tabP : ℕ),
    ⌜args = [wP, x.Q, x.vm.length, invP, tabP] ∧ v = 0⌝ *
    Assn.list wP x.enc * Assn.list invP x.inv *
    Assn.list tabP (c1rTab x.Q x.vm.length x.inv x.eps x.N x.eps.length)

/-- The time of `c1rSecond` for `k` paths. -/
def c1rSecondCost (k : ℕ) : ℕ := 210 * k + 40

/-! ## Small facts -/

theorem c1r_free_eq (a n : ℕ) : Assn.free a n = Assn.list a (List.replicate n 0) := by
  simp [Assn.free]

theorem c1r_free_add (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

/-- Write `v` just after a prefix `pre`, in a list that goes on with zeros. -/
theorem c1r_set_pref {pre : List ℕ} {m v : ℕ} (hm : 1 ≤ m) :
    (pre ++ List.replicate m 0).set pre.length v = (pre ++ [v]) ++ List.replicate (m - 1) 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by wr_omega⟩
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.replicate_succ, List.set_cons_zero,
    List.append_assoc]
  simp

/-! ## `c1rGather` -/

set_option maxHeartbeats 800000 in
theorem c1rGather_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hproc : p.procs[f]? = some (c1rGather copyP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((c1rGatherSpec w).withCost fun x _ => c1rGatherCost x.n (start x.G x.n)) := by
  sep_enter ⟨enc, T, c, n, G, rem⟩ with hcT hGe hwE hwT hwO hw4
  dsimp only [c1rGatherCost, Assn.adj]
  wr_set S := start G n with hS
  -- the place and the length of slot `e`
  have hlenG : ∀ e < n, ∀ h : c + 4 * e + 1 < T.length, T[c + 4 * e + 1] = (G e).length := by
    intro e he h
    obtain ⟨hb, hg⟩ := hGe e he
    rw [← hg, List.length_take, List.length_drop, ← List.getD_eq_getElem _ 0 h]
    wr_omega
  have hposG : ∀ e < n, ∀ h : c + 4 * e < T.length, T[c + 4 * e] + (G e).length ≤ enc.length ∧
      (enc.drop T[c + 4 * e]).take (G e).length = G e := by
    intro e he h
    obtain ⟨hb, hg⟩ := hGe e he
    have hl := hlenG e he (by wr_omega)
    rw [List.getD_eq_getElem _ 0 (show c + 4 * e + 1 < T.length by wr_omega), hl,
      List.getD_eq_getElem _ 0 h] at hb hg
    exact ⟨hb, hg⟩
  have hSle : ∀ e ≤ n, start G e ≤ S := fun e he => start_mono G he
  rw [show n + 1 + S + rem = (n + 1) + (S + rem) by wr_omega, c1r_free_add out (n + 1) (S + rem),
    c1r_free_add (out + (n + 1)) S rem, c1r_free_eq out (n + 1), c1r_free_eq (out + (n + 1)) S]
  sep_step
  let offP (e : ℕ) := (offsets n G).take (e + 1) ++ List.replicate (n - e) 0
  have hoffL : ∀ e ≤ n, ((offsets n G).take (e + 1)).length = e + 1 := by
    intro e he
    simp [length_offsets]; wr_omega
  have hoff0 : List.replicate (n + 1) 0 = offP 0 := by
    have : (offsets n G).take 1 = [0] := by
      rw [offsets, List.range_succ_eq_map]; simp [start_zero]
    simp only [offP, this, Nat.sub_zero, List.replicate_succ, List.singleton_append]
  have hoffS : ∀ e < n, (offP e).set (e + 1) (start G (e + 1)) = offP (e + 1) := by
    intro e he
    have h1 := c1r_set_pref (pre := (offsets n G).take (e + 1)) (m := n - e)
      (v := start G (e + 1)) (by wr_omega)
    rw [hoffL e (by wr_omega)] at h1
    have h2 : (offsets n G).take (e + 1 + 1) = (offsets n G).take (e + 1) ++ [start G (e + 1)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [length_offsets]; wr_omega),
        Option.toList_some]
      congr 1
      simp only [offsets, List.getElem_map, List.getElem_range]
    simp only [offP]
    rw [h1, show n - e - 1 = n - (e + 1) by wr_omega, h2]
  have hoffLen : ∀ e ≤ n, (offP e).length = n + 1 := by
    intro e he
    simp only [offP, List.length_append, hoffL e he, List.length_replicate]
    wr_omega
  have hoffN : offP n = offsets n G := by
    simp [offP, List.take_of_length_le (by rw [length_offsets] : (offsets n G).length ≤ n + 1)]
  rw [hoff0]
  sep_for (fun e (l : ℕ) =>
    ⟨[wP, tP, c, n, out, start G e, e, l, 0, 0, 0, 0],
     e ≤ n,
     30 * (n - e) + (59 * n + 21 * S + 34),
     [Assn.list wP enc, Assn.list tP T, Assn.list out (offP e),
      Assn.list (out + (n + 1)) (List.replicate S 0), Assn.free (out + (n + 1) + S) rem]⟩) with l
  · have hl := hlenG e hhi (by wr_omega)
    have hst := start_succ G e
    have hlen1 := hoffLen e (by wr_omega)
    have hS1 := hSle (e + 1) (by wr_omega)
    sep_run
    rw [hacc, hl_1, hl, ← hst, hoffS e hhi]
  · rw [hoffN]
    sep_step
    sep_step
    let tgP (e : ℕ) := targets e G ++ List.replicate (S - start G e) 0
    have htg0 : List.replicate S 0 = tgP 0 := by simp [tgP, targets, start_zero]
    have htgLen : ∀ e ≤ n, (tgP e).length = S := by
      intro e he
      have := hSle e he
      simp only [tgP, List.length_append, length_targets, List.length_replicate]
      wr_omega
    have htgS : ∀ e < n, ∀ h1 : c + 4 * e < T.length, ∀ h2 : c + 4 * e + 1 < T.length,
        (tgP e).take (start G e) ++ ((enc.drop T[c + 4 * e]).take T[c + 4 * e + 1] ++
          (tgP e).drop (start G e + T[c + 4 * e + 1])) = tgP (e + 1) := by
      intro e he h1 h2
      rw [hlenG e he h2, (hposG e he h1).2]
      have hS1 := hSle (e + 1) (by wr_omega)
      have hst := start_succ G e
      simp only [tgP]
      rw [List.take_left' (length_targets e G), List.drop_append,
        List.drop_eq_nil_of_le (by rw [length_targets]; wr_omega), List.nil_append,
        List.drop_replicate, length_targets, targets_succ, List.append_assoc]
      congr 3
      wr_omega
    have htgN : tgP n = targets n G := by simp [tgP, hS]
    rw [htg0]
    sep_for (fun e (st : ℕ × ℕ × ℕ) =>
      ⟨[wP, tP, c, n, out, start G e, e, st.2.1, b, st.1, st.2.2, 0],
       e ≤ n,
       50 * (n - e) + 21 * (S - start G e) + 10,
       [Assn.list wP enc, Assn.list tP T, Assn.list out (offsets n G),
        Assn.list (out + (n + 1)) (tgP e), Assn.free (out + (n + 1) + S) rem]⟩) with ⟨q, l', z⟩
    · have hl := hlenG e hhi (by wr_omega)
      have hp := hposG e hhi (by wr_omega)
      have hst := start_succ G e
      have hS1 := hSle (e + 1) (by wr_omega)
      have hlen2 := htgLen e (by wr_omega)
      sep_run
      rw [hq_1, hl_1]
      exact htgS e hhi _ _
    · rw [htgN]
      sep_run
      simp only [Assn.adj]
      sep_entail

/-! ## `c1rSlot` -/

theorem c1rSlot_meets {w : ℕ} {p : Program} {f : ℕ} (hproc : p.procs[f]? = some c1rSlot) :
    Meets w p f ((c1rSlotSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨Q, u₁, u₂⟩ with hQ hu1 hu2 hw
  have h2Q : 0 < 2 * Q := by wr_omega
  have hi1 : u₁ / (2 * Q) < Q := (Nat.div_lt_iff_lt_mul h2Q).mpr hu1
  have hi2 : u₂ / (2 * Q) < Q := (Nat.div_lt_iff_lt_mul h2Q).mpr hu2
  have hj1 : u₁ % (2 * Q) < 2 * Q := Nat.mod_lt _ h2Q
  have hj2 : u₂ % (2 * Q) < 2 * Q := Nat.mod_lt _ h2Q
  have hm1 : u₁ / (2 * Q) * (2 * Q - 1) + 2 * Q ≤ 2 * (Q * (2 * Q)) := by
    have := Nat.mul_le_mul_right (2 * Q - 1) hi1.le
    have h' : Q * (2 * Q - 1) ≤ Q * (2 * Q) := Nat.mul_le_mul_left _ (by wr_omega)
    have h'' : 2 * Q ≤ Q * (2 * Q) := Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  have hm2 : u₂ / (2 * Q) * (2 * Q - 1) + 2 * Q ≤ 2 * (Q * (2 * Q)) := by
    have := Nat.mul_le_mul_right (2 * Q - 1) hi2.le
    have h' : Q * (2 * Q - 1) ≤ Q * (2 * Q) := Nat.mul_le_mul_left _ (by wr_omega)
    have h'' : 2 * Q ≤ Q * (2 * Q) := Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  have hm3 : u₁ / (2 * Q) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hi1.le
  have hm4 : u₂ / (2 * Q) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hi2.le
  have hm5 : Q * (2 * Q - 1) ≤ Q * (2 * Q) := Nat.mul_le_mul_left _ (by wr_omega)
  sep_run
  all_goals first
    | wr_omega
    | (subst_vars; unfold c1rSlotOfPair c1rNH; split_ifs <;> wr_omega)

/-! ## `c1rFirst` -/

/-- The two corners of the grid of a wall of height `Q`, as grid indices: `2Q - 1` and
`(Q - 1) (2Q) + c₂`, where `c₂ = 2Q - 1` for even `Q` and `0` for odd `Q`. -/
theorem c1r_corner_iff {Q u : ℕ} (hQ : 1 ≤ Q) :
    isElemWallCorner Q Q (u / (2 * Q)) (u % (2 * Q)) = true ↔
      u = 2 * Q - 1 ∨ u = (Q - 1) * (2 * Q) + (1 - Q % 2) * (2 * Q - 1) := by
  have h2Q : 0 < 2 * Q := by wr_omega
  have hj : u % (2 * Q) < 2 * Q := Nat.mod_lt _ h2Q
  have hself := c1r_gv_self (2 * Q) u
  have hc2 : (1 - Q % 2) * (2 * Q - 1) = if Q % 2 = 0 then 2 * Q - 1 else 0 := by
    split_ifs with h
    · rw [h]; simp
    · rw [show Q % 2 = 1 by wr_omega]; simp
  have hc2lt : (if Q % 2 = 0 then 2 * Q - 1 else 0) < 2 * Q := by split_ifs <;> wr_omega
  have hk1 : gridVertex (2 * Q) 0 (2 * Q - 1) = 2 * Q - 1 := by simp [gridVertex]
  have hk2 : gridVertex (2 * Q) (Q - 1) (if Q % 2 = 0 then 2 * Q - 1 else 0) =
      (Q - 1) * (2 * Q) + (1 - Q % 2) * (2 * Q - 1) := by
    rw [hc2]; rfl
  simp only [isElemWallCorner, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; rw [← hself, h1, h2, hk1]
    · right; rw [← hself, h1, h2, hk2]
  · rintro (h | h)
    · exact Or.inl (gridVertex_inj hj (by wr_omega) (hself.trans (h.trans hk1.symm)))
    · exact Or.inr (gridVertex_inj hj hc2lt (hself.trans (h.trans hk2.symm)))

theorem c1rBt_succ (Q : ℕ) (vm : List ℕ) (k : ℕ) :
    c1rBt Q vm (k + 1) = c1rBt Q vm k ++
      [if isElemWallCorner Q Q (k / (2 * Q)) (k % (2 * Q)) then 0 else vm.getD k 0] := by
  simp [c1rBt, List.range_succ]

theorem c1rBt_length (Q : ℕ) (vm : List ℕ) (k : ℕ) : (c1rBt Q vm k).length = k := by
  simp [c1rBt]

theorem c1rFirst_meets {w : ℕ} {p : Program} {f : ℕ} (hproc : p.procs[f]? = some c1rFirst) :
    Meets w p f ((c1rFirstSpec w).withCost fun x _ => c1rFirstCost x.Q) := by
  sep_enter ⟨enc, vm, Q, n⟩ with hQ1 hencL hvmE hvmN hwE hwI hwB
  dsimp only [c1rFirstCost]
  have h2Q : 2 * Q ≤ Q * (2 * Q) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hmul : (Q - 1) * (2 * Q) + 2 * Q = Q * (2 * Q) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hQ1]
  have hc2le : (1 - Q % 2) * (2 * Q - 1) ≤ 2 * Q - 1 := by
    have := Nat.mul_le_mul_right (2 * Q - 1) (show 1 - Q % 2 ≤ 1 by wr_omega)
    wr_omega
  sep_run
  subst hnb
  have hM2 : (2 : ℤ) ≤ (Q : ℤ) * (2 * (Q : ℤ)) := by
    have h : ((2 * Q : ℕ) : ℤ) ≤ ((Q * (2 * Q) : ℕ) : ℤ) := by exact_mod_cast h2Q
    push_cast at h
    wr_linarith
  sep_for (fun u (x : ℕ) =>
    ⟨[wP, Q, vm.length, invP, btP, 2 * Q, Q * (2 * Q), k1, par, k2_1, par * k1, u, x],
     u ≤ Q * (2 * Q),
     40 * (Q * (2 * Q) - u) + 2,
     [Assn.list wP enc, Assn.list invP (c1rInv Q vm n u),
      Assn.list btP (c1rBt Q vm u ++ List.replicate (Q * (2 * Q) - u) 0)]⟩) with x
  · have hk2v : k2_1 = (Q - 1) * (2 * Q) + (1 - Q % 2) * (2 * Q - 1) := by
      subst hk2_1 hk2 hpar hk1; rfl
    have hcorner : isElemWallCorner Q Q (u / (2 * Q)) (u % (2 * Q)) = true ↔
        u = k1 ∨ u = k2_1 := by
      rw [hk1, hk2v]; exact c1r_corner_iff hQ1
    have hInvL : (c1rInv Q vm n u).length = n := c1rInv_length Q vm n u
    have hBtL := c1rBt_length Q vm u
    have hBtLen : (c1rBt Q vm u ++ List.replicate (Q * (2 * Q) - u) 0).length = Q * (2 * Q) := by
      simp only [List.length_append, hBtL, List.length_replicate]; wr_omega
    have hsetB : ∀ v, (c1rBt Q vm u ++ List.replicate (Q * (2 * Q) - u) 0).set u v =
        (c1rBt Q vm u ++ [v]) ++ List.replicate (Q * (2 * Q) - (u + 1)) 0 := by
      intro v
      have h := c1r_set_pref (pre := c1rBt Q vm u) (m := Q * (2 * Q) - u) (v := v) (by wr_omega)
      rw [hBtL] at h
      rw [h, Nat.sub_sub]
    by_cases hc : isElemWallCorner Q Q (u / (2 * Q)) (u % (2 * Q)) = true
    · have hI : c1rInv Q vm n (u + 1) = c1rInv Q vm n u := by
        rw [c1rInv_succ]; simp [c1rInvStep, hc]
      have hB : c1rBt Q vm (u + 1) = c1rBt Q vm u ++ [0] := by
        rw [c1rBt_succ]; simp [hc]
      have hor := hcorner.1 hc
      sep_run
      all_goals first | rw [hI] | rw [hsetB, hB]
    · have hnc : ¬ (u = k1 ∨ u = k2_1) := fun h => hc (hcorner.2 h)
      have hv := hvmN u (by wr_omega) (by simpa using hc)
      have hI : c1rInv Q vm n (u + 1) = (c1rInv Q vm n u).set (vm.getD u 0) (u + 1) := by
        rw [c1rInv_succ]; simp [c1rInvStep, hc]
      have hB : c1rBt Q vm (u + 1) = c1rBt Q vm u ++ [vm.getD u 0] := by
        rw [c1rBt_succ]; simp [hc]
      by_cases hL : u < vm.length
      · have hE : enc[u + 2]'(by wr_omega) = vm.getD u 0 := by
          rw [← List.getD_eq_getElem _ 0, Nat.add_comm, hvmE u hL]
        sep_run
      · have hv0 : vm.getD u 0 = 0 := List.getD_eq_default _ _ (by wr_omega)
        sep_run
  · sep_run

/-! ## `c1rSecond` -/

theorem c1rSecond_meets {w : ℕ} {p : Program} {f slotP : ℕ}
    (hproc : p.procs[f]? = some (c1rSecond slotP))
    (hslot : Meets w p slotP ((c1rSlotSpec w).withCost fun _ _ => 60)) :
    Meets w p f ((c1rSecondSpec w).withCost fun x _ => c1rSecondCost x.eps.length) := by
  sep_enter ⟨enc, vm, eps, inv, Q, N⟩ with henc hQ1 hP hwE hwI hwT hwQ
  dsimp only [c1rSecondCost]
  have hencL : enc.length = 3 + vm.length + (eps.flatMap Path.encode).length := by
    rw [henc]; simp [encList]; wr_omega
  have ek : enc[vm.length + 2]'(by wr_omega) = eps.length := by
    subst henc; simp [encList, List.getElem_append_right]
  have hpos0 : c1rPos vm.length eps 0 = 3 + vm.length := by simp [c1rPos]
  have htab0 : List.replicate (4 * N) 0 = c1rTab Q vm.length inv eps N 0 := rfl
  sep_run
  rw [ek] at hk
  subst hk ha
  rw [htab0]
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[wP, Q, vm.length, invP, tabP, eps.length, c1rPos vm.length eps t, t, st.1, st.2.1,
      st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
     t ≤ eps.length,
     200 * (eps.length - t) + 5,
     [Assn.list wP enc, Assn.list invP inv,
      Assn.list tabP (c1rTab Q vm.length inv eps N t)]⟩) with ⟨nv, f0, l0, ne, u1, u2, s0, b0⟩
  · obtain ⟨h0, hv, he, hlen, -, -, hnext⟩ := c1r_path_words henc hhi
    obtain ⟨hne0, hfi, hli, hfv, hlv, hsN⟩ := hP eps[t] (List.getElem_mem hhi)
    wr_set P := eps[t] with hPdef
    wr_set a := c1rPos vm.length eps t with haP
    have hV1 : 1 ≤ P.verts.length := List.length_pos_iff.2 hne0
    have e0 : enc[a]'(by wr_omega) = P.verts.length := by
      rw [← List.getD_eq_getElem _ 0]; exact h0
    have e1 : enc[a + 1]'(by wr_omega) = P.first := by
      have := hv 0 hV1
      rw [Nat.add_zero, List.getD_eq_getElem _ 0 (by wr_omega)] at this
      rw [this, Path.first, List.headD_eq_head?_getD, List.head?_eq_getElem?]
      simp
    have e2 : enc[a + P.verts.length]'(by wr_omega) = P.last := by
      have := hv (P.verts.length - 1) (by wr_omega)
      rw [show a + 1 + (P.verts.length - 1) = a + P.verts.length by wr_omega,
        List.getD_eq_getElem _ 0 (by wr_omega)] at this
      rw [this, Path.last, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
      simp
    have e3 : enc[a + P.verts.length + 1]'(by wr_omega) = P.edges.length := by
      rw [← List.getD_eq_getElem _ 0, Nat.add_right_comm]; exact he
    have hfv' : inv[P.first]'hfi ≤ Q * (2 * Q) := by rwa [← List.getD_eq_getElem _ 0]
    have hlv' : inv[P.last]'hli ≤ Q * (2 * Q) := by rwa [← List.getD_eq_getElem _ 0]
    have hQQ : 1 ≤ Q * (2 * Q) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hsl :
        c1rSlotOfPair Q (inv[P.first]'hfi - 1) (inv[P.last]'hli - 1) = c1rSlotOf Q inv P := by
      rw [c1rSlotOf, List.getD_eq_getElem _ 0 hfi, List.getD_eq_getElem _ 0 hli]
    have hTL : (c1rTab Q vm.length inv eps N t).length = 4 * N := c1rTab_length ..
    sep_step
    sep_step
    sep_step
    sep_step
    rw [e1] at hf_1
    subst hf_1
    simp only [e0, e2] at hl
    subst hl
    simp only [e0, e3] at hne_1
    subst hne_1
    have hgetD : eps.getD t ⟨[], []⟩ = P := by rw [List.getD_eq_getElem _ _ hhi]
    have hstep := c1rTab_succ Q vm.length inv eps N t
    rw [hgetD, ← haP] at hstep
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    rw [hu1_1, hu2_1, hsl] at hs
    subst hu1_1 hu2_1 hs
    have L1 : ((c1rTab Q vm.length inv eps N t).set (4 * c1rSlotOf Q inv P) (a + 1)).length =
        4 * N := by simp [hTL]
    have L2 : (((c1rTab Q vm.length inv eps N t).set (4 * c1rSlotOf Q inv P) (a + 1)).set
        (4 * c1rSlotOf Q inv P + 1) (enc[a]'(by wr_omega))).length = 4 * N := by simp [hTL]
    have L3 : ((((c1rTab Q vm.length inv eps N t).set (4 * c1rSlotOf Q inv P) (a + 1)).set
        (4 * c1rSlotOf Q inv P + 1) (enc[a]'(by wr_omega))).set (4 * c1rSlotOf Q inv P + 2)
          (a + 2 + enc[a]'(by wr_omega))).length = 4 * N := by simp [hTL]
    sep_run
    rw [hstep, hb, c1rTabStep]
    simp only [e0]
  · sep_run

end

end MinorDecomp.Wall

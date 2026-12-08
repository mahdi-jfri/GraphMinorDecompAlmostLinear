module

public import MinorDecomp.Lean.UnbrLeanLoopAux
public import MinorDecomp.Lean.UnbrLeanEnum
import MinorDecomp.Wram.FastArithHook

/-!
# The loop of Korhonen's Lemma 15.12 as a program

Lemma 15.12 (`lem:leanalglarge`) computes a big-star-`k`-lean tree
decomposition of an `(s, k)`-unbreakable graph `G` with at least `(2s)^{k+2}` vertices in time
`s^{O(k)} ‖G‖`. The program `lpLoop` is its loop, in the form of `UnbrLeanLoopMath.lean`:

    while the stack Q is not empty:
      v := the top of Q
      run Lemma 15.17 (wsFind) on v
      if it finds nothing: pop v
      else, with the set C it found:
        X, S := Lemma 15.18 (alCut) on C
        mark S (lpMarkS)
        refine with X and S, and push the vertices of X of degree < s (lpApplyX)
        store X as the next leaf

Each turn either pops a vertex or makes the root bag smaller while pushing fewer than `s`
vertices, so `|Q| + s |R|` goes down. It starts at most at `n (s + 1)`, and a turn costs
`s^{O(k)}` (`lpIterCost`), so the loop costs `s^{O(k)} n`. When `Q` is empty the decomposition is
big-star-`k`-lean (`lpState_end`).

Each refinement takes `W = alW s s` fresh cells from the tank for `alCut`, and there are at most
`n` refinements.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The loop of Lemma 15.12. Returns the number of leaves. -/
wram_def lpLoop (find cut marks apply : ℕ)
    (o, nb, s, k, xm, zA, zB, dP, obP, vl, so, st, ofs, rm, qs, qn, h) {
  W := 6 * (s * (s + s)) + 18 * (s + s) + 8
  T := 0
  used := 0
  while qn {
    v := mem[qs + qn - 1]
    c := find(o, nb, s, k, xm, zA, dP, zB, obP, v)
    if c == 0 {
      qn := qn - 1
    } else {
      al := cut(o, nb, xm, zA, obP, c, k, vl, st + used, so, h)
      x := marks(zA, so)
      qn := apply(o, s, xm, zA, rm, qs, st + used, al, T + 1, qn)
      used := used + al
      mem[ofs + T + 1] := used
      T := T + 1
      h := h + W
    }
  }
  return T
}

/-! ## The offsets of the leaves -/

/-- The offsets of the leaves in the store: leaf `i` is at `lpOfs Xs [i] .. lpOfs Xs [i + 1]`. -/
def lpOfs (Xs : List (List ℕ)) : List ℕ :=
  (List.range (Xs.length + 1)).map fun i => (Xs.take i).flatten.length

@[simp] lemma length_lpOfs (Xs : List (List ℕ)) : (lpOfs Xs).length = Xs.length + 1 := by
  simp [lpOfs]

lemma lpOfs_nil : lpOfs [] = [0] := rfl

lemma lpOfs_concat (Xs : List (List ℕ)) (X : List ℕ) :
    lpOfs (Xs ++ [X]) = lpOfs Xs ++ [(Xs ++ [X]).flatten.length] := by
  unfold lpOfs
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.take_append_of_le_length (by simp at hi; wr_omega)]
  · simp

/-! ## The cost -/

/-- The cell count of the work area of one call of `alCut`. -/
def lpW (s : ℕ) : ℕ := alW s s

/-- The cost of one turn of the loop. -/
def lpIterCost (s k : ℕ) : ℕ :=
  1000 * 4 ^ k * (s + 1) ^ (6 * k + 2) + 4000 * (2 * s + 1) ^ 3 + 100 * s + 400

/-! ## The invariant -/

/-- The facts of the invariant of `lpLoop`, besides `LpState`: the sizes of the arrays. -/
structure LpSizes (s k cap stl : ℕ) (R : Finset ℕ) (Xs : List (List ℕ)) (Q qj buf ob vb sb : List ℕ) :
    Prop where
  q : Q.length + qj.length = cap
  qcap : Q.length + s * R.card ≤ cap
  store : Xs.flatten.length + s * R.card + s ≤ stl
  buf : buf.length = s
  ob : ob.length = s
  vb : vb.length = 2 * s
  sb : sb.length = s

/-! ## Helper lemmas for the proof -/

lemma lp_alW_le {r k s : ℕ} (hr : r ≤ s) (hk : k ≤ s) : alW r k ≤ lpW s := by
  unfold lpW alW
  have h1 : r * (r + k) ≤ s * (s + s) := Nat.mul_le_mul hr (by wr_omega)
  wr_omega

/-- After a call of `alCut` used `u ≤ W` cells, the loop takes `W - u` more, so each turn uses
exactly `W` cells. -/
lemma lp_tank_step (h a W u T : ℕ) (hu : u ≤ W) (hW : a + W ≤ T) :
    Assn.block h a * Assn.block (h + a) u * Assn.tank (h + a + u) (T - a - u) ≤
      Assn.block h (a + W) * Assn.tank (h + (a + W)) (T - (a + W)) * Assn.gc := by
  have ht : T - a - u = (W - u) + (T - (a + W)) := by wr_omega
  rw [ht]
  have hb : Assn.block h a * Assn.block (h + a) u *
      Assn.list (h + a + u) (List.replicate (W - u) 0) ≤ Assn.block h (a + W) := by
    rw [al_join a u rfl]
    calc
      _ ≤ Assn.block h (a + u) * Assn.block (h + (a + u)) (W - u) :=
        Assn.mul_le_mul_of_le le_rfl
          (by rw [show h + a + u = h + (a + u) by wr_omega]; exact Assn.list_le_block (by simp))
      _ = Assn.block h (a + W) := by
        rw [← Assn.block_add, show a + u + (W - u) = a + W by wr_omega]
  calc
    _ ≤ Assn.block h a * Assn.block (h + a) u *
        (Assn.list (h + a + u) (List.replicate (W - u) 0) *
          Assn.tank (h + a + u + (W - u)) (T - (a + W)) * Assn.gc) :=
      Assn.mul_le_mul_of_le le_rfl (Assn.tank_take _ _ _)
    _ = (Assn.block h a * Assn.block (h + a) u *
          Assn.list (h + a + u) (List.replicate (W - u) 0)) *
        Assn.tank (h + (a + W)) (T - (a + W)) * Assn.gc := by
      rw [show h + a + u + (W - u) = h + (a + W) by wr_omega]
      simp only [mul_assoc]
    _ ≤ _ := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hb le_rfl) le_rfl

/-- Writing the end of the new leaf into the offsets. -/
lemma lpOfs_set (Xs : List (List ℕ)) (X : List ℕ) {n : ℕ} (h : Xs.length + 1 ≤ n) :
    (lpOfs Xs ++ (List.replicate (n + 1) 0).drop (Xs.length + 1)).set (Xs.length + 1)
        (Xs.flatten.length + X.length) =
      lpOfs (Xs ++ [X]) ++ (List.replicate (n + 1) 0).drop ((Xs ++ [X]).length + 1) := by
  rw [lpOfs_concat, List.drop_replicate, List.drop_replicate,
    show n + 1 - (Xs.length + 1) = (n + 1 - ((Xs ++ [X]).length + 1)) + 1 by simp; wr_omega,
    List.replicate_succ, List.set_append_right _ _ (by simp)]
  simp

/-- Pushing `F` onto the stack array. -/
lemma lp_push (Q qj F : List ℕ) :
    ((Q.reverse ++ qj).take Q.length ++ F) ++ (Q.reverse ++ qj).drop (Q.length + F.length) =
      (F.reverse ++ Q).reverse ++ qj.drop F.length := by
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
    List.drop_append, List.drop_eq_nil_of_le (by simp)]
  simp

/-- The credits of one turn. -/
lemma lp_credit (L μ μ' e : ℕ) (hμ : μ' + 1 ≤ μ) (he : e ≤ L) :
    (L : ℤ) * μ' + e ≤ (L : ℤ) * μ := by
  have : L * μ' + e ≤ L * μ := by wr_nlinarith
  exact_mod_cast this

/-! ## The spec -/

/-- The input of `lpLoop`. -/
structure LpArg where
  /-- The graph. -/
  G : Graph
  /-- Its adjacency lists. -/
  N : ℕ → List ℕ
  /-- The bound on the size of the leaves. -/
  s : ℕ
  /-- The bound on the adhesion. -/
  k : ℕ
  /-- The stack at the start, top first. -/
  Q : List ℕ
  /-- The free part of the stack array. -/
  qj : List ℕ
  /-- The scratch array of `wsFind`. -/
  buf : List ℕ
  /-- The output array of `wsFind`. -/
  ob : List ℕ
  /-- The scratch array of `alCut`. -/
  vb : List ℕ
  /-- The array of the separator. -/
  sb : List ℕ
  /-- The store of the leaves. -/
  st0 : List ℕ
  /-- The size of the tank. -/
  Tk : ℕ

/-- The spec of `lpLoop`. Pre: `G` is `(s, k)`-unbreakable with at least `(2s)^{k+2}` vertices,
`1 ≤ k ≤ s`, the root bag is `V(G)`, the stack holds the vertices of degree `< s`, the arrays
have room, and the tank has `n · alW s s` cells. Post: the root bag `R` (as marks), the lists `Xs`
of the leaves (in the store, with their offsets), and the array `rem` describe the star
decomposition `starTD (lpRoot n R) (lpLeaves Xs rem)`, which is big-star-`k`-lean. -/
def lpLoopSpec (w : ℕ) : Spec LpArg where
  pre x args := ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (zA : ℕ) (zB : ℕ) (dP : ℕ) (obP : ℕ) (vl : ℕ)
      (so : ℕ) (st : ℕ) (ofs : ℕ) (rm : ℕ) (qs : ℕ) (h : ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, zA, zB, dP, obP, vl, so, st, ofs, rm, qs, x.Q.length, h] ∧
      x.G.IsValid ∧ x.G.IsAdjList x.N ∧ x.G.IsUnbreakable x.s x.k ∧
      (2 * x.s) ^ (x.k + 2) ≤ x.G.n ∧ 1 ≤ x.k ∧ x.k ≤ x.s ∧
      (∀ v, v ∈ x.Q ↔ v ∈ x.G.lowDeg x.s) ∧ x.s * x.G.n ≤ x.qj.length ∧
      x.s * x.G.n + x.s ≤ x.st0.length ∧ x.buf.length = x.s ∧ x.ob.length = x.s ∧
      x.vb.length = 2 * x.s ∧ x.sb.length = x.s ∧ x.G.n * lpW x.s ≤ x.Tk ∧
      h + x.Tk < 2 ^ w ∧ x.s + 2 < 2 ^ w ∧ 2 * x.s < 2 ^ w ∧
      x.Q.length + x.qj.length < 2 ^ w ∧ x.st0.length < 2 ^ w ∧ x.G.n + 1 < 2 ^ w ∧
      lpW x.s < 2 ^ w ∧ qs + x.Q.length + x.qj.length < 2 ^ w ∧ st + x.st0.length < 2 ^ w ∧
      ofs + x.G.n + 1 < 2 ^ w⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n (Finset.range x.G.n)) *
      Assn.list zA (wsMarks x.G.n ∅) * Assn.list zB (wsMarks x.G.n ∅) * Assn.list dP x.buf *
      Assn.list obP x.ob * Assn.list vl x.vb * Assn.list so x.sb * Assn.list st x.st0 *
      Assn.list ofs (List.replicate (x.G.n + 1) 0) * Assn.list rm (List.replicate x.G.n 0) *
      Assn.list qs (x.Q.reverse ++ x.qj) * Assn.tank h x.Tk
  post x args v := ⨆ (o : ℕ) (nb : ℕ) (xm : ℕ) (zA : ℕ) (zB : ℕ) (dP : ℕ) (obP : ℕ) (vl : ℕ)
      (so : ℕ) (st : ℕ) (ofs : ℕ) (rm : ℕ) (qs : ℕ) (h : ℕ) (R : Finset ℕ)
      (Xs : List (List ℕ)) (rem : List ℕ) (buf : List ℕ) (ob : List ℕ) (vb : List ℕ)
      (sb : List ℕ) (qa : List ℕ),
    ⌜args = [o, nb, x.s, x.k, xm, zA, zB, dP, obP, vl, so, st, ofs, rm, qs, x.Q.length, h] ∧
      v = Xs.length ∧
      (starTD (lpRoot x.G.n R) (lpLeaves Xs rem)).IsBigStarLean x.G x.s x.k
        (starTD.root (lpRoot x.G.n R) (lpLeaves Xs rem)) ∧
      R ⊆ Finset.range x.G.n ∧ (∀ i < Xs.length, ∀ u ∈ Xs.getD i [], u < x.G.n) ∧
      (∀ i < Xs.length, (Xs.getD i []).Nodup) ∧
      (∀ i < Xs.length, (Xs.getD i []).length < x.s) ∧ rem.length = x.G.n ∧ Xs.length ≤ x.G.n ∧
      buf.length = x.s ∧ ob.length = x.s ∧ vb.length = 2 * x.s ∧ sb.length = x.s ∧
      qa.length = x.Q.length + x.qj.length⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list xm (wsMarks x.G.n R) *
      Assn.list zA (wsMarks x.G.n ∅) * Assn.list zB (wsMarks x.G.n ∅) * Assn.list dP buf *
      Assn.list obP ob * Assn.list vl vb * Assn.list so sb *
      Assn.list st (Xs.flatten ++ x.st0.drop Xs.flatten.length) *
      Assn.list ofs (lpOfs Xs ++ (List.replicate (x.G.n + 1) 0).drop (Xs.length + 1)) *
      Assn.list rm rem * Assn.list qs qa * Assn.block h (Xs.length * lpW x.s) *
      Assn.tank (h + Xs.length * lpW x.s) (x.Tk - Xs.length * lpW x.s)

/-- The cost of `lpLoop`: `lpIterCost s k` for each of at most `|Q| + s n` turns. -/
def lpLoopCost (x : LpArg) (_ : List ℕ) : ℕ :=
  lpIterCost x.s x.k * (x.Q.length + x.s * x.G.n) + 40

set_option maxHeartbeats 4000000 in
theorem lpLoop_meets {w : ℕ} {p : Program} {f find cut marks apply : ℕ}
    (hp : p.procs[f]? = some (lpLoop find cut marks apply))
    (hfind : Meets w p find ((wsFindSpec w).withCost wsFindCost))
    (hcut : Meets w p cut ((alCutSpec w).withCost alCutCost))
    (hmarks : Meets w p marks ((lpMarkSSpec w).withCost fun x _ => 20 * x.2.1.length + 20))
    (happly : Meets w p apply ((lpApplyXSpec w).withCost fun x _ => 70 * x.X.length + 20)) :
    Meets w p f ((lpLoopSpec w).withCost lpLoopCost) := by
  sep_enter ⟨G, N, s, k, Q0, qj0, buf0, ob0, vb0, sb0, st0, Tk⟩ with hG hN hunbr hbig hk hks
    hQ0 hqj0 hst0 hbuf0 hob0 hvb0 hsb0 hTk hhw hsw hs2w hqw hstw hnw hWw
    hqsw hstw' hofw
  have hS0 := lpState_init (k := k) hG (by
    have : 1 ≤ (2 * s) ^ (k + 2) := Nat.one_le_pow _ _ (by wr_omega)
    wr_omega) s hQ0
  have hW : 6 * (s * (s + s)) + 18 * (s + s) + 8 = lpW s := rfl
  sep_step
  rw [hW] at hW_1
  subst hW_1
  sep_step
  sep_step
  sep_apply (show Assn.list st st0 = Assn.list st (([] : List (List ℕ)).flatten ++
    st0.drop ([] : List (List ℕ)).flatten.length) by simp)
  sep_apply (show Assn.list ofs (List.replicate (G.n + 1) 0) = Assn.list ofs (lpOfs [] ++
    (List.replicate (G.n + 1) 0).drop (([] : List (List ℕ)).length + 1)) by
      simp [lpOfs_nil, List.replicate_succ])
  sep_apply (show Assn.tank h Tk = Assn.block h (([] : List (List ℕ)).length * lpW s) *
    Assn.tank (h + ([] : List (List ℕ)).length * lpW s) (Tk - ([] : List (List ℕ)).length * lpW s) by
      simp)
  sep_while (fun (q : Finset ℕ × List (List ℕ) × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) => (⟨[o, nb, s, k, xm, zA, zB, dP, obP, vl, so, st, ofs, rm,
      qs, q.2.2.2.1.length, h + q.2.1.length * lpW s, lpW s, q.2.1.length, q.2.1.flatten.length,
      q.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2],
    LpState G s k q.1 q.2.1 q.2.2.1 q.2.2.2.1 ∧
      LpSizes s k (Q0.length + qj0.length) st0.length q.1 q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.1,
    lpIterCost s k * (q.2.2.2.1.length + s * q.1.card) + 10,
    [Assn.adj o nb G.n N, Assn.list xm (wsMarks G.n q.1), Assn.list zA (wsMarks G.n ∅),
      Assn.list zB (wsMarks G.n ∅), Assn.list dP q.2.2.2.2.2.1, Assn.list obP q.2.2.2.2.2.2.1, Assn.list vl q.2.2.2.2.2.2.2.1,
      Assn.list so q.2.2.2.2.2.2.2.2.1, Assn.list st (q.2.1.flatten ++ st0.drop q.2.1.flatten.length),
      Assn.list ofs (lpOfs q.2.1 ++ (List.replicate (G.n + 1) 0).drop (q.2.1.length + 1)),
      Assn.list rm q.2.2.1, Assn.list qs (q.2.2.2.1.reverse ++ q.2.2.2.2.1),
      Assn.block h (q.2.1.length * lpW s),
      Assn.tank (h + q.2.1.length * lpW s) (Tk - q.2.1.length * lpW s)]⟩ : SInv))
    (fun q => q.2.2.2.1.length + s * q.1.card)
    from (Finset.range G.n, [], List.replicate G.n 0, Q0, qj0, buf0, ob0, vb0, sb0, 0, 0, 0, 0)
    with ⟨R, Xs, rem, Q, qj, buf, ob, vb, sb, tv, tc, tal, tx⟩
  · obtain ⟨a, Q', rfl⟩ := List.exists_cons_of_ne_nil (l := Q) (by intro h; simp [h] at hcond)
    clear hcond hQ0 hqj0 hst0 hbuf0 hob0 hvb0 hsb0 hS0 hW
    have hZ := hinv_1
    have hra : ((a :: Q').reverse ++ qj)[Q'.length + 1 - 1]'(by simp) = a := by simp
    have hR2 := hinv.two_mul_le hks hk hunbr hbig
    have hs1 : 1 ≤ s := le_trans hk hks
    have hqcap := hZ.qcap
    have hqq := hZ.q
    have hsR : s ≤ s * R.card := Nat.le_mul_of_pos_right s (by wr_omega)
    sep_step
    rw [hra] at hv
    subst v
    wr_set D := starTD (lpRoot G.n R) (lpLeaves Xs rem) with hD
    have hbag := hinv.bag_root
    sep_apply (show Assn.list xm (wsMarks G.n R) =
      Assn.list xm (wsMarks G.n (D.bag (starTD.root (lpRoot G.n R) (lpLeaves Xs rem)))) by
        rw [hbag])
    have haL : a ∈ G.lowDeg s := hinv.low a (List.mem_cons_self ..)
    have hTD := hinv.inv.1
    have hsb : s ≤ (D.bag (starTD.root (lpRoot G.n R) (lpLeaves Xs rem))).card := by
      rw [hbag]; wr_omega
    have hbl := hZ.buf
    have hobl := hZ.ob
    sep_step from (WsFindArg.mk G N s k a D (starTD.root (lpRoot G.n R) (lpLeaves Xs rem)) buf ob)
    sep_apply (show Assn.list xm (wsMarks G.n
        (D.bag (starTD.root (lpRoot G.n R) (lpLeaves Xs rem)))) = Assn.list xm (wsMarks G.n R) by
      rw [hbag])
    have hIw : wsFindCost (WsFindArg.mk G N s k a D (starTD.root (lpRoot G.n R) (lpLeaves Xs rem))
        buf ob) [o, nb, s, k, xm, zA, dP, zB, obP, a] + 4000 * (2 * s + 1) ^ 3 + 100 * s + 400 =
        lpIterCost s k := by unfold wsFindCost lpIterCost; rfl
    have hf1 := h_3
    have hf0 := h_4
    sep_apply (show Assn.list qs ((a :: Q').reverse ++ qj) = Assn.list qs (Q'.reverse ++ a :: qj) by
      simp)
    sep_step
    · -- Lemma 15.17 found nothing: pop `a`
      have hS' := lpState_pop hinv (hf0 hcond)
      sep_run
      exact ⟨by simp at hqq ⊢; wr_omega, by simp at hqcap ⊢; wr_omega, hZ.store, h_1, h_2, hZ.vb, hZ.sb⟩
    · -- Lemma 15.17 found `C = ob'[0 .. c)`: refine with Lemma 15.18
      obtain ⟨hcs, hCnd, -, hwit⟩ := hf1 hcond
      clear hf1 hf0 hcond
      obtain ⟨hCn, hNk, hCs⟩ := lp_witness_facts hwit
      have hcl : (ob'.take c).length = c := by simp; wr_omega
      have hCl : ∀ x ∈ ob'.take c, x < G.n := fun x hx =>
        Finset.mem_range.mp (hCn (List.mem_toFinset.mpr hx))
      have hcount := hinv.count
      have hstore := hZ.store
      have hXsn : Xs.length + 1 ≤ G.n := by wr_omega
      have hTW : (Xs.length + 1) * lpW s ≤ Tk := le_trans (Nat.mul_le_mul_right _ hXsn) hTk
      have hTW' : Xs.length * lpW s + lpW s ≤ Tk := by rw [Nat.succ_mul] at hTW; exact hTW
      have hfl : Xs.flatten.length + 2 * s ≤ st0.length := by wr_omega
      have hAW : alW (ob'.take c).length k ≤ Tk - Xs.length * lpW s := by
        have := lp_alW_le (r := (ob'.take c).length) (k := k) (s := s) (by wr_omega) hks
        wr_omega
      have hvbl := hZ.vb
      have hsbl := hZ.sb
      sep_apply (Assn.list_append st Xs.flatten (st0.drop Xs.flatten.length))
      sep_apply (show Assn.list obP ob' = Assn.list obP (ob'.take c ++ ob'.drop c) by
        rw [List.take_append_drop])
      sep_step from (AlCutArg.mk G N k R (ob'.take c) (ob'.drop c) vb (st0.drop Xs.flatten.length)
        sb (Tk - Xs.length * lpW s))
      clear h_3 h_4 hAW hTW hcl hsb haL hTD
      -- the facts of the cut (by `lpState_refine` with a stack that has all of `X ∩ L`)
      obtain ⟨-, hRlt, hXls, hSX, hXn⟩ := lpState_refine hG hks hk hunbr hbig hinv hwit h_8 h_13
        (Q' := Xl.filter (fun x => decide (x ∈ G.lowDeg s)) ++ (a :: Q'))
        (fun x hx => List.mem_append_right _ hx)
        (fun x hx hxl => List.mem_append_left _ (List.mem_filter.mpr ⟨hx, by simpa using hxl⟩))
        (fun x hx => by
          rcases List.mem_append.mp hx with h1 | h1
          · right; simpa using (List.mem_filter.mp h1)
          · left; exact h1)
      have hSn : ∀ v ∈ Sl, v < G.n := fun v hv =>
        hXn v (List.mem_toFinset.mp (hSX (List.mem_toFinset.mpr hv)))
      sep_step from (G.n, Sl, sb.drop (Sl.length + 1))
      sep_apply (show Assn.list qs (Q'.reverse ++ a :: qj) = Assn.list qs ((a :: Q').reverse ++ qj) by
        simp)
      have hrl := hinv.remLen
      sep_step from (LpApplyArg.mk G.n N s R Sl.toFinset Xl
        ((st0.drop Xs.flatten.length).drop Xl.length) rem ((a :: Q').reverse ++ qj) (a :: Q').length
        (Xs.length + 1) nb)
      subst hqn
      have hofl : (lpOfs Xs ++ (List.replicate (G.n + 1) 0).drop (Xs.length + 1)).length =
          G.n + 1 := by simp; wr_omega
      sep_step
      sep_step
      subst hused
      rw [lpOfs_set Xs Xl hXsn]
      sep_apply (show Assn.list st Xs.flatten * Assn.list (st + Xs.flatten.length)
          (Xl ++ (st0.drop Xs.flatten.length).drop Xl.length) =
          Assn.list st ((Xs ++ [Xl]).flatten ++ st0.drop (Xs ++ [Xl]).flatten.length) by
        rw [← Assn.list_append]; simp [List.drop_drop])
      have hu : u ≤ lpW s := le_trans h_7 (lp_alW_le (by wr_omega) hks)
      sep_apply (lp_tank_step h (Xs.length * lpW s) (lpW s) u Tk hu hTW')
      have hXW : Xs.length * lpW s + lpW s = (Xs ++ [Xl]).length * lpW s := by
        simp [Nat.succ_mul]
      sep_apply (show Assn.block h (Xs.length * lpW s + lpW s) *
          Assn.tank (h + (Xs.length * lpW s + lpW s)) (Tk - (Xs.length * lpW s + lpW s)) =
          Assn.block h ((Xs ++ [Xl]).length * lpW s) *
          Assn.tank (h + (Xs ++ [Xl]).length * lpW s) (Tk - (Xs ++ [Xl]).length * lpW s) by
        rw [hXW])
      wr_set F := Xl.filter (lpLow N s) with hF
      sep_apply (show Assn.list qs (((a :: Q').reverse ++ qj).take (Q'.length + 1) ++ F ++
          ((a :: Q').reverse ++ qj).drop (Q'.length + 1 + F.length)) =
          Assn.list qs ((F.reverse ++ a :: Q').reverse ++ qj.drop F.length) by
        rw [show Q'.length + 1 = (a :: Q').length from rfl, lp_push])
      -- the facts for the next turn
      have hFl : F.length ≤ Xl.length := List.length_filter_le _ _
      have hsR' : s * (R \ Xl.toFinset ∪ Sl.toFinset).card + s ≤ s * R.card := by
        have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hRlt)
        rw [Nat.mul_succ] at this
        exact this
      have hlen : (F.reverse ++ a :: Q').length = F.length + (Q'.length + 1) := by simp
      have hmeas : (F.reverse ++ a :: Q').length + s * (R \ Xl.toFinset ∪ Sl.toFinset).card <
          Q'.length + 1 + s * R.card := by
        rw [hlen]; wr_omega
      have hS' := lpState_refine hG hks hk hunbr hbig hinv hwit h_8 h_13 (Q' := F.reverse ++ a :: Q')
        (fun x hx => List.mem_append_right _ hx)
        (fun x hx hxl => List.mem_append_left _ (List.mem_reverse.mpr (List.mem_filter.mpr
          ⟨hx, by simpa [lpLow] using ((hN.mem_lowDeg hG).mp hxl).2⟩)))
        (fun x hx => by
          rcases List.mem_append.mp hx with h1 | h1
          · right
            obtain ⟨hx1, hx2⟩ := List.mem_filter.mp (List.mem_reverse.mp h1)
            exact ⟨hx1, (hN.mem_lowDeg hG).mpr ⟨hXn x hx1, by simpa [lpLow] using hx2⟩⟩
          · left; exact h1)
      have hSz : LpSizes s k (Q0.length + qj0.length) st0.length (R \ Xl.toFinset ∪ Sl.toFinset)
          (Xs ++ [Xl]) (F.reverse ++ a :: Q') (List.drop F.length qj) buf'
          (List.take c ob' ++ List.drop c ob') vb'
          (Sl.length :: Sl ++ List.drop (Sl.length + 1) sb) := by
        simp only [List.length_cons] at hqq hqcap
        refine ⟨?_, ?_, ?_, h_1, by simp [h_2], by wr_omega, by simp; wr_omega⟩
        · rw [hlen, List.length_drop]; wr_omega
        · rw [hlen]; wr_omega
        · simp only [List.flatten_append, List.flatten_singleton, List.length_append]; wr_omega
      -- the credits
      have hAC := alCutCost_le (AlCutArg.mk G N k R (ob'.take c) (ob'.drop c) vb
        (st0.drop Xs.flatten.length) sb (Tk - Xs.length * lpW s))
        [o, nb, xm, zA, obP, c, k, vl, st + Xs.flatten.length, so, h + Xs.length * lpW s]
        hG hN hCnd hCl hNk
      have hpow : ((ob'.take c).length + k + 1) ^ 3 ≤ (2 * s + 1) ^ 3 :=
        Nat.pow_le_pow_left (by wr_omega) 3
      have he : wsFindCost (WsFindArg.mk G N s k a D (starTD.root (lpRoot G.n R) (lpLeaves Xs rem))
          buf ob) [o, nb, s, k, xm, zA, dP, zB, obP, a] +
          alCutCost (AlCutArg.mk G N k R (ob'.take c) (ob'.drop c) vb
            (st0.drop Xs.flatten.length) sb (Tk - Xs.length * lpW s))
            [o, nb, xm, zA, obP, c, k, vl, st + Xs.flatten.length, so, h + Xs.length * lpW s] +
          (20 * Sl.length + 20) + (70 * Xl.length + 20) + 200 ≤ lpIterCost s k := by
        simp only at hAC
        wr_omega
      have key := lp_credit (lpIterCost s k) (Q'.length + 1 + s * R.card)
        ((F.reverse ++ a :: Q').length + s * (R \ Xl.toFinset ∪ Sl.toFinset).card) _ hmeas he
      clear hAC hpow he hIw hsR' hFl hstore hfl hcount hqcap hqq hR2
      sep_step
      sep_step
      all_goals first
        | exact hS'.1
        | (push_cast at key ⊢; wr_linarith)
  · have hQn : Q = [] := List.length_eq_zero_iff.mp hcond
    subst hQn
    have hend := lpState_end hks hk hunbr hbig hinv
    sep_run
    all_goals first
      | exact hinv.rn
      | exact hinv.xn
      | exact hinv.nd
      | exact hinv.sz
      | exact hinv.remLen
      | exact hinv_1.buf
      | exact hinv_1.ob
      | exact hinv_1.vb
      | exact hinv_1.sb
      | (have := hinv_1.q; simp only [List.length_append, List.length_reverse] at this ⊢; wr_omega)
      | (have := hinv.count; wr_omega)
      | wr_omega
      | (have h0 : (0 : ℤ) ≤ (lpIterCost s k : ℤ) * ((([] : List ℕ).length : ℤ) +
          (s : ℤ) * (R.card : ℤ)) := by positivity
         wr_omega)
  all_goals first
    | (simp only [lpLoopCost, Finset.card_range]; push_cast; wr_omega)
    | exact ⟨rfl, by simp; wr_omega, by simp; wr_omega, hbuf0, hob0, hvb0, hsb0⟩

end MinorDecomp

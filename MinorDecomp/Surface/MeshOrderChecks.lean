module

public import MinorDecomp.Drivers.SmallSocietyMapCheck
public import MinorDecomp.Drivers.SmallSocietyDepthSearch
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Checking a candidate map for the embedding test of Lemma 10.9

Lemma 10.9 needs, for a graph `H` and a surface, a test of whether `H` embeds in that surface.
By `embedsIn_iff_exists_bounded` (Section 4) it is enough to try maps with few flags. This file
checks one candidate: three flag tables and one flag for each vertex and each edge of `H`.

* `colorTest` checks a two-coloring of the flags. The depth search over all colorings decides
  orientability (`exists_colorAccept_iff`).
* `checkedEulerGenus` decides whether the Euler characteristic is `2 - g`.
* `checkedBelow`, `checkedOrbitInj` and `checkedOrbitEnds` check the flags chosen for the
  vertices and the edges.
* `embedMapTest` runs all of these and the connectedness test, and decides `MapConds`.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-- The flag tables of a map and their addresses, used by the coloring test. -/
structure ColorData (w : ℕ) where
  M : Map
  a : ℕ
  b : ℕ
  c : ℕ
  ha : a + M.F < 2 ^ w
  hb : b + M.F < 2 ^ w
  hc : c + M.F < 2 ^ w
  h0 : Function.Involutive M.t0
  h1 : Function.Involutive M.t1
  h2 : Function.Involutive M.t2

/-- The record at `info` points at the three flag tables. -/
def colorFrame {w : ℕ} (d : ColorData w) (info : ℕ) : Assn :=
  ⌜info + 4 < 2 ^ w⌝ * Assn.list info [d.a, d.b, d.c, d.M.F] *
  Assn.list d.a (List.ofFn fun i => (d.M.t0 i).val) *
  Assn.list d.b (List.ofFn fun i => (d.M.t1 i).val) *
  Assn.list d.c (List.ofFn fun i => (d.M.t2 i).val)

/-- A list of colors, one per flag, that each of `τ₀`, `τ₁`, `τ₂` changes. -/
def ColorAccept (M : Map) (ws : List ℕ) : Prop :=
  ws.length = M.F ∧ ∀ i : Fin M.F, ws.getD (M.t0 i) 0 ≠ ws.getD i 0 ∧
    ws.getD (M.t1 i) 0 ≠ ws.getD i 0 ∧ ws.getD (M.t2 i) 0 ≠ ws.getD i 0

/-- Test whether the colors at `a` are changed by each of the three flag tables. -/
wram_def colorTest (info, a, n) {
  p0 := mem[info]
  p1 := mem[info + 1]
  p2 := mem[info + 2]
  nf := mem[info + 3]
  if n == nf { skip } else { return 0 }
  for i in 0 .. n {
    ci := mem[a + i]
    j0 := mem[p0 + i]
    if mem[a + j0] == ci { return 0 }
    j1 := mem[p1 + i]
    if mem[a + j1] == ci { return 0 }
    j2 := mem[p2 + i]
    if mem[a + j2] == ci { return 0 }
  }
  return 1
}

theorem colorTest_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colorTest) :
    Meets w p f (depthCandidateSpec w (colorFrame (w := w)) (fun d ws => ColorAccept d.M ws)
      (fun d _ => 70 * d.M.F + 50)) := by
  sep_enter ⟨d, info, ws⟩ with ha
  sep_apply (show colorFrame d info = ⌜info + 4 < 2 ^ w⌝ * Assn.list info [d.a, d.b, d.c, d.M.F] *
    Assn.list d.a (List.ofFn fun i => (d.M.t0 i).val) *
    Assn.list d.b (List.ofFn fun i => (d.M.t1 i).val) *
    Assn.list d.c (List.ofFn fun i => (d.M.t2 i).val) from rfl)
  have hinfo : info + 4 < 2 ^ w := by assumption
  have hda := d.ha
  have hdb := d.hb
  have hdc := d.hc
  have hl0 : (List.ofFn fun i => (d.M.t0 i).val).length = d.M.F := List.length_ofFn
  have hl1 : (List.ofFn fun i => (d.M.t1 i).val).length = d.M.F := List.length_ofFn
  have hl2 : (List.ofFn fun i => (d.M.t2 i).val).length = d.M.F := List.length_ofFn
  sep_step; subst hp0
  sep_step; subst hp1
  sep_step; subst hp2
  sep_step; subst hnf
  sep_step
  · have hlen : ws.length = d.M.F := by assumption
    sep_step
    sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[info, a, ws.length, d.a, d.b, d.c, d.M.F, i, t.1, t.2.1, t.2.2.1, t.2.2.2],
        i ≤ ws.length ∧ ∀ x : Fin d.M.F, x.val < i → ws.getD (d.M.t0 x) 0 ≠ ws.getD x 0 ∧
          ws.getD (d.M.t1 x) 0 ≠ ws.getD x 0 ∧ ws.getD (d.M.t2 x) 0 ≠ ws.getD x 0,
        55 * (ws.length - i) + 5,
        [Assn.list a ws, Assn.list info [d.a, d.b, d.c, d.M.F],
          Assn.list d.a (List.ofFn fun i => (d.M.t0 i).val),
          Assn.list d.b (List.ofFn fun i => (d.M.t1 i).val),
          Assn.list d.c (List.ofFn fun i => (d.M.t2 i).val)]⟩) with ⟨oldC, old0, old1, old2⟩
    · let x : Fin d.M.F := ⟨i, by wr_omega⟩
      have hx0 := (d.M.t0 x).isLt
      have hx1 := (d.M.t1 x).isLt
      have hx2 := (d.M.t2 x).isLt
      have g0 : (List.ofFn fun i => (d.M.t0 i).val)[i]'(by simp; wr_omega) = (d.M.t0 x).val := by simp [x]
      have g1 : (List.ofFn fun i => (d.M.t1 i).val)[i]'(by simp; wr_omega) = (d.M.t1 x).val := by simp [x]
      have g2 : (List.ofFn fun i => (d.M.t2 i).val)[i]'(by simp; wr_omega) = (d.M.t2 x).val := by simp [x]
      have gx : ws[i]'hhi = ws.getD x 0 := (List.getD_eq_getElem _ _ hhi).symm
      have gy0 : ws[(d.M.t0 x).val]'(by wr_omega) = ws.getD (d.M.t0 x) 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have gy1 : ws[(d.M.t1 x).val]'(by wr_omega) = ws.getD (d.M.t1 x) 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have gy2 : ws[(d.M.t2 x).val]'(by wr_omega) = ws.getD (d.M.t2 x) 0 :=
        (List.getD_eq_getElem _ _ _).symm
      sep_run
      all_goals first
        | (unfold colorFrame; sep_entail)
        | (try simp only [hj0, g0, gy0, gx] at hcond_1
           try simp only [hj1, g1, gy1, gx] at hcond_2
           try simp only [hj2, g2, gy2, gx] at hcond_3
           first
             | (refine ⟨fun h => by wr_omega, fun h => False.elim ?_⟩
                first
                  | exact (h.2 x).1 hcond_1
                  | exact (h.2 x).2.1 hcond_2
                  | exact (h.2 x).2.2 hcond_3)
             | (intro y hy
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with hlt | heq
                · exact hinv_1 y hlt
                · obtain rfl : y = x := Fin.ext heq
                  exact ⟨hcond_1, hcond_2, hcond_3⟩))
    · sep_run
      · unfold colorFrame; sep_entail
      · exact ⟨fun _ => ⟨hlen, fun x => hinv_1 x (by wr_omega)⟩, fun _ => rfl⟩
  · sep_run
    · unfold colorFrame; sep_entail
    · exact ⟨fun h => by wr_omega, fun h => absurd h.1 hcond⟩


/-- A coloring list accepted by `colorTest` is a two-coloring of the flags as in
`Map.IsOrientable`, and every such coloring gives an accepted list of zeros and ones. -/
theorem exists_colorAccept_iff (M : Map) :
    (∃ ws : List ℕ, ws.length = M.F ∧ (∀ v ∈ ws, v < 2) ∧ ColorAccept M ws) ↔
      M.IsOrientable := by
  constructor
  · rintro ⟨ws, hl, hv, -, hc⟩
    have hlt : ∀ y : Fin M.F, ws.getD y 0 < 2 := fun y => by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact hv _ (List.getElem_mem _)
    have key : ∀ y z : Fin M.F, ws.getD y 0 ≠ ws.getD z 0 →
        (ws.getD y 0 == 1) ≠ (ws.getD z 0 == 1) := by
      intro y z hne h
      rcases (show ws.getD y 0 = 0 ∨ ws.getD y 0 = 1 by have := hlt y; wr_omega) with hy | hy <;>
      rcases (show ws.getD z 0 = 0 ∨ ws.getD z 0 = 1 by have := hlt z; wr_omega) with hz | hz <;>
      rw [hy, hz] at hne h <;> first | exact hne rfl | exact absurd h (by decide)
    exact ⟨fun x => ws.getD x 0 == 1, fun x =>
      ⟨key _ _ (hc x).1, key _ _ (hc x).2.1, key _ _ (hc x).2.2⟩⟩
  · rintro ⟨c, hc⟩
    have g : ∀ y : Fin M.F, (List.ofFn fun i => if c i then 1 else 0).getD y 0 =
        if c y then 1 else 0 := fun y => by
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    refine ⟨List.ofFn fun i => if c i then 1 else 0, by simp, fun v hv => ?_, by simp,
      fun x => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      split <;> wr_omega
    · rw [g, g, g, g]
      have h := hc x
      refine ⟨?_, ?_, ?_⟩ <;>
        · intro he
          split at he <;> split at he <;> simp_all

/-- Count vertices, edges and faces and test whether the Euler genus is `g`. -/
wram_def checkedEulerGenus (count : ℕ) (t0, t1, t2, n, g) {
  verts := count(t1, t2, n)
  edges := count(t0, t2, n)
  faces := count(t0, t1, n)
  if verts + faces + g == edges + 2 { return 1 } else { return 0 }
}

/-- The test decides whether the Euler characteristic is `2 - g`. -/
def checkedEulerGenusSpec (w : ℕ) : Spec (Map × ℕ) where
  pre := fun (M, g) args => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, b, c, M.F, g] ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ c + M.F < 2 ^ w ∧
      M.F + M.F + g + 2 < 2 ^ w ∧ Function.Involutive M.t0 ∧ Function.Involutive M.t1 ∧
      Function.Involutive M.t2⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) *
    $ ((3 * (((95 * M.F + 130) * M.F + 180) * M.F + 40) + 100 : ℕ) : ℤ)
  post := fun (M, g) args r => ⨆ (a : ℕ) (b : ℕ) (c : ℕ),
    ⌜args = [a, b, c, M.F, g] ∧ r ≤ 1 ∧ (r = 1 ↔ M.eulerChar = 2 - g)⌝ *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val)

private theorem card_flagQuot_le' {n : ℕ} (r : Fin n → Fin n → Prop) :
    Nat.card (Quot r) ≤ n := by
  simpa only [Nat.card_fin] using
    Nat.card_le_card_of_surjective (Quot.mk r) Quot.exists_rep

theorem checkedEulerGenus_meets {w : ℕ} {p : Program} {f count : ℕ}
    (hp : p.procs[f]? = some (checkedEulerGenus count))
    (hCount : Meets w p count (checkedFlagOrbitCountSpec w)) :
    Meets w p f (checkedEulerGenusSpec w) := by
  sep_enter ⟨M, g⟩ with ha hb hc hfit h0 h1 h2
  sep_step from (⟨M.F, M.t1, M.t2⟩ : Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n)) with hv
  sep_step from (⟨M.F, M.t0, M.t2⟩ : Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n)) with he
  sep_step from (⟨M.F, M.t0, M.t1⟩ : Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n)) with hf
  change verts = Nat.card (Quot M.vStep) at hv
  change edges = Nat.card (Quot M.eStep) at he
  change faces = Nat.card (Quot M.fStep) at hf
  have hverts := card_flagQuot_le' M.vStep
  have hedges := card_flagQuot_le' M.eStep
  have hfaces := card_flagQuot_le' M.fStep
  have heuler : M.eulerChar = 2 - g ↔ verts + faces + g = edges + 2 := by
    unfold Map.eulerChar
    wr_omega
  sep_run


/-- The entries below `k` of `ts` name flags, and distinct entries lie in distinct classes of
the two flag steps `A` and `B`. -/
def OrbitInj (n : ℕ) (A B : Fin n → Fin n) (ts : List ℕ) (k : ℕ) : Prop :=
  ∀ u < k, ∀ v < k, ∀ x y : Fin n, ts.getD u 0 = x.val → ts.getD v 0 = y.val →
    Relation.EqvGen (fun x y => y = A x ∨ y = B x) x y → u = v

/-- Test the pairs `(u, v)` with `v ≠ u` with the orbit walk. -/
wram_def checkedOrbitRow (orbit : ℕ) (a, b, n, t, k, u) {
  s := mem[t + u]
  for v in 0 .. k {
    if u == v { skip } else {
      e := mem[t + v]
      r := orbit(a, b, n, s, e)
      if r == 1 { return 0 }
    }
  }
  return 1
}

/-- The row test decides the condition of `OrbitInj` for one first index. -/
def checkedOrbitRowSpec (w : ℕ) :
    Spec (Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n) × List ℕ × ℕ) where
  pre := fun ⟨n, A, B, ts, u⟩ args => ⨆ (a : ℕ) (b : ℕ) (t : ℕ),
    ⌜args = [a, b, n, t, ts.length, u] ∧ u < ts.length ∧ a + n < 2 ^ w ∧ b + n < 2 ^ w ∧
      t + ts.length < 2 ^ w ∧ 1 < 2 ^ w ∧ Function.Involutive A ∧ Function.Involutive B ∧
      ∀ v ∈ ts, v < n⌝ *
    Assn.list a (List.ofFn fun i => (A i).val) *
    Assn.list b (List.ofFn fun i => (B i).val) * Assn.list t ts *
    $ (((95 * n + 80) * ts.length + 20 : ℕ) : ℤ)
  post := fun ⟨n, A, B, ts, u⟩ args r => ⨆ (a : ℕ) (b : ℕ) (t : ℕ),
    ⌜args = [a, b, n, t, ts.length, u] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ v < ts.length, ∀ x y : Fin n, ts.getD u 0 = x.val → ts.getD v 0 = y.val →
        Relation.EqvGen (fun x y => y = A x ∨ y = B x) x y → u = v)⌝ *
    Assn.list a (List.ofFn fun i => (A i).val) *
    Assn.list b (List.ofFn fun i => (B i).val) * Assn.list t ts

theorem checkedOrbitRow_meets {w : ℕ} {p : Program} {f orbit : ℕ}
    (hp : p.procs[f]? = some (checkedOrbitRow orbit))
    (hOrbit : Meets w p orbit (checkedFlagOrbitSpec w)) :
    Meets w p f (checkedOrbitRowSpec w) := by
  sep_enter ⟨n, A, B, ts, u⟩ with hu ha hb ht hw hA hB hts
  have hgv : ∀ v (hv : v < ts.length), ts[v] < n := fun v hv => hts _ (List.getElem_mem hv)
  have hgd : ∀ v (hv : v < ts.length), ts.getD v 0 = ts[v] := fun v hv =>
    List.getD_eq_getElem _ _ hv
  sep_step
  sep_for (fun v (st : ℕ × ℕ) =>
    ⟨[a, b, n, t, ts.length, u, ts[u], v, st.1, st.2],
      v ≤ ts.length ∧ ∀ v' < v, ∀ x y : Fin n, ts.getD u 0 = x.val →
        ts.getD v' 0 = y.val → Relation.EqvGen (fun x y => y = A x ∨ y = B x) x y → u = v',
      (95 * n + 70) * (ts.length - v) + 5,
      [Assn.list a (List.ofFn fun i => (A i).val), Assn.list b (List.ofFn fun i => (B i).val),
        Assn.list t ts]⟩) with ⟨oldE, oldR⟩
  · sep_step
    · sep_run
      intro v' hv' x y hx hy hxy
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv') with hlt | rfl
      · exact hinv_1 v' hlt x y hx hy hxy
      · exact hcond
    · sep_step
      sep_step from (⟨n, A, B, ⟨ts[u], hgv u hu⟩, ⟨ts[v], hgv v hhi⟩⟩ :
        Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n) × Fin n × Fin n) with hr hcorr
      have hd : (1 : ℤ) ≤ (ts.length : ℤ) - v := by wr_omega
      have hm := mul_le_mul_of_nonneg_left hd (show (0 : ℤ) ≤ 95 * n + 70 by positivity)
      sep_step
      · sep_run
        exact ⟨fun h => by wr_omega, fun h => False.elim
          (hcond (h v hhi _ _ (hgd u hu) (hgd v hhi) (hcorr.mp hcond_1)))⟩
      · sep_run
        intro v' hv' x y hx hy hxy
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv') with hlt | heq
        · exact hinv_1 v' hlt x y hx hy hxy
        · exfalso
          apply hcond_1
          apply hcorr.mpr
          have ex : x = ⟨ts[u], hgv u hu⟩ := Fin.ext (by rw [← hx, hgd u hu])
          have ey : y = ⟨ts[v], hgv v hhi⟩ := Fin.ext (by rw [← hy, heq, hgd v hhi])
          subst ex ey
          exact hxy
  · sep_run
    exact ⟨fun _ => fun v hv x y hx hy hxy => hinv_1 v hv x y hx hy hxy, fun _ => rfl⟩


/-- Test every first index with `checkedOrbitRow`. -/
wram_def checkedOrbitInj (row : ℕ) (a, b, n, t, k) {
  for u in 0 .. k {
    ok := row(a, b, n, t, k, u)
    if ok == 0 { return 0 }
  }
  return 1
}

/-- The test decides `OrbitInj` for entries that are flags. -/
def checkedOrbitInjSpec (w : ℕ) :
    Spec (Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n) × List ℕ) where
  pre := fun ⟨n, A, B, ts⟩ args => ⨆ (a : ℕ) (b : ℕ) (t : ℕ),
    ⌜args = [a, b, n, t, ts.length] ∧ a + n < 2 ^ w ∧ b + n < 2 ^ w ∧ t + ts.length < 2 ^ w ∧
      1 < 2 ^ w ∧ Function.Involutive A ∧ Function.Involutive B ∧ ∀ v ∈ ts, v < n⌝ *
    Assn.list a (List.ofFn fun i => (A i).val) *
    Assn.list b (List.ofFn fun i => (B i).val) * Assn.list t ts *
    $ ((((95 * n + 80) * ts.length + 50) * ts.length + 20 : ℕ) : ℤ)
  post := fun ⟨n, A, B, ts⟩ args r => ⨆ (a : ℕ) (b : ℕ) (t : ℕ),
    ⌜args = [a, b, n, t, ts.length] ∧ r ≤ 1 ∧ (r = 1 ↔ OrbitInj n A B ts ts.length)⌝ *
    Assn.list a (List.ofFn fun i => (A i).val) *
    Assn.list b (List.ofFn fun i => (B i).val) * Assn.list t ts

theorem checkedOrbitInj_meets {w : ℕ} {p : Program} {f row : ℕ}
    (hp : p.procs[f]? = some (checkedOrbitInj row))
    (hRow : Meets w p row (checkedOrbitRowSpec w)) :
    Meets w p f (checkedOrbitInjSpec w) := by
  sep_enter ⟨n, A, B, ts⟩ with ha hb ht hw hA hB hts
  sep_for (fun u (ok : ℕ) =>
    ⟨[a, b, n, t, ts.length, u, ok],
      u ≤ ts.length ∧ ∀ u' < u, ∀ v < ts.length, ∀ x y : Fin n, ts.getD u' 0 = x.val →
        ts.getD v 0 = y.val → Relation.EqvGen (fun x y => y = A x ∨ y = B x) x y → u' = v,
      ((95 * n + 80) * ts.length + 35) * (ts.length - u) + 5,
      [Assn.list a (List.ofFn fun i => (A i).val), Assn.list b (List.ofFn fun i => (B i).val),
        Assn.list t ts]⟩) with oldOk
  · have hd : (1 : ℤ) ≤ (ts.length : ℤ) - u := by wr_omega
    have hm := mul_le_mul_of_nonneg_left hd
      (show (0 : ℤ) ≤ (95 * n + 80) * ts.length + 35 by positivity)
    sep_step from (⟨n, A, B, ts, u⟩ : Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n) × List ℕ × ℕ)
      with hok hcorr
    sep_step
    · sep_run
      all_goals first
        | (push_cast; wr_linarith only [hm])
        | exact ⟨fun h => by wr_omega, fun h => by
            have := hcorr.mpr (fun v hv x y hx hy hxy => h u hhi v hv x y hx hy hxy); wr_omega⟩
    · sep_run
      intro u' hu' v hv x y hx hy hxy
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu') with hlt | heq
      · exact hinv_1 u' hlt v hv x y hx hy hxy
      · subst heq
        exact hcorr.mp (by wr_omega) v hv x y hx hy hxy
  · sep_run
    exact ⟨fun _ => fun u hu v hv x y hx hy hxy => hinv_1 u hu v hv x y hx hy hxy, fun _ => rfl⟩


private lemma graph_encode_getD' (H : Graph) :
    H.encode.getD 0 0 = H.n ∧
    H.encode.getD 1 0 = H.m ∧
    H.encode.length = 2 + 2 * H.m ∧
    (∀ j : Fin H.m, H.encode.getD (2 + 2 * j.1) 0 = (H.edge j).1 ∧
      H.encode.getD (2 + 2 * j.1 + 1) 0 = (H.edge j).2) := by
  have hflat : ∀ (ps : List (ℕ × ℕ)),
      (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length ∧
      ∀ (j : Fin ps.length),
        (ps.flatMap fun p => [p.1, p.2]).getD (2 * j.1) 0 = (ps[j.1]'j.2).1 ∧
        (ps.flatMap fun p => [p.1, p.2]).getD (2 * j.1 + 1) 0 = (ps[j.1]'j.2).2 := by
    intro ps; induction ps with
    | nil => exact ⟨rfl, fun j => Fin.elim0 j⟩
    | cons p tl ih =>
      refine ⟨by simp [List.flatMap_cons, ih.1]; wr_omega, fun ⟨j, hj⟩ => ?_⟩
      cases j with
      | zero => simp [List.flatMap_cons]
      | succ j =>
        have hj' : j < tl.length := by simp at hj; wr_omega
        have h := ih.2 ⟨j, hj'⟩
        simpa [List.flatMap_cons, show 2 * (j + 1) = (2 * j) + 2 by wr_omega,
          show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by wr_omega] using h
  have hf := hflat H.edges
  refine ⟨rfl, rfl, by simp [Graph.encode, encPairs, Graph.m, hf.1]; wr_omega, fun j => ?_⟩
  have h := hf.2 j
  have h1 : H.encode.getD (2 + 2 * j.1) 0 =
      (H.edges.flatMap fun p => [p.1, p.2]).getD (2 * j.1) 0 := by
    simp only [Graph.encode, encPairs, show 2 + 2 * j.1 = (2 * j.1) + 2 by wr_omega]; rfl
  have h2 : H.encode.getD (2 + 2 * j.1 + 1) 0 =
      (H.edges.flatMap fun p => [p.1, p.2]).getD (2 * j.1 + 1) 0 := by
    simp only [Graph.encode, encPairs, show 2 + 2 * j.1 + 1 = (2 * j.1 + 1) + 2 by wr_omega]; rfl
  exact ⟨h1.trans h.1, h2.trans h.2⟩

/-- The entry of each edge `j` of `H` is a flag at the vertex of the entry of its first end,
and `τ₀` of it is a flag at the vertex of the entry of its second end. -/
def OrbitEnds (H : Graph) (M : Map) (ts : List ℕ) : Prop :=
  ∀ j : Fin H.m, ∀ x y z : Fin M.F, ts.getD (H.n + j) 0 = x.val →
    ts.getD (H.edge j).1 0 = y.val → ts.getD (H.edge j).2 0 = z.val →
    Relation.EqvGen (fun x y => y = M.t1 x ∨ y = M.t2 x) x y ∧
    Relation.EqvGen (fun x y => y = M.t1 x ∨ y = M.t2 x) (M.t0 x) z

/-- Test the two vertex conditions of each edge with the orbit walk. -/
wram_def checkedOrbitEnds (orbit : ℕ) (hPtr, a, b, c, n, t) {
  hn := mem[hPtr]
  hm := mem[hPtr + 1]
  for j in 0 .. hm {
    x := mem[t + hn + j]
    u := mem[hPtr + 2 + 2 * j]
    v := mem[hPtr + 3 + 2 * j]
    pu := mem[t + u]
    pv := mem[t + v]
    r := orbit(b, c, n, x, pu)
    if r == 0 { return 0 }
    y := mem[a + x]
    r := orbit(b, c, n, y, pv)
    if r == 0 { return 0 }
  }
  return 1
}

/-- The test decides `OrbitEnds` when the entries are flags. -/
def checkedOrbitEndsSpec (w : ℕ) : Spec (Graph × Map × List ℕ) where
  pre := fun (H, M, ts) args => ⨆ (hPtr : ℕ) (a : ℕ) (b : ℕ) (c : ℕ) (t : ℕ),
    ⌜args = [hPtr, a, b, c, M.F, t] ∧ H.IsValid ∧ ts.length = H.n + H.m ∧
      hPtr + H.encode.length < 2 ^ w ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧
      c + M.F < 2 ^ w ∧ t + ts.length < 2 ^ w ∧ 1 < 2 ^ w ∧ Function.Involutive M.t0 ∧
      Function.Involutive M.t1 ∧ Function.Involutive M.t2 ∧ ∀ v ∈ ts, v < M.F⌝ *
    Assn.list hPtr H.encode *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) * Assn.list t ts *
    $ (((190 * M.F + 170) * H.m + 30 : ℕ) : ℤ)
  post := fun (H, M, ts) args r => ⨆ (hPtr : ℕ) (a : ℕ) (b : ℕ) (c : ℕ) (t : ℕ),
    ⌜args = [hPtr, a, b, c, M.F, t] ∧ r ≤ 1 ∧ (r = 1 ↔ OrbitEnds H M ts)⌝ *
    Assn.list hPtr H.encode *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) * Assn.list t ts

theorem checkedOrbitEnds_meets {w : ℕ} {p : Program} {f orbit : ℕ}
    (hp : p.procs[f]? = some (checkedOrbitEnds orbit))
    (hOrbit : Meets w p orbit (checkedFlagOrbitSpec w)) :
    Meets w p f (checkedOrbitEndsSpec w) := by
  sep_enter ⟨H, M, ts⟩ with hV hlen hh ha hb hc ht hw h0 h1 h2 hts
  obtain ⟨e0, e1, elen, eedge⟩ := graph_encode_getD' H
  have g0 : H.encode[0]'(by wr_omega) = H.n := by rw [← e0, List.getD_eq_getElem]
  have g1 : H.encode[1]'(by wr_omega) = H.m := by rw [← e1, List.getD_eq_getElem]
  have hgv : ∀ v (hv : v < ts.length), ts[v] < M.F := fun v hv => hts _ (List.getElem_mem hv)
  have hgd : ∀ v (hv : v < ts.length), ts.getD v 0 = ts[v] := fun v hv =>
    List.getD_eq_getElem _ _ hv
  have hl0 : (List.ofFn fun i => (M.t0 i).val).length = M.F := List.length_ofFn
  sep_step
  have hhn' := hhn.trans g0
  subst hhn'
  sep_step
  have hhm' := hhm.trans g1
  subst hhm'
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[hPtr, a, b, c, M.F, t, H.n, H.m, j, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
        st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      j ≤ H.m ∧ ∀ j' : Fin H.m, j'.val < j → ∀ x y z : Fin M.F, ts.getD (H.n + j') 0 = x.val →
        ts.getD (H.edge j').1 0 = y.val → ts.getD (H.edge j').2 0 = z.val →
        Relation.EqvGen (fun x y => y = M.t1 x ∨ y = M.t2 x) x y ∧
        Relation.EqvGen (fun x y => y = M.t1 x ∨ y = M.t2 x) (M.t0 x) z,
      (190 * M.F + 160) * (H.m - j) + 5,
      [Assn.list hPtr H.encode, Assn.list a (List.ofFn fun i => (M.t0 i).val),
        Assn.list b (List.ofFn fun i => (M.t1 i).val),
        Assn.list c (List.ofFn fun i => (M.t2 i).val), Assn.list t ts]⟩)
    with ⟨oX, oU, oV, oPu, oPv, oR, oY⟩
  · let J : Fin H.m := ⟨j, hhi⟩
    have hV1 : (H.edge J).1 < H.n := (hV _ (List.getElem_mem J.isLt)).1
    have hV2 : (H.edge J).2 < H.n := (hV _ (List.getElem_mem J.isLt)).2
    have gu : H.encode[2 * j + 2]'(by wr_omega) = (H.edge J).1 := by
      rw [← (eedge J).1, List.getD_eq_getElem _ _ (by simp only [J]; wr_omega)]
      congr 1; simp only [J]; wr_omega
    have gv : H.encode[2 * j + 3]'(by wr_omega) = (H.edge J).2 := by
      rw [← (eedge J).2, List.getD_eq_getElem _ _ (by simp only [J]; wr_omega)]
      congr 1; simp only [J]; wr_omega
    have gx : ts[H.n + j]'(by wr_omega) < M.F := hgv _ _
    sep_step
    sep_step
    sep_step
    have hu' := hu.trans gu
    have hv' := hv.trans gv
    subst hu' hv'
    have gpu : ts[(H.edge J).1]'(by wr_omega) < M.F := hgv _ _
    have gpv : ts[(H.edge J).2]'(by wr_omega) < M.F := hgv _ _
    sep_step
    sep_step
    sep_step from (⟨M.F, M.t1, M.t2, ⟨x, hx ▸ gx⟩, ⟨pu, hpu ▸ gpu⟩⟩ :
        Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n) × Fin n × Fin n) with hr1 hc1
    have ex : ts.getD (H.n + J) 0 = x := (hgd _ _).trans hx.symm
    have eu : ts.getD (H.edge J).1 0 = pu := (hgd _ _).trans hpu.symm
    have ev : ts.getD (H.edge J).2 0 = pv := (hgd _ _).trans hpv.symm
    have hxF : x < M.F := hx ▸ gx
    have gy : (List.ofFn fun i => (M.t0 i).val)[x]'(by wr_omega) = (M.t0 ⟨x, hxF⟩).val := by simp
    have hd : (1 : ℤ) ≤ (H.m : ℤ) - j := by wr_omega
    have hmul := mul_le_mul_of_nonneg_left hd (show (0 : ℤ) ≤ 190 * M.F + 160 by positivity)
    sep_step
    · sep_run
      exact ⟨fun h => by wr_omega, fun h => by
        have := hc1.mpr (h J ⟨x, hxF⟩ ⟨pu, hpu ▸ gpu⟩ ⟨pv, hpv ▸ gpv⟩ ex eu ev).1; wr_omega⟩
    · sep_step
      sep_step
      have hy' := hy.trans gy
      subst hy'
      sep_step from (⟨M.F, M.t1, M.t2, M.t0 ⟨x, hxF⟩, ⟨pv, hpv ▸ gpv⟩⟩ :
        Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n) × Fin n × Fin n) with hr2 hc2
      sep_step
      · sep_run
        exact ⟨fun h => by wr_omega, fun h => by
          have := hc2.mpr (h J ⟨x, hxF⟩ ⟨pu, hpu ▸ gpu⟩ ⟨pv, hpv ▸ gpv⟩ ex eu ev).2; wr_omega⟩
      · sep_run
        intro j' hj' x' y' z' hx' hy' hz'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | heq
        · exact hinv_1 j' hlt x' y' z' hx' hy' hz'
        · obtain rfl : j' = J := Fin.ext heq
          obtain rfl : x' = ⟨x, hxF⟩ := Fin.ext (hx'.symm.trans ex)
          obtain rfl : y' = ⟨pu, hpu ▸ gpu⟩ := Fin.ext (hy'.symm.trans eu)
          obtain rfl : z' = ⟨pv, hpv ▸ gpv⟩ := Fin.ext (hz'.symm.trans ev)
          exact ⟨hc1.mp (by wr_omega), hc2.mp (by wr_omega)⟩
  · sep_run
    exact ⟨fun _ j x y z hx hy hz => hinv_1 j j.isLt x y z hx hy hz, fun _ => rfl⟩


/-- Test whether every entry of the list at `t` is below `n`. -/
wram_def checkedBelow (t, k, n) {
  for i in 0 .. k {
    if mem[t + i] < n { skip } else { return 0 }
  }
  return 1
}

/-- The test decides whether every entry is below `n`. -/
def checkedBelowSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (ts, n) args => ⨆ t : ℕ,
    ⌜args = [t, ts.length, n] ∧ t + ts.length < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.list t ts *
    $ ((25 * ts.length + 20 : ℕ) : ℤ)
  post := fun (ts, n) args r => ⨆ t : ℕ,
    ⌜args = [t, ts.length, n] ∧ r ≤ 1 ∧ (r = 1 ↔ ∀ v ∈ ts, v < n)⌝ * Assn.list t ts

theorem checkedBelow_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some checkedBelow) :
    Meets w p f (checkedBelowSpec w) := by
  sep_enter ⟨ts, n⟩ with ht hw
  sep_for fun i =>
    ⟨[t, ts.length, n, i], i ≤ ts.length ∧ ∀ j (hj : j < i) (hj' : j < ts.length), ts[j] < n,
      15 * (ts.length - i) + 5, [Assn.list t ts]⟩
  · sep_run
    · intro j hj hj'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact hinv_1 j hlt hj'
      · exact hcond
    · exact ⟨fun h => by wr_omega, fun h => absurd (h _ (List.getElem_mem hhi)) (by wr_omega)⟩
  · sep_run
    refine ⟨fun _ v hv => ?_, fun _ => rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact hinv_1 j hj hj


/-- The conditions that `embedMapTest` checks on the map `M` and the entries `tl`. -/
def MapConds (H : Graph) (M : Map) (tl : List ℕ) (g : ℕ) (ori : Bool) : Prop :=
  (∀ v ∈ tl, v < M.F) ∧ M.eulerChar = 2 - g ∧
  OrbitInj M.F M.t1 M.t2 (tl.take H.n) (tl.take H.n).length ∧
  OrbitInj M.F M.t0 M.t2 (tl.drop H.n) (tl.drop H.n).length ∧
  OrbitEnds H M tl ∧ (M.IsOrientable ↔ ori = true) ∧ ∀ x y, Relation.EqvGen M.step x y

private class PullFree' (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) : Prop where
  perm : Hs.Perm (Assn.free a n :: Hs')

private instance (a n : ℕ) (Hs : List Assn) : PullFree' a n (Assn.free a n :: Hs) Hs where
  perm := List.Perm.refl _

private instance (a n : ℕ) (x : Assn) (Hs Hs' : List Assn) [h : PullFree' a n Hs Hs'] :
    PullFree' a n (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

/-- Turn a zeroed free block and as many credits into a tank. -/
private theorem pull_free_to_tank' {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : PullFree' a n Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Assn.tank a n :: Hs') s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a n :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

private lemma eq_toNat_iff {r : ℕ} {P : Prop} (hr : r ≤ 1) (h : r = 1 ↔ P) (o : Bool) :
    r = o.toNat ↔ (P ↔ o = true) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl <;> cases o <;> simp_all

/-- The time of `embedMapTest` on a map with `F` flags and a graph with `n` vertices and
`m` edges. -/
def embedMapCost (F n m : ℕ) : ℕ :=
  (25 * (n + m) + 20) + (3 * (((95 * F + 130) * F + 180) * F + 40) + 100) +
    (((95 * F + 80) * n + 50) * n + 20) + (((95 * F + 80) * m + 50) * m + 20) +
    ((190 * F + 170) * m + 30) + (14 * F + 10) + 4 * 14 + ((140 * F + 210) * 2 ^ F + 50) +
    (14 * (F + 1) + 10) + (14 * (3 * F) + 10) + (14 * (2 * F) + 10) +
    (420 * F + 240) + 2 * F + 300

/-- The five work blocks of `embedMapTest`: the BFS offsets, the BFS targets, the BFS tank,
the record of the coloring test and the colors. -/
def embedMapWork (wk F : ℕ) : Assn :=
  Assn.block wk (F + 1) * Assn.block (wk + F + 1) (3 * F) *
  Assn.block (wk + 4 * F + 1) (2 * F) * Assn.block (wk + 6 * F + 1) 4 *
  Assn.block (wk + 6 * F + 5) F

/-- Test the entries, the Euler characteristic, the orientability and the connectedness of the
map given by three flag tables. -/
wram_def embedMapTest (below genus inj ends colorScan conn fill : ℕ)
    (hPtr, a, b, c, nf, tl, g, ori, wk) {
  hn := mem[hPtr]
  hm := mem[hPtr + 1]
  k := hn + hm
  r := below(tl, k, nf)
  if r == 0 { return 0 }
  r := genus(a, b, c, nf, g)
  if r == 0 { return 0 }
  r1 := inj(b, c, nf, tl, hn)
  r2 := inj(a, c, nf, tl + hn, hm)
  if r1 == 0 { return 0 }
  if r2 == 0 { return 0 }
  r := ends(hPtr, a, b, c, nf, tl)
  if r == 0 { return 0 }
  ci := wk + 6 * nf + 1
  t := fill(ci, 4, 0)
  mem[ci] := a
  mem[ci + 1] := b
  mem[ci + 2] := c
  mem[ci + 3] := nf
  t := fill(ci + 4, nf, 0)
  r := colorScan(ci, ci + 4, nf, 2)
  if r == ori { skip } else { return 0 }
  o := wk
  e := wk + nf + 1
  h := wk + 4 * nf + 1
  t := fill(o, nf + 1, 0)
  t := fill(e, 3 * nf, 0)
  t := fill(h, nf + nf, 0)
  r := conn(a, b, c, nf, o, e, h)
  return r
}

/-- The test decides `MapConds`. -/
def embedMapTestSpec (w : ℕ) : Spec (Graph × Map × List ℕ × ℕ × Bool) where
  pre := fun (H, M, tl, g, ori) args => ⨆ (hPtr : ℕ) (a : ℕ) (b : ℕ) (c : ℕ) (t : ℕ) (wk : ℕ),
    ⌜args = [hPtr, a, b, c, M.F, t, g, ori.toNat, wk] ∧ H.IsValid ∧ 0 < M.F ∧
      tl.length = H.n + H.m ∧ hPtr + H.encode.length < 2 ^ w ∧ a + M.F < 2 ^ w ∧
      b + M.F < 2 ^ w ∧ c + M.F < 2 ^ w ∧ t + tl.length < 2 ^ w ∧ wk + 7 * M.F + 5 < 2 ^ w ∧
      M.F + M.F + g + 2 < 2 ^ w ∧ Function.Involutive M.t0 ∧ Function.Involutive M.t1 ∧
      Function.Involutive M.t2⌝ *
    Assn.list hPtr H.encode *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) * Assn.list t tl *
    embedMapWork wk M.F * $ (embedMapCost M.F H.n H.m : ℤ)
  post := fun (H, M, tl, g, ori) args r => ⨆ (hPtr : ℕ) (a : ℕ) (b : ℕ) (c : ℕ) (t : ℕ) (wk : ℕ),
    ⌜args = [hPtr, a, b, c, M.F, t, g, ori.toNat, wk] ∧ r ≤ 1 ∧
      (r = 1 ↔ MapConds H M tl g ori)⌝ *
    Assn.list hPtr H.encode *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) * Assn.list t tl *
    embedMapWork wk M.F

set_option maxHeartbeats 1600000 in
theorem embedMapTest_meets {w : ℕ} {p : Program}
    {f below genus inj ends colorScan conn fill : ℕ}
    (hp : p.procs[f]? = some (embedMapTest below genus inj ends colorScan conn fill))
    (hBelow : Meets w p below (checkedBelowSpec w))
    (hGenus : Meets w p genus (checkedEulerGenusSpec w))
    (hInj : Meets w p inj (checkedOrbitInjSpec w))
    (hEnds : Meets w p ends (checkedOrbitEndsSpec w))
    (hColor : Meets w p colorScan (scanDepthCandidatesSpec w (colorFrame (w := w))
      (fun d ws => ColorAccept d.M ws) (fun d _ => 70 * d.M.F + 50)))
    (hConn : Meets w p conn (checkedFlagConnectivitySpec w))
    (hFill : p.procs[fill]? = some WordRAM.Std.fill) :
    Meets w p f (embedMapTestSpec w) := by
  have hFillSpec := WordRAM.Std.fill_meets (w := w) hFill
  sep_enter ⟨H, M, tl, g, ori⟩ with hV hF hlen hh ha hb hc ht hwk hfit h0 h1 h2
  obtain ⟨e0, e1, elen, -⟩ := graph_encode_getD' H
  have g0 : H.encode[0]'(by wr_omega) = H.n := by rw [← e0, List.getD_eq_getElem]
  have g1 : H.encode[1]'(by wr_omega) = H.m := by rw [← e1, List.getD_eq_getElem]
  unfold embedMapCost
  sep_apply (show embedMapWork wk M.F = Assn.block wk (M.F + 1) *
    Assn.block (wk + M.F + 1) (3 * M.F) * Assn.block (wk + 4 * M.F + 1) (2 * M.F) *
    Assn.block (wk + 6 * M.F + 1) 4 * Assn.block (wk + 6 * M.F + 5) M.F from rfl)
  sep_step
  have hhn' := hhn.trans g0
  subst hhn'
  sep_step
  have hhm' := hhm.trans g1
  subst hhm'
  sep_step
  sep_step from (tl, M.F) with _ hr hbelow
  sep_step
  · sep_run
    all_goals first
      | (unfold embedMapWork; sep_entail)
      | exact ⟨fun h => by wr_omega, fun h => by have := hbelow.mpr h.1; wr_omega⟩
  sep_step
  have hbel : ∀ v ∈ tl, v < M.F := hbelow.mp (by wr_omega)
  sep_step from (M, g) with hr2 hgenus
  sep_step
  · sep_run
    all_goals first
      | (unfold embedMapWork; sep_entail)
      | exact ⟨fun h => by wr_omega, fun h => by have := hgenus.mpr h.2.1; wr_omega⟩
  sep_step
  have hbt : ∀ v ∈ tl.take H.n, v < M.F := fun v hv => hbel v (List.mem_of_mem_take hv)
  have hbd : ∀ v ∈ tl.drop H.n, v < M.F := fun v hv => hbel v (List.mem_of_mem_drop hv)
  have htk : (tl.take H.n).length = H.n := by simp; wr_omega
  have hdk : (tl.drop H.n).length = H.m := by simp; wr_omega
  sep_apply (show Assn.list t tl = Assn.list t (tl.take H.n) * Assn.list (t + H.n) (tl.drop H.n) by
    conv_lhs => rw [← List.take_append_drop H.n tl]
    rw [Assn.list_append, htk])
  sep_step from (⟨M.F, M.t1, M.t2, tl.take H.n⟩ :
    Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n) × List ℕ) with _ hr3 hinj1
  sep_step from (⟨M.F, M.t0, M.t2, tl.drop H.n⟩ :
    Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n) × List ℕ) with _ hr4 hinj2
  sep_apply (show Assn.list t (tl.take H.n) * Assn.list (t + H.n) (tl.drop H.n) = Assn.list t tl by
    conv_rhs => rw [← List.take_append_drop H.n tl]
    rw [Assn.list_append, htk])
  simp only [htk, hdk, hlen]
  sep_step
  · sep_run
    all_goals first
      | (unfold embedMapWork; sep_entail)
      | exact ⟨fun h => by wr_omega, fun h => by have := hinj1.mpr h.2.2.1; wr_omega⟩
  sep_step
  sep_step
  · sep_run
    all_goals first
      | (unfold embedMapWork; sep_entail)
      | exact ⟨fun h => by wr_omega, fun h => by have := hinj2.mpr h.2.2.2.1; wr_omega⟩
  sep_step
  sep_step from (H, M, tl) with hr5 hends
  sep_step
  · sep_run
    all_goals first
      | (unfold embedMapWork; sep_entail)
      | exact ⟨fun h => by wr_omega, fun h => by have := hends.mpr h.2.2.2.2.1; wr_omega⟩
  sep_step
  sep_step
  subst hci
  sep_apply (show Assn.block (wk + 6 * M.F + 1) 4 = ⨆ ys : List ℕ, ⌜ys.length = 4⌝ *
    Assn.list (wk + 6 * M.F + 1) ys from rfl)
  have hys : ys.length = 4 := by assumption
  sep_step from (ys, 0)
  rw [hys]
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.block (wk + 6 * M.F + 1 + 4) M.F = ⨆ zs : List ℕ, ⌜zs.length = M.F⌝ *
    Assn.list (wk + 6 * M.F + 1 + 4) zs from rfl)
  have hzs : zs.length = M.F := by assumption
  sep_step from (zs, 0)
  rw [hzs]
  sep_apply (show Assn.list (wk + 6 * M.F + 1)
      (((((List.replicate 4 0).set 0 a).set 1 b).set 2 c).set 3 M.F) =
      Assn.list (wk + 6 * M.F + 1) [a, b, c, M.F] from rfl)
  let d : ColorData w := ⟨M, a, b, c, ha, hb, hc, h0, h1, h2⟩
  sep_apply (show Assn.list (wk + 6 * M.F + 1) [a, b, c, M.F] *
      Assn.list a (List.ofFn fun i => (M.t0 i).val) *
      Assn.list b (List.ofFn fun i => (M.t1 i).val) *
      Assn.list c (List.ofFn fun i => (M.t2 i).val) ≤ colorFrame d (wk + 6 * M.F + 1) by
    unfold colorFrame; sep_entail)
  sep_step from (d, wk + 6 * M.F + 1, M.F, 2) with hr6 hcolor
  sep_apply (show colorFrame d (wk + 6 * M.F + 1) = ⌜wk + 6 * M.F + 1 + 4 < 2 ^ w⌝ *
    Assn.list (wk + 6 * M.F + 1) [a, b, c, M.F] *
    Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) *
    Assn.list c (List.ofFn fun i => (M.t2 i).val) from rfl)
  sep_apply (Assn.list_le_block (a := wk + 6 * M.F + 1) (show [a, b, c, M.F].length = 4 from rfl))
  have hori := eq_toNat_iff hr6 (hcolor.trans (exists_colorAccept_iff M)) ori
  sep_step
  swap
  · sep_run
    all_goals first
      | exact ⟨fun h => by wr_omega, fun h => absurd (hori.mpr h.2.2.2.2.2.1) (by assumption)⟩
      | (unfold embedMapWork
         sep_entail
         dsimp only [d]; push_cast; ring_nf; positivity)
  sep_step
  sep_step
  sep_step
  sep_step
  subst he hh_8
  sep_apply (show Assn.block wk (M.F + 1) = ⨆ os : List ℕ, ⌜os.length = M.F + 1⌝ *
    Assn.list wk os from rfl)
  have hos : os.length = M.F + 1 := by assumption
  sep_step from (os, 0)
  sep_apply (show Assn.block (wk + M.F + 1) (3 * M.F) = ⨆ es : List ℕ, ⌜es.length = 3 * M.F⌝ *
    Assn.list (wk + M.F + 1) es from rfl)
  have hes : es.length = 3 * M.F := by assumption
  sep_step from (es, 0)
  sep_apply (show Assn.block (wk + 4 * M.F + 1) (2 * M.F) = ⨆ hs : List ℕ,
    ⌜hs.length = 2 * M.F⌝ * Assn.list (wk + 4 * M.F + 1) hs from rfl)
  have hhs : hs.length = 2 * M.F := by assumption
  sep_step from (hs, 0)
  rw [hos, hes, hhs]
  sep_apply (show Assn.list (wk + 4 * M.F + 1) (List.replicate (2 * M.F) 0) =
    Assn.free (wk + 4 * M.F + 1) (M.F + M.F + 0) by
    rw [Assn.free]; congr 2; wr_omega)
  apply pull_free_to_tank' (a := wk + 4 * M.F + 1) (n := M.F + M.F + 0)
  have hO : (offsets M.F M.flagNeighbors).length = M.F + 1 := length_offsets _ _
  have hE : (targets M.F M.flagNeighbors).length = 3 * M.F := by
    exact (length_targets _ _).trans (flagNeighbors_start_eq M le_rfl)
  have hG := hgenus.mp (by wr_omega)
  have hI1 := hinj1.mp (by wr_omega)
  have hI2 := hinj2.mp (by wr_omega)
  have hEn := hends.mp (by wr_omega)
  have hOr := hori.mp (by assumption)
  sep_step from M with hr7 hconn
  sep_apply (show Assn.adj wk (wk + M.F + 1) M.F M.flagNeighbors =
    Assn.list wk (offsets M.F M.flagNeighbors) *
      Assn.list (wk + M.F + 1) (targets M.F M.flagNeighbors) from rfl)
  sep_apply Assn.list_le_block (a := wk) hO
  sep_apply Assn.list_le_block (a := wk + M.F + 1) hE
  sep_apply (show Assn.block (wk + 4 * M.F + 1) M.F * Assn.block (wk + 4 * M.F + 1 + M.F) M.F =
    Assn.block (wk + 4 * M.F + 1) (2 * M.F) by rw [two_mul, Assn.block_add])
  sep_run
  all_goals first
    | (unfold embedMapWork
       sep_entail
       dsimp only [d]; push_cast; ring_nf; positivity)
    | exact ⟨fun h => ⟨hbel, hG, hI1, hI2, hEn, hOr, hconn.mp h⟩,
        fun h => hconn.mpr h.2.2.2.2.2.2⟩

end MinorDecomp

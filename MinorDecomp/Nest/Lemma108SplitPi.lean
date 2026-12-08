module

public import MinorDecomp.Nest.Lemma108ProgPrep
public import MinorDecomp.Crooked.SegAlgo
public import WordRAM.Std.Search
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The matching of the transaction (a step of `splitEntry`)

The split of Lemma 10.8 starts by reading the matching `π` of the crooked transaction `Q`: path `i`
of `Q` joins red radial path `x + i` to blue radial path `x + π i`. The program reads it from the
words. It writes the first vertex of each blue radial path `x + j` (`writeEnds`), the last vertex of
each path of `Q` (`l108Lasts`), and then finds, for each path, the blue radial path that starts at
its last vertex (`l108PiW`). The first vertices of the blue radial paths are distinct, since the
radial paths are disjoint, so the answer is `π`.

* `l108_tx_last`: the last vertex of path `k` sits at word `pathWordOff Ps k + |verts|` of the
  words of a transaction.
* `l108Lasts`, `l108PiW`, `l108Pi`: the three procedures, with `l108Pi_meets`. The time is
  `l108PiCost u = 20 u² + 200 u + 200` for `u` paths, which does not depend on the size of the
  graph.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The last vertices of the paths -/

/-- The last vertex of path `k` sits right before the length of its edges. -/
theorem l108_tx_last {Ps : List Path} {k : ℕ} (hk : k < Ps.length) :
    (Transaction.mk Ps).encode.getD (pathWordOff Ps k + (Ps[k]'hk).verts.length) 0 =
      (Ps[k]'hk).last := by
  have hb := pathWordOff_add_le_tx_length hk
  have hl := path_encode_length (Ps[k]'hk)
  rcases h : (Ps[k]'hk).verts.length with _ | n
  · have hv : (Ps[k]'hk).verts = [] := List.length_eq_zero_iff.mp h
    rw [Nat.add_zero, List.getD_eq_getElem _ _ (by wr_omega), tx_encode_getElem_vLen hk, h]
    simp [Path.last, hv]
  · rw [List.getD_eq_getElem _ _ (by wr_omega)]
    have e := tx_encode_getElem_vert hk (i := n) (by wr_omega)
    simp only [show pathWordOff Ps k + (n + 1) = pathWordOff Ps k + 1 + n by wr_omega, e]
    simp only [Path.last, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, h,
      Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by wr_omega)]
    rfl

/-- The last vertices of the paths `Ps`. -/
def l108LastWords (Ps : List Path) : List ℕ :=
  Ps.map Path.last

/-- For each path `k < u` of a transaction, write its last vertex at `dst + k`. -/
wram_def l108Lasts (tx, u, dst) {
  off := 1
  for k in 0 .. u {
    vl := mem[tx + off]
    mem[dst + k] := mem[tx + off + vl]
    el := mem[tx + off + 1 + vl]
    off := off + 2 + vl + el
  }
  return 0
}

/-- `l108Lasts` writes the last vertices of the `u` paths of the transaction `⟨Ps⟩` in a free
block of `u` words. -/
def l108LastsSpec (w : ℕ) : Spec (List Path) where
  pre := fun Ps args => ⨆ (tx : ℕ) (dst : ℕ),
    ⌜args = [tx, Ps.length, dst] ∧ 1 < 2 ^ w ∧ tx + (Transaction.mk Ps).encode.length < 2 ^ w ∧
      dst + Ps.length < 2 ^ w⌝ *
    Assn.list tx (Transaction.mk Ps).encode * Assn.free dst Ps.length
  post := fun Ps args v => ⨆ (tx : ℕ) (dst : ℕ),
    ⌜args = [tx, Ps.length, dst] ∧ v = 0⌝ *
    Assn.list tx (Transaction.mk Ps).encode * Assn.list dst (l108LastWords Ps)

/-- `l108Lasts` meets `l108LastsSpec` in time `60 u + 20`. -/
theorem l108Lasts_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108Lasts) :
    Meets w p f ((l108LastsSpec w).withCost fun Ps _ => 60 * Ps.length + 20) := by
  sep_enter Ps with hw htx hdst
  have hLl : (l108LastWords Ps).length = Ps.length := by simp [l108LastWords]
  sep_apply (show Assn.free dst Ps.length = Assn.list dst
      ((l108LastWords Ps).take 0 ++ (List.replicate Ps.length 0).drop 0) by simp [Assn.free])
  sep_step
  sep_for (fun k (st : ℕ × ℕ) => ⟨[tx, Ps.length, dst, pathWordOff Ps k, k, st.1, st.2],
    k ≤ Ps.length, 45 * (Ps.length - k) + 2,
    [Assn.list tx (Transaction.mk Ps).encode,
      Assn.list dst ((l108LastWords Ps).take k ++ (List.replicate Ps.length 0).drop k)]⟩)
    with ⟨vl0, el0⟩
  · have hb := pathWordOff_add_le_tx_length hhi
    have hl := path_encode_length (Ps[k]'hhi)
    have hVL := tx_encode_getElem_vLen hhi
    have hEL := tx_encode_getElem_eLen hhi
    have hlast := l108_tx_last hhi
    sep_step
    obtain rfl : vl = (Ps[k]'hhi).verts.length := by rw [hvl]; exact hVL
    have hll : ((l108LastWords Ps).take k ++ (List.replicate Ps.length 0).drop k).length =
        Ps.length := by simp [hLl]; wr_omega
    sep_step
    sep_step
    obtain rfl : el = (Ps[k]'hhi).edges.length := by
      rw [hel, ← List.getD_eq_getElem _ 0, show pathWordOff Ps k + (Ps[k]'hhi).verts.length + 1 =
        pathWordOff Ps k + 1 + (Ps[k]'hhi).verts.length by wr_omega,
        List.getD_eq_getElem _ _ (by wr_omega)]
      exact hEL
    sep_step
    · refine set_take_append_drop (by rw [hLl]; exact hhi) (by simp [hLl]) ?_
      simp only [l108LastWords, List.getElem_map]
      rw [← hlast, List.getD_eq_getElem _ _ (by wr_omega)]
    all_goals (first | wr_omega | (rw [pathWordOff_succ hhi, hl]; wr_omega))
  · sep_run

/-! ## The matching from the ends -/

/-- For each `i < u`, find the position of `lasts[i]` in `ends`, and write it at `dst + i`. -/
wram_def l108PiW (findP : ℕ) (eP, lP, u, dst) {
  for i in 0 .. u {
    key := mem[lP + i]
    j := findP(eP, u, key)
    mem[dst + i] := j
  }
  return 0
}

/-- `l108PiW` writes the list `πw` with `lasts[i] = ends[πw[i]]`, when the words of `ends` are
distinct. -/
def l108PiWSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (ends, lasts, πw, u) args => ⨆ (eP : ℕ) (lP : ℕ) (dst : ℕ),
    ⌜args = [eP, lP, u, dst] ∧ ends.length = u ∧ 1 < 2 ^ w ∧ eP + u < 2 ^ w ∧
      lP + u < 2 ^ w ∧ dst + u < 2 ^ w ∧ ends.Nodup ∧
      lasts.length = u ∧ πw.length = u ∧
      ∀ i < u, πw.getD i 0 < u ∧ lasts.getD i 0 = ends.getD (πw.getD i 0) 0⌝ *
    Assn.list eP ends * Assn.list lP lasts * Assn.free dst u
  post := fun (ends, lasts, πw, u) args v => ⨆ (eP : ℕ) (lP : ℕ) (dst : ℕ),
    ⌜args = [eP, lP, u, dst] ∧ v = 0⌝ *
    Assn.list eP ends * Assn.list lP lasts * Assn.list dst πw

/-- `find` of the word at position `j` of a list with distinct words returns `j`. -/
theorem l108_find_nodup {xs : List ℕ} (hnd : xs.Nodup) {j v : ℕ} (hj : j < xs.length)
    (hv : v ≤ xs.length) (hbefore : ∀ i < v, xs.getD i 0 ≠ xs.getD j 0)
    (hat : v < xs.length → xs.getD v 0 = xs.getD j 0) : v = j := by
  rcases Nat.lt_or_ge v j with h | h
  · have e := hat (by wr_omega)
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hj] at e
    exact absurd ((List.Nodup.getElem_inj_iff hnd).mp e) (by wr_omega)
  · rcases Nat.lt_or_ge j v with h' | h'
    · exact absurd rfl (hbefore j h')
    · wr_omega

/-- `l108PiW` meets `l108PiWSpec` in time `20 u² + 80 u + 20`, when `findP` is `find`. -/
theorem l108PiW_meets {w : ℕ} {p : Program} {f findP : ℕ}
    (hp : p.procs[f]? = some (l108PiW findP))
    (hfind : Meets w p findP ((findSpec w).withCost fun x _ => 20 * x.1.length + 20)) :
    Meets w p f ((l108PiWSpec w).withCost fun x _ =>
      20 * x.2.2.2 * x.2.2.2 + 80 * x.2.2.2 + 20) := by
  sep_enter ⟨ends, lasts, πw, u⟩ with hu hw heP hlP hdst hnd hll hπl hπ
  subst hu
  sep_apply (show Assn.free dst ends.length = Assn.list dst
      (πw.take 0 ++ (List.replicate ends.length 0).drop 0) by simp [Assn.free])
  sep_for (fun i (st : ℕ × ℕ) => ⟨[eP, lP, ends.length, dst, i, st.1, st.2],
    i ≤ ends.length, (20 * ends.length + 60) * (ends.length - i) + 2,
    [Assn.list eP ends, Assn.list lP lasts,
      Assn.list dst (πw.take i ++ (List.replicate ends.length 0).drop i)]⟩)
    with ⟨key0, j0⟩
  · obtain ⟨hπi, hli⟩ := hπ i hhi
    sep_step
    have hkey : lasts[i]'(by wr_omega) = ends.getD (πw.getD i 0) 0 := by
      rw [← List.getD_eq_getElem _ 0]; exact hli
    rw [hkey]
    sep_step from (ends, ends.getD (πw.getD i 0) 0) with hv1 hv2 hv3
    obtain rfl : j = πw.getD i 0 := l108_find_nodup hnd hπi hv1 hv2 hv3
    have hl : (πw.take i ++ (List.replicate ends.length 0).drop i).length = ends.length := by
      simp; wr_omega
    sep_step
    · exact set_take_append_drop (by wr_omega) (by simp; wr_omega)
        (by rw [List.getD_eq_getElem _ _ (by wr_omega)])
  · sep_run

/-! ## The matching of the transaction -/

/-- The words of a matching: `π i` for each `i`. -/
def l108PiWords {u : ℕ} (π : Equiv.Perm (Fin u)) : List ℕ :=
  List.ofFn fun i => (π i).1

/-- The first vertex of a path with a vertex is one of its vertices. -/
theorem l108_first_mem {P : Path} (h : P.verts ≠ []) : P.first ∈ P.verts := by
  unfold Path.first
  cases hv : P.verts with
  | nil => exact absurd hv h
  | cons a l => simp

/-- The first vertices of the blue radial paths `x, …, x + u - 1` are distinct. -/
theorem l108BlueEnds_nodup {S : Society} {t : ℕ} (cyl : BankedCylinder S t) {x u : ℕ}
    (h : x + u ≤ t / 2) : (l108BlueEnds cyl x u h).Nodup := by
  unfold l108BlueEnds
  refine List.nodup_ofFn.mpr fun j₁ j₂ e => ?_
  by_contra hne
  have hne' : (⟨x + j₁.1, by wr_omega⟩ : Fin (t / 2)) ≠ ⟨x + j₂.1, by wr_omega⟩ := by
    intro e'; apply hne; ext; have := congrArg Fin.val e'; simp at this; wr_omega
  have hd := cyl.hblue_disj _ _ hne'
  have hm : (cyl.blue ⟨x + j₁.1, by wr_omega⟩).first ∈ (cyl.blue ⟨x + j₁.1, by wr_omega⟩).verts :=
    l108_first_mem (cyl.blue_isPath _).1
  have hm' : (cyl.blue ⟨x + j₂.1, by wr_omega⟩).first ∈ (cyl.blue ⟨x + j₂.1, by wr_omega⟩).verts :=
    l108_first_mem (cyl.blue_isPath _).1
  rw [e] at hm
  exact Set.disjoint_left.mp hd hm hm'

/-- The last vertex of path `i` of the transaction is the first vertex of blue radial path
`x + π i`. -/
theorem l108_last_eq {S : Society} {t : ℕ} {cyl : BankedCylinder S t} {x : ℕ} {Q : Transaction}
    {π : Equiv.Perm (Fin (t / 32))} (hm : IsHitMatching cyl x Q π)
    (hlen : Q.paths.length = t / 32) (i : ℕ) (hi : i < t / 32) :
    (l108LastWords Q.paths).getD i 0 =
      (l108BlueEnds cyl x (t / 32) hm.1).getD ((l108PiWords π).getD i 0) 0 := by
  obtain ⟨hxu, hpairs⟩ := hm
  have h := List.getElem_of_eq hpairs (by simpa [hlen] using hi)
  simp only [List.getElem_map, bijectionPairs, List.getElem_ofFn, Prod.mk.injEq] at h
  have hπ := (π ⟨i, hi⟩).2
  have e1 : (l108PiWords π).getD i 0 = (π ⟨i, hi⟩).1 := by
    rw [List.getD_eq_getElem _ _ (by simp [l108PiWords]; wr_omega)]
    simp [l108PiWords]
  rw [e1, List.getD_eq_getElem _ _ (by simp [l108LastWords, hlen]; wr_omega),
    List.getD_eq_getElem _ _ (by simp [l108BlueEnds])]
  simp only [l108LastWords, List.getElem_map, l108BlueEnds, List.getElem_ofFn]
  exact h.2

/-- Logical index of `l108Pi`: the parent cylinder, the transaction and its matching. -/
structure L108PiIdx where
  S : Society
  t : ℕ
  cyl : BankedCylinder S t
  x : ℕ
  Q : Transaction
  π : Equiv.Perm (Fin (t / 32))

/-- The time of `l108Pi` for `u` paths. -/
def l108PiCost (u : ℕ) : ℕ :=
  20 * u * u + 200 * u + 200

/-- Write the first vertices of the blue radial paths `x, …, x + u - 1` at `hp`, the last vertices
of the paths of `Q` at `hp + u`, and the matching at `hp + 2u`, where `u = t / 32`. -/
wram_def l108Pi (endsP lastP piP : ℕ) (st, t, x, tx, hp) {
  u := t / 32
  b := 10 + 2 * t + t / 2 + x
  z1 := endsP(st, b, u, hp)
  z2 := lastP(tx, u, hp + u)
  z3 := piP(hp, hp + u, u, hp + u + u)
  return hp + u + u + u
}

/-- `l108Pi` reads the matching `π` of the transaction: it writes `l108PiWords π` at `hp + 2u`,
after two scratch lists. -/
def l108PiSpec (w : ℕ) : Spec L108PiIdx where
  pre := fun I args => ⨆ (st : ℕ) (tx : ℕ) (hp : ℕ),
    ⌜args = [st, I.t, I.x, tx, hp] ∧ 32 < 2 ^ w ∧ IsHitMatching I.cyl I.x I.Q I.π ∧
      I.Q.paths.length = I.t / 32 ∧ st + (encodeBankedCylinder I.cyl).length < 2 ^ w ∧
      tx + I.Q.encode.length < 2 ^ w ∧ hp + 3 * (I.t / 32) < 2 ^ w⌝ *
    Assn.list st (encodeBankedCylinder I.cyl) * Assn.list tx I.Q.encode *
    Assn.free hp (3 * (I.t / 32))
  post := fun I args v => ⨆ (st : ℕ) (tx : ℕ) (hp : ℕ) (ends : List ℕ) (lasts : List ℕ),
    ⌜args = [st, I.t, I.x, tx, hp] ∧ v = hp + 3 * (I.t / 32) ∧ ends.length = I.t / 32 ∧
      lasts.length = I.t / 32⌝ *
    Assn.list st (encodeBankedCylinder I.cyl) * Assn.list tx I.Q.encode *
    Assn.list hp ends * Assn.list (hp + I.t / 32) lasts *
    Assn.list (hp + 2 * (I.t / 32)) (l108PiWords I.π)

/-- `l108Pi` meets `l108PiSpec` in time `l108PiCost (t / 32)`. -/
theorem l108Pi_meets {w : ℕ} {p : Program} {f endsP lastP piP : ℕ}
    (hp : p.procs[f]? = some (l108Pi endsP lastP piP))
    (hends : Meets w p endsP ((writeEndsSpec w).withCost fun x _ => 25 * x.2.2 + 12))
    (hlast : Meets w p lastP ((l108LastsSpec w).withCost fun Ps _ => 60 * Ps.length + 20))
    (hpi : Meets w p piP ((l108PiWSpec w).withCost fun x _ =>
      20 * x.2.2.2 * x.2.2.2 + 80 * x.2.2.2 + 20)) :
    Meets w p f ((l108PiSpec w).withCost fun I _ => l108PiCost (I.t / 32)) := by
  sep_enter ⟨S, t, cyl, x, Q, π⟩ with hw hm hlen hst htx hhp
  have hxu := hm.1
  have hbok : ∀ j < t / 32, 10 + 2 * t + t / 2 + x + j < (encodeBankedCylinder cyl).length ∧
      (encodeBankedCylinder cyl).getD (10 + 2 * t + t / 2 + x + j) 0 <
        (encodeBankedCylinder cyl).length :=
    l108_blue_ends_ok cyl hxu
  have hbe := l108_blue_ends cyl hxu
  have hnd := l108BlueEnds_nodup cyl hxu
  have hBl : (l108BlueEnds cyl x (t / 32) hxu).length = t / 32 := by simp [l108BlueEnds]
  have hLl : (l108LastWords Q.paths).length = t / 32 := by simp [l108LastWords, hlen]
  have hPl : (l108PiWords π).length = t / 32 := by simp [l108PiWords]
  have henc : 11 + 5 * t ≤ (encodeBankedCylinder cyl).length := by
    show 11 + 5 * t ≤ (encParts cyl.l108Parts).length
    rw [encParts_length, cyl.l108Parts_length]
    wr_omega
  have hb : 10 + 2 * t + t / 2 + x < 2 ^ w := by wr_omega
  generalize hE : encodeBankedCylinder cyl = E at *
  sep_step
  sep_step
  rw [show 3 * (t / 32) = t / 32 + (t / 32 + t / 32) by wr_omega, Assn.free_add', Assn.free_add']
  sep_step from (E, 10 + 2 * t + t / 2 + x, t / 32)
  rw [hbe]
  sep_step from Q.paths
  sep_step from (l108BlueEnds cyl x (t / 32) hxu, l108LastWords Q.paths, l108PiWords π, t / 32)
  all_goals try (intro i hi
                 refine ⟨?_, l108_last_eq hm hlen i hi⟩
                 rw [List.getD_eq_getElem _ _ (by simp [l108PiWords]; wr_omega)]
                 simp [l108PiWords])
  subst hE
  rw [show hp_1 + t / 32 + t / 32 = hp_1 + 2 * (t / 32) by wr_omega]
  sep_step
  rw [hlen]
  unfold l108PiCost
  push_cast
  ring_nf
  wr_omega

end

end MinorDecomp

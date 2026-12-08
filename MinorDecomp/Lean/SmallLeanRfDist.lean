module

public import MinorDecomp.Lean.SmallLeanRfOrd
import MinorDecomp.Lean.TreeBranch
import MinorDecomp.Wram.FastArithHook

/-!
# The distances in the refinement (Lemma 15.13)

The search of Lemma 15.22 needs the distance matrix `slDM` of the tree decomposition. After a
refinement step of Lemma 15.13, the program must build it for the new tree.
Korhonen does not say how; any method in polynomial time is enough for his bound.

We use the order of the nodes. The nodes of the result are listed by depth, and each node `c > 0`
has its parent `P(c) < c` (`RfData.idxOf_par_lt`). So for `a < c` the path from `a` to `c` enters
`c` from `P(c)`, and `dist(a, c) = dist(a, P(c)) + 1` (`RfData.out_tdist_step`). The reason: if the
path entered `c` from a child `y` of `c`, then `a` would lie below `y`, so `a > c`
(`RfData.lt_of_below`). Filling the matrix in the order of `c` takes `O(|V(T)|²)` steps.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

namespace RfData

variable (x : RfData)

/-- The parent of the node `c` of the result, and `0` for `c = 0`. -/
noncomputable def rfP (c : ℕ) : ℕ :=
  if h : 0 < c ∧ c < x.ord.length then x.ord.idxOf (x.par (x.ord[c]'h.2)) else 0

lemma rfP_zero : x.rfP 0 = 0 := by simp [rfP]

lemma rfP_lt {c : ℕ} (hc : 0 < c) : x.rfP c < c := by
  unfold rfP
  split_ifs with h
  · exact x.idxOf_par_lt h.2 h.1
  · exact hc

lemma rfP_eq {c : ℕ} (hc : c < x.ord.length) (hc0 : 0 < c) :
    x.rfP c = x.ord.idxOf (x.par x.ord[c]) := by
  simp [rfP, hc, hc0]

lemma iterate_rfP_zero (m : ℕ) : x.rfP^[m] 0 = 0 :=
  Function.iterate_fixed x.rfP_zero m

/-- Going up from `y` to a node `c > 0` goes down in the order. -/
lemma iterate_rfP_lt (m y : ℕ) (h : 0 < x.rfP^[m + 1] y) : x.rfP^[m + 1] y < y := by
  induction m generalizing y with
  | zero =>
    simp only [zero_add, Function.iterate_one] at h ⊢
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [x.rfP_zero] at h; wr_omega
    · exact x.rfP_lt hy
  | succ m ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    have hp : 0 < x.rfP y := by
      rcases Nat.eq_zero_or_pos (x.rfP y) with h0 | h0
      · rw [h0, x.iterate_rfP_zero] at h; wr_omega
      · exact h0
    have hy : 0 < y := by
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · rw [x.rfP_zero] at hp; wr_omega
      · exact hy
    exact (ih _ h).trans (x.rfP_lt hy)

/-- `y` lies below `c` in the result: some iterate of the parent map takes `y` to `c`. -/
def Below (c y : ℕ) : Prop := ∃ m, x.rfP^[m + 1] y = c

lemma lt_of_below {c y : ℕ} (hc : 0 < c) (h : x.Below c y) : c < y := by
  obtain ⟨m, hm⟩ := h
  have := x.iterate_rfP_lt m y (by wr_omega)
  wr_omega

/-- The edges of the result join a node to its parent. -/
lemma out_adj_iff {a b : Fin x.out.k} (h : x.out.tree.Adj a b) :
    (0 < (b : ℕ) ∧ (a : ℕ) = x.rfP b) ∨ (0 < (a : ℕ) ∧ (b : ℕ) = x.rfP a) := by
  obtain ⟨-, e, he, hj⟩ := h
  obtain ⟨c, hc, hc0, rfl⟩ := x.mem_out_treeEdges.mp he
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h2
    exact Or.inl ⟨hc0, by rw [x.rfP_eq hc hc0]; exact h1.symm⟩
  · simp only at h1 h2
    subst h2
    exact Or.inr ⟨hc0, by rw [x.rfP_eq hc hc0]; exact h1.symm⟩

/-- A walk that starts below `c` and avoids `c` stays below `c`. -/
lemma below_of_walk {c : ℕ} {u v : Fin x.out.k} (w : x.out.tree.Walk u v) (hu : x.Below c u)
    (hc : c ∉ w.support.map Fin.val) : x.Below c v := by
  induction w with
  | nil => exact hu
  | @cons u u' v hadj w ih =>
    simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.mem_cons, not_or] at hc
    refine ih ?_ hc.2
    obtain ⟨m, hm⟩ := hu
    rcases x.out_adj_iff hadj with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨m + 1, by rw [Function.iterate_succ_apply, ← h]; exact hm⟩
    · rcases m with _ | m
      · exfalso
        apply hc.2
        have : (u' : ℕ) = c := by rw [h]; simpa using hm
        rw [← this]
        exact List.mem_map_of_mem w.start_mem_support
      · refine ⟨m, ?_⟩
        rw [Function.iterate_succ_apply] at hm
        rw [h]; exact hm

/-- **The distances in the result**: for `a < c`, the path from `a` to `c` enters `c` from its
parent, so `dist(a, c) = dist(a, P(c)) + 1`. -/
lemma out_tdist_step {a c : ℕ} (hc : c < x.ord.length) (hc0 : 0 < c) (ha : a < c) :
    x.out.tdist a c = x.out.tdist a (x.rfP c) + 1 := by
  have hT : x.out.tree.IsTree := x.out_tree.2.2
  have hk : x.out.k = x.ord.length := x.out_k
  have hp := x.rfP_lt hc0
  wr_set A : Fin x.out.k := ⟨a, by wr_omega⟩
  wr_set C : Fin x.out.k := ⟨c, by wr_omega⟩
  wr_set Q : Fin x.out.k := ⟨x.rfP c, by wr_omega⟩
  have hadj : x.out.tree.Adj C Q := by
    have hQ : Q = ⟨x.ord.idxOf (x.par x.ord[c]), by
        simpa using (x.idxOf_par_lt hc hc0).trans hc⟩ := Fin.ext (x.rfP_eq hc hc0)
    rw [hQ]
    exact x.out_adj_par hc hc0
  have e1 : x.out.tdist a c = x.out.tree.dist A C := x.out.tdist_fin A C
  have e2 : x.out.tdist a (x.rfP c) = x.out.tree.dist A Q := x.out.tdist_fin A Q
  rw [e1, e2]
  rcases hT.dist_eq_dist_add_one_of_adj A hadj with h | h
  · exact h
  · exfalso
    obtain ⟨p, hpp, -⟩ := hT.existsUnique_path C A
    have hCA : C ≠ A := fun e => by have := congrArg Fin.val e; simp [C, A] at this; wr_omega
    obtain ⟨y, hCy, p', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hCA p
    · have hlen := path_length_eq_dist hT hpp
      simp only [SimpleGraph.Walk.length_cons] at hlen
      have hcA : x.out.tree.dist C A = x.out.tree.dist A C := SimpleGraph.dist_comm
      by_cases hyQ : y = Q
      · subst hyQ
        have := SimpleGraph.dist_le p'
        have hQA : x.out.tree.dist Q A = x.out.tree.dist A Q := SimpleGraph.dist_comm
        wr_omega
      · have hb : x.Below c y := by
          rcases x.out_adj_iff hCy with ⟨-, h'⟩ | ⟨-, h'⟩
          · exact ⟨0, by simpa using h'.symm⟩
          · exact absurd (Fin.ext h') hyQ
        have hnot : c ∉ p'.support.map Fin.val := by
          intro hm
          obtain ⟨z, hz, hzc⟩ := List.mem_map.mp hm
          have hzC : z = C := Fin.ext hzc
          subst hzC
          exact (SimpleGraph.Walk.cons_isPath_iff _ _).mp hpp |>.2 hz
        have := x.lt_of_below hc0 (x.below_of_walk p' hb hnot)
        simp [A] at this
        wr_omega

end RfData

/-! ## The program -/

lemma getD_set_ne {l : List ℕ} {i j v : ℕ} (h : i ≠ j) : (l.set i v).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

lemma getD_set_self {l : List ℕ} {i v : ℕ} (h : i < l.length) : (l.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, h]

lemma idx_inj {L u v a b : ℕ} (h : u * L + v = a * L + b) (hv : v < L) (hb : b < L) :
    u = a ∧ v = b := by
  have h1 : (u * L + v) % L = v := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  have h2 : (a * L + b) % L = b := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have h3 : (u * L + v) / L = u := by
    rw [Nat.mul_comm, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hv, Nat.add_zero]
  have h4 : (a * L + b) / L = a := by
    rw [Nat.mul_comm, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hb, Nat.add_zero]
  rw [h] at h1 h3
  exact ⟨h3.symm.trans h4, h1.symm.trans h2⟩

namespace RfData

variable (x : RfData)

/-- The state of the matrix during row `c`: the diagonal is `0`, the entries of the nodes before
`c` are their distances, and so are the entries of `c` with the nodes before `a`. -/
def RfRowSt (c a : ℕ) (Mt : List ℕ) : Prop :=
  Mt.length = x.ord.length * x.ord.length ∧
  (∀ z < x.ord.length, Mt.getD (z * x.ord.length + z) 0 = 0) ∧
  (∀ u v, u < c → v < c → Mt.getD (u * x.ord.length + v) 0 = x.out.tdist u v) ∧
  ∀ u < a, Mt.getD (u * x.ord.length + c) 0 = x.out.tdist u c ∧
    Mt.getD (c * x.ord.length + u) 0 = x.out.tdist c u

lemma tdist_self_out (c : ℕ) : x.out.tdist c c = 0 := by
  unfold TreeDecomp.tdist; split_ifs <;> simp

lemma tdist_comm_out (a b : ℕ) : x.out.tdist a b = x.out.tdist b a := by
  unfold TreeDecomp.tdist
  split_ifs with h1 h2 h2
  · exact SimpleGraph.dist_comm
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · rfl

lemma rfRowSt_next {c : ℕ} {Mt : List ℕ} (hc : c < x.ord.length) (h : x.RfRowSt c c Mt) :
    x.RfRowSt (c + 1) 0 Mt := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun u v hu hv => ?_, fun u hu => absurd hu (Nat.not_lt_zero _)⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | hu <;>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
  · exact h3 u v hu hv
  · rw [hv]; exact (h4 u hu).1
  · rw [hu]; exact (h4 v hv).2
  · rw [hu, hv, h2 c hc, x.tdist_self_out]

lemma eq_slDM_of_rfRowSt {Mt : List ℕ} (h : x.RfRowSt x.ord.length 0 Mt) : Mt = x.out.slDM := by
  obtain ⟨h1, -, h3, -⟩ := h
  have hk := x.out_k
  apply List.ext_getElem (by rw [h1, TreeDecomp.length_slDM, hk])
  intro i hi hi'
  have hL : 0 < x.ord.length := x.ord_length_pos
  have hq : i / x.ord.length < x.ord.length := by
    rw [h1] at hi; exact Nat.div_lt_of_lt_mul hi
  have hr : i % x.ord.length < x.ord.length := Nat.mod_lt _ hL
  have e : i = i / x.ord.length * x.ord.length + i % x.ord.length := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod i _).symm
  have key : ∀ q r, q < x.out.k → r < x.out.k →
      x.out.slDM.getD (q * x.out.k + r) 0 = x.out.tdist q r := fun q r hq hr => by
    rw [List.getD_eq_getElem _ 0 (by rw [TreeDecomp.length_slDM]; wr_nlinarith)]
    exact x.out.getElem_slDM hq hr _
  rw [hk] at key
  have e3 := h3 _ _ hq hr
  rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hi', e, e3, key _ _ hq hr]

end RfData

/-- `rfDistRow` fills row and column `c` of the distance matrix at `M`: for `a < c` it sets
`dist(a, c) = dist(a, P(c)) + 1`, where `pc = P(c)`. -/
wram_def rfDistRow (M, L, c, pc) {
  for a in 0 .. c {
    v := mem[M + a * L + pc] + 1
    mem[M + a * L + c] := v
    mem[M + c * L + a] := v
    v := 0
  }
  return 0
}

/-- The spec of `rfDistRow` on `(x, c, Mt)`. -/
def rfDistRowSpec (_w : ℕ) : Spec (RfData × ℕ × List ℕ) where
  pre := fun (x, c, Mt) args => ⨆ (M : ℕ),
    ⌜args = [M, x.ord.length, c, x.rfP c] ∧ 0 < c ∧ c < x.ord.length ∧ x.RfRowSt c 0 Mt⌝ *
      Assn.list M Mt
  post := fun (x, c, _) args _ => ⨆ (M : ℕ) (Mt : List ℕ),
    ⌜args = [M, x.ord.length, c, x.rfP c] ∧ x.RfRowSt c c Mt⌝ * Assn.list M Mt

theorem rfDistRow_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some rfDistRow) :
    Meets w p f ((rfDistRowSpec w).withCost fun x _ => 50 * x.2.1 + 20) := by
  sep_enter ⟨x, c, Mt⟩ with hc0 hc hst
  have hT : x.out.tree.IsTree := x.out_tree.2.2
  have hk := x.out_k
  have hpc := x.rfP_lt hc0
  sep_for fun a (Q : List ℕ) => ⟨[M, x.ord.length, c, x.rfP c, a, 0], a ≤ c ∧ x.RfRowSt c a Q,
    40 * (c - a) + 5, [Assn.list M Q]⟩ with Q0
  · obtain ⟨h1, h2, h3, h4⟩ := hinv_1
    have hlL : a * x.ord.length + x.rfP c < Q0.length := by rw [h1]; wr_nlinarith
    have hl1 : a * x.ord.length + c < Q0.length := by rw [h1]; wr_nlinarith
    have hl2 : c * x.ord.length + a < Q0.length := by rw [h1]; wr_nlinarith
    have ev : Q0[a * x.ord.length + x.rfP c] = x.out.tdist a (x.rfP c) := by
      rw [← List.getD_eq_getElem _ 0]; exact h3 a _ hhi hpc
    have hstep := x.out_tdist_step hc hc0 hhi
    have hb : x.out.tdist a (x.rfP c) < x.ord.length := by
      have := x.out.tdist_lt hT a (x.rfP c) (by rw [hk]; exact x.ord_length_pos)
      rw [hk] at this; exact this
    sep_step
    sep_step
    sep_step
    sep_run
    subst hv
    rw [ev]
    refine ⟨by simp [h1], fun z hz => ?_, fun u v hu hv => ?_, fun u hu => ?_⟩
    · rw [getD_set_ne, getD_set_ne, h2 z hz]
      · intro e; have := idx_inj e (by wr_omega) (by wr_omega); wr_omega
      · intro e; have := idx_inj e (by wr_omega) (by wr_omega); wr_omega
    · rw [getD_set_ne, getD_set_ne, h3 u v hu hv]
      · intro e; have := idx_inj e (by wr_omega) (by wr_omega); wr_omega
      · intro e; have := idx_inj e (by wr_omega) (by wr_omega); wr_omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
      · obtain ⟨g1, g2⟩ := h4 u hu
        constructor
        · rw [getD_set_ne, getD_set_ne, g1]
          · intro e; have := idx_inj e (by wr_omega) (by wr_omega); wr_omega
          · intro e; have := idx_inj e (by wr_omega) (by wr_omega); wr_omega
        · rw [getD_set_ne, getD_set_ne, g2]
          · intro e; have := idx_inj e (by wr_omega) (by wr_omega); wr_omega
          · intro e; have := idx_inj e (by wr_omega) (by wr_omega); wr_omega
      · constructor
        · rw [getD_set_ne, getD_set_self (by simpa using hl1), ← hstep]
          intro e; have := idx_inj e (by wr_omega) (by wr_omega); wr_omega
        · rw [getD_set_self (by simpa using hl2), ← hstep, x.tdist_comm_out]
  · sep_run

lemma RfData.rfRowSt_one (x : RfData) :
    x.RfRowSt 1 0 (List.replicate (x.ord.length * x.ord.length) 0) := by
  refine ⟨by simp, fun z _ => by simp [List.getD_eq_getElem?_getD], fun u v hu hv => ?_,
    fun u hu => absurd hu (Nat.not_lt_zero _)⟩
  rw [show u = 0 by wr_omega, show v = 0 by wr_omega, x.tdist_self_out]
  simp [List.getD_eq_getElem?_getD]

/-- `rfDist` fills the distance matrix of the result at `M`, row by row in the order of the
nodes. The list `ord` is at `od`, the positions in it at `ps`, and the marks of the kept nodes at
`kp`. -/
wram_def rfDist (po row : ℕ) (dm, K, t1, t2, kp, od, ps, L, M) {
  for c in 1 .. L {
    q := mem[od + c]
    pp := po(dm, K, t1, t2, kp, q)
    pc := mem[ps + pp]
    z := row(M, L, c, pc)
    q := 0
    pp := 0
    pc := 0
    z := 0
  }
  return 0
}

/-- The spec of `rfDist` on `x`. -/
def rfDistSpec (w : ℕ) : Spec RfData where
  pre := fun x args => ⨆ (dm : ℕ) (kp : ℕ) (od : ℕ) (ps : ℕ) (M : ℕ),
    ⌜args = [dm, x.D.k, x.t₁, x.t₂, kp, od, ps, x.ord.length, M] ∧ RfWords w x.G.n x.D.k⌝ *
      Assn.list dm x.D.slDM * Assn.list kp x.keptL *
      Assn.list od (rfPad x.ord (x.D.k + x.D.k + 1)) *
      Assn.list ps (rfPos x.ord (x.D.k + x.D.k + 1)) *
      Assn.list M (List.replicate (x.ord.length * x.ord.length) 0)
  post := fun x args _ => ⨆ (dm : ℕ) (kp : ℕ) (od : ℕ) (ps : ℕ) (M : ℕ),
    ⌜args = [dm, x.D.k, x.t₁, x.t₂, kp, od, ps, x.ord.length, M]⌝ *
      Assn.list dm x.D.slDM * Assn.list kp x.keptL *
      Assn.list od (rfPad x.ord (x.D.k + x.D.k + 1)) *
      Assn.list ps (rfPos x.ord (x.D.k + x.D.k + 1)) * Assn.list M x.out.slDM

/-- The cost of `rfDist`: `|ord|` rows, each with one scan for the parent. -/
def rfDistCost (K L : ℕ) : ℕ := L * (320 * (K + K + 1) + 50 * L + 160) + 30

theorem rfDist_meets {w : ℕ} {p : Program} {f po row : ℕ}
    (hp : p.procs[f]? = some (rfDist po row))
    (hpo : Meets w p po ((rfParOfSpec w).withCost fun x _ => 320 * (x.1.D.k + x.1.D.k + 1) + 40))
    (hrow : Meets w p row ((rfDistRowSpec w).withCost fun x _ => 50 * x.2.1 + 20)) :
    Meets w p f ((rfDistSpec w).withCost fun x _ => rfDistCost x.D.k x.ord.length) := by
  sep_enter x with hwd
  have hfit := hwd.2
  have hL := x.ord.length_pos_of_mem x.root_mem_ord
  have hLN : x.ord.length ≤ x.D.k + x.D.k + 1 := by
    rw [← x.ordPre_full]; exact x.length_ordPre_le _ _
  obtain ⟨W, hW⟩ : ∃ W, 320 * (x.D.k + x.D.k + 1) + 50 * x.ord.length = W := ⟨_, rfl⟩
  unfold rfDistCost
  rw [show 320 * (x.D.k + x.D.k + 1) + 50 * x.ord.length + 160 = W + 160 by wr_omega]
  sep_for fun c (Q : List ℕ) => ⟨[dm, x.D.k, x.t₁, x.t₂, kp, od, ps, x.ord.length, M, c,
      0, 0, 0, 0], 1 ≤ c ∧ c ≤ x.ord.length ∧ x.RfRowSt c 0 Q,
    (W + 140) * (x.ord.length - c) + 10,
    [Assn.list dm x.D.slDM, Assn.list kp x.keptL,
      Assn.list od (rfPad x.ord (x.D.k + x.D.k + 1)),
      Assn.list ps (rfPos x.ord (x.D.k + x.D.k + 1)), Assn.list M Q]⟩ with Q0
  · have hc : c < x.ord.length := hhi
    have hc0 : 0 < c := by wr_omega
    have hlo' : c < (rfPad x.ord (x.D.k + x.D.k + 1)).length := by
      rw [length_rfPad hLN]; wr_omega
    have eq : (rfPad x.ord (x.D.k + x.D.k + 1))[c] = x.ord[c] := by
      simp [rfPad, List.getElem_append_left hc]
    obtain ⟨hanc, hkp, -⟩ := x.par_spec (x.ord_get_lt hc hc0)
    have hpm : x.par x.ord[c] ∈ x.ord := x.mem_ord.mpr ⟨x.anc_lt hanc, hkp⟩
    have hpl : x.par x.ord[c] < (rfPos x.ord (x.D.k + x.D.k + 1)).length := by
      rw [length_rfPos]; exact x.anc_lt hanc
    have ep : (rfPos x.ord (x.D.k + x.D.k + 1))[x.par x.ord[c]] = x.rfP c := by
      simp [rfPos, hpm, x.rfP_eq hc hc0]
    have h1 : (W + 140) * (x.ord.length - c) = (W + 140) * (x.ord.length - (c + 1)) +
        (W + 140) := by
      rw [show x.ord.length - c = x.ord.length - (c + 1) + 1 by wr_omega, Nat.mul_add, Nat.mul_one]
    sep_step
    rw [eq] at hq
    subst hq
    sep_step from ((x, x.ord[c]) : RfData × ℕ)
    subst hpp
    sep_step
    rw [ep] at hpc
    subst hpc
    sep_step from ((x, c, Q0) : RfData × ℕ × List ℕ)
    sep_step
    sep_run
    exact x.rfRowSt_next hc (by assumption)
  · have e := x.eq_slDM_of_rfRowSt hinv_2
    subst e
    sep_run
  · exact x.rfRowSt_one

end MinorDecomp

module

public import MinorDecomp.Nest.Lemma108SplitB
public import MinorDecomp.Nest.Lemma108SplitA
public import MinorDecomp.Nest.Lemma108LegsMath
public import MinorDecomp.Nest.L108Out
import MinorDecomp.Wram.FastArithHook

/-!
# The time of the separation and of the side cuts

The time and memory of `splitEntry` must be linear in `s = |S| + |state|` at fixed `p, B, x`. The
steps S5 and S6 read the cuts of the gap radial paths from the drawing, and spend time on each leg
in proportion to its cut. Here we bound these sums by the words of the input of Lemma 10.7: a cut is
an index on a radial path, the radial path is a part of the cylinder, and the cylinder is a part of
the input.

* `l108Cyl_ray_le`: a radial path has at most as many vertices as its cylinder has words.
* `Lemma107PlanarInput.nG_le`, `cut_word_lt`: an opening has at most `K` gap radial paths, and each
  cut word of the drawing is less than the length of the input.
* `l108SepCost_le`, `l108SideCutB_le`: the time of S5 and of S6, in the size of the graph, the words
  of the input and of the drawing, and `B, x, t`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## A radial path is shorter than its cylinder -/

/-- **A radial path has at most as many vertices as its cylinder has words**: the vertices of the
radial paths are a part of the cylinder. -/
theorem l108Cyl_ray_le {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
    (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {K : ℕ} (P : Fin K → Path) (k : Fin K) :
    (P k).verts.length ≤ (encodeCylinder T hR arcChoice hN P).length := by
  have hL := l108Cyl_enc_eq T hR arcChoice hN P
  simp only at hL
  have hl := congrArg List.length hL
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  have hk : (P k).verts.length ≤ (List.ofFn fun k => (P k).verts).flatten.length := by
    rw [List.length_flatten]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨(P k).verts, by simp, rfl⟩)
  wr_omega

/-- A sum over `j < k` of `a f(j) + b` is at most `k (a M + b)` when each `f j ≤ M`. -/
theorem l108_range_sum_le (k a b M : ℕ) (f : ℕ → ℕ) (hf : ∀ j < k, f j ≤ M) :
    ((List.range k).map fun j => a * f j + b).sum ≤ k * (a * M + b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 := ih (fun j hj => hf j (by wr_omega))
    have h2 := Nat.mul_le_mul_left a (hf k (by wr_omega))
    rw [Nat.succ_mul]
    wr_omega

/-! ## The cuts in the words of the drawing -/

namespace Lemma107PlanarInput

variable {D : ℕ → ℕ} {J : Lemma107PlanarInput} (d : J.Drawing D)

/-- **An opening has at most `K` gap radial paths**, since its gap radial paths are increasing. -/
theorem nG_le (hJ : J.Pre D) (o : Fin BandKind.planar.openings) : J.nG o ≤ J.K := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hgap, -⟩ := hJ
  simpa using Fintype.card_le_of_injective _ (hgap o).injective

/-- The number of gap radial paths of opening `o` is the length of part `5 + o` of the input. -/
theorem gap_count (o : Fin BandKind.planar.openings) :
    partStart J.parts (6 + o.1) - partStart J.parts (5 + o.1) = J.nG o := by
  have ho := o.2
  simp only [BandKind.openings] at ho
  rw [show 6 + o.1 = 5 + o.1 + 1 by wr_omega, partStart_succ _ (by rw [parts_length']; wr_omega),
    parts_getD_gap]
  simp

/-- **A cut word of the drawing is less than the length of the input**: the cut is an index on
a radial path (`join_lt_cut`), and the radial path is shorter than the cylinder, a part of the
input. -/
theorem cut_word_lt (o : Fin BandKind.planar.openings) (k : Fin (J.nG o)) :
    (encParts d.parts).getD (partStart d.parts (4 + o.1) + k.1) 0 < J.enc.length := by
  have hw := words_getD_cut d o k
  unfold BandSphereData.words at hw
  rw [hw]
  have h1 := (d.join_lt_cut o k).2
  have h2 := l108Cyl_ray_le J.T J.hR J.arcChoice J.hN J.P (J.gap o k)
  have h3 := cyl_le_enc (J := J)
  wr_omega

/-- The guards are a part of the input. -/
theorem guards_le : (Transaction.mk J.Gd).encode.length ≤ J.enc.length := by
  have h := partStart_add_le J.parts (i := 2) (by rw [parts_length']; wr_omega)
  have h2 : J.parts.getD 2 [] = (Transaction.mk J.Gd).encode := rfl
  rw [h2] at h
  unfold enc
  wr_omega

/-- **The time of the legs of opening `o`**: at most `nG o` times the length of the input. -/
theorem legsCost_le (o : Fin BandKind.planar.openings) :
    l108LegsCost (encParts d.parts) (partStart d.parts (4 + o.1))
        (partStart J.parts (6 + o.1) - partStart J.parts (5 + o.1)) ≤
      J.nG o * (60 * J.enc.length + 150) + 20 := by
  unfold l108LegsCost l108LegsS
  rw [gap_count]
  have h := l108_range_sum_le (J.nG o) 60 141 J.enc.length
    (fun j => (encParts d.parts).getD (partStart d.parts (4 + o.1) + j) 0)
    (fun j hj => (cut_word_lt d o ⟨j, hj⟩).le)
  rw [show J.nG o * (60 * J.enc.length + 150) = J.nG o * (60 * J.enc.length + 141) +
    9 * J.nG o by ring]
  wr_omega

/-- **The time of the red legs of opening `o`** in the network of a fan. -/
theorem red_cost_le (a : L108FanArg) (o : Fin BandKind.planar.openings) (hD : a.lsD = d.parts)
    (hJ : a.lsJ = J.parts) (ho : a.o = o.1) :
    a.red.cost a.red.nk ≤ J.nG o * (100 * J.enc.length + 250) := by
  have hnk : a.red.nk = J.nG o := by
    show partStart a.lsJ (6 + a.o) - partStart a.lsJ (5 + a.o) = _
    rw [hJ, ho, gap_count]
  rw [hnk]
  unfold L108RedArg.cost
  refine l108_range_sum_le _ 100 250 _ _ (fun j hj => ?_)
  show (encParts a.lsD).getD (partStart a.lsD (4 + a.o) + j) 0 ≤ _
  rw [hD, ho]
  exact (cut_word_lt d o ⟨j, hj⟩).le

/-- The red legs: the number of legs is the number of gap radial paths. -/
theorem red_nk (a : L108FanArg) (o : Fin BandKind.planar.openings) (hJ : a.lsJ = J.parts)
    (ho : a.o = o.1) : a.red.nk = J.nG o := by
  show partStart a.lsJ (6 + a.o) - partStart a.lsJ (5 + a.o) = _
  rw [hJ, ho, gap_count]

end Lemma107PlanarInput

/-- The boundary cycle of an opening is a slice of the words of the drawing. -/
theorem l108RimW_length_le (DW : List ℕ) (o x : ℕ) : (l108RimW DW o x).length ≤ DW.length := by
  unfold l108RimW
  simp only [List.length_take, List.length_drop]
  wr_omega

/-! ## The time of S5 and S6 -/

/-- **The time of the separation (S5)**: the legs, the cut of the network and the sides, for `t`
radial paths, `E` words of the input and `W` words of the drawing. -/
theorem l108SepCost_le (s : L108SepArg) (hJ : s.dr.pc.in107.Pre s.D) :
    l108SepCost s [] ≤
      2 * (s.dr.pc.in107.K * (60 * s.dr.pc.in107.enc.length + 150)) +
        1500 * ((2 * s.B - 1) * (s.I.S.graph.n + s.I.S.graph.m)) + 600 * s.I.S.graph.n +
        900 * s.I.S.graph.m + 120 * (encParts s.d.parts).length + 140 * (2 * s.B - 1) +
        60 * s.x + 4000 := by
  have h0 := Lemma107PlanarInput.legsCost_le s.d ⟨0, by decide⟩
  have h1 := Lemma107PlanarInput.legsCost_le s.d ⟨1, by decide⟩
  have g0 := Lemma107PlanarInput.nG_le hJ ⟨0, by decide⟩
  have g1 := Lemma107PlanarInput.nG_le hJ ⟨1, by decide⟩
  simp only [Nat.add_zero, Nat.reduceAdd] at h0 h1
  have m0 := Nat.mul_le_mul_right (60 * s.dr.pc.in107.enc.length + 150) g0
  have m1 := Nat.mul_le_mul_right (60 * s.dr.pc.in107.enc.length + 150) g1
  have hkm := l108Keep_m_le s.I.S.graph (SplitInput.Drawn.netME s.dr s.d)
  have hdp := Flow.disjointPathsCost_le s.I.S.graph.n
    (l108Keep s.I.S.graph (SplitInput.Drawn.netME s.dr s.d)).m (2 * s.B - 1)
  have hkk := Nat.mul_le_mul_left (2 * s.B - 1) (Nat.add_le_add_left hkm s.I.S.graph.n)
  have r0 := l108RimW_length_le (encParts s.d.parts) 0 s.x
  have r1 := l108RimW_length_le (encParts s.d.parts) 1 s.x
  unfold l108SepCost l108NetMCost l108CutCost Wram.incBuildCost Wram.componentsCost
  simp only
  wr_omega

/-- **The time of the side cut (S6)** of side `c`: the guard test, the network of the fan and the
fan cut. -/
theorem l108SideCutB_le (s : L108SepArg) (hJ : s.dr.pc.in107.Pre s.D) (c : Fin 2) :
    l108SideCutB s c ≤
      s.dr.pc.in107.K * (100 * s.dr.pc.in107.enc.length + 259) +
        120 * s.dr.pc.in107.enc.length + 600 * s.I.S.graph.n + 800 * s.I.S.graph.m +
        30 * (2 * s.B - 1) + 2000 +
        (2 * s.B - 1) * (1500 * ((2 * s.B - 1 + 1) * (s.I.S.graph.n + s.I.S.graph.m) + 1) +
          47 * s.I.S.graph.n + 47 * (2 * s.B - 1) + 70 * s.I.S.graph.m + 300) := by
  have hr := Lemma107PlanarInput.red_cost_le s.d
    ⟨s.I.S.graph, s.d.parts, s.dr.pc.in107.parts, [], [], s.x, s.I.t, c.1,
      l108RedLo s.I.t s.x s.dr.pc.shift c.1, 0, 0⟩ c rfl rfl rfl
  have hk := Lemma107PlanarInput.red_nk (J := s.dr.pc.in107)
    ⟨s.I.S.graph, s.d.parts, s.dr.pc.in107.parts, [], [], s.x, s.I.t, c.1,
      l108RedLo s.I.t s.x s.dr.pc.shift c.1, 0, 0⟩ c rfl rfl
  have hg := Lemma107PlanarInput.nG_le hJ c
  have hm := Nat.mul_le_mul_right (100 * s.dr.pc.in107.enc.length + 250) hg
  have hG : (Transaction.mk s.dr.pc.guardPaths).encode.length ≤ s.dr.pc.in107.enc.length :=
    Lemma107PlanarInput.guards_le (J := s.dr.pc.in107)
  rw [show s.dr.pc.in107.K * (100 * s.dr.pc.in107.enc.length + 259) =
    s.dr.pc.in107.K * (100 * s.dr.pc.in107.enc.length + 250) + 9 * s.dr.pc.in107.K by ring]
  unfold l108SideCutB Wram.incBuildCost Wram.componentsCost
  wr_omega

/-- The time of the separation (S5) of a planar choice. -/
theorem l108SepCost_pc_le {p B x : ℕ} {D : ℕ → ℕ} {I : SplitInput p B x (lemma108M D p B)}
    (pc : I.PlanarChoice (max (D p) p * x)) (d : pc.in107.Drawing D) (T : ℕ) :
    l108SepCost (pc.sepArg d T) [] ≤
      2 * (I.t * (60 * pc.in107.enc.length + 150)) +
        1500 * ((2 * B - 1) * (I.S.graph.n + I.S.graph.m)) + 600 * I.S.graph.n +
        900 * I.S.graph.m + 120 * (encParts d.parts).length + 140 * (2 * B - 1) + 60 * x + 4000 :=
  l108SepCost_le (pc.sepArg d T) (pc.in107_pre rfl rfl)

/-- The time of the side cut (S6) of a planar choice. -/
theorem l108SideCutB_pc_le {p B x : ℕ} {D : ℕ → ℕ} {I : SplitInput p B x (lemma108M D p B)}
    (pc : I.PlanarChoice (max (D p) p * x)) (d : pc.in107.Drawing D) (T : ℕ) (c : Fin 2) :
    l108SideCutB (pc.sepArg d T) c ≤
      I.t * (100 * pc.in107.enc.length + 259) + 120 * pc.in107.enc.length + 600 * I.S.graph.n +
        800 * I.S.graph.m + 30 * (2 * B - 1) + 2000 +
        (2 * B - 1) * (1500 * ((2 * B - 1 + 1) * (I.S.graph.n + I.S.graph.m) + 1) +
          47 * I.S.graph.n + 47 * (2 * B - 1) + 70 * I.S.graph.m + 300) :=
  l108SideCutB_le (pc.sepArg d T) (pc.in107_pre rfl rfl) c

/-! ## Bounds in two numbers

The time and memory of each phase are bounded in two numbers: `P`, which bounds the numbers that
depend only on `p, B, x` (such as `t ≤ x²`, `2B` and the factor `c (p, x)` of Lemma 10.7), and
`N = s + 1`, which bounds the sizes. Each bound has the form `a P^i N` with `i ≤ 3`. -/

/-- `a b ≤ c (P Y)` from `a ≤ P` and `b ≤ c Y`. -/
theorem l108_mulP {a b c P Y : ℕ} (ha : a ≤ P) (hb : b ≤ c * Y) : a * b ≤ c * (P * Y) :=
  (Nat.mul_le_mul ha hb).trans (le_of_eq (by ring))

/-- `N ≤ P N ≤ P (P N) ≤ P (P (P N))` for `P ≥ 1`. -/
theorem l108_chain {P N : ℕ} (hP : 1 ≤ P) :
    N ≤ P * N ∧ P * N ≤ P * (P * N) ∧ P * (P * N) ≤ P * (P * (P * N)) :=
  ⟨Nat.le_mul_of_pos_left _ hP, Nat.le_mul_of_pos_left _ hP, Nat.le_mul_of_pos_left _ hP⟩

/-- The room of the input of Lemma 10.7. -/
theorem l108_roomB_le {S0 Qe r t P N : ℕ} (hS : S0 ≤ N) (hQ : Qe ≤ 5 * N) (hr : r ≤ P)
    (ht : t ≤ P) (hP : 1 ≤ P) (hN : 1 ≤ N) : l108RoomB S0 Qe r t ≤ 60 * (P * N) := by
  have h1 : r * (Qe + 2) ≤ 7 * (P * N) := l108_mulP hr (by wr_omega)
  have h3 : P ≤ P * N := Nat.le_mul_of_pos_right _ hN
  obtain ⟨h2, -, -⟩ := l108_chain (N := N) hP
  unfold l108RoomB l108TxB
  wr_omega

/-- **The memory of phase A.** -/
theorem l108_needA_le {u r t S0 Qe cc P N : ℕ} (hS : S0 ≤ N) (hQ : Qe ≤ 5 * N) (hu : u ≤ P)
    (hr : r ≤ P) (ht : t ≤ P) (hc : cc ≤ P) (hP : 1 ≤ P) (hN : 1 ≤ N) :
    l108NeedA u r t S0 Qe cc ≤ 140 * (P * (P * N)) := by
  have hR := l108_roomB_le hS hQ hr ht hP hN
  have h3 : P ≤ P * N := Nat.le_mul_of_pos_right _ hN
  obtain ⟨h2, h4, -⟩ := l108_chain (N := N) hP
  have h1 : cc * (l108RoomB S0 Qe r t + 1) ≤ 61 * (P * (P * N)) := l108_mulP hc (by wr_omega)
  unfold l108NeedA
  wr_omega

/-- **The time of phase A.** -/
theorem l108_costA_le {u r t x S0 Qe cc P N : ℕ} (hS : S0 ≤ N) (hQ : Qe ≤ 5 * N) (hu : u ≤ P)
    (hr : r ≤ P) (ht : t ≤ P) (hx : x ≤ P) (hc : cc ≤ P) (hP : 1 ≤ P) (hN : 1 ≤ N) :
    l108CostA u r t x S0 Qe cc ≤ 12000 * (P * (P * N)) := by
  have hR := l108_roomB_le hS hQ hr ht hP hN
  have h3 : P ≤ P * N := Nat.le_mul_of_pos_right _ hN
  obtain ⟨h2, h4, -⟩ := l108_chain (N := N) hP
  have h1 : cc * (l108RoomB S0 Qe r t + 1) ≤ 61 * (P * (P * N)) := l108_mulP hc (by wr_omega)
  have hrq : r * (Qe + 2) ≤ 7 * (P * N) := l108_mulP hr (by wr_omega)
  have huu : u * u ≤ P * (P * N) := (Nat.mul_le_mul hu hu).trans (Nat.mul_le_mul_left _ h3)
  have h20 : 20 * u * u ≤ 20 * (P * (P * N)) := by rw [Nat.mul_assoc]; wr_omega
  have h50 : 50 * u * u ≤ 50 * (P * (P * N)) := by rw [Nat.mul_assoc]; wr_omega
  unfold l108CostA l108PiCost l108TxB
  wr_omega

namespace L108SplitBArg

variable {D : ℕ → ℕ} (A : L108SplitBArg D)

/-- **The memory of phase B.** -/
theorem need_le {P N : ℕ} (hP : 1 ≤ P) (hN : 1 ≤ N) (hn : A.I.S.graph.n ≤ N)
    (hm : A.I.S.graph.m ≤ N) (hk : 2 * A.B ≤ P) : A.need ≤ 300 * (P * N) := by
  obtain ⟨h2, -, -⟩ := l108_chain (N := N) hP
  have h3 : P ≤ P * N := Nat.le_mul_of_pos_right _ hN
  have hf : (2 * A.B - 1) * (14 * A.I.S.graph.n + 5) ≤ 19 * (P * N) :=
    l108_mulP (by wr_omega) (by wr_omega)
  simp only [L108SplitBArg.need, L108SplitBArg.SR, l108SideRoom, l108ArmRoom, l108FanRoom, l108MinRoom,
    Flow.flowSpace, l108SepRoom, l108CutRoom, l108PreSideRoom]
  wr_omega

/-- **The time of phase B**, for `E` words of the input of Lemma 10.7 and `W` of the drawing. -/
theorem cost_le {P N : ℕ} (hP : 1 ≤ P) (hN : 1 ≤ N) (hn : A.I.S.graph.n ≤ N)
    (hm : A.I.S.graph.m ≤ N) (hk : 2 * A.B ≤ P) (hx : A.x ≤ P) (ht : A.I.t ≤ P)
    (hE : A.pc.in107.enc.length ≤ 60 * (P * N))
    (hW : (encParts A.d.parts).length ≤ 140 * (P * (P * N))) :
    A.cost ≤ 100000 * (P * (P * N)) := by
  obtain ⟨h2, h4, -⟩ := l108_chain (N := N) hP
  have h3 : P ≤ P * N := Nat.le_mul_of_pos_right _ hN
  have hs := l108SepCost_pc_le A.pc A.d (l108SepRoom A.I.S.graph.n A.I.S.graph.m)
  have h0 := l108SideCutB_pc_le A.pc A.d A.SR 0
  have h1 := l108SideCutB_pc_le A.pc A.d A.SR 1
  have e1 : A.I.t * (60 * A.pc.in107.enc.length + 150) ≤ 3750 * (P * (P * N)) :=
    l108_mulP ht (by wr_omega)
  have e2 : (2 * A.B - 1) * (A.I.S.graph.n + A.I.S.graph.m) ≤ 2 * (P * N) :=
    l108_mulP (by wr_omega) (by wr_omega)
  have e3 : A.I.t * (100 * A.pc.in107.enc.length + 259) ≤ 6300 * (P * (P * N)) :=
    l108_mulP ht (by wr_omega)
  have e4 : (2 * A.B - 1 + 1) * (A.I.S.graph.n + A.I.S.graph.m) ≤ 2 * (P * N) :=
    l108_mulP (by wr_omega) (by wr_omega)
  have e5 : (2 * A.B - 1) * (1500 * ((2 * A.B - 1 + 1) * (A.I.S.graph.n + A.I.S.graph.m) + 1) +
      47 * A.I.S.graph.n + 47 * (2 * A.B - 1) + 70 * A.I.S.graph.m + 300) ≤
      5000 * (P * (P * N)) := l108_mulP (by wr_omega) (by wr_omega)
  have hf : (2 * A.B - 1) * (14 * A.I.S.graph.n + 5) ≤ 19 * (P * N) :=
    l108_mulP (by wr_omega) (by wr_omega)
  simp only [L108SplitBArg.cost, L108SplitBArg.SR, l108SideRoom, l108ArmRoom, l108FanRoom, l108MinRoom,
    Flow.flowSpace, l108SepRoom, l108CutRoom, l108PreSideRoom] at hs h0 h1 ⊢
  wr_omega

end L108SplitBArg

/-- **The time and memory of phase C**, for the factor `cc` of Lemma 10.7, `E` words of the input
of Lemma 10.7, `W` of the drawing, `A` of the assignment and `S0` of the state. -/
theorem l108_phaseC_le {cc E W A S0 P N : ℕ} (hc : cc ≤ P) (hE : E ≤ 60 * (P * N))
    (hW : W ≤ 140 * (P * (P * N))) (hA : A ≤ 8 * (P * N)) (hS : S0 ≤ N) (hP : 1 ≤ P)
    (hN : 1 ≤ N) :
    cc * (E + W + A + 1) + l108OutMem S0 W (cc * (E + W + A + 1)) ≤ 1000 * (P * (P * (P * N))) ∧
    cc * (E + W + A + 1) + l108OutCost S0 E W A (cc * (E + W + A + 1)) + 100 ≤
      250000 * (P * (P * (P * N))) := by
  obtain ⟨h2, h4, h5⟩ := l108_chain (N := N) hP
  have h1 : cc * (E + W + A + 1) ≤ 210 * (P * (P * (P * N))) := l108_mulP hc (by wr_omega)
  unfold l108OutMem l108OutCost
  constructor <;> wr_omega

end

end MinorDecomp

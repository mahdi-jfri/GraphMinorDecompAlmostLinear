module

public import MinorDecomp.Nest.Lemma108SepTop
public import MinorDecomp.Nest.Lemma108AsgW
public import MinorDecomp.Nest.Lemma108SplitA
public import MinorDecomp.Nest.Lemma107BandResult
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase B of `splitEntry`, second half: the cuts and the assignment

After S5 has found the separation `Z` and the sides before the fans, the split cuts each side
(S6) and writes the assignment (S7): the list of the deleted set `Z₂` and the
opening of each vertex.

* `l108SideCutCost_le`: the time of `l108SideCut` is at most `l108SideCutB`, which does not depend
  on the list of `Z` or on the side.
* `l108SplitB2` calls `l108SideCut` for both sides, each with a fresh tank, then `l108Asg`. It
  writes the place and the length of the assignment at `rec`.
* `l108SplitB2_meets`: the program meets `l108SplitB2Spec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

/-- The drawn rectangle of a planar choice for the width `max (D p, p) x` and a drawing of its
input of Lemma 10.7. -/
noncomputable def PlanarChoice.drawn (pc : I.PlanarChoice (max (D p) p * x))
    (d : pc.in107.Drawing D) : I.Drawn D :=
  ⟨pc, d.toPicture (I.rotRay_isRays pc.shift),
    d.bandChildren I.cyl.hCyl (I.rotRay_isRays pc.shift) pc.gap_strictMono⟩

/-- The input of `l108Sep` and `l108SideCut` in phase B, with a tank of `T` words. -/
noncomputable def PlanarChoice.sepArg (pc : I.PlanarChoice (max (D p) p * x))
    (d : pc.in107.Drawing D) (T : ℕ) : L108SepArg :=
  ⟨p, B, x, M, I, D, pc.drawn d, d, I.cyl.ht_pos, I.rotRay_isRays pc.shift, rfl, T⟩

end SplitInput

/-- The room of `l108Sep`, as the program computes it. -/
theorem l108SepRoom_eq (n m : ℕ) : l108SepRoom n m = 27 * n + 15 * m + 11 := by
  unfold l108SepRoom l108CutRoom l108PreSideRoom; wr_omega

/-- The room of `l108SideCut`, as the program computes it. -/
theorem l108SideRoom_eq (n m k : ℕ) :
    l108SideRoom n m k = 10 * n + 14 * m + 6 + k * (14 * n + 5) := by
  unfold l108SideRoom l108ArmRoom l108FanRoom l108MinRoom Flow.flowSpace; wr_omega

/-- The time of `l108SideCut`, for any separation and any list of at most `k` deleted vertices:
the guard test, the network of the fan and the fan cut. -/
noncomputable def l108SideCutB (s : L108SepArg) (c : Fin 2) : ℕ :=
  80 * s.I.S.graph.n + 120 * (Transaction.mk s.dr.pc.guardPaths).encode.length +
    ((L108FanArg.red ⟨s.I.S.graph, s.d.parts, s.dr.pc.in107.parts, [], [], s.x, s.I.t, c.1,
        l108RedLo s.I.t s.x s.dr.pc.shift c.1, 0, 0⟩).cost
      (L108FanArg.red ⟨s.I.S.graph, s.d.parts, s.dr.pc.in107.parts, [], [], s.x, s.I.t, c.1,
        l108RedLo s.I.t s.x s.dr.pc.shift c.1, 0, 0⟩).nk +
      9 * (L108FanArg.red ⟨s.I.S.graph, s.d.parts, s.dr.pc.in107.parts, [], [], s.x, s.I.t, c.1,
        l108RedLo s.I.t s.x s.dr.pc.shift c.1, 0, 0⟩).nk +
      30 * (2 * s.B - 1) + 190 * s.I.S.graph.n + 310 * s.I.S.graph.m +
      Wram.incBuildCost s.I.S.graph.n s.I.S.graph.m +
      Wram.componentsCost s.I.S.graph.n s.I.S.graph.m + 800) +
    (Wram.incBuildCost s.I.S.graph.n s.I.S.graph.m + 14 * s.I.S.graph.n + 100 +
      (2 * s.B - 1) * (1500 * ((2 * s.B - 1 + 1) * (s.I.S.graph.n + s.I.S.graph.m) + 1) +
        47 * s.I.S.graph.n + 47 * (2 * s.B - 1) + 70 * s.I.S.graph.m + 300)) + 100 + 600

/-- Keeping some of the edges of a graph gives at most as many edges. -/
theorem l108_keepEdges_m_le (G : Graph) (E : Set ℕ) : (G.keepEdges E).m ≤ G.m := by
  classical
  show (((List.finRange G.m).filter fun j => decide (j.1 ∈ E)).map G.edge).length ≤
    G.edges.length
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_finRange ..).le

/-- **The time of `l108SideCut`** is at most `l108SideCutB`, for any list of at most `2B - 1`
deleted vertices. The graph of the fan cut has the vertices of the graph of `S` and some of its
edges. -/
theorem l108SideCutCost_le (s : L108SepArg) (sp : s.dr.Sep) (Zl : List ℕ) (c : Fin 2)
    (hZ : Zl.length ≤ 2 * s.B - 1) : l108SideCutCost ⟨s, sp, Zl, c⟩ [] ≤ l108SideCutB s c := by
  have hred : (SplitInput.Drawn.fanArg s.dr s.d sp Zl (SplitInput.Drawn.toOp c) 0
      (l108FanRoom s.I.S.graph.n s.I.S.graph.m)).red = (⟨s.I.S.graph, s.d.parts,
        s.dr.pc.in107.parts, [], [], s.x, s.I.t, c.1, l108RedLo s.I.t s.x s.dr.pc.shift c.1, 0,
        0⟩ : L108FanArg).red := rfl
  have hfG : (SplitInput.Drawn.fanArg s.dr s.d sp Zl (SplitInput.Drawn.toOp c) 0
      (l108FanRoom s.I.S.graph.n s.I.S.graph.m)).G = s.I.S.graph := rfl
  have hfZ : (SplitInput.Drawn.fanArg s.dr s.d sp Zl (SplitInput.Drawn.toOp c) 0
      (l108FanRoom s.I.S.graph.n s.I.S.graph.m)).Zl = Zl := rfl
  have hGn : (s.dr.GH (SplitInput.Drawn.toOp c)).n = s.I.S.graph.n := rfl
  have hGm : (s.dr.GH (SplitInput.Drawn.toOp c)).m ≤ s.I.S.graph.m := l108_keepEdges_m_le _ _
  have hd := Flow.disjointPathsCost_le s.I.S.graph.n (s.dr.GH (SplitInput.Drawn.toOp c)).m
    (2 * s.B - 1 + 1)
  have hk : (2 * s.B - 1 + 1) * (s.I.S.graph.n + (s.dr.GH (SplitInput.Drawn.toOp c)).m) ≤
      (2 * s.B - 1 + 1) * (s.I.S.graph.n + s.I.S.graph.m) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have hr := Nat.mul_le_mul_left (2 * s.B - 1) (show Flow.disjointPathsCost s.I.S.graph.n
      (s.dr.GH (SplitInput.Drawn.toOp c)).m (2 * s.B - 1 + 1) + 47 * s.I.S.graph.n +
      47 * (2 * s.B - 1) + 70 * (s.dr.GH (SplitInput.Drawn.toOp c)).m + 300 ≤
      1500 * ((2 * s.B - 1 + 1) * (s.I.S.graph.n + s.I.S.graph.m) + 1) +
        47 * s.I.S.graph.n + 47 * (2 * s.B - 1) + 70 * s.I.S.graph.m + 300 by wr_omega)
  unfold l108SideCutCost l108SideArmCost l108FanNetCost l108MinSideCost l108SideCutB
  dsimp only
  rw [hred, hfG, hfZ, hGn]
  unfold l108MinRoundCost Wram.incBuildCost
  wr_omega

/-- `l108SideCutCost_le` for the input of the split. -/
theorem l108SideCutCost_le_pc {p B x : ℕ} {D : ℕ → ℕ} {I : SplitInput p B x (lemma108M D p B)}
    (pc : I.PlanarChoice (max (D p) p * x)) (d : pc.in107.Drawing D) (sp : (pc.drawn d).Sep)
    (Zl : List ℕ) (c : Fin 2) (T : ℕ) (hZ : Zl.length ≤ 2 * B - 1) :
    l108SideCutCost ⟨⟨p, B, x, lemma108M D p B, I, D, pc.drawn d, d, I.cyl.ht_pos,
      I.rotRay_isRays pc.shift, rfl, T⟩, sp, Zl, c⟩ [] ≤ l108SideCutB (pc.sepArg d T) c :=
  l108SideCutCost_le (pc.sepArg d T) sp Zl c hZ

/-- The words of an assignment: the list of the deleted vertices, then the opening of each
vertex. -/
abbrev l108AsgEnc (n : ℕ) (Zl : List ℕ) (side : ℕ → Option (Fin BandKind.planar.openings)) :
    List ℕ :=
  encParts [Zl, sideWords n side]

/-- Free words are a tank, with a debt of as many credits. -/
theorem l108_free_tank (h n : ℕ) : Assn.free h n = Assn.tank h n * $ (-(n : ℤ)) := by
  rw [Assn.tank, mul_assoc, Assn.credits_mul_credits_neg, mul_one]

/-- Free words after a block make a longer block. -/
theorem l108_fa {P : Assn} {a n b k : ℕ} (hP : P ≤ Assn.block a n) (hb : b = a + n) :
    P * Assn.free b k ≤ Assn.block a (n + k) :=
  (Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block b k)).trans (l108_ba hP hb)

/-- The cuts of both sides (S6) and the assignment (S7). It writes `[ap, |asg|]` at `rec`, where
`ap` is the place of the assignment, and returns the end of the two tanks. -/
wram_def l108SplitB2 (cutP asgP : ℕ) (g, iw, dP, zo, zl, sw, n, m, x, t, s0, m0, k, rec, dA0, h) {
  so0 := dA0 + n
  dA1 := so0 + k
  so1 := dA1 + n
  ap := so1 + k
  sh := x + s0
  z0 := cutP(g, iw, dP, zo, zl, sw, n, m, x, t, t / 2 - x - sh, m0, s0, k, 0, dA0, so0, h)
  h := h + 10 * n + 14 * m + 6 + k * (14 * n + 5)
  z1 := cutP(g, iw, dP, zo, zl, sw, n, m, x, t, t - sh, m0, s0, k, 1, dA1, so1, h)
  e := asgP(zo, zl, so0, z0, so1, z1, dA0, dA1, sw, n, ap)
  mem[rec] := ap
  mem[rec + 1] := e
  return h + 10 * n + 14 * m + 6 + k * (14 * n + 5)
}

/-- The input of the second half of phase B: the split input, the planar choice and its drawing,
a separation `sp` with the list `Zl` of its deleted set, and the number `R` of free words of the
tanks. -/
structure L108SplitB2Arg (D : ℕ → ℕ) where
  p : ℕ
  B : ℕ
  x : ℕ
  I : SplitInput p B x (lemma108M D p B)
  pc : I.PlanarChoice (max (D p) p * x)
  d : pc.in107.Drawing D
  sp : (pc.drawn d).Sep
  Zl : List ℕ
  R : ℕ

namespace L108SplitB2Arg

variable {D : ℕ → ℕ} (A : L108SplitB2Arg D)

/-- The room of one cut. -/
noncomputable abbrev SR : ℕ := l108SideRoom A.I.S.graph.n A.I.S.graph.m (2 * A.B - 1)

/-- The words for the masks, the lists of the cuts and the assignment. -/
noncomputable abbrev Q : ℕ :=
  A.I.S.graph.n + (2 * A.B - 1) + A.I.S.graph.n + (2 * A.B - 1) +
    (4 + (2 * A.B - 1) + (2 * A.B - 1) + (2 * A.B - 1) + A.I.S.graph.n)

/-- The time of the second half of phase B. -/
noncomputable abbrev cost : ℕ :=
  (l108SideCutB (A.pc.sepArg A.d A.SR) 0 + A.SR) + (l108SideCutB (A.pc.sepArg A.d A.SR) 1 + A.SR) +
    (20 * (3 * (2 * A.B - 1)) + 50 * A.I.S.graph.n + 200) + 200

end L108SplitB2Arg

/-- The spec of the second half of phase B. Pre: the list `Zl` of the deleted set of `sp` at
`zo`, the sides before the fans at `sw`, `Q` free words at `dA0` and `R` free words at `h`.
Post: cuts `sc` of both sides, a list `Z₂l` of their deleted set, and the assignment at
`ap = dA0 + 2n + 2(2B - 1)`; the two tanks are used. -/
def l108SplitB2Spec (w : ℕ) (D : ℕ → ℕ) : Spec (L108SplitB2Arg D) where
  pre A args := ⨆ (g : ℕ) (iw : ℕ) (dP : ℕ) (zo : ℕ) (sw : ℕ) (rec : ℕ) (dA0 : ℕ) (h : ℕ),
    ⌜args = [g, iw, dP, zo, A.Zl.length, sw, A.I.S.graph.n, A.I.S.graph.m, A.x, A.I.t,
        A.pc.sel0, (A.pc.guards.map Fin.val).getD 0 0, 2 * A.B - 1, rec, dA0, h] ∧
      A.Zl.Nodup ∧ (∀ v, v ∈ A.Zl ↔ v ∈ A.sp.Z) ∧ A.SR + A.SR ≤ A.R ∧
      g + 2 + (A.I.S.graph.m + A.I.S.graph.m) < 2 ^ w ∧ iw + A.pc.in107.enc.length < 2 ^ w ∧
      dP + A.d.words.length < 2 ^ w ∧ zo + A.Zl.length < 2 ^ w ∧
      sw + A.I.S.graph.n < 2 ^ w ∧ dA0 + A.Q < 2 ^ w ∧ rec + 2 < 2 ^ w ∧ h + A.R < 2 ^ w ∧
      A.x + A.pc.sel0 < 2 ^ w⌝ *
    Assn.list g A.I.S.graph.encode * Assn.list iw A.pc.in107.enc * Assn.list dP A.d.words *
    Assn.list zo A.Zl * Assn.list sw (sideWords A.I.S.graph.n (SplitInput.Drawn.preSide A.sp)) *
    Assn.free dA0 A.Q * Assn.free rec 2 * Assn.free h A.R
  post A args v := ⨆ (g : ℕ) (iw : ℕ) (dP : ℕ) (zo : ℕ) (sw : ℕ) (rec : ℕ) (dA0 : ℕ) (h : ℕ)
      (sc : (c : Fin 2) → SplitInput.Drawn.SideCut A.sp c) (Z₂l : List ℕ) (ap : ℕ),
    ⌜args = [g, iw, dP, zo, A.Zl.length, sw, A.I.S.graph.n, A.I.S.graph.m, A.x, A.I.t,
        A.pc.sel0, (A.pc.guards.map Fin.val).getD 0 0, 2 * A.B - 1, rec, dA0, h] ∧
      Z₂l.Nodup ∧ (∀ v, v ∈ Z₂l ↔ v ∈ (SplitInput.Drawn.cutsOf sc).Z₂) ∧
      Z₂l.length ≤ 3 * (2 * A.B - 1) ∧
      ap = dA0 + A.I.S.graph.n + (2 * A.B - 1) + A.I.S.graph.n + (2 * A.B - 1) ∧
      ap + (l108AsgEnc A.I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length ≤ dA0 + A.Q ∧
      v = h + (A.SR + A.SR)⌝ *
    Assn.list g A.I.S.graph.encode * Assn.list iw A.pc.in107.enc * Assn.list dP A.d.words *
    Assn.list zo A.Zl * Assn.list sw (sideWords A.I.S.graph.n (SplitInput.Drawn.preSide A.sp)) *
    Assn.list rec [ap, (l108AsgEnc A.I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length] *
    Assn.block dA0 (ap - dA0) *
    Assn.list ap (l108AsgEnc A.I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side) *
    Assn.free (ap + (l108AsgEnc A.I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length)
      (dA0 + A.Q - (ap + (l108AsgEnc A.I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length)) *
    Assn.block h (A.SR + A.SR) * Assn.free v (A.R - (A.SR + A.SR))

/-- The masks and the lists of the two cuts make one block. -/
theorem l108_cuts_block {a k n : ℕ} {A0 S0 A1 S1 : List ℕ} (hA0 : A0.length = n)
    (hS0 : S0.length ≤ k) (hA1 : A1.length = n) (hS1 : S1.length ≤ k) :
    Assn.list a A0 * Assn.list (a + n) S0 * Assn.free (a + n + S0.length) (k - S0.length) *
      Assn.list (a + n + k) A1 * Assn.list (a + n + k + n) S1 *
      Assn.free (a + n + k + n + S1.length) (k - S1.length) ≤
    Assn.block a (n + k + n + k) := by
  have s1 : Assn.list a A0 ≤ Assn.block a A0.length := Assn.list_le_block rfl
  have s2 := l108_la (b := a + n) (l := S0) s1 (by wr_omega)
  have s3 := l108_fa (b := a + n + S0.length) (k := k - S0.length) s2 (by wr_omega)
  have s4 := l108_la (b := a + n + k) (l := A1) s3 (by wr_omega)
  have s5 := l108_la (b := a + n + k + n) (l := S1) s4 (by wr_omega)
  have s6 := l108_fa (b := a + n + k + n + S1.length) (k := k - S1.length) s5 (by wr_omega)
  have e : A0.length + S0.length + (k - S0.length) + A1.length + S1.length + (k - S1.length) =
      n + k + n + k := by wr_omega
  rw [e] at s6
  exact s6

/-- The two used tanks make one block. -/
theorem l108_tanks_block {h S : ℕ} :
    Assn.block h S * Assn.block (h + S) (S - S) * Assn.block (h + S) S *
      Assn.block (h + S + S) (S - S) ≤ Assn.block h (S + S) := by
  have s1 := l108_ba (P := Assn.block h S) (b := h + S) (k := S - S) le_rfl (by wr_omega)
  have s2 := l108_ba (b := h + S) (k := S) s1 (by wr_omega)
  have s3 := l108_ba (b := h + S + S) (k := S - S) s2 (by wr_omega)
  have e : S + (S - S) + S + (S - S) = S + S := by wr_omega
  rw [e] at s3
  exact s3

/-- The free words of the masks, the lists of the cuts and the assignment. -/
theorem l108_free_Q (a k n : ℕ) :
    Assn.free a (n + k + n + k + (4 + k + k + k + n)) =
      Assn.free a n * Assn.free (a + n) k * Assn.free (a + n + k) n *
        Assn.free (a + n + k + n) k * Assn.free (a + n + k + n + k) (4 + k + k + k + n) := by
  simp only [Assn.free_add', Nat.add_assoc, mul_assoc]

attribute [local irreducible] BandSphereData.parts Lemma107PlanarInput.parts encParts
  encodeCylinder in
set_option maxHeartbeats 2000000 in
/-- `l108SplitB2` meets `l108SplitB2Spec` in time `L108SplitB2Arg.cost`. -/
theorem l108SplitB2_meets {w : ℕ} {prog : Program} {f cutP asgP : ℕ} {D : ℕ → ℕ}
    (hp : prog.procs[f]? = some (l108SplitB2 cutP asgP))
    (hcut : Meets w prog cutP ((l108SideCutSpec w).withCost l108SideCutCost))
    (hasg : Meets w prog asgP ((l108AsgSpec w).withCost fun x _ =>
      20 * (x.1.length + x.2.1.length + x.2.2.1.length) + 50 * x.2.2.2.2.2.length + 200)) :
    Meets w prog f ((l108SplitB2Spec w D).withCost fun A _ => A.cost) := by
  sep_enter ⟨p, B, x, I, pc, d, sp, Zl, R⟩ with hnd hZ hR hg hiw hdP hzo hsw hdA hrec hh hsh
  have hQ : (⟨p, B, x, I, pc, d, sp, Zl, R⟩ : L108SplitB2Arg D).Q = I.S.graph.n + (2 * B - 1) +
      I.S.graph.n + (2 * B - 1) + (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n) :=
    rfl
  have hSRe : (⟨p, B, x, I, pc, d, sp, Zl, R⟩ : L108SplitB2Arg D).SR =
      l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1) := rfl
  have hBx : 2 * B + 2 ≤ x := by
    have h1 := I.hxM
    have h2 := I.hB
    unfold lemma108M at h1
    wr_omega
  have hSR := l108SideRoom_eq I.S.graph.n I.S.graph.m (2 * B - 1)
  have hZc : Zl.toFinset = sp.Z := by ext v; simp [hZ]
  have hZl : Zl.length < 2 * B - 1 := by
    rw [← List.toFinset_card_of_nodup hnd, hZc]; exact sp.card_lt
  have hSWl : (sideWords I.S.graph.n (SplitInput.Drawn.preSide sp)).length = I.S.graph.n :=
    l108_sideWords_length _ _
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (l108_free_Q dA0 (2 * B - 1) I.S.graph.n)
  sep_apply (l108_free_take (v := h) (l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1) +
    l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)) (n := R) (by wr_omega))
  sep_apply (Assn.free_add' h (l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1))
    (l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)))
  sep_apply (l108_free_tank h (l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)))
  sep_apply (l108_free_tank (h + l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1))
    (l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)))
  sep_apply (show Assn.list iw pc.in107.enc = Assn.list iw (encParts pc.in107.parts) from rfl)
  sep_apply (show Assn.list dP d.words = Assn.list dP (encParts d.parts) from rfl)
  have hw3 : 3 < 2 ^ w := by wr_omega
  have hiw' : iw + (encParts (pc.drawn d).pc.in107.parts).length < 2 ^ w := hiw
  have hdP' : dP + (encParts d.parts).length < 2 ^ w := hdP
  have hlo0 : l108RedLo I.t x (pc.drawn d).pc.shift 0 = I.t / 2 - x - (x + pc.sel0) := rfl
  have hlo1 : l108RedLo I.t x (pc.drawn d).pc.shift 1 = I.t - (x + pc.sel0) := rfl
  have hT : l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1) ≤
      l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1) := le_rfl
  sep_step from (⟨⟨p, B, x, lemma108M D p B, I, D, pc.drawn d, d, I.cyl.ht_pos,
    I.rotRay_isRays pc.shift, rfl, l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)⟩, sp, Zl, 0⟩ :
      L108SideCutArg)
  clear h_12 h_13 h_14 h_16
  obtain ⟨sc0, hsc0A, hsc0S⟩ := h_5
  have hw14 : 14 < 2 ^ w := by have := I.x_ge; wr_omega
  sep_step
  sep_step from (⟨⟨p, B, x, lemma108M D p B, I, D, pc.drawn d, d, I.cyl.ht_pos,
    I.rotRay_isRays pc.shift, rfl, l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)⟩, sp, Zl, 1⟩ :
      L108SideCutArg)
  clear h_16 h_17 h_18 h_20
  obtain ⟨sc1, hsc1A, hsc1S⟩ := h_9
  sep_apply (l108_free_take (v := ap) (4 + (Zl.length + S.length + S_1.length) +
      (sideWords I.S.graph.n (SplitInput.Drawn.preSide sp)).length)
    (n := 4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n) (by wr_omega))
  sep_step from (Zl, S, S_1, A, A_1, sideWords I.S.graph.n (SplitInput.Drawn.preSide sp))
  sep_step
  sep_step
  obtain ⟨sc, hsc0, hsc1⟩ : ∃ sc : (c : Fin 2) → SplitInput.Drawn.SideCut sp c,
      sc 0 = sc0 ∧ sc 1 = sc1 := ⟨Fin.cons sc0 (Fin.cons sc1 finZeroElim), rfl, rfl⟩
  subst hsc0 hsc1
  have hW := SplitInput.Drawn.asgWords_eq (sc := sc) (Zl := Zl) (S0 := S) (S1 := S_1) h_2 h_6
    hsc0A hsc1A
  have hnd2 := SplitInput.Drawn.asgZ_nodup (sc := sc) hnd h_3 h_7 hZ hsc0S hsc1S
  have hfs := SplitInput.Drawn.asgZ_toFinset (sc := sc) hZ hsc0S hsc1S
  have hWl := l108AsgWords_length Zl S S_1 A A_1
    (sideWords I.S.graph.n (SplitInput.Drawn.preSide sp))
  subst he
  sep_apply (show Assn.list rec (((List.replicate 2 0).set 0 ap).set 1
      (l108AsgWords Zl S S_1 A A_1 (sideWords I.S.graph.n (SplitInput.Drawn.preSide sp))).length) =
      Assn.list rec [ap, (l108AsgEnc I.S.graph.n (Zl ++ S ++ S_1)
        (SplitInput.Drawn.cutsOf sc).side).length] by rw [hW]; rfl)
  sep_apply (show Assn.list ap
      (l108AsgWords Zl S S_1 A A_1 (sideWords I.S.graph.n (SplitInput.Drawn.preSide sp))) =
      Assn.list ap (l108AsgEnc I.S.graph.n (Zl ++ S ++ S_1) (SplitInput.Drawn.cutsOf sc).side) by
    rw [hW])
  sep_apply (l108_tank_block (h + l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1))
    (l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1) -
      l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)))
  sep_apply (l108_tank_block (h_1 + l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1))
    (l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1) -
      l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)))
  sep_apply (l108_tanks_block (h := h) (S := l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)))
  sep_apply (l108_cuts_block (a := dA0) (k := 2 * B - 1) (n := I.S.graph.n) (A0 := A) (S0 := S)
    (A1 := A_1) (S1 := S_1) h_2 h_4 h_6 h_8)
  sep_apply (show Assn.list iw (encParts (pc.drawn d).pc.in107.parts) = Assn.list iw pc.in107.enc
    from rfl)
  sep_apply (show Assn.list dP (encParts d.parts) = Assn.list dP d.words from rfl)
  have hAl : (l108AsgEnc I.S.graph.n (Zl ++ S ++ S_1) (SplitInput.Drawn.cutsOf sc).side).length =
      4 + (Zl.length + S.length + S_1.length) +
        (sideWords I.S.graph.n (SplitInput.Drawn.preSide sp)).length := by
    show (encParts [Zl ++ S ++ S_1,
      sideWords I.S.graph.n (SplitInput.Drawn.cutsOf sc).side]).length = _
    rw [← hW, hWl]
  have hZ2 : (Zl ++ S ++ S_1).length ≤ 3 * (2 * B - 1) := by
    simp only [List.length_append]; wr_omega
  have hfs' : ∀ v, v ∈ Zl ++ S ++ S_1 ↔ v ∈ (SplitInput.Drawn.cutsOf sc).Z₂ := fun v => by
    rw [← hfs, List.mem_toFinset]
  clear hfs hp hcut hasg hW hiw' hdP' hlo0 hlo1 hsh hsh_1 hsc0A hsc1A hsc0S hsc1S hZ hZc hnd h_3
    h_7 hWl
  sep_step
  · have hc0 := l108SideCutCost_le_pc pc d sp Zl 0
      (l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)) hZl.le
    have hc1 := l108SideCutCost_le_pc pc d sp Zl 1
      (l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)) hZl.le
    simp only [L108SplitB2Arg.cost, L108SplitB2Arg.SR]
    unfold l108SideCutCost at hc0 hc1 ⊢
    wr_omega
  -- drawing buffer fits in a word for both side-cut calls
  · exact hdP
  · exact hdP

end

end MinorDecomp

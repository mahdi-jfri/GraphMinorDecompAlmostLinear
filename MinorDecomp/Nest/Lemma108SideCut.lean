module

public import MinorDecomp.Nest.Lemma108GuardHit
public import MinorDecomp.Nest.Lemma108SideArm
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The cut of a side (a step of `splitEntry`)

For side `c`, the witness step first writes the mask of the region at level
`x`, then runs the guard test (`l108GuardHit`). When the test finds no vertex, the cross is the
witness and the cut is empty (`Drawn.sideCut_cross`). Otherwise the test gives the vertex `z` of
an arm, and `l108SideArm` grows the cut from `z` (`Drawn.sideCut_arm`).

The output is the mask of the set `A` of the cut at `dA` and the list of its set `S` at `so`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The guards are part 2 of the input of Lemma 10.7. -/
theorem SplitInput.Drawn.in107_part2 {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}
    (dr : I.Drawn D) :
    dr.pc.in107.parts.getD 2 [] = (Transaction.mk dr.pc.guardPaths).encode := rfl

/-- The work area of `l108SideCut`, as one block. -/
theorem l108_sidecut_merge {h n R : ℕ} {RX : List ℕ} (hRX : RX.length = n) :
    Assn.list h RX * Assn.block (h + n) R ≤ Assn.block h (n + R) := by
  calc
    _ ≤ Assn.block h RX.length * Assn.block (h + n) R := by
      gcongr
      exact Assn.list_le_block rfl
    _ = _ := by rw [hRX, l108_join _ _ rfl]

/-- The cut of side `c`: the mask of the region at level `x`, the guard test, and the cut from
the arm when the test finds one. -/
wram_def l108SideCut (or3P guardP armP : ℕ)
    (g, iw, dw, zo, zl, sw, n, m, x, t, lo, m0, s0, k, c, dA, so, h) {
  y := or3P(dw, 2, 12 + x, 14 + 4 * x, n, h)
  gs := mem[iw + 3]
  r := guardP(iw, gs, m0, s0, h, sw, c)
  if r == 0 {
    return 0
  }
  y := armP(g, iw, dw, zo, zl, sw, n, m, x, t, lo, k, c, r - 1, dA, so, h + n)
  return y
}

/-- The input of `l108SideCut`: the drawn rectangle and the tank (`s`), a separation `sp`, the
list `Zl` of its set `Z₂`, and the side `c`. -/
structure L108SideCutArg where
  s : L108SepArg
  sp : s.dr.Sep
  Zl : List ℕ
  c : Fin 2

/-- The room that `l108SideCut` takes from the tank. -/
def l108SideRoom (n m k : ℕ) : ℕ := n + l108ArmRoom n m k

/-- The spec of `l108SideCut`. Post: the mask of `A` at `dA` and the list of `S` at `so` for a
cut `sc` of side `c`; the result is the length of the list. -/
def l108SideCutSpec (w : ℕ) : Spec L108SideCutArg where
  pre a args := ⨆ (g : ℕ) (iw : ℕ) (dw : ℕ) (zo : ℕ) (sw : ℕ) (dA : ℕ) (so : ℕ) (h : ℕ),
    ⌜args = [g, iw, dw, zo, a.Zl.length, sw, a.s.I.S.graph.n, a.s.I.S.graph.m, a.s.x, a.s.I.t,
        l108RedLo a.s.I.t a.s.x a.s.dr.pc.shift a.c.1, (a.s.dr.pc.guards.map Fin.val).getD 0 0,
        a.s.dr.pc.sel0, 2 * a.s.B - 1, a.c.1, dA, so, h] ∧
      3 < 2 ^ w ∧ 2 * a.s.B + 2 ≤ a.s.x ∧ (∀ v, v ∈ a.Zl ↔ v ∈ a.sp.Z) ∧
      l108SideRoom a.s.I.S.graph.n a.s.I.S.graph.m (2 * a.s.B - 1) ≤ a.s.T ∧
      g + 2 + (a.s.I.S.graph.m + a.s.I.S.graph.m) < 2 ^ w ∧
      iw + (encParts a.s.dr.pc.in107.parts).length < 2 ^ w ∧
      dw + (encParts a.s.d.parts).length < 2 ^ w ∧ zo + a.Zl.length < 2 ^ w ∧
      sw + a.s.I.S.graph.n < 2 ^ w ∧ dA + a.s.I.S.graph.n < 2 ^ w ∧
      so + (2 * a.s.B - 1) < 2 ^ w ∧ h + a.s.T < 2 ^ w⌝ *
    Assn.list g a.s.I.S.graph.encode * Assn.list iw (encParts a.s.dr.pc.in107.parts) *
    Assn.list dw (encParts a.s.d.parts) * Assn.list zo a.Zl *
    Assn.list sw (sideWords a.s.I.S.graph.n (SplitInput.Drawn.preSide a.sp)) *
    Assn.free dA a.s.I.S.graph.n * Assn.free so (2 * a.s.B - 1) * Assn.tank h a.s.T
  post a args r := ⨆ (g : ℕ) (iw : ℕ) (dw : ℕ) (zo : ℕ) (sw : ℕ) (dA : ℕ) (so : ℕ) (h : ℕ)
      (A : List ℕ) (S : List ℕ),
    ⌜args = [g, iw, dw, zo, a.Zl.length, sw, a.s.I.S.graph.n, a.s.I.S.graph.m, a.s.x, a.s.I.t,
        l108RedLo a.s.I.t a.s.x a.s.dr.pc.shift a.c.1, (a.s.dr.pc.guards.map Fin.val).getD 0 0,
        a.s.dr.pc.sel0, 2 * a.s.B - 1, a.c.1, dA, so, h] ∧
      r = S.length ∧ A.length = a.s.I.S.graph.n ∧ S.Nodup ∧ S.length ≤ 2 * a.s.B - 1 ∧
      ∃ sc : SplitInput.Drawn.SideCut a.sp a.c, sc.A = l108Fin A ∧ sc.S = S.toFinset⌝ *
    Assn.list g a.s.I.S.graph.encode * Assn.list iw (encParts a.s.dr.pc.in107.parts) *
    Assn.list dw (encParts a.s.d.parts) * Assn.list zo a.Zl *
    Assn.list sw (sideWords a.s.I.S.graph.n (SplitInput.Drawn.preSide a.sp)) *
    Assn.list dA A * Assn.list so S * Assn.free (so + S.length) (2 * a.s.B - 1 - S.length) *
    Assn.block h (l108SideRoom a.s.I.S.graph.n a.s.I.S.graph.m (2 * a.s.B - 1)) *
    Assn.tank (h + l108SideRoom a.s.I.S.graph.n a.s.I.S.graph.m (2 * a.s.B - 1))
      (a.s.T - l108SideRoom a.s.I.S.graph.n a.s.I.S.graph.m (2 * a.s.B - 1))

/-- The time of `l108SideCut`. -/
noncomputable def l108SideCutCost (a : L108SideCutArg) (_ : List ℕ) : ℕ :=
  80 * a.s.I.S.graph.n + 120 * (Transaction.mk a.s.dr.pc.guardPaths).encode.length +
    l108SideArmCost ⟨a.s, a.sp, a.Zl, a.c, 0⟩ [] + 600

set_option hygiene false in
/-- In the proof of `l108SideCut_meets`: the number of vertices of the graph. -/
local notation "nG" => I.S.graph.n

set_option hygiene false in
/-- In the proof of `l108SideCut_meets`: the number of edges of the graph. -/
local notation "mG" => I.S.graph.m

attribute [local irreducible] BandSphereData.parts Lemma107PlanarInput.parts encParts in
set_option maxHeartbeats 2000000 in
/-- `l108SideCut` meets `l108SideCutSpec` in time `l108SideCutCost`. -/
theorem l108SideCut_meets {w : ℕ} {p : Program} {f or3P guardP armP : ℕ}
    (hp : p.procs[f]? = some (l108SideCut or3P guardP armP))
    (hor : Meets w p or3P ((l108PartsOr3Spec w).withCost fun x _ => 80 * x.2.2.2.2 + 60))
    (hguard : Meets w p guardP ((l108GuardHitSpec w).withCost l108GuardHitCost))
    (harm : Meets w p armP ((l108SideArmSpec w).withCost l108SideArmCost)) :
    Meets w p f ((l108SideCutSpec w).withCost l108SideCutCost) := by
  sep_enter ⟨⟨p₀, B, x, M, I, D, dr, d, hs, hP, hpic, T⟩, sp, Zl, c⟩ with hw hBx hZ hT hg hiw
    hdw hzo hsw hdA hso hh
  unfold l108SideCutCost
  unfold l108SideRoom at hT
  have hx1 := I.x_pos
  have hpl := SplitInput.Drawn.parts_len dr d
  obtain ⟨hl2, hlA, hlB, -, -, -, -, -⟩ := SplitInput.Drawn.part_lens dr d
  have hDl := encParts_length d.parts
  -- the mask of the region at level `x`, at `h`
  sep_apply (show Assn.tank h T = Assn.tank h (nG + (T - nG)) by congr 1; wr_omega)
  sep_apply (Assn.tank_take h nG (T - nG))
  sep_apply (show Assn.list h (List.replicate nG 0) = Assn.free h nG from rfl)
  sep_step from (d.parts, 2, 12 + x, 14 + 4 * x, nG)
  sep_apply (show Assn.list h (l108Or3W (encParts d.parts) (partStart d.parts 2)
      (partStart d.parts (12 + x)) (partStart d.parts (14 + 4 * x)) nG) =
    Assn.list h (l108RegVW d.parts nG x) from rfl)
  -- the guard test
  have hJl := Lemma107PlanarInput.parts_length' (J := dr.pc.in107)
  have hJ3 : 3 < (encParts dr.pc.in107.parts).length := by
    have := partStart_add_le dr.pc.in107.parts (i := 2) (by wr_omega)
    have := encParts_length dr.pc.in107.parts
    rw [hJl] at this
    wr_omega
  have hgs : (encParts dr.pc.in107.parts)[3]'hJ3 = partStart dr.pc.in107.parts 2 := by
    rw [← List.getD_eq_getElem _ 0 hJ3]
    exact encParts_getD_start _ (by wr_omega)
  have htxb : partStart dr.pc.in107.parts 2 + (Transaction.mk dr.pc.guardPaths).encode.length ≤
      (encParts dr.pc.in107.parts).length := by
    have := partStart_add_le dr.pc.in107.parts (i := 2) (by wr_omega)
    rwa [SplitInput.Drawn.in107_part2] at this
  have htx : l108Win (encParts dr.pc.in107.parts) (partStart dr.pc.in107.parts 2)
      (Transaction.mk dr.pc.guardPaths).encode.length =
        (Transaction.mk dr.pc.guardPaths).encode := by
    have := encParts_drop_take dr.pc.in107.parts (i := 2) (by wr_omega)
    rw [SplitInput.Drawn.in107_part2] at this
    exact this
  have hPs : dr.pc.guardPaths.length = 1 ∨ 2 * c.1 + 1 < dr.pc.guardPaths.length := by
    have hc := c.2
    rw [SplitInput.Drawn.guardPaths_length]
    rcases dr.pc.guards_spec with ⟨m, hm, -⟩ | ⟨_, _, _, _, hg4, -⟩
    · left; rw [hm]; rfl
    · right; rw [hg4]; simp only [List.length_cons, List.length_nil]; wr_omega
  have hRXl : (l108RegVW d.parts nG x).length = nG := l108Or3W_length _ _ _ _ _
  have hSWl : (sideWords nG (SplitInput.Drawn.preSide sp)).length = nG := by simp [sideWords]
  have hv : ∀ P ∈ dr.pc.guardPaths, ∀ v ∈ P.verts, v < (l108RegVW d.parts nG x).length ∧
      v < (sideWords nG (SplitInput.Drawn.preSide sp)).length := by
    intro P hPm v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hPm
    rw [← List.getD_eq_getElem _ ⟨[], []⟩ hj, dr.pc.guardPaths_getD j
      (by rwa [SplitInput.Drawn.guardPaths_length] at hj)] at hv
    have := SplitInput.Drawn.qPath_lt _ hv
    wr_omega
  sep_step
  rw [hgs] at hgs_1
  subst hgs_1
  sep_step from (⟨encParts dr.pc.in107.parts, dr.pc.guardPaths, partStart dr.pc.in107.parts 2,
    l108RegVW d.parts nG x, sideWords nG (SplitInput.Drawn.preSide sp),
    (dr.pc.guards.map Fin.val).getD 0 0, dr.pc.sel0, c.1⟩ : L108GuardArg)
  have hRX : l108RegVW d.parts nG x = dr.rxMask (x := x) := by
    rw [SplitInput.Drawn.regVW_eq dr d hP, ← hpic]; rfl
  obtain ⟨harm, hcross⟩ := SplitInput.Drawn.guard_hit sp c (r := r)
    (by rw [← hRX]; exact ‹L108GuardAns _ _ _ _ _ _ r›)
  sep_step
  · -- the cross: the cut is empty
    obtain ⟨sc, hscA, hscS⟩ := SplitInput.Drawn.sideCut_cross sp (hcross hcond)
    sep_apply (show Assn.free dA nG = Assn.list dA (List.replicate nG 0) from rfl)
    sep_apply (show Assn.tank (h + nG) (T - nG) = Assn.tank (h + nG)
        (l108ArmRoom nG mG (2 * B - 1) + (T - (nG + l108ArmRoom nG mG (2 * B - 1)))) by
      congr 1; wr_omega)
    sep_apply (Assn.tank_take (h + nG) (l108ArmRoom nG mG (2 * B - 1)) _)
    sep_apply (Assn.list_le_block (a := h + nG)
      (List.length_replicate (n := l108ArmRoom nG mG (2 * B - 1)) (a := 0)))
    sep_apply (l108_sidecut_merge (h := h) (R := l108ArmRoom nG mG (2 * B - 1)) hRXl)
    sep_apply (show Assn.tank (h + nG + l108ArmRoom nG mG (2 * B - 1))
        (T - (nG + l108ArmRoom nG mG (2 * B - 1))) =
      Assn.tank (h + l108SideRoom nG mG (2 * B - 1)) (T - l108SideRoom nG mG (2 * B - 1)) by
      unfold l108SideRoom; congr 1; wr_omega)
    sep_apply (show Assn.block h (nG + l108ArmRoom nG mG (2 * B - 1)) =
      Assn.block h (l108SideRoom nG mG (2 * B - 1)) from rfl)
    sep_apply (show Assn.free so (2 * B - 1) = Assn.list so ([] : List ℕ) *
      Assn.free (so + ([] : List ℕ).length) (2 * B - 1 - ([] : List ℕ).length) by simp)
    sep_run
    · unfold l108GuardHitCost
      dsimp only
      wr_omega
    · exact ⟨sc, by rw [hscA, l108Fin_replicate], by rw [hscS]; rfl⟩
  · -- an arm: the cut from its vertex `z`
    obtain ⟨ad, had⟩ := harm hcond
    have hz' : ∃ ad : SplitInput.Drawn.ArmData sp (SplitInput.Drawn.toOp c), ad.z = r - 1 :=
      ⟨ad, had⟩
    sep_step
    sep_step from (⟨⟨p₀, B, x, M, I, D, dr, d, hs, hP, hpic, T - nG⟩, sp, Zl, c, r - 1⟩ :
      L108ArmArg)
    sep_apply (l108_sidecut_merge (h := h) (R := l108ArmRoom nG mG (2 * B - 1)) hRXl)
    sep_apply (show Assn.block h (nG + l108ArmRoom nG mG (2 * B - 1)) =
      Assn.block h (l108SideRoom nG mG (2 * B - 1)) from rfl)
    sep_apply (show Assn.tank (h + nG + l108ArmRoom nG mG (2 * B - 1))
        (T - nG - l108ArmRoom nG mG (2 * B - 1)) =
      Assn.tank (h + l108SideRoom nG mG (2 * B - 1)) (T - l108SideRoom nG mG (2 * B - 1)) by
      unfold l108SideRoom; congr 1 <;> wr_omega)
    have e : ∀ l, l108SideArmCost ⟨⟨p₀, B, x, M, I, D, dr, d, hs, hP, hpic, T - nG⟩, sp, Zl, c,
        r - 1⟩ l = l108SideArmCost ⟨⟨p₀, B, x, M, I, D, dr, d, hs, hP, hpic, T⟩, sp, Zl, c, 0⟩ [] :=
      fun _ => rfl
    sep_run
    rw [‹S.length = 2 * B - 1›, Nat.sub_self, Assn.free_zero, one_mul]
    refine Assn.credits_le_gc ?_
    rw [e]
    unfold l108GuardHitCost
    dsimp only
    wr_omega

end

end MinorDecomp

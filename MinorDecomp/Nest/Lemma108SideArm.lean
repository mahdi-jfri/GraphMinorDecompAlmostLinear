module

public import MinorDecomp.Nest.Lemma108FanNetM
public import MinorDecomp.Nest.Lemma108MinTop
public import MinorDecomp.Nest.Lemma108SepTop
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The cut of a side from an arm (a step of `splitEntry`, the arm case)

When the guard test of side `c` finds the vertex `z` of an arm (`Drawn.guard_hit`), the witness
step builds the fan network `GH` of `c`, its vertex set `VH` around `z` and its targets `Tg`
(`l108FanNet`), and grows the set `A` from `z` until the cut `S` has `2B - 1` vertices
(`l108MinSide`). The output is the cut of side `c` (`Drawn.sideCut_arm`).

The tank holds, in this order, the target mask (`n` words), the mask of `VH` (`n` words), the
words of `GH` (`2 + 2m` words), the room of `l108FanNet` and the room of `l108MinSide`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- A tank is two tanks side by side. -/
theorem l108_tank_split (h a b : ℕ) : Assn.tank h (a + b) = Assn.tank h a * Assn.tank (h + a) b := by
  rw [Assn.tank, Assn.free_add', Nat.cast_add, Assn.credits_add, Assn.tank, Assn.tank,
    mul_mul_mul_comm]

/-- The cells of a tank are a block. -/
theorem l108_tank_block (h a : ℕ) : Assn.tank h a ≤ Assn.block h a * Assn.gc := by
  rw [Assn.tank]
  exact Assn.mul_le_mul_of_le (Assn.free_le_block h a) (Assn.credits_le_gc (Int.natCast_nonneg a))

/-- The cut of side `c` from the vertex `z` of an arm: the fan network, then the fan cut. -/
wram_def l108SideArm (fanP minP : ℕ) (g, iw, dw, zo, zl, sw, n, m, x, t, lo, k, c, z, dA, so, h) {
  gh := h + n + n
  hf := gh + 2 + m + m
  y := fanP(g, iw, dw, zo, zl, sw, n, m, x, t, c, lo, z, h, h + n, gh, hf)
  y := minP(gh, h + n, h, z, k, dA, so, hf + 6 * n + 8 * m + 3)
  return k
}

/-- The input of `l108SideArm`: the drawn rectangle and the tank (`s`), a separation `sp`, the
list `Zl` of its set `Z₂`, the side `c` and the vertex `z`. -/
structure L108ArmArg where
  s : L108SepArg
  sp : s.dr.Sep
  Zl : List ℕ
  c : Fin 2
  z : ℕ

/-- The room that `l108SideArm` takes from the tank. -/
def l108ArmRoom (n m k : ℕ) : ℕ := n + n + (2 + (m + m)) + l108FanRoom n m + l108MinRoom n m k

/-- The work area of `l108SideArm`, as one block. -/
theorem l108_arm_merge {h n m k u : ℕ} {G' : Graph} (hm : G'.m ≤ m) (hu : u ≤ l108FanRoom n m)
    {MT VW : List ℕ} (hMT : MT.length = n) (hVW : VW.length = n) :
    Assn.list h MT * Assn.list (h + n) VW * Assn.list (h + n + n) G'.encode *
      Assn.free (h + n + n + G'.encode.length) (m + m - (G'.m + G'.m)) *
      Assn.block (h + n + n + 2 + m + m) u *
      Assn.block (h + n + n + 2 + m + m + u) (l108FanRoom n m - u) *
      Assn.block (h + n + n + 2 + m + m + 6 * n + 8 * m + 3) (l108MinRoom n G'.m k) *
      Assn.block (h + n + n + 2 + m + m + 6 * n + 8 * m + 3 + l108MinRoom n G'.m k)
        (l108MinRoom n m k - l108MinRoom n G'.m k) ≤
    Assn.block h (l108ArmRoom n m k) := by
  have hel : G'.encode.length = 2 + (G'.m + G'.m) := by
    simp only [Wram.encode_eq_cons, List.length_cons, length_edgeCells, Graph.m]
    wr_omega
  have hF : l108FanRoom n m = 6 * n + 8 * m + 3 := by unfold l108FanRoom; wr_omega
  have hmr : l108MinRoom n G'.m k ≤ l108MinRoom n m k := by unfold l108MinRoom; wr_omega
  calc
    _ ≤ Assn.block h MT.length * Assn.block (h + n) VW.length *
        Assn.block (h + n + n) G'.encode.length *
        Assn.block (h + n + n + G'.encode.length) (m + m - (G'.m + G'.m)) *
        Assn.block (h + n + n + 2 + m + m) u *
        Assn.block (h + n + n + 2 + m + m + u) (l108FanRoom n m - u) *
        Assn.block (h + n + n + 2 + m + m + 6 * n + 8 * m + 3) (l108MinRoom n G'.m k) *
        Assn.block (h + n + n + 2 + m + m + 6 * n + 8 * m + 3 + l108MinRoom n G'.m k)
          (l108MinRoom n m k - l108MinRoom n G'.m k) := by
      gcongr
      all_goals first
        | exact Assn.list_le_block rfl
        | exact Assn.free_le_block _ _
    _ = _ := by
      rw [hMT, hVW]
      rw [l108_join _ _ rfl,
        l108_join (a := h) (b := h + n + n) _ _ (by wr_omega),
        l108_join (a := h) (b := h + n + n + G'.encode.length) _ _ (by wr_omega),
        l108_join (a := h) (b := h + n + n + 2 + m + m) _ _ (by wr_omega),
        l108_join (a := h) (b := h + n + n + 2 + m + m + u) _ _ (by wr_omega),
        l108_join (a := h) (b := h + n + n + 2 + m + m + 6 * n + 8 * m + 3) _ _ (by wr_omega),
        l108_join (a := h) (b := h + n + n + 2 + m + m + 6 * n + 8 * m + 3 + l108MinRoom n G'.m k)
          _ _ (by wr_omega)]
      congr 1
      unfold l108ArmRoom
      wr_omega

/-- The spec of `l108SideArm`. Pre: `z` is the vertex of an arm of side `c`. Post: the mask of
`A` at `dA` and the list of `S` at `so` for a cut `sc` of side `c`. -/
def l108SideArmSpec (w : ℕ) : Spec L108ArmArg where
  pre a args := ⨆ (g : ℕ) (iw : ℕ) (dw : ℕ) (zo : ℕ) (sw : ℕ) (dA : ℕ) (so : ℕ) (h : ℕ),
    ⌜args = [g, iw, dw, zo, a.Zl.length, sw, a.s.I.S.graph.n, a.s.I.S.graph.m, a.s.x, a.s.I.t,
        l108RedLo a.s.I.t a.s.x a.s.dr.pc.shift a.c.1, 2 * a.s.B - 1, a.c.1, a.z, dA, so, h] ∧
      3 < 2 ^ w ∧ 2 * a.s.B + 2 ≤ a.s.x ∧ (∀ v, v ∈ a.Zl ↔ v ∈ a.sp.Z) ∧
      (∃ ad : SplitInput.Drawn.ArmData a.sp (SplitInput.Drawn.toOp a.c), ad.z = a.z) ∧
      l108ArmRoom a.s.I.S.graph.n a.s.I.S.graph.m (2 * a.s.B - 1) ≤ a.s.T ∧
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
        l108RedLo a.s.I.t a.s.x a.s.dr.pc.shift a.c.1, 2 * a.s.B - 1, a.c.1, a.z, dA, so, h] ∧
      r = S.length ∧ A.length = a.s.I.S.graph.n ∧ S.Nodup ∧ S.length = 2 * a.s.B - 1 ∧
      ∃ sc : SplitInput.Drawn.SideCut a.sp a.c, sc.A = l108Fin A ∧ sc.S = S.toFinset⌝ *
    Assn.list g a.s.I.S.graph.encode * Assn.list iw (encParts a.s.dr.pc.in107.parts) *
    Assn.list dw (encParts a.s.d.parts) * Assn.list zo a.Zl *
    Assn.list sw (sideWords a.s.I.S.graph.n (SplitInput.Drawn.preSide a.sp)) *
    Assn.list dA A * Assn.list so S *
    Assn.block h (l108ArmRoom a.s.I.S.graph.n a.s.I.S.graph.m (2 * a.s.B - 1)) *
    Assn.tank (h + l108ArmRoom a.s.I.S.graph.n a.s.I.S.graph.m (2 * a.s.B - 1))
      (a.s.T - l108ArmRoom a.s.I.S.graph.n a.s.I.S.graph.m (2 * a.s.B - 1))

/-- The time of `l108SideArm`. -/
noncomputable def l108SideArmCost (a : L108ArmArg) (_ : List ℕ) : ℕ :=
  l108FanNetCost (SplitInput.Drawn.fanArg a.s.dr a.s.d a.sp a.Zl (SplitInput.Drawn.toOp a.c) a.z
      (l108FanRoom a.s.I.S.graph.n a.s.I.S.graph.m)) [] +
    l108MinSideCost ⟨a.s.dr.GH (SplitInput.Drawn.toOp a.c), [], [], [], [], 0, 2 * a.s.B - 1, 0⟩
      [] + 100

set_option hygiene false in
/-- In the proof of `l108SideArm_meets`: the number of vertices of the graph. -/
local notation "nG" => I.S.graph.n

set_option hygiene false in
/-- In the proof of `l108SideArm_meets`: the number of edges of the graph. -/
local notation "mG" => I.S.graph.m

attribute [local irreducible] BandSphereData.parts Lemma107PlanarInput.parts encParts in
set_option maxHeartbeats 2000000 in
/-- `l108SideArm` meets `l108SideArmSpec` in time `l108SideArmCost`. -/
theorem l108SideArm_meets {w : ℕ} {p : Program} {f fanP minP : ℕ}
    (hp : p.procs[f]? = some (l108SideArm fanP minP))
    (hfan : Meets w p fanP ((l108FanNetSpec w).withCost l108FanNetCost))
    (hmin : Meets w p minP ((l108MinSideSpec w).withCost l108MinSideCost)) :
    Meets w p f ((l108SideArmSpec w).withCost l108SideArmCost) := by
  sep_enter ⟨⟨p₀, B, x, M, I, D, dr, d, hs, hP, hpic, T⟩, sp, Zl, c, z⟩ with hw hBx hZ hz hT hg
    hiw hdw hzo hsw hdA hso hh
  obtain ⟨ad, rfl⟩ := hz
  unfold l108SideArmCost
  unfold l108ArmRoom at hT
  have hx1 := I.x_pos
  have hpl := SplitInput.Drawn.parts_len dr d
  obtain ⟨hl2, -, -, hl3, -, -, hlF, hlG⟩ := SplitInput.Drawn.part_lens dr d
  have hlH : (d.parts.getD (16 + 8 * x) []).length = mG :=
    SplitInput.Drawn.insideE_len dr d SplitInput.opL (i := 2 * x - 1) (by wr_omega)
      (by show _ = _ + (0 * _ + _); wr_omega)
  have hlI : (d.parts.getD (18 + 11 * x) []).length = mG :=
    SplitInput.Drawn.insideE_len dr d SplitInput.opR (i := 2 * x - 1) (by wr_omega)
      (by show _ = _ + (1 * _ + _); wr_omega)
  have hJl := Lemma107PlanarInput.parts_length' (J := dr.pc.in107)
  have hleg : L108NetLegs d.parts dr.pc.in107.parts nG mG I.t I.t c.1 :=
    SplitInput.Drawn.netLegs dr d hP (SplitInput.Drawn.toOp c)
  have hib := SplitInput.Drawn.in107_bound dr
  have hsx := SplitInput.Drawn.shift_add_x_le (dr := dr)
  have hlo : l108RedLo I.t x dr.pc.shift c.1 ≤ I.t := by unfold l108RedLo; split_ifs <;> wr_omega
  have hzH := SplitInput.Drawn.HV_of_reachX sp ad.hz
  have hzn : ad.z < nG := SplitInput.Drawn.HV_lt sp hzH
  have hZv : ∀ v ∈ Zl, v < nG := fun v hv =>
    dr.pic.regionV_lt (SplitInput.Drawn.sep_mem sp ((hZ v).mp hv)).1
  have hSWl : (sideWords nG (SplitInput.Drawn.preSide sp)).length = nG := by simp [sideWords]
  have hGv : I.S.graph.IsValid := I.hS.1
  have hc2 := c.2
  have hF : l108FanRoom nG mG = 6 * nG + 8 * mG + 3 := by unfold l108FanRoom; wr_omega
  -- the tank: the target mask, the mask of `VH`, the words of `GH`, the room of the fan network
  sep_apply (show Assn.tank h T = Assn.tank h (nG + (nG + ((2 + (mG + mG)) +
      (l108FanRoom nG mG + (T - (nG + nG + (2 + (mG + mG)) + l108FanRoom nG mG)))))) by
    congr 1; wr_omega)
  sep_apply (Assn.tank_take h nG _)
  sep_apply (Assn.tank_take (h + nG) nG _)
  sep_apply (Assn.tank_take (h + nG + nG) (2 + (mG + mG)) _)
  rw [l108_tank_split]
  sep_apply (show Assn.list h (List.replicate nG 0) = Assn.free h nG from rfl)
  sep_apply (show Assn.list (h + nG) (List.replicate nG 0) = Assn.free (h + nG) nG from rfl)
  sep_apply (show Assn.list (h + nG + nG) (List.replicate (2 + (mG + mG)) 0) =
    Assn.free (h + nG + nG) (2 + (mG + mG)) from rfl)
  sep_apply (show Assn.tank (h + nG + nG + (2 + (mG + mG))) (l108FanRoom nG mG) =
    Assn.tank (h + nG + nG + 2 + mG + mG) (l108FanRoom nG mG) by congr 1; wr_omega)
  sep_step
  sep_step
  sep_step from (⟨I.S.graph, d.parts, dr.pc.in107.parts, Zl,
    sideWords nG (SplitInput.Drawn.preSide sp), x, I.t, c.1, l108RedLo I.t x dr.pc.shift c.1, ad.z,
    l108FanRoom nG mG⟩ : L108FanArg)
  obtain ⟨cL, hLab⟩ := ‹∃ c, Wram.IsCompLabels _ c Lab›
  have hu := ‹u ≤ l108FanRoom nG mG›
  generalize hfa : (⟨I.S.graph, d.parts, dr.pc.in107.parts, Zl,
    sideWords nG (SplitInput.Drawn.preSide sp), x, I.t, c.1, l108RedLo I.t x dr.pc.shift c.1, ad.z,
    l108FanRoom nG mG⟩ : L108FanArg) = fa at hLab ⊢
  have hfa' : fa = SplitInput.Drawn.fanArg dr d sp Zl (SplitInput.Drawn.toOp c) ad.z
      (l108FanRoom nG mG) := hfa.symm
  have hGHm : fa.GH.m ≤ mG := by rw [hfa']; exact l108Keep_m_le _ _
  have hGHn : fa.GH.n = nG := by rw [hfa']; rfl
  have hMTl : fa.MT.length = nG := by
    rw [hfa']; unfold L108FanArg.MT; rw [l108Put_length]; exact List.length_replicate
  have hVHl := l108VHW_length nG fa.NH Lab ad.z
  have hmr : l108MinRoom nG fa.GH.m (2 * B - 1) ≤ l108MinRoom nG mG (2 * B - 1) := by
    unfold l108MinRoom; wr_omega
  sep_apply (show Assn.tank (h + nG + nG + (2 + (mG + mG)) + l108FanRoom nG mG)
      (T - (nG + nG + (2 + (mG + mG)) + l108FanRoom nG mG)) =
    Assn.tank (hf + 6 * nG + 8 * mG + 3) (l108MinRoom fa.GH.n fa.GH.m (2 * B - 1) +
      (l108MinRoom nG mG (2 * B - 1) - l108MinRoom nG fa.GH.m (2 * B - 1) +
        (T - (nG + nG + (2 + (mG + mG)) + l108FanRoom nG mG + l108MinRoom nG mG (2 * B - 1))))) by
    rw [hGHn]; congr 1 <;> wr_omega)
  have hfin : hf + 6 * nG + 8 * mG + 3 + l108MinRoom fa.GH.n fa.GH.m (2 * B - 1) < 2 ^ w := by
    rw [hGHn]; wr_omega
  have hMP : L108MinPre fa.GH (l108VHW nG fa.NH Lab ad.z) fa.MT ad.z (2 * B - 1) := by
    rw [hfa'] at hLab ⊢
    exact SplitInput.Drawn.fanPre d hP sp Zl _ ad.z _ hpic hZ ad.hz hBx hLab
  sep_apply (show Assn.free dA nG = Assn.list dA (List.replicate nG 0) from rfl)
  sep_apply (show Assn.free so (2 * B - 1) = Assn.list so (List.replicate (2 * B - 1) 0) from rfl)
  sep_step from (⟨fa.GH, l108VHW nG fa.NH Lab ad.z, fa.MT, List.replicate nG 0,
    List.replicate (2 * B - 1) 0, ad.z, 2 * B - 1,
    l108MinRoom nG mG (2 * B - 1) - l108MinRoom nG fa.GH.m (2 * B - 1) +
      (T - (nG + nG + (2 + (mG + mG)) + l108FanRoom nG mG + l108MinRoom nG mG (2 * B - 1)))⟩ :
    L108MinArg)
  -- the cut of side `c`
  have hout := ‹L108MinSideOut fa.GH _ _ ad.z (2 * B - 1) (l108Fin A) S.toFinset›
  rw [hfa'] at hout hLab
  rw [SplitInput.Drawn.fanGH d hP sp Zl _ ad.z _ hpic,
    SplitInput.Drawn.fanVH d hP sp Zl _ ad.z _ hpic hZ hzH hLab,
    SplitInput.Drawn.fanMT d hP sp Zl _ ad.z _ hpic] at hout
  obtain ⟨sc, hscA, hscS⟩ := SplitInput.Drawn.sideCut_arm sp hBx ad hout
  -- the work area, as one block
  subst hhf hgh
  sep_apply (l108_tank_block (h + nG + nG + 2 + mG + mG + u) (l108FanRoom nG mG - u))
  rw [l108_tank_split]
  sep_apply (l108_tank_block (h + nG + nG + 2 + mG + mG + 6 * nG + 8 * mG + 3 +
    l108MinRoom fa.GH.n fa.GH.m (2 * B - 1))
    (l108MinRoom nG mG (2 * B - 1) - l108MinRoom nG fa.GH.m (2 * B - 1)))
  rw [hGHn]
  sep_apply (l108_arm_merge (h := h) (k := 2 * B - 1) hGHm hu hMTl hVHl)
  sep_apply (show Assn.tank (h + nG + nG + 2 + mG + mG + 6 * nG + 8 * mG + 3 +
      l108MinRoom nG fa.GH.m (2 * B - 1) +
      (l108MinRoom nG mG (2 * B - 1) - l108MinRoom nG fa.GH.m (2 * B - 1)))
      (T - (nG + nG + (2 + (mG + mG)) + l108FanRoom nG mG + l108MinRoom nG mG (2 * B - 1))) =
    Assn.tank (h + l108ArmRoom nG mG (2 * B - 1)) (T - l108ArmRoom nG mG (2 * B - 1)) by
    unfold l108ArmRoom; congr 1; wr_omega)
  have e1 : ∀ l, l108FanNetCost fa l = l108FanNetCost (SplitInput.Drawn.fanArg dr d sp Zl
      (SplitInput.Drawn.toOp c) ad.z (l108FanRoom nG mG)) [] := fun l => by rw [hfa']; rfl
  have e2 : ∀ (MV MT' D' SL : List ℕ) (z' r' : ℕ) (l : List ℕ),
      l108MinSideCost ⟨fa.GH, MV, MT', D', SL, z', 2 * B - 1, r'⟩ l =
        l108MinSideCost ⟨dr.GH (SplitInput.Drawn.toOp c), [], [], [], [], 0, 2 * B - 1, 0⟩ [] := by
    intros
    rw [hfa', SplitInput.Drawn.fanGH d hP sp Zl _ ad.z _ hpic]
    rfl
  sep_run
  · rw [e1, e2]
    wr_omega
  · exact ⟨sc, hscA, hscS⟩

end

end MinorDecomp

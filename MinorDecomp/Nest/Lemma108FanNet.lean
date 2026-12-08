module

public import MinorDecomp.Nest.Lemma108RedLegs
public import MinorDecomp.Nest.Lemma108FanMask
public import MinorDecomp.Nest.Lemma108PreSide
public import MinorDecomp.Nest.Lemma108NetM
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The fan network of a side (a step of `splitEntry`, the program)

For the side of opening `o`, the fan cut lives in the fan network: the graph
`GH o` on the edges of the region at level `2x` and of the red legs of gap `o`, the component `VH`
of the first reached vertex `z` in the vertices `HV` of side `o`, and the targets `Tg o` (the
first vertex of each red leg on the boundary cycle `D_{2x}`). `l108FanNet` writes the words that
`l108MinSide` (`Lemma108MinTop.lean`) needs for them:

* the target mask, at `mt` (`L108FanArg.MT`);
* the mask of the component of `z`, at `mv` (`l108VHW` of the labels of the components);
* the words of `GH o`, at `gh` (`L108FanArg.GH`).

It works in a tank. There it writes the masks of the region at level `2x`, the edge mask with the
red legs (`l108RedLegs`), the mask of `Z₂`, the mask of the vertices off `HV` (`l108NHV`), the graph
of the network on `HV` (`l108EdgeOff`, `l108KeepG`), and its components (`incBuild`,
`components`). What these words are is in `Lemma108FanNetM.lean`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The mask of the vertices of the region at level `2x`, from the words of the drawing. -/
def l108Reg2VW (lsD : List (List ℕ)) (n x : ℕ) : List ℕ :=
  l108Or3W (encParts lsD) (partStart lsD 2) (partStart lsD (12 + 2 * x))
    (partStart lsD (14 + 5 * x)) n

/-- The mask of the edges of the region at level `2x`, from the words of the drawing. -/
def l108Reg2EW (lsD : List (List ℕ)) (m x : ℕ) : List ℕ :=
  l108Or3W (encParts lsD) (partStart lsD 3) (partStart lsD (16 + 8 * x))
    (partStart lsD (18 + 11 * x)) m

/-- The input of `l108FanNet`: the graph, the parts of the words of the drawing and of the input of
Lemma 10.7, the list of `Z₂`, the side words, the width `x`, the number `t` of radial paths, the
opening `o`, the first number `lo` of a red leg of `o`, the vertex `z`, and the size of the tank. -/
structure L108FanArg where
  /-- The graph. -/
  G : Graph
  /-- The parts of the words of the drawing. -/
  lsD : List (List ℕ)
  /-- The parts of the words of the input of Lemma 10.7. -/
  lsJ : List (List ℕ)
  /-- The list of `Z₂`. -/
  Zl : List ℕ
  /-- The side words. -/
  SW : List ℕ
  /-- The width. -/
  x : ℕ
  /-- The number of radial paths. -/
  t : ℕ
  /-- The opening. -/
  o : ℕ
  /-- The first number of a red leg. -/
  lo : ℕ
  /-- The first reached vertex. -/
  z : ℕ
  /-- The size of the tank. -/
  T : ℕ

namespace L108FanArg

variable (a : L108FanArg)

/-- The input of `l108RedLegs` in `l108FanNet`. -/
def red : L108RedArg :=
  ⟨encParts a.lsJ, encParts a.lsD, partStart a.lsJ (5 + a.o), partStart a.lsD (4 + a.o),
    partStart a.lsJ 0, partStart a.lsJ 0 + 10 + 2 * a.t, partStart a.lsJ 0 + 10 + 2 * a.t + a.t,
    partStart a.lsJ (6 + a.o) - partStart a.lsJ (5 + a.o), a.t, a.lo, a.x,
    l108Reg2VW a.lsD a.G.n a.x, l108Reg2EW a.lsD a.G.m a.x, List.replicate a.G.n 0⟩

/-- The edge mask of the network: the region at level `2x` and the red legs. -/
def ME : List ℕ := l108Put a.red.ME ((List.range a.red.nk).flatMap a.red.redE) 1

/-- The target mask. -/
def MT : List ℕ := l108Put a.red.MT ((List.range a.red.nk).flatMap a.red.redT) 1

/-- The mask of the vertices off the network. -/
def NH : List ℕ :=
  l108NHVW a.G.n (l108Reg2VW a.lsD a.G.n a.x) (l108ZMask a.G.n a.Zl) a.SW (a.o + 1)

/-- The edges of the network with both ends in the network. -/
def EO : List ℕ := l108EdgeOffW a.G a.ME a.NH

/-- The graph of the network on its vertices. -/
def GV : Graph := l108Keep a.G a.EO

/-- The graph of the network. -/
def GH : Graph := l108Keep a.G a.ME

end L108FanArg

/-- Write the target mask at `mt`, the mask of the component of `z` at `mv`, and the words of the
graph of the network at `gh`. -/
wram_def l108FanNet (or3P redP segP nhvP offP keepP incP compP vhP : ℕ)
    (g, iw, dw, zo, zl, sw, n, m, x, t, o, lo, z, mt, mv, gh, h) {
  y := or3P(dw, 2, 12 + 2 * x, 14 + 5 * x, n, h)
  y := or3P(dw, 3, 16 + 8 * x, 18 + 11 * x, m, h + n)
  cy := mem[iw + 1]
  g0 := mem[iw + 6 + o]
  g1 := mem[iw + 7 + o]
  c0 := mem[dw + 5 + o]
  y := redP(iw, dw, g0, c0, cy, cy + 10 + 2 * t, cy + 10 + 2 * t + t, g1 - g0, t, lo, x,
    h, h + n, mt)
  y := segP(zo, 0, zl, h + n + m, 1)
  y := nhvP(n, h, h + n + m, sw, o + 1, h + n + m + n)
  y := offP(g, h + n, h + n + m + n, h + n + m + n + n)
  y := keepP(g, h + n + m + n + n, h + n + m + n + n + m)
  e := incP(h + n + m + n + n + m, h + n + m + n + n + m + 2 + m + m)
  y := compP(h + n + m + n + n + m + 2 + m + m, h + n + m + n + n + m + 2 + m + m + n + 1, n, e)
  y := vhP(n, h + n + m + n, e, z, mv)
  y := keepP(g, h + n, gh)
  return 0
}

/-- The room that `l108FanNet` takes from the tank. -/
def l108FanRoom (n m : ℕ) : ℕ :=
  n + m + n + n + m + (2 + (m + m)) + (n + 1 + (m + m) + (m + m)) + (n + n)

/-- The spec of `l108FanNet`. Post: the target mask, the mask of the component of `z` for labels
`Lab` of the components of `GV`, and the words of `GH`. -/
def l108FanNetSpec (w : ℕ) : Spec L108FanArg where
  pre a args := ⨆ (g : ℕ) (iw : ℕ) (dw : ℕ) (zo : ℕ) (sw : ℕ) (mt : ℕ) (mv : ℕ) (gh : ℕ)
      (h : ℕ),
    ⌜args = [g, iw, dw, zo, a.Zl.length, sw, a.G.n, a.G.m, a.x, a.t, a.o, a.lo, a.z, mt, mv,
        gh, h] ∧
      3 < 2 ^ w ∧ a.G.IsValid ∧ (∀ v ∈ a.Zl, v < a.G.n) ∧ a.SW.length = a.G.n ∧
      a.z < a.G.n ∧ a.o < 2 ∧ 18 + 11 * a.x < a.lsD.length ∧ a.lsJ.length = 7 ∧
      a.G.n ≤ (a.lsD.getD 2 []).length ∧ a.G.n ≤ (a.lsD.getD (12 + 2 * a.x) []).length ∧
      a.G.n ≤ (a.lsD.getD (14 + 5 * a.x) []).length ∧ a.G.m ≤ (a.lsD.getD 3 []).length ∧
      a.G.m ≤ (a.lsD.getD (16 + 8 * a.x) []).length ∧
      a.G.m ≤ (a.lsD.getD (18 + 11 * a.x) []).length ∧
      L108NetLegs a.lsD a.lsJ a.G.n a.G.m a.t a.t a.o ∧ 0 < a.t ∧ a.t < 2 ^ w ∧
      a.lo + a.x < 2 ^ w ∧ partStart a.lsJ 0 + 10 + 2 * a.t + a.t < 2 ^ w ∧
      l108FanRoom a.G.n a.G.m ≤ a.T ∧ g + 2 + (a.G.m + a.G.m) < 2 ^ w ∧
      iw + (encParts a.lsJ).length < 2 ^ w ∧ dw + (encParts a.lsD).length < 2 ^ w ∧
      zo + a.Zl.length < 2 ^ w ∧ sw + a.G.n < 2 ^ w ∧ mt + a.G.n < 2 ^ w ∧
      mv + a.G.n < 2 ^ w ∧ gh + 2 + (a.G.m + a.G.m) < 2 ^ w ∧ h + a.T < 2 ^ w⌝ *
    Assn.list g a.G.encode * Assn.list iw (encParts a.lsJ) * Assn.list dw (encParts a.lsD) *
    Assn.list zo a.Zl * Assn.list sw a.SW * Assn.free mt a.G.n * Assn.free mv a.G.n *
    Assn.free gh (2 + (a.G.m + a.G.m)) * Assn.tank h a.T
  post a args r := ⨆ (g : ℕ) (iw : ℕ) (dw : ℕ) (zo : ℕ) (sw : ℕ) (mt : ℕ) (mv : ℕ) (gh : ℕ)
      (h : ℕ) (Lab : List ℕ) (u : ℕ),
    ⌜args = [g, iw, dw, zo, a.Zl.length, sw, a.G.n, a.G.m, a.x, a.t, a.o, a.lo, a.z, mt, mv,
        gh, h] ∧ r = 0 ∧ u ≤ a.T ∧ ∃ c, Wram.IsCompLabels a.GV c Lab⌝ *
    Assn.list g a.G.encode * Assn.list iw (encParts a.lsJ) * Assn.list dw (encParts a.lsD) *
    Assn.list zo a.Zl * Assn.list sw a.SW * Assn.list mt a.MT *
    Assn.list mv (l108VHW a.G.n a.NH Lab a.z) * Assn.list gh a.GH.encode *
    Assn.free (gh + a.GH.encode.length) (a.G.m + a.G.m - (a.GH.m + a.GH.m)) *
    Assn.block h u * Assn.tank (h + u) (a.T - u)

/-- The time of `l108FanNet`. -/
def l108FanNetCost (a : L108FanArg) (_ : List ℕ) : ℕ :=
  a.red.cost a.red.nk + 9 * a.red.nk + 30 * a.Zl.length + 190 * a.G.n + 310 * a.G.m +
    Wram.incBuildCost a.G.n a.G.m + Wram.componentsCost a.G.n a.G.m + 800

/-- The work area of `l108FanNet`, as one block. -/
theorem l108_fan_merge {h e n m : ℕ} {G' : Graph} (hG : G'.IsValid) (hn : G'.n = n)
    (he : e = h + n + m + n + n + m + 2 + m + m + n + 1 + (G'.m + G'.m) + (G'.m + G'.m))
    {R2 ME ZM NH EO Lab : List ℕ} (hR : R2.length = n) (hE : ME.length = m) (hZ : ZM.length = n)
    (hN : NH.length = n) (hEO : EO.length = m) (hL : Lab.length = n) (hm : G'.m ≤ m) :
    Assn.list h R2 * Assn.list (h + n) ME * Assn.list (h + n + m) ZM *
      Assn.list (h + n + m + n) NH * Assn.list (h + n + m + n + n) EO *
      Assn.list (h + n + m + n + n + m) G'.encode *
      Assn.free (h + n + m + n + n + m + G'.encode.length) (m + m - (G'.m + G'.m)) *
      Wram.incAssn (h + n + m + n + n + m + 2 + m + m) (h + n + m + n + n + m + 2 + m + m + n + 1)
        (h + n + m + n + n + m + 2 + m + m + n + 1 + (G'.m + G'.m)) G' *
      Assn.list e Lab * Assn.block (e + n) n ≤
    Assn.block h (n + m + n + n + m + (2 + (m + m)) + (n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) +
      n + n) := by
  subst hn he
  have hel : G'.encode.length = 2 + (G'.m + G'.m) := by
    simp only [Wram.encode_eq_cons, List.length_cons, length_edgeCells, Graph.m]
    wr_omega
  have hinc := l108_inc_le_block (h + G'.n + m + G'.n + G'.n + m + 2 + m + m) hG
  calc
    _ ≤ Assn.block h R2.length * Assn.block (h + G'.n) ME.length *
        Assn.block (h + G'.n + m) ZM.length * Assn.block (h + G'.n + m + G'.n) NH.length *
        Assn.block (h + G'.n + m + G'.n + G'.n) EO.length *
        Assn.block (h + G'.n + m + G'.n + G'.n + m) G'.encode.length *
        Assn.block (h + G'.n + m + G'.n + G'.n + m + G'.encode.length) (m + m - (G'.m + G'.m)) *
        Assn.block (h + G'.n + m + G'.n + G'.n + m + 2 + m + m)
          (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) *
        Assn.block (h + G'.n + m + G'.n + G'.n + m + 2 + m + m + G'.n + 1 + (G'.m + G'.m) +
          (G'.m + G'.m)) Lab.length *
        Assn.block (h + G'.n + m + G'.n + G'.n + m + 2 + m + m + G'.n + 1 + (G'.m + G'.m) +
          (G'.m + G'.m) + G'.n) G'.n := by
      gcongr
      all_goals first
        | exact Assn.list_le_block rfl
        | exact Assn.free_le_block _ _
    _ = _ := by
      rw [hR, hE, hZ, hN, hEO, hL]
      rw [l108_join _ _ rfl,
        l108_join (a := h) (b := h + G'.n + m) _ _ _,
        l108_join (a := h) (b := h + G'.n + m + G'.n) _ _ _,
        l108_join (a := h) (b := h + G'.n + m + G'.n + G'.n) _ _ _,
        l108_join (a := h) (b := h + G'.n + m + G'.n + G'.n + m) _ _ _,
        l108_join (a := h) (b := h + G'.n + m + G'.n + G'.n + m + G'.encode.length) _ _ _,
        l108_join (a := h) (b := h + G'.n + m + G'.n + G'.n + m + 2 + m + m) _ _ _,
        l108_join (a := h) (b := h + G'.n + m + G'.n + G'.n + m + 2 + m + m + G'.n + 1 +
          (G'.m + G'.m) + (G'.m + G'.m)) _ _ _,
        l108_join (a := h) (b := h + G'.n + m + G'.n + G'.n + m + 2 + m + m + G'.n + 1 +
          (G'.m + G'.m) + (G'.m + G'.m) + G'.n) _ _ _]
      · congr 1
        wr_omega
      all_goals wr_omega

set_option maxHeartbeats 2000000 in
/-- `l108FanNet` meets `l108FanNetSpec` in time `l108FanNetCost`. -/
theorem l108FanNet_meets {w : ℕ} {p : Program}
    {f or3P redP segP nhvP offP keepP incP compP vhP : ℕ}
    (hp : p.procs[f]? = some (l108FanNet or3P redP segP nhvP offP keepP incP compP vhP))
    (hor : Meets w p or3P ((l108PartsOr3Spec w).withCost fun x _ => 80 * x.2.2.2.2 + 60))
    (hred : Meets w p redP ((l108RedLegsSpec w).withCost fun a _ => a.cost a.nk + 9 * a.nk + 20))
    (hseg : Meets w p segP ((l108MarkSegSpec w).withCost fun x _ => 30 * x.2.2.1 + 20))
    (hnhv : Meets w p nhvP ((l108NHVSpec w).withCost fun x _ => 60 * x.1 + 20))
    (hoff : Meets w p offP ((l108EdgeOffSpec w).withCost fun x _ => 110 * x.1.m + 30))
    (hkeep : Meets w p keepP ((l108KeepGSpec w).withCost fun x _ => 60 * x.1.m + 40))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ =>
      Wram.incBuildCost x.1.n x.1.m))
    (hcomp : Meets w p compP ((Wram.componentsSpec w).withCost fun x _ =>
      Wram.componentsCost x.1.n x.1.m))
    (hvh : Meets w p vhP ((l108VHMSpec w).withCost fun x _ => 50 * x.1 + 20)) :
    Meets w p f ((l108FanNetSpec w).withCost l108FanNetCost) := by
  sep_enter ⟨G, lsD, lsJ, Zl, SW, x, t, o, lo, z, T⟩ with hw hG hZv hSW hz ho hD hJ hn2 hnA hnB
    hm3 hmA hmB hleg ht ht' hlo hsK hT hg hiw hdw hzo hsw hmt hmv hgh hh
  wr_set a : L108FanArg := ⟨G, lsD, lsJ, Zl, SW, x, t, o, lo, z, T⟩ with ha
  unfold l108FanNetCost
  unfold l108FanRoom at hT
  unfold Wram.componentsSpec Wram.compLabelsAssn at hcomp
  have hDl := encParts_length lsD
  have hJl := encParts_length lsJ
  have hR2l : (l108Reg2VW lsD G.n x).length = G.n := by simp only [l108Reg2VW, l108Or3W_length]
  have hE2l : (l108Reg2EW lsD G.m x).length = G.m := by simp only [l108Reg2EW, l108Or3W_length]
  -- the masks, at `h`
  wr_set R1 := T - (G.n + G.m + G.n + G.n + G.m + (2 + (G.m + G.m))) with hR1
  sep_apply (show Assn.tank h T = Assn.tank h
      (G.n + (G.m + (G.n + (G.n + (G.m + ((2 + (G.m + G.m)) + R1)))))) by congr 1; wr_omega)
  sep_apply (Assn.tank_take h G.n (G.m + (G.n + (G.n + (G.m + ((2 + (G.m + G.m)) + R1))))))
  sep_apply (Assn.tank_take (h + G.n) G.m (G.n + (G.n + (G.m + ((2 + (G.m + G.m)) + R1)))))
  sep_apply (Assn.tank_take (h + G.n + G.m) G.n (G.n + (G.m + ((2 + (G.m + G.m)) + R1))))
  sep_apply (Assn.tank_take (h + G.n + G.m + G.n) G.n (G.m + ((2 + (G.m + G.m)) + R1)))
  sep_apply (Assn.tank_take (h + G.n + G.m + G.n + G.n) G.m ((2 + (G.m + G.m)) + R1))
  sep_apply (Assn.tank_take (h + G.n + G.m + G.n + G.n + G.m) (2 + (G.m + G.m)) R1)
  sep_apply (show Assn.list h (List.replicate G.n 0) = Assn.free h G.n from rfl)
  sep_step from (lsD, 2, 12 + 2 * x, 14 + 5 * x, G.n)
  sep_apply (show Assn.list h (l108Or3W (encParts lsD) (partStart lsD 2)
      (partStart lsD (12 + 2 * x)) (partStart lsD (14 + 5 * x)) G.n) =
    Assn.list h (l108Reg2VW lsD G.n x) from rfl)
  sep_apply (show Assn.list (h + G.n) (List.replicate G.m 0) = Assn.free (h + G.n) G.m from rfl)
  sep_step from (lsD, 3, 16 + 8 * x, 18 + 11 * x, G.m)
  sep_apply (show Assn.list (h + G.n) (l108Or3W (encParts lsD) (partStart lsD 3)
      (partStart lsD (16 + 8 * x)) (partStart lsD (18 + 11 * x)) G.m) =
    Assn.list (h + G.n) (l108Reg2EW lsD G.m x) from rfl)
  -- the offsets of the legs
  have hcy := encParts_getD_start lsJ (i := 0) (by wr_omega)
  have hg0 := encParts_getD_start lsJ (i := 5 + o) (by wr_omega)
  have hg1 := encParts_getD_start lsJ (i := 6 + o) (by wr_omega)
  have hc0 := encParts_getD_start lsD (i := 4 + o) (by wr_omega)
  rw [show 5 + o + 1 = o + 6 by wr_omega] at hg0
  rw [show 6 + o + 1 = o + 7 by wr_omega] at hg1
  rw [show 4 + o + 1 = o + 5 by wr_omega] at hc0
  sep_step
  obtain rfl : cy = partStart lsJ 0 := by rw [hcy_1, ← List.getD_eq_getElem _ 0, hcy]
  sep_step
  obtain rfl : g0 = partStart lsJ (5 + o) := by rw [hg0_1, ← List.getD_eq_getElem _ 0, hg0]
  sep_step
  obtain rfl : g1 = partStart lsJ (6 + o) := by rw [hg1_1, ← List.getD_eq_getElem _ 0, hg1]
  sep_step
  obtain rfl : c0 = partStart lsD (4 + o) := by rw [hc0_1, ← List.getD_eq_getElem _ 0, hc0]
  -- the red legs
  have hleg' : ∀ k < a.red.nk, L108LegOk a.red.IW a.red.DW a.red.g0 a.red.c0 a.red.cy a.red.bv
      a.red.be a.red.R2 a.red.ME k := fun k hk =>
    l108LegOk_len (by rw [List.length_replicate]; exact hR2l.symm)
      (by rw [List.length_replicate]; exact hE2l.symm) (hleg k hk)
  sep_apply (show Assn.free mt G.n = Assn.list mt (List.replicate G.n 0) from rfl)
  have hR2l' : a.red.R2.length = G.n := hR2l
  have hE2l' : a.red.ME.length = G.m := hE2l
  have hMTl : a.red.MT.length = a.red.R2.length := by
    show (List.replicate G.n 0).length = _; rw [List.length_replicate]; exact hR2l.symm
  -- bounds for a.red
  have ha_t1 : 1 ≤ a.red.t := ht
  have ha_tw : a.red.t < 2 ^ w := ht'
  have ha_loxx : a.red.lo + a.red.xx < 2 ^ w := hlo
  have ha_iw : iw + a.red.IW.length < 2 ^ w := hiw
  have ha_dw : dw + a.red.DW.length < 2 ^ w := hdw
  sep_step from a.red
  sep_apply (show Assn.list iw a.red.IW = Assn.list iw (encParts lsJ) from rfl)
  sep_apply (show Assn.list dw a.red.DW = Assn.list dw (encParts lsD) from rfl)
  sep_apply (show Assn.list h a.red.R2 = Assn.list h (l108Reg2VW lsD G.n x) from rfl)
  sep_apply (show Assn.list (h + G.n)
      (l108Put a.red.ME (List.flatMap a.red.redE (List.range a.red.nk)) 1) =
    Assn.list (h + G.n) a.ME from rfl)
  sep_apply (show Assn.list mt
      (l108Put a.red.MT (List.flatMap a.red.redT (List.range a.red.nk)) 1) =
    Assn.list mt a.MT from rfl)
  have hMEl : a.ME.length = G.m := by
    show (l108Put _ _ _).length = _; rw [l108Put_length]; exact hE2l
  -- the mask of `Z₂`
  have hZi : ∀ i < Zl.length, Zl.getD (0 + i) 0 < (List.replicate G.n 0).length := by
    intro i hi
    rw [Nat.zero_add, List.length_replicate, List.getD_eq_getElem _ _ hi]
    exact hZv _ (List.getElem_mem hi)
  sep_step from (Zl, 0, Zl.length, List.replicate G.n 0, 1)
  sep_apply (show Assn.list (h + G.n + G.m)
      (l108Put (List.replicate G.n 0) ((Zl.drop 0).take Zl.length) 1) =
    Assn.list (h + G.n + G.m) (l108ZMask G.n Zl) by rw [List.drop_zero, List.take_length]; rfl)
  have hZl : (l108ZMask G.n Zl).length = G.n := by
    simp only [l108ZMask, l108Put_length, List.length_replicate]
  -- the vertices off the network
  sep_apply (show Assn.list (h + G.n + G.m + G.n) (List.replicate G.n 0) =
    Assn.free (h + G.n + G.m + G.n) G.n from rfl)
  sep_step from (G.n, l108Reg2VW lsD G.n x, l108ZMask G.n Zl, SW, o + 1)
  sep_apply (show Assn.list (h + G.n + G.m + G.n)
      (l108NHVW G.n (l108Reg2VW lsD G.n x) (l108ZMask G.n Zl) SW (o + 1)) =
    Assn.list (h + G.n + G.m + G.n) a.NH from rfl)
  have hNHl : a.NH.length = G.n := l108NHVW_length _ _ _ _ _
  -- the graph of the network on its vertices
  sep_apply (show Assn.list (h + G.n + G.m + G.n + G.n) (List.replicate G.m 0) =
    Assn.free (h + G.n + G.m + G.n + G.n) G.m from rfl)
  sep_step from (G, a.ME, a.NH)
  sep_apply (show Assn.list (h + G.n + G.m + G.n + G.n) (l108EdgeOffW G a.ME a.NH) =
    Assn.list (h + G.n + G.m + G.n + G.n) a.EO from rfl)
  have hEOl : a.EO.length = G.m := l108EdgeOffW_length _ _ _
  sep_apply (show Assn.list (h + G.n + G.m + G.n + G.n + G.m)
      (List.replicate (2 + (G.m + G.m)) 0) =
    Assn.free (h + G.n + G.m + G.n + G.n + G.m) (2 + (G.m + G.m)) from rfl)
  sep_step from (G, a.EO)
  wr_set G' := l108Keep G a.EO with hG'
  have hG'n : G'.n = G.n := rfl
  have hkm : G'.m ≤ G.m := l108Keep_m_le G a.EO
  have hkv : G'.IsValid := l108Keep_isValid hG a.EO
  -- its incidence arrays and its components
  wr_set Q2 := R1 - (G.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) with hQ2
  sep_apply (show Assn.tank (h + G.n + G.m + G.n + G.n + G.m + (2 + (G.m + G.m))) R1 =
      Assn.tank (h + G.n + G.m + G.n + G.n + G.m + 2 + G.m + G.m)
        (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m) + Q2) by
    rw [hG'n]; congr 1 <;> wr_omega)
  sep_step from (G', Q2)
  subst he
  wr_set e := h + G.n + G.m + G.n + G.n + G.m + 2 + G.m + G.m + G'.n + 1 + (G'.m + G'.m) +
    (G'.m + G'.m) with he
  wr_set Q3 := Q2 - (G.n + G.n) with hQ3
  sep_apply (show Assn.tank (h + G.n + G.m + G.n + G.n + G.m + 2 + G.m + G.m +
      (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m))) Q2 = Assn.tank e (G'.n + G'.n + Q3) by
    rw [hG'n]; congr 1 <;> wr_omega)
  sep_apply (Wram.incAssn_eq (h + G.n + G.m + G.n + G.n + G.m + 2 + G.m + G.m)
    (h + G.n + G.m + G.n + G.n + G.m + 2 + G.m + G.m + G'.n + 1)
    (h + G.n + G.m + G.n + G.n + G.m + 2 + G.m + G.m + G'.n + 1 + (G'.m + G'.m)) G')
  sep_step from (G', Q3)
  have hCL := ‹Wram.IsCompLabels G' _ L›
  have hLl : L.length = G.n := hCL.1
  -- the component of `z`
  have hev : e + G.n < 2 ^ w := by rw [he]; wr_omega
  sep_step from (G.n, a.NH, L, z)
  -- the graph of the network
  sep_step from (G, a.ME)
  sep_apply (show Assn.list gh (l108Keep G a.ME).encode = Assn.list gh a.GH.encode from rfl)
  sep_apply (show Assn.free (gh + (l108Keep G a.ME).encode.length)
      (G.m + G.m - ((l108Keep G a.ME).m + (l108Keep G a.ME).m)) =
    Assn.free (gh + a.GH.encode.length) (G.m + G.m - (a.GH.m + a.GH.m)) from rfl)
  -- the work area, as one block
  sep_apply (show Assn.adj (h + G.n + G.m + G.n + G.n + G.m + 2 + G.m + G.m)
      (h + G.n + G.m + G.n + G.n + G.m + 2 + G.m + G.m + G.n + 1) G'.n (Wram.incNbrList G') *
      Assn.list (h + G.n + G.m + G.n + G.n + G.m + 2 + G.m + G.m + G'.n + 1 + (G'.m + G'.m))
        (targets G'.n (Wram.incEidList G')) =
    Wram.incAssn (h + G.n + G.m + G.n + G.n + G.m + 2 + G.m + G.m)
      (h + G.n + G.m + G.n + G.n + G.m + 2 + G.m + G.m + G.n + 1)
      (h + G.n + G.m + G.n + G.n + G.m + 2 + G.m + G.m + G.n + 1 + (G'.m + G'.m)) G' from rfl)
  sep_apply (show Assn.block (e + G'.n) G'.n = Assn.block (e + G.n) G.n from rfl)
  sep_apply (l108_fan_merge (h := h) (e := e) (n := G.n) (m := G.m) hkv hG'n (by rw [he, hG'n])
    (R2 := l108Reg2VW lsD G.n x) (ME := a.ME) (ZM := l108ZMask G.n Zl) (NH := a.NH) (EO := a.EO)
    (Lab := L) hR2l hMEl hZl hNHl hEOl hLl hkm)
  sep_apply (show Assn.tank (e + (G'.n + G'.n)) Q3 =
      Assn.tank (h + (G.n + G.m + G.n + G.n + G.m + (2 + (G.m + G.m)) +
        (G.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) + G.n + G.n))
      (T - (G.n + G.m + G.n + G.n + G.m + (2 + (G.m + G.m)) +
        (G.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) + G.n + G.n)) by
    congr 1
    all_goals wr_omega)
  have hib : Wram.incBuildCost G'.n G'.m ≤ Wram.incBuildCost G.n G.m := by
    unfold Wram.incBuildCost; rw [hG'n]; wr_omega
  have hcb : Wram.componentsCost G'.n G'.m ≤ Wram.componentsCost G.n G.m := by
    unfold Wram.componentsCost; rw [hG'n]; wr_omega
  have e1 : a.G.n = G.n := rfl
  have e2 : a.G.m = G.m := rfl
  have e3 : a.Zl.length = Zl.length := rfl
  have e4 : Wram.incBuildCost a.G.n a.G.m = Wram.incBuildCost G.n G.m := rfl
  have e5 : Wram.componentsCost a.G.n a.G.m = Wram.componentsCost G.n G.m := rfl
  have e6 : a.T = T := rfl
  sep_step
  all_goals exact ⟨_, hCL⟩

end

end MinorDecomp

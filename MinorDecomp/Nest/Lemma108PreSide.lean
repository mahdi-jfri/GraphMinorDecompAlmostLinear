module

public import MinorDecomp.Nest.Lemma108SepCut
public import MinorDecomp.Nest.Lemma108SideProg
public import MinorDecomp.Wram.Components
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The side words of the split (a step of `splitEntry`, the program)

After the cut, the split gives each vertex a side: the side of the boundary cycle that
reaches it in the region at level `x` without `Z₂`, or the annulus that holds it.
`Drawn.sideWords_eq` says how to read these words off masks and component labels. `l108PreSide`
writes them. It works in a tank:

1. `l108MarkSeg` writes the mask of `Z₂` from its list;
2. `l108PartsOr3` writes the masks of the vertices and of the edges of the region at level `x`;
3. `l108EdgeOff` keeps the edges of the region with no end in `Z₂`, and `l108KeepG` writes this
   graph; `incBuild` and `components` label its components;
4. `l108RimLab` writes the side of each label: `1` at the labels of the boundary cycle of opening
   `0`, then `2` at the labels of the boundary cycle of opening `1`;
5. `l108SideWP` writes the side word of each vertex. The masks of the two annuli are parts
   `12 + 2x` and `14 + 5x` of the words of the drawing (the closed insides at level `2x - 1`),
   read in place.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The side words of the vertices, from the list of `Z₂` at `zo`. -/
wram_def l108PreSide (segP or3P offP keepP incP compP labP sideP : ℕ)
    (g, zo, z, dw, n, m, x, h, dst) {
  y := segP(zo, 0, z, h, 1)
  y := or3P(dw, 2, 12 + x, 14 + 4 * x, n, h + n)
  y := or3P(dw, 3, 16 + 7 * x, 18 + 10 * x, m, h + n + n)
  y := offP(g, h + n + n, h, h + n + n + m)
  y := keepP(g, h + n + n + m, h + n + n + m + m)
  e := incP(h + n + n + m + m, h + n + n + m + m + 2 + m + m)
  y := compP(h + n + n + m + m + 2 + m + m, h + n + n + m + m + 2 + m + m + n + 1, n, e)
  y := labP(dw, 0, x, e, e + n + n, 1)
  y := labP(dw, 1, x, e, e + n + n, 2)
  a0 := mem[dw + 13 + 2 * x]
  a1 := mem[dw + 15 + 5 * x]
  y := sideP(n, dw, a0, a1, h + n, h, e, e + n + n, dst)
  return 0
}

/-- The input of `l108PreSide`. -/
structure L108SideArg where
  /-- The graph. -/
  G : Graph
  /-- The list of `Z₂`. -/
  Zl : List ℕ
  /-- The parts of the words of the drawing. -/
  lsD : List (List ℕ)
  /-- The width `x`. -/
  x : ℕ
  /-- The size of the tank. -/
  T : ℕ

/-- The mask of `n` words with `1` at the words of `Zl`. -/
def l108ZMask (n : ℕ) (Zl : List ℕ) : List ℕ := l108Put (List.replicate n 0) Zl 1

/-- The graph of the region at level `x` with only the edges that miss `Zl`. -/
def l108OffG (G : Graph) (lsD : List (List ℕ)) (Zl : List ℕ) (x : ℕ) : Graph :=
  l108Keep G (l108EdgeOffW G (l108RegEW lsD G.m x) (l108ZMask G.n Zl))

/-- The side of each label: `2` at the labels of the boundary cycle of opening `1`, `1` at the other
labels of the boundary cycle of opening `0`. -/
def l108SideLW (n : ℕ) (DW Lab : List ℕ) (x : ℕ) : List ℕ :=
  l108SideL n ((l108RimW DW 0 x).map (Lab.getD · 0)) ((l108RimW DW 1 x).map (Lab.getD · 0))

/-- The side words that `l108PreSide` writes, for the labels `Lab`. -/
def l108PreSideW (n : ℕ) (lsD : List (List ℕ)) (Zl Lab : List ℕ) (x : ℕ) : List ℕ :=
  l108SideWs n ((encParts lsD).drop (partStart lsD (12 + 2 * x)))
    ((encParts lsD).drop (partStart lsD (14 + 5 * x))) (l108RegVW lsD n x) (l108ZMask n Zl) Lab
    (l108SideLW n (encParts lsD) Lab x)

/-- The room that `l108PreSide` takes from the tank. -/
def l108PreSideRoom (n m : ℕ) : ℕ :=
  n + n + m + m + (2 + (m + m)) + (n + 1 + (m + m) + (m + m)) + (n + n) + n

/-- The spec of `l108PreSide`. Post: the side words, for labels `Lab` of the components of
`l108OffG`. -/
def l108PreSideSpec (w : ℕ) : Spec L108SideArg where
  pre a args := ⨆ (g : ℕ) (zo : ℕ) (dw : ℕ) (h : ℕ) (dst : ℕ),
    ⌜args = [g, zo, a.Zl.length, dw, a.G.n, a.G.m, a.x, h, dst] ∧ 3 < 2 ^ w ∧ a.G.IsValid ∧
      (∀ v ∈ a.Zl, v < a.G.n) ∧ 18 + 10 * a.x < a.lsD.length ∧
      a.G.n ≤ (a.lsD.getD 2 []).length ∧ a.G.n ≤ (a.lsD.getD (12 + a.x) []).length ∧
      a.G.n ≤ (a.lsD.getD (14 + 4 * a.x) []).length ∧ a.G.m ≤ (a.lsD.getD 3 []).length ∧
      a.G.m ≤ (a.lsD.getD (16 + 7 * a.x) []).length ∧
      a.G.m ≤ (a.lsD.getD (18 + 10 * a.x) []).length ∧
      a.G.n ≤ (a.lsD.getD (12 + 2 * a.x) []).length ∧
      a.G.n ≤ (a.lsD.getD (14 + 5 * a.x) []).length ∧
      L108RimOk (encParts a.lsD) 0 a.x ∧ (∀ v ∈ l108RimW (encParts a.lsD) 0 a.x, v < a.G.n) ∧
      L108RimOk (encParts a.lsD) 1 a.x ∧ (∀ v ∈ l108RimW (encParts a.lsD) 1 a.x, v < a.G.n) ∧
      l108PreSideRoom a.G.n a.G.m ≤ a.T ∧ g + 2 + (a.G.m + a.G.m) < 2 ^ w ∧
      zo + a.Zl.length < 2 ^ w ∧ dw + (encParts a.lsD).length < 2 ^ w ∧ h + a.T < 2 ^ w ∧
      dst + a.G.n < 2 ^ w⌝ *
    Assn.list g a.G.encode * Assn.list zo a.Zl * Assn.list dw (encParts a.lsD) *
    Assn.free dst a.G.n * Assn.tank h a.T
  post a args r := ⨆ (g : ℕ) (zo : ℕ) (dw : ℕ) (h : ℕ) (dst : ℕ) (Lab : List ℕ) (u : ℕ),
    ⌜args = [g, zo, a.Zl.length, dw, a.G.n, a.G.m, a.x, h, dst] ∧ r = 0 ∧ u ≤ a.T ∧
      ∃ c, Wram.IsCompLabels (l108OffG a.G a.lsD a.Zl a.x) c Lab⌝ *
    Assn.list g a.G.encode * Assn.list zo a.Zl * Assn.list dw (encParts a.lsD) *
    Assn.list dst (l108PreSideW a.G.n a.lsD a.Zl Lab a.x) * Assn.block h u *
    Assn.tank (h + u) (a.T - u)

/-- The time of `l108PreSide`. -/
def l108PreSideCost (a : L108SideArg) (_ : List ℕ) : ℕ :=
  30 * a.Zl.length + 160 * a.G.n + 250 * a.G.m +
    Wram.incBuildCost a.G.n (l108OffG a.G a.lsD a.Zl a.x).m +
    Wram.componentsCost a.G.n (l108OffG a.G a.lsD a.Zl a.x).m +
    30 * (l108RimW (encParts a.lsD) 0 a.x).length + 30 * (l108RimW (encParts a.lsD) 1 a.x).length +
    900

/-- The work area of `l108PreSide`, as one block. -/
theorem l108_side_merge {h e n m : ℕ} {G' : Graph} (hG : G'.IsValid) (hn : G'.n = n)
    (he : e = h + n + n + m + m + 2 + m + m + n + 1 + (G'.m + G'.m) + (G'.m + G'.m))
    {Zm V E EO Lab SL : List ℕ} (hZ : Zm.length = n) (hV : V.length = n) (hE : E.length = m)
    (hEO : EO.length = m) (hL : Lab.length = n) (hS : SL.length = n) (hm : G'.m ≤ m) :
    Assn.list h Zm * Assn.list (h + n) V * Assn.list (h + n + n) E *
      Assn.list (h + n + n + m) EO * Assn.list (h + n + n + m + m) G'.encode *
      Assn.free (h + n + n + m + m + G'.encode.length) (m + m - (G'.m + G'.m)) *
      Wram.incAssn (h + n + n + m + m + 2 + m + m) (h + n + n + m + m + 2 + m + m + n + 1)
        (h + n + n + m + m + 2 + m + m + n + 1 + (G'.m + G'.m)) G' *
      Assn.list e Lab * Assn.block (e + n) n * Assn.list (e + n + n) SL ≤
    Assn.block h (n + n + m + m + (2 + (m + m)) + (n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) + n +
      n + n) := by
  subst hn he
  have hel : G'.encode.length = 2 + (G'.m + G'.m) := by
    simp only [Wram.encode_eq_cons, List.length_cons, length_edgeCells, Graph.m]
    wr_omega
  have hinc := l108_inc_le_block (h + G'.n + G'.n + m + m + 2 + m + m) hG
  calc
    _ ≤ Assn.block h Zm.length * Assn.block (h + G'.n) V.length *
        Assn.block (h + G'.n + G'.n) E.length * Assn.block (h + G'.n + G'.n + m) EO.length *
        Assn.block (h + G'.n + G'.n + m + m) G'.encode.length *
        Assn.block (h + G'.n + G'.n + m + m + G'.encode.length) (m + m - (G'.m + G'.m)) *
        Assn.block (h + G'.n + G'.n + m + m + 2 + m + m)
          (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) *
        Assn.block (h + G'.n + G'.n + m + m + 2 + m + m + G'.n + 1 + (G'.m + G'.m) +
          (G'.m + G'.m)) Lab.length *
        Assn.block (h + G'.n + G'.n + m + m + 2 + m + m + G'.n + 1 + (G'.m + G'.m) +
          (G'.m + G'.m) + G'.n) G'.n *
        Assn.block (h + G'.n + G'.n + m + m + 2 + m + m + G'.n + 1 + (G'.m + G'.m) +
          (G'.m + G'.m) + G'.n + G'.n) SL.length := by
      gcongr
      all_goals first
        | exact Assn.list_le_block rfl
        | exact Assn.free_le_block _ _
    _ = _ := by
      rw [hZ, hV, hE, hEO, hL, hS]
      rw [l108_join _ _ rfl,
        l108_join (a := h) (b := h + G'.n + G'.n) _ _ _,
        l108_join (a := h) (b := h + G'.n + G'.n + m) _ _ _,
        l108_join (a := h) (b := h + G'.n + G'.n + m + m) _ _ _,
        l108_join (a := h) (b := h + G'.n + G'.n + m + m + G'.encode.length) _ _ _,
        l108_join (a := h) (b := h + G'.n + G'.n + m + m + 2 + m + m) _ _ _,
        l108_join (a := h) (b := h + G'.n + G'.n + m + m + 2 + m + m + G'.n + 1 +
          (G'.m + G'.m) + (G'.m + G'.m)) _ _ _,
        l108_join (a := h) (b := h + G'.n + G'.n + m + m + 2 + m + m + G'.n + 1 +
          (G'.m + G'.m) + (G'.m + G'.m) + G'.n) _ _ _,
        l108_join (a := h) (b := h + G'.n + G'.n + m + m + 2 + m + m + G'.n + 1 +
          (G'.m + G'.m) + (G'.m + G'.m) + G'.n + G'.n) _ _ _]
      · congr 1
        wr_omega
      all_goals wr_omega

set_option maxHeartbeats 2000000 in
/-- `l108PreSide` meets `l108PreSideSpec` in time `l108PreSideCost`. -/
theorem l108PreSide_meets {w : ℕ} {p : Program}
    {f segP or3P offP keepP incP compP labP sideP : ℕ}
    (hp : p.procs[f]? = some (l108PreSide segP or3P offP keepP incP compP labP sideP))
    (hseg : Meets w p segP ((l108MarkSegSpec w).withCost fun x _ => 30 * x.2.2.1 + 20))
    (hor : Meets w p or3P ((l108PartsOr3Spec w).withCost fun x _ => 80 * x.2.2.2.2 + 60))
    (hoff : Meets w p offP ((l108EdgeOffSpec w).withCost fun x _ => 110 * x.1.m + 30))
    (hkeep : Meets w p keepP ((l108KeepGSpec w).withCost fun x _ => 60 * x.1.m + 40))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ =>
      Wram.incBuildCost x.1.n x.1.m))
    (hcomp : Meets w p compP ((Wram.componentsSpec w).withCost fun x _ =>
      Wram.componentsCost x.1.n x.1.m))
    (hlab : Meets w p labP ((l108RimLabSpec w).withCost fun x _ =>
      30 * (l108RimW x.1 x.2.1 x.2.2.1).length + 100))
    (hside : Meets w p sideP ((l108SideWPSpec w).withCost fun x _ => 80 * x.1 + 20)) :
    Meets w p f ((l108PreSideSpec w).withCost l108PreSideCost) := by
  sep_enter ⟨G, Zl, lsD, x, T⟩ with hw hG hZv hD hn2 hnA hnB hm3 hmA hmB hn0 hn1 hR0 hR0v hR1
    hR1v hT hg hzo hdw hh hdst
  unfold l108PreSideCost l108OffG
  unfold l108PreSideRoom at hT
  unfold Wram.componentsSpec Wram.compLabelsAssn at hcomp
  have hkm := l108Keep_m_le G (l108EdgeOffW G (l108RegEW lsD G.m x) (l108ZMask G.n Zl))
  have hkv := l108Keep_isValid hG (l108EdgeOffW G (l108RegEW lsD G.m x) (l108ZMask G.n Zl))
  have hDl := encParts_length lsD
  have hA0 := partStart_add_le lsD (i := 12 + 2 * x) (by wr_omega)
  have hA1 := partStart_add_le lsD (i := 14 + 5 * x) (by wr_omega)
  have hs0 := encParts_getD_start lsD (i := 12 + 2 * x) (by wr_omega)
  have hs1 := encParts_getD_start lsD (i := 14 + 5 * x) (by wr_omega)
  -- the masks, at `h`
  wr_set R1 := T - (G.n + G.n + G.m + G.m + (2 + (G.m + G.m))) with hR1
  sep_apply (show Assn.tank h T =
      Assn.tank h (G.n + (G.n + (G.m + (G.m + ((2 + (G.m + G.m)) + R1))))) by congr 1; wr_omega)
  sep_apply (Assn.tank_take h G.n (G.n + (G.m + (G.m + ((2 + (G.m + G.m)) + R1)))))
  sep_apply (Assn.tank_take (h + G.n) G.n (G.m + (G.m + ((2 + (G.m + G.m)) + R1))))
  sep_apply (Assn.tank_take (h + G.n + G.n) G.m (G.m + ((2 + (G.m + G.m)) + R1)))
  sep_apply (Assn.tank_take (h + G.n + G.n + G.m) G.m ((2 + (G.m + G.m)) + R1))
  sep_apply (Assn.tank_take (h + G.n + G.n + G.m + G.m) (2 + (G.m + G.m)) R1)
  have hZi : ∀ i < Zl.length, Zl.getD (0 + i) 0 < (List.replicate G.n 0).length := by
    intro i hi
    rw [Nat.zero_add, List.length_replicate, List.getD_eq_getElem _ _ hi]
    exact hZv _ (List.getElem_mem hi)
  sep_step from (Zl, 0, Zl.length, List.replicate G.n 0, 1)
  sep_apply (show Assn.list h (l108Put (List.replicate G.n 0) ((Zl.drop 0).take Zl.length) 1) =
    Assn.list h (l108ZMask G.n Zl) by rw [List.drop_zero, List.take_length]; rfl)
  sep_apply (show Assn.list (h + G.n) (List.replicate G.n 0) = Assn.free (h + G.n) G.n from rfl)
  sep_step from (lsD, 2, 12 + x, 14 + 4 * x, G.n)
  sep_apply (show Assn.list (h + G.n) (l108Or3W (encParts lsD) (partStart lsD 2)
      (partStart lsD (12 + x)) (partStart lsD (14 + 4 * x)) G.n) =
    Assn.list (h + G.n) (l108RegVW lsD G.n x) from rfl)
  sep_apply (show Assn.list (h + G.n + G.n) (List.replicate G.m 0) =
    Assn.free (h + G.n + G.n) G.m from rfl)
  sep_step from (lsD, 3, 16 + 7 * x, 18 + 10 * x, G.m)
  sep_apply (show Assn.list (h + G.n + G.n) (l108Or3W (encParts lsD) (partStart lsD 3)
      (partStart lsD (16 + 7 * x)) (partStart lsD (18 + 10 * x)) G.m) =
    Assn.list (h + G.n + G.n) (l108RegEW lsD G.m x) from rfl)
  -- the graph of the region without `Z₂`
  sep_apply (show Assn.list (h + G.n + G.n + G.m) (List.replicate G.m 0) =
    Assn.free (h + G.n + G.n + G.m) G.m from rfl)
  sep_step from (G, l108RegEW lsD G.m x, l108ZMask G.n Zl)
  all_goals try (simp only [l108RegEW, l108ZMask, l108Or3W_length, l108Put_length,
    List.length_replicate]; done)
  sep_apply (show Assn.list (h + G.n + G.n + G.m + G.m) (List.replicate (2 + (G.m + G.m)) 0) =
    Assn.free (h + G.n + G.n + G.m + G.m) (2 + (G.m + G.m)) from rfl)
  sep_step from (G, l108EdgeOffW G (l108RegEW lsD G.m x) (l108ZMask G.n Zl))
  wr_set G' := l108Keep G (l108EdgeOffW G (l108RegEW lsD G.m x) (l108ZMask G.n Zl)) with hG'
  have hG'n : G'.n = G.n := rfl
  -- its incidence arrays and its components
  wr_set R2 := R1 - (G.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) with hR2
  sep_apply (show Assn.tank (h + G.n + G.n + G.m + G.m + (2 + (G.m + G.m))) R1 =
      Assn.tank (h + G.n + G.n + G.m + G.m + 2 + G.m + G.m)
        (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m) + R2) by
    rw [hG'n]; congr 1 <;> wr_omega)
  sep_step from (G', R2)
  subst he
  wr_set e := h + G.n + G.n + G.m + G.m + 2 + G.m + G.m + G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)
    with he
  wr_set R3 := R2 - (G.n + G.n) with hR3
  sep_apply (show Assn.tank (h + G.n + G.n + G.m + G.m + 2 + G.m + G.m +
      (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m))) R2 = Assn.tank e (G'.n + G'.n + R3) by
    rw [hG'n]; congr 1 <;> wr_omega)
  sep_apply (Wram.incAssn_eq (h + G.n + G.n + G.m + G.m + 2 + G.m + G.m)
    (h + G.n + G.n + G.m + G.m + 2 + G.m + G.m + G'.n + 1)
    (h + G.n + G.n + G.m + G.m + 2 + G.m + G.m + G'.n + 1 + (G'.m + G'.m)) G')
  sep_step from (G', R3)
  have hCL := ‹Wram.IsCompLabels G' _ L›
  have hLl : L.length = G.n := hCL.1
  -- the side of each label, at `e + n + n`
  wr_set R4 := R3 - G.n with hR4
  sep_apply (show Assn.tank (e + (G'.n + G'.n)) R3 = Assn.tank (e + G.n + G.n) (G.n + R4) by
    rw [hG'n]; congr 1 <;> wr_omega)
  sep_apply (Assn.tank_take (e + G.n + G.n) G.n R4)
  have hlab0 : ∀ v ∈ l108RimW (encParts lsD) 0 x,
      v < L.length ∧ L.getD v 0 < (List.replicate G.n 0).length := by
    intro v hv
    have := hR0v v hv
    rw [hLl, List.length_replicate]
    exact ⟨this, lt_of_le_of_lt (hCL.getD_le this) this⟩
  have hlab1 : ∀ v ∈ l108RimW (encParts lsD) 1 x, v < L.length ∧ L.getD v 0 <
      (l108Put (List.replicate G.n 0) ((l108RimW (encParts lsD) 0 x).map (L.getD · 0)) 1).length := by
    intro v hv
    have := hR1v v hv
    rw [hLl, l108Put_length, List.length_replicate]
    exact ⟨this, lt_of_le_of_lt (hCL.getD_le this) this⟩
  sep_step from (encParts lsD, 0, x, L, List.replicate G.n 0, 1)
  sep_step from (encParts lsD, 1, x, L,
    l108Put (List.replicate G.n 0) ((l108RimW (encParts lsD) 0 x).map (L.getD · 0)) 1, 2)
  sep_apply (show Assn.list (e + G.n + G.n) (l108Put (l108Put (List.replicate G.n 0)
      ((l108RimW (encParts lsD) 0 x).map (L.getD · 0)) 1)
      ((l108RimW (encParts lsD) 1 x).map (L.getD · 0)) 2) =
    Assn.list (e + G.n + G.n) (l108SideLW G.n (encParts lsD) L x) from rfl)
  -- the side words
  sep_step
  obtain rfl : a0 = partStart lsD (12 + 2 * x) :=
    ha0.trans ((l108_getElem_getD _ (by wr_omega)).trans hs0)
  sep_step
  obtain rfl : a1 = partStart lsD (14 + 5 * x) :=
    ha1.trans ((l108_getElem_getD _ (by wr_omega)).trans hs1)
  have hSL : ∀ v < G.n, L.getD v 0 < (l108SideLW G.n (encParts lsD) L x).length := by
    intro v hv
    simp only [l108SideLW, l108SideL, l108Put_length, List.length_replicate]
    exact lt_of_le_of_lt (hCL.getD_le hv) hv
  have hVl : (l108RegVW lsD G.n x).length = G.n := by simp only [l108RegVW, l108Or3W_length]
  have hZl : (l108ZMask G.n Zl).length = G.n := by
    simp only [l108ZMask, l108Put_length, List.length_replicate]
  have hSLl : (l108SideLW G.n (encParts lsD) L x).length = G.n := by
    simp only [l108SideLW, l108SideL, l108Put_length, List.length_replicate]
  sep_step from (G.n, encParts lsD, partStart lsD (12 + 2 * x), partStart lsD (14 + 5 * x),
    l108RegVW lsD G.n x, l108ZMask G.n Zl, L, l108SideLW G.n (encParts lsD) L x)
  sep_apply (show Assn.list dst (l108SideWs G.n ((encParts lsD).drop (partStart lsD (12 + 2 * x)))
      ((encParts lsD).drop (partStart lsD (14 + 5 * x))) (l108RegVW lsD G.n x) (l108ZMask G.n Zl) L
      (l108SideLW G.n (encParts lsD) L x)) = Assn.list dst (l108PreSideW G.n lsD Zl L x) from rfl)
  -- the work area, as one block
  sep_apply (show Assn.adj (h + G.n + G.n + G.m + G.m + 2 + G.m + G.m)
      (h + G.n + G.n + G.m + G.m + 2 + G.m + G.m + G.n + 1) G'.n (Wram.incNbrList G') *
      Assn.list (h + G.n + G.n + G.m + G.m + 2 + G.m + G.m + G'.n + 1 + (G'.m + G'.m))
        (targets G'.n (Wram.incEidList G')) =
    Wram.incAssn (h + G.n + G.n + G.m + G.m + 2 + G.m + G.m)
      (h + G.n + G.n + G.m + G.m + 2 + G.m + G.m + G.n + 1)
      (h + G.n + G.n + G.m + G.m + 2 + G.m + G.m + G.n + 1 + (G'.m + G'.m)) G' from rfl)
  sep_apply (show Assn.block (e + G'.n) G'.n = Assn.block (e + G.n) G.n from rfl)
  sep_apply (l108_side_merge (h := h) (e := e) (n := G.n) (m := G.m) hkv hG'n (by rw [he, hG'n])
    (Zm := l108ZMask G.n Zl) (V := l108RegVW lsD G.n x) (E := l108RegEW lsD G.m x)
    (EO := l108EdgeOffW G (l108RegEW lsD G.m x) (l108ZMask G.n Zl)) (Lab := L)
    (SL := l108SideLW G.n (encParts lsD) L x) hZl hVl (by simp only [l108RegEW, l108Or3W_length])
    (by simp only [l108EdgeOffW_length]) hLl hSLl hkm)
  sep_apply (show Assn.tank (e + G.n + G.n + G.n) R4 =
      Assn.tank (h + (G.n + G.n + G.m + G.m + (2 + (G.m + G.m)) +
        (G.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) + G.n + G.n + G.n))
      (T - (G.n + G.n + G.m + G.m + (2 + (G.m + G.m)) +
        (G.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) + G.n + G.n + G.n)) by
    congr 1
    all_goals wr_omega)
  sep_step
  all_goals try first
    | exact ⟨_, hCL⟩
    | wr_omega
    | (rw [hG'n]; wr_omega)

end

end MinorDecomp

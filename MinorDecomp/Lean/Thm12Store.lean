module

public import MinorDecomp.Lean.Thm12Build
public import MinorDecomp.Lean.BodlLiftLoad
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: Main Lemma 4.2 with its work areas

`thStore` makes an empty store with all capacities equal to `C` (`sbdInit`), cuts the arrays of
Main Lemma 4.2 from a zero area, and runs Main Lemma 4.2 (`thTdsBuild`) on the graph `G` at `gE`
and the decomposition `D`, given as the bag arrays at `bo`, `bb` and the incidence lists of its
tree at `o`, `b`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The input of `thStore`. -/
structure StIn where
  G : Graph
  D : TreeDecomp
  k : ℕ
  C : ℕ
  room : ℕ

namespace StIn

variable (x : StIn)

/-- The number of hyperedges of `H(G)`. -/
abbrev N : ℕ := x.G.n + x.G.m

/-- The words of the empty store. -/
abbrev SS : ℕ := sbdSpace x.C x.C x.C x.C x.C x.C x.C

/-- The words of the arrays of Main Lemma 4.2 after the store. -/
abbrev A : ℕ :=
  (x.D.k + x.D.k + x.G.n) + 2 + x.N + x.N + x.D.k + x.D.k + x.D.k + x.D.k + x.D.k + x.D.k +
    (x.D.k + 1) + (x.N + x.D.k + 1) + x.G.n + (x.N + x.D.k) + x.room + x.room + x.room +
    x.room + (x.room + x.room) + x.room + 2 + 2 + 2

/-- The words of `thStore`. -/
abbrev Z : ℕ := x.SS + x.A

/-- The layout of the store. -/
abbrev L (h : ℕ) : SBDLayout := mkSBDLayout h x.C x.C x.C x.C x.C x.C x.C

/-- What `thStore` needs: the hypotheses of Main Lemma 4.2 for `k`, with capacities `C` and the
room `room` at least `buildRoom`. -/
structure Ok (w : ℕ) : Prop where
  hGs : x.G.IsSimple
  hN3 : 3 ≤ x.N
  hD : x.D.IsTreeDecomposition x.G
  hunbr : x.D.IsUnbreakable x.G (2 * x.k) x.k
  hk : 1 ≤ x.k
  hadh : ∀ s t : Fin x.D.k, x.D.tree.Adj s t → (x.D.bag s ∩ x.D.bag t).card ≤ 2 * x.k
  hcap : BuildCaps x.N x.G.n x.D.k (2 * x.k) x.C x.C x.C x.C x.C x.C x.C
  hw : BuildWords w x.N x.D.k (2 * x.k) x.C x.C x.C x.C x.C x.C
  hroom : buildRoom x.N x.D.k (2 * x.k) ≤ x.room
  hC : 1 ≤ x.C

end StIn

/-- Make the store and run Main Lemma 4.2. -/
wram_def thStore (initP buildP : ℕ) (gE, bo, bb, o, b, n, m, K, C, room, Z) {
  hc := initP(C, C, C, C, C, C, C, Z)
  N := n + m
  wP := hc + (K + K + n)
  atP := wP + 2
  oneP := atP + N
  acP := oneP + N
  cntP := acP + K
  dP := cntP + K
  brP := dP + K
  zP := brP + K
  nbP := zP + K
  hdP := nbP + K
  nxP := hdP + (K + 1)
  hasP := nxP + (N + K + 1)
  arP := hasP + n
  cP := arP + (N + K)
  vOutP := cP + room
  bdOutP := vOutP + room
  gBdOutP := bdOutP + room
  tcP := gBdOutP + room
  moP := tcP + (room + room)
  ohP := moP + room
  o2P := ohP + 2
  om2P := o2P + 2
  x := buildP(o, b, bo, bb, hc, gE + 2, wP, atP, oneP, acP, cntP, dP, brP, zP, nbP, hdP, nxP,
    Z, hasP, arP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P, n, m, K)
  return 0
}

/-- The spec of `thStore`. Post: a store with the layout `x.L Z` that holds a valid superbranch
decomposition of `H(G)` with adhesions, `(2k, k)`-unbreakable, with adhesion size at most `2k`;
its capacities are `C`, and its counters are at most `4 room + 1`. -/
def thStoreSpec (w : ℕ) : Spec StIn where
  pre := fun x args => ⨆ (gE : ℕ) (bo : ℕ) (bb : ℕ) (o : ℕ) (b : ℕ) (Z : ℕ),
    ⌜args = [gE, bo, bb, o, b, x.G.n, x.G.m, x.D.k, x.C, x.room, Z] ∧ x.Ok w ∧
      gE + 2 + 2 * x.G.m < 2 ^ w ∧ Z + x.Z < 2 ^ w⌝ *
    Assn.list gE x.G.encode * Assn.adj bo bb x.D.k (cliqBags x.D) *
      Assn.adj o b x.D.k (incNbrList (bdTreeGraph x.D)) * Assn.free Z x.Z
  post := fun x args r => ⨆ (gE : ℕ) (bo : ℕ) (bb : ℕ) (o : ℕ) (b : ℕ) (Z : ℕ) (S : SBDState),
    ⌜args = [gE, bo, bb, o, b, x.G.n, x.G.m, x.D.k, x.C, x.room, Z] ∧ r = 0 ∧
      (∃ hVA : S.ValidAdh (HGraph.ofGraphNat x.G),
        (hVA.1.toSBD).IsUnbreakable (2 * x.k) x.k ∧ (hVA.1.toSBD).adhSize ≤ 2 * x.k) ∧
      (x.L Z).AddrsOk S w ∧ BuildRes x.C x.C x.C x.C x.C x.C (4 * x.room + 1) S⌝ *
    sbdAssn (x.L Z) S * Assn.gc

/-- The cost of `thStore`. -/
def thStoreCost (x : StIn) : ℕ :=
  x.SS + (x.D.k + x.D.k + x.G.n) + 2120 * x.N + 4870 * x.D.k +
    35 * start (cliqBags x.D) x.D.k + 1740 * x.room + 2500

lemma BuildRes.mono {capN capTE capA capV capE capI U U' : ℕ} {S : SBDState}
    (h : BuildRes capN capTE capA capV capE capI U S) (hU : U ≤ U') :
    BuildRes capN capTE capA capV capE capI U' S :=
  ⟨h.capN, h.capTE, h.capA, h.capV, h.capE, h.capI, h.nodeNext.trans hU, h.teNext.trans hU,
    h.adhNext.trans hU, h.vNext.trans hU, h.edgeNext.trans hU, h.incNext.trans hU,
    h.numEdges.trans hU, h.totalInc.trans hU⟩

lemma st_free_two (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list_cons, Assn.list_nil]

/-- The zero area of `thStore`, cut into the store and the arrays of Main Lemma 4.2. -/
lemma st_store_split (Z SS a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
    a20 : ℕ) :
    Assn.free Z (SS + (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 +
      a15 + a16 + a17 + a18 + a19 + a20 + 2 + 2 + 2)) =
    Assn.free Z SS * Assn.free (Z + SS) a1 * Assn.free (Z + SS + a1) a2 *
      Assn.free (Z + SS + a1 + a2) a3 * Assn.free (Z + SS + a1 + a2 + a3) a4 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4) a5 * Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5) a6 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6) a7 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7) a8 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) a9 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) a10 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10) a11 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11) a12 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12) a13 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13) a14 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 +
        a14) a15 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 +
        a14 + a15) a16 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 +
        a14 + a15 + a16) a17 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 +
        a14 + a15 + a16 + a17) a18 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 +
        a14 + a15 + a16 + a17 + a18) a19 *
      Assn.free (Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 +
        a14 + a15 + a16 + a17 + a18 + a19) a20 *
      ((Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 +
        a16 + a17 + a18 + a19 + a20) ↦ 0) *
      ((Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 +
        a16 + a17 + a18 + a19 + a20) + 1 ↦ 0) *
      ((Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 +
        a16 + a17 + a18 + a19 + a20 + 2) ↦ 0) *
      ((Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 +
        a16 + a17 + a18 + a19 + a20 + 2) + 1 ↦ 0) *
      ((Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 +
        a16 + a17 + a18 + a19 + a20 + 2 + 2) ↦ 0) *
      ((Z + SS + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 +
        a16 + a17 + a18 + a19 + a20 + 2 + 2) + 1 ↦ 0) := by
  simp only [← Nat.add_assoc]
  simp only [Assn.free_add', st_free_two, ← Nat.add_assoc, mul_assoc]

set_option maxHeartbeats 2000000 in
theorem thStore_meets {w : ℕ} {p : Program} {f initP buildP : ℕ}
    (hp : p.procs[f]? = some (thStore initP buildP))
    (hinit : Meets w p initP ((sbdInitSpec w).withCost fun _ _ => 500))
    (hbuild : Meets w p buildP ((thTdsBuildSpec w).withCost fun x _ => thTdsBuildCost x)) :
    Meets w p f ((thStoreSpec w).withCost fun x _ => thStoreCost x) := by
  sep_enter ⟨G, D, k, C, room⟩ with hOk hgE hZ
  obtain ⟨hGs, hN3, hD, hunbr, hk, hadh, hcap, hw, hroom, hC⟩ := hOk
  simp only [StIn.Z, StIn.A, StIn.SS, StIn.N, thStoreCost] at hZ hN3 hcap hw hroom ⊢
  sep_apply st_store_split Z (sbdSpace C C C C C C C) (D.k + D.k + G.n) 2 (G.n + G.m) (G.n + G.m)
    D.k D.k D.k D.k D.k D.k (D.k + 1) (G.n + G.m + D.k + 1) G.n (G.n + G.m + D.k) room room room
    room (room + room) room
  simp only [Assn.free]
  have h28 : 28 < 2 ^ w := by unfold sbdSpace at hZ; wr_omega
  have hsv1 : 1 ≤ C := hC
  refine SE.tl_tank_at 3 _ _ rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  rw [show Assn.tank Z (sbdSpace C C C C C C C) = Assn.tank Z (sbdSpace C C C C C C C + 0) from rfl]
  sep_step from ((C, C, C, C, C, C, C, 0) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  rename' h_1 => hsv
  dsimp only at hGs hD hunbr hk hadh hC
  have hZ' : Z + sbdSpace C C C C C C C + (D.k + D.k + G.n) + 2 + (G.n + G.m) + (G.n + G.m) + D.k +
      D.k + D.k + D.k + D.k + D.k + (D.k + 1) + (G.n + G.m + D.k + 1) + G.n + (G.n + G.m + D.k) +
      room + room + room + room + (room + room) + room + 2 + 2 + 2 < 2 ^ w := by wr_omega
  have hAd := th_mkSBDLayout_addrsOk (w := w) (h := Z) (capN := C) (capTE := C) (capA := C)
    (capV := C) (capE := C) (capI := C) (capVG := C) (by wr_omega)
  have hBR : ∀ S, BuildRes C C C C C C (4 * buildRoom (G.n + G.m) D.k (2 * k) + 1) S →
      BuildRes C C C C C C (4 * room + 1) S := fun S h => h.mono (by wr_omega)
  clear hZ
  try subst_vars
  -- the addresses of the arrays. Their equations are substituted only after the last one, so
  -- that each `omega` of the steps sees short sums.
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  -- the last pointer fits in a word
  have ho2P2 : o2P + 2 < 2 ^ w := by wr_omega
  sep_step
  clear ho2P2
  subst_vars
  -- Main Lemma 4.2
  sep_apply list_encode_eq gE G
  rw [show Assn.list (gE + 1 + 1) (edgeCells G.edges) = Assn.list (gE + 2) (edgeWords G) by
    rw [show gE + 1 + 1 = gE + 2 by wr_omega]; rfl]
  refine SE.tl_tank_at 5 _ _ rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  rw [show Assn.tank (Z + sbdSpace C C C C C C C) (D.k + D.k + G.n) =
    Assn.tank (Z + sbdSpace C C C C C C C) (D.k + D.k + G.n + 0) from rfl]
  have hOkB : BuildIn.Ok w ⟨G, D, incNbrList (bdTreeGraph D), k, 0, mkSBDLayout Z C C C C C C C,
      C, C, C, C, C, C, C, List.replicate (G.n + G.m) 0, List.replicate (G.n + G.m) 0,
      List.replicate G.n 0, List.replicate 2 0, List.replicate (G.n + G.m + D.k) 0,
      List.replicate room 0, List.replicate room 0, List.replicate room 0, List.replicate room 0,
      List.replicate (room + room) 0, List.replicate room 0⟩ :=
    ⟨hGs.1, hGs, hN3, hD, treeAdj_incNbrList hD, hunbr, hk, hadh, hcap, hw, hsv, hAd,
      by simp, by simp, by simp, by simp, by simp,
      by simp only [List.length_replicate, BuildIn.room, BuildIn.N]; wr_omega,
      by simp only [List.length_replicate, BuildIn.room, BuildIn.N]; wr_omega,
      by simp only [List.length_replicate, BuildIn.room, BuildIn.N]; wr_omega,
      by simp only [List.length_replicate, BuildIn.room, BuildIn.N]; wr_omega,
      by simp only [List.length_replicate, BuildIn.room, BuildIn.N]; wr_omega,
      by simp only [List.length_replicate, BuildIn.room, BuildIn.N]; wr_omega⟩
  have l1 : (List.replicate room 0).length = room := List.length_replicate ..
  have l2 : (List.replicate (room + room) 0).length = room + room := List.length_replicate ..
  have l3 : (List.replicate (G.n + G.m) 0).length = G.n + G.m := List.length_replicate ..
  have l4 : (List.replicate G.n 0).length = G.n := List.length_replicate ..
  have l5 : (List.replicate (G.n + G.m + D.k) 0).length = G.n + G.m + D.k :=
    List.length_replicate ..
  have l6 : (List.replicate 2 0).length = 2 := List.length_replicate ..
  have l7 : (List.replicate D.k 0).length = D.k := List.length_replicate ..
  have l8 : (List.replicate (D.k + 1) 0).length = D.k + 1 := List.length_replicate ..
  have l9 : (List.replicate (G.n + G.m + D.k + 1) 0).length = G.n + G.m + D.k + 1 :=
    List.length_replicate ..
  sep_step from (⟨G, D, incNbrList (bdTreeGraph D), k, 0, mkSBDLayout Z C C C C C C C,
      C, C, C, C, C, C, C, List.replicate (G.n + G.m) 0, List.replicate (G.n + G.m) 0,
      List.replicate G.n 0, List.replicate 2 0, List.replicate (G.n + G.m + D.k) 0,
      List.replicate room 0, List.replicate room 0, List.replicate room 0, List.replicate room 0,
      List.replicate (room + room) 0, List.replicate room 0⟩ : BuildIn)
  have hR := hBR S h_3
  rw [show thTdsBuildCost ⟨G, D, incNbrList (bdTreeGraph D), k, 0, mkSBDLayout Z C C C C C C C,
      C, C, C, C, C, C, C, List.replicate (G.n + G.m) 0, List.replicate (G.n + G.m) 0,
      List.replicate G.n 0, List.replicate 2 0, List.replicate (G.n + G.m + D.k) 0,
      List.replicate room 0, List.replicate room 0, List.replicate room 0, List.replicate room 0,
      List.replicate (room + room) 0, List.replicate room 0⟩ = 2120 * (G.n + G.m) + 4870 * D.k +
      35 * start (cliqBags D) D.k + 1740 * buildRoom (G.n + G.m) D.k (2 * k) + 1700 from rfl]
  clear hOkB h_3 hBR l1 l2 l3 l4 l5 l6 l7 l8 l9 hZ' hsv hAd
  sep_run
  -- a bound of an address that a step leaves (`cP + room < 2 ^ w`): by the equations of the
  -- addresses and `hZ'`
  all_goals wr_omega

end MinorDecomp

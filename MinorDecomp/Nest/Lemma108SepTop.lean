module

public import MinorDecomp.Nest.Lemma108SepBridge
import WordRAM.Sep.Tactic

/-!
# The separation step as one program (a step of `splitEntry`)

`l108Sep` runs the separation step of the split on the words of a drawn
rectangle: the masks of the network (`l108NetM`), the cut between the blue gaps and the list of
`Z₂` (`l108Cut`), and the side words before the fans (`l108PreSide`). Its spec is about the
mathematics: the list at `zo` holds the vertices of `Z₂` of a separation `sp : dr.Sep`, and the
words at `dst` are `sideWords n (preSide sp)`. The proof turns the words into mathematics with
the lemmas of `Lemma108SepBridge.lean`.

The tank holds, in this order, the two masks of the network (`n + m` words), the room of
`l108Cut` (`l108CutRoom n m` words) and the room of `l108PreSide`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The separation step: the list of `Z₂` at `zo` (its length is returned) and the side words at
`dst`. -/
wram_def l108Sep (netP cutP sideP : ℕ) (g, st, iw, dw, n, m, x, t, k, zo, dst, h) {
  y := netP(dw, iw, n, m, x, t, t, h, h + n)
  z := cutP(g, h, h + n, st, dw, n, m, x, t, k, zo, h + n + m)
  y := sideP(g, zo, z, dw, n, m, x,
    h + n + m + (2 + (m + m) + (n + 1 + (m + m) + (m + m)) + 5 * n + (14 * n + 5)), dst)
  return z
}

/-- The input of `l108Sep`: a drawn rectangle `dr` whose picture comes from the drawing `d` of
Lemma 10.7, and the size of the tank. -/
structure L108SepArg where
  p : ℕ
  B : ℕ
  x : ℕ
  M : ℕ
  I : SplitInput p B x M
  D : ℕ → ℕ
  dr : I.Drawn D
  d : dr.pc.in107.Drawing D
  hs : 0 < dr.pc.in107.s
  hP : dr.pc.in107.T.IsRays dr.pc.in107.hR dr.pc.in107.arcChoice dr.pc.in107.hN hs dr.pc.in107.P
  hpic : dr.pic = d.toPicture hP
  T : ℕ

/-- The room that `l108Sep` takes from the tank. -/
def l108SepRoom (n m : ℕ) : ℕ := n + m + l108CutRoom n m + l108PreSideRoom n m

/-- The spec of `l108Sep`. Post: a separation `sp` of the two boundary cycles, the list of its set
`Z₂` and the side words `sideWords n (preSide sp)`. -/
def l108SepSpec (w : ℕ) : Spec L108SepArg where
  pre a args := ⨆ (g : ℕ) (st : ℕ) (iw : ℕ) (dw : ℕ) (zo : ℕ) (dst : ℕ) (h : ℕ),
    ⌜args = [g, st, iw, dw, a.I.S.graph.n, a.I.S.graph.m, a.x, a.I.t, 2 * a.B - 1, zo, dst, h] ∧
      3 < 2 ^ w ∧ 2 * a.B + 2 ≤ a.x ∧ l108SepRoom a.I.S.graph.n a.I.S.graph.m ≤ a.T ∧
      g + 2 + (a.I.S.graph.m + a.I.S.graph.m) < 2 ^ w ∧
      st + (encodeBankedCylinder a.I.cyl).length < 2 ^ w ∧
      iw + (encParts a.dr.pc.in107.parts).length < 2 ^ w ∧
      dw + (encParts a.d.parts).length < 2 ^ w ∧ zo + (2 * a.B - 1) < 2 ^ w ∧
      dst + a.I.S.graph.n < 2 ^ w ∧ h + a.T < 2 ^ w⌝ *
    Assn.list g a.I.S.graph.encode * Assn.list st (encodeBankedCylinder a.I.cyl) *
    Assn.list iw (encParts a.dr.pc.in107.parts) * Assn.list dw (encParts a.d.parts) *
    Assn.free zo (2 * a.B - 1) * Assn.free dst a.I.S.graph.n * Assn.tank h a.T
  post a args r := ⨆ (g : ℕ) (st : ℕ) (iw : ℕ) (dw : ℕ) (zo : ℕ) (dst : ℕ) (h : ℕ)
      (sp : a.dr.Sep) (Zl : List ℕ) (u : ℕ),
    ⌜args = [g, st, iw, dw, a.I.S.graph.n, a.I.S.graph.m, a.x, a.I.t, 2 * a.B - 1, zo, dst, h] ∧
      r = Zl.length ∧ u ≤ a.T ∧ Zl.Nodup ∧ ∀ v, v ∈ Zl ↔ v ∈ sp.Z⌝ *
    Assn.list g a.I.S.graph.encode * Assn.list st (encodeBankedCylinder a.I.cyl) *
    Assn.list iw (encParts a.dr.pc.in107.parts) * Assn.list dw (encParts a.d.parts) *
    Assn.list zo Zl * Assn.free (zo + Zl.length) (2 * a.B - 1 - Zl.length) *
    Assn.list dst (sideWords a.I.S.graph.n (SplitInput.Drawn.preSide sp)) *
    Assn.block h u * Assn.tank (h + u) (a.T - u)

/-- The time of `l108Sep`. -/
noncomputable def l108SepCost (a : L108SepArg) (_ : List ℕ) : ℕ :=
  l108NetMCost (a.d.parts, a.dr.pc.in107.parts, a.I.S.graph.n, a.I.S.graph.m, a.x, a.I.t, a.I.t)
      [] +
    l108CutCost ⟨a.I.S.graph, SplitInput.Drawn.netMV a.dr a.d, SplitInput.Drawn.netME a.dr a.d,
      encodeBankedCylinder a.I.cyl, a.d.parts, a.x, a.I.t, 2 * a.B - 1, 0⟩ [] +
    (30 * (2 * a.B - 1) + 160 * a.I.S.graph.n + 250 * a.I.S.graph.m +
      Wram.incBuildCost a.I.S.graph.n a.I.S.graph.m +
      Wram.componentsCost a.I.S.graph.n a.I.S.graph.m +
      30 * (l108RimW (encParts a.d.parts) 0 a.x).length +
      30 * (l108RimW (encParts a.d.parts) 1 a.x).length + 900) + 100

/-- The time of `l108PreSide` is at most its time for a list of `k` vertices and the whole graph. -/
theorem l108PreSideCost_le (a : L108SideArg) (args : List ℕ) {k : ℕ} (hk : a.Zl.length ≤ k) :
    l108PreSideCost a args ≤ 30 * k + 160 * a.G.n + 250 * a.G.m +
      Wram.incBuildCost a.G.n a.G.m + Wram.componentsCost a.G.n a.G.m +
      30 * (l108RimW (encParts a.lsD) 0 a.x).length +
      30 * (l108RimW (encParts a.lsD) 1 a.x).length + 900 := by
  have hoff := l108Keep_m_le a.G (l108EdgeOffW a.G (l108RegEW a.lsD a.G.m a.x)
    (l108ZMask a.G.n a.Zl))
  have hib : Wram.incBuildCost a.G.n (l108OffG a.G a.lsD a.Zl a.x).m ≤
      Wram.incBuildCost a.G.n a.G.m := by
    unfold l108OffG Wram.incBuildCost; omega
  have hcb : Wram.componentsCost a.G.n (l108OffG a.G a.lsD a.Zl a.x).m ≤
      Wram.componentsCost a.G.n a.G.m := by
    unfold l108OffG Wram.componentsCost; omega
  unfold l108PreSideCost
  omega

/-- The arithmetic of the time of `l108Sep`. -/
theorem l108_sep_cost_arith {N N' C C' P P' : ℕ} (h1 : N' = N) (h2 : C' = C) (h3 : P' ≤ P) :
    (0 : ℤ) ≤ ↑(N + C + P + 100) - ↑N' - 13 - ↑C' - 20 - ↑P' - 45 := by
  subst h1 h2
  push_cast
  omega

/-- The work area of `l108Sep`, as one block. -/
theorem l108_sep_merge {h n m c u v : ℕ} {MV ME : List ℕ} (hV : MV.length = n)
    (hE : ME.length = m) (hu : u ≤ c) :
    Assn.list h MV * Assn.list (h + n) ME * Assn.block (h + n + m) u *
      Assn.list (h + n + m + u) (List.replicate (c - u) 0) * Assn.block (h + n + m + c) v ≤
    Assn.block h (n + m + c + v) := by
  calc
    _ ≤ Assn.block h MV.length * Assn.block (h + n) ME.length * Assn.block (h + n + m) u *
        Assn.block (h + n + m + u) (List.replicate (c - u) 0).length *
        Assn.block (h + n + m + c) v := by
      gcongr
      all_goals exact Assn.list_le_block rfl
    _ = _ := by
      rw [hV, hE, List.length_replicate, l108_join _ _ rfl,
        l108_join (a := h) (b := h + n + m) _ _ _, l108_join (a := h) (b := h + n + m + u) _ _ _,
        l108_join (a := h) (b := h + n + m + c) _ _ _]
      · congr 1
        omega
      all_goals omega

set_option hygiene false in
/-- In the proof of `l108Sep_meets`: the number of vertices of the graph. -/
local notation "nG" => I.S.graph.n

set_option hygiene false in
/-- In the proof of `l108Sep_meets`: the number of edges of the graph. -/
local notation "mG" => I.S.graph.m

set_option hygiene false in
/-- In the proof of `l108Sep_meets`: the room of `l108Cut`, written out as in the program. -/
local notation "cutRoom" =>
  (2 + (mG + mG) + (nG + 1 + (mG + mG) + (mG + mG)) + 5 * nG + (14 * nG + 5))

set_option hygiene false in
/-- In the proof of `l108Sep_meets`: the vertices of the cut that lie in the region. -/
local notation "filtZ" =>
  (l108FiltW S (l108RegVW d.parts nG x) (l108RimMask nG (encParts d.parts) 0 x)
    (l108RimMask nG (encParts d.parts) 1 x))

attribute [local irreducible] BandSphereData.parts Lemma107PlanarInput.parts encParts in
set_option maxHeartbeats 2000000 in
/-- `l108Sep` meets `l108SepSpec` in time `l108SepCost`. -/
theorem l108Sep_meets {w : ℕ} {p : Program} {f netP cutP sideP : ℕ}
    (hp : p.procs[f]? = some (l108Sep netP cutP sideP))
    (hnet : Meets w p netP ((l108NetMSpec w).withCost l108NetMCost))
    (hcut : Meets w p cutP ((l108CutSpec w).withCost l108CutCost))
    (hside : Meets w p sideP ((l108PreSideSpec w).withCost l108PreSideCost)) :
    Meets w p f ((l108SepSpec w).withCost l108SepCost) := by
  sep_enter ⟨p₀, B, x, M, I, D, dr, d, hs, hP, hpic, T⟩ with hw hBx hT hg hst hiw hdw hzo hdst
    hh
  unfold l108SepCost
  unfold l108SepRoom l108CutRoom l108PreSideRoom at hT
  have hpl := SplitInput.Drawn.parts_len dr d
  have hDl := encParts_length d.parts
  obtain ⟨hl2, hlA, hlB, hl3, hlC, hlE, hlF, hlG⟩ := SplitInput.Drawn.part_lens dr d
  have hJl := Lemma107PlanarInput.parts_length' (J := dr.pc.in107)
  have hleg0 : L108NetLegs d.parts dr.pc.in107.parts nG mG I.t I.t 0 :=
    SplitInput.Drawn.netLegs dr d hP SplitInput.opL
  have hleg1 : L108NetLegs d.parts dr.pc.in107.parts nG mG I.t I.t 1 :=
    SplitInput.Drawn.netLegs dr d hP SplitInput.opR
  have hib := SplitInput.Drawn.in107_bound dr
  -- the masks of the network, at `h`
  set R := T - (nG + mG) with hR
  sep_apply (show Assn.tank h T = Assn.tank h (nG + (mG + R)) by
    congr 1; omega)
  sep_apply (Assn.tank_take h nG (mG + R))
  sep_apply (Assn.tank_take (h + nG) mG R)
  sep_apply (show Assn.list h (List.replicate nG 0) = Assn.free h nG from rfl)
  sep_apply (show Assn.list (h + nG) (List.replicate mG 0) =
    Assn.free (h + nG) mG from rfl)
  sep_step from (d.parts, dr.pc.in107.parts, nG, mG, x, I.t, I.t)
  sep_apply (show Assn.list h (l108Put (l108RegVW d.parts nG x)
      (l108LegsVW d.parts dr.pc.in107.parts I.t 0 ++ l108LegsVW d.parts dr.pc.in107.parts I.t 1) 1) =
    Assn.list h (SplitInput.Drawn.netMV dr d) from rfl)
  sep_apply (show Assn.list (h + nG) (l108Put (l108RegEW d.parts mG x)
      (l108LegsEW d.parts dr.pc.in107.parts I.t I.t 0 ++
        l108LegsEW d.parts dr.pc.in107.parts I.t I.t 1) 1) =
    Assn.list (h + nG) (SplitInput.Drawn.netME dr d) from rfl)
  -- the cut and `Z₂`
  have hGv : I.S.graph.IsValid := I.hS.1
  have hMVl := SplitInput.Drawn.netMV_length dr d
  have hMEl := SplitInput.Drawn.netME_length dr d
  have hE0 := SplitInput.Drawn.endsOk0 (I := I)
  have hE1 := SplitInput.Drawn.endsOk1 (I := I)
  have hnop := SplitInput.Drawn.no_paths d hP hpic (by omega)
  have hr0 : L108RimOk (encParts d.parts) 0 x ∧
      ∀ v ∈ l108RimW (encParts d.parts) 0 x, v < nG :=
    SplitInput.Drawn.rimOk dr d hP SplitInput.opL
  have hr1 : L108RimOk (encParts d.parts) 1 x ∧
      ∀ v ∈ l108RimW (encParts d.parts) 1 x, v < nG :=
    SplitInput.Drawn.rimOk dr d hP SplitInput.opR
  obtain ⟨hr0a, hr0b⟩ := hr0
  obtain ⟨hr1a, hr1b⟩ := hr1
  have hroom : l108CutRoom nG mG ≤ R := by unfold l108CutRoom; omega
  sep_step from (⟨I.S.graph, SplitInput.Drawn.netMV dr d, SplitInput.Drawn.netME dr d,
    encodeBankedCylinder I.cyl, d.parts, x, I.t, 2 * B - 1, R⟩ : L108CutArg)
  subst hz
  have hu := ‹u ≤ l108CutRoom nG mG›
  unfold l108CutRoom at hu
  have hSep := ‹Flow.IsABSeparator _ _ _ _ {v | v ∈ S}›
  have hSnd := ‹S.Nodup›
  have hSk := ‹S.length < 2 * B - 1›
  obtain ⟨sp, hZ⟩ : ∃ sp : dr.Sep, ∀ v, v ∈ filtZ ↔ v ∈ sp.Z :=
    ⟨SplitInput.Drawn.sepL d hP hpic hBx hSep hSnd hSk,
      fun _ => SplitInput.Drawn.mem_sepL d hP hpic hBx hSep hSnd hSk⟩
  have hZv : ∀ v ∈ filtZ, v < nG := fun v hv =>
    SplitInput.Drawn.sep_lt dr d hSep v (List.mem_filter.mp hv).1
  have hZnd : (filtZ).Nodup := hSnd.filter _
  have hZk : (filtZ).length ≤ 2 * B - 1 := le_trans (l108FiltW_length_le _ _ _ _) hSk.le
  clear hSep hnop hE0 hE1 hleg0 hleg1 hib hroom
  generalize hZl : filtZ = Zl at hZ hZv hZnd hZk ⊢
  -- the side words, after the room of the cut
  sep_apply (show Assn.tank (h + nG + mG + u) (R - u) =
      Assn.tank (h + nG + mG + u) ((cutRoom - u) + (R - cutRoom)) by congr 1; omega)
  sep_apply (Assn.tank_take (h + nG + mG + u) (cutRoom - u) (R - cutRoom))
  sep_apply (show Assn.tank (h + nG + mG + u + (cutRoom - u)) (R - cutRoom) =
      Assn.tank (h + nG + mG + cutRoom) (R - cutRoom) by congr 1; omega)
  sep_step from (⟨I.S.graph, Zl, d.parts, x, R - cutRoom⟩ : L108SideArg)
  obtain ⟨c, hLab⟩ := ‹∃ c, Wram.IsCompLabels (l108OffG I.S.graph d.parts Zl x) c Lab›
  sep_apply (show Assn.list dst (l108PreSideW nG d.parts Zl Lab x) =
      Assn.list dst (sideWords nG (SplitInput.Drawn.preSide sp)) by
    rw [SplitInput.Drawn.preSideW_eq d hP hpic sp hZ hLab])
  -- the work area, as one block
  sep_apply (l108_sep_merge (h := h) (n := nG) (m := mG) (c := cutRoom) (u := u) (v := u_1)
    hMVl hMEl hu)
  have hu1 := ‹u_1 ≤ R - cutRoom›
  sep_apply (show Assn.tank (h + nG + mG + cutRoom + u_1) (R - cutRoom - u_1) =
      Assn.tank (h + (nG + mG + cutRoom + u_1)) (T - (nG + mG + cutRoom + u_1)) by
    congr 1
    all_goals omega)
  sep_step
  · exact l108_sep_cost_arith rfl rfl (l108PreSideCost_le _ _ hZk)
  · clear * - hT hu1 hR
    omega
  · unfold l108PreSideRoom
    clear * - hT hR
    omega
  · clear * - hT hR hh
    omega
  · clear * - hT hR hh
    omega

end

end MinorDecomp

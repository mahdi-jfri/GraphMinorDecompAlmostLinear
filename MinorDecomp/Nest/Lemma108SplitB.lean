module

public import MinorDecomp.Nest.Lemma108SplitB2
public import MinorDecomp.Nest.Lemma108ProgPrep
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase B of `splitEntry`: the cuts

The second phase of the split finds the deleted set `Z₂` and the opening of
each vertex, from the drawn rectangle of phase A.

1. `l108Slice` copies the words of the graph out of the state.
2. `l108Sep` (S5) finds the separation `Z` of the two boundary cycles and the side of each vertex
   before the fans.
3. `l108SplitB2` cuts each side (S6) and writes the assignment (S7): the list of `Z₂` and the
   opening of each vertex.

S5 and each cut of S6 get a fresh tank. The phase writes the place and the length of the
assignment at `rec`. All its other words come back as scratch.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Phase B: the graph, S5, then S6 and S7. It writes `[ap, |asg|]` at `rec`, where `ap` is the
place of the assignment, and returns the end of the words it used. -/
wram_def l108SplitB (sliceP sepP b2P : ℕ) (stP, iw, dP, x, t, k, s0, m0, rec, g) {
  y := sliceP(stP, 1, 2, g)
  n := mem[g]
  m := mem[g + 1]
  zo := g + 2 + m + m
  sw := zo + k
  dA0 := sw + n
  h := dA0 + n + k + n + k + 4 + k + k + k + n
  zl := sepP(g, stP, iw, dP, n, m, x, t, k, zo, sw, h)
  h := h + 27 * n + 15 * m + 11
  v := b2P(g, iw, dP, zo, zl, sw, n, m, x, t, s0, m0, k, rec, dA0, h)
  return v
}

/-- The input of phase B: the split input `I` for `M = lemma108M D p B`, a planar choice, a drawing
of its input of Lemma 10.7, and the number `R` of free words. -/
structure L108SplitBArg (D : ℕ → ℕ) where
  p : ℕ
  B : ℕ
  x : ℕ
  I : SplitInput p B x (lemma108M D p B)
  pc : I.PlanarChoice (max (D p) p * x)
  d : pc.in107.Drawing D
  R : ℕ

namespace L108SplitBArg

variable {D : ℕ → ℕ} (A : L108SplitBArg D)

/-- The room of one cut. -/
noncomputable abbrev SR : ℕ := l108SideRoom A.I.S.graph.n A.I.S.graph.m (2 * A.B - 1)

/-- The memory of phase B: the graph, the list of `Z`, the sides before the fans, the masks and
the lists of the cuts, the assignment, and the tanks of S5 and S6. -/
noncomputable abbrev need : ℕ :=
  (2 + (A.I.S.graph.m + A.I.S.graph.m)) + (2 * A.B - 1) + A.I.S.graph.n +
    (A.I.S.graph.n + (2 * A.B - 1) + A.I.S.graph.n + (2 * A.B - 1) +
      (4 + (2 * A.B - 1) + (2 * A.B - 1) + (2 * A.B - 1) + A.I.S.graph.n)) +
    l108SepRoom A.I.S.graph.n A.I.S.graph.m + (A.SR + A.SR)

/-- The time of phase B. -/
noncomputable abbrev cost : ℕ :=
  (21 * (2 + (A.I.S.graph.m + A.I.S.graph.m)) + 50) +
    (l108SepCost (A.pc.sepArg A.d (l108SepRoom A.I.S.graph.n A.I.S.graph.m)) [] +
      l108SepRoom A.I.S.graph.n A.I.S.graph.m) +
    ((l108SideCutB (A.pc.sepArg A.d A.SR) 0 + A.SR) + (l108SideCutB (A.pc.sepArg A.d A.SR) 1 + A.SR) +
      (20 * (3 * (2 * A.B - 1)) + 50 * A.I.S.graph.n + 200) + 200) + 300

end L108SplitBArg

/-- The spec of phase B. Post: cuts `sc` of both sides for a separation `sp`, a list `Z₂l` of the
deleted set `Z₂` of the cuts, and the assignment at `ap`. -/
def l108SplitBSpec (w : ℕ) (D : ℕ → ℕ) : Spec (L108SplitBArg D) where
  pre A args := ⨆ (stP : ℕ) (iw : ℕ) (dP : ℕ) (rec : ℕ) (g : ℕ),
    ⌜args = [stP, iw, dP, A.x, A.I.t, 2 * A.B - 1, A.pc.sel0,
        (A.pc.guards.map Fin.val).getD 0 0, rec, g] ∧ A.need ≤ A.R ∧
      stP + (encodeBankedCylinder A.I.cyl).length < 2 ^ w ∧
      iw + A.pc.in107.enc.length < 2 ^ w ∧ dP + A.d.words.length < 2 ^ w ∧
      rec + 2 < 2 ^ w ∧ g + A.R < 2 ^ w⌝ *
    Assn.list stP (encodeBankedCylinder A.I.cyl) * Assn.list iw A.pc.in107.enc *
    Assn.list dP A.d.words * Assn.free rec 2 * Assn.free g A.R
  post A args v := ⨆ (stP : ℕ) (iw : ℕ) (dP : ℕ) (rec : ℕ) (g : ℕ) (sp : (A.pc.drawn A.d).Sep)
      (sc : (c : Fin 2) → SplitInput.Drawn.SideCut sp c) (Z₂l : List ℕ) (ap : ℕ),
    ⌜args = [stP, iw, dP, A.x, A.I.t, 2 * A.B - 1, A.pc.sel0,
        (A.pc.guards.map Fin.val).getD 0 0, rec, g] ∧
      Z₂l.Nodup ∧ (∀ v, v ∈ Z₂l ↔ v ∈ (SplitInput.Drawn.cutsOf sc).Z₂) ∧
      Z₂l.length ≤ 3 * (2 * A.B - 1) ∧ g ≤ ap ∧
      ap + (l108AsgEnc A.I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length ≤ v ∧
      v = g + A.need⌝ *
    Assn.list stP (encodeBankedCylinder A.I.cyl) * Assn.list iw A.pc.in107.enc *
    Assn.list dP A.d.words *
    Assn.list rec [ap, (l108AsgEnc A.I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length] *
    Assn.block g (ap - g) *
    Assn.list ap (l108AsgEnc A.I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side) *
    Assn.block (ap + (l108AsgEnc A.I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length)
      (v - (ap + (l108AsgEnc A.I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length)) *
    Assn.free v (A.R - A.need)

/-- The state is `encParts` of the parts of the cylinder. -/
theorem l108_stEnc_eq {S : Society} {t : ℕ} (cyl : BankedCylinder S t) :
    encodeBankedCylinder cyl = encParts cyl.l108Parts := rfl

/-- The time of `l108Sep` does not depend on its arguments, nor on the size of its tank. -/
theorem l108SepCost_pc {p B x : ℕ} {D : ℕ → ℕ} {I : SplitInput p B x (lemma108M D p B)}
    (pc : I.PlanarChoice (max (D p) p * x)) (d : pc.in107.Drawing D) (T : ℕ) (l : List ℕ) :
    l108SepCost ⟨p, B, x, lemma108M D p B, I, D, pc.drawn d, d, I.cyl.ht_pos,
      I.rotRay_isRays pc.shift, rfl, T⟩ l = l108SepCost (pc.sepArg d T) [] := rfl

/-- The free words of phase B, cut into its areas. -/
theorem l108_free_B (a k n Q T5 r : ℕ) :
    Assn.free a (k + n + Q + T5 + r) =
      Assn.free a k * Assn.free (a + k) n * Assn.free (a + k + n) Q *
        Assn.free (a + k + n + Q) T5 * Assn.free (a + k + n + Q + T5) r := by
  simp only [Assn.free_add', Nat.add_assoc, mul_assoc]

/-- **The scratch of phase B** before the assignment is one block: the graph, the list of `Z`
with its free words, the sides before the fans, and the masks and the lists of the cuts. -/
theorem l108_phaseB_head {g k n e : ℕ} {lG Zl SW : List ℕ} (hZ : Zl.length ≤ k)
    (hSW : SW.length = n) :
    Assn.list g lG * Assn.list (g + lG.length) Zl *
      Assn.free (g + lG.length + Zl.length) (k - Zl.length) * Assn.list (g + lG.length + k) SW *
      Assn.block (g + lG.length + k + n) e ≤
    Assn.block g (lG.length + k + n + e) := by
  have s1 : Assn.list g lG ≤ Assn.block g lG.length := Assn.list_le_block rfl
  have s2 := l108_la (b := g + lG.length) (l := Zl) s1 rfl
  have s3 := l108_fa (b := g + lG.length + Zl.length) (k := k - Zl.length) s2 (by wr_omega)
  have s4 := l108_la (b := g + lG.length + k) (l := SW) s3 (by wr_omega)
  have s5 := l108_ba (b := g + lG.length + k + n) (k := e) s4 (by wr_omega)
  have e' : lG.length + Zl.length + (k - Zl.length) + SW.length + e = lG.length + k + n + e := by
    wr_omega
  rw [e'] at s5
  exact s5

/-- **The scratch of phase B** after the assignment is one block: the rest of the area of the
assignment, the tank of S5 and the tanks of S6. -/
theorem l108_phaseB_tail {b E u T5 S2 : ℕ} (hb : b ≤ E) (hu : u ≤ T5) :
    Assn.free b (E - b) * Assn.block E u * Assn.block (E + u) (T5 - u) *
      Assn.block (E + T5) S2 ≤ Assn.block b (E + T5 + S2 - b) := by
  have s1 : Assn.free b (E - b) ≤ Assn.block b (E - b) := Assn.free_le_block _ _
  have s2 := l108_ba (b := E) (k := u) s1 (by wr_omega)
  have s3 := l108_ba (b := E + u) (k := T5 - u) s2 (by wr_omega)
  have s4 := l108_ba (b := E + T5) (k := S2) s3 (by wr_omega)
  have e : E - b + u + (T5 - u) + S2 = E + T5 + S2 - b := by wr_omega
  rw [e] at s4
  exact s4

attribute [local irreducible] BandSphereData.parts Lemma107PlanarInput.parts encParts
  encodeCylinder in
set_option maxHeartbeats 2000000 in
/-- `l108SplitB` meets `l108SplitBSpec` in time `L108SplitBArg.cost`. -/
theorem l108SplitB_meets {w : ℕ} {prog : Program} {f sliceP sepP b2P : ℕ} {D : ℕ → ℕ}
    (hp : prog.procs[f]? = some (l108SplitB sliceP sepP b2P))
    (hslice : Meets w prog sliceP ((l108SliceSpec w).withCost fun x _ => 21 * x.2.2.2.length + 50))
    (hsep : Meets w prog sepP ((l108SepSpec w).withCost l108SepCost))
    (hb2 : Meets w prog b2P ((l108SplitB2Spec w D).withCost fun A _ => A.cost)) :
    Meets w prog f ((l108SplitBSpec w D).withCost fun A _ => A.cost) := by
  sep_enter ⟨p, B, x, I, pc, d, R⟩ with hneed hst hiw hdP hrec hg
  simp only [L108SplitBArg.need, L108SplitBArg.SR] at hneed
  have hBx : 2 * B + 2 ≤ x := by
    have h1 := I.hxM
    have h2 := I.hB
    unfold lemma108M at h1
    wr_omega
  have hlsl := I.cyl.l108Parts_length
  have hG : ((I.cyl.l108Parts.drop 1).take (2 - 1)).flatten = I.S.graph.encode :=
    (l108_slice_one (i := 1) (by wr_omega)).trans (cylParts_getD_graph _ _ _ _ _)
  have hGl : I.S.graph.encode.length = 2 + 2 * I.S.graph.m := graph_encode_length _
  sep_apply (show Assn.list stP (encodeBankedCylinder I.cyl) =
    Assn.list stP (encParts I.cyl.l108Parts) by rw [l108_stEnc_eq])
  sep_apply (l108_free_take (v := g) I.S.graph.encode.length (n := R) (by wr_omega))
  have hst' : stP + (encParts I.cyl.l108Parts).length < 2 ^ w := by rw [← l108_stEnc_eq]; exact hst
  sep_step from (I.cyl.l108Parts, 1, 2, I.S.graph.encode)
  have hge := graph_encode_eq I.S.graph
  sep_step
  sep_step
  obtain rfl : n = I.S.graph.n := by rw [hn]; simp [hge]
  obtain rfl : m = I.S.graph.m := by rw [hm]; simp [hge]
  clear hn hm hge hG hlsl
  have hSR5 := l108SepRoom_eq I.S.graph.n I.S.graph.m
  have hSR := l108SideRoom_eq I.S.graph.n I.S.graph.m (2 * B - 1)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.free (g + I.S.graph.encode.length) (R - I.S.graph.encode.length) =
      Assn.free zo ((2 * B - 1) + I.S.graph.n +
        (I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
          (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n)) +
        l108SepRoom I.S.graph.n I.S.graph.m +
        (R - I.S.graph.encode.length - ((2 * B - 1) + I.S.graph.n +
          (I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
            (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n)) +
          l108SepRoom I.S.graph.n I.S.graph.m))) by
    congr 1 <;> wr_omega)
  sep_apply (l108_free_B zo (2 * B - 1) I.S.graph.n
    (I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
      (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n))
    (l108SepRoom I.S.graph.n I.S.graph.m) _)
  sep_apply (l108_free_tank h (l108SepRoom I.S.graph.n I.S.graph.m))
  sep_apply (show Assn.list stP (encParts I.cyl.l108Parts) =
    Assn.list stP (encodeBankedCylinder I.cyl) by rw [l108_stEnc_eq])
  sep_apply (show Assn.list iw pc.in107.enc = Assn.list iw (encParts pc.in107.parts) from rfl)
  sep_apply (show Assn.list dP d.words = Assn.list dP (encParts d.parts) from rfl)
  clear hst'
  have hw3 : 3 < 2 ^ w := by wr_omega
  have hiw' : iw + (encParts (pc.drawn d).pc.in107.parts).length < 2 ^ w := hiw
  sep_step from (⟨p, B, x, lemma108M D p B, I, D, pc.drawn d, d, I.cyl.ht_pos,
    I.rotRay_isRays pc.shift, rfl, l108SepRoom I.S.graph.n I.S.graph.m⟩ : L108SepArg)
  sep_step
  sep_apply (show Assn.list iw (encParts (pc.drawn d).pc.in107.parts) = Assn.list iw pc.in107.enc
    from rfl)
  sep_apply (show Assn.list dP (encParts d.parts) = Assn.list dP d.words from rfl)
  have hZc : Zl.toFinset = sp.Z := by ext v; simp [h_4]
  have hZl : Zl.length < 2 * B - 1 := by
    rw [← List.toFinset_card_of_nodup h_3, hZc]; exact sp.card_lt
  have hsh : x + pc.sel0 < 2 ^ w := by
    have := pc.sel_lt ⟨0, pc.hr⟩; have := I.t_eq; have := I.u_ge; have := I.state_length_ge
    unfold SplitInput.PlanarChoice.sel0; wr_omega
  have hR2 : (⟨p, B, x, I, pc, d, sp, Zl, R - I.S.graph.encode.length - ((2 * B - 1) +
      I.S.graph.n + (I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
        (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n)) +
      l108SepRoom I.S.graph.n I.S.graph.m)⟩ : L108SplitB2Arg D).SR +
      (⟨p, B, x, I, pc, d, sp, Zl, R - I.S.graph.encode.length - ((2 * B - 1) +
      I.S.graph.n + (I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
        (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n)) +
      l108SepRoom I.S.graph.n I.S.graph.m)⟩ : L108SplitB2Arg D).SR ≤
      R - I.S.graph.encode.length - ((2 * B - 1) +
      I.S.graph.n + (I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
        (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n)) +
      l108SepRoom I.S.graph.n I.S.graph.m) := by
    simp only [L108SplitB2Arg.SR]; wr_omega
  have hQ2 : dA0 + (⟨p, B, x, I, pc, d, sp, Zl, 0⟩ : L108SplitB2Arg D).Q < 2 ^ w := by
    simp only [L108SplitB2Arg.Q]; wr_omega
  have hhR : h_1 + (R - I.S.graph.encode.length - ((2 * B - 1) +
      I.S.graph.n + (I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
        (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n)) +
      l108SepRoom I.S.graph.n I.S.graph.m)) < 2 ^ w := by wr_omega
  sep_step from (⟨p, B, x, I, pc, d, sp, Zl, R - I.S.graph.encode.length - ((2 * B - 1) +
      I.S.graph.n + (I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
        (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n)) +
      l108SepRoom I.S.graph.n I.S.graph.m)⟩ : L108SplitB2Arg D)
  have hQe : (⟨p, B, x, I, pc, d, sp, Zl, R - I.S.graph.encode.length - ((2 * B - 1) +
      I.S.graph.n + (I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
        (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n)) +
      l108SepRoom I.S.graph.n I.S.graph.m)⟩ : L108SplitB2Arg D).Q =
      I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
        (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n) := rfl
  have hSRe : (⟨p, B, x, I, pc, d, sp, Zl, R - I.S.graph.encode.length - ((2 * B - 1) +
      I.S.graph.n + (I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
        (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n)) +
      l108SepRoom I.S.graph.n I.S.graph.m)⟩ : L108SplitB2Arg D).SR =
      l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1) := rfl
  have hSWl : (sideWords I.S.graph.n (SplitInput.Drawn.preSide sp)).length = I.S.graph.n :=
    l108_sideWords_length _ _
  sep_apply (l108_tank_block (h + u) (l108SepRoom I.S.graph.n I.S.graph.m - u))
  sep_apply (l108_phaseB_tail
    (b := ap + (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length)
    (E := dA0 + (I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
        (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n)))
    (u := u) (T5 := l108SepRoom I.S.graph.n I.S.graph.m)
    (S2 := l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1) +
      l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)) (by wr_omega) h_2)
  sep_apply (l108_phaseB_head (g := g) (k := 2 * B - 1) (n := I.S.graph.n) (e := ap - dA0)
    (lG := I.S.graph.encode) (Zl := Zl) (SW := sideWords I.S.graph.n (SplitInput.Drawn.preSide sp))
    (by wr_omega) hSWl)
  have hneq : (⟨p, B, x, I, pc, d, R⟩ : L108SplitBArg D).need =
      2 + (I.S.graph.m + I.S.graph.m) + (2 * B - 1) + I.S.graph.n +
        (I.S.graph.n + (2 * B - 1) + I.S.graph.n + (2 * B - 1) +
          (4 + (2 * B - 1) + (2 * B - 1) + (2 * B - 1) + I.S.graph.n)) +
        l108SepRoom I.S.graph.n I.S.graph.m + (l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1) +
          l108SideRoom I.S.graph.n I.S.graph.m (2 * B - 1)) := rfl
  clear hp hslice hsep hb2 hZc h_3 h_4 hR2 hQ2 hhR
  sep_step
  rw [l108SepCost_pc]
  simp only [L108SplitBArg.cost, L108SplitBArg.SR, L108SplitB2Arg.cost, L108SplitB2Arg.SR]
  wr_omega
  exact hdP

end

end MinorDecomp

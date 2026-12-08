module

public import MinorDecomp.Nest.Lemma108SplitB
public import MinorDecomp.Nest.L108Out
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase C of `splitEntry`: the children and the output

The last phase of the split reads the two children of the drawn rectangle for
the assignment of phase B, and writes the two child states and the glue.

1. The children entry of Lemma 10.7 (`planarChildrenSpec`) reads the children from the drawing,
   with the words of the drawing unchanged.
2. `l108Out` (S8) writes the two child states and the glue from the words of the children.

* `SplitInput.Drawn.cuts_Z₂_reg`: the deleted set of the cuts lies in the region at level `2x`.
* `l108SplitC_meets`: the program meets `l108SplitCSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

namespace SplitInput.Drawn

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ} {dr : I.Drawn D}

/-- **The deleted set of the cuts lies in the region at level `2x`**: `Z` lies in the region at
level `x`, and each cut `S` lies in the set `HV` of its side, which lies in the region at level
`2x`. -/
theorem cuts_Z₂_reg {sp : dr.Sep} (sc : (c : Fin 2) → SideCut sp c) {z : ℕ}
    (hz : z ∈ (cutsOf sc).Z₂) : z ∈ dr.pic.regionV (2 * x) := by
  rcases (cutsOf sc).mem_Z₂.mp hz with h | ⟨o, h⟩
  · exact regionV_x_sub_2x (sep_mem sp h).1
  · exact ((cutsOf sc).A_HV o z ((cutsOf sc).S_sub o h)).1

end SplitInput.Drawn

/-- Phase C: the children entry of Lemma 10.7, then S8. -/
wram_def l108SplitC (chP outP : ℕ) (p, x, u, r, stP, iw, il, dP, dl, ap, al, t, sh, hc, rec) {
  y := chP(p, x, 6 * u + 13, r, 2 * x, iw, il, dP, dl, ap, al, hc)
  bcP := mem[hc]
  v := outP(stP, iw, dP, ap, bcP, t, x, sh, y)
  mem[rec] := y
  return v
}

/-- The input of phase C: the split input, the planar choice and its drawing, cuts `sc` of both
sides for a separation `sp`, a list `Z₂l` of their deleted set, and the number `R` of free
words. -/
structure L108SplitCArg (D : ℕ → ℕ) where
  p : ℕ
  B : ℕ
  x : ℕ
  I : SplitInput p B x (lemma108M D p B)
  pc : I.PlanarChoice (max (D p) p * x)
  d : pc.in107.Drawing D
  sp : (pc.drawn d).Sep
  sc : (c : Fin 2) → SplitInput.Drawn.SideCut sp c
  Z₂l : List ℕ
  R : ℕ

namespace L108SplitCArg

variable {D : ℕ → ℕ} (A : L108SplitCArg D) (c : ℕ × ℕ → ℕ)

/-- The words of the assignment. -/
noncomputable abbrev asg : List ℕ :=
  l108AsgEnc A.I.S.graph.n A.Z₂l (SplitInput.Drawn.cutsOf A.sc).side

/-- The time and memory of the children entry. -/
noncomputable abbrev chCost : ℕ :=
  c (A.p, A.x) * (A.pc.in107.enc.length + A.d.words.length + A.asg.length + 1)

/-- The memory of phase C: the children, then S8, whose words of the children are at most the
memory of the children entry. -/
noncomputable abbrev need : ℕ :=
  A.chCost c + l108OutMem (encodeBankedCylinder A.I.cyl).length A.d.words.length (A.chCost c)

/-- The time of phase C. -/
noncomputable abbrev cost : ℕ :=
  A.chCost c + l108OutCost (encodeBankedCylinder A.I.cyl).length A.pc.in107.enc.length
    A.d.words.length A.asg.length (A.chCost c) + 100

end L108SplitCArg

/-- The spec of phase C. Pre: the state, the input of Lemma 10.7, its drawing and the assignment.
Post: children `bc` of the drawn rectangle for the assignment, and the output of S8 at `y`: its
header of six words, the two child states and the glue. -/
def l108SplitCSpec (w : ℕ) (D : ℕ → ℕ) (c : ℕ × ℕ → ℕ) : Spec (L108SplitCArg D) where
  pre A args := ⨆ (stP : ℕ) (iw : ℕ) (dP : ℕ) (ap : ℕ) (hc : ℕ) (rec : ℕ) (z : ℕ),
    ⌜args = [A.p, A.x, A.I.u, max (D A.p) A.p * A.x, stP, iw, A.pc.in107.enc.length, dP,
        A.d.words.length, ap, A.asg.length, A.I.t, A.pc.shift, hc, rec] ∧ rec < 2 ^ w ∧
      A.Z₂l.Nodup ∧ (∀ v, v ∈ A.Z₂l ↔ v ∈ (SplitInput.Drawn.cutsOf A.sc).Z₂) ∧
      A.need c ≤ A.R ∧ stP + (encodeBankedCylinder A.I.cyl).length < 2 ^ w ∧
      iw + A.pc.in107.enc.length < 2 ^ w ∧ dP + A.d.words.length < 2 ^ w ∧
      ap + A.asg.length < 2 ^ w ∧ hc + A.R < 2 ^ w⌝ *
    Assn.list stP (encodeBankedCylinder A.I.cyl) * Assn.list iw A.pc.in107.enc *
    Assn.list dP A.d.words * Assn.list ap A.asg * Assn.free hc A.R * (rec ↦ z)
  post A args v := ⨆ (stP : ℕ) (iw : ℕ) (dP : ℕ) (ap : ℕ) (hc : ℕ) (rec : ℕ)
      (bc : BandChildren (A.pc.drawn A.d).pic (2 * A.x) A.x (by wr_omega) A.I.x_pos
        A.Z₂l.toFinset (SplitInput.Drawn.cutsOf A.sc).side)
      (y : ℕ) (st1Enc : List ℕ) (st2Enc : List ℕ) (glueEnc : List ℕ),
    ⌜args = [A.p, A.x, A.I.u, max (D A.p) A.p * A.x, stP, iw, A.pc.in107.enc.length, dP,
        A.d.words.length, ap, A.asg.length, A.I.t, A.pc.shift, hc, rec] ∧
      hc ≤ y ∧ y + 6 + st1Enc.length + st2Enc.length + glueEnc.length ≤ v ∧
      v ≤ hc + A.need c ∧
      l108State.rep A.p A.B A.x (bc.S' (SplitInput.Drawn.toOp 0))
        ((A.pc.drawn A.d).childCyl bc (SplitInput.Drawn.toOp 0)) st1Enc ∧
      l108State.rep A.p A.B A.x (bc.S' (SplitInput.Drawn.toOp 1))
        ((A.pc.drawn A.d).childCyl bc (SplitInput.Drawn.toOp 1)) st2Enc ∧
      l108GlueRep A.I.S (bc.S' (SplitInput.Drawn.toOp 0)) (bc.S' (SplitInput.Drawn.toOp 1))
        ((A.pc.drawn A.d).pic.Z ∪ A.Z₂l.toFinset) (bc.emb (SplitInput.Drawn.toOp 0))
        (bc.emb (SplitInput.Drawn.toOp 1))
        (bc.twoHoleDisk ((A.pc.drawn A.d).hole_ports bc)) glueEnc⌝ *
    Assn.list stP (encodeBankedCylinder A.I.cyl) * Assn.list iw A.pc.in107.enc *
    Assn.list dP A.d.words * Assn.list ap A.asg * Assn.block hc (y - hc) *
    (y ↦ y + 6) * (y + 1 ↦ st1Enc.length) * (y + 2 ↦ y + 6 + st1Enc.length) *
    (y + 3 ↦ st2Enc.length) * (y + 4 ↦ y + 6 + st1Enc.length + st2Enc.length) *
    (y + 5 ↦ glueEnc.length) * Assn.list (y + 6) st1Enc *
    Assn.list (y + 6 + st1Enc.length) st2Enc *
    Assn.list (y + 6 + st1Enc.length + st2Enc.length) glueEnc *
    Assn.block (y + 6 + st1Enc.length + st2Enc.length + glueEnc.length)
      (v - (y + 6 + st1Enc.length + st2Enc.length + glueEnc.length)) *
    Assn.free v (A.R - A.need c) * (rec ↦ y)

/-- The levels of the children: `2x + x = 3x`. -/
theorem l108_hmq (x : ℕ) : 2 * x + x = 3 * x := by wr_omega

/-- The input of S8 is the input of Lemma 10.7 of the planar choice. -/
theorem l108OutPlanarInput_drawn {p B x : ℕ} {D : ℕ → ℕ} {I : SplitInput p B x (lemma108M D p B)}
    (pc : I.PlanarChoice (max (D p) p * x)) (d : pc.in107.Drawing D) :
    l108OutPlanarInput (pc.drawn d) = pc.in107 := rfl

attribute [local irreducible] BandSphereData.parts Lemma107PlanarInput.parts encParts
  encodeCylinder in
set_option maxHeartbeats 2000000 in
/-- `l108SplitC` meets `l108SplitCSpec` in time `L108SplitCArg.cost`. -/
theorem l108SplitC_meets {w : ℕ} {prog : Program} {f chP outP : ℕ} {D : ℕ → ℕ}
    {c : ℕ × ℕ → ℕ}
    (hp : prog.procs[f]? = some (l108SplitC chP outP))
    (hch : Meets w prog chP (planarChildrenSpec w D c))
    (hout : Meets w prog outP ((l108OutSpec w D).withCost fun I _ =>
        l108OutCost (encodeBankedCylinder I.I.cyl).length
          (l108OutPlanarInput I.dr).enc.length
          I.d.words.length
          (encParts [I.Z₂l, sideWords I.I.S.graph.n I.side]).length
          I.bc.childrenWords.length)) :
    Meets w prog f ((l108SplitCSpec w D c).withCost fun A _ => A.cost c) := by
  sep_enter ⟨p, B, x, I, pc, d, sp, sc, Z₂l, R⟩ with hrec hnd hZ hneed hst hiw hdP hap hhc
  simp only [L108SplitCArg.need, L108SplitCArg.chCost, L108SplitCArg.asg] at hneed hap
  have hZf : Z₂l.toFinset = (SplitInput.Drawn.cutsOf sc).Z₂ := by
    ext v; rw [List.mem_toFinset]; exact hZ v
  have hasgn : (⟨pc.in107, I.cyl.ht_pos, I.rotRay_isRays pc.shift, d, 2 * x, x,
      by show 2 * x + x = 3 * x; wr_omega, I.x_pos, Z₂l, (SplitInput.Drawn.cutsOf sc).side,
      R - c (p, x) * (pc.in107.enc.length + d.words.length +
        (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length + 1)⟩ :
      PlanarChildrenIdx D).Pre := by
    refine ⟨pc.in107_pre rfl rfl, hnd, ?_⟩
    rw [hZf]
    exact (SplitInput.Drawn.cutsOf sc).isAssignment
  have h6u : 6 * I.u + 13 < 2 ^ w := by
    have := I.t_eq; have := I.u_ge; have := I.x_ge; have := I.state_length_ge; wr_omega
  have h2x : 2 * x < 2 ^ w := by have := I.t_eq; have := I.u_ge; wr_omega
  have hcc : PlanarChildrenIdx.cost c (⟨pc.in107, I.cyl.ht_pos, I.rotRay_isRays pc.shift, d,
      2 * x, x, by show 2 * x + x = 3 * x; wr_omega, I.x_pos, Z₂l, (SplitInput.Drawn.cutsOf sc).side,
      R - c (p, x) * (pc.in107.enc.length + d.words.length +
        (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length + 1)⟩ :
      PlanarChildrenIdx D) = c (p, x) * (pc.in107.enc.length + d.words.length +
        (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length + 1) := rfl
  have hdP' : dP + (PlanarChildrenIdx.mk pc.in107 I.cyl.ht_pos (I.rotRay_isRays pc.shift) d
      (2 * x) x (by show 2 * x + x = 3 * x; wr_omega) I.x_pos Z₂l (SplitInput.Drawn.cutsOf sc).side
      (R - c (p, x) * (pc.in107.enc.length + d.words.length +
        (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length + 1))).drEnc.length < 2 ^ w := hdP
  have hap' : ap + (PlanarChildrenIdx.mk pc.in107 I.cyl.ht_pos (I.rotRay_isRays pc.shift) d
      (2 * x) x (by show 2 * x + x = 3 * x; wr_omega) I.x_pos Z₂l (SplitInput.Drawn.cutsOf sc).side
      (R - c (p, x) * (pc.in107.enc.length + d.words.length +
        (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length + 1))).asgEnc.length < 2 ^ w := hap
  sep_step from (⟨pc.in107, I.cyl.ht_pos, I.rotRay_isRays pc.shift, d, 2 * x, x,
      by show 2 * x + x = 3 * x; wr_omega, I.x_pos, Z₂l, (SplitInput.Drawn.cutsOf sc).side,
      R - c (p, x) * (pc.in107.enc.length + d.words.length +
        (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length + 1)⟩ :
      PlanarChildrenIdx D)
  simp only [PlanarChildrenIdx.drEnc, PlanarChildrenIdx.asgEnc, hcc] at h_6 ⊢
  obtain ⟨bc0, rfl⟩ := h_7
  have hbex : ∃ bc : BandChildren (pc.drawn d).pic (2 * x) x (l108_hmq x) I.x_pos
      Z₂l.toFinset (SplitInput.Drawn.cutsOf sc).side, bc.childrenWords = bc0.childrenWords :=
    ⟨bc0, rfl⟩
  obtain ⟨bc, hbw⟩ := hbex
  rw [← hbw] at h_5 ⊢
  clear hbw bc0 h_8 h_10 hasgn hcc hch
  generalize hK : c (p, x) * (pc.in107.enc.length + d.words.length +
      (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length + 1) = K at hneed h_6 ⊢
  sep_step
  have hdex : ∃ d' : (l108OutPlanarInput (pc.drawn d)).Drawing D,
      d'.words = d.words ∧ (pc.drawn d).pic.Z = d'.Z := ⟨d, rfl, rfl⟩
  obtain ⟨d', hdw, hdZ⟩ := hdex
  sep_apply (show Assn.list iw pc.in107.enc = Assn.list iw (l108OutPlanarInput (pc.drawn d)).enc by
    rw [l108OutPlanarInput_drawn])
  sep_apply (show Assn.list dP d.words = Assn.list dP d'.words by rw [hdw])
  have hZ₂lt : ∀ z ∈ Z₂l, z < I.S.graph.n := fun z hz =>
    (pc.drawn d).pic.regionV_lt (SplitInput.Drawn.cuts_Z₂_reg sc ((hZ z).mp hz))
  have hmem : l108OutMem (encodeBankedCylinder I.cyl).length d'.words.length
      bc.childrenWords.length ≤
        l108OutMem (encodeBankedCylinder I.cyl).length d'.words.length K := by
    unfold l108OutMem; wr_omega
  sep_apply (show Assn.free y (R - K) =
      Assn.free y (l108OutMem (encodeBankedCylinder I.cyl).length d'.words.length
        bc.childrenWords.length + (R - K - l108OutMem (encodeBankedCylinder I.cyl).length
          d'.words.length bc.childrenWords.length)) by
    congr 1; rw [hdw] at hmem ⊢; wr_omega)
  have hiw' : iw + (l108OutPlanarInput (pc.drawn d)).enc.length < 2 ^ w := hiw
  sep_step from (⟨p, B, x, lemma108M D p B, I, pc.drawn d, d', hdZ, Z₂l.toFinset, Z₂l, rfl, hZ₂lt,
    (SplitInput.Drawn.cutsOf sc).side, bc, R - K - l108OutMem (encodeBankedCylinder I.cyl).length
      d'.words.length bc.childrenWords.length⟩ : L108OutIdx D)
  clear hout
  sep_step
  sep_apply (l108_head_block (h := hc) (oP := outPtr) (by wr_omega))
  sep_apply (l108_la (P := Assn.block hc (outPtr - hc)) (l := bc.childrenWords) le_rfl
    (show outPtr = hc + (outPtr - hc) by wr_omega))
  sep_apply (l108_ba (P := Assn.block hc (outPtr - hc + bc.childrenWords.length))
    (k := y - (outPtr + bc.childrenWords.length)) le_rfl
    (show outPtr + bc.childrenWords.length = hc + (outPtr - hc + bc.childrenWords.length) by
      wr_omega))
  sep_apply (show Assn.list iw (l108OutPlanarInput (pc.drawn d)).enc = Assn.list iw pc.in107.enc by
    rw [l108OutPlanarInput_drawn])
  rw [hdw] at hmem h_8 ⊢
  have hneed' : R - (K + l108OutMem (encodeBankedCylinder I.cyl).length d.words.length K) ≤
      R - K - l108OutMem (encodeBankedCylinder I.cyl).length d.words.length
        bc.childrenWords.length := by wr_omega
  sep_apply (l108_free_take (v := v) _ hneed')
  clear hneed' h h_1 h_2 h_3 h_14 hZf hp
  sep_step
  · have hneedK : (⟨p, B, x, I, pc, d, sp, sc, Z₂l, R⟩ : L108SplitCArg D).need c =
        K + l108OutMem (encodeBankedCylinder I.cyl).length d.words.length K := by
      rw [← hK]
    have hcostK : (⟨p, B, x, I, pc, d, sp, sc, Z₂l, R⟩ : L108SplitCArg D).cost c =
        K + l108OutCost (encodeBankedCylinder I.cyl).length pc.in107.enc.length d.words.length
          (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length K + 100 := by
      rw [← hK]
    have hoc : l108OutCost (encodeBankedCylinder I.cyl).length
        (l108OutPlanarInput (pc.drawn d)).enc.length d.words.length
        (encParts [Z₂l, sideWords I.S.graph.n (SplitInput.Drawn.cutsOf sc).side]).length
        bc.childrenWords.length ≤ l108OutCost (encodeBankedCylinder I.cyl).length
          pc.in107.enc.length d.words.length
          (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length K := by
      have he : (encParts [Z₂l, sideWords I.S.graph.n (SplitInput.Drawn.cutsOf sc).side]).length =
          (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length := rfl
      rw [l108OutPlanarInput_drawn]; unfold l108OutCost; wr_omega
    sep_exists stP, iw, dP, ap, hc, rec, bc, y, st1Enc, st2Enc, glueEnc
  all_goals (simp only [hdw] at *; wr_omega)

end

end MinorDecomp

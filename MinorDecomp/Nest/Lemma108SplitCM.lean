module

public import MinorDecomp.Nest.Lemma108SplitC2
public import MinorDecomp.Nest.Lemma108SplitW
public import MinorDecomp.Nest.Lemma108Build
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The end of `splitEntry`: phase C and the move of its output

Phase C (`l108SplitC2`) writes the two child states and the glue above all the scratch of the
split. The end of the split (`l108SplitMv`) moves them down to `rec + 6` (`l108MoveDown`) and writes
their header at `rec`, where `splitEntrySpec` expects them. `l108SplitCM` runs the two.

* `l108SplitMv_meets`: the move meets `l108SplitMvSpec`.
* `l108SplitCM_meets`: phase C with the move meets `l108SplitCMSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The end of the split: the output of phase C moves down from `y + 6` to `hp + 6`, and its
header is written at `hp`. -/
wram_def l108SplitMv (mvP : ℕ) (hp, y) {
  l1 := mem[y + 1]
  l2 := mem[y + 3]
  l3 := mem[y + 5]
  z := mvP(y + 6, hp + 6, l1 + l2 + l3)
  mem[hp] := hp + 6
  mem[hp + 1] := l1
  mem[hp + 2] := hp + 6 + l1
  mem[hp + 3] := l2
  mem[hp + 4] := hp + 6 + l1 + l2
  mem[hp + 5] := l3
  return 0
}

/-- The spec of the end of the split, for the three lists `a`, `b`, `g` of the output. Pre: a
block from `hp` to `y`, then a header of six words whose second, fourth and sixth words are the
lengths, then the lists. Post: the header at `hp` and the lists after it. -/
def l108SplitMvSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (a, b, g) args => ⨆ (hp : ℕ) (y : ℕ) (y0 : ℕ) (y2 : ℕ) (y4 : ℕ),
    ⌜args = [hp, y] ∧ 1 < 2 ^ w ∧ hp + 6 ≤ y ∧
      y + 6 + a.length + b.length + g.length < 2 ^ w⌝ *
    Assn.block hp (y - hp) * (y ↦ y0) * (y + 1 ↦ a.length) * (y + 2 ↦ y2) *
    (y + 3 ↦ b.length) * (y + 4 ↦ y4) * (y + 5 ↦ g.length) * Assn.list (y + 6) a *
    Assn.list (y + 6 + a.length) b * Assn.list (y + 6 + a.length + b.length) g
  post := fun (a, b, g) args r => ⨆ (hp : ℕ) (y : ℕ),
    ⌜args = [hp, y] ∧ r = 0⌝ *
    (hp ↦ hp + 6) * (hp + 1 ↦ a.length) * (hp + 2 ↦ hp + 6 + a.length) *
    (hp + 3 ↦ b.length) * (hp + 4 ↦ hp + 6 + a.length + b.length) * (hp + 5 ↦ g.length) *
    Assn.list (hp + 6) a * Assn.list (hp + 6 + a.length) b *
    Assn.list (hp + 6 + a.length + b.length) g *
    Assn.block (hp + 6 + a.length + b.length + g.length) (y - hp)

/-- A header of six words after a block makes a longer block. -/
theorem l108_merge_head {a n y : ℕ} {P : Assn} (hP : P ≤ Assn.block a n) (hy : y = a + n)
    (v0 v1 v2 v3 v4 v5 : ℕ) :
    P * (y ↦ v0) * (y + 1 ↦ v1) * (y + 2 ↦ v2) * (y + 3 ↦ v3) * (y + 4 ↦ v4) * (y + 5 ↦ v5) ≤
      Assn.block a (n + 6) := by
  have k1 := l108_pa (y := v0) hP hy
  have k2 := l108_pa (y := v1) k1 (show y + 1 = a + (n + 1) by wr_omega)
  have k3 := l108_pa (y := v2) k2 (show y + 2 = a + (n + 1 + 1) by wr_omega)
  have k4 := l108_pa (y := v3) k3 (show y + 3 = a + (n + 1 + 1 + 1) by wr_omega)
  have k5 := l108_pa (y := v4) k4 (show y + 4 = a + (n + 1 + 1 + 1 + 1) by wr_omega)
  have k6 := l108_pa (y := v5) k5 (show y + 5 = a + (n + 1 + 1 + 1 + 1 + 1) by wr_omega)
  exact le_trans k6 (le_of_eq (congrArg (Assn.block a) (by wr_omega)))

/-- Six words written over a list of six words. -/
theorem l108_set6 {L : List ℕ} (hL : L.length = 6) (v0 v1 v2 v3 v4 v5 : ℕ) :
    (((((L.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5 =
      [v0, v1, v2, v3, v4, v5] := by
  match L, hL with
  | [_, _, _, _, _, _], _ => rfl

/-- A list of six words is six cells. -/
theorem l108_list6 (a v0 v1 v2 v3 v4 v5 : ℕ) :
    Assn.list a [v0, v1, v2, v3, v4, v5] =
      (a ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2) * (a + 3 ↦ v3) * (a + 4 ↦ v4) * (a + 5 ↦ v5) := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, ← mul_assoc, Nat.add_assoc, Nat.reduceAdd]

/-- Three lists one after the other are one list. -/
theorem l108_list3 (a : ℕ) (l1 l2 l3 : List ℕ) :
    Assn.list a l1 * Assn.list (a + l1.length) l2 * Assn.list (a + l1.length + l2.length) l3 =
      Assn.list a (l1 ++ l2 ++ l3) := by
  rw [Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc]

set_option maxHeartbeats 2000000 in
/-- `l108SplitMv` meets `l108SplitMvSpec` in time `40 (|a| + |b| + |g|) + 100`. -/
theorem l108SplitMv_meets {w : ℕ} {prog : Program} {f mvP : ℕ}
    (hproc : prog.procs[f]? = some (l108SplitMv mvP))
    (hmv : Meets w prog mvP ((l108MoveDownSpec w).withCost fun x _ => 40 * x.2.length + 20)) :
    Meets w prog f ((l108SplitMvSpec w).withCost fun x _ =>
      40 * (x.1.length + x.2.1.length + x.2.2.length) + 100) := by
  sep_enter ⟨a, b, g⟩ with hw hy hfit
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.block hp (y - hp) = Assn.block hp 6 * Assn.block (hp + 6) (y - (hp + 6)) by
    rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (l108_merge_head (a := hp + 6) (n := y - (hp + 6))
    (P := Assn.block (hp + 6) (y - (hp + 6))) le_rfl (by wr_omega) y0 a.length y2 b.length y4
    g.length)
  sep_apply (show Assn.block (hp + 6) (y - (hp + 6) + 6) =
    ⨆ J : List ℕ, ⌜J.length = y - (hp + 6) + 6⌝ * Assn.list (hp + 6) J from rfl)
  sep_apply (l108_list3 (y + 6) a b g)
  have hlen : (a ++ b ++ g).length = a.length + b.length + g.length := by simp; wr_omega
  sep_step from (J, a ++ b ++ g)
  sep_apply (l108_list3 (hp + 6) a b g).symm
  sep_apply (show Assn.block hp 6 = ⨆ L : List ℕ, ⌜L.length = 6⌝ * Assn.list hp L from rfl)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  rw [l108_set6 h_1]
  sep_apply (l108_list6 hp (hp + 6) a.length (hp + 6 + a.length) b.length
    (hp + 6 + a.length + b.length) g.length)
  sep_step

/-- Phase C, then the move of its output down to `rec + 6`, with the header at `rec`. -/
wram_def l108SplitCM (cP mvP : ℕ) (p, x, u, r, stP, iw, il, dP, dl, ap, al, t, sh, hc, rec) {
  vC := cP(p, x, u, r, stP, iw, il, dP, dl, ap, al, t, sh, hc, rec)
  y := mem[rec]
  z := mvP(rec, y)
  return vC
}

/-- The spec of phase C with the move. The pre is that of `l108SplitC2Spec`, with the scratch
below the input of Lemma 10.7, the drawing and the assignment. The post is an output of Lemma 10.8
whose child states and glue are at `rec + 6`, with the header at `rec`. -/
def l108SplitCMSpec (w : ℕ) (D : ℕ → ℕ) (c : ℕ × ℕ → ℕ) : Spec (L108SplitCArg D) where
  pre A args := ⨆ (stP : ℕ) (iw : ℕ) (dP : ℕ) (ap : ℕ) (hc : ℕ) (rec : ℕ) (z : ℕ),
    ⌜args = [A.p, A.x, A.I.u, max (D A.p) A.p * A.x, stP, iw, A.pc.in107.enc.length, dP,
        A.d.words.length, ap, A.asg.length, A.I.t, A.pc.shift, hc, rec] ∧
      A.Z₂l.Nodup ∧ (∀ v, v ∈ A.Z₂l ↔ v ∈ (SplitInput.Drawn.cutsOf A.sc).Z₂) ∧
      A.Z₂l.length ≤ 3 * (2 * A.B - 1) ∧
      A.need c ≤ A.R ∧ stP + (encodeBankedCylinder A.I.cyl).length < 2 ^ w ∧
      hc + A.R < 2 ^ w ∧ rec + 6 ≤ iw ∧ iw + A.pc.in107.enc.length ≤ dP ∧
      dP + A.d.words.length ≤ ap ∧ ap + A.asg.length ≤ hc⌝ *
    Assn.list stP (encodeBankedCylinder A.I.cyl) * (rec ↦ z) *
    Assn.block (rec + 1) (iw - (rec + 1)) * Assn.list iw A.pc.in107.enc *
    Assn.block (iw + A.pc.in107.enc.length) (dP - (iw + A.pc.in107.enc.length)) *
    Assn.list dP A.d.words * Assn.block (dP + A.d.words.length) (ap - (dP + A.d.words.length)) *
    Assn.list ap A.asg * Assn.block (ap + A.asg.length) (hc - (ap + A.asg.length)) *
    Assn.free hc A.R
  post A args v := ⨆ (stP : ℕ) (iw : ℕ) (dP : ℕ) (ap : ℕ) (hc : ℕ) (rec : ℕ)
      (st1Enc : List ℕ) (st2Enc : List ℕ) (glueEnc : List ℕ)
      (out : Lemma108Out A.B A.x A.I.cyl A.I.l108_two_le_t A.I.x_pos A.I.π (lemma108M D A.p A.B)),
    ⌜args = [A.p, A.x, A.I.u, max (D A.p) A.p * A.x, stP, iw, A.pc.in107.enc.length, dP,
        A.d.words.length, ap, A.asg.length, A.I.t, A.pc.shift, hc, rec] ∧
      rec + 6 + st1Enc.length + st2Enc.length + glueEnc.length ≤ v ∧
      v ≤ hc + A.need c ∧
      l108State.rep A.p A.B A.x (out.Sc 0) (out.cylc 0) st1Enc ∧
      l108State.rep A.p A.B A.x (out.Sc 1) (out.cylc 1) st2Enc ∧
      l108GlueRep A.I.S (out.Sc 0) (out.Sc 1) out.Z (out.emb 0) (out.emb 1) out.disk glueEnc⌝ *
    Assn.list stP (encodeBankedCylinder A.I.cyl) *
    (rec ↦ rec + 6) * (rec + 1 ↦ st1Enc.length) * (rec + 2 ↦ rec + 6 + st1Enc.length) *
    (rec + 3 ↦ st2Enc.length) * (rec + 4 ↦ rec + 6 + st1Enc.length + st2Enc.length) *
    (rec + 5 ↦ glueEnc.length) * Assn.list (rec + 6) st1Enc *
    Assn.list (rec + 6 + st1Enc.length) st2Enc *
    Assn.list (rec + 6 + st1Enc.length + st2Enc.length) glueEnc *
    Assn.block (rec + 6 + st1Enc.length + st2Enc.length + glueEnc.length)
      (v - (rec + 6 + st1Enc.length + st2Enc.length + glueEnc.length)) *
    Assn.free v (A.R - A.need c)

/-- The scratch below the output of phase C makes one block from the record on. -/
theorem l108_cm_scratch {rec iw dP ap hc y y0 : ℕ} {enc dw asg : List ℕ} (h1 : rec + 1 ≤ iw)
    (h3 : iw + enc.length ≤ dP) (h4 : dP + dw.length ≤ ap) (h7 : ap + asg.length ≤ hc)
    (h8 : hc ≤ y) :
    (rec ↦ y0) * Assn.block (rec + 1) (iw - (rec + 1)) * Assn.list iw enc *
      Assn.block (iw + enc.length) (dP - (iw + enc.length)) * Assn.list dP dw *
      Assn.block (dP + dw.length) (ap - (dP + dw.length)) * Assn.list ap asg *
      Assn.block (ap + asg.length) (hc - (ap + asg.length)) * Assn.block hc (y - hc) ≤
      Assn.block rec (y - rec) := by
  have k1 : (rec ↦ y0) ≤ Assn.block rec 1 := by
    have h := Assn.list_le_block (a := rec) (l := [y0]) (n := 1) rfl
    simp only [Assn.list_cons, Assn.list_nil, mul_one] at h
    exact h
  have k2 := l108_ba (b := rec + 1) (k := iw - (rec + 1)) k1 rfl
  have k3 := l108_la (b := iw) (l := enc) k2 (by wr_omega)
  have k4 := l108_ba (b := iw + enc.length) (k := dP - (iw + enc.length)) k3 (by wr_omega)
  have k5 := l108_la (b := dP) (l := dw) k4 (by wr_omega)
  have k6 := l108_ba (b := dP + dw.length) (k := ap - (dP + dw.length)) k5 (by wr_omega)
  have k7 := l108_la (b := ap) (l := asg) k6 (by wr_omega)
  have k8 := l108_ba (b := ap + asg.length) (k := hc - (ap + asg.length)) k7 (by wr_omega)
  have k9 := l108_ba (b := hc) (k := y - hc) k8 (by wr_omega)
  exact le_trans k9 (le_of_eq (congrArg (Assn.block rec) (by wr_omega)))

/-- Two blocks one after the other make one block. -/
theorem l108_bb {a n b k m : ℕ} (hb : b = a + n) (hm : m = n + k) :
    Assn.block a n * Assn.block b k ≤ Assn.block a m := by
  subst hb hm; exact le_of_eq (Assn.block_add ..).symm

set_option maxHeartbeats 2000000 in
/-- `l108SplitCM` meets `l108SplitCMSpec`: the output of phase C (`l108SplitC2_meets`) moves down
to `rec + 6` (`l108SplitMv_meets`). -/
theorem l108SplitCM_meets {w : ℕ} {prog : Program} {f cP mvP : ℕ} {D : ℕ → ℕ}
    {c : ℕ × ℕ → ℕ} (hw : 6 < 2 ^ w)
    (hproc : prog.procs[f]? = some (l108SplitCM cP mvP))
    (hC : Meets w prog cP ((l108SplitC2Spec w D c).withCost fun A _ => A.cost c + 40))
    (hmv : Meets w prog mvP ((l108SplitMvSpec w).withCost fun x _ =>
      40 * (x.1.length + x.2.1.length + x.2.2.length) + 100)) :
    Meets w prog f ((l108SplitCMSpec w D c).withCost fun A _ =>
      A.cost c + 40 * A.need c + 400) := by
  sep_enter ⟨p, B, x, I, pc, d, sp, sc, Z₂l, R⟩ with hnd hZ hZl hneed hst hhc hri hid hda hah
  sep_step from (⟨p, B, x, I, pc, d, sp, sc, Z₂l, R⟩ : L108SplitCArg D)
    with hcy hyv hvC hr1 hr2 hg
  sep_step
  sep_apply (l108_cm_scratch (y0 := y) (show rec + 1 ≤ iw by wr_omega) hid hda hah hcy)
  have hy6 : rec + 6 ≤ y := by wr_omega
  have hyw : y + 6 + st1Enc.length + st2Enc.length + glueEnc.length < 2 ^ w := by wr_omega
  have h1w : 1 < 2 ^ w := by wr_omega
  sep_step from (st1Enc, st2Enc, glueEnc)
  sep_apply (l108_bb (a := rec + 6 + st1Enc.length + st2Enc.length + glueEnc.length)
    (n := y - rec) (b := y + 6 + st1Enc.length + st2Enc.length + glueEnc.length)
    (k := vC - (y + 6 + st1Enc.length + st2Enc.length + glueEnc.length))
    (m := vC - (rec + 6 + st1Enc.length + st2Enc.length + glueEnc.length)) (by wr_omega)
    (by wr_omega))
  have hL : st1Enc.length + st2Enc.length + glueEnc.length ≤
      (⟨p, B, x, I, pc, d, sp, sc, Z₂l, R⟩ : L108SplitCArg D).need c := by wr_omega
  sep_step
  sep_exists stP, iw, dP, ap, hc, rec, st1Enc, st2Enc, glueEnc, out

end

end MinorDecomp

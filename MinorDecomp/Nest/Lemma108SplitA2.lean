module

public import MinorDecomp.Nest.Lemma108SplitBound
public import MinorDecomp.Nest.Lemma108Contract
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase A of `splitEntry`, second half: the rectangle

After S1–S3, the split writes the input of Lemma 10.7 (S4) and calls the picture entry of
Lemma 10.7, which draws the rectangle. This file is that part of phase A.

* `l108SplitA2` writes the input of Lemma 10.7 after a scratch block of `u + 1 + t` words, then
  calls the picture entry right after it. It writes four words at `rec`: where the input and the
  drawing are, and their lengths.
* `l108SplitA2_meets`: the program meets `l108SplitA2Spec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The second half of phase A: S4, then the picture entry. -/
wram_def l108SplitA2 (in107P picP : ℕ) (p, x, cP, cl, txP, u, pw, swP, r, gwP, ng, t, sc, rec) {
  iw := sc + u + 1 + t
  e := in107P(cP, cl, txP, u, pw, swP, r, gwP, ng, t, x, sc, iw)
  ph := iw + e
  v := picP(p, x, 6 * u + 13, r, iw, e, ph)
  dP := mem[ph]
  dL := mem[ph + 1]
  mem[rec] := iw
  mem[rec + 1] := e
  mem[rec + 2] := dP
  mem[rec + 3] := dL
  return v
}

/-- The input of the second half of phase A: the split input `I` for `M = lemma108M D p B`, a
planar choice for the width `max (D p, p) x`, and the number `R` of free words. -/
structure L108SplitA2Arg (D : ℕ → ℕ) where
  p : ℕ
  B : ℕ
  x : ℕ
  I : SplitInput p B x (lemma108M D p B)
  pc : I.PlanarChoice (max (D p) p * x)
  R : ℕ

namespace L108SplitA2Arg

variable {D : ℕ → ℕ} (A : L108SplitA2Arg D) (c : ℕ × ℕ → ℕ)

/-- The input of `l108In107W`. -/
noncomputable abbrev J : L108In107Idx := A.pc.in107Idx

/-- The memory of the second half of phase A. -/
noncomputable abbrev need : ℕ :=
  (A.I.u + 1 + A.I.t) + (A.J.room + c (A.p, A.x) * (A.J.room + 1))

/-- The time of the second half of phase A. -/
noncomputable abbrev cost : ℕ := A.J.cost + c (A.p, A.x) * (A.J.room + 1) + 100

end L108SplitA2Arg

/-- The spec of the second half of phase A. Pre: the words of the rotated cylinder, of `Q`, of
the matching, of the group and of the guards. Post: a drawing `d`, the record
`[iw, |in107|, dP, |dw|]` at `rec`, the input of Lemma 10.7 at `iw = sc + u + 1 + t` and the
drawing at `dP`. -/
def l108SplitA2Spec (w : ℕ) (D : ℕ → ℕ) (c : ℕ × ℕ → ℕ) : Spec (L108SplitA2Arg D) where
  pre A args := ⨆ (cP : ℕ) (txP : ℕ) (pw : ℕ) (swP : ℕ) (gwP : ℕ) (sc : ℕ) (rec : ℕ),
    ⌜args = [A.p, A.x, cP, A.J.cyl.length, txP, A.I.u, pw, swP, max (D A.p) A.p * A.x, gwP,
        A.J.gw.length, A.I.t, sc, rec] ∧ A.need c ≤ A.R ∧ cP + A.J.cyl.length < 2 ^ w ∧
      txP + A.I.Q.encode.length < 2 ^ w ∧ pw + A.I.u < 2 ^ w ∧
      swP + max (D A.p) A.p * A.x < 2 ^ w ∧ gwP + A.J.gw.length < 2 ^ w ∧ rec + 4 < 2 ^ w ∧
      sc + A.R < 2 ^ w⌝ *
    Assn.list cP A.J.cyl * Assn.list txP A.I.Q.encode * Assn.list pw A.J.πw *
    Assn.list swP A.J.sw * Assn.list gwP A.J.gw * Assn.free sc A.R * Assn.free rec 4
  post A args v := ⨆ (cP : ℕ) (txP : ℕ) (pw : ℕ) (swP : ℕ) (gwP : ℕ) (sc : ℕ) (rec : ℕ)
      (d : A.pc.in107.Drawing D) (dP : ℕ),
    ⌜args = [A.p, A.x, cP, A.J.cyl.length, txP, A.I.u, pw, swP, max (D A.p) A.p * A.x, gwP,
        A.J.gw.length, A.I.t, sc, rec] ∧
      sc + A.I.u + 1 + A.I.t + A.pc.in107.enc.length ≤ dP ∧ dP + d.words.length ≤ v ∧
      v ≤ sc + A.need c⌝ *
    Assn.list cP A.J.cyl * Assn.list txP A.I.Q.encode * Assn.list pw A.J.πw *
    Assn.list swP A.J.sw * Assn.list gwP A.J.gw *
    Assn.list rec [sc + A.I.u + 1 + A.I.t, A.pc.in107.enc.length, dP, d.words.length] *
    Assn.block sc (A.I.u + 1 + A.I.t) * Assn.list (sc + A.I.u + 1 + A.I.t) A.pc.in107.enc *
    Assn.block (sc + A.I.u + 1 + A.I.t + A.pc.in107.enc.length)
      (dP - (sc + A.I.u + 1 + A.I.t + A.pc.in107.enc.length)) *
    Assn.list dP d.words * Assn.block (dP + d.words.length) (v - (dP + d.words.length)) *
    Assn.free v (A.R - A.need c)

/-- The header of an answer and the block after it make one block. -/
theorem l108_head_block {h oP x y : ℕ} (h1 : h + 2 ≤ oP) :
    (h ↦ x) * (h + 1 ↦ y) * Assn.block (h + 2) (oP - (h + 2)) ≤ Assn.block h (oP - h) := by
  have e : (h ↦ x) * (h + 1 ↦ y) = Assn.list h [x, y] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one]
  rw [e, show oP - h = 2 + (oP - (h + 2)) by wr_omega, Assn.block_add]
  exact Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl

set_option maxHeartbeats 2000000 in
theorem l108SplitA2_meets {w : ℕ} {prog : Program} {f in107P picP : ℕ} {D : ℕ → ℕ}
    {c : ℕ × ℕ → ℕ}
    (hp : prog.procs[f]? = some (l108SplitA2 in107P picP))
    (hin : Meets w prog in107P ((l108In107WSpec w).withCost fun J _ => J.cost))
    (hpic : Meets w prog picP (planarPictureSpec w D c)) :
    Meets w prog f ((l108SplitA2Spec w D c).withCost fun A _ => A.cost c) := by
  sep_enter ⟨p, B, x, I, pc, R⟩ with hneed hcP htx hpw hsw hgw hrec hsc
  simp only [L108SplitA2Arg.need, L108SplitA2Arg.J] at hneed hcP hgw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := pc.in107Idx_pre
  have hwl := L108In107Idx.words_le_room pc.in107Idx
  have hwe := pc.in107Idx_words
  have hQ : pc.in107Idx.Ps.length = I.u := I.hlen
  have hJt : pc.in107Idx.t = I.t := rfl
  have hJx : pc.in107Idx.x = x := rfl
  have hsl : pc.in107Idx.sw.length = max (D p) p * x := by simp [SplitInput.PlanarChoice.in107Idx]
  simp only [L108SplitA2Arg.J]
  sep_step
  have hrm : pc.in107Idx.t + pc.in107Idx.t ≤ pc.in107Idx.room := by
    unfold L108In107Idx.room; wr_omega
  sep_apply (show Assn.free sc R = Assn.free sc (pc.in107Idx.Ps.length + 1 + pc.in107Idx.t) *
      Assn.free (sc + I.u + 1 + I.t) (R - (I.u + 1 + I.t)) by
    rw [show sc + I.u + 1 + I.t = sc + (pc.in107Idx.Ps.length + 1 + pc.in107Idx.t) by wr_omega,
      ← Assn.free_add']
    congr 1; wr_omega)
  sep_apply (show Assn.free (sc + I.u + 1 + I.t) (R - (I.u + 1 + I.t)) =
      Assn.free (sc + I.u + 1 + I.t) pc.in107Idx.room *
      Assn.free (sc + I.u + 1 + I.t + pc.in107Idx.room) (R - (I.u + 1 + I.t) - pc.in107Idx.room) by
    rw [← Assn.free_add']; congr 1; wr_omega)
  sep_apply (show Assn.list txP I.Q.encode = Assn.list txP (Transaction.mk pc.in107Idx.Ps).encode
    from rfl)
  have htx' : txP + (Transaction.mk pc.in107Idx.Ps).encode.length < 2 ^ w := htx
  sep_step from pc.in107Idx
  sep_step
  rw [hwe] at he hwl
  subst he
  have hcm : c (p, x) * (pc.in107.enc.length + 1) ≤ c (p, x) * (pc.in107Idx.room + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have hpc : planarPictureCost c pc.in107 = c (p, x) * (pc.in107.enc.length + 1) := rfl
  sep_apply (show Assn.list iw pc.in107Idx.words = Assn.list iw pc.in107.enc by rw [hwe])
  sep_apply (show Assn.free (iw + pc.in107Idx.words.length)
      (pc.in107Idx.room - pc.in107Idx.words.length) *
      Assn.free (sc + I.u + 1 + I.t + pc.in107Idx.room) (R - (I.u + 1 + I.t) - pc.in107Idx.room) =
      Assn.free (iw + pc.in107.enc.length) (planarPictureCost c pc.in107 +
        (R - (I.u + 1 + I.t) - pc.in107.enc.length - planarPictureCost c pc.in107)) by
    rw [hwe, l108_free_join (by wr_omega)]; congr 1; wr_omega)
  have h6u : 6 * I.u + 13 < 2 ^ w := by
    have := I.t_eq; have := I.u_ge; have := I.x_ge; wr_omega
  sep_step from (pc.in107, R - (I.u + 1 + I.t) - pc.in107.enc.length - planarPictureCost c pc.in107)
  rotate_left
  · exact pc.in107_pre rfl rfl
  obtain ⟨d, rfl⟩ := h_11
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  subst hdL
  sep_apply (show Assn.list rec (((((List.replicate 4 0).set 0 iw).set 1 pc.in107.enc.length).set 2
      outPtr).set 3 d.words.length) =
      Assn.list rec [iw, pc.in107.enc.length, outPtr, d.words.length] from rfl)
  sep_apply (l108_head_block (h := iw + pc.in107.enc.length) (oP := outPtr) (by wr_omega))
  sep_apply (show Assn.free v (R - (I.u + 1 + I.t) - pc.in107.enc.length -
      planarPictureCost c pc.in107) = Assn.free v (R - (I.u + 1 + I.t + (pc.in107Idx.room +
        c (p, x) * (pc.in107Idx.room + 1)))) *
      Assn.free (v + (R - (I.u + 1 + I.t + (pc.in107Idx.room + c (p, x) * (pc.in107Idx.room + 1)))))
        (R - (I.u + 1 + I.t) - pc.in107.enc.length - planarPictureCost c pc.in107 -
          (R - (I.u + 1 + I.t + (pc.in107Idx.room + c (p, x) * (pc.in107Idx.room + 1))))) by
    rw [← Assn.free_add']; congr 1; wr_omega)
  sep_apply (show Assn.block sc (pc.in107Idx.Ps.length + 1 + pc.in107Idx.t) =
      Assn.block sc (I.u + 1 + I.t) by rw [hQ, hJt])
  subst hiw
  sep_step
  · simp only [L108SplitA2Arg.cost, L108SplitA2Arg.J]; wr_omega
  · simp only [L108SplitA2Arg.need, L108SplitA2Arg.J]; wr_omega

end

end MinorDecomp

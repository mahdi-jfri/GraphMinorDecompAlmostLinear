module

public import MinorDecomp.Nest.Lemma108SplitC
public import MinorDecomp.Nest.Lemma108Build
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase C of `splitEntry` with an output of Lemma 10.8

`l108SplitC2` calls phase C (`l108SplitC`) and reads its children as an output of Lemma 10.8
(`Lemma108Out`), built by `mkOut` from the cuts of both sides and their witnesses, as in
`exists_out`. So the top level of the split sees the output only through `Lemma108Out`.

* `l108_exists_out`: the child states and the glue of phase C are those of an output.
* `l108SplitC2_meets`: the program meets `l108SplitC2Spec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- **The output of the split** from the children of phase C (as in `exists_out`): the two child
states and the glue of phase C are those of an output of Lemma 10.8. -/
theorem l108_exists_out {p B x : ℕ} {D : ℕ → ℕ} {I : SplitInput p B x (lemma108M D p B)}
    {pc : I.PlanarChoice (max (D p) p * x)} {d : pc.in107.Drawing D} {sp : (pc.drawn d).Sep}
    {sc : (c : Fin 2) → SplitInput.Drawn.SideCut sp c} {Z₂l : List ℕ}
    (bc : BandChildren (pc.drawn d).pic (2 * x) x (l108_hmq x) I.x_pos Z₂l.toFinset
      (SplitInput.Drawn.cutsOf sc).side)
    (hnd : Z₂l.Nodup) (hZ : ∀ v, v ∈ Z₂l ↔ v ∈ (SplitInput.Drawn.cutsOf sc).Z₂)
    (hlen : Z₂l.length ≤ 3 * (2 * B - 1)) (ht2 : 2 ≤ lemma108M D p B * x) (hx1 : 1 ≤ x)
    {st1 st2 g : List ℕ}
    (h1 : l108State.rep p B x (bc.S' (SplitInput.Drawn.toOp 0))
      ((pc.drawn d).childCyl bc (SplitInput.Drawn.toOp 0)) st1)
    (h2 : l108State.rep p B x (bc.S' (SplitInput.Drawn.toOp 1))
      ((pc.drawn d).childCyl bc (SplitInput.Drawn.toOp 1)) st2)
    (hg : l108GlueRep I.S (bc.S' (SplitInput.Drawn.toOp 0)) (bc.S' (SplitInput.Drawn.toOp 1))
      ((pc.drawn d).pic.Z ∪ Z₂l.toFinset) (bc.emb (SplitInput.Drawn.toOp 0))
      (bc.emb (SplitInput.Drawn.toOp 1)) (bc.twoHoleDisk ((pc.drawn d).hole_ports bc)) g) :
    ∃ out : Lemma108Out B x I.cyl ht2 hx1 I.π (lemma108M D p B),
      l108State.rep p B x (out.Sc 0) (out.cylc 0) st1 ∧
      l108State.rep p B x (out.Sc 1) (out.cylc 1) st2 ∧
      l108GlueRep I.S (out.Sc 0) (out.Sc 1) out.Z (out.emb 0) (out.emb 1) out.disk g := by
  have hcard : Z₂l.toFinset.card ≤ 3 * (2 * B - 1) := by
    rw [List.toFinset_card_of_nodup hnd]; exact hlen
  exact ⟨SplitInput.Drawn.mkOut bc rfl ht2 hx1 hcard
    (fun z hz => SplitInput.Drawn.cuts_Z₂_reg sc ((hZ z).mp (List.mem_toFinset.mp hz)))
    (fun c => (sc c).witness bc (SplitInput.Drawn.cutsOf_side sc c)), h1, h2, hg⟩

/-- `2 ≤ t` for the split input. -/
theorem SplitInput.l108_two_le_t {p B x M : ℕ} (I : SplitInput p B x M) : 2 ≤ M * x := by
  have h1 := I.t_ge; have h2 := I.x_pos; simp only [SplitInput.t] at h1; wr_omega

/-- Phase C with its output as an output of Lemma 10.8: one call of `l108SplitC`. -/
wram_def l108SplitC2 (cP : ℕ) (p, x, u, r, stP, iw, il, dP, dl, ap, al, t, sh, hc, rec) {
  v := cP(p, x, u, r, stP, iw, il, dP, dl, ap, al, t, sh, hc, rec)
  return v
}

/-- The spec of phase C with its output as an output `out` of Lemma 10.8. The pre is that of
`l108SplitCSpec` with the bound `|Z₂l| ≤ 3 (2B - 1)`. -/
def l108SplitC2Spec (w : ℕ) (D : ℕ → ℕ) (c : ℕ × ℕ → ℕ) : Spec (L108SplitCArg D) where
  pre A args := ⨆ (stP : ℕ) (iw : ℕ) (dP : ℕ) (ap : ℕ) (hc : ℕ) (rec : ℕ) (z : ℕ),
    ⌜args = [A.p, A.x, A.I.u, max (D A.p) A.p * A.x, stP, iw, A.pc.in107.enc.length, dP,
        A.d.words.length, ap, A.asg.length, A.I.t, A.pc.shift, hc, rec] ∧ rec < 2 ^ w ∧
      A.Z₂l.Nodup ∧ (∀ v, v ∈ A.Z₂l ↔ v ∈ (SplitInput.Drawn.cutsOf A.sc).Z₂) ∧
      A.Z₂l.length ≤ 3 * (2 * A.B - 1) ∧
      A.need c ≤ A.R ∧ stP + (encodeBankedCylinder A.I.cyl).length < 2 ^ w ∧
      iw + A.pc.in107.enc.length < 2 ^ w ∧ dP + A.d.words.length < 2 ^ w ∧
      ap + A.asg.length < 2 ^ w ∧ hc + A.R < 2 ^ w⌝ *
    Assn.list stP (encodeBankedCylinder A.I.cyl) * Assn.list iw A.pc.in107.enc *
    Assn.list dP A.d.words * Assn.list ap A.asg * Assn.free hc A.R * (rec ↦ z)
  post A args v := ⨆ (stP : ℕ) (iw : ℕ) (dP : ℕ) (ap : ℕ) (hc : ℕ) (rec : ℕ) (y : ℕ)
      (st1Enc : List ℕ) (st2Enc : List ℕ) (glueEnc : List ℕ)
      (out : Lemma108Out A.B A.x A.I.cyl A.I.l108_two_le_t A.I.x_pos A.I.π (lemma108M D A.p A.B)),
    ⌜args = [A.p, A.x, A.I.u, max (D A.p) A.p * A.x, stP, iw, A.pc.in107.enc.length, dP,
        A.d.words.length, ap, A.asg.length, A.I.t, A.pc.shift, hc, rec] ∧
      hc ≤ y ∧ y + 6 + st1Enc.length + st2Enc.length + glueEnc.length ≤ v ∧
      v ≤ hc + A.need c ∧
      l108State.rep A.p A.B A.x (out.Sc 0) (out.cylc 0) st1Enc ∧
      l108State.rep A.p A.B A.x (out.Sc 1) (out.cylc 1) st2Enc ∧
      l108GlueRep A.I.S (out.Sc 0) (out.Sc 1) out.Z (out.emb 0) (out.emb 1) out.disk glueEnc⌝ *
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

set_option maxHeartbeats 2000000 in
/-- `l108SplitC2` meets `l108SplitC2Spec`: the children of phase C give an output of Lemma 10.8
(`l108_exists_out`). -/
theorem l108SplitC2_meets {w : ℕ} {prog : Program} {f cP : ℕ} {D : ℕ → ℕ} {c : ℕ × ℕ → ℕ}
    (hproc : prog.procs[f]? = some (l108SplitC2 cP))
    (hC : Meets w prog cP ((l108SplitCSpec w D c).withCost fun A _ => A.cost c)) :
    Meets w prog f ((l108SplitC2Spec w D c).withCost fun A _ => A.cost c + 40) := by
  sep_enter ⟨p, B, x, I, pc, d, sp, sc, Z₂l, R⟩ with hrec hnd hZ hZl hneed hst hiw hdP hap hhc
  sep_step from (⟨p, B, x, I, pc, d, sp, sc, Z₂l, R⟩ : L108SplitCArg D)
    with hcy hyv hvC hr1 hr2 hg
  obtain ⟨out, ho1, ho2, hog⟩ := l108_exists_out bc hnd hZ hZl I.l108_two_le_t I.x_pos hr1 hr2 hg
  clear hr1 hr2 hg
  sep_step
  sep_exists stP, iw, dP, ap, hc, rec, y, st1Enc, st2Enc, glueEnc, out

end

end MinorDecomp

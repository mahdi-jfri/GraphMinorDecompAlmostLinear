module

public import MinorDecomp.Nest.Lemma108SplitCM
public import MinorDecomp.Nest.Lemma108SplitCost
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phases B and C of `splitEntry`

After phase A, the split reads the record of phase A at `hp`, runs phase B (`l108SplitB`) after
the scratch of phase A, reads the record of phase B, and runs phase C with the move of its output
(`l108SplitCM`). `l108SplitBC` does these steps, so that the top level of the split only calls
phase A and then `l108SplitBC`. Each proof then sees few facts at a time.

The time and memory of these steps are bounded by `P³ N` (`Lemma108SplitCost.lean`), where `P`
bounds the numbers that depend only on `p, B, x` and `N` bounds the size of the state. The spec
takes `P` and `N` as numbers with the bounds they give (`L108SplitBCArg.Bounds`).

* `l108SplitBC_meets`: the program meets `l108SplitBCSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The argument of phases B and C: that of phase B (`L108SplitBArg`), with two numbers `P` and
`N` that bound the input. -/
structure L108SplitBCArg (D : ℕ → ℕ) where
  p : ℕ
  B : ℕ
  x : ℕ
  I : SplitInput p B x (lemma108M D p B)
  pc : I.PlanarChoice (max (D p) p * x)
  d : pc.in107.Drawing D
  R : ℕ
  P : ℕ
  N : ℕ

namespace L108SplitBCArg

variable {D : ℕ → ℕ} (A : L108SplitBCArg D)

/-- The bounds of the split: `P` bounds `c(p, x)`, `2B`, `x` and `t`, and `N` bounds the size of
the society and the words of the state. The sizes of the input of Lemma 10.7 and of the drawing
follow from these, as in the proof of the bounds of phase A. -/
def Bounds (c : ℕ × ℕ → ℕ) : Prop :=
  c (A.p, A.x) ≤ A.P ∧ 2 * A.B ≤ A.P ∧ A.x ≤ A.P ∧ A.I.t ≤ A.P ∧ 1 ≤ A.P ∧
    A.I.S.graph.n ≤ A.N ∧ A.I.S.graph.m ≤ A.N ∧ (encodeBankedCylinder A.I.cyl).length ≤ A.N ∧
    1 ≤ A.N ∧ A.pc.in107.enc.length ≤ 60 * (A.P * A.N) ∧
    A.d.words.length ≤ 140 * (A.P * (A.P * A.N))

/-- The memory of phases B and C. -/
abbrev need : ℕ := 2000 * (A.P * (A.P * (A.P * A.N)))

/-- The time of phases B and C. -/
abbrev cost : ℕ := 500000 * (A.P * (A.P * (A.P * A.N)))

end L108SplitBCArg

/-- Phases B and C of the split, after phase A. -/
wram_def l108SplitBC (bP cmP : ℕ) (p, B, t, x, stP, hp, vA) {
  iw := mem[hp]
  il := mem[hp + 1]
  dP := mem[hp + 2]
  dl := mem[hp + 3]
  s0 := mem[hp + 4]
  m0 := mem[hp + 5]
  k := B + B - 1
  vB := bP(stP, iw, dP, x, t, k, s0, m0, vA, vA + 2)
  ap := mem[vA]
  al := mem[vA + 1]
  r := (t / (512 * x) - k * k - B) * x
  v := cmP(p, x, t / 32, r, stP, iw, il, dP, dl, ap, al, t, x + s0, vB, hp)
  return v
}

/-- The spec of phases B and C. Pre: the post of phase A (`l108SplitASpec`), with the record of
phase A at `hp` and the free words from `vA` on. Post: an output of Lemma 10.8 whose child states
and glue are at `hp + 6`, with the header at `hp`. -/
def l108SplitBCSpec (w : ℕ) (D : ℕ → ℕ) (c : ℕ × ℕ → ℕ) : Spec (L108SplitBCArg D) where
  pre A args := ⨆ (stP : ℕ) (hp : ℕ) (vA : ℕ) (iw : ℕ) (dP : ℕ),
    ⌜args = [A.p, A.B, A.I.t, A.x, stP, hp, vA] ∧ A.Bounds c ∧ A.need ≤ A.R ∧
      stP + (encodeBankedCylinder A.I.cyl).length < 2 ^ w ∧ vA + A.R < 2 ^ w ∧ hp + 6 ≤ iw ∧
      iw + A.pc.in107.enc.length ≤ dP ∧ dP + A.d.words.length ≤ vA⌝ *
    Assn.list stP (encodeBankedCylinder A.I.cyl) *
    Assn.list hp [iw, A.pc.in107.enc.length, dP, A.d.words.length, A.pc.sel0,
      (A.pc.guards.map Fin.val).getD 0 0] *
    Assn.block (hp + 6) (iw - (hp + 6)) * Assn.list iw A.pc.in107.enc *
    Assn.block (iw + A.pc.in107.enc.length) (dP - (iw + A.pc.in107.enc.length)) *
    Assn.list dP A.d.words * Assn.block (dP + A.d.words.length) (vA - (dP + A.d.words.length)) *
    Assn.free vA A.R
  post A args v := ⨆ (stP : ℕ) (hp : ℕ) (vA : ℕ)
      (st1Enc : List ℕ) (st2Enc : List ℕ) (glueEnc : List ℕ)
      (out : Lemma108Out A.B A.x A.I.cyl A.I.l108_two_le_t A.I.x_pos A.I.π (lemma108M D A.p A.B)),
    ⌜args = [A.p, A.B, A.I.t, A.x, stP, hp, vA] ∧
      hp + 6 + st1Enc.length + st2Enc.length + glueEnc.length ≤ v ∧ v ≤ vA + A.need ∧
      l108State.rep A.p A.B A.x (out.Sc 0) (out.cylc 0) st1Enc ∧
      l108State.rep A.p A.B A.x (out.Sc 1) (out.cylc 1) st2Enc ∧
      l108GlueRep A.I.S (out.Sc 0) (out.Sc 1) out.Z (out.emb 0) (out.emb 1) out.disk glueEnc⌝ *
    Assn.list stP (encodeBankedCylinder A.I.cyl) *
    (hp ↦ hp + 6) * (hp + 1 ↦ st1Enc.length) * (hp + 2 ↦ hp + 6 + st1Enc.length) *
    (hp + 3 ↦ st2Enc.length) * (hp + 4 ↦ hp + 6 + st1Enc.length + st2Enc.length) *
    (hp + 5 ↦ glueEnc.length) * Assn.list (hp + 6) st1Enc *
    Assn.list (hp + 6 + st1Enc.length) st2Enc *
    Assn.list (hp + 6 + st1Enc.length + st2Enc.length) glueEnc *
    Assn.block (hp + 6 + st1Enc.length + st2Enc.length + glueEnc.length)
      (v - (hp + 6 + st1Enc.length + st2Enc.length + glueEnc.length)) *
    Assn.free v (A.R - A.need)

/-- The rest of the record of phase A and the scratch after it make one block. -/
theorem l108_bc_head {a c b : ℕ} {l : List ℕ} (hl : l.length = 5) (hc : c = a + 5) (hb : c ≤ b) :
    Assn.list a l * Assn.block c (b - c) ≤ Assn.block a (b - a) := by
  have k := l108_ba (b := c) (k := b - c) (Assn.list_le_block (a := a) hl) hc
  exact le_trans k (le_of_eq (congrArg (Assn.block a) (by wr_omega)))

/-- The scratch after the drawing, the record of phase B and the scratch of phase B before the
assignment make one block. -/
theorem l108_bc_mid {a b c : ℕ} {l : List ℕ} (hl : l.length = 2) (hab : a ≤ b) (hbc : b + 2 ≤ c) :
    Assn.block a (b - a) * Assn.list b l * Assn.block (b + 2) (c - (b + 2)) ≤
      Assn.block a (c - a) := by
  have k1 := l108_la (b := b) (l := l) (le_refl (Assn.block a (b - a))) (by wr_omega)
  have k2 := l108_ba (b := b + 2) (k := c - (b + 2)) k1 (by wr_omega)
  exact le_trans k2 (le_of_eq (congrArg (Assn.block a) (by wr_omega)))

set_option maxHeartbeats 2000000 in
/-- `l108SplitBC` meets `l108SplitBCSpec`: phase B (`l108SplitBSpec`), then phase C with the move
(`l108SplitCM_meets`), with the bounds of `Lemma108SplitCost.lean`. -/
theorem l108SplitBC_meets {w : ℕ} {prog : Program} {f bP cmP : ℕ} {D : ℕ → ℕ}
    {c : ℕ × ℕ → ℕ} (hw : 6 < 2 ^ w)
    (hproc : prog.procs[f]? = some (l108SplitBC bP cmP))
    (hB : Meets w prog bP ((l108SplitBSpec w D).withCost fun A _ => A.cost))
    (hCM : Meets w prog cmP ((l108SplitCMSpec w D c).withCost fun A _ =>
      A.cost c + 40 * A.need c + 400)) :
    Meets w prog f ((l108SplitBCSpec w D c).withCost fun A _ => A.cost) := by
  sep_enter ⟨p, B, x, I, pc, d, R, P, N⟩ with hbd hneed hst hvR hpi hid hdv
  dsimp only [L108SplitBCArg.Bounds] at hbd
  obtain ⟨hcP, hBP, hxP, htP, hP1, hnN, hmN, hSN, hN1, hE, hW⟩ := hbd
  have hY : (⟨p, B, x, I, pc, d, R, P, N⟩ : L108SplitBCArg D).need =
      2000 * (P * (P * (P * N))) := rfl
  have hcost : (⟨p, B, x, I, pc, d, R, P, N⟩ : L108SplitBCArg D).cost =
      500000 * (P * (P * (P * N))) := rfl
  obtain ⟨hc1, hc2, hc3⟩ := l108_chain (N := N) hP1
  have hc0 : P ≤ P * N := Nat.le_mul_of_pos_right _ hN1
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  obtain rfl : iw = iw_1 := hiw_1.symm
  obtain rfl : il = pc.in107.enc.length := hil
  obtain rfl : dP = dP_1 := hdP_1.symm
  obtain rfl : dl = (BandSphereData.words d).length := hdl
  obtain rfl : s0 = pc.sel0 := hs0
  obtain rfl : m0 = (List.map Fin.val pc.guards).getD 0 0 := hm0
  clear hiw_1 hdP_1
  have hBw : B + B < 2 ^ w := by wr_omega
  sep_step
  have hNBe : (⟨p, B, x, I, pc, d, R - 2⟩ : L108SplitBArg D).need ≤ 300 * (P * N) :=
    L108SplitBArg.need_le _ hP1 hN1 hnN hmN hBP
  have hCBe : (⟨p, B, x, I, pc, d, R - 2⟩ : L108SplitBArg D).cost ≤ 100000 * (P * (P * N)) :=
    L108SplitBArg.cost_le _ hP1 hN1 hnN hmN hBP hxP htP hE hW
  have hNB2 : (⟨p, B, x, I, pc, d, R - 2⟩ : L108SplitBArg D).need ≤ R - 2 := by wr_omega
  have hiww : iw + pc.in107.enc.length < 2 ^ w := by wr_omega
  have hdPw : dP + (BandSphereData.words d).length < 2 ^ w := by wr_omega
  have hv2 : vA + 2 < 2 ^ w := by wr_omega
  have hgw : vA + 2 + (R - 2) < 2 ^ w := by wr_omega
  sep_apply (l108_free_take (v := vA) 2 (n := R) (by wr_omega))
  sep_step from (⟨p, B, x, I, pc, d, R - 2⟩ : L108SplitBArg D)
    with hk2 hnd hZ hZl hga hav hvB
  clear hNB2 hiww hdPw hv2 hgw hk2
  generalize hNBv : (⟨p, B, x, I, pc, d, R - 2⟩ : L108SplitBArg D).need = NB at hNBe hav hvB ⊢
  generalize hCBv : (⟨p, B, x, I, pc, d, R - 2⟩ : L108SplitBArg D).cost = CB at hCBe ⊢
  clear hNBv hCBv
  subst hk hvB
  sep_step
  sep_step
  obtain rfl : ap = ap_1 := hap_1.symm
  obtain rfl : al = (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length := hal
  clear hap_1
  have hkk : (B + B - 1) * (B + B - 1) ≤ lemma108M D p B := by
    rw [show B + B - 1 = 2 * B - 1 by wr_omega]; unfold lemma108M; wr_omega
  have hMt : lemma108M D p B ≤ lemma108M D p B * x := Nat.le_mul_of_pos_right _ I.x_pos
  have htP' : lemma108M D p B * x ≤ P := htP
  have h512 : 512 * x < 2 ^ w := by wr_omega
  have hkw : (B + B - 1) * (B + B - 1) < 2 ^ w := by wr_omega
  have hrd : (lemma108M D p B * x / (512 * x) - (B + B - 1) * (B + B - 1) - B) * x =
      max (D p) p * x := by rw [lemma108M_div D p B x I.x_pos]
  have hrw : (lemma108M D p B * x / (512 * x) - (B + B - 1) * (B + B - 1) - B) * x < 2 ^ w := by
    have hmx : max (D p) p * x ≤ lemma108M D p B * x :=
      Nat.mul_le_mul_right _ (by unfold lemma108M; wr_omega)
    rw [hrd]; wr_omega
  sep_step
  obtain rfl : r = max (D p) p * x := hr.trans hrd
  clear hrd hkw h512 hrw
  have hasg : (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length =
      4 + Z₂l.length + I.S.graph.n := by
    simp only [l108AsgEnc, encParts_length, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, l108_sideWords_length]
    wr_omega
  have hA8 : (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length ≤
      8 * (P * N) := by wr_omega
  have hphC := l108_phaseC_le hcP hE hW hA8 hSN hP1 hN1
  have hNCe : (⟨p, B, x, I, pc, d, sp, sc, Z₂l, R - 2 - NB⟩ :
      L108SplitCArg D).need c ≤ 1000 * (P * (P * (P * N))) := hphC.1
  have hCCe : (⟨p, B, x, I, pc, d, sp, sc, Z₂l, R - 2 - NB⟩ :
      L108SplitCArg D).cost c ≤ 250000 * (P * (P * (P * N))) := hphC.2
  clear hphC hasg
  sep_apply (show Assn.list hp [iw, pc.in107.enc.length, dP, (BandSphereData.words d).length,
      pc.sel0, (List.map Fin.val pc.guards).getD 0 0] =
      (hp ↦ iw) * Assn.list (hp + 1) [pc.in107.enc.length, dP, (BandSphereData.words d).length,
        pc.sel0, (List.map Fin.val pc.guards).getD 0 0] from rfl)
  sep_apply (l108_bc_head (a := hp + 1) (c := hp + 6) (b := iw) (l := [pc.in107.enc.length, dP,
    (BandSphereData.words d).length, pc.sel0, (List.map Fin.val pc.guards).getD 0 0]) rfl
    (by wr_omega) (by wr_omega))
  sep_apply (l108_bc_mid (a := dP + (BandSphereData.words d).length) (b := vA) (c := ap)
    (l := [ap, (l108AsgEnc I.S.graph.n Z₂l (SplitInput.Drawn.cutsOf sc).side).length]) rfl hdv hga)
  have hshw : x + pc.sel0 < 2 ^ w := by
    have h1 : pc.shift ≤ lemma108M D p B * x := pc.shift_le
    have h2 : pc.shift = x + pc.sel0 := rfl
    wr_omega
  have hsh' : x + pc.sel0 = pc.shift := rfl
  have hNR : (⟨p, B, x, I, pc, d, sp, sc, Z₂l, R - 2 - NB⟩ : L108SplitCArg D).need c ≤
      R - 2 - NB := by wr_omega
  have hcw : vA + 2 + NB + (R - 2 - NB) < 2 ^ w := by wr_omega
  have hda : dP + (BandSphereData.words d).length ≤ ap := by wr_omega
  have hah : ap + (⟨p, B, x, I, pc, d, sp, sc, Z₂l, R - 2 - NB⟩ : L108SplitCArg D).asg.length ≤
      vA + 2 + NB := hav
  clear hproc hB hkk hMt hga
  sep_step from (⟨p, B, x, I, pc, d, sp, sc, Z₂l, R - 2 - NB⟩ : L108SplitCArg D)
    with hsh2 hLv hvC hr1 hr2 hg
  clear hNR hcw hda hah hshw hsh2 hsh'
  generalize hNCv : (⟨p, B, x, I, pc, d, sp, sc, Z₂l, R - 2 - NB⟩ :
      L108SplitCArg D).need c = NC at hNCe hvC ⊢
  generalize hCCv : (⟨p, B, x, I, pc, d, sp, sc, Z₂l, R - 2 - NB⟩ :
      L108SplitCArg D).cost c = CC at hCCe ⊢
  clear hNCv hCCv
  have hvBC : v ≤ vA + (⟨p, B, x, I, pc, d, R, P, N⟩ : L108SplitBCArg D).need := by wr_omega
  sep_apply (l108_free_take (v := v) (R - (⟨p, B, x, I, pc, d, R, P, N⟩ : L108SplitBCArg D).need)
    (n := R - 2 - NB - NC) (by wr_omega))
  sep_step
  sep_exists stP, hp, vA, st1Enc, st2Enc, glueEnc, out

end

end MinorDecomp

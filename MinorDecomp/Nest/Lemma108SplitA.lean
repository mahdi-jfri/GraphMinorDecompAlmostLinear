module

public import MinorDecomp.Nest.Lemma108SplitBound
public import MinorDecomp.Nest.Lemma108SplitW
public import MinorDecomp.Nest.Lemma108SplitPi
public import MinorDecomp.Nest.L108CylRays
public import MinorDecomp.Nest.Lemma108SplitA2
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Phase A of `splitEntry`: draw the rectangle

The first phase of the split runs S1–S4 and the picture entry of Lemma 10.7.

1. `l108Pi` (S1) writes the words of the matching `π` of `Q`.
2. `l108Choice` (S2) writes the planar group and the guards, for the width
   `r = max (D p, p) x`, which the split reads from `t = m x` (`lemma108M_div`).
3. `l108RotW` and `l108CylRays` (S3) write the cylinder with its radial paths read from the shift
   on.
4. `l108SplitA2` (in `Lemma108SplitA2.lean`) writes the input of Lemma 10.7 (S4) and calls the
   picture entry of Lemma 10.7, which draws the rectangle.

The phase writes a record of six words for the later phases: where the input of Lemma 10.7 and
the drawing are, their lengths, the first word of the group and the first guard. All its other
words come back as scratch.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The memory of phase A, for `u` paths of `Q`, the width `r`, `t` radial paths, `S0` words of the
state, `Qe` words of `Q` and the cost factor `cc` of the picture entry. -/
def l108NeedA (u r t S0 Qe cc : ℕ) : ℕ :=
  3 * u + (2 * u + r + 4) + t + (2 + S0) + (u + 1 + t) +
    (l108RoomB S0 Qe r t + cc * (l108RoomB S0 Qe r t + 1))

/-- The time of phase A. -/
def l108CostA (u r t x S0 Qe cc : ℕ) : ℕ :=
  l108PiCost u + (50 * u * u + 300 * u + 30 * r + 4000) + (30 * t + 20) + (120 * S0 + 450) +
    (20 * S0 + 60 * u + 25 * l108TxB r Qe + 25 * l108TxB 4 Qe + 150 * r + 1000 + 100 * t +
      120 * x + 1000) +
    cc * (l108RoomB S0 Qe r t + 1) + 400

/-- Phase A: S1, S2, the rotated cylinder (S3), then the second half `l108SplitA2` (S4 and the
picture entry). It writes the record `[iw, |in107|, dP, |dw|, sel0, m0]` at `rec` and returns the
end of the words it used. -/
wram_def l108SplitA (piP choiceP rotP crP a2P : ℕ) (p, B, t, x, stP, txP, rec, a) {
  u := t / 32
  y := piP(stP, t, x, txP, a)
  pw := a + u + u
  sc := pw + u
  k := B + B - 1
  r := (t / (512 * x) - k * k - B) * x
  ng := choiceP(pw, u, r, sc)
  swP := sc + u + u
  gwP := swP + r
  s0 := mem[swP]
  m0 := mem[gwP]
  sh := x + s0
  fP := gwP + 4
  y := rotP(t, sh, fP)
  cH := fP + t
  y := crP(stP, fP, t, cH)
  cl := mem[cH + 1]
  v := a2P(p, x, cH + 2, cl, txP, u, pw, swP, r, gwP, ng, t, cH + 2 + cl, rec)
  mem[rec + 4] := s0
  mem[rec + 5] := m0
  return v
}

/-- The input of phase A: the split input `I` for `M = lemma108M D p B` and the number `R` of
free words. -/
structure L108SplitAArg (D : ℕ → ℕ) where
  p : ℕ
  B : ℕ
  x : ℕ
  I : SplitInput p B x (lemma108M D p B)
  R : ℕ

namespace L108SplitAArg

variable {D : ℕ → ℕ} (A : L108SplitAArg D) (c : ℕ × ℕ → ℕ)

/-- The width of the planar group. -/
abbrev r : ℕ := max (D A.p) A.p * A.x

/-- The words of the state. -/
noncomputable abbrev S0 : ℕ := (encodeBankedCylinder A.I.cyl).length

/-- The words of `Q`. -/
abbrev Qe : ℕ := A.I.Q.encode.length

/-- The memory of phase A. -/
noncomputable abbrev need : ℕ := l108NeedA A.I.u A.r A.I.t A.S0 A.Qe (c (A.p, A.x))

/-- The time of phase A. -/
noncomputable abbrev cost : ℕ := l108CostA A.I.u A.r A.I.t A.x A.S0 A.Qe (c (A.p, A.x))

end L108SplitAArg

/-- The spec of phase A. Post: a planar choice `pc` for the width `r`, a drawing `d` of the input
of Lemma 10.7, the record, the input of Lemma 10.7 at `iw` and the drawing at `dP`. -/
def l108SplitASpec (w : ℕ) (D : ℕ → ℕ) (c : ℕ × ℕ → ℕ) : Spec (L108SplitAArg D) where
  pre A args := ⨆ (stP : ℕ) (txP : ℕ) (rec : ℕ) (a : ℕ),
    ⌜args = [A.p, A.B, A.I.t, A.x, stP, txP, rec, a] ∧ A.need c ≤ A.R ∧
      stP + A.S0 < 2 ^ w ∧ txP + A.Qe < 2 ^ w ∧ rec + 6 < 2 ^ w ∧ a + A.R < 2 ^ w⌝ *
    Assn.list stP (encodeBankedCylinder A.I.cyl) * Assn.list txP A.I.Q.encode *
    Assn.free rec 6 * Assn.free a A.R
  post A args v := ⨆ (stP : ℕ) (txP : ℕ) (rec : ℕ) (a : ℕ) (pc : A.I.PlanarChoice A.r)
      (d : pc.in107.Drawing D) (iw : ℕ) (dP : ℕ),
    ⌜args = [A.p, A.B, A.I.t, A.x, stP, txP, rec, a] ∧ a ≤ iw ∧
      iw + pc.in107.enc.length ≤ dP ∧ dP + d.words.length ≤ v ∧ v ≤ a + A.need c⌝ *
    Assn.list stP (encodeBankedCylinder A.I.cyl) * Assn.list txP A.I.Q.encode *
    Assn.list rec [iw, pc.in107.enc.length, dP, d.words.length, pc.sel0,
      (pc.guards.map Fin.val).getD 0 0] *
    Assn.block a (iw - a) * Assn.list iw pc.in107.enc *
    Assn.block (iw + pc.in107.enc.length) (dP - (iw + pc.in107.enc.length)) *
    Assn.list dP d.words * Assn.block (dP + d.words.length) (v - (dP + d.words.length)) *
    Assn.free v (A.R - A.need c)

/-- The input of S3 in phase A: the radial paths of the state read from radial path `a` on. -/
noncomputable def SplitInput.rotCylIdx {p B x M : ℕ} (I : SplitInput p B x M) (a : ℕ) :
    L108CylRaysIdx :=
  ⟨I.S, I.cyl.R, I.cyl.T, I.cyl.hR, I.cyl.arcChoice, I.t, I.cyl.C, I.cyl.hN, I.t,
    I.cyl.allRadials, I.t, I.rotBack a⟩

theorem l108GuardBlock_length (πw : List ℕ) (u lo hi : ℕ) :
    (l108GuardBlock πw u lo hi).length = 4 := by
  unfold l108GuardBlock; split <;> rfl

/-- The time of `l108In107W` in the split, bounded by the words of the state and of `Q`. -/
theorem SplitInput.PlanarChoice.cost_le {p B x M : ℕ} {I : SplitInput p B x M} {r : ℕ}
    (pc : I.PlanarChoice r) : pc.in107Idx.cost ≤ 20 * (encodeBankedCylinder I.cyl).length +
      60 * I.u + 25 * l108TxB r I.Q.encode.length + 25 * l108TxB 4 I.Q.encode.length + 150 * r +
      1000 + 100 * I.t + 120 * x + 1000 := by
  have hc := I.rotCyl_le pc.shift
  have hL := l108Sub_encode_le I.Q.paths pc.sw
  have hG := l108Sub_encode_le I.Q.paths pc.gw
  have hg := pc.guards_length_le
  have hsw : pc.sw.length = r := by simp
  have hgw : pc.gw.length ≤ 4 := by simpa using hg
  have hG4 : l108TxB pc.gw.length (Transaction.mk I.Q.paths).encode.length ≤
      l108TxB 4 (Transaction.mk I.Q.paths).encode.length := by
    unfold l108TxB; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hgw) _
  have hQ : I.Q.paths.length = I.u := I.hlen
  rw [hsw] at hL
  unfold L108In107Idx.cost
  simp only [SplitInput.PlanarChoice.in107Idx, L108In107Idx.txL, L108In107Idx.txG]
  have : (Transaction.mk I.Q.paths) = I.Q := rfl
  rw [this] at hL hG hG4
  wr_omega

/-- A list after a block makes a longer block. -/
theorem l108_la {P : Assn} {a n b : ℕ} {l : List ℕ} (hP : P ≤ Assn.block a n) (hb : b = a + n) :
    P * Assn.list b l ≤ Assn.block a (n + l.length) := by
  subst hb
  rw [Assn.block_add]
  exact Assn.mul_le_mul_of_le hP (Assn.list_le_block rfl)

/-- A block after a block makes a longer block. -/
theorem l108_ba {P : Assn} {a n b k : ℕ} (hP : P ≤ Assn.block a n) (hb : b = a + n) :
    P * Assn.block b k ≤ Assn.block a (n + k) := by
  subst hb
  rw [Assn.block_add]
  exact Assn.mul_le_mul_of_le hP le_rfl

/-- A cell after a block makes a longer block. -/
theorem l108_pa {P : Assn} {a n b y : ℕ} (hP : P ≤ Assn.block a n) (hb : b = a + n) :
    P * (b ↦ y) ≤ Assn.block a (n + 1) := by
  rw [← Assn.list_singleton]
  exact l108_la hP hb

/-- **The scratch of phase A**, from `a` up to the input of Lemma 10.7, is one block: the words of
S1, the scratch of S2, the group and the guards, the rotated indices and the rotated cylinder
with its header, and the scratch of S4. -/
theorem l108_phaseA_block {a u r t cH y1 y2 : ℕ} {l1 l2 l3 l4 l5 l6 l7 l8 : List ℕ}
    (h1 : l1.length = u) (h2 : l2.length = u) (h3 : l3.length = u) (h4 : l4.length = r)
    (h56 : l5.length + l6.length = 4) (h7 : l7.length = t)
    (hcH : cH = a + u + u + u + u + u + r + 4 + t) :
    Assn.list a l1 * Assn.list (a + u) l2 * Assn.list (a + u + u) l3 *
      Assn.block (a + u + u + u) (2 * u) * Assn.list (a + u + u + u + u + u) l4 *
      Assn.list (a + u + u + u + u + u + r) l5 *
      Assn.list (a + u + u + u + u + u + r + l5.length) l6 *
      Assn.list (a + u + u + u + u + u + r + 4) l7 * (cH ↦ y1) * (cH + 1 ↦ y2) *
      Assn.list (cH + 2) l8 * Assn.block (cH + 2 + l8.length) (u + 1 + t) ≤
    Assn.block a (cH + 2 + l8.length + u + 1 + t - a) := by
  have s1 : Assn.list a l1 * Assn.list (a + u) l2 ≤ Assn.block a (u + l2.length) :=
    l108_la (Assn.list_le_block h1) rfl
  have s2 := l108_la (l := l3) (b := a + u + u) s1 (by wr_omega)
  have s3 := l108_ba (k := 2 * u) (b := a + u + u + u) s2 (by wr_omega)
  have s4 := l108_la (l := l4) (b := a + u + u + u + u + u) s3 (by wr_omega)
  have s5 := l108_la (l := l5) (b := a + u + u + u + u + u + r) s4 (by wr_omega)
  have s6 := l108_la (l := l6) (b := a + u + u + u + u + u + r + l5.length) s5 (by wr_omega)
  have s7 := l108_la (l := l7) (b := a + u + u + u + u + u + r + 4) s6 (by wr_omega)
  have s8 := l108_pa (y := y1) (b := cH) s7 (by wr_omega)
  have s9 := l108_pa (y := y2) (b := cH + 1) s8 (by wr_omega)
  have s10 := l108_la (l := l8) (b := cH + 2) s9 (by wr_omega)
  have s11 := l108_ba (k := u + 1 + t) (b := cH + 2 + l8.length) s10 (by wr_omega)
  exact le_trans s11 (le_of_eq (congrArg _ (by wr_omega)))

/-- The record of phase A: four words from the second half, then the first word of the group and
the first guard. -/
theorem l108_rec6 (rec a b c d e f : ℕ) :
    Assn.list rec [a, b, c, d] * Assn.list (rec + 4) (((List.replicate 2 0).set 0 e).set 1 f) =
      Assn.list rec [a, b, c, d, e, f] := by
  rw [show [a, b, c, d, e, f] = [a, b, c, d] ++ [e, f] from rfl, Assn.list_append]
  rfl

/-- The first `m` of `n` free words, and the rest. -/
theorem l108_free_take {v n : ℕ} (m : ℕ) (h : m ≤ n) :
    Assn.free v n = Assn.free v m * Assn.free (v + m) (n - m) := by
  rw [← Assn.free_add']; congr 1; wr_omega

/-- The guard block is the guard words, then the rest of the block. -/
theorem l108_guard_split (πw : List ℕ) (u lo hi : ℕ) :
    l108GuardBlock πw u lo hi = l108GuardWords πw u lo hi ++
      (l108GuardBlock πw u lo hi).drop (l108GuardWords πw u lo hi).length := by
  conv_lhs => rw [← List.take_append_drop (l108GuardWords πw u lo hi).length
    (l108GuardBlock πw u lo hi)]
  rw [l108GuardBlock_take]

attribute [local irreducible] encodeCylinder in
set_option maxHeartbeats 2000000 in
theorem l108SplitA_meets {w : ℕ} {prog : Program} {f piP choiceP rotP crP a2P : ℕ}
    {D : ℕ → ℕ} {c : ℕ × ℕ → ℕ}
    (hp : prog.procs[f]? = some (l108SplitA piP choiceP rotP crP a2P))
    (hpi : Meets w prog piP ((l108PiSpec w).withCost fun I _ => l108PiCost (I.t / 32)))
    (hch : Meets w prog choiceP ((l108ChoiceSpec w).withCost fun x _ =>
      50 * x.1.length * x.1.length + 300 * x.1.length + 30 * x.2 + 4000))
    (hrot : Meets w prog rotP ((l108RotWSpec w).withCost fun x _ => 30 * x.1 + 20))
    (hcr : Meets w prog crP
      ((l108CylRaysSpec w).withCost fun ⟨I, _⟩ _ => l108CylRaysCost I.outEnc.length))
    (ha2 : Meets w prog a2P ((l108SplitA2Spec w D c).withCost fun A _ => A.cost c)) :
    Meets w prog f ((l108SplitASpec w D c).withCost fun A _ => A.cost c) := by
  sep_enter ⟨p, B, x, I, R⟩ with hneed hst htx hrec ha
  simp only [L108SplitAArg.need, L108SplitAArg.S0, L108SplitAArg.Qe, L108SplitAArg.r] at hneed hst htx
  have hx := I.x_ge
  have hu4 := I.u_ge
  have htu := I.t_eq
  have hSt := I.state_length_ge
  have hQe := I.Q_encode_le
  have hband := I.u_ge_band (D := D) rfl
  have hDp : p ≤ max (D p) p := le_max_right _ _
  have hp5 := I.hp
  have hr1 : 1 ≤ max (D p) p * x := by
    have : 5 * 1 ≤ max (D p) p * x := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have hBx : B ≤ B * x := Nat.le_mul_of_pos_right B (by wr_omega)
  obtain ⟨hπl, hnd, hperm, hsome, h9, pc, hsel, hguards⟩ :=
    I.choice_prog (r := max (D p) p * x) hr1 (by wr_omega)
  have hut : I.t / 32 = I.u := rfl
  unfold l108NeedA at hneed
  sep_step
  rw [hut] at hu
  subst hu
  have hw32 : 32 < 2 ^ w := by wr_omega
  sep_apply (show Assn.free a R = Assn.free a (3 * I.u) * Assn.free (a + 3 * I.u) (R - 3 * I.u) by
    rw [← Assn.free_add']; congr 1; wr_omega)
  sep_step from (⟨I.S, I.t, I.cyl, x, I.Q, I.π⟩ : L108PiIdx)
  rotate_left
  · exact I.hit_matching
  · exact I.hlen
  simp only [hut]
  have hrr : I.t / (512 * x) - (B + B - 1) * (B + B - 1) - B = max (D p) p :=
    lemma108M_div D p B x (by wr_omega)
  have hM : I.t = (max (D p) p + (B + B - 1) * (B + B - 1) + B) * (512 * x) := by
    show lemma108M D p B * x = _
    unfold lemma108M
    rw [show 2 * B - 1 = B + B - 1 by wr_omega]
    ring
  have hkk : (B + B - 1) * (B + B - 1) ≤ I.t := by
    rw [hM]; exact le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
  have h512 : 512 * x ≤ I.t := by
    rw [hM]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
  have hrt : max (D p) p * x ≤ I.t := by
    rw [hM]
    calc max (D p) p * x ≤ (max (D p) p + (B + B - 1) * (B + B - 1) + B) * x :=
          Nat.mul_le_mul_right _ (by wr_omega)
      _ ≤ _ := Nat.mul_le_mul_left _ (by wr_omega)
  sep_step
  sep_step
  sep_step
  sep_step
  all_goals try (subst hk; first | wr_omega | (rw [hrr]; wr_omega))
  subst hpw hsc hk hr
  rw [hrr]
  sep_apply (show Assn.free (a + 3 * I.u) (R - 3 * I.u) =
      Assn.free (a + I.u + I.u + I.u) (2 * (l108PiWords I.π).length + max (D p) p * x + 4) *
        Assn.free (a + I.u + I.u + I.u + (2 * I.u + max (D p) p * x + 4))
          (R - 3 * I.u - (2 * I.u + max (D p) p * x + 4)) by
    rw [hπl, ← Assn.free_add', show a + 3 * I.u = a + I.u + I.u + I.u by wr_omega]
    congr 1; wr_omega)
  sep_apply (show Assn.list (a + 2 * I.u) (l108PiWords I.π) =
      Assn.list (a + I.u + I.u) (l108PiWords I.π) by congr 1; wr_omega)
  sep_step from (l108PiWords I.π, max (D p) p * x)
  rotate_left
  · rw [hπl]; exact h9
  subst hng
  simp only [hπl]
  rw [← hsel, l108_guard_split, ← hguards, Assn.list_append]
  have hgl : (pc.guards.map Fin.val).length ≤ 4 := by simpa using pc.guards_length_le
  have hg1 : 1 ≤ (pc.guards.map Fin.val).length := by
    rcases pc.guards_spec with ⟨m, h, -⟩ | ⟨g1, g2, g3, g4, h, -⟩ <;> rw [h] <;> simp
  have hs0 := pc.sel0_lt
  have hswl : (List.ofFn fun j => (pc.sel j).1).length = max (D p) p * x := List.length_ofFn
  sep_step
  sep_step
  sep_step
  obtain rfl : s0 = pc.sel0 := by rw [hs0_1]; simp only [List.getElem_ofFn]; rfl
  sep_step
  sep_step
  sep_step
  have hfree := hneed
  sep_apply (show Assn.free (a + I.u + I.u + I.u + (2 * I.u + max (D p) p * x + 4))
      (R - 3 * I.u - (2 * I.u + max (D p) p * x + 4)) =
      Assn.free (a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4) I.t *
        Assn.free (a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4 + I.t)
          (R - 3 * I.u - (2 * I.u + max (D p) p * x + 4) - I.t) by
    rw [← Assn.free_add']; congr 1 <;> wr_omega)
  sep_step from (I.t, x + pc.sel0)
  subst hswP hgwP hsh
  sep_step
  subst hcH
  have hcl := I.rotCyl_le pc.shift
  have hroom := pc.room_le
  have hwl := L108In107Idx.words_le_room pc.in107Idx
  have hcyl : (I.rotCylIdx pc.shift).outEnc.length = pc.in107Idx.cyl.length := rfl
  have hcy : pc.in107Idx.cyl.length ≤ (encodeBankedCylinder I.cyl).length := hcl
  sep_apply (show Assn.list stP (encodeBankedCylinder I.cyl) =
      Assn.list stP (I.rotCylIdx pc.shift).inEnc from rfl)
  sep_apply (show Assn.list (a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4)
      (l108RotWords I.t (x + pc.sel0)) =
      Assn.list (a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4)
        (I.rotCylIdx pc.shift).fWords from rfl)
  sep_apply (show Assn.free (a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4 + I.t)
      (R - 3 * I.u - (2 * I.u + max (D p) p * x + 4) - I.t) =
      Assn.free (a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4 + I.t)
        (2 + (I.rotCylIdx pc.shift).outEnc.length +
          (R - 3 * I.u - (2 * I.u + max (D p) p * x + 4) - I.t - (2 + pc.in107Idx.cyl.length))) by
    congr 1; rw [hcyl]; simp only [SplitInput.PlanarChoice.in107Idx] at hwl hroom ⊢; wr_omega)
  -- bounds for the cylinder-rays call
  have hstCR : stP + (I.rotCylIdx pc.shift).inEnc.length < 2 ^ w := hst
  have hkCR : a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4 +
      (I.rotCylIdx pc.shift).k' < 2 ^ w := by
    show a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4 + I.t < 2 ^ w; wr_omega
  sep_step from (I.rotCylIdx pc.shift, R - 3 * I.u - (2 * I.u + max (D p) p * x + 4) -
          I.t - (2 + pc.in107Idx.cyl.length))
  subst h
  sep_step
  subst hcl_1
  have hcm : c (p, x) * (pc.in107Idx.room + 1) ≤ c (p, x) *
      (l108RoomB (encodeBankedCylinder I.cyl).length I.Q.encode.length (max (D p) p * x) I.t + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have hJc := pc.cost_le
  have hneed2 : I.u + 1 + I.t + (pc.in107Idx.room + c (p, x) * (pc.in107Idx.room + 1)) ≤
      R - 3 * I.u - (2 * I.u + max (D p) p * x + 4) - I.t - (2 + pc.in107Idx.cyl.length) := by
    wr_omega
  sep_apply (show Assn.free rec 6 = Assn.free rec 4 * Assn.free (rec + 4) 2 by
    rw [← Assn.free_add'])
  sep_apply (show Assn.list (a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4 + I.t + 2)
      (I.rotCylIdx pc.shift).outEnc =
      Assn.list (a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4 + I.t + 2)
        pc.in107Idx.cyl from rfl)
  sep_apply (show Assn.list (a + I.u + I.u) (l108PiWords I.π) =
      Assn.list (a + I.u + I.u) pc.in107Idx.πw from rfl)
  sep_apply (show Assn.list (a + I.u + I.u + I.u + 2 * I.u) (List.ofFn fun j => (pc.sel j).1) =
      Assn.list (a + I.u + I.u + I.u + I.u + I.u) pc.in107Idx.sw by congr 1; wr_omega)
  sep_apply (show Assn.list (a + I.u + I.u + I.u + 2 * I.u + max (D p) p * x)
      (List.map Fin.val pc.guards) =
      Assn.list (a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x) pc.in107Idx.gw by
    congr 1; wr_omega)
  have hfitA : a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4 + I.t + 2 +
      (I.rotCylIdx pc.shift).outEnc.length + (R - 3 * I.u - (2 * I.u + max (D p) p * x + 4) -
        I.t - (2 + pc.in107Idx.cyl.length)) < 2 ^ w := by wr_omega
  have hgwA : a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x +
      (⟨p, B, x, I, pc, R - 3 * I.u - (2 * I.u + max (D p) p * x + 4) - I.t -
        (2 + pc.in107Idx.cyl.length)⟩ : L108SplitA2Arg D).J.gw.length < 2 ^ w := by
    show _ + (List.map Fin.val pc.guards).length < 2 ^ w
    wr_omega
  -- cylinder encoding fits in a word
  have hcylA : a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4 + I.t + 2 +
      (⟨p, B, x, I, pc, R - 3 * I.u - (2 * I.u + max (D p) p * x + 4) - I.t -
        (2 + pc.in107Idx.cyl.length)⟩ : L108SplitA2Arg D).J.cyl.length < 2 ^ w := by
    show _ + pc.in107Idx.cyl.length < 2 ^ w
    wr_omega
  sep_step from (⟨p, B, x, I, pc, R - 3 * I.u - (2 * I.u + max (D p) p * x + 4) - I.t -
    (2 + pc.in107Idx.cyl.length)⟩ : L108SplitA2Arg D)
  sep_step
  sep_step
  obtain rfl : m0 = (pc.guards.map Fin.val).getD 0 0 := by
    rw [hm0, List.getD_eq_getElem _ _ (by wr_omega)]
  simp only [L108SplitA2Arg.J, L108SplitA2Arg.need] at h_7 ⊢
  sep_apply (l108_rec6 rec _ _ _ _ pc.sel0 ((pc.guards.map Fin.val).getD 0 0))
  have hgd := l108GuardBlock_length (l108PiWords I.π) I.u (l108ChLo (l108PiWords I.π) (max (D p) p * x))
    (l108ChHi (l108PiWords I.π) (max (D p) p * x))
  have hgwl : pc.in107Idx.gw.length = (List.map Fin.val pc.guards).length := rfl
  sep_apply (l108_phaseA_block (a := a) (u := I.u) (r := max (D p) p * x) (t := I.t)
    (cH := a + I.u + I.u + I.u + I.u + I.u + max (D p) p * x + 4 + I.t) (l1 := ends) (l2 := lasts)
    (l3 := pc.in107Idx.πw) (l4 := pc.in107Idx.sw) (l5 := pc.in107Idx.gw)
    (l6 := List.drop (List.map Fin.val pc.guards).length (l108GuardBlock (l108PiWords I.π) I.u
      (l108ChLo (l108PiWords I.π) (max (D p) p * x)) (l108ChHi (l108PiWords I.π) (max (D p) p * x))))
    (l7 := (I.rotCylIdx pc.shift).fWords) (l8 := pc.in107Idx.cyl) (by wr_omega) (by wr_omega)
    (by simp [SplitInput.PlanarChoice.in107Idx]; wr_omega) (by simp [SplitInput.PlanarChoice.in107Idx])
    (by simp only [List.length_drop, SplitInput.PlanarChoice.in107Idx]; simp at hgd hgl ⊢; wr_omega)
    (by simp [L108CylRaysIdx.fWords, SplitInput.rotCylIdx]) rfl)
  have hfin : R - (⟨p, B, x, I, R⟩ : L108SplitAArg D).need c ≤
      R - 3 * I.u - (2 * I.u + max (D p) p * x + 4) - I.t - (2 + pc.in107Idx.cyl.length) -
        (I.u + 1 + I.t + (pc.in107Idx.room + c (p, x) * (pc.in107Idx.room + 1))) := by
    simp only [L108SplitAArg.need, L108SplitAArg.S0, L108SplitAArg.Qe, L108SplitAArg.r]
    unfold l108NeedA
    wr_omega
  sep_apply (l108_free_take (v := v) _ hfin)
  sep_apply (show Assn.list stP (I.rotCylIdx pc.shift).inEnc =
    Assn.list stP (encodeBankedCylinder I.cyl) from rfl)
  have hv : v ≤ a + (⟨p, B, x, I, R⟩ : L108SplitAArg D).need c := by
    simp only [L108SplitAArg.need, L108SplitAArg.S0, L108SplitAArg.Qe, L108SplitAArg.r]
    unfold l108NeedA
    wr_omega
  sep_step
  simp only [L108SplitAArg.cost, L108SplitAArg.S0, L108SplitAArg.Qe, L108SplitAArg.r,
    L108SplitA2Arg.cost, L108SplitA2Arg.J, l108CostA, l108CylRaysCost]
  wr_omega

end

end MinorDecomp

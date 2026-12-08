module

public import MinorDecomp.Nest.Lemma108SplitBC
public import MinorDecomp.Nest.Lemma108SplitCost
public import MinorDecomp.Nest.Lemma108SplitW
public import MinorDecomp.Nest.Lemma108Build
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# `splitEntry`: the split step of the program of Lemma 10.8

The split runs its three phases one after the other, each in the free words after the last:

* phase A (`l108SplitA`) draws the rectangle (S1–S4 and the picture entry of Lemma 10.7), with its
  record of six words at `hp`;
* phase B (`l108SplitB`) separates the two boundary cycles and cuts both sides (S5, S6), with its
  record of two words after phase A;
* phase C (`l108SplitC`) reads the children (the children entry of Lemma 10.7) and writes the two
  child states and the glue (S8).

The output of phase C lies above all the scratch. The split moves it down to `hp + 6`
(`l108SplitMv`) and writes the header at `hp`, where `splitEntrySpec` expects them.

The top level `l108Split` only calls phase A and then `l108SplitBC` (phases B and C with the move,
`Lemma108SplitBC.lean`). So each proof sees few facts.

The time and memory are `l108TSplit c (p, B, x) s = 10⁶ P³ (s + 1)` with `P = x² + 2B + c(p, x) + 1`
(`Lemma108SplitCost.lean`). This is linear in `s` at fixed `p, B, x`, as Lemma 10.8 asks.

* `l108Split_meets`: the program meets `splitEntrySpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The number `P = x² + 2B + c(p, x) + 1` that bounds the numbers of the split that depend only on
`p, B, x`. -/
def l108SplitP (c : ℕ × ℕ → ℕ) (a : ℕ × ℕ × ℕ) : ℕ :=
  a.2.2 * a.2.2 + 2 * a.2.1 + c (a.1, a.2.2) + 1

/-- The factor `10⁶ P³` of the time and memory of the split. -/
def l108SplitK (c : ℕ × ℕ → ℕ) (a : ℕ × ℕ × ℕ) : ℕ :=
  10 ^ 6 * (l108SplitP c a * (l108SplitP c a * l108SplitP c a))

/-- **The time and memory of the split**: `10⁶ P³ (s + 1)`. -/
def l108TSplit (c : ℕ × ℕ → ℕ) (a : ℕ × ℕ × ℕ) (s : ℕ) : ℕ :=
  l108SplitK c a * (s + 1)

/-- The factor is computable when `c` is. -/
theorem l108SplitK_computable {c : ℕ × ℕ → ℕ} (hc : Computable c) : Computable (l108SplitK c) := by
  have hx : Computable (fun a : ℕ × ℕ × ℕ => a.2.2) := Computable.snd.comp Computable.snd
  have hB : Computable (fun a : ℕ × ℕ × ℕ => a.2.1) := Computable.fst.comp Computable.snd
  have hcx : Computable (fun a : ℕ × ℕ × ℕ => c (a.1, a.2.2)) :=
    hc.comp (Computable.pair Computable.fst hx)
  have hP : Computable (l108SplitP c) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hx hx)
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) hB)) hcx)
      (Computable.const 1)
  exact Primrec.nat_mul.to_comp.comp (Computable.const (10 ^ 6))
    (Primrec.nat_mul.to_comp.comp hP (Primrec.nat_mul.to_comp.comp hP hP))

/-- **The time and memory of the split are linear in the size.** -/
theorem l108TSplit_linear {c : ℕ × ℕ → ℕ} (hc : Computable c) : LinearCost (l108TSplit c) :=
  ⟨l108SplitK c, l108SplitK_computable hc, fun _ _ => le_rfl⟩

/-- **The split step of Lemma 10.8**: phase A (`l108SplitA`), then phases B and C with the end
(`l108SplitBC`). -/
wram_def l108Split (aP bcP : ℕ) (p, B, t, x, stP, sl, txP, tl, hp) {
  vA := aP(p, B, t, x, stP, txP, hp, hp + 6)
  v := bcP(p, B, t, x, stP, hp, vA)
  return v
}

/-- Credits and free words give fewer free words: the rest is thrown away. -/
theorem l108_credit_free_le {c : ℤ} {v n m : ℕ} (hc : 0 ≤ c) (h : m ≤ n) :
    $ c * Assn.free v n ≤ Assn.free v m * Assn.gc := by
  rw [l108_free_take (v := v) m h,
    show $ c * (Assn.free v m * Assn.free (v + m) (n - m)) =
      Assn.free v m * ($ c * Assn.free (v + m) (n - m)) by ac_rfl]
  exact Assn.mul_le_mul_gc ((Assn.noDebt_credits hc).mul (Assn.noDebt_free _ _))

set_option maxHeartbeats 2000000 in
/-- **`l108Split` meets `splitEntrySpec`** for `m = lemma108M D`, the state format `l108State`, the
glue format `l108GlueRep` and the time and memory `l108TSplit c`. -/
theorem l108Split_meets {w : ℕ} {prog : Program} {f aP bcP : ℕ} {D : ℕ → ℕ}
    {c : ℕ × ℕ → ℕ} (hw : 6 < 2 ^ w)
    (hproc : prog.procs[f]? = some (l108Split aP bcP))
    (hA : Meets w prog aP ((l108SplitASpec w D c).withCost fun A _ => A.cost c))
    (hBC : Meets w prog bcP ((l108SplitBCSpec w D c).withCost fun A _ => A.cost)) :
    Meets w prog f (splitEntrySpec w (lemma108M D) (l108TSplit c) l108State.rep l108GlueRep) := by
  sep_enter ⟨p, B, t, x, S, cyl, Q, stEnc, rem⟩ with hp5 hB2 hx2 hMx ht hS hKp hnoB hwit hrep
    hst htx hfit
  subst ht
  obtain ⟨hQ, hcrook, hlen, hu4, hxu, h6u, π, hπ0, hpairs, hcot⟩ := hwit
  obtain ⟨ht1, hnoB⟩ := hnoB
  have hM128 : 128 ≤ lemma108M D p B := le_trans (le_max_left _ _) (lemma108M_ge D hp5)
  obtain ⟨I, hIS, hIcyl, hIQ⟩ : ∃ I : SplitInput p B x (lemma108M D p B),
      I.S = S ∧ HEq I.cyl cyl ∧ I.Q = Q :=
    ⟨⟨hp5, hB2, hx2, hM128, lemma108M_div32 D p B, hMx, S, hS, hKp, cyl, hnoB, Q, π, hQ, hcrook,
      hlen, hπ0, hpairs, hcot⟩, rfl, HEq.rfl, rfl⟩
  subst hIS
  obtain rfl := eq_of_heq hIcyl
  subst hIQ
  clear hQ hcrook hlen hu4 hxu h6u hπ0 hpairs hcot hnoB hS hKp ht1 hIcyl
  obtain rfl : stEnc = encodeBankedCylinder I.cyl := hrep
  obtain ⟨P, hP⟩ : ∃ P, P = x * x + 2 * B + c (p, x) + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N,
      N = I.S.graph.n + I.S.graph.m + (encodeBankedCylinder I.cyl).length + 1 := ⟨_, rfl⟩
  have hTe : l108TSplit c (p, B, x) (I.S.size + (encodeBankedCylinder I.cyl).length) =
      1000000 * (P * (P * (P * N))) := by
    subst hP hN; simp only [l108TSplit, l108SplitK, l108SplitP, Society.size, Graph.size]; ring
  generalize hT : l108TSplit c (p, B, x) (I.S.size + (encodeBankedCylinder I.cyl).length) = T
    at hfit ⊢
  have hQe : I.Q.encode.length ≤ 5 * N := by have := I.Q_encode_le; wr_omega
  have htP : lemma108M D p B * x ≤ P := by
    have := Nat.mul_le_mul_right x hMx; wr_omega
  have huP : lemma108M D p B * x / 32 ≤ P := le_trans (Nat.div_le_self _ _) htP
  have hrP : max (D p) p * x ≤ P := by
    have : max (D p) p ≤ lemma108M D p B := by unfold lemma108M; wr_omega
    have := Nat.mul_le_mul_right x this; wr_omega
  have hxP : x ≤ P := by have := Nat.le_mul_self x; wr_omega
  have hcP : c (p, x) ≤ P := by wr_omega
  have hBP : 2 * B ≤ P := by wr_omega
  have hP1 : 1 ≤ P := by wr_omega
  have hN1 : 1 ≤ N := by wr_omega
  have hnN : I.S.graph.n ≤ N := by wr_omega
  have hmN : I.S.graph.m ≤ N := by wr_omega
  have hS0 : (encodeBankedCylinder I.cyl).length ≤ N := by wr_omega
  obtain ⟨hc1, hc2, hc3⟩ := l108_chain (N := N) hP1
  have hc0 : P ≤ P * N := Nat.le_mul_of_pos_right _ hN1
  have hNA := l108_needA_le hS0 hQe huP hrP htP hcP hP1 hN1
  have hCA := l108_costA_le hS0 hQe huP hrP htP hxP hcP hP1 hN1
  have hTv : T = 1000000 * (P * (P * (P * N))) := by rw [← hT, hTe]
  have hNAe : (⟨p, B, x, I, T + rem - 6⟩ : L108SplitAArg D).need c ≤ 140 * (P * (P * N)) := hNA
  have hCAe : (⟨p, B, x, I, T + rem - 6⟩ : L108SplitAArg D).cost c ≤ 12000 * (P * (P * N)) :=
    hCA
  have hTge : 1000000 * (P * (P * (P * N))) ≤ T := by wr_omega
  clear hNA hCA hTv hTe hP hN huP
  sep_apply (l108_free_take (v := hp) 6 (n := T + rem) (by wr_omega))
  sep_step from (⟨p, B, x, I, T + rem - 6⟩ : L108SplitAArg D)
  generalize hNAv : (⟨p, B, x, I, T + rem - 6⟩ : L108SplitAArg D).need c = NA at hNAe h_3 ⊢
  generalize hCAv : (⟨p, B, x, I, T + rem - 6⟩ : L108SplitAArg D).cost c = CA at hCAe ⊢
  clear hNAv hCAv
  have hE : pc.in107.enc.length ≤ 60 * (P * N) := by
    have h1 := L108In107Idx.words_le_room pc.in107Idx
    have h2 : pc.in107Idx.room ≤ l108RoomB (encodeBankedCylinder I.cyl).length I.Q.encode.length
        (max (D p) p * x) (lemma108M D p B * x) := pc.room_le
    have h3 := l108_roomB_le hS0 hQe hrP htP hP1 hN1
    rw [pc.in107Idx_words] at h1
    wr_omega
  have hW : (BandSphereData.words d).length ≤ 140 * (P * (P * N)) := by wr_omega
  generalize hRA : T + rem - 6 - NA = RA
  have hbd : (⟨p, B, x, I, pc, d, RA, P, N⟩ : L108SplitBCArg D).Bounds c :=
    ⟨hcP, hBP, hxP, htP, hP1, hnN, hmN, hS0, hN1, hE, hW⟩
  have hY : (⟨p, B, x, I, pc, d, RA, P, N⟩ : L108SplitBCArg D).need =
      2000 * (P * (P * (P * N))) := rfl
  have hcost : (⟨p, B, x, I, pc, d, RA, P, N⟩ : L108SplitBCArg D).cost =
      500000 * (P * (P * (P * N))) := rfl
  have hNR : (⟨p, B, x, I, pc, d, RA, P, N⟩ : L108SplitBCArg D).need ≤ RA := by wr_omega
  have hvw : vA + RA < 2 ^ w := by wr_omega
  have hhit := I.hit_matching
  have ht2 : 2 ≤ lemma108M D p B * x := I.l108_two_le_t
  have hx1 : 1 ≤ x := I.x_pos
  clear hproc hA hE hW hQe hrP hnN hmN hS0 hcP hBP hxP hP1 htP hp5 hB2 hx2 hMx hM128 htx
  sep_step from (⟨p, B, x, I, pc, d, RA, P, N⟩ : L108SplitBCArg D)
    with hLv hvv hr1 hr2 hg
  clear hNR hbd
  have hvT : v ≤ hp + l108TSplit c (p, B, x) (I.S.size + (encodeBankedCylinder I.cyl).length) := by
    rw [hT]; wr_omega
  have hft : rem ≤ RA - (⟨p, B, x, I, pc, d, RA, P, N⟩ : L108SplitBCArg D).need := by wr_omega
  refine SE.ret (v := v) (EvalsTo.reg _) rfl rfl ?_
  sep_exists stPtr, txPtr, hp, st1Enc, st2Enc, glueEnc, ht2, hx1, I.π, out
  have hsz : (Expr.reg 10).size ≤ 2 := by simp [Expr.size]
  exact l108_credit_free_le (by wr_omega) hft

end

end MinorDecomp

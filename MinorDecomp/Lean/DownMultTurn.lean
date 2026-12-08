module

public import MinorDecomp.Lean.DownMultRound
import MinorDecomp.Wram.FastArithHook

/-!
# The turn of one node in Lemma 9.4 as a program

The fix of Lemma 9.4 (`lem:algdownwlsemiconmult`) at an internal node `t` runs `2k + 1` rounds
(`muRound`). Before the first round, every vertex set that two hyperedges of `t` below its parent
share has at most `adhsize ≤ 2k` vertices. Each round with `deg(t) > 3` at its end lowers this
bound by one (`ChainExact.round_below`). So after `2k + 1` rounds, either `t` has degree `3`, or
the hyperedges of `t` below its parent have distinct vertex sets, and in both cases the
multiplicity of the torso of `t` is at most `3` (`multOf_le_three`).

The turn carves the buffers of the rounds from the tank once (`muBuf_carve`), with the degree `d`
and the torso size `s` of `t` at the start of the turn. The degree and the torso size of `t` only
drop along the turn, so the buffers stay large enough.

The paper runs `2k + 2` rounds; `2k + 1` suffice, since a shared vertex set of a hyperedge below
the parent has at most `adhsize ≤ 2k` vertices, so the bound starts at `2k + 1`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState

variable {G : HGraph ℕ ℕ}

/-! ## The buffers of a turn -/

/-- The words of the buffers of a turn. -/
def muBufW (s d : ℕ) : ℕ := 2 * d + 6 * s + 3

/-- The buffers of a turn, one after the other from `b`. -/
def muBufAt (b s d : ℕ) : MuBuf :=
  ⟨b, b + d, b + d + 2 * s, b + d + 2 * s + s, b + d + 2 * s + s + d,
    b + d + 2 * s + s + d + (s + 1), b + d + 2 * s + s + d + (s + 1) + (s + 1), s, d⟩

/-- The buffers of a turn, cut from the tank. -/
lemma muBuf_carve (b s d R0 : ℕ) :
    Assn.tank b (muBufW s d + R0) ≤
      (muBufAt b s d).assn * Assn.tank (b + muBufW s d) R0 * Assn.gc := by
  have hW : muBufW s d = d + (2 * s + (s + (d + ((s + 1) + ((s + 1) + (s + 1)))))) := by
    unfold muBufW; wr_omega
  have hf : Assn.free b (muBufW s d) =
      Assn.free b d * Assn.free (b + d) (2 * s) * Assn.free (b + d + 2 * s) s *
      Assn.free (b + d + 2 * s + s) d * Assn.free (b + d + 2 * s + s + d) (s + 1) *
      Assn.free (b + d + 2 * s + s + d + (s + 1)) (s + 1) *
      Assn.free (b + d + 2 * s + s + d + (s + 1) + (s + 1)) (s + 1) := by
    rw [hW]
    simp only [Assn.free_add', mul_assoc]
  have hb : Assn.free b (muBufW s d) ≤ (muBufAt b s d).assn := by
    rw [hf, MuBuf.assn_eq]
    simp only [muBufAt]
    gcongr <;> exact Assn.free_le_block _ _
  calc Assn.tank b (muBufW s d + R0)
      = Assn.free b (muBufW s d) * Assn.tank (b + muBufW s d) R0 *
          $ ((muBufW s d : ℕ) : ℤ) := by
        rw [Assn.tank, Assn.free_add', Assn.tank, Nat.cast_add, Assn.credits_add]
        ac_rfl
    _ ≤ (muBufAt b s d).assn * Assn.tank (b + muBufW s d) R0 * Assn.gc := by
        gcongr
        exact Assn.credits_le_gc (by positivity)

/-- The buffers of a turn are garbage at its end. -/
lemma MuBuf.assn_le_gc (bf : MuBuf) : bf.assn ≤ Assn.gc := by
  rw [MuBuf.assn_eq]
  refine Assn.NoDebt.le_gc ?_
  exact (((((((Assn.noDebt_block _ _).mul (Assn.noDebt_block _ _)).mul
    (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _)).mul
    (Assn.noDebt_block _ _)).mul (Assn.noDebt_block _ _))

/-- The word bounds of the buffers of a turn. -/
lemma muBufAt_ok {w b s d : ℕ} (h : b + muBufW s d < 2 ^ w) : MuBuf.Ok w (muBufAt b s d) := by
  unfold muBufW at h
  unfold MuBuf.Ok muBufAt
  dsimp only
  wr_omega

/-! ## The facts of a turn -/

/-- A larger bound on the shared vertex sets also holds. -/
lemma MuBelow.mono {S : SBDState} {t m m' : ℕ} (h : MuBelow S t m) (hm : m ≤ m') :
    MuBelow S t m' :=
  fun e₁ h₁ e₂ h₂ hne heq => lt_of_lt_of_le (h e₁ h₁ e₂ h₂ hne heq) hm

/-- A node whose torso has multiplicity at most `3` can be added to the nodes done. -/
lemma MuGlob.addDone {k N0 : ℕ} {Done : ℕ → Prop} {S : SBDState} {t : ℕ}
    (hG : MuGlob G k N0 Done S)
    (ht : t < S.capN → S.nActive.getD t 0 = 1 → S.nIsLeaf.getD t 0 = 0 → multOf G S t ≤ 3) :
    MuGlob G k N0 (fun x => Done x ∨ x = t) S :=
  { hG with
    mult := fun x hx hxa hxl hxd => by
      rcases hxd with (hd | rfl) | hN
      · exact hG.mult x hx hxa hxl (Or.inl hd)
      · exact ht hx hxa hxl
      · exact hG.mult x hx hxa hxl (Or.inr hN) }

/-- The room used by the splits of a turn adds up along the rounds. -/
lemma mu_res_add {U X d0 d1 d2 : ℕ} (h1 : d1 ≤ d0) (h2 : d2 ≤ d1) :
    U + (d0 - d1) * X + (d1 - d2) * X = U + (d0 - d2) * X := by
  rw [Nat.add_assoc, ← Nat.add_mul, show d0 - d1 + (d1 - d2) = d0 - d2 by wr_omega]

/-- The room of the splits left for a round. -/
lemma mu_room_le {U M X d0 d1 : ℕ} (hU : U + (d0 - 3) * X ≤ M) (h3 : 3 ≤ d1) (h1 : d1 ≤ d0) :
    U + (d0 - d1) * X + (d1 - 3) * X ≤ M := by
  rw [Nat.add_assoc, ← Nat.add_mul, show d0 - d1 + (d1 - 3) = d0 - 3 by wr_omega]
  exact hU

/-! ## The program -/

/-- The turn of `t`: carve the buffers, then `kk + 1` rounds. -/
wram_def muTurn (roundP : ℕ)
    (sbdDescP, t, kk, hpP, cP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P) {
  nDegP := mem[sbdDescP + 5]
  nSizeP := mem[sbdDescP + 6]
  d := mem[nDegP + t]
  s := mem[nSizeP + t]
  s1 := s + 1
  aP := mem[hpP]
  pP := aP + d
  vbP := pP + 2 * s
  cbP := vbP + s
  sbP := cbP + d
  chP := sbP + s1
  lastP := chP + s1
  wd := 2 * d + 6 * s + 3
  mem[hpP] := aP + wd
  r := 0
  z := 0
  while r < kk + 1 {
    z := roundP(sbdDescP, t, s, d, hpP, aP, pP, vbP, cbP, sbP, chP, lastP, cP, vOutP, bdOutP,
      gBdOutP, tcP, moP, ohP, o2P, om2P)
    r := r + 1
  }
  return 0
}

/-- The tank words of a turn: the buffers, and `2s + 1` for each of the `2k + 1` rounds. -/
def muTk (k s d : ℕ) : ℕ := muBufW s d + (2 * k + 1) * (2 * s + 1)

/-- The steps of the rounds `r, …, 2k` of a turn. -/
def muRest (k r s d : ℕ) : ℕ := (2 * k + 1 - r) * (muRd s d + 40)

lemma muRest_succ {k r s d : ℕ} (hr : r < 2 * k + 1) :
    muRest k r s d = muRest k (r + 1) s d + (muRd s d + 40) := by
  unfold muRest
  rw [show 2 * k + 1 - r = (2 * k + 1 - (r + 1)) + 1 by wr_omega, Nat.succ_mul]

/-- The steps of a turn: `2k + 1` rounds and the credits of the splits. -/
def muTn (k K s d : ℕ) : ℕ := muCr K d + muRest k 0 s d + 120

/-- The input of a turn: the facts `MuGlob` with their parameters, the start `S₀` with the room
`M` and the room `U` used so far, the store `S`, the node `t`, the scratch areas of the splits,
and the tank at `b` of `R` words with its pointer at `hp`. -/
structure MuTnIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  N0 : ℕ
  Done : ℕ → Prop
  S0 : SBDState
  M : ℕ
  U : ℕ
  S : SBDState
  t : ℕ
  sc : MuScr
  hp : ℕ
  b : ℕ
  R : ℕ

/-- **The turn of `t`.** It keeps `MuGlob` and adds `t` to the nodes done. -/
def muTnSpec (w : ℕ) : Spec MuTnIn where
  pre := fun x args =>
    ⌜args = [x.L.descP, x.t, 2 * x.k, x.hp, x.sc.cP, x.sc.vOutP, x.sc.bdOutP, x.sc.gBdOutP,
        x.sc.tcP, x.sc.moP, x.sc.ohP, x.sc.o2P, x.sc.om2P] ∧
      MuGlob x.G x.k x.N0 x.Done x.S ∧ ¬ x.Done x.t ∧ x.t < x.N0 ∧ x.N0 ≤ x.S.nodeNext ∧
      x.t < x.S.capN ∧ x.S.nActive.getD x.t 0 = 1 ∧ x.S.nIsLeaf.getD x.t 0 = 0 ∧
      DwCaps w x.S0 x.M ∧ DwRes x.L w x.S0 x.U x.S ∧ x.S.capN = x.S0.capN ∧
      x.U + (x.S.nDeg.getD x.t 0 - 3) * (3 * x.sc.K + 4) ≤ x.M ∧ x.S.nSize.getD x.t 0 ≤ x.M ∧
      4 * x.k ≤ x.sc.K ∧ MuScr.Ok w x.sc ∧
      muTk x.k (x.S.nSize.getD x.t 0) (x.S.nDeg.getD x.t 0) ≤ x.R ∧ x.b + x.R < 2 ^ w⌝ *
    sbdAssn x.L x.S * x.sc.assn * (x.hp ↦ x.b) * Assn.tank x.b x.R
  post := fun x args _ => ⨆ (S' : SBDState) (b' : ℕ) (R' : ℕ),
    ⌜args = [x.L.descP, x.t, 2 * x.k, x.hp, x.sc.cP, x.sc.vOutP, x.sc.bdOutP, x.sc.gBdOutP,
        x.sc.tcP, x.sc.moP, x.sc.ohP, x.sc.o2P, x.sc.om2P] ∧
      MuGlob x.G x.k x.N0 (fun y => x.Done y ∨ y = x.t) S' ∧ MuKeep x.N0 x.t x.S S' ∧
      DwRes x.L w x.S0 (x.U + (x.S.nDeg.getD x.t 0 - 3) * (3 * x.sc.K + 4)) S' ∧
      S'.capN = x.S0.capN ∧
      x.R ≤ R' + muTk x.k (x.S.nSize.getD x.t 0) (x.S.nDeg.getD x.t 0) ∧ b' + R' < 2 ^ w⌝ *
    sbdAssn x.L S' * x.sc.assn * (x.hp ↦ b') * Assn.tank b' R'

/-- The state of a turn after `r` rounds, with the store `S'` and the tank at `b'` of `R'`
words. -/
structure MuTurnInv (w : ℕ) (x : MuTnIn) (r : ℕ) (S' : SBDState) (b' R' : ℕ) : Prop where
  r_le : r ≤ 2 * x.k + 1
  glob : MuGlob x.G x.k x.N0 x.Done S'
  keep : MuKeep x.N0 x.t x.S S'
  res : DwRes x.L w x.S0
    (x.U + (x.S.nDeg.getD x.t 0 - S'.nDeg.getD x.t 0) * (3 * x.sc.K + 4)) S'
  capN : S'.capN = x.S0.capN
  deg : S'.nDeg.getD x.t 0 ≤ x.S.nDeg.getD x.t 0
  deg3 : 3 ≤ S'.nDeg.getD x.t 0
  size : S'.nSize.getD x.t 0 ≤ x.S.nSize.getD x.t 0
  below : S'.nDeg.getD x.t 0 ≤ 3 ∨ MuBelow S' x.t (2 * x.k + 1 - r)
  tank : x.R - muBufW (x.S.nSize.getD x.t 0) (x.S.nDeg.getD x.t 0) ≤
    R' + r * (2 * x.S.nSize.getD x.t 0 + 1)
  tank_w : b' + R' < 2 ^ w

set_option maxHeartbeats 4000000 in
theorem muTurn_meets {w : ℕ} {p : Program} {f roundP : ℕ}
    (hp : p.procs[f]? = some (muTurn roundP))
    (hround : Meets w p roundP ((muRdSpec w).withCost fun x _ =>
      muRd x.bf.s x.bf.d + muCr x.sc.K (x.S.nDeg.getD x.t 0))) :
    Meets w p f ((muTnSpec w).withCost fun x _ =>
      muTn x.k x.sc.K (x.S.nSize.getD x.t 0) (x.S.nDeg.getD x.t 0)) := by
  sep_enter ⟨G, L, k, N0, Done, S0, M, U, S, t, sc, hpP, b, R⟩ with
    hG hDt htN hN htc hta htl hcap hR hcN hU hsz hK hsc hTk hbR
  have hV : S.Valid G := hG.va.1
  have hAd := hR.addrs
  have hD := hAd.descP
  have h3 := three_le_nDeg hV htc hta htl
  have hdl : t < S.nDeg.length := by rw [hV.len_nDeg]; exact htc
  have hsl : t < S.nSize.length := by rw [hV.len_nSize]; exact htc
  have hdg : S.nDeg[t]'hdl = S.nDeg.getD t 0 := (List.getD_eq_getElem _ _ _).symm
  have hsg : S.nSize[t]'hsl = S.nSize.getD t 0 := (List.getD_eq_getElem _ _ _).symm
  wr_set d0 := S.nDeg.getD t 0 with hd0
  wr_set s0 := S.nSize.getD t 0 with hs0
  have hW : muBufW s0 d0 = 2 * d0 + 6 * s0 + 3 := rfl
  have hTk' : muTk k s0 d0 = muBufW s0 d0 + (2 * k + 1) * (2 * s0 + 1) := rfl
  have hbW : b + muBufW s0 d0 < 2 ^ w := by
    have := Nat.le_add_right (muBufW s0 d0) ((2 * k + 1) * (2 * s0 + 1)); wr_omega
  have hbf := muBufAt_ok hbW
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step; sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdNodeAssn_unfold L S)
  sep_step; rw [hdg] at *; subst d
  sep_step; rw [hsg] at *; subst s
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step
  have hcarve : Assn.tank b R ≤ (muBufAt b s0 d0).assn *
      Assn.tank (b + muBufW s0 d0) (R - muBufW s0 d0) * Assn.gc := by
    have := muBuf_carve b s0 d0 (R - muBufW s0 d0)
    rwa [show muBufW s0 d0 + (R - muBufW s0 d0) = R by wr_omega] at this
  sep_apply hcarve
  sep_step; sep_step
  subst vbP sbP chP lastP wd
  rw [show b + (2 * d0 + 6 * s0 + 3) = b + muBufW s0 d0 from rfl]
  have hadh := hG.adh hV
  have hkw : 2 * k + 1 < 2 ^ w := by
    obtain ⟨-, h2, -⟩ := hsc
    wr_omega
  have hc0 : muTn k sc.K s0 d0 = muCr sc.K d0 + muRest k 0 s0 d0 + 120 := rfl
  have hc1 : muCr sc.K (S.nDeg.getD t 0) = muCr sc.K d0 := rfl
  have hinit : MuTurnInv w ⟨G, L, k, N0, Done, S0, M, U, S, t, sc, hpP, b, R⟩ 0 S
      (b + muBufW s0 d0) (R - muBufW s0 d0) :=
    { r_le := Nat.zero_le _
      glob := hG
      keep := MuKeep.refl _ _ _
      res := by
        show DwRes L w S0 (U + (d0 - d0) * (3 * sc.K + 4)) S
        rw [Nat.sub_self, zero_mul, add_zero]; exact hR
      capN := hcN
      deg := le_rfl
      deg3 := h3
      size := le_rfl
      below := by
        have hadh' : hG.va.1.toSBD.adhSize ≤ 2 * k := hG.adh _
        exact Or.inr ((muBelow_adhSize hG.va htc hta htl).mono (by show _ ≤ 2 * k + 1 - 0; wr_omega))
      tank := by
        show R - muBufW s0 d0 ≤ R - muBufW s0 d0 + 0 * (2 * s0 + 1)
        wr_omega
      tank_w := by wr_omega }
  sep_while (fun (q : ℕ × SBDState × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, t, 2 * k, hpP, sc.cP, sc.vOutP, sc.bdOutP, sc.gBdOutP, sc.tcP, sc.moP, sc.ohP,
        sc.o2P, sc.om2P, L.nDegP, L.nSizeP, d0, s0, s0 + 1, b, b + d0, b + d0 + 2 * s0,
        b + d0 + 2 * s0 + s0, b + d0 + 2 * s0 + s0 + d0, b + d0 + 2 * s0 + s0 + d0 + (s0 + 1),
        b + d0 + 2 * s0 + s0 + d0 + (s0 + 1) + (s0 + 1), 2 * d0 + 6 * s0 + 3, q.1, q.2.2.2.2],
      MuTurnInv w ⟨G, L, k, N0, Done, S0, M, U, S, t, sc, hpP, b, R⟩ q.1 q.2.1 q.2.2.1 q.2.2.2.1,
      muRest k q.1 s0 d0 + muCr sc.K (q.2.1.nDeg.getD t 0) + 20,
      [sbdAssn L q.2.1, sc.assn, hpP ↦ q.2.2.1, (muBufAt b s0 d0).assn,
        Assn.tank q.2.2.1 q.2.2.2.1]⟩ : SInv))
    (fun q => 2 * k + 1 - q.1)
    from (0, S, b + muBufW s0 d0, R - muBufW s0 d0, 0)
    with ⟨r, S', b', R', z_r⟩
  · obtain ⟨hrl, hgl, hkp, hres, hcN', hdg', hd3', hsz', hbl, htk, htw⟩ := hinv
    dsimp only at hrl hgl hkp hres hcN' hdg' hd3' hsz' hbl htk htw
    rw [← hd0] at hres hdg'
    rw [← hs0] at hsz'
    rw [← hd0, ← hs0] at htk
    have hr : r < 2 * k + 1 := by wr_omega
    have htc' : t < S'.capN := by rw [hcN', ← hcN]; exact htc
    have hta' : S'.nActive.getD t 0 = 1 := (hkp.act t htN).trans hta
    have htl' : S'.nIsLeaf.getD t 0 = 0 := (hkp.leaf t htN).trans htl
    have hN' : N0 ≤ S'.nodeNext := hN.trans hkp.next
    have hroom := mu_room_le (X := 3 * sc.K + 4) hU hd3' hdg'
    have hsz'' : S'.nSize.getD t 0 ≤ M := hsz'.trans hsz
    have hmul := Nat.mul_le_mul_right (2 * s0 + 1) (show r + 1 ≤ 2 * k + 1 by wr_omega)
    rw [Nat.succ_mul] at hmul
    have hR2 : 2 * s0 + 1 ≤ R' := by wr_omega
    have hcr := muRest_succ (s := s0) (d := d0) hr
    have hdg_buf : S'.nDeg.getD t 0 ≤ (muBufAt b s0 d0).d := hdg'
    have hsz_buf : S'.nSize.getD t 0 ≤ (muBufAt b s0 d0).s := hsz'
    have hR2_buf : 2 * (muBufAt b s0 d0).s + 1 ≤ R' := hR2
    sep_step from (⟨G, L, k, N0, Done, S0, M, U + (d0 - S'.nDeg.getD t 0) * (3 * sc.K + 4), S', t,
      sc, muBufAt b s0 d0, hpP, b', R'⟩ : MuRdIn)
    have hmr : muRd (muBufAt b s0 d0).s (muBufAt b s0 d0).d = muRd s0 d0 := rfl
    have hms : (muBufAt b s0 d0).s = s0 := rfl
    have hinv2 : MuTurnInv w ⟨G, L, k, N0, Done, S0, M, U, S, t, sc, hpP, b, R⟩ (r + 1) S'_1
        b'_1 R'_1 :=
      { r_le := by show r + 1 ≤ 2 * k + 1; wr_omega
        glob := h
        keep := hkp.trans h_1
        res := by
          show DwRes L w S0 (U + (d0 - S'_1.nDeg.getD t 0) * (3 * sc.K + 4)) S'_1
          rw [← mu_res_add hdg' h_13]; exact h_4
        capN := h_12
        deg := by show S'_1.nDeg.getD t 0 ≤ d0; wr_omega
        deg3 := h_14
        size := by show S'_1.nSize.getD t 0 ≤ s0; wr_omega
        below := by
          show S'_1.nDeg.getD t 0 ≤ 3 ∨ MuBelow S'_1 t (2 * k + 1 - (r + 1))
          rcases hbl with hb | hb
          · left; wr_omega
          · rcases h_16 with h16 | h16
            · left; exact h16
            · right; apply h16; rwa [show 2 * k + 1 - (r + 1) + 1 = 2 * k + 1 - r by wr_omega]
        tank := by
          show R - muBufW s0 d0 ≤ R'_1 + (r + 1) * (2 * s0 + 1)
          rw [Nat.succ_mul]; wr_omega
        tank_w := h_18 }
    sep_run
  · obtain ⟨hrl, hgl, hkp, hres, hcN', hdg', hd3', hsz', hbl, htk, htw⟩ := hinv
    dsimp only at hrl hgl hkp hres hcN' hdg' hd3' hsz' hbl htk htw
    rw [← hd0] at hres hdg'
    rw [← hs0] at hsz'
    rw [← hd0, ← hs0] at htk
    have hr : r = 2 * k + 1 := by wr_omega
    subst hr
    have htc' : t < S'.capN := by rw [hcN', ← hcN]; exact htc
    have hta' : S'.nActive.getD t 0 = 1 := (hkp.act t htN).trans hta
    have htl' : S'.nIsLeaf.getD t 0 = 0 := (hkp.leaf t htN).trans htl
    have hmult : multOf G S' t ≤ 3 := by
      refine multOf_le_three hgl.va htc' hta' htl' (hbl.imp id fun hb => ?_)
      rw [Nat.sub_self] at hb
      exact hb.zero
    have hglob := hgl.addDone (t := t) fun _ _ _ => hmult
    have hres' : DwRes L w S0 (U + (d0 - 3) * (3 * sc.K + 4)) S' :=
      hres.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by wr_omega)) _)
    have htk' : R ≤ R' + muTk k s0 d0 := by rw [hTk']; wr_omega
    sep_apply (MuBuf.assn_le_gc (muBufAt b s0 d0))
    sep_run

end MinorDecomp

module

public import MinorDecomp.Lean.Thm12Mid
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: the rate `RT(k)` of the step `𝒜`

The paper asks for an algorithm `𝒜` that runs in time `RT(k) (‖G‖ + ‖T‖)`. Here `𝒜` is `thImp`,
which computes the sizes (`thPar`) and runs `thMid`. Each size, each work area and each time
bound is a number that depends only on `k` (and on the four constants of Main Lemmas 4.4, 4.5,
4.7, 4.8) times `n + m + K + 1`, plus a multiple of `‖T‖`. This file adds these numbers up:
`ThPar.uCost` is the time rate and `ThPar.uArea` the area rate. Since `n + m + K + 1 ≤ ‖G‖ + ‖T‖`,
the rate `thRT c44 c45 c47 c48 k` bounds the time, the work area and the output of `𝒜`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

open MinorDecomp.SBDState

namespace MinorDecomp

/-- `n + m + K + 1 ≤ ‖G‖ + ‖T‖`. -/
lemma nk_le_impSize (G : Graph) (T : TreeDecomp) : G.n + G.m + T.k + 1 ≤ impSize G T := by
  have := td_encode_length T
  unfold impSize Graph.size
  wr_omega

/-- The work area of `thLoadT` is at most `3 ‖T‖`. -/
lemma thLoadZ_le (T : TreeDecomp) : thLoadZ T ≤ 3 * T.encode.length := by
  have := td_encode_length T
  unfold thLoadZ
  wr_omega

namespace ThPar

variable (x : ThPar)

/-- The time rate `τ` of one torso of Main Lemma 4.9, per half-edge. -/
def uTorso : ℕ := thTorsoCost x.k x.Q (ml49Qc (x.s47 + x.k) x.k) 1

/-- **The time rate of `𝒜`.** It reads only `k` and the four constants. -/
def uCost : ℕ :=
  6 * thMr x.k + 4200 * x.k + 3 * x.eS + 110 * x.uC + 1740 * x.uroom + 3 * x.uRst +
    3 * x.uTorso * x.uC + x.c48 * (3 * (x.k + 3) + x.uTT) + 161 * x.uR48 + thParCost x + 30000

/-- **The area rate of `𝒜`.** It reads only `k` and the four constants. -/
def uArea : ℕ :=
  3 * x.uR48 + 50 * x.uC + 7 * x.uroom + 17 * thMr x.k + 20 * x.k + 3 * x.uRst + x.uTT + 200

end ThPar

set_option maxHeartbeats 2000000 in
/-- **The time of `thMid` and `thPar`** is at most `uCost (n + m + K + 1) + 435 ‖T‖`. -/
theorem mid_cost_le {c44 c45 c47 c48 : ℕ} {G : Graph} {T : TreeDecomp} {P : ThPar}
    (hG : G.IsValid) (h44 : P.c44 = c44) (h45 : P.c45 = c45) (h47 : P.c47 = c47)
    (h48 : P.c48 = c48) (hPn : P.n = G.n) (hPm : P.m = G.m) (hPK : P.K = T.k) :
    thMidCost c44 c45 c47 c48 ⟨G, T, P⟩ + thParCost P + 300 ≤
      P.uCost * P.NK + 435 * T.encode.length := by
  subst h44 h45 h47 h48
  have hNK : P.NK = G.n + G.m + T.k + 1 := by unfold ThPar.NK; rw [hPn, hPm, hPK]
  have hn2 := stripN_le G
  have hsm : (stripG G 0).m = G.m := stripG_m hG
  have hsn : (stripG G 0).n = stripN G := stripG_n
  have hK : (stripT G T).k = T.k := stripT_k
  have hst := start_cliqBags_stripT_le G T T.k
  have hE := td_encode_length T
  have hcard := card_strip G hG
  have hs := size_strip_le G P hG hPn hPm
  obtain ⟨b44, b45, b47⟩ := thB_le G P hG hPn hPm
  unfold thB44 at b44
  unfold thB45 at b45
  unfold thB47 at b47
  have dw := dwTotal_le_thMc P.k (HGraph.ofGraphNat (stripG G 0))
  have mu := muTotal_le_thMr P.k (HGraph.ofGraphNat (stripG G 0))
  have hMc := thMc_le P.k
  have hcNK : (HGraph.ofGraphNat (stripG G 0)).edges.card ≤ P.NK := by rw [hcard, hNK]; wr_omega
  have dw' : dwTotal P.k (HGraph.ofGraphNat (stripG G 0)) ≤ thMr P.k * P.NK :=
    dw.trans (Nat.mul_le_mul hMc hcNK)
  have mu' : muTotal P.k (4 * P.k) (HGraph.ofGraphNat (stripG G 0)) ≤ thMr P.k * P.NK :=
    mu.trans (Nat.mul_le_mul_left _ hcNK)
  have hC := P.C_le
  have hroom := P.room_le
  have hRst := P.Rst_le
  have hTT := P.TT_le
  have hR48 := P.R48_le
  have hM := P.M_le
  have hN3 := P.N3_le_NK
  have h1 := P.one_le_NK
  have hsp : sbdSpace P.C P.C P.C P.C P.C P.C P.C = 45 + 39 * P.C := by
    unfold sbdSpace hgSpace; wr_omega
  have hτ : thTorsoCost P.k (ml49Qa (ml47S P.c47 P.k + P.k) P.k)
      (ml49Qc (ml47S P.c47 P.k + P.k) P.k) 1 = P.uTorso := by
    unfold ThPar.uTorso ThPar.Q; rw [P.s47_eq]
  have p1 : P.uTorso * (3 * P.C) ≤ 3 * P.uTorso * P.uC * P.NK :=
    calc P.uTorso * (3 * P.C) ≤ P.uTorso * (3 * (P.uC * P.NK)) :=
          Nat.mul_le_mul_left _ (by wr_omega)
      _ = 3 * P.uTorso * P.uC * P.NK := by ring
  have p2 : P.c48 * ((P.k + 3) * ((HGraph.ofGraphNat (stripG G 0)).size + 1) + P.TT) ≤
      P.c48 * (3 * (P.k + 3) + P.uTT) * P.NK := by
    have a : (P.k + 3) * ((HGraph.ofGraphNat (stripG G 0)).size + 1) ≤ (P.k + 3) * (3 * P.NK) :=
      Nat.mul_le_mul_left _ (hs.trans hN3)
    calc P.c48 * ((P.k + 3) * ((HGraph.ofGraphNat (stripG G 0)).size + 1) + P.TT)
        ≤ P.c48 * ((P.k + 3) * (3 * P.NK) + P.uTT * P.NK) := Nat.mul_le_mul_left _ (by wr_omega)
      _ = P.c48 * (3 * (P.k + 3) + P.uTT) * P.NK := by ring
  have p3 : (4200 * P.k + 5500) * (HGraph.ofGraphNat (stripG G 0)).edges.card ≤
      4200 * (P.k * P.NK) + 5500 * P.NK :=
    calc (4200 * P.k + 5500) * (HGraph.ofGraphNat (stripG G 0)).edges.card
        ≤ (4200 * P.k + 5500) * P.NK := Nat.mul_le_mul_left _ hcNK
      _ = 4200 * (P.k * P.NK) + 5500 * P.NK := by ring
  have p4 : thParCost P ≤ thParCost P * P.NK := Nat.le_mul_of_pos_right _ h1
  have p5 : P.e44 * P.N3 + P.e45 * P.N3 + P.e47 * P.N3 ≤ 3 * (P.eS * P.NK) := by
    have h := P.eSN3_le
    have e : P.eS * P.N3 = P.e44 * P.N3 + P.e45 * P.N3 + P.e47 * P.N3 := by unfold ThPar.eS; ring
    have e2 : 3 * P.eS * P.NK = 3 * (P.eS * P.NK) := by ring
    wr_omega
  have hU : P.uCost * P.NK = 6 * (thMr P.k * P.NK) + 4200 * (P.k * P.NK) + 3 * (P.eS * P.NK) +
      110 * (P.uC * P.NK) + 1740 * (P.uroom * P.NK) + 3 * (P.uRst * P.NK) +
      3 * P.uTorso * P.uC * P.NK + P.c48 * (3 * (P.k + 3) + P.uTT) * P.NK +
      161 * (P.uR48 * P.NK) + thParCost P * P.NK + 30000 * P.NK := by
    unfold ThPar.uCost; ring
  simp only [thMidCost, thCoreCost, thStoreCost, thRestCost, thStCost, thLoadTCost,
    thStripCost, StIn.SS, StIn.N, RtIn.G, RtIn.Q, RtIn.Qc, hsp, hsm,
    hsn, hK, hτ]
  rw [hU]
  wr_omega

/-- **The work area of `thMid`** is at most `uArea (n + m + K + 1) + 3 ‖T‖`. -/
theorem mid_area_le {G : Graph} {T : TreeDecomp} {P : ThPar} (hG : G.IsValid)
    (hPn : P.n = G.n) (hPm : P.m = G.m) (hPK : P.K = T.k) :
    MidIn.Z ⟨G, T, P⟩ ≤ P.uArea * P.NK + 3 * T.encode.length := by
  have hNK : P.NK = G.n + G.m + T.k + 1 := by unfold ThPar.NK; rw [hPn, hPm, hPK]
  have hn2 := stripN_le G
  have hsm : (stripG G 0).m = G.m := stripG_m hG
  have hsn : (stripG G 0).n = stripN G := stripG_n
  have hK : (stripT G T).k = T.k := stripT_k
  have hL := thLoadZ_le T
  have hC := P.C_le
  have hroom := P.room_le
  have hRst := P.Rst_le
  have hTT := P.TT_le
  have hR48 := P.R48_le
  have hLout := P.Lout_le
  have hM := P.M_le
  have h1 := P.one_le_NK
  have hk : P.k ≤ P.k * P.NK := Nat.le_mul_of_pos_right _ h1
  have hsp : sbdSpace P.C P.C P.C P.C P.C P.C P.C = 45 + 39 * P.C := by
    unfold sbdSpace hgSpace; wr_omega
  have hEZ : elZ G.n G.m 0 = G.n + G.n + G.n + G.n + (G.m + G.m + 2) := by unfold elZ; wr_omega
  have hU : P.uArea * P.NK = 3 * (P.uR48 * P.NK) + 50 * (P.uC * P.NK) + 7 * (P.uroom * P.NK) +
      17 * (thMr P.k * P.NK) + 20 * (P.k * P.NK) + 3 * (P.uRst * P.NK) + P.uTT * P.NK +
      200 * P.NK := by
    unfold ThPar.uArea; ring
  have he : (P.uR48 + 7) * P.NK = P.uR48 * P.NK + 7 * P.NK := by ring
  simp only [MidIn.Z, CoreIn.Z, CoreIn.RtZ, StIn.Z, StIn.SS, StIn.A, StIn.N,
    thStripZ, thStripA, thIncZ, thStZ, thDwZ, hEZ, hsp, hsm, hsn, hK]
  rw [hU]
  wr_omega

/-- The sizes for `k` alone: `n`, `m` and `K` do not enter the rates. -/
def thP0 (c44 c45 c47 c48 k : ℕ) : ThPar := ⟨c44, c45, c47, c48, k, 0, 0, 0⟩

/-- **The rate `RT(k)` of the step `𝒜`.** -/
def thRT (c44 c45 c47 c48 k : ℕ) : ℕ :=
  (thP0 c44 c45 c47 c48 k).uCost + (thP0 c44 c45 c47 c48 k).uArea +
    (thP0 c44 c45 c47 c48 k).uTop + (thP0 c44 c45 c47 c48 k).uR48 + 500

end MinorDecomp

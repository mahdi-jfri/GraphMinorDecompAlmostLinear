module

public import MinorDecomp.Lean.Thm12Store
public import MinorDecomp.Lean.Thm12Rest
public import MinorDecomp.Lean.Thm12Units
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: the sizes of `thPar` meet the needs of Main Lemmas 4.2 to 4.9

The step `𝒜` runs Main Lemma 4.2 (`thStore`) on `G * I = stripG G 0` and `stripT G T`, and then
Main Lemmas 4.3 to 4.9 and 4.8 (`thRest`), with the sizes that `thPar` computes from `n`, `m`,
`K` and `k`. This file checks that these sizes are large enough: `core_stOk` gives the hypotheses
of `thStore`, and `core_rtOk` gives those of `thRest` from the store that `thStore` leaves.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

open MinorDecomp.SBDState

namespace MinorDecomp

/-- `G * I` has at most as many vertices as `G`. -/
lemma stripN_le (G : Graph) : stripN G ≤ G.n := by
  unfold stripN elPhi
  exact (List.length_filter_le _ _).trans (List.length_range).le

/-- **The hypotheses of `thStore`.** -/
theorem core_stOk {w : ℕ} {G : Graph} {T : TreeDecomp} {k : ℕ} (P : ThPar)
    (hG : G.IsSimple) (hk : 1 ≤ k) (hT : T.IsTreeDecomposition G)
    (hU : T.IsUnbreakable G (2 * k) k)
    (hadh : ∀ s t : Fin T.k, T.tree.Adj s t → (T.bag s ∩ T.bag t).card ≤ 2 * k)
    (hm : 1 ≤ G.m) (hPk : P.k = k) (hPn : P.n = G.n) (hPm : P.m = G.m) (hPK : P.K = T.k)
    (hw : 3 * P.C + 3 < 2 ^ w) :
    (⟨stripG G 0, stripT G T, k, P.C, P.room⟩ : StIn).Ok w := by
  have h2 := two_le_stripN hG hm
  have hn2 := stripN_le G
  have hsm : (stripG G 0).m = G.m := stripG_m hG.1
  have hsn : (stripG G 0).n = stripN G := stripG_n
  have hK : (stripT G T).k = T.k := stripT_k
  have hbr : buildRoom (stripN G + G.m) T.k (2 * k) ≤ P.room := by
    unfold buildRoom ThPar.room ThPar.N3 ThPar.N
    rw [hPK, hPk, hPn, hPm, show T.k * (2 * k + 1) = T.k * (k + k + 1) by ring]
    wr_omega
  have hroom : T.k + (stripN G + G.m) + 3 ≤ P.room := by
    have : T.k ≤ T.k * (k + k + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
    unfold ThPar.room ThPar.N3 ThPar.N
    rw [hPK, hPk, hPn, hPm]
    wr_omega
  have hC : P.C = P.room * 8 + P.SR + 4 := rfl
  have hbr' : buildRoom ((stripG G 0).n + (stripG G 0).m) (stripT G T).k (2 * k) ≤ P.room := by
    rw [hsm, hsn, hK]; exact hbr
  refine ⟨stripG_isSimple hG, ?_, stripT_isTreeDecomposition hG hT hm,
    stripT_isUnbreakable hG hT hU, hk, ?_, ?_, ?_, ?_, ?_⟩
  · show 3 ≤ (stripG G 0).n + (stripG G 0).m
    wr_omega
  · exact stripT_adh hT hadh
  · show BuildCaps ((stripG G 0).n + (stripG G 0).m) (stripG G 0).n (stripT G T).k (2 * k)
      P.C P.C P.C P.C P.C P.C P.C
    exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩
  · show BuildWords w ((stripG G 0).n + (stripG G 0).m) (stripT G T).k (2 * k)
      P.C P.C P.C P.C P.C P.C
    exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      by wr_omega⟩
  · show buildRoom ((stripG G 0).n + (stripG G 0).m) (stripT G T).k (2 * k) ≤ P.room
    exact hbr'
  · show 1 ≤ P.C
    wr_omega

/-- The size of `H(G * I)` plus one is at most `N3 = 3 (n + m + 1)`. -/
lemma size_strip_le (G : Graph) (P : ThPar) (hG : G.IsValid) (hPn : P.n = G.n)
    (hPm : P.m = G.m) : (HGraph.ofGraphNat (stripG G 0)).size + 1 ≤ P.N3 := by
  have h1 := HGraph.ofGraphNat_size_le (stripG G 0)
  have hn2 := stripN_le G
  have hsm : (stripG G 0).m = G.m := stripG_m hG
  have hsn : (stripG G 0).n = stripN G := stripG_n
  unfold ThPar.N3 ThPar.N
  wr_omega

/-- The number of hyperedges of `H(G * I)`. -/
lemma card_strip (G : Graph) (hG : G.IsValid) :
    (HGraph.ofGraphNat (stripG G 0)).edges.card = stripN G + G.m := by
  have hsm : (stripG G 0).m = G.m := stripG_m hG
  have hsn : (stripG G 0).n = stripN G := stripG_n
  rw [← hsm, ← hsn]
  simp [HGraph.ofGraphNat]

/-- The three time bounds of Main Lemmas 4.4, 4.5 and 4.7 on `H(G * I)` are at most
`e44 N3`, `e45 N3` and `e47 N3`. -/
lemma thB_le (G : Graph) (P : ThPar) (hG : G.IsValid) (hPn : P.n = G.n) (hPm : P.m = G.m) :
    thB44 P.c44 P.k (HGraph.ofGraphNat (stripG G 0)) ≤ P.e44 * P.N3 ∧
    thB45 P.c44 P.c45 P.k (HGraph.ofGraphNat (stripG G 0)) ≤ P.e45 * P.N3 ∧
    thB47 P.c47 P.k (HGraph.ofGraphNat (stripG G 0)) ≤ P.e47 * P.N3 := by
  have hs := size_strip_le G P hG hPn hPm
  refine ⟨?_, ?_, ?_⟩
  · unfold thB44; rw [P.e44_eq]; exact Nat.mul_le_mul_left _ hs
  · unfold thB45; rw [P.e45_eq]; exact Nat.mul_le_mul_left _ hs
  · unfold thB47; rw [P.e47_eq]; exact Nat.mul_le_mul_left _ hs

/-- **The hypotheses of `thRest`**, from the store that `thStore` leaves. -/
theorem core_rtOk {w c44 c45 c47 c48 h : ℕ} {G : Graph} {k : ℕ} {S : SBDState} (P : ThPar)
    (hG : G.IsSimple) (hk : 1 ≤ k) (hm : 1 ≤ G.m) (hPk : P.k = k) (hPn : P.n = G.n)
    (hPm : P.m = G.m) (h44 : P.c44 = c44) (h45 : P.c45 = c45) (h47 : P.c47 = c47)
    (h48 : P.c48 = c48)
    (hS : ∃ hVA : S.ValidAdh (HGraph.ofGraphNat (stripG G 0)),
      hVA.1.toSBD.IsUnbreakable (2 * k) k ∧ hVA.1.toSBD.adhSize ≤ 2 * k)
    (hAd : (mkSBDLayout h P.C P.C P.C P.C P.C P.C P.C).AddrsOk S w)
    (hR : BuildRes P.C P.C P.C P.C P.C P.C (4 * P.room + 1) S)
    (htop : P.top < 2 ^ w)
    (hw : h + sbdSpace P.C P.C P.C P.C P.C P.C P.C + P.Q < 2 ^ w) :
    (⟨stripG G 0, k, S, P.C, P.M, P.Rst, P.TT, P.R48⟩ : RtIn).Ok w c44 c45 c47 c48 h := by
  subst hPk h44 h45 h47 h48
  have hQ0 : P.Q = ml49Qa (ml47S P.c47 P.k + P.k) P.k := by unfold ThPar.Q; rw [P.s47_eq]
  rw [hQ0] at hw
  have h2 := two_le_stripN hG hm
  have hcard := card_strip G hG.1
  have hs := size_strip_le G P hG.1 hPn hPm
  obtain ⟨b44, b45, b47⟩ := thB_le G P hG.1 hPn hPm
  have hN : stripN G + G.m ≤ P.N := by
    have := stripN_le G
    unfold ThPar.N; wr_omega
  have hcapSum : S.capSum = 6 * P.C := by
    unfold capSum; rw [hR.capN, hR.capTE, hR.capA, hR.capV, hR.capE, hR.capI]; ring
  have hMr : thMr P.k * (stripN G + G.m) ≤ P.M := Nat.mul_le_mul_left _ hN
  have hMc := thMc_le P.k
  have hMc' : thMc P.k * (stripN G + G.m) ≤ thMr P.k * (stripN G + G.m) :=
    Nat.mul_le_mul_right _ hMc
  have hroomSt : thStRoom P.c44 P.c45 P.c47 P.M P.k (HGraph.ofGraphNat (stripG G 0)) ≤ P.SR := by
    unfold thStRoom ThPar.SR ThPar.eS
    have : (P.e44 + P.e45 + P.e47) * P.N3 = P.e44 * P.N3 + P.e45 * P.N3 + P.e47 * P.N3 := by
      ring
    wr_omega
  have hC : P.C = P.room * 8 + P.SR + 4 := rfl
  have hTT1 := P.TT_le1
  have hMbig : 30 ≤ P.M := by
    have := P.thMr_le_M
    unfold thMr at this
    have : 1 ≤ 2 ^ (16 * (P.k + 1)) := Nat.one_le_two_pow
    wr_omega
  have htop' := htop
  rw [ThPar.top_eq] at htop'
  have hRst : P.e44 * P.N3 + P.c44 * (6 * P.C + 1) ≤ P.Rst ∧
      P.e45 * P.N3 + P.c45 * (6 * P.C + 1) ≤ P.Rst ∧
      P.e47 * P.N3 + P.c47 * (6 * P.C + 1) ≤ P.Rst := by
    unfold ThPar.Rst ThPar.eS
    have e1 : (P.c44 + P.c45 + P.c47) * (P.C * 6 + 1) =
        P.c44 * (6 * P.C + 1) + P.c45 * (6 * P.C + 1) + P.c47 * (6 * P.C + 1) := by ring
    have e2 : (P.e44 + P.e45 + P.e47) * P.N3 = P.e44 * P.N3 + P.e45 * P.N3 + P.e47 * P.N3 := by
      ring
    wr_omega
  have hU : S.UniCaps := ⟨by rw [hR.capTE, hR.capN], by rw [hR.capA, hR.capN],
    by rw [hR.capV, hR.capN], by rw [hR.capE, hR.capN], by rw [hR.capI, hR.capN]⟩
  refine ⟨hk, ?_, stripG_isSimple hG, fun v hv => stripG_noIso hG hv, hS, hAd, hR.capN, hR.capTE,
    hU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw⟩
  · show 3 ≤ (HGraph.ofGraphNat (stripG G 0)).edges.card
    wr_omega
  · -- the room of the store
    show DwCaps w S (thStRoom P.c44 P.c45 P.c47 P.M P.k (HGraph.ofGraphNat (stripG G 0)))
    generalize thStRoom P.c44 P.c45 P.c47 P.M P.k (HGraph.ofGraphNat (stripG G 0)) = U at hroomSt ⊢
    exact ⟨by rw [hR.capN]; have := hR.nodeNext; wr_omega,
      by rw [hR.capTE]; have := hR.teNext; wr_omega,
      by rw [hR.capA]; have := hR.adhNext; wr_omega,
      by rw [hR.capV]; have := hR.vNext; wr_omega,
      by rw [hR.capE]; have := hR.edgeNext; wr_omega,
      by rw [hR.capI]; have := hR.incNext; wr_omega,
      by rw [hR.capN]; wr_omega, by rw [hR.capTE]; wr_omega, by rw [hR.capA]; wr_omega,
      by rw [hR.capV]; wr_omega, by have := hR.numEdges; wr_omega, by have := hR.totalInc; wr_omega,
      by rw [hR.capI]; wr_omega, by wr_omega⟩
  · show dwTotal P.k (HGraph.ofGraphNat (stripG G 0)) ≤ P.M
    have := dwTotal_le_thMc P.k (HGraph.ofGraphNat (stripG G 0))
    rw [hcard] at this; wr_omega
  · show muTotalU P.k (4 * P.k) (HGraph.ofGraphNat (stripG G 0)) ≤ P.M
    have := muTotalU_le_thMc P.k (HGraph.ofGraphNat (stripG G 0))
    rw [hcard] at this; wr_omega
  · show muTotalT P.k (HGraph.ofGraphNat (stripG G 0)) ≤ P.M
    have := muTotalT_le_thMc P.k (HGraph.ofGraphNat (stripG G 0))
    rw [hcard] at this; wr_omega
  · show saBound P.k (HGraph.ofGraphNat (stripG G 0)) ≤ P.M
    have := saBound_le_thMc P.k (HGraph.ofGraphNat (stripG G 0))
    rw [hcard] at this; wr_omega
  · show thB44 P.c44 P.k (HGraph.ofGraphNat (stripG G 0)) + P.c44 * (S.capSum + 1) ≤ P.Rst
    rw [hcapSum]; wr_omega
  · show thB45 P.c44 P.c45 P.k (HGraph.ofGraphNat (stripG G 0)) + P.c45 * (S.capSum + 1) ≤ P.Rst
    rw [hcapSum]; wr_omega
  · show thB47 P.c47 P.k (HGraph.ofGraphNat (stripG G 0)) + P.c47 * (S.capSum + 1) ≤ P.Rst
    rw [hcapSum]; wr_omega
  · show thTorsoX P.k (ml49Qa (ml47S P.c47 P.k + P.k) P.k) 1 * (3 * P.C) ≤ P.TT
    have h1 := P.thTorsoX_one_le
    have hQ : P.Q = ml49Qa (ml47S P.c47 P.k + P.k) P.k := by
      unfold ThPar.Q; rw [P.s47_eq]
    rw [← hQ]
    calc thTorsoX P.k P.Q 1 * (3 * P.C) ≤ P.tX * (3 * P.C) := Nat.mul_le_mul_right _ h1
      _ = P.TT := by unfold ThPar.TT; ring
  · show P.c48 * ((P.k + 3) * ((HGraph.ofGraphNat (stripG G 0)).size + 1) + P.TT) +
      P.c48 * (S.capSum + 1) ≤ P.R48
    rw [hcapSum]
    have a : (P.k + 3) * ((HGraph.ofGraphNat (stripG G 0)).size + 1) ≤ (P.k + 3) * P.N3 :=
      Nat.mul_le_mul_left _ hs
    have b := Nat.mul_le_mul_left P.c48 (show (P.k + 3) * ((HGraph.ofGraphNat (stripG G 0)).size +
      1) + P.TT + (6 * P.C + 1) ≤ (P.k + 3) * P.N3 + P.TT + P.C * 6 + 1 by wr_omega)
    have e : ((P.k + 3) * P.N3 + P.TT + P.C * 6 + 1) * (P.c48 + 1) =
        P.c48 * ((P.k + 3) * P.N3 + P.TT + P.C * 6 + 1) +
          ((P.k + 3) * P.N3 + P.TT + P.C * 6 + 1) := by ring
    have e2 : P.c48 * ((P.k + 3) * ((HGraph.ofGraphNat (stripG G 0)).size + 1) + P.TT) +
        P.c48 * (6 * P.C + 1) = P.c48 * ((P.k + 3) * ((HGraph.ofGraphNat (stripG G 0)).size +
          1) + P.TT + (6 * P.C + 1)) := by ring
    unfold ThPar.R48
    rw [e2, e]
    wr_omega

end MinorDecomp

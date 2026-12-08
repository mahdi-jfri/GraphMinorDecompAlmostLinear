module

public import MinorDecomp.Lean.Thm12Stages
public import MinorDecomp.Lean.Thm12Torsos
public import MinorDecomp.Lean.Thm12PipeMath
public import MinorDecomp.Lean.Thm12Rate
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: Main Lemmas 4.3 to 4.9 and 4.8 on the store

`thRest` takes the store that Main Lemma 4.2 leaves for `H(PG)`, runs Main Lemmas 4.3 to 4.7
(`thStages`), then Main Lemma 4.9 on every torso (`thTorsos`), and then Main Lemma 4.8, which
writes a `k`-lean tree decomposition of `PG`. All capacities of the store are `C`. The work areas
are cut from one zero area at `Z`: the scratch of `thStages`, the table of the records (`4 C`
words), the area of the records (`TT` words), and the scratch of Main Lemma 4.8 (`R48` words),
where the output is written.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

open MinorDecomp.SBDState

namespace MinorDecomp

/-- The input of `thRest`. -/
structure RtIn where
  PG : Graph
  k : ℕ
  S : SBDState
  C : ℕ
  M : ℕ
  Rst : ℕ
  TT : ℕ
  R48 : ℕ

namespace RtIn

variable (x : RtIn)

/-- The hypergraph `H(PG)`. -/
abbrev G : HGraph ℕ ℕ := HGraph.ofGraphNat x.PG

/-- The layout of the store. -/
abbrev L (h : ℕ) : SBDLayout := mkSBDLayout h x.C x.C x.C x.C x.C x.C x.C

/-- The words of `thRest`. -/
abbrev Z : ℕ := thStZ x.C x.M x.k x.Rst + 4 * x.C + x.TT + x.R48

/-- The place of the output, after the scratch of `thStages`, the table and the records. -/
abbrev outP (Z : ℕ) : ℕ := Z + thStZ x.C x.M x.k x.Rst + 4 * x.C + x.TT

/-- The parameter `Q` of Main Lemma 4.9, for `s = ml47S c47 k`. -/
abbrev Q (c47 : ℕ) : ℕ := ml49Qa (ml47S c47 x.k + x.k) x.k

/-- The time rate `Qc` of Main Lemma 4.9, for `s = ml47S c47 k`. -/
abbrev Qc (c47 : ℕ) : ℕ := ml49Qc (ml47S c47 x.k + x.k) x.k

/-- What `thRest` needs: `PG` is simple with no vertex without edges, the store holds the output
of Main Lemma 4.2 for `H(PG)` with all capacities `C`, and the areas and rooms are large enough. -/
structure Ok (w c44 c45 c47 c48 h : ℕ) : Prop where
  k1 : 1 ≤ x.k
  e3 : 3 ≤ x.G.edges.card
  hPG : x.PG.IsSimple
  hno : ∀ v < x.PG.n, ∃ e ∈ x.PG.edges, v = e.1 ∨ v = e.2
  pre : ∃ hVA : x.S.ValidAdh x.G, hVA.1.toSBD.IsUnbreakable (2 * x.k) x.k ∧
    hVA.1.toSBD.adhSize ≤ 2 * x.k
  addrs : (x.L h).AddrsOk x.S w
  hN : x.S.capN = x.C
  hTE : x.S.capTE = x.C
  uni : x.S.UniCaps
  caps : DwCaps w x.S (thStRoom c44 c45 c47 x.M x.k x.G)
  dwT : dwTotal x.k x.G ≤ x.M
  muU : muTotalU x.k (4 * x.k) x.G ≤ x.M
  muT : muTotalT x.k x.G ≤ x.M
  sa : saBound x.k x.G ≤ x.M
  r44 : thB44 c44 x.k x.G + c44 * (x.S.capSum + 1) ≤ x.Rst
  r45 : thB45 c44 c45 x.k x.G + c45 * (x.S.capSum + 1) ≤ x.Rst
  r47 : thB47 c47 x.k x.G + c47 * (x.S.capSum + 1) ≤ x.Rst
  hTT : thTorsoX x.k (x.Q c47) 1 * (3 * x.C) ≤ x.TT
  h48 : c48 * ((x.k + 3) * (x.G.size + 1) + x.TT) + c48 * (x.S.capSum + 1) ≤ x.R48
  hw : h + sbdSpace x.C x.C x.C x.C x.C x.C x.C + x.Q c47 < 2 ^ w

end RtIn

/-- **Main Lemmas 4.3 to 4.9 and 4.8.** -/
wram_def thRest (stP tsP m48P : ℕ) (h, k, nb, dwB, s45, s47, Q, C, M, Rst, TT, R48, Z) {
  z := stP(h, k, nb, dwB, s45, C, M, Rst, Z)
  tP := Z + 3 * C + 16 * M + 20 * k + 24 + Rst + Rst + (C + M + 2) + Rst
  cur := tP + 4 * C
  b0 := h + 45 + 12 * C
  z := tsP(h + 28, b0 + 6 * C, b0 + 18 * C, b0 + 20 * C, b0 + 24 * C, b0, b0 + C, b0 + 3 * C,
    k, s47 + k, Q, C, tP, cur)
  sc := cur + TT
  r := m48P(h, k, C, tP, sc, R48)
  return r
}

/-- The spec of `thRest`. Post: a `k`-lean tree decomposition of `PG` at `x.outP Z`. -/
def thRestSpec (w c44 c45 c47 c48 : ℕ) : Spec RtIn where
  pre := fun x args => ⨆ (h : ℕ) (Z : ℕ),
    ⌜args = [h, x.k, 2 * 2 ^ (2 * x.k), dwBound x.k, th45S c44 x.k, ml47S c47 x.k, x.Q c47,
        x.C, x.M, x.Rst, x.TT, x.R48, Z] ∧ x.Ok w c44 c45 c47 c48 h ∧ Z + x.Z < 2 ^ w⌝ *
    sbdAssn (x.L h) x.S * Assn.free Z x.Z
  post := fun x args r => ⨆ (h : ℕ) (Z : ℕ) (D : TreeDecomp),
    ⌜args = [h, x.k, 2 * 2 ^ (2 * x.k), dwBound x.k, th45S c44 x.k, ml47S c47 x.k, x.Q c47,
        x.C, x.M, x.Rst, x.TT, x.R48, Z] ∧ r = D.encode.length ∧ D.IsLean x.PG x.k ∧
      D.encode.length ≤ x.R48⌝ *
    Assn.list (x.outP Z) D.encode * Assn.gc

/-- The cost of `thRest`. -/
def thRestCost (c44 c45 c47 c48 : ℕ) (x : RtIn) : ℕ :=
  thStCost c44 c45 c47 ⟨x.G, x.L 0, x.k, emptySBDState 0 0 0 0 0 0 0, x.M, x.Rst⟩ +
    thTorsoCost x.k (x.Q c47) (x.Qc c47) 1 * (3 * x.C) + 70 * x.C +
    c48 * ((x.k + 3) * (x.G.size + 1) + x.TT) + x.R48 + 200

private lemma rest_free_eq (Z C M k Rst TT R48 : ℕ) :
    Assn.free Z (thStZ C M k Rst + 4 * C + TT + R48) =
      Assn.free Z (thStZ C M k Rst) *
      Assn.free (Z + 3 * C + 16 * M + 20 * k + 24 + Rst + Rst + (C + M + 2) + Rst) (4 * C) *
      Assn.free (Z + 3 * C + 16 * M + 20 * k + 24 + Rst + Rst + (C + M + 2) + Rst + 4 * C) TT *
      Assn.free (Z + 3 * C + 16 * M + 20 * k + 24 + Rst + Rst + (C + M + 2) + Rst + 4 * C + TT)
        R48 := by
  rw [Assn.free_add', Assn.free_add', Assn.free_add']
  have e : Z + thStZ C M k Rst = Z + 3 * C + 16 * M + 20 * k + 24 + Rst + Rst + (C + M + 2) +
      Rst := by unfold thStZ thDwZ; wr_omega
  rw [show Z + (thStZ C M k Rst + 4 * C) = Z + thStZ C M k Rst + 4 * C by wr_omega,
    show Z + (thStZ C M k Rst + 4 * C + TT) = Z + thStZ C M k Rst + 4 * C + TT by wr_omega, e]

private lemma add_k_le_ml49Qa (s k : ℕ) : s + k ≤ ml49Qa s k := by
  have h1 : 1 ≤ ml49X s k := by unfold ml49X; wr_omega
  have h8 : ml49X s k ≤ ml49X s k ^ 8 := by
    calc ml49X s k = ml49X s k ^ 1 := (pow_one _).symm
      _ ≤ ml49X s k ^ 8 := Nat.pow_le_pow_right h1 (by norm_num)
  unfold ml49Qa; unfold ml49X at h8 ⊢; wr_omega

/-- Cut a zero area of `TT` words into the area of the records and the rest. -/
private lemma free_cut (a n TT : ℕ) (h : n ≤ TT) :
    Assn.free a TT = Assn.free a n * Assn.free (a + n) (TT - n) := by
  rw [← Assn.free_add']; congr 1; wr_omega

/-- The store holds no debt. -/
instance Affine.thSbdAssn {L : SBDLayout} {S : SBDState} : Affine (sbdAssn L S) := by
  unfold sbdAssn sbdNodeAssn sbdEdgeAssn sbdAdhAssn sbdArenaAssn hgAssn; infer_instance

/-- The records hold no debt. -/
theorem affine_tlAssn (S : SBDState) (tds : ℕ → TorsoLean) : ∀ m, Affine (tlAssn S tds m)
  | 0 => ⟨Assn.noDebt_emp⟩
  | m + 1 => by
    have := affine_tlAssn S tds m
    unfold tlAssn
    split_ifs
    · unfold TorsoLean.assn; infer_instance
    · exact ⟨this.noDebt.mul Assn.noDebt_emp⟩

instance Affine.thTlAssn {S : SBDState} {tds : ℕ → TorsoLean} {m : ℕ} :
    Affine (tlAssn S tds m) := affine_tlAssn S tds m

set_option maxHeartbeats 2000000 in
theorem thRest_meets {w c44 c45 c47 c48 : ℕ} {p : Program} {f stP tsP m48P : ℕ}
    (hp : p.procs[f]? = some (thRest stP tsP m48P))
    (hst : Meets w p stP ((thStSpec w c44 c45 c47).withCost fun x _ => thStCost c44 c45 c47 x))
    (hts : Meets w p tsP ((thTorsosSpec w).withCost fun x _ =>
      x.S.ttCost x.k x.Q x.Qc x.S.capN + 70 * x.S.capN + 40))
    (h48 : Meets w p m48P ((ml48Spec w c48).withCost fun x _ => ml48Bound c48 x)) :
    Meets w p f ((thRestSpec w c44 c45 c47 c48).withCost fun x _ =>
      thRestCost c44 c45 c47 c48 x) := by
  sep_enter ⟨PG, k, S, C, M, Rst, TT, R48⟩ with hOk hZ
  obtain ⟨hk, h3, hPG, hno, hpre, hAd, hN, hTE, hU0, hcap, hdT, hmU, hmT, hsa, hr44, hr45, hr47,
    hTT, h48', hw⟩ := hOk
  dsimp only at hk h3 hPG hno hpre hAd hN hTE hU0 hcap hdT hmU hmT hsa hr44 hr45 hr47 hTT h48' hw
  simp only [RtIn.Z, RtIn.L, RtIn.G, RtIn.Q, RtIn.Qc, thRestCost] at hZ hTT hw ⊢
  sep_apply rest_free_eq Z C M k Rst TT R48
  have hZ' : Z + 3 * C + 16 * M + 20 * k + 24 + Rst + Rst + (C + M + 2) + Rst + 4 * C + TT +
      R48 < 2 ^ w := by unfold thStZ thDwZ at hZ; wr_omega
  have hsp : sbdSpace C C C C C C C = 45 + 39 * C := by unfold sbdSpace hgSpace; wr_omega
  rw [hsp] at hw
  have hQ1 := add_k_le_ml49Qa (ml47S c47 k + k) k
  subst hN
  -- Main Lemmas 4.3 to 4.7
  have hmult := ofGraphNat_multiplicity_le_one hPG
  have hrank := HGraph.ofGraphNat_rank_le_two PG
  have hsc : Z + thStZ S.capN M k Rst < 2 ^ w := by unfold thStZ thDwZ at hZ ⊢; wr_omega
  have hOkS : ThStIn.Ok w c44 c45 c47 ⟨HGraph.ofGraphNat PG, mkSBDLayout h S.capN S.capN S.capN
      S.capN S.capN S.capN S.capN, k, S, M, Rst⟩ :=
    ⟨hk, h3, hmult, hrank, HGraph.ofGraphNat_isNormal hPG.1 hno, hpre, hAd, hU0, hcap, hdT, hmU,
      hmT, hsa, hr44, hr45, hr47⟩
  sep_step from (⟨HGraph.ofGraphNat PG, mkSBDLayout h S.capN S.capN S.capN S.capN S.capN S.capN
    S.capN, k, S, M, Rst⟩ : ThStIn)
  rename' S' => S1, h_3 => hO1, h_4 => hR1
  have hcN1 := hR1.capN
  have hcS1 := hR1.capSum_eq
  have hTE1 : S1.capTE = S.capN := by rw [hR1.capTE, hTE]
  have hAd1 := hR1.addrs
  have hU1 : S1.UniCaps := hR1.uniCaps hU0
  obtain ⟨hVA1, hsm1, -⟩ := id hO1
  have hV1 : S1.Valid (HGraph.ofGraphNat PG) := hVA1.1
  have hte1 := hV1.teNext_le
  have hta : S1.ttArea k (ml49Qa (ml47S c47 k + k) k) S1.capN ≤ TT := by
    have := ttArea_le hV1 k (ml49Qa (ml47S c47 k + k) k)
    have h3C : 2 * S1.teNext + S1.capN ≤ 3 * S.capN := by wr_omega
    exact this.trans ((Nat.mul_le_mul_left _ h3C).trans hTT)
  have htc : S1.ttCost k (ml49Qa (ml47S c47 k + k) k) (ml49Qc (ml47S c47 k + k) k) S1.capN ≤
      thTorsoCost k (ml49Qa (ml47S c47 k + k) k) (ml49Qc (ml47S c47 k + k) k) 1 *
        (3 * S.capN) := by
    have := ttCost_le hV1 k (ml49Qa (ml47S c47 k + k) k) (ml49Qc (ml47S c47 k + k) k)
    have h3C : 2 * S1.teNext + S1.capN ≤ 3 * S.capN := by wr_omega
    exact this.trans (Nat.mul_le_mul_left _ h3C)
  -- the records of the torsos
  sep_step
  sep_step
  sep_step
  have hrate := ml49Rate_of (k := k) w (show 1 ≤ ml47S c47 k + k by wr_omega)
  sep_apply free_cut (Z + 3 * S.capN + 16 * M + 20 * k + 24 + Rst + Rst + (S.capN + M + 2) + Rst +
    4 * S.capN) (S1.ttArea k (ml49Qa (ml47S c47 k + k) k) S1.capN) TT hta
  sep_step from (⟨HGraph.ofGraphNat PG, mkSBDLayout h S.capN S.capN S.capN S.capN S.capN S.capN
    S.capN, k, ml47S c47 k, ml49Qa (ml47S c47 k + k) k, ml49Qc (ml47S c47 k + k) k, S1⟩ :
    ThTorsosIn)
  iterate 7 (on_goal 2 => (rw [hb0]; simp only [mkSBDLayout, hgSpace]; wr_omega))
  -- Main Lemma 4.8
  have hN : (HGraph.ofGraphNat PG).IsNormal := HGraph.ofGraphNat_isNormal hPG.1 hno
  have hn0 : 0 < PG.n := by
    rcases Nat.eq_zero_or_pos PG.n with h0 | h0
    · exfalso
      have hm : PG.m = 0 := by
        cases hE : PG.edges with
        | nil => simp [Graph.m, hE]
        | cons e es => have := (hPG.1 e (by simp [hE])).1; wr_omega
      have hc : (HGraph.ofGraphNat PG).edges.card = PG.n + PG.m := Finset.card_range _
      have h3' : 3 ≤ (HGraph.ofGraphNat PG).edges.card := h3
      wr_omega
    · exact h0
  have hP48 : ML48Pre (HGraph.ofGraphNat PG) PG k S1 tds :=
    ⟨hN, hPG.1, hn0, (HGraph.ofGraphNat_verts hPG.1).symm, (HGraph.ofGraphNat_primalSimple PG).symm,
      ValidAdh.n_le_capVG hVA1 hPG.1 hN, hVA1, hsm1, fun t ht => h_11 hVA1 t ht⟩
  have hb48 : (k + (HGraph.ofGraphNat PG).rank + 1) * ((HGraph.ofGraphNat PG).size + 1) +
      tlSum S1 tds S1.capN ≤ (k + 3) * ((HGraph.ofGraphNat PG).size + 1) + TT :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (by wr_omega)) (h_14.trans hta)
  have hB48 : ml48Bound c48 ⟨HGraph.ofGraphNat PG, PG, mkSBDLayout h S.capN S.capN S.capN S.capN
      S.capN S.capN S.capN, k, S1, tds, R48⟩ ≤
      c48 * ((k + 3) * ((HGraph.ofGraphNat PG).size + 1) + TT) :=
    Nat.mul_le_mul_left c48 hb48
  have hB48' : ml48Bound c48 ⟨HGraph.ofGraphNat PG, PG, mkSBDLayout h S.capN S.capN S.capN S.capN
      S.capN S.capN S.capN, k, S1, tds, R48⟩ + c48 * (S1.capSum + 1) ≤ R48 := by
    rw [hcS1]; exact le_trans (Nat.add_le_add_right hB48 _) h48'
  have hz4 : Z + 3 * S.capN + 16 * M + 20 * k + 24 + Rst + Rst + (S.capN + M + 2) + Rst +
      4 * S.capN + TT + R48 < 2 ^ w := hZ'
  sep_step
  have htP4 : tP + 4 * S1.capN < 2 ^ w := by rw [hcN1, htP]; wr_linarith only [hz4]
  have hsc4 : cur + TT + R48 < 2 ^ w := by rw [hcur, htP]; wr_linarith only [hz4]
  have hsca : Z + 3 * S.capN + 16 * M + 20 * k + 24 + Rst + Rst + (S.capN + M + 2) + Rst +
      4 * S.capN + TT = cur + TT := by rw [hcur, htP]
  rw [hsca]
  refine SE.st_tank_at 1 _ R48 rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  sep_step from (⟨HGraph.ofGraphNat PG, PG, mkSBDLayout h S.capN S.capN S.capN S.capN S.capN
    S.capN S.capN, k, S1, tds, R48⟩ : ML48In)
  rw [show thStCost c44 c45 c47 ⟨HGraph.ofGraphNat PG, mkSBDLayout h S.capN S.capN S.capN S.capN
      S.capN S.capN S.capN, k, S, M, Rst⟩ = thStCost c44 c45 c47 ⟨HGraph.ofGraphNat PG,
      mkSBDLayout 0 S.capN S.capN S.capN S.capN S.capN S.capN S.capN, k,
      emptySBDState 0 0 0 0 0 0 0, M, Rst⟩ from rfl]
  rw [show cur + TT = Z + thStZ S.capN M k Rst + 4 * S.capN + TT by
    rw [hcur, htP]; unfold thStZ thDwZ; ring]
  clear hn0 hb48 hB48' hz4 htP4 hsc4 hsca hP48 h_11 h_12 h_14 hOkS hpre hcap hdT hmU hmT hsa hr44 hr45
    hr47 h48' hTT hw hZ' hsp hsc hrate hta hV1 hsm1 hR1 hO1 hAd1 hAd hN hmult hrank hte1 hcS1
    hTE1
  sep_run

end MinorDecomp

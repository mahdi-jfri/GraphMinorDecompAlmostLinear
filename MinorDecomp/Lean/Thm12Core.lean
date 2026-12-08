module

public import MinorDecomp.Lean.Thm12CoreOk
public import MinorDecomp.Lean.Thm12LoadT
public import MinorDecomp.Lean.Contract
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: a lean decomposition of `G * I`

`thCore` writes a `k`-lean tree decomposition `D₀` of `G * I = stripG G 0`, the graph `G` without
its vertices without edges. If `G` has no edges, `G * I` is the empty graph, and `D₀` is one empty
bag. Otherwise `thCore` loads `stripT G T` (`thLoadT`), runs Main Lemma 4.2 on it (`thStore`), and
then Main Lemmas 4.3 to 4.9 and 4.8 (`thRest`). The sizes are those of `thPar`; `Thm12CoreOk.lean`
checks that they are large enough. The area at `X` holds the store, the area of `thRest`, and the
bags and tree of `stripT G T`, in this order.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

open MinorDecomp.SBDState

namespace MinorDecomp

/-- The input of `thCore`: the graph, the tree decomposition and the sizes. -/
structure CoreIn where
  G : Graph
  T : TreeDecomp
  P : ThPar

namespace CoreIn

variable (x : CoreIn)

/-- The input of `thStore`. -/
abbrev St : StIn := ⟨stripG x.G 0, stripT x.G x.T, x.P.k, x.P.C, x.P.room⟩

/-- The words of `thRest`. -/
abbrev RtZ : ℕ := thStZ x.P.C x.P.M x.P.k x.P.Rst + 4 * x.P.C + x.P.TT + x.P.R48

/-- The words of `thCore`. It is a `def`, so that it stays one atom in the proofs. -/
def Z : ℕ := x.St.Z + x.RtZ + thLoadZ x.T

lemma Z_eq : x.Z = x.St.Z + x.RtZ + thLoadZ x.T := rfl

end CoreIn

/-- **A lean decomposition of `G * I`.** -/
wram_def thCore (loadP storeP restP : ℕ) (g2, dd, off, ps, k, nb, dwB, s45, s47, Q, C, M, Rst,
    TT, R48, room, n2, m, K, X) {
  if m == 0 {
    mem[X] := 1
    mem[X + 1] := 0
    mem[X + 2] := 0
    return X
  } else {
    Z4 := X + 39 * C + 11 * K + 6 * n2 + 4 * m + 7 * room + 55
    o := Z4 + 8 * C + 17 * M + 20 * k + 3 * Rst + TT + 26
    Y := o + R48
    bh := loadP(dd, off, ps, Y)
    z := storeP(g2, Y, Y + K + 1, bh, bh + K + 1, n2, m, K, C, room, X)
    r := restP(X, k, nb, dwB, s45, s47, Q, C, M, Rst, TT, R48, Z4)
    return o
  }
}

/-- The spec of `thCore`. Post: a `k`-lean tree decomposition `D₀` of `G * I` at the result. -/
def thCoreSpec (w c44 c45 c47 c48 : ℕ) : Spec CoreIn where
  pre := fun x args => ⨆ (g2 : ℕ) (dd : ℕ) (off : ℕ) (ps : ℕ) (X : ℕ),
    ⌜args = [g2, dd, off, ps, x.P.k, x.P.nb, x.P.dwB, x.P.s45, x.P.s47, x.P.Q, x.P.C, x.P.M,
        x.P.Rst, x.P.TT, x.P.R48, x.P.room, stripN x.G, x.G.m, x.T.k, X] ∧
      x.G.IsSimple ∧ 1 ≤ x.P.k ∧ x.T.IsTreeDecomposition x.G ∧
      x.T.IsUnbreakable x.G (2 * x.P.k) x.P.k ∧
      (∀ s t : Fin x.T.k, x.T.tree.Adj s t → (x.T.bag s ∩ x.T.bag t).card ≤ 2 * x.P.k) ∧
      x.P.c44 = c44 ∧ x.P.c45 = c45 ∧ x.P.c47 = c47 ∧ x.P.c48 = c48 ∧ x.P.n = x.G.n ∧
      x.P.m = x.G.m ∧ x.P.K = x.T.k ∧ x.P.top < 2 ^ w ∧ g2 + 2 + 2 * x.G.m < 2 ^ w ∧
      dd + x.T.encode.length < 2 ^ w ∧ off + x.G.n + 1 < 2 ^ w ∧ ps + x.G.n < 2 ^ w ∧
      X + x.Z < 2 ^ w⌝ *
    Assn.list g2 (stripG x.G 0).encode * Assn.list dd x.T.encode *
      Assn.list off (offsets x.G.n (incNbrList x.G)) *
      Assn.list ps (elPsiL x.G.n (isoList x.G)) * Assn.free X x.Z
  post := fun x args r => ⨆ (g2 : ℕ) (dd : ℕ) (off : ℕ) (ps : ℕ) (X : ℕ) (D0 : TreeDecomp),
    ⌜args = [g2, dd, off, ps, x.P.k, x.P.nb, x.P.dwB, x.P.s45, x.P.s47, x.P.Q, x.P.C, x.P.M,
        x.P.Rst, x.P.TT, x.P.R48, x.P.room, stripN x.G, x.G.m, x.T.k, X] ∧
      D0.IsLean (stripG x.G 0) x.P.k ∧ D0.encode.length ≤ x.P.R48 ∧
      r + D0.encode.length ≤ X + x.Z⌝ *
    Assn.list dd x.T.encode * Assn.list off (offsets x.G.n (incNbrList x.G)) *
      Assn.list ps (elPsiL x.G.n (isoList x.G)) * Assn.list r D0.encode * Assn.gc

/-- The cost of `thCore`. -/
def thCoreCost (c44 c45 c47 c48 : ℕ) (x : CoreIn) : ℕ :=
  thLoadTCost x.T + thStoreCost x.St +
    thRestCost c44 c45 c47 c48
      ⟨stripG x.G 0, x.P.k, emptySBDState 0 0 0 0 0 0 0, x.P.C, x.P.M, x.P.Rst, x.P.TT,
        x.P.R48⟩ + 500

private lemma core_free_eq (X a b c : ℕ) :
    Assn.free X (a + b + c) = Assn.free X a * Assn.free (X + a) b * Assn.free (X + a + b) c := by
  rw [Assn.free_add', Assn.free_add', Nat.add_assoc X a b]

private lemma core_free3 (X Z : ℕ) (h : 3 ≤ Z) :
    Assn.free X Z = (X ↦ 0) * (X + 1 ↦ 0) * (X + 2 ↦ 0) * Assn.free (X + 3) (Z - 3) := by
  obtain ⟨r, rfl⟩ : ∃ r, Z = r + 3 := ⟨Z - 3, by wr_omega⟩
  rw [show r + 3 - 3 = r by wr_omega, show r + 3 = 3 + r by wr_omega, Assn.free_add']
  simp [Assn.free, Assn.list_cons, Assn.list_nil, mul_assoc]

private lemma core_out3 (X : ℕ) :
    Assn.list X emptyTreeDecomp.encode = (X ↦ 1) * (X + 1 ↦ 0) * (X + 2 ↦ 0) := by
  rw [show emptyTreeDecomp.encode = [1, 0, 0] from rfl]
  simp [Assn.list_cons, mul_assoc, Nat.add_assoc]

lemma thLoadZ_ge (T : TreeDecomp) : 3 ≤ thLoadZ T := by unfold thLoadZ; wr_omega

lemma three_le_R48 (P : ThPar) : 3 ≤ P.R48 := by have := P.R48_le1; have := P.k3_le; wr_omega

-- The sizes of `ThPar` are values of registers. They are irreducible in this proof, since
-- otherwise the side conditions of the steps try to compute them (they have powers such as
-- `2 ^ (c (k + 1)²)`), which took minutes.
attribute [local irreducible] ThPar.N ThPar.M ThPar.e44 ThPar.s45 ThPar.e45 ThPar.s47 ThPar.e47
  ThPar.eS ThPar.N3 ThPar.SR ThPar.room ThPar.C ThPar.Q ThPar.tX ThPar.TT ThPar.R48 ThPar.Rst
  ThPar.Lout ThPar.nb ThPar.dwB ThPar.list ThPar.top in
theorem thCore_meets {w c44 c45 c47 c48 : ℕ} {p : Program} {f loadP storeP restP : ℕ}
    (hp : p.procs[f]? = some (thCore loadP storeP restP))
    (hload : Meets w p loadP ((thLoadTSpec w).withCost fun x _ => thLoadTCost x.2))
    (hstore : Meets w p storeP ((thStoreSpec w).withCost fun x _ => thStoreCost x))
    (hrest : Meets w p restP ((thRestSpec w c44 c45 c47 c48).withCost fun x _ =>
      thRestCost c44 c45 c47 c48 x)) :
    Meets w p f ((thCoreSpec w c44 c45 c47 c48).withCost fun x _ =>
      thCoreCost c44 c45 c47 c48 x) := by
  sep_enter ⟨G, T, P⟩ with hG hk hT hU hadh h44 h45 h47 h48 hPn hPm hPK htop hg2 hdd hoff hps hX
  have hsm : (stripG G 0).m = G.m := stripG_m hG.1
  have hK : (stripT G T).k = T.k := stripT_k
  have h3 := thLoadZ_ge T
  have hR3 : 3 ≤ P.R48 := three_le_R48 P
  sep_step
  · -- `G` has no edges: `G * I` is the empty graph, and one empty bag is `k`-lean for it.
    have hE : stripG G 0 = emptyGraph := stripG_eq_empty hG.1 hcond 0
    have hL : emptyTreeDecomp.IsLean (stripG G 0) P.k := by
      rw [hE]; exact emptyTreeDecomp_isLean hk
    have hl3 : emptyTreeDecomp.encode.length = 3 := emptyTreeDecomp_encode_length
    have h3Z : 3 ≤ CoreIn.Z ⟨G, T, P⟩ := by rw [CoreIn.Z_eq]; exact h3.trans (Nat.le_add_left _ _)
    have hc : 600 ≤ thCoreCost c44 c45 c47 c48 ⟨G, T, P⟩ := by
      unfold thCoreCost thLoadTCost; wr_omega
    sep_apply core_free3 X _ h3Z
    sep_step
    sep_step
    sep_step
    sep_step
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of g2 (Assn.le_iSup_of dd
      (Assn.le_iSup_of off (Assn.le_iSup_of ps (Assn.le_iSup_of X
      (Assn.le_iSup_of emptyTreeDecomp le_rfl)))))) le_rfl)
    rw [core_out3]
    have hpure : TreeDecomp.IsLean (stripG G 0) P.k emptyTreeDecomp ∧
        emptyTreeDecomp.encode.length ≤ P.R48 ∧
        X + emptyTreeDecomp.encode.length ≤ X + CoreIn.Z ⟨G, T, P⟩ :=
      ⟨hL, by rw [hl3]; exact hR3, by rw [hl3]; exact Nat.add_le_add_left h3Z X⟩
    clear hload hstore hrest hp hX htop
    generalize (stripG G 0).encode = e2
    generalize TreeDecomp.IsLean (stripG G 0) P.k emptyTreeDecomp = pL at hpure ⊢
    generalize emptyTreeDecomp.encode.length = l3 at hpure ⊢
    generalize CoreIn.Z ⟨G, T, P⟩ = Zc at hpure ⊢
    generalize thCoreCost c44 c45 c47 c48 ⟨G, T, P⟩ = cc at hc ⊢
    clear * - hc hpure
    sep_entail
    exact hpure.1
  · -- `G` has edges.
    have hm : 1 ≤ G.m := Nat.one_le_iff_ne_zero.mpr hcond
    have hsp : sbdSpace P.C P.C P.C P.C P.C P.C P.C = 45 + 39 * P.C := by
      unfold sbdSpace hgSpace; ring
    obtain ⟨SZ, hSZ⟩ : ∃ SZ, StIn.Z ⟨stripG G 0, stripT G T, P.k, P.C, P.room⟩ = SZ := ⟨_, rfl⟩
    obtain ⟨RZ, hRZ⟩ : ∃ RZ, thStZ P.C P.M P.k P.Rst + 4 * P.C + P.TT + P.R48 = RZ := ⟨_, rfl⟩
    have hZ : CoreIn.Z ⟨G, T, P⟩ = SZ + RZ + thLoadZ T := by subst hSZ hRZ; rfl
    have hSZe : SZ = 39 * P.C + 11 * T.k + 6 * stripN G + 4 * G.m + 7 * P.room + 55 := by
      rw [← hSZ]; simp only [StIn.Z, StIn.SS, StIn.A, StIn.N]; rw [hsp, hsm, hK, stripG_n]; ring
    have hRZe : RZ = 8 * P.C + 17 * P.M + 20 * P.k + 3 * P.Rst + P.TT + 26 + P.R48 := by
      rw [← hRZ]; unfold thStZ thDwZ; ring
    rw [hZ] at hX
    have hb : X + 39 * P.C + 11 * T.k + 6 * stripN G + 4 * G.m + 7 * P.room + 55 + 8 * P.C +
        17 * P.M + 20 * P.k + 3 * P.Rst + P.TT + 26 + P.R48 + thLoadZ T < 2 ^ w := by
      rw [hSZe, hRZe] at hX; wr_linarith only [hX]
    sep_apply (show Assn.free X (CoreIn.Z ⟨G, T, P⟩) = Assn.free X SZ * Assn.free (X + SZ) RZ *
      Assn.free (X + SZ + RZ) (thLoadZ T) by rw [hZ]; exact core_free_eq X SZ RZ (thLoadZ T))
    sep_step
    sep_step
    sep_step
    have hZ4' : Z4 = X + SZ := by rw [hZ4, hSZe]; ring
    have hY' : Y = X + SZ + RZ := by rw [hY, ho, hZ4', hRZe]; ring
    have hYb : Y + thLoadZ T < 2 ^ w := by rw [hY', hSZe, hRZe]; wr_linarith only [hb]
    rw [← hY', ← hZ4']
    -- the bags and the tree of `stripT G T`
    sep_apply (show Assn.free Y (thLoadZ T) = Assn.list Y (List.replicate (thLoadZ T) 0) from rfl)
    sep_step from (G, T)
    have hSD := start_cliqBags_stripT_le G T T.k
    have hbhb : bh + T.k + 1 < 2 ^ w := by
      have h1 := hYb
      simp only [thLoadZ] at h1
      rw [hbh]
      wr_linarith only [h1, hSD]
    have hbhb0 : bh + T.k < 2 ^ w := by wr_linarith only [hbhb]
    -- Main Lemma 4.2
    have h3C : 3 * P.C + 3 < 2 ^ w := by wr_linarith only [hb]
    have hOkS : (⟨stripG G 0, stripT G T, P.k, P.C, P.room⟩ : StIn).Ok w :=
      core_stOk P hG hk hT hU hadh hm rfl hPn hPm hPK h3C
    have hsn : (stripG G 0).n = stripN G := stripG_n
    have hXS : X + StIn.Z ⟨stripG G 0, stripT G T, P.k, P.C, P.room⟩ < 2 ^ w := by
      rw [hSZ, hSZe]; wr_linarith only [hb]
    have hadjK : ∀ (a b : ℕ) (L : ℕ → List ℕ), Assn.adj a b T.k L = Assn.adj a b (stripT G T).k L :=
      fun _ _ _ => by rw [hK]
    subst hSZ
    sep_apply hadjK _ _ (cliqBags (stripT G T))
    sep_apply hadjK _ _ (incNbrList (bdTreeGraph (stripT G T)))
    sep_step from (⟨stripG G 0, stripT G T, P.k, P.C, P.room⟩ : StIn)
    -- Main Lemmas 4.3 to 4.9 and 4.8
    have hnb := P.nb_eq
    have hdw := P.dwB_eq
    have hs45 : P.s45 = th45S c44 P.k := by rw [P.s45_eq, h44]
    have hs47 : P.s47 = ml47S c47 P.k := by rw [P.s47_eq, h47]
    have hQ : P.Q = ml49Qa (ml47S c47 P.k + P.k) P.k := by unfold ThPar.Q; rw [P.s47_eq, h47]
    have hwR : X + sbdSpace P.C P.C P.C P.C P.C P.C P.C + P.Q < 2 ^ w := by
      rw [hsp]
      have h1 := P.tX_le2
      have h2 := P.TT_le2
      wr_linarith only [hb, h1, h2]
    have hOkR := core_rtOk (w := w) (h := X) P hG hk hm rfl hPn hPm h44 h45 h47 h48 h_1 h_2 h_3
      htop hwR
    clear hload hstore hOkS hadjK hXS hbhb hbhb0 hSD hU hT hadh h_1 h_2 h_3 hwR
    subst hRZ
    have hZ4R : Z4 + (thStZ P.C P.M P.k P.Rst + 4 * P.C + P.TT + P.R48) < 2 ^ w := by
      rw [hRZe, hZ4]; wr_linarith only [hb]
    rw [hnb, hdw, hs45, hQ, hs47]
    sep_step from (⟨stripG G 0, P.k, S, P.C, P.M, P.Rst, P.TT, P.R48⟩ : RtIn)
    have hout : Z4 + thStZ P.C P.M P.k P.Rst + 4 * P.C + P.TT = o := by
      rw [ho]; unfold thStZ thDwZ; ring
    sep_apply (show Assn.list (RtIn.outP ⟨stripG G 0, P.k, S, P.C, P.M, P.Rst, P.TT, P.R48⟩ Z4)
      D.encode = Assn.list o D.encode by rw [← hout])
    sep_step
    -- the time
    have hc : thCoreCost c44 c45 c47 c48 ⟨G, T, P⟩ = thLoadTCost T +
        thStoreCost ⟨stripG G 0, stripT G T, P.k, P.C, P.room⟩ +
        thRestCost c44 c45 c47 c48 ⟨stripG G 0, P.k, S, P.C, P.M, P.Rst, P.TT, P.R48⟩ + 500 := rfl
    rw [hc]
    push_cast
    wr_linarith only []

end MinorDecomp

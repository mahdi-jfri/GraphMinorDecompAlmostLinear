module

public import MinorDecomp.Lean.TDToSBDPrepNb
import MinorDecomp.Wram.FastArithHook

/-!
# The top and the center, as programs

The builder of Main Lemma 4.2 keeps one branching node `c` as the center of its star
(`LeafCtx.IsCenter`). When the top `z` branches, `c = z`. Otherwise Korhonen contracts `z`, of
degree `2` (arXiv:2411.02658v1), and `c` is a branching child item of `z`.

* `tdsFindZ` returns the top `z`, by one scan of the flags.
* `tdsFindC` returns a center `c` for `z`, by one more scan.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def tdsFindZ (zP, k) {
  z := 0
  for u in 0 .. k {
    if 0 < mem[zP + u] {
      z := u
    }
  }
  return z
}

/-- `tdsFindZ` makes no random choice. -/
theorem tdsFindZ_noRand : tdsFindZ.NoRand := by
  wram_no_rand

/-- `tdsFindZ` returns the top: the node with all hyperedges below and at least two
directions. It exists when there are at least two hyperedges (`LeafCtx.exists_isZ`). -/
@[expose] def tdsFindZSpec (w : ℕ) : Spec LeafCtx where
  pre := fun X args => ⨆ (zP : ℕ),
    ⌜args = [zP, X.D.k] ∧ 2 ≤ X.N ∧ X.D.k < 2 ^ w⌝ * Assn.list zP X.zL
  post := fun X args r => ⨆ (zP : ℕ),
    ⌜args = [zP, X.D.k] ∧ ∃ h : r < X.D.k, X.IsZ ⟨r, h⟩⌝ * Assn.list zP X.zL

open LeafCtx in
theorem tdsFindZ_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tdsFindZ) :
    Meets w p f ((tdsFindZSpec w).withCost fun X _ => 25 * X.D.k + 20) := by
  sep_enter X with hN hw
  have hk := RootedOrder.k_pos X.hT
  have hzl : X.zL.length = X.D.k := length_fnL _ _
  sep_step
  sep_for (fun u (z : ℕ) => ⟨[zP, X.D.k, z, u], u ≤ X.D.k ∧ z < X.D.k ∧
      ∀ v (hv : v < X.D.k), v < u → X.IsZ ⟨v, hv⟩ → v = z,
    15 * (X.D.k - u) + 5, [Assn.list zP X.zL]⟩) with z
  · obtain ⟨hzk, hinv'⟩ := And.intro hinv_1 hinv_2
    have hzu : X.zL[u]'(by wr_omega) = X.flagF X.IsZ ⟨u, hhi⟩ :=
      getElem_eq_of_getD _ (X.getD_zL ⟨u, hhi⟩)
    by_cases hzu' : X.IsZ ⟨u, hhi⟩
    · have hc : 0 < X.zL[u]'(by wr_omega) := by rw [hzu]; exact X.flagF_pos.mpr hzu'
      have hn : ∀ v (hv : v < X.D.k), v < u + 1 → X.IsZ ⟨v, hv⟩ → v = u := fun v hv _ hvz =>
        congrArg Fin.val (X.isZ_unique hvz hzu')
      clear hzu
      sep_run
    · have hc : ¬ 0 < X.zL[u]'(by wr_omega) := by
        rw [hzu]; have := X.flagF_eq_zero.mpr hzu'; wr_omega
      have hn : ∀ v (hv : v < X.D.k), v < u + 1 → X.IsZ ⟨v, hv⟩ → v = z := fun v hv hvu' hvz => by
        by_cases hvu : v = u
        · subst hvu; exact absurd hvz hzu'
        · exact hinv' v hv (by wr_omega) hvz
      clear hzu
      sep_run
  · obtain ⟨hzk, hinv'⟩ := And.intro hinv_1 hinv_2
    obtain ⟨z0, hz0⟩ := X.exists_isZ hN
    have hz : z0.1 = z := hinv' z0.1 z0.2 z0.2 hz0
    have hzz : ∃ h : z < X.D.k, X.IsZ ⟨z, h⟩ := by
      have : z0 = ⟨z, hzk⟩ := Fin.ext hz
      exact ⟨hzk, this ▸ hz0⟩
    sep_run

/-! ## The center -/

wram_def tdsFindC (brP, zP, nbP, parP, k, z) {
  c := z
  if mem[brP + z] == 0 {
    for b in 1 .. k {
      if 0 < mem[brP + b] {
        if mem[zP + b] == 0 {
          if mem[nbP + mem[parP + b]] == z {
            c := b
          }
        }
      }
    }
  }
  return c
}

/-- `tdsFindC` makes no random choice. -/
theorem tdsFindC_noRand : tdsFindC.NoRand := by
  wram_no_rand

/-- `tdsFindC` returns a center for the top `z`: `z` itself when it branches, otherwise a
branching node that is a child item of `z`. -/
@[expose] def tdsFindCSpec (w : ℕ) : Spec (Σ X : LeafCtx, Fin X.D.k) where
  pre := fun ⟨X, z⟩ args => ⨆ (brP : ℕ) (zP : ℕ) (nbP : ℕ) (parP : ℕ),
    ⌜args = [brP, zP, nbP, parP, X.D.k, z.1] ∧ X.IsZ z ∧ 3 ≤ X.N ∧ X.D.k + 1 < 2 ^ w⌝ *
    Assn.list brP X.brL * Assn.list zP X.zL * Assn.list nbP X.nbL * Assn.list parP X.par
  post := fun ⟨X, z⟩ args r => ⨆ (brP : ℕ) (zP : ℕ) (nbP : ℕ) (parP : ℕ),
    ⌜args = [brP, zP, nbP, parP, X.D.k, z.1] ∧ ∃ h : r < X.D.k, X.IsCenter z ⟨r, h⟩⌝ *
    Assn.list brP X.brL * Assn.list zP X.zL * Assn.list nbP X.nbL * Assn.list parP X.par

namespace LeafCtx

variable (X : LeafCtx)

/-- `b` is a branching child item of the top `z`. -/
def IsCK (z : Fin X.D.k) (b : ℕ) : Prop := ∃ h : b < X.D.k, X.IsParI (.inr ⟨b, h⟩) z

private lemma exists_isCK {z : Fin X.D.k} (hz : X.IsZ z) (hzb : ¬ X.IsBr z) (hN : 3 ≤ X.N) :
    ∃ b, 1 ≤ b ∧ X.IsCK z b := by
  obtain ⟨z', c, hC⟩ := X.exists_isCenter hN
  have hzz : z' = z := X.isZ_unique hC.1 hz
  subst hzz
  have hp := hC.2.2.2 hzb
  exact ⟨c.1, Nat.pos_of_ne_zero hp.2.2.1, c.2, hp⟩

private lemma isCK_iff {z : Fin X.D.k} {b : ℕ} (hb : b < X.D.k) (hb1 : 1 ≤ b) :
    X.IsCK z b ↔ X.IsBr ⟨b, hb⟩ ∧ ¬ X.IsZ ⟨b, hb⟩ ∧
      X.nbL.getD (X.par.getD b 0) 0 = z.1 := by
  have hpv : X.nbL.getD (X.par.getD b 0) 0 = X.nbVal (X.hR.parFin ⟨b, hb⟩) :=
    X.getD_nbL (X.hR.parFin ⟨b, hb⟩)
  rw [hpv, nbVal_eq_iff]
  constructor
  · rintro ⟨_, h1, h2, -, h4⟩; exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩; exact ⟨hb, h1, h2, by simp; wr_omega, h4⟩

end LeafCtx

open LeafCtx in
theorem tdsFindC_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tdsFindC) :
    Meets w p f ((tdsFindCSpec w).withCost fun x _ => 40 * x.1.D.k + 30) := by
  sep_enter ⟨X, z⟩ with hz hN hw
  have hk := RootedOrder.k_pos X.hT
  have hzl : X.zL.length = X.D.k := length_fnL _ _
  have hbl : X.brL.length = X.D.k := length_fnL _ _
  have hnl : X.nbL.length = X.D.k := length_fnL _ _
  have hpl := X.hR.par_len
  have hbz : X.brL[z.1]'(by wr_omega) = X.flagF X.IsBr z := getElem_eq_of_getD _ (X.getD_brL z)
  sep_step
  by_cases hzb : X.IsBr z
  · have hc : ¬ X.brL[z.1]'(by wr_omega) = 0 := by rw [hbz]; exact fun h => (X.flagF_eq_zero.mp h) hzb
    have hC : ∃ h : z.1 < X.D.k, X.IsCenter z ⟨z.1, h⟩ :=
      ⟨z.2, hz, hzb, fun _ => rfl, fun h => absurd hzb h⟩
    sep_run
  · have hc : X.brL[z.1]'(by wr_omega) = 0 := by rw [hbz]; exact X.flagF_eq_zero.mpr hzb
    sep_step
    sep_for (fun b (c : ℕ) => ⟨[brP, zP, nbP, parP, X.D.k, z.1, c, b], 1 ≤ b ∧ b ≤ X.D.k ∧
        c < X.D.k ∧ ((∃ b', 1 ≤ b' ∧ b' < b ∧ X.IsCK z b') → X.IsCK z c),
      30 * (X.D.k - b) + 5,
      [Assn.list brP X.brL, Assn.list zP X.zL, Assn.list nbP X.nbL, Assn.list parP X.par]⟩) with c
    · obtain ⟨hb1, hck, hinv'⟩ := And.intro hinv (And.intro hinv_2 hinv_3)
      have hbb : X.brL[b]'(by wr_omega) = X.flagF X.IsBr ⟨b, hhi⟩ :=
        getElem_eq_of_getD _ (X.getD_brL ⟨b, hhi⟩)
      have hzz : X.zL[b]'(by wr_omega) = X.flagF X.IsZ ⟨b, hhi⟩ :=
        getElem_eq_of_getD _ (X.getD_zL ⟨b, hhi⟩)
      have hpk : X.par.getD b 0 < X.D.k := X.hR.par_lt ⟨b, hhi⟩
      have hpb : X.par[b]'(by wr_omega) = X.par.getD b 0 := getElem_eq_of_getD _ rfl
      have hnb : X.nbL[X.par[b]'(by wr_omega)]'(by wr_omega) = X.nbL.getD (X.par.getD b 0) 0 :=
        getElem_eq_of_getD _ (by rw [hpb])
      have hiff := X.isCK_iff (z := z) hhi hb1
      have hkeep : ¬ X.IsCK z b → ((∃ b', 1 ≤ b' ∧ b' < b + 1 ∧ X.IsCK z b') → X.IsCK z c) :=
        fun hn ⟨b', h1, h2, h3⟩ => by
          by_cases hbb' : b' = b
          · subst hbb'; exact absurd h3 hn
          · exact hinv' ⟨b', h1, by wr_omega, h3⟩
      have hnew : X.IsCK z b → ((∃ b', 1 ≤ b' ∧ b' < b + 1 ∧ X.IsCK z b') → X.IsCK z b) :=
        fun h _ => h
      by_cases h1 : X.IsBr ⟨b, hhi⟩
      · have hc1 : 0 < X.brL[b]'(by wr_omega) := by rw [hbb]; exact X.flagF_pos.mpr h1
        by_cases h2 : X.IsZ ⟨b, hhi⟩
        · have hc2 : ¬ X.zL[b]'(by wr_omega) = 0 := by
            rw [hzz]; exact fun h => (X.flagF_eq_zero.mp h) h2
          have hk' := hkeep (fun h => (hiff.mp h).2.1 h2)
          clear hkeep hnew hiff hinv' hbb hzz
          sep_run
        · have hc2 : X.zL[b]'(by wr_omega) = 0 := by rw [hzz]; exact X.flagF_eq_zero.mpr h2
          by_cases h3 : X.nbL.getD (X.par.getD b 0) 0 = z.1
          · have hc3 : X.nbL[X.par[b]'(by wr_omega)]'(by wr_omega) = z.1 := by rw [hnb]; exact h3
            have hk' := hnew (hiff.mpr ⟨h1, h2, h3⟩)
            clear hkeep hnew hiff hinv' hbb hzz
            sep_run
          · have hc3 : ¬ X.nbL[X.par[b]'(by wr_omega)]'(by wr_omega) = z.1 := by rw [hnb]; exact h3
            have hk' := hkeep (fun h => h3 (hiff.mp h).2.2)
            clear hkeep hnew hiff hinv' hbb hzz
            sep_run
      · have hc1 : ¬ 0 < X.brL[b]'(by wr_omega) := by
          rw [hbb]; have := X.flagF_eq_zero.mpr h1; wr_omega
        have hk' := hkeep (fun h => h1 (hiff.mp h).1)
        clear hkeep hnew hiff hinv' hbb hzz
        sep_run
    · obtain ⟨hck, hinv'⟩ := And.intro hinv_2 hinv_3
      obtain ⟨b0, hb01, hb0⟩ := X.exists_isCK hz hzb hN
      have hcc : X.IsCK z c := hinv' ⟨b0, hb01, by have := hb0.1; wr_omega, hb0⟩
      obtain ⟨hcl, hcp⟩ := hcc
      have hC : ∃ h : c < X.D.k, X.IsCenter z ⟨c, h⟩ :=
        ⟨hcl, hz, hcp.1, fun h => absurd h hzb, fun _ => hcp⟩
      sep_run

end MinorDecomp

module

public import Mathlib.Computability.Partrec
public import GraphMinor.GM16.Explicit
import GraphMinor.GM12.Primrec
import GraphMinor.GM16.SpanTransport
import GraphMinor.GM17.PasteCuff
import MinorDecomp.Wram.FastArithHook

/-!
# Explicit computable bounds from Graph Minors XVI

This file wraps the upstream explicit bounds of `GraphMinor.GM16.Explicit`
(`theorem_1_3_treeDecomp_bound` and `primrec_theorem_1_3_treeDecomp_bound`) for `K_h`-minor-free
graphs at `h₀ = max 5 h`, `vB = h₀`, `eB = h₀ * (h₀ - 1) / 2`:

1. **Computable parameter functions (`gm16Bound`, `gm16Adh`, `gm16Apex`, `gm16Genus`,
   `gm16Vortices`, `gm16BagOrder`):** Direct projections of
   `GM16.theorem_1_3_treeDecomp_bound (max 5 h) (max 5 h * (max 5 h - 1) / 2)` (with
   `gm16BagOrder h := max 1 (gm16Bound h).2.2.2.2`), proved `Computable` via
   `GM16.primrec_theorem_1_3_treeDecomp_bound`, together with `one_le_gm16BagOrder` and
   `gm16Adh_le_gm16Apex`.
2. **Homeomorphism transport (`isOutgrowthByRings_of_homeomorph`):** Transports
   `GM16.IsOutgrowthByRings S₁ G d r` along a homeomorphism `ψ : S₁ ≃ₜ S₂` to `SurfaceModel a b 0`.
-/

namespace MinorDecomp

open Set Function Topology
open GraphMinor GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM12.PrimrecHelpers
  GraphMinor.GM16
open scoped _root_.Graph

/-! ## 1. Explicit computable structure bounds for `K_h`-minor-free graphs -/

public section

/-- Explicit `(adh, w₀, g, d, r)` tuple from `GM16.theorem_1_3_treeDecomp_bound` at
`h₀ = max 5 h`, `vB = h₀`, `eB = h₀ * (h₀ - 1) / 2`. -/
@[expose] def gm16Bound (h : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let h₀ := max 5 h
  GM16.theorem_1_3_treeDecomp_bound h₀ (h₀ * (h₀ - 1) / 2)

/-- Explicit computable adhesion bound `r(h)`. -/
@[expose] def gm16Adh (h : ℕ) : ℕ :=
  (gm16Bound h).1

/-- Explicit computable apex bound `a(h)`. -/
@[expose] def gm16Apex (h : ℕ) : ℕ :=
  (gm16Bound h).2.1

/-- Explicit computable Euler genus bound `g(h)`. -/
@[expose] def gm16Genus (h : ℕ) : ℕ :=
  (gm16Bound h).2.2.1

/-- Explicit computable vortex count bound `v(h)`. -/
@[expose] def gm16Vortices (h : ℕ) : ℕ :=
  (gm16Bound h).2.2.2.1

/-- Explicit computable vortex bag order bound `w(h) ≥ 1`. -/
@[expose] def gm16BagOrder (h : ℕ) : ℕ :=
  max 1 (gm16Bound h).2.2.2.2

lemma primrec_gm16Bound : Primrec gm16Bound := by
  unfold gm16Bound
  have hh₀ : Primrec (fun h : ℕ => max 5 h) := primrec_max (Primrec.const 5) Primrec.id
  have heB : Primrec (fun h : ℕ => max 5 h * (max 5 h - 1) / 2) :=
    primrec_div (primrec_mul hh₀ (primrec_sub hh₀ (Primrec.const 1))) (Primrec.const 2)
  exact GM16.primrec_theorem_1_3_treeDecomp_bound hh₀ heB

theorem computable_gm16Adh : Computable gm16Adh :=
  (Primrec.fst.comp primrec_gm16Bound).to_comp

theorem computable_gm16Apex : Computable gm16Apex :=
  (Primrec.fst.comp (Primrec.snd.comp primrec_gm16Bound)).to_comp

theorem computable_gm16Genus : Computable gm16Genus :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp primrec_gm16Bound))).to_comp

theorem computable_gm16Vortices : Computable gm16Vortices :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_gm16Bound)))).to_comp

theorem computable_gm16BagOrder : Computable gm16BagOrder :=
  (primrec_max (Primrec.const 1)
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_gm16Bound))))).to_comp

theorem one_le_gm16BagOrder (h : ℕ) : 1 ≤ gm16BagOrder h :=
  le_max_left _ _

theorem gm16Adh_le_gm16Apex (h : ℕ) : gm16Adh h ≤ gm16Apex h := by
  unfold gm16Adh gm16Apex gm16Bound GM16.theorem_1_3_treeDecomp_bound
    GM16.theorem_1_3_treeDecomp_boundOf
  dsimp only
  generalize GM16.theorem_3_1_bound GM07.vModelExplicit (max 5 h) (max 5 h * (max 5 h - 1) / 2) = res
  omega

/-! ## 2. Homeomorphism transport of `IsOutgrowthByRings` -/

/-- Transport `IsOutgrowthByRings` along a homeomorphism `ψ : S₁ ≃ₜ S₂`. -/
theorem isOutgrowthByRings_of_homeomorph {S₁ S₂ : Type} [TopologicalSpace S₁] [TopologicalSpace S₂]
    [T2Space S₁] [T2Space S₂] {α β : Type*} {G : _root_.Graph α β} {d r : ℕ}
    (ψ : S₁ ≃ₜ S₂) (h : IsOutgrowthByRings S₁ G d r) :
    IsOutgrowthByRings S₂ G d r := by
  obtain ⟨G', G₀, hiso, k, Δ, G_ring, t, ν, edgeOf, hk, hG₀, hGring, hV, hE,
    hinj, hlink, hloop, hinter, hinc, hdisc, hdisj, hΔe, hΔv, hbdEq, hord, hrr,
    hinterV, hdisjE, hdisjR⟩ := h
  have hdiscBd : ∀ i, discBd (ψ '' Δ i) = ψ '' discBd (Δ i) := fun i =>
    GM17.discBd_image ψ.isEmbedding (Δ i)
  refine ⟨G', G₀, hiso, k, fun i => ψ '' Δ i, G_ring, t, ψ ∘ ν, fun e => ψ '' edgeOf e,
    hk, hG₀, hGring, hV, hE, ψ.injective.comp_injOn hinj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hrr, hinterV, hdisjE, hdisjR⟩
  · intro e he u v hl hne
    exact GM20.Draw.image_isLineWithEnds ψ (hlink e he u v hl hne)
  · intro e he v hl
    obtain ⟨⟨g⟩, hmem⟩ := hloop e he v hl
    exact ⟨⟨g.trans (ψ.image _)⟩, mem_image_of_mem ψ hmem⟩
  · intro e he f hf hef x hx
    rw [← image_inter ψ.injective] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hinter e he f hf hef hy
    exact ⟨v, hv, rfl⟩
  · intro e he v hv hmem
    obtain ⟨y, hy, hyEq⟩ := hmem
    exact hinc e he v hv (ψ.injective hyEq ▸ hy)
  · intro i
    exact GM16.isClosedDisc_image ψ (hdisc i)
  · intro i j hij
    exact Set.disjoint_image_of_injective ψ.injective (hdisj i j hij)
  · intro i e he x hx
    rw [← image_inter ψ.injective] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hΔe i e he hy
    exact ⟨v, hv, rfl⟩
  · intro i v hv hmem
    rw [hdiscBd i]
    obtain ⟨y, hy, hyEq⟩ := hmem
    exact mem_image_of_mem ψ (hΔv i v hv (ψ.injective hyEq ▸ hy))
  · intro i
    ext v
    simp only [mem_ofPred_eq, hdiscBd i, Function.comp_apply, ψ.injective.mem_set_image]
    have := congrArg (v ∈ ·) (hbdEq i)
    simpa using this
  · intro i
    obtain ⟨Ω, hbar, hcw, ⟨⟨g⟩, φ, hag⟩⟩ := hord i
    refine ⟨Ω, hbar, hcw, ?_, ?_⟩
    · rw [hdiscBd i]; exact ⟨g.trans (ψ.image _)⟩
    · let φ' : Circle ≃ₜ ↑(discBd (ψ '' Δ i)) :=
        φ.trans ((ψ.image (discBd (Δ i))).trans (Homeomorph.setCongr (hdiscBd i).symm))
      refine ⟨φ', ?_⟩
      obtain ⟨h1, h2⟩ := hag
      refine ⟨fun x hx => ?_, fun v₁ v₂ v₃ hcyc => ?_⟩
      · rw [hdiscBd i]; exact mem_image_of_mem ψ (h1 x hx)
      · obtain ⟨t₁, t₂, t₃, ht12, ht23, ht31, he1, he2, he3⟩ := h2 v₁ v₂ v₃ hcyc
        refine ⟨t₁, t₂, t₃, ht12, ht23, ht31, ?_, ?_, ?_⟩
        · exact congrArg ψ he1
        · exact congrArg ψ he2
        · exact congrArg ψ he3

end

end MinorDecomp

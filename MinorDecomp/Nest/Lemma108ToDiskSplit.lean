module

public import MinorDecomp.Nest.Lemma108LiftFan
public import MinorDecomp.Nest.Lemma108Statement
public import MinorDecomp.Nest.DiskSplitHyp
import MinorDecomp.Wram.FastArithHook

/-!
# `DiskSplitHyp` from Lemma 10.8

Lemma 10.8 as the paper states it (`Lemma108Statement`) gives the weaker interface `DiskSplitHyp`
that the program of Lemma 10.2 uses (`Lemma108Statement.toDiskSplitHyp`).

For each child, the child and its continuations are its hole and its legs (`Lemma108Out.contV`).
A set of child vertices lifts to its image inside the supported region together with the legs of
the child radial paths whose society ends it contains (`Lemma108Out.liftV`). Transactions, crosses
and fans of a child lift along these sets (`Lemma108Out.lift_tx`, `Lemma108Out.lift_cross`,
`Lemma108Out.lift_fan`). The witness of `DiskSplitHyp` keeps the parts of the witness of Lemma 10.8
that do not mention the gaps.
-/

namespace MinorDecomp

@[expose] public section

namespace Lemma108Out

variable {B x : ℕ} {S : Society} {t : ℕ} {cyl : BankedCylinder S t} {ht : 2 ≤ t} {hx : 1 ≤ x}
  {u : ℕ} {π : Equiv.Perm (Fin u)} {M : ℕ} (out : Lemma108Out B x cyl ht hx π M)

/-- The child and its continuations lie in both children and their continuations. -/
theorem contV_sub_all (c : Fin 2) :
    out.contV c ⊆ (out.V 0 ∪ {v | ∃ idx, v ∈ (out.legs 0 idx).verts}) ∪
      (out.V 1 ∪ {v | ∃ idx, v ∈ (out.legs 1 idx).verts}) := by
  fin_cases c
  · exact Set.subset_union_left
  · exact Set.subset_union_right

/-- **The child witness of `DiskSplitHyp` for child `c`**, from the output of Lemma 10.8. -/
theorem childWitness (hS : S.sites.Nodup) (hx2 : 2 ≤ x) (c : Fin 2) (ht2 : 2 ≤ t)
    (hx1 : 1 ≤ x) :
    DiskSplitChildWitness (B := B) ht2 hx1 cyl (out.cylc c) (out.rMap c) (out.bMap c) := by
  refine ⟨out.contV c, out.liftV c, out.liftV_sub_contV c, fun _ _ h => out.liftV_mono c h,
    fun _ _ h => out.liftV_disj c h, ?_, ?_, ?_, ?_⟩
  · intro q Q₁ Q₂ sel _ htx hcr hcot
    exact out.lift_tx hS hx2 c q Q₁ Q₂ sel htx hcr hcot
  · intro cw
    exact out.lift_cross hS hx2 c cw
  · intro x' fw
    exact out.lift_fan c fw hS hx2
  · rcases out.witness c with ⟨cw, -, -, -, -, h1, h2⟩ | ⟨fw, -, h1, h2, h3, h4, h5, h6, -, -⟩
    · exact Or.inl ⟨cw, h1, h2⟩
    · exact Or.inr ⟨fw, fun i => (h1 i).mono_right (out.contV_sub_all c), h2, h3, h4, h5, h6⟩

end Lemma108Out

/-- **`DiskSplitHyp` from Lemma 10.8 as the paper states it.** The deletions, the children, the
disk and the child cylinders are those of Lemma 10.8. The boundary maps are injective since they are
monotone (`Lemma108Out.bank_order`). Each child witness comes from `Lemma108Out.childWitness`. -/
def Lemma108Statement.toDiskSplitHyp (h : Lemma108Statement) : DiskSplitHyp where
  m := h.m
  hm_comp := h.hm_comp
  hm_div32 := h.hm_div32
  hm_ge := h.hm_ge
  split := by
    intro p B x hp hB hxe hxg S hS hK cyl hcross Q π u htx hcr hlen hπ hpairs hcot
    obtain ⟨out⟩ := h.split hp hB hxe hxg hS hK cyl hcross Q π htx hcr hlen hπ hpairs hcot
    have hm128 : 128 ≤ h.m p B := le_trans (le_max_left _ _) (h.hm_ge p B hp hB)
    have hx2 : 2 ≤ x := by wr_omega
    exact ⟨out.Z, out.Sc 0, out.Sc 1, out.V 0, out.E 0, out.V 1, out.E 1, out.Ω 0, out.Ω 1,
      out.emb 0, out.emb 1, out.disk, out.cylc 0, out.cylc 1, out.Z_card, out.Z_nonsociety,
      out.valid 0, out.valid 1, out.rMap 0, out.bMap 0, out.rMap 1, out.bMap 1,
      out.rMap_injective 0, out.bMap_injective 0, out.rMap_injective 1, out.bMap_injective 1,
      out.childWitness hS.2.1 hx2 0 _ _, out.childWitness hS.2.1 hx2 1 _ _⟩

end

end MinorDecomp

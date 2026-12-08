module

public import MinorDecomp.Nest.DiskPaste
public import MinorDecomp.Nest.Lemma107PlanarCore
public import MinorDecomp.Nest.SphereSplitHost
import Mathlib.Data.List.FinRange
import MinorDecomp.Wram.FastArithHook

/-!
# Generic `TwoHoleDisk` Builder (`TwoHoleDiskBuild`)

Given a valid sphere `NodeMap` `M` (`χ = 2`) with outer face `outer`, two opening faces
`f_open₁, f_open₂`, refined ordinary surface cells `surfCells`, two vertex-disjoint simple cycles
`Γ₁, Γ₂` separating `f_open₁, f_open₂` from `outer` and from each other, and a disjoint partition
of the surviving graph `(V, E)` into `(V₁, E₁)`, `(V₂, E₂)`, isolated cell `(V_iso, E_iso)`, and
the outer surface cells, cuts `M` along `Γ₁` and `Γ₂` (keeping `outer`), installs a free monogon
face for `(V_iso, E_iso)` via `addFreeZeroPortFace`, reverses `Ω₂` on `hole₂`, and returns
`TwoHoleDisk G V E Ω V₁ E₁ Ω₁ V₂ E₂ Ω₂`.
-/

namespace MinorDecomp

public section

/-- Any flag `x` on a cycle `Γ` of a valid `NodeMap` shares its vertex with some flag `w ∈ Γ`. -/
theorem exists_sameVertex_of_onCycle {M : NodeMap} (hM : M.IsValid) {Γ : List (Fin M.F)}
    (hΓ : M.IsCycle Γ) {x : Fin M.F} (hon : M.OnCycle Γ x) :
    ∃ w ∈ Γ, M.SameVertex w x := by
  obtain ⟨c, hcΓ, hse⟩ := hon
  have hnext : ∃ w ∈ Γ, M.SameVertex w (M.t0 c) := by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hcΓ
    exact ⟨Γ[(idx + 1) % Γ.length]'(Nat.mod_lt _ hΓ.1), List.getElem_mem _, (hΓ.2.2.2 ⟨idx, hidx⟩).symm⟩
  rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
  · exact ⟨c, hcΓ, h ▸ M.toMap.sameVertex_refl _⟩
  · exact h ▸ hnext
  · exact ⟨c, hcΓ, h ▸ M.toMap.sameVertex_t2 _⟩
  · obtain ⟨w, hw, hvw⟩ := hnext
    exact ⟨w, hw, h ▸ hvw.trans (by rw [hM.1.t0_t2]; exact M.toMap.sameVertex_t2 _)⟩

end

public section

end

end MinorDecomp

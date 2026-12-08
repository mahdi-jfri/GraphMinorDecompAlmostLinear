module

public import MinorDecomp.Dyn.AnnotatedTD
import MinorDecomp.Wram.FastArithHook

/-!
# Unique appendix ancestors (`[Dyn2023, §3]`)

Prefix-rebuilding updates of `[Dyn2023, §3]` (`arXiv:2304.01744v1`) replace a prefix `W` of a
rooted tree and keep the subtrees below it. This
file proves the fact about these subtrees that the rest of the development uses: for a nonempty
prefix `W`, every node `v ∉ W` has a unique ancestor in the set of appendices `App(W)`
(`RootedTree.exists_unique_appendix_ancestor`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD (AnnotatedTD)

/-! ## Prefix and appendix helpers on `RootedTree` -/

namespace RootedTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every node outside a nonempty prefix `W` has a unique ancestor in `App(W)`. -/
theorem exists_unique_appendix_ancestor (T : RootedTree V) {W : Finset V}
    (hpref : T.IsPrefix W) (hne : W.Nonempty) {v : V} (hv : v ∉ W) :
    ∃! a : V, a ∈ T.appendices W ∧ T.Ancestor a v := by
  have hroot : T.root ∈ W := T.root_mem_of_isPrefix_nonempty hpref hne
  -- Existence by induction on `T.depth v`.
  have hex : ∀ d : ℕ, ∀ x : V, T.depth x = d → x ∉ W →
      ∃ a : V, a ∈ T.appendices W ∧ T.Ancestor a x := by
    intro d
    induction d with
    | zero =>
      intro x hdx hxW
      rw [(T.depth_eq_zero_iff).mp hdx] at hxW
      exact absurd hroot hxW
    | succ d ih =>
      intro x hdx hxW
      have hne_root : x ≠ T.root := fun h => by rw [h, T.depth_root] at hdx; omega
      cases hp : T.parent x with
      | none => exact absurd (T.parent_eq_none_iff.mp hp) hne_root
      | some p =>
        by_cases hpW : p ∈ W
        · exact ⟨x, (T.mem_appendices_iff).mpr ⟨hxW, p, hpW, hp⟩, T.ancestor_refl x⟩
        · have hdp : T.depth p = d := by have := T.depth_eq_succ_of_parent hp; omega
          obtain ⟨a, haApp, haAnc⟩ := ih p hdp hpW
          exact ⟨a, haApp, T.ancestor_trans haAnc (T.ancestor_of_parent hp)⟩
  obtain ⟨a, haApp, haAnc⟩ := hex (T.depth v) v rfl hv
  refine ⟨a, ⟨haApp, haAnc⟩, fun b ⟨hbApp, hbAnc⟩ => ?_⟩
  by_contra hba
  rcases T.ancestor_total haAnc hbAnc with hab | hba'
  · obtain ⟨hbnotW, pb, hpbW, hpb⟩ := (T.mem_appendices_iff).mp hbApp
    have hapb : T.Ancestor a pb := T.ancestor_parent_of_ne hab (Ne.symm hba) hpb
    exact ((T.mem_appendices_iff).mp haApp).1 (T.ancestor_mem_of_isPrefix hpref hpbW hapb)
  · obtain ⟨hanotW, pa, hpaW, hpa⟩ := (T.mem_appendices_iff).mp haApp
    have hbpa : T.Ancestor b pa := T.ancestor_parent_of_ne hba' hba hpa
    exact ((T.mem_appendices_iff).mp hbApp).1 (T.ancestor_mem_of_isPrefix hpref hpaW hbpa)

end RootedTree

section Semantics

variable {V P' : Type*} [Fintype V] [DecidableEq V] [Fintype P'] [DecidableEq P']

end Semantics

end MinorDecomp.Dyn

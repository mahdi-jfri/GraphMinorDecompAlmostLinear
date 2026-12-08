module

public import MinorDecomp.Folio.Contract
import MinorDecomp.Wram.FastArithHook

/-!
# The unrooted request of the decomposition driver

Theorem 2.1 first queries the full graph for a single allowed row. This row is
the target with no names. A hit gives the lists in a minor model, and a miss
excludes every minor model of the target.
-/

@[expose] public section

namespace MinorDecomp

/-- The allowed pattern for the unrooted request of Theorem 2.1 (Section 5,
first step of the proof). Every vertex of the target is unnamed. -/
def unrootedRow (H : Graph) : ConcreteRow :=
  ⟨H, List.replicate H.n []⟩

theorem unrootedRow_valid {H : Graph} (hH : H.IsSimple) :
    (unrootedRow H).IsValid 0 := by
  have hlabel (u : ℕ) (hu : u < H.n) : (unrootedRow H).labels.getD u [] = [] := by
    have hlt : u < (unrootedRow H).labels.length := by simpa [unrootedRow] using hu
    rw [List.getD_eq_getElem _ _ hlt]
    simp [unrootedRow]
  refine ⟨hH, by simp [unrootedRow], ?_, ?_⟩
  · intro u hu
    rw [hlabel u hu]
    simp
  · intro u hu v hv _
    rw [hlabel u hu, hlabel v hv]
    simp

theorem unrootedRow_detail (H : Graph) : (unrootedRow H).detail = H.n := by
  have hlabel (u : ℕ) (hu : u ∈ List.range H.n) :
      ((unrootedRow H).labels.getD u []).isEmpty = true := by
    have hlt : u < (unrootedRow H).labels.length := by simpa [unrootedRow] using hu
    rw [List.getD_eq_getElem _ _ hlt]
    simp [unrootedRow]
  unfold ConcreteRow.detail
  change ((List.range H.n).filter _).length = H.n
  rw [List.filter_eq_self.mpr hlabel, List.length_range]

private theorem coe_listFinset (xs : List ℕ) :
    (xs.toFinset : Set ℕ) = {x | x ∈ xs} := by
  ext x
  exact List.mem_toFinset

/-- A returned witness for the unrooted query gives the branch lists and
original joining edge IDs of the minor model in Theorem 2.1. -/
theorem unrootedWitness_isModel {H G : Graph} {W : RowWitness} (hH : H.IsSimple)
    (hW : W.IsValid G [] (unrootedRow H)) :
    (MinorModel.mk W.branches W.joinEdges).IsModel H G := by
  let M := RowWitness.toRowModel (by simp : ([] : List ℕ).Nodup) (unrootedRow_valid hH) hW
  refine ⟨hW.1, hW.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    exact M.branch_subset ⟨u, hu⟩ v (List.mem_toFinset.mpr hv)
  · intro u hu
    have hconn := M.branch_connected ⟨u, hu⟩
    change G.IsConnectedSet ((W.branches.getD u []).toFinset : Set ℕ) at hconn
    rwa [coe_listFinset] at hconn
  · intro u hu v hv hne
    rw [Set.disjoint_left]
    intro x hx hy
    exact Finset.disjoint_left.mp
      (M.branch_disjoint ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Fin.val h)))
      (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  · intro j
    obtain ⟨h, a, ha, b, hb, hj⟩ := hW.2.2.2.2.2 j
    exact ⟨h, a, List.mem_toFinset.mp ha, b, List.mem_toFinset.mp hb, hj⟩

/-- A minor model of the target is a positive unrooted row, so a miss in the
single-row query of Theorem 2.1 certifies exclusion. -/
theorem unrootedRow_hasModel {H G : Graph} (hH : H.IsSimple) (hm : H.HasMinor G) :
    ((unrootedRow H).toRow [] (by simp) (unrootedRow_valid hH)).HasModel G := by
  obtain ⟨M, _, _, hv, hc, hd, hj⟩ := hm
  refine ⟨{ branch := fun u => (M.branch.getD u []).toFinset
            branch_subset := fun u v h => hv u u.isLt v (List.mem_toFinset.mp h)
            branch_connected := ?_
            branch_disjoint := ?_
            branch_inter_names := ?_
            has_join := ?_ }⟩
  · intro u
    rw [coe_listFinset]
    exact hc u u.isLt
  · intro u v hne
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Set.disjoint_left.mp (hd u u.isLt v v.isLt (fun h => hne (Fin.ext h)))
      (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  · intro u
    change (M.branch.getD u []).toFinset ∩ (List.toFinset []) =
      (((unrootedRow H).labels.getD u []).map fun _ => 0).toFinset
    have hlt : u.val < (unrootedRow H).labels.length := by simpa [ConcreteRow.toRow, unrootedRow] using u.isLt
    rw [List.getD_eq_getElem _ _ hlt]
    simp [unrootedRow]
  · intro u v h
    obtain ⟨_, e, he, huv⟩ := h
    obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hi, a, ha, b, hb, hadj⟩ := hj ⟨j, hjlt⟩
    rcases huv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨⟨M.edge.getD j 0, hi⟩, a, List.mem_toFinset.mpr (h₁ ▸ ha),
        b, List.mem_toFinset.mpr (h₂ ▸ hb), hadj⟩
    · exact ⟨⟨M.edge.getD j 0, hi⟩, b, List.mem_toFinset.mpr (h₂ ▸ hb),
        a, List.mem_toFinset.mpr (h₁ ▸ ha), hadj.symm⟩

/-- The hit and miss cases of the unrooted request in the proof of Theorem 2.1. -/
theorem unrootedQuery_correct {H G : Graph} (hH : H.IsSimple)
    {res : Option (ConcreteRow × RowWitness)}
    (h : RootedQueryResult G [] (by simp) [unrootedRow H] res) :
    (res = none → ¬ H.HasMinor G) ∧
      (∀ R W, res = some (R, W) → (MinorModel.mk W.branches W.joinEdges).IsModel H G) := by
  cases res with
  | none =>
    refine ⟨?_, by simp⟩
    intro _ hm
    exact h (unrootedRow H) (by simp) (unrootedRow_valid hH) (unrootedRow_hasModel hH hm)
  | some p =>
    obtain ⟨R, W⟩ := p
    obtain ⟨hR, hW⟩ := h
    have hEq : R = unrootedRow H := List.mem_singleton.mp hR
    refine ⟨by simp, ?_⟩
    intro R' W' he
    cases he
    exact unrootedWitness_isModel hH (hEq ▸ hW)

end MinorDecomp

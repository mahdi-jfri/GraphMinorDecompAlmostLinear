module

public import MinorDecomp.Lean.DownWLInv
public import MinorDecomp.Lean.DownWLSplitNode
import MinorDecomp.Lean.DownWLSplitMath
import MinorDecomp.Lean.DownWLTorso
import MinorDecomp.Lean.SBDSplitFamily
import MinorDecomp.Wram.FastArithHook

/-!
# The output of Case 3 for the invariant of Lemma 9.9

`dwSplitNode` (Case 3 of Lemma 9.9) returns the parts `D` of Lemma 9.6 and, with two or more
parts, the split of Lemma 8.3 by them (`SplitFamilyPost`). This file turns this output into the
hypotheses of `DwMid.split`:

* the split is the chain of the single splits by the parts of size at least two, in order
  (`csrBigParts_pwEnds`);
* the adhesion size stays at most `2k`, since each part has order at most `λ(A) ≤ adhsize`, with
  `A` the hyperedges of the torso below the parent (`dw_split_adh`);
* there are at most `2^{λ(A)} ≤ 2^{2k}` parts (`dw_parts_le`).
-/

public section

namespace MinorDecomp

open DownWL

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- The parts of size at least two of the offsets `pwEnds`, in order. -/
lemma csrBigParts_pwEnds (D : List (List ℕ)) :
    csrBigParts (0 :: pwEnds 0 D) D.flatten D.length = D.filter fun C => 2 ≤ C.length := by
  unfold csrBigParts
  have hcongr : ∀ j ∈ List.range D.length,
      csrSlice (0 :: pwEnds 0 D) D.flatten j = D.getD j [] := fun j hj =>
    csrSlice_pwEnds D (List.mem_range.mp hj)
  rw [List.filter_congr (fun j hj => by rw [hcongr j hj]), List.map_congr_left (fun j hj => by
    rw [hcongr j (List.mem_of_mem_filter hj)])]
  have hD : (List.range D.length).map (fun j => D.getD j []) = D := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h2]
  conv_rhs => rw [← hD]
  rw [List.filter_map]
  rfl

/-- The hyperedges of the torso of `y` below its parent have order at most the adhesion size. -/
lemma lam_childArena_le (hVA : S.ValidAdh G) (y : S.ActiveNode) (hyr : y.1 ≠ S.root)
    (hyl : S.nIsLeaf.getD y.1 0 = 0) :
    S.hg.toHGraph.lam (S.childArena y.1).toFinset ≤ hVA.1.toSBD.adhSize := by
  have hV := hVA.1
  have ht : 2 ≤ S.activeTree.degree y := hV.two_le_degree' y hyl
  obtain ⟨hp0, -, -, -, hcA, hpT, -, -⟩ := hV.childArena_facts y hyr ht
  rw [hcA]
  exact arena_lam_sdiff_le hVA ht hpT

/-- **The number of parts** is at most `2^{2k}`. -/
lemma dw_parts_le {k : ℕ} (hVA : S.ValidAdh G) (hadh : ∀ hV : S.Valid G, hV.toSBD.adhSize ≤ 2 * k)
    (y : S.ActiveNode) (hyr : y.1 ≠ S.root) (hyl : S.nIsLeaf.getD y.1 0 = 0)
    {D : List (List ℕ)} (hD : D.length ≤ 2 ^ S.hg.toHGraph.lam (S.childArena y.1).toFinset) :
    D.length ≤ 2 ^ (2 * k) :=
  hD.trans (Nat.pow_le_pow_right (by wr_omega)
    ((lam_childArena_le hVA y hyr hyl).trans (hadh hVA.1)))

/-- **The adhesion size after the split** stays at most `2k`: each new adhesion is the boundary
of a part, of order at most `λ(A) ≤ adhsize`. -/
lemma dw_split_adh {k : ℕ} {x : DwSplitIn} {D : List (List ℕ)} {S' : SBDState}
    {nodeOut' : List ℕ} (hVA : x.S.ValidAdh x.G)
    (hadh : ∀ hV : x.S.Valid x.G, hV.toSBD.adhSize ≤ 2 * k)
    (hy : x.y < x.S.capN) (hya : x.S.nActive.getD x.y 0 = 1)
    (hyl : x.S.nIsLeaf.getD x.y 0 = 0) (hyr : x.y ≠ x.S.root)
    (hperm : D.flatten.Perm (x.S.childArena x.y))
    (hlam : ∀ C ∈ D, x.S.hg.toHGraph.lam C.toFinset ≤
      x.S.hg.toHGraph.lam (x.S.childArena x.y).toFinset)
    (hpost : SplitFamilyPost (dwFam x D) S' nodeOut') :
    ∀ hV' : S'.Valid x.G, hV'.toSBD.adhSize ≤ 2 * k := by
  classical
  intro hV'
  have hV := hVA.1
  let yN : x.S.ActiveNode := ⟨x.y, hy, hya⟩
  have ht : 2 ≤ x.S.activeTree.degree yN := hV.two_le_degree' yN hyl
  obtain ⟨nodeOf, hfam, -⟩ := hpost.isSplitFamily hV hy hya ht
  have key := hfam.adhSize_eq
  have hA := lam_childArena_le hVA yN hyr hyl
  obtain ⟨hp0, -, -, -, hcA, -, -, -⟩ := hV.childArena_facts yN hyr ht
  have hsub : ∀ e ∈ D.flatten, e ∈ x.S.torsoEdgeSet x.y := by
    intro e he
    have h1 : e ∈ (x.S.childArena x.y).toFinset := List.mem_toFinset.mpr (hperm.subset he)
    rw [hcA] at h1
    exact (Finset.mem_sdiff.mp h1).1
  have heq : hV'.toSBD.adhSize = hpost.validAdh'.1.toSBD.adhSize := rfl
  rw [heq, key]
  refine max_le (hadh hV) (Finset.sup_le fun C hC => ?_)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨hi1, -⟩ := Finset.mem_filter.mp hi
  have hiD : i < D.length := by simpa [dwFam] using hi1
  have hslice : csrSlice (0 :: pwEnds 0 D) D.flatten i = D.getD i [] := csrSlice_pwEnds D hiD
  have hCi : D.getD i [] ∈ D := by
    rw [List.getD_eq_getElem _ _ hiD]; exact List.getElem_mem hiD
  have hCsub : (D.getD i []).toFinset ⊆ x.S.torsoEdgeSet x.y := fun e he =>
    hsub e (List.mem_flatten.mpr ⟨_, hCi, List.mem_toFinset.mp he⟩)
  have hlamC := (arena_bd_image_eq_torso_bd hVA ht hCsub).2.2.2.1
  change (hV.toSBD.torso yN).lam ((csrSlice (0 :: pwEnds 0 D) D.flatten i).toFinset.image
    (arenaEdgeNbr hV yN ht)) ≤ 2 * k
  rw [hslice]
  have h1 : x.S.hg.toHGraph.lam (D.getD i []).toFinset ≤ 2 * k := ((hlam _ hCi).trans hA).trans (hadh hV)
  exact (le_of_eq hlamC.symm).trans h1

end SBDState

end MinorDecomp

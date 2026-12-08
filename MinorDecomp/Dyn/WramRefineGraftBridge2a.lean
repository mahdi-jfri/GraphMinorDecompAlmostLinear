module

public import MinorDecomp.Dyn.WramRefineGraftBridge1
public import MinorDecomp.Dyn.WramRefineGraftComp1
public import MinorDecomp.Dyn.WramRefineGraftPot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 1 → `refGraftUnits` & Phase 2a → `refGraftUnitIface` Bridge (`WramRefineGraftBridge2a`)

Bridges the Phase 1 and Phase 2a pure WRAM models to the combinatorial objects of
`WramRefineGraftMath`, `Exploration`, and `WramRefineGraftPot`:

* **Section 1 (Sorted-list uniqueness helper):** any strictly increasing list (`Pairwise (· < ·)`)
  with the same elements as a `Finset ℕ` `S` equals `S.sort (· ≤ ·)`.
* **Section 2 (Phase 1 → `explorationGraph` and `refGraftUnits`):**
  - `RefGraftPhase1Out`: bundles the Phase 1 output lists together with the canonical
    bijection `eUnit : Fin numComps ≃ refGraftUnits G VG D Tpref X` and exact `mapV`, `inBlk`,
    `edgeU`/`edgeV`, `compId`, `isUnb`, and `blkOfCid` characterizations.
  - `refGraft_phase1_spec`: derives `RefGraftPhase1Out` from `refGraft_bfsPrefix_spec`,
    `refGraft_assignIds_spec`, `refGraft_collectGEdges_spec`, `refGraft_emitHxEdges_spec`,
    `refGraft_addBlkEdges_spec`, `refGraftBuildCSRModel_spec`, and `refGraft_bfsComps_spec`.
* **Section 3 (Phase 2a → `refGraftUnitIface`):**
  - `refGraft_phase2a_spec`: proves `refGraftComputeIfacesModel` writes the exact sorted list
    `(refGraftUnitIface G VG D Tpref X (eUnit cid)).sort (· ≤ ·)` for every `cid < numComps`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 1: Strictly Increasing List Equals `Finset.sort` -/

/-- Any strictly increasing list (`Pairwise (· < ·)`) whose elements are precisely `S : Finset ℕ`
is equal to `S.sort (· ≤ ·)`. -/
lemma refGraft_eq_finset_sort_of_pairwise {l : List ℕ} {S : Finset ℕ}
    (hpw : l.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l ↔ x ∈ S) :
    l = S.sort (· ≤ ·) := by
  have h1 : ∀ a b : List ℕ, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
      (∀ x, x ∈ a ↔ x ∈ b) → a = b := by
    intro a; induction a with
    | nil =>
      intro b _ _ hm
      cases b with
      | nil => rfl
      | cons y ys =>
        have : y ∈ ([] : List ℕ) := (hm y).mpr (by simp)
        cases this
    | cons x xs ih =>
      intro b ha hb hm
      cases b with
      | nil =>
        have : x ∈ ([] : List ℕ) := (hm x).mp (by simp)
        cases this
      | cons y ys =>
        have ⟨hx_lt, hxs⟩ := List.pairwise_cons.mp ha
        have ⟨hy_lt, hys⟩ := List.pairwise_cons.mp hb
        have hxy : x = y := by
          have hx_in : x = y ∨ x ∈ ys := List.mem_cons.mp ((hm x).mp (by simp))
          have hy_in : y = x ∨ y ∈ xs := List.mem_cons.mp ((hm y).mpr (by simp))
          rcases hx_in with h | h
          · exact h
          · rcases hy_in with h' | h'
            · exact h'.symm
            · have := hx_lt y h'; have := hy_lt x h; wr_omega
        subst hxy
        congr 1
        refine ih ys hxs hys fun z => ?_
        have hz := hm z
        simp only [List.mem_cons] at hz
        constructor
        · intro hzx
          have hne : z ≠ x := by have := hx_lt z hzx; wr_omega
          rcases hz.mp (Or.inr hzx) with rfl | hzy
          · exact absurd rfl hne
          · exact hzy
        · intro hzy
          have hne : z ≠ x := by have := hy_lt z hzy; wr_omega
          rcases hz.mpr (Or.inr hzy) with rfl | hzx
          · exact absurd rfl hne
          · exact hzx
  have hpwS : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·)) i j hi hj hij
    have hne : (S.sort (· ≤ ·))[i]'hi ≠ (S.sort (· ≤ ·))[j]'hj := fun h => by
      have hfin := List.nodup_iff_injective_getElem.mp (Finset.sort_nodup S (· ≤ ·))
        (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
      have hval := congrArg Fin.val hfin; dsimp only at hval; wr_omega
    wr_omega
  exact h1 l (S.sort (· ≤ ·)) hpw hpwS fun x => (hmem x).trans (Finset.mem_sort (· ≤ ·)).symm

/-! ## Section 2: Phase 1 → `explorationGraph` and `refGraftUnits` -/

section RefGraftPhase1Bridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Semantic summary of the Phase 1 WRAM outputs for `(AT, G, VG, Tpref, X)`:
connects `expOrd`, `(numV, mapV, vOf)`, `(nEdges, edgeU, edgeV)`, `(inBlk)`, and
`(numComps, compId, isUnb, blkOfCid)` to `exploration`, `blockages`, `explorationGraph`,
and `refGraftUnits`. -/
structure RefGraftPhase1Out (G : SimpleGraph ℕ) (VG : Finset ℕ) (AT : AnnotatedTD V)
    (Tpref : Finset V) (X : Finset ℕ) (n B cap nTot nBlk : ℕ) (nid : V → ℕ)
    (blkL : List ℕ) where
  expOrd : List ℕ
  numV : ℕ
  mapV : List ℕ
  vOf : List ℕ
  nEdges : ℕ
  edgeU : List ℕ
  edgeV : List ℕ
  inBlk : List ℕ
  numComps : ℕ
  compId : List ℕ
  isUnb : List ℕ
  blkOfCid : List ℕ
  hnTot : nTot = (exploration G VG AT.toRootedTD Tpref X).card
  hexp_nd : (expOrd.take nTot).Nodup
  hexp_mem : ∀ s, s ∈ expOrd.take nTot ↔ ∃ x ∈ exploration G VG AT.toRootedTD Tpref X, nid x = s
  hexp_topDown : ∀ i j, i < nTot → j < nTot → ∀ x y : V,
    expOrd.getD i 0 = nid x → expOrd.getD j 0 = nid y → AT.tree.parent y = some x → i < j
  hnumV_le : numV ≤ nTot * B
  hmapV_len : mapV.length = n
  hvOf_len : nTot * B ≤ vOf.length
  hvOf_spec : ∀ id < numV, vOf.getD id 0 ∈ AT.toRootedTD.bags (exploration G VG AT.toRootedTD Tpref X) \ X ∧
    vOf.getD id 0 < n ∧ mapV.getD (vOf.getD id 0) 0 = id + 1
  hmapV_pos_iff : ∀ v < n, 0 < mapV.getD v 0 ↔
    v ∈ AT.toRootedTD.bags (exploration G VG AT.toRootedTD Tpref X) \ X
  hmapV_inv : ∀ v < n, 0 < mapV.getD v 0 →
    mapV.getD v 0 - 1 < numV ∧ vOf.getD (mapV.getD v 0 - 1) 0 = v
  hnEdges_le : nEdges ≤ nTot * (B * B)
  hedge_spec : ∀ u v, (∃ e < nEdges, edgeU.getD e 0 = u ∧ edgeV.getD e 0 = v) ↔
    u < v ∧ ∃ x ∈ exploration G VG AT.toRootedTD Tpref X, s(u, v) ∈ AT.edges x
  hinBlk_len : inBlk.length = cap
  hinBlk_zero : ∀ s < cap, (∀ bIdx < nBlk, blkL.getD bIdx 0 ≠ s) → inBlk.getD s 0 = 0
  hinBlk_set : ∀ bIdx < nBlk, inBlk.getD (blkL.getD bIdx 0) 0 = bIdx + 1
  hnumComps_le : numComps ≤ numV + nBlk
  hcompId_len : compId.length = numV + nBlk
  hisUnb_len : isUnb.length = numV + nBlk
  hblkOfCid_len : blkOfCid.length = numV + nBlk
  hcompId_lt : ∀ u < numV + nBlk, compId.getD u (numV + nBlk) < numComps
  eUnit : Fin numComps ≃ { u // u ∈ refGraftUnits G VG AT.toRootedTD Tpref X }
  hisUnb_iff : ∀ cid (hcid : cid < numComps),
    isUnb.getD cid 0 = 1 ↔ ∃ C, (eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C
  hisUnb_zero_iff : ∀ cid (hcid : cid < numComps),
    isUnb.getD cid 0 = 0 ↔
      ∃ b, (eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.blocked b ∧
        blkOfCid.getD cid 0 < nBlk ∧ blkL.getD (blkOfCid.getD cid 0) 0 = nid b ∧
        compId.getD (numV + blkOfCid.getD cid 0) (numV + nBlk) = cid
  hisUnb_bool : ∀ cid < numComps, isUnb.getD cid 0 = 1 ∨ isUnb.getD cid 0 = 0
  hunb_vert_iff : ∀ cid (hcid : cid < numComps) (C : Finset ℕ),
    (eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
    ∀ v ∈ AT.toRootedTD.bags (exploration G VG AT.toRootedTD Tpref X) \ X,
      v ∈ C ↔ compId.getD (mapV.getD v 0 - 1) (numV + nBlk) = cid
  hunb_blk_iff : ∀ cid (hcid : cid < numComps) (C : Finset ℕ),
    (eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
    ∀ bIdx < nBlk, ∀ b : V, blkL.getD bIdx 0 = nid b →
      (b ∈ assocBlockages G VG AT.toRootedTD Tpref X C ↔
        compId.getD (numV + bIdx) (numV + nBlk) = cid)
  hblk_comp_iff : ∀ cid (hcid : cid < numComps) (b : V),
    (eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.blocked b →
    ∀ bIdx < nBlk, blkL.getD bIdx 0 = nid b →
      compId.getD (numV + bIdx) (numV + nBlk) = cid ∧ blkOfCid.getD cid 0 = bIdx
  hblk_only_self : ∀ cid (hcid : cid < numComps) (b : V),
    (eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.blocked b →
    (∀ id < numV, compId.getD id (numV + nBlk) ≠ cid) ∧
    (∀ bIdx < nBlk, compId.getD (numV + bIdx) (numV + nBlk) = cid ↔ blkL.getD bIdx 0 = nid b)

/-- Helper: induced reachability on `explorationMinusX` corresponds to reachability in a
graph `G_hx` on `Fin N_H` via an adjacency-preserving bijection `φ : Fin N_H → ℕ ⊕ V`
whose range is `explorationMinusX`. -/
lemma refGraft_hx_equiv_reach {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    {Tpref : Finset V} {X : Finset ℕ} {N_H : ℕ}
    (G_hx : SimpleGraph (Fin N_H))
    (φ : Fin N_H → ℕ ⊕ V)
    (hφ_mem : ∀ u, φ u ∈ explorationMinusX G VG D Tpref X)
    (hφ_inj : Function.Injective φ)
    (hφ_surj : ∀ a ∈ explorationMinusX G VG D Tpref X, ∃ u, φ u = a)
    (hφ_adj : ∀ u v, G_hx.Adj u v ↔ (explorationGraph G VG D Tpref X).Adj (φ u) (φ v)) :
    ∀ u v : Fin N_H,
      G_hx.Reachable u v ↔
        ((explorationGraph G VG D Tpref X).induce (explorationMinusX G VG D Tpref X : Set (ℕ ⊕ V))).Reachable
          ⟨φ u, hφ_mem u⟩ ⟨φ v, hφ_mem v⟩ := by
  intro u v
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      have hadj' : ((explorationGraph G VG D Tpref X).induce
          (explorationMinusX G VG D Tpref X : Set (ℕ ⊕ V))).Adj ⟨φ _, hφ_mem _⟩ ⟨φ _, hφ_mem _⟩ :=
        (hφ_adj _ _).mp hadj
      exact SimpleGraph.Reachable.trans hadj'.reachable ih
  · rintro ⟨w⟩
    suffices ∀ (a b : (explorationMinusX G VG D Tpref X : Set (ℕ ⊕ V))),
        ((explorationGraph G VG D Tpref X).induce _).Walk a b →
        ∀ x y : Fin N_H, φ x = a.1 → φ y = b.1 → G_hx.Reachable x y from
      this ⟨φ u, hφ_mem u⟩ ⟨φ v, hφ_mem v⟩ w u v rfl rfl
    intro a b w'
    induction w' with
    | nil =>
      intro x y hx hy
      have : x = y := hφ_inj (hx.trans hy.symm)
      subst this; exact SimpleGraph.Reachable.refl _
    | @cons a c b hac _ ih =>
      intro x y hx hy
      obtain ⟨z, hz⟩ := hφ_surj c.1 c.2
      have hxz : G_hx.Adj x z := (hφ_adj x z).mpr (by rwa [hx, hz])
      exact hxz.reachable.trans (ih z y hz hy)

/-- Clean abstract builder for `eUnit : Fin numComps ≃ refGraftUnits` and its component/blockage
characterizations from opaque `(numV, mapV, vOf, numComps, compId, isUnb, blkOfCid)` satisfying
the Phase 1 postconditions. Factored out of `refGraft_phase1_spec` so recursive WRAM models stay
out of the local context. -/
noncomputable def refGraft_build_eUnit
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ}
    {n nBlk numV numComps : ℕ} {nid : V → ℕ}
    {mapV vOf blkL compId isUnb blkOfCid : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c ω X)
    (hinj : Function.Injective nid) (hVGn : ∀ v ∈ VG, v < n)
    (hblk_nd : (blkL.take nBlk).Nodup) (hblk_len : nBlk ≤ blkL.length)
    (hblk_surj : ∀ b ∈ blockages G VG AT.toRootedTD Tpref X, ∃ bIdx < nBlk, blkL.getD bIdx 0 = nid b)
    (hvOf_spec : ∀ id < numV, vOf.getD id 0 ∈ AT.toRootedTD.bags (exploration G VG AT.toRootedTD Tpref X) \ X ∧
      vOf.getD id 0 < n ∧ mapV.getD (vOf.getD id 0) 0 = id + 1)
    (hmapV_pos_iff : ∀ v < n, 0 < mapV.getD v 0 ↔
      v ∈ AT.toRootedTD.bags (exploration G VG AT.toRootedTD Tpref X) \ X)
    (hmapV_inv : ∀ v < n, 0 < mapV.getD v 0 →
      mapV.getD v 0 - 1 < numV ∧ vOf.getD (mapV.getD v 0 - 1) 0 = v)
    (blkVOf : (bIdx : ℕ) → bIdx < nBlk → V)
    (hblkVOf_spec : ∀ bIdx (hb : bIdx < nBlk),
      blkVOf bIdx hb ∈ blockages G VG AT.toRootedTD Tpref X ∧ blkL.getD bIdx 0 = nid (blkVOf bIdx hb))
    (φ : Fin (numV + nBlk) → ℕ ⊕ V)
    (hφ_def : ∀ u : Fin (numV + nBlk), φ u =
      if hu : u.1 < numV then Sum.inl (vOf.getD u.1 0) else Sum.inr (blkVOf (u.1 - numV) (by wr_omega)))
    (hφ_mem : ∀ u, φ u ∈ explorationMinusX G VG AT.toRootedTD Tpref X)
    (hφ_inj : Function.Injective φ)
    (hφ_surj : ∀ a ∈ explorationMinusX G VG AT.toRootedTD Tpref X, ∃ u, φ u = a)
    (G_hx : SimpleGraph (Fin (numV + nBlk)))
    (hG_hx_def : ∀ u v, G_hx.Adj u v ↔ (explorationGraph G VG AT.toRootedTD Tpref X).Adj (φ u) (φ v))
    (hcomp_lt : ∀ u < numV + nBlk, compId.getD u (numV + nBlk) < numComps)
    (heqR : ∀ u v : Fin (numV + nBlk),
      compId.getD u.1 (numV + nBlk) = compId.getD v.1 (numV + nBlk) ↔ G_hx.Reachable u v)
    (hcid_info : ∀ cid < numComps,
      (isUnb.getD cid 0 = 1 ∧ ∃ s < numV, compId.getD s (numV + nBlk) = cid) ∨
      (isUnb.getD cid 0 = 0 ∧
        let bIdx := blkOfCid.getD cid 0
        bIdx < nBlk ∧ compId.getD (numV + bIdx) (numV + nBlk) = cid ∧
        ∀ u : Fin (numV + nBlk), compId.getD u.1 (numV + nBlk) = cid ↔ u.1 = numV + bIdx)) :
    { eUnit : Fin numComps ≃ { u // u ∈ refGraftUnits G VG AT.toRootedTD Tpref X } //
      (∀ cid (hcid : cid < numComps),
        isUnb.getD cid 0 = 1 ↔ ∃ C, (eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C) ∧
      (∀ cid (hcid : cid < numComps),
        isUnb.getD cid 0 = 0 ↔
          ∃ b, (eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.blocked b ∧
            blkOfCid.getD cid 0 < nBlk ∧ blkL.getD (blkOfCid.getD cid 0) 0 = nid b ∧
            compId.getD (numV + blkOfCid.getD cid 0) (numV + nBlk) = cid) ∧
      (∀ cid < numComps, isUnb.getD cid 0 = 1 ∨ isUnb.getD cid 0 = 0) ∧
      (∀ cid (hcid : cid < numComps) (C : Finset ℕ),
        (eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
        ∀ v ∈ AT.toRootedTD.bags (exploration G VG AT.toRootedTD Tpref X) \ X,
          v ∈ C ↔ compId.getD (mapV.getD v 0 - 1) (numV + nBlk) = cid) ∧
      (∀ cid (hcid : cid < numComps) (C : Finset ℕ),
        (eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.unblocked C →
        ∀ bIdx < nBlk, ∀ b : V, blkL.getD bIdx 0 = nid b →
          (b ∈ assocBlockages G VG AT.toRootedTD Tpref X C ↔
            compId.getD (numV + bIdx) (numV + nBlk) = cid)) ∧
      (∀ cid (hcid : cid < numComps) (b : V),
        (eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.blocked b →
        ∀ bIdx < nBlk, blkL.getD bIdx 0 = nid b →
          compId.getD (numV + bIdx) (numV + nBlk) = cid ∧ blkOfCid.getD cid 0 = bIdx) ∧
      (∀ cid (hcid : cid < numComps) (b : V),
        (eUnit ⟨cid, hcid⟩).1 = RefGraftUnit.blocked b →
        (∀ id < numV, compId.getD id (numV + nBlk) ≠ cid) ∧
        (∀ bIdx < nBlk, compId.getD (numV + bIdx) (numV + nBlk) = cid ↔ blkL.getD bIdx 0 = nid b)) } := by
  wr_set D := AT.toRootedTD
  have hblk_idx_eq : ∀ {i j : ℕ} (hi : i < nBlk) (hj : j < nBlk),
      blkL.getD i 0 = blkL.getD j 0 → i = j := by
    intro i j hi hj hEq
    have hnd_inj := List.nodup_iff_injective_getElem.mp hblk_nd
    have hget_eq : (blkL.take nBlk)[i]'(by rw [List.length_take]; wr_omega) =
        (blkL.take nBlk)[j]'(by rw [List.length_take]; wr_omega) := by
      rw [List.getElem_take, List.getElem_take,
        ← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega), hEq]
    have hfin := hnd_inj (a₁ := ⟨i, by rw [List.length_take]; wr_omega⟩)
      (a₂ := ⟨j, by rw [List.length_take]; wr_omega⟩) hget_eq
    exact congrArg Fin.val hfin
  have hblkVOf_eq : ∀ {i j : ℕ} (hi : i < nBlk) (hj : j < nBlk), i = j → blkVOf i hi = blkVOf j hj :=
    fun _ _ h => by subst h; rfl
  let Kof : ℕ → Finset (ℕ ⊕ V) := fun cid =>
    (Finset.univ.filter fun u : Fin (numV + nBlk) => compId.getD u.1 (numV + nBlk) = cid).image φ
  let Cof : ℕ → Finset ℕ := fun cid =>
    VG.filter fun v => compression G VG D Tpref X v ∈ Kof cid
  have hKof_sub : ∀ cid, Kof cid ⊆ explorationMinusX G VG D Tpref X := fun cid a ha => by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha; exact hφ_mem u
  have hKof_closed : ∀ cid < numComps, ∀ a ∈ Kof cid, ∀ b ∈ explorationMinusX G VG D Tpref X,
      (explorationGraph G VG D Tpref X).Adj a b → b ∈ Kof cid := by
    intro cid _ a ha b hb hadj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    have huc := (Finset.mem_filter.mp hu).2
    obtain ⟨v, rfl⟩ := hφ_surj b hb
    have hreach : G_hx.Reachable u v := ((hG_hx_def u v).mpr hadj).reachable
    have hvc : compId.getD v.1 (numV + nBlk) = cid := by rw [← huc]; exact ((heqR u v).mpr hreach).symm
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩, rfl⟩
  have hKof_conn : ∀ cid < numComps, (Kof cid).Nonempty →
      ((explorationGraph G VG D Tpref X).induce (Kof cid : Set (ℕ ⊕ V))).Connected := by
    intro cid _ hneK
    obtain ⟨a₀, ha₀⟩ := hneK
    refine { preconnected := ?_, nonempty := ⟨⟨a₀, ha₀⟩⟩ }
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have huc := (Finset.mem_filter.mp hu).2
    have hvc := (Finset.mem_filter.mp hv).2
    obtain ⟨w⟩ := (heqR u v).mp (huc.trans hvc.symm)
    suffices ∀ {x y : Fin (numV + nBlk)}, G_hx.Walk x y →
        ∀ (hx : compId.getD x.1 (numV + nBlk) = cid) (hy : compId.getD y.1 (numV + nBlk) = cid),
        ((explorationGraph G VG D Tpref X).induce (Kof cid : Set (ℕ ⊕ V))).Reachable
          ⟨φ x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩⟩
          ⟨φ y, Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩⟩ from
      this w huc hvc
    intro x y w'
    induction w' with
    | nil => intro _ _; exact SimpleGraph.Reachable.refl _
    | @cons x z y hxz _ ih =>
      intro hx hy
      have hz : compId.getD z.1 (numV + nBlk) = cid := by
        rw [← hx]; exact ((heqR x z).mpr hxz.reachable).symm
      have hxz' : ((explorationGraph G VG D Tpref X).induce (Kof cid : Set (ℕ ⊕ V))).Adj
          ⟨φ x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩⟩
          ⟨φ z, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩⟩ :=
        (hG_hx_def x z).mp hxz
      exact SimpleGraph.Reachable.trans hxz'.reachable (ih hz hy)
  have hcid_unit_mem : ∀ cid (hcid : cid < numComps),
      (isUnb.getD cid 0 = 1 →
        RefGraftUnit.unblocked (Cof cid) ∈ refGraftUnits G VG D Tpref X ∧
        IsCollectedComp G VG D Tpref X (Cof cid) ∧ IsUnblocked G VG D Tpref X (Cof cid)) ∧
      (isUnb.getD cid 0 = 0 →
        let bIdx := blkOfCid.getD cid 0
        ∃ hb : bIdx < nBlk,
          RefGraftUnit.blocked (blkVOf bIdx hb) ∈ refGraftUnits G VG D Tpref X ∧
          D.adhesion (blkVOf bIdx hb) ⊆ X) := by
    intro cid hcid
    constructor
    · intro h1
      rcases hcid_info cid hcid with ⟨_, s, hs, hsc⟩ | ⟨h0, _⟩
      · wr_set sv := vOf.getD s 0
        obtain ⟨hsvFX, _, _⟩ := hvOf_spec s hs
        have hsvE : sv ∈ exploredVertices G VG D Tpref X := (Finset.mem_sdiff.mp hsvFX).1
        have hsvVG : sv ∈ VG := by
          obtain ⟨x, _, hvx⟩ := (D.mem_bags_iff).mp hsvE; exact hAT.1.1 x hvx
        have hφs : φ ⟨s, by wr_omega⟩ = Sum.inl sv := by
          rw [hφ_def, dite_eq_left_iff.mpr fun h => absurd hs h]
        have hsvK : Sum.inl sv ∈ Kof cid :=
          Finset.mem_image.mpr ⟨⟨s, by wr_omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩, hφs⟩
        have hsvC : sv ∈ Cof cid :=
          Finset.mem_filter.mpr ⟨hsvVG, by rw [compression_of_explored hsvE]; exact hsvK⟩
        have hcol : IsCollectedComp G VG D Tpref X (Cof cid) :=
          ⟨⟨sv, hsvC⟩, Kof cid, hKof_sub cid, ⟨Sum.inl sv, hsvK⟩,
            hKof_conn cid hcid ⟨Sum.inl sv, hsvK⟩, hKof_closed cid hcid,
            fun _ => Finset.mem_filter⟩
        have hunb : IsUnblocked G VG D Tpref X (Cof cid) := ⟨sv, hsvC, hsvE⟩
        have hmemU : RefGraftUnit.unblocked (Cof cid) ∈ refGraftUnits G VG D Tpref X :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Cof cid,
            Finset.mem_filter.mpr ⟨(mem_collectedComps_iff hAT.1 hpref hne hmin).mpr hcol, hunb⟩, rfl⟩)
        exact ⟨hmemU, hcol, hunb⟩
      · wr_omega
    · intro h0
      rcases hcid_info cid hcid with ⟨h1, _⟩ | ⟨_, hbIdx, hbc, hallu⟩
      · wr_omega
      · refine ⟨hbIdx, ?_⟩
        wr_set b := blkVOf (blkOfCid.getD cid 0) hbIdx
        have hbB := (hblkVOf_spec (blkOfCid.getD cid 0) hbIdx).1
        have hadh_sub : D.adhesion b ⊆ X := by
          intro v hvAdh
          by_contra hvX
          have hvE : v ∈ exploredVertices G VG D Tpref X :=
            adhesion_subset_exploredVertices hpref hne X hbB hvAdh
          have hvVG : v ∈ VG := hAT.1.1 b (D.adhesion_subset_bag b hvAdh)
          have hpos := (hmapV_pos_iff v (hVGn v hvVG)).mpr (Finset.mem_sdiff.mpr ⟨hvE, hvX⟩)
          obtain ⟨hlt_v, hv_inv⟩ := hmapV_inv v (hVGn v hvVG) hpos
          wr_set uV : Fin (numV + nBlk) := ⟨mapV.getD v 0 - 1, by wr_omega⟩
          wr_set uB : Fin (numV + nBlk) := ⟨numV + blkOfCid.getD cid 0, by wr_omega⟩
          have hadj_vb : G_hx.Adj uV uB := by
            rw [hG_hx_def, hφ_def uV, hφ_def uB]
            have huV_lt : uV.1 < numV := hlt_v
            have huB_not : ¬ uB.1 < numV := by dsimp only [uB]; wr_omega
            simp only [huV_lt, huB_not, ↓reduceDIte]
            dsimp only [uV]; rw [hv_inv, hblkVOf_eq (by dsimp only [uB]; wr_omega) hbIdx (by dsimp only [uB]; wr_omega)]
            exact ⟨hbB, hvAdh⟩
          have huV_cid : compId.getD uV.1 (numV + nBlk) = cid := by
            rw [← hbc]; exact (heqR uV uB).mpr hadj_vb.reachable
          have := (hallu uV).mp huV_cid
          dsimp only [uV] at this; wr_omega
        exact ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, hadh_sub⟩, rfl⟩), hadh_sub⟩
  let toUnit : Fin numComps → { u // u ∈ refGraftUnits G VG D Tpref X } := fun cid =>
    if h1 : isUnb.getD cid.1 0 = 1 then
      ⟨RefGraftUnit.unblocked (Cof cid.1), ((hcid_unit_mem cid.1 cid.2).1 h1).1⟩
    else
      have h0 : isUnb.getD cid.1 0 = 0 := by
        rcases hcid_info cid.1 cid.2 with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h h1; exact h
      have hspec := (hcid_unit_mem cid.1 cid.2).2 h0
      ⟨RefGraftUnit.blocked (blkVOf (blkOfCid.getD cid.1 0) hspec.choose), hspec.choose_spec.1⟩
  have htoUnit_inj : Function.Injective toUnit := by
    intro c1 c2 hEq
    have hval := congrArg Subtype.val hEq
    dsimp only [toUnit] at hval
    split_ifs at hval with h1 h2 h2
    · have hCeq := RefGraftUnit.unblocked.inj hval
      rcases hcid_info c1.1 c1.2 with ⟨_, s, hs, hsc⟩ | ⟨h0, _⟩
      · wr_set sv := vOf.getD s 0
        obtain ⟨hsvFX, _, _⟩ := hvOf_spec s hs
        have hsvE : sv ∈ exploredVertices G VG D Tpref X := (Finset.mem_sdiff.mp hsvFX).1
        have hsvVG : sv ∈ VG := by
          obtain ⟨x, _, hvx⟩ := (D.mem_bags_iff).mp hsvE; exact hAT.1.1 x hvx
        have hφs : φ ⟨s, by wr_omega⟩ = Sum.inl sv := by
          rw [hφ_def, dite_eq_left_iff.mpr fun h => absurd hs h]
        have hsv1 : sv ∈ Cof c1.1 :=
          Finset.mem_filter.mpr ⟨hsvVG, by
            rw [compression_of_explored hsvE]
            exact Finset.mem_image.mpr ⟨⟨s, by wr_omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩, hφs⟩⟩
        rw [hCeq] at hsv1
        have hsvK2 := (Finset.mem_filter.mp hsv1).2
        rw [compression_of_explored hsvE] at hsvK2
        obtain ⟨u, hu, huφ⟩ := Finset.mem_image.mp hsvK2
        have hus : u = ⟨s, by wr_omega⟩ := hφ_inj (huφ.trans hφs.symm)
        subst hus
        exact Fin.ext (hsc.symm.trans (Finset.mem_filter.mp hu).2)
      · wr_omega
    · have hb_eq := RefGraftUnit.blocked.inj hval
      rcases hcid_info c1.1 c1.2 with ⟨h, _⟩ | ⟨_, hb1, hbc1, _⟩; exact absurd h h1
      rcases hcid_info c2.1 c2.2 with ⟨h, _⟩ | ⟨_, hb2, hbc2, _⟩; exact absurd h h2
      have h1_nid := (hblkVOf_spec (blkOfCid.getD c1.1 0) hb1).2
      have h2_nid := (hblkVOf_spec (blkOfCid.getD c2.1 0) hb2).2
      rw [hb_eq] at h1_nid
      have hidx_eq : blkOfCid.getD c1.1 0 = blkOfCid.getD c2.1 0 :=
        hblk_idx_eq hb1 hb2 (h1_nid.trans h2_nid.symm)
      rw [hidx_eq] at hbc1
      exact Fin.ext (hbc1.symm.trans hbc2)
  have htoUnit_surj : Function.Surjective toUnit := by
    rintro ⟨u, hu⟩
    rcases Finset.mem_union.mp hu with huUnb | huBlk
    · obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp huUnb
      obtain ⟨hCcol, hCunb⟩ := Finset.mem_filter.mp hCmem
      have hcol := (mem_collectedComps_iff hAT.1 hpref hne hmin).mp hCcol
      obtain ⟨v0, hv0C, hv0E⟩ := hCunb
      obtain ⟨hv0VG, hv0X⟩ := Finset.mem_sdiff.mp (hcol.subset_vg_sdiff_X hAT.1 hpref hne hmin hv0C)
      have hpos := (hmapV_pos_iff v0 (hVGn v0 hv0VG)).mpr (Finset.mem_sdiff.mpr ⟨hv0E, hv0X⟩)
      obtain ⟨hlt_v0, hv0_inv⟩ := hmapV_inv v0 (hVGn v0 hv0VG) hpos
      wr_set u0 : Fin (numV + nBlk) := ⟨mapV.getD v0 0 - 1, by wr_omega⟩
      wr_set cid := compId.getD u0.1 (numV + nBlk)
      have hcid_lt : cid < numComps := hcomp_lt u0.1 u0.2
      have hisU1 : isUnb.getD cid 0 = 1 := by
        rcases hcid_info cid hcid_lt with ⟨h1, _⟩ | ⟨_, _, _, hallu⟩
        · exact h1
        · have := (hallu u0).mp rfl; dsimp only [u0] at this; wr_omega
      refine ⟨⟨cid, hcid_lt⟩, Subtype.ext ?_⟩
      dsimp only [toUnit]; simp only [hisU1, ↓reduceDIte]; congr 1
      rcases hcol with ⟨_, K, hKsub, _, hKconn, hKmax, hKpre⟩
      have hφu0 : φ u0 = Sum.inl v0 := by
        have hu0_lt : u0.1 < numV := hlt_v0
        rw [hφ_def]; simp only [hu0_lt, ↓reduceDIte]; dsimp only [u0]; exact congrArg Sum.inl hv0_inv
      have hv0K : φ u0 ∈ K := by
        have := ((hKpre v0).mp hv0C).2; rwa [compression_of_explored hv0E, ← hφu0] at this
      have hKeq : Kof cid = K := by
        ext a; constructor
        · intro ha
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
          have hwc := (Finset.mem_filter.mp hw).2
          have hreach := (refGraft_hx_equiv_reach G_hx φ hφ_mem hφ_inj hφ_surj hG_hx_def u0 w).mp
            ((heqR u0 w).mp hwc.symm)
          obtain ⟨walk⟩ := hreach
          suffices ∀ {p q : (explorationMinusX G VG D Tpref X : Set (ℕ ⊕ V))},
              ((explorationGraph G VG D Tpref X).induce _).Walk p q → p.1 ∈ K → q.1 ∈ K from
            this walk hv0K
          intro p q walk'
          induction walk' with
          | nil => exact id
          | cons hpq _ ih => intro hp; exact ih (hKmax _ hp _ (Subtype.prop _) hpq)
        · intro ha
          obtain ⟨w, rfl⟩ := hφ_surj a (hKsub ha)
          obtain ⟨walk⟩ := hKconn.preconnected ⟨φ u0, hv0K⟩ ⟨φ w, ha⟩
          have hreach_m : ((explorationGraph G VG D Tpref X).induce
              (explorationMinusX G VG D Tpref X : Set (ℕ ⊕ V))).Reachable
              ⟨φ u0, hφ_mem u0⟩ ⟨φ w, hφ_mem w⟩ := by
            suffices ∀ {p q : (K : Set (ℕ ⊕ V))},
                ((explorationGraph G VG D Tpref X).induce (K : Set (ℕ ⊕ V))).Walk p q →
                ((explorationGraph G VG D Tpref X).induce
                  (explorationMinusX G VG D Tpref X : Set (ℕ ⊕ V))).Reachable
                  ⟨p.1, hKsub p.2⟩ ⟨q.1, hKsub q.2⟩ from this walk
            intro p q walk'
            induction walk' with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons p r q hpr _ ih =>
              have hpr' : ((explorationGraph G VG D Tpref X).induce
                  (explorationMinusX G VG D Tpref X : Set (ℕ ⊕ V))).Adj
                  ⟨p.1, hKsub p.2⟩ ⟨r.1, hKsub r.2⟩ := hpr
              exact SimpleGraph.Reachable.trans hpr'.reachable ih
          have hreach := (refGraft_hx_equiv_reach G_hx φ hφ_mem hφ_inj hφ_surj hG_hx_def u0 w).mpr hreach_m
          have hwc : compId.getD w.1 (numV + nBlk) = cid := ((heqR u0 w).mpr hreach).symm
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc⟩, rfl⟩
      ext v; simp only [Cof, Finset.mem_filter, hKeq, hKpre, D]
    · obtain ⟨b, hbmem, rfl⟩ := Finset.mem_image.mp huBlk
      obtain ⟨hbB, hadh_sub⟩ := Finset.mem_filter.mp hbmem
      obtain ⟨bIdx, hbIdx, hb_eq⟩ := hblk_surj b hbB
      wr_set uB : Fin (numV + nBlk) := ⟨numV + bIdx, by wr_omega⟩
      wr_set cid := compId.getD uB.1 (numV + nBlk)
      have hcid_lt : cid < numComps := hcomp_lt uB.1 uB.2
      have hisU0 : isUnb.getD cid 0 = 0 := by
        rcases hcid_info cid hcid_lt with ⟨_, s, hs, hsc⟩ | ⟨h0, _⟩
        · exfalso
          obtain ⟨w⟩ := (heqR uB ⟨s, by wr_omega⟩).mp hsc.symm
          suffices ∀ (a b' : Fin (numV + nBlk)), G_hx.Walk a b' → a = uB → b'.1 < numV → False from
            this uB ⟨s, by wr_omega⟩ w rfl hs
          intro a b' w' ha hb'
          cases w' with
          | nil => rw [ha] at hb'; dsimp only [uB] at hb'; wr_omega
          | @cons _ z _ hadj _ =>
            rw [ha] at hadj
            have hadj' := (hG_hx_def uB z).mp hadj
            have huB_not : ¬ uB.1 < numV := by dsimp only [uB]; wr_omega
            rw [hφ_def uB, hφ_def z] at hadj'
            simp only [huB_not, ↓reduceDIte] at hadj'
            rw [hblkVOf_eq _ hbIdx (by dsimp only [uB]; wr_omega)] at hadj'
            have hbv_eq : blkVOf bIdx hbIdx = b := hinj ((hblkVOf_spec bIdx hbIdx).2.symm.trans hb_eq)
            rw [hbv_eq] at hadj'
            split_ifs at hadj' with hz
            · exact (Finset.mem_sdiff.mp (hvOf_spec z.1 hz).1).2 (hadh_sub hadj'.2)
            · exact hadj'
        · exact h0
      refine ⟨⟨cid, hcid_lt⟩, Subtype.ext ?_⟩
      dsimp only [toUnit]; simp only [show isUnb.getD cid 0 ≠ 1 by wr_omega, ↓reduceDIte]; congr 1
      rcases hcid_info cid hcid_lt with ⟨h1, _⟩ | ⟨_, hbIdx', _, hallu⟩
      · wr_omega
      · have hidx_eq : blkOfCid.getD cid 0 = bIdx := by
          have := (hallu uB).mp rfl; dsimp only [uB] at this; wr_omega
        rw [hblkVOf_eq _ hbIdx hidx_eq]
        exact hinj ((hblkVOf_spec bIdx hbIdx).2.symm.trans hb_eq)
  let eUnit : Fin numComps ≃ { u // u ∈ refGraftUnits G VG D Tpref X } :=
    Equiv.ofBijective toUnit ⟨htoUnit_inj, htoUnit_surj⟩
  refine ⟨eUnit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cid hcid; constructor
    · intro h1; refine ⟨Cof cid, ?_⟩
      change (toUnit ⟨cid, hcid⟩).1 = _; dsimp only [toUnit]; simp only [h1, ↓reduceDIte]
    · rintro ⟨C, hC⟩
      change (toUnit ⟨cid, hcid⟩).1 = _ at hC; dsimp only [toUnit] at hC
      split_ifs at hC with h1; exact h1
  · intro cid hcid; constructor
    · intro h0
      rcases hcid_info cid hcid with ⟨h1, _⟩ | ⟨_, hbIdx, hbc, _⟩
      · wr_omega
      · refine ⟨blkVOf (blkOfCid.getD cid 0) hbIdx, ?_, hbIdx, (hblkVOf_spec _ hbIdx).2, hbc⟩
        change (toUnit ⟨cid, hcid⟩).1 = _; dsimp only [toUnit]
        simp only [show isUnb.getD cid 0 ≠ 1 by wr_omega, ↓reduceDIte]
    · rintro ⟨b, hb, _, _, _⟩
      change (toUnit ⟨cid, hcid⟩).1 = _ at hb; dsimp only [toUnit] at hb
      split_ifs at hb with h1
      rcases hcid_info cid hcid with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h h1; exact h
  · intro cid hcid
    rcases hcid_info cid hcid with ⟨h1, _⟩ | ⟨h0, _⟩; exact Or.inl h1; exact Or.inr h0
  · intro cid hcid C hC v hvFX
    have h1 : isUnb.getD cid 0 = 1 := by
      change (toUnit ⟨cid, hcid⟩).1 = _ at hC; dsimp only [toUnit] at hC
      split_ifs at hC with h; exact h
    have hCeq : C = Cof cid := by
      change (toUnit ⟨cid, hcid⟩).1 = _ at hC; dsimp only [toUnit] at hC
      simp only [h1, ↓reduceDIte] at hC; exact (RefGraftUnit.unblocked.inj hC).symm
    rw [hCeq]
    have hvE : v ∈ exploredVertices G VG D Tpref X := (Finset.mem_sdiff.mp hvFX).1
    have hvVG : v ∈ VG := by obtain ⟨x, _, hvx⟩ := (D.mem_bags_iff).mp hvE; exact hAT.1.1 x hvx
    have hpos := (hmapV_pos_iff v (hVGn v hvVG)).mpr hvFX
    obtain ⟨hlt_v, hv_inv⟩ := hmapV_inv v (hVGn v hvVG) hpos
    have hφv : φ ⟨mapV.getD v 0 - 1, by wr_omega⟩ = Sum.inl v := by
      rw [hφ_def]; simp only [hlt_v, ↓reduceDIte, hv_inv]
    simp only [Cof, Finset.mem_filter, hvVG, true_and, compression_of_explored hvE, Kof, Finset.mem_image,
      Finset.mem_univ]
    constructor
    · rintro ⟨u, huc, huφ⟩
      have hu_eq : u = ⟨mapV.getD v 0 - 1, by wr_omega⟩ := hφ_inj (huφ.trans hφv.symm)
      rwa [hu_eq] at huc
    · intro hvc; exact ⟨⟨mapV.getD v 0 - 1, by wr_omega⟩, hvc, hφv⟩
  · intro cid hcid C hC bIdx hbIdx b hb_eq
    have h1 : isUnb.getD cid 0 = 1 := by
      change (toUnit ⟨cid, hcid⟩).1 = _ at hC; dsimp only [toUnit] at hC
      split_ifs at hC with h; exact h
    have hCeq : C = Cof cid := by
      change (toUnit ⟨cid, hcid⟩).1 = _ at hC; dsimp only [toUnit] at hC
      simp only [h1, ↓reduceDIte] at hC; exact (RefGraftUnit.unblocked.inj hC).symm
    rw [hCeq]
    obtain ⟨_, hcol, hunb⟩ := (hcid_unit_mem cid hcid).1 h1
    have hneK : (Kof cid).Nonempty := by
      rcases hcid_info cid hcid with ⟨_, s, hs, hsc⟩ | ⟨h0, _⟩
      · exact ⟨φ ⟨s, by wr_omega⟩, Finset.mem_image.mpr ⟨⟨s, by wr_omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩, rfl⟩⟩
      · wr_omega
    have hφb : φ ⟨numV + bIdx, by wr_omega⟩ = Sum.inr b := by
      rw [hφ_def]; simp only [show ¬ (numV + bIdx < numV) by wr_omega, ↓reduceDIte]
      congr 1
      rw [hblkVOf_eq (by wr_omega) hbIdx (by wr_omega)]
      exact hinj ((hblkVOf_spec bIdx hbIdx).2.symm.trans hb_eq)
    rw [refGraft_assocBlockages_iff_mem_K hAT.1 hpref hne hmin (hKof_sub cid) (hKof_conn cid hcid hneK)
      (hKof_closed cid hcid) (fun _ => Finset.mem_filter) hcol.1 hunb b]
    simp only [Kof, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, huc, huφ⟩
      have hu_eq : u = ⟨numV + bIdx, by wr_omega⟩ := hφ_inj (huφ.trans hφb.symm)
      rwa [hu_eq] at huc
    · intro hbc; exact ⟨⟨numV + bIdx, by wr_omega⟩, hbc, hφb⟩
  · intro cid hcid b hb bIdx hbIdx hb_eq
    have h0 : isUnb.getD cid 0 = 0 := by
      change (toUnit ⟨cid, hcid⟩).1 = _ at hb; dsimp only [toUnit] at hb
      split_ifs at hb with h1
      rcases hcid_info cid hcid with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h h1; exact h
    rcases hcid_info cid hcid with ⟨h1, _⟩ | ⟨_, hbIdx', hbc', _⟩; wr_omega
    change (toUnit ⟨cid, hcid⟩).1 = _ at hb; dsimp only [toUnit] at hb
    simp only [show isUnb.getD cid 0 ≠ 1 by wr_omega, ↓reduceDIte] at hb
    have hb_v : blkVOf (blkOfCid.getD cid 0) hbIdx' = b := RefGraftUnit.blocked.inj hb
    have h1_nid := (hblkVOf_spec (blkOfCid.getD cid 0) hbIdx').2
    rw [hb_v] at h1_nid
    have hidx_eq : blkOfCid.getD cid 0 = bIdx := hblk_idx_eq hbIdx' hbIdx (h1_nid.trans hb_eq.symm)
    rw [hidx_eq] at hbc'
    exact ⟨hbc', hidx_eq⟩
  · intro cid hcid b hb
    have h0 : isUnb.getD cid 0 = 0 := by
      change (toUnit ⟨cid, hcid⟩).1 = _ at hb; dsimp only [toUnit] at hb
      split_ifs at hb with h1
      rcases hcid_info cid hcid with ⟨h, _⟩ | ⟨h, _⟩; exact absurd h h1; exact h
    rcases hcid_info cid hcid with ⟨h1, _⟩ | ⟨_, hbIdx', hbc', hallu⟩; wr_omega
    change (toUnit ⟨cid, hcid⟩).1 = _ at hb; dsimp only [toUnit] at hb
    simp only [show isUnb.getD cid 0 ≠ 1 by wr_omega, ↓reduceDIte] at hb
    have hb_v : blkVOf (blkOfCid.getD cid 0) hbIdx' = b := RefGraftUnit.blocked.inj hb
    have h1_nid := (hblkVOf_spec (blkOfCid.getD cid 0) hbIdx').2
    rw [hb_v] at h1_nid
    refine ⟨fun id hid hEq => by have := (hallu ⟨id, by wr_omega⟩).mp hEq; dsimp only at this; wr_omega,
      fun bIdx hbIdx => ?_⟩
    constructor
    · intro hEq
      have h1 := (hallu ⟨numV + bIdx, by wr_omega⟩).mp hEq; dsimp only at h1
      have : bIdx = blkOfCid.getD cid 0 := by wr_omega
      subst this; exact h1_nid
    · intro hEq
      have hidx_eq : bIdx = blkOfCid.getD cid 0 := hblk_idx_eq hbIdx hbIdx' (hEq.trans h1_nid.symm)
      rw [hidx_eq]; exact hbc'

/-- Full Phase 1 semantic theorem: composing the pure WRAM models of `refGraftBfsPrefix`,
`refGraftAssignIds`, `refGraftCollectGEdges`, `refGraftEmitHxEdges`, `refGraftAddBlkEdges`,
`refGraftBuildCSR`, and `refGraftBfsComps` produces a valid `RefGraftPhase1Out`. -/
noncomputable def refGraft_phase1_spec
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ}
    {n B cap nTot nBlk : ℕ} {nid : V → ℕ}
    {parL leftL rightL blL bagFlat edgesFlat inFL inXL blkL : List ℕ}
    {qPref0 vOf0 eU0 eV0 hxU0 hxV0 head0 cur0 adj0 isUnb0 blkOf0 qBfs0 : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c ω X)
    (hinj : Function.Injective nid) (hlt : ∀ x : V, nid x < cap)
    (hVGn : ∀ v ∈ VG, v < n)
    (hpar : ∀ x : V, match AT.tree.parent x with
      | none => parL.getD (nid x) cap = cap
      | some p => parL.getD (nid x) cap = nid p)
    (hleft : ∀ x : V, leftL.getD (nid x) cap < cap → ∃ ch : V, nid ch = leftL.getD (nid x) cap ∧ AT.tree.parent ch = some x)
    (hright : ∀ x : V, rightL.getD (nid x) cap < cap → ∃ ch : V, nid ch = rightL.getD (nid x) cap ∧ AT.tree.parent ch = some x)
    (hdisj : ∀ x : V, leftL.getD (nid x) cap < cap → rightL.getD (nid x) cap < cap →
      leftL.getD (nid x) cap ≠ rightL.getD (nid x) cap)
    (hch : ∀ x ch : V, AT.tree.parent ch = some x → nid ch = leftL.getD (nid x) cap ∨ nid ch = rightL.getD (nid x) cap)
    (hbl : ∀ x : V, blL.getD (nid x) 0 = (AT.bag x).card ∧ (AT.bag x).card ≤ B)
    (hbag : ∀ x : V, flatRow bagFlat B (nid x) = encodeBagRow B (AT.bag x))
    (hedges : ∀ x : V, flatRow edgesFlat (B * B) (nid x) =
      encodeClAdj B (bagFinGraph (AT.bag x) (AT.edges x)))
    (hinF : ∀ x : V, inFL.getD (nid x) 0 = if x ∈ exploration G VG AT.toRootedTD Tpref X then 1 else 0)
    (hinX : ∀ v < n, inXL.getD v 0 = if v ∈ X then 1 else 0)
    (hnTot_eq : nTot = (exploration G VG AT.toRootedTD Tpref X).card)
    (hblk_nd : (blkL.take nBlk).Nodup)
    (hblk_len : nBlk ≤ blkL.length)
    (hblk_mem : ∀ s, s ∈ blkL.take nBlk ↔ ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, nid b = s)
    (hqPref_cap : nTot ≤ qPref0.length)
    (hvOf_cap : nTot * B ≤ vOf0.length)
    (heU_cap : nTot * (B * B) ≤ eU0.length) (heV_cap : nTot * (B * B) ≤ eV0.length)
    (hhxU_cap : 2 * nTot * (B * B) + 2 * nBlk * B ≤ hxU0.length)
    (hhxV_cap : 2 * nTot * (B * B) + 2 * nBlk * B ≤ hxV0.length)
    (hhead0_len : head0.length =
      (refGraftAssignIdsModel B
        (refGraftBfsPrefixIter cap leftL rightL inFL nTot 0 1 (qPref0.set 0 (nid AT.tree.root))).2.2
        blL bagFlat inXL nTot (List.replicate n 0) vOf0).1 + nBlk + 1)
    (hcur0_len : cur0.length =
      (refGraftAssignIdsModel B
        (refGraftBfsPrefixIter cap leftL rightL inFL nTot 0 1 (qPref0.set 0 (nid AT.tree.root))).2.2
        blL bagFlat inXL nTot (List.replicate n 0) vOf0).1 + nBlk)
    (hadj0_cap : 2 * nTot * (B * B) + 2 * nBlk * B ≤ adj0.length)
    (hisU0_len : isUnb0.length =
      (refGraftAssignIdsModel B
        (refGraftBfsPrefixIter cap leftL rightL inFL nTot 0 1 (qPref0.set 0 (nid AT.tree.root))).2.2
        blL bagFlat inXL nTot (List.replicate n 0) vOf0).1 + nBlk)
    (hblkOf0_len : blkOf0.length =
      (refGraftAssignIdsModel B
        (refGraftBfsPrefixIter cap leftL rightL inFL nTot 0 1 (qPref0.set 0 (nid AT.tree.root))).2.2
        blL bagFlat inXL nTot (List.replicate n 0) vOf0).1 + nBlk)
    (hqBfs0_cap :
      (refGraftAssignIdsModel B
        (refGraftBfsPrefixIter cap leftL rightL inFL nTot 0 1 (qPref0.set 0 (nid AT.tree.root))).2.2
        blL bagFlat inXL nTot (List.replicate n 0) vOf0).1 + nBlk ≤ qBfs0.length) :
    let expOrd := (refGraftBfsPrefixIter cap leftL rightL inFL nTot 0 1 (qPref0.set 0 (nid AT.tree.root))).2.2
    let rIds := refGraftAssignIdsModel B expOrd blL bagFlat inXL nTot (List.replicate n 0) vOf0
    let rG := refGraftCollectGEdgesModel B expOrd blL bagFlat edgesFlat nTot eU0 eV0
    let rHx1 := refGraftEmitHxEdgesModel rG.2.1 rG.2.2 rIds.2.1 rG.1 hxU0 hxV0
    let rHx2 := refGraftAddBlkEdgesModel B rIds.1 blkL parL blL bagFlat rIds.2.1 nBlk rHx1.1
      (List.replicate cap 0) rHx1.2.1 rHx1.2.2
    let rCsr := refGraftBuildCSRModel (rIds.1 + nBlk) rHx2.1 rHx2.2.2.1 rHx2.2.2.2 head0 cur0 adj0
    let rBfs := refGraftBfsCompsModel rIds.1 nBlk rCsr.1 rCsr.2 isUnb0 blkOf0 qBfs0
    { out : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL //
      out.expOrd = expOrd ∧ out.numV = rIds.1 ∧ out.mapV = rIds.2.1 ∧ out.vOf = rIds.2.2 ∧
      out.nEdges = rG.1 ∧ out.edgeU = rG.2.1 ∧ out.edgeV = rG.2.2 ∧
      out.inBlk = rHx2.2.1 ∧ out.numComps = rBfs.1 ∧ out.compId = rBfs.2.1 ∧
      out.isUnb = rBfs.2.2.1 ∧ out.blkOfCid = rBfs.2.2.2.1 } := by
  wr_set D := AT.toRootedTD
  wr_set F := exploration G VG D Tpref X
  wr_set Bset := blockages G VG D Tpref X
  have hFpref : AT.tree.IsPrefix F := exploration_isPrefix G VG D Tpref X
  have hFne : F.Nonempty := hne.mono (pref_subset_exploration hpref X)
  have hrootF : AT.tree.root ∈ F := AT.tree.root_mem_of_isPrefix_nonempty hFpref hFne
  -- Step 1: BFS prefix
  have hBfsPref := refGraft_bfsPrefix_spec (qInit := qPref0) hFpref hrootF hinj hlt hleft hright hdisj hch hinF
    (by rw [← hnTot_eq]; exact hqPref_cap)
  wr_set expOrd := (refGraftBfsPrefixIter cap leftL rightL inFL nTot 0 1 (qPref0.set 0 (nid AT.tree.root))).2.2
  have hexp_eq : expOrd = (refGraftBfsPrefixIter cap leftL rightL inFL F.card 0 1 (qPref0.set 0 (nid AT.tree.root))).2.2 := by
    dsimp only [expOrd]; rw [hnTot_eq]
  have hexp_nd : (expOrd.take nTot).Nodup := by rw [hexp_eq, hnTot_eq]; exact hBfsPref.2.2.1
  have hexp_mem : ∀ s, s ∈ expOrd.take nTot ↔ ∃ x ∈ F, nid x = s := by
    intro s; rw [hexp_eq, hnTot_eq]; exact hBfsPref.2.2.2.1 s
  have hexp_topDown : ∀ i j, i < nTot → j < nTot → ∀ x y : V,
      expOrd.getD i 0 = nid x → expOrd.getD j 0 = nid y → AT.tree.parent y = some x → i < j := by
    intro i j hi hj x y hx hy hpy
    rw [hexp_eq] at hx hy; rw [hnTot_eq] at hi hj
    exact hBfsPref.2.2.2.2 i j hi hj x y hx hy hpy
  have hexp_len : nTot ≤ expOrd.length := by
    dsimp only [expOrd]; rw [refGraftBfsPrefixIter_length, List.length_set]; exact hqPref_cap
  have hexp_in : ∀ i < nTot, ∃ x ∈ F, expOrd.getD i 0 = nid x := by
    intro i hi
    have hmem : expOrd.getD i 0 ∈ expOrd.take nTot := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have hi' : i < (expOrd.take nTot).length := by rw [List.length_take]; wr_omega
      have : (expOrd.take nTot)[i]'hi' = expOrd[i]'(by wr_omega) := List.getElem_take
      rw [← this]; exact List.getElem_mem hi'
    obtain ⟨x, hxF, hx⟩ := (hexp_mem _).mp hmem
    exact ⟨x, hxF, hx.symm⟩
  have hexp_surj : ∀ x ∈ F, ∃ i < nTot, expOrd.getD i 0 = nid x := by
    intro x hxF
    have hmem : nid x ∈ expOrd.take nTot := (hexp_mem (nid x)).mpr ⟨x, hxF, rfl⟩
    obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take] at hi
    rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)] at hval
    exact ⟨i, by wr_omega, hval⟩
  -- Step 2: Dense IDs
  wr_set rIds := refGraftAssignIdsModel B expOrd blL bagFlat inXL nTot (List.replicate n 0) vOf0
  have hIds := refGraft_assignIds_spec hAT hinj hVGn hinX hexp_in hexp_surj hbl hbag hvOf_cap
  -- Step 3: Collect edges of F
  wr_set rG := refGraftCollectGEdgesModel B expOrd blL bagFlat edgesFlat nTot eU0 eV0
  have hGEdges := refGraft_collectGEdges_spec hAT hinj hexp_in hexp_surj hbl hbag hedges heU_cap heV_cap
  -- Step 4: Emit H-X edges from G-edges
  wr_set rHx1 := refGraftEmitHxEdgesModel rG.2.1 rG.2.2 rIds.2.1 rG.1 hxU0 hxV0
  have h2G : 2 * rG.1 ≤ 2 * nTot * (B * B) := by
    have h1 : rG.1 ≤ nTot * (B * B) := hGEdges.1
    have h2 : 2 * (nTot * (B * B)) = 2 * nTot * (B * B) := by ring
    wr_omega
  have hHx1_capU : 2 * rG.1 ≤ hxU0.length := by wr_omega
  have hHx1_capV : 2 * rG.1 ≤ hxV0.length := by wr_omega
  have hHx1 := refGraft_emitHxEdges_spec (edgeU := rG.2.1) (edgeV := rG.2.2) (mapV := rIds.2.1) hHx1_capU hHx1_capV
  -- Step 5: Blockage lookup & Add blockage edges
  have hblk_inB : ∀ bIdx < nBlk, ∃ b ∈ Bset, blkL.getD bIdx 0 = nid b := by
    intro bIdx hbIdx
    have hmem : blkL.getD bIdx 0 ∈ blkL.take nBlk := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have hi' : bIdx < (blkL.take nBlk).length := by rw [List.length_take]; wr_omega
      have : (blkL.take nBlk)[bIdx]'hi' = blkL[bIdx]'(by wr_omega) := List.getElem_take
      rw [← this]; exact List.getElem_mem hi'
    obtain ⟨b, hbB, hb⟩ := (hblk_mem _).mp hmem
    exact ⟨b, hbB, hb.symm⟩
  have hblk_surj : ∀ b ∈ Bset, ∃ bIdx < nBlk, blkL.getD bIdx 0 = nid b := by
    intro b hbB
    have hmem : nid b ∈ blkL.take nBlk := (hblk_mem (nid b)).mpr ⟨b, hbB, rfl⟩
    obtain ⟨bIdx, hbIdx, hval⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take] at hbIdx
    rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)] at hval
    exact ⟨bIdx, by wr_omega, hval⟩
  have hblk_inV : ∀ bIdx < nBlk, ∃ b : V, blkL.getD bIdx 0 = nid b ∧ AT.tree.parent b ≠ none := by
    intro bIdx hbIdx
    obtain ⟨b, hbB, hb_eq⟩ := hblk_inB bIdx hbIdx
    have hbApp : b ∈ D.tree.appendices F := by
      rwa [appendices_exploration_eq_blockages G VG hpref hne X]
    obtain ⟨_, p, _, hp⟩ := (D.tree.mem_appendices_iff).mp hbApp
    exact ⟨b, hb_eq, by rw [hp]; simp⟩
  wr_set rHx2 := refGraftAddBlkEdgesModel B rIds.1 blkL parL blL bagFlat rIds.2.1 nBlk rHx1.1
    (List.replicate cap 0) rHx1.2.1 rHx1.2.2
  have hHx2_capU : rHx1.1 + 2 * nBlk * B ≤ rHx1.2.1.length := by
    have hlen : rHx1.2.1.length = hxU0.length := hHx1.2.1
    have h1 : rHx1.1 ≤ 2 * rG.1 := hHx1.1
    wr_omega
  have hHx2_capV : rHx1.1 + 2 * nBlk * B ≤ rHx1.2.2.length := by
    have hlen : rHx1.2.2.length = hxV0.length := hHx1.2.2.1
    have h1 : rHx1.1 ≤ 2 * rG.1 := hHx1.1
    wr_omega
  have hHx2 := refGraft_addBlkEdges_spec (numV := rIds.1) (mapV := rIds.2.1) (inBlk0 := List.replicate cap 0)
    hinj hlt rfl hblk_nd hblk_len hblk_inV hpar hbl hbag hHx2_capU hHx2_capV
  obtain ⟨hrHx2_le, hrHx2_ge, hrHx2_inL, hrHx2_uL, hrHx2_vL, hrHx2_zero, hrHx2_set, hrHx2_pres, hrHx2_iff⟩ := hHx2
  change rHx2.1 ≤ rHx1.1 + 2 * nBlk * B at hrHx2_le
  change rHx1.1 ≤ rHx2.1 at hrHx2_ge
  change rHx2.2.1.length = cap at hrHx2_inL
  change ∀ k < rHx1.1, rHx2.2.2.1.getD k 0 = rHx1.2.1.getD k 0 ∧ rHx2.2.2.2.getD k 0 = rHx1.2.2.getD k 0 at hrHx2_pres
  change ∀ a b, (∃ k, rHx1.1 ≤ k ∧ k < rHx2.1 ∧ rHx2.2.2.1.getD k 0 = a ∧ rHx2.2.2.2.getD k 0 = b) ↔
    ∃ bIdx < nBlk, ∃ blkV : V, blkL.getD bIdx 0 = nid blkV ∧
      ∃ v ∈ AT.toRootedTD.adhesion blkV, 0 < rIds.2.1.getD v 0 ∧
        ((a = rIds.1 + bIdx ∧ b = rIds.2.1.getD v 0 - 1) ∨
         (a = rIds.2.1.getD v 0 - 1 ∧ b = rIds.1 + bIdx)) at hrHx2_iff
  obtain ⟨hrIds_le, hrIds_mL, hrIds_vL, hrIds_vOf, hrIds_pos, hrIds_inv⟩ := hIds
  change rIds.1 ≤ nTot * B at hrIds_le
  change rIds.2.1.length = n at hrIds_mL
  change rIds.2.2.length = vOf0.length at hrIds_vL
  change ∀ id < rIds.1, rIds.2.2.getD id 0 ∈ D.bags F \ X ∧ rIds.2.2.getD id 0 < n ∧
    rIds.2.1.getD (rIds.2.2.getD id 0) 0 = id + 1 at hrIds_vOf
  change ∀ v < n, 0 < rIds.2.1.getD v 0 ↔ v ∈ D.bags F \ X at hrIds_pos
  change ∀ v < n, 0 < rIds.2.1.getD v 0 → rIds.2.1.getD v 0 - 1 < rIds.1 ∧
    rIds.2.2.getD (rIds.2.1.getD v 0 - 1) 0 = v at hrIds_inv
  obtain ⟨hrG_le, _, _, hrG_iff⟩ := hGEdges
  change rG.1 ≤ nTot * (B * B) at hrG_le
  change ∀ u v, (∃ e < rG.1, rG.2.1.getD e 0 = u ∧ rG.2.2.getD e 0 = v) ↔
    u < v ∧ ∃ x ∈ F, s(u, v) ∈ AT.edges x at hrG_iff
  obtain ⟨hrHx1_le, _, _, hrHx1_iff⟩ := hHx1
  change rHx1.1 ≤ 2 * rG.1 at hrHx1_le
  change ∀ a b, (∃ k < rHx1.1, rHx1.2.1.getD k 0 = a ∧ rHx1.2.2.getD k 0 = b) ↔
    ∃ e < rG.1, let mu := rIds.2.1.getD (rG.2.1.getD e 0) 0; let mv := rIds.2.1.getD (rG.2.2.getD e 0) 0;
      0 < mu ∧ 0 < mv ∧ ((a = mu - 1 ∧ b = mv - 1) ∨ (a = mv - 1 ∧ b = mu - 1)) at hrHx1_iff
  -- Step 6: Build CSR
  wr_set rCsr := refGraftBuildCSRModel (rIds.1 + nBlk) rHx2.1 rHx2.2.2.1 rHx2.2.2.2 head0 cur0 adj0
  have hHx2_lt : ∀ k < rHx2.1, rHx2.2.2.1.getD k 0 < rIds.1 + nBlk ∧ rHx2.2.2.2.getD k 0 < rIds.1 + nBlk := by
    intro k hk
    by_cases hk1 : k < rHx1.1
    · have hpres := hrHx2_pres k hk1
      rw [hpres.1, hpres.2]
      obtain ⟨e, he, hmu, hmv, hor⟩ := (hrHx1_iff (rHx1.2.1.getD k 0) (rHx1.2.2.getD k 0)).mp ⟨k, hk1, rfl, rfl⟩
      obtain ⟨_, x, _, hxe⟩ := (hrG_iff _ _).mp ⟨e, he, rfl, rfl⟩
      have huVG : rG.2.1.getD e 0 ∈ VG := by
        obtain ⟨u', hu', v', hv', _, _, _, hEq, _⟩ := (hAT.2 x _).mp hxe
        have : rG.2.1.getD e 0 ∈ s(u', v') := by rw [← hEq]; simp
        rcases Sym2.mem_iff.mp this with h | h; exact h ▸ hu'; exact h ▸ hv'
      have hvVG : rG.2.2.getD e 0 ∈ VG := by
        obtain ⟨u', hu', v', hv', _, _, _, hEq, _⟩ := (hAT.2 x _).mp hxe
        have : rG.2.2.getD e 0 ∈ s(u', v') := by rw [← hEq]; simp
        rcases Sym2.mem_iff.mp this with h | h; exact h ▸ hu'; exact h ▸ hv'
      have h1 := (hrIds_inv _ (hVGn _ huVG) hmu).1
      have h2 := (hrIds_inv _ (hVGn _ hvVG) hmv).1
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> wr_omega
    · obtain ⟨bIdx, hbIdx, blkV, _, v, hvAdh, hmv, hor⟩ :=
        (hrHx2_iff (rHx2.2.2.1.getD k 0) (rHx2.2.2.2.getD k 0)).mp ⟨k, by wr_omega, hk, rfl, rfl⟩
      have hvVG : v ∈ VG := hAT.1.1 blkV (D.adhesion_subset_bag blkV hvAdh)
      have h1 := (hrIds_inv v (hVGn v hvVG) hmv).1
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> wr_omega
  have hHx2_le_adj : rHx2.1 ≤ adj0.length := by wr_omega
  have hCsr := refGraftBuildCSRModel_spec (rIds.1 + nBlk) rHx2.1 rHx2.2.2.1 rHx2.2.2.2 head0 cur0 adj0
    hhead0_len hcur0_len hHx2_le_adj (fun e he => (hHx2_lt e he).1)
  obtain ⟨_, hrCsr_aL, _, hrCsr_end, hrCsr_mono, hrCsr_iff⟩ := hCsr
  change rCsr.2.length = adj0.length at hrCsr_aL
  change rCsr.1.getD (rIds.1 + nBlk) 0 = rHx2.1 at hrCsr_end
  change ∀ u < rIds.1 + nBlk, rCsr.1.getD u 0 ≤ rCsr.1.getD (u + 1) 0 at hrCsr_mono
  change ∀ u < rIds.1 + nBlk, ∀ v,
    (∃ pos, rCsr.1.getD u 0 ≤ pos ∧ pos < rCsr.1.getD (u + 1) 0 ∧ rCsr.2.getD pos 0 = v) ↔
    ∃ e < rHx2.1, rHx2.2.2.1.getD e 0 = u ∧ rHx2.2.2.2.getD e 0 = v at hrCsr_iff
  -- Define φ : Fin (rIds.1 + nBlk) → ℕ ⊕ V mapping into explorationMinusX
  let blkVOf : (bIdx : ℕ) → bIdx < nBlk → V := fun bIdx hb => (hblk_inB bIdx hb).choose
  have hblkVOf_spec : ∀ bIdx (hb : bIdx < nBlk), blkVOf bIdx hb ∈ Bset ∧ blkL.getD bIdx 0 = nid (blkVOf bIdx hb) :=
    fun bIdx hb => (hblk_inB bIdx hb).choose_spec
  have hblkVOf_eq : ∀ {i j : ℕ} (hi : i < nBlk) (hj : j < nBlk), i = j → blkVOf i hi = blkVOf j hj :=
    fun _ _ h => by subst h; rfl
  let φ : Fin (rIds.1 + nBlk) → ℕ ⊕ V := fun u =>
    if hu : u.1 < rIds.1 then Sum.inl (rIds.2.2.getD u.1 0)
    else Sum.inr (blkVOf (u.1 - rIds.1) (by wr_omega))
  have hφ_mem : ∀ u : Fin (rIds.1 + nBlk), φ u ∈ explorationMinusX G VG D Tpref X := by
    intro u; dsimp only [φ]
    split_ifs with hu
    · obtain ⟨hvFX, _, _⟩ := hrIds_vOf u.1 hu
      obtain ⟨hvF, hvX⟩ := Finset.mem_sdiff.mp hvFX
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hvF, rfl⟩), ?_⟩
      intro hmem; obtain ⟨x, hxX, hxEq⟩ := Finset.mem_image.mp hmem
      exact hvX (Sum.inl.inj hxEq ▸ hxX)
    · have hbB := (hblkVOf_spec (u.1 - rIds.1) (by wr_omega)).1
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hbB, rfl⟩), ?_⟩
      intro hmem; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hmem; cases hEq
  have hφ_inj : Function.Injective φ := by
    intro u v hEq; dsimp only [φ] at hEq
    split_ifs at hEq with hu hv hv
    · have hv_eq := Sum.inl.inj hEq
      have h1 := (hrIds_vOf u.1 hu).2.2
      have h2 := (hrIds_vOf v.1 hv).2.2
      rw [hv_eq] at h1
      exact Fin.ext (by wr_omega)
    · have hb_eq := Sum.inr.inj hEq
      have h1 := (hblkVOf_spec (u.1 - rIds.1) (by wr_omega)).2
      have h2 := (hblkVOf_spec (v.1 - rIds.1) (by wr_omega)).2
      rw [hb_eq] at h1
      have hnd_inj := List.nodup_iff_injective_getElem.mp hblk_nd
      have hget_eq : (blkL.take nBlk)[u.1 - rIds.1]'(by rw [List.length_take]; wr_omega) =
          (blkL.take nBlk)[v.1 - rIds.1]'(by rw [List.length_take]; wr_omega) := by
        rw [List.getElem_take, List.getElem_take,
          ← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega), h1, h2]
      have hfin := hnd_inj (a₁ := ⟨u.1 - rIds.1, by rw [List.length_take]; wr_omega⟩)
        (a₂ := ⟨v.1 - rIds.1, by rw [List.length_take]; wr_omega⟩) hget_eq
      have hval := congrArg Fin.val hfin; dsimp only at hval
      exact Fin.ext (by wr_omega)
  have hφ_surj : ∀ a ∈ explorationMinusX G VG D Tpref X, ∃ u : Fin (rIds.1 + nBlk), φ u = a := by
    intro a ha
    obtain ⟨haV, haX⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_union.mp haV with haL | haR
    · obtain ⟨v, hvE, rfl⟩ := Finset.mem_image.mp haL
      have hvX : v ∉ X := fun hx => haX (Finset.mem_image.mpr ⟨v, hx, rfl⟩)
      have hvFX : v ∈ D.bags F \ X := Finset.mem_sdiff.mpr ⟨hvE, hvX⟩
      have hvVG : v ∈ VG := by
        obtain ⟨x, _, hvx⟩ := (D.mem_bags_iff).mp hvE; exact hAT.1.1 x hvx
      have hpos : 0 < rIds.2.1.getD v 0 := (hrIds_pos v (hVGn v hvVG)).mpr hvFX
      obtain ⟨hlt_v, hv_inv⟩ := hrIds_inv v (hVGn v hvVG) hpos
      refine ⟨⟨rIds.2.1.getD v 0 - 1, by wr_omega⟩, ?_⟩
      dsimp only [φ]; simp only [hlt_v, ↓reduceDIte, hv_inv]
    · obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp haR
      obtain ⟨bIdx, hbIdx, hb_eq⟩ := hblk_surj b hbB
      refine ⟨⟨rIds.1 + bIdx, by wr_omega⟩, ?_⟩
      dsimp only [φ]
      simp only [show ¬ (rIds.1 + bIdx < rIds.1) by wr_omega, ↓reduceDIte]
      congr 1
      rw [hblkVOf_eq (by wr_omega) hbIdx (by wr_omega)]
      exact hinj ((hblkVOf_spec bIdx hbIdx).2.symm.trans hb_eq)
  -- Define SimpleGraph G_hx on Fin (rIds.1 + nBlk) as pullback of explorationGraph via φ
  let G_hx : SimpleGraph (Fin (rIds.1 + nBlk)) := {
    Adj := fun u v => (explorationGraph G VG D Tpref X).Adj (φ u) (φ v)
    symm := ⟨fun _ _ h => SimpleGraph.Adj.symm h⟩
    loopless := ⟨fun u h => (explorationGraph G VG D Tpref X).loopless.irrefl (φ u) h⟩
  }
  -- Show CSR adjacency matches G_hx
  have hG_hx_iff : ∀ (u v : Fin (rIds.1 + nBlk)), G_hx.Adj u v ↔
      ∃ pos, rCsr.1.getD u.1 0 ≤ pos ∧ pos < rCsr.1.getD (u.1 + 1) 0 ∧ rCsr.2.getD pos 0 = v.1 := by
    intro u v
    rw [hrCsr_iff u.1 u.2 v.1]
    change (explorationGraph G VG D Tpref X).Adj (φ u) (φ v) ↔ _
    dsimp only [φ]
    split_ifs with hu hv hv
    · wr_set vu := rIds.2.2.getD u.1 0
      wr_set vv := rIds.2.2.getD v.1 0
      obtain ⟨hvuFX, hvu_n, hvu_m⟩ := hrIds_vOf u.1 hu
      obtain ⟨hvvFX, hvv_n, hvv_m⟩ := hrIds_vOf v.1 hv
      have hvuE : vu ∈ exploredVertices G VG D Tpref X := (Finset.mem_sdiff.mp hvuFX).1
      have hvvE : vv ∈ exploredVertices G VG D Tpref X := (Finset.mem_sdiff.mp hvvFX).1
      constructor
      · rintro ⟨_, _, hadj⟩
        have hne : vu ≠ vv := G.ne_of_adj hadj
        have hexF : ∃ x ∈ F, s(vu, vv) ∈ AT.edges x :=
          (refGraft_edges_of_prefix_iff hAT hFpref hvuE hvvE).mp hadj
        by_cases hlt_v : vu < vv
        · obtain ⟨e, he, heu, hev⟩ := (hrG_iff vu vv).mpr ⟨hlt_v, hexF⟩
          obtain ⟨k, hk, hku, hkv⟩ := (hrHx1_iff u.1 v.1).mpr
            ⟨e, he, by rw [heu, hvu_m]; wr_omega, by rw [hev, hvv_m]; wr_omega,
              Or.inl ⟨by rw [heu, hvu_m]; wr_omega, by rw [hev, hvv_m]; wr_omega⟩⟩
          have hpres := hrHx2_pres k hk
          exact ⟨k, lt_of_lt_of_le hk hrHx2_ge, hpres.1.trans hku, hpres.2.trans hkv⟩
        · have hgt_v : vv < vu := by wr_omega
          have hexF' : ∃ x ∈ F, s(vv, vu) ∈ AT.edges x := by rwa [Sym2.eq_swap]
          obtain ⟨e, he, heu, hev⟩ := (hrG_iff vv vu).mpr ⟨hgt_v, hexF'⟩
          obtain ⟨k, hk, hku, hkv⟩ := (hrHx1_iff u.1 v.1).mpr
            ⟨e, he, by rw [heu, hvv_m]; wr_omega, by rw [hev, hvu_m]; wr_omega,
              Or.inr ⟨by rw [hev, hvu_m]; wr_omega, by rw [heu, hvv_m]; wr_omega⟩⟩
          have hpres := hrHx2_pres k hk
          exact ⟨k, lt_of_lt_of_le hk hrHx2_ge, hpres.1.trans hku, hpres.2.trans hkv⟩
      · rintro ⟨k, hk, hku, hkv⟩
        by_cases hk1 : k < rHx1.1
        · have hpres := hrHx2_pres k hk1
          rw [hpres.1] at hku; rw [hpres.2] at hkv
          obtain ⟨e, he, hmu, hmv, hor⟩ := (hrHx1_iff u.1 v.1).mp ⟨k, hk1, hku, hkv⟩
          obtain ⟨_, x, _, hxe⟩ := (hrG_iff _ _).mp ⟨e, he, rfl, rfl⟩
          have hadj_e : G.Adj (rG.2.1.getD e 0) (rG.2.2.getD e 0) := by
            obtain ⟨a, _, b, _, _, _, hab, hEq, _⟩ := (hAT.2 x _).mp hxe
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
          have haVG : rG.2.1.getD e 0 ∈ VG := by
            obtain ⟨a, ha, b, hb, _, _, _, hEq, _⟩ := (hAT.2 x _).mp hxe
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hbVG : rG.2.2.getD e 0 ∈ VG := by
            obtain ⟨a, ha, b, hb, _, _, _, hEq, _⟩ := (hAT.2 x _).mp hxe
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hinv1 := (hrIds_inv _ (hVGn _ haVG) hmu).2
          have hinv2 := (hrIds_inv _ (hVGn _ hbVG) hmv).2
          rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have h1 : vu = rG.2.1.getD e 0 := by dsimp only [vu]; rw [ha]; exact hinv1
            have h2 : vv = rG.2.2.getD e 0 := by dsimp only [vv]; rw [hb]; exact hinv2
            exact ⟨hvuE, hvvE, by rw [h1, h2]; exact hadj_e⟩
          · have h1 : vu = rG.2.2.getD e 0 := by dsimp only [vu]; rw [ha]; exact hinv2
            have h2 : vv = rG.2.1.getD e 0 := by dsimp only [vv]; rw [hb]; exact hinv1
            exact ⟨hvuE, hvvE, by rw [h1, h2]; exact hadj_e.symm⟩
        · obtain ⟨_, _, _, _, _, _, _, hor⟩ := (hrHx2_iff u.1 v.1).mp ⟨k, by wr_omega, hk, hku, hkv⟩
          rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩ <;> wr_omega
    · wr_set vu := rIds.2.2.getD u.1 0
      wr_set bIdx := v.1 - rIds.1
      wr_set b := blkVOf bIdx (by wr_omega)
      obtain ⟨hvuFX, hvu_n, hvu_m⟩ := hrIds_vOf u.1 hu
      obtain ⟨hbB, hb_eq⟩ := hblkVOf_spec bIdx (by wr_omega)
      constructor
      · rintro ⟨_, hvuAdh⟩
        obtain ⟨k, _, hk, hku, hkv⟩ := (hrHx2_iff u.1 v.1).mpr
          ⟨bIdx, by wr_omega, b, hb_eq, vu, hvuAdh, by rw [hvu_m]; wr_omega,
            Or.inr ⟨by rw [hvu_m]; wr_omega, by wr_omega⟩⟩
        exact ⟨k, hk, hku, hkv⟩
      · rintro ⟨k, hk, hku, hkv⟩
        by_cases hk1 : k < rHx1.1
        · have hpres := hrHx2_pres k hk1
          rw [hpres.1] at hku; rw [hpres.2] at hkv
          obtain ⟨e, he, hmu, hmv, hor⟩ := (hrHx1_iff u.1 v.1).mp ⟨k, hk1, hku, hkv⟩
          obtain ⟨_, x, _, hxe⟩ := (hrG_iff _ _).mp ⟨e, he, rfl, rfl⟩
          have haVG : rG.2.1.getD e 0 ∈ VG := by
            obtain ⟨a, ha, b', hb', _, _, _, hEq, _⟩ := (hAT.2 x _).mp hxe
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hbVG : rG.2.2.getD e 0 ∈ VG := by
            obtain ⟨a, ha, b', hb', _, _, _, hEq, _⟩ := (hAT.2 x _).mp hxe
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have h1 := (hrIds_inv _ (hVGn _ haVG) hmu).1
          have h2 := (hrIds_inv _ (hVGn _ hbVG) hmv).1
          rcases hor with ⟨_, h⟩ | ⟨_, h⟩ <;> wr_omega
        · obtain ⟨bIdx', hbIdx', blkV', hblkV'_eq, w, hwAdh, hmw, hor⟩ :=
            (hrHx2_iff u.1 v.1).mp ⟨k, by wr_omega, hk, hku, hkv⟩
          rcases hor with ⟨h1, _⟩ | ⟨h1, h2⟩
          · wr_omega
          · have hbIdx_eq : bIdx' = bIdx := by wr_omega
            subst hbIdx_eq
            have hblk_eq : blkV' = b := hinj (hblkV'_eq.symm.trans hb_eq)
            subst hblk_eq
            have hwVG : w ∈ VG := hAT.1.1 b (D.adhesion_subset_bag b hwAdh)
            have hw_eq : w = vu := by
              have hinv := (hrIds_inv w (hVGn w hwVG) hmw).2
              dsimp only [vu]; rw [h1]; exact hinv.symm
            exact ⟨hbB, hw_eq ▸ hwAdh⟩
    · wr_set vv := rIds.2.2.getD v.1 0
      wr_set bIdx := u.1 - rIds.1
      wr_set b := blkVOf bIdx (by wr_omega)
      obtain ⟨hvvFX, hvv_n, hvv_m⟩ := hrIds_vOf v.1 hv
      obtain ⟨hbB, hb_eq⟩ := hblkVOf_spec bIdx (by wr_omega)
      constructor
      · rintro ⟨_, hvvAdh⟩
        obtain ⟨k, _, hk, hku, hkv⟩ := (hrHx2_iff u.1 v.1).mpr
          ⟨bIdx, by wr_omega, b, hb_eq, vv, hvvAdh, by rw [hvv_m]; wr_omega,
            Or.inl ⟨by wr_omega, by rw [hvv_m]; wr_omega⟩⟩
        exact ⟨k, hk, hku, hkv⟩
      · rintro ⟨k, hk, hku, hkv⟩
        by_cases hk1 : k < rHx1.1
        · have hpres := hrHx2_pres k hk1
          rw [hpres.1] at hku; rw [hpres.2] at hkv
          obtain ⟨e, he, hmu, hmv, hor⟩ := (hrHx1_iff u.1 v.1).mp ⟨k, hk1, hku, hkv⟩
          obtain ⟨_, x, _, hxe⟩ := (hrG_iff _ _).mp ⟨e, he, rfl, rfl⟩
          have haVG : rG.2.1.getD e 0 ∈ VG := by
            obtain ⟨a, ha, b', hb', _, _, _, hEq, _⟩ := (hAT.2 x _).mp hxe
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hbVG : rG.2.2.getD e 0 ∈ VG := by
            obtain ⟨a, ha, b', hb', _, _, _, hEq, _⟩ := (hAT.2 x _).mp hxe
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have h1 := (hrIds_inv _ (hVGn _ haVG) hmu).1
          have h2 := (hrIds_inv _ (hVGn _ hbVG) hmv).1
          rcases hor with ⟨h, _⟩ | ⟨h, _⟩ <;> wr_omega
        · obtain ⟨bIdx', hbIdx', blkV', hblkV'_eq, w, hwAdh, hmw, hor⟩ :=
            (hrHx2_iff u.1 v.1).mp ⟨k, by wr_omega, hk, hku, hkv⟩
          rcases hor with ⟨h1, h2⟩ | ⟨_, h2⟩
          · have hbIdx_eq : bIdx' = bIdx := by wr_omega
            subst hbIdx_eq
            have hblk_eq : blkV' = b := hinj (hblkV'_eq.symm.trans hb_eq)
            subst hblk_eq
            have hwVG : w ∈ VG := hAT.1.1 b (D.adhesion_subset_bag b hwAdh)
            have hw_eq : w = vv := by
              have hinv := (hrIds_inv w (hVGn w hwVG) hmw).2
              dsimp only [vv]; rw [h2]; exact hinv.symm
            exact ⟨hbB, hw_eq ▸ hwAdh⟩
          · wr_omega
    · constructor
      · intro h; exact False.elim h
      · rintro ⟨k, hk, hku, hkv⟩
        by_cases hk1 : k < rHx1.1
        · have hpres := hrHx2_pres k hk1
          rw [hpres.1] at hku; rw [hpres.2] at hkv
          obtain ⟨e, he, hmu, hmv, hor⟩ := (hrHx1_iff u.1 v.1).mp ⟨k, hk1, hku, hkv⟩
          obtain ⟨_, x, _, hxe⟩ := (hrG_iff _ _).mp ⟨e, he, rfl, rfl⟩
          have haVG : rG.2.1.getD e 0 ∈ VG := by
            obtain ⟨a, ha, b', hb', _, _, _, hEq, _⟩ := (hAT.2 x _).mp hxe
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hbVG : rG.2.2.getD e 0 ∈ VG := by
            obtain ⟨a, ha, b', hb', _, _, _, hEq, _⟩ := (hAT.2 x _).mp hxe
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have h1 := (hrIds_inv _ (hVGn _ haVG) hmu).1
          have h2 := (hrIds_inv _ (hVGn _ hbVG) hmv).1
          rcases hor with ⟨h, _⟩ | ⟨h, _⟩ <;> wr_omega
        · obtain ⟨_, _, blkV', _, w, hwAdh, hmw, hor⟩ :=
            (hrHx2_iff u.1 v.1).mp ⟨k, by wr_omega, hk, hku, hkv⟩
          have hwVG : w ∈ VG := hAT.1.1 blkV' (D.adhesion_subset_bag blkV' hwAdh)
          have hwlt := (hrIds_inv w (hVGn w hwVG) hmw).1
          rcases hor with ⟨_, h2'⟩ | ⟨h1', _⟩ <;> wr_omega
  -- Step 7: BFS components on CSR
  have hcsr_valid : ∀ u < rIds.1 + nBlk, rCsr.1.getD u 0 ≤ rCsr.1.getD (u + 1) 0 ∧
      rCsr.1.getD (u + 1) 0 ≤ rCsr.2.length ∧
      ∀ e, rCsr.1.getD u 0 ≤ e → e < rCsr.1.getD (u + 1) 0 → rCsr.2.getD e 0 < rIds.1 + nBlk := by
    intro u hu
    have hmono : ∀ a ≤ rIds.1 + nBlk, rCsr.1.getD a 0 ≤ rHx2.1 := by
      intro a ha
      suffices ∀ d, a + d = rIds.1 + nBlk → rCsr.1.getD a 0 ≤ rCsr.1.getD (rIds.1 + nBlk) 0 by
        rw [← hrCsr_end]; exact this (rIds.1 + nBlk - a) (by wr_omega)
      intro d; induction d generalizing a with
      | zero => intro h; rw [show a = rIds.1 + nBlk by wr_omega]
      | succ d ih => intro h; exact le_trans (hrCsr_mono a (by wr_omega)) (ih (a + 1) (by wr_omega) (by wr_omega))
    refine ⟨hrCsr_mono u hu, le_trans (hmono (u + 1) (by wr_omega)) (by rw [hrCsr_aL]; exact hHx2_le_adj), ?_⟩
    intro e he1 he2
    obtain ⟨k, hk, _, hkv⟩ := (hrCsr_iff u hu (rCsr.2.getD e 0)).mp ⟨e, he1, he2, rfl⟩
    rw [← hkv]; exact (hHx2_lt k hk).2
  have hnoBlkBlk : ∀ (u v : Fin (rIds.1 + nBlk)), rIds.1 ≤ u.1 → rIds.1 ≤ v.1 → ¬ G_hx.Adj u v := by
    intro u v hu hv
    change ¬ (explorationGraph G VG D Tpref X).Adj (φ u) (φ v)
    dsimp only [φ]
    simp only [show ¬ u.1 < rIds.1 by wr_omega, show ¬ v.1 < rIds.1 by wr_omega, ↓reduceDIte]
    exact id
  wr_set rBfs := refGraftBfsCompsModel rIds.1 nBlk rCsr.1 rCsr.2 isUnb0 blkOf0 qBfs0
  have hBfs := refGraft_bfsComps_spec hcsr_valid G_hx hG_hx_iff hnoBlkBlk hisU0_len hblkOf0_len hqBfs0_cap
  obtain ⟨hrBfs_le, hrBfs_cL, hrBfs_uL, hrBfs_bL, hrBfs_lt, hrBfs_eqR, hrBfs_info⟩ := hBfs
  have ⟨eUnit, h1, h2, h3, h4, h5, h6, h7⟩ :=
    refGraft_build_eUnit hAT hpref hne hmin hinj hVGn hblk_nd hblk_len hblk_surj
      hrIds_vOf hrIds_pos hrIds_inv blkVOf hblkVOf_spec φ (fun _ => rfl) hφ_mem hφ_inj hφ_surj
      G_hx (fun _ _ => Iff.rfl) hrBfs_lt hrBfs_eqR hrBfs_info
  exact ⟨{
    expOrd := expOrd
    numV := rIds.1
    mapV := rIds.2.1
    vOf := rIds.2.2
    nEdges := rG.1
    edgeU := rG.2.1
    edgeV := rG.2.2
    inBlk := rHx2.2.1
    numComps := rBfs.1
    compId := rBfs.2.1
    isUnb := rBfs.2.2.1
    blkOfCid := rBfs.2.2.2.1
    hnTot := hnTot_eq
    hexp_nd := hexp_nd
    hexp_mem := hexp_mem
    hexp_topDown := hexp_topDown
    hnumV_le := hrIds_le
    hmapV_len := hrIds_mL
    hvOf_len := by rw [hrIds_vL]; exact hvOf_cap
    hvOf_spec := hrIds_vOf
    hmapV_pos_iff := hrIds_pos
    hmapV_inv := hrIds_inv
    hnEdges_le := hrG_le
    hedge_spec := hrG_iff
    hinBlk_len := hrHx2_inL
    hinBlk_zero := hrHx2_zero
    hinBlk_set := hrHx2_set
    hnumComps_le := hrBfs_le
    hcompId_len := hrBfs_cL
    hisUnb_len := hrBfs_uL
    hblkOfCid_len := hrBfs_bL
    hcompId_lt := hrBfs_lt
    eUnit := eUnit
    hisUnb_iff := h1
    hisUnb_zero_iff := h2
    hisUnb_bool := h3
    hunb_vert_iff := h4
    hunb_blk_iff := h5
    hblk_comp_iff := h6
    hblk_only_self := h7
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end RefGraftPhase1Bridge

/-! ## Section 3: Phase 2a → `refGraftUnitIface` -/

section RefGraftPhase2aBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact Phase 2a semantic bridge: `refGraftComputeIfacesModel` writes the exact sorted list
`(refGraftUnitIface G VG AT.toRootedTD Tpref X (p1.eUnit cid)).sort (· ≤ ·)` into
`(ifaceLen, ifaceFlat)` for every `cid < p1.numComps`. -/
theorem refGraft_phase2a_spec
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ}
    {n B cap nTot nBlk : ℕ} {nid : V → ℕ} {blkL blL bagFlat inXL ifaceFlat0 : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c ω X)
    (hB_ge : ∀ u ∈ refGraftUnits G VG AT.toRootedTD Tpref X,
      (refGraftUnitIface G VG AT.toRootedTD Tpref X u).card ≤ B)
    (hinj : Function.Injective nid) (hVGn : ∀ v ∈ VG, v < n)
    (hinX : ∀ v < n, inXL.getD v 0 = if v ∈ X then 1 else 0)
    (hbl : ∀ x : V, blL.getD (nid x) 0 = (AT.bag x).card ∧ (AT.bag x).card ≤ B)
    (hbag : ∀ x : V, flatRow bagFlat B (nid x) = encodeBagRow B (AT.bag x))
    (hblk_mem : ∀ bIdx < nBlk, ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, blkL.getD bIdx 0 = nid b)
    (hblk_surj : ∀ b ∈ blockages G VG AT.toRootedTD Tpref X, ∃ bIdx < nBlk, blkL.getD bIdx 0 = nid b)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (hflat0 : ifaceFlat0.length = p1.numComps * B) :
    let r := refGraftComputeIfacesModel p1.numComps p1.nEdges nBlk p1.numV B
      p1.edgeU p1.edgeV blkL blL bagFlat inXL p1.mapV p1.compId ifaceFlat0
    r.1.length = p1.numComps ∧ r.2.length = p1.numComps * B ∧
    (∀ cid (hcid : cid < p1.numComps),
      let I := refGraftUnitIface G VG AT.toRootedTD Tpref X (p1.eUnit ⟨cid, hcid⟩).1
      r.1.getD cid 0 = I.card ∧ I.card ≤ B ∧
      (flatRow r.2 B cid).take (r.1.getD cid 0) = I.sort (· ≤ ·)) := by
  wr_set D := AT.toRootedTD
  wr_set F := exploration G VG D Tpref X
  wr_set N_H := p1.numV + nBlk
  have hcomp_get0 : ∀ u < N_H, p1.compId.getD u 0 = p1.compId.getD u N_H := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by rw [p1.hcompId_len]; exact hu),
      List.getD_eq_getElem _ _ (by rw [p1.hcompId_len]; exact hu)]
  -- Helper: target set equals refGraftUnitIface for every cid < p1.numComps
  have htarget_eq : ∀ cid (hcid : cid < p1.numComps),
      refGraftTargetIfaceSet p1.nEdges nBlk p1.numV B p1.edgeU p1.edgeV blkL blL bagFlat inXL p1.mapV p1.compId cid =
        refGraftUnitIface G VG D Tpref X (p1.eUnit ⟨cid, hcid⟩).1 := by
    intro cid hcid
    -- Helper: mem of refGraftEdgeIfaceSet
    have hedge_mem : ∀ x, x ∈ refGraftEdgeIfaceSet p1.edgeU p1.edgeV inXL p1.mapV p1.compId p1.nEdges cid ↔
        ∃ e < p1.nEdges,
          (inXL.getD (p1.edgeU.getD e 0) 0 = 0 ∧ inXL.getD (p1.edgeV.getD e 0) 0 = 1 ∧
            p1.compId.getD (p1.mapV.getD (p1.edgeU.getD e 0) 0 - 1) 0 = cid ∧ p1.edgeV.getD e 0 = x) ∨
          (inXL.getD (p1.edgeU.getD e 0) 0 ≠ 0 ∧ inXL.getD (p1.edgeV.getD e 0) 0 = 0 ∧
            p1.compId.getD (p1.mapV.getD (p1.edgeV.getD e 0) 0 - 1) 0 = cid ∧ p1.edgeU.getD e 0 = x) := by
      intro x
      simp only [refGraftEdgeIfaceSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
        · exact ⟨e, he, Or.inl ⟨h1, h2, h3, rfl⟩⟩
        · exact ⟨e, he, Or.inr ⟨h1, h2, h3, rfl⟩⟩
      · rintro ⟨e, he, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
        · exact Or.inl ⟨e, ⟨he, h1, h2, h3⟩, h4⟩
        · exact Or.inr ⟨e, ⟨he, h1, h2, h3⟩, h4⟩
    -- Helper: mem of refGraftBagRowXSet for encoded bag
    have hbagRowX_mem : ∀ (b : V) (x : ℕ),
        x ∈ refGraftBagRowXSet (encodeBagRow B (AT.bag b)) inXL (AT.bag b).card ↔ x ∈ AT.bag b ∩ X := by
      intro b x
      have hlen : ((AT.bag b).sort (· ≤ ·)).length = (AT.bag b).card := Finset.length_sort _
      have hget : ∀ (j : ℕ) (hj : j < (AT.bag b).card), (encodeBagRow B (AT.bag b)).getD j 0 =
          ((AT.bag b).sort (· ≤ ·))[j]'(by rw [hlen]; exact hj) := fun j hj => by
        unfold encodeBagRow
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; wr_omega),
          List.getElem_append_left (by rw [hlen]; exact hj)]
      simp only [refGraftBagRowXSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_inter]
      constructor
      · rintro ⟨j, ⟨hj, hin1⟩, rfl⟩
        rw [hget j hj] at hin1 ⊢
        have hmem_b : ((AT.bag b).sort (· ≤ ·))[j]'(by rw [hlen]; exact hj) ∈ AT.bag b :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have hvVG : ((AT.bag b).sort (· ≤ ·))[j]'(by rw [hlen]; exact hj) ∈ VG := hAT.1.1 b hmem_b
        have hmem_X : ((AT.bag b).sort (· ≤ ·))[j]'(by rw [hlen]; exact hj) ∈ X := by
          by_contra hx
          rw [hinX _ (hVGn _ hvVG), ite_eq_right_iff.mpr fun h => absurd h hx] at hin1; wr_omega
        exact ⟨hmem_b, hmem_X⟩
      · rintro ⟨hxb, hxX⟩
        obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxb)
        have hj' : j < (AT.bag b).card := by rwa [hlen] at hj
        refine ⟨j, ⟨hj', ?_⟩, ?_⟩
        · rw [hget j hj', hjx, hinX x (hVGn x (hAT.1.1 b hxb)), ite_eq_left_iff.mpr fun h => absurd hxX h]
        · rw [hget j hj', hjx]
    -- Helper: mem of refGraftBlkIfaceSet
    have hblk_if_mem : ∀ x, x ∈ refGraftBlkIfaceSet p1.numV B blkL blL bagFlat inXL p1.compId nBlk cid ↔
        ∃ bIdx < nBlk, ∃ b ∈ blockages G VG D Tpref X,
          blkL.getD bIdx 0 = nid b ∧ p1.compId.getD (p1.numV + bIdx) N_H = cid ∧ x ∈ AT.bag b ∩ X := by
      intro x
      simp only [refGraftBlkIfaceSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨bIdx, ⟨hbIdx, hbc⟩, hx⟩
        obtain ⟨b, hbB, hb_eq⟩ := hblk_mem bIdx hbIdx
        rw [hcomp_get0 (p1.numV + bIdx) (by wr_omega)] at hbc
        rw [hb_eq, (hbl b).1, hbag b, hbagRowX_mem b x] at hx
        exact ⟨bIdx, hbIdx, b, hbB, hb_eq, hbc, hx⟩
      · rintro ⟨bIdx, hbIdx, b, _, hb_eq, hbc, hx⟩
        refine ⟨bIdx, ⟨hbIdx, by rw [hcomp_get0 (p1.numV + bIdx) (by wr_omega)]; exact hbc⟩, ?_⟩
        rw [hb_eq, (hbl b).1, hbag b, hbagRowX_mem b x]; exact hx
    -- Split by unit kind: unblocked C vs blocked b
    cases hu_case : (p1.eUnit ⟨cid, hcid⟩).1 with
    | unblocked C =>
      have hCmem := (p1.eUnit ⟨cid, hcid⟩).2
      rw [hu_case] at hCmem
      have hC_unb_col : IsCollectedComp G VG D Tpref X C ∧ IsUnblocked G VG D Tpref X C := by
        rcases Finset.mem_union.mp hCmem with hL | hR
        · obtain ⟨C', hC', hEq⟩ := Finset.mem_image.mp hL
          have : C' = C := RefGraftUnit.unblocked.inj hEq; subst this
          obtain ⟨hcol, hunb⟩ := Finset.mem_filter.mp hC'
          exact ⟨(mem_collectedComps_iff hAT.1 hpref hne hmin).mp hcol, hunb⟩
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hR; cases hEq
      ext x
      dsimp only [refGraftUnitIface, refGraftTargetIfaceSet]
      rw [Finset.mem_union, hedge_mem x, hblk_if_mem x,
        refGraft_openNeigh_eq_edges_union_blk hAT hpref hne hmin hC_unb_col.1 hC_unb_col.2]
      constructor
      · rintro (⟨e, he, hor⟩ | ⟨bIdx, hbIdx, b, hbB, hb_eq, hbc, hx⟩)
        · left
          obtain ⟨_, t, htF, hte⟩ := (p1.hedge_spec _ _).mp ⟨e, he, rfl, rfl⟩
          have htu_mem : p1.edgeU.getD e 0 ∈ AT.bag t ∧ p1.edgeV.getD e 0 ∈ AT.bag t := by
            obtain ⟨a, ha, b', hb', _, _, hab, hEq, htop⟩ := (hAT.2 t _).mp hte
            have hts := D.topEdgeNode_spec hAT.1 ha hb' hab
            rw [htop] at hts
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1 ▸ hts.1.1, h2 ▸ hts.1.2⟩
            · exact ⟨h1 ▸ hts.1.2, h2 ▸ hts.1.1⟩
          have huVG : p1.edgeU.getD e 0 ∈ VG := hAT.1.1 t htu_mem.1
          have hvVG : p1.edgeV.getD e 0 ∈ VG := hAT.1.1 t htu_mem.2
          rcases hor with ⟨hu0, hv1, hcid_u, rfl⟩ | ⟨hnu, hv0, hcid_v, rfl⟩
          · have huX : p1.edgeU.getD e 0 ∉ X := by
              intro hx; rw [hinX _ (hVGn _ huVG), ite_eq_left_iff.mpr fun h => absurd hx h] at hu0; wr_omega
            have hvX : p1.edgeV.getD e 0 ∈ X := by
              by_contra hx; rw [hinX _ (hVGn _ hvVG), ite_eq_right_iff.mpr fun h => absurd h hx] at hv1; wr_omega
            have huFX : p1.edgeU.getD e 0 ∈ D.bags F \ X :=
              Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, htF, htu_mem.1⟩, huX⟩
            have hpos := (p1.hmapV_pos_iff _ (hVGn _ huVG)).mpr huFX
            have hlt_u := (p1.hmapV_inv _ (hVGn _ huVG) hpos).1
            rw [hcomp_get0 _ (by wr_omega)] at hcid_u
            have huC : p1.edgeU.getD e 0 ∈ C := (p1.hunb_vert_iff cid hcid C hu_case _ huFX).mpr hcid_u
            exact ⟨hvX, t, htF, p1.edgeU.getD e 0, Finset.mem_inter.mpr ⟨huC, htu_mem.1⟩, hte⟩
          · have hvX : p1.edgeV.getD e 0 ∉ X := by
              intro hx; rw [hinX _ (hVGn _ hvVG), ite_eq_left_iff.mpr fun h => absurd hx h] at hv0; wr_omega
            have huX : p1.edgeU.getD e 0 ∈ X := by
              by_contra hx; rw [hinX _ (hVGn _ huVG), ite_eq_right_iff.mpr fun h => absurd h hx] at hnu; wr_omega
            have hvFX : p1.edgeV.getD e 0 ∈ D.bags F \ X :=
              Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, htF, htu_mem.2⟩, hvX⟩
            have hpos := (p1.hmapV_pos_iff _ (hVGn _ hvVG)).mpr hvFX
            have hlt_v := (p1.hmapV_inv _ (hVGn _ hvVG) hpos).1
            rw [hcomp_get0 _ (by wr_omega)] at hcid_v
            have hvC : p1.edgeV.getD e 0 ∈ C := (p1.hunb_vert_iff cid hcid C hu_case _ hvFX).mpr hcid_v
            exact ⟨huX, t, htF, p1.edgeV.getD e 0, Finset.mem_inter.mpr ⟨hvC, htu_mem.2⟩, by rwa [Sym2.eq_swap]⟩
        · right
          have hbA := (p1.hunb_blk_iff cid hcid C hu_case bIdx hbIdx b hb_eq).mpr hbc
          exact ⟨b, hbA, hx⟩
      · rintro (⟨hxX, t, htF, u, huCt, hte⟩ | ⟨b, hbA, hx⟩)
        · left
          obtain ⟨huC, hut⟩ := Finset.mem_inter.mp huCt
          have hu_sdiff := hC_unb_col.1.subset_vg_sdiff_X hAT.1 hpref hne hmin huC
          obtain ⟨huVG, huX⟩ := Finset.mem_sdiff.mp hu_sdiff
          have htu_mem : u ∈ AT.bag t ∧ x ∈ AT.bag t ∧ u ≠ x := by
            obtain ⟨a, ha, b', hb', _, _, hab, hEq, htop⟩ := (hAT.2 t _).mp hte
            have hts := D.topEdgeNode_spec hAT.1 ha hb' hab
            rw [htop] at hts
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1 ▸ hts.1.1, h2 ▸ hts.1.2, h1 ▸ h2 ▸ G.ne_of_adj hab⟩
            · exact ⟨h1 ▸ hts.1.2, h2 ▸ hts.1.1, h1 ▸ h2 ▸ (G.ne_of_adj hab).symm⟩
          have hxVG : x ∈ VG := hAT.1.1 t htu_mem.2.1
          have huFX : u ∈ D.bags F \ X :=
            Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, htF, hut⟩, huX⟩
          have hpos := (p1.hmapV_pos_iff u (hVGn u huVG)).mpr huFX
          have hlt_u := (p1.hmapV_inv u (hVGn u huVG) hpos).1
          have hu_cid : p1.compId.getD (p1.mapV.getD u 0 - 1) 0 = cid := by
            rw [hcomp_get0 _ (by wr_omega)]
            exact (p1.hunb_vert_iff cid hcid C hu_case u huFX).mp huC
          by_cases hux : u < x
          · obtain ⟨e, he, heu, hev⟩ := (p1.hedge_spec u x).mpr ⟨hux, t, htF, hte⟩
            refine ⟨e, he, Or.inl ⟨by rw [heu, hinX u (hVGn u huVG), ite_eq_right_iff.mpr fun h => absurd h huX],
              by rw [hev, hinX x (hVGn x hxVG), ite_eq_left_iff.mpr fun h => absurd hxX h],
              by rw [heu]; exact hu_cid, hev⟩⟩
          · have hxu : x < u := by wr_omega
            have hte' : s(x, u) ∈ AT.edges t := by rwa [Sym2.eq_swap]
            obtain ⟨e, he, heu, hev⟩ := (p1.hedge_spec x u).mpr ⟨hxu, t, htF, hte'⟩
            refine ⟨e, he, Or.inr ⟨by rw [heu, hinX x (hVGn x hxVG), ite_eq_left_iff.mpr fun h => absurd hxX h]; wr_omega,
              by rw [hev, hinX u (hVGn u huVG), ite_eq_right_iff.mpr fun h => absurd h huX],
              by rw [hev]; exact hu_cid, heu⟩⟩
        · right
          have hbB : b ∈ blockages G VG D Tpref X := by
            change b ∈ assocBlockages G VG D Tpref X C at hbA
            simp only [assocBlockages, hC_unb_col.2, ↓reduceIte, Finset.mem_filter] at hbA; exact hbA.1
          obtain ⟨bIdx, hbIdx, hb_eq⟩ := hblk_surj b hbB
          have hbc := (p1.hunb_blk_iff cid hcid C hu_case bIdx hbIdx b hb_eq).mp hbA
          exact ⟨bIdx, hbIdx, b, hbB, hb_eq, hbc, hx⟩
    | blocked b =>
      have hbmem := (p1.eUnit ⟨cid, hcid⟩).2
      rw [hu_case] at hbmem
      have hbB : b ∈ blockages G VG D Tpref X := by
        rcases Finset.mem_union.mp hbmem with hL | hR
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hL; cases hEq
        · obtain ⟨b', hb', hEq⟩ := Finset.mem_image.mp hR
          have : b' = b := RefGraftUnit.blocked.inj hEq; subst this
          exact (Finset.mem_filter.mp hb').1
      obtain ⟨hno_v, honly_b⟩ := p1.hblk_only_self cid hcid b hu_case
      ext x
      dsimp only [refGraftUnitIface, refGraftTargetIfaceSet]
      rw [Finset.mem_union, hedge_mem x, hblk_if_mem x]
      constructor
      · rintro (⟨e, he, hor⟩ | ⟨bIdx, hbIdx, b', _, hb'_eq, hbc, hx⟩)
        · exfalso
          obtain ⟨_, t, htF, hte⟩ := (p1.hedge_spec _ _).mp ⟨e, he, rfl, rfl⟩
          have htu_mem : p1.edgeU.getD e 0 ∈ AT.bag t ∧ p1.edgeV.getD e 0 ∈ AT.bag t := by
            obtain ⟨a, ha, b', hb', _, _, hab, hEq, htop⟩ := (hAT.2 t _).mp hte
            have hts := D.topEdgeNode_spec hAT.1 ha hb' hab
            rw [htop] at hts
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1 ▸ hts.1.1, h2 ▸ hts.1.2⟩
            · exact ⟨h1 ▸ hts.1.2, h2 ▸ hts.1.1⟩
          rcases hor with ⟨hu0, _, hcid_u, _⟩ | ⟨_, hv0, hcid_v, _⟩
          · have huVG : p1.edgeU.getD e 0 ∈ VG := hAT.1.1 t htu_mem.1
            have huX : p1.edgeU.getD e 0 ∉ X := by
              intro hx; rw [hinX _ (hVGn _ huVG), ite_eq_left_iff.mpr fun h => absurd hx h] at hu0; wr_omega
            have huFX : p1.edgeU.getD e 0 ∈ D.bags F \ X :=
              Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, htF, htu_mem.1⟩, huX⟩
            have hpos := (p1.hmapV_pos_iff _ (hVGn _ huVG)).mpr huFX
            have hlt_u := (p1.hmapV_inv _ (hVGn _ huVG) hpos).1
            rw [hcomp_get0 _ (by wr_omega)] at hcid_u
            exact hno_v _ hlt_u hcid_u
          · have hvVG : p1.edgeV.getD e 0 ∈ VG := hAT.1.1 t htu_mem.2
            have hvX : p1.edgeV.getD e 0 ∉ X := by
              intro hx; rw [hinX _ (hVGn _ hvVG), ite_eq_left_iff.mpr fun h => absurd hx h] at hv0; wr_omega
            have hvFX : p1.edgeV.getD e 0 ∈ D.bags F \ X :=
              Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, htF, htu_mem.2⟩, hvX⟩
            have hpos := (p1.hmapV_pos_iff _ (hVGn _ hvVG)).mpr hvFX
            have hlt_v := (p1.hmapV_inv _ (hVGn _ hvVG) hpos).1
            rw [hcomp_get0 _ (by wr_omega)] at hcid_v
            exact hno_v _ hlt_v hcid_v
        · have hb'_nid := (honly_b bIdx hbIdx).mp hbc
          have : b' = b := hinj (hb'_eq.symm.trans hb'_nid)
          subst this; exact hx
      · intro hx
        right
        obtain ⟨bIdx, hbIdx, hb_eq⟩ := hblk_surj b hbB
        exact ⟨bIdx, hbIdx, b, hbB, hb_eq, (p1.hblk_comp_iff cid hcid b hu_case bIdx hbIdx hb_eq).1, hx⟩
  -- Apply refGraftComputeIfacesModel_spec
  have hcid_e : ∀ e < p1.nEdges,
      (inXL.getD (p1.edgeU.getD e 0) 0 = 0 → inXL.getD (p1.edgeV.getD e 0) 0 = 1 →
        p1.compId.getD (p1.mapV.getD (p1.edgeU.getD e 0) 0 - 1) 0 < p1.numComps) ∧
      (inXL.getD (p1.edgeU.getD e 0) 0 ≠ 0 → inXL.getD (p1.edgeV.getD e 0) 0 = 0 →
        p1.compId.getD (p1.mapV.getD (p1.edgeV.getD e 0) 0 - 1) 0 < p1.numComps) := by
    intro e he
    obtain ⟨_, t, htF, hte⟩ := (p1.hedge_spec _ _).mp ⟨e, he, rfl, rfl⟩
    have htu_mem : p1.edgeU.getD e 0 ∈ AT.bag t ∧ p1.edgeV.getD e 0 ∈ AT.bag t := by
      obtain ⟨a, ha, b', hb', _, _, hab, hEq, htop⟩ := (hAT.2 t _).mp hte
      have hts := D.topEdgeNode_spec hAT.1 ha hb' hab
      rw [htop] at hts
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hts.1.1, h2 ▸ hts.1.2⟩
      · exact ⟨h1 ▸ hts.1.2, h2 ▸ hts.1.1⟩
    constructor
    · intro hu0 _
      have huVG : p1.edgeU.getD e 0 ∈ VG := hAT.1.1 t htu_mem.1
      have huX : p1.edgeU.getD e 0 ∉ X := by
        intro hx; rw [hinX _ (hVGn _ huVG), ite_eq_left_iff.mpr fun h => absurd hx h] at hu0; wr_omega
      have hpos := (p1.hmapV_pos_iff _ (hVGn _ huVG)).mpr
        (Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, htF, htu_mem.1⟩, huX⟩)
      have hlt_u := (p1.hmapV_inv _ (hVGn _ huVG) hpos).1
      rw [hcomp_get0 _ (by wr_omega)]; exact p1.hcompId_lt _ (by wr_omega)
    · intro _ hv0
      have hvVG : p1.edgeV.getD e 0 ∈ VG := hAT.1.1 t htu_mem.2
      have hvX : p1.edgeV.getD e 0 ∉ X := by
        intro hx; rw [hinX _ (hVGn _ hvVG), ite_eq_left_iff.mpr fun h => absurd hx h] at hv0; wr_omega
      have hpos := (p1.hmapV_pos_iff _ (hVGn _ hvVG)).mpr
        (Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, htF, htu_mem.2⟩, hvX⟩)
      have hlt_v := (p1.hmapV_inv _ (hVGn _ hvVG) hpos).1
      rw [hcomp_get0 _ (by wr_omega)]; exact p1.hcompId_lt _ (by wr_omega)
  have hcid_b : ∀ bIdx < nBlk, p1.compId.getD (p1.numV + bIdx) 0 < p1.numComps := fun bIdx hb => by
    rw [hcomp_get0 _ (by wr_omega)]; exact p1.hcompId_lt _ (by wr_omega)
  have hcard_le : ∀ cid < p1.numComps,
      (refGraftTargetIfaceSet p1.nEdges nBlk p1.numV B p1.edgeU p1.edgeV blkL blL bagFlat inXL p1.mapV p1.compId cid).card ≤ B :=
    fun cid hcid => by rw [htarget_eq cid hcid]; exact hB_ge _ (p1.eUnit ⟨cid, hcid⟩).2
  have hSpec := refGraftComputeIfacesModel_spec p1.numComps p1.nEdges nBlk p1.numV B
    p1.edgeU p1.edgeV blkL blL bagFlat inXL p1.mapV p1.compId ifaceFlat0 hflat0 hcid_e hcid_b hcard_le
  wr_set r := refGraftComputeIfacesModel p1.numComps p1.nEdges nBlk p1.numV B
    p1.edgeU p1.edgeV blkL blL bagFlat inXL p1.mapV p1.compId ifaceFlat0
  refine ⟨hSpec.1, hSpec.2.1, fun cid hcid => ?_⟩
  obtain ⟨hbl_le, hpw, hmem⟩ := hSpec.2.2 cid hcid
  have hsort_eq : (flatRow r.2 B cid).take (r.1.getD cid 0) =
      (refGraftUnitIface G VG D Tpref X (p1.eUnit ⟨cid, hcid⟩).1).sort (· ≤ ·) :=
    refGraft_eq_finset_sort_of_pairwise hpw fun x => (hmem x).trans (by rw [htarget_eq cid hcid])
  have hlen_eq : r.1.getD cid 0 = (refGraftUnitIface G VG D Tpref X (p1.eUnit ⟨cid, hcid⟩).1).card := by
    have hlen_row : (flatRow r.2 B cid).length = B := flatRow_length hSpec.2.1 hcid
    have := congrArg List.length hsort_eq
    rw [List.length_take, hlen_row, Finset.length_sort, Nat.min_eq_left hbl_le] at this
    exact this
  exact ⟨hlen_eq, hB_ge _ (p1.eUnit ⟨cid, hcid⟩).2, hsort_eq⟩

end RefGraftPhase2aBridge

end MinorDecomp.Dyn

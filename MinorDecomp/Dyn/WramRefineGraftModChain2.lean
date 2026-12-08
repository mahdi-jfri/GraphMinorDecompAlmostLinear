module

public import MinorDecomp.Dyn.WramRefineGraftModChain1
public import MinorDecomp.Dyn.WramRefineGraftPhase2
public import MinorDecomp.Dyn.WramRefineGraftBridge2e

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# The bridge chain of phase 2 of a graft run (`WramRefineGraftModChain2`)

This file builds the input `RefGraftRun.d2` of `refGraftPhase2` from the output of phase 1 and
proves its facts (`RefGraftRun.valid2`). It then names the outputs of the bridges of phase 2:
the chains of the explored nodes (`RefGraftRun.cn`) and the trees of the units
(`RefGraftRun.p2b`).

The bound on the sizes of the interfaces that phase 2 asks for is read off from
`refGraftMod_target_eq`: the set that the model of the interfaces collects is the interface of
the unit. Its proof is the first part of the proof of `refGraft_phase2a_spec`, which keeps the
fact inside.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

section TargetEq

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The set that the model of the interfaces collects is the interface of the unit.** The
proof is the first part of the proof of `refGraft_phase2a_spec`. -/
theorem refGraftMod_target_eq
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ}
    {n B cap nTot nBlk : ℕ} {nid : V → ℕ} {blkL blL bagFlat inXL : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c ω X)
    (hinj : Function.Injective nid) (hVGn : ∀ v ∈ VG, v < n)
    (hinX : ∀ v < n, inXL.getD v 0 = if v ∈ X then 1 else 0)
    (hbl : ∀ x : V, blL.getD (nid x) 0 = (AT.bag x).card ∧ (AT.bag x).card ≤ B)
    (hbag : ∀ x : V, flatRow bagFlat B (nid x) = encodeBagRow B (AT.bag x))
    (hblk_mem : ∀ bIdx < nBlk, ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, blkL.getD bIdx 0 = nid b)
    (hblk_surj : ∀ b ∈ blockages G VG AT.toRootedTD Tpref X, ∃ bIdx < nBlk,
        blkL.getD bIdx 0 = nid b)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL) :
    ∀ cid (hcid : cid < p1.numComps),
      refGraftTargetIfaceSet p1.nEdges nBlk p1.numV B p1.edgeU p1.edgeV blkL blL bagFlat inXL
        p1.mapV p1.compId cid =
        refGraftUnitIface G VG AT.toRootedTD Tpref X (p1.eUnit ⟨cid, hcid⟩).1 := by
  wr_set D := AT.toRootedTD
  wr_set F := exploration G VG D Tpref X
  wr_set N_H := p1.numV + nBlk
  have hcomp_get0 : ∀ u < N_H, p1.compId.getD u 0 = p1.compId.getD u N_H := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by rw [p1.hcompId_len]; exact hu),
      List.getD_eq_getElem _ _ (by rw [p1.hcompId_len]; exact hu)]
  intro cid hcid
  -- Helper: mem of refGraftEdgeIfaceSet
  have hedge_mem : ∀ x,
      x ∈ refGraftEdgeIfaceSet p1.edgeU p1.edgeV inXL p1.mapV p1.compId p1.nEdges cid ↔
      ∃ e < p1.nEdges,
        (inXL.getD (p1.edgeU.getD e 0) 0 = 0 ∧ inXL.getD (p1.edgeV.getD e 0) 0 = 1 ∧
          p1.compId.getD (p1.mapV.getD (p1.edgeU.getD e 0) 0 - 1) 0 = cid ∧ p1.edgeV.getD e 0 = x) ∨
        (inXL.getD (p1.edgeU.getD e 0) 0 ≠ 0 ∧ inXL.getD (p1.edgeV.getD e 0) 0 = 0 ∧
          p1.compId.getD (p1.mapV.getD (p1.edgeV.getD e 0) 0 - 1) 0 = cid ∧
              p1.edgeU.getD e 0 = x) := by
    intro x
    simp only [refGraftEdgeIfaceSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
    constructor
    · rintro (⟨e, ⟨he, h1, h2, h3⟩, rfl⟩ | ⟨e, ⟨he, h1, h2, h3⟩, rfl⟩)
      · exact ⟨e, he, Or.inl ⟨h1, h2, h3, rfl⟩⟩
      · exact ⟨e, he, Or.inr ⟨h1, h2, h3, rfl⟩⟩
    · rintro ⟨e, he, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
      · exact Or.inl ⟨e, ⟨he, h1, h2, h3⟩, h4⟩
      · exact Or.inr ⟨e, ⟨he, h1, h2, h3⟩, h4⟩
  -- Helper: mem of refGraftBagRowXSet for encoded bag
  have hbagRowX_mem : ∀ (b : V) (x : ℕ),
      x ∈ refGraftBagRowXSet (encodeBagRow B (AT.bag b)) inXL (AT.bag b).card ↔
          x ∈ AT.bag b ∩ X := by
    intro b x
    have hlen : ((AT.bag b).sort (· ≤ ·)).length = (AT.bag b).card := Finset.length_sort _
    have hget : ∀ (j : ℕ) (hj : j < (AT.bag b).card), (encodeBagRow B (AT.bag b)).getD j 0 =
        ((AT.bag b).sort (· ≤ ·))[j]'(by rw [hlen]; exact hj) := fun j hj => by
      unfold encodeBagRow
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; wr_omega),
        List.getElem_append_left (by rw [hlen]; exact hj)]
    simp only [refGraftBagRowXSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
        Finset.mem_inter]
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
      · rw [hget j hj', hjx, hinX x (hVGn x (hAT.1.1 b hxb)),
          ite_eq_left_iff.mpr fun h => absurd hxX h]
      · rw [hget j hj', hjx]
  -- Helper: mem of refGraftBlkIfaceSet
  have hblk_if_mem : ∀ x,
      x ∈ refGraftBlkIfaceSet p1.numV B blkL blL bagFlat inXL p1.compId nBlk cid ↔
      ∃ bIdx < nBlk, ∃ b ∈ blockages G VG D Tpref X,
        blkL.getD bIdx 0 = nid b ∧ p1.compId.getD (p1.numV + bIdx) N_H = cid ∧
            x ∈ AT.bag b ∩ X := by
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
            intro hx; rw [hinX _ (hVGn _ huVG),
                ite_eq_left_iff.mpr fun h => absurd hx h] at hu0; wr_omega
          have hvX : p1.edgeV.getD e 0 ∈ X := by
            by_contra hx; rw [hinX _ (hVGn _ hvVG),
                ite_eq_right_iff.mpr fun h => absurd h hx] at hv1; wr_omega
          have huFX : p1.edgeU.getD e 0 ∈ D.bags F \ X :=
            Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, htF, htu_mem.1⟩, huX⟩
          have hpos := (p1.hmapV_pos_iff _ (hVGn _ huVG)).mpr huFX
          have hlt_u := (p1.hmapV_inv _ (hVGn _ huVG) hpos).1
          rw [hcomp_get0 _ (by wr_omega)] at hcid_u
          have huC : p1.edgeU.getD e 0 ∈ C :=
            (p1.hunb_vert_iff cid hcid C hu_case _ huFX).mpr hcid_u
          exact ⟨hvX, t, htF, p1.edgeU.getD e 0, Finset.mem_inter.mpr ⟨huC, htu_mem.1⟩, hte⟩
        · have hvX : p1.edgeV.getD e 0 ∉ X := by
            intro hx; rw [hinX _ (hVGn _ hvVG),
                ite_eq_left_iff.mpr fun h => absurd hx h] at hv0; wr_omega
          have huX : p1.edgeU.getD e 0 ∈ X := by
            by_contra hx; rw [hinX _ (hVGn _ huVG),
                ite_eq_right_iff.mpr fun h => absurd h hx] at hnu; wr_omega
          have hvFX : p1.edgeV.getD e 0 ∈ D.bags F \ X :=
            Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, htF, htu_mem.2⟩, hvX⟩
          have hpos := (p1.hmapV_pos_iff _ (hVGn _ hvVG)).mpr hvFX
          have hlt_v := (p1.hmapV_inv _ (hVGn _ hvVG) hpos).1
          rw [hcomp_get0 _ (by wr_omega)] at hcid_v
          have hvC : p1.edgeV.getD e 0 ∈ C :=
            (p1.hunb_vert_iff cid hcid C hu_case _ hvFX).mpr hcid_v
          exact ⟨huX, t, htF, p1.edgeV.getD e 0, Finset.mem_inter.mpr ⟨hvC, htu_mem.2⟩,
              by rwa [Sym2.eq_swap]⟩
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
          refine ⟨e, he, Or.inl ⟨by rw [heu, hinX u (hVGn u huVG),
              ite_eq_right_iff.mpr fun h => absurd h huX],
            by rw [hev, hinX x (hVGn x hxVG), ite_eq_left_iff.mpr fun h => absurd hxX h],
            by rw [heu]; exact hu_cid, hev⟩⟩
        · have hxu : x < u := by wr_omega
          have hte' : s(x, u) ∈ AT.edges t := by rwa [Sym2.eq_swap]
          obtain ⟨e, he, heu, hev⟩ := (p1.hedge_spec x u).mpr ⟨hxu, t, htF, hte'⟩
          refine ⟨e, he, Or.inr ⟨by rw [heu, hinX x (hVGn x hxVG),
              ite_eq_left_iff.mpr fun h => absurd hxX h]; wr_omega,
            by rw [hev, hinX u (hVGn u huVG), ite_eq_right_iff.mpr fun h => absurd h huX],
            by rw [hev]; exact hu_cid, heu⟩⟩
      · right
        have hbB : b ∈ blockages G VG D Tpref X := by
          change b ∈ assocBlockages G VG D Tpref X C at hbA
          simp only [assocBlockages, hC_unb_col.2, ↓reduceIte,
              Finset.mem_filter] at hbA; exact hbA.1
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
            intro hx; rw [hinX _ (hVGn _ huVG),
                ite_eq_left_iff.mpr fun h => absurd hx h] at hu0; wr_omega
          have huFX : p1.edgeU.getD e 0 ∈ D.bags F \ X :=
            Finset.mem_sdiff.mpr ⟨(D.mem_bags_iff).mpr ⟨t, htF, htu_mem.1⟩, huX⟩
          have hpos := (p1.hmapV_pos_iff _ (hVGn _ huVG)).mpr huFX
          have hlt_u := (p1.hmapV_inv _ (hVGn _ huVG) hpos).1
          rw [hcomp_get0 _ (by wr_omega)] at hcid_u
          exact hno_v _ hlt_u hcid_u
        · have hvVG : p1.edgeV.getD e 0 ∈ VG := hAT.1.1 t htu_mem.2
          have hvX : p1.edgeV.getD e 0 ∉ X := by
            intro hx; rw [hinX _ (hVGn _ hvVG),
                ite_eq_left_iff.mpr fun h => absurd hx h] at hv0; wr_omega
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
      exact ⟨bIdx, hbIdx, b, hbB, hb_eq, (p1.hblk_comp_iff cid hcid b hu_case bIdx hbIdx hb_eq).1,
          hx⟩
end TargetEq

namespace RefGraftRun

variable {ws : ℕ} (R : RefGraftRun ws)

/-! ## The facts of phase 1 that phase 2 reads -/

/-- Below the number of vertices of `H`, the default of `compId` does not matter. -/
lemma comp_get0 : ∀ u < R.p1.numV + R.d.BV.length,
    R.p1.compId.getD u 0 = R.p1.compId.getD u (R.p1.numV + R.d.BV.length) := fun u hu => by
  rw [List.getD_eq_getElem _ _ (by rw [R.p1.hcompId_len]; exact hu),
    List.getD_eq_getElem _ _ (by rw [R.p1.hcompId_len]; exact hu)]

/-- A vertex of an explored bag outside `X` has a number, and the unit of that number is below
the number of units (`RefGraftPhase1Out.hmapV_pos_iff`, `RefGraftPhase1Out.hcompId_lt`). -/
lemma p1_vert {v : ℕ}
    (hv : v ∈ R.d.D.toRootedTD.bags (exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD
      R.d.W.toFinset R.d.X))
    (hX : R.d.inX.getD v 0 = 0) :
    1 ≤ R.p1.mapV.getD v 0 ∧ R.p1.mapV.getD v 0 - 1 < R.p1.compId.length ∧
      R.p1.compId.getD (R.p1.mapV.getD v 0 - 1) 0 < R.p1.numComps := by
  obtain ⟨t, -, ht⟩ := (R.d.D.toRootedTD.mem_bags_iff).mp hv
  have hvn : v < R.d.n := Finset.mem_range.mp (R.hAT.1.1 t ht)
  have hvX : v ∉ R.d.X := by
    intro hx; rw [R.hinX v hvn, ite_eq_left hx] at hX; wr_omega
  have hpos := (R.p1.hmapV_pos_iff v hvn).mpr (Finset.mem_sdiff.mpr ⟨hv, hvX⟩)
  have hinv := (R.p1.hmapV_inv v hvn hpos).1
  have hlen := R.p1.hcompId_len
  refine ⟨hpos, by wr_omega, ?_⟩
  rw [R.comp_get0 _ (by wr_omega)]
  exact R.p1.hcompId_lt _ (by wr_omega)

/-- Both ends of an edge of phase 1 lie in the bag of an explored node. The edge lies in the
bag of its top node (`RootedTD.topEdgeNode_spec`). -/
lemma p1_edge {e : ℕ} (he : e < R.p1.nEdges) :
    ∃ t ∈ exploration R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X,
      R.p1.edgeU.getD e 0 ∈ R.d.D.bag t ∧ R.p1.edgeV.getD e 0 ∈ R.d.D.bag t := by
  obtain ⟨_, t, htF, hte⟩ := (R.p1.hedge_spec _ _).mp ⟨e, he, rfl, rfl⟩
  obtain ⟨a, ha, b', hb', _, _, hab, hEq, htop⟩ := (R.hAT.2 t _).mp hte
  have hts := R.d.D.toRootedTD.topEdgeNode_spec R.hAT.1 ha hb' hab
  rw [htop] at hts
  refine ⟨t, htF, ?_⟩
  rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ hts.1.1, h2 ▸ hts.1.2⟩
  · exact ⟨h1 ▸ hts.1.2, h2 ▸ hts.1.1⟩

/-- An entry of the bag row of a node, below its size, is a vertex of its bag. -/
lemma bag_entry (x : Fin R.d.m) {j : ℕ} (hj : j < R.d.a.bagLen.getD (R.d.nid x) 0) :
    (flatRow R.d.a.bag (dynBagCap R.d.k) (R.d.nid x)).getD j 0 ∈ R.d.D.bag x := by
  rw [R.hbag x]
  rw [(R.hbl x).1] at hj
  exact refGraftMod_encodeBagRow_getD_mem hj

/-- The lengths of the lists of phase 1 that phase 2 reads. -/
lemma p1_lens :
    R.p1.nEdges ≤ R.p1.edgeU.length ∧ R.p1.nEdges ≤ R.p1.edgeV.length ∧
    R.d.nTot ≤ R.p1.expOrd.length ∧ R.p1.numV ≤ R.d.nTot * dynBagCap R.d.k ∧
    R.p1.nEdges ≤ R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) ∧
    R.p1.numComps ≤ R.p1.numV + R.d.BV.length := by
  obtain ⟨hex, -, -, -, -, hU, hV, -⟩ := R.p1_eq
  obtain ⟨hGle, hUl, hVl, -⟩ := R.edges_facts
  have hP := R.size_prods
  have hbuf := R.bufLen_eq
  have hn := R.p1.hnEdges_le
  rw [hU, hV, hex, hUl, hVl, RefGraftPhase1In.expOrd_length]
  change _ ≤ (R.s 2).length ∧ _ ≤ (R.s 3).length ∧ _ ≤ (R.s 0).length ∧ _
  rw [R.sL 2, R.sL 3, R.sL 0]
  exact ⟨by wr_omega, by wr_omega, by wr_omega, R.p1.hnumV_le, hn, R.p1.hnumComps_le⟩

/-! ## The input of phase 2 -/

/-- The input of phase 2. The lists of phase 1 are those of `p1`. The arrays of the units have
exactly `numComps` entries, and the other buffers are cut to the lengths that phase 2 asks
for. -/
noncomputable def d2 : RefGraftPhase2In where
  numComps := R.p1.numComps
  nEdges := R.p1.nEdges
  nBlk := R.d.BV.length
  numV := R.p1.numV
  nTot := R.d.nTot
  cap := R.d.h.cap
  B := dynBagCap R.d.k
  mX := expandSubBase R.d.sBL R.d.ms R.d.ms
  S_base := R.d.sBase
  localCap := R.d.localCap
  maxNodes := R.d.maxNodes
  edgeU := R.p1.edgeU
  edgeV := R.p1.edgeV
  blk := R.d.blkL
  bagLen := R.d.a.bagLen
  bagFlat := R.d.a.bag
  inX := R.d.inX
  mapV := R.p1.mapV
  compId := R.p1.compId
  ifaceLen0 := (R.s 16).take R.p1.numComps
  ifaceFlat0 := (R.s 17).take (R.p1.numComps * dynBagCap R.d.k)
  expOrd := R.p1.expOrd
  head0 := (R.s 18).take R.p1.numComps
  count0 := (R.s 19).take R.p1.numComps
  last0 := (R.s 20).take R.p1.numComps
  cnNode0 := (R.s 21).take R.d.maxNodes
  cnNext0 := (R.s 22).take R.d.maxNodes
  ctx0 := (R.s 23).take 24
  leftL := R.d.a.left
  rightL := R.d.a.right
  height := R.d.a.height
  inBlk := R.p1.inBlk
  isUnb := R.p1.isUnb.take R.p1.numComps
  blkOfCid := R.p1.blkOfCid.take R.p1.numComps
  inF := R.d.inF
  locPar0 := (R.s 24).take R.d.localCap
  locLeft0 := (R.s 25).take R.d.localCap
  locRight0 := (R.s 26).take R.d.localCap
  locBL0 := (R.s 27).take R.d.localCap
  locBag0 := (R.s 28).take (R.d.localCap * dynBagCap R.d.k)
  xBagLen0 := (R.s 29).take R.d.maxNodes
  xBag0 := (R.s 30).take (R.d.maxNodes * dynBagCap R.d.k)
  unitRoot0 := (R.s 31).take R.p1.numComps
  unitWeight0 := (R.s 32).take R.p1.numComps

/-- The sizes of phase 2, bounded by the products that the buffers have room for. -/
lemma sizes2 :
    R.p1.numComps ≤ R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k) + R.d.nReach ∧
    R.p1.numComps * dynBagCap R.d.k ≤ 2 * (R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k)) ∧
    R.d.localCap ≤ R.d.mX + 4 * (R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k)) ∧
    R.d.localCap * dynBagCap R.d.k ≤
      R.d.mX * (dynBagCap R.d.k * dynBagCap R.d.k) +
        4 * (R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k)) ∧
    R.d.maxNodes ≤ R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k) ∧
    R.d.maxNodes * dynBagCap R.d.k = R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k) ∧
    R.d.nTot * dynBagCap R.d.k ≤ R.d.maxNodes := by
  obtain ⟨-, -, -, hnV, -, hnC⟩ := R.p1_lens
  obtain ⟨hP1, -, hP3, hP4, hP5, hP6⟩ := R.size_prods
  have hB := R.B_pos
  have hBB : dynBagCap R.d.k ≤ dynBagCap R.d.k * dynBagCap R.d.k := Nat.le_mul_self _
  have hc1 : R.p1.numComps * dynBagCap R.d.k ≤
      (R.d.nTot * dynBagCap R.d.k + R.d.BV.length) * dynBagCap R.d.k :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have hc2 : (R.d.nTot * dynBagCap R.d.k + R.d.BV.length) * dynBagCap R.d.k =
      R.d.nTot * (dynBagCap R.d.k * dynBagCap R.d.k) + R.d.BV.length * dynBagCap R.d.k := by
    ring
  have hc3 := (R.size_prods).2.1
  have hl1 : R.d.localCap * dynBagCap R.d.k =
      R.d.mX * dynBagCap R.d.k + 2 * (R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k)) +
        R.d.nReach * dynBagCap R.d.k + R.d.BV.length * dynBagCap R.d.k := by
    unfold RefGraftIn.localCap RefGraftIn.sBase; ring
  have hl2 : R.d.mX * dynBagCap R.d.k ≤ R.d.mX * (dynBagCap R.d.k * dynBagCap R.d.k) :=
    Nat.mul_le_mul_left _ hBB
  have hm1 : R.d.maxNodes * dynBagCap R.d.k =
      R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k) := by
    unfold RefGraftIn.maxNodes; ring
  have hm2 : R.d.nTot * dynBagCap R.d.k ≤ R.d.maxNodes := Nat.mul_le_mul_right _ hP5
  have hlc : R.d.localCap = R.d.mX + 2 * (R.d.nReach * dynBagCap R.d.k) + R.d.nReach +
      R.d.BV.length := rfl
  have hmx : R.d.maxNodes = R.d.nReach * dynBagCap R.d.k := rfl
  have hN : R.d.nReach ≤ R.d.nReach * (dynBagCap R.d.k * dynBagCap R.d.k) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hB hB)
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hm1, hm2⟩

/-- The bag stride is at least `19`. -/
lemma B_ge : 19 ≤ dynBagCap R.d.k := by
  unfold dynBagCap dynEllAut leanDynWidth; wr_omega

/-- The sizes of phase 2 fit in a buffer. -/
lemma buf2 :
    R.p1.numComps ≤ R.d.bufLen ∧ R.p1.numComps * dynBagCap R.d.k ≤ R.d.bufLen ∧
    R.d.maxNodes ≤ R.d.bufLen ∧ R.d.maxNodes * dynBagCap R.d.k ≤ R.d.bufLen ∧
    R.d.localCap ≤ R.d.bufLen ∧ R.d.localCap * dynBagCap R.d.k ≤ R.d.bufLen ∧
    24 ≤ R.d.bufLen := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := R.sizes2
  have hbuf := R.bufLen_eq
  have hB := R.B_ge
  have hBB : dynBagCap R.d.k ≤ dynBagCap R.d.k * dynBagCap R.d.k := Nat.le_mul_self _
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-- A buffer cut to a length that fits has that length. -/
lemma take_len (i k : ℕ) (hk : k ≤ R.d.bufLen) (hi : i < 53 := by wr_omega) :
    ((R.s i).take k).length = k := by
  rw [List.length_take, R.sL i hi]; wr_omega

/-! ## The bridges of phase 2 -/

/-- The rows of the interfaces have the lengths that phase 2a asks for. -/
lemma hflat0 : R.d2.ifaceFlat0.length = R.p1.numComps * dynBagCap R.d.k :=
  R.take_len 17 _ R.buf2.2.1

/-- The interfaces of the units (`refGraft_phase2a_spec`). -/
theorem if2 :
    R.d2.rIf.1.length = R.p1.numComps ∧ R.d2.rIf.2.length = R.p1.numComps * dynBagCap R.d.k ∧
    (∀ cid (hcid : cid < R.p1.numComps),
      let I := refGraftUnitIface R.d.G (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X
        (R.p1.eUnit ⟨cid, hcid⟩).1
      R.d2.rIf.1.getD cid 0 = I.card ∧ I.card ≤ dynBagCap R.d.k ∧
      (flatRow R.d2.rIf.2 (dynBagCap R.d.k) cid).take (R.d2.rIf.1.getD cid 0) =
        I.sort (· ≤ ·)) :=
  refGraft_phase2a_spec R.hAT R.hpref R.hne R.hp.closure R.hB_ge R.hinj R.hVGn R.hinX R.hbl
    R.hbag R.hblk_get R.hblk_surj R.p1 R.hflat0

/-- The chains of the explored nodes (`refGraft_collectCN_spec`). -/
noncomputable def cnSub :=
  refGraft_collectCN_spec (cnNode0 := R.d2.cnNode0) (cnNext0 := R.d2.cnNext0) R.hAT R.hpref
    R.hne R.hp.closure R.hinj R.hlt R.hVGn R.hinX R.hbl R.hbag R.p1 R.sizes2.2.2.2.2.2.2
    (R.take_len 21 _ R.buf2.2.2.1) (R.take_len 22 _ R.buf2.2.2.1)

/-- The chains of the explored nodes. -/
noncomputable def cn : RefGraftCNOut R.d.G (Finset.range R.d.n) R.d.D R.d.W.toFinset R.d.X
    R.d.n (dynBagCap R.d.k) R.d.h.cap R.d.nTot R.d.BV.length R.d.maxNodes R.d.nid R.d.blkL
    R.p1 :=
  R.cnSub.1

/-- The lists of `cn` are the model of the chains of `d2`. -/
lemma cn_eq :
    R.cn.nCN = R.d2.rCN.1 ∧ R.cn.compHead = R.d2.rCN.2.1 ∧ R.cn.compCount = R.d2.rCN.2.2.1 ∧
    R.cn.cnNode = R.d2.rCN.2.2.2.2.1 ∧ R.cn.cnNext = R.d2.rCN.2.2.2.2.2 :=
  R.cnSub.2

/-- The base of the slots of the blockages leaves room for the chains and for one node per unit. -/
lemma hS_base3 : expandSubBase R.d.sBL R.d.ms R.d.ms + R.cn.nCN + R.p1.numComps ≤ R.d.sBase := by
  have h1 := R.cn.hnCN_le
  have h2 := R.sizes2.2.2.2.2.2.2
  have h3 : R.d.sBase = R.d.mX + 2 * R.d.maxNodes + R.d.nReach := rfl
  have h4 := R.p1_lens.2.2.2.1
  have h5 := R.p1_lens.2.2.2.2.2
  have h6 := (R.size_prods).2.2.2.2.2
  rw [← R.hp.mX_eq]
  wr_omega

/-- The base of the slots of the blockages leaves room for the chains. -/
lemma hS_base : expandSubBase R.d.sBL R.d.ms R.d.ms + R.cn.nCN ≤ R.d.sBase := by
  have := R.hS_base3
  wr_omega

/-- The trees of the units (`refGraft_buildCompTrees_spec`). -/
noncomputable def p2bSub :=
  refGraft_buildCompTrees_spec (mX := expandSubBase R.d.sBL R.d.ms R.d.ms)
    (S_base := R.d.sBase)
    (localCap := R.d.localCap) (unitRoot0 := R.d2.unitRoot0) (unitWeight0 := R.d2.unitWeight0)
    R.hAT R.hpref R.hne R.hp.closure R.hinj R.hlt R.hVGn R.hleft R.hright R.hdisj R.hch R.hbl
    R.hbag R.hheight R.hp.inF_len R.hinF R.hp.inX_len R.hinX R.hblk_len R.hblk_get R.hblk_surj
    R.p1
    R.if2.1 R.if2.2.1 R.if2.2.2 R.cn R.sizes2.2.2.2.2.2.2 R.hS_base le_rfl R.B_pos
    (R.take_len 31 _ R.buf2.1) (R.take_len 32 _ R.buf2.1)

/-- The trees of the units. -/
noncomputable def p2b : RefGraftPhase2bOut R.d.G (Finset.range R.d.n) R.d.D R.d.W.toFinset R.d.X
    R.d.n (dynBagCap R.d.k) R.d.h.cap R.d.nTot R.d.BV.length R.d.maxNodes
    (expandSubBase R.d.sBL R.d.ms R.d.ms) R.d.sBase
    R.d.localCap R.d.nid R.d.blkL R.p1 R.cn :=
  R.p2bSub.1

/-- The bridge of the trees, read with the lists of `d2`: the model of the trees of `d2` keeps
the marks `inF`, gives the lists of `p2b`, and each step has the facts that the builder of one
tree asks for. -/
lemma p2b_spec :
    R.d2.rT.1 = R.d.inF ∧
    R.p2b.locPar = R.d2.rT.2.1.1 ∧ R.p2b.locLeft = R.d2.rT.2.1.2.1 ∧
    R.p2b.locRight = R.d2.rT.2.1.2.2.1 ∧ R.p2b.locBL = R.d2.rT.2.1.2.2.2.1 ∧
    R.p2b.locBag = R.d2.rT.2.1.2.2.2.2.1 ∧ R.p2b.unitRoot = R.d2.rT.2.2.1 ∧
    R.p2b.unitWeight = R.d2.rT.2.2.2 ∧
    (∀ cid < R.d2.numComps,
      RefGraftOneCompValid R.d2.cap R.d2.mX R.d2.S_base R.d2.localCap R.d2.B R.d2.numV
        R.d2.maxNodes R.d2.numComps cid R.d2.rCN.2.2.2.2.1 R.d2.rCN.2.2.2.2.2 R.d2.leftL
        R.d2.rightL R.d2.bagLen R.d2.bagFlat R.d2.inX R.d2.inBlk R.d2.mapV R.d2.compId
        R.d2.rIf.1 R.d2.rIf.2 R.d2.isUnb R.d2.blkOfCid R.d2.blk R.d2.rCN.2.1 R.d2.rCN.2.2.1
        (R.d2.rTAt cid) ∧
      R.d2.rCN.2.2.1.getD cid 0 ≤ R.d2.maxNodes) := by
  have h := R.p2bSub.2
  obtain ⟨-, e2, e3, e4, e5⟩ := R.cn_eq
  dsimp only at h
  change R.cn.compHead = _ at e2
  change R.cn.compCount = _ at e3
  change R.cn.cnNode = _ at e4
  change R.cn.cnNext = _ at e5
  unfold RefGraftPhase2In.rT RefGraftPhase2In.rTAt
  rw [← e2, ← e3, ← e4, ← e5]
  exact h

/-- The trees of the unblocked units have at most `nTot * B` nodes in all: each tree has a node
for each entry of its chain, and the chains have `nCN ≤ nTot * B` entries in all. -/
lemma totalNodes_le : R.d2.totalNodes ≤ R.d.nTot * dynBagCap R.d.k := by
  have hsum := R.cn.hsum_cnt
  have hle := R.cn.hnCN_le
  obtain ⟨-, -, e3, -, -⟩ := R.cn_eq
  have h : R.d2.totalNodes ≤ ∑ cid ∈ Finset.range R.p1.numComps, R.cn.compCount.getD cid 0 := by
    unfold RefGraftPhase2In.totalNodes
    rw [e3]
    exact Finset.sum_le_sum fun cid _ => by split_ifs <;> simp
  wr_omega

/-- The facts of the edges that phase 2 asks for. -/
lemma v2_edges : ∀ e < R.p1.nEdges,
    R.p1.edgeU.getD e 0 < R.d.inX.length ∧ R.p1.edgeV.getD e 0 < R.d.inX.length ∧
    (R.d.inX.getD (R.p1.edgeU.getD e 0) 0 = 0 → R.d.inX.getD (R.p1.edgeV.getD e 0) 0 = 1 →
      1 ≤ R.p1.mapV.getD (R.p1.edgeU.getD e 0) 0 ∧
      R.p1.mapV.getD (R.p1.edgeU.getD e 0) 0 - 1 < R.p1.compId.length ∧
      R.p1.compId.getD (R.p1.mapV.getD (R.p1.edgeU.getD e 0) 0 - 1) 0 < R.p1.numComps) ∧
    (R.d.inX.getD (R.p1.edgeU.getD e 0) 0 ≠ 0 → R.d.inX.getD (R.p1.edgeV.getD e 0) 0 = 0 →
      1 ≤ R.p1.mapV.getD (R.p1.edgeV.getD e 0) 0 ∧
      R.p1.mapV.getD (R.p1.edgeV.getD e 0) 0 - 1 < R.p1.compId.length ∧
      R.p1.compId.getD (R.p1.mapV.getD (R.p1.edgeV.getD e 0) 0 - 1) 0 < R.p1.numComps) := by
  intro e he
  obtain ⟨t, htF, hu, hv⟩ := R.p1_edge he
  have hFb : ∀ v ∈ R.d.D.bag t, v ∈ R.d.D.toRootedTD.bags (exploration R.d.G
      (Finset.range R.d.n) R.d.D.toRootedTD R.d.W.toFinset R.d.X) := fun v hv =>
    (R.d.D.toRootedTD.mem_bags_iff).mpr ⟨t, htF, hv⟩
  have hun : R.p1.edgeU.getD e 0 < R.d.n := Finset.mem_range.mp (R.hAT.1.1 t hu)
  have hvn : R.p1.edgeV.getD e 0 < R.d.n := Finset.mem_range.mp (R.hAT.1.1 t hv)
  rw [R.hp.inX_len]
  exact ⟨hun, hvn, fun h0 _ => R.p1_vert (hFb _ hu) h0, fun _ h0 => R.p1_vert (hFb _ hv) h0⟩

/-- The facts of the blockages that phase 2 asks for. -/
lemma v2_blk : ∀ bIdx < R.d.BV.length,
    R.d.blkL.getD bIdx 0 < R.d.h.cap ∧
    R.d.a.bagLen.getD (R.d.blkL.getD bIdx 0) 0 ≤ dynBagCap R.d.k ∧
    R.p1.compId.getD (R.p1.numV + bIdx) 0 < R.p1.numComps ∧
    ∀ j < R.d.a.bagLen.getD (R.d.blkL.getD bIdx 0) 0,
      (flatRow R.d.a.bag (dynBagCap R.d.k) (R.d.blkL.getD bIdx 0)).getD j 0 <
        R.d.inX.length := by
  intro bIdx hb
  obtain ⟨b, -, hbe⟩ := R.hblk_get bIdx hb
  rw [hbe, R.hp.inX_len, R.comp_get0 _ (by wr_omega)]
  refine ⟨R.hlt b, by rw [(R.hbl b).1]; exact (R.hbl b).2, R.p1.hcompId_lt _ (by wr_omega),
    fun j hj => ?_⟩
  exact Finset.mem_range.mp (R.hAT.1.1 b (R.bag_entry b hj))

/-- The bound on the interfaces that phase 2 asks for (`refGraftMod_target_eq`). -/
lemma v2_iface : ∀ cid < R.p1.numComps,
    (refGraftTargetIfaceSet R.p1.nEdges R.d.BV.length R.p1.numV (dynBagCap R.d.k)
      R.p1.edgeU R.p1.edgeV R.d.blkL R.d.a.bagLen R.d.a.bag R.d.inX R.p1.mapV R.p1.compId
      cid).card ≤ dynBagCap R.d.k := by
  intro cid hcid
  rw [refGraftMod_target_eq R.hAT R.hpref R.hne R.hp.closure R.hinj R.hVGn R.hinX R.hbl R.hbag
    R.hblk_get R.hblk_surj R.p1 cid hcid]
  exact R.hB_ge _ (R.p1.eUnit ⟨cid, hcid⟩).2

/-- The facts of the explored nodes that phase 2 asks for. -/
lemma v2_expl : ∀ i < R.d.nTot,
    R.p1.expOrd.getD i 0 < R.d.h.cap ∧
    R.d.a.bagLen.getD (R.p1.expOrd.getD i 0) 0 ≤ dynBagCap R.d.k ∧
    ∀ j < R.d.a.bagLen.getD (R.p1.expOrd.getD i 0) 0,
      (flatRow R.d.a.bag (dynBagCap R.d.k) (R.p1.expOrd.getD i 0)).getD j 0 <
        R.d.inX.length ∧
      (R.d.inX.getD ((flatRow R.d.a.bag (dynBagCap R.d.k) (R.p1.expOrd.getD i 0)).getD j 0)
          0 = 0 →
        1 ≤ R.p1.mapV.getD
          ((flatRow R.d.a.bag (dynBagCap R.d.k) (R.p1.expOrd.getD i 0)).getD j 0) 0 ∧
        R.p1.mapV.getD
          ((flatRow R.d.a.bag (dynBagCap R.d.k) (R.p1.expOrd.getD i 0)).getD j 0) 0 - 1 <
          R.p1.compId.length ∧
        R.p1.compId.getD (R.p1.mapV.getD
          ((flatRow R.d.a.bag (dynBagCap R.d.k) (R.p1.expOrd.getD i 0)).getD j 0) 0 - 1) 0 <
          R.p1.numComps) := by
  intro i hi
  obtain ⟨x, hxF, hx⟩ := R.bfs_facts.2.2.1 i hi
  rw [R.p1_eq.1, hx, R.hp.inX_len]
  refine ⟨R.hlt x, by rw [(R.hbl x).1]; exact (R.hbl x).2, fun j hj => ?_⟩
  have hm := R.bag_entry x hj
  exact ⟨Finset.mem_range.mp (R.hAT.1.1 x hm),
    R.p1_vert ((R.d.D.toRootedTD.mem_bags_iff).mpr ⟨x, hxF, hm⟩)⟩

/-- The word size covers the arrays of phase 2. -/
lemma v2_word :
    R.d.h.cap * dynBagCap R.d.k + R.d.localCap * dynBagCap R.d.k +
      R.d.maxNodes * dynBagCap R.d.k + R.p1.numComps * dynBagCap R.d.k + R.d.h.cap +
      R.d.localCap + 2 * R.d.maxNodes + R.p1.numComps + R.p1.nEdges + R.p1.numV +
      R.d.BV.length + dynBagCap R.d.k + 64 < 2 ^ ws := by
  obtain ⟨-, -, -, hnV, hnE, hnC⟩ := R.p1_lens
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := R.sizes2
  have hP := R.size_prods
  have hbuf := R.bufLen_eq
  have hB := R.B_pos
  have hBB : dynBagCap R.d.k ≤ dynBagCap R.d.k * dynBagCap R.d.k := Nat.le_mul_self _
  have hW := R.hws
  unfold refGraftWordNeed refGraftScrWords at hW
  have w1 : 256 * (R.d.size + 1) * (dynBagCap R.d.k * dynBagCap R.d.k + 1) =
      64 * R.d.bufLen := by unfold RefGraftIn.bufLen; ring
  have w2 : 64 * (R.d.h.cap + R.d.n + refExpandCap R.d.ms (dynEllAut R.d.k) + 1) *
      (dynBagCap R.d.k * dynBagCap R.d.k + 1) =
    64 * (R.d.h.cap * (dynBagCap R.d.k * dynBagCap R.d.k)) + 64 * R.d.h.cap +
      64 * (R.d.n * (dynBagCap R.d.k * dynBagCap R.d.k)) + 64 * R.d.n +
      64 * (refExpandCap R.d.ms (dynEllAut R.d.k) * (dynBagCap R.d.k * dynBagCap R.d.k)) +
      64 * refExpandCap R.d.ms (dynEllAut R.d.k) + 64 * (dynBagCap R.d.k * dynBagCap R.d.k) +
      64 := by ring
  rw [w1, w2] at hW
  have hcapP : R.d.h.cap * dynBagCap R.d.k ≤ R.d.h.cap * (dynBagCap R.d.k * dynBagCap R.d.k) :=
    Nat.mul_le_mul_left _ hBB
  wr_omega

/-- The lengths of the kinds and the blockages of the units. -/
lemma v2_kinds :
    (R.p1.isUnb.take R.p1.numComps).length = R.p1.numComps ∧
    (R.p1.blkOfCid.take R.p1.numComps).length = R.p1.numComps := by
  have hnC := R.p1.hnumComps_le
  rw [List.length_take, List.length_take, R.p1.hisUnb_len, R.p1.hblkOfCid_len]
  wr_omega

/-- **The pre of phase 2 holds.** -/
theorem valid2 : RefGraftPhase2Valid ws R.d2 := by
  obtain ⟨hU, hV, hE, -, -, -⟩ := R.p1_lens
  obtain ⟨b1, b2, b3, b4, b5, b6, b24⟩ := R.buf2
  obtain ⟨i1, i2, -⟩ := R.if2
  obtain ⟨-, e2, e3, e4, e5⟩ := R.cn_eq
  have hOne := R.p2b_spec.2.2.2.2.2.2.2.2
  have hrep := R.hp.rep
  have hl : R.p1.mapV.length = R.d.inX.length := by rw [R.p1.hmapV_len, R.hp.inX_len]
  have hcl : R.p1.numV + R.d.BV.length ≤ R.p1.compId.length := R.p1.hcompId_len.ge
  have h4 : R.d2.rCN.2.2.2.2.1.length = R.d.maxNodes := by rw [← e4]; exact R.cn.hnode_len
  have h5 : R.d2.rCN.2.2.2.2.2.length = R.d.maxNodes := by rw [← e5]; exact R.cn.hnext_len
  have h2 : R.d2.rCN.2.1.length = R.p1.numComps := by rw [← e2]; exact R.cn.hhead_len
  have h3 : R.d2.rCN.2.2.1.length = R.p1.numComps := by rw [← e3]; exact R.cn.hcnt_len
  rw [RefGraftPhase2Valid_def]
  exact ⟨hU, hV, R.hblk_len, hrep.bagLen_len, hrep.bag_len, hl, hcl,
    R.take_len 16 _ b1, R.take_len 17 _ b2, R.v2_edges, R.v2_blk, R.v2_iface,
    R.take_len 18 _ b1, R.take_len 19 _ b1, R.take_len 20 _ b1, hE, R.sizes2.2.2.2.2.2.2,
    R.take_len 21 _ b3, R.take_len 22 _ b3, R.v2_expl, R.take_len 23 _ b24,
    R.take_len 24 _ b5, R.take_len 25 _ b5, R.take_len 26 _ b5, R.take_len 27 _ b5,
    R.take_len 28 _ b6, R.take_len 29 _ b3, R.take_len 30 _ b4, h4, h5,
    hrep.left_len, hrep.right_len, hrep.height_len, R.p1.hinBlk_len, i1, i2,
    R.v2_kinds.1, R.v2_kinds.2, h2, h3, hOne, R.totalNodes_le, R.v2_word⟩

end RefGraftRun

end MinorDecomp.Dyn

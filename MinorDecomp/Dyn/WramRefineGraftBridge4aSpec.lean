module

public import MinorDecomp.Dyn.WramRefineGraftBridge4a
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Graft — Phase 4a Specification Theorem (`refGraft_phase4a_spec`)

This file proves the full Phase 4a pure semantic bridge `refGraft_phase4a_spec`, assembling a
`RefGraftPhase4aOut` bundle from `RefGraftLocalTDOut` (`Bridge3k`) and `RefGraftActiveTD`
(`WramRefineGraftMath`), using `refGraft_phase4a_kept_height` and `refGraft_phase4a_hnode_new`
from `WramRefineGraftBridge4a`, together with `refGraft_phase4a_hnode_kept` and
`refGraft_phase4a_free_spec` proved here.
-/

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

section RefGraftPhase4aSpecProof

private lemma refGraft_phase4a_hnode_kept {m ms capIn capX : ℕ}
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD (Fin m)}
    {Tpref : Finset (Fin m)} {k c : ℕ} {X : Finset ℕ}
    {n B BX cap nTot nBlk S_base localCap : ℕ}
    {nid : Fin m → ℕ} {blkL allocIds appNewPar par2 : List ℕ}
    {g0 g1 g2 : TdGeomArrays}
    {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (hact_nid_inj : Function.Injective nid) (hact_nid_lt : ∀ x : Fin m, nid x < cap)
    (hblkL_len : nBlk ≤ blkL.length)
    (hblkL_mem : ∀ s, s ∈ blkL.take nBlk ↔ ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, nid b = s)
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (hbinX : (expandedTD hIn hExp hmX_le).tree.IsBinary)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (p3a : RefGraftPhase3aOut G VG AT Tpref X n B BX cap nTot nBlk ms capIn capX nid blkL
      D_s inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase hIn hExp hmX_le p1)
    (out3b : RefGraftLocalTDOut G VG AT hAT hbin Tpref hpref hne X hmin
      n B BX cap nTot nBlk S_base localCap nid blkL D_s
      inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase
      hIn hExp hmX_le hbinX p1 p3a)
    (hlocalCap : localCap = S_base + nBlk)
    {m' : ℕ} (eLoc : Fin m' ≃ RefGraftLocV G VG AT.toRootedTD Tpref X out3b.kNew)
    (nid' : Fin m' → ℕ)
    (hnid'_inl : ∀ (y : Fin m') (u : Fin out3b.kNew), eLoc y = Sum.inl u → nid' y = allocIds.getD u.1 0)
    (hnid'_inr : ∀ (y : Fin m') (x : { x : Fin m // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x }),
      eLoc y = Sum.inr x → nid' y = nid x.1)
    (happNewPar_def : appNewPar = (List.range nBlk).map fun bIdx =>
      allocIds.getD (out3b.locPar.getD (S_base + bIdx) 0) 0)
    (hblkT_get : ∀ i < nBlk, (blkL.take nBlk).getD i 0 = blkL.getD i 0)
    (hblk_of_idx : ∀ bIdx < nBlk, ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, blkL.getD bIdx 0 = nid b)
    (hpar2_in : ∀ i < nBlk, par2.getD ((blkL.take nBlk).getD i 0) cap = appNewPar.getD i 0)
    (hpar2_out : ∀ s < cap, (∀ i < nBlk, (blkL.take nBlk).getD i 0 ≠ s) → par2.getD s cap = g1.parList.getD s cap)
    (y : Fin m') (x : { x : Fin m // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x })
    (hy : eLoc y = Sum.inr x)
    (hret_x : g2.blList.getD (nid x.1) 0 = g1.blList.getD (nid x.1) 0 ∧
      g2.parList.getD (nid x.1) cap = par2.getD (nid x.1) cap ∧
      g2.leftList.getD (nid x.1) cap = g1.leftList.getD (nid x.1) cap ∧
      g2.rightList.getD (nid x.1) cap = g1.rightList.getD (nid x.1) cap)
    (hg1_x : g1.parList.getD (nid x.1) cap = g0.parList.getD (nid x.1) cap ∧
      g1.leftList.getD (nid x.1) cap = g0.leftList.getD (nid x.1) cap ∧
      g1.rightList.getD (nid x.1) cap = g0.rightList.getD (nid x.1) cap ∧
      g1.blList.getD (nid x.1) 0 = g0.blList.getD (nid x.1) 0 ∧
      flatRow g2.bagFlat B (nid x.1) = flatRow g0.bagFlat B (nid x.1))
    (hlr_x : g0.leftList.getD (nid x.1) cap ≤ cap ∧ g0.rightList.getD (nid x.1) cap ≤ cap)
    (hact_x : (AT.bag x.1).card ≤ B ∧ g0.blList.getD (nid x.1) 0 = (AT.bag x.1).card ∧
      flatRow g0.bagFlat B (nid x.1) = encodeBagRow B (AT.bag x.1) ∧
      (match AT.tree.parent x.1 with
        | none => g0.parList.getD (nid x.1) cap = cap
        | some p => g0.parList.getD (nid x.1) cap = nid p) ∧
      (g0.leftList.getD (nid x.1) cap < cap → ∃ ch : Fin m, nid ch = g0.leftList.getD (nid x.1) cap ∧ AT.tree.parent ch = some x.1) ∧
      (g0.rightList.getD (nid x.1) cap < cap → ∃ ch : Fin m, nid ch = g0.rightList.getD (nid x.1) cap ∧ AT.tree.parent ch = some x.1) ∧
      (g0.leftList.getD (nid x.1) cap < cap → g0.rightList.getD (nid x.1) cap < cap →
        g0.leftList.getD (nid x.1) cap ≠ g0.rightList.getD (nid x.1) cap) ∧
      (∀ ch : Fin m, AT.tree.parent ch = some x.1 →
        nid ch = g0.leftList.getD (nid x.1) cap ∨ nid ch = g0.rightList.getD (nid x.1) cap)) :
    let D'_td := rootedTDTransport out3b.D_loc eLoc
    (D'_td.bag y).card ≤ B ∧
    g2.blList.getD (nid' y) 0 = (D'_td.bag y).card ∧
    flatRow g2.bagFlat B (nid' y) = encodeBagRow B (D'_td.bag y) ∧
    (match D'_td.tree.parent y with
      | none => g2.parList.getD (nid' y) cap = cap
      | some p => g2.parList.getD (nid' y) cap = nid' p) ∧
    g2.leftList.getD (nid' y) cap ≤ cap ∧ g2.rightList.getD (nid' y) cap ≤ cap ∧
    (g2.leftList.getD (nid' y) cap < cap → ∃ c : Fin m', nid' c = g2.leftList.getD (nid' y) cap ∧ D'_td.tree.parent c = some y) ∧
    (g2.rightList.getD (nid' y) cap < cap → ∃ c : Fin m', nid' c = g2.rightList.getD (nid' y) cap ∧ D'_td.tree.parent c = some y) ∧
    (g2.leftList.getD (nid' y) cap < cap → g2.rightList.getD (nid' y) cap < cap →
      g2.leftList.getD (nid' y) cap ≠ g2.rightList.getD (nid' y) cap) ∧
    (∀ c : Fin m', D'_td.tree.parent c = some y →
      nid' c = g2.leftList.getD (nid' y) cap ∨ nid' c = g2.rightList.getD (nid' y) cap) := by
  intro D'_td
  let D := AT.toRootedTD
  let KeptT := { x : Fin m // ∃ b ∈ blockages G VG D Tpref X, AT.tree.Ancestor b x }
  have hgetD_0_eq : ∀ (L : List ℕ) (i : ℕ), L.length = localCap → i < localCap → L.getD i 0 = L.getD i localCap :=
    fun L i hL hi => by rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
  have hny : nid' y = nid x.1 := hnid'_inr y x hy
  have hbag_y : D'_td.bag y = AT.bag x.1 := by dsimp only [D'_td, rootedTDTransport]; rw [hy]; exact out3b.hbag_kept x
  have hL_eq : g2.leftList.getD (nid' y) cap = g0.leftList.getD (nid x.1) cap := by rw [hny]; exact hret_x.2.2.1.trans hg1_x.2.1
  have hR_eq : g2.rightList.getD (nid' y) cap = g0.rightList.getD (nid x.1) cap := by rw [hny]; exact hret_x.2.2.2.trans hg1_x.2.2.1
  have hkept_child_to : ∀ ch : Fin m, AT.tree.parent ch = some x.1 →
      ∃ c' : Fin m', nid' c' = nid ch ∧ D'_td.tree.parent c' = some y := by
    intro ch hchp
    have hch_not_blk : ch ∉ blockages G VG D Tpref X := fun hcB => by
      have hbx := x.2.choose_spec
      have heq := refGraft_blockages_eq_of_common_desc hpref hne hbx.1 hcB
        (AT.tree.ancestor_trans hbx.2 (AT.tree.ancestor_of_parent hchp)) (AT.tree.ancestor_refl ch)
      subst heq; have := AT.tree.depth_le_of_ancestor hbx.2; have := AT.tree.depth_eq_succ_of_parent hchp; wr_omega
    wr_set chz : KeptT := ⟨ch, x.2.choose, x.2.choose_spec.1,
      AT.tree.ancestor_trans x.2.choose_spec.2 (AT.tree.ancestor_of_parent hchp)⟩
    obtain ⟨q, hqp, hparq⟩ := out3b.hpar_kept_nonblk chz hch_not_blk
    have hqx : q = x := Subtype.ext (Option.some.inj (hqp.symm.trans hchp))
    subst hqx
    refine ⟨eLoc.symm (Sum.inr chz), hnid'_inr _ _ (eLoc.apply_symm_apply _), ?_⟩
    change (out3b.D_loc.tree.parent (eLoc (eLoc.symm (Sum.inr chz)))).map eLoc.symm = some y
    rw [eLoc.apply_symm_apply, hparq, Option.map_some, ← hy, eLoc.symm_apply_apply]
  refine ⟨hbag_y ▸ hact_x.1, by rw [hny, hbag_y]; exact hret_x.1.trans (hg1_x.2.2.2.1.trans hact_x.2.1),
    by rw [hny, hbag_y]; exact hg1_x.2.2.2.2.trans hact_x.2.2.1, ?_,
    hL_eq ▸ hlr_x.1, hR_eq ▸ hlr_x.2,
    fun h => by rw [hL_eq] at h ⊢; obtain ⟨ch, hch_n, hch_p⟩ := hact_x.2.2.2.2.1 h
                obtain ⟨c', hc'_n, hc'_p⟩ := hkept_child_to ch hch_p; exact ⟨c', hc'_n.trans hch_n, hc'_p⟩,
    fun h => by rw [hR_eq] at h ⊢; obtain ⟨ch, hch_n, hch_p⟩ := hact_x.2.2.2.2.2.1 h
                obtain ⟨c', hc'_n, hc'_p⟩ := hkept_child_to ch hch_p; exact ⟨c', hc'_n.trans hch_n, hc'_p⟩,
    fun h1 h2 => by rw [hL_eq] at h1 ⊢; rw [hR_eq] at h2 ⊢; exact hact_x.2.2.2.2.2.2.1 h1 h2, ?_⟩
  · by_cases hxb : x.1 ∈ blockages G VG D Tpref X
    · have hmem : nid x.1 ∈ blkL.take nBlk := (hblkL_mem (nid x.1)).mpr ⟨x.1, hxb, rfl⟩
      rw [List.mem_iff_getElem] at hmem; obtain ⟨bIdx, hbIdx, hbEq⟩ := hmem
      rw [List.length_take] at hbIdx
      have hbIdx_lt : bIdx < nBlk := by wr_omega
      have hbEq' : blkL.getD bIdx 0 = nid x.1 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; rwa [List.getElem_take] at hbEq
      obtain ⟨p, hp_loc, hp_td⟩ := out3b.hpar_blk bIdx hbIdx_lt x.1 hbEq' hxb
      have hx_eq : x = ⟨x.1, x.1, hxb, AT.tree.ancestor_refl x.1⟩ := rfl
      have hpy : D'_td.tree.parent y = some (eLoc.symm (Sum.inl p)) := by
        change (out3b.D_loc.tree.parent (eLoc y)).map eLoc.symm = _; rw [hy, hx_eq, hp_td]; rfl
      rw [hpy, hny, hret_x.2.1]
      have hp2_b := hpar2_in bIdx hbIdx_lt
      rw [hblkT_get bIdx hbIdx_lt, hbEq'] at hp2_b
      dsimp only
      rw [hp2_b, happNewPar_def, List.getD_eq_getElem _ _ (by simp [hbIdx_lt]), List.getElem_map, List.getElem_range,
        hgetD_0_eq _ (S_base + bIdx) out3b.hpar_len (by wr_omega), hp_loc, hnid'_inl _ p (eLoc.apply_symm_apply _)]
    · obtain ⟨q, hqp, hparq⟩ := out3b.hpar_kept_nonblk x hxb
      have hpy : D'_td.tree.parent y = some (eLoc.symm (Sum.inr q)) := by
        change (out3b.D_loc.tree.parent (eLoc y)).map eLoc.symm = _; rw [hy, hparq]; rfl
      have hnot_blk : ∀ i < nBlk, (blkL.take nBlk).getD i 0 ≠ nid x.1 := fun i hi heq => by
        rw [hblkT_get i hi] at heq
        obtain ⟨b, hbB, hbEq⟩ := hblk_of_idx i hi
        exact hxb (hact_nid_inj (hbEq.symm.trans heq) ▸ hbB)
      rw [hpy, hny, hret_x.2.1, hpar2_out (nid x.1) (hact_nid_lt x.1) hnot_blk, hg1_x.1]
      have hp0 := hact_x.2.2.2.1; rw [hqp] at hp0
      dsimp only at hp0 ⊢
      rw [hnid'_inr _ q (eLoc.apply_symm_apply _)]; exact hp0
  · intro c hcp
    have hcp_loc : out3b.D_loc.tree.parent (eLoc c) = some (Sum.inr x) := by
      have := (rootedTDTransport_iso out3b.D_loc eLoc).map_parent c
      dsimp only [rootedTDTransport_iso] at this
      rw [hcp, Option.map_some, hy] at this; exact this
    cases hc : eLoc c with
    | inl v =>
      rw [hc] at hcp_loc
      by_cases hvr : v = out3b.rootLoc
      · rw [hvr, ← out3b.hroot_eq, out3b.D_loc.tree.parent_root] at hcp_loc; cases hcp_loc
      · obtain ⟨p, _, hp_td⟩ := out3b.hpar_new_some v hvr; rw [hp_td] at hcp_loc; cases hcp_loc
    | inr z =>
      rw [hc] at hcp_loc
      by_cases hzb : z.1 ∈ blockages G VG D Tpref X
      · have hmem : nid z.1 ∈ blkL.take nBlk := (hblkL_mem (nid z.1)).mpr ⟨z.1, hzb, rfl⟩
        rw [List.mem_iff_getElem] at hmem; obtain ⟨bIdx, hbIdx, hbEq⟩ := hmem
        rw [List.length_take] at hbIdx
        have hbEq' : blkL.getD bIdx 0 = nid z.1 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; rwa [List.getElem_take] at hbEq
        obtain ⟨p, _, hp_td⟩ := out3b.hpar_blk bIdx (by wr_omega) z.1 hbEq' hzb
        have hz_eq : z = ⟨z.1, z.1, hzb, AT.tree.ancestor_refl z.1⟩ := rfl
        rw [hz_eq, hp_td] at hcp_loc; cases hcp_loc
      · obtain ⟨q, hqp, hparq⟩ := out3b.hpar_kept_nonblk z hzb
        rw [hparq] at hcp_loc
        have hqx : q = x := Sum.inr.inj (Option.some.inj hcp_loc)
        subst hqx
        rw [hnid'_inr c z hc, hL_eq, hR_eq]; exact hact_x.2.2.2.2.2.2.2 z.1 hqp

private lemma refGraft_phase4a_free_spec {m m' cap nFree kNew nTot nBlk : ℕ}
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD (Fin m)}
    {Tpref : Finset (Fin m)} {X : Finset ℕ}
    {nid : Fin m → ℕ} {blkL expOrd free0 allocIds par2 free2 : List ℕ}
    {g0 g1 g2 : TdGeomArrays}
    (eLoc : Fin m' ≃ RefGraftLocV G VG AT.toRootedTD Tpref X kNew)
    (nid' : Fin m' → ℕ)
    (hnid'_inl : ∀ (y : Fin m') (u : Fin kNew), eLoc y = Sum.inl u → nid' y = allocIds.getD u.1 0)
    (hnid'_inr : ∀ (y : Fin m') (x : { x : Fin m // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x }),
      eLoc y = Sum.inr x → nid' y = nid x.1)
    (hact_nid_inj : Function.Injective nid) (hact_nid_lt : ∀ x : Fin m, nid x < cap)
    (hact_free_nd : (free0.take nFree).Nodup)
    (hact_free_sub : ∀ s ∈ free0.take nFree, s < cap ∧ ∀ x : Fin m, nid x ≠ s)
    (hact_free_part : ∀ s < cap, (∃ x : Fin m, nid x = s) ∨ s ∈ free0.take nFree)
    (hact_ret : ∀ s < cap, (∀ x : Fin m, nid x ≠ s) → g0.blList.getD s 0 = 0 ∧ g0.parList.getD s cap = cap)
    (hkept_iff : ∀ x : Fin m, (∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x) ↔
      x ∉ exploration G VG AT.toRootedTD Tpref X)
    (hnTot_le_exp : nTot ≤ expOrd.length)
    (hexp_nd : (expOrd.take nTot).Nodup)
    (hexp_mem : ∀ s, s ∈ expOrd.take nTot ↔ ∃ x ∈ exploration G VG AT.toRootedTD Tpref X, nid x = s)
    (hblkT_get : ∀ i < nBlk, (blkL.take nBlk).getD i 0 = blkL.getD i 0)
    (hblk_of_idx : ∀ bIdx < nBlk, ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, blkL.getD bIdx 0 = nid b)
    (halloc_len : allocIds.length = kNew)
    (hfree_split : free0.take nFree = free0.take (nFree - kNew) ++ allocIds)
    (hfree_disj_alloc : ∀ s ∈ free0.take (nFree - kNew), s ∉ allocIds)
    (halloc_ne_nid : ∀ i < kNew, ∀ x : Fin m, allocIds.getD i 0 ≠ nid x)
    (hg1_out : ∀ s < cap, (∀ i < kNew, allocIds.getD i 0 ≠ s) →
      g1.parList.getD s cap = g0.parList.getD s cap ∧ g1.blList.getD s 0 = g0.blList.getD s 0)
    (hpar2_out : ∀ s < cap, (∀ i < nBlk, (blkL.take nBlk).getD i 0 ≠ s) → par2.getD s cap = g1.parList.getD s cap)
    (hret_in : ∀ i < nTot, let s := expOrd.getD i 0; g2.blList.getD s 0 = 0 ∧ g2.parList.getD s cap = cap)
    (hret_out : ∀ s < cap, (∀ i < nTot, expOrd.getD i 0 ≠ s) →
      g2.blList.getD s 0 = g1.blList.getD s 0 ∧ g2.parList.getD s cap = par2.getD s cap)
    (hret_free : free2.take (nFree - kNew + nTot) = free0.take (nFree - kNew) ++ expOrd.take nTot) :
    (free2.take (nFree - kNew + nTot)).Nodup ∧
    (∀ s ∈ free2.take (nFree - kNew + nTot), s < cap ∧ ∀ y : Fin m', nid' y ≠ s) ∧
    (∀ s < cap, (∃ y : Fin m', nid' y = s) ∨ s ∈ free2.take (nFree - kNew + nTot)) ∧
    (∀ s < cap, (∀ y : Fin m', nid' y ≠ s) → g2.blList.getD s 0 = 0 ∧ g2.parList.getD s cap = cap) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hret_free, List.nodup_append]
    refine ⟨(List.nodup_append.mp (hfree_split ▸ hact_free_nd)).1, hexp_nd, ?_⟩
    intro s hs1 s' hs2 heq; subst heq; obtain ⟨x, _, rfl⟩ := (hexp_mem s).mp hs2
    exact (hact_free_sub _ (by rw [hfree_split]; exact List.mem_append_left _ hs1)).2 x rfl
  · intro s hs; rw [hret_free, List.mem_append] at hs
    rcases hs with hs1 | hs2
    · have hmem : s ∈ free0.take nFree := by rw [hfree_split]; exact List.mem_append_left _ hs1
      refine ⟨(hact_free_sub s hmem).1, fun y heq => ?_⟩
      cases hy : eLoc y with
      | inl u =>
        rw [hnid'_inl y u hy] at heq
        have hu_mem : allocIds.getD u.1 0 ∈ allocIds := by
          rw [List.getD_eq_getElem _ _ (by rw [halloc_len]; exact u.2)]; exact List.getElem_mem _
        exact hfree_disj_alloc s hs1 (heq ▸ hu_mem)
      | inr x => rw [hnid'_inr y x hy] at heq; exact (hact_free_sub s hmem).2 x.1 heq
    · obtain ⟨x, hxE, rfl⟩ := (hexp_mem s).mp hs2
      refine ⟨hact_nid_lt x, fun y heq => ?_⟩
      cases hy : eLoc y with
      | inl u => rw [hnid'_inl y u hy] at heq; exact halloc_ne_nid u.1 u.2 x heq
      | inr z => rw [hnid'_inr y z hy] at heq; exact (hkept_iff z.1).mp z.2 (hact_nid_inj heq ▸ hxE)
  · intro s hs
    rcases hact_free_part s hs with ⟨x, rfl⟩ | hfree
    · by_cases hxE : x ∈ exploration G VG AT.toRootedTD Tpref X
      · right; rw [hret_free]; exact List.mem_append_right _ ((hexp_mem _).mpr ⟨x, hxE, rfl⟩)
      · left; exact ⟨eLoc.symm (Sum.inr ⟨x, (hkept_iff x).mpr hxE⟩), hnid'_inr _ _ (eLoc.apply_symm_apply _)⟩
    · rw [hfree_split, List.mem_append] at hfree
      rcases hfree with h1 | h2
      · right; rw [hret_free]; exact List.mem_append_left _ h1
      · left; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h2; rw [halloc_len] at hi
        exact ⟨eLoc.symm (Sum.inl ⟨i, hi⟩),
          (hnid'_inl _ _ (eLoc.apply_symm_apply _)).trans (List.getD_eq_getElem _ _ (by rw [halloc_len]; exact hi))⟩
  · intro s hs hnot_live
    rcases hact_free_part s hs with ⟨x, rfl⟩ | hfree
    · have hxE : x ∈ exploration G VG AT.toRootedTD Tpref X := by
        by_contra hxNE
        exact hnot_live (eLoc.symm (Sum.inr ⟨x, (hkept_iff x).mpr hxNE⟩)) (hnid'_inr _ _ (eLoc.apply_symm_apply _))
      have hmem : nid x ∈ expOrd.take nTot := (hexp_mem _).mpr ⟨x, hxE, rfl⟩
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem; rw [List.length_take] at hi
      have hget' : expOrd.getD i 0 = nid x := by
        rw [List.getD_eq_getElem _ _ (by wr_omega), ← hget, List.getElem_take]
      have hr := hret_in i (by wr_omega); rw [hget'] at hr; exact hr
    · rw [hfree_split, List.mem_append] at hfree
      rcases hfree with hs1 | hs2
      · have hmem : s ∈ free0.take nFree := by rw [hfree_split]; exact List.mem_append_left _ hs1
        have hnot_exp : ∀ i < nTot, expOrd.getD i 0 ≠ s := fun i hi heq => by
          have hm : expOrd.getD i 0 ∈ expOrd.take nTot := by
            rw [List.getD_eq_getElem _ _ (by wr_omega)]
            have : expOrd[i]'(by wr_omega) = (expOrd.take nTot)[i]'(by rw [List.length_take]; wr_omega) := by
              rw [List.getElem_take]
            rw [this]; exact List.getElem_mem _
          obtain ⟨x, _, hx⟩ := (hexp_mem _).mp hm
          exact (hact_free_sub s hmem).2 x (hx.trans heq)
        have hnot_alloc : ∀ i < kNew, allocIds.getD i 0 ≠ s := fun i hi heq => by
          have hm : allocIds.getD i 0 ∈ allocIds := by
            rw [List.getD_eq_getElem _ _ (by rw [halloc_len]; exact hi)]; exact List.getElem_mem _
          exact hfree_disj_alloc s hs1 (heq ▸ hm)
        have hnot_blk : ∀ i < nBlk, (blkL.take nBlk).getD i 0 ≠ s := fun i hi heq => by
          rw [hblkT_get i hi] at heq; obtain ⟨b, _, hb⟩ := hblk_of_idx i hi
          exact (hact_free_sub s hmem).2 b (hb.symm.trans heq)
        have hret0 := hact_ret s hs (fun x h => (hact_free_sub s hmem).2 x h)
        exact ⟨(hret_out s hs hnot_exp).1.trans ((hg1_out s hs hnot_alloc).2.trans hret0.1),
          (hret_out s hs hnot_exp).2.trans ((hpar2_out s hs hnot_blk).trans ((hg1_out s hs hnot_alloc).1.trans hret0.2))⟩
      · exfalso; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs2; rw [halloc_len] at hi
        exact hnot_live (eLoc.symm (Sum.inl ⟨i, hi⟩))
          ((hnid'_inl _ _ (eLoc.apply_symm_apply _)).trans (List.getD_eq_getElem _ _ (by rw [halloc_len]; exact hi)))

/-- Full Phase 4a pure semantic bridge: proves all WRAM preconditions for pointer remapping,
installation, appendix reattachment, and exploration retirement, and packages the resulting global
geometry into `RefGraftPhase4aOut`. -/
public lemma refGraft_phase4a_spec {m ms capIn capX : ℕ}
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD (Fin m)}
    {Tpref : Finset (Fin m)} {k c : ℕ} {X : Finset ℕ}
    {n B BX cap mLive root nFree nTot nBlk S_base localCap : ℕ}
    {nid : Fin m → ℕ} {blkL : List ℕ}
    {g0 : TdGeomArrays} {dep0 height0 top0 free0 : List ℕ}
    {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (hactive : RefGraftActiveTD G VG n B cap mLive root nFree g0 dep0 height0 top0 free0 AT nid)
    (hlr0 : ∀ x : Fin m, g0.leftList.getD (nid x) cap ≤ cap ∧ g0.rightList.getD (nid x) cap ≤ cap)
    (hblkL_len : nBlk ≤ blkL.length)
    (hblkL_nd : (blkL.take nBlk).Nodup)
    (hblkL_mem : ∀ s, s ∈ blkL.take nBlk ↔ ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, nid b = s)
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (hbinX : (expandedTD hIn hExp hmX_le).tree.IsBinary)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (p3a : RefGraftPhase3aOut G VG AT Tpref X n B BX cap nTot nBlk ms capIn capX nid blkL
      D_s inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase hIn hExp hmX_le p1)
    (out3b : RefGraftLocalTDOut G VG AT hAT hbin Tpref hpref hne X hmin
      n B BX cap nTot nBlk S_base localCap nid blkL D_s
      inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase
      hIn hExp hmX_le hbinX p1 p3a)
    (hlocalCap : localCap = S_base + nBlk)
    (hkNew_le_free : out3b.kNew ≤ nFree) :
    let kNew := out3b.kNew
    let allocIds := (free0.drop (nFree - kNew)).take kNew
    let nPar := (List.range kNew).map fun i =>
      refGraftRemapOne kNew localCap S_base cap allocIds blkL (out3b.locPar.getD i 0)
    let nLeft := (List.range kNew).map fun i =>
      refGraftRemapOne kNew localCap S_base cap allocIds blkL (out3b.locLeft.getD i 0)
    let nRight := (List.range kNew).map fun i =>
      refGraftRemapOne kNew localCap S_base cap allocIds blkL (out3b.locRight.getD i 0)
    let nBL := out3b.locBL.take kNew
    let nBag := out3b.locBag.take (kNew * B)
    let nEdges0 := List.replicate (kNew * (B * B)) 0
    let g1 := installNodesModel B allocIds nPar nLeft nRight nBL nBag nEdges0 g0 kNew
    let appNewPar := (List.range nBlk).map fun bIdx =>
      allocIds.getD (out3b.locPar.getD (S_base + bIdx) 0) 0
    let par2 := reattachAppsModel (blkL.take nBlk) appNewPar g1.parList nBlk
    let ret := refGraftRetireExpModel (nFree - kNew) cap p1.expOrd nTot
      (g1.blList, par2, g1.leftList, g1.rightList, free0)
    let g2 : TdGeomArrays := ⟨ret.2.1, ret.2.2.1, ret.2.2.2.1, ret.1, g1.bagFlat, g1.edgesFlat⟩
    let free2 := ret.2.2.2.2
    let nFree' := nFree - kNew + nTot
    let rootG := allocIds.getD out3b.rootLoc.1 0
    (∀ i < kNew,
      (let x := out3b.locPar.getD i 0; x = localCap ∨ x < kNew ∨ (S_base ≤ x ∧ x - S_base < blkL.length)) ∧
      (let x := out3b.locLeft.getD i 0; x = localCap ∨ x < kNew ∨ (S_base ≤ x ∧ x - S_base < blkL.length)) ∧
      (let x := out3b.locRight.getD i 0; x = localCap ∨ x < kNew ∨ (S_base ≤ x ∧ x - S_base < blkL.length))) ∧
    (∀ bIdx < nBlk, out3b.locPar.getD (S_base + bIdx) 0 < kNew) ∧
    (∀ i (hi : i < allocIds.length), allocIds[i]'hi < cap) ∧
    (∀ i (hi : i < (blkL.take nBlk).length), (blkL.take nBlk)[i]'hi < cap) ∧
    (nTot ≤ p1.expOrd.length ∧ nFree - kNew + nTot ≤ cap ∧ ∀ i < nTot, p1.expOrd.getD i 0 < cap) ∧
    Nonempty (RefGraftPhase4aOut G VG AT hAT hbin Tpref hpref hne X hmin
      n B BX cap mLive root nFree nTot nBlk S_base localCap nid blkL D_s
      inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase
      hIn hExp hmX_le hbinX p1 p3a out3b g2 height0 free2 nFree' rootG) := by
  intro kNew allocIds nPar nLeft nRight nBL nBag nEdges0 g1 appNewPar par2 ret g2 free2 nFree' rootG
  let D := AT.toRootedTD
  obtain ⟨-, -, -, hact_mLive, hact_free_sum, -, hact_parL, hact_leftL, hact_rightL, hact_blL,
    hact_bagL, hact_edgesL, -, -, -, hact_freeL, hact_nid_inj, hact_nid_lt, -, hact_node, -,
    hact_free_nd, hact_free_sub, hact_free_part, hact_ret⟩ := hactive
  have hm_eq : m = mLive := by rw [Fintype.card_fin] at hact_mLive; exact hact_mLive.symm
  have hnFree_le_cap : nFree ≤ cap := by wr_omega
  have hfree0_len : free0.length = cap := hact_freeL
  let KeptT := { x : Fin m // ∃ b ∈ blockages G VG D Tpref X, AT.tree.Ancestor b x }
  have hkept_iff : ∀ x : Fin m, (∃ b ∈ blockages G VG D Tpref X, AT.tree.Ancestor b x) ↔
      x ∉ exploration G VG D Tpref X := by
    intro x; rw [mem_exploration_iff]; push Not
    constructor
    · rintro ⟨b, hb, hanc⟩; exact ⟨b, hanc, mem_blockages_iff.mp hb⟩
    · rintro ⟨b, hanc, hb⟩; exact ⟨b, mem_blockages_iff.mpr hb, hanc⟩
  have hnTot_le_m : nTot ≤ m := by
    rw [p1.hnTot]
    calc (exploration G VG D Tpref X).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  have hkept_card : Fintype.card KeptT = m - nTot := by
    have h1 : Fintype.card KeptT = (Finset.univ.filter fun x : Fin m => x ∉ exploration G VG D Tpref X).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hkept_iff x
    rw [h1, ← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, ← p1.hnTot]
  have hnTot_le_exp : nTot ≤ p1.expOrd.length := by
    by_contra hlt; push Not at hlt
    have hcard : (p1.expOrd.take nTot).length = nTot := by
      have htoF : (p1.expOrd.take nTot).toFinset = (exploration G VG D Tpref X).image nid := by
        ext s; rw [List.mem_toFinset, Finset.mem_image, p1.hexp_mem]
      rw [← List.toFinset_card_of_nodup p1.hexp_nd, htoF,
        Finset.card_image_of_injective _ hact_nid_inj, p1.hnTot]
    rw [List.length_take] at hcard; wr_omega
  have hexp_lt_cap : ∀ i < nTot, p1.expOrd.getD i 0 < cap := by
    intro i hi
    have hmem : p1.expOrd.getD i 0 ∈ p1.expOrd.take nTot := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have : p1.expOrd[i]'(by wr_omega) = (p1.expOrd.take nTot)[i]'(by rw [List.length_take]; wr_omega) := by
        rw [List.getElem_take]
      rw [this]; exact List.getElem_mem _
    obtain ⟨x, _, hx⟩ := (p1.hexp_mem _).mp hmem
    exact hx ▸ hact_nid_lt x
  have hblk_of_idx : ∀ bIdx < nBlk, ∃ b ∈ blockages G VG D Tpref X, blkL.getD bIdx 0 = nid b := by
    intro bIdx hbIdx
    have hmem : blkL.getD bIdx 0 ∈ blkL.take nBlk := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have : blkL[bIdx]'(by wr_omega) = (blkL.take nBlk)[bIdx]'(by rw [List.length_take]; wr_omega) := by
        rw [List.getElem_take]
      rw [this]; exact List.getElem_mem _
    obtain ⟨b, hb, hbn⟩ := (hblkL_mem _).mp hmem
    exact ⟨b, hb, hbn.symm⟩
  have hblk_lt_cap : ∀ i < nBlk, blkL.getD i 0 < cap := fun i hi => by
    obtain ⟨b, _, hb⟩ := hblk_of_idx i hi; exact hb ▸ hact_nid_lt b
  have halloc_len : allocIds.length = kNew := by
    dsimp only [allocIds]; rw [List.length_take, List.length_drop, hfree0_len]; wr_omega
  have hfree_split : free0.take nFree = free0.take (nFree - kNew) ++ allocIds := by
    dsimp only [allocIds]
    have h1 : nFree = (nFree - kNew) + kNew := by wr_omega
    conv_lhs => rw [h1, List.take_add]
  have halloc_nd : allocIds.Nodup := (List.nodup_append.mp (hfree_split ▸ hact_free_nd)).2.1
  have hfree_disj_alloc : ∀ s ∈ free0.take (nFree - kNew), s ∉ allocIds := fun s hs1 hs2 =>
    (List.nodup_append.mp (hfree_split ▸ hact_free_nd)).2.2 s hs1 s hs2 rfl
  have halloc_sub_free : ∀ s ∈ allocIds, s ∈ free0.take nFree := fun s hs => by
    rw [hfree_split]; exact List.mem_append_right _ hs
  have halloc_lt : ∀ i < kNew, allocIds.getD i 0 < cap := fun i hi => by
    have hmem : allocIds.getD i 0 ∈ allocIds := by
      rw [List.getD_eq_getElem _ _ (by rw [halloc_len]; exact hi)]; exact List.getElem_mem _
    exact (hact_free_sub _ (halloc_sub_free _ hmem)).1
  have halloc_inj : ∀ i1 < kNew, ∀ i2 < kNew, allocIds.getD i1 0 = allocIds.getD i2 0 → i1 = i2 := by
    intro i1 h1 i2 h2 heq
    rw [List.getD_eq_getElem _ _ (by rw [halloc_len]; exact h1),
      List.getD_eq_getElem _ _ (by rw [halloc_len]; exact h2)] at heq
    exact (List.Nodup.getElem_inj_iff halloc_nd).mp heq
  have halloc_ne_nid : ∀ i < kNew, ∀ x : Fin m, allocIds.getD i 0 ≠ nid x := fun i hi x heq => by
    have hmem : allocIds.getD i 0 ∈ allocIds := by
      rw [List.getD_eq_getElem _ _ (by rw [halloc_len]; exact hi)]; exact List.getElem_mem _
    exact (hact_free_sub _ (halloc_sub_free _ hmem)).2 x heq.symm
  have hgetD_0_eq : ∀ (L : List ℕ) (i : ℕ), L.length = localCap → i < localCap → L.getD i 0 = L.getD i localCap :=
    fun L i hL hi => by rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
  have hremap_valid : ∀ i < kNew,
      (let x := out3b.locPar.getD i 0; x = localCap ∨ x < kNew ∨ (S_base ≤ x ∧ x - S_base < blkL.length)) ∧
      (let x := out3b.locLeft.getD i 0; x = localCap ∨ x < kNew ∨ (S_base ≤ x ∧ x - S_base < blkL.length)) ∧
      (let x := out3b.locRight.getD i 0; x = localCap ∨ x < kNew ∨ (S_base ≤ x ∧ x - S_base < blkL.length)) := by
    intro i hi
    have hi_loc : i < localCap := by have := out3b.hkNew_le; wr_omega
    have hch := out3b.hch_new ⟨i, hi⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hgetD_0_eq _ i out3b.hpar_len hi_loc]
      by_cases hr : (⟨i, hi⟩ : Fin kNew) = out3b.rootLoc
      · left; have hr' : i = out3b.rootLoc.1 := congrArg Fin.val hr; rw [hr']; exact out3b.hpar_new_none
      · obtain ⟨p, hp, _⟩ := out3b.hpar_new_some ⟨i, hi⟩ hr
        right; left; rw [hp]; exact p.2
    · rw [hgetD_0_eq _ i out3b.hleft_len hi_loc]
      rcases Nat.eq_or_lt_of_le hch.1 with h1 | h1
      · exact Or.inl h1
      · rcases hch.2.2.2.1 _ h1 (Or.inl rfl) with ⟨v, hv, _⟩ | ⟨bIdx, hbIdx, _, _, hEq, _, _⟩
        · exact Or.inr (Or.inl (hv ▸ v.2))
        · exact Or.inr (Or.inr (by dsimp only at hEq; rw [hEq]; exact ⟨by wr_omega, by wr_omega⟩))
    · rw [hgetD_0_eq _ i out3b.hright_len hi_loc]
      rcases Nat.eq_or_lt_of_le hch.2.1 with h1 | h1
      · exact Or.inl h1
      · rcases hch.2.2.2.1 _ h1 (Or.inr rfl) with ⟨v, hv, _⟩ | ⟨bIdx, hbIdx, _, _, hEq, _, _⟩
        · exact Or.inr (Or.inl (hv ▸ v.2))
        · exact Or.inr (Or.inr (by dsimp only at hEq; rw [hEq]; exact ⟨by wr_omega, by wr_omega⟩))
  have happ_valid : ∀ bIdx < nBlk, out3b.locPar.getD (S_base + bIdx) 0 < kNew := by
    intro bIdx hbIdx
    obtain ⟨b, hbB, hbEq⟩ := hblk_of_idx bIdx hbIdx
    obtain ⟨p, hp, _⟩ := out3b.hpar_blk bIdx hbIdx b hbEq hbB
    rw [hgetD_0_eq _ (S_base + bIdx) out3b.hpar_len (by wr_omega), hp]; exact p.2
  have hnBag_len : nBag.length = kNew * B := by
    dsimp only [nBag]; rw [List.length_take, out3b.hbag_len]
    exact Nat.min_eq_left (Nat.mul_le_mul_right B (le_trans out3b.hkNew_le (by wr_omega)))
  have hnEdg_len : nEdges0.length = kNew * (B * B) := List.length_replicate
  have hg1_lens :=
    installNodesModel_lengths (nPar := nPar) (nLeft := nLeft) (nRight := nRight) (nBL := nBL)
      hact_parL hact_leftL hact_rightL hact_blL hact_bagL hact_edgesL hnBag_len hnEdg_len halloc_lt le_rfl
  change g1.parList.length = cap ∧ g1.leftList.length = cap ∧ g1.rightList.length = cap ∧
    g1.blList.length = cap ∧ g1.bagFlat.length = cap * B ∧ g1.edgesFlat.length = cap * (B * B) at hg1_lens
  obtain ⟨hg1_pL, hg1_lL, hg1_rL, hg1_blL, hg1_bfL, hg1_efL⟩ := hg1_lens
  have hg1_spec :=
    installNodesModel_getD (nPar := nPar) (nLeft := nLeft) (nRight := nRight) (nBL := nBL)
      hact_parL hact_leftL hact_rightL hact_blL hact_bagL hact_edgesL hnBag_len hnEdg_len
      (by rwa [List.take_of_length_le (le_of_eq halloc_len)]) (le_of_eq halloc_len.symm) halloc_lt kNew le_rfl
  change (∀ i < kNew, let s := allocIds.getD i 0
      g1.parList.getD s cap = nPar.getD i 0 ∧ g1.leftList.getD s cap = nLeft.getD i 0 ∧
      g1.rightList.getD s cap = nRight.getD i 0 ∧ g1.blList.getD s 0 = nBL.getD i 0 ∧
      flatRow g1.bagFlat B s = flatRow nBag B i ∧ flatRow g1.edgesFlat (B * B) s = flatRow nEdges0 (B * B) i) ∧
    (∀ s < cap, (∀ i < kNew, allocIds.getD i 0 ≠ s) →
      g1.parList.getD s cap = g0.parList.getD s cap ∧ g1.leftList.getD s cap = g0.leftList.getD s cap ∧
      g1.rightList.getD s cap = g0.rightList.getD s cap ∧ g1.blList.getD s 0 = g0.blList.getD s 0 ∧
      flatRow g1.bagFlat B s = flatRow g0.bagFlat B s ∧
      flatRow g1.edgesFlat (B * B) s = flatRow g0.edgesFlat (B * B) s) at hg1_spec
  obtain ⟨hg1_in, hg1_out⟩ := hg1_spec
  have hblkT_len : (blkL.take nBlk).length = nBlk := by rw [List.length_take]; exact Nat.min_eq_left hblkL_len
  have hblkT_get : ∀ i < nBlk, (blkL.take nBlk).getD i 0 = blkL.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by rw [hblkT_len]; exact hi), List.getElem_take,
      ← List.getD_eq_getElem _ _ (lt_of_lt_of_le hi hblkL_len)]
  have hpar2_len : par2.length = cap := by dsimp only [par2]; rw [reattachAppsModel_length, hg1_pL]
  have hpar2_spec :=
    reattachAppsModel_getD (appNewPar := appNewPar) hg1_pL (by rwa [List.take_of_length_le (le_of_eq hblkT_len)])
      (le_of_eq hblkT_len.symm) (fun i hi => by rw [hblkT_get i hi]; exact hblk_lt_cap i hi) nBlk le_rfl
  change (∀ i < nBlk, par2.getD ((blkL.take nBlk).getD i 0) cap = appNewPar.getD i 0) ∧
    (∀ s < cap, (∀ i < nBlk, (blkL.take nBlk).getD i 0 ≠ s) → par2.getD s cap = g1.parList.getD s cap) at hpar2_spec
  obtain ⟨hpar2_in, hpar2_out⟩ := hpar2_spec
  have hnFree'_le : nFree - kNew + nTot ≤ cap :=
    Nat.le_trans (Nat.add_le_add (Nat.sub_le nFree kNew) hnTot_le_m)
      (by rw [Nat.add_comm, hm_eq, hact_free_sum])
  have hret_lens :=
    refGraftRetireExpModel_lengths (nFree - kNew) cap p1.expOrd g1.blList par2 g1.leftList g1.rightList free0 nTot
  change ret.1.length = g1.blList.length ∧ ret.2.1.length = par2.length ∧
    ret.2.2.1.length = g1.leftList.length ∧ ret.2.2.2.1.length = g1.rightList.length ∧
    ret.2.2.2.2.length = free0.length at hret_lens
  obtain ⟨hret_blL, hret_pL, hret_lL, hret_rL, hret_fL⟩ := hret_lens
  have hret_spec :=
    refGraftRetireExpModel_spec hg1_blL hpar2_len hg1_lL hg1_rL hfree0_len hnFree'_le hnTot_le_exp hexp_lt_cap nTot le_rfl
  change (∀ i < nTot, let s := p1.expOrd.getD i 0
      ret.1.getD s 0 = 0 ∧ ret.2.1.getD s cap = cap ∧ ret.2.2.1.getD s cap = cap ∧ ret.2.2.2.1.getD s cap = cap) ∧
    (∀ s < cap, (∀ i < nTot, p1.expOrd.getD i 0 ≠ s) →
      ret.1.getD s 0 = g1.blList.getD s 0 ∧ ret.2.1.getD s cap = par2.getD s cap ∧
      ret.2.2.1.getD s cap = g1.leftList.getD s cap ∧ ret.2.2.2.1.getD s cap = g1.rightList.getD s cap) ∧
    ret.2.2.2.2.take (nFree - kNew + nTot) = free0.take (nFree - kNew) ++ p1.expOrd.take nTot at hret_spec
  obtain ⟨hret_in, hret_out, hret_free⟩ := hret_spec
  clear_value ret par2 g1
  let m' := Fintype.card (RefGraftLocV G VG D Tpref X kNew)
  let eLoc : Fin m' ≃ RefGraftLocV G VG D Tpref X kNew := (Fintype.equivFin _).symm
  let D'_td : RootedTD (Fin m') := rootedTDTransport out3b.D_loc eLoc
  let nidLoc : RefGraftLocV G VG D Tpref X kNew → ℕ := fun v =>
    match v with | Sum.inl u => allocIds.getD u.1 0 | Sum.inr x => nid x.1
  let nid' : Fin m' → ℕ := nidLoc ∘ eLoc
  have hnid'_inl : ∀ (y : Fin m') (u : Fin kNew), eLoc y = Sum.inl u → nid' y = allocIds.getD u.1 0 :=
    fun y u hy => by dsimp only [nid', Function.comp_def, nidLoc]; rw [hy]
  have hnid'_inr : ∀ (y : Fin m') (x : KeptT), eLoc y = Sum.inr x → nid' y = nid x.1 :=
    fun y x hy => by dsimp only [nid', Function.comp_def, nidLoc]; rw [hy]
  have hm'_eq : m' = m - nTot + kNew := by
    dsimp only [m', RefGraftLocV]; rw [Fintype.card_sum, Fintype.card_fin, hkept_card, Nat.add_comm]
  have hnid'_lt : ∀ y : Fin m', nid' y < cap := fun y => by
    cases hy : eLoc y with
    | inl u => rw [hnid'_inl y u hy]; exact halloc_lt u.1 u.2
    | inr x => rw [hnid'_inr y x hy]; exact hact_nid_lt x.1
  have hnid'_inj : Function.Injective nid' := by
    intro y1 y2 heq; apply eLoc.injective
    cases h1 : eLoc y1 with
    | inl u1 =>
      rw [hnid'_inl y1 u1 h1] at heq
      cases h2 : eLoc y2 with
      | inl u2 => rw [hnid'_inl y2 u2 h2] at heq; exact congrArg Sum.inl (Fin.ext (halloc_inj u1.1 u1.2 u2.1 u2.2 heq))
      | inr x2 => rw [hnid'_inr y2 x2 h2] at heq; exact absurd heq (halloc_ne_nid u1.1 u1.2 x2.1)
    | inr x1 =>
      rw [hnid'_inr y1 x1 h1] at heq
      cases h2 : eLoc y2 with
      | inl u2 => rw [hnid'_inl y2 u2 h2] at heq; exact absurd heq.symm (halloc_ne_nid u2.1 u2.2 x1.1)
      | inr x2 => rw [hnid'_inr y2 x2 h2] at heq; exact congrArg Sum.inr (Subtype.ext (hact_nid_inj heq))
  have hnot_exp_of_new : ∀ u : Fin kNew, ∀ i < nTot, p1.expOrd.getD i 0 ≠ allocIds.getD u.1 0 := by
    intro u i hi heq
    have hmem : p1.expOrd.getD i 0 ∈ p1.expOrd.take nTot := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have : p1.expOrd[i]'(by wr_omega) = (p1.expOrd.take nTot)[i]'(by rw [List.length_take]; wr_omega) := by
        rw [List.getElem_take]
      rw [this]; exact List.getElem_mem _
    obtain ⟨x, _, hx⟩ := (p1.hexp_mem _).mp hmem
    exact halloc_ne_nid u.1 u.2 x (heq.symm.trans hx.symm)
  have hnot_exp_of_kept : ∀ x : KeptT, ∀ i < nTot, p1.expOrd.getD i 0 ≠ nid x.1 := by
    intro x i hi heq
    have hmem : p1.expOrd.getD i 0 ∈ p1.expOrd.take nTot := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have : p1.expOrd[i]'(by wr_omega) = (p1.expOrd.take nTot)[i]'(by rw [List.length_take]; wr_omega) := by
        rw [List.getElem_take]
      rw [this]; exact List.getElem_mem _
    obtain ⟨x', hx'E, hx'⟩ := (p1.hexp_mem _).mp hmem
    exact (hkept_iff x.1).mp x.2 ((hact_nid_inj (hx'.trans heq)) ▸ hx'E)
  have hnot_blk_of_new : ∀ u : Fin kNew, ∀ i < nBlk, (blkL.take nBlk).getD i 0 ≠ allocIds.getD u.1 0 := by
    intro u i hi heq; rw [hblkT_get i hi] at heq
    obtain ⟨b, _, hb⟩ := hblk_of_idx i hi
    exact halloc_ne_nid u.1 u.2 b (heq.symm.trans hb)
  have hnot_alloc_of_kept : ∀ x : KeptT, ∀ i < kNew, allocIds.getD i 0 ≠ nid x.1 := fun x i hi =>
    halloc_ne_nid i hi x.1
  have hg2_new : ∀ u : Fin kNew,
      let s := allocIds.getD u.1 0
      g2.parList.getD s cap = nPar.getD u.1 0 ∧ g2.leftList.getD s cap = nLeft.getD u.1 0 ∧
      g2.rightList.getD s cap = nRight.getD u.1 0 ∧ g2.blList.getD s 0 = out3b.locBL.getD u.1 0 ∧
      flatRow g2.bagFlat B s = flatRow out3b.locBag B u.1 ∧
      flatRow g2.edgesFlat (B * B) s = List.replicate (B * B) 0 := by
    intro u
    have hs := halloc_lt u.1 u.2
    have hr := hret_out _ hs (hnot_exp_of_new u)
    have hp := hpar2_out _ hs (hnot_blk_of_new u)
    have hi := hg1_in u.1 u.2
    have hnBL_get : nBL.getD u.1 0 = out3b.locBL.getD u.1 0 := by
      have hu_loc : u.1 < out3b.locBL.length := by rw [out3b.hbl_len]; have := out3b.hkNew_le; wr_omega
      dsimp only [nBL]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; wr_omega), List.getElem_take,
        ← List.getD_eq_getElem _ _ hu_loc]
    have hnBag_row : flatRow nBag B u.1 = flatRow out3b.locBag B u.1 := by
      dsimp only [nBag, flatRow]; rw [List.drop_take, List.take_take]
      have h1 : (u.1 + 1) * B ≤ kNew * B := Nat.mul_le_mul_right _ u.2
      rw [Nat.add_mul, Nat.one_mul] at h1; rw [Nat.min_eq_left (by wr_omega)]
    have hnEdg_row : flatRow nEdges0 (B * B) u.1 = List.replicate (B * B) 0 := by
      dsimp only [nEdges0, flatRow]; rw [List.drop_replicate, List.take_replicate]
      have hmin' : min (B * B) (kNew * (B * B) - u.1 * (B * B)) = B * B := by
        apply Nat.min_eq_left
        have h1 : (u.1 + 1) * (B * B) ≤ kNew * (B * B) := Nat.mul_le_mul_right _ u.2
        rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
      rw [hmin']
    exact ⟨hr.2.1.trans (hp.trans hi.1), hr.2.2.1.trans hi.2.1, hr.2.2.2.trans hi.2.2.1,
      hr.1.trans (hi.2.2.2.1.trans hnBL_get), hi.2.2.2.2.1.trans hnBag_row, hi.2.2.2.2.2.trans hnEdg_row⟩
  obtain ⟨hfree_nd, hfree_sub, hfree_part, hret_zero⟩ :=
    refGraft_phase4a_free_spec (g2 := g2) eLoc nid' hnid'_inl hnid'_inr hact_nid_inj hact_nid_lt
      hact_free_nd hact_free_sub hact_free_part hact_ret hkept_iff hnTot_le_exp p1.hexp_nd p1.hexp_mem
      hblkT_get hblk_of_idx halloc_len hfree_split hfree_disj_alloc halloc_ne_nid
      (fun s hs h => ⟨(hg1_out s hs h).1, (hg1_out s hs h).2.2.2.1⟩) hpar2_out
      (fun i hi => ⟨(hret_in i hi).1, (hret_in i hi).2.1⟩)
      (fun s hs h => ⟨(hret_out s hs h).1, (hret_out s hs h).2.1⟩) hret_free
  refine ⟨hremap_valid, happ_valid,
    fun i hi => by rw [← List.getD_eq_getElem _ 0 hi]; exact halloc_lt i (halloc_len ▸ hi),
    fun i hi => by
      have hi' : i < min nBlk blkL.length := List.length_take ▸ hi
      rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (lt_of_lt_of_le hi' (Nat.min_le_right _ _))]
      exact hblk_lt_cap i (lt_of_lt_of_le hi' (Nat.min_le_left _ _)),
    ⟨hnTot_le_exp, hnFree'_le, hexp_lt_cap⟩,
    ⟨{
      m' := m', eLoc := eLoc, D'_td := D'_td, nid' := nid'
      hm'_eq := hm'_eq
      hfree_sum := by
        rw [hm'_eq]; dsimp only [nFree']
        calc m - nTot + kNew + (nFree - kNew + nTot)
            = (m - nTot + nTot) + (nFree - kNew + kNew) := by ac_rfl
          _ = m + nFree := by rw [Nat.sub_add_cancel hnTot_le_m, Nat.sub_add_cancel hkNew_le_free]
          _ = cap := by rw [hm_eq, hact_free_sum]
      hiso := by
        obtain ⟨e⟩ := out3b.hiso
        exact ⟨refGraftTDIso_trans (rootedTDTransport_iso out3b.D_loc eLoc) e⟩
      hrootG := by
        rw [hnid'_inl _ out3b.rootLoc (by dsimp only [D'_td, rootedTDTransport]; rw [eLoc.apply_symm_apply, out3b.hroot_eq])]
      hrootG_lt := halloc_lt out3b.rootLoc.1 out3b.rootLoc.2
      hnid'_inj := hnid'_inj, hnid'_lt := hnid'_lt
      hpar_len := hret_pL.trans hpar2_len, hleft_len := hret_lL.trans hg1_lL
      hright_len := hret_rL.trans hg1_rL, hbl_len := hret_blL.trans hg1_blL
      hbag_len := hg1_bfL, hedges_len := hg1_efL, hfree_len := hret_fL.trans hfree0_len
      hnode := ?_
      hnew_root := ⟨out3b.rootLoc, by
        dsimp only [D'_td, rootedTDTransport]; rw [eLoc.apply_symm_apply, out3b.hroot_eq]⟩
      hnew_parent := ?_, hnew_edges_zero := ?_, hkept_spec := ?_, hkept_blk_iff := ?_
      hfree_nodup := hfree_nd, hfree_sub := hfree_sub, hfree_part := hfree_part, hret_zero := hret_zero
    }⟩⟩
  · intro y
    cases hy : eLoc y with
    | inl u =>
      have hg2u := hg2_new u
      exact refGraft_phase4a_hnode_new hAT hbin hpref hne hmin hblkL_len hblkL_nd hIn hExp hmX_le hbinX
        p1 p3a out3b hlocalCap eLoc nid' hnid'_inl hnid'_inr halloc_lt halloc_inj halloc_ne_nid
        hblk_lt_cap rfl rfl rfl y u hy ⟨hg2u.1, hg2u.2.1, hg2u.2.2.1, hg2u.2.2.2.1, hg2u.2.2.2.2.1⟩
    | inr x =>
      have hret_x := hret_out (nid x.1) (hact_nid_lt x.1) (hnot_exp_of_kept x)
      have hg1_x := hg1_out (nid x.1) (hact_nid_lt x.1) (hnot_alloc_of_kept x)
      have hact_x := hact_node x.1
      exact refGraft_phase4a_hnode_kept hAT hbin hpref hne hmin hact_nid_inj hact_nid_lt hblkL_len hblkL_mem
        hIn hExp hmX_le hbinX p1 p3a out3b hlocalCap eLoc nid' hnid'_inl hnid'_inr rfl hblkT_get hblk_of_idx
        hpar2_in hpar2_out y x hy hret_x ⟨hg1_x.1, hg1_x.2.1, hg1_x.2.2.1, hg1_x.2.2.2.1, hg1_x.2.2.2.2.1⟩
        (hlr0 x.1) ⟨hact_x.1, hact_x.2.1, hact_x.2.2.1,
          by have hp := hact_x.2.2.2.2.1; cases h : AT.tree.parent x.1 <;> simpa [h] using hp,
          hact_x.2.2.2.2.2.1, hact_x.2.2.2.2.2.2.1, hact_x.2.2.2.2.2.2.2.1, hact_x.2.2.2.2.2.2.2.2.1⟩
  · rintro c p hcp ⟨u, hcu⟩
    have hcp_loc : out3b.D_loc.tree.parent (Sum.inl u) = some (eLoc p) := by
      have := (rootedTDTransport_iso out3b.D_loc eLoc).map_parent c
      dsimp only [rootedTDTransport_iso] at this; rw [hcp, Option.map_some, hcu] at this; exact this
    by_cases hur : u = out3b.rootLoc
    · rw [hur, ← out3b.hroot_eq, out3b.D_loc.tree.parent_root] at hcp_loc; cases hcp_loc
    · obtain ⟨v, _, hvp⟩ := out3b.hpar_new_some u hur
      rw [hvp] at hcp_loc; exact ⟨v, (Option.some.inj hcp_loc).symm⟩
  · rintro y ⟨u, hy⟩
    rw [hnid'_inl y u hy, (hg2_new u).2.2.2.2.2, encodeClAdj_empty]
  · intro y x hy
    have hny := hnid'_inr y x hy
    have hbag_y : D'_td.bag y = AT.bag x.1 := by dsimp only [D'_td, rootedTDTransport]; rw [hy]; exact out3b.hbag_kept x
    have hy_eq : y = eLoc.symm (Sum.inr x) := eLoc.injective (hy.trans (eLoc.apply_symm_apply _).symm)
    have hg1_x := hg1_out (nid x.1) (hact_nid_lt x.1) (hnot_alloc_of_kept x)
    have hret_x := hret_out (nid x.1) (hact_nid_lt x.1) (hnot_exp_of_kept x)
    have hact_x := hact_node x.1
    have hny_node := refGraft_phase4a_hnode_kept (g2 := g2) hAT hbin hpref hne hmin hact_nid_inj hact_nid_lt hblkL_len hblkL_mem
      hIn hExp hmX_le hbinX p1 p3a out3b hlocalCap eLoc nid' hnid'_inl hnid'_inr rfl hblkT_get hblk_of_idx
      hpar2_in hpar2_out y x hy hret_x ⟨hg1_x.1, hg1_x.2.1, hg1_x.2.2.1, hg1_x.2.2.2.1, hg1_x.2.2.2.2.1⟩
      (hlr0 x.1) ⟨hact_x.1, hact_x.2.1, hact_x.2.2.1,
        by have hp := hact_x.2.2.2.2.1; cases h : AT.tree.parent x.1 <;> simpa [h] using hp,
        hact_x.2.2.2.2.2.1, hact_x.2.2.2.2.2.2.1, hact_x.2.2.2.2.2.2.2.1, hact_x.2.2.2.2.2.2.2.2.1⟩
    have hL_eq : g2.leftList.getD (nid' y) cap = g0.leftList.getD (nid x.1) cap := by
      rw [hny]; exact hret_x.2.2.1.trans hg1_x.2.1
    have hR_eq : g2.rightList.getD (nid' y) cap = g0.rightList.getD (nid x.1) cap := by
      rw [hny]; exact hret_x.2.2.2.trans hg1_x.2.2.1
    refine ⟨hny, hbag_y, ?_, by rw [hny]; exact hg1_x.2.2.2.2.2.trans hact_x.2.2.2.1, ?_, ?_, ?_⟩
    · have hadh_iso : D'_td.adhesion y = out3b.D_loc.adhesion (Sum.inr x) := by
        have hpar_m := (rootedTDTransport_iso out3b.D_loc eLoc).map_parent y
        dsimp only [rootedTDTransport_iso] at hpar_m; rw [hy] at hpar_m
        dsimp only [RootedTD.adhesion]
        cases hp : D'_td.tree.parent y with
        | none => rw [hp, Option.map_none] at hpar_m; rw [hpar_m]
        | some q =>
          rw [hp, Option.map_some] at hpar_m; rw [hpar_m]
          dsimp only [D'_td, rootedTDTransport]; rw [hy]
      rw [hadh_iso]
      by_cases hxb : x.1 ∈ blockages G VG D Tpref X
      · have hx_eq : x = ⟨x.1, x.1, hxb, AT.tree.ancestor_refl x.1⟩ := rfl
        rw [hx_eq]; exact out3b.hadh_blk x.1 hxb
      · obtain ⟨q, hqp, hparq⟩ := out3b.hpar_kept_nonblk x hxb
        dsimp only [RootedTD.adhesion]; rw [hparq, hqp]; dsimp only; rw [out3b.hbag_kept x, out3b.hbag_kept q]
    · rw [hny, hy_eq, refGraft_phase4a_kept_height hAT hbin hpref hne hmin hblkL_len hblkL_mem
        hIn hExp hmX_le hbinX p1 p3a out3b eLoc x]
      exact hact_x.2.2.2.2.2.2.2.2.2
    · intro c' hc'y
      rcases hny_node.2.2.2.2.2.2.2.2.2 c' hc'y with hL | hR
      · rw [hL_eq] at hL
        obtain ⟨c, hcn, hcp⟩ := hact_x.2.2.2.2.2.1 (hL ▸ hnid'_lt c')
        exact ⟨c, hcn.trans hL.symm, hcp⟩
      · rw [hR_eq] at hR
        obtain ⟨c, hcn, hcp⟩ := hact_x.2.2.2.2.2.2.1 (hR ▸ hnid'_lt c')
        exact ⟨c, hcn.trans hR.symm, hcp⟩
    · intro c hcx
      rcases hact_x.2.2.2.2.2.2.2.2.1 c hcx with hL | hR
      · rw [← hL_eq] at hL
        obtain ⟨c', hc'n, hc'p⟩ := hny_node.2.2.2.2.2.2.1 (hL ▸ hact_nid_lt c)
        exact ⟨c', hc'n.trans hL.symm, hc'p⟩
      · rw [← hR_eq] at hR
        obtain ⟨c', hc'n, hc'p⟩ := hny_node.2.2.2.2.2.2.2.1 (hR ▸ hact_nid_lt c)
        exact ⟨c', hc'n.trans hR.symm, hc'p⟩
  · intro y; constructor
    · rintro ⟨b, hbB, hny⟩
      have hy_inr : eLoc y = Sum.inr ⟨b, b, hbB, AT.tree.ancestor_refl b⟩ := by
        cases hy : eLoc y with
        | inl u => rw [hnid'_inl y u hy] at hny; exact absurd hny (halloc_ne_nid u.1 u.2 b)
        | inr z => rw [hnid'_inr y z hy] at hny; exact congrArg Sum.inr (Subtype.ext (hact_nid_inj hny))
      have hmem : nid b ∈ blkL.take nBlk := (hblkL_mem (nid b)).mpr ⟨b, hbB, rfl⟩
      rw [List.mem_iff_getElem] at hmem; obtain ⟨bIdx, hbIdx, hbEq⟩ := hmem
      rw [List.length_take] at hbIdx
      have hbIdx_lt : bIdx < nBlk := lt_of_lt_of_le hbIdx (Nat.min_le_left _ _)
      have hbEq' : blkL.getD bIdx 0 = nid b := by
        rw [List.getD_eq_getElem _ _ (lt_of_lt_of_le hbIdx (Nat.min_le_right _ _))]; rwa [List.getElem_take] at hbEq
      obtain ⟨p, _, hp_td⟩ := out3b.hpar_blk bIdx hbIdx_lt b hbEq' hbB
      refine ⟨eLoc.symm (Sum.inl p), ?_, ⟨p, eLoc.apply_symm_apply _⟩, fun ⟨u, hu⟩ => by rw [hy_inr] at hu; cases hu⟩
      change (out3b.D_loc.tree.parent (eLoc y)).map eLoc.symm = _; rw [hy_inr, hp_td]; rfl
    · rintro ⟨p, hpy, ⟨u, hpu⟩, hnot_inl⟩
      cases hy : eLoc y with
      | inl v => exact absurd ⟨v, hy⟩ hnot_inl
      | inr z =>
        have hpy_loc : out3b.D_loc.tree.parent (Sum.inr z) = some (Sum.inl u) := by
          have := (rootedTDTransport_iso out3b.D_loc eLoc).map_parent y
          dsimp only [rootedTDTransport_iso] at this; rw [hpy, Option.map_some, hy, hpu] at this; exact this
        by_cases hzb : z.1 ∈ blockages G VG D Tpref X
        · exact ⟨z.1, hzb, hnid'_inr y z hy⟩
        · obtain ⟨_, _, hparq⟩ := out3b.hpar_kept_nonblk z hzb; rw [hparq] at hpy_loc; cases hpy_loc

end RefGraftPhase4aSpecProof

end MinorDecomp.Dyn

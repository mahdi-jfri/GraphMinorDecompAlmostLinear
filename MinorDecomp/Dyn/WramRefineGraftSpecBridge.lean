module

public import MinorDecomp.Dyn.WramRefineGraftSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Bridges from the graft forms to the graft specification

The graft works with its own forms of the data: the header `RefGraftDynHdr` and the
predicate `RefGraftActiveTD` on the active arrays (both in `Dyn/WramRefineGraftMath.lean`). The
specification `refGraftComponentsSpec` (`Dyn/WramRefineGraftSpec.lean`) uses the forms of the
driver: `DynHdr`, `DynTDArrays` and `RefActiveRep`. This file links the two, so that a proof of the
graft in its own forms gives the specification.

* `DynHdr.toRefGraft` and `RefGraftDynHdr.toDyn` turn one header into the other. A header that
  only changes `mLive`, `root` and `nFree` (`RefGraftDynHdr.withLive`) keeps the fixed fields
  (`DynHdr.fixedEq_withLive`).
* `DynTDArrays.toGeom` and `DynTDArrays.ofRefGraft` move between the arrays of the driver and
  the arrays of the graft.
* `RefActiveRep.toRefGraftActiveTD` and `RefGraftActiveTD.toActiveRep` are the two directions
  between the predicates. The second needs that the child links of live nodes are at most `cap`,
  which `RefGraftActiveTD` does not say.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD
open scoped Classical

section RefGraftHdrBridge

/-! ## The headers -/

/-- The header of the driver in the form of the graft. -/
def DynHdr.toRefGraft (h : DynHdr) : RefGraftDynHdr :=
  ⟨h.n, h.k, h.numColors, h.ell_aut, h.B, h.cCl, h.cap, h.mLive, h.root, h.shrinkT, h.heightL,
    h.heightC, h.Scl, h.Swit, h.Q, h.pPar, h.pLeft, h.pRight, h.pBagLen, h.pBag, h.pEdges,
    h.pDep, h.pHeight, h.pSize, h.pCmp, h.pTop, h.pClState, h.pWitState, h.pClCtx, h.pWitCtx,
    h.pWitAcc, h.pFree, h.nFree, h.pScr, h.scrSize, h.M⟩

/-- The header of the graft in the form of the driver. -/
def RefGraftDynHdr.toDyn (g : RefGraftDynHdr) : DynHdr :=
  ⟨g.n, g.k, g.numColors, g.ellAut, g.B, g.cCl, g.cap, g.mLive, g.root, g.shrinkT, g.heightL,
    g.heightC, g.Scl, g.Swit, g.Q, g.pPar, g.pLeft, g.pRight, g.pBagLen, g.pBag, g.pEdges,
    g.pDep, g.pHeight, g.pSize, g.pCmp, g.pTop, g.pClState, g.pWitState, g.pClCtx, g.pWitCtx,
    g.pWitAcc, g.pFree, g.nFree, g.pScr, g.scrSize, g.M⟩

/-- A header that changes only `mLive`, `root` and `nFree` keeps the fixed fields. -/
lemma DynHdr.fixedEq_withLive (h : DynHdr) (mLive' root' nFree' : ℕ) :
    (h.toRefGraft.withLive mLive' root' nFree').toDyn.FixedEq h := by
  simp [DynHdr.FixedEq, RefGraftDynHdr.toDyn, RefGraftDynHdr.withLive, DynHdr.toRefGraft]

end RefGraftHdrBridge

section RefGraftArrayBridge

/-! ## The arrays -/

/-- The geometry arrays of the driver in the form of the graft. -/
def DynTDArrays.toGeom (a : DynTDArrays) : TdGeomArrays :=
  ⟨a.par, a.left, a.right, a.bagLen, a.bag, a.edges⟩

/-- The arrays of the driver made from the arrays of the graft, with the arrays that the graft does
not touch (sizes, component sizes and states) taken from `base`. -/
def DynTDArrays.ofRefGraft (g : TdGeomArrays) (dep height top free : List ℕ)
    (base : DynTDArrays) : DynTDArrays :=
  ⟨g.parList, g.leftList, g.rightList, g.blList, g.bagFlat, g.edgesFlat, dep, height, base.size,
    base.cmp, top, base.clState, base.witState, free⟩

end RefGraftArrayBridge

section RefGraftRepBridge

/-! ## The two predicates on the active arrays -/

variable {m : ℕ} {n k : ℕ} {G : SimpleGraph ℕ} {h : DynHdr} {a : DynTDArrays}
  {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}

/-- The children of a node, read from the links of `RefActiveRep`: every child has the slot of
the left or of the right link, and a link below `cap` is the slot of a child. -/
lemma RefActiveRep.child_links (hr : RefActiveRep n k G h a D nid) (x : Fin m) :
    (a.left.getD (nid x) h.cap < h.cap →
      ∃ c : Fin m, nid c = a.left.getD (nid x) h.cap ∧ D.tree.parent c = some x) ∧
    (a.right.getD (nid x) h.cap < h.cap →
      ∃ c : Fin m, nid c = a.right.getD (nid x) h.cap ∧ D.tree.parent c = some x) ∧
    (a.left.getD (nid x) h.cap < h.cap → a.right.getD (nid x) h.cap < h.cap →
      a.left.getD (nid x) h.cap ≠ a.right.getD (nid x) h.cap) ∧
    (∀ c : Fin m, D.tree.parent c = some x →
      nid c = a.left.getD (nid x) h.cap ∨ nid c = a.right.getD (nid x) h.cap) := by
  obtain ⟨h00, h10, h01, h11, hl, hr'⟩ := hr.children_eq x
  have hch : ∀ c : Fin m, D.tree.parent c = some x ↔ c ∈ D.tree.children x := fun c =>
    (D.tree.mem_children_iff).symm
  refine ⟨fun hlt => ?_, fun hrt => ?_, fun hlt hrt => ?_, fun c hc => ?_⟩
  · rcases Nat.lt_or_ge (a.right.getD (nid x) h.cap) h.cap with hrt | hrt
    · obtain ⟨y, z, -, hy, -, hyz⟩ := h11 hlt hrt
      exact ⟨y, hy, (hch y).mpr (by rw [hyz]; simp)⟩
    · obtain ⟨y, hy, hyz⟩ := h10 hlt (by wr_omega)
      exact ⟨y, hy, (hch y).mpr (by rw [hyz]; simp)⟩
  · rcases Nat.lt_or_ge (a.left.getD (nid x) h.cap) h.cap with hlt | hlt
    · obtain ⟨y, z, -, -, hz, hyz⟩ := h11 hlt hrt
      exact ⟨z, hz, (hch z).mpr (by rw [hyz]; simp)⟩
    · obtain ⟨z, hz, hyz⟩ := h01 (by wr_omega) hrt
      exact ⟨z, hz, (hch z).mpr (by rw [hyz]; simp)⟩
  · obtain ⟨y, z, hne, hy, hz, -⟩ := h11 hlt hrt
    rw [← hy, ← hz]
    exact fun he => hne (hr.nid_inj he)
  · have hcm := (hch c).mp hc
    rcases Nat.lt_or_ge (a.left.getD (nid x) h.cap) h.cap with hlt | hlt <;>
      rcases Nat.lt_or_ge (a.right.getD (nid x) h.cap) h.cap with hrt | hrt
    · obtain ⟨y, z, -, hy, hz, hyz⟩ := h11 hlt hrt
      rw [hyz] at hcm
      rcases Finset.mem_insert.mp hcm with rfl | hcz
      · exact Or.inl hy
      · rw [Finset.mem_singleton.mp hcz]; exact Or.inr hz
    · obtain ⟨y, hy, hyz⟩ := h10 hlt (by wr_omega)
      rw [hyz, Finset.mem_singleton] at hcm
      exact Or.inl (hcm ▸ hy)
    · obtain ⟨z, hz, hyz⟩ := h01 (by wr_omega) hrt
      rw [hyz, Finset.mem_singleton] at hcm
      exact Or.inr (hcm ▸ hz)
    · rw [h00 (by wr_omega) (by wr_omega)] at hcm
      simp at hcm

/-- **From the predicate of the spec to the predicate of the graft.** If the arrays hold `D` in the
sense of `RefActiveRep`, they hold it in the sense of `RefGraftActiveTD`, with the bag size
`dynBagCap k` and the live fields of the header. -/
theorem RefActiveRep.toRefGraftActiveTD (hr : RefActiveRep n k G h a D nid)
    (hAT : D.IsAnnotatedTD G (Finset.range n)) (hbin : D.tree.IsBinary) :
    RefGraftActiveTD G (Finset.range n) n (dynBagCap k) h.cap h.mLive h.root h.nFree a.toGeom
      a.dep a.height a.top a.freeStack D nid := by
  refine ⟨hAT, hbin, by unfold dynBagCap; wr_omega, by rw [Fintype.card_fin]; exact hr.mLive_eq,
    hr.free_sum, hr.root_eq, hr.par_len, hr.left_len, hr.right_len, hr.bagLen_len, hr.bag_len,
    hr.edges_len, hr.dep_len, hr.height_len, hr.top_len, hr.free_len, hr.nid_inj, hr.nid_lt,
    fun v hv => Finset.mem_range.mp hv, fun x => ?_, fun hD v hv => ?_, hr.free_nodup,
    fun s hs => ⟨hr.free_lt s hs, fun x hx => ?_⟩, fun s hs => ?_, hr.retired_zero⟩
  · obtain ⟨hl1, hl2, hl3, hl4⟩ := hr.child_links x
    refine ⟨hr.bag_card x, hr.bagLen_eq x, hr.bag_eq x, hr.edgeMat_eq x, ?_, hl1, hl2, hl3, hl4,
      hr.height_eq x⟩
    have hp := hr.parent_eq x
    change a.par.getD (nid x) h.cap = _ at hp
    cases hq : D.tree.parent x <;> simp only [hq] at hp ⊢ <;> exact hp
  · have hvn : v < n := Finset.mem_range.mp hv
    have ht := hr.top_eq hD v hvn
    have hlt : v < a.top.length := by rw [hr.top_len]; exact hvn
    rw [List.getD_eq_getElem _ _ hlt] at ht ⊢
    exact ht
  · exact (hr.free_partition s (hr.free_lt s hs)).mp ⟨x, hx⟩ hs
  · by_cases hm : s ∈ a.freeStack.take h.nFree
    · exact Or.inr hm
    · exact Or.inl ((hr.free_partition s hs).mpr hm)

/-- **From the predicate of the graft to the predicate of the spec.** If the arrays hold `D` in the
sense of `RefGraftActiveTD` and the child links of the live nodes are at most `cap`, they hold it
in the sense of `RefActiveRep`. -/
theorem RefGraftActiveTD.toActiveRep
    (hg : RefGraftActiveTD G (Finset.range n) n (dynBagCap k) h.cap h.mLive h.root h.nFree
      a.toGeom a.dep a.height a.top a.freeStack D nid)
    (hlr : ∀ x : Fin m, a.left.getD (nid x) h.cap ≤ h.cap ∧ a.right.getD (nid x) h.cap ≤ h.cap) :
    RefActiveRep n k G h a D nid := by
  obtain ⟨hAT, hbin, -, hm, hsum, hroot, hpl, hll, hrl, hbll, hbag, hedg, hdl, hhl, htl, hfl,
    hinj, hlt, -, hnode, htop, hnd, hfree, hpart, hret⟩ := hg
  have hch : ∀ (x c : Fin m), D.tree.parent c = some x ↔ c ∈ D.tree.children x := fun x c =>
    (D.tree.mem_children_iff).symm
  refine ⟨by rw [hm, Fintype.card_fin], hsum, hroot, hpl, hll, hrl, hbll, hbag, hedg, hdl, hhl,
    htl, hfl, hlt, hinj, fun x => ?_, fun x => ?_, fun x => (hnode x).1, fun x => (hnode x).2.1,
    fun x => (hnode x).2.2.1, fun x => (hnode x).2.2.2.1, fun x => (hnode x).2.2.2.2.2.2.2.2.2,
    fun hD u hu => ?_, hnd, fun s hs => (hfree s hs).1, fun s hs => ?_, hret⟩
  · have hp := (hnode x).2.2.2.2.1
    cases hq : D.tree.parent x <;> simp only [hq] at hp ⊢ <;> exact hp
  · obtain ⟨-, -, -, -, -, hL, hR, hLR, hall, -⟩ := hnode x
    change a.left.getD (nid x) h.cap < h.cap → _ at hL
    change a.right.getD (nid x) h.cap < h.cap → _ at hR
    change a.left.getD (nid x) h.cap < h.cap → a.right.getD (nid x) h.cap < h.cap → _ at hLR
    change ∀ c : Fin m, D.tree.parent c = some x →
      nid c = a.left.getD (nid x) h.cap ∨ nid c = a.right.getD (nid x) h.cap at hall
    obtain ⟨hlx, hrx⟩ := hlr x
    -- A child has the slot of one of the links, and that slot is below `cap`.
    have hchild : ∀ c : Fin m, c ∈ D.tree.children x →
        nid c = a.left.getD (nid x) h.cap ∨ nid c = a.right.getD (nid x) h.cap :=
      fun c hc => hall c ((hch x c).mpr hc)
    refine ⟨fun hl hr' => ?_, fun hl hr' => ?_, fun hl hr' => ?_, fun hl hr' => ?_, hlx, hrx⟩
    · refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
      rcases hchild c hc with he | he <;> have := hlt c <;> wr_omega
    · obtain ⟨y, hy, hpy⟩ := hL hl
      refine ⟨y, hy, Finset.eq_singleton_iff_unique_mem.mpr ⟨(hch x y).mp hpy, fun c hc => ?_⟩⟩
      rcases hchild c hc with he | he
      · exact hinj (he.trans hy.symm)
      · have := hlt c; wr_omega
    · obtain ⟨z, hz, hpz⟩ := hR hr'
      refine ⟨z, hz, Finset.eq_singleton_iff_unique_mem.mpr ⟨(hch x z).mp hpz, fun c hc => ?_⟩⟩
      rcases hchild c hc with he | he
      · have := hlt c; wr_omega
      · exact hinj (he.trans hz.symm)
    · obtain ⟨y, hy, hpy⟩ := hL hl
      obtain ⟨z, hz, hpz⟩ := hR hr'
      have hne : y ≠ z := fun he => hLR hl hr' (by rw [← hy, ← hz, he])
      refine ⟨y, z, hne, hy, hz, Finset.ext fun c => ?_⟩
      constructor
      · intro hc
        rcases hchild c hc with he | he
        · rw [hinj (he.trans hy.symm)]; simp
        · rw [hinj (he.trans hz.symm)]; simp
      · intro hc
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact (hch x c).mp hpy
        · rw [Finset.mem_singleton.mp hc']; exact (hch x z).mp hpz
  · have ht := htop hD u (Finset.mem_range.mpr hu)
    have hlt' : u < a.top.length := by rw [htl]; exact hu
    rw [List.getD_eq_getElem _ _ hlt'] at ht ⊢
    exact ht
  · constructor
    · rintro ⟨v, hv⟩ hmem
      exact (hfree s hmem).2 v hv
    · intro hmem
      rcases hpart s hs with hx | hx
      · exact hx
      · exact absurd hx hmem

end RefGraftRepBridge

end MinorDecomp.Dyn

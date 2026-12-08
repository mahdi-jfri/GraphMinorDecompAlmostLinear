module

public import MinorDecomp.Dyn.WramRefineGraftBridge4aSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Graft — Phase 4b Helper Lemmas (`WramRefineGraftBridge4b`)

Pure semantic lemmas for the second half of Phase 4 (`refGraftBfsOrder`, `refGraftReverseArr`,
`tdComputeDepths`, `refGraftUpdateHeights`, `tdUpdateTopList`, and `refGraftPlaceEdges`):

1. `refGraftTDIso_isRootedTD` & `refGraftTDIso_isBinary`: transport `IsRootedTD` and `IsBinary`
   back along a `RefGraftTDIso`.
2. `refGraftBfsOrdModel_spec`: equates `refGraftBfsOrdModel` (stopping at `inBlk ≠ 0`) with
   `refGraftBfsPrefixIter` (`Bridge1`) on any root-containing prefix `F`, proving
   `RefGraftBfsOrderValid`, `Nodup`, exact membership, and top-down parent ordering.
3. `refGraft_computeDepths_spec`: top-down `computeDepthsModel` on a prefix order sets
   `dep'[nid y] = D.tree.depth y` for every node `y ∈ F`.
4. `refGraft_updateHeights_spec`: bottom-up `refGraftUpdateHeightsModel` on the reversed prefix
   order sets `height'[nid y] = D.tree.height y` for every live node `y` (both prefix and kept).
5. `refGraft_updateTopList_spec`: one `updateTopListModel` sweep over the prefix sets
   `top'[u] = nid (D'.topNode u)` for every vertex `u < n`, leaving kept top-nodes untouched.
6. `refGraft_kept_topNode_iff` & `refGraft_kept_topEdgeNode_iff`: a vertex's `topNode` or an
   edge's `topEdgeNode` is a kept node `y` in `D'` iff it was the corresponding node `x` in `D`.
-/

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 1: Transporting `IsRootedTD` and `IsBinary` along `RefGraftTDIso` -/

section RefGraftIsoTransport

/-- Transport `IsRootedTD` backwards along a `RefGraftTDIso`. -/
public lemma refGraftTDIso_isRootedTD {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D₁ : RootedTD V₁} {D₂ : RootedTD V₂} (e : RefGraftTDIso D₁ D₂)
    (h₂ : D₂.IsRootedTD G VG) : D₁.IsRootedTD G VG := by
  have hpar_iff : ∀ a b : V₁, D₁.tree.parent a = some b ↔ D₂.tree.parent (e.equiv a) = some (e.equiv b) := by
    intro a b; rw [e.map_parent a]
    cases h : D₁.tree.parent a with
    | none => simp
    | some p => simp [e.equiv.injective.eq_iff]
  have hadj_iff : ∀ a b : V₁, D₁.tree.toSimpleGraph.Adj a b ↔ D₂.tree.toSimpleGraph.Adj (e.equiv a) (e.equiv b) := by
    intro a b
    dsimp only [RootedTree.toSimpleGraph]
    rw [hpar_iff a b, hpar_iff b a]
  refine ⟨fun t => by rw [← e.map_bag t]; exact h₂.1 (e.equiv t),
    fun v hv => by
      obtain ⟨t₂, ht₂⟩ := h₂.2.1 v hv
      refine ⟨e.equiv.symm t₂, ?_⟩
      rw [← e.map_bag (e.equiv.symm t₂), e.equiv.apply_symm_apply]; exact ht₂,
    fun u hu v hv hadj => by
      obtain ⟨t₂, hut, hvt⟩ := h₂.2.2.1 u hu v hv hadj
      refine ⟨e.equiv.symm t₂, ?_, ?_⟩
      · rw [← e.map_bag, e.equiv.apply_symm_apply]; exact hut
      · rw [← e.map_bag, e.equiv.apply_symm_apply]; exact hvt,
    fun v hv => by
      have hconn₂ := h₂.2.2.2 v hv
      refine { preconnected := fun a b => ?_, nonempty := ?_ }
      · have ha₂ : v ∈ D₂.bag (e.equiv a.1) := by rw [e.map_bag]; exact a.2
        have hb₂ : v ∈ D₂.bag (e.equiv b.1) := by rw [e.map_bag]; exact b.2
        obtain ⟨p⟩ := hconn₂.preconnected ⟨e.equiv a.1, ha₂⟩ ⟨e.equiv b.1, hb₂⟩
        let f : D₂.tree.toSimpleGraph.induce {t : V₂ | v ∈ D₂.bag t} →g
            D₁.tree.toSimpleGraph.induce {t : V₁ | v ∈ D₁.bag t} :=
          { toFun := fun x => ⟨e.equiv.symm x.1, by
              show v ∈ D₁.bag (e.equiv.symm x.1)
              rw [← e.map_bag, e.equiv.apply_symm_apply]; exact x.2⟩
            map_rel' := fun {x y} hxy => by
              change D₁.tree.toSimpleGraph.Adj (e.equiv.symm x.1) (e.equiv.symm y.1)
              rw [hadj_iff, e.equiv.apply_symm_apply, e.equiv.apply_symm_apply]; exact hxy }
        have hp' := p.map f
        have hfa : f ⟨e.equiv a.1, ha₂⟩ = a := Subtype.ext (e.equiv.symm_apply_apply a.1)
        have hfb : f ⟨e.equiv b.1, hb₂⟩ = b := Subtype.ext (e.equiv.symm_apply_apply b.1)
        exact ⟨hfa ▸ hfb ▸ hp'⟩
      · obtain ⟨t₂, ht₂⟩ := h₂.2.1 v hv
        exact ⟨⟨e.equiv.symm t₂, by
          show v ∈ D₁.bag (e.equiv.symm t₂)
          rw [← e.map_bag, e.equiv.apply_symm_apply]; exact ht₂⟩⟩⟩

/-- Transport `IsBinary` backwards along a `RefGraftTDIso`. -/
public lemma refGraftTDIso_isBinary {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {D₁ : RootedTD V₁} {D₂ : RootedTD V₂}
    (e : RefGraftTDIso D₁ D₂) (h₂ : D₂.tree.IsBinary) : D₁.tree.IsBinary := by
  intro p
  have himg : (D₁.tree.children p).image e.equiv ⊆ D₂.tree.children (e.equiv p) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨c, hc, rfl⟩
    rw [D₂.tree.mem_children_iff, e.map_parent c, (D₁.tree.mem_children_iff).mp hc]; rfl
  calc (D₁.tree.children p).card
      = ((D₁.tree.children p).image e.equiv).card := (Finset.card_image_of_injective _ e.equiv.injective).symm
    _ ≤ (D₂.tree.children (e.equiv p)).card := Finset.card_le_card himg
    _ ≤ 2 := h₂ (e.equiv p)

end RefGraftIsoTransport

/-! ## Section 2: `refGraftBfsOrdModel` Correctness via `refGraft_bfsPrefix_spec` -/

section RefGraftBfsOrdBridge

/-- Connects `refGraftBfsOrdModel` (stopping at `inBlk ≠ 0`) to `refGraft_bfsPrefix_spec` on a
root-containing prefix `F` of `D`, proving `RefGraftBfsOrderValid`, `Nodup`, exact membership,
and top-down parent ordering. -/
public lemma refGraftBfsOrdModel_spec {V : Type*} [Fintype V] [DecidableEq V]
    {D : RootedTD V} {cap : ℕ} {leftL rightL inBlk topOrd0 : List ℕ} {nid : V → ℕ}
    {F : Finset V}
    (hpref : D.tree.IsPrefix F) (hrootF : D.tree.root ∈ F)
    (hinj : Function.Injective nid) (hlt : ∀ x : V, nid x < cap)
    (hleftL : leftL.length = cap) (hrightL : rightL.length = cap) (hinBlkL : inBlk.length = cap)
    (hleft : ∀ x : V, leftL.getD (nid x) cap < cap →
      ∃ c : V, nid c = leftL.getD (nid x) cap ∧ D.tree.parent c = some x)
    (hright : ∀ x : V, rightL.getD (nid x) cap < cap →
      ∃ c : V, nid c = rightL.getD (nid x) cap ∧ D.tree.parent c = some x)
    (hdisj : ∀ x : V, leftL.getD (nid x) cap < cap → rightL.getD (nid x) cap < cap →
      leftL.getD (nid x) cap ≠ rightL.getD (nid x) cap)
    (hch : ∀ x c : V, D.tree.parent c = some x →
      nid c = leftL.getD (nid x) cap ∨ nid c = rightL.getD (nid x) cap)
    (hblk_in : ∀ x ∈ F, inBlk.getD (nid x) 0 = 0)
    (hblk_out : ∀ c p : V, D.tree.parent c = some p → p ∈ F → c ∉ F → inBlk.getD (nid c) 0 ≠ 0)
    (htopL : F.card ≤ topOrd0.length) :
    let st0 := (1, topOrd0.set 0 (nid D.tree.root))
    let stFin := refGraftBfsOrdModel cap leftL rightL inBlk F.card st0
    RefGraftBfsOrderValid ⟨F.card, nid D.tree.root, cap, leftL, rightL, inBlk, topOrd0⟩ ∧
    stFin.1 = F.card ∧
    (stFin.2.take F.card).Nodup ∧
    (∀ s, s ∈ stFin.2.take F.card ↔ ∃ x ∈ F, nid x = s) ∧
    (∀ i j, i < F.card → j < F.card → ∀ x y : V,
      stFin.2.getD i 0 = nid x → stFin.2.getD j 0 = nid y →
      D.tree.parent y = some x → i < j) := by
  intro st0 stFin
  let AT0 : AnnotatedTD V := ⟨D, fun _ => ∅⟩
  let inFL : List ℕ := (List.range cap).map fun s => if ∃ y ∈ F, nid y = s then 1 else 0
  have hinF : ∀ x : V, inFL.getD (nid x) 0 = if x ∈ F then 1 else 0 := by
    intro x
    dsimp only [inFL]
    rw [List.getD_eq_getElem _ _ (by simp [hlt x]), List.getElem_map, List.getElem_range]
    by_cases hxF : x ∈ F
    · have hex : ∃ y ∈ F, nid y = nid x := ⟨x, hxF, rfl⟩
      simp only [hxF, hex, ↓reduceIte]
    · have hnex : ¬ ∃ y ∈ F, nid y = nid x := fun ⟨y, hyF, hy⟩ => hxF (hinj hy ▸ hyF)
      simp only [hxF, hnex, ↓reduceIte]
  obtain ⟨hsteps, hfin, hnd, hmem, htopDown⟩ :=
    refGraft_bfsPrefix_spec (AT := AT0) hpref hrootF hinj hlt hleft hright hdisj hch hinF htopL
  -- Equate `refGraftBfsOrdModel` and `refGraftBfsPrefixIter` for all `k ≤ F.card`
  have heq : ∀ k ≤ F.card,
      refGraftBfsOrdModel cap leftL rightL inBlk k st0 =
      ((refGraftBfsPrefixIter cap leftL rightL inFL k 0 1 (topOrd0.set 0 (nid D.tree.root))).2.1,
       (refGraftBfsPrefixIter cap leftL rightL inFL k 0 1 (topOrd0.set 0 (nid D.tree.root))).2.2) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk_lt : k < F.card := by wr_omega
      have hprev := ih (by wr_omega)
      dsimp only [refGraftBfsOrdModel, refGraftBfsOrdStepModel, refGraftBfsPrefixIter, refGraftBfsPrefixStep]
      rw [hprev, refGraftBfsPrefixIter_head, Nat.zero_add]
      wr_set rk := refGraftBfsPrefixIter cap leftL rightL inFL k 0 1 (topOrd0.set 0 (nid D.tree.root))
      wr_set u := rk.2.2.getD k 0
      -- Show `u = nid x` for some `x ∈ F` using `refGraftBfsPrefixIter_prefix_eq` and `hmem`
      have hst_k := hsteps k hk_lt
      have hq0_len : (topOrd0.set 0 (nid D.tree.root)).length = topOrd0.length := List.length_set
      have hu_eq_fin : (refGraftBfsPrefixIter cap leftL rightL inFL F.card 0 1
            (topOrd0.set 0 (nid D.tree.root))).2.2.getD k 0 = u :=
        refGraftBfsPrefixIter_prefix_eq cap leftL rightL inFL (topOrd0.set 0 (nid D.tree.root))
          k (by rw [hq0_len]; exact le_trans hst_k.2.1 htopL) k hst_k.1 F.card (by wr_omega)
          (by rw [hq0_len, hfin]; exact htopL)
      have hu_mem : u ∈ (refGraftBfsPrefixIter cap leftL rightL inFL F.card 0 1
          (topOrd0.set 0 (nid D.tree.root))).2.2.take F.card := by
        rw [← hu_eq_fin]
        have hlenF : (refGraftBfsPrefixIter cap leftL rightL inFL F.card 0 1
            (topOrd0.set 0 (nid D.tree.root))).2.2.length = topOrd0.length := by
          rw [refGraftBfsPrefixIter_length, hq0_len]
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        have : (refGraftBfsPrefixIter cap leftL rightL inFL F.card 0 1
            (topOrd0.set 0 (nid D.tree.root))).2.2[k]'(by wr_omega) =
            ((refGraftBfsPrefixIter cap leftL rightL inFL F.card 0 1
              (topOrd0.set 0 (nid D.tree.root))).2.2.take F.card)[k]'(by rw [List.length_take]; wr_omega) := by
          rw [List.getElem_take]
        rw [this]; exact List.getElem_mem _
      obtain ⟨x, hxF, hxu⟩ := (hmem u).mp hu_mem
      have hcond_eq : ∀ c, (c < cap → ∃ y : V, nid y = c ∧ D.tree.parent y = some x) →
          ((c < cap ∧ inBlk.getD c 0 = 0) ↔ (c < cap ∧ inFL.getD c 0 = 1)) := by
        intro c hcy
        constructor
        · rintro ⟨hc, hblk0⟩
          obtain ⟨y, rfl, hyp⟩ := hcy hc
          have hyF : y ∈ F := by
            by_contra hyNF; exact hblk_out y x hyp hxF hyNF hblk0
          exact ⟨hc, by rw [hinF y]; simp only [hyF, ↓reduceIte]⟩
        · rintro ⟨hc, hinf1⟩
          obtain ⟨y, rfl, hyp⟩ := hcy hc
          have hyF : y ∈ F := by
            by_contra hyNF; rw [hinF y] at hinf1; simp only [hyNF, ↓reduceIte] at hinf1; wr_omega
          exact ⟨hc, hblk_in y hyF⟩
      have hlc_iff : (leftL.getD u cap < cap ∧ inBlk.getD (leftL.getD u cap) 0 = 0) ↔
          (leftL.getD u cap < cap ∧ inFL.getD (leftL.getD u cap) 0 = 1) :=
        hcond_eq _ (by rw [← hxu]; exact hleft x)
      have hrc_iff : (rightL.getD u cap < cap ∧ inBlk.getD (rightL.getD u cap) 0 = 0) ↔
          (rightL.getD u cap < cap ∧ inFL.getD (rightL.getD u cap) 0 = 1) :=
        hcond_eq _ (by rw [← hxu]; exact hright x)
      by_cases h1 : leftL.getD u cap < cap ∧ inBlk.getD (leftL.getD u cap) 0 = 0 <;>
        by_cases h2 : rightL.getD u cap < cap ∧ inBlk.getD (rightL.getD u cap) 0 = 0
      · have h1' := hlc_iff.mp h1; have h2' := hrc_iff.mp h2
        simp only [h1, h2, h1', h2', and_self, ↓reduceIte]
      · have h1' := hlc_iff.mp h1; have h2' : ¬ (rightL.getD u cap < cap ∧ inFL.getD (rightL.getD u cap) 0 = 1) := mt hrc_iff.mpr h2
        simp only [h1, h2, h1', h2', and_self, ↓reduceIte]
      · have h1' : ¬ (leftL.getD u cap < cap ∧ inFL.getD (leftL.getD u cap) 0 = 1) := mt hlc_iff.mpr h1; have h2' := hrc_iff.mp h2
        simp only [h1, h2, h1', h2', and_self, ↓reduceIte]
      · have h1' : ¬ (leftL.getD u cap < cap ∧ inFL.getD (leftL.getD u cap) 0 = 1) := mt hlc_iff.mpr h1
        have h2' : ¬ (rightL.getD u cap < cap ∧ inFL.getD (rightL.getD u cap) 0 = 1) := mt hrc_iff.mpr h2
        simp only [h1, h2, h1', h2', ↓reduceIte]
  have hfin_eq := heq F.card le_rfl
  refine ⟨?_, by rw [show stFin = _ from hfin_eq]; exact hfin,
    by rw [show stFin = _ from hfin_eq]; exact hnd,
    by rw [show stFin = _ from hfin_eq]; exact hmem,
    by rw [show stFin = _ from hfin_eq]; exact htopDown⟩
  rw [RefGraftBfsOrderValid_def]
  refine ⟨Finset.card_pos.mpr ⟨D.tree.root, hrootF⟩, hlt D.tree.root, hleftL, hrightL, hinBlkL, htopL,
    fun k hk => ?_, by dsimp only [st0] at hfin_eq; rw [hfin_eq]; exact hfin⟩
  have hkeq := heq k (le_of_lt hk)
  have hk1eq := heq (k + 1) hk
  dsimp only [st0] at hkeq hk1eq
  have hs := hsteps k hk
  dsimp only; rw [hkeq]
  refine ⟨hs.1, hs.2.1, hs.2.2.2, ?_, ?_⟩
  · intro h1
    have hstep1 : (refGraftBfsOrdModel cap leftL rightL inBlk (k + 1) (1, topOrd0.set 0 (nid D.tree.root))).1 ≤ F.card := by
      rw [hk1eq]; exact hs.2.2.1
    dsimp only [refGraftBfsOrdModel, refGraftBfsOrdStepModel] at hstep1
    rw [hkeq] at hstep1
    simp only [h1, and_self, ↓reduceIte] at hstep1
    split_ifs at hstep1 <;> dsimp only at hstep1 <;> wr_omega
  · intro h2
    have hstep1 : (refGraftBfsOrdModel cap leftL rightL inBlk (k + 1) (1, topOrd0.set 0 (nid D.tree.root))).1 ≤ F.card := by
      rw [hk1eq]; exact hs.2.2.1
    dsimp only [refGraftBfsOrdModel, refGraftBfsOrdStepModel] at hstep1
    rw [hkeq] at hstep1
    by_cases h1 : leftL.getD ((refGraftBfsPrefixIter cap leftL rightL inFL k 0 1
        (topOrd0.set 0 (nid D.tree.root))).2.2.getD k 0) cap < cap ∧
        inBlk.getD (leftL.getD ((refGraftBfsPrefixIter cap leftL rightL inFL k 0 1
        (topOrd0.set 0 (nid D.tree.root))).2.2.getD k 0) cap) 0 = 0
    · simp only [h1, h2, and_self, ↓reduceIte] at hstep1 ⊢; wr_omega
    · simp only [h1, h2, and_self, ↓reduceIte] at hstep1 ⊢; wr_omega

end RefGraftBfsOrdBridge

/-! ## Section 3: Depths (`computeDepthsModel`) and Heights (`refGraftUpdateHeightsModel`) -/

section RefGraftDepthHeightBridge

/-- Top-down `computeDepthsModel` over `order` (a `Nodup` top-down listing of prefix `F`) sets
`dep'[nid y] = D.tree.depth y` for every `y ∈ F`, and keeps every intermediate depth `< cap`. -/
public lemma refGraft_computeDepths_spec {V : Type*} [Fintype V] [DecidableEq V]
    {D : RootedTD V} {cap : ℕ} {order parList dep0 : List ℕ} {nid : V → ℕ}
    {F : Finset V}
    (hpref : D.tree.IsPrefix F)
    (hinj : Function.Injective nid) (hlt : ∀ x : V, nid x < cap)
    (hcard_le : Fintype.card V ≤ cap)
    (hparL : parList.length = cap) (hdepL : dep0.length = cap)
    (hpar_eq : ∀ x : V, match D.tree.parent x with
      | none => parList.getD (nid x) cap = cap
      | some p => parList.getD (nid x) cap = nid p)
    (hnd : order.Nodup)
    (hmem : ∀ s, s ∈ order ↔ ∃ x ∈ F, nid x = s)
    (htopDown : ∀ i j, i < order.length → j < order.length → ∀ x y : V,
      order.getD i 0 = nid x → order.getD j 0 = nid y → D.tree.parent y = some x → i < j) :
    (∀ k ≤ order.length, ∀ i < k, ∀ x : V, order.getD i 0 = nid x →
      (computeDepthsModel cap order parList dep0 k).getD (nid x) 0 = D.tree.depth x) ∧
    (∀ i (hi : i < order.length),
      let dcur := computeDepthsModel cap order parList dep0 i
      let p := parList.getD (order[i]'hi) cap
      p < cap → dcur.getD p 0 + 1 ≤ cap) := by
  have hinv : ∀ k ≤ order.length, ∀ i < k, ∀ x : V, order.getD i 0 = nid x →
      (computeDepthsModel cap order parList dep0 k).getD (nid x) 0 = D.tree.depth x := by
    intro k; induction k with
    | zero => intro _ _ h; wr_omega
    | succ k ih =>
      intro hk i hi x hix
      have hlen_k : (computeDepthsModel cap order parList dep0 k).length = cap := by
        rw [computeDepthsModel_length, hdepL]
      have hk_mem : order.getD k 0 ∈ order := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
      obtain ⟨y, hyF, hyk⟩ := (hmem _).mp hk_mem
      have hy_lt : nid y < cap := hlt y
      have hx_lt : nid x < cap := hlt x
      dsimp only [computeDepthsModel]
      rw [← hyk]
      by_cases hik : i = k
      · subst hik
        have hxy : x = y := hinj (hix.symm.trans hyk.symm)
        subst hxy
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen_k]; exact hx_lt), List.getElem_set_self]
        have hpx := hpar_eq x
        cases hp : D.tree.parent x with
        | none =>
          rw [hp] at hpx; dsimp only at hpx
          rw [hpx]; simp only [↓reduceIte]
          have hxr : x = D.tree.root := D.tree.parent_eq_none_iff.mp hp
          rw [hxr, D.tree.depth_root]
        | some p =>
          rw [hp] at hpx; dsimp only at hpx
          have hp_lt : nid p < cap := hlt p
          rw [hpx]; simp only [show nid p ≠ cap by wr_omega, ↓reduceIte]
          have hpF : p ∈ F := hpref x hyF p hp
          have hp_mem : nid p ∈ order := (hmem _).mpr ⟨p, hpF, rfl⟩
          obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hp_mem
          have hjp' : order.getD j 0 = nid p := by rw [List.getD_eq_getElem _ _ hj]; exact hjp
          have hjk : j < i := htopDown j i hj (by wr_omega) p x hjp' hix hp
          rw [ih (by wr_omega) j hjk p hjp', D.tree.depth_eq_succ_of_parent hp]
      · have hne : nid y ≠ nid x := fun he => by
          have hg1 : order[i]'(by wr_omega) = nid x := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hix
          have hg2 : order[k]'(by wr_omega) = nid y := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hyk.symm
          exact hik ((List.Nodup.getElem_inj_iff hnd).mp (hg1.trans (he.symm.trans hg2.symm)))
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen_k]; exact hx_lt),
          List.getElem_set_ne hne, ← List.getD_eq_getElem _ _ (by rw [hlen_k]; exact hx_lt)]
        exact ih (by wr_omega) i (by wr_omega) x hix
  refine ⟨hinv, fun i hi => ?_⟩
  have hi_mem : order[i]'hi ∈ order := List.getElem_mem hi
  obtain ⟨y, hyF, hyi⟩ := (hmem _).mp hi_mem
  have hyi' : order.getD i 0 = nid y := by rw [List.getD_eq_getElem _ _ hi]; exact hyi.symm
  have hpy := hpar_eq y
  dsimp only
  rw [← hyi]
  cases hp : D.tree.parent y with
  | none =>
    rw [hp] at hpy; dsimp only at hpy
    intro hlt_cap; rw [hpy] at hlt_cap; wr_omega
  | some p =>
    rw [hp] at hpy; dsimp only at hpy
    intro _
    have hpF : p ∈ F := hpref y hyF p hp
    have hp_mem : nid p ∈ order := (hmem _).mpr ⟨p, hpF, rfl⟩
    obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hp_mem
    have hjp' : order.getD j 0 = nid p := by rw [List.getD_eq_getElem _ _ hj]; exact hjp
    have hji : j < i := htopDown j i hj hi p y hjp' hyi' hp
    rw [hpy, hinv i (le_of_lt hi) j hji p hjp', ← D.tree.depth_eq_succ_of_parent hp]
    have hdep_le_i : ∀ idx < order.length, ∀ w : V, order.getD idx 0 = nid w → D.tree.depth w ≤ idx := by
      intro idx
      induction idx using Nat.strongRecOn with
      | ind m ihm =>
        intro hm w hmw
        cases hpw : D.tree.parent w with
        | none => rw [D.tree.parent_eq_none_iff.mp hpw, D.tree.depth_root]; exact Nat.zero_le _
        | some pw =>
          have hw_mem : nid w ∈ order := by rw [← hmw, List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
          obtain ⟨w', hw'F, hw'eq⟩ := (hmem _).mp hw_mem
          have hpwF : pw ∈ F := hpref w (hinj hw'eq ▸ hw'F) pw hpw
          obtain ⟨j', hj', hj'p⟩ := List.mem_iff_getElem.mp ((hmem _).mpr ⟨pw, hpwF, rfl⟩)
          have hj'p' : order.getD j' 0 = nid pw := by rw [List.getD_eq_getElem _ _ hj']; exact hj'p
          have hj'lt : j' < m := htopDown j' m hj' hm pw w hj'p' hmw hpw
          rw [D.tree.depth_eq_succ_of_parent hpw]
          have := ihm j' hj'lt hj' pw hj'p'; wr_omega
    have hlen_le : order.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd]
      have hsub : order.toFinset ⊆ Finset.univ.image nid := fun s hs => by
        obtain ⟨w, _, rfl⟩ := (hmem s).mp (List.mem_toFinset.mp hs)
        exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by rw [Finset.card_univ]))
    have := hdep_le_i i hi y hyi'; wr_omega

/-- Bottom-up `refGraftUpdateHeightsModel` on `ord` (`Nodup`, bottom-up listing of prefix `F`),
starting from `h0` already exact on all kept nodes `y ∉ F`, sets `height'[nid y] = D.tree.height y`
for EVERY `y : V`, and keeps every written height `≤ cap`. -/
public lemma refGraft_updateHeights_spec {V : Type*} [Fintype V] [DecidableEq V]
    {D : RootedTD V} {cap : ℕ} {ordL leftL rightL h0 : List ℕ} {nid : V → ℕ}
    {F : Finset V} {kNew : ℕ}
    (hinj : Function.Injective nid) (hlt : ∀ x : V, nid x < cap)
    (hcard_le : Fintype.card V ≤ cap)
    (hh0L : h0.length = cap) (hordL : kNew ≤ ordL.length)
    (hleft : ∀ x : V, leftL.getD (nid x) cap < cap →
      ∃ c : V, nid c = leftL.getD (nid x) cap ∧ D.tree.parent c = some x)
    (hright : ∀ x : V, rightL.getD (nid x) cap < cap →
      ∃ c : V, nid c = rightL.getD (nid x) cap ∧ D.tree.parent c = some x)
    (hch : ∀ x c : V, D.tree.parent c = some x →
      nid c = leftL.getD (nid x) cap ∨ nid c = rightL.getD (nid x) cap)
    (hh0_kept : ∀ x : V, x ∉ F → h0.getD (nid x) 0 = D.tree.height x)
    (hnd : (ordL.take kNew).Nodup)
    (hmem : ∀ s, s ∈ ordL.take kNew ↔ ∃ x ∈ F, nid x = s)
    (hbotUp : ∀ i j, i < kNew → j < kNew → ∀ c p : V,
      ordL.getD i 0 = nid c → ordL.getD j 0 = nid p → D.tree.parent c = some p → i < j) :
    (∀ k ≤ kNew,
      let hK := refGraftUpdateHeightsModel cap ordL leftL rightL k h0
      (∀ x : V, x ∉ F → hK.getD (nid x) 0 = D.tree.height x) ∧
      (∀ i < k, ∀ x : V, ordL.getD i 0 = nid x → hK.getD (nid x) 0 = D.tree.height x)) ∧
    (∀ i < kNew,
      (refGraftUpdateHeightsModel cap ordL leftL rightL (i + 1) h0).getD (ordL.getD i 0) 0 ≤ cap) := by
  have hinv : ∀ k ≤ kNew,
      let hK := refGraftUpdateHeightsModel cap ordL leftL rightL k h0
      (∀ x : V, x ∉ F → hK.getD (nid x) 0 = D.tree.height x) ∧
      (∀ i < k, ∀ x : V, ordL.getD i 0 = nid x → hK.getD (nid x) 0 = D.tree.height x) := by
    intro k; induction k with
    | zero => intro _; exact ⟨hh0_kept, fun _ h => by wr_omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih_kept, ih_done⟩ := ih (by wr_omega)
      wr_set hPrev := refGraftUpdateHeightsModel cap ordL leftL rightL k h0
      have hhL : hPrev.length = cap := by
        dsimp only [hPrev]; rw [refGraftUpdateHeightsModel_length, hh0L]
      have hk_mem : ordL.getD k 0 ∈ ordL.take kNew := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        have : ordL[k]'(by wr_omega) = (ordL.take kNew)[k]'(by rw [List.length_take]; wr_omega) := by
          rw [List.getElem_take]
        rw [this]; exact List.getElem_mem _
      obtain ⟨u, huF, huk⟩ := (hmem _).mp hk_mem
      -- Every child `c` of `u` already has exact height in `hPrev`!
      have hchild_h : ∀ c : V, D.tree.parent c = some u → hPrev.getD (nid c) 0 = D.tree.height c := by
        intro c hcu
        by_cases hcF : c ∈ F
        · have hc_mem : nid c ∈ ordL.take kNew := (hmem _).mpr ⟨c, hcF, rfl⟩
          obtain ⟨j, hj, hjc⟩ := List.mem_iff_getElem.mp hc_mem
          rw [List.length_take] at hj
          have hj_lt : j < kNew := by wr_omega
          have hjc' : ordL.getD j 0 = nid c := by
            rw [List.getD_eq_getElem _ _ (by wr_omega), ← hjc, List.getElem_take]
          have hjk : j < k := hbotUp j k hj_lt (by wr_omega) c u hjc' huk.symm hcu
          exact ih_done j hjk c hjc'
        · exact ih_kept c hcF
      -- Show `max hl hr + 1 = D.tree.height u`!
      wr_set lc := leftL.getD (nid u) cap
      wr_set rc := rightL.getD (nid u) cap
      wr_set hl := if lc < cap then hPrev.getD lc 0 else 0
      wr_set hr := if rc < cap then hPrev.getD rc 0 else 0
      have hmax_eq : max hl hr + 1 = D.tree.height u := by
        by_cases hch0 : D.tree.children u = ∅
        · have hlc_ge : ¬ lc < cap := fun hltc => by
            obtain ⟨c, _, hcp⟩ := hleft u hltc
            have : c ∈ D.tree.children u := (D.tree.mem_children_iff).mpr hcp
            rw [hch0] at this; exact Finset.notMem_empty c this
          have hrc_ge : ¬ rc < cap := fun hltc => by
            obtain ⟨c, _, hcp⟩ := hright u hltc
            have : c ∈ D.tree.children u := (D.tree.mem_children_iff).mpr hcp
            rw [hch0] at this; exact Finset.notMem_empty c this
          have hhl0 : hl = 0 := by dsimp only [hl]; simp only [hlc_ge, ↓reduceIte]
          have hhr0 : hr = 0 := by dsimp only [hr]; simp only [hrc_ge, ↓reduceIte]
          rw [hhl0, hhr0, D.tree.height_leaf hch0]; rfl
        · have hne : (D.tree.children u).Nonempty := Finset.nonempty_iff_ne_empty.mpr hch0
          rw [D.tree.height_eq_succ_sup_children hne, Nat.add_comm 1]
          congr 1
          apply le_antisymm
          · apply max_le
            · dsimp only [hl]; split_ifs with hlc
              · obtain ⟨c, hcn, hcp⟩ := hleft u hlc
                rw [show lc = nid c from hcn.symm, hchild_h c hcp]
                exact Finset.le_sup (f := D.tree.height) ((D.tree.mem_children_iff).mpr hcp)
              · exact Nat.zero_le _
            · dsimp only [hr]; split_ifs with hrc
              · obtain ⟨c, hcn, hcp⟩ := hright u hrc
                rw [show rc = nid c from hcn.symm, hchild_h c hcp]
                exact Finset.le_sup (f := D.tree.height) ((D.tree.mem_children_iff).mpr hcp)
              · exact Nat.zero_le _
          · apply Finset.sup_le; intro c hc
            have hcp : D.tree.parent c = some u := (D.tree.mem_children_iff).mp hc
            rcases hch u c hcp with hcl | hcr
            · have hlc : lc < cap := by dsimp only [lc]; rw [← hcl]; exact hlt c
              have : hl = D.tree.height c := by
                dsimp only [hl]; simp only [hlc, ↓reduceIte]
                rw [show lc = nid c from hcl.symm]; exact hchild_h c hcp
              rw [← this]; exact le_max_left _ _
            · have hrc : rc < cap := by dsimp only [rc]; rw [← hcr]; exact hlt c
              have : hr = D.tree.height c := by
                dsimp only [hr]; simp only [hrc, ↓reduceIte]
                rw [show rc = nid c from hcr.symm]; exact hchild_h c hcp
              rw [← this]; exact le_max_right _ _
      have hset_val : refGraftUpdateHeightsModel cap ordL leftL rightL (k + 1) h0 =
          hPrev.set (nid u) (D.tree.height u) := by
        dsimp only [refGraftUpdateHeightsModel]
        change hPrev.set (ordL.getD k 0)
          (max (if leftL.getD (ordL.getD k 0) cap < cap then hPrev.getD (leftL.getD (ordL.getD k 0) cap) 0 else 0)
               (if rightL.getD (ordL.getD k 0) cap < cap then hPrev.getD (rightL.getD (ordL.getD k 0) cap) 0 else 0) + 1) = _
        rw [← huk]; exact congrArg (hPrev.set (nid u)) hmax_eq
      dsimp only
      rw [hset_val]
      constructor
      · intro x hxNF
        have hne : nid u ≠ nid x := fun he => hxNF (hinj he.symm ▸ huF)
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hhL]; exact hlt x),
          List.getElem_set_ne hne, ← List.getD_eq_getElem _ _ (by rw [hhL]; exact hlt x)]
        exact ih_kept x hxNF
      · intro i hi x hix
        by_cases hik : i = k
        · subst hik
          have hxu : x = u := hinj (hix.symm.trans huk.symm)
          subst hxu
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hhL]; exact hlt x), List.getElem_set_self]
        · have hne : nid u ≠ nid x := fun he => by
            have hg1 : (ordL.take kNew)[i]'(by rw [List.length_take]; wr_omega) = nid x := by
              rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hix
            have hg2 : (ordL.take kNew)[k]'(by rw [List.length_take]; wr_omega) = nid u := by
              rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact huk.symm
            exact hik ((List.Nodup.getElem_inj_iff hnd).mp (hg1.trans (he.symm.trans hg2.symm)))
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hhL]; exact hlt x),
            List.getElem_set_ne hne, ← List.getD_eq_getElem _ _ (by rw [hhL]; exact hlt x)]
          exact ih_done i (by wr_omega) x hix
  refine ⟨hinv, fun i hi => ?_⟩
  have hi_mem : ordL.getD i 0 ∈ ordL.take kNew := by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    have : ordL[i]'(by wr_omega) = (ordL.take kNew)[i]'(by rw [List.length_take]; wr_omega) := by
      rw [List.getElem_take]
    rw [this]; exact List.getElem_mem _
  obtain ⟨u, _, hui⟩ := (hmem _).mp hi_mem
  rw [← hui, (hinv (i + 1) (by wr_omega)).2 i (Nat.lt_succ_self i) u hui.symm]
  have hsz_le : D.tree.size u ≤ Fintype.card V := Finset.card_le_univ _
  exact le_trans (D.tree.height_le_size u) (le_trans hsz_le hcard_le)

end RefGraftDepthHeightBridge

/-! ## Section 4: Kept `topNode` / `topEdgeNode` Invariance and `updateTopListModel` -/

section RefGraftTopBridge

private lemma topNode_iff_mem_bag_not_mem_adhesion {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} (T : RootedTD W) (hT : T.IsRootedTD G VG)
    {u : ℕ} (hu : u ∈ VG) (w : W) :
    w = T.topNode hT hu ↔ (u ∈ T.bag w ∧ u ∉ T.adhesion w) := by
  rw [topNode_iff_not_mem_parent_bag hT hu w]
  dsimp only [RootedTD.adhesion]
  cases hp : T.tree.parent w with
  | none => simp
  | some p =>
    simp only [Option.some.injEq, forall_eq', Finset.mem_inter, not_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩⟩

private lemma topEdgeNode_eq_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} (T : RootedTD W) (hT : T.IsRootedTD G VG)
    {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG) (hadj : G.Adj u v) (w : W) :
    T.topEdgeNode hT hu hv = w ↔
      (u ∈ T.bag w ∧ v ∈ T.bag w ∧ (w = T.topNode hT hu ∨ w = T.topNode hT hv)) := by
  have hs := T.topEdgeNode_spec hT hu hv hadj
  constructor
  · rintro rfl
    refine ⟨hs.1.1, hs.1.2, ?_⟩
    dsimp only [RootedTD.topEdgeNode]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · rintro ⟨huw, hvw, htop⟩
    have hanc1 : T.tree.Ancestor (T.topEdgeNode hT hu hv) w := hs.2 w huw hvw
    have hanc2 : T.tree.Ancestor w (T.topEdgeNode hT hu hv) := by
      rcases htop with rfl | rfl
      · exact T.topNode_ancestor_of_mem_bag hT hu hs.1.1
      · exact T.topNode_ancestor_of_mem_bag hT hv hs.1.2
    exact T.tree.ancestor_antisymm hanc1 hanc2

/-- Any kept node `y` in `D'` whose bag and adhesion match `x` in `D` is `D'.topNode u` iff `x`
is `D.topNode u`. -/
public lemma refGraft_kept_topNode_iff {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} {D' : RootedTD V'} (hD : D.IsRootedTD G VG) (hD' : D'.IsRootedTD G VG)
    {x : V} {y : V'} (hbag : D'.bag y = D.bag x) (hadh : D'.adhesion y = D.adhesion x)
    {u : ℕ} (hu : u ∈ VG) :
    y = D'.topNode hD' hu ↔ x = D.topNode hD hu := by
  rw [topNode_iff_mem_bag_not_mem_adhesion D' hD' hu y,
    topNode_iff_mem_bag_not_mem_adhesion D hD hu x, hbag, hadh]

/-- For an edge `G.Adj u v`, its `topEdgeNode` in `D'` is a kept node `y` (matching `x` in `D`)
iff its `topEdgeNode` in `D` is `x`. -/
public lemma refGraft_kept_topEdgeNode_iff {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} {D' : RootedTD V'} (hD : D.IsRootedTD G VG) (hD' : D'.IsRootedTD G VG)
    {x : V} {y : V'} (hbag : D'.bag y = D.bag x) (hadh : D'.adhesion y = D.adhesion x)
    {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG) (hadj : G.Adj u v) :
    D'.topEdgeNode hD' hu hv = y ↔ D.topEdgeNode hD hu hv = x := by
  rw [topEdgeNode_eq_iff D' hD' hu hv hadj y, topEdgeNode_eq_iff D hD hu hv hadj x, hbag,
    refGraft_kept_topNode_iff hD hD' hbag hadh hu,
    refGraft_kept_topNode_iff hD hD' hbag hadh hv]

/-- One `updateTopListModel` sweep over a listing `nodes` of prefix `F` of `D'` updates
`top'[u] = nid' (D'.topNode hD' hu)` for EVERY `u < n`, given that `top0[u]` is already valid
whenever `D'.topNode hD' hu ∉ F`. -/
public lemma refGraft_updateTopList_spec {V' : Type*} [Fintype V'] [DecidableEq V']
    {G : SimpleGraph ℕ} {D' : RootedTD V'} {n cap : ℕ}
    (hD' : D'.IsRootedTD G (Finset.range n))
    {nodes parList top0 : List ℕ} {nid' : V' → ℕ} {bagOf : ℕ → Finset ℕ} {F : Finset V'}
    (hinj : Function.Injective nid') (hlt : ∀ y : V', nid' y < cap)
    (htop0L : top0.length = n)
    (hbagOf : ∀ y : V', bagOf (nid' y) = D'.bag y)
    (hpar_eq : ∀ y : V', match D'.tree.parent y with
      | none => parList.getD (nid' y) cap = cap
      | some p => parList.getD (nid' y) cap = nid' p)
    (hmem : ∀ s, s ∈ nodes ↔ ∃ y ∈ F, nid' y = s)
    (htop0_kept : ∀ u (hu : u < n), D'.topNode hD' (Finset.mem_range.mpr hu) ∉ F →
      top0.getD u 0 = nid' (D'.topNode hD' (Finset.mem_range.mpr hu))) :
    ∀ u (hu : u < n),
      (updateTopListModel cap nodes parList bagOf top0 nodes.length).getD u 0 =
        nid' (D'.topNode hD' (Finset.mem_range.mpr hu)) := by
  intro u hu
  wr_set yTop := D'.topNode hD' (Finset.mem_range.mpr hu)
  have hstep : ∀ k ≤ nodes.length,
      (updateTopListModel cap nodes parList bagOf top0 k).getD u 0 =
        if nid' yTop ∈ nodes.take k then nid' yTop else top0.getD u 0 := by
    intro k; induction k with
    | zero => intro _; simp [updateTopListModel]
    | succ k ih =>
      intro hk
      have hk_lt : k < nodes.length := by wr_omega
      have hlen_k : (updateTopListModel cap nodes parList bagOf top0 k).length = n := by
        rw [updateTopListModel_length, htop0L]
      have hk_mem : nodes.getD k 0 ∈ nodes := by
        rw [List.getD_eq_getElem _ _ hk_lt]; exact List.getElem_mem hk_lt
      obtain ⟨y, hyF, hyk⟩ := (hmem _).mp hk_mem
      have hpar_y := hpar_eq y
      have hhasPar : decide (parList.getD (nid' y) cap < cap) = (D'.tree.parent y).isSome := by
        cases hp : D'.tree.parent y with
        | none => rw [hp] at hpar_y; dsimp only at hpar_y; rw [hpar_y]; simp
        | some p => rw [hp] at hpar_y; dsimp only at hpar_y; rw [hpar_y]; simp [hlt p]
      have hbp_eq : (bagOf (parList.getD (nid' y) cap)).sort (· ≤ ·) =
          (match D'.tree.parent y with | none => ∅ | some p => D'.bag p).sort (· ≤ ·) ∨
          (D'.tree.parent y).isSome = false := by
        cases hp : D'.tree.parent y with
        | none => right; simp
        | some p => left; rw [hp] at hpar_y; dsimp only at hpar_y; rw [hpar_y, hbagOf p]
      dsimp only [updateTopListModel]
      rw [← hyk, hbagOf y, hhasPar]
      -- Apply `updateTopOneModel_correct`!
      have hupd : (updateTopOneModel (nid' y) (D'.tree.parent y).isSome ((D'.bag y).sort (· ≤ ·))
            ((bagOf (parList.getD (nid' y) cap)).sort (· ≤ ·))
            (updateTopListModel cap nodes parList bagOf top0 k) (D'.bag y).card).getD u 0 =
          if y = yTop then nid' y else (updateTopListModel cap nodes parList bagOf top0 k).getD u 0 := by
        rcases hbp_eq with hbp | hnone
        · rw [hbp]
          exact updateTopOneModel_correct hD' y hlen_k hu
        · -- When `parent y = none`, `hasParent = false`, so `bpList` is irrelevant!
          have hlen_sort : ((D'.bag y).sort (· ≤ ·)).length = (D'.bag y).card := Finset.length_sort _
          rw [updateTopOneModel_getD (by wr_omega) (Finset.sort_nodup _ _) (by rw [hlen_sort]),
            ← hlen_sort, List.take_length, hnone]
          have hiff : (u ∈ (D'.bag y).sort (· ≤ ·) ∧ (false = false ∨
              u ∉ (bagOf (parList.getD (nid' y) cap)).sort (· ≤ ·))) ↔ y = yTop := by
            rw [Finset.mem_sort, topNode_iff_not_mem_parent_bag hD' (Finset.mem_range.mpr hu) y]
            have hpn : D'.tree.parent y = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hnone)
            simp [hpn]
          split_ifs <;> first | rfl | (exfalso; exact ‹¬ _› (hiff.mpr ‹_›)) | (exfalso; exact ‹¬ _› (hiff.mp ‹_›))
      rw [hupd, ih (by wr_omega)]
      have htake : nodes.take (k + 1) = nodes.take k ++ [nid' y] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
          ← List.getD_eq_getElem _ 0 hk_lt, ← hyk]
      rw [htake]
      by_cases hyEq : y = yTop
      · subst hyEq
        have hmem_rhs : nid' yTop ∈ nodes.take k ++ [nid' yTop] :=
          List.mem_append_right _ (List.mem_singleton.mpr rfl)
        simp only [hmem_rhs, ↓reduceIte]
      · have hne : nid' yTop ≠ nid' y := fun h => hyEq (hinj h).symm
        have hiff_rhs : nid' yTop ∈ nodes.take k ++ [nid' y] ↔ nid' yTop ∈ nodes.take k := by
          simp only [List.mem_append, List.mem_singleton, hne, or_false]
        simp only [hyEq, ↓reduceIte, hiff_rhs]
  rw [hstep nodes.length le_rfl, List.take_length]
  by_cases htopF : yTop ∈ F
  · have hm : nid' yTop ∈ nodes := (hmem _).mpr ⟨yTop, htopF, rfl⟩
    simp only [hm, ↓reduceIte]
  · have hnm : nid' yTop ∉ nodes := fun hm => by
      obtain ⟨y, hyF, hyEq⟩ := (hmem _).mp hm
      exact htopF (hinj hyEq ▸ hyF)
    simp only [hnm, ↓reduceIte]
    exact htop0_kept u hu htopF

end RefGraftTopBridge

end MinorDecomp.Dyn

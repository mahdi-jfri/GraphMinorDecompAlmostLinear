module

public import MinorDecomp.Nest.Lemma108Statement
public import MinorDecomp.Nest.Lemma108Sites
public import MinorDecomp.Surface.Miss
import MinorDecomp.Wram.FastArithHook

/-!
# `DiskSplitHyp` from Lemma 10.8 as the paper states it

`Lemma108Statement` (Lemma 10.8) gives two child cylinders with a joint extension
of supported child subgraphs by the legs. `DiskSplitHyp`, which Lemma 10.2 uses, asks for each
child that transactions, crosses and fans of the child lift to the parent, and for a witness.
This file derives it (`Lemma108Statement.toDiskSplitHyp`).

* The order: the ends of the child radial paths appear around the child society as the ends of their
  parent radial paths appear around the parent society, possibly reversed. So crossings and segments
  move from the child to the parent (`cross_transfer`, `seg_transfer`).
* The lift of a set `A` of child vertices: the image of its part in the supported region (the
  closed inner graph of the last child cycle and the radial prefixes through their first contact
  with it), and the legs of the radial paths whose ends lie in `A`. Lifts of disjoint sets are
  disjoint, by the joint extension.
* Transactions and crosses lift by `Lemma108Out.extend_paths`: the child paths are supported at the
  last child cycle (`IsRayLinkage.supported`). Fans lift piece by piece. Their union is a supported
  subgraph, and `Lemma108Out.extend_sub` gives its agreement with the parent radial paths.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Lists -/

/-- A list read along a strictly increasing map is a sublist. -/
theorem ofFn_comp_sublist_of_strictMono {α : Type*} {a n : ℕ} (h : Fin n → α) (g : Fin a → Fin n)
    (hg : StrictMono g) : (List.ofFn fun i => h (g i)).Sublist (List.ofFn h) := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  have e1 : (List.ofFn fun i => h (g i)).length = a := List.length_ofFn
  have e2 : (List.ofFn h).length = n := List.length_ofFn
  refine ⟨OrderEmbedding.ofStrictMono (fun ix => Fin.cast e2.symm (g (Fin.cast e1 ix)))
    (fun i j hij => hg hij), fun ix => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  rfl

/-- A list of values read backwards. -/
theorem ofFn_reverse_eq {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f (Fin.rev i)) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  congr 1
  ext
  simp only [Fin.val_rev]
  simp at h1
  wr_omega

/-- A cyclic sublist stays one after mapping both lists. -/
theorem CyclicSublist.map_both {xs Ω : List ℕ} (f : ℕ → ℕ) (h : CyclicSublist xs Ω) :
    CyclicSublist (xs.map f) (Ω.map f) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, by rw [← List.map_rotate]; exact hr.map f⟩

/-! ## Support of a subgraph at a cycle -/

namespace TracedMap

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
  {hs : 0 < s} {K : ℕ} {P : Fin K → Path}

/-- One radial path at cycle `k`: its first contact with `C k` is at the index `findIdx`, the radial
path is outside cycle `k` up to that index, and in the closed inner graph of cycle `k` after it. -/
theorem ray_at_ring_of_rays (hCyl : R.IsCylindrical) (hP : T.IsRays hR arcChoice hN hs P)
    (x : Fin K) (k : Fin s) :
    ∃ a₀, ∃ ha : a₀ < (P x).verts.length,
      (P x).verts.findIdx (fun v => decide (v ∈ (C k).verts)) = a₀ ∧
      (∀ j (_hj : j ≤ a₀), (P x).verts[j]'(by wr_omega) ∈ (T.ringOuter hR arcChoice hN k).verts) ∧
      (∀ j (_hj : j < a₀) (hj' : j < (P x).edges.length),
        (P x).edges[j] ∈ (T.ringOuter hR arcChoice hN k).edges) ∧
      (∀ j (hj : j < (P x).verts.length), a₀ < j →
        (P x).verts[j] ∈ (T.ringClosedInner hR arcChoice hN k).verts) ∧
      (∀ j (hj : j < (P x).edges.length), a₀ ≤ j →
        (P x).edges[j] ∈ (T.ringClosedInner hR arcChoice hN k).edges) := by
  have hΓ := T.fullTrace_isCycle hR (hN.grounded k) (hN.avoids_center k)
  have hlast : (P x).last ∈
      (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded k) (hN.avoids_center k))).verts :=
    (hN.fullTrace_inner_mono arcChoice (show (⟨0, hs⟩ : Fin s) ≤ k from Nat.zero_le _)).1
      (hP.1 x).1.2.2.1
  obtain ⟨a₀, a₁, ha01, ha1lt, hV_iff, hE_iff, hprefV, hprefE, _, hsufV, hsufE, _, _, _⟩ :=
    T.orthogonal_ray_decomp hR hCyl arcChoice hΓ (hN.separates k)
      (T.trackNodes_fullTrace_subset hR (hN.grounded k) (hN.avoids_center k))
      (hP.1 x).1.1 (hP.1 x).1.2.1 hlast ((hP.1 x).2 k)
  have hfind : (P x).verts.findIdx (fun v => decide (v ∈ (C k).verts)) = a₀ := by
    rw [List.findIdx_eq (by wr_omega)]
    refine ⟨decide_eq_true ((hV_iff ⟨a₀, by wr_omega⟩).mpr ⟨le_refl _, ha01⟩), fun j hj => ?_⟩
    refine decide_eq_false fun hmem => ?_
    have := (hV_iff ⟨j, by wr_omega⟩).mp hmem
    dsimp only at this
    wr_omega
  refine ⟨a₀, by wr_omega, hfind, fun j hj => hprefV j hj, fun j hj hj' => hprefE j hj, ?_, ?_⟩
  · intro j hj hlt
    by_cases hle : j ≤ a₁
    · exact Or.inr ((hV_iff ⟨j, hj⟩).mpr ⟨by dsimp only; wr_omega, hle⟩)
    · exact Or.inl (hsufV j hj (by wr_omega))
  · intro j hj hle
    by_cases hlt : j < a₁
    · exact Or.inr ((hE_iff ⟨j, hj⟩).mpr ⟨hle, hlt⟩)
    · exact Or.inl (hsufE j hj (by wr_omega))

/-- Agreement on an outer graph passes to a smaller outer graph. -/
theorem agreesOn_mono {H₁ H₂ W W' : Subgraph} (h : H₁.AgreesOn H₂ W)
    (hsub : W'.verts ⊆ W.verts ∧ W'.edges ⊆ W.edges) : H₁.AgreesOn H₂ W' := by
  constructor
  · ext v
    constructor
    · rintro ⟨hv, hW⟩
      have hm : v ∈ H₁.verts ∩ W.verts := ⟨hv, hsub.1 hW⟩
      rw [h.1] at hm
      exact ⟨hm.1, hW⟩
    · rintro ⟨hv, hW⟩
      have hm : v ∈ H₂.verts ∩ W.verts := ⟨hv, hsub.1 hW⟩
      rw [← h.1] at hm
      exact ⟨hm.1, hW⟩
  · ext e
    constructor
    · rintro ⟨he, hW⟩
      have hm : e ∈ H₁.edges ∩ W.edges := ⟨he, hsub.2 hW⟩
      rw [h.2] at hm
      exact ⟨hm.1, hW⟩
    · rintro ⟨he, hW⟩
      have hm : e ∈ H₂.edges ∩ W.edges := ⟨he, hsub.2 hW⟩
      rw [← h.2] at hm
      exact ⟨hm.1, hW⟩

/-- **Support of a subgraph at a cycle**: a subgraph that agrees with
some radial paths outside cycle `i` is supported at every cycle `k ≥ i`. Outside the closed inner
graph of cycle `k` it lies on the prefixes of the radial paths through their first contact with
cycle `k`, and it contains these prefixes. -/
theorem sub_supported (hCyl : R.IsCylindrical) (hP : T.IsRays hR arcChoice hN hs P)
    {H : Subgraph} (hH : H.IsSubgraphOf S.graph) {Sel : Finset (Fin K)} {i k : Fin s}
    (h : H.AgreesOn (raysOn P Sel) (T.ringOuter hR arcChoice hN i)) (hik : i ≤ k) :
    SubgraphSupportedAt H P Sel (T.ringClosedInner hR arcChoice hN k) (C k) := by
  have hag : H.AgreesOn (raysOn P Sel) (T.ringOuter hR arcChoice hN k) :=
    agreesOn_mono h (ringOuter_anti arcChoice hN hik)
  have hΓ := T.fullTrace_isCycle hR (hN.grounded k) (hN.avoids_center k)
  obtain ⟨_, _, _, hIO_union, _, hE_union, _, _, _⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓ (hN.separates k)
  have hvO : ∀ v ∈ H.verts, v ∉ (T.ringClosedInner hR arcChoice hN k).verts →
      v ∈ (raysOn P Sel).verts := by
    intro v hv hnot
    have hio : v ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded k) (hN.avoids_center k))).verts ∪
        (T.ringOuter hR arcChoice hN k).verts := by
      change v ∈ _ ∪ (T.outerSubgraph arcChoice _).verts
      rw [hIO_union]; exact hH.1 v hv
    have hO := hio.resolve_left fun hI => hnot (Or.inl hI)
    have hmem : v ∈ H.verts ∩ (T.ringOuter hR arcChoice hN k).verts := ⟨hv, hO⟩
    rw [hag.1] at hmem
    exact hmem.1
  have heO : ∀ e ∈ H.edges, e ∉ (T.ringClosedInner hR arcChoice hN k).edges →
      e ∈ (raysOn P Sel).edges := by
    intro e he hnot
    obtain ⟨hlt, -⟩ := hH.2 e he
    have hio : e ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded k) (hN.avoids_center k))).edges ∪
        (T.ringOuter hR arcChoice hN k).edges := by
      change e ∈ _ ∪ (T.outerSubgraph arcChoice _).edges
      rw [hE_union]; exact hlt
    have hO := hio.resolve_left fun hI => hnot (Or.inl hI)
    have hmem : e ∈ H.edges ∩ (T.ringOuter hR arcChoice hN k).edges := ⟨he, hO⟩
    rw [hag.2] at hmem
    exact hmem.1
  refine ⟨fun v hv => ?_, fun e he => ?_, fun c hc => ⟨fun v hv => ?_, fun e he => ?_⟩⟩
  · by_cases hI : v ∈ (T.ringClosedInner hR arcChoice hN k).verts
    · exact Or.inl hI
    · right
      obtain ⟨c, hc, hvc⟩ := hvO v hv hI
      obtain ⟨a₀, ha, hfind, _, _, hin, _⟩ := ray_at_ring_of_rays hCyl hP c k
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvc
      refine ⟨c, hc, ?_⟩
      have hjle : j ≤ a₀ := by
        by_contra hgt
        exact hI (hin j hj (by wr_omega))
      change _ ∈ List.take _ _
      rw [hfind]
      exact List.mem_take_iff_getElem.mpr ⟨j, by wr_omega, rfl⟩
  · by_cases hI : e ∈ (T.ringClosedInner hR arcChoice hN k).edges
    · exact Or.inl hI
    · right
      obtain ⟨c, hc, hec⟩ := heO e he hI
      obtain ⟨a₀, ha, hfind, _, _, _, hin⟩ := ray_at_ring_of_rays hCyl hP c k
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hec
      refine ⟨c, hc, ?_⟩
      have hjlt : j < a₀ := by
        by_contra hge
        exact hI (hin j hj (by wr_omega))
      change _ ∈ List.take _ _
      rw [hfind]
      exact List.mem_take_iff_getElem.mpr ⟨j, by wr_omega, rfl⟩
  · obtain ⟨a₀, ha, hfind, hout, _, _, _⟩ := ray_at_ring_of_rays hCyl hP c k
    change _ ∈ List.take _ _ at hv
    rw [hfind] at hv
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hv
    have hmem : (P c).verts[j] ∈ (raysOn P Sel).verts ∩ (T.ringOuter hR arcChoice hN k).verts :=
      ⟨⟨c, hc, List.getElem_mem _⟩, hout j (by wr_omega)⟩
    rw [← hag.1] at hmem
    exact hmem.1
  · obtain ⟨a₀, ha, hfind, _, hout, _, _⟩ := ray_at_ring_of_rays hCyl hP c k
    change _ ∈ List.take _ _ at he
    rw [hfind] at he
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp he
    have hmem : (P c).edges[j] ∈ (raysOn P Sel).edges ∩ (T.ringOuter hR arcChoice hN k).edges :=
      ⟨⟨c, hc, List.getElem_mem _⟩, hout j (by wr_omega) _⟩
    rw [← hag.2] at hmem
    exact hmem.1

end TracedMap

/-! ## Banked cylinders -/

namespace BankedCylinder

variable {S : Society} {t : ℕ} (cy : BankedCylinder S t)

/-- The radial paths of a banked cylinder are radial paths of its nest. -/
theorem isRays : cy.T.IsRays cy.hR cy.arcChoice cy.hN cy.ht_pos cy.allRadials :=
  ⟨cy.allRadials_orth, cy.allRadials_disj, cy.allRadials_order⟩

/-- Red ends read along `a` and then blue ends read along `b`. -/
def twoBlock {h : ℕ} (a b : Fin h → Fin (t / 2)) : List ℕ :=
  List.ofFn (fun i => (cy.red (a i)).first) ++ List.ofFn (fun j => (cy.blue (b j)).first)

/-- Red ends and blue ends read along increasing maps appear in this order around the society. -/
theorem twoBlock_mono {h : ℕ} {a b : Fin h → Fin (t / 2)} (ha : StrictMono a)
    (hb : StrictMono b) : CyclicSublist (cy.twoBlock a b) S.sites :=
  CyclicSublist.of_sublist_left
    ((ofFn_comp_sublist_of_strictMono (fun i => (cy.red i).first) a ha).append
      (ofFn_comp_sublist_of_strictMono (fun j => (cy.blue j).first) b hb)) cy.horder

/-- Read along decreasing maps, they appear in the reverse order. -/
theorem twoBlock_anti {h : ℕ} {a b : Fin h → Fin (t / 2)} (ha : StrictAnti a)
    (hb : StrictAnti b) : CyclicSublist (cy.twoBlock a b).reverse S.sites := by
  have ha' : StrictMono fun i => a (Fin.rev i) := fun i j hij => ha (Fin.rev_lt_rev.mpr hij)
  have hb' : StrictMono fun i => b (Fin.rev i) := fun i j hij => hb (Fin.rev_lt_rev.mpr hij)
  have hm := cy.twoBlock_mono ha' hb'
  have e1 : (List.ofFn fun i => (cy.red (a i)).first).reverse =
      List.ofFn fun i => (cy.red (a (Fin.rev i))).first := by
    exact ofFn_reverse_eq _
  have e2 : (List.ofFn fun j => (cy.blue (b j)).first).reverse =
      List.ofFn fun j => (cy.blue (b (Fin.rev j))).first := by
    exact ofFn_reverse_eq _
  unfold twoBlock at hm ⊢
  rw [List.reverse_append, e1, e2]
  have e3 := List.rotate_append_length_eq (List.ofFn fun i => (cy.red (a (Fin.rev i))).first)
    (List.ofFn fun j => (cy.blue (b (Fin.rev j))).first)
  rw [← e3]
  exact hm.rotate _

theorem allRadials_red (i : Fin (t / 2)) :
    cy.allRadials ⟨i.1, by have := i.2; wr_omega⟩ = cy.red i := by
  unfold BankedCylinder.allRadials
  simp only [i.2, ↓reduceDIte]

theorem allRadials_blue (j : Fin (t / 2)) :
    cy.allRadials ⟨t / 2 + j.1, by have := j.2; have := cy.ht_even; wr_omega⟩ = cy.blue j := by
  unfold BankedCylinder.allRadials
  simp only [show ¬ t / 2 + j.1 < t / 2 by wr_omega, ↓reduceDIte]
  congr 1
  ext; simp

end BankedCylinder

/-! ## The output of Lemma 10.8 -/

/-- The last child cycle. -/
def Lemma108Out.lastIdx {x : ℕ} (hx : 1 ≤ x) : Fin x := ⟨x - 1, by wr_omega⟩

namespace Lemma108Out

variable {B x : ℕ} {S : Society} {t : ℕ} {cyl : BankedCylinder S t} {ht : 2 ≤ t} {hx : 1 ≤ x}
  {u : ℕ} {π : Equiv.Perm (Fin u)} {M : ℕ} (out : Lemma108Out B x cyl ht hx π M)

/-- The parent radial path of child radial path `idx` of child `c`. -/
def pray (c : Fin 2) (idx : Fin x) : Fin t :=
  bankMap cyl.ht_even (out.cylc c).ht_even (out.rMap c) (out.bMap c) idx

/-- The society end of child radial path `idx` of child `c`. -/
def cfirst (c : Fin 2) (idx : Fin x) : ℕ := ((out.cylc c).allRadials idx).first

/-- The society end of its parent radial path. -/
def pfirst (c : Fin 2) (idx : Fin x) : ℕ := (cyl.allRadials (out.pray c idx)).first

theorem pray_red (c : Fin 2) (i : Fin (x / 2)) :
    out.pray c ⟨i.1, by have := i.2; wr_omega⟩ = ⟨(out.rMap c i).1, by
      have := (out.rMap c i).2; wr_omega⟩ := by
  unfold pray bankMap
  simp only [i.2, ↓reduceDIte]

theorem pray_blue (c : Fin 2) (j : Fin (x / 2)) :
    out.pray c ⟨x / 2 + j.1, by have := j.2; have := (out.cylc c).ht_even; wr_omega⟩ =
      ⟨t / 2 + (out.bMap c j).1, by have := (out.bMap c j).2; have := cyl.ht_even; wr_omega⟩ := by
  unfold pray bankMap
  simp only [show ¬ x / 2 + j.1 < x / 2 by wr_omega, ↓reduceDIte]
  congr 3
  ext; simp

theorem pray_injective (c : Fin 2) : Function.Injective (out.pray c) := by
  have hr : Function.Injective (out.rMap c) := by
    rcases out.bank_order c with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.injective
    · exact h.injective
  have hb : Function.Injective (out.bMap c) := by
    rcases out.bank_order c with ⟨-, h⟩ | ⟨-, h⟩
    · exact h.injective
    · exact h.injective
  intro a b hab
  have hv := congrArg Fin.val hab
  unfold pray bankMap at hv
  have hrt := fun i => (out.rMap c i).2
  have hbt := fun j => (out.bMap c j).2
  have he := (out.cylc c).ht_even
  by_cases ha : a.1 < x / 2 <;> by_cases hb' : b.1 < x / 2 <;>
    simp only [ha, hb', ↓reduceDIte] at hv
  · exact Fin.ext (by have := congrArg Fin.val (hr (Fin.ext hv)); simpa using this)
  · have := hrt ⟨a.1, ha⟩; wr_omega
  · have := hrt ⟨b.1, hb'⟩; wr_omega
  · have e := hb (Fin.ext (Nat.add_left_cancel hv))
    have := congrArg Fin.val e
    simp only at this
    exact Fin.ext (by wr_omega)

/-- The ends of the child radial paths, in order. -/
def cfl (c : Fin 2) : List ℕ := List.ofFn (out.cfirst c)

/-- The ends of their parent radial paths, in the same order. -/
def pfl (c : Fin 2) : List ℕ := List.ofFn (out.pfirst c)

theorem cfl_order (c : Fin 2) : CyclicSublist (out.cfl c) (out.Sc c).sites :=
  (out.cylc c).allRadials_order

theorem cfl_nodup (c : Fin 2) : (out.cfl c).Nodup :=
  (out.cfl_order c).nodup (out.valid c).2.1

theorem pfl_nodup (c : Fin 2) : (out.pfl c).Nodup := by
  unfold pfl
  rw [List.nodup_ofFn]
  intro a b hab
  exact out.pray_injective c (cyl.isRays.first_injective hab)

theorem pfl_eq (c : Fin 2) : out.pfl c = cyl.twoBlock (out.rMap c) (out.bMap c) := by
  have he := (out.cylc c).ht_even
  apply List.ext_getElem (by simp [pfl, BankedCylinder.twoBlock]; wr_omega)
  intro i h1 h2
  have hi : i < x := by simpa [pfl] using h1
  simp only [pfl, List.getElem_ofFn, BankedCylinder.twoBlock]
  by_cases hlt : i < x / 2
  · have hl : i < (List.ofFn fun i => (cyl.red (out.rMap c i)).first).length := by
      simp; exact hlt
    rw [List.getElem_append_left hl, List.getElem_ofFn]
    unfold pfirst
    rw [show (⟨i, hi⟩ : Fin x) = ⟨(⟨i, hlt⟩ : Fin (x / 2)).1, by wr_omega⟩ from rfl,
      out.pray_red c ⟨i, hlt⟩, cyl.allRadials_red (out.rMap c ⟨i, hlt⟩)]
  · have hl : (List.ofFn fun i => (cyl.red (out.rMap c i)).first).length ≤ i := by
      simp; wr_omega
    rw [List.getElem_append_right hl, List.getElem_ofFn]
    unfold pfirst
    have e : (⟨i, hi⟩ : Fin x) =
        ⟨x / 2 + (⟨i - x / 2, by wr_omega⟩ : Fin (x / 2)).1, by wr_omega⟩ :=
      Fin.ext (by simp; wr_omega)
    rw [e, out.pray_blue c ⟨i - x / 2, by wr_omega⟩, 
      cyl.allRadials_blue (out.bMap c ⟨i - x / 2, by wr_omega⟩)]
    simp only [List.length_ofFn]

/-- **The parent ends appear in the order of the child ends, or in the reverse order**. -/
theorem pfl_order (c : Fin 2) :
    CyclicSublist (out.pfl c) S.sites ∨ CyclicSublist (out.pfl c).reverse S.sites := by
  rw [out.pfl_eq]
  rcases out.bank_order c with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (cyl.twoBlock_mono h1 h2)
  · exact Or.inr (cyl.twoBlock_anti h1 h2)

theorem pfl_order' (c : Fin 2) :
    CyclicSublist (out.pfl c) S.sites ∨ CyclicSublist (out.pfl c) S.sites.reverse := by
  rcases out.pfl_order c with h | h
  · exact Or.inl h
  · right
    have := h.reverse
    rwa [List.reverse_reverse] at this

theorem cfirst_mem (c : Fin 2) (i : Fin x) : out.cfirst c i ∈ out.cfl c :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

theorem pfirst_mem (c : Fin 2) (i : Fin x) : out.pfirst c i ∈ out.pfl c :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

theorem pfirst_injective (c : Fin 2) : Function.Injective (out.pfirst c) :=
  List.nodup_ofFn.mp (out.pfl_nodup c)

theorem cfirst_injective (c : Fin 2) : Function.Injective (out.cfirst c) :=
  List.nodup_ofFn.mp (out.cfl_nodup c)

/-- **Crossings move from the child to the parent.** -/
theorem cross_transfer (hS : S.sites.Nodup) (c : Fin 2) (i j k l : Fin x) (hij : i ≠ j) :
    Crosses (out.Sc c).sites (out.cfirst c i) (out.cfirst c j) (out.cfirst c k) (out.cfirst c l) ↔
      Crosses S.sites (out.pfirst c i) (out.pfirst c j) (out.pfirst c k) (out.pfirst c l) := by
  rw [← Crosses.cyclicSublist_iff (out.valid c).2.1 (out.cfl_order c) (out.cfirst_mem c i)
    (out.cfirst_mem c j) (out.cfirst_mem c k) (out.cfirst_mem c l)]
  rw [show out.cfl c = List.ofFn (out.cfirst c) from rfl,
    Crosses.ofFn_iff (out.cfl_nodup c) (out.pfl_nodup c) i j k l]
  change Crosses (out.pfl c) _ _ _ _ ↔ _
  rcases out.pfl_order' c with h | h
  · exact Crosses.cyclicSublist_iff hS h (out.pfirst_mem c i) (out.pfirst_mem c j)
      (out.pfirst_mem c k) (out.pfirst_mem c l)
  · rw [Crosses.cyclicSublist_iff (List.nodup_reverse.mpr hS) h (out.pfirst_mem c i)
      (out.pfirst_mem c j) (out.pfirst_mem c k) (out.pfirst_mem c l)]
    have hsub := h.subset
    exact Crosses.reverse_iff hS (by simpa using hsub _ (out.pfirst_mem c i))
      (by simpa using hsub _ (out.pfirst_mem c j)) (by simpa using hsub _ (out.pfirst_mem c k))
      (by simpa using hsub _ (out.pfirst_mem c l))
      (fun e => hij (out.pfirst_injective c e))

/-- The parent end of the child end `v`. -/
def phi (c : Fin 2) (v : ℕ) : ℕ := (out.pfl c).getD ((out.cfl c).idxOf v) 0

theorem phi_cfirst (c : Fin 2) (i : Fin x) : out.phi c (out.cfirst c i) = out.pfirst c i := by
  unfold phi
  have hi : (out.cfl c).idxOf (out.cfirst c i) = i.1 := by
    have := List.Nodup.idxOf_getElem (out.cfl_nodup c) i.1 (by simp [cfl])
    simpa [cfl] using this
  rw [hi, List.getD_eq_getElem _ _ (by simp [pfl])]
  simp [pfl]

theorem map_phi (c : Fin 2) : (out.cfl c).map (out.phi c) = out.pfl c := by
  unfold cfl pfl
  rw [List.map_ofFn]
  congr 1
  funext i
  exact out.phi_cfirst c i

/-- **Segments move from the child to the parent.** Two boundaries of child ends that appear one
after the other give two disjoint segments of the parent society containing their parent ends. -/
theorem seg_transfer (hS : S.sites.Nodup) (c : Fin 2) {as bs : List ℕ}
    (h : CyclicSublist (as ++ bs) (out.cfl c)) :
    ∃ A B', IsSegment S.sites A ∧ IsSegment S.sites B' ∧ Disjoint A B' ∧
      (∀ v ∈ as, out.phi c v ∈ A) ∧ ∀ v ∈ bs, out.phi c v ∈ B' := by
  have hm := h.map_both (out.phi c)
  rw [out.map_phi, List.map_append] at hm
  rcases out.pfl_order' c with ho | ho
  · obtain ⟨A, B', hA, hB, hAB, h1, h2⟩ := (hm.trans ho).exists_disjoint_segments hS
    exact ⟨A, B', hA, hB, hAB, fun v hv => h1 _ (List.mem_map_of_mem hv),
      fun v hv => h2 _ (List.mem_map_of_mem hv)⟩
  · have hr := (hm.trans ho).reverse
    rw [List.reverse_reverse, List.reverse_append] at hr
    obtain ⟨B', A, hB, hA, hAB, h1, h2⟩ := hr.exists_disjoint_segments hS
    exact ⟨A, B', hA, hB, hAB.symm,
      fun v hv => h2 _ (List.mem_reverse.mpr (List.mem_map_of_mem hv)),
      fun v hv => h1 _ (List.mem_reverse.mpr (List.mem_map_of_mem hv))⟩

/-! ## The legs -/

theorem crad_path (c : Fin 2) (idx : Fin x) :
    ((out.cylc c).allRadials idx).IsPathIn (out.Sc c).graph {v | v < (out.Sc c).graph.n}
      {e | e < (out.Sc c).graph.m} :=
  (out.cylc c).isRays.isPath idx

theorem pray_path (c : Fin 2) (idx : Fin x) :
    (cyl.allRadials (out.pray c idx)).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
  cyl.isRays.isPath _

theorem leg_spec (c : Fin 2) (idx : Fin x) : ∃ j j', j < j' ∧
    j' < (cyl.allRadials (out.pray c idx)).verts.length ∧
    out.legs c idx = (cyl.allRadials (out.pray c idx)).subpath 0 j ∧
    ((out.cylc c).allRadials idx).embed (out.emb c).vEmb (out.emb c).eEmb =
      (cyl.allRadials (out.pray c idx)).subpath j j' :=
  out.leg_ray c idx

theorem cfirst_lt (c : Fin 2) (idx : Fin x) : out.cfirst c idx < (out.Sc c).graph.n :=
  (out.crad_path c idx).2.2.2.1 _ (Path.first_mem_verts (out.crad_path c idx).1)

/-- The last vertex of a leg is the image of the end of its child radial path. -/
theorem leg_last (c : Fin 2) (idx : Fin x) :
    (out.legs c idx).last = (out.emb c).vEmb (out.cfirst c idx) := by
  obtain ⟨j, j', hjj, hj', hleg, hemb⟩ := out.leg_spec c idx
  have h1 := congrArg Path.first hemb
  rw [Path.embed_first (out.crad_path c idx).1, Path.subpath_first (by wr_omega) hj'] at h1
  rw [hleg, Path.subpath_last (Nat.zero_le _) (by wr_omega)]
  exact h1.symm

/-- The first vertex of a leg is the end of its parent radial path. -/
theorem leg_first (c : Fin 2) (idx : Fin x) : (out.legs c idx).first = out.pfirst c idx := by
  obtain ⟨j, j', hjj, hj', hleg, -⟩ := out.leg_spec c idx
  rw [hleg, Path.subpath_first (Nat.zero_le _) (by wr_omega)]
  exact (Path.first_eq_getElem_zero (by wr_omega)).symm

theorem leg_path (c : Fin 2) (idx : Fin x) :
    (out.legs c idx).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
  obtain ⟨j, j', hjj, hj', hleg, -⟩ := out.leg_spec c idx
  rw [hleg]
  exact Path.subpath_isPathIn (out.pray_path c idx) (Nat.zero_le _) (by wr_omega)

theorem leg_sub_ray (c : Fin 2) (idx : Fin x) {v : ℕ} (hv : v ∈ (out.legs c idx).verts) :
    v ∈ (cyl.allRadials (out.pray c idx)).verts := by
  obtain ⟨j, j', hjj, hj', hleg, -⟩ := out.leg_spec c idx
  rw [hleg, Path.mem_subpath_verts_iff (Nat.zero_le _) (by wr_omega)] at hv
  obtain ⟨q, -, -, hq, rfl⟩ := hv
  exact List.getElem_mem _

/-- **A leg meets the image of its child radial path only at its last vertex.** -/
theorem leg_meet (c : Fin 2) (idx : Fin x) {v : ℕ} (hv : v ∈ (out.legs c idx).verts)
    (hv' : v ∈ (((out.cylc c).allRadials idx).embed (out.emb c).vEmb (out.emb c).eEmb).verts) :
    v = (out.emb c).vEmb (out.cfirst c idx) := by
  obtain ⟨j, j', hjj, hj', hleg, hemb⟩ := out.leg_spec c idx
  rw [← out.leg_last c idx, hleg, Path.subpath_last (Nat.zero_le _) (by wr_omega)]
  rw [hleg, Path.mem_subpath_verts_iff (Nat.zero_le _) (by wr_omega)] at hv
  rw [hemb, Path.mem_subpath_verts_iff (by wr_omega) hj'] at hv'
  obtain ⟨q, -, hq1, hq, rfl⟩ := hv
  obtain ⟨q', hq'1, -, hq', he⟩ := hv'
  have := (List.Nodup.getElem_inj_iff (out.pray_path c idx).2.1).mp he
  have hqj : q = j := by wr_omega
  subst hqj
  rfl

/-! ## The lift of a set of child vertices -/

/-- The prefix of child radial path `idx` through its first contact with the last child cycle. -/
def cpre (c : Fin 2) (idx : Fin x) : Path :=
  firstContactPrefix ((out.cylc c).allRadials idx) ((out.cylc c).C (lastIdx hx))

theorem cpre_sub (c : Fin 2) (idx : Fin x) {v : ℕ} (hv : v ∈ (out.cpre c idx).verts) :
    v ∈ ((out.cylc c).allRadials idx).verts :=
  List.mem_of_mem_take hv

/-- **The supported region of child `c`**: the closed inner graph of its last
cycle, and the radial prefixes through their first contact with that cycle. -/
def suppV (c : Fin 2) : Set ℕ :=
  {w | w ∈ ((out.cylc c).closedInnerAt (lastIdx hx)).verts} ∪
    {w | ∃ idx, w ∈ (out.cpre c idx).verts}

theorem closedInner_lt (c : Fin 2) {w : ℕ}
    (hw : w ∈ ((out.cylc c).closedInnerAt (lastIdx hx)).verts) : w < (out.Sc c).graph.n := by
  rcases hw with hw | hw
  · have hΓ := (out.cylc c).T.fullTrace_isCycle (out.cylc c).hR
      ((out.cylc c).hN.grounded (lastIdx hx)) ((out.cylc c).hN.avoids_center (lastIdx hx))
    exact ((out.cylc c).T.inner_outer_partition (out.cylc c).hR (out.cylc c).hCyl
      (out.cylc c).arcChoice hΓ ((out.cylc c).hN.separates (lastIdx hx))).1.1 w hw
  · exact ((out.cylc c).hN.grounded (lastIdx hx)).1.2.2.2.2.1 w hw

theorem suppV_lt (c : Fin 2) {w : ℕ} (hw : w ∈ out.suppV c) : w < (out.Sc c).graph.n := by
  rcases hw with hw | ⟨idx, hw⟩
  · exact out.closedInner_lt c hw
  · exact (out.crad_path c idx).2.2.2.1 w (out.cpre_sub c idx hw)

/-- **The lift of a set `A` of child vertices**: the image of its supported part, and the legs of
the child radial paths whose ends lie in `A`. -/
def liftV (c : Fin 2) (A : Set ℕ) : Set ℕ :=
  (out.emb c).vEmb '' (A ∩ out.suppV c) ∪
    {v | ∃ idx, out.cfirst c idx ∈ A ∧ v ∈ (out.legs c idx).verts}

/-- **The child and its continuations**: the vertices of its hole and its legs. -/
def contV (c : Fin 2) : Set ℕ := out.V c ∪ {v | ∃ idx, v ∈ (out.legs c idx).verts}

theorem liftV_mono (c : Fin 2) {A A' : Set ℕ} (h : A ⊆ A') : out.liftV c A ⊆ out.liftV c A' := by
  rintro v (⟨w, ⟨hwA, hws⟩, rfl⟩ | ⟨idx, hA, hv⟩)
  · exact Or.inl ⟨w, ⟨h hwA, hws⟩, rfl⟩
  · exact Or.inr ⟨idx, h hA, hv⟩

theorem liftV_sub_contV (c : Fin 2) (A : Set ℕ) : out.liftV c A ⊆ out.contV c := by
  rintro v (⟨w, ⟨-, hws⟩, rfl⟩ | ⟨idx, -, hv⟩)
  · exact Or.inl (((out.emb c).hv_img _).mpr ⟨w, out.suppV_lt c hws, rfl⟩)
  · exact Or.inr ⟨idx, hv⟩

/-- A single vertex as a subgraph. -/
def ptSub (a : ℕ) : Subgraph := ⟨{w | w = a}, ∅⟩

/-- A radial prefix as a subgraph. -/
def preSub (c : Fin 2) (idx : Fin x) : Subgraph := (out.cpre c idx).toSubgraph

theorem ptSub_sub {G : Graph} {a : ℕ} (ha : a < G.n) : (ptSub a).IsSubgraphOf G :=
  ⟨fun v hv => by rw [show v = a from hv]; exact ha, fun _ he => absurd he (Set.notMem_empty _)⟩

theorem ptSub_supp (c : Fin 2) {a : ℕ}
    (ha : a ∈ ((out.cylc c).closedInnerAt (lastIdx hx)).verts) :
    SubgraphSupportedAt (ptSub a) (out.cylc c).allRadials ∅
      ((out.cylc c).closedInnerAt (lastIdx hx)) ((out.cylc c).C (lastIdx hx)) :=
  ⟨fun v hv => Or.inl (by rw [show v = a from hv]; exact ha),
    fun _ he => absurd he (Set.notMem_empty _), fun k hk => by simp at hk⟩

theorem preSub_sub (c : Fin 2) (idx : Fin x) :
    (out.preSub c idx).IsSubgraphOf (out.Sc c).graph := by
  have hP := out.crad_path c idx
  refine ⟨fun v hv => hP.2.2.2.1 v (out.cpre_sub c idx hv), fun e he => ?_⟩
  change e ∈ List.take _ _ at he
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp he
  have hj1 : j < ((out.cylc c).allRadials idx).edges.length := by wr_omega
  obtain ⟨hlt, -, hJ⟩ := hP.2.2.2.2 ⟨j, hj1⟩
  have hlen := hP.2.2.1
  have hm1 : ((out.cylc c).allRadials idx).verts.getD j 0 ∈ (out.preSub c idx).verts := by
    change _ ∈ List.take _ _
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.mem_take_iff_getElem.mpr ⟨j, by wr_omega, rfl⟩
  have hm2 : ((out.cylc c).allRadials idx).verts.getD (j + 1) 0 ∈ (out.preSub c idx).verts := by
    change _ ∈ List.take _ _
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.mem_take_iff_getElem.mpr ⟨j + 1, by wr_omega, rfl⟩
  refine ⟨hlt, ?_⟩
  rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ hm1, h2 ▸ hm2⟩
  · exact ⟨h1 ▸ hm2, h2 ▸ hm1⟩

theorem preSub_supp (c : Fin 2) (idx : Fin x) :
    SubgraphSupportedAt (out.preSub c idx) (out.cylc c).allRadials {idx}
      ((out.cylc c).closedInnerAt (lastIdx hx)) ((out.cylc c).C (lastIdx hx)) := by
  refine ⟨fun v hv => Or.inr ⟨idx, Finset.mem_singleton_self _, hv⟩,
    fun e he => Or.inr ⟨idx, Finset.mem_singleton_self _, he⟩, fun k hk => ?_⟩
  rw [Finset.mem_singleton] at hk
  subst hk
  exact ⟨fun v hv => hv, fun e he => he⟩

theorem cpre_disj (c : Fin 2) {idx idx' : Fin x} (h : idx ≠ idx') :
    Disjoint (out.preSub c idx).verts (out.preSub c idx').verts := by
  rw [Set.disjoint_left]
  intro v hv hv'
  exact Set.disjoint_left.mp ((out.cylc c).allRadials_disj idx idx' h)
    (out.cpre_sub c idx hv) (out.cpre_sub c idx' hv')

/-- Distinct legs of one child are disjoint, by the joint extension of their prefixes. -/
theorem leg_leg_disj (c : Fin 2) {idx idx' : Fin x} (h : idx ≠ idx') {v : ℕ}
    (hv : v ∈ (out.legs c idx).verts) (hv' : v ∈ (out.legs c idx').verts) : False := by
  have hd := out.extend_disjoint c c (out.preSub c idx) (out.preSub c idx') {idx} {idx'}
    (out.preSub_sub c idx) (out.preSub_sub c idx') (out.preSub_supp c idx)
    (out.preSub_supp c idx') (fun _ => out.cpre_disj c h)
  exact Set.disjoint_left.mp hd (Or.inr ⟨idx, Finset.mem_singleton_self _, hv⟩)
    (Or.inr ⟨idx', Finset.mem_singleton_self _, hv'⟩)

/-- **A leg misses the image of a supported child vertex other than the end of its radial path.** -/
theorem img_not_leg (c : Fin 2) {a : ℕ} (ha : a ∈ out.suppV c) (idx : Fin x)
    (hne : a ≠ out.cfirst c idx) : (out.emb c).vEmb a ∉ (out.legs c idx).verts := by
  intro hv
  by_cases hp : a ∈ (out.cpre c idx).verts
  · have hm : (out.emb c).vEmb a ∈
        (((out.cylc c).allRadials idx).embed (out.emb c).vEmb (out.emb c).eEmb).verts :=
      List.mem_map_of_mem (out.cpre_sub c idx hp)
    have := out.leg_meet c idx hv hm
    exact hne ((out.emb c).hv_inj (out.suppV_lt c ha) (out.cfirst_lt c idx) this)
  · rcases ha with ha | ⟨idx', ha⟩
    · have hd := out.extend_disjoint c c (ptSub a) (out.preSub c idx) ∅ {idx}
        (ptSub_sub (out.closedInner_lt c ha)) (out.preSub_sub c idx) (out.ptSub_supp c ha)
        (out.preSub_supp c idx) (fun _ => by
          rw [Set.disjoint_left]
          intro w hw hw'
          rw [show w = a from hw] at hw'
          exact hp hw')
      exact Set.disjoint_left.mp hd (Or.inl ⟨a, rfl, rfl⟩)
        (Or.inr ⟨idx, Finset.mem_singleton_self _, hv⟩)
    · have hii : idx' ≠ idx := fun e => hp (e ▸ ha)
      have hd := out.extend_disjoint c c (out.preSub c idx') (out.preSub c idx) {idx'} {idx}
        (out.preSub_sub c idx') (out.preSub_sub c idx) (out.preSub_supp c idx')
        (out.preSub_supp c idx) (fun _ => out.cpre_disj c hii)
      exact Set.disjoint_left.mp hd (Or.inl ⟨a, ha, rfl⟩)
        (Or.inr ⟨idx, Finset.mem_singleton_self _, hv⟩)

/-- **Lifts of disjoint sets are disjoint** ("preserving disjointness"). -/
theorem liftV_disj (c : Fin 2) {A A' : Set ℕ} (h : Disjoint A A') :
    Disjoint (out.liftV c A) (out.liftV c A') := by
  rw [Set.disjoint_left]
  rintro v (⟨a, ⟨haA, has⟩, rfl⟩ | ⟨k, hkA, hv⟩) (⟨a', ⟨haA', has'⟩, he⟩ | ⟨k', hkA', hv'⟩)
  · have := (out.emb c).hv_inj (out.suppV_lt c has') (out.suppV_lt c has) he
    subst this
    exact Set.disjoint_left.mp h haA haA'
  · exact out.img_not_leg c has k' (fun e => Set.disjoint_left.mp h haA (e ▸ hkA')) hv'
  · exact out.img_not_leg c has' k (fun e => Set.disjoint_left.mp h (e ▸ hkA) haA') (he ▸ hv)
  · by_cases hkk : k = k'
    · subst hkk
      exact Set.disjoint_left.mp h hkA hkA'
    · exact out.leg_leg_disj c hkk hv hv'

end Lemma108Out

end

end MinorDecomp

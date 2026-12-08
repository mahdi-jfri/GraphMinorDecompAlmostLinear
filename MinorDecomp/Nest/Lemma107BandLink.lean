module

public import MinorDecomp.Nest.Lemma107BandPaths
import MinorDecomp.Wram.FastArithHook

/-!
# The extended child linkages

`BandChildren.extend_paths`: child linkages of all openings, each supported at
its last child cycle, extended by the legs of their radial paths, form one linkage of `S` on the
radial paths `P` that agrees with its radial paths on `O(C_{g+3n+3})`, and it misses the middle
paths (`ext_paths`).

The paths of the flattened list are indexed by the tagged members `(o, f, x)` of the lists
`zip (F o) (pairs' o)` (`tagged`). One extended path is handled by `ext_path`. Two different
members give disjoint paths. In one opening their child paths are disjoint and their pairs share
no radial path, and a leg meets the image of a supported child path only at the society vertex of
its child radial path, which is an end of that path. Across openings the vortex cells are disjoint,
the legs of one opening miss the vortex cell of the other, and the gap radial paths are different
(`gap_ne`).
-/

namespace MinorDecomp

public section

/-! ## Lists -/

/-- The members of a family of lists, tagged by their index. -/
@[expose] def tagged {N : ℕ} {α : Type*} (Z : Fin N → List α) : List (Fin N × α) :=
  (List.ofFn fun o => (Z o).map (Prod.mk o)).flatten

theorem mem_tagged {N : ℕ} {α : Type*} {Z : Fin N → List α} {t : Fin N × α} :
    t ∈ tagged Z ↔ t.2 ∈ Z t.1 := by
  unfold tagged
  constructor
  · intro h
    obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp h
    obtain ⟨o, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact ha
  · intro h
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨t.1, rfl⟩, List.mem_map.mpr ⟨t.2, h, rfl⟩⟩

theorem flatten_ofFn_map {N : ℕ} {α β : Type*} (Z : Fin N → List α) (Φ : Fin N → α → β) :
    (List.ofFn fun o => (Z o).map (Φ o)).flatten = (tagged Z).map (fun t => Φ t.1 t.2) := by
  unfold tagged
  rw [List.map_flatten, List.map_ofFn]
  congr 1
  congr 1
  funext o
  simp [Function.comp_def, List.map_map]

theorem tagged_nodup {N : ℕ} {α : Type*} {Z : Fin N → List α} (h : ∀ o, (Z o).Nodup) :
    (tagged Z).Nodup := by
  unfold tagged
  rw [List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨o, rfl⟩ := List.mem_ofFn.mp hl
    exact List.Nodup.map (fun a b hab => (Prod.mk.inj hab).2) (h o)
  · rw [List.pairwise_ofFn]
    intro i j hij t h1 h2
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨b, _, hb⟩ := List.mem_map.mp h2
    exact (ne_of_lt hij) (congrArg Prod.fst hb).symm

theorem mem_zip_idx {α β : Type*} {l₁ : List α} {l₂ : List β} {z : α × β}
    (hz : z ∈ l₁.zip l₂) :
    ∃ i, ∃ h₁ : i < l₁.length, ∃ h₂ : i < l₂.length, l₁[i] = z.1 ∧ l₂[i] = z.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  rw [List.length_zip] at hi
  exact ⟨i, by wr_omega, by wr_omega, by simp, by simp⟩

theorem pairs_pairwise {l : List (ℕ × ℕ)} (h : (l.flatMap fun p => [p.1, p.2]).Nodup) :
    l.Pairwise fun a b => List.Disjoint [a.1, a.2] [b.1, b.2] :=
  (List.nodup_flatMap.mp h).2

theorem pairs_nodup {l : List (ℕ × ℕ)} (h : (l.flatMap fun p => [p.1, p.2]).Nodup) :
    l.Nodup :=
  (pairs_pairwise h).imp fun {a b} hd hab => by
    subst hab
    exact hd (a := a.1) (by simp) (by simp)

theorem exists_of_mem_selectedRays {N : ℕ} {Q : Fin N → Path} {pairs : List (ℕ × ℕ)}
    {ρ : Path} (h : ρ ∈ selectedRays Q pairs) : ∃ k, Q k = ρ := by
  unfold selectedRays at h
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
  split_ifs at hx with hlt
  · rcases List.mem_pair.mp hx with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · simp at hx

theorem mem_selectedRays_of {N : ℕ} {Q : Fin N → Path} {pairs : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hx : x ∈ pairs) (h1 : x.1 < N) (h2 : x.2 < N) :
    Q ⟨x.1, h1⟩ ∈ selectedRays Q pairs ∧ Q ⟨x.2, h2⟩ ∈ selectedRays Q pairs := by
  unfold selectedRays
  refine ⟨List.mem_flatMap.mpr ⟨x, hx, ?_⟩, List.mem_flatMap.mpr ⟨x, hx, ?_⟩⟩
  · rw [dif_pos ⟨h1, h2⟩]
    simp
  · rw [dif_pos ⟨h1, h2⟩]
    simp

theorem selectedRays_cases {N : ℕ} {Q : Fin N → Path} {pairs : List (ℕ × ℕ)} {ρ : Path}
    (h : ρ ∈ selectedRays Q pairs) :
    ∃ x ∈ pairs, ∃ h : x.1 < N ∧ x.2 < N, ρ = Q ⟨x.1, h.1⟩ ∨ ρ = Q ⟨x.2, h.2⟩ := by
  unfold selectedRays at h
  obtain ⟨x, hx, hρ⟩ := List.mem_flatMap.mp h
  split_ifs at hρ with hlt
  · exact ⟨x, hx, hlt, List.mem_pair.mp hρ⟩
  · simp at hρ

theorem gapIndex_of_lt {N K : ℕ} (g : Fin N → Fin K) {k : ℕ} (h : k < N) :
    gapIndex g k = (g ⟨k, h⟩).1 := by
  unfold gapIndex
  rw [dif_pos h]

theorem path_first_mem {Q : Path} (hne : Q.verts ≠ []) : Q.first ∈ Q.verts := by
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  unfold Path.first
  rw [hx]
  simp

theorem path_last_mem {Q : Path} (hne : Q.verts ≠ []) : Q.last ∈ Q.verts := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  exact List.getLast_mem hne

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

section Link

variable {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P) {m q : ℕ} (hmq : m + q = 3 * n)
  {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side)
include hP hA

omit hA in
/-- What a member `(f, x)` of `zip (F o) (pairs' o)` gives to `ext_path`. -/
theorem zip_member (hq : 0 < q) {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o)
    {pairs' : List (ℕ × ℕ)} {F : List Path}
    (hF : IsPartialMatching (nG o) pairs' ∧
      RealizesMatching ch.S_c.graph
        (List.ofFn fun k => (d.childRay (hP := hP) (hmq := hmq) ch k).first) pairs' F ∧
      (∀ j < pairs'.length, ∀ v ∈ (F.getD j ⟨[], []⟩).inner, v ∉ ch.S_c.sites) ∧
      IsSupportedAt F (selectedRays (d.childRay (hP := hP) (hmq := hmq) ch) pairs')
        (ch.T_c.ringClosedInner ch.hR_c ch.arcChoice_c ch.hN_c ⟨q - 1, by wr_omega⟩)
        (ch.C_c ⟨q - 1, by wr_omega⟩))
    {f : Path} {x : ℕ × ℕ} (hz : (f, x) ∈ F.zip pairs') :
    ∃ hx1 : x.1 < nG o, ∃ hx2 : x.2 < nG o, x.1 ≠ x.2 ∧
      f.IsPathIn ch.S_c.graph {u | u < ch.S_c.graph.n} {e | e < ch.S_c.graph.m} ∧
      f.first = (d.childRay (hP := hP) (hmq := hmq) ch ⟨x.1, hx1⟩).first ∧
      f.last = (d.childRay (hP := hP) (hmq := hmq) ch ⟨x.2, hx2⟩).first ∧
      (∀ u ∈ f.verts, d.SuppV hP hmq hq ch u) ∧ (∀ e ∈ f.edges, d.SuppE hP hmq hq ch e) := by
  obtain ⟨i, hi1, hi2, hfi, hxi⟩ := mem_zip_idx hz
  change F[i] = f at hfi
  change pairs'[i] = x at hxi
  obtain ⟨hPM, hRM, _, hSup⟩ := hF
  have hxmem : x ∈ pairs' := hxi ▸ List.getElem_mem hi2
  have hfmem : f ∈ F := hfi ▸ List.getElem_mem hi1
  obtain ⟨hx1, hx2, hx12⟩ := hPM.1 x hxmem
  obtain ⟨hpath, hfirst, hlast, _⟩ := hRM.2.1 i hi2
  have hgetD : F.getD i ⟨[], []⟩ = f := by
    rw [List.getD_eq_getElem _ _ hi1]
    exact hfi
  rw [hgetD] at hpath hfirst hlast
  simp only [hxi] at hfirst hlast
  refine ⟨hx1, hx2, hx12, hpath, ?_, ?_, ?_, ?_⟩
  · rw [hfirst, List.getD_eq_getElem _ _ (by simp; exact hx1), List.getElem_ofFn]
  · rw [hlast, List.getD_eq_getElem _ _ (by simp; exact hx2), List.getElem_ofFn]
  · intro u hu
    rcases hSup.1 u ⟨f, hfmem, hu⟩ with h | ⟨R', hR', huR⟩
    · exact Or.inl h
    · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hR'
      obtain ⟨k, rfl⟩ := exists_of_mem_selectedRays hρ
      exact Or.inr ⟨k, mem_of_mem_firstContactPrefix huR⟩
  · intro e he
    rcases hSup.2.1 e ⟨f, hfmem, he⟩ with h | ⟨R', hR', heR⟩
    · exact Or.inl h
    · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hR'
      obtain ⟨k, rfl⟩ := exists_of_mem_selectedRays hρ
      exact Or.inr ⟨k, mem_of_mem_firstContactPrefix_edges heR⟩

/-- **The extended child linkages** (`BandChildren.extend_paths`). -/
theorem ext_paths (hCyl : R.IsCylindrical) (hgap : ∀ o, StrictMono (gap o)) (hq : 0 < q)
    (ch : (o : Fin κ.openings) → d.ChildOf hmq Z₂ side o)
    (pairs' : Fin κ.openings → List (ℕ × ℕ)) (F : Fin κ.openings → List Path)
    (hF : ∀ o, IsPartialMatching (nG o) (pairs' o) ∧
      RealizesMatching (ch o).S_c.graph
        (List.ofFn fun k => (d.childRay (hP := hP) (hmq := hmq) (ch o) k).first) (pairs' o)
        (F o) ∧
      (∀ j < (pairs' o).length, ∀ v ∈ ((F o).getD j ⟨[], []⟩).inner, v ∉ (ch o).S_c.sites) ∧
      IsSupportedAt (F o) (selectedRays (d.childRay (hP := hP) (hmq := hmq) (ch o)) (pairs' o))
        ((ch o).T_c.ringClosedInner (ch o).hR_c (ch o).arcChoice_c (ch o).hN_c
          ⟨q - 1, by wr_omega⟩) ((ch o).C_c ⟨q - 1, by wr_omega⟩)) :
    IsRayLinkage S P
        (List.ofFn fun o => (pairs' o).map fun x =>
          (gapIndex (gap o) x.1, gapIndex (gap o) x.2)).flatten
        (List.ofFn fun o => List.zipWith
          (legExtend (legAt (d.legOf o)) (ch o).emb.vEmb (ch o).emb.eEmb) (F o)
            (pairs' o)).flatten
        (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩) ∧
      ∀ f ∈ (List.ofFn fun o => List.zipWith
          (legExtend (legAt (d.legOf o)) (ch o).emb.vEmb (ch o).emb.eEmb) (F o)
            (pairs' o)).flatten,
        ∀ φ t, Disjoint {v | v ∈ f.verts} {v | v ∈ (letterPath L r φ.1 (d.sel φ t).1).verts} := by
  have hm : m ≤ 3 * n := by wr_omega
  let Z : Fin κ.openings → List (Path × (ℕ × ℕ)) := fun o => (F o).zip (pairs' o)
  have hsnd : ∀ o, (Z o).map Prod.snd = pairs' o := fun o =>
    List.map_snd_zip (by rw [(hF o).2.1.1])
  have eP : (List.ofFn fun o => (pairs' o).map fun x =>
      (gapIndex (gap o) x.1, gapIndex (gap o) x.2)).flatten =
      (tagged Z).map (fun t => (gapIndex (gap t.1) t.2.2.1, gapIndex (gap t.1) t.2.2.2)) := by
    refine Eq.trans ?_
      (flatten_ofFn_map Z (fun o z => (gapIndex (gap o) z.2.1, gapIndex (gap o) z.2.2)))
    congr 1
    congr 1
    funext o
    conv_lhs => rw [← hsnd o]
    rw [List.map_map]
    rfl
  have eL : (List.ofFn fun o => List.zipWith
      (legExtend (legAt (d.legOf o)) (ch o).emb.vEmb (ch o).emb.eEmb) (F o) (pairs' o)).flatten =
      (tagged Z).map (fun t => legExtend (legAt (d.legOf t.1)) (ch t.1).emb.vEmb
        (ch t.1).emb.eEmb t.2.1 t.2.2) := by
    refine Eq.trans ?_ (flatten_ofFn_map Z (fun o z => legExtend (legAt (d.legOf o))
      (ch o).emb.vEmb (ch o).emb.eEmb z.1 z.2))
    congr 1
    congr 1
    funext o
    rw [← List.map_uncurry_zip_eq_zipWith]
    rfl
  rw [eP, eL]
  have hnodup : (tagged Z).Nodup := tagged_nodup fun o =>
    List.Nodup.of_map Prod.snd (by rw [hsnd o]; exact pairs_nodup (hF o).1.2)
  have hmem := fun (o : Fin κ.openings) (f : Path) (x : ℕ × ℕ) (hz : (f, x) ∈ Z o) =>
    d.zip_member hP hmq hq (ch o) (hF o) hz
  -- two members of one opening
  have hsame : ∀ o (f₁ f₂ : Path) (x₁ x₂ : ℕ × ℕ), (f₁, x₁) ∈ Z o → (f₂, x₂) ∈ Z o →
      (f₁, x₁) ≠ (f₂, x₂) →
      Disjoint {v | v ∈ f₁.verts} {v | v ∈ f₂.verts} ∧ List.Disjoint [x₁.1, x₁.2] [x₂.1, x₂.2] := by
    intro o f₁ f₂ x₁ x₂ h₁ h₂ hne
    obtain ⟨i₁, a₁, b₁, hf₁, hx₁⟩ := mem_zip_idx h₁
    obtain ⟨i₂, a₂, b₂, hf₂, hx₂⟩ := mem_zip_idx h₂
    have hi : i₁ ≠ i₂ := by
      rintro rfl
      exact hne (Prod.ext (hf₁.symm.trans hf₂) (hx₁.symm.trans hx₂))
    refine ⟨?_, ?_⟩
    · have h := (hF o).2.1.2.2 i₁ b₁ i₂ b₂ hi
      rw [List.getD_eq_getElem _ _ a₁, List.getD_eq_getElem _ _ a₂, hf₁, hf₂] at h
      exact h
    · have hpw := pairs_pairwise (hF o).1.2
      rw [List.pairwise_iff_getElem] at hpw
      rcases lt_or_gt_of_ne hi with h | h
      · have h' := hpw i₁ i₂ b₁ b₂ h
        rw [hx₁, hx₂] at h'
        exact h'
      · have h' := hpw i₂ i₁ b₂ b₁ h
        rw [hx₁, hx₂] at h'
        exact h'.symm
  have hPg : ∀ (o : Fin κ.openings) (a : ℕ) (ha : a < nG o) (h : gapIndex (gap o) a < K),
      P ⟨gapIndex (gap o) a, h⟩ = P (gap o ⟨a, ha⟩) :=
    fun o a ha _ => congrArg P (Fin.ext (gapIndex_of_lt _ ha))
  -- two different members give disjoint paths
  have hdisjV : ∀ t₁ ∈ tagged Z, ∀ t₂ ∈ tagged Z, t₁ ≠ t₂ →
      Disjoint {v | v ∈ (legExtend (legAt (d.legOf t₁.1)) (ch t₁.1).emb.vEmb (ch t₁.1).emb.eEmb
          t₁.2.1 t₁.2.2).verts}
        {v | v ∈ (legExtend (legAt (d.legOf t₂.1)) (ch t₂.1).emb.vEmb (ch t₂.1).emb.eEmb
          t₂.2.1 t₂.2.2).verts} := by
    rintro ⟨o₁, f₁, x₁⟩ ht₁ ⟨o₂, f₂, x₂⟩ ht₂ hne
    obtain ⟨a1, a2, a12, ap, af, al, aV, aE⟩ := hmem o₁ f₁ x₁ (mem_tagged.mp ht₁)
    obtain ⟨b1, b2, b12, bp, bf, bl, bV, bE⟩ := hmem o₂ f₂ x₂ (mem_tagged.mp ht₂)
    have E₁ := d.ext_path hP hmq hA hCyl hgap hq (ch o₁) a1 a2 a12 ap af al aV aE
    have E₂ := d.ext_path hP hmq hA hCyl hgap hq (ch o₂) b1 b2 b12 bp bf bl bV bE
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    have c₁ := E₁.2.2.2.2.1 v hv₁
    have c₂ := E₂.2.2.2.2.1 v hv₂
    rcases eq_or_ne o₁ o₂ with rfl | hoo
    · have hz : (f₁, x₁) ≠ (f₂, x₂) := fun h => hne (by rw [h])
      obtain ⟨hf, hx⟩ := hsame o₁ f₁ f₂ x₁ x₂ (mem_tagged.mp ht₁) (mem_tagged.mp ht₂) hz
      have hlegs : ∀ (a b : Fin (nG o₁)), a.1 ∈ [x₁.1, x₁.2] → b.1 ∈ [x₂.1, x₂.2] →
          v ∈ (d.legOf o₁ a).verts → v ∈ (d.legOf o₁ b).verts → False := by
        intro a b ha hb hva hvb
        have hab : a ≠ b := fun h => hx ha (by rw [h]; exact hb)
        exact rays_disj hP ((hgap o₁).injective.ne hab) (d.leg_sub_ray o₁ a v hva)
          (d.leg_sub_ray o₁ b v hvb)
      have himg₁ : ∀ u ∈ f₂.verts, (ch o₁).emb.vEmb u = v →
          v ∈ (d.legOf o₁ ⟨x₁.1, a1⟩).verts ∨ v ∈ (d.legOf o₁ ⟨x₁.2, a2⟩).verts → False := by
        rintro u hu rfl (h | h)
        · have h' := d.supp_leg hP hmq hA hgap hq (ch o₁) (bV u hu) _ h
          rw [← af] at h'
          exact Set.disjoint_left.mp hf (h' ▸ path_first_mem ap.1) hu
        · have h' := d.supp_leg hP hmq hA hgap hq (ch o₁) (bV u hu) _ h
          rw [← al] at h'
          exact Set.disjoint_left.mp hf (h' ▸ path_last_mem ap.1) hu
      have himg₂ : ∀ u ∈ f₁.verts, (ch o₁).emb.vEmb u = v →
          v ∈ (d.legOf o₁ ⟨x₂.1, b1⟩).verts ∨ v ∈ (d.legOf o₁ ⟨x₂.2, b2⟩).verts → False := by
        rintro u hu rfl (h | h)
        · have h' := d.supp_leg hP hmq hA hgap hq (ch o₁) (aV u hu) _ h
          rw [← bf] at h'
          exact Set.disjoint_left.mp hf hu (h' ▸ path_first_mem bp.1)
        · have h' := d.supp_leg hP hmq hA hgap hq (ch o₁) (aV u hu) _ h
          rw [← bl] at h'
          exact Set.disjoint_left.mp hf hu (h' ▸ path_last_mem bp.1)
      rcases c₁ with h₁ | ⟨u₁, hu₁, rfl⟩ | h₁ <;> rcases c₂ with h₂ | ⟨u₂, hu₂, heq⟩ | h₂
      · exact hlegs _ _ (by simp) (by simp) h₁ h₂
      · exact himg₁ u₂ hu₂ heq (Or.inl h₁)
      · exact hlegs _ _ (by simp) (by simp) h₁ h₂
      · exact himg₂ u₁ hu₁ rfl (Or.inl h₂)
      · have h := (ch o₁).emb.hv_inj (bp.2.2.2.1 u₂ hu₂) (ap.2.2.2.1 u₁ hu₁) heq
        subst h
        exact Set.disjoint_left.mp hf hu₁ hu₂
      · exact himg₂ u₁ hu₁ rfl (Or.inr h₂)
      · exact hlegs _ _ (by simp) (by simp) h₁ h₂
      · exact himg₁ u₂ hu₂ heq (Or.inr h₁)
      · exact hlegs _ _ (by simp) (by simp) h₁ h₂
    · have hll : ∀ (a : Fin (nG o₁)) (b : Fin (nG o₂)), v ∈ (d.legOf o₁ a).verts →
          v ∈ (d.legOf o₂ b).verts → False := fun a b ha hb =>
        rays_disj hP (d.gap_ne hoo a b) (d.leg_sub_ray o₁ a v ha) (d.leg_sub_ray o₂ b v hb)
      have hi₁ : ∀ u ∈ f₁.verts, (ch o₁).emb.vEmb u ∈ d.holeV m Z₂ side o₁ := fun u hu =>
        d.img_hole hmq hA (ch o₁) (ap.2.2.2.1 u hu)
      have hi₂ : ∀ u ∈ f₂.verts, (ch o₂).emb.vEmb u ∈ d.holeV m Z₂ side o₂ := fun u hu =>
        d.img_hole hmq hA (ch o₂) (bp.2.2.2.1 u hu)
      rcases c₁ with h₁ | ⟨u₁, hu₁, rfl⟩ | h₁ <;> rcases c₂ with h₂ | ⟨u₂, hu₂, heq⟩ | h₂
      · exact hll _ _ h₁ h₂
      · exact d.leg_off_hole hP hm (Ne.symm hoo) _ _ h₁ (heq ▸ hi₂ u₂ hu₂)
      · exact hll _ _ h₁ h₂
      · exact d.leg_off_hole hP hm hoo _ _ h₂ (hi₁ u₁ hu₁)
      · exact d.holeV_disj hoo (hi₁ u₁ hu₁) (heq ▸ hi₂ u₂ hu₂)
      · exact d.leg_off_hole hP hm hoo _ _ h₂ (hi₁ u₁ hu₁)
      · exact hll _ _ h₁ h₂
      · exact d.leg_off_hole hP hm (Ne.symm hoo) _ _ h₁ (heq ▸ hi₂ u₂ hu₂)
      · exact hll _ _ h₁ h₂
  -- two different members give pairs with no common radial path
  have hdisjP : ∀ t₁ ∈ tagged Z, ∀ t₂ ∈ tagged Z, t₁ ≠ t₂ →
      List.Disjoint [gapIndex (gap t₁.1) t₁.2.2.1, gapIndex (gap t₁.1) t₁.2.2.2]
        [gapIndex (gap t₂.1) t₂.2.2.1, gapIndex (gap t₂.1) t₂.2.2.2] := by
    rintro ⟨o₁, f₁, x₁⟩ ht₁ ⟨o₂, f₂, x₂⟩ ht₂ hne
    obtain ⟨a1, a2, -⟩ := hmem o₁ f₁ x₁ (mem_tagged.mp ht₁)
    obtain ⟨b1, b2, -⟩ := hmem o₂ f₂ x₂ (mem_tagged.mp ht₂)
    dsimp only
    rw [gapIndex_of_lt _ a1, gapIndex_of_lt _ a2, gapIndex_of_lt _ b1, gapIndex_of_lt _ b2]
    intro w hw₁ hw₂
    rcases eq_or_ne o₁ o₂ with rfl | hoo
    · have hz : (f₁, x₁) ≠ (f₂, x₂) := fun h => hne (by rw [h])
      obtain ⟨-, hx⟩ := hsame o₁ f₁ f₂ x₁ x₂ (mem_tagged.mp ht₁) (mem_tagged.mp ht₂) hz
      have key : ∀ (a b : Fin (nG o₁)), a.1 ∈ [x₁.1, x₁.2] → b.1 ∈ [x₂.1, x₂.2] →
          (gap o₁ a).1 = (gap o₁ b).1 → False := by
        intro a b ha hb he
        have hab : a = b := (hgap o₁).injective (Fin.ext he)
        exact hx ha (by rw [hab]; exact hb)
      rcases List.mem_pair.mp hw₁ with rfl | rfl <;> rcases List.mem_pair.mp hw₂ with h | h
      · exact key _ _ (by simp) (by simp) h
      · exact key _ _ (by simp) (by simp) h
      · exact key _ _ (by simp) (by simp) h
      · exact key _ _ (by simp) (by simp) h
    · have key : ∀ (a : Fin (nG o₁)) (b : Fin (nG o₂)), (gap o₁ a).1 = (gap o₂ b).1 → False :=
        fun a b he => d.gap_ne hoo a b (Fin.ext he)
      rcases List.mem_pair.mp hw₁ with rfl | rfl <;> rcases List.mem_pair.mp hw₂ with h | h
      · exact key _ _ h
      · exact key _ _ h
      · exact key _ _ h
      · exact key _ _ h
  refine ⟨⟨⟨?_, ?_⟩, ⟨by simp, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro pr hpr
    obtain ⟨⟨o, f, x⟩, ht, rfl⟩ := List.mem_map.mp hpr
    obtain ⟨hx1, hx2, hx12, -⟩ := hmem o f x (mem_tagged.mp ht)
    dsimp only
    rw [gapIndex_of_lt _ hx1, gapIndex_of_lt _ hx2]
    exact ⟨(gap o _).2, (gap o _).2,
      fun h => hx12 (congrArg Fin.val ((hgap o).injective (Fin.ext h)))⟩
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro pr hpr
      obtain ⟨⟨o, f, x⟩, ht, rfl⟩ := List.mem_map.mp hpr
      obtain ⟨hx1, hx2, hx12, -⟩ := hmem o f x (mem_tagged.mp ht)
      dsimp only
      rw [gapIndex_of_lt _ hx1, gapIndex_of_lt _ hx2]
      have hne : (gap o ⟨x.1, hx1⟩).1 ≠ (gap o ⟨x.2, hx2⟩).1 :=
        fun h => hx12 (congrArg Fin.val ((hgap o).injective (Fin.ext h)))
      simp [hne]
    · rw [List.pairwise_map]
      exact hnodup.pairwise_of_forall_ne fun t₁ h₁ t₂ h₂ hne => hdisjP t₁ h₁ t₂ h₂ hne
  · intro k hk
    have hk' : k < (tagged Z).length := by simpa using hk
    have ht := List.getElem_mem hk'
    dsimp only
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_map]
    generalize (tagged Z)[k] = t at ht ⊢
    obtain ⟨o, f, x⟩ := t
    obtain ⟨hx1, hx2, hx12, hp, hff, hfl, hsV, hsE⟩ := hmem o f x (mem_tagged.mp ht)
    have E := d.ext_path hP hmq hA hCyl hgap hq (ch o) hx1 hx2 hx12 hp hff hfl hsV hsE
    dsimp only
    rw [gapIndex_of_lt _ hx1, gapIndex_of_lt _ hx2]
    refine ⟨E.1, ?_, ?_, ?_⟩
    · rw [E.2.1, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    · rw [E.2.2.1, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    · intro w hw hwX
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hwX
      exact E.2.2.2.1 w hw (hi ▸ (hP.1 i).1.2.1)
  · intro k₁ hk₁ k₂ hk₂ hne
    have h₁ : k₁ < (tagged Z).length := by simpa using hk₁
    have h₂ : k₂ < (tagged Z).length := by simpa using hk₂
    rw [List.getD_eq_getElem _ _ (by simpa using hk₁),
      List.getD_eq_getElem _ _ (by simpa using hk₂), List.getElem_map, List.getElem_map]
    exact hdisjV _ (List.getElem_mem h₁) _ (List.getElem_mem h₂)
      (fun h => hne ((List.Nodup.getElem_inj_iff hnodup).mp h))
  · intro k hk w hw
    have hk' : k < (tagged Z).length := by simpa using hk
    have ht := List.getElem_mem hk'
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map] at hw
    generalize (tagged Z)[k] = t at ht hw
    obtain ⟨o, f, x⟩ := t
    obtain ⟨hx1, hx2, hx12, hp, hff, hfl, hsV, hsE⟩ := hmem o f x (mem_tagged.mp ht)
    exact (d.ext_path hP hmq hA hCyl hgap hq (ch o) hx1 hx2 hx12 hp hff hfl hsV hsE).2.2.2.1 w hw
  · ext v
    constructor
    · rintro ⟨⟨g, hg, hvg⟩, hvO⟩
      obtain ⟨⟨o, f, x⟩, ht, rfl⟩ := List.mem_map.mp hg
      obtain ⟨hx1, hx2, hx12, hp, hff, hfl, hsV, hsE⟩ := hmem o f x (mem_tagged.mp ht)
      have E := d.ext_path hP hmq hA hCyl hgap hq (ch o) hx1 hx2 hx12 hp hff hfl hsV hsE
      have h1 : gapIndex (gap o) x.1 < K := by rw [gapIndex_of_lt _ hx1]; exact (gap o _).2
      have h2 : gapIndex (gap o) x.2 < K := by rw [gapIndex_of_lt _ hx2]; exact (gap o _).2
      have hsel := mem_selectedRays_of (Q := P)
        (List.mem_map_of_mem (f := fun t : Fin κ.openings × Path × (ℕ × ℕ) =>
          (gapIndex (gap t.1) t.2.2.1, gapIndex (gap t.1) t.2.2.2)) ht) h1 h2
      refine ⟨?_, hvO⟩
      rcases (E.2.2.2.2.2.1 v hvO).mp hvg with h | h
      · exact ⟨_, hsel.1, by rw [hPg o x.1 hx1]; exact h⟩
      · exact ⟨_, hsel.2, by rw [hPg o x.2 hx2]; exact h⟩
    · rintro ⟨⟨ρ, hρ, hvρ⟩, hvO⟩
      obtain ⟨pr, hpr, hlt, hρeq⟩ := selectedRays_cases hρ
      obtain ⟨⟨o, f, x⟩, ht, rfl⟩ := List.mem_map.mp hpr
      obtain ⟨hx1, hx2, hx12, hp, hff, hfl, hsV, hsE⟩ := hmem o f x (mem_tagged.mp ht)
      have E := d.ext_path hP hmq hA hCyl hgap hq (ch o) hx1 hx2 hx12 hp hff hfl hsV hsE
      refine ⟨⟨_, List.mem_map_of_mem ht, (E.2.2.2.2.2.1 v hvO).mpr ?_⟩, hvO⟩
      rcases hρeq with rfl | rfl
      · left
        rw [← hPg o x.1 hx1 hlt.1]
        exact hvρ
      · right
        rw [← hPg o x.2 hx2 hlt.2]
        exact hvρ
  · ext e
    constructor
    · rintro ⟨⟨g, hg, heg⟩, heO⟩
      obtain ⟨⟨o, f, x⟩, ht, rfl⟩ := List.mem_map.mp hg
      obtain ⟨hx1, hx2, hx12, hp, hff, hfl, hsV, hsE⟩ := hmem o f x (mem_tagged.mp ht)
      have E := d.ext_path hP hmq hA hCyl hgap hq (ch o) hx1 hx2 hx12 hp hff hfl hsV hsE
      have h1 : gapIndex (gap o) x.1 < K := by rw [gapIndex_of_lt _ hx1]; exact (gap o _).2
      have h2 : gapIndex (gap o) x.2 < K := by rw [gapIndex_of_lt _ hx2]; exact (gap o _).2
      have hsel := mem_selectedRays_of (Q := P)
        (List.mem_map_of_mem (f := fun t : Fin κ.openings × Path × (ℕ × ℕ) =>
          (gapIndex (gap t.1) t.2.2.1, gapIndex (gap t.1) t.2.2.2)) ht) h1 h2
      refine ⟨?_, heO⟩
      rcases (E.2.2.2.2.2.2.1 e heO).mp heg with h | h
      · exact ⟨_, hsel.1, by rw [hPg o x.1 hx1]; exact h⟩
      · exact ⟨_, hsel.2, by rw [hPg o x.2 hx2]; exact h⟩
    · rintro ⟨⟨ρ, hρ, heρ⟩, heO⟩
      obtain ⟨pr, hpr, hlt, hρeq⟩ := selectedRays_cases hρ
      obtain ⟨⟨o, f, x⟩, ht, rfl⟩ := List.mem_map.mp hpr
      obtain ⟨hx1, hx2, hx12, hp, hff, hfl, hsV, hsE⟩ := hmem o f x (mem_tagged.mp ht)
      have E := d.ext_path hP hmq hA hCyl hgap hq (ch o) hx1 hx2 hx12 hp hff hfl hsV hsE
      refine ⟨⟨_, List.mem_map_of_mem ht, (E.2.2.2.2.2.2.1 e heO).mpr ?_⟩, heO⟩
      rcases hρeq with rfl | rfl
      · left
        rw [← hPg o x.1 hx1 hlt.1]
        exact heρ
      · right
        rw [← hPg o x.2 hx2 hlt.2]
        exact heρ
  · intro g hg φ τ
    obtain ⟨⟨o, f, x⟩, ht, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hx1, hx2, hx12, hp, hff, hfl, hsV, hsE⟩ := hmem o f x (mem_tagged.mp ht)
    have E := d.ext_path hP hmq hA hCyl hgap hq (ch o) hx1 hx2 hx12 hp hff hfl hsV hsE
    exact Set.disjoint_left.mpr fun v hv hr => E.2.2.2.2.2.2.2 φ τ v hv hr

end Link

end BandSphereData

end

end MinorDecomp

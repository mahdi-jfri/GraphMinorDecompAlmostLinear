module

public import MinorDecomp.Nest.Lemma107BandExt
import MinorDecomp.Wram.FastArithHook

/-!
# Extending child linkages by legs

A child path `f` between the society vertices of child radial paths `x.1` and `x.2`, supported at
the last child cycle, is extended to `S` by the legs of these two radial paths (`legExtend`). This
file proves what `BandChildren.extend_paths` needs of one extended path (`ext_path`): it is a path
of `S` between the society ends of the two gap radial paths, it meets the society only at its ends,
it lies on the two legs and on the image of `f`, it agrees with its two radial paths on the outer
graph `O(C_{g+3n+3})`, and it misses the middle paths.
-/

namespace MinorDecomp

public section

/-- **A child path between two child radial paths, extended by their legs**. The
hypothesis is that a vertex of `P` whose image is on a leg is the first vertex of the child radial
path of that leg. The result is a path of `S` with no society vertex inside, made of the two legs
and the image of `P`. -/
theorem extTwoEnds {S S_c : Society} {V_c E_c : Set ℕ} {Ω_c : List ℕ}
    (emb : SocietyEmbed S_c S.graph V_c E_c Ω_c)
    {k : ℕ} (rad_c P_leg : Fin k → Path)
    (hleg_path : ∀ j, (P_leg j).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hleg_disj : ∀ a b : Fin k, a ≠ b →
      Disjoint {v | v ∈ (P_leg a).verts} {v | v ∈ (P_leg b).verts})
    (hleg_last : ∀ j, (P_leg j).last = emb.vEmb (rad_c j).first)
    (hleg_sites : ∀ j, ∀ v ∈ (P_leg j).verts, v ∈ S.sites → v = (P_leg j).first)
    (hVc_miss_sites : ∀ u < S_c.graph.n, emb.vEmb u ∉ S.sites)
    {P : Path} (hP : P.IsPathIn S_c.graph {u | u < S_c.graph.n} {e | e < S_c.graph.m})
    (hP_miss : ∀ u ∈ P.verts, ∀ j, emb.vEmb u ∈ (P_leg j).verts → u = (rad_c j).first)
    {j₁ j₂ : Fin k} (hj12 : j₁ ≠ j₂)
    (hP_first : P.first = (rad_c j₁).first) (hP_last : P.last = (rad_c j₂).first) :
    let P' : Path := ((P_leg j₁).append (emb.pushPath P)).append (P_leg j₂).reverse
    P'.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    P'.first = (P_leg j₁).first ∧
    P'.last = (P_leg j₂).first ∧
    (∀ v ∈ P'.inner, v ∉ S.sites) ∧
    (∀ v, v ∈ P'.verts ↔ v ∈ (P_leg j₁).verts ∨ v ∈ (emb.pushPath P).verts ∨ v ∈ (P_leg j₂).verts) ∧
    (∀ e, e ∈ P'.edges ↔
      e ∈ (P_leg j₁).edges ∨ e ∈ (emb.pushPath P).edges ∨ e ∈ (P_leg j₂).edges) := by
  intro P'
  have hpush := emb.pushPath_isPathIn hP
  have hpush_f : (emb.pushPath P).first = emb.vEmb P.first := by
    have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
    unfold Path.first SocietyEmbed.pushPath
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [hpos]),
        List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
    simp [List.getElem_map]
  have hpush_l : (emb.pushPath P).last = emb.vEmb P.last := by
    have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
    unfold Path.last SocietyEmbed.pushPath
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by simp; wr_omega),
        List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]
    simp [List.getElem_map]
  have hpush_G : (emb.pushPath P).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
    ⟨hpush.1, hpush.2.1, hpush.2.2.1,
      fun v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact emb.hv_lt u (hP.2.2.2.1 u hu),
      fun i => let ⟨hlt, _, hJ⟩ := hpush.2.2.2.2 i; ⟨hlt, hlt, hJ⟩⟩
  have hjoin1 : (P_leg j₁).last = (emb.pushPath P).first := by rw [hleg_last j₁, hpush_f, hP_first]
  have hmeet1 : ∀ v, v ∈ (P_leg j₁).verts → v ∈ (emb.pushPath P).verts → v = (P_leg j₁).last := by
    intro v hv1 hvP
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvP
    have hueq : u = (rad_c j₁).first := hP_miss u hu j₁ hv1
    rw [hleg_last j₁, hueq]
  have hP1 := Path.append_isPathIn (hleg_path j₁) hpush_G hjoin1 hmeet1
  have hP1_last : ((P_leg j₁).append (emb.pushPath P)).last = emb.vEmb (rad_c j₂).first := by
    rw [Path.append_last (hleg_path j₁).1 hpush_G.1 hjoin1, hpush_l, hP_last]
  have hrev2 := Path.reverse_isPathIn (hleg_path j₂)
  have hrev2_f : (P_leg j₂).reverse.first = emb.vEmb (rad_c j₂).first := by
    rw [Path.reverse_first (hleg_path j₂).1, hleg_last j₂]
  have hjoin2 : ((P_leg j₁).append (emb.pushPath P)).last = (P_leg j₂).reverse.first :=
    hP1_last.trans hrev2_f.symm
  have hmeet2 : ∀ v, v ∈ ((P_leg j₁).append (emb.pushPath P)).verts → v ∈ (P_leg j₂).reverse.verts →
      v = ((P_leg j₁).append (emb.pushPath P)).last := by
    intro v hv1 hv2
    have hv2' : v ∈ (P_leg j₂).verts := List.mem_reverse.mp hv2
    rcases (Path.mem_append_verts_iff (hleg_path j₁).1 hpush_G.1 hjoin1 v).mp hv1 with hleg1 | hvP
    · exact (Set.disjoint_left.mp (hleg_disj j₁ j₂ hj12) hleg1 hv2').elim
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvP
      have hueq : u = (rad_c j₂).first := hP_miss u hu j₂ hv2'
      rw [hP1_last, hueq]
  have hP'_path := Path.append_isPathIn hP1 hrev2 hjoin2 hmeet2
  have hP'_first : P'.first = (P_leg j₁).first := by
    rw [Path.append_first hP1.1, Path.append_first (hleg_path j₁).1]
  have hP'_last : P'.last = (P_leg j₂).first := by
    rw [Path.append_last hP1.1 hrev2.1 hjoin2, Path.reverse_last (hleg_path j₂).1]
  have hP'_verts : ∀ v, v ∈ P'.verts ↔
      v ∈ (P_leg j₁).verts ∨ v ∈ (emb.pushPath P).verts ∨ v ∈ (P_leg j₂).verts := by
    intro v
    rw [Path.mem_append_verts_iff hP1.1 hrev2.1 hjoin2,
        Path.mem_append_verts_iff (hleg_path j₁).1 hpush_G.1 hjoin1]
    simp only [Path.reverse, List.mem_reverse, or_assoc]
  have hP'_edges : ∀ e, e ∈ P'.edges ↔
      e ∈ (P_leg j₁).edges ∨ e ∈ (emb.pushPath P).edges ∨ e ∈ (P_leg j₂).edges := by
    intro e
    simp only [P', Path.append, Path.reverse, List.mem_append, List.mem_reverse, or_assoc]
  have hP'_inner : ∀ v ∈ P'.inner, v ∉ S.sites := by
    intro v hv hvs
    have hnd := hP'_path.2.1
    have hv_mem : v ∈ P'.verts := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
    have hne_f : v ≠ P'.first := by
      intro heq; subst heq
      have hpos : 0 < P'.verts.length := List.length_pos_of_ne_nil hP'_path.1
      have hlen_in : P'.verts.tail.dropLast.length = P'.verts.length - 2 := by
        simp [List.length_dropLast, List.length_tail]; wr_omega
      obtain ⟨r, hr, hget⟩ :=
        List.mem_iff_getElem.mp (show P'.first ∈ P'.verts.tail.dropLast from hv)
      rw [List.getElem_dropLast, List.getElem_tail] at hget
      have hf_eq : P'.first = P'.verts[0]'hpos := by
        unfold Path.first
        rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl
      rw [hf_eq] at hget
      have := (List.Nodup.getElem_inj_iff hnd).mp hget; wr_omega
    have hne_l : v ≠ P'.last := by
      intro heq; subst heq
      have hpos : 0 < P'.verts.length := List.length_pos_of_ne_nil hP'_path.1
      have hlen_in : P'.verts.tail.dropLast.length = P'.verts.length - 2 := by
        simp [List.length_dropLast, List.length_tail]; wr_omega
      obtain ⟨r, hr, hget⟩ :=
        List.mem_iff_getElem.mp (show P'.last ∈ P'.verts.tail.dropLast from hv)
      rw [List.getElem_dropLast, List.getElem_tail] at hget
      have hl_eq : P'.last = P'.verts[P'.verts.length - 1]'(by wr_omega) := by
        unfold Path.last
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (by wr_omega)]; rfl
      rw [hl_eq] at hget
      have := (List.Nodup.getElem_inj_iff hnd).mp hget; wr_omega
    rcases (hP'_verts v).mp hv_mem with h1 | h2 | h3
    · exact hne_f (hP'_first ▸ hleg_sites j₁ v h1 hvs)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      exact hVc_miss_sites u (hP.2.2.2.1 u hu) hvs
    · exact hne_l (hP'_last ▸ hleg_sites j₂ v h3 hvs)
  exact ⟨hP'_path, hP'_first, hP'_last, hP'_inner, hP'_verts, hP'_edges⟩

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

section Path

variable {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P) {m q : ℕ} (hmq : m + q = 3 * n)
  {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side)
include hP hA

theorem legExtend_eq {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) (f : Path)
    {x : ℕ × ℕ} (hx1 : x.1 < nG o) (hx2 : x.2 < nG o) :
    legExtend (legAt (d.legOf o)) ch.emb.vEmb ch.emb.eEmb f x =
      ((d.legOf o ⟨x.1, hx1⟩).append (ch.emb.pushPath f)).append
        (d.legOf o ⟨x.2, hx2⟩).reverse := by
  unfold legExtend legAt
  rw [dif_pos hx1, dif_pos hx2]
  rfl

/-- **One extended path**. -/
theorem ext_path (hCyl : R.IsCylindrical) (hgap : ∀ o, StrictMono (gap o)) (hq : 0 < q)
    {o : Fin κ.openings} (ch : d.ChildOf hmq Z₂ side o) {f : Path} {x : ℕ × ℕ}
    (hx1 : x.1 < nG o) (hx2 : x.2 < nG o) (hx12 : x.1 ≠ x.2)
    (hf : f.IsPathIn ch.S_c.graph {u | u < ch.S_c.graph.n} {e | e < ch.S_c.graph.m})
    (hff : f.first = (d.childRay (hP := hP) (hmq := hmq) ch ⟨x.1, hx1⟩).first)
    (hfl : f.last = (d.childRay (hP := hP) (hmq := hmq) ch ⟨x.2, hx2⟩).first)
    (hsV : ∀ u ∈ f.verts, d.SuppV hP hmq hq ch u) (hsE : ∀ e ∈ f.edges, d.SuppE hP hmq hq ch e) :
    (legExtend (legAt (d.legOf o)) ch.emb.vEmb ch.emb.eEmb f x).IsPathIn S.graph
      {v | v < S.graph.n} {e | e < S.graph.m} ∧
    (legExtend (legAt (d.legOf o)) ch.emb.vEmb ch.emb.eEmb f x).first =
      (P (gap o ⟨x.1, hx1⟩)).first ∧
    (legExtend (legAt (d.legOf o)) ch.emb.vEmb ch.emb.eEmb f x).last =
      (P (gap o ⟨x.2, hx2⟩)).first ∧
    (∀ v ∈ (legExtend (legAt (d.legOf o)) ch.emb.vEmb ch.emb.eEmb f x).inner, v ∉ S.sites) ∧
    (∀ v ∈ (legExtend (legAt (d.legOf o)) ch.emb.vEmb ch.emb.eEmb f x).verts,
      v ∈ (d.legOf o ⟨x.1, hx1⟩).verts ∨ (∃ u ∈ f.verts, ch.emb.vEmb u = v) ∨
        v ∈ (d.legOf o ⟨x.2, hx2⟩).verts) ∧
    (∀ v, v ∈ (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).verts →
      (v ∈ (legExtend (legAt (d.legOf o)) ch.emb.vEmb ch.emb.eEmb f x).verts ↔
        v ∈ (P (gap o ⟨x.1, hx1⟩)).verts ∨ v ∈ (P (gap o ⟨x.2, hx2⟩)).verts)) ∧
    (∀ e, e ∈ (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).edges →
      (e ∈ (legExtend (legAt (d.legOf o)) ch.emb.vEmb ch.emb.eEmb f x).edges ↔
        e ∈ (P (gap o ⟨x.1, hx1⟩)).edges ∨ e ∈ (P (gap o ⟨x.2, hx2⟩)).edges)) ∧
    (∀ φ t, ∀ v ∈ (legExtend (legAt (d.legOf o)) ch.emb.vEmb ch.emb.eEmb f x).verts,
      v ∉ (letterPath L r φ.1 (d.sel φ t).1).verts) := by
  have hm : m ≤ 3 * n := by wr_omega
  have hleg := fun k => d.leg_split hP hCyl o k
  have hjoinH : ∀ k : Fin (nG o), (P (gap o k)).verts.getD (d.join o k) 0 ∈ ch.H_c.verts :=
    fun k => (d.seg_hole hP hmq hA ch k).1 _
      ((d.seg_verts hP hm o k _).mpr ⟨_, le_rfl, (d.seg_bounds hP hm o k).1, rfl⟩)
  have hj12 : (⟨x.1, hx1⟩ : Fin (nG o)) ≠ ⟨x.2, hx2⟩ := fun h => hx12 (Fin.mk.inj h)
  have hext := extTwoEnds ch.emb (d.childRay (hP := hP) (hmq := hmq) ch)
    (d.legOf o) (fun k => (hleg k).1)
    (fun a b hab => Set.disjoint_left.mpr fun v h₁ h₂ => rays_disj hP
      ((hgap o).injective.ne hab) (d.leg_sub_ray o a v h₁) (d.leg_sub_ray o b v h₂))
    (fun k => by
      rw [(hleg k).2.2.1, d.childRay_first, (ch.hv_right _ (hjoinH k)).1])
    (fun k v hv hvs => by rw [(hleg k).2.1]; exact (hleg k).2.2.2.1 v hv hvs)
    (fun u hu => d.hole_not_site (d.img_hole hmq hA ch hu)) hf
    (fun u hu k hk => d.supp_leg hP hmq hA hgap hq ch (hsV u hu) k hk)
    hj12 hff hfl
  obtain ⟨h1, h2, h3, h4, h6, h7⟩ := hext
  rw [d.legExtend_eq hP hmq hA ch f hx1 hx2]
  have hO := fun k => (hleg k).2.2.2.2.2.2
  refine ⟨h1, ?_, ?_, h4, ?_, ?_, ?_, ?_⟩
  · rw [h2, (hleg _).2.1]
  · rw [h3, (hleg _).2.1]
  · intro v hv
    rcases (h6 v).mp hv with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (List.mem_map.mp h))
    · exact Or.inr (Or.inr h)
  · intro v hvO
    rw [h6 v]
    constructor
    · rintro (h | h | h)
      · have hmem : v ∈ (d.legOf o ⟨x.1, hx1⟩).toSubgraph.verts ∩
            (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).verts := ⟨h, hvO⟩
        rw [(hO _).1] at hmem
        exact Or.inl hmem.1
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
        exact absurd hvO (d.supp_outer hP hmq hA hCyl hq ch (hsV u hu))
      · have hmem : v ∈ (d.legOf o ⟨x.2, hx2⟩).toSubgraph.verts ∩
            (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).verts := ⟨h, hvO⟩
        rw [(hO _).1] at hmem
        exact Or.inr hmem.1
    · rintro (h | h)
      · have hmem : v ∈ (P (gap o ⟨x.1, hx1⟩)).toSubgraph.verts ∩
            (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).verts := ⟨h, hvO⟩
        rw [← (hO _).1] at hmem
        exact Or.inl hmem.1
      · have hmem : v ∈ (P (gap o ⟨x.2, hx2⟩)).toSubgraph.verts ∩
            (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).verts := ⟨h, hvO⟩
        rw [← (hO _).1] at hmem
        exact Or.inr (Or.inr hmem.1)
  · intro e heO
    rw [h7 e]
    constructor
    · rintro (h | h | h)
      · have hmem : e ∈ (d.legOf o ⟨x.1, hx1⟩).toSubgraph.edges ∩
            (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).edges := ⟨h, heO⟩
        rw [(hO _).2] at hmem
        exact Or.inl hmem.1
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        exact absurd heO (d.suppE_outer hP hmq hA hCyl hq ch (hsE i hi))
      · have hmem : e ∈ (d.legOf o ⟨x.2, hx2⟩).toSubgraph.edges ∩
            (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).edges := ⟨h, heO⟩
        rw [(hO _).2] at hmem
        exact Or.inr hmem.1
    · rintro (h | h)
      · have hmem : e ∈ (P (gap o ⟨x.1, hx1⟩)).toSubgraph.edges ∩
            (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).edges := ⟨h, heO⟩
        rw [← (hO _).2] at hmem
        exact Or.inl hmem.1
      · have hmem : e ∈ (P (gap o ⟨x.2, hx2⟩)).toSubgraph.edges ∩
            (T.ringOuter hR arcChoice hN ⟨d.g + 3 * n + 3, d.g_lt⟩).edges := ⟨h, heO⟩
        rw [← (hO _).2] at hmem
        exact Or.inr (Or.inr hmem.1)
  · intro φ t v hv hr
    rcases (h6 v).mp hv with h | h | h
    · exact (((d.rail_avoid φ t).1 v hr).2.2 o).2 _ (d.leg_sub_cut o _ v h)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact d.hole_not_rail (d.img_hole hmq hA ch (hf.2.2.2.1 u hu)) φ t hr
    · exact (((d.rail_avoid φ t).1 v hr).2.2 o).2 _ (d.leg_sub_cut o _ v h)

end Path

end BandSphereData

end

end MinorDecomp

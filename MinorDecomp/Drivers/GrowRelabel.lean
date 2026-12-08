module

public import MinorDecomp.Statement.Surface
import Mathlib.Logic.Equiv.Fintype
import MinorDecomp.Wram.FastArithHook

/-!
# Returning the labels of a Grow drawing

A child is numbered locally. When joining its tree to the parent, restore the
vertex labels without changing the positions around a vortex or the order of
its path bags.
-/

@[expose] public section

namespace MinorDecomp

/-- A change of vertex labels for the vortex supplied to Grow in Lemma 5.2. -/
def Vortex.relabel (W : Vortex) (f : ℕ → ℕ) : Vortex where
  sites := W.sites.map f
  verts := W.verts.map f
  edges := W.edges.map fun e => (f e.1, f e.2)
  bags := W.bags.map (List.map f)
  face := W.face

private theorem mapped_bag_getD (f : ℕ → ℕ) (bags : List (List ℕ)) (i : ℕ) :
    (bags.map (List.map f)).getD i [] = (bags.getD i []).map f := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bags[i]? <;> rfl

/-- Restoring injective vertex labels preserves the path decomposition in each
vortex of Lemma 5.2. -/
theorem Vortex.IsPathDecomposition.relabel {W : Vortex} (h : W.IsPathDecomposition)
    {f : ℕ → ℕ} (hf : Function.Injective f) : (W.relabel f).IsPathDecomposition := by
  obtain ⟨hlen, hsite, hsub, hcov, he, hconsec⟩ := h
  refine ⟨by simpa [Vortex.relabel] using hlen, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj : j.val < W.sites.length := by simpa [Vortex.relabel] using j.isLt
    have hmem := hsite ⟨j.val, hj⟩
    change (W.sites.map f)[j.val] ∈ (W.bags.map (List.map f)).getD j.val []
    rw [List.getElem_map, mapped_bag_getD]
    exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  · intro b hb v hv
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    exact List.mem_map.mpr ⟨v₀, hsub b₀ hb₀ v₀ hv₀, rfl⟩
  · intro v hv
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    obtain ⟨b, hb, hmem⟩ := hcov v₀ hv₀
    exact ⟨b.map f, List.mem_map.mpr ⟨b, hb, rfl⟩, List.mem_map.mpr ⟨v₀, hmem, rfl⟩⟩
  · intro e he'
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
    obtain ⟨b, hb, h1, h2⟩ := he e₀ he₀
    exact ⟨b.map f, List.mem_map.mpr ⟨b, hb, rfl⟩,
      List.mem_map.mpr ⟨e₀.1, h1, rfl⟩, List.mem_map.mpr ⟨e₀.2, h2, rfl⟩⟩
  · intro v i j l hij hjl hi hl
    change v ∈ (W.bags.map (List.map f)).getD i [] at hi
    change v ∈ (W.bags.map (List.map f)).getD l [] at hl
    change v ∈ (W.bags.map (List.map f)).getD j []
    rw [mapped_bag_getD] at hi hl ⊢
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
    obtain ⟨u', hu', heq⟩ := List.mem_map.mp hl
    exact List.mem_map.mpr ⟨u, hconsec u i j l hij hjl hu (hf heq ▸ hu'), rfl⟩

/-- Relabel only the vertex labels of a base map. Its flags and real edges
have the same indices in the parent graph. -/
def BaseMap.relabel (M : BaseMap) (f : ℕ → ℕ) : BaseMap where
  toMap := M.toMap
  lab x := (M.lab x).map f
  real := M.real

private theorem option_label_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (Option.map f) := by
  intro x y h
  cases x <;> cases y <;> simp_all [hf.eq_iff]

/-- Relabeling preserves the validity of the supplied base map. -/
theorem BaseMap.IsValid.relabel {M : BaseMap} (hM : M.IsValid) {f : ℕ → ℕ}
    (hf : Function.Injective f) : (M.relabel f).IsValid := by
  obtain ⟨⟨hclosed, hlab, hverts⟩, hreal, hends, hedges⟩ := hM
  have hinj := option_label_injective hf
  refine ⟨⟨hclosed, ?_, ?_⟩, hreal, ?_, ?_⟩
  · intro x
    exact ⟨congrArg (Option.map f) (hlab x).1, congrArg (Option.map f) (hlab x).2⟩
  · intro x y v hx hy
    have heq : M.lab x = M.lab y := hinj (hx.trans hy.symm)
    cases hz : M.lab x with
    | none =>
      change (M.lab x).map f = some v at hx
      simp [hz] at hx
    | some u => exact hverts x y u hz (heq.symm.trans hz)
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := hends x hx
    exact ⟨fun h => h1 (hinj h), fun h => h2 (hinj h), fun h => h3 (hinj h)⟩
  · intro x y hx hy he
    apply hedges x y hx hy
    rw [Sym2.eq_iff] at he ⊢
    exact he.elim (fun h => Or.inl ⟨hinj h.1, hinj h.2⟩)
      (fun h => Or.inr ⟨hinj h.1, hinj h.2⟩)

/-- The base has a node with the restored label exactly when it had a node
with the original label. -/
theorem BaseMap.relabel_isNode_iff {M : BaseMap} {f : ℕ → ℕ} (hf : Function.Injective f)
    (v : ℕ) : (M.relabel f).IsNode (f v) ↔ M.IsNode v := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, option_label_injective hf hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg (Option.map f) hx⟩

/-- The flags of a real base edge are the same after restoring its labels. -/
theorem BaseMap.relabel_baseAdj_iff {M : BaseMap} {f : ℕ → ℕ} (hf : Function.Injective f)
    (u v : ℕ) : (M.relabel f).BaseAdj (f u) (f v) ↔ M.BaseAdj u v := by
  constructor
  · rintro ⟨x, hx, hu, hv⟩
    exact ⟨x, hx, option_label_injective hf hu, option_label_injective hf hv⟩
  · rintro ⟨x, hx, hu, hv⟩
    exact ⟨x, hx, congrArg (Option.map f) hu, congrArg (Option.map f) hv⟩

/-- Relabeling leaves the positions of the vortex vertices on the same face. -/
theorem BaseMap.relabel_appearsAround {M : BaseMap} {x : Fin M.F} {xs : List ℕ}
    (h : M.AppearsAround x xs) (f : ℕ → ℕ) :
    (M.relabel f).AppearsAround x (xs.map f) := by
  obtain ⟨y, hy, pos, hpos, hlen, hlab⟩ := h
  let cast : Fin (xs.map f).length ≃ Fin xs.length := finCongr (List.length_map f)
  refine ⟨y, hy, pos ∘ cast, ?_, fun i => hlen (cast i), ?_⟩
  · intro i j hij
    exact hpos (show (cast i).val < (cast j).val from hij)
  · intro i
    have hk : i.val < xs.length := (cast i).isLt
    have hm : (xs.map f)[i] = f (xs[i.val]'hk) := List.getElem_map f
    change Option.map f (M.lab (M.faceStep^[pos (cast i)] y)) = some ((xs.map f)[i])
    rw [hm]
    exact congrArg (Option.map f) (hlab (cast i))

/-- Decode a child drawing in parent labels, retaining the same surface. -/
def AlmostEmbedding.relabel (E : AlmostEmbedding) (f : ℕ → ℕ) : AlmostEmbedding where
  apex := E.apex.map f
  map := E.map.relabel f
  vortices := E.vortices.map fun W => W.relabel f

private theorem mapped_vertex_mem {f : ℕ → ℕ} (hf : Function.Injective f)
    {v : ℕ} {xs : List ℕ} : f v ∈ xs.map f ↔ v ∈ xs := by
  exact ⟨fun h => by obtain ⟨u, hu, he⟩ := List.mem_map.mp h; exact hf he ▸ hu,
    fun h => List.mem_map.mpr ⟨v, h, rfl⟩⟩

/-- The structural bounds and the surface of a child drawing are unchanged. -/
theorem AlmostEmbedding.BoundedBy.relabel {E : AlmostEmbedding} {β : ℕ}
    (h : E.BoundedBy β) {f : ℕ → ℕ} (hf : Function.Injective f) :
    (E.relabel f).BoundedBy β := by
  classical
  have hcard (xs : List ℕ) : (xs.map f).toFinset.card = xs.toFinset.card := by
    have he : (xs.map f).toFinset = xs.toFinset.image f := by ext v; simp
    rw [he, Finset.card_image_of_injective _ hf]
  refine ⟨?_, h.2.1, ?_, ?_⟩
  · simpa only [AlmostEmbedding.relabel, hcard] using h.1
  · simpa only [AlmostEmbedding.relabel, List.length_map] using h.2.2.1
  · intro W hW b hb
    obtain ⟨W₀, hW₀, rfl⟩ := List.mem_map.mp hW
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    rw [hcard]
    exact h.2.2.2 W₀ hW₀ b₀ hb₀

/-- Restoring vertex labels in a Grow call gives an almost embedding of
the relabeled torso. The same flags supply the same surface and vortex disks. -/
theorem AlmostEmbedding.IsAlmostEmbedding.relabel {E : AlmostEmbedding}
    {J J' : SimpleGraph ℕ} {V : Finset ℕ} (h : E.IsAlmostEmbedding J V)
    (f : ℕ ≃ ℕ) (hAdj : ∀ u v, J'.Adj (f u) (f v) ↔ J.Adj u v) :
    (E.relabel f).IsAlmostEmbedding J' (V.image f) := by
  classical
  let F := E.relabel f
  have hm : ∀ u : ℕ, f u ∈ V.image f ↔ u ∈ V := by
    intro u
    simp
  have ha : ∀ u : ℕ, f u ∈ F.apex ↔ u ∈ E.apex := fun u =>
    mapped_vertex_mem f.injective
  have hn : ∀ u : ℕ, F.map.IsNode (f u) ↔ E.map.IsNode u := fun u =>
    BaseMap.relabel_isNode_iff f.injective u
  have he : ∀ u v : ℕ, F.map.BaseAdj (f u) (f v) ↔ E.map.BaseAdj u v := fun u v =>
    BaseMap.relabel_baseAdj_iff f.injective u v
  have getV (i : Fin F.vortices.length) :
      F.vortices[i] = (E.vortices[i.val]'(by simpa [F, AlmostEmbedding.relabel] using i.isLt)).relabel f :=
    List.getElem_map _
  obtain ⟨hmap, hapex, hnode, hbase, hvort, hcov, hcovE, hdisj, hsites, hpath, hface, hdisk⟩ := h
  change F.IsAlmostEmbedding J' (V.image f)
  refine ⟨hmap.relabel f.injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨u, rfl⟩ := f.surjective u
    exact (hm u).mpr (hapex u ((ha u).mp hu))
  · intro u hu
    obtain ⟨u, rfl⟩ := f.surjective u
    obtain ⟨hu, hnA⟩ := hnode u ((hn u).mp hu)
    exact ⟨(hm u).mpr hu, fun hv => hnA ((ha u).mp hv)⟩
  · intro u v huv
    obtain ⟨u, rfl⟩ := f.surjective u
    obtain ⟨v, rfl⟩ := f.surjective v
    exact (hAdj u v).mpr (hbase u v ((he u v).mp huv))
  · intro W hW
    obtain ⟨W₀, hW₀, rfl⟩ := List.mem_map.mp hW
    obtain ⟨hV, hE⟩ := hvort W₀ hW₀
    constructor
    · intro v hv
      obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
      obtain ⟨hv', hvA⟩ := hV v₀ hv₀
      exact ⟨(hm v₀).mpr hv', fun h' => hvA ((ha v₀).mp h')⟩
    · intro e he'
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
      obtain ⟨h1, h2, h3⟩ := hE e₀ he₀
      exact ⟨List.mem_map.mpr ⟨e₀.1, h1, rfl⟩, List.mem_map.mpr ⟨e₀.2, h2, rfl⟩,
        (hAdj _ _).mpr h3⟩
  · intro v hv hvA
    obtain ⟨v, rfl⟩ := f.surjective v
    rcases hcov v ((hm v).mp hv) (fun h => hvA ((ha v).mpr h)) with hN | ⟨W, hW, hvW⟩
    · exact Or.inl ((hn v).mpr hN)
    · exact Or.inr ⟨W.relabel f, List.mem_map.mpr ⟨W, hW, rfl⟩,
        List.mem_map.mpr ⟨v, hvW, rfl⟩⟩
  · intro u v huv hu hv
    obtain ⟨u, rfl⟩ := f.surjective u
    obtain ⟨v, rfl⟩ := f.surjective v
    rcases hcovE u v ((hAdj u v).mp huv) (fun h => hu ((ha u).mpr h))
        (fun h => hv ((ha v).mpr h)) with hN | ⟨W, hW, e, he', hj⟩
    · exact Or.inl ((he u v).mpr hN)
    · refine Or.inr ⟨W.relabel f, List.mem_map.mpr ⟨W, hW, rfl⟩,
        (f e.1, f e.2), List.mem_map.mpr ⟨e, he', rfl⟩, ?_⟩
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg f h1, congrArg f h2⟩
      · exact Or.inr ⟨congrArg f h1, congrArg f h2⟩
  · intro i j hij v hv
    rw [getV i] at hv
    rw [getV j]
    obtain ⟨v, rfl⟩ := f.surjective v
    let i' : Fin E.vortices.length := ⟨i.val, by simpa [F, AlmostEmbedding.relabel] using i.isLt⟩
    let j' : Fin E.vortices.length := ⟨j.val, by simpa [F, AlmostEmbedding.relabel] using j.isLt⟩
    have hne : i' ≠ j' := fun h => hij (Fin.ext (congrArg (fun x : Fin E.vortices.length => x.val) h))
    change f v ∈ E.vortices[i'].verts.map f at hv
    change f v ∉ E.vortices[j'].verts.map f
    exact fun hh => hdisj i' j' hne v
      ((mapped_vertex_mem f.injective).mp hv) ((mapped_vertex_mem f.injective).mp hh)
  · intro W hW
    obtain ⟨W₀, hW₀, rfl⟩ := List.mem_map.mp hW
    obtain ⟨hnd, hs⟩ := hsites W₀ hW₀
    refine ⟨hnd.map f.injective, fun v => ?_⟩
    obtain ⟨v, rfl⟩ := f.surjective v
    change f v ∈ W₀.sites.map f ↔ F.map.IsNode (f v) ∧ f v ∈ W₀.verts.map f
    rw [hn, mapped_vertex_mem f.injective, mapped_vertex_mem f.injective]
    exact hs v
  · intro W hW
    obtain ⟨W₀, hW₀, rfl⟩ := List.mem_map.mp hW
    exact (hpath W₀ hW₀).relabel f.injective
  · intro W hW
    obtain ⟨W₀, hW₀, rfl⟩ := List.mem_map.mp hW
    obtain ⟨hf, haround⟩ := hface W₀ hW₀
    exact ⟨hf, BaseMap.relabel_appearsAround haround f⟩
  · intro i j hij hi hj
    let i' : Fin E.vortices.length := ⟨i.val, by simpa [F, AlmostEmbedding.relabel] using i.isLt⟩
    let j' : Fin E.vortices.length := ⟨j.val, by simpa [F, AlmostEmbedding.relabel] using j.isLt⟩
    have hne : i' ≠ j' := fun h => hij (Fin.ext (congrArg (fun x : Fin E.vortices.length => x.val) h))
    have hfaceI : F.vortices[i].face = E.vortices[i'].face := by
      calc
        _ = (E.vortices[i'].relabel f).face := congrArg Vortex.face (getV i)
        _ = _ := rfl
    have hfaceJ : F.vortices[j].face = E.vortices[j'].face := by
      calc
        _ = (E.vortices[j'].relabel f).face := congrArg Vortex.face (getV j)
        _ = _ := rfl
    have hi' : E.vortices[i'].face < E.map.F := hfaceI ▸ hi
    have hj' : E.vortices[j'].face < E.map.F := hfaceJ ▸ hj
    have hiEq : (⟨F.vortices[i].face, hi⟩ : Fin F.map.F) = ⟨E.vortices[i'].face, hi'⟩ :=
      Fin.ext hfaceI
    have hjEq : (⟨F.vortices[j].face, hj⟩ : Fin F.map.F) = ⟨E.vortices[j'].face, hj'⟩ :=
      Fin.ext hfaceJ
    rw [hiEq, hjEq]
    exact hdisk i' j' hne hi' hj'

/-- A child-to-parent label list gives the needed permutation on the labels
of a Grow call. The proof extends it outside the child range. The algorithm
only uses list entries within that range. -/
theorem growLabelList_extends (labels : List ℕ) (hnd : labels.Nodup) :
    ∃ f : ℕ ≃ ℕ, ∀ i (hi : i < labels.length), f i = labels[i] := by
  classical
  let get (i : {i : ℕ // i < labels.length}) : {v : ℕ // v ∈ labels} :=
    ⟨labels[i.val]'i.property, List.getElem_mem i.property⟩
  have hget : Function.Bijective get := by
    constructor
    · intro i j h
      apply Subtype.ext
      exact (List.Nodup.getElem_inj_iff hnd).mp (congrArg Subtype.val h)
    · intro v
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp v.property
      exact ⟨⟨i, hi⟩, Subtype.ext he⟩
  let extMap := Equiv.ofBijective get hget
  let _ : Finite {i : ℕ // i < labels.length} :=
    Finite.of_injective (fun i => (⟨i.val, i.property⟩ : Fin labels.length))
      (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  refine ⟨extMap.extendSubtype, fun i hi => ?_⟩
  exact extMap.extendSubtype_apply_of_mem i hi

theorem encLists_relabel_length (bags : List (List ℕ)) (f : ℕ → ℕ) :
    (encLists (bags.map (List.map f))).length = (encLists bags).length := by
  have hflat : ((bags.map (List.map f)).flatMap encList).length =
      (bags.flatMap encList).length := by
    induction bags with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, encList,
        List.length_cons, List.length_map, ih]
  simp only [encLists, List.length_cons, List.length_map, hflat]

theorem vortex_relabel_length (W : Vortex) (f : ℕ → ℕ) :
    (W.relabel f).encode.length = W.encode.length := by
  have hp (es : List (ℕ × ℕ)) :
      (encPairs (es.map fun e => (f e.1, f e.2))).length = (encPairs es).length := by
    have hflat :
        ((es.map fun e => (f e.1, f e.2)).flatMap fun e => [e.1, e.2]).length =
          (es.flatMap fun e => [e.1, e.2]).length := by
      induction es with
      | nil => rfl
      | cons e es ih => simp only [List.map_cons, List.flatMap_cons, List.length_append,
          List.length_cons, List.length_nil, ih]
    simp only [encPairs, List.length_cons, List.length_map, hflat]
  simp [Vortex.encode, Vortex.relabel, List.length_append, encList, hp, encLists_relabel_length]

/-- Restoring vertex labels never changes the number of words in a drawing. -/
theorem AlmostEmbedding.relabel_encode_length (E : AlmostEmbedding) (f : ℕ → ℕ) :
    (E.relabel f).encode.length = E.encode.length := by
  have hmap : (E.map.relabel f).encode.length = E.map.encode.length := by
    simp [BaseMap.encode, NodeMap.encode, BaseMap.relabel]
  have hv (vs : List Vortex) :
      ((vs.map fun W => W.relabel f).flatMap Vortex.encode).length =
        (vs.flatMap Vortex.encode).length := by
    induction vs with
    | nil => rfl
    | cons W vs ih => simp only [List.map_cons, List.flatMap_cons, List.length_append,
        vortex_relabel_length, ih]
  simp [AlmostEmbedding.encode, AlmostEmbedding.relabel, encList, hmap, hv]

end MinorDecomp

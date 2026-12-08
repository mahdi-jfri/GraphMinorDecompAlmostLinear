module

public import MinorDecomp.Drivers.GrowWeights
public import MinorDecomp.Society.CompactAlgoMath
import MinorDecomp.Planar.Statement
import MinorDecomp.Wram.FastArithHook

/-!
# Bucketing the children of Grow

The component pass gives a label for each private vertex and one list of
boundary vertices per component. The bucket procedure already used by
compaction groups the vertices and edges with those labels. Here we identify
those buckets with the private components of Lemma 5.2.
-/

public section

namespace MinorDecomp

/-- The vertex and boundary lists in a child bucket describe exactly the
component of its seed and its neighbours, as required by Lemma 5.2. -/
theorem grow_bucket_component {J : Graph} {P : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count c : ℕ}
    (hJ : J.IsValid) (h : Wram.IsCompOff J (P : Set ℕ) count L N) (hc : c < count) :
    ∃ (v : ℕ) (hv : v < J.n ∧ v ∉ P),
      (pieceVerts L J.n count c).toFinset = J.compOff P v hv ∧
      (N c).toFinset = J.openNbr (J.compOff P v hv) := by
  obtain ⟨_, hle, hmark, _, hr, hseed, _, hN⟩ := h
  obtain ⟨v, hv, hvP, hvL⟩ := hseed c hc
  have hVP : ∀ u < J.n, L.getD u 0 = c → u ∉ P := by
    intro u hu huL huP
    have hbad := hmark u hu huP
    wr_omega
  refine ⟨v, ⟨hv, hvP⟩, ?_, ?_⟩
  · ext u
    rw [List.mem_toFinset, mem_pieceVerts_iff _ _ _ hc, Graph.mem_compOff_iff]
    constructor
    · intro ⟨hu, huL⟩
      have huP := hVP u hu huL
      exact ⟨⟨hu, huP⟩, (hr v hv hvP u hu huP).mp (hvL.trans huL.symm)⟩
    · rintro ⟨⟨hu, huP⟩, hreach⟩
      exact ⟨hu, ((hr v hv hvP u hu huP).mpr hreach).symm.trans hvL⟩
  · rw [← Graph.compOffNbr_eq_openNbr_compOff hJ ⟨hv, hvP⟩]
    ext u
    rw [List.mem_toFinset, (hN c hc).2, Graph.mem_compOffNbr_iff]
    constructor
    · rintro ⟨_, huP, a, ha, haP, haL, hadj⟩
      exact ⟨huP, a, Graph.mem_compOff_iff.mpr
        ⟨⟨ha, haP⟩, (hr v hv hvP a ha haP).mp (hvL.trans haL.symm)⟩, hadj⟩
    · rintro ⟨huP, a, ha, hadj⟩
      obtain ⟨⟨ha, haP⟩, hreach⟩ := Graph.mem_compOff_iff.mp ha
      exact ⟨(hJ.adj_lt hadj).2, huP, a, ha, haP,
        ((hr v hv hvP a ha haP).mpr hreach).symm.trans hvL, hadj⟩

/-- Lemma 5.2 bounds the lists passed to the child of the bucket traversal.
The seed makes the private list nonempty, and the two list lengths give
exactly the cardinalities in the potential bound. -/
theorem grow_bucket_of_split {H J : Graph} {U : Finset ℕ} {K X marks L : List ℕ}
    {edges : List (ℕ × ℕ)} {E : Option AlmostEmbedding} {N : ℕ → List ℕ}
    {count c R β : ℕ}
    (hJ : J.IsValid)
    (hcomp : Wram.IsCompOff J (↑(K.toFinset ∪ X.toFinset) : Set ℕ) count L N)
    (hc : c < count) (hmarks : marks.length = J.n)
    (hprivate : ∀ v < J.n, marks.getD v 0 ≠ 0 ↔ v ∈ U)
    (hcover : U ∪ X.toFinset = Finset.range J.n) (hdisj : Disjoint U X.toFinset)
    (hb : X.toFinset.card ≤ 6 * R)
    (hsplit : SplitResult H J X (growWeightWords marks R U.card) R β K edges E) :
    let u := (pieceVerts L J.n count c).length
    let b := (N c).length
    0 < u ∧ b ≤ 6 * R ∧
      4 * (u * (3 * R + b)) ≤ 3 * (U.card * (3 * R + X.toFinset.card)) := by
  obtain ⟨v, hv, hverts, hnbr⟩ := grow_bucket_component hJ hcomp hc
  have hvcard := List.toFinset_card_of_nodup (pieceVerts_nodup L J.n count hc)
  have hncard := List.toFinset_card_of_nodup (hcomp.2.2.2.2.2.2.2 c hc).1
  rw [hverts] at hvcard
  rw [hnbr] at hncard
  have hnonempty : 0 < (J.compOff (K.toFinset ∪ X.toFinset) v hv).card :=
    Finset.card_pos.mpr ⟨v, Graph.mem_compOff_iff.mpr ⟨hv, .rfl⟩⟩
  obtain ⟨hboundary, hdrop⟩ := grow_child_of_split hmarks hprivate hcover hdisj hb hsplit hv
  simpa only [hvcard, hncard] using And.intro hnonempty (And.intro hboundary hdrop)

/-- The sum of sizes of the explicitly bucketed child graphs in Lemma 5.2
is linear. The only repeated vertices are the incoming boundaries. -/
theorem grow_bucket_size {J : Graph} {P : Finset ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    {count R : ℕ} (hJ : J.IsValid) (h : Wram.IsCompOff J (P : Set ℕ) count L N)
    (hboundary : ∀ v (hv : v < J.n ∧ v ∉ P), (J.openNbr (J.compOff P v hv)).card ≤ 6 * R) :
    ((List.range count).map fun c => (bucketPieceGraph J L N count c).size).sum ≤
      (6 * R + 1) * J.size := by
  apply sum_piece_sizes_le h (by wr_omega)
  intro c hc
  obtain ⟨v, hv, _, hn⟩ := grow_bucket_component hJ h hc
  have hl : (N c).toFinset.card = (N c).length :=
    List.toFinset_card_of_nodup (h.2.2.2.2.2.2.2 c hc).1
  have hb := hboundary v hv
  rw [← hn, hl] at hb
  wr_omega

/-- In Lemma 5.2 the sum of private orders and original edge counts
of the child calls is bounded by the corresponding sum for the parent.
Incoming boundary vertices are outside this count. -/
theorem grow_bucket_private_edge_sum_le {J : Graph} {P U : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count : ℕ} (hJ : J.IsValid)
    (h : Wram.IsCompOff J (P : Set ℕ) count L N)
    (hU : Finset.range J.n \ P ⊆ U) :
    ((List.range count).map fun c =>
      (pieceVerts L J.n count c).length + (bucketPieceGraph J L N count c).m).sum ≤
      U.card + J.m := by
  let V c := (pieceVerts L J.n count c).toFinset
  have hdisj : (Finset.range count : Set ℕ).PairwiseDisjoint V := by
    intro c hc d hd hne
    change Disjoint (V c) (V d)
    rw [Finset.disjoint_left]
    intro v hvc hvd
    have hvc' := (mem_pieceVerts_iff L J.n count (Finset.mem_range.mp hc)).mp
      (List.mem_toFinset.mp hvc)
    have hvd' := (mem_pieceVerts_iff L J.n count (Finset.mem_range.mp hd)).mp
      (List.mem_toFinset.mp hvd)
    exact hne (hvc'.2.symm.trans hvd'.2)
  have hsub : (Finset.range count).biUnion V ⊆ U := by
    refine Finset.biUnion_subset.mpr (fun c hc v hv => ?_)
    obtain ⟨s, hs, heq, _⟩ := grow_bucket_component hJ h (Finset.mem_range.mp hc)
    have hmem : v ∈ J.compOff P s hs := heq ▸ hv
    obtain ⟨⟨hvn, hvP⟩, _⟩ := Graph.mem_compOff_iff.mp hmem
    exact hU (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hvn, hvP⟩)
  have hverts :
      ((List.range count).map fun c => (pieceVerts L J.n count c).length).sum ≤ U.card := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ c ∈ Finset.range count, (V c).card := by
        apply Finset.sum_congr rfl
        intro c hc
        exact (List.toFinset_card_of_nodup
          (pieceVerts_nodup L J.n count (Finset.mem_range.mp hc))).symm
      _ = ((Finset.range count).biUnion V).card := (Finset.card_biUnion hdisj).symm
      _ ≤ _ := Finset.card_le_card hsub
  rw [List.sum_map_add]
  apply Nat.add_le_add hverts
  simpa only [bucketPieceGraph, Graph.m, List.length_map]
    using sum_length_pieceEdgeIds_le J L count

/-- Renumbering the vertices in a Grow bucket preserves simplicity. -/
theorem grow_bucket_isSimple {J : Graph} {P : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count c : ℕ} (hJ : J.IsSimple)
    (h : Wram.IsCompOff J (P : Set ℕ) count L N) (hc : c < count) :
    (bucketPieceGraph J L N count c).IsSimple := by
  rw [bucketPieceGraph_eq_compPieceGraph hJ.1 h hc]
  let V := N c ++ pieceVerts L J.n count c
  let inside (e : ℕ × ℕ) : Prop :=
    (e.1 ∈ pieceVerts L J.n count c ∧ e.2 ∈ V) ∨
      (e.2 ∈ pieceVerts L J.n count c ∧ e.1 ∈ V)
  let kept := J.edges.filter fun e => decide (inside e)
  let reindex (e : ℕ × ℕ) : ℕ × ℕ := (V.idxOf e.1, V.idxOf e.2)
  have hends (e : ℕ × ℕ) (he : e ∈ kept) : e.1 ∈ V ∧ e.2 ∈ V := by
    have hmem : inside e := of_decide_eq_true (List.mem_filter.mp he).2
    exact hmem.elim (fun h => ⟨List.mem_append_right _ h.1, h.2⟩)
      (fun h => ⟨h.2, List.mem_append_right _ h.1⟩)
  have hinj {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) (he : V.idxOf u = V.idxOf v) : u = v := by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hu),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)]
    congr
  refine ⟨compPieceGraph_isValid, ?_, ?_⟩
  · change ∀ e ∈ kept.map reindex, e.1 ≠ e.2
    intro e he
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
    obtain ⟨h1, h2⟩ := hends old hold
    exact fun heq => hJ.2.1 old (List.mem_of_mem_filter hold) (hinj h1 h2 heq)
  · change ((kept.map reindex).map fun e => s(e.1, e.2)).Nodup
    rw [List.map_map]
    have hpair := (List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hJ.2.2))
    apply List.nodup_iff_pairwise_ne.mpr
    rw [List.pairwise_map]
    apply (hpair.sublist (List.filter_sublist)).imp_of_mem
    intro e f he hf hne heq
    obtain ⟨he1, he2⟩ := hends e he
    obtain ⟨hf1, hf2⟩ := hends f hf
    rcases Sym2.mk_eq_mk_iff.mp heq with heq | heq
    · apply hne
      rw [Prod.ext (hinj he1 hf1 (congrArg Prod.fst heq))
        (hinj he2 hf2 (congrArg Prod.snd heq))]
    · apply hne
      exact Sym2.mk_eq_mk_iff.mpr (Or.inr
        (Prod.ext (hinj he1 hf2 (congrArg Prod.fst heq))
          (hinj he2 hf1 (congrArg Prod.snd heq))))

/-- A child graph retains the permitted original edges and renumbers its
vertices. Its singleton branches give a minor model in the parent graph. -/
theorem grow_bucket_hasMinor {J : Graph} {P : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count c : ℕ} (hJ : J.IsValid)
    (h : Wram.IsCompOff J (P : Set ℕ) count L N) (hc : c < count) :
    (bucketPieceGraph J L N count c).HasMinor J := by
  let G := bucketPieceGraph J L N count c
  let V := N c ++ pieceVerts L J.n count c
  let E := pieceEdgeIds J L count c
  have hN := h.2.2.2.2.2.2.2 c hc
  have hV : ∀ v ∈ V, v < J.n := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ((hN.2 v).mp hv).1
    · exact ((mem_pieceVerts_iff L J.n count hc).mp hv).1
  have hnd : V.Nodup := by
    refine List.nodup_append.mpr ⟨hN.1, pieceVerts_nodup L J.n count hc, ?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨hxlt, hxP, _⟩ := (hN.2 x).mp hx
    have hlabel := h.2.2.1 x hxlt hxP
    have hlabel' := ((mem_pieceVerts_iff L J.n count hc).mp hy).2
    have hcJ := h.2.1
    wr_omega
  let M : MinorModel := ⟨V.map (fun v => [v]), E⟩
  have hGn : G.n = V.length := rfl
  have hGm : G.m = E.length := by simp [G, Graph.m, bucketPieceGraph, E]
  have hbranch (u : ℕ) (hu : u < V.length) : M.branchSet u = {V[u]} := by
    have hu' : u < M.branch.length := by simpa [M] using hu
    ext v
    change v ∈ M.branch.getD u [] ↔ v ∈ ({V[u]} : Set ℕ)
    rw [List.getD_eq_getElem _ _ hu']
    simp [M]
  refine ⟨M, (List.length_map (fun v => [v])).trans hGn.symm, hGm.symm, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    have hu' : u < V.length := hu
    rw [hbranch u hu'] at hv
    exact (Set.mem_singleton_iff.mp hv).symm ▸ hV _ (List.getElem_mem hu')
  · intro u hu
    have hu' : u < V.length := hu
    rw [hbranch u hu']
    refine { preconnected := ?_, nonempty := ⟨⟨_, rfl⟩⟩ }
    rintro ⟨a, rfl⟩ ⟨b, rfl⟩
    exact .rfl
  · intro u hu v hv hne
    have hu' : u < V.length := hu
    have hv' : v < V.length := hv
    rw [hbranch u hu', hbranch v hv']
    exact Set.disjoint_singleton.mpr (fun h => hne ((List.Nodup.getElem_inj_iff hnd).mp h))
  · intro j
    have hj : j.val < E.length := hGm ▸ j.isLt
    have hE := (mem_pieceEdgeIds_iff J L count hc).mp (List.getElem_mem hj)
    have hJidx : E[j.val] < J.m := hE.1
    have hget : M.edge.getD j.val 0 = E[j.val] := List.getD_eq_getElem _ _ hj
    have heq : (G.edge j) = (V.idxOf (J.edge ⟨E[j.val], hE.1⟩).1,
        V.idxOf (J.edge ⟨E[j.val], hE.1⟩).2) := by
      simp only [Graph.edge, G, bucketPieceGraph, List.getElem_map]
      change (V.idxOf (J.edges.getD E[j.val] (0, 0)).1,
          V.idxOf (J.edges.getD E[j.val] (0, 0)).2) = _
      rw [List.getD_eq_getElem _ _ hJidx]
    have he := (edgeOwner_eq_iff hJ h hc hE.1).mp hE.2
    rw [List.getD_eq_getElem _ _ hE.1] at he
    let e := J.edge ⟨E[j.val], hE.1⟩
    have h1 : e.1 ∈ V := by
      exact he.elim (fun h => List.mem_append_right _ h.1) And.right
    have h2 : e.2 ∈ V := by
      exact he.elim And.right (fun h => List.mem_append_right _ h.1)
    refine ⟨by rw [hget]; exact hJidx, e.1, ?_, e.2, ?_, ?_⟩
    · rw [heq, hbranch _ (List.idxOf_lt_length_of_mem h1)]
      simp [e]
    · rw [heq, hbranch _ (List.idxOf_lt_length_of_mem h2)]
      simp [e]
    · have heID : J.edge ⟨M.edge.getD j.val 0, by rw [hget]; exact hJidx⟩ = e := by
        exact congrArg J.edge (Fin.ext hget)
      rw [heID]
      exact Or.inl ⟨rfl, rfl⟩

/-- The exclusion precondition of Split passes to every bucketed Grow child. -/
theorem grow_bucket_excludes {H J : Graph} {P : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count c : ℕ}
    (hH : H.IsValid) (hJ : J.IsValid) (hno : ¬ H.HasMinor J)
    (h : Wram.IsCompOff J (P : Set ℕ) count L N) (hc : c < count) :
    ¬ H.HasMinor (bucketPieceGraph J L N count c) :=
  fun hm => hno (hm.trans hH (grow_bucket_hasMinor hJ h hc))

end MinorDecomp

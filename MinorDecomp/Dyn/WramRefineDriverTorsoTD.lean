module

public import MinorDecomp.Dyn.WramRefinePrefProf
public import MinorDecomp.Dyn.WramRefineDFS2
import MinorDecomp.Wram.FastArithHook

/-!
# The torso of the closure as a tree decomposition, for `refRefine`

After the closure stage, `refRefine` has the torso of the closure `X` as a graph `G_c` on
`Fin |X|`, where the vertex `a` stands for `xToV[a]`, and the shallow stage gives a tree
decomposition `D_s` of `G_c`. Two later steps read this decomposition in other forms.

* The expanded decomposition that the graft takes must be a tree decomposition of the torso of `X`
  in the vertex names of `G`. `refMapTD_isRootedTD` moves a tree decomposition along a vertex map
  that keeps adjacency.
* The profiles of the nodes of the prefix (`refInitPrefProfs`) look up the edges of `G_c` in
  `D_s` (`TdEdgeLookupOk`). `refTdEdgeLookupOk` gives this lookup for an annotated
  decomposition stored at the node ids `nid` inside arrays of capacity `cap`.
* The profile rows that `refInitPrefProfs` writes are adjacency matrices of `G_c` on the bags of
  the prefix in the names of `G_c`. `refInducedAdjMat_map` turns them into adjacency matrices of
  the torso on the bags in the names of `G`, as the blockage search expects.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD
open scoped Classical

section RefTorsoTD

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The decomposition `D` with each bag mapped by `f`. -/
def refMapTD (D : RootedTD V) (f : ℕ → ℕ) : RootedTD V :=
  ⟨D.tree, fun t => (D.bag t).image f⟩

omit [Fintype V] [DecidableEq V] in
/-- **A tree decomposition moves along a vertex map.** If `f` maps `range N` one to one onto `X`
and keeps adjacency, then the bags of a tree decomposition of `(H, range N)`, mapped by `f`, form
a tree decomposition of `(T, X)`. The nodes whose bags hold `f a` are the nodes whose bags hold
`a`, since `f` is one to one on `range N`. -/
theorem refMapTD_isRootedTD {H T : SimpleGraph ℕ} {N : ℕ} {X : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD H (Finset.range N)) {f : ℕ → ℕ}
    (hinj : ∀ a < N, ∀ b < N, f a = f b → a = b)
    (hfX : ∀ a < N, f a ∈ X) (hXf : ∀ x ∈ X, ∃ a < N, f a = x)
    (hadj : ∀ a < N, ∀ b < N, H.Adj a b ↔ T.Adj (f a) (f b)) :
    (refMapTD D f).IsRootedTD T X := by
  obtain ⟨h1, h2, h3, h4⟩ := hD
  refine ⟨fun t u hu => ?_, fun x hx => ?_, fun u hu v hv huv => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    exact hfX a (Finset.mem_range.mp (h1 t ha))
  · obtain ⟨a, haN, rfl⟩ := hXf x hx
    obtain ⟨t, ht⟩ := h2 a (Finset.mem_range.mpr haN)
    exact ⟨t, Finset.mem_image_of_mem f ht⟩
  · obtain ⟨a, haN, rfl⟩ := hXf u hu
    obtain ⟨b, hbN, rfl⟩ := hXf v hv
    obtain ⟨t, hat, hbt⟩ := h3 a (Finset.mem_range.mpr haN) b (Finset.mem_range.mpr hbN)
      ((hadj a haN b hbN).mpr huv)
    exact ⟨t, Finset.mem_image_of_mem f hat, Finset.mem_image_of_mem f hbt⟩
  · obtain ⟨a, haN, rfl⟩ := hXf x hx
    have hset : {t : V | f a ∈ (refMapTD D f).bag t} = {t : V | a ∈ D.bag t} := by
      ext t
      simp only [Set.mem_ofPred_eq, refMapTD, Finset.mem_image]
      constructor
      · rintro ⟨b, hb, hfb⟩
        rwa [← hinj b (Finset.mem_range.mp (h1 t hb)) a haN hfb]
      · intro ha
        exact ⟨a, ha, rfl⟩
    change (D.tree.toSimpleGraph.induce {t : V | f a ∈ (refMapTD D f).bag t}).Connected
    rw [hset]
    exact h4 a (Finset.mem_range.mpr haN)

/-- **Edge lookup in a stored annotated decomposition.** The node `t` of `AT` is stored at the
id `nid t < cap` of flat arrays: its depth, bag size, bag row and edge matrix. With `top[w]` the
id of the top node of `w`, the lookup of `refLookupEdgeInTD` answers `H.Adj u v` for vertices
`u, v` of `H`. -/
theorem refTdEdgeLookupOk {cap B n : ℕ} {H : SimpleGraph ℕ} {VH : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD H VH) {nid : V → ℕ} (hnid : ∀ t, nid t < cap)
    (hB : ∀ t, (AT.bag t).card ≤ B)
    {topList depList blList bagFlat edgesFlat : List ℕ}
    (htop : ∀ w (hw : w ∈ VH), topList.getD w 0 = nid (AT.toRootedTD.topNode hAT.1 hw))
    (hdep : ∀ t, depList.getD (nid t) 0 = AT.tree.depth t)
    (hbl : ∀ t, blList.getD (nid t) 0 = (AT.bag t).card)
    (hbag : ∀ t, flatRow bagFlat B (nid t) = encodeBagRow B (AT.bag t))
    (hedges : ∀ t,
      flatRow edgesFlat (B * B) (nid t) = encodeClAdj B (bagFinGraph (AT.bag t) (AT.edges t)))
    {u v : ℕ} (hu : u ∈ VH) (hv : v ∈ VH) (hu_n : u < n) (hv_n : v < n) :
    TdEdgeLookupOk cap B n topList depList blList bagFlat edgesFlat H u v := by
  dsimp only [TdEdgeLookupOk]
  wr_set tuN := AT.toRootedTD.topNode hAT.1 hu
  wr_set tvN := AT.toRootedTD.topNode hAT.1 hv
  have htu_eq : topList.getD u 0 = nid tuN := htop u hu
  have htv_eq : topList.getD v 0 = nid tvN := htop v hv
  wr_set tN : V := if AT.tree.depth tuN < AT.tree.depth tvN then tvN else tuN
  have ht_eq : (if depList.getD (topList.getD u 0) 0 < depList.getD (topList.getD v 0) 0
      then topList.getD v 0 else topList.getD u 0) = nid tN := by
    rw [htu_eq, htv_eq, hdep tuN, hdep tvN]
    dsimp only [tN]; split_ifs <;> rfl
  rw [ht_eq]
  have hbt_eq : (flatRow bagFlat B (nid tN)).take (blList.getD (nid tN) 0) =
      (AT.bag tN).sort (· ≤ ·) := by
    rw [hbag tN, hbl tN, encodeBagRow, List.take_append_of_le_length (by rw [Finset.length_sort])]
    rw [show (AT.bag tN).card = ((AT.bag tN).sort (· ≤ ·)).length from (Finset.length_sort _).symm,
      List.take_length]
  have hbt_len : ((AT.bag tN).sort (· ≤ ·)).length = (AT.bag tN).card := Finset.length_sort _
  refine ⟨hu_n, hv_n, by rw [htu_eq]; exact hnid tuN, by rw [htv_eq]; exact hnid tvN,
    by rw [hbl tN]; exact hB tN, ?_, ?_⟩
  · rintro ⟨hiu, hiv⟩
    rw [hbt_eq] at hiu hiv ⊢
    have hu_mem : u ∈ AT.bag tN := (Finset.mem_sort _).mp (List.idxOf_lt_length_iff.mp hiu)
    have hv_mem : v ∈ AT.bag tN := (Finset.mem_sort _).mp (List.idxOf_lt_length_iff.mp hiv)
    have hcard_fg : (bagFinGraph (AT.bag tN) (AT.edges tN)).verts.card ≤ B := hB tN
    have hiu' : ((AT.bag tN).sort (· ≤ ·)).idxOf u <
        (bagFinGraph (AT.bag tN) (AT.edges tN)).verts.card := by
      simpa [bagFinGraph, hbt_len] using hiu
    have hiv' : ((AT.bag tN).sort (· ≤ ·)).idxOf v <
        (bagFinGraph (AT.bag tN) (AT.edges tN)).verts.card := by
      simpa [bagFinGraph, hbt_len] using hiv
    rw [hedges tN, encodeClAdj_getD_lt hcard_fg hiu' hiv']
    have hgu :
        ((AT.bag tN).sort (· ≤ ·)).getD (((AT.bag tN).sort (· ≤ ·)).idxOf u) 0 = u := by
      rw [List.getD_eq_getElem _ 0 hiu, List.getElem_idxOf]
    have hgv :
        ((AT.bag tN).sort (· ≤ ·)).getD (((AT.bag tN).sort (· ≤ ·)).idxOf v) 0 = v := by
      rw [List.getD_eq_getElem _ 0 hiv, List.getElem_idxOf]
    change (if (bagFinGraph (AT.bag tN) (AT.edges tN)).toSimpleGraph.Adj
        (((AT.bag tN).sort (· ≤ ·)).getD (((AT.bag tN).sort (· ≤ ·)).idxOf u) 0)
        (((AT.bag tN).sort (· ≤ ·)).getD (((AT.bag tN).sort (· ≤ ·)).idxOf v) 0) then 1 else 0) =
      if H.Adj u v then 1 else 0
    rw [hgu, hgv]
    apply if_congr _ rfl rfl
    constructor
    · intro hadj
      have hedge : s(u, v) ∈ AT.edges tN := (Finset.mem_filter.mp hadj.2.2.2).1
      obtain ⟨a, _, b, _, _, _, hab, hsym, _⟩ := (hAT.2 tN s(u, v)).mp hedge
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
    · intro hadj
      have htspec := AT.toRootedTD.topEdgeNode_spec hAT.1 hu hv hadj
      wr_set te := AT.toRootedTD.topEdgeNode hAT.1 hu hv
      have hanc_u : AT.tree.Ancestor tuN te :=
        AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hu htspec.1.1
      have hanc_v : AT.tree.Ancestor tvN te :=
        AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hv htspec.1.2
      have hanc_te_tN : AT.tree.Ancestor te tN := htspec.2 tN hu_mem hv_mem
      have hdep_u := AT.tree.depth_le_of_ancestor hanc_u
      have hdep_v := AT.tree.depth_le_of_ancestor hanc_v
      have hdep_t : AT.tree.depth tN ≤ AT.tree.depth te := by
        dsimp only [tN]; split_ifs <;> wr_omega
      have hdep_e := AT.tree.depth_le_of_ancestor hanc_te_tN
      have hte_eq : te = tN := AT.tree.eq_of_ancestor_of_depth_eq hanc_te_tN (by wr_omega)
      have hedge : s(u, v) ∈ AT.edges tN :=
        (hAT.2 tN s(u, v)).mpr ⟨u, hu, v, hv, hu, hv, hadj, rfl, hte_eq⟩
      refine ⟨H.ne_of_adj hadj, hu_mem, hv_mem, Finset.mem_filter.mpr ⟨hedge, ?_, ?_⟩⟩
      · simpa [Sym2.mk_isDiag_iff] using H.ne_of_adj hadj
      · intro w hw; simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
  · intro hadj
    rw [hbt_eq]
    have htspec := AT.toRootedTD.topEdgeNode_spec hAT.1 hu hv hadj
    wr_set te := AT.toRootedTD.topEdgeNode hAT.1 hu hv
    have hanc_u : AT.tree.Ancestor tuN te :=
      AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hu htspec.1.1
    have hanc_v : AT.tree.Ancestor tvN te :=
      AT.toRootedTD.topNode_ancestor_of_mem_bag hAT.1 hv htspec.1.2
    have hcomp := AT.tree.ancestor_total hanc_u hanc_v
    have hmem_both : u ∈ AT.bag tN ∧ v ∈ AT.bag tN := by
      rcases hcomp with huv | hvu
      · have hduv := AT.tree.depth_le_of_ancestor huv
        by_cases hlt : AT.tree.depth tuN < AT.tree.depth tvN
        · have ht_tv : tN = tvN := by dsimp only [tN]; simp only [hlt, ↓reduceIte]
          rw [ht_tv]
          exact ⟨AT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hAT.1 hu huv hanc_v htspec.1.1,
                 AT.toRootedTD.topNode_mem_bag hAT.1 hv⟩
        · have heq : tuN = tvN := AT.tree.eq_of_ancestor_of_depth_eq huv (by wr_omega)
          have ht_tu : tN = tuN := by dsimp only [tN]; simp only [hlt, ↓reduceIte]
          rw [ht_tu]
          exact ⟨AT.toRootedTD.topNode_mem_bag hAT.1 hu,
            heq ▸ AT.toRootedTD.topNode_mem_bag hAT.1 hv⟩
      · have hdvu := AT.tree.depth_le_of_ancestor hvu
        have hnot : ¬ AT.tree.depth tuN < AT.tree.depth tvN := by wr_omega
        have ht_tu : tN = tuN := by dsimp only [tN]; simp only [hnot, ↓reduceIte]
        rw [ht_tu]
        exact ⟨AT.toRootedTD.topNode_mem_bag hAT.1 hu,
               AT.toRootedTD.mem_bag_of_ancestor_of_mem_bag hAT.1 hv hvu hanc_u htspec.1.2⟩
    exact ⟨List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr hmem_both.1),
           List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr hmem_both.2)⟩

/-- **Profile rows move along a vertex map.** If `f` keeps adjacency on the vertices of `L`, the
adjacency matrix of `H'` on `L` mapped by `f` is the adjacency matrix of `H` on `L`. -/
lemma refInducedAdjMat_map {H H' : SimpleGraph ℕ} {L : List ℕ} {f : ℕ → ℕ}
    (hadj : ∀ u ∈ L, ∀ v ∈ L, H'.Adj (f u) (f v) ↔ H.Adj u v) :
    inducedAdjMat H' (L.map f) = inducedAdjMat H L := by
  unfold inducedAdjMat
  rw [List.length_map]
  apply encodeBoolMat_congr
  intro i hi j hj
  rw [List.getD_eq_getElem _ 0 (by rw [List.length_map]; exact hi),
    List.getD_eq_getElem _ 0 (by rw [List.length_map]; exact hj), List.getElem_map,
    List.getElem_map, List.getD_eq_getElem _ 0 hi, List.getD_eq_getElem _ 0 hj]
  exact decide_eq_decide.mpr (hadj _ (List.getElem_mem hi) _ (List.getElem_mem hj))

end RefTorsoTD

end MinorDecomp.Dyn

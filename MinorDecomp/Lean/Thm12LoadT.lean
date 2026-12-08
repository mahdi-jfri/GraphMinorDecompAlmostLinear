module

public import MinorDecomp.Lean.Thm12Restrict
public import MinorDecomp.Lean.BodlLiftLoad
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: the decomposition without the vertices without edges, loaded

`thLoadT` reads `T` from `T.encode` and writes what Main Lemma 4.2 (`thTdsBuild`) reads for
`D = stripT G T`: the bags of `D` as adjacency arrays (`thRestrict`), and the tree of `D` (the tree
of `T`) as incidence lists (Lemma 3.7 on the tree as a graph), as `tdLoad` does for `T`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The words of `thLoadT`: the bag arrays of `T` (the bags of `stripT G T` are not longer),
the tree as a graph, and its incidence lists. -/
abbrev thLoadZ (T : TreeDecomp) : ℕ :=
  (T.k + 1) + start (bagFn T.bags) T.k + (1 + (T.treeEdges.length + T.treeEdges.length + 1)) +
    (T.k + 1 + (T.treeEdges.length + T.treeEdges.length) +
      (T.treeEdges.length + T.treeEdges.length))

/-- Load `D = stripT G T` from `T.encode` at `dd`, with the offsets of the incidence lists of `G`
at `off` and the names `ψ` at `ps`, into the zero area at `W`. Returns the place of the incidence
lists of the tree. -/
wram_def thLoadT (rsP cp ibd : ℕ) (dd, off, ps, W) {
  K := mem[dd]
  p := rsP(dd, K, off, ps, W, W + K + 1)
  S := mem[W + K]
  X := W + K + 1 + S
  m := mem[dd + p]
  mem[X] := K
  z := cp(dd + p, X + 1, m + m + 1)
  h := X + 1 + (m + m + 1)
  z := ibd(X, h)
  return h
}

/-- The spec of `thLoadT`. Post: the bags of `D = stripT G T` as adjacency arrays at `W`, and the
incidence lists of the tree of `D` at the result `h`. -/
def thLoadTSpec (w : ℕ) : Spec (Graph × TreeDecomp) where
  pre := fun (G, T) args => ⨆ (dd : ℕ) (off : ℕ) (ps : ℕ) (W : ℕ),
    ⌜args = [dd, off, ps, W] ∧ G.IsSimple ∧ T.IsTreeDecomposition G ∧ 1 ≤ G.m ∧
      dd + T.encode.length < 2 ^ w ∧ off + G.n + 1 < 2 ^ w ∧ ps + G.n < 2 ^ w ∧
      W + thLoadZ T < 2 ^ w⌝ *
    Assn.list dd T.encode * Assn.list off (offsets G.n (incNbrList G)) *
      Assn.list ps (elPsiL G.n (isoList G)) * Assn.list W (List.replicate (thLoadZ T) 0)
  post := fun (G, T) args r => ⨆ (dd : ℕ) (off : ℕ) (ps : ℕ) (W : ℕ),
    ⌜args = [dd, off, ps, W] ∧
      r = W + T.k + 1 + start (cliqBags (stripT G T)) T.k + 1 +
        (T.treeEdges.length + T.treeEdges.length + 1)⌝ *
    Assn.list dd T.encode * Assn.list off (offsets G.n (incNbrList G)) *
      Assn.list ps (elPsiL G.n (isoList G)) *
      Assn.adj W (W + T.k + 1) T.k (cliqBags (stripT G T)) *
      Assn.adj r (r + T.k + 1) T.k (incNbrList (bdTreeGraph (stripT G T))) * Assn.gc

/-- The cost of `thLoadT`. -/
def thLoadTCost (T : TreeDecomp) : ℕ := 400 * T.encode.length + 400

/-- The bags of `stripT G T` are not longer than the bags of `T`. -/
lemma start_cliqBags_stripT_le (G : Graph) (T : TreeDecomp) (t : ℕ) :
    start (cliqBags (stripT G T)) t ≤ start (bagFn T.bags) t := by
  induction t with
  | zero => simp [start_zero]
  | succ t ih =>
    rw [start_succ, start_succ]
    have : (cliqBags (stripT G T) t).length ≤ (bagFn T.bags t).length := by
      simp only [cliqBags, bagFn, stripT_bags, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases T.bags[t]? with
      | none => simp
      | some b => simpa using length_fbList_le _ _ b
    wr_omega

set_option maxHeartbeats 2000000 in
theorem thLoadT_meets {w : ℕ} {p : Program} {f rsP cp ibd : ℕ}
    (hp : p.procs[f]? = some (thLoadT rsP cp ibd))
    (hrs : Meets w p rsP ((thRestrictSpec w).withCost fun x _ =>
      110 * (encLists x.ls).length + 40))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hibd : Meets w p ibd ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m)) :
    Meets w p f ((thLoadTSpec w).withCost fun x _ => thLoadTCost x.2) := by
  sep_enter ⟨G, T⟩ with hG hT hm hdd hoff hps hW
  have hD : (stripT G T).IsTreeDecomposition (stripG G 0) := stripT_isTreeDecomposition hG hT hm
  have hK : T.k = T.bags.length := rfl
  have hEn : T.encode = encLists T.bags ++ encPairs T.treeEdges := rfl
  have hEl : (encLists T.bags).length = 1 + (T.bags.flatMap encList).length := by
    simp [encLists]; wr_omega
  have hSK := start_bagFn_take T.bags (le_refl T.bags.length)
  rw [List.take_length] at hSK
  have hP := length_encPairs T.treeEdges
  have hELen : T.encode.length = (encLists T.bags).length + (encPairs T.treeEdges).length := by
    rw [hEn, List.length_append]
  have hSD := start_cliqBags_stripT_le G T T.k
  have hbo : ∀ b ∈ T.bags, ∀ v ∈ b, v < G.n := by
    intro b hb v hv
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hb
    exact hT.2.2.2.2.1 ⟨t, ht⟩ v (by simp [TreeDecomp.bag, List.getD_eq_getElem?_getD, ht, hv])
  have hpsl : G.n ≤ (elPsiL G.n (isoList G)).length := by rw [length_elPsiL]
  have hcb : start (cliqBags (stripT G T)) T.k = start (bagFn (T.bags.map
      (fbList (incNbrList G) (elPsiL G.n (isoList G))))) T.bags.length := rfl
  rw [hcb] at hSD
  simp only [thLoadZ] at hW
  have hTn : (bdTreeGraph (stripT G T)).n = T.bags.length := by
    simp [bdTreeGraph, stripT, TreeDecomp.k]
  have hTm : (bdTreeGraph (stripT G T)).m = T.treeEdges.length := rfl
  -- the zero area: the bag arrays, the tree as a graph, its incidence lists, and the rest
  sep_apply (show Assn.list W (List.replicate (thLoadZ T) 0) =
      Assn.list W (List.replicate (T.bags.length + 1) 0) *
      Assn.list (W + T.bags.length + 1) (List.replicate (start (bagFn (T.bags.map
        (fbList (incNbrList G) (elPsiL G.n (isoList G))))) T.bags.length) 0) *
      Assn.list (W + T.bags.length + 1 + start (bagFn (T.bags.map
        (fbList (incNbrList G) (elPsiL G.n (isoList G))))) T.bags.length) (List.replicate 1 0) *
      Assn.list (W + T.bags.length + 1 + start (bagFn (T.bags.map
        (fbList (incNbrList G) (elPsiL G.n (isoList G))))) T.bags.length + 1)
        (List.replicate (T.treeEdges.length + T.treeEdges.length + 1) 0) *
      Assn.list (W + T.bags.length + 1 + start (bagFn (T.bags.map
        (fbList (incNbrList G) (elPsiL G.n (isoList G))))) T.bags.length + 1 +
          (T.treeEdges.length + T.treeEdges.length + 1))
        (List.replicate (T.bags.length + 1 + (T.treeEdges.length + T.treeEdges.length) +
          (T.treeEdges.length + T.treeEdges.length) + 0) 0) *
      Assn.list (W + T.bags.length + 1 + start (bagFn (T.bags.map
        (fbList (incNbrList G) (elPsiL G.n (isoList G))))) T.bags.length + 1 +
          (T.treeEdges.length + T.treeEdges.length + 1) + (T.bags.length + 1 +
          (T.treeEdges.length + T.treeEdges.length) + (T.treeEdges.length + T.treeEdges.length)))
        (List.replicate (start (bagFn T.bags) T.k - start (bagFn (T.bags.map
          (fbList (incNbrList G) (elPsiL G.n (isoList G))))) T.bags.length) 0) by
    rw [show thLoadZ T = (T.bags.length + 1) + start (bagFn (T.bags.map
        (fbList (incNbrList G) (elPsiL G.n (isoList G))))) T.bags.length + 1 +
        (T.treeEdges.length + T.treeEdges.length + 1) +
        (T.bags.length + 1 + (T.treeEdges.length + T.treeEdges.length) +
          (T.treeEdges.length + T.treeEdges.length) + 0) + (start (bagFn T.bags) T.k -
        start (bagFn (T.bags.map (fbList (incNbrList G) (elPsiL G.n (isoList G)))))
          T.bags.length) by simp only [thLoadZ, hK] at hSD ⊢; wr_omega]
    simp only [List.replicate_add, Assn.list_append, List.length_append, List.length_replicate]
    rw [show W + (T.bags.length + 1) = W + T.bags.length + 1 by wr_omega]
    ac_rfl)
  rw [hEn]
  have hK0 : (encLists T.bags ++ encPairs T.treeEdges)[0]'(by simp [encLists]) =
      T.bags.length := by simp [encLists]
  sep_step
  rw [hK0] at hK_1
  subst hK_1
  rw [hK]
  simp only [hK] at hW hSD
  have hbb : W + T.bags.length + 1 + start (bagFn (RsIn.out ⟨T.bags, encPairs T.treeEdges,
      incNbrList G, G.n, elPsiL G.n (isoList G)⟩)) T.bags.length < 2 ^ w := by
    show W + T.bags.length + 1 + start (bagFn (T.bags.map (fbList (incNbrList G)
      (elPsiL G.n (isoList G))))) T.bags.length < 2 ^ w
    wr_omega
  -- the bags of `stripT G T`
  sep_step from (⟨T.bags, encPairs T.treeEdges, incNbrList G, G.n,
    elPsiL G.n (isoList G)⟩ : RsIn)
  subst hp_1
  sep_apply (adj_eq W (W + T.bags.length + 1) T.bags.length (bagFn (T.bags.map
    (fbList (incNbrList G) (elPsiL G.n (isoList G)))))).symm
  have hlo := length_offsets T.bags.length (bagFn (T.bags.map
    (fbList (incNbrList G) (elPsiL G.n (isoList G)))))
  have hO : (offsets T.bags.length (bagFn (T.bags.map
      (fbList (incNbrList G) (elPsiL G.n (isoList G))))))[T.bags.length]'(by wr_omega) =
      start (bagFn (T.bags.map (fbList (incNbrList G) (elPsiL G.n (isoList G)))))
        T.bags.length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (le_refl _)]
  sep_step
  rw [hO] at hS
  subst hS
  sep_step
  subst hX
  have hm0 : (encLists T.bags ++ encPairs T.treeEdges)[(encLists T.bags).length]'(by
      simp [encPairs]) = T.treeEdges.length := by
    rw [List.getElem_append_right (by simp)]; simp [encPairs]
  sep_step
  rw [hm0] at hm_1
  subst hm_1
  sep_step
  -- the tree as a graph
  sep_apply Assn.list_append dd (encLists T.bags) (encPairs T.treeEdges)
  sep_step from ((encPairs T.treeEdges,
    List.replicate (T.treeEdges.length + T.treeEdges.length + 1) 0) : List ℕ × List ℕ)
  have hXe : Assn.list (W + T.bags.length + 1 + start (bagFn (T.bags.map
        (fbList (incNbrList G) (elPsiL G.n (isoList G))))) T.bags.length)
        ((List.replicate 1 0).set 0 T.bags.length) *
      Assn.list (W + T.bags.length + 1 + start (bagFn (T.bags.map
        (fbList (incNbrList G) (elPsiL G.n (isoList G))))) T.bags.length + 1)
        (encPairs T.treeEdges) =
      Assn.list (W + T.bags.length + 1 + start (bagFn (T.bags.map
        (fbList (incNbrList G) (elPsiL G.n (isoList G))))) T.bags.length)
        (bdTreeGraph (stripT G T)).encode := by
    simp [Graph.encode, bdTreeGraph, TreeDecomp.k, stripT]
  sep_apply hXe
  sep_apply (Assn.list_append dd (encLists T.bags) (encPairs T.treeEdges)).symm
  sep_step
  subst hh
  rw [show T.bags.length + 1 + (T.treeEdges.length + T.treeEdges.length) +
      (T.treeEdges.length + T.treeEdges.length) + 0 =
    (bdTreeGraph (stripT G T)).n + 1 + ((bdTreeGraph (stripT G T)).m +
      (bdTreeGraph (stripT G T)).m) + ((bdTreeGraph (stripT G T)).m +
      (bdTreeGraph (stripT G T)).m) + 0 by simp [bdTreeGraph, stripT, TreeDecomp.k, Graph.m]]
  refine SE.tl_tank_at 1 _ _ rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  have hTGv : (bdTreeGraph (stripT G T)).IsValid := (treeGraph_isSimple hD).1
  sep_step from ((bdTreeGraph (stripT G T), 0) : Graph × ℕ)
  simp only [incAssn_eq]
  sep_apply adj_eq W (W + T.bags.length + 1) T.bags.length (bagFn (T.bags.map
    (fbList (incNbrList G) (elPsiL G.n (isoList G)))))
  rw [show Assn.adj W (W + T.bags.length + 1) T.bags.length (bagFn (T.bags.map
      (fbList (incNbrList G) (elPsiL G.n (isoList G))))) =
    Assn.adj W (W + T.k + 1) T.k (cliqBags (stripT G T)) from rfl]
  rw [show (bdTreeGraph (stripT G T)).n = T.k from hTn, ← hEn]
  sep_step
  all_goals first
    | wr_omega
    | (simp only [thLoadTCost, incBuildCost, hTn, hTm]; wr_omega)

end MinorDecomp

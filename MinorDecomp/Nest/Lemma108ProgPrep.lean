module

public import MinorDecomp.Nest.Lemma108Prog
public import MinorDecomp.Surface.LetterAlgo
public import MinorDecomp.Nest.Lemma107Layers
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The entry `prepEntry` of the program of Lemma 10.8

Before each split, the program of Lemma 10.2 asks the program of Lemma 10.8 for the input of the
restriction test of Lemma 10.4 at the current node (`prepEntrySpec`): the society, its graph, the
mask of the inner graph of cycle `6u + 10`, the edges of the radial paths `x, …, x + u - 1` of each
boundary, the mask of the society vertices to delete and the ends `X` of these radial paths, where
`u = t / 32`. The state is the standard encoding of the banked cylinder (`l108State`), so each of
these is a part of the encoding, or is read from parts of it.

* `l108RedEdges`, `l108BlueEdges`, `l108RedEnds`, `l108BlueEnds`: the parts of the encoding of a
  banked cylinder that hold the edges and the first vertices of the radial paths of the two
  boundaries.
* `l108_cropInput`: these lists, with the mask of cycle `6u + 10` and the mask of the society
  vertices to delete, are a restriction input (`IsNodeCropInput`). The edges of the radial paths are
  distinct, since the radial paths are paths and have no vertex in common, so there are at most
  `|E(G)|` of them.
* `l108Slice`: copy the parts `i, …, j - 1` of a list of parts in memory.
* `l108SocGraph`, `l108MaskRays`, `l108EndsDel`: three parts of the entry. The first copies the
  society and the graph, the second the mask of cycle `6u + 10` and the edges of the radial paths,
  and the third writes the ends `X` and the mask of the society vertices to delete.
* `l108Prep`: the entry, and `l108Prep_meets`: it meets `prepEntrySpec` in time and memory
  `lemma108Tprep (p, B) s = 300 s + 500`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The parts of the encoding of a banked cylinder -/

namespace BankedCylinder

variable {S : Society} {t : ℕ} (cyl : BankedCylinder S t)

/-- The parts of the standard encoding of a banked cylinder. -/
noncomputable abbrev l108Parts : List (List ℕ) :=
  cylParts cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials

theorem l108Parts_length : cyl.l108Parts.length = 9 + 5 * t + cyl.R.cells.length := by
  rw [cylParts_length]; ring

/-- Radial path `i` of the first `t / 2` is red radial path `i`. -/
theorem allRadials_red (i : Fin (t / 2)) :
    cyl.allRadials ⟨i.1, by have := i.2; wr_omega⟩ = cyl.red i := by
  simp [allRadials, i.2]

/-- Radial path `t / 2 + j` is blue radial path `j`. -/
theorem allRadials_blue (j : Fin (t / 2)) :
    cyl.allRadials ⟨t / 2 + j.1, by have := j.2; have := cyl.ht_even; wr_omega⟩ = cyl.blue j := by
  simp only [allRadials, show ¬ (t / 2 + j.1 < t / 2) by wr_omega, dite_false]
  congr 1
  ext
  simp

theorem red_isPath (i : Fin (t / 2)) :
    (cyl.red i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
  (cyl.hred_orth i).1.1

theorem blue_isPath (j : Fin (t / 2)) :
    (cyl.blue j).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} :=
  (cyl.hblue_orth j).1.1

end BankedCylinder

/-- The edges of the red radial paths `x, …, x + u - 1`, one after another. -/
noncomputable def l108RedEdges {S : Society} {t : ℕ} (cyl : BankedCylinder S t) (x u : ℕ)
    (h : x + u ≤ t / 2) : List ℕ :=
  (List.ofFn fun i : Fin u => (cyl.red ⟨x + i.1, by wr_omega⟩).edges).flatten

/-- The edges of the blue radial paths `x, …, x + u - 1`, one after another. -/
noncomputable def l108BlueEdges {S : Society} {t : ℕ} (cyl : BankedCylinder S t) (x u : ℕ)
    (h : x + u ≤ t / 2) : List ℕ :=
  (List.ofFn fun j : Fin u => (cyl.blue ⟨x + j.1, by wr_omega⟩).edges).flatten

/-- The first vertices of the red radial paths `x, …, x + u - 1`. -/
noncomputable def l108RedEnds {S : Society} {t : ℕ} (cyl : BankedCylinder S t) (x u : ℕ)
    (h : x + u ≤ t / 2) : List ℕ :=
  List.ofFn fun i : Fin u => (cyl.red ⟨x + i.1, by wr_omega⟩).first

/-- The first vertices of the blue radial paths `x, …, x + u - 1`. -/
noncomputable def l108BlueEnds {S : Society} {t : ℕ} (cyl : BankedCylinder S t) (x u : ℕ)
    (h : x + u ≤ t / 2) : List ℕ :=
  List.ofFn fun j : Fin u => (cyl.blue ⟨x + j.1, by wr_omega⟩).first

section Parts

variable {S : Society} {t : ℕ} (cyl : BankedCylinder S t)

private theorem headD_eq_getD' (l : List ℕ) : l.headD 0 = l.getD 0 0 := by
  cases l <;> rfl

/-- The parts `9 + 3t + x, …` of the encoding are the edges of the red radial paths from `x` on. -/
theorem l108_red_slice {x u : ℕ} (h : x + u ≤ t / 2) :
    ((cyl.l108Parts.drop (9 + 3 * t + x)).take u).flatten = l108RedEdges cyl x u h := by
  unfold l108RedEdges
  congr 1
  apply List.ext_getElem
  · simp [BankedCylinder.l108Parts_length]; wr_omega
  · intro i h1 h2
    have hi : i < u := by simpa using h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rw [← List.getD_eq_getElem _ []]
    have hk := cylParts_getD_rayEdges cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials
      ⟨x + i, by wr_omega⟩
    rw [show 9 + 2 * t + t + (x + i) = 9 + 3 * t + x + i by ring] at hk
    rw [hk, cyl.allRadials_red ⟨x + i, by wr_omega⟩]

/-- The parts `9 + 3t + t / 2 + x, …` of the encoding are the edges of the blue radial paths from
`x` on. -/
theorem l108_blue_slice {x u : ℕ} (h : x + u ≤ t / 2) :
    ((cyl.l108Parts.drop (9 + 3 * t + t / 2 + x)).take u).flatten = l108BlueEdges cyl x u h := by
  unfold l108BlueEdges
  have hte := cyl.ht_even
  congr 1
  apply List.ext_getElem
  · simp [BankedCylinder.l108Parts_length]; wr_omega
  · intro j h1 h2
    have hj : j < u := by simpa using h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rw [← List.getD_eq_getElem _ []]
    have hk := cylParts_getD_rayEdges cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials
      ⟨t / 2 + (x + j), by wr_omega⟩
    rw [show 9 + 2 * t + t + (t / 2 + (x + j)) = 9 + 3 * t + t / 2 + x + j by ring] at hk
    rw [hk, cyl.allRadials_blue ⟨x + j, by wr_omega⟩]

/-- The ends of the red radial paths from `x` on, read through the starts of their vertex parts. -/
theorem l108_red_ends {x u : ℕ} (h : x + u ≤ t / 2) :
    endsWords (encodeBankedCylinder cyl) (10 + 2 * t + x) u = l108RedEnds cyl x u h := by
  apply List.ext_getElem
  · simp [endsWords, l108RedEnds]
  · intro j h1 h2
    have hj : j < u := by simpa [endsWords] using h1
    have hv := cylParts_getD_rayVerts cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials
      ⟨x + j, by wr_omega⟩
    rw [cyl.allRadials_red ⟨x + j, by wr_omega⟩] at hv
    have hne : (cyl.red ⟨x + j, by wr_omega⟩).verts ≠ [] := (cyl.red_isPath _).1
    simp only [endsWords, l108RedEnds, List.getElem_ofFn]
    rw [show 10 + 2 * t + x + j = (9 + 2 * t + (x + j)) + 1 by ring]
    unfold encodeBankedCylinder
    rw [encodeCylinder_start cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials (by wr_omega),
      ← Nat.add_zero (partStart _ (9 + 2 * t + (x + j))),
      encodeCylinder_word cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials (by wr_omega)
        (by rw [hv]; exact List.length_pos_iff.mpr hne), hv, Path.first, headD_eq_getD']

/-- The ends of the blue radial paths from `x` on, read through the starts of their vertex parts. -/
theorem l108_blue_ends {x u : ℕ} (h : x + u ≤ t / 2) :
    endsWords (encodeBankedCylinder cyl) (10 + 2 * t + t / 2 + x) u = l108BlueEnds cyl x u h := by
  have hte := cyl.ht_even
  apply List.ext_getElem
  · simp [endsWords, l108BlueEnds]
  · intro j h1 h2
    have hj : j < u := by simpa [endsWords] using h1
    have hv := cylParts_getD_rayVerts cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials
      ⟨t / 2 + (x + j), by wr_omega⟩
    rw [cyl.allRadials_blue ⟨x + j, by wr_omega⟩] at hv
    have hne : (cyl.blue ⟨x + j, by wr_omega⟩).verts ≠ [] := (cyl.blue_isPath _).1
    simp only [endsWords, l108BlueEnds, List.getElem_ofFn]
    rw [show 10 + 2 * t + t / 2 + x + j = (9 + 2 * t + (t / 2 + (x + j))) + 1 by ring]
    unfold encodeBankedCylinder
    rw [encodeCylinder_start cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials (by wr_omega),
      ← Nat.add_zero (partStart _ (9 + 2 * t + (t / 2 + (x + j)))),
      encodeCylinder_word cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials (by wr_omega)
        (by rw [hv]; exact List.length_pos_iff.mpr hne), hv, Path.first, headD_eq_getD']

end Parts

/-! ## The restriction input -/

/-- An edge of a path has its first end on the path. -/
theorem l108_edge_mem_verts {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E) {e : ℕ}
    (he : e ∈ P.edges) : ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ P.verts := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨hlt, _, hJ⟩ := hP.2.2.2.2 ⟨i, hi⟩
  have hEL := hP.2.2.1
  refine ⟨hlt, ?_⟩
  rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩
  · have h1' : (G.edge ⟨P.edges[i], hlt⟩).1 = P.verts.getD i 0 := h1
    rw [h1', List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  · have h1' : (G.edge ⟨P.edges[i], hlt⟩).1 = P.verts.getD (i + 1) 0 := h1
    rw [h1', List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _

/-- Two paths with no common vertex have no common edge. -/
theorem l108_edges_disjoint {G : Graph} {V E : Set ℕ} {P₁ P₂ : Path} (h₁ : P₁.IsPathIn G V E)
    (h₂ : P₂.IsPathIn G V E) (hd : Disjoint {v | v ∈ P₁.verts} {v | v ∈ P₂.verts}) {e : ℕ}
    (he₁ : e ∈ P₁.edges) (he₂ : e ∈ P₂.edges) : False := by
  obtain ⟨h, hv₁⟩ := l108_edge_mem_verts h₁ he₁
  obtain ⟨_, hv₂⟩ := l108_edge_mem_verts h₂ he₂
  exact Set.disjoint_left.mp hd (show (G.edge ⟨e, h⟩).1 ∈ {v | v ∈ P₁.verts} from hv₁) hv₂

/-- A list of distinct numbers below `m` has at most `m` entries. -/
theorem l108_length_le_of_nodup {l : List ℕ} {m : ℕ} (hl : l.Nodup) (hm : ∀ e ∈ l, e < m) :
    l.length ≤ m := by
  rw [← List.toFinset_card_of_nodup hl]
  calc l.toFinset.card ≤ (Finset.range m).card :=
        Finset.card_le_card fun e he => Finset.mem_range.mpr (hm e (List.mem_toFinset.mp he))
    _ = m := Finset.card_range m

/-- Word `v` of the mask of the society vertices to delete. -/
theorem l108_delWords_getD {n v : ℕ} {sites X : List ℕ} (hv : v < n) :
    (delWords n sites X).getD v 0 = if v ∈ sites ∧ v ∉ X then 1 else 0 := by
  unfold delWords
  rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_ofFn]

section Crop

variable {S : Society} {t : ℕ} (cyl : BankedCylinder S t)

/-- The edges of the radial paths `x, …, x + u - 1` of both boundaries are distinct. -/
theorem l108_rayEdges_nodup {x u : ℕ} (h : x + u ≤ t / 2) :
    (l108RedEdges cyl x u h ++ l108BlueEdges cyl x u h).Nodup := by
  unfold l108RedEdges l108BlueEdges
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.nodup_flatten.mpr ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact path_edges_nodup (cyl.red_isPath _)
    · refine List.pairwise_ofFn.mpr fun i j hij e he₁ he₂ => ?_
      exact l108_edges_disjoint (cyl.red_isPath _) (cyl.red_isPath _)
        (cyl.hred_disj _ _ (by intro heq; simp [Fin.ext_iff] at heq; wr_omega)) he₁ he₂
  · refine List.nodup_flatten.mpr ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact path_edges_nodup (cyl.blue_isPath _)
    · refine List.pairwise_ofFn.mpr fun i j hij e he₁ he₂ => ?_
      exact l108_edges_disjoint (cyl.blue_isPath _) (cyl.blue_isPath _)
        (cyl.hblue_disj _ _ (by intro heq; simp [Fin.ext_iff] at heq; wr_omega)) he₁ he₂
  · intro a ha b hb hab
    subst hab
    obtain ⟨l₁, hl₁, ha₁⟩ := List.mem_flatten.mp ha
    obtain ⟨l₂, hl₂, ha₂⟩ := List.mem_flatten.mp hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl₁
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl₂
    exact l108_edges_disjoint (cyl.red_isPath _) (cyl.blue_isPath _) (cyl.hred_blue_disj _ _)
      ha₁ ha₂

/-- **The restriction input of a node.** The mask of cycle `6u + 10`, the edges of the radial paths
`x, …, x + u - 1` of both boundaries, the mask of the society vertices that are not ends of these
radial paths, and these ends form the restriction input of `prepEntrySpec`. -/
theorem l108_cropInput (_hS : S.IsValid) {x u : ℕ} (hxu : x + u ≤ t / 2) (h6u : 6 * u + 13 ≤ t) :
    IsNodeCropInput cyl x u hxu h6u
      (cyl.T.innerMask cyl.arcChoice (cyl.T.fullTrace cyl.hR
        (cyl.hN.grounded ⟨6 * u + 10, by wr_omega⟩) (cyl.hN.avoids_center ⟨6 * u + 10, by wr_omega⟩)))
      (l108RedEdges cyl x u hxu ++ l108BlueEdges cyl x u hxu)
      (delWords S.graph.n S.sites (l108RedEnds cyl x u hxu ++ l108BlueEnds cyl x u hxu))
      (l108RedEnds cyl x u hxu ++ l108BlueEnds cyl x u hxu) := by
  refine ⟨TracedMap.innerMask_length _ _ _, by simp [delWords], ?_, rfl,
    fun e he => TracedMap.innerMask_getD_ne_zero _ _ _ he, ?_, ?_, ?_, ?_, ?_⟩
  · refine l108_length_le_of_nodup (l108_rayEdges_nodup cyl hxu) fun e he => ?_
    rcases List.mem_append.mp he with he | he
    · obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact (l108_edge_mem_verts (cyl.red_isPath _) hel).1
    · obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact (l108_edge_mem_verts (cyl.blue_isPath _) hel).1
  · intro i e he
    exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, he⟩)
  · intro j e he
    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, he⟩)
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact Or.inl ⟨i, hel⟩
    · obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      exact Or.inr ⟨j, hel⟩
  · intro v hv hvX
    rw [l108_delWords_getD hv, ite_eq_left hvX]
    exact one_ne_zero
  · intro v hv hne
    rw [l108_delWords_getD hv] at hne
    split_ifs at hne with h
    · exact h
    · exact absurd rfl hne

end Crop

/-! ## Copying a slice of parts -/

/-- Copy the parts `i, …, j - 1` of the parts written at `st` to `dst`, and return the end of the
copy. -/
wram_def l108Slice (copyP : ℕ) (st, i, j, dst) {
  a := mem[st + i + 1]
  b := mem[st + j + 1]
  c := copyP(st, a, dst, 0, b - a)
  return dst + (b - a)
}

/-- `l108Slice` writes the parts `i, …, j - 1` of `ls`, one after another (the list `out`), in a
free block. -/
def l108SliceSpec (w : ℕ) : Spec (List (List ℕ) × ℕ × ℕ × List ℕ) where
  pre := fun (ls, i, j, out) args => ⨆ (st : ℕ) (dst : ℕ),
    ⌜args = [st, i, j, dst] ∧ 1 < 2 ^ w ∧ i ≤ j ∧ j ≤ ls.length ∧
      ((ls.drop i).take (j - i)).flatten = out ∧
      st + (encParts ls).length < 2 ^ w ∧ dst + out.length < 2 ^ w⌝ *
    Assn.list st (encParts ls) * Assn.free dst out.length
  post := fun (ls, i, j, out) args v => ⨆ (st : ℕ) (dst : ℕ),
    ⌜args = [st, i, j, dst] ∧ v = dst + out.length⌝ *
    Assn.list st (encParts ls) * Assn.list dst out

private theorem l108_getElem_of_getD {l : List ℕ} {i v : ℕ} (h : l.getD i 0 = v)
    (hi : i < l.length) : l[i] = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

/-- `l108Slice` meets `l108SliceSpec` in time `21 L + 50`, where `L` is the length of the copy. -/
theorem l108Slice_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hproc : p.procs[f]? = some (l108Slice copyP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((l108SliceSpec w).withCost fun x _ => 21 * x.2.2.2.length + 50) := by
  sep_enter ⟨ls, i, j, out⟩ with hw hij hj hout hst hdst
  subst hout
  have hslice := encParts_slice ls hij
  have hpj : partStart ls j ≤ (encParts ls).length := (partStart_length ls) ▸ partStart_mono ls hj
  have hpij := partStart_mono ls hij
  have hlen : partStart ls j - partStart ls i = ((ls.drop i).take (j - i)).flatten.length := by
    rw [← hslice, List.length_take, List.length_drop]; wr_omega
  have hls2 : ls.length + 2 ≤ (encParts ls).length := by rw [encParts_length]; wr_omega
  sep_step
  have e1 := ha.trans (l108_getElem_of_getD (encParts_getD_start ls (i := i) (by wr_omega))
    (by wr_omega))
  subst e1
  sep_step
  have e2 := hb.trans (l108_getElem_of_getD (encParts_getD_start ls (i := j) hj) (by wr_omega))
  subst e2
  sep_apply (show Assn.free dst ((ls.drop i).take (j - i)).flatten.length =
      Assn.list dst (List.replicate (partStart ls j - partStart ls i) 0) by rw [hlen]; rfl)
  sep_step from (encParts ls, List.replicate (partStart ls j - partStart ls i) 0,
    partStart ls i, 0, partStart ls j - partStart ls i)
  rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
    List.replicate_zero, List.append_nil, hslice, hlen]
  sep_step

/-! ## Three parts of the entry -/

/-- Part `i` alone, as a slice. -/
theorem l108_slice_one {ls : List (List ℕ)} {i : ℕ} (hi : i < ls.length) :
    ((ls.drop i).take (i + 1 - i)).flatten = ls.getD i [] := by
  rw [Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hi, List.getD_eq_getElem _ _ hi,
    List.take_succ_cons, List.take_zero, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- A slice of parts lies inside the encoding. -/
theorem l108_slice_le (ls : List (List ℕ)) {i j : ℕ} (hij : i ≤ j) :
    ((ls.drop i).take (j - i)).flatten.length ≤ (encParts ls).length := by
  rw [← encParts_slice ls hij, List.length_take, List.length_drop]
  wr_omega

private theorem l108_free_nine (h : ℕ) : Assn.free h 9 = (h ↦ 0) * ((h + 1 ↦ 0) * ((h + 2 ↦ 0) *
    ((h + 3 ↦ 0) * ((h + 4 ↦ 0) * ((h + 5 ↦ 0) * ((h + 6 ↦ 0) * ((h + 7 ↦ 0) *
      (h + 8 ↦ 0)))))))) := by
  show Assn.list h [0, 0, 0, 0, 0, 0, 0, 0, 0] = _
  simp only [Assn.list_cons, Assn.list_nil, mul_one]

private theorem l108_free_one (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  simp [Assn.free]

/-- Write the society (the graph, the number of society vertices, the society vertices) and then the
graph again, from parts `1` and `2` of the parts at `st`. Return the end of what is written. -/
wram_def l108SocGraph (sliceP : ℕ) (st, sP) {
  e1 := sliceP(st, 1, 2, sP)
  e2 := sliceP(st, 2, 3, e1 + 1)
  mem[e1] := e2 - (e1 + 1)
  e3 := sliceP(st, 1, 2, e2)
  return e3
}

/-- `l108SocGraph` writes `G`, the length of `Si`, `Si` and `G` again, where `G` and `Si` are parts
`1` and `2` of `ls`. -/
def l108SocGraphSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ × List ℕ) where
  pre := fun (ls, G, Si) args => ⨆ (st : ℕ) (sP : ℕ),
    ⌜args = [st, sP] ∧ 1 < 2 ^ w ∧ 3 ≤ ls.length ∧ ((ls.drop 1).take (2 - 1)).flatten = G ∧
      ((ls.drop 2).take (3 - 2)).flatten = Si ∧ st + (encParts ls).length < 2 ^ w ∧
      sP + (G.length + (1 + (Si.length + G.length))) < 2 ^ w⌝ *
    Assn.list st (encParts ls) * Assn.free sP (G.length + (1 + (Si.length + G.length)))
  post := fun (ls, G, Si) args v => ⨆ (st : ℕ) (sP : ℕ),
    ⌜args = [st, sP] ∧ v = sP + G.length + 1 + Si.length + G.length⌝ *
    Assn.list st (encParts ls) * Assn.list sP (G ++ Si.length :: Si) *
    Assn.list (sP + G.length + 1 + Si.length) G

/-- `l108SocGraph` meets `l108SocGraphSpec`. -/
theorem l108SocGraph_meets {w : ℕ} {prog : Program} {f sliceP : ℕ}
    (hproc : prog.procs[f]? = some (l108SocGraph sliceP))
    (hslice : Meets w prog sliceP ((l108SliceSpec w).withCost fun x _ => 21 * x.2.2.2.length + 50)) :
    Meets w prog f ((l108SocGraphSpec w).withCost fun x _ =>
      42 * x.2.1.length + 21 * x.2.2.length + 200) := by
  sep_enter ⟨ls, G, Si⟩ with hw hls hG hSi hst hsP
  have henc : ls.length + 2 ≤ (encParts ls).length := by rw [encParts_length]; wr_omega
  have hw4 : 4 < 2 ^ w := by wr_omega
  rw [Assn.free_add', Assn.free_add', Assn.free_add', l108_free_one]
  sep_step from (ls, 1, 2, G) with he1
  subst he1
  sep_step from (ls, 2, 3, Si) with he2
  subst he2
  sep_step
  sep_step from (ls, 1, 2, G) with he3
  subst he3
  rw [Nat.add_sub_cancel_left]
  sep_apply (show Assn.list sP G * ((sP + G.length ↦ Si.length) * Assn.list (sP + G.length + 1) Si)
      = Assn.list sP (G ++ Si.length :: Si) by rw [Assn.list_append, Assn.list_cons])
  sep_step

/-- Write the parts `mi`, then `ri, …, ri + u - 1`, then `bi, …, bi + u - 1` of the parts at `st`.
Return the end of what is written. -/
wram_def l108MaskRays (sliceP : ℕ) (st, mi, ri, bi, u, dst) {
  e4 := sliceP(st, mi, mi + 1, dst)
  e5 := sliceP(st, ri, ri + u, e4)
  e6 := sliceP(st, bi, bi + u, e5)
  return e6
}

/-- `l108MaskRays` writes `M`, then `RE ++ BE`, the slices of `ls` at `mi`, `ri` and `bi`. -/
def l108MaskRaysSpec (w : ℕ) :
    Spec (List (List ℕ) × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (ls, mi, ri, bi, u, M, RE, BE) args => ⨆ (st : ℕ) (dst : ℕ),
    ⌜args = [st, mi, ri, bi, u, dst] ∧ 1 < 2 ^ w ∧ mi + 1 ≤ ls.length ∧ ri + u ≤ ls.length ∧
      bi + u ≤ ls.length ∧ ((ls.drop mi).take (mi + 1 - mi)).flatten = M ∧
      ((ls.drop ri).take (ri + u - ri)).flatten = RE ∧
      ((ls.drop bi).take (bi + u - bi)).flatten = BE ∧ st + (encParts ls).length < 2 ^ w ∧
      dst + (M.length + (RE.length + BE.length)) < 2 ^ w⌝ *
    Assn.list st (encParts ls) * Assn.free dst (M.length + (RE.length + BE.length))
  post := fun (ls, mi, ri, bi, u, M, RE, BE) args v => ⨆ (st : ℕ) (dst : ℕ),
    ⌜args = [st, mi, ri, bi, u, dst] ∧ v = dst + M.length + (RE.length + BE.length)⌝ *
    Assn.list st (encParts ls) * Assn.list dst M * Assn.list (dst + M.length) (RE ++ BE)

/-- `l108MaskRays` meets `l108MaskRaysSpec`. -/
theorem l108MaskRays_meets {w : ℕ} {prog : Program} {f sliceP : ℕ}
    (hproc : prog.procs[f]? = some (l108MaskRays sliceP))
    (hslice : Meets w prog sliceP ((l108SliceSpec w).withCost fun x _ => 21 * x.2.2.2.length + 50)) :
    Meets w prog f ((l108MaskRaysSpec w).withCost fun x _ =>
      21 * x.2.2.2.2.2.1.length + 21 * x.2.2.2.2.2.2.1.length + 21 * x.2.2.2.2.2.2.2.length +
        200) := by
  sep_enter ⟨ls, mi, ri, bi, u, M, RE, BE⟩ with hw hmi hri hbi hM hRE hBE hst hdst
  have henc : ls.length + 2 ≤ (encParts ls).length := by rw [encParts_length]; wr_omega
  rw [Assn.free_add', Assn.free_add']
  sep_step from (ls, mi, mi + 1, M) with he4
  subst he4
  sep_step from (ls, ri, ri + u, RE) with he5
  subst he5
  sep_step from (ls, bi, bi + u, BE) with he6
  subst he6
  sep_apply (show Assn.list (dst + M.length) RE * Assn.list (dst + M.length + RE.length) BE
      = Assn.list (dst + M.length) (RE ++ BE) by rw [Assn.list_append])
  sep_step

/-- Write the ends of the radial paths read through the starts at `rb` and at `bb`, and then the
mask of the society vertices that are not among these ends. -/
wram_def l108EndsDel (endsP delP : ℕ) (st, rb, bb, u, sS, sl, xP, dP) {
  z1 := endsP(st, rb, u, xP)
  z2 := endsP(st, bb, u, xP + u)
  z3 := delP(st, sS, sl, xP, u + u, dP)
  return 0
}

/-- `l108EndsDel` writes the ends `RX ++ BX` at `xP` and the mask of the society vertices to delete
at `dP`. -/
def l108EndsDelSpec (w : ℕ) :
    Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (enc, rb, bb, u, sS, sites, n, RX, BX) args => ⨆ (st : ℕ) (xP : ℕ) (dP : ℕ),
    ⌜args = [st, rb, bb, u, sS, sites.length, xP, dP] ∧ 1 < 2 ^ w ∧
      st + enc.length < 2 ^ w ∧ xP + (u + u) < 2 ^ w ∧ dP + n < 2 ^ w ∧
      endsWords enc rb u = RX ∧ endsWords enc bb u = BX ∧
      (∀ j < u, rb + j < enc.length ∧ enc.getD (rb + j) 0 < enc.length) ∧
      (∀ j < u, bb + j < enc.length ∧ enc.getD (bb + j) 0 < enc.length) ∧
      (∀ i < sites.length, sS + i < enc.length ∧ enc.getD (sS + i) 0 = sites.getD i 0) ∧
      (∀ v ∈ sites, v < n) ∧ (∀ v ∈ RX ++ BX, v < n)⌝ *
    Assn.list st enc * Assn.free xP (u + u) * Assn.free dP n
  post := fun (enc, rb, bb, u, sS, sites, n, RX, BX) args v => ⨆ (st : ℕ) (xP : ℕ) (dP : ℕ),
    ⌜args = [st, rb, bb, u, sS, sites.length, xP, dP] ∧ v = 0⌝ *
    Assn.list st enc * Assn.list xP (RX ++ BX) * Assn.list dP (delWords n sites (RX ++ BX))

/-- `l108EndsDel` meets `l108EndsDelSpec`. -/
theorem l108EndsDel_meets {w : ℕ} {prog : Program} {f endsP delP : ℕ}
    (hproc : prog.procs[f]? = some (l108EndsDel endsP delP))
    (hends : Meets w prog endsP ((writeEndsSpec w).withCost fun x _ => 25 * x.2.2 + 12))
    (hdel : Meets w prog delP ((writeDelSpec w).withCost fun x _ =>
      25 * x.2.2.1.length + 25 * x.2.2.2.1.length + 30)) :
    Meets w prog f ((l108EndsDelSpec w).withCost fun x _ =>
      100 * x.2.2.2.1 + 25 * x.2.2.2.2.2.1.length + 100) := by
  sep_enter ⟨enc, rb, bb, u, sS, sites, n, RX, BX⟩ with hw hst hxP hdP hRX hBX hrb hbb hsites
    hsn hXn
  subst hRX hBX
  have hRl : (endsWords enc rb u).length = u := by simp [endsWords]
  have hBl : (endsWords enc bb u).length = u := by simp [endsWords]
  rw [Assn.free_add']
  sep_step from (enc, rb, u)
  sep_step from (enc, bb, u)
  sep_apply (show Assn.list xP (endsWords enc rb u) * Assn.list (xP + u) (endsWords enc bb u)
      = Assn.list xP (endsWords enc rb u ++ endsWords enc bb u) by rw [Assn.list_append, hRl])
  sep_step from (enc, sS, sites, endsWords enc rb u ++ endsWords enc bb u, n)
  sep_step

/-! ## The facts the entry needs -/

section Facts

variable {S : Society} {t : ℕ} (cyl : BankedCylinder S t)

/-- The starts of the vertex parts of the red radial paths from `x` on lie in the header, and point
inside the encoding. -/
theorem l108_red_ends_ok {x u : ℕ} (h : x + u ≤ t / 2) :
    ∀ j < u, 10 + 2 * t + x + j < (encParts cyl.l108Parts).length ∧
      (encParts cyl.l108Parts).getD (10 + 2 * t + x + j) 0 < (encParts cyl.l108Parts).length := by
  intro j hj
  have hlsl := cyl.l108Parts_length
  have henc : cyl.l108Parts.length + 2 ≤ (encParts cyl.l108Parts).length := by
    rw [encParts_length]; wr_omega
  have hv := cylParts_getD_rayVerts cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials
    ⟨x + j, by wr_omega⟩
  rw [cyl.allRadials_red ⟨x + j, by wr_omega⟩] at hv
  have hne : (cyl.red ⟨x + j, by wr_omega⟩).verts ≠ [] := (cyl.red_isPath _).1
  refine ⟨by wr_omega, ?_⟩
  have h1 := encodeCylinder_start cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials
    (i := 9 + 2 * t + (x + j)) (by wr_omega)
  have h2 := encodeCylinder_start_lt cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials
    (i := 9 + 2 * t + (x + j)) (by wr_omega) (by rw [hv]; exact hne)
  show (encodeCylinder cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials).getD
    (10 + 2 * t + x + j) 0 <
      (encodeCylinder cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials).length
  rw [show 10 + 2 * t + x + j = (9 + 2 * t + (x + j)) + 1 by ring, h1]
  exact h2

/-- The starts of the vertex parts of the blue radial paths from `x` on lie in the header, and point
inside the encoding. -/
theorem l108_blue_ends_ok {x u : ℕ} (h : x + u ≤ t / 2) :
    ∀ j < u, 10 + 2 * t + t / 2 + x + j < (encParts cyl.l108Parts).length ∧
      (encParts cyl.l108Parts).getD (10 + 2 * t + t / 2 + x + j) 0 <
        (encParts cyl.l108Parts).length := by
  intro j hj
  have hte := cyl.ht_even
  have hlsl := cyl.l108Parts_length
  have henc : cyl.l108Parts.length + 2 ≤ (encParts cyl.l108Parts).length := by
    rw [encParts_length]; wr_omega
  have hv := cylParts_getD_rayVerts cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials
    ⟨t / 2 + (x + j), by wr_omega⟩
  rw [cyl.allRadials_blue ⟨x + j, by wr_omega⟩] at hv
  have hne : (cyl.blue ⟨x + j, by wr_omega⟩).verts ≠ [] := (cyl.blue_isPath _).1
  refine ⟨by wr_omega, ?_⟩
  have h1 := encodeCylinder_start cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials
    (i := 9 + 2 * t + (t / 2 + (x + j))) (by wr_omega)
  have h2 := encodeCylinder_start_lt cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials
    (i := 9 + 2 * t + (t / 2 + (x + j))) (by wr_omega) (by rw [hv]; exact hne)
  show (encodeCylinder cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials).getD
    (10 + 2 * t + t / 2 + x + j) 0 <
      (encodeCylinder cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials).length
  rw [show 10 + 2 * t + t / 2 + x + j = (9 + 2 * t + (t / 2 + (x + j))) + 1 by ring, h1]
  exact h2

/-- The society vertices are part `2` of the encoding. -/
theorem l108_sites_read :
    ∀ i < S.sites.length, partStart cyl.l108Parts 2 + i < (encParts cyl.l108Parts).length ∧
      (encParts cyl.l108Parts).getD (partStart cyl.l108Parts 2 + i) 0 = S.sites.getD i 0 := by
  intro i hi
  have hlsl := cyl.l108Parts_length
  have hs := cylParts_getD_sites cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials
  have hle := partStart_add_le cyl.l108Parts (i := 2) (by wr_omega)
  refine ⟨by rw [hs] at hle; wr_omega, ?_⟩
  rw [← hs]
  exact encodeCylinder_word cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials (by wr_omega)
    (by rw [hs]; exact hi)

/-- Words `3` and `4` of the encoding are where the society vertices start and end. -/
theorem l108_sites_starts :
    (encParts cyl.l108Parts).getD 3 0 = partStart cyl.l108Parts 2 ∧
      (encParts cyl.l108Parts).getD 4 0 = partStart cyl.l108Parts 2 + S.sites.length := by
  have hlsl := cyl.l108Parts_length
  refine ⟨encParts_getD_start _ (by wr_omega), ?_⟩
  rw [encParts_getD_start _ (i := 3) (by wr_omega), partStart_succ _ (by wr_omega),
    cylParts_getD_sites]

/-- The ends of the radial paths are vertices. -/
theorem l108_ends_lt {x u : ℕ} (h : x + u ≤ t / 2) (hS : S.IsValid) :
    ∀ v ∈ l108RedEnds cyl x u h ++ l108BlueEnds cyl x u h, v < S.graph.n := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact hS.2.2 _ (cyl.hred_orth _).1.2.1
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact hS.2.2 _ (cyl.hblue_orth _).1.2.1

/-- **What the entry reads, in one place.** The mask of cycle `6u + 10` (`M`), the edges `RE` and
`BE` of the red and blue radial paths `x, …, x + u - 1` and their ends `RX` and `BX` are slices of
the parts and words of the encoding, and they form a restriction input with the mask of the society
vertices to delete. -/
theorem l108_prep_facts (hS : S.IsValid) {x : ℕ} (hx2u : x + 2 * (t / 32) ≤ t / 2)
    (h6u : 6 * (t / 32) + 13 ≤ t) :
    ∃ M RE BE RX BX : List ℕ,
      ((cyl.l108Parts.drop (9 + 4 * t + (6 * (t / 32) + 10))).take
        (9 + 4 * t + (6 * (t / 32) + 10) + 1 - (9 + 4 * t + (6 * (t / 32) + 10)))).flatten = M ∧
      ((cyl.l108Parts.drop (9 + 3 * t + x)).take
        (9 + 3 * t + x + t / 32 - (9 + 3 * t + x))).flatten = RE ∧
      ((cyl.l108Parts.drop (9 + 3 * t + t / 2 + x)).take
        (9 + 3 * t + t / 2 + x + t / 32 - (9 + 3 * t + t / 2 + x))).flatten = BE ∧
      endsWords (encParts cyl.l108Parts) (10 + 2 * t + x) (t / 32) = RX ∧
      endsWords (encParts cyl.l108Parts) (10 + 2 * t + t / 2 + x) (t / 32) = BX ∧
      M.length = S.graph.m ∧ RE.length + BE.length ≤ S.graph.m ∧
      RX.length = t / 32 ∧ BX.length = t / 32 ∧
      (∀ v ∈ RX ++ BX, v < S.graph.n) ∧
      ∃ (hxu : x + t / 32 ≤ t / 2) (h6u' : 6 * (t / 32) + 13 ≤ t),
        IsNodeCropInput cyl x (t / 32) hxu h6u' M (RE ++ BE)
          (delWords S.graph.n S.sites (RX ++ BX)) (RX ++ BX) := by
  have hxu : x + t / 32 ≤ t / 2 := by wr_omega
  have hlsl := cyl.l108Parts_length
  have hcrop := l108_cropInput cyl hS hxu h6u
  refine ⟨_, _, _, _, _, ?_, (by rw [Nat.add_sub_cancel_left]; exact l108_red_slice cyl hxu),
    (by rw [Nat.add_sub_cancel_left]; exact l108_blue_slice cyl hxu), l108_red_ends cyl hxu,
    l108_blue_ends cyl hxu, TracedMap.innerMask_length _ _ _, ?_, by simp [l108RedEnds],
    by simp [l108BlueEnds], l108_ends_lt cyl hxu hS, hxu, h6u, hcrop⟩
  · rw [l108_slice_one (by wr_omega)]
    have h := cylParts_getD_mask cyl.T cyl.hR cyl.arcChoice cyl.hN cyl.allRadials
      ⟨6 * (t / 32) + 10, by wr_omega⟩
    rw [show 9 + 2 * t + 2 * t + (6 * (t / 32) + 10) = 9 + 4 * t + (6 * (t / 32) + 10) by ring]
      at h
    exact h
  · have := hcrop.2.2.1
    rw [List.length_append] at this
    exact this

end Facts

/-! ## The entry -/

/-- The time and memory of `prepEntry`: linear in the size. -/
def lemma108Tprep (_pb : ℕ × ℕ) (s : ℕ) : ℕ :=
  300 * s + 500

/-- The time of `prepEntry` is linear. -/
theorem lemma108Tprep_linear : LinearCost lemma108Tprep :=
  ⟨fun _ => 500, Computable.const 500, fun _ s => by show 300 * s + 500 ≤ 500 * (s + 1); wr_omega⟩

private theorem l108_free_cut (a n r b : ℕ) (hb : a + n = b) :
    Assn.free a (n + r) = Assn.free a n * Assn.free b r := by
  subst hb; exact Assn.free_add' a n r

private theorem l108_prep_split (hp g s m r b n u R : ℕ) :
    Assn.free hp (9 + ((g + (1 + (s + g))) + ((m + (r + b)) + (n + ((u + u) + R))))) =
    Assn.free hp 9 * (Assn.free (hp + 9) (g + (1 + (s + g))) *
      (Assn.free (hp + 9 + g + 1 + s + g) (m + (r + b)) *
      (Assn.free (hp + 9 + g + 1 + s + g + m + (r + b)) n *
      (Assn.free (hp + 9 + g + 1 + s + g + m + (r + b) + n) (u + u) *
       Assn.free (hp + 9 + g + 1 + s + g + m + (r + b) + n + (u + u)) R)))) := by
  rw [l108_free_cut hp 9 _ (hp + 9) rfl,
    l108_free_cut (hp + 9) (g + (1 + (s + g))) _ (hp + 9 + g + 1 + s + g) (by wr_omega),
    l108_free_cut (hp + 9 + g + 1 + s + g) (m + (r + b)) _
      (hp + 9 + g + 1 + s + g + m + (r + b)) (by wr_omega),
    l108_free_cut (hp + 9 + g + 1 + s + g + m + (r + b)) n _
      (hp + 9 + g + 1 + s + g + m + (r + b) + n) rfl,
    l108_free_cut (hp + 9 + g + 1 + s + g + m + (r + b) + n) (u + u) _
      (hp + 9 + g + 1 + s + g + m + (r + b) + n + (u + u)) rfl]

/-- **The entry `prepEntry`.** From the state, the standard encoding of the banked cylinder at
`st`, write after a header of nine words: the society (`l108SocGraph`), the graph, the mask of
cycle `6u + 10` and the edges of the red and then the blue radial paths `x, …, x + u - 1`
(`l108MaskRays`), the mask of the society vertices to delete and the ends of these radial paths
(`l108EndsDel`). The number of vertices and of edges are the first two words of the graph, and the
society vertices start and end at words `3` and `4` of the state. -/
wram_def l108Prep (sgP mrP edP : ℕ) (p, B, t, x, st, len, hp) {
  u := t / 32
  sP := hp + 9
  e3 := sgP(st, sP)
  e6 := mrP(st, 9 + 4 * t + (6 * u + 10), 9 + 3 * t + x, 9 + 3 * t + t / 2 + x, u, e3)
  n := mem[sP]
  m := mem[sP + 1]
  sS := mem[st + 3]
  sE := mem[st + 4]
  xP := e6 + n
  z := edP(st, 10 + 2 * t + x, 10 + 2 * t + t / 2 + x, u, sS, sE - sS, xP, e6)
  gl := 2 + 2 * m
  sl := sE - sS
  el := gl + 1 + sl
  gP := sP + el
  eP := gP + gl
  rP := eP + m
  rl := e6 - rP
  mem[hp] := sP
  mem[hp + 1] := el
  mem[hp + 2] := gP
  mem[hp + 3] := eP
  mem[hp + 4] := rP
  mem[hp + 5] := rl
  mem[hp + 6] := e6
  mem[hp + 7] := xP
  mem[hp + 8] := gl
  return xP + 2 * u
}

set_option maxHeartbeats 2000000 in
/-- **`prepEntry` of the program of Lemma 10.8** meets `prepEntrySpec` for the state format
`l108State`, in time and memory `lemma108Tprep`. -/
theorem l108Prep_meets {w : ℕ} {prog : Program} {f sgP mrP edP : ℕ}
    (hproc : prog.procs[f]? = some (l108Prep sgP mrP edP))
    (hsg : Meets w prog sgP ((l108SocGraphSpec w).withCost fun x _ =>
      42 * x.2.1.length + 21 * x.2.2.length + 200))
    (hmr : Meets w prog mrP ((l108MaskRaysSpec w).withCost fun x _ =>
      21 * x.2.2.2.2.2.1.length + 21 * x.2.2.2.2.2.2.1.length + 21 * x.2.2.2.2.2.2.2.length +
        200))
    (hed : Meets w prog edP ((l108EndsDelSpec w).withCost fun x _ =>
      100 * x.2.2.2.1 + 25 * x.2.2.2.2.2.1.length + 100)) :
    Meets w prog f (prepEntrySpec w lemma108Tprep l108State.rep) := by
  sep_enter ⟨p, B, t, x, S, cyl, stEnc, rem⟩ with hp5 hB2 hS hu4 hx2u h6u hrep hstfit hfit
  have hrep' : stEnc = encParts cyl.l108Parts := hrep
  subst hrep'
  obtain ⟨M, RE, BE, RX, BX, hM, hRE, hBE, hRX, hBX, hMl, hRBl, hRXl, hBXl, hXn, hxu, h6u',
    hcrop⟩ := l108_prep_facts cyl hS hx2u h6u
  have hxu' : x + t / 32 ≤ t / 2 := hxu
  have hrok := l108_red_ends_ok cyl hxu'
  have hbok := l108_blue_ends_ok cyl hxu'
  have hsr := l108_sites_read cyl
  obtain ⟨h3, h4⟩ := l108_sites_starts cyl
  have hlsl := cyl.l108Parts_length
  have henc : cyl.l108Parts.length + 2 ≤ (encParts cyl.l108Parts).length := by
    rw [encParts_length]; wr_omega
  have hG : ((cyl.l108Parts.drop 1).take (2 - 1)).flatten = S.graph.encode :=
    (l108_slice_one (i := 1) (by wr_omega)).trans (cylParts_getD_graph _ _ _ _ _)
  have hSi : ((cyl.l108Parts.drop 2).take (3 - 2)).flatten = S.sites :=
    (l108_slice_one (i := 2) (by wr_omega)).trans (cylParts_getD_sites _ _ _ _ _)
  have hGle : S.graph.encode.length ≤ (encParts cyl.l108Parts).length :=
    hG ▸ l108_slice_le cyl.l108Parts (by wr_omega)
  have hSle : S.sites.length ≤ (encParts cyl.l108Parts).length :=
    hSi ▸ l108_slice_le cyl.l108Parts (by wr_omega)
  have hGl : S.graph.encode.length = 2 + 2 * S.graph.m := graph_encode_length _
  have hsize : S.size = S.graph.n + S.graph.m := rfl
  have hT : lemma108Tprep (p, B) (S.size + (encParts cyl.l108Parts).length) =
      300 * (S.size + (encParts cyl.l108Parts).length) + 500 := rfl
  have hw5 : 5 < 2 ^ w := by wr_omega
  rw [hT, show 300 * (S.size + (encParts cyl.l108Parts).length) + 500 + rem =
    9 + ((S.graph.encode.length + (1 + (S.sites.length + S.graph.encode.length))) +
      ((M.length + (RE.length + BE.length)) + (S.graph.n + ((t / 32 + t / 32) +
      (rem + (300 * (S.size + (encParts cyl.l108Parts).length) + 500 -
        (9 + (S.graph.encode.length + (1 + (S.sites.length + S.graph.encode.length))) +
          (M.length + (RE.length + BE.length)) + S.graph.n + (t / 32 + t / 32)))))))) by
    wr_omega, l108_prep_split]
  rw [l108_free_nine]
  sep_step
  sep_step
  sep_step from (cyl.l108Parts, S.graph.encode, S.sites) with he3
  subst he3
  sep_step from (cyl.l108Parts, 9 + 4 * t + (6 * (t / 32) + 10), 9 + 3 * t + x,
    9 + 3 * t + t / 2 + x, t / 32, M, RE, BE) with he6
  subst he6
  sep_step
  sep_step
  sep_step
  sep_step
  obtain rfl : n = S.graph.n := by rw [hn]; simp [graph_encode_eq]
  obtain rfl : m = S.graph.m := by rw [hm]; simp [graph_encode_eq]
  obtain rfl : sS = partStart cyl.l108Parts 2 := by
    rw [hsS, ← List.getD_eq_getElem _ 0]; exact h3
  obtain rfl : sE = partStart cyl.l108Parts 2 + S.sites.length := by
    rw [hsE, ← List.getD_eq_getElem _ 0]; exact h4
  have hsn : ∀ v ∈ S.sites, v < S.graph.n := hS.2.2
  sep_step
  sep_step from (encParts cyl.l108Parts, 10 + 2 * t + x, 10 + 2 * t + t / 2 + x, t / 32,
    partStart cyl.l108Parts 2, S.sites, S.graph.n, RX, BX)
  subst hxP
  have hSencl : S.encode.length = S.graph.encode.length + 1 + S.sites.length := by
    simp [Society.encode, encList]; wr_omega
  sep_step
  obtain rfl : gl = S.graph.encode.length := by rw [hgl, hGl]
  sep_step
  obtain rfl : sl = S.sites.length := by rw [hsl]; wr_omega
  sep_step
  obtain rfl : el = S.encode.length := by rw [hel, hSencl]
  sep_step
  obtain rfl : gP = hp + 9 + S.encode.length := hgP
  sep_step
  obtain rfl : eP = hp + 9 + S.encode.length + S.graph.encode.length := heP
  sep_step
  obtain rfl : rP = hp + 9 + S.encode.length + S.graph.encode.length + M.length := by
    rw [hrP, hMl]
  sep_step
  obtain rfl : rl = (RE ++ BE).length := by rw [hrl, List.length_append]; wr_omega
  rw [show hp + 9 + S.graph.encode.length + 1 + S.sites.length = hp + 9 + S.encode.length by
    wr_omega, show RE.length + BE.length = (RE ++ BE).length from (List.length_append ..).symm,
    show S.graph.encode ++ S.sites.length :: S.sites = S.encode from rfl, Assn.free_add']
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  rw [show t / 32 + t / 32 = 2 * (t / 32) by wr_omega]
  sep_step
  have hdl : (delWords S.graph.n S.sites (RX ++ BX)).length = S.graph.n := by simp [delWords]
  have hXl : (RX ++ BX).length = 2 * (t / 32) := by rw [List.length_append, hRXl, hBXl]; wr_omega
  sep_exists stPtr, hp, M, RE ++ BE, delWords S.graph.n S.sites (RX ++ BX), RX ++ BX
  · rw [hdl, hXl, Nat.sub_self, Assn.block_zero]
    sep_entail
  all_goals exact ⟨hxu, h6u', hcrop⟩

end

end MinorDecomp

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunFacts
public import MinorDecomp.Nest.BandAlgoGlueStrip
public import MinorDecomp.Nest.BandAlgoGlueCrop
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The sizes of the tables of the rectangle of a strip

The program `bandStripRect` splits its free words into slots of one size, `8 * x.unit` words
each, and puts each table it writes into a slot. Here we define the unit `x.unit` (a sum of the
sizes of the input that the program can read), show that it is at most the size of the input plus
a constant (`unit_le`), and bound the tables of the decoding of the strip: the paths have as many
words as the paths of the strip program (`railsG_encode_length`, `rails_S_encode_length`), and
each path has at most that many vertices (`rail_verts_le`). We also show that the paths in `G`
are the paths restricted at nothing (`crop_eq`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

namespace BandStripRectInput

variable (x : BandStripRectInput)

/-- **The unit of the slots.** The sizes of `Sg`, of the boundaries, of the paths of the strip
program, of the drawing (less one word), of `G`, and `n`, plus `16`. -/
def unit : ℕ :=
  x.Sg.graph.n + x.Sg.graph.m + x.sp.XQ.length + x.YQd.length + x.sp.Q_orig.encode.length +
    (x.sp.R_st.encode.length - 1) + x.G.n + x.G.m + x.n + 16

variable {x}

/-- The drawing takes at least four words: the number of flags, the outer flag, the number of
cells, and the center. -/
theorem R_encode_ge : 4 ≤ x.sp.R_st.encode.length := by
  have := glueNodeMap_encode_length x.sp.R_st.map
  simp only [Rendition.encode, List.length_append, List.length_cons]
  wr_omega

/-- **The unit is at most the size of the input, plus `14`.** The masks `M_Z` and `M_E` have the
sizes of `Sg`, and the other terms are terms of `bandStripRectSize`. -/
theorem unit_le (h : BandStripFacts x) : x.unit ≤ bandStripRectSize x + 14 := by
  have hR := R_encode_ge (x := x)
  have h1 := h.hMZ_len
  have h2 := h.hME_len
  unfold unit bandStripRectSize
  wr_omega

/-- **The input has at least twelve words.** The graph of `Sg` takes two words, the drawing four,
each boundary at least two (it holds the ends of two paths), `n` is at least one, and one is added.
-/
theorem size_ge (h : BandStripFacts x) : 12 ≤ bandStripRectSize x := by
  obtain ⟨hi, hiX, hj, hjY⟩ := banks_of h
  have hR := R_encode_ge (x := x)
  have hG : 2 ≤ x.Sg.graph.encode.length := by
    simp [Graph.encode, encPairs]
  have hn := h.hn
  unfold bandStripRectSize
  wr_omega

/-- A path of a transaction has fewer vertices and edges than the words of the transaction. -/
theorem path_le_encode {Ps : List Path} {P : Path} (hP : P ∈ Ps) :
    P.verts.length + P.edges.length + 2 ≤ (Transaction.mk Ps).encode.length := by
  have h1 : P.encode.length ≤ (Ps.flatMap Path.encode).length := by
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨P, hP, rfl⟩)
  simp only [Transaction.encode, Path.encode, encList, List.length_cons, List.length_append]
    at h1 ⊢
  wr_omega

/-- The program has `8 n` paths. -/
theorem railsG_length : x.railsG.length = 8 * x.n := by
  simp [railsG]

/-- Path `k` of the program is path `k` of the strip program, with the same number of vertices
and of edges. -/
theorem railsG_getD_len (k : ℕ) (hk : k < 8 * x.n) :
    (x.railsG.getD k ⟨[], []⟩).verts.length =
        (x.sp.Q_orig.paths.getD k ⟨[], []⟩).verts.length ∧
      (x.railsG.getD k ⟨[], []⟩).edges.length =
        (x.sp.Q_orig.paths.getD k ⟨[], []⟩).edges.length := by
  rw [railsG, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
    List.getElem_range]
  dsimp only
  split_ifs <;> simp [Path.reverse]

/-- **Each path has at most as many vertices and edges as the words of the paths of the strip
program.** -/
theorem rail_verts_le (h : BandStripFacts x) (k : ℕ) (hk : k < 8 * x.n) :
    (x.railsG.getD k ⟨[], []⟩).verts.length + (x.railsG.getD k ⟨[], []⟩).edges.length + 2 ≤
      x.sp.Q_orig.encode.length := by
  obtain ⟨hv, he⟩ := railsG_getD_len k hk
  rw [hv, he]
  have hk' : k < x.sp.Q_orig.paths.length := by rw [h.hQ_len]; exact hk
  rw [List.getD_eq_getElem _ _ hk']
  exact path_le_encode (List.getElem_mem hk')

/-- A path has one more vertex than edges, and at least two vertices, like the path of the strip
program it comes from. -/
theorem rail_shape (h : BandStripFacts x) (k : ℕ) (hk : k < 8 * x.n) :
    (x.railsG.getD k ⟨[], []⟩).edges.length + 1 = (x.railsG.getD k ⟨[], []⟩).verts.length ∧
      1 < (x.railsG.getD k ⟨[], []⟩).verts.length := by
  obtain ⟨hv, he⟩ := railsG_getD_len k hk
  rw [hv, he]
  have hk' : k < x.sp.Q_orig.paths.length := by rw [h.hQ_len]; exact hk
  rw [List.getD_eq_getElem _ _ hk']
  obtain ⟨h1, h2, -, -⟩ := h.hQ _ (List.getElem_mem hk')
  exact ⟨h1, h2⟩

/-- Two lists of paths whose paths have words of the same lengths, place by place, have
transactions of the same length. -/
theorem encode_length_congr {Ps Qs : List Path} (hlen : Ps.length = Qs.length)
    (h : ∀ k (h1 : k < Ps.length) (h2 : k < Qs.length),
      Ps[k].encode.length = Qs[k].encode.length) :
    (Transaction.mk Ps).encode.length = (Transaction.mk Qs).encode.length := by
  simp only [Transaction.encode, List.length_cons, List.length_flatMap]
  congr 2
  exact List.ext_getElem (by simp [hlen]) fun k h1 h2 => by
    simp only [List.getElem_map]
    exact h k (by simpa using h1) (by simpa using h2)

/-- The words of a path: two lengths, the vertices and the edges. -/
theorem path_encode_length (P : Path) :
    P.encode.length = P.verts.length + P.edges.length + 2 := by
  simp only [Path.encode, encList, List.length_append, List.length_cons]
  wr_omega

/-- A list of paths has at most as many paths as words. -/
theorem paths_length_le_encode (Ps : List Path) : Ps.length ≤ (Ps.flatMap Path.encode).length := by
  induction Ps with
  | nil => simp
  | cons P Ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, path_encode_length]
    wr_omega

/-- **The paths take as many words as the paths of the strip program.** -/
theorem railsG_encode_length (h : BandStripFacts x) :
    (Transaction.mk x.railsG).encode.length = x.sp.Q_orig.encode.length := by
  refine encode_length_congr (by rw [railsG_length, h.hQ_len]) fun k h1 h2 => ?_
  have hk : k < 8 * x.n := by rwa [railsG_length] at h1
  have e1 := List.getD_eq_getElem x.railsG ⟨[], []⟩ h1
  have e2 := List.getD_eq_getElem x.sp.Q_orig.paths ⟨[], []⟩ h2
  rw [path_encode_length, path_encode_length, ← e1, ← e2]
  obtain ⟨hv, he⟩ := railsG_getD_len k hk
  wr_omega

/-- **The paths in `G` take as many words as the paths of the strip program.** -/
theorem rails_S_encode_length (h : BandStripFacts x) :
    (Transaction.mk x.rect.rails_S).encode.length = x.sp.Q_orig.encode.length := by
  rw [← railsG_encode_length h, rect_rails_S, rect_rails_g]
  refine encode_length_congr (by simp) fun k h1 h2 => ?_
  simp [path_encode_length]

/-- **The paths in `G` are the paths restricted at nothing.** Restricting no vertex at either end
and reading the vertices and edges through `keptV`, `keptE` is the map of `rect_rails_S`. -/
theorem crop_eq (h : BandStripFacts x) :
    lcCropTxDet x.railsG 0 (8 * x.n) (List.replicate (8 * x.n) 0) (List.replicate (8 * x.n) 0)
      x.keptV x.keptE = ⟨x.rect.rails_S⟩ := by
  rw [lcCropTxDet_zero, rect_rails_S, rect_rails_g]
  congr 1
  refine List.ext_getElem (by simp [railsG_length]) fun k h1 h2 => ?_
  have hk : k < 8 * x.n := by simpa using h1
  have hz : (List.replicate (8 * x.n) 0).getD k 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs; rfl
  simp only [List.getElem_map, List.getElem_range, hz]
  obtain ⟨hs1, hs2⟩ := rail_shape h k hk
  rw [cropLinkagePathDet_zero_eq_pullPath _ _ _ hs1 (by wr_omega),
    List.getD_eq_getElem _ _ (by rw [railsG_length]; exact hk)]
  rfl

end BandStripRectInput

end

end MinorDecomp

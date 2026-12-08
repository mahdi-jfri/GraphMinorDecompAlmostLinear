/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunDefs
public import MinorDecomp.Nest.BandAlgoStripRectRunCycle
public import MinorDecomp.Nest.BandAlgoStripRectRunRim
public import MinorDecomp.Nest.BandAlgoStripRectRunTrace
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The facts of the rectangle of a strip (`BandStripRectInput.CutFacts`)

The program `bandStripRect` calls procedures whose specs ask for facts about the maps and paths
it builds: the strip society is valid, the paths pulled to it are paths between society vertices,
the guards of the steps hold, the boundary of the rectangle is a cycle, and the traces of the paths
have the right lengths. All of them follow from the hypotheses `BandStripFacts` of the spec, through
the theorem `bandRect_cycle`. Here we collect them in `CutFacts` and prove them once
(`cutFacts_of`).

The work is to move the statement of `bandRect_cycle`, which speaks of the drawn strip `st`, to
the names of `BandAlgoStripRectRunDefs`: the boundaries of `st` are `XQ` and `YQd`, and its paths
are the paths `railsG` of the program (`rails_eq`).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

namespace BandStripRectInput

variable (x : BandStripRectInput)

/-- **The facts that the cut needs.** The guards hold. The strip society is valid with at least
four society vertices. Paths `8 n - 2` and `1`, pulled to the strip society, are paths with at least
two vertices from a society vertex to a society vertex. The boundary of the rectangle is a cycle of
the boundary cycle map. Each trace has one more node than flags and at least one flag; its flags are
flags of the traced map, and its nodes are vertices of the strip society. -/
structure CutFacts : Prop where
  g : x.Guards
  hSst : x.Sst.IsValid
  hsites4 : 4 ≤ x.Sst.sites.length
  pullR : x.pullR.IsPathIn x.Sst.graph {v | v < x.Sst.graph.n} {e | e < x.Sst.graph.m} ∧
    2 ≤ x.pullR.verts.length ∧ x.pullR.first ∈ x.Sst.sites ∧ x.pullR.last ∈ x.Sst.sites
  pull1 : (pullPath (fun u => x.vInvT.getD u 0) (fun e => x.eInvT.getD e 0) x.rail1).IsPathIn
      x.Sst.graph {v | v < x.Sst.graph.n} {e | e < x.Sst.graph.m} ∧
    2 ≤ (pullPath (fun u => x.vInvT.getD u 0) (fun e => x.eInvT.getD e 0) x.rail1).verts.length ∧
    (pullPath (fun u => x.vInvT.getD u 0) (fun e => x.eInvT.getD e 0) x.rail1).first ∈
      x.Sst.sites ∧
    (pullPath (fun u => x.vInvT.getD u 0) (fun e => x.eInvT.getD e 0) x.rail1).last ∈ x.Sst.sites
  cyc : ∀ g : x.Guards, (x.MrimH g.hOut g.hftr).toMap.IsCycle (ΓG g)
  trR : ∀ g : x.Guards, (trRG g).2.length = (trRG g).1.length + 1 ∧ 0 < (trRG g).1.length ∧
    (∀ z ∈ (trRG g).1, z < (x.MtrG g.hOut).F) ∧ ∀ v ∈ (trRG g).2, v < x.Sst.graph.n
  trL : ∀ g : x.Guards, (trLG g).2.length = (trLG g).1.length + 1 ∧ 0 < (trLG g).1.length ∧
    (∀ z ∈ (trLG g).1, z < (x.MtrG g.hOut).F) ∧ ∀ v ∈ (trLG g).2, v < x.Sst.graph.n

variable {x}

/-- **The paths of the drawn strip are the paths of the program.** Path `k` of `st` is
`stripRail` of the lifted paths (`BandStripDrawn.rails`). The program fixes the edges of path `k`
by `delEdgeOrig` before it turns the path, and `stripRail` does so after, which gives the same
path. -/
theorem rails_eq {hn : 2 ≤ 8 * x.n} {st : DrawnIsolatedStrip x.Sg x.Z (8 * x.n) hn}
    (hst : BandStripDrawn x hn st) (k : Fin (8 * x.n)) :
    st.rails k = x.railsG.getD k.1 ⟨[], []⟩ := by
  rw [hst.rails k, railsG, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_range]
  have hget : ((x.sp.Q_orig.paths.map (canonicalLiftPath x.Sg.graph x.Z)).getD k.1 ⟨[], []⟩) =
      canonicalLiftPath x.Sg.graph x.Z (x.sp.Q_orig.paths.getD k.1 ⟨[], []⟩) :=
    List.getD_map x.sp.Q_orig.paths ⟨[], []⟩ (canonicalLiftPath x.Sg.graph x.Z)
  simp only [stripRail, canonicalLiftTx, hget]
  generalize x.sp.Q_orig.paths.getD k.1 ⟨[], []⟩ = P
  split_ifs with h1 h2 h2
  · simp only [canonicalLiftPath, List.map_map, Function.comp_def]
  · exact (h2 h1).elim
  · exact (h1 h2).elim
  · simp only [canonicalLiftPath, Path.reverse, List.map_reverse, List.map_map, Function.comp_def]

/-- The drawing of the strip has its outer flag. -/
theorem hOut_of (h : BandStripFacts x) : x.sp.R_st.outer < x.sp.R_st.map.F :=
  h.hR.2.2.2.1.1

set_option maxHeartbeats 1600000 in
/-- **The facts of the cut hold.** We apply `bandRect_cycle` to the drawn strip of `h.strip`, and
move its statement to the boundaries `XQ`, `YQd` and to the paths `rail1`, `railR` of the program
(`rails_eq`). The first boundary cycle flag of the map with the boundary cycle of the drawing exists
by `bandRect_rimRend`. -/
theorem cutFacts_of (h : BandStripFacts x) : x.CutFacts := by
  obtain ⟨st, hst⟩ := h.strip
  have hm : 4 ≤ 8 * x.n := by have := h.hn; wr_omega
  have h1 : st.rails ⟨1, by wr_omega⟩ = x.rail1 := rails_eq hst _
  have hR2 : st.rails ⟨8 * x.n - 2, by wr_omega⟩ = x.railR := rails_eq hst _
  have hk : ∀ k : Fin (8 * x.n), st.rails k = x.railsG.getD k.1 ⟨[], []⟩ := rails_eq hst
  have hX : st.X' = x.sp.XQ := hst.hX
  have hY : st.Y' = x.YQd := hst.hY
  have key := bandRect_cycle h.hS hm st hst.rails_path hst.rails_proper hst.rails_disj hst.hV
    hst.hE (R_sub := x.sp.R_st) (hX ▸ hY ▸ h.hR) h.hR_ord
  clear hst
  cases st
  dsimp only at hX hY h1 hR2 hk key
  subst hX hY
  simp only [h1, hR2, hk] at key
  obtain ⟨hftr, hrim, hcyc, hRl, hRp, hRf, hRn, hLl, hLp, hLf, hLn, hSst, hs4, hpull⟩ := key
  have hOut := hOut_of h
  obtain ⟨hf1, -⟩ := bandRect_rimRend hSst h.hR h.hR_ord hs4
  have hf1' : x.sp.R_st.map.F + 2 < (x.sp.R_st.map.rimFold (x.cs1G hOut)).F := by
    dsimp only [cs1G, Sst]; exact hf1
  have hftr' : x.sp.R_st.map.F + 2 < (x.MtrG hOut).F := by
    dsimp only [MtrG, cs1G, Sst]; exact hftr
  have hrim' : ∀ p : x.sp.R_st.map.F + 2 < (x.MtrG hOut).F,
      (x.MtrG hOut).F + 2 < (x.MrimH hOut p).F := by
    intro p
    dsimp only [MtrG, cs1G, Sst] at p
    dsimp only [MrimH, csTrH, MtrG, cs1G, Sst]; exact hrim
  have hp1 := hpull ⟨1, by wr_omega⟩
  have hpR := hpull ⟨8 * x.n - 2, by wr_omega⟩
  simp only [List.getD_eq_getElem _ _ (by simp [railsG]; wr_omega : 1 < x.railsG.length),
    List.getD_eq_getElem _ _ (by simp [railsG]; wr_omega : 8 * x.n - 2 < x.railsG.length)] at hp1 hpR
  refine ⟨⟨hOut, hf1', hftr', hrim' hftr'⟩, hSst, hs4, ?_, ?_, fun g => ?_, fun g => ?_,
    fun g => ?_⟩
  · dsimp only [pullR, railR, vInvT, eInvT, origV, origE, Sst]
    rw [List.getD_eq_getElem _ _ (by simp [railsG]; wr_omega)]
    exact hpR
  · dsimp only [rail1, vInvT, eInvT, origV, origE, Sst]
    rw [List.getD_eq_getElem _ _ (by simp [railsG]; wr_omega)]
    exact hp1
  all_goals
    obtain ⟨gO, gf1, gtr, grim⟩ := g
    dsimp only [MrimH, csTrH, MtrG, cs1G, Sst] at gf1 gtr grim
    simp only [hf1, ↓reduceDIte] at hcyc hRl hRp hRf hRn hLl hLp hLf hLn
  · dsimp only [ΓG, rRimG, fSideG, MrimH, csTrH, MtrG, cs1G, Sst, trRG, trLG, cellsTrG, pullR,
      pullL, i1, iR, jR, j1, vInvT, eInvT, origV, origE]
    exact hcyc
  · dsimp only [trRG, cellsTrG, MtrG, cs1G, Sst, pullR, vInvT, eInvT, origV, origE]
    exact ⟨hRl, hRp, hRf, hRn⟩
  · dsimp only [trLG, cellsTrG, MtrG, cs1G, Sst, pullL, vInvT, eInvT, origV, origE]
    exact ⟨hLl, hLp, hLf, hLn⟩


/-! ### The boundaries and the paths -/

/-- **The ends of paths `1` and `8 n - 2` on the boundaries.** Path `1` starts before path `8 n - 2`
on `XQ`, and ends after it on `YQd`, since the first ends of the paths are a sublist of `XQ` in the
order of the paths, and their last ends a sublist of `YQd` in the reverse order. -/
theorem banks_of (h : BandStripFacts x) :
    x.i1 < x.iR ∧ x.iR < x.sp.XQ.length ∧ x.jR < x.j1 ∧ x.j1 < x.YQd.length := by
  obtain ⟨st, hst⟩ := h.strip
  have hm : 4 ≤ 8 * x.n := by have := h.hn; wr_omega
  have h1 : st.rails ⟨1, by wr_omega⟩ = x.rail1 := rails_eq hst _
  have hR2 : st.rails ⟨8 * x.n - 2, by wr_omega⟩ = x.railR := rails_eq hst _
  have hX : st.X' = x.sp.XQ := hst.hX
  have hY : st.Y' = x.YQd := hst.hY
  have hi := Wall.sublist_idxOf_lt st.hX'_sub st.hX'_nd (i := 1) (j := 8 * x.n - 2)
    (by simp; wr_omega) (by simp; wr_omega) (by wr_omega)
  have hj := Wall.sublist_idxOf_lt st.hY'_sub st.hY'_nd
    (i := 8 * x.n - 1 - (8 * x.n - 2)) (j := 8 * x.n - 1 - 1) (by simp; wr_omega) (by simp; wr_omega)
    (by wr_omega)
  simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn] at hi hj
  have e1 : 8 * x.n - 1 - (8 * x.n - 1 - (8 * x.n - 2)) = 8 * x.n - 2 := by wr_omega
  have e2 : 8 * x.n - 1 - (8 * x.n - 1 - 1) = 1 := by wr_omega
  simp only [e1, e2] at hj
  have hxR : (st.rails ⟨8 * x.n - 2, by wr_omega⟩).first ∈ st.X' :=
    st.hX'_sub.subset (List.mem_ofFn.mpr ⟨_, rfl⟩)
  have hy1 : (st.rails ⟨1, by wr_omega⟩).last ∈ st.Y' :=
    st.hY'_sub.subset (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨_, rfl⟩))
  rw [h1, hR2, hX] at hi
  rw [hR2, hX] at hxR
  rw [h1, hR2, hY] at hj
  rw [h1, hY] at hy1
  exact ⟨hi, List.idxOf_lt_length_iff.mpr hxR, hj, List.idxOf_lt_length_iff.mpr hy1⟩

/-- **The paths are in the strip.** The vertices of paths `1` and `8 n - 2` are marked in `M_V`,
and their edges in `M_E`, since the paths of the drawn strip are in its vertices and edges. -/
theorem marks_of (h : BandStripFacts x) :
    (∀ v ∈ x.rail1.verts, x.sp.M_V.getD v 0 ≠ 0) ∧ (∀ e ∈ x.rail1.edges, x.sp.M_E.getD e 0 ≠ 0) ∧
      (∀ v ∈ x.railR.verts, x.sp.M_V.getD v 0 ≠ 0) ∧
      (∀ e ∈ x.railR.edges, x.sp.M_E.getD e 0 ≠ 0) := by
  obtain ⟨st, hst⟩ := h.strip
  have hm : 4 ≤ 8 * x.n := by have := h.hn; wr_omega
  have h1 : st.rails ⟨1, by wr_omega⟩ = x.rail1 := rails_eq hst _
  have hR2 : st.rails ⟨8 * x.n - 2, by wr_omega⟩ = x.railR := rails_eq hst _
  refine ⟨fun v hv => ?_, fun e he => ?_, fun v hv => ?_, fun e he => ?_⟩
  · rw [← h1] at hv; exact ((hst.hV v).mp (st.hrails_V _ v hv)).2
  · rw [← h1] at he; exact ((hst.hE e).mp (st.hrails_E _ e he)).2
  · rw [← hR2] at hv; exact ((hst.hV v).mp (st.hrails_V _ v hv)).2
  · rw [← hR2] at he; exact ((hst.hE e).mp (st.hrails_E _ e he)).2

/-- **The boundaries are in the strip.** Each vertex of `XQ` or `YQd` is a vertex of `Sg` marked in
`M_V`, since the boundaries of the drawn strip are in its vertices. -/
theorem banks_marked (h : BandStripFacts x) :
    ∀ v ∈ x.sp.XQ ++ x.YQd, v < x.Sg.graph.n ∧ x.sp.M_V.getD v 0 ≠ 0 := by
  obtain ⟨st, hst⟩ := h.strip
  intro v hv
  have hX : st.X' = x.sp.XQ := hst.hX
  have hY : st.Y' = x.YQd := hst.hY
  rw [← hX, ← hY, List.mem_append] at hv
  exact (hst.hV v).mp (st.hsites_in v hv)

/-- The new number of a marked vertex is its place in `origV`, which `vInvT` stores. -/
theorem vInvT_getD {v : ℕ} (hv : v < x.Sg.graph.n) (hm : x.sp.M_V.getD v 0 ≠ 0) :
    x.vInvT.getD v 0 = subNewId (markPred x.sp.M_V) v := by
  have hP : markPred x.sp.M_V v = true := decide_eq_true hm
  have hlt : subNewId (markPred x.sp.M_V) v < x.origV.length := subNewId_lt hv hP
  have hget := subOrigV_getD_subNewId hv hP
  have hlt' : subNewId (markPred x.sp.M_V) v < (subOrigV x.Sg.graph.n (markPred x.sp.M_V)).length :=
    hlt
  rw [List.getD_eq_getElem _ _ hlt'] at hget
  rw [vInvT, ascInvTable_getD_eq_idxOf _ hv, origV]
  conv_lhs => rw [← hget]
  exact List.Nodup.idxOf_getElem (subOrigV_nodup _ _) _ hlt'

/-- **The society vertices of the strip society** are the boundaries read through `vInvT`. -/
theorem sites_eq (h : BandStripFacts x) :
    x.Sst.sites = (x.sp.XQ ++ x.YQd).map fun v => x.vInvT.getD v 0 := by
  refine List.map_congr_left fun v hv => ?_
  obtain ⟨hlt, hm⟩ := banks_marked h v hv
  exact (vInvT_getD hlt hm).symm

/-- **The oriented paths of the program are its paths.** The mask of `XQ` tells whether a path
starts on `XQ`, and the edges of each path miss `Z`, so `delEdgeOrig` does not change them
(`lcOrientPathDet_eq_orientRail`). -/
theorem orient_eq (h : BandStripFacts x) :
    (lcOrientTxDet x.sp.Q_orig.paths 0 (8 * x.n) (markListMask x.Sg.graph.n x.sp.XQ)).paths =
      x.railsG := by
  simp only [lcOrientTxDet, railsG, Nat.zero_add]
  refine List.map_congr_left fun k hk => ?_
  have hk' : k < x.sp.Q_orig.paths.length := by rw [h.hQ_len]; simpa using hk
  have hmem : x.sp.Q_orig.paths.getD k ⟨[], []⟩ ∈ x.sp.Q_orig.paths := by
    rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem _
  obtain ⟨-, hlen, hV, hE⟩ := h.hQ _ hmem
  refine lcOrientPathDet_eq_orientRail x.Sg.graph x.Z x.sp.XQ _ ?_ fun e he =>
    ⟨hE e he, h.hQ_miss _ hmem e he⟩
  apply hV
  unfold Path.first
  cases hv : (x.sp.Q_orig.paths.getD k ⟨[], []⟩).verts with
  | nil => rw [hv] at hlen; simp at hlen
  | cons a l => simp

end BandStripRectInput

end

end MinorDecomp

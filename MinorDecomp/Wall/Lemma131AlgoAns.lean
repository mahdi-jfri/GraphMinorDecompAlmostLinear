module

public import MinorDecomp.Wall.Lemma131AlgoSpec
public import MinorDecomp.Wall.L131CollapseAlgo
public import MinorDecomp.Surface.Lemma101Contracts
import MinorDecomp.Wram.FastArithHook

/-!
# The answer of the program of Lemma 13.1

The top of the program of Lemma 13.1 (`l131TopSpec`) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) leaves its outputs in
memory, with the statement of Lemma 13.1 for every traced map (`L131TopRes`). The program then
collapses the working disk into one cell (`l131CollapseSpec`), writes the words of the cylinder for
one traced map `T` (`l131CylSpec`), and writes the output words. This file shows that these words
are a correct output of Lemma 13.1 (`IsLemma131Answer`).

The clauses on the working cylinder come from the top for the traced map `T`. The clauses on the
sphere rendition and the cell `i₀` come from the collapse. The terminals of the working disk are the
same before and after the collapse, so the society vertices of the working society do not change.
Each exterior cell keeps its terminals, so the rows still meet the boundary at terminals of exterior
cells. The main result is `c1e_answer`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

/-- The first `k` words of `l` have no repeats, when the words at the indices below `k` are
distinct. -/
public theorem c1e_take_nodup {l : List ℕ} {k : ℕ} (hk : k ≤ l.length)
    (hinj : Function.Injective fun i : Fin k => l.getD i.1 0) : (l.take k).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j hij
  have hi : i.1 < k := by have := i.2; simp only [List.length_take] at this; wr_omega
  have hj : j.1 < k := by have := j.2; simp only [List.length_take] at this; wr_omega
  simp only [List.get_eq_getElem, List.getElem_take] at hij
  have hij' : l.getD (⟨i.1, hi⟩ : Fin k).1 0 = l.getD (⟨j.1, hj⟩ : Fin k).1 0 := by
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    exact hij
  have := congrArg Fin.val (hinj hij')
  exact Fin.ext this

/-- The set of the first `zCnt` words of `zList` is the apex set `Z`. -/
public theorem c1e_take_toFinset {x : L131TopInput} (r : L131TopRes x)
    (hzl : r.zCnt ≤ r.zList.length) : (r.zList.take r.zCnt).toFinset = r.Z := by
  have hnd := c1e_take_nodup hzl r.hzList_inj
  have hsub : (r.zList.take r.zCnt).toFinset ⊆ r.Z := by
    intro v hv
    rw [List.mem_toFinset, List.mem_iff_getElem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    have hik : i < r.zCnt := by simp only [List.length_take] at hi; wr_omega
    have hm := r.hzList_mem ⟨i, hik⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at hm
    simpa only [List.getElem_take] using hm
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [List.toFinset_card_of_nodup hnd, List.length_take, r.hZ_card]
  wr_omega

/-- **The output words are a correct output of Lemma 13.1.** Take the outputs `r` of the top,
a collapse `(R_coll, Γ_coll, f_e', f_ext', i₀)` of their working disk (`L131CollapsePost`), and a
traced map `T` of the working cylinder. Then the words with the first `zCnt` words of `zList`,
the cell `i₀`, the vertices and the edges of the working society, the cylinder words for `T` and
`R_coll` are a correct output (`IsLemma131Answer`). -/
public theorem c1e_answer {x : L131TopInput} (r : L131TopRes x) (rem : ℕ)
    (hzl : r.zCnt ≤ r.zList.length)
    {R_coll : SurfaceRendition} {Γ_coll : List (Fin R_coll.map.F)}
    {f_e' f_ext' : Fin R_coll.map.F} {i₀ : Fin R_coll.cells.length}
    (hpost : L131CollapsePost ⟨x.G, r.Z, r.R_sph, r.Γ_work_sph, r.f_e, r.f_ext, r.vs_work,
      r.edges_work, rem⟩ R_coll Γ_coll f_e' f_ext' i₀)
    {hR : r.R_work.IsRendition r.S_work} {hCyl : r.R_work.IsCylindrical}
    (hN : ∀ T : TracedMap r.S_work r.R_work, T.IsNest hR r.C_work)
    (hT : ∀ T : TracedMap r.S_work r.R_work, L131WallOutT (by have := x.hσ; wr_omega) x.W r.Z
      r.R_sph r.Γ_work_sph r.f_e r.f_ext r.S_work r.R_work hR hCyl T r.vs_work r.edges_work
      r.C_work (hN T) r.P_work r.rows)
    (T : TracedMap r.S_work r.R_work) :
    IsLemma131Answer x.G x.p x.σ x.W (lemma131Words (r.zList.take r.zCnt) i₀.1 r.vs_work
      (r.edges_work.map Fin.val) (encodeCylinder T hR (fun _ => false) (hN T) r.P_work)
      R_coll) := by
  obtain ⟨hR', hχ', hcyc', hΩ, hsep', hord', htrans, hface, hports, hverts, hedges, hothers⟩ :=
    hpost
  obtain ⟨-, -, -, -, -, hcen, hvnd, hvmem, hn, hend, hedg, hsites, hPdisj, hPorth, hPport, hPint,
    hPord, hrinj, hrows⟩ := hT T
  have hsites' : r.S_work.sites =
      (Γ_coll.filterMap R_coll.map.lab).map r.vs_work.idxOf := by
    rw [hΩ]; exact hsites
  refine ⟨by have := x.hσ; wr_omega, r.Z, R_coll, Γ_coll, f_e', f_ext', r.S_work, r.R_work, hR,
    hCyl, T, r.vs_work, r.edges_work, r.C_work, hN T, r.P_work, r.rows, i₀,
    r.zList.take r.zCnt, ⟨r.hZ_lt, r.hZ_card.trans_le r.hzCnt, hR', hχ', hcyc', hsep', hord',
      hcen, hvnd, hvmem, hn, hend, hedg, hsites', hPdisj, hPorth, hPport, hPint, hPord, hrinj,
      fun m => ?_, hface, hports, hverts, hedges, hothers⟩,
    c1e_take_nodup hzl r.hzList_inj, c1e_take_toFinset r hzl, rfl⟩
  obtain ⟨v, hv_Ω, hv_row, c, hc_mem, hc_f, hc_side, hc_ord, hv_port⟩ := hrows m
  obtain ⟨c', hc'_mem, hc'_f, hc'_side, hc'_ports⟩ := htrans c hc_mem hc_f hc_side
  refine ⟨v, by rw [hΩ]; exact hv_Ω, hv_row, c', hc'_mem, hc'_f, hc'_side, ?_,
    hc'_ports.symm ▸ hv_port⟩
  unfold Cell.IsOrdinary at hc_ord ⊢
  rw [hc'_ports]
  exact hc_ord

end MinorDecomp.Wall

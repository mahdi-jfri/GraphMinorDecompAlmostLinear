module

public import MinorDecomp.Society.CylFits
public import MinorDecomp.Society.CylDistinguish
public import MinorDecomp.Society.CylRelabel
public import MinorDecomp.Society.CylTorsoBuild
public import MinorDecomp.Society.CylExtStage2
public import MinorDecomp.Society.DiskContract
public import MinorDecomp.Society.LinkedBagAlgo
public import MinorDecomp.Society.LiftAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Planarity.Spec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Helper subroutines and mathematical glue for Lemma 8.1 (`Cylinder`)

This file provides the reusable mathematical lemmas and word-RAM helper subroutines composed by
`MinorDecomp/Society/CylMain.lean` to implement **Lemma 8.1 (`Cylinder`)**
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

1. **Pure mathematical glue** (`cyl_relabel_isLinkedBag`, `cyl_hasProperCross_of_exchange`,
   `cylCompact_id_witness`, `cyl_miss_rimHypotheses`, `cyl_miss_size_bounds`):
   - vertex-permutation relabeling preserves `IsLinkedBag`;
   - `EdgeAssembly` piece exchange with equal `terminalFolio` preserves `HasProperCross`;
   - direct construction of a `CompactionWitness` with `embR = id` on `Finset.range nR` from
     `CylCompactProps`, discharging `rimHypotheses_of_compaction_torso`;
   - unified arithmetic bounds for all stages of `Cylinder` against `cylBudget`.
2. **`cylRelabelSoc`**: builds vertex permutation `(perm, inv)` moving a marked bag `R` to
   `0 .. nR - 1` and emits the relabeled graph `G_π` and `encList (Ω.map π)`.
3. **`cylRunExtRend`**: computes `cylExtScrSpace` and `cylExtOutCap` from `(T, Ω_T, A_pad)`,
   invokes `cylBuildExteriorRendition`, stores `outPtr` at `rtSlot`, and returns `outPtr + outCap`.
4. **`cylRunLift`**: patches `mem[hdrPtr + 9] := rjPtr`, calls `Lift`, relabels the resulting
   rendition back via `invPtr`, and collapses all scratch into `Assn.block`.
5. **`cylMainHit`**: converts an vortex-free disk rendition from `Disk(G, Ω)` into a depth-0
   cylindrical rendition via `cylDistinguish` and writes `(outPtr, len)` to `(h, h + 1)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure mathematical glue -/

public section

private lemma relabel_walk_map {G : Graph} (hG : G.IsValid) {f g : ℕ → ℕ} (hfg : IsVertPerm G.n f g) :
    ∀ {a b : ℕ} (p : G.adj.Walk a b), a < G.n →
      ∃ q : (relabelGraph f G).adj.Walk (f a) (f b),
        q.support = p.support.map f ∧ (p.IsPath → q.IsPath) := by
  intro a b p ha
  induction p with
  | nil =>
    exact ⟨.nil, by simp, fun _ => SimpleGraph.Walk.IsPath.nil⟩
  | @cons u v c huv rest ih =>
    have hv : v < G.n := (hG.adj_lt huv).2
    obtain ⟨q, hq_supp, hq_path⟩ := ih hv
    have huv' : (relabelGraph f G).adj.Adj (f u) (f v) := (relabelGraph_adj_iff hG hfg ha hv).mpr huv
    refine ⟨SimpleGraph.Walk.cons huv' q, by simp [hq_supp], fun hp => ?_⟩
    refine SimpleGraph.Walk.IsPath.cons (hq_path hp.of_cons) ?_
    rw [hq_supp, List.mem_map]
    rintro ⟨z, hz, hfz⟩
    have hz_lt : z < G.n := by
      have hsub : ∀ {x y : ℕ} (w : G.adj.Walk x y), x < G.n → ∀ t ∈ w.support, t < G.n := by
        intro x y w hx
        induction w with
        | nil => intro t ht; simp at ht; exact ht ▸ hx
        | @cons x1 y1 _ hx1 _ ihw =>
          intro t ht; simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | ht; exact hx; exact ihw (hG.adj_lt hx1).2 t ht
      exact hsub rest hv z hz
    have heq := hfg.injOn hz_lt ha hfz
    subst heq
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 hz

/-- Relabeling a valid graph `G` by a vertex permutation `π` sending `R` onto `Finset.range nR`
preserves `IsLinkedBag`. -/
theorem cyl_relabel_isLinkedBag {G : Graph} {Ω : List ℕ} {R : Finset ℕ} {k nR : ℕ}
    {π π_inv : ℕ → ℕ}
    (hG : G.IsValid) (hπ : IsVertPerm G.n π π_inv) (hnR : nR ≤ G.n)
    (hR_iff : ∀ v < G.n, v ∈ R ↔ π v < nR)
    (hLinked : IsLinkedBag G Ω.toFinset R k) :
    IsLinkedBag (relabelGraph π G) (Ω.map π).toFinset (Finset.range nR) k := by
  classical
  have hGπ : (relabelGraph π G).IsValid := relabelGraph_isValid hG hπ.1
  have hR_inv : ∀ i < G.n, i < nR ↔ π_inv i ∈ R := fun i hi => by
    have h1 := hR_iff (π_inv i) (hπ.2.1 i hi)
    rw [hπ.2.2.2 i hi] at h1
    exact h1.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    have hvR := hLinked.1 (List.mem_toFinset.mpr hv)
    exact Finset.mem_range.mpr ((hR_iff v (Finset.mem_range.mp (hLinked.2.1 hvR))).mp hvR)
  · intro x hx
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hnR)
  · intro w hw_lt hw_notR
    have hw_lt' : w < G.n := hw_lt
    have hge : ¬ w < nR := by simpa using hw_notR
    have hwinv_lt : π_inv w < G.n := hπ.2.1 w hw_lt'
    have hwinv_notR : π_inv w ∉ R := fun h => hge ((hR_inv w hw_lt').mpr h)
    have hsub : omittedCompNbrs (relabelGraph π G) (Finset.range nR) w ⊆
        (omittedCompNbrs G R (π_inv w)).image π := by
      intro x hx
      rw [mem_omittedCompNbrs_iff ⟨hw_lt, hw_notR⟩] at hx
      obtain ⟨hxR, u, ⟨hu_lt, hu_notR⟩, hreach, hadj⟩ := hx
      have hx_lt : x < G.n := lt_of_lt_of_le (Finset.mem_range.mp hxR) hnR
      have hu_lt' : u < G.n := hu_lt
      have hu_notR' : π_inv u ∉ R := fun h => hu_notR (Finset.mem_range.mpr ((hR_inv u hu_lt').mpr h))
      have hxinv_R : π_inv x ∈ R := (hR_inv x hx_lt).mp (Finset.mem_range.mp hxR)
      refine Finset.mem_image.mpr ⟨π_inv x, ?_, hπ.2.2.2 x hx_lt⟩
      rw [mem_omittedCompNbrs_iff ⟨hwinv_lt, hwinv_notR⟩]
      refine ⟨hxinv_R, π_inv u, ⟨hπ.2.1 u hu_lt', hu_notR'⟩, ?_, ?_⟩
      · obtain ⟨p⟩ := hreach
        let emb := SimpleGraph.Embedding.induce (G := (relabelGraph π G).adj)
          {v : ℕ | v < (relabelGraph π G).n ∧ v ∉ Finset.range nR}
        let pm := p.map emb.toHom
        have hsupp_out : ∀ z ∈ pm.support, z < G.n ∧ z ∉ Finset.range nR := by
          have haux : ∀ {a b : {v : ℕ | v < (relabelGraph π G).n ∧ v ∉ Finset.range nR}}
              (q : ((relabelGraph π G).adj.induce _).Walk a b),
              ∀ z ∈ (q.map emb.toHom).support, z < G.n ∧ z ∉ Finset.range nR := by
            intro a b q; induction q with
            | @nil x => intro z hz; simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil,
                List.mem_singleton] at hz; exact hz ▸ x.2
            | @cons x _ _ _ rest ih =>
              intro z hz; simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons,
                List.mem_cons] at hz
              rcases hz with rfl | hz; exact x.2; exact ih z hz
          exact haux p
        obtain ⟨q, hq_supp, _⟩ := relabel_walk_map hGπ hπ.symm pm hw_lt'
        have hG_eq : relabelGraph π_inv (relabelGraph π G) = G := relabelGraph_comp hG hπ.2.2.1
        have hq_ind : ∀ {a b : ℕ} (r : (relabelGraph π_inv (relabelGraph π G)).adj.Walk a b),
            (∀ z ∈ r.support, z < G.n ∧ z ∉ R) →
            ∀ (ha : a < G.n ∧ a ∉ R) (hb : b < G.n ∧ b ∉ R),
            (G.adj.induce {v : ℕ | v < G.n ∧ v ∉ R}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b r
          induction r with
          | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
          | @cons x y _ hxy rest ih =>
            intro hmem ha hb
            have hy : y < G.n ∧ y ∉ R := hmem y (by simp)
            have hxy' : G.adj.Adj x y := by rwa [hG_eq] at hxy
            exact SimpleGraph.Adj.reachable (show (G.adj.induce _).Adj ⟨x, ha⟩ ⟨y, hy⟩ from hxy')
              |>.trans (ih (fun z hz => hmem z (List.mem_cons_of_mem x hz)) hy hb)
        refine hq_ind q (fun z hz => ?_) ⟨hwinv_lt, hwinv_notR⟩ ⟨hπ.2.1 u hu_lt', hu_notR'⟩
        rw [hq_supp, List.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨hy_lt, hy_not⟩ := hsupp_out y hy
        exact ⟨hπ.2.1 y hy_lt, fun h => hy_not (Finset.mem_range.mpr ((hR_inv y hy_lt).mpr h))⟩
      · have h1 := (relabelGraph_adj_iff hG hπ (hπ.2.1 u hu_lt') (hπ.2.1 x hx_lt)).mp
        rw [hπ.2.2.2 u hu_lt', hπ.2.2.2 x hx_lt] at h1
        exact h1 hadj
    exact lt_of_le_of_lt (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
      (hLinked.2.2.1 (π_inv w) hwinv_lt hwinv_notR)
  · intro S hS hcard
    let S0 : Finset ℕ := S.image π_inv
    have hS0_sub : S0 ⊆ R := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hy_lt : y < nR := Finset.mem_range.mp (hS hy)
      exact (hR_inv y (lt_of_lt_of_le hy_lt hnR)).mp hy_lt
    have hS0_card : S0.card = S.card := by
      refine Finset.card_image_of_injOn fun a ha b hb hEq => ?_
      exact hπ.symm.injOn (lt_of_lt_of_le (Finset.mem_range.mp (hS ha)) hnR)
        (lt_of_lt_of_le (Finset.mem_range.mp (hS hb)) hnR) hEq
    obtain ⟨paths, hdisj⟩ := hLinked.2.2.2 S0 hS0_sub (by wr_omega)
    have hmap : ∀ i : Fin S.card,
        ∃ P : (relabelGraph π G).XYPath S (Ω.map π).toFinset,
          P.walk.support = (paths ⟨i.1, by wr_omega⟩).walk.support.map π := by
      intro i
      let P0 := paths ⟨i.1, by wr_omega⟩
      have hst_lt : P0.start < G.n := Finset.mem_range.mp (hLinked.2.1 (hS0_sub P0.start_mem))
      obtain ⟨q, hq_supp, hq_path⟩ := relabel_walk_map hG hπ P0.walk hst_lt
      have hst_S : π P0.start ∈ S := by
        obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp P0.start_mem
        have hy_lt := lt_of_lt_of_le (Finset.mem_range.mp (hS hy)) hnR
        rw [← hEq, hπ.2.2.2 y hy_lt]; exact hy
      have hfin_Ω : π P0.finish ∈ (Ω.map π).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨P0.finish, List.mem_toFinset.mp P0.finish_mem, rfl⟩)
      exact ⟨⟨π P0.start, π P0.finish, hst_S, hfin_Ω, q, hq_path P0.isPath⟩, hq_supp⟩
    choose paths' hsupp' using hmap
    refine ⟨paths', fun i j hij v hvi hvj => ?_⟩
    rw [hsupp' i, List.mem_map] at hvi
    rw [hsupp' j, List.mem_map] at hvj
    obtain ⟨u1, hu1, rfl⟩ := hvi
    obtain ⟨u2, hu2, hfu⟩ := hvj
    have hlt_walk : ∀ {a b : ℕ} (w : G.adj.Walk a b), a < G.n → ∀ z ∈ w.support, z < G.n := by
      intro a b w ha
      induction w with
      | nil => intro z hz; simp at hz; exact hz ▸ ha
      | @cons x y _ hxy _ ih =>
        intro z hz; simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz; exact ha; exact ih (hG.adj_lt hxy).2 z hz
    have hu1_lt := hlt_walk (paths ⟨i.1, by wr_omega⟩).walk
      (Finset.mem_range.mp (hLinked.2.1 (hS0_sub (paths ⟨i.1, by wr_omega⟩).start_mem))) u1 hu1
    have hu2_lt := hlt_walk (paths ⟨j.1, by wr_omega⟩).walk
      (Finset.mem_range.mp (hLinked.2.1 (hS0_sub (paths ⟨j.1, by wr_omega⟩).start_mem))) u2 hu2
    have hEq := hπ.injOn hu2_lt hu1_lt hfu
    exact hdisj ⟨i.1, by wr_omega⟩ ⟨j.1, by wr_omega⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) u1 hu1 (hEq ▸ hu2)

/-- Exchanging pieces with equal `terminalFolio` in an `EdgeAssembly` preserves `HasProperCross`. -/
theorem cyl_hasProperCross_of_exchange {G J base : Graph} {R : Finset ℕ} {Ω : List ℕ} {k : ℕ}
    {ports : Fin k → Finset ℕ} {P_G P_J : ∀ i : Fin k, Piece (ports i)}
    (hSG : (Society.mk G Ω).IsValid) (hSJ : (Society.mk J Ω).IsValid)
    (A_G : EdgeAssembly G base R ports P_G) (A_J : EdgeAssembly J base R ports P_J)
    (hterm : ∀ i : Fin k, (P_G i).terminalFolio = (P_J i).terminalFolio)
    (hΩR : Ω.toFinset ⊆ R)
    (hcross : (Society.mk G Ω).HasProperCross) :
    (Society.mk J Ω).HasProperCross := by
  rw [Society.hasProperCross_iff_hasCross hSJ]
  rw [Society.hasProperCross_iff_hasCross hSG] at hcross
  exact (exchange_hasCross_iff hSG.1 hSJ.1 A_G.toAssembly A_J.toAssembly hterm hΩR).mp hcross

/-- Build a `CompactionWitness G Ω.toFinset k M J` whose `embR` is `id` on `Finset.range nR`
from `CylCompactProps`, so `Ω.map W.embR = Ω`. -/
theorem cylCompact_id_witness {m : ℕ → ℕ} {k nR numC : ℕ} {G J : Graph} {Ω : List ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} {H_rep : ℕ → Graph}
    (hG : G.IsValid) (hnR : nR ≤ G.n)
    (hLinked : IsLinkedBag G Ω.toFinset (Finset.range nR) k)
    (hProps : CylCompactProps m k (compactOrderBound m k) nR G Ω J numC L N H_rep) :
    ∃ W : CompactionWitness G Ω.toFinset k (compactOrderBound m k) J,
      ∀ v ∈ Finset.range nR, W.embR v = v := by
  classical
  wr_set M_R := cylPrefixMarks nR G.n
  wr_set C_R := Wram.inducedGraph G M_R
  have hCR_valid : C_R.IsValid := Wram.inducedGraph_isValid hG M_R
  have hCR_n : C_R.n = nR := hProps.crN
  have hComp := hProps.compOff
  have hGoodAll := hProps.goodAll
  have ⟨hL_len, hnumC_le, hLX, hLnotX, hLreach, hLsurj, _, hN⟩ := hComp
  have hM_len : M_R.length = G.n := length_cylPrefixMarks hnR
  have hM_set : Wram.markSet M_R = (Finset.range nR : Set ℕ) := markSet_cylPrefixMarks hnR
  have hCR_adj : ∀ u < C_R.n, ∀ v < C_R.n, C_R.adj.Adj u v ↔ G.adj.Adj u v := fun u hu v hv => by
    have hu' : u < nR := hCR_n ▸ hu
    have hv' : v < nR := hCR_n ▸ hv
    have h1 := Wram.inducedGraph_adj_iff hG M_R hu hv
    have hsu : (Wram.inducedOrigV G M_R).getD u 0 = u := by
      have := subNewId_cylPrefixMarks hnR (le_of_lt hu')
      have h2 := Wram.subOrigV_getD_subNewId (n := G.n) (P := Wram.markPred M_R)
        (lt_of_lt_of_le hu' hnR) (by rw [markPred_cylPrefixMarks hnR]; exact decide_eq_true hu')
      rwa [this] at h2
    have hsv : (Wram.inducedOrigV G M_R).getD v 0 = v := by
      have := subNewId_cylPrefixMarks hnR (le_of_lt hv')
      have h2 := Wram.subOrigV_getD_subNewId (n := G.n) (P := Wram.markPred M_R)
        (lt_of_lt_of_le hv' hnR) (by rw [markPred_cylPrefixMarks hnR]; exact decide_eq_true hv')
      rwa [this] at h2
    rwa [hsu, hsv] at h1
  let ports (c : Fin numC) : Finset ℕ := (N c.1).toFinset
  have hports_sub : ∀ c : Fin numC, ports c ⊆ Finset.range nR := fun c p hp =>
    ((hN c.1 c.2).2 p).mp (List.mem_toFinset.mp hp) |>.2.1
  have hports_card : ∀ c : Fin numC, (ports c).card = (N c.1).length := fun c =>
    List.toFinset_card_of_nodup (hN c.1 c.2).1
  have hports_lt : ∀ c : Fin numC, (ports c).card < k := fun c => by
    rw [hports_card c]; exact hProps.nLt_k c.1 c.2
  let Vc (c : Fin numC) : List ℕ := pieceVerts L G.n numC c.1
  have hNV_disj : ∀ c : Fin numC, List.Disjoint (N c.1) (Vc c) := fun c v hvN hvV => by
    have hvR : v ∈ Finset.range nR := ((hN c.1 c.2).2 v).mp hvN |>.2.1
    have hV := (mem_pieceVerts_iff L G.n numC c.2).mp hvV
    rw [hLX v hV.1 hvR] at hV; wr_omega
  have hNV_nd : ∀ c : Fin numC, (N c.1 ++ Vc c).Nodup := fun c =>
    List.nodup_append.mpr ⟨(hN c.1 c.2).1, pieceVerts_nodup L G.n numC c.2,
      fun a ha b hb hEq => hNV_disj c (hEq ▸ ha) hb⟩
  let P_orig (c : Fin numC) : Piece (ports c) :=
    { graph := compPieceGraph G (N c.1) (Vc c)
      portVert := fun p => (N c.1 ++ Vc c).idxOf p
      valid := compPieceGraph_isValid
      portVert_lt := fun p hp =>
        List.idxOf_lt_length_of_mem (List.mem_append_left _ (List.mem_toFinset.mp hp))
      portVert_inj := fun p₁ hp₁ p₂ hp₂ hEq => by
        have h1 : p₁ ∈ N c.1 ++ Vc c := List.mem_append_left _ (List.mem_toFinset.mp hp₁)
        have h2 : p₂ ∈ N c.1 ++ Vc c := List.mem_append_left _ (List.mem_toFinset.mp hp₂)
        have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h1)
        have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h2)
        rw [← g1, ← g2]; simp [hEq] }
  have hPorig_pv_lt : ∀ c : Fin numC, ∀ p ∈ ports c, (P_orig c).portVert p < (N c.1).length := by
    intro c p hp
    have hpN : p ∈ N c.1 := List.mem_toFinset.mp hp
    change (N c.1 ++ Vc c).idxOf p < (N c.1).length
    rw [List.idxOf_append_of_mem hpN]
    exact List.idxOf_lt_length_of_mem hpN
  have hPorig_idx : ∀ c : Fin numC, ∀ i < (N c.1).length,
      (N c.1).getD i 0 ∈ ports c ∧ (P_orig c).portVert ((N c.1).getD i 0) = i := by
    intro c i hi
    have hiNV : i < (N c.1 ++ Vc c).length := by simp; wr_omega
    have hget : (N c.1).getD i 0 = (N c.1 ++ Vc c)[i]'hiNV := by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]
    refine ⟨List.mem_toFinset.mpr (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi), ?_⟩
    change (N c.1 ++ Vc c).idxOf ((N c.1).getD i 0) = i
    rw [hget]; exact List.Nodup.idxOf_getElem (hNV_nd c) i hiNV
  have hgetD_idxOf : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → l.getD (l.idxOf x) 0 = x := by
    intro l x hx
    rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_of_mem hx)]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have A_orig : Assembly G (inducedContext G (Finset.range nR)) ports P_orig :=
    { ports_subset := hports_sub
      ctx_lt := fun v hv => lt_of_lt_of_le (Finset.mem_range.mp hv) hnR
      emb := fun c v => (N c.1 ++ Vc c).getD v 0
      emb_lt := fun c v hv => by
        rw [List.getD_eq_getElem _ 0 hv]
        rcases List.mem_append.mp (List.getElem_mem hv) with hmem | hmem
        · exact ((hN c.1 c.2).2 _).mp hmem |>.1
        · exact ((mem_pieceVerts_iff L G.n numC c.2).mp hmem).1
      emb_inj := fun c a ha b hb hEq => by
        dsimp only at hEq
        rw [List.getD_eq_getElem _ 0 ha, List.getD_eq_getElem _ 0 hb] at hEq
        exact (List.Nodup.getElem_inj_iff (hNV_nd c)).mp hEq
      emb_port := fun c p hp => hgetD_idxOf (List.mem_append_left _ (List.mem_toFinset.mp hp))
      emb_mem_ctx := fun c v hv => by
        change (N c.1 ++ Vc c).getD v 0 ∈ Finset.range nR ↔ _
        rw [List.getD_eq_getElem _ 0 hv]
        constructor
        · intro hmemR
          have hmem : (N c.1 ++ Vc c)[v]'hv ∈ N c.1 := by
            rcases List.mem_append.mp (List.getElem_mem hv) with h1 | h2
            · exact h1
            · have hV := (mem_pieceVerts_iff L G.n numC c.2).mp h2
              rw [hLX _ hV.1 hmemR] at hV; wr_omega
          exact ⟨_, List.mem_toFinset.mpr hmem, List.Nodup.idxOf_getElem (hNV_nd c) v hv⟩
        · rintro ⟨p, hp, rfl⟩
          have hmem : p ∈ N c.1 ++ Vc c := List.mem_append_left _ (List.mem_toFinset.mp hp)
          change (N c.1 ++ Vc c)[(N c.1 ++ Vc c).idxOf p]'(List.idxOf_lt_length_of_mem hmem) ∈ Finset.range nR
          rw [List.getElem_idxOf]; exact hports_sub c hp
      private_disjoint := fun c₁ c₂ hne a ha b hb hEq => by
        change (N c₁.1 ++ Vc c₁).getD a 0 ∈ Finset.range nR
        rw [List.getD_eq_getElem _ 0 ha, List.getD_eq_getElem _ 0 hb] at hEq
        rw [List.getD_eq_getElem _ 0 ha]
        rcases List.mem_append.mp (List.getElem_mem ha) with h1 | h1
        · exact ((hN c₁.1 c₁.2).2 _).mp h1 |>.2.1
        · rcases List.mem_append.mp (List.getElem_mem hb) with h2 | h2
          · rw [hEq]; exact ((hN c₂.1 c₂.2).2 _).mp h2 |>.2.1
          · exfalso
            have haV := (mem_pieceVerts_iff L G.n numC c₁.2).mp h1
            have hbV := (mem_pieceVerts_iff L G.n numC c₂.2).mp h2
            rw [hEq] at haV
            exact hne (Fin.ext (haV.2.symm.trans hbV.2))
      vert_cover := fun w hw => by
        by_cases hwR : w ∈ Finset.range nR
        · exact Or.inl hwR
        · right
          have hLw : L.getD w 0 < numC := hLnotX w hw hwR
          let c : Fin numC := ⟨L.getD w 0, hLw⟩
          have hwV : w ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLw).mpr ⟨hw, rfl⟩
          have hw_mem : w ∈ N c.1 ++ Vc c := List.mem_append_right _ hwV
          exact ⟨c, _, List.idxOf_lt_length_of_mem hw_mem, hgetD_idxOf hw_mem⟩
      adj_iff := fun u v => by
        constructor
        · intro hadj
          obtain ⟨hu_lt, hv_lt⟩ := hG.adj_lt hadj
          by_cases huR : u ∈ Finset.range nR <;> by_cases hvR : v ∈ Finset.range nR
          · exact Or.inl ⟨huR, hvR, hadj⟩
          · right
            have hLv : L.getD v 0 < numC := hLnotX v hv_lt hvR
            let c : Fin numC := ⟨L.getD v 0, hLv⟩
            have huN : u ∈ N c.1 := ((hN c.1 c.2).2 u).mpr ⟨hu_lt, huR, v, hv_lt, hvR, rfl, hadj.symm⟩
            have hvV : v ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLv).mpr ⟨hv_lt, rfl⟩
            have hu_mem : u ∈ N c.1 ++ Vc c := List.mem_append_left _ huN
            have hv_mem : v ∈ N c.1 ++ Vc c := List.mem_append_right _ hvV
            refine ⟨c, _, List.idxOf_lt_length_of_mem hu_mem, _, List.idxOf_lt_length_of_mem hv_mem,
              ?_, hgetD_idxOf hu_mem, hgetD_idxOf hv_mem⟩
            rw [compPieceGraph_adj_iff (hNV_nd c) (List.idxOf_lt_length_of_mem hu_mem)
              (List.idxOf_lt_length_of_mem hv_mem)]
            simp only [List.getElem_idxOf]; exact ⟨Or.inr hvV, hadj⟩
          · right
            have hLu : L.getD u 0 < numC := hLnotX u hu_lt huR
            let c : Fin numC := ⟨L.getD u 0, hLu⟩
            have hvN : v ∈ N c.1 := ((hN c.1 c.2).2 v).mpr ⟨hv_lt, hvR, u, hu_lt, huR, rfl, hadj⟩
            have huV : u ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLu).mpr ⟨hu_lt, rfl⟩
            have hu_mem : u ∈ N c.1 ++ Vc c := List.mem_append_right _ huV
            have hv_mem : v ∈ N c.1 ++ Vc c := List.mem_append_left _ hvN
            refine ⟨c, _, List.idxOf_lt_length_of_mem hu_mem, _, List.idxOf_lt_length_of_mem hv_mem,
              ?_, hgetD_idxOf hu_mem, hgetD_idxOf hv_mem⟩
            rw [compPieceGraph_adj_iff (hNV_nd c) (List.idxOf_lt_length_of_mem hu_mem)
              (List.idxOf_lt_length_of_mem hv_mem)]
            simp only [List.getElem_idxOf]; exact ⟨Or.inl huV, hadj⟩
          · right
            have hLu : L.getD u 0 < numC := hLnotX u hu_lt huR
            let c : Fin numC := ⟨L.getD u 0, hLu⟩
            have hLv_eq : L.getD v 0 = L.getD u 0 :=
              ((hLreach u hu_lt huR v hv_lt hvR).mpr (SimpleGraph.Adj.reachable hadj)).symm
            have huV : u ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLu).mpr ⟨hu_lt, rfl⟩
            have hvV : v ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLu).mpr ⟨hv_lt, hLv_eq⟩
            have hu_mem : u ∈ N c.1 ++ Vc c := List.mem_append_right _ huV
            have hv_mem : v ∈ N c.1 ++ Vc c := List.mem_append_right _ hvV
            refine ⟨c, _, List.idxOf_lt_length_of_mem hu_mem, _, List.idxOf_lt_length_of_mem hv_mem,
              ?_, hgetD_idxOf hu_mem, hgetD_idxOf hv_mem⟩
            rw [compPieceGraph_adj_iff (hNV_nd c) (List.idxOf_lt_length_of_mem hu_mem)
              (List.idxOf_lt_length_of_mem hv_mem)]
            simp only [List.getElem_idxOf]; exact ⟨Or.inl huV, hadj⟩
        · rintro (⟨_, _, hadj⟩ | ⟨c, a, ha, b, hb, hab, rfl, rfl⟩)
          · exact hadj
          · rw [compPieceGraph_adj_iff (hNV_nd c) ha hb] at hab
            rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
            exact hab.2 }
  let P_new (c : Fin numC) : Piece ((ports c).image id) :=
    { graph := H_rep c.1
      portVert := fun q => (P_orig c).portVert q
      valid := (hGoodAll c.1 c.2).1.1
      portVert_lt := fun q hq => by
        simp only [Finset.image_id] at hq
        exact lt_of_lt_of_le (hPorig_pv_lt c q hq) (hGoodAll c.1 c.2).2.1
      portVert_inj := fun p₁ hp₁ p₂ hp₂ hEq => by
        simp only [Finset.image_id] at hp₁ hp₂
        exact (P_orig c).portVert_inj hp₁ hp₂ hEq }
  have hJ_eq : J = compactGraph C_R numC N id H_rep := hProps.jEq
  have hemb_lt_J : ∀ (c : Fin numC) (v : ℕ), v < (H_rep c.1).n →
      mapRepVert N id c.1 (privOff H_rep N C_R.n c.1) v < J.n := fun c v hv => by
    rw [hJ_eq]; unfold mapRepVert; split_ifs with hlt
    · have hp : (N c.1).getD v 0 ∈ ports c := (hPorig_idx c v hlt).1
      have h1 : (N c.1).getD v 0 < C_R.n := by rw [hCR_n]; exact Finset.mem_range.mp (hports_sub c hp)
      exact lt_of_lt_of_le h1 (base_le_privOff H_rep N C_R.n numC)
    · have h1 : privOff H_rep N C_R.n c.1 + (v - (N c.1).length) < privOff H_rep N C_R.n (c.1 + 1) := by
        simp only [privOff]; wr_omega
      exact lt_of_lt_of_le h1 (privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt c.2))
  have A_new : Assembly J (Context.ofGraph C_R hCR_valid) (fun c => (ports c).image id) P_new :=
    { ports_subset := fun c q hq => by
        simp only [Finset.image_id] at hq
        exact Finset.mem_range.mpr (hCR_n ▸ Finset.mem_range.mp (hports_sub c hq))
      ctx_lt := fun v hv => by
        rw [hJ_eq]; exact lt_of_lt_of_le (Finset.mem_range.mp hv) (base_le_privOff H_rep N C_R.n numC)
      emb := fun c v => mapRepVert N id c.1 (privOff H_rep N C_R.n c.1) v
      emb_lt := hemb_lt_J
      emb_inj := fun c u hu v hv hEq => by
        dsimp only [mapRepVert] at hEq
        split_ifs at hEq with hu_lt hv_lt hv_lt
        · simp only [id_eq] at hEq
          have h1 := (hPorig_idx c u hu_lt).2
          have h2 := (hPorig_idx c v hv_lt).2
          rw [hEq] at h1; exact h1.symm.trans h2
        · simp only [id_eq] at hEq
          have h1 : (N c.1).getD u 0 < C_R.n := hCR_n ▸ Finset.mem_range.mp (hports_sub c (hPorig_idx c u hu_lt).1)
          have h2 := base_le_privOff H_rep N C_R.n c.1; wr_omega
        · simp only [id_eq] at hEq
          have h1 : (N c.1).getD v 0 < C_R.n := hCR_n ▸ Finset.mem_range.mp (hports_sub c (hPorig_idx c v hv_lt).1)
          have h2 := base_le_privOff H_rep N C_R.n c.1; wr_omega
        · wr_omega
      emb_port := fun c q hq => by
        simp only [Finset.image_id] at hq
        have hlt : (P_orig c).portVert q < (N c.1).length := hPorig_pv_lt c q hq
        dsimp only [P_new, mapRepVert]; simp only [hlt, ↓reduceIte, id_eq]
        have hqN : q ∈ N c.1 := List.mem_toFinset.mp hq
        have hidx : (P_orig c).portVert q = (N c.1).idxOf q := List.idxOf_append_of_mem hqN
        rw [hidx]; exact hgetD_idxOf hqN
      emb_mem_ctx := fun c v hv => by
        dsimp only [mapRepVert, Context.ofGraph]; simp only [Finset.mem_range]
        split_ifs with hv_lt
        · have hp := (hPorig_idx c v hv_lt).1
          constructor
          · intro _
            exact ⟨(N c.1).getD v 0, Finset.mem_image.mpr ⟨_, hp, rfl⟩, (hPorig_idx c v hv_lt).2⟩
          · intro _; exact hCR_n ▸ Finset.mem_range.mp (hports_sub c hp)
        · constructor
          · intro hlt; have := base_le_privOff H_rep N C_R.n c.1; wr_omega
          · rintro ⟨q, hq, rfl⟩
            simp only [Finset.image_id] at hq
            exact absurd (hPorig_pv_lt c q hq) hv_lt
      private_disjoint := fun c₁ c₂ hne u hu v hv hEq => by
        change u < (H_rep c₁.1).n at hu; change v < (H_rep c₂.1).n at hv
        dsimp only [mapRepVert, Context.ofGraph] at hEq ⊢; simp only [Finset.mem_range]
        by_cases hu_lt : u < (N c₁.1).length <;> by_cases hv_lt : v < (N c₂.1).length
        · simp only [hu_lt, ↓reduceIte, id_eq]; exact hCR_n ▸ Finset.mem_range.mp (hports_sub c₁ (hPorig_idx c₁ u hu_lt).1)
        · simp only [hu_lt, ↓reduceIte, id_eq]; exact hCR_n ▸ Finset.mem_range.mp (hports_sub c₁ (hPorig_idx c₁ u hu_lt).1)
        · simp only [hu_lt, hv_lt, ↓reduceIte, id_eq] at hEq
          have h1 : (N c₂.1).getD v 0 < C_R.n := hCR_n ▸ Finset.mem_range.mp (hports_sub c₂ (hPorig_idx c₂ v hv_lt).1)
          have h2 := base_le_privOff H_rep N C_R.n c₁.1; wr_omega
        · exfalso; simp only [hu_lt, hv_lt, ↓reduceIte] at hEq
          have hne_val : c₁.1 ≠ c₂.1 := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have h1 : privOff H_rep N C_R.n c₁.1 + (u - (N c₁.1).length) < privOff H_rep N C_R.n (c₁.1 + 1) := by
              simp only [privOff]; wr_omega
            have h2 := privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt hlt)
            rw [Nat.succ_eq_add_one] at h2; wr_omega
          · have h1 : privOff H_rep N C_R.n c₂.1 + (v - (N c₂.1).length) < privOff H_rep N C_R.n (c₂.1 + 1) := by
              simp only [privOff]; wr_omega
            have h2 := privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt hgt)
            rw [Nat.succ_eq_add_one] at h2; wr_omega
      vert_cover := fun w hw => by
        rw [hJ_eq] at hw
        by_cases hwCR : w < C_R.n
        · exact Or.inl (Finset.mem_range.mpr hwCR)
        · right
          have hfind : ∀ r ≤ numC, C_R.n ≤ w → w < privOff H_rep N C_R.n r →
              ∃ c : Fin numC, privOff H_rep N C_R.n c.1 ≤ w ∧ w < privOff H_rep N C_R.n (c.1 + 1) := by
            intro r hr hw_ge hw_lt; induction r with
            | zero => simp [privOff] at hw_lt; wr_omega
            | succ r' ih =>
              by_cases hwr : w < privOff H_rep N C_R.n r'
              · exact ih (by wr_omega) hwr
              · exact ⟨⟨r', by wr_omega⟩, by dsimp only; wr_omega, by simpa using hw_lt⟩
          obtain ⟨c, hc_le, hc_lt⟩ := hfind numC le_rfl (by wr_omega) hw
          let v := (N c.1).length + (w - privOff H_rep N C_R.n c.1)
          have hv_lt : v < (H_rep c.1).n := by simp only [privOff] at hc_lt; wr_omega
          refine ⟨c, v, hv_lt, ?_⟩
          dsimp only [mapRepVert]
          have hnot : ¬ v < (N c.1).length := by wr_omega
          simp only [hnot, ↓reduceIte]; wr_omega
      adj_iff := fun u v => by
        rw [hJ_eq]; constructor
        · rintro ⟨hne, e, he, hjoin⟩
          simp only [compactGraph, compactEdgesPrefix, List.mem_append, List.mem_flatMap, List.mem_range] at he
          rcases he with heCR | ⟨c, hc, heH⟩
          · exact Or.inl ⟨hne, e, heCR, hjoin⟩
          · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp heH
            have hlt := (hGoodAll c hc).1.1 e₀ he₀
            have hne₀ := (hGoodAll c hc).1.2.1 e₀ he₀
            right
            rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨⟨c, hc⟩, e₀.1, hlt.1, e₀.2, hlt.2, ⟨hne₀, e₀, he₀, Or.inl ⟨rfl, rfl⟩⟩, h1, h2⟩
            · exact ⟨⟨c, hc⟩, e₀.2, hlt.2, e₀.1, hlt.1, ⟨hne₀.symm, e₀, he₀, Or.inr ⟨rfl, rfl⟩⟩, h2, h1⟩
        · rintro (hadjCR | ⟨c, a, ha, b, hb, hab, rfl, rfl⟩)
          · obtain ⟨hne, e, heCR, hjoin⟩ := hadjCR
            exact ⟨hne, e, List.mem_append_left _ heCR, hjoin⟩
          · obtain ⟨hne₀, e₀, he₀, hjoin⟩ := hab
            have hne_emb : mapRepVert N id c.1 (privOff H_rep N C_R.n c.1) a ≠
                mapRepVert N id c.1 (privOff H_rep N C_R.n c.1) b := fun hEq => by
              apply hne₀
              dsimp only [mapRepVert] at hEq
              split_ifs at hEq with ha_lt hb_lt hb_lt
              · simp only [id_eq] at hEq
                have h1 := (hPorig_idx c a ha_lt).2
                have h2 := (hPorig_idx c b hb_lt).2
                rw [hEq] at h1; exact h1.symm.trans h2
              · simp only [id_eq] at hEq
                have h1 : (N c.1).getD a 0 < C_R.n := hCR_n ▸ Finset.mem_range.mp (hports_sub c (hPorig_idx c a ha_lt).1)
                have h2 := base_le_privOff H_rep N C_R.n c.1; wr_omega
              · simp only [id_eq] at hEq
                have h1 : (N c.1).getD b 0 < C_R.n := hCR_n ▸ Finset.mem_range.mp (hports_sub c (hPorig_idx c b hb_lt).1)
                have h2 := base_le_privOff H_rep N C_R.n c.1; wr_omega
              · wr_omega
            refine ⟨hne_emb, (mapRepVert N id c.1 (privOff H_rep N C_R.n c.1) e₀.1,
                mapRepVert N id c.1 (privOff H_rep N C_R.n c.1) e₀.2), ?_, ?_⟩
            · simp only [compactGraph, compactEdgesPrefix, List.mem_append, List.mem_flatMap,
                List.mem_range, mapRepEdges, List.mem_map]
              exact Or.inr ⟨c.1, c.2, e₀, he₀, rfl⟩
            · rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩ }
  have hrep_pv_range : ∀ c : Fin numC,
      ((ports c).image id).image (P_new c).portVert = Finset.range (ports c).card := fun c => by
    rw [hports_card c]; ext i
    simp only [Finset.mem_image, Finset.mem_range, id_eq]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact hPorig_pv_lt c p hp
    · intro hi; obtain ⟨hp, hpv⟩ := hPorig_idx c i hi; exact ⟨_, ⟨_, hp, rfl⟩, hpv⟩
  have hrep_term : ∀ c : Fin numC,
      (P_new c).terminalFolio =
        (reindexPiece (fun _ _ => rfl) (P_orig c)).terminalFolio := fun c => by
    simp only [Piece.terminalFolio, terminalFolioVia_eq_iff]
    intro Rrow hRrow
    have htfc := (hGoodAll c.1 c.2).2.2.2.1
    rw [bucketPieceGraph_eq_compPieceGraph hG hComp c.2, terminalFolio_eq_iff] at htfc
    let R' : Row (Finset.range (N c.1).length) :=
      { n := Rrow.n
        graph := Rrow.graph
        label := fun u => (Rrow.label u).image (P_new c).portVert
        label_subset := fun u i hi => by
          rw [← hports_card c, ← hrep_pv_range c]
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_image.mpr ⟨q, Rrow.label_subset u hq, rfl⟩
        label_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]; intro i hiu hiv
          obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hiu
          obtain ⟨q₂, hq₂, hEq⟩ := Finset.mem_image.mp hiv
          have := (P_new c).portVert_inj (Rrow.label_subset v hq₂) (Rrow.label_subset u hq₁) hEq
          subst this; exact Finset.disjoint_left.mp (Rrow.label_disjoint u v huv) hq₁ hq₂ }
    have hR'_tp : R'.IsTerminalPartition :=
      ⟨hRrow.1, by have : R'.detail = Rrow.detail := by unfold Row.detail; congr 1; ext u; simp [R']
                   rw [this, hRrow.2]⟩
    have hrange_eq : ((ports c).image id).image (P_new c).portVert = Finset.range (N c.1).length := by
      rw [hrep_pv_range c, hports_card c]
    have h1 : (Rrow.map (P_new c).portVert (P_new c).portVert_inj).HasModel (H_rep c.1) ↔
        R'.HasModel (H_rep c.1) := by
      constructor <;> rintro ⟨Mrow⟩
      · exact ⟨{
          branch := Mrow.branch, branch_subset := Mrow.branch_subset,
          branch_connected := Mrow.branch_connected, branch_disjoint := Mrow.branch_disjoint,
          branch_inter_names := fun u =>
            (congrArg (Mrow.branch u ∩ ·) hrange_eq.symm).trans (Mrow.branch_inter_names u),
          has_join := Mrow.has_join }⟩
      · exact ⟨{
          branch := Mrow.branch, branch_subset := Mrow.branch_subset,
          branch_connected := Mrow.branch_connected, branch_disjoint := Mrow.branch_disjoint,
          branch_inter_names := fun u =>
            (congrArg (Mrow.branch u ∩ ·) hrange_eq).trans (Mrow.branch_inter_names u),
          has_join := Mrow.has_join }⟩
    have h2 : (Rrow.map (reindexPiece (embR := id) (origV := id) (fun _ _ => rfl) (P_orig c)).portVert
        (reindexPiece (embR := id) (origV := id) (fun _ _ => rfl) (P_orig c)).portVert_inj).HasModel
        (P_orig c).graph ↔ R'.HasModel (P_orig c).graph := by
      constructor <;> rintro ⟨Mrow⟩
      · exact ⟨{
          branch := Mrow.branch, branch_subset := Mrow.branch_subset,
          branch_connected := Mrow.branch_connected, branch_disjoint := Mrow.branch_disjoint,
          branch_inter_names := fun u =>
            (congrArg (Mrow.branch u ∩ ·) hrange_eq.symm).trans (Mrow.branch_inter_names u),
          has_join := Mrow.has_join }⟩
      · exact ⟨{
          branch := Mrow.branch, branch_subset := Mrow.branch_subset,
          branch_connected := Mrow.branch_connected, branch_disjoint := Mrow.branch_disjoint,
          branch_inter_names := fun u =>
            (congrArg (Mrow.branch u ∩ ·) hrange_eq).trans (Mrow.branch_inter_names u),
          has_join := Mrow.has_join }⟩
    exact h1.trans ((htfc R' hR'_tp).trans h2.symm)
  have hLinks : ∀ S : Finset ℕ, S ⊆ Finset.range C_R.n → S.card ≤ k →
      J.HasDisjointPaths S (Ω.toFinset.image id) S.card := by
    intro S hS hSk
    have hSsub : S ⊆ Finset.range nR := hCR_n ▸ hS
    have hSorig_sub : S.image id ⊆ Finset.range nR := by simpa using hSsub
    exact hasDisjointPaths_of_compaction hG hCR_valid hLinked.1 hLinked.2.1
      (fun v hv => hCR_n ▸ Finset.mem_range.mp hv)
      (fun i hi => Finset.mem_range.mpr (hCR_n ▸ hi))
      (fun _ _ => rfl) (fun _ _ => rfl)
      hCR_adj hports_sub A_orig A_new hrep_term hS
      (hLinked.2.2.2 (S.image id) hSorig_sub (le_trans Finset.card_image_le hSk))
  exact ⟨{
    R := Finset.range nR
    hLinked := hLinked
    J_valid := hProps.jValid
    C_R := C_R
    C_R_valid := hCR_valid
    embR := id
    origV := id
    embR_lt := fun v hv => hCR_n ▸ Finset.mem_range.mp hv
    origV_mem := fun i hi => Finset.mem_range.mpr (hCR_n ▸ hi)
    embR_origV := fun _ _ => rfl
    origV_embR := fun _ _ => rfl
    C_R_adj_iff := hCR_adj
    numC := numC
    ports := ports
    ports_sub := hports_sub
    ports_card_lt := hports_lt
    P_orig := P_orig
    A_orig := A_orig
    P_new := P_new
    A_new := A_new
    rep_simple := fun c => (hGoodAll c.1 c.2).1
    rep_order_le := fun c => (hGoodAll c.1 c.2).2.2.1
    rep_portVert_range := hrep_pv_range
    rep_term_eq := hrep_term
    rep_shape := fun c => by rw [hports_card c]; exact (hGoodAll c.1 c.2).2.2.2.2
    hLinks := hLinks },
    fun _ _ => rfl⟩

/-- Arithmetic budget bounds for the MISS and HIT branches of Lemma 8.1 (`Cylinder`). -/
theorem cyl_miss_budget_bounds {C_lean : ℕ → ℕ} {C'_lean C_disk : ℕ}
    {m_rm T_m : ℕ → ℕ} {T_rm T_rim : ℕ × ℕ → ℕ → ℕ}
    {u N : ℕ} (hu : 4 ≤ u) :
    let k := cylK u
    let M := cylM m_rm u
    let tLb := linkedBagTimeConst C_lean C'_lean k
    let R_rim := rimBudgetRange T_rim m_rm u N
    let U := R_rim + (M * M + 1) * (N + 1)
    let B := cylBudget C_lean C'_lean C_disk m_rm T_m T_rm T_rim u N
    3 ≤ M ∧ 40 ≤ k ∧
    liftTimeConst C_disk (k - 1) ≤ liftTimeConst C_disk k ∧
    12000 * C_disk + 6800 ≤ liftTimeConst C_disk 3 ∧
    200 * (k + 1) + 12000 * C_disk + 6000 ≤ liftTimeConst C_disk k ∧
    200000 * (liftTimeConst C_disk k + 1) * (liftTimeConst C_disk 3 + 1) * U +
      tLb * (N + 1) + sumBoundCost T_m k + cylCompactOnRelabBudget m_rm T_rm k N ≤ B ∧
    100 * C_disk * (N + 1) + 10000 ≤ B := by
  dsimp only
  have hM3 : 3 ≤ cylM m_rm u := three_le_compactOrderBound m_rm (cylK u)
  have hk40 : 40 ≤ cylK u := by unfold cylK; wr_omega
  have hLmono : liftTimeConst C_disk (cylK u - 1) ≤ liftTimeConst C_disk (cylK u) := by
    unfold liftTimeConst; wr_omega
  have hL3 : 12000 * C_disk + 6800 ≤ liftTimeConst C_disk 3 := by
    unfold liftTimeConst; wr_omega
  have hLk : 200 * (cylK u + 1) + 12000 * C_disk + 6000 ≤ liftTimeConst C_disk (cylK u) := by
    unfold liftTimeConst; wr_omega
  have hUpos : N + 1 ≤ rimBudgetRange T_rim m_rm u N + (cylM m_rm u * cylM m_rm u + 1) * (N + 1) := by
    have h1 : 1 * (N + 1) ≤ (cylM m_rm u * cylM m_rm u + 1) * (N + 1) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  have hLmul : 200000 * (liftTimeConst C_disk (cylK u) + 1) * (liftTimeConst C_disk 3 + 1) ≤
      cylLiftMult C_disk (cylK u) := by
    unfold cylLiftMult
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hmain : 200000 * (liftTimeConst C_disk (cylK u) + 1) * (liftTimeConst C_disk 3 + 1) *
        (rimBudgetRange T_rim m_rm u N + (cylM m_rm u * cylM m_rm u + 1) * (N + 1)) +
      linkedBagTimeConst C_lean C'_lean (cylK u) * (N + 1) + sumBoundCost T_m (cylK u) +
      cylCompactOnRelabBudget m_rm T_rm (cylK u) N ≤
      cylBudget C_lean C'_lean C_disk m_rm T_m T_rm T_rim u N := by
    unfold cylBudget; dsimp only
    have h1 := Nat.mul_le_mul_right
      (rimBudgetRange T_rim m_rm u N + (cylM m_rm u * cylM m_rm u + 1) * (N + 1)) hLmul
    wr_omega
  have hhit : 100 * C_disk * (N + 1) + 10000 ≤
      cylBudget C_lean C'_lean C_disk m_rm T_m T_rm T_rim u N := by
    have h1 : 100 * C_disk + 10000 ≤
        200000 * (liftTimeConst C_disk (cylK u) + 1) * (liftTimeConst C_disk 3 + 1) := by
      have ha : 1 ≤ liftTimeConst C_disk (cylK u) + 1 := Nat.succ_pos _
      have hb : 12000 * C_disk + 6800 ≤ liftTimeConst C_disk 3 + 1 := by wr_linarith only [hL3]
      have hmul1 : 200000 ≤ 200000 * (liftTimeConst C_disk (cylK u) + 1) :=
        Nat.le_mul_of_pos_right _ ha
      have hmul2 : 200000 * (12000 * C_disk + 6800) ≤
          200000 * (liftTimeConst C_disk (cylK u) + 1) * (liftTimeConst C_disk 3 + 1) :=
        Nat.mul_le_mul hmul1 hb
      wr_linarith only [hmul2]
    have h2 : 100 * C_disk * (N + 1) + 10000 ≤ (100 * C_disk + 10000) * (N + 1) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 10000 (Nat.succ_pos N)) _
    have h3 : (100 * C_disk + 10000) * (N + 1) ≤
        200000 * (liftTimeConst C_disk (cylK u) + 1) * (liftTimeConst C_disk 3 + 1) *
          (rimBudgetRange T_rim m_rm u N + (cylM m_rm u * cylM m_rm u + 1) * (N + 1)) :=
      Nat.mul_le_mul h1 hUpos
    exact le_trans h2 (le_trans h3 (le_trans (le_trans (le_trans (Nat.le_add_right _ _)
      (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) hmain))
  exact ⟨hM3, hk40, hLmono, hL3, hLk, hmain, hhit⟩

/-- Pure size bounds for `J`, `T`, `S_pad`, `cylExtScrSpace`, and `cylExtOutCap` on the MISS branch. -/
theorem cyl_miss_graph_sizes {G J T : Graph} {Ω : List ℕ} {M pad cLen wLen ehLen R_rim : ℕ}
    (hM3 : 3 ≤ M) (hΩ_le : Ω.length ≤ G.n) (hΩ_pos : 1 ≤ Ω.length)
    (hJn : J.n ≤ G.n + G.n * M) (hJm : J.m ≤ G.m + G.n * (M * M))
    (hTn : T.n ≤ J.n) (hTm : T.m ≤ J.m + 3 * J.n)
    (hpad : pad = cylPadCount T G.size)
    (hA : cLen + wLen + ehLen ≤ R_rim) :
    let N := G.size
    let S_pad : Society := ⟨padLoops T Ω pad, Ω⟩
    let U := R_rim + (M * M + 1) * (N + 1)
    let capE := T.m + 2 * Ω.length + 2 * cLen
    J.size ≤ 2 * M * M * N ∧
    T.size ≤ 8 * M * M * N ∧
    N ≤ S_pad.size ∧ S_pad.size ≤ 8 * M * M * N ∧
    pad ≤ N ∧
    S_pad.encode.length ≤ 20 * (M * M + 1) * (N + 1) ∧
    capE ≤ 12 * U ∧
    cylExtScrSpace T.n T.m Ω.length cLen ehLen ≤ 3000 * U ∧
    cylExtOutCap T.n T.m Ω.length cLen wLen ehLen ≤ 700 * U := by
  dsimp only
  have hGsz : G.size = G.n + G.m := rfl
  have hJsz : J.size = J.n + J.m := rfl
  have hTsz : T.size = T.n + T.m := rfl
  have hN1 : 1 ≤ G.size := by wr_omega
  have hMM_ge9 : 9 ≤ M * M := Nat.mul_le_mul hM3 hM3
  have hMM : 1 + M ≤ M * M := by
    have : 3 * M ≤ M * M := Nat.mul_le_mul_right M hM3
    wr_omega
  have h2MM_eq : 2 * M * M = 2 * (M * M) := by ring
  have h2MM_pos : 1 ≤ 2 * M * M := by rw [h2MM_eq]; wr_omega
  have hJ_le : J.size ≤ 2 * M * M * G.size := by
    have h1 : G.n * (1 + M + M * M) ≤ G.n * (2 * M * M) :=
      Nat.mul_le_mul_left G.n (by rw [h2MM_eq]; wr_omega)
    have h1' : G.n + G.n * M + G.n * (M * M) = G.n * (1 + M + M * M) := by ring
    have h2 : G.m ≤ G.m * (2 * M * M) := Nat.le_mul_of_pos_right G.m h2MM_pos
    have h3 : G.n * (2 * M * M) + G.m * (2 * M * M) = 2 * M * M * G.size := by rw [hGsz]; ring
    wr_omega
  have h8MM_eq : 8 * M * M * G.size = 8 * (M * M * G.size) := by ring
  have h8MM_pos : 1 ≤ 8 * M * M := by
    have : 8 * M * M = 8 * (M * M) := by ring
    wr_omega
  have hT_le : T.size ≤ 8 * M * M * G.size := by
    have h1 : T.size ≤ 4 * J.size := by wr_omega
    have h2 : 4 * (2 * M * M * G.size) = 8 * M * M * G.size := by ring
    wr_omega
  have hSp_lo : G.size ≤ (Society.mk (padLoops T Ω pad) Ω).size := by
    change G.size ≤ (padLoops T Ω pad).size
    rw [hpad]; exact cylPadCount_size_ge T Ω G.size
  have hSp_hi : (Society.mk (padLoops T Ω pad) Ω).size ≤ 8 * M * M * G.size := by
    change (padLoops T Ω pad).n + (padLoops T Ω pad).m ≤ 8 * M * M * G.size
    rw [padLoops_n, padLoops_m, hpad]; unfold cylPadCount
    have h1 : G.size ≤ 8 * M * M * G.size := Nat.le_mul_of_pos_left G.size h8MM_pos
    wr_omega
  have hpad_le : pad ≤ G.size := by rw [hpad]; unfold cylPadCount; wr_omega
  have hMMN : M * M * G.size ≤ (M * M + 1) * (G.size + 1) :=
    Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have hN_le_prod : G.size + 1 ≤ (M * M + 1) * (G.size + 1) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  have hN_U : G.size + 1 ≤ R_rim + (M * M + 1) * (G.size + 1) := by wr_omega
  have hMMN_U : M * M * G.size ≤ R_rim + (M * M + 1) * (G.size + 1) := by wr_omega
  have hSp_enc : (Society.mk (padLoops T Ω pad) Ω).encode.length ≤ 20 * (M * M + 1) * (G.size + 1) := by
    simp only [Society.encode, List.length_append, graph_encode_length, padLoops_m, encList, List.length_cons]
    have hTm_le : T.m ≤ 8 * (M * M * G.size) := by wr_omega
    have h20 : 20 * (M * M + 1) * (G.size + 1) = 20 * ((M * M + 1) * (G.size + 1)) := by ring
    wr_omega
  have hcapE : T.m + 2 * Ω.length + 2 * cLen ≤ 12 * (R_rim + (M * M + 1) * (G.size + 1)) := by
    have hTm_le : T.m ≤ 8 * (M * M * G.size) := by wr_omega
    wr_omega
  have hscr : cylExtScrSpace T.n T.m Ω.length cLen ehLen ≤
      3000 * (R_rim + (M * M + 1) * (G.size + 1)) := by
    unfold cylExtScrSpace cylExtStage1Space cylExtStage2Space cylExtPrepSpace cylExtRawCap
      p0BufSpace cylPlanarAScrSpace Planarity.planaritySpace cylExtRecs2ScrSpace diskExpandSpace
    dsimp only
    have hTn_le : T.n ≤ 8 * (M * M * G.size) := by wr_omega
    have hTm_le : T.m ≤ 8 * (M * M * G.size) := by wr_omega
    wr_omega
  have hout : cylExtOutCap T.n T.m Ω.length cLen wLen ehLen ≤
      700 * (R_rim + (M * M + 1) * (G.size + 1)) := by
    unfold cylExtOutCap
    have hTn_le : T.n ≤ 8 * (M * M * G.size) := by wr_omega
    have hTm_le : T.m ≤ 8 * (M * M * G.size) := by wr_omega
    wr_omega
  exact ⟨hJ_le, hT_le, hSp_lo, hSp_hi, hpad_le, hSp_enc, hcapE, hscr, hout⟩

end

/-! ## Section 2: `cylRelabelSoc` — vertex-permutation relabeling of a society -/

@[expose] public section

private lemma cylMP_block_merge_eq {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma cylMP_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

/-- Space (in words) allocated by `cylRelabelSoc` at `dst` for `(G, Ω)`. -/
def cylRelabelSocSpace (gN gM omLen : ℕ) : ℕ :=
  gN + gN + (2 + 2 * gM) + (1 + omLen)

/-- Time credit bound of `cylRelabelSoc` on `(G, Ω)`. -/
def cylRelabelSocCost (gN gM omLen : ℕ) : ℕ :=
  130 * gN + 110 * gM + 40 * omLen + 300

/-- Build `(perm, inv)` moving the bag marked at `mbPtr` to `0 .. nR - 1`, and emit the relabeled
graph `G_π` and `encList (Ω.map π)` contiguously at `dst`. Returns `nR`. -/
wram_def cylRelabelSoc (permP relGP relAP : ℕ) (gPtr, omPtr, omLen, mbPtr, dst) {
  n := mem[gPtr]
  m := mem[gPtr + 1]
  permPtr := dst
  invPtr := permPtr + n
  gOut := invPtr + n
  nR := permP(mbPtr, n, permPtr, invPtr)
  u1 := relGP(gPtr, permPtr, gOut)
  omOut := gOut + 2 + m + m
  mem[omOut] := omLen
  u2 := relAP(omPtr, omLen, permPtr, omOut + 1)
  return nR
}

def cylRelabelSocSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (G, Ω, M_R) args => ⨆ (gPtr : ℕ) (omPtr : ℕ) (mbPtr : ℕ) (dst : ℕ),
    ⌜args = [gPtr, omPtr, Ω.length, mbPtr, dst] ∧
      (Society.mk G Ω).IsValid ∧ M_R.length = G.n ∧
      gPtr + G.encode.length < 2 ^ w ∧
      omPtr + Ω.length < 2 ^ w ∧
      mbPtr + G.n < 2 ^ w ∧
      dst + cylRelabelSocSpace G.n G.m Ω.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.list omPtr Ω *
    Assn.list mbPtr M_R *
    Assn.free dst (cylRelabelSocSpace G.n G.m Ω.length) *
    $ (cylRelabelSocCost G.n G.m Ω.length : ℤ)
  post := fun (G, Ω, M_R) args v => ⨆ (gPtr : ℕ) (omPtr : ℕ) (mbPtr : ℕ) (dst : ℕ),
    let P := buildPermArr M_R G.n
    let Q := buildInvArr M_R G.n
    let π : ℕ → ℕ := fun x => P.getD x 0
    ⌜args = [gPtr, omPtr, Ω.length, mbPtr, dst] ∧
      v = buildPermCount M_R G.n⌝ *
    Assn.list gPtr G.encode *
    Assn.list omPtr Ω *
    Assn.list mbPtr M_R *
    Assn.list dst P *
    Assn.list (dst + G.n) Q *
    Assn.list (dst + G.n + G.n) (relabelGraph π G).encode *
    Assn.list (dst + G.n + G.n + G.encode.length) (encList (Ω.map π))

theorem cylRelabelSoc_collapse {dst : ℕ} {G : Graph} {Ω M_R : List ℕ} :
    let P := buildPermArr M_R G.n
    let Q := buildInvArr M_R G.n
    let π : ℕ → ℕ := fun x => P.getD x 0
    Assn.list dst P *
    Assn.list (dst + G.n) Q *
    Assn.list (dst + G.n + G.n) (relabelGraph π G).encode *
    Assn.list (dst + G.n + G.n + G.encode.length) (encList (Ω.map π)) ≤
      Assn.block dst (cylRelabelSocSpace G.n G.m Ω.length) := by
  dsimp only
  obtain ⟨hPlen, hQlen, _⟩ := buildPerm_isVertPerm M_R G.n
  have hGenc : (relabelGraph (fun x => (buildPermArr M_R G.n).getD x 0) G).encode.length = G.encode.length := by
    rw [graph_encode_length, graph_encode_length, relabelGraph_m]
  have hGenc' : G.encode.length = 2 + 2 * G.m := graph_encode_length G
  have hΩlen : (encList (Ω.map fun x => (buildPermArr M_R G.n).getD x 0)).length = 1 + Ω.length := by
    simp [encList]; wr_omega
  calc _ ≤ Assn.block dst G.n * Assn.block (dst + G.n) G.n *
            Assn.block (dst + G.n + G.n) G.encode.length *
            Assn.block (dst + G.n + G.n + G.encode.length) (1 + Ω.length) :=
          Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le (Assn.list_le_block hPlen) (Assn.list_le_block hQlen))
              (Assn.list_le_block hGenc))
            (Assn.list_le_block hΩlen)
    _ = Assn.block dst (cylRelabelSocSpace G.n G.m Ω.length) := by
        rw [cylMP_block_merge_eq rfl, cylMP_block_merge_eq (by wr_omega), cylMP_block_merge_eq (by wr_omega)]
        exact congrArg (Assn.block dst) (by unfold cylRelabelSocSpace; wr_omega)

theorem cylRelabelSoc_meets {w : ℕ} {p : Program} {f permP relGP relAP : ℕ}
    (hp : p.procs[f]? = some (cylRelabelSoc permP relGP relAP))
    (hperm : Meets w p permP ((buildVertPermSpec w).withCost fun M _ => 130 * M.length + 80))
    (hrelG : Meets w p relGP ((relabelGraphSpec w).withCost fun x _ => 110 * x.1.m + 100))
    (hrelA : Meets w p relAP ((relabelArrSpec w).withCost fun x _ => 40 * x.1.length + 30)) :
    Meets w p f (cylRelabelSocSpec w) := by
  sep_enter ⟨G, Ω, M_R⟩ with hSG hMlen hgFit homFit hmbFit hdstFit hw1
  have hG : G.IsValid := hSG.1
  have hGenc : G.encode.length = 2 + 2 * G.m := graph_encode_length G
  have hsp : cylRelabelSocSpace G.n G.m Ω.length =
      G.n + (G.n + (G.encode.length + (1 + Ω.length))) := by
    unfold cylRelabelSocSpace; wr_omega
  sep_apply (congrArg (Assn.free dst) hsp)
  sep_apply cylMP_free_split dst G.n _
  sep_apply cylMP_free_split (dst + G.n) G.n _
  sep_apply cylMP_free_split (dst + G.n + G.n) G.encode.length _
  sep_apply cylMP_free_split (dst + G.n + G.n + G.encode.length) 1 Ω.length
  sep_apply (show Assn.free (dst + G.n + G.n + G.encode.length) 1 =
      (dst + G.n + G.n + G.encode.length ↦ 0) by simp [Assn.free, Assn.list])
  sep_apply Wram.list_encode_eq gPtr G
  sep_step; sep_step -- n, m
  sep_apply (Wram.list_encode_eq gPtr G).symm
  sep_step; sep_step; sep_step -- permPtr, invPtr, gOut
  sep_apply (congrArg (Assn.free dst) hMlen.symm)
  sep_apply (congrArg (Assn.free (dst + G.n)) hMlen.symm)
  sep_step from M_R -- nR := permP(...)
  obtain ⟨hPlen, _⟩ := buildPerm_isVertPerm M_R G.n
  sep_step from (G, buildPermArr M_R G.n) -- u1 := relGP(...)
  sep_step -- omOut := gOut + 2 + m + m
  have homOut_eq : omOut = dst + G.n + G.n + G.encode.length := by wr_omega
  subst homOut_eq
  sep_step -- mem[omOut] := omLen
  have hΩlt : ∀ x ∈ Ω, x < (buildPermArr M_R G.n).length := fun x hx => by
    rw [hPlen]; exact hSG.2.2 x hx
  sep_step from (Ω, buildPermArr M_R G.n) -- u2 := relAP(...)
  sep_apply (show (dst + G.n + G.n + G.encode.length ↦ Ω.length) *
      Assn.list (dst + G.n + G.n + G.encode.length + 1)
        (Ω.map fun x => (buildPermArr M_R G.n).getD x 0) =
      Assn.list (dst + G.n + G.n + G.encode.length)
        (encList (Ω.map fun x => (buildPermArr M_R G.n).getD x 0)) by
    simp [encList, Assn.list_cons])
  sep_step -- return nR
  · unfold cylRelabelSocCost; rw [hMlen]; wr_omega
  · rw [hMlen] at hnR; exact hnR

/-! ## Section 3: `cylRunExtRend` — compute scratch/output layout and run `cylBuildExteriorRendition` -/

/-- Compute `outPtr = scr + cylExtScrSpace ...` and `endPtr = outPtr + cylExtOutCap ...`
from `(T, A_pad, omLen)`, storing `outPtr` at `rtSlot` and returning `endPtr`. -/
wram_def cylExtLayout (tPtr, aPtr, omLen, scr, rtSlot) {
  tN := mem[tPtr]
  tM := mem[tPtr + 1]
  cLen := mem[aPtr]
  rePtr := aPtr + 1 + cLen
  reLen := mem[rePtr]
  wPtr := rePtr + 1 + reLen
  wLen := mem[wPtr]
  ehLen := mem[wPtr + 1 + wLen]
  capE := tM + 2 * omLen + 2 * cLen
  sA := 89 * tN + 39 * tM
  sB := 146 * capE + 4 * omLen
  sC := 4 * cLen + ehLen + 305
  outPtr := scr + sA + sB + sC
  mem[rtSlot] := outPtr
  oA := 16 * tN + 42 * tM
  oB := 16 * capE + cLen
  endPtr := outPtr + oA + oB + wLen + ehLen + 12
  return endPtr
}

/-- Compute layout via `cylExtLayout`, invoke `cylBuildExteriorRendition`, and return `outPtr + outCap`. -/
wram_def cylRunExtRend (layoutP extRendP : ℕ) (tPtr, aPtr, omPtr, omLen, scr, rtSlot) {
  endPtr := layoutP(tPtr, aPtr, omLen, scr, rtSlot)
  outPtr := mem[rtSlot]
  u := extRendP(tPtr, aPtr, omPtr, omLen, scr, outPtr)
  return endPtr
}

private lemma cylExtScrSpace_formula (tN tM omLen cLen ehLen : ℕ) :
    cylExtScrSpace tN tM omLen cLen ehLen =
      89 * tN + 39 * tM + 146 * (tM + 2 * omLen + 2 * cLen) + 4 * omLen + 4 * cLen + ehLen + 305 := by
  unfold cylExtScrSpace cylExtStage1Space cylExtStage2Space cylExtPrepSpace cylExtRawCap
    p0BufSpace cylPlanarAScrSpace Planarity.planaritySpace cylExtRecs2ScrSpace diskExpandSpace
  ring

private lemma cylMP_rimAnswer_split (aPtr : ℕ) (A : RimAnswer) :
    Assn.list aPtr A.encode =
      (aPtr ↦ A.rim.length) * Assn.list (aPtr + 1) A.rim *
      (aPtr + 1 + A.rim.length ↦ A.rimEdges.length) *
      Assn.list (aPtr + 1 + A.rim.length + 1) A.rimEdges *
      (aPtr + 1 + A.rim.length + 1 + A.rimEdges.length ↦ A.insideVerts.length) *
      Assn.list (aPtr + 1 + A.rim.length + 1 + A.rimEdges.length + 1) A.insideVerts *
      (aPtr + 1 + A.rim.length + 1 + A.rimEdges.length + 1 + A.insideVerts.length ↦ A.insideEdges.length) *
      Assn.list (aPtr + 1 + A.rim.length + 1 + A.rimEdges.length + 1 + A.insideVerts.length + 1) A.insideEdges := by
  simp only [RimAnswer.encode, encList, Assn.list_append, Assn.list_cons,
    List.length_cons, List.length_append]
  have h1 : aPtr + (A.rim.length + 1) = aPtr + 1 + A.rim.length := by wr_omega
  have h2 : aPtr + (A.rim.length + 1 + (A.rimEdges.length + 1)) =
      aPtr + 1 + A.rim.length + 1 + A.rimEdges.length := by wr_omega
  have h3 : aPtr + (A.rim.length + 1 + (A.rimEdges.length + 1) + (A.insideVerts.length + 1)) =
      aPtr + 1 + A.rim.length + 1 + A.rimEdges.length + 1 + A.insideVerts.length := by wr_omega
  rw [h1, h2, h3]; ac_rfl

private lemma cylExtOutCap_formula (tN tM omLen cLen wLen ehLen : ℕ) :
    cylExtOutCap tN tM omLen cLen wLen ehLen =
      16 * tN + 42 * tM + 16 * (tM + 2 * omLen + 2 * cLen) + cLen + wLen + ehLen + 12 := by
  unfold cylExtOutCap; ring

def cylRunExtRendSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ × RimAnswer × ℕ) where
  pre := fun (T, Ω_T, d, pad, A_pad, r) args =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (scr : ℕ) (rtSlot : ℕ) (vOld : ℕ),
    let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
    let scrSp := cylExtScrSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length
    let outCap := cylExtOutCap T.n T.m Ω_T.length A_pad.rim.length A_pad.insideVerts.length A_pad.insideEdges.length
    ⌜args = [tPtr, aPtr, omPtr, Ω_T.length, scr, rtSlot] ∧
      (Society.mk T Ω_T).IsValid ∧ 4 ≤ Ω_T.length ∧ FourNeighbourOff T Ω_T ∧
      A_pad.IsValid (padLoops T Ω_T pad) Ω_T d ∧
      tPtr + T.encode.length < 2 ^ w ∧ aPtr + A_pad.encode.length < 2 ^ w ∧
      omPtr + Ω_T.length < 2 ^ w ∧
      scr + (scrSp + outCap) + 6 + r < 2 ^ w ∧ 9 < 2 ^ w⌝ *
    Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode *
    (rtSlot ↦ vOld) *
    Assn.free scr ((scrSp + outCap) + r) *
    $ ((13500 * T.n + 21800 * capE + 6300 * T.m +
        110 * (A_pad.rim.length + A_pad.insideVerts.length + A_pad.insideEdges.length) + 41300 : ℕ) : ℤ)
  post := fun (T, Ω_T, d, _, A_pad, r) args v =>
    ⨆ (tPtr : ℕ) (aPtr : ℕ) (omPtr : ℕ) (scr : ℕ) (rtSlot : ℕ) (R : Rendition),
    let scrSp := cylExtScrSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length
    let outCap := cylExtOutCap T.n T.m Ω_T.length A_pad.rim.length A_pad.insideVerts.length A_pad.insideEdges.length
    ⌜args = [tPtr, aPtr, omPtr, Ω_T.length, scr, rtSlot] ∧
      v = scr + scrSp + outCap ∧ R.encode.length ≤ outCap ∧
      R.IsRendition ⟨T, Ω_T⟩ ∧ R.IsCylindrical ∧ R.DepthAtMost ⟨T, Ω_T⟩ d⌝ *
    Assn.list tPtr T.encode * Assn.list omPtr Ω_T * Assn.list aPtr A_pad.encode *
    (rtSlot ↦ scr + scrSp) *
    Assn.block scr scrSp *
    Assn.list (scr + scrSp) R.encode *
    Assn.block (scr + scrSp + R.encode.length) (outCap - R.encode.length) *
    Assn.free v r

def cylExtLayoutSpec (w : ℕ) : Spec (Graph × ℕ × RimAnswer) where
  pre := fun (T, omLen, A_pad) args => ⨆ (tPtr : ℕ) (aPtr : ℕ) (scr : ℕ) (rtSlot : ℕ) (vOld : ℕ),
    let scrSp := cylExtScrSpace T.n T.m omLen A_pad.rim.length A_pad.insideEdges.length
    let outCap := cylExtOutCap T.n T.m omLen A_pad.rim.length A_pad.insideVerts.length A_pad.insideEdges.length
    ⌜args = [tPtr, aPtr, omLen, scr, rtSlot] ∧
      tPtr + T.encode.length < 2 ^ w ∧ aPtr + A_pad.encode.length < 2 ^ w ∧
      scr + scrSp + outCap + 6 < 2 ^ w ∧ 9 < 2 ^ w⌝ *
    Assn.list tPtr T.encode * Assn.list aPtr A_pad.encode * (rtSlot ↦ vOld)
  post := fun (T, omLen, A_pad) args v => ⨆ (tPtr : ℕ) (aPtr : ℕ) (scr : ℕ) (rtSlot : ℕ),
    let scrSp := cylExtScrSpace T.n T.m omLen A_pad.rim.length A_pad.insideEdges.length
    let outCap := cylExtOutCap T.n T.m omLen A_pad.rim.length A_pad.insideVerts.length A_pad.insideEdges.length
    ⌜args = [tPtr, aPtr, omLen, scr, rtSlot] ∧ v = scr + scrSp + outCap⌝ *
    Assn.list tPtr T.encode * Assn.list aPtr A_pad.encode * (rtSlot ↦ scr + scrSp)

section
attribute [local irreducible] cylExtScrSpace cylExtOutCap

theorem cylExtLayout_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylExtLayout) :
    Meets w p f ((cylExtLayoutSpec w).withCost fun _ _ => 220) := by
  sep_enter ⟨T, omLen, A_pad⟩ with htFit haFit hscrFit hw9
  have hA_len : A_pad.encode.length = 4 + A_pad.rim.length + A_pad.rimEdges.length +
      A_pad.insideVerts.length + A_pad.insideEdges.length := by
    simp [RimAnswer.encode, encList]; ring
  sep_apply Wram.list_encode_eq tPtr T
  sep_step; sep_step -- tN, tM
  sep_apply (Wram.list_encode_eq tPtr T).symm
  sep_apply cylMP_rimAnswer_split aPtr A_pad
  sep_step -- cLen
  sep_step -- rePtr
  have hre_eq : rePtr = aPtr + 1 + A_pad.rim.length := by wr_omega
  subst hre_eq
  sep_step -- reLen
  sep_step -- wPtr
  have hw_eq : wPtr = aPtr + 1 + A_pad.rim.length + 1 + A_pad.rimEdges.length := by wr_omega
  subst hw_eq
  sep_step -- wLen
  sep_step -- ehLen
  sep_apply (cylMP_rimAnswer_split aPtr A_pad).symm
  clear hA_len
  have hscr_eq := cylExtScrSpace_formula T.n T.m omLen A_pad.rim.length A_pad.insideEdges.length
  have hout_eq := cylExtOutCap_formula T.n T.m omLen A_pad.rim.length A_pad.insideVerts.length A_pad.insideEdges.length
  wr_set capE_v := T.m + 2 * omLen + 2 * A_pad.rim.length
  have hbound_all : scr + (89 * T.n + 39 * T.m + 146 * capE_v + 4 * omLen + 4 * A_pad.rim.length +
      A_pad.insideEdges.length + 305) + (16 * T.n + 42 * T.m + 16 * capE_v + A_pad.rim.length +
      A_pad.insideVerts.length + A_pad.insideEdges.length + 12) + 6 < 2 ^ w := by wr_omega
  sep_step -- capE
  have hcap_eq : capE = capE_v := by wr_omega
  subst hcap_eq
  sep_step; sep_step; sep_step -- sA, sB, sC
  sep_step -- outPtr
  have houtP_eq : outPtr = scr + cylExtScrSpace T.n T.m omLen A_pad.rim.length A_pad.insideEdges.length := by wr_omega
  subst houtP_eq
  sep_step -- mem[rtSlot] := outPtr
  sep_step; sep_step -- oA, oB
  sep_step -- endPtr
  have hend_eq : endPtr = scr + cylExtScrSpace T.n T.m omLen A_pad.rim.length A_pad.insideEdges.length +
      cylExtOutCap T.n T.m omLen A_pad.rim.length A_pad.insideVerts.length A_pad.insideEdges.length := by wr_omega
  subst hend_eq
  sep_step -- return endPtr

theorem cylRunExtRend_meets {w : ℕ} {p : Program} {f layoutP extRendP : ℕ}
    (hp : p.procs[f]? = some (cylRunExtRend layoutP extRendP))
    (hlay : Meets w p layoutP ((cylExtLayoutSpec w).withCost fun _ _ => 220))
    (hext : Meets w p extRendP ((cylBuildExteriorRenditionSpec w).withCost fun x _ =>
      let (T, Ω_T, _, _, A_pad) := x
      let capE := T.m + 2 * Ω_T.length + 2 * A_pad.rim.length
      13500 * T.n + 21800 * capE + 6300 * T.m +
        110 * (A_pad.rim.length + A_pad.insideVerts.length + A_pad.insideEdges.length) + 41000)) :
    Meets w p f (cylRunExtRendSpec w) := by
  sep_enter ⟨T, Ω_T, d, pad, A_pad, r⟩ with hS hΩ4 h4n hA_pad htFit haFit homFit hscrFit hw9
  have hscr_eq := cylExtScrSpace_formula T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length
  have hout_eq := cylExtOutCap_formula T.n T.m Ω_T.length A_pad.rim.length A_pad.insideVerts.length A_pad.insideEdges.length
  have hcap16 : 16 * (T.m + 2 * Ω_T.length + 2 * A_pad.rim.length) + 16 * T.m + 8 * T.n + 16 < 2 ^ w := by wr_omega
  sep_step from (T, Ω_T.length, A_pad) -- endPtr := layoutP(...)
  sep_step -- outPtr := mem[rtSlot]
  sep_apply (congrArg (Assn.free scr) (show
    (cylExtScrSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length +
      cylExtOutCap T.n T.m Ω_T.length A_pad.rim.length A_pad.insideVerts.length A_pad.insideEdges.length) + r =
    cylExtScrSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length +
      (cylExtOutCap T.n T.m Ω_T.length A_pad.rim.length A_pad.insideVerts.length A_pad.insideEdges.length + r) by ring))
  sep_apply cylMP_free_split scr _ _
  sep_apply cylMP_free_split (scr + cylExtScrSpace T.n T.m Ω_T.length A_pad.rim.length A_pad.insideEdges.length) _ r
  sep_step from (T, Ω_T, d, pad, A_pad) -- u := extRendP(...)
  sep_step -- return endPtr

end

/-! ## Section 4: `cylRunLift` — patch `pRJ`, invoke `Lift`, and relabel output rendition -/

/-- Patch `mem[hdrPtr + 9] := rjPtr`, invoke `Lift(s, d, hdrPtr, hp)`, relabel the lifted
rendition via `invPtr` at `v1`, store `(v1, rLen2)` at `(hp, hp + 1)`, and return `v1 + rLen2`. -/
wram_def cylRunLift (liftP relRP : ℕ) (s, d, hdrPtr, rjPtr, invPtr, hp) {
  mem[hdrPtr + 9] := rjPtr
  v1 := liftP(s, d, hdrPtr, hp)
  outPtr := mem[hp]
  rLen := mem[hp + 1]
  rLen2 := relRP(outPtr, invPtr, v1)
  mem[hp] := v1
  mem[hp + 1] := rLen2
  return v1 + rLen2
}

def cylRunLiftSpec (w C_disk : ℕ) :
    Spec (LiftInputData × LiftPtrs × Graph × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (D, ptrs, G_orig, Ω_orig, P, Q, r) args =>
    ⨆ (hdrPtr : ℕ) (invPtr : ℕ) (hp : ℕ) (pRJ_old : ℕ),
    let L := liftTimeConst C_disk D.s * (D.inputSize + 1)
    let π : ℕ → ℕ := fun x => P.getD x 0
    let π_inv : ℕ → ℕ := fun x => Q.getD x 0
    let ptrs0 : LiftPtrs := { ptrs with pRJ := pRJ_old }
    ⌜args = [D.s, D.d, hdrPtr, ptrs.pRJ, invPtr, hp] ∧
      D.IsValid ∧ D.s < 2 ^ w ∧ D.d < 2 ^ w ∧
      ptrs.Fits w hdrPtr D ∧
      (Society.mk G_orig Ω_orig).IsValid ∧
      P.length = G_orig.n ∧ Q.length = G_orig.n ∧
      IsVertPerm G_orig.n π π_inv ∧
      D.G = relabelGraph π G_orig ∧ D.Ω = Ω_orig.map π ∧
      invPtr + G_orig.n < 2 ^ w ∧
      hp + (L + L) + r < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list hdrPtr ptrs0.toList *
    Assn.list ptrs.pG D.G.encode *
    Assn.list ptrs.pJ D.J.encode *
    Assn.list ptrs.pΩ (encList D.Ω) *
    Assn.list ptrs.pPorts (encLists D.portsList) *
    Assn.list ptrs.pOVG D.ownerVG *
    Assn.list ptrs.pOVJ D.ownerVJ *
    Assn.list ptrs.pOEG D.ownerEG *
    Assn.list ptrs.pOEJ D.ownerEJ *
    Assn.list ptrs.pBase D.baseJtoG *
    Assn.list ptrs.pRJ D.R_J.encode *
    Assn.list invPtr Q *
    Assn.free hp ((L + L) + r) *
    $ ((152 * L + 400 : ℕ) : ℤ)
  post := fun (D, ptrs, G_orig, Ω_orig, _, Q, r) args v =>
    ⨆ (hdrPtr : ℕ) (invPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (R_out : Rendition),
    let L := liftTimeConst C_disk D.s * (D.inputSize + 1)
    ⌜args = [D.s, D.d, hdrPtr, ptrs.pRJ, invPtr, hp] ∧
      hp + 2 ≤ outPtr ∧ v = outPtr + R_out.encode.length ∧
      R_out.encode.length ≤ L ∧ v ≤ hp + (L + L) ∧
      R_out.IsRendition ⟨G_orig, Ω_orig⟩ ∧ R_out.IsCylindrical ∧
      R_out.DepthAtMost ⟨G_orig, Ω_orig⟩ (D.d + 2 * (D.s / 2) + 6)⌝ *
    liftInputAssn hdrPtr ptrs D *
    Assn.list invPtr Q *
    (hp ↦ outPtr) * (hp + 1 ↦ R_out.encode.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr R_out.encode *
    Assn.free v r

private lemma liftPtrs_set9 (ptrs : LiftPtrs) (pOld : ℕ) :
    ({ ptrs with pRJ := pOld } : LiftPtrs).toList.set 9 ptrs.pRJ = ptrs.toList := by
  cases ptrs; rfl

theorem cylRunLift_meets {w C_disk : ℕ} {p : Program} {f liftP relRP : ℕ}
    (hp_proc : p.procs[f]? = some (cylRunLift liftP relRP))
    (hlift : Meets w p liftP (liftSpec w (fun s N => liftTimeConst C_disk s * (N + 1))))
    (hrelR : Meets w p relRP ((relabelRenditionSpec w).withCost fun x _ => 150 * x.1.encode.length + 280)) :
    Meets w p f (cylRunLiftSpec w C_disk) := by
  sep_enter ⟨D, ptrs, G_orig, Ω_orig, P, Q, r⟩ with
    hD hsW hdW hFits hSorig hPlen hQlen hπ hDG hDΩ hinvFit hhpFit hw1
  wr_set L := liftTimeConst C_disk D.s * (D.inputSize + 1)
  have h10 : ({ ptrs with pRJ := pRJ_old } : LiftPtrs).toList.length = 10 := rfl
  sep_step -- mem[hdrPtr + 9] := rjPtr
  sep_apply (congrArg (Assn.list hdrPtr) (liftPtrs_set9 ptrs pRJ_old))
  have hpack : Assn.list hdrPtr ptrs.toList * Assn.list ptrs.pG D.G.encode *
      Assn.list ptrs.pJ D.J.encode * Assn.list ptrs.pΩ (encList D.Ω) *
      Assn.list ptrs.pPorts (encLists D.portsList) * Assn.list ptrs.pOVG D.ownerVG *
      Assn.list ptrs.pOVJ D.ownerVJ * Assn.list ptrs.pOEG D.ownerEG *
      Assn.list ptrs.pOEJ D.ownerEJ * Assn.list ptrs.pBase D.baseJtoG *
      Assn.list ptrs.pRJ D.R_J.encode = liftInputAssn hdrPtr ptrs D := rfl
  sep_apply hpack
  sep_apply (congrArg (Assn.free hp) (show (L + L) + r = L + (L + r) by ring))
  sep_step from (D, ptrs, hdrPtr, hp, L + r)
    with hRG hCylG hDepG hout_lo hout_hi hv1_hi -- v1 := liftP(...)
  sep_step; sep_step -- outPtr, rLen
  have hRlen_le : R_G.encode.length ≤ L := by wr_omega
  have hfree_split : L + r = R_G.encode.length + ((L - R_G.encode.length) + r) := by wr_omega
  sep_apply (congrArg (Assn.free v1) hfree_split)
  sep_apply cylMP_free_split v1 R_G.encode.length ((L - R_G.encode.length) + r)
  have hGn_eq : D.G.n = G_orig.n := by rw [hDG, relabelGraph_n]
  have hnode : ∀ v, R_G.map.IsNode v → v < Q.length := fun v hv => by
    rw [hQlen, ← hGn_eq]; exact hRG.2.2.1 v hv
  have hcbd : ∀ c ∈ R_G.cells, (∀ v ∈ c.ports, v < Q.length) ∧ (∀ v ∈ c.verts, v < Q.length) := fun c hc => by
    have hcvalid := hRG.2.2.2.2.1 c hc
    refine ⟨fun v hv => by rw [hQlen, ← hGn_eq]; exact hcvalid.2.2.1 v (hcvalid.2.1 v hv),
      fun v hv => by rw [hQlen, ← hGn_eq]; exact hcvalid.2.2.1 v hv⟩
  have hQw : ∀ u < Q.length, Q.getD u 0 + 1 < 2 ^ w := fun u hu => by
    have hlt : Q.getD u 0 < G_orig.n := hπ.2.1 u (hQlen ▸ hu)
    have hGn_lt : G_orig.n ≤ D.inputSize := by unfold LiftInputData.inputSize Graph.size; wr_omega
    have hDfit := hFits.1
    wr_omega
  sep_step from (R_G, Q) -- rLen2 := relRP(...)
  -- Collapse `[hp + 2, v1)` into `Assn.block (hp + 2) (v1 - (hp + 2))`
  have hblk : Assn.block (hp + 2) (outPtr - (hp + 2)) * Assn.list outPtr R_G.encode *
      Assn.block (outPtr + R_G.encode.length) (v1 - (outPtr + R_G.encode.length)) ≤
      Assn.block (hp + 2) (v1 - (hp + 2)) := by
    calc _ ≤ Assn.block (hp + 2) (outPtr - (hp + 2)) * Assn.block outPtr R_G.encode.length *
              Assn.block (outPtr + R_G.encode.length) (v1 - (outPtr + R_G.encode.length)) :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block rfl)) le_rfl
      _ = Assn.block (hp + 2) (v1 - (hp + 2)) := by
          rw [cylMP_block_merge_eq (by wr_omega), cylMP_block_merge_eq (by wr_omega)]
          exact congrArg (Assn.block (hp + 2)) (by wr_omega)
  sep_apply hblk
  have hdrop : Assn.free (v1 + R_G.encode.length) ((L - R_G.encode.length) + r) ≤
      Assn.free (v1 + R_G.encode.length) r * Assn.gc := by
    rw [show (L - R_G.encode.length) + r = r + (L - R_G.encode.length) by ring, cylMP_free_split]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
  sep_apply hdrop
  wr_set R_out := relabelRendition (fun x => Q.getD x 0) R_G
  have hRout_len : R_out.encode.length = R_G.encode.length := relabelRendition_encode_length _ R_G
  have hS_eq : relabelSociety (fun x => Q.getD x 0) ⟨D.G, D.Ω⟩ = ⟨G_orig, Ω_orig⟩ := by
    have h1 : (⟨D.G, D.Ω⟩ : Society) = relabelSociety (fun x => P.getD x 0) ⟨G_orig, Ω_orig⟩ := by
      simp [relabelSociety, hDG, hDΩ]
    rw [h1]; exact relabelSociety_comp hSorig hπ.2.2.1
  have hSD : (Society.mk D.G D.Ω).IsValid := hD.1
  have hπ' : IsVertPerm D.G.n (fun x => Q.getD x 0) (fun x => P.getD x 0) := hGn_eq ▸ hπ.symm
  have hRout_rend : R_out.IsRendition ⟨G_orig, Ω_orig⟩ :=
    hS_eq ▸ relabelRendition_isRendition hπ' hRG
  have hRout_cyl : R_out.IsCylindrical := relabelRendition_isCylindrical hCylG
  have hRout_dep : R_out.DepthAtMost ⟨G_orig, Ω_orig⟩ (D.d + 2 * (D.s / 2) + 6) :=
    hS_eq ▸ relabelRendition_depthAtMost hSD hπ' hRG hDepG
  sep_step; sep_step; sep_step -- mem[hp] := v1; mem[hp + 1] := rLen2; return v1 + rLen2

/-! ## Section 5: `cylMainHit` — hit branch converting an vortex-free disk rendition -/

/-- Hit branch of `Cylinder`: convert vortex-free disk rendition `R_G` at `(rPtr, rLen)` into a
depth-0 cylindrical rendition at `hp`, store `(hp, outLen)` at `(h, h + 1)`, and return
`hp + rLen + 20`. -/
wram_def cylMainHit (distP : ℕ) (rPtr, rLen, h, hp) {
  outLen := distP(rPtr, rLen, hp)
  mem[h] := hp
  mem[h + 1] := outLen
  return hp + rLen + 20
}

def cylMainHitSpec (w : ℕ) : Spec (Society × Rendition × ℕ) where
  pre := fun (S, R_G, r) args => ⨆ (rPtr : ℕ) (h : ℕ) (hp : ℕ) (v0 : ℕ) (v1 : ℕ),
    ⌜args = [rPtr, R_G.encode.length, h, hp] ∧
      R_G.IsRendition S ∧ R_G.IsOrdinary ∧
      rPtr + R_G.encode.length < 2 ^ w ∧
      hp + (R_G.encode.length + 20) + r < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list rPtr R_G.encode *
    (h ↦ v0) * (h + 1 ↦ v1) *
    Assn.free hp ((R_G.encode.length + 20) + r) *
    $ ((30 * R_G.encode.length + 760 : ℕ) : ℤ)
  post := fun (S, R_G, r) args v => ⨆ (rPtr : ℕ) (h : ℕ) (hp : ℕ),
    let R := cylDistRend R_G
    ⌜args = [rPtr, R_G.encode.length, h, hp] ∧
      v = hp + R_G.encode.length + 20 ∧ R.encode.length ≤ R_G.encode.length + 20 ∧
      R.IsRendition S ∧ R.IsCylindrical ∧ ∀ d, R.DepthAtMost S d⌝ *
    Assn.list rPtr R_G.encode *
    (h ↦ hp) * (h + 1 ↦ R.encode.length) *
    Assn.list hp R.encode *
    Assn.block (hp + R.encode.length) (v - (hp + R.encode.length)) *
    Assn.free v r

theorem cylMainHit_meets {w : ℕ} {p : Program} {f distP : ℕ}
    (hp_proc : p.procs[f]? = some (cylMainHit distP))
    (hdist : Meets w p distP ((cylDistinguishSpec w).withCost fun x _ => 30 * x.2.encode.length + 700)) :
    Meets w p f (cylMainHitSpec w) := by
  sep_enter ⟨S, R_G, r⟩ with hRG hOrd hrW hhpW hw1
  sep_apply cylMP_free_split hp (R_G.encode.length + 20) r
  sep_step from (S, R_G) with hout_le -- outLen := distP(...)
  have hval := fun d => cylDistRend_valid (d := d) hRG hOrd
  have hR_rend : (cylDistRend R_G).IsRendition S := (hval 0).1
  have hR_cyl : (cylDistRend R_G).IsCylindrical := (hval 0).2.1
  have hR_dep : ∀ d, (cylDistRend R_G).DepthAtMost S d := fun d => (hval d).2.2
  sep_step; sep_step; sep_step -- mem[h] := hp; mem[h + 1] := outLen; return hp + rLen + 20

end

end MinorDecomp

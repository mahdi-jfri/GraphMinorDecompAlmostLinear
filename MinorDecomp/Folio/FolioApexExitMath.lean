/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.FolioApexSweepAlgo
public import MinorDecomp.Folio.FolioApexExpandAlgo
public import MinorDecomp.Folio.FolioApexGlueAlgo
public import MinorDecomp.Drivers.DecomposeContracts
public import MinorDecomp.Mso.Contract
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical Correctness of Apex-or-Folio Post-Sweep Exits

This file establishes the pure graph-theoretic and MSO₂ correctness properties underlying the two
post-sweep exits of **the apex-or-folio step of Lemma 14.1**:

1. **Compressed quotient graph (`folioApexQuotGraph`, `folioApexQuotLabelled`):**
   On a marker hit (`hitY = 1`, `t < c - 1`), compressing the dynamic suffix quotient `s` to its
   exposed vertices plus marker `nExp` produces a simple graph `Q_simp` with `m ≤ m₀ + n₀`,
   treewidth at most `kDyn`, and a valid `(2, 1)`-labelled graph `L` admitting a satisfying
   assignment of `apexGridBagFormula p` (`folioApexQuotLabelled_sat_exists`). Any witness returned
   by `BagQuery` on `L` yields `ValidQuotientBranches` for `folioApexExpandApexModel`
   (`folioApexValidQuotientBranches_of_bagQuery`), with total branch size `≤ n₀ + 1`.
2. **Compressed surviving component (`folioApexCompResGraph`, `folioApexMapTd`):**
   At component completion (`hitY = 0`, `t = c - 1`), compressing the surviving non-`X` vertices
   `U_i ⊆ C_i` produces a nonempty simple graph `F_comp` with `tw(F_comp) ≤ kDyn`
   (`folioApexCompResGraph_tw`, via `folioApexCompRes_tw_of_final_sweep`). Mapping the bag vertices
   of any `WidthTest` output `D_loc` back through `U_i` yields
   `D_i.IsInducedTreeDecomp G U_i.toFinset` with `D_i.WidthAtMost (3 * kDyn + 2)`
   (`folioApexMapTd_valid`), while preserving the detail-`d` folio on `X`
   (`folioApexCompU_folio_eq`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Std MinorDecomp.Wram MinorDecomp.Mso MinorDecomp.Dyn
open MinorDecomp.FolioApexOrder MinorDecomp.FolioApexMso MinorDecomp.FolioApexSweep MinorDecomp.FolioApexExpand MinorDecomp.FolioApexGlue

@[expose] public section

namespace FolioApexExit

/-! ## Section 1: Component embedding context and simple-incidence helpers -/

/-- Embedding of a single-component sweep context `ctx` into the original input `(G, X)`. -/
structure FolioApexCompEmbed (G : Graph) (X : List ℕ) (ctx : FolioApexCompCtx) (origV : List ℕ) : Prop where
  hG : G.IsValid
  hX_nd : X.Nodup
  hX_sub : ∀ x ∈ X, x < G.n
  horig_len : origV.length = ctx.n₀
  horig_lt : ∀ q < ctx.n₀, origV.getD q 0 < G.n
  horig_nd : origV.Nodup
  horig_X : ∀ q < ctx.n₀, origV.getD q 0 ∈ X ↔ q ∈ ctx.xSet
  horig_X_surj : ∀ x ∈ X, ∃ q < ctx.n₀, origV.getD q 0 = x
  horig_adj : ∀ q₁ < ctx.n₀, ∀ q₂ < ctx.n₀,
    ctx.H.adj.Adj q₁ q₂ ↔ G.adj.Adj (origV.getD q₁ 0) (origV.getD q₂ 0)

lemma incNbrList_nodup_of_isSimple {H : Graph} (hS : H.IsSimple) (u : ℕ) :
    (incNbrList H u).Nodup := by
  wr_set L := (dirIncidences H).filter fun t => t.1 = u
  have hdir_nd : L.Nodup := by
    have hdir_all : (dirIncidences H).Nodup := by
      have h : ∀ k ≤ H.m, ((List.range k).flatMap fun j =>
          let e := H.edges.getD j (0, 0)
          [(e.1, e.2, j), (e.2, e.1, j)]).Nodup := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
          refine ⟨ih (by wr_omega), ?_, ?_⟩
          · have hne : (H.edges.getD k (0, 0)).1 ≠ (H.edges.getD k (0, 0)).2 := by
              rw [List.getD_eq_getElem _ _ hk]; exact hS.2.1 _ (List.getElem_mem hk)
            rw [List.nodup_cons, List.mem_singleton]
            exact ⟨fun h => hne (congrArg Prod.fst h), List.nodup_singleton _⟩
          · intro a ha b hb heq
            subst heq
            simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha hb
            obtain ⟨j, hj, rfl | rfl⟩ := ha <;> rcases hb with hb | hb <;>
              (have := congrArg (fun t => t.2.2) hb; dsimp at this; wr_omega)
      exact h H.m le_rfl
    exact hdir_all.filter _
  rw [incNbrList, incidences, List.map_map]
  change (L.map fun t => t.2.1).Nodup
  rw [List.nodup_iff_injective_getElem]
  intro i j hEq
  have hi : i.1 < L.length := by simpa using i.2
  have hj : j.1 < L.length := by simpa using j.2
  simp only [List.getElem_map] at hEq
  obtain ⟨hti_d, hti_u⟩ := List.mem_filter.mp (List.getElem_mem hi)
  obtain ⟨htj_d, htj_u⟩ := List.mem_filter.mp (List.getElem_mem hj)
  have hu1 : (L[i.1]'hi).1 = u := of_decide_eq_true hti_u
  have hu2 : (L[j.1]'hj).1 = u := of_decide_eq_true htj_u
  obtain ⟨hi_m, hi_e⟩ := mem_dirIncidences_iff.mp hti_d
  obtain ⟨hj_m, hj_e⟩ := mem_dirIncidences_iff.mp htj_d
  have hsym_i : s((H.edges[(L[i.1]'hi).2.2]'hi_m).1, (H.edges[(L[i.1]'hi).2.2]'hi_m).2) =
      s(u, (L[i.1]'hi).2.1) := by
    rw [← List.getD_eq_getElem _ (0, 0) hi_m, hu1.symm]
    rcases hi_e with h | h <;> rw [h]
    rw [Sym2.eq_swap]
  have hsym_j : s((H.edges[(L[j.1]'hj).2.2]'hj_m).1, (H.edges[(L[j.1]'hj).2.2]'hj_m).2) =
      s(u, (L[j.1]'hj).2.1) := by
    rw [← List.getD_eq_getElem _ (0, 0) hj_m, hu2.symm]
    rcases hj_e with h | h <;> rw [h]
    rw [Sym2.eq_swap]
  have heid_eq : (L[i.1]'hi).2.2 = (L[j.1]'hj).2.2 := by
    have h1 : (L[i.1]'hi).2.2 < (H.edges.map fun e => s(e.1, e.2)).length := by
      simpa [Graph.m] using hi_m
    have h2 : (L[j.1]'hj).2.2 < (H.edges.map fun e => s(e.1, e.2)).length := by
      simpa [Graph.m] using hj_m
    have hsEq : (H.edges.map fun e => s(e.1, e.2))[(L[i.1]'hi).2.2]'h1 =
        (H.edges.map fun e => s(e.1, e.2))[(L[j.1]'hj).2.2]'h2 := by
      simp only [List.getElem_map]
      exact (hsym_i.trans (congrArg (s(u, ·)) hEq)).trans hsym_j.symm
    exact (List.Nodup.getElem_inj_iff hS.2.2).mp hsEq
  have ht_eq : L[i.1]'hi = L[j.1]'hj := by
    ext
    · exact hu1.trans hu2.symm
    · exact hEq
    · exact heid_eq
  exact Fin.ext ((List.Nodup.getElem_inj_iff hdir_nd).mp ht_eq)

private lemma nodup_filterMap_of_inj {α β : Type*} {l : List α} {f : α → Option β}
    (hl : l.Nodup) (hinj : ∀ a b c, f a = some c → f b = some c → a = b) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    rw [List.nodup_cons] at hl
    simp only [List.filterMap_cons]
    cases hfx : f x with
    | none => exact ih hl.2
    | some y =>
      rw [List.nodup_cons]
      refine ⟨fun hy => ?_, ih hl.2⟩
      obtain ⟨z, hz, hfz⟩ := List.mem_filterMap.mp hy
      exact hl.1 ((hinj x z y hfx hfz) ▸ hz)

private lemma sum_filter_lt_incNbrList_le {H : Graph} (hS : H.IsSimple) :
    ((List.range H.n).flatMap fun u =>
      (incNbrList H u).filterMap fun v => if u < v then some (u, v) else none).length ≤ H.m := by
  let L := (List.range H.n).flatMap fun u =>
    (incNbrList H u).filterMap fun v => if u < v then some (u, v) else none
  have hL_lt : ∀ e ∈ L, e.1 < e.2 := by
    intro e he
    simp only [L, List.mem_flatMap, List.mem_range, List.mem_filterMap] at he
    obtain ⟨u, _, v, _, h⟩ := he; split_ifs at h with hlt; simp at h; subst h; exact hlt
  have hL_nd : L.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
    · refine nodup_filterMap_of_inj (incNbrList_nodup_of_isSimple hS u) ?_
      intro v₁ v₂ p hp₁ hp₂
      split_ifs at hp₁ hp₂
      simp only [Option.some.injEq] at hp₁ hp₂
      exact congrArg Prod.snd (hp₁.trans hp₂.symm)
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro u₁ _ u₂ _ hne e he₁ he₂
      simp only [List.mem_filterMap] at he₁ he₂
      obtain ⟨v₁, _, h₁⟩ := he₁; obtain ⟨v₂, _, h₂⟩ := he₂
      split_ifs at h₁ h₂; simp at h₁ h₂; subst h₁; exact hne (congrArg Prod.fst h₂).symm
  have hnd : (L.map fun e => s(e.1, e.2)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    have hi := i.2; have hj := j.2
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hEq
    have h1 := hL_lt _ (List.getElem_mem hi); have h2 := hL_lt _ (List.getElem_mem hj)
    have heq : L[i.1]'hi = L[j.1]'hj := by
      rcases Sym2.eq_iff.mp hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · wr_omega
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp heq)
  have hsub : (L.map fun e => s(e.1, e.2)).toFinset ⊆ (H.edges.map fun e => s(e.1, e.2)).toFinset := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx ⊢
    obtain ⟨e, he, rfl⟩ := hx
    simp only [L, List.mem_flatMap, List.mem_range, List.mem_filterMap] at he
    obtain ⟨u, _, v, hv, h⟩ := he
    split_ifs at h with hlt; simp at h; subst h
    obtain ⟨e', he', hj⟩ := mem_incNbrList_iff.mp hv
    refine ⟨e', he', ?_⟩
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hS.2.2,
    List.length_map, List.length_map] at hcard
  exact hcard

lemma filter_range_nodup (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).Nodup :=
  List.nodup_range.filter p

lemma filter_range_prefix_len_lt {n u : ℕ} {p : ℕ → Bool} (hu : u < n) (hp : p u = true) :
    ((List.range u).filter p).length < ((List.range n).filter p).length := by
  have hsp : List.range n = List.range u ++ u :: (List.range (n - (u + 1))).map (· + (u + 1)) := by
    have h1 : List.range (u + (n - u)) = List.range u ++ (List.range (n - u)).map (u + ·) :=
      List.range_add
    rw [Nat.add_sub_of_le (le_of_lt hu)] at h1
    rw [h1, show n - u = (n - (u + 1)) + 1 by wr_omega, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [Nat.add_zero, Function.comp_def]
    congr 2; apply List.map_congr_left; intro x _; wr_omega
  rw [hsp, List.filter_append, List.filter_cons, hp]
  simp only [↓reduceIte, List.length_append, List.length_cons]
  wr_omega

lemma filter_range_getElem_prefix {n u : ℕ} {p : ℕ → Bool} (hu : u < n) (hp : p u = true) :
    ((List.range n).filter p)[((List.range u).filter p).length]'(filter_range_prefix_len_lt hu hp) = u := by
  have hsp : List.range n = List.range u ++ u :: (List.range (n - (u + 1))).map (· + (u + 1)) := by
    have h1 : List.range (u + (n - u)) = List.range u ++ (List.range (n - u)).map (u + ·) :=
      List.range_add
    rw [Nat.add_sub_of_le (le_of_lt hu)] at h1
    rw [h1, show n - u = (n - (u + 1)) + 1 by wr_omega, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [Nat.add_zero, Function.comp_def]
    congr 2; apply List.map_congr_left; intro x _; wr_omega
  have hfilt : (List.range n).filter p =
      (List.range u).filter p ++ u :: ((List.range (n - (u + 1))).map (· + (u + 1))).filter p := by
    rw [hsp, List.filter_append, List.filter_cons, hp]; rfl
  simp only [hfilt, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]

lemma filter_range_prefix_of_getElem {n i : ℕ} {p : ℕ → Bool}
    (hi : i < ((List.range n).filter p).length) :
    ((List.range (((List.range n).filter p)[i]'hi)).filter p).length = i := by
  wr_set u := ((List.range n).filter p)[i]'hi
  obtain ⟨hu_r, hu_p⟩ := List.mem_filter.mp (List.getElem_mem hi)
  have h1 := filter_range_getElem_prefix (List.mem_range.mp hu_r) hu_p
  exact (List.Nodup.getElem_inj_iff (filter_range_nodup n p)).mp h1

lemma filter_range_prefix_inj {u v : ℕ} {p : ℕ → Bool}
    (hu : p u = true) (hv : p v = true)
    (heq : ((List.range u).filter p).length = ((List.range v).filter p).length) : u = v := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have := filter_range_prefix_len_lt hlt hu; wr_omega
  · rfl
  · have := filter_range_prefix_len_lt hgt hv; wr_omega

lemma filter_range_getD_mem {n i : ℕ} {p : ℕ → Bool}
    (hi : i < ((List.range n).filter p).length) :
    ((List.range n).filter p).getD i 0 < n ∧ p (((List.range n).filter p).getD i 0) = true := by
  rw [List.getD_eq_getElem _ _ hi]
  have hm := List.mem_filter.mp (List.getElem_mem hi)
  exact ⟨List.mem_range.mp hm.1, hm.2⟩

private lemma nodup_sym2_of_lt_nodup {L : List (ℕ × ℕ)} (hlt : ∀ e ∈ L, e.1 < e.2)
    (hnd : L.Nodup) : (L.map fun e => s(e.1, e.2)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hEq
  have hi := i.2; have hj := j.2
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at hEq
  have h1 := hlt _ (List.getElem_mem hi); have h2 := hlt _ (List.getElem_mem hj)
  have heq : L[i.1]'hi = L[j.1]'hj := by
    rcases Sym2.eq_iff.mp hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · wr_omega
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)

/-! ## Section 2: Marker-hit compressed quotient graph `folioApexQuotGraph` -/

/-- List of exposed vertices `< n₀` in strictly increasing order. -/
def qVerts (n₀ : ℕ) (exposed : List ℕ) : List ℕ :=
  (List.range n₀).filter fun u => decide (exposed.getD u 0 = 1)

/-- Compressed ID of an exposed vertex `u` in `folioApexQuotGraph`. -/
def qNewId (exposed : List ℕ) (u : ℕ) : ℕ :=
  ((List.range u).filter fun w => decide (exposed.getD w 0 = 1)).length

/-- Table of compressed IDs (`newId[u] = qNewId exposed u` if `exposed[u] = 1`, else `0`). -/
def qNewIdArr (n₀ : ℕ) (exposed : List ℕ) : List ℕ :=
  (List.range n₀).map fun u => if exposed.getD u 0 = 1 then qNewId exposed u else 0

/-- Exposed-to-exposed edges contributed by vertex `u` (strictly ordered `u < v`). -/
def qEdgesVert (H : Graph) (exposed : List ℕ) (u : ℕ) : List (ℕ × ℕ) :=
  if exposed.getD u 0 = 1 then
    (incNbrList H u).filterMap fun v =>
      if u < v ∧ exposed.getD v 0 = 1 then some (qNewId exposed u, qNewId exposed v) else none
  else []

/-- All exposed-to-exposed edges of `folioApexQuotGraph`. -/
def qEdgesExp (H : Graph) (exposed : List ℕ) : List (ℕ × ℕ) :=
  (List.range H.n).flatMap fun u => qEdgesVert H exposed u

/-- All edges from exposed vertices to the marker `nExp = (qVerts n₀ exposed).length`. -/
def qEdgesY (n₀ : ℕ) (exposed hasY : List ℕ) : List (ℕ × ℕ) :=
  (List.range n₀).filterMap fun u =>
    if hasY.getD u 0 = 1 then some (qNewId exposed u, (qVerts n₀ exposed).length) else none

/-- Compressed simple quotient graph on `nExp + 1` vertices (exposed vertices `0 .. nExp - 1`
plus marker `nExp`). -/
def folioApexQuotGraph (ctx : FolioApexCompCtx) (exposed hasY : List ℕ) : Graph where
  n := (qVerts ctx.n₀ exposed).length + 1
  edges := qEdgesExp ctx.H exposed ++ qEdgesY ctx.n₀ exposed hasY

/-- Vertex labels (`1` on `X`, `0` elsewhere including marker) of `folioApexQuotGraph`. -/
def folioApexQuotVLab (ctx : FolioApexCompCtx) (exposed : List ℕ) : List ℕ :=
  (qVerts ctx.n₀ exposed).map (fun u => ctx.inX.getD u 0) ++ [0]

/-- Original `G`-ID map for `folioApexQuotGraph` (`origV[qVerts[i]]` for `i < nExp`, `0` at marker).
-/
def folioApexQuotOrigV (origV : List ℕ) (n₀ : ℕ) (exposed : List ℕ) : List ℕ :=
  (qVerts n₀ exposed).map (fun u => origV.getD u 0) ++ [0]

/-- `(2, 1)`-labelled graph fed to `BagQuery` on a marker hit. -/
def folioApexQuotLabelled (ctx : FolioApexCompCtx) (exposed hasY : List ℕ) : Mso.LabelledGraph where
  graph := folioApexQuotGraph ctx exposed hasY
  vLabel := folioApexQuotVLab ctx exposed
  eLabel := List.replicate (folioApexQuotGraph ctx exposed hasY).m 0

lemma qVerts_length_le (n₀ : ℕ) (exposed : List ℕ) : (qVerts n₀ exposed).length ≤ n₀ := by
  unfold qVerts; exact (List.length_filter_le _ _).trans (by simp)

lemma qNewId_lt {n₀ u : ℕ} {exposed : List ℕ} (hu : u < n₀) (hexp : exposed.getD u 0 = 1) :
    qNewId exposed u < (qVerts n₀ exposed).length :=
  filter_range_prefix_len_lt hu (decide_eq_true hexp)

lemma qVerts_getD_qNewId {n₀ u : ℕ} {exposed : List ℕ} (hu : u < n₀) (hexp : exposed.getD u 0 = 1) :
    (qVerts n₀ exposed).getD (qNewId exposed u) 0 = u := by
  rw [List.getD_eq_getElem _ _ (qNewId_lt hu hexp)]
  exact filter_range_getElem_prefix hu (decide_eq_true hexp)

lemma qNewId_qVerts_getD {n₀ i : ℕ} {exposed : List ℕ} (hi : i < (qVerts n₀ exposed).length) :
    qNewId exposed ((qVerts n₀ exposed).getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ hi]
  exact filter_range_prefix_of_getElem hi

lemma qNewId_inj {exposed : List ℕ} {u v : ℕ}
    (hu : exposed.getD u 0 = 1) (hv : exposed.getD v 0 = 1)
    (heq : qNewId exposed u = qNewId exposed v) : u = v :=
  filter_range_prefix_inj (decide_eq_true hu) (decide_eq_true hv) heq

lemma qVerts_getD_mem {n₀ i : ℕ} {exposed : List ℕ} (hi : i < (qVerts n₀ exposed).length) :
    (qVerts n₀ exposed).getD i 0 < n₀ ∧ exposed.getD ((qVerts n₀ exposed).getD i 0) 0 = 1 := by
  have h := filter_range_getD_mem hi
  exact ⟨h.1, of_decide_eq_true h.2⟩

theorem folioApexQuotGraph_m_le {ctx : FolioApexCompCtx} {exposed hasY : List ℕ} :
    (folioApexQuotGraph ctx exposed hasY).m ≤ ctx.m₀ + ctx.n₀ := by
  change (qEdgesExp ctx.H exposed ++ qEdgesY ctx.n₀ exposed hasY).length ≤ ctx.H.m + ctx.n₀
  rw [List.length_append]
  have h1 : (qEdgesExp ctx.H exposed).length ≤ ctx.H.m := by
    have hle : (qEdgesExp ctx.H exposed).length ≤
        ((List.range ctx.H.n).flatMap fun u =>
          (incNbrList ctx.H u).filterMap fun v => if u < v then some (u, v) else none).length := by
      simp only [qEdgesExp, List.length_flatMap]
      apply List.sum_le_sum
      intro u _
      simp only [qEdgesVert]
      split_ifs
      · clear ‹_›
        induction (incNbrList ctx.H u) with
        | nil => simp
        | cons v tl ih =>
          simp only [List.filterMap_cons]
          by_cases h1 : u < v
          · by_cases h2 : exposed.getD v 0 = 1
            · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1]; simp only [List.length_cons]; wr_omega
            · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1]; simp only [List.length_cons]; wr_omega
          · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; exact ih
      · simp
    exact hle.trans (sum_filter_lt_incNbrList_le ctx.hSimple)
  have h2 : (qEdgesY ctx.n₀ exposed hasY).length ≤ ctx.n₀ := by
    unfold qEdgesY
    exact (List.length_filterMap_le _ _).trans (by simp)
  wr_omega

theorem folioApexQuotGraph_isSimple {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hinv : FolioApexSweepInv ctx t alive exposed hasY s) :
    (folioApexQuotGraph ctx exposed hasY).IsSimple := by
  wr_set nExp := (qVerts ctx.n₀ exposed).length
  have hlt_exp : ∀ e ∈ qEdgesExp ctx.H exposed, e.1 < e.2 ∧ e.2 < nExp := by
    intro e he
    simp only [qEdgesExp, List.mem_flatMap, List.mem_range, qEdgesVert] at he
    obtain ⟨u, _, he⟩ := he
    split_ifs at he with hexp_u
    · simp only [List.mem_filterMap] at he
      obtain ⟨v, hv, h⟩ := he
      split_ifs at h with hcond
      simp only [Option.some.injEq] at h; subst h
      have hv_lt : v < ctx.n₀ := incNbrList_lt ctx.hValid hv
      exact ⟨filter_range_prefix_len_lt hcond.1 (decide_eq_true hexp_u), qNewId_lt hv_lt hcond.2⟩
    · simp at he
  have hlt_Y : ∀ e ∈ qEdgesY ctx.n₀ exposed hasY, e.1 < nExp ∧ e.2 = nExp := by
    intro e he
    simp only [qEdgesY, List.mem_filterMap, List.mem_range] at he
    obtain ⟨u, hu, h⟩ := he
    split_ifs at h with hy
    simp only [Option.some.injEq] at h; subst h
    exact ⟨qNewId_lt hu ((hinv.hasY_iff u hu).mp hy).1, rfl⟩
  have hlt_all : ∀ e ∈ (folioApexQuotGraph ctx exposed hasY).edges, e.1 < e.2 := fun e he => by
    simp only [folioApexQuotGraph, List.mem_append] at he
    rcases he with h | h
    · exact (hlt_exp e h).1
    · have := hlt_Y e h; wr_omega
  have hval : (folioApexQuotGraph ctx exposed hasY).IsValid := fun e he => by
    simp only [folioApexQuotGraph, List.mem_append] at he
    change e.1 < nExp + 1 ∧ e.2 < nExp + 1
    rcases he with h | h
    · have := hlt_exp e h; exact ⟨by wr_omega, by wr_omega⟩
    · have := hlt_Y e h; exact ⟨by wr_omega, by wr_omega⟩
  have hnd_exp : (qEdgesExp ctx.H exposed).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
    · simp only [qEdgesVert]
      split_ifs with hexp_u
      · refine nodup_filterMap_of_inj (incNbrList_nodup_of_isSimple ctx.hSimple u) ?_
        intro v₁ v₂ p hp₁ hp₂
        split_ifs at hp₁ hp₂ with hc₁ hc₂
        simp only [Option.some.injEq] at hp₁ hp₂
        exact qNewId_inj hc₁.2 hc₂.2 (congrArg Prod.snd (hp₁.trans hp₂.symm))
      · exact List.nodup_nil
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro u₁ _ u₂ _ hne_u e he₁ he₂
      simp only [qEdgesVert] at he₁ he₂
      split_ifs at he₁ with hx₁
      · split_ifs at he₂ with hx₂
        · simp only [List.mem_filterMap] at he₁ he₂
          obtain ⟨v₁, _, h₁⟩ := he₁; obtain ⟨v₂, _, h₂⟩ := he₂
          split_ifs at h₁; split_ifs at h₂
          simp only [Option.some.injEq] at h₁ h₂
          exact hne_u (qNewId_inj hx₁ hx₂ (congrArg Prod.fst (h₁.trans h₂.symm)))
        · simp at he₂
      · simp at he₁
  have hnd_Y' : (qEdgesY ctx.n₀ exposed hasY).Nodup := by
    have haux : ∀ k ≤ ctx.n₀, ((List.range k).filterMap fun u =>
        if hasY.getD u 0 = 1 then some (qNewId exposed u, nExp) else none).Nodup := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        split_ifs with hyk
        · rw [List.nodup_append]
          refine ⟨ih (by wr_omega), List.nodup_singleton _, ?_⟩
          intro a ha b hb heq
          simp only [List.mem_singleton] at hb; subst hb; subst heq
          simp only [List.mem_filterMap, List.mem_range] at ha
          obtain ⟨u, hu, hfu⟩ := ha
          split_ifs at hfu with hyu
          simp only [Option.some.injEq] at hfu
          have hexp_u := ((hinv.hasY_iff u (by wr_omega)).mp hyu).1
          have hexp_k := ((hinv.hasY_iff k (by wr_omega)).mp hyk).1
          have := qNewId_inj hexp_u hexp_k (congrArg Prod.fst hfu)
          wr_omega
        · simpa using ih (by wr_omega)
    exact haux ctx.n₀ le_rfl
  have hnd_all : (folioApexQuotGraph ctx exposed hasY).edges.Nodup := by
    rw [folioApexQuotGraph, List.nodup_append]
    refine ⟨hnd_exp, hnd_Y', fun a ha b hb heq => ?_⟩
    subst heq
    have h1 := hlt_exp a ha; have h2 := hlt_Y a hb; wr_omega
  exact ⟨hval, fun e he => Nat.ne_of_lt (hlt_all e he), nodup_sym2_of_lt_nodup hlt_all hnd_all⟩

/-- Map from compressed quotient vertices `0 .. nExp` back to `s`-vertices `0 .. n₀`. -/
def qBack (n₀ : ℕ) (exposed : List ℕ) (i : ℕ) : ℕ :=
  if i < (qVerts n₀ exposed).length then (qVerts n₀ exposed).getD i 0 else n₀

theorem folioApexQuotGraph_adj_iff {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hinv : FolioApexSweepInv ctx t alive exposed hasY s)
    {a b : ℕ} (ha : a < (folioApexQuotGraph ctx exposed hasY).n) (hb : b < (folioApexQuotGraph ctx exposed hasY).n) :
    (folioApexQuotGraph ctx exposed hasY).adj.Adj a b ↔
      s.adj.Adj (qBack ctx.n₀ exposed a) (qBack ctx.n₀ exposed b) := by
  wr_set nExp := (qVerts ctx.n₀ exposed).length
  have ha' : a < nExp + 1 := ha
  have hb' : b < nExp + 1 := hb
  constructor
  · rintro ⟨hne, e, he, hj⟩
    simp only [folioApexQuotGraph, List.mem_append] at he
    rcases he with he | he
    · simp only [qEdgesExp, List.mem_flatMap, List.mem_range, qEdgesVert] at he
      obtain ⟨u, hu, he⟩ := he
      split_ifs at he with hexp_u
      · simp only [List.mem_filterMap] at he
        obtain ⟨v, hv, hfv⟩ := he
        split_ifs at hfv with hcond
        simp only [Option.some.injEq] at hfv; subst hfv
        have hu_lt : u < ctx.n₀ := hu
        have hv_lt : v < ctx.n₀ := incNbrList_lt ctx.hValid hv
        have hu_id : qNewId exposed u < (qVerts ctx.n₀ exposed).length := qNewId_lt hu_lt hexp_u
        have hv_id : qNewId exposed v < (qVerts ctx.n₀ exposed).length := qNewId_lt hv_lt hcond.2
        have hadj_H : ctx.H.adj.Adj u v := adj_iff_mem_incNbrList.mpr ⟨by wr_omega, hv⟩
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only
          rw [qBack, qBack, ite_eq_left hu_id, ite_eq_left hv_id,
              qVerts_getD_qNewId hu_lt hexp_u, qVerts_getD_qNewId hv_lt hcond.2]
          exact (hinv.s_adj u v).mpr (Or.inl ⟨hu_lt, hv_lt, hexp_u, hcond.2, hadj_H⟩)
        · dsimp only
          rw [qBack, qBack, ite_eq_left hv_id, ite_eq_left hu_id,
              qVerts_getD_qNewId hu_lt hexp_u, qVerts_getD_qNewId hv_lt hcond.2]
          exact (hinv.s_adj v u).mpr (Or.inl ⟨hv_lt, hu_lt, hcond.2, hexp_u, hadj_H.symm⟩)
      · simp at he
    · simp only [qEdgesY, List.mem_filterMap, List.mem_range] at he
      obtain ⟨u, hu, hfu⟩ := he
      split_ifs at hfu with hyu
      simp only [Option.some.injEq] at hfu; subst hfu
      have hexp_u := ((hinv.hasY_iff u hu).mp hyu).1
      have hu_id : qNewId exposed u < (qVerts ctx.n₀ exposed).length := qNewId_lt hu hexp_u
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [qBack, qBack, ite_eq_left hu_id, ite_eq_right (Nat.lt_irrefl _), qVerts_getD_qNewId hu hexp_u]
        exact (hinv.s_adj u ctx.n₀).mpr (Or.inr (Or.inl ⟨hu, rfl, hyu⟩))
      · rw [qBack, qBack, ite_eq_left hu_id, ite_eq_right (Nat.lt_irrefl _), qVerts_getD_qNewId hu hexp_u]
        exact (hinv.s_adj ctx.n₀ u).mpr (Or.inr (Or.inr ⟨hu, rfl, hyu⟩))
  · intro hadj_s
    rw [hinv.s_adj] at hadj_s
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha') with ha_lt | rfl <;>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb') with hb_lt | rfl
    · have haM := qVerts_getD_mem ha_lt
      have hbM := qVerts_getD_mem hb_lt
      rw [qBack, qBack, ite_eq_left ha_lt, ite_eq_left hb_lt] at hadj_s
      rcases hadj_s with ⟨_, _, _, _, hH⟩ | ⟨_, hEq, _⟩ | ⟨_, hEq, _⟩
      · have hne_uv : (qVerts ctx.n₀ exposed).getD a 0 ≠ (qVerts ctx.n₀ exposed).getD b 0 := hH.ne
        have hne_ab : a ≠ b := fun h => hne_uv (by rw [h])
        rcases Nat.lt_or_gt_of_ne hne_uv with hlt | hgt
        · refine ⟨hne_ab, (a, b), ?_, Or.inl ⟨rfl, rfl⟩⟩
          simp only [folioApexQuotGraph, List.mem_append, qEdgesExp, List.mem_flatMap, List.mem_range, qEdgesVert]
          left; refine ⟨(qVerts ctx.n₀ exposed).getD a 0, haM.1, ?_⟩
          rw [ite_eq_left haM.2]
          refine List.mem_filterMap.mpr ⟨(qVerts ctx.n₀ exposed).getD b 0,
            (adj_iff_mem_incNbrList.mp hH).2, ?_⟩
          rw [ite_eq_left ⟨hlt, hbM.2⟩, qNewId_qVerts_getD ha_lt, qNewId_qVerts_getD hb_lt]
        · refine ⟨hne_ab, (b, a), ?_, Or.inr ⟨rfl, rfl⟩⟩
          simp only [folioApexQuotGraph, List.mem_append, qEdgesExp, List.mem_flatMap, List.mem_range, qEdgesVert]
          left; refine ⟨(qVerts ctx.n₀ exposed).getD b 0, hbM.1, ?_⟩
          rw [ite_eq_left hbM.2]
          refine List.mem_filterMap.mpr ⟨(qVerts ctx.n₀ exposed).getD a 0,
            (adj_iff_mem_incNbrList.mp hH.symm).2, ?_⟩
          rw [ite_eq_left ⟨hgt, haM.2⟩, qNewId_qVerts_getD hb_lt, qNewId_qVerts_getD ha_lt]
      · wr_omega
      · wr_omega
    · have haM := qVerts_getD_mem ha_lt
      rw [qBack, qBack, ite_eq_left ha_lt, ite_eq_right (Nat.lt_irrefl _)] at hadj_s
      rcases hadj_s with ⟨_, hlt, _⟩ | ⟨_, _, hy⟩ | ⟨_, hEq, _⟩
      · wr_omega
      · refine ⟨by wr_omega, (a, nExp), ?_, Or.inl ⟨rfl, rfl⟩⟩
        simp only [folioApexQuotGraph, List.mem_append, qEdgesY, List.mem_filterMap, List.mem_range]
        right; refine ⟨(qVerts ctx.n₀ exposed).getD a 0, haM.1, ?_⟩
        rw [ite_eq_left hy, qNewId_qVerts_getD ha_lt]
      · wr_omega
    · have hbM := qVerts_getD_mem hb_lt
      rw [qBack, qBack, ite_eq_right (Nat.lt_irrefl _), ite_eq_left hb_lt] at hadj_s
      rcases hadj_s with ⟨hlt, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hy⟩
      · wr_omega
      · wr_omega
      · refine ⟨by wr_omega, (b, nExp), ?_, Or.inr ⟨rfl, rfl⟩⟩
        simp only [folioApexQuotGraph, List.mem_append, qEdgesY, List.mem_filterMap, List.mem_range]
        right; refine ⟨(qVerts ctx.n₀ exposed).getD b 0, hbM.1, ?_⟩
        rw [ite_eq_left hy, qNewId_qVerts_getD hb_lt]
    · rw [qBack, ite_eq_right (Nat.lt_irrefl _)] at hadj_s
      rcases hadj_s with ⟨hlt, _⟩ | ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> wr_omega

private def treeIsoSameEdges' {D D' : TreeDecomp} (hk : D'.k = D.k)
    (he : D'.treeEdges = D.treeEdges) : D'.tree ≃g D.tree where
  toEquiv := finCongr hk
  map_rel_iff' := by
    intro a b
    simp only [TreeDecomp.tree, he, finCongr_apply, Fin.val_cast, ne_eq, Fin.ext_iff]

private lemma isTree_of_iso' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : H.IsTree) : G.IsTree := by
  have : Nonempty W := hH.connected.nonempty
  have : Nonempty V := ⟨e.symm (Classical.arbitrary W)⟩
  refine ⟨⟨fun a b => ?_⟩, fun u c hc => ?_⟩
  · obtain ⟨p⟩ := hH.connected.preconnected (e a) (e b)
    exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply a) (e.symm_apply_apply b)⟩
  · exact hH.isAcyclic (c.map e.toHom) (hc.map e.injective)

private lemma induce_conn_of_iso' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} {T : Set W} (hST : ∀ x, x ∈ S ↔ e x ∈ T)
    (hT : (H.induce T).Connected) : (G.induce S).Connected := by
  obtain ⟨⟨w0, hw0⟩⟩ := hT.nonempty
  refine { nonempty := ⟨⟨e.symm w0, (hST _).mpr (by simpa using hw0)⟩⟩, preconnected := fun a b => ?_ }
  obtain ⟨p⟩ := hT.preconnected ⟨e a.1, (hST a.1).mp a.2⟩ ⟨e b.1, (hST b.1).mp b.2⟩
  let f : H.induce T →g G.induce S :=
    ⟨fun w => ⟨e.symm w.1, (hST _).mpr (by simp [w.2])⟩, fun hxy => e.symm.map_rel_iff.mpr hxy⟩
  exact ⟨(p.map f).copy (Subtype.ext (e.symm_apply_apply a.1)) (Subtype.ext (e.symm_apply_apply b.1))⟩

/-- Transfer the treewidth bound `s.HasTreewidthAtMost ctx.kDyn` to the compressed quotient graph
`folioApexQuotGraph ctx exposed hasY`. -/
theorem folioApexQuotGraph_tw {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hinv : FolioApexSweepInv ctx t alive exposed hasY s) :
    ∃ D : TreeDecomp, D.IsTreeDecomposition (folioApexQuotGraph ctx exposed hasY) ∧ D.WidthAtMost ctx.kDyn := by
  classical
  wr_set Q := folioApexQuotGraph ctx exposed hasY
  wr_set nExp := (qVerts ctx.n₀ exposed).length
  have hQs : Q.IsSimple := folioApexQuotGraph_isSimple hinv
  obtain ⟨G₀, D, hG₀n, hG₀adj, hD, hDw⟩ := hinv.s_tw
  let back : ℕ → Option ℕ := fun x =>
    if x = ctx.n₀ then some nExp
    else if x < ctx.n₀ ∧ exposed.getD x 0 = 1 then some (qNewId exposed x)
    else none
  have hback_of_i : ∀ i < Q.n, back (qBack ctx.n₀ exposed i) = some i := fun i hi => by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · have hm := qVerts_getD_mem hlt
      rw [qBack, ite_eq_left hlt]
      simp only [back, show (qVerts ctx.n₀ exposed).getD i 0 ≠ ctx.n₀ by wr_omega,
        hm.1, hm.2, and_self, qNewId_qVerts_getD hlt, ↓reduceIte]
    · rw [qBack, ite_eq_right (Nat.lt_irrefl _)]
      simp only [back, ↓reduceIte]; rfl
  have hback_inj : ∀ x i, back x = some i → i < Q.n ∧ x = qBack ctx.n₀ exposed i := fun x i hbx => by
    simp only [back] at hbx
    split_ifs at hbx with h1 h2
    · simp only [Option.some.injEq] at hbx; subst hbx
      exact ⟨Nat.lt_succ_self nExp, by rw [qBack, ite_eq_right (Nat.lt_irrefl _), h1]⟩
    · simp only [Option.some.injEq] at hbx; subst hbx
      have hlt := qNewId_lt h2.1 h2.2
      exact ⟨Nat.lt_succ_of_lt hlt, by rw [qBack, ite_eq_left hlt, qVerts_getD_qNewId h2.1 h2.2]⟩
  let D' : TreeDecomp := ⟨D.bags.map fun b => b.filterMap back, D.treeEdges⟩
  have hk : D'.k = D.k := by simp [D', TreeDecomp.k]
  have hbag_iff : ∀ j < D.k, ∀ i, i ∈ D'.bag j ↔ i < Q.n ∧ qBack ctx.n₀ exposed i ∈ D.bag j := by
    intro j hj i
    have hj' : j < D.bags.length := hj
    unfold TreeDecomp.bag; dsimp only [D']
    rw [List.getD_eq_getElem _ _ (by simp [hj']), List.getElem_map, List.getD_eq_getElem _ _ hj']
    simp only [List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨x, hx, hbx⟩
      obtain ⟨hlt, rfl⟩ := hback_inj x i hbx
      exact ⟨hlt, hx⟩
    · rintro ⟨hlt, hmem⟩
      exact ⟨_, hmem, hback_of_i i hlt⟩
  let iso : D'.tree ≃g D.tree := treeIsoSameEdges' hk rfl
  have hqBack_lt : ∀ i < Q.n, qBack ctx.n₀ exposed i < G₀.n := fun i hi => by
    have hgn : G₀.n = ctx.n₀ + 1 := hG₀n.trans hinv.s_n
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · have hm := qVerts_getD_mem hlt; simp only [qBack, hlt, ↓reduceIte]; wr_omega
    · simp only [qBack, lt_irrefl, ↓reduceIte]; wr_omega
  refine ⟨D', ⟨fun e he => by simpa [hk] using hD.1 e he, hD.2.1, isTree_of_iso' iso hD.2.2.1,
    fun h0 => by exfalso; change nExp + 1 = 0 at h0; wr_omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j i hi; exact ((hbag_iff j.1 (by rw [← hk]; exact j.2) i).mp hi).1
  · intro i hi
    obtain ⟨j, hj⟩ := hD.2.2.2.2.2.1 _ (hqBack_lt i hi)
    exact ⟨⟨j.1, by rw [hk]; exact j.2⟩, (hbag_iff j.1 j.2 i).mpr ⟨hi, hj⟩⟩
  · intro e he
    have hev := hQs.1 e he
    have hne := hQs.2.1 e he
    have hQadj : Q.adj.Adj e.1 e.2 := ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
    have hG0adj : G₀.adj.Adj (qBack ctx.n₀ exposed e.1) (qBack ctx.n₀ exposed e.2) := by
      rw [hG₀adj]; exact (folioApexQuotGraph_adj_iff hinv hev.1 hev.2).mp hQadj
    obtain ⟨_, e', he', hJ⟩ := hG0adj
    obtain ⟨j, hj1, hj2⟩ := hD.2.2.2.2.2.2.1 e' he'
    refine ⟨⟨j.1, by rw [hk]; exact j.2⟩, (hbag_iff j.1 j.2 e.1).mpr ⟨hev.1, ?_⟩,
      (hbag_iff j.1 j.2 e.2).mpr ⟨hev.2, ?_⟩⟩
    · rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hj1; exact h2 ▸ hj2
    · rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hj2; exact h1 ▸ hj1
  · intro i hi
    refine induce_conn_of_iso' iso (T := {j : Fin D.k | qBack ctx.n₀ exposed i ∈ D.bag j.1})
      (fun j => ?_) (hD.2.2.2.2.2.2.2 _ (hqBack_lt i hi))
    change i ∈ D'.bag j.1 ↔ _
    rw [hbag_iff j.1 (by rw [← hk]; exact j.2) i]
    exact ⟨And.right, fun h => ⟨hi, h⟩⟩
  · intro j
    have hj : j.1 < D.k := by rw [← hk]; exact j.2
    have hsub : (D'.bag j.1).card ≤ (D.bag j.1).card := by
      refine Finset.card_le_card_of_injOn (qBack ctx.n₀ exposed)
        (fun i hi => ((hbag_iff j.1 hj i).mp hi).2) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
      have h1 := hback_of_i i₁ ((hbag_iff j.1 hj i₁).mp hi₁).1
      have h2 := hback_of_i i₂ ((hbag_iff j.1 hj i₂).mp hi₂).1
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    exact hsub.trans (hDw ⟨j.1, hj⟩)

theorem folioApexQuotLabelled_isValid {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hinv : FolioApexSweepInv ctx t alive exposed hasY s) :
    (folioApexQuotLabelled ctx exposed hasY).IsValid 2 1 := by
  refine ⟨(folioApexQuotGraph_isSimple hinv).1, ?_, ?_, ?_, ?_⟩
  · simp [folioApexQuotLabelled, folioApexQuotVLab, folioApexQuotGraph]
  · simp [folioApexQuotLabelled]
  · intro c hc
    simp only [folioApexQuotLabelled, folioApexQuotVLab, List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with ⟨u, hu, rfl⟩ | rfl
    · have hu_lt : u < ctx.n₀ := List.mem_range.mp (List.mem_filter.mp hu).1
      rcases ctx.hInX_bin u hu_lt with h0 | h1 <;> wr_omega
    · wr_omega
  · intro c hc
    simp only [folioApexQuotLabelled, List.mem_replicate] at hc
    wr_omega

/-- Vertex-label `1` set of `folioApexQuotLabelled` as a finset. -/
def folioApexQuotXSet (ctx : FolioApexCompCtx) (exposed : List ℕ) : Finset ℕ :=
  (Finset.range (folioApexQuotGraph ctx exposed []).n).filter fun q =>
    q < (qVerts ctx.n₀ exposed).length ∧ (qVerts ctx.n₀ exposed).getD q 0 ∈ ctx.xSet

theorem folioApexQuotLabelled_vLab_iff {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hinv : FolioApexSweepInv ctx t alive exposed hasY s)
    (v : ℕ) (hv : v < (folioApexQuotLabelled ctx exposed hasY).graph.n) :
    (folioApexQuotLabelled ctx exposed hasY).vLabAt v ((folioApexQuotLabelled_isValid hinv).2.1.symm ▸ hv) = 1 ↔
      v ∈ folioApexQuotXSet ctx exposed := by
  wr_set nExp := (qVerts ctx.n₀ exposed).length
  have hv' : v < nExp + 1 := hv
  simp only [LabelledGraph.vLabAt, folioApexQuotLabelled, folioApexQuotVLab, folioApexQuotXSet, Finset.mem_filter,
    Finset.mem_range, folioApexQuotGraph]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hv') with hlt | rfl
  · have hlt' : v < (qVerts ctx.n₀ exposed).length := hlt
    rw [List.getElem_append_left (by simp [hlt']), List.getElem_map]
    have hm := qVerts_getD_mem hlt'
    have hget : (qVerts ctx.n₀ exposed)[v]'hlt' = (qVerts ctx.n₀ exposed).getD v 0 :=
      (List.getD_eq_getElem _ _ hlt').symm
    rw [hget]
    constructor
    · intro h1
      exact ⟨hv', hlt', mem_inXSet.mpr ⟨by rw [ctx.hInX_len]; exact hm.1, by wr_omega⟩⟩
    · rintro ⟨_, _, hx⟩
      have hne := (mem_inXSet.mp hx).2
      exact (ctx.hInX_bin _ hm.1).resolve_left hne
  · rw [List.getElem_append_right (by simp [nExp])]
    simp [nExp]

/-- On a marker hit (`HasApexGridMinorOff (folioApexGraphOfColored s) ctx.xSet ctx.p`),
`folioApexQuotLabelled` admits a satisfying assignment of `apexGridBagFormula ctx.p`. -/
theorem folioApexQuotLabelled_sat_exists {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hinv : FolioApexSweepInv ctx t alive exposed hasY s)
    (hApex : HasApexGridMinorOff (folioApexGraphOfColored s) ctx.xSet ctx.p) :
    ∃ A : Mso.Assignment (ctx.p * ctx.p + 1) 0,
      (apexGridBagFormula ctx.p).Satisfies (folioApexQuotLabelled ctx exposed hasY) A := by
  classical
  obtain ⟨M, hM, hOff⟩ := hApex
  wr_set Q := folioApexQuotGraph ctx exposed hasY
  wr_set L := folioApexQuotLabelled ctx exposed hasY
  wr_set nExp := (qVerts ctx.n₀ exposed).length
  have hLval : L.IsValid 2 1 := folioApexQuotLabelled_isValid hinv
  have hapex_n : (apexGrid ctx.p).n = ctx.p * ctx.p + 1 := rfl
  have hp2 : 2 ≤ ctx.p := ctx.hp
  -- Every vertex `v ∈ M.branchSet b` has degree ≥ 1 in `s`, hence is exposed or `ctx.n₀`.
  have hdeg_pos : ∀ b (hb : b < ctx.p * ctx.p + 1), ∀ v ∈ M.branchSet b,
      v = ctx.n₀ ∨ (v < ctx.n₀ ∧ exposed.getD v 0 = 1) := by
    intro b hb v hv
    have hv_lt : v < ctx.n₀ + 1 := by
      have := hM.2.2.1 b (hapex_n.symm ▸ hb) v hv
      change v < s.n at this; rw [hinv.s_n] at this; exact this
    -- Find a vertex `w ≠ v` adjacent to `v` in `folioApexGraphOfColored s`:
    have hex_nbr : ∃ w, s.adj.Adj v w := by
      -- First check if `M.branchSet b` has another vertex besides `v`
      by_cases hother : ∃ u ∈ M.branchSet b, u ≠ v
      · obtain ⟨u, hu, huv⟩ := hother
        have hconn := hM.2.2.2.1 b (hapex_n.symm ▸ hb)
        obtain ⟨p⟩ := hconn.preconnected ⟨v, hv⟩ ⟨u, hu⟩
        cases p with
        | nil => exact absurd rfl huv
        | @cons _ w _ hvw _ =>
          exact ⟨w.1, by rw [← folioApexGraphOfColored_adj]; exact hvw⟩
      · -- `M.branchSet b = {v}`; pick an incident edge of `apexGrid p` at `b`
        have hex_e : ∃ j : Fin (apexGrid ctx.p).m,
            ((apexGrid ctx.p).edge j).1 = b ∨ ((apexGrid ctx.p).edge j).2 = b := by
          by_cases hbp : b < ctx.p * ctx.p
          · obtain ⟨hidx, heq⟩ := apexGrid_edges_apex hbp
            exact ⟨⟨apexEdgeIdx ctx.p b, hidx⟩, Or.inl (by rw [heq])⟩
          · have hb_eq : b = ctx.p * ctx.p := by wr_omega
            have h0 : 0 < ctx.p * ctx.p := by wr_nlinarith
            obtain ⟨hidx, heq⟩ := apexGrid_edges_apex h0
            exact ⟨⟨apexEdgeIdx ctx.p 0, hidx⟩, Or.inr (by rw [heq]; exact hb_eq.symm)⟩
        obtain ⟨j, hj_inc⟩ := hex_e
        obtain ⟨hm, x, hx, y, hy, hjoin⟩ := hM.2.2.2.2.2 j
        have hne_end : ((apexGrid ctx.p).edge j).1 ≠ ((apexGrid ctx.p).edge j).2 := by
          have := apexGrid_isSimple ctx.p; exact this.2.1 _ (List.getElem_mem j.2)
        have hxy_ne : x ≠ y := fun h => by
          have hlt := apexGrid_isValid ctx.p _ (List.getElem_mem j.2)
          exact Set.disjoint_left.mp
            (hM.2.2.2.2.1 _ (hapex_n.symm ▸ hlt.1) _ (hapex_n.symm ▸ hlt.2) hne_end) hx (h ▸ hy)
        have hadj_xy : s.adj.Adj x y := by
          rw [← folioApexGraphOfColored_adj]
          exact ⟨hxy_ne, (folioApexGraphOfColored s).edge ⟨M.edge.getD j.1 0, hm⟩, List.getElem_mem hm, hjoin⟩
        rcases hj_inc with h1 | h2
        · rw [h1] at hx
          have hxv : x = v := by by_contra hne; exact hother ⟨x, hx, hne⟩
          exact ⟨y, hxv ▸ hadj_xy⟩
        · rw [h2] at hy
          have hyv : y = v := by by_contra hne; exact hother ⟨y, hy, hne⟩
          exact ⟨x, (hyv ▸ hadj_xy).symm⟩
    obtain ⟨w, hvw⟩ := hex_nbr
    rw [hinv.s_adj] at hvw
    rcases hvw with ⟨hv1, _, hexp, _, _⟩ | ⟨hv1, _, hy⟩ | ⟨_, rfl, _⟩
    · exact Or.inr ⟨hv1, hexp⟩
    · exact Or.inr ⟨hv1, ((hinv.hasY_iff v hv1).mp hy).1⟩
    · exact Or.inl rfl
  let fwd (v : ℕ) : ℕ := if v = ctx.n₀ then nExp else qNewId exposed v
  have hfwd_lt : ∀ b (hb : b < ctx.p * ctx.p + 1), ∀ v ∈ M.branchSet b, fwd v < Q.n := by
    intro b hb v hv
    rcases hdeg_pos b hb v hv with rfl | ⟨hv1, hv2⟩
    · simp only [fwd, ↓reduceIte]; exact Nat.lt_succ_self nExp
    · simp only [fwd, show v ≠ ctx.n₀ by wr_omega, ↓reduceIte]
      exact Nat.lt_succ_of_lt (qNewId_lt hv1 hv2)
  have hqBack_fwd : ∀ b (hb : b < ctx.p * ctx.p + 1), ∀ v ∈ M.branchSet b,
      qBack ctx.n₀ exposed (fwd v) = v := by
    intro b hb v hv
    rcases hdeg_pos b hb v hv with rfl | ⟨hv1, hv2⟩
    · simp only [fwd, ↓reduceIte]; rw [qBack, ite_eq_right (Nat.lt_irrefl _)]
    · have hlt := qNewId_lt hv1 hv2
      simp only [fwd, show v ≠ ctx.n₀ by wr_omega, ↓reduceIte]
      rw [qBack, ite_eq_left hlt, qVerts_getD_qNewId hv1 hv2]
  have hfwd_inj : ∀ b₁ (hb₁ : b₁ < ctx.p * ctx.p + 1) b₂ (hb₂ : b₂ < ctx.p * ctx.p + 1),
      ∀ u ∈ M.branchSet b₁, ∀ v ∈ M.branchSet b₂, fwd u = fwd v → u = v := by
    intro b₁ hb₁ b₂ hb₂ u hu v hv heq
    have h1 := hqBack_fwd b₁ hb₁ u hu
    have h2 := hqBack_fwd b₂ hb₂ v hv
    rw [heq] at h1; exact h1.symm.trans h2
  let A : Mso.Assignment (ctx.p * ctx.p + 1) 0 :=
    { vSets := fun i => (M.branch.getD i.1 []).toFinset.image fwd
      eSets := Fin.elim0 }
  refine ⟨A, (apexGridBagFormula_satisfies_iff hLval (folioApexQuotLabelled_vLab_iff hinv) A).mpr ?_⟩
  have hmemA : ∀ (i : Fin (ctx.p * ctx.p + 1)) (q : ℕ),
      q ∈ A.vSets i ↔ ∃ v ∈ M.branchSet i.1, fwd v = q := fun i q => by
    simp [A, MinorModel.branchSet]
  refine ⟨⟨fun i q hq => ?_, fun j => Fin.elim0 j⟩, fun i => ⟨?_, ?_⟩, fun i j hij => ?_, fun j => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := (hmemA i q).mp hq
    exact Finset.mem_range.mpr (hfwd_lt i.1 i.2 v hv)
  · -- Connectedness of `A.vSets i` in `Q`
    have hconn := hM.2.2.2.1 i.1 (hapex_n.symm ▸ i.2)
    obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty
    refine { nonempty := ⟨⟨fwd v₀, (hmemA i _).mpr ⟨v₀, hv₀, rfl⟩⟩⟩, preconnected := fun a b => ?_ }
    obtain ⟨va, hva, haeq⟩ := (hmemA i a.1).mp a.2
    obtain ⟨vb, hvb, hbeq⟩ := (hmemA i b.1).mp b.2
    obtain ⟨p⟩ := hconn.preconnected ⟨va, hva⟩ ⟨vb, hvb⟩
    suffices ∀ {x y : M.branchSet i.1}
        (w : ((folioApexGraphOfColored s).adj.induce (M.branchSet i.1)).Walk x y),
        (Q.adj.induce (A.vSets i : Set ℕ)).Reachable
          ⟨fwd x.1, (hmemA i _).mpr ⟨x.1, x.2, rfl⟩⟩
          ⟨fwd y.1, (hmemA i _).mpr ⟨y.1, y.2, rfl⟩⟩ by
      have hr := this p
      have ha' : (⟨fwd va, (hmemA i _).mpr ⟨va, hva, rfl⟩⟩ : (A.vSets i : Set ℕ)) = a := Subtype.ext haeq
      have hb' : (⟨fwd vb, (hmemA i _).mpr ⟨vb, hvb, rfl⟩⟩ : (A.vSets i : Set ℕ)) = b := Subtype.ext hbeq
      rwa [ha', hb'] at hr
    intro x y w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u₁ u₂ _ h12 _ ih =>
      have hadj_s : s.adj.Adj u₁.1 u₂.1 := by rw [← folioApexGraphOfColored_adj]; exact h12
      have hadj_Q : Q.adj.Adj (fwd u₁.1) (fwd u₂.1) := by
        rw [folioApexQuotGraph_adj_iff hinv (hfwd_lt i.1 i.2 u₁.1 u₁.2) (hfwd_lt i.1 i.2 u₂.1 u₂.2),
            hqBack_fwd i.1 i.2 u₁.1 u₁.2, hqBack_fwd i.1 i.2 u₂.1 u₂.2]
        exact hadj_s
      exact (show (Q.adj.induce (A.vSets i : Set ℕ)).Adj
        ⟨fwd u₁.1, (hmemA i _).mpr ⟨u₁.1, u₁.2, rfl⟩⟩
        ⟨fwd u₂.1, (hmemA i _).mpr ⟨u₂.1, u₂.2, rfl⟩⟩ from hadj_Q).reachable.trans ih
  · -- Disjointness of `A.vSets i` from `folioApexQuotXSet ctx exposed`
    refine Finset.disjoint_left.mpr fun q hq hqX => ?_
    obtain ⟨v, hv, rfl⟩ := (hmemA i q).mp hq
    simp only [folioApexQuotXSet, Finset.mem_filter] at hqX
    have hback := hqBack_fwd i.1 i.2 v hv
    simp only [qBack, hqX.2.1, ↓reduceIte] at hback
    have hvX : v ∈ ctx.xSet := hback ▸ hqX.2.2
    exact Set.disjoint_left.mp (hOff i.1 (hapex_n.symm ▸ i.2)) hv hvX
  · -- Pairwise disjointness of `A.vSets i` and `A.vSets j`
    refine Finset.disjoint_left.mpr fun q hqi hqj => ?_
    obtain ⟨u, hu, rfl⟩ := (hmemA i q).mp hqi
    obtain ⟨v, hv, hvu⟩ := (hmemA j (fwd u)).mp hqj
    have heq := hfwd_inj i.1 i.2 j.1 j.2 u hu v hv hvu.symm
    subst heq
    exact Set.disjoint_left.mp (hM.2.2.2.2.1 i.1 (hapex_n.symm ▸ i.2) j.1 (hapex_n.symm ▸ j.2)
      (fun h => hij (Fin.ext h))) hu hv
  · -- Joining edges
    have hlt := apexGrid_isValid ctx.p _ (List.getElem_mem j.2)
    obtain ⟨hm, u, hu, v, hv, hjoin⟩ := hM.2.2.2.2.2 j
    have hne_end : ((apexGrid ctx.p).edge j).1 ≠ ((apexGrid ctx.p).edge j).2 :=
      (apexGrid_isSimple ctx.p).2.1 _ (List.getElem_mem j.2)
    have huv_ne : u ≠ v := fun h => Set.disjoint_left.mp
      (hM.2.2.2.2.1 _ (hapex_n.symm ▸ hlt.1) _ (hapex_n.symm ▸ hlt.2) hne_end) hu (h ▸ hv)
    have hadj_s : s.adj.Adj u v := by
      rw [← folioApexGraphOfColored_adj]
      exact ⟨huv_ne, (folioApexGraphOfColored s).edge ⟨M.edge.getD j.1 0, hm⟩, List.getElem_mem hm, hjoin⟩
    refine ⟨fwd u, (hmemA _ _).mpr ⟨u, hu, rfl⟩, fwd v, (hmemA _ _).mpr ⟨v, hv, rfl⟩, ?_⟩
    change (folioApexQuotGraph ctx exposed hasY).adj.Adj (fwd u) (fwd v)
    rw [folioApexQuotGraph_adj_iff hinv (hfwd_lt _ hlt.1 u hu) (hfwd_lt _ hlt.2 v hv),
        hqBack_fwd _ hlt.1 u hu, hqBack_fwd _ hlt.2 v hv]
    exact hadj_s

/-- Any `BagQuery` witness on `folioApexQuotLabelled` produces `ValidQuotientBranches` for
`folioApexExpandApexModel`. -/
theorem folioApexValidQuotientBranches_of_bagQuery {G : Graph} {X origV : List ℕ} {ctx : FolioApexCompCtx}
    {t : ℕ} {alive exposed hasY : List ℕ} {s : ColoredGraph (ctx.a + 1)}
    {A : Mso.Assignment (ctx.p * ctx.p + 1) 0} {vLists eLists : List (List ℕ)}
    (hEmb : FolioApexCompEmbed G X ctx origV)
    (hinv : FolioApexSweepInv ctx t alive exposed hasY s) (ht : t < ctx.c - 1)
    (hSat : (apexGridBagFormula ctx.p).Satisfies (folioApexQuotLabelled ctx exposed hasY) A)
    (hWit : Mso.IsWitnessLists A vLists eLists) :
    ValidQuotientBranches G (folioApexQuotGraph ctx exposed hasY) X
      (folioApexQuotOrigV origV ctx.n₀ exposed)
      ((ctx.expOrd.drop t).map fun v => origV.getD v 0)
      (qVerts ctx.n₀ exposed).length ctx.p (fun b => vLists.getD b []) := by
  wr_set nExp := (qVerts ctx.n₀ exposed).length
  wr_set Q := folioApexQuotGraph ctx exposed hasY
  wr_set L := folioApexQuotLabelled ctx exposed hasY
  wr_set U := (ctx.expOrd.drop t).map fun v => origV.getD v 0
  wr_set qOrig := folioApexQuotOrigV origV ctx.n₀ exposed
  have hLval := folioApexQuotLabelled_isValid hinv
  obtain ⟨hAVal, hAConnDisj, hADisj, hAJoin⟩ :=
    (apexGridBagFormula_satisfies_iff hLval (folioApexQuotLabelled_vLab_iff hinv) A).mp hSat
  have hqOrig_get : ∀ q < nExp, qOrig.getD q 0 = origV.getD ((qVerts ctx.n₀ exposed).getD q 0) 0 := by
    intro q hq
    have hq0 : q < (qVerts ctx.n₀ exposed).length := hq
    have hq' : q < ((qVerts ctx.n₀ exposed).map fun u => origV.getD u 0).length := by simp [hq0]
    dsimp only [qOrig, folioApexQuotOrigV]
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega),
        List.getElem_append_left hq', List.getElem_map, List.getD_eq_getElem _ _ hq0]
  have horig_inj_H : ∀ q₁ < ctx.n₀, ∀ q₂ < ctx.n₀, origV.getD q₁ 0 = origV.getD q₂ 0 → q₁ = q₂ := by
    intro q₁ h₁ q₂ h₂ heq
    rw [List.getD_eq_getElem _ _ (by rw [hEmb.horig_len]; exact h₁),
        List.getD_eq_getElem _ _ (by rw [hEmb.horig_len]; exact h₂)] at heq
    exact (List.Nodup.getElem_inj_iff hEmb.horig_nd).mp heq
  have hB_fin : ∀ b (hb : b < ctx.p * ctx.p + 1),
      (vLists.getD b []).Nodup ∧ (vLists.getD b []).toFinset = A.vSets ⟨b, hb⟩ := by
    intro b hb
    obtain ⟨hblt, hnd, hfin⟩ := hWit.2.2.1 ⟨b, hb⟩
    rw [List.getD_eq_getElem _ _ hblt]; exact ⟨hnd, hfin⟩
  refine ⟨ctx.hp, hEmb.hG, (folioApexQuotGraph_isSimple hinv).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hU_sub`
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have hv_lt : v < ctx.n₀ := (ctx.mem_expOrd_iff.mp (List.mem_of_mem_drop hv)).1
    exact hEmb.horig_lt v hv_lt
  · -- `hU_disj`
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have hvm := ctx.mem_expOrd_iff.mp (List.mem_of_mem_drop hv)
    exact mt (hEmb.horig_X v hvm.1).mp hvm.2
  · -- `hU_conn`
    have hSconn : ctx.H.IsConnectedSet (suffixSet ctx.expOrd t : Set ℕ) :=
      (suffix_connected_of_bfsDiscovery ctx.hBfs (by change t < ctx.c; wr_omega)).2.2
    obtain ⟨⟨v₀, hv₀⟩⟩ := hSconn.nonempty
    have hv₀_mem : origV.getD v₀ 0 ∈ U.toFinset := by
      rw [List.mem_toFinset]; exact List.mem_map.mpr ⟨v₀, List.mem_toFinset.mp hv₀, rfl⟩
    refine { nonempty := ⟨⟨origV.getD v₀ 0, hv₀_mem⟩⟩, preconnected := fun a b => ?_ }
    obtain ⟨va, hva, haeq⟩ := List.mem_map.mp (List.mem_toFinset.mp a.2)
    obtain ⟨vb, hvb, hbeq⟩ := List.mem_map.mp (List.mem_toFinset.mp b.2)
    obtain ⟨p⟩ := hSconn.preconnected ⟨va, List.mem_toFinset.mpr hva⟩ ⟨vb, List.mem_toFinset.mpr hvb⟩
    suffices ∀ {x y : (suffixSet ctx.expOrd t : Set ℕ)}
        (w : (ctx.H.adj.induce (suffixSet ctx.expOrd t : Set ℕ)).Walk x y),
        (G.adj.induce (U.toFinset : Set ℕ)).Reachable
          ⟨origV.getD x.1 0, List.mem_toFinset.mpr (List.mem_map.mpr ⟨x.1, List.mem_toFinset.mp x.2, rfl⟩)⟩
          ⟨origV.getD y.1 0, List.mem_toFinset.mpr (List.mem_map.mpr ⟨y.1, List.mem_toFinset.mp y.2, rfl⟩)⟩ by
      have hr := this p
      have ha' : (⟨origV.getD va 0, List.mem_toFinset.mpr (List.mem_map.mpr ⟨va, hva, rfl⟩)⟩ :
          (U.toFinset : Set ℕ)) = a := Subtype.ext haeq
      have hb' : (⟨origV.getD vb 0, List.mem_toFinset.mpr (List.mem_map.mpr ⟨vb, hvb, rfl⟩)⟩ :
          (U.toFinset : Set ℕ)) = b := Subtype.ext hbeq
      exact ha' ▸ hb' ▸ hr
    intro x y w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u₁ u₂ _ h12 _ ih =>
      have h1_lt : u₁.1 < ctx.n₀ := (ctx.mem_expOrd_iff.mp (List.mem_of_mem_drop (List.mem_toFinset.mp u₁.2))).1
      have h2_lt : u₂.1 < ctx.n₀ := (ctx.mem_expOrd_iff.mp (List.mem_of_mem_drop (List.mem_toFinset.mp u₂.2))).1
      have hGadj := (hEmb.horig_adj u₁.1 h1_lt u₂.1 h2_lt).mp h12
      exact (show (G.adj.induce (U.toFinset : Set ℕ)).Adj
        ⟨origV.getD u₁.1 0, List.mem_toFinset.mpr (List.mem_map.mpr ⟨u₁.1, List.mem_toFinset.mp u₁.2, rfl⟩)⟩
        ⟨origV.getD u₂.1 0, List.mem_toFinset.mpr (List.mem_map.mpr ⟨u₂.1, List.mem_toFinset.mp u₂.2, rfl⟩)⟩
        from hGadj).reachable.trans ih
  · -- `horig_len`
    simp [qOrig, folioApexQuotOrigV, Q, folioApexQuotGraph]
  · -- `horig_lt`
    intro q hq hne
    have hq' : q < nExp := by change q < nExp + 1 at hq; wr_omega
    rw [hqOrig_get q hq']
    have hm := qVerts_getD_mem hq'
    refine ⟨hEmb.horig_lt _ hm.1, fun hmem => ?_⟩
    obtain ⟨v, hv, heq⟩ := List.mem_map.mp hmem
    have hv_lt := (ctx.mem_expOrd_iff.mp (List.mem_of_mem_drop hv)).1
    have hv_eq := horig_inj_H v hv_lt _ hm.1 heq
    have hnotS := ((hinv.exposed_iff _ hm.1).mp hm.2).2
    exact hnotS (hv_eq ▸ List.mem_toFinset.mpr hv)
  · -- `horig_inj`
    intro q₁ hq₁ q₂ hq₂ hne₁ hne₂ heq
    have h₁ : q₁ < nExp := by change q₁ < nExp + 1 at hq₁; wr_omega
    have h₂ : q₂ < nExp := by change q₂ < nExp + 1 at hq₂; wr_omega
    rw [hqOrig_get q₁ h₁, hqOrig_get q₂ h₂] at heq
    have hu_eq := horig_inj_H _ (qVerts_getD_mem h₁).1 _ (qVerts_getD_mem h₂).1 heq
    have h1 := qNewId_qVerts_getD h₁
    have h2 := qNewId_qVerts_getD h₂
    rw [hu_eq] at h1; exact h1.symm.trans h2
  · -- `horig_X`
    intro q hq _
    simp [Finset.mem_filter, Finset.mem_range, hq]
  · -- `hQ_adj_old`
    intro q₁ q₂ hne₁ hne₂ hadj
    have hlt₁ : q₁ < (qVerts ctx.n₀ exposed).length := by
      have ⟨_, e, he, hj⟩ := hadj
      have hv := (folioApexQuotGraph_isSimple hinv).1 e he
      change e.1 < nExp + 1 ∧ e.2 < nExp + 1 at hv
      rcases hj with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> wr_omega
    have hlt₂ : q₂ < (qVerts ctx.n₀ exposed).length := by
      have ⟨_, e, he, hj⟩ := hadj
      have hv := (folioApexQuotGraph_isSimple hinv).1 e he
      change e.1 < nExp + 1 ∧ e.2 < nExp + 1 at hv
      rcases hj with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> wr_omega
    rw [hqOrig_get q₁ hlt₁, hqOrig_get q₂ hlt₂]
    have hs := (folioApexQuotGraph_adj_iff hinv (Nat.lt_succ_of_lt hlt₁) (Nat.lt_succ_of_lt hlt₂)).mp hadj
    rw [qBack, qBack, ite_eq_left hlt₁, ite_eq_left hlt₂] at hs
    rw [hinv.s_adj] at hs
    have hm₁ := qVerts_getD_mem hlt₁
    have hm₂ := qVerts_getD_mem hlt₂
    rcases hs with ⟨_, _, _, _, hH⟩ | ⟨_, heq, _⟩ | ⟨_, heq, _⟩
    · exact (hEmb.horig_adj _ hm₁.1 _ hm₂.1).mp hH
    · wr_omega
    · wr_omega
  · -- `hQ_adj_y`
    intro q hne hadj
    have hlt : q < (qVerts ctx.n₀ exposed).length := by
      have ⟨_, e, he, hj⟩ := hadj
      have hv := (folioApexQuotGraph_isSimple hinv).1 e he
      change e.1 < nExp + 1 ∧ e.2 < nExp + 1 at hv
      rcases hj with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> wr_omega
    rw [hqOrig_get q hlt]
    have hs := (folioApexQuotGraph_adj_iff hinv (Nat.lt_succ_self nExp) (Nat.lt_succ_of_lt hlt)).mp hadj
    rw [qBack, qBack, ite_eq_right (Nat.lt_irrefl _), ite_eq_left hlt] at hs
    rw [hinv.s_adj] at hs
    have hm := qVerts_getD_mem hlt
    rcases hs with ⟨h1, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, hy⟩
    · wr_omega
    · wr_omega
    · have hln : t < ctx.lastNbr1.getD ((qVerts ctx.n₀ exposed).getD q 0) 0 :=
        ((hinv.hasY_iff _ hm.1).mp hy).2
      have hml : (mkExpOrd ctx.disc).length = ctx.c := ctx.expOrd_len
      have hme := marker_edge_iff_lastNbr1 ctx.hValid ctx.hExpPos (u := (qVerts ctx.n₀ exposed).getD q 0) (t := t) hm.1
      rw [hml] at hme
      obtain ⟨w, hwS, hadjH⟩ := hme.mpr hln
      have hw_lt : w < ctx.n₀ := (ctx.mem_expOrd_iff.mp (List.mem_of_mem_drop (List.mem_toFinset.mp hwS))).1
      exact ⟨origV.getD w 0, List.mem_map.mpr ⟨w, List.mem_toFinset.mp hwS, rfl⟩,
        (hEmb.horig_adj w hw_lt _ hm.1).mp hadjH.symm⟩
  · -- `hB_sub`
    intro b hb q hq
    have hqm : q ∈ A.vSets ⟨b, hb⟩ := by rw [← (hB_fin b hb).2]; exact List.mem_toFinset.mpr hq
    exact Finset.mem_range.mp (hAVal.1 ⟨b, hb⟩ hqm)
  · -- `hB_nodup`
    intro b hb; exact (hB_fin b hb).1
  · -- `hB_conn`
    intro b hb
    rw [(hB_fin b hb).2]; exact (hAConnDisj ⟨b, hb⟩).1
  · -- `hB_disjX`
    intro b hb q hq hne
    have hqm : q ∈ A.vSets ⟨b, hb⟩ := by rw [← (hB_fin b hb).2]; exact List.mem_toFinset.mpr hq
    have hq_lt : q < nExp + 1 := Finset.mem_range.mp (hAVal.1 ⟨b, hb⟩ hqm)
    have hq' : q < nExp := by wr_omega
    rw [hqOrig_get q hq']
    intro hx
    have hqx : q ∈ folioApexQuotXSet ctx exposed := by
      simp only [folioApexQuotXSet, Finset.mem_filter, Finset.mem_range, folioApexQuotGraph]
      exact ⟨hq_lt, hq', (hEmb.horig_X _ (qVerts_getD_mem hq').1).mp hx⟩
    exact Finset.disjoint_left.mp (hAConnDisj ⟨b, hb⟩).2 hqm hqx
  · -- `hB_disj`
    intro b₁ hb₁ b₂ hb₂ hne
    rw [(hB_fin b₁ hb₁).2, (hB_fin b₂ hb₂).2]
    exact hADisj ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ (fun h => hne (congrArg Fin.val h))
  · -- `hB_join`
    intro j
    obtain ⟨u, hu, v, hv, hadj⟩ := hAJoin j
    have hlt := apexGrid_isValid ctx.p _ (List.getElem_mem j.2)
    exact ⟨u, List.mem_toFinset.mp ((hB_fin _ hlt.1).2.symm ▸ hu),
      v, List.mem_toFinset.mp ((hB_fin _ hlt.2).2.symm ▸ hv), hadj⟩

/-- Total number of vertices across all `N = p*p + 1` disjoint witness branch lists is `≤ nExp + 1`. -/
theorem start_witness_le {nExp N : ℕ} {A : Mso.Assignment N 0} {vLists eLists : List (List ℕ)}
    (hSub : ∀ i : Fin N, A.vSets i ⊆ Finset.range (nExp + 1))
    (hDisj : ∀ i j : Fin N, i ≠ j → Disjoint (A.vSets i) (A.vSets j))
    (hWit : Mso.IsWitnessLists A vLists eLists) :
    start (fun b => vLists.getD b []) N ≤ nExp + 1 := by
  have hsum : ∀ k ≤ N, start (fun b => vLists.getD b []) k =
      ((Finset.range k).biUnion fun i => if h : i < N then A.vSets ⟨i, h⟩ else ∅).card := by
    intro k
    induction k with
    | zero => intro _; simp [start]
    | succ k ih =>
      intro hk
      have hk' : k < N := hk
      rw [start_succ, ih (by wr_omega), Finset.range_add_one, Finset.biUnion_insert,
          dite_eq_left hk']
      have hdisj_k : Disjoint (A.vSets ⟨k, hk⟩)
          ((Finset.range k).biUnion fun i => if h : i < N then A.vSets ⟨i, h⟩ else ∅) := by
        rw [Finset.disjoint_biUnion_right]
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        rw [dite_eq_left (by wr_omega)]
        exact hDisj ⟨k, hk⟩ ⟨i, by wr_omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega)
      rw [Finset.card_union_of_disjoint hdisj_k]
      obtain ⟨hkl, hnd, hfin⟩ := hWit.2.2.1 ⟨k, hk⟩
      rw [List.getD_eq_getElem _ _ hkl, ← List.toFinset_card_of_nodup hnd, hfin, Nat.add_comm]
  rw [hsum N le_rfl]
  have hsub : ((Finset.range N).biUnion fun i => if h : i < N then A.vSets ⟨i, h⟩ else ∅) ⊆
      Finset.range (nExp + 1) := by
    rw [Finset.biUnion_subset]
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    rw [dite_eq_left hiN]; exact hSub ⟨i, hiN⟩
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Upper bound on `expandedBranchesEncLen` and `folioApexExpandOutLen` for disjoint witness lists.
-/
theorem folioApexExpandOutLen_le {G : Graph} {origV U : List ℕ} {nExp p : ℕ}
    {B : ℕ → List ℕ}
    (hB_nd : ∀ b < p * p + 1, (B b).Nodup)
    (hB_disj : ∀ b₁ < p * p + 1, ∀ b₂ < p * p + 1, b₁ ≠ b₂ → Disjoint (B b₁).toFinset (B b₂).toFinset)
    (hStart : start B (p * p + 1) ≤ nExp + 1) :
    expandedBranchesEncLen origV U nExp (p * p + 1) B ≤ (p * p + 2) + (nExp + 1) + U.length ∧
    folioApexExpandOutLen G origV U nExp p B ≤ nExp + U.length + 4 * p * p + 6 := by
  wr_set N := p * p + 1
  have hle_l : ∀ (l : List ℕ), l.Nodup → (expandBranch origV U nExp l).length ≤
      l.length + (if nExp ∈ l then U.length else 0) := by
    intro l
    induction l with
    | nil => intro _; simp [expandBranch]
    | cons x tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2
      simp only [expandBranch, List.flatMap_cons, List.length_append, List.length_cons,
        List.mem_cons] at ih' ⊢
      by_cases hx : x = nExp
      · subst hx
        have hnot : x ∉ tl := hnd.1
        rw [ite_eq_right hnot] at ih'
        rw [ite_eq_left rfl, ite_eq_left (Or.inl rfl)]
        wr_omega
      · have hne : nExp ≠ x := Ne.symm hx
        rw [ite_eq_right hx]
        simp only [hne, false_or, List.length_singleton]
        wr_omega
  have hle_b : ∀ b < N, (expandBranch origV U nExp (B b)).length ≤
      (B b).length + (if nExp ∈ B b then U.length else 0) :=
    fun b hb => hle_l (B b) (hB_nd b hb)
  have hsum_in : ∀ k ≤ N,
      ((List.range k).map fun b => if nExp ∈ B b then U.length else 0).sum ≤ U.length := by
    intro k hk
    by_cases hex : ∃ b₀ < k, nExp ∈ B b₀
    · obtain ⟨b₀, hb₀, hm₀⟩ := hex
      have huniq : ∀ b < k, nExp ∈ B b → b = b₀ := fun b hb hm => by
        by_contra hne
        exact Finset.disjoint_left.mp (hB_disj b (by wr_omega) b₀ (by wr_omega) hne)
          (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hm₀)
      have haux : ∀ m ≤ k, ((List.range m).map fun b => if nExp ∈ B b then U.length else 0).sum =
          if b₀ < m then U.length else 0 := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [List.range_succ, List.map_append, List.sum_append, ih (by wr_omega),
              List.map_singleton, List.sum_singleton]
          by_cases hmb : m = b₀
          · subst hmb; simp [hm₀]
          · have hnot : nExp ∉ B m := fun h => hmb (huniq m (by wr_omega) h)
            simp only [hnot, ↓reduceIte, Nat.add_zero]
            split_ifs <;> wr_omega
      rw [haux k le_rfl, ite_eq_left hb₀]
    · have hzero : ∀ m ≤ k, ((List.range m).map fun b => if nExp ∈ B b then U.length else 0).sum = 0 := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hnot : nExp ∉ B m := fun h => hex ⟨m, by wr_omega, h⟩
          rw [List.range_succ, List.map_append, List.sum_append, ih (by wr_omega),
              List.map_singleton, List.sum_singleton, ite_eq_right hnot]
      rw [hzero k le_rfl]; wr_omega
  have hsum_exp : ((List.range N).map fun b => (expandBranch origV U nExp (B b)).length).sum ≤
      start B N + U.length := by
    have h1 : ∀ k ≤ N, ((List.range k).map fun b => (expandBranch origV U nExp (B b)).length).sum ≤
        start B k + ((List.range k).map fun b => if nExp ∈ B b then U.length else 0).sum := by
      intro k
      induction k with
      | zero => intro _; simp [start]
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            start_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have := ih (by wr_omega)
        have := hle_b k hk
        wr_omega
    exact (h1 N le_rfl).trans (Nat.add_le_add_left (hsum_in N le_rfl) _)
  have hbr_len : expandedBranchesEncLen origV U nExp N B =
      1 + N + ((List.range N).map fun b => (expandBranch origV U nExp (B b)).length).sum := by
    unfold expandedBranchesEncLen encLists encList
    simp only [List.length_cons, List.length_flatMap, List.map_map]
    have haux : ∀ (ls : List (List ℕ)), (ls.map fun x => x.length + 1).sum = ls.length + (ls.map List.length).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; wr_omega
    have := haux ((List.range N).map fun b => expandBranch origV U nExp (B b))
    simp only [List.length_map, List.length_range, List.map_map, Function.comp_def] at this ⊢
    wr_omega
  have h1 : expandedBranchesEncLen origV U nExp N B ≤ (p * p + 2) + (nExp + 1) + U.length := by
    rw [hbr_len]; dsimp only [N] at hsum_exp hStart ⊢; wr_omega
  have h2 : folioApexExpandOutLen G origV U nExp p B ≤ nExp + U.length + 4 * p * p + 6 := by
    unfold folioApexExpandOutLen expandedApexModel MinorModel.encode
    rw [List.length_append]
    wr_set brOf := (List.range (p * p + 1)).foldl
      (fun arr b => markBranch arr b (((List.range (p * p + 1)).map fun b =>
        expandBranch origV U nExp (B b)).getD b [])) (List.replicate G.n (p * p + 1))
    have he_len : (encList (scanApexJoinsPrefix G p brOf G.m)).length = 1 + apexEdgeCount p := by
      unfold encList
      have hsc : ∀ k, (scanApexJoinsPrefix G p brOf k).length = apexEdgeCount p := fun k => by
        induction k with
        | zero => simp [scanApexJoinsPrefix]
        | succ k ih =>
          have hstep : scanApexJoinsPrefix G p brOf (k + 1) =
              joinScanStep p brOf (scanApexJoinsPrefix G p brOf k) k (G.edges.getD k (0, 0)) := by
            simp [scanApexJoinsPrefix, List.range_succ]
          rw [hstep]; unfold joinScanStep; dsimp only; split_ifs <;> simp [ih]
      simp only [List.length_cons, hsc G.m]; wr_omega
    have hae : apexEdgeCount p ≤ 3 * (p * p) := by
      unfold apexEdgeCount
      have hsub : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
      wr_omega
    have h4p : 4 * p * p = 4 * (p * p) := Nat.mul_assoc 4 p p
    change 1 + (expandedBranchesEncLen origV U nExp N B + _) ≤ _
    rw [he_len, h4p]; wr_omega
  exact ⟨h1, h2⟩

/-! ## Section 3: Component-completion compressed residual graph `folioApexCompResGraph` -/

/-- Surviving non-`X` vertices `< n₀` (in `H`-IDs, strictly increasing). -/
def cVerts (n₀ : ℕ) (alive inX : List ℕ) : List ℕ :=
  (List.range n₀).filter fun u => decide (alive.getD u 0 = 1 ∧ inX.getD u 0 = 0)

/-- Compressed ID of a surviving non-`X` vertex `u` in `folioApexCompResGraph`. -/
def cNewId (alive inX : List ℕ) (u : ℕ) : ℕ :=
  ((List.range u).filter fun w => decide (alive.getD w 0 = 1 ∧ inX.getD w 0 = 0)).length

/-- Surviving component edges contributed by `u` (strictly ordered `u < v`). -/
def cEdgesVert (H : Graph) (alive inX : List ℕ) (u : ℕ) : List (ℕ × ℕ) :=
  if alive.getD u 0 = 1 ∧ inX.getD u 0 = 0 then
    (incNbrList H u).filterMap fun v =>
      if u < v ∧ alive.getD v 0 = 1 ∧ inX.getD v 0 = 0 then
        some (cNewId alive inX u, cNewId alive inX v)
      else none
  else []

/-- Compressed simple graph `F_comp` representing `H[alive \ X_loc]`. -/
def folioApexCompResGraph (ctx : FolioApexCompCtx) (alive : List ℕ) : Graph where
  n := (cVerts ctx.n₀ alive ctx.inX).length
  edges := (List.range ctx.n₀).flatMap fun u => cEdgesVert ctx.H alive ctx.inX u

/-- Surviving component vertices mapped back to original `G`-IDs (`U_i`). -/
def folioApexCompU (origV : List ℕ) (ctx : FolioApexCompCtx) (alive : List ℕ) : List ℕ :=
  (cVerts ctx.n₀ alive ctx.inX).map fun u => origV.getD u 0

/-- Map every bag vertex `j` of a local tree decomposition `D` to `U.getD j 0`. -/
def folioApexMapTd (U : List ℕ) (D : TreeDecomp) : TreeDecomp where
  bags := D.bags.map fun b => b.map fun j => U.getD j 0
  treeEdges := D.treeEdges

lemma cVerts_mem_iff {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hinv : FolioApexSweepInv ctx t alive exposed hasY s) (u : ℕ) :
    u ∈ cVerts ctx.n₀ alive ctx.inX ↔ u ∈ folioApexAliveSet alive ctx.n₀ \ ctx.xSet := by
  simp only [cVerts, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_sdiff,
    folioApexAliveSet, Finset.mem_filter, Finset.mem_range, FolioApexCompCtx.xSet, mem_inXSet, ctx.hInX_len]
  constructor
  · rintro ⟨hu, hal, hin⟩
    exact ⟨⟨hu, by wr_omega⟩, fun h => h.2 hin⟩
  · rintro ⟨⟨hu, hal⟩, hnotX⟩
    have hal1 : alive.getD u 0 = 1 := (hinv.alive_bin u hu).resolve_left hal
    have hin0 : ctx.inX.getD u 0 = 0 := by
      by_contra hne; exact hnotX ⟨hu, hne⟩
    exact ⟨hu, hal1, hin0⟩

lemma cVerts_length_le_c {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hinv : FolioApexSweepInv ctx t alive exposed hasY s) :
    (cVerts ctx.n₀ alive ctx.inX).length ≤ ctx.c := by
  have hsub : (cVerts ctx.n₀ alive ctx.inX).toFinset ⊆ ctx.disc.toFinset := by
    intro u hu
    rw [ctx.hCovers, Finset.mem_filter, Finset.mem_range]
    have hm := (cVerts_mem_iff hinv u).mp (List.mem_toFinset.mp hu)
    exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1,
      (Finset.mem_sdiff.mp hm).2⟩
  have hcard := Finset.card_le_card hsub
  have hcnd : (cVerts ctx.n₀ alive ctx.inX).Nodup := filter_range_nodup _ _
  rw [List.toFinset_card_of_nodup hcnd,
      List.toFinset_card_of_nodup ctx.hBfs.nodup] at hcard
  exact hcard

lemma cVerts_nonempty_final {ctx : FolioApexCompCtx} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hinv : FolioApexSweepInv ctx (ctx.c - 1) alive exposed hasY s) :
    ctx.y_seed ∈ cVerts ctx.n₀ alive ctx.inX := by
  rw [cVerts_mem_iff hinv, Finset.mem_sdiff]
  have hy_suf : ctx.y_seed ∈ suffixSet ctx.expOrd (ctx.c - 1) := by
    rw [ctx.suffixSet_last]; exact Finset.mem_singleton_self _
  have hy_mem : ctx.y_seed ∈ ctx.disc := by
    rw [← ctx.hBfs.head_eq, List.getD_eq_getElem _ _ ctx.hBfs.nonempty]
    exact List.getElem_mem ctx.hBfs.nonempty
  exact ⟨hinv.suffix_sub hy_suf, (ctx.hBfs.mem_valid _ hy_mem).2⟩

lemma cNewId_lt {n₀ u : ℕ} {alive inX : List ℕ}
    (hu : u < n₀) (hkeep : alive.getD u 0 = 1 ∧ inX.getD u 0 = 0) :
    cNewId alive inX u < (cVerts n₀ alive inX).length :=
  filter_range_prefix_len_lt hu (decide_eq_true hkeep)

lemma cVerts_getD_cNewId {n₀ u : ℕ} {alive inX : List ℕ}
    (hu : u < n₀) (hkeep : alive.getD u 0 = 1 ∧ inX.getD u 0 = 0) :
    (cVerts n₀ alive inX).getD (cNewId alive inX u) 0 = u := by
  rw [List.getD_eq_getElem _ _ (cNewId_lt hu hkeep)]
  exact filter_range_getElem_prefix hu (decide_eq_true hkeep)

lemma cNewId_cVerts_getD {n₀ i : ℕ} {alive inX : List ℕ}
    (hi : i < (cVerts n₀ alive inX).length) :
    cNewId alive inX ((cVerts n₀ alive inX).getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ hi]
  exact filter_range_prefix_of_getElem hi

lemma cNewId_inj {alive inX : List ℕ} {u v : ℕ}
    (hu : alive.getD u 0 = 1 ∧ inX.getD u 0 = 0)
    (hv : alive.getD v 0 = 1 ∧ inX.getD v 0 = 0)
    (heq : cNewId alive inX u = cNewId alive inX v) : u = v :=
  filter_range_prefix_inj (decide_eq_true hu) (decide_eq_true hv) heq

lemma cVerts_getD_mem {n₀ i : ℕ} {alive inX : List ℕ}
    (hi : i < (cVerts n₀ alive inX).length) :
    (cVerts n₀ alive inX).getD i 0 < n₀ ∧
      alive.getD ((cVerts n₀ alive inX).getD i 0) 0 = 1 ∧
      inX.getD ((cVerts n₀ alive inX).getD i 0) 0 = 0 := by
  have h := filter_range_getD_mem hi
  exact ⟨h.1, of_decide_eq_true h.2⟩

theorem folioApexCompResGraph_m_le {ctx : FolioApexCompCtx} {alive : List ℕ} :
    (folioApexCompResGraph ctx alive).m ≤ ctx.m₀ := by
  have hle : (folioApexCompResGraph ctx alive).m ≤
      ((List.range ctx.H.n).flatMap fun u =>
        (incNbrList ctx.H u).filterMap fun v => if u < v then some (u, v) else none).length := by
    change ((List.range ctx.H.n).flatMap fun u => cEdgesVert ctx.H alive ctx.inX u).length ≤ _
    simp only [List.length_flatMap]
    apply List.sum_le_sum
    intro u _
    simp only [cEdgesVert]
    split_ifs
    · clear ‹_›
      induction (incNbrList ctx.H u) with
      | nil => simp
      | cons v tl ih =>
        simp only [List.filterMap_cons]
        by_cases h1 : u < v
        · by_cases h2 : alive.getD v 0 = 1 ∧ ctx.inX.getD v 0 = 0
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1]; simp only [List.length_cons]; wr_omega
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1]; simp only [List.length_cons]; wr_omega
        · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]; exact ih
    · simp
  exact hle.trans (sum_filter_lt_incNbrList_le ctx.hSimple)

theorem folioApexCompResGraph_isSimple {ctx : FolioApexCompCtx} {alive : List ℕ} :
    (folioApexCompResGraph ctx alive).IsSimple := by
  wr_set nC := (cVerts ctx.n₀ alive ctx.inX).length
  have hlt : ∀ e ∈ (folioApexCompResGraph ctx alive).edges, e.1 < e.2 ∧ e.2 < nC := by
    intro e he
    simp only [folioApexCompResGraph, List.mem_flatMap, List.mem_range, cEdgesVert] at he
    obtain ⟨u, _, he⟩ := he
    split_ifs at he with hu_k
    · simp only [List.mem_filterMap] at he
      obtain ⟨v, hv, hfv⟩ := he
      split_ifs at hfv with hc
      simp only [Option.some.injEq] at hfv; subst hfv
      have hv_lt : v < ctx.n₀ := incNbrList_lt ctx.hValid hv
      exact ⟨filter_range_prefix_len_lt hc.1 (decide_eq_true hu_k), cNewId_lt hv_lt hc.2⟩
    · simp at he
  have hnd : (folioApexCompResGraph ctx alive).edges.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
    · simp only [cEdgesVert]
      split_ifs with hu_k
      · refine nodup_filterMap_of_inj (incNbrList_nodup_of_isSimple ctx.hSimple u) ?_
        intro v₁ v₂ p hp₁ hp₂
        split_ifs at hp₁ hp₂ with hc₁ hc₂
        simp only [Option.some.injEq] at hp₁ hp₂
        exact cNewId_inj hc₁.2 hc₂.2 (congrArg Prod.snd (hp₁.trans hp₂.symm))
      · exact List.nodup_nil
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro u₁ _ u₂ _ hne e he₁ he₂
      simp only [cEdgesVert] at he₁ he₂
      split_ifs at he₁ with hk₁
      · split_ifs at he₂ with hk₂
        · simp only [List.mem_filterMap] at he₁ he₂
          obtain ⟨v₁, _, h₁⟩ := he₁; obtain ⟨v₂, _, h₂⟩ := he₂
          split_ifs at h₁; split_ifs at h₂
          simp only [Option.some.injEq] at h₁ h₂
          exact hne (cNewId_inj hk₁ hk₂ (congrArg Prod.fst (h₁.trans h₂.symm)))
        · simp at he₂
      · simp at he₁
  exact ⟨fun e he => by change e.1 < nC ∧ e.2 < nC; have := hlt e he; wr_omega,
    fun e he => Nat.ne_of_lt (hlt e he).1,
    nodup_sym2_of_lt_nodup (fun e he => (hlt e he).1) hnd⟩

theorem folioApexCompResGraph_adj_iff {ctx : FolioApexCompCtx} {alive : List ℕ}
    {i j : ℕ} (hi : i < (folioApexCompResGraph ctx alive).n) (hj : j < (folioApexCompResGraph ctx alive).n) :
    (folioApexCompResGraph ctx alive).adj.Adj i j ↔
      ctx.H.adj.Adj ((cVerts ctx.n₀ alive ctx.inX).getD i 0)
        ((cVerts ctx.n₀ alive ctx.inX).getD j 0) := by
  have hiM := cVerts_getD_mem hi
  have hjM := cVerts_getD_mem hj
  constructor
  · rintro ⟨_, e, he, hjoin⟩
    simp only [folioApexCompResGraph, List.mem_flatMap, List.mem_range, cEdgesVert] at he
    obtain ⟨u, hu, he⟩ := he
    split_ifs at he with huk
    · simp only [List.mem_filterMap] at he
      obtain ⟨v, hv, hfv⟩ := he
      split_ifs at hfv with hc
      simp only [Option.some.injEq] at hfv; subst hfv
      have hv_lt : v < ctx.n₀ := incNbrList_lt ctx.hValid hv
      have hadjH : ctx.H.adj.Adj u v := adj_iff_mem_incNbrList.mpr ⟨by wr_omega, hv⟩
      rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [cVerts_getD_cNewId hu huk, cVerts_getD_cNewId hv_lt hc.2]
      · rw [cVerts_getD_cNewId hv_lt hc.2, cVerts_getD_cNewId hu huk]; exact hadjH.symm
    · simp at he
  · intro hadjH
    have hne_uv : (cVerts ctx.n₀ alive ctx.inX).getD i 0 ≠ (cVerts ctx.n₀ alive ctx.inX).getD j 0 := hadjH.ne
    have hne_ij : i ≠ j := fun h => hne_uv (by rw [h])
    rcases Nat.lt_or_gt_of_ne hne_uv with hlt | hgt
    · refine ⟨hne_ij, (i, j), ?_, Or.inl ⟨rfl, rfl⟩⟩
      simp only [folioApexCompResGraph, List.mem_flatMap, List.mem_range, cEdgesVert]
      refine ⟨(cVerts ctx.n₀ alive ctx.inX).getD i 0, hiM.1, ?_⟩
      rw [ite_eq_left hiM.2]
      refine List.mem_filterMap.mpr ⟨(cVerts ctx.n₀ alive ctx.inX).getD j 0,
        (adj_iff_mem_incNbrList.mp hadjH).2, ?_⟩
      rw [ite_eq_left ⟨hlt, hjM.2⟩, cNewId_cVerts_getD hi, cNewId_cVerts_getD hj]
    · refine ⟨hne_ij, (j, i), ?_, Or.inr ⟨rfl, rfl⟩⟩
      simp only [folioApexCompResGraph, List.mem_flatMap, List.mem_range, cEdgesVert]
      refine ⟨(cVerts ctx.n₀ alive ctx.inX).getD j 0, hjM.1, ?_⟩
      rw [ite_eq_left hjM.2]
      refine List.mem_filterMap.mpr ⟨(cVerts ctx.n₀ alive ctx.inX).getD i 0,
        (adj_iff_mem_incNbrList.mp hadjH.symm).2, ?_⟩
      rw [ite_eq_left ⟨hgt, hiM.2⟩, cNewId_cVerts_getD hj, cNewId_cVerts_getD hi]

/-- At completion (`t = c - 1`), `folioApexCompResGraph ctx alive` has treewidth `≤ ctx.kDyn`. -/
theorem folioApexCompResGraph_tw {ctx : FolioApexCompCtx} {alive exposed hasY : List ℕ}
    {s : ColoredGraph (ctx.a + 1)} (hinv : FolioApexSweepInv ctx (ctx.c - 1) alive exposed hasY s) :
    ∃ D : TreeDecomp, D.IsTreeDecomposition (folioApexCompResGraph ctx alive) ∧ D.WidthAtMost ctx.kDyn := by
  wr_set U_comp := folioApexAliveSet alive ctx.n₀ \ ctx.xSet
  refine folioApexCompRes_tw_of_final_sweep ctx.hValid folioApexCompResGraph_isSimple.1
    ((cVerts_mem_iff hinv _).mp (cVerts_nonempty_final hinv))
    (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
    rfl (filter_range_nodup _ _) (fun u => (cVerts_mem_iff hinv u).symm)
    (fun i hi j hj => folioApexCompResGraph_adj_iff hi hj)
    hinv.s_n ?_ hinv.s_tw
  intro u hu v hv hadjH
  have hu_al := (Finset.mem_sdiff.mp hu).1
  have hv_al := (Finset.mem_sdiff.mp hv).1
  have hu_lt : u < ctx.n₀ := Finset.mem_range.mp (Finset.mem_filter.mp hu_al).1
  have hv_lt : v < ctx.n₀ := Finset.mem_range.mp (Finset.mem_filter.mp hv_al).1
  have hml : (mkExpOrd ctx.disc).length = ctx.c := ctx.expOrd_len
  have hsuf_last : suffixSet (mkExpOrd ctx.disc) (ctx.c - 1) = {ctx.y_seed} := ctx.suffixSet_last
  by_cases huy : u = ctx.y_seed
  · subst huy
    have hvy : v ≠ ctx.y_seed := hadjH.ne.symm
    have hv_exp : exposed.getD v 0 = 1 :=
      (hinv.exposed_iff v hv_lt).mpr ⟨hv_al, by rw [ctx.suffixSet_last]; simp [hvy]⟩
    have hv_ln : ctx.c - 1 < ctx.lastNbr1.getD v 0 := by
      have hme := marker_edge_iff_lastNbr1 ctx.hValid ctx.hExpPos (u := v) (t := ctx.c - 1) hv_lt
      rw [hml] at hme
      exact hme.mp ⟨ctx.y_seed, by rw [hsuf_last]; exact Finset.mem_singleton_self _, hadjH.symm⟩
    have hv_y : hasY.getD v 0 = 1 := (hinv.hasY_iff v hv_lt).mpr ⟨hv_exp, hv_ln⟩
    simp only [↓reduceIte, hvy]
    exact (hinv.s_adj ctx.n₀ v).mpr (Or.inr (Or.inr ⟨hv_lt, rfl, hv_y⟩))
  · by_cases hvy : v = ctx.y_seed
    · subst hvy
      have hu_exp : exposed.getD u 0 = 1 :=
        (hinv.exposed_iff u hu_lt).mpr ⟨hu_al, by rw [ctx.suffixSet_last]; simp [huy]⟩
      have hu_ln : ctx.c - 1 < ctx.lastNbr1.getD u 0 := by
        have hme := marker_edge_iff_lastNbr1 ctx.hValid ctx.hExpPos (u := u) (t := ctx.c - 1) hu_lt
        rw [hml] at hme
        exact hme.mp ⟨ctx.y_seed, by rw [hsuf_last]; exact Finset.mem_singleton_self _, hadjH⟩
      have hu_y : hasY.getD u 0 = 1 := (hinv.hasY_iff u hu_lt).mpr ⟨hu_exp, hu_ln⟩
      simp only [huy, ↓reduceIte]
      exact (hinv.s_adj u ctx.n₀).mpr (Or.inr (Or.inl ⟨hu_lt, rfl, hu_y⟩))
    · have hu_exp : exposed.getD u 0 = 1 :=
        (hinv.exposed_iff u hu_lt).mpr ⟨hu_al, by rw [ctx.suffixSet_last]; simp [huy]⟩
      have hv_exp : exposed.getD v 0 = 1 :=
        (hinv.exposed_iff v hv_lt).mpr ⟨hv_al, by rw [ctx.suffixSet_last]; simp [hvy]⟩
      simp only [huy, hvy, ↓reduceIte]
      exact (hinv.s_adj u v).mpr (Or.inl ⟨hu_lt, hv_lt, hu_exp, hv_exp, hadjH⟩)

/-- Mapping a local tree decomposition of `folioApexCompResGraph ctx alive` back to original `G`-IDs
produces a valid induced tree decomposition of `G[U_i]` of width `≤ 3 * ctx.kDyn + 2`. -/
theorem folioApexMapTd_valid {G : Graph} {X origV : List ℕ} {ctx : FolioApexCompCtx}
    {alive exposed hasY : List ℕ} {s : ColoredGraph (ctx.a + 1)} {D_loc : TreeDecomp}
    (hEmb : FolioApexCompEmbed G X ctx origV)
    (hinv : FolioApexSweepInv ctx (ctx.c - 1) alive exposed hasY s)
    (hTD : D_loc.IsTreeDecomposition (folioApexCompResGraph ctx alive))
    (hW : ∀ j : Fin D_loc.k, (D_loc.bag j.1).card ≤ widthTestBound ctx.kDyn) :
    let U_i := folioApexCompU origV ctx alive
    let D_i := folioApexMapTd U_i D_loc
    U_i.Nodup ∧ (∀ v ∈ U_i, v < G.n) ∧ (∀ v ∈ U_i, v ∉ X) ∧
    D_i.IsInducedTreeDecomp G U_i.toFinset ∧
    D_i.WidthAtMost (3 * ctx.kDyn + 2) ∧
    D_i.encode.length = D_loc.encode.length ∧
    (∀ e ∈ D_i.treeEdges, e.1 < D_i.k ∧ e.2 < D_i.k) := by
  wr_set cv := cVerts ctx.n₀ alive ctx.inX
  wr_set U_i := folioApexCompU origV ctx alive
  wr_set D_i := folioApexMapTd U_i D_loc
  have hU_len : U_i.length = cv.length := by simp [U_i, folioApexCompU, cv]
  have horig_inj : ∀ q₁ < ctx.n₀, ∀ q₂ < ctx.n₀, origV.getD q₁ 0 = origV.getD q₂ 0 → q₁ = q₂ := by
    intro q₁ h₁ q₂ h₂ heq
    rw [List.getD_eq_getElem _ _ (by rw [hEmb.horig_len]; exact h₁),
        List.getD_eq_getElem _ _ (by rw [hEmb.horig_len]; exact h₂)] at heq
    exact (List.Nodup.getElem_inj_iff hEmb.horig_nd).mp heq
  have hU_nd : U_i.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha : a.1 < cv.length := by rw [← hU_len]; exact a.2
    have hb : b.1 < cv.length := by rw [← hU_len]; exact b.2
    simp only [U_i, folioApexCompU, List.getElem_map] at hab
    have hcv_a : cv[a.1]'ha = cv.getD a.1 0 := (List.getD_eq_getElem _ _ ha).symm
    have hcv_b : cv[b.1]'hb = cv.getD b.1 0 := (List.getD_eq_getElem _ _ hb).symm
    rw [hcv_a, hcv_b] at hab
    have hq_eq := horig_inj _ (cVerts_getD_mem ha).1 _ (cVerts_getD_mem hb).1 hab
    have h1 := cNewId_cVerts_getD ha
    have h2 := cNewId_cVerts_getD hb
    rw [hq_eq] at h1
    exact Fin.ext (h1.symm.trans h2)
  have hU_lt : ∀ v ∈ U_i, v < G.n := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact hEmb.horig_lt u (List.mem_range.mp (List.mem_filter.mp hu).1)
  have hU_disjX : ∀ v ∈ U_i, v ∉ X := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hm := (cVerts_mem_iff hinv u).mp hu
    exact mt (hEmb.horig_X u (List.mem_range.mp (List.mem_filter.mp hu).1)).mp (Finset.mem_sdiff.mp hm).2
  have hk : D_i.k = D_loc.k := by simp [D_i, folioApexMapTd, TreeDecomp.k]
  have hU_get : ∀ j < cv.length, U_i.getD j 0 = origV.getD (cv.getD j 0) 0 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ hj]
    simp [U_i, folioApexCompU, cv]
  have hU_inj : ∀ j₁ < cv.length, ∀ j₂ < cv.length, U_i.getD j₁ 0 = U_i.getD j₂ 0 → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ heq
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at heq
    exact (List.Nodup.getElem_inj_iff hU_nd).mp heq
  have hbag : ∀ t < D_loc.k, D_i.bag t = (D_loc.bag t).image fun j => U_i.getD j 0 := fun t ht => by
    have ht' : t < D_loc.bags.length := ht
    unfold TreeDecomp.bag; dsimp only [D_i, folioApexMapTd]
    rw [List.getD_eq_getElem _ _ (by simp [ht']), List.getElem_map, List.getD_eq_getElem _ _ ht']
    ext x; simp
  let iso : D_i.tree ≃g D_loc.tree := treeIsoSameEdges' hk rfl
  have hU_ne : U_i.toFinset ≠ ∅ := by
    intro he
    have hy := cVerts_nonempty_final hinv
    have hmem : origV.getD ctx.y_seed 0 ∈ U_i.toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨ctx.y_seed, hy, rfl⟩)
    rw [he] at hmem; simp at hmem
  have hITD : D_i.IsInducedTreeDecomp G U_i.toFinset := by
    refine ⟨fun e he => by simpa [hk] using hTD.1 e he, hTD.2.1, isTree_of_iso' iso hTD.2.2.1,
      fun h0 => absurd h0 hU_ne, ?_, ?_, ?_, ?_⟩
    · intro t v hv
      have ht : t.1 < D_loc.k := by rw [← hk]; exact t.2
      rw [hbag t.1 ht, Finset.mem_image] at hv
      obtain ⟨j, hj, rfl⟩ := hv
      have hj_lt : j < cv.length := hTD.2.2.2.2.1 ⟨t.1, ht⟩ j hj
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.mem_toFinset.mpr (List.getElem_mem (by wr_omega))
    · intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
      have hj' : j < cv.length := by wr_omega
      obtain ⟨t, ht⟩ := hTD.2.2.2.2.2.1 j hj'
      refine ⟨⟨t.1, by rw [hk]; exact t.2⟩, ?_⟩
      rw [hbag t.1 t.2, Finset.mem_image]
      exact ⟨j, ht, List.getD_eq_getElem _ _ hj⟩
    · intro u hu v hv hadjG
      obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
      obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
      have hiu' : iu < cv.length := by wr_omega
      have hiv' : iv < cv.length := by wr_omega
      have hGu : U_i[iu]'hiu = origV.getD (cv.getD iu 0) 0 := by
        rw [← List.getD_eq_getElem _ _ hiu, hU_get iu hiu']
      have hGv : U_i[iv]'hiv = origV.getD (cv.getD iv 0) 0 := by
        rw [← List.getD_eq_getElem _ _ hiv, hU_get iv hiv']
      rw [hGu, hGv] at hadjG
      have hadjH := (hEmb.horig_adj _ (cVerts_getD_mem hiu').1 _ (cVerts_getD_mem hiv').1).mpr hadjG
      have hadjF := (folioApexCompResGraph_adj_iff (ctx := ctx) (alive := alive) hiu' hiv').mpr hadjH
      obtain ⟨_, e, he, hjoin⟩ := hadjF
      obtain ⟨t, ht1, ht2⟩ := hTD.2.2.2.2.2.2.1 e he
      refine ⟨⟨t.1, by rw [hk]; exact t.2⟩, ?_, ?_⟩
      · rw [hbag t.1 t.2, Finset.mem_image]
        rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨iu, h1 ▸ ht1, List.getD_eq_getElem _ _ hiu⟩
        · exact ⟨iu, h2 ▸ ht2, List.getD_eq_getElem _ _ hiu⟩
      · rw [hbag t.1 t.2, Finset.mem_image]
        rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨iv, h2 ▸ ht2, List.getD_eq_getElem _ _ hiv⟩
        · exact ⟨iv, h1 ▸ ht1, List.getD_eq_getElem _ _ hiv⟩
    · intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
      have hj' : j < cv.length := by wr_omega
      refine induce_conn_of_iso' iso (T := {t : Fin D_loc.k | j ∈ D_loc.bag t.1})
        (fun t => ?_) (hTD.2.2.2.2.2.2.2 j hj')
      have ht : t.1 < D_loc.k := by rw [← hk]; exact t.2
      change U_i[j]'hj ∈ D_i.bag t.1 ↔ j ∈ D_loc.bag t.1
      rw [hbag t.1 ht, Finset.mem_image]
      constructor
      · rintro ⟨j', hj'm, heq⟩
        have hj'_lt : j' < cv.length := hTD.2.2.2.2.1 ⟨t.1, ht⟩ j' hj'm
        have hjj : j' = j := hU_inj j' hj'_lt j hj' (heq.trans (List.getD_eq_getElem _ _ hj).symm)
        rwa [← hjj]
      · intro hj_mem; exact ⟨j, hj_mem, List.getD_eq_getElem _ _ hj⟩
  have hWi : D_i.WidthAtMost (3 * ctx.kDyn + 2) := fun t => by
    have ht : t.1 < D_loc.k := by rw [← hk]; exact t.2
    rw [hbag t.1 ht]
    have h1 := Finset.card_image_le (s := D_loc.bag t.1) (f := fun j => U_i.getD j 0)
    have h2 : (D_loc.bag t.1).card ≤ widthTestBound ctx.kDyn := hW ⟨t.1, ht⟩
    unfold widthTestBound at h2; wr_omega
  have hEncLen : D_i.encode.length = D_loc.encode.length := by
    unfold TreeDecomp.encode encLists encList
    rw [List.length_append, List.length_append]
    congr 1
    simp only [D_i, folioApexMapTd, List.length_cons, List.length_map, List.length_flatMap, List.map_map]
    congr 1; congr 1
    apply List.map_congr_left; intro b _; simp
  have hTE : ∀ e ∈ D_i.treeEdges, e.1 < D_i.k ∧ e.2 < D_i.k := fun e he => by
    have := hTD.1 e he; exact ⟨hk ▸ this.1, hk ▸ this.2.1⟩
  exact ⟨hU_nd, hU_lt, hU_disjX, hITD, hWi, hEncLen, hTE⟩

/-- Folio preservation for a completed component: `folioOn G (X ∪ U_i) X d = folioOn G (X ∪ C_i) X d`. -/
theorem folioApexCompU_folio_eq {G : Graph} {X origV : List ℕ} {ctx : FolioApexCompCtx}
    {alive exposed hasY : List ℕ} {s : ColoredGraph (ctx.a + 1)}
    (hEmb : FolioApexCompEmbed G X ctx origV)
    (hinv : FolioApexSweepInv ctx (ctx.c - 1) alive exposed hasY s) :
    let U_i := folioApexCompU origV ctx alive
    let C_i := (ctx.disc.map fun v => origV.getD v 0).toFinset
    folioOn G (X.toFinset ∪ U_i.toFinset) X.toFinset ctx.d =
      folioOn G (X.toFinset ∪ C_i) X.toFinset ctx.d := by
  classical
  wr_set U_i := folioApexCompU origV ctx alive
  wr_set C_i := (ctx.disc.map fun v => origV.getD v 0).toFinset
  have horig_inj : ∀ q₁ < ctx.n₀, ∀ q₂ < ctx.n₀, origV.getD q₁ 0 = origV.getD q₂ 0 → q₁ = q₂ := by
    intro q₁ h₁ q₂ h₂ heq
    rw [List.getD_eq_getElem _ _ (by rw [hEmb.horig_len]; exact h₁),
        List.getD_eq_getElem _ _ (by rw [hEmb.horig_len]; exact h₂)] at heq
    exact (List.Nodup.getElem_inj_iff hEmb.horig_nd).mp heq
  -- Local inverse `φ : X → ctx.xSet`
  let φ (x : ℕ) : ℕ := if h : x ∈ X then (hEmb.horig_X_surj x h).choose else 0
  have hφ_spec : ∀ x ∈ X, φ x < ctx.n₀ ∧ origV.getD (φ x) 0 = x ∧ φ x ∈ ctx.xSet := fun x hx => by
    have hs : (hEmb.horig_X_surj x hx).choose < ctx.n₀ ∧
        origV.getD (hEmb.horig_X_surj x hx).choose 0 = x := (hEmb.horig_X_surj x hx).choose_spec
    have hφ_eq : φ x = (hEmb.horig_X_surj x hx).choose := by simp [φ, hx]
    rw [hφ_eq]
    exact ⟨hs.1, hs.2, (hEmb.horig_X _ hs.1).mp (hs.2.symm ▸ hx)⟩
  have hφ_inj : Set.InjOn φ (X.toFinset : Set ℕ) := fun x hx y hy hxy => by
    have hx' := List.mem_toFinset.mp hx
    have hy' := List.mem_toFinset.mp hy
    have h1 := (hφ_spec x hx').2.1
    have h2 := (hφ_spec y hy').2.1
    rw [hxy] at h1; exact h1.symm.trans h2
  have himg_alive : (folioApexAliveSet alive ctx.n₀).image (fun q => origV.getD q 0) = X.toFinset ∪ U_i.toFinset := by
    ext v
    simp only [Finset.mem_image, Finset.mem_union, List.mem_toFinset, U_i, folioApexCompU, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq_lt : q < ctx.n₀ := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
      by_cases hqX : q ∈ ctx.xSet
      · exact Or.inl ((hEmb.horig_X q hq_lt).mpr hqX)
      · exact Or.inr ⟨q, (cVerts_mem_iff hinv q).mpr (Finset.mem_sdiff.mpr ⟨hq, hqX⟩), rfl⟩
    · rintro (hvX | ⟨q, hq, rfl⟩)
      · have hxs := hφ_spec v hvX
        exact ⟨φ v, hinv.x_sub hxs.2.2, hxs.2.1⟩
      · exact ⟨q, (Finset.mem_sdiff.mp ((cVerts_mem_iff hinv q).mp hq)).1, rfl⟩
  have himg_all : (Finset.range ctx.n₀).image (fun q => origV.getD q 0) = X.toFinset ∪ C_i := by
    ext v
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_union, List.mem_toFinset, C_i, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      by_cases hqX : q ∈ ctx.xSet
      · exact Or.inl ((hEmb.horig_X q hq).mpr hqX)
      · have hqd : q ∈ ctx.disc := List.mem_toFinset.mp (by rw [ctx.hCovers]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hqX⟩)
        exact Or.inr ⟨q, hqd, rfl⟩
    · rintro (hvX | ⟨q, hqd, rfl⟩)
      · have hxs := hφ_spec v hvX; exact ⟨φ v, hxs.1, hxs.2.1⟩
      · have hq_lt : q < ctx.n₀ := Finset.mem_range.mp (Finset.mem_filter.mp (ctx.hCovers ▸ List.mem_toFinset.mpr hqd)).1
        exact ⟨q, hq_lt, rfl⟩
  ext c
  refine Quotient.inductionOn c fun R => ?_
  change (R.detail ≤ ctx.d ∧ R.HasModelOn G (X.toFinset ∪ U_i.toFinset)) ↔
    (R.detail ≤ ctx.d ∧ R.HasModelOn G (X.toFinset ∪ C_i))
  refine and_congr_right fun hdet => ?_
  -- Build the corresponding `R_H : Row ctx.xSet` via `φ`!
  let R_H : Row ctx.xSet :=
    { n := R.n
      graph := R.graph
      label := fun u => (R.label u).image φ
      label_subset := fun u q hq => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        exact (hφ_spec x (List.mem_toFinset.mp (R.label_subset u hx))).2.2
      label_disjoint := fun u v huv => by
        rw [Finset.disjoint_left]
        intro q hqu hqv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hqu
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hqv
        have hxy : y = x := hφ_inj (R.label_subset v hy) (R.label_subset u hx) hyx
        subst hxy
        exact Finset.disjoint_left.mp (R.label_disjoint u v huv) hx hy }
  have hRH_det : R_H.detail = R.detail := by
    unfold Row.detail; congr 1; ext v; simp [R_H]
  have hRH_equiv : ∀ (S : Finset ℕ), S ⊆ Finset.range ctx.n₀ → ctx.xSet ⊆ S →
      (R.HasModelOn G (S.image fun q => origV.getD q 0) ↔ R_H.HasModelOn ctx.H S) := by
    intro S hS_sub hXS
    constructor
    · rintro ⟨M, hMS⟩
      -- Map each branch `M.branch u ⊆ S.image origV` back into `S` via `origV`⁻¹
      let invS (v : ℕ) : ℕ :=
        if h : ∃ q ∈ S, origV.getD q 0 = v then h.choose else 0
      have hinvS : ∀ v ∈ S.image (fun q => origV.getD q 0),
          invS v ∈ S ∧ invS v < ctx.n₀ ∧ origV.getD (invS v) 0 = v := fun v hv => by
        have hex : ∃ q ∈ S, origV.getD q 0 = v := Finset.mem_image.mp hv
        have hch := hex.choose_spec
        have heq : invS v = hex.choose := by dsimp only [invS]; rw [dite_eq_left hex]
        rw [heq]; exact ⟨hch.1, Finset.mem_range.mp (hS_sub hch.1), hch.2⟩
      refine ⟨{
        branch := fun u => (M.branch u).image invS
        branch_subset := fun u q hq => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
          exact (hinvS v (hMS u hv)).2.1
        branch_connected := fun u => by
          obtain ⟨v₀, hv₀⟩ := M.branch_nonempty u
          refine { nonempty := ⟨⟨invS v₀, Finset.mem_image_of_mem invS hv₀⟩⟩, preconnected := fun a b => ?_ }
          obtain ⟨va, hva, haeq⟩ := Finset.mem_image.mp a.2
          obtain ⟨vb, hvb, hbeq⟩ := Finset.mem_image.mp b.2
          obtain ⟨p⟩ := (M.branch_connected u).preconnected ⟨va, hva⟩ ⟨vb, hvb⟩
          suffices ∀ {x y : (M.branch u : Set ℕ)} (w : (G.adj.induce (M.branch u : Set ℕ)).Walk x y),
              (ctx.H.adj.induce ((M.branch u).image invS : Set ℕ)).Reachable
                ⟨invS x.1, Finset.mem_image_of_mem invS x.2⟩
                ⟨invS y.1, Finset.mem_image_of_mem invS y.2⟩ by
            have hr := this p
            have ha' : (⟨invS va, Finset.mem_image_of_mem invS hva⟩ : _) = a := Subtype.ext haeq
            have hb' : (⟨invS vb, Finset.mem_image_of_mem invS hvb⟩ : _) = b := Subtype.ext hbeq
            rwa [ha', hb'] at hr
          intro x y w
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u₁ u₂ _ h12 _ ih =>
            have h1 := hinvS u₁.1 (hMS u u₁.2)
            have h2 := hinvS u₂.1 (hMS u u₂.2)
            have hadjH : ctx.H.adj.Adj (invS u₁.1) (invS u₂.1) :=
              (hEmb.horig_adj _ h1.2.1 _ h2.2.1).mpr (by rw [h1.2.2, h2.2.2]; exact h12)
            exact (show (ctx.H.adj.induce ((M.branch u).image invS : Set ℕ)).Adj
              ⟨invS u₁.1, Finset.mem_image_of_mem invS u₁.2⟩
              ⟨invS u₂.1, Finset.mem_image_of_mem invS u₂.2⟩ from hadjH).reachable.trans ih
        branch_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]
          intro q hqu hqv
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqu
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hqv
          have h1 := (hinvS a (hMS u ha)).2.2
          have h2 := (hinvS b (hMS v hb)).2.2
          rw [hba] at h2
          exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) ha (h1.symm.trans h2 ▸ hb)
        branch_inter_names := fun u => by
          ext q
          simp only [Finset.mem_inter, Finset.mem_image, R_H]
          constructor
          · rintro ⟨⟨v, hv, rfl⟩, hqX⟩
            have h1 := hinvS v (hMS u hv)
            have hvX : v ∈ X.toFinset := List.mem_toFinset.mpr ((hEmb.horig_X _ h1.2.1).mpr hqX |> (h1.2.2 ▸ ·))
            have hvL : v ∈ R.label u := by rw [← M.branch_inter_names u]; exact Finset.mem_inter.mpr ⟨hv, hvX⟩
            have hxs := hφ_spec v (List.mem_toFinset.mp hvX)
            exact ⟨v, hvL, horig_inj _ hxs.1 _ h1.2.1 (hxs.2.1.trans h1.2.2.symm)⟩
          · rintro ⟨x, hxL, rfl⟩
            have hxX := R.label_subset u hxL
            have hxM : x ∈ M.branch u := (Finset.mem_inter.mp ((M.branch_inter_names u).symm ▸ hxL)).1
            have hxs := hφ_spec x (List.mem_toFinset.mp hxX)
            have h1 := hinvS x (hMS u hxM)
            exact ⟨⟨x, hxM, horig_inj _ h1.2.1 _ hxs.1 (h1.2.2.trans hxs.2.1.symm)⟩, hxs.2.2⟩
        has_join := fun u v huv => by
          obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
          have h1 := hinvS a (hMS u ha)
          have h2 := hinvS b (hMS v hb)
          obtain ⟨_, e, he, hj⟩ := (hEmb.horig_adj _ h1.2.1 _ h2.2.1).mpr (by rw [h1.2.2, h2.2.2]; exact hab)
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
          exact ⟨⟨idx, hidx⟩, invS a, Finset.mem_image_of_mem invS ha, invS b, Finset.mem_image_of_mem invS hb, hj⟩ },
        fun u q hq => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
          exact (hinvS v (hMS u hv)).1⟩
    · rintro ⟨M, hMS⟩
      refine ⟨{
        branch := fun u => (M.branch u).image fun q => origV.getD q 0
        branch_subset := fun u v hv => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
          exact hEmb.horig_lt q (M.branch_subset u q hq)
        branch_connected := fun u => by
          obtain ⟨q₀, hq₀⟩ := M.branch_nonempty u
          refine { nonempty := ⟨⟨origV.getD q₀ 0, Finset.mem_image_of_mem _ hq₀⟩⟩, preconnected := fun a b => ?_ }
          obtain ⟨qa, hqa, haeq⟩ := Finset.mem_image.mp a.2
          obtain ⟨qb, hqb, hbeq⟩ := Finset.mem_image.mp b.2
          obtain ⟨p⟩ := (M.branch_connected u).preconnected ⟨qa, hqa⟩ ⟨qb, hqb⟩
          suffices ∀ {x y : (M.branch u : Set ℕ)} (w : (ctx.H.adj.induce (M.branch u : Set ℕ)).Walk x y),
              (G.adj.induce ((M.branch u).image (fun q => origV.getD q 0) : Set ℕ)).Reachable
                ⟨origV.getD x.1 0, Finset.mem_image_of_mem _ x.2⟩
                ⟨origV.getD y.1 0, Finset.mem_image_of_mem _ y.2⟩ by
            have hr := this p
            have ha' : (⟨origV.getD qa 0, Finset.mem_image_of_mem _ hqa⟩ : _) = a := Subtype.ext haeq
            have hb' : (⟨origV.getD qb 0, Finset.mem_image_of_mem _ hqb⟩ : _) = b := Subtype.ext hbeq
            rwa [ha', hb'] at hr
          intro x y w
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u₁ u₂ _ h12 _ ih =>
            have hadjG := (hEmb.horig_adj u₁.1 (M.branch_subset u u₁.1 u₁.2)
              u₂.1 (M.branch_subset u u₂.1 u₂.2)).mp h12
            exact (show (G.adj.induce ((M.branch u).image (fun q => origV.getD q 0) : Set ℕ)).Adj
              ⟨origV.getD u₁.1 0, Finset.mem_image_of_mem _ u₁.2⟩
              ⟨origV.getD u₂.1 0, Finset.mem_image_of_mem _ u₂.2⟩ from hadjG).reachable.trans ih
        branch_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]
          intro w hwu hwv
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hwu
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hwv
          have hab := horig_inj b (M.branch_subset v b hb) a (M.branch_subset u a ha) hba
          subst hab; exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) ha hb
        branch_inter_names := fun u => by
          ext v
          simp only [Finset.mem_inter, Finset.mem_image]
          constructor
          · rintro ⟨⟨q, hq, rfl⟩, hvX⟩
            have hq_lt := M.branch_subset u q hq
            have hqX := (hEmb.horig_X q hq_lt).mp (List.mem_toFinset.mp hvX)
            have hqL : q ∈ R_H.label u := by rw [← M.branch_inter_names u]; exact Finset.mem_inter.mpr ⟨hq, hqX⟩
            obtain ⟨x, hxL, hφx⟩ := Finset.mem_image.mp hqL
            have hxs := hφ_spec x (List.mem_toFinset.mp (R.label_subset u hxL))
            have hx_eq : origV.getD q 0 = x := by rw [← hφx, hxs.2.1]
            rwa [hx_eq]
          · intro hvL
            have hvX := R.label_subset u hvL
            have hxs := hφ_spec v (List.mem_toFinset.mp hvX)
            have hφL : φ v ∈ R_H.label u := Finset.mem_image_of_mem φ hvL
            have hφM : φ v ∈ M.branch u :=
              (Finset.mem_inter.mp ((M.branch_inter_names u).symm ▸ hφL)).1
            exact ⟨⟨φ v, hφM, hxs.2.1⟩, hvX⟩
        has_join := fun u v huv => by
          obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
          obtain ⟨_, e, he, hj⟩ := (hEmb.horig_adj a (M.branch_subset u a ha) b (M.branch_subset v b hb)).mp hab
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
          exact ⟨⟨idx, hidx⟩, origV.getD a 0, Finset.mem_image_of_mem _ ha,
            origV.getD b 0, Finset.mem_image_of_mem _ hb, hj⟩ },
        fun u v hv => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_image_of_mem _ (hMS u hq)⟩
  rw [← himg_alive, ← himg_all,
      hRH_equiv (folioApexAliveSet alive ctx.n₀) (Finset.filter_subset _ _) hinv.x_sub,
      hRH_equiv (Finset.range ctx.n₀) Finset.Subset.rfl ctx.xSet_sub]
  have hmem_eq : Quotient.mk _ R_H ∈ folioOn ctx.H (folioApexAliveSet alive ctx.n₀) ctx.xSet ctx.d ↔
      Quotient.mk _ R_H ∈ folioOn ctx.H (Finset.range ctx.n₀) ctx.xSet ctx.d := by
    rw [hinv.folio_eq]
  change (R_H.detail ≤ ctx.d ∧ R_H.HasModelOn ctx.H (folioApexAliveSet alive ctx.n₀)) ↔
    (R_H.detail ≤ ctx.d ∧ R_H.HasModelOn ctx.H (Finset.range ctx.n₀)) at hmem_eq
  rw [hRH_det] at hmem_eq
  exact ⟨fun h => (hmem_eq.mp ⟨hdet, h⟩).2, fun h => (hmem_eq.mpr ⟨hdet, h⟩).2⟩

end FolioApexExit

end

end MinorDecomp

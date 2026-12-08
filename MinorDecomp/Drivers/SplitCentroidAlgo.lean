module

public import MinorDecomp.Lean.Centroid
public import MinorDecomp.Torso.Lemma71Procs
public import MinorDecomp.Wram.Module
public import MinorDecomp.Drivers.SplitSmallBag
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time centroid bag extractor for Lemma 5.1 (`SplitCentroidAlgo`)

Reads an encoded tree decomposition `D.encode = encLists D.bags ++ encPairs D.treeEdges` of `J`
and vertex weights `weights` (`weights.sum < 2 ^ w`), finds a weighted centroid node `c < D.k`
using `centroidMod`'s `centroidBagWt`, `centroidBfs`, `centroidSubtreeSums` plus a single-word
half-weight walk (`splitCentroidStep` / `splitCentroidWalk`, testing `total / 2 < sub[v]` so
`weights.sum < 2 ^ w` suffices without needing `2 * weights.sum < 2 ^ w`), and writes the
deduplicated centroid bag `B` into `outBagPtr` with 100% block-preserving scratch memory.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Wram

/-! ## Helpers: `TreeAdj` from `incNbrList` on `D.treeEdges` -/

/-- Tree graph built from `D.k` and `D.treeEdges`. -/
def tdTreeGraph (D : TreeDecomp) : Graph :=
  ⟨D.k, D.treeEdges⟩

theorem tdTreeGraph_isSimple {J : Graph} {D : TreeDecomp} (hTD : D.IsTreeDecomposition J) :
    (tdTreeGraph D).IsSimple :=
  ⟨fun e he => ⟨(hTD.1 e he).1, (hTD.1 e he).2.1⟩, fun e he => (hTD.1 e he).2.2, hTD.2.1⟩

theorem tdTreeGraph_treeAdj {J : Graph} {D : TreeDecomp} (hTD : D.IsTreeDecomposition J) :
    TreeAdj D (incNbrList (tdTreeGraph D)) := by
  have hS := tdTreeGraph_isSimple hTD
  have hV := hS.1
  refine ⟨fun u _ v hv => ?_, fun u v => ?_, fun u _ => ?_⟩
  · rcases mem_incNbrList_iff.mp hv with ⟨e, he, hJ⟩
    have hev : e.1 < D.k ∧ e.2 < D.k := hV e he
    rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩ <;> wr_omega
  · constructor
    · rintro ⟨hne, e, he, hJ⟩
      exact mem_incNbrList_iff.mpr ⟨e, he, hJ⟩
    · intro hv
      rcases mem_incNbrList_iff.mp hv with ⟨e, he, hJ⟩
      have hll := hS.2.1 e he
      have hne : u ≠ v := by
        intro heq; subst heq
        rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hll (h1.trans h2.symm)
        · exact hll (h2.trans h1.symm).symm
      exact ⟨hne, e, he, hJ⟩
  · -- `incNbrList` of a simple graph is `Nodup`!
    have hfilt : incNbrList (tdTreeGraph D) u =
        (tdTreeGraph D).edges.filterMap
          (fun e => if e.1 = u then some e.2 else if e.2 = u then some e.1 else none) := by
      unfold incNbrList incidences dirIncidences
      have hll := hS.2.1
      have hm_eq : (tdTreeGraph D).m = (tdTreeGraph D).edges.length := rfl
      have hgen : ∀ (es : List (ℕ × ℕ)) (off : ℕ), (∀ e ∈ es, e.1 ≠ e.2) →
          ((((List.range es.length).flatMap fun j =>
              let e := es.getD j (0, 0)
              [(e.1, e.2, off + j), (e.2, e.1, off + j)]).filter
            fun t => t.1 = u).map fun t => t.2.1) =
          es.filterMap (fun e => if e.1 = u then some e.2 else if e.2 = u then some e.1 else none) := by
        intro es
        induction es with
        | nil => intro _ _; simp
        | cons e tl ih =>
          intro off hne
          have he : e.1 ≠ e.2 := hne e (List.mem_cons_self ..)
          have htl : ∀ e' ∈ tl, e'.1 ≠ e'.2 := fun e' h => hne e' (List.mem_cons_of_mem _ h)
          rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
            List.filter_append, List.map_append, List.filterMap_cons]
          have htail : (((List.range tl.length).flatMap fun j =>
              let e' := (e :: tl).getD (j + 1) (0, 0)
              [(e'.1, e'.2, off + (j + 1)), (e'.2, e'.1, off + (j + 1))]).filter
            fun t => t.1 = u).map (fun t => t.2.1) =
            tl.filterMap (fun e => if e.1 = u then some e.2 else if e.2 = u then some e.1 else none) := by
            have := ih (off + 1) htl
            simpa only [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1] using this
          rw [htail]
          by_cases h1 : e.1 = u
          · have h2 : e.2 ≠ u := fun h => he (h1.trans h.symm)
            simp [h1, h2]
          · by_cases h2 : e.2 = u
            · simp [h1, h2]
            · simp [h1, h2]
      simpa only [hm_eq, Nat.zero_add, List.map_map, Function.comp_def] using
        hgen (tdTreeGraph D).edges 0 hll
    rw [hfilt]
    suffices ∀ es : List (ℕ × ℕ), (es.map fun e => s(e.1, e.2)).Nodup → (∀ e ∈ es, e.1 ≠ e.2) →
        (es.filterMap fun e => if e.1 = u then some e.2 else if e.2 = u then some e.1 else none).Nodup from
      this (tdTreeGraph D).edges hS.2.2 hS.2.1
    intro es hnd hll
    induction es with
    | nil => simp
    | cons e tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hll_tl : ∀ e' ∈ tl, e'.1 ≠ e'.2 := fun e' he' => hll e' (List.mem_cons_of_mem e he')
      have iht := ih hnd.2 hll_tl
      simp only [List.filterMap_cons]
      by_cases h1 : e.1 = u
      · simp only [h1, ↓reduceIte]
        refine List.nodup_cons.mpr ⟨?_, iht⟩
        intro hmem
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨e', he', hopt⟩
        apply hnd.1
        rw [List.mem_map]
        refine ⟨e', he', ?_⟩
        by_cases h1' : e'.1 = u
        · simp only [h1', ↓reduceIte, Option.some.injEq] at hopt
          rw [h1, h1', hopt]
        · simp only [h1', ↓reduceIte] at hopt
          by_cases h2' : e'.2 = u
          · simp only [h2', ↓reduceIte, Option.some.injEq] at hopt
            rw [h1, h2', hopt, Sym2.eq_swap]
          · simp only [h2', ↓reduceIte] at hopt; cases hopt
      · simp only [h1, ↓reduceIte]
        by_cases h2 : e.2 = u
        · simp only [h2, ↓reduceIte]
          refine List.nodup_cons.mpr ⟨?_, iht⟩
          intro hmem
          rw [List.mem_filterMap] at hmem
          rcases hmem with ⟨e', he', hopt⟩
          apply hnd.1
          rw [List.mem_map]
          refine ⟨e', he', ?_⟩
          by_cases h1' : e'.1 = u
          · simp only [h1', ↓reduceIte, Option.some.injEq] at hopt
            rw [h2, h1', hopt, Sym2.eq_swap]
          · simp only [h1', ↓reduceIte] at hopt
            by_cases h2' : e'.2 = u
            · simp only [h2', ↓reduceIte, Option.some.injEq] at hopt
              rw [h2, h2', hopt]
            · simp only [h2', ↓reduceIte] at hopt; cases hopt
        · simp only [h2, ↓reduceIte]; exact iht

/-! ## Single-word `splitCentroidStep` and `splitCentroidWalk` (requires only `total < 2 ^ w`) -/

/-- Find a non-parent neighbour `v` of `c` with `total / 2 < sub[v]` (equivalently
`total < 2 * sub[v]`), or return `c` if none exists. Only needs `total < 2 ^ w`. -/
wram_def splitCentroidStep (o, b, parPtr, subPtr, total, c) {
  half := total / 2
  lo := mem[o + c]
  hi := mem[o + c + 1]
  pc := mem[parPtr + c]
  nxt := c
  for j in lo .. hi {
    v := mem[b + j]
    if v == pc {
    } else {
      if half < mem[subPtr + v] {
        nxt := v
      }
    }
  }
  return nxt
}

/-- Specification of `splitCentroidStep` (requiring only `total < 2 ^ w`). -/
def splitCentroidStepSpec (w : ℕ) : Spec WalkStepArg where
  pre := fun x args => ⨆ (o : ℕ) (b : ℕ) (parPtr : ℕ) (subPtr : ℕ),
    ⌜args = [o, b, parPtr, subPtr, x.total, x.c] ∧ x.c < x.k ∧
      (∀ u < x.k, ∀ v ∈ x.Tadj u, v < x.k) ∧
      x.par.length = x.k ∧ x.sub.length = x.k ∧
      x.total < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.adj o b x.k x.Tadj * Assn.list parPtr x.par * Assn.list subPtr x.sub
  post := fun x args nxt => ⨆ (o : ℕ) (b : ℕ) (parPtr : ℕ) (subPtr : ℕ),
    ⌜args = [o, b, parPtr, subPtr, x.total, x.c] ∧
      ((nxt = x.c ∧ ∀ v ∈ x.Tadj x.c, v ≠ x.par.getD x.c 0 →
          2 * x.sub.getD v 0 ≤ x.total) ∨
        (nxt ∈ x.Tadj x.c ∧ nxt ≠ x.par.getD x.c 0 ∧
          x.total < 2 * x.sub.getD nxt 0))⌝ *
    Assn.adj o b x.k x.Tadj * Assn.list parPtr x.par * Assn.list subPtr x.sub

theorem splitCentroidStep_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some splitCentroidStep) :
    Meets w p f ((splitCentroidStepSpec w).withCost fun x _ => 50 * (x.Tadj x.c).length + 60) := by
  sep_enter x with hc hTadj hparL hsubL htotFit hw2
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_apply (adj_eq o b x.k x.Tadj).symm
  have hlo := length_offsets x.k x.Tadj
  have hO0 : (offsets x.k x.Tadj)[x.c]'(by wr_omega) = start x.Tadj x.c := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD x.Tadj (by wr_omega)]
  have hO1 : (offsets x.k x.Tadj)[x.c + 1]'(by wr_omega) = start x.Tadj x.c + (x.Tadj x.c).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD x.Tadj (by wr_omega), start_succ]
  have hpc_el : x.par[x.c]'(by wr_omega) = x.par.getD x.c 0 := (List.getD_eq_getElem x.par 0 (by wr_omega)).symm
  sep_step with hhalf; subst hhalf -- half := total / 2
  sep_step with hlo_eq; rw [hO0] at hlo_eq; subst hlo_eq -- lo
  sep_step with hhi_eq; rw [hO1] at hhi_eq; subst hhi_eq -- hi
  sep_step with hpc_eq; rw [hpc_el] at hpc_eq; subst hpc_eq -- pc
  sep_step -- nxt := c
  sep_for (fun j (st : ℕ × ℕ) =>
      ⟨[o, b, parPtr, subPtr, x.total, x.c, x.total / 2, start x.Tadj x.c,
        start x.Tadj x.c + (x.Tadj x.c).length, x.par.getD x.c 0, st.1, j, st.2],
        start x.Tadj x.c ≤ j ∧ j ≤ start x.Tadj x.c + (x.Tadj x.c).length ∧
          ((st.1 = x.c ∧ ∀ m < j - start x.Tadj x.c,
              (x.Tadj x.c).getD m 0 ≠ x.par.getD x.c 0 →
              2 * x.sub.getD ((x.Tadj x.c).getD m 0) 0 ≤ x.total) ∨
            (st.1 ∈ x.Tadj x.c ∧ st.1 ≠ x.par.getD x.c 0 ∧
              x.total < 2 * x.sub.getD st.1 0)),
        40 * (start x.Tadj x.c + (x.Tadj x.c).length - j) + 10,
        [Assn.list o (offsets x.k x.Tadj), Assn.list b (targets x.k x.Tadj),
         Assn.list parPtr x.par, Assn.list subPtr x.sub]⟩) with ⟨nxt, v⟩
  · have hm : j - start x.Tadj x.c < (x.Tadj x.c).length := by wr_omega
    have hlt_t : j < (targets x.k x.Tadj).length := by
      rw [length_targets]
      have := start_mono x.Tadj (Nat.succ_le_of_lt hc); rw [start_succ] at this; wr_omega
    have hv_eq : (targets x.k x.Tadj)[j]'hlt_t = (x.Tadj x.c).getD (j - start x.Tadj x.c) 0 := by
      have hj_eq : j = start x.Tadj x.c + (j - start x.Tadj x.c) := by wr_omega
      rw [← List.getD_eq_getElem _ 0 hlt_t]
      conv_lhs => rw [hj_eq]
      exact targets_getD hc hm
    have hv_mem : (x.Tadj x.c).getD (j - start x.Tadj x.c) 0 ∈ x.Tadj x.c := by
      rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
    have hv_lt : (x.Tadj x.c).getD (j - start x.Tadj x.c) 0 < x.k := hTadj x.c hc _ hv_mem
    have hsub_el : x.sub[(x.Tadj x.c).getD (j - start x.Tadj x.c) 0]'(by wr_omega) =
        x.sub.getD ((x.Tadj x.c).getD (j - start x.Tadj x.c) 0) 0 :=
      (List.getD_eq_getElem x.sub 0 (by wr_omega)).symm
    sep_step with hv_s; rw [hv_eq] at hv_s; subst hv_s
    sep_step -- if v == pc
    · sep_run
      rcases hinv_2 with ⟨rfl, hall⟩ | hhit
      · left; refine ⟨rfl, fun m hm' hne => ?_⟩
        by_cases hmeq : m = j - start x.Tadj x.c
        · subst hmeq; exact absurd hcond hne
        · exact hall m (by wr_omega) hne
      · exact Or.inr hhit
    · sep_step -- if half < mem[subPtr + v]
      · sep_run
        right
        refine ⟨hv_mem, hcond, ?_⟩
        rw [hsub_el] at hcond_1; wr_omega
      · sep_run
        rcases hinv_2 with ⟨rfl, hall⟩ | hhit
        · left; refine ⟨rfl, fun m hm' hne => ?_⟩
          by_cases hmeq : m = j - start x.Tadj x.c
          · subst hmeq; rw [hsub_el] at hcond_1; wr_omega
          · exact hall m (by wr_omega) hne
        · exact Or.inr hhit
  · sep_apply adj_eq o b x.k x.Tadj
    sep_run
    rcases hinv_2 with ⟨rfl, hall⟩ | hhit
    · left; refine ⟨rfl, fun u hu hne => ?_⟩
      rcases List.mem_iff_getElem.mp hu with ⟨m, hm, rfl⟩
      have h1 := hall m (by wr_omega) (by rwa [List.getD_eq_getElem _ _ hm])
      rwa [List.getD_eq_getElem _ _ hm] at h1
    · exact Or.inr hhit
  · left; exact ⟨rfl, fun _ hm => by wr_omega⟩

/-- Walk from root `0` to a weighted centroid using `splitCentroidStep` (requires only `totalWt < 2 ^ w`). -/
wram_def splitCentroidWalk (stepP : ℕ) (o, b, parPtr, subPtr) {
  total := mem[subPtr]
  c := 0
  moved := 1
  while moved {
    nxt := stepP(o, b, parPtr, subPtr, total, c)
    if nxt == c {
      moved := 0
    } else {
      c := nxt
    }
  }
  return c
}

/-- Specification of `splitCentroidWalk` (requiring only `totalWt < 2 ^ w`). -/
def splitCentroidWalkSpec (w : ℕ) : Spec WalkArg where
  pre := fun x args => ⨆ (o : ℕ) (b : ℕ) (parPtr : ℕ) (subPtr : ℕ),
    ⌜args = [o, b, parPtr, subPtr] ∧ x.D.tree.IsTree ∧ TreeAdj x.D x.Tadj ∧
      totalWt x.G x.wt < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.adj o b x.D.k x.Tadj * Assn.list parPtr x.par *
    Assn.list subPtr (subAt x.G x.D x.owner x.wt x.hR 1)
  post := fun x args c => ⨆ (o : ℕ) (b : ℕ) (parPtr : ℕ) (subPtr : ℕ),
    ⌜args = [o, b, parPtr, subPtr] ∧
      ∃ hc : c < x.D.k, x.D.IsCentroid x.G x.owner x.wt ⟨c, hc⟩⌝ *
    Assn.adj o b x.D.k x.Tadj * Assn.list parPtr x.par *
    Assn.list subPtr (subAt x.G x.D x.owner x.wt x.hR 1)

theorem splitCentroidWalk_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hp : p.procs[f]? = some (splitCentroidWalk stepP))
    (hstep : Meets w p stepP ((splitCentroidStepSpec w).withCost fun x _ =>
      50 * (x.Tadj x.c).length + 60)) :
    Meets w p f ((splitCentroidWalkSpec w).withCost fun x _ =>
      55 * start x.Tadj x.D.k + 120 * x.D.k + 180) := by
  sep_enter x with htree hTadj htotFit hw2
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hk_pos : 0 < x.D.k := RootedOrder.k_pos htree
  have hsub_len := length_subAt x.G x.D x.owner x.wt x.hR 1
  have hsub0 : (subAt x.G x.D x.owner x.wt x.hR 1)[0]'(by wr_omega) = totalWt x.G x.wt := by
    have h1 := subAt_one_getElem x.G x.D x.owner x.wt htree x.hR ⟨0, hk_pos⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega), Option.getD_some] at h1
    rw [h1]; simp [subWt]
  sep_step with htot_eq; rw [hsub0] at htot_eq; subst htot_eq
  sep_step -- c := 0
  sep_step -- moved := 1
  have hdeg0 := degTail_zero_le (Tadj := x.Tadj) x.hR
  have hord0 : x.ord.getD 0 0 = 0 := x.hR.ord_zero
  have hTadj_lt := hTadj.1
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
      ⟨[o, b, parPtr, subPtr, totalWt x.G x.wt, st.2.1, st.2.2.1, st.2.2.2],
        st.1 < x.D.k ∧ x.ord.getD st.1 0 = st.2.1 ∧ (st.2.2.1 = 0 ∨ st.2.2.1 = 1) ∧
          (st.2.1 = 0 ∨ ∃ hc : st.2.1 < x.D.k,
            totalWt x.G x.wt < 2 * subWt x.G x.D x.owner x.wt x.hR ⟨st.2.1, hc⟩) ∧
          (st.2.2.1 = 0 → ∀ u ∈ x.Tadj st.2.1, u ≠ x.par.getD st.2.1 0 →
            2 * (subAt x.G x.D x.owner x.wt x.hR 1).getD u 0 ≤ totalWt x.G x.wt),
        55 * st.2.2.1 * degTail x.Tadj x.ord st.1 + 110 * (x.D.k - st.1) + 90 * st.2.2.1 + 15,
        [Assn.adj o b x.D.k x.Tadj, Assn.list parPtr x.par,
         Assn.list subPtr (subAt x.G x.D x.owner x.wt x.hR 1)]⟩)
    (fun st => 2 * (x.D.k - st.1) + st.2.2.1)
    from (0, 0, 1, 0) with ⟨idx, c, moved, nxt⟩
  · have hm1 : moved = 1 := hinv_2.resolve_left hcond
    have hord_len : x.ord.length = x.D.k := x.hR.ord_len
    have hpar_len : x.par.length = x.D.k := x.hR.par_len
    have hc_lt : c < x.D.k := by
      rw [← hinv_1, List.getD_eq_getElem _ _ (by wr_omega)]
      exact x.hR.ord_lt _ (List.getElem_mem _)
    have hdeg_le : (x.Tadj c).length ≤ degTail x.Tadj x.ord idx := by
      rw [← hinv_1]; exact deg_le_degTail x.Tadj (show idx < x.ord.length by wr_omega)
    sep_step from ⟨x.D.k, x.Tadj, x.par, subAt x.G x.D x.owner x.wt x.hR 1,
        totalWt x.G x.wt, c⟩ with hstep_post
    sep_step
    · have hdone : ∀ u ∈ x.Tadj c, u ≠ x.par.getD c 0 →
          2 * (subAt x.G x.D x.owner x.wt x.hR 1).getD u 0 ≤ totalWt x.G x.wt := by
        rcases hstep_post with ⟨_, hno⟩ | ⟨hmem, _, _⟩
        · exact hno
        · exfalso
          exact x.D.tree.loopless.irrefl ⟨c, hc_lt⟩ ((hTadj.2.1 ⟨c, hc_lt⟩ ⟨c, hc_lt⟩).mpr (hcond_1 ▸ hmem))
      sep_step
      sep_exists (idx, c, 0, nxt_1)
      exact fun _ => hdone
    · rcases hstep_post with ⟨heq, _⟩ | ⟨hmem, hne_par, hgt⟩
      · exact absurd heq hcond_1
      · have hv_lt : nxt_1 < x.D.k := hTadj.1 _ hc_lt nxt_1 hmem
        have hcv : x.D.tree.Adj ⟨c, hc_lt⟩ ⟨nxt_1, hv_lt⟩ := (hTadj.2.1 ⟨c, hc_lt⟩ ⟨nxt_1, hv_lt⟩).mpr hmem
        obtain ⟨hv0, hpv⟩ := x.hR.parFin_eq_of_adj_ne htree hcv hne_par
        let idx' := x.ord.idxOf nxt_1
        have hidx'_lt : idx' < x.D.k := x.hR.idxOf_lt ⟨nxt_1, hv_lt⟩
        have hord_idx' : x.ord.getD idx' 0 = nxt_1 := x.hR.getD_idxOf ⟨nxt_1, hv_lt⟩
        have hidx_lt : idx < idx' := by
          have hpar_lt := x.hR.idxOf_par_lt hv0
          change x.ord.idxOf (x.par.getD nxt_1 0) < idx' at hpar_lt
          have hpv' : x.par.getD nxt_1 0 = c := hpv
          rw [hpv', ← hinv_1, x.hR.idxOf_getD hinv] at hpar_lt
          exact hpar_lt
        have htail : (x.Tadj c).length + degTail x.Tadj x.ord idx' ≤ degTail x.Tadj x.ord idx := by
          rw [← hinv_1]; exact degTail_step_le x.Tadj hidx_lt (by wr_omega : idx' < x.ord.length)
        have hsub_v : (subAt x.G x.D x.owner x.wt x.hR 1).getD nxt_1 0 =
            subWt x.G x.D x.owner x.wt x.hR ⟨nxt_1, hv_lt⟩ :=
          subAt_one_getElem x.G x.D x.owner x.wt htree x.hR ⟨nxt_1, hv_lt⟩
        sep_step
        sep_exists (idx', nxt_1, 1, nxt_1)
        exact Or.inr ⟨hv_lt, hsub_v ▸ hgt⟩
  · have hord_len : x.ord.length = x.D.k := x.hR.ord_len
    have hc_lt : c < x.D.k := by
      rw [← hinv_1, List.getD_eq_getElem _ _ (by wr_omega)]
      exact x.hR.ord_lt _ (List.getElem_mem _)
    have hcent : x.D.IsCentroid x.G x.owner x.wt ⟨c, hc_lt⟩ := by
      refine isCentroid_of_heavy_par_and_no_heavy_child htree x.hR ?_ ?_
      · rcases hinv_3 with h0 | ⟨_, hgt⟩
        · exact Or.inl h0
        · exact Or.inr hgt
      · intro v hcv hne
        have hmem := (hTadj.2.1 ⟨c, hc_lt⟩ v).mp hcv
        have hle := hinv_4 (by wr_omega) v.1 hmem hne
        rwa [subAt_one_getElem x.G x.D x.owner x.wt htree x.hR v] at hle
    sep_run
    exact ⟨hc_lt, hcent⟩

/-! ## Scanning encoded bags of `D.encode` to build `own` and `bagPtrs` -/

/-- Scan one encoded bag `encList bag` at `cur`, setting `ownPtr[v] := t` for every `v ∈ bag`,
and return `cur + 1 + bag.length`. -/
wram_def splitScanOneBag (cur, t, ownPtr) {
  bLen := mem[cur]
  i := 0
  while i < bLen {
    v := mem[cur + 1 + i]
    mem[ownPtr + v] := t
    i := i + 1
    v := 0
  }
  return cur + 1 + bLen
}

/-- Specification of `splitScanOneBag`. -/
def splitScanOneBagSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ) where
  pre := fun (bag, t, own) args => ⨆ (cur : ℕ) (ownPtr : ℕ),
    ⌜args = [cur, t, ownPtr] ∧ (∀ v ∈ bag, v < own.length) ∧
      cur + 1 + bag.length < 2 ^ w ∧ t < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list cur (encList bag) * Assn.list ownPtr own
  post := fun (bag, t, own) args nxt => ⨆ (cur : ℕ) (ownPtr : ℕ) (own' : List ℕ),
    ⌜args = [cur, t, ownPtr] ∧ nxt = cur + 1 + bag.length ∧
      own'.length = own.length ∧
      (∀ v < own.length,
        (v ∈ bag → own'.getD v 0 = t) ∧ (v ∉ bag → own'.getD v 0 = own.getD v 0))⌝ *
    Assn.list cur (encList bag) * Assn.list ownPtr own'

private lemma getD_lt_sc {α : Type*} [Inhabited α] {l : List α} {i : ℕ} (hi : i < l.length) :
    l.getD i default = l[i]'hi :=
  List.getD_eq_getElem l default hi

theorem splitScanOneBag_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some splitScanOneBag) :
    Meets w p f ((splitScanOneBagSpec w).withCost fun x _ => 55 * x.1.length + 35) := by
  sep_enter ⟨bag, t, own⟩ with hbagLt hcurFit htFit hw1
  have henc : Assn.list cur (encList bag) = (cur ↦ bag.length) * Assn.list (cur + 1) bag := by
    simp [encList, Assn.list_cons]
  sep_apply henc
  sep_step
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ =>
      ⟨[cur, t, ownPtr, bag.length, st.1, 0],
        st.1 ≤ bag.length ∧ st.2.length = own.length ∧
          (∀ v < own.length,
            (v ∈ bag.take st.1 → st.2.getD v 0 = t) ∧
            (v ∉ bag.take st.1 → st.2.getD v 0 = own.getD v 0)),
        45 * (bag.length - st.1) + 15,
        [(cur ↦ bag.length), Assn.list (cur + 1) bag, Assn.list ownPtr st.2]⟩)
    (fun st => bag.length - st.1) from (0, own) with ⟨i, curOwn⟩
  · have hi : i < bag.length := hcond
    have hv_lt : bag[i]'hi < own.length := hbagLt _ (List.getElem_mem hi)
    sep_step
    sep_step -- mem[ownPtr + v] := t
    sep_step -- i := i + 1
    sep_step -- v := 0 (auto-closes `SE.loopPost`)
    intro v hv
    have htk : bag.take (i + 1) = bag.take i ++ [bag[i]'hi] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    by_cases hveq : v = bag[i]'hi
    · subst hveq
      rw [sh_getD_set (by wr_omega)]
      simp only [↓reduceIte]
      exact ⟨fun _ => trivial, fun hnot =>
        absurd (htk ▸ List.mem_append_right _ (List.mem_singleton_self _)) hnot⟩
    · rw [sh_getD_set (by wr_omega)]
      simp only [hveq, ↓reduceIte, htk]
      refine ⟨fun hmem => (hinv_2 v hv).1 ?_, fun hnot => (hinv_2 v hv).2 fun h => hnot (List.mem_append_left _ h)⟩
      rcases List.mem_append.mp hmem with h1 | h2
      · exact h1
      · simp at h2; exact absurd h2 hveq
  · have hi : i = bag.length := by wr_omega
    subst hi
    rw [List.take_length] at hinv_2
    sep_apply henc.symm
    sep_run

/-- Scan all `k = D.k` bags of `D.encode` starting at `dPtr + 1`, recording each bag's start
address in `bagPtrs[t]` and assigning `own[v] := t` for each `v ∈ D.bags[t]`. Returns the start
address of `encPairs D.treeEdges`. -/
wram_def splitScanAllBags (scanOneP : ℕ) (dPtr, k, ownPtr, bagPtrs) {
  cur := dPtr + 1
  t := 0
  while t < k {
    mem[bagPtrs + t] := cur
    cur := scanOneP(cur, t, ownPtr)
    t := t + 1
  }
  return cur
}

/-- Specification of `splitScanAllBags`. -/
def splitScanAllBagsSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ) where
  pre := fun (bags, own) args => ⨆ (dPtr : ℕ) (ownPtr : ℕ) (bpPtr : ℕ),
    ⌜args = [dPtr, bags.length, ownPtr, bpPtr] ∧
      (∀ b ∈ bags, ∀ v ∈ b, v < own.length) ∧
      dPtr + (encLists bags).length < 2 ^ w ∧
      bpPtr + bags.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list dPtr (encLists bags) * Assn.list ownPtr own * Assn.block bpPtr bags.length
  post := fun (bags, own) args endPtr => ⨆ (dPtr : ℕ) (ownPtr : ℕ) (bpPtr : ℕ)
      (own' : List ℕ) (bagPtrs : List ℕ),
    ⌜args = [dPtr, bags.length, ownPtr, bpPtr] ∧
      endPtr = dPtr + (encLists bags).length ∧
      own'.length = own.length ∧ bagPtrs.length = bags.length ∧
      (∀ t (_ht : t < bags.length),
        bagPtrs.getD t 0 = dPtr + 1 + ((bags.take t).flatMap encList).length) ∧
      (∀ v < own.length,
        (∃ t < bags.length, v ∈ bags.getD t []) →
        own'.getD v 0 < bags.length ∧ v ∈ bags.getD (own'.getD v 0) [])⌝ *
    Assn.list dPtr (encLists bags) * Assn.list ownPtr own' * Assn.list bpPtr bagPtrs

private lemma list_split_bags (p : ℕ) (bs : List (List ℕ)) {t : ℕ} (ht : t < bs.length) :
    Assn.list p (bs.flatMap encList) =
      Assn.list p ((bs.take t).flatMap encList) *
      Assn.list (p + ((bs.take t).flatMap encList).length) (encList (bs[t]'ht)) *
      Assn.list (p + ((bs.take t).flatMap encList).length + (encList (bs[t]'ht)).length)
        ((bs.drop (t + 1)).flatMap encList) := by
  have hcat : bs = bs.take t ++ [bs[t]'ht] ++ bs.drop (t + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons ht, List.take_append_drop]
  conv_lhs => rw [hcat, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  simp only [Assn.list_append, List.length_append, ← Nat.add_assoc]

theorem splitScanAllBags_meets {w : ℕ} {p : Program} {f scanOneP : ℕ}
    (hp : p.procs[f]? = some (splitScanAllBags scanOneP))
    (hscan : Meets w p scanOneP ((splitScanOneBagSpec w).withCost fun x _ => 55 * x.1.length + 35)) :
    Meets w p f ((splitScanAllBagsSpec w).withCost fun x _ => 100 * (encLists x.1).length + 50) := by
  sep_enter ⟨bags, own⟩ with hlt hdFit hbpFit hw1
  sep_apply sh_list_of_block bpPtr bags.length
  have hbufL : l.length = bags.length := by assumption
  -- Unpack `Assn.block bpPtr bags.length` via `sep_apply`
  have henc_split : Assn.list dPtr (encLists bags) =
      (dPtr ↦ bags.length) * Assn.list (dPtr + 1) (bags.flatMap encList) := by
    simp [encLists, Assn.list_cons]
  have hd1 : dPtr + 1 < 2 ^ w := by simp [encLists] at hdFit; wr_omega
  sep_apply henc_split
  sep_step
  sep_step -- t := 0
  sep_while (fun st : ℕ × List ℕ × List ℕ =>
      ⟨[dPtr, bags.length, ownPtr, bpPtr,
        dPtr + 1 + ((bags.take st.1).flatMap encList).length, st.1],
        st.1 ≤ bags.length ∧ st.2.1.length = own.length ∧ st.2.2.length = bags.length ∧
          (∀ j < st.1, st.2.2.getD j 0 = dPtr + 1 + ((bags.take j).flatMap encList).length) ∧
          (∀ v < own.length, (∃ j < st.1, v ∈ bags.getD j []) →
            st.2.1.getD v 0 < st.1 ∧ v ∈ bags.getD (st.2.1.getD v 0) []),
        95 * ((bags.drop st.1).flatMap encList).length + 15,
        [(dPtr ↦ bags.length), Assn.list (dPtr + 1) (bags.flatMap encList),
         Assn.list ownPtr st.2.1, Assn.list bpPtr st.2.2]⟩)
    (fun st => bags.length - st.1) from (0, own, l) with ⟨t, curOwn, curBP⟩
  · have ht : t < bags.length := hcond
    sep_apply list_split_bags (dPtr + 1) bags ht
    have hrem_split : (bags.drop t).flatMap encList =
        encList (bags[t]'ht) ++ (bags.drop (t + 1)).flatMap encList := by
      rw [List.drop_eq_getElem_cons ht, List.flatMap_cons]
    have hrem_len : ((bags.drop t).flatMap encList).length =
        1 + (bags[t]'ht).length + ((bags.drop (t + 1)).flatMap encList).length := by
      rw [hrem_split, List.length_append]; simp [encList]; wr_omega
    have htake_succ : ((bags.take (t + 1)).flatMap encList).length =
        ((bags.take t).flatMap encList).length + (1 + (bags[t]'ht).length) := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.flatMap_append,
        List.flatMap_singleton, List.length_append]; simp [encList]; wr_omega
    have htot_len : (encLists bags).length =
        1 + ((bags.take t).flatMap encList).length + (1 + (bags[t]'ht).length) +
        ((bags.drop (t + 1)).flatMap encList).length := by
      have h1 := List.take_append_drop t bags
      have h2 : bags.flatMap encList = (bags.take t).flatMap encList ++ (bags.drop t).flatMap encList := by
        conv_lhs => rw [← h1, List.flatMap_append]
      simp only [encLists, List.length_cons, h2, List.length_append, hrem_len]; wr_omega
    have hbagt_lt : ∀ v ∈ bags[t]'ht, v < curOwn.length := fun v hv => by
      rw [hinv_1]; exact hlt _ (List.getElem_mem ht) v hv
    sep_step -- mem[bpPtr + t] := cur
    sep_step from (bags[t]'ht, t, curOwn) with hown'L hown'Spec hnxt_eq
    subst hnxt_eq
    sep_apply (list_split_bags (dPtr + 1) bags ht).symm
    have hcur_next : dPtr + 1 + ((bags.take t).flatMap encList).length + 1 + (bags[t]'ht).length =
        dPtr + 1 + ((bags.take (t + 1)).flatMap encList).length := by wr_omega
    rw [hcur_next]
    sep_step -- t := t + 1 (auto-closes `SE.loopPost`)
    · intro j hj
      rw [sh_getD_set (by wr_omega)]
      by_cases hjeq : j = t
      · subst hjeq; simp only [↓reduceIte]
      · simp only [hjeq, ↓reduceIte]; exact hinv_3 j (by wr_omega)
    · intro v hv ⟨j, hj, hvj⟩
      by_cases hvbt : v ∈ bags[t]'ht
      · have heq := (hown'Spec v (by wr_omega)).1 hvbt
        rw [heq]
        refine ⟨by wr_omega, ?_⟩
        rwa [List.getD_eq_getElem _ _ ht]
      · have heq := (hown'Spec v (by wr_omega)).2 hvbt
        rw [heq]
        have hjlt : j < t := by
          by_contra hge
          have hjeq : j = t := by wr_omega
          subst hjeq; rw [List.getD_eq_getElem _ _ ht] at hvj; exact hvbt hvj
        obtain ⟨h1, h2⟩ := hinv_4 v hv ⟨j, hjlt, hvj⟩
        exact ⟨by wr_omega, h2⟩
  · have ht : t = bags.length := by wr_omega
    subst ht
    rw [List.take_length] at *
    have hend_eq : dPtr + 1 + (bags.flatMap encList).length = dPtr + (encLists bags).length := by
      simp [encLists]; wr_omega
    rw [hend_eq]
    sep_apply henc_split.symm
    sep_run
  · have hlen0 : (encLists bags).length = 1 + (bags.flatMap encList).length := by simp [encLists]; wr_omega
    rw [List.drop_zero]
    wr_omega

/-! ## Top-level `splitFindCentroid`: from `D.encode` to deduplicated centroid bag `B` -/

/-- Scratch space (in words) for `splitFindCentroid` on `n = J.n` and `dLen = D.encode.length`. -/
def splitCentroidSpace (n dLen : ℕ) : ℕ :=
  n + dLen + dLen + (dLen + 1 + 4 * dLen) + 3 * dLen + n

/-- Given `D.encode` of length `dLen` at `dPtr`, `J.n = n`, and vertex weights at `wtPtr`
(`weights.sum < 2 ^ w`), find a weighted centroid node `c < D.k` and write its deduplicated bag
`B` into `outBagPtr` (block of `n` words), returning `B.length`. Leaves all scratch memory as a
single `Assn.block h (splitCentroidSpace n dLen)`. -/
wram_def splitFindCentroid (scanAllP copyP incP fillP bagWtP bfsP sumsP walkP appendUnseenP : ℕ)
    (n, dPtr, dLen, wtPtr, outBagPtr, h) {
  k := mem[dPtr]
  ownPtr := h
  bagPtrs := ownPtr + n
  tGraph := bagPtrs + dLen
  incWork := tGraph + dLen
  centWork := incWork + dLen + 1 + dLen + dLen + dLen + dLen
  seenPtr := centWork + dLen + dLen + dLen
  edgesPtr := scanAllP(dPtr, k, ownPtr, bagPtrs)
  mT := mem[edgesPtr]
  mem[tGraph] := k
  tmp := copyP(edgesPtr, tGraph + 1, 1 + mT + mT)
  h1 := incP(tGraph, incWork)
  oT := incWork
  bT := incWork + k + 1
  tmp := fillP(centWork, k, 0)
  tmp := bagWtP(ownPtr, wtPtr, n, centWork)
  tmp := bfsP(oT, bT, k, centWork + k, centWork + k + k)
  tmp := sumsP(centWork + k + k, centWork + k, centWork, k)
  c := walkP(oT, bT, centWork + k, centWork)
  bPtr := mem[bagPtrs + c]
  bLen := mem[bPtr]
  tmp := fillP(seenPtr, n, 0)
  bCnt := appendUnseenP(bPtr + 1, bLen, seenPtr, outBagPtr, 0)
  return bCnt
}

/-- Input bundle for `splitFindCentroid`. -/
structure SplitCentroidInput where
  J : Graph
  D : TreeDecomp
  weights : List ℕ
  r : ℕ

/-- Specification of `splitFindCentroid`. -/
def splitFindCentroidSpec (w : ℕ) : Spec SplitCentroidInput where
  pre := fun s args => ⨆ (dPtr : ℕ) (wtPtr : ℕ) (outBagPtr : ℕ) (h : ℕ),
    let sp := splitCentroidSpace s.J.n s.D.encode.length
    ⌜args = [s.J.n, dPtr, s.D.encode.length, wtPtr, outBagPtr, h] ∧
      s.J.IsValid ∧ s.D.IsTreeDecomposition s.J ∧
      s.weights.length = s.J.n ∧ s.weights.sum < 2 ^ w ∧
      dPtr + s.D.encode.length < 2 ^ w ∧
      wtPtr + s.J.n < 2 ^ w ∧
      outBagPtr + s.J.n < 2 ^ w ∧
      h + sp + s.r < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list dPtr s.D.encode *
    Assn.list wtPtr s.weights *
    Assn.block outBagPtr s.J.n *
    Assn.tank h (sp + s.r)
  post := fun s args bCnt => ⨆ (dPtr : ℕ) (wtPtr : ℕ) (outBagPtr : ℕ) (h : ℕ)
      (owner : ℕ → Fin s.D.k) (t₀ : Fin s.D.k) (B : List ℕ),
    let sp := splitCentroidSpace s.J.n s.D.encode.length
    ⌜args = [s.J.n, dPtr, s.D.encode.length, wtPtr, outBagPtr, h] ∧
      bCnt = B.length ∧ B.length ≤ s.J.n ∧ B.Nodup ∧
      B.toFinset = s.D.bag t₀ ∧
      s.D.IsWeightOwner s.J owner ∧
      s.D.IsCentroid s.J owner (fun u => s.weights.getD u 0) t₀⌝ *
    Assn.list dPtr s.D.encode *
    Assn.list wtPtr s.weights *
    Assn.list outBagPtr B *
    Assn.block (outBagPtr + B.length) (s.J.n - B.length) *
    Assn.block h sp * Assn.tank (h + sp) s.r

private lemma sc_block_split (a k m : ℕ) :
    Assn.block a (k + m) = Assn.block a k * Assn.block (a + k) m :=
  Assn.block_add a k m

private lemma sc_block_add_eq {a b k m : ℕ} (h : b = a + k) :
    Assn.block a k * Assn.block b m = Assn.block a (k + m) := by
  subst h; exact (Assn.block_add a k m).symm

private lemma sc_incAssn_le_block (a : ℕ) {G : Graph} (hG : G.IsValid) :
    incAssn a (a + G.n + 1) (a + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block a (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  rw [Wram.incAssn_eq, ← adj_eq]
  have h1 : Assn.list a (offsets G.n (incNbrList G)) ≤ Assn.block a (G.n + 1) :=
    Assn.list_le_block (length_offsets G.n (incNbrList G))
  have h2 : Assn.list (a + G.n + 1) (targets G.n (incNbrList G)) ≤ Assn.block (a + (G.n + 1)) (G.m + G.m) := by
    rw [show a + (G.n + 1) = a + G.n + 1 by wr_omega]
    exact Assn.list_le_block (by rw [length_targets, Wram.start_incNbrList_eq hG])
  have h3 : Assn.list (a + G.n + 1 + (G.m + G.m)) (targets G.n (incEidList G)) ≤
      Assn.block (a + (G.n + 1 + (G.m + G.m))) (G.m + G.m) := by
    rw [show a + (G.n + 1 + (G.m + G.m)) = a + G.n + 1 + (G.m + G.m) by wr_omega]
    exact Assn.list_le_block (Wram.length_targets_incEidList hG)
  have h12 := le_trans (Assn.mul_le_mul_of_le h1 h2) (le_of_eq (sc_block_add_eq rfl))
  exact le_trans (Assn.mul_le_mul_of_le h12 h3) (le_of_eq (sc_block_add_eq rfl))

private lemma sum_range_getD_sc (weights : List ℕ) :
    totalWt ⟨weights.length, []⟩ (fun u => weights.getD u 0) = weights.sum := by
  unfold totalWt
  dsimp only
  induction weights with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    simpa using ih

set_option maxHeartbeats 1600000 in
theorem splitFindCentroid_meets {w : ℕ} {p : Program}
    {f scanAllP copyP incP fillP bagWtP bfsP sumsP walkP appendUnseenP Kinc : ℕ}
    (hp : p.procs[f]? = some (splitFindCentroid scanAllP copyP incP fillP bagWtP bfsP sumsP walkP appendUnseenP))
    (hscan : Meets w p scanAllP ((splitScanAllBagsSpec w).withCost fun x _ => 100 * (encLists x.1).length + 50))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun x _ => Kinc * (x.1.size + 1)))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hbag : Meets w p bagWtP ((centroidBagWtSpec w).withCost fun x _ => 35 * x.G.n + 15))
    (hbfs : Meets w p bfsP ((centroidBfsSpec w).withCost fun x _ =>
      centroidBfsCost x.1.k (start x.2 x.1.k)))
    (hsums : Meets w p sumsP ((centroidSubtreeSumsSpec w).withCost fun x _ => 45 * x.D.k + 20))
    (hwalk : Meets w p walkP ((splitCentroidWalkSpec w).withCost fun x _ =>
      55 * start x.Tadj x.D.k + 120 * x.D.k + 180))
    (happ : Meets w p appendUnseenP ((l71AppendUnseenSpec w).withCost fun s _ => 70 * s.src.length + 30)) :
    Meets w p f ((splitFindCentroidSpec w).withCost fun s _ =>
      (Kinc + 1000) * (s.J.n + s.D.encode.length + 1)) := by
  sep_enter s with hJ hTD hwtL hwtSum hdFit hwtFit houtFit hspFit hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set n := s.J.n
  wr_set k := s.D.k
  wr_set mT := s.D.treeEdges.length
  have hbags_len : s.D.bags.length = k := rfl
  have hTG_n : (tdTreeGraph s.D).n = k := rfl
  have hTG_m : (tdTreeGraph s.D).m = mT := rfl
  wr_set dLen := s.D.encode.length
  wr_set sp := splitCentroidSpace n dLen
  have hdLen_eq : dLen = (encLists s.D.bags).length + (1 + 2 * mT) := by
    simp [dLen, TreeDecomp.encode, encPairs_length, mT]
  have hk_le : k ≤ (encLists s.D.bags).length := by
    have : ∀ bs : List (List ℕ), bs.length ≤ (encLists bs).length := fun bs => by
      simp only [encLists, List.length_cons]
      induction bs with
      | nil => simp
      | cons b tl ih => simp [encList]; wr_omega
    exact this s.D.bags
  have hTG_val : (tdTreeGraph s.D).IsValid := (tdTreeGraph_isSimple hTD).1
  have hTadj : TreeAdj s.D (incNbrList (tdTreeGraph s.D)) := tdTreeGraph_treeAdj hTD
  have htree : s.D.tree.IsTree := hTD.2.2.1
  have hk_pos : 0 < k := by
    have := Fintype.card_pos_iff.mpr htree.connected.nonempty
    simpa [k] using this
  have hstart_le : start (incNbrList (tdTreeGraph s.D)) k ≤ 2 * k := hTadj.start_le htree
  have hstart_eq : start (incNbrList (tdTreeGraph s.D)) k = mT + mT :=
    Wram.start_incNbrList_eq hTG_val
  have hTG_enc_len : (tdTreeGraph s.D).encode.length = 2 + 2 * mT := graph_encode_length _
  have h2mT_le : 2 + 2 * mT ≤ dLen := by wr_omega
  -- Slice `Assn.tank h (sp + s.r)` into scratch regions
  wr_set spHead := n + dLen + dLen
  wr_set spIncCap := dLen + 1 + 4 * dLen
  wr_set spTail := 3 * dLen + n
  have hsp_eq : sp + s.r = spHead + (spIncCap + (spTail + s.r)) := by
    unfold sp splitCentroidSpace; dsimp [spHead, spIncCap, spTail]; wr_omega
  rw [hsp_eq]
  sep_apply Assn.tank_take h spHead (spIncCap + (spTail + s.r))
  sep_apply Assn.list_le_block (a := h) (List.length_replicate (n := spHead) (a := 0))
  have hh_sum : spHead = n + (dLen + dLen) := by dsimp [spHead]; wr_omega
  rw [hh_sum, sc_block_split, sc_block_split]
  -- Split `D.encode` into `encLists D.bags` and `encPairs D.treeEdges`
  have hD_split : Assn.list dPtr s.D.encode =
      Assn.list dPtr (encLists s.D.bags) *
      Assn.list (dPtr + (encLists s.D.bags).length) (encPairs s.D.treeEdges) := by
    simp [TreeDecomp.encode, Assn.list_append]
  sep_apply hD_split
  have hD_hdr : Assn.list dPtr (encLists s.D.bags) =
      (dPtr ↦ k) * Assn.list (dPtr + 1) (s.D.bags.flatMap encList) := by
    simp [encLists, Assn.list_cons, k, TreeDecomp.k]
  sep_apply hD_hdr
  sep_step
  sep_apply hD_hdr.symm
  -- Pointer setup
  sep_step -- ownPtr := h
  sep_step -- bagPtrs
  sep_step; try subst htGraph -- tGraph
  sep_step; try subst hincWork -- incWork
  sep_step; try subst hcentWork -- centWork
  sep_step; try subst hseenPtr -- seenPtr
  have hinc_a : h + n + dLen + dLen = h + spHead := by dsimp [spHead]; wr_omega
  have hcw_a : h + spHead + dLen + 1 + dLen + dLen + dLen + dLen = h + spHead + spIncCap := by
    dsimp [spIncCap]; wr_omega
  rw [hinc_a, hcw_a]
  -- Step 1: `splitScanAllBags`
  sep_apply sh_list_of_block h n
  have hown0L : l.length = n := by assumption
  -- Unpack `own` block and split `bagPtrs` to `k` + `dLen - k`
  sep_apply (show Assn.block (h + n) dLen =
      Assn.block (h + n) s.D.bags.length * Assn.block (h + n + k) (dLen - k) by
    change Assn.block (h + n) dLen = Assn.block (h + n) k * Assn.block (h + n + k) (dLen - k)
    rw [← sc_block_split]; congr 1; wr_omega)
  have hbags_lt : ∀ b ∈ s.D.bags, ∀ v ∈ b, v < l.length := fun b hb v hv => by
    rw [hown0L]
    rcases List.mem_iff_getElem.mp hb with ⟨t, ht, rfl⟩
    exact hTD.2.2.2.2.1 ⟨t, ht⟩ v (by rw [TreeDecomp.bag, List.getD_eq_getElem _ _ ht]; exact List.mem_toFinset.mpr hv)
  sep_step from (s.D.bags, l) with _ hownL hbpL hbpEq hownSpec
  subst hedgesPtr
  -- Step 2: Build `tdTreeGraph s.D` at `tGraph` and run `incBuild`
  have hep_hdr : Assn.list (dPtr + (encLists s.D.bags).length) (encPairs s.D.treeEdges) =
      (dPtr + (encLists s.D.bags).length ↦ mT) *
      Assn.list (dPtr + (encLists s.D.bags).length + 1) (edgeCells s.D.treeEdges) := by
    simp [encPairs, edgeCells, Assn.list_cons, mT]
  sep_apply hep_hdr
  sep_step
  sep_apply hep_hdr.symm
  sep_apply (show Assn.block (h + n + dLen) dLen =
      Assn.block (h + n + dLen) 1 *
      Assn.block (h + n + dLen + 1) (1 + 2 * mT) *
      Assn.block (h + n + dLen + 1 + (1 + 2 * mT)) (dLen - (2 + 2 * mT)) by
    rw [sc_block_add_eq rfl, sc_block_add_eq (by wr_omega)]; congr 1; wr_omega)
  sep_apply sh_list_of_block (h + n + dLen) 1
  rcases List.length_eq_one_iff.mp (by assumption : l_1.length = 1) with ⟨z_tg, rfl⟩
  sep_apply Assn.list_singleton (h + n + dLen) z_tg
  sep_step -- mem[tGraph] := k
  sep_apply sh_list_of_block (h + n + dLen + 1) (1 + 2 * mT)
  have hcpL : l_1.length = (encPairs s.D.treeEdges).length := by
    have : l_1.length = 1 + 2 * mT := by assumption
    rw [encPairs_length]; dsimp [mT] at *; wr_omega
  have h12mT : 1 + mT + mT = (encPairs s.D.treeEdges).length := by
    rw [encPairs_length]; dsimp [mT]; wr_omega
  sep_step from (encPairs s.D.treeEdges, l_1) -- copyP
  have hTG_enc_eq : (h + n + dLen ↦ k) *
      Assn.list (h + n + dLen + 1) (encPairs s.D.treeEdges) =
      Assn.list (h + n + dLen) (tdTreeGraph s.D).encode := by
    simp [tdTreeGraph, Graph.encode, Assn.list_cons, k]
  sep_apply hTG_enc_eq
  wr_set spIncAct := k + 1 + (mT + mT) + (mT + mT)
  have hspInc_le : spIncAct ≤ spIncCap := by dsimp [spIncAct, spIncCap]; wr_omega
  sep_apply (show Assn.tank (h + (n + (dLen + dLen))) (spIncCap + (spTail + s.r)) =
      Assn.tank (h + spHead)
        (((tdTreeGraph s.D).n + 1 + ((tdTreeGraph s.D).m + (tdTreeGraph s.D).m) +
          ((tdTreeGraph s.D).m + (tdTreeGraph s.D).m)) + ((spIncCap - spIncAct) + (spTail + s.r))) by
    rw [show h + (n + (dLen + dLen)) = h + spHead by dsimp [spHead]; wr_omega]; congr 1
    change spIncCap + (spTail + s.r) = spIncAct + (spIncCap - spIncAct + (spTail + s.r)); wr_omega)
  sep_step from (tdTreeGraph s.D, (spIncCap - spIncAct) + (spTail + s.r)) with hh1_eq
  subst hh1_eq
  sep_step -- oT := incWork
  sep_step; try subst hbT -- bT := incWork + k + 1
  -- Step 3: Split `spTail` into `k, k, k, 3*dLen - 3*k, n` as `List.replicate _ 0`, then run
  -- `fill`, `bagWt`, `bfs`, `sums`, `walk`, and deduplicate the centroid bag!
  sep_apply (show Assn.tank (h + spHead + ((tdTreeGraph s.D).n + 1 + ((tdTreeGraph s.D).m + (tdTreeGraph s.D).m) +
      ((tdTreeGraph s.D).m + (tdTreeGraph s.D).m))) ((spIncCap - spIncAct) + (spTail + s.r)) =
      Assn.tank (h + spHead + spIncAct) ((spIncCap - spIncAct) + (spTail + s.r)) by
    dsimp [spIncAct, tdTreeGraph, Graph.m, k, mT])
  sep_apply Assn.tank_take (h + spHead + spIncAct) (spIncCap - spIncAct) (spTail + s.r)
  sep_apply Assn.list_le_block (a := h + spHead + spIncAct)
    (List.length_replicate (n := spIncCap - spIncAct) (a := 0))
  rw [show h + spHead + spIncAct + (spIncCap - spIncAct) = h + spHead + spIncCap by wr_omega]
  sep_apply Assn.tank_take (h + spHead + spIncCap) spTail s.r
  have htail_sum : spTail = k + (k + (k + ((3 * dLen - 3 * k) + n))) := by
    dsimp [spTail]; wr_omega
  have hrep_sp : ∀ (a x y : ℕ), Assn.list a (List.replicate (x + y) 0) =
      Assn.list a (List.replicate x 0) * Assn.list (a + x) (List.replicate y 0) := fun a x y => by
    rw [List.replicate_add, Assn.list_append, List.length_replicate]
  rw [htail_sum]
  sep_apply hrep_sp (h + spHead + spIncCap) k _
  sep_apply hrep_sp (h + spHead + spIncCap + k) k _
  sep_apply hrep_sp (h + spHead + spIncCap + k + k) k _
  sep_apply hrep_sp (h + spHead + spIncCap + k + k + k) (3 * dLen - 3 * k) n
  sep_apply Assn.list_le_block (a := h + spHead + spIncCap + k + k + k)
    (List.length_replicate (n := 3 * dLen - 3 * k) (a := 0))
  -- Extract `owner : ℕ → Fin s.D.k` from `own'`!
  let owner : ℕ → Fin s.D.k := fun v =>
    if hv : v < n then
      ⟨own'.getD v 0, (hownSpec v (hown0L.symm ▸ hv) (by
        obtain ⟨t, ht⟩ := hTD.2.2.2.2.2.1 v hv
        exact ⟨t.1, t.2, List.mem_toFinset.mp ht⟩)).1⟩
    else ⟨0, hk_pos⟩
  have hown_valid : s.D.IsWeightOwner s.J owner := fun v hv => by
    have hv' : v < n := Finset.mem_range.mp hv
    simp only [owner, hv', ↓reduceDIte, TreeDecomp.bag, List.mem_toFinset]
    exact (hownSpec v (hown0L.symm ▸ hv') (by
      obtain ⟨t, ht⟩ := hTD.2.2.2.2.2.1 v hv'
      exact ⟨t.1, t.2, List.mem_toFinset.mp ht⟩)).2
  have htot_eq : totalWt s.J (fun u => s.weights.getD u 0) = s.weights.sum := by
    have h1 := sum_range_getD_sc s.weights
    unfold totalWt at h1 ⊢; dsimp only at h1 ⊢; rwa [hwtL] at h1
  have hown_wt : ∀ v < s.J.n, own'.getD v 0 = ↑(owner v) ∧ s.weights.getD v 0 = s.weights.getD v 0 :=
    fun v hv => ⟨by simp [owner, n, hv], rfl⟩
  sep_step from (List.replicate k 0, 0) -- fillP(centWork, k, 0)
  sep_step from ⟨s.J, s.D, owner, fun u => s.weights.getD u 0, own', s.weights⟩ -- bagWtP
  sep_apply (show Wram.incAssn (h + spHead) (h + spHead + ((tdTreeGraph s.D).n + 1))
      (h + spHead + ((tdTreeGraph s.D).n + 1) + ((tdTreeGraph s.D).m + (tdTreeGraph s.D).m)) (tdTreeGraph s.D) =
      Wram.incAssn (h + spHead) (h + spHead + k + 1) (h + spHead + k + 1 + (mT + mT)) (tdTreeGraph s.D) by
    simp only [tdTreeGraph, Graph.m, k, mT, Nat.add_assoc])
  sep_apply Wram.incAssn_eq (h + spHead) (h + spHead + k + 1) (h + spHead + k + 1 + (mT + mT)) (tdTreeGraph s.D)
  sep_apply (show Assn.adj (h + spHead) (h + spHead + k + 1) (tdTreeGraph s.D).n (incNbrList (tdTreeGraph s.D)) =
      Assn.adj (h + spHead) (h + spHead + k + 1) s.D.k (incNbrList (tdTreeGraph s.D)) from rfl)
  sep_step from (s.D, incNbrList (tdTreeGraph s.D)) with hR -- bfsP
  sep_step from ⟨s.J, s.D, owner, fun u => s.weights.getD u 0, ord, par, hR⟩ -- sumsP
  sep_step from ⟨s.J, s.D, incNbrList (tdTreeGraph s.D), owner, fun u => s.weights.getD u 0, ord, par, hR⟩
    with hc_ex -- walkP
  obtain ⟨hc_lt, hcent⟩ := hc_ex
  -- Read `bPtr := mem[bagPtrs + c]`, split `D.bags` at `c`, deduplicate into `outBagPtr`!
  have hbp_el : bagPtrs[c]'(by wr_omega) = dPtr + 1 + ((s.D.bags.take c).flatMap encList).length := by
    rw [← getD_lt_sc (by wr_omega : c < bagPtrs.length)]; exact hbpEq c hc_lt
  sep_step; rw [hbp_el]
  sep_apply hD_hdr
  sep_apply list_split_bags (dPtr + 1) s.D.bags hc_lt
  wr_set bagC := s.D.bags[c]'hc_lt
  have hbagC_enc : Assn.list (dPtr + 1 + ((s.D.bags.take c).flatMap encList).length) (encList bagC) =
      (dPtr + 1 + ((s.D.bags.take c).flatMap encList).length ↦ bagC.length) *
      Assn.list (dPtr + 1 + ((s.D.bags.take c).flatMap encList).length + 1) bagC := by
    simp [encList, Assn.list_cons]
  sep_apply hbagC_enc
  sep_step -- bLen := mem[bPtr]
  have hseen_addr : h + spHead + spIncCap + k + k + k + (3 * dLen - 3 * k) =
      h + spHead + spIncCap + dLen + dLen + dLen := by wr_omega
  rw [hseen_addr]
  sep_step from (List.replicate n 0, 0) -- fillP(seenPtr, n, 0)
  have hbagC_lt : ∀ v ∈ bagC, v < n := fun v hv =>
    hTD.2.2.2.2.1 ⟨c, hc_lt⟩ v (by rw [TreeDecomp.bag, List.getD_eq_getElem _ _ hc_lt]; exact List.mem_toFinset.mpr hv)
  have hbagC_le_d : bagC.length ≤ dLen := by
    have h1 : bagC.length < (encList bagC).length := by simp [encList]
    have h2 : (encList bagC).length ≤ (s.D.bags.flatMap encList).length := by
      have hsub : ∀ (l : List (List ℕ)) (x : List ℕ), x ∈ l → (encList x).length ≤ (l.flatMap encList).length := by
        intro l x hx
        induction l with
        | nil => simp at hx
        | cons a t ih =>
          simp only [List.flatMap_cons, List.length_append]
          rcases List.mem_cons.mp hx with rfl | hxt
          · wr_omega
          · have := ih hxt; wr_omega
      exact hsub s.D.bags bagC (List.getElem_mem hc_lt)
    have h3 : (s.D.bags.flatMap encList).length ≤ (encLists s.D.bags).length := by simp [encLists]
    wr_omega
  have hbagC_fit : dPtr + 1 + (List.flatMap encList (List.take c s.D.bags)).length + 1 + bagC.length < 2 ^ w := by
    have hlen_split : (s.D.bags.flatMap encList).length =
        (List.flatMap encList (List.take c s.D.bags)).length + (encList bagC).length +
        (List.flatMap encList (List.drop (c + 1) s.D.bags)).length := by
      conv_lhs => rw [show s.D.bags = s.D.bags.take c ++ [bagC] ++ s.D.bags.drop (c + 1) by
        conv_lhs => rw [← List.take_append_drop (c + 1) s.D.bags, List.take_add_one,
          List.getElem?_eq_getElem hc_lt, Option.toList_some]; rfl]
      simp [List.flatMap_append, List.length_append]; wr_omega
    have henc_l : (encList bagC).length = 1 + bagC.length := by simp [encList]; wr_omega
    have hencL : (encLists s.D.bags).length = 1 + (s.D.bags.flatMap encList).length := by
      simp [encLists]; wr_omega
    wr_omega
  have hnil_lt : ∀ v ∈ ([] : List ℕ), v < (List.replicate n 0).length := fun _ h => nomatch h
  have hnil_nd : ([] : List ℕ).Nodup := List.nodup_nil
  have hseen0 : ∀ v < (List.replicate n 0).length,
      (List.replicate n 0).getD v 0 ≠ 0 ↔ v ∈ ([] : List ℕ) := by
    intro v hv; rw [List.getD_eq_getElem _ _ hv, List.getElem_replicate]; simp
  sep_apply (show Assn.block outBagPtr n =
      Assn.list outBagPtr ([] : List ℕ) * Assn.block (outBagPtr + ([] : List ℕ).length) (n - ([] : List ℕ).length) by
    simp [Assn.list])
  sep_step from ⟨bagC, List.replicate n 0, [], n⟩ with _ hseen'L hB_nd hB_le hB_lt hB_fin hseen'Iff
  -- Reassemble `D.encode` and all scratch memory into `Assn.block h sp`!
  sep_apply hbagC_enc.symm
  sep_apply (list_split_bags (dPtr + 1) s.D.bags hc_lt).symm
  sep_apply hD_hdr.symm
  sep_apply hD_split.symm
  sep_apply (show Assn.adj (h + spHead) (h + spHead + k + 1) s.D.k (incNbrList (tdTreeGraph s.D)) =
      Assn.adj (h + spHead) (h + spHead + k + 1) (tdTreeGraph s.D).n (incNbrList (tdTreeGraph s.D)) from rfl)
  sep_apply (Wram.incAssn_eq (h + spHead) (h + spHead + k + 1) (h + spHead + k + 1 + (mT + mT)) (tdTreeGraph s.D)).symm
  sep_apply (show Wram.incAssn (h + spHead) (h + spHead + k + 1) (h + spHead + k + 1 + (mT + mT)) (tdTreeGraph s.D) =
      Wram.incAssn (h + spHead) (h + spHead + (tdTreeGraph s.D).n + 1)
        (h + spHead + (tdTreeGraph s.D).n + 1 + ((tdTreeGraph s.D).m + (tdTreeGraph s.D).m)) (tdTreeGraph s.D) by
    simp only [tdTreeGraph, Graph.m, k, mT])
  sep_apply sc_incAssn_le_block (h + spHead) hTG_val
  sep_apply (show Assn.block (h + spHead)
      ((tdTreeGraph s.D).n + 1 + ((tdTreeGraph s.D).m + (tdTreeGraph s.D).m) +
        ((tdTreeGraph s.D).m + (tdTreeGraph s.D).m)) =
      Assn.block (h + spHead) spIncAct by
    simp only [spIncAct, tdTreeGraph, Graph.m, k, mT])
  sep_apply Assn.list_le_block (a := h) (hownL.trans hown0L)
  sep_apply Assn.list_le_block (a := h + n) (hbpL.trans h_3.symm)
  sep_apply Assn.list_le_block (a := h + n + dLen) hTG_enc_len
  sep_apply Assn.list_le_block (a := h + spHead + spIncCap) (length_subAt s.J s.D owner (fun u => s.weights.getD u 0) hR 1)
  sep_apply Assn.list_le_block (a := h + spHead + spIncCap + k) hR.par_len
  sep_apply Assn.list_le_block (a := h + spHead + spIncCap + k + k) hR.ord_len
  sep_apply Assn.list_le_block (a := h + spHead + spIncCap + dLen + dLen + dLen) (hseen'L.trans List.length_replicate)
  have hmerge :
      Assn.block h n *
      Assn.block (h + n) k * Assn.block (h + n + k) (dLen - k) *
      Assn.block (h + n + dLen) (2 + 2 * mT) * Assn.block (h + n + dLen + 1 + (1 + 2 * mT)) (dLen - (2 + 2 * mT)) *
      Assn.block (h + spHead) spIncAct * Assn.block (h + spHead + spIncAct) (spIncCap - spIncAct) *
      Assn.block (h + spHead + spIncCap) k * Assn.block (h + spHead + spIncCap + k) k *
      Assn.block (h + spHead + spIncCap + k + k) k * Assn.block (h + spHead + spIncCap + k + k + k) (3 * dLen - 3 * k) *
      Assn.block (h + spHead + spIncCap + dLen + dLen + dLen) n = Assn.block h sp := by
    simp only [sp, splitCentroidSpace, spHead, spIncCap, spIncAct]
    repeat' rw [sc_block_add_eq (by wr_omega)]
    congr 1; wr_omega
  sep_apply hmerge
  rw [show h + spHead + spIncCap + (k + (k + (k + (3 * dLen - 3 * k + n)))) = h + sp by
    unfold sp splitCentroidSpace; dsimp [spHead, spIncCap]; wr_omega]
  have hB_eq_bag : out'.toFinset = s.D.bag (⟨c, hc_lt⟩ : Fin s.D.k) := by
    rw [hB_fin, TreeDecomp.bag, List.getD_eq_getElem _ _ hc_lt]; simp [bagC]
  sep_step
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of dPtr (Assn.le_iSup_of wtPtr
    (Assn.le_iSup_of outBagPtr (Assn.le_iSup_of h (Assn.le_iSup_of owner
      (Assn.le_iSup_of ⟨c, hc_lt⟩ (Assn.le_iSup_of out' le_rfl))))))) le_rfl)
  rw [Assn.pure_of_holds ⟨rfl, rfl, hB_le, hB_nd, hB_eq_bag, hown_valid, hcent⟩, one_mul]
  sep_entail
  have hTG_sz : (tdTreeGraph s.D).size + 1 ≤ dLen + 1 := by
    simp [tdTreeGraph, Graph.size, Graph.m]; wr_omega
  have hKinc : Kinc * ((tdTreeGraph s.D).size + 1) ≤ Kinc * (n + dLen + 1) :=
    Nat.mul_le_mul_left Kinc (by wr_omega)
  have hdist : (Kinc + 1000) * (n + dLen + 1) = Kinc * (n + dLen + 1) + 1000 * (n + dLen + 1) :=
    Nat.add_mul Kinc 1000 (n + dLen + 1)
  have hepL : (encPairs s.D.treeEdges).length = 1 + 2 * mT := encPairs_length _
  have hst : start (incNbrList (tdTreeGraph s.D)) s.D.k = mT + mT := hstart_eq
  unfold centroidBfsCost
  simp only [List.length_replicate, hepL, hst, hdist]
  clear * - hKinc hstart_le hst hk_le hdLen_eq hbagC_le_d
  wr_omega

end MinorDecomp

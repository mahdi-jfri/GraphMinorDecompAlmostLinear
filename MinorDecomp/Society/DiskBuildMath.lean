module

public import MinorDecomp.Society.DiskTestMath
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import MinorDecomp.Wram.FastArithHook

/-!
# Batch expansion and output rendition validity for `Disk` (Lemma 8.3)

This file defines the single-pass batch expansion `diskOutputRendition` of a filtered sphere
rotation system `P_0` (from `DiskTestMath.lean`) with parallel digons (`ds_cells ++ ds_bufs`) and
buffer-isolated loop monogons (`ls`), and proves:

1. `diskFinalRot_rot_eq`: exact single-pass `flatMap` formula for the final rotation lists
   `P_final.rot[u]` (combining `parBeforeDarts`, `d`, `loopAfterDarts`, and `parAfterDarts`),
   so the word-RAM emitter builds `P_final` directly in linear time without mutating linked lists.
2. `diskOutputRendition_valid`: the resulting `Rendition` satisfies
   `R.IsRendition S ∧ R.IsOrdinary ∧ DiskCellStructure S B R ∧ IsDiskMap S B R`.
-/

namespace MinorDecomp

open Planarity

/-! ## Section 1: Batch expansion specification and closed-form rotation lists -/

@[expose] public section

/-- Input data for the single-pass batch expansion of `P_0` into the final `Rendition` of `Disk`
(Lemma 8.3, `4 ≤ |Ω|`):
* `cells3`: 3-terminal cells paired with an even-flag dart `z < 2 * P_0.m` of a triangular face of
  `P_0`;
* `cells2`: 2-terminal cells paired with a dart `d < 2 * P_0.m` of `P_0` whose `(origin, target)`
  are the two terminals in order;
* `cells10`: 1-terminal and 0-terminal cells paired with a vertex index `u < nB` (the unique
  terminal's index for 1-terminal cells, or `0` for 0-terminal cells). -/
structure DiskExpansionPlan where
  /-- 3-terminal cells paired with their triangular-face dart `z < 2 * P_0.m`. -/
  cells3 : List (Cell × ℕ)
  /-- 2-terminal cells paired with their edge dart `d < 2 * P_0.m`. -/
  cells2 : List (Cell × ℕ)
  /-- 1-terminal and 0-terminal cells paired with their attachment vertex `u < nB`. -/
  cells10 : List (Cell × ℕ)

/-- Buffer dart at vertex `u` in `P_0`: the first dart of `P_0.rot[u]`. -/
def bufDart (P_0 : PosRot) (u : ℕ) : ℕ :=
  (P_0.rot.getD u []).getD 0 0

/-- Full parallel-edge request list: cell digon darts followed by one buffer dart per vertex
`0, …, nB - 1`. -/
def diskParDarts (P_0 : PosRot) (nB : ℕ) (plan : DiskExpansionPlan) : List ℕ :=
  plan.cells2.map Prod.snd ++ (List.range nB).map (bufDart P_0)

/-- Loop-attachment dart list: for each 1-terminal or 0-terminal cell at vertex `u`, attach a loop
after `bufDart P_0 u` (inside vertex `u`'s dedicated buffer digon). -/
def diskLoopDarts (P_0 : PosRot) (plan : DiskExpansionPlan) : List ℕ :=
  plan.cells10.map fun p => bufDart P_0 p.2

/-- Intermediate `PosRot` after batch-adding all parallel edges (`cells2` digons + `nB` buffers). -/
def diskParRot (P_0 : PosRot) (nB : ℕ) (plan : DiskExpansionPlan) : PosRot :=
  P_0.addParallelSeq (diskParDarts P_0 nB plan)

/-- Final `PosRot` after adding all parallel edges and all buffer-isolated loops. -/
def diskFinalRot (P_0 : PosRot) (nB : ℕ) (plan : DiskExpansionPlan) : PosRot :=
  (diskParRot P_0 nB plan).addLoopSeq (diskLoopDarts P_0 plan)

/-- Outer face flag index in `diskFinalRot` (`2 * parEnter d_0` when `isEven = true`, or
`2 * prevDart (parEnter (nextDart d_0)) + 1` when `isEven = false`). -/
def diskOuterFlag (P_0 : PosRot) (nB : ℕ) (plan : DiskExpansionPlan)
    (isEven : Bool) (d_0 : ℕ) : ℕ :=
  let ds := diskParDarts P_0 nB plan
  if isEven then
    2 * PosRot.parEnter P_0.m ds d_0
  else
    let P_fin := diskFinalRot P_0 nB plan
    2 * P_fin.prevDart (PosRot.parEnter P_0.m ds (P_0.nextDart d_0)) + 1

/-- Re-indexed cells assigned to their exact faces in `diskFinalRot`. -/
def diskOutputCells (P_0 : PosRot) (nB : ℕ) (plan : DiskExpansionPlan) : List Cell :=
  let ds := diskParDarts P_0 nB plan
  let mPar := P_0.m + ds.length
  let c3 := plan.cells3.map fun p =>
    { p.1 with face := 2 * PosRot.parEnter P_0.m ds p.2 }
  let c2 := plan.cells2.zipIdx.map fun p =>
    { p.1.1 with face := 4 * (P_0.m + p.2) }
  let c10 := plan.cells10.zipIdx.map fun p =>
    { p.1.1 with face := 4 * (mPar + p.2) + 2 }
  c3 ++ c2 ++ c10

/-- Final `Rendition` built from `P_0`, `isEven`, `d_0`, and `plan`. -/
def diskOutputRendition (nB : ℕ) (vOld : ℕ → ℕ) (P_0 : PosRot)
    (plan : DiskExpansionPlan) (isEven : Bool) (d_0 : ℕ) : Rendition where
  map := (diskFinalRot P_0 nB plan).toNodeMap (fun u => if u < nB then some (vOld u) else none)
  outer := diskOuterFlag P_0 nB plan isEven d_0
  cells := diskOutputCells P_0 nB plan
  center := 0

end

/-! ## Section 2: Helpers on `bufDart`, `diskParDarts`, and `diskFinalRot` -/

private theorem bufDart_spec {P_0 : PosRot} (hP0 : P_0.IsValid) {u : ℕ} (hu : u < P_0.n) :
    bufDart P_0 u < 2 * P_0.m ∧ P_0.origin (bufDart P_0 u) = u := by
  have hpos := hP0.deg_pos u hu
  have hmem : bufDart P_0 u ∈ P_0.rot.getD u [] := by
    unfold bufDart
    rw [List.getD_eq_getElem _ _ hpos]
    exact List.getElem_mem hpos
  exact hP0.rot_mem u hu _ hmem

private theorem parBeforeDarts_ge {m0 : ℕ} {ds : List ℕ} {d x : ℕ}
    (hx : x ∈ PosRot.parBeforeDarts m0 ds d) : 2 * m0 ≤ x := by
  simp only [PosRot.parBeforeDarts, List.mem_map] at hx
  obtain ⟨p, _, rfl⟩ := hx; wr_omega

private theorem parAfterDarts_ge {m0 : ℕ} {ds : List ℕ} {d x : ℕ}
    (hx : x ∈ PosRot.parAfterDarts m0 ds d) : 2 * m0 ≤ x := by
  simp only [PosRot.parAfterDarts, List.mem_reverse, List.mem_map] at hx
  obtain ⟨p, _, rfl⟩ := hx; wr_omega

private theorem loopAfterDarts_eq_nil_of_ge {mPar m0 : ℕ} {ls : List ℕ}
    (hls : ∀ d ∈ ls, d < 2 * m0) {x : ℕ} (hx : 2 * m0 ≤ x) :
    PosRot.loopAfterDarts mPar ls x = [] := by
  unfold PosRot.loopAfterDarts
  rw [List.flatMap_eq_nil_iff]
  intro p hp
  rw [List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hp
  have hmem : p.1 ∈ ls := by
    have := List.mem_zipIdx_iff_getElem?.mp hp.1
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp this
    exact hget ▸ List.getElem_mem hlt
  have hlt := hls p.1 hmem
  wr_omega

public section

/-- Exact single-pass `flatMap` formula for every vertex rotation list of `diskFinalRot`:
each original dart `d ∈ P_0.rot[u]` expands to
`parBeforeDarts ++ [d] ++ loopAfterDarts ++ parAfterDarts`. -/
theorem diskFinalRot_basic {P_0 : PosRot} (hP0 : P_0.IsValid) (hCl0 : P_0.toMap.IsClosed)
    {nB : ℕ} (hP0_n : P_0.n = nB)
    (hP0_loopless : ∀ e < P_0.m, (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2)
    {plan : DiskExpansionPlan}
    (hc2_lt : ∀ p ∈ plan.cells2, p.2 < 2 * P_0.m)
    (hc10_lt : ∀ p ∈ plan.cells10, p.2 < nB) :
    let ds := diskParDarts P_0 nB plan
    let ls := diskLoopDarts P_0 plan
    let P_fin := diskFinalRot P_0 nB plan
    P_fin.IsValid ∧ P_fin.toMap.IsClosed ∧ P_fin.toMap.eulerChar = P_0.toMap.eulerChar ∧
    P_fin.n = nB ∧ P_fin.m = P_0.m + ds.length + ls.length ∧
    P_fin.ends = P_0.ends ++ ds.map (fun d => (P_0.origin d, P_0.target d)) ++
      ls.map (fun d => (P_0.origin d, P_0.origin d)) ∧
    (∀ u < nB, P_fin.rot.getD u [] =
      (P_0.rot.getD u []).flatMap fun d =>
        PosRot.parBeforeDarts P_0.m ds d ++ [d] ++
        PosRot.loopAfterDarts (P_0.m + ds.length) ls d ++
        PosRot.parAfterDarts P_0.m ds d) := by
  intro ds ls P_fin
  let P_par := diskParRot P_0 nB plan
  have horig_ne_targ : ∀ d < 2 * P_0.m, P_0.origin d ≠ P_0.target d := fun d hd => by
    have hll := hP0_loopless (d / 2) (by wr_omega)
    unfold PosRot.target PosRot.origin twin
    rcases Nat.mod_two_eq_zero_or_one d with hm | hm
    · simp only [hm, ↓reduceIte, show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega,
        show (1 : ℕ) ≠ 0 by decide]; exact hll
    · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (d - 1) % 2 = 0 by wr_omega,
        show (d - 1) / 2 = d / 2 by wr_omega]; exact hll.symm
  have hds_ok : ∀ d ∈ ds, d < 2 * P_0.m ∧ P_0.origin d ≠ P_0.target d := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
      exact ⟨hc2_lt p hp, horig_ne_targ p.2 (hc2_lt p hp)⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      have hu' : u < P_0.n := hP0_n ▸ List.mem_range.mp hu
      have hb := (bufDart_spec hP0 hu').1
      exact ⟨hb, horig_ne_targ _ hb⟩
  obtain ⟨hPpar, hClpar, hχpar, hn_par, hm_par, hends_par, horig_par, hrot_par⟩ :=
    P_0.addParallelSeq_basic hP0 hCl0 ds hds_ok
  have hm_par' : P_par.m = P_0.m + ds.length := hm_par
  have hls_lt0 : ∀ d ∈ ls, d < 2 * P_0.m := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact (bufDart_spec hP0 (hP0_n ▸ hc10_lt p hp)).1
  have hls_lt_par : ∀ d ∈ ls, d < 2 * P_par.m := fun d hd => by
    have := hls_lt0 d hd; wr_omega
  obtain ⟨hPfin, hClfin, hχfin, hn_fin, hm_fin, hends_fin, _, hrot_fin⟩ :=
    P_par.addLoopSeq_basic hPpar hClpar ls hls_lt_par
  have hm_fin' : P_fin.m = P_par.m + ls.length := hm_fin
  refine ⟨hPfin, hClfin, hχfin.trans hχpar, hn_fin.trans (hn_par.trans hP0_n), by wr_omega, ?_, ?_⟩
  · change (P_par.addLoopSeq ls).ends = _
    rw [hends_fin]
    change (P_0.addParallelSeq ds).ends ++ _ = _
    rw [hends_par]
    congr 1; apply List.map_congr_left
    intro d hd
    have ho := horig_par d (hls_lt0 d hd)
    change (P_0.addParallelSeq ds).origin d = P_0.origin d at ho
    change ((P_0.addParallelSeq ds).origin d, (P_0.addParallelSeq ds).origin d) = _
    rw [ho]
  · intro u hu
    have hu0 : u < P_0.n := hP0_n ▸ hu
    change (P_par.addLoopSeq ls).rot.getD u [] = _
    rw [hrot_fin u (hn_par ▸ hu0)]
    change ((P_0.addParallelSeq ds).rot.getD u []).flatMap _ = _
    rw [hrot_par u hu0, hm_par', List.flatMap_assoc]
    apply List.flatMap_congr
    intro d _
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    have hpre : (PosRot.parBeforeDarts P_0.m ds d).flatMap
        (fun x => x :: PosRot.loopAfterDarts (P_0.m + ds.length) ls x) =
        PosRot.parBeforeDarts P_0.m ds d := by
      have hmap : ∀ x ∈ PosRot.parBeforeDarts P_0.m ds d,
          x :: PosRot.loopAfterDarts (P_0.m + ds.length) ls x = [x] := fun x hx => by
        rw [loopAfterDarts_eq_nil_of_ge hls_lt0 (parBeforeDarts_ge hx)]
      rw [List.flatMap_congr hmap, List.flatMap_singleton']
    have hsuf : (PosRot.parAfterDarts P_0.m ds d).flatMap
        (fun x => x :: PosRot.loopAfterDarts (P_0.m + ds.length) ls x) =
        PosRot.parAfterDarts P_0.m ds d := by
      have hmap : ∀ x ∈ PosRot.parAfterDarts P_0.m ds d,
          x :: PosRot.loopAfterDarts (P_0.m + ds.length) ls x = [x] := fun x hx => by
        rw [loopAfterDarts_eq_nil_of_ge hls_lt0 (parAfterDarts_ge hx)]
      rw [List.flatMap_congr hmap, List.flatMap_singleton']
    rw [hpre, hsuf]
    simp [List.append_assoc]

/-! ## Section 3: Full rendition, cell-structure, and `IsDiskMap` proof -/

public theorem diskOutput_outer_spec
    {S : Society} (hΩ4 : 4 ≤ S.sites.length) {nB : ℕ} {vOld : ℕ → ℕ}
    {P_0 : PosRot} (hP0 : P_0.IsValid) (hCl0 : P_0.toMap.IsClosed)
    {plan : DiskExpansionPlan} {isEven : Bool} {d_0 : ℕ} (hd_0 : d_0 < 2 * P_0.m)
    (hf_out0_len :
      let f_out0 : Fin P_0.toMap.F :=
        if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_out0 = S.sites.length ∧
      ∀ i : Fin S.sites.length,
        vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out0).1 / 2)) = S.sites[i])
    {P_par P_fin : PosRot}
    (hPfin : P_fin.IsValid) (hClfin : P_fin.toMap.IsClosed)
    (hm_par : P_par.m = P_0.m + (diskParDarts P_0 nB plan).length)
    (hm_fin : P_fin.m = P_par.m + (diskLoopDarts P_0 plan).length)
    (hPfin_eq : P_fin = diskFinalRot P_0 nB plan)
    (horig_fin : ∀ d < 2 * P_par.m, P_fin.origin d = P_par.origin d)
    (hOld_par_orig : ∀ z < 2 * P_0.m,
      P_par.origin (PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) z) = P_0.origin z)
    (hent_iter : ∀ k z (hz : z < 2 * P_0.m),
      ∃ zk, ∃ (hzk : zk < 2 * P_0.m),
        P_0.toMap.faceStep^[k] ⟨2 * z, by change 2 * z < 4 * P_0.m; wr_omega⟩ =
          ⟨2 * zk, by change 2 * zk < 4 * P_0.m; wr_omega⟩ ∧
        P_par.toMap.faceStep^[k] ⟨2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) z, by
          change 2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) z < 4 * P_par.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := diskParDarts P_0 nB plan) hz; wr_omega⟩ =
          ⟨2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) zk, by
          change 2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) zk < 4 * P_par.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := diskParDarts P_0 nB plan) hzk; wr_omega⟩)
    (hent_fl : ∀ z (hz : z < 2 * P_0.m),
      P_par.toMap.faceLength ⟨2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) z, by
        change 2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) z < 4 * P_par.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := diskParDarts P_0 nB plan) hz; wr_omega⟩ =
      P_0.toMap.faceLength ⟨2 * z, by change 2 * z < 4 * P_0.m; wr_omega⟩)
    (hR_lab_sv : ∀ {x y : Fin P_fin.toMap.F}, P_fin.toMap.SameVertex x y →
      (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab x =
      (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab y)
    (hR_lab_eq : ∀ z : Fin P_fin.toMap.F,
      (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab z =
        some (vOld (P_fin.origin (z.1 / 2))))
    (hOld_fin_out :
      let z_out0 : ℕ := if isEven then d_0 else P_0.nextDart d_0
      have hz_out0 : z_out0 < 2 * P_0.m := by dsimp [z_out0]; split_ifs; exact hd_0; exact P_0.nextDart_lt hP0 hd_0
      let f_ev : Fin P_par.toMap.F := ⟨2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) z_out0, by
        change 2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) z_out0 < 4 * P_par.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := diskParDarts P_0 nB plan) hz_out0; wr_omega⟩
      let emb : Fin P_par.toMap.F → Fin P_fin.toMap.F := fun w =>
        ⟨w.1, by have := w.2; change w.1 < 4 * P_par.m at this; change w.1 < 4 * P_fin.m; wr_omega⟩
      (∀ k, P_fin.toMap.faceStep^[k] (emb f_ev) = emb (P_par.toMap.faceStep^[k] f_ev)) ∧
      P_fin.toMap.faceLength (emb f_ev) = P_par.toMap.faceLength f_ev) :
    let z_out0 : ℕ := if isEven then d_0 else P_0.nextDart d_0
    have hz_out0 : z_out0 < 2 * P_0.m := by dsimp [z_out0]; split_ifs; exact hd_0; exact P_0.nextDart_lt hP0 hd_0
    let f_ev_fin : Fin P_fin.toMap.F := ⟨2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) z_out0, by
      change 2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) z_out0 < 4 * P_fin.m
      have := PosRot.parEnter_lt (m0 := P_0.m) (ds := diskParDarts P_0 nB plan) hz_out0; wr_omega⟩
    ∃ houter_lt : diskOuterFlag P_0 nB plan isEven d_0 < P_fin.toMap.F,
      P_fin.toMap.faceLength ⟨diskOuterFlag P_0 nB plan isEven d_0, houter_lt⟩ = S.sites.length ∧
      P_fin.toMap.SameFace ⟨diskOuterFlag P_0 nB plan isEven d_0, houter_lt⟩ f_ev_fin ∧
      ∀ i : Fin S.sites.length,
        (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab
          (P_fin.toMap.faceStep^[i.1] ⟨diskOuterFlag P_0 nB plan isEven d_0, houter_lt⟩) = some S.sites[i] := by
  cases isEven
  · -- `isEven = false`
    have hz0_lt : P_0.nextDart d_0 < 2 * P_0.m := P_0.nextDart_lt hP0 hd_0
    have hlt_pe : PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) (P_0.nextDart d_0) < 2 * P_fin.m := by
      have := PosRot.parEnter_lt (m0 := P_0.m) (ds := diskParDarts P_0 nB plan) hz0_lt; wr_omega
    have houter_lt : diskOuterFlag P_0 nB plan false d_0 < P_fin.toMap.F := by
      change 2 * (diskFinalRot P_0 nB plan).prevDart (PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) (P_0.nextDart d_0)) + 1 < 4 * P_fin.m
      rw [← hPfin_eq]
      have := P_fin.prevDart_lt hPfin hlt_pe; wr_omega
    have hf0_len : P_0.toMap.faceLength ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩ = S.sites.length := by
      simpa using hf_out0_len.1
    have hf0_lab : ∀ i : Fin S.sites.length,
        vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2)) = S.sites[i] := by
      intro i; simpa using hf_out0_len.2 i
    obtain ⟨hrev0_sf, hrev0_len, hrev0_sv⟩ := PosRot.faceStep_t1_reverse hCl0 ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
    have ht1_0 : P_0.toMap.t1 ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩ =
        ⟨2 * P_0.nextDart d_0, by dsimp [PosRot.toMap]; wr_omega⟩ :=
      P_0.toMap_t1_odd hP0 d_0 hd_0
    let f_ev_par : Fin P_par.toMap.F := ⟨2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) (P_0.nextDart d_0), by
      dsimp [PosRot.toMap]; have := PosRot.parEnter_lt (m0 := P_0.m) (ds := diskParDarts P_0 nB plan) hz0_lt; wr_omega⟩
    let f_ev_fin : Fin P_fin.toMap.F := ⟨f_ev_par.1, by have := f_ev_par.2; dsimp [PosRot.toMap] at *; wr_omega⟩
    have hOld_fl : P_fin.toMap.faceLength f_ev_fin = P_par.toMap.faceLength f_ev_par := hOld_fin_out.2
    have hOld_st : ∀ k, P_fin.toMap.faceStep^[k] f_ev_fin =
        ⟨(P_par.toMap.faceStep^[k] f_ev_par).1, by have := (P_par.toMap.faceStep^[k] f_ev_par).2; dsimp [PosRot.toMap] at *; wr_omega⟩ :=
      hOld_fin_out.1
    have hfl_ev : P_fin.toMap.faceLength f_ev_fin = S.sites.length := by
      have h0 : P_0.toMap.faceLength ⟨2 * P_0.nextDart d_0, by dsimp [PosRot.toMap]; wr_omega⟩ =
          P_0.toMap.faceLength (P_0.toMap.t1 ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩) :=
        congrArg P_0.toMap.faceLength ht1_0.symm
      rw [hOld_fl, hent_fl (P_0.nextDart d_0) hz0_lt, h0, hrev0_len, hf0_len]
    have hout_eq_t1 : (⟨diskOuterFlag P_0 nB plan false d_0, houter_lt⟩ : Fin P_fin.toMap.F) = P_fin.toMap.t1 f_ev_fin := by
      have ht1 := P_fin.toMap_t1_even hPfin _ hlt_pe
      apply Fin.ext
      have := congrArg Fin.val ht1
      dsimp only [diskOuterFlag, Bool.false_eq_true, ↓reduceIte, f_ev_fin, f_ev_par] at this ⊢
      rw [← hPfin_eq]
      exact this.symm
    obtain ⟨hrevf_sf, hrevf_len, hrevf_sv⟩ := PosRot.faceStep_t1_reverse hClfin f_ev_fin
    refine ⟨houter_lt, by rw [hout_eq_t1, hrevf_len, hfl_ev],
      by rw [hout_eq_t1]; exact hrevf_sf.symm, fun i => ?_⟩
    rw [hout_eq_t1]
    have hsv_f := hrevf_sv i.1 (by rw [hfl_ev]; exact i.2)
    rw [hfl_ev] at hsv_f
    rw [hR_lab_sv hsv_f]
    wr_set j := (S.sites.length - i.1) % S.sites.length
    have hj : j < S.sites.length := Nat.mod_lt _ (by wr_omega)
    rw [hOld_st j]
    obtain ⟨zk, hzk, h1, h2⟩ := hent_iter j (P_0.nextDart d_0) hz0_lt
    rw [hR_lab_eq]; dsimp only
    have hval2 : (P_par.toMap.faceStep^[j] f_ev_par).1 = 2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) zk :=
      congrArg Fin.val h2
    rw [hval2, show 2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) zk / 2 =
        PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) zk by wr_omega,
      horig_fin _ (by have := PosRot.parEnter_lt (m0 := P_0.m) (ds := diskParDarts P_0 nB plan) hzk; wr_omega),
      hOld_par_orig zk hzk]
    have hsv0 := hrev0_sv j (by rw [hf0_len]; exact hj)
    rw [hf0_len, ht1_0, h1] at hsv0
    have hor0 := (P_0.sameVertex_toMap_iff hP0).mp hsv0
    rw [show 2 * zk / 2 = zk by wr_omega] at hor0
    rw [hor0]
    have hback : (S.sites.length - j) % S.sites.length = i.1 := by
      dsimp [j]; by_cases hi0 : i.1 = 0
      · simp [hi0]
      · rw [Nat.mod_eq_of_lt (by wr_omega : S.sites.length - i.1 < S.sites.length),
          show S.sites.length - (S.sites.length - i.1) = i.1 by wr_omega, Nat.mod_eq_of_lt i.2]
    have := hf0_lab ⟨(S.sites.length - j) % S.sites.length, Nat.mod_lt _ (by wr_omega)⟩
    simpa only [hback, Fin.getElem_fin] using congrArg some this
  · -- `isEven = true`
    have houter_lt : diskOuterFlag P_0 nB plan true d_0 < P_fin.toMap.F := by
      change 2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) d_0 < 4 * P_fin.m
      have := PosRot.parEnter_lt (m0 := P_0.m) (ds := diskParDarts P_0 nB plan) hd_0; wr_omega
    have hf0_len : P_0.toMap.faceLength ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩ = S.sites.length := by
      simpa using hf_out0_len.1
    have hf0_lab : ∀ i : Fin S.sites.length,
        vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2)) = S.sites[i] := by
      intro i; simpa using hf_out0_len.2 i
    let f_ev_par : Fin P_par.toMap.F := ⟨2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) d_0, by
      dsimp [PosRot.toMap]; have := PosRot.parEnter_lt (m0 := P_0.m) (ds := diskParDarts P_0 nB plan) hd_0; wr_omega⟩
    let f_ev_fin : Fin P_fin.toMap.F := ⟨f_ev_par.1, by have := f_ev_par.2; dsimp [PosRot.toMap] at *; wr_omega⟩
    have hOld_fl : P_fin.toMap.faceLength f_ev_fin = P_par.toMap.faceLength f_ev_par := hOld_fin_out.2
    have hOld_st : ∀ k, P_fin.toMap.faceStep^[k] f_ev_fin =
        ⟨(P_par.toMap.faceStep^[k] f_ev_par).1, by have := (P_par.toMap.faceStep^[k] f_ev_par).2; dsimp [PosRot.toMap] at *; wr_omega⟩ :=
      hOld_fin_out.1
    have hout_eq : (⟨diskOuterFlag P_0 nB plan true d_0, houter_lt⟩ : Fin P_fin.toMap.F) = f_ev_fin := rfl
    have hfl_ev : P_fin.toMap.faceLength f_ev_fin = S.sites.length := by
      rw [hOld_fl, hent_fl d_0 hd_0]; exact hf0_len
    refine ⟨houter_lt, by rw [hout_eq]; exact hfl_ev,
      by rw [hout_eq]; exact P_fin.toMap.sameFace_refl _, fun i => ?_⟩
    rw [hout_eq, hOld_st i.1]
    obtain ⟨zk, hzk, h1, h2⟩ := hent_iter i.1 d_0 hd_0
    rw [hR_lab_eq]; dsimp only
    have hval2 : (P_par.toMap.faceStep^[i.1] f_ev_par).1 = 2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) zk :=
      congrArg Fin.val h2
    rw [hval2, show 2 * PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) zk / 2 =
        PosRot.parEnter P_0.m (diskParDarts P_0 nB plan) zk by wr_omega,
      horig_fin _ (by have := PosRot.parEnter_lt (m0 := P_0.m) (ds := diskParDarts P_0 nB plan) hzk; wr_omega),
      hOld_par_orig zk hzk]
    have hzk_eq : zk = (P_0.toMap.faceStep^[i.1] ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2 := by
      rw [h1]; dsimp; wr_omega
    rw [hzk_eq, hf0_lab i]

private theorem diskOutput_isDiskMap_edges
    {S : Society} {B : Finset ℕ} {nB : ℕ} {vOld : ℕ → ℕ}
    {P_0 P_par P_fin : PosRot}
    (hP0 : P_0.IsValid) (hPpar : P_par.IsValid) (hPfin : P_fin.IsValid)
    {ds ls : List ℕ}
    (hds_ok : ∀ d ∈ ds, d < 2 * P_0.m ∧ P_0.origin d ≠ P_0.target d)
    (hm_par : P_par.m = P_0.m + ds.length) (hm_fin : P_fin.m = P_par.m + ls.length)
    (hends_par : P_par.ends = P_0.ends ++ ds.map fun d => (P_0.origin d, P_0.target d))
    (hends_fin : P_fin.ends = P_par.ends ++ ls.map fun d => (P_par.origin d, P_par.origin d))
    (hP0_edge : ∀ e < P_0.m,
      (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 ∧
      ((S.graph.torso B).Adj (vOld (P_0.ends.getD e (0, 0)).1) (vOld (P_0.ends.getD e (0, 0)).2) ∨
        ConsecutiveOnSites S.sites (vOld (P_0.ends.getD e (0, 0)).1) (vOld (P_0.ends.getD e (0, 0)).2)))
    (hR_lab_eq : ∀ z : Fin P_fin.toMap.F,
      (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab z =
        some (vOld (P_fin.origin (z.1 / 2)))) :
    ∀ z : Fin P_fin.toMap.F, ∀ u v : ℕ,
      (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab z = some u →
      (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab (P_fin.toMap.t0 z) = some v →
      u ≠ v →
      (S.graph.torso B).Adj u v ∨ ConsecutiveOnSites S.sites u v := by
  intro z u v hlu hlv huv
  rw [hR_lab_eq] at hlu hlv
  have hu_eq : vOld (P_fin.origin (z.1 / 2)) = u := Option.some.inj hlu
  have hv_eq : vOld (P_fin.origin ((P_fin.toMap.t0 z).1 / 2)) = v := Option.some.inj hlv
  have hzd : z.1 / 2 < 2 * P_fin.m := by have := z.2; change z.1 < 4 * P_fin.m at this; wr_omega
  have ht0_o : P_fin.origin ((P_fin.toMap.t0 z).1 / 2) = P_fin.target (z.1 / 2) := by
    rcases Nat.mod_two_eq_zero_or_one z.1 with hm | hm
    · have hz' : z = ⟨2 * (z.1 / 2), by change 2 * (z.1 / 2) < 4 * P_fin.m; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      have ht0 : P_fin.toMap.t0 z = ⟨2 * twin (z.1 / 2) + 1, by change 2 * twin (z.1 / 2) + 1 < 4 * P_fin.m; have := twin_lt hzd; wr_omega⟩ := by
        conv_lhs => rw [hz']
        exact P_fin.toMap_t0_even _ hzd
      rw [ht0]
      dsimp [PosRot.target]; rw [show (2 * twin (z.1 / 2) + 1) / 2 = twin (z.1 / 2) by wr_omega]
    · have hz' : z = ⟨2 * (z.1 / 2) + 1, by change 2 * (z.1 / 2) + 1 < 4 * P_fin.m; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      have ht0 : P_fin.toMap.t0 z = ⟨2 * twin (z.1 / 2), by change 2 * twin (z.1 / 2) < 4 * P_fin.m; have := twin_lt hzd; wr_omega⟩ := by
        conv_lhs => rw [hz']
        exact P_fin.toMap_t0_odd _ hzd
      rw [ht0]
      dsimp [PosRot.target]; rw [show (2 * twin (z.1 / 2)) / 2 = twin (z.1 / 2) by wr_omega]
  rw [ht0_o] at hv_eq
  wr_set e := z.1 / 4
  have he_lt : e < P_fin.m := by dsimp [e]; wr_omega
  have hpair_e : (P_fin.origin (z.1 / 2) = (P_fin.ends.getD e (0, 0)).1 ∧
      P_fin.target (z.1 / 2) = (P_fin.ends.getD e (0, 0)).2) ∨
      (P_fin.origin (z.1 / 2) = (P_fin.ends.getD e (0, 0)).2 ∧
      P_fin.target (z.1 / 2) = (P_fin.ends.getD e (0, 0)).1) := by
    unfold PosRot.target PosRot.origin twin
    rcases Nat.mod_two_eq_zero_or_one (z.1 / 2) with hm | hm
    · left; simp [hm, show (z.1 / 2 + 1) % 2 = 1 by wr_omega, show (z.1 / 2 + 1) / 2 = e by wr_omega,
        show z.1 / 2 / 2 = e by wr_omega]
    · right; simp [hm, show (z.1 / 2 - 1) % 2 = 0 by wr_omega, show (z.1 / 2 - 1) / 2 = e by wr_omega,
        show z.1 / 2 / 2 = e by wr_omega]
  have hsymm : ∀ a b, ((S.graph.torso B).Adj a b ∨ ConsecutiveOnSites S.sites a b) →
      ((S.graph.torso B).Adj b a ∨ ConsecutiveOnSites S.sites b a) := fun a b h => by
    rcases h with ht | hc
    · exact Or.inl ht.symm
    · exact Or.inr (by obtain ⟨k, h1 | h2⟩ := hc; exact ⟨k, Or.inr ⟨h1.2, h1.1⟩⟩; exact ⟨k, Or.inl ⟨h2.2, h2.1⟩⟩)
  have he_len : e < P_fin.ends.length := hPfin.ends_len.symm ▸ he_lt
  rw [List.getD_eq_getElem _ _ he_len] at hpair_e
  by_cases he0 : e < P_0.m
  · have he_par : e < P_par.ends.length := by rw [hPpar.ends_len]; wr_omega
    have he_0 : e < P_0.ends.length := by rw [hP0.ends_len]; exact he0
    have hget_e : P_fin.ends[e]'he_len = P_0.ends.getD e (0, 0) := by
      have h1 : P_fin.ends[e]'he_len = P_par.ends[e]'he_par := by
        simp only [hends_fin, List.getElem_append_left he_par]
      have h2 : P_par.ends[e]'he_par = P_0.ends[e]'he_0 := by
        simp only [hends_par, List.getElem_append_left he_0]
      rw [h1, h2, ← List.getD_eq_getElem _ _ he_0]
    rw [hget_e] at hpair_e
    have hok := (hP0_edge e he0).2
    rcases hpair_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hu_eq, ← hv_eq, h1, h2]; exact hok
    · rw [← hu_eq, ← hv_eq, h1, h2]; exact hsymm _ _ hok
  · by_cases he1 : e < P_par.m
    · wr_set idx := e - P_0.m
      have hidx : idx < ds.length := by wr_omega
      have hget_e : P_fin.ends[e]'he_len = (P_0.origin (ds[idx]'hidx), P_0.target (ds[idx]'hidx)) := by
        have h1 : P_fin.ends[e]'he_len = P_par.ends[e]'(by rw [hPpar.ends_len]; exact he1) := by
          simp only [hends_fin, List.getElem_append_left (by rw [hPpar.ends_len]; exact he1)]
        rw [h1]; simp only [hends_par]
        rw [List.getElem_append_right (by rw [hP0.ends_len]; wr_omega), List.getElem_map]
        simp [hP0.ends_len, idx]
      rw [hget_e] at hpair_e
      wr_set d := ds[idx]'hidx
      have hd_lt : d < 2 * P_0.m := (hds_ok d (List.getElem_mem hidx)).1
      have hok := (hP0_edge (d / 2) (by wr_omega)).2
      have hok_d : (S.graph.torso B).Adj (vOld (P_0.origin d)) (vOld (P_0.target d)) ∨
          ConsecutiveOnSites S.sites (vOld (P_0.origin d)) (vOld (P_0.target d)) := by
        unfold PosRot.target PosRot.origin twin
        rcases Nat.mod_two_eq_zero_or_one d with hm | hm
        · simpa [hm, show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega] using hok
        · simpa [hm, show (d - 1) % 2 = 0 by wr_omega, show (d - 1) / 2 = d / 2 by wr_omega] using hsymm _ _ hok
      rcases hpair_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hu_eq, ← hv_eq, h1, h2]; exact hok_d
      · rw [← hu_eq, ← hv_eq, h1, h2]; exact hsymm _ _ hok_d
    · exfalso
      wr_set idx := e - P_par.m
      have hidx : idx < ls.length := by wr_omega
      have hget_e : P_fin.ends[e]'he_len = (P_par.origin (ls[idx]'hidx), P_par.origin (ls[idx]'hidx)) := by
        simp only [hends_fin]
        rw [List.getElem_append_right (by rw [hPpar.ends_len]; wr_omega), List.getElem_map]
        simp [hPpar.ends_len, idx]
      rw [hget_e] at hpair_e
      rcases hpair_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hu_eq; rw [h2] at hv_eq; exact huv (hu_eq.symm.trans hv_eq)
      · rw [h1] at hu_eq; rw [h2] at hv_eq; exact huv (hu_eq.symm.trans hv_eq)

/-- Helper 1 for `diskOutputRendition_valid`: per-cell face properties for a 3-terminal cell
`cells3[i3]`. -/
private theorem diskOutput_cell3_prop {nB : ℕ} {vOld : ℕ → ℕ}
    {P_0 P_par P_fin : PosRot} (hP0 : P_0.IsValid)
    {ds : List ℕ} {isEven : Bool} {d_0 outer : ℕ} (hd_0 : d_0 < 2 * P_0.m)
    (hm_par' : P_par.m = P_0.m + ds.length) (hm_fin_ge : P_par.m ≤ P_fin.m)
    (horig_fin : ∀ d < 2 * P_par.m, P_fin.origin d = P_par.origin d)
    (hR_lab_eq : ∀ z : Fin P_fin.toMap.F,
      (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab z =
        some (vOld (P_fin.origin (z.1 / 2))))
    (hOld_par_orig : ∀ z < 2 * P_0.m, P_par.origin (PosRot.parEnter P_0.m ds z) = P_0.origin z)
    {c : Cell} {z3 : ℕ} (hz3 : z3 < 2 * P_0.m)
    (hplen : c.ports.length = 3) (hpnd : c.ports.Nodup)
    (hfl3 : P_0.toMap.faceLength ⟨2 * z3, by dsimp [PosRot.toMap]; wr_omega⟩ = 3)
    (hnot_out3 :
      let f_out0 : Fin P_0.toMap.F :=
        if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      ¬ P_0.toMap.SameFace f_out0 ⟨2 * z3, by dsimp [PosRot.toMap]; wr_omega⟩)
    (hlab3 : ∀ k : Fin 3,
      vOld (P_0.origin ((P_0.toMap.faceStep^[k.1] ⟨2 * z3, by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2)) =
        c.ports.getD k.1 0)
    (hent_iter : ∀ k z (hz : z < 2 * P_0.m),
      ∃ zk, ∃ (hzk : zk < 2 * P_0.m),
        P_0.toMap.faceStep^[k] ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ = ⟨2 * zk, by dsimp [PosRot.toMap]; wr_omega⟩ ∧
        P_par.toMap.faceStep^[k] ⟨2 * PosRot.parEnter P_0.m ds z, by
          change 2 * PosRot.parEnter P_0.m ds z < 4 * P_par.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz; wr_omega⟩ =
        ⟨2 * PosRot.parEnter P_0.m ds zk, by
          change 2 * PosRot.parEnter P_0.m ds zk < 4 * P_par.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hzk; wr_omega⟩)
    (hent_fl : P_par.toMap.faceLength ⟨2 * PosRot.parEnter P_0.m ds z3, by
      change 2 * PosRot.parEnter P_0.m ds z3 < 4 * P_par.m
      have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega⟩ =
      P_0.toMap.faceLength ⟨2 * z3, by dsimp [PosRot.toMap]; wr_omega⟩)
    {z_out0 : ℕ} (hz_out0_def : z_out0 = if isEven then d_0 else P_0.nextDart d_0)
    (hz_out0_lt : z_out0 < 2 * P_0.m)
    (hent_sf : P_par.toMap.SameFace
        ⟨2 * PosRot.parEnter P_0.m ds z3, by
          change 2 * PosRot.parEnter P_0.m ds z3 < 4 * P_par.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega⟩
        ⟨2 * PosRot.parEnter P_0.m ds z_out0, by
          change 2 * PosRot.parEnter P_0.m ds z_out0 < 4 * P_par.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz_out0_lt; wr_omega⟩ ↔
      P_0.toMap.SameFace ⟨2 * z3, by dsimp [PosRot.toMap]; wr_omega⟩ ⟨2 * z_out0, by dsimp [PosRot.toMap]; wr_omega⟩)
    (hunt_step : ∀ k,
      P_fin.toMap.faceStep^[k] ⟨2 * PosRot.parEnter P_0.m ds z3, by
        change 2 * PosRot.parEnter P_0.m ds z3 < 4 * P_fin.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega⟩ =
      ⟨(P_par.toMap.faceStep^[k] ⟨2 * PosRot.parEnter P_0.m ds z3, by
        change 2 * PosRot.parEnter P_0.m ds z3 < 4 * P_par.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega⟩).1, by
        have := (P_par.toMap.faceStep^[k] ⟨2 * PosRot.parEnter P_0.m ds z3, by
          change 2 * PosRot.parEnter P_0.m ds z3 < 4 * P_par.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega⟩).2
        change _ < 4 * P_par.m at this; change _ < 4 * P_fin.m; wr_omega⟩)
    (hunt_fl : P_fin.toMap.faceLength ⟨2 * PosRot.parEnter P_0.m ds z3, by
        change 2 * PosRot.parEnter P_0.m ds z3 < 4 * P_fin.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega⟩ =
      P_par.toMap.faceLength ⟨2 * PosRot.parEnter P_0.m ds z3, by
        change 2 * PosRot.parEnter P_0.m ds z3 < 4 * P_par.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega⟩)
    (hunt_sf : P_fin.toMap.SameFace
        ⟨2 * PosRot.parEnter P_0.m ds z3, by
          change 2 * PosRot.parEnter P_0.m ds z3 < 4 * P_fin.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega⟩
        ⟨2 * PosRot.parEnter P_0.m ds z_out0, by
          change 2 * PosRot.parEnter P_0.m ds z_out0 < 4 * P_fin.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz_out0_lt; wr_omega⟩ ↔
      P_par.toMap.SameFace
        ⟨2 * PosRot.parEnter P_0.m ds z3, by
          change 2 * PosRot.parEnter P_0.m ds z3 < 4 * P_par.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega⟩
        ⟨2 * PosRot.parEnter P_0.m ds z_out0, by
          change 2 * PosRot.parEnter P_0.m ds z_out0 < 4 * P_par.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz_out0_lt; wr_omega⟩)
    (houter_lt : outer < P_fin.toMap.F)
    (houter_sf : P_fin.toMap.SameFace ⟨outer, houter_lt⟩
      ⟨2 * PosRot.parEnter P_0.m ds z_out0, by
        change 2 * PosRot.parEnter P_0.m ds z_out0 < 4 * P_fin.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz_out0_lt; wr_omega⟩) :
    let f : Fin P_fin.toMap.F := ⟨2 * PosRot.parEnter P_0.m ds z3, by
      change 2 * PosRot.parEnter P_0.m ds z3 < 4 * P_fin.m
      have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega⟩
    c.ports.length ≤ 3 ∧ c.ports.Nodup ∧
    (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).AppearsAround f c.ports ∧
    ¬ P_fin.toMap.SameFace f ⟨outer, houter_lt⟩ ∧
    P_fin.toMap.faceLength f = 3 := by
  intro f
  have hfl_fin : P_fin.toMap.faceLength f = 3 := hunt_fl.trans (hent_fl.trans hfl3)
  refine ⟨by wr_omega, hpnd, ?_, ?_, hfl_fin⟩
  · refine ⟨f, P_fin.toMap.sameFace_refl _, fun k => k.1, fun _ _ h => h,
      fun k => by change k.1 < P_fin.toMap.faceLength f; rw [hfl_fin]; wr_omega,
      fun k => ?_⟩
    change (P_fin.toNodeMap _).lab (P_fin.toMap.faceStep^[k.1] f) = some c.ports[k]
    rw [hunt_step k.1]
    obtain ⟨zk, hzk, hst1, hst2⟩ := hent_iter k.1 z3 hz3
    have hstep_eq : (⟨(P_par.toMap.faceStep^[k.1] ⟨2 * PosRot.parEnter P_0.m ds z3, by
        change 2 * PosRot.parEnter P_0.m ds z3 < 4 * P_par.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega⟩).1, by
        have := (P_par.toMap.faceStep^[k.1] ⟨2 * PosRot.parEnter P_0.m ds z3, by
          change 2 * PosRot.parEnter P_0.m ds z3 < 4 * P_par.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega⟩).2
        change _ < 4 * P_par.m at this; change _ < 4 * P_fin.m; wr_omega⟩ : Fin P_fin.toMap.F) =
      ⟨2 * PosRot.parEnter P_0.m ds zk, by
        change 2 * PosRot.parEnter P_0.m ds zk < 4 * P_fin.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hzk; wr_omega⟩ :=
      Fin.ext (by dsimp only; exact congrArg Fin.val hst2)
    rw [hstep_eq, hR_lab_eq]; dsimp only
    rw [show 2 * PosRot.parEnter P_0.m ds zk / 2 = PosRot.parEnter P_0.m ds zk by wr_omega,
      horig_fin _ (by have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hzk; wr_omega),
      hOld_par_orig zk hzk]
    have hzk_eq : zk = (P_0.toMap.faceStep^[k.1] ⟨2 * z3, by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2 := by
      rw [hst1]; dsimp; wr_omega
    have hk3 : k.1 < 3 := by wr_omega
    rw [hzk_eq, hlab3 ⟨k.1, hk3⟩, List.getD_eq_getElem _ _ (by wr_omega)]; rfl
  · intro hsf
    have hsf0 := hent_sf.mp (hunt_sf.mp (hsf.trans houter_sf))
    apply hnot_out3
    cases isEven
    · simp only [Bool.false_eq_true, ↓reduceIte] at hz_out0_def ⊢
      have ht1 := P_0.toMap_t1_odd hP0 d_0 hd_0
      have hz_fin : (⟨2 * z_out0, by dsimp [PosRot.toMap]; wr_omega⟩ : Fin P_0.toMap.F) =
          ⟨2 * P_0.nextDart d_0, by have := PosRot.nextDart_lt hP0 hd_0; dsimp [PosRot.toMap]; wr_omega⟩ :=
        Fin.ext (by dsimp; wr_omega)
      rw [hz_fin] at hsf0
      exact (P_0.toMap.sameFace_t1 _).trans (ht1 ▸ hsf0.symm)
    · simp only [↓reduceIte] at hz_out0_def ⊢
      have hz_fin : (⟨2 * z_out0, by dsimp [PosRot.toMap]; wr_omega⟩ : Fin P_0.toMap.F) =
          ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩ :=
        Fin.ext (by dsimp; wr_omega)
      rw [hz_fin] at hsf0
      exact hsf0.symm

/-- Helper 2 for `diskOutputRendition_valid`: per-cell face properties for a 2-terminal cell
`cells2[i2]`. -/
private theorem diskOutput_cell2_prop {nB : ℕ} {vOld : ℕ → ℕ}
    {P_0 P_par P_fin : PosRot}
    {ds : List ℕ} {outer z_out0 : ℕ}
    (hm_par' : P_par.m = P_0.m + ds.length) (hm_fin_ge : P_par.m ≤ P_fin.m)
    (horig_fin : ∀ d < 2 * P_par.m, P_fin.origin d = P_par.origin d)
    (hR_lab_eq : ∀ z : Fin P_fin.toMap.F,
      (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab z =
        some (vOld (P_fin.origin (z.1 / 2))))
    {c : Cell} {i2 : ℕ} (hi2 : i2 < ds.length)
    (hplen : c.ports.length = 2) (hpnd : c.ports.Nodup)
    (ho2 : vOld (P_0.origin (ds[i2]'hi2)) = c.ports.getD 0 0)
    (ht2 : vOld (P_0.target (ds[i2]'hi2)) = c.ports.getD 1 0)
    (hdig_fl : P_par.toMap.faceLength ⟨4 * (P_0.m + i2), by change 4 * (P_0.m + i2) < 4 * P_par.m; wr_omega⟩ = 2)
    (hdig_o : P_par.origin ((4 * (P_0.m + i2)) / 2) = P_0.origin (ds[i2]'hi2))
    (hdig_t : P_par.origin ((P_par.toMap.faceStep ⟨4 * (P_0.m + i2), by change 4 * (P_0.m + i2) < 4 * P_par.m; wr_omega⟩).1 / 2) =
      P_0.target (ds[i2]'hi2))
    (hz_out0_lt : z_out0 < 2 * P_0.m)
    (hpar_ne_out : ¬ P_par.toMap.SameFace
      ⟨4 * (P_0.m + i2), by change 4 * (P_0.m + i2) < 4 * P_par.m; wr_omega⟩
      ⟨2 * PosRot.parEnter P_0.m ds z_out0, by
        change 2 * PosRot.parEnter P_0.m ds z_out0 < 4 * P_par.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz_out0_lt; wr_omega⟩)
    (hunt_step : ∀ k,
      P_fin.toMap.faceStep^[k] ⟨4 * (P_0.m + i2), by change 4 * (P_0.m + i2) < 4 * P_fin.m; wr_omega⟩ =
      ⟨(P_par.toMap.faceStep^[k] ⟨4 * (P_0.m + i2), by change 4 * (P_0.m + i2) < 4 * P_par.m; wr_omega⟩).1, by
        have := (P_par.toMap.faceStep^[k] ⟨4 * (P_0.m + i2), by change 4 * (P_0.m + i2) < 4 * P_par.m; wr_omega⟩).2
        change _ < 4 * P_par.m at this; change _ < 4 * P_fin.m; wr_omega⟩)
    (hunt_fl : P_fin.toMap.faceLength ⟨4 * (P_0.m + i2), by change 4 * (P_0.m + i2) < 4 * P_fin.m; wr_omega⟩ =
      P_par.toMap.faceLength ⟨4 * (P_0.m + i2), by change 4 * (P_0.m + i2) < 4 * P_par.m; wr_omega⟩)
    (hunt_sf : P_fin.toMap.SameFace
        ⟨4 * (P_0.m + i2), by change 4 * (P_0.m + i2) < 4 * P_fin.m; wr_omega⟩
        ⟨2 * PosRot.parEnter P_0.m ds z_out0, by
          change 2 * PosRot.parEnter P_0.m ds z_out0 < 4 * P_fin.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz_out0_lt; wr_omega⟩ ↔
      P_par.toMap.SameFace
        ⟨4 * (P_0.m + i2), by change 4 * (P_0.m + i2) < 4 * P_par.m; wr_omega⟩
        ⟨2 * PosRot.parEnter P_0.m ds z_out0, by
          change 2 * PosRot.parEnter P_0.m ds z_out0 < 4 * P_par.m
          have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz_out0_lt; wr_omega⟩)
    (houter_lt : outer < P_fin.toMap.F)
    (houter_sf : P_fin.toMap.SameFace ⟨outer, houter_lt⟩
      ⟨2 * PosRot.parEnter P_0.m ds z_out0, by
        change 2 * PosRot.parEnter P_0.m ds z_out0 < 4 * P_fin.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz_out0_lt; wr_omega⟩) :
    let f : Fin P_fin.toMap.F := ⟨4 * (P_0.m + i2), by change 4 * (P_0.m + i2) < 4 * P_fin.m; wr_omega⟩
    c.ports.length ≤ 3 ∧ c.ports.Nodup ∧
    (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).AppearsAround f c.ports ∧
    ¬ P_fin.toMap.SameFace f ⟨outer, houter_lt⟩ ∧
    P_fin.toMap.faceLength f = 2 := by
  intro f
  have hfl_fin : P_fin.toMap.faceLength f = 2 := hunt_fl.trans hdig_fl
  refine ⟨by wr_omega, hpnd, ?_, fun hsf => hpar_ne_out (hunt_sf.mp (hsf.trans houter_sf)), hfl_fin⟩
  refine ⟨f, P_fin.toMap.sameFace_refl _, fun k => k.1, fun _ _ h => h,
    fun k => by change k.1 < P_fin.toMap.faceLength f; rw [hfl_fin]; wr_omega, ?_⟩
  intro k
  rcases k with ⟨kv, hkv⟩
  change (P_fin.toNodeMap _).lab (P_fin.toMap.faceStep^[kv] f) = some c.ports[kv]
  rw [hunt_step kv, hR_lab_eq]; dsimp only
  have hk2 : kv = 0 ∨ kv = 1 := by wr_omega
  rcases hk2 with rfl | rfl
  · rw [Function.iterate_zero_apply, horig_fin _ (by dsimp; wr_omega), hdig_o, ho2,
      List.getD_eq_getElem _ _ (by wr_omega)]
  · rw [Function.iterate_one,
      horig_fin _ (by have := (P_par.toMap.faceStep ⟨4 * (P_0.m + i2), by change 4 * (P_0.m + i2) < 4 * P_par.m; wr_omega⟩).2; change _ < 4 * P_par.m at this; wr_omega),
      hdig_t, ht2, List.getD_eq_getElem _ _ (by wr_omega)]

/-- Helper 3 for `diskOutputRendition_valid`: per-cell face properties for a 1/0-terminal cell
`cells10[i10]`. -/
private theorem diskOutput_cell10_prop {nB : ℕ} {vOld : ℕ → ℕ}
    {P_0 P_par P_fin : PosRot} (hP0 : P_0.IsValid) (hP0_n : P_0.n = nB)
    {ds : List ℕ} {outer z_out0 : ℕ}
    (hm_par' : P_par.m = P_0.m + ds.length) (hm_fin_ge : P_par.m ≤ P_fin.m)
    (horig_par : ∀ d < 2 * P_0.m, P_par.origin d = P_0.origin d)
    (hR_lab_eq : ∀ z : Fin P_fin.toMap.F,
      (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).lab z =
        some (vOld (P_fin.origin (z.1 / 2))))
    {c : Cell} {u10 i10 : ℕ} (hi10_lt : 4 * (P_par.m + i10) + 2 < P_fin.toMap.F)
    (hplen : c.ports.length ≤ 1) (hpnd : c.ports.Nodup)
    (hu10 : u10 < nB) (hlab10 : ∀ x ∈ c.ports, vOld u10 = x)
    (hmono_fl : P_fin.toMap.faceLength ⟨4 * (P_par.m + i10) + 2, hi10_lt⟩ = 1)
    (hmono_o : P_fin.origin ((4 * (P_par.m + i10) + 2) / 2) = P_par.origin (bufDart P_0 u10))
    (hz_out0_lt : z_out0 < 2 * P_0.m)
    (hmono_ne_out : ¬ P_fin.toMap.SameFace ⟨4 * (P_par.m + i10) + 2, hi10_lt⟩
      ⟨2 * PosRot.parEnter P_0.m ds z_out0, by
        change 2 * PosRot.parEnter P_0.m ds z_out0 < 4 * P_fin.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz_out0_lt; wr_omega⟩)
    (houter_lt : outer < P_fin.toMap.F)
    (houter_sf : P_fin.toMap.SameFace ⟨outer, houter_lt⟩
      ⟨2 * PosRot.parEnter P_0.m ds z_out0, by
        change 2 * PosRot.parEnter P_0.m ds z_out0 < 4 * P_fin.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz_out0_lt; wr_omega⟩) :
    let f : Fin P_fin.toMap.F := ⟨4 * (P_par.m + i10) + 2, hi10_lt⟩
    c.ports.length ≤ 3 ∧ c.ports.Nodup ∧
    (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).AppearsAround f c.ports ∧
    ¬ P_fin.toMap.SameFace f ⟨outer, houter_lt⟩ := by
  intro f
  refine ⟨by wr_omega, hpnd, ?_, fun hsf => hmono_ne_out (hsf.trans houter_sf)⟩
  refine ⟨f, P_fin.toMap.sameFace_refl _, fun k => k.1, fun _ _ h => h,
    fun k => by change k.1 < P_fin.toMap.faceLength f; rw [hmono_fl]; wr_omega, ?_⟩
  intro k
  rcases k with ⟨kv, hkv⟩
  change (P_fin.toNodeMap _).lab (P_fin.toMap.faceStep^[kv] f) = some c.ports[kv]
  have hk0 : kv = 0 := by wr_omega
  subst hk0
  rw [Function.iterate_zero_apply, hR_lab_eq f, hmono_o,
    horig_par _ (bufDart_spec hP0 (hP0_n ▸ hu10)).1, (bufDart_spec hP0 (hP0_n ▸ hu10)).2]
  exact congrArg some (hlab10 _ (List.getElem_mem hkv))

set_option maxHeartbeats 800000 in
/-- Exact validity theorem for `diskOutputRendition`: given a valid sphere `P_0` from
`diskTestGraph_filter_hub` and a `DiskExpansionPlan` partitioning all component groups and true
adjacencies on `B` into `cells3`, `cells2`, `cells10`, the batch-expanded `Rendition` satisfies
`R.IsRendition S ∧ R.IsOrdinary ∧ DiskCellStructure S B R ∧ IsDiskMap S B R`. -/
theorem diskOutputRendition_valid {S : Society} (_hS : S.IsValid)
    (hΩ4 : 4 ≤ S.sites.length) {B : Finset ℕ} (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    {nB : ℕ} {vOld vNew : ℕ → ℕ}
    (hvOld_mem : ∀ i < nB, vOld i ∈ B)
    (hvNew_vOld : ∀ i < nB, vNew (vOld i) = i)
    (hvOld_vNew : ∀ v ∈ B, vNew v < nB ∧ vOld (vNew v) = v)
    {P_0 : PosRot} (hP0 : P_0.IsValid) (hCl0 : P_0.toMap.IsClosed) (hχ0 : P_0.toMap.eulerChar = 2)
    (hP0_n : P_0.n = nB)
    (hP0_edge : ∀ e < P_0.m,
      (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 ∧
      ((S.graph.torso B).Adj (vOld (P_0.ends.getD e (0, 0)).1) (vOld (P_0.ends.getD e (0, 0)).2) ∨
        ConsecutiveOnSites S.sites (vOld (P_0.ends.getD e (0, 0)).1) (vOld (P_0.ends.getD e (0, 0)).2)))
    {isEven : Bool} {d_0 : ℕ} (hd_0 : d_0 < 2 * P_0.m)
    (hf_out0_len :
      let f_out0 : Fin P_0.toMap.F :=
        if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_out0 = S.sites.length ∧
      ∀ i : Fin S.sites.length,
        vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out0).1 / 2)) = S.sites[i])
    {plan : DiskExpansionPlan}
    -- Per-group face-matching requirements:
    (hc3_match : ∀ p ∈ plan.cells3,
      p.1.ports.length = 3 ∧ p.1.ports.Nodup ∧
      ∃ hz : p.2 < 2 * P_0.m,
        let f_T : Fin P_0.toMap.F := ⟨2 * p.2, by dsimp [PosRot.toMap]; wr_omega⟩
        let f_out0 : Fin P_0.toMap.F :=
          if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_T = 3 ∧
        ¬ P_0.toMap.SameFace f_out0 f_T ∧
        ∀ k : Fin 3,
          vOld (P_0.origin ((P_0.toMap.faceStep^[k.1] f_T).1 / 2)) = p.1.ports.getD k.1 0)
    (hc3_disj : ∀ i j : Fin plan.cells3.length, i ≠ j →
      ¬ P_0.toMap.SameFace
        ⟨2 * plan.cells3[i].2, by dsimp [PosRot.toMap]; have := (hc3_match _ (List.getElem_mem i.2)).2.2.choose; wr_omega⟩
        ⟨2 * plan.cells3[j].2, by dsimp [PosRot.toMap]; have := (hc3_match _ (List.getElem_mem j.2)).2.2.choose; wr_omega⟩)
    (hc2_match : ∀ p ∈ plan.cells2,
      p.1.ports.length = 2 ∧ p.1.ports.Nodup ∧ p.2 < 2 * P_0.m ∧
      vOld (P_0.origin p.2) = p.1.ports.getD 0 0 ∧
      vOld (P_0.target p.2) = p.1.ports.getD 1 0)
    (hc10_match : ∀ p ∈ plan.cells10,
      p.1.ports.length ≤ 1 ∧ p.1.ports.Nodup ∧ p.2 < nB ∧
      ∀ x ∈ p.1.ports, vOld p.2 = x)
    -- Pure combinatorial cell-partition requirements (exact same content as `DiskCellStructure` + `IsRendition` cell clauses):
    (hcells_ok :
      let rawCells : List Cell := plan.cells3.map Prod.fst ++ plan.cells2.map Prod.fst ++ plan.cells10.map Prod.fst
      (∀ c ∈ rawCells,
        (∀ v ∈ c.ports, v ∈ c.verts) ∧
        (∀ v ∈ c.verts, v < S.graph.n) ∧
        (∀ e ∈ c.edges, ∃ he : e < S.graph.m,
          (S.graph.edge ⟨e, he⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, he⟩).2 ∈ c.verts) ∧
        (∀ v ∈ c.verts, v ∈ B → v ∈ c.ports)) ∧
      (∀ e < S.graph.m, ∃! i : Fin rawCells.length, e ∈ rawCells[i].edges) ∧
      (∀ v < S.graph.n, v ∈ B ∨ ∃ c ∈ rawCells, v ∈ c.verts) ∧
      (∀ i j : Fin rawCells.length, i ≠ j → ∀ v, v ∈ rawCells[i].verts → v ∈ rawCells[j].verts → v ∈ B) ∧
      (∀ c ∈ rawCells,
        (∃ N : Finset ℕ, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N) ∧
          IsCompGroupCell S B N c) ∨
        (∃ e : Sym2 ℕ, (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
          s((S.graph.edge j).1, (S.graph.edge j).2) = e) ∧
          IsTrueAdjCell S e c)) ∧
      (∀ N : Finset ℕ, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N) →
        ∃! i : Fin rawCells.length, IsCompGroupCell S B N rawCells[i]) ∧
      (∀ e : Sym2 ℕ, (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
        s((S.graph.edge j).1, (S.graph.edge j).2) = e) →
        ∃! i : Fin rawCells.length, IsTrueAdjCell S e rawCells[i])) :
    let R := diskOutputRendition nB vOld P_0 plan isEven d_0
    R.IsRendition S ∧ R.IsOrdinary ∧ DiskCellStructure S B R ∧ IsDiskMap S B R := by
  intro R
  let ds := diskParDarts P_0 nB plan
  let ls := diskLoopDarts P_0 plan
  have hds_len : ds.length = plan.cells2.length + nB := by simp [ds, diskParDarts]
  have hls_len : ls.length = plan.cells10.length := by simp [ls, diskLoopDarts]
  let P_par := P_0.addParallelSeq ds
  let P_fin := P_par.addLoopSeq ls
  have hP0_loopless : ∀ e < P_0.m, (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 :=
    fun e he => (hP0_edge e he).1
  have horig_ne_targ : ∀ d < 2 * P_0.m, P_0.origin d ≠ P_0.target d := fun d hd => by
    have hll := hP0_loopless (d / 2) (by wr_omega)
    unfold PosRot.target PosRot.origin twin
    rcases Nat.mod_two_eq_zero_or_one d with hm | hm
    · simp only [hm, ↓reduceIte, show (d + 1) % 2 = 1 by wr_omega, show (d + 1) / 2 = d / 2 by wr_omega,
        show (1 : ℕ) ≠ 0 by decide]; exact hll
    · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, show (d - 1) % 2 = 0 by wr_omega,
        show (d - 1) / 2 = d / 2 by wr_omega]; exact hll.symm
  have hds_ok : ∀ d ∈ ds, d < 2 * P_0.m ∧ P_0.origin d ≠ P_0.target d := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
      have hlt := (hc2_match p hp).2.2.1
      exact ⟨hlt, horig_ne_targ p.2 hlt⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      have hb := (bufDart_spec hP0 (hP0_n ▸ List.mem_range.mp hu)).1
      exact ⟨hb, horig_ne_targ _ hb⟩
  obtain ⟨hPpar, hClpar, hχpar, hn_par, hm_par, hends_par, horig_par, _⟩ :=
    P_0.addParallelSeq_basic hP0 hCl0 ds hds_ok
  obtain ⟨hDig_par, hDisj_par, hOld_par⟩ := P_0.addParallelSeq_faces hP0 hCl0 ds hds_ok
  have hm_par' : P_par.m = P_0.m + ds.length := hm_par
  have hls_lt0 : ∀ d ∈ ls, d < 2 * P_0.m := fun d hd => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact (bufDart_spec hP0 (hP0_n ▸ (hc10_match p hp).2.2.1)).1
  have hls_lt_par : ∀ d ∈ ls, d < 2 * P_par.m := fun d hd => by have := hls_lt0 d hd; wr_omega
  obtain ⟨hPfin, hClfin, hχfin, hn_fin, hm_fin, hends_fin, horig_fin, _⟩ :=
    P_par.addLoopSeq_basic hPpar hClpar ls hls_lt_par
  have hm_fin' : P_fin.m = P_par.m + ls.length := hm_fin
  obtain ⟨hMono_fin, hDisj_mono, hOld_fin⟩ := P_par.addLoopSeq_faces hPpar hClpar ls hls_lt_par
  have hPfin_n : P_fin.n = nB := hn_fin.trans (hn_par.trans hP0_n)
  -- `R.map` is a valid sphere `NodeMap` whose nodes are precisely `B` and every flag is labeled.
  let nmFin : NodeMap := P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)
  have hR_map_v : nmFin.IsValid := P_fin.toNodeMap_isValid hPfin hClfin fun u hu v hv a ha hb => by
    have hu' : u < nB := hPfin_n ▸ hu
    have hv' : v < nB := hPfin_n ▸ hv
    simp only [hu', hv', ↓reduceIte, Option.some.injEq] at ha hb
    rw [← hvNew_vOld u hu', ← hvNew_vOld v hv', ha, hb]
  have hR_lab_sv : ∀ {x y : Fin nmFin.F}, nmFin.SameVertex x y → nmFin.lab x = nmFin.lab y := by
    intro x y h
    exact congrArg (Quot.lift nmFin.lab fun a b hab => by
      rcases hab with rfl | rfl
      · exact (hR_map_v.2.1 a).1.symm
      · exact (hR_map_v.2.1 a).2.symm) h
  have hR_map_χ : nmFin.eulerChar = 2 := hχfin.trans (hχpar.trans hχ0)
  have hR_lab_eq : ∀ z : Fin P_fin.toMap.F, nmFin.lab z = some (vOld (P_fin.origin (z.1 / 2))) := fun z => by
    have hzd : z.1 / 2 < 2 * P_fin.m := by have := z.2; change z.1 < 4 * P_fin.m at this; wr_omega
    have ho : P_fin.origin (z.1 / 2) < nB := hPfin_n ▸ P_fin.origin_lt hPfin hzd
    change (if P_fin.origin (z.1 / 2) < nB then some (vOld (P_fin.origin (z.1 / 2))) else none) = _
    simp [ho]
  have hR_nodes : ∀ v, nmFin.IsNode v ↔ v ∈ B := by
    intro v; constructor
    · rintro ⟨z, hz⟩
      rw [hR_lab_eq z] at hz
      have hzd : z.1 / 2 < 2 * P_fin.m := by have := z.2; change z.1 < 4 * P_fin.m at this; wr_omega
      have ho : P_fin.origin (z.1 / 2) < nB := hPfin_n ▸ P_fin.origin_lt hPfin hzd
      rw [← Option.some.inj hz]; exact hvOld_mem _ ho
    · intro hvB
      obtain ⟨iu, hu_old⟩ := hvOld_vNew v hvB
      have iu_fin : vNew v < P_fin.n := hPfin_n.symm ▸ iu
      have hdeg := hPfin.deg_pos (vNew v) iu_fin
      wr_set d := (P_fin.rot.getD (vNew v) [])[0]'hdeg
      have hd_lt := (hPfin.rot_mem (vNew v) iu_fin d (List.getElem_mem hdeg)).1
      have hd_o := (hPfin.rot_mem (vNew v) iu_fin d (List.getElem_mem hdeg)).2
      refine ⟨⟨2 * d, by change 2 * d < 4 * P_fin.m; wr_omega⟩, ?_⟩
      exact (hR_lab_eq ⟨2 * d, by change 2 * d < 4 * P_fin.m; wr_omega⟩).trans
        (by dsimp only; rw [show 2 * d / 2 = d by wr_omega, hd_o, hu_old])
  -- Helper: `P_par` lift `ent z` of even flags `⟨2 * z⟩` of `P_0`.
  let ent : ∀ z < 2 * P_0.m, Fin P_par.toMap.F := fun z hz =>
    ⟨2 * PosRot.parEnter P_0.m ds z, by
      change 2 * PosRot.parEnter P_0.m ds z < 4 * P_par.m
      have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz; wr_omega⟩
  have hent_iter : ∀ k z (hz : z < 2 * P_0.m),
      ∃ zk, ∃ (hzk : zk < 2 * P_0.m),
        P_0.toMap.faceStep^[k] ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ = ⟨2 * zk, by dsimp [PosRot.toMap]; wr_omega⟩ ∧
        P_par.toMap.faceStep^[k] (ent z hz) = ent zk hzk := by
    intro k; induction k with
    | zero => intro z hz; exact ⟨z, hz, rfl, rfl⟩
    | succ k ih =>
      intro z hz
      obtain ⟨zk, hzk, h1, h2⟩ := ih z hz
      refine ⟨P_0.nextDart (twin zk), P_0.nextDart_lt hP0 (twin_lt hzk), ?_, ?_⟩
      · rw [Function.iterate_succ_apply', h1, P_0.toMap_faceStep_even hP0 zk hzk]
      · rw [Function.iterate_succ_apply', h2]; exact (hOld_par zk hzk).2.1
  have hent_inj : ∀ z₁ (hz₁ : z₁ < 2 * P_0.m) z₂ (hz₂ : z₂ < 2 * P_0.m),
      ent z₁ hz₁ = ent z₂ hz₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hpe : PosRot.parEnter P_0.m ds z₁ = PosRot.parEnter P_0.m ds z₂ := by
      have := congrArg Fin.val hEq; dsimp [ent] at this; wr_omega
    have hinv : ∀ (l : List ℕ) (a b : ℕ), a < 2 * P_0.m → b < 2 * P_0.m →
        PosRot.parEnter P_0.m l a = PosRot.parEnter P_0.m l b → a = b := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro a b _ _ h; exact h
      | append_singleton l d0 ihl =>
        intro a b ha hb h
        rw [PosRot.parEnter_concat, PosRot.parEnter_concat] at h
        have hlt_a := PosRot.parEnter_lt (m0 := P_0.m) (ds := l) ha
        have hlt_b := PosRot.parEnter_lt (m0 := P_0.m) (ds := l) hb
        split_ifs at h with h1 h2
        · exact ihl a b ha hb (h1.trans h2.symm)
        · wr_omega
        · wr_omega
        · exact ihl a b ha hb h
    exact hinv ds z₁ z₂ hz₁ hz₂ hpe
  have hent_fl : ∀ z (hz : z < 2 * P_0.m),
      P_par.toMap.faceLength (ent z hz) = P_0.toMap.faceLength ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ := by
    intro z hz
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro k
    obtain ⟨zk, hzk, h1, h2⟩ := hent_iter k z hz
    change P_par.toMap.faceStep^[k] (ent z hz) = ent z hz ↔ P_0.toMap.faceStep^[k] ⟨2 * z, _⟩ = ⟨2 * z, _⟩
    rw [h1, h2]
    constructor
    · intro h; exact Fin.ext (by have := hent_inj _ hzk _ hz h; dsimp only; wr_omega)
    · intro h; have hzEq : zk = z := by have := congrArg Fin.val h; dsimp at this; wr_omega
      subst hzEq; rfl
  have hent_sameFace_iff : ∀ z₁ (hz₁ : z₁ < 2 * P_0.m) z₂ (hz₂ : z₂ < 2 * P_0.m),
      P_par.toMap.SameFace (ent z₁ hz₁) (ent z₂ hz₂) ↔
      P_0.toMap.SameFace ⟨2 * z₁, by dsimp [PosRot.toMap]; wr_omega⟩ ⟨2 * z₂, by dsimp [PosRot.toMap]; wr_omega⟩ := by
    have hodd_step : ∀ (Q : PosRot) (hQ : Q.IsValid) (w : Fin Q.toMap.F),
        w.1 % 2 = 1 → (Q.toMap.faceStep w).1 % 2 = 1 := by
      intro Q hQ w hw
      have hltw : w.1 / 2 < 2 * Q.m := by have := w.2; dsimp [PosRot.toMap] at *; wr_omega
      have hw' : w = ⟨2 * (w.1 / 2) + 1, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
      have ht0w : Q.toMap.t0 w = ⟨2 * twin (w.1 / 2), by dsimp [PosRot.toMap]; have := twin_lt hltw; wr_omega⟩ := by
        conv_lhs => rw [hw']; exact Q.toMap_t0_odd _ hltw
      change (Q.toMap.t1 (Q.toMap.t0 w)).1 % 2 = 1
      rw [ht0w, Q.toMap_t1_even hQ _ (twin_lt hltw)]; dsimp only; wr_omega
    have hodd_iter : ∀ (Q : PosRot) (hQ : Q.IsValid) (z : Fin Q.toMap.F), z.1 % 2 = 0 →
        ∀ k, (Q.toMap.faceStep^[k] (Q.toMap.t0 z)).1 % 2 = 1 := by
      intro Q hQ z hz k
      induction k with
      | zero => dsimp [PosRot.toMap]; wr_omega
      | succ k ihk => rw [Function.iterate_succ_apply']; exact hodd_step Q hQ _ ihk
    intro z₁ hz₁ z₂ hz₂
    constructor
    · intro hsf
      rcases (hClpar.sameFace_iff_orbits).mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨zk, hzk, h1, h2⟩ := hent_iter k z₁ hz₁
        change P_par.toMap.faceStep^[k] (ent z₁ hz₁) = ent z₂ hz₂ at hk
        rw [h2] at hk
        have hzEq := hent_inj _ hzk _ hz₂ hk
        subst hzEq; rw [← h1]; exact P_0.toMap.sameFace_faceStep_iterate _ k
      · have hmod := hodd_iter P_par hPpar (ent z₁ hz₁) (by dsimp [ent]; wr_omega) k
        change P_par.toMap.faceStep^[k] (P_par.toMap.t0 (ent z₁ hz₁)) = ent z₂ hz₂ at hk
        rw [hk] at hmod; dsimp [ent] at hmod; wr_omega
    · intro hsf
      rcases (hCl0.sameFace_iff_orbits).mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨zk, hzk, h1, h2⟩ := hent_iter k z₁ hz₁
        rw [h1] at hk
        have hzEq : zk = z₂ := by have := congrArg Fin.val hk; dsimp at this; wr_omega
        subst hzEq; rw [← h2]; exact P_par.toMap.sameFace_faceStep_iterate _ k
      · have hmod := hodd_iter P_0 hP0 ⟨2 * z₁, by dsimp [PosRot.toMap]; wr_omega⟩ (by dsimp only; wr_omega) k
        rw [hk] at hmod; dsimp at hmod; wr_omega
  have hls_in_buf : ∀ (d : ℕ) (hd : d ∈ ls),
      ∃ u, ∃ (_ : u < nB),
        P_par.toMap.SameFace ⟨4 * (P_0.m + (plan.cells2.length + u)), by change 4 * (P_0.m + (plan.cells2.length + u)) < 4 * P_par.m; wr_omega⟩
          ⟨2 * twin d, by change 2 * twin d < 4 * P_par.m; have := twin_lt (hls_lt_par d hd); wr_omega⟩ := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    have hu : p.2 < nB := (hc10_match p hp).2.2.1
    refine ⟨p.2, hu, ?_⟩
    let idx : Fin ds.length := ⟨plan.cells2.length + p.2, by rw [hds_len]; wr_omega⟩
    have hget : ds[idx] = bufDart P_0 p.2 := by
      have hlen_m : (plan.cells2.map Prod.snd).length = plan.cells2.length := List.length_map _
      have hge : (plan.cells2.map Prod.snd).length ≤ plan.cells2.length + p.2 := by wr_omega
      have hlt_app : plan.cells2.length + p.2 < (plan.cells2.map Prod.snd ++ (List.range nB).map (bufDart P_0)).length := by
        simp; wr_omega
      have h1 : ds[idx] = (plan.cells2.map Prod.snd ++ (List.range nB).map (bufDart P_0))[plan.cells2.length + p.2]'hlt_app := rfl
      refine h1.trans ?_
      rw [List.getElem_append_right hge, List.getElem_map, List.getElem_range]
      simp [hlen_m]
    have hlast : ∀ j : Fin ds.length, idx.1 < j.1 → ds[j] ≠ ds[idx] := by
      intro j hij hEq
      rw [hget] at hEq
      have hj_ge : plan.cells2.length ≤ j.1 := by dsimp [idx] at hij; wr_omega
      have hsub : j.1 - plan.cells2.length < nB := by have := j.2; wr_omega
      have hget_j : ds[j] = bufDart P_0 (j.1 - plan.cells2.length) := by
        have hlen_m : (plan.cells2.map Prod.snd).length = plan.cells2.length := List.length_map _
        have hge : (plan.cells2.map Prod.snd).length ≤ j.1 := by wr_omega
        have hlt_app : j.1 < (plan.cells2.map Prod.snd ++ (List.range nB).map (bufDart P_0)).length := by
          simp; wr_omega
        have h1 : ds[j] = (plan.cells2.map Prod.snd ++ (List.range nB).map (bufDart P_0))[j.1]'hlt_app := rfl
        refine h1.trans ?_
        rw [List.getElem_append_right hge, List.getElem_map, List.getElem_range]
        simp [hlen_m]
      rw [hget_j] at hEq
      have ho := (bufDart_spec hP0 (hP0_n ▸ hsub)).2.symm.trans
        ((congrArg P_0.origin hEq).trans (bufDart_spec hP0 (hP0_n ▸ hu)).2)
      dsimp [idx] at hij; wr_omega
    have hsf := (hDig_par idx).2.2.2 hlast
    have hfin : (⟨2 * twin ds[idx], by change 2 * twin ds[idx] < 4 * P_par.m; have := twin_lt (hds_ok (ds[idx]) (List.getElem_mem idx.2)).1; wr_omega⟩ : Fin P_par.toMap.F) =
        ⟨2 * twin (bufDart P_0 p.2), by change 2 * twin (bufDart P_0 p.2) < 4 * P_par.m; have := twin_lt (hls_lt_par _ hd); wr_omega⟩ :=
      Fin.ext (by dsimp only; rw [hget])
    exact hfin ▸ hsf
  have hent_avoid_ls : ∀ z (hz : z < 2 * P_0.m) (d : ℕ) (hd : d ∈ ls),
      ¬ P_par.toMap.SameFace ⟨2 * twin d, by change 2 * twin d < 4 * P_par.m; have := twin_lt (hls_lt_par d hd); wr_omega⟩ (ent z hz) := by
    intro z hz d hd hsf
    obtain ⟨u, hu, hbuf⟩ := hls_in_buf d hd
    exact (hOld_par z hz).2.2 ⟨plan.cells2.length + u, by rw [hds_len]; wr_omega⟩ (hbuf.trans hsf)
  have hdig2_avoid_ls : ∀ i (hi : i < plan.cells2.length) (d : ℕ) (hd : d ∈ ls),
      ¬ P_par.toMap.SameFace ⟨2 * twin d, by change 2 * twin d < 4 * P_par.m; have := twin_lt (hls_lt_par d hd); wr_omega⟩
        ⟨4 * (P_0.m + i), by change 4 * (P_0.m + i) < 4 * P_par.m; wr_omega⟩ := by
    intro i hi d hd hsf
    obtain ⟨u, hu, hbuf⟩ := hls_in_buf d hd
    have hne : (⟨plan.cells2.length + u, by rw [hds_len]; wr_omega⟩ : Fin ds.length) ≠
        ⟨i, by rw [hds_len]; wr_omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; wr_omega
    exact hDisj_par _ _ hne (hbuf.trans hsf)
  let embFin : Fin P_par.toMap.F → Fin P_fin.toMap.F := fun w =>
    ⟨w.1, by have := w.2; change w.1 < 4 * P_par.m at this; change w.1 < 4 * P_fin.m; wr_omega⟩
  -- Step 1: Outer face `R.outer` in `P_fin` (via `diskOutput_outer_spec`)!
  let z_out0 : ℕ := if isEven then d_0 else P_0.nextDart d_0
  have hz_out0_lt : z_out0 < 2 * P_0.m := by
    dsimp [z_out0]; split_ifs
    · exact hd_0
    · exact P_0.nextDart_lt hP0 hd_0
  let f_out_par_ev : Fin P_par.toMap.F := ent z_out0 hz_out0_lt
  have hOld_fin_out := hOld_fin f_out_par_ev (hent_avoid_ls z_out0 hz_out0_lt)
  obtain ⟨houter_lt, houter_len, houter_sf, houter_lab⟩ :=
    diskOutput_outer_spec hΩ4 hP0 hCl0 hd_0 hf_out0_len hPfin hClfin hm_par' hm_fin' rfl
      horig_fin (fun z hz => (hOld_par z hz).1) hent_iter hent_fl hR_lab_sv hR_lab_eq
      ⟨hOld_fin_out.1, hOld_fin_out.2.1⟩
  have houter_spec :
      P_fin.toMap.faceLength ⟨R.outer, houter_lt⟩ = S.sites.length ∧
      P_fin.toMap.SameFace ⟨R.outer, houter_lt⟩ (embFin f_out_par_ev) ∧
      ∀ i : Fin S.sites.length,
        R.map.lab (P_fin.toMap.faceStep^[i.1] ⟨R.outer, houter_lt⟩) = some S.sites[i] :=
    ⟨houter_len, houter_sf, houter_lab⟩
  let rawCells : List Cell := plan.cells3.map Prod.fst ++ plan.cells2.map Prod.fst ++ plan.cells10.map Prod.fst
  have hlen_cells : R.cells.length = rawCells.length := by
    simp [R, diskOutputRendition, diskOutputCells, rawCells]
  have hcells_same_data : ∀ (i : ℕ) (hi : i < R.cells.length),
      let hi' : i < rawCells.length := hlen_cells ▸ hi
      (R.cells[i]'hi).ports = (rawCells[i]'hi').ports ∧
      (R.cells[i]'hi).verts = (rawCells[i]'hi').verts ∧
      (R.cells[i]'hi).edges = (rawCells[i]'hi').edges := by
    intro i hi
    have h1 : R.cells.map (fun c => (c.ports, c.verts, c.edges)) =
        rawCells.map (fun c => (c.ports, c.verts, c.edges)) := by
      simp only [R, diskOutputRendition, diskOutputCells, rawCells, List.map_append, List.map_map]
      refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
      · refine List.ext_getElem (by simp) fun j hj _ => ?_; simp
      · refine List.ext_getElem (by simp) fun j hj _ => ?_; simp [List.getElem_zipIdx]
      · refine List.ext_getElem (by simp) fun j hj _ => ?_; simp [List.getElem_zipIdx]
    have hget := congrArg (fun l => l[i]?) h1
    have hget' : (R.cells.map (fun c => (c.ports, c.verts, c.edges)))[i]'(by simp; exact hi) =
        (rawCells.map (fun c => (c.ports, c.verts, c.edges)))[i]'(by simp; exact hlen_cells ▸ hi) := by
      simpa [List.getElem?_eq_getElem, hi, hlen_cells ▸ hi] using hget
    simp only [List.getElem_map, Prod.mk.injEq] at hget'
    exact ⟨hget'.1, hget'.2.1, hget'.2.2⟩
  have hcell_tag : ∀ idx : Fin R.cells.length,
      (∃ i3 : Fin plan.cells3.length, idx.1 = i3.1 ∧
        R.cells[idx] = { plan.cells3[i3].1 with face := 2 * PosRot.parEnter P_0.m ds plan.cells3[i3].2 }) ∨
      (∃ i2 : Fin plan.cells2.length, idx.1 = plan.cells3.length + i2.1 ∧
        R.cells[idx] = { plan.cells2[i2].1 with face := 4 * (P_0.m + i2.1) }) ∨
      (∃ i10 : Fin plan.cells10.length, idx.1 = plan.cells3.length + plan.cells2.length + i10.1 ∧
        R.cells[idx] = { plan.cells10[i10].1 with face := 4 * (P_0.m + ds.length + i10.1) + 2 }) := by
    intro idx
    by_cases h1 : idx.1 < plan.cells3.length
    · refine Or.inl ⟨⟨idx.1, h1⟩, rfl, ?_⟩
      change (diskOutputCells P_0 nB plan)[idx.1]'idx.2 = _
      simp only [diskOutputCells]
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; exact h1)]
      simp [ds]
    · by_cases h2 : idx.1 < plan.cells3.length + plan.cells2.length
      · refine Or.inr (Or.inl ⟨⟨idx.1 - plan.cells3.length, by wr_omega⟩, by dsimp; wr_omega, ?_⟩)
        change (diskOutputCells P_0 nB plan)[idx.1]'idx.2 = _
        simp only [diskOutputCells]
        rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
        simp [List.getElem_zipIdx]
      · refine Or.inr (Or.inr ⟨⟨idx.1 - (plan.cells3.length + plan.cells2.length), by
            have := idx.2; have hlen := hlen_cells; simp [rawCells] at hlen; wr_omega⟩, by dsimp; wr_omega, ?_⟩)
        change (diskOutputCells P_0 nB plan)[idx.1]'idx.2 = _
        simp only [diskOutputCells]
        rw [List.getElem_append_right (by simp; wr_omega)]
        simp [ds, List.getElem_zipIdx]
  have hcell_face_props : ∀ idx : Fin R.cells.length,
      ∃ hf : R.cells[idx].face < P_fin.toMap.F,
        R.cells[idx].ports.length ≤ 3 ∧
        R.cells[idx].ports.Nodup ∧
        (P_fin.toNodeMap (fun u => if u < nB then some (vOld u) else none)).AppearsAround
          ⟨R.cells[idx].face, hf⟩ R.cells[idx].ports ∧
        ¬ P_fin.toMap.SameFace ⟨R.cells[idx].face, hf⟩ ⟨R.outer, houter_lt⟩ ∧
        (R.cells[idx].ports.length = 3 → P_fin.toMap.faceLength ⟨R.cells[idx].face, hf⟩ = 3) ∧
        (R.cells[idx].ports.length = 2 → P_fin.toMap.faceLength ⟨R.cells[idx].face, hf⟩ = 2) := by
    intro idx
    rcases hcell_tag idx with ⟨i3, _, hc_eq⟩ | ⟨i2, _, hc_eq⟩ | ⟨i10, _, hc_eq⟩
    · obtain ⟨hplen, hpnd, hz3, hfl3, hnot_out3, hlab3⟩ := hc3_match plan.cells3[i3] (List.getElem_mem i3.2)
      have hunt := hOld_fin (ent plan.cells3[i3].2 hz3) (hent_avoid_ls _ hz3)
      have hp := diskOutput_cell3_prop (P_fin := P_fin) hP0 hd_0 hm_par' (by rw [hm_fin']; wr_omega) horig_fin hR_lab_eq
        (fun z hz => (hOld_par z hz).1) hz3 hplen hpnd hfl3 hnot_out3 hlab3
        hent_iter (hent_fl _ hz3) rfl hz_out0_lt (hent_sameFace_iff _ hz3 _ hz_out0_lt)
        hunt.1 hunt.2.1 (hunt.2.2.2 f_out_par_ev) houter_lt houter_spec.2.1
      have hf_lt : R.cells[idx].face < P_fin.toMap.F := by
        rw [hc_eq]; change 2 * PosRot.parEnter P_0.m ds plan.cells3[i3].2 < 4 * P_fin.m
        have := PosRot.parEnter_lt (m0 := P_0.m) (ds := ds) hz3; wr_omega
      have hfin : (⟨R.cells[idx].face, hf_lt⟩ : Fin P_fin.toMap.F) = embFin (ent plan.cells3[i3].2 hz3) :=
        Fin.ext (by dsimp only [embFin, ent]; rw [hc_eq])
      have hpl : R.cells[idx].ports = plan.cells3[i3].1.ports := by rw [hc_eq]
      exact ⟨hf_lt, by rw [hpl]; exact hp.1, by rw [hpl]; exact hp.2.1,
        hpl.symm ▸ hfin.symm ▸ hp.2.2.1,
        by rw [hfin]; exact hp.2.2.2.1,
        fun _ => by rw [hfin]; exact hp.2.2.2.2, fun h2 => by rw [hpl] at h2; wr_omega⟩
    · obtain ⟨hplen, hpnd, hd2, ho2, ht2⟩ := hc2_match plan.cells2[i2] (List.getElem_mem i2.2)
      have hi2_ds : i2.1 < ds.length := by rw [hds_len]; wr_omega
      have hget_ds : ds[i2.1]'hi2_ds = plan.cells2[i2].2 := by
        have hlt2 : i2.1 < (plan.cells2.map Prod.snd).length := by simp
        exact (List.getElem_append_left (as := plan.cells2.map Prod.snd) (bs := (List.range nB).map (bufDart P_0)) hlt2).trans
          (by simp)
      have hdig := hDig_par ⟨i2.1, hi2_ds⟩
      have hunt := hOld_fin ⟨4 * (P_0.m + i2.1), by change 4 * (P_0.m + i2.1) < 4 * P_par.m; wr_omega⟩
        (hdig2_avoid_ls i2.1 i2.2)
      have hp := diskOutput_cell2_prop (P_fin := P_fin) hm_par' (by rw [hm_fin']; wr_omega) horig_fin hR_lab_eq hi2_ds hplen hpnd
        (by rw [hget_ds]; exact ho2) (by rw [hget_ds]; exact ht2)
        hdig.1 hdig.2.1 hdig.2.2.1 hz_out0_lt ((hOld_par z_out0 hz_out0_lt).2.2 ⟨i2.1, hi2_ds⟩)
        hunt.1 hunt.2.1 (hunt.2.2.2 f_out_par_ev) houter_lt houter_spec.2.1
      have hf_lt : R.cells[idx].face < P_fin.toMap.F := by
        rw [hc_eq]; change 4 * (P_0.m + i2.1) < 4 * P_fin.m; wr_omega
      have hfin : (⟨R.cells[idx].face, hf_lt⟩ : Fin P_fin.toMap.F) =
          ⟨4 * (P_0.m + i2.1), by change 4 * (P_0.m + i2.1) < 4 * P_fin.m; wr_omega⟩ :=
        Fin.ext (by dsimp only; rw [hc_eq])
      have hpl : R.cells[idx].ports = plan.cells2[i2].1.ports := by rw [hc_eq]
      exact ⟨hf_lt, by rw [hpl]; exact hp.1, by rw [hpl]; exact hp.2.1,
        hpl.symm ▸ hfin.symm ▸ hp.2.2.1,
        by rw [hfin]; exact hp.2.2.2.1,
        fun h3 => by rw [hpl] at h3; wr_omega, fun _ => by rw [hfin]; exact hp.2.2.2.2⟩
    · obtain ⟨hplen, hpnd, hu10, hlab10⟩ := hc10_match plan.cells10[i10] (List.getElem_mem i10.2)
      have hi10_ls : i10.1 < ls.length := by rw [hls_len]; exact i10.2
      have hget_ls : ls[i10.1]'hi10_ls = bufDart P_0 plan.cells10[i10].2 := by
        simp only [ls, diskLoopDarts, List.getElem_map]; rfl
      have hmono := hMono_fin ⟨i10.1, hi10_ls⟩
      have hi10_lt : 4 * (P_par.m + i10.1) + 2 < P_fin.toMap.F := by
        change 4 * (P_par.m + i10.1) + 2 < 4 * P_fin.m; wr_omega
      have hp := diskOutput_cell10_prop (P_fin := P_fin) hP0 hP0_n hm_par' (by rw [hm_fin']; wr_omega) horig_par hR_lab_eq
        hi10_lt hplen hpnd hu10 hlab10 hmono.1 (hmono.2.trans (congrArg P_par.origin hget_ls))
        hz_out0_lt (hOld_fin_out.2.2.1 ⟨i10.1, hi10_ls⟩) houter_lt houter_spec.2.1
      have hf_lt : R.cells[idx].face < P_fin.toMap.F := by
        rw [hc_eq]; change 4 * (P_0.m + ds.length + i10.1) + 2 < 4 * P_fin.m; wr_omega
      have hfin : (⟨R.cells[idx].face, hf_lt⟩ : Fin P_fin.toMap.F) = ⟨4 * (P_par.m + i10.1) + 2, hi10_lt⟩ :=
        Fin.ext (by dsimp only; rw [hc_eq]; dsimp; wr_omega)
      have hpl : R.cells[idx].ports = plan.cells10[i10].1.ports := by rw [hc_eq]
      exact ⟨hf_lt, by rw [hpl]; exact hp.1, by rw [hpl]; exact hp.2.1,
        hpl.symm ▸ hfin.symm ▸ hp.2.2.1,
        by rw [hfin]; exact hp.2.2.2,
        fun h3 => by rw [hpl] at h3; wr_omega, fun h2 => by rw [hpl] at h2; wr_omega⟩
  have hcells_disj_faces : ∀ i j : Fin R.cells.length, i ≠ j →
      ∀ (hi : R.cells[i].face < P_fin.toMap.F) (hj : R.cells[j].face < P_fin.toMap.F),
        ¬ P_fin.toMap.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩ := by
    intro i j hij hi hj hsf
    rcases hcell_tag i with ⟨i3, hi_eq, hci⟩ | ⟨i2, hi_eq, hci⟩ | ⟨i10, hi_eq, hci⟩ <;>
    rcases hcell_tag j with ⟨j3, hj_eq, hcj⟩ | ⟨j2, hj_eq, hcj⟩ | ⟨j10, hj_eq, hcj⟩
    · have hne3 : i3 ≠ j3 := fun h => hij (Fin.ext (by wr_omega))
      have hz3i := (hc3_match plan.cells3[i3] (List.getElem_mem i3.2)).2.2.choose
      have hz3j := (hc3_match plan.cells3[j3] (List.getElem_mem j3.2)).2.2.choose
      have hfi : (⟨R.cells[i].face, hi⟩ : Fin P_fin.toMap.F) = embFin (ent plan.cells3[i3].2 hz3i) :=
        Fin.ext (by dsimp only [embFin, ent]; rw [hci])
      have hfj : (⟨R.cells[j].face, hj⟩ : Fin P_fin.toMap.F) = embFin (ent plan.cells3[j3].2 hz3j) :=
        Fin.ext (by dsimp only [embFin, ent]; rw [hcj])
      rw [hfi, hfj] at hsf
      have hunt := hOld_fin (ent plan.cells3[i3].2 hz3i) (hent_avoid_ls _ hz3i)
      exact hc3_disj i3 j3 hne3 ((hent_sameFace_iff _ hz3i _ hz3j).mp ((hunt.2.2.2 _).mp hsf))
    · have hz3i := (hc3_match plan.cells3[i3] (List.getElem_mem i3.2)).2.2.choose
      have hfi : (⟨R.cells[i].face, hi⟩ : Fin P_fin.toMap.F) = embFin (ent plan.cells3[i3].2 hz3i) :=
        Fin.ext (by dsimp only [embFin, ent]; rw [hci])
      have hfj : (⟨R.cells[j].face, hj⟩ : Fin P_fin.toMap.F) =
          embFin ⟨4 * (P_0.m + j2.1), by change 4 * (P_0.m + j2.1) < 4 * P_par.m; rw [hm_par', hds_len]; wr_omega⟩ :=
        Fin.ext (by dsimp only [embFin]; rw [hcj])
      rw [hfi, hfj] at hsf
      have hunt := hOld_fin (ent plan.cells3[i3].2 hz3i) (hent_avoid_ls _ hz3i)
      exact (hOld_par _ hz3i).2.2 ⟨j2.1, by rw [hds_len]; wr_omega⟩ ((hunt.2.2.2 _).mp hsf).symm
    · have hz3i := (hc3_match plan.cells3[i3] (List.getElem_mem i3.2)).2.2.choose
      have hfi : (⟨R.cells[i].face, hi⟩ : Fin P_fin.toMap.F) = embFin (ent plan.cells3[i3].2 hz3i) :=
        Fin.ext (by dsimp only [embFin, ent]; rw [hci])
      have hfj : (⟨R.cells[j].face, hj⟩ : Fin P_fin.toMap.F) =
          ⟨4 * (P_par.m + j10.1) + 2, by change 4 * (P_par.m + j10.1) + 2 < 4 * P_fin.m; rw [hm_fin', hls_len]; wr_omega⟩ :=
        Fin.ext (by dsimp only; rw [hcj]; dsimp; wr_omega)
      rw [hfi, hfj] at hsf
      have hunt := hOld_fin (ent plan.cells3[i3].2 hz3i) (hent_avoid_ls _ hz3i)
      exact hunt.2.2.1 ⟨j10.1, by rw [hls_len]; exact j10.2⟩ hsf.symm
    · have hz3j := (hc3_match plan.cells3[j3] (List.getElem_mem j3.2)).2.2.choose
      have hfi : (⟨R.cells[i].face, hi⟩ : Fin P_fin.toMap.F) =
          embFin ⟨4 * (P_0.m + i2.1), by change 4 * (P_0.m + i2.1) < 4 * P_par.m; rw [hm_par', hds_len]; wr_omega⟩ :=
        Fin.ext (by dsimp only [embFin]; rw [hci])
      have hfj : (⟨R.cells[j].face, hj⟩ : Fin P_fin.toMap.F) = embFin (ent plan.cells3[j3].2 hz3j) :=
        Fin.ext (by dsimp only [embFin, ent]; rw [hcj])
      rw [hfi, hfj] at hsf
      have hunt := hOld_fin (ent plan.cells3[j3].2 hz3j) (hent_avoid_ls _ hz3j)
      exact (hOld_par _ hz3j).2.2 ⟨i2.1, by rw [hds_len]; wr_omega⟩ ((hunt.2.2.2 _).mp hsf.symm).symm
    · have hne2 : (⟨i2.1, by rw [hds_len]; wr_omega⟩ : Fin ds.length) ≠
          ⟨j2.1, by rw [hds_len]; wr_omega⟩ := fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; wr_omega))
      have hfi : (⟨R.cells[i].face, hi⟩ : Fin P_fin.toMap.F) =
          embFin ⟨4 * (P_0.m + i2.1), by change 4 * (P_0.m + i2.1) < 4 * P_par.m; rw [hm_par', hds_len]; wr_omega⟩ :=
        Fin.ext (by dsimp only [embFin]; rw [hci])
      have hfj : (⟨R.cells[j].face, hj⟩ : Fin P_fin.toMap.F) =
          embFin ⟨4 * (P_0.m + j2.1), by change 4 * (P_0.m + j2.1) < 4 * P_par.m; rw [hm_par', hds_len]; wr_omega⟩ :=
        Fin.ext (by dsimp only [embFin]; rw [hcj])
      rw [hfi, hfj] at hsf
      have hunt := hOld_fin ⟨4 * (P_0.m + i2.1), by change 4 * (P_0.m + i2.1) < 4 * P_par.m; rw [hm_par', hds_len]; wr_omega⟩
        (hdig2_avoid_ls i2.1 i2.2)
      exact hDisj_par _ _ hne2 ((hunt.2.2.2 _).mp hsf)
    · have hfi : (⟨R.cells[i].face, hi⟩ : Fin P_fin.toMap.F) =
          embFin ⟨4 * (P_0.m + i2.1), by change 4 * (P_0.m + i2.1) < 4 * P_par.m; rw [hm_par', hds_len]; wr_omega⟩ :=
        Fin.ext (by dsimp only [embFin]; rw [hci])
      have hfj : (⟨R.cells[j].face, hj⟩ : Fin P_fin.toMap.F) =
          ⟨4 * (P_par.m + j10.1) + 2, by change 4 * (P_par.m + j10.1) + 2 < 4 * P_fin.m; rw [hm_fin', hls_len]; wr_omega⟩ :=
        Fin.ext (by dsimp only; rw [hcj]; dsimp; wr_omega)
      rw [hfi, hfj] at hsf
      have hunt := hOld_fin ⟨4 * (P_0.m + i2.1), by change 4 * (P_0.m + i2.1) < 4 * P_par.m; rw [hm_par', hds_len]; wr_omega⟩
        (hdig2_avoid_ls i2.1 i2.2)
      exact hunt.2.2.1 ⟨j10.1, by rw [hls_len]; exact j10.2⟩ hsf.symm
    · have hz3j := (hc3_match plan.cells3[j3] (List.getElem_mem j3.2)).2.2.choose
      have hfi : (⟨R.cells[i].face, hi⟩ : Fin P_fin.toMap.F) =
          ⟨4 * (P_par.m + i10.1) + 2, by change 4 * (P_par.m + i10.1) + 2 < 4 * P_fin.m; rw [hm_fin', hls_len]; wr_omega⟩ :=
        Fin.ext (by dsimp only; rw [hci]; dsimp; wr_omega)
      have hfj : (⟨R.cells[j].face, hj⟩ : Fin P_fin.toMap.F) = embFin (ent plan.cells3[j3].2 hz3j) :=
        Fin.ext (by dsimp only [embFin, ent]; rw [hcj])
      rw [hfi, hfj] at hsf
      have hunt := hOld_fin (ent plan.cells3[j3].2 hz3j) (hent_avoid_ls _ hz3j)
      exact hunt.2.2.1 ⟨i10.1, by rw [hls_len]; exact i10.2⟩ hsf
    · have hfi : (⟨R.cells[i].face, hi⟩ : Fin P_fin.toMap.F) =
          ⟨4 * (P_par.m + i10.1) + 2, by change 4 * (P_par.m + i10.1) + 2 < 4 * P_fin.m; rw [hm_fin', hls_len]; wr_omega⟩ :=
        Fin.ext (by dsimp only; rw [hci]; dsimp; wr_omega)
      have hfj : (⟨R.cells[j].face, hj⟩ : Fin P_fin.toMap.F) =
          embFin ⟨4 * (P_0.m + j2.1), by change 4 * (P_0.m + j2.1) < 4 * P_par.m; rw [hm_par', hds_len]; wr_omega⟩ :=
        Fin.ext (by dsimp only [embFin]; rw [hcj])
      rw [hfi, hfj] at hsf
      have hunt := hOld_fin ⟨4 * (P_0.m + j2.1), by change 4 * (P_0.m + j2.1) < 4 * P_par.m; rw [hm_par', hds_len]; wr_omega⟩
        (hdig2_avoid_ls j2.1 j2.2)
      exact hunt.2.2.1 ⟨i10.1, by rw [hls_len]; exact i10.2⟩ hsf
    · have hne10 : (⟨i10.1, by rw [hls_len]; exact i10.2⟩ : Fin ls.length) ≠
          ⟨j10.1, by rw [hls_len]; exact j10.2⟩ := fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; wr_omega))
      have hfi : (⟨R.cells[i].face, hi⟩ : Fin P_fin.toMap.F) =
          ⟨4 * (P_par.m + i10.1) + 2, by change 4 * (P_par.m + i10.1) + 2 < 4 * P_fin.m; rw [hm_fin', hls_len]; wr_omega⟩ :=
        Fin.ext (by dsimp only; rw [hci]; dsimp; wr_omega)
      have hfj : (⟨R.cells[j].face, hj⟩ : Fin P_fin.toMap.F) =
          ⟨4 * (P_par.m + j10.1) + 2, by change 4 * (P_par.m + j10.1) + 2 < 4 * P_fin.m; rw [hm_fin', hls_len]; wr_omega⟩ :=
        Fin.ext (by dsimp only; rw [hcj]; dsimp; wr_omega)
      rw [hfi, hfj] at hsf
      exact hDisj_mono _ _ hne10 hsf
  -- Transfer the combinatorial `hcells_ok` clauses from `rawCells` to `R.cells`.
  obtain ⟨hraw_c, hraw_epart, hraw_vpart, hraw_vdisj, hraw_cls, hraw_comp, hraw_true⟩ := hcells_ok
  have hmem_raw : ∀ c ∈ R.cells, ∃ c' ∈ rawCells, c.ports = c'.ports ∧ c.verts = c'.verts ∧ c.edges = c'.edges := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨rawCells[i]'(hlen_cells ▸ hi), List.getElem_mem _, hcells_same_data i hi⟩
  -- Step 3: Assemble `R.IsRendition S`, `R.IsOrdinary`, `DiskCellStructure S B R`, `IsDiskMap S B R`!
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `R.IsRendition S`
    refine ⟨hR_map_v, hR_map_χ, fun v hv => Finset.mem_range.mp (hB.2.1 ((hR_nodes v).mp hv)),
      ⟨houter_lt, ⟨⟨R.outer, houter_lt⟩, R.map.sameFace_refl _, fun i => i.1, fun _ _ h => h,
        fun i => by change i.1 < P_fin.toMap.faceLength ⟨R.outer, houter_lt⟩; rw [houter_spec.1]; exact i.2,
        houter_spec.2.2⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨hf, _, hpnd, happ, _, _, _⟩ := hcell_face_props ⟨i, hi⟩
      obtain ⟨hp, hv, _⟩ := hcells_same_data i hi
      obtain ⟨h1, h2, _, _⟩ := hraw_c _ (List.getElem_mem (hlen_cells ▸ hi))
      exact ⟨hpnd, fun v hvm => hv ▸ h1 v (hp ▸ hvm), fun v hvm => h2 v (hv ▸ hvm), hf, happ⟩
    · intro c hc hfc ho
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (hcell_face_props ⟨i, hi⟩).choose_spec.2.2.2.1
    · exact hcells_disj_faces
    · intro c hc e he
      obtain ⟨c', hc', _, hv, hce⟩ := hmem_raw c hc
      obtain ⟨hjm, h1, h2⟩ := (hraw_c c' hc').2.2.1 e (hce ▸ he)
      exact ⟨hjm, hv.symm ▸ h1, hv.symm ▸ h2⟩
    · intro e he
      obtain ⟨i, hi_mem, hi_uniq⟩ := hraw_epart e he
      refine ⟨⟨i.1, hlen_cells.symm ▸ i.2⟩, (hcells_same_data i.1 (hlen_cells.symm ▸ i.2)).2.2.symm ▸ hi_mem,
        fun j hj => ?_⟩
      have hj' := hi_uniq ⟨j.1, hlen_cells ▸ j.2⟩
        (by change e ∈ (rawCells[j.1]'_).edges; rw [← (hcells_same_data j.1 j.2).2.2]; exact hj)
      exact Fin.ext (by have := congrArg Fin.val hj'; simpa using this)
    · intro v hv
      rcases hraw_vpart v hv with hvB | ⟨c', hc', hvc'⟩
      · exact Or.inl ((hR_nodes v).mpr hvB)
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'
        exact Or.inr ⟨R.cells[i]'(hlen_cells.symm ▸ hi), List.getElem_mem _,
          (hcells_same_data i (hlen_cells.symm ▸ hi)).2.1.symm ▸ hvc'⟩
    · intro c hc v hvc hvN
      obtain ⟨c', hc', hp, hv, _⟩ := hmem_raw c hc
      exact hp.symm ▸ (hraw_c c' hc').2.2.2 v (hv ▸ hvc) ((hR_nodes v).mp hvN)
    · intro i j hij v hvi hvj
      have hne' : (⟨i.1, hlen_cells ▸ i.2⟩ : Fin rawCells.length) ≠ ⟨j.1, hlen_cells ▸ j.2⟩ :=
        fun h => hij (Fin.ext (by have := congrArg Fin.val h; simpa using this))
      exact (hR_nodes v).mpr (hraw_vdisj _ _ hne' v
        ((hcells_same_data i.1 i.2).2.1 ▸ hvi) ((hcells_same_data j.1 j.2).2.1 ▸ hvj))
  · -- `R.IsOrdinary`
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact (hcell_face_props ⟨i, hi⟩).choose_spec.1
  · -- `DiskCellStructure S B R`
    refine ⟨hR_nodes, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨c', hc', hp, hv, he⟩ := hmem_raw c hc
      rcases hraw_cls c' hc' with ⟨N, hN, hcg⟩ | ⟨e, he_ex, hta⟩
      · left; exact ⟨N, hN, by simpa [IsCompGroupCell, hp, hv, he] using hcg⟩
      · right; exact ⟨e, he_ex, by simpa [IsTrueAdjCell, hp, hv, he] using hta⟩
    · intro N hN
      obtain ⟨i, hi_cg, hi_uniq⟩ := hraw_comp N hN
      obtain ⟨hp, hv, he⟩ := hcells_same_data i.1 (hlen_cells.symm ▸ i.2)
      refine ⟨⟨i.1, hlen_cells.symm ▸ i.2⟩, by simpa [IsCompGroupCell, hp, hv, he, rawCells] using hi_cg, fun j hj => ?_⟩
      obtain ⟨hpj, hvj, hej⟩ := hcells_same_data j.1 j.2
      have hj' := hi_uniq ⟨j.1, hlen_cells ▸ j.2⟩ (by simpa [IsCompGroupCell, hpj, hvj, hej, rawCells] using hj)
      exact Fin.ext (by have := congrArg Fin.val hj'; simpa using this)
    · intro e he_ex
      obtain ⟨i, hi_ta, hi_uniq⟩ := hraw_true e he_ex
      obtain ⟨hp, hv, he⟩ := hcells_same_data i.1 (hlen_cells.symm ▸ i.2)
      refine ⟨⟨i.1, hlen_cells.symm ▸ i.2⟩, by simpa [IsTrueAdjCell, hp, hv, he, rawCells] using hi_ta, fun j hj => ?_⟩
      obtain ⟨hpj, hvj, hej⟩ := hcells_same_data j.1 j.2
      have hj' := hi_uniq ⟨j.1, hlen_cells ▸ j.2⟩ (by simpa [IsTrueAdjCell, hpj, hvj, hej, rawCells] using hj)
      exact Fin.ext (by have := congrArg Fin.val hj'; simpa using this)
  · -- `IsDiskMap S B R`
    refine ⟨fun z => by change (nmFin.lab z).isSome = true; rw [hR_lab_eq z]; rfl,
      ⟨houter_lt, houter_spec.1, houter_spec.2.2⟩,
      diskOutput_isDiskMap_edges hP0 hPpar hPfin hds_ok hm_par' hm_fin' hends_par hends_fin hP0_edge hR_lab_eq,
      fun c hc hfc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨_, _, _, _, _, h3, h2⟩ := hcell_face_props ⟨i, hi⟩
    exact ⟨h3, h2⟩

end

end MinorDecomp

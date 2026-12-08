/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesLoop
import MinorDecomp.Wram.FastArithHook

/-!
# The Facts of Each Level from the Facts of the Data (`BandAlgoPlanarRunCyclesOk`)

The loop `lpRunCyclesLoop` needs, for each level `i`, the facts `LpRunCycLevelIn.Ok` of its input
`LpRunCycIn.levelIn`. This file derives them from the facts `LpRunCycIn.Ok` of the plain data,
when the slot size `cap` is at least `LpRunCycIn.capOf` and the tables have `nLev * cap` words
(`LpRunCycIn.levelIn_ok`).

The slot size bounds every list that a level copies: the cycle and the radial paths are parts of the
cylinder words (at most `E` words), and the paths are parts of the words of the paths. A level
cycle has at most `cap` vertices, edges and trace entries (`LpRunCycIn.cyc_lens`), so after `i`
levels each table holds at most `i * cap` words.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest

/-! ## Lengths of parts -/

/-- A part of an `encParts` list is no longer than the list. -/
public theorem lpRunCyc_part_le (ls : List (List ℕ)) (j : ℕ) :
    (ls.getD j []).length ≤ (encParts ls).length := by
  rw [encParts_length]
  by_cases hj : j < ls.length
  · rw [List.getD_eq_getElem _ _ hj]
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.getElem_mem hj))
    wr_omega
  · rw [List.getD_eq_default _ _ (by wr_omega)]; simp

/-- A path of a transaction is no longer than the words of the transaction. -/
public theorem lpRunCyc_rail_le (Ps : List Path) (k : ℕ) :
    (Ps.getD k ⟨[], []⟩).verts.length + (Ps.getD k ⟨[], []⟩).edges.length ≤
      (Transaction.mk Ps).encode.length := by
  by_cases hk : k < Ps.length
  · rw [List.getD_eq_getElem _ _ hk]
    have hmem := List.mem_map_of_mem (f := fun P : Path => P.encode.length)
      (List.getElem_mem hk)
    have h1 := List.le_sum_of_mem hmem
    have h2 : (Ps[k]'hk).encode.length = (Ps[k]'hk).verts.length + (Ps[k]'hk).edges.length + 2 := by
      simp [Path.encode, encList]; wr_omega
    simp only [Transaction.encode, List.length_cons, List.length_flatMap]
    simp only [h2] at h1
    wr_omega
  · rw [List.getD_eq_default _ _ (by wr_omega)]; simp

/-! ## Lengths of the arc, the cycle and the trace -/

/-- The arc of a cycle has at most as many edges as the cycle has vertices, and one more vertex
than edges. -/
public theorem lpRunCyc_arc_lens (C : Cycle) (u v : ℕ) (av : List ℕ) :
    (lcCycleArcAvoiding C u v av).edges.length ≤ C.verts.length ∧
      (lcCycleArcAvoiding C u v av).verts.length =
        (lcCycleArcAvoiding C u v av).edges.length + 1 := by
  have hiv : C.verts.idxOf v ≤ C.verts.length := List.idxOf_le_length
  have hiu : C.verts.idxOf u ≤ C.verts.length := List.idxOf_le_length
  unfold lcCycleArcAvoiding
  dsimp only
  split_ifs with h1 h2 <;> simp <;> wr_omega

namespace LpRunCycSideIn

variable {x : LpRunCycSideIn}

/-- The middle path has `lmd` edges and one more vertex. -/
public theorem P_lens' (hX : x.ax ≤ x.bx ∧ x.bx < x.radX.verts.length ∧
      x.bx ≤ x.radX.edges.length)
    (hY : x.ay ≤ x.by_ ∧ x.by_ < x.radY.verts.length ∧ x.by_ ≤ x.radY.edges.length)
    (hm : x.mid.edges.length + 1 = x.mid.verts.length) :
    x.P.edges.length = x.lmd ∧ x.P.edges.length + 1 = x.P.verts.length := by
  obtain ⟨hX1, hX2, hX3⟩ := hX
  obtain ⟨hY1, hY2, hY3⟩ := hY
  have hPV : x.P.verts =
      (x.radX.subpath x.ax x.bx).verts ++ x.mid.verts.tail ++
        (x.radY.subpath x.ay x.by_).verts.reverse.tail := by
    simp [P, lcMidPath, Path.append, Path.reverse]
  have hPE : x.P.edges =
      (x.radX.subpath x.ax x.bx).edges ++ x.mid.edges ++
        (x.radY.subpath x.ay x.by_).edges.reverse := by
    simp [P, lcMidPath, Path.append, Path.reverse]
  constructor
  · rw [hPE]; simp [Path.subpath, lmd]; wr_omega
  · rw [hPE, hPV]; simp [Path.subpath]; wr_omega

/-- The cycle of a side has at most `|C| + lmd` vertices and edges, and so does its trace. -/
public theorem D_lens (hX : x.ax ≤ x.bx ∧ x.bx < x.radX.verts.length ∧
      x.bx ≤ x.radX.edges.length)
    (hY : x.ay ≤ x.by_ ∧ x.by_ < x.radY.verts.length ∧ x.by_ ≤ x.radY.edges.length)
    (hm : x.mid.edges.length + 1 = x.mid.verts.length) :
    x.D.verts.length ≤ x.C.verts.length + x.lmd ∧ x.D.edges.length ≤ x.C.verts.length + x.lmd ∧
      x.gam.length ≤ x.C.verts.length + x.lmd := by
  obtain ⟨hPE, hPV⟩ := P_lens' hX hY hm
  obtain ⟨hA1, hA2⟩ := lpRunCyc_arc_lens x.C x.u x.v [x.a0, x.a1]
  have hseg : x.spl.seg.edges.length = x.lmd ∧ x.spl.seg.verts.length = x.lmd + 1 := by
    by_cases hr : x.rev = 0 <;> simp [LpRunCycSpliceIn.seg, spl, hr, Path.reverse] <;> wr_omega
  have hV : x.D.verts.length = (x.arc.verts.length - 1) + (x.spl.seg.verts.length - 1) := by
    simp [D, LpRunCycSpliceIn.D, spliceCycleDet, gluePathsToCycle, spl, arc]
  have hE : x.D.edges.length = x.arc.edges.length + x.spl.seg.edges.length := by
    simp [D, LpRunCycSpliceIn.D, spliceCycleDet, gluePathsToCycle, spl, arc]
  have hG : x.gam.length ≤ x.D.verts.length := by
    simp only [gam, traceCycleDet, traceCycleNodeIdxs, List.length_map, List.length_range]
    exact (List.length_filter_le _ _).trans (by simp)
  have harc1 : x.arc.edges.length ≤ x.C.verts.length := hA1
  have harc2 : x.arc.verts.length = x.arc.edges.length + 1 := hA2
  wr_omega

end LpRunCycSideIn

/-! ## The facts of each level -/

namespace LpRunCycIn

variable {x : LpRunCycIn}

/-- The slot size of stage (d): it bounds the cycle, the radial paths, the paths, the mask and each
level cycle with its middle path. -/
@[expose] public def capOf (x : LpRunCycIn) : ℕ := 3 * x.E + x.railLen + 8

private theorem ring_le (hx : x.Ok) (i : ℕ) :
    (x.ring i).verts.length ≤ x.E ∧ (x.ring i).edges.length ≤ x.E :=
  ⟨(lpRunCyc_part_le _ _).trans hx.hcyl, (lpRunCyc_part_le _ _).trans hx.hcyl⟩

private theorem ray_le (hx : x.Ok) (j : ℕ) :
    (x.ray j).verts.length ≤ x.E ∧ (x.ray j).edges.length ≤ x.E :=
  ⟨(lpRunCyc_part_le _ _).trans hx.hcyl, (lpRunCyc_part_le _ _).trans hx.hcyl⟩

private theorem rail_le (k : ℕ) :
    (x.rails.getD k ⟨[], []⟩).verts.length + (x.rails.getD k ⟨[], []⟩).edges.length ≤
      x.railLen :=
  lpRunCyc_rail_le x.rails k

/-- The facts of a side input from the facts of its cycle, radial paths and path, and the room. -/
private theorem side_ok_of {q : LpRunCycSideIn} {E R : ℕ}
    (hlev : q.Es.length = q.Vs.length ∧ q.Gs.length = q.Vs.length ∧ q.Vs.length < q.nLev)
    (hC : q.C.edges.length = q.C.verts.length ∧ 0 < q.C.verts.length ∧ q.u ∈ q.C.verts ∧
      q.v ∈ q.C.verts)
    (hX : q.ax ≤ q.bx ∧ q.bx < q.radX.verts.length ∧ q.radX.edges.length + 1 = q.radX.verts.length)
    (hY : q.ay ≤ q.by_ ∧ q.by_ < q.radY.verts.length ∧
      q.radY.edges.length + 1 = q.radY.verts.length)
    (hmid : q.mid.edges.length + 1 = q.mid.verts.length) (hrev : q.rev ≤ 1)
    (hCE : q.C.verts.length ≤ E) (hXE : q.radX.verts.length ≤ E) (hYE : q.radY.verts.length ≤ E)
    (hmR : q.mid.edges.length ≤ R) (hcap : 3 * E + R + 8 ≤ q.cap)
    (hroom : q.Vs.flatten.length + q.cap ≤ q.capV ∧ q.Es.flatten.length + q.cap ≤ q.capE ∧
      q.Gs.flatten.length + q.cap ≤ q.capG)
    (htr : (∀ v ∈ q.D.verts, v < q.isNodeTab.length) ∧
      (∀ e ∈ q.D.edges, e < q.edgeCellTab.length ∧
        10 * q.edgeCellTab.getD e 0 + 10 ≤ q.chordTab.length)) :
    q.Ok := by
  have hl : q.lmd = (q.bx - q.ax) + q.mid.edges.length + (q.by_ - q.ay) := rfl
  obtain ⟨hX1, hX2, hX3⟩ := hX
  obtain ⟨hY1, hY2, hY3⟩ := hY
  obtain ⟨hr1, hr2, hr3⟩ := hroom
  exact ⟨hlev, hC, ⟨hX1, hX2, by wr_omega⟩, ⟨hY1, hY2, by wr_omega⟩, hmid, hrev,
    ⟨by wr_omega, by wr_omega, by wr_omega⟩, ⟨by wr_omega, by wr_omega, by wr_omega⟩, htr⟩

/-- The facts of the side input of opening `0` at level `i`. -/
public theorem side0_ok (hx : x.Ok) {i cap capV capE capG : ℕ} {Vs Es Gs : List (List ℕ)}
    (hi : i < x.nLev) (hcap : x.capOf ≤ cap)
    (hlen : Es.length = Vs.length ∧ Gs.length = Vs.length ∧ Vs.length < x.nLev)
    (hroom : Vs.flatten.length + cap ≤ capV ∧ Es.flatten.length + cap ≤ capE ∧
      Gs.flatten.length + cap ≤ capG) :
    (x.side0 i Vs Es Gs capV capE capG cap).Ok := by
  have hL := hx.hlev i hi
  obtain ⟨-, hXe, -, hXa, hXb, hXu⟩ := hL.hXR
  obtain ⟨-, hYe, -, hYa, hYb, hYu⟩ := hL.hYR
  exact side_ok_of (E := x.E) (R := x.railLen) hlen ⟨hL.hC.1, hL.hC.2.1, hXu, hYu⟩
    ⟨hXa, hXb, hXe⟩ ⟨hYa, hYb, hYe⟩ hL.hrR.2 (by simp [LpRunCycIn.side0]) (ring_le hx i).1
    (ray_le hx _).1 (ray_le hx _).1
    (show (x.rails.getD (8 * x.n - 3 - i) ⟨[], []⟩).edges.length ≤ x.railLen by
      have := rail_le (x := x) (8 * x.n - 3 - i); wr_omega)
    hcap hroom hL.htr0

/-- The facts of the side input of opening `1` at level `i`. -/
public theorem side1_ok (hx : x.Ok) {i cap capV capE capG : ℕ} {Vs Es Gs : List (List ℕ)}
    (hi : i < x.nLev) (hcap : x.capOf ≤ cap)
    (hlen : Es.length = Vs.length ∧ Gs.length = Vs.length ∧ Vs.length < x.nLev)
    (hroom : Vs.flatten.length + cap ≤ capV ∧ Es.flatten.length + cap ≤ capE ∧
      Gs.flatten.length + cap ≤ capG) :
    (x.side1 i Vs Es Gs capV capE capG cap).Ok := by
  have hL := hx.hlev i hi
  obtain ⟨-, hXe, -, hXa, hXb, hXu⟩ := hL.hXL
  obtain ⟨-, hYe, -, hYa, hYb, hYu⟩ := hL.hYL
  exact side_ok_of (E := x.E) (R := x.railLen) hlen ⟨hL.hC.1, hL.hC.2.1, hYu, hXu⟩
    ⟨hXa, hXb, hXe⟩ ⟨hYa, hYb, hYe⟩ hL.hrL.2 (by simp [LpRunCycIn.side1]) (ring_le hx i).1
    (ray_le hx _).1 (ray_le hx _).1
    (show (x.rails.getD (2 + i) ⟨[], []⟩).edges.length ≤ x.railLen by
      have := rail_le (x := x) (2 + i); wr_omega)
    hcap hroom hL.htr1

/-- A level cycle and its trace have at most `cap` entries. -/
public theorem cyc_lens (hx : x.Ok) {t cap : ℕ} (ht : t < x.nLev) (hcap : x.capOf ≤ cap)
    {o : ℕ} (ho : o ≤ 1) :
    (x.cycD o t).verts.length ≤ cap ∧ (x.cycD o t).edges.length ≤ cap ∧
      (x.cycΓ o t).length ≤ cap := by
  have hl : ([] : List (List ℕ)).length < x.nLev := by simp; wr_omega
  rcases (by wr_omega : o = 0 ∨ o = 1) with rfl | rfl
  · have hq := side0_ok (Vs := []) (Es := []) (Gs := []) (capV := cap) (capE := cap)
      (capG := cap) hx ht hcap ⟨rfl, rfl, hl⟩ (by simp)
    have h := LpRunCycSideIn.D_lens hq.hX hq.hY hq.hmid
    have hc := hq.hcap
    have hqc : (x.side0 t [] [] [] cap cap cap cap).cap = cap := rfl
    rw [LpRunCycIn.side0_D, LpRunCycIn.side0_gam] at h
    wr_omega
  · have hq := side1_ok (Vs := []) (Es := []) (Gs := []) (capV := cap) (capE := cap)
      (capG := cap) hx ht hcap ⟨rfl, rfl, hl⟩ (by simp)
    have h := LpRunCycSideIn.D_lens hq.hX hq.hY hq.hmid
    have hc := hq.hcap
    have hqc : (x.side1 t [] [] [] cap cap cap cap).cap = cap := rfl
    rw [LpRunCycIn.side1_D, LpRunCycIn.side1_gam] at h
    wr_omega

/-- After `i` levels each table holds at most `i * cap` words. -/
public theorem lv_flat_le (hx : x.Ok) {cap : ℕ} (hcap : x.capOf ≤ cap) {o : ℕ} (ho : o ≤ 1) :
    ∀ i ≤ x.nLev, (x.lvV o i).flatten.length ≤ i * cap ∧ (x.lvE o i).flatten.length ≤ i * cap ∧
      (x.lvG o i).flatten.length ≤ i * cap := by
  intro i
  induction i with
  | zero => intro _; simp [lvV, lvE, lvG]
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2, h3⟩ := ih (by wr_omega)
    obtain ⟨c1, c2, c3⟩ := cyc_lens hx (t := i) (by wr_omega) hcap ho
    simp only [lvV_succ, lvE_succ, lvG_succ, List.flatten_append, List.length_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, Nat.succ_mul]
    wr_omega

/-- The lists of the tables after `i` levels have `i` entries. -/
public theorem lv_length (o i : ℕ) :
    (x.lvV o i).length = i ∧ (x.lvE o i).length = i ∧ (x.lvG o i).length = i := by
  simp [lvV, lvE, lvG]

/-- The facts of the radial paths and the path of path `k` at level `i`. -/
private theorem railRays_ok (hx : x.Ok) {i k cap : ℕ} (hcap : x.capOf ≤ cap)
    (hk : k < 8 * x.n) (hX : x.RayOk i (x.jX k) (x.bX k)) (hY : x.RayOk i (x.jY k) (x.bY k))
    (hr : x.RailOk k) : x.RailRaysOk i k cap := by
  have hc : 3 * x.E + x.railLen + 8 ≤ cap := hcap
  have := rail_le (x := x) k
  exact ⟨⟨by rw [hx.hsel.1]; exact hk, hx.hsel.2 k hk⟩, ⟨hx.hblk, hx.hbX⟩,
    ⟨hX, by have := (ray_le hx (x.jX k)).1; wr_omega⟩,
    ⟨hY, by have := (ray_le hx (x.jY k)).1; wr_omega⟩, ⟨hr.1, by wr_omega, by wr_omega⟩, by wr_omega⟩

/-- The facts of level `i` of the loop, when the slots have `cap ≥ capOf` words and the tables
have `nLev * cap` words. -/
public theorem levelIn_ok (hx : x.Ok) {i cap : ℕ} (hi : i < x.nLev) (hcap : x.capOf ≤ cap) :
    (x.levelIn i (x.nLev * cap) (x.nLev * cap) (x.nLev * cap) cap).Ok := by
  have hL := hx.hlev i hi
  have hc : 3 * x.E + x.railLen + 8 ≤ cap := hcap
  have hn := hx.hn
  have hnl : x.nLev = 3 * x.n + 2 := rfl
  have hroom : ∀ o ≤ 1, (x.lvV o i).flatten.length + cap ≤ x.nLev * cap ∧
      (x.lvE o i).flatten.length + cap ≤ x.nLev * cap ∧
      (x.lvG o i).flatten.length + cap ≤ x.nLev * cap := by
    intro o ho
    obtain ⟨h1, h2, h3⟩ := lv_flat_le hx hcap ho i hi.le
    have h4 : i * cap + cap ≤ x.nLev * cap := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    wr_omega
  have hlen : ∀ o, (x.lvE o i).length = (x.lvV o i).length ∧
      (x.lvG o i).length = (x.lvV o i).length ∧ (x.lvV o i).length < x.nLev := by
    intro o; obtain ⟨h1, h2, h3⟩ := lv_length (x := x) o i; wr_omega
  have hg : (⟨x, i, cap⟩ : LpRunCycGatherIn).Ok :=
    ⟨⟨hL.hring, show (x.ring i).verts.length ≤ cap by have := (ring_le hx i).1; wr_omega,
      show (x.ring i).edges.length ≤ cap by have := (ring_le hx i).2; wr_omega,
      show x.gn ≤ cap by have := hx.hgn; wr_omega⟩,
    railRays_ok hx hcap (show 8 * x.n - 3 - i < 8 * x.n by wr_omega) hL.hXR hL.hYR hL.hrR,
    railRays_ok hx hcap (show 2 + i < 8 * x.n by wr_omega) hL.hXL hL.hYL hL.hrL⟩
  refine ⟨hg, ⟨(lv_length 0 i).1, (lv_length 1 i).1⟩,
    side0_ok hx hi hcap (hlen 0) (hroom 0 (by wr_omega)),
    side1_ok hx hi hcap (hlen 1) (hroom 1 (by wr_omega)), hL.hC.2.2⟩

end LpRunCycIn

end MinorDecomp

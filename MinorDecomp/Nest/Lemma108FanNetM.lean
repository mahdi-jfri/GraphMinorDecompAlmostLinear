module

public import MinorDecomp.Nest.Lemma108FanNet
public import MinorDecomp.Nest.Lemma108SepBridge
public import MinorDecomp.Nest.Lemma108Child
public import MinorDecomp.Nest.Lemma108Cut
public import MinorDecomp.Nest.Lemma108SideM
public import MinorDecomp.Nest.Lemma108MinSideM
import MinorDecomp.Wram.FastArithHook

/-!
# The words of the fan network, as mathematics (a step of `splitEntry`)

`l108FanNet` (`Lemma108FanNet.lean`) works on words. This file says what its words are for a drawn
rectangle `dr` whose picture comes from the drawing `d` of Lemma 10.7, a separation `sp`, and the
side of opening `o`.

* `red_iff`: a gap radial path of `o` passes the test of `l108RedLegs` exactly when it is a red leg
  of `o`. The red legs of `o` are the gap radial paths whose numbers in the rotated cylinder lie in
  a range of `x` numbers, from `l108RedLo` on (`gap_red_val`).
* `fanME_getD`, `fanGH`: the edge mask is the mask of `EH o`, so the graph is `GH o`.
* `fanMT`: the target mask is the mask of `Tg o`. The scan of a red leg finds its first vertex in
  the region at level `2x`, which is its target (`hit_red`).
* `fanNH_getD`: the mask of the vertices off the network is `0` exactly on `HV sp o`.
* `fanVH`: the mask of the component of `z` is the mask of `VH sp o z`. The graph of the edges
  with both ends in `HV` (`fanGV`) joins two vertices of `HV` exactly when the fan network joins
  them inside `HV` (`reach_iff_walkIn`).
* `fanPre`: the pre of `l108MinSide` holds for these words, for the cut order `2B - 1`.
-/

namespace MinorDecomp

@[expose] public section

/-- The first number of a red leg of opening `o` among the rotated radial paths, for `t` radial
paths read from radial path `sh` on. -/
def l108RedLo (t x sh o : ℕ) : ℕ := if o = 0 then t / 2 - x - sh else t - sh

namespace SplitInput.Drawn

variable {p B x M : ℕ} {D : ℕ → ℕ} {I : SplitInput p B x M} {dr : I.Drawn D}

theorem shift_add_x_le : dr.pc.shift + x ≤ I.t / 2 := by
  have := I.u_ge; have := I.half_eq; have := I.t_eq; have := I.u_def
  have := dr.pc.sel0_lt
  unfold SplitInput.PlanarChoice.shift
  wr_omega

/-- The number of the red leg `i` of gap `o` in the rotated cylinder. -/
theorem gap_red_val (o : Fin BandKind.planar.openings) (i : Fin x) :
    (dr.pc.gap o (dr.redK o i)).1 = l108RedLo I.t x dr.pc.shift o.1 + i.1 := by
  have hsh := shift_add_x_le (dr := dr)
  have hle := dr.pc.shift_le
  rw [redK_val]
  rcases op_cases o with rfl | rfl
  · rw [show (opL : Fin BandKind.planar.openings).1 = 0 from rfl, dr.pc.redLeg_rot_val0]
    unfold l108RedLo
    simp only [↓reduceIte]
    wr_omega
  · rw [show (opR : Fin BandKind.planar.openings).1 = 1 from rfl, dr.pc.redLeg_rot_val1]
    unfold l108RedLo
    simp only [one_ne_zero, ↓reduceIte]
    wr_omega

/-- **A gap radial path of `o` is a red leg** exactly when its number lies in `[lo, lo + x)`. -/
theorem red_range_iff (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o)) :
    (l108RedLo I.t x dr.pc.shift o.1 ≤ (dr.pc.gap o k).1 ∧
      (dr.pc.gap o k).1 < l108RedLo I.t x dr.pc.shift o.1 + x) ↔ ∃ i, dr.redK o i = k := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(dr.pc.gap o k).1 - l108RedLo I.t x dr.pc.shift o.1, by wr_omega⟩, ?_⟩
    apply (dr.pc.gap_strictMono o).injective
    apply Fin.ext
    rw [gap_red_val]
    simp only
    wr_omega
  · rintro ⟨i, rfl⟩
    rw [gap_red_val]
    exact ⟨Nat.le_add_right _ _, by have := i.2; wr_omega⟩

theorem l108_mem_take_iff {L : List ℕ} {c e : ℕ} (hc : c ≤ L.length) :
    e ∈ L.take c ↔ ∃ j < c, L.getD j 0 = e := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.length_take] at hj
    exact ⟨j, by wr_omega, by rw [List.getElem_take, List.getD_eq_getElem]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by rw [List.length_take]; wr_omega, by rw [List.getElem_take, List.getD_eq_getElem]⟩

variable (d : dr.pc.in107.Drawing D) {hs : 0 < dr.pc.in107.s}
  (hP : dr.pc.in107.T.IsRays dr.pc.in107.hR dr.pc.in107.arcChoice dr.pc.in107.hN hs dr.pc.in107.P)

variable (dr) in
/-- The input of `l108FanNet` for the side of opening `o`, with the list `Zl` of `Z₂`, the first
reached vertex `z` and a tank of `T` words. -/
noncomputable def fanArg (sp : dr.Sep) (Zl : List ℕ) (o : Fin BandKind.planar.openings) (z T : ℕ) :
    L108FanArg :=
  ⟨I.S.graph, d.parts, dr.pc.in107.parts, Zl, sideWords I.S.graph.n (preSide sp), x, I.t, o.1,
    l108RedLo I.t x dr.pc.shift o.1, z, T⟩

variable (sp : dr.Sep) (Zl : List ℕ) (o : Fin BandKind.planar.openings) (z T : ℕ)

theorem fan_nk : (fanArg dr d sp Zl o z T).red.nk = dr.pc.nG o := gap_len dr o

theorem fan_red_iff (k : Fin (dr.pc.nG o)) :
    (fanArg dr d sp Zl o z T).red.red k.1 ↔ ∃ i, dr.redK o i = k := by
  have hg : (fanArg dr d sp Zl o z T).red.IW.getD ((fanArg dr d sp Zl o z T).red.g0 + k.1) 0 =
      (dr.pc.gap o k).1 := Lemma107PlanarInput.enc_getD_gap (J := dr.pc.in107) o k
  have hlt : (dr.pc.gap o k).1 < (fanArg dr d sp Zl o z T).red.t := (dr.pc.gap o k).2
  unfold L108RedArg.red l108IsRed
  rw [hg, Nat.mod_eq_of_lt hlt]
  exact red_range_iff o k

include hP in
theorem fan_legE (k : Fin (dr.pc.nG o)) :
    l108LegE (fanArg dr d sp Zl o z T).red.IW (fanArg dr d sp Zl o z T).red.DW
      (fanArg dr d sp Zl o z T).red.g0 (fanArg dr d sp Zl o z T).red.c0
      (fanArg dr d sp Zl o z T).red.cy (fanArg dr d sp Zl o z T).red.be k.1 =
      (I.rotRay dr.pc.shift (dr.pc.gap o k)).edges.take (d.cut o k) :=
  Lemma107PlanarInput.legE_words d hP o k

include hP in
theorem fan_legV (k : Fin (dr.pc.nG o)) :
    l108LegV (fanArg dr d sp Zl o z T).red.IW (fanArg dr d sp Zl o z T).red.DW
      (fanArg dr d sp Zl o z T).red.g0 (fanArg dr d sp Zl o z T).red.c0
      (fanArg dr d sp Zl o z T).red.cy (fanArg dr d sp Zl o z T).red.bv k.1 =
      (I.rotRay dr.pc.shift (dr.pc.gap o k)).verts.take (d.cut o k + 1) :=
  Lemma107PlanarInput.legV_words d hP o k

include hP in
theorem fan_cut (hpic : dr.pic = d.toPicture hP) : dr.pic.cut = d.cut := by
  rw [hpic]; rfl

include hP in
/-- **The words of the red legs are the edges of the red legs** of gap `o`. -/
theorem mem_fanE (hpic : dr.pic = d.toPicture hP) {e : ℕ} :
    e ∈ (List.range (fanArg dr d sp Zl o z T).red.nk).flatMap
      (fanArg dr d sp Zl o z T).red.redE ↔ e ∈ dr.redE o := by
  rw [List.mem_flatMap, fan_nk]
  constructor
  · rintro ⟨k, hk, he⟩
    rw [List.mem_range] at hk
    unfold L108RedArg.redE at he
    split_ifs at he with hr
    · obtain ⟨i, hi⟩ := (fan_red_iff d sp Zl o z T ⟨k, hk⟩).mp hr
      rw [show k = (⟨k, hk⟩ : Fin (dr.pc.nG o)).1 from rfl, fan_legE d hP, ← hi,
        ← fan_cut d hP hpic] at he
      have hlt := cut_lt_rray (dr := dr) o i
      have hlen := (rray_path (dr := dr) o i).2.2.1
      obtain ⟨j, hj, rfl⟩ := (l108_mem_take_iff (by unfold rray at hlen hlt; wr_omega)).mp he
      exact ⟨i, j, hj, rfl⟩
    · exact absurd he List.not_mem_nil
  · rintro ⟨i, j, hj, rfl⟩
    refine ⟨(dr.redK o i).1, List.mem_range.mpr (dr.redK o i).2, ?_⟩
    have hr : (fanArg dr d sp Zl o z T).red.red (dr.redK o i).1 :=
      (fan_red_iff d sp Zl o z T (dr.redK o i)).mpr ⟨i, rfl⟩
    unfold L108RedArg.redE
    rw [ite_eq_left hr, fan_legE d hP, ← fan_cut d hP hpic]
    have hlt := cut_lt_rray (dr := dr) o i
    have hlen := (rray_path (dr := dr) o i).2.2.1
    exact (l108_mem_take_iff (by unfold rray at hlen hlt; wr_omega)).mpr ⟨j, hj, rfl⟩

include hP in
theorem reg2VW_eq :
    l108Reg2VW d.parts I.S.graph.n x = setMask I.S.graph.n ((d.toPicture hP).regionV (2 * x)) := by
  have hx := I.x_pos
  have h := Lemma107PlanarInput.regionV_mask d hP (i := 2 * x - 1)
    (show 2 * x - 1 < 3 * x + 2 by wr_omega)
  rw [show 2 * x - 1 + 1 = 2 * x by wr_omega] at h
  unfold l108Reg2VW
  rw [show 12 + 2 * x = 13 + (2 * x - 1) by wr_omega,
    show 14 + 5 * x = 13 + (3 * dr.pc.in107.n + 2) + (2 * x - 1) by
      show 14 + 5 * x = 13 + (3 * x + 2) + (2 * x - 1); wr_omega]
  exact h

include hP in
theorem reg2EW_eq :
    l108Reg2EW d.parts I.S.graph.m x = setMask I.S.graph.m ((d.toPicture hP).regionE (2 * x)) := by
  have hx := I.x_pos
  have h := Lemma107PlanarInput.regionE_mask d hP (i := 2 * x - 1)
    (show 2 * x - 1 < 3 * x + 2 by wr_omega)
  rw [show 2 * x - 1 + 1 = 2 * x by wr_omega] at h
  unfold l108Reg2EW
  rw [show 16 + 8 * x = 13 + 2 * (3 * dr.pc.in107.n + 2) + (2 * x - 1) by
      show 16 + 8 * x = 13 + 2 * (3 * x + 2) + (2 * x - 1); wr_omega,
    show 18 + 11 * x = 13 + 3 * (3 * dr.pc.in107.n + 2) + (2 * x - 1) by
      show 18 + 11 * x = 13 + 3 * (3 * x + 2) + (2 * x - 1); wr_omega]
  exact h

open Classical in
theorem setMask_ne_zero {N v : ℕ} {X : Set ℕ} (hv : v < N) :
    (setMask N X).getD v 0 ≠ 0 ↔ v ∈ X := by
  rw [Lemma107PlanarInput.setMask_getD hv]
  by_cases h : v ∈ X
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact ⟨fun h0 => absurd rfl h0, fun h1 => absurd h1 h⟩

/-- **The scan of a red leg finds its target**: the first vertex of the leg in the region at
level `2x` is the vertex at index `e2`, which is `tgt o i`. -/
theorem first_red (i : Fin x) :
    l108First ((dr.rray o i).verts.take (dr.pic.cut o (dr.redK o i) + 1))
      (setMask I.S.graph.n (dr.pic.regionV (2 * x))) = dr.tgt o i + 1 := by
  obtain ⟨hle0, hD0, hbefore0, -⟩ := dr.pic.entry_spec o (dr.redK o i) I.lv2
  have hle : dr.e2 o i ≤ dr.pic.cut o (dr.redK o i) := hle0
  have hD : (dr.rray o i).verts.getD (dr.e2 o i) 0 ∈ (dr.pic.Dcyc o I.lv2).verts := hD0
  have hbefore : ∀ j < dr.e2 o i, (dr.rray o i).verts.getD j 0 ∉ dr.pic.Vout ∧
      ∀ o', (dr.rray o i).verts.getD j 0 ∉ (dr.pic.inside o' I.lv2).verts := hbefore0
  have hlt := cut_lt_rray (dr := dr) o i
  have hV := (rray_path (dr := dr) o i).2.2.2.1
  have hPg : ∀ j ≤ dr.pic.cut o (dr.redK o i),
      ((dr.rray o i).verts.take (dr.pic.cut o (dr.redK o i) + 1)).getD j 0 =
        (dr.rray o i).verts.getD j 0 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; wr_omega), List.getElem_take,
      List.getD_eq_getElem]
  have hmem : ∀ j ≤ dr.pic.cut o (dr.redK o i), (dr.rray o i).verts.getD j 0 < I.S.graph.n :=
    fun j hj => by
      have h1 : j < (dr.rray o i).verts.length := by wr_omega
      rw [List.getD_eq_getElem _ _ h1]
      exact hV _ (List.getElem_mem _)
  have hhit : ∀ j ≤ dr.pic.cut o (dr.redK o i), (l108Hit (setMask I.S.graph.n
      (dr.pic.regionV (2 * x))) [] 0 ((dr.rray o i).verts.getD j 0) ↔
      (dr.rray o i).verts.getD j 0 ∈ dr.pic.regionV (2 * x)) := by
    intro j hj
    unfold l108Hit
    rw [setMask_ne_zero (hmem j hj)]
    simp
  have h := l108_scan_first (P := (dr.rray o i).verts.take (dr.pic.cut o (dr.redK o i) + 1))
    (R := setMask I.S.graph.n (dr.pic.regionV (2 * x)))
    (r := ((dr.rray o i).verts.take (dr.pic.cut o (dr.redK o i) + 1)).getD (dr.e2 o i) 0 + 1)
    (Or.inr ⟨dr.e2 o i, by rw [List.length_take]; wr_omega, ?_, ?_, rfl⟩)
  · rw [← h, hPg _ hle]; rfl
  · rw [hPg _ hle, hhit _ hle]
    exact (mem_regionV_2x).mpr (Or.inr ⟨o, dr.pic.Dcyc_sub_inside hD⟩)
  · intro j hj
    have hj' : j ≤ dr.pic.cut o (dr.redK o i) := by wr_omega
    rw [hPg _ hj', hhit _ hj']
    intro hR
    rcases (mem_regionV_2x).mp hR with h1 | ⟨o', h1⟩
    · exact (hbefore j hj).1 h1
    · exact (hbefore j hj).2 o' h1

include hP in
theorem hit_red (hpic : dr.pic = d.toPicture hP) (i : Fin x) :
    (fanArg dr d sp Zl o z T).red.hit (dr.redK o i).1 = dr.tgt o i + 1 := by
  unfold L108RedArg.hit
  rw [fan_legV d hP, ← fan_cut d hP hpic]
  show l108First _ (l108Reg2VW d.parts I.S.graph.n x) = _
  rw [reg2VW_eq d hP, ← hpic]
  exact first_red o i

include hP in
/-- **The words of the targets are the red targets** of gap `o`. -/
theorem mem_fanT (hpic : dr.pic = d.toPicture hP) {v : ℕ} :
    v ∈ (List.range (fanArg dr d sp Zl o z T).red.nk).flatMap
      (fanArg dr d sp Zl o z T).red.redT ↔ v ∈ dr.Tg o := by
  rw [List.mem_flatMap, fan_nk, mem_Tg]
  constructor
  · rintro ⟨k, hk, hv⟩
    rw [List.mem_range] at hk
    unfold L108RedArg.redT at hv
    split_ifs at hv with hr
    · obtain ⟨i, hi⟩ := (fan_red_iff d sp Zl o z T ⟨k, hk⟩).mp hr.1
      rw [show k = (dr.redK o i).1 by rw [hi], hit_red d hP sp Zl o z T hpic,
        List.mem_singleton] at hv
      exact ⟨i, by wr_omega⟩
    · exact absurd hv List.not_mem_nil
  · rintro ⟨i, rfl⟩
    refine ⟨(dr.redK o i).1, List.mem_range.mpr (dr.redK o i).2, ?_⟩
    have hr : (fanArg dr d sp Zl o z T).red.red (dr.redK o i).1 :=
      (fan_red_iff d sp Zl o z T (dr.redK o i)).mpr ⟨i, rfl⟩
    have hh := hit_red d hP sp Zl o z T hpic i
    unfold L108RedArg.redT
    rw [ite_eq_left ⟨hr, by wr_omega⟩, hh, List.mem_singleton]
    rfl

include hP in
/-- **The edge mask of the network is the mask of `EH o`.** -/
theorem fanME_getD (hpic : dr.pic = d.toPicture hP) {j : ℕ} (hj : j < I.S.graph.m) :
    0 < (fanArg dr d sp Zl o z T).ME.getD j 0 ↔ j ∈ dr.EH o := by
  classical
  have hl : (fanArg dr d sp Zl o z T).red.ME.length = I.S.graph.m :=
    l108Or3W_length _ _ _ _ _
  unfold L108FanArg.ME
  rw [l108Put_getD _ _ _ (by rw [hl]; exact hj)]
  have hE := mem_fanE d hP sp Zl o z T hpic (e := j)
  split_ifs with h
  · exact ⟨fun _ => Or.inr (hE.mp h), fun _ => Nat.one_pos⟩
  · show 0 < (l108Reg2EW d.parts I.S.graph.m x).getD j 0 ↔ _
    rw [reg2EW_eq d hP, ← hpic, Lemma107PlanarInput.setMask_getD hj]
    split_ifs with h2
    · exact ⟨fun _ => Or.inl h2, fun _ => Nat.one_pos⟩
    · exact ⟨fun h0 => absurd h0 (lt_irrefl 0),
        fun h1 => h1.elim (fun h1 => absurd h1 h2) (fun h1 => absurd (hE.mpr h1) h)⟩

include hP in
/-- **The graph of the words is the fan network `GH o`.** -/
theorem fanGH (hpic : dr.pic = d.toPicture hP) : (fanArg dr d sp Zl o z T).GH = dr.GH o :=
  l108Keep_eq fun _ hj => fanME_getD d hP sp Zl o z T hpic hj

include hP in
/-- **The target mask is the mask of the red targets `Tg o`.** -/
theorem fanMT (hpic : dr.pic = d.toPicture hP) : l108Fin (fanArg dr d sp Zl o z T).MT = dr.Tg o := by
  have hl : (fanArg dr d sp Zl o z T).red.MT.length = I.S.graph.n := List.length_replicate
  have hT : ∀ v, _ ↔ _ := fun v => mem_fanT d hP sp Zl o z T hpic (v := v)
  ext v
  rw [mem_l108Fin]
  unfold L108FanArg.MT
  rw [l108Put_length, hl]
  constructor
  · rintro ⟨hv, hne⟩
    rw [l108Put_getD _ _ _ (by rw [hl]; exact hv)] at hne
    split_ifs at hne with h
    · exact (hT v).mp h
    · exact absurd (by simp [L108FanArg.red]) hne
  · intro hv
    obtain ⟨i, rfl⟩ := (mem_Tg (dr := dr)).mp hv
    have hvn : dr.tgt o i < I.S.graph.n := (rray_path (dr := dr) o i).2.2.2.1 _ (tgt_mem o i)
    refine ⟨hvn, ?_⟩
    rw [l108Put_getD _ _ _ (by rw [hl]; exact hvn), ite_eq_left ((hT _).mpr hv)]
    exact one_ne_zero

include hP in
/-- **The mask of the vertices off the network is `0` exactly on `HV sp o`.** -/
theorem fanNH_getD (hpic : dr.pic = d.toPicture hP) (hZ : ∀ v, v ∈ Zl ↔ v ∈ sp.Z) {v : ℕ}
    (hv : v < I.S.graph.n) : (fanArg dr d sp Zl o z T).NH.getD v 0 = 0 ↔ v ∈ HV sp o := by
  have h1 : 0 < (l108Reg2VW d.parts I.S.graph.n x).getD v 0 ↔ v ∈ dr.pic.regionV (2 * x) := by
    rw [reg2VW_eq d hP, ← hpic, ← setMask_ne_zero hv]
    exact Nat.pos_iff_ne_zero
  have h2 := zMask_getD dr sp hZ hv
  have h3 := sideWords_getD_eq (preSide sp) hv o
  show (l108NHVW I.S.graph.n (l108Reg2VW d.parts I.S.graph.n x) (l108ZMask I.S.graph.n Zl)
    (sideWords I.S.graph.n (preSide sp)) (o.1 + 1)).getD v 0 = 0 ↔ _
  rw [l108NHVW_getD _ _ _ _ hv]
  by_cases hc : 0 < (l108Reg2VW d.parts I.S.graph.n x).getD v 0 ∧
      (l108ZMask I.S.graph.n Zl).getD v 0 = 0 ∧
      (sideWords I.S.graph.n (preSide sp)).getD v 0 = o.1 + 1
  · rw [ite_eq_left hc]
    exact ⟨fun _ => ⟨h1.mp hc.1, h2.mp hc.2.1, h3.mp hc.2.2⟩, fun _ => rfl⟩
  · rw [ite_eq_right hc]
    exact ⟨fun h => absurd h one_ne_zero,
      fun hH => absurd ⟨h1.mpr hH.1, h2.mpr hH.2.1, h3.mpr hH.2.2⟩ hc⟩

/-- The edges of the fan network with both ends in `HV sp o`. -/
def fanEV : Set ℕ :=
  {j | j ∈ dr.EH o ∧ ∃ h : j < I.S.graph.m,
    (I.S.graph.edge ⟨j, h⟩).1 ∈ HV sp o ∧ (I.S.graph.edge ⟨j, h⟩).2 ∈ HV sp o}

include hP in
/-- **The graph of the edges with both ends in the network** is `keepEdges (fanEV sp o)`. -/
theorem fanGV (hpic : dr.pic = d.toPicture hP) (hZ : ∀ v, v ∈ Zl ↔ v ∈ sp.Z) :
    (fanArg dr d sp Zl o z T).GV = I.S.graph.keepEdges (fanEV sp o) := by
  refine l108Keep_eq fun j hj => ?_
  have hjl : j < I.S.graph.edges.length := hj
  have hed : I.S.graph.edges.getD j (0, 0) = I.S.graph.edge ⟨j, hj⟩ :=
    List.getD_eq_getElem _ _ hjl
  have hends := I.hS.1 _ (List.getElem_mem hjl)
  have e1 := fanME_getD d hP sp Zl o z T hpic hj
  have e2 := fanNH_getD d hP sp Zl o z T hpic hZ (v := (I.S.graph.edge ⟨j, hj⟩).1) hends.1
  have e3 := fanNH_getD d hP sp Zl o z T hpic hZ (v := (I.S.graph.edge ⟨j, hj⟩).2) hends.2
  unfold L108FanArg.EO
  rw [l108EdgeOffW_getD _ _ _ hj]
  show 0 < (if 0 < (fanArg dr d sp Zl o z T).ME.getD j 0 ∧
      (fanArg dr d sp Zl o z T).NH.getD (I.S.graph.edges.getD j (0, 0)).1 0 = 0 ∧
      (fanArg dr d sp Zl o z T).NH.getD (I.S.graph.edges.getD j (0, 0)).2 0 = 0 then 1 else 0) ↔ _
  rw [hed]
  by_cases hc : 0 < (fanArg dr d sp Zl o z T).ME.getD j 0 ∧
      (fanArg dr d sp Zl o z T).NH.getD (I.S.graph.edge ⟨j, hj⟩).1 0 = 0 ∧
      (fanArg dr d sp Zl o z T).NH.getD (I.S.graph.edge ⟨j, hj⟩).2 0 = 0
  · rw [ite_eq_left hc]
    exact ⟨fun _ => ⟨e1.mp hc.1, hj, e2.mp hc.2.1, e3.mp hc.2.2⟩, fun _ => Nat.one_pos⟩
  · rw [ite_eq_right hc]
    exact ⟨fun h => absurd h (lt_irrefl 0),
      fun ⟨h1, _, h2, h3⟩ => absurd ⟨e1.mpr h1, e2.mpr h2, e3.mpr h3⟩ hc⟩

/-- An edge of `keepEdges (fanEV sp o)` is an edge of `GH o` with both ends in `HV sp o`. -/
theorem fanEV_adj {a b : ℕ} (h : (I.S.graph.keepEdges (fanEV sp o)).adj.Adj a b) :
    (dr.GH o).adj.Adj a b ∧ a ∈ HV sp o ∧ b ∈ HV sp o := by
  obtain ⟨hne, j, ⟨hjE, hj, h1, h2⟩, hJ⟩ := Graph.keepEdges_adj.mp h
  refine ⟨Graph.keepEdges_adj.mpr ⟨hne, j, hjE, hJ⟩, ?_⟩
  rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← e1, ← e2]; exact ⟨h1, h2⟩
  · rw [← e1, ← e2]; exact ⟨h2, h1⟩

/-- A walk of `keepEdges (fanEV sp o)` from a vertex of `HV sp o` stays in `HV sp o`. -/
theorem fanEV_walk {u v : ℕ} (w : (I.S.graph.keepEdges (fanEV sp o)).adj.Walk u v)
    (hu : u ∈ HV sp o) : ∀ y ∈ w.support, y ∈ HV sp o := by
  induction w with
  | nil => intro y hy; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy; exact hy ▸ hu
  | @cons a b c hab rest ih =>
    intro y hy
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hu
    · exact ih (fanEV_adj sp o hab).2.2 y hy

/-- **Two vertices of the network are joined in `keepEdges (fanEV sp o)` exactly when the fan
network joins them inside `HV sp o`.** -/
theorem reach_iff_walkIn {u v : ℕ} (hu : u ∈ HV sp o) :
    (I.S.graph.keepEdges (fanEV sp o)).adj.Reachable u v ↔
      WalkIn (dr.GH o).adj (HV sp o) u v := by
  constructor
  · rintro ⟨w⟩
    have hw := fanEV_walk sp o w hu
    refine ⟨w.transfer (dr.GH o).adj fun e he => ?_, fun y hy => ?_⟩
    · induction e using Sym2.ind with
      | h a b => exact (fanEV_adj sp o (w.adj_of_mem_edges he)).1
    · rw [SimpleGraph.Walk.support_transfer] at hy
      exact hw y hy
  · rintro ⟨w, hw⟩
    refine ⟨w.transfer _ fun e he => ?_⟩
    induction e using Sym2.ind with
    | h a b =>
      have hab : (dr.GH o).adj.Adj a b := w.adj_of_mem_edges he
      have ha := hw a (w.fst_mem_support_of_mem_edges he)
      have hb := hw b (w.snd_mem_support_of_mem_edges he)
      obtain ⟨hne, j, hjE, hJ⟩ := Graph.keepEdges_adj.mp hab
      rw [SimpleGraph.mem_edgeSet]
      refine Graph.keepEdges_adj.mpr ⟨hne, j, ⟨hjE, j.2, ?_, ?_⟩, hJ⟩
      · rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
        · rw [e1]; exact ha
        · rw [e1]; exact hb
      · rcases hJ with ⟨_, e2⟩ | ⟨_, e2⟩
        · rw [e2]; exact hb
        · rw [e2]; exact ha

include hP in
/-- **The mask of the component of `z` is the mask of `VH sp o z`.** -/
theorem fanVH (hpic : dr.pic = d.toPicture hP) (hZ : ∀ v, v ∈ Zl ↔ v ∈ sp.Z)
    (hz : z ∈ HV sp o) {c : ℕ} {Lab : List ℕ}
    (hLab : Wram.IsCompLabels (fanArg dr d sp Zl o z T).GV c Lab) :
    l108Fin (l108VHW I.S.graph.n (fanArg dr d sp Zl o z T).NH Lab z) = VH sp o z := by
  rw [fanGV d hP sp Zl o z T hpic hZ] at hLab
  have hzn : z < I.S.graph.n := HV_lt sp hz
  have hreach := hLab.2.2.1
  ext v
  rw [mem_l108Fin, l108VHW_length, mem_VH]
  constructor
  · rintro ⟨hv, hne⟩
    rw [l108VHW_getD _ _ _ hv] at hne
    by_cases hc : (fanArg dr d sp Zl o z T).NH.getD v 0 = 0 ∧ Lab.getD v 0 = Lab.getD z 0
    · exact (reach_iff_walkIn sp o hz).mp ((hreach z hzn v hv).mp hc.2.symm)
    · rw [ite_eq_right hc] at hne
      exact absurd rfl hne
  · intro hw
    obtain ⟨w, hw'⟩ := hw
    have hvH : v ∈ HV sp o := hw' v w.end_mem_support
    have hv : v < I.S.graph.n := HV_lt sp hvH
    refine ⟨hv, ?_⟩
    rw [l108VHW_getD _ _ _ hv, ite_eq_left ⟨(fanNH_getD d hP sp Zl o z T hpic hZ hv).mpr hvH,
      ((hreach z hzn v hv).mpr ((reach_iff_walkIn sp o hz).mpr ⟨w, hw'⟩)).symm⟩]
    exact one_ne_zero

include hP in
/-- **The pre of `l108MinSide` holds for the words of the fan network**, for a vertex `z` reached
from the boundary cycle `D_x` of `o` and the cut order `2B - 1`. -/
theorem fanPre (hpic : dr.pic = d.toPicture hP) (hZ : ∀ v, v ∈ Zl ↔ v ∈ sp.Z)
    (hz : ReachX sp o z) (hx : 2 * B + 2 ≤ x) {c : ℕ} {Lab : List ℕ}
    (hLab : Wram.IsCompLabels (fanArg dr d sp Zl o z T).GV c Lab) :
    L108MinPre (fanArg dr d sp Zl o z T).GH
      (l108VHW I.S.graph.n (fanArg dr d sp Zl o z T).NH Lab z) (fanArg dr d sp Zl o z T).MT z
      (2 * B - 1) := by
  have hzH := HV_of_reachX sp hz
  have hVH := fanVH d hP sp Zl o z T hpic hZ hzH hLab
  have hMT := fanMT d hP sp Zl o z T hpic
  have hGH := fanGH d hP sp Zl o z T hpic
  have hB := I.hB
  refine ⟨l108Keep_isValid I.hS.1 _, l108VHW_length _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold L108FanArg.MT
    rw [l108Put_length]
    exact List.length_replicate
  · rw [hVH]; exact z_mem_VH sp hzH
  · rw [hVH, hMT]; exact Tg_sub_VH sp hz
  · wr_omega
  · rw [hMT, card_Tg]; wr_omega
  · rw [hVH, hGH]; exact VH_conn sp hzH

end SplitInput.Drawn

end

end MinorDecomp

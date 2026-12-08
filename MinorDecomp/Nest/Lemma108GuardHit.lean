module

public import MinorDecomp.Nest.Lemma108SideM
public import MinorDecomp.Nest.Lemma108SubTx
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The guard test of a side (a step of `splitEntry`, the full test)

For side `c`, the witness step scans the guards for a vertex `z` reached from
the boundary cycle `D_x` of `c`. With one guard, it scans the guard from its end in the gap opposite
to `c` (`Drawn.side_one`). With four guards, it scans the two guards of the cross in that gap,
guards `2c` and `2c + 1`, from their first ends (`Drawn.side_four`). The first hit is the vertex `z`
of an arm, and no hit on both guards of the cross means that the cross is the witness.

The guards are the paths of a transaction whose words lie in a list `W` from word `gs` on: part 2
of the input of Lemma 10.7 (`Lemma107PlanarInput.parts`).

* `l108PathOff`: the place of path `j` in the words of a transaction.
* `l108GuardHit`: the test; its answer `L108GuardAns`.
* `Drawn.guard_hit`: the answer gives an arm with this `z`, or the cross witness.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The words of a transaction inside a list -/

theorem l108_tx_getElem {W : List ℕ} {gs : ℕ} {tx : List ℕ} (hW : gs + tx.length ≤ W.length)
    (htx : l108Win W gs tx.length = tx) {i : ℕ} (hi : i < tx.length) :
    W[gs + i]'(by wr_omega) = tx[i] := by
  rw [← l108Win_getD hi hW, htx, List.getD_eq_getElem _ _ hi]

theorem l108_tx_getElem' {W : List ℕ} {gs : ℕ} {tx : List ℕ} (hW : gs + tx.length ≤ W.length)
    (htx : l108Win W gs tx.length = tx) {i j : ℕ} (hij : j = gs + i) (hi : i < tx.length)
    (hj : j < W.length) : W[j] = tx[i] := by
  subst hij
  exact l108_tx_getElem hW htx hi

theorem l108_tx_length_word (Ps : List Path) :
    (Transaction.mk Ps).encode[0]'(by simp [Transaction.encode]) = Ps.length := by
  simp [Transaction.encode]

theorem l108_vert_bound {Ps : List Path} {k : ℕ} (hk : k < Ps.length) :
    pathWordOff Ps k + 1 + (Ps[k]'hk).verts.length ≤ (Transaction.mk Ps).encode.length := by
  have := pathWordOff_add_le_tx_length hk
  have := path_encode_length (Ps[k]'hk)
  wr_omega

/-- The vertices of path `k` of a transaction whose words lie in `W` from word `gs` on. -/
theorem l108Win_verts {W : List ℕ} {gs : ℕ} {Ps : List Path}
    (hW : gs + (Transaction.mk Ps).encode.length ≤ W.length)
    (htx : l108Win W gs (Transaction.mk Ps).encode.length = (Transaction.mk Ps).encode) {k : ℕ}
    (hk : k < Ps.length) :
    l108Win W (gs + pathWordOff Ps k + 1) (Ps[k]'hk).verts.length = (Ps[k]'hk).verts := by
  have hb := l108_vert_bound hk
  apply List.ext_getElem
  · rw [l108Win_length (by wr_omega)]
  · intro i h1 h2
    rw [← List.getD_eq_getElem _ 0 h1, l108Win_getD h2 (by wr_omega), ← List.getD_eq_getElem _ 0,
      show gs + pathWordOff Ps k + 1 + i = gs + (pathWordOff Ps k + 1 + i) by wr_omega,
      List.getD_eq_getElem _ 0 (by wr_omega), l108_tx_getElem hW htx (by wr_omega),
      tx_encode_getElem_vert hk h2]

/-! ## The place of a path -/

/-- The place `pathWordOff Ps j` of path `j` in the words of `⟨Ps⟩`, which lie in the list at `pv`
from word `gs` on. -/
wram_def l108PathOff (pv, gs, j) {
  off := 1
  for k in 0 .. j {
    vl := mem[pv + gs + off]
    el := mem[pv + gs + off + 1 + vl]
    off := off + 2 + vl + el
  }
  return off
}

/-- `l108PathOff` returns the place of path `j`. -/
def l108PathOffSpec (w : ℕ) : Spec (List ℕ × List Path × ℕ × ℕ) where
  pre := fun (W, Ps, gs, j) args => ⨆ (pv : ℕ),
    ⌜args = [pv, gs, j] ∧ 1 < 2 ^ w ∧ j ≤ Ps.length ∧
      gs + (Transaction.mk Ps).encode.length ≤ W.length ∧
      l108Win W gs (Transaction.mk Ps).encode.length = (Transaction.mk Ps).encode ∧
      pv + W.length < 2 ^ w⌝ * Assn.list pv W
  post := fun (W, Ps, gs, j) args r => ⨆ (pv : ℕ),
    ⌜args = [pv, gs, j] ∧ r = pathWordOff Ps j⌝ * Assn.list pv W

/-- `l108PathOff` meets `l108PathOffSpec` in time `45 j + 20`. -/
theorem l108PathOff_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108PathOff) :
    Meets w p f ((l108PathOffSpec w).withCost fun x _ => 45 * x.2.2.2 + 20) := by
  sep_enter ⟨W, Ps, gs, j⟩ with hw hj hW htx hpv
  have hlast := pathWordOff_length Ps
  sep_step
  sep_for (fun k (st : ℕ × ℕ) => ⟨[pv, gs, j, pathWordOff Ps k, k, st.1, st.2],
    k ≤ j, 35 * (j - k) + 5, [Assn.list pv W]⟩) with ⟨vl0, el0⟩
  · have hk : k < Ps.length := by wr_omega
    have hb := pathWordOff_add_le_tx_length hk
    have hl := path_encode_length (Ps[k]'hk)
    have hVL := tx_encode_getElem_vLen hk
    have hEL := tx_encode_getElem_eLen hk
    sep_step
    obtain rfl : vl = (Ps[k]'hk).verts.length := by
      rw [hvl, l108_tx_getElem hW htx (by wr_omega)]; exact hVL
    sep_step
    obtain rfl : el = (Ps[k]'hk).edges.length := by
      rw [hel, l108_tx_getElem' hW htx (i := pathWordOff Ps k + 1 + (Ps[k]'hk).verts.length)
        (by wr_omega) (by wr_omega)]
      exact hEL
    sep_step
    all_goals first
      | wr_omega
      | (rw [pathWordOff_succ hk, hl]; wr_omega)
  · sep_run

/-! ## The test -/

/-- **The answer of the guard test** for side `c`. With one guard `Ps[0]` (of index `m0` in `Q`,
where the group starts at index `s0`), the answer of the scan of the guard in direction
`if m0 < s0 then c else 1 - c`. With more guards, the answer of the scan of guard `2c` when it
is not `0`, and else the answer of the scan of guard `2c + 1`. -/
def L108GuardAns (Ps : List Path) (RX SW : List ℕ) (m0 s0 c r : ℕ) : Prop :=
  (Ps.length = 1 → L108ScanAns (l108Dir (Ps.getD 0 ⟨[], []⟩).verts (if m0 < s0 then c else 1 - c))
    RX SW (c + 1) r) ∧
  (Ps.length ≠ 1 → ∃ r1, L108ScanAns (Ps.getD (2 * c) ⟨[], []⟩).verts RX SW (c + 1) r1 ∧
    (r1 ≠ 0 → r = r1) ∧
    (r1 = 0 → L108ScanAns (Ps.getD (2 * c + 1) ⟨[], []⟩).verts RX SW (c + 1) r))

/-- Every scan has an answer. -/
theorem l108ScanAns_exists (Pd RX SW : List ℕ) (t : ℕ) : ∃ r, L108ScanAns Pd RX SW t r := by
  classical
  by_cases h : ∃ j, j < Pd.length ∧ l108Hit RX SW t (Pd.getD j 0)
  · obtain ⟨hj, hh⟩ := Nat.find_spec h
    refine ⟨Pd.getD (Nat.find h) 0 + 1, Or.inr ⟨Nat.find h, hj, hh, fun i hi hi' => ?_, rfl⟩⟩
    exact Nat.find_min h hi ⟨by wr_omega, hi'⟩
  · exact ⟨0, Or.inl ⟨rfl, fun i hi hi' => h ⟨i, hi, hi'⟩⟩⟩

/-- The words of path `k` of the guards: its number of vertices, and its vertices. -/
theorem l108_guard_path {W : List ℕ} {gs : ℕ} {Ps : List Path}
    (hW : gs + (Transaction.mk Ps).encode.length ≤ W.length)
    (htx : l108Win W gs (Transaction.mk Ps).encode.length = (Transaction.mk Ps).encode) {k : ℕ}
    (hk : k < Ps.length) :
    W[gs + pathWordOff Ps k]'(by have := l108_vert_bound hk; wr_omega) = (Ps[k]'hk).verts.length ∧
      gs + pathWordOff Ps k + 1 + (Ps[k]'hk).verts.length ≤ W.length ∧
      pathWordOff Ps k + 1 + (Ps[k]'hk).verts.length ≤ (Transaction.mk Ps).encode.length ∧
      l108Win W (gs + pathWordOff Ps k + 1) (Ps[k]'hk).verts.length = (Ps[k]'hk).verts := by
  have hb := l108_vert_bound hk
  refine ⟨?_, by wr_omega, hb, l108Win_verts hW htx hk⟩
  rw [l108_tx_getElem hW htx (by wr_omega)]
  exact tx_encode_getElem_vLen hk

/-- The guard test of side `c`: the guards are the paths of the transaction whose words lie in
the list at `pv` from word `gs` on. -/
wram_def l108GuardHit (offP scanP : ℕ) (pv, gs, m0, s0, rx, sw, c) {
  ng := mem[pv + gs]
  j := 2 * c
  dir := 0
  if ng == 1 {
    j := 0
    dir := 1 - c
    if m0 < s0 {
      dir := c
    }
  }
  o1 := offP(pv, gs, j)
  L1 := mem[pv + gs + o1]
  r1 := scanP(pv, gs + o1 + 1, L1, dir, rx, sw, c + 1)
  if 0 < r1 {
    return r1
  }
  if ng == 1 {
    return 0
  }
  o2 := offP(pv, gs, 2 * c + 1)
  L2 := mem[pv + gs + o2]
  r2 := scanP(pv, gs + o2 + 1, L2, 0, rx, sw, c + 1)
  return r2
}

/-- The input of the guard test: the list `W` with the words of the guards `Ps` from word `gs`
on, the mask `RX` and the side words `SW` of the scan, the index `m0` of the first guard, the
start `s0` of the group, and the side `c`. -/
structure L108GuardArg where
  W : List ℕ
  Ps : List Path
  gs : ℕ
  RX : List ℕ
  SW : List ℕ
  m0 : ℕ
  s0 : ℕ
  c : ℕ

/-- `l108GuardHit` returns an answer of the guard test and changes nothing. -/
def l108GuardHitSpec (w : ℕ) : Spec L108GuardArg where
  pre a args := ⨆ (pv : ℕ) (rx : ℕ) (sw : ℕ),
    ⌜args = [pv, a.gs, a.m0, a.s0, rx, sw, a.c] ∧ 3 < 2 ^ w ∧ a.c < 2 ∧
      (a.Ps.length = 1 ∨ 2 * a.c + 1 < a.Ps.length) ∧
      a.gs + (Transaction.mk a.Ps).encode.length ≤ a.W.length ∧
      l108Win a.W a.gs (Transaction.mk a.Ps).encode.length = (Transaction.mk a.Ps).encode ∧
      (∀ P ∈ a.Ps, ∀ v ∈ P.verts, v < a.RX.length ∧ v < a.SW.length) ∧
      pv + a.W.length < 2 ^ w ∧ rx + a.RX.length < 2 ^ w ∧ sw + a.SW.length < 2 ^ w⌝ *
    Assn.list pv a.W * Assn.list rx a.RX * Assn.list sw a.SW
  post a args r := ⨆ (pv : ℕ) (rx : ℕ) (sw : ℕ),
    ⌜args = [pv, a.gs, a.m0, a.s0, rx, sw, a.c] ∧ L108GuardAns a.Ps a.RX a.SW a.m0 a.s0 a.c r⌝ *
    Assn.list pv a.W * Assn.list rx a.RX * Assn.list sw a.SW

/-- The time of the guard test. -/
def l108GuardHitCost (a : L108GuardArg) (_ : List ℕ) : ℕ :=
  120 * (Transaction.mk a.Ps).encode.length + 400

/-- `l108GuardHit` meets `l108GuardHitSpec` in time `l108GuardHitCost`. -/
theorem l108GuardHit_meets {w : ℕ} {p : Program} {f offP scanP : ℕ}
    (hp : p.procs[f]? = some (l108GuardHit offP scanP))
    (hoff : Meets w p offP ((l108PathOffSpec w).withCost fun x _ => 45 * x.2.2.2 + 20))
    (hscan : Meets w p scanP ((l108ScanSpec w).withCost fun x _ => 60 * x.2.2.1 + 20)) :
    Meets w p f ((l108GuardHitSpec w).withCost l108GuardHitCost) := by
  sep_enter ⟨W, Ps, gs, RX, SW, m0, s0, c⟩ with hw hc hPs hW htx hv hpv hrx hsw
  unfold l108GuardHitCost
  have h0 := l108_tx_getElem hW htx (i := 0) (by simp [Transaction.encode])
  rw [l108_tx_length_word] at h0
  have htl : 0 < (Transaction.mk Ps).encode.length := by simp [Transaction.encode]
  have hgs : gs < W.length := by wr_omega
  sep_step
  sep_step
  sep_step
  sep_step
  · -- one guard
    have hP1 : Ps.length = 1 := by rw [← h0]; simpa using hcond
    have hk0 : 0 < Ps.length := by wr_omega
    obtain ⟨hL0, hb0, hb0', hwin0⟩ := l108_guard_path hW htx hk0
    have hvw : ∀ v ∈ l108Win W (gs + pathWordOff Ps 0 + 1) (Ps[0]'hk0).verts.length,
        v < RX.length ∧ v < SW.length := by
      rw [hwin0]; exact hv _ (List.getElem_mem _)
    have hans : ∀ {d r : ℕ}, d = (if m0 < s0 then c else 1 - c) →
        L108ScanAns (l108Dir (l108Win W (gs + pathWordOff Ps 0 + 1) (Ps[0]'hk0).verts.length) d)
          RX SW (c + 1) r → L108GuardAns Ps RX SW m0 s0 c r := by
      intro d r hd h
      rw [hwin0, ← List.getD_eq_getElem _ ⟨[], []⟩ hk0, hd] at h
      exact ⟨fun _ => h, fun h' => absurd hP1 h'⟩
    have hans0 : ∀ {d : ℕ}, d = (if m0 < s0 then c else 1 - c) →
        L108ScanAns (l108Dir (l108Win W (gs + pathWordOff Ps 0 + 1) (Ps[0]'hk0).verts.length) d)
          RX SW (c + 1) 0 → L108GuardAns Ps RX SW m0 s0 c 0 := fun hd h => hans hd h
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    · sep_step
      sep_step
      sep_step
      rw [hL0] at hL1
      subst hL1
      sep_step from (W, gs + pathWordOff Ps 0 + 1, (Ps[0]'hk0).verts.length, RX, SW, c, c + 1)
      sep_step
      · sep_run
        all_goals first
          | wr_omega
          | exact hans (ite_eq_left hcond_1).symm h
      · sep_step
        sep_run
        all_goals first
          | wr_omega
          | (obtain rfl : r1 = 0 := by wr_omega
             exact hans (ite_eq_left hcond_1).symm h)
    · sep_step
      sep_step
      sep_step
      rw [hL0] at hL1
      subst hL1
      sep_step from (W, gs + pathWordOff Ps 0 + 1, (Ps[0]'hk0).verts.length, RX, SW, 1 - c, c + 1)
      sep_step
      · sep_run
        all_goals first
          | wr_omega
          | exact hans (ite_eq_right (by wr_omega)).symm h
      · sep_step
        sep_run
        all_goals first
          | wr_omega
          | (obtain rfl : r1 = 0 := by wr_omega
             exact hans (ite_eq_right (by wr_omega)).symm h)
  · -- four guards
    have hP4 : 2 * c + 1 < Ps.length := by
      rcases hPs with h | h
      · exact absurd (by have := h0; simp only [Nat.add_zero] at this; wr_omega) hcond
      · exact h
    have hk1 : 2 * c < Ps.length := by wr_omega
    obtain ⟨hL1', hb1, hb1', hwin1⟩ := l108_guard_path hW htx hk1
    obtain ⟨hL2', hb2, hb2', hwin2⟩ := l108_guard_path hW htx hP4
    have hvw1 : ∀ v ∈ l108Win W (gs + pathWordOff Ps (2 * c) + 1) (Ps[2 * c]'hk1).verts.length,
        v < RX.length ∧ v < SW.length := by
      rw [hwin1]; exact hv _ (List.getElem_mem _)
    have hvw2 : ∀ v ∈ l108Win W (gs + pathWordOff Ps (2 * c + 1) + 1)
        (Ps[2 * c + 1]'hP4).verts.length, v < RX.length ∧ v < SW.length := by
      rw [hwin2]; exact hv _ (List.getElem_mem _)
    have hne : Ps.length ≠ 1 := by wr_omega
    have hans : ∀ {r1 r : ℕ}, L108ScanAns (l108Dir (l108Win W (gs + pathWordOff Ps (2 * c) + 1)
        (Ps[2 * c]'hk1).verts.length) 0) RX SW (c + 1) r1 → (r1 ≠ 0 → r = r1) →
        (r1 = 0 → L108ScanAns (l108Dir (l108Win W (gs + pathWordOff Ps (2 * c + 1) + 1)
          (Ps[2 * c + 1]'hP4).verts.length) 0) RX SW (c + 1) r) →
        L108GuardAns Ps RX SW m0 s0 c r := by
      intro r1 r h1 e1 h2
      simp only [l108Dir, ↓reduceIte, hwin1, hwin2] at h1 h2
      rw [← List.getD_eq_getElem _ ⟨[], []⟩ hk1] at h1
      rw [← List.getD_eq_getElem _ ⟨[], []⟩ hP4] at h2
      exact ⟨fun h => absurd h hne, fun _ => ⟨r1, h1, e1, h2⟩⟩
    sep_step
    sep_step
    sep_step
    subst ho1
    rw [hL1'] at hL1
    subst hL1
    sep_step from (W, gs + pathWordOff Ps (2 * c) + 1, (Ps[2 * c]'hk1).verts.length, RX, SW, 0,
      c + 1)
    sep_step
    · sep_run
      all_goals first
        | wr_omega
        | exact hans h (fun _ => rfl) (fun h0 => by wr_omega)
    · sep_step
      sep_step
      sep_step
      sep_step
      subst ho2
      sep_step
      rw [hL2'] at hL2
      subst hL2
      sep_step from (W, gs + pathWordOff Ps (2 * c + 1) + 1, (Ps[2 * c + 1]'hP4).verts.length, RX,
        SW, 0, c + 1)
      sep_run
      all_goals first
        | wr_omega
        | exact hans h (fun h0 => by wr_omega) (fun _ => by assumption)

/-! ## What the answer means -/

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable {dr : I.Drawn D} (sp : dr.Sep)

theorem guardPaths_length : dr.pc.guardPaths.length = dr.pc.guards.length := by
  simp [PlanarChoice.guardPaths]

/-- **The guard test of side `c`**, on the guards of the rectangle, the mask
of the region at level `x` and the side words before the fans: a nonzero answer is `z + 1` for
the vertex `z` of an arm, and the answer `0` means that the cross is the witness. -/
theorem guard_hit (c : Fin 2) {r : ℕ}
    (h : L108GuardAns dr.pc.guardPaths (dr.rxMask (x := x)) (swWords sp)
      ((dr.pc.guards.map Fin.val).getD 0 0) dr.pc.sel0 c.1 r) :
    (r ≠ 0 → ∃ ad : ArmData sp (toOp c), ad.z = r - 1) ∧ (r = 0 → CrossW sp c) := by
  rcases dr.pc.guards_spec with ⟨m, hm, -⟩ | ⟨gL1, gL2, gR1, gR2, hg4, -⟩
  · have h1 := h.1 (by rw [guardPaths_length, hm]; rfl)
    rw [dr.pc.guardPaths_getD 0 (by rw [hm]; simp)] at h1
    simp only [hm, List.map_cons, List.map_nil, List.getD_cons_zero] at h1
    obtain ⟨hr, had⟩ := side_one sp hm c h1
    exact ⟨fun _ => had, fun h0 => absurd h0 hr⟩
  · have h4 : dr.pc.guards.length = 4 := by rw [hg4]; rfl
    obtain ⟨r1, hs1, e1, e2⟩ := h.2 (by rw [guardPaths_length, h4]; decide)
    have hc := c.2
    rw [dr.pc.guardPaths_getD _ (by wr_omega)] at hs1
    obtain ⟨r2, hs2⟩ := l108ScanAns_exists (dr.pc.guardPaths.getD (2 * c.1 + 1) ⟨[], []⟩).verts
      (dr.rxMask (x := x)) (swWords sp) (c.1 + 1)
    have hs2' := fun h0 => e2 h0
    rw [dr.pc.guardPaths_getD _ (by wr_omega)] at hs2 hs2'
    obtain ⟨a1, -, -⟩ := side_four sp rfl h4 c hs1 hs2
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · by_cases h0 : r1 = 0
      · exact (side_four sp rfl h4 c hs1 (hs2' h0)).2.1 hr
      · rw [e1 h0]; exact a1 h0
    · by_cases h0 : r1 = 0
      · exact (side_four sp rfl h4 c hs1 (hs2' h0)).2.2 h0 hr
      · exact absurd (hr ▸ e1 h0).symm h0

end Drawn

end SplitInput

end

end MinorDecomp

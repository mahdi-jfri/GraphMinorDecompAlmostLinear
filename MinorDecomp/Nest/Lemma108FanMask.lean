module

public import MinorDecomp.Nest.Lemma108MarkOps
public import WordRAM.Std.ListFacts
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The masks of the fan network (a step of `splitEntry`, two loops)

The fan network of side `o` has the vertices `HV sp o`: the vertices of the
region at level `2x` off `Z₂` whose side before the fans is `o`. The fan cut grows in the component
`VH` of `z` in the network. Two loops over the vertices write the masks that the program needs.

* `l108NHV` writes the mask of the vertices *off* the network: `0` at a vertex with a positive word
  in the mask of the region, the word `0` in the mask of `Z₂` and the side word `t`, and `1`
  elsewhere. With it, `l108EdgeOff` (`Lemma108MarkOps.lean`) keeps the edges of the network with
  both ends in the network.
* `l108VHM` writes the mask of the component of `z`: `1` at a vertex in the network whose
  component label is the label of `z`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## The vertices off the network -/

/-- The mask of the vertices off the network: `0` at `v` when `R2[v] > 0`, `ZM[v] = 0` and
`SW[v] = t`, and `1` elsewhere. -/
def l108NHVW (n : ℕ) (R2 ZM SW : List ℕ) (t : ℕ) : List ℕ :=
  List.ofFn fun v : Fin n => if 0 < R2.getD v 0 ∧ ZM.getD v 0 = 0 ∧ SW.getD v 0 = t then 0 else 1

@[sep_len] theorem l108NHVW_length (n : ℕ) (R2 ZM SW : List ℕ) (t : ℕ) :
    (l108NHVW n R2 ZM SW t).length = n := by
  simp [l108NHVW]

theorem l108NHVW_getD {n : ℕ} (R2 ZM SW : List ℕ) (t : ℕ) {v : ℕ} (hv : v < n) :
    (l108NHVW n R2 ZM SW t).getD v 0 =
      if 0 < R2.getD v 0 ∧ ZM.getD v 0 = 0 ∧ SW.getD v 0 = t then 0 else 1 := by
  rw [List.getD_eq_getElem _ _ (by rw [l108NHVW_length]; exact hv)]
  simp [l108NHVW]

/-- Write the mask of the vertices off the network at `dst`. -/
wram_def l108NHV (n, r2, zm, sw, t, dst) {
  for v in 0 .. n {
    x1 := mem[r2 + v]
    x2 := mem[zm + v]
    x3 := mem[sw + v]
    y1 := 0 < x1
    y2 := x2 < 1
    y3 := x3 == t
    s := y1 + y2 + y3
    y := s < 3
    mem[dst + v] := y
  }
  return 0
}

/-- `l108NHV` writes `l108NHVW` in a free block. -/
def l108NHVSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, R2, ZM, SW, t) args => ⨆ (r2 : ℕ) (zm : ℕ) (sw : ℕ) (dst : ℕ),
    ⌜args = [n, r2, zm, sw, t, dst] ∧ 3 < 2 ^ w ∧ R2.length = n ∧ ZM.length = n ∧
      SW.length = n ∧ r2 + n < 2 ^ w ∧ zm + n < 2 ^ w ∧ sw + n < 2 ^ w ∧ dst + n < 2 ^ w⌝ *
    Assn.list r2 R2 * Assn.list zm ZM * Assn.list sw SW * Assn.free dst n
  post := fun (n, R2, ZM, SW, t) args r => ⨆ (r2 : ℕ) (zm : ℕ) (sw : ℕ) (dst : ℕ),
    ⌜args = [n, r2, zm, sw, t, dst] ∧ r = 0⌝ *
    Assn.list r2 R2 * Assn.list zm ZM * Assn.list sw SW * Assn.list dst (l108NHVW n R2 ZM SW t)

theorem l108_nhv_val (x1 x2 x3 t : ℕ) :
    (if (if 0 < x1 then 1 else 0) + (if x2 < 1 then 1 else 0) + (if x3 = t then 1 else 0) < 3
      then 1 else 0) = if 0 < x1 ∧ x2 = 0 ∧ x3 = t then 0 else 1 := by
  split_ifs <;> wr_omega

/-- `l108NHV` meets `l108NHVSpec` in time `60 n + 20`. -/
theorem l108NHV_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108NHV) :
    Meets w p f ((l108NHVSpec w).withCost fun x _ => 60 * x.1 + 20) := by
  sep_enter ⟨n, R2, ZM, SW, t⟩ with hw hR2 hZM hSW hr2 hzm hsw hdst
  sep_apply (show Assn.free dst n = Assn.list dst
      ((l108NHVW n R2 ZM SW t).take 0 ++ (List.replicate n 0).drop 0) by simp [Assn.free])
  sep_for (fun v (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[n, r2, zm, sw, t, dst, v, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
      st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
    v ≤ n, 50 * (n - v) + 3,
    [Assn.list r2 R2, Assn.list zm ZM, Assn.list sw SW,
      Assn.list dst ((l108NHVW n R2 ZM SW t).take v ++ (List.replicate n 0).drop v)]⟩)
    with ⟨x10, x20, x30, y10, y20, y30, s0, y0⟩
  · sep_run
    all_goals try first
      | wr_omega
      | (rw [hy1, hy2]; split_ifs <;> wr_omega)
      | (rw [hy1, hy2, hy3]; split_ifs <;> wr_omega)
    apply set_take_append_drop (by rw [l108NHVW_length]; wr_omega)
      (by rw [l108NHVW_length]; simp)
    rw [← List.getD_eq_getElem _ 0, l108NHVW_getD R2 ZM SW t hhi, hy, hs, hy1, hy2, hy3,
      l108_nhv_val]
    simp only [List.getD_eq_getElem _ _ (show v < R2.length by wr_omega),
      List.getD_eq_getElem _ _ (show v < ZM.length by wr_omega),
      List.getD_eq_getElem _ _ (show v < SW.length by wr_omega)]
  · sep_run
    rw [List.take_of_length_le (by rw [l108NHVW_length]), List.drop_eq_nil_of_le (by simp),
      List.append_nil]

/-! ## The component of `z` -/

/-- The mask of the component of `z`: `1` at `v` when `NH[v] = 0` and `v` has the label of `z`. -/
def l108VHW (n : ℕ) (NH Lab : List ℕ) (z : ℕ) : List ℕ :=
  List.ofFn fun v : Fin n => if NH.getD v 0 = 0 ∧ Lab.getD v 0 = Lab.getD z 0 then 1 else 0

@[sep_len] theorem l108VHW_length (n : ℕ) (NH Lab : List ℕ) (z : ℕ) :
    (l108VHW n NH Lab z).length = n := by
  simp [l108VHW]

theorem l108VHW_getD {n : ℕ} (NH Lab : List ℕ) (z : ℕ) {v : ℕ} (hv : v < n) :
    (l108VHW n NH Lab z).getD v 0 =
      if NH.getD v 0 = 0 ∧ Lab.getD v 0 = Lab.getD z 0 then 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [l108VHW_length]; exact hv)]
  simp [l108VHW]

/-- Write the mask of the component of `z` at `dst`. -/
wram_def l108VHM (n, nh, lab, z, dst) {
  lz := mem[lab + z]
  for v in 0 .. n {
    x1 := mem[nh + v]
    x2 := mem[lab + v]
    y1 := x1 < 1
    y2 := x2 == lz
    s := y1 + y2
    y := 1 < s
    mem[dst + v] := y
  }
  return 0
}

/-- `l108VHM` writes `l108VHW` in a free block. -/
def l108VHMSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, NH, Lab, z) args => ⨆ (nh : ℕ) (lab : ℕ) (dst : ℕ),
    ⌜args = [n, nh, lab, z, dst] ∧ 3 < 2 ^ w ∧ NH.length = n ∧ Lab.length = n ∧ z < n ∧
      nh + n < 2 ^ w ∧ lab + n < 2 ^ w ∧ dst + n < 2 ^ w⌝ *
    Assn.list nh NH * Assn.list lab Lab * Assn.free dst n
  post := fun (n, NH, Lab, z) args r => ⨆ (nh : ℕ) (lab : ℕ) (dst : ℕ),
    ⌜args = [n, nh, lab, z, dst] ∧ r = 0⌝ *
    Assn.list nh NH * Assn.list lab Lab * Assn.list dst (l108VHW n NH Lab z)

theorem l108_vh_val (x1 x2 l : ℕ) :
    (if 1 < (if x1 < 1 then 1 else 0) + (if x2 = l then 1 else 0) then 1 else 0) =
      if x1 = 0 ∧ x2 = l then 1 else 0 := by
  split_ifs <;> wr_omega

/-- `l108VHM` meets `l108VHMSpec` in time `50 n + 20`. -/
theorem l108VHM_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108VHM) :
    Meets w p f ((l108VHMSpec w).withCost fun x _ => 50 * x.1 + 20) := by
  sep_enter ⟨n, NH, Lab, z⟩ with hw hNH hLab hz hnh hlab hdst
  sep_apply (show Assn.free dst n = Assn.list dst
      ((l108VHW n NH Lab z).take 0 ++ (List.replicate n 0).drop 0) by simp [Assn.free])
  sep_step
  sep_for (fun v (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[n, nh, lab, z, dst, Lab[z]'(by wr_omega), v, st.1, st.2.1, st.2.2.1, st.2.2.2.1,
      st.2.2.2.2.1, st.2.2.2.2.2],
    v ≤ n, 40 * (n - v) + 3,
    [Assn.list nh NH, Assn.list lab Lab,
      Assn.list dst ((l108VHW n NH Lab z).take v ++ (List.replicate n 0).drop v)]⟩)
    with ⟨x10, x20, y10, y20, s0, y0⟩
  · sep_run
    all_goals try first
      | wr_omega
      | (rw [hy1, hy2]; split_ifs <;> wr_omega)
    apply set_take_append_drop (by rw [l108VHW_length]; wr_omega)
      (by rw [l108VHW_length]; simp)
    rw [← List.getD_eq_getElem _ 0, l108VHW_getD NH Lab z hhi, hy, hy1, hy2, l108_vh_val]
    simp only [List.getD_eq_getElem _ _ (show v < NH.length by wr_omega),
      List.getD_eq_getElem _ _ (show v < Lab.length by wr_omega),
      List.getD_eq_getElem _ _ (show z < Lab.length by wr_omega)]
  · sep_run
    rw [List.take_of_length_le (by rw [l108VHW_length]), List.drop_eq_nil_of_le (by simp),
      List.append_nil]

end

end MinorDecomp

module

public import MinorDecomp.Drivers.SmallSocietyCells
public import MinorDecomp.Drivers.SmallSocietyCellDepth
public import MinorDecomp.Drivers.SmallSocietyCellMember
public import MinorDecomp.Drivers.SmallSocietyCellLocal
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Searching the nonzero label code tests the existential in `NodeMap.IsNode`. -/
theorem NodeMap.isNode_iff_mem_labelWords (M : NodeMap) (v : ℕ) :
    M.IsNode v ↔ v + 1 ∈ List.ofFn (fun i => labCode (M.lab i)) := by
  rw [NodeMap.IsNode, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by simp [hi, labCode]⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    cases hl : M.lab i with
    | none => simp [hl, labCode] at hi
    | some u => simpa [hl, labCode] using hi

/-- Test whether a label is present on any flag. -/
wram_def checkedIsNode (findWord : ℕ) (a, n, v) {
  found := findWord(a, n, v + 1)
  if found < n { return 1 } else { return 0 }
}

/-- Search preserves the flag labels and returns the node-membership bit. -/
def checkedIsNodeSpec (w : ℕ) : Spec (NodeMap × ℕ) where
  pre := fun (M, v) args => ⨆ a : ℕ,
    ⌜args = [a, M.F, v] ∧ a + M.F < 2 ^ w ∧ v + 1 < 2 ^ w⌝ *
    Assn.list a (List.ofFn fun i => labCode (M.lab i)) * $ ((20 * M.F + 100 : ℕ) : ℤ)
  post := fun (M, v) args r => ⨆ a : ℕ,
    ⌜args = [a, M.F, v] ∧ r ≤ 1 ∧ (r = 1 ↔ M.IsNode v)⌝ *
    Assn.list a (List.ofFn fun i => labCode (M.lab i))

/-- A single standard search suffices for the node test. -/
theorem checkedIsNode_meets {w : ℕ} {p : Program} {f findWord : ℕ}
    (hp : p.procs[f]? = some (checkedIsNode findWord))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (checkedIsNodeSpec w) := by
  have hcall := find_meets (w := w) hFind
  sep_enter ⟨M, v⟩ with ha hv
  let ls := List.ofFn fun i => labCode (M.lab i)
  have hl : ls.length = M.F := List.length_ofFn
  sep_step from (ls, v + 1)
  have hBefore : ∀ i < found, ls.getD i 0 ≠ v + 1 := by assumption
  have hHit : found < ls.length → ls.getD found 0 = v + 1 := by assumption
  have hfound := findResult_lt_iff_mem ls (v + 1) found hBefore hHit
  have hNode : found < M.F ↔ M.IsNode v := by simpa only [hl, M.isNode_iff_mem_labelWords] using hfound
  sep_run
  all_goals rw [← hNode]
  all_goals wr_omega

/-- Check the node-terminal condition of `Rendition.IsRendition` (Section 4) on one cell. -/
wram_def checkedCellNodePorts (node findWord : ℕ) (a, F, vs, nv, ps, np) {
  for i in 0 .. nv {
    v := mem[vs + i]
    named := node(a, F, v)
    if named == 1 {
      pos := findWord(ps, np, v)
      if pos == np { return 0 }
    }
  }
  return 1
}

/-- The input contains the label, vertex and terminal lists. Each cell vertex must
already have passed the range check, so its label code fits. -/
def checkedCellNodePortsSpec (w : ℕ) : Spec (NodeMap × Cell) where
  pre := fun (M, C) args => ⨆ (a : ℕ) (vs : ℕ) (ps : ℕ),
    ⌜args = [a, M.F, vs, C.verts.length, ps, C.ports.length] ∧
      a + M.F < 2 ^ w ∧ vs + C.verts.length < 2 ^ w ∧ ps + C.ports.length < 2 ^ w ∧
      1 < 2 ^ w ∧ (∀ v ∈ C.verts, v + 1 < 2 ^ w)⌝ *
    Assn.list a (List.ofFn fun i => labCode (M.lab i)) * Assn.list vs C.verts * Assn.list ps C.ports *
    $ (((20 * M.F + 20 * C.ports.length + 200) * C.verts.length + 60 : ℕ) : ℤ)
  post := fun (M, C) args r => ⨆ (a : ℕ) (vs : ℕ) (ps : ℕ),
    ⌜args = [a, M.F, vs, C.verts.length, ps, C.ports.length] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ v ∈ C.verts, M.IsNode v → v ∈ C.ports)⌝ *
    Assn.list a (List.ofFn fun i => labCode (M.lab i)) * Assn.list vs C.verts * Assn.list ps C.ports

/-- The loop maintains the node-terminal implication on the processed prefix. -/
theorem checkedCellNodePorts_meets {w : ℕ} {p : Program} {f node findWord : ℕ}
    (hp : p.procs[f]? = some (checkedCellNodePorts node findWord))
    (hNode : Meets w p node (checkedIsNodeSpec w))
    (hFind : p.procs[findWord]? = some WordRAM.Std.find) :
    Meets w p f (checkedCellNodePortsSpec w) := by
  have hFindSpec := find_meets (w := w) hFind
  sep_enter ⟨M, C⟩ with ha hv hp' hw hfit
  let ls := List.ofFn fun i => labCode (M.lab i)
  let good (x : ℕ) : Prop := M.IsNode x → x ∈ C.ports
  sep_for (fun i (r : ℕ × ℕ × ℕ) =>
    ⟨[a, M.F, vs, C.verts.length, ps, C.ports.length, i, r.1, r.2.1, r.2.2],
      i ≤ C.verts.length ∧ (∀ j < i, good (C.verts.getD j 0)),
      (20 * M.F + 20 * C.ports.length + 175) * (C.verts.length - i) + 5,
      [Assn.list a ls, Assn.list vs C.verts, Assn.list ps C.ports]⟩) with ⟨v, named, pos⟩
  · have hword := hfit C.verts[i] (List.getElem_mem hhi)
    sep_step
    sep_step from (M, C.verts[i])
    have hNamed : named_1 = 1 ↔ M.IsNode C.verts[i] := by assumption
    have hNext (hGood : good C.verts[i]) : ∀ j < i + 1, good (C.verts.getD j 0) := by
      intro j hj
      rcases Nat.lt_or_eq_of_le (show j ≤ i by wr_omega) with h | rfl
      · exact hinv_1 _ h
      · simpa only [List.getD_eq_getElem _ _ hhi] using hGood
    subst v_1
    sep_step
    · sep_step from (C.ports, C.verts[i]) with hPos hBefore hHit
      have hMem := findResult_lt_iff_mem C.ports C.verts[i] _ hBefore hHit
      sep_step
      · sep_run
        · have hleft : (1 : ℤ) ≤ (C.verts.length : ℤ) - i := by wr_omega
          have hs := mul_le_mul_of_nonneg_left hleft
            (show (0 : ℤ) ≤ 20 * M.F + 20 * C.ports.length + 175 by positivity)
          push_cast
          wr_linarith only [hs]
        exact ⟨fun h => by wr_omega, fun hall => by
          have hm := hall _ (List.getElem_mem hhi) (hNamed.mp hcond)
          have := hMem.mpr hm
          wr_omega⟩
      · sep_run
        exact hNext (fun _ => hMem.mp (by wr_omega))
    · sep_run
      exact hNext (fun hn => (hcond (hNamed.mpr hn)).elim)
  · sep_run
    refine ⟨fun _ v hv' => ?_, fun _ => rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv'
    simpa only [List.getD_eq_getElem _ _ hi] using hinv_1 i (by wr_omega)

def packedCellOK (G : Graph) (M : NodeMap) (C : Cell) (d ordinary : ℕ) : Prop :=
  ValidRenditionCell G M C ∧ (ordinary = 1 → C.ports.length ≤ 3) ∧ cellDepthOK G C d ∧
    ∀ v ∈ C.verts, M.IsNode v → v ∈ C.ports

def packedCellCost (G : Graph) (M : NodeMap) (C : Cell) (d : ℕ) : ℕ :=
  renditionCellCost M C + cellDepthCost G C d +
    ((20 * M.F + 20 * C.ports.length + 200) * C.verts.length + 60) + 400

/-- Read the full cell and issue the section-2 checks on its three arrays. -/
wram_def checkedPackedCell (localOK depthOK nodePorts : ℕ)
    (ea, m, cap, a, b, lab, F, c, bound, ordinary, h, faceOut) {
  np := mem[c]
  ps := c + 1
  vh := ps + np
  nv := mem[vh]
  vs := vh + 1
  eh := vs + nv
  ne := mem[eh]
  es := eh + 1
  face := mem[es + ne]
  mem[faceOut] := face
  if 3 < ordinary * np { return 0 }
  localGood := localOK(ea, m, cap, a, b, lab, F, ps, np, vs, nv, es, ne, face, h)
  if localGood == 0 { return 0 }
  depthGood := depthOK(ea, m, cap, es, ne, ps, np, bound, h + np)
  nodeGood := nodePorts(lab, F, vs, nv, ps, np)
  return depthGood * nodeGood
}

def checkedPackedCellSpec (w : ℕ) : Spec (Graph × NodeMap × Cell × ℕ × ℕ × ℕ) where
  pre := fun (G, M, C, d, ordinary, old) args =>
    ⨆ (ea : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (c : ℕ) (h : ℕ) (faceOut : ℕ),
    ⌜args = [ea, G.m, G.n, a, b, lab, M.F, c, d, ordinary, h, faceOut] ∧
      ea + G.m + G.m < 2 ^ w ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ lab + M.F < 2 ^ w ∧
      c + C.encode.length < 2 ^ w ∧ h + C.ports.length + cellDepthSpace G < 2 ^ w ∧
      G.n < 2 ^ w ∧ d + 1 < 2 ^ w ∧ C.ports.length + C.ports.length + 1 < 2 ^ w ∧ 3 < 2 ^ w ∧ ordinary ≤ 1 ∧
      Function.Involutive M.t0 ∧ Function.Involutive M.t1⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) * Assn.list lab (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list c C.encode * Assn.block h C.ports.length * Assn.block (h + C.ports.length) (cellDepthSpace G) *
    (faceOut ↦ old) * $ (packedCellCost G M C d : ℤ)
  post := fun (G, M, C, d, ordinary, _) args r =>
    ⨆ (ea : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (c : ℕ) (h : ℕ) (faceOut : ℕ),
    ⌜args = [ea, G.m, G.n, a, b, lab, M.F, c, d, ordinary, h, faceOut] ∧
      r ≤ 1 ∧ (r = 1 ↔ packedCellOK G M C d ordinary)⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) * Assn.list lab (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list c C.encode * Assn.block h C.ports.length * Assn.block (h + C.ports.length) (cellDepthSpace G) *
    (faceOut ↦ C.face)

private theorem bit_mul_iff {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  have h0 : a = 0 ∨ a = 1 := by wr_omega
  have h1 : b = 0 ∨ b = 1 := by wr_omega
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> decide

set_option maxHeartbeats 300000 in
/-- The packed-cell procedure decides the conjunction of its component tests. -/
theorem checkedPackedCell_meets {w : ℕ} {p : Program} {f localOK depthOK nodePorts : ℕ}
    (hp : p.procs[f]? = some (checkedPackedCell localOK depthOK nodePorts))
    (hLocal : Meets w p localOK (checkedRenditionCellSpec w))
    (hDepth : Meets w p depthOK (checkedCellDepthSpec w))
    (hNodePorts : Meets w p nodePorts (checkedCellNodePortsSpec w)) :
    Meets w p f (checkedPackedCellSpec w) := by
  sep_enter ⟨G, M, C, d, ordinary, old⟩
  have hlen := cell_encode_length C
  simp only [packedCellCost]
  sep_apply cell_encode_layout C c
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  have hord : ordinary * np ≤ 3 ↔ (ordinary = 1 → C.ports.length ≤ 3) := by
    have hOrd : ordinary ≤ 1 := by assumption
    obtain hOrd | hOrd : ordinary = 0 ∨ ordinary = 1 := by wr_omega
    · simp [hOrd]
    · simp [hOrd, hnp]
  have hprodFit : ordinary * np < 2 ^ w := by
    have hOrd : ordinary ≤ 1 := by assumption
    have hnpFits : np < 2 ^ w := by wr_omega
    exact lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right np hOrd) hnpFits
  sep_step
  · have hBad : (0 : ℕ) = 1 ↔ packedCellOK G M C d ordinary := by
      refine ⟨fun h => by wr_omega, fun h => ?_⟩
      have hc := hord.mpr h.2.1
      wr_omega
    sep_apply (cell_encode_layout C c).symm
    simp only [Nat.cast_add]
    sep_run
  · have hOrd := hord.mp hcond
    sep_step
    sep_step from (G, M, C)
    have hlocal : localGood = 1 ↔ ValidRenditionCell G M C := by assumption
    have hbit : localGood ≤ 1 := by assumption
    sep_step
    · have hBad : (0 : ℕ) = 1 ↔ packedCellOK G M C d ordinary := by
        refine ⟨fun h => by wr_omega, fun h => ?_⟩
        have := hlocal.mpr h.1
        wr_omega
      sep_apply (cell_encode_layout C c).symm
      simp only [Nat.cast_add]
      sep_run
    · have hvalid := hlocal.mp (by wr_omega)
      have hverts : ∀ v ∈ C.verts, v < G.n := hvalid.2.2.1
      have hn : ∀ v ∈ C.verts, v + 1 < 2 ^ w := by
        intro v hv
        have := hverts v hv
        wr_omega
      have hports := hvalid.1
      have hinc := hvalid.2.2.2.2
      sep_step
      sep_step from (G, C, d)
      have hd : depthGood = 1 ↔ cellDepthOK G C d := by assumption
      have hdb : depthGood ≤ 1 := by assumption
      sep_step from (M, C)
      have hn' : nodeGood = 1 ↔ ∀ v ∈ C.verts, M.IsNode v → v ∈ C.ports := by assumption
      have hnb : nodeGood ≤ 1 := by assumption
      have hb : depthGood * nodeGood ≤ 1 := Nat.mul_le_mul hdb hnb
      have hGood : depthGood * nodeGood = 1 ↔ packedCellOK G M C d ordinary := by
        rw [bit_mul_iff hdb hnb, hd, hn', packedCellOK]
        exact ⟨fun h => ⟨hvalid, hOrd, h.1, h.2⟩, fun h => h.2.2⟩
      sep_apply (cell_encode_layout C c).symm
      simp only [Nat.cast_add]
      sep_run

end MinorDecomp

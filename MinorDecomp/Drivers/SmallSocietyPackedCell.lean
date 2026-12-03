module

public import MinorDecomp.Drivers.SmallSocietyCellDepth
public import MinorDecomp.Drivers.SmallSocietyCellMember
public import MinorDecomp.Drivers.SmallSocietyCellLocal
public import MinorDecomp.Drivers.SmallSocietyNodeMembership
import WordRAM.Sep.Tactic

/-!
# Checking one packed rendition cell

Decode the fields of a validated cell record, save its face flag for
the distinctness check, and test the local, cylindrical and depth conditions.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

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

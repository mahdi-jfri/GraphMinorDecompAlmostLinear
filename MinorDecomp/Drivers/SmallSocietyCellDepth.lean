module

public import MinorDecomp.Drivers.SmallSocietyDepthContext
public import MinorDecomp.Drivers.SmallSocietyMask
import WordRAM.Sep.Tactic

/-!
# Depth of a rendition cell

Only vortices have a depth test. Build the masked graph once and search
for a transaction whose order exceeds the bound.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

def cellDepthLimit (G : Graph) : ℕ := 4 * G.n + 2

def cellDepthSpace (G : Graph) : ℕ := G.m + G.m + 7 + cellDepthLimit G + (3 * cellDepthLimit G + 8)

def cellDepthCost (G : Graph) (C : Cell) (d : ℕ) : ℕ :=
  let x : DepthTestData := ⟨cellCheckSociety G C, 0, 0, d + 1, 0⟩
  (20 * C.edges.length + 200) * G.m + 40 + (14 * (G.m + G.m) + 10) +
    (scanDepthRoundCost (depthTestCost x) (cellDepthLimit G) (4 * G.n + G.m + 3) + 15) *
      (cellDepthLimit G + 1) + 500

def cellDepthOK (G : Graph) (C : Cell) (d : ℕ) : Prop :=
  4 ≤ C.ports.length → ∀ T : Transaction,
    T.IsTransactionIn G {v | v ∈ C.verts} {j | j ∈ C.edges} C.ports → T.paths.length ≤ d

/-- Initialize the graph and argument record that remain fixed during the scan. -/
wram_def checkedCellDepth (fill build pack scan : ℕ) (ea, m, cap, es, ne, ps, np, bound, h) {
  if np < 4 { return 1 }
  span := m + m
  info := h + span
  buf := info + 7
  lim := 4 * cap + 2
  scratch := buf + lim
  packed := pack(info, h, m, cap, ps, np, bound + 1, scratch)
  cleared := fill(h, span, 0)
  made := build(ea, m, es, ne, h)
  bad := scan(info, buf, lim, lim + m + 1)
  return 1 - bad
}

def checkedCellDepthSpec (w : ℕ) : Spec (Graph × Cell × ℕ) where
  pre := fun (G, C, d) args => ⨆ (ea : ℕ) (es : ℕ) (ps : ℕ) (h : ℕ),
    ⌜args = [ea, G.m, G.n, es, C.edges.length, ps, C.ports.length, d, h] ∧
      ea + G.m + G.m < 2 ^ w ∧ es + C.edges.length < 2 ^ w ∧ ps + C.ports.length < 2 ^ w ∧
      h + cellDepthSpace G < 2 ^ w ∧ d + 1 < 2 ^ w ∧
      C.ports.length + C.ports.length + 1 < 2 ^ w ∧ C.ports.Nodup ∧
      (∀ v ∈ C.verts, v < G.n) ∧ (∀ j ∈ C.edges, CellContainsEdge G C.verts j)⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list es C.edges * Assn.list ps C.ports *
    Assn.block h (cellDepthSpace G) * $ (cellDepthCost G C d : ℤ)
  post := fun (G, C, d) args r => ⨆ (ea : ℕ) (es : ℕ) (ps : ℕ) (h : ℕ),
    ⌜args = [ea, G.m, G.n, es, C.edges.length, ps, C.ports.length, d, h] ∧
      r ≤ 1 ∧ (r = 1 ↔ cellDepthOK G C d)⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list es C.edges * Assn.list ps C.ports *
    Assn.block h (cellDepthSpace G)

private theorem depth_space_layout (G : Graph) (h : ℕ) :
    Assn.block h (cellDepthSpace G) =
      Assn.block h (G.m + G.m) * Assn.block (h + (G.m + G.m)) 7 *
      Assn.block (h + (G.m + G.m) + 7) (cellDepthLimit G) *
      Assn.block (h + (G.m + G.m) + 7 + cellDepthLimit G) (3 * cellDepthLimit G + 8) := by
  rw [cellDepthSpace, Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [Nat.add_assoc]

private theorem depth_cell_credits (a b c : ℕ) :
    (0 : ℤ) ≤ ↑(a + b + c + 500) - 115 - ↑b - 5 - ↑a - 7 - ↑(c + 40) - 14 := by
  push_cast
  wr_omega

/-- With an already validated cell, the bounded scan implements its depth implication. -/
theorem checkedCellDepth_meets {w : ℕ} {p : Program} {f fill build pack scan : ℕ}
    (hp : p.procs[f]? = some (checkedCellDepth fill build pack scan))
    (hFill : p.procs[fill]? = some WordRAM.Std.fill)
    (hBuild : Meets w p build (buildMaskedEdgesSpec w))
    (hPack : Meets w p pack (writeDepthContextSpec w))
    (hScan : Meets w p scan (scanDepthLengthsSpec w (depthTestFrame w) depthTestAccept depthTestCost)) :
    Meets w p f (checkedCellDepthSpec w) := by
  have hFillSpec := fill_meets (w := w) hFill
  sep_enter ⟨G, C, d⟩ with ha he hs hh hd hsum hnd hv hin
  let x : DepthTestData := ⟨cellCheckSociety G C, h, ps, d + 1,
    h + (G.m + G.m) + 7 + cellDepthLimit G⟩
  have hlim : x.limit = cellDepthLimit G := rfl
  have hm : x.society.graph.m = G.m := cellCheckSociety_m G C
  have hxSpace : x.scratch + (3 * x.limit + 8) < 2 ^ w := by
    rw [hlim]
    simpa only [x, cellDepthSpace, Nat.add_assoc] using hh
  have hh' : h + (G.m + G.m) + 7 + cellDepthLimit G + 1 < 2 ^ w := by
    unfold cellDepthSpace at hh
    wr_omega
  have hw : 7 < 2 ^ w := by wr_omega
  have hbase : cellDepthLimit G + G.m + 1 = 4 * G.n + G.m + 3 := by
    simp only [cellDepthLimit]
    wr_omega
  simp only [cellDepthCost]
  sep_step
  · sep_run
    exact ⟨fun _ hn => (not_le_of_gt hcond hn).elim, fun _ => rfl⟩
  · sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_apply depth_space_layout G h
    subst span
    subst buf
    subst lim
    let raw : DepthTestData := ⟨⟨G, C.ports⟩, h, ps, d + 1,
      h + (G.m + G.m) + 7 + (4 * G.n + 2)⟩
    have hfields : raw.fields = x.fields := by
      unfold DepthTestData.fields
      rw [hm]
      rfl
    sep_step from raw
    sep_apply congrArg (Assn.list (h + (G.m + G.m))) hfields
    sep_apply (show Assn.block h (G.m + G.m) = ⨆ zs : List ℕ,
      ⌜zs.length = G.m + G.m⌝ * Assn.list h zs from rfl)
    have hz : zs.length = G.m + G.m := by assumption
    sep_step from (zs, 0)
    sep_apply congrArg (fun n => Assn.list h (List.replicate n 0)) hz
    sep_step from (G, C)
    have hFrame' : Assn.list (h + (G.m + G.m)) x.fields *
        Assn.list h (edgeCells x.society.graph.edges) * Assn.list ps C.ports *
        Assn.block x.scratch (3 * x.limit + 8) ≤ depthTestFrame w x (h + (G.m + G.m)) := by
      unfold depthTestFrame
      simp only [mul_assoc]
      have hea : x.edgesAddr + x.society.graph.m + x.society.graph.m < 2 ^ w := by
        change h + x.society.graph.m + x.society.graph.m < 2 ^ w
        rw [hm]
        wr_omega
      exact Assn.le_pure_mul ⟨by wr_omega, hea, hs,
        by simpa only [Nat.add_assoc] using hxSpace, hsum, hnd⟩ le_rfl
    sep_apply hFrame'
    sep_step from (x, h + (G.m + G.m), x.limit, 4 * G.n + G.m + 3)
    have hgood : bad = 1 ↔ ∃ T : Transaction, T.IsTransactionIn G {v | v ∈ C.verts}
        {j | j ∈ C.edges} C.ports ∧ d < T.paths.length := by
      refine Iff.trans (by assumption) (vortexScan_bounds_iff rfl rfl hv hin)
    sep_apply (show depthTestFrame w x (h + (G.m + G.m)) =
      ⌜(h + (G.m + G.m)) + 7 < 2 ^ w ∧
        x.edgesAddr + x.society.graph.m + x.society.graph.m < 2 ^ w ∧
        x.portsAddr + x.society.sites.length < 2 ^ w ∧ x.scratch + 3 * x.limit + 8 < 2 ^ w ∧
        x.society.sites.length + x.society.sites.length + 1 < 2 ^ w ∧ x.society.sites.Nodup⌝ *
      Assn.list (h + (G.m + G.m)) x.fields * Assn.list h (edgeCells x.society.graph.edges) *
      Assn.list ps C.ports * Assn.block x.scratch (3 * x.limit + 8) from rfl)
    sep_apply Assn.list_le_block (a := h + (G.m + G.m)) (show x.fields.length = 7 from rfl)
    have hmLen : (edgeCells x.society.graph.edges).length = G.m + G.m := by
      rw [length_edgeCells]
      change x.society.graph.m + x.society.graph.m = _
      rw [hm]
    sep_apply Assn.list_le_block (a := h) hmLen
    sep_apply (depth_space_layout G h).symm
    have hcost : depthTestCost x =
        depthTestCost ⟨cellCheckSociety G C, 0, 0, d + 1, 0⟩ := rfl
    sep_run
    · rw [hz, hlim, hcost]
      exact depth_cell_credits _ _ _
    have hb : bad ≤ 1 := by assumption
    have hcell : 4 ≤ C.ports.length := by wr_omega
    rw [show 1 - bad = 1 ↔ ¬ bad = 1 by wr_omega, hgood, cellDepthOK]
    constructor
    · intro hNone _ T hT
      exact Nat.le_of_not_gt fun hT' => hNone ⟨T, hT, hT'⟩
    · rintro hOK ⟨T, hT, hT'⟩
      exact Nat.not_lt_of_ge (hOK hcell T hT) hT'

end MinorDecomp

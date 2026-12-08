module

public import MinorDecomp.Drivers.SmallSocietyFaceOrder
public import MinorDecomp.Drivers.SmallSocietyCells
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Convert the vertex IDs to the nonzero words used in the flag label table. -/
wram_def writePortCodes (a, b, n) {
  for i in 0 .. n {
    mem[b + i] := mem[a + i] + 1
  }
  return 0
}

/-- A checked terminal list fits together with the increment required by `labCode`. -/
def writePortCodesSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, ys) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, xs.length] ∧ ys.length = xs.length ∧ a + xs.length < 2 ^ w ∧
      b + xs.length < 2 ^ w ∧ 1 < 2 ^ w ∧ (∀ x ∈ xs, x + 1 < 2 ^ w)⌝ *
    Assn.list a xs * Assn.list b ys * $ ((40 * xs.length + 40 : ℕ) : ℤ)
  post := fun (xs, _) args r => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b, xs.length] ∧ r = 0⌝ *
    Assn.list a xs * Assn.list b (xs.map (· + 1))

/-- Incrementing the terminals preserves their order and leaves the original list intact. -/
theorem writePortCodes_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writePortCodes) : Meets w p f (writePortCodesSpec w) := by
  sep_enter ⟨xs, ys⟩ with hLen ha hb hw hFit
  sep_for (fun i =>
    ⟨[a, b, xs.length, i], i ≤ xs.length, 25 * (xs.length - i) + 5,
      [Assn.list a xs, Assn.list b (((xs.map (· + 1)).take i) ++ ys.drop i)]⟩)
  · have hword := hFit xs[i] (List.getElem_mem hhi)
    have hArr : ((xs.map (· + 1)).take i ++ ys.drop i).length = xs.length := by
      rw [List.length_append, List.length_take, List.length_map, Nat.min_eq_left (by wr_omega),
        List.length_drop, hLen]
      wr_omega
    sep_run
    exact WordRAM.Std.set_take_append_drop (by simpa) (by simp [hLen]) (by simp)
  · sep_run
    exact WordRAM.Std.take_append_drop_eq (by simp) (by wr_omega)

/-- Check the local conditions of a cell in Section 4. -/
def ValidRenditionCell (G : Graph) (M : NodeMap) (C : Cell) : Prop :=
  C.ports.Nodup ∧ (∀ v ∈ C.ports, v ∈ C.verts) ∧ (∀ v ∈ C.verts, v < G.n) ∧
    (∃ h : C.face < M.F, M.AppearsAround ⟨C.face, h⟩ C.ports) ∧
    ∀ j ∈ C.edges, CellContainsEdge G C.verts j

/-- Read one cell and check the conditions that use only its own records. -/
wram_def checkedRenditionCell (vertices subset allBelow edges pack around : ℕ)
    (ea, m, cap, a, b, lab, F, ps, np, vs, nv, es, ne, face, scratch) {
  unique := vertices(ps, np, cap)
  if unique == 0 { return 0 }
  if face < F { skip } else { return 0 }
  included := subset(ps, np, vs, nv)
  inRange := allBelow(vs, nv, cap)
  incident := edges(ea, m, vs, nv, es, ne)
  packed := pack(ps, scratch, np)
  ordered := around(a, b, lab, scratch, F, np, face)
  return included * inRange * incident * ordered
}

/-- The credits are the sum of the six verified local tests and the call overhead. -/
def renditionCellCost (M : NodeMap) (C : Cell) : ℕ :=
    (20 * C.ports.length + 100) * C.ports.length + 20 +
    (20 * C.verts.length + 100) * C.ports.length + 40 +
    35 * C.verts.length + 25 +
    (40 * C.verts.length + 250) * C.edges.length + 40 +
    40 * C.ports.length + 40 +
    (270 * M.F + 290) * M.F + 50 + 500

/-- The local checker keeps every input list and returns the scratch as an owned block. -/
def checkedRenditionCellSpec (w : ℕ) : Spec (Graph × NodeMap × Cell) where
  pre := fun (G, M, C) args =>
    ⨆ (ea : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (ps : ℕ) (vs : ℕ) (es : ℕ) (scratch : ℕ),
    ⌜args = [ea, G.m, G.n, a, b, lab, M.F, ps, C.ports.length, vs, C.verts.length,
        es, C.edges.length, C.face, scratch] ∧
      ea + G.m + G.m < 2 ^ w ∧ a + M.F < 2 ^ w ∧ b + M.F < 2 ^ w ∧ lab + M.F < 2 ^ w ∧
      ps + C.ports.length < 2 ^ w ∧ vs + C.verts.length < 2 ^ w ∧ es + C.edges.length < 2 ^ w ∧
      scratch + C.ports.length < 2 ^ w ∧ G.n < 2 ^ w ∧ 1 < 2 ^ w ∧
      Function.Involutive M.t0 ∧ Function.Involutive M.t1⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) * Assn.list lab (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list ps C.ports * Assn.list vs C.verts * Assn.list es C.edges * Assn.block scratch C.ports.length *
    $ (renditionCellCost M C : ℤ)
  post := fun (G, M, C) args r =>
    ⨆ (ea : ℕ) (a : ℕ) (b : ℕ) (lab : ℕ) (ps : ℕ) (vs : ℕ) (es : ℕ) (scratch : ℕ),
    ⌜args = [ea, G.m, G.n, a, b, lab, M.F, ps, C.ports.length, vs, C.verts.length,
        es, C.edges.length, C.face, scratch] ∧ r ≤ 1 ∧ (r = 1 ↔ ValidRenditionCell G M C)⌝ *
    Assn.list ea (edgeCells G.edges) * Assn.list a (List.ofFn fun i => (M.t0 i).val) *
    Assn.list b (List.ofFn fun i => (M.t1 i).val) * Assn.list lab (List.ofFn fun i => labCode (M.lab i)) *
    Assn.list ps C.ports * Assn.list vs C.verts * Assn.list es C.edges * Assn.block scratch C.ports.length

private theorem product_le_one {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) : x * y ≤ 1 :=
  Nat.mul_le_mul hx hy

private theorem bit_product_eq_one {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    x * y = 1 ↔ x = 1 ∧ y = 1 := by
  have hx' : x = 0 ∨ x = 1 := by wr_omega
  have hy' : y = 0 ∨ y = 1 := by wr_omega
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> decide

/-- The six component checks decide the local part of Section 4. -/
theorem checkedRenditionCell_meets {w : ℕ} {p : Program}
    {f vertices subset allBelow edges pack around : ℕ}
    (hp : p.procs[f]? = some (checkedRenditionCell vertices subset allBelow edges pack around))
    (hVertices : Meets w p vertices (checkedVerticesSpec w))
    (hSubset : Meets w p subset (checkedListSubsetSpec w))
    (hBelow : Meets w p allBelow (checkedAllBelowSpec w))
    (hEdges : Meets w p edges (checkedCellEdgesSpec w))
    (hPack : Meets w p pack (writePortCodesSpec w))
    (hAround : Meets w p around (checkedAppearsAroundSpec w)) :
    Meets w p f (checkedRenditionCellSpec w) := by
  sep_enter ⟨G, M, C⟩
  simp only [renditionCellCost]
  sep_step from (C.ports, G.n) with hUnique hUniqueOK
  sep_step
  · sep_run
    refine ⟨fun h => by wr_omega, fun h => ?_⟩
    have hu := hUniqueOK.mpr ⟨h.1, fun v hv => h.2.2.1 _ (h.2.1 _ hv)⟩
    wr_omega
  · have hu := hUniqueOK.mp (by wr_omega)
    sep_step
    sep_step
    · have hface : C.face < M.F := by wr_omega
      sep_step
      sep_step from (C.ports, C.verts) with hInc hIncOK
      sep_step from (C.verts, G.n) with hBelowBit hBelowOK
      sep_step from (G, C) with hEdgesBit hEdgesOK
      sep_apply (show Assn.block scratch C.ports.length = ⨆ ys : List ℕ,
        ⌜ys.length = C.ports.length⌝ * Assn.list scratch ys from rfl)
      have hy : ys.length = C.ports.length := by assumption
      have hFits : ∀ x ∈ C.ports, x + 1 < 2 ^ w := by
        intro x hx
        have := hu.2 x hx
        wr_omega
      sep_step from (C.ports, ys)
      sep_step from ⟨M, ⟨C.face, hface⟩, C.ports⟩ with hOrderBit hOrderOK
      have hp1 := product_le_one hInc hBelowBit
      have hp2 := product_le_one hp1 hEdgesBit
      have hp3 := product_le_one hp2 hOrderBit
      sep_apply Assn.list_le_block (a := scratch) (List.length_map _)
      sep_run
      simp only [bit_product_eq_one hp2 hOrderBit, bit_product_eq_one hp1 hEdgesBit,
        bit_product_eq_one hInc hBelowBit, hIncOK, hBelowOK, hEdgesOK, hOrderOK, ValidRenditionCell]
      constructor
      · rintro ⟨⟨⟨hPorts, hVs⟩, hEs⟩, hFace⟩
        exact ⟨hu.1, hPorts, hVs, ⟨hface, hFace⟩, hEs⟩
      · rintro ⟨_, hPorts, hVs, ⟨_, hFace⟩, hEs⟩
        exact ⟨⟨⟨hPorts, hVs⟩, hEs⟩, hFace⟩
    · sep_run
      refine ⟨fun h => by wr_omega, fun h => ?_⟩
      obtain ⟨hh, _⟩ := h.2.2.2.1
      wr_omega

end MinorDecomp

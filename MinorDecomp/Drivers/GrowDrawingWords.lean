module

public import MinorDecomp.Drivers.GrowVortexList
public import MinorDecomp.Drivers.GrowFlagLabels
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Restoring the labels of a child drawing

The encoding puts the apices first, then the base map, then the counted
vortex list. The two headers locate the start of the vortex block.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

wram_def restoreGrowDrawing (recordP baseP listP : ℕ) (table, a) {
  base := recordP(table, a, 1)
  flags := mem[base]
  tmp := baseP(table, base)
  countPtr := base + 1 + flags + flags + flags + flags + flags
  num := mem[countPtr]
  finish := listP(table, countPtr + 1, num)
  return finish
}

def restoreGrowDrawingSpec (w : ℕ) : Spec (List ℕ × AlmostEmbedding) where
  pre := fun (labels, E) args => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ 2 < 2 ^ w ∧ a + labels.length < 2 ^ w ∧
      b + E.encode.length < 2 ^ w ∧
      (∀ v ∈ E.apex, v < labels.length) ∧
      (∀ x v, E.map.lab x = some v → v < labels.length) ∧
      (∀ v ∈ labels, v + 1 < 2 ^ w) ∧
      (∀ W ∈ E.vortices, W.labelsFit labels.length)⌝ *
    Assn.list a labels * Assn.list b E.encode
  post := fun (labels, E) args finish => ⨆ (a : ℕ) (b : ℕ),
    ⌜args = [a, b] ∧ finish = b + E.encode.length⌝ *
    Assn.list a labels * Assn.list b (E.relabel fun v => labels.getD v 0).encode

/-- Every vertex word to be relabeled belongs to the drawing's vertex set. -/
theorem AlmostEmbedding.IsAlmostEmbedding.labelsFit {E : AlmostEmbedding}
    {J : SimpleGraph ℕ} {V : Finset ℕ} {n : ℕ} (h : E.IsAlmostEmbedding J V)
    (hf : ∀ v ∈ V, v < n) :
    (∀ v ∈ E.apex, v < n) ∧
      (∀ x v, E.map.lab x = some v → v < n) ∧
      (∀ W ∈ E.vortices, W.labelsFit n) := by
  obtain ⟨_, ha, hn, _, hv, _, _, _, hs, hp, _, _⟩ := h
  refine ⟨fun v hm => hf v (ha v hm), fun x v hx => hf v (hn v ⟨x, hx⟩).1, ?_⟩
  intro W hW
  have hvert v (hm : v ∈ W.verts) : v < n := hf v ((hv W hW).1 v hm).1
  refine ⟨fun v hm => hvert v (((hs W hW).2 v).mp hm).2, hvert, ?_, ?_⟩
  · intro e he
    obtain ⟨h₁, h₂, _⟩ := (hv W hW).2 e he
    exact ⟨hvert e.1 h₁, hvert e.2 h₂⟩
  · intro b hb v hm
    exact hvert v ((hp W hW).2.2.1 b hb v hm)

private theorem base_length (M : BaseMap) : M.encode.length = 1 + 5 * M.F := by
  simp only [BaseMap.encode, NodeMap.encode, Map.encode,
    List.length_cons, List.length_append, List.length_ofFn]
  wr_omega

/-- Restore an entire encoded drawing in place with linear credits. -/
theorem restoreGrowDrawing_meets {w : ℕ} {p : Program} {f recordP baseP listP : ℕ}
    (hp : p.procs[f]? = some (restoreGrowDrawing recordP baseP listP))
    (hr : Meets w p recordP ((restoreGrowRecordsSpec w).withCost
      fun x _ => 45 * x.2.1.length + 65))
    (hm : Meets w p baseP ((restoreGrowBaseSpec w).withCost fun x _ => 65 * x.2.F + 90))
    (hv : Meets w p listP ((restoreGrowVortexListSpec w).withCost
      fun x _ => 410 * (x.2.flatMap Vortex.encode).length + 20)) :
    Meets w p f ((restoreGrowDrawingSpec w).withCost
      fun x _ => 410 * x.2.encode.length + 250) := by
  sep_enter ⟨labels, E⟩ with hw ha hfit hA hM hvals hV
  let A := encList E.apex
  let M := E.map.encode
  let V := E.vortices.flatMap Vortex.encode
  have hwhole : E.encode = (A ++ M) ++ E.vortices.length :: V := rfl
  have hAlen : A.length = E.apex.length + 1 := rfl
  have hMlen : M.length = 1 + 5 * E.map.F := base_length E.map
  have hlen : E.encode.length = A.length + M.length + 1 + V.length := by
    rw [hwhole, List.length_append, List.length_append, List.length_cons]
    wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hAfit : b + 1 + E.apex.length < 2 ^ w := by wr_omega
  have hMfit : b + A.length + M.length < 2 ^ w := by wr_omega
  have hVfit : b + (A.length + M.length) + 1 + V.length < 2 ^ w := by wr_omega
  rw [hwhole]
  sep_apply Assn.list_append b (A ++ M) (E.vortices.length :: V)
  sep_apply Assn.list_append b A M
  simp only [List.length_append]
  sep_apply Assn.list_cons (b + (A.length + M.length)) E.vortices.length V
  sep_step from (labels, E.apex, E.apex.length, 1)
  have hbase' : base = b + A.length := by wr_omega
  rw [hbase']
  have hpos : 0 < M.length := by wr_omega
  have hfirst : M[0]'hpos = E.map.F := rfl
  sep_step
  rw [hfirst]
  sep_step from (labels, E.map)
  sep_step
  have hcursor : countPtr = b + (A.length + M.length) := by wr_omega
  rw [hcursor]
  sep_step
  sep_step from (labels, E.vortices)
  change finish = b + (A.length + M.length) + 1 + V.length at hfinish
  have hfinal : finish = b + E.encode.length := by wr_omega
  have hfinalFit : finish < 2 ^ w := by wr_omega
  let g := fun v => labels.getD v 0
  have hmerge : Assn.list b (E.relabel g).encode =
      Assn.list b (E.apex.length :: E.apex.map g) *
        Assn.list (b + A.length) (E.map.relabel g).encode *
        ((b + (A.length + M.length)) ↦ E.vortices.length) *
        Assn.list (b + (A.length + M.length) + 1)
          ((E.vortices.map fun W => W.relabel g).flatMap Vortex.encode) := by
    change Assn.list b ((encList (E.apex.map g) ++ (E.map.relabel g).encode) ++
      (E.vortices.map fun W => W.relabel g).length ::
        (E.vortices.map fun W => W.relabel g).flatMap Vortex.encode) = _
    rw [Assn.list_append, Assn.list_append, Assn.list_cons]
    simp only [List.length_append, encList, List.length_cons, List.length_map,
      base_length, BaseMap.relabel, A, hMlen, mul_comm]
    ac_rfl
  sep_apply hmerge.symm
  sep_run
  change (0 : ℤ) ≤ ((410 * (A.length + M.length + (V.length + 1)) + 250 : ℕ) : ℤ) -
    ((45 * E.apex.length + 65 : ℕ) : ℤ) - 9 - ((65 * E.map.F + 90 : ℕ) : ℤ) - 23 -
    ((410 * V.length + 20 : ℕ) : ℤ) - 9
  wr_omega

end MinorDecomp

module

public import MinorDecomp.Wall.FlatTransAlgoStoreExtension
public import MinorDecomp.Wall.FlatTransAlgoRecordNewTree
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Forest agreement after storing a new tree and both leaves

The disjoint branch of GSW Lemma 7.1 records a simple path
outside the old forest and registers both terminal endpoints as leaves.
This file proves that the existing storage program preserves agreement
with the grown forest and makes the exact two leaf-column updates.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Storing a new tree preserves agreement with its grown forest and registers
both terminal endpoint columns. -/
def flatStoreNewTreeSpec (w : ℕ) {G : SimpleGraph ℕ} {a b : ℕ}
    (p : G.Walk a b) (F : FinSubgraph G) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (parents, kids, active, labels, columns) args => ⨆ (vp : ℕ) (fp : ℕ) (kp : ℕ) (mx : ℕ) (lp : ℕ) (bp : ℕ),
    ⌜args = [vp, p.support.length, fp, kp, mx, kids.length, lp, bp, columns.length, 1] ∧
      parents.length = kids.length ∧ active.length = kids.length ∧
      (∀ v < kids.length, flatForestDegree kids.length parents kids v = F.deg v) ∧
      (∀ v < kids.length, active.getD v 0 ≠ 0 ↔ v ∈ F.verts) ∧
      p.IsPath ∧ (∀ v ∈ p.support, v ∉ F.verts) ∧
      (∀ v ∈ p.support, v < kids.length) ∧
      0 < p.length ∧ labels.length = kids.length ∧ labels.getD a 0 ≠ 0 ∧
      labels.getD b 0 ≠ 0 ∧ labels.getD a 0 ≤ columns.length ∧ labels.getD b 0 ≤ columns.length ∧
      bp + columns.length < 2 ^ w ∧
      vp + p.support.length < 2 ^ w ∧ mx + active.length < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list vp p.support * Assn.list fp parents * Assn.list kp kids * Assn.list mx active * Assn.list lp labels * Assn.list bp columns
  post := fun (parents, kids, active, labels, columns) args ret => ⨆ (vp : ℕ) (fp : ℕ) (kp : ℕ) (mx : ℕ) (lp : ℕ) (bp : ℕ),
    let newParents := flatPathParents parents p.support p.length
    let newKids := flatPathKids kids p.support p.length
    let newActive := markSlicePrefix p.support active 0 p.support.length
    let F' := flatGrowForestPath p (flatInsertForestRoot F a) (flatInsertForestRoot_mem F a)
    ⌜args = [vp, p.support.length, fp, kp, mx, kids.length, lp, bp, columns.length, 1] ∧ ret = 0 ∧
      newParents.length = kids.length ∧ newKids.length = kids.length ∧ newActive.length = kids.length ∧
      (∀ v < kids.length, flatForestDegree kids.length newParents newKids v = F'.deg v) ∧
      (∀ v < kids.length, newActive.getD v 0 ≠ 0 ↔ v ∈ F'.verts)⌝ *
    Assn.list vp p.support * Assn.list fp newParents * Assn.list kp newKids * Assn.list mx newActive * Assn.list lp labels *
    Assn.list bp (flatLeafMarks (flatLeafMarks columns (labels.getD a 0 - 1)) (labels.getD b 0 - 1))

/-- Storing a disjoint tree and both leaves costs at most `170n + 500` steps. -/
theorem flatStoreNewTree_meets {w : ℕ} {prog : Program} {f recordP registerP : ℕ}
    (hproc : prog.procs[f]? = some (flatStoreExtension recordP registerP))
    {G : SimpleGraph ℕ} {a b : ℕ} (p : G.Walk a b) (F : FinSubgraph G)
    (hrecord : Meets w prog recordP ((flatRecordNewTreeSpec w p F).withCost fun x _ =>
      170 * x.2.1.length + 120))
    (hregister : Meets w prog registerP ((flatRegisterPathLeafSpec w).withCost fun _ _ => 140)) :
    Meets w prog f ((flatStoreNewTreeSpec w p F).withCost fun x _ => 170 * x.2.1.length + 500) := by
  sep_enter ⟨parents, kids, active, labels, columns⟩ with
    hparents hactiveLen hdegrees hactive hp hdisj hbound hpos hlabels
    haTerminal hbTerminal haCap hbCap hbp hvp hmx hw
  have hindex : p.support.length - 1 < p.support.length := by rw [p.length_support]; wr_omega
  have hlast : p.support.getD (p.support.length - 1) 0 = b := by
    have hi : p.support.length - 1 = p.length := by rw [p.length_support]; wr_omega
    rw [hi, List.getD_eq_getElem _ _ (by rw [p.length_support]; wr_omega),
      p.support_getElem_eq_getVert, p.getVert_length]
  have hfirst : p.support.getD 0 0 = a := by
    rw [List.getD_eq_getElem _ _ (by rw [p.length_support]; wr_omega),
      p.support_getElem_eq_getVert, p.getVert_zero]
  have ha : a < labels.length := hlabels.symm ▸ hbound a p.start_mem_support
  have hb : b < labels.length := hlabels.symm ▸ hbound b p.end_mem_support
  have hfirstBound : p.support.getD 0 0 < labels.length := by simpa only [hfirst] using ha
  have hlastBound : p.support.getD (p.support.length - 1) 0 < labels.length := by simpa only [hlast] using hb
  have hfirstTerminal : labels.getD (p.support.getD 0 0) 0 ≠ 0 := by simpa only [hfirst] using haTerminal
  have hlastTerminal : labels.getD (p.support.getD (p.support.length - 1) 0) 0 ≠ 0 := by
    simpa only [hlast] using hbTerminal
  have hfirstCap : labels.getD (p.support.getD 0 0) 0 ≤ columns.length := by simpa only [hfirst] using haCap
  have hlastCap : labels.getD (p.support.getD (p.support.length - 1) 0) 0 ≤ columns.length := by
    simpa only [hlast] using hbCap
  have hzero : 0 < p.support.length := by rw [p.length_support]; wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step from (parents, kids, active)
  sep_step
  sep_step from (p.support, labels, columns, 0)
  have hmLen : (flatLeafMarks columns (labels.getD (p.support.getD 0 0) 0 - 1)).length =
      columns.length := flatLeafMarks_length _ _
  sep_step from (p.support, labels,
    flatLeafMarks columns (labels.getD (p.support.getD 0 0) 0 - 1), p.support.length - 1)
  sep_run

/-- The existing storage module has the graph specification for every new tree. -/
theorem flatStoreExtensionMod_newTree_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hp : flatStoreExtensionMod.Placed prog idx)
    {G : SimpleGraph ℕ} {a b : ℕ} (p : G.Walk a b) (F : FinSubgraph G) :
    Meets w prog (idx "flat_store_extension")
      ((flatStoreNewTreeSpec w p F).withCost fun x _ => 170 * x.2.1.length + 500) := by
  have hr : flatRecordExtensionMod.Placed prog idx := by
    intro n b hb
    exact hp n b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hl : flatRegisterLeafMod.Placed prog idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  exact flatStoreNewTree_meets
    (hp.get (n := "flat_store_extension")
      (b := fun idx => flatStoreExtension (idx "flat_record_extension") (idx "flat_register_path_leaf"))
      (by first | mem_step | simp [flatStoreExtensionMod])) p F
    (flatRecordExtensionMod_newTree_meets hr p F) (flatRegisterLeafMod_meets hl)

end

end MinorDecomp.Wall

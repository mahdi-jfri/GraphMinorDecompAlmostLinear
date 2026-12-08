module

public import MinorDecomp.Wall.FlatTransAlgoStoreExtension
public import MinorDecomp.Wall.FlatTransAlgoRecordGraft
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Forest agreement after storing a graft and its leaf

The graft branch of GSW Lemma 7.1 records a simple path meeting
the old forest at its first vertex and then registers its terminal last
vertex. This file proves the graph specification of that existing storage
program, including its degree, active-vertex, and column-history updates.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Storing a graft preserves agreement with the grown forest and registers
its terminal endpoint's column. -/
def flatStoreGraftSpec (w : ℕ) {G : SimpleGraph ℕ} {a b : ℕ}
    (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (parents, kids, active, labels, columns) args => ⨆ (vp : ℕ) (fp : ℕ) (kp : ℕ) (mx : ℕ) (lp : ℕ) (bp : ℕ),
    ⌜args = [vp, p.support.length, fp, kp, mx, kids.length, lp, bp, columns.length, 0] ∧
      parents.length = kids.length ∧ active.length = kids.length ∧
      (∀ v < kids.length, flatForestDegree kids.length parents kids v = F.deg v) ∧
      (∀ v < kids.length, active.getD v 0 ≠ 0 ↔ v ∈ F.verts) ∧
      p.IsPath ∧ (∀ v ∈ p.support, v ∈ F.verts → v = a) ∧ F.deg a ≤ 2 ∧
      (∀ v ∈ p.support, v < kids.length) ∧
      0 < p.length ∧ labels.length = kids.length ∧ labels.getD b 0 ≠ 0 ∧
      labels.getD b 0 ≤ columns.length ∧ bp + columns.length < 2 ^ w ∧
      vp + p.support.length < 2 ^ w ∧ mx + active.length < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list vp p.support * Assn.list fp parents * Assn.list kp kids * Assn.list mx active * Assn.list lp labels * Assn.list bp columns
  post := fun (parents, kids, active, labels, columns) args ret => ⨆ (vp : ℕ) (fp : ℕ) (kp : ℕ) (mx : ℕ) (lp : ℕ) (bp : ℕ),
    let newParents := flatPathParents parents p.support p.length
    let newKids := flatPathKids kids p.support p.length
    let newActive := markSlicePrefix p.support active 0 p.support.length
    let F' := flatGrowForestPath p F ha
    ⌜args = [vp, p.support.length, fp, kp, mx, kids.length, lp, bp, columns.length, 0] ∧ ret = 0 ∧
      newParents.length = kids.length ∧ newKids.length = kids.length ∧ newActive.length = kids.length ∧
      (∀ v < kids.length, flatForestDegree kids.length newParents newKids v = F'.deg v) ∧
      (∀ v < kids.length, newActive.getD v 0 ≠ 0 ↔ v ∈ F'.verts)⌝ *
    Assn.list vp p.support * Assn.list fp newParents * Assn.list kp newKids * Assn.list mx newActive * Assn.list lp labels *
    Assn.list bp (flatLeafMarks columns (labels.getD b 0 - 1))

/-- Storing the graft and its new leaf costs at most `170n + 500` steps. -/
theorem flatStoreGraft_meets {w : ℕ} {prog : Program} {f recordP registerP : ℕ}
    (hproc : prog.procs[f]? = some (flatStoreExtension recordP registerP))
    {G : SimpleGraph ℕ} {a b : ℕ} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts)
    (hrecord : Meets w prog recordP ((flatRecordGraftSpec w p F ha).withCost fun x _ =>
      170 * x.2.1.length + 120))
    (hregister : Meets w prog registerP ((flatRegisterPathLeafSpec w).withCost fun _ _ => 140)) :
    Meets w prog f ((flatStoreGraftSpec w p F ha).withCost fun x _ => 170 * x.2.1.length + 500) := by
  sep_enter ⟨parents, kids, active, labels, columns⟩ with
    hparents hactiveLen hdegrees hactive hp hmeet hattach hbound hpos hlabels
    hterminal hcap hbp hvp hmx hw
  have hindex : p.support.length - 1 < p.support.length := by rw [p.length_support]; wr_omega
  have hlast : p.support.getD (p.support.length - 1) 0 = b := by
    have hi : p.support.length - 1 = p.length := by rw [p.length_support]; wr_omega
    rw [hi, List.getD_eq_getElem _ _ (by rw [p.length_support]; wr_omega),
      p.support_getElem_eq_getVert, p.getVert_length]
  have hb : b < labels.length := hlabels.symm ▸ hbound b p.end_mem_support
  have hlastBound : p.support.getD (p.support.length - 1) 0 < labels.length := by
    simpa only [hlast] using hb
  have hlastTerminal : labels.getD (p.support.getD (p.support.length - 1) 0) 0 ≠ 0 := by
    simpa only [hlast] using hterminal
  have hlastCap : labels.getD (p.support.getD (p.support.length - 1) 0) 0 ≤ columns.length := by
    simpa only [hlast] using hcap
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step from (parents, kids, active)
  sep_step
  sep_step
  sep_step from (p.support, labels, columns, p.support.length - 1)
  sep_run

/-- The existing storage module has the graph specification for every graft. -/
theorem flatStoreExtensionMod_graft_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hp : flatStoreExtensionMod.Placed prog idx)
    {G : SimpleGraph ℕ} {a b : ℕ} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts) :
    Meets w prog (idx "flat_store_extension")
      ((flatStoreGraftSpec w p F ha).withCost fun x _ => 170 * x.2.1.length + 500) := by
  have hr : flatRecordExtensionMod.Placed prog idx := by
    intro n b hb
    exact hp n b (List.mem_append_left _ (List.mem_append_right _ hb))
  have hl : flatRegisterLeafMod.Placed prog idx := by
    intro n b hb
    exact hp n b (List.mem_append_right _ hb)
  exact flatStoreGraft_meets
    (hp.get (n := "flat_store_extension")
      (b := fun idx => flatStoreExtension (idx "flat_record_extension") (idx "flat_register_path_leaf"))
      (by first | mem_step | simp [flatStoreExtensionMod])) p F ha
    (flatRecordExtensionMod_graft_meets hr p F ha) (flatRegisterLeafMod_meets hl)

end

end MinorDecomp.Wall

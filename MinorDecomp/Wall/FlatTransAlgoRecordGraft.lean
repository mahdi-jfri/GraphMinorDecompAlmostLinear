module

public import MinorDecomp.Wall.FlatTransAlgoPathDegreeBridge
public import MinorDecomp.Wall.FlatTransAlgoPathActiveBridge
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The graph specification for recording a graft

GSW Lemma 7.1 records a simple extension path in its rooted-forest
arrays. The same program that records and marks a path also preserves the
agreement of those arrays with the mathematical grown forest. This file
proves that specification with cost linear in the vertex-array length.
The path-length bound follows from simplicity and the vertex bounds.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- A simple walk whose vertices are below `n` has at most `n` support vertices. -/
theorem flatWalk_support_length_le {G : SimpleGraph ℕ} {a b n : ℕ}
    (p : G.Walk a b) (hp : p.IsPath) (hbound : ∀ v ∈ p.support, v < n) :
    p.support.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hp.support_nodup]
  have hsub : p.support.toFinset ⊆ Finset.range n := by
    intro v hv
    exact Finset.mem_range.mpr (hbound v (List.mem_toFinset.mp hv))
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range n)

/-- The forest arrays agree with the old forest before recording and with the
grown forest afterwards. The path meets the old forest only at its first
vertex, which initially has degree at most two. -/
def flatRecordGraftSpec (w : ℕ) {G : SimpleGraph ℕ} {a b : ℕ}
    (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts) :
    Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (parents, kids, active) args => ⨆ (vp : ℕ) (fp : ℕ) (kp : ℕ) (mx : ℕ),
    ⌜args = [vp, p.support.length, fp, kp, mx, kids.length] ∧
      parents.length = kids.length ∧ active.length = kids.length ∧
      (∀ v < kids.length, flatForestDegree kids.length parents kids v = F.deg v) ∧
      (∀ v < kids.length, active.getD v 0 ≠ 0 ↔ v ∈ F.verts) ∧
      p.IsPath ∧ (∀ v ∈ p.support, v ∈ F.verts → v = a) ∧ F.deg a ≤ 2 ∧
      (∀ v ∈ p.support, v < kids.length) ∧
      vp + p.support.length < 2 ^ w ∧ mx + active.length < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list vp p.support * Assn.list fp parents * Assn.list kp kids * Assn.list mx active
  post := fun (parents, kids, active) args ret => ⨆ (vp : ℕ) (fp : ℕ) (kp : ℕ) (mx : ℕ),
    let newParents := flatPathParents parents p.support p.length
    let newKids := flatPathKids kids p.support p.length
    let newActive := markSlicePrefix p.support active 0 p.support.length
    let F' := flatGrowForestPath p F ha
    ⌜args = [vp, p.support.length, fp, kp, mx, kids.length] ∧ ret = 0 ∧
      newParents.length = kids.length ∧ newKids.length = kids.length ∧ newActive.length = kids.length ∧
      (∀ v < kids.length, flatForestDegree kids.length newParents newKids v = F'.deg v) ∧
      (∀ v < kids.length, newActive.getD v 0 ≠ 0 ↔ v ∈ F'.verts)⌝ *
    Assn.list vp p.support * Assn.list fp newParents * Assn.list kp newKids * Assn.list mx newActive

/-- Recording a graft preserves the forest-array agreement in at most
`170 * kids.length + 120` steps, uniformly for all paths and forests. -/
theorem flatRecordGraft_meets {w : ℕ} {prog : Program} {f attachP markP : ℕ}
    (hproc : prog.procs[f]? = some (flatRecordExtension attachP markP))
    (hattachProc : Meets w prog attachP ((flatAttachPathSpec w).withCost fun x _ => 120 * x.1.length + 40))
    (hmark : Meets w prog markP ((markSliceSpec w).withCost fun x _ => 50 * x.2.2.2 + 30))
    {G : SimpleGraph ℕ} {a b : ℕ} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts) :
    Meets w prog f ((flatRecordGraftSpec w p F ha).withCost fun x _ => 170 * x.2.1.length + 120) := by
  sep_enter ⟨parents, kids, active⟩ with
    hparents hactiveLen hdegrees hactive hp hmeet hattach hbound hvp hmx hw
  have hnd := hp.support_nodup
  have hcounts := flatPathDegree_initial_counts p F parents kids hdegrees hmeet hattach hbound
  have hverts : ∀ v ∈ p.support, v < kids.length ∧ kids.getD v 0 ≤ 2 :=
    fun v hv => ⟨hbound v hv, hcounts v hv⟩
  have hpathLen := flatWalk_support_length_le p hp hbound
  have hsteps : p.support.length - 1 = p.length := by rw [p.length_support]; wr_omega
  have hparPost : (flatPathParents parents p.support p.length).length = kids.length :=
    (flatPathParents_length parents p.support p.length).trans hparents
  have hkidsPost := flatPathKids_length kids p.support p.length
  have hactivePostLen : (markSlicePrefix p.support active 0 p.support.length).length = kids.length :=
    (length_markSlicePrefix p.support active 0 p.support.length).trans hactiveLen
  have hdegreePost := flatPathDegree_agrees p F ha parents kids hparents rfl hdegrees hp hmeet hbound
  have hactivePost := flatPathMarks_graft p F ha active hactiveLen hactive
  have hindices : ∀ t < p.support.length, p.support.getD (0 + t) 0 < active.length := by
    intro t ht
    rw [Nat.zero_add, List.getD_eq_getElem p.support 0 ht, hactiveLen]
    exact hbound _ (List.getElem_mem ht)
  sep_step from (p.support, parents, kids)
  simp only [hsteps]
  sep_step from (p.support, active, 0, p.support.length)
  sep_run

/-- The existing recording module also meets the graph specification for all
paths and forests. No path or graph is built into its code. -/
theorem flatRecordExtensionMod_graft_meets {w : ℕ} {prog : Program} {idx : String → ℕ}
    (hp : flatRecordExtensionMod.Placed prog idx)
    {G : SimpleGraph ℕ} {a b : ℕ} (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts) :
    Meets w prog (idx "flat_record_extension")
      ((flatRecordGraftSpec w p F ha).withCost fun x _ => 170 * x.2.1.length + 120) := by
  have hattach : flatAttachPathMod.Placed prog idx := by
    intro n b hb
    exact hp n b (by
      change (n, b) ∈ _ ++ flatAttachPathMod.procs
      exact List.mem_append_right _ hb)
  apply flatRecordGraft_meets
  · exact hp.get (n := "flat_record_extension")
      (b := fun idx => flatRecordExtension (idx "flat_attach_path") (idx "flat_extension_mark"))
      (by first | mem_step | simp [flatRecordExtensionMod])
  · exact flatAttachPathMod_meets hattach
  · exact markSlice_meets (hp.get (n := "flat_extension_mark")
      (b := fun _ => markSlice) (by first | mem_step | simp [flatRecordExtensionMod]))

end

end MinorDecomp.Wall

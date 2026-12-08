module

public import MinorDecomp.Wall.FlatTransAlgoLeafMarks
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Registering a new leaf from the recorded path

After a successful forest extension in GSW Lemma 7.1, the new
terminal endpoint's column and its neighboring columns become unavailable.
This procedure reads any specified endpoint position in the preserved path,
looks up its column label, and calls the verified leaf-column marker. The
position is an argument, so the same code serves either endpoint of a new
tree and the single new endpoint of a graft.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Read a path endpoint's column and register it as a new leaf column. -/
wram_def flatRegisterPathLeaf (markP : ℕ) (vp, len, index, lp, bp, count) {
  leaf := mem[vp + index]
  lab := mem[lp + leaf]
  col := lab - 1
  unused := markP(bp, count, col)
  return col
}

/-- The path and label arrays are preserved. The returned column is one less
than the endpoint's label, and only its conflict marks are updated. -/
def flatRegisterPathLeafSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (verts, labels, marks, index) args => ⨆ (vp : ℕ) (lp : ℕ) (bp : ℕ),
    let v := verts.getD index 0
    ⌜args = [vp, verts.length, index, lp, bp, marks.length] ∧ index < verts.length ∧
      v < labels.length ∧ labels.getD v 0 ≠ 0 ∧ labels.getD v 0 ≤ marks.length ∧
      bp + marks.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list vp verts * Assn.list lp labels * Assn.list bp marks
  post := fun (verts, labels, marks, index) args ret => ⨆ (vp : ℕ) (lp : ℕ) (bp : ℕ),
    let col := labels.getD (verts.getD index 0) 0 - 1
    ⌜args = [vp, verts.length, index, lp, bp, marks.length] ∧ ret = col⌝ *
    Assn.list vp verts * Assn.list lp labels * Assn.list bp (flatLeafMarks marks col)

/-- Registering a path endpoint's leaf column costs at most 140 steps. -/
theorem flatRegisterPathLeaf_meets {w : ℕ} {p : Program} {f markP : ℕ}
    (hproc : p.procs[f]? = some (flatRegisterPathLeaf markP))
    (hmark : Meets w p markP ((flatMarkLeafColumnSpec w).withCost fun _ _ => 100)) :
    Meets w p f ((flatRegisterPathLeafSpec w).withCost fun _ _ => 140) := by
  sep_enter ⟨verts, labels, marks, index⟩ with hi hv hlabel hbound hspace hw
  have hgetV := List.getD_eq_getElem verts 0 hi
  have hgetL := List.getD_eq_getElem labels 0 hv
  have hc : labels.getD (verts.getD index 0) 0 - 1 < marks.length := by wr_omega
  sep_step
  sep_step
  sep_step
  sep_step from (marks, labels.getD (verts.getD index 0) 0 - 1)
  sep_run

/-- One module supplies endpoint registration and the existing column marker. -/
def flatRegisterLeafMod : Module String :=
  ⟨[("flat_register_path_leaf", fun idx => flatRegisterPathLeaf (idx "flat_register_leaf_mark")),
    ("flat_register_leaf_mark", fun _ => flatMarkLeafColumn)]⟩

/-- Every placing program implements the constant-time endpoint registration. -/
theorem flatRegisterLeafMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatRegisterLeafMod.Placed p idx) :
    Meets w p (idx "flat_register_path_leaf")
      ((flatRegisterPathLeafSpec w).withCost fun _ _ => 140) := by
  apply flatRegisterPathLeaf_meets
  · exact hp.get (n := "flat_register_path_leaf")
      (b := fun idx => flatRegisterPathLeaf (idx "flat_register_leaf_mark"))
      (by first | mem_step | simp [flatRegisterLeafMod])
  · exact flatMarkLeafColumn_meets (hp.get (n := "flat_register_leaf_mark")
      (b := fun _ => flatMarkLeafColumn) (by first | mem_step | simp [flatRegisterLeafMod]))

/-- Endpoint registration is deterministic and its module has distinct names. -/
theorem flatRegisterLeafMod_deterministic :
    flatRegisterLeafMod.NoRand ∧ flatRegisterLeafMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatRegisterLeafMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp [flatRegisterPathLeaf, Stmt.NoRand]
    · exact flatMarkLeafColumn_noRand
  · decide

end

end MinorDecomp.Wall

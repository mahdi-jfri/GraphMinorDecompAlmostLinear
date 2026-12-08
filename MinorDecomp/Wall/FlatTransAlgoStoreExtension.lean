module

public import MinorDecomp.Wall.FlatTransAlgoRecordExtension
public import MinorDecomp.Wall.FlatTransAlgoRegisterLeaf
import MinorDecomp.Wram.FastArithHook

/-!
# Storing a forest extension and its new leaf columns

A graft in GSW Lemma 7.1 contributes its last endpoint as a new
leaf. A disjoint new tree contributes both endpoints. This procedure records
the path's parent links and active vertices, then registers the appropriate
endpoint columns. The choice is an input word, so both cases use one program.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Record a path and register its new terminal leaves. -/
wram_def flatStoreExtension (recordP registerP : ℕ)
    (vp, len, fp, kp, active, n, labels, columns, cols, newTree) {
  unused := recordP(vp, len, fp, kp, active, n)
  if newTree { unused := registerP(vp, len, 0, labels, columns, cols) }
  unused := registerP(vp, len, len - 1, labels, columns, cols)
  return 0
}

/-- One module records either kind of extension and registers its leaves. -/
def flatStoreExtensionMod : Module String :=
  ⟨[("flat_store_extension", fun idx => flatStoreExtension
      (idx "flat_record_extension") (idx "flat_register_path_leaf"))] ++
    flatRecordExtensionMod.procs ++ flatRegisterLeafMod.procs⟩

/-- Storing an extension uses no random instructions and has distinct procedure names. -/
theorem flatStoreExtensionMod_deterministic :
    flatStoreExtensionMod.NoRand ∧ flatStoreExtensionMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hl | hr
    · rcases List.mem_append.mp hl with hm | hl
      · simp only [List.mem_singleton] at hm
        subst pair
        simp [flatStoreExtension, Stmt.NoRand]
      · exact flatRecordExtensionMod_deterministic.1 pair hl idx
    · exact flatRegisterLeafMod_deterministic.1 pair hr idx
  · decide

end

end MinorDecomp.Wall

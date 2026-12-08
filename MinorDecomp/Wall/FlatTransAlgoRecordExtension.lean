module

public import MinorDecomp.Wall.FlatTransAlgoAttachPath
public import MinorDecomp.Wall.Claim13ASubwallAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# Recording and marking an extension path

The forest program for GSW Lemma 7.1 records the parent links of an
extension path and adds its vertices to the forest marks. This procedure
composes path recording with the existing `markSlice` procedure. Both calls
share the preserved path array. Their costs add to a linear bound.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Record parent links and mark every vertex of the extension path. -/
wram_def flatRecordExtension (attachP markP : ℕ) (vp, len, fp, kp, mx, n) {
  unused := attachP(vp, len, fp, kp, n)
  unused := markP(vp, 0, len, mx)
  return 0
}

/-- One module records parent links and marks extension-path vertices. -/
def flatRecordExtensionMod : Module String :=
  ⟨[("flat_record_extension", fun idx => flatRecordExtension
      (idx "flat_attach_path") (idx "flat_extension_mark")),
    ("flat_extension_mark", fun _ => markSlice)] ++ flatAttachPathMod.procs⟩

/-- The recording module has no random instructions and its names are distinct. -/
theorem flatRecordExtensionMod_deterministic :
    flatRecordExtensionMod.NoRand ∧ flatRecordExtensionMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    rcases List.mem_append.mp hmem with hmem | hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simp [flatRecordExtension, Stmt.NoRand]
      · simp [markSlice, forRange, forUp, Stmt.NoRand]
    · exact flatAttachPathMod_deterministic.1 pair hmem idx
  · decide

end

end MinorDecomp.Wall

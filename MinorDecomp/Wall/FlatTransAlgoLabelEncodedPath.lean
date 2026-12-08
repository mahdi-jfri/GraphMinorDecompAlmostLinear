module

public import MinorDecomp.Wall.FlatTransAlgoLabelSlice
public import MinorDecomp.Wall.FlatTransAlgoPathHeader
import MinorDecomp.Wall.FlatTransAlgoOrientEncoded
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Labeling the inner part of an encoded transaction path

The contact pass for GSW Lemma 7.1 stores four half-open contact bounds
for each oriented path. Its first and fourth bounds delimit the path inside
the outer cycle, including both contacts. This procedure reads those bounds
and labels that slice, then advances to the next shared-format path record.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Read the path descriptor and label its inner slice from the contact table. -/
wram_def flatLabelEncodedPath (headerP labelP : ℕ) (ptr, hdr, contacts, dst, label) {
  finish := headerP(ptr, hdr)
  vp := mem[hdr]
  lo := mem[contacts]
  hi := mem[contacts + 3]
  unused := labelP(vp, lo, hi - lo, dst, label)
  return finish
}

/-- Labeling preserves the encoded path and contact record. Its exact update
uses the first and fourth half-open contact bounds. -/
def flatLabelEncodedPathSpec (w : ℕ) :
    Spec (Path × List ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ) where
  pre := fun (P, initial, bounds, label) args =>
    ⨆ (ptr : ℕ) (hdr : ℕ) (contacts : ℕ) (dst : ℕ),
    ⌜args = [ptr, hdr, contacts, dst, label] ∧
      bounds.1 ≤ bounds.2.2.2 ∧ bounds.2.2.2 ≤ P.verts.length ∧
      (∀ v ∈ P.verts, v < initial.length) ∧ ptr + P.encode.length < 2 ^ w ∧
      hdr + 4 < 2 ^ w ∧ contacts + 4 < 2 ^ w ∧ dst + initial.length < 2 ^ w ∧
      label < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.list ptr P.encode * Assn.block hdr 4 *
      Assn.list contacts [bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2] *
      Assn.list dst initial
  post := fun (P, initial, bounds, label) args ret =>
    ⨆ (ptr : ℕ) (hdr : ℕ) (contacts : ℕ) (dst : ℕ),
    ⌜args = [ptr, hdr, contacts, dst, label] ∧ ret = ptr + P.encode.length⌝ *
      Assn.list ptr P.encode * Assn.block hdr 4 *
      Assn.list contacts [bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2] *
      Assn.list dst (flatLabelSlicePrefix P.verts initial bounds.1 label
        (bounds.2.2.2 - bounds.1))

/-- Reading and labeling one path costs at most `50 * P.verts.length + 300` steps. -/
theorem flatLabelEncodedPath_meets {w : ℕ} {p : Program} {f headerP labelP : ℕ}
    (hp : p.procs[f]? = some (flatLabelEncodedPath headerP labelP))
    (hheader : Meets w p headerP ((flatPathHeaderSpec w).withCost fun _ _ => 100))
    (hlabel : Meets w p labelP ((flatLabelSliceSpec w).withCost fun x _ =>
      50 * x.2.2.2.1 + 30)) :
    Meets w p f ((flatLabelEncodedPathSpec w).withCost fun x _ =>
      50 * x.1.verts.length + 300) := by
  sep_enter ⟨P, initial, bounds, label⟩ with hlo hhi hverts hptr hhdr hct hdst hlabelFit hw
  have splitMemory (a : ℕ) : Assn.list a P.encode =
      (a ↦ P.verts.length) * Assn.list (a + 1) P.verts *
      (a + 1 + P.verts.length ↦ P.edges.length) *
      Assn.list (a + 1 + P.verts.length + 1) P.edges := by
    simp only [Path.encode, encList, Assn.list_append, Assn.list_cons,
      List.length_cons, Nat.add_assoc]
    ac_rfl
  have hidx : ∀ t < bounds.2.2.2 - bounds.1,
      P.verts.getD (bounds.1 + t) 0 < initial.length := by
    intro t ht
    have hj : bounds.1 + t < P.verts.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hj]
    exact hverts _ (List.getElem_mem hj)
  sep_step from P
  sep_apply (splitMemory ptr)
  sep_step
  sep_step
  sep_step
  sep_step from (P.verts, initial, bounds.1, bounds.2.2.2 - bounds.1, label)
  sep_apply (flatPathDescriptor_le_block hdr ptr P)
  dsimp only [Spec.withCost, flatLabelEncodedPathSpec]
  simp only [splitMemory]
  sep_run

/-- One uniform module labels inner path slices from the contact table. -/
def flatLabelEncodedPathMod : Module String :=
  ⟨[("flat_inner_label_encoded", fun idx => flatLabelEncodedPath
      (idx "flat_path_header") (idx "flat_label_slice")),
    ("flat_path_header", fun _ => flatPathHeader),
    ("flat_label_slice", fun _ => flatLabelSlice)]⟩

/-- The linked inner-path labeling procedure meets its specification and cost. -/
theorem flatLabelEncodedPathMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : flatLabelEncodedPathMod.Placed p idx) :
    Meets w p (idx "flat_inner_label_encoded")
      ((flatLabelEncodedPathSpec w).withCost fun x _ => 50 * x.1.verts.length + 300) := by
  apply flatLabelEncodedPath_meets
  · exact hp.get (n := "flat_inner_label_encoded")
      (b := fun idx => flatLabelEncodedPath (idx "flat_path_header") (idx "flat_label_slice"))
      (by first | mem_step | simp [flatLabelEncodedPathMod])
  · exact flatPathHeader_meets (hp.get (n := "flat_path_header")
      (b := fun _ => flatPathHeader) (by first | mem_step | simp [flatLabelEncodedPathMod]))
  · exact flatLabelSlice_meets (hp.get (n := "flat_label_slice")
      (b := fun _ => flatLabelSlice) (by first | mem_step | simp [flatLabelEncodedPathMod]))

/-- The inner-path labeling module is deterministic and has distinct names. -/
theorem flatLabelEncodedPathMod_deterministic :
    flatLabelEncodedPathMod.NoRand ∧ flatLabelEncodedPathMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [flatLabelEncodedPathMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · simp [flatLabelEncodedPath, Stmt.NoRand]
    · exact flatPathHeader_noRand
    · exact flatLabelSlice_noRand
  · decide

end

end MinorDecomp.Wall

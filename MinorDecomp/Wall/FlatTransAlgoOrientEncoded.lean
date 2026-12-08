module

public import MinorDecomp.Wall.FlatTransAlgoPathHeader
public import MinorDecomp.Wall.FlatTransAlgoOrient
import MinorDecomp.Wram.FastArithHook

/-!
# Orienting a path in the shared encoding

The input preparation of GSW Lemma 7.1 (arXiv:2504.02532v1) orients
transaction paths from the first boundary. This file reads the two arrays of an
encoded path and calls the verified in-place orientation procedure. Both length
headers remain unchanged. Four scratch words retain the array descriptors.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Orient a shared-format encoded path and return the address just after it. -/
wram_def flatOrientEncodedPath (headerP orientP : ℕ) (mx, ptr, hdr) {
  finish := headerP(ptr, hdr)
  vp := mem[hdr]
  vn := mem[hdr + 1]
  ep := mem[hdr + 2]
  en := mem[hdr + 3]
  unused := orientP(mx, vp, vn, ep, en)
  return finish
}

/-- The encoded path is replaced by its boundary orientation. The boundary marks and
path lengths are preserved. The returned pointer is the next encoded record. -/
def flatOrientEncodedPathSpec (w : ℕ) : Spec (Path × List ℕ) where
  pre := fun (P, marks) args => ⨆ (mx : ℕ) (ptr : ℕ) (hdr : ℕ),
    ⌜args = [mx, ptr, hdr] ∧ 1 < 2 ^ w ∧ P.verts ≠ [] ∧ P.first < marks.length ∧
      ptr + P.encode.length < 2 ^ w ∧ hdr + 4 < 2 ^ w⌝ *
    Assn.list mx marks * Assn.list ptr P.encode * Assn.block hdr 4
  post := fun (P, marks) args v => ⨆ (mx : ℕ) (ptr : ℕ) (hdr : ℕ),
    ⌜args = [mx, ptr, hdr] ∧ v = ptr + P.encode.length⌝ *
    Assn.list mx marks * Assn.list ptr (flatOrientedPath P marks).encode *
    (hdr ↦ ptr + 1) * (hdr + 1 ↦ P.verts.length) *
    (hdr + 2 ↦ ptr + 1 + P.verts.length + 1) * (hdr + 3 ↦ P.edges.length)

/-- Orienting the encoded path takes at most
`21 * (P.verts.length + P.edges.length) + 250` steps. -/
theorem flatOrientEncodedPath_meets {w : ℕ} {p : Program} {f headerP orientP : ℕ}
    (hp : p.procs[f]? = some (flatOrientEncodedPath headerP orientP))
    (hheader : Meets w p headerP ((flatPathHeaderSpec w).withCost fun _ _ => 100))
    (horient : Meets w p orientP ((flatOrientPathSpec w).withCost fun x _ =>
      21 * (x.1.verts.length + x.1.edges.length) + 100)) :
    Meets w p f ((flatOrientEncodedPathSpec w).withCost fun x _ =>
      21 * (x.1.verts.length + x.1.edges.length) + 250) := by
  sep_enter ⟨P, marks⟩ with hw hne hfirst hptr hhdr
  have splitMemory (a : ℕ) (Q : Path) : Assn.list a Q.encode =
      (a ↦ Q.verts.length) * Assn.list (a + 1) Q.verts *
      (a + 1 + Q.verts.length ↦ Q.edges.length) *
      Assn.list (a + 1 + Q.verts.length + 1) Q.edges := by
    simp only [Path.encode, encList, Assn.list_append, Assn.list_cons,
      List.length_cons, Nat.add_assoc]
    ac_rfl
  sep_step from P
  sep_apply (splitMemory ptr P)
  dsimp only [Spec.withCost, flatOrientEncodedPathSpec]
  simp only [splitMemory, flatOrientedPath_verts_length, flatOrientedPath_edges_length]
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step from (P, marks)
  sep_run

/-- Orientation preserves the shared encoded record length. -/
@[simp] theorem flatOrientedPath_encode_length (P : Path) (marks : List ℕ) :
    (flatOrientedPath P marks).encode.length = P.encode.length := by
  simp [Path.encode, encList]

/-- Orienting several path records preserves their total encoded length. -/
theorem flatOrientedPaths_encode_length (Ps : List Path) (marks : List ℕ) :
    ((Ps.map (fun P => flatOrientedPath P marks)).flatMap Path.encode).length =
      (Ps.flatMap Path.encode).length := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append,
      flatOrientedPath_encode_length, ih]

/-- The four descriptor words can be reused as scratch space for the next path. -/
theorem flatPathDescriptor_le_block (hdr ptr : ℕ) (P : Path) :
    (hdr ↦ ptr + 1) * (hdr + 1 ↦ P.verts.length) *
      (hdr + 2 ↦ ptr + 1 + P.verts.length + 1) * (hdr + 3 ↦ P.edges.length) ≤
        Assn.block hdr 4 := by
  have heq : (hdr ↦ ptr + 1) * (hdr + 1 ↦ P.verts.length) *
      (hdr + 2 ↦ ptr + 1 + P.verts.length + 1) * (hdr + 3 ↦ P.edges.length) =
      Assn.list hdr [ptr + 1, P.verts.length, ptr + 1 + P.verts.length + 1, P.edges.length] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, Nat.reduceAdd]
    ac_rfl
  rw [heq]
  exact Assn.list_le_block rfl

end

end MinorDecomp.Wall

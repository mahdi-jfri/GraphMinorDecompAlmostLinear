module

public import MinorDecomp.Statement.Society
public import WordRAM.Std.Array
public import WordRAM.Sep.Layouts
import MinorDecomp.Wram.FastArithHook

/-!
# Reading path-array addresses from the shared encoding

The flat-transaction program takes the path encoding from
`MinorDecomp.Statement.Society`: a length-prefixed vertex list followed by a
length-prefixed edge list. This file reads the two array addresses and lengths
without copying the path, so its orientation and contact procedures can operate
on that encoding. The procedure returns the address immediately after the path.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Read the vertex and edge array headers of one encoded path. -/
wram_def flatPathHeader (ptr, out) {
  vn := mem[ptr]
  vp := ptr + 1
  eh := vp + vn
  en := mem[eh]
  ep := eh + 1
  mem[out] := vp
  mem[out + 1] := vn
  mem[out + 2] := ep
  mem[out + 3] := en
  return ep + en
}

/-- The four output words are the vertex address and length, followed by the
edge address and length. The shared `Path.encode` input is preserved. -/
def flatPathHeaderSpec (w : ℕ) : Spec Path where
  pre := fun P args => ⨆ (ptr : ℕ) (out : ℕ),
    ⌜args = [ptr, out] ∧ ptr + P.encode.length < 2 ^ w ∧ out + 4 < 2 ^ w⌝ *
    Assn.list ptr P.encode * Assn.block out 4
  post := fun P args v => ⨆ (ptr : ℕ) (out : ℕ),
    ⌜args = [ptr, out] ∧ v = ptr + P.encode.length⌝ * Assn.list ptr P.encode *
    (out ↦ ptr + 1) * (out + 1 ↦ P.verts.length) *
    (out + 2 ↦ ptr + 1 + P.verts.length + 1) * (out + 3 ↦ P.edges.length)

/-- Reading the path headers costs at most 100 steps, independently of path length. -/
theorem flatPathHeader_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatPathHeader) :
    Meets w p f ((flatPathHeaderSpec w).withCost fun _ _ => 100) := by
  sep_enter P with hptr hout
  have hlen : P.encode.length = 1 + P.verts.length + 1 + P.edges.length := by
    simp [Path.encode, encList]
    wr_omega
  have splitMemory (a : ℕ) : Assn.list a P.encode =
      (a ↦ P.verts.length) * Assn.list (a + 1) P.verts *
      (a + 1 + P.verts.length ↦ P.edges.length) *
      Assn.list (a + 1 + P.verts.length + 1) P.edges := by
    simp only [Path.encode, encList, Assn.list_append, Assn.list_cons,
      List.length_cons, Nat.add_assoc]
    ac_rfl
  dsimp only [Spec.withCost, flatPathHeaderSpec]
  simp only [splitMemory]
  sep_apply (Assn.block_succ out 3)
  sep_apply (Assn.block_succ (out + 1) 2)
  sep_apply (Assn.block_succ (out + 1 + 1) 1)
  sep_apply (Assn.block_succ (out + 1 + 1 + 1) 0)
  simp only [Assn.block_zero]
  sep_run

/-- Reading path headers is deterministic. -/
theorem flatPathHeader_noRand : flatPathHeader.NoRand := by
  simp [flatPathHeader, Stmt.NoRand]

end

end MinorDecomp.Wall

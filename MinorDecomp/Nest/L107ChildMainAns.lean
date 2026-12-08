module

public import MinorDecomp.Nest.L107ChildMainFacts
public import MinorDecomp.Nest.L107ChildSphereMath
import MinorDecomp.Wram.FastArithHook

/-!
# The answer of the planar children step

The children step writes ten parts: the words of the filled host, the vortex cell of each
opening, the vertices and the edges of each vortex cell, the child cylinder of each opening, and
the ends of the gap radial paths of each opening. Here we show that these words are the words of
children of the picture of the drawing (`L107ChildIn.answer`): the children are those of
`BandSphereData.childrenOf`, with the host of `l107ChildHostFill` and, at each opening, the child
that the core of the child cylinder used.
-/

namespace MinorDecomp

@[expose] public section

/-- The first opening of a planar band. -/
abbrev l107Op0 : Fin BandKind.planar.openings := ⟨0, by decide⟩

/-- The second opening of a planar band. -/
abbrev l107Op1 : Fin BandKind.planar.openings := ⟨1, by decide⟩

namespace L107ChildIn

variable {D : ℕ → ℕ} (x : L107ChildIn D)

/-- The ten parts of the answer, for the child `c0` of the sphere of opening `0` and the child
`c1` of the sphere of opening `1`. -/
noncomputable def ansParts (c0 : L107CoreChData (x.core l107Op0))
    (c1 : L107CoreChData (x.core l107Op1)) : List (List ℕ) :=
  [x.hostEnc, List.ofFn fun o => (x.idx.d.hole o).1,
    l107CoreVList (x.core l107Op0), l107CoreVList (x.core l107Op1),
    l107CoreEList (x.core l107Op0), l107CoreEList (x.core l107Op1),
    l107CoreChildCyl (x.core l107Op0) c0, l107CoreChildCyl (x.core l107Op1) c1,
    l107CoreRayEnds (x.core l107Op0), l107CoreRayEnds (x.core l107Op1)]

end L107ChildIn

end

public section

namespace L107ChildIn

variable {D : ℕ → ℕ} (x : L107ChildIn D)

/-- **The words of the ten parts are an answer of the children step**: they are the words of
the children `childrenOf` of the drawing, with the filled host `l107ChildHostFill` and the children
`c0`, `c1` of the two spheres. -/
theorem answer (c0 : L107CoreChData (x.core l107Op0)) (c1 : L107CoreChData (x.core l107Op1)) :
    IsPlanarChildrenAnswer x.idx (encParts (x.ansParts c0 c1)) := by
  have hm : x.idx.m ≤ 3 * x.idx.I.n := by have := x.m_le; wr_omega
  have hA : x.idx.d.IsAssign x.idx.m x.idx.Z₂l.toFinset x.idx.side := x.pre.2.2
  obtain ⟨out, hB, hholes⟩ := x.idx.d.l107ChildHostFill hm hA
  let chF : ∀ o : Fin BandKind.planar.openings, L107CoreChData (x.core o) :=
    Fin.cases c0 (Fin.cases c1 fun j => j.elim0)
  refine ⟨x.idx.d.childrenOf x.hCyl x.idx.hP x.hgap x.idx.hmq x.idx.hq hA out
    (fun o => (chF o).ch), ?_⟩
  unfold BandChildren.childrenWords
  rw [x.idx.d.l107Children_parts x.hCyl x.idx.hP x.hgap x.idx.hmq x.idx.hq hA out hholes chF, hB]
  rfl

end L107ChildIn

end

end MinorDecomp

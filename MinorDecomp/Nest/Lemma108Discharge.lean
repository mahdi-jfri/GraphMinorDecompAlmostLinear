module

public import MinorDecomp.Nest.Lemma108Proof
public import MinorDecomp.Nest.Lemma108ToDiskSplit
public import MinorDecomp.Nest.Lemma102Algo
import MinorDecomp.Wram.FastArithHook

/-!
# The hypothesis `DiskSplitHyp` from Lemma 10.7

Lemma 10.2 (`lem:classify-disk`) and its program take the statement of Lemma 10.8 as the hypothesis
`DiskSplitHyp`. Lemma 10.8 follows from the planar kind of Lemma 10.7 (`lemma108`), so the
hypothesis of Lemma 10.7 gives this hypothesis.

* `diskSplitHyp_of_lemma107`: `DiskSplitHyp` from `Lemma107KindHyp .planar`, with the constant
  `m = lemma108M D`, where `D` is the constant of Lemma 10.7.

The statement of `lemma102_contract` keeps `DiskSplitHyp`, since the files of Lemma 10.1
(`Surface/`) call it with that hypothesis. They get it from `diskSplitHyp_of_lemma107`. The program
of Lemma 10.8 (`DiskSplitContract`) depends on `DiskSplitHyp` only through its constant `m`.
-/

namespace MinorDecomp

open WordRAM

@[expose] public section

/-- **`DiskSplitHyp` from the planar kind of Lemma 10.7**, through Lemma 10.8. -/
def diskSplitHyp_of_lemma107 (h107 : Lemma107KindHyp .planar) : DiskSplitHyp :=
  (lemma108 h107).toDiskSplitHyp

end

public section

end

end MinorDecomp

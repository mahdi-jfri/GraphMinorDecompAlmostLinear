module

public import MinorDecomp.Wall.Lemma131Phase3Sph
import MinorDecomp.Wram.FastArithHook

/-!
# The cost of `l131Phase3SphPEAlloc`

`l131RunPhase3SphPE_meets` (`Lemma131RunPhase3A.lean`) asks for `l131Phase3SphPEAlloc` at cost
`280`. The procedure has about 25 steps, so `280` is enough. This file proves
`l131Phase3SphPEAlloc_meets280`, so that `Lemma131ModuleStages.lean` can feed it to
`l131RunPhase3SphPE_meets`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

private lemma free_split_c1mp (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

@[expose] public section

/-- `l131Phase3SphPEAlloc` meets its spec with `280` credits, the cost that
`l131RunPhase3SphPE_meets` asks for. -/
public theorem l131Phase3SphPEAlloc_meets280 {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131Phase3SphPEAlloc) :
    Meets w p f ((l131Phase3SphPEAllocSpec w).withCost fun _ _ => 280) := by
  sep_enter ⟨lenE, lenW, nC, mG, pBuf, pPtrs⟩ with hpB hpP
  wr_set nC1 := nC + 1
  have hsp : l131Phase3SphPESpace lenE lenW nC mG =
      4 + lenE + lenW + nC + nC + mG + 3 + nC1 + nC + mG + mG := by
    dsimp only [l131Phase3SphPESpace, nC1]; wr_omega
  rw [hsp] at hpB
  sep_apply (show Assn.free pPtrs 12 =
      Assn.list pPtrs (List.replicate 4 0) * Assn.list (pPtrs + 4) (List.replicate 4 0) *
      Assn.list (pPtrs + 8) (List.replicate 4 0) by
    have h1 := free_split_c1mp pPtrs 4 8; have h2 := free_split_c1mp (pPtrs + 4) 4 4
    rw [show (12 : ℕ) = 4 + 8 by rfl, h1, show (8 : ℕ) = 4 + 4 by rfl, h2]
    simp only [Nat.add_assoc, Assn.free, mul_assoc])
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step
  have hjoin : Assn.list pPtrs [pBuf, pBuf + 4, pBuf + 4 + lenE, pBuf + 4 + lenE + lenW] *
      Assn.list (pPtrs + 4)
        [pBuf + 4 + lenE + lenW + nC, pBuf + 4 + lenE + lenW + nC + nC,
         pBuf + 4 + lenE + lenW + nC + nC + mG, pBuf + 4 + lenE + lenW + nC + nC + mG + 3] *
      Assn.list (pPtrs + 8)
        [pBuf + 4 + lenE + lenW + nC + nC + mG + 3 + nC1,
         pBuf + 4 + lenE + lenW + nC + nC + mG + 3 + nC1 + nC,
         pBuf + 4 + lenE + lenW + nC + nC + mG + 3 + nC1 + nC + mG,
         pBuf + 4 + lenE + lenW + nC + nC + mG + 3 + nC1 + nC + mG + mG] =
      Assn.list pPtrs (l131Phase3SphPEPtrs lenE lenW nC mG pBuf) := by
    rw [show pPtrs + 4 = pPtrs +
        ([pBuf, pBuf + 4, pBuf + 4 + lenE, pBuf + 4 + lenE + lenW] : List ℕ).length from rfl,
      ← Assn.list_append]
    rw [show pPtrs + 8 = pPtrs + ([pBuf, pBuf + 4, pBuf + 4 + lenE, pBuf + 4 + lenE + lenW] ++
        [pBuf + 4 + lenE + lenW + nC, pBuf + 4 + lenE + lenW + nC + nC,
         pBuf + 4 + lenE + lenW + nC + nC + mG,
         pBuf + 4 + lenE + lenW + nC + nC + mG + 3]).length from rfl,
      ← Assn.list_append]; rfl
  sep_apply hjoin
  sep_step

end

end MinorDecomp.Wall

module

public import MinorDecomp.Lean.TDToSBDBuckets
import MinorDecomp.Lean.TDToSBDPrepC
import MinorDecomp.Wram.FastArithHook

/-!
# The tables of the builder of Main Lemma 4.2

Before the star is split, the builder of Main Lemma 4.2 computes, from the attachment nodes of
the hyperedges, the tables that the split loop reads:

* the number of hyperedges in each subtree of `T` (`tdsCount`) and the number of nonempty
  directions at each node (`tdsDirs`), which give the branching nodes and the nodes whose
  subtree holds all hyperedges (`tdsFlags`),
* the deepest key node above each node (`tdsNb`), the top `z` (`tdsFindZ`) and the center `c`
  (`tdsFindC`), and
* the buckets: the child items of each branching node (`tdsBuckets`).

`tdsPrep` runs these seven programs in order and returns the center. All of them take `O(N + k)`
steps, where `N` is the number of hyperedges and `k` the number of nodes of `T`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def tdsPrep (countP dirsP flagsP nbProcP findZP findCP bucketsP : ℕ)
    (attP, oneP, acP, cntP, ordP, parP, dP, brP, zP, nbP, hdP, nxP, nn, k) {
  x := countP(attP, oneP, acP, cntP, ordP, parP, nn, k)
  x := dirsP(parP, cntP, acP, dP, nn, k)
  x := flagsP(cntP, dP, brP, zP, nn, k)
  x := nbProcP(ordP, parP, brP, zP, nbP, k)
  z := findZP(zP, k)
  c := findCP(brP, zP, nbP, parP, k, z)
  x := bucketsP(attP, nbP, brP, zP, parP, hdP, nxP, nn, k)
  return c
}

/-- `tdsPrep` makes no random choice. -/
theorem tdsPrep_noRand (countP dirsP flagsP nbProcP findZP findCP bucketsP : ℕ) :
    (tdsPrep countP dirsP flagsP nbProcP findZP findCP bucketsP).NoRand := by
  wram_no_rand

/-- **The tables of the builder.** `tdsPrep` fills the tables that the split loop reads, and
returns a center `c` (with some top `z`). -/
@[expose] def tdsPrepSpec (w : ℕ) : Spec (LeafCtx × List ℕ × List ℕ) where
  pre := fun (X, attL, oneL) args => ⨆ (attP : ℕ) (oneP : ℕ) (acP : ℕ) (cntP : ℕ) (ordP : ℕ)
      (parP : ℕ) (dP : ℕ) (brP : ℕ) (zP : ℕ) (nbP : ℕ) (hdP : ℕ) (nxP : ℕ),
    ⌜args = [attP, oneP, acP, cntP, ordP, parP, dP, brP, zP, nbP, hdP, nxP, X.N, X.D.k] ∧
      AttList X attL ∧ oneL.length = X.N ∧ 3 ≤ X.N ∧ X.N + X.D.k + 2 < 2 ^ w ∧
      hdP + X.D.k + 1 < 2 ^ w ∧ nxP + X.N + X.D.k + 1 < 2 ^ w⌝ *
    Assn.list attP attL * Assn.list oneP oneL * Assn.list acP (List.replicate X.D.k 0) *
    Assn.list cntP (List.replicate X.D.k 0) * Assn.list ordP X.ord * Assn.list parP X.par *
    Assn.list dP (List.replicate X.D.k 0) * Assn.list brP (List.replicate X.D.k 0) *
    Assn.list zP (List.replicate X.D.k 0) * Assn.list nbP (List.replicate X.D.k 0) *
    Assn.list hdP (List.replicate (X.D.k + 1) 0) *
    Assn.list nxP (List.replicate (X.N + X.D.k + 1) 0)
  post := fun (X, attL, _oneL) args r => ⨆ (attP : ℕ) (oneP : ℕ) (acP : ℕ) (cntP : ℕ)
      (ordP : ℕ) (parP : ℕ) (dP : ℕ) (brP : ℕ) (zP : ℕ) (nbP : ℕ) (hdP : ℕ) (nxP : ℕ),
    ⌜args = [attP, oneP, acP, cntP, ordP, parP, dP, brP, zP, nbP, hdP, nxP, X.N, X.D.k] ∧
      ∃ h : r < X.D.k, ∃ z : Fin X.D.k, X.IsCenter z ⟨r, h⟩⌝ *
    Assn.list attP attL * Assn.list oneP (List.replicate X.N 1) * Assn.list acP X.acL *
    Assn.list cntP X.cntL * Assn.list ordP X.ord * Assn.list parP X.par *
    Assn.list dP (fnL X.D.k (X.liftF X.dirs)) * Assn.list brP X.brL * Assn.list zP X.zL *
    Assn.list nbP X.nbL * Assn.list hdP X.bk.1 * Assn.list nxP X.bk.2

theorem tdsPrep_meets {w : ℕ} {p : Program}
    {f countP dirsP flagsP nbProcP findZP findCP bucketsP : ℕ}
    (hp : p.procs[f]? = some (tdsPrep countP dirsP flagsP nbProcP findZP findCP bucketsP))
    (hcount : Meets w p countP ((tdsCountSpec w).withCost fun x _ =>
      90 * x.1.N + 45 * x.1.D.k + 100))
    (hdirs : Meets w p dirsP ((tdsDirsSpec w).withCost fun X _ => 70 * X.D.k + 40))
    (hflags : Meets w p flagsP ((tdsFlagsSpec w).withCost fun X _ => 45 * X.D.k + 20))
    (hnb : Meets w p nbProcP ((tdsNbSpec w).withCost fun X _ => 45 * X.D.k + 20))
    (hfz : Meets w p findZP ((tdsFindZSpec w).withCost fun X _ => 25 * X.D.k + 20))
    (hfc : Meets w p findCP ((tdsFindCSpec w).withCost fun x _ => 40 * x.1.D.k + 30))
    (hbk : Meets w p bucketsP ((tdsBucketsSpec w).withCost fun x _ =>
      100 * (x.1.N + x.1.D.k) + 40)) :
    Meets w p f ((tdsPrepSpec w).withCost fun x _ => 190 * x.1.N + 370 * x.1.D.k + 500) := by
  sep_enter ⟨X, attL, oneL⟩ with hatt hone hN3 hw hhd hnx
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hwN : X.N < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  sep_step from (X, attL, oneL)
  sep_step from X
  sep_step from X
  sep_step from X
  sep_step from X
  obtain ⟨hzk, hz⟩ := h
  sep_step from (⟨X, ⟨z, hzk⟩⟩ : Σ X : LeafCtx, Fin X.D.k)
  obtain ⟨hck, hcC⟩ := h
  have hfin : ∃ h : c < X.D.k, ∃ z : Fin X.D.k, X.IsCenter z ⟨c, h⟩ := ⟨hck, _, hcC⟩
  sep_step from (X, attL)
  sep_run

end MinorDecomp

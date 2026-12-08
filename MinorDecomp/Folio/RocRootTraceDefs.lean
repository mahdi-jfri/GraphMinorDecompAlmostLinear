module

public import MinorDecomp.Folio.RocRootTraceRow
import MinorDecomp.Wram.FastArithHook

/-!
# Shared structures and helper lemmas for root-table tracing (`RocRootTraceDefs`)

This file defines the shared structures, opaque separation-logic wrappers, and small helper lemmas
used across the top-level root-tracing procedures of **the rows-or-clique step of Lemma 14.1**
("Rows or a clique", Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

* `rocTopOp`, `rocCoreKeep`: irreducible wrappers hiding untouched heap frames during `sep_*` steps.
* `rocIncBuild_meets_free`: `Wram.incBuildSpec` specialized to `r = 0` with `Assn.free` and explicit
  credits.
* `RocTraceTableInput`, `RocTraceTablePre`, `rocInitTraceCtxCost`, `rocMakeRootEnv`,
  `rocTraceOutPtr`: shared input structure, precondition, and deterministic environment builder for
  `rocInitTraceCtx` and `rocTraceRootTable`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Credit-and-equality entailment helper into `Assn.gc`. -/
theorem rocTopStepLeGc {a b : ℤ} {P Q : Assn} (h : b ≤ a) (hPQ : P = Q) :
    $ a * P ≤ $ b * (Q * Assn.gc) := by
  rw [hPQ, show a = b + (a - b) by ring, Assn.credits_add, mul_assoc, mul_comm ($ (a - b)) Q]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega)))

/-- Irreducible wrapper to prevent `sep_step` / `sep_apply` from inspecting untouched spatial
atoms. -/
@[irreducible] def rocTopOp (A : Assn) : Assn := A

theorem rocTopOp_eq (A : Assn) : rocTopOp A = A := by unfold rocTopOp; rfl

/-- Opaque wrapper for the preserved core-memory assertion returned by `rocInitTraceCtx`, giving
`sep_apply` a concrete head constant to match. -/
@[irreducible] def rocCoreKeep (A : Assn) : Assn := A

theorem rocCoreKeep_eq (A : Assn) : rocCoreKeep A = A := by unfold rocCoreKeep; rfl

/-- `Wram.incBuildSpec` specialized to `r = 0` and rewritten from `Assn.tank` to `Assn.free` +
explicit credits. -/
theorem rocIncBuild_meets_free {w : ℕ} {p : Program} {incP : ℕ}
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ =>
      Wram.incBuildCost x.1.n x.1.m)) :
    Meets w p incP
      ({ pre := fun (G : Graph) args => ⨆ (g : ℕ) (h : ℕ),
          ⌜args = [g, h] ∧ G.IsValid ∧ g + 1 + 1 < 2 ^ w ∧
            h + G.n + 1 + (G.m + G.m) + (G.m + G.m) < 2 ^ w⌝ *
          Assn.list g G.encode *
          Assn.free h (G.n + 1 + (G.m + G.m) + (G.m + G.m)) *
          $ ((Wram.incBuildCost G.n G.m + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) : ℕ) : ℤ),
         post := fun (G : Graph) args v => ⨆ (g : ℕ) (h : ℕ),
          ⌜args = [g, h] ∧ v = h + G.n + 1 + (G.m + G.m) + (G.m + G.m)⌝ *
          Assn.list g G.encode *
          Wram.incAssn h (h + G.n + 1) (h + G.n + 1 + (G.m + G.m)) G } : Spec Graph) := by
  obtain ⟨body, hbody, htri⟩ := hinc
  refine ⟨body, hbody, fun G args => ?_⟩
  refine Tri.conseq (htri (G, 0) args) (fun ρ => ?_) (fun o ρ => ?_)
  · refine le_trans (le_of_eq ?_) (Assn.le_mul_gc _)
    simp only [Spec.withCost, Wram.incBuildSpec, Assn.tank, Nat.add_zero, Assn.iSup_mul,
      Assn.mul_iSup]
    refine iSup_congr fun g => iSup_congr fun h => ?_
    rw [Nat.cast_add, Assn.credits_add]; ac_rfl
  · refine le_trans (le_of_eq ?_) (Assn.le_mul_gc _)
    simp only [Spec.withCost, Wram.incBuildSpec, Assn.tank, Assn.free_zero, Nat.cast_zero,
      Assn.credits_zero, mul_one]

/-- Named input for `rocInitTraceCtxSpec` and `rocTraceRootTableSpec`. -/
structure RocTraceTableInput (C_lean : ℕ → ℕ) (C'_lean : ℕ) (eBound C_tg : ℕ × ℕ → ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) where
  G : Graph
  X : List ℕ
  h : ℕ
  d : ℕ
  gPtr : ℕ
  xPtr : ℕ
  hpCore : ℕ
  hp1 : ℕ
  hp2 : ℕ
  hp : ℕ
  r : ℕ
  hG : G.IsValid
  hXnd : X.Nodup
  out : RocPrepTreeOut G X (rowsOrCliqueM h X.length)
  st : RocPostLoopState
  hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d
    (hp2 + G.n + out.D.k + out.D.k + 3)
    (hp2 + rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (h, X.length, d) G.size) out.D.k st
  hfl0 : st.flag = 0

/-- Precondition of `rocInitTraceCtxSpec` and `rocTraceRootTableSpec`. -/
def RocTraceTablePre (w : ℕ) {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (C_lift : ℕ × ℕ × ℕ → ℕ)
    (inp : RocTraceTableInput C_lean C'_lean eBound C_tg T_bag) : Prop :=
  let m := rowsOrCliqueM inp.h inp.X.length
  let L := C_lean m * (inp.G.size + 1) + C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1)
  let loopBud := rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (inp.h, inp.X.length, inp.d) inp.G.size
  let traceBud := rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift
    (inp.h, inp.X.length, inp.d) inp.G.size
  inp.hp + 2 = inp.hpCore ∧
  inp.hpCore + 12 ≤ inp.hp1 ∧
  inp.hp1 + 16 ≤ inp.out.boPtr ∧
  inp.out.oeVal + inp.G.m ≤ inp.hp2 ∧
  inp.hp2 + inp.G.n + inp.out.D.k + inp.out.D.k + 3 ≤ inp.st.curHp ∧
  inp.st.curHp ≤ inp.hp2 + loopBud ∧
  inp.out.D.k ≤ L ∧
  totalBagSize inp.out.D ≤ L ∧
  inp.gPtr + inp.G.encode.length < 2 ^ w ∧
  inp.st.curHp + traceBud + inp.r < 2 ^ w

/-- Credit allowance for `rocInitTraceCtx`. -/
def rocInitTraceCtxCost (n m tblLen : ℕ) : ℕ :=
  185 * m + 31 * n + 80 * tblLen + 1000

/-- Deterministic `RocRootTraceEnv` constructed by `rocInitTraceCtx` from `inp`. -/
noncomputable def rocMakeRootEnv {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (C_lift : ℕ × ℕ × ℕ → ℕ)
    (inp : RocTraceTableInput C_lean C'_lean eBound C_tg T_bag)
    (hk_le : inp.out.D.k ≤ C_lean (rowsOrCliqueM inp.h inp.X.length) * (inp.G.size + 1) +
      C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1))
    (hb_le : totalBagSize inp.out.D ≤ C_lean (rowsOrCliqueM inp.h inp.X.length) * (inp.G.size + 1) +
      C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1)) :
    RocRootTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift :=
  let endHp := inp.st.curHp
  let incBase := endHp + 39
  let incEnd := incBase + inp.G.n + 1 + (inp.G.m + inp.G.m) + (inp.G.m + inp.G.m)
  let bCap := inp.X.length + inp.d
  let mCap := bCap * bCap
  let k := inp.out.D.k
  let traceBud := rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift
    (inp.h, inp.X.length, inp.d) inp.G.size
  { G := inp.G, X := inp.X, h := inp.h, d := inp.d, hp2 := inp.hp2,
    hG := inp.hG, hXnd := inp.hXnd, out := inp.out, st := inp.st,
    hinv := inp.hinv, hfl0 := inp.hfl0, hk_le := hk_le, hb_le := hb_le,
    gPtr := inp.gPtr, descPtrsA := inp.hp2 + inp.G.n + k, hdescPtrsA := rfl,
    oG := incBase, bG := incBase + inp.G.n + 1, eG := incBase + inp.G.n + 1 + (inp.G.m + inp.G.m),
    brIdA := incEnd,
    visA := incEnd + inp.G.n,
    vBufA := incEnd + inp.G.n + inp.G.n,
    teBufA := incEnd + inp.G.n + inp.G.n + inp.G.n,
    rootsA := incEnd + inp.G.n + inp.G.n + inp.G.n + inp.G.n,
    qLensA := incEnd + inp.G.n + inp.G.n + inp.G.n + inp.G.n + bCap,
    tLensA := incEnd + inp.G.n + inp.G.n + inp.G.n + inp.G.n + bCap + bCap,
    jArrA := incEnd + inp.G.n + inp.G.n + inp.G.n + inp.G.n + bCap + bCap + bCap,
    bfsMeta := endHp + 37,
    stkBagA := incEnd + inp.G.n + inp.G.n + inp.G.n + inp.G.n + bCap + bCap + bCap + mCap,
    stkReqA := incEnd + inp.G.n + inp.G.n + inp.G.n + inp.G.n + bCap + bCap + bCap + mCap + k,
    rtCtx := endHp, trCtx := endHp + 18, st2 := endHp + 35,
    liftBound := endHp + traceBud + inp.r }

/-- Output pointer computed by `rocInitTraceCtx`. -/
def rocTraceOutPtr (endHp n m a d k : ℕ) : ℕ :=
  let incEnd := endHp + 39 + n + 1 + (m + m) + (m + m)
  let bCap := a + d
  let mCap := bCap * bCap
  incEnd + n + n + n + n + bCap + bCap + bCap + mCap + k + k

end MinorDecomp

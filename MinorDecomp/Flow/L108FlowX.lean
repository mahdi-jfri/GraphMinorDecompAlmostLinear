module

public import MinorDecomp.Flow.MainProof
public import MinorDecomp.Flow.L108Closest

/-!
# `disjointPaths` returns the side closest to the sources

`disjointPathsSpec` says that the side of the separator answer is a reachable side. The program
writes the side of its last residual search, which is the side closest to the sources
(`L108Closest`, `L108Closest.lean`). This file proves the stronger spec `l108DisjointPathsSpecX` for
the same program, with the same cost. The proof is that of `disjointPaths_meets`
(`MainProof.lean`), with the closest side added at the end. The private helpers of
`MainProof.lean` are copied here with the prefix `l108X_`.

The growth of the fan cut in the program of Lemma 10.8 (`splitEntry`) uses it.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Flow

/-- The answer of `disjointPaths` with the closest side: as `IsDisjointPathsAnswer`, and in the
separator case the side is closest to the sources (`L108Closest`). -/
def L108AnswerX (G : Graph) (V A B : Set ℕ) (k : ℕ) (out : List ℕ) : Prop :=
  (∃ ps : List Path, IsDisjointABPaths G V A B ps ∧ ps.length = k ∧
      out = 0 :: ps.length :: ps.flatMap Path.encode) ∨
    (∃ (S A_side : List ℕ), S.Nodup ∧ A_side.Nodup ∧ S.length < k ∧
      IsABSeparator G V A B {v | v ∈ S} ∧
      (∃ ps : List Path, IsDisjointABPaths G V A B ps ∧ ps.length = S.length) ∧
      IsReachableSide G V A B {v | v ∈ S} {v | v ∈ A_side} ∧
      L108Closest G V A B S A_side ∧
      out = 1 :: encList S ++ encList A_side)

/-- `disjointPathsSpec` with the closest side in the answer (`L108AnswerX`). -/
def l108DisjointPathsSpecX (w : ℕ) : Spec FlowInput where
  pre x args :=
    ⨆ (o : ℕ) (b : ℕ) (e : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (h : ℕ),
      ⌜args = [o, b, e, x.G.n, mA, mB, mV, x.k, h] ∧
        x.G.IsValid ∧
        x.markA.length = x.G.n ∧ x.markB.length = x.G.n ∧ x.markV.length = x.G.n ∧
        h + flowSpace x.G.n < 2 ^ w⌝ *
      Wram.incAssn o b e x.G *
      Assn.list mA x.markA * Assn.list mB x.markB * Assn.list mV x.markV *
      Assn.tank h (flowSpace x.G.n + x.r)
  post x args v :=
    ⨆ (o : ℕ) (b : ℕ) (e : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (h : ℕ) (out : List ℕ),
      ⌜args = [o, b, e, x.G.n, mA, mB, mV, x.k, h] ∧
        v = h + flowSpace x.G.n ∧
        out.length ≤ 3 * x.G.n + 3 ∧
        L108AnswerX x.G (markSet x.markV) (markSet x.markA) (markSet x.markB) x.k out⌝ *
      Wram.incAssn o b e x.G *
      Assn.list mA x.markA * Assn.list mB x.markB * Assn.list mV x.markV *
      Assn.list h out * Assn.block (h + out.length) (flowSpace x.G.n - out.length) *
      Assn.tank (h + flowSpace x.G.n) x.r

/-! ## Heap layout helpers (copied from `MainProof.lean`) -/

private theorem l108X_nextEList_removeBackward (n : ℕ) (f : FlowState)
    (arcs : List (SplitNode × SplitNode × Option ℕ)) :
    nextEList n (removeBackward f arcs) = nextEList n f := by
  have h : (removeBackward f arcs).nextE = f.nextE := by
    induction arcs generalizing f with
    | nil => rfl
    | cons a as ih =>
      rw [removeBackward, List.foldl_cons]
      refine (ih _).trans ?_
      rcases a with ⟨x, y, e?⟩
      cases x <;> cases y <;> simp [applyRemoveStep] <;> split_ifs <;> rfl
  simp [nextEList, h]

private theorem l108X_split_flow_mem (h n usedA nextVA nextEA prevVA visA parA parEA : ℕ)
    (hu : usedA = h + (3 * n + 3)) (hnv : nextVA = usedA + n) (hne : nextEA = nextVA + n)
    (hpv : prevVA = nextEA + n) (hvi : visA = prevVA + n) (hpa : parA = visA + (n + n))
    (hpe : parEA = parA + (n + n)) :
    Assn.list h (List.replicate (12 * n + 3) 0) ≤
      Assn.block h (3 * n + 3) *
      Assn.list usedA (usedList n FlowState.empty) *
      Assn.list nextVA (List.replicate n 0) *
      Assn.list nextEA (nextEList n FlowState.empty) *
      Assn.list prevVA (List.replicate n 0) *
      Assn.list visA (List.replicate (n + n) 0) *
      Assn.list parA (List.replicate (n + n) 0) *
      Assn.list parEA (List.replicate n 0) := by
  subst hu hnv hne hpv hvi hpa hpe
  rw [usedList_empty, nextEList_empty]
  have hrep : List.replicate (12 * n + 3) 0 =
      List.replicate (3 * n + 3) 0 ++ List.replicate n 0 ++ List.replicate n 0 ++
      List.replicate n 0 ++ List.replicate n 0 ++ List.replicate (n + n) 0 ++
      List.replicate (n + n) 0 ++ List.replicate n 0 := by
    simp only [← List.replicate_add]; congr 1; wr_omega
  rw [hrep]
  simp only [Assn.list_append, List.length_append, List.length_replicate,
    show h + (3 * n + 3 + n) = h + (3 * n + 3) + n by wr_omega,
    show h + (3 * n + 3 + n + n) = h + (3 * n + 3) + n + n by wr_omega,
    show h + (3 * n + 3 + n + n + n) = h + (3 * n + 3) + n + n + n by wr_omega,
    show h + (3 * n + 3 + n + n + n + n) = h + (3 * n + 3) + n + n + n + n by wr_omega,
    show h + (3 * n + 3 + n + n + n + n + (n + n)) =
      h + (3 * n + 3) + n + n + n + n + (n + n) by wr_omega,
    show h + (3 * n + 3 + n + n + n + n + (n + n) + (n + n)) =
      h + (3 * n + 3) + n + n + n + n + (n + n) + (n + n) by wr_omega]
  have hb : Assn.list h (List.replicate (3 * n + 3) 0) ≤ Assn.block h (3 * n + 3) :=
    Assn.list_le_block (List.length_replicate)
  gcongr

private theorem l108X_collapse_flow_mem
    (h n outLen usedA nextVA nextEA prevVA visA parA parEA qA : ℕ)
    (hout : outLen ≤ 3 * n + 3)
    (hu : usedA = h + (3 * n + 3)) (hnv : nextVA = usedA + n) (hne : nextEA = nextVA + n)
    (hpv : prevVA = nextEA + n) (hvi : visA = prevVA + n) (hpa : parA = visA + (n + n))
    (hpe : parEA = parA + (n + n)) (hq : qA = parEA + n)
    (usedL nextVL nextEL prevVL visL parL parEL : List ℕ)
    (h1 : usedL.length = n) (h2 : nextVL.length = n) (h3 : nextEL.length = n)
    (h4 : prevVL.length = n) (h5 : visL.length = n + n) (h6 : parL.length = n + n)
    (h7 : parEL.length = n) :
    Assn.block (h + outLen) (3 * n + 3 - outLen) *
    Assn.list usedA usedL *
    Assn.list nextVA nextVL *
    Assn.list nextEA nextEL *
    Assn.list prevVA prevVL *
    Assn.list visA visL *
    Assn.list parA parL *
    Assn.list parEA parEL *
    Assn.block qA (n + n + 2) ≤
    Assn.block (h + outLen) (flowSpace n - outLen) := by
  subst hu hnv hne hpv hvi hpa hpe hq
  have b1 : Assn.list (h + (3 * n + 3)) usedL ≤ Assn.block (h + (3 * n + 3)) n :=
    Assn.list_le_block h1
  have b2 : Assn.list (h + (3 * n + 3) + n) nextVL ≤ Assn.block (h + (3 * n + 3) + n) n :=
    Assn.list_le_block h2
  have b3 : Assn.list (h + (3 * n + 3) + n + n) nextEL ≤
      Assn.block (h + (3 * n + 3) + n + n) n := Assn.list_le_block h3
  have b4 : Assn.list (h + (3 * n + 3) + n + n + n) prevVL ≤
      Assn.block (h + (3 * n + 3) + n + n + n) n := Assn.list_le_block h4
  have b5 : Assn.list (h + (3 * n + 3) + n + n + n + n) visL ≤
      Assn.block (h + (3 * n + 3) + n + n + n + n) (n + n) := Assn.list_le_block h5
  have b6 : Assn.list (h + (3 * n + 3) + n + n + n + n + (n + n)) parL ≤
      Assn.block (h + (3 * n + 3) + n + n + n + n + (n + n)) (n + n) := Assn.list_le_block h6
  have b7 : Assn.list (h + (3 * n + 3) + n + n + n + n + (n + n) + (n + n)) parEL ≤
      Assn.block (h + (3 * n + 3) + n + n + n + n + (n + n) + (n + n)) n :=
    Assn.list_le_block h7
  calc _ ≤ Assn.block (h + outLen) (3 * n + 3 - outLen) *
        Assn.block (h + (3 * n + 3)) n *
        Assn.block (h + (3 * n + 3) + n) n *
        Assn.block (h + (3 * n + 3) + n + n) n *
        Assn.block (h + (3 * n + 3) + n + n + n) n *
        Assn.block (h + (3 * n + 3) + n + n + n + n) (n + n) *
        Assn.block (h + (3 * n + 3) + n + n + n + n + (n + n)) (n + n) *
        Assn.block (h + (3 * n + 3) + n + n + n + n + (n + n) + (n + n)) n *
        Assn.block (h + (3 * n + 3) + n + n + n + n + (n + n) + (n + n) + n) (n + n + 2) := by
        gcongr
    _ = Assn.block (h + outLen) (flowSpace n - outLen) := by
        have hstep1 : h + outLen + (3 * n + 3 - outLen) = h + (3 * n + 3) := by wr_omega
        rw [← hstep1, ← Assn.block_add]
        simp only [show h + outLen + (3 * n + 3 - outLen) + n =
            h + outLen + (3 * n + 3 - outLen + n) by wr_omega, ← Assn.block_add]
        simp only [show h + outLen + (3 * n + 3 - outLen + n) + n =
            h + outLen + (3 * n + 3 - outLen + n + n) by wr_omega, ← Assn.block_add]
        simp only [show h + outLen + (3 * n + 3 - outLen + n + n) + n =
            h + outLen + (3 * n + 3 - outLen + n + n + n) by wr_omega, ← Assn.block_add]
        simp only [show h + outLen + (3 * n + 3 - outLen + n + n + n) + n =
            h + outLen + (3 * n + 3 - outLen + n + n + n + n) by wr_omega, ← Assn.block_add]
        simp only [show h + outLen + (3 * n + 3 - outLen + n + n + n + n) + (n + n) =
            h + outLen + (3 * n + 3 - outLen + n + n + n + n + (n + n)) by wr_omega, ← Assn.block_add]
        simp only [show h + outLen + (3 * n + 3 - outLen + n + n + n + n + (n + n)) + (n + n) =
            h + outLen + (3 * n + 3 - outLen + n + n + n + n + (n + n) + (n + n)) by wr_omega,
          ← Assn.block_add]
        simp only [show h + outLen + (3 * n + 3 - outLen + n + n + n + n + (n + n) + (n + n)) + n =
            h + outLen + (3 * n + 3 - outLen + n + n + n + n + (n + n) + (n + n) + n) by wr_omega,
          ← Assn.block_add]
        congr 1
        simp only [flowSpace]
        wr_omega

private theorem l108X_replicate_flowSpace_split_two (h n : ℕ) :
    Assn.list h (List.replicate (flowSpace n) 0) ≤
      Assn.list h [0, 0] * Assn.block (h + 2) (flowSpace n - 2) := by
  have hrep : List.replicate (flowSpace n) 0 = [0, 0] ++ List.replicate (flowSpace n - 2) 0 := by
    have hge : 2 ≤ flowSpace n := by simp [flowSpace]
    conv_lhs => rw [show flowSpace n = 2 + (flowSpace n - 2) by wr_omega, List.replicate_add]
    rfl
  rw [hrep, Assn.list_append]
  have hb : Assn.list (h + [0, 0].length) (List.replicate (flowSpace n - 2) 0) ≤
      Assn.block (h + 2) (flowSpace n - 2) := by
    simpa using Assn.list_le_block (a := h + 2) (l := List.replicate (flowSpace n - 2) 0)
      (List.length_replicate)
  gcongr

/-! ## The stronger theorem -/

set_option maxHeartbeats 2000000 in
/-- **`disjointPaths` with the closest side**: the program `disjointPaths` meets
`l108DisjointPathsSpecX` in `disjointPathsCost G.n G.m k` steps. The proof is that of
`disjointPaths_meets`, with one more fact at the end: the side is closest to the sources
(`l108_closest_of_bfs`). -/
theorem l108DisjointPaths_meetsX {w : ℕ} {p : Program}
    {f fillP qnewP bfsP augRemP augAddP wPathsP wSepP : ℕ}
    (hp : p.procs[f]? = some (disjointPaths fillP qnewP bfsP augRemP augAddP wPathsP wSepP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hqnew : Meets w p qnewP ((queueNewSpec w).withCost fun _ _ => 10))
    (hbfs : Meets w p bfsP ((flowBfsRoundSpec w).withCost fun x _ =>
      bfsRoundCost x.G.n (start (incNbr x.inc) x.G.n)))
    (hrem : Meets w p augRemP ((flowAugRemoveSpec w).withCost fun x _ => 120 * x.G.n + 30))
    (hadd : Meets w p augAddP ((flowAugAddSpec w).withCost fun x _ => 140 * x.G.n + 30))
    (hwP : Meets w p wPathsP ((flowWritePathsSpec w).withCost fun x _ => 200 * x.G.n + 60))
    (hwS : Meets w p wSepP ((flowWriteSepSpec w).withCost fun x _ => 120 * x.n + 60)) :
    Meets w p f ((l108DisjointPathsSpecX w).withCost fun x _ =>
      disjointPathsCost x.G.n x.G.m x.k) := by
  sep_enter ⟨G, markA, markB, markV, k, r⟩ with hG hmA hmB hmV hhw
  have hfs : flowSpace G.n = 14 * G.n + 5 := rfl
  have hV : ∀ v ∈ markSet markV, v < G.n := fun v hv => hmV ▸ hv.1
  have hinc : IsIncidence G (Wram.incidences G) := isIncidence_wram_incidences hG
  have hinc_le : start (incNbr (Wram.incidences G)) G.n ≤ 2 * G.m := hinc.2.2
  -- Execute the 11 address computations (keeping atomic variables!)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- Branch `if k == 0`
  sep_step
  · -- `k = 0`: return empty family of 0 paths `[0, 0]`
    subst hcond
    have hcost0 : disjointPathsCost G.n G.m 0 = 120 := by simp [disjointPathsCost]
    rw [hcost0]
    sep_apply Assn.tank_take h (flowSpace G.n) r
    sep_apply l108X_replicate_flowSpace_split_two h G.n
    have hblk0 : Assn.block (h + 2) (flowSpace G.n - 2) =
        Assn.block (h + ([0, 0] : List ℕ).length) (flowSpace G.n - ([0, 0] : List ℕ).length) := rfl
    sep_apply hblk0
    sep_step
    exact Or.inl ⟨[], ⟨fun _ h => by simp at h, fun i => Fin.elim0 i⟩, rfl, rfl⟩
  · -- `k ≠ 0`: strip `skip ;;`, then branch `if n == 0`
    sep_step
    sep_step
    · -- `G.n = 0`: write `[1, 0, 0]` (empty separator and empty reachable side of size `0 < k`)
      have hn0 : G.n = 0 := hcond_1
      have hcost0 : disjointPathsCost G.n G.m k = 120 := by simp [disjointPathsCost, hn0]
      rw [hcost0]
      have hfs0 : flowSpace G.n = 5 := by simp [flowSpace, hn0]
      sep_apply Assn.tank_take h (flowSpace G.n) r
      have hrep5 : Assn.list h (List.replicate (flowSpace G.n) 0) =
          (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * Assn.list (h + 3) [0, 0] := by
        rw [hfs0]
        change Assn.list h [0, 0, 0, 0, 0] = _
        rw [Assn.list_cons, Assn.list_cons, Assn.list_cons,
          show h + 1 + 1 = h + 2 by wr_omega, show h + 2 + 1 = h + 3 by wr_omega,
          mul_assoc, mul_assoc]
      sep_apply hrep5
      sep_step; sep_step
      have hcomb100 : (h ↦ 1) * (h + 1 ↦ 0) * (h + 2 ↦ 0) = Assn.list h [1, 0, 0] := by
        rw [Assn.list_cons, Assn.list_cons, Assn.list_cons, Assn.list_nil, mul_one,
          show h + 1 + 1 = h + 2 by wr_omega, mul_assoc]
      have hblk2 : Assn.list (h + 3) [0, 0] ≤
          Assn.block (h + ([1, 0, 0] : List ℕ).length)
            (flowSpace G.n - ([1, 0, 0] : List ℕ).length) := by
        rw [hfs0]; exact Assn.list_le_block rfl
      sep_apply hcomb100
      sep_apply hblk2
      sep_step
      right
      refine ⟨[], [], List.nodup_nil, List.nodup_nil, by simp; wr_omega,
        ⟨fun _ hv => by simp at hv, fun P hP => ?_⟩,
        ⟨[], ⟨fun _ h => by simp at h, fun i => Fin.elim0 i⟩, rfl⟩,
        ⟨fun _ hv => hv, fun _ hv => by simp at hv, fun v hv => by have := hV v hv.1; wr_omega,
          fun v hv _ _ => by have := hV v hv; wr_omega, fun u hu => by simp at hu⟩,
        fun _ _ _ v hv => by simp at hv, rfl⟩
      have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1.1
      have hvV := hP.1.2.2.2.1 (P.verts[0]'hpos) (List.getElem_mem hpos)
      have := hV _ hvV; wr_omega
    · -- Main case: `k ≠ 0` and `G.n ≠ 0`
      sep_step
      have hcost_main : disjointPathsCost G.n G.m k =
          k * (900 * G.n + 250 * G.m + 250) + 280 * G.n + 260 := by
        simp [disjointPathsCost, hcond, hcond_1]
      rw [hcost_main]
      sep_apply wram_incAssn_eq o b e G
      -- Split tank into `12 * n + 3` cells + remaining tank `(2 * n + 2) + r` at `qA`
      have htank_rw : Assn.tank h (flowSpace G.n + r) =
          Assn.tank h ((12 * G.n + 3) + (G.n + G.n + 2 + r)) := by
        congr 1; simp only [flowSpace]; wr_omega
      sep_apply htank_rw
      sep_apply Assn.tank_take h (12 * G.n + 3) (G.n + G.n + 2 + r)
      have hqA_addr : h + (12 * G.n + 3) = qA := by wr_omega
      sep_apply (congrArg (fun a => Assn.tank a (G.n + G.n + 2 + r)) hqA_addr)
      sep_apply l108X_split_flow_mem h G.n outEnd nextVA nextEA prevVA visA (visA + nn) parEA
        (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      -- Call `fillP(nextVA, n, n)` and `fillP(prevVA, n, n)`
      sep_step from (List.replicate G.n 0, G.n)
      sep_apply (congrArg (Assn.list nextVA) (nextVList_empty G.n)).symm
      sep_step from (List.replicate G.n 0, G.n)
      sep_apply (congrArg (Assn.list prevVA) (prevVList_empty G.n)).symm
      -- Call `qnewP(qA, nn)` and collapse empty queue to block `Assn.block qA (nn + 2)`
      sep_step from (G.n + G.n, r)
      sep_apply queue_le_block qA (G.n + G.n) 0 []
      have htank_end : qA + (G.n + G.n + 2) = h + flowSpace G.n := by wr_omega
      sep_apply (congrArg (fun a => Assn.tank a r) htank_end)
      -- `j := 0; done := 0`
      sep_step
      sep_step
      -- Main augmentation `while done == 0` loop
      sep_while
        (fun (st : ℕ × ℕ × FlowState × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
          let (done, j, fl, Qs, vis, par, parE, found, rwv) := st
          (⟨[o, b, e, G.n, mA, mB, mV, k, h, nn, outEnd, outEnd, nextVA, nextEA,
             prevVA, visA, visA + nn, parEA, qA, endH, rwv, j, done, found],
            done ≤ 1 ∧ j ≤ k ∧ (done = 0 → j < k) ∧
              IsUnitFlow G (markSet markV) (markSet markA) (markSet markB) fl ∧
              flowVal G.n (markSet markA) fl = j ∧
              vis.length = G.n + G.n ∧ par.length = G.n + G.n ∧ parE.length = G.n ∧
              (done = 1 → j = k ∨
                FlowBfsInv G (markSet markV) (markSet markA) (markSet markB) fl
                  G.n Qs.length Qs vis par parE (G.n + G.n)),
            (if done = 0 then k - j else 0) * (900 * G.n + 250 * G.m + 250) + (220 * G.n + 120),
            [Assn.adj o b G.n (incNbr (Wram.incidences G)),
             Assn.list e (targets G.n (incEdge (Wram.incidences G))),
             Assn.list mA markA, Assn.list mB markB, Assn.list mV markV,
             Assn.block h (3 * G.n + 3),
             Assn.list outEnd (usedList G.n fl), Assn.list nextVA (nextVList G.n fl),
             Assn.list nextEA (nextEList G.n fl), Assn.list prevVA (prevVList G.n fl),
             Assn.list visA vis, Assn.list (visA + nn) par, Assn.list parEA parE,
             Assn.block qA (G.n + G.n + 2), Assn.tank (h + flowSpace G.n) r]⟩ : SInv))
        (fun st => if st.1 = 0 then k - st.2.1 else 0)
        from (0, 0, FlowState.empty, [], List.replicate (G.n + G.n) 0,
              List.replicate (G.n + G.n) 0, List.replicate G.n 0, 0, r_1)
        with ⟨done, j, fl, Qs, vis, par, parE, found, rwv⟩
      · -- Loop body: `done = 0`, so `j < k`
        subst hcond_2
        have hj_lt : j < k := hinv_2 rfl
        -- Call `bfsP`
        sep_step from ⟨G, Wram.incidences G, markA, markB, markV, fl, vis, par, parE⟩
          with hf_le hbfs_post
        have hvis'_l := hbfs_post.vis_len
        have hpar'_l := hbfs_post.par_len
        have hparE'_l := hbfs_post.parE_len
        -- Branch `if found_1 < nn`
        sep_step
        · -- Found augmenting path!
          have hf_lt : found_1 < G.n + G.n := by wr_omega
          have hf_mem : found_1 ∈ Qs_1 := by
            rcases hbfs_post.found_ok with ⟨heq, _⟩ | ⟨hmem, _⟩
            · wr_omega
            · exact hmem
          obtain ⟨P, hP_arcs⟩ := hbfs_post.toAugPath hV hf_lt
          -- Pass 1: `augRemP`
          sep_step from ⟨G, markSet markV, markSet markA, markSet markB, fl, fl, Qs_1, vis_1,
            par_1, parE_1, found_1⟩
          sep_apply (congrArg (Assn.list nextEA)
            (l108X_nextEList_removeBackward G.n fl
              (parArcsRev G.n par_1 parE_1 (G.n + G.n) found_1))).symm
          -- Pass 2: `augAddP`
          sep_step from ⟨G, markSet markV, markSet markA, markSet markB, fl,
            removeBackward fl (parArcsRev G.n par_1 parE_1 (G.n + G.n) found_1),
            Qs_1, vis_1, par_1, parE_1, found_1⟩
          -- Connect the two-pass result to `augment P`
          have haug_eq : addForward
              (removeBackward fl (parArcsRev G.n par_1 parE_1 (G.n + G.n) found_1))
              (parArcsRev G.n par_1 parE_1 (G.n + G.n) found_1) = augment P := by
            rw [← hP_arcs, removeBackward_reverse, addForward_reverse P]; rfl
          have hfl' : IsUnitFlow G (markSet markV) (markSet markA) (markSet markB) (augment P) :=
            augment_isUnitFlow hinv_3 P
          have hval' : flowVal G.n (markSet markA) (augment P) = j + 1 := by
            rw [augment_flowVal hinv_3 hV P, hinv_4]
          generalize hfl_next : augment P = fl' at haug_eq hfl' hval'
          rw [haug_eq]
          -- `j := j + 1; if j == k { done := 1 }`
          sep_step
          sep_step
          · -- `j + 1 = k`: set `done := 1`
            sep_run
            sep_exists (1, j + 1, fl', Qs_1, vis_1, par_1, parE_1, found_1, 0)
            simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_zero, zero_mul,
              show k - j = 1 by wr_omega, Nat.cast_one, one_mul, bfsRoundCost]
            wr_omega
          · -- `j + 1 < k`: keep `done = 0`
            sep_run
            sep_exists (0, j + 1, fl', Qs_1, vis_1, par_1, parE_1, found_1, 0)
            simp only [↓reduceIte, show k - j = (k - (j + 1)) + 1 by wr_omega,
              Nat.cast_add, Nat.cast_one, add_mul, one_mul, bfsRoundCost]
            wr_omega
        · -- `found_1 = nn`: no augmenting path, set `done := 1`!
          have hf_eq : found_1 = G.n + G.n := by wr_omega
          subst hf_eq
          sep_run
          sep_exists (1, j, fl, Qs_1, vis_1, par_1, parE_1, G.n + G.n, rwv)
          · have hge1 : (1 : ℤ) ≤ ↑(k - j) := by wr_omega
            have hmul : (900 * (G.n : ℤ) + 250 * G.m + 250) ≤
                ↑(k - j) * (900 * (G.n : ℤ) + 250 * G.m + 250) := by
              simpa only [one_mul] using
                Int.mul_le_mul_of_nonneg_right hge1
                  (by wr_omega : (0 : ℤ) ≤ 900 * (G.n : ℤ) + 250 * G.m + 250)
            simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_zero, zero_mul, bfsRoundCost]
            wr_omega
          · exact fun _ => Or.inr hbfs_post
      · -- Exit `while`: `done ≠ 0`, so `done = 1`
        have hdone1 : done = 1 := by wr_omega
        subst hdone1
        have hdone_disj := hinv_8 rfl
        sep_apply (wram_incAssn_eq o b e G).symm
        -- Branch `if j == k`
        sep_step
        · -- `j = k`: write `k` disjoint paths via `wPathsP`
          subst hcond_3
          sep_step from ⟨G, markA, markB, markV, fl, 3 * G.n + 3⟩ with _ hout_le
          have hout_le3 : (0 :: (extractPaths G.n (markSet markA) fl).length ::
              (extractPaths G.n (markSet markA) fl).flatMap Path.encode).length ≤ 3 * G.n + 3 := by
            simp only [List.length_cons] at hout_le ⊢; wr_omega
          sep_apply l108X_collapse_flow_mem h G.n
            (0 :: (extractPaths G.n (markSet markA) fl).length ::
              (extractPaths G.n (markSet markA) fl).flatMap Path.encode).length
            outEnd nextVA nextEA prevVA visA (visA + nn) parEA qA hout_le3
            (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
            (usedList G.n fl) (nextVList G.n fl) (nextEList G.n fl) (prevVList G.n fl)
            vis par parE
            (length_usedList G.n fl) (length_nextVList G.n fl) (length_nextEList G.n fl)
            (length_prevVList G.n fl) hinv_5 hinv_6 hinv_7
          sep_step
          exact Or.inl ⟨extractPaths G.n (markSet markA) fl,
            extractPaths_isDisjointABPaths hinv_3 hV,
            by rw [length_extractPaths, hinv_4], rfl⟩
        · -- `j ≠ k`, so `j < k` and `FlowBfsInv ... (G.n + G.n)` holds: write the minimum
          -- separator and the reachable side
          have hbfs_none : FlowBfsInv G (markSet markV) (markSet markA) (markSet markB) fl
              G.n Qs.length Qs vis par parE (G.n + G.n) := by
            rcases hdone_disj with hjk | hbi
            · exact absurd hjk hcond_3
            · exact hbi
          have hclosed : IsClosedNoSink G (markSet markV) (markSet markA) (markSet markB) fl
              (visPred G.n vis) := hbfs_none.toClosedNoSink hinv_3 hV
          sep_step from ⟨G.n, markV, vis, 3 * G.n + 3⟩ with _ hout_le
          generalize hS_eq : cutList G.n (markSet markV) (visPred G.n vis) = S at h_4 hout_le ⊢
          generalize hA_eq : reachList G.n (markSet markV) (visPred G.n vis) = A_side
            at h_4 hout_le ⊢
          have hout_le3 : (1 :: encList S ++ encList A_side).length ≤ 3 * G.n + 3 := by wr_omega
          sep_apply l108X_collapse_flow_mem h G.n (1 :: encList S ++ encList A_side).length
            outEnd nextVA nextEA prevVA visA (visA + nn) parEA qA hout_le3
            (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
            (usedList G.n fl) (nextVList G.n fl) (nextEList G.n fl) (prevVList G.n fl)
            vis par parE
            (length_usedList G.n fl) (length_nextVList G.n fl) (length_nextEList G.n fl)
            (length_prevVList G.n fl) hinv_5 hinv_6 hinv_7
          sep_step
          right
          have hS_len : S.length = j := by
            rw [← hS_eq, cutList_length hinv_3 hclosed hV, hinv_4]
          have hS_set : {v | v ∈ S} = cutOfClosed (markSet markV) (visPred G.n vis) := by
            rw [← hS_eq]; ext v; exact mem_cutList hV
          have hA_set : {v | v ∈ A_side} = reachOfClosed (markSet markV) (visPred G.n vis) := by
            rw [← hA_eq]; ext v; exact mem_reachList hV
          refine ⟨S, A_side, hS_eq ▸ cutList_nodup G.n _ _, hA_eq ▸ reachList_nodup G.n _ _,
            by wr_omega, ?_, ?_, ?_, ?_, rfl⟩
          · rw [hS_set]; exact cutOfClosed_isABSeparator hclosed
          · exact ⟨extractPaths G.n (markSet markA) fl,
              extractPaths_isDisjointABPaths hinv_3 hV,
              by rw [length_extractPaths, hinv_4, hS_len]⟩
          · rw [hS_set, hA_set]; exact isReachableSide_reachOfClosed hclosed
          · rw [← hS_eq, ← hA_eq]
            exact l108_closest_of_bfs hinv_3 hV hbfs_none (by rw [hS_eq, hS_len, hinv_4])
      · -- Entry to `while`: remaining initial invariant goals
        exact isUnitFlow_empty G _ _ _
      · exact flowVal_empty G.n _

/-- **Module theorem for `flowMod` with the closest side**: in any program placing `arrayMod`,
`stackMod`, and `flowMod`, `idx "disjointPaths"` meets `l108DisjointPathsSpecX w`. -/
theorem l108FlowMod_meetsX {w : ℕ} {p : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hfl : flowMod.Placed p idx) :
    Meets w p (idx "disjointPaths") ((l108DisjointPathsSpecX w).withCost fun x _ =>
      disjointPathsCost x.G.n x.G.m x.k) := by
  have hfill := fill_meets (w := w) (arrayMod_get harr (n := "fill") (by simp [arrayMod]))
  have hqnew := queueNew_meets (w := w)
    (hstk.get (n := "queueNew") (b := fun _ => queueNew) (by simp [stackMod]))
  have henq := enqueue_meets (w := w)
    (hstk.get (n := "enqueue") (b := fun _ => enqueue) (by simp [stackMod]))
  have hdeq := dequeue_meets (w := w)
    (hstk.get (n := "dequeue") (b := fun _ => dequeue) (by simp [stackMod]))
  have hqsz := queueSize_meets (w := w)
    (hstk.get (n := "queueSize") (b := fun _ => queueSize) (by simp [stackMod]))
  have hscan := flowBfsScanOut_meets (w := w)
    (hfl.get (n := "flowBfsScanOut") (b := fun idx => flowBfsScanOut (idx "enqueue"))
      (by simp [flowMod]))
    henq
  have hbfs := flowBfsRound_meets (w := w)
    (hfl.get (n := "flowBfsRound")
      (b := fun idx => flowBfsRound (idx "fill") (idx "enqueue") (idx "dequeue")
        (idx "queueSize") (idx "flowBfsScanOut")) (by simp [flowMod]))
    hfill henq hdeq hqsz hscan
  have hrem := flowAugRemove_meets (w := w)
    (hfl.get (n := "flowAugRemove") (b := fun _ => flowAugRemove) (by simp [flowMod]))
  have hadd := flowAugAdd_meets (w := w)
    (hfl.get (n := "flowAugAdd") (b := fun _ => flowAugAdd) (by simp [flowMod]))
  have hwo := flowWriteOnePath_meets (w := w)
    (hfl.get (n := "flowWriteOnePath") (b := fun _ => flowWriteOnePath) (by simp [flowMod]))
  have hwP := flowWritePaths_meets (w := w)
    (hfl.get (n := "flowWritePaths") (b := fun idx => flowWritePaths (idx "flowWriteOnePath"))
      (by simp [flowMod]))
    hwo
  have hwS := flowWriteSep_meets (w := w)
    (hfl.get (n := "flowWriteSep") (b := fun _ => flowWriteSep) (by simp [flowMod]))
  have hdp := hfl.get (n := "disjointPaths")
    (b := fun idx => disjointPaths (idx "fill") (idx "queueNew") (idx "flowBfsRound")
      (idx "flowAugRemove") (idx "flowAugAdd") (idx "flowWritePaths") (idx "flowWriteSep"))
    (by simp [flowMod])
  exact l108DisjointPaths_meetsX hdp hfill hqnew hbfs hrem hadd hwP hwS

end MinorDecomp.Flow

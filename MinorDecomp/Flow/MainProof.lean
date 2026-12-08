module

public import MinorDecomp.Flow.BfsProof
public import MinorDecomp.Flow.AugWriteProof
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Wram.FastArithHook

/-!
# Verification of `disjointPaths` and `flowMod`

This file proves the top-level WordRAM correctness and running-time bounds for `disjointPaths`
(`MinorDecomp/Flow/ProgramDefs.lean`):

* `disjointPaths_meets`: explicit running time `O(k · (n + m) + 1)` and functional correctness
  against `disjointPathsSpec` (using the shared incidence layout `Wram.incAssn` of
  `MinorDecomp/Wram/Incidence.lean`, returning either `k` vertex-disjoint `A–B` paths or a minimum
  `A–B` separator of `< k` vertices together with its reachable side).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Flow

/-! ## Heap layout and augmentation helpers for `disjointPaths` -/

private theorem nextEList_removeBackward (n : ℕ) (f : FlowState)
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

private theorem split_flow_mem (h n usedA nextVA nextEA prevVA visA parA parEA : ℕ)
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
  simp only [Assn.list_append, List.length_append, List.length_replicate, ← Nat.add_assoc]
  have hb : Assn.list h (List.replicate (3 * n + 3) 0) ≤ Assn.block h (3 * n + 3) :=
    Assn.list_le_block (List.length_replicate)
  gcongr

private theorem collapse_flow_mem (h n outLen usedA nextVA nextEA prevVA visA parA parEA qA : ℕ)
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
        repeat rw [Nat.add_assoc (h + outLen), ← Assn.block_add]
        congr 1
        simp only [flowSpace]
        wr_omega

private theorem replicate_flowSpace_split_two (h n : ℕ) :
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

/-! ## Explicit cost function and verification of `disjointPaths` -/

/-- Explicit step bound for `disjointPaths`: `O(k · (n + m) + 1)`. -/
def disjointPathsCost (n m k : ℕ) : ℕ :=
  if k = 0 ∨ n = 0 then 120
  else k * (900 * n + 250 * m + 250) + 280 * n + 260

theorem disjointPathsCost_le (n m k : ℕ) :
    disjointPathsCost n m k ≤ 1500 * (k * (n + m) + 1) := by
  unfold disjointPathsCost
  split_ifs with h
  · wr_omega
  · push Not at h
    rcases h with ⟨hk, hn⟩
    have h1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have h2 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hkn : k ≤ k * (n + m) := by wr_nlinarith
    have hnk : n ≤ k * (n + m) := by wr_nlinarith
    have hkm : k * m ≤ k * (n + m) := by wr_nlinarith
    have hkn' : k * n ≤ k * (n + m) := by wr_nlinarith
    wr_nlinarith

private lemma fl_step_lt {a k r m : ℕ} (h : a + (k + r) < m) :
    a + k < m ∧ (a + k) + r < m := by
  rw [← Nat.add_assoc] at h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h, h⟩

private lemma fl_step_lt2 {a k1 k2 r m : ℕ} (h : a + ((k1 + k2) + r) < m) :
    a + k1 < m ∧ (a + k1) + k2 < m ∧ (a + k1 + k2) + r < m := by
  rw [← Nat.add_assoc, ← Nat.add_assoc] at h
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h),
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h, h⟩

private lemma fl_step_lt3 {a k1 k2 k3 r m : ℕ} (h : a + ((k1 + k2 + k3) + r) < m) :
    a + k1 < m ∧ (a + k1) + k2 < m ∧ (a + k1 + k2) + k3 < m ∧ (a + k1 + k2 + k3) + r < m := by
  rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at h
  have h3 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have h2 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2, h2, h3, h⟩

/-- Parameterized answer of `disjointPaths`: as `IsDisjointPathsAnswer`, with an extra
separator-case predicate `Extra G V A B S A_side` (used e.g. for `L108Closest`). -/
def IsDisjointPathsAnswerWith
    (Extra : Graph → Set ℕ → Set ℕ → Set ℕ → List ℕ → List ℕ → Prop)
    (G : Graph) (V A B : Set ℕ) (k : ℕ) (out : List ℕ) : Prop :=
  (∃ ps : List Path, IsDisjointABPaths G V A B ps ∧ ps.length = k ∧
      out = 0 :: ps.length :: ps.flatMap Path.encode) ∨
    (∃ (S A_side : List ℕ), S.Nodup ∧ A_side.Nodup ∧ S.length < k ∧
      IsABSeparator G V A B {v | v ∈ S} ∧
      (∃ ps : List Path, IsDisjointABPaths G V A B ps ∧ ps.length = S.length) ∧
      IsReachableSide G V A B {v | v ∈ S} {v | v ∈ A_side} ∧
      Extra G V A B S A_side ∧
      out = 1 :: encList S ++ encList A_side)

/-- Parameterized specification of `disjointPaths` carrying an extra separator-case predicate
`Extra` (definitionally equal to `l108DisjointPathsSpecX` when `Extra = L108Closest`). -/
def disjointPathsSpecWith (w : ℕ)
    (Extra : Graph → Set ℕ → Set ℕ → Set ℕ → List ℕ → List ℕ → Prop) : Spec FlowInput where
  pre := (disjointPathsSpec w).pre
  post x args v :=
    ⨆ (o : ℕ) (b : ℕ) (e : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (h : ℕ) (out : List ℕ),
      ⌜args = [o, b, e, x.G.n, mA, mB, mV, x.k, h] ∧
        v = h + flowSpace x.G.n ∧
        out.length ≤ 3 * x.G.n + 3 ∧
        IsDisjointPathsAnswerWith Extra x.G (markSet x.markV) (markSet x.markA)
          (markSet x.markB) x.k out⌝ *
      Wram.incAssn o b e x.G *
      Assn.list mA x.markA * Assn.list mB x.markB * Assn.list mV x.markV *
      Assn.list h out * Assn.block (h + out.length) (flowSpace x.G.n - out.length) *
      Assn.tank (h + flowSpace x.G.n) x.r

set_option maxHeartbeats 2000000 in
/-- **Parameterized correctness and explicit cost of `disjointPaths`**: finds either `k`
vertex-disjoint `A–B` paths in `G[V]` or a minimum `A–B` separator of `< k` vertices together with
its reachable side and any `Extra` property implied by the final BFS search. -/
theorem disjointPaths_meets_with
    {Extra : Graph → Set ℕ → Set ℕ → Set ℕ → List ℕ → List ℕ → Prop}
    (hExtra_empty : ∀ {G : Graph} {V A B : Set ℕ},
      G.n = 0 → (∀ v ∈ V, v < G.n) → Extra G V A B [] [])
    (hExtra_bfs : ∀ {G : Graph} {V A B : Set ℕ} {f : FlowState} {Qs vis par parE : List ℕ},
      IsUnitFlow G V A B f → (∀ v ∈ V, v < G.n) →
      FlowBfsInv G V A B f G.n Qs.length Qs vis par parE (G.n + G.n) →
      (cutList G.n V (visPred G.n vis)).length = flowVal G.n A f →
      Extra G V A B (cutList G.n V (visPred G.n vis)) (reachList G.n V (visPred G.n vis)))
    {w : ℕ} {p : Program}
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
    Meets w p f ((disjointPathsSpecWith w Extra).withCost fun x _ =>
      disjointPathsCost x.G.n x.G.m x.k) := by
  sep_enter ⟨G, markA, markB, markV, k, r⟩ with hG hmA hmB hmV hhw
  have hfs : flowSpace G.n = 14 * G.n + 5 := rfl
  have hV : ∀ v ∈ markSet markV, v < G.n := fun v hv => hmV ▸ hv.1
  have hinc : IsIncidence G (Wram.incidences G) := isIncidence_wram_incidences hG
  have hinc_le : start (incNbr (Wram.incidences G)) G.n ≤ 2 * G.m := hinc.2.2
  -- Execute the 11 address computations with a running tail bound (no multi-eq `wr_omega`)
  have hnn_lt : G.n + G.n < 2 ^ w := by wr_linarith only [hhw, hfs]
  sep_step -- nn
  have htail : h + ((nn + G.n + 3) + (G.n + (G.n + (G.n + (G.n +
      (nn + (nn + (G.n + ((nn + 2) + 0))))))))) < 2 ^ w := by
    wr_linarith only [hhw, hfs, hnn]
  obtain ⟨h1, h2, h3, htail⟩ := fl_step_lt3 htail; sep_step; rw [← houtEnd] at htail; clear h1 h2 h3 -- outEnd
  sep_step -- usedA
  obtain ⟨h1, htail⟩ := fl_step_lt htail; sep_step; rw [← hnextVA] at htail; clear h1 -- nextVA
  obtain ⟨h1, htail⟩ := fl_step_lt htail; sep_step; rw [← hnextEA] at htail; clear h1 -- nextEA
  obtain ⟨h1, htail⟩ := fl_step_lt htail; sep_step; rw [← hprevVA] at htail; clear h1 -- prevVA
  obtain ⟨h1, htail⟩ := fl_step_lt htail; sep_step; rw [← hvisA] at htail; clear h1 -- visA
  obtain ⟨h1, htail⟩ := fl_step_lt htail; sep_step; clear h1 -- parA (`visA + nn`)
  obtain ⟨h1, htail⟩ := fl_step_lt htail; sep_step; rw [← hparEA] at htail; clear h1 -- parEA
  obtain ⟨h1, htail⟩ := fl_step_lt htail; sep_step; rw [← hqA] at htail; clear h1 -- qA
  obtain ⟨h1, h2, _⟩ := fl_step_lt2 htail; sep_step; clear h1 h2 htail -- endH
  have houtEnd_eq : outEnd = h + (3 * G.n + 3) := by wr_linarith only [hnn, houtEnd]
  have hparA_eq : visA + nn = visA + (G.n + G.n) := by rw [hnn]
  have hqA_eq : qA = h + (12 * G.n + 3) := by
    wr_linarith only [hnn, houtEnd_eq, hnextVA, hnextEA, hprevVA, hvisA, hparEA, hqA]
  have hendH_eq : endH = h + flowSpace G.n := by
    wr_linarith only [hfs, hnn, hqA_eq, hendH]
  have hw2 : 2 < 2 ^ w := by wr_linarith only [hhw, hfs]
  -- Branch `if k == 0`
  sep_step
  · -- `k = 0`: return empty family of 0 paths `[0, 0]`
    subst hcond
    have hcost0 : disjointPathsCost G.n G.m 0 = 120 := by simp [disjointPathsCost]
    rw [hcost0]
    sep_apply Assn.tank_take h (flowSpace G.n) r
    sep_apply replicate_flowSpace_split_two h G.n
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
        hExtra_empty hn0 hV, rfl⟩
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
      sep_apply (congrArg (fun a => Assn.tank a (G.n + G.n + 2 + r)) hqA_eq.symm)
      sep_apply split_flow_mem h G.n outEnd nextVA nextEA prevVA visA (visA + nn) parEA
        houtEnd_eq hnextVA hnextEA hprevVA hvisA hparA_eq (by rw [hparEA, hparA_eq, hnn])
      -- Call `fillP(nextVA, n, n)` and `fillP(prevVA, n, n)`
      sep_step from (List.replicate G.n 0, G.n)
      sep_apply (congrArg (Assn.list nextVA) (nextVList_empty G.n)).symm
      sep_step from (List.replicate G.n 0, G.n)
      sep_apply (congrArg (Assn.list prevVA) (prevVList_empty G.n)).symm
      -- Call `qnewP(qA, nn)` and collapse empty queue to block `Assn.block qA (nn + 2)`
      sep_step from (G.n + G.n, r)
      sep_apply queue_le_block qA (G.n + G.n) 0 []
      have htank_end : qA + (G.n + G.n + 2) = h + flowSpace G.n := by
        rw [← hendH_eq, hendH, hnn, ← Nat.add_assoc]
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
            (nextEList_removeBackward G.n fl (parArcsRev G.n par_1 parE_1 (G.n + G.n) found_1))).symm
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
                Int.mul_le_mul_of_nonneg_right hge1 (by wr_omega : (0 : ℤ) ≤ 900 * (G.n : ℤ) + 250 * G.m + 250)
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
          sep_apply collapse_flow_mem h G.n
            (0 :: (extractPaths G.n (markSet markA) fl).length ::
              (extractPaths G.n (markSet markA) fl).flatMap Path.encode).length
            outEnd nextVA nextEA prevVA visA (visA + nn) parEA qA hout_le3
            houtEnd_eq hnextVA hnextEA hprevVA hvisA hparA_eq (by rw [hparEA, hparA_eq, hnn]) hqA
            (usedList G.n fl) (nextVList G.n fl) (nextEList G.n fl) (prevVList G.n fl)
            vis par parE
            (length_usedList G.n fl) (length_nextVList G.n fl) (length_nextEList G.n fl)
            (length_prevVList G.n fl) hinv_5 hinv_6 hinv_7
          sep_step
          exact Or.inl ⟨extractPaths G.n (markSet markA) fl,
            extractPaths_isDisjointABPaths hinv_3 hV,
            by rw [length_extractPaths, hinv_4], rfl⟩
        · -- `j ≠ k`, so `j < k` and `FlowBfsInv ... (G.n + G.n)` holds: write minimum separator + reachable side
          have hbfs_none : FlowBfsInv G (markSet markV) (markSet markA) (markSet markB) fl
              G.n Qs.length Qs vis par parE (G.n + G.n) := by
            rcases hdone_disj with hjk | hbi
            · exact absurd hjk hcond_3
            · exact hbi
          have hclosed : IsClosedNoSink G (markSet markV) (markSet markA) (markSet markB) fl
              (visPred G.n vis) := hbfs_none.toClosedNoSink hinv_3 hV
          sep_step from ⟨G.n, markV, vis, 3 * G.n + 3⟩ with _ hout_le
          generalize hS_eq : cutList G.n (markSet markV) (visPred G.n vis) = S at h_4 hout_le ⊢
          generalize hA_eq : reachList G.n (markSet markV) (visPred G.n vis) = A_side at h_4 hout_le ⊢
          have hout_le3 : (1 :: encList S ++ encList A_side).length ≤ 3 * G.n + 3 := by wr_omega
          sep_apply collapse_flow_mem h G.n (1 :: encList S ++ encList A_side).length
            outEnd nextVA nextEA prevVA visA (visA + nn) parEA qA hout_le3
            houtEnd_eq hnextVA hnextEA hprevVA hvisA hparA_eq (by rw [hparEA, hparA_eq, hnn]) hqA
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
            exact hExtra_bfs hinv_3 hV hbfs_none (by rw [hS_eq, hS_len, hinv_4])
      · -- Entry to `while`: remaining initial invariant goals
        exact isUnitFlow_empty G _ _ _
      · exact flowVal_empty G.n _

/-- **Correctness and explicit cost of `disjointPaths`**: finds either `k` vertex-disjoint `A–B`
paths in `G[V]` or a minimum `A–B` separator of `< k` vertices together with its reachable side in
`disjointPathsCost G.n G.m k` steps. -/
theorem disjointPaths_meets {w : ℕ} {p : Program}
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
    Meets w p f ((disjointPathsSpec w).withCost fun x _ =>
      disjointPathsCost x.G.n x.G.m x.k) := by
  refine (disjointPaths_meets_with (Extra := fun _ _ _ _ _ _ => True)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    hp hfill hqnew hbfs hrem hadd hwP hwS).conseq
    (fun _ _ => Assn.le_mul_gc _) (fun x args v => ?_)
  refine iSup_le fun o => iSup_le fun b => iSup_le fun e => iSup_le fun mA =>
    iSup_le fun mB => iSup_le fun mV => iSup_le fun h => iSup_le fun out => ?_
  have hpure :
      (⌜args = [o, b, e, x.G.n, mA, mB, mV, x.k, h] ∧
        v = h + flowSpace x.G.n ∧ out.length ≤ 3 * x.G.n + 3 ∧
        IsDisjointPathsAnswerWith (fun _ _ _ _ _ _ => True) x.G (markSet x.markV)
          (markSet x.markA) (markSet x.markB) x.k out⌝ : Assn) ≤
      ⌜args = [o, b, e, x.G.n, mA, mB, mV, x.k, h] ∧
        v = h + flowSpace x.G.n ∧ out.length ≤ 3 * x.G.n + 3 ∧
        IsDisjointPathsAnswer x.G (markSet x.markV) (markSet x.markA)
          (markSet x.markB) x.k out⌝ := by
    intro c s ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    refine ⟨⟨h1, h2, h3, ?_⟩, h5, h6⟩
    rcases h4 with h | ⟨S, A_side, h1', h2', h3', h4', h5', h6', _, h8'⟩
    · exact Or.inl h
    · exact Or.inr ⟨S, A_side, h1', h2', h3', h4', h5', h6', h8'⟩
  refine (show _ ≤ _ by gcongr).trans
    ((le_iSup_of_le o <| le_iSup_of_le b <| le_iSup_of_le e <| le_iSup_of_le mA <|
      le_iSup_of_le mB <| le_iSup_of_le mV <| le_iSup_of_le h <| le_iSup_of_le out le_rfl).trans
      (Assn.le_mul_gc _))

/-- **Module theorem for `flowMod` (parameterized)**: wires `arrayMod`, `stackMod`, and `flowMod`
once using `get_proc`. -/
theorem flowMod_meets_with
    {Extra : Graph → Set ℕ → Set ℕ → Set ℕ → List ℕ → List ℕ → Prop}
    (hExtra_empty : ∀ {G : Graph} {V A B : Set ℕ},
      G.n = 0 → (∀ v ∈ V, v < G.n) → Extra G V A B [] [])
    (hExtra_bfs : ∀ {G : Graph} {V A B : Set ℕ} {f : FlowState} {Qs vis par parE : List ℕ},
      IsUnitFlow G V A B f → (∀ v ∈ V, v < G.n) →
      FlowBfsInv G V A B f G.n Qs.length Qs vis par parE (G.n + G.n) →
      (cutList G.n V (visPred G.n vis)).length = flowVal G.n A f →
      Extra G V A B (cutList G.n V (visPred G.n vis)) (reachList G.n V (visPred G.n vis)))
    {w : ℕ} {p : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hfl : flowMod.Placed p idx) :
    Meets w p (idx "disjointPaths") ((disjointPathsSpecWith w Extra).withCost fun x _ =>
      disjointPathsCost x.G.n x.G.m x.k) := by
  have hfill := Wram.arrayMod_fill_meets (w := w) harr
  have hqnew := queueNew_meets (w := w) (get_proc hstk "queueNew")
  have henq := enqueue_meets (w := w) (get_proc hstk "enqueue")
  have hdeq := dequeue_meets (w := w) (get_proc hstk "dequeue")
  have hqsz := queueSize_meets (w := w) (get_proc hstk "queueSize")
  have hscan := flowBfsScanOut_meets (w := w) (get_proc hfl "flowBfsScanOut") henq
  have hbfs := flowBfsRound_meets (w := w) (get_proc hfl "flowBfsRound")
    hfill henq hdeq hqsz hscan
  have hrem := flowAugRemove_meets (w := w) (get_proc hfl "flowAugRemove")
  have hadd := flowAugAdd_meets (w := w) (get_proc hfl "flowAugAdd")
  have hwP := flowWritePaths_meets (w := w) (get_proc hfl "flowWritePaths")
    (flowWriteOnePath_meets (w := w) (get_proc hfl "flowWriteOnePath"))
  have hwS := flowWriteSep_meets (w := w) (get_proc hfl "flowWriteSep")
  exact disjointPaths_meets_with hExtra_empty hExtra_bfs
    (get_proc hfl "disjointPaths") hfill hqnew hbfs hrem hadd hwP hwS

/-- **Module theorem for `flowMod`**: in any program placing `arrayMod`, `stackMod`, and `flowMod`,
`idx "disjointPaths"` meets `disjointPathsSpec w`. -/
theorem flowMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (harr : arrayMod.Placed p idx) (hstk : stackMod.Placed p idx)
    (hfl : flowMod.Placed p idx) :
    Meets w p (idx "disjointPaths") ((disjointPathsSpec w).withCost fun x _ =>
      disjointPathsCost x.G.n x.G.m x.k) := by
  have hfill := Wram.arrayMod_fill_meets (w := w) harr
  have hqnew := queueNew_meets (w := w) (get_proc hstk "queueNew")
  have henq := enqueue_meets (w := w) (get_proc hstk "enqueue")
  have hdeq := dequeue_meets (w := w) (get_proc hstk "dequeue")
  have hqsz := queueSize_meets (w := w) (get_proc hstk "queueSize")
  have hscan := flowBfsScanOut_meets (w := w) (get_proc hfl "flowBfsScanOut") henq
  have hbfs := flowBfsRound_meets (w := w) (get_proc hfl "flowBfsRound")
    hfill henq hdeq hqsz hscan
  have hrem := flowAugRemove_meets (w := w) (get_proc hfl "flowAugRemove")
  have hadd := flowAugAdd_meets (w := w) (get_proc hfl "flowAugAdd")
  have hwP := flowWritePaths_meets (w := w) (get_proc hfl "flowWritePaths")
    (flowWriteOnePath_meets (w := w) (get_proc hfl "flowWriteOnePath"))
  have hwS := flowWriteSep_meets (w := w) (get_proc hfl "flowWriteSep")
  exact disjointPaths_meets (get_proc hfl "disjointPaths") hfill hqnew hbfs hrem hadd hwP hwS

end MinorDecomp.Flow

module

public import MinorDecomp.Drivers.GrowMark
public import MinorDecomp.Drivers.GrowSplitDrawing
public import MinorDecomp.Drivers.DecomposeContracts
import WordRAM.Sep.Tactic
import WordRAM.Syntax

/-!
# Finding the children of a Grow node

After Split returns the centre, mark its union with the incoming
boundary, build the local adjacency arrays, and bucket the remaining
components and edges.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

def growNodeIncSpace (J : Graph) : ℕ :=
  J.n + 1 + (J.m + J.m) + (J.m + J.m)

def growNodeSetupTank (J : Graph) : ℕ :=
  J.n + (growNodeIncSpace J + growCompSpace J.n J.m)

/-- Words used by the local component setup, including its buckets. -/
def growNodeSetupSpace (J : Graph) : ℕ :=
  growNodeSetupTank J + bucketSpace J.n J.m J.n

/-- Component bucket arrays starting at the workspace of the component pass. -/
def growBucketArrays (h : ℕ) (J : Graph) (count : ℕ) (L : List ℕ) (N : ℕ → List ℕ) : Assn :=
  let v := h + growCompSpace J.n J.m + (J.n + J.n)
  let f := v + (count + 1 + 1 + J.n) + (J.m + J.m)
  Assn.adj (h + J.n) (h + J.n + J.n + 1) count N *
  Assn.adj v (v + count + 2) (count + 1) (adjOf (vertPairs L J.n count)) *
  Assn.adj f (f + count + 2) (count + 1) (adjOf (edgePairs J L count))

/-- Read the centre of Split and build exactly the child buckets of Lemma 5.2. -/
wram_def growNodeSetup (markP incP bucketsP : ℕ) (j, split, x, b, h) {
  n := mem[j]
  m := mem[j + 1]
  tmp := markP(split, x, b, h)
  o := h + n
  work := incP(j, o)
  count := bucketsP(j + 2, o, o + n + 1, n, m, h, work)
  return count
}

def growNodeSetupSpec (w : ℕ) :
    Spec (Graph × List ℕ × List ℕ × List (ℕ × ℕ) × Option AlmostEmbedding) where
  pre := fun (J, K, X, edges, E) args => ⨆ (j : ℕ) (s : ℕ) (x : ℕ) (h : ℕ),
    let space := growNodeSetupTank J
    ⌜args = [j, s, x, X.length, h] ∧ J.IsValid ∧ 2 < 2 ^ w ∧
      j + J.encode.length < 2 ^ w ∧ s + (splitWords K edges E).length < 2 ^ w ∧
      (∀ v ∈ K, v < J.n) ∧ (∀ v ∈ X, v < J.n) ∧
      h + space + bucketSpace J.n J.m J.n < 2 ^ w⌝ *
    Assn.list j J.encode * Assn.list s (splitWords K edges E) * Assn.list x X *
    Assn.tank h space * Assn.free (h + space) (bucketSpace J.n J.m J.n)
  post := fun (J, K, X, edges, E) args c =>
    ⨆ (j : ℕ) (s : ℕ) (x : ℕ) (h : ℕ) (L : List ℕ) (N : ℕ → List ℕ) (Dead : Assn),
    ⌜args = [j, s, x, X.length, h] ∧
      IsCompOff J (↑(K.toFinset ∪ X.toFinset) : Set ℕ) c L N ∧
      Dead.NoDebt ∧
      Dead * Assn.list h (growCentreMask J.n K X) *
        growBucketArrays (h + J.n + growNodeIncSpace J) J c L N ≤
      Assn.block h (growNodeSetupSpace J)⌝ *
    Assn.list j J.encode * Assn.list s (splitWords K edges E) * Assn.list x X *
    Assn.list h (growCentreMask J.n K X) *
    growBucketArrays (h + J.n + growNodeIncSpace J) J c L N * growDead Dead

/-- The cost bound for the centre mask and component setup. -/
def growNodeSetupCost (J : Graph) (K X : List ℕ) : ℕ :=
  incBuildCost J.n J.m + growBucketsCost J + 40 * (K.length + X.length) + 350

/-- Local preparation uses linear time in the represented graph size and
the centre and boundary lengths. -/
theorem growNodeSetup_meets {w : ℕ} {p : Program} {f markP incP bucketsP : ℕ}
    (hp : p.procs[f]? = some (growNodeSetup markP incP bucketsP))
    (hm : Meets w p markP ((markGrowCentreSpec w).withCost fun t _ =>
      40 * (t.2.1.length + t.2.2.length) + 100))
    (hi : Meets w p incP ((incBuildSpec w).withCost fun t _ => incBuildCost t.1.n t.1.m))
    (hb : Meets w p bucketsP (growBucketsSpec w)) :
    Meets w p f ((growNodeSetupSpec w).withCost fun (J, K, X, _, _) _ =>
      growNodeSetupCost J K X) := by
  unfold growNodeSetupCost
  sep_enter ⟨J, K, X, edges, E⟩ with hJ hw hj hs hK hX hspace
  let I := growNodeIncSpace J
  let B := growCompSpace J.n J.m
  let M := growCentreMask J.n K X
  let suffix := encPairs edges ++ splitDrawingWords E
  have henc : splitWords K edges E = encList K ++ suffix := by
    cases E <;> simp [splitWords, splitDrawingWords, suffix, List.append_assoc]
  have hprel : (encList K).length ≤ (splitWords K edges E).length := by
    rw [henc, List.length_append]
    wr_omega
  have hkfit : s + (encList K).length < 2 ^ w := by wr_omega
  have hmLen : M.length = J.n := growCentreMask_length ..
  have hmask := markSet_growCentreMask hK hX
  have hiDef : I = J.n + 1 + (J.m + J.m) + (J.m + J.m) := rfl
  have hsDef : growNodeSetupTank J = J.n + (I + B) := rfl
  have hfit : h + J.n + I + B + bucketSpace J.n J.m J.n < 2 ^ w := by
    rw [hsDef] at hspace
    wr_omega
  have hj2 : j + 1 + 1 < 2 ^ w := by
    have hjl : 2 ≤ J.encode.length := by simp [Graph.encode, encPairs]
    wr_omega
  sep_apply list_encode_eq j J
  sep_step
  sep_step
  sep_apply (list_encode_eq j J).symm
  sep_apply (congrArg (Assn.tank h) hsDef)
  sep_apply Assn.tank_take h J.n (I + B)
  rw [henc]
  sep_apply Assn.list_append s (encList K) suffix
  sep_step from (J.n, K, X)
  sep_apply (Assn.list_append s (encList K) suffix).symm
  rw [← henc]
  sep_step
  rw [ho]
  sep_step from (J, B)
  have hwk : work = h + J.n + I := by rw [hiDef]; wr_omega
  rw [hwk]
  have hspaceBase : h + growNodeSetupTank J = h + J.n + I + B := by rw [hsDef]; wr_omega
  rw [hspaceBase]
  sep_apply list_encode_eq j J
  sep_apply incAssn_eq (h + J.n) (h + J.n + J.n + 1) (h + J.n + J.n + 1 + (J.m + J.m)) J
  sep_step from (J, M)
  rw [hmask] at *
  sep_apply (list_encode_eq j J).symm
  let cp := h + J.n + I
  let v := cp + growCompSpace J.n J.m + (J.n + J.n)
  let f := v + (count + 1 + 1 + J.n) + (J.m + J.m)
  have hpack : growBucketArrays cp J count L N =
      Assn.adj (cp + J.n) (cp + J.n + J.n + 1) count N *
      Assn.adj v (v + count + 2) (count + 1) (adjOf (vertPairs L J.n count)) *
      Assn.adj f (f + count + 2) (count + 1) (adjOf (edgePairs J L count)) := rfl
  dsimp only [cp, v, f] at hpack
  sep_apply hpack.symm
  sep_apply (incAssn_eq (h + J.n) (h + J.n + J.n + 1) (h + J.n + J.n + 1 + (J.m + J.m)) J).symm
  obtain ⟨DeadNode, hDeadNode_eq⟩ : ∃ DeadNode : Assn,
      DeadNode =
        incAssn (h + J.n) (h + J.n + J.n + 1) (h + J.n + J.n + 1 + (J.m + J.m)) J *
        Assn.list cp L * Dead := ⟨_, rfl⟩
  have hDead_b_nd : Dead.NoDebt := by assumption
  have hDead_b_le : Dead * Assn.list cp L * Assn.adj (cp + J.n) (cp + J.n + J.n + 1) count N *
      Assn.adj v (v + count + 2) (count + 1) (adjOf (vertPairs L J.n count)) *
      Assn.adj f (f + count + 2) (count + 1) (adjOf (edgePairs J L count)) ≤
      Assn.block cp (growCompSpace J.n J.m + bucketSpace J.n J.m J.n) := by assumption
  have hInc_nd : (incAssn (h + J.n) (h + J.n + J.n + 1) (h + J.n + J.n + 1 + (J.m + J.m)) J).NoDebt := by
    rw [incAssn_eq, ← adj_eq]
    exact ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)
  have hDeadNode_nd : DeadNode.NoDebt := by
    rw [hDeadNode_eq]; exact (hInc_nd.mul (Assn.noDebt_list _ _)).mul hDead_b_nd
  have hDeadNode_le : DeadNode * Assn.list h M * growBucketArrays cp J count L N ≤
      Assn.block h (growNodeSetupSpace J) := by
    have hM_blk : Assn.list h M ≤ Assn.block h J.n := Assn.list_le_block hmLen
    have hI_blk : incAssn (h + J.n) (h + J.n + J.n + 1) (h + J.n + J.n + 1 + (J.m + J.m)) J ≤
        Assn.block (h + J.n) I := incAssn_le_block hJ
    have hrearr : DeadNode * Assn.list h M * growBucketArrays cp J count L N =
        Assn.list h M *
        incAssn (h + J.n) (h + J.n + J.n + 1) (h + J.n + J.n + 1 + (J.m + J.m)) J *
        (Dead * Assn.list cp L * Assn.adj (cp + J.n) (cp + J.n + J.n + 1) count N *
          Assn.adj v (v + count + 2) (count + 1) (adjOf (vertPairs L J.n count)) *
          Assn.adj f (f + count + 2) (count + 1) (adjOf (edgePairs J L count))) := by
      rw [hDeadNode_eq]; dsimp only [growBucketArrays, cp, v, f]; ac_rfl
    rw [hrearr]
    calc _ ≤ Assn.block h J.n * Assn.block (h + J.n) I *
              Assn.block cp (growCompSpace J.n J.m + bucketSpace J.n J.m J.n) := by gcongr
      _ = Assn.block h (growNodeSetupSpace J) := by
          rw [block_merge_eq rfl, block_merge_eq (by dsimp only [cp]; wr_omega)]
          exact congrArg (Assn.block h) (by unfold growNodeSetupSpace growNodeSetupTank; wr_omega)
  sep_apply (show incAssn (h + J.n) (h + J.n + J.n + 1) (h + J.n + J.n + 1 + (J.m + J.m)) J *
      Assn.list cp L * growDead Dead = growDead DeadNode from hDeadNode_eq.symm)
  sep_run

end MinorDecomp

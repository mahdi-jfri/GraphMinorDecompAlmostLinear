module

public import MinorDecomp.Drivers.GrowTraversal
public import MinorDecomp.Drivers.GrowNodeSetup
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-- Locate the three bucket arrays and visit each child. -/
wram_def traverseGrowAt (traverseP : ℕ) (n, m, cp, e, ids, count, table, h, context) {
  no := cp + n
  ns := no + n + 1
  bottom := cp + (n + (n + 1) + (m + m) + n + n + 1)
  vo := bottom + (n + n)
  eo := vo + (count + 1 + 1 + n) + (m + m)
  result := traverseP(no, ns, vo, vo + count + 2, eo, eo + count + 2,
    ids, e, count, table, h, context)
  return result
}

def traverseGrowAtSpec (w capacity : ℕ) (ready : ℕ → GrowChildInput → Prop)
    (cursor : ℕ → ℕ → ℕ → Assn) : Spec GrowTraversalInput where
  pre := fun (J, P, L, N, count, lid, labels) args =>
    ⨆ (cp : ℕ) (e : ℕ) (ids : ℕ) (a : ℕ) (h : ℕ) (context : ℕ),
    ⌜args = [J.n, J.m, cp, e, ids, count, a, h, context] ∧
      cp + growCompSpace J.n J.m + bucketSpace J.n J.m J.n < 2 ^ w ∧
      J.IsSimple ∧ Wram.IsCompOff J (P : Set ℕ) count L N ∧ lid.length = J.n ∧
      2 < 2 ^ w ∧ J.n ≤ labels.length ∧ a + labels.length < 2 ^ w ∧ h + capacity < 2 ^ w ∧
      (∀ c < count, growChildInputWords (N c).length (pieceVerts L J.n count c).length
        (pieceEdgeIds J L count c).length ≤ capacity) ∧
      (∀ c < count, ready c (bucketPieceGraph J L N count c,
        (N c ++ pieceVerts L J.n count c).map (fun v => labels.getD v 0),
        (N c).length, (pieceVerts L J.n count c).length))⌝ *
    growBucketArrays cp J count L N * Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.list a labels * Assn.free h capacity * cursor 0 h context
  post := fun (J, _, L, N, count, _, labels) args ret =>
    ⨆ (cp : ℕ) (e : ℕ) (ids : ℕ) (a : ℕ) (h : ℕ) (context : ℕ) (lid : List ℕ),
    ⌜args = [J.n, J.m, cp, e, ids, count, a, h, context] ∧ ret < 2 ^ w ∧ lid.length = J.n⌝ *
    growBucketArrays cp J count L N * Assn.list ids lid * Assn.list e (edgeCells J.edges) *
    Assn.list a labels * Assn.free h capacity * cursor count h ret

/-- Locating the arrays adds constant cost to the child traversal. -/
theorem traverseGrowAt_meets {w capacity : ℕ} {p : Program} {f traverseP : ℕ}
    {ready : ℕ → GrowChildInput → Prop} {cursor : ℕ → ℕ → ℕ → Assn}
    {cost : GrowChildInput → ℕ}
    (hp : p.procs[f]? = some (traverseGrowAt traverseP))
    (ht : Meets w p traverseP ((traverseGrowChildrenSpec w capacity ready cursor).withCost
      fun ⟨J, _, L, N, count, _, labels⟩ _ =>
        ((List.range count).map fun c => growVisitCost cost J L N count c labels).sum +
          30 * count + 40)) :
    Meets w p f ((traverseGrowAtSpec w capacity ready cursor).withCost
      fun ⟨J, _, L, N, count, _, labels⟩ _ =>
        ((List.range count).map fun c => growVisitCost cost J L N count c labels).sum +
          30 * count + 160) := by
  sep_enter ⟨J, P, L, N, count, lid, labels⟩ with hspace hJ hcomp hlid hw hlabels ha hcapacity hcap hready
  have hcount : count ≤ J.n := hcomp.2.1
  have hbound :
      cp + growCompSpace J.n J.m + (J.n + J.n) + (count + 1 + 1 + J.n) +
        (J.m + J.m) + count + 2 < 2 ^ w := by
    unfold bucketSpace at hspace
    wr_omega
  have hpack : growBucketArrays cp J count L N =
      Assn.adj (cp + J.n) (cp + J.n + J.n + 1) count N *
      Assn.adj (cp + growCompSpace J.n J.m + (J.n + J.n))
        (cp + growCompSpace J.n J.m + (J.n + J.n) + count + 2)
        (count + 1) (adjOf (vertPairs L J.n count)) *
      Assn.adj (cp + growCompSpace J.n J.m + (J.n + J.n) + (count + 1 + 1 + J.n) + (J.m + J.m))
        (cp + growCompSpace J.n J.m + (J.n + J.n) + (count + 1 + 1 + J.n) +
          (J.m + J.m) + count + 2)
        (count + 1) (adjOf (edgePairs J L count)) := rfl
  sep_apply hpack
  have hboundRaw := hbound
  unfold growCompSpace at hboundRaw
  sep_step
  sep_step
  sep_step
  change bottom = cp + growCompSpace J.n J.m at hbottom
  subst ns
  subst no
  subst bottom
  sep_step
  rw [hvo]
  sep_step
  rw [heo]
  sep_step from (J, P, L, N, count, lid, labels)
  sep_apply hpack.symm
  sep_run

/-- Capacity of the child input buffer for a graph of order `n` and size `m` in edges. -/
def growChildBufferCapacity (n m : ℕ) : ℕ := 3 * (n + m) + 2

/-- Every child is a subgraph after relabeling, so one buffer of this
capacity suffices even when the sum of the child boundary sizes is larger. -/
theorem growChildInputWords_le_capacity {J : Graph} {P : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count c : ℕ} (h : Wram.IsCompOff J (P : Set ℕ) count L N)
    (hc : c < count) :
    growChildInputWords (N c).length (pieceVerts L J.n count c).length
      (pieceEdgeIds J L count c).length ≤ growChildBufferCapacity J.n J.m := by
  let V := pieceVerts L J.n count c
  have hN := h.2.2.2.2.2.2.2 c hc
  have hV (u : ℕ) (hu : u ∈ V) : u < J.n ∧ u ∉ P := by
    obtain ⟨hun, hlu⟩ := (mem_pieceVerts_iff L J.n count hc).mp hu
    refine ⟨hun, fun huP => ?_⟩
    have hl := h.2.2.1 u hun huP
    have hcount := h.2.1
    wr_omega
  have hn : (N c ++ V).Nodup :=
    List.nodup_append.mpr ⟨hN.1, pieceVerts_nodup L J.n count hc, by
      intro u hu v hv huv
      subst v
      exact (hV u hv).2 ((hN.2 u).mp hu).2.1⟩
  have hsub : (N c ++ V).toFinset ⊆ Finset.range J.n := by
    intro u hu
    have hum := List.mem_toFinset.mp hu
    exact Finset.mem_range.mpr
      ((List.mem_append.mp hum).elim (fun hu => ((hN.2 u).mp hu).1) (fun hu => (hV u hu).1))
  have hverts : (N c).length + V.length ≤ J.n := by
    have hcard := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hn, List.length_append, Finset.card_range] at hcard
  have he : (pieceEdgeIds J L count c).length ≤ J.m := by
    rw [pieceEdgeIds_eq_filter J L count hc]
    exact (List.length_filter_le ..).trans (List.length_range.le)
  unfold growChildInputWords growChildBufferCapacity
  change 2 + ((pieceEdgeIds J L count c).length + (pieceEdgeIds J L count c).length) +
    ((N c).length + V.length) + (N c).length + ((N c).length + V.length) ≤ _
  wr_omega

/-- Set up the child context and advance the shared free-space cursor. -/
wram_def openGrowFrame (h, n, m, cfg, state, parent) {
  context := h + n + (3 * (n + m) + 2)
  mem[context] := cfg
  mem[context + 1] := state
  mem[context + 2] := parent
  mem[state] := context + 3
  return context
}

def openGrowFrameSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (n, m, r) args => ⨆ (h : ℕ) (cfg : ℕ) (state : ℕ) (parent : ℕ) (old : ℕ),
    let cap := growChildBufferCapacity n m
    ⌜args = [h, n, m, cfg, state, parent] ∧ h + n + cap + 3 < 2 ^ w ∧
      cfg < 2 ^ w ∧ state < 2 ^ w ∧ parent < 2 ^ w⌝ *
    (state ↦ old) * Assn.free h (n + (cap + (3 + r)))
  post := fun (n, m, r) args ret => ⨆ (h : ℕ) (cfg : ℕ) (state : ℕ) (parent : ℕ),
    let cap := growChildBufferCapacity n m
    let context := h + n + cap
    ⌜args = [h, n, m, cfg, state, parent] ∧ ret = context⌝ *
    (state ↦ (context + 3)) * Assn.list h (List.replicate n 0) *
    Assn.free (h + n) cap * Assn.list context [cfg, state, parent] *
    Assn.free (context + 3) r

/-- Opening a frame writes its three words in constant time. -/
theorem openGrowFrame_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some openGrowFrame) :
    Meets w p f ((openGrowFrameSpec w).withCost fun _ _ => 70) := by
  sep_enter ⟨n, m, r⟩ with hfit hcfg hstate hparent
  let cap := growChildBufferCapacity n m
  let c := h + n + cap
  have hcap : cap = 3 * (n + m) + 2 := rfl
  have hlim : c + 3 < 2 ^ w := hfit
  have hsz : h + n + (3 * (n + m) + 2) + 3 < 2 ^ w := by
    simpa only [c, hcap] using hlim
  sep_apply Assn.free_add h n (cap + (3 + r))
  sep_apply Assn.free_add' (h + n) cap (3 + r)
  sep_apply Assn.free_add' c 3 r
  sep_apply (show Assn.free c 3 = (c ↦ 0) * (c + 1 ↦ 0) * (c + 2 ↦ 0) by
    simp [Assn.free_succ, mul_assoc])
  sep_step
  have hcontext' : context = c := hcontext
  rw [hcontext']
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.list c [cfg, state, parent] =
      (c ↦ cfg) * (c + 1 ↦ state) * (c + 2 ↦ parent) by
        simp [Assn.list_cons, mul_assoc]).symm
  sep_run

/-- Locate the traversal inputs after emitting the current Grow node. -/
wram_def growScan (traverseP : ℕ) (j, labels, h, count, context) {
  n := mem[j]
  m := mem[j + 1]
  mask := mem[h + 1]
  cp := mask + n + (n + 1 + (m + m) + (m + m))
  input := context - (3 * (n + m) + 2)
  ids := input - n
  result := traverseP(n, m, cp, j + 1 + 1, ids, count, labels, input, context)
  return result
}

def growScanSpec (w capacity mask : ℕ) (ready : ℕ → GrowChildInput → Prop)
    (cursor : ℕ → ℕ → ℕ → Assn) : Spec GrowTraversalInput where
  pre := fun (J, P, L, N, count, lid, labels) args =>
    ⨆ (j : ℕ) (a : ℕ) (h : ℕ) (context : ℕ),
    let cp := mask + J.n + growNodeIncSpace J
    let input := context - capacity
    let ids := input - J.n
    ⌜args = [j, a, h, count, context] ∧ capacity = growChildBufferCapacity J.n J.m ∧
      j + J.encode.length < 2 ^ w ∧ J.n + capacity ≤ context ∧
      cp + growCompSpace J.n J.m + bucketSpace J.n J.m J.n < 2 ^ w ∧
      J.IsSimple ∧ IsCompOff J (P : Set ℕ) count L N ∧ lid.length = J.n ∧
      2 < 2 ^ w ∧ J.n ≤ labels.length ∧ a + labels.length < 2 ^ w ∧
      (∀ c < count, ready c (bucketPieceGraph J L N count c,
        (N c ++ pieceVerts L J.n count c).map (fun v => labels.getD v 0),
        (N c).length, (pieceVerts L J.n count c).length))⌝ *
    Assn.list j J.encode * (h + 1 ↦ mask) * growBucketArrays cp J count L N *
    Assn.list ids lid * Assn.list a labels * Assn.free input capacity * cursor 0 input context
  post := fun (J, _, L, N, count, _, labels) args ret =>
    ⨆ (j : ℕ) (a : ℕ) (h : ℕ) (context : ℕ) (lid : List ℕ),
    let cp := mask + J.n + growNodeIncSpace J
    let input := context - capacity
    let ids := input - J.n
    ⌜args = [j, a, h, count, context] ∧ ret < 2 ^ w ∧ lid.length = J.n⌝ *
    Assn.list j J.encode * (h + 1 ↦ mask) * growBucketArrays cp J count L N *
    Assn.list ids lid * Assn.list a labels * Assn.free input capacity * cursor count input ret

/-- Recovering the input pointers adds only constant cost to the traversal. -/
theorem growScan_meets {w capacity mask : ℕ} {p : Program} {f traverseP : ℕ}
    {ready : ℕ → GrowChildInput → Prop} {cursor : ℕ → ℕ → ℕ → Assn}
    {cost : GrowChildInput → ℕ}
    (hp : p.procs[f]? = some (growScan traverseP))
    (ht : Meets w p traverseP ((traverseGrowAtSpec w capacity ready cursor).withCost
      fun ⟨J, _, L, N, count, _, labels⟩ _ =>
        ((List.range count).map fun c => growVisitCost cost J L N count c labels).sum +
          30 * count + 160)) :
    Meets w p f ((growScanSpec w capacity mask ready cursor).withCost
      fun ⟨J, _, L, N, count, _, labels⟩ _ =>
        ((List.range count).map fun c => growVisitCost cost J L N count c labels).sum +
          30 * count + 260) := by
  sep_enter ⟨J, P, L, N, count, lid, labels⟩ with hcap hj hctx hspace hJ hcomp hlid hw
    hlabels ha hready
  let cp := mask + J.n + growNodeIncSpace J
  have hcompSpace : cp + growCompSpace J.n J.m + bucketSpace J.n J.m J.n < 2 ^ w := hspace
  have hraw := hcompSpace
  dsimp only [cp, growNodeIncSpace] at hraw
  have hcaps := hctx
  rw [hcap] at hcaps
  unfold growChildBufferCapacity at hcaps
  have hneed (c : ℕ) (hc : c < count) :
      growChildInputWords (N c).length (pieceVerts L J.n count c).length
        (pieceEdgeIds J L count c).length ≤ capacity :=
    hcap.symm ▸ growChildInputWords_le_capacity hcomp hc
  have hj2 : j + 1 + 1 < 2 ^ w := by
    have hlen : 2 ≤ J.encode.length := by simp [Graph.encode, encPairs]
    wr_omega
  have hw3 : 3 < 2 ^ w := by
    unfold bucketSpace at hcompSpace
    wr_omega
  sep_apply list_encode_eq j J
  sep_step
  sep_step
  sep_step
  sep_step
  have hcpEq : cp_1 = cp := hcp_1
  rw [hcpEq]
  sep_step
  have hpInput : input = context - capacity := by
    rw [hcap]
    exact hinput
  rw [hpInput]
  sep_step
  rw [hids]
  sep_step from (J, P, L, N, count, lid, labels)
  sep_apply (list_encode_eq j J).symm
  sep_run

end MinorDecomp

module

public import MinorDecomp.Lean.TangleUnbrAlgoLoopInv
public import MinorDecomp.Lean.TangleUnbrAlgoSeedDefs
public import MinorDecomp.Lean.TangleUnbrAlgoStoredQueue
public import MinorDecomp.Lean.TangleUnbrAlgoSplitStepDefs
public import MinorDecomp.Lean.TangleUnbrAlgoChild
public import MinorDecomp.Lean.TangleUnbrAlgoContractLocal
public import MinorDecomp.Lean.TangleUnbrAlgoMapEdges
public import MinorDecomp.Lean.TangleUnbrAlgoEnqueueEdges
public import MinorDecomp.Lean.TangleUnbrAlgoCopyBudget
public import MinorDecomp.Lean.LocalChip
import MinorDecomp.Wram.FastArithHook

/-!
# Definitions and heap invariants for one chipping step of Korhonen's Lemma 11.4

This file defines:
1. The per-seed-call workspace stride (`connChipSeedSlotWidth`, `connChipSeedOutLen`,
   `connChipSeedWorkW`, `connChipSeedWorkLen`, `connChipSeedStride`), all bounded by `s^{O(k + r)}`,
   together with the tank-splitting helper `connChipSeed_tank_split`.
2. The per-torso local store entry (`ConnChipLocalEntry`, `ConnChipLocalEntry.Ok`) and the
   registry heap assertion `connChipRegistryAssn` owning all active internal torsos' local
   hypergraph stores and forward-label arrays.
3. The three clean sub-procedures that compose one chipping iteration:
   - `connChipSeedWrap`: slices one stride of `seedTank`, writes the seed edge, and calls
     `connChipSeed`.
   - `connChipDoSplit`: maps the discovered chip to arena edges, copies the child local store,
     contracts the parent local store, splits the stored SBD and updates all label tables, and
     enqueues the new parent boundary edge plus all child torso edges.
   - `connChipLoopStep`: performs one iteration of the chipping loop of Lemma 11.4.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-! ## Seed-search scratch workspace geometry (`s^{O(k + r)}` per call) -/

/-- Uniform per-buffer slot width for the ten fixed-size buffers of `connChipSeed`. -/
def connChipSeedSlotWidth (s kB r : ℕ) : ℕ :=
  (r + 1) * (2 * (3 * (s + 1) ^ r) + 1) + kB + 4

/-- Enumeration output buffer length for `connChipSeed`, covering `lcBound * (T + 1)`. -/
def connChipSeedOutLen (s kB r : ℕ) : ℕ :=
  2 * (s + 2) ^ (kB + 2) * (3 * (s + 1) ^ r + 1)

/-- Candidate-scan work width `W` for `connChipSeed`. -/
def connChipSeedWorkW (s kB r : ℕ) : ℕ :=
  connChipWorkWidth s (kB + 1) r (3 * (s + 1) ^ r) (chipTreeMaxNodes s (kB + 1))

/-- Candidate-scan tank length for `connChipSeed`. -/
def connChipSeedWorkLen (s kB r : ℕ) : ℕ :=
  24 * connChipSeedWorkW s kB r * chipTreeMaxNodes (s + 1) (kB + 1)

/-- Total tank words consumed by one call to `connChipSeed`. -/
def connChipSeedStride (s kB r : ℕ) : ℕ :=
  10 * connChipSeedSlotWidth s kB r + connChipSeedOutLen s kB r + connChipSeedWorkLen s kB r

/-- Helper: split a tank of length `a + b` into two adjacent tanks. -/
lemma tank_split_add (p a b : ℕ) :
    Assn.tank p (a + b) = Assn.tank p a * Assn.tank (p + a) b :=
  (ls_tank_merge p a b).symm

/-- Helper: split a tank of length `slotW` into a zeroed list of length `len` and `gc` tail. -/
lemma tank_to_list_gc (p len slotW : ℕ) (hle : len ≤ slotW) :
    Assn.tank p slotW ≤ Assn.list p (List.replicate len 0) * Assn.gc := by
  have h1 : slotW = len + (slotW - len) := by wr_omega
  rw [h1]
  calc Assn.tank p (len + (slotW - len))
      ≤ Assn.list p (List.replicate len 0) * Assn.tank (p + len) (slotW - len) * Assn.gc :=
        Assn.tank_take p len (slotW - len)
    _ ≤ Assn.list p (List.replicate len 0) * Assn.gc * Assn.gc :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_tank _ _).le_gc) le_rfl
    _ = Assn.list p (List.replicate len 0) * Assn.gc := by rw [mul_assoc, Assn.gc_mul_gc]

/-- Helper: a tank of length `slotW ≥ 2` entails two zeroed cells plus `gc`. -/
lemma tank_two_le_gc (p slotW : ℕ) (hle : 2 ≤ slotW) :
    Assn.tank p slotW ≤ (p ↦ 0) * (p + 1 ↦ 0) * Assn.gc := by
  have h := tank_to_list_gc p 2 slotW hle
  simpa only [List.replicate_succ, List.replicate_zero, Assn.list, mul_one, mul_assoc] using h

/-- Helper: a tank of length `slotW ≥ 1` entails one zeroed cell plus `gc`. -/
lemma tank_one_le_gc (p slotW : ℕ) (hle : 1 ≤ slotW) :
    Assn.tank p slotW ≤ (p ↦ 0) * Assn.gc := by
  have h := tank_to_list_gc p 1 slotW hle
  simpa only [List.replicate_succ, List.replicate_zero, Assn.list, mul_one] using h

/-! ## Per-torso local store registry invariant -/

/-- One active internal torso's local hypergraph store, forward label array, vertex map,
and contraction budget counters (`allocated`, `done`). -/
structure ConnChipLocalEntry where
  L : HGLayout
  S : HGState
  fwdP : ℕ
  F : List ℕ
  vm : ℕ → ℕ
  allocated : ℕ
  done : ℕ

/-- Complete address bounds for an `HGLayout`/`HGState` pair (covering both `LcAddrs` and
`hgContractInPlaceSpec` / `connChipChildSpec`). -/
def HGLayout.FullAddrs (w : ℕ) (L : HGLayout) (S : HGState) : Prop :=
  L.descP + 13 < 2 ^ w ∧ L.hdrP + 4 < 2 ^ w ∧
  L.vDegP + S.capV < 2 ^ w ∧ L.vIncHeadP + S.capV < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
  L.eActiveP + S.capE < 2 ^ w ∧ L.eSizeP + S.capE < 2 ^ w ∧ L.eIncHeadP + S.capE < 2 ^ w ∧
  L.incVP + S.capI < 2 ^ w ∧ L.incEP + S.capI < 2 ^ w ∧
  L.viPrevP + S.capI < 2 ^ w ∧ L.viNextP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w

lemma HGLayout.FullAddrs.toLcAddrs {w : ℕ} {L : HGLayout} {S : HGState} (h : L.FullAddrs w S) :
    LcAddrs w L S :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩

lemma mkHGLayout_fullAddrs {h capV capE capI w : ℕ} {S : HGState}
    (hV : S.capV = capV) (hE : S.capE = capE) (hI : S.capI = capI)
    (hw : h + hgSpace capV capE capI < 2 ^ w) :
    (mkHGLayout h capV capE capI).FullAddrs w S := by
  unfold HGLayout.FullAddrs mkHGLayout hgSpace at *
  dsimp only
  wr_omega

/-- Semantic and memory invariant for one active internal torso `u` in `St`. -/
structure ConnChipLocalEntry.Ok (St : SBDState) (w s k r m : ℕ)
    (descTable fwdTable reverse : List ℕ) (u : ℕ) (E : ConnChipLocalEntry) : Prop where
  hDescTab : descTable.getD u 0 = E.L.descP
  hFwdTab : fwdTable.getD u 0 = E.fwdP
  hV : E.S.Valid
  hUnbr : E.S.toHGraph.IsUnbreakable s k
  hRank : E.S.toHGraph.rank ≤ r
  hAlloc_le : E.allocated ≤ m + 1
  hCapE : E.S.capE = 2 * E.allocated
  hCapI : E.S.capI = 1 + 2 * r * E.allocated
  hEdgeNext : E.S.edgeNext = E.allocated + E.done
  hIncNext : E.S.incNext ≤ 1 + r * E.allocated + r * E.done
  hBudget : E.S.numEdges + E.done ≤ E.allocated
  hF_len : E.F.length = E.S.capE
  hEdges : E.S.toHGraph.edges.image (fun e => E.F.getD e 0) = St.torsoEdgeSet u
  hEdgeInj : Set.InjOn (fun e => E.F.getD e 0) E.S.toHGraph.edges
  hVM : Set.InjOn E.vm E.S.toHGraph.verts
  hInc : ∀ e ∈ E.S.toHGraph.edges,
    (E.S.toHGraph.inc e).image E.vm =
      (St.hg.toHGraph.inc (E.F.getD e 0)).image (fun v => St.vGlob.getD v 0)
  hRev : ∀ e ∈ E.S.toHGraph.edges, reverse.getD (E.F.getD e 0) 0 = e
  hAddrs : E.L.FullAddrs w E.S
  hFwdAddr : E.fwdP + E.F.length < 2 ^ w
  hFitNum : E.S.numEdges + 1 < 2 ^ w
  hFitInc : E.S.totalInc + r + 1 < 2 ^ w
  hFitDeg : ∀ v < E.S.capV, E.S.vDeg.getD v 0 + 2 < 2 ^ w

/-- Heap assertion owning the local hypergraph store and forward-label array of every active
internal node `u < n` of `St`. -/
def connChipRegistryAssn (St : SBDState) (locals : ℕ → ConnChipLocalEntry) : ℕ → Assn
  | 0 => 1
  | n + 1 =>
    connChipRegistryAssn St locals n *
      if St.nActive.getD n 0 = 1 ∧ St.nIsLeaf.getD n 0 = 0 then
        hgAssn (locals n).L (locals n).S * Assn.list (locals n).fwdP (locals n).F
      else 1

lemma connChipRegistryAssn_congr {St St' : SBDState} {loc loc' : ℕ → ConnChipLocalEntry} :
    ∀ n : ℕ,
      (∀ u < n, (St.nActive.getD u 0 = 1 ∧ St.nIsLeaf.getD u 0 = 0) ↔
                (St'.nActive.getD u 0 = 1 ∧ St'.nIsLeaf.getD u 0 = 0)) →
      (∀ u < n, St.nActive.getD u 0 = 1 → St.nIsLeaf.getD u 0 = 0 → loc u = loc' u) →
      connChipRegistryAssn St loc n = connChipRegistryAssn St' loc' n := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro hiff heq
    unfold connChipRegistryAssn
    rw [ih (fun u hu => hiff u (by wr_omega)) (fun u hu ha hl => heq u (by wr_omega) ha hl)]
    congr 1
    by_cases h : St.nActive.getD n 0 = 1 ∧ St.nIsLeaf.getD n 0 = 0
    · have h' : St'.nActive.getD n 0 = 1 ∧ St'.nIsLeaf.getD n 0 = 0 := (hiff n (by wr_omega)).mp h
      rw [ite_eq_left h, ite_eq_left h', heq n (by wr_omega) h.1 h.2]
    · have h' : ¬ (St'.nActive.getD n 0 = 1 ∧ St'.nIsLeaf.getD n 0 = 0) :=
        fun hh => h ((hiff n (by wr_omega)).mpr hh)
      rw [ite_eq_right h, ite_eq_right h']

/-- Frame out one active internal node `t < n` from `connChipRegistryAssn`, leaving a context
assertion `ctx` that accepts any updated entry `E'` for `t` (while leaving all `u ≠ t` intact). -/
lemma connChipRegistryAssn_extract (St : SBDState) (locals : ℕ → ConnChipLocalEntry) :
    ∀ (n t : ℕ), t < n → St.nActive.getD t 0 = 1 → St.nIsLeaf.getD t 0 = 0 →
      ∃ ctx : Assn,
        connChipRegistryAssn St locals n =
          ctx * (hgAssn (locals t).L (locals t).S * Assn.list (locals t).fwdP (locals t).F) ∧
        ∀ E' : ConnChipLocalEntry,
          connChipRegistryAssn St (Function.update locals t E') n =
            ctx * (hgAssn E'.L E'.S * Assn.list E'.fwdP E'.F) := by
  intro n
  induction n with
  | zero => intro t ht; wr_omega
  | succ n ih =>
    intro t ht ha hl
    by_cases htn : t = n
    · subst htn
      refine ⟨connChipRegistryAssn St locals t, ?_, fun E' => ?_⟩
      · rw [connChipRegistryAssn, ite_eq_left ⟨ha, hl⟩]
      · rw [connChipRegistryAssn, ite_eq_left ⟨ha, hl⟩, Function.update_self]
        congr 1
        exact connChipRegistryAssn_congr (St' := St) (loc' := locals) t (fun _ _ => Iff.rfl)
          (fun u hu _ _ => Function.update_of_ne (show u ≠ t by wr_omega) _ _)
    · have hlt : t < n := by wr_omega
      obtain ⟨ctx, hEq, hUpd⟩ := ih t hlt ha hl
      wr_set tail := if St.nActive.getD n 0 = 1 ∧ St.nIsLeaf.getD n 0 = 0 then
          hgAssn (locals n).L (locals n).S * Assn.list (locals n).fwdP (locals n).F
        else 1
      refine ⟨ctx * tail, ?_, fun E' => ?_⟩
      · rw [connChipRegistryAssn, hEq]; dsimp only [tail]; ac_rfl
      · rw [connChipRegistryAssn, hUpd E', Function.update_of_ne (Ne.symm htn)]
        dsimp only [tail]; ac_rfl

/-- Append a newly created active internal child `tC = n` to `connChipRegistryAssn`. -/
lemma connChipRegistryAssn_append_child {St St' : SBDState} {locals : ℕ → ConnChipLocalEntry}
    {E_child : ConnChipLocalEntry} {n : ℕ}
    (hOther : ∀ u < n, (St.nActive.getD u 0 = 1 ∧ St.nIsLeaf.getD u 0 = 0) ↔
                       (St'.nActive.getD u 0 = 1 ∧ St'.nIsLeaf.getD u 0 = 0))
    (hActC : St'.nActive.getD n 0 = 1) (hLeafC : St'.nIsLeaf.getD n 0 = 0) :
    connChipRegistryAssn St locals n *
        (hgAssn E_child.L E_child.S * Assn.list E_child.fwdP E_child.F) =
      connChipRegistryAssn St' (Function.update locals n E_child) (n + 1) := by
  rw [connChipRegistryAssn, ite_eq_left ⟨hActC, hLeafC⟩, Function.update_self]
  congr 1
  exact connChipRegistryAssn_congr n hOther
    (fun u hu _ _ => (Function.update_of_ne (show u ≠ n by wr_omega) _ _).symm)

/-! ## Sub-procedures for one chipping iteration -/

/-- Wrapper reading the five SBD array pointers and two counters from `sbdDescP`, then invoking
`connChipFrontCurrent` (`O(1)` time). -/
wram_def connChipFrontWrap (frontCurP : ℕ) (sbdDescP, nodeQ, edgeQ, outPairP) {
  hdrP := mem[sbdDescP]
  hgDescP := mem[sbdDescP + 1]
  hgHdrP := mem[hgDescP]
  nodeNext := mem[hdrP]
  edgeNext := mem[hgHdrP]
  na := mem[sbdDescP + 2]
  nl := mem[sbdDescP + 3]
  ea := mem[hgDescP + 4]
  inv := mem[sbdDescP + 21]
  owner := mem[sbdDescP + 12]
  res := frontCurP(nodeQ, edgeQ, outPairP, nodeNext, edgeNext, na, nl, ea, inv, owner)
  return res
}

/-- Wrapper slicing one stride of `seedTank` starting at `base`, writing `seed` into `iP`, reading
`total = S.numEdges` from `descP`, and calling `connChipSeed`. -/
wram_def connChipSeedWrap (seedP : ℕ)
    (descP, seed, base, slotW, outLen, W, s, kB, r, emP, emAP, cntP, out) {
  hdr := mem[descP]
  total := mem[hdr + 2]
  iP := base
  xP := base + slotW
  vOutP := xP + slotW
  bdOutP := vOutP + slotW
  hdrP := bdOutP + slotW
  cP := hdrP + slotW
  mP := cP + slotW
  qP := mP + slotW
  posP := qP + slotW
  pairOut := posP + slotW
  outP := pairOut + slotW
  work := outP + outLen
  mem[iP] := seed
  ans := seedP(descP, iP, 1, xP, 0, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP,
    outP, posP, s, kB, r, 3, work, W, emAP, out, pairOut, total)
  return ans
}

/-- Copy `n` words from `src` to `dst` without requiring `src + n < 2 ^ w` (only `src + n ≤ 2 ^ w`,
which holds automatically from `Assn.list src A`). -/
wram_def connChipCopyList (src, dst, n) {
  i := 0
  while i < n {
    v := mem[src + i]
    mem[dst + i] := v
    i := i + 1
  }
  return 0
}

/-- Perform a chipping split for discovered local chip `(cPtr, cLen)` in torso `t`:
copy `cPtr[0..cLen)` into `mapOutP`, map to arena edges, copy the child local store, contract the
parent local store, split the stored SBD and update label tables, record the new child entry in
`descTable`/`fwdTable`, advance the bump-allocator cursors in `stateP`, and enqueue `(t, pArena)`
plus all child torso edges. -/
wram_def connChipDoSplit (copyListP capP mapP childP contractP splitP enqP enqEdgesP : ℕ)
    (cfgP, stateP, t, cPtr, cLen) {
  sbdDescP := mem[cfgP]
  nodeQ := mem[cfgP + 1]
  edgeQ := mem[cfgP + 2]
  descTableP := mem[cfgP + 4]
  fwdTableP := mem[cfgP + 5]
  reverseP := mem[cfgP + 6]
  r := mem[cfgP + 17]
  cArBufP := mem[cfgP + 18]
  vOutP := mem[cfgP + 19]
  bdOutP := mem[cfgP + 20]
  gBdOutP := mem[cfgP + 21]
  touchedP := mem[cfgP + 22]
  mapOutP := mem[cfgP + 23]
  scratchHdrP := mem[cfgP + 24]
  descP := mem[descTableP + t]
  fwdP := mem[fwdTableP + t]
  localPtr := mem[stateP + 1]
  fwdPtr := mem[stateP + 2]
  z := copyListP(cPtr, mapOutP, cLen)
  z := mapP(fwdP, mapOutP, cArBufP, cLen)
  dstCapI := capP(r, cLen)
  nextLocalPtr := childP(descP, mapOutP, cLen, vOutP, bdOutP, scratchHdrP, localPtr, dstCapI)
  eNew := contractP(descP, mapOutP, cLen, vOutP, bdOutP, scratchHdrP)
  sbdHdrP := mem[sbdDescP]
  teOld := mem[sbdHdrP + 1]
  hTorsoEP := mem[sbdDescP + 17]
  out2P := scratchHdrP + 2
  outM2P := scratchHdrP + 4
  tC := splitP(sbdDescP, t, cArBufP, cLen, vOutP, bdOutP, gBdOutP, touchedP, mapOutP,
    scratchHdrP, out2P, outM2P, fwdP, fwdPtr, reverseP, eNew)
  mem[descTableP + tC] := localPtr
  mem[fwdTableP + tC] := fwdPtr
  mem[stateP + 1] := nextLocalPtr
  mem[stateP + 2] := fwdPtr + 2 * (cLen + 1)
  pArena := mem[hTorsoEP + teOld + teOld]
  cArena := mem[hTorsoEP + teOld + teOld + 1]
  z := enqP(nodeQ, edgeQ, t, pArena)
  z := enqEdgesP(nodeQ, edgeQ, tC, mapOutP, cLen)
  z := enqP(nodeQ, edgeQ, tC, cArena)
  return 0
}

/-- One iteration of the chipping loop of Korhonen's Lemma 11.4.
Returns `0` when the queue is empty (termination), or `1` after removing one stale pair (`O(1)`),
removing one rejected current pair (`s^{O(k+r)}`), or performing one chipping split (`s^{O(k+r)}`). -/
wram_def connChipLoopStep (sizeP frontWrapP deqP seedWrapP doSplitP : ℕ) (cfgP, stateP) {
  nodeQ := mem[cfgP + 1]
  n := sizeP(nodeQ)
  if n == 0 {
    return 0
  }
  sbdDescP := mem[cfgP]
  edgeQ := mem[cfgP + 2]
  outPairP := mem[cfgP + 3]
  cur := frontWrapP(sbdDescP, nodeQ, edgeQ, outPairP)
  if cur == 0 {
    z := deqP(nodeQ, edgeQ, outPairP)
    return 1
  }
  t := mem[outPairP]
  eAr := mem[outPairP + 1]
  descTableP := mem[cfgP + 4]
  reverseP := mem[cfgP + 6]
  descP := mem[descTableP + t]
  eLoc := mem[reverseP + eAr]
  seedPtr := mem[stateP]
  slotW := mem[cfgP + 11]
  outLen := mem[cfgP + 12]
  W := mem[cfgP + 13]
  stride := mem[cfgP + 14]
  s := mem[cfgP + 15]
  kB := mem[cfgP + 16]
  r := mem[cfgP + 17]
  emP := mem[cfgP + 7]
  emAP := mem[cfgP + 8]
  cntP := mem[cfgP + 9]
  seedOutP := mem[cfgP + 10]
  tag := seedWrapP(descP, eLoc, seedPtr, slotW, outLen, W, s, kB, r, emP, emAP, cntP, seedOutP)
  mem[stateP] := seedPtr + stride
  if tag == 0 {
    z := deqP(nodeQ, edgeQ, outPairP)
    return 1
  }
  cPtr := mem[seedOutP]
  cLen := mem[seedOutP + 1]
  z := doSplitP(cfgP, stateP, t, cPtr, cLen)
  return 1
}

/-! ## Immutable config bundle and mutable loop state for Lemma 11.4 -/

/-- Immutable configuration block for the chipping loop of Lemma 11.4 on one hypergraph `G0`
with `m = |E(G0)|` edges and parameters `(s, kB, r)` (where `k = kB + 1`). -/
structure ConnChipCfg where
  G0 : HGraph ℕ ℕ
  L : SBDLayout
  cfgP : ℕ
  stateP : ℕ
  nodeQ : ℕ
  edgeQ : ℕ
  qCap : ℕ
  outPairP : ℕ
  descTableP : ℕ
  fwdTableP : ℕ
  reverseP : ℕ
  emP : ℕ
  emAP : ℕ
  cntP : ℕ
  seedOutP : ℕ
  s : ℕ
  kB : ℕ
  r : ℕ
  m : ℕ
  cArBufP : ℕ
  vOutP : ℕ
  bdOutP : ℕ
  gBdOutP : ℕ
  touchedP : ℕ
  mapOutP : ℕ
  scratchHdrP : ℕ
  /-- The `capVG` of the star store, which the loop keeps (a ghost value, not in memory). -/
  capVG0 : ℕ

/-- The 25-word immutable config array stored at `C.cfgP`. -/
def ConnChipCfg.cfgList (C : ConnChipCfg) : List ℕ :=
  [C.L.descP, C.nodeQ, C.edgeQ, C.outPairP, C.descTableP, C.fwdTableP, C.reverseP,
   C.emP, C.emAP, C.cntP, C.seedOutP,
   connChipSeedSlotWidth C.s C.kB C.r,
   connChipSeedOutLen C.s C.kB C.r,
   connChipSeedWorkW C.s C.kB C.r,
   connChipSeedStride C.s C.kB C.r,
   C.s, C.kB, C.r,
   C.cArBufP, C.vOutP, C.bdOutP, C.gBdOutP, C.touchedP, C.mapOutP, C.scratchHdrP]

/-- Upper bound `T = 3 * (s + 1)^r` on discovered chip sizes. -/
def ConnChipCfg.T (C : ConnChipCfg) : ℕ := 3 * (C.s + 1) ^ C.r

/-- Upper bound on the tank space needed for one child local store of size `≤ T + 1`. -/
def ConnChipCfg.childMaxSpace (C : ConnChipCfg) : ℕ :=
  50 * (C.r + 1) * (C.T + 1)

/-- Mutable state carried across iterations of the chipping loop of Lemma 11.4. -/
structure ConnChipLoopState where
  S : SBDState
  qHd : ℕ
  Q : List (ℕ × ℕ)
  splitsDone : ℕ
  descTable : List ℕ
  fwdTable : List ℕ
  reverse : List ℕ
  locals : ℕ → ConnChipLocalEntry
  seedPtr : ℕ
  seedRem : ℕ
  localPtr : ℕ
  localRem : ℕ
  fwdPtr : ℕ
  fwdRem : ℕ
  outPair0 : ℕ
  outPair1 : ℕ
  seedOut0 : ℕ
  seedOut1 : ℕ
  cArBuf : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  gBdOut : List ℕ
  touched : List ℕ
  mapOut : List ℕ
  sh0 : ℕ
  sh1 : ℕ
  sh2 : ℕ
  sh3 : ℕ
  sh4 : ℕ
  sh5 : ℕ

/-- Heap ownership assertion for the chipping loop state. -/
def ConnChipCfg.stateAssn (C : ConnChipCfg) (st : ConnChipLoopState) : Assn :=
  Assn.list C.cfgP C.cfgList *
  Assn.list C.stateP [st.seedPtr, st.localPtr, st.fwdPtr] *
  sbdAssn C.L st.S *
  Assn.queue C.nodeQ C.qCap st.qHd (st.Q.map Prod.fst) *
  Assn.queue C.edgeQ C.qCap st.qHd (st.Q.map Prod.snd) *
  (C.outPairP ↦ st.outPair0) * (C.outPairP + 1 ↦ st.outPair1) *
  Assn.list C.descTableP st.descTable *
  Assn.list C.fwdTableP st.fwdTable *
  Assn.list C.reverseP st.reverse *
  connChipRegistryAssn st.S st.locals st.S.nodeNext *
  Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
  Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
  Assn.list C.cntP (List.replicate (C.s + 2) 0) *
  (C.seedOutP ↦ st.seedOut0) * (C.seedOutP + 1 ↦ st.seedOut1) *
  Assn.tank st.seedPtr st.seedRem *
  Assn.tank st.localPtr st.localRem *
  Assn.tank st.fwdPtr st.fwdRem *
  Assn.list C.cArBufP st.cArBuf *
  Assn.list C.vOutP st.vOut *
  Assn.list C.bdOutP st.bdOut *
  Assn.list C.gBdOutP st.gBdOut *
  Assn.list C.touchedP st.touched *
  Assn.list C.mapOutP st.mapOut *
  (C.scratchHdrP ↦ st.sh0) * (C.scratchHdrP + 1 ↦ st.sh1) *
  (C.scratchHdrP + 2 ↦ st.sh2) * (C.scratchHdrP + 3 ↦ st.sh3) *
  (C.scratchHdrP + 4 ↦ st.sh4) * (C.scratchHdrP + 5 ↦ st.sh5)

/-- Static parameter and address conditions on `C : ConnChipCfg`. -/
structure ConnChipCfg.StaticOk (C : ConnChipCfg) (w : ℕ) : Prop where
  hm : 3 ≤ C.m
  hG_edges : C.G0.edges.card = C.m
  hks : C.kB + 1 ≤ C.s
  hkB_le_r : C.kB ≤ C.r
  hqCap : C.m + (C.T + 2) * C.m ≤ C.qCap
  hcfgAddr : C.cfgP + 25 < 2 ^ w
  hstateAddr : C.stateP + 3 < 2 ^ w
  houtPairAddr : C.outPairP + 2 < 2 ^ w
  hseedOutAddr : C.seedOutP + 2 < 2 ^ w
  hscratchHdrAddr : C.scratchHdrP + 6 < 2 ^ w
  hcntAddr : C.cntP + (C.s + 2) < 2 ^ w
  hemAddr : C.emP + 2 * (C.m + 1) < 2 ^ w
  hemAAddr : C.emAP + 2 * (C.m + 1) < 2 ^ w
  hcArAddr : C.cArBufP + C.T < 2 ^ w
  hvOutAddr : C.vOutP + C.T * C.r < 2 ^ w
  hbdOutAddr : C.bdOutP + C.T * C.r < 2 ^ w
  hgBdOutAddr : C.gBdOutP + C.T * C.r < 2 ^ w
  htouchedAddr : C.touchedP + 2 * C.T * C.r < 2 ^ w
  hmapOutAddr : C.mapOutP + C.T < 2 ^ w
  hW_fit : connChipSeedStride C.s C.kB C.r + 2 < 2 ^ w
  hT_fit : 2 * (C.T + 1) + 2 < 2 ^ w
  hTr_fit : 1 + 2 * C.r * (C.T + 1) + 2 < 2 ^ w
  hT_sum_fit : C.T + 2 * (C.T * C.r) + 2 < 2 ^ w
  hSize_fit : (C.r + 1) * (C.m + 1) + C.T * C.r + 2 < 2 ^ w
  h17 : 17 < 2 ^ w

/-- Full loop invariant for `ConnChipLoopState` in Korhonen's Lemma 11.4. -/
structure ConnChipCfg.Inv (C : ConnChipCfg) (w : ℕ) (st : ConnChipLoopState) : Prop where
  hVA : st.S.ValidAdh C.G0
  hDWL : st.S.AllIntSepDWL C.G0 hVA.1 (max C.kB C.r)
  hQ : st.S.ConnChipQueueCovered C.s (C.kB + 1) st.Q
  hSplits_eq : st.S.nodeNext = C.m + 1 + st.splitsDone
  hTe_eq : st.S.teNext = C.m + 1 + st.splitsDone
  hIntCard : hVA.1.toSBD.internals.card = 1 + st.splitsDone
  hSplits_le : st.splitsDone ≤ C.m
  hQUsed : st.qHd + st.Q.length ≤ C.m + (C.T + 2) * st.splitsDone
  hRemCapN : st.S.nodeNext + (C.m - st.splitsDone) ≤ st.S.capN
  hRemCapTE : st.S.teNext + (C.m - st.splitsDone) ≤ st.S.capTE
  hRemCapA : st.S.adhNext + (C.m - st.splitsDone) * (C.T * C.r) ≤ st.S.capA
  hRemCapV : st.S.vNext + (C.m - st.splitsDone) * (2 * C.T * C.r) ≤ st.S.hg.capV
  hRemCapE : st.S.hg.edgeNext + (C.m - st.splitsDone) * (C.T + 2) ≤ st.S.hg.capE
  hRemCapI : st.S.hg.incNext + (C.m - st.splitsDone) * (3 * C.T * C.r) ≤ st.S.hg.capI
  hCapFit : st.S.capN + 2 < 2 ^ w ∧ 2 * (st.S.capTE + 1) < 2 ^ w ∧
    st.S.capA + 2 < 2 ^ w ∧ st.S.hg.capV + 2 < 2 ^ w
  hRemNumE : st.S.hg.numEdges + 2 * (C.m - st.splitsDone) + 4 < 2 ^ w
  hRemTotI : st.S.hg.totalInc + (C.m - st.splitsDone) * (3 * C.T * C.r) + 2 < 2 ^ w
  hRemDeg : ∀ lv < st.S.hg.capV,
    st.S.hg.vDeg.getD lv 0 + (C.m - st.splitsDone) * (C.T + 2) + 4 < 2 ^ w
  hAddrsS : C.L.AddrsOk st.S w
  hDescLen : st.descTable.length = st.S.capN
  hFwdLen : st.fwdTable.length = st.S.capN
  hRevLen : st.reverse.length = st.S.hg.capE
  hDescAddr : C.descTableP + st.S.capN < 2 ^ w
  hFwdTabAddr : C.fwdTableP + st.S.capN < 2 ^ w
  hRevAddr : C.reverseP + st.S.hg.capE < 2 ^ w
  hLocals : ∀ u < st.S.nodeNext, st.S.nActive.getD u 0 = 1 → st.S.nIsLeaf.getD u 0 = 0 →
    (st.locals u).Ok st.S w C.s (C.kB + 1) C.r C.m st.descTable st.fwdTable st.reverse u
  hSeedTank : connChipQueueBudget st.Q.length (C.m - st.splitsDone) C.T *
      connChipSeedStride C.s C.kB C.r ≤ st.seedRem
  hSeedAddr : st.seedPtr + st.seedRem + 2 < 2 ^ w
  hLocalTank : (C.m - st.splitsDone) * C.childMaxSpace ≤ st.localRem
  hLocalAddr : st.localPtr + st.localRem + 2 < 2 ^ w
  hFwdTank : (C.m - st.splitsDone) * (2 * (C.T + 1)) ≤ st.fwdRem
  hFwdAddr : st.fwdPtr + st.fwdRem + 2 < 2 ^ w
  hcArLen : st.cArBuf.length = C.T
  hvOutLen : st.vOut.length = C.T * C.r
  hbdOutLen : st.bdOut.length = C.T * C.r
  hgBdOutLen : st.gBdOut.length = C.T * C.r
  htouchedLen : st.touched.length = 2 * C.T * C.r
  hmapOutLen : st.mapOut.length = C.T
  hCapVG : st.S.capVG = C.capVG0

/-- Loop termination measure: `connChipQueueBudget st.Q.length (C.m - st.splitsDone) C.T`. -/
def ConnChipCfg.budget (C : ConnChipCfg) (st : ConnChipLoopState) : ℕ :=
  connChipQueueBudget st.Q.length (C.m - st.splitsDone) C.T

/-- Every valid superbranch decomposition of `C.G0` has at most `C.m` internal nodes, so
`st.splitsDone < C.m` always holds! -/
lemma ConnChipCfg.Inv.splitsDone_lt {C : ConnChipCfg} {w : ℕ} {st : ConnChipLoopState}
    (hS : C.StaticOk w) (hI : C.Inv w st) :
    st.splitsDone < C.m := by
  have h1 := hI.hVA.1.intCount_le_edges
  have h2 := hI.hIntCard
  have h3 := hS.hG_edges
  wr_omega

end MinorDecomp

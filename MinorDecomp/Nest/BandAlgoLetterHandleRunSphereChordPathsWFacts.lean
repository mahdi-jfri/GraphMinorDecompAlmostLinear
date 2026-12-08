/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPiecesLeafSpecs
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereMainFacts
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereLevelA
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPathsWCutsPos
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordPathsWArcs4
public import MinorDecomp.Nest.BandAlgoLetterHandleRunSphereChordJoin4W
import all MinorDecomp.Nest.BandAlgoLetterHandleCertFront
import all MinorDecomp.Nest.BandAlgoLetterHandleCertLevels
import all MinorDecomp.Nest.BandAlgoLetterHandleRunSphereFacts
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1f: Pure Facts and Budget Bounds for `lhRunSphChordPathsW`

Defines the canonical sub-procedure inputs (`lhRunSphCPW_prepIn`,
`lhRunSphCPW_cutsIn`, `lhRunSphCPW_joinIn`) and proves
`lhRunSphChordPathsWFacts_of`: from `idx.ℓ = .handle`, `Lemma107Pre wallBandStepD idx`, and
`lhRunStripPost idx st`, establishes:

1. Scalar/header extraction (`r` from `P_crop 0`, `8 * n` from `rails_S 0`).
2. Exact agreement of the cycle, 8 radial paths, 8 contacts, 8 cuts, 4 arcs, and 4 joined chord
   paths with `lhRunChordPathWDet idx st 0..3`.
3. Every precondition of the five callees (`lhRunSphPrepRays`, `lhRunSphContacts`,
   `lhRunSphChordPathsWCutsPos`, `lhRunSphChordPathsWArcs4`, `lhRunSphChordJoin4W`).
4. Exact bump-space bound `≤ lhRunSphChordPathsWSpace idx` and exact linear runtime bound
   `≤ lhRunSphChordPathsWCost idx`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

attribute [local irreducible] letterHandleCropDet letterHandleRectDet letterRefineDet
  letterHandleSphereDet

@[expose] public section

/-! ## 1. Canonical Sub-Procedure Input Builders -/

/-- Base `LhRunSphPrepRaysInput` at the extra level `ex = 3 * n + 2` (before setting `cap`). -/
noncomputable def lhRunSphCPW_prepBase (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    LhRunSphPrepRaysInput :=
  let cr := letterHandleCropDet idx; let rc := lhRcD idx st
  ⟨lhRunSphMain_cylPs idx, idx.s, idx.K, idx.r, idx.n, cr.ring.g, 3 * idx.n + 2,
   (rc 0).selAll, (rc 1).selAll, cr.ring.b0, 0⟩

/-- Canonical `LhRunSphPrepRaysInput` at the extra level `ex = 3 * n + 2`, with tight capacity
`lhRunSphPrepRayOff base 8`. -/
noncomputable def lhRunSphCPW_prepIn (idx : Lemma107Idx) (st : LetterHandleStripOut) :
    LhRunSphPrepRaysInput :=
  let base := lhRunSphCPW_prepBase idx st
  { base with cap := lhRunSphPrepRayOff base 8 }

/-- Canonical `LhRunSphChordPathsWCutsPosInput` for Call 3 (`lhRunSphChordPathsWCutsPos`). -/
noncomputable def lhRunSphCPW_cutsIn (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pRayBuf : ℕ) : LhRunSphChordPathsWCutsPosInput :=
  let pIn := lhRunSphCPW_prepIn idx st
  let Ci := lhRunSphPrepRing pIn
  let rads := lhRunSphPrepRads pIn
  let mask := markListMask idx.S.graph.n Ci.verts
  ⟨Ci.verts, idx.S.graph.n, (letterHandleCropDet idx).ring.omMask, rads,
   lhRunSphPrepRadVPtrs pIn pRayBuf,
   (rads.map Path.verts).map fun vs => vs.getD (lastIdxInMask mask vs) 0⟩

/-- Canonical `LhRunSphChordJoin4WInput` for Call 5 (`lhRunSphChordJoin4W`). -/
noncomputable def lhRunSphCPW_joinIn (idx : Lemma107Idx) (st : LetterHandleStripOut)
    (pRayBuf : ℕ) : LhRunSphChordJoin4WInput :=
  let pIn := lhRunSphCPW_prepIn idx st
  let Ci := lhRunSphPrepRing pIn
  let rads := lhRunSphPrepRads pIn
  let mask := markListMask idx.S.graph.n Ci.verts
  let ax := (rads.map Path.verts).map (lastIdxInMask mask)
  let conts := (rads.map Path.verts).map fun vs => vs.getD (lastIdxInMask mask vs) 0
  let fs := rads.map fun P => bandCutDet P (letterHandleCropDet idx).ring.omMask
  let ar := lhRunSphFourArcsOut Ci conts
  let preUsed := 121 + idx.S.graph.n + lhRunSphPrepRayOff pIn 8 + 4 * (2 * Ci.verts.length + 1)
  ⟨rads, lhRunSphPrepRadVPtrs pIn pRayBuf, lhRunSphPrepRadEPtrs pIn pRayBuf,
   ax, fs, ar, Ci.verts.length, lhRunSphChordPathsWSpace idx - preUsed⟩

/-- Bundled pure facts for verifying `lhRunSphChordPathsW_meets`. -/
structure LhRunSphChordPathsWFacts (idx : Lemma107Idx) (st : LetterHandleStripOut) : Prop where
  hpCrop0 : 0 < ((letterHandleCropDet idx).P_crop 0).encode.length ∧
    ((letterHandleCropDet idx).P_crop 0).encode.getD 0 0 = idx.r
  hRails0 : 0 < (Transaction.mk (lhRcD idx st 0).rails_S).encode.length ∧
    (Transaction.mk (lhRcD idx st 0).rails_S).encode.getD 0 0 = 8 * idx.n
  hcylEnc : encParts (lhRunSphMain_cylPs idx) = idx.cylEnc
  hCylLen : (lhRunSphMain_cylPs idx).length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length
  hn10 : 10 ≤ idx.n
  hg_room : (letterHandleCropDet idx).ring.g + 3 * idx.n + 3 < idx.s
  h4rK : 4 * idx.r ≤ idx.K
  hb0Len : (letterHandleCropDet idx).ring.b0.length = 4 * idx.r
  homLen : (letterHandleCropDet idx).ring.omMask.length = idx.S.graph.n
  hSel0Len : (lhRcD idx st 0).selAll.length = 8 * idx.n
  hSel1Len : (lhRcD idx st 1).selAll.length = 8 * idx.n
  hSelLt :
    (lhRcD idx st 0).selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.r ∧
    (lhRcD idx st 0).selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.r ∧
    (lhRcD idx st 1).selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.r ∧
    (lhRcD idx st 1).selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.r
  hCiNodup : (lhRunSphPrepRing (lhRunSphCPW_prepIn idx st)).verts.Nodup
  hCiEL : (lhRunSphPrepRing (lhRunSphCPW_prepIn idx st)).edges.length =
    (lhRunSphPrepRing (lhRunSphCPW_prepIn idx st)).verts.length
  hCiPos : 0 < (lhRunSphPrepRing (lhRunSphCPW_prepIn idx st)).verts.length
  hCiLt : ∀ v ∈ (lhRunSphPrepRing (lhRunSphCPW_prepIn idx st)).verts, v < idx.S.graph.n
  hRadPos : ∀ j < 8, 0 < ((lhRunSphPrepRads (lhRunSphCPW_prepIn idx st)).getD j ⟨[], []⟩).verts.length
  hRadLt : ∀ j < 8, ∀ v ∈ ((lhRunSphPrepRads (lhRunSphCPW_prepIn idx st)).getD j ⟨[], []⟩).verts,
    v < idx.S.graph.n
  hContMem : ∀ j < 8,
    (lhRunSphCPW_cutsIn idx st 0).conts.getD j 0 ∈ (lhRunSphPrepRing (lhRunSphCPW_prepIn idx st)).verts
  hLegs : ∀ j < 8,
    let jIn := lhRunSphCPW_joinIn idx st 0
    jIn.ax.getD j 0 ≤ jIn.fs.getD j 0 ∧
    jIn.fs.getD j 0 < (jIn.rads.getD j ⟨[], []⟩).verts.length ∧
    jIn.fs.getD j 0 ≤ (jIn.rads.getD j ⟨[], []⟩).edges.length
  hPathsEq : ∀ pRayBuf,
    lhRunSphChordPathsW4 (lhRunSphCPW_joinIn idx st pRayBuf) =
      (lhRunChordPathWDet idx st 0, lhRunChordPathWDet idx st 1,
       lhRunChordPathWDet idx st 2, lhRunChordPathWDet idx st 3)
  hRayOff_le_C : 130 + lhRunSphPrepRayOff (lhRunSphCPW_prepIn idx st) 8 ≤ idx.cylEnc.length
  hSpace_le : ∀ pRayBuf,
    121 + idx.S.graph.n + lhRunSphPrepRayOff (lhRunSphCPW_prepIn idx st) 8 +
      4 * (2 * (lhRunSphPrepRing (lhRunSphCPW_prepIn idx st)).verts.length + 1) +
      lhRunSphChordPathsWUsed (lhRunSphCPW_joinIn idx st pRayBuf) ≤
    lhRunSphChordPathsWSpace idx
  hCost_le : ∀ pRayBuf,
    lhRunSphPrepRaysCost (lhRunSphCPW_prepIn idx st) +
      lhRunSphContactsCost (lhRunSphPrepRing (lhRunSphCPW_prepIn idx st)).verts.length
        ((lhRunSphPrepRads (lhRunSphCPW_prepIn idx st)).map Path.verts).flatten.length +
      lhRunSphChordPathsWCutsPosCost (lhRunSphPrepRing (lhRunSphCPW_prepIn idx st)).verts.length
        ((lhRunSphPrepRads (lhRunSphCPW_prepIn idx st)).map Path.verts).flatten.length +
      lhRunSphChordPathsWArcs4Cost (lhRunSphPrepRing (lhRunSphCPW_prepIn idx st)).verts.length +
      lhRunSphChordJoin4WCost (lhRunSphCPW_joinIn idx st pRayBuf) + 1000 ≤
    lhRunSphChordPathsWCost idx

end

/-! ## 2. Pure Helper Lemmas -/

private lemma flatten_set_nil_add (ls : List (List ℕ)) (k : ℕ) (hk : k < ls.length) :
    (ls.set k []).flatten.length + (ls.getD k []).length = ls.flatten.length := by
  induction ls generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero => simp [List.getD]; wr_omega
    | succ k' =>
      simp only [List.length_cons] at hk
      simp only [List.set_cons_succ, List.flatten_cons, List.length_append, List.getD_cons_succ]
      have h := ih k' (by wr_omega)
      wr_omega

private lemma list_sum_distinct_le_flatten (ls : List (List ℕ)) (idxs : List ℕ)
    (hnd : idxs.Nodup) (hlt : ∀ k ∈ idxs, k < ls.length) :
    (idxs.map fun k => (ls.getD k []).length).sum ≤ ls.flatten.length := by
  induction idxs generalizing ls with
  | nil => simp
  | cons k rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    have hk : k < ls.length := hlt k (by simp)
    have hrest_lt : ∀ j ∈ rest, j < (ls.set k []).length := fun j hj => by
      rw [List.length_set]; exact hlt j (by simp [hj])
    have hmap : rest.map (fun j => ((ls.set k []).getD j []).length) =
        rest.map (fun j => (ls.getD j []).length) := by
      apply List.map_congr_left
      intro j hj
      have hne : k ≠ j := fun h => hnot (h ▸ hj)
      have hjLt : j < ls.length := hlt j (by simp [hj])
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hjLt),
        List.getD_eq_getElem _ _ hjLt, List.getElem_set_ne hne]
    have hrec := ih (ls.set k []) hnd' hrest_lt
    rw [hmap] at hrec
    have hset := flatten_set_nil_add ls k hk
    simp only [List.map_cons, List.sum_cons]
    wr_omega

private lemma cylRay_eq_cpw (idx : Lemma107Idx) (k : ℕ) (hk : k < idx.K) :
    (Path.mk ((lhRunSphMain_cylPs idx).getD (9 + 2 * idx.s + k) [])
      ((lhRunSphMain_cylPs idx).getD (9 + 2 * idx.s + idx.K + k) [])) =
      lhRay idx k := by
  have h1 := cylParts_getD_rayVerts idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨k, hk⟩
  have h2 := cylParts_getD_rayEdges idx.T idx.hR idx.arcChoice idx.hN idx.P ⟨k, hk⟩
  unfold lhRay
  rw [dite_eq_left hk]
  cases hP : idx.P ⟨k, hk⟩ with
  | mk vs es =>
    simp only [hP] at h1 h2
    simp only [Nat.add_assoc] at h1 h2 ⊢
    rw [h1, h2]

private lemma lcCycleArcAvoiding_lens (C : Cycle) (u v : ℕ) (av : List ℕ) :
    let arc := lcCycleArcAvoiding C u v av
    arc.edges.length + 1 = arc.verts.length ∧ arc.edges.length ≤ C.verts.length := by
  unfold lcCycleArcAvoiding
  dsimp only
  have hu : C.verts.idxOf u ≤ C.verts.length := List.idxOf_le_length
  have hv : C.verts.idxOf v ≤ C.verts.length := List.idxOf_le_length
  split_ifs <;> simp [List.length_map, List.length_range] <;> wr_omega

private lemma lcChordPathDet_lens (r1 r2 arc : Path) (a1 f1 a2 f2 : ℕ)
    (h1 : a1 ≤ f1 ∧ f1 < r1.verts.length ∧ f1 ≤ r1.edges.length)
    (h2 : a2 ≤ f2 ∧ f2 < r2.verts.length ∧ f2 ≤ r2.edges.length)
    (har : arc.edges.length + 1 = arc.verts.length) :
    let W := lcChordPathDet r1 a1 f1 arc r2 a2 f2
    W.verts.length = W.edges.length + 1 ∧
    W.edges.length ≤ r1.edges.length + arc.edges.length + r2.edges.length := by
  unfold lcChordPathDet Path.append Path.reverse Path.subpath
  simp only [List.length_append, List.length_reverse, List.length_tail, List.length_map,
    List.length_range]
  wr_omega

private lemma cpw_w4_edges_le (jIn : LhRunSphChordJoin4WInput)
    (hLegs : ∀ j < 8, jIn.ax.getD j 0 ≤ jIn.fs.getD j 0 ∧
      jIn.fs.getD j 0 < (jIn.rads.getD j ⟨[], []⟩).verts.length ∧
      jIn.fs.getD j 0 ≤ (jIn.rads.getD j ⟨[], []⟩).edges.length)
    (hA1 : jIn.ar.1.edges.length + 1 = jIn.ar.1.verts.length ∧ jIn.ar.1.edges.length ≤ jIn.lenC)
    (hA2 : jIn.ar.2.1.edges.length + 1 = jIn.ar.2.1.verts.length ∧ jIn.ar.2.1.edges.length ≤ jIn.lenC)
    (hA3 : jIn.ar.2.2.1.edges.length + 1 = jIn.ar.2.2.1.verts.length ∧ jIn.ar.2.2.1.edges.length ≤ jIn.lenC)
    (hA4 : jIn.ar.2.2.2.edges.length + 1 = jIn.ar.2.2.2.verts.length ∧ jIn.ar.2.2.2.edges.length ≤ jIn.lenC)
    (hR8 : jIn.rads.length = 8) :
    let w4 := lhRunSphChordPathsW4 jIn
    w4.1.verts.length = w4.1.edges.length + 1 ∧
    w4.2.1.verts.length = w4.2.1.edges.length + 1 ∧
    w4.2.2.1.verts.length = w4.2.2.1.edges.length + 1 ∧
    w4.2.2.2.verts.length = w4.2.2.2.edges.length + 1 ∧
    w4.1.edges.length + w4.2.1.edges.length + w4.2.2.1.edges.length + w4.2.2.2.edges.length ≤
      4 * jIn.lenC + (jIn.rads.map Path.edges).flatten.length := by
  have hFlat : (jIn.rads.map Path.edges).flatten.length =
      (jIn.rads.getD 0 ⟨[], []⟩).edges.length + (jIn.rads.getD 1 ⟨[], []⟩).edges.length +
      (jIn.rads.getD 2 ⟨[], []⟩).edges.length + (jIn.rads.getD 3 ⟨[], []⟩).edges.length +
      (jIn.rads.getD 4 ⟨[], []⟩).edges.length + (jIn.rads.getD 5 ⟨[], []⟩).edges.length +
      (jIn.rads.getD 6 ⟨[], []⟩).edges.length + (jIn.rads.getD 7 ⟨[], []⟩).edges.length := by
    rcases hR : jIn.rads with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp_all; wr_omega
  have hw1 := lcChordPathDet_lens _ _ _ _ _ _ _ (hLegs 2 (by wr_omega)) (hLegs 1 (by wr_omega)) hA1.1
  have hw2 := lcChordPathDet_lens _ _ _ _ _ _ _ (hLegs 5 (by wr_omega)) (hLegs 3 (by wr_omega)) hA2.1
  have hw3 := lcChordPathDet_lens _ _ _ _ _ _ _ (hLegs 7 (by wr_omega)) (hLegs 4 (by wr_omega)) hA3.1
  have hw4 := lcChordPathDet_lens _ _ _ _ _ _ _ (hLegs 0 (by wr_omega)) (hLegs 6 (by wr_omega)) hA4.1
  refine ⟨hw1.1, hw2.1, hw3.1, hw4.1, ?_⟩
  dsimp only [lhRunSphChordPathsW4]
  have := hw1.2; have := hw2.2; have := hw3.2; have := hw4.2
  wr_omega

private lemma prepRayOff8_eq_flat (x : LhRunSphPrepRaysInput) :
    lhRunSphPrepRayOff x 8 =
      (lhRunSphPrepRing x).verts.length + (lhRunSphPrepRing x).edges.length +
      ((lhRunSphPrepRads x).map Path.verts).flatten.length +
      ((lhRunSphPrepRads x).map Path.edges).flatten.length := by
  unfold lhRunSphPrepRayOff lhRunSphPrepRads lhRunSphPrepRayIdxs
  simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
    List.sum_cons, List.sum_nil, List.flatten_cons, List.flatten_nil, List.length_append,
    List.length_nil]
  wr_omega

private lemma idxs18_nodup_lt (g n s r K s0a s0b s1a s1b : ℕ)
    (hg : g + 3 * n + 3 < s) (h4rK : 4 * r ≤ K)
    (hs0a : s0a < r) (hs0b : s0b < r) (hs1a : s1a < r) (hs1b : s1b < r)
    (h0ne : s0a ≠ s0b) (h1ne : s1a ≠ s1b) :
    let qs := [s0a, s0b, r + s1a, r + s1b, 3 * r - 1 - s0a, 3 * r - 1 - s0b,
      4 * r - 1 - s1a, 4 * r - 1 - s1b]
    let idxs := [9 + g + 1 + (3 * n + 2), 9 + s + g + 1 + (3 * n + 2)] ++
      qs.map (fun q => 9 + 2 * s + q) ++ qs.map (fun q => 9 + 2 * s + K + q)
    idxs.Nodup ∧ ∀ k ∈ idxs, k < 9 + 2 * s + 2 * K := by
  dsimp only
  have hqs_nd : [s0a, s0b, r + s1a, r + s1b, 3 * r - 1 - s0a, 3 * r - 1 - s0b,
      4 * r - 1 - s1a, 4 * r - 1 - s1b].Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> wr_omega
  have hqs_lt : ∀ q ∈ [s0a, s0b, r + s1a, r + s1b, 3 * r - 1 - s0a, 3 * r - 1 - s0b,
      4 * r - 1 - s1a, 4 * r - 1 - s1b], q < K := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wr_omega
  wr_set qs := [s0a, s0b, r + s1a, r + s1b, 3 * r - 1 - s0a, 3 * r - 1 - s0b,
    4 * r - 1 - s1a, 4 * r - 1 - s1b]
  have h1 : (qs.map (fun q => 9 + 2 * s + q)).Nodup :=
    hqs_nd.map fun a b h => by wr_omega
  have h2 : (qs.map (fun q => 9 + 2 * s + K + q)).Nodup :=
    hqs_nd.map fun a b h => by wr_omega
  have h12 : List.Disjoint (qs.map (fun q => 9 + 2 * s + q))
      (qs.map (fun q => 9 + 2 * s + K + q)) := by
    intro x hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨b, hb, hEq⟩
    have := hqs_lt a ha; wr_omega
  have h01 : ([9 + g + 1 + (3 * n + 2), 9 + s + g + 1 + (3 * n + 2)] : List ℕ).Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_false_eq_true, and_true]
    wr_omega
  have h0_12 : List.Disjoint [9 + g + 1 + (3 * n + 2), 9 + s + g + 1 + (3 * n + 2)]
      (qs.map (fun q => 9 + 2 * s + q) ++ qs.map (fun q => 9 + 2 * s + K + q)) := by
    intro x hx1 hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
    simp only [List.mem_append, List.mem_map] at hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with ⟨a, _, hEq⟩ | ⟨a, _, hEq⟩ <;> wr_omega
  have hnd : ([9 + g + 1 + (3 * n + 2), 9 + s + g + 1 + (3 * n + 2)] ++
      qs.map (fun q => 9 + 2 * s + q) ++ qs.map (fun q => 9 + 2 * s + K + q)).Nodup := by
    rw [List.append_assoc]
    exact h01.append (h1.append h2 h12) h0_12
  refine ⟨hnd, fun k hk => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hk
  rcases hk with ((rfl | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
  · wr_omega
  · wr_omega
  · have := hqs_lt a ha; wr_omega
  · have := hqs_lt a ha; wr_omega

/-! ## 3. Main Pure Facts Constructor -/

public section

set_option maxHeartbeats 1200000 in
/-- Construct all bundled pure facts for `lhRunSphChordPathsW_meets`. -/
theorem lhRunSphChordPathsWFacts_of (idx : Lemma107Idx) (hℓ : idx.ℓ = .handle)
    (hpre : Lemma107Pre wallBandStepD idx) {st : LetterHandleStripOut}
    (hst : lhRunStripPost idx st) : LhRunSphChordPathsWFacts idx st := by
  have f := lhRunSphereFacts_of idx hℓ hpre hst
  obtain ⟨H, cc, M_CI0, rem, hhyp⟩ := hst
  obtain ⟨run, hrun⟩ := letterHandleRun_of_hit cc hhyp
  wr_set su := lhSetup hrun
  wr_set cr := letterHandleCropDet idx
  wr_set rc := lhRcD idx st
  wr_set pIn := lhRunSphCPW_prepIn idx st
  wr_set Ci := lhRunSphPrepRing pIn
  wr_set rads := lhRunSphPrepRads pIn
  have hn10 : 10 ≤ idx.n := f.hn10
  have h4rK : 4 * idx.r ≤ idx.K := f.h4r_le_K
  have hg_room : cr.ring.g + 3 * idx.n + 3 < idx.s := f.hg_room
  have hpCrop0 : 0 < (cr.P_crop 0).encode.length ∧ (cr.P_crop 0).encode.getD 0 0 = idx.r := by
    refine ⟨by simp [Transaction.encode], ?_⟩
    simp only [Transaction.encode, List.getD_cons_zero]
    dsimp only [cr]; unfold letterHandleCropDet; simp
  have hRails0 : 0 < (Transaction.mk (rc 0).rails_S).encode.length ∧
      (Transaction.mk (rc 0).rails_S).encode.getD 0 0 = 8 * idx.n := by
    refine ⟨by simp [Transaction.encode], ?_⟩
    simp only [Transaction.encode, List.getD_cons_zero]
    exact f.hRails_len 0
  have hcylEnc : encParts (lhRunSphMain_cylPs idx) = idx.cylEnc := rfl
  have hCylLen : (lhRunSphMain_cylPs idx).length = 9 + 3 * idx.s + 2 * idx.K + idx.R.cells.length :=
    cylParts_length idx.T idx.hR idx.arcChoice idx.hN idx.P
  have hb0Len : cr.ring.b0.length = 4 * idx.r := by
    dsimp only [cr]; unfold letterHandleCropDet letterRingCropDet; simp
  have homLen : cr.ring.omMask.length = idx.S.graph.n := by
    rw [lhCr_omMask hrun]; exact markListMask_length _ _
  have hSel0Len : (rc 0).selAll.length = 8 * idx.n := f.hSelAll_len 0
  have hSel1Len : (rc 1).selAll.length = 8 * idx.n := f.hSelAll_len 1
  have ha_lt : 2 + (3 * idx.n + 2) < 8 * idx.n := by wr_omega
  have hb_lt : 8 * idx.n - 3 - (3 * idx.n + 2) < 8 * idx.n := by wr_omega
  have hs0a : (rc 0).selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.r := f.hSel_lt 0 _ ha_lt
  have hs0b : (rc 0).selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.r := f.hSel_lt 0 _ hb_lt
  have hs1a : (rc 1).selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.r := f.hSel_lt 1 _ ha_lt
  have hs1b : (rc 1).selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.r := f.hSel_lt 1 _ hb_lt
  -- Cycle agreement
  have hCi_eq : Ci = lhRingAtDet idx cr (3 * idx.n + 2) := by
    have hlt : cr.ring.g + 1 + (3 * idx.n + 2) < idx.s := by wr_omega
    have h1 := cylParts_getD_ringVerts idx.T idx.hR idx.arcChoice idx.hN idx.P
      ⟨cr.ring.g + 1 + (3 * idx.n + 2), hlt⟩
    have h2 := cylParts_getD_ringEdges idx.T idx.hR idx.arcChoice idx.hN idx.P
      ⟨cr.ring.g + 1 + (3 * idx.n + 2), hlt⟩
    dsimp only [Ci, pIn, lhRunSphCPW_prepIn, lhRunSphCPW_prepBase]
    unfold lhRunSphPrepRing lhRingAtDet lhRing
    rw [dite_eq_left hlt]
    cases hC : idx.C ⟨cr.ring.g + 1 + (3 * idx.n + 2), hlt⟩ with
    | mk vs es =>
      simp only [hC] at h1 h2
      simp only [Nat.add_assoc] at h1 h2 ⊢
      rw [h1, h2]
  have hCi_isCyc : Cycle.IsCycleIn idx.S.graph Ci := by
    have hlt : cr.ring.g + 1 + (3 * idx.n + 2) < idx.s := by wr_omega
    rw [hCi_eq]
    have hr_eq : lhRingAtDet idx cr (3 * idx.n + 2) = idx.C ⟨cr.ring.g + 1 + (3 * idx.n + 2), hlt⟩ := by
      unfold lhRingAtDet lhRing; simp [hlt]
    rw [hr_eq]
    exact (idx.hN.grounded ⟨cr.ring.g + 1 + (3 * idx.n + 2), hlt⟩).1
  have hCiNodup : Ci.verts.Nodup := hCi_isCyc.2.2.1
  have hCiEL : Ci.edges.length = Ci.verts.length := hCi_isCyc.2.1
  have hCiPos : 0 < Ci.verts.length := hCi_isCyc.1
  have hCiLt : ∀ v ∈ Ci.verts, v < idx.S.graph.n := hCi_isCyc.2.2.2.2.1
  -- 8 radial paths agreement
  wr_set aS := 2 + (3 * idx.n + 2)
  wr_set bS := 8 * idx.n - 3 - (3 * idx.n + 2)
  have hRads_eq : rads =
      [lhRadXDet idx rc 0 aS, lhRadXDet idx rc 0 bS,
       lhRadXDet idx rc 1 aS, lhRadXDet idx rc 1 bS,
       lhRadYDet idx rc 0 aS, lhRadYDet idx rc 0 bS,
       lhRadYDet idx rc 1 aS, lhRadYDet idx rc 1 bS] := by
    have hs0a' : (lhRcD idx st 0).selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.r := hs0a
    have hs0b' : (lhRcD idx st 0).selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.r := hs0b
    have hs1a' : (lhRcD idx st 1).selAll.getD (2 + (3 * idx.n + 2)) 0 < idx.r := hs1a
    have hs1b' : (lhRcD idx st 1).selAll.getD (8 * idx.n - 3 - (3 * idx.n + 2)) 0 < idx.r := hs1b
    dsimp only [rads, pIn, lhRunSphCPW_prepIn, lhRunSphCPW_prepBase]
    simp only [lhRunSphPrepRads, lhRunSphPrepRayIdxs, List.map_cons, List.map_nil]
    rw [cylRay_eq_cpw idx _ (by wr_omega), cylRay_eq_cpw idx _ (by wr_omega),
        cylRay_eq_cpw idx _ (by wr_omega), cylRay_eq_cpw idx _ (by wr_omega),
        cylRay_eq_cpw idx _ (by wr_omega), cylRay_eq_cpw idx _ (by wr_omega),
        cylRay_eq_cpw idx _ (by wr_omega), cylRay_eq_cpw idx _ (by wr_omega)]
    simp only [lhRadXDet, lhRadYDet, lhRayX, lhRayY, lhSelDet, aS, bS, rc,
      Fin.val_zero, Fin.val_one, zero_mul, zero_add, one_mul]
  -- Per-radial contact, cut, and path properties
  have hOneX : ∀ (φ : Fin 2) (k : Fin (8 * idx.n)),
      let rad := lhRadXDet idx rc φ k.1
      let ax := lastIdxInMask (markListMask idx.S.graph.n Ci.verts) rad.verts
      let fx := bandCutDet rad cr.ring.omMask
      0 < rad.verts.length ∧ (∀ v ∈ rad.verts, v < idx.S.graph.n) ∧
      rad.verts.getD ax 0 ∈ Ci.verts ∧
      ax ≤ fx ∧ fx < rad.verts.length ∧ fx ≤ rad.edges.length := by
    intro φ k
    dsimp only
    have hrad_eq := lhRadXDet_eq hrun φ k
    have hfx_eq := lhSpD_fX hrun φ k
    have hax_eq : lastIdxInMask (markListMask idx.S.graph.n Ci.verts)
        (lhRadXDet idx rc φ k.1).verts = su.cyc.ax (letterEx idx.n) φ k := by
      rw [hCi_eq]
      exact letterHandle_contactX hrun su.cyc (letterEx idx.n) φ k
    have hring_eq := hCi_eq.trans (lhRingAtDet_eq hrun (letterEx idx.n))
    have hax_lt_fx : su.cyc.ax (letterEx idx.n) φ k < (lhSetup hrun).fX φ k :=
      su.ax_lt_fX (letterEx idx.n) φ k
    have hfx_lt : (lhSetup hrun).fX φ k < (lhRadX idx H.hK φ (run.sel φ k)).verts.length :=
      su.fX_lt φ k
    have hC := su.cyc.hax_C (letterEx idx.n) φ k
    have hp := (H.hP.1 ⟨lhRayX idx.r φ (run.sel φ k),
      by have := (run.sel φ k).2; have := H.hK; unfold lhRayX; fin_cases φ <;> simp <;> wr_omega⟩).1.1
    have hlen : (lhRadX idx H.hK φ (run.sel φ k)).edges.length + 1 =
        (lhRadX idx H.hK φ (run.sel φ k)).verts.length := hp.2.2.1
    have hvl : ∀ v ∈ (lhRadX idx H.hK φ (run.sel φ k)).verts, v < idx.S.graph.n := hp.2.2.2.1
    rw [hax_eq, hfx_eq, hrad_eq, hring_eq]
    refine ⟨by wr_omega, hvl, ?_, by wr_omega, by wr_omega, by wr_omega⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact hC
  have hOneY : ∀ (φ : Fin 2) (k : Fin (8 * idx.n)),
      let rad := lhRadYDet idx rc φ k.1
      let ay := lastIdxInMask (markListMask idx.S.graph.n Ci.verts) rad.verts
      let fy := bandCutDet rad cr.ring.omMask
      0 < rad.verts.length ∧ (∀ v ∈ rad.verts, v < idx.S.graph.n) ∧
      rad.verts.getD ay 0 ∈ Ci.verts ∧
      ay ≤ fy ∧ fy < rad.verts.length ∧ fy ≤ rad.edges.length := by
    intro φ k
    dsimp only
    have hrad_eq := lhRadYDet_eq hrun φ k
    have hfy_eq := lhSpD_fY hrun φ k
    have hay_eq : lastIdxInMask (markListMask idx.S.graph.n Ci.verts)
        (lhRadYDet idx rc φ k.1).verts = su.cyc.ay (letterEx idx.n) φ k := by
      rw [hCi_eq]
      exact letterHandle_contactY hrun su.cyc (letterEx idx.n) φ k
    have hring_eq := hCi_eq.trans (lhRingAtDet_eq hrun (letterEx idx.n))
    have hay_lt_fy : su.cyc.ay (letterEx idx.n) φ k < (lhSetup hrun).fY φ k :=
      su.ay_lt_fY (letterEx idx.n) φ k
    have hfy_lt : (lhSetup hrun).fY φ k < (lhRadY idx H.hK φ (run.sel φ k)).verts.length :=
      su.fY_lt φ k
    have hC := su.cyc.hay_C (letterEx idx.n) φ k
    have hp := (H.hP.1 ⟨lhRayY idx.r φ (run.sel φ k),
      by have := (run.sel φ k).2; have := H.hK; unfold lhRayY; fin_cases φ <;> simp <;> wr_omega⟩).1.1
    have hlen : (lhRadY idx H.hK φ (run.sel φ k)).edges.length + 1 =
        (lhRadY idx H.hK φ (run.sel φ k)).verts.length := hp.2.2.1
    have hvl : ∀ v ∈ (lhRadY idx H.hK φ (run.sel φ k)).verts, v < idx.S.graph.n := hp.2.2.2.1
    rw [hay_eq, hfy_eq, hrad_eq, hring_eq]
    refine ⟨by wr_omega, hvl, ?_, by wr_omega, by wr_omega, by wr_omega⟩
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact hC
  have hX0a := hOneX 0 ⟨aS, ha_lt⟩; have hX0b := hOneX 0 ⟨bS, hb_lt⟩
  have hX1a := hOneX 1 ⟨aS, ha_lt⟩; have hX1b := hOneX 1 ⟨bS, hb_lt⟩
  have hY0a := hOneY 0 ⟨aS, ha_lt⟩; have hY0b := hOneY 0 ⟨bS, hb_lt⟩
  have hY1a := hOneY 1 ⟨aS, ha_lt⟩; have hY1b := hOneY 1 ⟨bS, hb_lt⟩
  have hRadPos : ∀ j < 8, 0 < (rads.getD j ⟨[], []⟩).verts.length := by
    rw [hRads_eq]; intro j hj
    match j, hj with
    | 0, _ => exact hX0a.1 | 1, _ => exact hX0b.1 | 2, _ => exact hX1a.1 | 3, _ => exact hX1b.1
    | 4, _ => exact hY0a.1 | 5, _ => exact hY0b.1 | 6, _ => exact hY1a.1 | 7, _ => exact hY1b.1
  have hRadLt : ∀ j < 8, ∀ v ∈ (rads.getD j ⟨[], []⟩).verts, v < idx.S.graph.n := by
    rw [hRads_eq]; intro j hj
    match j, hj with
    | 0, _ => exact hX0a.2.1 | 1, _ => exact hX0b.2.1
    | 2, _ => exact hX1a.2.1 | 3, _ => exact hX1b.2.1
    | 4, _ => exact hY0a.2.1 | 5, _ => exact hY0b.2.1
    | 6, _ => exact hY1a.2.1 | 7, _ => exact hY1b.2.1
  have hContMem : ∀ j < 8,
      (lhRunSphCPW_cutsIn idx st 0).conts.getD j 0 ∈ Ci.verts := by
    dsimp only [lhRunSphCPW_cutsIn]
    change ∀ j < 8, ((rads.map Path.verts).map fun vs =>
      vs.getD (lastIdxInMask (markListMask idx.S.graph.n Ci.verts) vs) 0).getD j 0 ∈ Ci.verts
    rw [hRads_eq]; intro j hj
    match j, hj with
    | 0, _ => exact hX0a.2.2.1 | 1, _ => exact hX0b.2.2.1
    | 2, _ => exact hX1a.2.2.1 | 3, _ => exact hX1b.2.2.1
    | 4, _ => exact hY0a.2.2.1 | 5, _ => exact hY0b.2.2.1
    | 6, _ => exact hY1a.2.2.1 | 7, _ => exact hY1b.2.2.1
  have hLegs : ∀ j < 8,
      let jIn := lhRunSphCPW_joinIn idx st 0
      jIn.ax.getD j 0 ≤ jIn.fs.getD j 0 ∧
      jIn.fs.getD j 0 < (jIn.rads.getD j ⟨[], []⟩).verts.length ∧
      jIn.fs.getD j 0 ≤ (jIn.rads.getD j ⟨[], []⟩).edges.length := by
    dsimp only [lhRunSphCPW_joinIn]
    change ∀ j < 8,
      ((rads.map Path.verts).map (lastIdxInMask (markListMask idx.S.graph.n Ci.verts))).getD j 0 ≤
        (rads.map fun P => bandCutDet P cr.ring.omMask).getD j 0 ∧
      (rads.map fun P => bandCutDet P cr.ring.omMask).getD j 0 <
        (rads.getD j ⟨[], []⟩).verts.length ∧
      (rads.map fun P => bandCutDet P cr.ring.omMask).getD j 0 ≤
        (rads.getD j ⟨[], []⟩).edges.length
    rw [hRads_eq]; intro j hj
    match j, hj with
    | 0, _ => exact hX0a.2.2.2 | 1, _ => exact hX0b.2.2.2
    | 2, _ => exact hX1a.2.2.2 | 3, _ => exact hX1b.2.2.2
    | 4, _ => exact hY0a.2.2.2 | 5, _ => exact hY0b.2.2.2
    | 6, _ => exact hY1a.2.2.2 | 7, _ => exact hY1b.2.2.2
  -- Exact agreement with `lhRunChordPathWDet idx st 0..3`
  have hPathsEq : ∀ pRayBuf,
      lhRunSphChordPathsW4 (lhRunSphCPW_joinIn idx st pRayBuf) =
        (lhRunChordPathWDet idx st 0, lhRunChordPathWDet idx st 1,
         lhRunChordPathWDet idx st 2, lhRunChordPathWDet idx st 3) := by
    intro pRayBuf
    change lhRunSphChordPathsW4
      ⟨rads, lhRunSphPrepRadVPtrs pIn pRayBuf, lhRunSphPrepRadEPtrs pIn pRayBuf,
       (rads.map Path.verts).map (lastIdxInMask (markListMask idx.S.graph.n Ci.verts)),
       rads.map (fun P => bandCutDet P cr.ring.omMask),
       lhRunSphFourArcsOut Ci ((rads.map Path.verts).map fun vs =>
         vs.getD (lastIdxInMask (markListMask idx.S.graph.n Ci.verts) vs) 0),
       Ci.verts.length, _⟩ = _
    rw [hRads_eq, hCi_eq]
    rfl
  -- Tight lower bound `130 + rayOff8 ≤ idx.cylEnc.length` via 18 distinct cylinder parts
  have hr80 : 80 ≤ idx.r := by
    have h1 := bandStepD_ge_8a Wall.lemma106A Wall.lemma106L idx.p
    have h2 := wall_lemma106A_pos idx.p
    have hD8 : 8 ≤ wallBandStepD idx.p := by unfold wallBandStepD; wr_omega
    have hmul : 8 * 10 ≤ wallBandStepD idx.p * idx.n := Nat.mul_le_mul hD8 hn10
    have hhr := H.hr; wr_omega
  have hs0_ne : (rc 0).selAll.getD aS 0 ≠ (rc 0).selAll.getD bS 0 := by
    have h1 : (rc 0).selAll.getD aS 0 = (run.sel 0 ⟨aS, ha_lt⟩).1 := lhSelDet_eq hrun 0 ⟨aS, ha_lt⟩
    have h2 : (rc 0).selAll.getD bS 0 = (run.sel 0 ⟨bS, hb_lt⟩).1 := lhSelDet_eq hrun 0 ⟨bS, hb_lt⟩
    rw [h1, h2]
    intro heq
    have hfin := (su.ext.hsel_mono 0).injective (Fin.ext heq)
    have hval := congrArg Fin.val hfin
    dsimp only at hval; wr_omega
  have hs1_ne : (rc 1).selAll.getD aS 0 ≠ (rc 1).selAll.getD bS 0 := by
    have h1 : (rc 1).selAll.getD aS 0 = (run.sel 1 ⟨aS, ha_lt⟩).1 := lhSelDet_eq hrun 1 ⟨aS, ha_lt⟩
    have h2 : (rc 1).selAll.getD bS 0 = (run.sel 1 ⟨bS, hb_lt⟩).1 := lhSelDet_eq hrun 1 ⟨bS, hb_lt⟩
    rw [h1, h2]
    intro heq
    have hfin := (su.ext.hsel_mono 1).injective (Fin.ext heq)
    have hval := congrArg Fin.val hfin
    dsimp only at hval; wr_omega
  have hRayOff_le_C : 130 + lhRunSphPrepRayOff pIn 8 ≤ idx.cylEnc.length := by
    wr_set s0a := (rc 0).selAll.getD aS 0
    wr_set s0b := (rc 0).selAll.getD bS 0
    wr_set s1a := (rc 1).selAll.getD aS 0
    wr_set s1b := (rc 1).selAll.getD bS 0
    let qs : List ℕ :=
      [s0a, s0b, idx.r + s1a, idx.r + s1b,
       3 * idx.r - 1 - s0a, 3 * idx.r - 1 - s0b,
       4 * idx.r - 1 - s1a, 4 * idx.r - 1 - s1b]
    let idxs18 : List ℕ :=
      [9 + cr.ring.g + 1 + (3 * idx.n + 2), 9 + idx.s + cr.ring.g + 1 + (3 * idx.n + 2)] ++
      qs.map (fun q => 9 + 2 * idx.s + q) ++
      qs.map (fun q => 9 + 2 * idx.s + idx.K + q)
    obtain ⟨hnd, hlt18'⟩ := idxs18_nodup_lt cr.ring.g idx.n idx.s idx.r idx.K
      s0a s0b s1a s1b hg_room h4rK hs0a hs0b hs1a hs1b hs0_ne hs1_ne
    have hlt18 : ∀ k ∈ idxs18, k < (lhRunSphMain_cylPs idx).length := fun k hk => by
      have := hlt18' k hk; rw [hCylLen]; wr_omega
    have hsum18 := list_sum_distinct_le_flatten (lhRunSphMain_cylPs idx) idxs18 hnd hlt18
    have hsumEq : (idxs18.map fun k => ((lhRunSphMain_cylPs idx).getD k []).length).sum =
        lhRunSphPrepRayOff pIn 8 := by
      dsimp only [idxs18, qs, pIn, lhRunSphCPW_prepIn, lhRunSphCPW_prepBase,
        lhRunSphPrepRayOff, lhRunSphPrepRing, lhRunSphPrepRads, lhRunSphPrepRayIdxs,
        s0a, s0b, s1a, s1b, aS, bS, cr, rc]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]
      wr_omega
    have hencLen : idx.cylEnc.length =
        2 + (lhRunSphMain_cylPs idx).length + (lhRunSphMain_cylPs idx).flatten.length := by
      rw [← hcylEnc, encParts_length, List.length_flatten]; wr_omega
    wr_omega
  -- Space and cost bounds
  clear hX0a hX0b hX1a hX1b hY0a hY0b hY1a hY1b hOneX hOneY hRads_eq hCi_eq hCi_isCyc
  have hFlatEq : lhRunSphPrepRayOff pIn 8 =
      Ci.verts.length + Ci.edges.length +
      (rads.map Path.verts).flatten.length + (rads.map Path.edges).flatten.length :=
    prepRayOff8_eq_flat pIn
  have hArcsLens :
      let ar := lhRunSphFourArcsOut Ci ((rads.map Path.verts).map fun vs =>
        vs.getD (lastIdxInMask (markListMask idx.S.graph.n Ci.verts) vs) 0)
      (ar.1.edges.length + 1 = ar.1.verts.length ∧ ar.1.edges.length ≤ Ci.verts.length) ∧
      (ar.2.1.edges.length + 1 = ar.2.1.verts.length ∧ ar.2.1.edges.length ≤ Ci.verts.length) ∧
      (ar.2.2.1.edges.length + 1 = ar.2.2.1.verts.length ∧ ar.2.2.1.edges.length ≤ Ci.verts.length) ∧
      (ar.2.2.2.edges.length + 1 = ar.2.2.2.verts.length ∧ ar.2.2.2.edges.length ≤ Ci.verts.length) := by
    dsimp only [lhRunSphFourArcsOut]
    refine ⟨lcCycleArcAvoiding_lens Ci _ _ _,
      lcCycleArcAvoiding_lens Ci _ _ _,
      lcCycleArcAvoiding_lens Ci _ _ _,
      lcCycleArcAvoiding_lens Ci _ _ _⟩
  have hW_edges_le : ∀ pRayBuf,
      let w4 := lhRunSphChordPathsW4 (lhRunSphCPW_joinIn idx st pRayBuf)
      w4.1.verts.length = w4.1.edges.length + 1 ∧
      w4.2.1.verts.length = w4.2.1.edges.length + 1 ∧
      w4.2.2.1.verts.length = w4.2.2.1.edges.length + 1 ∧
      w4.2.2.2.verts.length = w4.2.2.2.edges.length + 1 ∧
      w4.1.edges.length + w4.2.1.edges.length + w4.2.2.1.edges.length + w4.2.2.2.edges.length ≤
        4 * Ci.verts.length + (rads.map Path.edges).flatten.length := by
    intro pRayBuf
    exact cpw_w4_edges_le (lhRunSphCPW_joinIn idx st pRayBuf) hLegs
      hArcsLens.1 hArcsLens.2.1 hArcsLens.2.2.1 hArcsLens.2.2.2 rfl
  have hSpace_le : ∀ pRayBuf,
      121 + idx.S.graph.n + lhRunSphPrepRayOff pIn 8 + 4 * (2 * Ci.verts.length + 1) +
        lhRunSphChordPathsWUsed (lhRunSphCPW_joinIn idx st pRayBuf) ≤
      lhRunSphChordPathsWSpace idx := by
    intro pRayBuf
    obtain ⟨hv1, hv2, hv3, hv4, heSum⟩ := hW_edges_le pRayBuf
    dsimp only [lhRunSphChordPathsWUsed, lhRunSphChordPathsWSpace]
    rcases hW : lhRunSphChordPathsW4 (lhRunSphCPW_joinIn idx st pRayBuf) with ⟨w1, w2, w3, w4⟩
    rw [hW] at hv1 hv2 hv3 hv4 heSum
    dsimp only at hv1 hv2 hv3 hv4 heSum ⊢
    wr_omega
  have hCost_le : ∀ pRayBuf,
      lhRunSphPrepRaysCost pIn +
        lhRunSphContactsCost Ci.verts.length (rads.map Path.verts).flatten.length +
        lhRunSphChordPathsWCutsPosCost Ci.verts.length (rads.map Path.verts).flatten.length +
        lhRunSphChordPathsWArcs4Cost Ci.verts.length +
        lhRunSphChordJoin4WCost (lhRunSphCPW_joinIn idx st pRayBuf) + 1000 ≤
      lhRunSphChordPathsWCost idx := by
    intro pRayBuf
    obtain ⟨_, _, _, _, heSum⟩ := hW_edges_le pRayBuf
    dsimp only [lhRunSphPrepRaysCost, lhRunSphContactsCost, lhRunSphChordPathsWCutsPosCost,
      lhRunSphChordPathsWArcs4Cost, lhRunSphChordJoin4WCost, lhRunSphChordPathsWCost]
    rcases hW : lhRunSphChordPathsW4 (lhRunSphCPW_joinIn idx st pRayBuf) with ⟨w1, w2, w3, w4⟩
    rw [hW] at heSum
    dsimp only at heSum ⊢
    wr_omega
  exact ⟨hpCrop0, hRails0, hcylEnc, hCylLen, hn10, hg_room, h4rK, hb0Len, homLen,
    hSel0Len, hSel1Len, ⟨hs0a, hs0b, hs1a, hs1b⟩, hCiNodup, hCiEL, hCiPos, hCiLt,
    hRadPos, hRadLt, hContMem, hLegs, hPathsEq, hRayOff_le_C, hSpace_le, hCost_le⟩

end

end MinorDecomp

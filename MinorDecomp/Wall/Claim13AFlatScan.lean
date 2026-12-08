module

public import MinorDecomp.Wall.Claim13APeelAlgo
public import MinorDecomp.Wall.FlatTestAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Flatness Selection and Interior Disk-Rendition Extraction for Claim 13.A

This file implements and verifies Phase 2 of the parameter-linear Word-RAM algorithm for
**Claim 13.A** (`claim:flat-wall`, Section 13):

Given the peeled apex set `Z` (with `|Z| < p.choose 2` and `< theorem_9_3_boundK p` non-dividing
candidate subwalls when `G` is `K_p`-minor-free), precomputed CSR representations of `G_off` and
`G_del = deleteVertsGraph G Z`, and a bump-allocated free arena `outArena`, we scan the
`t = claim13AT p` candidate `(2h + 3) × (2h + 3)` subwalls `candSubwall W a`:

1. For each candidate `a` (while fewer than `p ^ 2` flat subwalls have been collected), test
   `Disjoint (candSubwall W a).verts Z` via `masksDisjoint` and dividingness in `G'` via
   `escapeBfs` on `G_off`.
2. If both hold, test flatness of `(candSubwall W a).toDeleteVerts` in `G_del` via `flatTestCore`.
3. Whenever `flatTestCore` returns `1` (flat), shift inward by `(2, 2)` to the strictly interior
   `h × h` subwall `candSubwallInterior hh W a`, run `flatTestCore` on it in `G_del` to obtain
   its explicit vortex-free disk rendition live in `outArena`, and record
   `(a, r₀ + 2, j₀ + 2, slotPtr)` in `outTbl`.

By `claim13A_flat_pigeonhole`, if `G` has no `K_p` minor then all `p ^ 2` slots are filled, and by
`claim13A_interior_shift_sound` the collected `p ^ 2` height-`h` subwalls satisfy every conclusion
of `claim_13_A` together with explicit vortex-free disk renditions in memory.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

namespace MinorDecomp.Wall

local notation "V(" G ")" => _root_.Graph.vertexSet G
local notation "E(" G ")" => _root_.Graph.edgeSet G

private theorem noDebt_block (a n : ℕ) : Assn.NoDebt (Assn.block a n) :=
  Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)

local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨noDebt_block a n⟩

/-! ## 1. Live Disk-Rendition Output Representation and Pure Helpers -/

/-- Metadata for one collected interior flat subwall's live `flatTestCore` output slot. -/
structure FlatRendSlot where
  candIdx : ℕ
  slotPtr : ℕ
  endPtr : ℕ
  ovPtr : ℕ
  oePtr : ℕ
  outPtr : ℕ
  M_comp : List ℕ
  B : Finset ℕ
  R : Rendition

/-- Live memory layout produced by `flatTestCore` for one flat interior subwall at `slotPtr .. endPtr`. -/
def flatRenditionAssn (G_del : Graph) (s : FlatRendSlot) : Assn :=
  (s.slotPtr ↦ 1) * (s.slotPtr + 1 ↦ s.outPtr) * (s.slotPtr + 2 ↦ (diskWords (some s.R)).length) *
  (s.slotPtr + 3 ↦ s.ovPtr) * (s.slotPtr + 4 ↦ (inducedOrigV G_del s.M_comp).length) *
  (s.slotPtr + 5 ↦ s.oePtr) * (s.slotPtr + 6 ↦ (inducedOrigE G_del s.M_comp).length) *
  Assn.block (s.slotPtr + 7) (s.ovPtr - (s.slotPtr + 7)) *
  Assn.list s.ovPtr (inducedOrigV G_del s.M_comp) *
  Assn.block (s.ovPtr + (inducedOrigV G_del s.M_comp).length)
    (s.oePtr - (s.ovPtr + (inducedOrigV G_del s.M_comp).length)) *
  Assn.list s.oePtr (inducedOrigE G_del s.M_comp) *
  Assn.block (s.oePtr + (inducedOrigE G_del s.M_comp).length)
    (s.outPtr - (s.oePtr + (inducedOrigE G_del s.M_comp).length)) *
  Assn.list s.outPtr (diskWords (some s.R)) *
  Assn.block (s.outPtr + (diskWords (some s.R)).length)
    (s.endPtr - (s.outPtr + (diskWords (some s.R)).length))

/-- Separating conjunction of live `flatTestCore` outputs for a list of collected interior subwalls. -/
def flatRenditionsAssn (G_del : Graph) : List FlatRendSlot → Assn
  | [] => 1
  | s :: ss => flatRenditionAssn G_del s * flatRenditionsAssn G_del ss

lemma flatRenditionsAssn_append_list (G_del : Graph) (ss ts : List FlatRendSlot) :
    flatRenditionsAssn G_del ss * flatRenditionsAssn G_del ts =
      flatRenditionsAssn G_del (ss ++ ts) := by
  induction ss with
  | nil => simp [flatRenditionsAssn]
  | cons a as ih =>
    simp only [List.cons_append, flatRenditionsAssn, ← ih]
    ac_rfl

/-- Parameter-linear budget of one `flatTestCore` call expressed in `(C_disk, n, m)`. -/
def flatTestCoreBudgetNM (C_disk n m : ℕ) : ℕ :=
  (C_disk + 900) * (n + m + 1)

/-- Logical validity of one collected `FlatRendSlot` for candidate `a : Fin (claim13AT p)`. -/
def FlatRendSlotValid (w C_disk : ℕ) {G : Graph} {p h : ℕ} (hh : 3 ≤ h)
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h))
    (Z : Finset ℕ) (a : Fin (claim13AT p))
    (hdz : Disjoint (candSubwallInterior hh W a).verts (Z : Set ℕ))
    (s : FlatRendSlot) : Prop :=
  s.candIdx = a.1 ∧
  s.slotPtr + 7 ≤ s.ovPtr ∧
  s.ovPtr + (inducedOrigV (deleteVertsGraph G Z) s.M_comp).length ≤ s.oePtr ∧
  s.oePtr + (inducedOrigE (deleteVertsGraph G Z) s.M_comp).length ≤ s.outPtr ∧
  s.outPtr + (diskWords (some s.R)).length ≤ s.endPtr ∧
  s.endPtr ≤ s.slotPtr + flatTestCoreBudgetNM C_disk G.n G.m ∧
  s.endPtr < 2 ^ w ∧
  FlatTestResult ((candSubwallInterior hh W a).toDeleteVerts hdz) s.M_comp s.B (some s.R)

/-- Fixed table-entry relation: entry `i < flatCnt` of `outTbl` stores `[a, r0 + 2, j0 + 2, slotPtr]`. -/
def FlatOutTblValid (p h flatCnt : ℕ) (sel : Fin flatCnt → Fin (claim13AT p))
    (slots : List FlatRendSlot) (outTbl : List ℕ) : Prop :=
  slots.length = flatCnt ∧
  ∀ (i : Fin flatCnt) (hi : i.1 < slots.length),
    let s := slots[i.1]'hi
    s.candIdx = (sel i).1 ∧
    outTbl.getD (4 * i.1) 0 = (sel i).1 ∧
    outTbl.getD (4 * i.1 + 1) 0 = claim13AR0 p h (sel i).1 + 2 ∧
    outTbl.getD (4 * i.1 + 2) 0 = claim13AJ0 p h + 2 ∧
    outTbl.getD (4 * i.1 + 3) 0 = s.slotPtr

lemma flatTestCoreBudget_deleteVerts_le (C_disk : ℕ) (G : Graph) (Z : Finset ℕ) :
    flatTestCoreBudget C_disk (deleteVertsGraph G Z) ≤ flatTestCoreBudgetNM C_disk G.n G.m := by
  have hm : (deleteVertsGraph G Z).m ≤ G.m := List.length_filter_le _ _
  have hn : (deleteVertsGraph G Z).n = G.n := rfl
  unfold flatTestCoreBudget flatTestCoreBudgetNM Graph.size
  rw [hn]
  exact Nat.mul_le_mul_left _ (by wr_omega)

/-- If `(candSubwall W a).toDeleteVerts hdz` is flat, then its interior `(2, 2)`-shift
`(candSubwallInterior hh W a).toDeleteVerts` is also flat. -/
lemma candSubwallInterior_toDeleteVerts_isFlat {G : Graph} (hG : G.IsValid) {p h : ℕ} (hh : 3 ≤ h)
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h))
    (Z : Finset ℕ) (a : Fin (claim13AT p))
    (hdz : Disjoint (candSubwall W a).verts (Z : Set ℕ))
    (hflat : ((candSubwall W a).toDeleteVerts hdz).IsFlat) :
    let hdz_int : Disjoint (candSubwallInterior hh W a).verts (Z : Set ℕ) :=
      hdz.mono_left (candSubwallInterior_isProper_cand hh W a).toIsProperSubwall.verts_subset
    ((candSubwallInterior hh W a).toDeleteVerts hdz_int).IsFlat := by
  intro hdz_int
  have hGdel_val : (deleteVertsGraph G Z).IsValid := fun e he => hG e (List.mem_filter.mp he).1
  have hstrict_W := candSubwallInterior_isProper_cand hh W a
  have hstrict_del :
      ((candSubwallInterior hh W a).toDeleteVerts hdz_int).IsStrictlyInteriorProperSubwall
        ((candSubwall W a).toDeleteVerts hdz) := by
    rcases hstrict_W with ⟨r₀, j₀, hpar, hr1, hj1, hr2, hj2, hvm, hep⟩
    refine ⟨r₀, j₀, hpar, hr1, hj1, hr2, hj2, ?_, ?_⟩
    · intro r c hr hc hnc
      refine ⟨(hvm r c hr hc hnc).1, ?_⟩
      rw [Wall.toDeleteVerts_vertMap, Wall.toDeleteVerts_vertMap]
      exact (hvm r c hr hc hnc).2
    · intro i₁ j₁ i₂ j₂ he
      have he_mid : isElemWallEdge (2 * h + 3) (2 * h + 3) (r₀ + i₁) (j₀ + j₁) (r₀ + i₂) (j₀ + j₂) := by
        rcases he with ⟨hi₁, hj₁', hi₂, hj₂', hc₁, hc₂, hdir⟩
        refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, (hvm i₁ j₁ hi₁ hj₁' hc₁).1,
          (hvm i₂ j₂ hi₂ hj₂' hc₂).1, ?_⟩
        rcases hdir with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
        · exact Or.inl ⟨rfl, by wr_omega⟩
        · refine Or.inr ⟨rfl, ?_⟩
          rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
          · exact Or.inl ⟨by wr_omega, by wr_omega⟩
          · exact Or.inr ⟨by wr_omega, by wr_omega⟩
      exact Wall.toDeleteVerts_edgePath_eq_of_eq (candSubwallInterior hh W a) (candSubwall W a)
        hdz_int hdz
        (gridVertex_mem_elemWallVerts he.1 he.2.1 he.2.2.2.2.1)
        (gridVertex_mem_elemWallVerts he.2.2.1 he.2.2.2.1 he.2.2.2.2.2.1)
        ⟨i₁, j₁, i₂, j₂, rfl, rfl, he⟩
        (gridVertex_mem_elemWallVerts he_mid.1 he_mid.2.1 he_mid.2.2.2.2.1)
        (gridVertex_mem_elemWallVerts he_mid.2.2.1 he_mid.2.2.2.1 he_mid.2.2.2.2.2.1)
        ⟨r₀ + i₁, j₀ + j₁, r₀ + i₂, j₀ + j₂, rfl, rfl, he_mid⟩
        (hep i₁ j₁ i₂ j₂ he)
  exact (hflat.strictlyInteriorProperSubwall_flat_and_dividing hGdel_val
    (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) hstrict_del).1

private lemma free_split_eq (a n₁ n₂ : ℕ) :
    Assn.free a (n₁ + n₂) = Assn.free a n₁ * Assn.free (a + n₁) n₂ := by
  simp only [Assn.free, List.replicate_add]
  simpa [List.length_replicate] using Assn.list_append a (List.replicate n₁ 0) (List.replicate n₂ 0)

/-! ## 2. Shared Pointer Record and Data Structure for Flatness Selection -/

/-- All fixed memory pointers used across `claim13AEmitInterior`, `claim13AFlatScanStep`, and
`claim13AFlatScan`, bundled in a structure so `Spec.pre`/`Spec.post` have zero pointer `⨆`s. -/
structure FlatScanPtrs where
  gDel : ℕ
  oh : ℕ
  vh : ℕ
  ov : ℕ
  vv : ℕ
  bt : ℕ
  oOff : ℕ
  bOff : ℕ
  oDel : ℕ
  bDel : ℕ
  mW : ℕ
  pMz : ℕ
  mSub : ℕ
  mPer : ℕ
  mIn : ℕ
  mTgt : ℕ
  work : ℕ
  pPath : ℕ
  corBuf : ℕ
  outTbl : ℕ
  stateBuf : ℕ

/-- Immutable problem data for the Claim 13.A flatness-selection scan. -/
structure FlatScanData where
  G : Graph
  hG : G.IsValid
  p : ℕ
  h : ℕ
  hh : 3 ≤ h
  W : Wall G (claim13AHeight p h) (claim13AHeight p h)
  H_drawn : GM13.DrawnWall ℕ ℕ
  H_sub : Fin (claim13AT p) → GM13.Wall ℕ ℕ
  we : List ℕ
  mz : List ℕ
  Z : Finset ℕ
  M_W : List ℕ

/-- Pointer word-size fit conditions for `FlatScanPtrs`. -/
def FlatScanPtrsFit (w : ℕ) (d : FlatScanData) (pt : FlatScanPtrs) : Prop :=
  let Q := claim13AHeight d.p d.h
  let G_off := offWallGraph d.G d.we d.mz
  let G_del := deleteVertsGraph d.G d.Z
  pt.gDel + G_del.encode.length < 2 ^ w ∧
  pt.oh + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
  pt.vh + start (wallHorizVerts d.W) (Q * (2 * Q - 1)) < 2 ^ w ∧
  pt.ov + (Q - 1) * (2 * Q) + 1 < 2 ^ w ∧
  pt.vv + start (wallVertVerts d.W) ((Q - 1) * (2 * Q)) < 2 ^ w ∧
  pt.bt + Q * (2 * Q) < 2 ^ w ∧
  pt.oOff + d.G.n + 1 < 2 ^ w ∧
  pt.bOff + start (incNbrList G_off) d.G.n < 2 ^ w ∧
  pt.oDel + d.G.n + 1 < 2 ^ w ∧
  pt.bDel + start (incNbrList G_del) d.G.n < 2 ^ w ∧
  pt.mW + d.G.n < 2 ^ w ∧ pt.pMz + d.G.n < 2 ^ w ∧
  pt.mSub + d.G.n < 2 ^ w ∧ pt.mPer + d.G.n < 2 ^ w ∧ pt.mIn + d.G.n < 2 ^ w ∧
  pt.mTgt + d.G.n < 2 ^ w ∧ pt.work + d.G.n + d.G.n < 2 ^ w ∧ pt.pPath + d.G.n < 2 ^ w ∧
  pt.corBuf + 4 < 2 ^ w ∧ pt.outTbl + 4 * (d.p * d.p) < 2 ^ w ∧ pt.stateBuf + 1 < 2 ^ w ∧
  claim13AT d.p < 2 ^ w ∧ Q < 2 ^ w ∧ 4 * (d.p * d.p) < 2 ^ w ∧ 4 < 2 ^ w

/-- Shared graph/wall/mask preconditions for `FlatScanData`. -/
def FlatScanDataValid (d : FlatScanData) : Prop :=
  2 ≤ d.p ∧
  d.H_drawn.IsFigure1 ∧ d.H_drawn.graph ≤ d.G.toGMGraph d.hG ∧
  V(d.H_drawn.graph) = d.W.verts ∧
  d.we.length = d.G.m ∧ (∀ j < d.G.m, d.we.getD j 0 ≠ 0 ↔ j ∈ E(d.H_drawn.graph)) ∧
  d.mz.length = d.G.n ∧ (∀ v < d.G.n, d.mz.getD v 0 ≠ 0 ↔ v ∈ d.Z) ∧
  (∀ v ∈ d.Z, v < d.G.n) ∧
  d.M_W.length = d.G.n ∧ markSet d.M_W = V(d.H_drawn.graph) ∧
  (∀ b : Fin (claim13AT d.p), GM13.IsProperSubwallOf (d.H_sub b) d.H_drawn.toWall) ∧
  (∀ b₁ b₂ : Fin (claim13AT d.p), b₁ ≠ b₂ →
    claim13AR d.p ≤ GM13.wallSubgraphDist d.H_drawn (d.H_sub b₁).graph (d.H_sub b₂).graph) ∧
  (∀ b : Fin (claim13AT d.p),
    (candSubwall d.W b).verts = V((d.H_sub b).graph) ∧
    (candSubwall d.W b).perimeterVerts = V((d.H_sub b).perimeter) ∧
    (candSubwall d.W b).insideVerts = (d.H_sub b).insideVerts ∧
    (candSubwall d.W b).corner 0 = (d.H_sub b).corner 3 ∧
    (candSubwall d.W b).corner 1 = (d.H_sub b).corner 0 ∧
    (candSubwall d.W b).corner 2 = (d.H_sub b).corner 1 ∧
    (candSubwall d.W b).corner 3 = (d.H_sub b).corner 2)

/-! ## 3. `claim13AEmitInterior`: Emit One Flat Interior Subwall's Vortex-Free Disk Rendition -/

/-- Mark the strictly interior `h × h` subwall at `(r0 + 2, j0 + 2)`, read its 4 corners, run
`flatTestCore` at `curOut := mem[stateBuf + 0]` in `G_del`, write `[aIdx, r0 + 2, j0 + 2, curOut]`
into `outTbl[4 * flatCnt .. 4 * flatCnt + 3]`, store the updated bump pointer `v2` back into
`mem[stateBuf + 0]`, and return `flatCnt + 1`. -/
wram_def claim13AEmitInterior (markSubP cornersP flatCoreP : ℕ)
    (gDel, n, q, h, aIdx, r0, j0, flatCnt,
     oh, vh, ov, vv, bt, oDel, bDel, mSub, mPer, mIn, corBuf, outTbl, stateBuf) {
  rInt := r0 + 2
  jInt := j0 + 2
  tmp := markSubP(n, q, h, rInt, jInt, oh, vh, ov, vv, mSub, mPer, mIn)
  tmp := cornersP(q, h, rInt, jInt, bt, corBuf)
  c0 := mem[corBuf + 0]
  c1 := mem[corBuf + 1]
  c2 := mem[corBuf + 2]
  c3 := mem[corBuf + 3]
  curOut := mem[stateBuf + 0]
  v2 := flatCoreP(gDel, oDel, bDel, mPer, mIn, c0, c1, c2, c3, curOut)
  base := 4 * flatCnt
  mem[outTbl + base] := aIdx
  base := base + 1
  mem[outTbl + base] := rInt
  base := base + 1
  mem[outTbl + base] := jInt
  base := base + 1
  mem[outTbl + base] := curOut
  mem[stateBuf + 0] := v2
  res := flatCnt + 1
  return res
}

def claim13AEmitInteriorCost (C_disk n m : ℕ) : ℕ :=
  markSubwallMasksCost n m + readSubwallCornersCost + flatTestCoreBudgetNM C_disk n m + 200

/-- Specification of `claim13AEmitInterior`. -/
def claim13AEmitInteriorSpec (w C_disk : ℕ) :
    Spec (Σ (d : FlatScanData), FlatScanPtrs × Fin (claim13AT d.p) × ℕ × ℕ × ℕ × ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨d, pt, a, flatCnt, curOut, rem, j0_v, M_sub, M_per, M_in, corBuf, outTbl⟩ args =>
    let Q := claim13AHeight d.p d.h
    let G_del := deleteVertsGraph d.G d.Z
    ⌜args = [pt.gDel, d.G.n, Q, d.h, a.1, claim13AR0 d.p d.h a.1, j0_v, flatCnt,
        pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.oDel, pt.bDel,
        pt.mSub, pt.mPer, pt.mIn, pt.corBuf, pt.outTbl, pt.stateBuf] ∧
      j0_v = claim13AJ0 d.p d.h ∧
      FlatScanDataValid d ∧ FlatScanPtrsFit w d pt ∧
      flatCnt < d.p * d.p ∧
      (∃ hdz : Disjoint (candSubwall d.W a).verts (d.Z : Set ℕ),
        ((candSubwall d.W a).toDeleteVerts hdz).IsFlat) ∧
      flatTestCoreBudgetNM C_disk d.G.n d.G.m ≤ rem ∧
      curOut + rem < 2 ^ w ∧
      M_sub.length = d.G.n ∧ M_per.length = d.G.n ∧ M_in.length = d.G.n ∧
      corBuf.length = 4 ∧ outTbl.length = 4 * (d.p * d.p)⌝ *
    Assn.list pt.gDel G_del.encode *
    Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts d.W) *
    Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts d.W) *
    Assn.list pt.bt (wallBranchTable d.W) *
    Assn.adj pt.oDel pt.bDel d.G.n (incNbrList G_del) *
    Assn.list pt.mSub M_sub * Assn.list pt.mPer M_per * Assn.list pt.mIn M_in *
    Assn.list pt.corBuf corBuf * Assn.list pt.outTbl outTbl *
    (pt.stateBuf ↦ curOut) * Assn.free curOut rem
  post := fun ⟨d, pt, a, flatCnt, curOut, rem, j0_v, _M_sub, _M_per, _M_in, _corBuf, outTbl⟩ args res =>
    let Q := claim13AHeight d.p d.h
    let G_del := deleteVertsGraph d.G d.Z
    ⨆ (v2 : ℕ) (rem2 : ℕ) (slot : FlatRendSlot)
      (M_sub' : List ℕ) (M_per' : List ℕ) (M_in' : List ℕ) (corBuf' : List ℕ) (outTbl' : List ℕ),
      ⌜args = [pt.gDel, d.G.n, Q, d.h, a.1, claim13AR0 d.p d.h a.1, j0_v, flatCnt,
          pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.oDel, pt.bDel,
          pt.mSub, pt.mPer, pt.mIn, pt.corBuf, pt.outTbl, pt.stateBuf] ∧
        res = flatCnt + 1 ∧
        slot.slotPtr = curOut ∧ slot.endPtr = v2 ∧
        v2 ≤ curOut + flatTestCoreBudgetNM C_disk d.G.n d.G.m ∧
        v2 + rem2 ≤ curOut + rem ∧
        rem - flatTestCoreBudgetNM C_disk d.G.n d.G.m ≤ rem2 ∧
        M_sub'.length = d.G.n ∧ M_per'.length = d.G.n ∧ M_in'.length = d.G.n ∧
        corBuf'.length = 4 ∧ outTbl'.length = 4 * (d.p * d.p) ∧
        outTbl' = (((outTbl.set (4 * flatCnt) a.1).set (4 * flatCnt + 1) (claim13AR0 d.p d.h a.1 + 2)).set
          (4 * flatCnt + 2) (claim13AJ0 d.p d.h + 2)).set (4 * flatCnt + 3) curOut ∧
        (∃ hdz_int : Disjoint (candSubwallInterior d.hh d.W a).verts (d.Z : Set ℕ),
          FlatRendSlotValid w C_disk d.hh d.W d.Z a hdz_int slot)⌝ *
      Assn.list pt.gDel G_del.encode *
      Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts d.W) *
      Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts d.W) *
      Assn.list pt.bt (wallBranchTable d.W) *
      Assn.adj pt.oDel pt.bDel d.G.n (incNbrList G_del) *
      Assn.list pt.mSub M_sub' * Assn.list pt.mPer M_per' * Assn.list pt.mIn M_in' *
      Assn.list pt.corBuf corBuf' * Assn.list pt.outTbl outTbl' *
      (pt.stateBuf ↦ v2) * flatRenditionAssn G_del slot * Assn.free v2 rem2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem claim13AEmitInterior_meets {w C_disk : ℕ} {prog : Program}
    {f markSubP cornersP flatCoreP : ℕ}
    (hproc : prog.procs[f]? = some (claim13AEmitInterior markSubP cornersP flatCoreP))
    (hmark : Meets w prog markSubP ((markSubwallArgSpec w).withCost fun a _ =>
      markSubwallMasksCost a.G.n a.G.m))
    (hcor : Meets w prog cornersP ((readSubwallCornersSpec w).withCost fun _ _ =>
      readSubwallCornersCost))
    (hcore : Meets w prog flatCoreP (flatTestCoreSpec w C_disk)) :
    Meets w prog f ((claim13AEmitInteriorSpec w C_disk).withCost fun x _ =>
      claim13AEmitInteriorCost C_disk x.1.G.n x.1.G.m) := by
  sep_enter ⟨d, pt, a, flatCnt, curOut, rem, j0_v, M_sub, M_per, M_in, corBuf, outTbl⟩
    with hj0_eq hD hFit hfc_lt hflatEx hrem_ge hcur_fit hMS hMP hMI hCor hOT
  rcases d with ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩
  dsimp only [FlatScanDataValid, FlatScanPtrsFit] at *
  rcases hFit with ⟨hgDel, hoh, hvh, hov, hvv, hbt, hoOff, hbOff, hoDel, hbDel,
    hmW, hpMz, hmSub, hmPer, hmIn, hmTgt, hwork, hpPath, hcorFit, hotFit, hstFit,
    ht_w, hQ_w, h4p2_w, hw4⟩
  rcases hflatEx with ⟨hdz_mid, hflat_mid⟩
  let Q := claim13AHeight p h
  let G_del := deleteVertsGraph G Z
  have hQ3 : 3 ≤ Q := claim13AHeight_ge_three p h
  have h2Q_w : 2 * Q < 2 ^ w := by
    have : 1 * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
    dsimp only [Q] at this ⊢; wr_omega
  have hGdel_val : G_del.IsValid := fun e he => hG e (List.mem_filter.mp he).1
  have hGdel_n : G_del.n = G.n := rfl
  have hr0_le : claim13AR0 p h a.1 + (2 * h + 3) ≤ Q := claim13AR0_add_le p h a.1 a.2
  have hj0_le : claim13AJ0 p h + 2 * (2 * h + 3) ≤ 2 * Q := claim13AJ0_add_le p h
  have hpar_int : (claim13AR0 p h a.1 + 2) % 2 = (claim13AJ0 p h + 2) % 2 := by
    have := claim13AR0_j0_parity p h a.1; wr_omega
  have hrInt_le : claim13AR0 p h a.1 + 2 + h ≤ Q := by wr_omega
  have hjInt_le : claim13AJ0 p h + 2 + 2 * h ≤ 2 * Q := by wr_omega
  have hnc_int := candSubwallInterior_nc hh a.2
  have hrInt_w : claim13AR0 p h a.1 + 2 < 2 ^ w := by wr_omega
  have hjInt_w : j0_v + 2 < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hBdel_le : flatTestCoreBudget C_disk G_del ≤ flatTestCoreBudgetNM C_disk G.n G.m :=
    flatTestCoreBudget_deleteVerts_le C_disk G Z
  wr_set remAfter := rem - flatTestCoreBudget C_disk G_del
  have hrem_eq : rem = flatTestCoreBudget C_disk G_del + remAfter := by dsimp [remAfter]; wr_omega
  sep_step -- rInt := r0 + 2
  sep_step -- jInt := j0 + 2
  rw [hj0_eq] at hjInt_w ⊢
  sep_step from (⟨G, Q, W, h, claim13AR0 p h a.1 + 2, claim13AJ0 p h + 2, M_sub, M_per, M_in⟩ : MarkSubwallArg)
  sep_step from (⟨G, Q, W, h, claim13AR0 p h a.1 + 2, claim13AJ0 p h + 2,
      by wr_omega, hpar_int, hrInt_le, hjInt_le, hnc_int, corBuf⟩ : ReadCornersArg)
  let W_int : Wall G h h := candSubwallInterior hh W a
  have hdz_int : Disjoint W_int.verts (Z : Set ℕ) :=
    hdz_mid.mono_left (candSubwallInterior_isProper_cand hh W a).toIsProperSubwall.verts_subset
  let W_int_del : Wall G_del h h := W_int.toDeleteVerts hdz_int
  have hflat_int : W_int_del.IsFlat := candSubwallInterior_toDeleteVerts_isFlat hG hh W Z a hdz_mid hflat_mid
  have hper_eq : markSet (subwallPerMask W h (claim13AR0 p h a.1 + 2) (claim13AJ0 p h + 2)) =
      W_int_del.perimeterVerts := by
    rw [W_int.toDeleteVerts_perimeterVerts hdz_int (by wr_omega) (by wr_omega)]
    exact markSet_subwallPerMask W (by wr_omega) hpar_int hrInt_le hjInt_le hnc_int
  have hin_eq : markSet (subwallInMask W h (claim13AR0 p h a.1 + 2) (claim13AJ0 p h + 2)) =
      W_int_del.insideVerts := by
    dsimp only [W_int_del]; unfold Wall.insideVerts
    rw [W_int.toDeleteVerts_verts hdz_int, W_int.toDeleteVerts_perimeterVerts hdz_int (by wr_omega) (by wr_omega)]
    exact markSet_subwallInMask W (by wr_omega) hpar_int hrInt_le hjInt_le hnc_int
  have hcor_del : ∀ k : Fin 4, W_int.corner k = W_int_del.corner k := fun k =>
    (W_int.toDeleteVerts_corner hdz_int k).symm
  have hper_len : (subwallPerMask W h (claim13AR0 p h a.1 + 2) (claim13AJ0 p h + 2)).length = G_del.n :=
    length_subwallPerMask W _ _ _
  have hin_len : (subwallInMask W h (claim13AR0 p h a.1 + 2) (claim13AJ0 p h + 2)).length = G_del.n :=
    length_subwallInMask W _ _ _
  have hsub_len : (subwallSubMask W h (claim13AR0 p h a.1 + 2) (claim13AJ0 p h + 2)).length = G.n :=
    length_subwallSubMask W _ _ _
  sep_step -- c0 := mem[corBuf + 0]
  sep_step -- c1 := mem[corBuf + 1]
  sep_step -- c2 := mem[corBuf + 2]
  sep_step -- c3 := mem[corBuf + 3]
  sep_step -- curOut := mem[stateBuf + 0]
  sep_apply (congrArg (Assn.free curOut) hrem_eq)
  have hcor0 : c0 = W_int_del.corner 0 := by rw [← hcor_del 0]; exact hc0
  have hcor1 : c1 = W_int_del.corner 1 := by rw [← hcor_del 1]; exact hc1
  have hcor2 : c2 = W_int_del.corner 2 := by rw [← hcor_del 2]; exact hc2
  have hcor3 : c3 = W_int_del.corner 3 := by rw [← hcor_del 3]; exact hc3
  subst hcor0 hcor1 hcor2 hcor3
  sep_step from ⟨G_del, h, h, W_int_del,
      subwallPerMask W h (claim13AR0 p h a.1 + 2) (claim13AJ0 p h + 2),
      subwallInMask W h (claim13AR0 p h a.1 + 2) (claim13AJ0 p h + 2), remAfter⟩
    with hov_ge hoe_ge hout_ge hv2_ge hv2_le hFT
  -- Since `W_int_del.IsFlat`, `res` MUST be `some R`!
  have hflag1 : diskFlag res = 1 := hFT.2.2.2.2.1.mpr hflat_int
  cases res with
  | none => simp [diskFlag] at hflag1
  | some R_int =>
    let newSlot : FlatRendSlot := ⟨a.1, curOut, v2, ovPtr, oePtr, outPtr, M_comp, B, R_int⟩
    have hrend_eq :
        (curOut ↦ diskFlag (some R_int)) * (curOut + 1 ↦ outPtr) *
        (curOut + 2 ↦ (diskWords (some R_int)).length) *
        (curOut + 3 ↦ ovPtr) * (curOut + 4 ↦ (inducedOrigV G_del M_comp).length) *
        (curOut + 5 ↦ oePtr) * (curOut + 6 ↦ (inducedOrigE G_del M_comp).length) *
        Assn.block (curOut + 7) (ovPtr - (curOut + 7)) *
        Assn.list ovPtr (inducedOrigV G_del M_comp) *
        Assn.block (ovPtr + (inducedOrigV G_del M_comp).length)
          (oePtr - (ovPtr + (inducedOrigV G_del M_comp).length)) *
        Assn.list oePtr (inducedOrigE G_del M_comp) *
        Assn.block (oePtr + (inducedOrigE G_del M_comp).length)
          (outPtr - (oePtr + (inducedOrigE G_del M_comp).length)) *
        Assn.list outPtr (diskWords (some R_int)) *
        Assn.block (outPtr + (diskWords (some R_int)).length)
          (v2 - (outPtr + (diskWords (some R_int)).length)) =
        flatRenditionAssn G_del newSlot := rfl
    sep_apply hrend_eq
    have h4fc : 4 * flatCnt + 3 < 4 * (p * p) := by wr_omega
    have h4fc_w : 4 * flatCnt < 2 ^ w := by wr_omega
    have h4fc1_w : 4 * flatCnt + 1 < 2 ^ w := by wr_omega
    have h4fc2_w : 4 * flatCnt + 2 < 2 ^ w := by wr_omega
    have h4fc3_w : 4 * flatCnt + 3 < 2 ^ w := by wr_omega
    have hbase0 : pt.outTbl + 4 * flatCnt < 2 ^ w := by wr_omega
    have hbase1 : pt.outTbl + (4 * flatCnt + 1) < 2 ^ w := by wr_omega
    have hbase2 : pt.outTbl + (4 * flatCnt + 2) < 2 ^ w := by wr_omega
    have hbase3 : pt.outTbl + (4 * flatCnt + 3) < 2 ^ w := by wr_omega
    have hfc1_w : flatCnt + 1 < 2 ^ w := by wr_omega
    sep_step -- base := 4 * flatCnt
    sep_step -- mem[outTbl + base] := aIdx
    sep_step -- base := base + 1
    sep_step -- mem[outTbl + base] := rInt
    sep_step -- base := base + 1
    sep_step -- mem[outTbl + base] := jInt
    sep_step -- base := base + 1
    sep_step -- mem[outTbl + base] := curOut
    sep_step -- mem[stateBuf + 0] := v2
    sep_step -- res := flatCnt + 1
    have hslotVal : ∃ hdz : Disjoint (candSubwallInterior hh W a).verts (Z : Set ℕ),
        FlatRendSlotValid w C_disk hh W Z a hdz newSlot :=
      ⟨hdz_int, rfl, hov_ge, hoe_ge, hout_ge, hv2_ge,
        show v2 ≤ curOut + flatTestCoreBudgetNM C_disk G.n G.m by wr_omega,
        show v2 < 2 ^ w by wr_omega, hFT⟩
    have hv2_rem : v2 + remAfter ≤ curOut + rem := by wr_omega
    have hrem2_ge : rem - flatTestCoreBudgetNM C_disk G.n G.m ≤ remAfter := by wr_omega
    have hBdel_z : (flatTestCoreBudget C_disk G_del : ℤ) ≤
        (flatTestCoreBudgetNM C_disk G.n G.m : ℤ) := by exact_mod_cast hBdel_le
    have htot_e : (claim13AEmitInteriorCost C_disk G.n G.m : ℤ) =
        (markSubwallMasksCost G.n G.m : ℤ) + (readSubwallCornersCost : ℤ) +
        (flatTestCoreBudgetNM C_disk G.n G.m : ℤ) + 200 := by
      unfold claim13AEmitInteriorCost; push_cast; ring
    clear hD hmark hcor hcore hflat_mid hflat_int hFT hper_eq hin_eq hcor_del
    sep_run

/-! ## 4. `claim13AFlatTestAndEmit`: Flatness Test and Interior Rendition Emission -/

/-- Given a dividing candidate `(2h + 3) × (2h + 3)` subwall `aIdx` disjoint from `Z` whose
masks are already in `mSub, mPer, mIn`, test its flatness in `G_del = G - Z` via `flatCoreP`,
and if flat, emit its interior `h × h` subwall's live disk rendition via `emitIntP`.
Returns updated `flatCnt`. -/
wram_def claim13AFlatTestAndEmit (cornersP flatCoreP emitIntP : ℕ)
    (gDel, n, q, h, aIdx, r0, j0, flatCnt,
     oh, vh, ov, vv, bt, oDel, bDel, mSub, mPer, mIn, corBuf, outTbl, stateBuf) {
  hp := h + h + 3
  tmp := cornersP(q, hp, r0, j0, bt, corBuf)
  c0 := mem[corBuf + 0]
  c1 := mem[corBuf + 1]
  c2 := mem[corBuf + 2]
  c3 := mem[corBuf + 3]
  curOut := mem[stateBuf + 0]
  v1 := flatCoreP(gDel, oDel, bDel, mPer, mIn, c0, c1, c2, c3, curOut)
  isFlat := mem[curOut]
  mem[stateBuf + 0] := v1
  if isFlat {
    fc2 := emitIntP(gDel, n, q, h, aIdx, r0, j0, flatCnt,
      oh, vh, ov, vv, bt, oDel, bDel, mSub, mPer, mIn, corBuf, outTbl, stateBuf)
    return fc2
  } else {
    return flatCnt
  }
}

def claim13AFlatTestAndEmitCost (C_disk n m : ℕ) : ℕ :=
  readSubwallCornersCost + flatTestCoreBudgetNM C_disk n m +
  claim13AEmitInteriorCost C_disk n m + 250

/-- Specification of `claim13AFlatTestAndEmit`. -/
def claim13AFlatTestAndEmitSpec (w C_disk : ℕ) :
    Spec (Σ (d : FlatScanData), FlatScanPtrs × Fin (claim13AT d.p) × ℕ × ℕ × ℕ × ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨d, pt, a, flatCnt, curOut, rem, j0_v, M_sub, M_per, M_in, corBuf, outTbl⟩ args =>
    let Q := claim13AHeight d.p d.h
    let G_del := deleteVertsGraph d.G d.Z
    ⌜args = [pt.gDel, d.G.n, Q, d.h, a.1, claim13AR0 d.p d.h a.1, j0_v, flatCnt,
        pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.oDel, pt.bDel,
        pt.mSub, pt.mPer, pt.mIn, pt.corBuf, pt.outTbl, pt.stateBuf] ∧
      j0_v = claim13AJ0 d.p d.h ∧
      FlatScanDataValid d ∧ FlatScanPtrsFit w d pt ∧
      flatCnt < d.p * d.p ∧
      Disjoint (candSubwall d.W a).verts (d.Z : Set ℕ) ∧
      markSet M_per = (candSubwall d.W a).perimeterVerts ∧
      markSet M_in = (candSubwall d.W a).insideVerts ∧
      2 * flatTestCoreBudgetNM C_disk d.G.n d.G.m ≤ rem ∧
      curOut + rem < 2 ^ w ∧
      M_sub.length = d.G.n ∧ M_per.length = d.G.n ∧ M_in.length = d.G.n ∧
      corBuf.length = 4 ∧ outTbl.length = 4 * (d.p * d.p)⌝ *
    Assn.list pt.gDel G_del.encode *
    Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts d.W) *
    Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts d.W) *
    Assn.list pt.bt (wallBranchTable d.W) *
    Assn.adj pt.oDel pt.bDel d.G.n (incNbrList G_del) *
    Assn.list pt.mSub M_sub * Assn.list pt.mPer M_per * Assn.list pt.mIn M_in *
    Assn.list pt.corBuf corBuf * Assn.list pt.outTbl outTbl *
    (pt.stateBuf ↦ curOut) * Assn.free curOut rem
  post := fun ⟨d, pt, a, flatCnt, curOut, rem, j0_v, _M_sub, _M_per, _M_in, _corBuf, outTbl⟩ args flatCnt' =>
    let Q := claim13AHeight d.p d.h
    let G_del := deleteVertsGraph d.G d.Z
    ⨆ (curOut' : ℕ) (rem' : ℕ) (newSlots : List FlatRendSlot)
      (M_sub' : List ℕ) (M_per' : List ℕ) (M_in' : List ℕ)
      (corBuf' : List ℕ) (outTbl' : List ℕ),
      ⌜args = [pt.gDel, d.G.n, Q, d.h, a.1, claim13AR0 d.p d.h a.1, j0_v, flatCnt,
          pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.oDel, pt.bDel,
          pt.mSub, pt.mPer, pt.mIn, pt.corBuf, pt.outTbl, pt.stateBuf] ∧
        (flatCnt' = flatCnt ∨ flatCnt' = flatCnt + 1) ∧
        curOut' + rem' ≤ curOut + rem ∧
        M_sub'.length = d.G.n ∧ M_per'.length = d.G.n ∧ M_in'.length = d.G.n ∧
        corBuf'.length = 4 ∧ outTbl'.length = 4 * (d.p * d.p) ∧
        (flatCnt' = flatCnt →
          newSlots = [] ∧ outTbl' = outTbl ∧
          rem - flatTestCoreBudgetNM C_disk d.G.n d.G.m ≤ rem' ∧
          ∀ hdz : Disjoint (candSubwall d.W a).verts (d.Z : Set ℕ),
            ¬ ((candSubwall d.W a).toDeleteVerts hdz).IsFlat) ∧
        (flatCnt' = flatCnt + 1 →
          rem - 2 * flatTestCoreBudgetNM C_disk d.G.n d.G.m ≤ rem' ∧
          (∃ hdz : Disjoint (candSubwall d.W a).verts (d.Z : Set ℕ),
            ((candSubwall d.W a).toDeleteVerts hdz).IsFlat) ∧
          ∃ (s : FlatRendSlot) (hdz_int : Disjoint (candSubwallInterior d.hh d.W a).verts (d.Z : Set ℕ)),
            newSlots = [s] ∧
            FlatRendSlotValid w C_disk d.hh d.W d.Z a hdz_int s ∧
            outTbl' = (((outTbl.set (4 * flatCnt) a.1).set (4 * flatCnt + 1) (claim13AR0 d.p d.h a.1 + 2)).set
              (4 * flatCnt + 2) (claim13AJ0 d.p d.h + 2)).set (4 * flatCnt + 3) s.slotPtr)⌝ *
      Assn.list pt.gDel G_del.encode *
      Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts d.W) *
      Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts d.W) *
      Assn.list pt.bt (wallBranchTable d.W) *
      Assn.adj pt.oDel pt.bDel d.G.n (incNbrList G_del) *
      Assn.list pt.mSub M_sub' * Assn.list pt.mPer M_per' * Assn.list pt.mIn M_in' *
      Assn.list pt.corBuf corBuf' * Assn.list pt.outTbl outTbl' *
      (pt.stateBuf ↦ curOut') * flatRenditionsAssn G_del newSlots * Assn.free curOut' rem'

private lemma flatTestAndEmit_post_le {w C_disk : ℕ} {d : FlatScanData} {pt : FlatScanPtrs}
    {a : Fin (claim13AT d.p)} {flatCnt curOut rem j0_v : ℕ}
    {M_sub M_per M_in corBuf outTbl : List ℕ} {args : List ℕ} {flatCnt' : ℕ}
    (curOut' rem' : ℕ) (newSlots : List FlatRendSlot)
    (M_sub' M_per' M_in' corBuf' outTbl' : List ℕ)
    (hP : args = [pt.gDel, d.G.n, claim13AHeight d.p d.h, d.h, a.1, claim13AR0 d.p d.h a.1, j0_v, flatCnt,
          pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.oDel, pt.bDel,
          pt.mSub, pt.mPer, pt.mIn, pt.corBuf, pt.outTbl, pt.stateBuf] ∧
        (flatCnt' = flatCnt ∨ flatCnt' = flatCnt + 1) ∧
        curOut' + rem' ≤ curOut + rem ∧
        M_sub'.length = d.G.n ∧ M_per'.length = d.G.n ∧ M_in'.length = d.G.n ∧
        corBuf'.length = 4 ∧ outTbl'.length = 4 * (d.p * d.p) ∧
        (flatCnt' = flatCnt →
          newSlots = [] ∧ outTbl' = outTbl ∧
          rem - flatTestCoreBudgetNM C_disk d.G.n d.G.m ≤ rem' ∧
          ∀ hdz : Disjoint (candSubwall d.W a).verts (d.Z : Set ℕ),
            ¬ ((candSubwall d.W a).toDeleteVerts hdz).IsFlat) ∧
        (flatCnt' = flatCnt + 1 →
          rem - 2 * flatTestCoreBudgetNM C_disk d.G.n d.G.m ≤ rem' ∧
          (∃ hdz : Disjoint (candSubwall d.W a).verts (d.Z : Set ℕ),
            ((candSubwall d.W a).toDeleteVerts hdz).IsFlat) ∧
          ∃ (s : FlatRendSlot) (hdz_int : Disjoint (candSubwallInterior d.hh d.W a).verts (d.Z : Set ℕ)),
            newSlots = [s] ∧
            FlatRendSlotValid w C_disk d.hh d.W d.Z a hdz_int s ∧
            outTbl' = (((outTbl.set (4 * flatCnt) a.1).set (4 * flatCnt + 1) (claim13AR0 d.p d.h a.1 + 2)).set
              (4 * flatCnt + 2) (claim13AJ0 d.p d.h + 2)).set (4 * flatCnt + 3) s.slotPtr))
    {A : Assn}
    (hA : A ≤
      (Assn.list pt.gDel (deleteVertsGraph d.G d.Z).encode *
        Assn.adj pt.oh pt.vh (claim13AHeight d.p d.h * (2 * claim13AHeight d.p d.h - 1)) (wallHorizVerts d.W) *
        Assn.adj pt.ov pt.vv ((claim13AHeight d.p d.h - 1) * (2 * claim13AHeight d.p d.h)) (wallVertVerts d.W) *
        Assn.list pt.bt (wallBranchTable d.W) *
        Assn.adj pt.oDel pt.bDel d.G.n (incNbrList (deleteVertsGraph d.G d.Z)) *
        Assn.list pt.mSub M_sub' * Assn.list pt.mPer M_per' * Assn.list pt.mIn M_in' *
        Assn.list pt.corBuf corBuf' * Assn.list pt.outTbl outTbl' *
        (pt.stateBuf ↦ curOut') * flatRenditionsAssn (deleteVertsGraph d.G d.Z) newSlots *
        Assn.free curOut' rem') * Assn.gc) :
    A ≤ (claim13AFlatTestAndEmitSpec w C_disk).post
        ⟨d, pt, a, flatCnt, curOut, rem, j0_v, M_sub, M_per, M_in, corBuf, outTbl⟩
        args flatCnt' * Assn.gc := by
  dsimp only [claim13AFlatTestAndEmitSpec]
  refine hA.trans (Assn.mul_le_mul_of_le ?_ le_rfl)
  refine Assn.le_iSup_of curOut' (Assn.le_iSup_of rem' (Assn.le_iSup_of newSlots
    (Assn.le_iSup_of M_sub' (Assn.le_iSup_of M_per' (Assn.le_iSup_of M_in'
      (Assn.le_iSup_of corBuf' (Assn.le_iSup_of outTbl' ?_)))))))
  exact (Assn.le_pure_mul hP le_rfl).trans (by simp only [mul_assoc]; exact le_rfl)

private lemma se_hide_post_fs {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem claim13AFlatTestAndEmit_meets {w C_disk : ℕ} {prog : Program}
    {f cornersP flatCoreP emitIntP : ℕ}
    (hproc : prog.procs[f]? = some (claim13AFlatTestAndEmit cornersP flatCoreP emitIntP))
    (hcor : Meets w prog cornersP ((readSubwallCornersSpec w).withCost fun _ _ => readSubwallCornersCost))
    (hcore : Meets w prog flatCoreP (flatTestCoreSpec w C_disk))
    (hemit : Meets w prog emitIntP ((claim13AEmitInteriorSpec w C_disk).withCost fun x _ =>
      claim13AEmitInteriorCost C_disk x.1.G.n x.1.G.m)) :
    Meets w prog f ((claim13AFlatTestAndEmitSpec w C_disk).withCost fun x _ =>
      claim13AFlatTestAndEmitCost C_disk x.1.G.n x.1.G.m) := by
  sep_enter ⟨d, pt, a, flatCnt, curOut, rem, j0_v, M_sub, M_per, M_in, corBuf, outTbl⟩
    with hj0_eq hD hFit hfc_lt hdz_cand hMper_set hMin_set hrem_ge hcur_fit hMS hMP hMI hCor hOT
  rcases d with ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩
  dsimp only at *
  dsimp only [FlatScanDataValid, FlatScanPtrsFit] at hD hFit
  have hD_full : FlatScanDataValid ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩ := hD
  have hFit_full : FlatScanPtrsFit w ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩ pt := hFit
  rcases hFit with ⟨hgDel, hoh, hvh, hov, hvv, hbt, hoOff, hbOff, hoDel, hbDel,
    hmW, hpMz, hmSub, hmPer, hmIn, hmTgt, hwork, hpPath, hcorFit, hotFit, hstFit,
    ht_w, hQ_w, h4p2_w, hw4⟩
  let Q := claim13AHeight p h
  let G_del := deleteVertsGraph G Z
  have hGdel_val : G_del.IsValid := fun e he => hG e (List.mem_filter.mp he).1
  have hBdel_le : flatTestCoreBudget C_disk G_del ≤ flatTestCoreBudgetNM C_disk G.n G.m :=
    flatTestCoreBudget_deleteVerts_le C_disk G Z
  have hBdel_z : (flatTestCoreBudget C_disk G_del : ℤ) ≤
      (flatTestCoreBudgetNM C_disk G.n G.m : ℤ) := by exact_mod_cast hBdel_le
  have hnn_emit : (0 : ℤ) ≤ (claim13AEmitInteriorCost C_disk G.n G.m : ℤ) := Nat.cast_nonneg _
  have htot : (claim13AFlatTestAndEmitCost C_disk G.n G.m : ℤ) =
      (readSubwallCornersCost : ℤ) + (flatTestCoreBudgetNM C_disk G.n G.m : ℤ) +
      (claim13AEmitInteriorCost C_disk G.n G.m : ℤ) + 250 := by
    unfold claim13AFlatTestAndEmitCost; push_cast; ring
  have hr0_le : claim13AR0 p h a.1 + (2 * h + 3) ≤ Q := claim13AR0_add_le p h a.1 a.2
  have hj0_le : claim13AJ0 p h + 2 * (2 * h + 3) ≤ 2 * Q := claim13AJ0_add_le p h
  have hpar_cand := claim13AR0_j0_parity p h a.1
  have hnc_cand := candSubwall_nc (h := h) a.2
  have h2h3_w : h + h + 3 < 2 ^ w := by wr_omega
  subst hj0_eq
  apply se_hide_post_fs
  intro Q_post hQ_post
  have hQ_hide : Q_post = _ ∧ True := ⟨hQ_post, trivial⟩
  clear hQ_post
  sep_step -- hp := h + h + 3
  have hhp_eq : h + h + 3 = 2 * h + 3 := by wr_omega
  rw [hhp_eq] at hhp; subst hhp
  sep_step from (⟨G, Q, W, 2 * h + 3, claim13AR0 p h a.1, claim13AJ0 p h,
      by wr_omega, hpar_cand, hr0_le, hj0_le, hnc_cand, corBuf⟩ : ReadCornersArg)
  let W_cand_del : Wall G_del (2 * h + 3) (2 * h + 3) := (candSubwall W a).toDeleteVerts hdz_cand
  have hcor_cand : ∀ k : Fin 4, (candSubwall W a).corner k = W_cand_del.corner k := fun k =>
    ((candSubwall W a).toDeleteVerts_corner hdz_cand k).symm
  have hMP_del : markSet M_per = W_cand_del.perimeterVerts := by
    rw [hMper_set, (candSubwall W a).toDeleteVerts_perimeterVerts hdz_cand (by wr_omega) (by wr_omega)]
  have hMI_del : markSet M_in = W_cand_del.insideVerts := by
    dsimp only [W_cand_del]; unfold Wall.insideVerts
    rw [(candSubwall W a).toDeleteVerts_verts hdz_cand,
        (candSubwall W a).toDeleteVerts_perimeterVerts hdz_cand (by wr_omega) (by wr_omega)]
    exact hMin_set
  sep_step -- c0
  sep_step -- c1
  sep_step -- c2
  sep_step -- c3
  sep_step -- curOut := mem[stateBuf + 0]
  wr_set rem1 := rem - flatTestCoreBudget C_disk G_del
  have hrem_split1 : rem = flatTestCoreBudget C_disk G_del + rem1 := by dsimp only [rem1]; wr_omega
  sep_apply (congrArg (Assn.free curOut) hrem_split1)
  have hadj_del_eq : Assn.adj pt.oDel pt.bDel G.n (incNbrList G_del) =
      Assn.adj pt.oDel pt.bDel G_del.n (incNbrList G_del) := rfl
  sep_apply hadj_del_eq
  have hcor0' : c0 = W_cand_del.corner 0 := by rw [← hcor_cand 0]; exact hc0
  have hcor1' : c1 = W_cand_del.corner 1 := by rw [← hcor_cand 1]; exact hc1
  have hcor2' : c2 = W_cand_del.corner 2 := by rw [← hcor_cand 2]; exact hc2
  have hcor3' : c3 = W_cand_del.corner 3 := by rw [← hcor_cand 3]; exact hc3
  subst hcor0' hcor1' hcor2' hcor3'
  have hMP_del_len : M_per.length = G_del.n := hMP
  have hMI_del_len : M_in.length = G_del.n := hMI
  sep_step from ⟨G_del, 2 * h + 3, 2 * h + 3, W_cand_del, M_per, M_in, rem1⟩
    with hov1 hoe1 hout1 hv1_ge hv1_le hFT1
  sep_apply hadj_del_eq.symm
  sep_step -- isFlat := mem[curOut]
  sep_step -- mem[stateBuf + 0] := v1
  sep_step -- if isFlat
  · -- `isFlat ≠ 0`: flat! Call `emitIntP`!
    have hflag1 : diskFlag res = 1 := by
      cases res <;> simp [diskFlag] at hcond ⊢
    have hflat_cand : W_cand_del.IsFlat := hFT1.2.2.2.2.1.mp hflag1
    have hrem1_ge : flatTestCoreBudgetNM C_disk G.n G.m ≤ rem1 := by dsimp only [rem1]; wr_omega
    have hv1_fit : v1 + rem1 < 2 ^ w := by dsimp only [rem1] at *; wr_omega
    have hcor4_len : [(candSubwall W a).corner 0, (candSubwall W a).corner 1,
        (candSubwall W a).corner 2, (candSubwall W a).corner 3].length = 4 := rfl
    sep_step from ⟨⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩,
        pt, a, flatCnt, v1, rem1, claim13AJ0 p h, M_sub, M_per, M_in,
        [(candSubwall W a).corner 0, (candSubwall W a).corner 1,
         (candSubwall W a).corner 2, (candSubwall W a).corner 3], outTbl⟩
      with hsl_ptr hsl_end hv2_le hv2_rem hrem2_ge hMS2 hMP2 hMI2 hCor2 hOT2 hOT2_eq hsl_val
    have hrend_single : flatRenditionAssn G_del slot = flatRenditionsAssn (deleteVertsGraph G Z) [slot] := by
      simp [flatRenditionsAssn, G_del]
    sep_apply hrend_single
    have hv2_rem_orig : v2 + rem2 ≤ curOut + rem := by wr_omega
    have hrem2_orig : rem - 2 * flatTestCoreBudgetNM C_disk G.n G.m ≤ rem2 := by wr_omega
    have hinc_imp : flatCnt + 1 = flatCnt + 1 →
        rem - 2 * flatTestCoreBudgetNM C_disk G.n G.m ≤ rem2 ∧
        (∃ hdz : Disjoint (candSubwall W a).verts (Z : Set ℕ),
          ((candSubwall W a).toDeleteVerts hdz).IsFlat) ∧
        ∃ (s : FlatRendSlot) (hdz_int : Disjoint (candSubwallInterior hh W a).verts (Z : Set ℕ)),
          [slot] = [s] ∧ FlatRendSlotValid w C_disk hh W Z a hdz_int s ∧
          outTbl' = (((outTbl.set (4 * flatCnt) a.1).set (4 * flatCnt + 1) (claim13AR0 p h a.1 + 2)).set
            (4 * flatCnt + 2) (claim13AJ0 p h + 2)).set (4 * flatCnt + 3) s.slotPtr := by
      intro _
      rcases hsl_val with ⟨hdz_i, hval_i⟩
      exact ⟨hrem2_orig, ⟨hdz_cand, hflat_cand⟩, slot, hdz_i, rfl, hval_i, hsl_ptr.symm ▸ hOT2_eq⟩
    clear hD_full hFit_full hD hcor hcore hemit hFT1 hMper_set hMin_set hMP_del hMI_del hcor_cand
    rw [hQ_hide.1]; clear hQ_hide
    refine SE.ret (v := flatCnt + 1) (EvalsTo.reg _) (by rfl : (((Expr.reg _).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    dsimp only [Spec.withCost, Outcome.value]
    refine flatTestAndEmit_post_le (d := ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩)
      v2 rem2 [slot] M_sub' M_per' M_in' corBuf' outTbl'
      ⟨rfl, Or.inr rfl, hv2_rem_orig, hMS2, hMP2, hMI2, hCor2, hOT2, fun h => by wr_omega, hinc_imp⟩ ?_
    simp only [List.prod_cons, List.prod_nil, mul_one]
    sep_entail
    exact ⟨hdz_cand, hflat_cand⟩
  · -- `isFlat = 0`: NOT flat!
    have hflag0 : diskFlag res = 0 := by
      cases res <;> simp [diskFlag] at hcond ⊢
    have hnflat_cand : ¬ W_cand_del.IsFlat := hFT1.2.2.2.2.2.mp hflag0
    have hv1_rem_orig : v1 + rem1 ≤ curOut + rem := by wr_omega
    have hrem1_orig : rem - flatTestCoreBudgetNM C_disk G.n G.m ≤ rem1 := by wr_omega
    have hstay_imp : flatCnt = flatCnt →
        ([] : List FlatRendSlot) = [] ∧ outTbl = outTbl ∧
        rem - flatTestCoreBudgetNM C_disk G.n G.m ≤ rem1 ∧
        ∀ hdz : Disjoint (candSubwall W a).verts (Z : Set ℕ),
          ¬ ((candSubwall W a).toDeleteVerts hdz).IsFlat :=
      fun _ => ⟨rfl, rfl, hrem1_orig, fun _ => hnflat_cand⟩
    clear hD_full hFit_full hD hcor hcore hemit hFT1 hMper_set hMin_set hMP_del hMI_del hcor_cand
    rw [hQ_hide.1]; clear hQ_hide
    refine SE.ret (v := flatCnt) (EvalsTo.reg _) (by rfl : (((Expr.reg _).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    dsimp only [Spec.withCost, Outcome.value]
    refine flatTestAndEmit_post_le (d := ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩)
      v1 rem1 ([] : List FlatRendSlot) M_sub M_per M_in
      [(candSubwall W a).corner 0, (candSubwall W a).corner 1,
       (candSubwall W a).corner 2, (candSubwall W a).corner 3] outTbl
      ⟨rfl, Or.inl rfl, hv1_rem_orig, hMS, hMP, hMI, rfl, hOT, hstay_imp, fun h => by wr_omega⟩ ?_
    simp only [flatRenditionsAssn, mul_one, List.prod_cons, List.prod_nil]
    sep_entail

/-! ## 5. `claim13AFlatScanStep`: Process One Candidate Subwall `aIdx` -/

/-- Process one candidate `(2h + 3) × (2h + 3)` subwall `aIdx`: if `flatCnt < p2`, check
disjointness from `Z`, dividingness in `G'`, and (via `testAndEmitP`) flatness in `G_del` and
interior `h × h` disk rendition emission. Returns updated `flatCnt`. -/
wram_def claim13AFlatScanStep
    (zeroP markSubP diffP disjP escBfsP testAndEmitP : ℕ)
    (gDel, n, m, q, h, aIdx, step, j0, p2, flatCnt,
     oh, vh, ov, vv, bt, oOff, bOff, oDel, bDel, mW, mz,
     mSub, mPer, mIn, mTgt, work, pathBuf, corBuf, outTbl, stateBuf) {
  if flatCnt < p2 {
    hp := h + h + 3
    r0 := (aIdx + 1) * step
    tmp := markSubP(n, q, hp, r0, j0, oh, vh, ov, vv, mSub, mPer, mIn)
    disj := disjP(n, mSub, mz)
    if disj {
      tmp := zeroP(mTgt, n)
      tmp := diffP(n, mW, mSub, mTgt)
      tmp := zeroP(work, n + n)
      tmp := zeroP(pathBuf, n)
      escLen := escBfsP(oOff, bOff, n, mIn, mTgt, mW, work, pathBuf)
      if escLen {
        return flatCnt
      } else {
        fc2 := testAndEmitP(gDel, n, q, h, aIdx, r0, j0, flatCnt,
          oh, vh, ov, vv, bt, oDel, bDel, mSub, mPer, mIn, corBuf, outTbl, stateBuf)
        return fc2
      }
    } else {
      return flatCnt
    }
  } else {
    return flatCnt
  }
}

def claim13AFlatScanStepCost (C_disk n m : ℕ) : ℕ :=
  markSubwallMasksCost n m + masksDisjointCost n +
  (40 * n + 35) + (60 * n + 30) + (40 * (n + n) + 35) + (40 * n + 35) +
  escapeBfsCost n m + claim13AFlatTestAndEmitCost C_disk n m + 300

/-- Predicate for a "good" candidate subwall (dividing in `G'`, disjoint from `Z`, flat in `G - Z`). -/
def IsGoodCand {G : Graph} (hG : G.IsValid) {p h : ℕ}
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h))
    (H_drawn : GM13.DrawnWall ℕ ℕ) (H_sub : Fin (claim13AT p) → GM13.Wall ℕ ℕ)
    (Z : Finset ℕ) (a : Fin (claim13AT p)) : Prop :=
  let G' := GM09.subgraphUnion (G.toGMGraph hG)
    ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ))) H_drawn.graph
  GM13.IsDividingSubwall G' H_drawn.toWall (H_sub a) ∧
  ∃ hdz : Disjoint (candSubwall W a).verts (Z : Set ℕ),
    ((candSubwall W a).toDeleteVerts hdz).IsFlat

/-- Specification of `claim13AFlatScanStep`. -/
def claim13AFlatScanStepSpec (w C_disk : ℕ) :
    Spec (Σ (d : FlatScanData), FlatScanPtrs × Fin (claim13AT d.p) × ℕ × ℕ × ℕ × ℕ × ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List FlatRendSlot) where
  pre := fun ⟨d, pt, a, flatCnt, curOut, rem, step_v, j0_v,
      M_sub, M_per, M_in, M_tgt, pathBuf, corBuf, outTbl, slots⟩ args =>
    let Q := claim13AHeight d.p d.h
    let G_off := offWallGraph d.G d.we d.mz
    let G_del := deleteVertsGraph d.G d.Z
    ⌜args = [pt.gDel, d.G.n, d.G.m, Q, d.h, a.1, step_v, j0_v, d.p * d.p, flatCnt,
        pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.oOff, pt.bOff, pt.oDel, pt.bDel,
        pt.mW, pt.pMz, pt.mSub, pt.mPer, pt.mIn, pt.mTgt, pt.work, pt.pPath,
        pt.corBuf, pt.outTbl, pt.stateBuf] ∧
      step_v = claim13AStep d.p d.h ∧ j0_v = claim13AJ0 d.p d.h ∧
      FlatScanDataValid d ∧ FlatScanPtrsFit w d pt ∧
      flatCnt ≤ d.p * d.p ∧
      (flatCnt < d.p * d.p → 2 * flatTestCoreBudgetNM C_disk d.G.n d.G.m ≤ rem) ∧
      curOut + rem < 2 ^ w ∧
      M_sub.length = d.G.n ∧ M_per.length = d.G.n ∧ M_in.length = d.G.n ∧
      M_tgt.length = d.G.n ∧ pathBuf.length = d.G.n ∧
      corBuf.length = 4 ∧ outTbl.length = 4 * (d.p * d.p)⌝ *
    Assn.list pt.gDel G_del.encode *
    Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts d.W) *
    Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts d.W) *
    Assn.list pt.bt (wallBranchTable d.W) *
    Assn.adj pt.oOff pt.bOff d.G.n (incNbrList G_off) *
    Assn.adj pt.oDel pt.bDel d.G.n (incNbrList G_del) *
    Assn.list pt.mW d.M_W * Assn.list pt.pMz d.mz *
    Assn.list pt.mSub M_sub * Assn.list pt.mPer M_per * Assn.list pt.mIn M_in *
    Assn.list pt.mTgt M_tgt * Assn.block pt.work (d.G.n + d.G.n) *
    Assn.list pt.pPath pathBuf * Assn.list pt.corBuf corBuf *
    Assn.list pt.outTbl outTbl * (pt.stateBuf ↦ curOut) *
    flatRenditionsAssn G_del slots * Assn.free curOut rem
  post := fun ⟨d, pt, a, flatCnt, curOut, rem, step_v, j0_v,
      _M_sub, _M_per, _M_in, _M_tgt, _pathBuf, _corBuf, outTbl, slots⟩ args flatCnt' =>
    let Q := claim13AHeight d.p d.h
    let G_off := offWallGraph d.G d.we d.mz
    let G_del := deleteVertsGraph d.G d.Z
    ⨆ (curOut' : ℕ) (rem' : ℕ) (slots' : List FlatRendSlot)
      (M_sub' : List ℕ) (M_per' : List ℕ) (M_in' : List ℕ) (M_tgt' : List ℕ)
      (pathBuf' : List ℕ) (corBuf' : List ℕ) (outTbl' : List ℕ),
      ⌜args = [pt.gDel, d.G.n, d.G.m, Q, d.h, a.1, step_v, j0_v, d.p * d.p, flatCnt,
          pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.oOff, pt.bOff, pt.oDel, pt.bDel,
          pt.mW, pt.pMz, pt.mSub, pt.mPer, pt.mIn, pt.mTgt, pt.work, pt.pPath,
          pt.corBuf, pt.outTbl, pt.stateBuf] ∧
        flatCnt' ≤ d.p * d.p ∧
        (flatCnt' = flatCnt ∨ flatCnt' = flatCnt + 1) ∧
        curOut' + rem' ≤ curOut + rem ∧
        M_sub'.length = d.G.n ∧ M_per'.length = d.G.n ∧ M_in'.length = d.G.n ∧
        M_tgt'.length = d.G.n ∧ pathBuf'.length = d.G.n ∧
        corBuf'.length = 4 ∧ outTbl'.length = 4 * (d.p * d.p) ∧
        (flatCnt' = flatCnt →
          slots' = slots ∧ outTbl' = outTbl ∧
          rem - flatTestCoreBudgetNM C_disk d.G.n d.G.m ≤ rem' ∧
          (flatCnt < d.p * d.p → ¬ IsGoodCand d.hG d.W d.H_drawn d.H_sub d.Z a)) ∧
        (flatCnt' = flatCnt + 1 →
          flatCnt < d.p * d.p ∧
          IsGoodCand d.hG d.W d.H_drawn d.H_sub d.Z a ∧
          rem - 2 * flatTestCoreBudgetNM C_disk d.G.n d.G.m ≤ rem' ∧
          ∃ (s : FlatRendSlot) (hdz_int : Disjoint (candSubwallInterior d.hh d.W a).verts (d.Z : Set ℕ)),
            slots' = slots ++ [s] ∧
            FlatRendSlotValid w C_disk d.hh d.W d.Z a hdz_int s ∧
            outTbl' = (((outTbl.set (4 * flatCnt) a.1).set (4 * flatCnt + 1) (claim13AR0 d.p d.h a.1 + 2)).set
              (4 * flatCnt + 2) (claim13AJ0 d.p d.h + 2)).set (4 * flatCnt + 3) s.slotPtr)⌝ *
      Assn.list pt.gDel G_del.encode *
      Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts d.W) *
      Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts d.W) *
      Assn.list pt.bt (wallBranchTable d.W) *
      Assn.adj pt.oOff pt.bOff d.G.n (incNbrList G_off) *
      Assn.adj pt.oDel pt.bDel d.G.n (incNbrList G_del) *
      Assn.list pt.mW d.M_W * Assn.list pt.pMz d.mz *
      Assn.list pt.mSub M_sub' * Assn.list pt.mPer M_per' * Assn.list pt.mIn M_in' *
      Assn.list pt.mTgt M_tgt' * Assn.block pt.work (d.G.n + d.G.n) *
      Assn.list pt.pPath pathBuf' * Assn.list pt.corBuf corBuf' *
      Assn.list pt.outTbl outTbl' * (pt.stateBuf ↦ curOut') *
      flatRenditionsAssn G_del slots' * Assn.free curOut' rem'

private lemma flatScanStep_post_le {w C_disk : ℕ} {d : FlatScanData} {pt : FlatScanPtrs}
    {a : Fin (claim13AT d.p)} {flatCnt curOut rem step_v j0_v : ℕ}
    {M_sub M_per M_in M_tgt pathBuf corBuf outTbl : List ℕ} {slots : List FlatRendSlot}
    {args : List ℕ} {flatCnt' : ℕ}
    (curOut' rem' : ℕ) (slots' : List FlatRendSlot)
    (M_sub' M_per' M_in' M_tgt' pathBuf' corBuf' outTbl' : List ℕ)
    (hP : args = [pt.gDel, d.G.n, d.G.m, claim13AHeight d.p d.h, d.h, a.1, step_v, j0_v, d.p * d.p, flatCnt,
          pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.oOff, pt.bOff, pt.oDel, pt.bDel,
          pt.mW, pt.pMz, pt.mSub, pt.mPer, pt.mIn, pt.mTgt, pt.work, pt.pPath,
          pt.corBuf, pt.outTbl, pt.stateBuf] ∧
        flatCnt' ≤ d.p * d.p ∧
        (flatCnt' = flatCnt ∨ flatCnt' = flatCnt + 1) ∧
        curOut' + rem' ≤ curOut + rem ∧
        M_sub'.length = d.G.n ∧ M_per'.length = d.G.n ∧ M_in'.length = d.G.n ∧
        M_tgt'.length = d.G.n ∧ pathBuf'.length = d.G.n ∧
        corBuf'.length = 4 ∧ outTbl'.length = 4 * (d.p * d.p) ∧
        (flatCnt' = flatCnt →
          slots' = slots ∧ outTbl' = outTbl ∧
          rem - flatTestCoreBudgetNM C_disk d.G.n d.G.m ≤ rem' ∧
          (flatCnt < d.p * d.p → ¬ IsGoodCand d.hG d.W d.H_drawn d.H_sub d.Z a)) ∧
        (flatCnt' = flatCnt + 1 →
          flatCnt < d.p * d.p ∧
          IsGoodCand d.hG d.W d.H_drawn d.H_sub d.Z a ∧
          rem - 2 * flatTestCoreBudgetNM C_disk d.G.n d.G.m ≤ rem' ∧
          ∃ (s : FlatRendSlot) (hdz_int : Disjoint (candSubwallInterior d.hh d.W a).verts (d.Z : Set ℕ)),
            slots' = slots ++ [s] ∧
            FlatRendSlotValid w C_disk d.hh d.W d.Z a hdz_int s ∧
            outTbl' = (((outTbl.set (4 * flatCnt) a.1).set (4 * flatCnt + 1) (claim13AR0 d.p d.h a.1 + 2)).set
              (4 * flatCnt + 2) (claim13AJ0 d.p d.h + 2)).set (4 * flatCnt + 3) s.slotPtr))
    {A : Assn}
    (hA : A ≤
      (Assn.list pt.gDel (deleteVertsGraph d.G d.Z).encode *
        Assn.adj pt.oh pt.vh (claim13AHeight d.p d.h * (2 * claim13AHeight d.p d.h - 1)) (wallHorizVerts d.W) *
        Assn.adj pt.ov pt.vv ((claim13AHeight d.p d.h - 1) * (2 * claim13AHeight d.p d.h)) (wallVertVerts d.W) *
        Assn.list pt.bt (wallBranchTable d.W) *
        Assn.adj pt.oOff pt.bOff d.G.n (incNbrList (offWallGraph d.G d.we d.mz)) *
        Assn.adj pt.oDel pt.bDel d.G.n (incNbrList (deleteVertsGraph d.G d.Z)) *
        Assn.list pt.mW d.M_W * Assn.list pt.pMz d.mz *
        Assn.list pt.mSub M_sub' * Assn.list pt.mPer M_per' * Assn.list pt.mIn M_in' *
        Assn.list pt.mTgt M_tgt' * Assn.block pt.work (d.G.n + d.G.n) *
        Assn.list pt.pPath pathBuf' * Assn.list pt.corBuf corBuf' *
        Assn.list pt.outTbl outTbl' * (pt.stateBuf ↦ curOut') *
        flatRenditionsAssn (deleteVertsGraph d.G d.Z) slots' * Assn.free curOut' rem') * Assn.gc) :
    A ≤ (claim13AFlatScanStepSpec w C_disk).post
        ⟨d, pt, a, flatCnt, curOut, rem, step_v, j0_v,
          M_sub, M_per, M_in, M_tgt, pathBuf, corBuf, outTbl, slots⟩
        args flatCnt' * Assn.gc := by
  dsimp only [claim13AFlatScanStepSpec]
  refine hA.trans (Assn.mul_le_mul_of_le ?_ le_rfl)
  refine Assn.le_iSup_of curOut' (Assn.le_iSup_of rem' (Assn.le_iSup_of slots'
    (Assn.le_iSup_of M_sub' (Assn.le_iSup_of M_per' (Assn.le_iSup_of M_in'
      (Assn.le_iSup_of M_tgt' (Assn.le_iSup_of pathBuf' (Assn.le_iSup_of corBuf'
        (Assn.le_iSup_of outTbl' ?_)))))))))
  exact (Assn.le_pure_mul hP le_rfl).trans (by simp only [mul_assoc]; exact le_rfl)

private lemma step_cost_split_int (C_disk n m : ℕ) :
    (claim13AFlatScanStepCost C_disk n m : ℤ) =
      (markSubwallMasksCost n m : ℤ) + (masksDisjointCost n : ℤ) +
      (40 * (n : ℤ) + 35) + (60 * (n : ℤ) + 30) + (40 * ((n : ℤ) + (n : ℤ)) + 35) +
      (40 * (n : ℤ) + 35) + (escapeBfsCost n m : ℤ) +
      (claim13AFlatTestAndEmitCost C_disk n m : ℤ) + 300 := by
  unfold claim13AFlatScanStepCost; push_cast; ring

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
theorem claim13AFlatScanStep_meets {w C_disk : ℕ} {prog : Program}
    {f zeroP markSubP diffP disjP escBfsP testAndEmitP : ℕ}
    (hproc : prog.procs[f]? = some (claim13AFlatScanStep zeroP markSubP diffP disjP escBfsP testAndEmitP))
    (hzero : Meets w prog zeroP ((zeroBlockSpec w).withCost fun len _ => 40 * len + 35))
    (hmark : Meets w prog markSubP ((markSubwallArgSpec w).withCost fun a _ =>
      markSubwallMasksCost a.G.n a.G.m))
    (hdiff : Meets w prog diffP ((diffMaskSpec w).withCost fun (n, _, _) _ => 60 * n + 30))
    (hdisj : Meets w prog disjP ((masksDisjointSpec w).withCost fun (n, _, _) _ => masksDisjointCost n))
    (hesc : Meets w prog escBfsP ((escapeBfsSpec w).withCost fun (G, _, _, _) _ => escapeBfsCost G.n G.m))
    (htae : Meets w prog testAndEmitP ((claim13AFlatTestAndEmitSpec w C_disk).withCost fun x _ =>
      claim13AFlatTestAndEmitCost C_disk x.1.G.n x.1.G.m)) :
    Meets w prog f ((claim13AFlatScanStepSpec w C_disk).withCost fun x _ =>
      claim13AFlatScanStepCost C_disk x.1.G.n x.1.G.m) := by
  sep_enter ⟨d, pt, a, flatCnt, curOut, rem, step_v, j0_v,
      M_sub, M_per, M_in, M_tgt, pathBuf, corBuf, outTbl, slots⟩
    with hstep_eq hj0_eq hD hFit hfc_le hrem_ge hcur_fit hMS hMP hMI hMT hPB hCor hOT
  rcases d with ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩
  dsimp only at *
  dsimp only [FlatScanDataValid, FlatScanPtrsFit] at hD hFit
  have hD_full : FlatScanDataValid ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩ := hD
  have hFit_full : FlatScanPtrsFit w ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩ pt := hFit
  rcases hD with ⟨hp2, hfig, hHG, hW_V, hweLen, hWE, hmzLen, hZ_iff, hZ_lt, hWlen, hWset,
    hsub, hdist, hmatch⟩
  rcases hFit with ⟨hgDel, hoh, hvh, hov, hvv, hbt, hoOff, hbOff, hoDel, hbDel,
    hmW, hpMz, hmSub, hmPer, hmIn, hmTgt, hwork, hpPath, hcorFit, hotFit, hstFit,
    ht_w, hQ_w, h4p2_w, hw4⟩
  let Q := claim13AHeight p h
  let G_off := offWallGraph G we mz
  let G_del := deleteVertsGraph G Z
  have hGoff_val : G_off.IsValid := offWallGraph_isValid hG we mz
  have hGoff_m : G_off.m ≤ G.m := offWallGraph_m_le G we mz
  have hesc_m_z : (escapeBfsCost G_off.n G_off.m : ℤ) ≤ (escapeBfsCost G.n G.m : ℤ) := by
    change (escapeBfsCost G.n G_off.m : ℤ) ≤ (escapeBfsCost G.n G.m : ℤ)
    unfold escapeBfsCost; push_cast; have : (G_off.m : ℤ) ≤ (G.m : ℤ) := by exact_mod_cast hGoff_m
    wr_linarith
  have htot := step_cost_split_int C_disk G.n G.m
  have hnn1 : (0 : ℤ) ≤ (markSubwallMasksCost G.n G.m : ℤ) := Nat.cast_nonneg _
  have hnn2 : (0 : ℤ) ≤ (masksDisjointCost G.n : ℤ) := Nat.cast_nonneg _
  have hnn3 : (0 : ℤ) ≤ (escapeBfsCost G.n G.m : ℤ) := Nat.cast_nonneg _
  have hnn4 : (0 : ℤ) ≤ (claim13AFlatTestAndEmitCost C_disk G.n G.m : ℤ) := Nat.cast_nonneg _
  have hnn_n : (0 : ℤ) ≤ (G.n : ℤ) := Nat.cast_nonneg _
  have hr0_le : claim13AR0 p h a.1 + (2 * h + 3) ≤ Q := claim13AR0_add_le p h a.1 a.2
  have hj0_le : claim13AJ0 p h + 2 * (2 * h + 3) ≤ 2 * Q := claim13AJ0_add_le p h
  have hpar_cand := claim13AR0_j0_parity p h a.1
  have hnc_cand := candSubwall_nc (h := h) a.2
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have h2h3_w : h + h + 3 < 2 ^ w := by wr_omega
  have ha1_w : a.1 + 1 < 2 ^ w := by
    have h1 : a.1 + 1 ≤ claim13AT p := a.2
    have h2 : claim13AT p < 2 ^ w := ht_w
    have h3 : (a.1 + 1) * claim13AStep p h ≤ Q := by unfold claim13AR0 at hr0_le; wr_omega
    have h4 : 1 ≤ claim13AStep p h := by unfold claim13AStep; wr_omega
    have h5 : a.1 + 1 ≤ (a.1 + 1) * claim13AStep p h := Nat.le_mul_of_pos_right _ h4
    wr_omega
  have hr0_w : (a.1 + 1) * step_v < 2 ^ w := by
    rw [hstep_eq]; change claim13AR0 p h a.1 < 2 ^ w; wr_omega
  have hmark_Z : markSet mz = (Z : Set ℕ) := by
    ext v; simp only [markSet, Set.mem_ofPred_eq, hmzLen, Finset.mem_coe]
    constructor
    · rintro ⟨hv, hne⟩; exact (hZ_iff v hv).mp hne
    · intro hv; exact ⟨hZ_lt v hv, (hZ_iff v (hZ_lt v hv)).mpr hv⟩
  subst hstep_eq hj0_eq
  -- Hide large postcondition while stepping
  apply se_hide_post_fs
  intro Q_post hQ_post
  have hQ_hide : Q_post = _ ∧ True := ⟨hQ_post, trivial⟩
  clear hQ_post
  sep_step -- if flatCnt < p2
  · -- Branch `flatCnt < p * p`
    have hrem2 : 2 * flatTestCoreBudgetNM C_disk G.n G.m ≤ rem := hrem_ge hcond
    sep_step -- hp := h + h + 3
    have hhp_eq : h + h + 3 = 2 * h + 3 := by wr_omega
    sep_step -- r0 := (aIdx + 1) * step
    have hr0_eq : (a.1 + 1) * claim13AStep p h = claim13AR0 p h a.1 := rfl
    rw [hhp_eq] at hhp; subst hhp
    rw [hr0_eq] at hr0; subst hr0
    sep_step from (⟨G, Q, W, 2 * h + 3, claim13AR0 p h a.1, claim13AJ0 p h, M_sub, M_per, M_in⟩ : MarkSubwallArg)
    wr_set M_sub1 := subwallSubMask W (2 * h + 3) (claim13AR0 p h a.1) (claim13AJ0 p h)
    wr_set M_per1 := subwallPerMask W (2 * h + 3) (claim13AR0 p h a.1) (claim13AJ0 p h)
    wr_set M_in1 := subwallInMask W (2 * h + 3) (claim13AR0 p h a.1) (claim13AJ0 p h)
    have hMS1_len : M_sub1.length = G.n := length_subwallSubMask W _ _ _
    have hMP1_len : M_per1.length = G.n := length_subwallPerMask W _ _ _
    have hMI1_len : M_in1.length = G.n := length_subwallInMask W _ _ _
    have hMS1_set : markSet M_sub1 = (candSubwall W a).verts :=
      markSet_subwallSubMask W (by wr_omega) hpar_cand hr0_le hj0_le hnc_cand
    have hMP1_set : markSet M_per1 = (candSubwall W a).perimeterVerts :=
      markSet_subwallPerMask W (by wr_omega) hpar_cand hr0_le hj0_le hnc_cand
    have hMI1_set : markSet M_in1 = (candSubwall W a).insideVerts :=
      markSet_subwallInMask W (by wr_omega) hpar_cand hr0_le hj0_le hnc_cand
    sep_step from (G.n, M_sub1, mz) with _ hdisj01 hdisj_iff -- disj := disjP(n, mSub, mz)
    sep_step -- if disj
    · -- `disj = 1`: `Disjoint (candSubwall W a).verts Z`!
      have hdisj1 : disj = 1 := by wr_omega
      have hdz_cand : Disjoint (candSubwall W a).verts (Z : Set ℕ) := by
        rw [← hMS1_set, ← hmark_Z]; exact hdisj_iff.mp hdisj1
      sep_apply Assn.list_le_block hMT
      sep_step from G.n -- zeroP(mTgt, n)
      sep_step from (G.n, M_W, M_sub1) -- diffP(n, mW, mSub, mTgt)
      wr_set M_tgt1 := diffMaskPrefix G.n M_W M_sub1 G.n
      have hMT1_len : M_tgt1.length = G.n := length_diffMaskPrefix G.n M_W M_sub1 G.n
      have hMT1_set : markSet M_tgt1 = V(H_drawn.graph) \ V((H_sub a).graph) := by
        rw [markSet_diffMaskPrefix G.n M_W M_sub1 hWlen hMS1_len, hWset, hMS1_set, (hmatch a).1]
      sep_step from (G.n + G.n) -- zeroP(work, n + n)
      sep_apply Assn.list_le_block hPB
      sep_step from G.n -- zeroP(pathBuf, n)
      have hMI1_gm : markSet M_in1 = (H_sub a).insideVerts := by rw [hMI1_set, (hmatch a).2.2.1]
      have hsub_V : V((H_sub a).graph) ⊆ V(H_drawn.graph) := by
        rw [← (hmatch a).1, hW_V]; exact (candSubwall_isProper W a).verts_subset
      have hdisj_in_tgt : Disjoint (markSet M_in1) (markSet M_tgt1) := by
        rw [hMI1_set, hMT1_set, ← (hmatch a).1, Set.disjoint_left]
        intro v hv1 hv2
        exact hv2.2 hv1.1
      have hadj_off_eq : Assn.adj pt.oOff pt.bOff G.n (incNbrList G_off) =
          Assn.adj pt.oOff pt.bOff G_off.n (incNbrList G_off) := rfl
      sep_apply hadj_off_eq
      have hMI1_off : M_in1.length = G_off.n := hMI1_len
      have hMT1_off : M_tgt1.length = G_off.n := hMT1_len
      have hW_off : M_W.length = G_off.n := hWlen
      have hoOff_off : pt.oOff + G_off.n + 1 < 2 ^ w := hoOff
      have hbOff_off : pt.bOff + start (incNbrList G_off) G_off.n < 2 ^ w := hbOff
      have hmIn_off : pt.mIn + G_off.n < 2 ^ w := hmIn
      have hmTgt_off : pt.mTgt + G_off.n < 2 ^ w := hmTgt
      have hmW_off : pt.mW + G_off.n < 2 ^ w := hmW
      have hwork_off : pt.work + G_off.n + G_off.n < 2 ^ w := hwork
      have hpPath_off : pt.pPath + G_off.n < 2 ^ w := hpPath
      sep_step from (G_off, M_in1, M_tgt1, M_W) with hesc_eq hesc_le hesc_0 hesc_pos -- escLen := escBfsP(...)
      sep_apply hadj_off_eq.symm
      sep_apply (show Assn.block pt.work (G_off.n + G_off.n) = Assn.block pt.work (G.n + G.n) from rfl)
      have hPB_len : (padList G_off.n vs).length = G.n := by
        simp only [padList, List.length_append, List.length_replicate]; change vs.length + (G.n - vs.length) = G.n; wr_omega
      sep_step -- if escLen
      · -- `escLen ≠ 0`: non-dividing! Not good!
        have hnotDiv : ¬ GM13.IsDividingSubwall
            (GM09.subgraphUnion (G.toGMGraph hG)
              ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ))) H_drawn.graph)
            H_drawn.toWall (H_sub a) := by
          have hex := hesc_pos (by wr_omega)
          have hnd := escapeBfs_nonDividing_of_some hG hHG (hsub a).1
            hsub_V hWE (fun v hv => hZ_iff v hv)
            (hMI1_gm ▸ hMT1_set ▸ hWset ▸ hex)
          intro hdiv
          rcases hnd.2 with ⟨P, u, v, hP, hu, hv⟩
          exact hdiv.2 P u v hP ⟨hu, hv⟩
        have hnotGood : ¬ IsGoodCand hG W H_drawn H_sub Z a := fun hg => hnotDiv hg.1
        have hfc_eq : flatCnt = flatCnt ∨ flatCnt = flatCnt + 1 := Or.inl rfl
        have hstay : flatCnt = flatCnt → slots = slots ∧ outTbl = outTbl ∧
            rem - flatTestCoreBudgetNM C_disk G.n G.m ≤ rem ∧
            (flatCnt < p * p → ¬ IsGoodCand hG W H_drawn H_sub Z a) :=
          fun _ => ⟨rfl, rfl, Nat.sub_le _ _, fun _ => hnotGood⟩
        clear hD_full hFit_full hsub hdist hmatch hfig hHG hWE hZ_iff hZ_lt hWset
          hdisj_iff hesc_0 hesc_pos hzero hmark hdiff hdisj hesc htae hnotDiv hdisj_in_tgt hsub_V
        rw [hQ_hide.1]; clear hQ_hide
        refine SE.ret (v := flatCnt) (EvalsTo.reg _) (by rfl : (((Expr.reg _).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
        dsimp only [Spec.withCost, Outcome.value]
        refine flatScanStep_post_le (d := ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩)
          curOut rem slots M_sub1 M_per1 M_in1 M_tgt1 (padList G_off.n vs) corBuf outTbl
          ⟨rfl, hfc_le, Or.inl rfl, le_rfl, hMS1_len, hMP1_len, hMI1_len,
            hMT1_len, hPB_len, hCor, hOT, hstay, fun h => by wr_omega⟩ ?_
        simp only [List.prod_cons, List.prod_nil, mul_one]
        sep_entail
      · -- `escLen = 0`: dividing AND disjoint from `Z`! Call `testAndEmitP`!
        have hdiv_cand : GM13.IsDividingSubwall
            (GM09.subgraphUnion (G.toGMGraph hG)
              ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ))) H_drawn.graph)
            H_drawn.toWall (H_sub a) :=
          escapeBfs_dividing_of_none hG hHG (hsub a).1 hsub_V hWE (fun v hv => hZ_iff v hv)
            (fun ws hws => hesc_0 hcond_2 ws (by rwa [hMI1_gm, hMT1_set, hWset]))
        clear hzero hmark hdiff hdisj hesc hdisj_iff hesc_0 hesc_pos hsub hdist hmatch hfig hHG hWE
          hZ_iff hZ_lt hWset hdisj_in_tgt hsub_V hMI1_gm hMT1_set hMS1_set hmark_Z
        let d0 : FlatScanData := ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩
        sep_step from ⟨d0, pt, a, flatCnt, curOut, rem, claim13AJ0 p h, M_sub1, M_per1, M_in1, corBuf, outTbl⟩
          with hfc_or hcur_rem hMS2 hMP2 hMI2 hCor2 hOT2 hstay_te hinc_te
        dsimp only [d0] at hfc_or hcur_rem hMS2 hMP2 hMI2 hCor2 hOT2 hstay_te hinc_te
        sep_apply flatRenditionsAssn_append_list (deleteVertsGraph G Z) slots newSlots
        have hfc2_le : fc2 ≤ p * p := by wr_omega
        have hstay_imp : fc2 = flatCnt →
            slots ++ newSlots = slots ∧ outTbl' = outTbl ∧
            rem - flatTestCoreBudgetNM C_disk G.n G.m ≤ rem' ∧
            (flatCnt < p * p → ¬ IsGoodCand hG W H_drawn H_sub Z a) := by
          intro hEq
          obtain ⟨hns, hoT, hrem', hnf⟩ := hstay_te hEq
          refine ⟨by simp [hns], hoT, hrem', fun _ hg => hnf hg.2.1 hg.2.2⟩
        have hinc_imp : fc2 = flatCnt + 1 →
            flatCnt < p * p ∧ IsGoodCand hG W H_drawn H_sub Z a ∧
            rem - 2 * flatTestCoreBudgetNM C_disk G.n G.m ≤ rem' ∧
            ∃ (s : FlatRendSlot) (hdz_int : Disjoint (candSubwallInterior hh W a).verts (Z : Set ℕ)),
              slots ++ newSlots = slots ++ [s] ∧ FlatRendSlotValid w C_disk hh W Z a hdz_int s ∧
              outTbl' = (((outTbl.set (4 * flatCnt) a.1).set (4 * flatCnt + 1) (claim13AR0 p h a.1 + 2)).set
                (4 * flatCnt + 2) (claim13AJ0 p h + 2)).set (4 * flatCnt + 3) s.slotPtr := by
          intro hEq
          obtain ⟨hrem', hfl, s, hdz_i, hns, hval, hoT⟩ := hinc_te hEq
          exact ⟨hcond, ⟨hdiv_cand, hfl⟩, hrem', s, hdz_i, by simp [hns], hval, hoT⟩
        clear hD_full hFit_full htae hdiv_cand hstay_te hinc_te
        rw [hQ_hide.1]; clear hQ_hide
        refine SE.ret (v := fc2) (EvalsTo.reg _) (by rfl : (((Expr.reg _).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
        dsimp only [Spec.withCost, Outcome.value]
        refine flatScanStep_post_le (d := d0)
          curOut' rem' (slots ++ newSlots) M_sub' M_per' M_in' M_tgt1
          (padList G_off.n vs) corBuf' outTbl'
          ⟨rfl, hfc2_le, hfc_or, hcur_rem, hMS2, hMP2, hMI2,
            hMT1_len, hPB_len, hCor2, hOT2, hstay_imp, hinc_imp⟩ ?_
        simp only [List.prod_cons, List.prod_nil, mul_one]
        dsimp only [d0]
        sep_entail
    · -- `disj = 0`: hits `Z`! Not good!
      have hnotDisj : ¬ Disjoint (candSubwall W a).verts (Z : Set ℕ) := by
        intro hd
        have : disj = 1 := hdisj_iff.mpr (by rwa [hMS1_set, hmark_Z])
        wr_omega
      have hnotGood : ¬ IsGoodCand hG W H_drawn H_sub Z a := fun ⟨_, hd, _⟩ => hnotDisj hd
      have hstay_imp : flatCnt = flatCnt → slots = slots ∧ outTbl = outTbl ∧
          rem - flatTestCoreBudgetNM C_disk G.n G.m ≤ rem ∧
          (flatCnt < p * p → ¬ IsGoodCand hG W H_drawn H_sub Z a) :=
        fun _ => ⟨rfl, rfl, Nat.sub_le _ _, fun _ => hnotGood⟩
      clear hD_full hFit_full hsub hdist hmatch hfig hHG hWE hZ_iff hZ_lt hWset
        hdisj_iff hzero hmark hdiff hdisj hesc htae hnotDisj
      rw [hQ_hide.1]; clear hQ_hide
      refine SE.ret (v := flatCnt) (EvalsTo.reg _) (by rfl : (((Expr.reg _).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
      dsimp only [Spec.withCost, Outcome.value]
      refine flatScanStep_post_le (d := ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩)
        curOut rem slots M_sub1 M_per1 M_in1 M_tgt pathBuf corBuf outTbl
        ⟨rfl, hfc_le, Or.inl rfl, le_rfl, hMS1_len, hMP1_len, hMI1_len,
          hMT, hPB, hCor, hOT, hstay_imp, fun h => by wr_omega⟩ ?_
      simp only [List.prod_cons, List.prod_nil, mul_one]
      sep_entail
  · -- Branch `flatCnt = p * p`: already collected `p ^ 2` flat subwalls, skip!
    have hstay_imp : flatCnt = flatCnt → slots = slots ∧ outTbl = outTbl ∧
        rem - flatTestCoreBudgetNM C_disk G.n G.m ≤ rem ∧
        (flatCnt < p * p → ¬ IsGoodCand hG W H_drawn H_sub Z a) :=
      fun _ => ⟨rfl, rfl, Nat.sub_le _ _, fun h => by wr_omega⟩
    clear hD_full hFit_full hsub hdist hmatch hfig hHG hWE hZ_iff hZ_lt hWset
      hzero hmark hdiff hdisj hesc htae
    rw [hQ_hide.1]; clear hQ_hide
    refine SE.ret (v := flatCnt) (EvalsTo.reg _) (by rfl : (((Expr.reg _).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
    dsimp only [Spec.withCost, Outcome.value]
    refine flatScanStep_post_le (d := ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩)
      curOut rem slots M_sub M_per M_in M_tgt pathBuf corBuf outTbl
      ⟨rfl, hfc_le, Or.inl rfl, le_rfl, hMS, hMP, hMI,
        hMT, hPB, hCor, hOT, hstay_imp, fun h => by wr_omega⟩ ?_
    simp only [List.prod_cons, List.prod_nil, mul_one]
    sep_entail

/-! ## 5. `claim13AFlatScan`: Full Scan Over All `t = claim13AT p` Candidates -/

/-- Scan all `t = claim13AT p` candidate subwalls using `stepP`, collecting up to `p2 = p ^ 2`
flat interior subwalls and their live vortex-free disk renditions into `outArena` (recorded in
`outTbl` with final bump pointer in `mem[stateBuf + 0]`). Returns `flatCnt`. -/
wram_def claim13AFlatScan (stepP : ℕ)
    (gDel, n, m, q, h, t, step, j0, p2,
     oh, vh, ov, vv, bt, oOff, bOff, oDel, bDel, mW, mz,
     mSub, mPer, mIn, mTgt, work, pathBuf, corBuf, outTbl, outArena, stateBuf) {
  mem[stateBuf + 0] := outArena
  flatCnt := 0
  for a in 0 .. t {
    flatCnt := stepP(gDel, n, m, q, h, a, step, j0, p2, flatCnt,
      oh, vh, ov, vv, bt, oOff, bOff, oDel, bDel, mW, mz,
      mSub, mPer, mIn, mTgt, work, pathBuf, corBuf, outTbl, stateBuf)
  }
  return flatCnt
}

def claim13AFlatScanCost (C_disk n m t : ℕ) : ℕ :=
  t * (claim13AFlatScanStepCost C_disk n m + 80) + 120

/-- Specification of `claim13AFlatScan`. -/
def claim13AFlatScanSpec (w C_disk : ℕ) :
    Spec (Σ (_d : FlatScanData), FlatScanPtrs × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun ⟨d, pt, outArena, remTail, t_v, step_v, j0_v, stInit,
      M_sub, M_per, M_in, M_tgt, pathBuf, corBuf, outTbl, _⟩ args =>
    let Q := claim13AHeight d.p d.h
    let G_off := offWallGraph d.G d.we d.mz
    let G_del := deleteVertsGraph d.G d.Z
    let arenaSize := (t_v + d.p * d.p) * flatTestCoreBudgetNM C_disk d.G.n d.G.m
    ⌜args = [pt.gDel, d.G.n, d.G.m, Q, d.h, t_v, step_v, j0_v, d.p * d.p,
        pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.oOff, pt.bOff, pt.oDel, pt.bDel,
        pt.mW, pt.pMz, pt.mSub, pt.mPer, pt.mIn, pt.mTgt, pt.work, pt.pPath,
        pt.corBuf, pt.outTbl, outArena, pt.stateBuf] ∧
      t_v = claim13AT d.p ∧ step_v = claim13AStep d.p d.h ∧ j0_v = claim13AJ0 d.p d.h ∧
      FlatScanDataValid d ∧ FlatScanPtrsFit w d pt ∧
      outArena + arenaSize + remTail < 2 ^ w ∧
      M_sub.length = d.G.n ∧ M_per.length = d.G.n ∧ M_in.length = d.G.n ∧
      M_tgt.length = d.G.n ∧ pathBuf.length = d.G.n ∧
      corBuf.length = 4 ∧ outTbl.length = 4 * (d.p * d.p)⌝ *
    Assn.list pt.gDel G_del.encode *
    Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts d.W) *
    Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts d.W) *
    Assn.list pt.bt (wallBranchTable d.W) *
    Assn.adj pt.oOff pt.bOff d.G.n (incNbrList G_off) *
    Assn.adj pt.oDel pt.bDel d.G.n (incNbrList G_del) *
    Assn.list pt.mW d.M_W * Assn.list pt.pMz d.mz *
    Assn.list pt.mSub M_sub * Assn.list pt.mPer M_per * Assn.list pt.mIn M_in *
    Assn.list pt.mTgt M_tgt * Assn.block pt.work (d.G.n + d.G.n) *
    Assn.list pt.pPath pathBuf * Assn.list pt.corBuf corBuf *
    Assn.list pt.outTbl outTbl * (pt.stateBuf ↦ stInit) *
    Assn.free outArena (arenaSize + remTail)
  post := fun ⟨d, pt, outArena, remTail, t_v, step_v, j0_v, _stInit,
      _M_sub, _M_per, _M_in, _M_tgt, _pathBuf, _corBuf, _outTbl, _⟩ args flatCnt =>
    let Q := claim13AHeight d.p d.h
    let G_off := offWallGraph d.G d.we d.mz
    let G_del := deleteVertsGraph d.G d.Z
    let arenaSize := (t_v + d.p * d.p) * flatTestCoreBudgetNM C_disk d.G.n d.G.m
    ⨆ (vEnd : ℕ) (slots : List FlatRendSlot) (outTbl' : List ℕ),
      ⌜args = [pt.gDel, d.G.n, d.G.m, Q, d.h, t_v, step_v, j0_v, d.p * d.p,
          pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.oOff, pt.bOff, pt.oDel, pt.bDel,
          pt.mW, pt.pMz, pt.mSub, pt.mPer, pt.mIn, pt.mTgt, pt.work, pt.pPath,
          pt.corBuf, pt.outTbl, outArena, pt.stateBuf] ∧
        flatCnt ≤ d.p * d.p ∧
        vEnd ≤ outArena + arenaSize ∧
        outTbl'.length = 4 * (d.p * d.p) ∧
        (∃ (sel : Fin flatCnt → Fin (claim13AT d.p)),
          StrictMono sel ∧
          (∀ i : Fin flatCnt, IsGoodCand d.hG d.W d.H_drawn d.H_sub d.Z (sel i)) ∧
          FlatOutTblValid d.p d.h flatCnt sel slots outTbl' ∧
          (∀ (i : Fin flatCnt) (hi : i.1 < slots.length),
            ∃ hdz_int : Disjoint (candSubwallInterior d.hh d.W (sel i)).verts (d.Z : Set ℕ),
              FlatRendSlotValid w C_disk d.hh d.W d.Z (sel i) hdz_int (slots[i.1]'hi)) ∧
          (flatCnt < d.p * d.p →
            ∀ b : Fin (claim13AT d.p), IsGoodCand d.hG d.W d.H_drawn d.H_sub d.Z b →
              ∃ i : Fin flatCnt, sel i = b))⌝ *
      Assn.list pt.gDel G_del.encode *
      Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts d.W) *
      Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts d.W) *
      Assn.list pt.bt (wallBranchTable d.W) *
      Assn.adj pt.oOff pt.bOff d.G.n (incNbrList G_off) *
      Assn.adj pt.oDel pt.bDel d.G.n (incNbrList G_del) *
      Assn.list pt.mW d.M_W * Assn.list pt.pMz d.mz *
      Assn.list pt.outTbl outTbl' * (pt.stateBuf ↦ vEnd) *
      flatRenditionsAssn G_del slots * Assn.free vEnd remTail

private lemma outTbl_extend_valid {p h flatCnt : ℕ}
    {sel : Fin flatCnt → Fin (claim13AT p)}
    {slots : List FlatRendSlot} {outTbl : List ℕ}
    {a : Fin (claim13AT p)} {s : FlatRendSlot}
    (hOT_len : outTbl.length = 4 * (p * p)) (hfc_lt : flatCnt < p * p)
    (hvalid : FlatOutTblValid p h flatCnt sel slots outTbl)
    (hs_idx : s.candIdx = a.1) :
    let sel' : Fin (flatCnt + 1) → Fin (claim13AT p) :=
      fun i => if hi : i.1 < flatCnt then sel ⟨i.1, hi⟩ else a
    let outTbl' := (((outTbl.set (4 * flatCnt) a.1).set (4 * flatCnt + 1) (claim13AR0 p h a.1 + 2)).set
      (4 * flatCnt + 2) (claim13AJ0 p h + 2)).set (4 * flatCnt + 3) s.slotPtr
    FlatOutTblValid p h (flatCnt + 1) sel' (slots ++ [s]) outTbl' := by
  intro sel' outTbl'
  rcases hvalid with ⟨hlen, hinv⟩
  refine ⟨by simp [hlen], fun i hi_s => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hi | hi
  · have hget_s : (slots ++ [s])[i.1]'hi_s = slots[i.1]'(by wr_omega) :=
      List.getElem_append_left (by wr_omega)
    have hsel_i : sel' i = sel ⟨i.1, hi⟩ := by simp [sel', hi]
    have hi_inv := hinv ⟨i.1, hi⟩ (by wr_omega)
    dsimp only at hi_inv ⊢
    rw [hget_s, hsel_i]
    refine ⟨hi_inv.1, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [outTbl']
      rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega), getD_set_ne (by wr_omega), getD_set_ne (by wr_omega)]
      first | exact hi_inv.2.1 | exact hi_inv.2.2.1 | exact hi_inv.2.2.2.1 | exact hi_inv.2.2.2.2
  · have hget_s : (slots ++ [s])[i.1]'hi_s = s := by
      have : i.1 = slots.length := by wr_omega
      simp [this]
    have hsel_i : sel' i = a := by simp [sel', show ¬ i.1 < flatCnt by wr_omega]
    dsimp only
    rw [hget_s, hsel_i]
    refine ⟨hs_idx, ?_, ?_, ?_, ?_⟩
    · simp only [outTbl']
      rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega), getD_set_ne (by wr_omega), hi,
        getD_set_self (by wr_omega)]
    · simp only [outTbl']
      rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega), hi, getD_set_self (by simp; wr_omega)]
    · simp only [outTbl']
      rw [getD_set_ne (by wr_omega), hi, getD_set_self (by simp; wr_omega)]
    · simp only [outTbl']
      rw [hi, getD_set_self (by simp; wr_omega)]

set_option maxHeartbeats 800000 in
theorem claim13AFlatScan_meets {w C_disk : ℕ} {prog : Program} {f stepP : ℕ}
    (hproc : prog.procs[f]? = some (claim13AFlatScan stepP))
    (hstep : Meets w prog stepP ((claim13AFlatScanStepSpec w C_disk).withCost fun x _ =>
      claim13AFlatScanStepCost C_disk x.1.G.n x.1.G.m)) :
    Meets w prog f ((claim13AFlatScanSpec w C_disk).withCost fun x _ =>
      claim13AFlatScanCost C_disk x.1.G.n x.1.G.m x.2.2.2.2.1) := by
  sep_enter ⟨d, pt, outArena, remTail, t_v, step_v, j0_v, stInit,
      M_sub, M_per, M_in, M_tgt, pathBuf, corBuf, outTbl, dummy⟩
    with ht_eq hstep_eq hj0_eq hD hFit harena_fit hMS hMP hMI hMT hPB hCor hOT
  rcases d with ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩
  dsimp only at *
  let d0 : FlatScanData := ⟨G, hG, p, h, hh, W, H_drawn, H_sub, we, mz, Z, M_W⟩
  let Q := claim13AHeight p h
  let G_off := offWallGraph G we mz
  let G_del := deleteVertsGraph G Z
  let B := flatTestCoreBudgetNM C_disk G.n G.m
  let arenaSize := (t_v + p * p) * B
  obtain ⟨stepC_v, hstepC_v⟩ : ∃ x : ℕ, x = claim13AFlatScanStepCost C_disk G.n G.m := ⟨_, rfl⟩
  have hFit_st : pt.stateBuf + 1 < 2 ^ w := hFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFit_hw4 : 4 < 2 ^ w := hFit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcur0_w : outArena < 2 ^ w := by wr_omega
  -- Introduce `flatRenditionsAssn G_del []` for the loop invariant
  have hrend_intro : Assn.free outArena (arenaSize + remTail) =
      flatRenditionsAssn G_del [] * Assn.free outArena (arenaSize + remTail) := by
    simp [flatRenditionsAssn]
  sep_apply hrend_intro
  sep_step -- mem[stateBuf + 0] := outArena
  sep_step -- flatCnt := 0
  sep_for (fun a (st : ℕ × ℕ × ℕ × List FlatRendSlot × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ) =>
    let fc := st.1
    let curO := st.2.1
    let remC := st.2.2.1
    let sls := st.2.2.2.1
    let oT := st.2.2.2.2.1
    let ms := st.2.2.2.2.2.1
    let mp := st.2.2.2.2.2.2.1
    let mi := st.2.2.2.2.2.2.2.1
    let mt := st.2.2.2.2.2.2.2.2.1
    let pb := st.2.2.2.2.2.2.2.2.2.1
    let cb := st.2.2.2.2.2.2.2.2.2.2
    ⟨[pt.gDel, G.n, G.m, Q, h, t_v, step_v, j0_v, p * p,
        pt.oh, pt.vh, pt.ov, pt.vv, pt.bt, pt.oOff, pt.bOff, pt.oDel, pt.bDel,
        pt.mW, pt.pMz, pt.mSub, pt.mPer, pt.mIn, pt.mTgt, pt.work, pt.pPath,
        pt.corBuf, pt.outTbl, outArena, pt.stateBuf, fc, a],
      a ≤ t_v ∧ fc ≤ p * p ∧
        curO + remC ≤ outArena + arenaSize + remTail ∧
        ((t_v - a) + (p * p - fc)) * B + remTail ≤ remC ∧
        ms.length = G.n ∧ mp.length = G.n ∧ mi.length = G.n ∧
        mt.length = G.n ∧ pb.length = G.n ∧ cb.length = 4 ∧ oT.length = 4 * (p * p) ∧
        (∃ sel : Fin fc → Fin (claim13AT p),
          StrictMono sel ∧
          (∀ i : Fin fc, (sel i).1 < a) ∧
          (∀ i : Fin fc, IsGoodCand hG W H_drawn H_sub Z (sel i)) ∧
          FlatOutTblValid p h fc sel sls oT ∧
          (∀ (i : Fin fc) (hi : i.1 < sls.length),
            ∃ hdz_int : Disjoint (candSubwallInterior hh W (sel i)).verts (Z : Set ℕ),
              FlatRendSlotValid w C_disk hh W Z (sel i) hdz_int (sls[i.1]'hi)) ∧
          (fc < p * p → ∀ b : Fin (claim13AT p), b.1 < a →
            IsGoodCand hG W H_drawn H_sub Z b → ∃ i : Fin fc, sel i = b)),
      (((t_v - a) * (stepC_v + 65) + 30 : ℕ) : ℤ),
      [Assn.list pt.gDel G_del.encode,
        Assn.adj pt.oh pt.vh (Q * (2 * Q - 1)) (wallHorizVerts W),
        Assn.adj pt.ov pt.vv ((Q - 1) * (2 * Q)) (wallVertVerts W),
        Assn.list pt.bt (wallBranchTable W),
        Assn.adj pt.oOff pt.bOff G.n (incNbrList G_off),
        Assn.adj pt.oDel pt.bDel G.n (incNbrList G_del),
        Assn.list pt.mW M_W, Assn.list pt.pMz mz,
        Assn.list pt.mSub ms, Assn.list pt.mPer mp, Assn.list pt.mIn mi,
        Assn.list pt.mTgt mt, Assn.block pt.work (G.n + G.n),
        Assn.list pt.pPath pb, Assn.list pt.corBuf cb,
        Assn.list pt.outTbl oT, (pt.stateBuf ↦ curO),
        flatRenditionsAssn G_del sls, Assn.free curO remC]⟩)
    with ⟨fc_a, curO_a, remC_a, sls_a, oT_a, ms_a, mp_a, mi_a, mt_a, pb_a, cb_a⟩
  · -- Loop body: `a < t_v = claim13AT p`
    have hfc_le_a : fc_a ≤ p * p := hinv_1
    have hcur_le_a : curO_a + remC_a ≤ outArena + arenaSize + remTail := hinv_2
    have hrem_ge_a : ((t_v - a) + (p * p - fc_a)) * B + remTail ≤ remC_a := hinv_3
    have hrem2_a : fc_a < p * p → 2 * B ≤ remC_a := fun hlt => by
      have h1 : 2 ≤ (t_v - a) + (p * p - fc_a) := by wr_omega
      have h2 : 2 * B ≤ ((t_v - a) + (p * p - fc_a)) * B := Nat.mul_le_mul_right B h1
      wr_omega
    have hcur_w_a : curO_a + remC_a < 2 ^ w := by dsimp only [arenaSize, B] at hcur_le_a; wr_omega
    have hstep_drop : (t_v - a) * (stepC_v + 65) =
        (t_v - (a + 1)) * (stepC_v + 65) + (stepC_v + 65) := by
      rw [show t_v - a = t_v - (a + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    have hcred_z : (((t_v - a) * (stepC_v + 65) : ℕ) : ℤ) =
        (((t_v - (a + 1)) * (stepC_v + 65) : ℕ) : ℤ) + (stepC_v : ℤ) + 65 := by
      have h1 := congrArg (Int.ofNat) hstep_drop
      simp only [Int.ofNat_eq_natCast, Nat.cast_add] at h1
      wr_omega
    have hstepC_z : (claim13AFlatScanStepCost C_disk G.n G.m : ℤ) = (stepC_v : ℤ) := by
      exact_mod_cast hstepC_v.symm
    let aFin : Fin (claim13AT p) := ⟨a, by wr_omega⟩
    sep_step from ⟨d0, pt, aFin, fc_a, curO_a, remC_a, step_v, j0_v,
        ms_a, mp_a, mi_a, mt_a, pb_a, cb_a, oT_a, sls_a⟩
    · -- Goal 1: credit bound
      dsimp only [d0]
      rw [Nat.cast_add, Nat.cast_add]
      wr_linarith only [hcred_z, hstepC_z]
    · -- Goal 2: `rem'` lower bound
      dsimp only [d0] at h_2 h_11 h_12
      rcases h_2 with hsame | hsucc
      · obtain ⟨_, _, hrem'_ge, _⟩ := h_11 hsame
        have h1 : ((t_v - a) + (p * p - fc_a)) * B =
            ((t_v - (a + 1)) + (p * p - fc_a)) * B + B := by
          rw [show (t_v - a) + (p * p - fc_a) = ((t_v - (a + 1)) + (p * p - fc_a)) + 1 by wr_omega,
            Nat.add_mul, Nat.one_mul]
        rw [hsame]; wr_omega
      · obtain ⟨hfc_lt, _, hrem'_ge, _⟩ := h_12 hsucc
        have h1 : ((t_v - a) + (p * p - fc_a)) * B =
            ((t_v - (a + 1)) + (p * p - (fc_a + 1))) * B + 2 * B := by
          rw [show (t_v - a) + (p * p - fc_a) = ((t_v - (a + 1)) + (p * p - (fc_a + 1))) + 2 by wr_omega,
            Nat.add_mul]
        rw [hsucc]; wr_omega
    · -- Goal 3: `∃ sel, ...` invariant
      rcases hinv_11 with ⟨sel, hsel_mono, hsel_lt, hsel_good, hOT_val, hsl_val, hcomp⟩
      dsimp only [d0] at h_2 h_11 h_12
      rcases h_2 with hsame | hsucc
      · obtain ⟨hsls_eq, hoT_eq, _, hnotGood⟩ := h_11 hsame
        subst flatCnt; rw [hsls_eq, hoT_eq]
        refine ⟨sel, hsel_mono, fun i => by have := hsel_lt i; wr_omega, hsel_good, hOT_val, hsl_val, ?_⟩
        intro hfc_lt b hb_lt hb_good
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb_lt with hb_old | hb_eq
        · exact hcomp hfc_lt b hb_old hb_good
        · have hb_a : b = aFin := Fin.ext hb_eq
          exact (hnotGood hfc_lt (hb_a ▸ hb_good)).elim
      · obtain ⟨hfc_lt, hgood_a, _, sNew, hdz_i, hsls_eq, hval_new, hoT_eq⟩ := h_12 hsucc
        subst flatCnt; rw [hsls_eq, hoT_eq]
        let sel' : Fin (fc_a + 1) → Fin (claim13AT p) :=
          fun i => if hi : i.1 < fc_a then sel ⟨i.1, hi⟩ else aFin
        have hsel'_mono : StrictMono sel' := by
          intro i j hij
          dsimp only [sel']
          by_cases hj : j.1 < fc_a
          · have hi : i.1 < fc_a := by wr_omega
            simp only [hi, hj, ↓reduceDIte]
            exact hsel_mono (show (⟨i.1, hi⟩ : Fin fc_a) < ⟨j.1, hj⟩ from hij)
          · have hi : i.1 < fc_a := by wr_omega
            simp only [hi, hj, ↓reduceDIte]
            exact hsel_lt ⟨i.1, hi⟩
        have hOT_val' := outTbl_extend_valid hinv_10 hfc_lt hOT_val hval_new.1
        refine ⟨sel', hsel'_mono, ?_, ?_, hOT_val', ?_, ?_⟩
        · intro i; dsimp only [sel']; split_ifs with hi
          · have := hsel_lt ⟨i.1, hi⟩; wr_omega
          · exact Nat.lt_succ_self a
        · intro i; dsimp only [sel']; split_ifs with hi
          · exact hsel_good ⟨i.1, hi⟩
          · exact hgood_a
        · intro i hi_s
          rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hi | hi
          · have hsel_i : sel' i = sel ⟨i.1, hi⟩ := by simp [sel', hi]
            have hget_s : (sls_a ++ [sNew])[i.1]'hi_s =
                sls_a[i.1]'(by have := hOT_val.1; wr_omega) := List.getElem_append_left (by have := hOT_val.1; wr_omega)
            rw [hsel_i, hget_s]; exact hsl_val ⟨i.1, hi⟩ (by have := hOT_val.1; wr_omega)
          · have hsel_i : sel' i = aFin := by simp [sel', show ¬ i.1 < fc_a by wr_omega]
            have hget_s : (sls_a ++ [sNew])[i.1]'hi_s = sNew := by
              have : i.1 = sls_a.length := by have := hOT_val.1; wr_omega
              simp [this]
            rw [hsel_i, hget_s]; exact ⟨hdz_i, hval_new⟩
        · intro hfc1_lt b hb_lt hb_good
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb_lt with hb_old | hb_eq
          · obtain ⟨i, hi_eq⟩ := hcomp hfc_lt b hb_old hb_good
            exact ⟨⟨i.1, by wr_omega⟩, by simp [sel', i.2, hi_eq]⟩
          · exact ⟨⟨fc_a, Nat.lt_succ_self fc_a⟩, by simp [sel']; exact (Fin.ext hb_eq).symm⟩
  · -- Loop exit (`a = t_v`)
    rcases hinv_11 with ⟨sel, hsel_mono, hsel_lt, hsel_good, hOT_val, hsl_val, hcomp⟩
    have hrem_tail_le : remTail ≤ remC_a := by wr_omega
    have hvEnd_le : curO_a ≤ outArena + arenaSize := by wr_omega
    -- Split `Assn.free curO_a remC_a` into `Assn.free curO_a remTail` + tail (dropped to `gc`)
    have hsplit_end : Assn.free curO_a remC_a =
        Assn.free curO_a remTail * Assn.free (curO_a + remTail) (remC_a - remTail) := by
      rw [← free_split_eq]; congr 1; wr_omega
    sep_apply hsplit_end
    have hex_post :
        ∃ sel : Fin fc_a → Fin (claim13AT p),
          StrictMono sel ∧
          (∀ i : Fin fc_a, IsGoodCand hG W H_drawn H_sub Z (sel i)) ∧
          FlatOutTblValid p h fc_a sel sls_a oT_a ∧
          (∀ (i : Fin fc_a) (hi : i.1 < sls_a.length),
            ∃ hdz_int : Disjoint (candSubwallInterior hh W (sel i)).verts (Z : Set ℕ),
              FlatRendSlotValid w C_disk hh W Z (sel i) hdz_int (sls_a[i.1]'hi)) ∧
          (fc_a < p * p → ∀ b : Fin (claim13AT p), IsGoodCand hG W H_drawn H_sub Z b →
            ∃ i : Fin fc_a, sel i = b) :=
      ⟨sel, hsel_mono, hsel_good, hOT_val, hsl_val, fun hlt b hb =>
        hcomp hlt b (ht_eq.symm ▸ b.2) hb⟩
    sep_run
  · -- Initial budget & invariant
    have hmul : t_v * (stepC_v + 65) + t_v * 9 ≤ t_v * (stepC_v + 80) := by
      have : t_v * (stepC_v + 65) + t_v * 9 = t_v * (stepC_v + 74) := by ring
      rw [this]; exact Nat.mul_le_mul_left t_v (by wr_omega)
    unfold claim13AFlatScanCost; rw [← hstepC_v]; simp only [Nat.sub_zero]; wr_omega
  · refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, ⟨rfl, fun i _ => Fin.elim0 i⟩, fun i _ => Fin.elim0 i,
      fun _ _ hb _ => by wr_omega⟩

end MinorDecomp.Wall

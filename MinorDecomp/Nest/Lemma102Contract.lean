module

public import MinorDecomp.Nest.Lemma102
public import MinorDecomp.Nest.CropAlgo
public import MinorDecomp.Surface.CylEncode
public import MinorDecomp.Nest.Lemma108Statement
import WordRAM.Entry
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.2 Word-RAM Contracts, Budgets, and Pure Helpers (`lem:classify-disk`)

This file defines the Word-RAM contracts, time/space envelopes, and pure mathematical helper
lemmas used by `MinorDecomp/Nest/Lemma102Algo.lean` to verify the deterministic Word-RAM program
for **Lemma 10.2** (`\label{lem:classify-disk}`, Section 10) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in
Almost-Linear Time* (version of November 27, 2026).

## Contents

1. **Universal monotone parameter-supremum envelopes (`sumUpTo`, `supParamMono`, `monoSize2`)**
   and output encodings (`encodeDeletedRendition`, `IsDeletedRenditionAnswer`, `IsNodeAnswer`).
2. **Lemma 10.8 Word-RAM interface (`DiskSplitContract`):** `mEntrySpec`, `initEntrySpec`,
   `prepEntrySpec`, `splitEntrySpec`, `pasteEntrySpec`, all using ONE deterministic `Module String`
   with direct `2 ^ w` preconditions. `splitEntrySpec` gives the full output `Lemma108Out` of
   Lemma 10.8. The program of Lemma 10.2 reads it in the weaker form `splitOutSpec`. The states
   have a `StateFormat`, in which the standard encoding of every banked cylinder is a state.
3. **Lemma 10.2 budgets and specifications:** `maxCylOrder`, `fillNodeBud`, `fillRecBud`,
   `fillMainBud`, `powNatSpec`, `fillRecSpec`, `fillMainSpec`, and `almostLinear_fillMainBud`.
4. **Pure math bridges:** `twoHoleDisk_child_size_sum_le`, `cropHit_extract_perm`,
   `no_cross_of_rootBranchState`, `nodeCropInput_X_props`, `nodeCropInput_interp`,
   `miss_nodeAnswer`, `hit_nodeAnswer`, `hit_branch_derive`, and `fillHit_split_math`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-! ## 1. Envelopes, output encodings, and root banked cylinder -/

/-- Bounded sum `∑_{j < n} f j` (computable helper for bounding parameter suprema). -/
def sumUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

/-- Pointwise monotone and parameter-bounded envelope of a 1-parameter cost `T : ℕ → ℕ → ℕ` over
all `j ≤ U pb` and sizes `s' ≤ s`. -/
def supParamMono (U : ℕ × ℕ → ℕ) (T : ℕ → ℕ → ℕ) (pb : ℕ × ℕ) (s : ℕ) : ℕ :=
  (Finset.range (U pb + 1)).sup fun j => (Finset.range (s + 1)).sup (T j)

/-- Pointwise monotone envelope of a 2-parameter cost `T : ℕ × ℕ → ℕ → ℕ` over sizes `s' ≤ s`. -/
def monoSize2 (T : ℕ × ℕ → ℕ → ℕ) (pb : ℕ × ℕ) (s : ℕ) : ℕ :=
  (Finset.range (s + 1)).sup (T pb)

/-- Word-RAM encoding of a deleted disk rendition `(Zlist, R')`: `encList Zlist ++ R'.encode`.
When `Zlist = []`, this equals `0 :: R'.encode`. -/
def encodeDeletedRendition (Zlist : List ℕ) (R' : Rendition) : List ℕ :=
  encList Zlist ++ R'.encode

/-- Valid Lemma 10.2 output for society `S` with bound `T`: a duplicate-free list `Zlist` of at
most `T` nonsociety vertices and a rendition `R'` of `S - Zlist.toFinset` of breadth `≤ T`,
depth `≤ T`, and pairwise disjoint closed vortex disks. -/
def IsDeletedRenditionAnswer (S : Society) (T : ℕ) (out : List ℕ) : Prop :=
  ∃ (Zlist : List ℕ) (R' : Rendition),
    out = encodeDeletedRendition Zlist R' ∧
    Zlist.Nodup ∧
    Zlist.toFinset.card ≤ T ∧
    (∀ z ∈ Zlist.toFinset, z < S.graph.n ∧ z ∉ S.sites) ∧
    R'.IsRenditionAfterDelete S Zlist.toFinset ∧
    R'.breadth ≤ T ∧
    R'.DepthAtMostOn S.graph T ∧
    R'.ClosedVortexDisksDisjoint

/-- Node-level output predicate for `fillRec` with parameters `(S, delCap, brCap, depCap)`. -/
def IsNodeAnswer (S : Society) (delCap brCap depCap : ℕ) (out : List ℕ) : Prop :=
  ∃ (Zlist : List ℕ) (R' : Rendition),
    out = encodeDeletedRendition Zlist R' ∧
    Zlist.Nodup ∧
    Zlist.toFinset.card ≤ delCap ∧
    (∀ z ∈ Zlist.toFinset, z < S.graph.n ∧ z ∉ S.sites) ∧
    R'.IsRenditionAfterDelete S Zlist.toFinset ∧
    R'.breadth ≤ brCap ∧
    R'.DepthAtMostOn S.graph depCap ∧
    R'.ClosedVortexDisksDisjoint

/-! ## 2. Word-RAM contract for Lemma 10.8 (`DiskSplitContract`) -/

/-- Helper predicate describing the exact restriction inputs `(eMask, rayEdges, delV, X)` prepared
for Lemma 10.4 at node `(S, cyl)` with inner order `x` and `u = t / 32`. -/
def IsNodeCropInput {S : Society} {t : ℕ} (cyl : BankedCylinder S t)
    (x u : ℕ) (hxu : x + u ≤ t / 2) (h6u : 6 * u + 13 ≤ t)
    (eMask rayEdges delV X : List ℕ) : Prop :=
  eMask.length = S.graph.m ∧
  delV.length = S.graph.n ∧
  rayEdges.length ≤ S.graph.m ∧
  X = List.ofFn (fun i : Fin u => (cyl.red ⟨x + i.1, by wr_omega⟩).first) ++
      List.ofFn (fun j : Fin u => (cyl.blue ⟨x + j.1, by wr_omega⟩).first) ∧
  (∀ e < S.graph.m, eMask.getD e 0 ≠ 0 ↔
    e ∈ (cyl.T.innerSubgraph cyl.arcChoice
      (cyl.T.fullTrace cyl.hR (cyl.hN.grounded ⟨6 * u + 10, by wr_omega⟩)
        (cyl.hN.avoids_center ⟨6 * u + 10, by wr_omega⟩))).edges) ∧
  (∀ i : Fin u, ∀ e ∈ (cyl.red ⟨x + i.1, by wr_omega⟩).edges, e ∈ rayEdges) ∧
  (∀ j : Fin u, ∀ e ∈ (cyl.blue ⟨x + j.1, by wr_omega⟩).edges, e ∈ rayEdges) ∧
  (∀ e ∈ rayEdges,
    (∃ i : Fin u, e ∈ (cyl.red ⟨x + i.1, by wr_omega⟩).edges) ∨
    (∃ j : Fin u, e ∈ (cyl.blue ⟨x + j.1, by wr_omega⟩).edges)) ∧
  (∀ v < S.graph.n, (v ∈ S.sites ∧ v ∉ X) → delV.getD v 0 ≠ 0) ∧
  (∀ v < S.graph.n, delV.getD v 0 ≠ 0 → v ∈ S.sites ∧ v ∉ X)

/-- Specification of `mEntry`: computes `m(p, B)` at run time in time/space `T_m (p, B)`. -/
def mEntrySpec (w : ℕ) (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) :
    Spec (ℕ × ℕ × ℕ) where
  pre := fun (p, B, rem) args => ⨆ hp : ℕ,
    ⌜args = [p, B, hp] ∧ 5 ≤ p ∧ 2 ≤ B ∧
      hp + T_m (p, B) + rem < 2 ^ w⌝ *
    Assn.free hp (T_m (p, B) + rem) * $ (T_m (p, B) : ℤ)
  post := fun (p, B, rem) args v => ⨆ hp : ℕ,
    ⌜args = [p, B, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + T_m (p, B)⌝ *
    (hp ↦ m p B) *
    Assn.block (hp + 1) (v - (hp + 1)) *
    Assn.free v rem

/-- Logical index for `initEntrySpec`. -/
structure InitEntryIdx (m : ℕ → ℕ → ℕ) where
  p : ℕ
  B : ℕ
  S : Society
  cyl₀ : BankedCylinder S ((m p B) ^ (3 * B - 2))
  inEnc : List ℕ
  rem : ℕ

/-- Specification of `initEntry`: initializes the root banked cylinder `cyl₀` of order
`t₀ = m(p, B) ^ (3 * B - 2)` from the encoded root input `inEnc`. Its time and memory
`T_init (p, B) (S.size + inEnc.length)` count the length of the input as stored: the encoding of a
cylinder is not bounded by the size of its society, since a rendition may have cells or flags
that hold no vertex. -/
def initEntrySpec (w : ℕ) (m : ℕ → ℕ → ℕ) (T_init : ℕ × ℕ → ℕ → ℕ)
    (RootRep : ∀ (p B : ℕ) (S : Society),
      BankedCylinder S ((m p B) ^ (3 * B - 2)) → List ℕ → Prop)
    (StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop) :
    Spec (InitEntryIdx m) where
  pre := fun idx args => ⨆ (inPtr : ℕ) (hp : ℕ),
    ⌜args = [idx.p, idx.B, (m idx.p idx.B) ^ (3 * idx.B - 2), inPtr, idx.inEnc.length, hp] ∧
      5 ≤ idx.p ∧ 2 ≤ idx.B ∧ idx.S.IsValid ∧
      RootRep idx.p idx.B idx.S idx.cyl₀ idx.inEnc ∧
      inPtr + idx.inEnc.length < 2 ^ w ∧
      hp + T_init (idx.p, idx.B) (idx.S.size + idx.inEnc.length) + idx.rem < 2 ^ w⌝ *
    Assn.list inPtr idx.inEnc *
    Assn.free hp (T_init (idx.p, idx.B) (idx.S.size + idx.inEnc.length) + idx.rem) *
    $ (T_init (idx.p, idx.B) (idx.S.size + idx.inEnc.length) : ℤ)
  post := fun idx args v => ⨆ (inPtr : ℕ) (hp : ℕ) (stPtr : ℕ) (stEnc : List ℕ),
    ⌜args = [idx.p, idx.B, (m idx.p idx.B) ^ (3 * idx.B - 2), inPtr, idx.inEnc.length, hp] ∧
      hp + 2 ≤ stPtr ∧ stPtr + stEnc.length ≤ v ∧
      v ≤ hp + T_init (idx.p, idx.B) (idx.S.size + idx.inEnc.length) ∧
      StateRep idx.p idx.B ((m idx.p idx.B) ^ (3 * idx.B - 2)) idx.S idx.cyl₀ stEnc⌝ *
    Assn.list inPtr idx.inEnc *
    (hp ↦ stPtr) * (hp + 1 ↦ stEnc.length) *
    Assn.block (hp + 2) (stPtr - (hp + 2)) *
    Assn.list stPtr stEnc *
    Assn.block (stPtr + stEnc.length) (v - (stPtr + stEnc.length)) *
    Assn.free v idx.rem

/-- Logical index for `prepEntrySpec`. -/
structure PrepEntryIdx where
  p : ℕ
  B : ℕ
  t : ℕ
  x : ℕ
  S : Society
  cyl : BankedCylinder S t
  stEnc : List ℕ
  rem : ℕ

/-- Specification of `prepEntry`: extracts the 6 consecutive arrays `(S.encode, S.graph.encode,
eMask, rayEdges, delV, X)` starting at `hp + 9`, with a 9-word pointer/length header at
`hp .. hp + 8`. Its time and memory `T_prep (p, B) (S.size + stEnc.length)` count the state as
stored. -/
def prepEntrySpec (w : ℕ) (T_prep : ℕ × ℕ → ℕ → ℕ)
    (StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop) :
    Spec PrepEntryIdx where
  pre := fun idx args => ⨆ (stPtr : ℕ) (hp : ℕ),
    ⌜args = [idx.p, idx.B, idx.t, idx.x, stPtr, idx.stEnc.length, hp] ∧
      5 ≤ idx.p ∧ 2 ≤ idx.B ∧ idx.S.IsValid ∧
      4 ≤ idx.t / 32 ∧ idx.x + 2 * (idx.t / 32) ≤ idx.t / 2 ∧ 6 * (idx.t / 32) + 13 ≤ idx.t ∧
      StateRep idx.p idx.B idx.t idx.S idx.cyl idx.stEnc ∧
      stPtr + idx.stEnc.length < 2 ^ w ∧
      hp + T_prep (idx.p, idx.B) (idx.S.size + idx.stEnc.length) + idx.rem < 2 ^ w⌝ *
    Assn.list stPtr idx.stEnc *
    Assn.free hp (T_prep (idx.p, idx.B) (idx.S.size + idx.stEnc.length) + idx.rem) *
    $ (T_prep (idx.p, idx.B) (idx.S.size + idx.stEnc.length) : ℤ)
  post := fun idx args v =>
    ⨆ (stPtr : ℕ) (hp : ℕ) (eMask : List ℕ) (rayEdges : List ℕ) (delV : List ℕ) (X : List ℕ),
      let sPtr := hp + 9
      let gPtr := sPtr + idx.S.encode.length
      let eMaskPtr := gPtr + idx.S.graph.encode.length
      let rayPtr := eMaskPtr + eMask.length
      let delPtr := rayPtr + rayEdges.length
      let xPtr := delPtr + delV.length
      ⌜args = [idx.p, idx.B, idx.t, idx.x, stPtr, idx.stEnc.length, hp] ∧
        xPtr + X.length ≤ v ∧ v ≤ hp + T_prep (idx.p, idx.B) (idx.S.size + idx.stEnc.length) ∧
        ∃ (hxu : idx.x + idx.t / 32 ≤ idx.t / 2) (h6u : 6 * (idx.t / 32) + 13 ≤ idx.t),
          IsNodeCropInput idx.cyl idx.x (idx.t / 32) hxu h6u eMask rayEdges delV X⌝ *
      Assn.list stPtr idx.stEnc *
      (hp ↦ sPtr) * (hp + 1 ↦ idx.S.encode.length) *
      (hp + 2 ↦ gPtr) * (hp + 3 ↦ eMaskPtr) *
      (hp + 4 ↦ rayPtr) * (hp + 5 ↦ rayEdges.length) *
      (hp + 6 ↦ delPtr) * (hp + 7 ↦ xPtr) *
      (hp + 8 ↦ idx.S.graph.encode.length) *
      Assn.list sPtr idx.S.encode *
      Assn.list gPtr idx.S.graph.encode *
      Assn.list eMaskPtr eMask *
      Assn.list rayPtr rayEdges *
      Assn.list delPtr delV *
      Assn.list xPtr X *
      Assn.block (xPtr + X.length) (v - (xPtr + X.length)) *
      Assn.free v idx.rem

/-- The children of a split in the form the program of Lemma 10.2 reads them (the counterpart of
`DiskSplitHyp.split`). `Lemma108Out.toSplitOutput` gets it from the output of Lemma 10.8. -/
structure SplitOutput (p B x : ℕ) (mVal : ℕ) {S : Society} {t : ℕ}
    (cyl : BankedCylinder S t) (ht2 : 2 ≤ t) (hx1 : 1 ≤ x) where
  Z_del : Finset ℕ
  S₁ : Society
  S₂ : Society
  V₁ : Set ℕ
  E₁ : Set ℕ
  V₂ : Set ℕ
  E₂ : Set ℕ
  Ω₁ : List ℕ
  Ω₂ : List ℕ
  emb₁ : SocietyEmbed S₁ S.graph V₁ E₁ Ω₁
  emb₂ : SocietyEmbed S₂ S.graph V₂ E₂ Ω₂
  D : TwoHoleDisk S.graph
    {v | v < S.graph.n ∧ v ∉ Z_del}
    {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
      (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
    S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂
  cyl₁ : BankedCylinder S₁ x
  cyl₂ : BankedCylinder S₂ x
  hZdel_card : Z_del.card ≤ mVal
  hZdel_ok : ∀ z ∈ Z_del, z < S.graph.n ∧ z ∉ S.sites
  hS₁ : S₁.IsValid
  hS₂ : S₂.IsValid
  redMap₁ : Fin (x / 2) → Fin (t / 2)
  blueMap₁ : Fin (x / 2) → Fin (t / 2)
  redMap₂ : Fin (x / 2) → Fin (t / 2)
  blueMap₂ : Fin (x / 2) → Fin (t / 2)
  hr1_inj : Function.Injective redMap₁
  hb1_inj : Function.Injective blueMap₁
  hr2_inj : Function.Injective redMap₂
  hb2_inj : Function.Injective blueMap₂
  hw1 : DiskSplitChildWitness (B := B) ht2 hx1 cyl cyl₁ redMap₁ blueMap₁
  hw2 : DiskSplitChildWitness (B := B) ht2 hx1 cyl cyl₂ redMap₂ blueMap₂

/-- Bundled witness of a crooked `(t / 32)`-transaction hit from Lemma 10.4. -/
def IsCrookedHitWitness {S : Society} {t : ℕ} (cyl : BankedCylinder S t) (x : ℕ)
    (Q : Transaction) : Prop :=
  Q.IsTransaction S ∧ Q.IsCrooked S.sites ∧ Q.paths.length = t / 32 ∧
  ∃ (hu : 4 ≤ t / 32) (hxu : x + t / 32 ≤ t / 2) (h6u : 6 * (t / 32) + 12 < t)
    (π : Equiv.Perm (Fin (t / 32))),
    π ⟨0, by wr_omega⟩ ≠ ⟨t / 32 - 1, by wr_omega⟩ ∧
    (Q.paths.map fun P => (P.first, P.last)) =
      bijectionPairs
        (fun i : Fin (t / 32) => (cyl.red ⟨x + i.1, by wr_omega⟩).first)
        (fun j : Fin (t / 32) => (cyl.blue ⟨x + j.1, by wr_omega⟩).first) π ∧
    IsCoterminal Q.paths
      (List.ofFn (fun i : Fin (t / 32) => cyl.red ⟨x + i.1, by wr_omega⟩) ++
       List.ofFn (fun j : Fin (t / 32) => cyl.blue ⟨x + j.1, by wr_omega⟩))
      (cyl.outerAt ⟨6 * (t / 32) + 12, h6u⟩)

/-- Logical index for `splitEntrySpec`. -/
structure SplitEntryIdx where
  p : ℕ
  B : ℕ
  t : ℕ
  x : ℕ
  S : Society
  cyl : BankedCylinder S t
  Q : Transaction
  stEnc : List ℕ
  rem : ℕ

/-- The split in the form the program of Lemma 10.2 reads it: `splitEntrySpec` with the output
`SplitOutput` (the counterpart of `DiskSplitHyp.split`) in place of `Lemma108Out`. A program that
meets `splitEntrySpec` meets this spec (`splitOutSpec_of_entry`). -/
def splitOutSpec (w : ℕ) (m : ℕ → ℕ → ℕ) (T_split : ℕ × ℕ × ℕ → ℕ → ℕ)
    (StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop)
    (GlueRep : ∀ (S S₁ S₂ : Society) (Z_del : Finset ℕ)
      {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ},
      SocietyEmbed S₁ S.graph V₁ E₁ Ω₁ → SocietyEmbed S₂ S.graph V₂ E₂ Ω₂ →
      TwoHoleDisk S.graph
        {v | v < S.graph.n ∧ v ∉ Z_del}
        {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
        S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂ → List ℕ → Prop) :
    Spec SplitEntryIdx where
  pre := fun idx args => ⨆ (stPtr : ℕ) (txPtr : ℕ) (hp : ℕ),
    ⌜args = [idx.p, idx.B, idx.t, idx.x, stPtr, idx.stEnc.length, txPtr, idx.Q.encode.length, hp] ∧
      5 ≤ idx.p ∧ 2 ≤ idx.B ∧ 2 ∣ idx.x ∧ m idx.p idx.B ≤ idx.x ∧ idx.t = m idx.p idx.B * idx.x ∧
      idx.S.IsValid ∧ ¬ (completeGraph idx.p).HasMinor idx.S.graph ∧
      (∃ ht1 : 1 ≤ idx.t, ¬ HasDisjointCrossingPairs idx.S idx.cyl.allRadials
        (idx.cyl.outerAt ⟨idx.t - 1, by wr_omega⟩) idx.B) ∧
      IsCrookedHitWitness idx.cyl idx.x idx.Q ∧
      StateRep idx.p idx.B idx.t idx.S idx.cyl idx.stEnc ∧
      stPtr + idx.stEnc.length < 2 ^ w ∧
      txPtr + idx.Q.encode.length < 2 ^ w ∧
      hp + T_split (idx.p, idx.B, idx.x) (idx.S.size + idx.stEnc.length) + idx.rem < 2 ^ w⌝ *
    Assn.list stPtr idx.stEnc * Assn.list txPtr idx.Q.encode *
    Assn.free hp (T_split (idx.p, idx.B, idx.x) (idx.S.size + idx.stEnc.length) + idx.rem) *
    $ (T_split (idx.p, idx.B, idx.x) (idx.S.size + idx.stEnc.length) : ℤ)
  post := fun idx args v =>
    ⨆ (stPtr : ℕ) (txPtr : ℕ) (hp : ℕ) (st1Enc : List ℕ) (st2Enc : List ℕ) (glueEnc : List ℕ)
      (ht2 : 2 ≤ idx.t) (hx1 : 1 ≤ idx.x) (out : SplitOutput idx.p idx.B idx.x (m idx.p idx.B) idx.cyl ht2 hx1),
      let st1Ptr := hp + 6
      let st2Ptr := st1Ptr + st1Enc.length
      let gluePtr := st2Ptr + st2Enc.length
      ⌜args = [idx.p, idx.B, idx.t, idx.x, stPtr, idx.stEnc.length, txPtr, idx.Q.encode.length, hp] ∧
        gluePtr + glueEnc.length ≤ v ∧
        v ≤ hp + T_split (idx.p, idx.B, idx.x) (idx.S.size + idx.stEnc.length) ∧
        StateRep idx.p idx.B idx.x out.S₁ out.cyl₁ st1Enc ∧
        StateRep idx.p idx.B idx.x out.S₂ out.cyl₂ st2Enc ∧
        GlueRep idx.S out.S₁ out.S₂ out.Z_del out.emb₁ out.emb₂ out.D glueEnc⌝ *
      Assn.list stPtr idx.stEnc * Assn.list txPtr idx.Q.encode *
      (hp ↦ st1Ptr) * (hp + 1 ↦ st1Enc.length) *
      (hp + 2 ↦ st2Ptr) * (hp + 3 ↦ st2Enc.length) *
      (hp + 4 ↦ gluePtr) * (hp + 5 ↦ glueEnc.length) *
      Assn.list st1Ptr st1Enc *
      Assn.list st2Ptr st2Enc *
      Assn.list gluePtr glueEnc *
      Assn.block (gluePtr + glueEnc.length) (v - (gluePtr + glueEnc.length)) *
      Assn.free v idx.rem

/-- The matching of a transaction: `Q` joins red radial path `x + i` to blue radial path `x + π i`
of `cyl`, for every `i < t/32`. -/
def IsHitMatching {S : Society} {t : ℕ} (cyl : BankedCylinder S t) (x : ℕ) (Q : Transaction)
    (π : Equiv.Perm (Fin (t / 32))) : Prop :=
  ∃ hxu : x + t / 32 ≤ t / 2,
    (Q.paths.map fun P => (P.first, P.last)) =
      bijectionPairs (fun i : Fin (t / 32) => (cyl.red ⟨x + i.1, by wr_omega⟩).first)
        (fun j : Fin (t / 32) => (cyl.blue ⟨x + j.1, by wr_omega⟩).first) π

/-- Specification of `splitEntry` (Word-RAM Lemma 10.8): splits `(S, cyl)` of order `t = m * x`
using the crooked `(t / 32)`-transaction `Q` into two child states `st1Enc, st2Enc` and pasting
glue `glueEnc`, placed consecutively starting at `hp + 6` with a 6-word header at `hp .. hp + 5`.
The output certifies all of Lemma 10.8: a `Lemma108Out` for the matching `π` of `Q`, whose child
cylinders the two states store and whose deletions, disk and embeddings the glue stores. Its time
and memory `T_split (p, B, x) s` depend on `x`, as in Lemma 10.8 ("`O_{p,B,x}(s)`"), with
`s = S.size + stEnc.length`: the split hands the whole cylinder to Lemma 10.7, so it counts the
state as stored. -/
def splitEntrySpec (w : ℕ) (m : ℕ → ℕ → ℕ) (T_split : ℕ × ℕ × ℕ → ℕ → ℕ)
    (StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop)
    (GlueRep : ∀ (S S₁ S₂ : Society) (Z_del : Finset ℕ)
      {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ},
      SocietyEmbed S₁ S.graph V₁ E₁ Ω₁ → SocietyEmbed S₂ S.graph V₂ E₂ Ω₂ →
      TwoHoleDisk S.graph
        {v | v < S.graph.n ∧ v ∉ Z_del}
        {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
        S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂ → List ℕ → Prop) :
    Spec SplitEntryIdx where
  pre := (splitOutSpec w m T_split StateRep GlueRep).pre
  post := fun idx args v =>
    ⨆ (stPtr : ℕ) (txPtr : ℕ) (hp : ℕ) (st1Enc : List ℕ) (st2Enc : List ℕ) (glueEnc : List ℕ)
      (ht2 : 2 ≤ idx.t) (hx1 : 1 ≤ idx.x) (π : Equiv.Perm (Fin (idx.t / 32)))
      (out : Lemma108Out idx.B idx.x idx.cyl ht2 hx1 π (m idx.p idx.B)),
      let st1Ptr := hp + 6
      let st2Ptr := st1Ptr + st1Enc.length
      let gluePtr := st2Ptr + st2Enc.length
      ⌜args = [idx.p, idx.B, idx.t, idx.x, stPtr, idx.stEnc.length, txPtr, idx.Q.encode.length,
          hp] ∧
        gluePtr + glueEnc.length ≤ v ∧
        v ≤ hp + T_split (idx.p, idx.B, idx.x) (idx.S.size + idx.stEnc.length) ∧
        IsHitMatching idx.cyl idx.x idx.Q π ∧
        StateRep idx.p idx.B idx.x (out.Sc 0) (out.cylc 0) st1Enc ∧
        StateRep idx.p idx.B idx.x (out.Sc 1) (out.cylc 1) st2Enc ∧
        GlueRep idx.S (out.Sc 0) (out.Sc 1) out.Z (out.emb 0) (out.emb 1) out.disk glueEnc⌝ *
      Assn.list stPtr idx.stEnc * Assn.list txPtr idx.Q.encode *
      (hp ↦ st1Ptr) * (hp + 1 ↦ st1Enc.length) *
      (hp + 2 ↦ st2Ptr) * (hp + 3 ↦ st2Enc.length) *
      (hp + 4 ↦ gluePtr) * (hp + 5 ↦ glueEnc.length) *
      Assn.list st1Ptr st1Enc *
      Assn.list st2Ptr st2Enc *
      Assn.list gluePtr glueEnc *
      Assn.block (gluePtr + glueEnc.length) (v - (gluePtr + glueEnc.length)) *
      Assn.free v idx.rem

/-- Logical index for `pasteEntrySpec`. -/
structure PasteEntryIdx where
  p : ℕ
  B : ℕ
  del1 : ℕ
  del2 : ℕ
  br1 : ℕ
  br2 : ℕ
  dep : ℕ
  S : Society
  S₁ : Society
  S₂ : Society
  Z_del : Finset ℕ
  V₁ : Set ℕ
  E₁ : Set ℕ
  V₂ : Set ℕ
  E₂ : Set ℕ
  Ω₁ : List ℕ
  Ω₂ : List ℕ
  emb₁ : SocietyEmbed S₁ S.graph V₁ E₁ Ω₁
  emb₂ : SocietyEmbed S₂ S.graph V₂ E₂ Ω₂
  D : TwoHoleDisk S.graph
    {v | v < S.graph.n ∧ v ∉ Z_del}
    {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
      (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
    S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂
  glueEnc : List ℕ
  out1Enc : List ℕ
  out2Enc : List ℕ
  rem : ℕ

/-- Specification of `pasteEntry`: pastes two child deleted renditions `(out1Enc, out2Enc)` into
a `TwoHoleDisk` via `glueEnc`, producing the combined deleted rendition at `outPtr ∈ [hp + 2, v)`.
Its time and memory are `T_paste (p, B) sz`, where `sz` is the size of its input as stored: the
parent society, the glue and the two child answers. It copies the child renditions. -/
def pasteEntrySpec (w : ℕ) (T_paste : ℕ × ℕ → ℕ → ℕ)
    (GlueRep : ∀ (S S₁ S₂ : Society) (Z_del : Finset ℕ)
      {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ},
      SocietyEmbed S₁ S.graph V₁ E₁ Ω₁ → SocietyEmbed S₂ S.graph V₂ E₂ Ω₂ →
      TwoHoleDisk S.graph
        {v | v < S.graph.n ∧ v ∉ Z_del}
        {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
        S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂ → List ℕ → Prop) :
    Spec PasteEntryIdx where
  pre := fun idx args =>
    let sz := idx.S.size + idx.glueEnc.length + idx.out1Enc.length + idx.out2Enc.length
    ⨆ (gluePtr : ℕ) (out1Ptr : ℕ) (out2Ptr : ℕ) (hp : ℕ),
      ⌜args = [idx.p, idx.B, gluePtr, idx.glueEnc.length, out1Ptr, idx.out1Enc.length,
          out2Ptr, idx.out2Enc.length, hp] ∧
        idx.S₁.IsValid ∧ idx.S₂.IsValid ∧
        (∀ z ∈ idx.Z_del, z < idx.S.graph.n ∧ z ∉ idx.S.sites) ∧
        GlueRep idx.S idx.S₁ idx.S₂ idx.Z_del idx.emb₁ idx.emb₂ idx.D idx.glueEnc ∧
        IsNodeAnswer idx.S₁ idx.del1 idx.br1 idx.dep idx.out1Enc ∧
        IsNodeAnswer idx.S₂ idx.del2 idx.br2 idx.dep idx.out2Enc ∧
        gluePtr + idx.glueEnc.length < 2 ^ w ∧
        out1Ptr + idx.out1Enc.length < 2 ^ w ∧
        out2Ptr + idx.out2Enc.length < 2 ^ w ∧
        hp + T_paste (idx.p, idx.B) sz + idx.rem < 2 ^ w⌝ *
      Assn.list gluePtr idx.glueEnc * Assn.list out1Ptr idx.out1Enc * Assn.list out2Ptr idx.out2Enc *
      Assn.free hp (T_paste (idx.p, idx.B) sz + idx.rem) *
      $ (T_paste (idx.p, idx.B) sz : ℤ)
  post := fun idx args v =>
    let sz := idx.S.size + idx.glueEnc.length + idx.out1Enc.length + idx.out2Enc.length
    ⨆ (gluePtr : ℕ) (out1Ptr : ℕ) (out2Ptr : ℕ) (hp : ℕ) (outPtr : ℕ) (outEnc : List ℕ),
      ⌜args = [idx.p, idx.B, gluePtr, idx.glueEnc.length, out1Ptr, idx.out1Enc.length,
          out2Ptr, idx.out2Enc.length, hp] ∧
        hp + 2 ≤ outPtr ∧ outPtr + outEnc.length ≤ v ∧
        v ≤ hp + T_paste (idx.p, idx.B) sz ∧
        IsNodeAnswer idx.S (idx.Z_del.card + idx.del1 + idx.del2) (idx.br1 + idx.br2) idx.dep outEnc⌝ *
      Assn.list gluePtr idx.glueEnc * Assn.list out1Ptr idx.out1Enc * Assn.list out2Ptr idx.out2Enc *
      (hp ↦ outPtr) * (hp + 1 ↦ outEnc.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr outEnc *
      Assn.block (outPtr + outEnc.length) (v - (outPtr + outEnc.length)) *
      Assn.free v idx.rem

/-- A cost `T` is linear in the size: `T a s ≤ c a * (s + 1)` for a computable `c`. -/
def LinearCost {α : Type*} [Primcodable α] (T : α → ℕ → ℕ) : Prop :=
  ∃ c : α → ℕ, Computable c ∧ ∀ a s, T a s ≤ c a * (s + 1)

/-- A linear cost is almost linear. -/
theorem LinearCost.almostLinear {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    (h : LinearCost T) : AlmostLinear T := by
  obtain ⟨c, hc, hle⟩ := h
  refine AlmostLinear.of_le (fun a s => ?_) (AlmostLinear.linear hc hc)
  have := hle a s
  rw [Nat.mul_add, Nat.mul_one] at this
  exact this

/-- **A format for the states** of the fill of Lemma 10.2: `rep p B t S cyl stEnc` says that the
words `stEnc` store the banked cylinder `cyl` of order `t`. The standard encoding
`encodeBankedCylinder cyl` of every banked cylinder is a state (`std`), so the entries that read a
state (`prepEntrySpec`, `splitEntrySpec`) cover every banked cylinder of every order, as Lemma 10.8
covers every even `x ≥ m`. Other encodings may be states too. -/
structure StateFormat where
  rep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop
  std : ∀ (p B t : ℕ) (S : Society) (cyl : BankedCylinder S t),
    rep p B t S cyl (encodeBankedCylinder cyl)

/-- The format of the input of the fill of Lemma 10.2: the root banked cylinder written by
`encodeBankedCylinder` (`MinorDecomp/Surface/CylEncode.lean`). The program of Lemma 10.1 writes its
cylinder in this format (Lemma 10.1, step 3). -/
def bankedRootRep (m : ℕ → ℕ → ℕ) :
    ∀ (p B : ℕ) (S : Society), BankedCylinder S ((m p B) ^ (3 * B - 2)) → List ℕ → Prop :=
  fun _ _ _ cyl inEnc => inEnc = encodeBankedCylinder cyl

/-- **Word-RAM module contract of Lemma 10.8 (`lem:disk-split`)** consumed by Lemma 10.2's Word-RAM
program, for the function `m = hSplit.m` of the statement `hSplit` of Lemma 10.8: ONE deterministic
`Module String` (independent of `p, B`) implementing `mEntry`, `initEntry`, `prepEntry`,
`splitEntry`, and `pasteEntry` with direct `2 ^ w` preconditions. The costs are linear in the
size (`LinearCost`): `splitEntry` runs in time and memory `c (p, B, x) * (s + 1)` with `c`
computable, as Lemma 10.8 says ("The running time on size `s` is `O_{p,B,x}(s)`"), and
the other entries in `c (p, B) * (s + 1)`. The size `s` counts the input as stored: the society
and the state for `prepEntry` and `splitEntry`, the society and the input words for `initEntry`,
and the society, the glue and the child answers for `pasteEntry`. `initEntry` reads the root
banked cylinder in the format `encodeBankedCylinder`. The states have a `StateFormat`, in which
the standard encoding of every banked cylinder is a state, and `splitEntry` certifies the full
output `Lemma108Out` of Lemma 10.8. -/
def DiskSplitContract (hSplit : DiskSplitHyp) : Prop :=
  ∃ (T_m : ℕ × ℕ → ℕ)
    (T_init T_prep : ℕ × ℕ → ℕ → ℕ) (T_split : ℕ × ℕ × ℕ → ℕ → ℕ) (T_paste : ℕ × ℕ → ℕ → ℕ)
    (StateRep : StateFormat)
    (GlueRep : ∀ (S S₁ S₂ : Society) (Z_del : Finset ℕ)
      {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ},
      SocietyEmbed S₁ S.graph V₁ E₁ Ω₁ → SocietyEmbed S₂ S.graph V₂ E₂ Ω₂ →
      TwoHoleDisk S.graph
        {v | v < S.graph.n ∧ v ∉ Z_del}
        {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
        S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂ → List ℕ → Prop),
    Computable T_m ∧
    LinearCost T_init ∧ LinearCost T_prep ∧ LinearCost T_split ∧ LinearCost T_paste ∧
    ∃ (mod : Module String) (mEntry initEntry prepEntry splitEntry pasteEntry : String),
      mod.NoRand ∧ mod.names.Nodup ∧
      mEntry ∈ mod.names ∧ initEntry ∈ mod.names ∧ prepEntry ∈ mod.names ∧
      splitEntry ∈ mod.names ∧ pasteEntry ∈ mod.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), 6 < 2 ^ w → mod.Placed p idx →
        Meets w p (idx mEntry) (mEntrySpec w hSplit.m T_m) ∧
        Meets w p (idx initEntry)
          (initEntrySpec w hSplit.m T_init (bankedRootRep hSplit.m) StateRep.rep) ∧
        Meets w p (idx prepEntry) (prepEntrySpec w T_prep StateRep.rep) ∧
        Meets w p (idx splitEntry) (splitEntrySpec w hSplit.m T_split StateRep.rep GlueRep) ∧
        Meets w p (idx pasteEntry) (pasteEntrySpec w T_paste GlueRep)

/-! ## 3. Lemma 10.2 budgets and specifications -/

/-- Upper bound on the Lemma 10.4 / `Cylinder` order parameter `2 * (t₀ / 32)` for `(p, B)`. -/
def maxCylOrder (m : ℕ → ℕ → ℕ) (pb : ℕ × ℕ) : ℕ :=
  2 * ((m pb.1 pb.2) ^ (3 * pb.2 - 2) / 32)

/-- Per-node time/space budget of `fillRec` (monotone in `s` and uniform over all recursion
levels `rem ≤ 3 * B - 2`). -/
def fillNodeBud (m : ℕ → ℕ → ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ) (T_cyl : ℕ → ℕ → ℕ)
    (T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ) (pb : ℕ × ℕ) (s : ℕ) : ℕ :=
  2 + monoSize2 T_prep pb s +
  supParamMono (maxCylOrder m) (lemma104Budget T_RM) pb (2 * s) +
  supParamMono (maxCylOrder m) T_cyl pb s +
  monoSize2 T_split pb s +
  monoSize2 T_paste pb s + 800

/-- A bound on the size of a child of a node of size `s`: the size of a node is the size of its
society plus the length of its state. A child society is part of its parent society, and the
child state is written by the split, whose time is at most `monoSize2 T_split pb s`. -/
def childSize (T_split : ℕ × ℕ → ℕ → ℕ) (pb : ℕ × ℕ) (s : ℕ) : ℕ :=
  s + monoSize2 T_split pb s

/-- Recursive time/space budget of `fillRec` at remaining depth `rem` and node size `s` (the size
of the society plus the length of the state). A node pays its own work (`fillNodeBud`), the two
children at size at most `childSize T_split pb s`, and the paste. The paste reads the parent
society, the glue and the two child answers, so its size is at most the child size plus the two
child budgets. -/
def fillRecBud (m : ℕ → ℕ → ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ) (T_cyl : ℕ → ℕ → ℕ)
    (T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ) (pb : ℕ × ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | rem + 1, s =>
    fillNodeBud m T_RM T_cyl T_prep T_split T_paste pb s +
    2 * fillRecBud m T_RM T_cyl T_prep T_split T_paste pb rem (childSize T_split pb s) +
    monoSize2 T_paste pb (childSize T_split pb s +
      2 * fillRecBud m T_RM T_cyl T_prep T_split T_paste pb rem (childSize T_split pb s))

/-- Top-level time/space budget of `fillMain` (`O_{p,B}((s + 2)^{1 + o(1)})`), for the size `s`
of the society plus the length of the input. The root state has length at most
`monoSize2 T_init pb s`. -/
def fillMainBud (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ) (T_cyl : ℕ → ℕ → ℕ)
    (T_init T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ) (pb : ℕ × ℕ) (s : ℕ) : ℕ :=
  2 + T_m pb + (30 * (3 * pb.2 - 2) + 30) + T_init pb s +
  fillRecBud m T_RM T_cyl T_prep T_split T_paste pb (3 * pb.2 - 2) (s + monoSize2 T_init pb s) +
    300

/-- Specification of `powNat`: returns `base ^ exp` in `30 * exp + 30` steps. -/
def powNatSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (base, exp) args =>
    ⌜args = [base, exp] ∧ 1 ≤ base ∧ base ^ exp < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    $ ((30 * exp + 30 : ℕ) : ℤ)
  post := fun (base, exp) args v =>
    ⌜args = [base, exp] ∧ v = base ^ exp⌝

/-- Logical index for `fillRecSpec`. -/
structure FillRecIdx (m : ℕ → ℕ → ℕ) where
  p : ℕ
  B : ℕ
  rem : ℕ
  S_root : Society
  S : Society
  cyl_root : BankedCylinder S_root ((m p B) ^ (3 * B - 2))
  cyl : BankedCylinder S ((m p B) ^ rem)
  st : RootBranchState S_root cyl_root B (m p B) S cyl
  stEnc : List ℕ
  remFree : ℕ

/-- Specification of `fillRec`, verified by `meets_of_below` on remaining depth `rem`. -/
def fillRecSpec (w : ℕ) (m : ℕ → ℕ → ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ) (T_cyl : ℕ → ℕ → ℕ)
    (T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ)
    (StateRep : ℕ → ℕ → ∀ (t : ℕ) (S : Society), BankedCylinder S t → List ℕ → Prop) :
    Spec (FillRecIdx m) where
  pre := fun idx args =>
    ⨆ (stPtr : ℕ) (hp : ℕ),
      let bud := fillRecBud m T_RM T_cyl T_prep T_split T_paste (idx.p, idx.B) idx.rem
        (idx.S.size + idx.stEnc.length)
      ⌜args = [idx.p, idx.B, m idx.p idx.B, idx.rem, (m idx.p idx.B) ^ idx.rem,
          stPtr, idx.stEnc.length, hp] ∧
        5 ≤ idx.p ∧ 2 ≤ idx.B ∧ 1 ≤ idx.rem ∧ idx.rem ≤ 3 * idx.B - 2 ∧
        idx.S_root.IsValid ∧ idx.S.IsValid ∧
        ¬ (completeGraph idx.p).HasMinor idx.S.graph ∧
        (∃ ht01 : 1 ≤ (m idx.p idx.B) ^ (3 * idx.B - 2),
          ¬ HasDisjointCrossingPairs idx.S_root idx.cyl_root.allRadials
            (idx.cyl_root.outerAt ⟨(m idx.p idx.B) ^ (3 * idx.B - 2) - 1, by wr_omega⟩) idx.B) ∧
        idx.st.crossCount + idx.st.fanCount + idx.rem = 3 * idx.B - 2 ∧
        StateRep idx.p idx.B ((m idx.p idx.B) ^ idx.rem) idx.S idx.cyl idx.stEnc ∧
        6 < 2 ^ w ∧
        fillOrderBound m idx.p idx.B < 2 ^ w ∧
        6 * (idx.S.graph.n + idx.S.graph.m) + 3 < 2 ^ w ∧
        stPtr + idx.stEnc.length < 2 ^ w ∧
        hp + bud + idx.remFree < 2 ^ w⌝ *
      Assn.list stPtr idx.stEnc *
      Assn.free hp (bud + idx.remFree) * $ (bud : ℤ)
  post := fun idx args v =>
    ⨆ (stPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (outEnc : List ℕ),
      let bud := fillRecBud m T_RM T_cyl T_prep T_split T_paste (idx.p, idx.B) idx.rem
        (idx.S.size + idx.stEnc.length)
      ⌜args = [idx.p, idx.B, m idx.p idx.B, idx.rem, (m idx.p idx.B) ^ idx.rem,
          stPtr, idx.stEnc.length, hp] ∧
        hp + 2 ≤ outPtr ∧ outPtr + outEnc.length ≤ v ∧ v ≤ hp + bud ∧
        IsNodeAnswer idx.S ((m idx.p idx.B) ^ idx.rem) (2 ^ idx.rem)
          (36 * ((m idx.p idx.B) ^ idx.rem / 32) - 32) outEnc⌝ *
      Assn.list stPtr idx.stEnc *
      (hp ↦ outPtr) * (hp + 1 ↦ outEnc.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr outEnc *
      Assn.block (outPtr + outEnc.length) (v - (outPtr + outEnc.length)) *
      Assn.free v idx.remFree

/-- Logical index for `fillMainSpec`. -/
structure FillMainIdx (m : ℕ → ℕ → ℕ) where
  p : ℕ
  B : ℕ
  S : Society
  cyl₀ : BankedCylinder S ((m p B) ^ (3 * B - 2))
  inEnc : List ℕ
  remFree : ℕ

/-- Specification of `fillMain` (`"fill.main"`, Lemma 10.2 Word-RAM entry). The budget is
`fillMainBud` at `S.size + inEnc.length`: it counts the length of the input as stored, since the
encoding of a cylinder is not bounded by the size of its society. -/
def fillMainSpec (w : ℕ) (m : ℕ → ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) (T_RM : ℕ × ℕ → ℕ → ℕ)
    (T_cyl : ℕ → ℕ → ℕ) (T_init T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ)
    (RootRep : ∀ (p B : ℕ) (S : Society),
      BankedCylinder S ((m p B) ^ (3 * B - 2)) → List ℕ → Prop) :
    Spec (FillMainIdx m) where
  pre := fun idx args =>
    ⨆ (inPtr : ℕ) (hp : ℕ),
      let bud := fillMainBud m T_m T_RM T_cyl T_init T_prep T_split T_paste (idx.p, idx.B)
        (idx.S.size + idx.inEnc.length)
      ⌜args = [idx.p, idx.B, inPtr, idx.inEnc.length, hp] ∧
        5 ≤ idx.p ∧ 2 ≤ idx.B ∧ idx.S.IsValid ∧
        ¬ (completeGraph idx.p).HasMinor idx.S.graph ∧
        (∃ ht01 : 1 ≤ (m idx.p idx.B) ^ (3 * idx.B - 2),
          ¬ HasDisjointCrossingPairs idx.S idx.cyl₀.allRadials
            (idx.cyl₀.outerAt ⟨(m idx.p idx.B) ^ (3 * idx.B - 2) - 1, by wr_omega⟩) idx.B) ∧
        RootRep idx.p idx.B idx.S idx.cyl₀ idx.inEnc ∧
        6 < 2 ^ w ∧
        fillOrderBound m idx.p idx.B < 2 ^ w ∧
        6 * (idx.S.graph.n + idx.S.graph.m) + 3 < 2 ^ w ∧
        inPtr + idx.inEnc.length < 2 ^ w ∧
        hp + bud + idx.remFree < 2 ^ w⌝ *
      Assn.list inPtr idx.inEnc *
      Assn.free hp (bud + idx.remFree) * $ (bud : ℤ)
  post := fun idx args v =>
    ⨆ (inPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (outEnc : List ℕ),
      let bud := fillMainBud m T_m T_RM T_cyl T_init T_prep T_split T_paste (idx.p, idx.B)
        (idx.S.size + idx.inEnc.length)
      ⌜args = [idx.p, idx.B, inPtr, idx.inEnc.length, hp] ∧
        hp + 2 ≤ outPtr ∧ outPtr + outEnc.length ≤ v ∧ v ≤ hp + bud ∧
        IsDeletedRenditionAnswer idx.S (fillOrderBound m idx.p idx.B) outEnc⌝ *
      Assn.list inPtr idx.inEnc *
      (hp ↦ outPtr) * (hp + 1 ↦ outEnc.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr outEnc *
      Assn.block (outPtr + outEnc.length) (v - (outPtr + outEnc.length)) *
      Assn.free v idx.remFree

end

public section

/-! ## 4. Envelope, size, permutation, and branch-derivation helpers -/

theorem le_sumUpTo (f : ℕ → ℕ) {j n : ℕ} (hj : j < n) : f j ≤ sumUpTo f n := by
  induction n with
  | zero => wr_omega
  | succ k ih =>
    simp only [sumUpTo]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | rfl
    · exact le_trans (ih h) (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _

theorem computable_sumUpTo {α : Type*} [Primcodable α] {g : α → ℕ → ℕ}
    (hg : Computable₂ g) {U : α → ℕ} (hU : Computable U) :
    Computable (fun a => sumUpTo (g a) (U a)) := by
  have hrec0 : Computable (fun p : α × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun n ih => ih + g p.1 n) p.2) := by
    refine Computable.nat_rec (f := fun p : α × ℕ => p.2) (g := fun _ => 0)
      (h := fun p : α × ℕ => fun (n, ih) => ih + g p.1 n)
      Computable.snd (Computable.const 0) ?_
    exact Primrec.nat_add.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  have heq : (fun p : α × ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun n ih => ih + g p.1 n) p.2) =
      fun p : α × ℕ => sumUpTo (g p.1) p.2 := by
    funext ⟨a, n⟩
    induction n with
    | zero => rfl
    | succ k ih => simpa only [sumUpTo] using congrArg (· + g a k) ih
  rw [heq] at hrec0
  exact hrec0.comp (Computable.pair Computable.id hU)

theorem le_supParamMono {U : ℕ × ℕ → ℕ} {T : ℕ → ℕ → ℕ} {pb : ℕ × ℕ} {j s' s : ℕ}
    (hj : j ≤ U pb) (hs : s' ≤ s) :
    T j s' ≤ supParamMono U T pb s := by
  unfold supParamMono
  have h1 : T j s' ≤ (Finset.range (s + 1)).sup (T j) :=
    Finset.le_sup (f := T j) (Finset.mem_range.mpr (by wr_omega))
  have h2 : (Finset.range (s + 1)).sup (T j) ≤
      (Finset.range (U pb + 1)).sup (fun i => (Finset.range (s + 1)).sup (T i)) :=
    Finset.le_sup (f := fun i => (Finset.range (s + 1)).sup (T i))
      (Finset.mem_range.mpr (by wr_omega))
  exact le_trans h1 h2

theorem supParamMono_mono {U : ℕ × ℕ → ℕ} {T : ℕ → ℕ → ℕ} {pb : ℕ × ℕ} {s₁ s₂ : ℕ}
    (hs : s₁ ≤ s₂) : supParamMono U T pb s₁ ≤ supParamMono U T pb s₂ := by
  unfold supParamMono
  refine Finset.sup_le fun j hj => ?_
  have h1 : (Finset.range (s₁ + 1)).sup (T j) ≤ (Finset.range (s₂ + 1)).sup (T j) :=
    Finset.sup_mono (Finset.range_mono (by wr_omega))
  exact le_trans h1 (Finset.le_sup (f := fun i => (Finset.range (s₂ + 1)).sup (T i)) hj)

theorem almostLinear_supParamMono {U : ℕ × ℕ → ℕ} (hU : Computable U)
    {T : ℕ → ℕ → ℕ} (hT : AlmostLinear T) :
    AlmostLinear (supParamMono U T) := by
  obtain ⟨C, hC, hb⟩ := hT
  let C' : (ℕ × ℕ) → ℕ → ℕ := fun pb k => sumUpTo (fun j => C j k) (U pb + 1)
  have hC' : Computable₂ C' := by
    have hg : Computable₂ (fun (a : (ℕ × ℕ) × ℕ) (j : ℕ) => C j a.2) :=
      hC.comp Computable.snd (Computable.snd.comp Computable.fst)
    have hU' : Computable (fun a : (ℕ × ℕ) × ℕ => U a.1 + 1) :=
      Primrec.nat_add.to_comp.comp (hU.comp Computable.fst) (Computable.const 1)
    exact computable_sumUpTo hg hU'
  refine ⟨C', hC', fun pb s k => ?_⟩
  unfold supParamMono
  have hne : (Finset.range (U pb + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by wr_omega)⟩
  obtain ⟨j₀, hj₀, hmax_j⟩ := Finset.exists_mem_eq_sup _ hne
    (fun j => (Finset.range (s + 1)).sup (T j))
  rw [hmax_j]
  have hne_s : (Finset.range (s + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by wr_omega)⟩
  obtain ⟨s₀, hs₀, hmax_s⟩ := Finset.exists_mem_eq_sup _ hne_s (T j₀)
  rw [hmax_s]
  have hj' : j₀ < U pb + 1 := Finset.mem_range.mp hj₀
  have hs'' : s₀ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₀)
  have hCj : (C j₀ k : ℝ) ≤ (C' pb k : ℝ) := by exact_mod_cast le_sumUpTo (fun i => C i k) hj'
  have hexp : (0 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by positivity
  have hrp : ((s₀ : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) ≤
      ((s : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show s₀ + 2 ≤ s + 2 by wr_omega)) hexp
  calc (T j₀ s₀ : ℝ)
      ≤ (C j₀ k : ℝ) * ((s₀ : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := hb j₀ s₀ k
    _ ≤ (C' pb k : ℝ) * ((s : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
        mul_le_mul hCj hrp (by positivity) (by positivity)

theorem le_monoSize2 {T : ℕ × ℕ → ℕ → ℕ} {pb : ℕ × ℕ} {s' s : ℕ} (hs : s' ≤ s) :
    T pb s' ≤ monoSize2 T pb s :=
  Finset.le_sup (f := T pb) (Finset.mem_range.mpr (by wr_omega))

theorem monoSize2_mono {T : ℕ × ℕ → ℕ → ℕ} {pb : ℕ × ℕ} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    monoSize2 T pb s₁ ≤ monoSize2 T pb s₂ :=
  Finset.sup_mono (Finset.range_mono (by wr_omega))

theorem almostLinear_monoSize2 {T : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T) :
    AlmostLinear (monoSize2 T) := by
  obtain ⟨C, hC, hb⟩ := hT
  refine ⟨C, hC, fun pb s k => ?_⟩
  unfold monoSize2
  have hne : (Finset.range (s + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by wr_omega)⟩
  obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup _ hne (T pb)
  rw [hmax]
  have hs₀_le : s₀ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₀)
  have hexp : (0 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by positivity
  have hrp : ((s₀ : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) ≤
      ((s : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show s₀ + 2 ≤ s + 2 by wr_omega)) hexp
  exact le_trans (hb pb s₀ k) (mul_le_mul_of_nonneg_left hrp (Nat.cast_nonneg _))

theorem fillNodeBud_mono {m : ℕ → ℕ → ℕ} {T_RM : ℕ × ℕ → ℕ → ℕ} {T_cyl : ℕ → ℕ → ℕ}
    {T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ} {pb : ℕ × ℕ} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    fillNodeBud m T_RM T_cyl T_prep T_split T_paste pb s₁ ≤
    fillNodeBud m T_RM T_cyl T_prep T_split T_paste pb s₂ := by
  unfold fillNodeBud
  have h1 := monoSize2_mono (T := T_prep) (pb := pb) hs
  have h2 := supParamMono_mono (U := maxCylOrder m) (T := lemma104Budget T_RM) (pb := pb)
    (show 2 * s₁ ≤ 2 * s₂ by wr_omega)
  have h3 := supParamMono_mono (U := maxCylOrder m) (T := T_cyl) (pb := pb) hs
  have h4 := monoSize2_mono (T := T_split) (pb := pb) hs
  have h5 := monoSize2_mono (T := T_paste) (pb := pb) hs
  wr_omega

theorem childSize_mono {T_split : ℕ × ℕ → ℕ → ℕ} {pb : ℕ × ℕ} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    childSize T_split pb s₁ ≤ childSize T_split pb s₂ := by
  unfold childSize
  have := monoSize2_mono (T := T_split) (pb := pb) hs
  wr_omega

theorem le_childSize {T_split : ℕ × ℕ → ℕ → ℕ} {pb : ℕ × ℕ} {s s' a : ℕ} (hs : s' ≤ s)
    (ha : a ≤ T_split pb s) : s' + a ≤ childSize T_split pb s := by
  unfold childSize
  have := le_monoSize2 (T := T_split) (pb := pb) (le_refl s)
  wr_omega

/-- `fillRecBud` is monotone in the size. -/
theorem fillRecBud_mono {m : ℕ → ℕ → ℕ} {T_RM : ℕ × ℕ → ℕ → ℕ} {T_cyl : ℕ → ℕ → ℕ}
    {T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ} {pb : ℕ × ℕ} :
    ∀ (rem : ℕ) {s₁ s₂ : ℕ}, s₁ ≤ s₂ →
      fillRecBud m T_RM T_cyl T_prep T_split T_paste pb rem s₁ ≤
      fillRecBud m T_RM T_cyl T_prep T_split T_paste pb rem s₂
  | 0, _, _, _ => le_rfl
  | rem + 1, s₁, s₂, hs => by
    have hc := childSize_mono (T_split := T_split) (pb := pb) hs
    have ih := fillRecBud_mono (m := m) (T_RM := T_RM) (T_cyl := T_cyl) (T_prep := T_prep)
      (T_split := T_split) (T_paste := T_paste) (pb := pb) rem hc
    have hn := fillNodeBud_mono (m := m) (T_RM := T_RM) (T_cyl := T_cyl) (T_prep := T_prep)
      (T_split := T_split) (T_paste := T_paste) (pb := pb) hs
    have hp := monoSize2_mono (T := T_paste) (pb := pb)
      (show childSize T_split pb s₁ +
          2 * fillRecBud m T_RM T_cyl T_prep T_split T_paste pb rem (childSize T_split pb s₁) ≤
        childSize T_split pb s₂ +
          2 * fillRecBud m T_RM T_cyl T_prep T_split T_paste pb rem (childSize T_split pb s₂) by
        wr_omega)
    simp only [fillRecBud]
    wr_omega

/-- The envelope of a linear cost is linear. -/
theorem monoSize2_le_of_linear {T : ℕ × ℕ → ℕ → ℕ} {c : ℕ × ℕ → ℕ}
    (hT : ∀ a s, T a s ≤ c a * (s + 1)) (pb : ℕ × ℕ) (s : ℕ) :
    monoSize2 T pb s ≤ c pb * (s + 1) := by
  unfold monoSize2
  refine Finset.sup_le fun s' hs' => le_trans (hT pb s') (Nat.mul_le_mul_left _ ?_)
  have := Finset.mem_range.mp hs'
  wr_omega

/-- A closed bound on `fillRecBud` when the split and the paste are linear: at depth `r` the
budget is at most `(3 + 3 cP)^r` times the node budget at size `(cS + 2)^r (s + 1)`, plus that
size. -/
theorem fillRecBud_le_pow {m : ℕ → ℕ → ℕ} {T_RM : ℕ × ℕ → ℕ → ℕ} {T_cyl : ℕ → ℕ → ℕ}
    {T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ} {pb : ℕ × ℕ} {cS cP : ℕ}
    (hS : ∀ s, monoSize2 T_split pb s ≤ cS * (s + 1))
    (hP : ∀ s, monoSize2 T_paste pb s ≤ cP * (s + 1)) :
    ∀ (r s : ℕ), fillRecBud m T_RM T_cyl T_prep T_split T_paste pb r s ≤
      (3 + 3 * cP) ^ r * (fillNodeBud m T_RM T_cyl T_prep T_split T_paste pb
        ((cS + 2) ^ r * (s + 1)) + (cS + 2) ^ r * (s + 1))
  | 0, _ => by simp [fillRecBud]
  | r + 1, s => by
    wr_set N := fillNodeBud m T_RM T_cyl T_prep T_split T_paste pb
    wr_set c := childSize T_split pb s
    wr_set R := fillRecBud m T_RM T_cyl T_prep T_split T_paste pb r c
    wr_set K := (3 + 3 * cP) ^ r
    wr_set Z := (cS + 2) ^ (r + 1) * (s + 1)
    have hK : 1 ≤ K := Nat.one_le_pow _ _ (by wr_omega)
    have hpow1 : 1 ≤ (cS + 2) ^ r := Nat.one_le_pow _ _ (by wr_omega)
    have hc1 : c + 1 ≤ (cS + 2) * (s + 1) := by
      have := hS s
      have h2 : (cS + 2) * (s + 1) = cS * (s + 1) + 2 * (s + 1) := by ring
      simp only [c, childSize]
      wr_omega
    have hZc : (cS + 2) ^ r * (c + 1) ≤ Z := by
      calc (cS + 2) ^ r * (c + 1) ≤ (cS + 2) ^ r * ((cS + 2) * (s + 1)) :=
            Nat.mul_le_mul_left _ hc1
        _ = Z := by simp only [Z]; ring
    have hZs : s + 1 ≤ Z := by
      calc s + 1 = 1 * (s + 1) := (one_mul _).symm
        _ ≤ (cS + 2) ^ (r + 1) * (s + 1) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by wr_omega))
    have hcZ : c + 1 ≤ Z := by
      calc c + 1 = 1 * (c + 1) := (one_mul _).symm
        _ ≤ (cS + 2) ^ r * (c + 1) := Nat.mul_le_mul_right _ hpow1
        _ ≤ Z := hZc
    have hNZ : N ((cS + 2) ^ r * (c + 1)) ≤ N Z := fillNodeBud_mono hZc
    have hNs : N s ≤ N Z := fillNodeBud_mono (by wr_omega)
    wr_set HZ := N Z + Z
    have ih := fillRecBud_le_pow (m := m) (T_RM := T_RM) (T_cyl := T_cyl) (T_prep := T_prep)
      (T_split := T_split) (T_paste := T_paste) hS hP r c
    have hR : R ≤ K * HZ :=
      le_trans ih (Nat.mul_le_mul_left _ (by
        show N ((cS + 2) ^ r * (c + 1)) + (cS + 2) ^ r * (c + 1) ≤ N Z + Z
        wr_omega))
    have hPc := hP (c + 2 * R)
    have e1 : HZ ≤ K * HZ := Nat.le_mul_of_pos_left _ hK
    have e2 : cP * HZ ≤ cP * (K * HZ) := Nat.mul_le_mul_left _ e1
    have e3 : cP * (c + 2 * R + 1) ≤ cP * HZ + 2 * (cP * (K * HZ)) := by
      have h1 : cP * (c + 2 * R + 1) = cP * (c + 1) + 2 * (cP * R) := by ring
      have h2 : cP * (c + 1) ≤ cP * HZ := Nat.mul_le_mul_left _ (by simp only [HZ]; wr_omega)
      have h3 : cP * R ≤ cP * (K * HZ) := Nat.mul_le_mul_left _ hR
      wr_omega
    have hgoal : (3 + 3 * cP) ^ (r + 1) * HZ = 3 * (K * HZ) + 3 * (cP * (K * HZ)) := by
      simp only [K]; ring
    show N s + 2 * R + monoSize2 T_paste pb (c + 2 * R) ≤ (3 + 3 * cP) ^ (r + 1) * HZ
    rw [hgoal]
    have hNHZ : N s ≤ HZ := by simp only [HZ]; wr_omega
    wr_omega

theorem almostLinear_fillMainBud {m : ℕ → ℕ → ℕ} (hm : Computable₂ m)
    {T_m : ℕ × ℕ → ℕ} (hTm : Computable T_m)
    {T_RM : ℕ × ℕ → ℕ → ℕ} (h104 : AlmostLinear (lemma104Budget T_RM))
    {T_cyl : ℕ → ℕ → ℕ} (hCyl : AlmostLinear T_cyl)
    {T_init T_prep T_split T_paste : ℕ × ℕ → ℕ → ℕ}
    (hInit : LinearCost T_init) (hPrep : AlmostLinear T_prep)
    (hSplit : LinearCost T_split) (hPaste : LinearCost T_paste) :
    AlmostLinear (fillMainBud m T_m T_RM T_cyl T_init T_prep T_split T_paste) := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h3B2 : Computable (fun pb : ℕ × ℕ => 3 * pb.2 - 2) :=
    Primrec.nat_sub.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 3) Computable.snd)
      (Computable.const 2)
  have hU : Computable (maxCylOrder m) := by
    unfold maxCylOrder
    exact Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_div.to_comp.comp (hpow.to_comp.comp hm h3B2) (Computable.const 32))
  have h104_2 : AlmostLinear
      (fun pb n => supParamMono (maxCylOrder m) (lemma104Budget T_RM) pb (2 * n)) := by
    have h := (almostLinear_supParamMono hU h104).comp_size_linear (Computable.const 2)
      (Computable.const 0)
    exact AlmostLinear.of_le (fun pb n => by simp) h
  have hNode : AlmostLinear (fillNodeBud m T_RM T_cyl T_prep T_split T_paste) := by
    unfold fillNodeBud
    exact ((((((AlmostLinear.const 2).add (almostLinear_monoSize2 hPrep)).add
      h104_2).add
      (almostLinear_supParamMono hU hCyl)).add
      (almostLinear_monoSize2 hSplit.almostLinear)).add
      (almostLinear_monoSize2 hPaste.almostLinear)).add (AlmostLinear.const 800)
  have hH : AlmostLinear (fun pb z => fillNodeBud m T_RM T_cyl T_prep T_split T_paste pb z + z) :=
    hNode.add (AlmostLinear.of_le (fun _ z => by simp)
      (AlmostLinear.linear (Computable.const 1) (Computable.const 0)))
  obtain ⟨cI, hcI, hI⟩ := hInit
  obtain ⟨cS, hcS, hS⟩ := hSplit
  obtain ⟨cP, hcP, hP⟩ := hPaste
  have hadd : Primrec₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add
  have hmul : Primrec₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul
  have hβ : Computable (fun pb : ℕ × ℕ => (cS pb + 2) ^ (3 * pb.2 - 2) * (cI pb + 2)) :=
    hmul.to_comp.comp (hpow.to_comp.comp (hadd.to_comp.comp hcS (Computable.const 2)) h3B2)
      (hadd.to_comp.comp hcI (Computable.const 2))
  have hK : Computable (fun pb : ℕ × ℕ => (3 + 3 * cP pb) ^ (3 * pb.2 - 2)) :=
    hpow.to_comp.comp (hadd.to_comp.comp (Computable.const 3)
      (hmul.to_comp.comp (Computable.const 3) hcP)) h3B2
  have hRecB := (hH.comp_size_linear hβ hβ).mul_left hK
  have hRec : AlmostLinear (fun pb s => fillRecBud m T_RM T_cyl T_prep T_split T_paste pb
      (3 * pb.2 - 2) (s + monoSize2 T_init pb s)) := by
    refine AlmostLinear.of_le (fun pb s => ?_) hRecB
    have hb := fillRecBud_le_pow (m := m) (T_RM := T_RM) (T_cyl := T_cyl) (T_prep := T_prep)
      (monoSize2_le_of_linear hS pb) (monoSize2_le_of_linear hP pb) (3 * pb.2 - 2)
      (s + monoSize2 T_init pb s)
    refine le_trans hb (Nat.mul_le_mul_left _ ?_)
    have hIs := monoSize2_le_of_linear hI pb s
    have hle : (cS pb + 2) ^ (3 * pb.2 - 2) * (s + monoSize2 T_init pb s + 1) ≤
        (cS pb + 2) ^ (3 * pb.2 - 2) * (cI pb + 2) * s +
          (cS pb + 2) ^ (3 * pb.2 - 2) * (cI pb + 2) := by
      have h1 : s + monoSize2 T_init pb s + 1 ≤ (cI pb + 2) * (s + 1) := by
        have : (cI pb + 2) * (s + 1) = cI pb * (s + 1) + 2 * (s + 1) := by ring
        wr_omega
      calc _ ≤ (cS pb + 2) ^ (3 * pb.2 - 2) * ((cI pb + 2) * (s + 1)) :=
            Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have hn := fillNodeBud_mono (m := m) (T_RM := T_RM) (T_cyl := T_cyl) (T_prep := T_prep)
      (T_split := T_split) (T_paste := T_paste) (pb := pb) hle
    wr_omega
  have hPre : Computable (fun pb : ℕ × ℕ => 2 + T_m pb + (30 * (3 * pb.2 - 2) + 30)) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const 2) hTm)
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 30) h3B2) (Computable.const 30))
  have hInitAL : AlmostLinear T_init := LinearCost.almostLinear ⟨cI, hcI, hI⟩
  unfold fillMainBud
  exact (((AlmostLinear.of_computable_const hPre).add hInitAL).add hRec).add
    (AlmostLinear.const 300)

/-- The constant of the cost of `splitEntry` at a node of Lemma 10.2: the sum of `c (p, B, y)`
over `y ≤ m(p, B) ^ (3B - 2)`. Every node has `x ≤ m(p, B) ^ (3B - 2)`. -/
def splitNodeConst (m : ℕ → ℕ → ℕ) (c : ℕ × ℕ × ℕ → ℕ) (pb : ℕ × ℕ) : ℕ :=
  sumUpTo (fun y => c (pb.1, pb.2, y)) ((m pb.1 pb.2) ^ (3 * pb.2 - 2) + 1)

theorem computable_splitNodeConst {m : ℕ → ℕ → ℕ} (hm : Computable₂ m)
    {c : ℕ × ℕ × ℕ → ℕ} (hc : Computable c) : Computable (splitNodeConst m c) := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h3B2 : Computable (fun pb : ℕ × ℕ => 3 * pb.2 - 2) :=
    Primrec.nat_sub.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 3) Computable.snd)
      (Computable.const 2)
  have hU : Computable (fun pb : ℕ × ℕ => (m pb.1 pb.2) ^ (3 * pb.2 - 2) + 1) :=
    Primrec.nat_add.to_comp.comp (hpow.to_comp.comp hm h3B2) (Computable.const 1)
  have hg : Computable₂ (fun (pb : ℕ × ℕ) (y : ℕ) => c (pb.1, pb.2, y)) :=
    hc.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))
  exact computable_sumUpTo hg hU

theorem le_splitNodeConst {m : ℕ → ℕ → ℕ} {c : ℕ × ℕ × ℕ → ℕ} {p B x : ℕ}
    (hx : x ≤ (m p B) ^ (3 * B - 2)) : c (p, B, x) ≤ splitNodeConst m c (p, B) :=
  le_sumUpTo (fun y => c (p, B, y)) (show x < (m p B) ^ (3 * B - 2) + 1 by wr_omega)

/-- Child societies of a `TwoHoleDisk` are vertex- and edge-disjoint, so
`S₁.size + S₂.size ≤ S.size`. -/
theorem twoHoleDisk_child_size_sum_le {S S₁ S₂ : Society} {V₁ E₁ V₂ E₂ : Set ℕ}
    {Ω₁ Ω₂ : List ℕ} {Z_del : Finset ℕ}
    (emb₁ : SocietyEmbed S₁ S.graph V₁ E₁ Ω₁)
    (emb₂ : SocietyEmbed S₂ S.graph V₂ E₂ Ω₂)
    (D : TwoHoleDisk S.graph
      {v | v < S.graph.n ∧ v ∉ Z_del}
      {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
        (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
      S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂) :
    S₁.size + S₂.size ≤ S.size := by
  have hn : S₁.graph.n + S₂.graph.n ≤ S.graph.n := by
    let f1 : Finset ℕ := (Finset.range S₁.graph.n).image emb₁.vEmb
    let f2 : Finset ℕ := (Finset.range S₂.graph.n).image emb₂.vEmb
    have hc1 : f1.card = S₁.graph.n := by
      rw [Finset.card_image_of_injOn fun a ha b hb h =>
        emb₁.hv_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h, Finset.card_range]
    have hc2 : f2.card = S₂.graph.n := by
      rw [Finset.card_image_of_injOn fun a ha b hb h =>
        emb₂.hv_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h, Finset.card_range]
    have hdisj : Disjoint f1 f2 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨u2, hu2, heq⟩ := Finset.mem_image.mp hv2
      have hV1 : emb₁.vEmb u1 ∈ V₁ := (emb₁.hv_img _).mpr ⟨u1, Finset.mem_range.mp hu1, rfl⟩
      have hV2 : emb₁.vEmb u1 ∈ V₂ := (emb₂.hv_img _).mpr ⟨u2, Finset.mem_range.mp hu2, heq⟩
      exact Set.disjoint_left.mp D.hV12_disj hV1 hV2
    have hsub : f1 ∪ f2 ⊆ Finset.range S.graph.n := by
      intro v hv
      simp only [Finset.mem_union, Finset.mem_range] at hv ⊢
      rcases hv with hv1 | hv2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv1
        exact emb₁.hv_lt u (Finset.mem_range.mp hu)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv2
        exact emb₂.hv_lt u (Finset.mem_range.mp hu)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2, Finset.card_range] at hle
    exact hle
  have hm : S₁.graph.m + S₂.graph.m ≤ S.graph.m := by
    let e1 : Finset ℕ := (Finset.range S₁.graph.m).image emb₁.eEmb
    let e2 : Finset ℕ := (Finset.range S₂.graph.m).image emb₂.eEmb
    have hc1 : e1.card = S₁.graph.m := by
      rw [Finset.card_image_of_injOn fun a ha b hb h =>
        emb₁.he_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h, Finset.card_range]
    have hc2 : e2.card = S₂.graph.m := by
      rw [Finset.card_image_of_injOn fun a ha b hb h =>
        emb₂.he_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h, Finset.card_range]
    have hdisj : Disjoint e1 e2 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hj1
      obtain ⟨i2, hi2, heq⟩ := Finset.mem_image.mp hj2
      have hE1 : emb₁.eEmb i1 ∈ E₁ := (emb₁.he_img _).mpr ⟨i1, Finset.mem_range.mp hi1, rfl⟩
      have hE2 : emb₁.eEmb i1 ∈ E₂ := (emb₂.he_img _).mpr ⟨i2, Finset.mem_range.mp hi2, heq⟩
      exact Set.disjoint_left.mp D.hE12_disj hE1 hE2
    have hsub : e1 ∪ e2 ⊆ Finset.range S.graph.m := by
      intro j hj
      simp only [Finset.mem_union, Finset.mem_range] at hj ⊢
      rcases hj with hj1 | hj2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj1
        exact emb₁.he_lt i (Finset.mem_range.mp hi)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj2
        exact emb₂.he_lt i (Finset.mem_range.mp hi)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2, Finset.card_range] at hle
    exact hle
  simp only [Society.size, Graph.size]
  wr_omega

/-- Extract `π : Equiv.Perm (Fin u)` and the exact bijection-pair endpoint equality from a
`CropTestResult ... (crookedBankMatchings u) (some Q)` hit. -/
theorem cropHit_extract_perm {S : Society} {t u x : ℕ}
    (hu : 4 ≤ u) (hx : x + u ≤ t / 2)
    (cyl : BankedCylinder S t)
    {eMask rayEdges delV : List ℕ} {Q : Transaction}
    (hres : CropTestResult S.graph eMask rayEdges delV
      (List.ofFn (fun i : Fin u => (cyl.red ⟨x + i.1, by wr_omega⟩).first) ++
       List.ofFn (fun j : Fin u => (cyl.blue ⟨x + j.1, by wr_omega⟩).first))
      (crookedBankMatchings u) (some Q)) :
    ∃ π : Equiv.Perm (Fin u),
      π ⟨0, by wr_omega⟩ ≠ ⟨u - 1, by wr_omega⟩ ∧
      (Q.paths.map fun P => (P.first, P.last)) =
        bijectionPairs
          (fun i : Fin u => (cyl.red ⟨x + i.1, by wr_omega⟩).first)
          (fun j : Fin u => (cyl.blue ⟨x + j.1, by wr_omega⟩).first) π := by
  obtain ⟨pairs, hpairs, Ps_J, hReal, hQ_paths⟩ := hres
  obtain ⟨πlist, hπlist, rfl⟩ := (crookedBankMatchings_spec pairs).mp hpairs
  have hπlen : πlist.length = u := hπlist.1.length_eq.trans List.length_range
  have hπnd : πlist.Nodup := hπlist.1.nodup_iff.mpr List.nodup_range
  have hπlt : ∀ i : Fin u, πlist.getD i.1 0 < u := fun i => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.mem_range.mp (hπlist.1.subset (List.getElem_mem _))
  let fπ : Fin u → Fin u := fun i => ⟨πlist.getD i.1 0, hπlt i⟩
  have hfπ_inj : Function.Injective fπ := by
    intro i j hEq
    have hv : πlist.getD i.1 0 = πlist.getD j.1 0 := congrArg Fin.val hEq
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hv
    exact Fin.ext ((List.Nodup.getElem_inj_iff hπnd).mp hv)
  let π : Equiv.Perm (Fin u) := Equiv.ofBijective fπ (Finite.injective_iff_bijective.mp hfπ_inj)
  have hπ0 : π ⟨0, by wr_omega⟩ ≠ ⟨u - 1, by wr_omega⟩ := by
    intro hEq
    exact hπlist.2.1 (congrArg Fin.val hEq)
  refine ⟨π, hπ0, ?_⟩
  have hPs_len : Ps_J.length = u := by
    have := hReal.1; simp [permToBankPairs] at this; exact this
  apply List.ext_getElem
  · simp [hQ_paths, hPs_len, bijectionPairs]
  · intro k hk1 hk2
    have hku : k < u := by simp [hQ_paths, hPs_len] at hk1; exact hk1
    have hk_pairs : k < (permToBankPairs u πlist).length := by simp [permToBankPairs]; exact hku
    have hspec := hReal.2.1 k hk_pairs
    have hpair_k : (permToBankPairs u πlist)[k]'hk_pairs = (k, u + πlist.getD k 0) := by
      simp [permToBankPairs]
    have hP_get : Ps_J.getD k ⟨[], []⟩ = Ps_J[k]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hfirst : (Ps_J[k]'(by wr_omega)).first = (cyl.red ⟨x + k, by wr_omega⟩).first := by
      have h1 := hspec.2.1
      rw [hP_get, hpair_k] at h1
      dsimp only at h1
      rw [h1, List.getD_eq_getElem _ _ (by simp; wr_omega),
        List.getElem_append_left (by simp; wr_omega), List.getElem_ofFn]
    have hlast : (Ps_J[k]'(by wr_omega)).last =
        (cyl.blue ⟨x + (π ⟨k, hku⟩).1, by wr_omega⟩).first := by
      have h2 := hspec.2.2.1
      rw [hP_get, hpair_k] at h2
      dsimp only at h2
      have hlt_k : πlist.getD k 0 < u := hπlt ⟨k, hku⟩
      have hlen_app :
          (List.ofFn (fun i : Fin u => (cyl.red ⟨x + i.1, by wr_omega⟩).first) ++
           List.ofFn (fun j : Fin u => (cyl.blue ⟨x + j.1, by wr_omega⟩).first)).length = u + u := by
        simp
      rw [h2, List.getD_eq_getElem _ _ (by rw [hlen_app]; wr_omega),
        List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      have hsub : u + πlist.getD k 0 - u = (π ⟨k, hku⟩).1 := by
        change u + πlist.getD k 0 - u = πlist.getD k 0; wr_omega
      simp only [hsub]
    simp only [hQ_paths, List.getElem_map, liftPath_first, liftPath_last,
      bijectionPairs, List.getElem_ofFn]
    exact Prod.ext hfirst hlast

theorem no_cross_of_rootBranchState {S_root S : Society} {t₀ t B m : ℕ}
    (ht1 : 1 ≤ t) (ht01 : 1 ≤ t₀)
    {cyl_root : BankedCylinder S_root t₀} {cyl : BankedCylinder S t}
    (st : RootBranchState S_root cyl_root B m S cyl)
    (hno_root : ¬ HasDisjointCrossingPairs S_root cyl_root.allRadials
      (cyl_root.outerAt ⟨t₀ - 1, by wr_omega⟩) B) :
    ¬ HasDisjointCrossingPairs S cyl.allRadials (cyl.outerAt ⟨t - 1, by wr_omega⟩) B := by
  rintro ⟨Q₁, Q₂, sel, hsel_inj, htx_s, hcr_s, hcot_s⟩
  obtain ⟨Q₁', Q₂', htx', _, hcr', hcot'⟩ :=
    st.hlift_tx ht1 ht01 B Q₁ Q₂ sel hsel_inj htx_s hcr_s hcot_s
  let allMap : Fin t → Fin t₀ := fun idx =>
    if h : idx.1 < t / 2 then ⟨(st.rMap ⟨idx.1, h⟩).1, by have := cyl_root.ht_even; wr_omega⟩
    else ⟨t₀ / 2 + (st.bMap ⟨idx.1 - t / 2, by have := cyl.ht_even; wr_omega⟩).1,
      by have := cyl_root.ht_even; wr_omega⟩
  have hall_inj : Function.Injective allMap := by
    intro a b heq; dsimp only [allMap] at heq
    by_cases ha : a.1 < t / 2 <;> by_cases hb : b.1 < t / 2
    · simp only [ha, hb, ↓reduceDIte] at heq
      have hv : (st.rMap ⟨a.1, ha⟩).1 = (st.rMap ⟨b.1, hb⟩).1 :=
        congrArg (Fin.val (n := t₀)) heq
      exact Fin.ext (congrArg (Fin.val (n := t / 2)) (st.hrMap_inj (Fin.ext hv)))
    · simp only [ha, hb, ↓reduceDIte] at heq
      have hv := congrArg (Fin.val (n := t₀)) heq; dsimp only at hv
      have := (st.rMap ⟨a.1, ha⟩).2; wr_omega
    · simp only [ha, hb, ↓reduceDIte] at heq
      have hv := congrArg (Fin.val (n := t₀)) heq; dsimp only at hv
      have := (st.rMap ⟨b.1, hb⟩).2; wr_omega
    · simp only [ha, hb, ↓reduceDIte] at heq
      have hv := congrArg (Fin.val (n := t₀)) heq; dsimp only at hv
      have h1 := st.hbMap_inj (Fin.ext (by wr_omega :
        (st.bMap ⟨a.1 - t / 2, by have := cyl.ht_even; wr_omega⟩).1 =
        (st.bMap ⟨b.1 - t / 2, by have := cyl.ht_even; wr_omega⟩).1))
      have h2 := congrArg (Fin.val (n := t / 2)) h1; dsimp only at h2
      exact Fin.ext (by wr_omega)
  exact hno_root ⟨Q₁', Q₂', allMap ∘ sel, hall_inj.comp hsel_inj, htx', hcr', hcot'⟩

theorem nodeCropInput_X_props {S : Society} (hS : S.IsValid) {t x u : ℕ}
    (hxu : x + u ≤ t / 2) (h6u : 6 * u + 13 ≤ t)
    (cyl : BankedCylinder S t) {eMask rayEdges delV X : List ℕ}
    (hIn : IsNodeCropInput cyl x u hxu h6u eMask rayEdges delV X) :
    X.length = 2 * u ∧ X.Nodup ∧ (∀ v ∈ X, v < S.graph.n) := by
  obtain ⟨_, _, _, hX_eq, _, _, _, _, _, _⟩ := hIn
  have hlen : X.length = 2 * u := by rw [hX_eq]; simp; wr_omega
  have hcyc : CyclicSublist X S.sites := by
    rw [hX_eq]
    have hsub_r : (List.ofFn (fun i : Fin u => (cyl.red ⟨x + i.1, by wr_omega⟩).first)).Sublist
        (List.ofFn fun i : Fin (t / 2) => (cyl.red i).first) := by
      have h1 : List.ofFn (fun i : Fin u => (cyl.red ⟨x + i.1, by wr_omega⟩).first) =
          ((List.ofFn fun i : Fin (t / 2) => (cyl.red i).first).drop x).take u := by
        apply List.ext_getElem (by simp; wr_omega)
        intro i hi1 hi2; simp [List.getElem_take, List.getElem_drop]
      rw [h1]; exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have hsub_b : (List.ofFn (fun j : Fin u => (cyl.blue ⟨x + j.1, by wr_omega⟩).first)).Sublist
        (List.ofFn fun j : Fin (t / 2) => (cyl.blue j).first) := by
      have h1 : List.ofFn (fun j : Fin u => (cyl.blue ⟨x + j.1, by wr_omega⟩).first) =
          ((List.ofFn fun j : Fin (t / 2) => (cyl.blue j).first).drop x).take u := by
        apply List.ext_getElem (by simp; wr_omega)
        intro i hi1 hi2; simp [List.getElem_take, List.getElem_drop]
      rw [h1]; exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
    obtain ⟨rot, hrot⟩ := cyl.horder
    exact ⟨rot, (hsub_r.append hsub_b).trans hrot⟩
  obtain ⟨rot, hsub⟩ := hcyc
  refine ⟨hlen, (List.nodup_rotate.mpr hS.2.1).sublist hsub, fun v hv =>
    hS.2.2 v (List.mem_rotate.mp (hsub.subset hv))⟩

theorem nodeCropInput_interp {S : Society} (hS : S.IsValid) {t x : ℕ}
    (hu : 4 ≤ t / 32) (h4u : x + 2 * (t / 32) ≤ t / 2) (h6u : 6 * (t / 32) + 13 ≤ t)
    (cyl : BankedCylinder S t) {eMask rayEdges delV X : List ℕ}
    (hIn : IsNodeCropInput cyl x (t / 32) (by wr_omega) h6u eMask rayEdges delV X)
    {res : Option Transaction}
    (hCropRes : CropTestResult S.graph eMask rayEdges delV X (crookedBankMatchings (t / 32)) res) :
    match res with
    | some Q => IsCrookedHitWitness cyl x Q
    | none => ¬ ∃ Q_imp : Transaction,
        Q_imp.IsImproperTransaction S ∧ Q_imp.IsCrooked S.sites ∧
        Q_imp.paths.length = 2 * (t / 32) - 2 := by
  let u := t / 32
  obtain ⟨_, _, _, hX_eq, heMask_iff, hray_r, hray_b, hray_sub, hdel_site, hdel_only⟩ := hIn
  let P4u : Fin (4 * u) → Path := fun idx =>
    if h : idx.1 < 2 * u then cyl.red ⟨x + idx.1, by wr_omega⟩
    else cyl.blue ⟨x + (idx.1 - 2 * u), by wr_omega⟩
  let sel2u : Fin (2 * u) → Fin (4 * u) := fun idx =>
    if h : idx.1 < u then ⟨idx.1, by wr_omega⟩
    else ⟨2 * u + (idx.1 - u), by wr_omega⟩
  have hP4u_list : (List.ofFn fun i : Fin (2 * u) => P4u (sel2u i)) =
      List.ofFn (fun i : Fin u => cyl.red ⟨x + i.1, by wr_omega⟩) ++
      List.ofFn (fun j : Fin u => cyl.blue ⟨x + j.1, by wr_omega⟩) := by
    apply List.ext_getElem (by simp; wr_omega)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, sel2u, P4u]
    by_cases h : i < u
    · have h2u : i < 2 * u := by wr_omega
      simp only [h, h2u, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; exact h), List.getElem_ofFn]
    · have hnot : ¬ 2 * u + (i - u) < 2 * u := by wr_omega
      have hsub : 2 * u + (i - u) - 2 * u = i - u := by wr_omega
      simp only [h, hnot, hsub, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; wr_omega), List.getElem_ofFn]; simp
  have hX_ofFn : X = List.ofFn fun i : Fin (2 * u) => (P4u (sel2u i)).first := by
    rw [hX_eq]
    have h1 : (List.ofFn fun i : Fin (2 * u) => (P4u (sel2u i)).first) =
        (List.ofFn fun i : Fin (2 * u) => P4u (sel2u i)).map Path.first := by
      simp [List.map_ofFn]; rfl
    rw [h1, hP4u_list, List.map_append, List.map_ofFn, List.map_ofFn]; rfl
  have hsel_cyc : CyclicSublist (List.ofFn fun i : Fin (2 * u) => (P4u (sel2u i)).first) S.sites := by
    rw [← hX_ofFn, hX_eq]
    have hsub_r : (List.ofFn (fun i : Fin u => (cyl.red ⟨x + i.1, by wr_omega⟩).first)).Sublist
        (List.ofFn fun i : Fin (t / 2) => (cyl.red i).first) := by
      have h1 : List.ofFn (fun i : Fin u => (cyl.red ⟨x + i.1, by wr_omega⟩).first) =
          ((List.ofFn fun i : Fin (t / 2) => (cyl.red i).first).drop x).take u := by
        apply List.ext_getElem (by simp; wr_omega)
        intro i hi1 hi2; simp [List.getElem_take, List.getElem_drop]
      rw [h1]; exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have hsub_b : (List.ofFn (fun j : Fin u => (cyl.blue ⟨x + j.1, by wr_omega⟩).first)).Sublist
        (List.ofFn fun j : Fin (t / 2) => (cyl.blue j).first) := by
      have h1 : List.ofFn (fun j : Fin u => (cyl.blue ⟨x + j.1, by wr_omega⟩).first) =
          ((List.ofFn fun j : Fin (t / 2) => (cyl.blue j).first).drop x).take u := by
        apply List.ext_getElem (by simp; wr_omega)
        intro i hi1 hi2; simp [List.getElem_take, List.getElem_drop]
      rw [h1]; exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
    obtain ⟨rot, hrot⟩ := cyl.horder
    exact ⟨rot, (hsub_r.append hsub_b).trans hrot⟩
  have h104 := cropTestResult_lemma_10_4 cyl.T hS cyl.hR cyl.hCyl cyl.arcChoice
    hu h6u cyl.hN P4u
    (fun c => by dsimp only [P4u]; split_ifs; exact cyl.hred_orth _; exact cyl.hblue_orth _)
    (fun c₁ c₂ hne => by
      dsimp only [P4u]; split_ifs with h1 h2 h2
      · exact cyl.hred_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; wr_omega)))
      · exact cyl.hred_blue_disj _ _
      · exact (cyl.hred_blue_disj _ _).symm
      · exact cyl.hblue_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; wr_omega))))
    sel2u hsel_cyc heMask_iff
    (fun i e he => by
      dsimp only [sel2u, P4u] at he
      by_cases h : i.1 < u
      · have h2u : i.1 < 2 * u := by wr_omega
        simp only [h, h2u, ↓reduceDIte] at he; exact hray_r ⟨i.1, h⟩ e he
      · have hnot : ¬ 2 * u + (i.1 - u) < 2 * u := by wr_omega
        have hsub : 2 * u + (i.1 - u) - 2 * u = i.1 - u := by wr_omega
        simp only [h, hnot, hsub, ↓reduceDIte] at he; exact hray_b ⟨i.1 - u, by wr_omega⟩ e he)
    (fun e he => by
      rcases hray_sub e he with ⟨i, hi⟩ | ⟨j, hj⟩
      · refine ⟨⟨i.1, by wr_omega⟩, ?_⟩
        have h1 : i.1 < u := i.2; have h2 : i.1 < 2 * u := by wr_omega
        simpa only [sel2u, P4u, h1, h2, ↓reduceDIte] using hi
      · refine ⟨⟨u + j.1, by wr_omega⟩, ?_⟩
        have h1 : ¬ u + j.1 < u := by wr_omega
        have h2 : ¬ 2 * u + (u + j.1 - u) < 2 * u := by wr_omega
        have h3 : 2 * u + (u + j.1 - u) - 2 * u = j.1 := by wr_omega
        simpa only [sel2u, P4u, h1, h2, h3, ↓reduceDIte] using hj)
    (fun v hv h => hdel_site v hv (by rwa [hX_ofFn]))
    (fun v hv h => by have := hdel_only v hv h; rwa [hX_ofFn] at this)
    (by rwa [← hX_ofFn])
  cases res with
  | some Q =>
    dsimp only at h104 ⊢
    obtain ⟨π, hπ0, hQ_map⟩ := cropHit_extract_perm (x := x) hu (by wr_omega) cyl (by rwa [← hX_eq])
    exact ⟨h104.1, h104.2.1, h104.2.2.1, hu, by wr_omega, by wr_omega, π, hπ0, hQ_map, hP4u_list ▸ h104.2.2.2⟩
  | none =>
    dsimp only at h104 ⊢
    rintro ⟨Q_imp, hQimp, hCimp, hlen_imp⟩
    obtain ⟨Q_prop, hQp, hCp, hlen_p⟩ :=
      exists_proper_crooked_of_improper_crooked hS hu hQimp hCimp hlen_imp
    exact h104 Q_prop hQp hCp (le_of_eq hlen_p.symm)

theorem miss_nodeAnswer {S : Society} {R : Rendition} {t rem : ℕ}
    (hRt : R.IsRendition S) (hCyl_t : R.IsCylindrical)
    (hd_t : R.DepthAtMost S (18 * (2 * (t / 32) - 2) + 4))
    (hu4 : 4 ≤ t / 32) :
    IsNodeAnswer S t (2 ^ rem) (36 * (t / 32) - 32) (encodeDeletedRendition [] R) := by
  have hdepth_eq : 18 * (2 * (t / 32) - 2) + 4 = 36 * (t / 32) - 32 := by wr_omega
  rw [hdepth_eq] at hd_t
  have h2rem : 1 ≤ 2 ^ rem := Nat.one_le_pow _ _ (by wr_omega)
  exact ⟨[], R, rfl, List.nodup_nil, by simp,
    fun z h => by simp at h,
    by simpa using isRenditionAfterDelete_empty_of_isRendition hRt,
    le_trans (isCylindrical_breadth_le_one hCyl_t) h2rem,
    depthAtMostOn_of_depthAtMost hd_t,
    isCylindrical_closedVortexDisksDisjoint hCyl_t⟩

theorem hit_nodeAnswer {S : Society} {mVal rem zCard : ℕ} {outEnc : List ℕ}
    (hm128 : 128 ≤ mVal) (hrem2 : 2 ≤ rem) (hzCard : zCard ≤ mVal)
    (hAns : IsNodeAnswer S (zCard + mVal ^ (rem - 1) + mVal ^ (rem - 1))
      (2 ^ (rem - 1) + 2 ^ (rem - 1)) (36 * (mVal ^ (rem - 1) / 32) - 32) outEnc) :
    IsNodeAnswer S (mVal ^ rem) (2 ^ rem) (36 * (mVal ^ rem / 32) - 32) outEnc := by
  obtain ⟨Zl, R_out, hout_eq, hZl_nd, hZl_card, hZl_ok, hR_out, hb_out, hd_out, hdisj_out⟩ := hAns
  have hx_ge : mVal ≤ mVal ^ (rem - 1) := by
    calc mVal = mVal ^ 1 := (pow_one mVal).symm
      _ ≤ mVal ^ (rem - 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have ht_eq : mVal ^ rem = mVal * mVal ^ (rem - 1) := by
    have h1 : rem = (rem - 1) + 1 := by wr_omega
    conv_lhs => rw [h1, pow_succ, mul_comm]
  have h3x : 3 * mVal ^ (rem - 1) ≤ mVal * mVal ^ (rem - 1) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have h2eq : 2 ^ (rem - 1) + 2 ^ (rem - 1) = 2 ^ rem := by
    have hr : rem = (rem - 1) + 1 := by wr_omega
    have hp : 2 ^ rem = 2 ^ (rem - 1) * 2 := by conv_lhs => rw [hr, pow_succ]
    wr_omega
  have hdep_mono : 36 * (mVal ^ (rem - 1) / 32) - 32 ≤ 36 * (mVal ^ rem / 32) - 32 := by
    have : mVal ^ (rem - 1) / 32 ≤ mVal ^ rem / 32 := Nat.div_le_div_right (by wr_omega)
    wr_omega
  exact ⟨Zl, R_out, hout_eq, hZl_nd, by wr_omega, hZl_ok, hR_out, by wr_omega,
    fun c hc h4 T hT => le_trans (hd_out c hc h4 T hT) hdep_mono, hdisj_out⟩

/-- Factored pure-math derivation on a Lemma 10.4 hit in `fillRec_meets`: proves `2 ≤ rem` and
that `S` has no `B` disjoint crossing pairs. -/
theorem hit_branch_derive {S_root S : Society} {mVal B rem : ℕ}
    {cyl_root : BankedCylinder S_root (mVal ^ (3 * B - 2))}
    {cyl : BankedCylinder S (mVal ^ rem)}
    (st : RootBranchState S_root cyl_root B mVal S cyl)
    {Q : Transaction}
    (hB : 2 ≤ B) (hrem1 : 1 ≤ rem) (hrem_le : rem ≤ 3 * B - 2)
    (hm128 : 128 ≤ mVal) (hm_fans : 2 * ((2 * B - 1) ^ 2 + B) ≤ mVal) (hm_d : 32 ∣ mVal)
    (hS_root : S_root.IsValid) (hS : S.IsValid)
    (ht01 : 1 ≤ mVal ^ (3 * B - 2))
    (hno_root : ¬ HasDisjointCrossingPairs S_root cyl_root.allRadials
      (cyl_root.outerAt ⟨mVal ^ (3 * B - 2) - 1, by wr_omega⟩) B)
    (hsum : st.crossCount + st.fanCount + rem = 3 * B - 2)
    (hHit : IsCrookedHitWitness cyl (mVal ^ (rem - 1)) Q) :
    2 ≤ rem ∧
    (∃ ht1 : 1 ≤ mVal ^ rem,
      ¬ HasDisjointCrossingPairs S cyl.allRadials
        (cyl.outerAt ⟨mVal ^ rem - 1, by wr_omega⟩) B) := by
  have ht_eq : mVal ^ rem = mVal * mVal ^ (rem - 1) := by
    have h1 : rem = (rem - 1) + 1 := by wr_omega
    conv_lhs => rw [h1, pow_succ, mul_comm]
  have hx_pos : 1 ≤ mVal ^ (rem - 1) := Nat.one_le_pow _ _ (by wr_omega)
  have h128x : 128 * mVal ^ (rem - 1) ≤ mVal ^ rem := by
    rw [ht_eq]; exact Nat.mul_le_mul_right _ hm128
  have ht_div32 : 32 ∣ mVal ^ rem := by rw [ht_eq]; exact dvd_mul_of_dvd_left hm_d _
  have ht0_ge128 : 128 ≤ mVal ^ (3 * B - 2) := by
    calc 128 ≤ mVal := hm128
      _ = mVal ^ 1 := (pow_one mVal).symm
      _ ≤ mVal ^ (3 * B - 2) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  obtain ⟨hQ_tx, _, hQ_len, hu, hxu, h6u, π, hπ0, hQ_map, hQ_cot⟩ := hHit
  obtain ⟨cw_hit⟩ := crossWitness_of_lemma104_hit hS (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    cyl hQ_tx hQ_len hπ0 hQ_map hQ_cot
  have hcc_lt := st.crossCount_lt_on_hit hS_root (by wr_omega) hB hno_root cw_hit
  have hfc_lt := st.fanCount_lt hS_root (by wr_omega) hB hm_fans hno_root
  refine ⟨by wr_omega, ⟨by wr_omega, no_cross_of_rootBranchState (by wr_omega) ht01 st hno_root⟩⟩

/-- Factored pure-math step after `splitEntry` in `fillHit_meets`: produces both child
`RootBranchState`s, `K_p`-minor-freeness of both children, and `S₁.size + S₂.size ≤ S.size`. -/
theorem fillHit_split_math {p B mVal rem : ℕ} {S_root S : Society}
    {cyl_root : BankedCylinder S_root (mVal ^ (3 * B - 2))}
    {cyl : BankedCylinder S (mVal ^ rem)}
    (st : RootBranchState S_root cyl_root B mVal S cyl)
    {ht2 : 2 ≤ mVal ^ rem} {hx1 : 1 ≤ mVal ^ (rem - 1)}
    (out : SplitOutput p B (mVal ^ (rem - 1)) mVal cyl ht2 hx1)
    (hx_ge : mVal ≤ mVal ^ (rem - 1))
    (hKp : ¬ (completeGraph p).HasMinor S.graph) :
    (∃ st₁ : RootBranchState S_root cyl_root B mVal out.S₁ out.cyl₁,
      st₁.crossCount + st₁.fanCount = st.crossCount + st.fanCount + 1) ∧
    (∃ st₂ : RootBranchState S_root cyl_root B mVal out.S₂ out.cyl₂,
      st₂.crossCount + st₂.fanCount = st.crossCount + st.fanCount + 1) ∧
    ¬ (completeGraph p).HasMinor out.S₁.graph ∧
    ¬ (completeGraph p).HasMinor out.S₂.graph ∧
    out.S₁.size + out.S₂.size ≤ S.size := by
  exact ⟨st.step ht2 hx1 hx_ge out.hr1_inj out.hb1_inj out.hw1,
    st.step ht2 hx1 hx_ge out.hr2_inj out.hb2_inj out.hw2,
    fun ⟨M, hM⟩ => hKp (out.emb₁.minor_of_child (completeGraph p) hM),
    fun ⟨M, hM⟩ => hKp (out.emb₂.minor_of_child (completeGraph p) hM),
    twoHoleDisk_child_size_sum_le out.emb₁ out.emb₂ out.D⟩

end

end MinorDecomp

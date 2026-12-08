module

public import MinorDecomp.Drivers.Contracts
public import MinorDecomp.Society.Disk
public import MinorDecomp.Wram.ComponentsOff
import MinorDecomp.Maps.Basic
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Module contract for `Disk` (Lemma 8.3, A vortex-free disk test)

This file defines the word-RAM module contract `DiskContract` for **Lemma 8.3 (A vortex-free disk
test)** (Section 8) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

> **Lemma 8.3 (A vortex-free disk test).** Let `(G, Ω)` be a society. It has a vortex-free disk
> rendition exactly when it has no cross. In linear time always return a vertex set `B` containing
> `Ω` with the following guarantees, and either a vortex-free rendition or a certificate that none
> exists. Every component off `B` has at most three neighbours. Every nonempty set off `Ω` in the
> torso on `B` has at least four neighbours. Any at most four vertices of `B` link disjointly to
> `Ω`, allowing trivial paths. If the society has at least four vertices, the same drawing can use
> any supplied set `B` containing `Ω` and satisfying the three-neighbour and linkage conditions,
> provided the input is cross-free. It has separate cells for distinct component-neighbour sets and
> original adjacencies on `B`, with parallel original copies allowed together.

## Form of the contract and alignment with `Planarity`

Following the universal contract form in `MinorDecomp/Drivers/Contracts.lean`:
* One deterministic linkable `Module String` (`m.NoRand ∧ m.names.Nodup`) provides both entry
  points:
  1. `entry` (`diskSpec`): takes `[a, S.encode.length, hp]` (preserving `Assn.list a S.encode`),
     runs in linear time and space `C * (S.size + 1)` for a fixed constant `C : ℕ` (no parameter),
     writes a 4-word header `[flag, bPtr, outPtr, outLen]` at `hp..hp+3`, stores the `S.graph.n`-word
     mark array `M_B` of `B` (`Wram.markSet M_B = B`, matching `LinkedBagAlgo` and `Wram.compOff`)
     at `bPtr`, and sets `flag = 0` (`outLen = 0`, certifying `S.HasProperCross`) or `flag = 1`
     (`outPtr` holding `R.encode` for an ordinary rendition `R` with original edge copies, exact
     node set `B`, and `DiskCellStructure ∧ IsDiskMap` when `4 ≤ S.sites.length`).
  2. `suppliedEntry` (`diskSuppliedSpec`): for `4 ≤ S.sites.length` and a supplied 4-linked bag `B`
     given as a `S.graph.n`-word mark array `M_B` at `mbPtr`, takes
     `[a, S.encode.length, mbPtr, hp]` (preserving both inputs), runs in linear time and space
     `C * (S.size + 1)`, writes a 3-word header `[flag, outPtr, outLen]` at `hp..hp+2`, and sets
     `flag = 0` (`S.HasProperCross`) or `flag = 1` (`R.encode` with `DiskCellStructure S B R` and
     `IsDiskMap S B R`).
* **Alignment with the planarity spec (`MinorDecomp/Planarity/Spec.lean`):**
  - The miss branch uses `flag = 0` certifying `S.HasProperCross` (equivalently `¬ S.HasOrdinaryRendition`),
    matching `planaritySpec`'s `v = 0` certifying `¬ G.EmbedsIn 2 True` without requiring an
    explicit cross witness.
  - On a hit (`flag = 1`), `IsDiskMap S B R` records the exact combinatorial properties produced by
    converting `planaritySpec`'s sphere `RotationSystem` of the auxiliary graph (`G[B]` + outer
    wheel on `Ω` + stars for component groups) into `R : Rendition` (`Rendition.encode R`): every
    flag is labeled in `B`, `R.outer` has exact length `|Ω|` carrying `Ω`, every non-loop edge joins
    two vertices adjacent in `S.graph.torso B` or consecutive on `Ω`, and every 3-terminal /
    2-terminal cell occupies a triangular / digon face.
* **Direct word-size preconditions:** no `wordSize` constant appears in any precondition; only the
  direct bounds `a + S.encode.length < 2 ^ w`, `hp + C * (S.size + 1) + r < 2 ^ w` (and
  `mbPtr + S.graph.n < 2 ^ w` for `diskSuppliedSpec`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-! ## Plane incidence-drawing property of `Disk`'s output map -/

/-- Two vertices `u, v` are consecutive along the cyclic society vertex order `Ω`. -/
def ConsecutiveOnSites (Ω : List ℕ) (u v : ℕ) : Prop :=
  ∃ i : Fin Ω.length,
    let nxt := Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (by have := i.2; wr_omega))
    (u = Ω[i] ∧ v = nxt) ∨ (u = nxt ∧ v = Ω[i])

/-- Exact plane-drawing property of the combinatorial map `R.map` returned by `Disk` on a cross-free
society `S` with `4 ≤ S.sites.length` and 4-linked bag `B` (Lemma 8.3; used by
Lemma 8.7):
1. Every flag of `R.map` carries a node label in `B` (no unlabeled auxiliary vertices).
2. The outer face `R.outer` has exact length `S.sites.length` with corners carrying `S.sites` in
   their cyclic order.
3. Every non-loop edge of `R.map` joins two distinct vertices of `B` that are either adjacent in the
   torso `S.graph.torso B` or consecutive along `S.sites`.
4. Every 3-terminal cell sits in a triangular face (`faceLength = 3`) and every 2-terminal cell sits
   in a digon face (`faceLength = 2`). -/
def IsDiskMap (S : Society) (B : Finset ℕ) (R : Rendition) : Prop :=
  (∀ z : Fin R.map.F, (R.map.lab z).isSome) ∧
  (∃ h : R.outer < R.map.F,
    R.map.faceLength ⟨R.outer, h⟩ = S.sites.length ∧
    ∀ i : Fin S.sites.length,
      R.map.lab (R.map.faceStep^[i.1] ⟨R.outer, h⟩) = some S.sites[i]) ∧
  (∀ z : Fin R.map.F, ∀ u v : ℕ,
    R.map.lab z = some u → R.map.lab (R.map.t0 z) = some v → u ≠ v →
    (S.graph.torso B).Adj u v ∨ ConsecutiveOnSites S.sites u v) ∧
  (∀ c ∈ R.cells, ∀ h : c.face < R.map.F,
    (c.ports.length = 3 → R.map.faceLength ⟨c.face, h⟩ = 3) ∧
    (c.ports.length = 2 → R.map.faceLength ⟨c.face, h⟩ = 2))

/-! ## Logical output predicates and encoded words -/

/-- The three bag guarantees of Lemma 8.3 for `B ⊇ S.sites.toFinset`:
1. `IsLinkedBag S.graph S.sites.toFinset B 4` (every component off `B` has at most three neighbours,
   and any at most four society vertices of `B` link disjointly to `Ω`, allowing trivial paths);
2. every nonempty subset `U ⊆ B \ Ω` has at least four neighbours in the torso on `B`. -/
def DiskBagGuarantees (S : Society) (B : Finset ℕ) : Prop :=
  IsLinkedBag S.graph S.sites.toFinset B 4 ∧
  ∀ U : Finset ℕ, U.Nonempty → U ⊆ B → Disjoint U S.sites.toFinset →
    4 ≤ (torsoNbrs S.graph B U).card

/-- Logical result of the unsupplied `Disk` test (Lemma 8.3) on `(S, B)`:
* `some R` (hit, `flag = 1`): `R` is an vortex-free disk rendition of `S` on exact node set `B`,
  with `B = Ω` and one cell when `|Ω| ≤ 3`, and `DiskCellStructure S B R ∧ IsDiskMap S B R` when
  `|Ω| ≥ 4`.
* `none` (miss, `flag = 0`): `S` has a proper cross (`S.HasProperCross`), certifying that no
  vortex-free disk rendition exists. -/
def DiskResult (S : Society) (B : Finset ℕ) : Option Rendition → Prop
  | some R =>
      R.IsRendition S ∧ R.IsOrdinary ∧
      (∀ v, R.map.IsNode v ↔ v ∈ B) ∧
      (S.sites.length ≤ 3 → B = S.sites.toFinset ∧ R.cells.length = 1) ∧
      (4 ≤ S.sites.length → DiskCellStructure S B R ∧ IsDiskMap S B R)
  | none => S.HasProperCross

/-- Logical result of the supplied-`B` `Disk` test (Lemma 8.3) on `(S, B)` with
`4 ≤ S.sites.length`:
* `some R` (hit, `flag = 1`): `R` is an vortex-free disk rendition of `S` satisfying
  `DiskCellStructure S B R` and `IsDiskMap S B R`.
* `none` (miss, `flag = 0`): `S` has a proper cross (`S.HasProperCross`). -/
def DiskSuppliedResult (S : Society) (B : Finset ℕ) : Option Rendition → Prop
  | some R => R.IsRendition S ∧ R.IsOrdinary ∧ DiskCellStructure S B R ∧ IsDiskMap S B R
  | none => S.HasProperCross

/-- Flag word for a `Disk` result: `1` on a hit (`some R`), `0` on a miss (`none`), matching
`planaritySpec`'s `1`/`0` return convention. -/
def diskFlag : Option Rendition → ℕ
  | some _ => 1
  | none => 0

/-- Encoded words for a `Disk` result: `R.encode` on a hit, `[]` on a miss. -/
def diskWords : Option Rendition → List ℕ
  | some R => R.encode
  | none => []

theorem diskWords_length_pos_of_some (R : Rendition) :
    0 < (diskWords (some R)).length := by
  simp [diskWords, Rendition.encode, NodeMap.encode, Map.encode]

/-! ## Word-RAM specifications and `DiskContract` -/

/-- Word-RAM specification of `Disk` (unsupplied `B`, Lemma 8.3) at machine word
size `w` with linear time/space constant `C : ℕ` (budget `C * (S.size + 1)`).

* **Arguments:** `[a, S.encode.length, hp]`, where `a` holds `S.encode` (preserved read-only) and
  `hp` is the bump-allocator heap pointer.
* **Precondition:** `S.IsValid`, `a + S.encode.length < 2 ^ w`,
  `hp + C * (S.size + 1) + r < 2 ^ w`, owning `Assn.list a S.encode`,
  `Assn.free hp (C * (S.size + 1) + r)`, and `C * (S.size + 1)` time credits.
* **Postcondition:** returns `v ≤ hp + C * (S.size + 1)`, preserves `Assn.list a S.encode` and
  `Assn.free v r`, writes a 4-word header `[diskFlag res, bPtr, outPtr, (diskWords res).length]`
  at `hp..hp+3`, stores a `S.graph.n`-word mark array `M_B` of `B` (`Wram.markSet M_B = B`) at
  `bPtr`, and stores `diskWords res` at `outPtr` (all inside `[hp + 4, v)`), where `B` satisfies
  `DiskBagGuarantees S B` and `res` satisfies `DiskResult S B res`. -/
def diskSpec (w C : ℕ) : Spec (Society × ℕ) where
  pre := fun (S, r) args => ⨆ (a : ℕ) (hp : ℕ),
    ⌜args = [a, S.encode.length, hp] ∧ S.IsValid ∧
      a + S.encode.length < 2 ^ w ∧
      hp + C * (S.size + 1) + r < 2 ^ w⌝ *
    Assn.list a S.encode * Assn.free hp (C * (S.size + 1) + r) * $ (C * (S.size + 1) : ℤ)
  post := fun (S, r) args v =>
    ⨆ (a : ℕ) (hp : ℕ) (bPtr : ℕ) (outPtr : ℕ) (B : Finset ℕ) (M_B : List ℕ)
      (res : Option Rendition),
    ⌜args = [a, S.encode.length, hp] ∧
      hp + 4 ≤ bPtr ∧ bPtr + M_B.length ≤ outPtr ∧
      outPtr + (diskWords res).length ≤ v ∧
      v ≤ hp + C * (S.size + 1) ∧
      M_B.length = S.graph.n ∧ Wram.markSet M_B = (B : Set ℕ) ∧
      DiskBagGuarantees S B ∧ DiskResult S B res⌝ *
    Assn.list a S.encode *
    (hp ↦ diskFlag res) * (hp + 1 ↦ bPtr) * (hp + 2 ↦ outPtr) *
    (hp + 3 ↦ (diskWords res).length) *
    Assn.block (hp + 4) (bPtr - (hp + 4)) *
    Assn.list bPtr M_B *
    Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) *
    Assn.list outPtr (diskWords res) *
    Assn.block (outPtr + (diskWords res).length) (v - (outPtr + (diskWords res).length)) *
    Assn.free v r

/-- Word-RAM specification of `Disk` with a supplied 4-linked bag `B` (Lemma 8.3;
`lemma_8_3_supplied`) at machine word size `w` with linear time/space constant `C : ℕ` (budget
`C * (S.size + 1)`).

* **Arguments:** `[a, S.encode.length, mbPtr, hp]`, where `a` holds `S.encode` (preserved
  read-only), `mbPtr` holds the `S.graph.n`-word mark array `M_B` of `B` (preserved read-only),
  and `hp` is the heap pointer.
* **Precondition:** `S.IsValid`, `4 ≤ S.sites.length`, `M_B.length = S.graph.n`,
  `Wram.markSet M_B = (B : Set ℕ)`, `IsLinkedBag S.graph S.sites.toFinset B 4`,
  `a + S.encode.length < 2 ^ w`, `mbPtr + M_B.length < 2 ^ w`,
  `hp + C * (S.size + 1) + r < 2 ^ w`, owning `Assn.list a S.encode`, `Assn.list mbPtr M_B`,
  `Assn.free hp (C * (S.size + 1) + r)`, and `C * (S.size + 1)` time credits.
* **Postcondition:** returns `v ≤ hp + C * (S.size + 1)`, preserves `Assn.list a S.encode`,
  `Assn.list mbPtr M_B`, and `Assn.free v r`, writes a 3-word header
  `[diskFlag res, outPtr, (diskWords res).length]` at `hp..hp+2`, and stores `diskWords res` at
  `outPtr` inside `[hp + 3, v)` for some `res` satisfying `DiskSuppliedResult S B res`. -/
def diskSuppliedSpec (w C : ℕ) : Spec (Society × Finset ℕ × List ℕ × ℕ) where
  pre := fun (S, B, M_B, r) args => ⨆ (a : ℕ) (mbPtr : ℕ) (hp : ℕ),
    ⌜args = [a, S.encode.length, mbPtr, hp] ∧
      S.IsValid ∧ 4 ≤ S.sites.length ∧
      M_B.length = S.graph.n ∧ Wram.markSet M_B = (B : Set ℕ) ∧
      IsLinkedBag S.graph S.sites.toFinset B 4 ∧
      a + S.encode.length < 2 ^ w ∧
      mbPtr + M_B.length < 2 ^ w ∧
      hp + C * (S.size + 1) + r < 2 ^ w⌝ *
    Assn.list a S.encode * Assn.list mbPtr M_B *
    Assn.free hp (C * (S.size + 1) + r) * $ (C * (S.size + 1) : ℤ)
  post := fun (S, B, M_B, r) args v =>
    ⨆ (a : ℕ) (mbPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (res : Option Rendition),
    ⌜args = [a, S.encode.length, mbPtr, hp] ∧
      hp + 3 ≤ outPtr ∧ outPtr + (diskWords res).length ≤ v ∧
      v ≤ hp + C * (S.size + 1) ∧
      DiskSuppliedResult S B res⌝ *
    Assn.list a S.encode * Assn.list mbPtr M_B *
    (hp ↦ diskFlag res) * (hp + 1 ↦ outPtr) * (hp + 2 ↦ (diskWords res).length) *
    Assn.block (hp + 3) (outPtr - (hp + 3)) *
    Assn.list outPtr (diskWords res) *
    Assn.block (outPtr + (diskWords res).length) (v - (outPtr + (diskWords res).length)) *
    Assn.free v r

/-- **Module contract of `Disk`** (Section 2, "Module contracts"; Lemma 8.3).

There are one deterministic linkable `Module String` `m`, a fixed linear time/space constant
`C : ℕ`, and entry procedures `entry` (unsupplied `B`) and `suppliedEntry` (supplied `B`) in
`m.names` such that in every program placing `m` and at every machine word size `w`, `entry` meets
`diskSpec w C` and `suppliedEntry` meets `diskSuppliedSpec w C`. -/
def DiskContract : Prop :=
  ∃ (C : ℕ) (m : Module String) (entry suppliedEntry : String),
    m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧ suppliedEntry ∈ m.names ∧
    ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
      Meets w p (idx entry) (diskSpec w C) ∧
      Meets w p (idx suppliedEntry) (diskSuppliedSpec w C)

end

public section

end

end MinorDecomp

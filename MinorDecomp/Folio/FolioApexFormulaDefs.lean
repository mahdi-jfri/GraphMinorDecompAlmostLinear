/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.FolioApexGridQuery
public import MinorDecomp.Grid.WallFlat
public import MinorDecomp.Flpsz.SnapshotDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Dynamic One-Free-Vertex MSO₂ Formula for the apex-or-folio step of Lemma 14.1 (`folioApexFormula`)

This file defines the complete one-free-vertex `Dyn.MSO2Formula (a + 1)` queried during the
suffix-quotient sweep of **the apex-or-folio step of Lemma 14.1**:

* **Branch 1 (`apexGridDynFormula p a`, from `FolioApexGridQuery.lean`):**
  vertex `0` carries marker color `a` (`z = y`) and `Q - X` contains an `apexGrid p`-minor model.
* **Branch 2 (`irrelevantSiteFormula p a d`):**
  vertex `0` avoids colors `0, …, a` (`z ∉ X ∪ {y}`) and there exist:
  1. an apex set `A_wall` of size `mA ≤ C(p^2 + 1, 2)` disjoint from `X ∪ {y}`,
  2. a subdivision wall `W` of height `h_comp = 3 * (8 * (q + 2)) + 16` in `Q - (X ∪ {y} ∪ A_wall)`
     whose compass `Comp` avoids `N(y)` and has no cross over its four corners (`W.IsFlat`),
  3. a 4-linked public bag `Z ⊆ Comp`, marks `Marks`, component `D ⊆ Z \ Marks`, boundary
     `B = N_S(Marks) ∩ D`, `8(q + 2) × 8(q + 2)` connected grid partition `Part` of `D` in the
     public torso `S`, and a `B`-free `(2q + 4) × (2q + 4)` block `(bi, bj) ∈ Fin 3 × Fin 3`
     yielding a `2q`-workspace `W_ws`,
  4. a redundancy stamp `s ∈ {1, …, q / λ - μ + 1}` such that the `μ` consecutive FLPSZ snapshot
     tables at frames `ℓ_j = λ * (s + j) - 1` (`j < μ`) are pairwise equal (biconditional over
     every valid combinatorial snapshot pattern `pat : FolioApexSnapPattern`), and vertex `0` lies
     in the upper-left corner cell of `Frame[λ * s - 1]`.

## Main definitions and theorems
* `FolioApexMso` combinators (`disj`, `iffForm`, `exVRange`, `exESRange`, `simplePathForm`,
  `torsoAdjForm`, `torsoConnForm`, `noCrossForm`, `linkedBag4Form`, `snapRealizableForm`),
* `FolioApexSnapPattern` and computable finite enumeration `allValidSnapPatterns`,
* `irrelevantSiteFormula` and `folioApexFormula`,
* `folioApexFormula_isOneFreeVertex`: certifies `(folioApexFormula p a d).IsOneFreeVertex`.
-/

namespace MinorDecomp

open Dyn

@[expose] public section

namespace FolioApexMso

/-! ## Section 1: Parameterized MSO₂ combinators (non-clashing scratch indices) -/

variable {numColors : ℕ}

/-- Disjunction of two formulas: `φ ∨ ψ := ¬ (¬ φ ∧ ¬ ψ)`. -/
def orForm (φ ψ : MSO2Formula numColors) : MSO2Formula numColors :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Implication: `φ → ψ := ¬ (φ ∧ ¬ ψ)`. -/
def impForm (φ ψ : MSO2Formula numColors) : MSO2Formula numColors :=
  .neg (.and φ (.neg ψ))

/-- Biconditional: `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iffForm (φ ψ : MSO2Formula numColors) : MSO2Formula numColors :=
  .and (impForm φ ψ) (impForm ψ φ)

/-- Disjunction of a list of formulas (right-associated, empty = `⊥`). -/
def disj : List (MSO2Formula numColors) → MSO2Formula numColors
  | [] => .bot
  | φ :: fs => orForm φ (disj fs)

/-- `k`-fold existential quantification over vertex variables `base, …, base + k - 1`. -/
def exVRange (base : ℕ) : ℕ → MSO2Formula numColors → MSO2Formula numColors
  | 0, φ => φ
  | k + 1, φ => .existsV base (exVRange (base + 1) k φ)

/-- `k`-fold existential quantification over edge-set variables `base, …, base + k - 1`. -/
def exESRange (base : ℕ) : ℕ → MSO2Formula numColors → MSO2Formula numColors
  | 0, φ => φ
  | k + 1, φ => .existsES base (exESRange (base + 1) k φ)

/-- Universal vertex quantifier: `∀ v, φ := ¬ ∃ v, ¬ φ`. -/
def allV (v : ℕ) (φ : MSO2Formula numColors) : MSO2Formula numColors :=
  .neg (.existsV v (.neg φ))

/-- Vertex `v` avoids every color `0, …, k - 1` (for `k ≤ numColors`). -/
def vAvoidsColors (k : ℕ) (hk : k ≤ numColors) (v : ℕ) : MSO2Formula numColors :=
  conj ((List.finRange k).map fun c => .neg (.col ⟨c.1, lt_of_lt_of_le c.2 hk⟩ v))

/-- Vertex-set `X` avoids every color `0, …, k - 1` (using scratch vertex variable `vt`). -/
def vsAvoidsColors (vt : ℕ) (k : ℕ) (hk : k ≤ numColors) (X : ℕ) : MSO2Formula numColors :=
  allV vt (impForm (.vMem vt X) (vAvoidsColors k hk vt))

/-- Scratch-parameterized `vNonempty`: `∃ vt, vt ∈ X`. -/
def vNonemptyAt (vt X : ℕ) : MSO2Formula numColors :=
  .existsV vt (.vMem vt X)

/-- Scratch-parameterized `vSubset`: `∀ vt, vt ∈ X → vt ∈ Y`. -/
def vSubsetAt (vt X Y : ℕ) : MSO2Formula numColors :=
  allV vt (impForm (.vMem vt X) (.vMem vt Y))

/-- Scratch-parameterized `vDisjoint`: `¬ ∃ vt, vt ∈ X ∧ vt ∈ Y`. -/
def vDisjointAt (vt X Y : ℕ) : MSO2Formula numColors :=
  .neg (.existsV vt (.and (.vMem vt X) (.vMem vt Y)))

/-- Vertex `u` is adjacent to some vertex of set `S` (using scratch vertex `vt`). -/
def vAdjSetAt (vt u S : ℕ) : MSO2Formula numColors :=
  .existsV vt (.and (.vMem vt S) (adj u vt))

/-- Scratch-parameterized `vConnected`: `X` is nonempty and induces a connected subgraph
(using scratch vertex variables `vt₁, vt₂` and cut vertex-set variable `vst`). -/
def vConnectedAt (vt₁ vt₂ vst X : ℕ) : MSO2Formula numColors :=
  .and (vNonemptyAt vt₁ X)
    (.neg (.existsVS vst
      (.and (vSubsetAt vt₁ vst X)
        (.and (vNonemptyAt vt₁ vst)
          (.and (.existsV vt₁ (.and (.vMem vt₁ X) (.neg (.vMem vt₁ vst))))
            (.neg (.existsV vt₁ (.existsV vt₂
              (.and (.vMem vt₁ vst)
                (.and (.vMem vt₂ X)
                  (.and (.neg (.vMem vt₂ vst)) (adj vt₁ vt₂))))))))))))

/-- Edge `e` lies in edge-set `E` and joins `u` and `v` (`u ≠ v`). -/
def eJoinsIn (E u v : ℕ) : MSO2Formula numColors :=
  .and (.neg (.vEq u v))
    (.existsE 0 (.and (.eMem 0 E) (.and (.inc u 0) (.inc v 0))))

/-- Every edge in `E` has both endpoints in `P`, and `P` is nonempty and connected via edges in `E`
(uses scratch vertices `vt₁, vt₂` and scratch vertex-set `vst`). -/
def eConnectedAt (vt₁ vt₂ vst P E : ℕ) : MSO2Formula numColors :=
  .and
    (.neg (.existsE 0 (.and (.eMem 0 E)
      (.existsV vt₁ (.and (.inc vt₁ 0) (.neg (.vMem vt₁ P)))))))
    (.and (vNonemptyAt vt₁ P)
      (.neg (.existsVS vst
        (.and (vSubsetAt vt₁ vst P)
          (.and (vNonemptyAt vt₁ vst)
            (.and (.existsV vt₁ (.and (.vMem vt₁ P) (.neg (.vMem vt₁ vst))))
              (.neg (.existsV vt₁ (.existsV vt₂
                (.and (.vMem vt₁ vst)
                  (.and (.vMem vt₂ P)
                    (.and (.neg (.vMem vt₂ vst)) (eJoinsIn E vt₁ vt₂)))))))))))))

/-- Vertex `v` is incident to exactly 1 edge in `E` (uses edge variables `0, 1`). -/
def vDeg1InE (E v : ℕ) : MSO2Formula numColors :=
  .existsE 0 (.and (.eMem 0 E) (.and (.inc v 0)
    (.neg (.existsE 1 (.and (.eMem 1 E) (.and (.inc v 1) (.neg (.eEq 0 1))))))))

/-- Vertex `v` is incident to exactly 2 edges in `E` (uses edge variables `0, 1, 2`). -/
def vDeg2InE (E v : ℕ) : MSO2Formula numColors :=
  .existsE 0 (.existsE 1
    (.and (.eMem 0 E) (.and (.eMem 1 E)
      (.and (.inc v 0) (.and (.inc v 1) (.and (.neg (.eEq 0 1))
        (.neg (.existsE 2 (.and (.eMem 2 E) (.and (.inc v 2)
          (.and (.neg (.eEq 2 0)) (.neg (.eEq 2 1)))))))))))))

/-- `(P, E)` is a simple path from `u` to `v` (`u ≠ v`):
`u, v ∈ P`, `P` is `E`-connected with all edges of `E` inside `P`, `u` and `v` have `E`-degree 1,
and every other vertex of `P` has `E`-degree 2 (uses scratch `vt₁, vt₂, vst`). -/
def simplePathForm (vt₁ vt₂ vst P E u v : ℕ) : MSO2Formula numColors :=
  .and (.neg (.vEq u v))
    (.and (.vMem u P)
      (.and (.vMem v P)
        (.and (eConnectedAt vt₁ vt₂ vst P E)
          (.and (vDeg1InE E u)
            (.and (vDeg1InE E v)
              (allV vt₁ (impForm (.and (.vMem vt₁ P) (.and (.neg (.vEq vt₁ u)) (.neg (.vEq vt₁ v))))
                (vDeg2InE E vt₁))))))))

/-- Public torso adjacency `S.Adj u v` for `u, v ∈ Z` inside `Comp`:
`u ≠ v ∧ u ∈ Z ∧ v ∈ Z ∧ (adj(u, v) ∨ ∃ C ⊆ Comp \ Z, vConnected(C) ∧ adj(u, C) ∧ adj(v, C))`.
Uses scratch vertices `vt₁, vt₂` and scratch vertex-sets `vst₁` (for `C`) and `vst₂` (cut for `C`). -/
def torsoAdjForm (vt₁ vt₂ vst₁ vst₂ vsComp vsZ u v : ℕ) : MSO2Formula numColors :=
  .and (.neg (.vEq u v))
    (.and (.vMem u vsZ)
      (.and (.vMem v vsZ)
        (orForm (adj u v)
          (.existsVS vst₁
            (.and (vSubsetAt vt₁ vst₁ vsComp)
              (.and (vDisjointAt vt₁ vst₁ vsZ)
                (.and (vConnectedAt vt₁ vt₂ vst₂ vst₁)
                  (.and (vAdjSetAt vt₁ u vst₁) (vAdjSetAt vt₁ v vst₁)))))))))

/-- Vertex set `X ⊆ Z` is nonempty and connected under `torsoAdjForm`.
Uses scratch vertices `vt₁, vt₂, vt₃, vt₄` and scratch vertex-sets `vst₀` (cut), `vst₁, vst₂` (for `torsoAdj`). -/
def torsoConnForm (vt₁ vt₂ vt₃ vt₄ vst₀ vst₁ vst₂ vsComp vsZ X : ℕ) : MSO2Formula numColors :=
  .and (vNonemptyAt vt₁ X)
    (.neg (.existsVS vst₀
      (.and (vSubsetAt vt₁ vst₀ X)
        (.and (vNonemptyAt vt₁ vst₀)
          (.and (.existsV vt₁ (.and (.vMem vt₁ X) (.neg (.vMem vt₁ vst₀))))
            (.neg (.existsV vt₁ (.existsV vt₂
              (.and (.vMem vt₁ vst₀)
                (.and (.vMem vt₂ X)
                  (.and (.neg (.vMem vt₂ vst₀))
                    (torsoAdjForm vt₃ vt₄ vst₁ vst₂ vsComp vsZ vt₁ vt₂))))))))))))

/-- Some `u ∈ X` and `v ∈ Y` are adjacent in the public torso `S`. -/
def torsoJoinForm (vt₁ vt₂ vt₃ vt₄ vst₁ vst₂ vsComp vsZ X Y : ℕ) : MSO2Formula numColors :=
  .existsV vt₁ (.existsV vt₂
    (.and (.vMem vt₁ X)
      (.and (.vMem vt₂ Y)
        (torsoAdjForm vt₃ vt₄ vst₁ vst₂ vsComp vsZ vt₁ vt₂))))

/-- Absence of a cross over the four corners `(c0, c1, c2, c3)` inside `Comp`:
`¬ ∃ K₁ K₂ ⊆ Comp`, disjoint, both connected, with `c0, c2 ∈ K₁` and `c1, c3 ∈ K₂`.
Uses scratch vertices `vt₁, vt₂` and scratch vertex-sets `vst₀, vst₁, vst₂`. -/
def noCrossForm (vt₁ vt₂ vst₀ vst₁ vst₂ vsComp c0 c1 c2 c3 : ℕ) : MSO2Formula numColors :=
  .neg (.existsVS vst₀ (.existsVS vst₁
    (.and (vSubsetAt vt₁ vst₀ vsComp)
      (.and (vSubsetAt vt₁ vst₁ vsComp)
        (.and (vDisjointAt vt₁ vst₀ vst₁)
          (.and (vConnectedAt vt₁ vt₂ vst₂ vst₀)
            (.and (vConnectedAt vt₁ vt₂ vst₂ vst₁)
              (.and (.vMem c0 vst₀)
                (.and (.vMem c2 vst₀)
                  (.and (.vMem c1 vst₁) (.vMem c3 vst₁)))))))))))

/-- Helper: `k` distinct vertices `zs[0], …, zs[k-1]` in `Z` have `k` pairwise disjoint connected
subsets of `Comp` linking each `zs[i]` to distinct corners chosen from `[c0, c1, c2, c3]`.
Uses scratch vertices `vt₁, vt₂` and scratch vertex-sets `vst₀, …, vst₄` (`vst₀..vst_{k-1}` for the
`k` connected sets, `vst₄` as the connectivity cut variable). -/
def linkKToCorners (vt₁ vt₂ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp : ℕ)
    (corners : List ℕ) (zs : List ℕ) : MSO2Formula numColors :=
  let ks : List ℕ := [vst₀, vst₁, vst₂, vst₃].take zs.length
  let permDisj : List (List ℕ) :=
    match zs.length with
    | 1 => corners.map fun c => [c]
    | 2 => corners.flatMap fun c1 =>
             (corners.filter (· ≠ c1)).map fun c2 => [c1, c2]
    | 3 => corners.flatMap fun c1 =>
             (corners.filter (· ≠ c1)).flatMap fun c2 =>
               (corners.filter fun c3 => c3 ≠ c1 && c3 ≠ c2).map fun c3 => [c1, c2, c3]
    | 4 => corners.flatMap fun c1 =>
             (corners.filter (· ≠ c1)).flatMap fun c2 =>
               (corners.filter fun c3 => c3 ≠ c1 && c3 ≠ c2).flatMap fun c3 =>
                 (corners.filter fun c4 => c4 ≠ c1 && c4 ≠ c2 && c4 ≠ c3).map fun c4 => [c1, c2, c3, c4]
    | _ => [[]]
  let rec wrapEx : List ℕ → MSO2Formula numColors → MSO2Formula numColors
    | [], φ => φ
    | v :: vs, φ => .existsVS v (wrapEx vs φ)
  wrapEx ks
    (.and
      (conj (ks.map fun K => .and (vSubsetAt vt₁ K vsComp) (vConnectedAt vt₁ vt₂ vst₄ K)))
      (.and
        (conj ((List.range ks.length).flatMap fun i =>
          (List.range (ks.length - (i + 1))).map fun d =>
            vDisjointAt vt₁ (ks.getD i 0) (ks.getD (i + 1 + d) 0)))
        (.and
          (conj ((List.range ks.length).map fun i => .vMem (zs.getD i 0) (ks.getD i 0)))
          (disj (permDisj.map fun cs =>
            conj ((List.range ks.length).map fun i => .vMem (cs.getD i 0) (ks.getD i 0)))))))

/-- `Z` is a 4-linked public bag of `W.compassSociety`:
1. `Z ⊆ Comp` and `{c0, c1, c2, c3} ⊆ Z`,
2. Every connected component `C ⊆ Comp \ Z` has at most 3 neighbours in `Z`,
3. Every `k ∈ {1, 2, 3, 4}` distinct vertices of `Z` link disjointly in `Comp` to distinct corners.
Uses scratch vertices `vt₀, …, vt₅` (`vt₀..vt₃` for quantified vertices, `vt₄, vt₅` for inner checks)
and scratch vertex-sets `vst₀, …, vst₄`. -/
def linkedBag4Form (vt₀ vt₁ vt₂ vt₃ vt₄ vt₅ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp vsZ c0 c1 c2 c3 : ℕ) :
    MSO2Formula numColors :=
  let corners := [c0, c1, c2, c3]
  let threeNbr : MSO2Formula numColors :=
    .neg (.existsVS vst₀
      (.and (vSubsetAt vt₄ vst₀ vsComp)
        (.and (vDisjointAt vt₄ vst₀ vsZ)
          (.and (vConnectedAt vt₄ vt₅ vst₁ vst₀)
            (.existsV vt₀ (.existsV vt₁ (.existsV vt₂ (.existsV vt₃
              (.and (.vMem vt₀ vsZ) (.and (.vMem vt₁ vsZ) (.and (.vMem vt₂ vsZ) (.and (.vMem vt₃ vsZ)
                (.and (.neg (.vEq vt₀ vt₁)) (.and (.neg (.vEq vt₀ vt₂)) (.and (.neg (.vEq vt₀ vt₃))
                  (.and (.neg (.vEq vt₁ vt₂)) (.and (.neg (.vEq vt₁ vt₃)) (.and (.neg (.vEq vt₂ vt₃))
                    (.and (vAdjSetAt vt₄ vt₀ vst₀) (.and (vAdjSetAt vt₄ vt₁ vst₀)
                      (.and (vAdjSetAt vt₄ vt₂ vst₀) (vAdjSetAt vt₄ vt₃ vst₀))))))))))))))))))))))
  let link1 : MSO2Formula numColors :=
    allV vt₀ (impForm (.vMem vt₀ vsZ)
      (linkKToCorners vt₄ vt₅ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp corners [vt₀]))
  let link2 : MSO2Formula numColors :=
    allV vt₀ (allV vt₁ (impForm
      (.and (.vMem vt₀ vsZ) (.and (.vMem vt₁ vsZ) (.neg (.vEq vt₀ vt₁))))
      (linkKToCorners vt₄ vt₅ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp corners [vt₀, vt₁])))
  let link3 : MSO2Formula numColors :=
    allV vt₀ (allV vt₁ (allV vt₂ (impForm
      (.and (.vMem vt₀ vsZ) (.and (.vMem vt₁ vsZ) (.and (.vMem vt₂ vsZ)
        (.and (.neg (.vEq vt₀ vt₁)) (.and (.neg (.vEq vt₀ vt₂)) (.neg (.vEq vt₁ vt₂)))))))
      (linkKToCorners vt₄ vt₅ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp corners [vt₀, vt₁, vt₂]))))
  let link4 : MSO2Formula numColors :=
    allV vt₀ (allV vt₁ (allV vt₂ (allV vt₃ (impForm
      (.and (.vMem vt₀ vsZ) (.and (.vMem vt₁ vsZ) (.and (.vMem vt₂ vsZ) (.and (.vMem vt₃ vsZ)
        (.and (.neg (.vEq vt₀ vt₁)) (.and (.neg (.vEq vt₀ vt₂)) (.and (.neg (.vEq vt₀ vt₃))
          (.and (.neg (.vEq vt₁ vt₂)) (.and (.neg (.vEq vt₁ vt₃)) (.neg (.vEq vt₂ vt₃)))))))))))
      (linkKToCorners vt₄ vt₅ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp corners [vt₀, vt₁, vt₂, vt₃])))))
  .and (vSubsetAt vt₄ vsZ vsComp)
    (.and (.vMem c0 vsZ)
      (.and (.vMem c1 vsZ)
        (.and (.vMem c2 vsZ)
          (.and (.vMem c3 vsZ)
            (.and threeNbr (.and link1 (.and link2 (.and link3 link4))))))))

/-! ## Section 2: Elementary `h × h`-wall vertex and edge tables -/

/-- Row-major enumeration of the coordinates `(i, j)` of `elemWallCoords h h`. -/
def folioApexWallCoords (h : ℕ) : List (ℕ × ℕ) :=
  (List.range h).flatMap fun i =>
    (List.range (2 * h)).filterMap fun j =>
      if isElemWallCorner h h i j = false then some (i, j) else none

/-- Index of grid coordinate `(i, j)` inside `folioApexWallCoords h` (or `0` if absent). -/
def folioApexWallCoordIdx (h i j : ℕ) : ℕ :=
  (folioApexWallCoords h).findIdx fun p => p.1 == i && p.2 == j

/-- Decidable Boolean form of `isElemWallEdge`. -/
def isElemWallEdgeBool (h r i₁ j₁ i₂ j₂ : ℕ) : Bool :=
  decide (i₁ < h ∧ j₁ < 2 * r ∧ i₂ < h ∧ j₂ < 2 * r ∧
    isElemWallCorner h r i₁ j₁ = false ∧ isElemWallCorner h r i₂ j₂ = false ∧
    ((i₁ = i₂ ∧ (j₁ + 1 = j₂ ∨ j₂ + 1 = j₁)) ∨
     (j₁ = j₂ ∧ ((i₁ + 1 = i₂ ∧ i₁ % 2 = j₁ % 2) ∨ (i₂ + 1 = i₁ ∧ i₂ % 2 = j₁ % 2)))))

/-- Directed/undirected edges `(idx₁, idx₂)` (`idx₁ < idx₂`) of `elemWallAdj h h`, indexed into
`folioApexWallCoords h`. -/
def folioApexWallEdges (h : ℕ) : List (ℕ × ℕ) :=
  let coords := folioApexWallCoords h
  (List.range coords.length).flatMap fun idx₁ =>
    let p₁ := coords.getD idx₁ (0, 0)
    (List.range (coords.length - (idx₁ + 1))).filterMap fun d =>
      let idx₂ := idx₁ + 1 + d
      let p₂ := coords.getD idx₂ (0, 0)
      if isElemWallEdgeBool h h p₁.1 p₁.2 p₂.1 p₂.2 then some (idx₁, idx₂) else none

/-- Indices into `folioApexWallEdges h` whose endpoints both lie on `elemWallOuterBoundary h h`. -/
def folioApexWallPerimEdgeIdxs (h : ℕ) : List ℕ :=
  let coords := folioApexWallCoords h
  let edges := folioApexWallEdges h
  let isPer (p : ℕ × ℕ) : Bool := decide (gridVertex (2 * h) p.1 p.2 ∈ elemWallOuterBoundary h h)
  (List.range edges.length).filter fun k =>
    let e := edges.getD k (0, 0)
    isPer (coords.getD e.1 (0, 0)) && isPer (coords.getD e.2 (0, 0))

/-- Index in `folioApexWallCoords h` of the `k`-th corner `elemWallCorner h h k` (`k : Fin 4`). -/
def folioApexWallCornerIdx (h : ℕ) (k : Fin 4) : ℕ :=
  match k with
  | ⟨0, _⟩ => folioApexWallCoordIdx h 0 0
  | ⟨1, _⟩ => folioApexWallCoordIdx h 0 (2 * h - 2)
  | ⟨2, _⟩ => folioApexWallCoordIdx h (h - 1) (if h % 2 = 0 then 2 * h - 2 else 2 * h - 1)
  | ⟨3, _⟩ => folioApexWallCoordIdx h (h - 1) (if h % 2 = 0 then 0 else 1)

/-- Index in `folioApexWallCoords h` of the strictly interior vertex `(1, 2)` (for `h ≥ 4`). -/
def folioApexWallInnerIdx (h : ℕ) : ℕ :=
  folioApexWallCoordIdx h 1 2

/-! ## Section 3: Pure combinatorial FLPSZ snapshot patterns (`FolioApexSnapPattern`) -/

/-- Purely combinatorial representation of a root-free `CanonicalSnapshot I η`
(matching `I.camera` when `I.G.roots = X` is disjoint from `I.diskExtVerts W ℓ`):
* `tCard`: number of old vertices `|T| ≤ M`,
* `edges`: strictly increasing pairs `(u, v)` (`u < v < tCard`, `|edges| ≤ M - tCard`),
* `outMask`: for each `u < tCard`, strictly increasing list of apex indices `< aPlusM`,
* `s`: number of new boundary vertices `≤ η`,
* `f`: list of length `s` giving each new vertex's unique neighbor (`Sum.inl u` for `u < tCard`,
  or `Sum.inr c'` for `c' < s`, `c' ≠ c`, symmetric). -/
structure FolioApexSnapPattern where
  tCard : ℕ
  edges : List (ℕ × ℕ)
  outMask : List (List ℕ)
  s : ℕ
  f : List (Sum ℕ ℕ)
  deriving DecidableEq

/-- Number of new pendant neighbors of old vertex `u` in `pat`. -/
def FolioApexSnapPattern.newDeg (pat : FolioApexSnapPattern) (u : ℕ) : ℕ :=
  (pat.f.filter fun x => decide (x = Sum.inl u)).length

/-- All undirected edges `(x, y)` (`x < y`) of the reconstructed graph `H'` of `pat`, where old
vertices are indexed `0, …, pat.tCard - 1` and new vertices are indexed `pat.tCard, …, pat.tCard + pat.s - 1`. -/
def FolioApexSnapPattern.allEdges (pat : FolioApexSnapPattern) : List (ℕ × ℕ) :=
  let newOld : List (ℕ × ℕ) :=
    (List.range pat.s).filterMap fun c =>
      match pat.f.getD c (Sum.inl 0) with
      | Sum.inl u => some (u, pat.tCard + c)
      | Sum.inr _ => none
  let newNew : List (ℕ × ℕ) :=
    (List.range pat.s).filterMap fun c =>
      match pat.f.getD c (Sum.inl 0) with
      | Sum.inr c' => if c < c' then some (pat.tCard + c, pat.tCard + c') else none
      | Sum.inl _ => none
  pat.edges ++ newOld ++ newNew

/-- Check whether there exists an ambient simple graph `H` on `{0, …, 2 * M - 1}` with
`{0, …, pat.tCard - 1} ⊆ V(H)`, `pat.edges ⊆ E(H)`, `pat.newDeg u ≤ deg_H(u)` for all `u < pat.tCard`,
and `|E(H)| + is(H) ≤ M`. (Computable finite search over vertex count `nH ∈ [pat.tCard, 2 * M]`
and edge subsets of size `≤ M`.) -/
def FolioApexSnapPattern.hasAmbientBool (M : ℕ) (pat : FolioApexSnapPattern) : Bool :=
  let allPairs (n : ℕ) : List (ℕ × ℕ) :=
    (List.range n).flatMap fun u =>
      (List.range (n - (u + 1))).map fun d => (u, u + 1 + d)
  let rec subsetsAtMost {α : Type} : ℕ → List α → List (List α)
    | _, [] => [[]]
    | 0, _ => [[]]
    | k + 1, a :: tl =>
        subsetsAtMost (k + 1) tl ++ (subsetsAtMost k tl).map (a :: ·)
  let checkN (nH : ℕ) : Bool :=
    let base := pat.edges
    let extraPool := (allPairs nH).filter fun e => !base.contains e
    if M < base.length then false
    else
      (subsetsAtMost (M - base.length) extraPool).any fun extra =>
        let E := base ++ extra
        let deg (v : ℕ) : ℕ := (E.filter fun e => e.1 == v || e.2 == v).length
        let iso := ((List.range nH).filter fun v => deg v == 0).length
        decide (E.length + iso ≤ M) &&
          (List.range pat.tCard).all fun u => decide (pat.newDeg u ≤ deg u)
  (List.range (2 * M + 1 - pat.tCard)).any fun d => checkN (pat.tCard + d)

/-- Finite computable list of all valid combinatorial snapshot patterns `(M, aPlusM, η)`. -/
def allValidSnapPatterns (M aPlusM η : ℕ) : List FolioApexSnapPattern :=
  let rec subsets {α : Type} : List α → List (List α)
    | [] => [[]]
    | a :: tl => subsets tl ++ (subsets tl).map (a :: ·)
  let rec subsetsAtMost {α : Type} : ℕ → List α → List (List α)
    | _, [] => [[]]
    | 0, _ => [[]]
    | k + 1, a :: tl =>
        subsetsAtMost (k + 1) tl ++ (subsetsAtMost k tl).map (a :: ·)
  let rec listsOfLen {α : Type} (pool : List α) : ℕ → List (List α)
    | 0 => [[]]
    | k + 1 => (listsOfLen pool k).flatMap fun tl => pool.map (· :: tl)
  let allApexMasks : List (List ℕ) := subsets (List.range aPlusM)
  (List.range (M + 1)).flatMap fun tCard =>
    let pairPool : List (ℕ × ℕ) :=
      (List.range tCard).flatMap fun u =>
        (List.range (tCard - (u + 1))).map fun d => (u, u + 1 + d)
    let edgeLists := subsetsAtMost (M - tCard) pairPool
    let maskLists := listsOfLen allApexMasks tCard
    (List.range (η + 1)).flatMap fun s =>
      let fPool : List (Sum ℕ ℕ) :=
        (List.range tCard).map Sum.inl ++ (List.range s).map Sum.inr
      let validFLists := (listsOfLen fPool s).filter fun f =>
        (List.range s).all fun c =>
          match f.getD c (Sum.inl 0) with
          | Sum.inl u => decide (u < tCard)
          | Sum.inr c' => decide (c' < s ∧ c' ≠ c ∧ f.getD c' (Sum.inl 0) = Sum.inr c)
      edgeLists.flatMap fun edges =>
        maskLists.flatMap fun outMask =>
          validFLists.filterMap fun f =>
            let pat : FolioApexSnapPattern := ⟨tCard, edges, outMask, s, f⟩
            if pat.hasAmbientBool M then some pat else none

/-! ## Section 4: Complete apex-or-folio formula `irrelevantSiteFormula` and `folioApexFormula` -/

/-- Workspace cell `(i, j)` (`i, j < 2 * q`) mapped to its `vsPart` variable index in
`Part` (`N = 8 * (q + 2)`) for block `(bi, bj) : Fin 3 × Fin 3`. -/
def wsCellVs (vsPartBase q : ℕ) (bi bj : Fin 3) (i j : ℕ) : ℕ :=
  let N := 8 * (q + 2)
  let r0 := q + 2 + bi.1 * (2 * q + 4)
  let c0 := q + 2 + bj.1 * (2 * q + 4)
  vsPartBase + (r0 + i + 2) * N + (c0 + j + 2)

/-- List of `vsPart` variable indices belonging to `W_ws.diskVerts ℓ` (all cells `(i, j)` with
`q - 1 - ℓ ≤ i, j ≤ q + ℓ`). -/
def wsDiskCellVsList (vsPartBase q : ℕ) (bi bj : Fin 3) (ℓ : ℕ) : List ℕ :=
  let lo := q - 1 - ℓ
  let hi := q + ℓ
  (List.range (hi + 1 - lo)).flatMap fun di =>
    (List.range (hi + 1 - lo)).map fun dj =>
      wsCellVs vsPartBase q bi bj (lo + di) (lo + dj)

/-- Sorted list of left/right cells `(i, j)` of `Frame[ℓ]` in strictly increasing `frameKey q ℓ` order,
paired with their `vsPart` variable index. -/
def wsFrameLRCells (vsPartBase q : ℕ) (bi bj : Fin 3) (ℓ : ℕ) : List (ℕ × ℕ × ℕ) :=
  if ℓ < q then
    let lo := q - 1 - ℓ
    let hi := q + ℓ
    -- Right side (`frameRank = 2q + i`, `i = lo + 1 .. hi - 1`, `j = hi`), then
    -- Left side (`frameRank = 6q + (2q - 1 - i)`, `i = hi - 1` down to `lo + 1`, `j = lo`).
    -- (Note: top-right `(lo, hi)` and bottom-right `(hi, hi)` have `frameSide = .up / .down`!)
    let innerCount := hi - lo - 1
    let rightCells : List (ℕ × ℕ × ℕ) :=
      (List.range innerCount).map fun d =>
        let i := lo + 1 + d
        (i, hi, wsCellVs vsPartBase q bi bj i hi)
    let leftCells : List (ℕ × ℕ × ℕ) :=
      (List.range innerCount).map fun d =>
        let i := hi - 1 - d
        (i, lo, wsCellVs vsPartBase q bi bj i lo)
    rightCells ++ leftCells
  else []

/-- Vertex `v` belongs to `W_ws.diskVerts ℓ` (finite disjunction over cells of the `ℓ`-disk). -/
def vInDiskForm (vsPartBase q : ℕ) (bi bj : Fin 3) (ℓ v : ℕ) : MSO2Formula numColors :=
  disj ((wsDiskCellVsList vsPartBase q bi bj ℓ).map fun C => .vMem v C)

/-- Vertex `v` belongs to `I.diskExtVerts W_ws ℓ`: either `v ∈ W_ws.diskVerts ℓ`, or
`v ∈ Comp \ Z` and its connected component `C` in `Comp \ Z` has at least one neighbor in `Z`
and EVERY neighbor of `C` in `Z` lies in `W_ws.diskVerts ℓ`.
Uses scratch vertices `vt₁, vt₂` and scratch vertex-sets `vst₀, vst₁`. -/
def vInDiskExtForm (vt₁ vt₂ vst₀ vst₁ vsComp vsZ vsPartBase q : ℕ) (bi bj : Fin 3) (ℓ v : ℕ) :
    MSO2Formula numColors :=
  orForm (vInDiskForm vsPartBase q bi bj ℓ v)
    (.and (.vMem v vsComp)
      (.and (.neg (.vMem v vsZ))
        (.existsVS vst₀
          (.and (vSubsetAt vt₁ vst₀ vsComp)
            (.and (vDisjointAt vt₁ vst₀ vsZ)
              (.and (.vMem v vst₀)
                (.and (vConnectedAt vt₁ vt₂ vst₁ vst₀)
                  (.and
                    -- `vst₀` is a full component of `Comp \ Z`: no edge to `(Comp \ Z) \ vst₀`
                    (.neg (.existsV vt₁ (.existsV vt₂
                      (.and (.vMem vt₁ vst₀)
                        (.and (.vMem vt₂ vsComp)
                          (.and (.neg (.vMem vt₂ vsZ))
                            (.and (.neg (.vMem vt₂ vst₀)) (adj vt₁ vt₂))))))))
                    (.and
                      -- nonempty terminal set in `Z`
                      (.existsV vt₁ (.and (.vMem vt₁ vsZ) (vAdjSetAt vt₂ vt₁ vst₀)))
                      -- every terminal in `Z` lies in `W_ws.diskVerts ℓ`
                      (allV vt₁ (impForm (.and (.vMem vt₁ vsZ) (vAdjSetAt vt₂ vt₁ vst₀))
                        (vInDiskForm vsPartBase q bi bj ℓ vt₁))))))))))))

/-- Vertex `v` is adjacent in `Q` to apex index `idx < a + mA`, where `idx < a` refers to the
unique vertex of color `idx` and `idx = a + j` (`j < mA`) refers to vertex variable `vApBase + j`. -/
def vAdjApexForm (a vt vApBase idx v : ℕ) : MSO2Formula (a + 1) :=
  if h : idx < a then
    .existsV vt (.and (.col ⟨idx, Nat.lt_succ_of_lt h⟩ vt) (adj v vt))
  else
    adj v (vApBase + (idx - a))

/-- MSO₂ formula expressing `I.IsRealizable W_ws ℓ η σ` for a combinatorial pattern `pat`:
* quantifies `tCard + s` distinct branch vertices `vSnapBase + 0 .. tCard + s - 1`,
* old vertices `u < tCard` lie in `diskExtVerts(ℓ - 1)` and satisfy all apex-neighbor demands `outMask[u]`,
* new vertices `c < s` lie in left/right cells of `Frame[ℓ]` in strictly increasing `frameKey` order,
* for each edge `e = (x, y)` of `pat.allEdges`, quantifies a simple path `(SP_e, SE_e)` inside
  `diskExtVerts(ℓ)` avoiding all other branch vertices and internally disjoint across edges,
  whose every internal public vertex (`∈ vsD`) lies in `W_ws.diskVerts (ℓ - 1)`. -/
def snapRealizableForm (a q : ℕ) (bi bj : Fin 3)
    (vApBase vSnapBase vScr vsComp vsZ vsD vsPartBase vsSnapPBase vsScr esSnapBase : ℕ)
    (ℓ : ℕ) (pat : FolioApexSnapPattern) : MSO2Formula (a + 1) :=
  let nVerts := pat.tCard + pat.s
  let edges := pat.allEdges
  let nEdges := edges.length
  let lrCells := wsFrameLRCells vsPartBase q bi bj ℓ
  let vt₀ := vScr
  let vt₁ := vScr + 1
  let vt₂ := vScr + 2
  let vst₀ := vsScr
  let vst₁ := vsScr + 1
  -- Pairwise distinct branch vertices
  let distinctPhi : MSO2Formula (a + 1) :=
    conj ((List.range nVerts).flatMap fun i =>
      (List.range (nVerts - (i + 1))).map fun d =>
        .neg (.vEq (vSnapBase + i) (vSnapBase + (i + 1 + d))))
  -- Old vertices in `diskExtVerts (ℓ - 1)` + apex neighbor demands
  let oldClauses : MSO2Formula (a + 1) :=
    conj ((List.range pat.tCard).map fun u =>
      .and
        (vInDiskExtForm vt₀ vt₁ vst₀ vst₁ vsComp vsZ vsPartBase q bi bj (ℓ - 1) (vSnapBase + u))
        (conj ((pat.outMask.getD u []).map fun idx =>
          vAdjApexForm a vt₀ vApBase idx (vSnapBase + u))))
  -- New vertices in left/right cells of `Frame[ℓ]` in strictly increasing `lrCells` index order
  let newInLR : MSO2Formula (a + 1) :=
    conj ((List.range pat.s).map fun c =>
      disj (lrCells.map fun entry => .vMem (vSnapBase + pat.tCard + c) entry.2.2))
  let newOrdered : MSO2Formula (a + 1) :=
    conj ((List.range pat.s).flatMap fun c₁ =>
      (List.range (pat.s - (c₁ + 1))).map fun d =>
        let c₂ := c₁ + 1 + d
        conj ((List.range lrCells.length).flatMap fun k₁ =>
          (List.range (k₁ + 1)).map fun k₂ =>
            -- Cannot have `φ(c₁) ∈ lrCells[k₁]` and `φ(c₂) ∈ lrCells[k₂]` with `k₂ ≤ k₁`!
            .neg (.and (.vMem (vSnapBase + pat.tCard + c₁) (lrCells.getD k₁ (0, 0, 0)).2.2)
                       (.vMem (vSnapBase + pat.tCard + c₂) (lrCells.getD k₂ (0, 0, 0)).2.2))))
  -- Edge paths `(SP_k, SE_k)` inside `diskExtVerts ℓ`
  let pathClauses : MSO2Formula (a + 1) :=
    conj ((List.range nEdges).map fun k =>
      let e := edges.getD k (0, 0)
      let pk := vsSnapPBase + k
      let ek := esSnapBase + k
      let vu := vSnapBase + e.1
      let vv := vSnapBase + e.2
      .and (simplePathForm vt₀ vt₁ vst₀ pk ek vu vv)
        (.and
          -- Every vertex of `SP_k` lies in `diskExtVerts ℓ`
          (allV vt₀ (impForm (.vMem vt₀ pk)
            (vInDiskExtForm vt₁ vt₂ vst₀ vst₁ vsComp vsZ vsPartBase q bi bj ℓ vt₀)))
          (.and
            -- Every internal vertex of `SP_k` avoids all branch vertices
            (conj ((List.range nVerts).filterMap fun w =>
              if w ≠ e.1 && w ≠ e.2 then some (.neg (.vMem (vSnapBase + w) pk)) else none))
            -- Every internal public vertex (`∈ vsD`) of `SP_k` lies in `W_ws.diskVerts (ℓ - 1)`
            (allV vt₀ (impForm
              (.and (.vMem vt₀ pk) (.and (.neg (.vEq vt₀ vu)) (.and (.neg (.vEq vt₀ vv)) (.vMem vt₀ vsD))))
              (vInDiskForm vsPartBase q bi bj (ℓ - 1) vt₀))))))
  -- Pairwise internal disjointness of edge paths `SP_{k₁}, SP_{k₂}`
  let pathDisj : MSO2Formula (a + 1) :=
    conj ((List.range nEdges).flatMap fun k₁ =>
      let e₁ := edges.getD k₁ (0, 0)
      (List.range (nEdges - (k₁ + 1))).map fun d =>
        let k₂ := k₁ + 1 + d
        let e₂ := edges.getD k₂ (0, 0)
        .neg (.existsV vt₀
          (.and (.vMem vt₀ (vsSnapPBase + k₁))
            (.and (.vMem vt₀ (vsSnapPBase + k₂))
              (.and (.neg (.vEq vt₀ (vSnapBase + e₁.1)))
                (.and (.neg (.vEq vt₀ (vSnapBase + e₁.2)))
                  (.and (.neg (.vEq vt₀ (vSnapBase + e₂.1)))
                    (.neg (.vEq vt₀ (vSnapBase + e₂.2))))))))))
  exVRange vSnapBase nVerts
    (exVSRange vsSnapPBase nEdges
      (exESRange esSnapBase nEdges
        (.and distinctPhi
          (.and oldClauses
            (.and newInLR
              (.and newOrdered
                (.and pathClauses pathDisj)))))))

/-- Inner body of Branch 2 for fixed apex count `mA ≤ C(p^2 + 1, 2)` and fixed block
`(bi, bj) : Fin 3 × Fin 3`: checks `μ` consecutive equal FLPSZ snapshot tables starting at some
`s ∈ {1, …, q / lam - μ + 1}` and asserts `z` (vertex `0`) lies in the upper-left corner cell
`(q - 1 - (lam * s - 1), q - 1 - (lam * s - 1))` of `Frame[lam * s - 1]`. -/
def blockStampBody (a mA q lam η μ M_snap : ℕ) (bi bj : Fin 3)
    (vApBase vSnapBase vScr vsComp vsZ vsD vsB vsPartBase vsSnapPBase vsScr esSnapBase : ℕ) :
    MSO2Formula (a + 1) :=
  let N := 8 * (q + 2)
  let r0 := q + 2 + bi.1 * (2 * q + 4)
  let c0 := q + 2 + bj.1 * (2 * q + 4)
  -- Block `(bi, bj)` avoids `B`
  let bFree : MSO2Formula (a + 1) :=
    conj ((List.range (2 * q + 4)).flatMap fun i =>
      (List.range (2 * q + 4)).map fun j =>
        vDisjointAt vScr (vsPartBase + (r0 + i) * N + (c0 + j)) vsB)
  let pats := allValidSnapPatterns M_snap (a + mA) η
  let maxS := q / lam + 1 - μ
  let stampDisj : MSO2Formula (a + 1) :=
    disj ((List.range maxS).map fun idx =>
      let s := idx + 1
      let t0 := lam * s - 1
      let upCell := wsCellVs vsPartBase q bi bj (q - 1 - t0) (q - 1 - t0)
      .and (.vMem 0 upCell)
        (conj ((List.range (μ - 1)).map fun j =>
          let ℓ₁ := lam * (s + j) - 1
          let ℓ₂ := lam * (s + j + 1) - 1
          conj (pats.map fun pat =>
            iffForm
              (snapRealizableForm a q bi bj vApBase vSnapBase vScr vsComp vsZ vsD
                vsPartBase vsSnapPBase vsScr esSnapBase ℓ₁ pat)
              (snapRealizableForm a q bi bj vApBase vSnapBase vScr vsComp vsZ vsD
                vsPartBase vsSnapPBase vsScr esSnapBase ℓ₂ pat)))))
  .and bFree stampDisj

/-- **Branch 2 of the apex-or-folio step's dynamic query (`irrelevantSiteFormula p a d`):**
holds at free vertex `0` (`z`) iff `z ∉ X ∪ {y}` and `Q` contains an apex set `A_wall` of size
`≤ C(p^2 + 1, 2)`, a flat compass wall `W` of height `3 * (8 * (q + 2)) + 16` avoiding
`X ∪ {y} ∪ A_wall ∪ N(y)`, a `PublicGridData` `(Z, Marks, D, B, Part, (bi, bj))` on `W`, and a
`μ`-redundancy stamp `s` whose upper-left corner cell of `Frame[λ * s - 1]` contains `z`. -/
def irrelevantSiteFormulaOf (a kApex q lam η μ M_snap : ℕ) : MSO2Formula (a + 1) :=
  let N := 8 * (q + 2)
  let h := 3 * N + 16
  let wallCoords := folioApexWallCoords h
  let wallEdges := folioApexWallEdges h
  let perimIdxs := folioApexWallPerimEdgeIdxs h
  let nv := wallCoords.length
  let ne := wallEdges.length
  let maxSnapEdges := M_snap + η
  -- Non-overlapping variable bases (vertex 0 is the single free variable!)
  let vApBase := 1
  let vWallBase := vApBase + kApex
  let vSnapBase := vWallBase + nv
  let vScr := vSnapBase + M_snap + η
  let vsA := 0
  let vsPer := 1
  let vsCompInt := 2
  let vsComp := 3
  let vsZ := 4
  let vsMarks := 5
  let vsD := 6
  let vsB := 7
  let vsWallPBase := 8
  let vsPartBase := vsWallPBase + ne
  let vsSnapPBase := vsPartBase + N * N
  let vsScr := vsSnapPBase + maxSnapEdges
  let esWallBase := 0
  let esSnapBase := ne
  let vt0 := vScr
  let vt1 := vScr + 1
  let vt2 := vScr + 2
  let vt3 := vScr + 3
  let vt4 := vScr + 4
  let vt5 := vScr + 5
  let vst0 := vsScr
  let vst1 := vsScr + 1
  let vst2 := vsScr + 2
  let vst3 := vsScr + 3
  let vst4 := vsScr + 4
  let c0 := vWallBase + folioApexWallCornerIdx h ⟨0, by decide⟩
  let c1 := vWallBase + folioApexWallCornerIdx h ⟨1, by decide⟩
  let c2 := vWallBase + folioApexWallCornerIdx h ⟨2, by decide⟩
  let c3 := vWallBase + folioApexWallCornerIdx h ⟨3, by decide⟩
  let vInner := vWallBase + folioApexWallInnerIdx h
  -- Wall constraints (independent of `mA` once `vsA` is bound)
  let wallVertsDistinct : MSO2Formula (a + 1) :=
    conj ((List.range nv).flatMap fun i =>
      (List.range (nv - (i + 1))).map fun d' =>
        .neg (.vEq (vWallBase + i) (vWallBase + (i + 1 + d'))))
  let wallVertsClean : MSO2Formula (a + 1) :=
    conj ((List.range nv).map fun i =>
      .and (vAvoidsColors (a + 1) le_rfl (vWallBase + i)) (.neg (.vMem (vWallBase + i) vsA)))
  let wallPaths : MSO2Formula (a + 1) :=
    conj ((List.range ne).map fun k =>
      let e := wallEdges.getD k (0, 0)
      let pk := vsWallPBase + k
      let ek := esWallBase + k
      let vu := vWallBase + e.1
      let vv := vWallBase + e.2
      .and (simplePathForm vt0 vt1 vst0 pk ek vu vv)
        (.and (vsAvoidsColors vt0 (a + 1) le_rfl pk)
          (.and (vDisjointAt vt0 pk vsA)
            (conj ((List.range nv).filterMap fun w =>
              if w ≠ e.1 && w ≠ e.2 then some (.neg (.vMem (vWallBase + w) pk)) else none)))))
  let wallPathsDisj : MSO2Formula (a + 1) :=
    conj ((List.range ne).flatMap fun k₁ =>
      let e₁ := wallEdges.getD k₁ (0, 0)
      (List.range (ne - (k₁ + 1))).map fun d' =>
        let k₂ := k₁ + 1 + d'
        let e₂ := wallEdges.getD k₂ (0, 0)
        .neg (.existsV vt0
          (.and (.vMem vt0 (vsWallPBase + k₁))
            (.and (.vMem vt0 (vsWallPBase + k₂))
              (.and (.neg (.vEq vt0 (vWallBase + e₁.1)))
                (.and (.neg (.vEq vt0 (vWallBase + e₁.2)))
                  (.and (.neg (.vEq vt0 (vWallBase + e₂.1)))
                    (.neg (.vEq vt0 (vWallBase + e₂.2))))))))))
  -- `vsPer` = union of perimeter edge paths
  let perDef : MSO2Formula (a + 1) :=
    allV vt0 (iffForm (.vMem vt0 vsPer)
      (disj (perimIdxs.map fun k => .vMem vt0 (vsWallPBase + k))))
  -- `vsCompInt` = component of `vInner` in `G_clean - vsPer`
  let compIntDef : MSO2Formula (a + 1) :=
    .and (vsAvoidsColors vt0 (a + 1) le_rfl vsCompInt)
      (.and (vDisjointAt vt0 vsCompInt vsA)
        (.and (vDisjointAt vt0 vsCompInt vsPer)
          (.and (.vMem vInner vsCompInt)
            (.and (vConnectedAt vt0 vt1 vst0 vsCompInt)
              (.neg (.existsV vt0 (.existsV vt1
                (.and (.vMem vt0 vsCompInt)
                  (.and (vAvoidsColors (a + 1) le_rfl vt1)
                    (.and (.neg (.vMem vt1 vsA))
                      (.and (.neg (.vMem vt1 vsPer))
                        (.and (.neg (.vMem vt1 vsCompInt)) (adj vt0 vt1)))))))))))))
  -- `vsComp = vsPer ∪ vsCompInt`, avoids `N(y)`, no cross over `(c0, c1, c2, c3)`
  let compDef : MSO2Formula (a + 1) :=
    .and (allV vt0 (iffForm (.vMem vt0 vsComp) (orForm (.vMem vt0 vsPer) (.vMem vt0 vsCompInt))))
      (.and
        (.neg (.existsV vt0 (.existsV vt1
          (.and (.vMem vt0 vsComp) (.and (.col ⟨a, Nat.lt_succ_self a⟩ vt1) (adj vt0 vt1))))))
        (noCrossForm vt0 vt1 vst0 vst1 vst2 vsComp c0 c1 c2 c3))
  -- Public grid `(vsZ, vsMarks, vsD, vsB, vsPart_{r,c})`
  let linkedZ : MSO2Formula (a + 1) :=
    linkedBag4Form vt0 vt1 vt2 vt3 vt4 vt5 vst0 vst1 vst2 vst3 vst4 vsComp vsZ c0 c1 c2 c3
  let marksDef : MSO2Formula (a + 1) :=
    .and
      (allV vt0 (iffForm (.vMem vt0 vsMarks)
        (.and (.vMem vt0 vsZ)
          (orForm (.vMem vt0 vsPer)
            (.existsVS vst0
              (.and (vSubsetAt vt1 vst0 vsComp)
                (.and (vDisjointAt vt1 vst0 vsZ)
                  (.and (vConnectedAt vt1 vt2 vst1 vst0)
                    (.and (.existsV vt1 (.and (.vMem vt1 vst0) (.vMem vt1 vsPer)))
                      (vAdjSetAt vt1 vt0 vst0))))))))))
      (torsoConnForm vt0 vt1 vt2 vt3 vst0 vst1 vst2 vsComp vsZ vsMarks)
  let dDef : MSO2Formula (a + 1) :=
    .and (vSubsetAt vt0 vsD vsZ)
      (.and (vDisjointAt vt0 vsD vsMarks)
        (.and (torsoConnForm vt0 vt1 vt2 vt3 vst0 vst1 vst2 vsComp vsZ vsD)
          (allV vt0 (allV vt1
            (impForm (.and (.vMem vt0 vsD) (torsoAdjForm vt2 vt3 vst0 vst1 vsComp vsZ vt0 vt1))
              (orForm (.vMem vt1 vsD) (.vMem vt1 vsMarks)))))))
  let bDef : MSO2Formula (a + 1) :=
    .and
      (allV vt0 (iffForm (.vMem vt0 vsB)
        (.and (.vMem vt0 vsD)
          (.existsV vt1 (.and (.vMem vt1 vsMarks) (torsoAdjForm vt2 vt3 vst0 vst1 vsComp vsZ vt0 vt1))))))
      (.and (vNonemptyAt vt0 vsB)
        -- `Z \ D` is connected in the public torso `S`
        (.existsVS vst3
          (.and (allV vt0 (iffForm (.vMem vt0 vst3) (.and (.vMem vt0 vsZ) (.neg (.vMem vt0 vsD)))))
            (torsoConnForm vt0 vt1 vt2 vt3 vst0 vst1 vst2 vsComp vsZ vst3))))
  let partCells : MSO2Formula (a + 1) :=
    .and
      (conj ((List.range (N * N)).map fun idx =>
        .and (vSubsetAt vt0 (vsPartBase + idx) vsD)
          (torsoConnForm vt0 vt1 vt2 vt3 vst0 vst1 vst2 vsComp vsZ (vsPartBase + idx))))
      (.and
        (conj ((List.range (N * N)).flatMap fun i =>
          (List.range (N * N - (i + 1))).map fun d' =>
            vDisjointAt vt0 (vsPartBase + i) (vsPartBase + (i + 1 + d'))))
        (.and
          (allV vt0 (impForm (.vMem vt0 vsD)
            (disj ((List.range (N * N)).map fun idx => .vMem vt0 (vsPartBase + idx)))))
          (.and
            -- Horizontal torso joins
            (conj ((List.range N).flatMap fun r =>
              (List.range (N - 1)).map fun c =>
                torsoJoinForm vt0 vt1 vt2 vt3 vst0 vst1 vsComp vsZ
                  (vsPartBase + r * N + c) (vsPartBase + r * N + (c + 1))))
            -- Vertical torso joins
            (conj ((List.range (N - 1)).flatMap fun r =>
              (List.range N).map fun c =>
                torsoJoinForm vt0 vt1 vt2 vt3 vst0 vst1 vsComp vsZ
                  (vsPartBase + r * N + c) (vsPartBase + (r + 1) * N + c))))))
  -- Branch per apex count `mA ∈ {0, …, kApex}`
  let perApexCount (mA : ℕ) : MSO2Formula (a + 1) :=
    let apDistinct : MSO2Formula (a + 1) :=
      conj ((List.range mA).flatMap fun i =>
        (List.range (mA - (i + 1))).map fun d' =>
          .neg (.vEq (vApBase + i) (vApBase + (i + 1 + d'))))
    let apClean : MSO2Formula (a + 1) :=
      conj ((List.range mA).map fun i => vAvoidsColors (a + 1) le_rfl (vApBase + i))
    let vsADef : MSO2Formula (a + 1) :=
      allV vt0 (iffForm (.vMem vt0 vsA)
        (disj ((List.range mA).map fun i => .vEq vt0 (vApBase + i))))
    let blockDisj : MSO2Formula (a + 1) :=
      disj ((List.finRange 3).flatMap fun bi =>
        (List.finRange 3).map fun bj =>
          blockStampBody a mA q lam η μ M_snap bi bj vApBase vSnapBase vScr
            vsComp vsZ vsD vsB vsPartBase vsSnapPBase vsScr esSnapBase)
    exVRange vApBase mA
      (.existsVS vsA
        (.and apDistinct
          (.and apClean
            (.and vsADef
              (exVRange vWallBase nv
                (.existsVS vsPer (.existsVS vsCompInt (.existsVS vsComp
                  (.existsVS vsZ (.existsVS vsMarks (.existsVS vsD (.existsVS vsB
                    (exVSRange vsWallPBase ne
                      (exESRange esWallBase ne
                        (exVSRange vsPartBase (N * N)
                          (.and wallVertsDistinct
                            (.and wallVertsClean
                              (.and wallPaths
                                (.and wallPathsDisj
                                  (.and perDef
                                    (.and compIntDef
                                      (.and compDef
                                        (.and linkedZ
                                          (.and marksDef
                                            (.and dDef
                                              (.and bDef
                                                (.and partCells blockDisj)))))))))))))))))))))))))))
  .and (vAvoidsColors (a + 1) le_rfl 0)
    (disj ((List.range (kApex + 1)).map perApexCount))

/-- **Branch 2 of the apex-or-folio step's dynamic query (`irrelevantSiteFormula p a d`):**
instantiates `irrelevantSiteFormulaOf` at the apex-or-folio step's computable parameter tower. -/
def irrelevantSiteFormula (p a d : ℕ) : MSO2Formula (a + 1) :=
  let δ_star := folioApexDeltaStar a d
  let t := folioApexT p a
  irrelevantSiteFormulaOf a ((p * p + 1).choose 2) (folioApexQ p a d)
    (FlpszInstance.flpszLambda GraphMinor.GM22.hBound δ_star t)
    (FlpszInstance.flpszEta GraphMinor.GM22.hBound δ_star t)
    (FlpszInstance.flpszMu δ_star t)
    (3 * (δ_star + t))

/-- **Complete dynamic one-free-vertex MSO₂ formula for the apex-or-folio step of Lemma 14.1
(`folioApexFormula p a d`):** disjunction of Branch 1 (`apexGridDynFormula p a`, hit at marker `y`)
and Branch 2 (`irrelevantSiteFormula p a d`, hit at an exposed vertex `z ∈ U \ X` that can be
deleted from the original graph). -/
def folioApexFormula (p a d : ℕ) : MSO2Formula (a + 1) :=
  orForm (apexGridDynFormula p a) (irrelevantSiteFormula p a d)

end FolioApexMso

end

/-! ## Section 5: Free-variable certification (`folioApexFormula_isOneFreeVertex`) -/

namespace FolioApexMso

/-- Predicate that a formula's free variables lie within `(V, E, VS, ES)`. -/
def FreeWithin {numColors : ℕ} (φ : MSO2Formula numColors)
    (V E VS ES : Finset ℕ) : Prop :=
  let f := φ.freeVars
  f.1 ⊆ V ∧ f.2.1 ⊆ E ∧ f.2.2.1 ⊆ VS ∧ f.2.2.2 ⊆ ES

private lemma freeWithin_mono {numColors : ℕ} {φ : MSO2Formula numColors}
    {V V' E E' VS VS' ES ES' : Finset ℕ}
    (h : FreeWithin φ V E VS ES) (hV : V ⊆ V') (hE : E ⊆ E') (hVS : VS ⊆ VS') (hES : ES ⊆ ES') :
    FreeWithin φ V' E' VS' ES' :=
  ⟨h.1.trans hV, h.2.1.trans hE, h.2.2.1.trans hVS, h.2.2.2.trans hES⟩

private lemma freeWithin_bot {numColors : ℕ} {V E VS ES : Finset ℕ} :
    FreeWithin (.bot : MSO2Formula numColors) V E VS ES := by
  simp [FreeWithin, MSO2Formula.freeVars]

private lemma freeWithin_neg {numColors : ℕ} {φ : MSO2Formula numColors} {V E VS ES : Finset ℕ}
    (h : FreeWithin φ V E VS ES) : FreeWithin (.neg φ) V E VS ES := h

private lemma freeWithin_and {numColors : ℕ} {φ ψ : MSO2Formula numColors} {V E VS ES : Finset ℕ}
    (h1 : FreeWithin φ V E VS ES) (h2 : FreeWithin ψ V E VS ES) :
    FreeWithin (.and φ ψ) V E VS ES :=
  ⟨Finset.union_subset h1.1 h2.1, Finset.union_subset h1.2.1 h2.2.1,
   Finset.union_subset h1.2.2.1 h2.2.2.1, Finset.union_subset h1.2.2.2 h2.2.2.2⟩

private lemma freeWithin_orForm {numColors : ℕ} {φ ψ : MSO2Formula numColors} {V E VS ES : Finset ℕ}
    (h1 : FreeWithin φ V E VS ES) (h2 : FreeWithin ψ V E VS ES) :
    FreeWithin (orForm φ ψ) V E VS ES :=
  freeWithin_neg (freeWithin_and (freeWithin_neg h1) (freeWithin_neg h2))

private lemma freeWithin_impForm {numColors : ℕ} {φ ψ : MSO2Formula numColors} {V E VS ES : Finset ℕ}
    (h1 : FreeWithin φ V E VS ES) (h2 : FreeWithin ψ V E VS ES) :
    FreeWithin (impForm φ ψ) V E VS ES :=
  freeWithin_neg (freeWithin_and h1 (freeWithin_neg h2))

private lemma freeWithin_iffForm {numColors : ℕ} {φ ψ : MSO2Formula numColors} {V E VS ES : Finset ℕ}
    (h1 : FreeWithin φ V E VS ES) (h2 : FreeWithin ψ V E VS ES) :
    FreeWithin (iffForm φ ψ) V E VS ES :=
  freeWithin_and (freeWithin_impForm h1 h2) (freeWithin_impForm h2 h1)

private lemma freeWithin_conj {numColors : ℕ} {fs : List (MSO2Formula numColors)} {V E VS ES : Finset ℕ}
    (h : ∀ φ ∈ fs, FreeWithin φ V E VS ES) : FreeWithin (conj fs) V E VS ES := by
  induction fs with
  | nil => exact freeWithin_neg freeWithin_bot
  | cons φ tl ih =>
    exact freeWithin_and (h φ List.mem_cons_self) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

private lemma freeWithin_disj {numColors : ℕ} {fs : List (MSO2Formula numColors)} {V E VS ES : Finset ℕ}
    (h : ∀ φ ∈ fs, FreeWithin φ V E VS ES) : FreeWithin (disj fs) V E VS ES := by
  induction fs with
  | nil => exact freeWithin_bot
  | cons φ tl ih =>
    exact freeWithin_orForm (h φ List.mem_cons_self) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

private lemma freeWithin_existsV {numColors : ℕ} {v : ℕ} {φ : MSO2Formula numColors} {V E VS ES : Finset ℕ}
    (h : FreeWithin φ (insert v V) E VS ES) : FreeWithin (.existsV v φ) V E VS ES := by
  refine ⟨fun x hx => ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  obtain ⟨hne, hx1⟩ := Finset.mem_erase.mp hx
  exact (Finset.mem_insert.mp (h.1 hx1)).resolve_left hne

private lemma freeWithin_allV {numColors : ℕ} {v : ℕ} {φ : MSO2Formula numColors} {V E VS ES : Finset ℕ}
    (h : FreeWithin φ (insert v V) E VS ES) : FreeWithin (allV v φ) V E VS ES :=
  freeWithin_neg (freeWithin_existsV (freeWithin_neg h))

private lemma freeWithin_existsE {numColors : ℕ} {e : ℕ} {φ : MSO2Formula numColors} {V E VS ES : Finset ℕ}
    (h : FreeWithin φ V (insert e E) VS ES) : FreeWithin (.existsE e φ) V E VS ES := by
  refine ⟨h.1, fun x hx => ?_, h.2.2.1, h.2.2.2⟩
  obtain ⟨hne, hx1⟩ := Finset.mem_erase.mp hx
  exact (Finset.mem_insert.mp (h.2.1 hx1)).resolve_left hne

private lemma freeWithin_existsVS {numColors : ℕ} {X : ℕ} {φ : MSO2Formula numColors} {V E VS ES : Finset ℕ}
    (h : FreeWithin φ V E (insert X VS) ES) : FreeWithin (.existsVS X φ) V E VS ES := by
  refine ⟨h.1, h.2.1, fun x hx => ?_, h.2.2.2⟩
  obtain ⟨hne, hx1⟩ := Finset.mem_erase.mp hx
  exact (Finset.mem_insert.mp (h.2.2.1 hx1)).resolve_left hne

private lemma freeWithin_existsES {numColors : ℕ} {Y : ℕ} {φ : MSO2Formula numColors} {V E VS ES : Finset ℕ}
    (h : FreeWithin φ V E VS (insert Y ES)) : FreeWithin (.existsES Y φ) V E VS ES := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_⟩
  obtain ⟨hne, hx1⟩ := Finset.mem_erase.mp hx
  exact (Finset.mem_insert.mp (h.2.2.2 hx1)).resolve_left hne

private lemma freeWithin_exVRange {numColors : ℕ} {base k : ℕ} {φ : MSO2Formula numColors}
    {V E VS ES : Finset ℕ}
    (h : FreeWithin φ (V ∪ (Finset.range k).image (base + ·)) E VS ES) :
    FreeWithin (exVRange base k φ) V E VS ES := by
  induction k generalizing base V with
  | zero => simpa [exVRange] using h
  | succ k ih =>
    apply freeWithin_existsV
    apply ih
    refine freeWithin_mono h ?_ Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert] at hx ⊢
    rcases hx with hV | ⟨i, hi, rfl⟩
    · exact Or.inl (Or.inr hV)
    · cases i with
      | zero => exact Or.inl (Or.inl (by wr_omega))
      | succ j => exact Or.inr ⟨j, by wr_omega, by wr_omega⟩

private lemma freeWithin_exVSRange {numColors : ℕ} {base k : ℕ} {φ : MSO2Formula numColors}
    {V E VS ES : Finset ℕ}
    (h : FreeWithin φ V E (VS ∪ (Finset.range k).image (base + ·)) ES) :
    FreeWithin (exVSRange base k φ) V E VS ES := by
  induction k generalizing base VS with
  | zero => simpa [exVSRange] using h
  | succ k ih =>
    apply freeWithin_existsVS
    apply ih
    refine freeWithin_mono h Finset.Subset.rfl Finset.Subset.rfl ?_ Finset.Subset.rfl
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert] at hx ⊢
    rcases hx with hVS | ⟨i, hi, rfl⟩
    · exact Or.inl (Or.inr hVS)
    · cases i with
      | zero => exact Or.inl (Or.inl (by wr_omega))
      | succ j => exact Or.inr ⟨j, by wr_omega, by wr_omega⟩

private lemma freeWithin_exESRange {numColors : ℕ} {base k : ℕ} {φ : MSO2Formula numColors}
    {V E VS ES : Finset ℕ}
    (h : FreeWithin φ V E VS (ES ∪ (Finset.range k).image (base + ·))) :
    FreeWithin (exESRange base k φ) V E VS ES := by
  induction k generalizing base ES with
  | zero => simpa [exESRange] using h
  | succ k ih =>
    apply freeWithin_existsES
    apply ih
    refine freeWithin_mono h Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl ?_
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert] at hx ⊢
    rcases hx with hES | ⟨i, hi, rfl⟩
    · exact Or.inl (Or.inr hES)
    · cases i with
      | zero => exact Or.inl (Or.inl (by wr_omega))
      | succ j => exact Or.inr ⟨j, by wr_omega, by wr_omega⟩

private lemma freeWithin_vEq {numColors : ℕ} {x y : ℕ} {V E VS ES : Finset ℕ}
    (hx : x ∈ V) (hy : y ∈ V) : FreeWithin (.vEq x y : MSO2Formula numColors) V E VS ES := by
  refine ⟨fun z hz => ?_, Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _⟩
  simp only [MSO2Formula.freeVars, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

private lemma freeWithin_vMem {numColors : ℕ} {x X : ℕ} {V E VS ES : Finset ℕ}
    (hx : x ∈ V) (hX : X ∈ VS) : FreeWithin (.vMem x X : MSO2Formula numColors) V E VS ES := by
  refine ⟨by simp [MSO2Formula.freeVars, hx], Finset.empty_subset _,
    by simp [MSO2Formula.freeVars, hX], Finset.empty_subset _⟩

private lemma freeWithin_col {numColors : ℕ} {c : Fin numColors} {x : ℕ} {V E VS ES : Finset ℕ}
    (hx : x ∈ V) : FreeWithin (.col c x : MSO2Formula numColors) V E VS ES := by
  refine ⟨by simp [MSO2Formula.freeVars, hx], Finset.empty_subset _,
    Finset.empty_subset _, Finset.empty_subset _⟩

private lemma freeWithin_inc {numColors : ℕ} {x e : ℕ} {V E VS ES : Finset ℕ}
    (hx : x ∈ V) (he : e ∈ E) : FreeWithin (.inc x e : MSO2Formula numColors) V E VS ES := by
  refine ⟨by simp [MSO2Formula.freeVars, hx], by simp [MSO2Formula.freeVars, he],
    Finset.empty_subset _, Finset.empty_subset _⟩

private lemma freeWithin_eMem {numColors : ℕ} {e Y : ℕ} {V E VS ES : Finset ℕ}
    (he : e ∈ E) (hY : Y ∈ ES) : FreeWithin (.eMem e Y : MSO2Formula numColors) V E VS ES := by
  refine ⟨Finset.empty_subset _, by simp [MSO2Formula.freeVars, he],
    Finset.empty_subset _, by simp [MSO2Formula.freeVars, hY]⟩

private lemma freeWithin_eEq {numColors : ℕ} {e₁ e₂ : ℕ} {V E VS ES : Finset ℕ}
    (h1 : e₁ ∈ E) (h2 : e₂ ∈ E) : FreeWithin (.eEq e₁ e₂ : MSO2Formula numColors) V E VS ES := by
  refine ⟨Finset.empty_subset _, fun z hz => ?_, Finset.empty_subset _, Finset.empty_subset _⟩
  simp only [MSO2Formula.freeVars, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

private lemma freeWithin_adj {numColors : ℕ} {x y : ℕ} {V E VS ES : Finset ℕ}
    (hx : x ∈ V) (hy : y ∈ V) : FreeWithin (adj x y : MSO2Formula numColors) V E VS ES :=
  freeWithin_and (freeWithin_neg (freeWithin_vEq hx hy))
    (freeWithin_existsE (freeWithin_and (freeWithin_inc hx (Finset.mem_insert_self _ _))
      (freeWithin_inc hy (Finset.mem_insert_self _ _))))

private lemma freeWithin_vAvoidsColors {numColors : ℕ} {k : ℕ} {hk : k ≤ numColors} {v : ℕ}
    {V E VS ES : Finset ℕ} (hv : v ∈ V) :
    FreeWithin (vAvoidsColors k hk v : MSO2Formula numColors) V E VS ES :=
  freeWithin_conj fun _ hφ => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hφ
    exact freeWithin_neg (freeWithin_col hv)

private lemma freeWithin_vsAvoidsColors {numColors : ℕ} {vt k : ℕ} {hk : k ≤ numColors} {X : ℕ}
    {V E VS ES : Finset ℕ} (hX : X ∈ VS) :
    FreeWithin (vsAvoidsColors vt k hk X : MSO2Formula numColors) V E VS ES :=
  freeWithin_allV (freeWithin_impForm (freeWithin_vMem (Finset.mem_insert_self _ _) hX)
    (freeWithin_vAvoidsColors (Finset.mem_insert_self _ _)))

private lemma freeWithin_vNonemptyAt {numColors : ℕ} {vt X : ℕ} {V E VS ES : Finset ℕ}
    (hX : X ∈ VS) : FreeWithin (vNonemptyAt vt X : MSO2Formula numColors) V E VS ES :=
  freeWithin_existsV (freeWithin_vMem (Finset.mem_insert_self _ _) hX)

private lemma freeWithin_vSubsetAt {numColors : ℕ} {vt X Y : ℕ} {V E VS ES : Finset ℕ}
    (hX : X ∈ VS) (hY : Y ∈ VS) : FreeWithin (vSubsetAt vt X Y : MSO2Formula numColors) V E VS ES :=
  freeWithin_allV (freeWithin_impForm (freeWithin_vMem (Finset.mem_insert_self _ _) hX)
    (freeWithin_vMem (Finset.mem_insert_self _ _) hY))

private lemma freeWithin_vDisjointAt {numColors : ℕ} {vt X Y : ℕ} {V E VS ES : Finset ℕ}
    (hX : X ∈ VS) (hY : Y ∈ VS) : FreeWithin (vDisjointAt vt X Y : MSO2Formula numColors) V E VS ES :=
  freeWithin_neg (freeWithin_existsV (freeWithin_and
    (freeWithin_vMem (Finset.mem_insert_self _ _) hX)
    (freeWithin_vMem (Finset.mem_insert_self _ _) hY)))

private lemma freeWithin_vAdjSetAt {numColors : ℕ} {vt u S : ℕ} {V E VS ES : Finset ℕ}
    (hu : u ∈ V) (hS : S ∈ VS) : FreeWithin (vAdjSetAt vt u S : MSO2Formula numColors) V E VS ES :=
  freeWithin_existsV (freeWithin_and (freeWithin_vMem (Finset.mem_insert_self _ _) hS)
    (freeWithin_adj (Finset.mem_insert_of_mem hu) (Finset.mem_insert_self _ _)))

private lemma freeWithin_vConnectedAt {numColors : ℕ} {vt₁ vt₂ vst X : ℕ} {V E VS ES : Finset ℕ}
    (hX : X ∈ VS) : FreeWithin (vConnectedAt vt₁ vt₂ vst X : MSO2Formula numColors) V E VS ES := by
  refine freeWithin_and (freeWithin_vNonemptyAt hX) (freeWithin_neg (freeWithin_existsVS ?_))
  have hS : vst ∈ insert vst VS := Finset.mem_insert_self _ _
  have hX' : X ∈ insert vst VS := Finset.mem_insert_of_mem hX
  refine freeWithin_and (freeWithin_vSubsetAt hS hX')
    (freeWithin_and (freeWithin_vNonemptyAt hS)
      (freeWithin_and (freeWithin_existsV (freeWithin_and
        (freeWithin_vMem (Finset.mem_insert_self _ _) hX')
        (freeWithin_neg (freeWithin_vMem (Finset.mem_insert_self _ _) hS))))
        (freeWithin_neg (freeWithin_existsV (freeWithin_existsV ?_)))))
  have h1 : vt₁ ∈ insert vt₂ (insert vt₁ V) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h2 : vt₂ ∈ insert vt₂ (insert vt₁ V) := Finset.mem_insert_self _ _
  exact freeWithin_and (freeWithin_vMem h1 hS)
    (freeWithin_and (freeWithin_vMem h2 hX')
      (freeWithin_and (freeWithin_neg (freeWithin_vMem h2 hS)) (freeWithin_adj h1 h2)))

private lemma freeWithin_eJoinsIn {numColors : ℕ} {E_set u v : ℕ} {V E VS ES : Finset ℕ}
    (hE : E_set ∈ ES) (hu : u ∈ V) (hv : v ∈ V) :
    FreeWithin (eJoinsIn E_set u v : MSO2Formula numColors) V E VS ES :=
  freeWithin_and (freeWithin_neg (freeWithin_vEq hu hv))
    (freeWithin_existsE (freeWithin_and (freeWithin_eMem (Finset.mem_insert_self _ _) hE)
      (freeWithin_and (freeWithin_inc hu (Finset.mem_insert_self _ _))
        (freeWithin_inc hv (Finset.mem_insert_self _ _)))))

private lemma freeWithin_eConnectedAt {numColors : ℕ} {vt₁ vt₂ vst P E_set : ℕ} {V E VS ES : Finset ℕ}
    (hP : P ∈ VS) (hE : E_set ∈ ES) :
    FreeWithin (eConnectedAt vt₁ vt₂ vst P E_set : MSO2Formula numColors) V E VS ES := by
  refine freeWithin_and ?_ (freeWithin_and (freeWithin_vNonemptyAt hP) (freeWithin_neg (freeWithin_existsVS ?_)))
  · exact freeWithin_neg (freeWithin_existsE (freeWithin_and
      (freeWithin_eMem (Finset.mem_insert_self _ _) hE)
      (freeWithin_existsV (freeWithin_and
        (freeWithin_inc (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _))
        (freeWithin_neg (freeWithin_vMem (Finset.mem_insert_self _ _) hP))))))
  · have hS : vst ∈ insert vst VS := Finset.mem_insert_self _ _
    have hP' : P ∈ insert vst VS := Finset.mem_insert_of_mem hP
    refine freeWithin_and (freeWithin_vSubsetAt hS hP')
      (freeWithin_and (freeWithin_vNonemptyAt hS)
        (freeWithin_and (freeWithin_existsV (freeWithin_and
          (freeWithin_vMem (Finset.mem_insert_self _ _) hP')
          (freeWithin_neg (freeWithin_vMem (Finset.mem_insert_self _ _) hS))))
          (freeWithin_neg (freeWithin_existsV (freeWithin_existsV ?_)))))
    have h1 : vt₁ ∈ insert vt₂ (insert vt₁ V) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h2 : vt₂ ∈ insert vt₂ (insert vt₁ V) := Finset.mem_insert_self _ _
    exact freeWithin_and (freeWithin_vMem h1 hS)
      (freeWithin_and (freeWithin_vMem h2 hP')
        (freeWithin_and (freeWithin_neg (freeWithin_vMem h2 hS)) (freeWithin_eJoinsIn hE h1 h2)))

private lemma freeWithin_vDeg1InE {numColors : ℕ} {E_set v : ℕ} {V E VS ES : Finset ℕ}
    (hE : E_set ∈ ES) (hv : v ∈ V) :
    FreeWithin (vDeg1InE E_set v : MSO2Formula numColors) V E VS ES := by
  refine freeWithin_existsE (freeWithin_and (freeWithin_eMem (Finset.mem_insert_self _ _) hE)
    (freeWithin_and (freeWithin_inc hv (Finset.mem_insert_self _ _))
      (freeWithin_neg (freeWithin_existsE ?_))))
  have he0 : 0 ∈ insert 1 (insert 0 E) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have he1 : 1 ∈ insert 1 (insert 0 E) := Finset.mem_insert_self _ _
  exact freeWithin_and (freeWithin_eMem he1 hE)
    (freeWithin_and (freeWithin_inc hv he1) (freeWithin_neg (freeWithin_eEq he0 he1)))

private lemma freeWithin_vDeg2InE {numColors : ℕ} {E_set v : ℕ} {V E VS ES : Finset ℕ}
    (hE : E_set ∈ ES) (hv : v ∈ V) :
    FreeWithin (vDeg2InE E_set v : MSO2Formula numColors) V E VS ES := by
  refine freeWithin_existsE (freeWithin_existsE ?_)
  have he0 : 0 ∈ insert 1 (insert 0 E) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have he1 : 1 ∈ insert 1 (insert 0 E) := Finset.mem_insert_self _ _
  refine freeWithin_and (freeWithin_eMem he0 hE)
    (freeWithin_and (freeWithin_eMem he1 hE)
      (freeWithin_and (freeWithin_inc hv he0)
        (freeWithin_and (freeWithin_inc hv he1)
          (freeWithin_and (freeWithin_neg (freeWithin_eEq he0 he1))
            (freeWithin_neg (freeWithin_existsE ?_))))))
  have he0' : 0 ∈ insert 2 (insert 1 (insert 0 E)) := Finset.mem_insert_of_mem he0
  have he1' : 1 ∈ insert 2 (insert 1 (insert 0 E)) := Finset.mem_insert_of_mem he1
  have he2' : 2 ∈ insert 2 (insert 1 (insert 0 E)) := Finset.mem_insert_self _ _
  exact freeWithin_and (freeWithin_eMem he2' hE)
    (freeWithin_and (freeWithin_inc hv he2')
      (freeWithin_and (freeWithin_neg (freeWithin_eEq he2' he0'))
        (freeWithin_neg (freeWithin_eEq he2' he1'))))

private lemma freeWithin_simplePathForm {numColors : ℕ} {vt₁ vt₂ vst P E_set u v : ℕ}
    {V E VS ES : Finset ℕ} (hP : P ∈ VS) (hE : E_set ∈ ES) (hu : u ∈ V) (hv : v ∈ V) :
    FreeWithin (simplePathForm vt₁ vt₂ vst P E_set u v : MSO2Formula numColors) V E VS ES :=
  freeWithin_and (freeWithin_neg (freeWithin_vEq hu hv))
    (freeWithin_and (freeWithin_vMem hu hP)
      (freeWithin_and (freeWithin_vMem hv hP)
        (freeWithin_and (freeWithin_eConnectedAt hP hE)
          (freeWithin_and (freeWithin_vDeg1InE hE hu)
            (freeWithin_and (freeWithin_vDeg1InE hE hv)
              (freeWithin_allV (freeWithin_impForm
                (freeWithin_and (freeWithin_vMem (Finset.mem_insert_self _ _) hP)
                  (freeWithin_and (freeWithin_neg (freeWithin_vEq (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hu)))
                    (freeWithin_neg (freeWithin_vEq (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hv)))))
                (freeWithin_vDeg2InE hE (Finset.mem_insert_self _ _)))))))))

private lemma freeWithin_torsoAdjForm {numColors : ℕ} {vt₁ vt₂ vst₁ vst₂ vsComp vsZ u v : ℕ}
    {V E VS ES : Finset ℕ} (hC : vsComp ∈ VS) (hZ : vsZ ∈ VS) (hu : u ∈ V) (hv : v ∈ V) :
    FreeWithin (torsoAdjForm vt₁ vt₂ vst₁ vst₂ vsComp vsZ u v : MSO2Formula numColors) V E VS ES := by
  refine freeWithin_and (freeWithin_neg (freeWithin_vEq hu hv))
    (freeWithin_and (freeWithin_vMem hu hZ)
      (freeWithin_and (freeWithin_vMem hv hZ)
        (freeWithin_orForm (freeWithin_adj hu hv) (freeWithin_existsVS ?_))))
  have hS : vst₁ ∈ insert vst₁ VS := Finset.mem_insert_self _ _
  exact freeWithin_and (freeWithin_vSubsetAt hS (Finset.mem_insert_of_mem hC))
    (freeWithin_and (freeWithin_vDisjointAt hS (Finset.mem_insert_of_mem hZ))
      (freeWithin_and (freeWithin_vConnectedAt hS)
        (freeWithin_and (freeWithin_vAdjSetAt hu hS) (freeWithin_vAdjSetAt hv hS))))

private lemma freeWithin_torsoConnForm {numColors : ℕ} {vt₁ vt₂ vt₃ vt₄ vst₀ vst₁ vst₂ vsComp vsZ X : ℕ}
    {V E VS ES : Finset ℕ} (hC : vsComp ∈ VS) (hZ : vsZ ∈ VS) (hX : X ∈ VS) :
    FreeWithin (torsoConnForm vt₁ vt₂ vt₃ vt₄ vst₀ vst₁ vst₂ vsComp vsZ X : MSO2Formula numColors) V E VS ES := by
  refine freeWithin_and (freeWithin_vNonemptyAt hX) (freeWithin_neg (freeWithin_existsVS ?_))
  have hS : vst₀ ∈ insert vst₀ VS := Finset.mem_insert_self _ _
  have hX' : X ∈ insert vst₀ VS := Finset.mem_insert_of_mem hX
  have hC' : vsComp ∈ insert vst₀ VS := Finset.mem_insert_of_mem hC
  have hZ' : vsZ ∈ insert vst₀ VS := Finset.mem_insert_of_mem hZ
  refine freeWithin_and (freeWithin_vSubsetAt hS hX')
    (freeWithin_and (freeWithin_vNonemptyAt hS)
      (freeWithin_and (freeWithin_existsV (freeWithin_and
        (freeWithin_vMem (Finset.mem_insert_self _ _) hX')
        (freeWithin_neg (freeWithin_vMem (Finset.mem_insert_self _ _) hS))))
        (freeWithin_neg (freeWithin_existsV (freeWithin_existsV ?_)))))
  have h1 : vt₁ ∈ insert vt₂ (insert vt₁ V) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h2 : vt₂ ∈ insert vt₂ (insert vt₁ V) := Finset.mem_insert_self _ _
  exact freeWithin_and (freeWithin_vMem h1 hS)
    (freeWithin_and (freeWithin_vMem h2 hX')
      (freeWithin_and (freeWithin_neg (freeWithin_vMem h2 hS))
        (freeWithin_torsoAdjForm hC' hZ' h1 h2)))

private lemma freeWithin_torsoJoinForm {numColors : ℕ} {vt₁ vt₂ vt₃ vt₄ vst₁ vst₂ vsComp vsZ X Y : ℕ}
    {V E VS ES : Finset ℕ} (hC : vsComp ∈ VS) (hZ : vsZ ∈ VS) (hX : X ∈ VS) (hY : Y ∈ VS) :
    FreeWithin (torsoJoinForm vt₁ vt₂ vt₃ vt₄ vst₁ vst₂ vsComp vsZ X Y : MSO2Formula numColors) V E VS ES := by
  refine freeWithin_existsV (freeWithin_existsV ?_)
  have h1 : vt₁ ∈ insert vt₂ (insert vt₁ V) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h2 : vt₂ ∈ insert vt₂ (insert vt₁ V) := Finset.mem_insert_self _ _
  exact freeWithin_and (freeWithin_vMem h1 hX)
    (freeWithin_and (freeWithin_vMem h2 hY) (freeWithin_torsoAdjForm hC hZ h1 h2))

private lemma freeWithin_noCrossForm {numColors : ℕ} {vt₁ vt₂ vst₀ vst₁ vst₂ vsComp c0 c1 c2 c3 : ℕ}
    {V E VS ES : Finset ℕ} (hC : vsComp ∈ VS) (h0 : c0 ∈ V) (h1 : c1 ∈ V) (h2 : c2 ∈ V) (h3 : c3 ∈ V) :
    FreeWithin (noCrossForm vt₁ vt₂ vst₀ vst₁ vst₂ vsComp c0 c1 c2 c3 : MSO2Formula numColors) V E VS ES := by
  refine freeWithin_neg (freeWithin_existsVS (freeWithin_existsVS ?_))
  have hK1 : vst₀ ∈ insert vst₁ (insert vst₀ VS) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hK2 : vst₁ ∈ insert vst₁ (insert vst₀ VS) := Finset.mem_insert_self _ _
  have hC' : vsComp ∈ insert vst₁ (insert vst₀ VS) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC)
  exact freeWithin_and (freeWithin_vSubsetAt hK1 hC')
    (freeWithin_and (freeWithin_vSubsetAt hK2 hC')
      (freeWithin_and (freeWithin_vDisjointAt hK1 hK2)
        (freeWithin_and (freeWithin_vConnectedAt hK1)
          (freeWithin_and (freeWithin_vConnectedAt hK2)
            (freeWithin_and (freeWithin_vMem h0 hK1)
              (freeWithin_and (freeWithin_vMem h2 hK1)
                (freeWithin_and (freeWithin_vMem h1 hK2) (freeWithin_vMem h3 hK2))))))))

private lemma freeWithin_linkKToCorners {numColors : ℕ}
    {vt₁ vt₂ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp : ℕ} {corners zs : List ℕ}
    {V E VS ES : Finset ℕ}
    (hzs_le : zs.length ≤ 4)
    (hC : vsComp ∈ VS) (hcs : ∀ c ∈ corners, c ∈ V) (hzs : ∀ z ∈ zs, z ∈ V) :
    FreeWithin (linkKToCorners vt₁ vt₂ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp corners zs : MSO2Formula numColors)
      V E VS ES := by
  unfold linkKToCorners
  dsimp only
  wr_set ks := List.take zs.length [vst₀, vst₁, vst₂, vst₃]
  wr_set permDisj := match zs.length with
    | 1 => corners.map fun c => [c]
    | 2 => corners.flatMap fun c1 =>
             (corners.filter (· ≠ c1)).map fun c2 => [c1, c2]
    | 3 => corners.flatMap fun c1 =>
             (corners.filter (· ≠ c1)).flatMap fun c2 =>
               (corners.filter fun c3 => c3 ≠ c1 && c3 ≠ c2).map fun c3 => [c1, c2, c3]
    | 4 => corners.flatMap fun c1 =>
             (corners.filter (· ≠ c1)).flatMap fun c2 =>
               (corners.filter fun c3 => c3 ≠ c1 && c3 ≠ c2).flatMap fun c3 =>
                 (corners.filter fun c4 => c4 ≠ c1 && c4 ≠ c2 && c4 ≠ c3).map fun c4 => [c1, c2, c3, c4]
    | _ => [[]]
  have hwrap : ∀ (L : List ℕ) (φ : MSO2Formula numColors) (S : Finset ℕ),
      FreeWithin φ V E (L.toFinset ∪ S) ES →
      FreeWithin (linkKToCorners.wrapEx L φ) V E S ES := by
    intro L
    induction L with
    | nil => intro φ S h; simpa [linkKToCorners.wrapEx] using h
    | cons x tl ih =>
      intro φ S h
      apply freeWithin_existsVS
      apply ih
      refine freeWithin_mono h Finset.Subset.rfl Finset.Subset.rfl ?_ Finset.Subset.rfl
      intro y hy
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hy ⊢
      tauto
  apply hwrap
  have hks_len : ks.length = zs.length := by dsimp [ks]; simp [Nat.min_eq_left hzs_le]
  have hC' : vsComp ∈ ks.toFinset ∪ VS := Finset.mem_union_right _ hC
  have hks_mem : ∀ i < ks.length, ks.getD i 0 ∈ ks.toFinset ∪ VS := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem hi))
  refine freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ ?_))
  · refine freeWithin_conj fun _ hφ => ?_
    obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hφ
    have hKm : K ∈ ks.toFinset ∪ VS := Finset.mem_union_left _ (List.mem_toFinset.mpr hK)
    exact freeWithin_and (freeWithin_vSubsetAt hKm hC') (freeWithin_vConnectedAt hKm)
  · refine freeWithin_conj fun _ hφ => ?_
    obtain ⟨i, hi, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hφ'
    rw [List.mem_range] at hi hd
    exact freeWithin_vDisjointAt (hks_mem i hi) (hks_mem (i + 1 + d) (by wr_omega))
  · refine freeWithin_conj fun _ hφ => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hφ
    rw [List.mem_range] at hi
    have hzi : zs.getD i 0 ∈ V := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hzs _ (List.getElem_mem _)
    exact freeWithin_vMem hzi (hks_mem i hi)
  · refine freeWithin_disj fun _ hφ => ?_
    obtain ⟨cs, hcs_mem, rfl⟩ := List.mem_map.mp hφ
    refine freeWithin_conj fun _ hψ => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hψ
    rw [List.mem_range] at hi
    have hci : cs.getD i 0 ∈ V := by
      have hsub : cs.length = zs.length ∧ ∀ c ∈ cs, c ∈ corners := by
        dsimp only [permDisj] at hcs_mem
        match hzlen : zs.length with
        | 0 => wr_omega
        | 1 =>
          simp only [hzlen, List.mem_map] at hcs_mem
          obtain ⟨c, hc, rfl⟩ := hcs_mem; exact ⟨rfl, by simpa using hc⟩
        | 2 =>
          simp only [hzlen, List.mem_flatMap, List.mem_map, List.mem_filter] at hcs_mem
          obtain ⟨c1, hc1, c2, ⟨hc2, _⟩, rfl⟩ := hcs_mem
          exact ⟨rfl, fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption⟩
        | 3 =>
          simp only [hzlen, List.mem_flatMap, List.mem_map, List.mem_filter] at hcs_mem
          obtain ⟨c1, hc1, c2, ⟨hc2, _⟩, c3, ⟨hc3, _⟩, rfl⟩ := hcs_mem
          exact ⟨rfl, fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption⟩
        | 4 =>
          simp only [hzlen, List.mem_flatMap, List.mem_map, List.mem_filter] at hcs_mem
          obtain ⟨c1, hc1, c2, ⟨hc2, _⟩, c3, ⟨hc3, _⟩, c4, ⟨hc4, _⟩, rfl⟩ := hcs_mem
          exact ⟨rfl, fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
        | n + 5 => wr_omega
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact hcs _ (hsub.2 _ (List.getElem_mem _))
    exact freeWithin_vMem hci (hks_mem i hi)

private lemma freeWithin_linkedBag4Form {numColors : ℕ}
    {vt₀ vt₁ vt₂ vt₃ vt₄ vt₅ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp vsZ c0 c1 c2 c3 : ℕ}
    {V E VS ES : Finset ℕ} (hC : vsComp ∈ VS) (hZ : vsZ ∈ VS)
    (h0 : c0 ∈ V) (h1 : c1 ∈ V) (h2 : c2 ∈ V) (h3 : c3 ∈ V) :
    FreeWithin (linkedBag4Form vt₀ vt₁ vt₂ vt₃ vt₄ vt₅ vst₀ vst₁ vst₂ vst₃ vst₄ vsComp vsZ c0 c1 c2 c3 : MSO2Formula numColors)
      V E VS ES := by
  unfold linkedBag4Form
  dsimp only
  refine freeWithin_and (freeWithin_vSubsetAt hZ hC)
    (freeWithin_and (freeWithin_vMem h0 hZ)
      (freeWithin_and (freeWithin_vMem h1 hZ)
        (freeWithin_and (freeWithin_vMem h2 hZ)
          (freeWithin_and (freeWithin_vMem h3 hZ)
            (freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ ?_))))))))
  · refine freeWithin_neg (freeWithin_existsVS ?_)
    have hS : vst₀ ∈ insert vst₀ VS := Finset.mem_insert_self _ _
    have hC' : vsComp ∈ insert vst₀ VS := Finset.mem_insert_of_mem hC
    have hZ' : vsZ ∈ insert vst₀ VS := Finset.mem_insert_of_mem hZ
    refine freeWithin_and (freeWithin_vSubsetAt hS hC')
      (freeWithin_and (freeWithin_vDisjointAt hS hZ')
        (freeWithin_and (freeWithin_vConnectedAt hS)
          (freeWithin_existsV (freeWithin_existsV (freeWithin_existsV (freeWithin_existsV ?_))))))
    have hv0 : vt₀ ∈ insert vt₃ (insert vt₂ (insert vt₁ (insert vt₀ V))) := by simp
    have hv1 : vt₁ ∈ insert vt₃ (insert vt₂ (insert vt₁ (insert vt₀ V))) := by simp
    have hv2 : vt₂ ∈ insert vt₃ (insert vt₂ (insert vt₁ (insert vt₀ V))) := by simp
    have hv3 : vt₃ ∈ insert vt₃ (insert vt₂ (insert vt₁ (insert vt₀ V))) := by simp
    exact freeWithin_and (freeWithin_vMem hv0 hZ')
      (freeWithin_and (freeWithin_vMem hv1 hZ')
        (freeWithin_and (freeWithin_vMem hv2 hZ')
          (freeWithin_and (freeWithin_vMem hv3 hZ')
            (freeWithin_and (freeWithin_neg (freeWithin_vEq hv0 hv1))
              (freeWithin_and (freeWithin_neg (freeWithin_vEq hv0 hv2))
                (freeWithin_and (freeWithin_neg (freeWithin_vEq hv0 hv3))
                  (freeWithin_and (freeWithin_neg (freeWithin_vEq hv1 hv2))
                    (freeWithin_and (freeWithin_neg (freeWithin_vEq hv1 hv3))
                      (freeWithin_and (freeWithin_neg (freeWithin_vEq hv2 hv3))
                        (freeWithin_and (freeWithin_vAdjSetAt hv0 hS)
                          (freeWithin_and (freeWithin_vAdjSetAt hv1 hS)
                            (freeWithin_and (freeWithin_vAdjSetAt hv2 hS)
                              (freeWithin_vAdjSetAt hv3 hS)))))))))))))
  · refine freeWithin_allV (freeWithin_impForm (freeWithin_vMem (by simp) hZ) ?_)
    exact freeWithin_linkKToCorners (by simp) hC
      (fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3])
      (fun z hz => by simp at hz; subst hz; simp)
  · refine freeWithin_allV (freeWithin_allV (freeWithin_impForm
      (freeWithin_and (freeWithin_vMem (by simp) hZ)
        (freeWithin_and (freeWithin_vMem (by simp) hZ) (freeWithin_neg (freeWithin_vEq (by simp) (by simp))))) ?_))
    exact freeWithin_linkKToCorners (by simp) hC
      (fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3])
      (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp)
  · refine freeWithin_allV (freeWithin_allV (freeWithin_allV (freeWithin_impForm
      (freeWithin_and (freeWithin_vMem (by simp) hZ)
        (freeWithin_and (freeWithin_vMem (by simp) hZ)
          (freeWithin_and (freeWithin_vMem (by simp) hZ)
            (freeWithin_and (freeWithin_neg (freeWithin_vEq (by simp) (by simp)))
              (freeWithin_and (freeWithin_neg (freeWithin_vEq (by simp) (by simp)))
                (freeWithin_neg (freeWithin_vEq (by simp) (by simp)))))))) ?_)))
    exact freeWithin_linkKToCorners (by simp) hC
      (fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3])
      (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> simp)
  · refine freeWithin_allV (freeWithin_allV (freeWithin_allV (freeWithin_allV (freeWithin_impForm
      (freeWithin_and (freeWithin_vMem (by simp) hZ)
        (freeWithin_and (freeWithin_vMem (by simp) hZ)
          (freeWithin_and (freeWithin_vMem (by simp) hZ)
            (freeWithin_and (freeWithin_vMem (by simp) hZ)
              (freeWithin_and (freeWithin_neg (freeWithin_vEq (by simp) (by simp)))
                (freeWithin_and (freeWithin_neg (freeWithin_vEq (by simp) (by simp)))
                  (freeWithin_and (freeWithin_neg (freeWithin_vEq (by simp) (by simp)))
                    (freeWithin_and (freeWithin_neg (freeWithin_vEq (by simp) (by simp)))
                      (freeWithin_and (freeWithin_neg (freeWithin_vEq (by simp) (by simp)))
                        (freeWithin_neg (freeWithin_vEq (by simp) (by simp)))))))))))) ?_))))
    exact freeWithin_linkKToCorners (by simp) hC
      (fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3])
      (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp)

private lemma wsCellVs_mem_part {vsPartBase q : ℕ} {bi bj : Fin 3} {i j : ℕ}
    (hi : i < 2 * q) (hj : j < 2 * q) :
    wsCellVs vsPartBase q bi bj i j ∈ (Finset.range ((8 * (q + 2)) * (8 * (q + 2)))).image (vsPartBase + ·) := by
  unfold wsCellVs
  dsimp only
  rw [Nat.add_assoc vsPartBase]
  refine Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr ?_, rfl⟩
  have h1 : bi.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := bi.2; wr_omega)
  have h2 : bj.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := bj.2; wr_omega)
  have hr : q + 2 + bi.1 * (2 * q + 4) + i + 2 < 8 * (q + 2) := by wr_omega
  have hc : q + 2 + bj.1 * (2 * q + 4) + j + 2 < 8 * (q + 2) := by wr_omega
  have hmul : (q + 2 + bi.1 * (2 * q + 4) + i + 2) * (8 * (q + 2)) + (q + 2 + bj.1 * (2 * q + 4) + j + 2) <
      ((q + 2 + bi.1 * (2 * q + 4) + i + 2) + 1) * (8 * (q + 2)) := by
    rw [Nat.add_mul (q + 2 + bi.1 * (2 * q + 4) + i + 2) 1, Nat.one_mul]; wr_omega
  exact lt_of_lt_of_le hmul (Nat.mul_le_mul_right _ hr)

private lemma freeWithin_vInDiskForm {numColors : ℕ} {vsPartBase q : ℕ} {bi bj : Fin 3} {ℓ v : ℕ}
    {V E VS ES : Finset ℕ} (hℓ : ℓ < q) (hv : v ∈ V)
    (hPart : (Finset.range ((8 * (q + 2)) * (8 * (q + 2)))).image (vsPartBase + ·) ⊆ VS) :
    FreeWithin (vInDiskForm vsPartBase q bi bj ℓ v : MSO2Formula numColors) V E VS ES := by
  refine freeWithin_disj fun _ hφ => ?_
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hφ
  obtain ⟨di, hdi, hC'⟩ := List.mem_flatMap.mp hC
  obtain ⟨dj, hdj, rfl⟩ := List.mem_map.mp hC'
  rw [List.mem_range] at hdi hdj
  exact freeWithin_vMem hv (hPart (wsCellVs_mem_part (by wr_omega) (by wr_omega)))

private lemma freeWithin_vInDiskExtForm {numColors : ℕ}
    {vt₁ vt₂ vst₀ vst₁ vsComp vsZ vsPartBase q : ℕ} {bi bj : Fin 3} {ℓ v : ℕ}
    {V E VS ES : Finset ℕ} (hℓ : ℓ < q) (hv : v ∈ V) (hC : vsComp ∈ VS) (hZ : vsZ ∈ VS)
    (hPart : (Finset.range ((8 * (q + 2)) * (8 * (q + 2)))).image (vsPartBase + ·) ⊆ VS) :
    FreeWithin (vInDiskExtForm vt₁ vt₂ vst₀ vst₁ vsComp vsZ vsPartBase q bi bj ℓ v : MSO2Formula numColors)
      V E VS ES := by
  refine freeWithin_orForm (freeWithin_vInDiskForm hℓ hv hPart)
    (freeWithin_and (freeWithin_vMem hv hC)
      (freeWithin_and (freeWithin_neg (freeWithin_vMem hv hZ)) (freeWithin_existsVS ?_)))
  have hS : vst₀ ∈ insert vst₀ VS := Finset.mem_insert_self _ _
  have hC' : vsComp ∈ insert vst₀ VS := Finset.mem_insert_of_mem hC
  have hZ' : vsZ ∈ insert vst₀ VS := Finset.mem_insert_of_mem hZ
  have hPart' : (Finset.range ((8 * (q + 2)) * (8 * (q + 2)))).image (vsPartBase + ·) ⊆ insert vst₀ VS :=
    hPart.trans (Finset.subset_insert _ _)
  refine freeWithin_and (freeWithin_vSubsetAt hS hC')
    (freeWithin_and (freeWithin_vDisjointAt hS hZ')
      (freeWithin_and (freeWithin_vMem hv hS)
        (freeWithin_and (freeWithin_vConnectedAt hS)
          (freeWithin_and ?_ (freeWithin_and ?_ ?_)))))
  · refine freeWithin_neg (freeWithin_existsV (freeWithin_existsV ?_))
    have h1 : vt₁ ∈ insert vt₂ (insert vt₁ V) := by simp
    have h2 : vt₂ ∈ insert vt₂ (insert vt₁ V) := by simp
    exact freeWithin_and (freeWithin_vMem h1 hS)
      (freeWithin_and (freeWithin_vMem h2 hC')
        (freeWithin_and (freeWithin_neg (freeWithin_vMem h2 hZ'))
          (freeWithin_and (freeWithin_neg (freeWithin_vMem h2 hS)) (freeWithin_adj h1 h2))))
  · exact freeWithin_existsV (freeWithin_and (freeWithin_vMem (Finset.mem_insert_self _ _) hZ')
      (freeWithin_vAdjSetAt (Finset.mem_insert_self _ _) hS))
  · exact freeWithin_allV (freeWithin_impForm
      (freeWithin_and (freeWithin_vMem (Finset.mem_insert_self _ _) hZ')
        (freeWithin_vAdjSetAt (Finset.mem_insert_self _ _) hS))
      (freeWithin_vInDiskForm hℓ (Finset.mem_insert_self _ _) hPart'))

private lemma freeWithin_snapRealizableForm {a q mA : ℕ} {bi bj : Fin 3}
    {vApBase vSnapBase vScr vsComp vsZ vsD vsPartBase vsSnapPBase vsScr esSnapBase ℓ : ℕ}
    {pat : FolioApexSnapPattern} {V E VS ES : Finset ℕ}
    (hℓ : ℓ < q) (hC : vsComp ∈ VS) (hZ : vsZ ∈ VS) (hD : vsD ∈ VS)
    (hPart : (Finset.range ((8 * (q + 2)) * (8 * (q + 2)))).image (vsPartBase + ·) ⊆ VS)
    (hAp : (Finset.range mA).image (vApBase + ·) ⊆ V)
    (hpat_edges : ∀ e ∈ pat.allEdges, e.1 < pat.tCard + pat.s ∧ e.2 < pat.tCard + pat.s)
    (hpat_out : ∀ u < pat.tCard, ∀ idx ∈ pat.outMask.getD u [], idx < a + mA) :
    FreeWithin (snapRealizableForm a q bi bj vApBase vSnapBase vScr vsComp vsZ vsD
      vsPartBase vsSnapPBase vsScr esSnapBase ℓ pat) V E VS ES := by
  unfold snapRealizableForm
  dsimp only
  apply freeWithin_exVRange
  apply freeWithin_exVSRange
  apply freeWithin_exESRange
  wr_set nV := pat.tCard + pat.s
  wr_set edges := pat.allEdges
  wr_set nE := edges.length
  wr_set V' := V ∪ (Finset.range nV).image (vSnapBase + ·)
  wr_set VS' := VS ∪ (Finset.range nE).image (vsSnapPBase + ·)
  wr_set ES' := ES ∪ (Finset.range nE).image (esSnapBase + ·)
  have hPhi : ∀ i < nV, vSnapBase + i ∈ V' := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  have hPk : ∀ k < nE, vsSnapPBase + k ∈ VS' := fun k hk =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
  have hEk : ∀ k < nE, esSnapBase + k ∈ ES' := fun k hk =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
  have hC' : vsComp ∈ VS' := Finset.mem_union_left _ hC
  have hZ' : vsZ ∈ VS' := Finset.mem_union_left _ hZ
  have hD' : vsD ∈ VS' := Finset.mem_union_left _ hD
  have hPart' : (Finset.range ((8 * (q + 2)) * (8 * (q + 2)))).image (vsPartBase + ·) ⊆ VS' :=
    hPart.trans Finset.subset_union_left
  have hLR_mem : ∀ entry ∈ wsFrameLRCells vsPartBase q bi bj ℓ, entry.2.2 ∈ VS' := by
    intro entry hent
    unfold wsFrameLRCells at hent
    rw [ite_eq_left hℓ] at hent
    rcases List.mem_append.mp hent with hR | hL
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hR
      rw [List.mem_range] at hd
      exact hPart' (wsCellVs_mem_part (by wr_omega) (by wr_omega))
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hL
      rw [List.mem_range] at hd
      exact hPart' (wsCellVs_mem_part (by wr_omega) (by wr_omega))
  refine freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ ?_))))
  · refine freeWithin_conj fun _ hφ => ?_
    obtain ⟨i, hi, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hφ'
    rw [List.mem_range] at hi hd
    exact freeWithin_neg (freeWithin_vEq (hPhi i hi) (hPhi (i + 1 + d) (by wr_omega)))
  · refine freeWithin_conj fun _ hφ => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hφ
    rw [List.mem_range] at hu
    refine freeWithin_and (freeWithin_vInDiskExtForm (by wr_omega) (hPhi u (by wr_omega)) hC' hZ' hPart') ?_
    refine freeWithin_conj fun _ hψ => ?_
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hψ
    have hlt := hpat_out u hu idx hidx
    unfold vAdjApexForm
    split_ifs with hlt_a
    · exact freeWithin_existsV (freeWithin_and (freeWithin_col (Finset.mem_insert_self _ _))
        (freeWithin_adj (Finset.mem_insert_of_mem (hPhi u (by wr_omega))) (Finset.mem_insert_self _ _)))
    · have hap : vApBase + (idx - a) ∈ V' :=
        Finset.mem_union_left _ (hAp (Finset.mem_image.mpr ⟨idx - a, Finset.mem_range.mpr (by wr_omega), rfl⟩))
      exact freeWithin_adj (hPhi u (by wr_omega)) hap
  · refine freeWithin_conj fun _ hφ => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ
    rw [List.mem_range] at hc
    refine freeWithin_disj fun _ hψ => ?_
    obtain ⟨entry, hent, rfl⟩ := List.mem_map.mp hψ
    exact freeWithin_vMem (by rw [Nat.add_assoc]; exact hPhi (pat.tCard + c) (by wr_omega)) (hLR_mem entry hent)
  · refine freeWithin_conj fun _ hφ => ?_
    obtain ⟨c₁, hc₁, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hφ'
    rw [List.mem_range] at hc₁ hd
    refine freeWithin_conj fun _ hψ => ?_
    obtain ⟨k₁, hk₁, hψ'⟩ := List.mem_flatMap.mp hψ
    obtain ⟨k₂, hk₂, rfl⟩ := List.mem_map.mp hψ'
    rw [List.mem_range] at hk₁ hk₂
    have he1 : ((wsFrameLRCells vsPartBase q bi bj ℓ).getD k₁ (0, 0, 0)).2.2 ∈ VS' := by
      rw [List.getD_eq_getElem _ _ hk₁]; exact hLR_mem _ (List.getElem_mem hk₁)
    have he2 : ((wsFrameLRCells vsPartBase q bi bj ℓ).getD k₂ (0, 0, 0)).2.2 ∈ VS' := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hLR_mem _ (List.getElem_mem (by wr_omega))
    exact freeWithin_neg (freeWithin_and
      (freeWithin_vMem (by rw [Nat.add_assoc]; exact hPhi (pat.tCard + c₁) (by wr_omega)) he1)
      (freeWithin_vMem (by rw [Nat.add_assoc]; exact hPhi (pat.tCard + (c₁ + 1 + d)) (by wr_omega)) he2))
  · refine freeWithin_conj fun _ hφ => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hφ
    rw [List.mem_range] at hk
    have he := hpat_edges (edges.getD k (0, 0)) (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
    refine freeWithin_and (freeWithin_simplePathForm (hPk k hk) (hEk k hk) (hPhi _ he.1) (hPhi _ he.2))
      (freeWithin_and ?_ (freeWithin_and ?_ ?_))
    · exact freeWithin_allV (freeWithin_impForm (freeWithin_vMem (Finset.mem_insert_self _ _) (hPk k hk))
        (freeWithin_vInDiskExtForm hℓ (Finset.mem_insert_self _ _) hC' hZ' hPart'))
    · refine freeWithin_conj fun _ hψ => ?_
      obtain ⟨w, hw, hψ'⟩ := List.mem_filterMap.mp hψ
      rw [List.mem_range] at hw
      split_ifs at hψ'
      injection hψ' with hψ''; subst hψ''
      exact freeWithin_neg (freeWithin_vMem (hPhi w hw) (hPk k hk))
    · exact freeWithin_allV (freeWithin_impForm
        (freeWithin_and (freeWithin_vMem (Finset.mem_insert_self _ _) (hPk k hk))
          (freeWithin_and (freeWithin_neg (freeWithin_vEq (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (hPhi _ he.1))))
            (freeWithin_and (freeWithin_neg (freeWithin_vEq (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (hPhi _ he.2))))
              (freeWithin_vMem (Finset.mem_insert_self _ _) hD'))))
        (freeWithin_vInDiskForm (by wr_omega) (Finset.mem_insert_self _ _) hPart'))
  · refine freeWithin_conj fun _ hφ => ?_
    obtain ⟨k₁, hk₁, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hφ'
    rw [List.mem_range] at hk₁ hd
    have he1 := hpat_edges (edges.getD k₁ (0, 0)) (by rw [List.getD_eq_getElem _ _ hk₁]; exact List.getElem_mem hk₁)
    have he2 := hpat_edges (edges.getD (k₁ + 1 + d) (0, 0))
      (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega))
    refine freeWithin_neg (freeWithin_existsV ?_)
    have hvt : vScr ∈ insert vScr V' := Finset.mem_insert_self _ _
    exact freeWithin_and (freeWithin_vMem hvt (hPk k₁ hk₁))
      (freeWithin_and (freeWithin_vMem hvt (hPk (k₁ + 1 + d) (by wr_omega)))
        (freeWithin_and (freeWithin_neg (freeWithin_vEq hvt (Finset.mem_insert_of_mem (hPhi _ he1.1))))
          (freeWithin_and (freeWithin_neg (freeWithin_vEq hvt (Finset.mem_insert_of_mem (hPhi _ he1.2))))
            (freeWithin_and (freeWithin_neg (freeWithin_vEq hvt (Finset.mem_insert_of_mem (hPhi _ he2.1))))
              (freeWithin_neg (freeWithin_vEq hvt (Finset.mem_insert_of_mem (hPhi _ he2.2))))))))

private lemma allValidSnapPatterns_props {M aPlusM η : ℕ} {pat : FolioApexSnapPattern}
    (hpat : pat ∈ allValidSnapPatterns M aPlusM η) :
    (∀ e ∈ pat.allEdges, e.1 < pat.tCard + pat.s ∧ e.2 < pat.tCard + pat.s) ∧
    (∀ u < pat.tCard, ∀ idx ∈ pat.outMask.getD u [], idx < aPlusM) := by
  have hsub_mem : ∀ {α : Type} (L : List α) (xs : List α),
      xs ∈ allValidSnapPatterns.subsets L → ∀ x ∈ xs, x ∈ L := by
    intro α L
    induction L with
    | nil => intro xs hxs x hx; simp [allValidSnapPatterns.subsets] at hxs; subst hxs; simp at hx
    | cons a tl ih =>
      intro xs hxs x hx
      simp only [allValidSnapPatterns.subsets, List.mem_append, List.mem_map] at hxs
      rcases hxs with h1 | ⟨ys, hys, rfl⟩
      · exact List.mem_cons_of_mem _ (ih xs h1 x hx)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih ys hys x hx')
  have hsubAt_mem : ∀ {α : Type} (k : ℕ) (L : List α) (xs : List α),
      xs ∈ allValidSnapPatterns.subsetsAtMost k L → ∀ x ∈ xs, x ∈ L := by
    intro α k L
    induction k generalizing L with
    | zero =>
      intro xs hxs x hx
      cases L <;> (simp [allValidSnapPatterns.subsetsAtMost] at hxs; subst hxs; simp at hx)
    | succ k ih =>
      induction L with
      | nil => intro xs hxs x hx; simp [allValidSnapPatterns.subsetsAtMost] at hxs; subst hxs; simp at hx
      | cons a tl ihL =>
        intro xs hxs x hx
        simp only [allValidSnapPatterns.subsetsAtMost, List.mem_append, List.mem_map] at hxs
        rcases hxs with h1 | ⟨ys, hys, rfl⟩
        · exact List.mem_cons_of_mem _ (ihL xs h1 x hx)
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih tl ys hys x hx')
  have hlists_mem : ∀ {α : Type} (pool : List α) (k : ℕ) (xs : List α),
      xs ∈ allValidSnapPatterns.listsOfLen pool k → xs.length = k ∧ ∀ x ∈ xs, x ∈ pool := by
    intro α pool k
    induction k with
    | zero => intro xs hxs; simp [allValidSnapPatterns.listsOfLen] at hxs; subst hxs; simp
    | succ k ih =>
      intro xs hxs
      simp only [allValidSnapPatterns.listsOfLen, List.mem_flatMap, List.mem_map] at hxs
      obtain ⟨tl, htl, a, ha, rfl⟩ := hxs
      obtain ⟨hlen, hmem⟩ := ih tl htl
      exact ⟨by simp [hlen], fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact hmem x hx'⟩
  unfold allValidSnapPatterns at hpat
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_filter, List.mem_range] at hpat
  obtain ⟨tCard, _, s, _, edges, hedges, outMask, houtMask, f, ⟨hf_mem, hf_ok⟩, hpat_eq⟩ := hpat
  split_ifs at hpat_eq
  injection hpat_eq with hpat_eq; subst hpat_eq
  dsimp only
  constructor
  · intro e he
    unfold FolioApexSnapPattern.allEdges at he
    rcases List.mem_append.mp he with he12 | hnn
    · rcases List.mem_append.mp he12 with hed | hno
      · have hin := hsubAt_mem _ _ edges hedges e hed
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hin
        obtain ⟨u, hu, d, hd, rfl⟩ := hin; wr_omega
      · simp only [List.mem_filterMap, List.mem_range] at hno
        obtain ⟨c, hc, hval⟩ := hno
        have hfc := List.all_eq_true.mp hf_ok c (List.mem_range.mpr hc)
        cases hget : f.getD c (Sum.inl 0) with
        | inl u =>
          rw [hget] at hval hfc
          injection hval with hval; subst hval
          simp only [decide_eq_true_eq] at hfc; wr_omega
        | inr c' => rw [hget] at hval; simp at hval
    · simp only [List.mem_filterMap, List.mem_range] at hnn
      obtain ⟨c, hc, hval⟩ := hnn
      have hfc := List.all_eq_true.mp hf_ok c (List.mem_range.mpr hc)
      cases hget : f.getD c (Sum.inl 0) with
      | inl u => rw [hget] at hval; simp at hval
      | inr c' =>
        simp only [hget] at hval hfc
        by_cases hlt : c < c'
        · rw [ite_eq_left hlt] at hval
          injection hval with hval; subst hval
          simp only [decide_eq_true_eq] at hfc; wr_omega
        · rw [ite_eq_right hlt] at hval; simp at hval
  · intro u hu idx hidx
    obtain ⟨hmlen, hmmem⟩ := hlists_mem _ tCard outMask houtMask
    rw [List.getD_eq_getElem _ _ (hmlen.symm ▸ hu)] at hidx
    have hsub := hmmem _ (List.getElem_mem (hmlen.symm ▸ hu))
    have hin := hsub_mem _ _ hsub idx hidx
    exact List.mem_range.mp hin

private lemma folioApexWallEdges_lt {h : ℕ} {e : ℕ × ℕ} (he : e ∈ folioApexWallEdges h) :
    e.1 < (folioApexWallCoords h).length ∧ e.2 < (folioApexWallCoords h).length := by
  unfold folioApexWallEdges at he
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at he
  obtain ⟨i, hi, d, hd, hval⟩ := he
  split_ifs at hval
  injection hval with hval; subst hval; wr_omega

private lemma folioApexWallCoordIdx_lt {h i j : ℕ} (hmem : (i, j) ∈ folioApexWallCoords h) :
    folioApexWallCoordIdx h i j < (folioApexWallCoords h).length := by
  unfold folioApexWallCoordIdx
  exact List.findIdx_lt_length.mpr ⟨(i, j), hmem, by simp⟩

private lemma folioApexWallCoords_mem_iff {h i j : ℕ} :
    (i, j) ∈ folioApexWallCoords h ↔ i < h ∧ j < 2 * h ∧ isElemWallCorner h h i j = false := by
  unfold folioApexWallCoords
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i', hi', j', hj', hval⟩
    split_ifs at hval with hc
    injection hval with hval; rcases Prod.mk.inj hval with ⟨rfl, rfl⟩; exact ⟨hi', hj', hc⟩
  · rintro ⟨hi, hj, hc⟩
    exact ⟨i, hi, j, hj, by simp [hc]⟩

private lemma freeWithin_blockStampBody {a mA q lam η μ M_snap : ℕ} {bi bj : Fin 3}
    {vApBase vSnapBase vScr vsComp vsZ vsD vsB vsPartBase vsSnapPBase vsScr esSnapBase : ℕ}
    {V E VS ES : Finset ℕ}
    (hlam1 : 1 ≤ lam) (hμ1 : 1 ≤ μ)
    (h0V : 0 ∈ V) (hAp : (Finset.range mA).image (vApBase + ·) ⊆ V)
    (hC : vsComp ∈ VS) (hZ : vsZ ∈ VS) (hD : vsD ∈ VS) (hB : vsB ∈ VS)
    (hPart : (Finset.range ((8 * (q + 2)) * (8 * (q + 2)))).image (vsPartBase + ·) ⊆ VS) :
    FreeWithin (blockStampBody a mA q lam η μ M_snap bi bj vApBase vSnapBase vScr
      vsComp vsZ vsD vsB vsPartBase vsSnapPBase vsScr esSnapBase) V E VS ES := by
  unfold blockStampBody
  dsimp only
  wr_set N := 8 * (q + 2)
  have hPartM : ∀ idx < N * N, vsPartBase + idx ∈ VS := fun idx hidx =>
    hPart (Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hidx, rfl⟩)
  refine freeWithin_and ?_ ?_
  · refine freeWithin_conj fun _ hχ => ?_
    obtain ⟨i, hi, hχ'⟩ := List.mem_flatMap.mp hχ
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hχ'
    rw [List.mem_range] at hi hj
    have h1 : bi.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := bi.2; wr_omega)
    have h2 : bj.1 * (2 * q + 4) ≤ 2 * (2 * q + 4) := Nat.mul_le_mul_right _ (by have := bj.2; wr_omega)
    have hr : q + 2 + bi.1 * (2 * q + 4) + i < N := by dsimp [N]; wr_omega
    have hc : q + 2 + bj.1 * (2 * q + 4) + j < N := by dsimp [N]; wr_omega
    have hidx : (q + 2 + bi.1 * (2 * q + 4) + i) * N + (q + 2 + bj.1 * (2 * q + 4) + j) < N * N := by
      have : (q + 2 + bi.1 * (2 * q + 4) + i) * N + (q + 2 + bj.1 * (2 * q + 4) + j) <
          ((q + 2 + bi.1 * (2 * q + 4) + i) + 1) * N := by
        rw [Nat.add_mul (q + 2 + bi.1 * (2 * q + 4) + i) 1, Nat.one_mul]; wr_omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right N hr)
    rw [Nat.add_assoc vsPartBase]
    exact freeWithin_vDisjointAt (hPartM _ hidx) hB
  · refine freeWithin_disj fun _ hχ => ?_
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hχ
    rw [List.mem_range] at hidx
    have hls_le : lam * (idx + 1) ≤ q :=
      le_trans (Nat.mul_le_mul_left lam (by wr_omega : idx + 1 ≤ q / lam)) (Nat.mul_div_le q lam)
    have hls_pos : 1 ≤ lam * (idx + 1) := Nat.mul_pos hlam1 (Nat.succ_pos idx)
    refine freeWithin_and
      (freeWithin_vMem h0V (hPart (wsCellVs_mem_part (by wr_omega) (by wr_omega)))) ?_
    refine freeWithin_conj fun _ hζ => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hζ
    rw [List.mem_range] at hj
    have hl1_le : lam * (idx + 1 + j) ≤ q :=
      le_trans (Nat.mul_le_mul_left lam (by wr_omega : idx + 1 + j ≤ q / lam)) (Nat.mul_div_le q lam)
    have hl2_le : lam * (idx + 1 + j + 1) ≤ q :=
      le_trans (Nat.mul_le_mul_left lam (by wr_omega : idx + 1 + j + 1 ≤ q / lam)) (Nat.mul_div_le q lam)
    have hl1_pos : 1 ≤ lam * (idx + 1 + j) := Nat.mul_pos hlam1 (by wr_omega)
    have hl2_pos : 1 ≤ lam * (idx + 1 + j + 1) := Nat.mul_pos hlam1 (by wr_omega)
    refine freeWithin_conj fun _ hξ => ?_
    obtain ⟨pat, hpat, rfl⟩ := List.mem_map.mp hξ
    obtain ⟨hpe, hpo⟩ := allValidSnapPatterns_props hpat
    exact freeWithin_iffForm
      (freeWithin_snapRealizableForm (by wr_omega) hC hZ hD hPart hAp hpe hpo)
      (freeWithin_snapRealizableForm (by wr_omega) hC hZ hD hPart hAp hpe hpo)

/-- `irrelevantSiteFormulaOf` has free variables contained in `({0}, ∅, ∅, ∅)` whenever
`1 ≤ lam` and `1 ≤ μ`. -/
private theorem irrelevantSiteFormulaOf_freeWithin {a kApex q lam η μ M_snap : ℕ}
    (hlam1 : 1 ≤ lam) (hμ1 : 1 ≤ μ) :
    FreeWithin (irrelevantSiteFormulaOf a kApex q lam η μ M_snap) {0} ∅ ∅ ∅ := by
  unfold irrelevantSiteFormulaOf
  dsimp only
  wr_set N := 8 * (q + 2)
  wr_set h := 3 * N + 16
  wr_set nv := (folioApexWallCoords h).length
  wr_set ne := (folioApexWallEdges h).length
  have hh4 : 4 ≤ h := by dsimp [h, N]; wr_omega
  have hcor_lt : ∀ k : Fin 4, folioApexWallCornerIdx h k < nv := fun k => by
    have hmem : ∀ i j, i < h → j < 2 * h → isElemWallCorner h h i j = false →
        folioApexWallCoordIdx h i j < nv := fun i j hi hj hc =>
      folioApexWallCoordIdx_lt (folioApexWallCoords_mem_iff.mpr ⟨hi, hj, hc⟩)
    rcases k with ⟨k, hk⟩
    match k with
    | 0 => exact hmem 0 0 (by wr_omega) (by wr_omega) (by rw [isElemWallCorner_eq_false_iff]; split_ifs <;> wr_omega)
    | 1 => exact hmem 0 (2 * h - 2) (by wr_omega) (by wr_omega) (by rw [isElemWallCorner_eq_false_iff]; split_ifs <;> wr_omega)
    | 2 =>
      dsimp only [folioApexWallCornerIdx]
      split_ifs with hev
      · exact hmem (h - 1) (2 * h - 2) (by wr_omega) (by wr_omega) (by rw [isElemWallCorner_eq_false_iff]; simp [hev]; wr_omega)
      · exact hmem (h - 1) (2 * h - 1) (by wr_omega) (by wr_omega) (by rw [isElemWallCorner_eq_false_iff]; simp [hev]; wr_omega)
    | 3 =>
      dsimp only [folioApexWallCornerIdx]
      split_ifs with hev
      · exact hmem (h - 1) 0 (by wr_omega) (by wr_omega) (by rw [isElemWallCorner_eq_false_iff]; simp [hev]; wr_omega)
      · exact hmem (h - 1) 1 (by wr_omega) (by wr_omega) (by rw [isElemWallCorner_eq_false_iff]; simp [hev]; wr_omega)
  have hinner_lt : folioApexWallInnerIdx h < nv :=
    folioApexWallCoordIdx_lt (folioApexWallCoords_mem_iff.mpr ⟨by wr_omega, by wr_omega, by rw [isElemWallCorner_eq_false_iff]; split_ifs <;> wr_omega⟩)
  refine freeWithin_and (freeWithin_vAvoidsColors (Finset.mem_singleton_self 0)) ?_
  refine freeWithin_disj fun _ hφ => ?_
  obtain ⟨mA, hmA, rfl⟩ := List.mem_map.mp hφ
  rw [List.mem_range] at hmA
  apply freeWithin_exVRange
  apply freeWithin_existsVS
  wr_set V1 : Finset ℕ := ({0} : Finset ℕ) ∪ (Finset.range mA).image (1 + ·)
  wr_set VS1 : Finset ℕ := insert 0 ∅
  have hAp : (Finset.range mA).image (1 + ·) ⊆ V1 := Finset.subset_union_right
  have hAp_mem : ∀ i < mA, 1 + i ∈ V1 := fun i hi =>
    hAp (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  refine freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ ?_))
  · refine freeWithin_conj fun _ hψ => ?_
    obtain ⟨i, hi, hψ'⟩ := List.mem_flatMap.mp hψ
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hψ'
    rw [List.mem_range] at hi hd'
    exact freeWithin_neg (freeWithin_vEq (hAp_mem i hi) (hAp_mem (i + 1 + d') (by wr_omega)))
  · refine freeWithin_conj fun _ hψ => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hψ
    rw [List.mem_range] at hi
    exact freeWithin_vAvoidsColors (hAp_mem i hi)
  · refine freeWithin_allV (freeWithin_iffForm (freeWithin_vMem (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)) ?_)
    refine freeWithin_disj fun _ hψ => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hψ
    rw [List.mem_range] at hi
    exact freeWithin_vEq (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (hAp_mem i hi))
  · apply freeWithin_exVRange
    apply freeWithin_existsVS; apply freeWithin_existsVS; apply freeWithin_existsVS
    apply freeWithin_existsVS; apply freeWithin_existsVS; apply freeWithin_existsVS; apply freeWithin_existsVS
    apply freeWithin_exVSRange
    apply freeWithin_exESRange
    apply freeWithin_exVSRange
    wr_set vWallBase := 1 + kApex
    wr_set V2 := V1 ∪ (Finset.range nv).image (vWallBase + ·)
    wr_set VS_base : Finset ℕ := insert 7 (insert 6 (insert 5 (insert 4 (insert 3 (insert 2 (insert 1 VS1))))))
    wr_set VS2 := VS_base ∪ (Finset.range ne).image (8 + ·) ∪ (Finset.range (N * N)).image (8 + ne + ·)
    wr_set ES2 : Finset ℕ := ∅ ∪ (Finset.range ne).image (0 + ·)
    have h0V2 : 0 ∈ V2 := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
    have hAp2 : (Finset.range mA).image (1 + ·) ⊆ V2 := hAp.trans Finset.subset_union_left
    have hW : ∀ i < nv, vWallBase + i ∈ V2 := fun i hi =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    have hvs0 : 0 ∈ VS2 := by simp [VS2, VS_base, VS1]
    have hvs1 : 1 ∈ VS2 := by simp [VS2, VS_base]
    have hvs2 : 2 ∈ VS2 := by simp [VS2, VS_base]
    have hvs3 : 3 ∈ VS2 := by simp [VS2, VS_base]
    have hvs4 : 4 ∈ VS2 := by simp [VS2, VS_base]
    have hvs5 : 5 ∈ VS2 := by simp [VS2, VS_base]
    have hvs6 : 6 ∈ VS2 := by simp [VS2, VS_base]
    have hvs7 : 7 ∈ VS2 := by simp [VS2, VS_base]
    have hWP : ∀ k < ne, 8 + k ∈ VS2 := fun k hk =>
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
    have hWE : ∀ k < ne, k ∈ ES2 := fun k hk =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by wr_omega⟩)
    have hPart : (Finset.range (N * N)).image (8 + ne + ·) ⊆ VS2 := Finset.subset_union_right
    have hPartM : ∀ idx < N * N, 8 + ne + idx ∈ VS2 := fun idx hidx =>
      hPart (Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hidx, rfl⟩)
    refine freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_
      (freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_
        (freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ ?_)))))))))))
    · -- wallVertsDistinct
      refine freeWithin_conj fun _ hψ => ?_
      obtain ⟨i, hi, hψ'⟩ := List.mem_flatMap.mp hψ
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hψ'
      rw [List.mem_range] at hi hd'
      exact freeWithin_neg (freeWithin_vEq (hW i hi) (hW (i + 1 + d') (by wr_omega)))
    · -- wallVertsClean
      refine freeWithin_conj fun _ hψ => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hψ
      rw [List.mem_range] at hi
      exact freeWithin_and (freeWithin_vAvoidsColors (hW i hi)) (freeWithin_neg (freeWithin_vMem (hW i hi) hvs0))
    · -- wallPaths
      refine freeWithin_conj fun _ hψ => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hψ
      rw [List.mem_range] at hk
      have he := folioApexWallEdges_lt (e := (folioApexWallEdges h).getD k (0, 0))
        (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
      refine freeWithin_and (freeWithin_simplePathForm (hWP k hk) (by simpa using hWE k hk) (hW _ he.1) (hW _ he.2))
        (freeWithin_and (freeWithin_vsAvoidsColors (hWP k hk))
          (freeWithin_and (freeWithin_vDisjointAt (hWP k hk) hvs0) ?_))
      refine freeWithin_conj fun _ hχ => ?_
      obtain ⟨w, hw, hχ'⟩ := List.mem_filterMap.mp hχ
      rw [List.mem_range] at hw
      split_ifs at hχ'
      injection hχ' with hχ''; subst hχ''
      exact freeWithin_neg (freeWithin_vMem (hW w hw) (hWP k hk))
    · -- wallPathsDisj
      refine freeWithin_conj fun _ hψ => ?_
      obtain ⟨k₁, hk₁, hψ'⟩ := List.mem_flatMap.mp hψ
      obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hψ'
      rw [List.mem_range] at hk₁ hd'
      have he1 := folioApexWallEdges_lt (e := (folioApexWallEdges h).getD k₁ (0, 0))
        (by rw [List.getD_eq_getElem _ _ hk₁]; exact List.getElem_mem hk₁)
      have he2 := folioApexWallEdges_lt (e := (folioApexWallEdges h).getD (k₁ + 1 + d') (0, 0))
        (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega))
      refine freeWithin_neg (freeWithin_existsV ?_)
      exact freeWithin_and (freeWithin_vMem (Finset.mem_insert_self _ _) (hWP k₁ hk₁))
        (freeWithin_and (freeWithin_vMem (Finset.mem_insert_self _ _) (hWP (k₁ + 1 + d') (by wr_omega)))
          (freeWithin_and (freeWithin_neg (freeWithin_vEq (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (hW _ he1.1))))
            (freeWithin_and (freeWithin_neg (freeWithin_vEq (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (hW _ he1.2))))
              (freeWithin_and (freeWithin_neg (freeWithin_vEq (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (hW _ he2.1))))
                (freeWithin_neg (freeWithin_vEq (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (hW _ he2.2))))))))
    · -- perDef
      refine freeWithin_allV (freeWithin_iffForm (freeWithin_vMem (Finset.mem_insert_self _ _) hvs1) ?_)
      refine freeWithin_disj fun _ hψ => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hψ
      have hklt : k < ne := List.mem_range.mp (List.mem_filter.mp hk).1
      exact freeWithin_vMem (Finset.mem_insert_self _ _) (hWP k hklt)
    · -- compIntDef
      refine freeWithin_and (freeWithin_vsAvoidsColors hvs2)
        (freeWithin_and (freeWithin_vDisjointAt hvs2 hvs0)
          (freeWithin_and (freeWithin_vDisjointAt hvs2 hvs1)
            (freeWithin_and (freeWithin_vMem (hW _ hinner_lt) hvs2)
              (freeWithin_and (freeWithin_vConnectedAt hvs2) ?_))))
      refine freeWithin_neg (freeWithin_existsV (freeWithin_existsV ?_))
      exact freeWithin_and (freeWithin_vMem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hvs2)
        (freeWithin_and (freeWithin_vAvoidsColors (Finset.mem_insert_self _ _))
          (freeWithin_and (freeWithin_neg (freeWithin_vMem (Finset.mem_insert_self _ _) hvs0))
            (freeWithin_and (freeWithin_neg (freeWithin_vMem (Finset.mem_insert_self _ _) hvs1))
              (freeWithin_and (freeWithin_neg (freeWithin_vMem (Finset.mem_insert_self _ _) hvs2))
                (freeWithin_adj (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Finset.mem_insert_self _ _))))))
    · -- compDef
      refine freeWithin_and
        (freeWithin_allV (freeWithin_iffForm (freeWithin_vMem (Finset.mem_insert_self _ _) hvs3)
          (freeWithin_orForm (freeWithin_vMem (Finset.mem_insert_self _ _) hvs1)
            (freeWithin_vMem (Finset.mem_insert_self _ _) hvs2))))
        (freeWithin_and
          (freeWithin_neg (freeWithin_existsV (freeWithin_existsV
            (freeWithin_and (freeWithin_vMem (by simp) hvs3)
              (freeWithin_and (freeWithin_col (by simp)) (freeWithin_adj (by simp) (by simp)))))))
          (freeWithin_noCrossForm hvs3 (hW _ (hcor_lt ⟨0, by decide⟩)) (hW _ (hcor_lt ⟨1, by decide⟩))
            (hW _ (hcor_lt ⟨2, by decide⟩)) (hW _ (hcor_lt ⟨3, by decide⟩))))
    · -- linkedZ
      exact freeWithin_linkedBag4Form hvs3 hvs4 (hW _ (hcor_lt ⟨0, by decide⟩))
        (hW _ (hcor_lt ⟨1, by decide⟩)) (hW _ (hcor_lt ⟨2, by decide⟩)) (hW _ (hcor_lt ⟨3, by decide⟩))
    · -- marksDef
      refine freeWithin_and ?_ (freeWithin_torsoConnForm hvs3 hvs4 hvs5)
      refine freeWithin_allV (freeWithin_iffForm (freeWithin_vMem (Finset.mem_insert_self _ _) hvs5)
        (freeWithin_and (freeWithin_vMem (Finset.mem_insert_self _ _) hvs4)
          (freeWithin_orForm (freeWithin_vMem (Finset.mem_insert_self _ _) hvs1) (freeWithin_existsVS ?_))))
      exact freeWithin_and (freeWithin_vSubsetAt (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hvs3))
        (freeWithin_and (freeWithin_vDisjointAt (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hvs4))
          (freeWithin_and (freeWithin_vConnectedAt (Finset.mem_insert_self _ _))
            (freeWithin_and (freeWithin_existsV (freeWithin_and
              (freeWithin_vMem (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _))
              (freeWithin_vMem (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hvs1))))
              (freeWithin_vAdjSetAt (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)))))
    · -- dDef
      refine freeWithin_and (freeWithin_vSubsetAt hvs6 hvs4)
        (freeWithin_and (freeWithin_vDisjointAt hvs6 hvs5)
          (freeWithin_and (freeWithin_torsoConnForm hvs3 hvs4 hvs6)
            (freeWithin_allV (freeWithin_allV (freeWithin_impForm
              (freeWithin_and (freeWithin_vMem (by simp) hvs6)
                (freeWithin_torsoAdjForm hvs3 hvs4 (by simp) (by simp)))
              (freeWithin_orForm (freeWithin_vMem (by simp) hvs6) (freeWithin_vMem (by simp) hvs5)))))))
    · -- bDef
      refine freeWithin_and
        (freeWithin_allV (freeWithin_iffForm (freeWithin_vMem (Finset.mem_insert_self _ _) hvs7)
          (freeWithin_and (freeWithin_vMem (Finset.mem_insert_self _ _) hvs6)
            (freeWithin_existsV (freeWithin_and (freeWithin_vMem (by simp) hvs5)
              (freeWithin_torsoAdjForm hvs3 hvs4 (by simp) (by simp)))))))
        (freeWithin_and (freeWithin_vNonemptyAt hvs7)
          (freeWithin_existsVS (freeWithin_and
            (freeWithin_allV (freeWithin_iffForm (freeWithin_vMem (by simp) (by simp))
              (freeWithin_and (freeWithin_vMem (by simp) (Finset.mem_insert_of_mem hvs4))
                (freeWithin_neg (freeWithin_vMem (by simp) (Finset.mem_insert_of_mem hvs6))))))
            (freeWithin_torsoConnForm (Finset.mem_insert_of_mem hvs3)
              (Finset.mem_insert_of_mem hvs4) (Finset.mem_insert_self _ _)))))
    · -- partCells
      refine freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ (freeWithin_and ?_ ?_)))
      · refine freeWithin_conj fun _ hψ => ?_
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hψ
        rw [List.mem_range] at hidx
        exact freeWithin_and (freeWithin_vSubsetAt (hPartM idx hidx) hvs6)
          (freeWithin_torsoConnForm hvs3 hvs4 (hPartM idx hidx))
      · refine freeWithin_conj fun _ hψ => ?_
        obtain ⟨i, hi, hψ'⟩ := List.mem_flatMap.mp hψ
        obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hψ'
        rw [List.mem_range] at hi hd'
        exact freeWithin_vDisjointAt (hPartM i hi) (hPartM (i + 1 + d') (by wr_omega))
      · refine freeWithin_allV (freeWithin_impForm (freeWithin_vMem (Finset.mem_insert_self _ _) hvs6) ?_)
        refine freeWithin_disj fun _ hψ => ?_
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hψ
        rw [List.mem_range] at hidx
        exact freeWithin_vMem (Finset.mem_insert_self _ _) (hPartM idx hidx)
      · refine freeWithin_conj fun _ hψ => ?_
        obtain ⟨r, hr, hψ'⟩ := List.mem_flatMap.mp hψ
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hψ'
        rw [List.mem_range] at hr hc
        have h1 : r * N + c < N * N := by
          have : r * N + c < (r + 1) * N := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right N hr)
        have h2 : r * N + (c + 1) < N * N := by
          have : r * N + (c + 1) < (r + 1) * N := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right N hr)
        have hp1 : 8 + ne + r * N + c ∈ VS2 := by rw [Nat.add_assoc]; exact hPartM _ h1
        have hp2 : 8 + ne + r * N + (c + 1) ∈ VS2 := by rw [Nat.add_assoc]; exact hPartM _ h2
        exact freeWithin_torsoJoinForm hvs3 hvs4 hp1 hp2
      · refine freeWithin_conj fun _ hψ => ?_
        obtain ⟨r, hr, hψ'⟩ := List.mem_flatMap.mp hψ
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hψ'
        rw [List.mem_range] at hr hc
        have h1 : r * N + c < N * N := by
          have : r * N + c < (r + 1) * N := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right N (by wr_omega))
        have h2 : (r + 1) * N + c < N * N := by
          have : (r + 1) * N + c < ((r + 1) + 1) * N := by rw [Nat.add_mul (r + 1) 1, Nat.one_mul]; wr_omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right N (by wr_omega))
        have hp1 : 8 + ne + r * N + c ∈ VS2 := by rw [Nat.add_assoc]; exact hPartM _ h1
        have hp2 : 8 + ne + (r + 1) * N + c ∈ VS2 := by rw [Nat.add_assoc]; exact hPartM _ h2
        exact freeWithin_torsoJoinForm hvs3 hvs4 hp1 hp2
    · -- blockDisj
      refine freeWithin_disj fun _ hψ => ?_
      obtain ⟨bi, _, hψ'⟩ := List.mem_flatMap.mp hψ
      obtain ⟨bj, _, rfl⟩ := List.mem_map.mp hψ'
      exact freeWithin_blockStampBody hlam1 hμ1 h0V2 hAp2 hvs3 hvs4 hvs6 hvs7 hPart

private theorem irrelevantSiteFormula_freeWithin (p a d : ℕ) :
    FreeWithin (irrelevantSiteFormula p a d) {0} ∅ ∅ ∅ := by
  unfold irrelevantSiteFormula
  have hlam1 : 1 ≤ FlpszInstance.flpszLambda GraphMinor.GM22.hBound (folioApexDeltaStar a d) (folioApexT p a) := by
    unfold FlpszInstance.flpszLambda
    exact le_trans (by decide : 1 ≤ 3) (le_trans (Nat.le_add_left 3 _) (le_max_right _ _))
  have hμ1 : 1 ≤ FlpszInstance.flpszMu (folioApexDeltaStar a d) (folioApexT p a) := Nat.le_add_left 1 _
  exact irrelevantSiteFormulaOf_freeWithin hlam1 hμ1

/-- `folioApexFormula p a d` has exactly `{0}` as its single free vertex variable and no free
edge, vertex-set, or edge-set variables. -/
public theorem folioApexFormula_isOneFreeVertex (p a d : ℕ) :
    (folioApexFormula p a d).IsOneFreeVertex := by
  have h1 := apexGridDynFormula_isOneFreeVertex p a
  have h2 := irrelevantSiteFormula_freeWithin p a d
  unfold MSO2Formula.IsOneFreeVertex folioApexFormula orForm
  simp only [MSO2Formula.freeVars]
  refine ⟨Finset.union_subset h1.1 h2.1, ?_, ?_, ?_⟩
  · rw [h1.2.1, Finset.empty_union]; exact Finset.subset_empty.mp h2.2.1
  · rw [h1.2.2.1, Finset.empty_union]; exact Finset.subset_empty.mp h2.2.2.1
  · rw [h1.2.2.2, Finset.empty_union]; exact Finset.subset_empty.mp h2.2.2.2

end FolioApexMso

end MinorDecomp

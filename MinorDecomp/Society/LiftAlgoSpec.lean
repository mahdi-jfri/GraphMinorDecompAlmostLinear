module

public import MinorDecomp.Society.DiskContract
public import MinorDecomp.Society.PieceDecomp
public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Spec
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM specification for Lemma 8.7 (`Lift`)

This file defines the represented input layout (`LiftInputData`, `LiftPtrs`, `liftInputAssn`) and
the word-RAM specification `liftSpec` for **Lemma 8.7 (Lifting through terminal partitions)**
(Section 8) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

> Let `s` and `d` be nonnegative integer bounds on attachment order and depth, respectively. Let
> `R` be a vertex set, and let `Ω` be a cyclic order on a subset of `R`. Suppose `G` and `J` are
> formed from the same graph on `R` and corresponding lists of pieces. Each edge is assigned to one
> piece. Distinct pieces meet only in their listed attachment vertices in `R`, and each piece has
> at most `s` attachment vertices. Corresponding pieces realize the same disjoint terminal
> partitions. Each piece of `J` is a clique on the attachment set or is connected and has an
> interior component adjacent to every attachment vertex. Given a depth-`d` cylindrical rendition of
> a society `(J, Ω)` that has no vortex-free disk rendition, find a cylindrical rendition of
> `(G, Ω)` of depth at most `d + 2⌊s/2⌋ + 6`, in linear represented time for fixed `s`.

## Represented input layout

The entry procedure takes arguments `[s, d, inPtr, hp]`, reading both `s` and `d` at run time. At
`inPtr`, a 10-word header `[pG, pJ, pΩ, pPorts, pOVG, pOVJ, pOEG, pOEJ, pBase, pRJ]` points to ten
read-only arrays:
* `pG`: `G.encode`, `pJ`: `J.encode`, `pΩ`: `encList Ω`, `pPorts`: `encLists portsList` (`k` lists);
* `pOVG` (`G.n` words) / `pOVJ` (`J.n` words): vertex ownership (`0` iff `v ∈ R`, `i + 1` iff `v`
  is a private vertex of piece `i`);
* `pOEG` (`G.m` words) / `pOEJ` (`J.m` words): edge ownership (`0` iff base edge, `i + 1` iff owned
  by piece `i`);
* `pBase` (`J.m` words): for each base edge `eJ` of `J`, the corresponding base-edge index in `G`;
* `pRJ`: `R_J.encode`, a depth-`d` cylindrical rendition of `(J, Ω)`.

The represented input size is `N = G.size + J.size + R_J.encode.length + k`.

## Output

In time and heap space `T s N = C s * (N + 1)` (computable `C : ℕ → ℕ`, linear in `N` for fixed
`s`), under direct `< 2 ^ w` word-size preconditions, the algorithm leaves the input intact, writes
the 2-word header `(outPtr, R_G.encode.length)` at `hp, hp + 1`, writes `R_G.encode` at `outPtr`
inside `[hp + 2, v)`, and returns `v ≤ hp + T s N` where `R_G` is a cylindrical rendition of
`(G, Ω)` of depth at most `d + 2 * (s / 2) + 6`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-! ## Represented input data and validity -/

/-- Mathematical input of Lemma 8.7 bundled with its flat word-RAM ownership arrays. -/
structure LiftInputData where
  G : Graph
  J : Graph
  base : Graph
  Ω : List ℕ
  R : Finset ℕ
  k : ℕ
  s : ℕ
  d : ℕ
  ports : Fin k → Finset ℕ
  portsList : List (List ℕ)
  P_G : ∀ i : Fin k, Piece (ports i)
  P_J : ∀ i : Fin k, Piece (ports i)
  A_G : EdgeAssembly G base R ports P_G
  A_J : EdgeAssembly J base R ports P_J
  ownerVG : List ℕ
  ownerVJ : List ℕ
  ownerEG : List ℕ
  ownerEJ : List ℕ
  baseJtoG : List ℕ
  R_J : Rendition

namespace LiftInputData

/-- Represented input size `N = G.size + J.size + R_J.encode.length + k`. -/
def inputSize (D : LiftInputData) : ℕ :=
  D.G.size + D.J.size + D.R_J.encode.length + D.k

/-- Consistency of the flat ownership and terminal-list arrays with `D.A_G` and `D.A_J`. -/
def ArraysValid (D : LiftInputData) : Prop :=
  D.portsList.length = D.k ∧
  (∀ i : Fin D.k,
    (D.portsList.getD i.1 []).Nodup ∧
    (D.portsList.getD i.1 []).toFinset = D.ports i) ∧
  D.ownerVG.length = D.G.n ∧
  (∀ v < D.G.n,
    (D.ownerVG.getD v 0 = 0 ↔ v ∈ D.R) ∧
    (∀ i : Fin D.k,
      D.ownerVG.getD v 0 = i.1 + 1 ↔
        v ∉ D.R ∧ ∃ x < (D.P_G i).graph.n, D.A_G.emb i x = v)) ∧
  D.ownerVJ.length = D.J.n ∧
  (∀ v < D.J.n,
    (D.ownerVJ.getD v 0 = 0 ↔ v ∈ D.R) ∧
    (∀ i : Fin D.k,
      D.ownerVJ.getD v 0 = i.1 + 1 ↔
        v ∉ D.R ∧ ∃ x < (D.P_J i).graph.n, D.A_J.emb i x = v)) ∧
  D.ownerEG.length = D.G.m ∧
  (∀ e : Fin D.G.m,
    (D.ownerEG.getD e.1 0 = 0 ↔ ∃ b, D.A_G.baseEdge b = e) ∧
    (∀ i : Fin D.k,
      D.ownerEG.getD e.1 0 = i.1 + 1 ↔ ∃ f, D.A_G.pieceEdge i f = e)) ∧
  D.ownerEJ.length = D.J.m ∧
  (∀ e : Fin D.J.m,
    (D.ownerEJ.getD e.1 0 = 0 ↔ ∃ b, D.A_J.baseEdge b = e) ∧
    (∀ i : Fin D.k,
      D.ownerEJ.getD e.1 0 = i.1 + 1 ↔ ∃ f, D.A_J.pieceEdge i f = e)) ∧
  D.baseJtoG.length = D.J.m ∧
  (∀ b : Fin D.base.m,
    D.baseJtoG.getD (D.A_J.baseEdge b).1 0 = (D.A_G.baseEdge b).1)

/-- Full validity predicate of Lemma 8.7's word-RAM input: all mathematical hypotheses of
Lemma 8.7 together with `ArraysValid`. -/
def IsValid (D : LiftInputData) : Prop :=
  (Society.mk D.G D.Ω).IsValid ∧
  (Society.mk D.J D.Ω).IsValid ∧
  D.Ω.toFinset ⊆ D.R ∧
  (∀ i : Fin D.k, (D.ports i).card ≤ D.s) ∧
  (∀ i : Fin D.k, (D.P_G i).terminalFolio = (D.P_J i).terminalFolio) ∧
  (∀ i : Fin D.k, (D.P_J i).IsCompactPiece) ∧
  ¬ (Society.mk D.J D.Ω).HasOrdinaryRendition ∧
  D.R_J.IsRendition ⟨D.J, D.Ω⟩ ∧
  D.R_J.IsCylindrical ∧
  D.R_J.DepthAtMost ⟨D.J, D.Ω⟩ D.d ∧
  D.ArraysValid

end LiftInputData

/-! ## Memory pointers, word-size preconditions, and separation-logic layout -/

/-- The ten base pointers stored in the input header at `inPtr .. inPtr + 9`. -/
structure LiftPtrs where
  pG : ℕ
  pJ : ℕ
  pΩ : ℕ
  pPorts : ℕ
  pOVG : ℕ
  pOVJ : ℕ
  pOEG : ℕ
  pOEJ : ℕ
  pBase : ℕ
  pRJ : ℕ

/-- The 10-word header list stored at `inPtr`. -/
def LiftPtrs.toList (ptrs : LiftPtrs) : List ℕ :=
  [ptrs.pG, ptrs.pJ, ptrs.pΩ, ptrs.pPorts, ptrs.pOVG, ptrs.pOVJ,
   ptrs.pOEG, ptrs.pOEJ, ptrs.pBase, ptrs.pRJ]

/-- Direct `< 2 ^ w` word-size preconditions for the input header, all ten input arrays, and the
represented input size `D.inputSize`. -/
def LiftPtrs.Fits (w inPtr : ℕ) (D : LiftInputData) (ptrs : LiftPtrs) : Prop :=
  D.inputSize + 2 < 2 ^ w ∧
  inPtr + 10 < 2 ^ w ∧
  ptrs.pG + D.G.encode.length < 2 ^ w ∧
  ptrs.pJ + D.J.encode.length < 2 ^ w ∧
  ptrs.pΩ + (encList D.Ω).length < 2 ^ w ∧
  ptrs.pPorts + (encLists D.portsList).length < 2 ^ w ∧
  ptrs.pOVG + D.G.n < 2 ^ w ∧
  ptrs.pOVJ + D.J.n < 2 ^ w ∧
  ptrs.pOEG + D.G.m < 2 ^ w ∧
  ptrs.pOEJ + D.J.m < 2 ^ w ∧
  ptrs.pBase + D.J.m < 2 ^ w ∧
  ptrs.pRJ + D.R_J.encode.length < 2 ^ w

/-- Separation-logic assertion for the read-only represented input of Lemma 8.7 at `inPtr`. -/
def liftInputAssn (inPtr : ℕ) (ptrs : LiftPtrs) (D : LiftInputData) : Assn :=
  Assn.list inPtr ptrs.toList *
  Assn.list ptrs.pG D.G.encode *
  Assn.list ptrs.pJ D.J.encode *
  Assn.list ptrs.pΩ (encList D.Ω) *
  Assn.list ptrs.pPorts (encLists D.portsList) *
  Assn.list ptrs.pOVG D.ownerVG *
  Assn.list ptrs.pOVJ D.ownerVJ *
  Assn.list ptrs.pOEG D.ownerEG *
  Assn.list ptrs.pOEJ D.ownerEJ *
  Assn.list ptrs.pBase D.baseJtoG *
  Assn.list ptrs.pRJ D.R_J.encode

/-! ## Word-RAM specification `liftSpec` -/

/-- Word-RAM specification of **Lemma 8.7 (`Lift`)** (Section 8).

* **Arguments:** `[D.s, D.d, inPtr, hp]`, where both `s` and `d` are read at run time, `inPtr`
  points to the 10-word input header (`liftInputAssn`), and `hp` is the heap pointer.
* **Precondition:** `D.IsValid`, direct `< 2 ^ w` word-size bounds (`D.s < 2 ^ w`, `D.d < 2 ^ w`,
  `ptrs.Fits w inPtr D`, `hp + T D.s D.inputSize + r < 2 ^ w`), owning `liftInputAssn`,
  `Assn.free hp (T D.s D.inputSize + r)`, and `T D.s D.inputSize` time credits.
* **Postcondition:** returns `v ≤ hp + T D.s D.inputSize`, leaves `liftInputAssn` and
  `Assn.free v r` intact, writes the 2-word header `(outPtr, R_G.encode.length)` at `hp, hp + 1`,
  and writes `R_G.encode` at `outPtr ∈ [hp + 2, v)` where `R_G` satisfies the conclusion of
  Lemma 8.7:
  `R_G.IsRendition ⟨D.G, D.Ω⟩ ∧ R_G.IsCylindrical ∧ R_G.DepthAtMost ⟨D.G, D.Ω⟩ (D.d + 2 * (D.s / 2) + 6)`.
  -/
def liftSpec (w : ℕ) (T : ℕ → ℕ → ℕ) : Spec (LiftInputData × LiftPtrs × ℕ × ℕ × ℕ) where
  pre := fun (D, ptrs, inPtr, hp, r) args =>
    ⌜args = [D.s, D.d, inPtr, hp] ∧
      D.IsValid ∧ D.s < 2 ^ w ∧ D.d < 2 ^ w ∧
      ptrs.Fits w inPtr D ∧
      hp + T D.s D.inputSize + r < 2 ^ w⌝ *
    liftInputAssn inPtr ptrs D *
    Assn.free hp (T D.s D.inputSize + r) *
    $ (T D.s D.inputSize : ℤ)
  post := fun (D, ptrs, inPtr, hp, r) args v =>
    ⨆ (R_G : Rendition) (outPtr : ℕ),
      ⌜args = [D.s, D.d, inPtr, hp] ∧
        R_G.IsRendition ⟨D.G, D.Ω⟩ ∧
        R_G.IsCylindrical ∧
        R_G.DepthAtMost ⟨D.G, D.Ω⟩ (D.d + 2 * (D.s / 2) + 6) ∧
        hp + 2 ≤ outPtr ∧ outPtr + R_G.encode.length ≤ v ∧
        v ≤ hp + T D.s D.inputSize⌝ *
      liftInputAssn inPtr ptrs D *
      (hp ↦ outPtr) * (hp + 1 ↦ R_G.encode.length) *
      Assn.block (hp + 2) (outPtr - (hp + 2)) *
      Assn.list outPtr R_G.encode *
      Assn.block (outPtr + R_G.encode.length) (v - (outPtr + R_G.encode.length)) *
      Assn.free v r

end

public section

end

end MinorDecomp

module

public import MinorDecomp.Lean.DownWLLemma43
public import MinorDecomp.Lean.SmallAdhesionMain
import MinorDecomp.Wram.FastArithHook

/-!
# The specs of Main Lemmas 4.4, 4.5, 4.7 and 4.8

Korhonen's proof of his Theorem 1.2 ("Putting things together") runs Main
Lemmas 4.2 to 4.9 one after the other. This file states four of them as specs of the word RAM, in
the terms of the stored superbranch decomposition (`SBDState`, `sbdAssn`), and states each as a
module contract: one module for all `k`, with a constant `c` in its time bound. The proof of
Theorem 1.2 takes these four contracts as hypotheses.

* **Main Lemma 4.4** (`the:highlevel:upwlalgo`): from a rooted, downwards well-linked,
  `(2^{O(k)}, k)`-unbreakable decomposition with adhesion size at most `2k`, in time
  `2^{O(k²)} ‖G‖`, a decomposition whose internal separations are mixed-`k`-well-linked, where each
  node has at most one side toward it that is not well-linked, whose torsos are
  `(2^{O(k)}, k)`-unbreakable, and with adhesion size at most `2k` (`ml44Spec`).
* **Main Lemma 4.5** (`the:highlevel:makektangleunbreakable`): for integers `s ≥ k ≥ 1`, from the
  output of Main Lemma 4.4 with torsos `(s, k)`-unbreakable, in time `s^{O(k)} ‖G‖`, a
  decomposition with mixed-`k`-well-linked internal separations, `k`-tangle-unbreakable torsos and
  adhesion size at most `2k` (`ml45Spec`). Its output is the input of Main Lemma 4.6 (`SAPre`).
* **Main Lemma 4.7** (`the:highlevel:tunbrtounbr`): for a hypergraph of multiplicity `1` and rank at
  most `2`, from the output of Main Lemma 4.6 (`SADone`), in time `k^{O(k²)} ‖G‖`, a decomposition
  whose internal separations have order `< k` and are doubly well-linked, and whose torsos are
  `(k^{O(k)}, k)`-unbreakable (`ml47Spec`).
* **Main Lemma 4.8** (`the:highlevel:leanimplication`): for a normal hypergraph, from a
  decomposition whose internal separations have order `< k` and are doubly well-linked, and a
  `k`-lean tree decomposition of the primal graph of each torso, in time
  `O((k + rank(G)) ‖G‖ + ∑_t ‖𝒯_t‖)`, a `k`-lean tree decomposition of the primal graph of `G`
  (`ml48Spec`).

## Conventions

The first three are *stages*: they change the store in place (`stageSpec`). The arguments are
`[descP, k, s, capN, sc, R]`: the descriptor of the store, `k`, the unbreakability parameter `s` of
the input, the number `capN` of node slots of the store, and a scratch area of `R` zero words at
`sc`. The scratch area is a tank: each of its words comes with one credit, so that a stage can
set up the work areas of its parts and the tanks of the lemmas it calls (Lemma 10.1, for example,
keeps the words of the tank it is given). It has room for the time bound `B` and for `c` arrays as
long as all the arrays of the store (`capSum`), where `c` is the constant of the time bound. It is
not given back. The room of the store is stated as in the program of Main Lemma 4.3: the input has
room `M` for new entries in each array (`DwCaps`), and the output uses at most `B` of them
(`DwRes`), where `B` is the time bound. A program needs one step for each new entry, so a time
bound is also a bound on the entries.

The time bounds have the shape of the paper with one constant `c`:
`2^{c (k+1)²} (‖G‖ + 1)` for Main Lemma 4.4, `(s + 1)^{c (k+1)} (‖G‖ + 1)` for Main Lemma 4.5, and
`(k + 1)^{c (k+1)²} (‖G‖ + 1)` for Main Lemma 4.7. The output bounds `2^{O(k)}` and `k^{O(k)}` are
`2^{c (k+1)}` and `(k + 1)^{c (k+1)}`, with the same `c`.

Two hypotheses hold where Theorem 1.2 calls these lemmas: the
hypergraph has at least three hyperedges, so that the decomposition has an internal node (as in the
program of Main Lemma 4.3), and `k ≥ 1`. One more condition is about the store only: all its arrays
have `capN` slots (`UniCaps`), so that a program knows their sizes from its argument `capN`.

Main Lemma 4.8 reads, for each internal node `t`, a record `[n_t, vMapP, bagsP, edgesP]` in a table
(`tlTable`): the primal graph of `torso(t)` on the vertices `0, …, n_t - 1`, with vertex `u` standing
for `vMap[u]`, and a `k`-lean tree decomposition `D_t` of it, with `encLists D_t.bags` at `bagsP` and
`encPairs D_t.treeEdges` at `edgesP`, as Main Lemma 4.9 writes them. Its scratch area is a tank
as for the stages, and it writes the encoding of the result at the start of the scratch area.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

namespace SBDState

/-! ## The conditions of the paper on the store -/

/-- **The input of Main Lemma 4.4**: the decomposition stored in `S`,
rooted at `S.root`, is downwards well-linked (the side `ℒ(t⃗p)` of each node `t` toward its parent
`p` is well-linked), `(s, k)`-unbreakable, and has adhesion size at most `2k`. -/
def ML44Pre (G : HGraph ℕ ℕ) (k s : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G, hVA.1.toSBD.adhSize ≤ 2 * k ∧
    (∀ u : S.ActiveNode, u.1 ≠ S.root → G.IsWellLinked (downSide G S u.1)) ∧
    hVA.1.toSBD.IsUnbreakable s k

/-- **The output of Main Lemma 4.4 and the input of Main Lemma 4.5**: the internal separations are
mixed-`k`-well-linked, each node `t` has at most one
neighbour `v` with `ℒ(v⃗t)` not well-linked, the torsos are `(s, k)`-unbreakable, and the adhesion
size is at most `2k`. -/
def MixedOut (G : HGraph ℕ ℕ) (k s : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G,
    (∀ x y : hVA.1.toSBD.ι, hVA.1.toSBD.tree.Adj x y → 2 ≤ hVA.1.toSBD.tree.degree x →
      2 ≤ hVA.1.toSBD.tree.degree y → G.IsMixedKWellLinked k (hVA.1.toSBD.edgeSide x y)) ∧
    (∀ t v₁ v₂ : hVA.1.toSBD.ι, hVA.1.toSBD.tree.Adj v₁ t → hVA.1.toSBD.tree.Adj v₂ t →
      ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₁ t) →
      ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₂ t) → v₁ = v₂) ∧
    hVA.1.toSBD.HasUnbreakableTorsos s k ∧
    hVA.1.toSBD.adhSize ≤ 2 * k

/-- **The internal separations of the output of Main Lemma 4.7 and the input of Main Lemma 4.8**:
each internal separation has order `< k` and is doubly
well-linked. -/
def SmallDWL (G : HGraph ℕ ℕ) (k : ℕ) (S : SBDState) (hVA : S.ValidAdh G) : Prop :=
  ∀ x y : hVA.1.toSBD.ι, hVA.1.toSBD.tree.Adj x y → 2 ≤ hVA.1.toSBD.tree.degree x →
    2 ≤ hVA.1.toSBD.tree.degree y →
      (hVA.1.toSBD.adh x y).card < k ∧ G.IsDoublyWellLinked (hVA.1.toSBD.edgeSide x y)

/-- **The input of Main Lemma 4.7**: `G` has multiplicity `1` and rank
at most `2`, `G` is normal (every vertex lies in at least two hyperedges), and the decomposition is
the output of Main Lemma 4.6 (`SADone`). The proof uses normality, which Korhonen assumes in
general. The hypergraph `H(G)` of Theorem 1.2 is normal. -/
def ML47Pre (G : HGraph ℕ ℕ) (k : ℕ) (S : SBDState) : Prop :=
  G.multiplicity ≤ 1 ∧ G.rank ≤ 2 ∧ G.IsNormal ∧ SADone G k S

/-- **The output of Main Lemma 4.7**: the internal separations have
order `< k` and are doubly well-linked, and the torsos are `(s, k)`-unbreakable. -/
def ML47Post (G : HGraph ℕ ℕ) (k s : ℕ) (S : SBDState) : Prop :=
  ∃ hVA : S.ValidAdh G, SmallDWL G k S hVA ∧ hVA.1.toSBD.HasUnbreakableTorsos s k

end SBDState

open SBDState

/-! ## Stages: specs that change the store in place -/

/-- The input of a stage: the hypergraph `G`, the store `S` with its layout `L`, the parameters
`k` and `s`, the room `M` of the store and the size `R` of the scratch area. -/
structure StageIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  s : ℕ
  S : SBDState
  M : ℕ
  R : ℕ

namespace SBDState

/-- The sum of the capacities of the arrays of the store (all but the scratch array `gMark`).
A stage may need work arrays as long as the arrays of the store, so its scratch area is measured
by this sum. -/
def capSum (S : SBDState) : ℕ :=
  S.capN + S.capTE + S.capA + S.hg.capV + S.hg.capE + S.hg.capI

/-- The capacities do not change in a stage. -/
lemma DwRes.capSum_eq {L : SBDLayout} {w U : ℕ} {S0 S : SBDState} (h : DwRes L w S0 U S) :
    S.capSum = S0.capSum := by
  unfold capSum; rw [h.capN, h.capTE, h.capA, h.capV, h.capE, h.capI]

/-- **Uniform capacities**: every array of the store has `capN` slots (all but `gMark`). The
store does not keep its capacities in memory, so a program learns them from its argument `capN`
under this condition. -/
def UniCaps (S : SBDState) : Prop :=
  S.capTE = S.capN ∧ S.capA = S.capN ∧ S.hg.capV = S.capN ∧ S.hg.capE = S.capN ∧
    S.hg.capI = S.capN

/-- A stage keeps uniform capacities, since it keeps every capacity. -/
lemma DwRes.uniCaps {L : SBDLayout} {w U : ℕ} {S0 S : SBDState} (h : DwRes L w S0 U S)
    (hu : S0.UniCaps) : S.UniCaps := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hu
  exact ⟨by rw [h.capTE, h.capN, h1], by rw [h.capA, h.capN, h2], by rw [h.capV, h.capN, h3],
    by rw [h.capE, h.capN, h4], by rw [h.capI, h.capN, h5]⟩

/-- Under uniform capacities, the sum of the capacities is `6 capN`. -/
lemma UniCaps.capSum_eq {S : SBDState} (hu : S.UniCaps) : S.capSum = 6 * S.capN := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hu
  unfold capSum; rw [h1, h2, h3, h4, h5]; ring

end SBDState

/-- **The spec of a stage**, with input condition `P`, output condition `Q` and time bound `B`.
Pre: `k ≥ 1`, `G` has at least three hyperedges, `P G k s S`, the store fits below `2 ^ w`, its
arrays have `capN` slots each (`UniCaps`), it has room `M ≥ B` (`DwCaps`), and the scratch area
at `sc` is a tank of `R ≥ B + c (capSum + 1)` zero words, each with one credit, so that the stage
can set up its work areas and the tanks of the lemmas it calls.
Post: a store `S'` with `Q G k s S'` in the same arrays, which uses at most `B` new entries of each
(`DwRes`). The scratch area is not given back. -/
def stageSpec (w : ℕ) (P Q : HGraph ℕ ℕ → ℕ → ℕ → SBDState → Prop) (c : ℕ)
    (B : StageIn → ℕ) : Spec StageIn where
  pre := fun x args => ⨆ sc : ℕ,
    ⌜args = [x.L.descP, x.k, x.s, x.S.capN, sc, x.R] ∧ 1 ≤ x.k ∧ 3 ≤ x.G.edges.card ∧
      P x.G x.k x.s x.S ∧ x.L.AddrsOk x.S w ∧ x.S.UniCaps ∧ DwCaps w x.S x.M ∧ B x ≤ x.M ∧
      B x + c * (x.S.capSum + 1) ≤ x.R ∧ sc + x.R < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.tank sc x.R
  post := fun x args r => ⨆ (sc : ℕ) (S' : SBDState),
    ⌜args = [x.L.descP, x.k, x.s, x.S.capN, sc, x.R] ∧ r = 0 ∧ Q x.G x.k x.s S' ∧
      DwRes x.L w x.S (B x) S'⌝ *
    sbdAssn x.L S' * Assn.gc

/-! ## Main Lemma 4.4 -/

/-- The bound `2^{O(k)}` on the torsos of the output of Main Lemma 4.4, with the constant `c`. -/
def ml44S (c k : ℕ) : ℕ := 2 ^ (c * (k + 1))

/-- The time bound `2^{O(k²)} ‖G‖` of Main Lemma 4.4, with the constant `c`. -/
def ml44Bound (c : ℕ) (x : StageIn) : ℕ := 2 ^ (c * (x.k + 1) ^ 2) * (x.G.size + 1)

/-- **Main Lemma 4.4** (`the:highlevel:upwlalgo`), for inputs that are
`(sIn k, k)`-unbreakable: the input is `ML44Pre` with `s = sIn k`, the output is `MixedOut` with the
bound `ml44S c k`, in time `ml44Bound c`. In Theorem 1.2, `sIn` is the bound `dwBound` of the output
of Main Lemma 4.3, which is `2^{O(k)}`. -/
def ml44Spec (w : ℕ) (sIn : ℕ → ℕ) (c : ℕ) : Spec StageIn :=
  stageSpec w (fun G k s S => s = sIn k ∧ ML44Pre G k s S)
    (fun G k _ S => MixedOut G k (ml44S c k) S) c (ml44Bound c)

/-! ## Main Lemma 4.5 -/

/-- The time bound `s^{O(k)} ‖G‖` of Main Lemma 4.5, with the constant `c`. -/
def ml45Bound (c : ℕ) (x : StageIn) : ℕ := (x.s + 1) ^ (c * (x.k + 1)) * (x.G.size + 1)

/-- **Main Lemma 4.5** (`the:highlevel:makektangleunbreakable`): for
`s ≥ k`, from `MixedOut` with torsos `(s, k)`-unbreakable to the input `SAPre` of Main Lemma 4.6
(mixed-`k`-well-linked internal separations, `k`-tangle-unbreakable torsos, adhesion size at most
`2k`), in time `ml45Bound c`. -/
def ml45Spec (w : ℕ) (c : ℕ) : Spec StageIn :=
  stageSpec w (fun G k s S => k ≤ s ∧ MixedOut G k s S) (fun G k _ S => SAPre G k S) c
    (ml45Bound c)

/-! ## Main Lemma 4.7 -/

/-- The bound `k^{O(k)}` on the torsos of the output of Main Lemma 4.7, with the constant `c`. -/
def ml47S (c k : ℕ) : ℕ := (k + 1) ^ (c * (k + 1))

/-- The time bound `k^{O(k²)} ‖G‖` of Main Lemma 4.7, with the constant `c`. -/
def ml47Bound (c : ℕ) (x : StageIn) : ℕ := (x.k + 1) ^ (c * (x.k + 1) ^ 2) * (x.G.size + 1)

/-- **Main Lemma 4.7** (`the:highlevel:tunbrtounbr`): from `ML47Pre`
(multiplicity `1`, rank at most `2`, and the output of Main Lemma 4.6) to `ML47Post` with the bound
`ml47S c k`, in time `ml47Bound c`. -/
def ml47Spec (w : ℕ) (c : ℕ) : Spec StageIn :=
  stageSpec w (fun G k _ S => ML47Pre G k S) (fun G k _ S => ML47Post G k (ml47S c k) S) c
    (ml47Bound c)

/-! ## Main Lemma 4.8 -/

/-- The record of one internal node `t` for Main Lemma 4.8: the primal graph `Pt` of `torso(t)` on
the vertices `0, …, Pt.n - 1`, the names `vMap` of its vertices in `G`, a tree decomposition `D` of
`Pt`, and the addresses of `vMap`, `encLists D.bags` and `encPairs D.treeEdges`. -/
structure TorsoLean where
  Pt : Graph
  vMap : List ℕ
  D : TreeDecomp
  vP : ℕ
  bP : ℕ
  eP : ℕ

/-- The size `|V(Pt)| + ‖D‖ + 1` of a record. -/
def TorsoLean.size (T : TorsoLean) : ℕ := T.Pt.n + T.D.encode.length + 1

/-- The words of a record. -/
def TorsoLean.assn (T : TorsoLean) : Assn :=
  Assn.list T.vP T.vMap * Assn.list T.bP (encLists T.D.bags) *
    Assn.list T.eP (encPairs T.D.treeEdges)

/-- The addresses of a record fit below `2 ^ w`. -/
def TorsoLean.AddrsOk (T : TorsoLean) (w : ℕ) : Prop :=
  T.vP + T.vMap.length < 2 ^ w ∧ T.bP + (encLists T.D.bags).length < 2 ^ w ∧
    T.eP + (encPairs T.D.treeEdges).length < 2 ^ w

/-- **The record of node `t` is right** for the torso `H = torso(t)`: `vMap` is a bijection from
`{0, …, Pt.n - 1}` onto `V(H)`, under which `Pt` is the primal graph of `H`, and `D` is a `k`-lean
tree decomposition of `Pt`. -/
structure TorsoLean.Ok {ι : Type} (H : HGraph ℕ ι) (k : ℕ) (T : TorsoLean) : Prop where
  valid : T.Pt.IsValid
  len : T.vMap.length = T.Pt.n
  image : (Finset.range T.Pt.n).image (fun u => T.vMap.getD u 0) = H.verts
  inj : Set.InjOn (fun u => T.vMap.getD u 0) (Finset.range T.Pt.n)
  adj : ∀ u < T.Pt.n, ∀ v < T.Pt.n,
    T.Pt.adj.Adj u v ↔ H.primalSimple.Adj (T.vMap.getD u 0) (T.vMap.getD v 0)
  lean : T.D.IsLean T.Pt k

namespace SBDState

/-- Node `t` of the store is an active internal node. -/
def IsIntNode (S : SBDState) (t : ℕ) : Prop :=
  S.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = 0

instance (S : SBDState) (t : ℕ) : Decidable (S.IsIntNode t) := by
  unfold IsIntNode; infer_instance

end SBDState

/-- The four words of the record of node `t`, or four zeros if `t` is not an internal node. -/
def tlRow (S : SBDState) (tds : ℕ → TorsoLean) (t : ℕ) : List ℕ :=
  if S.IsIntNode t then [(tds t).Pt.n, (tds t).vP, (tds t).bP, (tds t).eP] else [0, 0, 0, 0]

/-- The table of the records of the nodes `0, …, m - 1`. -/
def tlTable (S : SBDState) (tds : ℕ → TorsoLean) (m : ℕ) : List ℕ :=
  (List.range m).flatMap (tlRow S tds)

/-- The words of the records of the internal nodes among `0, …, m - 1`. -/
def tlAssn (S : SBDState) (tds : ℕ → TorsoLean) : ℕ → Assn
  | 0 => Assn.emp
  | m + 1 => tlAssn S tds m * (if S.IsIntNode m then (tds m).assn else Assn.emp)

/-- The sum of the sizes `‖𝒯_t‖` of the records of the internal nodes among `0, …, m - 1`. -/
def tlSum (S : SBDState) (tds : ℕ → TorsoLean) : ℕ → ℕ
  | 0 => 0
  | m + 1 => tlSum S tds m + (if S.IsIntNode m then (tds m).size else 0)

/-- The input of Main Lemma 4.8: the hypergraph `G`, the graph `PG` with `P(G) = PG`, `k`, the
store, the records of the internal nodes, and the size of the scratch area. -/
structure ML48In where
  G : HGraph ℕ ℕ
  PG : Graph
  L : SBDLayout
  k : ℕ
  S : SBDState
  tds : ℕ → TorsoLean
  R : ℕ

/-- **The input conditions of Main Lemma 4.8**: `G` is normal, `PG` is
the primal graph of `G` on the vertices `0, …, PG.n - 1`, `G` has a vertex, the internal
separations of the stored decomposition have order `< k` and are doubly well-linked, and the
record of every internal node `t` is a `k`-lean tree decomposition of the primal graph of
`torso(t)`. The condition that `G` has a vertex leaves out only hypergraphs whose hyperedges are
all empty; for them one empty bag is the answer, and Theorem 1.2 never makes them. -/
def ML48Pre (G : HGraph ℕ ℕ) (PG : Graph) (k : ℕ) (S : SBDState) (tds : ℕ → TorsoLean) : Prop :=
  G.IsNormal ∧ PG.IsValid ∧ 0 < PG.n ∧ Finset.range PG.n = G.verts ∧ PG.adj = G.primalSimple ∧
    PG.n ≤ S.capVG ∧
    ∃ hVA : S.ValidAdh G, SmallDWL G k S hVA ∧
      ∀ t : S.ActiveNode, 2 ≤ S.activeTree.degree t → (tds t.1).Ok (hVA.1.toSBD.torso t) k

/-- The time bound `O((k + rank(G)) ‖G‖ + ∑_t ‖𝒯_t‖)` of Main Lemma 4.8, with the constant `c`. -/
def ml48Bound (c : ℕ) (x : ML48In) : ℕ :=
  c * ((x.k + x.G.rank + 1) * (x.G.size + 1) + tlSum x.S x.tds x.S.capN)

/-- **Main Lemma 4.8** (`the:highlevel:leanimplication`). Pre:
`k ≥ 1`, at least three hyperedges, `ML48Pre`, the store and the records fit below `2 ^ w`, the
arrays of the store have `capN` slots each (`UniCaps`), the table of the records is at `tP`, and
the scratch area at `sc` is a tank of `R ≥ ml48Bound c + c (capSum + 1)` zero words, each with
one credit.
Post: the store and the records are unchanged, and the encoding of a `k`-lean tree decomposition
`D` of `PG` is at `sc`; the result is its length. The rest of the scratch area is not given
back. -/
def ml48Spec (w : ℕ) (c : ℕ) : Spec ML48In where
  pre := fun x args => ⨆ (tP : ℕ) (sc : ℕ),
    ⌜args = [x.L.descP, x.k, x.S.capN, tP, sc, x.R] ∧ 1 ≤ x.k ∧ 3 ≤ x.G.edges.card ∧
      ML48Pre x.G x.PG x.k x.S x.tds ∧ x.L.AddrsOk x.S w ∧ x.S.UniCaps ∧
      (∀ t < x.S.capN, x.S.IsIntNode t → (x.tds t).AddrsOk w) ∧
      tP + 4 * x.S.capN < 2 ^ w ∧ ml48Bound c x + c * (x.S.capSum + 1) ≤ x.R ∧
      sc + x.R < 2 ^ w⌝ *
    sbdAssn x.L x.S * Assn.list tP (tlTable x.S x.tds x.S.capN) * tlAssn x.S x.tds x.S.capN *
      Assn.tank sc x.R
  post := fun x args r => ⨆ (tP : ℕ) (sc : ℕ) (D : TreeDecomp),
    ⌜args = [x.L.descP, x.k, x.S.capN, tP, sc, x.R] ∧ r = D.encode.length ∧ D.IsLean x.PG x.k ∧
      D.encode.length ≤ x.R⌝ *
    sbdAssn x.L x.S * Assn.list tP (tlTable x.S x.tds x.S.capN) * tlAssn x.S x.tds x.S.capN *
      Assn.list sc D.encode * Assn.gc

/-! ## The four contracts -/

/-- **Main Lemma 4.4 as a module**, for inputs that are `(sIn k, k)`-unbreakable: one module for
all `k`, and a constant `c`, such that the entry meets `ml44Spec` in time `ml44Bound c` in every
program that places the module. -/
def MainLemma44 (sIn : ℕ → ℕ) : Prop :=
  ∃ (c : ℕ) (m : Module String) (entry : String), m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
    ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
      Meets w p (idx entry) ((ml44Spec w sIn c).withCost fun x _ => ml44Bound c x)

/-- **Main Lemma 4.5 as a module.** -/
def MainLemma45 : Prop :=
  ∃ (c : ℕ) (m : Module String) (entry : String), m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
    ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
      Meets w p (idx entry) ((ml45Spec w c).withCost fun x _ => ml45Bound c x)

/-- **Main Lemma 4.7 as a module.** -/
def MainLemma47 : Prop :=
  ∃ (c : ℕ) (m : Module String) (entry : String), m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
    ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
      Meets w p (idx entry) ((ml47Spec w c).withCost fun x _ => ml47Bound c x)

/-- **Main Lemma 4.8 as a module.** -/
def MainLemma48 : Prop :=
  ∃ (c : ℕ) (m : Module String) (entry : String), m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
    ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
      Meets w p (idx entry) ((ml48Spec w c).withCost fun x _ => ml48Bound c x)

end MinorDecomp

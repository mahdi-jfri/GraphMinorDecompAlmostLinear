module

public import MinorDecomp.Nest.DiskSplitHyp
public import MinorDecomp.Nest.CropMath
public import MinorDecomp.Nest.SurfaceWord
public import MinorDecomp.Nest.PathOps
public import MinorDecomp.Wall.Lemma131
public import Mathlib.Computability.Partrec
import MinorDecomp.Wram.FastArithHook

/-!
# The two statements that Lemma 10.1 uses

The proof of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), uses two results in the following form:

* **Lemma 13.1** (`lem:wall-state`), with the clause that the working cylinder is
  a rendition of the part of `G - Z` inside the working disk. The proof of Lemma 10.1 needs this: it
  replaces the working disk by the surface it builds. `Lemma131Out` gives the outputs. The working
  disk is one cell of `R_sph`, its terminals are `Ω_work`, its vertices are `vs_work`, its edges are
  `edges_work`, and every other cell lies outside the working disk. The paper's statement says this
  ("One working disk contains a cylinder"), and the construction of Lemma 13.1 has this shape.
* **Lemma 10.7** (`lem:band-step`), the case of one handle or one crosscap, which
  is the case Lemma 10.1 calls (the planar family and the guards are used only by Lemma 10.8).
  `Lemma107Statement D` states it. `Lemma107Hyp` bundles it with a computable `D`.

The file also defines the notions these statements use: bordered renditions (renditions on a
surface with one boundary face), the outer graph and the closed inner graph at a cycle, radial
paths, radial path linkages (linkages that agree with their radial paths outside a cycle), and the
support of a family at a cycle (Lemma 10.1, and Lemma 10.7).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Bordered renditions -/

namespace Rendition

/-- `R` is a rendition of the subgraph `(V, E)` of `G` with boundary `Ω`, drawn on a surface with
one boundary face, the face of `R.outer`. It is `Rendition.IsRenditionOn` without the condition
that the surface is the sphere: the band part of Lemma 10.7 lives on a disk with a
handle or a crosscap. -/
def IsBorderedRenditionOn (G : Graph) (V E : Set ℕ) (Ω : List ℕ) (R : Rendition) : Prop :=
  R.map.IsValid ∧ (∀ v, R.map.IsNode v → v ∈ V) ∧
  (∃ h : R.outer < R.map.F, R.map.AppearsAround ⟨R.outer, h⟩ Ω) ∧
  (∀ c ∈ R.cells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v ∈ V) ∧
    ∃ h : c.face < R.map.F, R.map.AppearsAround ⟨c.face, h⟩ c.ports) ∧
  (∀ c ∈ R.cells, ∀ (hc : c.face < R.map.F) (ho : R.outer < R.map.F),
    ¬ R.map.SameFace ⟨c.face, hc⟩ ⟨R.outer, ho⟩) ∧
  (∀ i j : Fin R.cells.length, i ≠ j → ∀ (hi : R.cells[i].face < R.map.F)
    (hj : R.cells[j].face < R.map.F),
    ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩) ∧
  (∀ c ∈ R.cells, ∀ j ∈ c.edges, ∃ h : j < G.m, j ∈ E ∧
    (G.edge ⟨j, h⟩).1 ∈ c.verts ∧ (G.edge ⟨j, h⟩).2 ∈ c.verts) ∧
  (∀ j ∈ E, ∃ i : Fin R.cells.length, j ∈ R.cells[i].edges ∧
    ∀ i' : Fin R.cells.length, j ∈ R.cells[i'].edges → i' = i) ∧
  (∀ v ∈ V, R.map.IsNode v ∨ ∃ c ∈ R.cells, v ∈ c.verts) ∧
  (∀ c ∈ R.cells, ∀ v ∈ c.verts, R.map.IsNode v → v ∈ c.ports) ∧
  ∀ i j : Fin R.cells.length, i ≠ j →
    ∀ v ∈ R.cells[i].verts, v ∈ R.cells[j].verts → R.map.IsNode v

/-- `R` is a bordered rendition of `S - Z` on the boundary `S.sites`. -/
def IsBorderedRenditionAfterDelete (S : Society) (Z : Finset ℕ) (R : Rendition) : Prop :=
  R.IsBorderedRenditionOn S.graph {v | v < S.graph.n ∧ v ∉ Z}
    {j | ∃ h : j < S.graph.m, (S.graph.edge ⟨j, h⟩).1 ∉ Z ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z}
    S.sites

end Rendition

/-! ## Cycles and radial paths of a cylinder -/

namespace TracedMap

variable {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
  (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)

/-- The outer graph `O_i` of cycle `i` of a nest. -/
noncomputable def ringOuter (i : Fin s) : Subgraph :=
  T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))

/-- The closed inner graph `I_i ∪ C_i` of cycle `i` of a nest. -/
noncomputable def ringClosedInner (i : Fin s) : Subgraph :=
  T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded i) (hN.avoids_center i)) (C i)

/-- `P` is a list of `K` radial paths of the nest: disjoint orthogonal radial paths whose society
ends appear in this cyclic order. -/
def IsRays (hs : 0 < s) {K : ℕ} (P : Fin K → Path) : Prop :=
  (∀ i, T.IsOrthogonal arcChoice hs
    (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (P i)) ∧
  (∀ i j, i ≠ j → Disjoint {v | v ∈ (P i).verts} {v | v ∈ (P j).verts}) ∧
  CyclicSublist (List.ofFn fun i => (P i).first) S.sites

end TracedMap

/-! ## Linkages on radial paths and their support at a cycle -/

/-- The radial paths selected by a list of pairs of radial path indices: `P a` and `P b` for each
pair `(a, b)`. -/
def selectedRays {K : ℕ} (P : Fin K → Path) (pairs : List (ℕ × ℕ)) : List Path :=
  pairs.flatMap fun q => if h : q.1 < K ∧ q.2 < K then [P ⟨q.1, h.1⟩, P ⟨q.2, h.2⟩] else []

/-- `L` is a linkage on the radial paths `P` with the pairing `pairs` that agrees with its radial
paths on `O` (Section 10): disjoint paths of `S`, path `k` joins the society ends of the radial
paths of the `k`th pair, the paths meet the society only at their ends, and the union of the paths
meets `O` exactly where the union of the selected radial paths does. -/
def IsRayLinkage (S : Society) {K : ℕ} (P : Fin K → Path) (pairs : List (ℕ × ℕ))
    (L : List Path) (O : Subgraph) : Prop :=
  IsPartialMatching K pairs ∧
  RealizesMatching S.graph (List.ofFn fun i => (P i).first) pairs L ∧
  (∀ k < pairs.length, ∀ v ∈ (L.getD k ⟨[], []⟩).inner, v ∉ S.sites) ∧
  IsCoterminal L (selectedRays P pairs) O

/-- The prefix of a radial path `P` through its first vertex on the cycle `C` ("the complete radial
prefix through first contact with that cycle in the original graph"). -/
def firstContactPrefix (P : Path) (C : Cycle) : Path :=
  ⟨P.verts.take (P.verts.findIdx (fun v => decide (v ∈ C.verts)) + 1),
    P.edges.take (P.verts.findIdx (fun v => decide (v ∈ C.verts)))⟩

/-- A family `F` is supported at the cycle `C` with closed inner graph `I`, on the selected radial
paths `Rs` (Lemma 10.1, and Lemma 10.7): every vertex and edge of `F` lies in `I` or on the prefix
of a selected radial path through its first contact with `C`, and every such prefix lies in `F`. -/
def IsSupportedAt (F Rs : List Path) (I : Subgraph) (C : Cycle) : Prop :=
  (∀ v ∈ (unionPaths F).verts,
    v ∈ I.verts ∨ v ∈ (unionPaths (Rs.map (firstContactPrefix · C))).verts) ∧
  (∀ e ∈ (unionPaths F).edges,
    e ∈ I.edges ∨ e ∈ (unionPaths (Rs.map (firstContactPrefix · C))).edges) ∧
  (unionPaths (Rs.map (firstContactPrefix · C))).verts ⊆ (unionPaths F).verts ∧
  (unionPaths (Rs.map (firstContactPrefix · C))).edges ⊆ (unionPaths F).edges

/-- The image of a path under a vertex map and an edge map. -/
def Path.embed (vEmb eEmb : ℕ → ℕ) (P : Path) : Path :=
  ⟨P.verts.map vEmb, P.edges.map eEmb⟩

/-- A child path `f` between the society vertices of the child radial paths `q.1` and `q.2`,
extended to the parent by the legs of these two radial paths (Lemma 10.7): the leg of `q.1`, then
the image of `f`, then the leg of `q.2` backwards. -/
def legExtend (legs : ℕ → Path) (vEmb eEmb : ℕ → ℕ) (f : Path) (q : ℕ × ℕ) : Path :=
  ((legs q.1).append (f.embed vEmb eEmb)).append (legs q.2).reverse

/-! ## Letters -/

/-- The number of path families of a letter: one for a crosscap (`AA`), two for a handle
(`ABA^RB^R`). -/
def letterFamilies : SurfaceLetter → ℕ
  | .crosscap => 1
  | .handle => 2

/-- Path `i` of family `φ` of a width-`r` letter linkage `L` whose pairing is
`surfaceWordPairs [ℓ] r`: family `A` is `L[0 .. r - 1]` and family `B` is `L[r .. 2r - 1]`. -/
def letterPath (L : List Path) (r φ i : ℕ) : Path :=
  L.getD (φ * r + i) ⟨[], []⟩

/-- A radial path index of the child cylinder, read as the parent radial path index of its gap
radial path. -/
def gapIndex {n K : ℕ} (gap : Fin n → Fin K) (k : ℕ) : ℕ :=
  if h : k < n then (gap ⟨k, h⟩).1 else 0

/-- The leg of child radial path `k`, or the empty path for `k ≥ n`. -/
def legAt {n : ℕ} (legs : Fin n → Path) (k : ℕ) : Path :=
  if h : k < n then legs ⟨k, h⟩ else ⟨[], []⟩

/-! ## Lemma 13.1 -/

/-- The conclusion of Lemma 13.1 (`lem:wall-state`, Section 13) for the outputs
`Z`, `R_sph`, `Γ_work_sph`, `f_e`, `f_ext`, the working cylinder `(S_work, R_work, T_work, C_work,
P_work)` with its vertices `vs_work` and edges `edges_work` in `G`, the rows `rows`, and the cell
`i₀` of the working disk. Lemma 13.1 says that such outputs exist. -/
def Lemma131Out (p : ℕ) {G : Graph} {σ hW : ℕ} (hσ : 0 < σ) (W : Wall G hW hW)
    (Z : Finset ℕ) (R_sph : SurfaceRendition)
    (Γ_work_sph : List (Fin R_sph.map.F)) (f_e f_ext : Fin R_sph.map.F)
    (S_work : Society) (R_work : Rendition)
    (hR_work : R_work.IsRendition S_work) (hCyl_work : R_work.IsCylindrical)
    (T_work : TracedMap S_work R_work)
    (vs_work : List ℕ) (edges_work : List (Fin G.m))
    (C_work : Fin σ → Cycle) (hNest : T_work.IsNest hR_work C_work)
    (P_work : Fin σ → Path) (rows : Fin (3 * σ + 4) → Fin hW) (i₀ : Fin R_sph.cells.length) :
    Prop :=
  let Ω_work := Γ_work_sph.filterMap R_sph.map.lab
  let Γ_work : Fin σ → List (Fin T_work.map.F) := fun i =>
    T_work.fullTrace hR_work (hNest.grounded i) (hNest.avoids_center i)
  (∀ v ∈ Z, v < G.n) ∧ Z.card ≤ p.choose 2 ∧
  R_sph.IsRenditionOff G Z ∧ R_sph.map.eulerChar = 2 ∧
  R_sph.map.toMap.IsCycle Γ_work_sph ∧
  ¬ R_sph.map.toMap.SameFaceSide Γ_work_sph f_e f_ext ∧
  (∀ c ∈ R_sph.cells, ∀ hc : c.face < R_sph.map.F,
    R_sph.map.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ → c.IsOrdinary) ∧
  R_work.center = 0 ∧
  vs_work.Nodup ∧ (∀ v ∈ vs_work, v ∈ Finset.range G.n \ Z) ∧
  S_work.graph.n = vs_work.length ∧
  edges_work.Nodup ∧
  S_work.graph.edges =
    edges_work.map (fun e => (vs_work.idxOf (G.edge e).1, vs_work.idxOf (G.edge e).2)) ∧
  S_work.sites = Ω_work.map vs_work.idxOf ∧
  (∀ a b : Fin σ, a ≠ b → Disjoint {v | v ∈ (P_work a).verts} {v | v ∈ (P_work b).verts}) ∧
  (∀ (arcChoice : Fin R_work.cells.length → Bool) (k : Fin σ),
    T_work.IsOrthogonal arcChoice hσ Γ_work C_work (P_work k)) ∧
  (∀ k : Fin σ, (P_work k).last ∈ (R_work.cells[R_work.center]'hCyl_work.1).ports) ∧
  (∀ k : Fin σ, ∃ (a₀ a₁ : Fin σ → ℕ),
    (∀ i : Fin σ, a₀ i ≤ a₁ i ∧ a₁ i < (P_work k).verts.length ∧
      (∀ t : Fin (P_work k).verts.length,
        (P_work k).verts[t] ∈ (C_work i).verts ↔ a₀ i ≤ t.1 ∧ t.1 ≤ a₁ i) ∧
      (∀ t : Fin (P_work k).edges.length,
        (P_work k).edges[t] ∈ (C_work i).edges ↔ a₀ i ≤ t.1 ∧ t.1 < a₁ i)) ∧
    (∀ i j : Fin σ, i < j → a₁ j < a₀ i)) ∧
  (∀ a b : Fin σ, a < b →
    S_work.sites.idxOf (P_work a).first < S_work.sites.idxOf (P_work b).first) ∧
  Function.Injective rows ∧
  (∀ m : Fin (3 * σ + 4),
    ∃ v ∈ Ω_work, v ∈ W.rowVerts (rows m).1 ∧
      ∃ c ∈ R_sph.cells, ∃ hc : c.face < R_sph.map.F,
        R_sph.map.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ ∧
        c.IsOrdinary ∧ v ∈ c.ports) ∧
  -- The working disk is the cell `i₀` of `R_sph`, and its society is `S_work`.
  R_sph.cells[i₀].face = f_e.1 ∧ R_sph.cells[i₀].ports = Ω_work ∧
  (∀ v, v ∈ R_sph.cells[i₀].verts ↔ v ∈ vs_work) ∧
  (∀ j, j ∈ R_sph.cells[i₀].edges ↔ ∃ e ∈ edges_work, e.1 = j) ∧
  ∀ i : Fin R_sph.cells.length, i ≠ i₀ → ∃ hc : R_sph.cells[i].face < R_sph.map.F,
    R_sph.map.toMap.SameFaceSide Γ_work_sph f_ext ⟨R_sph.cells[i].face, hc⟩

/-! ## Lemma 10.7 -/

/-- The conclusion of Lemma 10.7 (`lem:band-step`) for one handle or crosscap,
for the input cylinder `(S, R, T, arcChoice, C, P)`, the restriction cycle `c`, the letter `ℓ` of
width `r` with linkage `L`, the gap radial paths `gap`, and the outputs: the deletions `Z`, the band
`B`, the cycle index `g`, the child cylinder `(S', R', T', arcChoice', C', P')` embedded in `S` by
`e`, the middle paths `sel` and the legs `legs`. `Lemma107Statement` says that such outputs exist.
It covers only one handle or one crosscap, which is the case that Lemma 10.1 calls. -/
def Lemma107Out (D : ℕ → ℕ) (p : ℕ) {n : ℕ} (hn : 10 ≤ n) {S : Society} {R : Rendition}
    (T : TracedMap S R) (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path) (c : ℕ)
    (ℓ : SurfaceLetter) (r : ℕ) (L : List Path) (gap : Fin n → Fin K)
    (Z : Finset ℕ) (B : Rendition) (hBc : B.center < B.cells.length) (g : ℕ)
    (hg : g + 3 * n + 3 < s) (S' : Society)
    (e : SocietyEmbed S' S.graph {v | v ∈ B.cells[B.center].verts}
      {j | j ∈ B.cells[B.center].edges} B.cells[B.center].ports)
    (R' : Rendition) (T' : TracedMap S' R') (hR' : R'.IsRendition S')
    (arcChoice' : Fin R'.cells.length → Bool) (C' : Fin (3 * n) → Cycle)
    (hN' : T'.IsNest hR' C') (P' : Fin n → Path)
    (sel : Fin (letterFamilies ℓ) → Fin n → Fin r) (legs : Fin n → Path) : Prop :=
  -- At most `D` nonsociety deletions.
  Z.card ≤ D p ∧ (∀ z ∈ Z, z < S.graph.n ∧ z ∉ S.sites) ∧
  -- The band: a disk with one handle or crosscap, and one vortex cell `B.center`.
  B.IsBorderedRenditionAfterDelete S Z ∧
  B.map.eulerChar = SurfaceWord.eulerChar [ℓ] ∧
  (B.map.IsOrientable ↔ SurfaceWord.isOrientable [ℓ] = true) ∧
  (∀ i : Fin B.cells.length, i.1 ≠ B.center → B.cells[i].IsOrdinary) ∧
  -- The cycle index `g`.
  c < g ∧ g + 3 * n + 3 ≤ c + D p * n ∧
  -- The cylinder on `D_{3n+2}` with `3n` cycles and the `n` gap radial paths.
  S'.IsValid ∧ R'.IsCylindrical ∧ T'.IsRays hR' arcChoice' hN' (by wr_omega) P' ∧
  -- The middle paths: `n` complete old paths per family.
  (∀ φ, StrictMono (sel φ)) ∧
  (∀ φ t, ∀ v ∈ (letterPath L r φ.1 (sel φ t).1).verts,
    v ∉ Z ∧ v ∉ B.cells[B.center].verts ∧ ∀ k, v ∉ (legs k).verts) ∧
  -- The legs, from the society ends of the gap radial paths to the society vertices of the child
  -- radial paths.
  (∀ k, (legs k).IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} ∧
    (legs k).first = (P (gap k)).first ∧ (legs k).last = e.vEmb (P' k).first) ∧
  ∀ (pairs' : List (ℕ × ℕ)) (F : List Path),
    IsPartialMatching n pairs' →
    RealizesMatching S'.graph (List.ofFn fun k => (P' k).first) pairs' F →
    (∀ k < pairs'.length, ∀ v ∈ (F.getD k ⟨[], []⟩).inner, v ∉ S'.sites) →
    IsSupportedAt F (selectedRays P' pairs')
      (T'.ringClosedInner hR' arcChoice' hN' ⟨3 * n - 1, by wr_omega⟩) (C' ⟨3 * n - 1, by wr_omega⟩) →
    IsRayLinkage S P (pairs'.map fun q => (gapIndex gap q.1, gapIndex gap q.2))
        (List.zipWith (legExtend (legAt legs) e.vEmb e.eEmb) F pairs')
        (T.ringOuter hR arcChoice hN ⟨g + 3 * n + 3, hg⟩) ∧
      ∀ f ∈ List.zipWith (legExtend (legAt legs) e.vEmb e.eEmb) F pairs', ∀ φ t,
        Disjoint {v | v ∈ f.verts} {v | v ∈ (letterPath L r φ.1 (sel φ t).1).verts}

/-- **Lemma 10.7** (`lem:band-step`, Section 10, *Draw strips on a cylinder*), for a
single handle or crosscap, the case that Lemma 10.1 calls.

The input is a `K_p`-minor-free cylinder `(S, R)` with nest `C` and radial paths `P`, a
restriction cycle `c` with `D n` cycles outside it, an integer `n ≥ 10`, and a letter `ℓ` of width
`r ≥ D n`: a linkage `L` on the first `blockCount [ℓ] * r` radial paths with the pairing
`surfaceWordPairs [ℓ] r` (`AA`, or `ABA^RB^R`), agreeing with its radial paths on `O_c` ("its
linkage on fixed radial prefixes at a restriction `C_c`"). The gap radial paths `gap` are `n` radial
paths in order, unused by `L`.

The output:
* at most `D` nonsociety deletions `Z`;
* the band `B`, a rendition of `S - Z` with boundary `S.sites` on the disk with one handle or one
  crosscap (`B.map.eulerChar` and orientability those of `[ℓ]`), whose cells are ordinary except
  the cell `B.center`. That cell is the closed disk of the face cycle `D_{3n+2}` around the one
  opening, with the outstanding graph assigned to it;
* a cycle index `g > c` with `g + 3n + 3 ≤ c + D n`;
* the cylinder on `D_{3n+2}`: the society `S'` of the cell `B.center` (embedded in `S` by `e`), with
  a cylindrical rendition, `3n` cycles `C'` (`D_1, …, D_{3n}`) and the `n` gap radial paths `P'`.
  The orientation of `S'` is the one that keeps the order of the gaps ("Choose the orientation of
  its disk to retain that linear order");
* `n` complete old paths per family, `letterPath L r φ (sel φ t)`, the middle paths. They avoid the
  deletions, the closed `D_{3n+2}` disk and the legs;
* the legs: leg `k` runs in `S` from the society end of gap radial path `k` to the society vertex of
  child radial path `k`. Appending the legs to any child family supported at `D_{3n}` on its
  selected radial paths gives a linkage on the parent gap radial paths (meeting the society only at
  its ends) that agrees with its radial paths on `O_{g+3n+3}` and misses the middle paths.

Lemma 10.1 does not use the level structure of the cycles `D_i`, which the proof
of Lemma 10.7 uses to show the last two items, so this statement leaves it out. This statement
covers only one handle or one crosscap. -/
def Lemma107Statement (D : ℕ → ℕ) : Prop :=
  ∀ {p n : ℕ}, 5 ≤ p → ∀ (hn : 10 ≤ n),
  ∀ {S : Society}, S.IsValid → ¬ (completeGraph p).HasMinor S.graph →
  ∀ {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S), R.IsCylindrical →
  ∀ (arcChoice : Fin R.cells.length → Bool) {s : ℕ} (hs : 0 < s) {C : Fin s → Cycle}
    (hN : T.IsNest hR C) {K : ℕ} (P : Fin K → Path), T.IsRays hR arcChoice hN hs P →
  ∀ (c : Fin s), c.1 + D p * n < s →
  ∀ (ℓ : SurfaceLetter) (r : ℕ), D p * n ≤ r → SurfaceWord.blockCount [ℓ] * r ≤ K →
  ∀ (L : List Path),
    IsRayLinkage S P (surfaceWordPairs [ℓ] r) L (T.ringOuter hR arcChoice hN c) →
  ∀ (gap : Fin n → Fin K), StrictMono gap →
    (∀ k, SurfaceWord.blockCount [ℓ] * r ≤ (gap k).1) →
  ∃ (Z : Finset ℕ) (B : Rendition) (hBc : B.center < B.cells.length) (g : ℕ)
    (hg : g + 3 * n + 3 < s) (S' : Society)
    (e : SocietyEmbed S' S.graph {v | v ∈ B.cells[B.center].verts}
      {j | j ∈ B.cells[B.center].edges} B.cells[B.center].ports)
    (R' : Rendition) (T' : TracedMap S' R') (hR' : R'.IsRendition S')
    (arcChoice' : Fin R'.cells.length → Bool) (C' : Fin (3 * n) → Cycle)
    (hN' : T'.IsNest hR' C') (P' : Fin n → Path)
    (sel : Fin (letterFamilies ℓ) → Fin n → Fin r) (legs : Fin n → Path),
    Lemma107Out D p hn T hR arcChoice hN P c.1 ℓ r L gap Z B hBc g hg S' e R' T' hR' arcChoice'
      C' hN' P' sel legs

/-- Lemma 10.7 for one handle or crosscap with its computable constant `D` ("For `p ≥ 5` compute an
integer `D`"). -/
structure Lemma107Hyp where
  /-- The constant `D(p)` of Lemma 10.7. -/
  D : ℕ → ℕ
  /-- `D` is computable. -/
  D_comp : Computable D
  /-- The statement of Lemma 10.7 with this `D`. -/
  holds : Lemma107Statement D

end

end MinorDecomp

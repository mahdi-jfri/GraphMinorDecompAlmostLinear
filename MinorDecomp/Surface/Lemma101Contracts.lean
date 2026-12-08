module

public import MinorDecomp.Surface.CylEncode
public import MinorDecomp.Surface.Lemma101Hyps
public import MinorDecomp.Drivers.Contracts
import MinorDecomp.Wram.FastArithHook

/-!
# The contracts of the programs of Lemmas 13.1 and 10.7

The program of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), calls the programs of two lemmas:

* **Lemma 13.1** (`lem:wall-state`) opens the wall disk (step 1). Its
  program reads the graph `G` and a labelled wall, and writes the apex set `Z`, the sphere
  rendition `R_sph`, the cell `i₀` of the working disk, and the working cylinder.
  `Lemma131Contract` states this program and the program of its height `Q(p, σ)`.
* **Lemma 10.7** (`lem:band-step`), for one handle or one crosscap, draws the band
  on a hit (step 4). Its program reads the cylinder, the linkage of the letter and
  the gap radial paths, and writes the deletions, the band and the child cylinder.
  `Lemma107Contract` states this program and the program of its constant `D(p)`.

Each cylinder is written by `encodeCylinder` (`MinorDecomp/Surface/CylEncode.lean`). The post of
each program is the statement of the lemma (`Lemma131Out`, `Lemma107Out`) read on the outputs. The
cost is the cost of the paper: "parameter-linear time" for Lemma 13.1 and "linear at fixed
parameters" for Lemma 10.7, that is, a computable function of the parameters times the length of the
input plus one.

The input wall of Lemma 13.1 is written as the labelled walls of the module table: the
height, the branch vertex of each vertex of the elementary wall, and the path of each edge of the
elementary wall (`IsWallWords`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-! ## The input wall of Lemma 13.1 -/

/-- `enc` writes the wall `W` of height `Q` in `G` as words: the height `Q`, the list of branch
vertices with its length first (entry `u` is the branch vertex of the vertex `u` of the elementary
wall), then the number of edge paths and each path (`Path.encode`). Each path is the path of an edge
of the elementary wall, and the path of each edge of the elementary wall is in the list. -/
def IsWallWords {G : Graph} {Q : ℕ} (W : Wall G Q Q) (enc : List ℕ) : Prop :=
  ∃ (vertMap : List ℕ) (edgePaths : List Path),
    enc = Q :: encList vertMap ++ edgePaths.length :: edgePaths.flatMap Path.encode ∧
    (∀ u ∈ elemWallVerts Q Q, vertMap.getD u 0 = W.subdiv.vertMap u) ∧
    (∀ u ∈ elemWallVerts Q Q, ∀ v ∈ elemWallVerts Q Q, (elemWallAdj Q Q).Adj u v →
      W.subdiv.edgePath s(u, v) ∈ edgePaths) ∧
    ∀ P ∈ edgePaths, ∃ u ∈ elemWallVerts Q Q, ∃ v ∈ elemWallVerts Q Q,
      (elemWallAdj Q Q).Adj u v ∧ P = W.subdiv.edgePath s(u, v)

/-! ## The program of Lemma 13.1 -/

/-- The output of the program of Lemma 13.1 as words (`encParts`): the apices `Zl`, the cell `i₀` of
the working disk, the vertices `vs` and the edges `es` of `G` that the vertices and edges of the
working society stand for, the working cylinder `cyl` (`encodeCylinder`), the map of the sphere
rendition `R_sph`, then each cell of `R_sph` (`Cell.encode`). -/
def lemma131Words (Zl : List ℕ) (i₀ : ℕ) (vs es cyl : List ℕ) (R_sph : SurfaceRendition) :
    List ℕ :=
  encParts ([Zl, [i₀], vs, es, cyl, R_sph.map.encode] ++ R_sph.cells.map Cell.encode)

/-- `out` is a correct output of the program of Lemma 13.1 for `p`, `σ` and the wall `W` of `G`: the
words `lemma131Words` of outputs for which the statement of Lemma 13.1 holds (`Lemma131Out`). The
cylinder is written with every cell on the first side (`arcChoice = fun _ => false`), as Lemma 13.1
gives the radial paths for every choice of sides. -/
noncomputable def IsLemma131Answer (G : Graph) (p σ : ℕ) {hW : ℕ} (W : Wall G hW hW)
    (out : List ℕ) : Prop :=
  ∃ (hσ : 0 < σ) (Z : Finset ℕ) (R_sph : SurfaceRendition)
    (Γ_work_sph : List (Fin R_sph.map.F)) (f_e f_ext : Fin R_sph.map.F)
    (S_work : Society) (R_work : Rendition)
    (hR_work : R_work.IsRendition S_work) (hCyl_work : R_work.IsCylindrical)
    (T_work : TracedMap S_work R_work)
    (vs_work : List ℕ) (edges_work : List (Fin G.m))
    (C_work : Fin σ → Cycle) (hNest : T_work.IsNest hR_work C_work)
    (P_work : Fin σ → Path) (rows : Fin (3 * σ + 4) → Fin hW) (i₀ : Fin R_sph.cells.length)
    (Zl : List ℕ),
    Lemma131Out p hσ W Z R_sph Γ_work_sph f_e f_ext S_work R_work hR_work hCyl_work
      T_work vs_work edges_work C_work hNest P_work rows i₀ ∧
    Zl.Nodup ∧ Zl.toFinset = Z ∧
    out = lemma131Words Zl i₀.1 vs_work (edges_work.map Fin.val)
      (encodeCylinder T_work hR_work (fun _ => false) hNest P_work) R_sph

/-- Logical index of `lemma131Spec`: the graph `G`, the numbers `p` and `σ`, the wall `W` of
height `hW` with its words `wallEnc`, and the free memory `rem` left to the caller. -/
structure Lemma131Idx where
  /-- The graph. -/
  G : Graph
  /-- The order of the excluded clique. -/
  p : ℕ
  /-- The number of cycles and radial paths of the working cylinder. -/
  σ : ℕ
  /-- The height of the wall. -/
  hW : ℕ
  /-- The wall. -/
  W : Wall G hW hW
  /-- The wall as words. -/
  wallEnc : List ℕ
  /-- The free memory left to the caller. -/
  rem : ℕ

/-- The time and memory of the program of Lemma 13.1: `c (p, σ)` times the size of the input plus
one ("parameter-linear time"). The size counts the vertices of `G` as well as the words
of `G` and of the wall, since the words of `G` only list its edges. -/
def lemma131Cost (c : ℕ × ℕ → ℕ) (idx : Lemma131Idx) : ℕ :=
  c (idx.p, idx.σ) * (idx.G.n + idx.G.encode.length + idx.wallEnc.length + 1)

/-- Word-RAM specification of the program of Lemma 13.1 (`lem:wall-state`) with
time and memory `lemma131Cost c`.

* **Arguments:** `[p, σ, gPtr, G.encode.length, wPtr, wallEnc.length, hp]`.
* **Precondition:** the hypotheses of Lemma 13.1: `G` is valid, `p ≥ 5`, `σ ≥ 10`, the
  height of `W` is at least `wallStateHeight p σ`, and `K_p` is not a minor of `G`. The words
  `wallEnc` write `W` (`IsWallWords`).
* **Postcondition:** the program writes `(outPtr, out.length)` at `hp, hp + 1` and `out` at
  `outPtr`, where `out` is a correct output (`IsLemma131Answer`). -/
def lemma131Spec (w : ℕ) (c : ℕ × ℕ → ℕ) : Spec Lemma131Idx where
  pre := fun idx args => ⨆ (gPtr : ℕ) (wPtr : ℕ) (hp : ℕ),
    ⌜args = [idx.p, idx.σ, gPtr, idx.G.encode.length, wPtr, idx.wallEnc.length, hp] ∧
      idx.G.IsValid ∧ 5 ≤ idx.p ∧ 10 ≤ idx.σ ∧ wallStateHeight idx.p idx.σ ≤ idx.hW ∧
      ¬ (Wall.completeGraph idx.p).HasMinor idx.G ∧ IsWallWords idx.W idx.wallEnc ∧
      gPtr + idx.G.encode.length < 2 ^ w ∧ wPtr + idx.wallEnc.length < 2 ^ w ∧
      hp + lemma131Cost c idx + idx.rem < 2 ^ w⌝ *
    Assn.list gPtr idx.G.encode * Assn.list wPtr idx.wallEnc *
    Assn.free hp (lemma131Cost c idx + idx.rem) * $ (lemma131Cost c idx : ℤ)
  post := fun idx args v => ⨆ (gPtr : ℕ) (wPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [idx.p, idx.σ, gPtr, idx.G.encode.length, wPtr, idx.wallEnc.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + lemma131Cost c idx ∧
      IsLemma131Answer idx.G idx.p idx.σ idx.W out⌝ *
    Assn.list gPtr idx.G.encode * Assn.list wPtr idx.wallEnc *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) * Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out * Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v idx.rem

/-- Word-RAM specification of the program of the height `Q(p, σ) = wallStateHeight p σ` of
Lemma 13.1 ("compute a height `Q(p, σ)`"), in time and memory `T_Q (p, σ)`.

* **Arguments:** `[p, σ, hp]`, with `p ≥ 5` and `σ ≥ 10`.
* **Postcondition:** the program writes `wallStateHeight p σ` at `hp`. -/
def wallHeightSpec (w : ℕ) (T_Q : ℕ × ℕ → ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (p, σ, rem) args => ⨆ hp : ℕ,
    ⌜args = [p, σ, hp] ∧ 5 ≤ p ∧ 10 ≤ σ ∧ wallStateHeight p σ < 2 ^ w ∧
      hp + T_Q (p, σ) + rem < 2 ^ w⌝ *
    Assn.free hp (T_Q (p, σ) + rem) * $ (T_Q (p, σ) : ℤ)
  post := fun (p, σ, rem) args v => ⨆ hp : ℕ,
    ⌜args = [p, σ, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + T_Q (p, σ)⌝ *
    (hp ↦ wallStateHeight p σ) * Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v rem

/-- **Module contract of the program of Lemma 13.1** (`lem:wall-state`): one
deterministic module, with an entry `entry` that meets `lemma131Spec w c` for a computable `c`
(parameter-linear time), and an entry `heightEntry` that computes the height `Q(p, σ)` in a
computable time `T_Q (p, σ)`. `lemma131Contract` proves it. -/
def Lemma131Contract : Prop :=
  ∃ (c T_Q : ℕ × ℕ → ℕ), Computable c ∧ Computable T_Q ∧
    ∃ (m : Module String) (entry heightEntry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧ heightEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (lemma131Spec w c) ∧
        Meets w p (idx heightEntry) (wallHeightSpec w T_Q)

/-! ## The program of Lemma 10.7 -/

/-- A letter as a word: `0` for a handle, `1` for a crosscap. -/
def SurfaceLetter.code : SurfaceLetter → ℕ
  | .handle => 0
  | .crosscap => 1

/-- The output of the program of Lemma 10.7 as words (`encParts`): the deletions `Zl`, the band `B`
(`Rendition.encode`), the vertex `vEmb u` of `S` for each vertex `u` of the child society, the edge
`eEmb i` of `S` for each edge `i` of the child society, and the child cylinder `cyl`
(`encodeCylinder`). -/
def lemma107Words (Zl : List ℕ) (B : Rendition) (vEmb eEmb cyl : List ℕ) : List ℕ :=
  encParts [Zl, B.encode, vEmb, eEmb, cyl]

/-- Logical index of `lemma107Spec`: the numbers `p` and `n`, the cylinder
`(S, R, T, arcChoice, C, P)` with `s` cycles and `K` radial paths, the restriction cycle `c`, the
letter `ℓ` of width `r` with its linkage `L`, the gap radial paths `gap`, and the free memory `rem`
left to the caller. -/
structure Lemma107Idx where
  /-- The order of the excluded clique. -/
  p : ℕ
  /-- The number of gap radial paths. -/
  n : ℕ
  /-- The society of the cylinder. -/
  S : Society
  /-- The rendition of the cylinder. -/
  R : Rendition
  /-- The traced map of the rendition. -/
  T : TracedMap S R
  /-- `R` is a rendition of `S`. -/
  hR : R.IsRendition S
  /-- The side chosen in each cell with two terminals. -/
  arcChoice : Fin R.cells.length → Bool
  /-- The number of cycles. -/
  s : ℕ
  /-- The cycles. -/
  C : Fin s → Cycle
  /-- The cycles form a nest. -/
  hN : T.IsNest hR C
  /-- The number of radial paths. -/
  K : ℕ
  /-- The radial paths. -/
  P : Fin K → Path
  /-- The restriction cycle. -/
  c : ℕ
  /-- The letter. -/
  ℓ : SurfaceLetter
  /-- The width of the letter. -/
  r : ℕ
  /-- The linkage of the letter. -/
  L : List Path
  /-- The gap radial paths. -/
  gap : Fin n → Fin K
  /-- The free memory left to the caller. -/
  rem : ℕ

/-- The words of the input cylinder of `lemma107Spec`. -/
noncomputable def Lemma107Idx.cylEnc (idx : Lemma107Idx) : List ℕ :=
  encodeCylinder idx.T idx.hR idx.arcChoice idx.hN idx.P

/-- The words of the input linkage of `lemma107Spec` (`Transaction.encode`, as the restriction test
of `par:surface-crop` writes it). -/
def Lemma107Idx.linkEnc (idx : Lemma107Idx) : List ℕ :=
  (Transaction.mk idx.L).encode

/-- The words of the gap radial paths of `lemma107Spec`: the index of each gap radial path. -/
def Lemma107Idx.gapEnc (idx : Lemma107Idx) : List ℕ :=
  List.ofFn fun k => (idx.gap k).1

/-- The time and memory of the program of Lemma 10.7: `c (p, n)` times the length of the input plus
one ("The time is linear at fixed parameters"). -/
noncomputable def lemma107Cost (c : ℕ × ℕ → ℕ) (idx : Lemma107Idx) : ℕ :=
  c (idx.p, idx.n) * (idx.cylEnc.length + idx.linkEnc.length + idx.n + 1)

/-- The hypotheses of `Lemma107Statement` on the index `idx`, for the constant `D`. -/
def Lemma107Pre (D : ℕ → ℕ) (idx : Lemma107Idx) : Prop :=
  5 ≤ idx.p ∧ 10 ≤ idx.n ∧ idx.S.IsValid ∧ ¬ (completeGraph idx.p).HasMinor idx.S.graph ∧
  idx.R.IsCylindrical ∧
  ∃ (hs : 0 < idx.s) (hc : idx.c < idx.s),
    idx.T.IsRays idx.hR idx.arcChoice idx.hN hs idx.P ∧
    idx.c + D idx.p * idx.n < idx.s ∧
    D idx.p * idx.n ≤ idx.r ∧ SurfaceWord.blockCount [idx.ℓ] * idx.r ≤ idx.K ∧
    IsRayLinkage idx.S idx.P (surfaceWordPairs [idx.ℓ] idx.r) idx.L
      (idx.T.ringOuter idx.hR idx.arcChoice idx.hN ⟨idx.c, hc⟩) ∧
    StrictMono idx.gap ∧ ∀ k, SurfaceWord.blockCount [idx.ℓ] * idx.r ≤ (idx.gap k).1

/-- `out` is a correct output of the program of Lemma 10.7 on `idx` for the constant `D`: the words
`lemma107Words` of outputs for which the statement of Lemma 10.7 holds (`Lemma107Out`). -/
noncomputable def IsLemma107Answer (D : ℕ → ℕ) (idx : Lemma107Idx) (out : List ℕ) : Prop :=
  ∃ (hn : 10 ≤ idx.n) (Z : Finset ℕ) (B : Rendition) (hBc : B.center < B.cells.length) (g : ℕ)
    (hg : g + 3 * idx.n + 3 < idx.s) (S' : Society)
    (e : SocietyEmbed S' idx.S.graph {v | v ∈ B.cells[B.center].verts}
      {j | j ∈ B.cells[B.center].edges} B.cells[B.center].ports)
    (R' : Rendition) (T' : TracedMap S' R') (hR' : R'.IsRendition S')
    (arcChoice' : Fin R'.cells.length → Bool) (C' : Fin (3 * idx.n) → Cycle)
    (hN' : T'.IsNest hR' C') (P' : Fin idx.n → Path)
    (sel : Fin (letterFamilies idx.ℓ) → Fin idx.n → Fin idx.r) (legs : Fin idx.n → Path)
    (Zl : List ℕ),
    Lemma107Out D idx.p hn idx.T idx.hR idx.arcChoice idx.hN idx.P idx.c idx.ℓ idx.r idx.L idx.gap
      Z B hBc g hg S' e R' T' hR' arcChoice' C' hN' P' sel legs ∧
    Zl.Nodup ∧ Zl.toFinset = Z ∧
    out = lemma107Words Zl B (List.ofFn fun u : Fin S'.graph.n => e.vEmb u)
      (List.ofFn fun i : Fin S'.graph.m => e.eEmb i) (encodeCylinder T' hR' arcChoice' hN' P')

/-- Word-RAM specification of the program of Lemma 10.7 (`lem:band-step`) for one
handle or one crosscap, for the constant `D`, with time and memory `lemma107Cost c`. It covers only
this case, which is the case that Lemma 10.1 calls.

* **Arguments:** `[p, n, c, ℓ.code, r, cylPtr, cylEnc.length, linkPtr, linkEnc.length, gapPtr,
  hp]`: the cylinder is at `cylPtr`, the linkage at `linkPtr`, and the `n` gap rays at `gapPtr`.
* **Precondition:** the hypotheses of `Lemma107Statement` (`Lemma107Pre`).
* **Postcondition:** the program writes `(outPtr, out.length)` at `hp, hp + 1` and `out` at
  `outPtr`, where `out` is a correct output (`IsLemma107Answer`). -/
noncomputable def lemma107Spec (w : ℕ) (D : ℕ → ℕ) (c : ℕ × ℕ → ℕ) : Spec Lemma107Idx where
  pre := fun idx args => ⨆ (cylPtr : ℕ) (linkPtr : ℕ) (gapPtr : ℕ) (hp : ℕ),
    ⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, cylPtr, idx.cylEnc.length, linkPtr,
        idx.linkEnc.length, gapPtr, hp] ∧
      Lemma107Pre D idx ∧
      cylPtr + idx.cylEnc.length < 2 ^ w ∧ linkPtr + idx.linkEnc.length < 2 ^ w ∧
      gapPtr + idx.n < 2 ^ w ∧ hp + lemma107Cost c idx + idx.rem < 2 ^ w⌝ *
    Assn.list cylPtr idx.cylEnc * Assn.list linkPtr idx.linkEnc * Assn.list gapPtr idx.gapEnc *
    Assn.free hp (lemma107Cost c idx + idx.rem) * $ (lemma107Cost c idx : ℤ)
  post := fun idx args v =>
    ⨆ (cylPtr : ℕ) (linkPtr : ℕ) (gapPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [idx.p, idx.n, idx.c, idx.ℓ.code, idx.r, cylPtr, idx.cylEnc.length, linkPtr,
        idx.linkEnc.length, gapPtr, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + lemma107Cost c idx ∧
      IsLemma107Answer D idx out⌝ *
    Assn.list cylPtr idx.cylEnc * Assn.list linkPtr idx.linkEnc * Assn.list gapPtr idx.gapEnc *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) * Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out * Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v idx.rem

/-- Word-RAM specification of the program of the constant `D(p)` of Lemma 10.7 ("For `p ≥ 5`
compute an integer `D`"), in time and memory `T_D p`.

* **Arguments:** `[p, hp]`, with `p ≥ 5`.
* **Postcondition:** the program writes `D p` at `hp`. -/
def bandConstSpec (w : ℕ) (D T_D : ℕ → ℕ) : Spec (ℕ × ℕ) where
  pre := fun (p, rem) args => ⨆ hp : ℕ,
    ⌜args = [p, hp] ∧ 5 ≤ p ∧ D p < 2 ^ w ∧ hp + T_D p + rem < 2 ^ w⌝ *
    Assn.free hp (T_D p + rem) * $ (T_D p : ℤ)
  post := fun (p, rem) args v => ⨆ hp : ℕ,
    ⌜args = [p, hp] ∧ hp + 1 ≤ v ∧ v ≤ hp + T_D p⌝ *
    (hp ↦ D p) * Assn.block (hp + 1) (v - (hp + 1)) * Assn.free v rem

/-- **Module contract of the program of Lemma 10.7** (`lem:band-step`) for one
handle or one crosscap, for the constant `h107.D` of the statement `h107`: one deterministic module,
with an entry `entry` that meets `lemma107Spec w h107.D c` for a computable `c` (linear time at
fixed parameters), and an entry `constEntry` that computes `D(p)` in a computable time `T_D p`. It
covers only one handle or one crosscap, which is the case that Lemma 10.1 calls. `lemma107Contract`
proves it for `Lemma107Hyp.ofLetters lemma107Letter`. -/
def Lemma107Contract (h107 : Lemma107Hyp) : Prop :=
  ∃ (c : ℕ × ℕ → ℕ) (T_D : ℕ → ℕ), Computable c ∧ Computable T_D ∧
    ∃ (m : Module String) (entry constEntry : String),
      m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧ constEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx entry) (lemma107Spec w h107.D c) ∧
        Meets w p (idx constEntry) (bandConstSpec w h107.D T_D)

end

end MinorDecomp

module

public import MinorDecomp.Wall.Lemma131Exec4BMath
public import MinorDecomp.Wall.Lemma131RunPhase4C
public import MinorDecomp.Wall.Lemma131BudgetProof
public import MinorDecomp.Wall.Lemma131Stage2
import MinorDecomp.Wram.FastArithHook

/-!
# The top of the program of Lemma 13.1: the spec and the spec it asks of stage 4C

The program of Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
runs in stages: it cuts the `Q × Q` wall `W₀` out of the input wall, runs Claim 13.A, and then
stages 2, 3A, 3B, 4A, 4B and 4C (`Wall/Lemma131Exec*.lean`). This file states
what the whole program does (`l131TopSpec`), and what it needs from stage 4C (`l131S4CSpec`).

Stage 4C writes the working cycles `C_work`, the radial paths `P_work` and the marked rows, and its
post holds the statement of Lemma 13.1. The program later writes the words of the cylinder, which
name a traced map `T_work` that it fixes itself. So the statement must hold for every traced map
(`L131WallOutAll`). It also holds three facts about the working disk that the collapse of the
working disk into one cell needs (`L131CollapsePre`).

* `L131WallOutT`: the statement of Lemma 13.1 for one traced map, as in `Lemma131Out` without the
  bounds on `Z` and without the cell `i₀`.
* `L131WallOutAll`: the three facts of the working disk, and `L131WallOutT` for every traced map.
* `L131S4CIn`, `l131S4CSpace`, `l131S4CCost`, `l131S4CSpec`: stage 4C as this program calls it. Its
  post is weaker than the post of `l131Stage4CSpec`: the cycles, the radial paths, the rows and the
  pointers of the output are only said to exist. `l131OutAssn` is its output in memory,
  `L131OutFacts` what it proves about it, and `L131S4CPre` the facts its pre asks.
* `L131TopInput`, `L131TopRes`, `l131TopSpec`: the whole program, with the `20` words of its input.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

@[expose] public section

/-! ## The statement of Lemma 13.1 -/

/-- The statement of Lemma 13.1 for the traced map `T_work`: the clauses of `Lemma131Out` other
than the bounds on `Z` and the cell `i₀` of the working disk. -/
def L131WallOutT {G : Graph} {σ hW : ℕ} (hσ : 0 < σ) (W : Wall G hW hW)
    (Z : Finset ℕ) (R_sph : SurfaceRendition)
    (Γ_work_sph : List (Fin R_sph.map.F)) (f_e f_ext : Fin R_sph.map.F)
    (S_work : Society) (R_work : Rendition)
    (hR_work : R_work.IsRendition S_work) (hCyl_work : R_work.IsCylindrical)
    (T_work : TracedMap S_work R_work)
    (vs_work : List ℕ) (edges_work : List (Fin G.m))
    (C_work : Fin σ → Cycle) (hNest : T_work.IsNest hR_work C_work)
    (P_work : Fin σ → Path) (rows : Fin (3 * σ + 4) → Fin hW) : Prop :=
  let Ω_work := Γ_work_sph.filterMap R_sph.map.lab
  let Γ_work : Fin σ → List (Fin T_work.map.F) := fun i =>
    T_work.fullTrace hR_work (hNest.grounded i) (hNest.avoids_center i)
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
        c.IsOrdinary ∧ v ∈ c.ports)

open Classical in
/-- What stage 4C proves about its outputs. First, three facts about the working disk, which
the collapse of the disk into one cell needs (`L131CollapsePre`): the flags of `Γ_work_sph` are
labelled, and `vs_work` and `edges_work` are the vertices and the edges on the side of `f_e`.
Then the statement of Lemma 13.1 for every traced map of `(S_work, R_work)`. -/
def L131WallOutAll {G : Graph} {σ hW : ℕ} (hσ : 0 < σ) (W : Wall G hW hW)
    (Z : Finset ℕ) (R_sph : SurfaceRendition)
    (Γ_work_sph : List (Fin R_sph.map.F)) (f_e f_ext : Fin R_sph.map.F)
    (S_work : Society) (R_work : Rendition)
    (vs_work : List ℕ) (edges_work : List (Fin G.m))
    (C_work : Fin σ → Cycle) (P_work : Fin σ → Path) (rows : Fin (3 * σ + 4) → Fin hW) :
    Prop :=
  (∀ c ∈ Γ_work_sph, ∃ v, R_sph.map.lab c = some v) ∧
  (∀ v : ℕ, v ∈ vs_work ↔
    v ∈ Finset.range G.n \ Z ∧
      ((∃ z : Fin R_sph.map.F, R_sph.map.lab z = some v ∧
          (R_sph.map.toMap.SameFaceSide Γ_work_sph f_e z ∨
           R_sph.map.toMap.SameFaceSide Γ_work_sph f_e (R_sph.map.t2 z))) ∨
       ∃ c ∈ R_sph.cells, ∃ hc : c.face < R_sph.map.F,
         R_sph.map.toMap.SameFaceSide Γ_work_sph f_e ⟨c.face, hc⟩ ∧ v ∈ c.verts)) ∧
  (∀ e : Fin G.m, e ∈ edges_work ↔
    ∃ c ∈ R_sph.cells, ∃ hc : c.face < R_sph.map.F,
      R_sph.map.toMap.SameFaceSide Γ_work_sph f_e ⟨c.face, hc⟩ ∧ e.1 ∈ c.edges) ∧
  ∃ (hR_work : R_work.IsRendition S_work) (hCyl_work : R_work.IsCylindrical),
    ∀ T_work : TracedMap S_work R_work, ∃ hNest : T_work.IsNest hR_work C_work,
      L131WallOutT hσ W Z R_sph Γ_work_sph f_e f_ext S_work R_work hR_work hCyl_work T_work
        vs_work edges_work C_work hNest P_work rows

/-! ## Stage 4C as this program calls it -/

/-- The input of stage 4C: the state after stage 4B, the pointers of stage 4C and of the header,
and the input wall `W`, with the rows of the chosen subwall inside the rows of `W`. -/
structure L131S4CIn where
  /-- The state after stage 3B. -/
  s : L131Stage3BInput
  /-- The outputs of stage 4A. -/
  o4 : L131Stage4AOut s
  /-- The buffer of stage 4A. -/
  pS4A : ℕ
  /-- The buffer of stage 4B. -/
  pS4B : ℕ
  /-- The buffer of stage 4C. -/
  p4RR : ℕ
  /-- The `23` words of the header. -/
  hp : ℕ
  /-- The height of the input wall. -/
  hW : ℕ
  /-- The input wall. -/
  W : Wall s.u.G hW hW
  /-- The rows of the chosen subwall fit in `W`. -/
  hr0_le : claim13AR0 s.u.p (6 * s.u.σ + 21) s.u.a₀.1 + 2 + (6 * s.u.σ + 21) ≤ hW
  /-- Row `i` of the chosen subwall lies in row `r₀ + i` of `W`. -/
  hr0_sub : ∀ i < 6 * s.u.σ + 21,
    (candSubwallInterior (by have := s.u.hσ; wr_omega : 3 ≤ 6 * s.u.σ + 21) s.u.W₀ s.u.a₀).rowVerts i ⊆
      W.rowVerts (claim13AR0 s.u.p (6 * s.u.σ + 21) s.u.a₀.1 + 2 + i)

/-- The memory of stage 4C. -/
def l131S4CSpace (m σ n : ℕ) : ℕ :=
  l131RunPhase4RingsRadSpace m σ (l131CapCwork σ n) (l131CapP σ n)

/-- The time of stage 4C. -/
def l131S4CCost (m σ n : ℕ) : ℕ :=
  100 + l131RunPhase4RingsRadCost m σ (6 * σ + 21) n + 280 + 260 + 300

/-- The header of the output: the apex set, then the pointer and the length of each of the nine
output arrays (with `f_e` and `f_ext` after `Γ_work_sph`). -/
def l131Header (zCnt pZList pMz pRsph lRsph pGws lGws fe fext pSwork lSwork pRwork lRwork
    pVsW lVsW pEW lEW pCwork lC pPwork lP pRows : ℕ) : List ℕ :=
  [zCnt, pZList, pMz, 1, pRsph, lRsph, pGws, lGws, fe, fext, pSwork, lSwork, pRwork, lRwork,
    pVsW, lVsW, pEW, lEW, pCwork, lC, pPwork, lP, pRows]

/-- The output of stage 4C in memory: the graph, the apex set, the header at `hp` and the nine
output arrays. -/
noncomputable def l131OutAssn (s : L131Stage3BInput) (o4 : L131Stage4AOut s) (hp : ℕ) {hW : ℕ}
    (C_work : Fin s.u.σ → Cycle) (P_work : Fin s.u.σ → Path)
    (rows : Fin (3 * s.u.σ + 4) → Fin hW)
    (pRsph pGws pSwork pRwork pVsW pEW pCwork pPwork pRows : ℕ) : Assn :=
  let u := s.u; let o := s.o
  let encC := encodeCycles (List.ofFn C_work)
  let encP := Transaction.encode ⟨List.ofFn P_work⟩
  let encR := encList (List.ofFn fun m => (rows m).1)
  Assn.list u.pG u.G.encode *
  Assn.list u.pZList u.zList *
  Assn.list u.pMz u.mz *
  Assn.list hp (l131Header u.zCnt u.pZList u.pMz
    pRsph o.R_sph.encode.length pGws o.Γ_work_sph.length o.f_e.1 o.f_ext.1
    pSwork o4.S_work.encode.length pRwork o4.R_work.encode.length
    pVsW o4.vs_work.length pEW o4.edges_work.length
    pCwork encC.length pPwork encP.length pRows) *
  Assn.list pRsph o.R_sph.encode *
  Assn.list pGws (o.Γ_work_sph.map Fin.val) *
  Assn.list pSwork o4.S_work.encode *
  Assn.list pRwork o4.R_work.encode *
  Assn.list pVsW o4.vs_work *
  Assn.list pEW (o4.edges_work.map Fin.val) *
  Assn.list pCwork encC *
  Assn.list pPwork encP *
  Assn.list pRows encR

/-- What stage 4C proves about its output: the nine arrays end below `v`, and their objects
satisfy `L131WallOutAll`. -/
def L131OutFacts (s : L131Stage3BInput) (o4 : L131Stage4AOut s) {hW : ℕ} (W : Wall s.u.G hW hW)
    (C_work : Fin s.u.σ → Cycle) (P_work : Fin s.u.σ → Path)
    (rows : Fin (3 * s.u.σ + 4) → Fin hW)
    (pRsph pGws pSwork pRwork pVsW pEW pCwork pPwork pRows v : ℕ) : Prop :=
  let o := s.o
  pRsph + o.R_sph.encode.length ≤ v ∧ pGws + o.Γ_work_sph.length ≤ v ∧
  pSwork + o4.S_work.encode.length ≤ v ∧ pRwork + o4.R_work.encode.length ≤ v ∧
  pVsW + o4.vs_work.length ≤ v ∧ pEW + o4.edges_work.length ≤ v ∧
  pCwork + (encodeCycles (List.ofFn C_work)).length ≤ v ∧
  pPwork + (Transaction.encode ⟨List.ofFn P_work⟩).length ≤ v ∧
  pRows + (encList (List.ofFn fun m => (rows m).1)).length ≤ v ∧
  L131WallOutAll (by have := s.u.hσ; wr_omega) W s.u.Z o.R_sph o.Γ_work_sph o.f_e o.f_ext
    o4.S_work o4.R_work o4.vs_work o4.edges_work C_work P_work rows

/-- The facts of the input of stage 4C that hold before the call: the facts that the pre of
`l131Stage4CSpec` asks, then the order of the buffers of stages 3B, 4A, 4B and 4C. The order is not
needed by stage 4C. It is used to show that the output arrays end below the returned pointer. -/
def L131S4CPre (w : ℕ) (x : L131S4CIn) : Prop :=
  let s := x.s; let u := s.u; let o := s.o; let o4 := x.o4
  let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length
  let oeLen := u.origE.length
  let h := 6 * u.σ + 21; let lenE := o.Γ_e.length; let lenW := o.Γ_w.length
  let kSph := o.keptSphIdxs.length; let fSph := o.M_sph.F
  1 < 2 ^ w ∧ u.d.Fits w ∧
  u.Z.card = u.zCnt ∧
  (∀ i : Fin u.zCnt, u.zList.getD i.1 0 ∈ u.Z) ∧
  Function.Injective (fun i : Fin u.zCnt => u.zList.getD i.1 0) ∧
  u.pCAHp + 3 < 2 ^ w ∧
  u.d.rInt + 4 * u.σ + 11 < 2 ^ w ∧ 2 * u.σ + 14 < 2 ^ w ∧
  u.pG + u.G.encode.length < 2 ^ w ∧
  u.pBuf + l131Stage2Space u.G.n u.G.m oeLen rLen nC < 2 ^ w ∧
  s.pS3A + l131Stage3ASpace u.G.n h o.T.map.F < 2 ^ w ∧
  s.pS3B + l131Stage3BSpace lenE lenW nC u.G.n u.G.m rLen < 2 ^ w ∧
  x.pS4A + l131Stage4ASpace lenW u.G.n kSph nC fSph < 2 ^ w ∧
  x.pS4B + l131Stage4BSpace u.G.n u.G.m rLen o4.annIdxs.length < 2 ^ w ∧
  x.p4RR + l131S4CSpace u.G.m u.σ u.G.n < 2 ^ w ∧
  x.hp + 23 < 2 ^ w ∧
  s.pS3B + l131Stage3BSpace lenE lenW nC u.G.n u.G.m rLen ≤ x.pS4A ∧
  x.pS4A + l131Stage4ASpace lenW u.G.n kSph nC fSph ≤ x.pS4B ∧
  x.pS4B + l131Stage4BSpace u.G.n u.G.m rLen o4.annIdxs.length ≤ x.p4RR

/-- Word-RAM specification of stage 4C, as the top of the program calls it.

* **Arguments:** `[pCAHp, pS2, pS3A, pS3B, pS4A, pS4B, p4RR, hp]`.
* **Precondition:** the state after stage 4B, `23` free words at `hp` and the memory of stage 4C
  at `p4RR`.
* **Postcondition:** the graph and the apex set stay. The `23` words at `hp` are the header, and
  the nine output arrays are in memory below the returned `p4RR + l131S4CSpace`. Their objects
  satisfy `L131WallOutAll`. -/
def l131S4CSpec (w : ℕ) : Spec L131S4CIn where
  pre := fun x args =>
    let s := x.s; let u := s.u
    ⌜args = [u.pCAHp, u.pBuf, s.pS3A, s.pS3B, x.pS4A, x.pS4B, x.p4RR, x.hp] ∧ L131S4CPre w x⌝ *
    l131Stage4BOutAssn s x.o4 x.pS4A x.pS4B *
    Assn.free x.hp 23 *
    Assn.free x.p4RR (l131S4CSpace u.G.m u.σ u.G.n)
  post := fun x args ret =>
    let s := x.s; let u := s.u
    ⨆ (C_work : Fin u.σ → Cycle) (P_work : Fin u.σ → Path)
      (rows : Fin (3 * u.σ + 4) → Fin x.hW)
      (pRsph : ℕ) (pGws : ℕ) (pSwork : ℕ) (pRwork : ℕ) (pVsW : ℕ) (pEW : ℕ) (pCwork : ℕ)
      (pPwork : ℕ) (pRows : ℕ),
      ⌜args = [u.pCAHp, u.pBuf, s.pS3A, s.pS3B, x.pS4A, x.pS4B, x.p4RR, x.hp] ∧
        ret = x.p4RR + l131S4CSpace u.G.m u.σ u.G.n ∧
        L131OutFacts s x.o4 x.W C_work P_work rows pRsph pGws pSwork pRwork pVsW pEW pCwork
          pPwork pRows ret⌝ *
      l131OutAssn s x.o4 x.hp C_work P_work rows pRsph pGws pSwork pRwork pVsW pEW pCwork pPwork
        pRows

/-! ## The whole program -/

/-- The input of the program of Lemma 13.1: the graph `G`, the numbers `p` and `σ`, the wall `W`
of height `H`, the free memory `rem` left to the caller, the pointer `g` of the words of `G`, the
nine arrays of `W` (`wallReadAssn`), and the start `hp` of the free memory. -/
structure L131TopInput where
  /-- The graph. -/
  G : Graph
  /-- `G` is valid. -/
  hG : G.IsValid
  /-- The order of the excluded clique. -/
  p : ℕ
  /-- `p ≥ 5`. -/
  hp5 : 5 ≤ p
  /-- The number of cycles and radial paths. -/
  σ : ℕ
  /-- `σ ≥ 10`. -/
  hσ : 10 ≤ σ
  /-- The height of the wall. -/
  H : ℕ
  /-- The wall is high enough. -/
  hH : wallStateHeight p σ ≤ H
  /-- The wall. -/
  W : Wall G H H
  /-- The free memory left to the caller. -/
  rem : ℕ
  /-- The words of `G`. -/
  g : ℕ
  /-- The offsets of the vertex lists of the horizontal paths. -/
  oh : ℕ
  /-- The vertex lists of the horizontal paths. -/
  vh : ℕ
  /-- The offsets of the vertex lists of the vertical paths. -/
  ov : ℕ
  /-- The vertex lists of the vertical paths. -/
  vv : ℕ
  /-- The offsets of the edge lists of the horizontal paths. -/
  ohe : ℕ
  /-- The edge lists of the horizontal paths. -/
  hE : ℕ
  /-- The offsets of the edge lists of the vertical paths. -/
  ove : ℕ
  /-- The edge lists of the vertical paths. -/
  vE : ℕ
  /-- The branch vertices. -/
  bt : ℕ
  /-- The start of the free memory. -/
  hp : ℕ

/-- The `20` words of the input: the pointer of `G`, `p`, `σ`, `H`, the height `Q`, the numbers
`t`, `step`, `j₀`, `k` and `l` of Claim 13.A for `h = 6σ + 21`, the nine pointers of the wall, and
`hp`. -/
def L131TopInput.args (x : L131TopInput) : List ℕ :=
  [x.g, x.p, x.σ, x.H, wallStateHeight x.p x.σ, claim13AT x.p, claim13AStep x.p (6 * x.σ + 21),
    claim13AJ0 x.p (6 * x.σ + 21), GM13.theorem_9_3_boundK x.p, GM13.theorem_7_7_boundL x.p,
    x.oh, x.vh, x.ov, x.vv, x.ohe, x.hE, x.ove, x.vE, x.bt, x.hp]

/-- The wall `W` in memory. -/
def L131TopInput.wallAssn (x : L131TopInput) : Assn :=
  wallReadAssn x.oh x.vh x.ohe x.hE x.ov x.vv x.ove x.vE x.bt x.H
    (wallHorizVerts x.W) (wallHorizEdges x.W) (wallVertVerts x.W) (wallVertEdges x.W)
    (wallBranchTable x.W)

/-- The outputs of the program of Lemma 13.1, with the facts it proves about them: the apex set
`Z` (its first `zCnt` words in `zList`), the sphere rendition `R_sph`, the working cylinder, and
the rows. -/
structure L131TopRes (x : L131TopInput) where
  /-- The apex set. -/
  Z : Finset ℕ
  /-- The size of `Z`. -/
  zCnt : ℕ
  /-- The words of `Z`. -/
  zList : List ℕ
  /-- The sphere rendition. -/
  R_sph : SurfaceRendition
  /-- The boundary of the working disk. -/
  Γ_work_sph : List (Fin R_sph.map.F)
  /-- A flag inside the working disk. -/
  f_e : Fin R_sph.map.F
  /-- A flag outside the working disk. -/
  f_ext : Fin R_sph.map.F
  /-- The working society. -/
  S_work : Society
  /-- The working rendition. -/
  R_work : Rendition
  /-- The vertices of `G` of the working society. -/
  vs_work : List ℕ
  /-- The edges of `G` of the working society. -/
  edges_work : List (Fin x.G.m)
  /-- The cycles. -/
  C_work : Fin x.σ → Cycle
  /-- The radial paths. -/
  P_work : Fin x.σ → Path
  /-- The marked rows. -/
  rows : Fin (3 * x.σ + 4) → Fin x.H
  /-- The apices are vertices of `G`. -/
  hZ_lt : ∀ v ∈ Z, v < x.G.n
  /-- `Z` has `zCnt` elements. -/
  hZ_card : Z.card = zCnt
  /-- At most `p choose 2` apices. -/
  hzCnt : zCnt ≤ x.p.choose 2
  /-- The first `zCnt` words of `zList` are in `Z`. -/
  hzList_mem : ∀ i : Fin zCnt, zList.getD i.1 0 ∈ Z
  /-- The first `zCnt` words of `zList` are distinct. -/
  hzList_inj : Function.Injective (fun i : Fin zCnt => zList.getD i.1 0)
  /-- The statement of Lemma 13.1 for every traced map, and the facts of the working disk. -/
  hOut : L131WallOutAll (by have := x.hσ; wr_omega) x.W Z R_sph Γ_work_sph f_e f_ext S_work R_work
    vs_work edges_work C_work P_work rows

/-- The words of the cycles of `r`. -/
def L131TopRes.encC {x : L131TopInput} (r : L131TopRes x) : List ℕ :=
  encodeCycles (List.ofFn r.C_work)

/-- The words of the radial paths of `r`. -/
def L131TopRes.encP {x : L131TopInput} (r : L131TopRes x) : List ℕ :=
  Transaction.encode ⟨List.ofFn r.P_work⟩

/-- The words of the rows of `r`. -/
def L131TopRes.encR {x : L131TopInput} (r : L131TopRes x) : List ℕ :=
  encList (List.ofFn fun m => (r.rows m).1)

/-- The output of the program in memory: the header at `hp` and the ten arrays. -/
def l131TopOutAssn {x : L131TopInput} (r : L131TopRes x)
    (pZList pMz pRsph pGws pSwork pRwork pVsW pEW pCwork pPwork pRows : ℕ) : Assn :=
  Assn.list x.hp (l131Header r.zCnt pZList pMz
    pRsph r.R_sph.encode.length pGws r.Γ_work_sph.length r.f_e.1 r.f_ext.1
    pSwork r.S_work.encode.length pRwork r.R_work.encode.length
    pVsW r.vs_work.length pEW r.edges_work.length
    pCwork r.encC.length pPwork r.encP.length pRows) *
  Assn.list pZList r.zList *
  Assn.list pRsph r.R_sph.encode *
  Assn.list pGws (r.Γ_work_sph.map Fin.val) *
  Assn.list pSwork r.S_work.encode *
  Assn.list pRwork r.R_work.encode *
  Assn.list pVsW r.vs_work *
  Assn.list pEW (r.edges_work.map Fin.val) *
  Assn.list pCwork r.encC *
  Assn.list pPwork r.encP *
  Assn.list pRows r.encR

/-- Word-RAM specification of the program of Lemma 13.1, for the constant `C_disk` of the
program of Claim 13.A.

* **Arguments:** the `20` words `L131TopInput.args`.
* **Precondition:** `K_p` is not a minor of `G`; the words of `G` and the wall are in memory;
  `lemma131Budget C_disk p σ G + rem` free words at `hp`, and as many credits.
* **Postcondition:** the graph and the wall stay; the header and the ten output arrays are in
  memory, below the returned pointer `v ≤ hp + lemma131Budget C_disk p σ G`; their objects
  satisfy the statement of Lemma 13.1 for every traced map (`L131TopRes`); `rem` free words follow
  `v`. -/
def l131TopSpec (w C_disk : ℕ) : Spec L131TopInput where
  pre := fun x args =>
    let H := x.H
    let B := lemma131Budget C_disk x.p x.σ x.G
    ⌜args = [x.g, x.p, x.σ, x.H, wallStateHeight x.p x.σ, claim13AT x.p,
      claim13AStep x.p (6 * x.σ + 21), claim13AJ0 x.p (6 * x.σ + 21),
      GM13.theorem_9_3_boundK x.p, GM13.theorem_7_7_boundL x.p,
      x.oh, x.vh, x.ov, x.vv, x.ohe, x.hE, x.ove, x.vE, x.bt, x.hp] ∧
      ¬ (Wall.completeGraph x.p).HasMinor x.G ∧
      x.g + x.G.encode.length < 2 ^ w ∧
      wallStateHeight x.p x.σ < 2 ^ w ∧ claim13AT x.p < 2 ^ w ∧
      GM13.theorem_7_7_boundL x.p < 2 ^ w ∧
      H * (2 * H) + 2 * H < 2 ^ w ∧
      x.oh + H * (2 * H - 1) + 1 < 2 ^ w ∧
      x.vh + start (wallHorizVerts x.W) (H * (2 * H - 1)) < 2 ^ w ∧
      x.ov + (H - 1) * (2 * H) + 1 < 2 ^ w ∧
      x.vv + start (wallVertVerts x.W) ((H - 1) * (2 * H)) < 2 ^ w ∧
      x.ohe + H * (2 * H - 1) + 1 < 2 ^ w ∧
      x.hE + start (wallHorizEdges x.W) (H * (2 * H - 1)) < 2 ^ w ∧
      x.ove + (H - 1) * (2 * H) + 1 < 2 ^ w ∧
      x.vE + start (wallVertEdges x.W) ((H - 1) * (2 * H)) < 2 ^ w ∧
      x.bt + H * (2 * H) < 2 ^ w ∧
      x.hp + B + x.rem < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list x.g x.G.encode * x.wallAssn *
    Assn.free x.hp (B + x.rem) * $ (B : ℤ)
  post := fun x args v =>
    ⨆ (r : L131TopRes x) (pZList : ℕ) (pMz : ℕ) (pRsph : ℕ) (pGws : ℕ) (pSwork : ℕ) (pRwork : ℕ)
      (pVsW : ℕ) (pEW : ℕ) (pCwork : ℕ) (pPwork : ℕ) (pRows : ℕ),
      ⌜args = [x.g, x.p, x.σ, x.H, wallStateHeight x.p x.σ, claim13AT x.p,
          claim13AStep x.p (6 * x.σ + 21), claim13AJ0 x.p (6 * x.σ + 21),
          GM13.theorem_9_3_boundK x.p, GM13.theorem_7_7_boundL x.p,
          x.oh, x.vh, x.ov, x.vv, x.ohe, x.hE, x.ove, x.vE, x.bt, x.hp] ∧
        v ≤ x.hp + lemma131Budget C_disk x.p x.σ x.G ∧
        pZList + r.zList.length < 2 ^ w ∧ r.zCnt ≤ r.zList.length ∧
        pRsph + r.R_sph.encode.length ≤ v ∧ pGws + r.Γ_work_sph.length ≤ v ∧
        pSwork + r.S_work.encode.length ≤ v ∧ pRwork + r.R_work.encode.length ≤ v ∧
        pVsW + r.vs_work.length ≤ v ∧ pEW + r.edges_work.length ≤ v ∧
        pCwork + r.encC.length ≤ v ∧ pPwork + r.encP.length ≤ v ∧
        pRows + r.encR.length ≤ v⌝ *
      Assn.list x.g x.G.encode * x.wallAssn *
      l131TopOutAssn r pZList pMz pRsph pGws pSwork pRwork pVsW pEW pCwork pPwork pRows *
      Assn.free v x.rem

end

end MinorDecomp.Wall

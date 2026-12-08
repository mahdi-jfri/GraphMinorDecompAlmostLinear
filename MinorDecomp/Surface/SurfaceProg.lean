module

public import MinorDecomp.Surface.StageProg
public import MinorDecomp.Surface.StageOpen
public import MinorDecomp.Surface.BoundsAlgo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The program of Lemma 10.1

The program of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026). Step 1 computes `D = D(p)`, the mesh order `M` of `H`, the number `σ`, and runs Lemma 13.1 on
the wall of height `Q(p, σ)`. Then it opens the wall disk (`surfOpen`) and runs the stages
(`surfStage`) with `C(p, 2)` steps left. The answer is a list `Al` of deletions and a surface
rendition `R` of `G - Al` (`Lemma101Result`), written as `surfaceOutWords Al R`.

* `Lemma101Result`, `lemma101Result_of_out`: the output of Lemma 10.1.
* `startBud`, `startSpec`, `surfStart`, `surfStart_meets`: stage `0` and the stages after it.
* `surfMainBud`, `lemma101Spec`, `surfMain`, `surfMain_meets`: the program of Lemma 10.1.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Stage `0` and the stages after it -/

/-- The output of Lemma 10.1 (`lem:r5g-local`), with the deletions as a list `Al`
without repeats: `Al` is a set of at most `σ` vertices of `G`, `R` is a rendition of `G - Al` with
depth, breadth and Euler genus at most `σ`, with disjoint vortex disks, on a surface in which `H`
does not embed, and `3σ + 4` distinct rows of the wall `W` each meet a terminal of an non-vortex
cell of `R`. -/
def Lemma101Result (H G : Graph) (σ hW : ℕ) (W : Wall G hW hW) (Al : List ℕ)
    (R : SurfaceRendition) : Prop :=
  Al.Nodup ∧ Al.toFinset ⊆ Finset.range G.n ∧ Al.toFinset.card ≤ σ ∧
    R.IsRenditionOff G Al.toFinset ∧ R.DepthAtMost G σ ∧ R.breadth ≤ σ ∧
    2 - R.map.eulerChar ≤ (σ : ℤ) ∧ R.DisjointVortexDisks ∧
    ¬ H.EmbedsIn R.map.eulerChar R.map.IsOrientable ∧
    ∃ rows : Fin (3 * σ + 4) → Fin hW, Function.Injective rows ∧
      ∀ i, ∃ c ∈ R.ordinaryCells, ∃ v ∈ c.ports, v ∈ W.rowVerts (rows i).1

/-- The end of the proof of Lemma 10.1: an output of the last stage, with at most
`bound ≤ σ` deletions and the kept cells `keep`, is an output of Lemma 10.1 when the rows of the
wall meet terminals of cells of `keep` with at most three terminals. -/
theorem lemma101Result_of_out {H G : Graph} {σ hW : ℕ} {W : Wall G hW hW}
    {keep : List (List ℕ × List ℕ × List ℕ)} {bound : ℕ} (hb : bound ≤ σ) {Al : List ℕ}
    {R : SurfaceRendition} (hnd : Al.Nodup) (hout : SurfaceOutWith G H σ bound keep Al.toFinset R)
    (hrows : ∃ rows : Fin (3 * σ + 4) → Fin hW, Function.Injective rows ∧
      ∀ m, ∃ d ∈ keep, d.1.length ≤ 3 ∧ ∃ v ∈ d.1, v ∈ W.rowVerts (rows m).1) :
    Lemma101Result H G σ hW W Al R := by
  obtain ⟨hA, hAcard, hRen, hdepth, hbr, hgen, hdisj, hne, hkeep⟩ := hout
  obtain ⟨rows, hinj, hr⟩ := hrows
  refine ⟨hnd, hA, hAcard.trans hb, hRen, hdepth, hbr, hgen, hdisj, hne, rows, hinj, fun i => ?_⟩
  obtain ⟨d, hd, hd3, v, hv, hvrow⟩ := hr i
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hkeep hd)
  exact ⟨c, SurfaceRendition.mem_ordinaryCells_iff.mpr ⟨hc, hd3⟩, v, hv, hvrow⟩

/-- Logical index of `startSpec`: the graphs `G` and `H`, the number `σ`, the wall `W` of height
`hW`, the words `out` of Lemma 13.1, a bound `N` on their length, and the free memory `rem`. -/
structure StartIdx where
  G : Graph
  H : Graph
  σ : ℕ
  hW : ℕ
  W : Wall G hW hW
  out : List ℕ
  N : ℕ
  rem : ℕ

/-- The time and memory of `surfStart` on words of Lemma 13.1 of length at most `L`: the opening,
then the stage with `C(p, 2)` steps left on words of length at most `openBud L`. -/
noncomputable def startBud (F : SurfFns) (H : Graph) (L : ℕ) : ℕ :=
  openBud L + stageBud F H.n (surfaceMeshBound H.encode) (H.n.choose 2) (openBud L) + 200

/-- Spec of stage `0` and the stages after it (Lemma 10.1): from the words of
Lemma 13.1, write the words of an output of Lemma 10.1 (`Lemma101Result`). -/
noncomputable def startSpec (w : ℕ) (F : SurfFns) : Spec StartIdx where
  pre := fun x args => ⨆ (oP : ℕ) (hp : ℕ),
    ⌜args = [x.H.n.choose 2, x.H.n, surfaceD F.D x.H.n, surfaceMeshBound x.H.encode,
        surfaceSizeFrom F.m x.H.n (surfaceD F.D x.H.n) (surfaceMeshBound x.H.encode)
          (x.H.n.choose 2), oP, hp] ∧ IsLemma131Answer x.G x.H.n x.σ x.W x.out ∧ x.H.IsSimple ∧
      ¬ x.H.EmbedsIn 2 True ∧ ¬ x.H.HasMinor x.G ∧ x.out.length ≤ x.N ∧
      x.σ = surfaceSigma F.m x.H.n (surfaceD F.D x.H.n) (surfaceMeshBound x.H.encode) ∧
      x.σ < 2 ^ w ∧ oP + x.out.length < 2 ^ w ∧ hp + startBud F x.H x.N + x.rem < 2 ^ w⌝ *
    Assn.list oP x.out * Assn.free hp (startBud F x.H x.N + x.rem) *
    $ (startBud F x.H x.N : ℤ)
  post := fun x args v => ⨆ (oP : ℕ) (hp : ℕ) (y : ℕ) (Al : List ℕ) (R : SurfaceRendition),
    ⌜args = [x.H.n.choose 2, x.H.n, surfaceD F.D x.H.n, surfaceMeshBound x.H.encode,
        surfaceSizeFrom F.m x.H.n (surfaceD F.D x.H.n) (surfaceMeshBound x.H.encode)
          (x.H.n.choose 2), oP, hp] ∧ Lemma101Result x.H x.G x.σ x.hW x.W Al R ∧ hp + 2 ≤ y ∧
      y + (surfaceOutWords Al R).length ≤ v ∧ v ≤ hp + startBud F x.H x.N⌝ *
    Assn.list oP x.out * (hp ↦ y) * (hp + 1 ↦ (surfaceOutWords Al R).length) *
    Assn.list y (surfaceOutWords Al R) * Assn.free v x.rem

/-- Stage `0` and the stages after it (Lemma 10.1): open the wall disk at `hp`
(`surfOpen`), run the stage with `k = C(p, 2)` steps left on it (`surfStage`), and copy the place
and the length of its answer to `hp`. -/
wram_def surfStart (openP stageP : ℕ) (k, p, dv, M, z, o, hp) {
  v1 := openP(z, o, hp)
  yw := mem[hp]
  aL := mem[hp + 1]
  rL := mem[hp + 2]
  i0 := mem[hp + 3]
  vL := mem[hp + 4]
  eL := mem[hp + 5]
  cL := mem[hp + 6]
  v := stageP(k, p, dv, M, yw, aL, yw + aL, rL, i0, yw + aL + rL, vL, yw + aL + rL + vL, eL,
    yw + aL + rL + vL + eL, cL, v1)
  oy := mem[v1]
  ol := mem[v1 + 1]
  mem[hp] := oy
  mem[hp + 1] := ol
  return v
}

private theorem free_rem (a R r : ℕ) (h : r ≤ R) :
    Assn.free a R = Assn.free a r * Assn.free (a + r) (R - r) := by
  rw [← Assn.free_add']; congr 1; wr_omega

set_option maxHeartbeats 2000000 in
/-- **Stage `0` and the stages after it** (Lemma 10.1): `surfStart` meets
`startSpec`. -/
theorem surfStart_meets {w : ℕ} {prog : Program} {f openP stageP : ℕ} {F : SurfFns}
    (hproc : prog.procs[f]? = some (surfStart openP stageP))
    (hopen : Meets w prog openP (openSpec w))
    (hstage : Meets w prog stageP (surfStageSpec w F)) :
    Meets w prog f (startSpec w F) := by
  sep_enter ⟨G, H, σ, hW, W, out, N, rem⟩ with hans hHs hnp hHG hN hσ hσw hoP hhp
  have hp5 := five_le_n_of_not_planar hHs hnp
  obtain ⟨M, hM⟩ : ∃ M, surfaceMeshBound H.encode = M := ⟨_, rfl⟩
  obtain ⟨dd, hdd⟩ : ∃ d, surfaceD F.D H.n = d := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s, surfaceSizeFrom F.m H.n dd M (H.n.choose 2) = s := ⟨_, rfl⟩
  have hrings := le_surfaceSigma_rings F.m H.n dd M
  have hap := le_surfaceSigma_apices F.m H.n dd M
  have h10 := ten_le_surfaceSigma F.m H.n dd M
  have hs10 := max_le_surfaceSizeFrom F.m H.n dd M (H.n.choose 2)
  simp only [surfaceSize, Nat.sub_zero] at hrings hap
  rw [hdd, hM] at hσ ⊢
  rw [hs₀] at hrings hap hs10 ⊢
  obtain ⟨SB, hSB⟩ : ∃ b, stageBud F H.n M (H.n.choose 2) (openBud N) = b := ⟨_, rfl⟩
  have hbud : startBud F H N = openBud N + SB + 200 := by
    rw [startBud, hM, hSB]
  have hON : openBud N = 400 * N + 1000 := rfl
  have hOL : openBud out.length = 400 * out.length + 1000 := rfl
  rw [hbud] at hhp ⊢
  sep_apply (show Assn.free hp (openBud N + SB + 200 + rem) =
      Assn.free hp (openBud out.length + (openBud N - openBud out.length + SB + rem + 200)) by
    congr 1; wr_omega)
  have hσ10 : 10 ≤ σ := by wr_omega
  have hsσ : s₀ < σ := by wr_omega
  sep_step from (⟨G, H.n, σ, hW, W, M, s₀, out,
    openBud N - openBud out.length + SB + rem + 200⟩ : OpenIdx)
  -- the header of stage `0`
  sep_step
  sep_step
  sep_step
  try subst hrL
  sep_step
  try subst hi0
  sep_step
  try subst hvL
  sep_step
  try subst heL
  sep_step
  try subst hcL
  subst hv1
  sep_apply (show Assn.list y (stageWords Al St.R.words St.emb.vList St.emb.eList
      St.cylWords) = Assn.list y Al * (Assn.list (y + Al.length) St.R.words *
      (Assn.list (y + Al.length + St.R.words.length) St.emb.vList *
      (Assn.list (y + Al.length + St.R.words.length + St.emb.vList.length) St.emb.eList *
      Assn.list (y + Al.length + St.R.words.length + St.emb.vList.length +
        St.emb.eList.length) St.cylWords))) by
    simp only [stageWords, Assn.list_append, Nat.add_assoc])
  have hswl : (stageWords Al St.R.words St.emb.vList St.emb.eList St.cylWords).length =
      Al.length + St.R.words.length + St.emb.vList.length + St.emb.eList.length +
        St.cylWords.length := by simp [stageWords]; wr_omega
  -- the stages
  obtain ⟨R0, hR0⟩ : ∃ r, r = openBud N - openBud out.length + rem + 200 := ⟨_, rfl⟩
  sep_apply (show Assn.free (y + (stageWords Al St.R.words St.emb.vList St.emb.eList
      St.cylWords).length) (openBud N - openBud out.length + SB + rem + 200) =
      Assn.free (y + (stageWords Al St.R.words St.emb.vList St.emb.eList St.cylWords).length)
        (stageBud F H.n M (H.n.choose 2) (openBud N) + R0) by
    rw [hSB, show openBud N - openBud out.length + SB + rem + 200 = SB + R0 by wr_omega])
  have hhyp : StageHyps F WD t0 M 0 s₀ (G := G) H (H.n.choose 2) :=
    ⟨hHs, hnp, hHG, h_4, hM.symm, by wr_omega, by rw [hdd]; wr_omega, by wr_omega, by rw [hdd, hs₀]⟩
  have hNs : (stageWords Al St.R.words St.emb.vList St.emb.eList St.cylWords).length ≤
      openBud N := by wr_omega
  have hsw : s₀ < 2 ^ w := by wr_omega
  have hfitS : y + (stageWords Al St.R.words St.emb.vList St.emb.eList St.cylWords).length +
      stageBud F H.n M (H.n.choose 2) (openBud N) + R0 < 2 ^ w := by rw [hSB]; wr_omega
  sep_step from (⟨G, σ, WD, t0, M, keep, 0, s₀, H.n.choose 2, St, Al, H, H.n.choose 2,
    openBud N, R0⟩ : StageIdx)
  have hout := ‹SurfaceOutWith _ _ _ _ _ _ _›
  have hres : Lemma101Result H G σ hW W Al' R :=
    lemma101Result_of_out (by rw [hdd, hs₀]; wr_omega) ‹Al'.Nodup› hout h_5
  have hyv := ‹y_1 + (surfaceOutWords Al' R).length ≤ v›
  have hy2 : hp + 2 ≤ y_1 := by wr_omega
  have hvb : v ≤ hp + startBud F H N := by rw [hbud]; wr_omega
  clear * - hres hy2 hyv hvb hSB hON hOL hN hbud hR0 hdd hM hs₀
  sep_apply (free_rem v R0 rem (by wr_omega))
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step

/-! ## The program of Lemma 10.1 -/

/-- Logical index of `lemma101Spec`: the graph `H`, the graph `G` with the wall `W` of height `hW`
and its words `wallEnc`, and the free memory `rem`. -/
structure SurfIdx where
  H : Graph
  G : Graph
  hW : ℕ
  W : Wall G hW hW
  wallEnc : List ℕ
  rem : ℕ

/-- The time and memory of the program of Lemma 13.1 in the program of Lemma 10.1, for the graph
`H` and an input of size `L`: the number of vertices of `G` plus the length of the words of `G`
and of the wall. -/
noncomputable def surfC1Cost (F : SurfFns) (c1 : ℕ × ℕ → ℕ) (H : Graph) (L : ℕ) : ℕ :=
  c1 (H.n, surfaceSigma F.m H.n (surfaceD F.D H.n) (surfaceMeshBound H.encode)) * (L + 1)

/-- The time and memory of the program of Lemma 10.1 for the graph `H` and an input of size `L`
(the number of vertices of `G` plus the length of the words of `G` and of the wall): the step 1
values `D`, `M` and `σ`, Lemma 13.1, the size `s₀`, and the stages (`startBud`). -/
noncomputable def surfMainBud (F : SurfFns) (T_D : ℕ → ℕ) (c1 : ℕ × ℕ → ℕ) (H : Graph)
    (L : ℕ) : ℕ :=
  2 * T_D H.n + 2 * (meshOrderCost H + 201 + meshOrderSpace H) +
    surfSigmaTime F.m F.T_m H.n (surfaceD F.D H.n) (surfaceMeshBound H.encode) +
    surfSigmaSpace F.m F.T_m H.n (surfaceD F.D H.n) (surfaceMeshBound H.encode) +
    2 * surfC1Cost F c1 H L +
    surfSizeTime F.m F.T_m H.n (surfaceD F.D H.n) (surfaceMeshBound H.encode) (H.n.choose 2) +
    surfSizeSpace F.m F.T_m H.n (surfaceD F.D H.n) (surfaceMeshBound H.encode) (H.n.choose 2) +
    2 * startBud F H (surfC1Cost F c1 H L) + 300

/-- Word-RAM specification of the program of Lemma 10.1 (`lem:r5g-local`).

* **Arguments:** `[a, H.encode.length, j, G.encode.length, wp, wallEnc.length, h]`.
* **Precondition:** `H` is simple and does not embed in the sphere, `G` is a graph without an `H`
  minor, and `W` is a wall of `G` of height `Q = lemma101Height` written as `wallEnc`.
* **Postcondition:** the program writes `(y, out.length)` at `h, h + 1` and the words
  `out = surfaceOutWords Al R` at `y`, where `Al` and `R` are an output of Lemma 10.1 for `σ =
  lemma101Sigma` (`Lemma101Result`). -/
noncomputable def lemma101Spec (w : ℕ) (F : SurfFns) (T_D : ℕ → ℕ) (c1 : ℕ × ℕ → ℕ) :
    Spec SurfIdx where
  pre := fun x args => ⨆ (a : ℕ) (j : ℕ) (wp : ℕ) (h : ℕ),
    ⌜args = [a, x.H.encode.length, j, x.G.encode.length, wp, x.wallEnc.length, h] ∧
      x.H.IsSimple ∧ ¬ x.H.EmbedsIn 2 True ∧ x.G.IsValid ∧ ¬ x.H.HasMinor x.G ∧
      x.hW = lemma101Height F.m F.D x.H.encode ∧ IsWallWords x.W x.wallEnc ∧
      lemma101Sigma F.m F.D x.H.encode < 2 ^ w ∧ 22 < 2 ^ w ∧
      a + x.H.encode.length < 2 ^ w ∧ j + x.G.encode.length < 2 ^ w ∧
      wp + x.wallEnc.length < 2 ^ w ∧
      h + surfMainBud F T_D c1 x.H (x.G.n + x.G.encode.length + x.wallEnc.length) + x.rem < 2 ^ w⌝ *
    Assn.list a x.H.encode * Assn.list j x.G.encode * Assn.list wp x.wallEnc *
    Assn.free h (surfMainBud F T_D c1 x.H (x.G.n + x.G.encode.length + x.wallEnc.length) + x.rem) *
    $ (surfMainBud F T_D c1 x.H (x.G.n + x.G.encode.length + x.wallEnc.length) : ℤ)
  post := fun x args v => ⨆ (a : ℕ) (j : ℕ) (wp : ℕ) (h : ℕ) (y : ℕ) (Al : List ℕ)
      (R : SurfaceRendition),
    ⌜args = [a, x.H.encode.length, j, x.G.encode.length, wp, x.wallEnc.length, h] ∧
      Lemma101Result x.H x.G (lemma101Sigma F.m F.D x.H.encode) x.hW x.W Al R ∧ h + 2 ≤ y ∧
      y + (surfaceOutWords Al R).length ≤ v ∧
      v ≤ h + surfMainBud F T_D c1 x.H (x.G.n + x.G.encode.length + x.wallEnc.length)⌝ *
    Assn.list a x.H.encode * Assn.list j x.G.encode * Assn.list wp x.wallEnc *
    (h ↦ y) * (h + 1 ↦ (surfaceOutWords Al R).length) * Assn.list y (surfaceOutWords Al R) *
    Assn.free v x.rem

/-- The program of Lemma 10.1 (`lem:r5g-local`). Step 1 computes `p = |V(H)|`,
`D = max (D(p), 1)`, the mesh order `M` of Lemma 10.9 and `σ`. The program of
Lemma 13.1 opens the wall. Then it computes the size `s₀` of stage `0` and runs the
stages (`surfStart`), and copies the place and the length of the answer to `h`.
Here `x + (y - x)` is `max x y`. -/
wram_def surfMain (dP meshP sigmaP c1P sizeP startP : ℕ) (a, len, j, jl, wp, wl, h) {
  p := mem[a]
  v1 := dP(p, h + 2)
  d0 := mem[h + 2]
  dv := d0 + (1 - d0)
  v2 := meshP(a, v1)
  mo := mem[v1]
  v3 := sigmaP(p, dv, mo, v2)
  sg := mem[v2]
  v4 := c1P(p, sg, j, jl, wp, wl, v3)
  o := mem[v3]
  ch := p * (p - 1) / 2
  v5 := sizeP(p, dv, mo, ch, v4)
  z := mem[v4]
  v := startP(ch, p, dv, mo, z, o, v5)
  y := mem[v5]
  yl := mem[v5 + 1]
  mem[h] := y
  mem[h + 1] := yl
  return v
}

local instance {a n : ℕ} : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

set_option maxHeartbeats 2000000 in
/-- **The program of Lemma 10.1** (`lem:r5g-local`): `surfMain` meets
`lemma101Spec` when its callees meet their specs. -/
theorem surfMain_meets {w : ℕ} {prog : Program} {f dP meshP sigmaP c1P sizeP startP : ℕ}
    {F : SurfFns} {T_D : ℕ → ℕ} {c1 : ℕ × ℕ → ℕ}
    (hproc : prog.procs[f]? = some (surfMain dP meshP sigmaP c1P sizeP startP))
    (hD : Meets w prog dP (bandConstSpec w F.D T_D))
    (hMesh : Meets w prog meshP (meshOrderAtSpec w))
    (hSig : Meets w prog sigmaP (surfSigmaSpec w F.m F.T_m))
    (hC1 : Meets w prog c1P (lemma131Spec w c1))
    (hSize : Meets w prog sizeP (surfSizeSpec w F.m F.T_m))
    (hStart : Meets w prog startP (startSpec w F)) :
    Meets w prog f (lemma101Spec w F T_D c1) := by
  sep_enter ⟨H, G, hW, W, wallEnc, rem⟩ with hHs hnp hG hHG hQ hWW hσw hw22 ha hj hwp hhm
  have hp5 := five_le_n_of_not_planar hHs hnp
  have hKp := not_completeGraph_hasMinor hHs hHG
  have hKpW : ¬ (Wall.completeGraph H.n).HasMinor G := by
    rw [← completeGraph_eq_wallCompleteGraph]; exact hKp
  have hlen2 : 2 ≤ H.encode.length := by rw [graph_encode_length]; wr_omega
  have hH0 : H.encode[0]'(by wr_omega) = H.n := rfl
  have hhead : H.encode.headD 0 = H.n := rfl
  obtain ⟨M, hM⟩ : ∃ M, surfaceMeshBound H.encode = M := ⟨_, rfl⟩
  obtain ⟨dd, hdd⟩ : ∃ d, surfaceD F.D H.n = d := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ s, surfaceSigma F.m H.n dd M = s := ⟨_, rfl⟩
  have hσdef : lemma101Sigma F.m F.D H.encode = σ := by
    rw [← hσ, ← hM, ← hdd]; rfl
  have hQdef : lemma101Height F.m F.D H.encode = surfaceHeight wallStateHeight H.n σ := by
    rw [← hσdef]; rfl
  rw [hσdef] at hσw
  rw [hQdef] at hQ
  have hQc := le_surfaceHeight_wall wallStateHeight H.n σ
  have hσ10 : 10 ≤ σ := by rw [← hσ]; exact ten_le_surfaceSigma _ _ _ _
  have hσD := le_surfaceSigma_apices F.m H.n dd M
  rw [hσ] at hσD
  have hC10 : 10 ≤ H.n.choose 2 := Nat.choose_le_choose 2 hp5
  have hDle : dd ≤ H.n.choose 2 * dd := Nat.le_mul_of_pos_left _ (by wr_omega)
  have hdd' : dd = F.D H.n + (1 - F.D H.n) := by rw [← hdd]; show max _ 1 = _; wr_omega
  have hDw : F.D H.n < 2 ^ w := by wr_omega
  have hch : H.n * (H.n - 1) / 2 = H.n.choose 2 := (Nat.choose_two_right H.n).symm
  have hs₀ := max_le_surfaceSizeFrom F.m H.n dd M (H.n.choose 2)
  have hrings := le_surfaceSigma_rings F.m H.n dd M
  simp only [surfaceSize, Nat.sub_zero] at hσD hrings
  rw [hσ] at hrings
  -- the budget
  obtain ⟨C1, hC1c⟩ : ∃ c, surfC1Cost F c1 H (G.n + G.encode.length + wallEnc.length) = c :=
    ⟨_, rfl⟩
  have hC1e : C1 = lemma131Cost c1 ⟨G, H.n, σ, hW, W, wallEnc, 0⟩ := by
    rw [← hC1c, surfC1Cost, lemma131Cost, hdd, hM, hσ]
  obtain ⟨SB, hSB⟩ : ∃ b, startBud F H C1 = b := ⟨_, rfl⟩
  obtain ⟨bud, hbud⟩ : ∃ b, surfMainBud F T_D c1 H (G.n + G.encode.length + wallEnc.length) = b :=
    ⟨_, rfl⟩
  have hbudE : bud = 2 * T_D H.n + 2 * (meshOrderCost H + 201 + meshOrderSpace H) +
      surfSigmaTime F.m F.T_m H.n dd M + surfSigmaSpace F.m F.T_m H.n dd M + 2 * C1 +
      surfSizeTime F.m F.T_m H.n dd M (H.n.choose 2) +
      surfSizeSpace F.m F.T_m H.n dd M (H.n.choose 2) + 2 * SB + 300 := by
    rw [← hbud, surfMainBud, hdd, hM, hC1c, hSB]
  rw [hbud] at hhm ⊢
  have hfree : Assn.free h (bud + rem) = (h ↦ 0) * ((h + 1 ↦ 0) *
      Assn.free (h + 2) (T_D H.n + (bud + rem - 2 - T_D H.n))) := by
    conv_lhs => rw [show bud + rem = (T_D H.n + (bud + rem - 2 - T_D H.n)) + 1 + 1 by wr_omega]
    rw [Assn.free_succ, Assn.free_succ]
  sep_apply hfree
  sep_step
  have hp0 := ‹p = _›.trans hH0
  subst hp0
  -- the constant `D` of Lemma 10.7
  sep_step from (H.n, bud + rem - 2 - T_D H.n)
  sep_step
  subst ‹d0 = _›
  sep_step
  have hdvE : dd = dv := (‹dv = _›.trans hdd'.symm).symm
  subst hdvE
  -- the mesh order
  sep_apply (show Assn.free v1 (bud + rem - 2 - T_D H.n) = Assn.free v1 (meshOrderSpace H + 2 +
      (bud + rem - 2 - T_D H.n - (meshOrderSpace H + 2))) by
    rw [show meshOrderSpace H + 2 + (bud + rem - 2 - T_D H.n - (meshOrderSpace H + 2)) =
      bud + rem - 2 - T_D H.n by wr_omega])
  sep_step from (H, bud + rem - 2 - T_D H.n - (meshOrderSpace H + 2))
  sep_step
  have hmo : M = mo := (‹mo = _›.trans hM).symm
  subst hmo
  -- `σ`
  obtain ⟨R3, hR3⟩ : ∃ r, r = bud + rem - 2 - T_D H.n - (meshOrderSpace H + 2) -
      surfSigmaSpace F.m F.T_m H.n dd M := ⟨_, rfl⟩
  sep_apply (show Assn.free v2 (bud + rem - 2 - T_D H.n - (meshOrderSpace H + 2)) =
      Assn.free v2 (surfSigmaSpace F.m F.T_m H.n dd M + R3) by
    rw [show surfSigmaSpace F.m F.T_m H.n dd M + R3 =
      bud + rem - 2 - T_D H.n - (meshOrderSpace H + 2) by wr_omega])
  have hσw' : surfaceSigma F.m H.n dd M < 2 ^ w := by rw [hσ]; exact hσw
  have hsgw : v2 + surfSigmaSpace F.m F.T_m H.n dd M + R3 < 2 ^ w := by wr_omega
  sep_step from (H.n, dd, M, R3)
  sep_step
  have hsg : σ = sg := (‹sg = _›.trans hσ).symm
  subst hsg
  -- Lemma 13.1
  obtain ⟨R4, hR4⟩ : ∃ r, r = R3 - C1 := ⟨_, rfl⟩
  have hC1r : ∀ r, lemma131Cost c1 ⟨G, H.n, σ, hW, W, wallEnc, r⟩ = C1 := fun _ => hC1e.symm
  sep_apply (show Assn.free v3 R3 =
      Assn.free v3 (lemma131Cost c1 ⟨G, H.n, σ, hW, W, wallEnc, R4⟩ + R4) by
    rw [hC1r, show C1 + R4 = R3 by wr_omega])
  have hQle : wallStateHeight H.n σ ≤ hW := by rw [hQ]; exact hQc
  have hc1w : v3 + lemma131Cost c1 ⟨G, H.n, σ, hW, W, wallEnc, R4⟩ + R4 < 2 ^ w := by
    rw [hC1r]; wr_omega
  have hc1i : ((lemma131Cost c1 ⟨G, H.n, σ, hW, W, wallEnc, R4⟩ : ℕ) : ℤ) = C1 := by rw [hC1r]
  have hc1n := hC1r R4
  sep_step from (⟨G, H.n, σ, hW, W, wallEnc, R4⟩ : Lemma131Idx)
  have hans := ‹IsLemma131Answer G H.n σ W _›
  sep_step
  -- the size `s₀` of stage `0`
  have hCd : H.n.choose 2 ≤ H.n.choose 2 * dd := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hnn : H.n * (H.n - 1) < 2 ^ w := by
    have h2 := Nat.div_mul_cancel (Nat.even_mul_pred_self H.n).two_dvd
    wr_omega
  sep_step
  obtain ⟨R5, hR5⟩ : ∃ r, r = R4 - surfSizeSpace F.m F.T_m H.n dd M (H.n.choose 2) := ⟨_, rfl⟩
  sep_apply (show Assn.free v4 R4 =
      Assn.free v4 (surfSizeSpace F.m F.T_m H.n dd M (H.n.choose 2) + R5) by
    rw [show surfSizeSpace F.m F.T_m H.n dd M (H.n.choose 2) + R5 = R4 by wr_omega])
  have hszw : surfaceSizeFrom F.m H.n dd M (H.n.choose 2) < 2 ^ w := by wr_omega
  have hszw' : v4 + surfSizeSpace F.m F.T_m H.n dd M (H.n.choose 2) + R5 < 2 ^ w := by wr_omega
  sep_step from (H.n, dd, M, H.n.choose 2, R5)
  sep_step
  subst ‹z = _›
  -- the stages
  obtain ⟨R6, hR6⟩ : ∃ r, r = R5 - SB := ⟨_, rfl⟩
  sep_apply (show Assn.free v5 R5 = Assn.free v5 (startBud F H C1 + R6) by
    rw [hSB, show SB + R6 = R5 by wr_omega])
  have hzE : surfaceSizeFrom F.m H.n dd M (H.n.choose 2) = surfaceSizeFrom F.m H.n
      (surfaceD F.D H.n) (surfaceMeshBound H.encode) (H.n.choose 2) := by rw [hdd, hM]
  have hddE : dd = surfaceD F.D H.n := hdd.symm
  have hME : M = surfaceMeshBound H.encode := hM.symm
  have hσE : σ = surfaceSigma F.m H.n (surfaceD F.D H.n) (surfaceMeshBound H.encode) := by
    rw [← hσ, hdd, hM]
  have hoN : out.length ≤ C1 := by wr_omega
  have hstw : v5 + startBud F H C1 + R6 < 2 ^ w := by rw [hSB]; wr_omega
  sep_step from (⟨G, H, σ, hW, W, out, C1, R6⟩ : StartIdx)
  have hres := ‹Lemma101Result H G σ hW W _ _›
  rw [← hσdef] at hres
  have hyv := ‹y + (surfaceOutWords _ _).length ≤ v›
  have hy2 : h + 2 ≤ y := by wr_omega
  have hvb : v ≤ h + bud := by wr_omega
  clear * - hres hyv hy2 hvb hR3 hR4 hR5 hR6 hbudE hbud hSB hC1r hc1n hσdef
  sep_apply (free_rem v R6 rem (by wr_omega))
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step

end MinorDecomp

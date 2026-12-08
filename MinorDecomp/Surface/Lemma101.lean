module

public import MinorDecomp.Surface.Open
public import MinorDecomp.Surface.Stop
public import MinorDecomp.Surface.Hit
public import MinorDecomp.Surface.Miss
public import MinorDecomp.Surface.Fill
public import MinorDecomp.Surface.Lemma101Sizes
import MinorDecomp.Bridge.Wagner
import MinorDecomp.Drivers.SmallDecompExistence
import MinorDecomp.Grid.Basic
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.1

Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026): for a fixed nonplanar `H`
compute `σ ≥ 10` and `Q ≥ 3σ + 5`. Given an `H`-minor-free graph `G` and a height-`Q` wall, there
are an apex set `A` and a surface rendition of `G - A` with breadth, depth, Euler genus and `|A|`
each at most `σ`, pairwise disjoint closed vortex disks, and a surface that excludes `H`. More than
`3σ + 3` full rows of the wall meet terminals of non-vortex cells.

The proof runs in stages (`Stage`). Lemma 13.1 opens the first stage (`Surface/Open.lean`). At stage
`j < h = C(p, 2)` with `p = |V(H)|`, either the current disk has a letter linkage of width
`r = D n` outside the restriction cycle `c` (a hit: Lemma 10.7 draws the band, `Stage.hitWith`), or
it has none, so its first `T` radial paths carry no `B` disjoint crossing pairs (`miss_letter`) and
Lemma 10.2 fills it (`Stage.fillWith`). No stage reaches `j = h`: by Lemma 10.9, the surface of a
word of length `h` admits `H`, and `Stage.not_embeds` excludes this.

The constants: `D` is the constant of Lemma 10.7, raised to at least `1`; `M` is the mesh order of
Lemma 10.9; the sizes `s_j`, `σ` and `Q` are those of `Lemma101Sizes`.
-/

namespace MinorDecomp

public section

/-- The output of Lemma 10.1 for a given set `A` and rendition `R`, before the rows of the wall:
`A` is a set of at most `bound` vertices of `G` and `R` a rendition of `G - A` whose depth, breadth
and Euler genus are at most `σ`, with disjoint vortex disks, on a surface in which `H` does not
embed, whose cells include the cells `keep`. -/
@[expose] def SurfaceOutWith (G H : Graph) (σ bound : ℕ)
    (keep : List (List ℕ × List ℕ × List ℕ)) (A : Finset ℕ) (R : SurfaceRendition) : Prop :=
  A ⊆ Finset.range G.n ∧ A.card ≤ bound ∧
    R.IsRenditionOff G A ∧ R.DepthAtMost G σ ∧ R.breadth ≤ σ ∧
    2 - R.map.eulerChar ≤ (σ : ℤ) ∧ R.DisjointVortexDisks ∧
    ¬ H.EmbedsIn R.map.eulerChar R.map.IsOrientable ∧ keep ⊆ R.cells.map Cell.data

/-- A word of length `j` describes a surface of Euler genus at most `2j`. -/
theorem SurfaceWord.eulerGenus_le (w : SurfaceWord) : w.eulerGenus ≤ 2 * w.length := by
  induction w with
  | nil => simp [SurfaceWord.eulerGenus, SurfaceWord.numHandles, SurfaceWord.numCrosscaps]
  | cons ℓ rest ih =>
    simp only [SurfaceWord.eulerGenus, SurfaceWord.numHandles, SurfaceWord.numCrosscaps,
      List.count_cons, List.length_cons] at ih ⊢
    cases ℓ <;> simp <;> wr_omega

/-- The two definitions of the complete graph agree. -/
theorem completeGraph_eq_wallCompleteGraph (m : ℕ) : completeGraph m = Wall.completeGraph m := by
  have hfm : ∀ (u k : ℕ),
      ((List.range k).filterMap fun v => if u < v then some (u, v) else none) =
        (List.range (k - (u + 1))).map fun d => (u, u + 1 + d) := by
    intro u k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filterMap_append, ih]
      by_cases h : u < k
      · have hsub : k + 1 - (u + 1) = (k - (u + 1)) + 1 := by wr_omega
        rw [hsub, List.range_succ, List.map_append]
        simp [h]
      · have hsub : k + 1 - (u + 1) = 0 := by wr_omega
        have hsub0 : k - (u + 1) = 0 := by wr_omega
        rw [hsub, hsub0]; simp [h]
  unfold completeGraph Wall.completeGraph
  congr 1
  exact List.flatMap_congr fun u _ => hfm u m

/-- Every simple graph `H` is a minor of the complete graph on `|V(H)|` vertices. -/
theorem simple_hasMinor_completeGraph {H : Graph} (hH : H.IsSimple) :
    H.HasMinor (completeGraph H.n) := by
  obtain ⟨M, hM, _⟩ := exists_minorModel_of_branches (G := completeGraph H.n) hH.1
    (fun x => [x.1])
    (fun x v hv => by simp at hv; exact hv ▸ x.2)
    (fun x => {
      nonempty := ⟨⟨x.1, by simp⟩⟩
      preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        simp at ha hb; subst ha; subst hb; exact SimpleGraph.Reachable.refl _ })
    (fun x y hne => Set.disjoint_left.mpr fun v hvx hvy => by
      simp only [Set.mem_ofPred_eq, List.mem_singleton] at hvx hvy
      exact hne (Fin.ext (hvx.symm.trans hvy)))
    (fun j => by
      have hv := hH.1 (H.edge j) (List.getElem_mem j.2)
      have hll := hH.2.1 (H.edge j) (List.getElem_mem j.2)
      exact ⟨hv.1, hv.2, (H.edge j).1, by simp, (H.edge j).2, by simp,
        completeGraph_adj_iff.mpr ⟨hv.1, hv.2, hll⟩⟩)
  exact ⟨M, hM⟩

/-- A simple graph that does not embed in the sphere has at least five vertices: with at most four
vertices it has neither a `K_5` nor a `K_{3,3}` minor, so it is planar by Wagner's theorem. -/
theorem five_le_n_of_not_planar {H : Graph} (hHs : H.IsSimple) (hnp : ¬ H.EmbedsIn 2 True) :
    5 ≤ H.n := by
  by_contra hlt
  apply hnp
  refine wagnerStatement H hHs (fun hK => ?_) (fun hK => ?_)
  · have := hasMinor_le_n hK
    simp only [completeGraph] at this
    wr_omega
  · have := hasMinor_le_n hK
    simp only [completeBipartite] at this
    wr_omega

/-- A graph without an `H` minor has no `K_p` minor, for `p = |V(H)|` and `H` simple. -/
theorem not_completeGraph_hasMinor {H G : Graph} (hHs : H.IsSimple) (hHG : ¬ H.HasMinor G) :
    ¬ (completeGraph H.n).HasMinor G := fun hK =>
  hHG (Graph.HasMinor.trans hHs.1 (simple_hasMinor_completeGraph hHs) hK)

namespace Stage

variable {G : Graph} {σ : ℕ} {WD : WorkDisk σ} {t0 : Fin σ} {M : ℕ}
  {keep : List (List ℕ × List ℕ × List ℕ)} {j s a : ℕ}

/-- **The output after the fill** (Lemma 10.1). Let `H` be a nonplanar simple
graph that is not a minor of `G`, and `M` the mesh order of Lemma 10.9. Let stage `j < C(p, 2)` be
filled with at most `T ≤ σ` more deletions, giving `A` and `R` (the conclusion of `fillWith`), with
`2j ≤ σ` and `a + T ≤ bound`. Then `A` and `R` are an output of Lemma 10.1 with at most `bound`
deletions. -/
theorem outWith_of_fill {H : Graph} (hHs : H.IsSimple) (hnp : ¬ H.EmbedsIn 2 True)
    (hHG : ¬ H.HasMinor G) (hWG : ∀ K : Graph, K.HasMinor WD.S.graph → K.HasMinor G)
    (hM : M = surfaceMeshBound H.encode) (ht0 : t0.1 + M < σ) (St : Stage G WD t0 M keep j s a)
    (hj : j < H.n.choose 2) (h2j : 2 * j ≤ σ) {T bound : ℕ} (hTσ : T ≤ σ) (hb : a + T ≤ bound)
    {A : Finset ℕ} {R : SurfaceRendition}
    (hfill : A ⊆ Finset.range G.n ∧ A.card ≤ a + T ∧ R.IsRenditionOff G A ∧
      R.DepthAtMost G T ∧ R.breadth ≤ T ∧ R.map.eulerChar = SurfaceWord.eulerChar St.w ∧
      (R.map.IsOrientable ↔ SurfaceWord.isOrientable St.w = true) ∧
      R.DisjointVortexDisks ∧ keep ⊆ R.cells.map Cell.data) :
    SurfaceOutWith G H σ bound keep A R := by
  obtain ⟨hA, hAcard, hRen, hdepth, hbr, hχ, hor, hdisj, hkeep⟩ := hfill
  have hgen := SurfaceWord.eulerGenus_le St.w
  rw [St.hw] at hgen
  refine ⟨hA, by wr_omega, hRen, fun c hc => (hdepth c hc).trans hTσ, by wr_omega, ?_, hdisj, ?_, hkeep⟩
  · rw [hχ, SurfaceWord.eulerChar]
    have : (St.w.eulerGenus : ℤ) ≤ (σ : ℤ) := by exact_mod_cast (show _ ≤ σ by wr_omega)
    wr_omega
  · have hne := St.not_embeds hHs hnp hHG hWG hM (by wr_omega) ht0
    rwa [hχ, show R.map.IsOrientable = (SurfaceWord.isOrientable St.w = true) from propext hor]

end Stage

/-! ## The constants and the statement -/

/-- The constant `D` of Lemma 10.7, raised to at least `1`. -/
@[expose] def surfaceD (D : ℕ → ℕ) (p : ℕ) : ℕ :=
  max (D p) 1

/-- The bound `σ` of Lemma 10.1 for the graph `H` with words `code`, whose first word
is `p = |V(H)|`: `σ = s_0 + M + h (D + 3) + 10`, with the mesh order `M` of Lemma 10.9. -/
@[expose] def lemma101Sigma (m : ℕ → ℕ → ℕ) (D : ℕ → ℕ) (code : List ℕ) : ℕ :=
  surfaceSigma m (code.headD 0) (surfaceD D (code.headD 0)) (surfaceMeshBound code)

/-- The wall height `Q` of Lemma 10.1: the larger of the height of Lemma 13.1 at
`(p, σ)` and `3σ + 5`. -/
@[expose] def lemma101Height (m : ℕ → ℕ → ℕ) (D : ℕ → ℕ) (code : List ℕ) : ℕ :=
  surfaceHeight wallStateHeight (code.headD 0) (lemma101Sigma m D code)

end

end MinorDecomp

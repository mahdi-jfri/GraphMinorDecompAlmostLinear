module

public import MinorDecomp.Surface.CellPaste
public import MinorDecomp.Surface.Relabel
public import MinorDecomp.Surface.Support
public import MinorDecomp.Surface.Words
import MinorDecomp.Wram.FastArithHook

/-!
# The stages of Lemma 10.1

The proof of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), runs in stages. Stage `j` ("At stage `j`") holds:

* a surface word `w` of length `j`: the letters drawn so far;
* a deletion set `A` and a rendition `R` of `G - A` on the surface of `w`, in which every cell is
  ordinary except the current disk, the cell `i₀`;
* the society of the current disk, embedded in `G`, with a cylindrical rendition, `s_j` cycles and
  `s_j` live radial paths;
* the non-vortex cells of the sphere rendition of Lemma 13.1, kept with the same terminals, vertices
  and edges ("Keep its deletion and ordinary exterior");
* the invariant of the proof of Lemma 10.1: every family on the live radial paths that agrees with
  its radial paths outside the last cycle of the stage extends to a family on the radial paths of
  the wall disk that agrees with its radial paths on `O_{s_0}`, together with `M` paths per family
  of every letter drawn so far. The ends of the extended family are the letter blocks in order, then
  the live radial paths.

This file defines the working disk of Lemma 13.1 as a cylinder (`WorkDisk`), the invariant
(`StageInv`), the stages (`Stage`), and the composition of society embeddings
(`SocietyEmbed.comp`), which moves the society of the next disk into `G`.
-/

namespace MinorDecomp

@[expose] public section

/-- The composition of two society embeddings: `S₁` into the graph of `S₂`, then `S₂` into `G`.
The image is given by its vertex set `V'`, edge set `E'` and boundary `Ω'`. -/
def SocietyEmbed.comp {S₁ S₂ : Society} {G : Graph} {V₁ E₁ V E V' E' : Set ℕ}
    {Ω₁ Ω Ω' : List ℕ} (e : SocietyEmbed S₁ S₂.graph V₁ E₁ Ω₁) (f : SocietyEmbed S₂ G V E Ω)
    (hV : ∀ v, v ∈ V' ↔ ∃ u ∈ V₁, f.vEmb u = v) (hE : ∀ j, j ∈ E' ↔ ∃ i ∈ E₁, f.eEmb i = j)
    (hΩ : Ω₁.map f.vEmb = Ω') : SocietyEmbed S₁ G V' E' Ω' where
  vEmb u := f.vEmb (e.vEmb u)
  eEmb i := f.eEmb (e.eEmb i)
  hv_inj a ha b hb hab := e.hv_inj ha hb (f.hv_inj (e.hv_lt a ha) (e.hv_lt b hb) hab)
  hv_img v := by
    rw [hV]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨u', hu', rfl⟩ := (e.hv_img u).mp hu
      exact ⟨u', hu', rfl⟩
    · rintro ⟨u', hu', rfl⟩
      exact ⟨e.vEmb u', (e.hv_img _).mpr ⟨u', hu', rfl⟩, rfl⟩
  hv_lt u hu := f.hv_lt _ (e.hv_lt u hu)
  he_inj a ha b hb hab := e.he_inj ha hb (f.he_inj (e.he_lt a ha) (e.he_lt b hb) hab)
  he_img j := by
    rw [hE]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨i', hi', rfl⟩ := (e.he_img i).mp hi
      exact ⟨i', hi', rfl⟩
    · rintro ⟨i', hi', rfl⟩
      exact ⟨e.eEmb i', (e.he_img _).mpr ⟨i', hi', rfl⟩, rfl⟩
  he_lt i hi := f.he_lt _ (e.he_lt i hi)
  he_ends i hi := by
    rw [f.he_ends (e.eEmb i) (e.he_lt i hi), e.he_ends i hi]
  hsites := by
    have h1 := e.hsites
    rw [← hΩ]
    calc S₁.sites.map (fun u => f.vEmb (e.vEmb u)) = (S₁.sites.map e.vEmb).map f.vEmb := by
          rw [List.map_map]; rfl
      _ = Ω₁.map f.vEmb := by rw [h1]

/-- A society with `K` radial paths has at least `K` society vertices: the society ends of the
radial paths are distinct society vertices. -/
theorem TracedMap.IsRays.le_sites_length {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle}
    {hN : T.IsNest hR C} {hs : 0 < s} {K : ℕ} {P : Fin K → Path}
    (hP : T.IsRays hR arcChoice hN hs P) : K ≤ S.sites.length := by
  obtain ⟨r, hr⟩ := hP.2.2
  have := hr.length_le
  simpa using this

/-- The working disk of Lemma 13.1 as a cylinder: its society `S`, a cylindrical
rendition `R` with `σ` cycles `C` and `σ` radial paths `P`. -/
structure WorkDisk (σ : ℕ) where
  /-- The society of the working disk. -/
  S : Society
  /-- Its cylindrical rendition. -/
  R : Rendition
  /-- The traced map of the rendition. -/
  T : TracedMap S R
  /-- `R` is a rendition of `S`. -/
  hR : R.IsRendition S
  /-- `R` is cylindrical. -/
  hCyl : R.IsCylindrical
  /-- A choice of arcs at the cells. -/
  arcChoice : Fin R.cells.length → Bool
  /-- The cycles. -/
  C : Fin σ → Cycle
  /-- The cycles form a nest. -/
  hN : T.IsNest hR C
  /-- The radial paths. -/
  P : Fin σ → Path
  /-- There is at least one cycle. -/
  hσ : 0 < σ
  /-- The radial paths are disjoint orthogonal radial paths in the order of the society vertices. -/
  hP : T.IsRays hR arcChoice hN hσ P
  /-- The society is valid. -/
  hS : S.IsValid

/-- The invariant of a stage (Lemma 10.1). Let `w` be the word drawn so far, `S`
the society of the current disk and `P` its live radial paths. There are increasing choices `sel`
(the columns of the saved paths of the letters of `w`, `M` per family) and `φ` (the live radial
paths) of radial paths of the wall disk, all saved columns before all live radial paths, such that
every linkage `F` on the live radial paths that agrees with its radial paths on `O` extends to a
linkage on the radial paths of the wall disk. Its pairs are the mesh pairs of `w` on the saved
columns, then the pairs of `F` on the live radial paths, and it agrees with its radial paths on the
outer graph of cycle `t0` of the wall disk. -/
def StageInv {σ : ℕ} (WD : WorkDisk σ) (t0 : Fin σ) (M : ℕ) (w : SurfaceWord) (S : Society)
    {s : ℕ} (P : Fin s → Path) (O : Subgraph) : Prop :=
  ∃ (sel : Fin (SurfaceWord.blockCount w * M) → Fin σ) (φ : Fin s → Fin σ),
    StrictMono sel ∧ StrictMono φ ∧ (∀ a b, sel a < φ b) ∧
    ∀ (pairs : List (ℕ × ℕ)) (F : List Path), IsRayLinkage S P pairs F O →
      ∃ F₀ : List Path, IsRayLinkage WD.S WD.P
        ((surfaceWordPairs w M).map (fun q => (gapIndex sel q.1, gapIndex sel q.2)) ++
          pairs.map fun q => (gapIndex φ q.1, gapIndex φ q.2))
        F₀ (WD.T.ringOuter WD.hR WD.arcChoice WD.hN t0)

/-- Stage `j` of Lemma 10.1, with `s` cycles and radial paths in the current disk and at
most `a` deletions. `keep` lists the terminals, vertices and edges of the non-vortex cells of the
sphere rendition of Lemma 13.1, which every stage keeps. -/
structure Stage (G : Graph) {σ : ℕ} (WD : WorkDisk σ) (t0 : Fin σ) (M : ℕ)
    (keep : List (List ℕ × List ℕ × List ℕ)) (j s a : ℕ) where
  /-- The word of the letters drawn so far. -/
  w : SurfaceWord
  /-- One letter per stage. -/
  hw : w.length = j
  /-- The deletions so far. -/
  A : Finset ℕ
  /-- The deletions are vertices of `G`. -/
  hA : A ⊆ Finset.range G.n
  /-- At most `a` deletions. -/
  hAcard : A.card ≤ a
  /-- The rendition of `G - A`. -/
  R : SurfaceRendition
  /-- `R` is a rendition of `G - A`. -/
  hRen : R.IsRenditionOff G A
  /-- The current disk. -/
  i₀ : Fin R.cells.length
  /-- The current disk is a vortex. -/
  h4 : 4 ≤ R.cells[i₀].ports.length
  /-- The other cells are ordinary. -/
  hord : ∀ i : Fin R.cells.length, i ≠ i₀ → R.cells[i].IsOrdinary
  /-- The surface of `R` has the Euler characteristic of `w`. -/
  hχ : R.map.eulerChar = SurfaceWord.eulerChar w
  /-- The surface of `R` is orientable exactly when that of `w` is. -/
  hor : R.map.IsOrientable ↔ SurfaceWord.isOrientable w = true
  /-- The cells of `keep` are cells of `R` other than the current disk. -/
  hkeep : keep ⊆ (R.cells.eraseIdx i₀).map Cell.data
  /-- The society of the current disk. -/
  S : Society
  /-- It is valid. -/
  hS : S.IsValid
  /-- It is the society of the cell `i₀`. -/
  emb : SocietyEmbed S G {v | v ∈ R.cells[i₀].verts} {e | e ∈ R.cells[i₀].edges}
    R.cells[i₀].ports
  /-- A cylindrical rendition of the current disk. -/
  Rc : Rendition
  /-- Its traced map. -/
  T : TracedMap S Rc
  /-- `Rc` is a rendition of `S`. -/
  hRc : Rc.IsRendition S
  /-- `Rc` is cylindrical. -/
  hCyl : Rc.IsCylindrical
  /-- A choice of arcs at the cells. -/
  arcChoice : Fin Rc.cells.length → Bool
  /-- There is at least one cycle. -/
  hs : 0 < s
  /-- The cycles. -/
  C : Fin s → Cycle
  /-- The cycles form a nest. -/
  hN : T.IsNest hRc C
  /-- The live radial paths. -/
  P : Fin s → Path
  /-- The live radial paths are radial paths of the nest. -/
  hP : T.IsRays hRc arcChoice hN hs P
  /-- The invariant, at the last cycle `C_{s-1}`. -/
  inv : StageInv WD t0 M w S P (T.ringOuter hRc arcChoice hN ⟨s - 1, by wr_omega⟩)

namespace Stage

variable {G : Graph} {σ : ℕ} {WD : WorkDisk σ} {t0 : Fin σ} {M : ℕ}
  {keep : List (List ℕ × List ℕ × List ℕ)} {j s a : ℕ}

/-- The society of the current disk has no `K_p` minor when `G` has none. -/
theorem kpFree (St : Stage G WD t0 M keep j s a) {p : ℕ}
    (hG : ¬ (completeGraph p).HasMinor G) : ¬ (completeGraph p).HasMinor St.S.graph := by
  rintro ⟨M', hM'⟩
  exact hG (St.emb.minor_of_child _ hM')

/-- The deletions `Z` of a rendition of the society of the current disk, moved into `G`, are
vertices of the current cell and not terminals of it, when they are vertices of the society and not
society vertices. -/
theorem image_mem_cell (St : Stage G WD t0 M keep j s a) {Z : Finset ℕ}
    (hZ : ∀ z ∈ Z, z < St.S.graph.n ∧ z ∉ St.S.sites) :
    ∀ z ∈ Z.image St.emb.vEmb, z ∈ St.R.cells[St.i₀].verts ∧ z ∉ St.R.cells[St.i₀].ports := by
  classical
  intro z hz
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
  refine ⟨(St.emb.hv_img _).mpr ⟨z₀, (hZ z₀ hz₀).1, rfl⟩, fun hport => ?_⟩
  have hp2 : St.emb.vEmb z₀ ∈ St.S.sites.map St.emb.vEmb := by
    rw [St.emb.hsites]; exact hport
  obtain ⟨u, hu, heq⟩ := List.mem_map.mp hp2
  have hu' : u = z₀ := St.emb.hv_inj (St.hS.2.2 u hu) (hZ z₀ hz₀).1 heq
  exact (hZ z₀ hz₀).2 (hu' ▸ hu)

/-- The deletions `Z` of a band of the current disk, moved into `G`, are vertices of the current
cell and not terminals of it, and the band moved into `G` is a bordered rendition of the cell minus
them, with the terminals of the cell as boundary. These are the hypotheses of the paste
(`cellPaste_of_paste`) at a hit. -/
theorem pasteBand (St : Stage G WD t0 M keep j s a) {Z : Finset ℕ} {B : Rendition}
    (hZ : ∀ z ∈ Z, z < St.S.graph.n ∧ z ∉ St.S.sites)
    (hB : B.IsBorderedRenditionAfterDelete St.S Z) :
    (∀ z ∈ Z.image St.emb.vEmb, z ∈ St.R.cells[St.i₀].verts ∧ z ∉ St.R.cells[St.i₀].ports) ∧
    (B.relabel St.emb.vEmb St.emb.eEmb).IsBorderedRenditionOn G
      {v | v ∈ St.R.cells[St.i₀].verts ∧ v ∉ Z.image St.emb.vEmb}
      {j | j ∈ St.R.cells[St.i₀].edges ∧ ∃ h : j < G.m,
        (G.edge ⟨j, h⟩).1 ∉ Z.image St.emb.vEmb ∧ (G.edge ⟨j, h⟩).2 ∉ Z.image St.emb.vEmb}
      St.R.cells[St.i₀].ports :=
  ⟨St.image_mem_cell hZ,
    Rendition.relabel_isBorderedRenditionOn St.emb (fun z hz => (hZ z hz).1) hB⟩

end Stage

end

end MinorDecomp

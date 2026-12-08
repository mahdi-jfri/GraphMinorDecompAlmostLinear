module

public import MinorDecomp.Surface.Lemma101
public import MinorDecomp.Surface.CylRestrict
public import MinorDecomp.Surface.LetterCrop
public import MinorDecomp.Surface.PasteContract
public import MinorDecomp.Surface.Lemma101Contracts
public import MinorDecomp.Nest.Lemma102Contract
import MinorDecomp.Wram.FastArithHook

/-!
# The stages of Lemma 10.1 as words

The program of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), keeps one stage (`Stage`) in memory as words:

* the deletions `A`, as a list without repeats;
* the surface rendition `R`, as `SurfaceRendition.words`, and the index of the current cell;
* the embedding of the society of the current disk into `G`, as the list of the images of its
  vertices (`SocietyEmbed.vList`) and of its edges (`SocietyEmbed.eList`);
* the cylinder of the current disk, as `encodeCylinder` (`Stage.cylWords`).

The embedding of a stage is a function. The program only knows it through the two lists, so the
stages it builds read their embedding through the lists (`Stage.IsListed`). `Stage.listed` makes
any stage of this kind, with the same society, cylinder and rendition.

This file proves the facts that link the words of one stage to the words of the next:

* `Stage.fillCyl`: the banked cylinder that the fill of Lemma 10.2 reads, the first `t₀` cycles
  and radial paths of the current disk, with its words (`Stage.encodeBankedCylinder_fillCyl`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Embeddings read through lists -/

namespace SocietyEmbed

variable {S : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}

/-- The images of the vertices of `S`, in order. -/
def vList (e : SocietyEmbed S G V E Ω) : List ℕ :=
  List.ofFn fun u : Fin S.graph.n => e.vEmb u

/-- The images of the edges of `S`, in order. -/
def eList (e : SocietyEmbed S G V E Ω) : List ℕ :=
  List.ofFn fun i : Fin S.graph.m => e.eEmb i

theorem vList_length (e : SocietyEmbed S G V E Ω) : e.vList.length = S.graph.n :=
  List.length_ofFn

theorem eList_length (e : SocietyEmbed S G V E Ω) : e.eList.length = S.graph.m :=
  List.length_ofFn

theorem vList_getD (e : SocietyEmbed S G V E Ω) {u : ℕ} (hu : u < S.graph.n) :
    e.vList.getD u 0 = e.vEmb u := by
  rw [vList, List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_ofFn]

theorem eList_getD (e : SocietyEmbed S G V E Ω) {i : ℕ} (hi : i < S.graph.m) :
    e.eList.getD i 0 = e.eEmb i := by
  rw [eList, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

/-- `e`, read through its lists: the same values on the vertices and edges of `S`. -/
def listed (e : SocietyEmbed S G V E Ω) (hS : S.IsValid) : SocietyEmbed S G V E Ω where
  vEmb u := e.vList.getD u 0
  eEmb i := e.eList.getD i 0
  hv_inj a ha b hb hab := by
    have hab' : e.vList.getD a 0 = e.vList.getD b 0 := hab
    rw [e.vList_getD ha, e.vList_getD hb] at hab'
    exact e.hv_inj ha hb hab'
  hv_img v := by
    rw [e.hv_img]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, e.vList_getD hu⟩
    · rintro ⟨u, hu, h⟩
      exact ⟨u, hu, (e.vList_getD hu).symm.trans h⟩
  hv_lt u hu := by
    show e.vList.getD u 0 < G.n
    rw [e.vList_getD hu]; exact e.hv_lt u hu
  he_inj a ha b hb hab := by
    have hab' : e.eList.getD a 0 = e.eList.getD b 0 := hab
    rw [e.eList_getD ha, e.eList_getD hb] at hab'
    exact e.he_inj ha hb hab'
  he_img j := by
    rw [e.he_img]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, e.eList_getD hi⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, (e.eList_getD hi).symm.trans h⟩
  he_lt i hi := by
    show e.eList.getD i 0 < G.m
    rw [e.eList_getD hi]; exact e.he_lt i hi
  he_ends i hi := by
    have hends := hS.1 _ (List.getElem_mem hi)
    have hg : e.eList.getD i 0 = e.eEmb i := e.eList_getD hi
    have hG : G.edge ⟨e.eList.getD i 0, by rw [hg]; exact e.he_lt i hi⟩ =
        G.edge ⟨e.eEmb i, e.he_lt i hi⟩ := by
      congr 1; exact Fin.ext hg
    show G.edge ⟨e.eList.getD i 0, _⟩ =
      (e.vList.getD (S.graph.edge ⟨i, hi⟩).1 0, e.vList.getD (S.graph.edge ⟨i, hi⟩).2 0)
    rw [hG, e.he_ends i hi,
      e.vList_getD (u := (S.graph.edge ⟨i, hi⟩).1) hends.1,
      e.vList_getD (u := (S.graph.edge ⟨i, hi⟩).2) hends.2]
  hsites :=
    (List.map_congr_left fun v hv => e.vList_getD (hS.2.2 v hv)).trans e.hsites

theorem listed_vList (e : SocietyEmbed S G V E Ω) (hS : S.IsValid) :
    (e.listed hS).vList = e.vList := by
  apply List.ext_getElem (by simp [vList])
  intro u h1 h2
  simp only [vList, List.getElem_ofFn]
  exact e.vList_getD (by simpa [vList] using h2)

theorem listed_eList (e : SocietyEmbed S G V E Ω) (hS : S.IsValid) :
    (e.listed hS).eList = e.eList := by
  apply List.ext_getElem (by simp [eList])
  intro i h1 h2
  simp only [eList, List.getElem_ofFn]
  exact e.eList_getD (by simpa [eList] using h2)

end SocietyEmbed

/-! ## The words of a stage -/

namespace Stage

variable {G : Graph} {σ : ℕ} {WD : WorkDisk σ} {t0 : Fin σ} {M : ℕ}
  {keep : List (List ℕ × List ℕ × List ℕ)} {j s a : ℕ}

/-- The embedding of the stage is read through its lists. -/
def IsListed (St : Stage G WD t0 M keep j s a) : Prop :=
  St.emb.vEmb = (fun u => St.emb.vList.getD u 0) ∧ St.emb.eEmb = (fun i => St.emb.eList.getD i 0)

/-- The stage with its embedding read through its lists. -/
def listed (St : Stage G WD t0 M keep j s a) : Stage G WD t0 M keep j s a :=
  { St with emb := St.emb.listed St.hS }

theorem listed_isListed (St : Stage G WD t0 M keep j s a) : St.listed.IsListed := by
  refine ⟨?_, ?_⟩
  · show (fun u => St.emb.vList.getD u 0) = fun u => (St.emb.listed St.hS).vList.getD u 0
    rw [SocietyEmbed.listed_vList]
  · show (fun i => St.emb.eList.getD i 0) = fun i => (St.emb.listed St.hS).eList.getD i 0
    rw [SocietyEmbed.listed_eList]

theorem listed_vList (St : Stage G WD t0 M keep j s a) :
    St.listed.emb.vList = St.emb.vList :=
  SocietyEmbed.listed_vList _ St.hS

theorem listed_eList (St : Stage G WD t0 M keep j s a) :
    St.listed.emb.eList = St.emb.eList :=
  SocietyEmbed.listed_eList _ St.hS

/-- The cylinder of the current disk, as an index of the specifications of `Surface/CylAlgo`. -/
def cylData (St : Stage G WD t0 M keep j s a) : CylData :=
  ⟨St.S, St.Rc, St.T, St.hRc, St.arcChoice, s, St.C, St.hN, s, St.P⟩

/-- The words of the cylinder of the current disk. -/
noncomputable def cylWords (St : Stage G WD t0 M keep j s a) : List ℕ :=
  encodeCylinder St.T St.hRc St.arcChoice St.hN St.P

theorem cylData_enc (St : Stage G WD t0 M keep j s a) : St.cylData.enc = St.cylWords := rfl

/-! ## The paste at a hit and at the fill -/

/-- The index of the paste of a rendition `B` of the society of the current disk into the current
cell, with the deletions `Zl` of `B` moved into `G` through the list of the embedding. -/
def pasteIdx (St : Stage G WD t0 M keep j s a) (Zl : List ℕ) (B : Rendition) (rem : ℕ) :
    CellPasteIdx :=
  ⟨G, Finset.range G.n \ St.A, St.R, St.i₀.1, Zl.map (fun z => St.emb.vList.getD z 0), B,
    St.emb.vList, St.emb.eList, rem⟩

/-- The table of the paste at a stage is at most the deletions and the words of the rendition. -/
theorem pasteIdx_labBound_le (St : Stage G WD t0 M keep j s a) (Zl : List ℕ) (B : Rendition)
    (rem : ℕ) {Al : List ℕ} (hnd : Al.Nodup) (hA : Al.toFinset = St.A) :
    (St.pasteIdx Zl B rem).labBound ≤ Al.length + St.R.words.length := by
  have h := CellPasteIdx.labBound_le_of_renditionOff (idx := St.pasteIdx Zl B rem) (A := St.A)
    St.hRen (fun v hv => by
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hv
      exact St.emb.hv_lt u u.2)
  rw [← hA, List.toFinset_card_of_nodup hnd] at h
  exact h

private theorem image_eq (St : Stage G WD t0 M keep j s a) (hL : St.IsListed) (Zl : List ℕ) :
    (Zl.map (fun z => St.emb.vList.getD z 0)).toFinset = Zl.toFinset.image St.emb.vEmb := by
  classical
  rw [hL.1]
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

private theorem child_eq (St : Stage G WD t0 M keep j s a) (hL : St.IsListed) (Zl : List ℕ)
    (B : Rendition) (rem : ℕ) :
    (St.pasteIdx Zl B rem).child = B.relabel St.emb.vEmb St.emb.eEmb := by
  show B.relabel (fun u => St.emb.vList.getD u 0) (fun i => St.emb.eList.getD i 0) = _
  rw [← hL.1, ← hL.2]

/-- The hypotheses of the paste hold for a rendition `B` of the society of the current disk after
deleting `Zl`, when it is a bordered rendition with the society vertices as boundary
(`Stage.pasteBand`). -/
theorem pasteIdx_pre (St : Stage G WD t0 M keep j s a) (hL : St.IsListed) {Zl : List ℕ}
    {B : Rendition} (rem : ℕ) (hZ : ∀ z ∈ Zl.toFinset, z < St.S.graph.n ∧ z ∉ St.S.sites)
    (hB : (B.relabel St.emb.vEmb St.emb.eEmb).IsBorderedRenditionOn G
      {v | v ∈ St.R.cells[St.i₀].verts ∧ v ∉ Zl.toFinset.image St.emb.vEmb}
      {j | j ∈ St.R.cells[St.i₀].edges ∧ ∃ h : j < G.m,
        (G.edge ⟨j, h⟩).1 ∉ Zl.toFinset.image St.emb.vEmb ∧
        (G.edge ⟨j, h⟩).2 ∉ Zl.toFinset.image St.emb.vEmb}
      St.R.cells[St.i₀].ports) :
    CellPastePre (St.pasteIdx Zl B rem) := by
  classical
  have hmem : ∀ v, v ∈ Zl.map (fun z => St.emb.vList.getD z 0) ↔
      v ∈ Zl.toFinset.image St.emb.vEmb := by
    intro v
    rw [← image_eq St hL Zl, List.mem_toFinset]
  have hZcell := St.image_mem_cell hZ
  refine ⟨St.hRen, St.i₀.2, St.h4, fun z hz => hZcell z ((hmem z).mp hz), ?_⟩
  rw [child_eq St hL]
  have hV : {v | v ∈ St.R.cells[St.i₀].verts ∧
      v ∉ Zl.map (fun z => St.emb.vList.getD z 0)} =
      {v | v ∈ St.R.cells[St.i₀].verts ∧ v ∉ Zl.toFinset.image St.emb.vEmb} := by
    ext v; simp only [Set.mem_ofPred_eq, hmem]
  have hE : {j | j ∈ St.R.cells[St.i₀].edges ∧ ∃ h : j < G.m,
      (G.edge ⟨j, h⟩).1 ∉ Zl.map (fun z => St.emb.vList.getD z 0) ∧
      (G.edge ⟨j, h⟩).2 ∉ Zl.map (fun z => St.emb.vList.getD z 0)} =
      {j | j ∈ St.R.cells[St.i₀].edges ∧ ∃ h : j < G.m,
        (G.edge ⟨j, h⟩).1 ∉ Zl.toFinset.image St.emb.vEmb ∧
        (G.edge ⟨j, h⟩).2 ∉ Zl.toFinset.image St.emb.vEmb} := by
    ext v; simp only [Set.mem_ofPred_eq, hmem]
  show (B.relabel St.emb.vEmb St.emb.eEmb).IsBorderedRenditionOn G
    {v | v ∈ St.R.cells[St.i₀].verts ∧ v ∉ Zl.map (fun z => St.emb.vList.getD z 0)}
    {j | j ∈ St.R.cells[St.i₀].edges ∧ ∃ h : j < G.m,
      (G.edge ⟨j, h⟩).1 ∉ Zl.map (fun z => St.emb.vList.getD z 0) ∧
      (G.edge ⟨j, h⟩).2 ∉ Zl.map (fun z => St.emb.vList.getD z 0)}
    St.R.cells[St.i₀].ports
  rw [hV, hE]
  exact hB

/-- A correct output of the paste gives the hypotheses on the pasted rendition of `hitWith` and
`fillWith`. -/
theorem pasteIdx_answer (St : Stage G WD t0 M keep j s a) (hL : St.IsListed) {Zl : List ℕ}
    {B : Rendition} {rem : ℕ} {out : List ℕ} (h : IsCellPasteAnswer (St.pasteIdx Zl B rem) out) :
    ∃ R'' : SurfaceRendition, out = R''.words ∧
      R''.IsRenditionOn G ((Finset.range G.n \ St.A) \ Zl.toFinset.image St.emb.vEmb) ∧
      R''.map.eulerChar =
        St.R.map.eulerChar + (B.relabel St.emb.vEmb St.emb.eEmb).map.eulerChar - 2 ∧
      (R''.map.IsOrientable ↔
        St.R.map.IsOrientable ∧ (B.relabel St.emb.vEmb St.emb.eEmb).map.IsOrientable) ∧
      R''.cells.map Cell.data =
        (St.R.cells.eraseIdx St.i₀ ++ (B.relabel St.emb.vEmb St.emb.eEmb).cells).map Cell.data := by
  obtain ⟨R'', hout, hR'', hχ, hor, hdata⟩ := h
  rw [child_eq St hL] at hχ hor hdata
  refine ⟨R'', hout, ?_, hχ, hor, hdata⟩
  have := image_eq St hL Zl
  simp only [pasteIdx] at hR''
  rwa [this] at hR''

section HitWords

variable {D : ℕ → ℕ} {p : ℕ} (St : Stage G WD t0 M keep j s a) {n T₀ c : ℕ}
    (hn : 10 ≤ n) (hMn : M ≤ n) (hD : 0 < D p) (hT₀ : 4 * (D p * n) ≤ T₀) (hT₀n : T₀ + n ≤ s)
    (hc : c + D p * n + 2 ≤ s) {ℓ : SurfaceLetter} {L : List Path}
    (hL : IsRayLinkage St.S St.P (surfaceWordPairs [ℓ] (D p * n)) L
      (St.T.ringOuter St.hRc St.arcChoice St.hN ⟨c, by wr_omega⟩))
    {Z : Finset ℕ} {B : Rendition} {hBc : B.center < B.cells.length} {g : ℕ}
    {hg : g + 3 * n + 3 < s} {S' : Society}
    {e : SocietyEmbed S' St.S.graph {v | v ∈ B.cells[B.center].verts}
      {j | j ∈ B.cells[B.center].edges} B.cells[B.center].ports}
    {R' : Rendition} {T' : TracedMap S' R'} {hR' : R'.IsRendition S'}
    {arcChoice' : Fin R'.cells.length → Bool} {C' : Fin (3 * n) → Cycle}
    {hN' : T'.IsNest hR' C'} {P' : Fin n → Path}
    {sel107 : Fin (letterFamilies ℓ) → Fin n → Fin (D p * n)} {legs : Fin n → Path}
    (h107 : Lemma107Out D p hn St.T St.hRc St.arcChoice St.hN St.P c ℓ (D p * n) L
      (fun k => ⟨T₀ + k.1, by wr_omega⟩) Z B hBc g hg S' e R' T' hR' arcChoice' C' hN' P' sel107
      legs)
    (R'' : SurfaceRendition)
    (hR'' : R''.IsRenditionOn G ((Finset.range G.n \ St.A) \ Z.image St.emb.vEmb))
    (hχ'' : R''.map.eulerChar =
      St.R.map.eulerChar + (B.relabel St.emb.vEmb St.emb.eEmb).map.eulerChar - 2)
    (hor'' : R''.map.IsOrientable ↔
      St.R.map.IsOrientable ∧ (B.relabel St.emb.vEmb St.emb.eEmb).map.IsOrientable)
    (hdata : R''.cells.map Cell.data =
      (St.R.cells.eraseIdx St.i₀ ++ (B.relabel St.emb.vEmb St.emb.eEmb).cells).map Cell.data)

end HitWords

end Stage

/-! ## Stage `0` -/

namespace Lemma131Out

variable {p : ℕ} {G : Graph} {σ hW : ℕ} {hσ : 0 < σ} {W : Wall G hW hW} {Z : Finset ℕ}
  {R_sph : SurfaceRendition} {Γ : List (Fin R_sph.map.F)} {f_e f_ext : Fin R_sph.map.F}
  {S_w : Society} {R_w : Rendition} {hR_w : R_w.IsRendition S_w} {hCyl_w : R_w.IsCylindrical}
  {T_w : TracedMap S_w R_w} {vs : List ℕ} {es : List (Fin G.m)} {C_w : Fin σ → Cycle}
  {hN_w : T_w.IsNest hR_w C_w} {P_w : Fin σ → Path} {rows : Fin (3 * σ + 4) → Fin hW}
  {i₀ : Fin R_sph.cells.length}

theorem emb_vList (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es C_w
    hN_w P_w rows i₀) : h.emb.vList = vs := by
  apply List.ext_getElem (by rw [SocietyEmbed.vList_length, h.n_eq])
  intro u h1 h2
  simp only [SocietyEmbed.vList, List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ h2

theorem emb_eList (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es C_w
    hN_w P_w rows i₀) : h.emb.eList = es.map Fin.val := by
  apply List.ext_getElem (by rw [SocietyEmbed.eList_length, h.m_eq, List.length_map])
  intro i h1 h2
  simp only [SocietyEmbed.eList, List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ h2

/-- Stage `0` reads its embedding through its lists, which are `vs` and `es`. -/
theorem stage_isListed (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es
    C_w hN_w P_w rows i₀) (M : ℕ) (h4 : 4 ≤ σ) {s₀ : ℕ} (hs₀ : s₀ < σ) (hs₀pos : 0 < s₀) :
    (h.stage M h4 hs₀ hs₀pos).IsListed := by
  refine ⟨?_, ?_⟩
  · show (fun u => vs.getD u 0) = fun u => h.emb.vList.getD u 0
    rw [h.emb_vList]
  · show (fun i => (es.map Fin.val).getD i 0) = fun i => h.emb.eList.getD i 0
    rw [h.emb_eList]

/-- The cylinder of stage `0` is the first `s₀` cycles and radial paths of the cylinder of Lemma
13.1. -/
theorem stage_cylWords (h : Lemma131Out p hσ W Z R_sph Γ f_e f_ext S_w R_w hR_w hCyl_w T_w vs es
    C_w hN_w P_w rows i₀) (M : ℕ) (h4 : 4 ≤ σ) {s₀ : ℕ} (hs₀ : s₀ < σ) (hs₀pos : 0 < s₀) :
    (h.stage M h4 hs₀ hs₀pos).cylWords =
      CylData.restrictWords ⟨S_w, R_w, T_w, hR_w, fun _ => false, σ, C_w, hN_w, σ, P_w⟩ s₀ s₀ := by
  rw [CylData.restrictWords_eq _ hs₀.le hs₀.le]
  rfl

end Lemma131Out

/-! ## The banked cylinder of the fill -/

namespace Stage

variable {G : Graph} {σ : ℕ} {WD : WorkDisk σ} {t0 : Fin σ} {M : ℕ}
  {keep : List (List ℕ × List ℕ × List ℕ)} {j s a : ℕ}

/-- The banked cylinder that the fill of Lemma 10.2 reads: the first `t₀` cycles
of the current disk, with the first `t₀ / 2` radial paths red and the next `t₀ / 2` blue. -/
noncomputable def fillCyl (St : Stage G WD t0 M keep j s a) {t₀ : ℕ} (ht0 : 0 < t₀)
    (heven : 2 ∣ t₀) (hts : t₀ ≤ s) : BankedCylinder St.S t₀ where
  ht_pos := ht0
  ht_even := heven
  R := St.Rc
  T := St.T
  hR := St.hRc
  hCyl := St.hCyl
  arcChoice := St.arcChoice
  C := fun i => St.C ⟨i.1, Nat.lt_of_lt_of_le i.2 hts⟩
  hN := St.hN.restrict t₀ hts
  red := fun i => St.P ⟨i.1, by wr_omega⟩
  blue := fun k => St.P ⟨t₀ / 2 + k.1, by wr_omega⟩
  hred_orth := fun i => (St.hP.restrict t₀ ht0 hts t₀ hts).1 ⟨i.1, by wr_omega⟩
  hblue_orth := fun k => (St.hP.restrict t₀ ht0 hts t₀ hts).1 ⟨t₀ / 2 + k.1, by wr_omega⟩
  hred_disj := fun i₁ i₂ hne =>
    St.hP.2.1 _ _ (fun h => hne (Fin.ext (congrArg (Fin.val (n := s)) h)))
  hblue_disj := fun k₁ k₂ hne =>
    St.hP.2.1 _ _ (fun h => hne (Fin.ext (by
      have := congrArg (Fin.val (n := s)) h; dsimp only at this; wr_omega)))
  hred_blue_disj := fun i k =>
    St.hP.2.1 _ _ (fun h => by
      have := congrArg (Fin.val (n := s)) h; dsimp only at this; wr_omega)
  horder := by
    have hlist :
        List.ofFn (fun i : Fin (t₀ / 2) => (St.P ⟨i.1, by wr_omega⟩).first) ++
        List.ofFn (fun k : Fin (t₀ / 2) => (St.P ⟨t₀ / 2 + k.1, by wr_omega⟩).first) =
        List.ofFn (fun i : Fin t₀ => (St.P ⟨i.1, by wr_omega⟩).first) := by
      apply List.ext_getElem (by simp; wr_omega)
      intro i hi1 hi2
      rw [List.getElem_ofFn]
      by_cases h : i < t₀ / 2
      · rw [List.getElem_append_left (by simp; exact h), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_ofFn]
        congr 2; exact Fin.ext (by simp only [List.length_ofFn]; wr_omega)
    rw [hlist]
    exact (St.hP.restrict t₀ ht0 hts t₀ hts).2.2

/-- The radial paths of `fillCyl`, red then blue, are the first `t₀` radial paths. -/
theorem fillCyl_allRadials (St : Stage G WD t0 M keep j s a) {t₀ : ℕ} (ht0 : 0 < t₀)
    (heven : 2 ∣ t₀) (hts : t₀ ≤ s) :
    (St.fillCyl ht0 heven hts).allRadials = fun i : Fin t₀ => St.P ⟨i.1, by wr_omega⟩ := by
  funext i
  unfold BankedCylinder.allRadials
  split_ifs with h
  · rfl
  · show St.P ⟨t₀ / 2 + (i.1 - t₀ / 2), _⟩ = _
    congr 1; exact Fin.ext (by dsimp only; wr_omega)

/-- The words of `fillCyl` are the words of the first `t₀` cycles and radial paths of the current
disk. -/
theorem encodeBankedCylinder_fillCyl (St : Stage G WD t0 M keep j s a) {t₀ : ℕ} (ht0 : 0 < t₀)
    (heven : 2 ∣ t₀) (hts : t₀ ≤ s) :
    encodeBankedCylinder (St.fillCyl ht0 heven hts) = St.cylData.restrictWords t₀ t₀ := by
  rw [CylData.restrictWords_eq _ hts hts, encodeBankedCylinder, fillCyl_allRadials]
  rfl

end Stage

end

end MinorDecomp

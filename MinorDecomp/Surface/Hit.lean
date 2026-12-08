module

public import MinorDecomp.Surface.HitInv
import MinorDecomp.Wram.FastArithHook

/-!
# A hit gives the next stage

Step 4 of the pseudocode of Lemma 10.1 (`lem:r5g-local`, and the proof at) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026): "On a hit, draw that one band by Lemma 10.7 at `n = s_{j+1}`. Give it the next `n` live
radial paths in the unused gap. Save `M` complete middle paths per family. Continue in its one
remaining disk on these `n` radial paths."

`Stage.hitWith` takes the outputs of Lemma 10.7 (`Lemma107Statement`) on the current disk. The band
is a rendition of the society of the disk, on a disk with one handle or crosscap and one vortex
cell. It is moved into `G` (`Rendition.relabel_isBorderedRenditionOn`) and pasted into the current
cell (`cellPaste_of_paste`). The vortex cell of the band is the next disk, with the cylinder of
Lemma 10.7 cut to its first `n` cycles, and `hit_inv` gives the invariant. -/

namespace MinorDecomp

public section

namespace Stage

variable {G : Graph} {σ : ℕ} {WD : WorkDisk σ} {t0 : Fin σ} {M : ℕ}
  {keep : List (List ℕ × List ℕ × List ℕ)} {j s a : ℕ}

set_option maxHeartbeats 1600000 in
/-- **The next stage after a hit, from given outputs** (Lemma 10.1, step 4). Let `D` be the constant
of Lemma 10.7, `n ≥ max {M, 10}` the size of the next stage, `T₀ ≥ 4 D(p) n` the start of the gap
radial paths and `c` the restriction cycle, with `T₀ + n ≤ s` and `c + D(p) n + 2 ≤ s`. Let `L` be a
letter linkage of width `D(p) n` on the first radial paths, agreeing with them outside cycle `c`,
and let the band `B`, the deletions `Z` and the child cylinder be outputs of Lemma 10.7 for it
(`h107`), with gap radial paths `T₀, …, T₀ + n - 1`. Let `R''` be the band pasted into the current
cell (the conclusion of `cellPaste_of_paste`). Then the stage `j + 1` has the rendition `R''`, the
vortex cell of the band as its current disk, the child society embedded through `e` and the
embedding of the cell, and the first `n` child cycles. -/
@[expose] noncomputable def hitWith {D : ℕ → ℕ} {p : ℕ} (St : Stage G WD t0 M keep j s a) {n T₀ c : ℕ}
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
      (St.R.cells.eraseIdx St.i₀ ++ (B.relabel St.emb.vEmb St.emb.eEmb).cells).map Cell.data) :
    Stage G WD t0 M keep (j + 1) n (a + D p) := by
  classical
  have hZcard := h107.1
  have hZ := h107.2.1
  have hBχ := h107.2.2.2.1
  have hBor := h107.2.2.2.2.1
  have hBord := h107.2.2.2.2.2.1
  have hcg := h107.2.2.2.2.2.2.1
  have hgle := h107.2.2.2.2.2.2.2.1
  have hS' := h107.2.2.2.2.2.2.2.2.1
  have hCyl' := h107.2.2.2.2.2.2.2.2.2.1
  have hP' := h107.2.2.2.2.2.2.2.2.2.2.1
  have hsel107 := h107.2.2.2.2.2.2.2.2.2.2.2.1
  have hext := h107.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let gap : Fin n → Fin s := fun k => ⟨T₀ + k.1, by wr_omega⟩
  have hbc : SurfaceWord.blockCount [ℓ] * (D p * n) ≤ 4 * (D p * n) := by
    rw [SurfaceWord.blockCount_singleton]
    cases ℓ <;> simp only [letterFamilies] <;> wr_omega
  wr_set Brel := B.relabel St.emb.vEmb St.emb.eEmb with hBrel_def
  wr_set E₀ := St.R.cells.eraseIdx St.i₀ with hE₀
  have hBrel_len : Brel.cells.length = B.cells.length := by simp [Brel, Rendition.relabel]
  have hlen : R''.cells.length = E₀.length + B.cells.length := by
    have := congrArg List.length hdata
    simp only [List.length_map, List.length_append] at this
    wr_omega
  let i₀' : Fin R''.cells.length := ⟨E₀.length + B.center, by wr_omega⟩
  have hcell_data : R''.cells[i₀'].data = (B.cells[B.center].ports.map St.emb.vEmb,
      B.cells[B.center].verts.map St.emb.vEmb, B.cells[B.center].edges.map St.emb.eEmb) := by
    refine (Cell.data_getElem_of_map_eq hdata i₀'.2
      (by simp only [List.length_append]; wr_omega)).trans ?_
    rw [List.getElem_append_right (by simp only [i₀']; wr_omega)]
    simp only [i₀', Brel, Rendition.relabel, List.getElem_map, Nat.add_sub_cancel_left, Cell.data]
  have hports' : R''.cells[i₀'].ports = B.cells[B.center].ports.map St.emb.vEmb :=
    congrArg Prod.fst hcell_data
  have hverts' : R''.cells[i₀'].verts = B.cells[B.center].verts.map St.emb.vEmb :=
    congrArg (fun d => d.2.1) hcell_data
  have hedges' : R''.cells[i₀'].edges = B.cells[B.center].edges.map St.emb.eEmb :=
    congrArg (fun d => d.2.2) hcell_data
  -- The new current cell is a vortex, and the other cells are ordinary.
  have h4' : 4 ≤ R''.cells[i₀'].ports.length := by
    rw [hports', List.length_map, ← e.hsites, List.length_map]
    have := hP'.le_sites_length
    wr_omega
  have hord' : ∀ i : Fin R''.cells.length, i ≠ i₀' → R''.cells[i].IsOrdinary := by
    intro i hi
    have hi' : i.1 < (E₀ ++ Brel.cells).length := by simp only [List.length_append]; wr_omega
    have hports_i : R''.cells[i].ports = (E₀ ++ Brel.cells)[i.1].ports :=
      congrArg Prod.fst (Cell.data_getElem_of_map_eq hdata i.2 hi')
    show R''.cells[i].ports.length ≤ 3
    rw [hports_i]
    by_cases hlt : i.1 < E₀.length
    · rw [List.getElem_append_left hlt]
      obtain ⟨k, hk, hki, hkeq⟩ := List.mem_eraseIdx_iff_getElem.mp (List.getElem_mem hlt)
      rw [← hkeq]
      exact St.hord ⟨k, hk⟩ (fun h => hki (congrArg Fin.val h))
    · rw [List.getElem_append_right (by wr_omega)]
      have hidx : i.1 - E₀.length < B.cells.length := by wr_omega
      simp only [Brel, Rendition.relabel, List.getElem_map, List.length_map]
      refine hBord ⟨i.1 - E₀.length, hidx⟩ (fun h => hi (Fin.ext ?_))
      have h' : i.1 - E₀.length = B.center := h
      simp only [i₀']
      wr_omega
  -- The cells of `keep` stay.
  have hkeep' : keep ⊆ (R''.cells.eraseIdx i₀').map Cell.data := by
    rw [← List.eraseIdx_map, hdata, List.map_append,
      List.eraseIdx_append_of_length_le (by simp only [List.length_map, i₀']; wr_omega)]
    exact List.Subset.trans St.hkeep (List.subset_append_left _ _)
  -- The society of the next disk, embedded in `G`.
  let emb' : SocietyEmbed S' G {v | v ∈ R''.cells[i₀'].verts} {e | e ∈ R''.cells[i₀'].edges}
      R''.cells[i₀'].ports :=
    e.comp St.emb (fun v => by
        show v ∈ R''.cells[i₀'].verts ↔ _
        rw [hverts', List.mem_map]; rfl)
      (fun j => by
        show j ∈ R''.cells[i₀'].edges ↔ _
        rw [hedges', List.mem_map]; rfl) hports'.symm
  -- The sets of vertices.
  have hA' : St.A ∪ Z.image St.emb.vEmb ⊆ Finset.range G.n := by
    refine Finset.union_subset St.hA fun z hz => ?_
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (St.emb.hv_lt _ (hZ z₀ hz₀).1)
  have hAcard' : (St.A ∪ Z.image St.emb.vEmb).card ≤ a + D p :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add St.hAcard (Finset.card_image_le.trans hZcard))
  have hRen' : R''.IsRenditionOff G (St.A ∪ Z.image St.emb.vEmb) := by
    have hset : ((Finset.range G.n \ St.A : Finset ℕ) \ Z.image St.emb.vEmb : Finset ℕ) =
        (Finset.range G.n \ (St.A ∪ Z.image St.emb.vEmb) : Finset ℕ) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    unfold SurfaceRendition.IsRenditionOff
    rw [← hset]
    exact hR''
  -- The invariant of the next stage.
  have hext' : ∀ (pairs' : List (ℕ × ℕ)) (F' : List Path),
      IsRayLinkage S' (fun i : Fin n => P' ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩) pairs' F'
        (T'.ringOuter hR' arcChoice' (hN'.restrict n (by wr_omega)) ⟨n - 1, by wr_omega⟩) →
      ∃ Fx : List Path,
        IsRayLinkage St.S St.P (pairs'.map fun q => (gapIndex gap q.1, gapIndex gap q.2)) Fx
          (St.T.ringOuter St.hRc St.arcChoice St.hN ⟨s - 1, by wr_omega⟩) ∧
        ∀ f ∈ Fx, ∀ φ t,
          Disjoint {v | v ∈ f.verts}
            {v | v ∈ (letterPath L (D p * n) φ.1 (sel107 φ t).1).verts} := by
    intro pairs' F' hF'
    have hF'' : IsRayLinkage S' P' pairs' F'
        (T'.ringOuter hR' arcChoice' hN' ⟨n - 1, by wr_omega⟩) := hF'
    have hsup := TracedMap.IsRayLinkage.supported hCyl' hP' hF''
      (k := ⟨3 * n - 1, by wr_omega⟩) (Fin.mk_le_mk.mpr (by wr_omega))
    obtain ⟨hlink, hdisj⟩ := hext pairs' F' hF''.1 hF''.2.1 hF''.2.2.1 hsup
    exact ⟨_, hlink.mono (TracedMap.ringOuter_anti St.arcChoice St.hN
      (Fin.mk_le_mk.mpr (by wr_omega))), hdisj⟩
  have hinv' := hit_inv St.hCyl St.hs St.hP St.inv (Nat.mul_pos hD (by wr_omega)) (by wr_omega) hMn
    (by wr_omega) (c := ⟨c, by wr_omega⟩) (by simp only; wr_omega) hL gap (fun _ => rfl) sel107 hsel107 hext'
  exact {
    w := St.w ++ [ℓ]
    hw := by rw [List.length_append, St.hw]; rfl
    A := St.A ∪ Z.image St.emb.vEmb
    hA := hA'
    hAcard := hAcard'
    R := R''
    hRen := hRen'
    i₀ := i₀'
    h4 := h4'
    hord := hord'
    hχ := by rw [hχ'', St.hχ, SurfaceWord.eulerChar_append, ← hBχ]; rfl
    hor := hor''.trans ((and_congr St.hor hBor).trans
      (by rw [SurfaceWord.isOrientable_append, Bool.and_eq_true]))
    hkeep := hkeep'
    S := S'
    hS := hS'
    emb := emb'
    Rc := R'
    T := T'
    hRc := hR'
    hCyl := hCyl'
    arcChoice := arcChoice'
    hs := by wr_omega
    C := fun i => C' ⟨i.1, Nat.lt_of_lt_of_le i.2 (by wr_omega)⟩
    hN := hN'.restrict n (by wr_omega)
    P := fun i => P' ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩
    hP := hP'.restrict n (by wr_omega) (by wr_omega) n le_rfl
    inv := hinv' }

end Stage

end

end MinorDecomp

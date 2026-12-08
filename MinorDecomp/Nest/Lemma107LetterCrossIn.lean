module

public import MinorDecomp.Nest.Lemma107LetterCrop
public import MinorDecomp.Nest.Lemma107Full
import all MinorDecomp.Nest.Lemma107PlanarTop
import MinorDecomp.Wram.FastArithHook

/-!
# The input of Lemma 10.7 for one crosscap, in the form of the restriction

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) gets a crosscap family as a
linkage `L` on the radial paths `P`: path `j` joins the radial path of block position `j` (boundary
`X`) to the radial path of block position `r + j` (boundary `Y`), and it agrees with these radial
paths outside the cycle `C_c`. The gap radial paths of the opening come after both boundaries.

The restriction of the family (`runLetterCrossExtract`) takes its paths and radial paths as
functions and its radial paths in the order `X`, first gap, `Y`, second gap. Here we read them off
the input: the `X` radial paths are the radial paths of the first block, the `Y` radial paths those
of the second block, the first gap is empty, and the second gap holds the gap radial paths
(`letterCrossExtract_of_kind`).
-/

namespace MinorDecomp

@[expose] public section

/-- A crosscap has two blocks. -/
theorem letterCross_blocks : (BandKind.letter .crosscap).blocks = 2 := rfl

/-- The pairs of a crosscap: position `j` of the first block with position `r + j`. -/
theorem letterCross_pairs (r : ℕ) :
    (BandKind.letter .crosscap).pairs r = (List.range r).map fun j => (j, r + j) := by
  simp [BandKind.pairs, surfaceWordPairs, surfaceWordPairsAux]

section Blk

variable {K r : ℕ} (blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K)

/-- The radial path of position `j` of boundary `X`: block position `j`. -/
def letterBlkX (j : Fin r) : Fin K := blk ⟨j.1, by rw [letterCross_blocks]; wr_omega⟩

/-- The radial path of position `j` of boundary `Y`: block position `r + j`. -/
def letterBlkY (j : Fin r) : Fin K := blk ⟨r + j.1, by rw [letterCross_blocks]; wr_omega⟩

/-- The radial path pairs of a crosscap: the `X` radial path `j` with the `Y` radial path `j`. -/
theorem letterCross_bandRayPairs :
    bandRayPairs (.letter .crosscap) r blk =
      (List.finRange r).map fun j => ((letterBlkX blk j).1, (letterBlkY blk j).1) := by
  unfold bandRayPairs
  rw [letterCross_pairs, List.map_map]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Function.comp_apply,
    blkIdx, letterBlkX, letterBlkY]
  simp only [List.length_map, List.length_range] at h1
  have h3 : i < (BandKind.letter .crosscap).blocks * r := by rw [letterCross_blocks]; wr_omega
  have h4 : r + i < (BandKind.letter .crosscap).blocks * r := by rw [letterCross_blocks]; wr_omega
  simp only [h3, h4, ↓reduceDIte]
  rfl

/-- The radial path indices of the crosscap in index order: boundary `X`, boundary `Y`, then the gap
radial paths. -/
def letterCrossIdx {g2 : ℕ} (gp : Fin g2 → Fin K) (t : Fin (r + 0 + r + g2)) : Fin K :=
  if h : t.1 < r then letterBlkX blk ⟨t.1, h⟩
  else if h2 : t.1 < r + r then letterBlkY blk ⟨t.1 - r, by wr_omega⟩
  else gp ⟨t.1 - (r + r), by have := t.2; wr_omega⟩

/-- The radial path indices come in increasing order. -/
theorem letterCrossIdx_strictMono (hblk : StrictMono blk) {g2 : ℕ} {gp : Fin g2 → Fin K}
    (hgp : StrictMono gp) (hin : ∀ k i, (blk i).1 < (gp k).1) :
    StrictMono (letterCrossIdx blk gp) := by
  intro a b hab
  have hab' : a.1 < b.1 := hab
  have hb := b.2
  unfold letterCrossIdx letterBlkX letterBlkY
  by_cases ha1 : a.1 < r
  · by_cases hb1 : b.1 < r
    · simp only [ha1, hb1, ↓reduceDIte]
      exact hblk (Fin.mk_lt_mk.mpr hab')
    · by_cases hb2 : b.1 < r + r
      · simp only [ha1, hb1, hb2, ↓reduceDIte]
        exact hblk (Fin.mk_lt_mk.mpr (by wr_omega))
      · simp only [ha1, hb1, hb2, ↓reduceDIte]
        exact hin _ _
  · by_cases ha2 : a.1 < r + r
    · have hb1 : ¬ b.1 < r := by wr_omega
      by_cases hb2 : b.1 < r + r
      · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
        exact hblk (Fin.mk_lt_mk.mpr (by wr_omega))
      · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
        exact hin _ _
    · have hb1 : ¬ b.1 < r := by wr_omega
      have hb2 : ¬ b.1 < r + r := by wr_omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
      exact hgp (Fin.mk_lt_mk.mpr (by wr_omega))

end Blk

section Rays

variable {K r : ℕ} (P : Fin K → Path) (blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K)
  {g2 : ℕ} (gp : Fin g2 → Fin K)

/-- The radial paths of the crosscap in the order of `runLetterCrossExtract`: boundary `X`, no
radial paths in the first gap, boundary `Y`, then the gap radial paths. -/
theorem letterCross_all_eq :
    List.ofFn (fun j => P (letterBlkX blk j)) ++ List.ofFn (Fin.elim0 : Fin 0 → Path) ++
        List.ofFn (fun j => P (letterBlkY blk j)) ++ List.ofFn (fun k => P (gp k)) =
      List.ofFn fun t => P (letterCrossIdx blk gp t) := by
  apply List.ext_getElem (by simp; wr_omega)
  intro t h1 h2
  simp only [List.length_append, List.length_ofFn] at h1
  simp only [List.getElem_ofFn, letterCrossIdx]
  by_cases ht1 : t < r
  · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
      List.getElem_append_left (by simp; wr_omega)]
    simp [ht1]
  · by_cases ht2 : t < r + r
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp [ht1, ht2]
    · rw [List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_append, List.length_ofFn, List.getElem_ofFn, ht1, ht2,
        ↓reduceDIte]
      congr 2

/-- The boundary radial paths, two for each pair: `X` radial path `j`, then `Y` radial path `j`. -/
def letterCrossSel : List (Fin K) :=
  (List.finRange r).flatMap fun j => [letterBlkX blk j, letterBlkY blk j]

/-- The radial paths selected by the pairs are the boundary radial paths. -/
theorem letterCross_selectedRays :
    selectedRays P (bandRayPairs (.letter .crosscap) r blk) = (letterCrossSel blk).map P := by
  rw [letterCross_bandRayPairs, selectedRays, List.flatMap_map, letterCrossSel, List.map_flatMap]
  congr 1
  funext j
  have h : (letterBlkX blk j).1 < K ∧ (letterBlkY blk j).1 < K :=
    ⟨(letterBlkX blk j).2, (letterBlkY blk j).2⟩
  simp only [h, and_self, ↓reduceDIte]
  rfl

/-- No boundary radial path is selected twice. -/
theorem letterCrossSel_nodup (hblk : StrictMono blk) : (letterCrossSel blk).Nodup := by
  unfold letterCrossSel
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_singleton, letterBlkX, letterBlkY]
    intro h
    have h1 : j.1 = r + j.1 := Fin.mk.inj_iff.mp (hblk.injective h)
    have := j.2
    wr_omega
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange r)
    intro j j' _ _ hjj u hu hu'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hu'
    have hne : j.1 ≠ j'.1 := fun h => hjj (Fin.ext h)
    rcases hu with rfl | rfl <;> rcases hu' with h | h <;>
    · have h1 := Fin.mk.inj_iff.mp (hblk.injective h)
      have := j.2
      have := j'.2
      wr_omega

/-- The `X` radial path `j` is selected. -/
theorem letterBlkX_mem_sel (j : Fin r) : letterBlkX blk j ∈ letterCrossSel blk :=
  List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩

/-- The `Y` radial path `j` is selected. -/
theorem letterBlkY_mem_sel (j : Fin r) : letterBlkY blk j ∈ letterCrossSel blk :=
  List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp⟩

end Rays

section Extract

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle}
  {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} (hP : T.IsRays hR arcChoice hN hs P)
  {r : ℕ} {blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K} (hblk : StrictMono blk)
  {g2 : ℕ} {gp : Fin g2 → Fin K} (hgp : StrictMono gp) (hin : ∀ k i, (blk i).1 < (gp k).1)
include hP hblk hgp hin

/-- The radial paths of the crosscap are disjoint. -/
theorem letterCross_all_disj :
    let all : List Path := List.ofFn (fun j => P (letterBlkX blk j)) ++
      List.ofFn (Fin.elim0 : Fin 0 → Path) ++ List.ofFn (fun j => P (letterBlkY blk j)) ++
      List.ofFn (fun k => P (gp k))
    ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts} := by
  intro all a b hab
  have heq := letterCross_all_eq P blk gp
  have ha : all[a] = P (letterCrossIdx blk gp ⟨a.1, by have := a.2; simp [all] at this; wr_omega⟩) :=
    by simp only [all, Fin.getElem_fin, List.getElem_of_eq heq, List.getElem_ofFn]
  have hb : all[b] = P (letterCrossIdx blk gp ⟨b.1, by have := b.2; simp [all] at this; wr_omega⟩) :=
    by simp only [all, Fin.getElem_fin, List.getElem_of_eq heq, List.getElem_ofFn]
  rw [ha, hb]
  refine hP.2.1 _ _ fun h => hab (Fin.ext ?_)
  exact Fin.mk.inj_iff.mp ((letterCrossIdx_strictMono blk hblk hgp hin).injective h)

/-- The radial paths of the crosscap come around the society in the order `X`, `Y`, gap radial
paths. -/
theorem letterCross_all_cyc :
    let all : List Path := List.ofFn (fun j => P (letterBlkX blk j)) ++
      List.ofFn (Fin.elim0 : Fin 0 → Path) ++ List.ofFn (fun j => P (letterBlkY blk j)) ++
      List.ofFn (fun k => P (gp k))
    CyclicSublist (all.map Path.first) S.sites := by
  intro all
  have heq : all.map Path.first = List.ofFn fun t => (P (letterCrossIdx blk gp t)).first := by
    simp only [all, letterCross_all_eq, List.map_ofFn]
    rfl
  rw [heq]
  exact CyclicSublist.of_sublist_left
    (sublist_ofFn_strictMono _ (letterCrossIdx_strictMono blk hblk hgp hin) fun i => (P i).first)
    hP.2.2

end Extract

/-- A crosscap of width `r` has `r` pairs. -/
theorem letterCross_pairs_len {K r : ℕ}
    (blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K) :
    (bandRayPairs (.letter .crosscap) r blk).length = r := by
  rw [letterCross_bandRayPairs]; simp

section Link

variable {S : Society} {K r : ℕ} {P : Fin K → Path}
  {blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K} {L : List Path} {O : Subgraph}
  (hL : L.length = ((BandKind.letter .crosscap).pairs r).length)
  (hlink : IsRayLinkage S P (bandRayPairs (.letter .crosscap) r blk) L O)
include hL hlink

omit hlink in
/-- The linkage has one path for each pair. -/
theorem letterCross_L_len : L.length = r := by
  rw [hL, letterCross_pairs]; simp

omit hL in
/-- Path `j` of the linkage joins `X` radial path `j` to `Y` radial path `j`. -/
theorem letterCross_L_spec (j : Fin r) :
    (L.getD j.1 ⟨[], []⟩).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
    (L.getD j.1 ⟨[], []⟩).first = (P (letterBlkX blk j)).first ∧
    (L.getD j.1 ⟨[], []⟩).last = (P (letterBlkY blk j)).first := by
  have hlen := letterCross_pairs_len blk
  obtain ⟨hpath, hf, hl, -⟩ := hlink.2.1.2.1 j.1 (by wr_omega)
  have hpj : (bandRayPairs (.letter .crosscap) r blk)[j.1]'(by wr_omega) =
      ((letterBlkX blk j).1, (letterBlkY blk j).1) := by
    simp only [letterCross_bandRayPairs, List.getElem_map, List.getElem_finRange]
    rfl
  simp only [hpj] at hf hl
  refine ⟨hpath, ?_, ?_⟩
  · rw [hf, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  · rw [hl, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

omit hL in
/-- The paths of the linkage are disjoint. -/
theorem letterCross_L_disj (i j : ℕ) (hi : i < r) (hj : j < r) (hij : i ≠ j) :
    Disjoint {v | v ∈ (L.getD i ⟨[], []⟩).verts} {v | v ∈ (L.getD j ⟨[], []⟩).verts} := by
  have hlen := letterCross_pairs_len blk
  exact hlink.2.1.2.2 i (by wr_omega) j (by wr_omega) hij

omit hL in
/-- The linkage agrees with its boundary radial paths on `O`. -/
theorem letterCross_cot :
    IsCoterminal L (List.ofFn fun t : Fin (letterCrossSel blk).length => P (letterCrossSel blk)[t])
      O := by
  have h := hlink.2.2.2
  rw [letterCross_selectedRays] at h
  have heq : List.ofFn (fun t : Fin (letterCrossSel blk).length => P (letterCrossSel blk)[t]) =
      (letterCrossSel blk).map P := by
    apply List.ext_getElem (by simp); intro i h1 h2; simp
  rw [heq]; exact h

end Link

section Crop

variable {S : Society} {K r : ℕ} {P : Fin K → Path}
  {blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K} {L : List Path} {O : Subgraph}
  (hL : L.length = ((BandKind.letter .crosscap).pairs r).length)
  (hlink : IsRayLinkage S P (bandRayPairs (.letter .crosscap) r blk) L O)
  (hblk : StrictMono blk)
include hL hlink

/-- The paths of the linkage are paths of `S`. -/
theorem letterCross_L_path :
    ∀ q ∈ L, q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := by
  have hLlen := letterCross_L_len hL
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  have h := (letterCross_L_spec hlink ⟨i, by wr_omega⟩).1
  rwa [List.getD_eq_getElem _ _ hi] at h

/-- The paths of the linkage are disjoint, by place in the list. -/
theorem letterCross_L_disj' :
    ∀ i j : Fin L.length, i ≠ j → Disjoint {v | v ∈ L[i].verts} {v | v ∈ L[j].verts} := by
  have hLlen := letterCross_L_len hL
  intro i j hij
  have h := letterCross_L_disj hlink i.1 j.1 (by wr_omega) (by wr_omega) (fun h => hij (Fin.ext h))
  rwa [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at h

include hblk in
/-- Path `j` of the family is in the linkage, and its ends are those of its two boundary radial
paths. -/
theorem letterCross_P_in_crop : ∀ j : Fin r, L.getD j.1 ⟨[], []⟩ ∈ L ∧
    ∃ a b : Fin (letterCrossSel blk).length, a ≠ b ∧
      P (letterCrossSel blk)[a] = P (letterBlkX blk j) ∧
      P (letterCrossSel blk)[b] = P (letterBlkY blk j) ∧
      (L.getD j.1 ⟨[], []⟩).first = (P (letterBlkX blk j)).first ∧
      (L.getD j.1 ⟨[], []⟩).last = (P (letterBlkY blk j)).first := by
  have hLlen := letterCross_L_len hL
  intro j
  obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.mp (letterBlkX_mem_sel blk j)
  obtain ⟨b, hb, hbe⟩ := List.mem_iff_getElem.mp (letterBlkY_mem_sel blk j)
  obtain ⟨-, hf, hl⟩ := letterCross_L_spec hlink j
  refine ⟨?_, ⟨a, ha⟩, ⟨b, hb⟩, fun h => ?_, by simp [hae], by simp [hbe], hf, hl⟩
  · rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  · have hab : a = b := congrArg Fin.val h
    subst hab
    have h1 : letterBlkX blk j = letterBlkY blk j := hae.symm.trans hbe
    have h2 : j.1 = r + j.1 := Fin.mk.inj_iff.mp (hblk.injective h1)
    have := j.2
    wr_omega

omit hL in
/-- The paths of the family are disjoint. -/
theorem letterCross_P_disj : ∀ i j : Fin r, i ≠ j →
    Disjoint {v | v ∈ (L.getD i.1 ⟨[], []⟩).verts} {v | v ∈ (L.getD j.1 ⟨[], []⟩).verts} :=
  fun i j hij => letterCross_L_disj hlink i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h))

end Crop

section Run

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle}
  {hN : T.IsNest hR C}

set_option maxHeartbeats 1000000 in
/-- **The restriction of a crosscap family from the input of Lemma 10.7**. The paths of
the family are the paths of the linkage, the `X` radial paths are the radial paths of the first
block, the `Y` radial paths those of the second block, and the second gap holds the gap radial
paths. There are no radial paths in the first gap. -/
theorem letterCrossExtract_of_kind (hX : Wall.Lemma106CrosscapStatement) {p n : ℕ} (hp : 5 ≤ p)
    (hn : 10 ≤ n) (hS : S.IsValid) (hK : ¬ (completeGraph p).HasMinor S.graph)
    (hCyl : R.IsCylindrical) {K : ℕ} {P : Fin K → Path} (hP : T.IsRays hR arcChoice hN hs P)
    (c : Fin s) (hc : c.1 + wallBandStepD p * n < s) {r : ℕ} (hr : wallBandStepD p * n ≤ r)
    {blk : Fin ((BandKind.letter .crosscap).blocks * r) → Fin K} (hblk : StrictMono blk)
    {L : List Path} (hL : L.length = ((BandKind.letter .crosscap).pairs r).length)
    (hlink : IsRayLinkage S P (bandRayPairs (.letter .crosscap) r blk) L
      (T.ringOuter hR arcChoice hN c))
    {g2 : ℕ} {gp : Fin g2 → Fin K} (hgp : StrictMono gp) (hin : ∀ k i, (blk i).1 < (gp k).1) :
    Nonempty (LetterCrossExtract T hR arcChoice hn hs hN hc (fun j : Fin r => L.getD j.1 ⟨[], []⟩)
      (fun j => P (letterBlkX blk j)) (fun j => P (letterBlkY blk j)) Fin.elim0
      (fun k => P (gp k))) := by
  refine runLetterCrossExtract hX T hS hR hCyl arcChoice hp hn hs hN hc hK hr _ _ _ _ _
    (fun j => hP.1 _) (fun j => hP.1 _) (fun j => j.elim0) (fun k => hP.1 _)
    (letterCross_all_disj hP hblk hgp hin) (letterCross_all_cyc hP hblk hgp hin) L
    (fun t : Fin (letterCrossSel blk).length => P (letterCrossSel blk)[t])
    (letterCross_L_path hL hlink) (letterCross_L_disj' hL hlink) (fun t => hP.1 _) ?_
    (letterCross_cot hlink) (letterCross_P_in_crop hL hlink hblk) (letterCross_P_disj hlink)
  intro a b hab
  refine hP.2.1 _ _ fun h => hab (Fin.ext ?_)
  exact (List.Nodup.getElem_inj_iff (letterCrossSel_nodup blk hblk)).mp h

end Run

end

end MinorDecomp

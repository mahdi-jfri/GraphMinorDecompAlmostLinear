module

public import MinorDecomp.Nest.Lemma107LetterCrossFlags
import MinorDecomp.Wram.FastArithHook

/-!
# The runs of a level cycle of a crosscap across the seams

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) reads the side of each trace
from the way the level cycle `D_l` crosses the four seams of the cycle of pieces. The seams are the
parts of the boundaries of `Ω_g` between the corners, and `D_l` meets `Ω_g` only on the four radial
paths of its two paths, from their first contact with `Ω_g` to their restriction points.

Here we find these four runs on `D_l` by their places (`level_runs`). The level cycle is glued
from the middle of path `A`, the arc `arcG` backwards, the middle of path `B`, and the arc `arcW`
(`hD_eq`). So the places of a radial path on `D_l` are read from the places on a path middle
(`letterMid_verts_X`, `letterMid_verts_Y`) and on a glued cycle (`letterGlue_verts_1`,
`letterGlue_verts_3`). We also find the edges of `D_l` just before and just after each run.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Places along a path middle and along a glued cycle -/

section Places

variable {X Mid Y : Path} {ax bx ay by_ : ℕ}

/-- The number of vertices of a path middle. -/
theorem letterMid_verts_length :
    (letterMid X ax bx Mid Y ay by_).verts.length =
      (bx - ax + 1) + (Mid.verts.length - 1) + (by_ - ay) := by
  simp [letterMid, Path.append, Path.reverse, Path.subpath]; wr_omega

/-- The number of edges of a path middle. -/
theorem letterMid_edges_length :
    (letterMid X ax bx Mid Y ay by_).edges.length =
      (bx - ax) + Mid.edges.length + (by_ - ay) := by
  simp [letterMid, Path.append, Path.reverse, Path.subpath]; wr_omega

/-- The middle starts along `X` from `ax`. -/
theorem letterMid_verts_X {d : ℕ} (hd : d ≤ bx - ax) :
    (letterMid X ax bx Mid Y ay by_).verts.getD d 0 = X.verts.getD (ax + d) 0 := by
  simp only [letterMid, Path.append, Path.reverse, Path.subpath, List.getD_eq_getElem?_getD,
    List.append_assoc]
  rw [List.getElem?_append_left (by simp; wr_omega)]
  simp [List.getElem?_map, List.getElem?_range (by wr_omega : d < bx - ax + 1)]

/-- The edges of the middle start along `X` from `ax`. -/
theorem letterMid_edges_X {d : ℕ} (hd : d < bx - ax) :
    (letterMid X ax bx Mid Y ay by_).edges.getD d 0 = X.edges.getD (ax + d) 0 := by
  simp only [letterMid, Path.append, Path.reverse, Path.subpath, List.getD_eq_getElem?_getD,
    List.append_assoc]
  rw [List.getElem?_append_left (by simp; wr_omega)]
  simp [List.getElem?_map, List.getElem?_range hd]

/-- Then come the edges of `Mid`. -/
theorem letterMid_edges_mid {d : ℕ} (hd : d < Mid.edges.length) :
    (letterMid X ax bx Mid Y ay by_).edges.getD (bx - ax + d) 0 = Mid.edges.getD d 0 := by
  simp only [letterMid, Path.append, Path.reverse, Path.subpath, List.getD_eq_getElem?_getD,
    List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; wr_omega)]
  simp

/-- The middle ends along `Y` backwards to `ay`. -/
theorem letterMid_verts_Y {d : ℕ} (hd : d < by_ - ay) :
    (letterMid X ax bx Mid Y ay by_).verts.getD
      ((letterMid X ax bx Mid Y ay by_).verts.length - 1 - d) 0 = Y.verts.getD (ay + d) 0 := by
  rw [letterMid_verts_length]
  simp only [letterMid, Path.append, Path.reverse, Path.subpath, List.getD_eq_getElem?_getD,
    List.append_assoc]
  rw [List.getElem?_append_right (by simp; wr_omega), List.getElem?_append_right (by simp; wr_omega)]
  rw [List.getElem?_tail, List.getElem?_reverse (by simp; wr_omega)]
  simp only [List.length_map, List.length_range, List.length_tail]
  rw [List.getElem?_map, List.getElem?_range (by wr_omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 2
  wr_omega

/-- The vertex of the middle before the part along `Y` is the last vertex of `Mid`. -/
theorem letterMid_verts_midLast (hM : 2 ≤ Mid.verts.length) :
    (letterMid X ax bx Mid Y ay by_).verts.getD
      ((letterMid X ax bx Mid Y ay by_).verts.length - 1 - (by_ - ay)) 0 =
      Mid.verts.getD (Mid.verts.length - 1) 0 := by
  rw [letterMid_verts_length]
  simp only [letterMid, Path.append, Path.reverse, Path.subpath, List.getD_eq_getElem?_getD,
    List.append_assoc]
  rw [List.getElem?_append_right (by simp; wr_omega), List.getElem?_append_left (by simp; wr_omega),
    List.getElem?_tail]
  simp only [List.length_map, List.length_range]
  congr 2
  wr_omega

/-- The edges of the middle end along `Y` backwards to `ay`. -/
theorem letterMid_edges_Y {d : ℕ} (hd : d < by_ - ay) :
    (letterMid X ax bx Mid Y ay by_).edges.getD
      ((letterMid X ax bx Mid Y ay by_).edges.length - 1 - d) 0 = Y.edges.getD (ay + d) 0 := by
  rw [letterMid_edges_length]
  simp only [letterMid, Path.append, Path.reverse, Path.subpath, List.getD_eq_getElem?_getD,
    List.append_assoc]
  rw [List.getElem?_append_right (by simp; wr_omega), List.getElem?_append_right (by simp; wr_omega)]
  rw [List.getElem?_reverse (by simp; wr_omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (by wr_omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 2
  wr_omega

/-- The last edge of `Mid` comes just before the part along `Y`. -/
theorem letterMid_edges_midLast (hM : 1 ≤ Mid.edges.length) :
    (letterMid X ax bx Mid Y ay by_).edges.getD
      ((letterMid X ax bx Mid Y ay by_).edges.length - 1 - (by_ - ay)) 0 =
      Mid.edges.getD (Mid.edges.length - 1) 0 := by
  have h := letterMid_edges_mid (X := X) (Mid := Mid) (Y := Y) (ax := ax) (bx := bx) (ay := ay)
    (by_ := by_) (d := Mid.edges.length - 1) (by wr_omega)
  rw [letterMid_edges_length]
  rw [← h]
  congr 1
  wr_omega

end Places

section Glue

variable {Q₁ Q₂ Q₃ Q₄ : Path}

/-- The vertices of a cycle glued from four parts. -/
theorem letterGlue_verts :
    (gluePathsToCycle [Q₁, Q₂, Q₃, Q₄]).verts =
      Q₁.verts.dropLast ++ (Q₂.verts.dropLast ++ (Q₃.verts.dropLast ++ Q₄.verts.dropLast)) := by
  simp [gluePathsToCycle]

/-- The edges of a cycle glued from four parts. -/
theorem letterGlue_edges :
    (gluePathsToCycle [Q₁, Q₂, Q₃, Q₄]).edges =
      Q₁.edges ++ (Q₂.edges ++ (Q₃.edges ++ Q₄.edges)) := by
  simp [gluePathsToCycle]

/-- The number of vertices of a cycle glued from four parts. -/
theorem letterGlue_verts_length :
    (gluePathsToCycle [Q₁, Q₂, Q₃, Q₄]).verts.length =
      (Q₁.verts.length - 1) + (Q₂.verts.length - 1) + (Q₃.verts.length - 1) +
        (Q₄.verts.length - 1) := by
  rw [letterGlue_verts]
  simp only [List.length_append, List.length_dropLast]
  wr_omega

/-- The glued cycle starts along the first part. -/
theorem letterGlue_verts_1 {d : ℕ} (hd : d < Q₁.verts.length - 1) :
    (gluePathsToCycle [Q₁, Q₂, Q₃, Q₄]).verts.getD d 0 = Q₁.verts.getD d 0 := by
  rw [letterGlue_verts, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; wr_omega), List.getElem?_dropLast]
  simp [hd]

/-- The glued cycle runs along the third part after the first two. -/
theorem letterGlue_verts_3 {d : ℕ} (hd : d < Q₃.verts.length - 1) :
    (gluePathsToCycle [Q₁, Q₂, Q₃, Q₄]).verts.getD
      ((Q₁.verts.length - 1) + (Q₂.verts.length - 1) + d) 0 = Q₃.verts.getD d 0 := by
  rw [letterGlue_verts, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp; wr_omega), List.getElem?_append_right (by simp; wr_omega),
    List.getElem?_append_left (by simp; wr_omega), List.getElem?_dropLast]
  simp only [List.length_dropLast]
  rw [ite_eq_left (by wr_omega)]
  congr 2
  wr_omega

/-- The edges of the glued cycle start with those of the first part. -/
theorem letterGlue_edges_1 {d : ℕ} (hd : d < Q₁.edges.length) :
    (gluePathsToCycle [Q₁, Q₂, Q₃, Q₄]).edges.getD d 0 = Q₁.edges.getD d 0 := by
  rw [letterGlue_edges, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hd]

/-- The edges of the third part follow those of the first two. -/
theorem letterGlue_edges_3 {d : ℕ} (hd : d < Q₃.edges.length) :
    (gluePathsToCycle [Q₁, Q₂, Q₃, Q₄]).edges.getD (Q₁.edges.length + Q₂.edges.length + d) 0 =
      Q₃.edges.getD d 0 := by
  rw [letterGlue_edges, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by wr_omega), List.getElem?_append_right (by wr_omega),
    List.getElem?_append_left (by wr_omega)]
  congr 2
  wr_omega

end Glue

/-- The last vertex of a path, read by its place. -/
theorem letter_getD_last (P : Path) : P.verts.getD (P.verts.length - 1) 0 = P.last := by
  simp [Path.last, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    List.getD_eq_getElem?_getD]

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-- The path middle of path `k` at level `i`: up `radX k` from its contact with the cycle, along
the pushed path, and down `radY k` to its contact with the cycle. -/
abbrev railMid (i : Fin (3 * n + 3)) (k : Fin (8 * n)) : Path :=
  letterMid (su.radX k) (su.cyc.ax i k) (su.ext.bX0 (su.ext.sel k))
    (su.ext.rc.emb.pushPath (su.ext.st.rails k)) (su.radY k) (su.cyc.ay i k)
    (su.ext.bY0 (su.ext.sel k))

/-- The part of `radX k` from its first contact with `Ω_g` to its restriction point. -/
abbrev segX (k : Fin (8 * n)) : Path := (su.radX k).subpath (su.fX k) (su.ext.bX0 (su.ext.sel k))

/-- The part of `radY k` from its first contact with `Ω_g` to its restriction point. -/
abbrev segY (k : Fin (8 * n)) : Path := (su.radY k).subpath (su.fY k) (su.ext.bY0 (su.ext.sel k))

/-- **The four runs of level `i` across the seams**: run `0` is on `radX B`, run `1` on `radY A`,
run `2` on `radX A` and run `3` on `radY B`, where `A` and `B` are the two paths of the level. -/
abbrev seg (i : Fin (3 * n + 3)) : Fin 4 → Path :=
  letterFin4 (su.segX (letterRailB hn i)) (su.segY (letterRailA hn i)) (su.segX (letterRailA hn i))
    (su.segY (letterRailB hn i))

/-- Down the end of a path middle along `radY k`, up to the restriction point. -/
theorem railMid_Y (i : Fin (3 * n + 3)) {k : Fin (8 * n)} (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ 8 * n - 3)
    {d : ℕ} (hd : d ≤ su.ext.bY0 (su.ext.sel k) - su.cyc.ay i k) :
    (su.railMid i k).verts.getD ((su.railMid i k).verts.length - 1 - d) 0 =
      (su.radY k).verts.getD (su.cyc.ay i k + d) 0 := by
  rcases lt_or_eq_of_le hd with hd | hd
  · exact letterMid_verts_Y hd
  · obtain ⟨-, h2, -, hl, -⟩ := su.rail_props k hk1 hk2
    rw [hd, letterMid_verts_midLast h2, letter_getD_last, hl]
    have := su.cyc.hay i k
    have hb := su.ext.hbY0 (su.ext.sel k)
    simp only [radY] at hb ⊢
    rw [show su.cyc.ay i k + (su.ext.bY0 (su.ext.sel k) - su.cyc.ay i k) =
      su.ext.bY0 (su.ext.sel k) by wr_omega, List.getD_eq_getElem _ _ (by wr_omega)]
    rfl

/-- The lengths of the path middle of an inner path. -/
theorem railMid_lengths (i : Fin (3 * n + 3)) {k : Fin (8 * n)} (hk1 : 2 ≤ k.1)
    (hk2 : k.1 ≤ 8 * n - 3) :
    (su.railMid i k).verts.length = (su.ext.bX0 (su.ext.sel k) - su.cyc.ax i k + 1) +
      ((su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts.length - 1) +
      (su.ext.bY0 (su.ext.sel k) - su.cyc.ay i k) ∧
    (su.railMid i k).edges.length + 1 = (su.railMid i k).verts.length ∧
    2 ≤ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts.length ∧
    (su.ext.rc.emb.pushPath (su.ext.st.rails k)).edges.length + 1 =
      (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts.length := by
  obtain ⟨hQ, h2, -⟩ := su.rail_props k hk1 hk2
  refine ⟨letterMid_verts_length, ?_, h2, hQ.2.2.1⟩
  rw [letterMid_verts_length, letterMid_edges_length]
  have := hQ.2.2.1
  wr_omega

/-- The places on level cycle `i` of the vertices of the four radial paths, between the contact with
the cycle and the restriction point. The level cycle runs up `radX A`, along path `A`, down
`radY A`, back along `arcG`, up `radX B`, along path `B`, down `radY B`, and along `arcW`. -/
theorem D_places (i : Fin (3 * n + 3)) :
    let A := letterRailA hn i
    let B := letterRailB hn i
    let LA := (su.railMid i A).verts.length
    let OB := (LA - 1) + ((su.cyc.arcG i).verts.length - 1)
    let LB := (su.railMid i B).verts.length
    (su.cyc.D i).verts.length = OB + (LB - 1) + ((su.cyc.arcW i).verts.length - 1) ∧
    (∀ q, su.cyc.ax i A ≤ q → q ≤ su.ext.bX0 (su.ext.sel A) →
      (su.cyc.D i).verts.getD (q - su.cyc.ax i A) 0 = (su.radX A).verts.getD q 0) ∧
    (∀ q, su.cyc.ay i A < q → q ≤ su.ext.bY0 (su.ext.sel A) →
      (su.cyc.D i).verts.getD (LA - 1 - (q - su.cyc.ay i A)) 0 = (su.radY A).verts.getD q 0) ∧
    (∀ q, su.cyc.ax i B ≤ q → q ≤ su.ext.bX0 (su.ext.sel B) →
      (su.cyc.D i).verts.getD (OB + (q - su.cyc.ax i B)) 0 = (su.radX B).verts.getD q 0) ∧
    (∀ q, su.cyc.ay i B < q → q ≤ su.ext.bY0 (su.ext.sel B) →
      (su.cyc.D i).verts.getD (OB + (LB - 1 - (q - su.cyc.ay i B))) 0 =
        (su.radY B).verts.getD q 0) := by
  intro A B LA OB LB
  have hA1 : 2 ≤ A.1 := by simp only [A, letterRailA]; wr_omega
  have hA2 : A.1 ≤ 8 * n - 3 := by simp only [A, letterRailA]; have := i.2; wr_omega
  have hB1 : 2 ≤ B.1 := by simp only [B, letterRailB]; have := i.2; wr_omega
  have hB2 : B.1 ≤ 8 * n - 3 := by simp only [B, letterRailB]; wr_omega
  obtain ⟨hLA, -, hRA, -⟩ := su.railMid_lengths i hA1 hA2
  obtain ⟨hLB, -, hRB, -⟩ := su.railMid_lengths i hB1 hB2
  have hG := (su.cyc.harcG i).2.1
  have hW := (su.cyc.harcW i).2.1
  have haxA := su.cyc.hax i A
  have hayA := su.cyc.hay i A
  have haxB := su.cyc.hax i B
  have hayB := su.cyc.hay i B
  have hD : su.cyc.D i = gluePathsToCycle [su.railMid i A, (su.cyc.arcG i).reverse,
      su.railMid i B, su.cyc.arcW i] := su.cyc.hD_eq i
  have eLA : LA = (su.railMid i A).verts.length := rfl
  have eLB : LB = (su.railMid i B).verts.length := rfl
  have eOB : OB = (LA - 1) + ((su.cyc.arcG i).verts.length - 1) := rfl
  have hGr : (su.cyc.arcG i).reverse.verts.length = (su.cyc.arcG i).verts.length := by
    simp [Path.reverse]
  refine ⟨?_, fun q h1 h2 => ?_, fun q h1 h2 => ?_, fun q h1 h2 => ?_, fun q h1 h2 => ?_⟩
  · rw [hD, letterGlue_verts_length, hGr]
  · rw [hD, letterGlue_verts_1 (by change q - _ < LA - 1; wr_omega)]
    rw [letterMid_verts_X (by wr_omega)]
    congr 2
    wr_omega
  · rw [hD, letterGlue_verts_1 (by change LA - 1 - _ < LA - 1; wr_omega)]
    have := su.railMid_Y i hA1 hA2 (d := q - su.cyc.ay i A) (by wr_omega)
    rw [show su.cyc.ay i A + (q - su.cyc.ay i A) = q by wr_omega] at this
    exact this
  · rw [hD]
    have h := letterGlue_verts_3 (Q₁ := su.railMid i A) (Q₂ := (su.cyc.arcG i).reverse)
      (Q₃ := su.railMid i B) (Q₄ := su.cyc.arcW i) (d := q - su.cyc.ax i B)
      (by change q - _ < LB - 1; wr_omega)
    rw [hGr] at h
    rw [h, letterMid_verts_X (by wr_omega)]
    congr 2
    wr_omega
  · rw [hD]
    have h := letterGlue_verts_3 (Q₁ := su.railMid i A) (Q₂ := (su.cyc.arcG i).reverse)
      (Q₃ := su.railMid i B) (Q₄ := su.cyc.arcW i) (d := LB - 1 - (q - su.cyc.ay i B))
      (by change LB - 1 - _ < LB - 1; wr_omega)
    rw [hGr] at h
    rw [h]
    have := su.railMid_Y i hB1 hB2 (d := q - su.cyc.ay i B) (by wr_omega)
    rw [show su.cyc.ay i B + (q - su.cyc.ay i B) = q by wr_omega] at this
    exact this

/-- A place below the number of edges of a list gives an edge of the list. -/
theorem letter_getD_mem_edges {l : List ℕ} {d : ℕ} (hd : d < l.length) : l.getD d 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hd]; exact List.getElem_mem _

/-- The edges of level cycle `i` where it crosses `Ω_g`: before and after each of the four runs.
Before the run on `radX k` is the edge of `radX k` into its first contact, and after it the first
edge of path `k`. Before the run on `radY k` is the last edge of path `k`, and after it the edge
of `radY k` out of its first contact. -/
theorem D_edge_places (i : Fin (3 * n + 3)) :
    let A := letterRailA hn i
    let B := letterRailB hn i
    let LA := (su.railMid i A).verts.length
    let OB := (LA - 1) + ((su.cyc.arcG i).verts.length - 1)
    let LB := (su.railMid i B).verts.length
    (su.cyc.D i).edges.getD (su.fX A - su.cyc.ax i A - 1) 0 =
      (su.radX A).edges.getD (su.fX A - 1) 0 ∧
    (su.cyc.D i).edges.getD (su.ext.bX0 (su.ext.sel A) - su.cyc.ax i A) 0 ∈
      (su.ext.rc.emb.pushPath (su.ext.st.rails A)).edges ∧
    (su.cyc.D i).edges.getD (LA - 2 - (su.ext.bY0 (su.ext.sel A) - su.cyc.ay i A)) 0 ∈
      (su.ext.rc.emb.pushPath (su.ext.st.rails A)).edges ∧
    (su.cyc.D i).edges.getD (LA - 1 - (su.fY A - su.cyc.ay i A)) 0 =
      (su.radY A).edges.getD (su.fY A - 1) 0 ∧
    (su.cyc.D i).edges.getD (OB + (su.fX B - su.cyc.ax i B - 1)) 0 =
      (su.radX B).edges.getD (su.fX B - 1) 0 ∧
    (su.cyc.D i).edges.getD (OB + (su.ext.bX0 (su.ext.sel B) - su.cyc.ax i B)) 0 ∈
      (su.ext.rc.emb.pushPath (su.ext.st.rails B)).edges ∧
    (su.cyc.D i).edges.getD (OB + (LB - 2 - (su.ext.bY0 (su.ext.sel B) - su.cyc.ay i B))) 0 ∈
      (su.ext.rc.emb.pushPath (su.ext.st.rails B)).edges ∧
    (su.cyc.D i).edges.getD (OB + (LB - 1 - (su.fY B - su.cyc.ay i B))) 0 =
      (su.radY B).edges.getD (su.fY B - 1) 0 := by
  intro A B LA OB LB
  have hA1 : 2 ≤ A.1 := by simp only [A, letterRailA]; wr_omega
  have hA2 : A.1 ≤ 8 * n - 3 := by simp only [A, letterRailA]; have := i.2; wr_omega
  have hB1 : 2 ≤ B.1 := by simp only [B, letterRailB]; have := i.2; wr_omega
  have hB2 : B.1 ≤ 8 * n - 3 := by simp only [B, letterRailB]; wr_omega
  obtain ⟨hLA, hEA, hRA, hrA⟩ := su.railMid_lengths i hA1 hA2
  obtain ⟨hLB, hEB, hRB, hrB⟩ := su.railMid_lengths i hB1 hB2
  have hGp := (su.cyc.harcG i).1.2.2.1
  have hayA := su.cyc.hay i A
  have hayB := su.cyc.hay i B
  have h1 := su.ax_lt_fX i A
  have h2 := su.fX_le A
  have h3 := su.ay_lt_fY i A
  have h4 := su.fY_le A
  have h5 := su.ax_lt_fX i B
  have h6 := su.fX_le B
  have h7 := su.ay_lt_fY i B
  have h8 := su.fY_le B
  have hD : su.cyc.D i = gluePathsToCycle [su.railMid i A, (su.cyc.arcG i).reverse,
      su.railMid i B, su.cyc.arcW i] := su.cyc.hD_eq i
  have eLA : LA = (su.railMid i A).verts.length := rfl
  have eLB : LB = (su.railMid i B).verts.length := rfl
  have eOB : OB = (LA - 1) + ((su.cyc.arcG i).verts.length - 1) := rfl
  have hGr : (su.cyc.arcG i).reverse.edges.length = (su.cyc.arcG i).edges.length := by
    simp [Path.reverse]
  -- The places of the third part.
  have h3rd : ∀ d, d < (su.railMid i B).edges.length →
      (su.cyc.D i).edges.getD (OB + d) 0 = (su.railMid i B).edges.getD d 0 := by
    intro d hd
    rw [hD, show OB + d = (su.railMid i A).edges.length +
      (su.cyc.arcG i).reverse.edges.length + d by rw [hGr]; wr_omega]
    exact letterGlue_edges_3 hd
  have h1st : ∀ d, d < (su.railMid i A).edges.length →
      (su.cyc.D i).edges.getD d 0 = (su.railMid i A).edges.getD d 0 := by
    intro d hd
    rw [hD]
    exact letterGlue_edges_1 hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1st _ (by wr_omega), letterMid_edges_X (by wr_omega)]
    congr 2
    wr_omega
  · rw [h1st _ (by wr_omega), show su.ext.bX0 (su.ext.sel A) - su.cyc.ax i A =
      su.ext.bX0 (su.ext.sel A) - su.cyc.ax i A + 0 by rfl, letterMid_edges_mid (by wr_omega)]
    exact letter_getD_mem_edges (by wr_omega)
  · rw [h1st _ (by wr_omega), show LA - 2 - (su.ext.bY0 (su.ext.sel A) - su.cyc.ay i A) =
      (su.railMid i A).edges.length - 1 - (su.ext.bY0 (su.ext.sel A) - su.cyc.ay i A) by wr_omega,
      letterMid_edges_midLast (by wr_omega)]
    exact letter_getD_mem_edges (by wr_omega)
  · rw [h1st _ (by wr_omega), show LA - 1 - (su.fY A - su.cyc.ay i A) =
      (su.railMid i A).edges.length - 1 - (su.fY A - 1 - su.cyc.ay i A) by wr_omega,
      letterMid_edges_Y (by wr_omega)]
    congr 2
    wr_omega
  · rw [h3rd _ (by wr_omega), letterMid_edges_X (by wr_omega)]
    congr 2
    wr_omega
  · rw [h3rd _ (by wr_omega), show su.ext.bX0 (su.ext.sel B) - su.cyc.ax i B =
      su.ext.bX0 (su.ext.sel B) - su.cyc.ax i B + 0 by rfl, letterMid_edges_mid (by wr_omega)]
    exact letter_getD_mem_edges (by wr_omega)
  · rw [h3rd _ (by wr_omega), show LB - 2 - (su.ext.bY0 (su.ext.sel B) - su.cyc.ay i B) =
      (su.railMid i B).edges.length - 1 - (su.ext.bY0 (su.ext.sel B) - su.cyc.ay i B) by wr_omega,
      letterMid_edges_midLast (by wr_omega)]
    exact letter_getD_mem_edges (by wr_omega)
  · rw [h3rd _ (by wr_omega), show LB - 1 - (su.fY B - su.cyc.ay i B) =
      (su.railMid i B).edges.length - 1 - (su.fY B - 1 - su.cyc.ay i B) by wr_omega,
      letterMid_edges_Y (by wr_omega)]
    congr 2
    wr_omega

/-- A vertex of a path at a place between `lo` and `hi` is a vertex of the part from `lo` to
`hi`. -/
theorem letter_getD_mem_subpath {P : Path} {lo hi q : ℕ} (h1 : lo ≤ q) (h2 : q ≤ hi)
    (hhi : hi < P.verts.length) : P.verts.getD q 0 ∈ (P.subpath lo hi).verts := by
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact (Path.mem_subpath_verts_iff (by wr_omega) hhi _).mpr ⟨q, h1, h2, by wr_omega, rfl⟩

/-- A vertex of the part of a path from `lo` to `hi` is at a place between them. -/
theorem letter_mem_subpath_getD {P : Path} {lo hi : ℕ} (hlh : lo ≤ hi)
    (hhi : hi < P.verts.length) {v : ℕ} (hv : v ∈ (P.subpath lo hi).verts) :
    ∃ q, lo ≤ q ∧ q ≤ hi ∧ P.verts.getD q 0 = v := by
  obtain ⟨q, h1, h2, hq, rfl⟩ := (Path.mem_subpath_verts_iff hlh hhi v).mp hv
  exact ⟨q, h1, h2, List.getD_eq_getElem _ _ hq⟩

set_option maxHeartbeats 2000000 in
/-- **The four runs of a level cycle**. Run `j` is the part of level cycle `i`
on `seg i j`, at the places from `ws j` to `we j - 1`. The runs are disjoint and each starts on
`Ω_g`. The edges just before and just after each run are an edge of a radial path outside `C_g` and
an edge of a path, as follows: run `0` on `radX B` comes from `radX B` and goes on along path
`B`, run `1` on `radY A` comes from path `A` and goes on along `radY A`, run `2` on `radX A`
comes from `radX A` and goes on along path `A`, and run `3` on `radY B` comes from path `B` and
goes on along `radY B`. -/
theorem level_runs (i : Fin (3 * n + 3)) :
    ∃ ws we : Fin 4 → ℕ,
      (∀ j, 1 ≤ ws j ∧ ws j < we j ∧ we j ≤ (su.cyc.D i).verts.length) ∧
      (∀ j j', j ≠ j' → we j ≤ ws j' ∨ we j' ≤ ws j) ∧
      (∀ j x, ws j ≤ x → x < we j → (su.cyc.D i).verts.getD x 0 ∈ (su.seg i j).verts) ∧
      (∀ j v, v ∈ (su.seg i j).verts →
        ∃ x, ws j ≤ x ∧ x < we j ∧ (su.cyc.D i).verts.getD x 0 = v) ∧
      (∀ j, (su.cyc.D i).verts.getD (ws j) 0 ∈ su.ext.rc.Ω_g) ∧
      (su.cyc.D i).edges.getD (ws 0 - 1) 0 =
        (su.radX (letterRailB hn i)).edges.getD (su.fX (letterRailB hn i) - 1) 0 ∧
      (su.cyc.D i).edges.getD (we 0 - 1) 0 ∈
        (su.ext.rc.emb.pushPath (su.ext.st.rails (letterRailB hn i))).edges ∧
      (su.cyc.D i).edges.getD (ws 1 - 1) 0 ∈
        (su.ext.rc.emb.pushPath (su.ext.st.rails (letterRailA hn i))).edges ∧
      (su.cyc.D i).edges.getD (we 1 - 1) 0 =
        (su.radY (letterRailA hn i)).edges.getD (su.fY (letterRailA hn i) - 1) 0 ∧
      (su.cyc.D i).edges.getD (ws 2 - 1) 0 =
        (su.radX (letterRailA hn i)).edges.getD (su.fX (letterRailA hn i) - 1) 0 ∧
      (su.cyc.D i).edges.getD (we 2 - 1) 0 ∈
        (su.ext.rc.emb.pushPath (su.ext.st.rails (letterRailA hn i))).edges ∧
      (su.cyc.D i).edges.getD (ws 3 - 1) 0 ∈
        (su.ext.rc.emb.pushPath (su.ext.st.rails (letterRailB hn i))).edges ∧
      (su.cyc.D i).edges.getD (we 3 - 1) 0 =
        (su.radY (letterRailB hn i)).edges.getD (su.fY (letterRailB hn i) - 1) 0 := by
  obtain ⟨hlen, hXA, hYA, hXB, hYB⟩ := su.D_places i
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := su.D_edge_places i
  wr_set A := letterRailA hn i with eA
  wr_set B := letterRailB hn i with eB
  have hA1 : 2 ≤ A.1 := by simp only [A, letterRailA]; wr_omega
  have hA2 : A.1 ≤ 8 * n - 3 := by simp only [A, letterRailA]; have := i.2; wr_omega
  have hB1 : 2 ≤ B.1 := by simp only [B, letterRailB]; have := i.2; wr_omega
  have hB2 : B.1 ≤ 8 * n - 3 := by simp only [B, letterRailB]; wr_omega
  obtain ⟨hLA, -, hRA, -⟩ := su.railMid_lengths i hA1 hA2
  obtain ⟨hLB, -, hRB, -⟩ := su.railMid_lengths i hB1 hB2
  have hG := (su.cyc.harcG i).2.1
  have hW := (su.cyc.harcW i).2.1
  wr_set LA := (su.railMid i A).verts.length with eLA
  wr_set LB := (su.railMid i B).verts.length with eLB
  wr_set OB := (LA - 1) + ((su.cyc.arcG i).verts.length - 1) with eOB
  have h1 := su.ax_lt_fX i A
  have h2 := su.fX_le A
  have h3 := su.ay_lt_fY i A
  have h4 := su.fY_le A
  have h5 := su.ax_lt_fX i B
  have h6 := su.fX_le B
  have h7 := su.ay_lt_fY i B
  have h8 := su.fY_le B
  have hbXA : su.ext.bX0 (su.ext.sel A) + 1 < (su.radX A).verts.length := su.ext.hbX0 _
  have hbYA : su.ext.bY0 (su.ext.sel A) + 1 < (su.radY A).verts.length := su.ext.hbY0 _
  have hbXB : su.ext.bX0 (su.ext.sel B) + 1 < (su.radX B).verts.length := su.ext.hbX0 _
  have hbYB : su.ext.bY0 (su.ext.sel B) + 1 < (su.radY B).verts.length := su.ext.hbY0 _
  refine ⟨letterFin4 (OB + (su.fX B - su.cyc.ax i B)) (LA - 1 - (su.ext.bY0 (su.ext.sel A) -
      su.cyc.ay i A)) (su.fX A - su.cyc.ax i A) (OB + (LB - 1 - (su.ext.bY0 (su.ext.sel B) -
      su.cyc.ay i B))),
    letterFin4 (OB + (su.ext.bX0 (su.ext.sel B) - su.cyc.ax i B) + 1)
      (LA - (su.fY A - su.cyc.ay i A)) (su.ext.bX0 (su.ext.sel A) - su.cyc.ax i A + 1)
      (OB + (LB - (su.fY B - su.cyc.ay i B))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
  · intro j
    fin_cases j <;> simp only [letterFin4] <;> refine ⟨by wr_omega, by wr_omega, by wr_omega⟩
  · intro j j' hjj
    fin_cases j <;> fin_cases j' <;> simp only [letterFin4] <;> (try simp at hjj) <;> wr_omega
  · intro j x hx1 hx2
    fin_cases j <;> simp only [letterFin4, seg, ← eA, ← eB] at hx1 hx2 ⊢
    · have h := hXB (su.cyc.ax i B + (x - OB)) (by wr_omega) (by wr_omega)
      rw [show OB + (su.cyc.ax i B + (x - OB) - su.cyc.ax i B) = x by wr_omega] at h
      rw [h]
      exact letter_getD_mem_subpath (by wr_omega) (by wr_omega) (by wr_omega)
    · have h := hYA (su.cyc.ay i A + (LA - 1 - x)) (by wr_omega) (by wr_omega)
      rw [show LA - 1 - (su.cyc.ay i A + (LA - 1 - x) - su.cyc.ay i A) = x by wr_omega] at h
      rw [h]
      exact letter_getD_mem_subpath (by wr_omega) (by wr_omega) (by wr_omega)
    · have h := hXA (su.cyc.ax i A + x) (by wr_omega) (by wr_omega)
      rw [show su.cyc.ax i A + x - su.cyc.ax i A = x by wr_omega] at h
      rw [h]
      exact letter_getD_mem_subpath (by wr_omega) (by wr_omega) (by wr_omega)
    · have h := hYB (su.cyc.ay i B + (LB - 1 - (x - OB))) (by wr_omega) (by wr_omega)
      rw [show OB + (LB - 1 - (su.cyc.ay i B + (LB - 1 - (x - OB)) - su.cyc.ay i B)) = x by
        wr_omega] at h
      rw [h]
      exact letter_getD_mem_subpath (by wr_omega) (by wr_omega) (by wr_omega)
  · intro j v hv
    fin_cases j <;> simp only [letterFin4, seg, ← eA, ← eB] at hv ⊢
    · obtain ⟨q, hq1, hq2, rfl⟩ := letter_mem_subpath_getD (by wr_omega) (by wr_omega) hv
      exact ⟨OB + (q - su.cyc.ax i B), by wr_omega, by wr_omega, hXB q (by wr_omega) hq2⟩
    · obtain ⟨q, hq1, hq2, rfl⟩ := letter_mem_subpath_getD (by wr_omega) (by wr_omega) hv
      exact ⟨LA - 1 - (q - su.cyc.ay i A), by wr_omega, by wr_omega, hYA q (by wr_omega) hq2⟩
    · obtain ⟨q, hq1, hq2, rfl⟩ := letter_mem_subpath_getD (by wr_omega) (by wr_omega) hv
      exact ⟨q - su.cyc.ax i A, by wr_omega, by wr_omega, hXA q (by wr_omega) hq2⟩
    · obtain ⟨q, hq1, hq2, rfl⟩ := letter_mem_subpath_getD (by wr_omega) (by wr_omega) hv
      exact ⟨OB + (LB - 1 - (q - su.cyc.ay i B)), by wr_omega, by wr_omega, hYB q (by wr_omega) hq2⟩
  · intro j
    fin_cases j <;> simp only [letterFin4]
    · rw [hXB _ (by wr_omega) (by wr_omega), List.getD_eq_getElem _ _ (su.fX_lt B)]
      exact su.wX_Ω B
    · rw [hYA _ (by wr_omega) le_rfl, List.getD_eq_getElem _ _ (by wr_omega)]
      exact su.cY_Ω A
    · rw [hXA _ (by wr_omega) (by wr_omega), List.getD_eq_getElem _ _ (su.fX_lt A)]
      exact su.wX_Ω A
    · rw [hYB _ (by wr_omega) le_rfl, List.getD_eq_getElem _ _ (by wr_omega)]
      exact su.cY_Ω B
  · simp only [letterFin4]
    rw [show OB + (su.fX B - su.cyc.ax i B) - 1 = OB + (su.fX B - su.cyc.ax i B - 1) by wr_omega]
    exact e5
  · simp only [letterFin4]
    rw [show OB + (su.ext.bX0 (su.ext.sel B) - su.cyc.ax i B) + 1 - 1 =
      OB + (su.ext.bX0 (su.ext.sel B) - su.cyc.ax i B) by wr_omega]
    exact e6
  · simp only [letterFin4]
    rw [show LA - 1 - (su.ext.bY0 (su.ext.sel A) - su.cyc.ay i A) - 1 =
      LA - 2 - (su.ext.bY0 (su.ext.sel A) - su.cyc.ay i A) by wr_omega]
    exact e3
  · simp only [letterFin4]
    rw [show LA - (su.fY A - su.cyc.ay i A) - 1 = LA - 1 - (su.fY A - su.cyc.ay i A) by wr_omega]
    exact e4
  · simp only [letterFin4]
    exact e1
  · simp only [letterFin4]
    rw [show su.ext.bX0 (su.ext.sel A) - su.cyc.ax i A + 1 - 1 =
      su.ext.bX0 (su.ext.sel A) - su.cyc.ax i A by wr_omega]
    exact e2
  · simp only [letterFin4]
    rw [show OB + (LB - 1 - (su.ext.bY0 (su.ext.sel B) - su.cyc.ay i B)) - 1 =
      OB + (LB - 2 - (su.ext.bY0 (su.ext.sel B) - su.cyc.ay i B)) by wr_omega]
    exact e7
  · simp only [letterFin4]
    rw [show OB + (LB - (su.fY B - su.cyc.ay i B)) - 1 =
      OB + (LB - 1 - (su.fY B - su.cyc.ay i B)) by wr_omega]
    exact e8

end LetterCrossSetup

end

end MinorDecomp

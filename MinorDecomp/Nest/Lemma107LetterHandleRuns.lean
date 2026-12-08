module

public import MinorDecomp.Nest.Lemma107LetterHandleCov
public import MinorDecomp.Nest.Lemma107LetterCrossSides
import MinorDecomp.Wram.FastArithHook

/-!
# The runs of a level cycle of a handle across the seams

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) reads the side of each trace
from the way the level cycle `D_l` crosses the seams of the cycle of pieces. For a handle there are
eight seams, one on each boundary of each family, and `D_l` meets `Ω_g` only on the eight radial
paths of its four path middles, from their first contact with `Ω_g` to their restriction points.

Here we find these eight runs on `D_l` (`level_run`). As for a crosscap
(`Nest/Lemma107LetterCrossRuns.lean`), but the cycle is glued from eight parts, and two of its path
middles are read backwards. So we first describe a run inside one path (`LetterRun`): its places,
its vertices, and the edges just before and just after it. A run on a radial path inside a path
middle is found from the places on the middle (`letterRun_midX`, `letterRun_midY`). It stays a run
when the path is read backwards (`LetterRun.reverse`), and when the path is glued into a cycle
(`LetterRun.glue`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Runs of a walk -/

/-- A place of the reverse of a list. -/
theorem letter_getD_reverse {l : List ℕ} {d : ℕ} (hd : d < l.length) :
    l.reverse.getD d 0 = l.getD (l.length - 1 - d) 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hd), List.getD_eq_getElem _ _ (by wr_omega),
    List.getElem_reverse]

/-- A place of a part of a path. -/
theorem letterSubpath_getD {P : Path} {lo hi d : ℕ} (hd : d ≤ hi - lo) :
    (P.subpath lo hi).verts.getD d 0 = P.verts.getD (lo + d) 0 := by
  simp only [Path.subpath, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by wr_omega : d < hi - lo + 1), Option.map_some, Option.getD_some]

/-- The number of vertices of a part of a path. -/
theorem letterSubpath_length {P : Path} {lo hi : ℕ} :
    (P.subpath lo hi).verts.length = hi - lo + 1 := by
  simp [Path.subpath]

/-- **A run of a walk.** The places `s`, …, `s + m - 1` of a walk with vertices `V` and edges `E`
hold the vertices `W`, in order. The edge `eb` comes just before them and the edge `ea` just
after them. -/
structure LetterRun (V E W : List ℕ) (eb ea s m : ℕ) : Prop where
  one_le : 1 ≤ s
  pos : 1 ≤ m
  le : s + m ≤ V.length
  len : W.length = m
  verts : ∀ d < m, V.getD (s + d) 0 = W.getD d 0
  edge_in : E.getD (s - 1) 0 = eb
  edge_out : E.getD (s + m - 1) 0 = ea

namespace LetterRun

variable {V E W : List ℕ} {eb ea s m : ℕ}

/-- A vertex of a run is at a place of the run. -/
theorem mem_of (h : LetterRun V E W eb ea s m) {v : ℕ} (hv : v ∈ W) :
    ∃ x, s ≤ x ∧ x < s + m ∧ V.getD x 0 = v := by
  obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hv
  have hdm : d < m := h.len ▸ hd
  exact ⟨s + d, by wr_omega, by wr_omega, by rw [h.verts d hdm, List.getD_eq_getElem _ _ hd]⟩

/-- In a walk with distinct vertices, the vertex at a place is in a run exactly when the place
is. -/
theorem mem_iff (h : LetterRun V E W eb ea s m) (hnd : V.Nodup) {x : ℕ} (hx : x < V.length) :
    V.getD x 0 ∈ W ↔ s ≤ x ∧ x < s + m := by
  constructor
  · intro hw
    obtain ⟨y, hy1, hy2, hy⟩ := h.mem_of hw
    have hyl : y < V.length := by have := h.le; wr_omega
    rw [List.getD_eq_getElem _ _ hyl, List.getD_eq_getElem _ _ hx] at hy
    have := hnd.getElem_inj_iff.mp hy
    wr_omega
  · rintro ⟨h1, h2⟩
    rw [show x = s + (x - s) by wr_omega, h.verts _ (by wr_omega),
      List.getD_eq_getElem _ _ (by rw [h.len]; wr_omega)]
    exact List.getElem_mem _

/-- **A run read backwards** is a run of the reversed walk, with the two edges swapped. -/
theorem reverse (h : LetterRun V E W eb ea s m) (hlt : s + m < V.length)
    (hE : E.length + 1 = V.length) :
    LetterRun V.reverse E.reverse W.reverse ea eb (V.length - (s + m)) m ∧
      V.length - (s + m) + m < V.reverse.length := by
  have h1 := h.one_le
  have h2 := h.pos
  refine ⟨⟨by wr_omega, h2, by simp; wr_omega, by simp [h.len], fun d hd => ?_, ?_, ?_⟩,
    by simp; wr_omega⟩
  · rw [letter_getD_reverse (by wr_omega), letter_getD_reverse (by rw [h.len]; wr_omega), h.len,
      show V.length - 1 - (V.length - (s + m) + d) = s + (m - 1 - d) by wr_omega,
      h.verts _ (by wr_omega)]
  · rw [letter_getD_reverse (by wr_omega), ← h.edge_out]
    congr 1
    wr_omega
  · rw [letter_getD_reverse (by wr_omega), ← h.edge_in]
    congr 1
    wr_omega

end LetterRun

/-- **A cycle glued from paths, around one of them.** The vertices are those of the paths before
part `k`, then those of part `k`, then those after it, each path without its last vertex. -/
theorem letterGlue_split (L : List Path) {k : ℕ} (hk : k < L.length) :
    (gluePathsToCycle L).verts = (L.take k).flatMap (fun P => P.verts.dropLast) ++
      (L[k].verts.dropLast ++ (L.drop (k + 1)).flatMap (fun P => P.verts.dropLast)) ∧
    (gluePathsToCycle L).edges = (L.take k).flatMap (fun P => P.edges) ++
      (L[k].edges ++ (L.drop (k + 1)).flatMap (fun P => P.edges)) := by
  have hL : L = L.take k ++ L[k] :: L.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have key : ∀ g : Path → List ℕ, L.flatMap g =
      (L.take k).flatMap g ++ (g L[k] ++ (L.drop (k + 1)).flatMap g) := by
    intro g
    conv_lhs => rw [hL]
    rw [List.flatMap_append, List.flatMap_cons]
  exact ⟨key _, key _⟩

/-- **A run of one part of a glued cycle is a run of the cycle**, when it ends before the last
vertex of the part. -/
theorem LetterRun.glue {L : List Path} {k : ℕ} (hk : k < L.length)
    (hL : ∀ P ∈ L, P.edges.length + 1 = P.verts.length) {W : List ℕ} {eb ea s m : ℕ}
    (h : LetterRun L[k].verts L[k].edges W eb ea s m) (hlt : s + m < L[k].verts.length) :
    ∃ s', LetterRun (gluePathsToCycle L).verts (gluePathsToCycle L).edges W eb ea s' m := by
  obtain ⟨hv, he⟩ := letterGlue_split L hk
  have hQE := hL _ (List.getElem_mem hk)
  have hlenE : ((L.take k).flatMap (fun P => P.edges)).length =
      ((L.take k).flatMap (fun P => P.verts.dropLast)).length := by
    simp only [List.length_flatMap, List.length_dropLast]
    congr 1
    refine List.map_congr_left (fun P hP => ?_)
    have := hL P (List.mem_of_mem_take hP)
    wr_omega
  wr_set o := ((L.take k).flatMap (fun P => P.verts.dropLast)).length with ho
  have h1 := h.one_le
  have h2 := h.pos
  refine ⟨o + s, ⟨by wr_omega, h2, ?_, h.len, fun d hd => ?_, ?_, ?_⟩⟩
  · rw [hv]
    simp only [List.length_append, List.length_dropLast]
    wr_omega
  · rw [hv, ← h.verts d hd, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      show o + s + d = ((L.take k).flatMap (fun P => P.verts.dropLast)).length + (s + d) by wr_omega,
      List.getElem?_append_right (by wr_omega), List.getElem?_append_left (by simp; wr_omega),
      List.getElem?_dropLast]
    simp only [Nat.add_sub_cancel_left, show s + d < L[k].verts.length - 1 by wr_omega, ↓reduceIte]
  · rw [he, ← h.edge_in, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      show o + s - 1 = ((L.take k).flatMap (fun P => P.edges)).length + (s - 1) by wr_omega,
      List.getElem?_append_right (by wr_omega), List.getElem?_append_left (by wr_omega)]
    simp only [Nat.add_sub_cancel_left]
  · rw [he, ← h.edge_out, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      show o + s + m - 1 = ((L.take k).flatMap (fun P => P.edges)).length + (s + m - 1) by
        wr_omega,
      List.getElem?_append_right (by wr_omega), List.getElem?_append_left (by wr_omega)]
    simp only [Nat.add_sub_cancel_left]

section Mid

variable {X Mid Y : Path} {ax bx ay by_ f : ℕ}

/-- **The run of a path middle on its first radial path**, from the first contact `f` to the
restriction point `bx`. The edge of `X` into `f` comes before it, and the first edge of `Mid` after
it. -/
theorem letterRun_midX (hf1 : ax < f) (hf2 : f ≤ bx) (hM : 2 ≤ Mid.verts.length)
    (hME : Mid.edges.length + 1 = Mid.verts.length) :
    LetterRun (letterMid X ax bx Mid Y ay by_).verts (letterMid X ax bx Mid Y ay by_).edges
      (X.subpath f bx).verts (X.edges.getD (f - 1) 0) (Mid.edges.getD 0 0) (f - ax)
      (bx - f + 1) ∧
    f - ax + (bx - f + 1) < (letterMid X ax bx Mid Y ay by_).verts.length := by
  have hL := letterMid_verts_length (X := X) (Mid := Mid) (Y := Y) (ax := ax) (bx := bx)
    (ay := ay) (by_ := by_)
  refine ⟨⟨by wr_omega, by wr_omega, by wr_omega, letterSubpath_length, fun d hd => ?_, ?_, ?_⟩,
    by wr_omega⟩
  · rw [letterMid_verts_X (by wr_omega), letterSubpath_getD (by wr_omega)]
    congr 1
    wr_omega
  · rw [letterMid_edges_X (by wr_omega)]
    congr 1
    wr_omega
  · rw [show f - ax + (bx - f + 1) - 1 = bx - ax + 0 by wr_omega, letterMid_edges_mid (by wr_omega)]

/-- **The run of a path middle on its last radial path**, from the restriction point `by_` back to
the first contact `f`. The last edge of `Mid` comes before it, and the edge of `Y` into `f` after
it. -/
theorem letterRun_midY (hf1 : ay < f) (hf2 : f ≤ by_) (hM : 2 ≤ Mid.verts.length)
    (hME : Mid.edges.length + 1 = Mid.verts.length)
    (hlast : Mid.verts.getD (Mid.verts.length - 1) 0 = Y.verts.getD by_ 0) :
    LetterRun (letterMid X ax bx Mid Y ay by_).verts (letterMid X ax bx Mid Y ay by_).edges
      (Y.subpath f by_).verts.reverse (Mid.edges.getD (Mid.edges.length - 1) 0)
      (Y.edges.getD (f - 1) 0)
      ((letterMid X ax bx Mid Y ay by_).verts.length - 1 - (by_ - ay)) (by_ - f + 1) ∧
    (letterMid X ax bx Mid Y ay by_).verts.length - 1 - (by_ - ay) + (by_ - f + 1) <
      (letterMid X ax bx Mid Y ay by_).verts.length := by
  have hL := letterMid_verts_length (X := X) (Mid := Mid) (Y := Y) (ax := ax) (bx := bx)
    (ay := ay) (by_ := by_)
  have hE := letterMid_edges_length (X := X) (Mid := Mid) (Y := Y) (ax := ax) (bx := bx)
    (ay := ay) (by_ := by_)
  refine ⟨⟨by wr_omega, by wr_omega, by wr_omega, by simp [letterSubpath_length], fun d hd => ?_, ?_, ?_⟩,
    by wr_omega⟩
  · rw [letter_getD_reverse (by rw [letterSubpath_length]; wr_omega), letterSubpath_length,
      letterSubpath_getD (by wr_omega)]
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [Nat.add_zero, letterMid_verts_midLast hM, hlast]
      congr 1
      wr_omega
    · have key := letterMid_verts_Y (X := X) (Mid := Mid) (Y := Y) (ax := ax) (bx := bx)
        (ay := ay) (by_ := by_) (d := by_ - ay - d) (by wr_omega)
      rw [show (letterMid X ax bx Mid Y ay by_).verts.length - 1 - (by_ - ay) + d =
        (letterMid X ax bx Mid Y ay by_).verts.length - 1 - (by_ - ay - d) by wr_omega, key]
      congr 1
      wr_omega
  · have key := letterMid_edges_midLast (X := X) (Mid := Mid) (Y := Y) (ax := ax) (bx := bx)
      (ay := ay) (by_ := by_) (by wr_omega)
    rw [show (letterMid X ax bx Mid Y ay by_).verts.length - 1 - (by_ - ay) - 1 =
      (letterMid X ax bx Mid Y ay by_).edges.length - 1 - (by_ - ay) by wr_omega, key]
  · have key := letterMid_edges_Y (X := X) (Mid := Mid) (Y := Y) (ax := ax) (bx := bx)
      (ay := ay) (by_ := by_) (d := f - 1 - ay) (by wr_omega)
    rw [show (letterMid X ax bx Mid Y ay by_).verts.length - 1 - (by_ - ay) + (by_ - f + 1) - 1 =
      (letterMid X ax bx Mid Y ay by_).edges.length - 1 - (f - 1 - ay) by wr_omega, key]
    congr 1
    wr_omega

end Mid

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-! ## The eight runs of a level cycle -/

/-- The part of `radX φ k` from its first contact with `Ω_g` to its restriction point. -/
abbrev segX (φ : Fin 2) (k : Fin (8 * n)) : Path :=
  (su.radX φ k).subpath (su.fX φ k) (su.ext.bX0 φ (su.ext.sel φ k))

/-- The part of `radY φ k` from its first contact with `Ω_g` to its restriction point. -/
abbrev segY (φ : Fin 2) (k : Fin (8 * n)) : Path :=
  (su.radY φ k).subpath (su.fY φ k) (su.ext.bY0 φ (su.ext.sel φ k))

/-- **The eight runs of level `i`**, one for each seam: seam `j` is crossed on the radial path whose
contacts with `Ω_g` lie inside it (`Chords.D_Ω_inR`). -/
abbrev seg (i : Fin (3 * n + 3)) : Fin 8 → Path :=
  letterFin8 (su.segX 0 (letterRailB hn i)) (su.segX 1 (letterRailA hn i))
    (su.segY 1 (letterRailA hn i)) (su.segX 0 (letterRailA hn i)) (su.segY 0 (letterRailA hn i))
    (su.segY 1 (letterRailB hn i)) (su.segX 1 (letterRailB hn i)) (su.segY 0 (letterRailB hn i))

/-- The edge of `radX φ k` into its first contact with `Ω_g`. -/
abbrev inEdgeX (φ : Fin 2) (k : Fin (8 * n)) : ℕ := (su.radX φ k).edges.getD (su.fX φ k - 1) 0

/-- The edge of `radY φ k` into its first contact with `Ω_g`. -/
abbrev inEdgeY (φ : Fin 2) (k : Fin (8 * n)) : ℕ := (su.radY φ k).edges.getD (su.fY φ k - 1) 0

/-- The first edge of the pushed path `k` of family `φ`. -/
abbrev railFirst (φ : Fin 2) (k : Fin (8 * n)) : ℕ :=
  (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).edges.getD 0 0

/-- The last edge of the pushed path `k` of family `φ`. -/
abbrev railLast (φ : Fin 2) (k : Fin (8 * n)) : ℕ :=
  (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).edges.getD
    ((su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).edges.length - 1) 0

/-- The edge of level `i` just before its run in seam `j`. -/
abbrev runIn (i : Fin (3 * n + 3)) : Fin 8 → ℕ :=
  letterFin8 (su.railFirst 0 (letterRailB hn i)) (su.inEdgeX 1 (letterRailA hn i))
    (su.railLast 1 (letterRailA hn i)) (su.inEdgeX 0 (letterRailA hn i))
    (su.railLast 0 (letterRailA hn i)) (su.inEdgeY 1 (letterRailB hn i))
    (su.railFirst 1 (letterRailB hn i)) (su.inEdgeY 0 (letterRailB hn i))

/-- The edge of level `i` just after its run in seam `j`. -/
abbrev runOut (i : Fin (3 * n + 3)) : Fin 8 → ℕ :=
  letterFin8 (su.inEdgeX 0 (letterRailB hn i)) (su.railFirst 1 (letterRailA hn i))
    (su.inEdgeY 1 (letterRailA hn i)) (su.railFirst 0 (letterRailA hn i))
    (su.inEdgeY 0 (letterRailA hn i)) (su.railLast 1 (letterRailB hn i))
    (su.inEdgeX 1 (letterRailB hn i)) (su.railLast 0 (letterRailB hn i))

/-- The run of a path middle on its `X` radial path (`letterRun_midX`). -/
theorem runX (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) (hk1 : 2 ≤ k.1)
    (hk2 : k.1 ≤ 8 * n - 3) :
    LetterRun (su.railMid i φ k).verts (su.railMid i φ k).edges (su.segX φ k).verts
      (su.inEdgeX φ k) (su.railFirst φ k) (su.fX φ k - su.cyc.ax i φ k)
      (su.ext.bX0 φ (su.ext.sel φ k) - su.fX φ k + 1) ∧
    su.fX φ k - su.cyc.ax i φ k + (su.ext.bX0 φ (su.ext.sel φ k) - su.fX φ k + 1) <
      (su.railMid i φ k).verts.length := by
  obtain ⟨hQ, h2, -⟩ := su.rail_props φ k hk1 hk2
  exact letterRun_midX (su.ax_lt_fX i φ k) (su.fX_le φ k) h2 hQ.2.2.1

/-- The run of a path middle on its `Y` radial path (`letterRun_midY`). -/
theorem runY (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) (hk1 : 2 ≤ k.1)
    (hk2 : k.1 ≤ 8 * n - 3) :
    LetterRun (su.railMid i φ k).verts (su.railMid i φ k).edges (su.segY φ k).verts.reverse
      (su.railLast φ k) (su.inEdgeY φ k)
      ((su.railMid i φ k).verts.length - 1 - (su.ext.bY0 φ (su.ext.sel φ k) - su.cyc.ay i φ k))
      (su.ext.bY0 φ (su.ext.sel φ k) - su.fY φ k + 1) ∧
    (su.railMid i φ k).verts.length - 1 - (su.ext.bY0 φ (su.ext.sel φ k) - su.cyc.ay i φ k) +
      (su.ext.bY0 φ (su.ext.sel φ k) - su.fY φ k + 1) < (su.railMid i φ k).verts.length := by
  obtain ⟨hQ, h2, -, hl, -⟩ := su.rail_props φ k hk1 hk2
  have hb : su.ext.bY0 φ (su.ext.sel φ k) < (su.radY φ k).verts.length :=
    Nat.lt_of_succ_lt (su.ext.hbY0 _ _)
  refine letterRun_midY (su.ay_lt_fY i φ k) (su.fY_le φ k) h2 hQ.2.2.1 ?_
  rw [letter_getD_last, hl]
  show su.cY φ k = (su.radY φ k).verts.getD (su.ext.bY0 φ (su.ext.sel φ k)) 0
  rw [List.getD_eq_getElem _ _ hb]
  rfl

/-- The eight parts of a level cycle are paths: each has one more vertex than edges. -/
theorem parts_len (i : Fin (3 * n + 3)) :
    ∀ P ∈ [su.railMid i 0 (letterRailA hn i), su.cyc.arc3 i,
      (su.railMid i 1 (letterRailB hn i)).reverse, su.cyc.arc2 i,
      (su.railMid i 0 (letterRailB hn i)).reverse, su.cyc.arc1 i,
      su.railMid i 1 (letterRailA hn i), su.cyc.arc4 i],
      P.edges.length + 1 = P.verts.length := by
  have hM : ∀ φ k, (su.railMid i φ k).edges.length + 1 = (su.railMid i φ k).verts.length :=
    fun φ k => (su.cyc.hmid i φ k).1.2.2.1
  have hA : ∀ P ∈ [su.cyc.arc1 i, su.cyc.arc2 i, su.cyc.arc3 i, su.cyc.arc4 i],
      P.edges.length + 1 = P.verts.length := fun P hP => (su.cyc.harc i P hP).1.2.2.1
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hM _ _
  · exact hA _ (by simp)
  · simp only [Path.reverse, List.length_reverse]; exact hM _ _
  · exact hA _ (by simp)
  · simp only [Path.reverse, List.length_reverse]; exact hM _ _
  · exact hA _ (by simp)
  · exact hM _ _
  · exact hA _ (by simp)

set_option maxHeartbeats 1000000 in
/-- **The run of a level cycle in seam `j`**. The level cycle is glued from
the middle of path `A` of family `A`, `arc3`, the middle of path `B` of family `B` backwards,
`arc2`, the middle of path `B` of family `A` backwards, `arc1`, the middle of path `A` of family
`B`, and `arc4` (`hD_eq`). So it crosses the seams in the order `3, 4, 5, 6, 7, 0, 1, 2`. In seam
`j` it runs along `seg i j`, entered by the edge `runIn i j` and left by the edge `runOut i j`. -/
theorem level_run (i : Fin (3 * n + 3)) (j : Fin 8) :
    ∃ (W : List ℕ) (s m : ℕ), LetterRun (su.cyc.D i).verts (su.cyc.D i).edges W
      (su.runIn i j) (su.runOut i j) s m ∧ ∀ v, v ∈ W ↔ v ∈ (su.seg i j).verts := by
  have hA := level_inner (hn := hn) i (k := letterRailA hn i) (by simp)
  have hB := level_inner (hn := hn) i (k := letterRailB hn i) (by simp)
  have hM : ∀ φ k, (su.railMid i φ k).edges.length + 1 = (su.railMid i φ k).verts.length :=
    fun φ k => (su.cyc.hmid i φ k).1.2.2.1
  rw [su.cyc.hD_eq i]
  fin_cases j
  · -- Seam `0`: on `radX B` of family `A`, at the end of the sixth part.
    obtain ⟨h, hlt⟩ := su.runX i 0 _ hB.1 hB.2
    obtain ⟨h', hlt'⟩ := h.reverse hlt (hM _ _)
    obtain ⟨s', h''⟩ := LetterRun.glue (k := 4) (by simp) (su.parts_len i) h' hlt'
    exact ⟨_, _, _, h'', fun v => by simp only [List.mem_reverse]; rfl⟩
  · -- Seam `1`: on `radX A` of family `B`, at the start of the seventh part.
    obtain ⟨h, hlt⟩ := su.runX i 1 _ hA.1 hA.2
    obtain ⟨s', h'⟩ := LetterRun.glue (k := 6) (by simp) (su.parts_len i) h hlt
    exact ⟨_, _, _, h', fun v => Iff.rfl⟩
  · -- Seam `2`: on `radY A` of family `B`, at the end of the seventh part.
    obtain ⟨h, hlt⟩ := su.runY i 1 _ hA.1 hA.2
    obtain ⟨s', h'⟩ := LetterRun.glue (k := 6) (by simp) (su.parts_len i) h hlt
    exact ⟨_, _, _, h', fun v => by simp only [List.mem_reverse]; rfl⟩
  · -- Seam `3`: on `radX A` of family `A`, at the start of the first part.
    obtain ⟨h, hlt⟩ := su.runX i 0 _ hA.1 hA.2
    obtain ⟨s', h'⟩ := LetterRun.glue (k := 0) (by simp) (su.parts_len i) h hlt
    exact ⟨_, _, _, h', fun v => Iff.rfl⟩
  · -- Seam `4`: on `radY A` of family `A`, at the end of the first part.
    obtain ⟨h, hlt⟩ := su.runY i 0 _ hA.1 hA.2
    obtain ⟨s', h'⟩ := LetterRun.glue (k := 0) (by simp) (su.parts_len i) h hlt
    exact ⟨_, _, _, h', fun v => by simp only [List.mem_reverse]; rfl⟩
  · -- Seam `5`: on `radY B` of family `B`, at the start of the third part.
    obtain ⟨h, hlt⟩ := su.runY i 1 _ hB.1 hB.2
    obtain ⟨h', hlt'⟩ := h.reverse hlt (hM _ _)
    obtain ⟨s', h''⟩ := LetterRun.glue (k := 2) (by simp) (su.parts_len i) h' hlt'
    exact ⟨_, _, _, h'', fun v => by simp only [List.reverse_reverse]; rfl⟩
  · -- Seam `6`: on `radX B` of family `B`, at the end of the third part.
    obtain ⟨h, hlt⟩ := su.runX i 1 _ hB.1 hB.2
    obtain ⟨h', hlt'⟩ := h.reverse hlt (hM _ _)
    obtain ⟨s', h''⟩ := LetterRun.glue (k := 2) (by simp) (su.parts_len i) h' hlt'
    exact ⟨_, _, _, h'', fun v => by simp only [List.mem_reverse]; rfl⟩
  · -- Seam `7`: on `radY B` of family `A`, at the start of the fifth part.
    obtain ⟨h, hlt⟩ := su.runY i 0 _ hB.1 hB.2
    obtain ⟨h', hlt'⟩ := h.reverse hlt (hM _ _)
    obtain ⟨s', h''⟩ := LetterRun.glue (k := 4) (by simp) (su.parts_len i) h' hlt'
    exact ⟨_, _, _, h'', fun v => by simp only [List.reverse_reverse]; rfl⟩

end LetterHandleSetup

end

end MinorDecomp

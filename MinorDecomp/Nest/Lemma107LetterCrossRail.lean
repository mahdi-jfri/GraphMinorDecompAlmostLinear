module

public import MinorDecomp.Nest.Lemma107LetterRailWalk
public import MinorDecomp.Nest.Lemma107LetterCrossEnc
public import MinorDecomp.Nest.Lemma107LetterCrossCov
public import MinorDecomp.Nest.LetterCrossInput
public import MinorDecomp.Nest.LetterCrossHostExcl
import MinorDecomp.Wram.FastArithHook

/-!
# The middle paths of a crosscap miss the top closed inside (Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) passes the middle paths
`3n + 4, …, 4n + 3` of a crosscap band to the next step. Here we show that they miss the top
closed inside of the traced sphere (`letterCrossRail : LetterCrossRailStatement`).

Take the host input `I` (host's `letterCrossInput`). Each cell of its two sources is a cell of the
sphere, or none of its vertices is in the vortex (host's `farA_cell_not_coreV`,
`farR_cell_not_coreV`). So a path that starts outside the top closed inside, misses the deletions,
the top cycle and the outstanding edges, stays outside (`letterPath_out`). A middle path is made
of three such paths: the start of its `X` radial path from a society vertex, the path in the
rectangle from the end of that start, and the start of its `Y` radial path from a society vertex.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterCrossHostInput

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterCrossHostInput S Z Vout Eout sph)

/-- **A cell of a source** is a cell of the sphere, or none of its vertices is in the vortex.
A kept cell is a cell of the sphere (`keptA_mem_sph`, `keptR_mem_sph`). The vertices of a cell
that is not kept miss the vortex (`farA_cell_not_coreV`, `farR_cell_not_coreV`). -/
theorem letter_src_cells :
    ∀ c ∈ I.Ma.cells ++ I.Mr.cells, c ∈ sph.cells ∨ ∀ v ∈ c.verts, v ∉ sph.coreV := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    by_cases hK : I.IsKeptA ⟨k, hk⟩
    · obtain ⟨t, ht⟩ := I.keptA_mem_sph hK
      exact Or.inl (ht ▸ List.getElem_mem _)
    · exact Or.inr fun v hv => I.farA_cell_not_coreV hK hv
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    by_cases hK : I.IsKeptR ⟨k, hk⟩
    · obtain ⟨t, ht⟩ := I.keptR_mem_sph hK
      exact Or.inl (ht ▸ List.getElem_mem _)
    · exact Or.inr fun v hv => I.farR_cell_not_coreV hK hv

include I in
/-- **A path stays out of the top closed inside** (`letterPath_out` with the cells of the two
sources, which cover the edges by `cover_E`). -/
theorem letter_path_out {V E : Set ℕ} {P : Path} (hP : P.IsPathIn S.graph V E)
    (hfirst : P.first ∉ sph.insideV (BandSphere.top n)) (hZ : ∀ v ∈ P.verts, v ∉ Z)
    (hD : ∀ v ∈ P.verts, v ∉ (sph.D (BandSphere.top n)).verts) (hE : ∀ e ∈ P.edges, e ∉ Eout) :
    ∀ v ∈ P.verts, v ∉ sph.insideV (BandSphere.top n) :=
  sph.letterPath_out (cs := I.Ma.cells ++ I.Mr.cells)
    (fun e h h1 h2 hE => by
      rcases I.cover_E e h h1 h2 hE with ⟨c, hc, he⟩ | ⟨c, hc, he⟩
      · exact ⟨c, List.mem_append_left _ hc, he⟩
      · exact ⟨c, List.mem_append_right _ hc, he⟩)
    (fun c hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact I.Ma.cell_edges c hc
      · exact I.Mr.cell_edges c hc)
    I.letter_src_cells hP hfirst hZ hD hE

end LetterCrossHostInput

/-- The first vertex of a start of a path is the first vertex of the path. -/
theorem letterSubpath_zero_first {P : Path} {hi : ℕ} (hhi : hi < P.verts.length) :
    (P.subpath 0 hi).first = P.first := by
  rw [Path.subpath_first (Nat.zero_le _) hhi]
  unfold Path.first
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]
  rfl

/-- The two ends of an edge of a path are vertices of the path. -/
theorem letterEdge_ends {G : Graph} {V E : Set ℕ} {P : Path} (hP : P.IsPathIn G V E) {e : ℕ}
    (he : e ∈ P.edges) (h : e < G.m) :
    (G.edge ⟨e, h⟩).1 ∈ P.verts ∧ (G.edge ⟨e, h⟩).2 ∈ P.verts := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨h', -, hj⟩ := hP.2.2.2.2 ⟨i, hi⟩
  have hlen := hP.2.2.1
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hj
  have m1 : P.verts[i] ∈ P.verts := List.getElem_mem _
  have m2 : P.verts[i + 1] ∈ P.verts := List.getElem_mem _
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ m1, h2 ▸ m2⟩
  · exact ⟨h1 ▸ m2, h2 ▸ m1⟩

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-- **The three parts of a full path.** A vertex of the full path `k` lies on the start of its
`X` radial path up to the restriction point, on the pushed path, or on the start of its `Y` radial
path up to the restriction point (`hfull_verts`). Each vertex of these parts lies on the full path:
the pushed path starts at the restriction point `cX k` of the `X` part and ends at the restriction
point `cY k` of the `Y` part (`rail_props`), so the two ends left out of the joined path are still
on it. -/
theorem letterFull_parts (k : Fin (8 * n)) (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ 8 * n - 3) (v : ℕ) :
    v ∈ (P_paths (su.ext.sel k)).verts ↔
      v ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts ∨
      v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts ∨
      v ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts := by
  have hsplit : ∀ {l : List ℕ} {w : ℕ}, w ∈ l → w = l.headD 0 ∨ w ∈ l.tail := by
    intro l w h
    cases l with
    | nil => simp at h
    | cons a t => simpa using h
  obtain ⟨hQ, -, hQf, hQl, -⟩ := su.rail_props k hk1 hk2
  rw [← su.prep.hfull_verts k v]
  unfold Path.append
  simp only [Path.reverse, List.mem_append]
  have hR : v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts →
      (v ∈ ((radX₀ (su.ext.sel k)).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts ∨
        v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts.tail) := fun h => by
    rcases hsplit h with h | h
    · left
      have hv : v = su.cX k := h.trans hQf
      rw [hv]
      exact su.cX_mem_pre k
    · exact Or.inr h
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (List.mem_of_mem_tail h))
    · exact Or.inr (Or.inr (List.mem_reverse.mp (List.mem_of_mem_tail h)))
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (hR h)
    · rcases hsplit (List.mem_reverse.mpr h) with h' | h'
      · have hYl : ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).last = su.cY k :=
          Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbY0 _))
        have hrev : ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts.reverse.headD 0 =
            ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).last := by
          unfold Path.last
          simp [List.head?_reverse, List.getLastD_eq_getLast?]
        have hlast : v = (su.ext.rc.emb.pushPath (su.ext.st.rails k)).last :=
          h'.trans (hrev.trans (hYl.trans hQl.symm))
        exact Or.inl (hR (hlast ▸ letterPath_last_mem hQ.1))
      · exact Or.inr h'

end LetterCrossSetup

/-- **The middle paths of a crosscap miss the top closed inside** (`LetterCrossRailStatement`,
Lemma 10.7).

Take the host input `I` (`letterCrossInput`, which uses that the society vertices are outside). A
full path `k = 3n + 4 + t` misses the deletions (`hfull_miss_Z1`), the outstanding vertices (the
last part of `letterCrossInput`), and so the outstanding edges, whose ends are outstanding. It
misses the top cycle, since it lies strictly between the two paths `3n + 3` and `5n - 4` of the top
level (`D_P_off`). So each of its three parts that starts outside stays outside (`letter_path_out`).
The two radial parts start at society vertices, which are outside. The pushed path starts at the
restriction point `cX k`, which is on the `X` part. -/
theorem letterCrossRail : LetterCrossRailStatement := by
  intro S R T hR arcChoice s p n c hn hs C hN hc_room mP g1 g2 P_paths radX₀ radY₀ radG1 radG2 su
    ch X sph hM hfo hft hcells hrefs hD hports hsites t
  obtain ⟨⟨I⟩, -, hmidV⟩ := letterCrossInput T hR arcChoice hn hs hN hc_room _ _ _ _ _ su ch X sph
    hM hfo hft hcells hrefs hD hports hsites
  let k : Fin (8 * n) := ⟨3 * n + 4 + t.1, by wr_omega⟩
  have hk1 : 2 ≤ k.1 := by simp only [k]; wr_omega
  have hk2 : k.1 ≤ 8 * n - 3 := by simp only [k]; have := t.2; wr_omega
  -- The vertices of the full path miss the deletions, the top cycle and `Vout`.
  have hZ : ∀ v ∈ (P_paths (su.ext.sel k)).verts, v ∉ su.Zs := su.prep.hfull_miss_Z1 k
  have hDt : ∀ v ∈ (P_paths (su.ext.sel k)).verts, v ∉ (sph.D (BandSphere.top n)).verts := by
    intro v hv hvD
    rw [hD] at hvD
    exact su.D_P_off ⟨3 * n + 1, by wr_omega⟩ (k := k) (by simp only [letterRailA, k]; wr_omega)
      (by simp only [letterRailB, k]; have := t.2; wr_omega) hvD hv
  have hV : ∀ v ∈ (P_paths (su.ext.sel k)).verts, v ∉ su.Vout := hmidV t
  -- A part of the full path that starts outside stays outside.
  have hpart : ∀ {V E : Set ℕ} {Q : Path}, Q.IsPathIn S.graph V E →
      (∀ v ∈ Q.verts, v ∈ (P_paths (su.ext.sel k)).verts) →
      Q.first ∉ sph.insideV (BandSphere.top n) →
      ∀ v ∈ Q.verts, v ∉ sph.insideV (BandSphere.top n) := by
    intro V E Q hQ hsub hfirst
    refine I.letter_path_out hQ hfirst (fun v hv => hZ v (hsub v hv))
      (fun v hv => hDt v (hsub v hv)) ?_
    intro e he hE
    obtain ⟨h, h1, -, -⟩ := hE
    exact hV _ (hsub _ (letterEdge_ends hQ he h).1) h1
  have hfull := su.letterFull_parts k hk1 hk2
  -- The two radial parts start at society vertices.
  have hX : ∀ v ∈ ((su.radX k).subpath 0 (su.ext.bX0 (su.ext.sel k))).verts,
      v ∉ sph.insideV (BandSphere.top n) := by
    have hrad := (su.hX_orth (su.ext.sel k)).1
    have hlt := Nat.lt_of_succ_lt (su.ext.hbX0 (su.ext.sel k))
    refine hpart (Path.subpath_isPathIn hrad.1 (Nat.zero_le _) hlt)
      (fun v hv => (hfull v).mpr (Or.inl hv)) ?_
    rw [letterSubpath_zero_first (P := su.radX k) hlt]
    exact hsites _ hrad.2.1
  have hY : ∀ v ∈ ((su.radY k).subpath 0 (su.ext.bY0 (su.ext.sel k))).verts,
      v ∉ sph.insideV (BandSphere.top n) := by
    have hrad := (su.hY_orth (su.ext.sel k)).1
    have hlt := Nat.lt_of_succ_lt (su.ext.hbY0 (su.ext.sel k))
    refine hpart (Path.subpath_isPathIn hrad.1 (Nat.zero_le _) hlt)
      (fun v hv => (hfull v).mpr (Or.inr (Or.inr hv))) ?_
    rw [letterSubpath_zero_first (P := su.radY k) hlt]
    exact hsites _ hrad.2.1
  -- The pushed path starts at the restriction point `cX k` of the `X` part.
  have hRl : ∀ v ∈ (su.ext.rc.emb.pushPath (su.ext.st.rails k)).verts,
      v ∉ sph.insideV (BandSphere.top n) := by
    obtain ⟨hQ, -, hQf, -⟩ := su.rail_props k hk1 hk2
    refine hpart hQ (fun v hv => (hfull v).mpr (Or.inr (Or.inl hv))) ?_
    rw [hQf]
    exact hX _ (su.cX_mem_pre k)
  intro v hv
  rcases (hfull v).mp hv with h | h | h
  exacts [hX v h, hRl v h, hY v h]

end

end MinorDecomp

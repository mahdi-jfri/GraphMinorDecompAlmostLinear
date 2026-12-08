module

public import MinorDecomp.Nest.Lemma107LetterCrossRail
public import MinorDecomp.Nest.Lemma107LetterHandleEnc
public import MinorDecomp.Nest.LetterHandleInput
import MinorDecomp.Wram.FastArithHook

/-!
# The middle paths of a handle miss the top closed inside (Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) passes the middle paths
`3n + 4, …, 4n + 3` of both families of a handle band to the next step. Here we show that they
miss the top closed inside of the traced sphere, as for a crosscap (`Lemma107LetterCrossRail`).

The walk along a path needs one fact on the host input of a handle: each cell of its three
sources is a cell of the sphere, or none of its vertices is in the vortex. For a crosscap this is
`LetterCrossHostInput.letter_src_cells`, from host's exclusions. The same exclusions for a handle
are part of the proof of the host of a handle (`LetterHandleHostStatement`), which is not done
yet. So we state the fact (`LetterHandleCellsStatement`) and prove the paths from it
(`letterHandleRail_of_cells`).
-/

namespace MinorDecomp

@[expose] public section

/-- **The cells of the sources of a handle** (Lemma 10.7). For the host input
`I` of a handle, each cell of the annulus `Ma` and of the two rectangles `MA`, `MB` is a cell of
the traced sphere, or none of its vertices is in the vortex `coreV`.

Sketch of a proof. As for a crosscap (`LetterCrossHostInput.letter_src_cells`). A cell kept by
one of the chords of its source is a cell of the sphere. A cell that no chord keeps lies on the
far side of its source. A vertex of it in the vortex is a node of the sphere or a vertex of
another cell, so it is a terminal of the cell. The terminals are nodes of the far map, which meets
the nodes of the sphere only on the outside face `fOut`, and the outside face misses the vortex
(host's `farA_cell_not_coreV` for a crosscap, `Nest/LetterCrossHostExcl.lean`). -/
def LetterHandleCellsStatement : Prop :=
  ∀ {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
    (I : LetterHandleHostInput S Z Vout Eout sph),
    ∀ c ∈ I.Ma.cells ++ I.MA.cells ++ I.MB.cells, c ∈ sph.cells ∨ ∀ v ∈ c.verts, v ∉ sph.coreV

namespace LetterHandleHostInput

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterHandleHostInput S Z Vout Eout sph)

include I in
/-- **A path stays out of the top closed inside** (`letterPath_out` with the cells of the three
sources, which cover the edges by `cover_E`). -/
theorem letter_path_out (hcells : LetterHandleCellsStatement) {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn S.graph V E) (hfirst : P.first ∉ sph.insideV (BandSphere.top n))
    (hZ : ∀ v ∈ P.verts, v ∉ Z) (hD : ∀ v ∈ P.verts, v ∉ (sph.D (BandSphere.top n)).verts)
    (hE : ∀ e ∈ P.edges, e ∉ Eout) : ∀ v ∈ P.verts, v ∉ sph.insideV (BandSphere.top n) :=
  sph.letterPath_out (cs := I.Ma.cells ++ I.MA.cells ++ I.MB.cells)
    (fun e h h1 h2 hE => by
      rcases I.cover_E e h h1 h2 hE with ⟨c, hc, he⟩ | ⟨c, hc, he⟩ | ⟨c, hc, he⟩
      · exact ⟨c, by simp [hc], he⟩
      · exact ⟨c, by simp [hc], he⟩
      · exact ⟨c, by simp [hc], he⟩)
    (fun c hc => by
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact I.Ma.cell_edges c hc
        · exact I.MA.cell_edges c hc
      · exact I.MB.cell_edges c hc)
    (hcells I) hP hfirst hZ hD hE

end LetterHandleHostInput

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-- **The three parts of a full path of a handle**, as for a crosscap
(`LetterCrossSetup.letterFull_parts`). -/
theorem letterFull_parts (φ : Fin 2) (k : Fin (8 * n)) (hk1 : 2 ≤ k.1) (hk2 : k.1 ≤ 8 * n - 3)
    (v : ℕ) :
    v ∈ (P_paths φ (su.ext.sel φ k)).verts ↔
      v ∈ ((su.radX φ k).subpath 0 (su.ext.bX0 φ (su.ext.sel φ k))).verts ∨
      v ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).verts ∨
      v ∈ ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).verts := by
  have hsplit : ∀ {l : List ℕ} {w : ℕ}, w ∈ l → w = l.headD 0 ∨ w ∈ l.tail := by
    intro l w h
    cases l with
    | nil => simp at h
    | cons a t => simpa using h
  obtain ⟨hQ, -, hQf, hQl, -⟩ := su.rail_props φ k hk1 hk2
  rw [← su.prep.hfull_verts φ k v]
  unfold Path.append
  simp only [Path.reverse, List.mem_append]
  have hR : v ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).verts →
      (v ∈ ((radX₀ φ (su.ext.sel φ k)).subpath 0 (su.ext.bX0 φ (su.ext.sel φ k))).verts ∨
        v ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).verts.tail) := fun h => by
    rcases hsplit h with h | h
    · left
      have hv : v = su.cX φ k := h.trans hQf
      rw [hv]
      exact su.cX_mem_pre φ k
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
      · have hYl : ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).last = su.cY φ k :=
          Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (su.ext.hbY0 _ _))
        have hrev :
            ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).verts.reverse.headD 0 =
              ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).last := by
          unfold Path.last
          simp [List.head?_reverse, List.getLastD_eq_getLast?]
        have hlast : v = (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).last :=
          h'.trans (hrev.trans (hYl.trans hQl.symm))
        exact Or.inl (hR (hlast ▸ letterPath_last_mem hQ.1))
      · exact Or.inr h'

end LetterHandleSetup

/-- **The middle paths of a handle miss the top closed inside** (`LetterHandleRailStatement`,
Lemma 10.7), from the cells of the sources (`LetterHandleCellsStatement`).

The proof is that of `letterCrossRail`, for each family `φ`. Take the host input
(`letterHandleInput`). A full path `k = 3n + 4 + t` of family `φ` misses the deletions, the
outstanding vertices and edges, and the top cycle (`hfull_miss`, as `k` lies strictly between
the paths `3n + 3` and `5n - 4` of the top level). Its two radial parts start at society vertices,
and its pushed path starts at the restriction point `cX φ k` of the `X` part, so each part stays
outside (`LetterHandleHostInput.letter_path_out`). -/
theorem letterHandleRail_of_cells (hcells : LetterHandleCellsStatement) :
    LetterHandleRailStatement := by
  intro S R T hR arcChoice s p n c hn hs C hN hc_room mP g P_paths radX₀ radY₀ radG su ch X sph
    hM hfo hft hcells' hrefs hD hports hsites φ t
  obtain ⟨⟨I⟩, -, hmidV⟩ := letterHandleInput T hR arcChoice hn hs hN hc_room _ _ _ _ su ch X sph
    hM hfo hft hcells' hrefs hD hports hsites
  let k : Fin (8 * n) := ⟨3 * n + 4 + t.1, by wr_omega⟩
  have hk1 : 2 ≤ k.1 := by simp only [k]; wr_omega
  have hk2 : k.1 ≤ 8 * n - 3 := by simp only [k]; have := t.2; wr_omega
  -- The vertices of the full path miss the deletions, the top cycle and `Vout`.
  have hZ : ∀ v ∈ (P_paths φ (su.ext.sel φ k)).verts, v ∉ su.Zs := su.prep.hfull_miss_Z1 φ k
  have hDt : ∀ v ∈ (P_paths φ (su.ext.sel φ k)).verts,
      v ∉ (sph.D (BandSphere.top n)).verts := by
    intro v hv hvD
    rw [hD] at hvD
    exact Set.disjoint_left.mp (su.cyc.hfull_miss ⟨3 * n + 1, by wr_omega⟩ φ k
      (by simp only [letterRailA, k]; wr_omega) (by simp only [letterRailB, k]; have := t.2; wr_omega))
      ((su.prep.hfull_verts φ k v).mpr hv) hvD
  have hV : ∀ v ∈ (P_paths φ (su.ext.sel φ k)).verts, v ∉ su.Vout := hmidV φ t
  -- A part of the full path that starts outside stays outside.
  have hpart : ∀ {V E : Set ℕ} {Q : Path}, Q.IsPathIn S.graph V E →
      (∀ v ∈ Q.verts, v ∈ (P_paths φ (su.ext.sel φ k)).verts) →
      Q.first ∉ sph.insideV (BandSphere.top n) →
      ∀ v ∈ Q.verts, v ∉ sph.insideV (BandSphere.top n) := by
    intro V E Q hQ hsub hfirst
    refine I.letter_path_out hcells hQ hfirst (fun v hv => hZ v (hsub v hv))
      (fun v hv => hDt v (hsub v hv)) ?_
    intro e he hE
    obtain ⟨h, h1, -, -⟩ := hE
    exact hV _ (hsub _ (letterEdge_ends hQ he h).1) h1
  have hfull := su.letterFull_parts φ k hk1 hk2
  -- The two radial parts start at society vertices.
  have hX : ∀ v ∈ ((su.radX φ k).subpath 0 (su.ext.bX0 φ (su.ext.sel φ k))).verts,
      v ∉ sph.insideV (BandSphere.top n) := by
    have hrad := (su.hX_orth φ (su.ext.sel φ k)).1
    have hlt := Nat.lt_of_succ_lt (su.ext.hbX0 φ (su.ext.sel φ k))
    refine hpart (Path.subpath_isPathIn hrad.1 (Nat.zero_le _) hlt)
      (fun v hv => (hfull v).mpr (Or.inl hv)) ?_
    rw [letterSubpath_zero_first (P := su.radX φ k) hlt]
    exact hsites _ hrad.2.1
  have hY : ∀ v ∈ ((su.radY φ k).subpath 0 (su.ext.bY0 φ (su.ext.sel φ k))).verts,
      v ∉ sph.insideV (BandSphere.top n) := by
    have hrad := (su.hY_orth φ (su.ext.sel φ k)).1
    have hlt := Nat.lt_of_succ_lt (su.ext.hbY0 φ (su.ext.sel φ k))
    refine hpart (Path.subpath_isPathIn hrad.1 (Nat.zero_le _) hlt)
      (fun v hv => (hfull v).mpr (Or.inr (Or.inr hv))) ?_
    rw [letterSubpath_zero_first (P := su.radY φ k) hlt]
    exact hsites _ hrad.2.1
  -- The pushed path starts at the restriction point `cX φ k` of the `X` part.
  have hRl : ∀ v ∈ (su.ext.rc.emb.pushPath ((su.ext.st φ).rails k)).verts,
      v ∉ sph.insideV (BandSphere.top n) := by
    obtain ⟨hQ, -, hQf, -⟩ := su.rail_props φ k hk1 hk2
    refine hpart hQ (fun v hv => (hfull v).mpr (Or.inr (Or.inl hv))) ?_
    rw [hQf]
    exact hX _ (su.cX_mem_pre φ k)
  intro v hv
  rcases (hfull v).mp hv with h | h | h
  exacts [hX v h, hRl v h, hY v h]

end

end MinorDecomp

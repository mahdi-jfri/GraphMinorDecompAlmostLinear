module

public import MinorDecomp.Nest.Lemma107LetterHandlePaths
public import MinorDecomp.Nest.Lemma107LetterCrossChords
import MinorDecomp.Wram.FastArithHook

/-!
# The eight chords of a handle band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle into pieces. For a handle there are eight. Here we trace the paths of
`Nest/Lemma107LetterHandlePaths.lean` through the cells of their maps, and get eight chords
(`LetterHandleSetup.Chords`):

- `W1`, …, `W4` are chords of the hole of the refined annulus (labels `Ωc`);
- `S1 φ` and `S2 φ` are chords of the cap of the refined rectangle of family `φ` (labels `Λ φ`).
  `S1 φ` is path `a*` from the boundary `X` to the boundary `Y`, and `S2 φ` is path `b*` backwards.

This is the crosscap's `Nest/Lemma107LetterCrossChords.lean` with two rectangles.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterHandleSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g : ℕ} {P_paths : Fin 2 → Fin mP → Path} {radX₀ radY₀ : Fin 2 → Fin mP → Path}
  {radG : Fin g → Path}
  (su : LetterHandleSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG)

/-! ## The faces -/

/-- The hole of the refined annulus, turned to start at the boundary `X` of `A`. -/
abbrev fa : Fin su.msA.M'.F := su.msA.M'.faceStep^[su.prep.shift] (letterHole su.ext.rc su.msA)

/-- The cap of the refined rectangle of family `φ`. -/
abbrev fr (φ : Fin 2) : Fin (su.msR φ).M'.F := letterCap su.ext.rc (su.prep.rect φ) (su.msR φ)

/-! ## The boundaries -/

/-- The inner nodes of the boundary `X` of family `φ`. -/
abbrev inX' (φ : Fin 2) : List ℕ := (su.prep.rect φ).inX.map su.ext.rc.emb.vEmb

/-- The inner nodes of the boundary `Y` of family `φ`. -/
abbrev inY' (φ : Fin 2) : List ℕ := (su.prep.rect φ).inY.map su.ext.rc.emb.vEmb

theorem Xb_nodup (φ : Fin 2) : (su.Xb φ).Nodup := by
  have h := su.Λ_nodup φ
  rw [Λ, List.append_assoc, List.append_assoc] at h
  exact (List.nodup_append.mp h).1

theorem Yb_nodup (φ : Fin 2) : (su.Yb φ).Nodup := by
  have h := su.Λ_nodup φ
  rw [Λ] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1

theorem Xb_length (φ : Fin 2) : (su.Xb φ).length = (su.inX' φ).length + 2 := by simp [Xb]

theorem Yb_length (φ : Fin 2) : (su.Yb φ).length = (su.inY' φ).length + 2 := by simp [Yb]

/-- A point of an inner path on a boundary `X` sits strictly inside the boundary. -/
theorem Xb_pos {φ : Fin 2} {v : ℕ} (hv : v ∈ su.inX' φ) :
    1 ≤ (su.Xb φ).idxOf v ∧ (su.Xb φ).idxOf v + 2 ≤ (su.Xb φ).length := by
  have h : (su.Xb φ).idxOf v = (su.inX' φ).idxOf v + 1 ∧
      (su.inX' φ).idxOf v < (su.inX' φ).length := letterIdxOf_mid (su.Xb_nodup φ) hv
  rw [Xb_length]
  wr_omega

/-- A point of an inner path on a boundary `Y` sits strictly inside the boundary. -/
theorem Yb_pos {φ : Fin 2} {v : ℕ} (hv : v ∈ su.inY' φ) :
    1 ≤ (su.Yb φ).idxOf v ∧ (su.Yb φ).idxOf v + 2 ≤ (su.Yb φ).length := by
  have h : (su.Yb φ).idxOf v = (su.inY' φ).idxOf v + 1 ∧
      (su.inY' φ).idxOf v < (su.inY' φ).length := letterIdxOf_mid (su.Yb_nodup φ) hv
  rw [Yb_length]
  wr_omega

/-- The path `a*` is an inner path. -/
theorem aS_inner : 2 ≤ su.aS.1 ∧ su.aS.1 ≤ 8 * n - 3 := by rw [aS_val]; wr_omega

/-- The path `b*` is an inner path. -/
theorem bS_inner : 2 ≤ su.bS.1 ∧ su.bS.1 ≤ 8 * n - 3 := by rw [bS_val]; wr_omega

theorem aS_lt_bS : su.aS < su.bS := by rw [Fin.lt_def, aS_val, bS_val]; wr_omega

theorem wX_inX (φ : Fin 2) {k : Fin (8 * n)} (hk : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3) :
    su.wX φ k ∈ su.inX' φ :=
  su.mem_inX hk.1 hk.2 (su.wX_mem_pre φ k) (su.wX_Ω φ k)

theorem cX_inX (φ : Fin 2) {k : Fin (8 * n)} (hk : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3) :
    su.cX φ k ∈ su.inX' φ :=
  su.mem_inX hk.1 hk.2 (su.cX_mem_pre φ k) (su.cX_Ω φ k)

theorem wY_inY (φ : Fin 2) {k : Fin (8 * n)} (hk : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3) :
    su.wY φ k ∈ su.inY' φ :=
  su.mem_inY hk.1 hk.2 (su.wY_mem_pre φ k) (su.wY_Ω φ k)

theorem cY_inY (φ : Fin 2) {k : Fin (8 * n)} (hk : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3) :
    su.cY φ k ∈ su.inY' φ :=
  su.mem_inY hk.1 hk.2 (su.cY_mem_pre φ k) (su.cY_Ω φ k)

/-! ## Places in the hole and in the caps -/

theorem offX_zero : su.offX 0 = 0 := by simp [offX]

theorem offX_one : su.offX 1 = (su.Xb 0).length + su.prep.inG1.length := by simp [offX]

theorem offY_zero : su.offY 0 = (su.Xb 0).length + su.prep.inG1.length + (su.Xb 1).length +
    su.prep.inG2.length := by simp [offY]; wr_omega

theorem offY_one : su.offY 1 = (su.Xb 0).length + su.prep.inG1.length + (su.Xb 1).length +
    su.prep.inG2.length + (su.Yb 0).length + su.prep.inG3.length := by simp [offY]; wr_omega

theorem Ωc_length : su.Ωc.length = (su.Xb 0).length + su.prep.inG1.length + (su.Xb 1).length +
    su.prep.inG2.length + (su.Yb 0).length + su.prep.inG3.length + (su.Yb 1).length +
    su.prep.inG4.length := by
  rw [Ωc_eq]; simp only [List.length_append]

theorem Λ_idx_X {φ : Fin 2} {v : ℕ} (hv : v ∈ su.Xb φ) : (su.Λ φ).idxOf v = (su.Xb φ).idxOf v := by
  rw [Λ, List.append_assoc, List.append_assoc, letterIdxOf_append_left hv]

theorem Λ_idx_Y {φ : Fin 2} {v : ℕ} (hv : v ∈ su.Yb φ) :
    (su.Λ φ).idxOf v = (su.Xb φ).length + (su.Rs φ).length + (su.Yb φ).idxOf v := by
  have hnd := su.Λ_nodup φ
  rw [Λ] at hnd
  have hnd2 : ((su.Xb φ ++ su.Rs φ) ++ (su.Yb φ ++ su.Ls φ)).Nodup := by
    simpa only [List.append_assoc] using hnd
  have hxn : v ∉ su.Xb φ ++ su.Rs φ := fun h =>
    (List.nodup_append.mp hnd2).2.2 v h v (List.mem_append_left _ hv) rfl
  rw [Λ, List.append_assoc (su.Xb φ ++ su.Rs φ), List.idxOf_append_of_notMem hxn,
    letterIdxOf_append_left hv, List.length_append]

theorem Λ_length (φ : Fin 2) : (su.Λ φ).length =
    (su.Xb φ).length + (su.Rs φ).length + (su.Yb φ).length + (su.Ls φ).length := by
  simp only [Λ, List.length_append]

/-! ## Chords from paths -/

/-- **A chord of the hole of the refined annulus** from a path outside `C_g`. -/
theorem annChord {Q : Path} (hQ : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ_len : 2 ≤ Q.verts.length)
    (hQ_out : ∀ e ∈ Q.edges, e ∈ (T.outerSubgraph arcChoice su.ext.rc.Γ_g).edges)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < su.Ωc.length) (hi₂ : i₂ < su.Ωc.length)
    (hfirst : Q.first = su.Ωc[i₁]) (hlast : Q.last = su.Ωc[i₂])
    (hinner : ∀ v ∈ Q.verts, v ∈ su.ext.rc.Ω_g → v = Q.first ∨ v = Q.last)
    (hsteps : 2 ≤ letterSteps su.Ωc.length i₁ i₂) :
    ∃ ch : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc, ch.i₁ = i₁ ∧ ch.i₂ = i₂ ∧
      (∀ v, v ∈ ch.nds ↔ v ∈ Q.verts ∧ su.msA.M'.IsNode v) ∧ ch.nds.Sublist Q.verts ∧
      ch.OnCells su.msA.refs := by
  have hA := letterAnnulus_props su.ext.rc su.msA
  have hC := letterAnnulus_cells su.ext.rc su.msA
  exact letterChord_onCells hA.1 hA.2.1 su.hole_labs su.Ωc_nodup su.msA.refs hC.1 hC.2.1
    hC.2.2.1 hC.2.2.2.1 su.msA.chords_disjoint hQ hQ_len (fun e he => hC.2.2.2.2 e (hQ_out e he))
    hi₁ hi₂ hfirst hlast (fun v hv hvΩ => hinner v hv (su.mem_Ωc.mp hvΩ)) hsteps

/-- **A chord of the cap of the refined rectangle of family `φ`** from a path of the rectangle. -/
theorem rectChord (φ : Fin 2) {Q : Path}
    (hQ : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ_len : 2 ≤ Q.verts.length)
    (hQ_in : ∀ e ∈ Q.edges, e ∈ su.ext.rc.emb.eEmb '' (su.prep.rect φ).E_rect)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < (su.Λ φ).length) (hi₂ : i₂ < (su.Λ φ).length)
    (hfirst : Q.first = (su.Λ φ)[i₁]) (hlast : Q.last = (su.Λ φ)[i₂])
    (hinner : ∀ v ∈ Q.verts, v ∈ su.Λ φ → v = Q.first ∨ v = Q.last)
    (hsteps : 2 ≤ letterSteps (su.Λ φ).length i₁ i₂) :
    ∃ ch : LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ), ch.i₁ = i₁ ∧ ch.i₂ = i₂ ∧
      (∀ v, v ∈ ch.nds ↔ v ∈ Q.verts ∧ (su.msR φ).M'.IsNode v) ∧ ch.nds.Sublist Q.verts ∧
      ch.OnCells (su.msR φ).refs := by
  have hP := letterRect_props su.ext.rc (su.prep.rect φ) (su.msR φ)
  have hC := letterRect_cells su.ext.rc (su.prep.rect φ) (su.msR φ)
  exact letterChord_onCells hP.1 hP.2.1 (su.cap_labs φ) (su.Λ_nodup φ) (su.msR φ).refs hC.1
    hC.2.1 hC.2.2.1 hC.2.2.2.1 (su.msR φ).chords_disjoint hQ hQ_len
    (fun e he => hC.2.2.2.2 e (hQ_in e he)) hi₁ hi₂ hfirst hlast hinner hsteps

/-- A chord of the hole from an annulus path given by its facts (`AnnProps`), with its ends read
as places of `Ωc`. -/
theorem annChord_of {Q P₁ A P₂ : Path} {w₁ w₂ : ℕ} (hQ : su.AnnProps Q w₁ w₂ P₁ A P₂)
    (hw₁ : w₁ ∈ su.Ωc) (hw₂ : w₂ ∈ su.Ωc)
    (hsteps : 2 ≤ letterSteps su.Ωc.length (su.Ωc.idxOf w₁) (su.Ωc.idxOf w₂)) :
    ∃ ch : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc, ch.i₁ = su.Ωc.idxOf w₁ ∧
      ch.i₂ = su.Ωc.idxOf w₂ ∧ (∀ v, v ∈ ch.nds ↔ v ∈ Q.verts ∧ su.msA.M'.IsNode v) ∧
      ch.nds.Sublist Q.verts ∧ ch.OnCells su.msA.refs := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := hQ
  exact su.annChord h1 h2 h6 (List.idxOf_lt_length_of_mem hw₁) (List.idxOf_lt_length_of_mem hw₂)
    (by rw [List.getElem_idxOf]; exact h3) (by rw [List.getElem_idxOf]; exact h4) h7 hsteps

/-- The path of `S1 φ`: path `a*` of family `φ`. -/
def pathS1 (φ : Fin 2) : Path := su.ext.rc.emb.pushPath ((su.ext.st φ).rails su.aS)

/-- The path of `S2 φ`: path `b*` of family `φ`, backwards. -/
def pathS2 (φ : Fin 2) : Path := (su.ext.rc.emb.pushPath ((su.ext.st φ).rails su.bS)).reverse

/-! ## The eight chords -/

/-- **The eight chords of a handle band.** In the annulus: `W1` from the boundary `X` of `B` (path
`a*`) to the boundary `X` of `A` (path `b*`), `W2` from the boundary `Y` of `A` (path `b*`) to the
boundary `X` of `B` (path `b*`), `W3` from the boundary `Y` of `B` (path `b*`) to the boundary `Y`
of `A` (path `a*`), and `W4` from the boundary `X` of `A` (path `a*`) to the boundary `Y` of `B`
(path `a*`). In the rectangle of family `φ`: `S1 φ` is path `a*` from `X` to `Y`, and `S2 φ` is path
`b*` from `Y` to `X`. Each comes with its ends, its nodes, and its cells. -/
structure Chords where
  W1 : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc
  W2 : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc
  W3 : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc
  W4 : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc
  S1 : (φ : Fin 2) → LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ)
  S2 : (φ : Fin 2) → LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ)
  W1_i₁ : W1.i₁ = su.Ωc.idxOf (su.wX 1 su.aS)
  W1_i₂ : W1.i₂ = su.Ωc.idxOf (su.wX 0 su.bS)
  W2_i₁ : W2.i₁ = su.Ωc.idxOf (su.wY 0 su.bS)
  W2_i₂ : W2.i₂ = su.Ωc.idxOf (su.wX 1 su.bS)
  W3_i₁ : W3.i₁ = su.Ωc.idxOf (su.wY 1 su.bS)
  W3_i₂ : W3.i₂ = su.Ωc.idxOf (su.wY 0 su.aS)
  W4_i₁ : W4.i₁ = su.Ωc.idxOf (su.wX 0 su.aS)
  W4_i₂ : W4.i₂ = su.Ωc.idxOf (su.wY 1 su.aS)
  S1_i₁ : ∀ φ, (S1 φ).i₁ = (su.Λ φ).idxOf (su.cX φ su.aS)
  S1_i₂ : ∀ φ, (S1 φ).i₂ = (su.Λ φ).idxOf (su.cY φ su.aS)
  S2_i₁ : ∀ φ, (S2 φ).i₁ = (su.Λ φ).idxOf (su.cY φ su.bS)
  S2_i₂ : ∀ φ, (S2 φ).i₂ = (su.Λ φ).idxOf (su.cX φ su.bS)
  W1_nds : ∀ v, v ∈ W1.nds ↔ v ∈ su.pathW1.verts ∧ su.msA.M'.IsNode v
  W2_nds : ∀ v, v ∈ W2.nds ↔ v ∈ su.pathW2.verts ∧ su.msA.M'.IsNode v
  W3_nds : ∀ v, v ∈ W3.nds ↔ v ∈ su.pathW3.verts ∧ su.msA.M'.IsNode v
  W4_nds : ∀ v, v ∈ W4.nds ↔ v ∈ su.pathW4.verts ∧ su.msA.M'.IsNode v
  S1_nds : ∀ φ v, v ∈ (S1 φ).nds ↔ v ∈ (su.pathS1 φ).verts ∧ (su.msR φ).M'.IsNode v
  S2_nds : ∀ φ v, v ∈ (S2 φ).nds ↔ v ∈ (su.pathS2 φ).verts ∧ (su.msR φ).M'.IsNode v
  W1_sub : W1.nds.Sublist su.pathW1.verts
  W2_sub : W2.nds.Sublist su.pathW2.verts
  W3_sub : W3.nds.Sublist su.pathW3.verts
  W4_sub : W4.nds.Sublist su.pathW4.verts
  S1_sub : ∀ φ, (S1 φ).nds.Sublist (su.pathS1 φ).verts
  S2_sub : ∀ φ, (S2 φ).nds.Sublist (su.pathS2 φ).verts
  W1_cells : W1.OnCells su.msA.refs
  W2_cells : W2.OnCells su.msA.refs
  W3_cells : W3.OnCells su.msA.refs
  W4_cells : W4.OnCells su.msA.refs
  S1_cells : ∀ φ, (S1 φ).OnCells (su.msR φ).refs
  S2_cells : ∀ φ, (S2 φ).OnCells (su.msR φ).refs

/-- The chord `S1 φ` exists. -/
theorem chordS1_exists (φ : Fin 2) :
    ∃ ch : LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ),
      ch.i₁ = (su.Λ φ).idxOf (su.cX φ su.aS) ∧ ch.i₂ = (su.Λ φ).idxOf (su.cY φ su.aS) ∧
      (∀ v, v ∈ ch.nds ↔ v ∈ (su.pathS1 φ).verts ∧ (su.msR φ).M'.IsNode v) ∧
      ch.nds.Sublist (su.pathS1 φ).verts ∧ ch.OnCells (su.msR φ).refs := by
  have ha := su.aS_inner
  have hcXa := su.Xb_pos (su.cX_inX φ ha)
  have hcYa := su.Yb_pos (su.cY_inY φ ha)
  have hLΛ := su.Λ_length φ
  have hS1 := su.rail_props φ su.aS ha.1 ha.2
  have hcX := su.mem_Xb_of_inX (su.cX_inX φ ha)
  have hcY := su.mem_Yb_of_inY (su.cY_inY φ ha)
  have hl₁ : (su.Λ φ).idxOf (su.cX φ su.aS) < (su.Λ φ).length := by rw [su.Λ_idx_X hcX]; wr_omega
  have hl₂ : (su.Λ φ).idxOf (su.cY φ su.aS) < (su.Λ φ).length := by rw [su.Λ_idx_Y hcY]; wr_omega
  exact su.rectChord φ hS1.1 hS1.2.1 hS1.2.2.2.2.1 hl₁ hl₂
    (by rw [List.getElem_idxOf]; exact hS1.2.2.1) (by rw [List.getElem_idxOf]; exact hS1.2.2.2.1)
    hS1.2.2.2.2.2
    (by rw [letterSteps_of_gt (by rw [su.Λ_idx_Y hcY, su.Λ_idx_X hcX]; wr_omega) hl₂,
      su.Λ_idx_Y hcY, su.Λ_idx_X hcX]; wr_omega)

/-- The chord `S2 φ` exists. -/
theorem chordS2_exists (φ : Fin 2) :
    ∃ ch : LetterChord (su.msR φ).M'.toNodeMap (su.fr φ) (su.Λ φ),
      ch.i₁ = (su.Λ φ).idxOf (su.cY φ su.bS) ∧ ch.i₂ = (su.Λ φ).idxOf (su.cX φ su.bS) ∧
      (∀ v, v ∈ ch.nds ↔ v ∈ (su.pathS2 φ).verts ∧ (su.msR φ).M'.IsNode v) ∧
      ch.nds.Sublist (su.pathS2 φ).verts ∧ ch.OnCells (su.msR φ).refs := by
  have hb := su.bS_inner
  have hcXb := su.Xb_pos (su.cX_inX φ hb)
  have hcYb := su.Yb_pos (su.cY_inY φ hb)
  have hLΛ := su.Λ_length φ
  have hS2 := su.rail_props φ su.bS hb.1 hb.2
  have hne : (su.ext.rc.emb.pushPath ((su.ext.st φ).rails su.bS)).verts ≠ [] := hS2.1.1
  have hcX' := su.mem_Xb_of_inX (su.cX_inX φ hb)
  have hcY' := su.mem_Yb_of_inY (su.cY_inY φ hb)
  have hm₁ : (su.Λ φ).idxOf (su.cY φ su.bS) < (su.Λ φ).length := by rw [su.Λ_idx_Y hcY']; wr_omega
  have hm₂ : (su.Λ φ).idxOf (su.cX φ su.bS) < (su.Λ φ).length := by rw [su.Λ_idx_X hcX']; wr_omega
  exact su.rectChord φ (Q := su.pathS2 φ)
    (Path.reverse_isPathIn hS2.1) (by simpa [pathS2, Path.reverse] using hS2.2.1)
    (fun e he => hS2.2.2.2.2.1 e (by simpa [pathS2, Path.reverse] using he)) hm₁ hm₂
    (by rw [List.getElem_idxOf, pathS2, Path.reverse_first hne]; exact hS2.2.2.2.1)
    (by rw [List.getElem_idxOf, pathS2, Path.reverse_last hne]; exact hS2.2.2.1)
    (fun v hv hvΛ => by
      rw [pathS2, Path.reverse_first hne, Path.reverse_last hne]
      exact (hS2.2.2.2.2.2 v (by simpa [pathS2, Path.reverse] using hv) hvΛ).symm)
    (by rw [letterSteps_of_lt (by rw [su.Λ_idx_Y hcY', su.Λ_idx_X hcX']; wr_omega) hm₁,
      su.Λ_idx_Y hcY', su.Λ_idx_X hcX']; wr_omega)

theorem chords_exist : Nonempty su.Chords := by
  have ha := su.aS_inner
  have hb := su.bS_inner
  have hL := su.Ωc_length
  have o1 := su.offX_one
  have o2 := su.offY_zero
  have o3 := su.offY_one
  -- The ends on the boundaries.
  have pX0a := su.Xb_pos (su.wX_inX 0 ha)
  have pX0b := su.Xb_pos (su.wX_inX 0 hb)
  have pX1a := su.Xb_pos (su.wX_inX 1 ha)
  have pX1b := su.Xb_pos (su.wX_inX 1 hb)
  have pY0a := su.Yb_pos (su.wY_inY 0 ha)
  have pY0b := su.Yb_pos (su.wY_inY 0 hb)
  have pY1a := su.Yb_pos (su.wY_inY 1 ha)
  have pY1b := su.Yb_pos (su.wY_inY 1 hb)
  have mX0a := su.mem_Xb_of_inX (su.wX_inX 0 ha)
  have mX0b := su.mem_Xb_of_inX (su.wX_inX 0 hb)
  have mX1a := su.mem_Xb_of_inX (su.wX_inX 1 ha)
  have mX1b := su.mem_Xb_of_inX (su.wX_inX 1 hb)
  have mY0a := su.mem_Yb_of_inY (su.wY_inY 0 ha)
  have mY0b := su.mem_Yb_of_inY (su.wY_inY 0 hb)
  have mY1a := su.mem_Yb_of_inY (su.wY_inY 1 ha)
  have mY1b := su.mem_Yb_of_inY (su.wY_inY 1 hb)
  have iX0a := su.Ωc_idx_X mX0a
  have iX0b := su.Ωc_idx_X mX0b
  have iX1a := su.Ωc_idx_X mX1a
  have iX1b := su.Ωc_idx_X mX1b
  have iY0a := su.Ωc_idx_Y mY0a
  have iY0b := su.Ωc_idx_Y mY0b
  have iY1a := su.Ωc_idx_Y mY1a
  have iY1b := su.Ωc_idx_Y mY1b
  rw [su.offX_zero] at iX0a iX0b
  rw [o1] at iX1a iX1b
  rw [o2] at iY0a iY0b
  rw [o3] at iY1a iY1b
  have hΩ : ∀ {φ : Fin 2} {v : ℕ}, v ∈ su.Xb φ ∨ v ∈ su.Yb φ → v ∈ su.Ωc := fun h =>
    su.mem_Ωc.mpr (h.elim su.Xb_Ω su.Yb_Ω)
  obtain ⟨W1, a1, a2, a3, a4, a5⟩ := su.annChord_of su.pathW1_props (hΩ (Or.inl mX1a))
    (hΩ (Or.inl mX0b)) (by rw [letterSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega)
  obtain ⟨W2, b1, b2, b3, b4, b5⟩ := su.annChord_of su.pathW2_props (hΩ (Or.inr mY0b))
    (hΩ (Or.inl mX1b)) (by rw [letterSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega)
  obtain ⟨W3, c1, c2, c3, c4, c5⟩ := su.annChord_of su.pathW3_props (hΩ (Or.inr mY1b))
    (hΩ (Or.inr mY0a)) (by rw [letterSteps_of_lt (by wr_omega) (by wr_omega)]; wr_omega)
  obtain ⟨W4, d1, d2, d3, d4, d5⟩ := su.annChord_of su.pathW4_props (hΩ (Or.inl mX0a))
    (hΩ (Or.inr mY1a)) (by rw [letterSteps_of_gt (by wr_omega) (by wr_omega)]; wr_omega)
  choose S1 e1 e2 e3 e4 e5 using su.chordS1_exists
  choose S2 f1 f2 f3 f4 f5 using su.chordS2_exists
  exact ⟨⟨W1, W2, W3, W4, S1, S2, a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, f1, f2, a3, b3, c3,
    d3, e3, f3, a4, b4, c4, d4, e4, f4, a5, b5, c5, d5, e5, f5⟩⟩

end LetterHandleSetup

end

end MinorDecomp

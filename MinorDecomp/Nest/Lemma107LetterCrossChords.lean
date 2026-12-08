module

public import MinorDecomp.Nest.Lemma107LetterCrossPaths
public import MinorDecomp.Nest.Lemma107LetterHost
import MinorDecomp.Wram.FastArithHook

/-!
# The four chords of a crosscap band

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the closed inside of the
extra level cycle into four pieces. Here we trace the four paths of
`Nest/Lemma107LetterCrossPaths.lean` through the cells of their maps, and get four chords
(`LetterCrossChords`):

- `W1` and `W2` are chords of the hole of the refined annulus, read from the `X` boundary (labels
  `Ωc`);
- `S1` and `S2` are chords of the cap of the refined rectangle (labels `Λ`).

We also record where their ends sit on the two boundaries, and the labels of the four cuts
(`W1_ν`, ...). The kept arc of each cut is a run of the hole or of the cap, so its labels are a
piece of a turned list (`letterArcLabs_eq`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Tools on arcs and places in lists -/

/-- The number of corners forward from `i₂` to a later corner `i₁`. -/
theorem letterSteps_of_lt {L i₁ i₂ : ℕ} (h : i₂ < i₁) (h₁ : i₁ < L) :
    letterSteps L i₁ i₂ = i₁ - i₂ := by
  unfold letterSteps
  rw [show i₁ + L - i₂ = (i₁ - i₂) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]

/-- The number of corners forward from `i₂` to an earlier corner `i₁`. -/
theorem letterSteps_of_gt {L i₁ i₂ : ℕ} (h : i₁ < i₂) (h₂ : i₂ < L) :
    letterSteps L i₁ i₂ = i₁ + L - i₂ := by
  unfold letterSteps
  rw [Nat.mod_eq_of_lt (by wr_omega)]

/-- **The labels of an arc are a piece of the turned list.** -/
theorem letterArcLabs_eq {Ω : List ℕ} {i₂ steps : ℕ} (hsteps : steps ≤ Ω.length) :
    letterArcLabs Ω i₂ steps = (Ω.rotate i₂).take steps := by
  unfold letterArcLabs
  apply List.ext_getElem
  · simp; wr_omega
  · intro d h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    have hpos : 0 < Ω.length := by simp at h2; wr_omega
    rw [List.getElem_rotate, List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
    congr 1
    rw [Nat.add_comm]

/-- The place of an inner element of `[a] ++ l ++ [b]`. -/
theorem letterIdxOf_mid {a b v : ℕ} {l : List ℕ} (hnd : ([a] ++ l ++ [b]).Nodup) (hv : v ∈ l) :
    ([a] ++ l ++ [b]).idxOf v = l.idxOf v + 1 ∧ l.idxOf v < l.length := by
  have hva : v ≠ a := by
    intro h
    subst h
    have h' : (v :: (l ++ [b])).Nodup := by simpa using hnd
    exact (List.nodup_cons.mp h').1 (List.mem_append_left _ hv)
  refine ⟨?_, List.idxOf_lt_length_of_mem hv⟩
  rw [List.singleton_append, List.cons_append, List.idxOf_cons_ne _ (Ne.symm hva),
    letterIdxOf_append_left hv]

/-- The place of `l[p]` in the reversed list. -/
theorem letterIdxOf_reverse {l : List ℕ} (hnd : l.Nodup) {p : ℕ} (hp : p < l.length) :
    l.reverse.idxOf l[p] = l.length - 1 - p := by
  have hlt : l.length - 1 - p < l.reverse.length := by simp; wr_omega
  have h : l.reverse[l.length - 1 - p]'hlt = l[p] := by
    rw [List.getElem_reverse]
    congr 1
    wr_omega
  rw [← h]
  exact List.Nodup.idxOf_getElem (List.nodup_reverse.mpr hnd) _ hlt

/-- **A chord from a path, with its cells.** This is `letterChord_of_path`, with the cells of the
chord in the form of `LetterChord.OnCells`. -/
theorem letterChord_onCells {G : Graph} {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {f : Fin M.F} {Ω : List ℕ} (hΩ : M.faceLabs f = Ω.map some) (hΩnd : Ω.Nodup)
    {cs : List Cell} (refs : ∀ i : Fin cs.length, CellRefinement M cs[i])
    (hcells_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_cov : ∀ e, (∃ c ∈ cs, e ∈ c.edges) →
      ∃ i : Fin cs.length, e ∈ cs[i].edges ∧ ∀ i' : Fin cs.length, e ∈ cs[i'].edges → i' = i)
    (hcells_node_port : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcells_shared : ∀ i j : Fin cs.length, i ≠ j →
      ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    (hchords_disj : ∀ i j : Fin cs.length, i ≠ j →
      ∀ a ∈ cs[i].ports, ∀ b ∈ cs[i].ports, a ≠ b →
      ∀ a' ∈ cs[j].ports, ∀ b' ∈ cs[j].ports, a' ≠ b' →
        ¬ M.SameEdge ((refs i).chord a b) ((refs j).chord a' b'))
    {Q : Path} (hQ : Q.IsPathIn G {v | v < G.n} {e | e < G.m}) (hQ_len : 2 ≤ Q.verts.length)
    (hQ_edges : ∀ e ∈ Q.edges, ∃ c ∈ cs, e ∈ c.edges)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < Ω.length) (hi₂ : i₂ < Ω.length)
    (hfirst : Q.first = Ω[i₁]) (hlast : Q.last = Ω[i₂])
    (hinner : ∀ v ∈ Q.verts, v ∈ Ω → v = Q.first ∨ v = Q.last)
    (hsteps : 2 ≤ letterSteps Ω.length i₁ i₂) :
    ∃ ch : LetterChord M f Ω, ch.i₁ = i₁ ∧ ch.i₂ = i₂ ∧
      (∀ v, v ∈ ch.nds ↔ v ∈ Q.verts ∧ M.IsNode v) ∧ ch.nds.Sublist Q.verts ∧
      ch.OnCells refs := by
  obtain ⟨ch, h1, h2, h3, h4, h5⟩ := letterChord_of_path hM hχ hΩ hΩnd refs hcells_edges
    hcells_cov hcells_node_port hcells_shared hchords_disj hQ hQ_len hQ_edges hi₁ hi₂ hfirst
    hlast hinner hsteps
  refine ⟨ch, h1, h2, h3, h4, fun k => ?_⟩
  obtain ⟨i, -, ha, hb, hΦ⟩ := h5 k
  refine ⟨i, _, ha, _, hb, fun h => ?_, hΦ⟩
  have := (List.Nodup.getElem_inj_iff ch.hnd).mp h
  wr_omega

namespace LetterCrossSetup

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s p n c : ℕ} {hn : 10 ≤ n} {hs : 0 < s}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {hc_room : c + wallBandStepD p * n < s}
  {mP g1 g2 : ℕ} {P_paths : Fin mP → Path} {radX₀ radY₀ : Fin mP → Path}
  {radG1 : Fin g1 → Path} {radG2 : Fin g2 → Path}
  (su : LetterCrossSetup T hR arcChoice hn hs hN hc_room P_paths radX₀ radY₀ radG1 radG2)

/-! ## The two faces -/

/-- The hole of the refined annulus, read from the `X` boundary. -/
abbrev fa : Fin su.msA.M'.F := su.msA.M'.faceStep^[su.prep.shift] (letterHole su.ext.rc su.msA)

/-- The cap of the refined rectangle. -/
abbrev fr : Fin su.msR.M'.F := letterCap su.ext.rc su.prep.rect su.msR

/-! ## The boundaries -/

/-- The inner nodes of the `X` boundary. -/
abbrev inX' : List ℕ := su.prep.rect.inX.map su.ext.rc.emb.vEmb

/-- The inner nodes of the `Y` boundary, in the order of the cap. -/
abbrev inY' : List ℕ := su.prep.rect.inY.map su.ext.rc.emb.vEmb

theorem Xb_nodup : su.Xb.Nodup := by
  have h := su.Ωc_nodup
  rw [Ωc_eq, List.append_assoc, List.append_assoc] at h
  exact (List.nodup_append.mp h).1

theorem Yb_nodup : su.Yb.Nodup := by
  have h := su.Ωc_nodup
  rw [Ωc_eq] at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.1

theorem Xb_length : su.Xb.length = su.inX'.length + 2 := by simp [Xb]

theorem Yb_length : su.Yb.length = su.inY'.length + 2 := by simp [Yb]

/-- A point of an inner path on the `X` boundary sits strictly inside the boundary. -/
theorem Xb_pos {v : ℕ} (hv : v ∈ su.inX') :
    1 ≤ su.Xb.idxOf v ∧ su.Xb.idxOf v + 2 ≤ su.Xb.length := by
  have h : su.Xb.idxOf v = su.inX'.idxOf v + 1 ∧ su.inX'.idxOf v < su.inX'.length :=
    letterIdxOf_mid su.Xb_nodup hv
  rw [Xb_length]
  wr_omega

theorem Yb_pos {v : ℕ} (hv : v ∈ su.inY') :
    1 ≤ su.Yb.idxOf v ∧ su.Yb.idxOf v + 2 ≤ su.Yb.length := by
  have hv' : v ∈ su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb := by
    rw [List.map_reverse]; exact List.mem_reverse.mpr hv
  have h : su.Yb.idxOf v = (su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb).idxOf v + 1 ∧
      (su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb).idxOf v <
        (su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb).length :=
    letterIdxOf_mid su.Yb_nodup hv'
  have hl : (su.prep.rect.inY.reverse.map su.ext.rc.emb.vEmb).length = su.inY'.length := by simp
  rw [Yb_length]
  wr_omega

theorem mem_Xb_of_inX {v : ℕ} (hv : v ∈ su.inX') : v ∈ su.Xb := by
  simp only [Xb, List.mem_append]; exact Or.inl (Or.inr hv)

theorem mem_Yb_of_inY {v : ℕ} (hv : v ∈ su.inY') : v ∈ su.Yb := by
  simp only [Yb, List.mem_append, List.map_reverse, List.mem_reverse]; exact Or.inl (Or.inr hv)

/-- The path `a*` is an inner path. -/
theorem aS_inner : 2 ≤ su.aS.1 ∧ su.aS.1 ≤ 8 * n - 3 := by rw [aS_val]; wr_omega

/-- The path `b*` is an inner path. -/
theorem bS_inner : 2 ≤ su.bS.1 ∧ su.bS.1 ≤ 8 * n - 3 := by rw [bS_val]; wr_omega

theorem aS_lt_bS : su.aS < su.bS := by rw [Fin.lt_def, aS_val, bS_val]; wr_omega

theorem wX_inX {k : Fin (8 * n)} (hk : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3) : su.wX k ∈ su.inX' :=
  su.mem_inX hk.1 hk.2 (su.wX_mem_pre k) (su.wX_Ω k)

theorem cX_inX {k : Fin (8 * n)} (hk : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3) : su.cX k ∈ su.inX' :=
  su.mem_inX hk.1 hk.2 (su.cX_mem_pre k) (su.cX_Ω k)

theorem wY_inY {k : Fin (8 * n)} (hk : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3) : su.wY k ∈ su.inY' :=
  su.mem_inY hk.1 hk.2 (su.wY_mem_pre k) (su.wY_Ω k)

theorem cY_inY {k : Fin (8 * n)} (hk : 2 ≤ k.1 ∧ k.1 ≤ 8 * n - 3) : su.cY k ∈ su.inY' :=
  su.mem_inY hk.1 hk.2 (su.cY_mem_pre k) (su.cY_Ω k)

/-! ## Places in the hole and in the cap -/

theorem Ωc_idx_X {v : ℕ} (hv : v ∈ su.Xb) : su.Ωc.idxOf v = su.Xb.idxOf v := by
  rw [Ωc_eq, List.append_assoc, List.append_assoc, letterIdxOf_append_left hv]

theorem Ωc_idx_Y {v : ℕ} (hv : v ∈ su.Yb) :
    su.Ωc.idxOf v = su.Xb.length + su.prep.inG1.length + su.Yb.idxOf v := by
  have hnd := su.Ωc_nodup
  rw [Ωc_eq] at hnd
  have hnd2 : ((su.Xb ++ su.prep.inG1) ++ (su.Yb ++ su.prep.inG2)).Nodup := by
    simpa only [List.append_assoc] using hnd
  have hxn : v ∉ su.Xb ++ su.prep.inG1 := fun h =>
    (List.nodup_append.mp hnd2).2.2 v h v (List.mem_append_left _ hv) rfl
  rw [Ωc_eq, List.append_assoc (su.Xb ++ su.prep.inG1), List.idxOf_append_of_notMem hxn,
    letterIdxOf_append_left hv, List.length_append]

theorem Ωc_length : su.Ωc.length =
    su.Xb.length + su.prep.inG1.length + su.Yb.length + su.prep.inG2.length := by
  rw [Ωc_eq]; simp only [List.length_append]

theorem Λ_idx_X {v : ℕ} (hv : v ∈ su.Xb) : su.Λ.idxOf v = su.Xb.idxOf v := by
  rw [Λ, List.append_assoc, List.append_assoc, letterIdxOf_append_left hv]

theorem Λ_idx_Y {v : ℕ} (hv : v ∈ su.Yb) :
    su.Λ.idxOf v = su.Xb.length + su.Rs.length + (su.Yb.length - 1 - su.Yb.idxOf v) := by
  have hnd := su.Λ_nodup
  rw [Λ] at hnd
  have hnd2 : ((su.Xb ++ su.Rs) ++ (su.Yb.reverse ++ su.Ls)).Nodup := by
    simpa only [List.append_assoc] using hnd
  have hv' : v ∈ su.Yb.reverse := List.mem_reverse.mpr hv
  have hxn : v ∉ su.Xb ++ su.Rs := fun h =>
    (List.nodup_append.mp hnd2).2.2 v h v (List.mem_append_left _ hv') rfl
  have hp := List.idxOf_lt_length_of_mem hv
  have hr : su.Yb.reverse.idxOf v = su.Yb.length - 1 - su.Yb.idxOf v := by
    conv_lhs => rw [← List.getElem_idxOf hp]
    exact letterIdxOf_reverse su.Yb_nodup hp
  rw [Λ, List.append_assoc (su.Xb ++ su.Rs), List.idxOf_append_of_notMem hxn,
    letterIdxOf_append_left hv', hr, List.length_append]

theorem Λ_length : su.Λ.length = su.Xb.length + su.Rs.length + su.Yb.length + su.Ls.length := by
  simp only [Λ, List.length_append, List.length_reverse]

/-! ## The four chords -/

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

/-- **A chord of the cap of the refined rectangle** from a path of the rectangle. -/
theorem rectChord {Q : Path} (hQ : Q.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hQ_len : 2 ≤ Q.verts.length)
    (hQ_in : ∀ e ∈ Q.edges, e ∈ su.ext.rc.emb.eEmb '' su.prep.rect.E_rect)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < su.Λ.length) (hi₂ : i₂ < su.Λ.length)
    (hfirst : Q.first = su.Λ[i₁]) (hlast : Q.last = su.Λ[i₂])
    (hinner : ∀ v ∈ Q.verts, v ∈ su.Λ → v = Q.first ∨ v = Q.last)
    (hsteps : 2 ≤ letterSteps su.Λ.length i₁ i₂) :
    ∃ ch : LetterChord su.msR.M'.toNodeMap su.fr su.Λ, ch.i₁ = i₁ ∧ ch.i₂ = i₂ ∧
      (∀ v, v ∈ ch.nds ↔ v ∈ Q.verts ∧ su.msR.M'.IsNode v) ∧ ch.nds.Sublist Q.verts ∧
      ch.OnCells su.msR.refs := by
  have hP := letterRect_props su.ext.rc su.prep.rect su.msR
  have hC := letterRect_cells su.ext.rc su.prep.rect su.msR
  exact letterChord_onCells hP.1 hP.2.1 su.cap_labs su.Λ_nodup su.msR.refs hC.1 hC.2.1
    hC.2.2.1 hC.2.2.2.1 su.msR.chords_disjoint hQ hQ_len (fun e he => hC.2.2.2.2 e (hQ_in e he))
    hi₁ hi₂ hfirst hlast hinner hsteps

/-- The path of `S2`: path `b*` backwards. -/
def pathS2 : Path := (su.ext.rc.emb.pushPath (su.ext.st.rails su.bS)).reverse

/-- The path of `S1`: path `a*`. -/
def pathS1 : Path := su.ext.rc.emb.pushPath (su.ext.st.rails su.aS)

/-- **The four chords of a crosscap band.** `W1` runs from the `Y` boundary (path `a*`) to the `X`
boundary (path `b*`), `W2` from the `X` boundary (path `a*`) to the `Y` boundary (path `b*`), both
in the annulus. `S1` is path `a*` from `X` to `Y`, and `S2` is path `b*` from `Y` to `X`, both in
the rectangle. Each comes with its ends, its nodes, and its cells. -/
structure Chords where
  W1 : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc
  S1 : LetterChord su.msR.M'.toNodeMap su.fr su.Λ
  W2 : LetterChord su.msA.M'.toNodeMap su.fa su.Ωc
  S2 : LetterChord su.msR.M'.toNodeMap su.fr su.Λ
  W1_i₁ : W1.i₁ = su.Ωc.idxOf (su.wY su.aS)
  W1_i₂ : W1.i₂ = su.Ωc.idxOf (su.wX su.bS)
  S1_i₁ : S1.i₁ = su.Λ.idxOf (su.cX su.aS)
  S1_i₂ : S1.i₂ = su.Λ.idxOf (su.cY su.aS)
  W2_i₁ : W2.i₁ = su.Ωc.idxOf (su.wX su.aS)
  W2_i₂ : W2.i₂ = su.Ωc.idxOf (su.wY su.bS)
  S2_i₁ : S2.i₁ = su.Λ.idxOf (su.cY su.bS)
  S2_i₂ : S2.i₂ = su.Λ.idxOf (su.cX su.bS)
  W1_nds : ∀ v, v ∈ W1.nds ↔ v ∈ su.pathW1.verts ∧ su.msA.M'.IsNode v
  S1_nds : ∀ v, v ∈ S1.nds ↔ v ∈ su.pathS1.verts ∧ su.msR.M'.IsNode v
  W2_nds : ∀ v, v ∈ W2.nds ↔ v ∈ su.pathW2.verts ∧ su.msA.M'.IsNode v
  S2_nds : ∀ v, v ∈ S2.nds ↔ v ∈ su.pathS2.verts ∧ su.msR.M'.IsNode v
  W1_sub : W1.nds.Sublist su.pathW1.verts
  S1_sub : S1.nds.Sublist su.pathS1.verts
  W2_sub : W2.nds.Sublist su.pathW2.verts
  S2_sub : S2.nds.Sublist su.pathS2.verts
  W1_cells : W1.OnCells su.msA.refs
  S1_cells : S1.OnCells su.msR.refs
  W2_cells : W2.OnCells su.msA.refs
  S2_cells : S2.OnCells su.msR.refs

theorem chords_exist : Nonempty su.Chords := by
  have ha := su.aS_inner
  have hb := su.bS_inner
  -- The ends on the boundaries.
  have hwXa := su.Xb_pos (su.wX_inX ha)
  have hwXb := su.Xb_pos (su.wX_inX hb)
  have hwYa := su.Yb_pos (su.wY_inY ha)
  have hwYb := su.Yb_pos (su.wY_inY hb)
  have hcXa := su.Xb_pos (su.cX_inX ha)
  have hcXb := su.Xb_pos (su.cX_inX hb)
  have hcYa := su.Yb_pos (su.cY_inY ha)
  have hcYb := su.Yb_pos (su.cY_inY hb)
  have hLΩ := su.Ωc_length
  have hLΛ := su.Λ_length
  -- `W1`.
  have hW1 := su.pathW1_props
  have hmY := su.mem_Yb_of_inY (su.wY_inY ha)
  have hmX := su.mem_Xb_of_inX (su.wX_inX hb)
  have hi₁ : su.Ωc.idxOf (su.wY su.aS) < su.Ωc.length := by rw [su.Ωc_idx_Y hmY]; wr_omega
  have hi₂ : su.Ωc.idxOf (su.wX su.bS) < su.Ωc.length := by rw [su.Ωc_idx_X hmX]; wr_omega
  obtain ⟨W1, h1, h2, h3, h4, h5⟩ := su.annChord hW1.1 hW1.2.1 hW1.2.2.2.2.2.1 hi₁ hi₂
    (by rw [List.getElem_idxOf]; exact hW1.2.2.1) (by rw [List.getElem_idxOf]; exact hW1.2.2.2.1)
    hW1.2.2.2.2.2.2
    (by rw [letterSteps_of_lt (by rw [su.Ωc_idx_Y hmY, su.Ωc_idx_X hmX]; wr_omega) hi₁,
      su.Ωc_idx_Y hmY, su.Ωc_idx_X hmX]; wr_omega)
  -- `W2`.
  have hW2 := su.pathW2_props
  have hmX' := su.mem_Xb_of_inX (su.wX_inX ha)
  have hmY' := su.mem_Yb_of_inY (su.wY_inY hb)
  have hj₁ : su.Ωc.idxOf (su.wX su.aS) < su.Ωc.length := by rw [su.Ωc_idx_X hmX']; wr_omega
  have hj₂ : su.Ωc.idxOf (su.wY su.bS) < su.Ωc.length := by rw [su.Ωc_idx_Y hmY']; wr_omega
  obtain ⟨W2, k1, k2, k3, k4, k5⟩ := su.annChord hW2.1 hW2.2.1 hW2.2.2.2.2.2.1 hj₁ hj₂
    (by rw [List.getElem_idxOf]; exact hW2.2.2.1) (by rw [List.getElem_idxOf]; exact hW2.2.2.2.1)
    hW2.2.2.2.2.2.2
    (by rw [letterSteps_of_gt (by rw [su.Ωc_idx_Y hmY', su.Ωc_idx_X hmX']; wr_omega) hj₂,
      su.Ωc_idx_Y hmY', su.Ωc_idx_X hmX']; wr_omega)
  -- `S1`.
  have hS1 := su.rail_props su.aS ha.1 ha.2
  have hcX := su.mem_Xb_of_inX (su.cX_inX ha)
  have hcY := su.mem_Yb_of_inY (su.cY_inY ha)
  have hl₁ : su.Λ.idxOf (su.cX su.aS) < su.Λ.length := by rw [su.Λ_idx_X hcX]; wr_omega
  have hl₂ : su.Λ.idxOf (su.cY su.aS) < su.Λ.length := by rw [su.Λ_idx_Y hcY]; wr_omega
  obtain ⟨S1, l1, l2, l3, l4, l5⟩ := su.rectChord hS1.1 hS1.2.1 hS1.2.2.2.2.1 hl₁ hl₂
    (by rw [List.getElem_idxOf]; exact hS1.2.2.1) (by rw [List.getElem_idxOf]; exact hS1.2.2.2.1)
    hS1.2.2.2.2.2
    (by rw [letterSteps_of_gt (by rw [su.Λ_idx_Y hcY, su.Λ_idx_X hcX]; wr_omega) hl₂,
      su.Λ_idx_Y hcY, su.Λ_idx_X hcX]; wr_omega)
  -- `S2`.
  have hS2 := su.rail_props su.bS hb.1 hb.2
  have hne : (su.ext.rc.emb.pushPath (su.ext.st.rails su.bS)).verts ≠ [] := hS2.1.1
  have hcX' := su.mem_Xb_of_inX (su.cX_inX hb)
  have hcY' := su.mem_Yb_of_inY (su.cY_inY hb)
  have hm₁ : su.Λ.idxOf (su.cY su.bS) < su.Λ.length := by rw [su.Λ_idx_Y hcY']; wr_omega
  have hm₂ : su.Λ.idxOf (su.cX su.bS) < su.Λ.length := by rw [su.Λ_idx_X hcX']; wr_omega
  obtain ⟨S2, m1, m2, m3, m4, m5⟩ := su.rectChord (Q := su.pathS2)
    (Path.reverse_isPathIn hS2.1) (by simpa [pathS2, Path.reverse] using hS2.2.1)
    (fun e he => hS2.2.2.2.2.1 e (by simpa [pathS2, Path.reverse] using he)) hm₁ hm₂
    (by rw [List.getElem_idxOf, pathS2, Path.reverse_first hne]; exact hS2.2.2.2.1)
    (by rw [List.getElem_idxOf, pathS2, Path.reverse_last hne]; exact hS2.2.2.1)
    (fun v hv hvΛ => by
      rw [pathS2, Path.reverse_first hne, Path.reverse_last hne]
      exact (hS2.2.2.2.2.2 v (by simpa [pathS2, Path.reverse] using hv) hvΛ).symm)
    (by rw [letterSteps_of_lt (by rw [su.Λ_idx_Y hcY', su.Λ_idx_X hcX']; wr_omega) hm₁,
      su.Λ_idx_Y hcY', su.Λ_idx_X hcX']; wr_omega)
  exact ⟨⟨W1, S1, W2, S2, h1, h2, l1, l2, k1, k2, m1, m2, h3, l3, k3, m3, h4, l4, k4, m4, h5, l5,
    k5, m5⟩⟩

end LetterCrossSetup

end

end MinorDecomp

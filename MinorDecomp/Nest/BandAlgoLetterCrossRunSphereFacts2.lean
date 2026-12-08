/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereFacts
public import MinorDecomp.Nest.BandAlgoGluePiece2
public import MinorDecomp.Nest.BandAlgoGlueRefine
public import MinorDecomp.Nest.BandAlgoLayersTraceMath
import MinorDecomp.Nest.BandAlgoLetterCrossRunCropMath
import MinorDecomp.Nest.BandAlgoGlueMap
import MinorDecomp.Nest.BandAlgoPasteSkelMath
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d) Chord-Table and Trace-Congruence Helpers (`BandAlgoLetterCrossRunSphereFacts2`)

Pure mathematical helpers connecting the WRAM flat chord tables (`lcRefineChordTabDet`,
`lcPieceRecPref`, `chordLookup10`) and trace functions (`tracePathDet`, `traceCycleDet`) to the
abstract refined-cell chord functions used by `letterCrossSphereDet`.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

/-! ## 1. Chord-Table, Trace-Congruence, and Size Helpers -/

public section

theorem lcRun_pasteN_F_le {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS₂ : M₂.IsSimpleFace x₂) :
    (M₁.pasteN M₂ x₁ x₂ h1 h2 hL hS₂).F ≤ M₁.F + M₂.F := by
  have hF : (M₁.pasteN M₂ x₁ x₂ h1 h2 hL hS₂).F =
      surfCount (M₁.outFace x₁) M₁.F + surfCount (M₂.outFace x₂) M₂.F := rfl
  have hc1 := surfCount_le (M₁.outFace x₁) M₁.F
  have hc2 := surfCount_le (M₂.outFace x₂) M₂.F
  wr_omega

theorem lcRun_mkBandSkelDet_F (baseMap : Map) (vCls corners : List ℕ) (edgeLabs : List (List ℕ))
    (h : 4 * edgeLabs.length ≤ baseMap.F) :
    (mkBandSkelDet baseMap vCls corners edgeLabs h).F =
      baseMap.F + 4 * edgeLabs.flatten.length := by
  unfold mkBandSkelDet
  rw [subEdgesDet_F]
  change baseMap.F + 4 * _ = baseMap.F + 4 * edgeLabs.flatten.length
  congr 2
  rw [List.length_flatMap, List.length_flatten]
  unfold mkEdgeSubList
  rw [List.map_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2; simp

theorem lcRun_slice_length_le (L : List ℕ) (lo hi : ℕ) : (lcSlice L lo hi).length ≤ L.length := by
  unfold lcSlice
  simp only [List.length_take, List.length_drop]
  wr_omega

theorem lcRun_slice_mem {L : List ℕ} {lo hi v : ℕ} (hv : v ∈ lcSlice L lo hi) : v ∈ L :=
  List.mem_of_mem_drop (List.mem_of_mem_take hv)

theorem lcRun_tail_dropLast_length_le (L : List ℕ) : L.tail.dropLast.length ≤ L.length := by
  simp only [List.length_dropLast, List.length_tail]; wr_omega

theorem lcRun_tail_dropLast_mem {L : List ℕ} {v : ℕ} (hv : v ∈ L.tail.dropLast) : v ∈ L :=
  List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)

theorem lcRun_refineChordTab_slots_and_lookup {M0 M' : NodeMap} {cs : List Cell}
    (hcs : ∀ c ∈ cs, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
      ∃ h : c.face < M0.F, M0.AppearsAround ⟨c.face, h⟩ c.ports)
    (refs : ∀ k : Fin cs.length, CellRefinement M' cs[k])
    (hF_le : M0.F ≤ M'.F) (hF_pos : 0 < M'.F)
    (hchord : ∀ k : Fin cs.length, ∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
      lcRefineChordFn M0.F M' cs cs.length k.1 a b = ((refs k).chord a b).1) :
    let ch := lcRefineChordTabDet M0.F M' cs cs.length
    (∀ k < cs.length, ∀ s, 4 ≤ s → s < 10 → ch.getD (10 * k + s) 0 < M'.F) ∧
    (∀ k : Fin cs.length, ∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
      chordLookup10 ch k.1 a b = lcRefineChordFn M0.F M' cs cs.length k.1 a b) := by
  intro ch
  have h3info : ∀ (k : Fin cs.length), cs[k].ports.length = 3 →
      let base := lcRefineCellBase M0.F cs cs.length k.1
      let u := M'.labN (base + 2) - 1
      let v := M'.labN (base + 6) - 1
      let w := M'.labN (base + 10) - 1
      u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
      (∀ a ∈ cs[k].ports, a = u ∨ a = v ∨ a = w) ∧ base + 11 < M'.F := by
    intro k hc3
    wr_set c := cs[k]
    wr_set base := lcRefineCellBase M0.F cs cs.length k.1
    wr_set u := M'.labN (base + 2) - 1
    wr_set v := M'.labN (base + 6) - 1
    wr_set w := M'.labN (base + 10) - 1
    obtain ⟨hnd, _, _, _⟩ := hcs c (List.getElem_mem k.2)
    have hch_eval : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
        ((refs k).chord a b).1 =
          (if a = u then if b = v then base + 2 else base + 11
           else if a = v then if b = w then base + 6 else base + 3
           else if b = u then base + 10 else base + 7) := by
      intro a ha b hb hab
      have h1 := (hchord k a ha b hb hab).symm
      rw [h1]
      unfold lcRefineChordFn lcCellRefMeta
      rw [List.getD_eq_getElem _ _ k.2]
      have hc3' : cs[k.1].ports.length = 3 := hc3
      simp only [hc3', ↓reduceIte]
      rfl
    rcases List.length_eq_three.mp hc3 with ⟨p0, p1, p2, hp⟩
    rw [hp] at hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨h01, h02⟩, ⟨h12, _⟩⟩ := hnd
    have h01' : p0 ≠ p1 := h01; have h02' : p0 ≠ p2 := h02; have h12' : p1 ≠ p2 := h12
    have hp0 : p0 ∈ c.ports := by simp [hp]
    have hp1 : p1 ∈ c.ports := by simp [hp]
    have hp2 : p2 ∈ c.ports := by simp [hp]
    have hlab_eq : ∀ a ∈ c.ports, ∀ b ∈ c.ports, a ≠ b →
        M'.lab ((refs k).chord a b) = some a := fun a ha b hb hab =>
      ((refs k).chord_lab a ha b hb hab).1
    have hnot_two_out : ∀ a1 ∈ c.ports, ∀ a2 ∈ c.ports, ∀ b ∈ c.ports,
        a1 ≠ a2 → a1 ≠ b → a2 ≠ b → a1 ≠ u → a1 ≠ v → a2 ≠ u → a2 ≠ v → False := by
      intro a1 ha1 a2 ha2 b hb h12a h1b h2b h1u h1v h2u h2v
      have e1 := hch_eval a1 ha1 b hb h1b
      have e2 := hch_eval a2 ha2 b hb h2b
      simp only [h1u, h1v, h2u, h2v, ↓reduceIte] at e1 e2
      have hfin : (refs k).chord a1 b = (refs k).chord a2 b := Fin.ext (e1.trans e2.symm)
      have hl1 := hlab_eq a1 ha1 b hb h1b
      have hl2 := hlab_eq a2 ha2 b hb h2b
      rw [hfin] at hl1
      exact h12a (Option.some.inj (hl1.symm.trans hl2))
    have hmem_uv : ∀ a ∈ c.ports, ∀ b ∈ c.ports, ∀ d ∈ c.ports,
        a ≠ b → b ≠ d → d ≠ a →
        (a = u ∨ a = v) ∨ (b = u ∨ b = v) := by
      intro a ha b hb d hd hab hbd hda
      by_contra h
      push Not at h
      exact hnot_two_out a ha b hb d hd hab hda.symm hbd h.1.1 h.1.2 h.2.1 h.2.2
    -- At least two of p0, p1, p2 lie in {u, v}, so u ≠ v and both u, v ∈ {p0, p1, p2}.
    have hpair_uv : ∃ q ∈ c.ports, u ∈ c.ports ∧ v ∈ c.ports ∧ u ≠ v ∧ q ≠ u ∧ q ≠ v ∧
        ∀ a ∈ c.ports, a = u ∨ a = v ∨ a = q := by
      by_cases h0 : p0 = u ∨ p0 = v
      · by_cases h1 : p1 = u ∨ p1 = v
        · rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
          · exact absurd rfl h01'
          · exact ⟨p2, hp2, hp0, hp1, h01', h02'.symm, h12'.symm, fun a ha => by
              rw [hp] at ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; tauto⟩
          · exact ⟨p2, hp2, hp1, hp0, h01'.symm, h12'.symm, h02'.symm, fun a ha => by
              rw [hp] at ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; tauto⟩
          · exact absurd rfl h01'
        · have h2 : p2 = u ∨ p2 = v := by
            rcases hmem_uv p1 hp1 p2 hp2 p0 hp0 h12' h02'.symm h01' with h | h
            · exact absurd h h1
            · exact h
          rcases h0 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl h02'
          · exact ⟨p1, hp1, hp0, hp2, h02', h01'.symm, h12', fun a ha => by
              rw [hp] at ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; tauto⟩
          · exact ⟨p1, hp1, hp2, hp0, h02'.symm, h12', h01'.symm, fun a ha => by
              rw [hp] at ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; tauto⟩
          · exact absurd rfl h02'
      · have h1 : p1 = u ∨ p1 = v := by
          rcases hmem_uv p0 hp0 p1 hp1 p2 hp2 h01' h12' h02'.symm with h | h
          · exact absurd h h0
          · exact h
        have h2 : p2 = u ∨ p2 = v := by
          rcases hmem_uv p0 hp0 p2 hp2 p1 hp1 h02' h12'.symm h01'.symm with h | h
          · exact absurd h h0
          · exact h
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl h12'
        · exact ⟨p0, hp0, hp1, hp2, h12', h01', h02', fun a ha => by
            rw [hp] at ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; tauto⟩
        · exact ⟨p0, hp0, hp2, hp1, h12'.symm, h02', h01', fun a ha => by
            rw [hp] at ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; tauto⟩
        · exact absurd rfl h12'
    obtain ⟨q, hq, hu, hv, huv, hqu, hqv, hall⟩ := hpair_uv
    have hqu_val : ((refs k).chord q u).1 = base + 10 := by
      have := hch_eval q hq u hu hqu
      simpa [hqu, hqv] using this
    have hq_eq_w : q = w := by
      have hlab := hlab_eq q hq u hu hqu
      have h10lt : base + 10 < M'.F := hqu_val ▸ ((refs k).chord q u).2
      have hfin : (refs k).chord q u = ⟨base + 10, h10lt⟩ := Fin.ext hqu_val
      rw [hfin] at hlab
      have hln : M'.labN (base + 10) = q + 1 := by
        unfold NodeMap.labN; rw [dite_eq_left h10lt, hlab]; rfl
      dsimp only [w]; wr_omega
    subst hq_eq_w
    have huw_val : ((refs k).chord u w).1 = base + 11 := by
      have := hch_eval u hu w hq hqu.symm
      simpa [hqv] using this
    have h11lt : base + 11 < M'.F := huw_val ▸ ((refs k).chord u w).2
    exact ⟨huv, hqv.symm, hqu, hall, h11lt⟩
  constructor
  · intro k hk s hs4 hs10
    have hslot := lcRefineChordTabDet_slot M0.F M' cs cs.length hk (by wr_omega : s < 10)
    rw [hslot]
    have hne : k ≠ cs.length := ne_of_lt hk
    rw [List.getD_eq_getElem _ _ hk]
    wr_set c := cs[k]
    wr_set base := lcRefineCellBase M0.F cs cs.length k
    obtain ⟨hnd, hle, hf0, _⟩ := hcs c (List.getElem_mem hk)
    by_cases hc2 : c.ports.length = 2
    · rcases List.length_eq_two.mp hc2 with ⟨p0, p1, hp⟩
      rw [hp] at hnd
      have h01 : p0 ≠ p1 := by simpa using hnd
      have hp0_mem : p0 ∈ cs[k].ports := by change p0 ∈ c.ports; simp [hp]
      have hp1_mem : p1 ∈ cs[k].ports := by change p1 ∈ c.ports; simp [hp]
      have hch01 := hchord ⟨k, hk⟩ p0 hp0_mem p1 hp1_mem h01
      have hch10 := hchord ⟨k, hk⟩ p1 hp1_mem p0 hp0_mem h01.symm
      have hev01 : (if p0 = M'.labN base - 1 then base else base + 1) < M'.F := by
        have hlt := ((refs ⟨k, hk⟩).chord p0 p1).2
        rw [← hch01] at hlt
        unfold lcRefineChordFn lcCellRefMeta at hlt
        rw [List.getD_eq_getElem _ _ hk] at hlt
        have hc2' : cs[k].ports.length = 2 := hc2
        simp only [hc2', ↓reduceIte] at hlt
        exact hlt
      have hev10 : (if p1 = M'.labN base - 1 then base else base + 1) < M'.F := by
        have hlt := ((refs ⟨k, hk⟩).chord p1 p0).2
        rw [← hch10] at hlt
        unfold lcRefineChordFn lcCellRefMeta at hlt
        rw [List.getD_eq_getElem _ _ hk] at hlt
        have hc2' : cs[k].ports.length = 2 := hc2
        simp only [hc2', ↓reduceIte] at hlt
        exact hlt
      have hrow : lcRefineChordRow M' c (decide (k = cs.length)) base =
          [2, p0, p1, 0, if p0 = M'.labN base - 1 then base else base + 1,
            if p1 = M'.labN base - 1 then base else base + 1, 0, 0, 0, 0] := by
        unfold lcRefineChordRow
        simp [hne, hp]
      rw [hrow]
      interval_cases s
      · simpa using hev01
      · simpa using hev10
      · simpa using hF_pos
      · simpa using hF_pos
      · simpa using hF_pos
      · simpa using hF_pos
    · by_cases hc3 : c.ports.length = 3
      · obtain ⟨_, _, _, _, h11lt⟩ := h3info ⟨k, hk⟩ hc3
        dsimp only at h11lt
        have hrow : lcRefineChordRow M' c (decide (k = cs.length)) base =
            [3, M'.labN (base + 2) - 1, M'.labN (base + 6) - 1, M'.labN (base + 10) - 1,
              base + 2, base + 3, base + 6, base + 7, base + 10, base + 11] := by
          unfold lcRefineChordRow; simp [hne, hc3]
        rw [hrow]
        interval_cases s <;> (dsimp only [List.getD]; simp; wr_omega)
      · have hrow : lcRefineChordRow M' c (decide (k = cs.length)) base =
            [0, 0, 0, 0, c.face, c.face, c.face, c.face, c.face, c.face] := by
          unfold lcRefineChordRow; simp [hne, hc2, hc3]
        rw [hrow]
        have hcf_lt : c.face < M'.F := Nat.lt_of_lt_of_le hf0 hF_le
        interval_cases s <;> simpa using hcf_lt
  · intro k a ha b hb hab
    refine lcRefineChordTabDet_lookup M0.F M' cs cs.length k.2 (ne_of_lt k.2) ?_ ?_
    · intro _; rw [List.getD_eq_getElem _ _ k.2]; exact ⟨ha, hb, hab⟩
    · intro hc3
      rw [List.getD_eq_getElem _ _ k.2] at hc3
      obtain ⟨huv, hvw, hwu, hall, _⟩ := h3info k hc3
      exact ⟨huv, hvw, hwu, hall a ha, hall b hb, hab⟩

theorem lcRun_tracePathDet_chord_congr {G : Graph} {M : NodeMap} {cs : List Cell}
    (hcells_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_edisj : ∀ i j : Fin cs.length, i ≠ j → ∀ e, e ∈ cs[i].edges → e ∉ cs[j].edges)
    (hcells_np : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (hcells_sh : ∀ i j : Fin cs.length, i ≠ j →
      ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    {Q : Path} (hQ : Q.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hQ_edges : ∀ e ∈ Q.edges, ∃ c ∈ cs, e ∈ c.edges)
    {ch1 ch2 : ℕ → ℕ → ℕ → ℕ}
    (hch : ∀ k : Fin cs.length, ∀ a ∈ cs[k].ports, ∀ b ∈ cs[k].ports, a ≠ b →
      ch1 k.1 a b = ch2 k.1 a b) :
    tracePathDet Q (fun v => decide ((lcNodeMaskDet M G.n).getD v 0 ≠ 0))
      (fun e => (lcEdgeCellTabDet cs G.m).getD e 0) ch1 =
    tracePathDet Q (lcIsNodeFn M G.n) (lcEdgeCellFn cs G.m) ch2 := by
  have his : ∀ v < G.n, decide ((lcNodeMaskDet M G.n).getD v 0 ≠ 0) = lcIsNodeFn M G.n v := by
    intro v _
    exact congrFun (lcRun_isNode_eq M G.n) v
  have hQ_is : ∀ i < Q.verts.length,
      decide ((lcNodeMaskDet M G.n).getD (Q.verts.getD i 0) 0 ≠ 0) =
        lcIsNodeFn M G.n (Q.verts.getD i 0) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact his _ (hQ.2.2.2.1 _ (List.getElem_mem hi))
  have hnodeIdxs :
      ((List.range Q.verts.length).filter fun i =>
        decide ((lcNodeMaskDet M G.n).getD (Q.verts.getD i 0) 0 ≠ 0)) =
      ((List.range Q.verts.length).filter fun i => lcIsNodeFn M G.n (Q.verts.getD i 0)) :=
    List.filter_congr fun i hi => hQ_is i (List.mem_range.mp hi)
  unfold tracePathDet
  rw [hnodeIdxs, ← lcEdgeCellFn_eq_tabDet]
  refine Prod.ext ?_ rfl
  wr_set nodeIdxs := (List.range Q.verts.length).filter fun i => lcIsNodeFn M G.n (Q.verts.getD i 0)
  apply List.map_congr_left
  intro k hk
  have hk_lt : k < nodeIdxs.length - 1 := List.mem_range.mp hk
  have hpw : nodeIdxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hmem_idx : ∀ idx, idx ∈ nodeIdxs ↔ ∃ h : idx < Q.verts.length, M.IsNode Q.verts[idx] := by
    intro idx
    simp only [nodeIdxs, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hlt, hn⟩
      rw [List.getD_eq_getElem _ _ hlt] at hn
      exact ⟨hlt, (lcIsNodeFn_spec M G.n (hQ.2.2.2.1 _ (List.getElem_mem hlt))).mp hn⟩
    · rintro ⟨hlt, hn⟩
      refine ⟨hlt, ?_⟩
      rw [List.getD_eq_getElem _ _ hlt]
      exact (lcIsNodeFn_spec M G.n (hQ.2.2.2.1 _ (List.getElem_mem hlt))).mpr hn
  have hka : nodeIdxs.getD k 0 = nodeIdxs[k]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  have hkb : nodeIdxs.getD (k + 1) 0 = nodeIdxs[k + 1]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  rw [hka, hkb]
  wr_set a := nodeIdxs[k]'(by wr_omega)
  wr_set b := nodeIdxs[k + 1]'(by wr_omega)
  have hab : a < b := List.pairwise_iff_getElem.mp hpw k (k + 1) (by wr_omega) (by wr_omega) (by wr_omega)
  have ⟨ha_lt, ha_node⟩ := (hmem_idx a).mp (List.getElem_mem (by wr_omega))
  have ⟨hb_lt, hb_node⟩ := (hmem_idx b).mp (List.getElem_mem (by wr_omega))
  have hea_lt : a < Q.edges.length := by have := hQ.2.2.1; wr_omega
  have hcov : ∀ e ∈ Q.edges, ∃ i : Fin cs.length, e ∈ cs[i].edges ∧
      ∀ j : Fin cs.length, e ∈ cs[j].edges → j = i := by
    intro e he
    obtain ⟨c, hc, hce⟩ := hQ_edges e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨⟨i, hi⟩, hce, fun j hj => by
      by_contra hne; exact hcells_edisj j ⟨i, hi⟩ hne e hj hce⟩
  obtain ⟨ci, hci_mem, hci_uniq⟩ := hcov (Q.edges[a]'hea_lt) (List.getElem_mem hea_lt)
  obtain ⟨hea_m, _, _⟩ := hcells_edges cs[ci] (List.getElem_mem ci.2) _ hci_mem
  have hec_eq : lcEdgeCellFn cs G.m (Q.edges.getD a 0) = ci.1 := by
    rw [List.getD_eq_getElem _ _ hea_lt]
    exact lcEdgeCellFn_eq cs G.m hea_m hci_mem hci_uniq
  -- Every edge from `a` to `b - 1` lies in cell `ci`.
  have hall_ci : ∀ t (ht : t < Q.edges.length), a ≤ t → t < b → Q.edges[t]'ht ∈ cs[ci].edges := by
    intro t ht hta htb
    induction t with
    | zero =>
      have ha0 : a = 0 := by wr_omega
      simpa [ha0] using hci_mem
    | succ t ih =>
      by_cases hta' : a = t + 1
      · simpa [hta'] using hci_mem
      · have hprev := ih (by wr_omega) (by wr_omega) (by wr_omega)
        obtain ⟨cj, hcj_mem, _⟩ := hcov (Q.edges[t + 1]'ht) (List.getElem_mem ht)
        by_cases hij : cj = ci
        · rwa [hij] at hcj_mem
        · exfalso
          obtain ⟨_, _, hJ1⟩ := hQ.2.2.2.2 ⟨t, by wr_omega⟩
          obtain ⟨_, _, hJ2⟩ := hQ.2.2.2.2 ⟨t + 1, ht⟩
          obtain ⟨he1, hu1, hv1⟩ := hcells_edges cs[ci] (List.getElem_mem ci.2) _ hprev
          obtain ⟨he2, hu2, hv2⟩ := hcells_edges cs[cj] (List.getElem_mem cj.2) _ hcj_mem
          rw [List.getD_eq_getElem _ _ (by wr_omega : t < Q.verts.length),
              List.getD_eq_getElem _ _ (by wr_omega : t + 1 < Q.verts.length)] at hJ1
          rw [List.getD_eq_getElem _ _ (by wr_omega : t + 1 < Q.verts.length),
              List.getD_eq_getElem _ _ (by wr_omega : t + 1 + 1 < Q.verts.length)] at hJ2
          have hv_ci : Q.verts[t + 1]'(by wr_omega) ∈ cs[ci].verts := by
            rcases hJ1 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rw [← h2]; rw [← h1]] <;> assumption
          have hv_cj : Q.verts[t + 1]'(by wr_omega) ∈ cs[cj].verts := by
            rcases hJ2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> assumption
          have hnd_v : M.IsNode (Q.verts[t + 1]'(by wr_omega)) :=
            hcells_sh ci cj (Ne.symm hij) _ hv_ci hv_cj
          have hmem : t + 1 ∈ nodeIdxs := (hmem_idx (t + 1)).mpr ⟨by wr_omega, hnd_v⟩
          obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hmem
          have hlt1 : k < r := by
            by_contra hge
            have hle : r ≤ k := Nat.le_of_not_lt hge
            rcases eq_or_lt_of_le hle with rfl | hlt
            · wr_omega
            · have := List.pairwise_iff_getElem.mp hpw r k hr (by wr_omega) hlt; wr_omega
          have hlt2 : r < k + 1 := by
            by_contra hge
            have hle : k + 1 ≤ r := Nat.le_of_not_lt hge
            rcases eq_or_lt_of_le hle with rfl | hlt
            · wr_omega
            · have := List.pairwise_iff_getElem.mp hpw (k + 1) r (by wr_omega) hr hlt; wr_omega
          wr_omega
  have ha_vert : Q.verts[a]'ha_lt ∈ cs[ci].verts := by
    obtain ⟨_, _, hJa⟩ := hQ.2.2.2.2 ⟨a, hea_lt⟩
    obtain ⟨_, hu, hv⟩ := hcells_edges cs[ci] (List.getElem_mem ci.2) _ hci_mem
    rw [List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ (by wr_omega : a + 1 < Q.verts.length)] at hJa
    rcases hJa with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> assumption
  have hb_vert : Q.verts[b]'hb_lt ∈ cs[ci].verts := by
    have hbm_lt : b - 1 < Q.edges.length := by have := hQ.2.2.1; wr_omega
    have hbm_mem := hall_ci (b - 1) hbm_lt (by wr_omega) (by wr_omega)
    obtain ⟨_, _, hJb⟩ := hQ.2.2.2.2 ⟨b - 1, hbm_lt⟩
    obtain ⟨_, hu, hv⟩ := hcells_edges cs[ci] (List.getElem_mem ci.2) _ hbm_mem
    have hsub : b - 1 + 1 = b := by wr_omega
    rw [List.getD_eq_getElem _ _ (by wr_omega : b - 1 < Q.verts.length),
        show Q.verts.getD (b - 1 + 1) 0 = Q.verts[b]'hb_lt by rw [hsub, List.getD_eq_getElem _ _ hb_lt]] at hJb
    rcases hJb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rw [← h2]; rw [← h1]] <;> assumption
  have ha_port : Q.verts[a]'ha_lt ∈ cs[ci].ports :=
    hcells_np cs[ci] (List.getElem_mem ci.2) _ ha_vert ha_node
  have hb_port : Q.verts[b]'hb_lt ∈ cs[ci].ports :=
    hcells_np cs[ci] (List.getElem_mem ci.2) _ hb_vert hb_node
  have hab_ne : Q.verts[a]'ha_lt ≠ Q.verts[b]'hb_lt := fun heq => by
    have := (List.Nodup.getElem_inj_iff hQ.2.1).mp heq; wr_omega
  dsimp only
  rw [hec_eq, List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt]
  exact hch ci _ ha_port _ hb_port hab_ne

theorem lcRun_traceCycleDet_chord_congr {G : Graph} {n : ℕ} (B : BandSphere G n)
    (i : Fin (3 * n + 2)) {ch1 ch2 : ℕ → ℕ → ℕ → ℕ}
    (hch1 : ∀ k : Fin B.cells.length, ∀ a ∈ B.cells[k].ports, ∀ b ∈ B.cells[k].ports,
      a ≠ b → ch1 k.1 a b = ((B.refs k).chord a b).1)
    (hch2 : ∀ k : Fin B.cells.length, ∀ a ∈ B.cells[k].ports, ∀ b ∈ B.cells[k].ports,
      a ≠ b → ch2 k.1 a b = ((B.refs k).chord a b).1) :
    traceCycleDet (B.D i) (fun v => decide ((lcNodeMaskDet B.M G.n).getD v 0 ≠ 0))
      (fun e => (lcEdgeCellTabDet B.cells G.m).getD e 0) ch1 =
    traceCycleDet (B.D i) (lcIsNodeFn B.M G.n) (lcEdgeCellFn B.cells G.m) ch2 := by
  have hD := B.D_cyc i
  have hedge : ∀ (k : Fin B.cells.length), ∀ e ∈ B.cells[k].edges,
      lcEdgeCellFn B.cells G.m e = k.1 := fun k e he => by
    obtain ⟨he_m, _, _⟩ := B.cell_edges B.cells[k] (List.getElem_mem k.2) e he
    exact lcEdgeCellFn_eq B.cells G.m he_m he fun j hj => by
      by_contra hne; exact B.cell_edisj j k hne e hj he
  have his : ∀ v < G.n, decide ((lcNodeMaskDet B.M G.n).getD v 0 ≠ 0) = lcIsNodeFn B.M G.n v :=
    fun v _ => congrFun (lcRun_isNode_eq B.M G.n) v
  have hidxs : traceCycleNodeIdxs (B.D i) (fun v => decide ((lcNodeMaskDet B.M G.n).getD v 0 ≠ 0)) =
      traceCycleNodeIdxs (B.D i) (lcIsNodeFn B.M G.n) := by
    unfold traceCycleNodeIdxs
    apply List.filter_congr
    intro t ht
    have ht_lt : t < (B.D i).verts.length := List.mem_range.mp ht
    rw [List.getD_eq_getElem _ _ ht_lt]
    exact his _ (hD.2.2.2.2.1 _ (List.getElem_mem ht_lt))
  have his_spec : ∀ v < G.n, lcIsNodeFn B.M G.n v = true ↔ B.M.IsNode v :=
    fun v hv => lcIsNodeFn_spec B.M G.n hv
  unfold traceCycleDet
  rw [hidxs, ← lcEdgeCellFn_eq_tabDet]
  wr_set D := B.D i
  wr_set idxs := traceCycleNodeIdxs D (lcIsNodeFn B.M G.n)
  wr_set K := idxs.length
  have hmem_idx : ∀ x, x ∈ idxs ↔ ∃ h : x < D.verts.length, B.M.IsNode D.verts[x] := by
    intro x
    simp only [idxs, traceCycleNodeIdxs, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hlt, hn⟩
      rw [List.getD_eq_getElem _ _ hlt] at hn
      exact ⟨hlt, (his_spec _ (hD.2.2.2.2.1 _ (List.getElem_mem hlt))).mp hn⟩
    · rintro ⟨hlt, hn⟩
      refine ⟨hlt, ?_⟩
      rw [List.getD_eq_getElem _ _ hlt]
      exact (his_spec _ (hD.2.2.2.2.1 _ (List.getElem_mem hlt))).mpr hn
  have hpw : idxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hK_ge2 : 2 ≤ K := by
    have h4 := B.Γ_len i
    have hΓ := B.Γ_cyc i
    have h0 : 0 < (B.Γ i).length := by wr_omega
    have h1 : 1 < (B.Γ i).length := by wr_omega
    wr_set c0 := (B.Γ i)[0]'h0
    wr_set c1 := (B.Γ i)[1]'h1
    obtain ⟨⟨v0, hv0D, hv0lab⟩, _⟩ := B.Γ_lab i c0 (List.getElem_mem h0)
    obtain ⟨⟨v1, hv1D, hv1lab⟩, _⟩ := B.Γ_lab i c1 (List.getElem_mem h1)
    have hne_v : v0 ≠ v1 := by
      intro heq; subst heq
      exact hΓ.2.1 ⟨0, h0⟩ ⟨1, h1⟩ (by simp) (B.valid.2.2 c0 c1 v0 hv0lab hv1lab)
    obtain ⟨i0, hi0, rfl⟩ := List.mem_iff_getElem.mp hv0D
    obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hv1D
    have hmem0 : i0 ∈ idxs := (hmem_idx i0).mpr ⟨hi0, ⟨c0, hv0lab⟩⟩
    have hmem1 : i1 ∈ idxs := (hmem_idx i1).mpr ⟨hi1, ⟨c1, hv1lab⟩⟩
    have hne_i : i0 ≠ i1 := fun h => hne_v (by subst h; rfl)
    obtain ⟨p0, hp0, he0⟩ := List.mem_iff_getElem.mp hmem0
    obtain ⟨p1, hp1, he1⟩ := List.mem_iff_getElem.mp hmem1
    have hne_p : p0 ≠ p1 := fun h => hne_i (by subst h; rw [← he0, ← he1])
    wr_omega
  apply List.map_congr_left
  intro t ht
  have ht_lt : t < K := List.mem_range.mp ht
  have hnt_lt : (t + 1) % K < K := Nat.mod_lt _ (by wr_omega)
  have hia : idxs.getD t 0 = idxs[t]'ht_lt := List.getD_eq_getElem _ _ ht_lt
  have hjb : idxs.getD ((t + 1) % K) 0 = idxs[(t + 1) % K]'hnt_lt :=
    List.getD_eq_getElem _ _ hnt_lt
  rw [hia, hjb]
  wr_set a := idxs[t]'ht_lt
  wr_set b := idxs[(t + 1) % K]'hnt_lt
  have ⟨ha_lt, ha_node⟩ := (hmem_idx a).mp (List.getElem_mem ht_lt)
  have ⟨hb_lt, hb_node⟩ := (hmem_idx b).mp (List.getElem_mem hnt_lt)
  have hDL : D.edges.length = D.verts.length := hD.2.1
  have hea_lt : a < D.edges.length := hDL ▸ ha_lt
  obtain ⟨ci, hci_mem⟩ := B.D_cov i (D.edges[a]'hea_lt) (List.getElem_mem hea_lt)
  have hec_eq : lcEdgeCellFn B.cells G.m (D.edges.getD a 0) = ci.1 := by
    rw [List.getD_eq_getElem _ _ hea_lt]
    exact hedge ci _ hci_mem
  have ha_ne_b : a ≠ b := by
    intro h
    have h1 := (List.Nodup.getElem_inj_iff (List.nodup_range.filter _)).mp h
    have : t ≠ (t + 1) % K := by
      by_cases hlast : t + 1 < K
      · rw [Nat.mod_eq_of_lt hlast]; wr_omega
      · have : t + 1 = K := by wr_omega
        rw [this, Nat.mod_self]; wr_omega
    exact this h1
  -- Walk cyclic steps `a, (a+1)%L, ...` until `b`: none of the intermediate vertices is a node.
  wr_set L := D.verts.length
  have hL_pos : 0 < L := hD.1
  let dist : ℕ := if a < b then b - a else L - a + b
  have hdist_pos : 0 < dist := by dsimp only [dist]; split_ifs <;> wr_omega
  have hdist_lt : dist < L := by dsimp only [dist]; split_ifs <;> wr_omega
  have hmid_not_node : ∀ d, 0 < d → d < dist → ¬ B.M.IsNode (D.verts[(a + d) % L]'(Nat.mod_lt _ hL_pos)) := by
    intro d hd0 hdd hnd
    have hmem : (a + d) % L ∈ idxs := (hmem_idx _).mpr ⟨Nat.mod_lt _ hL_pos, hnd⟩
    obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hmem
    by_cases hlast : t + 1 < K
    · have hb_eq : b = idxs[t + 1]'hlast := by simp [b, Nat.mod_eq_of_lt hlast]
      have hab_lt : a < b := by
        rw [hb_eq]; exact List.pairwise_iff_getElem.mp hpw t (t + 1) ht_lt hlast (by wr_omega)
      have hdist_eq : dist = b - a := ite_eq_left hab_lt
      have hmod : (a + d) % L = a + d := Nat.mod_eq_of_lt (by wr_omega)
      rw [hmod] at hr_eq
      have hlt1 : t < r := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
        · wr_omega
        · have := List.pairwise_iff_getElem.mp hpw r t hr ht_lt hlt; wr_omega
      have hlt2 : r < t + 1 := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
        · wr_omega
        · have := List.pairwise_iff_getElem.mp hpw (t + 1) r hlast hr hlt; wr_omega
      wr_omega
    · have htK : t + 1 = K := by wr_omega
      have hb_eq : b = idxs[0]'(by wr_omega) := by simp [b, htK]
      have hba_lt : b < a := by
        rw [hb_eq]; exact List.pairwise_iff_getElem.mp hpw 0 t (by wr_omega) ht_lt (by wr_omega)
      have hdist_eq : dist = L - a + b := ite_eq_right (by wr_omega)
      by_cases hwrap : a + d < L
      · rw [Nat.mod_eq_of_lt hwrap] at hr_eq
        have hlt1 : t < r := by
          by_contra hge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
          · wr_omega
          · have := List.pairwise_iff_getElem.mp hpw r t hr ht_lt hlt; wr_omega
        wr_omega
      · have hmod : (a + d) % L = a + d - L := by
          calc (a + d) % L = (L + (a + d - L)) % L := by congr 1; wr_omega
          _ = (a + d - L) % L := Nat.add_mod_left _ _
          _ = a + d - L := Nat.mod_eq_of_lt (by wr_omega)
        rw [hmod] at hr_eq
        have hlt0 : r < 0 := by
          by_contra hge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with h0 | hgt
          · subst h0; rw [hb_eq] at hdist_eq; wr_omega
          · have h0r := List.pairwise_iff_getElem.mp hpw 0 r (by wr_omega) hr hgt
            rw [← hb_eq] at h0r; wr_omega
        wr_omega
  have hall_ci : ∀ d < dist, D.edges[(a + d) % L]'(by rw [hDL]; exact Nat.mod_lt _ hL_pos) ∈ B.cells[ci].edges := by
    intro d hd
    induction d with
    | zero => simpa [Nat.mod_eq_of_lt ha_lt] using hci_mem
    | succ d ih =>
      have hprev := ih (by wr_omega)
      wr_set pos := (a + d) % L
      wr_set pos1 := (a + (d + 1)) % L
      have hpos1_eq : pos1 = (pos + 1) % L := by
        simp only [pos, pos1, ← Nat.add_assoc, Nat.mod_add_mod]
      obtain ⟨cj, hcj_mem⟩ := B.D_cov i (D.edges[pos1]'(hDL ▸ Nat.mod_lt _ hL_pos))
        (List.getElem_mem _)
      by_cases hij : cj = ci
      · rwa [hij] at hcj_mem
      · exfalso
        obtain ⟨_, hJ1⟩ := hD.2.2.2.2.2 ⟨pos, hDL ▸ Nat.mod_lt _ hL_pos⟩
        obtain ⟨_, hJ2⟩ := hD.2.2.2.2.2 ⟨pos1, hDL ▸ Nat.mod_lt _ hL_pos⟩
        obtain ⟨_, hu1, hv1⟩ := B.cell_edges B.cells[ci] (List.getElem_mem ci.2) _ hprev
        obtain ⟨_, hu2, hv2⟩ := B.cell_edges B.cells[cj] (List.getElem_mem cj.2) _ hcj_mem
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hL_pos),
            show D.verts.getD ((pos + 1) % L) 0 = D.verts[pos1]'(Nat.mod_lt _ hL_pos) by
              rw [← hpos1_eq, List.getD_eq_getElem _ _ (Nat.mod_lt _ hL_pos)]] at hJ1
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hL_pos),
            List.getD_eq_getElem _ _ (Nat.mod_lt _ hL_pos)] at hJ2
        have hv_ci : D.verts[pos1]'(Nat.mod_lt _ hL_pos) ∈ B.cells[ci].verts := by
          rcases hJ1 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rw [← h2]; rw [← h1]] <;> assumption
        have hv_cj : D.verts[pos1]'(Nat.mod_lt _ hL_pos) ∈ B.cells[cj].verts := by
          rcases hJ2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> assumption
        exact hmid_not_node (d + 1) (by wr_omega) hd (B.cell_sh ci cj (Ne.symm hij) _ hv_ci hv_cj)
  have ha_vert : D.verts[a]'ha_lt ∈ B.cells[ci].verts := by
    obtain ⟨_, hJa⟩ := hD.2.2.2.2.2 ⟨a, hea_lt⟩
    obtain ⟨_, hu, hv⟩ := B.cell_edges B.cells[ci] (List.getElem_mem ci.2) _ hci_mem
    rw [List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ (Nat.mod_lt _ hL_pos)] at hJa
    rcases hJa with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [← h1]; rw [← h2]] <;> assumption
  have hb_vert : D.verts[b]'hb_lt ∈ B.cells[ci].verts := by
    have hlast_mem := hall_ci (dist - 1) (by wr_omega)
    wr_set pos := (a + (dist - 1)) % L
    have hnext : (pos + 1) % L = b := by
      have h1 : (pos + 1) % L = (a + dist) % L := by
        simp only [pos, Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hdist_pos]
      rw [h1]
      dsimp only [dist]
      split_ifs with hlt
      · rw [Nat.add_sub_cancel' (le_of_lt hlt), Nat.mod_eq_of_lt hb_lt]
      · have : a + (L - a + b) = L + b := by wr_omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hb_lt]
    obtain ⟨_, hJb⟩ := hD.2.2.2.2.2 ⟨pos, hDL ▸ Nat.mod_lt _ hL_pos⟩
    obtain ⟨_, hu, hv⟩ := B.cell_edges B.cells[ci] (List.getElem_mem ci.2) _ hlast_mem
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hL_pos),
        show D.verts.getD ((pos + 1) % L) 0 = D.verts[b]'hb_lt by
          rw [hnext, List.getD_eq_getElem _ _ hb_lt]] at hJb
    rcases hJb with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rw [← h2]; rw [← h1]] <;> assumption
  have ha_port := B.cell_np B.cells[ci] (List.getElem_mem ci.2) _ ha_vert ha_node
  have hb_port := B.cell_np B.cells[ci] (List.getElem_mem ci.2) _ hb_vert hb_node
  have hab_ne : D.verts[a]'ha_lt ≠ D.verts[b]'hb_lt := fun heq =>
    ha_ne_b ((List.Nodup.getElem_inj_iff hD.2.2.1).mp heq)
  dsimp only
  rw [hec_eq, List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt]
  exact (hch1 ci _ ha_port _ hb_port hab_ne).trans (hch2 ci _ ha_port _ hb_port hab_ne).symm

/-! ## 2. Stage (d) 4-Step Paste Witness (`lcRunSpherePasteWitness_of`) -/

theorem lcRun_pieceRecPref_chTab_lookup
    (cells : List Cell) (fAs fBs side mp srcCh : List ℕ) (ch : ℕ → ℕ → ℕ → ℕ)
    (hsrc_lookup : ∀ k < cells.length, ∀ a ∈ (cells.getD k emptyCell).ports,
      ∀ b ∈ (cells.getD k emptyCell).ports, a ≠ b →
      chordLookup10 srcCh k a b = ch k a b) :
    let R := lcPieceRecPref [] cells fAs fBs side mp srcCh cells.length
    let K := lhKeepFrom cells fAs fBs side (mp.getD · 0) ch
    let tb := (R.map (·.2.2.2)).flatten
    R.length = K.length ∧
    tb.length = 10 * R.length ∧
    (∀ j < R.length, ∀ a ∈ (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports,
      ∀ b ∈ (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).1.ports, a ≠ b →
      chordLookup10 tb j a b = (K.getD j (emptyCell, 0, 0, fun _ _ => 0)).2.2.2 a b) := by
  intro R K tb
  have h1 := lcPieceRecPref_eq_lhKeepFrom cells fAs fBs side mp srcCh ch
  have hRL : R.length = K.length := by
    have := congrArg List.length h1.1
    simpa only [R, K, List.length_map] using this
  have hR_ch10 : ∀ r ∈ R, r.2.2.2.length = 10 := by
    intro r hr
    simp only [R, lcPieceRecPref, List.nil_append, List.mem_filterMap] at hr
    obtain ⟨k, _, hk⟩ := hr
    unfold lcPieceCellRec at hk
    split_ifs at hk
    cases hk
    exact lcMapChordRowDet_length srcCh mp k
  have htb_len : tb.length = 10 * R.length :=
    lcPieceRecPref_chords_len [] (by simp) cells fAs fBs side mp srcCh cells.length
  refine ⟨hRL, htb_len, ?_⟩
  let pred : ℕ → Bool := fun k => decide (side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1)
  let L_kept := (List.range cells.length).filter pred
  have hR_eq : R = L_kept.map fun k =>
      (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
        lcMapChordRowDet srcCh mp k) := by
    have key : ∀ l : List ℕ,
        l.filterMap (lcPieceCellRec cells fAs fBs side mp srcCh) =
        (l.filter pred).map fun k =>
          (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
            lcMapChordRowDet srcCh mp k) := by
      intro l; induction l with
      | nil => rfl
      | cons k ks ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases h : side.getD (fAs.getD k 0) 0 = 1 ∧ side.getD (fBs.getD k 0) 0 = 1
        · have hs : lcPieceCellRec cells fAs fBs side mp srcCh k =
              some (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
                lcMapChordRowDet srcCh mp k) := by
            unfold lcPieceCellRec; exact ite_eq_left h
          have hp : pred k = true := decide_eq_true h
          rw [hs, hp]; simp only [ih]; rfl
        · have hn : lcPieceCellRec cells fAs fBs side mp srcCh k = none := by
            unfold lcPieceCellRec; exact ite_eq_right h
          have hp : pred k = false := decide_eq_false h
          rw [hn, hp]; simp only [Bool.false_eq_true, ↓reduceIte, ih]
    simpa [R, lcPieceRecPref, L_kept] using key (List.range cells.length)
  have hK_eq : K = L_kept.map fun k =>
      (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
        fun a b => mp.getD (ch k a b) 0) := rfl
  intro j hj a ha b hb hab
  have hjL : j < L_kept.length := by simpa [hR_eq] using hj
  wr_set k := L_kept[j]'hjL
  have hk_lt : k < cells.length := List.mem_range.mp (List.mem_of_mem_filter (List.getElem_mem hjL))
  have hKj : K.getD j (emptyCell, 0, 0, fun _ _ => 0) =
      (cells.getD k emptyCell, mp.getD (fAs.getD k 0) 0, mp.getD (fBs.getD k 0) 0,
        fun a b => mp.getD (ch k a b) 0) := by
    rw [List.getD_eq_getElem _ _ (by rw [hK_eq, List.length_map]; exact hjL)]
    simp [hK_eq, k]
  rw [hKj] at ha hb ⊢
  have htb_slot : ∀ s < 10, tb.getD (10 * j + s) 0 = (lcMapChordRowDet srcCh mp k).getD s 0 := by
    intro s hs
    have htb_flat : tb = (R.map (·.2.2.2)).flatten := rfl
    have hRj : (R.map (·.2.2.2))[j]'(by simp; exact hj) = lcMapChordRowDet srcCh mp k := by
      simp [hR_eq, k]
    have hget : ∀ (ls : List (List ℕ)), (∀ x ∈ ls, x.length = 10) → ∀ (idx : ℕ) (hidx : idx < ls.length),
        ls.flatten.getD (10 * idx + s) 0 = ls[idx].getD s 0 := by
      intro ls h10 idx hidx
      induction ls generalizing idx with
      | nil => simp at hidx
      | cons x xs ih =>
        have hx10 : x.length = 10 := h10 x (List.mem_cons_self ..)
        cases idx with
        | zero =>
          simp only [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by wr_omega),
            ← List.getD_eq_getElem _ _ (by wr_omega)]
        | succ idx' =>
          have hidx' : idx' < xs.length := by simpa using hidx
          simp only [List.flatten_cons, List.getElem_cons_succ, List.getD_eq_getElem?_getD]
          rw [show 10 * (idx' + 1) + s = x.length + (10 * idx' + s) by wr_omega,
            List.getElem?_append_right (by wr_omega), Nat.add_sub_cancel_left]
          simpa [List.getD_eq_getElem?_getD] using ih (fun y hy => h10 y (List.mem_cons_of_mem x hy)) idx' hidx'
    have := hget (R.map (·.2.2.2)) (by intro x hx; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact hR_ch10 r hr) j (by simp; exact hj)
    rw [hRj] at this
    exact this
  have hrow := lcMapChordRowDet_lookup tb srcCh mp j k a b htb_slot
  rw [hrow, hsrc_lookup k hk_lt a ha b hb hab]


end

end MinorDecomp

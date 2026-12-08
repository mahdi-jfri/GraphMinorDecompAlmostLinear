module

public import MinorDecomp.Nest.MixedCycleGlue
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Mixed-Band Cycle Tracing (`AA^R`, Lemma 10.7)

Traces the cycle `P_out ∪ P_rect` of the original graph directly inside a two-part cell family
`cs₁ ++ cs₂` on an opaque host map `M_ref` with disjoint side embeddings `inF1`, `inR2`, when
`P_out` may use edges from both `E_O` (`cs₁`) and `E_R` (`cs₂`) provided `P_out` has an anchor edge
in `E_O` whose preceding `Ω_set`-nodes lie in `inX` and succeeding `Ω_set`-nodes lie in `inY`.
Produces the simple traced flag cycle `Γ`, side classifier `side`, switch-vertex parity in `inX`,
and cell chord coverage (`MixedTraceOut`) ready for `PlanarCycleColor.planarBand_multiPieceColor`.
-/

namespace MinorDecomp

section PureHelpers

/-- Locates the chord `Φ_A[s₂]` bracketing the anchor edge `P_out.edges[t_O] ∈ E_O`, showing it lies
in a left-side cell `i_anc < cs₁.length` and hence images under `inF1` and avoids right-side chords. -/
private theorem locateAnchorChord
    {G : Graph} {M₁ M_ref : NodeMap} {x₁ : Fin M₁.F}
    (inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin M_ref.F)
    {E_O E_R : Set ℕ} (hOE_disj : ∀ e, e ∈ E_O → e ∉ E_R)
    {cs₁ cs₂ : List Cell} (hcs2_E : ∀ c ∈ cs₂, ∀ e ∈ c.edges, e ∈ E_R)
    (refs₁ : ∀ i : Fin cs₁.length, CellRefinement M₁ cs₁[i])
    (surfRefs : ∀ k : Fin (cs₁ ++ cs₂).length, CellRefinement M_ref (cs₁ ++ cs₂)[k])
    (hsurf_L : ∀ (k : Fin (cs₁ ++ cs₂).length) (hk1 : k.1 < cs₁.length)
      (a : ℕ) (_ha : a ∈ (cs₁[k.1]'hk1).ports) (b : ℕ) (_hb : b ∈ (cs₁[k.1]'hk1).ports) (_hab : a ≠ b),
      ∃ h_off : ¬ M₁.SameFace x₁ ((refs₁ ⟨k.1, hk1⟩).chord a b),
        (surfRefs k).chord a b = inF1 ((refs₁ ⟨k.1, hk1⟩).chord a b) h_off)
    (hce_sm : ∀ c ∈ cs₁ ++ cs₂, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hcells_cov : ∀ e, (e ∈ E_O ∨ e ∈ E_R) →
      ∃ i : Fin (cs₁ ++ cs₂).length, e ∈ (cs₁ ++ cs₂)[i].edges ∧
        ∀ i' : Fin (cs₁ ++ cs₂).length, e ∈ (cs₁ ++ cs₂)[i'].edges → i' = i)
    (hcov_sm : ∀ e, (∃ c ∈ cs₁ ++ cs₂, e ∈ c.edges) →
      ∃ i : Fin (cs₁ ++ cs₂).length, e ∈ (cs₁ ++ cs₂)[i].edges ∧
        ∀ i' : Fin (cs₁ ++ cs₂).length, e ∈ (cs₁ ++ cs₂)[i'].edges → i' = i)
    (hcells_shared : ∀ i j : Fin (cs₁ ++ cs₂).length, i ≠ j →
      ∀ v ∈ (cs₁ ++ cs₂)[i].verts, v ∈ (cs₁ ++ cs₂)[j].verts → M_ref.IsNode v)
    (hchords_disj : ∀ i j : Fin (cs₁ ++ cs₂).length, i ≠ j →
      ∀ a ∈ (cs₁ ++ cs₂)[i].ports, ∀ b ∈ (cs₁ ++ cs₂)[i].ports, a ≠ b →
      ∀ a' ∈ (cs₁ ++ cs₂)[j].ports, ∀ b' ∈ (cs₁ ++ cs₂)[j].ports, a' ≠ b' →
        ¬ M_ref.SameEdge ((surfRefs i).chord a b) ((surfRefs j).chord a' b'))
    {P_out : Path} {uX uY : ℕ}
    (hPout : P_out.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hPout_len : 2 ≤ P_out.verts.length)
    (hPout_E : ∀ e ∈ P_out.edges, e ∈ E_O ∨ e ∈ E_R)
    (hPout_f : P_out.first = uX) (hPout_l : P_out.last = uY)
    (t_O : Fin P_out.edges.length) (htO_E : P_out.edges[t_O] ∈ E_O)
    {Φ_A : List (Fin M_ref.F)} {nds_A : List ℕ}
    (hA_pos : 0 < Φ_A.length) (hndsA_len : nds_A.length = Φ_A.length + 1)
    (hndsA_nd : nds_A.Nodup)
    (hndsA_0 : nds_A[0]'(hndsA_len ▸ Nat.zero_lt_succ _) = uX)
    (hndsA_l : nds_A[Φ_A.length]'(hndsA_len ▸ Nat.lt_succ_self _) = uY)
    (hndsA_iff : ∀ v, v ∈ nds_A ↔ v ∈ P_out.verts ∧ M_ref.IsNode v)
    (hndsA_sub : nds_A.Sublist P_out.verts)
    (hA_lab : ∀ k : Fin Φ_A.length, M_ref.lab Φ_A[k] = some (nds_A[k.1]'(hndsA_len ▸ Nat.lt_succ_of_lt k.2)))
    (hsegA : ∀ (p q : ℕ) (_hp : p < q) (hq : q < P_out.verts.length)
      (hpv : p < P_out.verts.length) (hpe : p < P_out.edges.length),
      M_ref.IsNode (P_out.verts[p]'hpv) → M_ref.IsNode (P_out.verts[q]'hq) →
      (∀ t (ht : t < P_out.verts.length), p < t → t < q → ¬ M_ref.IsNode (P_out.verts[t]'ht)) →
      ∀ (k : Fin (cs₁ ++ cs₂).length), P_out.edges[p]'hpe ∈ (cs₁ ++ cs₂)[k].edges →
        P_out.verts[p]'hpv ∈ (cs₁ ++ cs₂)[k].ports ∧
        P_out.verts[q]'hq ∈ (cs₁ ++ cs₂)[k].ports ∧
        ∃ idx : Fin Φ_A.length, Φ_A[idx] = (surfRefs k).chord (P_out.verts[p]'hpv) (P_out.verts[q]'hq)) :
    ∃ (f_pos : Fin nds_A.length → Fin P_out.verts.length) (s₂ : Fin Φ_A.length),
      StrictMono f_pos ∧
      (∀ k : Fin nds_A.length, P_out.verts[(f_pos k).1]'(f_pos k).2 = nds_A[k.1]'k.2) ∧
      (f_pos ⟨s₂.1, hndsA_len ▸ Nat.lt_succ_of_lt s₂.2⟩).1 ≤ t_O.1 ∧
      t_O.1 < (f_pos ⟨s₂.1 + 1, hndsA_len ▸ Nat.succ_lt_succ s₂.2⟩).1 ∧
      (∃ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁), Φ_A[s₂] = inF1 c₁ h1o) ∧
      (Φ_A.length = 1 → ∀ (iB : Fin (cs₁ ++ cs₂).length), ¬ iB.1 < cs₁.length →
        ∀ a' ∈ (cs₁ ++ cs₂)[iB].ports, ∀ b' ∈ (cs₁ ++ cs₂)[iB].ports, a' ≠ b' →
          ¬ M_ref.SameEdge (Φ_A[0]'hA_pos) ((surfRefs iB).chord a' b')) := by
  classical
  let surfCells := cs₁ ++ cs₂
  have hPout_el : P_out.edges.length + 1 = P_out.verts.length := hPout.2.2.1
  obtain ⟨f_pos, hf_mono, hf_get⟩ := sublist_pos_map hndsA_sub
  have hf_0 : (f_pos ⟨0, hndsA_len ▸ Nat.zero_lt_succ _⟩).1 = 0 := by
    have h0 := hf_get ⟨0, hndsA_len ▸ Nat.zero_lt_succ _⟩
    have hpf : P_out.verts[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_two) hPout_len) = uX := by
      rw [← hPout_f]; unfold Path.first
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    exact (List.Nodup.getElem_inj_iff hPout.2.1).mp (h0.trans (hndsA_0.trans hpf.symm))
  have hf_last : (f_pos ⟨Φ_A.length, hndsA_len ▸ Nat.lt_succ_self _⟩).1 = P_out.verts.length - 1 := by
    have hl := hf_get ⟨Φ_A.length, hndsA_len ▸ Nat.lt_succ_self _⟩
    have hpl : P_out.verts[P_out.verts.length - 1]'(by omega) = uY := by
      rw [← hPout_l]; unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    exact (List.Nodup.getElem_inj_iff hPout.2.1).mp (hl.trans (hndsA_l.trans hpl.symm))
  have hbrack : ∃ s₂ : Fin Φ_A.length,
      (f_pos ⟨s₂.1, hndsA_len ▸ Nat.lt_succ_of_lt s₂.2⟩).1 ≤ t_O.1 ∧
      t_O.1 < (f_pos ⟨s₂.1 + 1, hndsA_len ▸ Nat.succ_lt_succ s₂.2⟩).1 := by
    have hlt_last : t_O.1 < (f_pos ⟨Φ_A.length, hndsA_len ▸ Nat.lt_succ_self _⟩).1 := by
      rw [hf_last]; have := t_O.2; omega
    have hex : ∃ m : ℕ, ∃ hm : m ≤ Φ_A.length, t_O.1 < (f_pos ⟨m, hndsA_len ▸ Nat.lt_succ_of_le hm⟩).1 :=
      ⟨Φ_A.length, le_refl _, hlt_last⟩
    let m := Nat.find hex
    obtain ⟨hm_le, hm_lt⟩ := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra hz; have h0 : m = 0 := by omega
      have hfm : (f_pos ⟨m, hndsA_len ▸ Nat.lt_succ_of_le hm_le⟩).1 = 0 := by
        have heq : (⟨m, hndsA_len ▸ Nat.lt_succ_of_le hm_le⟩ : Fin nds_A.length) =
            ⟨0, hndsA_len ▸ Nat.zero_lt_succ _⟩ := Fin.ext h0
        rw [heq]; exact hf_0
      rw [hfm] at hm_lt; exact Nat.not_lt_zero _ hm_lt
    have hm1_lt : m - 1 < Φ_A.length := by omega
    refine ⟨⟨m - 1, hm1_lt⟩, ?_, ?_⟩
    · by_contra hgt
      exact Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one) ⟨Nat.le_of_lt hm1_lt, Nat.lt_of_not_ge hgt⟩
    · have heq : (⟨m - 1 + 1, hndsA_len ▸ Nat.succ_lt_succ hm1_lt⟩ : Fin nds_A.length) =
          ⟨m, hndsA_len ▸ Nat.lt_succ_of_le hm_le⟩ := Fin.ext (Nat.sub_add_cancel hm_pos)
      rw [heq]; exact hm_lt
  obtain ⟨s₂, hs₂_lo, hs₂_hi⟩ := hbrack
  let idx_p : Fin nds_A.length := ⟨s₂.1, hndsA_len ▸ Nat.lt_succ_of_lt s₂.2⟩
  let idx_q : Fin nds_A.length := ⟨s₂.1 + 1, hndsA_len ▸ Nat.succ_lt_succ s₂.2⟩
  let p_anc := (f_pos idx_p).1
  let q_anc := (f_pos idx_q).1
  have hpq : p_anc < q_anc := Nat.lt_of_le_of_lt hs₂_lo hs₂_hi
  have hp_lt_v : p_anc < P_out.verts.length := (f_pos idx_p).2
  have hq_lt_v : q_anc < P_out.verts.length := (f_pos idx_q).2
  have hp_lt_e : p_anc < P_out.edges.length := Nat.lt_of_le_of_lt hs₂_lo t_O.2
  have hno_node_anc : ∀ t, p_anc < t → t < q_anc → ∀ ht : t < P_out.verts.length, ¬ M_ref.IsNode (P_out.verts[t]'ht) := by
    intro t ht1 ht2 ht hnt
    have hmem_nds : P_out.verts[t]'ht ∈ nds_A := (hndsA_iff _).mpr ⟨List.getElem_mem ht, hnt⟩
    obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hmem_nds
    have hfr : (f_pos ⟨r, hr⟩).1 = t :=
      (List.Nodup.getElem_inj_iff hPout.2.1).mp ((hf_get ⟨r, hr⟩).trans hreq)
    rcases lt_or_ge r (s₂.1 + 1) with hlt | hge
    · have hle : (f_pos ⟨r, hr⟩).1 ≤ p_anc := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
        · exact le_refl _
        · exact le_of_lt (hf_mono (Fin.mk_lt_mk.mpr hlt'))
      omega
    · have hge' : q_anc ≤ (f_pos ⟨r, hr⟩).1 := by
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · exact le_refl _
        · exact le_of_lt (hf_mono (Fin.mk_lt_mk.mpr hlt'))
      omega
  obtain ⟨i_anc, hi_anc_mem, _⟩ := hcells_cov _ (hPout_E _ (List.getElem_mem hp_lt_e))
  have htO_in_anc : P_out.edges[t_O] ∈ surfCells[i_anc].edges :=
    same_cell_along_nonnodes hce_sm hcov_sm hcells_shared hPout
      (fun e he => let ⟨i, hi, _⟩ := hcells_cov e (hPout_E e he); ⟨surfCells[i], List.getElem_mem i.2, hi⟩)
      hq_lt_v hno_node_anc hp_lt_e hi_anc_mem t_O.1 hs₂_lo hs₂_hi t_O.2
  have hi_anc_L : i_anc.1 < cs₁.length := by
    by_contra hge
    have h2 : i_anc.1 - cs₁.length < cs₂.length := by
      have := i_anc.2; simp only [List.length_append] at this; omega
    have hgetR : surfCells[i_anc] = cs₂[i_anc.1 - cs₁.length]'h2 := by
      simp only [Fin.getElem_fin, surfCells]; exact List.getElem_append_right (Nat.le_of_not_lt hge)
    rw [hgetR] at htO_in_anc
    exact hOE_disj _ htO_E (hcs2_E _ (List.getElem_mem h2) _ htO_in_anc)
  have hp_node : M_ref.IsNode (P_out.verts[p_anc]'hp_lt_v) :=
    ((hndsA_iff _).mp (by rw [hf_get idx_p]; exact List.getElem_mem _)).2
  have hq_node : M_ref.IsNode (P_out.verts[q_anc]'hq_lt_v) :=
    ((hndsA_iff _).mp (by rw [hf_get idx_q]; exact List.getElem_mem _)).2
  obtain ⟨hp_port, hq_port, k_anc, hk_anc⟩ :=
    hsegA p_anc q_anc hpq hq_lt_v hp_lt_v hp_lt_e hp_node hq_node
      (fun t ht ht1 ht2 => hno_node_anc t ht1 ht2 ht) i_anc hi_anc_mem
  have hne_pq : P_out.verts[p_anc]'hp_lt_v ≠ P_out.verts[q_anc]'hq_lt_v :=
    fun h => Nat.ne_of_lt hpq ((List.Nodup.getElem_inj_iff hPout.2.1).mp h)
  have hk_anc_eq : k_anc = s₂ := by
    have hlab1 := hA_lab k_anc
    rw [hk_anc, ((surfRefs i_anc).chord_lab _ hp_port _ hq_port hne_pq).1] at hlab1
    have h2 := Option.some.inj hlab1
    rw [hf_get idx_p] at h2
    exact Fin.ext ((List.Nodup.getElem_inj_iff hndsA_nd).mp h2).symm
  have hs₂_inF1 : ∃ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁), Φ_A[s₂] = inF1 c₁ h1o := by
    have hgetL : surfCells[i_anc] = cs₁[i_anc.1]'hi_anc_L := by
      simp only [Fin.getElem_fin, surfCells]; exact List.getElem_append_left hi_anc_L
    obtain ⟨h_off, h_eq⟩ := hsurf_L i_anc hi_anc_L _ (hgetL ▸ hp_port) _ (hgetL ▸ hq_port) hne_pq
    exact ⟨_, h_off, (hk_anc_eq ▸ hk_anc).trans h_eq⟩
  refine ⟨f_pos, s₂, hf_mono, hf_get, hs₂_lo, hs₂_hi, hs₂_inF1, ?_⟩
  intro hlen1 iB hiB_ge a' ha' b' hb' hneB
  have hs₂0 : s₂ = ⟨0, hA_pos⟩ := Fin.ext (Nat.lt_one_iff.mp (hlen1 ▸ s₂.2))
  have h0_eq : Φ_A[0]'hA_pos = (surfRefs i_anc).chord (P_out.verts[p_anc]'hp_lt_v) (P_out.verts[q_anc]'hq_lt_v) := by
    have h0s : Φ_A[0]'hA_pos = Φ_A[s₂] := by
      rw [Fin.getElem_fin]; congr 1; exact (congrArg Fin.val hs₂0).symm
    exact h0s.trans (hk_anc_eq ▸ hk_anc)
  rw [h0_eq]
  exact hchords_disj i_anc iB (fun h => hiB_ge (h ▸ hi_anc_L)) _ hp_port _ hq_port hne_pq _ ha' _ hb' hneB

/-- Computes the side classifier `side` and switch-vertex properties for `Γ = Φ_A ++ Φ_B.reverse.map M_ref.t0`
without any `Cell` / `CellRefinement` / `IsPathIn` hypotheses in context. -/
private theorem mixedCycle_switch_props
    {M₁ M₂ M_ref : NodeMap} (h2_val : M₂.IsValid) (hM_val : M_ref.IsValid)
    {x₁ outer₁ : Fin M₁.F} {x₂ : Fin M₂.F} {outer_ref f_open₁ f_open₂ : Fin M_ref.F}
    (inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin M_ref.F)
    (inR2 : ∀ z : Fin M₂.F, ¬ M₂.SameFace x₂ z → Fin M_ref.F)
    (hin_disj : ∀ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁) (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂),
      inF1 c₁ h1o ≠ inR2 c₂ h2o)
    (hlab_F1 : ∀ (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z), M_ref.lab (inF1 z hz) = M₁.lab z)
    (hlab_F1_t0 : ∀ (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z), M_ref.lab (M_ref.t0 (inF1 z hz)) = M₁.lab (M₁.t0 z))
    (hlab_R2 : ∀ (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z), M_ref.lab (inR2 z hz) = M₂.lab z)
    (hlab_R2_t0 : ∀ (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z), M_ref.lab (M_ref.t0 (inR2 z hz)) = M₂.lab (M₂.t0 z))
    (ht0_R2 : ∀ (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z),
      M_ref.t0 (inR2 z hz) = inR2 (M₂.t0 z) (fun h => hz (h.trans (M₂.toMap.sameFace_t0 z).symm)))
    (hoff_F1 : ∀ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁), ¬ M₁.SameFace outer₁ c₁ →
      ¬ M_ref.SameFace outer_ref (inF1 c₁ h1o) ∧ ¬ M_ref.SameFace f_open₁ (inF1 c₁ h1o) ∧ ¬ M_ref.SameFace f_open₂ (inF1 c₁ h1o))
    (hoff_R2 : ∀ (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂),
      ¬ M_ref.SameFace outer_ref (inR2 c₂ h2o) ∧ ¬ M_ref.SameFace f_open₁ (inR2 c₂ h2o) ∧ ¬ M_ref.SameFace f_open₂ (inR2 c₂ h2o))
    {Ω_set : Set ℕ} {inX inY : List ℕ}
    (h12_Ω : ∀ v, M₁.IsNode v → M₂.IsNode v → v ∈ Ω_set)
    (hXY_disj : ∀ v, v ∈ inX → v ∉ inY)
    {P_out_verts : List ℕ} {t_O_val uY : ℕ} (huY_inY : uY ∈ inY)
    (hPout_Ω_pre : ∀ (t : Fin P_out_verts.length), t.1 ≤ t_O_val → P_out_verts[t] ∈ Ω_set → P_out_verts[t] ∈ inX)
    (hPout_Ω_post : ∀ (t : Fin P_out_verts.length), t_O_val < t.1 → P_out_verts[t] ∈ Ω_set → P_out_verts[t] ∈ inY)
    {Φ_A Φ_B : List (Fin M_ref.F)} {nds_A nds_B : List ℕ}
    (hA_pos : 0 < Φ_A.length) (hB_pos : 0 < Φ_B.length)
    (hndsA_len : nds_A.length = Φ_A.length + 1) (hndsB_len : nds_B.length = Φ_B.length + 1)
    (hndsB_l : nds_B[Φ_B.length]'(hndsB_len ▸ Nat.lt_succ_self _) = uY)
    (hA_lab : ∀ k : Fin Φ_A.length, M_ref.lab Φ_A[k] = some (nds_A[k.1]'(hndsA_len ▸ Nat.lt_succ_of_lt k.2)))
    (hB_t0_lab : ∀ k : Fin Φ_B.length, M_ref.lab (M_ref.t0 Φ_B[k]) = some (nds_B[k.1 + 1]'(hndsB_len ▸ Nat.succ_lt_succ k.2)))
    (hΦA_class : ∀ k : Fin Φ_A.length,
      (∃ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁),
        ¬ M₁.SameFace x₁ (M₁.t2 c₁) ∧ ¬ M₁.SameFace outer₁ c₁ ∧ Φ_A[k] = inF1 c₁ h1o) ∨
      (∃ (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂),
        ¬ M₂.SameFace x₂ (M₂.t2 c₂) ∧ Φ_A[k] = inR2 c₂ h2o))
    (hcell_R_of_B : ∀ k : Fin Φ_B.length,
      ∃ (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂),
        ¬ M₂.SameFace x₂ (M₂.t2 c₂) ∧ Φ_B[k] = inR2 c₂ h2o)
    (f_pos : Fin nds_A.length → Fin P_out_verts.length) (s₂ : Fin Φ_A.length)
    (hf_mono : StrictMono f_pos)
    (hf_get : ∀ k : Fin nds_A.length, P_out_verts[(f_pos k).1]'(f_pos k).2 = nds_A[k.1]'k.2)
    (hs₂_lo : (f_pos ⟨s₂.1, hndsA_len ▸ Nat.lt_succ_of_lt s₂.2⟩).1 ≤ t_O_val)
    (hs₂_hi : t_O_val < (f_pos ⟨s₂.1 + 1, hndsA_len ▸ Nat.succ_lt_succ s₂.2⟩).1)
    (hs₂_inF1 : ∃ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁), Φ_A[s₂] = inF1 c₁ h1o)
    (hΓ_cyc : M_ref.IsCycle (Φ_A ++ Φ_B.reverse.map M_ref.t0))
    (hΓ_lab_ex : ∀ c ∈ Φ_A ++ Φ_B.reverse.map M_ref.t0, ∃ v, M_ref.lab c = some v) :
    let Γ := Φ_A ++ Φ_B.reverse.map M_ref.t0
    ∃ side : Fin M_ref.F → Bool,
      (∃ c ∈ Γ, side c = true) ∧
      (∃ c ∈ Γ, side c = false) ∧
      (∀ c ∈ Γ, side c = true → ∃ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁), ¬ M₁.SameFace x₁ (M₁.t2 c₁) ∧ c = inF1 c₁ h1o) ∧
      (∀ c ∈ Γ, side c = false → ∃ (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂), ¬ M₂.SameFace x₂ (M₂.t2 c₂) ∧ c = inR2 c₂ h2o) ∧
      (∀ c ∈ Γ, ¬ M_ref.SameFace outer_ref c ∧ ¬ M_ref.SameFace f_open₁ c ∧ ¬ M_ref.SameFace f_open₂ c) ∧
      (∀ v ∈ switchVerts Γ side M_ref.lab, v ∈ inX ∨ v ∈ inY) ∧
      xorParity (fun v => decide (v ∈ inX)) (switchVerts Γ side M_ref.lab) = true := by
  classical
  intro Γ
  have hlenΓ : Γ.length = Φ_A.length + Φ_B.length := by simp [Γ]
  let side : Fin M_ref.F → Bool := fun z => decide (∃ c₁ : Fin M₁.F, ∃ h1o : ¬ M₁.SameFace x₁ c₁, z = inF1 c₁ h1o)
  have hside_L : ∀ c₁ (h1o : ¬ M₁.SameFace x₁ c₁), side (inF1 c₁ h1o) = true :=
    fun c₁ h1o => decide_eq_true ⟨c₁, h1o, rfl⟩
  have hside_R : ∀ c₂ (h2o : ¬ M₂.SameFace x₂ c₂), side (inR2 c₂ h2o) = false := fun c₂ h2o =>
    decide_eq_false fun ⟨c₁, h1o, heq⟩ => hin_disj c₁ h1o c₂ h2o heq.symm
  have hΓ_class : ∀ c ∈ Γ,
      (∃ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁),
        ¬ M₁.SameFace x₁ (M₁.t2 c₁) ∧ ¬ M₁.SameFace outer₁ c₁ ∧ c = inF1 c₁ h1o) ∨
      (∃ (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂),
        ¬ M₂.SameFace x₂ (M₂.t2 c₂) ∧ c = inR2 c₂ h2o) := by
    intro c hc
    rcases List.mem_append.mp hc with hA | hB
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hA; exact hΦA_class ⟨k, hk⟩
    · right
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hB
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hc0)
      obtain ⟨c₂, h2o, h2o2, heq⟩ := hcell_R_of_B ⟨k, hk⟩
      have ht0o : ¬ M₂.SameFace x₂ (M₂.t0 c₂) := fun h => h2o (h.trans (M₂.toMap.sameFace_t0 c₂).symm)
      have ht0o2 : ¬ M₂.SameFace x₂ (M₂.t2 (M₂.t0 c₂)) := by
        rw [← (h2_val.1.2.2.2.1 c₂).1]; exact fun h => h2o2 (h.trans (M₂.toMap.sameFace_t0 _).symm)
      refine ⟨M₂.t0 c₂, ht0o, ht0o2, ?_⟩
      rw [show Φ_B[k]'hk = inR2 c₂ h2o from heq]; exact ht0_R2 c₂ h2o
  have hB_side : ∀ c ∈ Φ_B.reverse.map M_ref.t0, side c = false := by
    intro c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hc0)
    obtain ⟨c₂, h2o, _, heq⟩ := hcell_R_of_B ⟨k, hk⟩
    rw [show Φ_B[k]'hk = inR2 c₂ h2o from heq, ht0_R2 c₂ h2o]; exact hside_R _ _
  have hΓ_off : ∀ c ∈ Γ, ¬ M_ref.SameFace outer_ref c ∧ ¬ M_ref.SameFace f_open₁ c ∧ ¬ M_ref.SameFace f_open₂ c := by
    intro c hc
    rcases hΓ_class c hc with ⟨c₁, h1o, _, h1out, rfl⟩ | ⟨c₂, h2o, _, rfl⟩
    · exact hoff_F1 c₁ h1o h1out
    · exact hoff_R2 c₂ h2o
  have hsw_Ω : ∀ (s : ℕ) (hs : s < Γ.length),
      side (Γ[s]'hs) ≠ side (Γ[(s + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hΓ_cyc.1)) →
      ∃ v ∈ Ω_set, M_ref.lab (Γ[s]'hs) = some v := by
    intro s hs hne
    let sp := (s + Γ.length - 1) % Γ.length
    have hsp : sp < Γ.length := Nat.mod_lt _ hΓ_cyc.1
    have hmod_next : (sp + 1) % Γ.length = s := by
      dsimp only [sp]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s + Γ.length - 1 + 1 = s + Γ.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    have hsv := hΓ_cyc.2.2.2 ⟨sp, hsp⟩
    rw [Fin.getElem_fin] at hsv
    have hget_s : Γ[(sp + 1) % Γ.length]'(Nat.mod_lt _ hΓ_cyc.1) = Γ[s]'hs := by congr 1
    rw [hget_s] at hsv
    have hlab_eq := hM_val.lab_eq_of_sameVertex hsv
    obtain ⟨v, hlv⟩ := hΓ_lab_ex _ (List.getElem_mem hs)
    refine ⟨v, ?_, hlv⟩
    rcases hΓ_class _ (List.getElem_mem hs) with ⟨c₁, h1o, _, _, hc1⟩ | ⟨c₂, h2o, _, hc2⟩ <;>
    rcases hΓ_class _ (List.getElem_mem hsp) with ⟨d₁, hd1o, _, _, hd1⟩ | ⟨d₂, hd2o, _, hd2⟩
    · rw [hc1, hd1, hside_L, hside_L] at hne; exact (hne rfl).elim
    · exact h12_Ω v ⟨c₁, (hlab_F1 c₁ h1o).symm.trans (hc1 ▸ hlv)⟩
        ⟨M₂.t0 d₂, (hlab_R2_t0 d₂ hd2o).symm.trans (hd2 ▸ (hlab_eq.trans hlv))⟩
    · exact h12_Ω v ⟨M₁.t0 d₁, (hlab_F1_t0 d₁ hd1o).symm.trans (hd1 ▸ (hlab_eq.trans hlv))⟩
        ⟨c₂, (hlab_R2 c₂ h2o).symm.trans (hc2 ▸ hlv)⟩
    · rw [hc2, hd2, hside_R, hside_R] at hne; exact (hne rfl).elim
  have hpre_X : ∀ (q : ℕ) (hq : q ≤ s₂.1) (hqL : q < Γ.length) (hspL : (q + Γ.length - 1) % Γ.length < Γ.length),
      side (Γ[q]'hqL) ≠ side (Γ[(q + Γ.length - 1) % Γ.length]'hspL) → nds_A[q]'(by omega) ∈ inX := by
    intro q hq hqL hspL hsw
    obtain ⟨v, hvΩ, hlv⟩ := hsw_Ω q hqL hsw
    have hget : Γ[q]'hqL = Φ_A[q]'(by omega) := List.getElem_append_left (by omega)
    have hveq : nds_A[q]'(by omega) = v := Option.some.inj ((hA_lab ⟨q, by omega⟩).symm.trans (hget ▸ hlv))
    rw [hveq, ← hveq, ← hf_get ⟨q, by omega⟩]
    have hle : (f_pos ⟨q, by omega⟩).1 ≤ t_O_val := by
      rcases eq_or_lt_of_le hq with rfl | hlt
      · exact hs₂_lo
      · exact le_trans (le_of_lt (hf_mono (Fin.mk_lt_mk.mpr hlt))) hs₂_lo
    exact hPout_Ω_pre (f_pos ⟨q, by omega⟩) hle ((hf_get ⟨q, by omega⟩).symm ▸ hveq ▸ hvΩ)
  have hpost_Y : ∀ (q : ℕ) (hq1 : s₂.1 < q) (hq2 : q < Φ_A.length)
      (hqL : q < Γ.length) (hspL : (q + Γ.length - 1) % Γ.length < Γ.length),
      side (Γ[q]'hqL) ≠ side (Γ[(q + Γ.length - 1) % Γ.length]'hspL) → nds_A[q]'(by omega) ∈ inY := by
    intro q hq1 hq2 hqL hspL hsw
    obtain ⟨v, hvΩ, hlv⟩ := hsw_Ω q hqL hsw
    have hget : Γ[q]'hqL = Φ_A[q]'hq2 := List.getElem_append_left hq2
    have hveq : nds_A[q]'(by omega) = v := Option.some.inj ((hA_lab ⟨q, hq2⟩).symm.trans (hget ▸ hlv))
    rw [hveq, ← hveq, ← hf_get ⟨q, by omega⟩]
    have hgt : t_O_val < (f_pos ⟨q, by omega⟩).1 := by
      rcases eq_or_lt_of_le (show s₂.1 + 1 ≤ q by omega) with h | hlt
      · have heq : (⟨s₂.1 + 1, by omega⟩ : Fin nds_A.length) = ⟨q, by omega⟩ := Fin.ext h
        rw [← heq]; exact hs₂_hi
      · exact lt_trans hs₂_hi (hf_mono (Fin.mk_lt_mk.mpr hlt))
    exact hPout_Ω_post (f_pos ⟨q, by omega⟩) hgt ((hf_get ⟨q, by omega⟩).symm ▸ hveq ▸ hvΩ)
  have hsw_mem : ∀ v ∈ switchVerts Γ side M_ref.lab, v ∈ inX ∨ v ∈ inY := by
    intro v hv
    obtain ⟨s, hs, hne, hveq⟩ := (mem_switchVerts_iff hΓ_cyc.1 side M_ref.lab v).mp hv
    obtain ⟨w, _, hlw⟩ := hsw_Ω s hs hne
    have hvw : w = v := by rw [hlw, Option.getD_some] at hveq; exact hveq
    subst hvw
    by_cases hsA : s < Φ_A.length
    · have hget : Γ[s]'hs = Φ_A[s]'hsA := List.getElem_append_left hsA
      have hweq : nds_A[s]'(by omega) = w := Option.some.inj ((hA_lab ⟨s, hsA⟩).symm.trans (hget ▸ hlw))
      rcases le_or_gt s s₂.1 with hle | hgt
      · exact Or.inl (hweq ▸ hpre_X s hle hs (Nat.mod_lt _ hΓ_cyc.1) hne)
      · exact Or.inr (hweq ▸ hpost_Y s hgt hsA hs (Nat.mod_lt _ hΓ_cyc.1) hne)
    · by_cases hsEq : s = Φ_A.length
      · right
        have hget : Γ[s]'hs = M_ref.t0 (Φ_B[Φ_B.length - 1]'(by omega)) := by
          dsimp only [Γ]; rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_reverse]
          congr 2; omega
        have he := hB_t0_lab ⟨Φ_B.length - 1, by omega⟩
        rw [Fin.getElem_fin] at he
        have h1 : nds_B[Φ_B.length - 1 + 1]'(by omega) = uY :=
          (show nds_B[Φ_B.length - 1 + 1]'(by omega) = nds_B[Φ_B.length]'(by omega) by congr 1; omega).trans hndsB_l
        have hwy : w = uY := Option.some.inj (hlw.symm.trans ((hget ▸ he).trans (congrArg some h1)))
        exact hwy ▸ huY_inY
      · exfalso
        have h1 : side (Γ[s]'hs) = false := by
          dsimp only [Γ]; rw [List.getElem_append_right (by omega)]; exact hB_side _ (List.getElem_mem _)
        have hsp_ge : Φ_A.length ≤ (s + Γ.length - 1) % Γ.length := by
          have hs_lt : s < Γ.length := hs
          have h1 : s + Γ.length - 1 = (s - 1) + Γ.length := by omega
          have h2 : s - 1 < Γ.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]; omega
        have h2 : side (Γ[(s + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hΓ_cyc.1)) = false := by
          dsimp only [Γ]; rw [List.getElem_append_right hsp_ge]; exact hB_side _ (List.getElem_mem _)
        exact hne (h1.trans h2.symm)
  have hB_head_lab : ∃ uY' ∈ inY, M_ref.lab (M_ref.t0 (Φ_B[Φ_B.length - 1]'(by omega))) = some uY' := by
    have he := hB_t0_lab ⟨Φ_B.length - 1, by omega⟩; rw [Fin.getElem_fin] at he
    refine ⟨uY, huY_inY, he.trans (congrArg some ?_)⟩
    exact (show nds_B[Φ_B.length - 1 + 1]'(by omega) = nds_B[Φ_B.length]'(by omega) by congr 1; omega).trans hndsB_l
  have hsw_X_odd : xorParity (fun v => decide (v ∈ inX)) (switchVerts Γ side M_ref.lab) = true :=
    mixedCycle_switch_inX_odd hXY_disj hA_pos hB_pos hndsA_len hA_lab hB_head_lab
      side hB_side s₂ (let ⟨c₁, h1o, h⟩ := hs₂_inF1; h ▸ hside_L c₁ h1o) hpre_X hpost_Y
  have hT_ex : ∃ c ∈ Γ, side c = true := by
    obtain ⟨c₁, h1o, h⟩ := hs₂_inF1
    exact ⟨Φ_A[s₂], List.mem_append_left _ (List.getElem_mem s₂.2), h ▸ hside_L c₁ h1o⟩
  have hF_ex : ∃ c ∈ Γ, side c = false := by
    have hmem : M_ref.t0 (Φ_B[Φ_B.length - 1]'(by omega)) ∈ Φ_B.reverse.map M_ref.t0 :=
      List.mem_map_of_mem (List.mem_reverse.mpr (List.getElem_mem _))
    exact ⟨_, List.mem_append_right _ hmem, hB_side _ hmem⟩
  exact ⟨side, hT_ex, hF_ex,
    fun c hc htr => by
      rcases hΓ_class c hc with ⟨c₁, h1o, h1o2, _, rfl⟩ | ⟨c₂, h2o, _, rfl⟩
      · exact ⟨c₁, h1o, h1o2, rfl⟩
      · rw [hside_R] at htr; exact Bool.noConfusion htr,
    fun c hc hfl => by
      rcases hΓ_class c hc with ⟨c₁, h1o, _, _, rfl⟩ | ⟨c₂, h2o, h2o2, rfl⟩
      · rw [hside_L] at hfl; exact Bool.noConfusion hfl
      · exact ⟨c₂, h2o, h2o2, rfl⟩,
    hΓ_off, hsw_mem, hsw_X_odd⟩

end PureHelpers

public section

/-- Bundled output of `traceMixed_abstract_aux` so callers in concrete `pasteSimpleFace` contexts
never destructure a 14-deep nested `And`. -/
structure MixedTraceOut (M₁ M₂ M_ref : NodeMap)
    (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) (outer_ref f_open₁ f_open₂ : Fin M_ref.F)
    (inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin M_ref.F)
    (inR2 : ∀ z : Fin M₂.F, ¬ M₂.SameFace x₂ z → Fin M_ref.F)
    (inX inY : List ℕ) (surfCells : List Cell)
    (surfRefs : ∀ k : Fin surfCells.length, CellRefinement M_ref surfCells[k])
    (P_out P_rect : Path) where
  Γ : List (Fin M_ref.F)
  side : Fin M_ref.F → Bool
  hΓ_cyc : M_ref.IsCycle Γ
  hT_ex : ∃ c ∈ Γ, side c = true
  hF_ex : ∃ c ∈ Γ, side c = false
  hsplit_L : ∀ c ∈ Γ, side c = true → ∃ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁), ¬ M₁.SameFace x₁ (M₁.t2 c₁) ∧ c = inF1 c₁ h1o
  hsplit_R : ∀ c ∈ Γ, side c = false → ∃ (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂), ¬ M₂.SameFace x₂ (M₂.t2 c₂) ∧ c = inR2 c₂ h2o
  hΓ_off : ∀ c ∈ Γ, ¬ M_ref.SameFace outer_ref c ∧ ¬ M_ref.SameFace f_open₁ c ∧ ¬ M_ref.SameFace f_open₂ c
  hΓ_ends : ∀ c ∈ Γ, (∃ v, (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ M_ref.lab c = some v) ∧
    (∃ v, (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ M_ref.lab (M_ref.t0 c) = some v)
  hΓ_labs : ∀ v, (∃ c ∈ Γ, M_ref.lab c = some v) ↔ (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ M_ref.IsNode v
  hsw_mem : ∀ v ∈ switchVerts Γ side M_ref.lab, v ∈ inX ∨ v ∈ inY
  hsw_X_odd : xorParity (fun v => decide (v ∈ inX)) (switchVerts Γ side M_ref.lab) = true
  hndsA : ∃ nds₁ : List ℕ, nds₁.Sublist P_out.verts ∧ (∀ v, v ∈ nds₁ ↔ v ∈ P_out.verts ∧ M_ref.IsNode v) ∧
    nds₁.Sublist (Γ.map fun c => (M_ref.lab c).getD 0)
  hsegA : ∀ (p q : ℕ) (hp : p < q) (hq : q < P_out.verts.length) (he : p < P_out.edges.length),
    M_ref.IsNode (P_out.verts[p]'(Nat.lt_trans hp hq)) → M_ref.IsNode (P_out.verts[q]'hq) →
    (∀ t (_ht : p < t) (htq : t < q), ¬ M_ref.IsNode (P_out.verts[t]'(Nat.lt_trans htq hq))) →
    ∀ (k : Fin surfCells.length), P_out.edges[p]'he ∈ surfCells[k].edges →
      M_ref.OnCycle Γ ((surfRefs k).chord (P_out.verts[p]'(Nat.lt_trans hp hq)) (P_out.verts[q]'hq))
  hsegB : ∀ (p q : ℕ) (hp : p < q) (hq : q < P_rect.verts.length) (he : p < P_rect.edges.length),
    M_ref.IsNode (P_rect.verts[p]'(Nat.lt_trans hp hq)) → M_ref.IsNode (P_rect.verts[q]'hq) →
    (∀ t (_ht : p < t) (htq : t < q), ¬ M_ref.IsNode (P_rect.verts[t]'(Nat.lt_trans htq hq))) →
    ∀ (k : Fin surfCells.length), P_rect.edges[p]'he ∈ surfCells[k].edges →
      M_ref.OnCycle Γ ((surfRefs k).chord (P_rect.verts[p]'(Nat.lt_trans hp hq)) (P_rect.verts[q]'hq))

/-- Bundled map-level embeddings and label/face hypotheses for `traceMixed_abstract_aux`. -/
structure MixedSideMaps (M₁ M₂ M_ref : NodeMap)
    (x₁ outer₁ : Fin M₁.F) (x₂ : Fin M₂.F) (outer_ref f_open₁ f_open₂ : Fin M_ref.F)
    (inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin M_ref.F)
    (inR2 : ∀ z : Fin M₂.F, ¬ M₂.SameFace x₂ z → Fin M_ref.F)
    (Ω_set : Set ℕ) (inX inY : List ℕ) where
  h2_val : M₂.IsValid
  hM_val : M_ref.IsValid
  hin_disj : ∀ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁) (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂),
    inF1 c₁ h1o ≠ inR2 c₂ h2o
  hlab_F1 : ∀ (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z), M_ref.lab (inF1 z hz) = M₁.lab z
  hlab_F1_t0 : ∀ (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z), M_ref.lab (M_ref.t0 (inF1 z hz)) = M₁.lab (M₁.t0 z)
  hlab_R2 : ∀ (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z), M_ref.lab (inR2 z hz) = M₂.lab z
  hlab_R2_t0 : ∀ (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z), M_ref.lab (M_ref.t0 (inR2 z hz)) = M₂.lab (M₂.t0 z)
  ht0_R2 : ∀ (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z),
    M_ref.t0 (inR2 z hz) = inR2 (M₂.t0 z) (fun h => hz (h.trans (M₂.toMap.sameFace_t0 z).symm))
  hoff_F1 : ∀ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁), ¬ M₁.SameFace outer₁ c₁ →
    ¬ M_ref.SameFace outer_ref (inF1 c₁ h1o) ∧ ¬ M_ref.SameFace f_open₁ (inF1 c₁ h1o) ∧ ¬ M_ref.SameFace f_open₂ (inF1 c₁ h1o)
  hoff_R2 : ∀ (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂),
    ¬ M_ref.SameFace outer_ref (inR2 c₂ h2o) ∧ ¬ M_ref.SameFace f_open₁ (inR2 c₂ h2o) ∧ ¬ M_ref.SameFace f_open₂ (inR2 c₂ h2o)
  h12_Ω : ∀ v, M₁.IsNode v → M₂.IsNode v → v ∈ Ω_set
  hXY_disj : ∀ v, v ∈ inX → v ∉ inY

/-- Bundled two-part cell-family and refinement hypotheses for `traceMixed_abstract_aux`. -/
structure MixedCellEnv (G : Graph) (M₁ M₂ M_ref : NodeMap)
    (x₁ outer₁ : Fin M₁.F) (x₂ : Fin M₂.F)
    (inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin M_ref.F)
    (inR2 : ∀ z : Fin M₂.F, ¬ M₂.SameFace x₂ z → Fin M_ref.F)
    (E_O E_R : Set ℕ) (cs₁ cs₂ : List Cell)
    (surfRefs : ∀ k : Fin (cs₁ ++ cs₂).length, CellRefinement M_ref (cs₁ ++ cs₂)[k]) where
  hOE_disj : ∀ e, e ∈ E_O → e ∉ E_R
  hcs1_E : ∀ c ∈ cs₁, ∀ e ∈ c.edges, e ∈ E_O
  hcs2_E : ∀ c ∈ cs₂, ∀ e ∈ c.edges, e ∈ E_R
  refs₁ : ∀ i : Fin cs₁.length, CellRefinement M₁ cs₁[i]
  h1_ch_off : ∀ i : Fin cs₁.length, ∀ a ∈ cs₁[i].ports, ∀ b ∈ cs₁[i].ports, a ≠ b →
    ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)) ∧
    ¬ M₁.SameFace outer₁ ((refs₁ i).chord a b)
  refs₂ : ∀ i : Fin cs₂.length, CellRefinement M₂ cs₂[i]
  h2_ch_off : ∀ i : Fin cs₂.length, ∀ a ∈ cs₂[i].ports, ∀ b ∈ cs₂[i].ports, a ≠ b →
    ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b))
  hsurf_L : ∀ (k : Fin (cs₁ ++ cs₂).length) (hk1 : k.1 < cs₁.length)
    (a : ℕ) (_ha : a ∈ (cs₁[k.1]'hk1).ports) (b : ℕ) (_hb : b ∈ (cs₁[k.1]'hk1).ports) (_hab : a ≠ b),
    ∃ h_off : ¬ M₁.SameFace x₁ ((refs₁ ⟨k.1, hk1⟩).chord a b),
      (surfRefs k).chord a b = inF1 ((refs₁ ⟨k.1, hk1⟩).chord a b) h_off
  hsurf_R : ∀ (k : Fin (cs₁ ++ cs₂).length) (_hk2 : ¬ k.1 < cs₁.length)
    (hk2' : k.1 - cs₁.length < cs₂.length)
    (a : ℕ) (_ha : a ∈ (cs₂[k.1 - cs₁.length]'hk2').ports)
    (b : ℕ) (_hb : b ∈ (cs₂[k.1 - cs₁.length]'hk2').ports) (_hab : a ≠ b),
    ∃ h_off : ¬ M₂.SameFace x₂ ((refs₂ ⟨k.1 - cs₁.length, hk2'⟩).chord a b),
      (surfRefs k).chord a b = inR2 ((refs₂ ⟨k.1 - cs₁.length, hk2'⟩).chord a b) h_off
  hcells_edges : ∀ c ∈ cs₁ ++ cs₂, ∀ e ∈ c.edges,
    ∃ h : e < G.m, (e ∈ E_O ∨ e ∈ E_R) ∧ (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts
  hcells_cov : ∀ e, (e ∈ E_O ∨ e ∈ E_R) →
    ∃ i : Fin (cs₁ ++ cs₂).length, e ∈ (cs₁ ++ cs₂)[i].edges ∧
      ∀ i' : Fin (cs₁ ++ cs₂).length, e ∈ (cs₁ ++ cs₂)[i'].edges → i' = i
  hcells_node_port : ∀ c ∈ cs₁ ++ cs₂, ∀ v ∈ c.verts, M_ref.IsNode v → v ∈ c.ports
  hcells_shared : ∀ i j : Fin (cs₁ ++ cs₂).length, i ≠ j →
    ∀ v ∈ (cs₁ ++ cs₂)[i].verts, v ∈ (cs₁ ++ cs₂)[j].verts → M_ref.IsNode v
  hchords_disj : ∀ i j : Fin (cs₁ ++ cs₂).length, i ≠ j →
    ∀ a ∈ (cs₁ ++ cs₂)[i].ports, ∀ b ∈ (cs₁ ++ cs₂)[i].ports, a ≠ b →
    ∀ a' ∈ (cs₁ ++ cs₂)[j].ports, ∀ b' ∈ (cs₁ ++ cs₂)[j].ports, a' ≠ b' →
      ¬ M_ref.SameEdge ((surfRefs i).chord a b) ((surfRefs j).chord a' b')

/-- Abstract mixed-band tracing core over an **opaque** host map `M_ref` and opaque embeddings
`inF1`, `inR2`. -/
theorem traceMixed_abstract_aux
    {G : Graph} {M₁ M₂ M_ref : NodeMap}
    {x₁ outer₁ : Fin M₁.F} {x₂ : Fin M₂.F} {outer_ref f_open₁ f_open₂ : Fin M_ref.F}
    {inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin M_ref.F}
    {inR2 : ∀ z : Fin M₂.F, ¬ M₂.SameFace x₂ z → Fin M_ref.F}
    {E_O E_R Ω_set : Set ℕ} {inX inY : List ℕ} {cs₁ cs₂ : List Cell}
    {surfRefs : ∀ k : Fin (cs₁ ++ cs₂).length, CellRefinement M_ref (cs₁ ++ cs₂)[k]}
    (maps : MixedSideMaps M₁ M₂ M_ref x₁ outer₁ x₂ outer_ref f_open₁ f_open₂ inF1 inR2 Ω_set inX inY)
    (cells : MixedCellEnv G M₁ M₂ M_ref x₁ outer₁ x₂ inF1 inR2 E_O E_R cs₁ cs₂ surfRefs)
    {P_out P_rect : Path} {uX uY : ℕ}
    (_huX_inX : uX ∈ inX) (huY_inY : uY ∈ inY) (huX_node : M_ref.IsNode uX) (huY_node : M_ref.IsNode uY)
    (hPout : P_out.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hPout_len : 2 ≤ P_out.verts.length)
    (hPout_E : ∀ e ∈ P_out.edges, e ∈ E_O ∨ e ∈ E_R)
    (hPout_f : P_out.first = uX) (hPout_l : P_out.last = uY)
    (t_O : Fin P_out.edges.length) (htO_E : P_out.edges[t_O] ∈ E_O)
    (hPout_Ω_pre : ∀ (t : Fin P_out.verts.length), t.1 ≤ t_O.1 → P_out.verts[t] ∈ Ω_set → P_out.verts[t] ∈ inX)
    (hPout_Ω_post : ∀ (t : Fin P_out.verts.length), t_O.1 < t.1 → P_out.verts[t] ∈ Ω_set → P_out.verts[t] ∈ inY)
    (hPrect : P_rect.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hPrect_len : 2 ≤ P_rect.verts.length)
    (hPrect_E : ∀ e ∈ P_rect.edges, e ∈ E_R)
    (hPrect_f : P_rect.first = uX) (hPrect_l : P_rect.last = uY)
    (hinter : ∀ v, v ∈ P_out.verts → v ∈ P_rect.verts → v = uX ∨ v = uY) :
    Nonempty (MixedTraceOut M₁ M₂ M_ref x₁ x₂ outer_ref f_open₁ f_open₂ inF1 inR2
      inX inY (cs₁ ++ cs₂) surfRefs P_out P_rect) := by
  classical
  let surfCells := cs₁ ++ cs₂
  have hce_sm : ∀ c ∈ surfCells, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts :=
    fun c hc e he => let ⟨hlt, _, h1, h2⟩ := cells.hcells_edges c hc e he; ⟨hlt, h1, h2⟩
  have hcov_sm : ∀ e, (∃ c ∈ surfCells, e ∈ c.edges) →
      ∃ i : Fin surfCells.length, e ∈ surfCells[i].edges ∧ ∀ i' : Fin surfCells.length, e ∈ surfCells[i'].edges → i' = i :=
    fun e ⟨c, hc, he⟩ => cells.hcells_cov e (cells.hcells_edges c hc e he).2.1
  obtain ⟨Φ_A, nds_A, hA_pos, hndsA_len, hndsA_nd, hA_head, hA_last, hndsA_iff,
      hA_spec, _, _, hA_edg, _, hndsA_sub, hsegA⟩ :=
    traceSimplePath_in_cells maps.hM_val surfRefs hce_sm hcov_sm cells.hcells_node_port
      cells.hcells_shared cells.hchords_disj
      hPout hPout_len (hPout_f.symm ▸ huX_node) (hPout_l.symm ▸ huY_node)
      (fun e he => let ⟨i, hi, _⟩ := cells.hcells_cov e (hPout_E e he); ⟨surfCells[i], List.getElem_mem i.2, hi⟩)
  obtain ⟨Φ_B, nds_B, hB_pos, hndsB_len, hndsB_nd, hB_head, hB_last, hndsB_iff,
      hB_spec, _, _, hB_edg, _, _, hsegB⟩ :=
    traceSimplePath_in_cells maps.hM_val surfRefs hce_sm hcov_sm cells.hcells_node_port
      cells.hcells_shared cells.hchords_disj
      hPrect hPrect_len (hPrect_f.symm ▸ huX_node) (hPrect_l.symm ▸ huY_node)
      (fun e he => let ⟨i, hi, _⟩ := cells.hcells_cov e (Or.inr (hPrect_E e he)); ⟨surfCells[i], List.getElem_mem i.2, hi⟩)
  have hndsA_0 : nds_A[0]'(hndsA_len ▸ Nat.zero_lt_succ _) = uX := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (hndsA_len ▸ Nat.zero_lt_succ _)] at hA_head
    exact (Option.some.inj hA_head).trans hPout_f
  have hndsA_l : nds_A[Φ_A.length]'(hndsA_len ▸ Nat.lt_succ_self _) = uY := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (hndsA_len ▸ Nat.sub_lt (Nat.zero_lt_succ _) Nat.zero_lt_one)] at hA_last
    have h1 : nds_A[nds_A.length - 1]'(hndsA_len ▸ Nat.sub_lt (Nat.zero_lt_succ _) Nat.zero_lt_one) =
        nds_A[Φ_A.length]'(hndsA_len ▸ Nat.lt_succ_self _) := by congr 1; rw [hndsA_len]; exact Nat.add_sub_cancel _ 1
    exact (h1.symm.trans (Option.some.inj hA_last)).trans hPout_l
  have hndsB_0 : nds_B[0]'(hndsB_len ▸ Nat.zero_lt_succ _) = uX := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (hndsB_len ▸ Nat.zero_lt_succ _)] at hB_head
    exact (Option.some.inj hB_head).trans hPrect_f
  have hndsB_l : nds_B[Φ_B.length]'(hndsB_len ▸ Nat.lt_succ_self _) = uY := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (hndsB_len ▸ Nat.sub_lt (Nat.zero_lt_succ _) Nat.zero_lt_one)] at hB_last
    have h1 : nds_B[nds_B.length - 1]'(hndsB_len ▸ Nat.sub_lt (Nat.zero_lt_succ _) Nat.zero_lt_one) =
        nds_B[Φ_B.length]'(hndsB_len ▸ Nat.lt_succ_self _) := by congr 1; rw [hndsB_len]; exact Nat.add_sub_cancel _ 1
    exact (h1.symm.trans (Option.some.inj hB_last)).trans hPrect_l
  obtain ⟨f_pos, s₂, hf_mono, hf_get, hs₂_lo, hs₂_hi, hs₂_inF1, hno_single_chord⟩ :=
    locateAnchorChord inF1 cells.hOE_disj cells.hcs2_E cells.refs₁ surfRefs cells.hsurf_L
      hce_sm cells.hcells_cov hcov_sm cells.hcells_shared cells.hchords_disj
      hPout hPout_len hPout_E hPout_f hPout_l t_O htO_E
      hA_pos hndsA_len hndsA_nd hndsA_0 hndsA_l hndsA_iff hndsA_sub (fun k => (hA_spec k).1)
      (fun p q hp hq _ _ hnp hnq hno k hpe =>
        hsegA p q hp hq hnp hnq (fun t ht1 ht2 => hno t (Nat.lt_trans ht2 hq) ht1 ht2) k hpe)
  have hcell_R_of_B : ∀ k : Fin Φ_B.length,
      ∃ (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂),
        ¬ M₂.SameFace x₂ (M₂.t2 c₂) ∧ Φ_B[k] = inR2 c₂ h2o := by
    intro k
    obtain ⟨_, _, i, ⟨e, heP, hei⟩, ha, hb, hch⟩ := hB_spec k
    have hi_ge : ¬ i.1 < cs₁.length := by
      intro hlt
      have hgetL : surfCells[i] = cs₁[i.1]'hlt := by
        simp only [Fin.getElem_fin, surfCells]; exact List.getElem_append_left hlt
      rw [hgetL] at hei
      exact cells.hOE_disj e (cells.hcs1_E _ (List.getElem_mem hlt) e hei) (hPrect_E e heP)
    have hi2 : i.1 - cs₁.length < cs₂.length := by
      have := i.2; simp only [List.length_append] at this
      exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi_ge) (Nat.add_comm cs₁.length cs₂.length ▸ this)
    have hgetR : surfCells[i] = cs₂[i.1 - cs₁.length]'hi2 := by
      simp only [Fin.getElem_fin, surfCells]; exact List.getElem_append_right (Nat.le_of_not_lt hi_ge)
    have hne : nds_B[k.1]'(hndsB_len ▸ Nat.lt_succ_of_lt k.2) ≠ nds_B[k.1 + 1]'(hndsB_len ▸ Nat.succ_lt_succ k.2) :=
      fun h => Nat.ne_of_lt (Nat.lt_succ_self k.1) ((List.Nodup.getElem_inj_iff hndsB_nd).mp h)
    obtain ⟨h_off, h_eq⟩ := cells.hsurf_R i hi_ge hi2 _ (hgetR ▸ ha) _ (hgetR ▸ hb) hne
    exact ⟨_, h_off, (cells.h2_ch_off ⟨i.1 - cs₁.length, hi2⟩ _ (hgetR ▸ ha) _ (hgetR ▸ hb) hne).2, hch.trans h_eq⟩
  have hΦA_class : ∀ k : Fin Φ_A.length,
      (∃ (c₁ : Fin M₁.F) (h1o : ¬ M₁.SameFace x₁ c₁),
        ¬ M₁.SameFace x₁ (M₁.t2 c₁) ∧ ¬ M₁.SameFace outer₁ c₁ ∧ Φ_A[k] = inF1 c₁ h1o) ∨
      (∃ (c₂ : Fin M₂.F) (h2o : ¬ M₂.SameFace x₂ c₂),
        ¬ M₂.SameFace x₂ (M₂.t2 c₂) ∧ Φ_A[k] = inR2 c₂ h2o) := by
    intro k
    obtain ⟨_, _, i, _, ha, hb, hch⟩ := hA_spec k
    have hne : nds_A[k.1]'(hndsA_len ▸ Nat.lt_succ_of_lt k.2) ≠ nds_A[k.1 + 1]'(hndsA_len ▸ Nat.succ_lt_succ k.2) :=
      fun h => Nat.ne_of_lt (Nat.lt_succ_self k.1) ((List.Nodup.getElem_inj_iff hndsA_nd).mp h)
    by_cases hlt : i.1 < cs₁.length
    · left
      have hgetL : surfCells[i] = cs₁[i.1]'hlt := by
        simp only [Fin.getElem_fin, surfCells]; exact List.getElem_append_left hlt
      obtain ⟨h_off, h_eq⟩ := cells.hsurf_L i hlt _ (hgetL ▸ ha) _ (hgetL ▸ hb) hne
      have hoff := cells.h1_ch_off ⟨i.1, hlt⟩ _ (hgetL ▸ ha) _ (hgetL ▸ hb) hne
      exact ⟨_, h_off, hoff.2.1, hoff.2.2, hch.trans h_eq⟩
    · right
      have hi2 : i.1 - cs₁.length < cs₂.length := by
        have := i.2; simp only [List.length_append] at this
        exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) (Nat.add_comm cs₁.length cs₂.length ▸ this)
      have hgetR : surfCells[i] = cs₂[i.1 - cs₁.length]'hi2 := by
        simp only [Fin.getElem_fin, surfCells]; exact List.getElem_append_right (Nat.le_of_not_lt hlt)
      obtain ⟨h_off, h_eq⟩ := cells.hsurf_R i hlt hi2 _ (hgetR ▸ ha) _ (hgetR ▸ hb) hne
      exact ⟨_, h_off, (cells.h2_ch_off ⟨i.1 - cs₁.length, hi2⟩ _ (hgetR ▸ ha) _ (hgetR ▸ hb) hne).2, hch.trans h_eq⟩
  let Γ := Φ_A ++ Φ_B.reverse.map M_ref.t0
  have hno_single_dup : Φ_A.length = 1 → ∀ c ∈ Φ_B, ¬ M_ref.SameEdge (Φ_A[0]'hA_pos) c := by
    intro hlen1 c hc hse
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨_, _, iB, ⟨eB, heB, hiB⟩, haB, hbB, hchB⟩ := hB_spec ⟨j, hj⟩
    have hiB_ge : ¬ iB.1 < cs₁.length := by
      intro hlt
      have hgetL : surfCells[iB] = cs₁[iB.1]'hlt := by
        simp only [Fin.getElem_fin, surfCells]; exact List.getElem_append_left hlt
      rw [hgetL] at hiB
      exact cells.hOE_disj eB (cells.hcs1_E _ (List.getElem_mem hlt) eB hiB) (hPrect_E eB heB)
    have hneB : nds_B[j]'(hndsB_len ▸ Nat.lt_succ_of_lt hj) ≠ nds_B[j + 1]'(hndsB_len ▸ Nat.succ_lt_succ hj) :=
      fun h => Nat.ne_of_lt (Nat.lt_succ_self j) ((List.Nodup.getElem_inj_iff hndsB_nd).mp h)
    rw [show Φ_B[j]'hj = (surfRefs iB).chord _ _ from hchB] at hse
    exact hno_single_chord hlen1 iB hiB_ge _ haB _ hbB hneB hse
  obtain ⟨hΓ_cyc, hΓ_ends, hΓ_labs, hndsA_sub_Γ⟩ := glueMixedCycle_aux maps.hM_val
    hA_pos hndsA_len hndsA_nd hndsA_0 hndsA_l (fun k => ⟨(hA_spec k).1, (hA_spec k).2.1⟩) hA_edg
    hB_pos hndsB_len hndsB_nd hndsB_0 hndsB_l (fun k => ⟨(hB_spec k).1, (hB_spec k).2.1⟩) hB_edg
    (fun v hvA hvB => hinter v ((hndsA_iff v).mp hvA).1 ((hndsB_iff v).mp hvB).1) hno_single_dup
  obtain ⟨side, hT_ex, hF_ex, hsplit_L, hsplit_R, hΓ_off, hsw_mem, hsw_X_odd⟩ :=
    mixedCycle_switch_props maps.h2_val maps.hM_val inF1 inR2 maps.hin_disj
      maps.hlab_F1 maps.hlab_F1_t0 maps.hlab_R2 maps.hlab_R2_t0
      maps.ht0_R2 maps.hoff_F1 maps.hoff_R2 maps.h12_Ω maps.hXY_disj huY_inY
      hPout_Ω_pre hPout_Ω_post hA_pos hB_pos hndsA_len hndsB_len hndsB_l
      (fun k => (hA_spec k).1) (fun k => (hB_spec k).2.1)
      hΦA_class hcell_R_of_B f_pos s₂ hf_mono hf_get hs₂_lo hs₂_hi hs₂_inF1
      hΓ_cyc (fun c hc => let ⟨v, _, hl⟩ := (hΓ_ends c hc).1; ⟨v, hl⟩)
  refine ⟨{
    Γ := Γ
    side := side
    hΓ_cyc := hΓ_cyc
    hT_ex := hT_ex
    hF_ex := hF_ex
    hsplit_L := hsplit_L
    hsplit_R := hsplit_R
    hΓ_off := hΓ_off
    hΓ_ends := fun c hc => by
      obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := hΓ_ends c hc
      exact ⟨⟨v1, hv1.imp (fun h => ((hndsA_iff _).mp h).1) (fun h => ((hndsB_iff _).mp h).1), hl1⟩,
             ⟨v2, hv2.imp (fun h => ((hndsA_iff _).mp h).1) (fun h => ((hndsB_iff _).mp h).1), hl2⟩⟩
    hΓ_labs := fun v => (hΓ_labs v).trans (by
      rw [hndsA_iff v, hndsB_iff v]
      exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩),
             fun ⟨h, b⟩ => h.imp (fun a => ⟨a, b⟩) (fun a => ⟨a, b⟩)⟩)
    hsw_mem := hsw_mem
    hsw_X_odd := hsw_X_odd
    hndsA := ⟨nds_A, hndsA_sub, hndsA_iff, hndsA_sub_Γ⟩
    hsegA := fun p q hp hq _ hnp hnq hno k hpe => by
      obtain ⟨_, _, idx, hch⟩ := hsegA p q hp hq hnp hnq (fun t ht1 ht2 => hno t ht1 ht2) k hpe
      refine ⟨Φ_A[idx], List.mem_append_left _ (List.getElem_mem idx.2), ?_⟩
      rw [hch]; exact M_ref.toMap.sameEdge_refl _
    hsegB := fun p q hp hq _ hnp hnq hno k hpe => by
      obtain ⟨_, _, idx, hch⟩ := hsegB p q hp hq hnp hnq (fun t ht1 ht2 => hno t ht1 ht2) k hpe
      refine ⟨M_ref.t0 Φ_B[idx], List.mem_append_right _ (List.mem_map_of_mem (List.mem_reverse.mpr (List.getElem_mem idx.2))), ?_⟩
      rw [hch]; exact (M_ref.toMap.sameEdge_t0 _).symm }⟩

end

end MinorDecomp

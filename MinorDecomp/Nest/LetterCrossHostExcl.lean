module

public import MinorDecomp.Nest.LetterCrossHostPasteDisj
import MinorDecomp.Wram.FastArithHook

/-!
# Exclusions from `sph.ports` (`Vout`) and `sph.coreV` for the crosscap host (Lemma 10.7)

Continuing from `LetterCrossHostPasteDisj`, this file proves that the far maps, the far cells, and
the near cells miss `sph.ports` (hence `Vout`), and meet `sph.coreV` only on `sph.topList`.
-/

namespace MinorDecomp

@[expose] public section

namespace LetterCrossHostInput

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterCrossHostInput S Z Vout Eout sph)

/-- No vertex of `I.ft` lies in `sph.coreV`. -/
theorem mem_ft_not_coreV {v : ℕ} (hv : v ∈ I.ft) : v ∉ sph.coreV := by
  have hvD : v ∉ (sph.D (BandSphere.top n)).verts := I.ft_top v hv
  have hmem_fOut : some v ∈ sph.M.faceLabs sph.fOut := by
    obtain ⟨r, hr | hr⟩ := I.ft_labs
    · rw [hr]; exact List.mem_map.mpr ⟨v, List.mem_rotate.mpr hv, rfl⟩
    · rw [hr]; exact List.mem_map.mpr ⟨v, List.mem_reverse.mpr (List.mem_rotate.mpr hv), rfl⟩
  obtain ⟨z, hzf, hlz⟩ := exists_flag_of_mem_faceLabs hmem_fOut
  have hz_out : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut z :=
    bs_symm (bs_of_sameFace hzf)
  intro hcore
  rcases sph.coreV_sub_insideV hcore with ⟨w, hw_in, hlw⟩ | ⟨k, hk_in, hvk⟩ | hD
  · exact sph.not_both (BandSphere.top n) hw_in
      (bs_trans (sph.side_of_lab hlw hlz hvD) hz_out)
  · obtain ⟨w, hw, hlw⟩ := bs_port_flag (sph.refs k)
      (sph.cell_np _ (List.getElem_mem k.2) v hvk ⟨z, hlz⟩)
    exact sph.not_both (BandSphere.top n) (bs_trans (bs_symm (bs_of_sameFace hw)) hk_in)
      (bs_trans (sph.side_of_lab hlw hlz hvD) hz_out)
  · exact hvD hD

private theorem ports_not_inX_inY {v : ℕ} (hv : v ∈ sph.ports) :
    v ∉ I.inX ∧ v ∉ I.inY := by
  have hp := I.ports_src v hv
  have hndA : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  rw [I.Ωa_eq] at hndA
  have hndR := I.Ωr_nd
  rw [I.Ωr_eq] at hndR
  have hdisj : ∀ (A B : List ℕ), (A ++ B).Nodup → ∀ x ∈ A, x ∉ B := fun A B h x hxA hxB =>
    (List.nodup_append.mp h).2.2 x hxA x hxB rfl
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  have h_not_inX : v ∉ I.inX := by
    intro hx
    have hndA1 : (([I.x1] ++ I.inX) ++ ([I.xR] ++ I.G1 ++ [I.y1] ++ I.inY.reverse ++ [I.yR] ++ I.G2)).Nodup := by
      simpa [List.append_assoc] using hndA
    have hndR1 : (([I.x1] ++ I.inX) ++ ([I.xR] ++ I.inR ++ [I.yR] ++ I.inY ++ [I.y1] ++ I.inL)).Nodup := by
      simpa [List.append_assoc] using hndR
    rcases hp with ((((rfl | rfl | rfl | rfl) | hG1) | hG2) | hR) | hL
    · exact (List.nodup_cons.mp hndA).1 (by simp [hx])
    · exact hdisj _ _ hndA1 I.xR (by simp [hx]) (by simp)
    · exact hdisj _ _ hndA1 I.y1 (by simp [hx]) (by simp)
    · exact hdisj _ _ hndA1 I.yR (by simp [hx]) (by simp)
    · exact hdisj _ _ hndA1 v (by simp [hx]) (by simp [hG1])
    · exact hdisj _ _ hndA1 v (by simp [hx]) (by simp [hG2])
    · exact hdisj _ _ hndR1 v (by simp [hx]) (by simp [hR])
    · exact hdisj _ _ hndR1 v (by simp [hx]) (by simp [hL])
  have h_not_inY : v ∉ I.inY := by
    intro hy
    have hndR1 : (([I.x1] ++ I.inX ++ [I.xR] ++ I.inR ++ [I.yR]) ++ (I.inY ++ [I.y1] ++ I.inL)).Nodup := by
      simpa [List.append_assoc] using hndR
    have hndR2 : (([I.x1] ++ I.inX ++ [I.xR] ++ I.inR ++ [I.yR] ++ I.inY) ++ ([I.y1] ++ I.inL)).Nodup := by
      simpa [List.append_assoc] using hndR
    have hndA1 : (([I.x1] ++ I.inX ++ [I.xR] ++ I.G1 ++ [I.y1]) ++ (I.inY.reverse ++ [I.yR] ++ I.G2)).Nodup := by
      simpa [List.append_assoc] using hndA
    have hndA2 : (([I.x1] ++ I.inX ++ [I.xR] ++ I.G1 ++ [I.y1] ++ I.inY.reverse) ++ ([I.yR] ++ I.G2)).Nodup := by
      simpa [List.append_assoc] using hndA
    rcases hp with ((((rfl | rfl | rfl | rfl) | hG1) | hG2) | hR) | hL
    · exact (List.nodup_cons.mp hndR).1 (by simp [hy])
    · exact hdisj _ _ hndR1 I.xR (by simp) (by simp [hy])
    · exact hdisj _ _ hndR2 I.y1 (by simp [hy]) (by simp)
    · exact hdisj _ _ hndR1 I.yR (by simp) (by simp [hy])
    · exact hdisj _ _ hndA1 v (by simp [hG1]) (by simp [hy])
    · exact hdisj _ _ hndA2 v (by simp [hy]) (by simp [hG2])
    · exact hdisj _ _ hndR1 v (by simp [hR]) (by simp [hy])
    · exact hdisj _ _ hndR2 v (by simp [hy]) (by simp [hL])
  exact ⟨h_not_inX, h_not_inY⟩

private theorem mem_farA_ν_in_Ωa_imp_inX_or_inY {v : ℕ} (hv : v ∈ I.farA.ν) (hΩ : v ∈ I.Ωa) :
    v ∈ I.inX ∨ v ∈ I.inY := by
  rw [I.farA_ν_eq] at hv
  simp only [List.mem_append] at hv
  rcases hv with ((h | h) | h) | h
  · rw [Xb, letterSeg_pad I.Xb_nd I.W2_ends.1 I.W1_ends.2,
      mem_letterSeg_iff I.Ωr_sub_inX_nd I.W2_ends.1 I.W1_ends.2] at h
    exact Or.inl h.1
  · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp (List.dropLast_subset _ h))
    by_cases hk0 : k = 0
    · subst hk0; rw [I.W1.hfirst] at hkeq; change I.W1.startLab = v at hkeq; subst hkeq; exact Or.inr I.W1_ends.1
    by_cases hkl : k = I.W1.Φ.length
    · subst hkl; rw [I.W1.hlast] at hkeq; change I.W1.endLab = v at hkeq; subst hkeq; exact Or.inl I.W1_ends.2
    · exact absurd (hkeq.symm ▸ hΩ) (I.W1.hinner k (by wr_omega) (by have := I.W1.hlen; wr_omega))
  · rw [Yb, letterSeg_pad I.Yb_nd I.W1_ends.1 I.W2_ends.2,
      mem_letterSeg_iff I.Ωr_sub_inY_nd I.W1_ends.1 I.W2_ends.2] at h
    exact Or.inr h.1
  · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp (List.dropLast_subset _ h))
    by_cases hk0 : k = 0
    · subst hk0; rw [I.W2.hfirst] at hkeq; change I.W2.startLab = v at hkeq; subst hkeq; exact Or.inl I.W2_ends.1
    by_cases hkl : k = I.W2.Φ.length
    · subst hkl; rw [I.W2.hlast] at hkeq; change I.W2.endLab = v at hkeq; subst hkeq; exact Or.inr I.W2_ends.2
    · exact absurd (hkeq.symm ▸ hΩ) (I.W2.hinner k (by wr_omega) (by have := I.W2.hlen; wr_omega))

private theorem mem_farR_ν_in_Ωr_imp_inX_or_inY {v : ℕ} (hv : v ∈ I.farR.ν) (hΩ : v ∈ I.Ωr) :
    v ∈ I.inX ∨ v ∈ I.inY := by
  rw [I.farR_ν_eq] at hv
  simp only [List.mem_append] at hv
  rcases hv with ((h | h) | h) | h
  · rw [Xb, letterSeg_pad I.Xb_nd I.S1_ends.1 I.S2_ends.2,
      mem_letterSeg_iff I.Ωr_sub_inX_nd I.S1_ends.1 I.S2_ends.2] at h
    exact Or.inl h.1
  · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp (List.dropLast_subset _ h))
    by_cases hk0 : k = 0
    · subst hk0; rw [I.S2.hfirst] at hkeq; change I.S2.startLab = v at hkeq; subst hkeq; exact Or.inr I.S2_ends.1
    by_cases hkl : k = I.S2.Φ.length
    · subst hkl; rw [I.S2.hlast] at hkeq; change I.S2.endLab = v at hkeq; subst hkeq; exact Or.inl I.S2_ends.2
    · exact absurd (hkeq.symm ▸ hΩ) (I.S2.hinner k (by wr_omega) (by have := I.S2.hlen; wr_omega))
  · rw [Yb, letterSeg_pad I.Yb_nd I.S2_ends.1 I.S1_ends.2,
      mem_letterSeg_iff I.Ωr_sub_inY_nd I.S2_ends.1 I.S1_ends.2] at h
    exact Or.inr h.1
  · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp (List.dropLast_subset _ h))
    by_cases hk0 : k = 0
    · subst hk0; rw [I.S1.hfirst] at hkeq; change I.S1.startLab = v at hkeq; subst hkeq; exact Or.inl I.S1_ends.1
    by_cases hkl : k = I.S1.Φ.length
    · subst hkl; rw [I.S1.hlast] at hkeq; change I.S1.endLab = v at hkeq; subst hkeq; exact Or.inr I.S1_ends.2
    · exact absurd (hkeq.symm ▸ hΩ) (I.S1.hinner k (by wr_omega) (by have := I.S1.hlen; wr_omega))

private theorem not_inRL_of_banks {v : ℕ} (hb : v ∈ I.Xb ++ I.Yb) : v ∉ I.inR ∧ v ∉ I.inL := by
  have hndR := I.Ωr_nd
  rw [I.Ωr_eq] at hndR
  have hdisj : ∀ (A B : List ℕ), (A ++ B).Nodup → ∀ x ∈ A, x ∉ B := fun A B h x hxA hxB =>
    (List.nodup_append.mp h).2.2 x hxA x hxB rfl
  constructor
  · intro hR
    have hperm : (([I.x1] ++ I.inX ++ [I.xR] ++ [I.yR] ++ I.inY ++ [I.y1]) ++ (I.inR ++ I.inL)).Perm
        ([I.x1] ++ I.inX ++ [I.xR] ++ I.inR ++ [I.yR] ++ I.inY ++ [I.y1] ++ I.inL) := by
      have h1 := List.perm_append_comm (l₁ := [I.yR] ++ I.inY ++ [I.y1]) (l₂ := I.inR)
      simpa [List.append_assoc] using (h1.append_left ([I.x1] ++ I.inX ++ [I.xR])).append_right I.inL
    exact hdisj _ _ (hperm.nodup_iff.mpr hndR) v (by simpa [Xb, Yb, List.append_assoc] using hb) (by simp [hR])
  · intro hL
    have hnd1 : (([I.x1] ++ I.inX ++ [I.xR] ++ I.inR ++ [I.yR] ++ I.inY ++ [I.y1]) ++ I.inL).Nodup := by
      simpa [List.append_assoc] using hndR
    exact hdisj _ _ hnd1 v (by simp only [Xb, Yb, List.mem_append, List.mem_singleton] at hb ⊢; tauto) hL

private theorem not_G12_of_banks {v : ℕ} (hb : v ∈ I.Xb ++ I.Yb) : v ∉ I.G1 ∧ v ∉ I.G2 := by
  have hndA : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  rw [I.Ωa_eq] at hndA
  have hdisj : ∀ (A B : List ℕ), (A ++ B).Nodup → ∀ x ∈ A, x ∉ B := fun A B h x hxA hxB =>
    (List.nodup_append.mp h).2.2 x hxA x hxB rfl
  constructor
  · intro hG1
    have hperm : (([I.x1] ++ I.inX ++ [I.xR] ++ [I.y1] ++ I.inY.reverse ++ [I.yR]) ++ (I.G1 ++ I.G2)).Perm
        ([I.x1] ++ I.inX ++ [I.xR] ++ I.G1 ++ [I.y1] ++ I.inY.reverse ++ [I.yR] ++ I.G2) := by
      have h1 := List.perm_append_comm (l₁ := [I.y1] ++ I.inY.reverse ++ [I.yR]) (l₂ := I.G1)
      simpa [List.append_assoc] using (h1.append_left ([I.x1] ++ I.inX ++ [I.xR])).append_right I.G2
    exact hdisj _ _ (hperm.nodup_iff.mpr hndA) v
      (by simp only [Xb, Yb, List.mem_append, List.mem_singleton, List.mem_reverse] at hb ⊢; tauto)
      (by simp [hG1])
  · intro hG2
    have hnd1 : (([I.x1] ++ I.inX ++ [I.xR] ++ I.G1 ++ [I.y1] ++ I.inY.reverse ++ [I.yR]) ++ I.G2).Nodup := by
      simpa [List.append_assoc] using hndA
    exact hdisj _ _ hnd1 v
      (by simp only [Xb, Yb, List.mem_append, List.mem_singleton, List.mem_reverse] at hb ⊢; tauto) hG2

private theorem ports_cases {v : ℕ} (hv : v ∈ sph.ports) :
    (v ∈ I.Ωa ∧ v ∉ I.inX ∧ v ∉ I.inY) ∨ (v ∈ I.inR ∨ v ∈ I.inL) := by
  have hp := I.ports_src v hv
  have hxy := I.ports_not_inX_inY hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((rfl | rfl | rfl | rfl) | hG1) | hG2) | hR) | hL
  · exact Or.inl ⟨by rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]; simp, hxy.1, hxy.2⟩
  · exact Or.inl ⟨by rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]; simp, hxy.1, hxy.2⟩
  · exact Or.inl ⟨by rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]; simp, hxy.1, hxy.2⟩
  · exact Or.inl ⟨by rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]; simp, hxy.1, hxy.2⟩
  · exact Or.inl ⟨by rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]; simp [hG1], hxy.1, hxy.2⟩
  · exact Or.inl ⟨by rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]; simp [hG2], hxy.1, hxy.2⟩
  · exact Or.inr (Or.inl hR)
  · exact Or.inr (Or.inr hL)

private theorem ports_cases_R {v : ℕ} (hv : v ∈ sph.ports) :
    (v ∈ I.Ωr ∧ v ∉ I.inX ∧ v ∉ I.inY) ∨ (v ∈ I.G1 ∨ v ∈ I.G2) := by
  have hp := I.ports_src v hv
  have hxy := I.ports_not_inX_inY hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((rfl | rfl | rfl | rfl) | hG1) | hG2) | hR) | hL
  · exact Or.inl ⟨by rw [I.Ωr_eq]; simp, hxy.1, hxy.2⟩
  · exact Or.inl ⟨by rw [I.Ωr_eq]; simp, hxy.1, hxy.2⟩
  · exact Or.inl ⟨by rw [I.Ωr_eq]; simp, hxy.1, hxy.2⟩
  · exact Or.inl ⟨by rw [I.Ωr_eq]; simp, hxy.1, hxy.2⟩
  · exact Or.inr (Or.inl hG1)
  · exact Or.inr (Or.inr hG2)
  · exact Or.inl ⟨by rw [I.Ωr_eq]; simp [hR], hxy.1, hxy.2⟩
  · exact Or.inl ⟨by rw [I.Ωr_eq]; simp [hL], hxy.1, hxy.2⟩

theorem not_farA_isNode_of_ports {v : ℕ} (hv : v ∈ sph.ports) : ¬ I.farA.farMap.IsNode v := by
  intro hA
  rcases I.ports_cases hv with ⟨hΩa, hnx, hny⟩ | hRL
  · have hν : v ∈ I.farA.ν := by
      by_contra hn; exact I.farA.not_farMap_isNode_of_mem_Ω hΩa hn hA
    rcases I.mem_farA_ν_in_Ωa_imp_inX_or_inY hν hΩa with hx | hy
    · exact hnx hx
    · exact hny hy
  · have hΩr : v ∈ I.Ωr := by rw [I.Ωr_eq]; rcases hRL with h | h <;> simp [h]
    have hsh : v ∈ I.Xb ++ I.Yb := by
      simpa [Xb, Yb, List.append_assoc] using
        I.shared v (Or.inl (I.farA.farMap_isNode_imp hA)) (Or.inl (I.isNode_Mr_of_mem_Ωr hΩr))
    rcases hRL with h | h
    · exact (I.not_inRL_of_banks hsh).1 h
    · exact (I.not_inRL_of_banks hsh).2 h

theorem not_farR_isNode_of_ports {v : ℕ} (hv : v ∈ sph.ports) : ¬ I.farR.farMap.IsNode v := by
  intro hR
  rcases I.ports_cases_R hv with ⟨hΩr, hnx, hny⟩ | hG
  · have hν : v ∈ I.farR.ν := by
      by_contra hn; exact I.farR.not_farMap_isNode_of_mem_Ω hΩr hn hR
    rcases I.mem_farR_ν_in_Ωr_imp_inX_or_inY hν hΩr with hx | hy
    · exact hnx hx
    · exact hny hy
  · have hΩa : v ∈ I.Ωa := by rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]; rcases hG with h | h <;> simp [h]
    have hsh : v ∈ I.Xb ++ I.Yb := by
      simpa [Xb, Yb, List.append_assoc] using
        I.shared v (Or.inl (I.isNode_Ma_of_mem_Ωa hΩa)) (Or.inl (I.farR.farMap_isNode_imp hR))
    rcases hG with h | h
    · exact (I.not_G12_of_banks hsh).1 h
    · exact (I.not_G12_of_banks hsh).2 h

/-- A terminal of a non-kept cell of `I.Ma` is a node of `I.farA.farMap`. -/
theorem farA_isNode_of_port {k : Fin I.Ma.cells.length} (hk : ¬ I.IsKeptA k) {v : ℕ}
    (hv : v ∈ I.Ma.cells[k].ports) : I.farA.farMap.IsNode v := by
  have hcl := I.farA.cell_classify (I.Ma.refs k) (I.Ma.cell_nd _ (List.getElem_mem k.2)).1
    (I.Ma_off.1 k).1 (I.Ma_off.1 k).2.1
  have hfar : onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceA ∨
      onChosenSide I.Ma.M.toMap I.farA.C I.farA.side (I.Ma.refs k).faceB := by
    rcases hcl with h1 | h2 | h3
    · exact absurd (Or.inl h1) hk
    · exact absurd (Or.inr h2) hk
    · exact h3
  rcases hfar with hA | hB
  · obtain ⟨z, hz, hlz⟩ := (I.Ma.refs k).port_in_faceA v hv
    exact (NodeMap.splitSide_isNode_iff I.farA.hM I.farA.hχ I.farA.isCycle v).mpr
      ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hA), hlz⟩
  · obtain ⟨z, hz, hlz⟩ := (I.Ma.refs k).port_in_faceB v hv
    exact (NodeMap.splitSide_isNode_iff I.farA.hM I.farA.hχ I.farA.isCycle v).mpr
      ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hB), hlz⟩

/-- A terminal of a non-kept cell of `I.Mr` is a node of `I.farR.farMap`. -/
theorem farR_isNode_of_port {k : Fin I.Mr.cells.length} (hk : ¬ I.IsKeptR k) {v : ℕ}
    (hv : v ∈ I.Mr.cells[k].ports) : I.farR.farMap.IsNode v := by
  have hcl := I.farR.cell_classify (I.Mr.refs k) (I.Mr.cell_nd _ (List.getElem_mem k.2)).1
    (I.Mr_off k).1 (I.Mr_off k).2.1
  have hfar : onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceA ∨
      onChosenSide I.Mr.M.toMap I.farR.C I.farR.side (I.Mr.refs k).faceB := by
    rcases hcl with h2 | h1 | h3
    · exact absurd (Or.inr h2) hk
    · exact absurd (Or.inl h1) hk
    · exact h3
  rcases hfar with hA | hB
  · obtain ⟨z, hz, hlz⟩ := (I.Mr.refs k).port_in_faceA v hv
    exact (NodeMap.splitSide_isNode_iff I.farR.hM I.farR.hχ I.farR.isCycle v).mpr
      ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hA), hlz⟩
  · obtain ⟨z, hz, hlz⟩ := (I.Mr.refs k).port_in_faceB v hv
    exact (NodeMap.splitSide_isNode_iff I.farR.hM I.farR.hχ I.farR.isCycle v).mpr
      ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hB), hlz⟩

theorem not_farA_cell_of_ports {k : Fin I.Ma.cells.length} (hk : ¬ I.IsKeptA k) {v : ℕ}
    (hvk : v ∈ I.Ma.cells[k].verts) : v ∉ sph.ports := by
  intro hv
  rcases I.ports_cases hv with ⟨hΩa, _, _⟩ | hRL
  · have hport := I.Ma.cell_np _ (List.getElem_mem k.2) v hvk (I.isNode_Ma_of_mem_Ωa hΩa)
    exact I.not_farA_isNode_of_ports hv (I.farA_isNode_of_port hk hport)
  · have hΩr : v ∈ I.Ωr := by rw [I.Ωr_eq]; rcases hRL with h | h <;> simp [h]
    have hsh : v ∈ I.Xb ++ I.Yb := by
      simpa [Xb, Yb, List.append_assoc] using
        I.shared v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inl (I.isNode_Mr_of_mem_Ωr hΩr))
    rcases hRL with h | h
    · exact (I.not_inRL_of_banks hsh).1 h
    · exact (I.not_inRL_of_banks hsh).2 h

theorem not_farR_cell_of_ports {k : Fin I.Mr.cells.length} (hk : ¬ I.IsKeptR k) {v : ℕ}
    (hvk : v ∈ I.Mr.cells[k].verts) : v ∉ sph.ports := by
  intro hv
  rcases I.ports_cases_R hv with ⟨hΩr, _, _⟩ | hG
  · have hport := I.Mr.cell_np _ (List.getElem_mem k.2) v hvk (I.isNode_Mr_of_mem_Ωr hΩr)
    exact I.not_farR_isNode_of_ports hv (I.farR_isNode_of_port hk hport)
  · have hΩa : v ∈ I.Ωa := by rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]; rcases hG with h | h <;> simp [h]
    have hsh : v ∈ I.Xb ++ I.Yb := by
      simpa [Xb, Yb, List.append_assoc] using
        I.shared v (Or.inl (I.isNode_Ma_of_mem_Ωa hΩa)) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
    rcases hG with h | h
    · exact (I.not_G12_of_banks hsh).1 h
    · exact (I.not_G12_of_banks hsh).2 h

theorem not_near_cell_of_ports {t : Fin sph.cells.length}
    (ht : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA)
    {v : ℕ} (hvt : v ∈ sph.cells[t].verts) : v ∉ sph.ports := by
  intro hv
  have hin := sph.insideV_mono (BandSphere.le_top ⟨0, by wr_omega⟩) (sph.ports_insideV hv)
  have hoff := sph.ports_off_D hv (BandSphere.top n)
  exact sph.not_both (BandSphere.top n) (sph.face_side hin hoff hvt) ht

theorem farA_isNode_not_coreV {v : ℕ} (hv : I.farA.farMap.IsNode v) : v ∉ sph.coreV := by
  intro hcore
  have hfrom_sph : sph.M.IsNode v → False := fun hsph =>
    I.mem_ft_not_coreV (I.mem_fOpenLabs_iff.mp (I.paste3_disj (Or.inr (Or.inl hv)) hsph)) hcore
  rcases hcore with ⟨z, _, hlz⟩ | ⟨t, _, hvt⟩
  · exact hfrom_sph ⟨z, hlz⟩
  · rcases I.sph_cell_src t with ⟨k', _, hcell⟩ | ⟨k', _, hcell⟩
    · rw [hcell] at hvt
      have hport : v ∈ sph.cells[t].ports := by
        rw [hcell]; exact I.Ma.cell_np _ (List.getElem_mem k'.2) v hvt (I.farA.farMap_isNode_imp hv)
      obtain ⟨w, _, hlw⟩ := bs_port_flag (sph.refs t) hport
      exact hfrom_sph ⟨w, hlw⟩
    · rw [hcell] at hvt
      have hsh : v ∈ I.Xb ++ I.Yb := by
        simpa [Xb, Yb, List.append_assoc] using
          I.shared v (Or.inl (I.farA.farMap_isNode_imp hv)) (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩)
      have hport : v ∈ sph.cells[t].ports := by
        rw [hcell]; exact I.Mr.cell_np _ (List.getElem_mem k'.2) v hvt (I.isNode_Mr_of_mem_Ωr (I.mem_Ωr_of_banks hsh))
      obtain ⟨w, _, hlw⟩ := bs_port_flag (sph.refs t) hport
      exact hfrom_sph ⟨w, hlw⟩

theorem farR_isNode_not_coreV {v : ℕ} (hv : I.farR.farMap.IsNode v) : v ∉ sph.coreV := by
  intro hcore
  have hfrom_sph : sph.M.IsNode v → False := fun hsph =>
    I.mem_ft_not_coreV (I.mem_fOpenLabs_iff.mp (I.paste3_disj (Or.inr (Or.inr hv)) hsph)) hcore
  rcases hcore with ⟨z, _, hlz⟩ | ⟨t, _, hvt⟩
  · exact hfrom_sph ⟨z, hlz⟩
  · rcases I.sph_cell_src t with ⟨k', _, hcell⟩ | ⟨k', _, hcell⟩
    · rw [hcell] at hvt
      have hsh : v ∈ I.Xb ++ I.Yb := by
        simpa [Xb, Yb, List.append_assoc] using
          I.shared v (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩) (Or.inl (I.farR.farMap_isNode_imp hv))
      have hport : v ∈ sph.cells[t].ports := by
        rw [hcell]; exact I.Ma.cell_np _ (List.getElem_mem k'.2) v hvt (I.isNode_Ma_of_mem_Ωa (I.mem_Ωa_of_banks hsh))
      obtain ⟨w, _, hlw⟩ := bs_port_flag (sph.refs t) hport
      exact hfrom_sph ⟨w, hlw⟩
    · rw [hcell] at hvt
      have hport : v ∈ sph.cells[t].ports := by
        rw [hcell]; exact I.Mr.cell_np _ (List.getElem_mem k'.2) v hvt (I.farR.farMap_isNode_imp hv)
      obtain ⟨w, _, hlw⟩ := bs_port_flag (sph.refs t) hport
      exact hfrom_sph ⟨w, hlw⟩

theorem farA_cell_not_coreV {k : Fin I.Ma.cells.length} (hk : ¬ I.IsKeptA k) {v : ℕ}
    (hvk : v ∈ I.Ma.cells[k].verts) : v ∉ sph.coreV := by
  intro hcore
  have hfrom_Ma : I.Ma.M.IsNode v → False := fun hMa =>
    I.farA_isNode_not_coreV (I.farA_isNode_of_port hk (I.Ma.cell_np _ (List.getElem_mem k.2) v hvk hMa)) hcore
  rcases hcore with ⟨z, _, hlz⟩ | ⟨t, _, hvt⟩
  · rcases I.sph_isNode_imp ⟨z, hlz⟩ with hW1 | hS1 | hW2 | hS2
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W1.hM I.W1.hχ I.W1.isCycle v).mp hW1
      exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.S1.hM I.S1.hχ I.S1.isCycle v).mp hS1
      have hsh : v ∈ I.Xb ++ I.Yb := by
        simpa [Xb, Yb, List.append_assoc] using I.shared v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inl ⟨w, hlw⟩)
      exact hfrom_Ma (I.isNode_Ma_of_mem_Ωa (I.mem_Ωa_of_banks hsh))
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W2.hM I.W2.hχ I.W2.isCycle v).mp hW2
      exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.S2.hM I.S2.hχ I.S2.isCycle v).mp hS2
      have hsh : v ∈ I.Xb ++ I.Yb := by
        simpa [Xb, Yb, List.append_assoc] using I.shared v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inl ⟨w, hlw⟩)
      exact hfrom_Ma (I.isNode_Ma_of_mem_Ωa (I.mem_Ωa_of_banks hsh))
  · rcases I.sph_cell_src t with ⟨k', hk', hcell⟩ | ⟨k', _, hcell⟩
    · rw [hcell] at hvt
      have hne : k ≠ k' := fun h => hk (h ▸ hk')
      exact hfrom_Ma (I.Ma.cell_sh k k' hne v hvk hvt)
    · rw [hcell] at hvt
      have hsh : v ∈ I.Xb ++ I.Yb := by
        simpa [Xb, Yb, List.append_assoc] using
          I.shared v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩)
      exact hfrom_Ma (I.isNode_Ma_of_mem_Ωa (I.mem_Ωa_of_banks hsh))

theorem farR_cell_not_coreV {k : Fin I.Mr.cells.length} (hk : ¬ I.IsKeptR k) {v : ℕ}
    (hvk : v ∈ I.Mr.cells[k].verts) : v ∉ sph.coreV := by
  intro hcore
  have hfrom_Mr : I.Mr.M.IsNode v → False := fun hMr =>
    I.farR_isNode_not_coreV (I.farR_isNode_of_port hk (I.Mr.cell_np _ (List.getElem_mem k.2) v hvk hMr)) hcore
  rcases hcore with ⟨z, _, hlz⟩ | ⟨t, _, hvt⟩
  · rcases I.sph_isNode_imp ⟨z, hlz⟩ with hW1 | hS1 | hW2 | hS2
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W1.hM I.W1.hχ I.W1.isCycle v).mp hW1
      have hsh : v ∈ I.Xb ++ I.Yb := by
        simpa [Xb, Yb, List.append_assoc] using I.shared v (Or.inl ⟨w, hlw⟩) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
      exact hfrom_Mr (I.isNode_Mr_of_mem_Ωr (I.mem_Ωr_of_banks hsh))
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.S1.hM I.S1.hχ I.S1.isCycle v).mp hS1
      exact hfrom_Mr ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W2.hM I.W2.hχ I.W2.isCycle v).mp hW2
      have hsh : v ∈ I.Xb ++ I.Yb := by
        simpa [Xb, Yb, List.append_assoc] using I.shared v (Or.inl ⟨w, hlw⟩) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
      exact hfrom_Mr (I.isNode_Mr_of_mem_Ωr (I.mem_Ωr_of_banks hsh))
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.S2.hM I.S2.hχ I.S2.isCycle v).mp hS2
      exact hfrom_Mr ⟨w, hlw⟩
  · rcases I.sph_cell_src t with ⟨k', _, hcell⟩ | ⟨k', hk', hcell⟩
    · rw [hcell] at hvt
      have hsh : v ∈ I.Xb ++ I.Yb := by
        simpa [Xb, Yb, List.append_assoc] using
          I.shared v (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
      exact hfrom_Mr (I.isNode_Mr_of_mem_Ωr (I.mem_Ωr_of_banks hsh))
    · rw [hcell] at hvt
      have hne : k ≠ k' := fun h => hk (h ▸ hk')
      exact hfrom_Mr (I.Mr.cell_sh k k' hne v hvk hvt)

theorem near_cell_coreV_imp_topList {t : Fin sph.cells.length}
    (ht : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA)
    {v : ℕ} (hvt : v ∈ sph.cells[t].verts) (hcore : v ∈ sph.coreV) : v ∈ sph.topList := by
  by_cases hvD : v ∈ (sph.D (BandSphere.top n)).verts
  · have hnode : sph.M.IsNode v := by
      rcases hcore with ⟨z, _, hlz⟩ | ⟨t', ht', hvt'⟩
      · exact ⟨z, hlz⟩
      · have hne : t' ≠ t := fun h => sph.not_both (BandSphere.top n) (h ▸ ht') ht
        exact sph.cell_sh t' t hne v hvt' hvt
    obtain ⟨c, hc, hlc⟩ := (sph.Γ_nodes (BandSphere.top n) v).mpr ⟨hvD, hnode⟩
    exact List.mem_map.mpr ⟨c, hc, by rw [hlc]; rfl⟩
  · exact absurd (sph.face_side (sph.coreV_sub_insideV hcore) hvD hvt)
      (fun hin => sph.not_both (BandSphere.top n) hin ht)

end LetterCrossHostInput

end

end MinorDecomp

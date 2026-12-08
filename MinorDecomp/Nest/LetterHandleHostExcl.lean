module

public import MinorDecomp.Nest.LetterHandleHostPasteDisj
import MinorDecomp.Nest.LetterCrossHostNodes
import MinorDecomp.Wram.FastArithHook

/-!
# Exclusions from `sph.ports` (`Vout`) and `sph.coreV` for the handle host (Lemma 10.7)

Continuing from `LetterHandleHostPasteDisj`, this file proves that the three far maps (`farA`,
`farRA`, `farRB`), their far cells, and the near cells miss `sph.ports` (hence `Vout`), and meet
`sph.coreV` only on `sph.topList`.
-/

namespace MinorDecomp.HandleHost

@[expose] public section

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterHandleHostInput S Z Vout Eout sph)

/-- No vertex of `ft I` lies in `sph.coreV`. -/
theorem mem_ft_not_coreV {v : ℕ} (hv : v ∈ ft I) : v ∉ sph.coreV := by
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

/-! ## Disjointness helpers between boundaries, gaps, and rectangle sides -/

private theorem disj_of_split {L A B : List ℕ} (hnd : L.Nodup) (heq : L = A ++ B)
    (x : ℕ) (hxA : x ∈ A) (hxB : x ∈ B) : False := by
  rw [heq] at hnd; exact (List.nodup_append.mp hnd).2.2 x hxA x hxB rfl

private theorem not_inRLA_of_banksA {v : ℕ} (hb : v ∈ XbA I ++ YbA I) :
    v ∉ I.inRA ∧ v ∉ I.inLA := by
  constructor
  · intro hR
    rcases List.mem_append.mp hb with h | h
    · exact disj_of_split I.ΩA_nd (A := XbA I) (B := I.inRA ++ YbA I ++ I.inLA)
        (by rw [I.ΩA_eq]; simp [XbA, YbA, List.append_assoc]) v h (by simp [hR])
    · exact disj_of_split I.ΩA_nd (A := XbA I ++ I.inRA) (B := YbA I ++ I.inLA)
        (by rw [I.ΩA_eq]; simp [XbA, YbA, List.append_assoc]) v (by simp [hR]) (by simp [h])
  · intro hL
    have hL' : v ∈ XbA I ++ I.inRA ++ YbA I := by
      rcases List.mem_append.mp hb with h | h <;> simp [h]
    exact disj_of_split I.ΩA_nd (A := XbA I ++ I.inRA ++ YbA I) (B := I.inLA)
      (by rw [I.ΩA_eq]; simp [XbA, YbA, List.append_assoc]) v hL' hL

private theorem not_inRLB_of_banksB {v : ℕ} (hb : v ∈ XbB I ++ YbB I) :
    v ∉ I.inRB ∧ v ∉ I.inLB := by
  constructor
  · intro hR
    rcases List.mem_append.mp hb with h | h
    · exact disj_of_split I.ΩB_nd (A := XbB I) (B := I.inRB ++ YbB I ++ I.inLB)
        (by rw [I.ΩB_eq]; simp [XbB, YbB, List.append_assoc]) v h (by simp [hR])
    · exact disj_of_split I.ΩB_nd (A := XbB I ++ I.inRB) (B := YbB I ++ I.inLB)
        (by rw [I.ΩB_eq]; simp [XbB, YbB, List.append_assoc]) v (by simp [hR]) (by simp [h])
  · intro hL
    have hL' : v ∈ XbB I ++ I.inRB ++ YbB I := by
      rcases List.mem_append.mp hb with h | h <;> simp [h]
    exact disj_of_split I.ΩB_nd (A := XbB I ++ I.inRB ++ YbB I) (B := I.inLB)
      (by rw [I.ΩB_eq]; simp [XbB, YbB, List.append_assoc]) v hL' hL

private theorem not_G_of_banksA {v : ℕ} (hb : v ∈ XbA I ++ YbA I) :
    v ∉ I.G1 ++ I.G2 ++ I.G3 ++ I.G4 := by
  intro hG
  have hnd : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  simp only [List.mem_append] at hG
  rcases hG with ((h1 | h2) | h3) | h4
  · rcases List.mem_append.mp hb with h | h
    · exact disj_of_split hnd (A := XbA I)
        (B := I.G1 ++ XbB I ++ I.G2 ++ YbA I ++ I.G3 ++ YbB I ++ I.G4)
        (by rw [I.Ωa_eq]; simp [XbA, XbB, YbA, YbB, List.append_assoc]) v h (by simp [h1])
    · exact disj_of_split hnd (A := XbA I ++ I.G1 ++ XbB I ++ I.G2)
        (B := YbA I ++ I.G3 ++ YbB I ++ I.G4)
        (by rw [I.Ωa_eq]; simp [XbA, XbB, YbA, YbB, List.append_assoc]) v (by simp [h1]) (by simp [h])
  · rcases List.mem_append.mp hb with h | h
    · exact disj_of_split hnd (A := XbA I ++ I.G1 ++ XbB I)
        (B := I.G2 ++ YbA I ++ I.G3 ++ YbB I ++ I.G4)
        (by rw [I.Ωa_eq]; simp [XbA, XbB, YbA, YbB, List.append_assoc]) v (by simp [h]) (by simp [h2])
    · exact disj_of_split hnd (A := XbA I ++ I.G1 ++ XbB I ++ I.G2)
        (B := YbA I ++ I.G3 ++ YbB I ++ I.G4)
        (by rw [I.Ωa_eq]; simp [XbA, XbB, YbA, YbB, List.append_assoc]) v (by simp [h2]) (by simp [h])
  · have hL : v ∈ XbA I ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I := by
      rcases List.mem_append.mp hb with h | h <;> simp [h]
    exact disj_of_split hnd (A := XbA I ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I)
      (B := I.G3 ++ YbB I ++ I.G4)
      (by rw [I.Ωa_eq]; simp [XbA, XbB, YbA, YbB, List.append_assoc]) v hL (by simp [h3])
  · have hL : v ∈ XbA I ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I ++ I.G3 ++ YbB I := by
      rcases List.mem_append.mp hb with h | h <;> simp [h]
    exact disj_of_split hnd (A := XbA I ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I ++ I.G3 ++ YbB I)
      (B := I.G4)
      (by rw [I.Ωa_eq]; simp [XbA, XbB, YbA, YbB, List.append_assoc]) v hL h4

private theorem not_G_of_banksB {v : ℕ} (hb : v ∈ XbB I ++ YbB I) :
    v ∉ I.G1 ++ I.G2 ++ I.G3 ++ I.G4 := by
  intro hG
  have hnd : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  simp only [List.mem_append] at hG
  rcases hG with ((h1 | h2) | h3) | h4
  · have hR : v ∈ XbB I ++ I.G2 ++ YbA I ++ I.G3 ++ YbB I ++ I.G4 := by
      rcases List.mem_append.mp hb with h | h <;> simp [h]
    exact disj_of_split hnd (A := XbA I ++ I.G1)
      (B := XbB I ++ I.G2 ++ YbA I ++ I.G3 ++ YbB I ++ I.G4)
      (by rw [I.Ωa_eq]; simp [XbA, XbB, YbA, YbB, List.append_assoc]) v (by simp [h1]) hR
  · rcases List.mem_append.mp hb with h | h
    · exact disj_of_split hnd (A := XbA I ++ I.G1 ++ XbB I)
        (B := I.G2 ++ YbA I ++ I.G3 ++ YbB I ++ I.G4)
        (by rw [I.Ωa_eq]; simp [XbA, XbB, YbA, YbB, List.append_assoc]) v (by simp [h]) (by simp [h2])
    · exact disj_of_split hnd (A := XbA I ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I ++ I.G3)
        (B := YbB I ++ I.G4)
        (by rw [I.Ωa_eq]; simp [XbA, XbB, YbA, YbB, List.append_assoc]) v (by simp [h2]) (by simp [h])
  · rcases List.mem_append.mp hb with h | h
    · exact disj_of_split hnd (A := XbA I ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I)
        (B := I.G3 ++ YbB I ++ I.G4)
        (by rw [I.Ωa_eq]; simp [XbA, XbB, YbA, YbB, List.append_assoc]) v (by simp [h]) (by simp [h3])
    · exact disj_of_split hnd (A := XbA I ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I ++ I.G3)
        (B := YbB I ++ I.G4)
        (by rw [I.Ωa_eq]; simp [XbA, XbB, YbA, YbB, List.append_assoc]) v (by simp [h3]) (by simp [h])
  · have hL : v ∈ XbA I ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I ++ I.G3 ++ YbB I := by
      rcases List.mem_append.mp hb with h | h <;> simp [h]
    exact disj_of_split hnd (A := XbA I ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I ++ I.G3 ++ YbB I)
      (B := I.G4)
      (by rw [I.Ωa_eq]; simp [XbA, XbB, YbA, YbB, List.append_assoc]) v hL h4

private theorem not_inBanks_of_Ωa_ext {v : ℕ}
    (hv : v ∈ [I.x1A, I.xRA, I.y1A, I.yRA, I.x1B, I.xRB, I.y1B, I.yRB] ++ I.G1 ++ I.G2 ++ I.G3 ++ I.G4) :
    v ∉ I.inXA ∧ v ∉ I.inXB ∧ v ∉ I.inYA ∧ v ∉ I.inYB := by
  have hnd : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  have hnot : ∀ {pre mid post : List ℕ}, I.Ωa.rotate I.shift = pre ++ mid ++ post →
      v ∈ pre ++ post → v ∉ mid := fun {pre mid post} heq hpp hm => by
    rcases List.mem_append.mp hpp with h1 | h2
    · exact disj_of_split hnd (A := pre) (B := mid ++ post) (by rw [heq]; simp [List.append_assoc]) v h1 (by simp [hm])
    · exact disj_of_split hnd (A := pre ++ mid) (B := post) heq v (by simp [hm]) h2
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hnot (pre := [I.x1A])
      (post := [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++
        [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
      (by rw [I.Ωa_eq]; simp [List.append_assoc])
    rcases hv with ((((h | h) | h) | h) | h)
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals simp [h]
  · apply hnot (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B])
      (post := [I.xRB] ++ I.G2 ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++
        [I.y1B] ++ I.G4)
      (by rw [I.Ωa_eq]; simp [List.append_assoc])
    rcases hv with ((((h | h) | h) | h) | h)
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals simp [h]
  · apply hnot (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++
        I.G2 ++ [I.yRA])
      (post := [I.y1A] ++ I.G3 ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.G4)
      (by rw [I.Ωa_eq]; simp [List.append_assoc])
    rcases hv with ((((h | h) | h) | h) | h)
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals simp [h]
  · apply hnot (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++
        I.G2 ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ [I.yRB])
      (post := [I.y1B] ++ I.G4)
      (by rw [I.Ωa_eq]; simp [List.append_assoc])
    rcases hv with ((((h | h) | h) | h) | h)
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals simp [h]

private theorem not_inXA_inYA_of_ΩA_ext {v : ℕ}
    (hv : v ∈ [I.x1A, I.xRA, I.y1A, I.yRA] ++ I.inRA ++ I.inLA) :
    v ∉ I.inXA ∧ v ∉ I.inYA := by
  have hnot : ∀ {pre mid post : List ℕ}, I.ΩA = pre ++ mid ++ post →
      v ∈ pre ++ post → v ∉ mid := fun {pre mid post} heq hpp hm => by
    rcases List.mem_append.mp hpp with h1 | h2
    · exact disj_of_split I.ΩA_nd (A := pre) (B := mid ++ post) (by rw [heq]; simp [List.append_assoc]) v h1 (by simp [hm])
    · exact disj_of_split I.ΩA_nd (A := pre ++ mid) (B := post) heq v (by simp [hm]) h2
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  constructor
  · apply hnot (pre := [I.x1A]) (post := [I.xRA] ++ I.inRA ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.inLA)
      (by rw [I.ΩA_eq]; simp [List.append_assoc])
    rcases hv with (h | h) | h
    · rcases h with rfl | rfl | rfl | rfl <;> simp
    all_goals simp [h]
  · apply hnot (pre := [I.x1A] ++ I.inXA ++ [I.xRA] ++ I.inRA ++ [I.yRA])
      (post := [I.y1A] ++ I.inLA) (by rw [I.ΩA_eq]; simp [List.append_assoc])
    rcases hv with (h | h) | h
    · rcases h with rfl | rfl | rfl | rfl <;> simp
    all_goals simp [h]

private theorem not_inXB_inYB_of_ΩB_ext {v : ℕ}
    (hv : v ∈ [I.x1B, I.xRB, I.y1B, I.yRB] ++ I.inRB ++ I.inLB) :
    v ∉ I.inXB ∧ v ∉ I.inYB := by
  have hnot : ∀ {pre mid post : List ℕ}, I.ΩB = pre ++ mid ++ post →
      v ∈ pre ++ post → v ∉ mid := fun {pre mid post} heq hpp hm => by
    rcases List.mem_append.mp hpp with h1 | h2
    · exact disj_of_split I.ΩB_nd (A := pre) (B := mid ++ post) (by rw [heq]; simp [List.append_assoc]) v h1 (by simp [hm])
    · exact disj_of_split I.ΩB_nd (A := pre ++ mid) (B := post) heq v (by simp [hm]) h2
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  constructor
  · apply hnot (pre := [I.x1B]) (post := [I.xRB] ++ I.inRB ++ [I.yRB] ++ I.inYB ++ [I.y1B] ++ I.inLB)
      (by rw [I.ΩB_eq]; simp [List.append_assoc])
    rcases hv with (h | h) | h
    · rcases h with rfl | rfl | rfl | rfl <;> simp
    all_goals simp [h]
  · apply hnot (pre := [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.inRB ++ [I.yRB])
      (post := [I.y1B] ++ I.inLB) (by rw [I.ΩB_eq]; simp [List.append_assoc])
    rcases hv with (h | h) | h
    · rcases h with rfl | rfl | rfl | rfl <;> simp
    all_goals simp [h]

private theorem ports_cases_A {v : ℕ} (hv : v ∈ sph.ports) :
    (v ∈ I.Ωa ∧ v ∉ I.inXA ∧ v ∉ I.inXB ∧ v ∉ I.inYA ∧ v ∉ I.inYB) ∨
    (v ∈ I.inRA ∨ v ∈ I.inLA) ∨ (v ∈ I.inRB ∨ v ∈ I.inLB) := by
  have hp := I.ports_src v hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · have hmem : v ∈ [I.x1A, I.xRA, I.y1A, I.yRA, I.x1B, I.xRB, I.y1B, I.yRB] ++ I.G1 ++ I.G2 ++ I.G3 ++ I.G4 := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hΩ : v ∈ I.Ωa := by
      rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact Or.inl ⟨hΩ, not_inBanks_of_Ωa_ext I hmem⟩
  · have hmem : v ∈ [I.x1A, I.xRA, I.y1A, I.yRA, I.x1B, I.xRB, I.y1B, I.yRB] ++ I.G1 ++ I.G2 ++ I.G3 ++ I.G4 := by simp [h]
    exact Or.inl ⟨by rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]; simp [h], not_inBanks_of_Ωa_ext I hmem⟩
  · have hmem : v ∈ [I.x1A, I.xRA, I.y1A, I.yRA, I.x1B, I.xRB, I.y1B, I.yRB] ++ I.G1 ++ I.G2 ++ I.G3 ++ I.G4 := by simp [h]
    exact Or.inl ⟨by rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]; simp [h], not_inBanks_of_Ωa_ext I hmem⟩
  · have hmem : v ∈ [I.x1A, I.xRA, I.y1A, I.yRA, I.x1B, I.xRB, I.y1B, I.yRB] ++ I.G1 ++ I.G2 ++ I.G3 ++ I.G4 := by simp [h]
    exact Or.inl ⟨by rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]; simp [h], not_inBanks_of_Ωa_ext I hmem⟩
  · have hmem : v ∈ [I.x1A, I.xRA, I.y1A, I.yRA, I.x1B, I.xRB, I.y1B, I.yRB] ++ I.G1 ++ I.G2 ++ I.G3 ++ I.G4 := by simp [h]
    exact Or.inl ⟨by rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]; simp [h], not_inBanks_of_Ωa_ext I hmem⟩
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private theorem ports_cases_RA {v : ℕ} (hv : v ∈ sph.ports) :
    (v ∈ I.ΩA ∧ v ∉ I.inXA ∧ v ∉ I.inYA) ∨ v ∈ I.ΩB ∨ v ∈ I.G1 ++ I.G2 ++ I.G3 ++ I.G4 := by
  have hp := I.ports_src v hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by rw [I.ΩA_eq]; simp, not_inXA_inYA_of_ΩA_ext I (by simp)⟩
    · exact Or.inl ⟨by rw [I.ΩA_eq]; simp, not_inXA_inYA_of_ΩA_ext I (by simp)⟩
    · exact Or.inl ⟨by rw [I.ΩA_eq]; simp, not_inXA_inYA_of_ΩA_ext I (by simp)⟩
    · exact Or.inl ⟨by rw [I.ΩA_eq]; simp, not_inXA_inYA_of_ΩA_ext I (by simp)⟩
    · exact Or.inr (Or.inl (by rw [I.ΩB_eq]; simp))
    · exact Or.inr (Or.inl (by rw [I.ΩB_eq]; simp))
    · exact Or.inr (Or.inl (by rw [I.ΩB_eq]; simp))
    · exact Or.inr (Or.inl (by rw [I.ΩB_eq]; simp))
  · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inl ⟨by rw [I.ΩA_eq]; simp [h], not_inXA_inYA_of_ΩA_ext I (by simp [h])⟩
  · exact Or.inl ⟨by rw [I.ΩA_eq]; simp [h], not_inXA_inYA_of_ΩA_ext I (by simp [h])⟩
  · exact Or.inr (Or.inl (by rw [I.ΩB_eq]; simp [h]))
  · exact Or.inr (Or.inl (by rw [I.ΩB_eq]; simp [h]))

private theorem ports_cases_RB {v : ℕ} (hv : v ∈ sph.ports) :
    (v ∈ I.ΩB ∧ v ∉ I.inXB ∧ v ∉ I.inYB) ∨ v ∈ I.ΩA ∨ v ∈ I.G1 ++ I.G2 ++ I.G3 ++ I.G4 := by
  have hp := I.ports_src v hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (by rw [I.ΩA_eq]; simp))
    · exact Or.inr (Or.inl (by rw [I.ΩA_eq]; simp))
    · exact Or.inr (Or.inl (by rw [I.ΩA_eq]; simp))
    · exact Or.inr (Or.inl (by rw [I.ΩA_eq]; simp))
    · exact Or.inl ⟨by rw [I.ΩB_eq]; simp, not_inXB_inYB_of_ΩB_ext I (by simp)⟩
    · exact Or.inl ⟨by rw [I.ΩB_eq]; simp, not_inXB_inYB_of_ΩB_ext I (by simp)⟩
    · exact Or.inl ⟨by rw [I.ΩB_eq]; simp, not_inXB_inYB_of_ΩB_ext I (by simp)⟩
    · exact Or.inl ⟨by rw [I.ΩB_eq]; simp, not_inXB_inYB_of_ΩB_ext I (by simp)⟩
  · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inr (Or.inr (by simp [h]))
  · exact Or.inr (Or.inl (by rw [I.ΩA_eq]; simp [h]))
  · exact Or.inr (Or.inl (by rw [I.ΩA_eq]; simp [h]))
  · exact Or.inl ⟨by rw [I.ΩB_eq]; simp [h], not_inXB_inYB_of_ΩB_ext I (by simp [h])⟩
  · exact Or.inl ⟨by rw [I.ΩB_eq]; simp [h], not_inXB_inYB_of_ΩB_ext I (by simp [h])⟩

/-! ## Exclusions from `sph.ports` -/

theorem not_farA_isNode_of_ports {v : ℕ} (hv : v ∈ sph.ports) : ¬ (farA I).farMap.IsNode v := by
  intro hA
  rcases ports_cases_A I hv with ⟨hΩa, h1, h2, h3, h4⟩ | hRLA | hRLB
  · have hν : v ∈ (farA I).ν := by
      by_contra hn; exact (farA I).not_farMap_isNode_of_mem_Ω hΩa hn hA
    rcases mem_farA_ν_in_Ωa I hν hΩa with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
  · have hΩA : v ∈ I.ΩA := by rw [I.ΩA_eq]; rcases hRLA with h | h <;> simp [h]
    have hsh : v ∈ XbA I ++ YbA I := by
      simpa [XbA, YbA, List.append_assoc] using
        I.shared_A v (Or.inl ((farA I).farMap_isNode_imp hA)) (Or.inl (isNode_MA_of_mem_ΩA I hΩA))
    rcases hRLA with h | h
    · exact (not_inRLA_of_banksA I hsh).1 h
    · exact (not_inRLA_of_banksA I hsh).2 h
  · have hΩB : v ∈ I.ΩB := by rw [I.ΩB_eq]; rcases hRLB with h | h <;> simp [h]
    have hsh : v ∈ XbB I ++ YbB I := by
      simpa [XbB, YbB, List.append_assoc] using
        I.shared_B v (Or.inl ((farA I).farMap_isNode_imp hA)) (Or.inl (isNode_MB_of_mem_ΩB I hΩB))
    rcases hRLB with h | h
    · exact (not_inRLB_of_banksB I hsh).1 h
    · exact (not_inRLB_of_banksB I hsh).2 h

theorem not_farRA_isNode_of_ports {v : ℕ} (hv : v ∈ sph.ports) : ¬ (farRA I).farMap.IsNode v := by
  intro hRA
  rcases ports_cases_RA I hv with ⟨hΩA, h1, h2⟩ | hΩB | hG
  · have hν : v ∈ (farRA I).ν := by
      by_contra hn; exact (farRA I).not_farMap_isNode_of_mem_Ω hΩA hn hRA
    rcases mem_farRA_ν_in_ΩA I hν hΩA with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h1 h
    · exact h2 h
  · exact I.shared_AB v (Or.inl ((farRA I).farMap_isNode_imp hRA)) (Or.inl (isNode_MB_of_mem_ΩB I hΩB))
  · have hΩa : v ∈ I.Ωa := by
      rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
      simp only [List.mem_append] at hG
      rcases hG with ((h | h) | h) | h <;> simp [h]
    have hsh : v ∈ XbA I ++ YbA I := by
      simpa [XbA, YbA, List.append_assoc] using
        I.shared_A v (Or.inl (isNode_Ma_of_mem_Ωa I hΩa)) (Or.inl ((farRA I).farMap_isNode_imp hRA))
    exact not_G_of_banksA I hsh hG

theorem not_farRB_isNode_of_ports {v : ℕ} (hv : v ∈ sph.ports) : ¬ (farRB I).farMap.IsNode v := by
  intro hRB
  rcases ports_cases_RB I hv with ⟨hΩB, h1, h2⟩ | hΩA | hG
  · have hν : v ∈ (farRB I).ν := by
      by_contra hn; exact (farRB I).not_farMap_isNode_of_mem_Ω hΩB hn hRB
    rcases mem_farRB_ν_in_ΩB I hν hΩB with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h1 h
    · exact h2 h
  · exact I.shared_AB v (Or.inl (isNode_MA_of_mem_ΩA I hΩA)) (Or.inl ((farRB I).farMap_isNode_imp hRB))
  · have hΩa : v ∈ I.Ωa := by
      rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
      simp only [List.mem_append] at hG
      rcases hG with ((h | h) | h) | h <;> simp [h]
    have hsh : v ∈ XbB I ++ YbB I := by
      simpa [XbB, YbB, List.append_assoc] using
        I.shared_B v (Or.inl (isNode_Ma_of_mem_Ωa I hΩa)) (Or.inl ((farRB I).farMap_isNode_imp hRB))
    exact not_G_of_banksB I hsh hG

/-- A terminal of a non-kept cell of `I.Ma` is a node of `(farA I).farMap`. -/
theorem farA_isNode_of_port {k : Fin I.Ma.cells.length} (hk : ¬ IsKeptA I k) {v : ℕ}
    (hv : v ∈ I.Ma.cells[k].ports) : (farA I).farMap.IsNode v := by
  have hcl := (farA I).cell_classify (I.Ma.refs k) (I.Ma.cell_nd _ (List.getElem_mem k.2)).1
    (I.Ma_off.1 k).1 (I.Ma_off.1 k).2.1
  have hfar : onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceA ∨
      onChosenSide I.Ma.M.toMap (farA I).C (farA I).side (I.Ma.refs k).faceB := by
    rcases hcl with h1 | h2 | h3 | h4 | h5
    · exact absurd (Or.inl h1) hk
    · exact absurd (Or.inr (Or.inl h2)) hk
    · exact absurd (Or.inr (Or.inr (Or.inl h3))) hk
    · exact absurd (Or.inr (Or.inr (Or.inr h4))) hk
    · exact h5
  rcases hfar with hA | hB
  · obtain ⟨z, hz, hlz⟩ := (I.Ma.refs k).port_in_faceA v hv
    exact (NodeMap.splitSide_isNode_iff (farA I).hM (farA I).hχ (farA I).isCycle v).mpr
      ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hA), hlz⟩
  · obtain ⟨z, hz, hlz⟩ := (I.Ma.refs k).port_in_faceB v hv
    exact (NodeMap.splitSide_isNode_iff (farA I).hM (farA I).hχ (farA I).isCycle v).mpr
      ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hB), hlz⟩

/-- A terminal of a non-kept cell of `I.MA` is a node of `(farRA I).farMap`. -/
theorem farRA_isNode_of_port {k : Fin I.MA.cells.length} (hk : ¬ IsKeptRA I k) {v : ℕ}
    (hv : v ∈ I.MA.cells[k].ports) : (farRA I).farMap.IsNode v := by
  have hcl := (farRA I).cell_classify (I.MA.refs k) (I.MA.cell_nd _ (List.getElem_mem k.2)).1
    (I.MA_off k).1 (I.MA_off k).2.1
  have hfar : onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceA ∨
      onChosenSide I.MA.M.toMap (farRA I).C (farRA I).side (I.MA.refs k).faceB := by
    rcases hcl with h2 | h1 | h3
    · exact absurd (Or.inr h2) hk
    · exact absurd (Or.inl h1) hk
    · exact h3
  rcases hfar with hA | hB
  · obtain ⟨z, hz, hlz⟩ := (I.MA.refs k).port_in_faceA v hv
    exact (NodeMap.splitSide_isNode_iff (farRA I).hM (farRA I).hχ (farRA I).isCycle v).mpr
      ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hA), hlz⟩
  · obtain ⟨z, hz, hlz⟩ := (I.MA.refs k).port_in_faceB v hv
    exact (NodeMap.splitSide_isNode_iff (farRA I).hM (farRA I).hχ (farRA I).isCycle v).mpr
      ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hB), hlz⟩

/-- A terminal of a non-kept cell of `I.MB` is a node of `(farRB I).farMap`. -/
theorem farRB_isNode_of_port {k : Fin I.MB.cells.length} (hk : ¬ IsKeptRB I k) {v : ℕ}
    (hv : v ∈ I.MB.cells[k].ports) : (farRB I).farMap.IsNode v := by
  have hcl := (farRB I).cell_classify (I.MB.refs k) (I.MB.cell_nd _ (List.getElem_mem k.2)).1
    (I.MB_off k).1 (I.MB_off k).2.1
  have hfar : onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceA ∨
      onChosenSide I.MB.M.toMap (farRB I).C (farRB I).side (I.MB.refs k).faceB := by
    rcases hcl with h2 | h1 | h3
    · exact absurd (Or.inr h2) hk
    · exact absurd (Or.inl h1) hk
    · exact h3
  rcases hfar with hA | hB
  · obtain ⟨z, hz, hlz⟩ := (I.MB.refs k).port_in_faceA v hv
    exact (NodeMap.splitSide_isNode_iff (farRB I).hM (farRB I).hχ (farRB I).isCycle v).mpr
      ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hA), hlz⟩
  · obtain ⟨z, hz, hlz⟩ := (I.MB.refs k).port_in_faceB v hv
    exact (NodeMap.splitSide_isNode_iff (farRB I).hM (farRB I).hχ (farRB I).isCycle v).mpr
      ⟨z, Or.inl ((Map.onChosenSide_of_sameFace hz).mpr hB), hlz⟩

theorem not_farA_cell_of_ports {k : Fin I.Ma.cells.length} (hk : ¬ IsKeptA I k) {v : ℕ}
    (hvk : v ∈ I.Ma.cells[k].verts) : v ∉ sph.ports := by
  intro hv
  rcases ports_cases_A I hv with ⟨hΩa, _, _, _, _⟩ | hRLA | hRLB
  · have hport := I.Ma.cell_np _ (List.getElem_mem k.2) v hvk (isNode_Ma_of_mem_Ωa I hΩa)
    exact not_farA_isNode_of_ports I hv (farA_isNode_of_port I hk hport)
  · have hΩA : v ∈ I.ΩA := by rw [I.ΩA_eq]; rcases hRLA with h | h <;> simp [h]
    have hsh : v ∈ XbA I ++ YbA I := by
      simpa [XbA, YbA, List.append_assoc] using
        I.shared_A v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inl (isNode_MA_of_mem_ΩA I hΩA))
    rcases hRLA with h | h
    · exact (not_inRLA_of_banksA I hsh).1 h
    · exact (not_inRLA_of_banksA I hsh).2 h
  · have hΩB : v ∈ I.ΩB := by rw [I.ΩB_eq]; rcases hRLB with h | h <;> simp [h]
    have hsh : v ∈ XbB I ++ YbB I := by
      simpa [XbB, YbB, List.append_assoc] using
        I.shared_B v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inl (isNode_MB_of_mem_ΩB I hΩB))
    rcases hRLB with h | h
    · exact (not_inRLB_of_banksB I hsh).1 h
    · exact (not_inRLB_of_banksB I hsh).2 h

theorem not_farRA_cell_of_ports {k : Fin I.MA.cells.length} (hk : ¬ IsKeptRA I k) {v : ℕ}
    (hvk : v ∈ I.MA.cells[k].verts) : v ∉ sph.ports := by
  intro hv
  rcases ports_cases_RA I hv with ⟨hΩA, _, _⟩ | hΩB | hG
  · have hport := I.MA.cell_np _ (List.getElem_mem k.2) v hvk (isNode_MA_of_mem_ΩA I hΩA)
    exact not_farRA_isNode_of_ports I hv (farRA_isNode_of_port I hk hport)
  · exact I.shared_AB v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inl (isNode_MB_of_mem_ΩB I hΩB))
  · have hΩa : v ∈ I.Ωa := by
      rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
      simp only [List.mem_append] at hG
      rcases hG with ((h | h) | h) | h <;> simp [h]
    have hsh : v ∈ XbA I ++ YbA I := by
      simpa [XbA, YbA, List.append_assoc] using
        I.shared_A v (Or.inl (isNode_Ma_of_mem_Ωa I hΩa)) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
    exact not_G_of_banksA I hsh hG

theorem not_farRB_cell_of_ports {k : Fin I.MB.cells.length} (hk : ¬ IsKeptRB I k) {v : ℕ}
    (hvk : v ∈ I.MB.cells[k].verts) : v ∉ sph.ports := by
  intro hv
  rcases ports_cases_RB I hv with ⟨hΩB, _, _⟩ | hΩA | hG
  · have hport := I.MB.cell_np _ (List.getElem_mem k.2) v hvk (isNode_MB_of_mem_ΩB I hΩB)
    exact not_farRB_isNode_of_ports I hv (farRB_isNode_of_port I hk hport)
  · exact I.shared_AB v (Or.inl (isNode_MA_of_mem_ΩA I hΩA)) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
  · have hΩa : v ∈ I.Ωa := by
      rw [← List.mem_rotate (n := I.shift), I.Ωa_eq]
      simp only [List.mem_append] at hG
      rcases hG with ((h | h) | h) | h <;> simp [h]
    have hsh : v ∈ XbB I ++ YbB I := by
      simpa [XbB, YbB, List.append_assoc] using
        I.shared_B v (Or.inl (isNode_Ma_of_mem_Ωa I hΩa)) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
    exact not_G_of_banksB I hsh hG

theorem not_near_cell_of_ports {t : Fin sph.cells.length}
    (ht : onChosenSide sph.M.toMap (sph.Γ (BandSphere.top n)) sph.fOut (sph.refs t).faceA)
    {v : ℕ} (hvt : v ∈ sph.cells[t].verts) : v ∉ sph.ports := by
  intro hv
  have hin := sph.insideV_mono (BandSphere.le_top ⟨0, by wr_omega⟩) (sph.ports_insideV hv)
  have hoff := sph.ports_off_D hv (BandSphere.top n)
  exact sph.not_both (BandSphere.top n) (sph.face_side hin hoff hvt) ht

/-! ## Exclusions from `sph.coreV` -/

theorem farA_isNode_not_coreV {v : ℕ} (hv : (farA I).farMap.IsNode v) : v ∉ sph.coreV := by
  intro hcore
  have hfrom_sph : sph.M.IsNode v → False := fun hsph =>
    mem_ft_not_coreV I ((mem_fOpenLabs_iff I).mp (paste4_disj I (Or.inr (Or.inl hv)) hsph)) hcore
  rcases hcore with ⟨z, _, hlz⟩ | ⟨t, _, hvt⟩
  · exact hfrom_sph ⟨z, hlz⟩
  · rcases sph_cell_src I t with ⟨k', _, hcell⟩ | ⟨k', _, hcell⟩ | ⟨k', _, hcell⟩
    · rw [hcell] at hvt
      have hport : v ∈ sph.cells[t].ports := by
        rw [hcell]; exact I.Ma.cell_np _ (List.getElem_mem k'.2) v hvt ((farA I).farMap_isNode_imp hv)
      obtain ⟨w, _, hlw⟩ := bs_port_flag (sph.refs t) hport
      exact hfrom_sph ⟨w, hlw⟩
    · rw [hcell] at hvt
      have hsh : v ∈ XbA I ++ YbA I := by
        simpa [XbA, YbA, List.append_assoc] using
          I.shared_A v (Or.inl ((farA I).farMap_isNode_imp hv)) (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩)
      have hport : v ∈ sph.cells[t].ports := by
        rw [hcell]; exact I.MA.cell_np _ (List.getElem_mem k'.2) v hvt (isNode_MA_of_mem_ΩA I (mem_ΩA_of_banksA I hsh))
      obtain ⟨w, _, hlw⟩ := bs_port_flag (sph.refs t) hport
      exact hfrom_sph ⟨w, hlw⟩
    · rw [hcell] at hvt
      have hsh : v ∈ XbB I ++ YbB I := by
        simpa [XbB, YbB, List.append_assoc] using
          I.shared_B v (Or.inl ((farA I).farMap_isNode_imp hv)) (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩)
      have hport : v ∈ sph.cells[t].ports := by
        rw [hcell]; exact I.MB.cell_np _ (List.getElem_mem k'.2) v hvt (isNode_MB_of_mem_ΩB I (mem_ΩB_of_banksB I hsh))
      obtain ⟨w, _, hlw⟩ := bs_port_flag (sph.refs t) hport
      exact hfrom_sph ⟨w, hlw⟩

theorem farRA_isNode_not_coreV {v : ℕ} (hv : (farRA I).farMap.IsNode v) : v ∉ sph.coreV := by
  intro hcore
  have hfrom_sph : sph.M.IsNode v → False := fun hsph =>
    mem_ft_not_coreV I ((mem_fOpenLabs_iff I).mp (paste4_disj I (Or.inr (Or.inr (Or.inl hv))) hsph)) hcore
  rcases hcore with ⟨z, _, hlz⟩ | ⟨t, _, hvt⟩
  · exact hfrom_sph ⟨z, hlz⟩
  · rcases sph_cell_src I t with ⟨k', _, hcell⟩ | ⟨k', _, hcell⟩ | ⟨k', _, hcell⟩
    · rw [hcell] at hvt
      have hsh : v ∈ XbA I ++ YbA I := by
        simpa [XbA, YbA, List.append_assoc] using
          I.shared_A v (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩) (Or.inl ((farRA I).farMap_isNode_imp hv))
      have hport : v ∈ sph.cells[t].ports := by
        rw [hcell]; exact I.Ma.cell_np _ (List.getElem_mem k'.2) v hvt (isNode_Ma_of_mem_Ωa I (mem_Ωa_of_banksA I hsh))
      obtain ⟨w, _, hlw⟩ := bs_port_flag (sph.refs t) hport
      exact hfrom_sph ⟨w, hlw⟩
    · rw [hcell] at hvt
      have hport : v ∈ sph.cells[t].ports := by
        rw [hcell]; exact I.MA.cell_np _ (List.getElem_mem k'.2) v hvt ((farRA I).farMap_isNode_imp hv)
      obtain ⟨w, _, hlw⟩ := bs_port_flag (sph.refs t) hport
      exact hfrom_sph ⟨w, hlw⟩
    · rw [hcell] at hvt
      exact I.shared_AB v (Or.inl ((farRA I).farMap_isNode_imp hv)) (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩)

theorem farRB_isNode_not_coreV {v : ℕ} (hv : (farRB I).farMap.IsNode v) : v ∉ sph.coreV := by
  intro hcore
  have hfrom_sph : sph.M.IsNode v → False := fun hsph =>
    mem_ft_not_coreV I ((mem_fOpenLabs_iff I).mp (paste4_disj I (Or.inr (Or.inr (Or.inr hv))) hsph)) hcore
  rcases hcore with ⟨z, _, hlz⟩ | ⟨t, _, hvt⟩
  · exact hfrom_sph ⟨z, hlz⟩
  · rcases sph_cell_src I t with ⟨k', _, hcell⟩ | ⟨k', _, hcell⟩ | ⟨k', _, hcell⟩
    · rw [hcell] at hvt
      have hsh : v ∈ XbB I ++ YbB I := by
        simpa [XbB, YbB, List.append_assoc] using
          I.shared_B v (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩) (Or.inl ((farRB I).farMap_isNode_imp hv))
      have hport : v ∈ sph.cells[t].ports := by
        rw [hcell]; exact I.Ma.cell_np _ (List.getElem_mem k'.2) v hvt (isNode_Ma_of_mem_Ωa I (mem_Ωa_of_banksB I hsh))
      obtain ⟨w, _, hlw⟩ := bs_port_flag (sph.refs t) hport
      exact hfrom_sph ⟨w, hlw⟩
    · rw [hcell] at hvt
      exact I.shared_AB v (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩) (Or.inl ((farRB I).farMap_isNode_imp hv))
    · rw [hcell] at hvt
      have hport : v ∈ sph.cells[t].ports := by
        rw [hcell]; exact I.MB.cell_np _ (List.getElem_mem k'.2) v hvt ((farRB I).farMap_isNode_imp hv)
      obtain ⟨w, _, hlw⟩ := bs_port_flag (sph.refs t) hport
      exact hfrom_sph ⟨w, hlw⟩

theorem farA_cell_not_coreV {k : Fin I.Ma.cells.length} (hk : ¬ IsKeptA I k) {v : ℕ}
    (hvk : v ∈ I.Ma.cells[k].verts) : v ∉ sph.coreV := by
  intro hcore
  have hfrom_Ma : I.Ma.M.IsNode v → False := fun hMa =>
    farA_isNode_not_coreV I (farA_isNode_of_port I hk (I.Ma.cell_np _ (List.getElem_mem k.2) v hvk hMa)) hcore
  have hfrom_MA : I.MA.M.IsNode v → False := fun hMA => by
    have hsh : v ∈ XbA I ++ YbA I := by
      simpa [XbA, YbA, List.append_assoc] using I.shared_A v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inl hMA)
    exact hfrom_Ma (isNode_Ma_of_mem_Ωa I (mem_Ωa_of_banksA I hsh))
  have hfrom_MB : I.MB.M.IsNode v → False := fun hMB => by
    have hsh : v ∈ XbB I ++ YbB I := by
      simpa [XbB, YbB, List.append_assoc] using I.shared_B v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inl hMB)
    exact hfrom_Ma (isNode_Ma_of_mem_Ωa I (mem_Ωa_of_banksB I hsh))
  rcases hcore with ⟨z, _, hlz⟩ | ⟨t, _, hvt⟩
  · rcases sph_isNode_imp I ⟨z, hlz⟩ with hW1 | hSB1 | hW4 | hSA1 | hW3 | hSB2 | hW2 | hSA2
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W1.hM I.W1.hχ I.W1.isCycle v).mp hW1; exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.SB1.hM I.SB1.hχ I.SB1.isCycle v).mp hSB1; exact hfrom_MB ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W4.hM I.W4.hχ I.W4.isCycle v).mp hW4; exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.SA1.hM I.SA1.hχ I.SA1.isCycle v).mp hSA1; exact hfrom_MA ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W3.hM I.W3.hχ I.W3.isCycle v).mp hW3; exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.SB2.hM I.SB2.hχ I.SB2.isCycle v).mp hSB2; exact hfrom_MB ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W2.hM I.W2.hχ I.W2.isCycle v).mp hW2; exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.SA2.hM I.SA2.hχ I.SA2.isCycle v).mp hSA2; exact hfrom_MA ⟨w, hlw⟩
  · rcases sph_cell_src I t with ⟨k', hk', hcell⟩ | ⟨k', _, hcell⟩ | ⟨k', _, hcell⟩
    · rw [hcell] at hvt
      have hne : k ≠ k' := fun h => hk (h ▸ hk')
      exact hfrom_Ma (I.Ma.cell_sh k k' hne v hvk hvt)
    · rw [hcell] at hvt
      have hsh : v ∈ XbA I ++ YbA I := by
        simpa [XbA, YbA, List.append_assoc] using
          I.shared_A v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩)
      exact hfrom_Ma (isNode_Ma_of_mem_Ωa I (mem_Ωa_of_banksA I hsh))
    · rw [hcell] at hvt
      have hsh : v ∈ XbB I ++ YbB I := by
        simpa [XbB, YbB, List.append_assoc] using
          I.shared_B v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩)
      exact hfrom_Ma (isNode_Ma_of_mem_Ωa I (mem_Ωa_of_banksB I hsh))

theorem farRA_cell_not_coreV {k : Fin I.MA.cells.length} (hk : ¬ IsKeptRA I k) {v : ℕ}
    (hvk : v ∈ I.MA.cells[k].verts) : v ∉ sph.coreV := by
  intro hcore
  have hfrom_MA : I.MA.M.IsNode v → False := fun hMA =>
    farRA_isNode_not_coreV I (farRA_isNode_of_port I hk (I.MA.cell_np _ (List.getElem_mem k.2) v hvk hMA)) hcore
  have hfrom_Ma : I.Ma.M.IsNode v → False := fun hMa => by
    have hsh : v ∈ XbA I ++ YbA I := by
      simpa [XbA, YbA, List.append_assoc] using I.shared_A v (Or.inl hMa) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
    exact hfrom_MA (isNode_MA_of_mem_ΩA I (mem_ΩA_of_banksA I hsh))
  have hfrom_MB : I.MB.M.IsNode v → False := fun hMB =>
    I.shared_AB v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inl hMB)
  rcases hcore with ⟨z, _, hlz⟩ | ⟨t, _, hvt⟩
  · rcases sph_isNode_imp I ⟨z, hlz⟩ with hW1 | hSB1 | hW4 | hSA1 | hW3 | hSB2 | hW2 | hSA2
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W1.hM I.W1.hχ I.W1.isCycle v).mp hW1; exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.SB1.hM I.SB1.hχ I.SB1.isCycle v).mp hSB1; exact hfrom_MB ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W4.hM I.W4.hχ I.W4.isCycle v).mp hW4; exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.SA1.hM I.SA1.hχ I.SA1.isCycle v).mp hSA1; exact hfrom_MA ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W3.hM I.W3.hχ I.W3.isCycle v).mp hW3; exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.SB2.hM I.SB2.hχ I.SB2.isCycle v).mp hSB2; exact hfrom_MB ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W2.hM I.W2.hχ I.W2.isCycle v).mp hW2; exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.SA2.hM I.SA2.hχ I.SA2.isCycle v).mp hSA2; exact hfrom_MA ⟨w, hlw⟩
  · rcases sph_cell_src I t with ⟨k', _, hcell⟩ | ⟨k', hk', hcell⟩ | ⟨k', _, hcell⟩
    · rw [hcell] at hvt
      have hsh : v ∈ XbA I ++ YbA I := by
        simpa [XbA, YbA, List.append_assoc] using
          I.shared_A v (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
      exact hfrom_MA (isNode_MA_of_mem_ΩA I (mem_ΩA_of_banksA I hsh))
    · rw [hcell] at hvt
      have hne : k ≠ k' := fun h => hk (h ▸ hk')
      exact hfrom_MA (I.MA.cell_sh k k' hne v hvk hvt)
    · rw [hcell] at hvt
      exact I.shared_AB v (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩) (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩)

theorem farRB_cell_not_coreV {k : Fin I.MB.cells.length} (hk : ¬ IsKeptRB I k) {v : ℕ}
    (hvk : v ∈ I.MB.cells[k].verts) : v ∉ sph.coreV := by
  intro hcore
  have hfrom_MB : I.MB.M.IsNode v → False := fun hMB =>
    farRB_isNode_not_coreV I (farRB_isNode_of_port I hk (I.MB.cell_np _ (List.getElem_mem k.2) v hvk hMB)) hcore
  have hfrom_Ma : I.Ma.M.IsNode v → False := fun hMa => by
    have hsh : v ∈ XbB I ++ YbB I := by
      simpa [XbB, YbB, List.append_assoc] using I.shared_B v (Or.inl hMa) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
    exact hfrom_MB (isNode_MB_of_mem_ΩB I (mem_ΩB_of_banksB I hsh))
  have hfrom_MA : I.MA.M.IsNode v → False := fun hMA =>
    I.shared_AB v (Or.inl hMA) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
  rcases hcore with ⟨z, _, hlz⟩ | ⟨t, _, hvt⟩
  · rcases sph_isNode_imp I ⟨z, hlz⟩ with hW1 | hSB1 | hW4 | hSA1 | hW3 | hSB2 | hW2 | hSA2
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W1.hM I.W1.hχ I.W1.isCycle v).mp hW1; exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.SB1.hM I.SB1.hχ I.SB1.isCycle v).mp hSB1; exact hfrom_MB ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W4.hM I.W4.hχ I.W4.isCycle v).mp hW4; exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.SA1.hM I.SA1.hχ I.SA1.isCycle v).mp hSA1; exact hfrom_MA ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W3.hM I.W3.hχ I.W3.isCycle v).mp hW3; exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.SB2.hM I.SB2.hχ I.SB2.isCycle v).mp hSB2; exact hfrom_MB ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.W2.hM I.W2.hχ I.W2.isCycle v).mp hW2; exact hfrom_Ma ⟨w, hlw⟩
    · obtain ⟨w, _, hlw⟩ := (NodeMap.splitSide_isNode_iff I.SA2.hM I.SA2.hχ I.SA2.isCycle v).mp hSA2; exact hfrom_MA ⟨w, hlw⟩
  · rcases sph_cell_src I t with ⟨k', _, hcell⟩ | ⟨k', _, hcell⟩ | ⟨k', hk', hcell⟩
    · rw [hcell] at hvt
      have hsh : v ∈ XbB I ++ YbB I := by
        simpa [XbB, YbB, List.append_assoc] using
          I.shared_B v (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
      exact hfrom_MB (isNode_MB_of_mem_ΩB I (mem_ΩB_of_banksB I hsh))
    · rw [hcell] at hvt
      exact I.shared_AB v (Or.inr ⟨_, List.getElem_mem k'.2, hvt⟩) (Or.inr ⟨_, List.getElem_mem k.2, hvk⟩)
    · rw [hcell] at hvt
      have hne : k ≠ k' := fun h => hk (h ▸ hk')
      exact hfrom_MB (I.MB.cell_sh k k' hne v hvk hvt)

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

end

end MinorDecomp.HandleHost

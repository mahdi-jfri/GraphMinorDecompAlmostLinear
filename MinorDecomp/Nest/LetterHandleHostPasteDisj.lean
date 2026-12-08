module

public import MinorDecomp.Nest.LetterHandleHostNodes
import MinorDecomp.Wram.FastArithHook

/-!
# Paste node-disjointness for the handle host (Lemma 10.7)

Continuing from `LetterHandleHostNodes`, this file proves the node-disjointness side conditions
required for the four face pastes onto `handleBandSkeleton_full`:
* `paste1_disj` (`B` + `farA.farMap` along `f_outer`),
* `paste2_disj` (`P1` + `farRA.farMap` along `f_rect₁`),
* `paste3_disj` (`P2` + `farRB.farMap` along `f_rect₂`),
* `paste4_disj` (`P3` + `nearMap` along `f_open`).
-/

namespace MinorDecomp.HandleHost

@[expose] public section

variable {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ} {sph : BandSphere S.graph n}
  (I : LetterHandleHostInput S Z Vout Eout sph)

/-! ## Generic rotated-index bounds for `ch.ν` -/

/-- For a chord `ch` of `Ω` whose arc in `Ω' := Ω.rotate r` does not wrap (`idx end < idx start`),
every `v ∈ ch.ν ∩ Ω` lies in `[idx end, idx start]` inside `Ω'`. -/
private theorem chord_ν_rot_nonwrap {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) (r : ℕ)
    (hlt : (Ω.rotate r).idxOf ch.endLab < (Ω.rotate r).idxOf ch.startLab)
    {v : ℕ} (hv : v ∈ ch.ν) (hvΩ : v ∈ Ω) :
    (Ω.rotate r).idxOf ch.endLab ≤ (Ω.rotate r).idxOf v ∧
    (Ω.rotate r).idxOf v ≤ (Ω.rotate r).idxOf ch.startLab := by
  have hrot_nd : (Ω.rotate r).Nodup := List.nodup_rotate.mpr ch.hΩnd
  have hrot_len : (Ω.rotate r).length = Ω.length := by simp
  have hlt_s : (Ω.rotate r).idxOf ch.startLab < Ω.length := by
    rw [← hrot_len]; exact List.idxOf_lt_length_of_mem (List.mem_rotate.mpr (List.getElem_mem ch.hi₁))
  have hsteps : ch.steps = (Ω.rotate r).idxOf ch.startLab - (Ω.rotate r).idxOf ch.endLab := by
    rw [show ch.steps = letterSteps Ω.length ch.i₁ ch.i₂ from rfl,
      letterSteps_of_rotate ch.hΩnd r ch.hi₁ ch.hi₂]
    change letterSteps _ ((Ω.rotate r).idxOf ch.startLab) ((Ω.rotate r).idxOf ch.endLab) = _
    rw [hrot_len, crossHostSteps_of_lt hlt hlt_s]
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨k, _, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take h)
    by_cases hk0 : k = 0
    · subst hk0; rw [ch.hfirst]; exact ⟨le_of_lt hlt, le_rfl⟩
    by_cases hkl : k = ch.Φ.length
    · subst hkl; rw [ch.hlast]; exact ⟨le_rfl, le_of_lt hlt⟩
    · exact absurd hvΩ (ch.hinner k (by wr_omega) (by have := ch.hlen; wr_omega))
  · rw [arcLabs_rotate ch.hΩnd r ch.i₂ ch.steps ch.hi₂] at h
    obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp h
    rw [List.mem_range] at hd
    have hpos : 0 < (Ω.rotate r).length := by wr_omega
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)] at hdeq
    have hidx : (Ω.rotate r).idxOf v =
        ((Ω.rotate r).idxOf ch.endLab + d) % (Ω.rotate r).length := by
      rw [← hdeq]; exact hrot_nd.idxOf_getElem _ _
    rw [Nat.mod_eq_of_lt (by wr_omega)] at hidx
    wr_omega

/-- For a chord `ch` of `Ω` whose arc in `Ω' := Ω.rotate r` wraps (`idx start < idx end`),
every `v ∈ ch.ν ∩ Ω` satisfies `idx end ≤ idx v ∨ idx v ≤ idx start` inside `Ω'`. -/
private theorem chord_ν_rot_wrap {M : NodeMap} {f : Fin M.F} {Ω : List ℕ}
    (ch : LetterChord M f Ω) (r : ℕ)
    (hlt : (Ω.rotate r).idxOf ch.startLab < (Ω.rotate r).idxOf ch.endLab)
    {v : ℕ} (hv : v ∈ ch.ν) (hvΩ : v ∈ Ω) :
    (Ω.rotate r).idxOf ch.endLab ≤ (Ω.rotate r).idxOf v ∨
    (Ω.rotate r).idxOf v ≤ (Ω.rotate r).idxOf ch.startLab := by
  have hrot_nd : (Ω.rotate r).Nodup := List.nodup_rotate.mpr ch.hΩnd
  have hrot_len : (Ω.rotate r).length = Ω.length := by simp
  have hlt_e : (Ω.rotate r).idxOf ch.endLab < Ω.length := by
    rw [← hrot_len]; exact List.idxOf_lt_length_of_mem (List.mem_rotate.mpr (List.getElem_mem ch.hi₂))
  have hsteps : ch.steps = (Ω.rotate r).idxOf ch.startLab + Ω.length - (Ω.rotate r).idxOf ch.endLab := by
    rw [show ch.steps = letterSteps Ω.length ch.i₁ ch.i₂ from rfl,
      letterSteps_of_rotate ch.hΩnd r ch.hi₁ ch.hi₂]
    change letterSteps _ ((Ω.rotate r).idxOf ch.startLab) ((Ω.rotate r).idxOf ch.endLab) = _
    rw [hrot_len, crossHostSteps_of_gt hlt hlt_e]
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨k, _, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take h)
    by_cases hk0 : k = 0
    · subst hk0; rw [ch.hfirst]; exact Or.inr le_rfl
    by_cases hkl : k = ch.Φ.length
    · subst hkl; rw [ch.hlast]; exact Or.inl le_rfl
    · exact absurd hvΩ (ch.hinner k (by wr_omega) (by have := ch.hlen; wr_omega))
  · rw [arcLabs_rotate ch.hΩnd r ch.i₂ ch.steps ch.hi₂] at h
    obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp h
    rw [List.mem_range] at hd
    have hpos : 0 < (Ω.rotate r).length := by wr_omega
    rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)] at hdeq
    have hidx : (Ω.rotate r).idxOf v =
        ((Ω.rotate r).idxOf ch.endLab + d) % (Ω.rotate r).length := by
      rw [← hdeq]; exact hrot_nd.idxOf_getElem _ _
    by_cases hwrap : (Ω.rotate r).idxOf ch.endLab + d < (Ω.rotate r).length
    · left; rw [hidx, Nat.mod_eq_of_lt hwrap]; wr_omega
    · right
      have hsub : ((Ω.rotate r).idxOf ch.endLab + d) % (Ω.rotate r).length =
          (Ω.rotate r).idxOf ch.endLab + d - (Ω.rotate r).length := by
        rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
      rw [hidx, hsub]; wr_omega

private theorem mem_seg_or_end {bank : List ℕ} (hnd : bank.Nodup) {p q v : ℕ}
    (hp : p ∈ bank) (hq : q ∈ bank) (hv : v ∈ bank)
    (h1 : (bank.idxOf p ≤ bank.idxOf v ∧ bank.idxOf v ≤ bank.idxOf q) ∨
          (bank.idxOf q ≤ bank.idxOf v ∧ bank.idxOf v ≤ bank.idxOf p)) :
    v ∈ letterSeg bank p q ∨ v = p ∨ v = q := by
  by_cases hvp : v = p
  · exact Or.inr (Or.inl hvp)
  by_cases hvq : v = q
  · exact Or.inr (Or.inr hvq)
  left; rw [mem_letterSeg_iff hnd hp hq]
  have hne_p : bank.idxOf v ≠ bank.idxOf p := fun h => hvp (by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hv),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hp)]; congr 1)
  have hne_q : bank.idxOf v ≠ bank.idxOf q := fun h => hvq (by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hv),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hq)]; congr 1)
  refine ⟨hv, ?_⟩
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨le_trans ha hb, ha, lt_of_le_of_ne hb hne_q⟩
  · exact Or.inr ⟨by wr_omega, lt_of_le_of_ne ha (Ne.symm hne_q), hb⟩

/-! ## Pastes 1, 2, 3 node-disjointness -/

/-- Node-disjointness for Paste 1 (`B` + `farA.farMap` along `f_outer`). -/
theorem paste1_disj {v : ℕ} (hB : v ∈ skelLabs I) (hA : (farA I).farMap.IsNode v) :
    v ∈ fOuterLabs I := by
  rcases mem_skelLabs_imp_far I hB with hO | hR1 | hR2
  · exact hO
  · have hvRA : v ∈ (farRA I).ν := (mem_fRect1Labs_iff I).mp hR1
    have hsh := I.shared_A v (Or.inl ((farA I).farMap_isNode_imp hA)) (Or.inl (mem_farRA_ν_isNode I hvRA))
    have hΩa : v ∈ I.Ωa := mem_Ωa_of_banksA I (by simpa [XbA, YbA, List.append_assoc] using hsh)
    by_contra hnot
    exact (farA I).not_farMap_isNode_of_mem_Ω hΩa (fun hν => hnot ((mem_fOuterLabs_iff I).mpr hν)) hA
  · have hvRB : v ∈ (farRB I).ν := (mem_fRect2Labs_iff I).mp hR2
    have hsh := I.shared_B v (Or.inl ((farA I).farMap_isNode_imp hA)) (Or.inl (mem_farRB_ν_isNode I hvRB))
    have hΩa : v ∈ I.Ωa := mem_Ωa_of_banksB I (by simpa [XbB, YbB, List.append_assoc] using hsh)
    by_contra hnot
    exact (farA I).not_farMap_isNode_of_mem_Ω hΩa (fun hν => hnot ((mem_fOuterLabs_iff I).mpr hν)) hA

/-- Node-disjointness for Paste 2 (`P1` + `farRA.farMap` along `f_rect₁`). -/
theorem paste2_disj {v : ℕ} (h1 : v ∈ skelLabs I ∨ (farA I).farMap.IsNode v)
    (hRA : (farRA I).farMap.IsNode v) : v ∈ fRect1Labs I := by
  have hfromA : (farA I).farMap.IsNode v → v ∈ fRect1Labs I := fun hA => by
    have hsh := I.shared_A v (Or.inl ((farA I).farMap_isNode_imp hA)) (Or.inl ((farRA I).farMap_isNode_imp hRA))
    have hΩA : v ∈ I.ΩA := mem_ΩA_of_banksA I (by simpa [XbA, YbA, List.append_assoc] using hsh)
    by_contra hnot
    exact (farRA I).not_farMap_isNode_of_mem_Ω hΩA (fun hν => hnot ((mem_fRect1Labs_iff I).mpr hν)) hRA
  rcases h1 with hB | hA
  · rcases mem_skelLabs_imp_far I hB with hO | hR1 | hR2
    · exact hfromA (farA_isNode_of_mem_ν I ((mem_fOuterLabs_iff I).mp hO))
    · exact hR1
    · exact absurd (Or.inl (mem_farRB_ν_isNode I ((mem_fRect2Labs_iff I).mp hR2)))
        (I.shared_AB v (Or.inl ((farRA I).farMap_isNode_imp hRA)))
  · exact hfromA hA

/-- Node-disjointness for Paste 3 (`P2` + `farRB.farMap` along `f_rect₂`). -/
theorem paste3_disj {v : ℕ}
    (h2 : v ∈ skelLabs I ∨ (farA I).farMap.IsNode v ∨ (farRA I).farMap.IsNode v)
    (hRB : (farRB I).farMap.IsNode v) : v ∈ fRect2Labs I := by
  have hfromA : (farA I).farMap.IsNode v → v ∈ fRect2Labs I := fun hA => by
    have hsh := I.shared_B v (Or.inl ((farA I).farMap_isNode_imp hA)) (Or.inl ((farRB I).farMap_isNode_imp hRB))
    have hΩB : v ∈ I.ΩB := mem_ΩB_of_banksB I (by simpa [XbB, YbB, List.append_assoc] using hsh)
    by_contra hnot
    exact (farRB I).not_farMap_isNode_of_mem_Ω hΩB (fun hν => hnot ((mem_fRect2Labs_iff I).mpr hν)) hRB
  rcases h2 with hB | hA | hRA
  · rcases mem_skelLabs_imp_far I hB with hO | hR1 | hR2
    · exact hfromA (farA_isNode_of_mem_ν I ((mem_fOuterLabs_iff I).mp hO))
    · exact absurd (Or.inl ((farRB I).farMap_isNode_imp hRB))
        (I.shared_AB v (Or.inl (mem_farRA_ν_isNode I ((mem_fRect1Labs_iff I).mp hR1))))
    · exact hR2
  · exact hfromA hA
  · exact absurd (Or.inl ((farRB I).farMap_isNode_imp hRB))
      (I.shared_AB v (Or.inl ((farRA I).farMap_isNode_imp hRA)))

/-! ## Paste 4 node-disjointness (`P3` + `sph.M` along `f_open`) -/

private theorem inXA_disj_banksB {v : ℕ} (hx : v ∈ I.inXA) (hb : v ∈ XbB I ++ YbB I) : False := by
  have hΩa' : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  have heq : I.Ωa.rotate I.shift = ([I.x1A] ++ I.inXA) ++
      ([I.xRA] ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I ++ I.G3 ++ YbB I ++ I.G4) := by
    rw [I.Ωa_eq]; simp [XbB, YbA, YbB, List.append_assoc]
  rw [heq] at hΩa'
  have hR : v ∈ [I.xRA] ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I ++ I.G3 ++ YbB I ++ I.G4 := by
    rcases List.mem_append.mp hb with h | h <;> simp [h]
  exact (List.nodup_append.mp hΩa').2.2 v (by simp [hx]) v hR rfl

private theorem inYA_disj_banksB {v : ℕ} (hy : v ∈ I.inYA) (hb : v ∈ XbB I ++ YbB I) : False := by
  have hΩa' : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  rcases List.mem_append.mp hb with h | h
  · have heq : I.Ωa.rotate I.shift = (XbA I ++ I.G1 ++ XbB I) ++
        (I.G2 ++ [I.yRA] ++ I.inYA ++ [I.y1A] ++ I.G3 ++ YbB I ++ I.G4) := by
      rw [I.Ωa_eq]; simp [XbA, XbB, YbB, List.append_assoc]
    rw [heq] at hΩa'
    exact (List.nodup_append.mp hΩa').2.2 v (by simp [h]) v (by simp [hy]) rfl
  · have heq : I.Ωa.rotate I.shift = (XbA I ++ I.G1 ++ XbB I ++ I.G2 ++ [I.yRA] ++ I.inYA) ++
        ([I.y1A] ++ I.G3 ++ YbB I ++ I.G4) := by
      rw [I.Ωa_eq]; simp [XbA, XbB, YbB, List.append_assoc]
    rw [heq] at hΩa'
    exact (List.nodup_append.mp hΩa').2.2 v (by simp [hy]) v (by simp [h]) rfl

private theorem inXB_disj_banksA {v : ℕ} (hx : v ∈ I.inXB) (ha : v ∈ XbA I ++ YbA I) : False := by
  have hΩa' : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  rcases List.mem_append.mp ha with h | h
  · have heq : I.Ωa.rotate I.shift = (XbA I) ++
        (I.G1 ++ [I.x1B] ++ I.inXB ++ [I.xRB] ++ I.G2 ++ YbA I ++ I.G3 ++ YbB I ++ I.G4) := by
      rw [I.Ωa_eq]; simp [XbA, YbA, YbB, List.append_assoc]
    rw [heq] at hΩa'
    exact (List.nodup_append.mp hΩa').2.2 v h v (by simp [hx]) rfl
  · have heq : I.Ωa.rotate I.shift = (XbA I ++ I.G1 ++ [I.x1B] ++ I.inXB) ++
        ([I.xRB] ++ I.G2 ++ YbA I ++ I.G3 ++ YbB I ++ I.G4) := by
      rw [I.Ωa_eq]; simp [XbA, YbA, YbB, List.append_assoc]
    rw [heq] at hΩa'
    exact (List.nodup_append.mp hΩa').2.2 v (by simp [hx]) v (by simp [h]) rfl

private theorem inYB_disj_banksA {v : ℕ} (hy : v ∈ I.inYB) (ha : v ∈ XbA I ++ YbA I) : False := by
  have hΩa' : (I.Ωa.rotate I.shift).Nodup := List.nodup_rotate.mpr I.Ωa_nd
  have heq : I.Ωa.rotate I.shift = (XbA I ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I ++ I.G3 ++ [I.yRB]) ++
      (I.inYB ++ [I.y1B] ++ I.G4) := by
    rw [I.Ωa_eq]; simp [XbA, XbB, YbA, List.append_assoc]
  rw [heq] at hΩa'
  have hL : v ∈ XbA I ++ I.G1 ++ XbB I ++ I.G2 ++ YbA I ++ I.G3 ++ [I.yRB] := by
    rcases List.mem_append.mp ha with h | h <;> simp [h]
  exact (List.nodup_append.mp hΩa').2.2 v hL v (by simp [hy]) rfl

private theorem seg_ft_between {a b : ℕ} {mid : List ℕ}
    (hndB : ([a] ++ mid ++ [b]).Nodup)
    (hndM : mid.Nodup) {p q v : ℕ} (hp : p ∈ mid) (hq : q ∈ mid) (hpft : p ∈ ft I) (hqft : q ∈ ft I)
    (hsub : ∀ u ∈ letterSeg ([a] ++ mid ++ [b]) p q, u ∈ ft I) (hv : v ∈ mid)
    (hbet : (mid.idxOf p ≤ mid.idxOf v ∧ mid.idxOf v ≤ mid.idxOf q) ∨
            (mid.idxOf q ≤ mid.idxOf v ∧ mid.idxOf v ≤ mid.idxOf p)) : v ∈ ft I := by
  rcases mem_seg_or_end hndM hp hq hv hbet with hm | rfl | rfl
  · exact hsub v (by rw [letterSeg_pad hndB hp hq]; exact hm)
  · exact hpft
  · exact hqft

private theorem ft_seg_W1_SB1 {u : ℕ} (hu : u ∈ letterSeg (XbB I) I.W1.startLab I.SB1.startLab) : u ∈ ft I := by
  unfold ft letterHandleFt; simp only [List.mem_append, hu, true_or, or_true]
private theorem ft_seg_SB1_W4 {u : ℕ} (hu : u ∈ letterSeg (YbB I) I.SB1.endLab I.W4.endLab) : u ∈ ft I := by
  unfold ft letterHandleFt; simp only [List.mem_append, hu, true_or, or_true]
private theorem ft_seg_W4_SA1 {u : ℕ} (hu : u ∈ letterSeg (XbA I) I.W4.startLab I.SA1.startLab) : u ∈ ft I := by
  unfold ft letterHandleFt; simp only [List.mem_append, hu, true_or, or_true]
private theorem ft_seg_SA1_W3 {u : ℕ} (hu : u ∈ letterSeg (YbA I) I.SA1.endLab I.W3.endLab) : u ∈ ft I := by
  unfold ft letterHandleFt; simp only [List.mem_append, hu, true_or, or_true]
private theorem ft_seg_W3_SB2 {u : ℕ} (hu : u ∈ letterSeg (YbB I) I.W3.startLab I.SB2.startLab) : u ∈ ft I := by
  unfold ft letterHandleFt; simp only [List.mem_append, hu, true_or, or_true]
private theorem ft_seg_SB2_W2 {u : ℕ} (hu : u ∈ letterSeg (XbB I) I.SB2.endLab I.W2.endLab) : u ∈ ft I := by
  unfold ft letterHandleFt; simp only [List.mem_append, hu, true_or, or_true]
private theorem ft_seg_W2_SA2 {u : ℕ} (hu : u ∈ letterSeg (YbA I) I.W2.startLab I.SA2.startLab) : u ∈ ft I := by
  unfold ft letterHandleFt; simp only [List.mem_append, hu, true_or, or_true]
private theorem ft_seg_SA2_W1 {u : ℕ} (hu : u ∈ letterSeg (XbA I) I.SA2.endLab I.W1.endLab) : u ∈ ft I := by
  unfold ft letterHandleFt; simp only [List.mem_append, hu, or_true]

private theorem node_of_piece {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)
    {v : ℕ} (hp : ch.piece.IsNode v) : M.IsNode v := by
  obtain ⟨z, _, hl⟩ := (NodeMap.splitSide_isNode_iff ch.hM ch.hχ ch.isCycle v).mp hp; exact ⟨z, hl⟩

private theorem paste4_disj_farA {v : ℕ} (hA : (farA I).farMap.IsNode v) (hsph : sph.M.IsNode v) :
    v ∈ ft I := by
  have hnds := mem_ft_of_nds I
  have hW1s := hnds.1 _ (I.W1.hfirst ▸ List.getElem_mem _)
  have hW1e := hnds.1 _ (I.W1.hlast ▸ List.getElem_mem _)
  have hSB1s := hnds.2.1 _ (I.SB1.hfirst ▸ List.getElem_mem _)
  have hSB1e := hnds.2.1 _ (I.SB1.hlast ▸ List.getElem_mem _)
  have hW4s := hnds.2.2.1 _ (I.W4.hfirst ▸ List.getElem_mem _)
  have hW4e := hnds.2.2.1 _ (I.W4.hlast ▸ List.getElem_mem _)
  have hSA1s := hnds.2.2.2.1 _ (I.SA1.hfirst ▸ List.getElem_mem _)
  have hSA1e := hnds.2.2.2.1 _ (I.SA1.hlast ▸ List.getElem_mem _)
  have hW3s := hnds.2.2.2.2.1 _ (I.W3.hfirst ▸ List.getElem_mem _)
  have hW3e := hnds.2.2.2.2.1 _ (I.W3.hlast ▸ List.getElem_mem _)
  have hSB2s := hnds.2.2.2.2.2.1 _ (I.SB2.hfirst ▸ List.getElem_mem _)
  have hSB2e := hnds.2.2.2.2.2.1 _ (I.SB2.hlast ▸ List.getElem_mem _)
  have hW2s := hnds.2.2.2.2.2.2.1 _ (I.W2.hfirst ▸ List.getElem_mem _)
  have hW2e := hnds.2.2.2.2.2.2.1 _ (I.W2.hlast ▸ List.getElem_mem _)
  have hSA2s := hnds.2.2.2.2.2.2.2 _ (I.SA2.hfirst ▸ List.getElem_mem _)
  have hSA2e := hnds.2.2.2.2.2.2.2 _ (I.SA2.hlast ▸ List.getElem_mem _)
  have hSA1_lt : (I.ΩA.rotate 0).idxOf I.SA1.startLab < (I.ΩA.rotate 0).idxOf I.SA1.endLab := by
    simp only [List.rotate_zero]; rw [idxOf_ΩA_inXA I I.SA1_ends.1, idxOf_ΩA_inYA I I.SA1_ends.2]
    have := List.idxOf_lt_length_of_mem I.SA1_ends.1; wr_omega
  have hSA2_lt : (I.ΩA.rotate 0).idxOf I.SA2.endLab < (I.ΩA.rotate 0).idxOf I.SA2.startLab := by
    simp only [List.rotate_zero]; rw [idxOf_ΩA_inXA I I.SA2_ends.2, idxOf_ΩA_inYA I I.SA2_ends.1]
    have := List.idxOf_lt_length_of_mem I.SA2_ends.2; wr_omega
  have hSB1_lt : (I.ΩB.rotate 0).idxOf I.SB1.startLab < (I.ΩB.rotate 0).idxOf I.SB1.endLab := by
    simp only [List.rotate_zero]; rw [idxOf_ΩB_inXB I I.SB1_ends.1, idxOf_ΩB_inYB I I.SB1_ends.2]
    have := List.idxOf_lt_length_of_mem I.SB1_ends.1; wr_omega
  have hSB2_lt : (I.ΩB.rotate 0).idxOf I.SB2.endLab < (I.ΩB.rotate 0).idxOf I.SB2.startLab := by
    simp only [List.rotate_zero]; rw [idxOf_ΩB_inXB I I.SB2_ends.2, idxOf_ΩB_inYB I I.SB2_ends.1]
    have := List.idxOf_lt_length_of_mem I.SB2_ends.2; wr_omega
  rcases sph_isNode_imp I hsph with hW1 | hSB1 | hW4 | hSA1 | hW3 | hSB2 | hW2 | hSA2
  · exact hnds.1 v ((farA I).mem_ch1_nds_of_far_and_piece hA hW1)
  · have hsh : v ∈ XbB I ++ YbB I := by
      simpa [XbB, YbB, List.append_assoc] using I.shared_B v (Or.inl ((farA I).farMap_isNode_imp hA)) (Or.inl (node_of_piece I.SB1 hSB1))
    have hΩa := mem_Ωa_of_banksB I hsh; have hΩB := mem_ΩB_of_banksB I hsh
    have hvA : v ∈ (farA I).ν := by by_contra hn; exact (farA I).not_farMap_isNode_of_mem_Ω hΩa hn hA
    have hvSB1 : v ∈ I.SB1.ν := (farRB I).mem_ch2_ν_of_piece_node hΩB hSB1
    have hbd := chord_ν_rot_wrap I.SB1 0 hSB1_lt hvSB1 hΩB; simp only [List.rotate_zero] at hbd
    rcases mem_farA_ν_in_Ωa I hvA hΩa with ⟨hx, _, _⟩ | ⟨hx, hx1, _⟩ | ⟨hy, _, _⟩ | ⟨hy, _, hy2⟩
    · exact absurd hsh (inXA_disj_banksB I hx)
    · rw [idxOf_ΩB_inXB I hx, idxOf_ΩB_inXB I I.SB1_ends.1, idxOf_ΩB_inYB I I.SB1_ends.2] at hbd
      have := List.idxOf_lt_length_of_mem hx
      exact seg_ft_between I (XbB_nd I) (inXB_nd I) I.W1_ends.1 I.SB1_ends.1 hW1s hSB1s
        (fun _ hu => ft_seg_W1_SB1 I hu) hx (Or.inl ⟨hx1, by wr_omega⟩)
    · exact absurd hsh (inYA_disj_banksB I hy)
    · rw [idxOf_ΩB_inYB I hy, idxOf_ΩB_inXB I I.SB1_ends.1, idxOf_ΩB_inYB I I.SB1_ends.2] at hbd
      have := List.idxOf_lt_length_of_mem I.SB1_ends.1
      exact seg_ft_between I (YbB_nd I) (inYB_nd I) I.SB1_ends.2 I.W4_ends.2 hSB1e hW4e
        (fun _ hu => ft_seg_SB1_W4 I hu) hy (Or.inl ⟨by wr_omega, hy2⟩)
  · exact hnds.2.2.1 v ((farA I).mem_ch4_nds_of_far_and_piece hA hW4)
  · have hsh : v ∈ XbA I ++ YbA I := by
      simpa [XbA, YbA, List.append_assoc] using I.shared_A v (Or.inl ((farA I).farMap_isNode_imp hA)) (Or.inl (node_of_piece I.SA1 hSA1))
    have hΩa := mem_Ωa_of_banksA I hsh; have hΩA := mem_ΩA_of_banksA I hsh
    have hvA : v ∈ (farA I).ν := by by_contra hn; exact (farA I).not_farMap_isNode_of_mem_Ω hΩa hn hA
    have hvSA1 : v ∈ I.SA1.ν := (farRA I).mem_ch2_ν_of_piece_node hΩA hSA1
    have hbd := chord_ν_rot_wrap I.SA1 0 hSA1_lt hvSA1 hΩA; simp only [List.rotate_zero] at hbd
    rcases mem_farA_ν_in_Ωa I hvA hΩa with ⟨hx, hx1, _⟩ | ⟨hx, _, _⟩ | ⟨hy, _, hy2⟩ | ⟨hy, _, _⟩
    · rw [idxOf_ΩA_inXA I hx, idxOf_ΩA_inXA I I.SA1_ends.1, idxOf_ΩA_inYA I I.SA1_ends.2] at hbd
      have := List.idxOf_lt_length_of_mem hx
      exact seg_ft_between I (XbA_nd I) (inXA_nd I) I.W4_ends.1 I.SA1_ends.1 hW4s hSA1s
        (fun _ hu => ft_seg_W4_SA1 I hu) hx (Or.inl ⟨hx1, by wr_omega⟩)
    · exact absurd hsh (inXB_disj_banksA I hx)
    · rw [idxOf_ΩA_inYA I hy, idxOf_ΩA_inXA I I.SA1_ends.1, idxOf_ΩA_inYA I I.SA1_ends.2] at hbd
      have := List.idxOf_lt_length_of_mem I.SA1_ends.1
      exact seg_ft_between I (YbA_nd I) (inYA_nd I) I.SA1_ends.2 I.W3_ends.2 hSA1e hW3e
        (fun _ hu => ft_seg_SA1_W3 I hu) hy (Or.inl ⟨by wr_omega, hy2⟩)
    · exact absurd hsh (inYB_disj_banksA I hy)
  · exact hnds.2.2.2.2.1 v ((farA I).mem_ch3_nds_of_far_and_piece hA hW3)
  · have hsh : v ∈ XbB I ++ YbB I := by
      simpa [XbB, YbB, List.append_assoc] using I.shared_B v (Or.inl ((farA I).farMap_isNode_imp hA)) (Or.inl (node_of_piece I.SB2 hSB2))
    have hΩa := mem_Ωa_of_banksB I hsh; have hΩB := mem_ΩB_of_banksB I hsh
    have hvA : v ∈ (farA I).ν := by by_contra hn; exact (farA I).not_farMap_isNode_of_mem_Ω hΩa hn hA
    have hvSB2 : v ∈ I.SB2.ν := (farRB I).mem_ch1_ν_of_piece_node hΩB hSB2
    have hbd := chord_ν_rot_nonwrap I.SB2 0 hSB2_lt hvSB2 hΩB; simp only [List.rotate_zero] at hbd
    rcases mem_farA_ν_in_Ωa I hvA hΩa with ⟨hx, _, _⟩ | ⟨hx, _, hx2⟩ | ⟨hy, _, _⟩ | ⟨hy, hy1, _⟩
    · exact absurd hsh (inXA_disj_banksB I hx)
    · rw [idxOf_ΩB_inXB I hx, idxOf_ΩB_inXB I I.SB2_ends.2, idxOf_ΩB_inYB I I.SB2_ends.1] at hbd
      exact seg_ft_between I (XbB_nd I) (inXB_nd I) I.SB2_ends.2 I.W2_ends.2 hSB2e hW2e
        (fun _ hu => ft_seg_SB2_W2 I hu) hx (Or.inl ⟨by wr_omega, hx2⟩)
    · exact absurd hsh (inYA_disj_banksB I hy)
    · rw [idxOf_ΩB_inYB I hy, idxOf_ΩB_inXB I I.SB2_ends.2, idxOf_ΩB_inYB I I.SB2_ends.1] at hbd
      exact seg_ft_between I (YbB_nd I) (inYB_nd I) I.W3_ends.1 I.SB2_ends.1 hW3s hSB2s
        (fun _ hu => ft_seg_W3_SB2 I hu) hy (Or.inl ⟨hy1, by wr_omega⟩)
  · exact hnds.2.2.2.2.2.2.1 v ((farA I).mem_ch2_nds_of_far_and_piece hA hW2)
  · have hsh : v ∈ XbA I ++ YbA I := by
      simpa [XbA, YbA, List.append_assoc] using I.shared_A v (Or.inl ((farA I).farMap_isNode_imp hA)) (Or.inl (node_of_piece I.SA2 hSA2))
    have hΩa := mem_Ωa_of_banksA I hsh; have hΩA := mem_ΩA_of_banksA I hsh
    have hvA : v ∈ (farA I).ν := by by_contra hn; exact (farA I).not_farMap_isNode_of_mem_Ω hΩa hn hA
    have hvSA2 : v ∈ I.SA2.ν := (farRA I).mem_ch1_ν_of_piece_node hΩA hSA2
    have hbd := chord_ν_rot_nonwrap I.SA2 0 hSA2_lt hvSA2 hΩA; simp only [List.rotate_zero] at hbd
    rcases mem_farA_ν_in_Ωa I hvA hΩa with ⟨hx, _, hx2⟩ | ⟨hx, _, _⟩ | ⟨hy, hy1, _⟩ | ⟨hy, _, _⟩
    · rw [idxOf_ΩA_inXA I hx, idxOf_ΩA_inXA I I.SA2_ends.2, idxOf_ΩA_inYA I I.SA2_ends.1] at hbd
      exact seg_ft_between I (XbA_nd I) (inXA_nd I) I.SA2_ends.2 I.W1_ends.2 hSA2e hW1e
        (fun _ hu => ft_seg_SA2_W1 I hu) hx (Or.inl ⟨by wr_omega, hx2⟩)
    · exact absurd hsh (inXB_disj_banksA I hx)
    · rw [idxOf_ΩA_inYA I hy, idxOf_ΩA_inXA I I.SA2_ends.2, idxOf_ΩA_inYA I I.SA2_ends.1] at hbd
      exact seg_ft_between I (YbA_nd I) (inYA_nd I) I.W2_ends.1 I.SA2_ends.1 hW2s hSA2s
        (fun _ hu => ft_seg_W2_SA2 I hu) hy (Or.inl ⟨hy1, by wr_omega⟩)
    · exact absurd hsh (inYB_disj_banksA I hy)

private theorem paste4_disj_farRA {v : ℕ} (hRA : (farRA I).farMap.IsNode v) (hsph : sph.M.IsNode v) :
    v ∈ ft I := by
  have hnds := mem_ft_of_nds I
  have hW1e := hnds.1 _ (I.W1.hlast ▸ List.getElem_mem _)
  have hW4s := hnds.2.2.1 _ (I.W4.hfirst ▸ List.getElem_mem _)
  have hSA1s := hnds.2.2.2.1 _ (I.SA1.hfirst ▸ List.getElem_mem _)
  have hSA1e := hnds.2.2.2.1 _ (I.SA1.hlast ▸ List.getElem_mem _)
  have hW3e := hnds.2.2.2.2.1 _ (I.W3.hlast ▸ List.getElem_mem _)
  have hW2s := hnds.2.2.2.2.2.2.1 _ (I.W2.hfirst ▸ List.getElem_mem _)
  have hSA2s := hnds.2.2.2.2.2.2.2 _ (I.SA2.hfirst ▸ List.getElem_mem _)
  have hSA2e := hnds.2.2.2.2.2.2.2 _ (I.SA2.hlast ▸ List.getElem_mem _)
  have hW1_lt : (I.Ωa.rotate I.shift).idxOf I.W1.endLab < (I.Ωa.rotate I.shift).idxOf I.W1.startLab := by
    rw [idxOf_Ωa_rot_inXA I I.W1_ends.2, idxOf_Ωa_rot_inXB I I.W1_ends.1]
    have := List.idxOf_lt_length_of_mem I.W1_ends.2; wr_omega
  have hW2_lt : (I.Ωa.rotate I.shift).idxOf I.W2.endLab < (I.Ωa.rotate I.shift).idxOf I.W2.startLab := by
    rw [idxOf_Ωa_rot_inXB I I.W2_ends.2, idxOf_Ωa_rot_inYA I I.W2_ends.1]
    have := List.idxOf_lt_length_of_mem I.W2_ends.2; wr_omega
  have hW3_lt : (I.Ωa.rotate I.shift).idxOf I.W3.endLab < (I.Ωa.rotate I.shift).idxOf I.W3.startLab := by
    rw [idxOf_Ωa_rot_inYA I I.W3_ends.2, idxOf_Ωa_rot_inYB I I.W3_ends.1]
    have := List.idxOf_lt_length_of_mem I.W3_ends.2; wr_omega
  have hW4_lt : (I.Ωa.rotate I.shift).idxOf I.W4.startLab < (I.Ωa.rotate I.shift).idxOf I.W4.endLab := by
    rw [idxOf_Ωa_rot_inXA I I.W4_ends.1, idxOf_Ωa_rot_inYB I I.W4_ends.2]
    have := List.idxOf_lt_length_of_mem I.W4_ends.1; wr_omega
  rcases sph_isNode_imp I hsph with hW1 | hSB1 | hW4 | hSA1 | hW3 | hSB2 | hW2 | hSA2
  · have hsh : v ∈ XbA I ++ YbA I := by
      simpa [XbA, YbA, List.append_assoc] using I.shared_A v (Or.inl (node_of_piece I.W1 hW1)) (Or.inl ((farRA I).farMap_isNode_imp hRA))
    have hΩa := mem_Ωa_of_banksA I hsh; have hΩA := mem_ΩA_of_banksA I hsh
    have hvRA : v ∈ (farRA I).ν := by by_contra hn; exact (farRA I).not_farMap_isNode_of_mem_Ω hΩA hn hRA
    have hvW1 : v ∈ I.W1.ν := FourChordFar.mem_chord_ν_of_piece_node I.W1 hΩa hW1
    have hbd := chord_ν_rot_nonwrap I.W1 I.shift hW1_lt hvW1 hΩa
    rcases mem_farRA_ν_in_ΩA I hvRA hΩA with ⟨hx, _, hx2⟩ | ⟨hy, _, _⟩
    · rw [idxOf_Ωa_rot_inXA I hx, idxOf_Ωa_rot_inXA I I.W1_ends.2, idxOf_Ωa_rot_inXB I I.W1_ends.1] at hbd
      exact seg_ft_between I (XbA_nd I) (inXA_nd I) I.SA2_ends.2 I.W1_ends.2 hSA2e hW1e
        (fun _ hu => ft_seg_SA2_W1 I hu) hx (Or.inr ⟨by wr_omega, hx2⟩)
    · rw [idxOf_Ωa_rot_inYA I hy, idxOf_Ωa_rot_inXA I I.W1_ends.2, idxOf_Ωa_rot_inXB I I.W1_ends.1] at hbd
      have := List.idxOf_lt_length_of_mem I.W1_ends.1; wr_omega
  · exact absurd (Or.inl (node_of_piece I.SB1 hSB1)) (I.shared_AB v (Or.inl ((farRA I).farMap_isNode_imp hRA)))
  · have hsh : v ∈ XbA I ++ YbA I := by
      simpa [XbA, YbA, List.append_assoc] using I.shared_A v (Or.inl (node_of_piece I.W4 hW4)) (Or.inl ((farRA I).farMap_isNode_imp hRA))
    have hΩa := mem_Ωa_of_banksA I hsh; have hΩA := mem_ΩA_of_banksA I hsh
    have hvRA : v ∈ (farRA I).ν := by by_contra hn; exact (farRA I).not_farMap_isNode_of_mem_Ω hΩA hn hRA
    have hvW4 : v ∈ I.W4.ν := FourChordFar.mem_chord_ν_of_piece_node I.W4 hΩa hW4
    have hbd := chord_ν_rot_wrap I.W4 I.shift hW4_lt hvW4 hΩa
    rcases mem_farRA_ν_in_ΩA I hvRA hΩA with ⟨hx, hx1, _⟩ | ⟨hy, _, _⟩
    · rw [idxOf_Ωa_rot_inXA I hx, idxOf_Ωa_rot_inXA I I.W4_ends.1, idxOf_Ωa_rot_inYB I I.W4_ends.2] at hbd
      have := List.idxOf_lt_length_of_mem hx
      exact seg_ft_between I (XbA_nd I) (inXA_nd I) I.W4_ends.1 I.SA1_ends.1 hW4s hSA1s
        (fun _ hu => ft_seg_W4_SA1 I hu) hx (Or.inr ⟨hx1, by wr_omega⟩)
    · rw [idxOf_Ωa_rot_inYA I hy, idxOf_Ωa_rot_inXA I I.W4_ends.1, idxOf_Ωa_rot_inYB I I.W4_ends.2] at hbd
      have := List.idxOf_lt_length_of_mem I.W4_ends.1; have := List.idxOf_lt_length_of_mem hy; wr_omega
  · exact hnds.2.2.2.1 v ((farRA I).mem_ch2_nds_of_far_and_piece hRA hSA1)
  · have hsh : v ∈ XbA I ++ YbA I := by
      simpa [XbA, YbA, List.append_assoc] using I.shared_A v (Or.inl (node_of_piece I.W3 hW3)) (Or.inl ((farRA I).farMap_isNode_imp hRA))
    have hΩa := mem_Ωa_of_banksA I hsh; have hΩA := mem_ΩA_of_banksA I hsh
    have hvRA : v ∈ (farRA I).ν := by by_contra hn; exact (farRA I).not_farMap_isNode_of_mem_Ω hΩA hn hRA
    have hvW3 : v ∈ I.W3.ν := FourChordFar.mem_chord_ν_of_piece_node I.W3 hΩa hW3
    have hbd := chord_ν_rot_nonwrap I.W3 I.shift hW3_lt hvW3 hΩa
    rcases mem_farRA_ν_in_ΩA I hvRA hΩA with ⟨hx, _, _⟩ | ⟨hy, _, hy2⟩
    · rw [idxOf_Ωa_rot_inXA I hx, idxOf_Ωa_rot_inYA I I.W3_ends.2, idxOf_Ωa_rot_inYB I I.W3_ends.1] at hbd
      have := List.idxOf_lt_length_of_mem hx; wr_omega
    · rw [idxOf_Ωa_rot_inYA I hy, idxOf_Ωa_rot_inYA I I.W3_ends.2, idxOf_Ωa_rot_inYB I I.W3_ends.1] at hbd
      exact seg_ft_between I (YbA_nd I) (inYA_nd I) I.SA1_ends.2 I.W3_ends.2 hSA1e hW3e
        (fun _ hu => ft_seg_SA1_W3 I hu) hy (Or.inr ⟨by wr_omega, hy2⟩)
  · exact absurd (Or.inl (node_of_piece I.SB2 hSB2)) (I.shared_AB v (Or.inl ((farRA I).farMap_isNode_imp hRA)))
  · have hsh : v ∈ XbA I ++ YbA I := by
      simpa [XbA, YbA, List.append_assoc] using I.shared_A v (Or.inl (node_of_piece I.W2 hW2)) (Or.inl ((farRA I).farMap_isNode_imp hRA))
    have hΩa := mem_Ωa_of_banksA I hsh; have hΩA := mem_ΩA_of_banksA I hsh
    have hvRA : v ∈ (farRA I).ν := by by_contra hn; exact (farRA I).not_farMap_isNode_of_mem_Ω hΩA hn hRA
    have hvW2 : v ∈ I.W2.ν := FourChordFar.mem_chord_ν_of_piece_node I.W2 hΩa hW2
    have hbd := chord_ν_rot_nonwrap I.W2 I.shift hW2_lt hvW2 hΩa
    rcases mem_farRA_ν_in_ΩA I hvRA hΩA with ⟨hx, _, _⟩ | ⟨hy, hy1, _⟩
    · rw [idxOf_Ωa_rot_inXA I hx, idxOf_Ωa_rot_inXB I I.W2_ends.2, idxOf_Ωa_rot_inYA I I.W2_ends.1] at hbd
      have := List.idxOf_lt_length_of_mem hx; wr_omega
    · rw [idxOf_Ωa_rot_inYA I hy, idxOf_Ωa_rot_inXB I I.W2_ends.2, idxOf_Ωa_rot_inYA I I.W2_ends.1] at hbd
      exact seg_ft_between I (YbA_nd I) (inYA_nd I) I.W2_ends.1 I.SA2_ends.1 hW2s hSA2s
        (fun _ hu => ft_seg_W2_SA2 I hu) hy (Or.inr ⟨hy1, by wr_omega⟩)
  · exact hnds.2.2.2.2.2.2.2 v ((farRA I).mem_ch1_nds_of_far_and_piece hRA hSA2)

private theorem paste4_disj_farRB {v : ℕ} (hRB : (farRB I).farMap.IsNode v) (hsph : sph.M.IsNode v) :
    v ∈ ft I := by
  have hnds := mem_ft_of_nds I
  have hW1s := hnds.1 _ (I.W1.hfirst ▸ List.getElem_mem _)
  have hSB1s := hnds.2.1 _ (I.SB1.hfirst ▸ List.getElem_mem _)
  have hSB1e := hnds.2.1 _ (I.SB1.hlast ▸ List.getElem_mem _)
  have hW4e := hnds.2.2.1 _ (I.W4.hlast ▸ List.getElem_mem _)
  have hW3s := hnds.2.2.2.2.1 _ (I.W3.hfirst ▸ List.getElem_mem _)
  have hSB2s := hnds.2.2.2.2.2.1 _ (I.SB2.hfirst ▸ List.getElem_mem _)
  have hSB2e := hnds.2.2.2.2.2.1 _ (I.SB2.hlast ▸ List.getElem_mem _)
  have hW2e := hnds.2.2.2.2.2.2.1 _ (I.W2.hlast ▸ List.getElem_mem _)
  have hW1_lt : (I.Ωa.rotate I.shift).idxOf I.W1.endLab < (I.Ωa.rotate I.shift).idxOf I.W1.startLab := by
    rw [idxOf_Ωa_rot_inXA I I.W1_ends.2, idxOf_Ωa_rot_inXB I I.W1_ends.1]
    have := List.idxOf_lt_length_of_mem I.W1_ends.2; wr_omega
  have hW2_lt : (I.Ωa.rotate I.shift).idxOf I.W2.endLab < (I.Ωa.rotate I.shift).idxOf I.W2.startLab := by
    rw [idxOf_Ωa_rot_inXB I I.W2_ends.2, idxOf_Ωa_rot_inYA I I.W2_ends.1]
    have := List.idxOf_lt_length_of_mem I.W2_ends.2; wr_omega
  have hW3_lt : (I.Ωa.rotate I.shift).idxOf I.W3.endLab < (I.Ωa.rotate I.shift).idxOf I.W3.startLab := by
    rw [idxOf_Ωa_rot_inYA I I.W3_ends.2, idxOf_Ωa_rot_inYB I I.W3_ends.1]
    have := List.idxOf_lt_length_of_mem I.W3_ends.2; wr_omega
  have hW4_lt : (I.Ωa.rotate I.shift).idxOf I.W4.startLab < (I.Ωa.rotate I.shift).idxOf I.W4.endLab := by
    rw [idxOf_Ωa_rot_inXA I I.W4_ends.1, idxOf_Ωa_rot_inYB I I.W4_ends.2]
    have := List.idxOf_lt_length_of_mem I.W4_ends.1; wr_omega
  rcases sph_isNode_imp I hsph with hW1 | hSB1 | hW4 | hSA1 | hW3 | hSB2 | hW2 | hSA2
  · have hsh : v ∈ XbB I ++ YbB I := by
      simpa [XbB, YbB, List.append_assoc] using I.shared_B v (Or.inl (node_of_piece I.W1 hW1)) (Or.inl ((farRB I).farMap_isNode_imp hRB))
    have hΩa := mem_Ωa_of_banksB I hsh; have hΩB := mem_ΩB_of_banksB I hsh
    have hvRB : v ∈ (farRB I).ν := by by_contra hn; exact (farRB I).not_farMap_isNode_of_mem_Ω hΩB hn hRB
    have hvW1 : v ∈ I.W1.ν := FourChordFar.mem_chord_ν_of_piece_node I.W1 hΩa hW1
    have hbd := chord_ν_rot_nonwrap I.W1 I.shift hW1_lt hvW1 hΩa
    rcases mem_farRB_ν_in_ΩB I hvRB hΩB with ⟨hx, hx1, _⟩ | ⟨hy, _, _⟩
    · rw [idxOf_Ωa_rot_inXB I hx, idxOf_Ωa_rot_inXA I I.W1_ends.2, idxOf_Ωa_rot_inXB I I.W1_ends.1] at hbd
      exact seg_ft_between I (XbB_nd I) (inXB_nd I) I.W1_ends.1 I.SB1_ends.1 hW1s hSB1s
        (fun _ hu => ft_seg_W1_SB1 I hu) hx (Or.inr ⟨hx1, by wr_omega⟩)
    · rw [idxOf_Ωa_rot_inYB I hy, idxOf_Ωa_rot_inXA I I.W1_ends.2, idxOf_Ωa_rot_inXB I I.W1_ends.1] at hbd
      have := List.idxOf_lt_length_of_mem I.W1_ends.1; wr_omega
  · exact hnds.2.1 v ((farRB I).mem_ch2_nds_of_far_and_piece hRB hSB1)
  · have hsh : v ∈ XbB I ++ YbB I := by
      simpa [XbB, YbB, List.append_assoc] using I.shared_B v (Or.inl (node_of_piece I.W4 hW4)) (Or.inl ((farRB I).farMap_isNode_imp hRB))
    have hΩa := mem_Ωa_of_banksB I hsh; have hΩB := mem_ΩB_of_banksB I hsh
    have hvRB : v ∈ (farRB I).ν := by by_contra hn; exact (farRB I).not_farMap_isNode_of_mem_Ω hΩB hn hRB
    have hvW4 : v ∈ I.W4.ν := FourChordFar.mem_chord_ν_of_piece_node I.W4 hΩa hW4
    have hbd := chord_ν_rot_wrap I.W4 I.shift hW4_lt hvW4 hΩa
    rcases mem_farRB_ν_in_ΩB I hvRB hΩB with ⟨hx, _, _⟩ | ⟨hy, _, hy2⟩
    · rw [idxOf_Ωa_rot_inXB I hx, idxOf_Ωa_rot_inXA I I.W4_ends.1, idxOf_Ωa_rot_inYB I I.W4_ends.2] at hbd
      have := List.idxOf_lt_length_of_mem I.W4_ends.1; have := List.idxOf_lt_length_of_mem hx; wr_omega
    · rw [idxOf_Ωa_rot_inYB I hy, idxOf_Ωa_rot_inXA I I.W4_ends.1, idxOf_Ωa_rot_inYB I I.W4_ends.2] at hbd
      have := List.idxOf_lt_length_of_mem I.W4_ends.1
      exact seg_ft_between I (YbB_nd I) (inYB_nd I) I.SB1_ends.2 I.W4_ends.2 hSB1e hW4e
        (fun _ hu => ft_seg_SB1_W4 I hu) hy (Or.inr ⟨by wr_omega, hy2⟩)
  · exact absurd (Or.inl ((farRB I).farMap_isNode_imp hRB)) (I.shared_AB v (Or.inl (node_of_piece I.SA1 hSA1)))
  · have hsh : v ∈ XbB I ++ YbB I := by
      simpa [XbB, YbB, List.append_assoc] using I.shared_B v (Or.inl (node_of_piece I.W3 hW3)) (Or.inl ((farRB I).farMap_isNode_imp hRB))
    have hΩa := mem_Ωa_of_banksB I hsh; have hΩB := mem_ΩB_of_banksB I hsh
    have hvRB : v ∈ (farRB I).ν := by by_contra hn; exact (farRB I).not_farMap_isNode_of_mem_Ω hΩB hn hRB
    have hvW3 : v ∈ I.W3.ν := FourChordFar.mem_chord_ν_of_piece_node I.W3 hΩa hW3
    have hbd := chord_ν_rot_nonwrap I.W3 I.shift hW3_lt hvW3 hΩa
    rcases mem_farRB_ν_in_ΩB I hvRB hΩB with ⟨hx, _, _⟩ | ⟨hy, hy1, _⟩
    · rw [idxOf_Ωa_rot_inXB I hx, idxOf_Ωa_rot_inYA I I.W3_ends.2, idxOf_Ωa_rot_inYB I I.W3_ends.1] at hbd
      have := List.idxOf_lt_length_of_mem hx; wr_omega
    · rw [idxOf_Ωa_rot_inYB I hy, idxOf_Ωa_rot_inYA I I.W3_ends.2, idxOf_Ωa_rot_inYB I I.W3_ends.1] at hbd
      exact seg_ft_between I (YbB_nd I) (inYB_nd I) I.W3_ends.1 I.SB2_ends.1 hW3s hSB2s
        (fun _ hu => ft_seg_W3_SB2 I hu) hy (Or.inr ⟨hy1, by wr_omega⟩)
  · exact hnds.2.2.2.2.2.1 v ((farRB I).mem_ch1_nds_of_far_and_piece hRB hSB2)
  · have hsh : v ∈ XbB I ++ YbB I := by
      simpa [XbB, YbB, List.append_assoc] using I.shared_B v (Or.inl (node_of_piece I.W2 hW2)) (Or.inl ((farRB I).farMap_isNode_imp hRB))
    have hΩa := mem_Ωa_of_banksB I hsh; have hΩB := mem_ΩB_of_banksB I hsh
    have hvRB : v ∈ (farRB I).ν := by by_contra hn; exact (farRB I).not_farMap_isNode_of_mem_Ω hΩB hn hRB
    have hvW2 : v ∈ I.W2.ν := FourChordFar.mem_chord_ν_of_piece_node I.W2 hΩa hW2
    have hbd := chord_ν_rot_nonwrap I.W2 I.shift hW2_lt hvW2 hΩa
    rcases mem_farRB_ν_in_ΩB I hvRB hΩB with ⟨hx, _, hx2⟩ | ⟨hy, _, _⟩
    · rw [idxOf_Ωa_rot_inXB I hx, idxOf_Ωa_rot_inXB I I.W2_ends.2, idxOf_Ωa_rot_inYA I I.W2_ends.1] at hbd
      exact seg_ft_between I (XbB_nd I) (inXB_nd I) I.SB2_ends.2 I.W2_ends.2 hSB2e hW2e
        (fun _ hu => ft_seg_SB2_W2 I hu) hx (Or.inr ⟨by wr_omega, hx2⟩)
    · rw [idxOf_Ωa_rot_inYB I hy, idxOf_Ωa_rot_inXB I I.W2_ends.2, idxOf_Ωa_rot_inYA I I.W2_ends.1] at hbd
      have := List.idxOf_lt_length_of_mem I.W2_ends.1; wr_omega
  · exact absurd (Or.inl ((farRB I).farMap_isNode_imp hRB)) (I.shared_AB v (Or.inl (node_of_piece I.SA2 hSA2)))

theorem paste4_disj {v : ℕ}
    (h3 : v ∈ skelLabs I ∨ (farA I).farMap.IsNode v ∨ (farRA I).farMap.IsNode v ∨ (farRB I).farMap.IsNode v)
    (hsph : sph.M.IsNode v) : v ∈ fOpenLabs I := by
  rw [mem_fOpenLabs_iff]
  rcases h3 with hB | hA | hRA | hRB
  · rcases mem_skelLabs_imp_far I hB with hO | hR1 | hR2
    · exact paste4_disj_farA I (farA_isNode_of_mem_ν I ((mem_fOuterLabs_iff I).mp hO)) hsph
    · exact paste4_disj_farRA I (farRA_isNode_of_mem_ν I ((mem_fRect1Labs_iff I).mp hR1)) hsph
    · exact paste4_disj_farRB I (farRB_isNode_of_mem_ν I ((mem_fRect2Labs_iff I).mp hR2)) hsph
  · exact paste4_disj_farA I hA hsph
  · exact paste4_disj_farRA I hRA hsph
  · exact paste4_disj_farRB I hRB hsph

end

end MinorDecomp.HandleHost

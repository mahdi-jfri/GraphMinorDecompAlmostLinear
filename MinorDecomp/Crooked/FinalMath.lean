module

public import MinorDecomp.Crooked.CropLoopAlgo
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Mathematical Helpers for Finalization of Lemma 12.1
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: Shared validity predicate and pure finalization helpers -/

/-- Shared postcondition on a chosen list of `q` segment indices `chosen`, ready for `emitFinalTx`
and certifying that `chosenTx Ps segs chosen` is a proper crooked transaction of order `q` with
encoding length bounded by `2 * |(Transaction.mk Ps).encode| + 3 * q + 1`. -/
def ChosenTxValid (S : Society) (u q : ℕ) (Ps : List Path)
    (_F : TrimmedSegFamily S u Ps) (segs : List PathSeg) (chosen : List ℕ) : Prop :=
  chosen.length = q ∧
  (∀ g ∈ chosen, g < segs.length ∧
    let s := segs.getD g ⟨0, 0, 0, 0, 0, false⟩
    s.pathIdx < Ps.length ∧
    let P := Ps.getD s.pathIdx ⟨[], []⟩
    P.verts.length = P.edges.length + 1 ∧ s.lo < s.hi ∧ s.hi < P.verts.length) ∧
  let T := chosenTx Ps segs chosen
  T.IsTransaction S ∧ T.IsCrooked S.sites ∧ T.paths.length = q ∧
  T.encode.length ≤ 2 * (Transaction.mk Ps).encode.length + 3 * q + 1

/-- Encoding length of `chosenTx Ps segs chosen` is at most `2 * |txWords| + 3 * q + 1` whenever
it forms a valid transaction of sub-paths of `Ps`. -/
theorem chosenTx_encode_length_le {S : Society} {u q : ℕ} {Ps : List Path}
    {_F : TrimmedSegFamily S u Ps} {segs : List PathSeg} {chosen : List ℕ}
    (hlen : chosen.length = q)
    (hvalid : ∀ g ∈ chosen, g < segs.length ∧
      let s := segs.getD g ⟨0, 0, 0, 0, 0, false⟩
      s.pathIdx < Ps.length ∧
      let P := Ps.getD s.pathIdx ⟨[], []⟩
      P.verts.length = P.edges.length + 1 ∧ s.lo < s.hi ∧ s.hi < P.verts.length)
    (hT : (chosenTx Ps segs chosen).IsTransaction S) :
    (chosenTx Ps segs chosen).encode.length ≤ 2 * (Transaction.mk Ps).encode.length + 3 * q + 1 := by
  wr_set T := chosenTx Ps segs chosen
  have hT_nodup : (T.paths.flatMap Path.verts).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun P hP => (hT.1 P hP).1.2.1, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij v hv1 hv2
    exact hT.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun h => by have := congrArg Fin.val h; simp at this; wr_omega) v hv1 hv2
  have hT_sub : ∀ v ∈ T.paths.flatMap Path.verts, v ∈ Ps.flatMap Path.verts := by
    intro v hv
    obtain ⟨Q, hQ, hvQ⟩ := List.mem_flatMap.mp hv
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hQ
    obtain ⟨_, hsp, _, hlo_hi, hhi_lt⟩ := hvalid g hg
    wr_set s := segs.getD g ⟨0, 0, 0, 0, 0, false⟩
    have hP_eq : Ps.getD s.pathIdx ⟨[], []⟩ = Ps[s.pathIdx]'hsp := List.getD_eq_getElem _ _ hsp
    dsimp only at hvQ
    rw [hP_eq] at hvQ hhi_lt
    obtain ⟨idx, hidx, _, _, rfl⟩ := (slicePath_mem_verts_iff (le_of_lt hlo_hi) hhi_lt).mp hvQ
    exact List.mem_flatMap.mpr ⟨Ps[s.pathIdx]'hsp, List.getElem_mem hsp, List.getElem_mem hidx⟩
  have hverts_le : (T.paths.flatMap Path.verts).length ≤ (Ps.flatMap Path.verts).length := by
    have hsub : (T.paths.flatMap Path.verts).toFinset ⊆ (Ps.flatMap Path.verts).toFinset :=
      fun v hv => List.mem_toFinset.mpr (hT_sub v (List.mem_toFinset.mp hv))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hT_nodup] at hcard
    exact hcard.trans (List.toFinset_card_le _)
  have hPs_verts_le : (Ps.flatMap Path.verts).length ≤ (Transaction.mk Ps).encode.length := by
    have haux : ∀ L : List Path, (L.flatMap Path.verts).length ≤ (L.flatMap Path.encode).length := by
      intro L; induction L with
      | nil => simp
      | cons P tl ih =>
        simp only [List.flatMap_cons, List.length_append, path_encode_length]; wr_omega
    have h1 := haux Ps
    simp only [Transaction.encode, List.length_cons]; wr_omega
  have hT_enc_le : (T.paths.flatMap Path.encode).length ≤
      2 * (T.paths.flatMap Path.verts).length + 3 * T.paths.length := by
    have haux : ∀ L : List Path, (∀ P ∈ L, P.verts.length = P.edges.length + 1) →
        (L.flatMap Path.encode).length ≤ 2 * (L.flatMap Path.verts).length + 3 * L.length := by
      intro L hL; induction L with
      | nil => simp
      | cons P tl ih =>
        have hP := hL P List.mem_cons_self
        have htl := ih (fun Q hQ => hL Q (List.mem_cons_of_mem _ hQ))
        simp only [List.flatMap_cons, List.length_append, List.length_cons, path_encode_length]; wr_omega
    apply haux
    intro Q hQ
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hQ
    obtain ⟨_, _, hPe, hlo_hi, hhi_lt⟩ := hvalid g hg
    rw [slicePath_verts_length (le_of_lt hlo_hi) hhi_lt,
      slicePath_edges_length (le_of_lt hlo_hi) (by wr_omega)]
  have hT_len : T.encode.length = 1 + (T.paths.flatMap Path.encode).length := by
    simp [Transaction.encode]; wr_omega
  have hTq : T.paths.length = q := by simp [T, chosenTx, hlen]
  wr_omega

/-- Pure predicate matching `touches4`: whether `(a, b)` touches `{e0, e1, e2, e3}`. -/
def touches4Bool (a b e0 e1 e2 e3 : ℕ) : Bool :=
  a == e0 || a == e1 || a == e2 || a == e3 ||
  b == e0 || b == e1 || b == e2 || b == e3

/-- Pure helper for four-extremes thinning: given `VisitInv` with `totalVisits slices = 0` and
crooked split `s < u`, the list of `q` segment indices produced by `finalizeThin` satisfies
`ChosenTxValid`! -/
theorem finalizeThin_chosen_valid {S : Society} (hS : S.IsValid) {q : ℕ} (hq : 4 ≤ q)
    {Ps : List Path} (F : TrimmedSegFamily S (2 * q - 2) Ps)
    {segs : List PathSeg} {chainBase : Fin (2 * q - 2) → ℕ}
    (hPs_len : Ps.length = 2 * q - 2)
    (hPs_pe : ∀ k (hk : k < Ps.length), (Ps[k]'hk).verts.length = (Ps[k]'hk).edges.length + 1)
    (hbase_le : ∀ p : Fin (2 * q - 2), chainBase p + (F.chains p).length ≤ segs.length)
    (hbase_get : ∀ p : Fin (2 * q - 2), ∀ j (hj : j < (F.chains p).length),
      segs.getD (chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj)
    {slices : List (ℕ × ℕ)} (hinv : VisitInv S (2 * q - 2) Ps F segs chainBase slices)
    (htv0 : totalVisits slices = 0) :
    let u := 2 * q - 2
    let idxPairs := sliceIdxPairs segs slices
    let s := findCrookedSplitIdx idxPairs
    let E := insertionSort (pairEnds idxPairs)
    let e0 := E.getD s 0
    let e1 := E.getD (s + u - 1) 0
    let e2 := E.getD (s + u) 0
    let e3 := E.getD (if s = 0 then 2 * u - 1 else s - 1) 0
    let touches (k : ℕ) : Bool :=
      let p := idxPairs.getD k (0, 0)
      touches4Bool p.1 p.2 e0 e1 e2 e3
    let req := (List.range u).filter touches
    let opt := (List.range u).filter (fun k => !touches k)
    let chosen := (req ++ opt.take (q - req.length)).map fun k => (slices.getD k (0, 0)).1
    s < u ∧ req.length ≤ 4 ∧ req.length + opt.length = u ∧
    ChosenTxValid S u q Ps F segs chosen := by
  obtain ⟨hlen, hvalid, hdisj, hnd, hlt, hcr⟩ := hinv
  let u := 2 * q - 2
  wr_set idxPairs := sliceIdxPairs segs slices
  have hidx_len : idxPairs.length = u := by simp [idxPairs, sliceIdxPairs, hlen, u]
  have hs_lt : findCrookedSplitIdx idxPairs < u := by
    rw [← hidx_len]; exact (findCrookedSplitIdx_lt_iff hS.2.1 (by wr_omega) hnd hlt).mpr hcr
  have hok : isCrookedSplitAt idxPairs.length (insertionSort (pairEnds idxPairs)) idxPairs
      (findCrookedSplitIdx idxPairs) = true :=
    findCrookedSplitIdx_valid (by wr_omega)
  wr_set s := findCrookedSplitIdx idxPairs
  wr_set E := insertionSort (pairEnds idxPairs)
  wr_set e0 := E.getD s 0
  wr_set e1 := E.getD (s + u - 1) 0
  wr_set e2 := E.getD (s + u) 0
  wr_set e3 := E.getD (if s = 0 then 2 * u - 1 else s - 1) 0
  let touches (k : ℕ) : Bool :=
    let p := idxPairs.getD k (0, 0)
    touches4Bool p.1 p.2 e0 e1 e2 e3
  wr_set req := (List.range u).filter touches
  wr_set opt := (List.range u).filter (fun k => !touches k)
  have hunit : ∀ k (hk : k < u), (slices[k]'(by wr_omega)).2 = (slices[k]'(by wr_omega)).1 + 1 := by
    intro k hk
    have hge := (hvalid k hk).choose_spec.2.1
    have h0 : (slices[k]'(by wr_omega)).2 - (slices[k]'(by wr_omega)).1 - 1 = 0 := by
      have hmem : (slices[k]'(by wr_omega)).2 - (slices[k]'(by wr_omega)).1 - 1 ∈
          slices.map (fun sl => sl.2 - sl.1 - 1) :=
        List.mem_map.mpr ⟨_, List.getElem_mem (by wr_omega), rfl⟩
      exact Nat.eq_zero_of_le_zero (htv0 ▸ List.le_sum_of_mem hmem)
    wr_omega
  have hreq_le : req.length ≤ 4 := by
    have hinj : ∀ k1 (hk1 : k1 ∈ req) k2 (hk2 : k2 ∈ req), k1 ≠ k2 →
        ∀ v ∈ [(idxPairs[k1]'(by have := List.mem_range.mp (List.mem_filter.mp hk1).1; wr_omega)).1,
               (idxPairs[k1]'(by have := List.mem_range.mp (List.mem_filter.mp hk1).1; wr_omega)).2],
        v ∉ [(idxPairs[k2]'(by have := List.mem_range.mp (List.mem_filter.mp hk2).1; wr_omega)).1,
             (idxPairs[k2]'(by have := List.mem_range.mp (List.mem_filter.mp hk2).1; wr_omega)).2] := by
      intro k1 hk1 k2 hk2 hne v hv1 hv2
      have h1 : k1 < idxPairs.length := by have := List.mem_range.mp (List.mem_filter.mp hk1).1; wr_omega
      have h2 : k2 < idxPairs.length := by have := List.mem_range.mp (List.mem_filter.mp hk2).1; wr_omega
      have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hnd).2
      rcases lt_or_gt_of_ne hne with h | h
      · exact hpw k1 k2 h1 h2 h hv1 hv2
      · exact hpw k2 k1 h2 h1 h hv2 hv1
    let pick (k : ℕ) : ℕ :=
      let p := idxPairs.getD k (0, 0)
      if p.1 = e0 ∨ p.1 = e1 ∨ p.1 = e2 ∨ p.1 = e3 then p.1 else p.2
    have hpick_sub : req.toFinset.image pick ⊆ ({e0, e1, e2, e3} : Finset ℕ) := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      have ht := (List.mem_filter.mp (List.mem_toFinset.mp hk)).2
      simp only [touches, touches4Bool, Bool.or_eq_true, beq_iff_eq] at ht
      dsimp only [pick]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      split_ifs with h
      · exact h
      · push Not at h; rcases ht with (((((((h' | h') | h') | h') | h') | h') | h') | h') <;> simp_all
    have hpick_inj : Set.InjOn pick req.toFinset := by
      intro k1 hk1 k2 hk2 heq
      by_contra hne
      have h1 := List.mem_toFinset.mp hk1; have h2 := List.mem_toFinset.mp hk2
      have hk1_lt : k1 < idxPairs.length := by have := List.mem_range.mp (List.mem_filter.mp h1).1; wr_omega
      have hk2_lt : k2 < idxPairs.length := by have := List.mem_range.mp (List.mem_filter.mp h2).1; wr_omega
      have hm1 : pick k1 ∈ [idxPairs[k1].1, idxPairs[k1].2] := by
        dsimp only [pick]; rw [List.getD_eq_getElem _ _ hk1_lt]; split_ifs <;> simp
      have hm2 : pick k2 ∈ [idxPairs[k2].1, idxPairs[k2].2] := by
        dsimp only [pick]; rw [List.getD_eq_getElem _ _ hk2_lt]; split_ifs <;> simp
      exact hinj k1 h1 k2 h2 hne (pick k1) hm1 (heq ▸ hm2)
    have hcard := Finset.card_le_card hpick_sub
    rw [Finset.card_image_of_injOn hpick_inj, List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hcard
    have h4 : ({e0, e1, e2, e3} : Finset ℕ).card ≤ 4 := by
      calc ({e0, e1, e2, e3} : Finset ℕ).card ≤ ({e1, e2, e3} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({e2, e3} : Finset ℕ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({e3} : Finset ℕ).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    exact hcard.trans h4
  have hsum_ro : req.length + opt.length = u := by
    have haux : ∀ (l : List ℕ) (p : ℕ → Bool),
        (l.filter p).length + (l.filter fun x => !p x).length = l.length := fun l p => by
      induction l with
      | nil => simp
      | cons x xs ih => cases hp : p x <;> simp [hp] <;> wr_omega
    simpa [req, opt] using haux (List.range u) touches
  let keptIdx := req ++ opt.take (q - req.length)
  have hkept_len : keptIdx.length = q := by simp [keptIdx]; wr_omega
  have hkept_nd : keptIdx.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_range.filter _, (List.nodup_range.filter _).sublist (List.take_sublist _ _),
      fun a ha b hb hab => by
        subst hab
        have h1 := (List.mem_filter.mp ha).2
        have h2 := (List.mem_filter.mp (List.mem_of_mem_take hb)).2
        simp [h1] at h2⟩
  have hkept_lt : ∀ k ∈ keptIdx, k < u := fun k hk => by
    rcases List.mem_append.mp hk with h | h
    · exact List.mem_range.mp (List.mem_filter.mp h).1
    · exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take h)).1
  let chosen := keptIdx.map fun k => (slices.getD k (0, 0)).1
  have hsub_eq : (chosen.map fun g =>
      let s := segs.getD g ⟨0, 0, 0, 0, 0, false⟩; (s.startPos, s.endPos)) =
      keptIdx.map fun k => idxPairs.getD k (0, 0) := by
    apply List.ext_getElem (by simp [chosen])
    intro t ht _
    have ht' : t < keptIdx.length := by simpa [chosen] using ht
    have hk := hkept_lt (keptIdx[t]'ht') (List.getElem_mem ht')
    simp only [chosen, List.getElem_map]
    rw [List.getD_eq_getElem slices (0, 0) (by wr_omega),
      List.getD_eq_getElem idxPairs (0, 0) (by wr_omega)]
    simp only [idxPairs, sliceIdxPairs, List.getElem_map, hunit _ hk, Nat.add_sub_cancel]
  have hsub_nd : (pairEnds (keptIdx.map fun k => idxPairs.getD k (0, 0))).Nodup := by
    rw [pairEnds, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun k hk => ?_, ?_⟩
    · have hku := hkept_lt k hk
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact (List.nodup_flatMap.mp hnd).1 _ (List.getElem_mem (by wr_omega))
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab v hv1 hv2
      have hka := hkept_lt _ (List.getElem_mem ha); have hkb := hkept_lt _ (List.getElem_mem hb)
      dsimp only at hv1 hv2
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hv1
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hv2
      have hne : keptIdx[a]'ha ≠ keptIdx[b]'hb := fun h => Nat.ne_of_lt hab ((List.Nodup.getElem_inj_iff hkept_nd).mp h)
      have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hnd).2
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact hpw _ _ (by wr_omega) (by wr_omega) hlt' hv1 hv2
      · exact hpw _ _ (by wr_omega) (by wr_omega) hgt' hv2 hv1
  have hex_mem : ∀ e, (e = e0 ∨ e = e1 ∨ e = e2 ∨ e = e3) → e ∈ pairEnds idxPairs →
      e ∈ pairEnds (keptIdx.map fun k => idxPairs.getD k (0, 0)) := by
    intro e he hmem
    obtain ⟨p, hp, hpe⟩ := mem_pairEnds_iff.mp hmem
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hku : k < u := by wr_omega
    have hkt : touches k = true := by
      simp only [touches, touches4Bool, List.getD_eq_getElem idxPairs (0, 0) hk, Bool.or_eq_true, beq_iff_eq]
      rcases hpe with h1 | h1 <;> rcases he with rfl | rfl | rfl | rfl <;> simp [h1]
    have hk_in : k ∈ keptIdx := List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_range.mpr hku, hkt⟩)
    exact mem_pairEnds_iff.mpr ⟨idxPairs.getD k (0, 0), List.mem_map.mpr ⟨k, hk_in, rfl⟩, by
      rw [List.getD_eq_getElem idxPairs (0, 0) hk]; exact hpe⟩
  have hE_perm := insertionSort_perm (pairEnds idxPairs)
  have hE_len : E.length = 2 * u := by rw [hE_perm.length_eq, length_pairEnds, hidx_len]
  have hE_mem : ∀ t (ht : t < 2 * u), E.getD t 0 ∈ pairEnds idxPairs := fun t ht => by
    rw [List.getD_eq_getElem _ _ (by rw [hE_len]; wr_omega)]
    exact hE_perm.subset (List.getElem_mem (by rw [hE_len]; wr_omega))
  have hcr_sub : IsCrookedPairing S.sites (mapSitePairs S.sites
      (chosen.map fun g => let s := segs.getD g ⟨0, 0, 0, 0, 0, false⟩; (s.startPos, s.endPos))) := by
    rw [hsub_eq]
    apply isCrookedPairing_four_extremes hS.2.1 (by simp [hkept_len]; wr_omega) hnd hlt (by wr_omega) hok
      (fun p hp => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        have hku := hkept_lt k hk
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
      hsub_nd
      (hex_mem e0 (Or.inl rfl) (hE_mem s (by wr_omega)))
      (by simpa only [hidx_len] using (hex_mem e1 (Or.inr (Or.inl rfl)) (hE_mem (s + u - 1) (by wr_omega))))
      (by simpa only [hidx_len] using (hex_mem e2 (Or.inr (Or.inr (Or.inl rfl))) (hE_mem (s + u) (by wr_omega))))
      (by simpa only [hidx_len] using (hex_mem e3 (Or.inr (Or.inr (Or.inr rfl)))
        (hE_mem (if s = 0 then 2 * u - 1 else s - 1) (by split_ifs <;> wr_omega))))
  have hch_unit : ∀ g ∈ chosen, ∃ p : Fin u, ∃ j, ∃ hj : j < (F.chains p).length,
      g = chainBase p + j ∧ ((F.chains p)[j]'hj).isCap = false := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
    have hku := hkept_lt k hk
    obtain ⟨p, hplo, hplt, hphi, hnc⟩ := hvalid k hku
    rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)]
    refine ⟨p, (slices[k]'(by wr_omega)).1 - chainBase p, by wr_omega, by wr_omega, ?_⟩
    have := hnc (slices[k]'(by wr_omega)).1 le_rfl hplt
    have hb := hbase_get p ((slices[k]'(by wr_omega)).1 - chainBase p) (by wr_omega)
    rw [Nat.add_sub_of_le hplo] at hb; rwa [hb] at this
  have htx := transaction_of_unit_slices (q := q) hS F hbase_get (chosen := chosen) (by simp [chosen, hkept_len])
    hch_unit (by
      intro a ha b hb hab hpab
      have ha' : a < keptIdx.length := by simpa [chosen] using ha
      have hb' : b < keptIdx.length := by simpa [chosen] using hb
      have hka := hkept_lt _ (List.getElem_mem ha'); have hkb := hkept_lt _ (List.getElem_mem hb')
      have hkne : keptIdx[a]'ha' ≠ keptIdx[b]'hb' := fun h => hab ((List.Nodup.getElem_inj_iff hkept_nd).mp h)
      simp only [chosen, List.getElem_map] at hpab ⊢
      rw [List.getD_eq_getElem slices (0, 0) (by wr_omega), List.getD_eq_getElem slices (0, 0) (by wr_omega)] at hpab ⊢
      have := hdisj _ hka _ hkb hkne hpab
      have hu1 := hunit _ hka; have hu2 := hunit _ hkb; wr_omega) hcr_sub
  have hch_emit : ∀ g ∈ chosen, g < segs.length ∧
      let s := segs.getD g ⟨0, 0, 0, 0, 0, false⟩
      s.pathIdx < Ps.length ∧
      let P := Ps.getD s.pathIdx ⟨[], []⟩
      P.verts.length = P.edges.length + 1 ∧ s.lo < s.hi ∧ s.hi < P.verts.length := by
    intro g hg
    obtain ⟨p, j, hj, rfl, _⟩ := hch_unit g hg
    have hsegg := hbase_get p j hj
    have hv := F.seg_valid p j hj
    have hle := hbase_le p
    refine ⟨by wr_omega, ?_, ?_, ?_, ?_⟩
    · rw [hsegg, hv.1]; wr_omega
    · rw [hsegg, hv.1, List.getD_eq_getElem Ps ⟨[], []⟩ (by wr_omega)]; exact hPs_pe p.1 (by wr_omega)
    · rw [hsegg]; exact hv.2.1
    · rw [hsegg, hv.1]; exact hv.2.2.1
  have hchosen_len : chosen.length = q := by rw [List.length_map, hkept_len]
  refine ⟨hs_lt, hreq_le, hsum_ro, hchosen_len, hch_emit, htx.1, htx.2.1, htx.2.2,
    chosenTx_encode_length_le (_F := F) hchosen_len hch_emit htx.1⟩

/-- Pure helper for crossing-half thinning: given `VisitInv` with `totalVisits slices = 1`, unique
length-2 slice `idx < u` (`hi = lo + 2`, `x = segs[lo + 1].startPos`), and both single restrictions
at `(idx, x)` failing, either the left crossing list has length `≥ q - 1` (and yields
`ChosenTxValid` with `lo`) or the right crossing list has length `≥ q - 1` (and yields
`ChosenTxValid` with `lo + 1`). -/
theorem finalizeCross_chosen_valid {S : Society} (hS : S.IsValid) {q : ℕ} (hq : 4 ≤ q)
    {Ps : List Path} (F : TrimmedSegFamily S (2 * q - 2) Ps)
    {segs : List PathSeg} {chainBase : Fin (2 * q - 2) → ℕ}
    (hPs_len : Ps.length = 2 * q - 2)
    (hPs_pe : ∀ k (hk : k < Ps.length), (Ps[k]'hk).verts.length = (Ps[k]'hk).edges.length + 1)
    (hbase_le : ∀ p : Fin (2 * q - 2), chainBase p + (F.chains p).length ≤ segs.length)
    (hbase_get : ∀ p : Fin (2 * q - 2), ∀ j (hj : j < (F.chains p).length),
      segs.getD (chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj)
    {slices : List (ℕ × ℕ)} (hinv : VisitInv S (2 * q - 2) Ps F segs chainBase slices)
    {idx : ℕ} (hidx : idx < 2 * q - 2)
    (hi_len2 : (slices[idx]'(by have := hinv.1; wr_omega)).2 = (slices[idx]'(by have := hinv.1; wr_omega)).1 + 2)
    (hother1 : ∀ k (hk : k < 2 * q - 2), k ≠ idx →
      (slices[k]'(by have := hinv.1; wr_omega)).2 = (slices[k]'(by have := hinv.1; wr_omega)).1 + 1)
    (hmiss1 : ¬ findCrookedSplitIdx (cropFirst (sliceIdxPairs segs slices)
      ⟨idx, by simp [sliceIdxPairs, hinv.1]; exact hidx⟩
      (segs.getD ((slices[idx]'(by have := hinv.1; wr_omega)).1 + 1) ⟨0, 0, 0, 0, 0, false⟩).startPos) < 2 * q - 2)
    (hmiss2 : ¬ findCrookedSplitIdx (cropSecond (sliceIdxPairs segs slices)
      ⟨idx, by simp [sliceIdxPairs, hinv.1]; exact hidx⟩
      (segs.getD ((slices[idx]'(by have := hinv.1; wr_omega)).1 + 1) ⟨0, 0, 0, 0, 0, false⟩).startPos) < 2 * q - 2) :
    let u := 2 * q - 2
    let idxPairs := sliceIdxPairs segs slices
    let lo := (slices[idx]'(by have := hinv.1; wr_omega)).1
    let a := (idxPairs.getD idx (0, 0)).1
    let b := (idxPairs.getD idx (0, 0)).2
    let x := (segs.getD (lo + 1) ⟨0, 0, 0, 0, 0, false⟩).startPos
    let leftList := (List.range u).filter fun j =>
      decide (j ≠ idx) && crossesPos a x (idxPairs.getD j (0, 0)).1 (idxPairs.getD j (0, 0)).2
    let rightList := (List.range u).filter fun j =>
      decide (j ≠ idx) && crossesPos x b (idxPairs.getD j (0, 0)).1 (idxPairs.getD j (0, 0)).2
    x < S.sites.length ∧
    (q - 1 ≤ leftList.length →
      ChosenTxValid S u q Ps F segs (lo :: (leftList.take (q - 1)).map fun j => (slices.getD j (0, 0)).1)) ∧
    (leftList.length < q - 1 →
      q - 1 ≤ rightList.length ∧
      ChosenTxValid S u q Ps F segs ((lo + 1) :: (rightList.take (q - 1)).map fun j => (slices.getD j (0, 0)).1)) := by
  obtain ⟨hlen, hvalid, hdisj, hnd, hlt, hcr⟩ := hinv
  let u := 2 * q - 2
  wr_set idxPairs := sliceIdxPairs segs slices
  have hidx_len : idxPairs.length = u := by simp [idxPairs, sliceIdxPairs, hlen, u]
  obtain ⟨pi, hpi_lo, _, hpi_hi, hpi_nc⟩ := hvalid idx hidx
  wr_set lo := (slices[idx]'(by wr_omega)).1
  wr_set g := lo + 1
  wr_set x := (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos
  have hpathIdx_const : ∀ (p' : Fin u) (t : ℕ), chainBase p' ≤ t → t < chainBase p' + (F.chains p').length →
      (segs.getD t ⟨0, 0, 0, 0, 0, false⟩).pathIdx = p'.1 := by
    intro p' t ht1 ht2
    have hb := hbase_get p' (t - chainBase p') (by wr_omega)
    rw [Nat.add_sub_of_le ht1] at hb; rw [hb]; exact (F.seg_valid p' _ (by wr_omega)).1
  -- Show `x < S.sites.length` and `x ∉ pairEnds idxPairs` directly via `F`:
  have hsegg : segs.getD g ⟨0, 0, 0, 0, 0, false⟩ = (F.chains pi)[g - chainBase pi]'(by wr_omega) := by
    have hb := hbase_get pi (g - chainBase pi) (by wr_omega); rwa [Nat.add_sub_of_le (by wr_omega)] at hb
  have hx_lt : x < S.sites.length := by
    dsimp only [x]; rw [hsegg]; exact (F.seg_valid pi (g - chainBase pi) (by wr_omega)).2.2.2.1
  have hx_not : x ∉ pairEnds idxPairs := by
    have hsite_of_lo : ∀ (p : Fin u) (j : ℕ) (hj : j < (F.chains p).length),
        let s := (F.chains p)[j]'hj
        (Ps.getD p.1 ⟨[], []⟩).verts[s.lo]'(by have hv := F.seg_valid p j hj; exact Nat.lt_trans hv.2.1 hv.2.2.1) =
          S.sites.getD s.startPos 0 := fun p j hj => by
      have hv := F.seg_valid p j hj
      dsimp only; rw [← List.getD_eq_getElem _ 0 (Nat.lt_trans hv.2.1 hv.2.2.1)]; exact hv.2.2.2.2.2.1
    have hsite_of_hi : ∀ (p : Fin u) (j : ℕ) (hj : j < (F.chains p).length),
        let s := (F.chains p)[j]'hj
        (Ps.getD p.1 ⟨[], []⟩).verts[s.hi]'(by have hv := F.seg_valid p j hj; exact hv.2.2.1) =
          S.sites.getD s.endPos 0 := fun p j hj => by
      have hv := F.seg_valid p j hj
      dsimp only; rw [← List.getD_eq_getElem _ 0 hv.2.2.1]; exact hv.2.2.2.2.2.2
    have hpos_inj : ∀ (p₁ p₂ : Fin u) (i₁ i₂ : ℕ)
        (hi₁ : i₁ < (Ps.getD p₁.1 ⟨[], []⟩).verts.length)
        (hi₂ : i₂ < (Ps.getD p₂.1 ⟨[], []⟩).verts.length)
        (c₁ c₂ : ℕ), c₁ < S.sites.length → c₂ < S.sites.length →
        (Ps.getD p₁.1 ⟨[], []⟩).verts[i₁]'hi₁ = S.sites.getD c₁ 0 →
        (Ps.getD p₂.1 ⟨[], []⟩).verts[i₂]'hi₂ = S.sites.getD c₂ 0 →
        (p₁ ≠ p₂ ∨ i₁ ≠ i₂) → c₁ ≠ c₂ := by
      intro p1 p2 i1 i2 hi1 hi2 c1 c2 hc1 hc2 hv1 hv2 hne heq; subst heq
      have hveq := hv1.trans hv2.symm
      rcases hne with hpne | hine
      · exact F.paths_disj p1 p2 hpne _ (List.getElem_mem hi1) (hveq ▸ List.getElem_mem hi2)
      · by_cases hp : p1 = p2
        · subst hp; exact hine ((List.Nodup.getElem_inj_iff (F.paths_nodup p1)).mp hveq)
        · exact F.paths_disj p1 p2 hp _ (List.getElem_mem hi1) (hveq ▸ List.getElem_mem hi2)
    intro hmem
    obtain ⟨r, hr, hreq | hreq⟩ := mem_pairEnds_iff.mp hmem
    · obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hr
      have hk'u : k' < u := by simpa [idxPairs, sliceIdxPairs, hlen] using hk'
      obtain ⟨p', hp'lo, hp'lt, hp'hi, _⟩ := hvalid k' hk'u
      have hsegk' : segs.getD (slices[k']'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩ =
          (F.chains p')[(slices[k']'(by wr_omega)).1 - chainBase p']'(by wr_omega) := by
        have hb := hbase_get p' ((slices[k']'(by wr_omega)).1 - chainBase p') (by wr_omega)
        rwa [Nat.add_sub_of_le hp'lo] at hb
      simp only [idxPairs, sliceIdxPairs, List.getElem_map, x, hsegg, hsegk'] at hreq
      have hne_pi : pi ≠ p' ∨ ((F.chains pi)[g - chainBase pi]'(by wr_omega)).lo ≠
          ((F.chains p')[(slices[k']'(by wr_omega)).1 - chainBase p']'(by wr_omega)).lo := by
        by_cases hpp : pi = p'
        · subst hpp; right
          by_cases hkk : idx = k'
          · subst hkk
            have h1 := chain_site_pos_inj F pi (by wr_omega) (by wr_omega) (show lo - chainBase pi < g - chainBase pi by wr_omega)
            have h2 := (F.seg_valid pi (lo - chainBase pi) (by wr_omega)).2.1
            dsimp only [lo] at h1 h2; wr_omega
          · have hpi : (segs.getD (slices[idx]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
                (segs.getD (slices[k']'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
              rw [hpathIdx_const pi _ hpi_lo (by wr_omega), hpathIdx_const pi _ hp'lo (by wr_omega)]
            rcases hdisj idx hidx k' hk'u hkk hpi with h12 | h21
            · have h1 := chain_site_pos_inj F pi (by wr_omega) (by wr_omega) (show g - chainBase pi < (slices[k']'(by wr_omega)).1 - chainBase pi by wr_omega)
              have h2 := (F.seg_valid pi (g - chainBase pi) (by wr_omega)).2.1; wr_omega
            · have h1 := chain_site_pos_inj F pi (by wr_omega) (by wr_omega) (show (slices[k']'(by wr_omega)).1 - chainBase pi < g - chainBase pi by wr_omega)
              have h2 := (F.seg_valid pi ((slices[k']'(by wr_omega)).1 - chainBase pi) (by wr_omega)).2.1; wr_omega
        · exact Or.inl hpp
      have hv1 := F.seg_valid pi (g - chainBase pi) (by wr_omega)
      have hv2 := F.seg_valid p' ((slices[k']'(by wr_omega)).1 - chainBase p') (by wr_omega)
      exact hpos_inj pi p' _ _ (Nat.lt_trans hv1.2.1 hv1.2.2.1) (Nat.lt_trans hv2.2.1 hv2.2.2.1)
        _ _ hv1.2.2.2.1 hv2.2.2.2.1 (hsite_of_lo pi _ (by wr_omega)) (hsite_of_lo p' _ (by wr_omega)) hne_pi hreq
    · obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hr
      have hk'u : k' < u := by simpa [idxPairs, sliceIdxPairs, hlen] using hk'
      obtain ⟨p', hp'lo, hp'lt, hp'hi, _⟩ := hvalid k' hk'u
      have hsegk' : segs.getD ((slices[k']'(by wr_omega)).2 - 1) ⟨0, 0, 0, 0, 0, false⟩ =
          (F.chains p')[(slices[k']'(by wr_omega)).2 - 1 - chainBase p']'(by wr_omega) := by
        have hb := hbase_get p' ((slices[k']'(by wr_omega)).2 - 1 - chainBase p') (by wr_omega)
        rwa [Nat.add_sub_of_le (by wr_omega)] at hb
      simp only [idxPairs, sliceIdxPairs, List.getElem_map, x, hsegg, hsegk'] at hreq
      have hne_pi : pi ≠ p' ∨ ((F.chains pi)[g - chainBase pi]'(by wr_omega)).lo ≠
          ((F.chains p')[(slices[k']'(by wr_omega)).2 - 1 - chainBase p']'(by wr_omega)).hi := by
        by_cases hpp : pi = p'
        · subst hpp; right
          by_cases hkk : idx = k'
          · subst hkk
            have h2 := (F.seg_valid pi (g - chainBase pi) (by wr_omega)).2.1
            simp only [show (slices[idx]'(by wr_omega)).2 - 1 - chainBase pi = g - chainBase pi by wr_omega]; wr_omega
          · have hpi : (segs.getD (slices[idx]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
                (segs.getD (slices[k']'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
              rw [hpathIdx_const pi _ hpi_lo (by wr_omega), hpathIdx_const pi _ hp'lo (by wr_omega)]
            rcases hdisj idx hidx k' hk'u hkk hpi with h12 | h21
            · have h1 := chain_site_pos_inj F pi (by wr_omega) (by wr_omega) (show g - chainBase pi < (slices[k']'(by wr_omega)).2 - 1 - chainBase pi by wr_omega)
              have h2 := (F.seg_valid pi (g - chainBase pi) (by wr_omega)).2.1
              have h3 := (F.seg_valid pi ((slices[k']'(by wr_omega)).2 - 1 - chainBase pi) (by wr_omega)).2.1; wr_omega
            · have h1 := chain_site_pos_inj F pi (by wr_omega) (by wr_omega) (show (slices[k']'(by wr_omega)).2 - 1 - chainBase pi < g - chainBase pi - 1 by wr_omega)
              have h2 := (F.seg_valid pi (g - chainBase pi - 1) (by wr_omega)).2.1
              have h3 := (F.seg_chain pi (g - chainBase pi - 1) (by wr_omega)).1
              simp only [show g - chainBase pi - 1 + 1 = g - chainBase pi by wr_omega] at h3; wr_omega
        · exact Or.inl hpp
      have hv1 := F.seg_valid pi (g - chainBase pi) (by wr_omega)
      have hv2 := F.seg_valid p' ((slices[k']'(by wr_omega)).2 - 1 - chainBase p') (by wr_omega)
      exact hpos_inj pi p' _ _ (Nat.lt_trans hv1.2.1 hv1.2.2.1) hv2.2.2.1
        _ _ hv1.2.2.2.1 hv2.2.2.2.2.1 (hsite_of_lo pi _ (by wr_omega)) (hsite_of_hi p' _ (by wr_omega)) hne_pi hreq
  let iFin : Fin idxPairs.length := ⟨idx, by wr_omega⟩
  have hcrop := pairEnds_crop_nodup_lt hnd hlt iFin.2 hx_lt hx_not
  have hcf_not : ¬ IsCrookedPairing S.sites (mapSitePairs S.sites (cropFirst idxPairs iFin x)) := by
    intro hc
    have h := (findCrookedSplitIdx_lt_iff hS.2.1 (by simp [cropFirst, hidx_len]; wr_omega) hcrop.1.1 hcrop.1.2).mpr hc
    exact hmiss1 (by simpa [cropFirst, hidx_len] using h)
  have hcs_not : ¬ IsCrookedPairing S.sites (mapSitePairs S.sites (cropSecond idxPairs iFin x)) := by
    intro hc
    have h := (findCrookedSplitIdx_lt_iff hS.2.1 (by simp [cropSecond, hidx_len]; wr_omega) hcrop.2.1 hcrop.2.2).mpr hc
    exact hmiss2 (by simpa [cropSecond, hidx_len] using h)
  have hprev_end : (segs.getD lo ⟨0, 0, 0, 0, 0, false⟩).endPos = x := by
    have hb1 := hbase_get pi (lo - chainBase pi) (by wr_omega); rw [Nat.add_sub_of_le hpi_lo] at hb1
    have hb2 := hbase_get pi (lo - chainBase pi + 1) (by wr_omega)
    rw [show chainBase pi + (lo - chainBase pi + 1) = g by wr_omega] at hb2
    dsimp only [x]; rw [hb1, hb2]; exact (F.seg_chain pi (lo - chainBase pi) (by wr_omega)).2
  have hch := isCrookedPairing_crossing_half hS.2.1 hq hidx_len hnd hlt hcr iFin hx_lt hx_not hcf_not hcs_not
  have hget_idx : idxPairs.getD idx (0, 0) = idxPairs[iFin] := List.getD_eq_getElem idxPairs (0, 0) iFin.2
  have hextract : ∀ (g0 : ℕ) (K : List ℕ), (g0 = lo ∨ g0 = lo + 1) →
      K.length = q - 1 → K.Nodup → (∀ j ∈ K, j < u ∧ j ≠ idx) →
      IsCrookedPairing S.sites (mapSitePairs S.sites
        (((segs.getD g0 ⟨0, 0, 0, 0, 0, false⟩).startPos, (segs.getD g0 ⟨0, 0, 0, 0, 0, false⟩).endPos) ::
          K.map fun j => idxPairs.getD j (0, 0))) →
      ChosenTxValid S u q Ps F segs (g0 :: K.map fun j => (slices.getD j (0, 0)).1) := by
    intro g0 K hg0 hKlen hKnd hKmem hKcr
    let chosen := g0 :: K.map fun j => (slices.getD j (0, 0)).1
    have hpair_eq : (chosen.map fun t => let s := segs.getD t ⟨0, 0, 0, 0, 0, false⟩; (s.startPos, s.endPos)) =
        ((segs.getD g0 ⟨0, 0, 0, 0, 0, false⟩).startPos, (segs.getD g0 ⟨0, 0, 0, 0, 0, false⟩).endPos) ::
          K.map fun j => idxPairs.getD j (0, 0) := by
      simp only [chosen, List.map_cons, List.map_map]; congr 1
      apply List.ext_getElem (by simp)
      intro t ht _
      have hK := hKmem _ (List.getElem_mem (by simpa using ht))
      simp only [List.getElem_map, Function.comp_def]
      rw [List.getD_eq_getElem slices (0, 0) (by wr_omega), List.getD_eq_getElem idxPairs (0, 0) (by wr_omega)]
      simp only [idxPairs, sliceIdxPairs, List.getElem_map, hother1 _ hK.1 hK.2, Nat.add_sub_cancel]
    have hch_unit : ∀ t ∈ chosen, ∃ p : Fin u, ∃ j, ∃ hj : j < (F.chains p).length,
        t = chainBase p + j ∧ ((F.chains p)[j]'hj).isCap = false := by
      intro t ht
      rcases List.mem_cons.mp ht with htg | ht'
      · rw [htg]
        refine ⟨pi, g0 - chainBase pi, by rcases hg0 with rfl | rfl <;> wr_omega,
          by rcases hg0 with rfl | rfl <;> wr_omega, ?_⟩
        have := hpi_nc g0 (by rcases hg0 with rfl | rfl <;> wr_omega) (by rcases hg0 with rfl | rfl <;> wr_omega)
        have hb := hbase_get pi (g0 - chainBase pi) (by rcases hg0 with rfl | rfl <;> wr_omega)
        rw [Nat.add_sub_of_le (by rcases hg0 with rfl | rfl <;> wr_omega)] at hb; rwa [hb] at this
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht'
        have hK := hKmem j hj
        obtain ⟨pj, hpjlo, hpjlt, hpjhi, hpjnc⟩ := hvalid j hK.1
        rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)]
        refine ⟨pj, (slices[j]'(by wr_omega)).1 - chainBase pj, by wr_omega, by wr_omega, ?_⟩
        have := hpjnc (slices[j]'(by wr_omega)).1 le_rfl hpjlt
        have hb := hbase_get pj ((slices[j]'(by wr_omega)).1 - chainBase pj) (by wr_omega)
        rw [Nat.add_sub_of_le hpjlo] at hb; rwa [hb] at this
    have htx := transaction_of_unit_slices (q := q) hS F hbase_get (chosen := chosen) (by simp [chosen, hKlen]; wr_omega)
      hch_unit (by
        intro a ha b hb hab hpab
        have hpi : (segs.getD lo ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
            (segs.getD g0 ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
          rw [hpathIdx_const pi lo hpi_lo (by wr_omega),
            hpathIdx_const pi g0 (by rcases hg0 with rfl | rfl <;> wr_omega) (by rcases hg0 with rfl | rfl <;> wr_omega)]
        cases a with
        | zero =>
          cases b with
          | zero => exact absurd rfl hab
          | succ b' =>
            have hb' : b' < K.length := by simpa [chosen] using hb
            have hKb := hKmem _ (List.getElem_mem hb')
            simp only [chosen, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map] at hpab ⊢
            rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)] at hpab ⊢
            have := hdisj idx hidx _ hKb.1 hKb.2.symm (hpi.trans hpab)
            have hu_b := hother1 _ hKb.1 hKb.2
            rcases hg0 with rfl | rfl <;> wr_omega
        | succ a' =>
          cases b with
          | zero =>
            have ha' : a' < K.length := by simpa [chosen] using ha
            have hKa := hKmem _ (List.getElem_mem ha')
            simp only [chosen, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map] at hpab ⊢
            rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)] at hpab ⊢
            have := hdisj _ hKa.1 idx hidx hKa.2 (hpab.trans hpi.symm)
            have hu_a := hother1 _ hKa.1 hKa.2
            rcases hg0 with rfl | rfl <;> wr_omega
          | succ b' =>
            have ha' : a' < K.length := by simpa [chosen] using ha
            have hb' : b' < K.length := by simpa [chosen] using hb
            have hKa := hKmem _ (List.getElem_mem ha'); have hKb := hKmem _ (List.getElem_mem hb')
            have hkne : K[a']'ha' ≠ K[b']'hb' := fun h => by
              have := (List.Nodup.getElem_inj_iff hKnd).mp h; wr_omega
            simp only [chosen, List.getElem_cons_succ, List.getElem_map] at hpab ⊢
            rw [List.getD_eq_getElem slices (0, 0) (by wr_omega), List.getD_eq_getElem slices (0, 0) (by wr_omega)] at hpab ⊢
            have := hdisj _ hKa.1 _ hKb.1 hkne hpab
            have hu_a := hother1 _ hKa.1 hKa.2; have hu_b := hother1 _ hKb.1 hKb.2; wr_omega)
      (by rwa [hpair_eq])
    have hch_emit : ∀ t ∈ chosen, t < segs.length ∧
        let s := segs.getD t ⟨0, 0, 0, 0, 0, false⟩
        s.pathIdx < Ps.length ∧
        let P := Ps.getD s.pathIdx ⟨[], []⟩
        P.verts.length = P.edges.length + 1 ∧ s.lo < s.hi ∧ s.hi < P.verts.length := by
      intro t ht
      obtain ⟨p, j, hj, rfl, _⟩ := hch_unit t ht
      have hseg := hbase_get p j hj; have hv := F.seg_valid p j hj; have hle := hbase_le p
      refine ⟨by wr_omega, ?_, ?_, ?_, ?_⟩
      · rw [hseg, hv.1]; wr_omega
      · rw [hseg, hv.1, List.getD_eq_getElem Ps ⟨[], []⟩ (by wr_omega)]; exact hPs_pe p.1 (by wr_omega)
      · rw [hseg]; exact hv.2.1
      · rw [hseg, hv.1]; exact hv.2.2.1
    have hch_len : (g0 :: K.map fun j => (slices.getD j (0, 0)).1).length = q := by
      rw [List.length_cons, List.length_map, hKlen]; wr_omega
    exact ⟨hch_len, hch_emit, htx.1, htx.2.1, htx.2.2,
      chosenTx_encode_length_le (_F := F) hch_len hch_emit htx.1⟩
  refine ⟨hx_lt, ?_, ?_⟩
  · intro hLlen
    wr_set L := (List.range u).filter fun j =>
      decide (j ≠ idx) && crossesPos (idxPairs.getD idx (0, 0)).1 x (idxPairs.getD j (0, 0)).1 (idxPairs.getD j (0, 0)).2
    have hKnd : (L.take (q - 1)).Nodup := (List.nodup_range.filter _).sublist (List.take_sublist _ _)
    have hKmem : ∀ j ∈ L.take (q - 1), j < u ∧ j ≠ idx := fun j hj => by
      have := List.mem_filter.mp (List.mem_of_mem_take hj)
      exact ⟨List.mem_range.mp this.1, of_decide_eq_true (Bool.and_eq_true_iff.mp this.2).1⟩
    apply hextract lo (L.take (q - 1)) (Or.inl rfl)
      (by rw [List.length_take]; exact Nat.min_eq_left hLlen) hKnd hKmem
    have ha_eq : (idxPairs.getD idx (0, 0)).1 = (segs.getD lo ⟨0, 0, 0, 0, 0, false⟩).startPos := by
      rw [hget_idx]; simp [idxPairs, sliceIdxPairs, lo, iFin]
    rw [hprev_end, ← ha_eq]
    apply isCrookedPairing_of_all_cross_base hS.2.1 (by simp [Nat.min_eq_left hLlen]; wr_omega)
    · -- `Nodup` of `pairEnds ((a, x) :: (L.take (q - 1)).map idxPairs.getD)`
      have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hnd).2
      have hdisj_ij : ∀ j1 j2 (h1 : j1 < idxPairs.length) (h2 : j2 < idxPairs.length), j1 ≠ j2 →
          ∀ v ∈ [(idxPairs[j1]'h1).1, (idxPairs[j1]'h1).2], v ∉ [(idxPairs[j2]'h2).1, (idxPairs[j2]'h2).2] := by
        intro j1 j2 h1 h2 hne v hv1 hv2
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · exact hpw j1 j2 h1 h2 hlt' hv1 hv2
        · exact hpw j2 j1 h2 h1 hgt' hv2 hv1
      have hax_ne : (idxPairs.getD idx (0, 0)).1 ≠ x := fun h =>
        hx_not (h ▸ hget_idx ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem iFin.2, Or.inl rfl⟩)
      rw [pairEnds, List.flatMap_cons, List.nodup_append]
      refine ⟨by rw [List.nodup_cons, List.mem_singleton]; exact ⟨hax_ne, List.nodup_singleton _⟩, ?_, ?_⟩
      · rw [List.flatMap_map, List.nodup_flatMap]
        refine ⟨fun j hj => ?_, ?_⟩
        · have hjlt := (hKmem j hj).1; rw [List.getD_eq_getElem _ _ (by wr_omega)]
          exact (List.nodup_flatMap.mp hnd).1 _ (List.getElem_mem (by wr_omega))
        · rw [List.pairwise_iff_getElem]
          intro t1 t2 ht1 ht2 ht12 v hv1 hv2
          have hj1 := (hKmem _ (List.getElem_mem ht1)).1; have hj2 := (hKmem _ (List.getElem_mem ht2)).1
          dsimp only at hv1 hv2
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at hv1; rw [List.getD_eq_getElem _ _ (by wr_omega)] at hv2
          exact hdisj_ij _ _ (by wr_omega) (by wr_omega) (fun h => Nat.ne_of_lt ht12 ((List.Nodup.getElem_inj_iff hKnd).mp h)) v hv1 hv2
      · intro v hv1 w hv2 hvw; subst hvw
        obtain ⟨_, hmem_map, hv2'⟩ := List.mem_flatMap.mp hv2
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem_map
        have ⟨hjlt, hji⟩ := hKmem j hj
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at hv2'
        rcases List.mem_cons.mp hv1 with rfl | hv1'
        · dsimp only at hv2'; rw [hget_idx] at hv2'
          exact hdisj_ij idx j iFin.2 (by wr_omega) hji.symm _ (by simp [iFin]) hv2'
        · rw [List.mem_singleton] at hv1'; subst hv1'
          apply hx_not
          rcases List.mem_cons.mp hv2' with h | h
          · dsimp only at h
            exact h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (show j < idxPairs.length by wr_omega), Or.inl rfl⟩
          · rw [List.mem_singleton] at h; dsimp only at h
            exact h ▸ mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (show j < idxPairs.length by wr_omega), Or.inr rfl⟩
    · intro v hv
      obtain ⟨r, hr, rfl | rfl⟩ := mem_pairEnds_iff.mp hv
      · rcases List.mem_cons.mp hr with rfl | hr'
        · rw [hget_idx]; exact hlt _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem iFin.2, Or.inl rfl⟩)
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr'
          have hjlt := (hKmem j hj).1; rw [List.getD_eq_getElem _ _ (by wr_omega)]
          exact hlt _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inl rfl⟩)
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact hx_lt
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr'
          have hjlt := (hKmem j hj).1; rw [List.getD_eq_getElem _ _ (by wr_omega)]
          exact hlt _ (mem_pairEnds_iff.mpr ⟨_, List.getElem_mem (by wr_omega), Or.inr rfl⟩)
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp (List.mem_of_mem_take hj)).2).2
  · intro hLlt
    have hL_eq : (List.range idxPairs.length).filter (fun j =>
          decide (j ≠ iFin.1) && crossesPos idxPairs[iFin].1 x (idxPairs.getD j (0, 0)).1 (idxPairs.getD j (0, 0)).2) =
        (List.range u).filter (fun j =>
          decide (j ≠ idx) && crossesPos (idxPairs.getD idx (0, 0)).1 x (idxPairs.getD j (0, 0)).1 (idxPairs.getD j (0, 0)).2) := by
      rw [← hidx_len]; congr 1; funext j; simp only [iFin, ← hget_idx]
    have hR_eq : (List.range idxPairs.length).filter (fun j =>
          decide (j ≠ iFin.1) && crossesPos x idxPairs[iFin].2 (idxPairs.getD j (0, 0)).1 (idxPairs.getD j (0, 0)).2) =
        (List.range u).filter (fun j =>
          decide (j ≠ idx) && crossesPos x (idxPairs.getD idx (0, 0)).2 (idxPairs.getD j (0, 0)).1 (idxPairs.getD j (0, 0)).2) := by
      rw [← hidx_len]; congr 1; funext j; simp only [iFin, ← hget_idx]
    rcases hch with ⟨hLge, _⟩ | ⟨hRge, hRcr⟩
    · rw [hL_eq] at hLge
      dsimp only [idxPairs, u, x, g] at hLge
      exact absurd hLge (Nat.not_le.mpr hLlt)
    · rw [hR_eq] at hRge hRcr
      rw [← hget_idx] at hRcr
      refine ⟨hRge, ?_⟩
      wr_set R := (List.range u).filter fun j =>
        decide (j ≠ idx) && crossesPos x (idxPairs.getD idx (0, 0)).2 (idxPairs.getD j (0, 0)).1 (idxPairs.getD j (0, 0)).2
      apply hextract (lo + 1) (R.take (q - 1)) (Or.inr rfl)
        (by rw [List.length_take]; exact Nat.min_eq_left hRge)
        ((List.nodup_range.filter _).sublist (List.take_sublist _ _))
        (fun j hj => by
          have := List.mem_filter.mp (List.mem_of_mem_take hj)
          exact ⟨List.mem_range.mp this.1, of_decide_eq_true (Bool.and_eq_true_iff.mp this.2).1⟩)
      have hb_eq : (idxPairs.getD idx (0, 0)).2 = (segs.getD (lo + 1) ⟨0, 0, 0, 0, 0, false⟩).endPos := by
        rw [hget_idx]; simp [idxPairs, sliceIdxPairs, lo, hi_len2, iFin]
      rw [← hb_eq]; exact hRcr


theorem list_set_append_pad {pre pad : List ℕ} {v : ℕ} (hpad : 0 < pad.length) :
    (pre ++ pad).set pre.length v = (pre ++ [v]) ++ pad.tail := by
  cases pad with
  | nil => simp at hpad
  | cons a tl =>
    simp only [List.tail_cons, List.append_assoc, List.singleton_append]
    rw [List.set_append]; simp

theorem list_filter_range_step (p : ℕ → Bool) (k : ℕ) :
    (List.range (k + 1)).filter p =
      (List.range k).filter p ++ (if p k then [k] else []) := by
  rw [List.range_succ, List.filter_append]
  cases hp : p k <;> simp [hp]


def firstLen2UpTo (slices : List (ℕ × ℕ)) : ℕ → ℕ
  | 0 => slices.length
  | k + 1 =>
    let prev := firstLen2UpTo slices k
    if prev = slices.length then
      let sl := slices.getD k (0, 0)
      if 1 < sl.2 - sl.1 then k else slices.length
    else prev

theorem firstLen2UpTo_spec (slices : List (ℕ × ℕ)) (k : ℕ) (hk : k ≤ slices.length) :
    (firstLen2UpTo slices k < k ∧
      1 < (slices.getD (firstLen2UpTo slices k) (0, 0)).2 - (slices.getD (firstLen2UpTo slices k) (0, 0)).1) ∨
    (firstLen2UpTo slices k = slices.length ∧
      ∀ j (hj : j < k), (slices[j]'(by wr_omega)).2 - (slices[j]'(by wr_omega)).1 ≤ 1) := by
  induction k with
  | zero => exact Or.inr ⟨rfl, fun _ h => by wr_omega⟩
  | succ k ih =>
    simp only [firstLen2UpTo]
    rcases ih (by wr_omega) with ⟨hlt, h1⟩ | ⟨heq, hnone⟩
    · have hne : firstLen2UpTo slices k ≠ slices.length := by wr_omega
      simp only [eq_false hne, ↓reduceIte]
      exact Or.inl ⟨by wr_omega, h1⟩
    · simp only [heq, ↓reduceIte]
      split_ifs with hhit
      · exact Or.inl ⟨by wr_omega, hhit⟩
      · refine Or.inr ⟨rfl, fun j hj => ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt' | rfl
        · exact hnone j hlt'
        · rw [List.getD_eq_getElem slices (0, 0) (by wr_omega)] at hhit; wr_omega

theorem firstLen2UpTo_le (slices : List (ℕ × ℕ)) (k : ℕ) (hk : k ≤ slices.length) :
    firstLen2UpTo slices k ≤ slices.length := by
  rcases firstLen2UpTo_spec slices k hk with ⟨h, _⟩ | ⟨h, _⟩ <;> wr_omega

/-- Pure helper: when `VisitInv` holds with `totalVisits slices ≤ 1` and `idx < u` has
`1 < hi - lo`, `idx` is the unique length-2 slice (`hi = lo + 2`, all others have length 1),
and single-restricting `idx` at `x = segs[lo + 1].startPos` gives `VisitInv` with `totalVisits = 0`!
-/
theorem finalize_len2_single_crops {S : Society} (hS : S.IsValid) {q : ℕ} (hq : 4 ≤ q)
    {Ps : List Path} (F : TrimmedSegFamily S (2 * q - 2) Ps)
    {segs : List PathSeg} {chainBase : Fin (2 * q - 2) → ℕ}
    (hbase_get : ∀ p : Fin (2 * q - 2), ∀ j (hj : j < (F.chains p).length),
      segs.getD (chainBase p + j) ⟨0, 0, 0, 0, 0, false⟩ = (F.chains p)[j]'hj)
    {slices : List (ℕ × ℕ)} (hinv : VisitInv S (2 * q - 2) Ps F segs chainBase slices)
    (h1v : totalVisits slices ≤ 1)
    {idx : ℕ} (hidx : idx < 2 * q - 2)
    (hgt1 : 1 < (slices[idx]'(by have := hinv.1; wr_omega)).2 - (slices[idx]'(by have := hinv.1; wr_omega)).1) :
    let u := 2 * q - 2
    let idxPairs := sliceIdxPairs segs slices
    let lo := (slices[idx]'(by have := hinv.1; wr_omega)).1
    let x := (segs.getD (lo + 1) ⟨0, 0, 0, 0, 0, false⟩).startPos
    (slices[idx]'(by have := hinv.1; wr_omega)).2 = lo + 2 ∧
    (∀ k (hk : k < u), k ≠ idx → (slices[k]'(by have := hinv.1; wr_omega)).2 = (slices[k]'(by have := hinv.1; wr_omega)).1 + 1) ∧
    x < S.sites.length ∧
    (findCrookedSplitIdx (cropFirst idxPairs ⟨idx, by simp [idxPairs, sliceIdxPairs, hinv.1]; exact hidx⟩ x) < u →
      sliceIdxPairs segs (slices.set idx (lo, lo + 1)) =
        cropFirst idxPairs ⟨idx, by simp [idxPairs, sliceIdxPairs, hinv.1]; exact hidx⟩ x ∧
      VisitInv S u Ps F segs chainBase (slices.set idx (lo, lo + 1)) ∧
      totalVisits (slices.set idx (lo, lo + 1)) = 0) ∧
    (findCrookedSplitIdx (cropSecond idxPairs ⟨idx, by simp [idxPairs, sliceIdxPairs, hinv.1]; exact hidx⟩ x) < u →
      sliceIdxPairs segs (slices.set idx (lo + 1, lo + 2)) =
        cropSecond idxPairs ⟨idx, by simp [idxPairs, sliceIdxPairs, hinv.1]; exact hidx⟩ x ∧
      VisitInv S u Ps F segs chainBase (slices.set idx (lo + 1, lo + 2)) ∧
      totalVisits (slices.set idx (lo + 1, lo + 2)) = 0) := by
  obtain ⟨hlen, hvalid, hdisj, hnd, hlt, hcr⟩ := hinv
  let u := 2 * q - 2
  wr_set idxPairs := sliceIdxPairs segs slices
  have hidx_len : idxPairs.length = u := by simp [idxPairs, sliceIdxPairs, hlen, u]
  wr_set lo := (slices[idx]'(by wr_omega)).1
  have hle_sum : ∀ (L : List ℕ) (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a ≠ b →
      L[a]'ha + L[b]'hb ≤ L.sum := by
    intro L; induction L with
    | nil => intro _ _ ha; simp at ha
    | cons y ys ih =>
      intro a b ha hb hab
      cases a with
      | zero =>
        cases b with
        | zero => exact absurd rfl hab
        | succ b' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
          have := List.le_sum_of_mem (List.getElem_mem (show b' < ys.length by simpa using hb)); wr_omega
      | succ a' =>
        cases b with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
          have := List.le_sum_of_mem (List.getElem_mem (show a' < ys.length by simpa using ha)); wr_omega
        | succ b' =>
          simp only [List.getElem_cons_succ, List.sum_cons]
          have := ih a' b' (by simpa using ha) (by simpa using hb) (by wr_omega); wr_omega
  have hi_le : (slices[idx]'(by wr_omega)).2 - lo - 1 ≤ 1 :=
    (List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem (show idx < slices.length by wr_omega), rfl⟩)).trans h1v
  have hi_len2 : (slices[idx]'(by wr_omega)).2 = lo + 2 := by wr_omega
  have hother1 : ∀ k (hk : k < u), k ≠ idx → (slices[k]'(by wr_omega)).2 = (slices[k]'(by wr_omega)).1 + 1 := by
    intro k hk hne
    have hge := (hvalid k hk).choose_spec.2.1
    have hsum2 := hle_sum (slices.map fun sl => sl.2 - sl.1 - 1) idx k (by simp; wr_omega) (by simp; wr_omega) hne.symm
    simp only [List.getElem_map] at hsum2; unfold totalVisits at h1v; wr_omega
  obtain ⟨pi, hpi_lo, _, hpi_hi, hpi_nc⟩ := hvalid idx hidx
  wr_set g := lo + 1
  wr_set x := (segs.getD g ⟨0, 0, 0, 0, 0, false⟩).startPos
  have hsegg : segs.getD g ⟨0, 0, 0, 0, 0, false⟩ = (F.chains pi)[g - chainBase pi]'(by wr_omega) := by
    have hb := hbase_get pi (g - chainBase pi) (by wr_omega); rwa [Nat.add_sub_of_le (by wr_omega)] at hb
  have hx_lt : x < S.sites.length := by
    dsimp only [x]; rw [hsegg]; exact (F.seg_valid pi (g - chainBase pi) (by wr_omega)).2.2.2.1
  have hpathIdx_const : ∀ (p' : Fin u) (t : ℕ), chainBase p' ≤ t → t < chainBase p' + (F.chains p').length →
      (segs.getD t ⟨0, 0, 0, 0, 0, false⟩).pathIdx = p'.1 := by
    intro p' t ht1 ht2
    have hb := hbase_get p' (t - chainBase p') (by wr_omega)
    rw [Nat.add_sub_of_le ht1] at hb; rw [hb]; exact (F.seg_valid p' _ (by wr_omega)).1
  have hprev_end : (segs.getD lo ⟨0, 0, 0, 0, 0, false⟩).endPos = x := by
    have hb1 := hbase_get pi (lo - chainBase pi) (by wr_omega); rw [Nat.add_sub_of_le hpi_lo] at hb1
    have hb2 := hbase_get pi (lo - chainBase pi + 1) (by wr_omega)
    rw [show chainBase pi + (lo - chainBase pi + 1) = g by wr_omega] at hb2
    dsimp only [x]; rw [hb1, hb2]; exact (F.seg_chain pi (lo - chainBase pi) (by wr_omega)).2
  have hx_not : x ∉ pairEnds idxPairs := by
    have hsite_of_lo : ∀ (p : Fin u) (j : ℕ) (hj : j < (F.chains p).length),
        let s := (F.chains p)[j]'hj
        (Ps.getD p.1 ⟨[], []⟩).verts[s.lo]'(by have hv := F.seg_valid p j hj; exact Nat.lt_trans hv.2.1 hv.2.2.1) =
          S.sites.getD s.startPos 0 := fun p j hj => by
      have hv := F.seg_valid p j hj
      dsimp only; rw [← List.getD_eq_getElem _ 0 (Nat.lt_trans hv.2.1 hv.2.2.1)]; exact hv.2.2.2.2.2.1
    have hsite_of_hi : ∀ (p : Fin u) (j : ℕ) (hj : j < (F.chains p).length),
        let s := (F.chains p)[j]'hj
        (Ps.getD p.1 ⟨[], []⟩).verts[s.hi]'(by have hv := F.seg_valid p j hj; exact hv.2.2.1) =
          S.sites.getD s.endPos 0 := fun p j hj => by
      have hv := F.seg_valid p j hj
      dsimp only; rw [← List.getD_eq_getElem _ 0 hv.2.2.1]; exact hv.2.2.2.2.2.2
    have hpos_inj : ∀ (p₁ p₂ : Fin u) (i₁ i₂ : ℕ)
        (hi₁ : i₁ < (Ps.getD p₁.1 ⟨[], []⟩).verts.length)
        (hi₂ : i₂ < (Ps.getD p₂.1 ⟨[], []⟩).verts.length)
        (c₁ c₂ : ℕ), c₁ < S.sites.length → c₂ < S.sites.length →
        (Ps.getD p₁.1 ⟨[], []⟩).verts[i₁]'hi₁ = S.sites.getD c₁ 0 →
        (Ps.getD p₂.1 ⟨[], []⟩).verts[i₂]'hi₂ = S.sites.getD c₂ 0 →
        (p₁ ≠ p₂ ∨ i₁ ≠ i₂) → c₁ ≠ c₂ := by
      intro p1 p2 i1 i2 hi1 hi2 c1 c2 hc1 hc2 hv1 hv2 hne heq; subst heq
      have hveq := hv1.trans hv2.symm
      rcases hne with hpne | hine
      · exact F.paths_disj p1 p2 hpne _ (List.getElem_mem hi1) (hveq ▸ List.getElem_mem hi2)
      · by_cases hp : p1 = p2
        · subst hp; exact hine ((List.Nodup.getElem_inj_iff (F.paths_nodup p1)).mp hveq)
        · exact F.paths_disj p1 p2 hp _ (List.getElem_mem hi1) (hveq ▸ List.getElem_mem hi2)
    intro hmem
    obtain ⟨r, hr, hreq | hreq⟩ := mem_pairEnds_iff.mp hmem
    · obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hr
      have hk'u : k' < u := by simpa [idxPairs, sliceIdxPairs, hlen] using hk'
      obtain ⟨p', hp'lo, _, hp'hi, _⟩ := hvalid k' hk'u
      have hsegk' : segs.getD (slices[k']'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩ =
          (F.chains p')[(slices[k']'(by wr_omega)).1 - chainBase p']'(by wr_omega) := by
        have hb := hbase_get p' ((slices[k']'(by wr_omega)).1 - chainBase p') (by wr_omega)
        rwa [Nat.add_sub_of_le hp'lo] at hb
      simp only [idxPairs, sliceIdxPairs, List.getElem_map, x, hsegg, hsegk'] at hreq
      have hne_pi : pi ≠ p' ∨ ((F.chains pi)[g - chainBase pi]'(by wr_omega)).lo ≠
          ((F.chains p')[(slices[k']'(by wr_omega)).1 - chainBase p']'(by wr_omega)).lo := by
        by_cases hpp : pi = p'
        · subst hpp; right
          by_cases hkk : idx = k'
          · subst hkk
            have h1 := chain_site_pos_inj F pi (by wr_omega) (by wr_omega) (show lo - chainBase pi < g - chainBase pi by wr_omega)
            have h2 := (F.seg_valid pi (lo - chainBase pi) (by wr_omega)).2.1
            dsimp only [lo] at h1 h2; wr_omega
          · have hpi : (segs.getD (slices[idx]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
                (segs.getD (slices[k']'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
              rw [hpathIdx_const pi _ hpi_lo (by wr_omega), hpathIdx_const pi _ hp'lo (by wr_omega)]
            rcases hdisj idx hidx k' hk'u hkk hpi with h12 | h21
            · have h1 := chain_site_pos_inj F pi (by wr_omega) (by wr_omega) (show g - chainBase pi < (slices[k']'(by wr_omega)).1 - chainBase pi by wr_omega)
              have h2 := (F.seg_valid pi (g - chainBase pi) (by wr_omega)).2.1; wr_omega
            · have h1 := chain_site_pos_inj F pi (by wr_omega) (by wr_omega) (show (slices[k']'(by wr_omega)).1 - chainBase pi < g - chainBase pi by wr_omega)
              have h2 := (F.seg_valid pi ((slices[k']'(by wr_omega)).1 - chainBase pi) (by wr_omega)).2.1; wr_omega
        · exact Or.inl hpp
      have hv1 := F.seg_valid pi (g - chainBase pi) (by wr_omega)
      have hv2 := F.seg_valid p' ((slices[k']'(by wr_omega)).1 - chainBase p') (by wr_omega)
      exact hpos_inj pi p' _ _ (Nat.lt_trans hv1.2.1 hv1.2.2.1) (Nat.lt_trans hv2.2.1 hv2.2.2.1)
        _ _ hv1.2.2.2.1 hv2.2.2.2.1 (hsite_of_lo pi _ (by wr_omega)) (hsite_of_lo p' _ (by wr_omega)) hne_pi hreq
    · obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hr
      have hk'u : k' < u := by simpa [idxPairs, sliceIdxPairs, hlen] using hk'
      obtain ⟨p', hp'lo, _, hp'hi, _⟩ := hvalid k' hk'u
      have hsegk' : segs.getD ((slices[k']'(by wr_omega)).2 - 1) ⟨0, 0, 0, 0, 0, false⟩ =
          (F.chains p')[(slices[k']'(by wr_omega)).2 - 1 - chainBase p']'(by wr_omega) := by
        have hb := hbase_get p' ((slices[k']'(by wr_omega)).2 - 1 - chainBase p') (by wr_omega)
        rwa [Nat.add_sub_of_le (by wr_omega)] at hb
      simp only [idxPairs, sliceIdxPairs, List.getElem_map, x, hsegg, hsegk'] at hreq
      have hne_pi : pi ≠ p' ∨ ((F.chains pi)[g - chainBase pi]'(by wr_omega)).lo ≠
          ((F.chains p')[(slices[k']'(by wr_omega)).2 - 1 - chainBase p']'(by wr_omega)).hi := by
        by_cases hpp : pi = p'
        · subst hpp; right
          by_cases hkk : idx = k'
          · subst hkk
            have h2 := (F.seg_valid pi (g - chainBase pi) (by wr_omega)).2.1
            simp only [show (slices[idx]'(by wr_omega)).2 - 1 - chainBase pi = g - chainBase pi by wr_omega]; wr_omega
          · have hpi : (segs.getD (slices[idx]'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
                (segs.getD (slices[k']'(by wr_omega)).1 ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
              rw [hpathIdx_const pi _ hpi_lo (by wr_omega), hpathIdx_const pi _ hp'lo (by wr_omega)]
            rcases hdisj idx hidx k' hk'u hkk hpi with h12 | h21
            · have h1 := chain_site_pos_inj F pi (by wr_omega) (by wr_omega) (show g - chainBase pi < (slices[k']'(by wr_omega)).2 - 1 - chainBase pi by wr_omega)
              have h2 := (F.seg_valid pi (g - chainBase pi) (by wr_omega)).2.1
              have h3 := (F.seg_valid pi ((slices[k']'(by wr_omega)).2 - 1 - chainBase pi) (by wr_omega)).2.1; wr_omega
            · have h1 := chain_site_pos_inj F pi (by wr_omega) (by wr_omega) (show (slices[k']'(by wr_omega)).2 - 1 - chainBase pi < g - chainBase pi - 1 by wr_omega)
              have h2 := (F.seg_valid pi (g - chainBase pi - 1) (by wr_omega)).2.1
              have h3 := (F.seg_chain pi (g - chainBase pi - 1) (by wr_omega)).1
              simp only [show g - chainBase pi - 1 + 1 = g - chainBase pi by wr_omega] at h3; wr_omega
        · exact Or.inl hpp
      have hv1 := F.seg_valid pi (g - chainBase pi) (by wr_omega)
      have hv2 := F.seg_valid p' ((slices[k']'(by wr_omega)).2 - 1 - chainBase p') (by wr_omega)
      exact hpos_inj pi p' _ _ (Nat.lt_trans hv1.2.1 hv1.2.2.1) hv2.2.2.1
        _ _ hv1.2.2.2.1 hv2.2.2.2.2.1 (hsite_of_lo pi _ (by wr_omega)) (hsite_of_hi p' _ (by wr_omega)) hne_pi hreq
  have hcrop := pairEnds_crop_nodup_lt hnd hlt (show idx < idxPairs.length by wr_omega) hx_lt hx_not
  refine ⟨hi_len2, hother1, hx_lt, ?_, ?_⟩
  · intro hfind
    have hsp : sliceIdxPairs segs (slices.set idx (lo, lo + 1)) =
        cropFirst idxPairs ⟨idx, by wr_omega⟩ x := by
      rw [sliceIdxPairs_set_eq]; unfold cropFirst; congr 1
      simp only [Nat.add_sub_cancel]; rw [hprev_end]; simp [idxPairs, sliceIdxPairs, lo]
    have hlen_cf : (cropFirst idxPairs ⟨idx, by wr_omega⟩ x).length = u := by simp [cropFirst, hidx_len]
    have hcr' : IsCrookedPairing S.sites (mapSitePairs S.sites (cropFirst idxPairs ⟨idx, by wr_omega⟩ x)) :=
      (findCrookedSplitIdx_lt_iff hS.2.1 (by rw [hlen_cf]; wr_omega) hcrop.1.1 hcrop.1.2).mp
        (by rw [hlen_cf]; exact hfind)
    have htv := totalVisits_set_add slices (show idx < slices.length by wr_omega) (lo, lo + 1)
    refine ⟨hsp, ⟨by simp [hlen], ?_, ?_, by rw [hsp]; exact hcrop.1.1, by rw [hsp]; exact hcrop.1.2,
      by rwa [hsp]⟩, by wr_omega⟩
    · intro k hk; simp only [List.getElem_set]
      split_ifs with heq
      · exact ⟨pi, hpi_lo, by wr_omega, by wr_omega, fun t ht1 ht2 => hpi_nc t ht1 (by wr_omega)⟩
      · exact hvalid k hk
    · intro ka hka kb hkb hab hpab; simp only [List.getElem_set] at hpab ⊢
      by_cases h1 : idx = ka
      · by_cases h2 : idx = kb
        · exact absurd (h1.symm.trans h2) hab
        · simp only [eq_true h1, eq_false h2, ↓reduceIte] at hpab ⊢
          subst h1; have := hdisj idx hidx kb hkb hab hpab; wr_omega
      · by_cases h2 : idx = kb
        · simp only [eq_false h1, eq_true h2, ↓reduceIte] at hpab ⊢
          subst h2; have := hdisj ka hka idx hidx hab hpab; wr_omega
        · simp only [eq_false h1, eq_false h2, ↓reduceIte] at hpab ⊢
          exact hdisj ka hka kb hkb hab hpab
  · intro hfind
    have hsp : sliceIdxPairs segs (slices.set idx (lo + 1, lo + 2)) =
        cropSecond idxPairs ⟨idx, by wr_omega⟩ x := by
      rw [sliceIdxPairs_set_eq]; unfold cropSecond; congr 1
      simp [idxPairs, sliceIdxPairs, lo, hi_len2, x, g]
    have hlen_cs : (cropSecond idxPairs ⟨idx, by wr_omega⟩ x).length = u := by simp [cropSecond, hidx_len]
    have hcr' : IsCrookedPairing S.sites (mapSitePairs S.sites (cropSecond idxPairs ⟨idx, by wr_omega⟩ x)) :=
      (findCrookedSplitIdx_lt_iff hS.2.1 (by rw [hlen_cs]; wr_omega) hcrop.2.1 hcrop.2.2).mp
        (by rw [hlen_cs]; exact hfind)
    have htv := totalVisits_set_add slices (show idx < slices.length by wr_omega) (lo + 1, lo + 2)
    refine ⟨hsp, ⟨by simp [hlen], ?_, ?_, by rw [hsp]; exact hcrop.2.1, by rw [hsp]; exact hcrop.2.2,
      by rwa [hsp]⟩, by wr_omega⟩
    · intro k hk; simp only [List.getElem_set]
      split_ifs with heq
      · exact ⟨pi, by wr_omega, by wr_omega, by wr_omega, fun t ht1 ht2 => hpi_nc t (by wr_omega) (by wr_omega)⟩
      · exact hvalid k hk
    · intro ka hka kb hkb hab hpab; simp only [List.getElem_set] at hpab ⊢
      have hpi : (segs.getD lo ⟨0, 0, 0, 0, 0, false⟩).pathIdx =
          (segs.getD (lo + 1) ⟨0, 0, 0, 0, 0, false⟩).pathIdx := by
        rw [hpathIdx_const pi lo hpi_lo (by wr_omega), hpathIdx_const pi (lo + 1) (by wr_omega) (by wr_omega)]
      by_cases h1 : idx = ka
      · by_cases h2 : idx = kb
        · exact absurd (h1.symm.trans h2) hab
        · simp only [eq_true h1, eq_false h2, ↓reduceIte] at hpab ⊢
          subst h1; have := hdisj idx hidx kb hkb hab (hpi.trans hpab); wr_omega
      · by_cases h2 : idx = kb
        · simp only [eq_false h1, eq_true h2, ↓reduceIte] at hpab ⊢
          subst h2; have := hdisj ka hka idx hidx hab (hpab.trans hpi.symm); wr_omega
        · simp only [eq_false h1, eq_false h2, ↓reduceIte] at hpab ⊢
          exact hdisj ka hka kb hkb hab hpab

end MinorDecomp

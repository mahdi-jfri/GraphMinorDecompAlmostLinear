module

public import MinorDecomp.Wall.CrosscapStrip
public import MinorDecomp.Wall.CrosscapBlockSubtrans
public import MinorDecomp.Wall.FlatTransAlgoStripTestProg
public import MinorDecomp.Wall.FlatTransAlgoRingMarks
public import MinorDecomp.Nest.Lemma107LetterStrip
public import WordRAM.Std.Array
public import WordRAM.Module
public import WordRAM.Sep.Spec
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Flipped-Society Bridge and Word-RAM Helper for Crosscap Lemma 10.6

For a society `S` with disjoint boundary segments `X, Y`, `letterFlipSociety S X Y` reorders
`S.sites` as `X ++ Y.reverse ++ rest` (`MinorDecomp/Nest/Lemma107LetterStrip.lean`).
This file establishes:
1. Pure equivalence lemmas showing that a crosscap subtransaction `(Q, XQ, YQ)` in
   `deleteVertsSociety S Z` (with contiguous sub-boundaries `XQ ⊆ X`, `YQ ⊆ Y`) is a planar
   subtransaction `(Q, XQ, YQ.reverse)` in `deleteVertsSociety (letterFlipSociety S X Y) Z`,
   with identical `stripSubgraph`, identical `IsIsolatedTransaction`, identical `IsFlatTransaction`,
   and identical `flatBlockHitOut` assertion.
2. `ccStrip_canonicalLiftTx_block`: canonical edge-reindexed lifting of a `Z`-avoiding contiguous
   block of a `CrosscapOrthTransData`.
3. `ccStripBuildFlipSites` (and `ccStripFlipMod`): a deterministic `O(n + |Ω|)` Word-RAM procedure
   that builds `Y.reverse` and `letterFlipSites S.sites X Y` in memory.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## 1. Pure flipped-society and reversed-slice bridge lemmas -/

public section

lemma ccStrip_idxOf_reverse {l : List ℕ} (hnd : l.Nodup) {v : ℕ} (hv : v ∈ l) :
    l.reverse.idxOf v = l.length - 1 - l.idxOf v := by
  have hlt : l.idxOf v < l.length := List.idxOf_lt_length_iff.mpr hv
  have hrev_nd : l.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hpos : l.length - 1 - l.idxOf v < l.reverse.length := by
    rw [List.length_reverse]; wr_omega
  have hget : l.reverse[l.length - 1 - l.idxOf v]'hpos = v := by
    rw [List.getElem_reverse]
    have hidx : l.length - 1 - (l.length - 1 - l.idxOf v) = l.idxOf v := by wr_omega
    simp only [hidx, List.getElem_idxOf hlt]
  have hlt2 : l.reverse.idxOf v < l.reverse.length :=
    List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hv)
  have hget2 : l.reverse[l.reverse.idxOf v]'hlt2 = v := List.getElem_idxOf hlt2
  exact (hrev_nd.getElem_inj_iff).mp (hget2.trans hget.symm)

lemma ccStrip_subSlice_reverse {l : List ℕ} {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < l.length) :
    subSlice l.reverse (l.length - 1 - hi) (l.length - 1 - lo) = (subSlice l lo hi).reverse := by
  have hlen1 : (subSlice l.reverse (l.length - 1 - hi) (l.length - 1 - lo)).length = hi - lo + 1 := by
    simp only [subSlice, List.length_take, List.length_drop, List.length_reverse]
    wr_omega
  have hlen2 : (subSlice l lo hi).reverse.length = hi - lo + 1 := by
    simp only [List.length_reverse, subSlice, List.length_take, List.length_drop]
    wr_omega
  refine List.ext_getElem (hlen1.trans hlen2.symm) fun k hk1 hk2 => ?_
  have hk : k < hi - lo + 1 := hlen1 ▸ hk1
  simp only [subSlice, List.getElem_reverse, List.getElem_take, List.getElem_drop]
  have hlen3 : ((l.drop lo).take (hi - lo + 1)).length = hi - lo + 1 := by
    simp only [List.length_take, List.length_drop]; wr_omega
  congr 1
  wr_omega

lemma ccStrip_letterFlipSites_length {Ω X Y : List ℕ}
    (hΩ : Ω.Nodup) (hX_nd : X.Nodup) (hY_nd : Y.Nodup)
    (hX_sub : ∀ v ∈ X, v ∈ Ω) (hY_sub : ∀ v ∈ Y, v ∈ Ω)
    (hXY : Disjoint {v | v ∈ X} {v | v ∈ Y}) :
    (letterFlipSites Ω X Y).length = Ω.length := by
  have hnd : (letterFlipSites Ω X Y).Nodup := letterFlipSites_nodup hΩ hX_nd hY_nd hXY
  have hperm : (letterFlipSites Ω X Y).Perm Ω := by
    refine (List.perm_ext_iff_of_nodup hnd hΩ).mpr fun v => ?_
    exact letterFlipSites_mem hX_sub hY_sub v
  exact hperm.length_eq

lemma ccStrip_letterFlip_isValid {S : Society} (hS : S.IsValid) {X Y : List ℕ}
    (hX : IsSegmentList S.sites X) (hY : IsSegmentList S.sites Y)
    (hXY : Disjoint {v | v ∈ X} {v | v ∈ Y}) :
    (letterFlipSociety S X Y).IsValid := by
  have hX_nd : X.Nodup := isSegmentList_nodup hS.2.1 hX
  have hY_nd : Y.Nodup := isSegmentList_nodup hS.2.1 hY
  have hX_sub : ∀ v ∈ X, v ∈ S.sites := isSegmentList_subset hX
  have hY_sub : ∀ v ∈ Y, v ∈ S.sites := isSegmentList_subset hY
  refine ⟨hS.1, letterFlipSites_nodup hS.2.1 hX_nd hY_nd hXY, fun v hv => ?_⟩
  exact hS.2.2 v ((letterFlipSites_mem hX_sub hY_sub v).mp hv)

lemma ccStrip_isSegmentList_letterFlip_X (Ω X Y : List ℕ) :
    IsSegmentList (letterFlipSites Ω X Y) X :=
  ⟨0, by simp [letterFlipSites]⟩

lemma ccStrip_isSegmentList_letterFlip_Yrev (Ω X Y : List ℕ) :
    IsSegmentList (letterFlipSites Ω X Y) Y.reverse := by
  refine ⟨X.length, ?_⟩
  unfold letterFlipSites
  rw [List.rotate_append_length_eq]
  exact ⟨Ω.filter (fun v => decide (v ∉ X ∧ v ∉ Y)) ++ X, by simp [List.append_assoc]⟩

private lemma ccStrip_isSegment_of_isSegmentList {Ω L : List ℕ} (h : IsSegmentList Ω L) :
    IsSegment Ω {v | v ∈ L} := by
  obtain ⟨r, ⟨suf, hrot⟩⟩ := h
  have hlen : L.length ≤ Ω.length := by
    have := congrArg List.length hrot
    rw [List.length_append, List.length_rotate] at this; wr_omega
  refine ⟨r, L.length, hlen, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv
    rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    have hpos : (r + j) % Ω.length < Ω.length := Nat.mod_lt _ (by wr_omega)
    rw [List.getD_eq_getElem _ _ hpos]
    have hget : (Ω.rotate r)[j]'(by rw [List.length_rotate]; wr_omega) = Ω[(r + j) % Ω.length]'hpos := by
      rw [List.getElem_rotate]; congr 1; rw [Nat.add_comm]
    rw [← hget]
    have hpref : (L ++ suf)[j]'(by simp; wr_omega) = L[j]'hj := List.getElem_append_left hj
    rw [← hpref]
    congr 1
    exact hrot.symm
  · rintro ⟨j, hj, rfl⟩
    have hpos : (r + j) % Ω.length < Ω.length := Nat.mod_lt _ (by wr_omega)
    rw [List.getD_eq_getElem _ _ hpos]
    have hget : (Ω.rotate r)[j]'(by rw [List.length_rotate]; wr_omega) = Ω[(r + j) % Ω.length]'hpos := by
      rw [List.getElem_rotate]; congr 1; rw [Nat.add_comm]
    rw [← hget]
    have hpref : (L ++ suf)[j]'(by simp; wr_omega) = L[j]'hj := List.getElem_append_left hj
    have hmem : (Ω.rotate r)[j]'(by rw [List.length_rotate]; wr_omega) = L[j]'hj := by
      rw [← hpref]; congr 1; exact hrot.symm
    rw [hmem]
    exact List.getElem_mem hj

lemma ccStrip_crosscap_to_planar_flip {S : Society} {Z : Finset ℕ}
    {X Y : List ℕ} (hX_sub : ∀ v ∈ X, v ∈ S.sites) (hY_sub : ∀ v ∈ Y, v ∈ S.sites)
    {Q : Transaction} {loX hiX loY hiY : ℕ}
    (hC : IsCrosscapWithSegments (deleteVertsSociety S Z) Q (subSlice X loX hiX) (subSlice Y loY hiY)) :
    IsPlanarWithSegments (deleteVertsSociety (letterFlipSociety S X Y) Z) Q
      (subSlice X loX hiX) (subSlice Y loY hiY).reverse := by
  let S' := letterFlipSociety S X Y
  let SZ := deleteVertsSociety S Z
  let SZ' := deleteVertsSociety S' Z
  let XQ := subSlice X loX hiX
  let YQ := subSlice Y loY hiY
  have hmem : ∀ v, v ∈ SZ'.sites ↔ v ∈ SZ.sites := letterFlipSites_mem hX_sub hY_sub
  have hXQ_seg : IsSegmentList SZ'.sites XQ :=
    subSlice_isSegmentList (ccStrip_isSegmentList_letterFlip_X S.sites X Y) loX hiX
  have hYQ_seg : IsSegmentList SZ'.sites YQ.reverse := by
    by_cases hcond : loY ≤ hiY ∧ hiY < Y.length
    · rw [← ccStrip_subSlice_reverse hcond.1 hcond.2]
      exact subSlice_isSegmentList (ccStrip_isSegmentList_letterFlip_Yrev S.sites X Y) _ _
    · have hseg_sub : ∃ pre suf, Y = pre ++ YQ ++ suf := by
        refine ⟨Y.take loY, (Y.drop loY).drop (hiY - loY + 1), ?_⟩
        dsimp only [YQ, subSlice]
        rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
      obtain ⟨pre, suf, hYeq⟩ := hseg_sub
      have hYrev : Y.reverse = suf.reverse ++ YQ.reverse ++ pre.reverse := by
        rw [hYeq, List.reverse_append, List.reverse_append, List.append_assoc]
      refine ⟨X.length + suf.reverse.length, ?_⟩
      change YQ.reverse <+: (letterFlipSites S.sites X Y).rotate (X.length + suf.reverse.length)
      unfold letterFlipSites
      rw [← List.rotate_rotate, List.rotate_append_length_eq, hYrev,
        List.append_assoc, List.append_assoc, List.append_assoc suf.reverse,
        List.rotate_append_length_eq]
      exact ⟨pre.reverse ++ (S.sites.filter fun v => decide (v ∉ X ∧ v ∉ Y)) ++ X ++ suf.reverse,
        by simp [List.append_assoc]⟩
  have hdisj : Disjoint {v | v ∈ XQ} {v | v ∈ YQ.reverse} := by
    have heq : {v | v ∈ YQ.reverse} = {v | v ∈ YQ} := by ext v; simp
    rw [heq]; exact hC.2.2.2.2.1
  have hcyc : CyclicSublist (XQ ++ YQ.reverse) SZ'.sites := by
    refine ⟨0, ?_⟩
    simp only [List.rotate_zero, SZ', deleteVertsSociety, S', letterFlipSociety, letterFlipSites]
    have h1 : XQ.Sublist X := subSlice_sublist X loX hiX
    have h2 : YQ.reverse.Sublist Y.reverse := (subSlice_sublist Y loY hiY).reverse
    have h3 : (XQ ++ YQ.reverse).Sublist (X ++ Y.reverse) := List.Sublist.append h1 h2
    exact h3.trans (by
      rw [← List.append_assoc]
      exact List.sublist_append_left (X ++ Y.reverse) _)
  obtain ⟨xs, ys, hxs_len, hys_len, hends, hxs_sub, hys_sub⟩ := hC.2.2.2.2.2.2
  have htx : Q.IsTransaction SZ' := by
    refine ⟨?_, hC.1.2.1, ?_⟩
    · intro q hq
      obtain ⟨hpath, hinner⟩ := hC.1.1 q hq
      exact ⟨hpath, fun v hv hvs => hinner v hv ((hmem _).mp hvs)⟩
    · refine ⟨{v | v ∈ XQ}, {v | v ∈ YQ.reverse},
        ccStrip_isSegment_of_isSegmentList hXQ_seg,
        ccStrip_isSegment_of_isSegmentList hYQ_seg, hdisj, fun q hq => ?_⟩
      rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
      have hfi := hends ⟨i, hi⟩
      have hxm : xs[i]'(hxs_len.symm ▸ hi) ∈ XQ := hxs_sub.subset (List.getElem_mem _)
      have hym : ys[i]'(hys_len.symm ▸ hi) ∈ YQ.reverse :=
        List.mem_reverse.mpr (hys_sub.subset (List.getElem_mem _))
      rcases hfi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ hxm, h2 ▸ hym⟩
      · exact Or.inr ⟨h1 ▸ hym, h2 ▸ hxm⟩
  refine ⟨htx, hC.2.1, hXQ_seg, hYQ_seg, hdisj, Or.inl hcyc,
    xs, ys, hxs_len, hys_len, hends, hxs_sub, hys_sub.reverse⟩

lemma ccStrip_stripSubgraph_flip_eq {S : Society} {Z : Finset ℕ} {X Y : List ℕ}
    (hX_sub : ∀ v ∈ X, v ∈ S.sites) (hY_sub : ∀ v ∈ Y, v ∈ S.sites)
    (Q : Transaction) (XQ YQ : List ℕ) :
    stripSubgraph (deleteVertsSociety (letterFlipSociety S X Y) Z) Q XQ YQ.reverse =
      stripSubgraph (deleteVertsSociety S Z) Q XQ YQ := by
  exact letter_stripSubgraph_congr (S' := deleteVertsSociety (letterFlipSociety S X Y) Z)
    (S := deleteVertsSociety S Z) rfl (letterFlipSites_mem hX_sub hY_sub) Q
    (fun _ => Iff.rfl) (fun _ => List.mem_reverse)

lemma ccStrip_isolated_iff_flip {S : Society} {Z : Finset ℕ} {X Y : List ℕ}
    (hX_sub : ∀ v ∈ X, v ∈ S.sites) (hY_sub : ∀ v ∈ Y, v ∈ S.sites)
    (Q : Transaction) (XQ YQ : List ℕ) :
    IsIsolatedTransaction (deleteVertsSociety (letterFlipSociety S X Y) Z) Q XQ YQ.reverse ↔
      IsIsolatedTransaction (deleteVertsSociety S Z) Q XQ YQ := by
  unfold IsIsolatedTransaction
  rw [ccStrip_stripSubgraph_flip_eq hX_sub hY_sub Q XQ YQ]
  rfl

lemma ccStrip_flat_iff_flip {S : Society} {Z : Finset ℕ} {X Y : List ℕ}
    (hX_sub : ∀ v ∈ X, v ∈ S.sites) (hY_sub : ∀ v ∈ Y, v ∈ S.sites)
    (Q : Transaction) (XQ YQ : List ℕ) :
    IsFlatTransaction (deleteVertsSociety (letterFlipSociety S X Y) Z) Q XQ YQ.reverse ↔
      IsFlatTransaction (deleteVertsSociety S Z) Q XQ YQ.reverse := by
  unfold IsFlatTransaction stripSociety
  have hsub : stripSubgraph (deleteVertsSociety (letterFlipSociety S X Y) Z) Q XQ YQ.reverse =
      stripSubgraph (deleteVertsSociety S Z) Q XQ YQ.reverse := by
    rw [ccStrip_stripSubgraph_flip_eq hX_sub hY_sub Q XQ YQ, stripSubgraph_reverse_Y]
  rw [hsub]
  rfl

lemma ccStrip_flatBlockHitOut_flip_eq {outBuf newHp : ℕ} {S : Society} {Z : Finset ℕ}
    {X Y : List ℕ} (hS : S.IsValid)
    (hX : IsSegmentList S.sites X) (hY : IsSegmentList S.sites Y)
    (hXY : Disjoint {v | v ∈ X} {v | v ∈ Y})
    (Q : Transaction) (XQ YQ : List ℕ) :
    flatBlockHitOut outBuf newHp (letterFlipSociety S X Y) Z Q XQ YQ.reverse =
      flatBlockHitOut outBuf newHp S Z Q XQ YQ.reverse := by
  have hX_sub : ∀ v ∈ X, v ∈ S.sites := isSegmentList_subset hX
  have hY_sub : ∀ v ∈ Y, v ∈ S.sites := isSegmentList_subset hY
  have hlen : (letterFlipSociety S X Y).sites.length = S.sites.length :=
    ccStrip_letterFlipSites_length hS.2.1 (isSegmentList_nodup hS.2.1 hX)
      (isSegmentList_nodup hS.2.1 hY) hX_sub hY_sub hXY
  have hsub : stripSubgraph (deleteVertsSociety (letterFlipSociety S X Y) Z) Q XQ YQ.reverse =
      stripSubgraph (deleteVertsSociety S Z) Q XQ YQ.reverse := by
    rw [ccStrip_stripSubgraph_flip_eq hX_sub hY_sub Q XQ YQ, stripSubgraph_reverse_Y]
  unfold flatBlockHitOut
  dsimp only
  rw [hlen, hsub]
  rfl

/-- Canonical edge-reindexed lifting of a `Z`-avoiding contiguous block `L .. R_idx` of a
`CrosscapOrthTransData` `D` yields a valid `IsCrosscapWithSegments` transaction with segments
`(D.subBankX L R_idx, D.subBankY L R_idx)` in `deleteVertsSociety S Z`. -/
theorem ccStrip_canonicalLiftTx_block
    {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (hC : IsCrosscapWithSegments S P X Y)
    {Z : Finset ℕ} {L R_idx : Fin w} (hLR : L < R_idx)
    (hnoZ : ∀ j : Fin w, L ≤ j → j ≤ R_idx → ∀ v ∈ (D.pO j).verts, v ∉ Z) :
    let m := R_idx.1 - L.1 + 1
    let Q_orig : Transaction := ⟨List.ofFn fun t : Fin m => D.pO ⟨L.1 + t.1, by have := R_idx.2; wr_omega⟩⟩
    let Q := canonicalLiftTx S.graph Z Q_orig
    Q.paths.length = m ∧
    (∀ t : Fin Q.paths.length,
      Q.paths[t].verts = (D.pO ⟨L.1 + t.1, by have := R_idx.2; have := t.2; simp [Q, canonicalLiftTx, Q_orig] at this; wr_omega⟩).verts ∧
      Q.paths[t].first = D.xs ⟨L.1 + t.1, by have := R_idx.2; have := t.2; simp [Q, canonicalLiftTx, Q_orig] at this; wr_omega⟩ ∧
      Q.paths[t].last = D.ys ⟨L.1 + t.1, by have := R_idx.2; have := t.2; simp [Q, canonicalLiftTx, Q_orig] at this; wr_omega⟩) ∧
    IsCrosscapWithSegments (deleteVertsSociety S Z) Q (D.subBankX L R_idx) (D.subBankY L R_idx) := by
  intro m Q_orig Q
  obtain ⟨Q', hQ'len, hQ'props, hQ'cc⟩ := D.block_subtransaction hS hC hLR
    (fun j h1 h2 => hnoZ j (Fin.mk_le_mk.mpr h1) (Fin.mk_le_mk.mpr h2))
  have hQlen : Q.paths.length = m := by simp [Q, canonicalLiftTx, Q_orig, m]
  have hQget : ∀ t : Fin Q.paths.length,
      Q.paths[t] = canonicalLiftPath S.graph Z (D.pO ⟨L.1 + t.1, by have := R_idx.2; have := t.2; wr_omega⟩) := by
    intro ⟨t, ht⟩
    simp only [Q, canonicalLiftTx, Q_orig, Fin.getElem_fin, List.getElem_map, List.getElem_ofFn]
  have hQprops : ∀ t : Fin Q.paths.length,
      Q.paths[t].verts = (D.pO ⟨L.1 + t.1, by have := R_idx.2; have := t.2; wr_omega⟩).verts ∧
      Q.paths[t].first = D.xs ⟨L.1 + t.1, by have := R_idx.2; have := t.2; wr_omega⟩ ∧
      Q.paths[t].last = D.ys ⟨L.1 + t.1, by have := R_idx.2; have := t.2; wr_omega⟩ := by
    intro t
    rw [hQget t]
    exact ⟨rfl, D.hpO_first _, D.hpO_last _⟩
  refine ⟨hQlen, hQprops, ?_⟩
  have htx : Q.IsTransaction (deleteVertsSociety S Z) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_iff_getElem.mp hq with ⟨t, ht, rfl⟩
      have hqt := hQget ⟨t, ht⟩
      simp only [Fin.getElem_fin] at hqt
      rw [hqt]
      let col : Fin w := ⟨L.1 + t, by have := R_idx.2; wr_omega⟩
      have hcol_noZ : ∀ v ∈ (D.pO col).verts, v ∉ Z :=
        hnoZ col (Fin.mk_le_mk.mpr (by wr_omega)) (Fin.mk_le_mk.mpr (by dsimp [m] at hQlen; wr_omega))
      exact ⟨canonicalLiftPath_isPathIn (D.hpO_path col).1 hcol_noZ, (D.hpO_path col).2⟩
    · intro i j hne v hvi hvj
      rw [(hQprops i).1] at hvi
      rw [(hQprops j).1] at hvj
      exact Set.disjoint_left.mp
        (D.hpO_disj _ _ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; wr_omega))))
        hvi hvj
    · obtain ⟨A, B, hA, hB, hAB, hends⟩ := hQ'cc.1.2.2
      refine ⟨A, B, hA, hB, hAB, fun q hq => ?_⟩
      rcases List.mem_iff_getElem.mp hq with ⟨t, ht, rfl⟩
      have ht' : t < Q'.paths.length := by wr_omega
      have hp1 := hQprops ⟨t, ht⟩
      have hp2 := hQ'props ⟨t, ht'⟩
      simp only [Fin.getElem_fin] at hp1 hp2
      have hfeq : (Q.paths[t]'ht).first = (Q'.paths[t]'ht').first := hp1.2.1.trans hp2.2.1.symm
      have hleq : (Q.paths[t]'ht).last = (Q'.paths[t]'ht').last := hp1.2.2.trans hp2.2.2.symm
      rw [hfeq, hleq]
      exact hends (Q'.paths[t]'ht') (List.getElem_mem ht')
  obtain ⟨xs, ys, hxs_len, hys_len, hends', hxs_sub, hys_sub⟩ := hQ'cc.2.2.2.2.2.2
  refine ⟨htx, by wr_omega, hQ'cc.2.2.1, hQ'cc.2.2.2.1, hQ'cc.2.2.2.2.1, hQ'cc.2.2.2.2.2.1,
    xs, ys, hxs_len.trans (by wr_omega), hys_len.trans (by wr_omega), fun i => ?_, hxs_sub, hys_sub⟩
  have hi' : i.1 < Q'.paths.length := by wr_omega
  have hp1 := hQprops i
  have hp2 := hQ'props ⟨i.1, hi'⟩
  simp only [Fin.getElem_fin] at hp1 hp2
  have hfeq : (Q.paths[i.1]'i.2).first = (Q'.paths[i.1]'hi').first := hp1.2.1.trans hp2.2.1.symm
  have hleq : (Q.paths[i.1]'i.2).last = (Q'.paths[i.1]'hi').last := hp1.2.2.trans hp2.2.2.symm
  simpa only [Fin.getElem_fin, hfeq, hleq] using hends' ⟨i.1, hi'⟩

end

/-! ## 2. Word-RAM helper to build `Y.reverse` and `letterFlipSites S.sites X Y` -/

@[expose] public section

/-- Scan `sp[0 .. sLen - 1]` and append every element `v` with `markBuf[v] = 0` into `dst`.
Returns the number of elements written. -/
wram_def ccStripAppendUnmarked (sp, sLen, markBuf, dst) {
  k := 0
  for i in 0 .. sLen {
    v := mem[sp + i]
    if mem[markBuf + v] == 0 {
      mem[dst + k] := v
      k := k + 1
    }
  }
  return k
}

/-- Specification for `ccStripAppendUnmarked`. -/
def ccStripAppendUnmarkedSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (sites, marks, old) args =>
    let kept := sites.filter (fun v => decide (marks.getD v 0 = 0))
    ⨆ (sp : ℕ) (mp : ℕ) (dst : ℕ),
    ⌜args = [sp, sites.length, mp, dst] ∧ 1 < 2 ^ w ∧
      (∀ v ∈ sites, v < marks.length) ∧
      old.length = kept.length ∧
      sp + sites.length < 2 ^ w ∧ mp + marks.length < 2 ^ w ∧ dst + old.length < 2 ^ w⌝ *
    Assn.list sp sites * Assn.list mp marks * Assn.list dst old
  post := fun (sites, marks, _) args ret =>
    let kept := sites.filter (fun v => decide (marks.getD v 0 = 0))
    ⨆ (sp : ℕ) (mp : ℕ) (dst : ℕ),
    ⌜args = [sp, sites.length, mp, dst] ∧ ret = kept.length⌝ *
    Assn.list sp sites * Assn.list mp marks * Assn.list dst kept

/-- Build `yRev = Y.reverse` and `spFlip = letterFlipSites sites X Y` in `O(n + sLen)` time. -/
wram_def ccStripBuildFlipSites (copyP revP fillP markP appendP : ℕ)
    (sp, sLen, xp, xLen, yp, yLen, n, yRev, spFlip, markBuf) {
  unused := copyP(yp, yRev, yLen)
  unused := revP(yRev, yLen)
  unused := copyP(xp, spFlip, xLen)
  unused := copyP(yRev, spFlip + xLen, yLen)
  unused := fillP(markBuf, n, 0)
  unused := markP(xp, 0, xLen, markBuf)
  unused := markP(yp, 0, yLen, markBuf)
  unused := appendP(sp, sLen, markBuf, spFlip + xLen + yLen)
  return 0
}

/-- Specification for `ccStripBuildFlipSites`. -/
def ccStripBuildFlipSitesSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (sites, X, Y, n) args =>
    ⨆ (sp : ℕ) (xp : ℕ) (yp : ℕ) (yRev : ℕ) (spFlip : ℕ) (markBuf : ℕ),
    ⌜args = [sp, sites.length, xp, X.length, yp, Y.length, n, yRev, spFlip, markBuf] ∧
      1 < 2 ^ w ∧
      sites.Nodup ∧ X.Nodup ∧ Y.Nodup ∧
      (∀ v ∈ sites, v < n) ∧
      (∀ v ∈ X, v ∈ sites) ∧ (∀ v ∈ Y, v ∈ sites) ∧
      Disjoint {v | v ∈ X} {v | v ∈ Y} ∧
      sp + sites.length < 2 ^ w ∧ xp + X.length < 2 ^ w ∧ yp + Y.length < 2 ^ w ∧
      yRev + Y.length < 2 ^ w ∧ spFlip + sites.length < 2 ^ w ∧ markBuf + n < 2 ^ w⌝ *
    Assn.list sp sites * Assn.list xp X * Assn.list yp Y *
    Assn.block yRev Y.length * Assn.block spFlip sites.length * Assn.block markBuf n
  post := fun (sites, X, Y, n) args ret =>
    ⨆ (sp : ℕ) (xp : ℕ) (yp : ℕ) (yRev : ℕ) (spFlip : ℕ) (markBuf : ℕ),
    ⌜args = [sp, sites.length, xp, X.length, yp, Y.length, n, yRev, spFlip, markBuf] ∧ ret = 0⌝ *
    Assn.list sp sites * Assn.list xp X * Assn.list yp Y *
    Assn.list yRev Y.reverse * Assn.list spFlip (letterFlipSites sites X Y) *
    Assn.block markBuf n

/-- Self-contained deterministic module providing `sc_cc_build_flip_sites`. -/
def ccStripFlipMod : WordRAM.Module String :=
  ⟨[("sc_cc_build_flip_sites", fun idx => ccStripBuildFlipSites
      (idx "sc_cc_copy") (idx "sc_cc_reverse") (idx "sc_cc_fill")
      (idx "sc_cc_mark") (idx "sc_cc_append_unmarked")),
    ("sc_cc_copy", fun _ => WordRAM.Std.copy),
    ("sc_cc_reverse", fun _ => WordRAM.Std.reverse),
    ("sc_cc_fill", fun _ => WordRAM.Std.fill),
    ("sc_cc_mark", fun _ => markSlice),
    ("sc_cc_append_unmarked", fun _ => ccStripAppendUnmarked)]⟩

end

public section

private lemma filter_take_succ_eq {α : Type*} (l : List α) (p : α → Bool) {i : ℕ}
    (hi : i < l.length) :
    (l.take (i + 1)).filter p =
      (l.take i).filter p ++ (if p (l[i]'hi) then [l[i]'hi] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  cases hp : p (l[i]'hi) <;> simp [hp]

private lemma filter_take_len_le {α : Type*} (l : List α) (p : α → Bool) (i : ℕ) :
    ((l.take i).filter p).length ≤ (l.filter p).length := by
  have hsub : (l.take i).Sublist l := List.take_sublist i l
  exact (hsub.filter p).length_le

private lemma set_append_drop_at_len {xs rest : List ℕ} {v : ℕ}
    (hpos : xs.length < (xs ++ rest).length) :
    (xs ++ rest).set xs.length v = (xs ++ [v]) ++ rest.drop 1 := by
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self, List.append_assoc]
  cases rest with
  | nil => simp at hpos
  | cons a t => simp

theorem ccStripAppendUnmarked_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ccStripAppendUnmarked) :
    Meets w p f ((ccStripAppendUnmarkedSpec w).withCost fun x _ => 40 * x.1.length + 25) := by
  sep_enter ⟨sites, marks, old⟩ with hw hvm hlen hsp hmp hdst
  let pred : ℕ → Bool := fun v => decide (marks.getD v 0 = 0)
  let kept := sites.filter pred
  sep_run
  sep_for fun i =>
    let cur := (sites.take i).filter pred
    ⟨[sp, sites.length, mp, dst, cur.length, i, if i = 0 then 0 else sites.getD (i - 1) 0],
      i ≤ sites.length,
      25 * (sites.length - i) + 4,
      [Assn.list sp sites, Assn.list mp marks, Assn.list dst (cur ++ old.drop cur.length)]⟩
  · -- Loop body: i < sites.length
    have hvi : sites[i]'hhi < marks.length := hvm _ (List.getElem_mem hhi)
    have hgetm : marks[sites[i]'hhi]'hvi = marks.getD (sites[i]'hhi) 0 :=
      (List.getD_eq_getElem marks 0 hvi).symm
    have hstep := filter_take_succ_eq sites pred hhi
    by_cases hz : marks[sites[i]'hhi]'hvi = 0
    · have hp_true : pred (sites[i]'hhi) = true := by
        simp only [pred, decide_eq_true_eq, ← hgetm, hz]
      have hcur_next : (sites.take (i + 1)).filter pred = (sites.take i).filter pred ++ [sites[i]'hhi] := by
        rw [hstep, hp_true]; simp
      have hle_next : ((sites.take (i + 1)).filter pred).length ≤ kept.length :=
        filter_take_len_le sites pred (i + 1)
      have hlt_cur : ((sites.take i).filter pred).length < kept.length := by
        rw [hcur_next, List.length_append, List.length_singleton] at hle_next; wr_omega
      have hlen' : old.length = kept.length := hlen
      have hlen_buf : (((sites.take i).filter pred) ++ old.drop ((sites.take i).filter pred).length).length =
          kept.length := by
        rw [List.length_append, List.length_drop, hlen']; wr_omega
      have hset_eq : (((sites.take i).filter pred) ++ old.drop ((sites.take i).filter pred).length).set
          ((sites.take i).filter pred).length (sites[i]'hhi) =
          ((sites.take (i + 1)).filter pred) ++ old.drop ((sites.take (i + 1)).filter pred).length := by
        rw [hcur_next, List.length_append, List.length_singleton, ← List.drop_drop]
        exact set_append_drop_at_len (xs := (sites.take i).filter pred)
          (rest := old.drop ((sites.take i).filter pred).length) (by rw [hlen_buf]; exact hlt_cur)
      have hreg_v : (if i + 1 = 0 then 0 else sites.getD (i + 1 - 1) 0) = sites[i]'hhi := by
        simp [List.getD, List.getElem?_eq_getElem hhi]
      sep_run
    · have hp_false : pred (sites[i]'hhi) = false := by
        simp only [pred, decide_eq_false_iff_not, ← hgetm]; exact hz
      have hcur_next : (sites.take (i + 1)).filter pred = (sites.take i).filter pred := by
        rw [hstep, hp_false]; simp
      have hreg_v : (if i + 1 = 0 then 0 else sites.getD (i + 1 - 1) 0) = sites[i]'hhi := by
        simp [List.getD, List.getElem?_eq_getElem hhi]
      sep_run
  · -- Post-loop: i = sites.length
    have hdone : (sites.take sites.length).filter pred = kept := by
      rw [List.take_length]
    sep_run
    · rw [hdone, show old.drop kept.length = [] from List.drop_eq_nil_of_le (by dsimp [kept, pred]; wr_omega),
        List.append_nil]
    · rw [hdone]

theorem ccStripBuildFlipSites_meets {w : ℕ} {p : Program}
    {f copyP revP fillP markP appendP : ℕ}
    (hp : p.procs[f]? = some (ccStripBuildFlipSites copyP revP fillP markP appendP))
    (hcopy : Meets w p copyP ((WordRAM.Std.copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hrev : Meets w p revP ((WordRAM.Std.reverseSpec w).withCost fun x _ => 21 * x.length + 20))
    (hfill : Meets w p fillP ((WordRAM.Std.fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hmark : Meets w p markP ((markSliceSpec w).withCost fun x _ => 50 * x.2.2.2 + 30))
    (happend : Meets w p appendP ((ccStripAppendUnmarkedSpec w).withCost fun x _ => 40 * x.1.length + 25)) :
    Meets w p f ((ccStripBuildFlipSitesSpec w).withCost fun x _ =>
      20 * x.2.2.2 + 260 * x.1.length + 210) := by
  sep_enter ⟨sites, X, Y, n⟩ with hw hS_nd hX_nd hY_nd hvn hX_sub hY_sub hXY hsp hxp hyp hyRev hspF hmb
  have hflip_len : (letterFlipSites sites X Y).length = sites.length :=
    ccStrip_letterFlipSites_length hS_nd hX_nd hY_nd hX_sub hY_sub hXY
  have hXY_len : X.length + Y.length ≤ sites.length := by
    have h1 := hflip_len
    simp only [letterFlipSites, List.length_append, List.length_reverse] at h1
    wr_omega
  have hrest_len : (sites.filter fun v => decide (v ∉ X ∧ v ∉ Y)).length =
      sites.length - X.length - Y.length := by
    have h1 := hflip_len
    simp only [letterFlipSites, List.length_append, List.length_reverse] at h1
    wr_omega
  have hblk_eq : ∀ (a k : ℕ), Assn.block a k = ⨆ xs : List ℕ, ⌜xs.length = k⌝ * Assn.list a xs :=
    fun _ _ => rfl
  have hsp_split : Assn.block spFlip sites.length =
      Assn.block spFlip X.length * Assn.block (spFlip + X.length) Y.length *
      Assn.block (spFlip + X.length + Y.length) (sites.length - X.length - Y.length) := by
    conv_lhs => rw [show sites.length = X.length + (Y.length + (sites.length - X.length - Y.length)) by wr_omega]
    rw [Assn.block_add, Assn.block_add, Nat.add_assoc, mul_assoc]
  sep_apply hsp_split
  sep_apply hblk_eq yRev Y.length
  sep_apply hblk_eq spFlip X.length
  sep_apply hblk_eq (spFlip + X.length) Y.length
  sep_apply hblk_eq (spFlip + X.length + Y.length) (sites.length - X.length - Y.length)
  sep_apply hblk_eq markBuf n
  let m0 := List.replicate n 0
  let m1 := markSlicePrefix X m0 0 X.length
  let m2 := markSlicePrefix Y m1 0 Y.length
  have hm0_len : m0.length = n := List.length_replicate
  have hm1_len : m1.length = n := by
    simp only [m1, length_markSlicePrefix, hm0_len]
  have hm2_len : m2.length = n := by
    simp only [m2, length_markSlicePrefix, hm1_len]
  have hX_idx : ∀ t < X.length, X.getD (0 + t) 0 < m0.length := by
    intro t ht
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht, hm0_len]
    exact hvn _ (hX_sub _ (List.getElem_mem ht))
  have hY_idx : ∀ t < Y.length, Y.getD (0 + t) 0 < m1.length := by
    intro t ht
    rw [Nat.zero_add, List.getD_eq_getElem _ _ ht, hm1_len]
    exact hvn _ (hY_sub _ (List.getElem_mem ht))
  have hm2_zero : ∀ v < n, m2.getD v 0 = 0 ↔ v ∉ X ∧ v ∉ Y := by
    intro v hv
    have h2 := markSlicePrefix_getD_ne_zero_iff Y m1 0 Y.length v (hm1_len.symm ▸ hv)
    have h1 := markSlicePrefix_getD_ne_zero_iff X m0 0 X.length v (hm0_len.symm ▸ hv)
    have h0 : m0.getD v 0 = 0 := by simp [m0]
    have hmemX : (∃ t < X.length, X.getD (0 + t) 0 = v) ↔ v ∈ X := by
      constructor
      · rintro ⟨t, ht, heq⟩
        rw [Nat.zero_add, List.getD_eq_getElem _ _ ht] at heq
        exact heq ▸ List.getElem_mem ht
      · intro h; obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp h
        exact ⟨t, ht, by rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact heq⟩
    have hmemY : (∃ t < Y.length, Y.getD (0 + t) 0 = v) ↔ v ∈ Y := by
      constructor
      · rintro ⟨t, ht, heq⟩
        rw [Nat.zero_add, List.getD_eq_getElem _ _ ht] at heq
        exact heq ▸ List.getElem_mem ht
      · intro h; obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp h
        exact ⟨t, ht, by rw [Nat.zero_add, List.getD_eq_getElem _ _ ht]; exact heq⟩
    simp only [m2, m1] at h2 ⊢
    constructor
    · intro hz
      have hnz : ¬ (markSlicePrefix Y m1 0 Y.length).getD v 0 ≠ 0 := not_not.mpr hz
      rw [h2, not_or] at hnz
      have h1z : ¬ m1.getD v 0 ≠ 0 := hnz.1
      rw [h1, not_or] at h1z
      exact ⟨fun hx => h1z.2 (hmemX.mpr hx), fun hy => hnz.2 (hmemY.mpr hy)⟩
    · rintro ⟨hnx, hny⟩
      by_contra hnz
      rcases h2.mp hnz with h1nz | hmy
      · rcases h1.mp h1nz with h0nz | hmx
        · exact h0nz h0
        · exact hnx (hmemX.mp hmx)
      · exact hny (hmemY.mp hmy)
  have hfilt_eq : sites.filter (fun v => decide (m2.getD v 0 = 0)) =
      sites.filter (fun v => decide (v ∉ X ∧ v ∉ Y)) := by
    refine List.filter_congr fun v hv => ?_
    simp only [decide_eq_decide]
    exact hm2_zero v (hvn v hv)
  sep_step from (Y, _)
  sep_step from Y
  sep_step from (X, _)
  sep_step from (Y.reverse, _)
  sep_step from (xs_4, 0)
  have hrep_m0 : List.replicate xs_4.length 0 = m0 := by simp [m0, h_4]
  sep_apply (congrArg (Assn.list markBuf) hrep_m0)
  sep_step from (X, m0, 0, X.length)
  sep_step from (Y, m1, 0, Y.length)
  have hsites_m2 : ∀ v ∈ sites, v < m2.length := fun v hv => hm2_len.symm ▸ hvn v hv
  have hxs3_len : xs_3.length = (sites.filter fun v => decide (m2.getD v 0 = 0)).length := by
    rw [hfilt_eq, hrest_len, h_3]
  have hdst_lt : spFlip + X.length + Y.length + xs_3.length < 2 ^ w := by wr_omega
  sep_step from (sites, m2, xs_3)
  have hsp_reasm : Assn.list spFlip X * Assn.list (spFlip + X.length) Y.reverse *
      Assn.list (spFlip + X.length + Y.length) (sites.filter fun v => decide (m2.getD v 0 = 0)) =
      Assn.list spFlip (letterFlipSites sites X Y) := by
    rw [hfilt_eq, letterFlipSites, Assn.list_append, Assn.list_append, List.length_reverse,
      Nat.add_assoc, mul_assoc]
  sep_apply hsp_reasm
  sep_apply (Assn.list_le_block (a := markBuf) hm2_len)
  sep_run

theorem ccStripAppendUnmarked_noRand : ccStripAppendUnmarked.NoRand := by
  simp [ccStripAppendUnmarked, forRange, forUp, Stmt.NoRand]

theorem ccStripBuildFlipSites_noRand (copyP revP fillP markP appendP : ℕ) :
    (ccStripBuildFlipSites copyP revP fillP markP appendP).NoRand := by
  simp [ccStripBuildFlipSites, Stmt.NoRand]

theorem ccStripFlipMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : ccStripFlipMod.Placed p idx) :
    Meets w p (idx "sc_cc_build_flip_sites") ((ccStripBuildFlipSitesSpec w).withCost fun x _ =>
      20 * x.2.2.2 + 260 * x.1.length + 210) := by
  apply ccStripBuildFlipSites_meets
  · exact hp.get (n := "sc_cc_build_flip_sites")
      (b := fun idx => ccStripBuildFlipSites (idx "sc_cc_copy") (idx "sc_cc_reverse")
        (idx "sc_cc_fill") (idx "sc_cc_mark") (idx "sc_cc_append_unmarked"))
      (by first | mem_step | simp [ccStripFlipMod])
  · exact WordRAM.Std.copy_meets
      (hp.get (n := "sc_cc_copy") (b := fun _ => WordRAM.Std.copy) (by first | mem_step | simp [ccStripFlipMod]))
  · exact WordRAM.Std.reverse_meets
      (hp.get (n := "sc_cc_reverse") (b := fun _ => WordRAM.Std.reverse) (by first | mem_step | simp [ccStripFlipMod]))
  · exact WordRAM.Std.fill_meets
      (hp.get (n := "sc_cc_fill") (b := fun _ => WordRAM.Std.fill) (by first | mem_step | simp [ccStripFlipMod]))
  · exact markSlice_meets
      (hp.get (n := "sc_cc_mark") (b := fun _ => markSlice) (by first | mem_step | simp [ccStripFlipMod]))
  · exact ccStripAppendUnmarked_meets
      (hp.get (n := "sc_cc_append_unmarked") (b := fun _ => ccStripAppendUnmarked)
        (by first | mem_step | simp [ccStripFlipMod]))

theorem ccStripFlipMod_deterministic :
    ccStripFlipMod.NoRand ∧ ccStripFlipMod.names.Nodup := by
  constructor
  · intro pair hmem idx
    simp only [ccStripFlipMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ccStripBuildFlipSites_noRand _ _ _ _ _
    · simp [WordRAM.Std.copy, forRange, forUp, Stmt.NoRand]
    · simp [WordRAM.Std.reverse, Stmt.NoRand]
    · simp [WordRAM.Std.fill, forRange, forUp, Stmt.NoRand]
    · simp [markSlice, forRange, forUp, Stmt.NoRand]
    · exact ccStripAppendUnmarked_noRand
  · decide

end

end MinorDecomp.Wall

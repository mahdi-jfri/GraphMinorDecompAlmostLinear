module

public import MinorDecomp.Wall.CrosscapOrthTrans
public import MinorDecomp.Wall.CrosscapJumpElim
public import MinorDecomp.Wall.CrosscapBlockSubtrans
public import MinorDecomp.Wall.CrosscapStrip
public import MinorDecomp.Wall.FlatTransDisj
import MinorDecomp.Wram.FastArithHook

/-!
# Geometric disjointness helpers for `[GSW, Lemma 7.1]` (crosscap transactions)

Thin wrappers delegating all crosscap disjointness helpers to the unified `OrthFullView` lemmas in
`JumpElim.lean` and `FlatTransDisj.lean` (`revY = false`).
-/

namespace MinorDecomp

namespace Wall

public section

lemma cc_ft_innerHVerts_disj_col {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (c1 c2 : Fin w) (hne' : c1 ≠ c2) :
    ∀ x ∈ D.innerHVerts c1, x ∉ (D.pO c2).verts ∧ x ∉ D.innerHVerts c2 :=
  D.toFullView.innerHVerts_disj_col c1 c2 hne'

lemma cc_ft_innerHVerts_sub_CI0 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (col : Fin w) (x : ℕ) (hx : x ∈ D.innerHVerts col) :
    x ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts :=
  (D.toFullView.innerHVerts_sub_CI0 col x hx).1

lemma cc_ft_ring0Arc_isSimplePath {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (q : Fin (2 * w)) : IsSimplePath S.graph.adj (D.ring0Arc q) :=
  D.toFullView.ring0Arc_isSimplePath q

lemma cc_ft_pO_disj_ringArc {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (r : Fin s) (loC hiC : Fin w) (hlo_le : loC.1 ≤ hiC.1)
    (col : Fin w) (hcol : col.1 < loC.1 ∨ hiC.1 < col.1)
    (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length)
    (htr : (D.cLo r ⟨loC.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨hiC.1, by omega⟩) ∨
           (D.cLo r ⟨w + loC.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + hiC.1, by omega⟩)) :
    ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∉ (D.pO col).verts :=
  ov_ft_pO_disj_ringArc D.toFullView r loC hiC hlo_le col hcol t ht htr

lemma cc_ft_pO_out_strip {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (hS : S.IsValid) (hCC : IsCrosscapWithSegments S P X Y)
    {Z : Finset ℕ} {Q : Transaction} {Lf Rf : Fin w} (hLR : Lf ≤ Rf)
    (hQcc : IsCrosscapWithSegments (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf))
    (hbdQ : ∀ v, v ∈ boundaryPathsVerts Q ↔ v ∈ (D.pO Lf).verts ∨ v ∈ (D.pO Rf).verts)
    {col : Fin w} (hcol_noZ : ∀ x ∈ (D.pO col).verts, x ∉ Z)
    (hout : col.1 < Lf.1 ∨ Rf.1 < col.1) :
    ∀ v ∈ (D.pO col).verts,
      v ∉ (stripSubgraph (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf)).verts :=
  ov_ft_pO_out_strip D.toFullView hLR hIso hbdQ hcol_noZ hout fun h => by
    change (D.pO col).first ∈ _ at h
    rw [D.hpO_first col] at h
    have hout' := D.xs_not_subBank_outside hS hCC hLR hout
    rcases stripSubgraph_sites_subset_cc hQcc h (isSegmentList_subset hCC.2.2.1 _ (D.xs_mem_X col)) with hX | hY
    · exact hout'.1 hX
    · exact hout'.2.1 hY

lemma cc_ft_innerH_out_strip {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (hS : S.IsValid) (hCC : IsCrosscapWithSegments S P X Y)
    {Z : Finset ℕ} {Q : Transaction} {Lf Rf : Fin w} (hLR : Lf ≤ Rf)
    (hQcc : IsCrosscapWithSegments (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf))
    (hbdQ : ∀ v, v ∈ boundaryPathsVerts Q ↔ v ∈ (D.pO Lf).verts ∨ v ∈ (D.pO Rf).verts)
    {col : Fin w} (hcol_noZ : ∀ x ∈ (D.pO col).verts, x ∉ Z)
    (hcol_HnoZ : ∀ x ∈ D.innerHVerts col, x ∉ Z)
    (hout : col.1 < Lf.1 ∨ Rf.1 < col.1) :
    ∀ v ∈ D.innerHVerts col,
      v ∉ (stripSubgraph (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf)).verts :=
  ov_ft_innerH_out_strip D.toFullView hLR hIso hbdQ hcol_HnoZ hout
    (cc_ft_pO_out_strip D hS hCC hLR hQcc hIso hbdQ hcol_noZ hout)

lemma cc_ft_ringArc_out_strip {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (hS : S.IsValid) (hCC : IsCrosscapWithSegments S P X Y)
    {Z : Finset ℕ} {Q : Transaction} {Lf Rf : Fin w} (hLR : Lf ≤ Rf)
    (hQcc : IsCrosscapWithSegments (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf))
    (hbdQ : ∀ v, v ∈ boundaryPathsVerts Q ↔ v ∈ (D.pO Lf).verts ∨ v ∈ (D.pO Rf).verts)
    (r : Fin s) (hCr_noZ : ∀ v ∈ (C r).verts, v ∉ Z)
    (loC hiC : Fin w) (hlo_lt : loC.1 < hiC.1)
    (hlo_noZ : ∀ x ∈ (D.pO loC).verts, x ∉ Z)
    (hsep : hiC.1 < Lf.1 ∨ Rf.1 < loC.1)
    (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length)
    (htr : (D.cLo r ⟨loC.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨hiC.1, by omega⟩) ∨
           (D.cLo r ⟨w + loC.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + hiC.1, by omega⟩)) :
    ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∉
      (stripSubgraph (deleteVertsSociety S Z) Q (D.subBankX Lf Rf) (D.subBankY Lf Rf)).verts :=
  ov_ft_ringArc_out_strip D.toFullView hLR hIso hbdQ r hCr_noZ loC hiC hlo_lt hsep
    (cc_ft_pO_out_strip D hS hCC hLR hQcc hIso hbdQ hlo_noZ (by rcases hsep with h | h <;> [left; right] <;> omega))
    t ht htr

lemma cc_ft_case1_splice_contra {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {Z : Finset ℕ} {𝒴 : Finset (Fin w)}
    (hno_jumps : ∀ (J : List ℕ) (i₁ i₂ : Fin w),
      IsSimplePath S.graph.adj J → 2 ≤ J.length →
      (∀ v ∈ J, v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts ∧ v ∉ Z) →
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
      (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
      (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
      SeqIndep i₁ i₂ → i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴)
    {Ja Jb : List ℕ} {ja1 jb2 : Fin w} {ua va ub vb w₀ : ℕ}
    (hJap : IsSimplePath S.graph.adj Ja) (hJbp : IsSimplePath S.graph.adj Jb)
    (hJaCI : ∀ v ∈ Ja, v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts ∧ v ∉ Z)
    (hJbCI : ∀ v ∈ Jb, v ∈ (T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts ∧ v ∉ Z)
    (hJain : ∀ v ∈ pathInner Ja, ∀ j : Fin w, v ∉ D.innerHVerts j)
    (hJbin : ∀ v ∈ pathInner Jb, ∀ j : Fin w, v ∉ D.innerHVerts j)
    (hua : ua ∈ D.innerHVerts ja1) (hJah : Ja.head? = some ua) (hJat : Ja.getLast? = some va)
    (hJbh : Jb.head? = some ub) (hvb : vb ∈ D.innerHVerts jb2) (hJbt : Jb.getLast? = some vb)
    (hseq : SeqIndep ja1 jb2) (hja1_c : ja1 ∉ 𝒴)
    (hwJa : w₀ ∈ pathInner Ja) (hwJb : w₀ ∈ pathInner Jb) : False :=
  ov_ft_case1_splice_contra D.toFullView hno_jumps hJap hJbp hJaCI hJbCI hJain hJbin hua hJah hJat hJbh hvb hJbt hseq hja1_c hwJa hwJb

lemma cc_ft_subBank_disj {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (hS : S.IsValid) (hCC : IsCrosscapWithSegments S P X Y)
    {La Ra Lb Rb : Fin w} (hLa : La < Ra) (hLb : Lb < Rb) (hsep : Ra < Lb ∨ Rb < La) :
    Disjoint {v | v ∈ D.subBankX La Ra ∨ v ∈ D.subBankY La Ra}
      {v | v ∈ D.subBankX Lb Rb ∨ v ∈ D.subBankY Lb Rb} :=
  ov_ft_subSlice_disj (isSegmentList_nodup hS.2.1 hCC.2.2.1) (isSegmentList_nodup hS.2.1 hCC.2.2.2.1) hCC.2.2.2.2.1
    (le_of_lt (D.xs_idxOf_strictMono hS hCC hLa)) (List.idxOf_lt_length_iff.mpr (D.xs_mem_X Ra))
    (le_of_lt (D.xs_idxOf_strictMono hS hCC hLb)) (List.idxOf_lt_length_iff.mpr (D.xs_mem_X Rb))
    (hsep.imp (fun h => D.xs_idxOf_strictMono hS hCC h) (fun h => D.xs_idxOf_strictMono hS hCC h))
    (le_of_lt (D.ys_idxOf_strictMono hS hCC hLa)) (List.idxOf_lt_length_iff.mpr (D.ys_mem_Y Ra))
    (le_of_lt (D.ys_idxOf_strictMono hS hCC hLb)) (List.idxOf_lt_length_iff.mpr (D.ys_mem_Y Rb))
    (hsep.imp (fun h => D.ys_idxOf_strictMono hS hCC h) (fun h => D.ys_idxOf_strictMono hS hCC h))

end

end Wall

end MinorDecomp

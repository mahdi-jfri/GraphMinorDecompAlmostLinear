/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarCertMain
public import MinorDecomp.Nest.BandAlgoGlueCrop
public import MinorDecomp.Nest.BandAlgoCropMain
public import WordRAM.Sep.Layout
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Separation-Logic and Size-Bound Helpers for the Planar Picture Program (`BandAlgoPlanarRunBase`)

Provides common building blocks for the staged Word-RAM program (`Nest/BandAlgoPlanarRun*.lean`)
computing `planarPictureWordsDet I st` (`Nest/BandAlgoPlanarDet.lean`):

1. Zero-copy separation-logic focusing of one or two parts inside `Assn.list p (encParts ls)`
   (`lp_encParts_focus`, `lp_encParts_focus2`) and free-region splitting (`lp_free_split`).
2. Uniform linear size bounds (`lpInSizeBounds`): every structural size of `I : Lemma107PlanarInput`
   (`G.n`, `G.m`, `M.F`, `R.cells.length`, `I.s`, `I.K`, `I.r`, `I.Gd.length`, `I.gpairs.length`,
   `I.nG o`, flattened cell lists, ring/ray lengths, and the sum of all radial path vertex lengths)
   is at most `I.enc.length`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

/-! ## 1. Separation-Logic Focusing -/

public section

theorem lp_free_split {h k n : ℕ} (hk : k ≤ n) :
    Assn.free h n = Assn.free h k * Assn.free (h + k) (n - k) := by
  have hEq : n = k + (n - k) := by wr_omega
  conv_lhs => rw [hEq]
  exact Assn.free_add' h k (n - k)

theorem lp_block_add (a m n : ℕ) :
    Assn.block a (m + n) = Assn.block a m * Assn.block (a + m) n :=
  Assn.block_add a m n

theorem lp_encParts_focus (p : ℕ) (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    let E := encParts ls
    let st := partStart ls i
    let len := (ls.getD i []).length
    Assn.list p E =
      Assn.list p (E.take st) * Assn.list (p + st) (ls.getD i []) *
      Assn.list (p + st + len) (E.drop (st + len)) := by
  intro E st len
  have hle : st + len ≤ E.length := partStart_add_le ls hi
  have hmid : (E.drop st).take len = ls.getD i [] := encParts_drop_take ls hi
  have hsplit : E = E.take st ++ ls.getD i [] ++ E.drop (st + len) := by
    have h1 : E = E.take st ++ E.drop st := (List.take_append_drop st E).symm
    have h2 : E.drop st = (E.drop st).take len ++ (E.drop st).drop len :=
      (List.take_append_drop len (E.drop st)).symm
    rw [hmid, List.drop_drop] at h2
    conv_lhs => rw [h1, h2]
    simp only [List.append_assoc]
  have htakeL : (E.take st).length = st := by rw [List.length_take]; wr_omega
  conv_lhs => rw [hsplit]
  rw [Assn.list_append, Assn.list_append, htakeL, List.length_append, htakeL, Nat.add_assoc]

theorem lp_encParts_focus2 (p : ℕ) (ls : List (List ℕ)) {i j : ℕ}
    (hij : i < j) (hj : j < ls.length) :
    let E := encParts ls
    let s1 := partStart ls i
    let l1 := (ls.getD i []).length
    let s2 := partStart ls j
    let l2 := (ls.getD j []).length
    Assn.list p E =
      Assn.list p (E.take s1) * Assn.list (p + s1) (ls.getD i []) *
      Assn.list (p + s1 + l1) ((E.drop (s1 + l1)).take (s2 - (s1 + l1))) *
      Assn.list (p + s2) (ls.getD j []) *
      Assn.list (p + s2 + l2) (E.drop (s2 + l2)) := by
  intro E s1 l1 s2 l2
  have hi : i < ls.length := Nat.lt_trans hij hj
  have hle2 : s2 + l2 ≤ E.length := partStart_add_le ls hj
  have h12 : s1 + l1 ≤ s2 := by
    have hs1 : s1 + l1 = partStart ls (i + 1) := (partStart_succ ls hi).symm
    rw [hs1]
    have hmono : ∀ a b, a ≤ b → b ≤ ls.length → partStart ls a ≤ partStart ls b := by
      intro a b hab _
      unfold partStart
      have hsub : ((ls.take a).map List.length) <+: ((ls.take b).map List.length) := by
        have htk : ls.take a = (ls.take b).take a := by
          rw [List.take_take, Nat.min_eq_left hab]
        rw [htk, List.map_take]
        exact List.take_prefix a _
      obtain ⟨t, ht⟩ := hsub
      rw [← ht, List.sum_append]
      wr_omega
    exact hmono (i + 1) j hij (Nat.le_of_lt hj)
  have hmid1 : (E.drop s1).take l1 = ls.getD i [] := encParts_drop_take ls hi
  have hmid2 : (E.drop s2).take l2 = ls.getD j [] := encParts_drop_take ls hj
  have hsplit : E = E.take s1 ++ ls.getD i [] ++ (E.drop (s1 + l1)).take (s2 - (s1 + l1)) ++
      ls.getD j [] ++ E.drop (s2 + l2) := by
    have hA : E = E.take s1 ++ E.drop s1 := (List.take_append_drop s1 E).symm
    have hB : E.drop s1 = ls.getD i [] ++ E.drop (s1 + l1) := by
      rw [← hmid1, ← List.drop_drop, List.take_append_drop]
    have hC : E.drop (s1 + l1) =
        (E.drop (s1 + l1)).take (s2 - (s1 + l1)) ++ E.drop s2 := by
      have h := (List.take_append_drop (s2 - (s1 + l1)) (E.drop (s1 + l1))).symm
      rw [List.drop_drop, show s1 + l1 + (s2 - (s1 + l1)) = s2 by wr_omega] at h
      exact h
    have hD : E.drop s2 = ls.getD j [] ++ E.drop (s2 + l2) := by
      rw [← hmid2, ← List.drop_drop, List.take_append_drop]
    conv_lhs => rw [hA, hB, hC, hD]
    simp only [List.append_assoc]
  have hL1 : (E.take s1).length = s1 := by rw [List.length_take]; wr_omega
  have hL3 : ((E.drop (s1 + l1)).take (s2 - (s1 + l1))).length = s2 - (s1 + l1) := by
    rw [List.length_take, List.length_drop]; wr_omega
  conv_lhs => rw [hsplit]
  rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append]
  simp only [List.length_append, hL1, hL3]
  have ha1 : p + (s1 + l1 + (s2 - (s1 + l1))) = p + s2 := by wr_omega
  have ha2 : p + (s1 + l1 + (s2 - (s1 + l1)) + l2) = p + s2 + l2 := by wr_omega
  have ha3 : p + (s1 + l1) = p + s1 + l1 := by wr_omega
  rw [ha1, ha2, ha3]

/-! ## 2. Uniform Linear Size Bounds for `Lemma107PlanarInput` -/

private lemma part_len_le_encParts (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    (ls.getD i []).length ≤ (encParts ls).length := by
  have h := partStart_add_le ls hi
  wr_omega

private lemma sum_take_le_encParts (ls : List (List ℕ)) :
    (ls.map List.length).sum ≤ (encParts ls).length := by
  rw [encParts_length]; wr_omega

private lemma rend_encode_bounds (R : Rendition) :
    R.map.F ≤ R.encode.length ∧
    (R.cells.map Cell.ports).flatten.length ≤ R.encode.length ∧
    (R.cells.map Cell.verts).flatten.length ≤ R.encode.length ∧
    (R.cells.map Cell.edges).flatten.length ≤ R.encode.length ∧
    (R.cells.flatMap Cell.encode).length ≤ R.encode.length ∧
    R.map.F + (R.cells.map Cell.verts).flatten.length ≤ R.encode.length := by
  have hmapL : R.map.F ≤ R.map.encode.length := by
    simp [NodeMap.encode, Map.encode]; wr_omega
  have hcell_sum : ∀ cs : List Cell,
      (cs.map Cell.ports).flatten.length ≤ (cs.flatMap Cell.encode).length ∧
      (cs.map Cell.verts).flatten.length ≤ (cs.flatMap Cell.encode).length ∧
      (cs.map Cell.edges).flatten.length ≤ (cs.flatMap Cell.encode).length := by
    intro cs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.length_append,
        Cell.encode, encList, List.length_cons]
      wr_omega
  obtain ⟨hp, hv, he⟩ := hcell_sum R.cells
  have hR : R.encode.length = R.map.encode.length + 3 + (R.cells.flatMap Cell.encode).length := by
    simp [Rendition.encode, List.length_append]; wr_omega
  wr_omega

/-- Every vertex of `S` covered by a rendition `R` is bounded by `R.map.F + |cells.verts.flatten|`. -/
private lemma society_n_le_rend_encode {S : Society} {R : Rendition} (hR : R.IsRendition S) :
    S.graph.n ≤ R.encode.length := by
  classical
  let sMap : Finset ℕ := (Finset.univ : Finset (Fin R.map.F)).biUnion fun z =>
    (R.map.lab z).toFinset
  let sCells : Finset ℕ := (R.cells.map Cell.verts).flatten.toFinset
  have hsub : Finset.range S.graph.n ⊆ sMap ∪ sCells := by
    intro v hv
    have hvlt : v < S.graph.n := Finset.mem_range.mp hv
    rw [Finset.mem_union]
    rcases hR.2.2.2.2.2.2.2.2.2.1 v hvlt with ⟨z, hz⟩ | ⟨c, hc, hvc⟩
    · left
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, by simp [hz]⟩
    · right
      exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨c.verts, List.mem_map_of_mem hc, hvc⟩)
  have hcard_map : sMap.card ≤ R.map.F := by
    calc sMap.card
        ≤ ∑ z : Fin R.map.F, ((R.map.lab z).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _z : Fin R.map.F, 1 := Finset.sum_le_sum fun z _ => by
          cases R.map.lab z <;> simp
      _ = R.map.F := by simp
  have hcard_cells : sCells.card ≤ (R.cells.map Cell.verts).flatten.length :=
    List.toFinset_card_le _
  have hcard : S.graph.n ≤ sMap.card + sCells.card := by
    calc S.graph.n = (Finset.range S.graph.n).card := (Finset.card_range _).symm
      _ ≤ (sMap ∪ sCells).card := Finset.card_le_card hsub
      _ ≤ sMap.card + sCells.card := Finset.card_union_le _ _
  have hrend := (rend_encode_bounds R).2.2.2.2.2
  wr_omega

/-- Bundled linear size bounds for `I : Lemma107PlanarInput`: every structural parameter and
flat list length is bounded by `E := I.enc.length`. -/
structure PlanarInputBounds (I : Lemma107PlanarInput) where
  hparts_len : I.parts.length = 7
  hcyl_len : (encodeCylinder I.T I.hR I.arcChoice I.hN I.P).length ≤ I.enc.length
  hL_enc : (Transaction.mk I.L).encode.length ≤ I.enc.length
  hGd_enc : (Transaction.mk I.Gd).encode.length ≤ I.enc.length
  hgpairs : 2 * I.gpairs.length ≤ I.enc.length
  hr : 2 * I.r ≤ I.enc.length
  hnG : ∀ o : Fin BandKind.planar.openings, I.nG o ≤ I.enc.length
  hs : I.s ≤ I.enc.length
  hK : I.K ≤ I.enc.length
  hnc : I.R.cells.length ≤ I.enc.length
  hn : I.S.graph.n ≤ I.enc.length
  hm : I.S.graph.m ≤ I.enc.length
  hG_enc : I.S.graph.encode.length ≤ I.enc.length
  hF : I.T.map.F ≤ I.enc.length
  hM_enc : I.T.map.encode.length ≤ I.enc.length
  hR_enc : I.R.encode.length ≤ I.enc.length
  hports_flat : (I.R.cells.map Cell.ports).flatten.length ≤ I.enc.length
  hverts_flat : (I.R.cells.map Cell.verts).flatten.length ≤ I.enc.length
  hedges_flat : (I.R.cells.map Cell.edges).flatten.length ≤ I.enc.length
  hcells_enc : (I.R.cells.flatMap Cell.encode).length ≤ I.enc.length
  hring_v : ∀ i : Fin I.s, (I.C i).verts.length ≤ I.enc.length
  hring_e : ∀ i : Fin I.s, (I.C i).edges.length ≤ I.enc.length
  hray_v : ∀ k : Fin I.K, (I.P k).verts.length ≤ I.enc.length
  hray_e : ∀ k : Fin I.K, (I.P k).edges.length ≤ I.enc.length
  hrays_v_sum : ((List.ofFn fun k : Fin I.K => (I.P k).verts).map List.length).sum ≤ I.enc.length
  hE_pos : 10 ≤ I.enc.length

/-- Every `I : Lemma107PlanarInput` satisfies `PlanarInputBounds I` unconditionally (using only
`I.hR`). -/
theorem planarInputBounds (I : Lemma107PlanarInput) : PlanarInputBounds I := by
  let cylPs := cylParts I.T I.hR I.arcChoice I.hN I.P
  let cylEnc := encodeCylinder I.T I.hR I.arcChoice I.hN I.P
  have hparts_len : I.parts.length = 7 := by
    simp [Lemma107PlanarInput.parts, BandKind.openings]
  have hcyl_len : cylEnc.length ≤ I.enc.length := by
    have h := part_len_le_encParts I.parts (i := 0) (by wr_omega)
    simpa [Lemma107PlanarInput.enc, Lemma107PlanarInput.parts, cylEnc] using h
  have hL_enc : (Transaction.mk I.L).encode.length ≤ I.enc.length := by
    have h := part_len_le_encParts I.parts (i := 1) (by wr_omega)
    simpa [Lemma107PlanarInput.enc, Lemma107PlanarInput.parts] using h
  have hGd_enc : (Transaction.mk I.Gd).encode.length ≤ I.enc.length := by
    have h := part_len_le_encParts I.parts (i := 2) (by wr_omega)
    simpa [Lemma107PlanarInput.enc, Lemma107PlanarInput.parts] using h
  have hgpairs : 2 * I.gpairs.length ≤ I.enc.length := by
    have h := part_len_le_encParts I.parts (i := 3) (by wr_omega)
    have hlen : (I.gpairs.flatMap fun x => [x.1, x.2]).length = 2 * I.gpairs.length := by
      induction I.gpairs with
      | nil => simp
      | cons a tl ih => simp [ih]; wr_omega
    simpa [Lemma107PlanarInput.enc, Lemma107PlanarInput.parts, hlen] using h
  have hr : 2 * I.r ≤ I.enc.length := by
    have h := part_len_le_encParts I.parts (i := 4) (by wr_omega)
    simpa [Lemma107PlanarInput.enc, Lemma107PlanarInput.parts, BandKind.blocks] using h
  have hnG : ∀ o : Fin BandKind.planar.openings, I.nG o ≤ I.enc.length := fun o => by
    have ho : o.1 = 0 ∨ o.1 = 1 := by have := o.2; simp [BandKind.openings] at this; wr_omega
    rcases ho with h0 | h1
    · have ho0 : o = ⟨0, by decide⟩ := Fin.ext h0
      subst ho0
      have h := part_len_le_encParts I.parts (i := 5) (by wr_omega)
      have hget : I.parts.getD 5 [] = List.ofFn fun k => (I.gap ⟨0, by decide⟩ k).1 := by
        simp [Lemma107PlanarInput.parts, BandKind.openings]
      rw [hget, List.length_ofFn] at h; exact h
    · have ho1 : o = ⟨1, by decide⟩ := Fin.ext h1
      subst ho1
      have h := part_len_le_encParts I.parts (i := 6) (by wr_omega)
      have hget : I.parts.getD 6 [] = List.ofFn fun k => (I.gap ⟨1, by decide⟩ k).1 := by
        simp [Lemma107PlanarInput.parts, BandKind.openings]
      rw [hget, List.length_ofFn] at h; exact h
  have hcyl_parts_len : cylPs.length = 9 + 3 * I.s + 2 * I.K + I.R.cells.length := by
    simp [cylPs, cylParts]; wr_omega
  have hcyl_ge : cylPs.length + 2 ≤ cylEnc.length := by
    have h := encParts_length cylPs
    change cylEnc.length = cylPs.length + 2 + (cylPs.map List.length).sum at h
    wr_omega
  have hG_enc : I.S.graph.encode.length ≤ I.enc.length := by
    have h := part_len_le_encParts cylPs (i := 1) (by wr_omega)
    have hget : cylPs.getD 1 [] = I.S.graph.encode := by simp [cylPs, cylParts]
    rw [hget] at h; exact le_trans h hcyl_len
  have hm : I.S.graph.m ≤ I.enc.length := by
    have hlen : I.S.graph.encode.length = 2 + 2 * I.S.graph.m := by
      unfold Graph.encode Graph.m encPairs
      simp only [List.length_cons]
      have hf : (I.S.graph.edges.flatMap fun p => [p.1, p.2]).length = 2 * I.S.graph.edges.length := by
        induction I.S.graph.edges with
        | nil => simp
        | cons _ _ ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons,
            List.length_nil] at ih ⊢
          wr_omega
      wr_omega
    wr_omega
  have hR_enc : I.R.encode.length ≤ I.enc.length := by
    have h := part_len_le_encParts cylPs (i := 3) (by wr_omega)
    have hget : cylPs.getD 3 [] = I.R.encode := by simp [cylPs, cylParts]
    rw [hget] at h; exact le_trans h hcyl_len
  have hM_enc : I.T.map.encode.length ≤ I.enc.length := by
    have h := part_len_le_encParts cylPs (i := 4) (by wr_omega)
    have hget : cylPs.getD 4 [] = I.T.map.encode := by simp [cylPs, cylParts]
    rw [hget] at h; exact le_trans h hcyl_len
  have hF : I.T.map.F ≤ I.enc.length := by
    have h1 : I.T.map.F ≤ I.T.map.encode.length := by
      simp [NodeMap.encode, Map.encode]; wr_omega
    wr_omega
  have hn : I.S.graph.n ≤ I.enc.length :=
    le_trans (society_n_le_rend_encode I.hR) hR_enc
  have hrend := rend_encode_bounds I.R
  have hring_v : ∀ i : Fin I.s, (I.C i).verts.length ≤ I.enc.length := fun i => by
    have h := part_len_le_encParts cylPs (i := 9 + i.1) (by wr_omega)
    have hget := cylParts_getD_ringVerts I.T I.hR I.arcChoice I.hN I.P i
    change (cylPs.getD (9 + i.1) []).length ≤ cylEnc.length at h
    rw [hget] at h; exact le_trans h hcyl_len
  have hring_e : ∀ i : Fin I.s, (I.C i).edges.length ≤ I.enc.length := fun i => by
    have h := part_len_le_encParts cylPs (i := 9 + I.s + i.1) (by wr_omega)
    have hget := cylParts_getD_ringEdges I.T I.hR I.arcChoice I.hN I.P i
    change (cylPs.getD (9 + I.s + i.1) []).length ≤ cylEnc.length at h
    rw [hget] at h; exact le_trans h hcyl_len
  have hray_v : ∀ k : Fin I.K, (I.P k).verts.length ≤ I.enc.length := fun k => by
    have h := part_len_le_encParts cylPs (i := 9 + 2 * I.s + k.1) (by wr_omega)
    have hget := cylParts_getD_rayVerts I.T I.hR I.arcChoice I.hN I.P k
    change (cylPs.getD (9 + 2 * I.s + k.1) []).length ≤ cylEnc.length at h
    rw [hget] at h; exact le_trans h hcyl_len
  have hray_e : ∀ k : Fin I.K, (I.P k).edges.length ≤ I.enc.length := fun k => by
    have h := part_len_le_encParts cylPs (i := 9 + 2 * I.s + I.K + k.1) (by wr_omega)
    have hget := cylParts_getD_rayEdges I.T I.hR I.arcChoice I.hN I.P k
    change (cylPs.getD (9 + 2 * I.s + I.K + k.1) []).length ≤ cylEnc.length at h
    rw [hget] at h; exact le_trans h hcyl_len
  have hrays_v_sum : ((List.ofFn fun k : Fin I.K => (I.P k).verts).map List.length).sum ≤ I.enc.length := by
    have hsum := sum_take_le_encParts cylPs
    have hle_sum : ((List.ofFn fun k : Fin I.K => (I.P k).verts).map List.length).sum ≤
        (cylPs.map List.length).sum := by
      dsimp only [cylPs, cylParts]
      simp only [List.map_append, List.sum_append]
      wr_omega
    exact le_trans (le_trans hle_sum hsum) hcyl_len
  exact {
    hparts_len := hparts_len
    hcyl_len := hcyl_len
    hL_enc := hL_enc
    hGd_enc := hGd_enc
    hgpairs := hgpairs
    hr := hr
    hnG := hnG
    hs := by wr_omega
    hK := by wr_omega
    hnc := by wr_omega
    hn := hn
    hm := hm
    hG_enc := hG_enc
    hF := hF
    hM_enc := hM_enc
    hR_enc := hR_enc
    hports_flat := le_trans hrend.2.1 hR_enc
    hverts_flat := le_trans hrend.2.2.1 hR_enc
    hedges_flat := le_trans hrend.2.2.2.1 hR_enc
    hcells_enc := le_trans hrend.2.2.2.2.1 hR_enc
    hring_v := hring_v
    hring_e := hring_e
    hray_v := hray_v
    hray_e := hray_e
    hrays_v_sum := hrays_v_sum
    hE_pos := by wr_omega }

end

end MinorDecomp

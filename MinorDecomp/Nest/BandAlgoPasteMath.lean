/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPasteSkelMath
public import MinorDecomp.Surface.PasteWords
import all MinorDecomp.Nest.BandSurface
import all MinorDecomp.Nest.Lemma107LetterSkel
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic Prism Skeletons and Face Pasting (Lemma 10.7)

Completes the pure mathematical side of the skeleton and pasting step (`BandAlgoPaste*`) for **Lemma
10.7** (`lem:band-step` of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in
Almost-Linear Time* (version of November 27, 2026)):

1. **Deterministic 4-gon and 8-gon prism cycle skeletons** (`letterRing4SkelDet_spec`,
   `letterRing8SkelDet_spec`), matching `letterRing4Skeleton` and `letterRing8Skeleton`
   (`Nest/Lemma107LetterSkel.lean`) with explicit base face flags preserved verbatim.
2. **Concrete single-face pasting via `NodeMap.pasteN`** (`pasteN_by_faceLabs`), lifting
   `NodeMap.pasteSimpleFace_by_faceLabs` through `NodeMap.pasteRenum`, so that pasting matches
   `NodeMap.pasteWords` (`Surface/PasteWords.lean`) and the Word-RAM module `bandPasteMod`.
-/

namespace MinorDecomp

/-! ## 1. Deterministic 4-gon and 8-gon Prism Cycle Skeletons -/

section PrismSpecs

private lemma abstract_goal {P : Prop} (h : ∀ G : Prop, G = P → G) : P := h P rfl

private lemma mkBaseNodeMapDet_eq' (M : Map) {K : ℕ} (vCls : Fin M.F → Fin K)
    (vClsL : List ℕ) (hv : ∀ z : Fin M.F, vClsL.getD z.1 0 = (vCls z).1)
    (cornersL : List ℕ) (hK : cornersL.length = K) :
    mkBaseNodeMapDet M vClsL cornersL =
      mkBaseNodeMap M vCls (fun i => cornersL[i.1]'(hK.symm ▸ i.2)) := by
  cases M with | mk F t0 t1 t2 =>
  simp only [mkBaseNodeMapDet, mkBaseNodeMap]
  congr 1; funext z
  rw [hv z, List.getD_eq_getElem _ _ (hK.symm ▸ (vCls z).2)]

private lemma mkBaseNodeMap_isNode_iff (M : Map) {K : ℕ} (vCls : Fin M.F → Fin K)
    (hsurj : ∀ i : Fin K, ∃ z : Fin M.F, vCls z = i)
    (cornersL : List ℕ) (hK : cornersL.length = K) (v : ℕ) :
    (mkBaseNodeMap M vCls (fun i => cornersL[i.1]'(hK.symm ▸ i.2))).IsNode v ↔ v ∈ cornersL := by
  constructor
  · rintro ⟨z, hz⟩
    simp only [Option.some.injEq] at hz
    rw [← hz]; exact List.getElem_mem _
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    obtain ⟨z, hz⟩ := hsurj ⟨i, hK ▸ hi⟩
    exact ⟨z, by simp only [hz]⟩

private lemma mkEdgeSubList_idx (M0 : NodeMap) (ls : List (List ℕ)) (h : 4 * ls.length ≤ M0.F)
    (i : Fin (mkEdgeSubList M0 ls h).length) :
    (mkEdgeSubList M0 ls h)[i].1.1 = 4 * i.1 := by
  change (mkEdgeSubList M0 ls h)[i.1].1.1 = 4 * i.1
  simp only [mkEdgeSubList, List.getElem_ofFn]

private lemma flatMap_snd_eq_flatten_map {α β : Type*} (l : List (α × List β)) :
    l.flatMap Prod.snd = (l.map Prod.snd).flatten := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]

private lemma mkEdgeSubList_flatMap (M0 : NodeMap) (ls : List (List ℕ))
    (h : 4 * ls.length ≤ M0.F) :
    (mkEdgeSubList M0 ls h).flatMap Prod.snd = ls.flatten := by
  rw [flatMap_snd_eq_flatten_map]
  congr 1
  apply List.ext_getElem
  · simp [mkEdgeSubList]
  · intro i h1 h2; simp [mkEdgeSubList]

private lemma mkEdgeSubList_snd (M0 : NodeMap) (ls : List (List ℕ)) (h : 4 * ls.length ≤ M0.F)
    (k : ℕ) (hk : k < (mkEdgeSubList M0 ls h).length) :
    (mkEdgeSubList M0 ls h)[k].2 = ls[k]'(by simpa [mkEdgeSubList] using hk) := by
  simp only [mkEdgeSubList, List.getElem_ofFn]; rfl

private lemma expandFlag_fwd_of (M0 : NodeMap) (edges : List (Fin M0.F × List ℕ))
    (hidx : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1)
    (ht0 : ∀ z : Fin M0.F, (M0.t0 z).1 / 4 = z.1 / 4)
    (ht2 : ∀ z : Fin M0.F, (M0.t2 z).1 / 4 = z.1 / 4)
    (ht2_val : ∀ z : Fin M0.F, z.1 % 4 = 0 → (M0.t2 z).1 = z.1 + 2)
    (u : Fin M0.F) (k : ℕ) (hk : k < edges.length) (hu : u.1 = 4 * k ∨ u.1 = 4 * k + 2)
    {c : ℕ} {l : List ℕ} (hlab : M0.lab u = some c) (he : edges[k].2 = l) :
    expandFlag M0 edges u = some c :: l.map some := by
  rw [expandFlag_fwd M0 edges hidx ht0 ht2 ht2_val u k hk hu, hlab, he]

private lemma expandFlag_bwd_of (M0 : NodeMap) (edges : List (Fin M0.F × List ℕ))
    (hidx : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1)
    (ht0 : ∀ z : Fin M0.F, (M0.t0 z).1 / 4 = z.1 / 4)
    (ht2 : ∀ z : Fin M0.F, (M0.t2 z).1 / 4 = z.1 / 4)
    (ht0_val : ∀ z : Fin M0.F, z.1 % 4 = 0 → (M0.t0 z).1 = z.1 + 1)
    (ht2_val : ∀ z : Fin M0.F, z.1 % 4 = 0 → (M0.t2 z).1 = z.1 + 2)
    (ht02_val : ∀ z : Fin M0.F, z.1 % 4 = 0 → (M0.t0 (M0.t2 z)).1 = z.1 + 3)
    (u : Fin M0.F) (k : ℕ) (hk : k < edges.length) (hu : u.1 = 4 * k + 1 ∨ u.1 = 4 * k + 3)
    {c : ℕ} {l : List ℕ} (hlab : M0.lab u = some c) (he : edges[k].2 = l) :
    expandFlag M0 edges u = some c :: l.reverse.map some := by
  rw [expandFlag_bwd M0 edges hidx ht0 ht2 ht0_val ht2_val ht02_val u k hk hu, hlab, he]

private lemma flatMap_face4 {α : Type*} (f : α → List (Option ℕ))
    {res : List (Option ℕ)} {fs : List α} {z0 z1 z2 z3 : α}
    (hL : res = fs.flatMap f) (hfl : fs = [z0, z1, z2, z3])
    {c0 c1 c2 c3 : ℕ} {l0 l1 l2 l3 : List ℕ}
    (e0 : f z0 = some c0 :: l0.map some) (e1 : f z1 = some c1 :: l1.map some)
    (e2 : f z2 = some c2 :: l2.map some) (e3 : f z3 = some c3 :: l3.map some) :
    res = ([c0] ++ l0 ++ [c1] ++ l1 ++ [c2] ++ l2 ++ [c3] ++ l3).map some := by
  rw [hL, hfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e0, e1, e2, e3,
    List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

private lemma flatMap_face8 {α : Type*} (f : α → List (Option ℕ))
    {res : List (Option ℕ)} {fs : List α} {z0 z1 z2 z3 z4 z5 z6 z7 : α}
    (hL : res = fs.flatMap f) (hfl : fs = [z0, z1, z2, z3, z4, z5, z6, z7])
    {c0 c1 c2 c3 c4 c5 c6 c7 : ℕ} {l0 l1 l2 l3 l4 l5 l6 l7 : List ℕ}
    (e0 : f z0 = some c0 :: l0.map some) (e1 : f z1 = some c1 :: l1.map some)
    (e2 : f z2 = some c2 :: l2.map some) (e3 : f z3 = some c3 :: l3.map some)
    (e4 : f z4 = some c4 :: l4.map some) (e5 : f z5 = some c5 :: l5.map some)
    (e6 : f z6 = some c6 :: l6.map some) (e7 : f z7 = some c7 :: l7.map some) :
    res = ([c0] ++ l0 ++ [c1] ++ l1 ++ [c2] ++ l2 ++ [c3] ++ l3 ++
           [c4] ++ l4 ++ [c5] ++ l5 ++ [c6] ++ l6 ++ [c7] ++ l7).map some := by
  rw [hL, hfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    e0, e1, e2, e3, e4, e5, e6, e7,
    List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

private lemma letterRing4VCls_surj : ∀ i : Fin 8, ∃ z : Fin 48, letterRing4VCls z = i
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, rfl⟩
  | ⟨2, _⟩ => ⟨⟨5, by decide⟩, rfl⟩
  | ⟨3, _⟩ => ⟨⟨9, by decide⟩, rfl⟩
  | ⟨4, _⟩ => ⟨⟨16, by decide⟩, rfl⟩
  | ⟨5, _⟩ => ⟨⟨17, by decide⟩, rfl⟩
  | ⟨6, _⟩ => ⟨⟨21, by decide⟩, rfl⟩
  | ⟨7, _⟩ => ⟨⟨25, by decide⟩, rfl⟩

private lemma letterRing8VCls_surj : ∀ i : Fin 16, ∃ z : Fin 96, letterRing8VCls z = i
  | ⟨0, _⟩ => ⟨⟨0, by decide⟩, rfl⟩
  | ⟨1, _⟩ => ⟨⟨1, by decide⟩, rfl⟩
  | ⟨2, _⟩ => ⟨⟨5, by decide⟩, rfl⟩
  | ⟨3, _⟩ => ⟨⟨9, by decide⟩, rfl⟩
  | ⟨4, _⟩ => ⟨⟨13, by decide⟩, rfl⟩
  | ⟨5, _⟩ => ⟨⟨17, by decide⟩, rfl⟩
  | ⟨6, _⟩ => ⟨⟨21, by decide⟩, rfl⟩
  | ⟨7, _⟩ => ⟨⟨25, by decide⟩, rfl⟩
  | ⟨8, _⟩ => ⟨⟨32, by decide⟩, rfl⟩
  | ⟨9, _⟩ => ⟨⟨33, by decide⟩, rfl⟩
  | ⟨10, _⟩ => ⟨⟨37, by decide⟩, rfl⟩
  | ⟨11, _⟩ => ⟨⟨41, by decide⟩, rfl⟩
  | ⟨12, _⟩ => ⟨⟨45, by decide⟩, rfl⟩
  | ⟨13, _⟩ => ⟨⟨49, by decide⟩, rfl⟩
  | ⟨14, _⟩ => ⟨⟨53, by decide⟩, rfl⟩
  | ⟨15, _⟩ => ⟨⟨57, by decide⟩, rfl⟩
  | ⟨k + 16, h⟩ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 16 k))

private lemma letterRing4FRep_val :
    ∀ i : Fin 6, (letterRing4FRep i).1 = #[0, 16, 2, 6, 10, 14].getD i.1 0 := by decide

private lemma letterRing8FRep_val :
    ∀ i : Fin 10, (letterRing8FRep i).1 = #[0, 32, 2, 6, 10, 14, 18, 22, 26, 30].getD i.1 0 := by
  decide

private lemma flatten12_eq (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : List ℕ) :
    [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11].flatten =
      l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private lemma flatten24_eq (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11
    l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 : List ℕ) :
    [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11,
     l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23].flatten =
      l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++
      l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 ++ l14 ++ l15 ++
      l16 ++ l17 ++ l18 ++ l19 ++ l20 ++ l21 ++ l22 ++ l23 := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private lemma append_assoc12 (c l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : List ℕ) :
    c ++ (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11) =
    c ++ l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ l8 ++ l9 ++ l10 ++ l11 := by
  simp only [← List.append_assoc]

private lemma append_assoc24 (c l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11
    l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 : List ℕ) :
    c ++ (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++
          l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 ++ l14 ++ l15 ++
          l16 ++ l17 ++ l18 ++ l19 ++ l20 ++ l21 ++ l22 ++ l23) =
    c ++ l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++
    l8 ++ l9 ++ l10 ++ l11 ++ l12 ++ l13 ++ l14 ++ l15 ++
    l16 ++ l17 ++ l18 ++ l19 ++ l20 ++ l21 ++ l22 ++ l23 := by
  simp only [← List.append_assoc]

public section

/-- **Deterministic 4-gon prism skeleton theorem:** `letterRing4SkelDet` satisfies every clause of
`letterRing4Skeleton` (`Nest/Lemma107LetterSkel.lean`), with face flags `[0, 16, 2, 6, 10, 14]`. -/
theorem letterRing4SkelDet_spec (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ)
    (inI0 inI1 inI2 inI3 inO0 inO1 inO2 inO3 inR0 inR1 inR2 inR3 : List ℕ)
    (hnd : ([a0, a1, a2, a3, b0, b1, b2, b3] ++
      inI0 ++ inI1 ++ inI2 ++ inI3 ++ inO0 ++ inO1 ++ inO2 ++ inO3 ++
      inR0 ++ inR1 ++ inR2 ++ inR3).Nodup) :
    let B := letterRing4SkelDet a0 a1 a2 a3 b0 b1 b2 b3
      inI0 inI1 inI2 inI3 inO0 inO1 inO2 inO3 inR0 inR1 inR2 inR3
    ∃ fs : Fin 6 → Fin B.F,
      (∀ i : Fin 6, (fs i).1 = #[0, 16, 2, 6, 10, 14].getD i.1 0) ∧
      B.IsValid ∧ B.eulerChar = 2 ∧
      (∀ v, B.IsNode v ↔ v ∈ [a0, a1, a2, a3, b0, b1, b2, b3] ++
        inI0 ++ inI1 ++ inI2 ++ inI3 ++ inO0 ++ inO1 ++ inO2 ++ inO3 ++
        inR0 ++ inR1 ++ inR2 ++ inR3) ∧
      (∀ i, B.IsSimpleFace (fs i)) ∧
      (∀ i j, B.SameFace (fs i) (fs j) → i = j) ∧
      (∀ z : Fin B.F, ∃ i, B.SameFace (fs i) z) ∧
      B.faceLabs (fs 0) = ([a0] ++ inI0 ++ [a1] ++ inI1 ++ [a2] ++ inI2 ++ [a3] ++ inI3).map some ∧
      B.faceLabs (fs 1) = ([b0] ++ inO0 ++ [b1] ++ inO1 ++ [b2] ++ inO2 ++ [b3] ++ inO3).map some ∧
      B.faceLabs (fs 2) = ([a0] ++ inI0 ++ [a1] ++ inR1 ++ [b1] ++ inO0.reverse ++ [b0] ++ inR0.reverse).map some ∧
      B.faceLabs (fs 3) = ([a1] ++ inI1 ++ [a2] ++ inR2 ++ [b2] ++ inO1.reverse ++ [b1] ++ inR1.reverse).map some ∧
      B.faceLabs (fs 4) = ([a2] ++ inI2 ++ [a3] ++ inR3 ++ [b3] ++ inO2.reverse ++ [b2] ++ inR2.reverse).map some ∧
      B.faceLabs (fs 5) = ([a3] ++ inI3 ++ [a0] ++ inR0 ++ [b0] ++ inO3.reverse ++ [b3] ++ inR3.reverse).map some := by
  intro B
  refine abstract_goal fun Goal hGoal => ?_
  let cornersL : List ℕ := [a0, a1, a2, a3, b0, b1, b2, b3]
  let restL : List ℕ := inI0 ++ inI1 ++ inI2 ++ inI3 ++ inO0 ++ inO1 ++ inO2 ++ inO3 ++ inR0 ++ inR1 ++ inR2 ++ inR3
  have hcr_eq : cornersL ++ restL = [a0, a1, a2, a3, b0, b1, b2, b3] ++
      inI0 ++ inI1 ++ inI2 ++ inI3 ++ inO0 ++ inO1 ++ inO2 ++ inO3 ++
      inR0 ++ inR1 ++ inR2 ++ inR3 :=
    append_assoc12 cornersL inI0 inI1 inI2 inI3 inO0 inO1 inO2 inO3 inR0 inR1 inR2 inR3
  have hnd' : (cornersL ++ restL).Nodup := hcr_eq.symm ▸ hnd
  obtain ⟨hc_nd, hrest_nd, hcr_disj⟩ := list_nodup_append_disj hnd'
  let corners : Fin 8 → ℕ := fun i => cornersL[i.1]'i.2
  have hcinj : Function.Injective corners := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hc_nd).mp hij)
  have hvEq : ∀ z : Fin 48, letterRing4BaseVCls.getD z.1 0 = (letterRing4VCls z).1 := by decide
  have hM0_eq : mkBaseNodeMapDet letterRing4BaseMap letterRing4BaseVCls cornersL =
      mkBaseNodeMap letterRing4BaseMap letterRing4VCls corners :=
    mkBaseNodeMapDet_eq' letterRing4BaseMap letterRing4VCls letterRing4BaseVCls hvEq cornersL rfl
  let M0 := mkBaseNodeMapDet letterRing4BaseMap letterRing4BaseVCls cornersL
  have hM0 : M0.IsValid := by
    change (mkBaseNodeMapDet letterRing4BaseMap letterRing4BaseVCls cornersL).IsValid
    rw [hM0_eq]
    exact mkBaseNodeMap_isValid letterRing4BaseMap_isClosed letterRing4VCls letterRing4BaseMap_vStep_quot.2 corners hcinj
  have hM0_node : ∀ v, M0.IsNode v ↔ v ∈ cornersL := fun v => by
    rw [show M0 = mkBaseNodeMap letterRing4BaseMap letterRing4VCls corners from hM0_eq]
    exact mkBaseNodeMap_isNode_iff letterRing4BaseMap letterRing4VCls letterRing4VCls_surj cornersL rfl v
  let edgeLabs : List (List ℕ) := [inI0, inI1, inI2, inI3, inO0, inO1, inO2, inO3, inR0, inR1, inR2, inR3]
  have h4len : 4 * edgeLabs.length ≤ M0.F := by show 4 * 12 ≤ 48; decide
  let edges : List (Fin M0.F × List ℕ) := mkEdgeSubList M0 edgeLabs h4len
  have hEL : edges.length = 12 := List.length_ofFn
  have hflat : edges.flatMap Prod.snd = restL :=
    (mkEdgeSubList_flatMap M0 edgeLabs h4len).trans (flatten12_eq ..)
  have hnd_e : (edges.flatMap Prod.snd).Nodup := hflat ▸ hrest_nd
  have hfr_e : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v := fun p hp v hv hn =>
    hcr_disj v ((hM0_node v).mp hn) (by rw [← hflat, List.mem_flatMap]; exact ⟨p, hp, hv⟩)
  have hidx_e : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1 := mkEdgeSubList_idx M0 edgeLabs h4len
  have hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1) := by
    intro i j hij
    have hi : edges[i].1 = (⟨4 * i.1, by have := i.2; change i.1 < 12 at this; omega⟩ : Fin 48) := Fin.ext (hidx_e i)
    have hj : edges[j].1 = (⟨4 * j.1, by have := j.2; change j.1 < 12 at this; omega⟩ : Fin 48) := Fin.ext (hidx_e j)
    rw [hi, hj]; exact letterRing4_edgeFlags ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  obtain ⟨hV, hχ, _, hN, _, hSF, _, _, _⟩ := subEdgesUpTo_props M0 hM0 edges hnd_e hfr_e hdisj_e
  obtain ⟨hS0_0, hS0_16, hS0_2, hS0_6, hS0_10, hS0_14,
    hfl0_0, hfl0_16, hfl0_2, hfl0_6, hfl0_10, hfl0_14⟩ := letterRing4BaseMap_faces
  have hFL := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e
  obtain ⟨hS_0, hL_0⟩ := hFL (⟨0, by decide⟩ : Fin 48) hS0_0
  obtain ⟨hS_16, hL_16⟩ := hFL (⟨16, by decide⟩ : Fin 48) hS0_16
  obtain ⟨hS_2, hL_2⟩ := hFL (⟨2, by decide⟩ : Fin 48) hS0_2
  obtain ⟨hS_6, hL_6⟩ := hFL (⟨6, by decide⟩ : Fin 48) hS0_6
  obtain ⟨hS_10, hL_10⟩ := hFL (⟨10, by decide⟩ : Fin 48) hS0_10
  obtain ⟨hS_14, hL_14⟩ := hFL (⟨14, by decide⟩ : Fin 48) hS0_14
  obtain ⟨ht0_div, ht2_div, ht0_v, ht2_v, ht02_v⟩ := letterRing4_flagArith
  have hB_eq : B = (subEdgesUpTo M0 edges).1 := rfl
  have fwd (u : Fin 48) (k : ℕ) (hk : k < 12) (hu : u.1 = 4 * k ∨ u.1 = 4 * k + 2)
      {c : ℕ} {l : List ℕ} (hlab : M0.lab u = some c)
      (he : edgeLabs[k]'(show k < edgeLabs.length from hk) = l) :
      expandFlag M0 edges u = some c :: l.map some :=
    expandFlag_fwd_of M0 edges hidx_e ht0_div ht2_div ht2_v u k (hEL ▸ hk) hu hlab
      ((mkEdgeSubList_snd M0 edgeLabs h4len k (hEL ▸ hk)).trans he)
  have bwd (u : Fin 48) (k : ℕ) (hk : k < 12) (hu : u.1 = 4 * k + 1 ∨ u.1 = 4 * k + 3)
      {c : ℕ} {l : List ℕ} (hlab : M0.lab u = some c)
      (he : edgeLabs[k]'(show k < edgeLabs.length from hk) = l) :
      expandFlag M0 edges u = some c :: l.reverse.map some :=
    expandFlag_bwd_of M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v u k (hEL ▸ hk) hu hlab
      ((mkEdgeSubList_snd M0 edgeLabs h4len k (hEL ▸ hk)).trans he)
  have hF0 := flatMap_face4 (expandFlag M0 edges) hL_0 hfl0_0
    (fwd ⟨0, by decide⟩ 0 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨4, by decide⟩ 1 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨8, by decide⟩ 2 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨12, by decide⟩ 3 (by decide) (Or.inl rfl) rfl rfl)
  have hF1 := flatMap_face4 (expandFlag M0 edges) hL_16 hfl0_16
    (fwd ⟨16, by decide⟩ 4 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨20, by decide⟩ 5 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨24, by decide⟩ 6 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨28, by decide⟩ 7 (by decide) (Or.inl rfl) rfl rfl)
  have hF2 := flatMap_face4 (expandFlag M0 edges) hL_2 hfl0_2
    (fwd ⟨2, by decide⟩ 0 (by decide) (Or.inr rfl) rfl rfl)
    (fwd ⟨38, by decide⟩ 9 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨19, by decide⟩ 4 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨33, by decide⟩ 8 (by decide) (Or.inl rfl) rfl rfl)
  have hF3 := flatMap_face4 (expandFlag M0 edges) hL_6 hfl0_6
    (fwd ⟨6, by decide⟩ 1 (by decide) (Or.inr rfl) rfl rfl)
    (fwd ⟨42, by decide⟩ 10 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨23, by decide⟩ 5 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨37, by decide⟩ 9 (by decide) (Or.inl rfl) rfl rfl)
  have hF4 := flatMap_face4 (expandFlag M0 edges) hL_10 hfl0_10
    (fwd ⟨10, by decide⟩ 2 (by decide) (Or.inr rfl) rfl rfl)
    (fwd ⟨46, by decide⟩ 11 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨27, by decide⟩ 6 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨41, by decide⟩ 10 (by decide) (Or.inl rfl) rfl rfl)
  have hF5 := flatMap_face4 (expandFlag M0 edges) hL_14 hfl0_14
    (fwd ⟨14, by decide⟩ 3 (by decide) (Or.inr rfl) rfl rfl)
    (fwd ⟨34, by decide⟩ 8 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨31, by decide⟩ 7 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨45, by decide⟩ 11 (by decide) (Or.inl rfl) rfl rfl)
  rw [hGoal]
  revert hB_eq
  clear_value B
  rintro rfl
  refine ⟨fun i => (subEdgesUpTo M0 edges).2 (letterRing4FRep i),
    fun i => (subEdgesDet_emb_val M0 edges (letterRing4FRep i)).trans (letterRing4FRep_val i),
    hV, hχ.trans letterRing4BaseMap_eulerChar,
    fun v => by rw [hN v, hM0_node, hflat, ← List.mem_append, hcr_eq],
    fun ⟨i, hi⟩ => match i, hi with
      | 0, _ => hS_0 | 1, _ => hS_16 | 2, _ => hS_2 | 3, _ => hS_6 | 4, _ => hS_10 | 5, _ => hS_14,
    fun i j hij => letterRing4_repCls i j ((letterRing4BaseMap_fStep_quot.2 _ _).mp ((hSF _ _).mp hij)),
    fun z => by
      obtain ⟨u, hu⟩ := subEdgesUpTo_face_cover M0 hM0 edges hnd_e hfr_e hdisj_e z
      obtain ⟨i, hi⟩ := letterRing4_cover u
      exact ⟨i, ((hSF _ _).mpr ((letterRing4BaseMap_fStep_quot.2 _ _).mpr hi)).trans hu⟩,
    hF0, hF1, hF2, hF3, hF4, hF5⟩

set_option maxRecDepth 20000 in
/-- **Deterministic 8-gon prism skeleton theorem:** `letterRing8SkelDet` satisfies every clause of
`letterRing8Skeleton` (`Nest/Lemma107LetterSkel.lean`), with face flags
`[0, 32, 2, 6, 10, 14, 18, 22, 26, 30]`. -/
theorem letterRing8SkelDet_spec (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (inI0 inI1 inI2 inI3 inI4 inI5 inI6 inI7
     inO0 inO1 inO2 inO3 inO4 inO5 inO6 inO7
     inR0 inR1 inR2 inR3 inR4 inR5 inR6 inR7 : List ℕ)
    (hnd : ([a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7] ++
      inI0 ++ inI1 ++ inI2 ++ inI3 ++ inI4 ++ inI5 ++ inI6 ++ inI7 ++
      inO0 ++ inO1 ++ inO2 ++ inO3 ++ inO4 ++ inO5 ++ inO6 ++ inO7 ++
      inR0 ++ inR1 ++ inR2 ++ inR3 ++ inR4 ++ inR5 ++ inR6 ++ inR7).Nodup) :
    let B := letterRing8SkelDet a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
      inI0 inI1 inI2 inI3 inI4 inI5 inI6 inI7
      inO0 inO1 inO2 inO3 inO4 inO5 inO6 inO7
      inR0 inR1 inR2 inR3 inR4 inR5 inR6 inR7
    ∃ fs : Fin 10 → Fin B.F,
      (∀ i : Fin 10, (fs i).1 = #[0, 32, 2, 6, 10, 14, 18, 22, 26, 30].getD i.1 0) ∧
      B.IsValid ∧ B.eulerChar = 2 ∧
      (∀ v, B.IsNode v ↔ v ∈ [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7] ++
        inI0 ++ inI1 ++ inI2 ++ inI3 ++ inI4 ++ inI5 ++ inI6 ++ inI7 ++
        inO0 ++ inO1 ++ inO2 ++ inO3 ++ inO4 ++ inO5 ++ inO6 ++ inO7 ++
        inR0 ++ inR1 ++ inR2 ++ inR3 ++ inR4 ++ inR5 ++ inR6 ++ inR7) ∧
      (∀ i, B.IsSimpleFace (fs i)) ∧
      (∀ i j, B.SameFace (fs i) (fs j) → i = j) ∧
      (∀ z : Fin B.F, ∃ i, B.SameFace (fs i) z) ∧
      B.faceLabs (fs 0) =
        ([a0] ++ inI0 ++ [a1] ++ inI1 ++ [a2] ++ inI2 ++ [a3] ++ inI3 ++
         [a4] ++ inI4 ++ [a5] ++ inI5 ++ [a6] ++ inI6 ++ [a7] ++ inI7).map some ∧
      B.faceLabs (fs 1) =
        ([b0] ++ inO0 ++ [b1] ++ inO1 ++ [b2] ++ inO2 ++ [b3] ++ inO3 ++
         [b4] ++ inO4 ++ [b5] ++ inO5 ++ [b6] ++ inO6 ++ [b7] ++ inO7).map some ∧
      B.faceLabs (fs 2) = ([a0] ++ inI0 ++ [a1] ++ inR1 ++ [b1] ++ inO0.reverse ++ [b0] ++ inR0.reverse).map some ∧
      B.faceLabs (fs 3) = ([a1] ++ inI1 ++ [a2] ++ inR2 ++ [b2] ++ inO1.reverse ++ [b1] ++ inR1.reverse).map some ∧
      B.faceLabs (fs 4) = ([a2] ++ inI2 ++ [a3] ++ inR3 ++ [b3] ++ inO2.reverse ++ [b2] ++ inR2.reverse).map some ∧
      B.faceLabs (fs 5) = ([a3] ++ inI3 ++ [a4] ++ inR4 ++ [b4] ++ inO3.reverse ++ [b3] ++ inR3.reverse).map some ∧
      B.faceLabs (fs 6) = ([a4] ++ inI4 ++ [a5] ++ inR5 ++ [b5] ++ inO4.reverse ++ [b4] ++ inR4.reverse).map some ∧
      B.faceLabs (fs 7) = ([a5] ++ inI5 ++ [a6] ++ inR6 ++ [b6] ++ inO5.reverse ++ [b5] ++ inR5.reverse).map some ∧
      B.faceLabs (fs 8) = ([a6] ++ inI6 ++ [a7] ++ inR7 ++ [b7] ++ inO6.reverse ++ [b6] ++ inR6.reverse).map some ∧
      B.faceLabs (fs 9) = ([a7] ++ inI7 ++ [a0] ++ inR0 ++ [b0] ++ inO7.reverse ++ [b7] ++ inR7.reverse).map some := by
  intro B
  refine abstract_goal fun Goal hGoal => ?_
  let cornersL : List ℕ := [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]
  let restL : List ℕ :=
    inI0 ++ inI1 ++ inI2 ++ inI3 ++ inI4 ++ inI5 ++ inI6 ++ inI7 ++
    inO0 ++ inO1 ++ inO2 ++ inO3 ++ inO4 ++ inO5 ++ inO6 ++ inO7 ++
    inR0 ++ inR1 ++ inR2 ++ inR3 ++ inR4 ++ inR5 ++ inR6 ++ inR7
  have hcr_eq : cornersL ++ restL =
      [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7] ++
      inI0 ++ inI1 ++ inI2 ++ inI3 ++ inI4 ++ inI5 ++ inI6 ++ inI7 ++
      inO0 ++ inO1 ++ inO2 ++ inO3 ++ inO4 ++ inO5 ++ inO6 ++ inO7 ++
      inR0 ++ inR1 ++ inR2 ++ inR3 ++ inR4 ++ inR5 ++ inR6 ++ inR7 :=
    append_assoc24 cornersL inI0 inI1 inI2 inI3 inI4 inI5 inI6 inI7
      inO0 inO1 inO2 inO3 inO4 inO5 inO6 inO7 inR0 inR1 inR2 inR3 inR4 inR5 inR6 inR7
  have hnd' : (cornersL ++ restL).Nodup := hcr_eq.symm ▸ hnd
  obtain ⟨hc_nd, hrest_nd, hcr_disj⟩ := list_nodup_append_disj hnd'
  let corners : Fin 16 → ℕ := fun i => cornersL[i.1]'i.2
  have hcinj : Function.Injective corners := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hc_nd).mp hij)
  have hvEq : ∀ z : Fin 96, letterRing8BaseVCls.getD z.1 0 = (letterRing8VCls z).1 := by decide
  have hM0_eq : mkBaseNodeMapDet letterRing8BaseMap letterRing8BaseVCls cornersL =
      mkBaseNodeMap letterRing8BaseMap letterRing8VCls corners :=
    mkBaseNodeMapDet_eq' letterRing8BaseMap letterRing8VCls letterRing8BaseVCls hvEq cornersL rfl
  let M0 := mkBaseNodeMapDet letterRing8BaseMap letterRing8BaseVCls cornersL
  have hM0 : M0.IsValid := by
    change (mkBaseNodeMapDet letterRing8BaseMap letterRing8BaseVCls cornersL).IsValid
    rw [hM0_eq]
    exact mkBaseNodeMap_isValid letterRing8BaseMap_isClosed letterRing8VCls letterRing8BaseMap_vStep_quot.2 corners hcinj
  have hM0_node : ∀ v, M0.IsNode v ↔ v ∈ cornersL := fun v => by
    rw [show M0 = mkBaseNodeMap letterRing8BaseMap letterRing8VCls corners from hM0_eq]
    exact mkBaseNodeMap_isNode_iff letterRing8BaseMap letterRing8VCls letterRing8VCls_surj cornersL rfl v
  let edgeLabs : List (List ℕ) :=
    [inI0, inI1, inI2, inI3, inI4, inI5, inI6, inI7,
     inO0, inO1, inO2, inO3, inO4, inO5, inO6, inO7,
     inR0, inR1, inR2, inR3, inR4, inR5, inR6, inR7]
  have h4len : 4 * edgeLabs.length ≤ M0.F := by show 4 * 24 ≤ 96; decide
  let edges : List (Fin M0.F × List ℕ) := mkEdgeSubList M0 edgeLabs h4len
  have hEL : edges.length = 24 := List.length_ofFn
  have hflat : edges.flatMap Prod.snd = restL :=
    (mkEdgeSubList_flatMap M0 edgeLabs h4len).trans (flatten24_eq ..)
  have hnd_e : (edges.flatMap Prod.snd).Nodup := hflat ▸ hrest_nd
  have hfr_e : ∀ p ∈ edges, ∀ v ∈ p.2, ¬ M0.IsNode v := fun p hp v hv hn =>
    hcr_disj v ((hM0_node v).mp hn) (by rw [← hflat, List.mem_flatMap]; exact ⟨p, hp, hv⟩)
  have hidx_e : ∀ i : Fin edges.length, edges[i].1.1 = 4 * i.1 := mkEdgeSubList_idx M0 edgeLabs h4len
  have hdisj_e : ∀ i j : Fin edges.length, i ≠ j →
      edges[i].1 ≠ edges[j].1 ∧ edges[i].1 ≠ M0.t0 edges[j].1 ∧
      edges[i].1 ≠ M0.t2 edges[j].1 ∧ edges[i].1 ≠ M0.t0 (M0.t2 edges[j].1) := by
    intro i j hij
    have hi : edges[i].1 = (⟨4 * i.1, by have := i.2; change i.1 < 24 at this; omega⟩ : Fin 96) := Fin.ext (hidx_e i)
    have hj : edges[j].1 = (⟨4 * j.1, by have := j.2; change j.1 < 24 at this; omega⟩ : Fin 96) := Fin.ext (hidx_e j)
    rw [hi, hj]; exact letterRing8_edgeFlags ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
  obtain ⟨hV, hχ, _, hN, _, hSF, _, _, _⟩ := subEdgesUpTo_props M0 hM0 edges hnd_e hfr_e hdisj_e
  obtain ⟨hS0_0, hS0_32, hS0_2, hS0_6, hS0_10, hS0_14, hS0_18, hS0_22, hS0_26, hS0_30,
    hfl0_0, hfl0_32, hfl0_2, hfl0_6, hfl0_10, hfl0_14, hfl0_18, hfl0_22, hfl0_26, hfl0_30⟩ := letterRing8BaseMap_faces
  have hFL := subEdgesUpTo_faceLabs M0 hM0 edges hnd_e hfr_e hdisj_e
  obtain ⟨hS_0, hL_0⟩ := hFL (⟨0, by decide⟩ : Fin 96) hS0_0
  obtain ⟨hS_32, hL_32⟩ := hFL (⟨32, by decide⟩ : Fin 96) hS0_32
  obtain ⟨hS_2, hL_2⟩ := hFL (⟨2, by decide⟩ : Fin 96) hS0_2
  obtain ⟨hS_6, hL_6⟩ := hFL (⟨6, by decide⟩ : Fin 96) hS0_6
  obtain ⟨hS_10, hL_10⟩ := hFL (⟨10, by decide⟩ : Fin 96) hS0_10
  obtain ⟨hS_14, hL_14⟩ := hFL (⟨14, by decide⟩ : Fin 96) hS0_14
  obtain ⟨hS_18, hL_18⟩ := hFL (⟨18, by decide⟩ : Fin 96) hS0_18
  obtain ⟨hS_22, hL_22⟩ := hFL (⟨22, by decide⟩ : Fin 96) hS0_22
  obtain ⟨hS_26, hL_26⟩ := hFL (⟨26, by decide⟩ : Fin 96) hS0_26
  obtain ⟨hS_30, hL_30⟩ := hFL (⟨30, by decide⟩ : Fin 96) hS0_30
  obtain ⟨ht0_div, ht2_div, ht0_v, ht2_v, ht02_v⟩ := letterRing8_flagArith
  have hB_eq : B = (subEdgesUpTo M0 edges).1 := rfl
  have fwd (u : Fin 96) (k : ℕ) (hk : k < 24) (hu : u.1 = 4 * k ∨ u.1 = 4 * k + 2)
      {c : ℕ} {l : List ℕ} (hlab : M0.lab u = some c)
      (he : edgeLabs[k]'(show k < edgeLabs.length from hk) = l) :
      expandFlag M0 edges u = some c :: l.map some :=
    expandFlag_fwd_of M0 edges hidx_e ht0_div ht2_div ht2_v u k (hEL ▸ hk) hu hlab
      ((mkEdgeSubList_snd M0 edgeLabs h4len k (hEL ▸ hk)).trans he)
  have bwd (u : Fin 96) (k : ℕ) (hk : k < 24) (hu : u.1 = 4 * k + 1 ∨ u.1 = 4 * k + 3)
      {c : ℕ} {l : List ℕ} (hlab : M0.lab u = some c)
      (he : edgeLabs[k]'(show k < edgeLabs.length from hk) = l) :
      expandFlag M0 edges u = some c :: l.reverse.map some :=
    expandFlag_bwd_of M0 edges hidx_e ht0_div ht2_div ht0_v ht2_v ht02_v u k (hEL ▸ hk) hu hlab
      ((mkEdgeSubList_snd M0 edgeLabs h4len k (hEL ▸ hk)).trans he)
  have hF0 := flatMap_face8 (expandFlag M0 edges) hL_0 hfl0_0
    (fwd ⟨0, by decide⟩ 0 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨4, by decide⟩ 1 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨8, by decide⟩ 2 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨12, by decide⟩ 3 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨16, by decide⟩ 4 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨20, by decide⟩ 5 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨24, by decide⟩ 6 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨28, by decide⟩ 7 (by decide) (Or.inl rfl) rfl rfl)
  have hF1 := flatMap_face8 (expandFlag M0 edges) hL_32 hfl0_32
    (fwd ⟨32, by decide⟩ 8 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨36, by decide⟩ 9 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨40, by decide⟩ 10 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨44, by decide⟩ 11 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨48, by decide⟩ 12 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨52, by decide⟩ 13 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨56, by decide⟩ 14 (by decide) (Or.inl rfl) rfl rfl)
    (fwd ⟨60, by decide⟩ 15 (by decide) (Or.inl rfl) rfl rfl)
  have hF2 := flatMap_face4 (expandFlag M0 edges) hL_2 hfl0_2
    (fwd ⟨2, by decide⟩ 0 (by decide) (Or.inr rfl) rfl rfl)
    (fwd ⟨70, by decide⟩ 17 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨35, by decide⟩ 8 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨65, by decide⟩ 16 (by decide) (Or.inl rfl) rfl rfl)
  have hF3 := flatMap_face4 (expandFlag M0 edges) hL_6 hfl0_6
    (fwd ⟨6, by decide⟩ 1 (by decide) (Or.inr rfl) rfl rfl)
    (fwd ⟨74, by decide⟩ 18 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨39, by decide⟩ 9 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨69, by decide⟩ 17 (by decide) (Or.inl rfl) rfl rfl)
  have hF4 := flatMap_face4 (expandFlag M0 edges) hL_10 hfl0_10
    (fwd ⟨10, by decide⟩ 2 (by decide) (Or.inr rfl) rfl rfl)
    (fwd ⟨78, by decide⟩ 19 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨43, by decide⟩ 10 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨73, by decide⟩ 18 (by decide) (Or.inl rfl) rfl rfl)
  have hF5 := flatMap_face4 (expandFlag M0 edges) hL_14 hfl0_14
    (fwd ⟨14, by decide⟩ 3 (by decide) (Or.inr rfl) rfl rfl)
    (fwd ⟨82, by decide⟩ 20 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨47, by decide⟩ 11 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨77, by decide⟩ 19 (by decide) (Or.inl rfl) rfl rfl)
  have hF6 := flatMap_face4 (expandFlag M0 edges) hL_18 hfl0_18
    (fwd ⟨18, by decide⟩ 4 (by decide) (Or.inr rfl) rfl rfl)
    (fwd ⟨86, by decide⟩ 21 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨51, by decide⟩ 12 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨81, by decide⟩ 20 (by decide) (Or.inl rfl) rfl rfl)
  have hF7 := flatMap_face4 (expandFlag M0 edges) hL_22 hfl0_22
    (fwd ⟨22, by decide⟩ 5 (by decide) (Or.inr rfl) rfl rfl)
    (fwd ⟨90, by decide⟩ 22 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨55, by decide⟩ 13 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨85, by decide⟩ 21 (by decide) (Or.inl rfl) rfl rfl)
  have hF8 := flatMap_face4 (expandFlag M0 edges) hL_26 hfl0_26
    (fwd ⟨26, by decide⟩ 6 (by decide) (Or.inr rfl) rfl rfl)
    (fwd ⟨94, by decide⟩ 23 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨59, by decide⟩ 14 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨89, by decide⟩ 22 (by decide) (Or.inl rfl) rfl rfl)
  have hF9 := flatMap_face4 (expandFlag M0 edges) hL_30 hfl0_30
    (fwd ⟨30, by decide⟩ 7 (by decide) (Or.inr rfl) rfl rfl)
    (fwd ⟨66, by decide⟩ 16 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨63, by decide⟩ 15 (by decide) (Or.inr rfl) rfl rfl)
    (bwd ⟨93, by decide⟩ 23 (by decide) (Or.inl rfl) rfl rfl)
  rw [hGoal]
  revert hB_eq
  clear_value B
  rintro rfl
  refine ⟨fun i => (subEdgesUpTo M0 edges).2 (letterRing8FRep i),
    fun i => (subEdgesDet_emb_val M0 edges (letterRing8FRep i)).trans (letterRing8FRep_val i),
    hV, hχ.trans letterRing8BaseMap_eulerChar,
    fun v => by rw [hN v, hM0_node, hflat, ← List.mem_append, hcr_eq],
    fun ⟨i, hi⟩ => match i, hi with
      | 0, _ => hS_0 | 1, _ => hS_32 | 2, _ => hS_2 | 3, _ => hS_6 | 4, _ => hS_10
      | 5, _ => hS_14 | 6, _ => hS_18 | 7, _ => hS_22 | 8, _ => hS_26 | 9, _ => hS_30,
    fun i j hij => letterRing8_repCls i j ((letterRing8BaseMap_fStep_quot.2 _ _).mp ((hSF _ _).mp hij)),
    fun z => by
      obtain ⟨u, hu⟩ := subEdgesUpTo_face_cover M0 hM0 edges hnd_e hfr_e hdisj_e z
      obtain ⟨i, hi⟩ := letterRing8_cover u
      exact ⟨i, ((hSF _ _).mpr ((letterRing8BaseMap_fStep_quot.2 _ _).mpr hi)).trans hu⟩,
    hF0, hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9⟩

end

end PrismSpecs

/-! ## 2. Concrete Single-Face and Multi-Face Pasting via `NodeMap.pasteN` -/

section PasteN

private lemma renumber_faceStep {M : NodeMap} {n : ℕ} (e : Fin M.F ≃ Fin n) (z : Fin M.F) :
    (M.renumber e).faceStep (show Fin (M.renumber e).F from e z) = e (M.faceStep z) := by
  change e (M.t1 (e.symm (e (M.t0 (e.symm (e z)))))) = e (M.t1 (M.t0 z))
  simp

private lemma renumber_faceStep_iterate {M : NodeMap} {n : ℕ} (e : Fin M.F ≃ Fin n)
    (z : Fin M.F) (k : ℕ) :
    (M.renumber e).faceStep^[k] (show Fin (M.renumber e).F from e z) = e (M.faceStep^[k] z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact renumber_faceStep e (M.faceStep^[k] z)

private lemma renumber_faceLength {M : NodeMap} (hM : M.IsClosed) {n : ℕ} (e : Fin M.F ≃ Fin n)
    (z : Fin M.F) : (M.renumber e).faceLength (show Fin (M.renumber e).F from e z) = M.faceLength z := by
  have h1 : (M.renumber e).faceLength (show Fin (M.renumber e).F from e z) ≤ M.faceLength z :=
    (show Function.IsPeriodicPt (M.renumber e).faceStep (M.faceLength z) (show Fin (M.renumber e).F from e z) by
      change (M.renumber e).faceStep^[M.faceLength z] (show Fin (M.renumber e).F from e z) = e z
      rw [renumber_faceStep_iterate, M.toMap.faceStep_iterate_faceLength]).minimalPeriod_le
      (hM.faceLength_pos z)
  have h2 : M.faceLength z ≤ (M.renumber e).faceLength (show Fin (M.renumber e).F from e z) :=
    (show Function.IsPeriodicPt M.faceStep ((M.renumber e).faceLength (show Fin (M.renumber e).F from e z)) z by
      have hp := (M.renumber e).toMap.faceStep_iterate_faceLength (show Fin (M.renumber e).F from e z)
      rw [renumber_faceStep_iterate] at hp
      exact e.injective hp).minimalPeriod_le
      (((Map.Iso.isClosed_iff (M.toMap.renumberIso e)).mp hM).faceLength_pos (show Fin (M.renumber e).F from e z))
  exact le_antisymm h1 h2

private lemma renumber_faceLabs {M : NodeMap} (hM : M.IsClosed) {n : ℕ} (e : Fin M.F ≃ Fin n)
    (z : Fin M.F) : (M.renumber e).faceLabs (show Fin (M.renumber e).F from e z) = M.faceLabs z := by
  apply List.ext_getElem
  · simp [NodeMap.faceLabs, Map.faceFlags, renumber_faceLength hM e z]
  · intro i h1 h2
    simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn]
    rw [renumber_faceStep_iterate e z i]
    exact NodeMap.renumber_lab e (M.faceStep^[i] z)

private lemma renumber_isSimpleFace {M : NodeMap} (hM : M.IsClosed) {n : ℕ} (e : Fin M.F ≃ Fin n)
    {z : Fin M.F} (hs : M.IsSimpleFace z) :
    (M.renumber e).IsSimpleFace (show Fin (M.renumber e).F from e z) := by
  let iso := M.toMap.renumberIso e
  refine ⟨fun w hw => ?_, fun a b hsv => ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective w
    have hsf : M.SameFace z u := (Map.Iso.sameFace_iff iso).mpr hw
    have ht2 : (M.renumber e).t2 (show Fin (M.renumber e).F from e u) = e (M.t2 u) := (iso.map_t2 u).symm
    rw [ht2]
    exact fun h => hs.1 u hsf ((Map.Iso.sameFace_iff iso).mpr h)
  · have hlen := renumber_faceLength hM e z
    let a' : Fin (M.faceLength z) := ⟨a.1, hlen ▸ a.2⟩
    let b' : Fin (M.faceLength z) := ⟨b.1, hlen ▸ b.2⟩
    rw [renumber_faceStep_iterate, renumber_faceStep_iterate] at hsv
    have hsv' : M.SameVertex (M.faceStep^[a'.1] z) (M.faceStep^[b'.1] z) :=
      (Map.Iso.sameVertex_iff iso).mpr hsv
    have hab : a' = b' := hs.2 a' b' hsv'
    exact Fin.ext (by simpa [a', b'] using congrArg Fin.val hab)

private lemma renumber_isNode_iff {M : NodeMap} {n : ℕ} (e : Fin M.F ≃ Fin n) (v : ℕ) :
    (M.renumber e).IsNode v ↔ M.IsNode v := by
  constructor
  · rintro ⟨w, hw⟩; obtain ⟨u, rfl⟩ := e.surjective w
    exact ⟨u, (NodeMap.renumber_lab e u).symm.trans hw⟩
  · rintro ⟨u, hu⟩
    exact ⟨e u, (NodeMap.renumber_lab e u).trans hu⟩

private lemma renumber_all_props {Q : NodeMap} (hQ : Q.IsValid) {n : ℕ} (e : Fin Q.F ≃ Fin n) :
    (Q.renumber e).IsValid ∧
    (Q.renumber e).eulerChar = Q.eulerChar ∧
    ((Q.renumber e).IsOrientable ↔ Q.IsOrientable) ∧
    (∀ v, (Q.renumber e).IsNode v ↔ Q.IsNode v) ∧
    (∀ f : Fin Q.F, (Q.renumber e).faceLabs (show Fin (Q.renumber e).F from e f) = Q.faceLabs f ∧
      (Q.IsSimpleFace f → (Q.renumber e).IsSimpleFace (show Fin (Q.renumber e).F from e f))) ∧
    (∀ a b : Fin Q.F, (Q.renumber e).SameFace (show Fin (Q.renumber e).F from e a)
      (show Fin (Q.renumber e).F from e b) ↔ Q.SameFace a b) ∧
    (∀ a b : Fin Q.F, (Q.renumber e).SameVertex (show Fin (Q.renumber e).F from e a)
      (show Fin (Q.renumber e).F from e b) ↔ Q.SameVertex a b) := by
  let iso := Q.toMap.renumberIso e
  exact ⟨NodeMap.renumber_isValid e hQ,
    NodeMap.renumber_eulerChar e,
    NodeMap.renumber_isOrientable_iff e,
    renumber_isNode_iff e,
    fun f => ⟨renumber_faceLabs hQ.1 e f, renumber_isSimpleFace hQ.1 e⟩,
    fun a b => (Map.Iso.sameFace_iff iso).symm,
    fun a b => (Map.Iso.sameVertex_iff iso).symm⟩

public section

/-- **Concrete single-face paste theorem (`NodeMap.pasteN`):** lifts
`NodeMap.pasteSimpleFace_by_faceLabs` (`BandSurface.lean`) through `NodeMap.pasteRenum`,
preserving exact flag numbering `pasteInLN` / `pasteInRN` and matching `NodeMap.pasteWords`. -/
theorem pasteN_by_faceLabs {M₁ M₂ : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsValid) (h2 : M₂.IsValid)
    (hS₁ : M₁.IsSimpleFace x₁) (hS₂ : M₂.IsSimpleFace x₂)
    (hlabs : M₁.faceLabs x₁ = M₂.faceLabs x₂)
    (hdisj_nodes : ∀ v, M₁.IsNode v → M₂.IsNode v → some v ∈ M₁.faceLabs x₁) :
    let hL : M₁.faceLength x₁ = M₂.faceLength x₂ := by
      have := congrArg List.length hlabs; simpa [NodeMap.faceLabs, Map.faceFlags] using this
    let P := M₁.pasteN M₂ x₁ x₂ h1.1 h2.1 hL hS₂
    let e := NodeMap.pasteRenum M₁ M₂ x₁ x₂
    let embL : (z : Fin M₁.F) → ¬ M₁.SameFace x₁ z → Fin P.F :=
      fun z hz => e (Map.pasteInL M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ z hz)
    let embR : (z : Fin M₂.F) → ¬ M₂.SameFace x₂ z → Fin P.F :=
      fun z hz => e (Map.pasteInR M₁.toMap M₂.toMap x₁ x₂ h1.1 h2.1 hL hS₂ z hz)
    P.encode = M₁.pasteWords M₂ x₁ x₂ ∧
    (∀ z hz, (embL z hz).1 = M₁.pasteInLN x₁ z.1) ∧
    (∀ z hz, (embR z hz).1 = M₁.pasteInRN M₂ x₁ x₂ z.1) ∧
    P.IsValid ∧
    P.eulerChar = M₁.eulerChar + M₂.eulerChar - 2 ∧
    (P.IsOrientable ↔ M₁.IsOrientable ∧ M₂.IsOrientable) ∧
    (∀ v, P.IsNode v ↔ M₁.IsNode v ∨ M₂.IsNode v) ∧
    (∀ f (hf : ¬ M₁.SameFace x₁ f), P.faceLabs (embL f hf) = M₁.faceLabs f ∧
      (M₁.IsSimpleFace f → P.IsSimpleFace (embL f hf))) ∧
    (∀ f (hf : ¬ M₂.SameFace x₂ f), P.faceLabs (embR f hf) = M₂.faceLabs f ∧
      (M₂.IsSimpleFace f → P.IsSimpleFace (embR f hf))) ∧
    (∀ a ha b hb, P.SameFace (embL a ha) (embL b hb) ↔ M₁.SameFace a b) ∧
    (∀ a ha b hb, P.SameFace (embR a ha) (embR b hb) ↔ M₂.SameFace a b) ∧
    (∀ a ha b hb, ¬ P.SameFace (embL a ha) (embR b hb)) ∧
    (∀ a ha b hb, P.SameVertex (embL a ha) (embL b hb) ↔ M₁.SameVertex a b) ∧
    (∀ a ha b hb, P.SameVertex (embR a ha) (embR b hb) ↔ M₂.SameVertex a b) := by
  intro hL P e embL embR
  obtain ⟨hPval, hPχ, hPori, hPnode, hPflL, hPflR, hPSFL, hPSFR, hPSFLR, hPSVL, hPSVR⟩ :=
    NodeMap.pasteSimpleFace_by_faceLabs h1 h2 hS₁ hS₂ hlabs hdisj_nodes
  obtain ⟨hRval, hRχ, hRori, hRnode, hRfl, hRSF, hRSV⟩ := renumber_all_props hPval e
  refine ⟨NodeMap.pasteN_encode h1.1 h2.1 hL hS₂ hS₁,
    fun z hz => NodeMap.pasteRenum_inL h1.1 h2.1 hL hS₂ z hz,
    fun z hz => NodeMap.pasteRenum_inR h1.1 h2.1 hL hS₂ z hz,
    hRval, hRχ.trans hPχ, hRori.trans hPori, fun v => (hRnode v).trans (hPnode v),
    fun f hf => ⟨(hRfl _).1.trans (hPflL f hf).1, fun hs => (hRfl _).2 ((hPflL f hf).2 hs)⟩,
    fun f hf => ⟨(hRfl _).1.trans (hPflR f hf).1, fun hs => (hRfl _).2 ((hPflR f hf).2 hs)⟩,
    fun a ha b hb => (hRSF _ _).trans (hPSFL a ha b hb),
    fun a ha b hb => (hRSF _ _).trans (hPSFR a ha b hb),
    fun a ha b hb h => hPSFLR a ha b hb ((hRSF _ _).mp h),
    fun a ha b hb => (hRSV _ _).trans (hPSVL a ha b hb),
    fun a ha b hb => (hRSV _ _).trans (hPSVR a ha b hb)⟩

end

public section

end

end PasteN

end MinorDecomp

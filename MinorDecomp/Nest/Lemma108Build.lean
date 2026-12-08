module

public import MinorDecomp.Nest.Lemma108Child
public import MinorDecomp.Nest.Lemma108Statement
import MinorDecomp.Wram.FastArithHook

/-!
# The output of Lemma 10.8 from the children of Lemma 10.7

The last step of the proof of Lemma 10.8 (`lem:disk-split`) returns the two
children of Lemma 10.7 for the assignment at level `2x`. This file turns them into the output
`Lemma108Out` of `Lemma108Statement`, given the witness of each side.

* `famF`: the planar family of the band. Its gaps are the gaps of the band picture.
* `kmap`: child radial path `idx` is the child radial path of red leg `idx` for `idx < x/2`, and of
  blue leg `idx - x/2` after that.
* The legs of the child radial paths are the legs of Lemma 10.7, and the joint extension of child
  subgraphs is that of Lemma 10.7, read on the parent radial paths (`rotBack`) and restricted to
  `O_{t-1}`.
-/

namespace MinorDecomp

@[expose] public section

namespace SplitInput

variable {p B x M : ℕ} {I : SplitInput p B x M} {D : ℕ → ℕ}

namespace Drawn

variable {dr : I.Drawn D}

/-! ## The planar family -/

variable (dr) in
/-- The planar family of the band: the paths of the group. -/
noncomputable def famF : Finset (Fin I.u) := by
  classical
  exact Finset.univ.image dr.pc.sel

theorem mem_famF {f : Fin I.u} : f ∈ dr.famF ↔ ∃ i, dr.pc.sel i = f := by
  classical
  unfold famF
  simp

theorem famF_planar : IsPlanarFamily I.π dr.famF := by
  refine ⟨⟨dr.pc.sel ⟨0, dr.pc.hr⟩, mem_famF.mpr ⟨_, rfl⟩⟩, ?_⟩
  intro f hf f' hf' hff'
  obtain ⟨i, rfl⟩ := mem_famF.mp hf
  obtain ⟨i', rfl⟩ := mem_famF.mp hf'
  exact dr.pc.sel_anti (dr.pc.sel_mono.lt_iff_lt.mp hff')

/-! ## The child radial paths among the gap radial paths -/

theorem half_sub_lt {x : ℕ} (hx : 2 ∣ x) (idx : Fin x) (h : ¬ idx.1 < x / 2) :
    idx.1 - x / 2 < x / 2 := by
  have := idx.2
  wr_omega

variable (dr) in
/-- The gap index of child radial path `idx`: red leg `idx` for `idx < x/2`, then blue leg
`idx - x/2`. -/
noncomputable def kmap (o : Fin BandKind.planar.openings) (idx : Fin x) : Fin (dr.pc.nG o) :=
  if h : idx.1 < x / 2 then dr.cRed o ⟨idx.1, h⟩
  else dr.cBlue o ⟨idx.1 - x / 2, half_sub_lt I.hx_even idx h⟩

theorem kmap_of_lt (o : Fin BandKind.planar.openings) (idx : Fin x) (h : idx.1 < x / 2) :
    dr.kmap o idx = dr.cRed o ⟨idx.1, h⟩ := by
  unfold kmap; simp only [h, ↓reduceDIte]

theorem kmap_of_ge (o : Fin BandKind.planar.openings) (idx : Fin x) (h : ¬ idx.1 < x / 2) :
    dr.kmap o idx = dr.cBlue o ⟨idx.1 - x / 2, half_sub_lt I.hx_even idx h⟩ := by
  unfold kmap; simp only [h, ↓reduceDIte]

theorem kmap_injective (o : Fin BandKind.planar.openings) : Function.Injective (dr.kmap o) := by
  intro a b hab
  by_cases ha : a.1 < x / 2 <;> by_cases hb : b.1 < x / 2
  · rw [kmap_of_lt o a ha, kmap_of_lt o b hb] at hab
    exact Fin.ext (Fin.mk.inj_iff.mp ((cRed_strictMono o).injective hab))
  · rw [kmap_of_lt o a ha, kmap_of_ge o b hb] at hab
    exact absurd hab (cRed_ne_cBlue o _ _)
  · rw [kmap_of_ge o a ha, kmap_of_lt o b hb] at hab
    exact absurd hab.symm (cRed_ne_cBlue o _ _)
  · rw [kmap_of_ge o a ha, kmap_of_ge o b hb] at hab
    have := Fin.mk.inj_iff.mp ((cBlue_strictMono o).injective hab)
    exact Fin.ext (by wr_omega)

theorem childCyl_allRadials {Z₂ : Finset ℕ} {side : ℕ → Option (Fin BandKind.planar.openings)}
    (bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side)
    (o : Fin BandKind.planar.openings) (idx : Fin x) :
    (dr.childCyl bc o).allRadials idx = bc.P' o (dr.kmap o idx) := by
  unfold BankedCylinder.allRadials
  by_cases h : idx.1 < x / 2
  · simp only [h, ↓reduceDIte, kmap_of_lt o idx h]
    rfl
  · simp only [h, ↓reduceDIte, kmap_of_ge o idx h]
    rfl

/-- The parent radial path of child radial path `idx`, read back from the rotated radial paths. -/
theorem rotBack_kmap (o : Fin BandKind.planar.openings) (idx : Fin x) :
    I.rotBack dr.pc.shift (dr.pc.gap o (dr.kmap o idx)) =
      bankMap I.cyl.ht_even I.hx_even (rMap (I := I) o) (bMap (I := I) o) idx := by
  unfold bankMap
  by_cases h : idx.1 < x / 2
  · rw [kmap_of_lt o idx h]
    simp only [h, ↓reduceDIte]
    unfold cRed
    rw [redK_spec, I.rotBack_rotIdx dr.pc.shift_le]
    rfl
  · rw [kmap_of_ge o idx h]
    simp only [h, ↓reduceDIte]
    unfold cBlue
    rw [blueK_spec, I.rotBack_rotIdx dr.pc.shift_le]
    rfl

theorem gray_kmap (o : Fin BandKind.planar.openings) (idx : Fin x) :
    I.rotRay dr.pc.shift (dr.pc.gap o (dr.kmap o idx)) =
      I.cyl.allRadials
        (bankMap I.cyl.ht_even I.hx_even (rMap (I := I) o) (bMap (I := I) o) idx) := by
  rw [rotRay, rotBack_kmap]

/-! ## The boundaries of the children in the gaps -/

/-- The opening of side `c`. -/
def toOp (c : Fin 2) : Fin BandKind.planar.openings := ⟨c.1, c.2⟩

theorem toOp_cases (c : Fin 2) : (c = 0 ∧ toOp c = opL) ∨ (c = 1 ∧ toOp c = opR) := by
  rcases c with ⟨_ | _ | _, h⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · wr_omega

theorem red_gap (c : Fin 2) (i : Fin (x / 2)) :
    RedInGap x dr.famF c (rMap (I := I) (toOp c) i).1 := by
  have hu := I.u_ge; have hh := I.half_eq; have hi := i.2; have := I.u_def
  unfold RedInGap rMap redLeg
  rcases toOp_cases c with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
  · intro f _
    have := f.2
    simp only [show (opL : Fin BandKind.planar.openings).1 = 0 from rfl, ↓reduceIte]
    wr_omega
  · intro f _
    simp only [show (opR : Fin BandKind.planar.openings).1 = 1 from rfl, one_ne_zero,
      ↓reduceIte]
    wr_omega

theorem blue_gap (c : Fin 2) (j : Fin (x / 2)) :
    BlueInGap x I.π dr.famF c (bMap (I := I) (toOp c) j).1 := by
  have hu := I.u_ge; have hh := I.half_eq; have hj := j.2; have := I.u_def
  unfold BlueInGap bMap blueLeg
  rcases toOp_cases c with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
  · intro f _
    simp only [show (opL : Fin BandKind.planar.openings).1 = 0 from rfl, ↓reduceIte]
    wr_omega
  · intro f _
    have := (I.π f).2
    simp only [show (opR : Fin BandKind.planar.openings).1 = 1 from rfl, one_ne_zero,
      ↓reduceIte]
    wr_omega

theorem rMap_strictMono (o : Fin BandKind.planar.openings) : StrictMono (rMap (I := I) o) := by
  intro i i' h
  have h' : i.1 < i'.1 := h
  show (rMap (I := I) o i).1 < (rMap (I := I) o i').1
  have := I.half_eq; have := I.u_ge
  unfold rMap redLeg
  split_ifs <;> simp only <;> wr_omega

theorem bMap_strictMono (o : Fin BandKind.planar.openings) : StrictMono (bMap (I := I) o) := by
  intro j j' h
  have h' : j.1 < j'.1 := h
  show (bMap (I := I) o j).1 < (bMap (I := I) o j').1
  have := I.half_eq; have := I.u_ge
  unfold bMap blueLeg
  split_ifs <;> simp only <;> wr_omega

/-! ## Lists over the two openings -/

theorem ofFn_openings {α : Type*} (f : Fin BandKind.planar.openings → α) :
    List.ofFn f = [f opL, f opR] := by
  apply List.ext_getElem (by simp only [List.length_ofFn, List.length_cons, List.length_nil]; rfl)
  intro i h1 h2
  simp only [List.getElem_ofFn]
  match i, h2 with
  | 0, _ => rfl
  | 1, _ => rfl

theorem legAt_of_fin {n : ℕ} (legs : Fin n → Path) (k : Fin n) : legAt legs k.1 = legs k := by
  simp [legAt]

theorem ofFn_two {α : Type*} (f : Fin 2 → α) : List.ofFn f = [f 0, f 1] := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- Two maps that agree on the pairs give the same paths. -/
theorem zipWith_map_congr {α β γ : Type*} {f : α → β → γ} {g : α → β → γ} {κ : β → β}
    (l : List α) (m : List β) (h : ∀ q ∈ m, ∀ a, f a (κ q) = g a q) :
    List.zipWith f l (m.map κ) = List.zipWith g l m := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    cases m with
    | nil => simp
    | cons q m =>
      simp only [List.map_cons, List.zipWith_cons_cons]
      rw [h q (by simp) a, ih m (fun q' hq' a' => h q' (by simp [hq']) a')]

/-- The empty subgraph. -/
def emptySub : Subgraph := ⟨∅, ∅⟩

/-- The parts of a radial path linkage that do not mention the outer graph move along an injective
choice of radial paths. -/
theorem transfer_linkage {S' : Society} {n N : ℕ} (Q : Fin N → Path) (κ : Fin n → Fin N)
    (hκ : Function.Injective κ) (hsites : ∀ k, (Q k).first ∈ S'.sites) {pairs : List (ℕ × ℕ)}
    {Fp : List Path} (h1 : IsPartialMatching n pairs)
    (h2 : RealizesMatching S'.graph (List.ofFn fun i => (Q (κ i)).first) pairs Fp)
    (h3 : ∀ j < pairs.length, ∀ v ∈ (Fp.getD j ⟨[], []⟩).inner, v ∉ S'.sites) :
    IsPartialMatching N (pairs.map fun q => (gapIndex κ q.1, gapIndex κ q.2)) ∧
    RealizesMatching S'.graph (List.ofFn fun k => (Q k).first)
      (pairs.map fun q => (gapIndex κ q.1, gapIndex κ q.2)) Fp ∧
    (∀ j < (pairs.map fun q => (gapIndex κ q.1, gapIndex κ q.2)).length,
      ∀ v ∈ (Fp.getD j ⟨[], []⟩).inner, v ∉ S'.sites) := by
  have hl : IsRayLinkage S' (fun i => Q (κ i)) pairs Fp emptySub :=
    ⟨h1, h2, h3, by constructor <;> simp [emptySub]⟩
  obtain ⟨a, b, c, -⟩ := hl.reindex hκ hsites
  exact ⟨a, b, c⟩

variable {Z₂ : Finset ℕ} {side : ℕ → Option (Fin BandKind.planar.openings)}
  (bc : BandChildren dr.pic (2 * x) x (by wr_omega) I.x_pos Z₂ side)

/-! ## The legs -/

variable (dr) in
/-- The leg of child radial path `idx` of side `c`. -/
noncomputable def outLeg (c : Fin 2) (idx : Fin x) : Path :=
  dr.pic.leg (toOp c) (dr.kmap (toOp c) idx)

theorem outLeg_ray (c : Fin 2) (idx : Fin x) : ∃ j j', j < j' ∧ j' <
      (I.cyl.allRadials (bankMap I.cyl.ht_even I.hx_even (rMap (I := I) (toOp c))
        (bMap (I := I) (toOp c)) idx)).verts.length ∧
    dr.outLeg c idx = (I.cyl.allRadials (bankMap I.cyl.ht_even I.hx_even
      (rMap (I := I) (toOp c)) (bMap (I := I) (toOp c)) idx)).subpath 0 j ∧
    ((dr.childCyl bc (toOp c)).allRadials idx).embed (bc.emb (toOp c)).vEmb
        (bc.emb (toOp c)).eEmb =
      (I.cyl.allRadials (bankMap I.cyl.ht_even I.hx_even (rMap (I := I) (toOp c))
        (bMap (I := I) (toOp c)) idx)).subpath j j' := by
  rw [← gray_kmap]
  refine ⟨dr.pic.join (toOp c) (dr.kmap (toOp c) idx),
    bc.rayEnd (toOp c) (dr.kmap (toOp c) idx), (bc.rayEnd_spec _ _).1,
    lt_of_le_of_lt (bc.rayEnd_spec _ _).2.1 (dr.cut_lt _ _), rfl, ?_⟩
  rw [childCyl_allRadials]
  exact bc.rays _ _

/-! ## The joint extension -/

/-- The pairs of the child radial paths of side `c` read on the gap radial paths. -/
noncomputable def gapPairs (c : Fin 2) (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  pairs.map fun q => (gapIndex (dr.kmap (toOp c)) q.1, gapIndex (dr.kmap (toOp c)) q.2)

theorem rotBack_gapIndex (c : Fin 2) {a : ℕ} (ha : a < x) :
    gapIndex (I.rotBack dr.pc.shift) (gapIndex (dr.pc.gap (toOp c))
        (gapIndex (dr.kmap (toOp c)) a)) =
      gapIndex (bankMap I.cyl.ht_even I.hx_even (rMap (I := I) (toOp c))
        (bMap (I := I) (toOp c))) a := by
  rw [gapIndex_of_lt _ ha, gapIndex_of_lt _ (dr.kmap (toOp c) ⟨a, ha⟩).2,
    gapIndex_of_lt _ (dr.pc.gap (toOp c) _).2, gapIndex_of_lt _ ha]
  exact congrArg Fin.val (rotBack_kmap (toOp c) ⟨a, ha⟩)

theorem legExtend_kmap (c : Fin 2) {q : ℕ × ℕ} (hq : q.1 < x ∧ q.2 < x) (f : Path) :
    legExtend (legAt (dr.pic.leg (toOp c))) (bc.emb (toOp c)).vEmb (bc.emb (toOp c)).eEmb f
        (gapIndex (dr.kmap (toOp c)) q.1, gapIndex (dr.kmap (toOp c)) q.2) =
      legExtend (legAt (dr.outLeg c)) (bc.emb (toOp c)).vEmb (bc.emb (toOp c)).eEmb f q := by
  unfold legExtend
  dsimp only
  rw [gapIndex_of_lt _ hq.1, gapIndex_of_lt _ hq.2, legAt_of_fin, legAt_of_fin]
  have e1 : legAt (dr.outLeg c) q.1 = dr.outLeg c ⟨q.1, hq.1⟩ := legAt_of_fin _ ⟨q.1, hq.1⟩
  have e2 : legAt (dr.outLeg c) q.2 = dr.outLeg c ⟨q.2, hq.2⟩ := legAt_of_fin _ ⟨q.2, hq.2⟩
  rw [e1, e2]
  rfl

/-- The side of opening `o`. -/
def ofOp (o : Fin BandKind.planar.openings) : Fin 2 := ⟨o.1, o.2⟩

theorem child_first_mem (o : Fin BandKind.planar.openings) (k : Fin (dr.pc.nG o)) :
    (bc.P' o k).first ∈ (bc.S' o).sites :=
  TracedMap.IsRays.first_mem_sites (bc.child_valid o).2.2 k

/-- The hypotheses of the joint extension of Lemma 10.7 for side `c`. -/
theorem gap_hyp (c : Fin 2) {pairs : List (ℕ × ℕ)} {Fp : List Path}
    (h : IsPartialMatching x pairs ∧
      RealizesMatching (bc.S' (toOp c)).graph
        (List.ofFn fun idx => ((dr.childCyl bc (toOp c)).allRadials idx).first) pairs Fp ∧
      (∀ j < pairs.length, ∀ v ∈ (Fp.getD j ⟨[], []⟩).inner, v ∉ (bc.S' (toOp c)).sites) ∧
      IsSupportedAt Fp (selectedRays (dr.childCyl bc (toOp c)).allRadials pairs)
        ((dr.childCyl bc (toOp c)).closedInnerAt ⟨x - 1, by have := I.x_pos; wr_omega⟩)
        ((dr.childCyl bc (toOp c)).C ⟨x - 1, by have := I.x_pos; wr_omega⟩)) :
    IsPartialMatching (dr.pc.nG (toOp c)) (dr.gapPairs c pairs) ∧
      RealizesMatching (bc.S' (toOp c)).graph (List.ofFn fun k => (bc.P' (toOp c) k).first)
        (dr.gapPairs c pairs) Fp ∧
      (∀ j < (dr.gapPairs c pairs).length, ∀ v ∈ (Fp.getD j ⟨[], []⟩).inner,
        v ∉ (bc.S' (toOp c)).sites) ∧
      IsSupportedAt Fp (selectedRays (bc.P' (toOp c)) (dr.gapPairs c pairs))
        ((bc.T' (toOp c)).ringClosedInner (bc.hR' (toOp c)) (bc.arcChoice' (toOp c))
          (bc.hN' (toOp c)) ⟨x - 1, by have := I.x_pos; wr_omega⟩)
        (bc.C' (toOp c) ⟨x - 1, by have := I.x_pos; wr_omega⟩) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hrad : (dr.childCyl bc (toOp c)).allRadials =
      fun idx => bc.P' (toOp c) (dr.kmap (toOp c) idx) :=
    funext (childCyl_allRadials bc (toOp c))
  rw [hrad] at h2 h4
  obtain ⟨a, b, d⟩ := transfer_linkage (bc.P' (toOp c)) (dr.kmap (toOp c)) (kmap_injective _)
    (child_first_mem bc (toOp c)) h1 h2 h3
  refine ⟨a, b, d, ?_⟩
  unfold gapPairs
  rw [← selectedRays_comp _ _ _ (fun q hq => ⟨(h1.1 q hq).1, (h1.1 q hq).2.1⟩)]
  exact h4

theorem g_le_t (hM : M = lemma108M D p B) : dr.pic.g + 3 * x + 3 ≤ I.t - 2 := by
  have h1 := dr.pic.g_le
  have hu := I.u_ge_band hM
  have hDx : D p * x ≤ max (D p) p * x := Nat.mul_le_mul_right x (le_max_left _ _)
  have := I.t_eq
  have := I.u_ge
  have := I.x_ge
  simp only [cropC] at h1
  wr_omega

/-- **The joint extension of child linkages** (`Lemma108Out.extend_paths`), from that of Lemma 10.7:
the pairs are read from the rotated radial paths back to the parent radial paths, and `O_{t-1}` lies
in the outer graph of cycle `g + 3x + 3`. -/
theorem out_extend_paths (hgt : dr.pic.g + 3 * x + 3 ≤ I.t - 2)
    (pairs : Fin 2 → List (ℕ × ℕ)) (Fp : Fin 2 → List Path)
    (h : ∀ c, IsPartialMatching x (pairs c) ∧
      RealizesMatching (bc.S' (toOp c)).graph
        (List.ofFn fun idx => ((dr.childCyl bc (toOp c)).allRadials idx).first) (pairs c) (Fp c) ∧
      (∀ j < (pairs c).length, ∀ v ∈ ((Fp c).getD j ⟨[], []⟩).inner,
        v ∉ (bc.S' (toOp c)).sites) ∧
      IsSupportedAt (Fp c) (selectedRays (dr.childCyl bc (toOp c)).allRadials (pairs c))
        ((dr.childCyl bc (toOp c)).closedInnerAt ⟨x - 1, by have := I.x_pos; wr_omega⟩)
        ((dr.childCyl bc (toOp c)).C ⟨x - 1, by have := I.x_pos; wr_omega⟩)) :
    IsRayLinkage I.S I.cyl.allRadials
      (List.ofFn fun c => (pairs c).map fun q =>
        (gapIndex (bankMap I.cyl.ht_even I.hx_even (rMap (I := I) (toOp c))
          (bMap (I := I) (toOp c))) q.1,
         gapIndex (bankMap I.cyl.ht_even I.hx_even (rMap (I := I) (toOp c))
          (bMap (I := I) (toOp c))) q.2)).flatten
      (List.ofFn fun c => List.zipWith
        (legExtend (legAt (dr.outLeg c)) (bc.emb (toOp c)).vEmb (bc.emb (toOp c)).eEmb)
          (Fp c) (pairs c)).flatten
      (I.cyl.outerAt ⟨I.t - 2, by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩) := by
  have hfam := fun o : Fin BandKind.planar.openings => gap_hyp bc (ofOp o) (h (ofOp o))
  obtain ⟨hlink, -⟩ := bc.extend_paths (fun o => dr.gapPairs (ofOp o) (pairs (ofOp o)))
    (fun o => Fp (ofOp o)) hfam
  have h2 := IsRayLinkage.reindex (P := I.cyl.allRadials) (f := I.rotBack dr.pc.shift)
    (I.rotBack_injective _) (fun i => I.allRadials_isRays.first_mem_sites i) hlink
  have h3 := h2.mono
    (O' := I.cyl.outerAt ⟨I.t - 2, by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩)
    (TracedMap.ringOuter_anti I.cyl.arcChoice I.cyl.hN
      (i := ⟨dr.pic.g + 3 * x + 3, dr.pic.g_lt⟩) (Fin.mk_le_mk.mpr hgt))
  have hlt : ∀ c, ∀ q ∈ pairs c, q.1 < x ∧ q.2 < x := fun c q hq =>
    ⟨((h c).1.1 q hq).1, ((h c).1.1 q hq).2.1⟩
  have ep : ∀ c : Fin 2, ((dr.gapPairs c (pairs c)).map fun q =>
      (gapIndex (dr.pc.gap (toOp c)) q.1, gapIndex (dr.pc.gap (toOp c)) q.2)).map
        (fun q => (gapIndex (I.rotBack dr.pc.shift) q.1, gapIndex (I.rotBack dr.pc.shift) q.2)) =
      (pairs c).map fun q =>
        (gapIndex (bankMap I.cyl.ht_even I.hx_even (rMap (I := I) (toOp c))
          (bMap (I := I) (toOp c))) q.1,
         gapIndex (bankMap I.cyl.ht_even I.hx_even (rMap (I := I) (toOp c))
          (bMap (I := I) (toOp c))) q.2) := by
    intro c
    unfold gapPairs
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro q hq
    simp only [Function.comp_apply]
    rw [rotBack_gapIndex c (hlt c q hq).1, rotBack_gapIndex c (hlt c q hq).2]
  have eP : ∀ c : Fin 2, List.zipWith (legExtend (legAt (dr.pic.leg (toOp c)))
      (bc.emb (toOp c)).vEmb (bc.emb (toOp c)).eEmb) (Fp c) (dr.gapPairs c (pairs c)) =
      List.zipWith (legExtend (legAt (dr.outLeg c)) (bc.emb (toOp c)).vEmb
        (bc.emb (toOp c)).eEmb) (Fp c) (pairs c) := fun c =>
    zipWith_map_congr _ _ (fun q hq f => legExtend_kmap bc c (hlt c q hq) f)
  rw [ofFn_openings, ofFn_openings] at h3
  rw [ofFn_two, ofFn_two]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append] at h3 ⊢
  rw [← ep 0, ← ep 1, ← eP 0, ← eP 1]
  exact h3

/-! ## The extension of child subgraphs -/

variable (dr) in
/-- The gap radial paths of a set of child radial paths of side `c`. -/
noncomputable def gapSel (c : Fin 2) (Sel : Finset (Fin x)) : Finset (Fin (dr.pc.nG (toOp c))) :=
  Sel.map ⟨dr.kmap (toOp c), kmap_injective _⟩

theorem mem_gapSel {c : Fin 2} {Sel : Finset (Fin x)} {k : Fin (dr.pc.nG (toOp c))} :
    k ∈ dr.gapSel c Sel ↔ ∃ idx ∈ Sel, dr.kmap (toOp c) idx = k := by
  unfold gapSel
  simp

theorem supp_gapSel {c : Fin 2} {H : Subgraph} {Sel : Finset (Fin x)} {I' : Subgraph}
    {Cr : Cycle} (h : SubgraphSupportedAt H (dr.childCyl bc (toOp c)).allRadials Sel I' Cr) :
    SubgraphSupportedAt H (bc.P' (toOp c)) (dr.gapSel c Sel) I' Cr := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun v hv => ?_, fun e he => ?_, fun k hk => ?_⟩
  · rcases h1 v hv with h | ⟨idx, hidx, h⟩
    · exact Or.inl h
    · rw [childCyl_allRadials] at h
      exact Or.inr ⟨_, mem_gapSel.mpr ⟨idx, hidx, rfl⟩, h⟩
  · rcases h2 e he with h | ⟨idx, hidx, h⟩
    · exact Or.inl h
    · rw [childCyl_allRadials] at h
      exact Or.inr ⟨_, mem_gapSel.mpr ⟨idx, hidx, rfl⟩, h⟩
  · obtain ⟨idx, hidx, rfl⟩ := mem_gapSel.mp hk
    have := h3 idx hidx
    rw [childCyl_allRadials] at this
    exact this

theorem extendByLegs_gapSel (c : Fin 2) (vE eE : ℕ → ℕ) (H : Subgraph) (Sel : Finset (Fin x)) :
    H.extendByLegs vE eE (dr.pic.leg (toOp c)) (dr.gapSel c Sel) =
      H.extendByLegs vE eE (dr.outLeg c) Sel := by
  unfold Subgraph.extendByLegs
  congr 1
  · ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_gapSel]
    constructor
    · rintro (h | ⟨k, ⟨idx, hidx, rfl⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨idx, hidx, h⟩
    · rintro (h | ⟨idx, hidx, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨idx, hidx, rfl⟩, h⟩
  · ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_gapSel]
    constructor
    · rintro (h | ⟨k, ⟨idx, hidx, rfl⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨idx, hidx, h⟩
    · rintro (h | ⟨idx, hidx, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨idx, hidx, rfl⟩, h⟩

theorem raysOn_gapSel (c : Fin 2) (Sel : Finset (Fin x)) :
    raysOn (fun k => I.rotRay dr.pc.shift (dr.pc.gap (toOp c) k)) (dr.gapSel c Sel) =
      raysOn (fun idx => I.cyl.allRadials (bankMap I.cyl.ht_even I.hx_even
        (rMap (I := I) (toOp c)) (bMap (I := I) (toOp c)) idx)) Sel := by
  unfold raysOn
  congr 1
  · ext v
    simp only [Set.mem_ofPred_eq, mem_gapSel]
    constructor
    · rintro ⟨k, ⟨idx, hidx, rfl⟩, h⟩
      exact ⟨idx, hidx, by rw [← gray_kmap]; exact h⟩
    · rintro ⟨idx, hidx, h⟩
      exact ⟨_, ⟨idx, hidx, rfl⟩, by rw [gray_kmap]; exact h⟩
  · ext e
    simp only [Set.mem_ofPred_eq, mem_gapSel]
    constructor
    · rintro ⟨k, ⟨idx, hidx, rfl⟩, h⟩
      exact ⟨idx, hidx, by rw [← gray_kmap]; exact h⟩
    · rintro ⟨idx, hidx, h⟩
      exact ⟨_, ⟨idx, hidx, rfl⟩, by rw [gray_kmap]; exact h⟩

/-- **The extension of a supported child subgraph** (`Lemma108Out.extend_sub`), from that of
Lemma 10.7. -/
theorem out_extend_sub (hgt : dr.pic.g + 3 * x + 3 ≤ I.t - 2) (c : Fin 2) (H : Subgraph)
    (Sel : Finset (Fin x)) (hH : H.IsSubgraphOf (bc.S' (toOp c)).graph)
    (hs : SubgraphSupportedAt H (dr.childCyl bc (toOp c)).allRadials Sel
      ((dr.childCyl bc (toOp c)).closedInnerAt ⟨x - 1, by have := I.x_pos; wr_omega⟩)
      ((dr.childCyl bc (toOp c)).C ⟨x - 1, by have := I.x_pos; wr_omega⟩)) :
    (H.extendByLegs (bc.emb (toOp c)).vEmb (bc.emb (toOp c)).eEmb (dr.outLeg c) Sel).IsSubgraphOf
      I.S.graph ∧
    (∀ v ∈ (H.extendByLegs (bc.emb (toOp c)).vEmb (bc.emb (toOp c)).eEmb (dr.outLeg c) Sel).verts,
      v ∈ I.S.sites → ∃ idx ∈ Sel, v = (I.cyl.allRadials (bankMap I.cyl.ht_even I.hx_even
        (rMap (I := I) (toOp c)) (bMap (I := I) (toOp c)) idx)).first) ∧
    (H.extendByLegs (bc.emb (toOp c)).vEmb (bc.emb (toOp c)).eEmb (dr.outLeg c) Sel).AgreesOn
      (raysOn (fun idx => I.cyl.allRadials (bankMap I.cyl.ht_even I.hx_even
        (rMap (I := I) (toOp c)) (bMap (I := I) (toOp c)) idx)) Sel)
      (I.cyl.outerAt ⟨I.t - 2, by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩) := by
  obtain ⟨h1, h2, -, h4⟩ := bc.extend_sub (toOp c) H (dr.gapSel c Sel) hH (supp_gapSel bc hs)
  rw [extendByLegs_gapSel] at h1 h2 h4
  rw [raysOn_gapSel] at h4
  refine ⟨h1, fun v hv hsite => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := h2 v hv hsite
    obtain ⟨idx, hidx, rfl⟩ := mem_gapSel.mp hk
    exact ⟨idx, hidx, by rw [← gray_kmap]⟩
  · have hO := TracedMap.ringOuter_anti I.cyl.arcChoice I.cyl.hN
      (i := ⟨dr.pic.g + 3 * x + 3, dr.pic.g_lt⟩)
      (j := ⟨I.t - 2, by have := I.t_ge; have := I.x_ge; have := I.t_def; wr_omega⟩)
      (Fin.mk_le_mk.mpr hgt)
    exact Subgraph.agreesOn_mono h4 hO.1 hO.2

/-- **Extensions of disjoint child subgraphs are disjoint** (`Lemma108Out.extend_disjoint`). -/
theorem out_extend_disjoint (c₁ c₂ : Fin 2) (H₁ H₂ : Subgraph) (Sel₁ Sel₂ : Finset (Fin x))
    (hH₁ : H₁.IsSubgraphOf (bc.S' (toOp c₁)).graph) (hH₂ : H₂.IsSubgraphOf (bc.S' (toOp c₂)).graph)
    (hs₁ : SubgraphSupportedAt H₁ (dr.childCyl bc (toOp c₁)).allRadials Sel₁
      ((dr.childCyl bc (toOp c₁)).closedInnerAt ⟨x - 1, by have := I.x_pos; wr_omega⟩)
      ((dr.childCyl bc (toOp c₁)).C ⟨x - 1, by have := I.x_pos; wr_omega⟩))
    (hs₂ : SubgraphSupportedAt H₂ (dr.childCyl bc (toOp c₂)).allRadials Sel₂
      ((dr.childCyl bc (toOp c₂)).closedInnerAt ⟨x - 1, by have := I.x_pos; wr_omega⟩)
      ((dr.childCyl bc (toOp c₂)).C ⟨x - 1, by have := I.x_pos; wr_omega⟩))
    (hd : c₁ = c₂ → Disjoint H₁.verts H₂.verts) :
    Disjoint (H₁.extendByLegs (bc.emb (toOp c₁)).vEmb (bc.emb (toOp c₁)).eEmb (dr.outLeg c₁)
      Sel₁).verts
      (H₂.extendByLegs (bc.emb (toOp c₂)).vEmb (bc.emb (toOp c₂)).eEmb (dr.outLeg c₂)
        Sel₂).verts := by
  have h := bc.extend_disjoint (toOp c₁) (toOp c₂) H₁ H₂ (dr.gapSel c₁ Sel₁) (dr.gapSel c₂ Sel₂)
    hH₁ hH₂ (supp_gapSel bc hs₁) (supp_gapSel bc hs₂) (fun e => hd (Fin.ext (by
      have := congrArg Fin.val e; exact this)))
  rw [extendByLegs_gapSel, extendByLegs_gapSel] at h
  exact h

/-! ## The output -/

/-- Each hole has at least `x ≥ 4` terminals: the child radial paths of its red legs end at distinct
society vertices of the child society. -/
theorem hole_ports (o : Fin BandKind.planar.openings) : 4 ≤ (bc.hole o).ports.length := by
  have hsites := (bc.emb o).hsites
  have hlen : (bc.S' o).sites.length = (bc.hole o).ports.length := by
    have := congrArg List.length hsites
    rw [List.length_map] at this
    exact this
  obtain ⟨r, hr⟩ := ((bc.child_valid o).2.2).2.2
  have h1 := hr.length_le
  rw [List.length_rotate, List.length_ofFn] at h1
  have hinj : Function.Injective (dr.redK o) := fun i i' h =>
    gap_redK_injective (dr := dr) o (congrArg (dr.pc.gap o) h)
  have h2 := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at h2
  have := I.x_ge
  wr_omega

/-- The child of side `c` and its continuations: its hole and the legs of its radial paths. -/
def contC (c : Fin 2) : Set ℕ :=
  {v | v ∈ (bc.hole (toOp c)).verts} ∪ {v | ∃ idx, v ∈ (dr.outLeg c idx).verts}

/-- **The output of Lemma 10.8** from the children of Lemma 10.7 at level `2x`,
for deletions `Z₂` in the region at level `2x` with `|Z₂| ≤ 3k`, given the witness of each side. -/
noncomputable def mkOut (hM : M = lemma108M D p B) (ht : 2 ≤ M * x) (hx : 1 ≤ x)
    (hZ₂card : Z₂.card ≤ 3 * (2 * B - 1)) (hZ₂reg : ∀ z ∈ Z₂, z ∈ dr.pic.regionV (2 * x))
    (hw : ∀ c, Lemma108Witness B x I.cyl I.π dr.famF c (rMap (I := I) (toOp c))
      (bMap (I := I) (toOp c)) (contC bc c) (contC bc 0 ∪ contC bc 1)) :
    Lemma108Out B x I.cyl ht hx I.π M where
  Z := dr.pic.Z ∪ Z₂
  Z_card := by
    have h1 := Finset.card_union_le dr.pic.Z Z₂
    have h2 := dr.pic.Z_card
    have h3 : (2 * B - 1) ≤ (2 * B - 1) * (2 * B - 1) := Nat.le_mul_self _
    have h4 : D p ≤ max (D p) p := le_max_left _ _
    have key : D p + 3 * (2 * B - 1) ≤ M := by
      calc D p + 3 * (2 * B - 1) ≤ lemma108M D p B := by unfold lemma108M; wr_omega
        _ = M := hM.symm
    wr_omega
  Z_nonsociety := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact dr.pic.Z_nonsociety z hz
    · have hr := hZ₂reg z hz
      exact ⟨dr.pic.regionV_lt hr, fun hs => dr.pic.site_not_regionV I.cyl.hCyl
        (m := 2 * x) (by wr_omega) (by wr_omega) hr hs⟩
  F := dr.famF
  F_planar := famF_planar
  Sc c := bc.S' (toOp c)
  V c := {v | v ∈ (bc.hole (toOp c)).verts}
  E c := {j | j ∈ (bc.hole (toOp c)).edges}
  Ω c := (bc.hole (toOp c)).ports
  emb c := bc.emb (toOp c)
  disk := bc.twoHoleDisk (hole_ports bc)
  valid c := (bc.child_valid (toOp c)).1
  cylc c := dr.childCyl bc (toOp c)
  rMap c := rMap (I := I) (toOp c)
  bMap c := bMap (I := I) (toOp c)
  red_gap := red_gap
  blue_gap := blue_gap
  bank_order c := Or.inl ⟨rMap_strictMono _, bMap_strictMono _⟩
  legs := dr.outLeg
  leg_ray c idx := outLeg_ray bc c idx
  extend_paths pairs Fp h := out_extend_paths bc (g_le_t hM) pairs Fp h
  extend_sub c H Sel hH hs := out_extend_sub bc (g_le_t hM) c H Sel hH hs
  extend_disjoint c₁ c₂ H₁ H₂ Sel₁ Sel₂ hH₁ hH₂ hs₁ hs₂ hd :=
    out_extend_disjoint bc c₁ c₂ H₁ H₂ Sel₁ Sel₂ hH₁ hH₂ hs₁ hs₂ hd
  witness := hw

end Drawn

end SplitInput

end

end MinorDecomp

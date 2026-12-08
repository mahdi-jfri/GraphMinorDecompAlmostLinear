module

public import MinorDecomp.Nest.Lemma107LetterHandleIn
public import MinorDecomp.Nest.Lemma107LetterCrop
import all MinorDecomp.Nest.Lemma107PlanarCrop
import Mathlib.Data.List.Rotate
import MinorDecomp.Wram.FastArithHook

/-!
# The order of the radial paths of a handle on `Ω_g`

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) runs Lemma 10.6 on the two
families of a handle at once. Each family is planar, so the tools for one planar family apply to it,
once the other family is read as part of its gaps. Here we gather the facts on the order of the
radial paths that this needs.

* Facts on lists without repeats: where an element sits after a turn (`letter_idxOf_rotate_idxOf`),
  which slices hold it (`letter_mem_slice`), and when a block of a turn is a slice of a segment
  (`letter_infix_of_rotate`).
* The contacts of the radial paths with `Ω_g` come in the order of the radial paths
  (`letter_LΩ_lt`).
* The boundaries of one planar family and its transaction in the inner society: `LetterPlanarOrd` is
  the output of `planar_build_XY_segs`, and `letterPlanar_tx` builds the orthogonal planar
  transaction from it.
-/

namespace MinorDecomp

@[expose] public section

section Lists

/-- The place of `v` in a list turned to start at `w`. -/
theorem letter_idxOf_rotate_idxOf {L : List ℕ} (hL : L.Nodup) {v w : ℕ} (hv : v ∈ L)
    (hw : w ∈ L) :
    (L.rotate (L.idxOf w)).idxOf v =
      if L.idxOf w ≤ L.idxOf v then L.idxOf v - L.idxOf w
      else L.idxOf v + L.length - L.idxOf w := by
  have hwl : L.idxOf w < L.length := List.idxOf_lt_length_iff.mpr hw
  have hvl : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hv
  rw [CyclicSublist.idxOf_rotate hL _ hv, Nat.mod_eq_of_lt hwl]
  split_ifs with h
  · rw [show L.idxOf v + (L.length - L.idxOf w) = L.idxOf v - L.idxOf w + L.length by wr_omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
  · rw [Nat.mod_eq_of_lt (by wr_omega)]
    wr_omega

/-- Turning a list to start at `w` is turning it to start at `w₀` and then at `w`. -/
theorem letter_rotate_idxOf_trans {L : List ℕ} (hL : L.Nodup) {w₀ w : ℕ} (hw₀ : w₀ ∈ L)
    (hw : w ∈ L) :
    L.rotate (L.idxOf w) = (L.rotate (L.idxOf w₀)).rotate ((L.rotate (L.idxOf w₀)).idxOf w) := by
  have hw₀l : L.idxOf w₀ < L.length := List.idxOf_lt_length_iff.mpr hw₀
  rw [List.rotate_rotate, letter_idxOf_rotate_idxOf hL hw hw₀]
  by_cases h : L.idxOf w₀ ≤ L.idxOf w
  · simp only [h, ↓reduceIte]
    rw [show L.idxOf w₀ + (L.idxOf w - L.idxOf w₀) = L.idxOf w by wr_omega]
  · have h1 := List.rotate_mod L (L.idxOf w + L.length)
    rw [Nat.add_mod_right, List.rotate_mod] at h1
    simp only [h, ↓reduceIte]
    rw [show L.idxOf w₀ + (L.idxOf w + L.length - L.idxOf w₀) = L.idxOf w + L.length by wr_omega]
    exact h1

/-- A turn of a list without repeats is the turn that starts at its head. -/
theorem letter_rotate_eq_of_head {L : List ℕ} (hL : L.Nodup) {k x : ℕ} {rest : List ℕ}
    (h : L.rotate k = x :: rest) : L.rotate k = L.rotate (L.idxOf x) := by
  have hpos : 0 < L.length := by
    have := congrArg List.length h
    simp only [List.length_rotate, List.length_cons] at this
    wr_omega
  have h1 : (L.rotate k)[0]'(by simp only [List.length_rotate]; wr_omega) = x := by
    rw [List.getElem_of_eq h]
    rfl
  rw [List.getElem_rotate] at h1
  have hidx : L.idxOf x = (0 + k) % L.length := by
    rw [← h1]
    exact hL.idxOf_getElem _ _
  rw [hidx, Nat.zero_add, List.rotate_mod]

/-- In a list without repeats, a slice holds the elements whose place is in its range. -/
theorem letter_mem_slice {L : List ℕ} (hL : L.Nodup) (a m v : ℕ) :
    v ∈ (L.drop a).take m ↔ v ∈ L ∧ a ≤ L.idxOf v ∧ L.idxOf v < a + m := by
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    simp only [List.length_take, List.length_drop] at hj
    rw [List.getElem_take, List.getElem_drop]
    have hlt : a + j < L.length := by wr_omega
    rw [hL.idxOf_getElem _ hlt]
    exact ⟨List.getElem_mem _, by wr_omega, by wr_omega⟩
  · rintro ⟨hv, h1, h2⟩
    have hi := List.idxOf_lt_length_iff.mpr hv
    apply List.mem_iff_getElem.mpr
    refine ⟨L.idxOf v - a, by simp only [List.length_take, List.length_drop]; wr_omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    simp only [show a + (L.idxOf v - a) = L.idxOf v by wr_omega, List.getElem_idxOf]

/-- In `P ++ G ++ Q` without repeats, `G` holds the elements whose place is in its range. -/
theorem letter_mem_mid {L P G Q : List ℕ} (hL : L.Nodup) (hLeq : L = P ++ G ++ Q) (v : ℕ) :
    v ∈ G ↔ v ∈ L ∧ P.length ≤ L.idxOf v ∧ L.idxOf v < P.length + G.length := by
  have hG : G = (L.drop P.length).take G.length := by
    rw [hLeq, List.append_assoc, List.drop_left, List.take_left]
  conv_lhs => rw [hG]
  exact letter_mem_slice hL _ _ v

/-- In `P ++ G ++ Q` without repeats, the elements of `P` and `Q` are those whose place is outside
the range of `G`. -/
theorem letter_mem_out {L P G Q : List ℕ} (hL : L.Nodup) (hLeq : L = P ++ G ++ Q) (v : ℕ) :
    v ∈ P ++ Q ↔ v ∈ L ∧ (L.idxOf v < P.length ∨ P.length + G.length ≤ L.idxOf v) := by
  have hP : P = (L.drop 0).take P.length := by
    rw [List.drop_zero, hLeq, List.append_assoc, List.take_left]
  have hQ : Q = (L.drop (P.length + G.length)).take Q.length := by
    rw [hLeq, ← List.length_append, List.drop_left, List.take_length]
  have hlen : L.length = P.length + G.length + Q.length := by
    rw [hLeq]; simp only [List.length_append]
  rw [List.mem_append]
  conv_lhs => rw [hP, hQ]
  rw [letter_mem_slice hL, letter_mem_slice hL]
  constructor
  · rintro (⟨h1, -, h2⟩ | ⟨h1, h2, -⟩)
    · exact ⟨h1, Or.inl (by wr_omega)⟩
    · exact ⟨h1, Or.inr h2⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, by wr_omega, by wr_omega⟩
    · have := List.idxOf_lt_length_iff.mpr h1
      exact Or.inr ⟨h1, h2, by wr_omega⟩

/-- **A block inside a segment.** Let `L` read `P`, then `G`, then `Q`, without repeats, and let a
turn of `L` start with a block `Bl` whose two ends lie in `G`. If some element of `P` or `Q` is
not in the block, then the block is a slice of `G`. Otherwise the block would run around the end
of `L`, and then it would hold all of `P` and `Q`. -/
theorem letter_infix_of_rotate {L P G Q Bl R : List ℕ} (hL : L.Nodup) (hLeq : L = P ++ G ++ Q)
    {k : ℕ} (hrot : L.rotate k = Bl ++ R) {a b : ℕ} {M : List ℕ} (hBl : Bl = a :: (M ++ [b]))
    (ha : a ∈ G) (hb : b ∈ G) {x : ℕ} (hx : x ∈ P ++ Q) (hxB : x ∉ Bl) :
    ∃ G1 G2, G = G1 ++ Bl ++ G2 := by
  have hlen : L.length = P.length + G.length + Q.length := by
    rw [hLeq]; simp only [List.length_append]
  have hmn : Bl.length ≤ L.length := by
    have := congrArg List.length hrot
    simp only [List.length_rotate, List.length_append] at this
    wr_omega
  have hm2 : Bl.length = M.length + 2 := by rw [hBl]; simp
  have hn : 0 < L.length := by wr_omega
  -- The block, read off the list.
  have hBj : ∀ j (hj : j < Bl.length),
      Bl[j] = L[(j + k % L.length) % L.length]'(Nat.mod_lt _ hn) := by
    intro j hj
    have h1 := List.getElem_of_eq hrot (i := j) (by simp only [List.length_rotate]; wr_omega)
    rw [List.getElem_rotate, List.getElem_append_left hj] at h1
    rw [← h1]
    simp only [Nat.add_mod_mod]
  have hk : k % L.length < L.length := Nat.mod_lt _ hn
  have ha0 : a = Bl[0]'(by wr_omega) := by simp [hBl]
  have hb0 : b = Bl[Bl.length - 1]'(by wr_omega) := by
    simp only [hBl, List.length_cons, List.length_append]
    rw [List.getElem_cons (by simp)]
    simp
  have hia : L.idxOf a = k % L.length := by
    rw [ha0, hBj 0 (by wr_omega)]
    simp only [Nat.zero_add, Nat.mod_mod]
    exact hL.idxOf_getElem _ _
  have hib : L.idxOf b = (Bl.length - 1 + k % L.length) % L.length := by
    rw [hb0, hBj _ (by wr_omega)]
    exact hL.idxOf_getElem _ _
  have haG := (letter_mem_mid hL hLeq a).mp ha
  have hbG := (letter_mem_mid hL hLeq b).mp hb
  rw [hia] at haG
  rw [hib] at hbG
  by_cases hwrap : Bl.length - 1 + k % L.length < L.length
  · rw [Nat.mod_eq_of_lt hwrap] at hbG
    -- The block is the slice of `G` from place `d`.
    let d := k % L.length - P.length
    refine ⟨G.take d, (G.drop d).drop Bl.length, ?_⟩
    have hBl' : Bl = (G.drop d).take Bl.length := by
      apply List.ext_getElem (by simp only [List.length_take, List.length_drop]; wr_omega)
      intro j h1 h2
      rw [hBj j h1, List.getElem_take, List.getElem_drop]
      have hG : G[d + j]'(by wr_omega) = L[P.length + (d + j)]'(by wr_omega) := by
        simp only [hLeq, List.append_assoc]
        rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by wr_omega)]
        congr 1
        wr_omega
      rw [hG]
      congr 1
      rw [Nat.mod_eq_of_lt (by wr_omega)]
      wr_omega
    have e1 : G = G.take d ++ ((G.drop d).take Bl.length ++ (G.drop d).drop Bl.length) := by
      rw [List.take_append_drop, List.take_append_drop]
    rw [← hBl'] at e1
    rw [List.append_assoc]
    exact e1
  · exfalso
    apply hxB
    have hib' : (Bl.length - 1 + k % L.length) % L.length =
        Bl.length - 1 + k % L.length - L.length := by
      rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
    rw [hib'] at hbG
    obtain ⟨hxL, hxo⟩ := (letter_mem_out hL hLeq x).mp hx
    have hix := List.idxOf_lt_length_iff.mpr hxL
    -- The place of `x` in the block.
    have hmem : ∀ j (hj : j < Bl.length), (j + k % L.length) % L.length = L.idxOf x → x ∈ Bl := by
      intro j hj hjx
      have := hBj j hj
      simp only [hjx, List.getElem_idxOf] at this
      exact this ▸ List.getElem_mem hj
    rcases hxo with h | h
    · refine hmem (L.idxOf x + L.length - k % L.length) (by wr_omega) ?_
      rw [show L.idxOf x + L.length - k % L.length + k % L.length = L.idxOf x + L.length by wr_omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hix]
    · refine hmem (L.idxOf x - k % L.length) (by wr_omega) ?_
      rw [show L.idxOf x - k % L.length + k % L.length = L.idxOf x by wr_omega,
        Nat.mod_eq_of_lt hix]

/-- Three places in increasing order give a sublist of length three. -/
theorem letter_sublist3 {M : List ℕ} {a b c : ℕ} {i0 i1 i2 : ℕ} (h0 : i0 < M.length)
    (h1 : i1 < M.length) (h2 : i2 < M.length) (l01 : i0 < i1) (l12 : i1 < i2)
    (e0 : M[i0]'h0 = a) (e1 : M[i1]'h1 = b) (e2 : M[i2]'h2 = c) : [a, b, c].Sublist M := by
  have h1d : ∀ {M : List ℕ} {x : ℕ} {k : ℕ} (hk : k < M.length), M[k]'hk = x →
      ∀ {tl : List ℕ}, tl.Sublist (M.drop (k + 1)) → (x :: tl).Sublist M :=
    fun {M} {x} {k} hk hMx {tl} htl => by
      have hsp : M = M.take k ++ x :: M.drop (k + 1) := by
        rw [← hMx, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
      rw [hsp]
      exact (List.Sublist.cons_cons x htl).trans (List.sublist_append_right _ _)
  refine h1d h0 e0 (h1d (k := i1 - (i0 + 1)) (by rw [List.length_drop]; wr_omega)
      (by rw [List.getElem_drop]; convert e1 using 2; wr_omega) ?_)
  rw [List.drop_drop]
  exact h1d (k := i2 - (i1 + 1)) (by rw [List.length_drop]; wr_omega)
    (by rw [List.getElem_drop]; convert e2 using 2; wr_omega) (List.nil_sublist _)

end Lists

section Order

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
  {g : Fin s}

/-- **The contacts with `Ω_g` come in the order of the radial paths.** Take radial paths whose
contacts with the cycle `C_g` lie in disjoint intervals of the turned cycle, in their order. Then,
on `Ω_g` turned to start at a contact `v₀` of radial path `t₀`, a contact of a later radial path
`t₁` comes before a contact of a still later radial path `t₂`. The reason is that `v₀`, `v₁`, `v₂`
lie on the cycle in this order, and `Ω_g` reads the cycle in the same cyclic order. -/
theorem letter_LΩ_lt (rc : RingCropData T hR arcChoice hN g) {K : ℕ} (all : Fin K → Path)
    {rot : ℕ} {lo hi : Fin K → ℕ} (hhi : ∀ t₁ t₂ : Fin K, t₁ < t₂ → hi t₁ < lo t₂)
    (hcont : ∀ (t : Fin K) (v : ℕ), (v ∈ (all t).verts ∧ v ∈ (C g).verts) ↔
      ∃ q, lo t ≤ q ∧ q ≤ hi t ∧
        ∃ hq : q < ((T.orientedVerts hR (hN.grounded g) (hN.avoids_center g)).rotate rot).length,
          ((T.orientedVerts hR (hN.grounded g) (hN.avoids_center g)).rotate rot)[q]'hq = v)
    {t₀ t₁ t₂ : Fin K} {v₀ v₁ v₂ : ℕ} (h01 : t₀ < t₁) (h12 : t₁ < t₂)
    (hv₀ : v₀ ∈ (all t₀).verts) (hv₀Ω : v₀ ∈ rc.Ω_g) (hv₁ : v₁ ∈ (all t₁).verts)
    (hv₁Ω : v₁ ∈ rc.Ω_g) (hv₂ : v₂ ∈ (all t₂).verts) (hv₂Ω : v₂ ∈ rc.Ω_g) :
    (rc.Ω_g.rotate (rc.Ω_g.idxOf v₀)).idxOf v₁ < (rc.Ω_g.rotate (rc.Ω_g.idxOf v₀)).idxOf v₂ := by
  classical
  have hCori_nd : (T.orientedVerts hR (hN.grounded g) (hN.avoids_center g)).Nodup :=
    T.orientedCycle_verts hR (hN.grounded g) (hN.avoids_center g) ▸
      (T.orientedCycle_isCycleIn hR (hN.grounded g) (hN.avoids_center g)).2.2.1
  have htr_sub : ∀ w ∈ rc.Ω_g, w ∈ (C g).verts := fun w hw =>
    T.trackNodes_fullTrace_subset hR (hN.grounded g) (hN.avoids_center g)
      (trackNodes_posTrace_subset T (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
        (rc.hΓ_eq ▸ (rc.hΩ_track w).mp hw))
  obtain ⟨q0, -, hq0_hi, hq0_lt, hq0_eq⟩ := (hcont t₀ v₀).mp ⟨hv₀, htr_sub _ hv₀Ω⟩
  obtain ⟨q1, hq1_lo, hq1_hi, hq1_lt, hq1_eq⟩ := (hcont t₁ v₁).mp ⟨hv₁, htr_sub _ hv₁Ω⟩
  obtain ⟨q2, hq2_lo, -, hq2_lt, hq2_eq⟩ := (hcont t₂ v₂).mp ⟨hv₂, htr_sub _ hv₂Ω⟩
  have h3 := letter_sublist3 hq0_lt hq1_lt hq2_lt
    (by have := hhi t₀ t₁ h01; wr_omega) (by have := hhi t₁ t₂ h12; wr_omega) hq0_eq hq1_eq hq2_eq
  have hcyc := cyclicSublist_of_subset hCori_nd ⟨rot, h3⟩ rc.hΩ_cyc (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [hv₀Ω, hv₁Ω, hv₂Ω])
  exact Wall.sublist_idxOf_lt (cyclicSublist_rotate_head rc.hΩ_nd hcyc).1
    (List.nodup_rotate.mpr rc.hΩ_nd) (i := 1) (j := 2) (by simp) (by simp) (by wr_omega)

/-- The boundary `X` of a planar family on `Ω_g`: turned to start at the restriction point of its
first `X` radial path, `Ω_g` up to the restriction point of its last `X` radial path
(`planar_build_XY_segs`).
-/
def letterPlanarX (rc : RingCropData T hR arcChoice hN g) {mP : ℕ} (hmP : 2 ≤ mP)
    (radX₀ : Fin mP → Path) (bX0 : Fin mP → ℕ) (hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length) :
    List ℕ :=
  (rc.Ω_g.rotate (rc.Ω_g.idxOf ((radX₀ ⟨0, by wr_omega⟩).verts[bX0 ⟨0, by wr_omega⟩]'(Nat.lt_of_succ_lt
      (hbX0 ⟨0, by wr_omega⟩))))).take
    ((rc.Ω_g.rotate (rc.Ω_g.idxOf ((radX₀ ⟨0, by wr_omega⟩).verts[bX0 ⟨0, by wr_omega⟩]'(Nat.lt_of_succ_lt
      (hbX0 ⟨0, by wr_omega⟩))))).idxOf
      ((radX₀ ⟨mP - 1, by wr_omega⟩).verts[bX0 ⟨mP - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt
        (hbX0 ⟨mP - 1, by wr_omega⟩))) + 1)

/-- The boundary `Y` of a planar family on `Ω_g`: on `Ω_g` turned as for `letterPlanarX`, the slice
from the restriction point of the last `Y` radial path to that of the first
(`planar_build_XY_segs`). -/
def letterPlanarY (rc : RingCropData T hR arcChoice hN g) {mP : ℕ} (hmP : 2 ≤ mP)
    (radX₀ radY₀ : Fin mP → Path) (bX0 bY0 : Fin mP → ℕ)
    (hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length)
    (hbY0 : ∀ i, bY0 i + 1 < (radY₀ i).verts.length) : List ℕ :=
  let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf ((radX₀ ⟨0, by wr_omega⟩).verts[bX0 ⟨0, by wr_omega⟩]'(
    Nat.lt_of_succ_lt (hbX0 ⟨0, by wr_omega⟩))))
  let yM_v := (radY₀ ⟨mP - 1, by wr_omega⟩).verts[bY0 ⟨mP - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt
    (hbY0 ⟨mP - 1, by wr_omega⟩))
  let y0_v := (radY₀ ⟨0, by wr_omega⟩).verts[bY0 ⟨0, by wr_omega⟩]'(Nat.lt_of_succ_lt
    (hbY0 ⟨0, by wr_omega⟩))
  (L_Ω.drop (L_Ω.idxOf yM_v)).take (L_Ω.idxOf y0_v - L_Ω.idxOf yM_v + 1)

/-- **The order of one planar family on `Ω_g`** (the output of `planar_build_XY_segs`).
Around the society the radial paths read `X`, the first gap, `Y` backwards, and the second gap.
Their contacts with the cycle `C_g` lie in disjoint intervals of the turned cycle in this order. On
`Ω_g` turned to start at the restriction point `x0` of the first `X` radial path, the restriction
points of the last `X`, the last `Y` and the first `Y` radial path come in this order. The
boundaries `X` and `Y` (`letterPlanarX`, `letterPlanarY`) are disjoint segments of the inner
society, in cyclic order, and hold the restriction points of their radial paths in order. -/
def LetterPlanarOrd (rc : RingCropData T hR arcChoice hN g) {mP g1 g2 : ℕ} (hmP : 2 ≤ mP)
    (radX₀ radY₀ : Fin mP → Path) (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (bX0 bY0 : Fin mP → ℕ) (hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length)
    (hbY0 : ∀ i, bY0 i + 1 < (radY₀ i).verts.length) : Prop :=
  let all : List Path :=
    List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
  let Cori_g := T.orientedVerts hR (hN.grounded g) (hN.avoids_center g)
  let x0_v := (radX₀ ⟨0, by wr_omega⟩).verts[bX0 ⟨0, by wr_omega⟩]'(Nat.lt_of_succ_lt
    (hbX0 ⟨0, by wr_omega⟩))
  let xM_v := (radX₀ ⟨mP - 1, by wr_omega⟩).verts[bX0 ⟨mP - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt
    (hbX0 ⟨mP - 1, by wr_omega⟩))
  let yM_v := (radY₀ ⟨mP - 1, by wr_omega⟩).verts[bY0 ⟨mP - 1, by wr_omega⟩]'(Nat.lt_of_succ_lt
    (hbY0 ⟨mP - 1, by wr_omega⟩))
  let y0_v := (radY₀ ⟨0, by wr_omega⟩).verts[bY0 ⟨0, by wr_omega⟩]'(Nat.lt_of_succ_lt
    (hbY0 ⟨0, by wr_omega⟩))
  let L_Ω := rc.Ω_g.rotate (rc.Ω_g.idxOf x0_v)
  let X_g := letterPlanarX rc hmP radX₀ bX0 hbX0
  let Y_g := letterPlanarY rc hmP radX₀ radY₀ bX0 bY0 hbX0 hbY0
  let xs0_Ω := List.ofFn fun i : Fin mP => (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i))
  let ys0_Ω := List.ofFn fun i : Fin mP => (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i))
  (∃ (rot_g : ℕ) (lo_g hi_g : Fin (mP + g1 + mP + g2) → ℕ),
    (∀ t₁ t₂ : Fin (mP + g1 + mP + g2), t₁ < t₂ → hi_g t₁ < lo_g t₂) ∧
    ∀ (t : Fin (mP + g1 + mP + g2)) (v : ℕ),
      (v ∈ (all[t.1]'(by simp [all]; wr_omega)).verts ∧ v ∈ (C g).verts) ↔
      ∃ q, lo_g t ≤ q ∧ q ≤ hi_g t ∧ ∃ hq : q < (Cori_g.rotate rot_g).length,
        (Cori_g.rotate rot_g)[q]'hq = v) ∧
  (L_Ω.idxOf xM_v < L_Ω.idxOf yM_v ∧ L_Ω.idxOf yM_v < L_Ω.idxOf y0_v ∧
    L_Ω.idxOf y0_v < L_Ω.length) ∧
  Wall.IsSegmentList rc.S_g.sites (X_g.map rc.vInv) ∧
  Wall.IsSegmentList rc.S_g.sites (Y_g.map rc.vInv) ∧
  Disjoint {v | v ∈ X_g.map rc.vInv} {v | v ∈ Y_g.map rc.vInv} ∧
  (X_g ++ Y_g).Sublist L_Ω ∧
  CyclicSublist (X_g.map rc.vInv ++ Y_g.map rc.vInv) rc.S_g.sites ∧
  xs0_Ω.Sublist X_g ∧
  ys0_Ω.reverse.Sublist Y_g

/-- **The order of one planar family exists** (`planar_build_XY_segs`). -/
theorem letterPlanarOrd_exists (T : TracedMap S R) (hS : S.IsValid) (hR : R.IsRendition S)
    (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool) (hs : 0 < s)
    (hN : T.IsNest hR C) (g : Fin s) (rc : RingCropData T hR arcChoice hN g) {mP g1 g2 : ℕ}
    (hmP : 2 ≤ mP) (radX₀ radY₀ : Fin mP → Path) (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hRadX₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX₀ i))
    (hRadY₀_orth : ∀ i : Fin mP, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY₀ i))
    (hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j))
    (hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j))
    (hAll_disj :
      let all : List Path :=
        List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path :=
        List.ofFn radX₀ ++ List.ofFn radG1 ++ (List.ofFn radY₀).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites)
    (bX0 bY0 : Fin mP → ℕ)
    (hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length)
    (hbY0 : ∀ i, bY0 i + 1 < (radY₀ i).verts.length)
    (hbX0_Ω : ∀ i, (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)) ∈ rc.Ω_g)
    (hbY0_Ω : ∀ i, (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)) ∈ rc.Ω_g) :
    LetterPlanarOrd rc hmP radX₀ radY₀ radG1 radG2 bX0 bY0 hbX0 hbY0 :=
  planar_build_XY_segs T hS hR hCyl arcChoice hs (by wr_omega) hmP hN g rc radX₀ radY₀ radG1 radG2
    hRadX₀_orth hRadY₀_orth hG1_orth hG2_orth hAll_disj hAll_cyc bX0 bY0 hbX0 hbY0 hbX0_Ω hbY0_Ω

/-- **The restricted paths of one planar family form an orthogonal planar transaction** of the inner
society, with boundaries `X` and `Y` (step 4 of `runPlanarStripExtract_full`). The paths `P_sub i`
are the middles of the paths of the family, pulled back to the inner society. Their ends are the
restriction points of their radial paths, which lie on the boundaries in order. They are disjoint,
since the paths of the family are. -/
theorem letterPlanar_tx (rc : RingCropData T hR arcChoice hN g) {L : ℕ} (hL_pos : 0 < L)
    {C_off : Fin L → Cycle} (hN_off : rc.T_g.IsNest rc.hR_g C_off) {mP : ℕ} (hmP : 0 < mP)
    (P_paths radX₀ radY₀ : Fin mP → Path) (bX0 bY0 : Fin mP → ℕ)
    (hbX0 : ∀ i, bX0 i + 1 < (radX₀ i).verts.length)
    (hbY0 : ∀ i, bY0 i + 1 < (radY₀ i).verts.length) (P_sub : Fin mP → Path)
    (hlen : ∀ i, bX0 i + bY0 i + 1 < (P_paths i).verts.length)
    (hpath : ∀ i, (P_sub i).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n}
      {e | e < rc.S_g.graph.m})
    (hinner : ∀ i, ∀ v ∈ (P_sub i).inner, v ∉ rc.S_g.sites)
    (hfirst : ∀ i, rc.emb.vEmb (P_sub i).first =
      (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i)))
    (hlast : ∀ i, rc.emb.vEmb (P_sub i).last =
      (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i)))
    (hpush : ∀ i, rc.emb.pushPath (P_sub i) =
      (P_paths i).subpath (bX0 i) ((P_paths i).verts.length - 1 - bY0 i))
    (hOTP : ∀ i, Wall.IsOrthogonalTransactionPath rc.T_g rc.hR_g rc.arcChoice_g hL_pos hN_off
      (P_sub i))
    (hP_disj : ∀ i j : Fin mP, i ≠ j →
      Disjoint {v | v ∈ (P_paths i).verts} {v | v ∈ (P_paths j).verts})
    {X_g Y_g : List ℕ} (hX_seg : Wall.IsSegmentList rc.S_g.sites (X_g.map rc.vInv))
    (hY_seg : Wall.IsSegmentList rc.S_g.sites (Y_g.map rc.vInv))
    (hXY_disj : Disjoint {v | v ∈ X_g.map rc.vInv} {v | v ∈ Y_g.map rc.vInv})
    (hXY_cyc : CyclicSublist (X_g.map rc.vInv ++ Y_g.map rc.vInv) rc.S_g.sites)
    (hxs : (List.ofFn fun i => (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i))).Sublist X_g)
    (hys : (List.ofFn fun i => (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i))).reverse.Sublist
      Y_g) :
    Wall.IsOrthogonalPlanarTransaction rc.T_g rc.hR_g rc.arcChoice_g hL_pos hN_off
        ⟨List.ofFn P_sub⟩ (X_g.map rc.vInv) (Y_g.map rc.vInv) ∧
      (∀ i : Fin (List.ofFn P_sub).length, (List.ofFn P_sub)[i].first ∈ X_g.map rc.vInv) ∧
      (∀ i : Fin (List.ofFn P_sub).length, (List.ofFn P_sub)[i].last ∈ Y_g.map rc.vInv) ∧
      (List.ofFn fun i : Fin (List.ofFn P_sub).length => (List.ofFn P_sub)[i].first).Sublist
        (X_g.map rc.vInv) := by
  classical
  let xs0_Ω : List ℕ :=
    List.ofFn fun i : Fin mP => (radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i))
  let ys0_Ω : List ℕ :=
    List.ofFn fun i : Fin mP => (radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i))
  have hPsub_ends : ∀ i : Fin mP,
      (P_sub i).first = rc.vInv ((radX₀ i).verts[bX0 i]'(Nat.lt_of_succ_lt (hbX0 i))) ∧
      (P_sub i).last = rc.vInv ((radY₀ i).verts[bY0 i]'(Nat.lt_of_succ_lt (hbY0 i))) := fun i => by
    have hp := hpath i
    have hf_lt : (P_sub i).first < rc.S_g.graph.n := hp.2.2.2.1 _ (by
      have hne := List.length_pos_of_ne_nil hp.1
      unfold Path.first
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hne]
      exact List.getElem_mem hne)
    have hl_lt : (P_sub i).last < rc.S_g.graph.n := hp.2.2.2.1 _ (by
      have hne : 0 < (P_sub i).verts.length := List.length_pos_of_ne_nil hp.1
      unfold Path.last
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (Nat.sub_lt hne Nat.zero_lt_one)]
      exact List.getElem_mem _)
    exact ⟨by rw [← rc.hv_left _ hf_lt, hfirst i], by rw [← rc.hv_left _ hl_lt, hlast i]⟩
  have hisSeg_of_list : ∀ {Ω S_l : List ℕ}, Wall.IsSegmentList Ω S_l →
      IsSegment Ω {v | v ∈ S_l} := by
    intro Ω S_l ⟨r, hr⟩
    refine ⟨r, S_l.length, by have := hr.length_le; simpa using this, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq]
    by_cases h0 : Ω.length = 0
    · have hΩ0 : Ω = [] := List.eq_nil_of_length_eq_zero h0
      subst hΩ0
      have hlen : S_l.length ≤ 0 := by have := hr.length_le; simpa using this
      have hS0 : S_l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hS0
      simp
    · have hpos : 0 < Ω.length := Nat.pos_of_ne_zero h0
      constructor
      · intro hv
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        refine ⟨j, hj, ?_⟩
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
        have hget : S_l[j]'hj = Ω[(j + r) % Ω.length]'(Nat.mod_lt _ hpos) := by
          simpa [List.getElem_rotate] using hr.getElem hj
        rw [hget]
        congr 1
        rw [Nat.add_comm]
      · rintro ⟨j, hj, rfl⟩
        rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
        have hget : S_l[j]'hj = Ω[(r + j) % Ω.length]'(Nat.mod_lt _ hpos) := by
          have h := hr.getElem hj
          rw [List.getElem_rotate, Nat.add_comm j r] at h
          exact h
        exact hget ▸ List.getElem_mem hj
  have hmem_P : ∀ (i : Fin mP) (u : ℕ), u ∈ (P_sub i).verts →
      rc.emb.vEmb u ∈ (P_paths i).verts := by
    intro i u hu
    have h1 : rc.emb.vEmb u ∈ (rc.emb.pushPath (P_sub i)).verts := List.mem_map_of_mem hu
    rw [hpush i] at h1
    have hlen1 := hlen i
    obtain ⟨q, _, _, hq, heq⟩ := (Path.mem_subpath_verts_iff (by wr_omega) (by wr_omega) _).mp h1
    exact heq ▸ List.getElem_mem hq
  have hPtx_isTx : (⟨List.ofFn P_sub⟩ : Transaction).IsTransaction rc.S_g := by
    refine ⟨fun q hq => ?_, fun a b hab u hu1 hu2 => ?_, {v | v ∈ X_g.map rc.vInv},
      {v | v ∈ Y_g.map rc.vInv}, hisSeg_of_list hX_seg, hisSeg_of_list hY_seg, hXY_disj,
      fun q hq => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      exact ⟨hpath i, hinner i⟩
    · have ha : a.1 < mP := by simpa using a.2
      have hb : b.1 < mP := by simpa using b.2
      have hne_ab : (⟨a.1, ha⟩ : Fin mP) ≠ ⟨b.1, hb⟩ := fun h =>
        hab (Fin.ext (congrArg (fun x : Fin mP => x.1) h))
      exact Set.disjoint_left.mp (hP_disj ⟨a.1, ha⟩ ⟨b.1, hb⟩ hne_ab)
        (hmem_P _ u (by simpa using hu1)) (hmem_P _ u (by simpa using hu2))
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      left
      constructor
      · exact (hxs.map rc.vInv).subset (by
          rw [(hPsub_ends i).1]
          exact List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩))
      · exact (hys.map rc.vInv).subset (by
          rw [(hPsub_ends i).2]
          exact List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  have hxs_eq : xs0_Ω.map rc.vInv = List.ofFn fun i : Fin mP => (P_sub i).first := by
    apply List.ext_getElem (by simp [xs0_Ω])
    intro k hk1 hk2
    simp only [xs0_Ω, List.getElem_map, List.getElem_ofFn]
    exact (hPsub_ends ⟨k, by simpa [xs0_Ω] using hk1⟩).1.symm
  refine ⟨⟨⟨hPtx_isTx, by simp only [List.length_ofFn]; exact hmP, hX_seg, hY_seg, hXY_disj,
      Or.inl hXY_cyc, xs0_Ω.map rc.vInv, ys0_Ω.map rc.vInv, by simp [xs0_Ω], by simp [ys0_Ω], ?_,
      hxs.map rc.vInv, by rw [← List.map_reverse]; exact hys.map rc.vInv⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    left
    simp only [Fin.getElem_fin, List.getElem_ofFn, xs0_Ω, ys0_Ω, List.getElem_map]
    exact hPsub_ends ⟨i.1, by simpa using i.2⟩
  · intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hOTP i
  · intro i
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    rw [(hPsub_ends _).1]
    exact (hxs.map rc.vInv).subset (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨_, rfl⟩))
  · intro i
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    rw [(hPsub_ends _).2]
    exact (hys.map rc.vInv).subset
      (List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨_, rfl⟩)))
  · have heq : (List.ofFn fun i : Fin (List.ofFn P_sub).length => (List.ofFn P_sub)[i].first) =
        xs0_Ω.map rc.vInv := by
      rw [hxs_eq]
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp
    rw [heq]
    exact hxs.map rc.vInv

end Order

end

end MinorDecomp

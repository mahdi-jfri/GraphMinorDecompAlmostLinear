module

public import MinorDecomp.Wall.CrosscapOrthTrans
public import MinorDecomp.Wall.CrossedBlocksBase
import MinorDecomp.Wall.CrossesClique
import MinorDecomp.Planar.Statement
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range

/-!
# Branch-set construction for crossed-grid minors in crosscap transactions (`CrosscapCrossedBlocksBase`)

Defines the branch sets `ccCbM0` of `crossedGrid c (2 * p)` inside `CrosscapOrthTransData` and
proves their basic properties: monotonicity, branch lookup, cycle adjacency, connectivity, and
vertex bounds. Both top (`y < p`) and bottom (`y ≥ p`) horizontal rows walk forward along
`ringCyc r` using slots `colTop x` and `w + colBot x`.
-/

namespace MinorDecomp

namespace Wall

public section

/-! ## Branch-set definitions for `crossedGrid c (2 * p)` on `CrosscapOrthTransData` -/

public abbrev ccCbContactList {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p c : ℕ}
    (colTop colBot : Fin (3 * c + 1) → Fin w)
    (rowRing : (y : ℕ) → y < 2 * p → Fin s)
    (y : ℕ) (hy : y < 2 * p) (x : Fin (3 * c + 1)) : List ℕ :=
  let r := rowRing y hy
  let ov := (D.ringCyc r).verts.rotate (D.rot r)
  if y < p then
    let q : Fin (2 * w) := ⟨(colTop x).1, by omega⟩
    cbSlice ov (D.cLo r q) (D.cHi r q) (by rw [List.length_rotate]; exact (D.hc_bounds r q).2)
  else
    let q : Fin (2 * w) := ⟨w + (colBot x).1, by omega⟩
    cbSlice ov (D.cLo r q) (D.cHi r q) (by rw [List.length_rotate]; exact (D.hc_bounds r q).2)

public abbrev ccCbHArcList {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p c : ℕ}
    (colTop colBot : Fin (3 * c + 1) → Fin w)
    (rowRing : (y : ℕ) → y < 2 * p → Fin s)
    (y : ℕ) (hy : y < 2 * p) (x : Fin (3 * c + 1)) : List ℕ :=
  if hx : x.1 + 1 < 3 * c + 1 then
    let r := rowRing y hy
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    if y < p then
      let q1 : Fin (2 * w) := ⟨(colTop x).1, by omega⟩
      let q2 : Fin (2 * w) := ⟨(colTop ⟨x.1 + 1, hx⟩).1, by omega⟩
      cbSlice ov (D.cHi r q1 + 1) (D.cLo r q2 - 1)
        (by rw [List.length_rotate]; have := (D.hc_bounds r q2).1; have := (D.hc_bounds r q2).2; omega)
    else
      let q1 : Fin (2 * w) := ⟨w + (colBot x).1, by omega⟩
      let q2 : Fin (2 * w) := ⟨w + (colBot ⟨x.1 + 1, hx⟩).1, by omega⟩
      cbSlice ov (D.cHi r q1 + 1) (D.cLo r q2 - 1)
        (by rw [List.length_rotate]; have := (D.hc_bounds r q2).1; have := (D.hc_bounds r q2).2; omega)
  else []

public abbrev ccCbVSegList {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hrp : r₀ + p < s)
    (colTop colBot : Fin (3 * c + 1) → Fin w)
    (y : ℕ) (_hy : y < 2 * p) (x : Fin (3 * c + 1)) : List ℕ :=
  if hy1 : y + 1 < p then
    let i := colTop x
    let rA : Fin s := ⟨r₀ + p - y, by omega⟩
    let rB : Fin s := ⟨r₀ + p - (y + 1), by omega⟩
    cbSlice (D.pO i).verts (D.xHi i rA + 1) (D.xLo i rB - 1)
      (by have := D.hxy_ord i rB; omega)
  else if hy2 : p ≤ y ∧ y + 1 < 2 * p then
    let i := colBot x
    let rA : Fin s := ⟨r₀ + 1 + (y - p), by omega⟩
    let rB : Fin s := ⟨r₀ + 1 + (y + 1 - p), by omega⟩
    cbSlice (D.pO i).verts (D.yHi i rA + 1) (D.yLo i rB - 1)
      (by have := D.hxy_ord i rB; omega)
  else []

public abbrev ccCbSeamList {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {c : ℕ} (r0 r1 : Fin s)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (X1 X2 : Fin c → List ℕ) (x : Fin (3 * c + 1)) : List ℕ :=
  if h0 : x.1 % 3 = 0 then
    let i := sep ⟨x.1 / 3, by omega⟩
    cbSlice (D.pO i).verts (D.xHi i r1 + 1) (D.yLo i r1 - 1)
      (by have := D.hxy_ord i r1; omega)
  else if h1 : x.1 % 3 = 1 then
    let k : Fin c := ⟨x.1 / 3, by omega⟩
    let topS := cbSlice (D.pO (topL k)).verts (D.xHi (topL k) r1 + 1) (D.xLo (topL k) r0 - 1)
      (by have := D.hxy_ord (topL k) r0; omega)
    let botS := cbSlice (D.pO (botR k)).verts (D.yHi (botR k) r0 + 1) (D.yLo (botR k) r1 - 1)
      (by have := D.hxy_ord (botR k) r1; omega)
    topS ++ X1 k ++ botS
  else
    let k : Fin c := ⟨x.1 / 3, by omega⟩
    let topS := cbSlice (D.pO (topR k)).verts (D.xHi (topR k) r1 + 1) (D.xLo (topR k) r0 - 1)
      (by have := D.hxy_ord (topR k) r0; omega)
    let botS := cbSlice (D.pO (botL k)).verts (D.yHi (botL k) r0 + 1) (D.yLo (botL k) r1 - 1)
      (by have := D.hxy_ord (botL k) r1; omega)
    topS ++ X2 k ++ botS

public abbrev ccCbBranch {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hrp : r₀ + p < s) (r0 r1 : Fin s)
    (colTop colBot : Fin (3 * c + 1) → Fin w)
    (rowRing : (y : ℕ) → y < 2 * p → Fin s)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (X1 X2 : Fin c → List ℕ) (y : ℕ) (hy : y < 2 * p) (x : Fin (3 * c + 1)) : List ℕ :=
  ccCbContactList D colTop colBot rowRing y hy x ++
  ccCbHArcList D colTop colBot rowRing y hy x ++
  ccCbVSegList D hrp colTop colBot y hy x ++
  (if y = p - 1 then ccCbSeamList D r0 r1 sep topL topR botL botR X1 X2 x else [])

public abbrev ccCbM0 {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hrp : r₀ + p < s) (r0 r1 : Fin s)
    (colTop colBot : Fin (3 * c + 1) → Fin w)
    (rowRing : (y : ℕ) → y < 2 * p → Fin s)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (X1 X2 : Fin c → List ℕ) : MinorModel :=
  let W := 3 * c + 1
  { branch := (List.range (2 * p * W)).map fun u =>
      if hu : u < 2 * p * W then
        ccCbBranch D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2 (u / W)
          (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu))
          ⟨u % W, Nat.mod_lt _ (by omega)⟩
      else []
    edge := [] }

theorem ccCbM0_basics {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (_hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hp : 1 ≤ p) (hrp : r₀ + p < s) (hc : 1 ≤ c)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (hord_top : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < topL k ∧ topL k < topR k ∧ topR k < sep ⟨k.1 + 1, by omega⟩)
    (hord_bot : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < botL k ∧ botL k < botR k ∧ botR k < sep ⟨k.1 + 1, by omega⟩)
    (X1 X2 : Fin c → List ℕ)
    (_hX1_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X1 k) ∧ ∀ v ∈ X1 k, v < S.graph.n)
    (_hX2_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X2 k) ∧ ∀ v ∈ X2 k, v < S.graph.n)
    (_hX1_CI : ∀ k : Fin c, ∀ v ∈ X1 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (_hX2_CI : ∀ k : Fin c, ∀ v ∈ X2 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (_hX1_ends : ∀ k : Fin c,
      (X1 k).head? = some ((D.pO (topL k)).verts[D.xLo (topL k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topL k) ⟨r₀, by omega⟩; omega)) ∧
      (X1 k).getLast? = some ((D.pO (botR k)).verts[D.yHi (botR k) ⟨r₀, by omega⟩]'(D.hxy_ord (botR k) ⟨r₀, by omega⟩).2.2.2.2))
    (_hX2_ends : ∀ k : Fin c,
      (X2 k).head? = some ((D.pO (topR k)).verts[D.xLo (topR k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topR k) ⟨r₀, by omega⟩; omega)) ∧
      (X2 k).getLast? = some ((D.pO (botL k)).verts[D.yHi (botL k) ⟨r₀, by omega⟩]'(D.hxy_ord (botL k) ⟨r₀, by omega⟩).2.2.2.2))
    (_hX_disj_self : ∀ k : Fin c, ∀ v ∈ X1 k, v ∉ X2 k)
    (_hX_disj_blk : ∀ k₁ k₂ : Fin c, k₁ ≠ k₂ → ∀ v, (v ∈ X1 k₁ ∨ v ∈ X2 k₁) → v ∉ X1 k₂ ∧ v ∉ X2 k₂)
    (_hX_disj_sep : ∀ (k : Fin c) (j : Fin (c + 1)) (v : ℕ),
      (v ∈ X1 k ∨ v ∈ X2 k) → v ∉ (D.pO (sep j)).verts) :
    let W := 3 * c + 1
    let r0 : Fin s := ⟨r₀, by omega⟩
    let r1 : Fin s := ⟨r₀ + 1, by omega⟩
    let colTop : Fin W → Fin w := cbColTop sep topL topR
    let colBot : Fin W → Fin w := cbColBot sep botL botR
    let rowRing : (y : ℕ) → y < 2 * p → Fin s := cbRowRing hrp
    let contactList := ccCbContactList D colTop colBot rowRing
    let branch := ccCbBranch D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2
    let M0 := ccCbM0 D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2
    StrictMono sep ∧
    StrictMono colTop ∧
    StrictMono colBot ∧
    (∀ r : Fin s, 2 ≤ (D.ringCyc r).verts.length) ∧
    (∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W), M0.branchSet (crossedGridVertex c y x.1) = {v | v ∈ branch y hy x}) ∧
    (∀ (r : Fin s) (t : ℕ) (ht : t + 1 < (D.ringCyc r).verts.length),
      S.graph.adj.Adj (((D.ringCyc r).verts.rotate (D.rot r))[t]'(by rw [List.length_rotate]; omega))
        (((D.ringCyc r).verts.rotate (D.rot r))[t + 1]'(by rw [List.length_rotate]; omega))) ∧
    (∀ (y : ℕ) (hy : y < 2 * p) (_hyp : y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colTop x)).verts.length),
      D.xLo (colTop x) (rowRing y hy) ≤ k → k ≤ D.xHi (colTop x) (rowRing y hy) →
      (D.pO (colTop x)).verts[k]'hk ∈ contactList y hy x) ∧
    (∀ (y : ℕ) (hy : y < 2 * p) (_hyp : ¬ y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colBot x)).verts.length),
      D.yLo (colBot x) (rowRing y hy) ≤ k → k ≤ D.yHi (colBot x) (rowRing y hy) →
      (D.pO (colBot x)).verts[k]'hk ∈ contactList y hy x) := by
  intro W r0 r1 colTop colBot rowRing contactList branch M0
  have hsep_sm : StrictMono sep := by
    have hstep : ∀ j (hj : j + 1 < c + 1), sep ⟨j, by omega⟩ < sep ⟨j + 1, hj⟩ := fun j hj => by
      have h := hord_top ⟨j, by omega⟩
      exact lt_trans h.1 (lt_trans h.2.1 h.2.2)
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
    have haux : ∀ d (hb : a.1 + 1 + d < c + 1), sep a < sep ⟨a.1 + 1 + d, hb⟩ := by
      intro d
      induction d with
      | zero => intro hb; exact hstep a.1 hb
      | succ d ih => intro hb; exact lt_trans (ih (by omega)) (hstep (a.1 + 1 + d) hb)
    have hbeq : b = ⟨a.1 + 1 + d, by have := b.2; omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hbeq]; exact haux d (by have := b.2; omega)
  have hcolTop_sm : StrictMono colTop := by
    intro a b hab
    have ha_lt : a.1 < b.1 := hab
    by_cases hq : a.1 / 3 = b.1 / 3
    · have hlt_m : a.1 % 3 < b.1 % 3 := by omega
      have hqa : a.1 / 3 < c := by have := a.2; have := b.2; omega
      have h1 := hord_top ⟨a.1 / 3, hqa⟩
      have heq_q : (⟨b.1 / 3, by have := b.2; omega⟩ : Fin c) = ⟨a.1 / 3, hqa⟩ := Fin.ext hq.symm
      dsimp only [colTop, cbColTop]
      by_cases ha0 : a.1 % 3 = 0
      · rw [dite_eq_left ha0, dite_eq_right (by omega : b.1 % 3 ≠ 0)]
        by_cases hb1 : b.1 % 3 = 1
        · rw [dite_eq_left hb1, heq_q]; exact h1.1
        · rw [dite_eq_right hb1, heq_q]; exact lt_trans h1.1 h1.2.1
      · have ha1 : a.1 % 3 = 1 := by omega
        rw [dite_eq_right ha0, dite_eq_left ha1, dite_eq_right (by omega : b.1 % 3 ≠ 0),
            dite_eq_right (by omega : b.1 % 3 ≠ 1), heq_q]
        exact h1.2.1
    · have hql : a.1 / 3 < b.1 / 3 := by omega
      have hle_a : colTop a < sep ⟨a.1 / 3 + 1, by omega⟩ := by
        dsimp only [colTop, cbColTop]; split_ifs with ha0 ha1
        · exact hsep_sm (Fin.mk_lt_mk.mpr (by omega))
        · exact lt_trans (hord_top ⟨a.1 / 3, by omega⟩).2.1 (hord_top ⟨a.1 / 3, by omega⟩).2.2
        · exact (hord_top ⟨a.1 / 3, by omega⟩).2.2
      have hle_sep : sep ⟨a.1 / 3 + 1, by omega⟩ ≤ sep ⟨b.1 / 3, by omega⟩ := by
        by_cases heq : a.1 / 3 + 1 = b.1 / 3
        · exact le_of_eq (congrArg sep (Fin.ext heq))
        · exact le_of_lt (hsep_sm (Fin.mk_lt_mk.mpr (by omega)))
      have hle_b : sep ⟨b.1 / 3, by omega⟩ ≤ colTop b := by
        dsimp only [colTop, cbColTop]; split_ifs with hb0 hb1
        · exact le_rfl
        · exact le_of_lt (hord_top ⟨b.1 / 3, by omega⟩).1
        · exact le_of_lt (lt_trans (hord_top ⟨b.1 / 3, by omega⟩).1 (hord_top ⟨b.1 / 3, by omega⟩).2.1)
      exact lt_of_lt_of_le (lt_of_lt_of_le hle_a hle_sep) hle_b
  have hcolBot_sm : StrictMono colBot := by
    intro a b hab
    have ha_lt : a.1 < b.1 := hab
    by_cases hq : a.1 / 3 = b.1 / 3
    · have hlt_m : a.1 % 3 < b.1 % 3 := by omega
      have hqa : a.1 / 3 < c := by have := a.2; have := b.2; omega
      have h1 := hord_bot ⟨a.1 / 3, hqa⟩
      have heq_q : (⟨b.1 / 3, by have := b.2; omega⟩ : Fin c) = ⟨a.1 / 3, hqa⟩ := Fin.ext hq.symm
      dsimp only [colBot, cbColBot]
      by_cases ha0 : a.1 % 3 = 0
      · rw [dite_eq_left ha0, dite_eq_right (by omega : b.1 % 3 ≠ 0)]
        by_cases hb1 : b.1 % 3 = 1
        · rw [dite_eq_left hb1, heq_q]; exact h1.1
        · rw [dite_eq_right hb1, heq_q]; exact lt_trans h1.1 h1.2.1
      · have ha1 : a.1 % 3 = 1 := by omega
        rw [dite_eq_right ha0, dite_eq_left ha1, dite_eq_right (by omega : b.1 % 3 ≠ 0),
            dite_eq_right (by omega : b.1 % 3 ≠ 1), heq_q]
        exact h1.2.1
    · have hql : a.1 / 3 < b.1 / 3 := by omega
      have hle_a : colBot a < sep ⟨a.1 / 3 + 1, by omega⟩ := by
        dsimp only [colBot, cbColBot]; split_ifs with ha0 ha1
        · exact hsep_sm (Fin.mk_lt_mk.mpr (by omega))
        · exact lt_trans (hord_bot ⟨a.1 / 3, by omega⟩).2.1 (hord_bot ⟨a.1 / 3, by omega⟩).2.2
        · exact (hord_bot ⟨a.1 / 3, by omega⟩).2.2
      have hle_sep : sep ⟨a.1 / 3 + 1, by omega⟩ ≤ sep ⟨b.1 / 3, by omega⟩ := by
        by_cases heq : a.1 / 3 + 1 = b.1 / 3
        · exact le_of_eq (congrArg sep (Fin.ext heq))
        · exact le_of_lt (hsep_sm (Fin.mk_lt_mk.mpr (by omega)))
      have hle_b : sep ⟨b.1 / 3, by omega⟩ ≤ colBot b := by
        dsimp only [colBot, cbColBot]; split_ifs with hb0 hb1
        · exact le_rfl
        · exact le_of_lt (hord_bot ⟨b.1 / 3, by omega⟩).1
        · exact le_of_lt (lt_trans (hord_bot ⟨b.1 / 3, by omega⟩).1 (hord_bot ⟨b.1 / 3, by omega⟩).2.1)
      exact lt_of_lt_of_le (lt_of_lt_of_le hle_a hle_sep) hle_b
  have hL2 : ∀ r : Fin s, 2 ≤ (D.ringCyc r).verts.length := by
    intro r
    have h0 := D.hc_bounds r ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  have hM_branch : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W),
      M0.branchSet (crossedGridVertex c y x.1) = {v | v ∈ branch y hy x} := by
    intro y hy x
    have hlt : crossedGridVertex c y x.1 < 2 * p * W := gridVertex_lt hy x.2
    have hx_lt : x.1 < W := x.2
    have hdiv : crossedGridVertex c y x.1 / W = y := by
      unfold crossedGridVertex gridVertex
      have hWpos : 0 < W := by dsimp [W]; omega
      dsimp only [W] at hx_lt hWpos ⊢
      rw [Nat.mul_comm y (3 * c + 1), Nat.mul_add_div hWpos, Nat.div_eq_of_lt hx_lt, Nat.add_zero]
    have hmod : crossedGridVertex c y x.1 % W = x.1 := by
      unfold crossedGridVertex gridVertex
      dsimp only [W] at hx_lt ⊢
      rw [Nat.mul_comm y (3 * c + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hx_lt]
    ext v
    have hlt_b : crossedGridVertex c y x.1 < M0.branch.length := by dsimp only [M0, ccCbM0]; rw [List.length_map, List.length_range]; exact hlt
    simp only [MinorModel.branchSet, List.getD_eq_getElem M0.branch [] (n := crossedGridVertex c y x.1) hlt_b]
    dsimp only [M0, ccCbM0]; rw [List.getElem_map, List.getElem_range, dite_eq_left hlt]
    have hfin : (⟨crossedGridVertex c y x.1 % W, Nat.mod_lt _ (by dsimp [W]; omega)⟩ : Fin W) = x :=
      Fin.ext hmod
    have hcong : ∀ {y₁ y₂ : ℕ} (h : y₁ = y₂) (h1 : y₁ < 2 * p) (h2 : y₂ < 2 * p) {x₁ x₂ : Fin W} (hx : x₁ = x₂),
        branch y₁ h1 x₁ = branch y₂ h2 x₂ := by rintro _ _ rfl _ _ _ _ rfl; rfl
    exact iff_of_eq (congrArg (fun l : List ℕ => v ∈ l) (hcong hdiv (by rw [hdiv]; exact hy) hy hfin))
  have hov_adj : ∀ (r : Fin s) (t : ℕ) (ht : t + 1 < (D.ringCyc r).verts.length),
      S.graph.adj.Adj (((D.ringCyc r).verts.rotate (D.rot r))[t]'(by rw [List.length_rotate]; omega))
        (((D.ringCyc r).verts.rotate (D.rot r))[t + 1]'(by rw [List.length_rotate]; omega)) := by
    intro r t ht
    have h1 := cycle_adj_rot' (D.hringCyc_isCycle r) (hL2 r) (D.rot r) t
    dsimp only at h1
    have ht1 : t % (D.ringCyc r).verts.length = t := Nat.mod_eq_of_lt (by omega)
    have ht2 : (t + 1) % (D.ringCyc r).verts.length = t + 1 := Nat.mod_eq_of_lt ht
    simpa only [ht1, ht2] using h1
  have hmem_contact_X : ∀ (y : ℕ) (hy : y < 2 * p) (hyp : y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colTop x)).verts.length),
      D.xLo (colTop x) (rowRing y hy) ≤ k → k ≤ D.xHi (colTop x) (rowRing y hy) →
      (D.pO (colTop x)).verts[k]'hk ∈ contactList y hy x := by
    intro y hy hyp x k hk h1 h2
    dsimp only [contactList, ccCbContactList]; rw [ite_eq_left hyp]
    obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_X (rowRing y hy) (colTop x) _).mp ⟨k, h1, h2, hk, rfl⟩
    exact (mem_cbSlice_iff _ _).mpr ⟨t, ht1, ht2, htlt, heq⟩
  have hmem_contact_Y : ∀ (y : ℕ) (hy : y < 2 * p) (hyp : ¬ y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colBot x)).verts.length),
      D.yLo (colBot x) (rowRing y hy) ≤ k → k ≤ D.yHi (colBot x) (rowRing y hy) →
      (D.pO (colBot x)).verts[k]'hk ∈ contactList y hy x := by
    intro y hy hyp x k hk h1 h2
    dsimp only [contactList, ccCbContactList]; rw [ite_eq_right hyp]
    obtain ⟨t, ht1, ht2, htlt, heq⟩ := (D.hc_mem_Y (rowRing y hy) (colBot x) _).mp ⟨k, h1, h2, hk, rfl⟩
    exact (mem_cbSlice_iff _ _).mpr ⟨t, ht1, ht2, htlt, heq⟩
  exact ⟨hsep_sm, hcolTop_sm, hcolBot_sm, hL2, hM_branch, hov_adj, hmem_contact_X, hmem_contact_Y⟩

theorem ccCbM0_conn_lt {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hp : 1 ≤ p) (hrp : r₀ + p < s) (hc : 1 ≤ c)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (hord_top : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < topL k ∧ topL k < topR k ∧ topR k < sep ⟨k.1 + 1, by omega⟩)
    (hord_bot : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < botL k ∧ botL k < botR k ∧ botR k < sep ⟨k.1 + 1, by omega⟩)
    (X1 X2 : Fin c → List ℕ)
    (hX1_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X1 k) ∧ ∀ v ∈ X1 k, v < S.graph.n)
    (hX2_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X2 k) ∧ ∀ v ∈ X2 k, v < S.graph.n)
    (hX1_CI : ∀ k : Fin c, ∀ v ∈ X1 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (hX2_CI : ∀ k : Fin c, ∀ v ∈ X2 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (hX1_ends : ∀ k : Fin c,
      (X1 k).head? = some ((D.pO (topL k)).verts[D.xLo (topL k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topL k) ⟨r₀, by omega⟩; omega)) ∧
      (X1 k).getLast? = some ((D.pO (botR k)).verts[D.yHi (botR k) ⟨r₀, by omega⟩]'(D.hxy_ord (botR k) ⟨r₀, by omega⟩).2.2.2.2))
    (hX2_ends : ∀ k : Fin c,
      (X2 k).head? = some ((D.pO (topR k)).verts[D.xLo (topR k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topR k) ⟨r₀, by omega⟩; omega)) ∧
      (X2 k).getLast? = some ((D.pO (botL k)).verts[D.yHi (botL k) ⟨r₀, by omega⟩]'(D.hxy_ord (botL k) ⟨r₀, by omega⟩).2.2.2.2))
    (hX_disj_self : ∀ k : Fin c, ∀ v ∈ X1 k, v ∉ X2 k)
    (hX_disj_blk : ∀ k₁ k₂ : Fin c, k₁ ≠ k₂ → ∀ v, (v ∈ X1 k₁ ∨ v ∈ X2 k₁) → v ∉ X1 k₂ ∧ v ∉ X2 k₂)
    (hX_disj_sep : ∀ (k : Fin c) (j : Fin (c + 1)) (v : ℕ),
      (v ∈ X1 k ∨ v ∈ X2 k) → v ∉ (D.pO (sep j)).verts) :
    let W := 3 * c + 1
    let r0 : Fin s := ⟨r₀, by omega⟩
    let r1 : Fin s := ⟨r₀ + 1, by omega⟩
    let colTop : Fin W → Fin w := cbColTop sep topL topR
    let colBot : Fin W → Fin w := cbColBot sep botL botR
    let rowRing : (y : ℕ) → y < 2 * p → Fin s := cbRowRing hrp
    let branch := ccCbBranch D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2
    (∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W), S.graph.IsConnectedSet {v | v ∈ branch y hy x}) ∧
    (∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ), v ∈ branch y hy x → v < S.graph.n) := by
  intro W r0 r1 colTop colBot rowRing branch
  let contactList := ccCbContactList D colTop colBot rowRing
  let hArcList := ccCbHArcList D colTop colBot rowRing
  let vSegList := ccCbVSegList D hrp colTop colBot
  let seamList := ccCbSeamList D r0 r1 sep topL topR botL botR X1 X2
  let M0 := ccCbM0 D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2
  let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
  obtain ⟨hsep_sm, hcolTop_sm, hcolBot_sm, hL2, hM_branch, hov_adj, hmem_contact_X, hmem_contact_Y⟩ :=
    ccCbM0_basics hCyl D hp hrp hc sep topL topR botL botR hord_top hord_bot X1 X2
      hX1_p hX2_p hX1_CI hX2_CI hX1_ends hX2_ends hX_disj_self hX_disj_blk hX_disj_sep
  change StrictMono colTop at hcolTop_sm
  change StrictMono colBot at hcolBot_sm
  change ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W), M0.branchSet (crossedGridVertex c y x.1) = {v | v ∈ branch y hy x} at hM_branch
  change ∀ (y : ℕ) (hy : y < 2 * p) (_hyp : y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colTop x)).verts.length),
    D.xLo (colTop x) (rowRing y hy) ≤ k → k ≤ D.xHi (colTop x) (rowRing y hy) →
    (D.pO (colTop x)).verts[k]'hk ∈ contactList y hy x at hmem_contact_X
  change ∀ (y : ℕ) (hy : y < 2 * p) (_hyp : ¬ y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colBot x)).verts.length),
    D.yLo (colBot x) (rowRing y hy) ≤ k → k ≤ D.yHi (colBot x) (rowRing y hy) →
    (D.pO (colBot x)).verts[k]'hk ∈ contactList y hy x at hmem_contact_Y
  have hcontact_mem_C : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ),
      v ∈ contactList y hy x → v ∈ (C (rowRing y hy)).verts := by
    intro y hy x v hv
    dsimp only [contactList, ccCbContactList] at hv
    split_ifs at hv <;>
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨t, _, _, ht, rfl⟩
      exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem ht))
  have hhArc_mem_C : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ),
      v ∈ hArcList y hy x → v ∈ (C (rowRing y hy)).verts := by
    intro y hy x v hv
    dsimp only [hArcList, ccCbHArcList] at hv
    split_ifs at hv
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨t, _, _, ht, rfl⟩
      exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem ht))
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨t, _, _, ht, rfl⟩
      exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem ht))
    · simp at hv
  have hvSeg_not_ring : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ),
      v ∈ vSegList y hy x →
      (∀ (r : Fin s), v ∉ (C r).verts) ∧
      v ∉ CI0.verts ∧
      (y < p → y + 1 < p ∧ v ∈ (D.pO (colTop x)).verts ∧
        ∃ k, D.xHi (colTop x) ⟨r₀ + p - y, by omega⟩ < k ∧
             k < D.xLo (colTop x) ⟨r₀ + p - (y + 1), by omega⟩ ∧
             ∃ hk : k < (D.pO (colTop x)).verts.length, (D.pO (colTop x)).verts[k]'hk = v) ∧
      (p ≤ y → ∃ hy2 : y + 1 < 2 * p, v ∈ (D.pO (colBot x)).verts ∧
        ∃ k, D.yHi (colBot x) ⟨r₀ + 1 + (y - p), by omega⟩ < k ∧
             k < D.yLo (colBot x) ⟨r₀ + 1 + (y + 1 - p), by omega⟩ ∧
             ∃ hk : k < (D.pO (colBot x)).verts.length, (D.pO (colBot x)).verts[k]'hk = v) := by
    intro y hy x v hv
    dsimp only [vSegList, ccCbVSegList] at hv
    split_ifs at hv with hy1 hy2
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨k, hk1, hk2, hklt, rfl⟩
      have h0B : r0 < (⟨r₀ + p - (y + 1), by omega⟩ : Fin s) := Fin.mk_lt_mk.mpr (by omega)
      have hord0B := D.hxy_ring_ord (colTop x) h0B
      have hoB := D.hxy_ord (colTop x) ⟨r₀ + p - (y + 1), by omega⟩
      have hoA := D.hxy_ord (colTop x) ⟨r₀ + p - y, by omega⟩
      have hnotC : ∀ r : Fin s, (D.pO (colTop x)).verts[k]'hklt ∉ (C r).verts := by
        intro r hmem
        rcases (D.hxy_mem_C (colTop x) r k hklt).mp hmem with ⟨hl, hh⟩ | ⟨hl, hh⟩
        · by_cases hr1 : r ≤ ⟨r₀ + p - (y + 1), by omega⟩
          · by_cases heq : r = ⟨r₀ + p - (y + 1), by omega⟩
            · rw [heq] at hl hh; omega
            · have := (D.hxy_ring_ord (colTop x) (lt_of_le_of_ne hr1 heq)).1; omega
          · have hge : (⟨r₀ + p - y, by omega⟩ : Fin s) ≤ r := Fin.mk_le_mk.mpr (by
              have hnotle : ¬ (r.1 ≤ r₀ + p - (y + 1)) := hr1; omega)
            by_cases heq : r = ⟨r₀ + p - y, by omega⟩
            · rw [heq] at hl hh; omega
            · have := (D.hxy_ring_ord (colTop x) (lt_of_le_of_ne hge (Ne.symm heq))).1; omega
        · have := D.hxy_ord (colTop x) r; omega
      have hnotCI0 : (D.pO (colTop x)).verts[k]'hklt ∉ CI0.verts :=
        D.hxy_not_inner (colTop x) r0 k hklt (Or.inl (by omega))
      exact ⟨hnotC, hnotCI0, fun _ => ⟨hy1, List.getElem_mem hklt, k, by omega, by omega, hklt, rfl⟩, fun h => by omega⟩
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨k, hk1, hk2, hklt, rfl⟩
      have h0A : r0 < (⟨r₀ + 1 + (y - p), by omega⟩ : Fin s) := Fin.mk_lt_mk.mpr (by omega)
      have hord0A := D.hxy_ring_ord (colBot x) h0A
      have hoA := D.hxy_ord (colBot x) ⟨r₀ + 1 + (y - p), by omega⟩
      have hoB := D.hxy_ord (colBot x) ⟨r₀ + 1 + (y + 1 - p), by omega⟩
      have hnotC : ∀ r : Fin s, (D.pO (colBot x)).verts[k]'hklt ∉ (C r).verts := by
        intro r hmem
        rcases (D.hxy_mem_C (colBot x) r k hklt).mp hmem with ⟨hl, hh⟩ | ⟨hl, hh⟩
        · have := D.hxy_ord (colBot x) r; omega
        · by_cases hr1 : r ≤ ⟨r₀ + 1 + (y - p), by omega⟩
          · by_cases heq : r = ⟨r₀ + 1 + (y - p), by omega⟩
            · rw [heq] at hl hh; omega
            · have := (D.hxy_ring_ord (colBot x) (lt_of_le_of_ne hr1 heq)).2; omega
          · have hge : (⟨r₀ + 1 + (y + 1 - p), by omega⟩ : Fin s) ≤ r := Fin.mk_le_mk.mpr (by
              have hnotle : ¬ (r.1 ≤ r₀ + 1 + (y - p)) := hr1; omega)
            by_cases heq : r = ⟨r₀ + 1 + (y + 1 - p), by omega⟩
            · rw [heq] at hl hh; omega
            · have := (D.hxy_ring_ord (colBot x) (lt_of_le_of_ne hge (Ne.symm heq))).2; omega
      have hnotCI0 : (D.pO (colBot x)).verts[k]'hklt ∉ CI0.verts :=
        D.hxy_not_inner (colBot x) r0 k hklt (Or.inr (by omega))
      exact ⟨hnotC, hnotCI0, fun h => by omega, fun _ => ⟨hy2.2, List.getElem_mem hklt, k, by omega, by omega, hklt, rfl⟩⟩
    · simp at hv
  have hbranch_conn : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W),
      S.graph.IsConnectedSet {v | v ∈ branch y hy x} := by
    intro y hy x
    let r := rowRing y hy
    have hC_conn : S.graph.IsConnectedSet {v | v ∈ contactList y hy x} := by
      dsimp only [contactList, ccCbContactList]
      split_ifs with hyp
      · exact cbSlice_connected (D.hc_bounds r _).1 (by rw [List.length_rotate]; exact (D.hc_bounds r _).2)
          fun t _ ht => hov_adj r t (by have := (D.hc_bounds r ⟨(colTop x).1, by omega⟩).2; omega)
      · exact cbSlice_connected (D.hc_bounds r _).1 (by rw [List.length_rotate]; exact (D.hc_bounds r _).2)
          fun t _ ht => hov_adj r t (by have := (D.hc_bounds r ⟨w + (colBot x).1, by omega⟩).2; omega)
    have hCH_conn : S.graph.IsConnectedSet {v | v ∈ contactList y hy x ++ hArcList y hy x} := by
      refine isConnectedSet_append_opt hC_conn fun hne => ?_
      dsimp only [hArcList, ccCbHArcList] at hne ⊢
      split_ifs at hne ⊢ with hx hyp
      · have hle := (cbSlice_ne_nil_iff _).mp hne
        have hlt2 := D.hc_bounds r ⟨(colTop ⟨x.1 + 1, hx⟩).1, by omega⟩
        have h12 := D.hc_bounds r ⟨(colTop x).1, by omega⟩
        have hs12 := D.hc_strict r (show (⟨(colTop x).1, by omega⟩ : Fin (2 * w)) < ⟨(colTop ⟨x.1 + 1, hx⟩).1, by omega⟩ from
          Fin.mk_lt_mk.mpr (hcolTop_sm (Fin.mk_lt_mk.mpr (by omega))))
        dsimp only [r] at hlt2 h12 hs12
        refine ⟨cbSlice_connected hle _ fun t _ ht => hov_adj r t (by dsimp only [r]; omega),
          _, ?_, _, ?_, hov_adj r (D.cHi r ⟨(colTop x).1, by omega⟩) (by dsimp only [r]; omega)⟩
        · dsimp only [contactList, ccCbContactList]; rw [ite_eq_left hyp]
          exact (mem_cbSlice_iff _ _).mpr ⟨_, h12.1, le_rfl, by rw [List.length_rotate]; exact h12.2, rfl⟩
        · exact (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by rw [List.length_rotate]; omega, rfl⟩
      · have hle := (cbSlice_ne_nil_iff _).mp hne
        have hlt2 := D.hc_bounds r ⟨w + (colBot ⟨x.1 + 1, hx⟩).1, by omega⟩
        have h12 := D.hc_bounds r ⟨w + (colBot x).1, by omega⟩
        have hs12 := D.hc_strict r (show (⟨w + (colBot x).1, by omega⟩ : Fin (2 * w)) <
            ⟨w + (colBot ⟨x.1 + 1, hx⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by have := hcolBot_sm (show x < ⟨x.1 + 1, hx⟩ from Fin.mk_lt_mk.mpr (by omega)); omega))
        dsimp only [r] at hlt2 h12 hs12
        refine ⟨cbSlice_connected hle _ fun t _ ht => hov_adj r t (by dsimp only [r]; omega),
          _, ?_, _, ?_, hov_adj r (D.cHi r ⟨w + (colBot x).1, by omega⟩) (by dsimp only [r]; omega)⟩
        · dsimp only [contactList, ccCbContactList]; rw [ite_eq_right hyp]
          exact (mem_cbSlice_iff _ _).mpr ⟨_, h12.1, le_rfl, by rw [List.length_rotate]; exact h12.2, rfl⟩
        · exact (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by rw [List.length_rotate]; omega, rfl⟩
      · exact (hne rfl).elim
    have hCHV_conn : S.graph.IsConnectedSet {v | v ∈ (contactList y hy x ++ hArcList y hy x) ++ vSegList y hy x} := by
      refine isConnectedSet_append_opt hCH_conn fun hne => ?_
      dsimp only [vSegList, ccCbVSegList] at hne ⊢
      split_ifs at hne ⊢ with hy1 hy2
      · have hle := (cbSlice_ne_nil_iff _).mp hne
        let i := colTop x
        let rA : Fin s := ⟨r₀ + p - y, by omega⟩
        let rB : Fin s := ⟨r₀ + p - (y + 1), by omega⟩
        have hoA := D.hxy_ord i rA; have hoB := D.hxy_ord i rB
        have hrr : rowRing y hy = rA := by dsimp [rowRing, cbRowRing, rA]; rw [ite_eq_left (by omega)]
        dsimp only [i, rA, rB] at hoA hoB
        refine ⟨cbSlice_connected hle _ fun k _ hk => path_adj_step (D.hpO_path i).1 k (by dsimp only [i]; omega),
          _, List.mem_append_left _ (hmem_contact_X y hy (by omega) x (D.xHi i rA) (by dsimp only [i, rA]; omega)
            (by rw [hrr]; exact (D.hxy_ord i rA).1) (by rw [hrr])),
          _, (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by omega, rfl⟩,
          path_adj_step (D.hpO_path i).1 (D.xHi i rA) (by dsimp only [i, rA]; omega)⟩
      · have hle := (cbSlice_ne_nil_iff _).mp hne
        let i := colBot x
        let rA : Fin s := ⟨r₀ + 1 + (y - p), by omega⟩
        let rB : Fin s := ⟨r₀ + 1 + (y + 1 - p), by omega⟩
        have hoA := D.hxy_ord i rA; have hoB := D.hxy_ord i rB
        have hrr : rowRing y hy = rA := by dsimp [rowRing, cbRowRing, rA]; rw [ite_eq_right (by omega)]
        dsimp only [i, rA, rB] at hoA hoB
        refine ⟨cbSlice_connected hle _ fun k _ hk => path_adj_step (D.hpO_path i).1 k (by dsimp only [i]; omega),
          _, List.mem_append_left _ (hmem_contact_Y y hy (by omega) x (D.yHi i rA) (by dsimp only [i, rA]; omega)
            (by rw [hrr]; exact (D.hxy_ord i rA).2.2.2.1) (by rw [hrr])),
          _, (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by omega, rfl⟩,
          path_adj_step (D.hpO_path i).1 (D.yHi i rA) (by dsimp only [i, rA]; omega)⟩
      · exact (hne rfl).elim
    refine isConnectedSet_append_opt hCHV_conn fun hne => ?_
    split_ifs at hne ⊢ with hyp1
    · have hrr : rowRing y hy = r1 := by
        dsimp only [rowRing, cbRowRing]; rw [ite_eq_left (by omega)]; exact Fin.ext (by dsimp only [r1]; omega)
      dsimp only [seamList, ccCbSeamList] at hne ⊢
      split_ifs at hne ⊢ with h0 h1
      · let i := sep ⟨x.1 / 3, by omega⟩
        have hcol_eq : colTop x = i := by dsimp [colTop, cbColTop, i]; rw [dite_eq_left h0]
        have hle := (cbSlice_ne_nil_iff _).mp hne
        have ho1 := D.hxy_ord i r1
        dsimp only [i] at ho1
        refine ⟨cbSlice_connected hle _ fun k _ hk => path_adj_step (D.hpO_path i).1 k (by dsimp only [i]; omega),
          _, List.mem_append_left _ (List.mem_append_left _ ?_),
          _, (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by omega, rfl⟩,
          path_adj_step (D.hpO_path i).1 (D.xHi i r1) (by dsimp only [i]; omega)⟩
        have hm := hmem_contact_X y hy (by omega) x (D.xHi (colTop x) r1) (by have := D.hxy_ord (colTop x) r1; omega)
          (by rw [hrr]; exact (D.hxy_ord (colTop x) r1).1) (by rw [hrr])
        simpa only [hcol_eq] using hm
      · let k : Fin c := ⟨x.1 / 3, by omega⟩
        have hcol_eq : colTop x = topL k := by dsimp [colTop, cbColTop, k]; rw [dite_eq_right h0, dite_eq_left h1]
        have h01T := D.hxy_ring_ord (topL k) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
        have h01B := D.hxy_ring_ord (botR k) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
        have h01T1 := h01T.1; have h01B2 := h01B.2
        have hoT0 := D.hxy_ord (topL k) r0; have hoT1 := D.hxy_ord (topL k) r1
        have hoB0 := D.hxy_ord (botR k) r0; have hoB1 := D.hxy_ord (botR k) r1
        have hX1_conn : S.graph.IsConnectedSet {v | v ∈ X1 k} :=
          isConnectedSet_of_chain' (hX1_p k).1.1 (hX1_p k).1.2.2
        have hhd_mem : (D.pO (topL k)).verts[D.xLo (topL k) r0]'(by omega) ∈ X1 k := by
          have hh := (hX1_ends k).1
          cases hX : X1 k with
          | nil => simp [hX] at hh
          | cons a t => simp [hX] at hh; subst hh; exact List.mem_cons_self
        have htl_mem : (D.pO (botR k)).verts[D.yHi (botR k) r0]'hoB0.2.2.2.2 ∈ X1 k := by
          have ht := (hX1_ends k).2
          rw [List.getLast?_eq_some_iff] at ht
          rcases ht with ⟨l, hl⟩; rw [hl]; exact List.mem_append_right _ List.mem_cons_self
        let topS := cbSlice (D.pO (topL k)).verts (D.xHi (topL k) r1 + 1) (D.xLo (topL k) r0 - 1) (by omega)
        let botS := cbSlice (D.pO (botR k)).verts (D.yHi (botR k) r0 + 1) (D.yLo (botR k) r1 - 1) (by omega)
        have hTX_conn : S.graph.IsConnectedSet {v | v ∈ topS ++ X1 k} := by
          by_cases hte : topS = []
          · rw [hte, List.nil_append]; exact hX1_conn
          · have hle := (cbSlice_ne_nil_iff _).mp hte
            refine isConnectedSet_append_adj
              (cbSlice_connected hle _ fun j _ hj => path_adj_step (D.hpO_path (topL k)).1 j (by omega))
              hX1_conn ((mem_cbSlice_iff _ _).mpr ⟨_, hle, le_rfl, by omega, rfl⟩) hhd_mem ?_
            have := path_adj_step (D.hpO_path (topL k)).1 (D.xLo (topL k) r0 - 1) (by omega)
            have hidx : D.xLo (topL k) r0 - 1 + 1 = D.xLo (topL k) r0 := by omega
            simpa only [hidx] using this
        have hTXB_conn : S.graph.IsConnectedSet {v | v ∈ (topS ++ X1 k) ++ botS} := by
          refine isConnectedSet_append_opt hTX_conn fun hbe => ?_
          have hle := (cbSlice_ne_nil_iff _).mp hbe
          exact ⟨cbSlice_connected hle _ fun j _ hj => path_adj_step (D.hpO_path (botR k)).1 j (by omega),
            _, List.mem_append_right _ htl_mem,
            _, (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by omega, rfl⟩,
            path_adj_step (D.hpO_path (botR k)).1 (D.yHi (botR k) r0) (by omega)⟩
        refine ⟨hTXB_conn, ?_⟩
        have hcon : (D.pO (topL k)).verts[D.xHi (topL k) r1]'(by omega) ∈ contactList y hy x := by
          have hm := hmem_contact_X y hy (by omega) x (D.xHi (colTop x) r1) (by have := D.hxy_ord (colTop x) r1; omega)
            (by rw [hrr]; exact (D.hxy_ord (colTop x) r1).1) (by rw [hrr])
          simpa only [hcol_eq] using hm
        by_cases hte : topS = []
        · have hstep_eq : D.xHi (topL k) r1 + 1 = D.xLo (topL k) r0 := by
            have := mt (cbSlice_ne_nil_iff (l := (D.pO (topL k)).verts) (lo := D.xHi (topL k) r1 + 1)
              (hi := D.xLo (topL k) r0 - 1) (by omega)).mpr (not_not.mpr hte); omega
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ hcon),
            _, List.mem_append_left _ (List.mem_append_right _ hhd_mem),
            by simpa only [hstep_eq] using path_adj_step (D.hpO_path (topL k)).1 (D.xHi (topL k) r1) (by omega)⟩
        · have hle := (cbSlice_ne_nil_iff _).mp hte
          have htop_mem : (D.pO (topL k)).verts[D.xHi (topL k) r1 + 1]'(by omega) ∈ topS :=
            (mem_cbSlice_iff _ _).mpr ⟨D.xHi (topL k) r1 + 1, le_rfl, hle, by omega, rfl⟩
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ hcon),
            _, List.mem_append_left _ (List.mem_append_left _ htop_mem),
            path_adj_step (D.hpO_path (topL k)).1 (D.xHi (topL k) r1) (by omega)⟩
      · let k : Fin c := ⟨x.1 / 3, by omega⟩
        have hcol_eq : colTop x = topR k := by dsimp [colTop, cbColTop, k]; rw [dite_eq_right h0, dite_eq_right h1]
        have h01T := D.hxy_ring_ord (topR k) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
        have h01B := D.hxy_ring_ord (botL k) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
        have h01T1 := h01T.1; have h01B2 := h01B.2
        have hoT0 := D.hxy_ord (topR k) r0; have hoT1 := D.hxy_ord (topR k) r1
        have hoB0 := D.hxy_ord (botL k) r0; have hoB1 := D.hxy_ord (botL k) r1
        have hX2_conn : S.graph.IsConnectedSet {v | v ∈ X2 k} :=
          isConnectedSet_of_chain' (hX2_p k).1.1 (hX2_p k).1.2.2
        have hhd_mem : (D.pO (topR k)).verts[D.xLo (topR k) r0]'(by omega) ∈ X2 k := by
          have hh := (hX2_ends k).1
          cases hX : X2 k with
          | nil => simp [hX] at hh
          | cons a t => simp [hX] at hh; subst hh; exact List.mem_cons_self
        have htl_mem : (D.pO (botL k)).verts[D.yHi (botL k) r0]'hoB0.2.2.2.2 ∈ X2 k := by
          have ht := (hX2_ends k).2
          rw [List.getLast?_eq_some_iff] at ht
          rcases ht with ⟨l, hl⟩; rw [hl]; exact List.mem_append_right _ List.mem_cons_self
        let topS := cbSlice (D.pO (topR k)).verts (D.xHi (topR k) r1 + 1) (D.xLo (topR k) r0 - 1) (by omega)
        let botS := cbSlice (D.pO (botL k)).verts (D.yHi (botL k) r0 + 1) (D.yLo (botL k) r1 - 1) (by omega)
        have hTX_conn : S.graph.IsConnectedSet {v | v ∈ topS ++ X2 k} := by
          by_cases hte : topS = []
          · rw [hte, List.nil_append]; exact hX2_conn
          · have hle := (cbSlice_ne_nil_iff _).mp hte
            refine isConnectedSet_append_adj
              (cbSlice_connected hle _ fun j _ hj => path_adj_step (D.hpO_path (topR k)).1 j (by omega))
              hX2_conn ((mem_cbSlice_iff _ _).mpr ⟨_, hle, le_rfl, by omega, rfl⟩) hhd_mem ?_
            have := path_adj_step (D.hpO_path (topR k)).1 (D.xLo (topR k) r0 - 1) (by omega)
            have hidx : D.xLo (topR k) r0 - 1 + 1 = D.xLo (topR k) r0 := by omega
            simpa only [hidx] using this
        have hTXB_conn : S.graph.IsConnectedSet {v | v ∈ (topS ++ X2 k) ++ botS} := by
          refine isConnectedSet_append_opt hTX_conn fun hbe => ?_
          have hle := (cbSlice_ne_nil_iff _).mp hbe
          exact ⟨cbSlice_connected hle _ fun j _ hj => path_adj_step (D.hpO_path (botL k)).1 j (by omega),
            _, List.mem_append_right _ htl_mem,
            _, (mem_cbSlice_iff _ _).mpr ⟨_, le_rfl, hle, by omega, rfl⟩,
            path_adj_step (D.hpO_path (botL k)).1 (D.yHi (botL k) r0) (by omega)⟩
        refine ⟨hTXB_conn, ?_⟩
        have hcon : (D.pO (topR k)).verts[D.xHi (topR k) r1]'(by omega) ∈ contactList y hy x := by
          have hm := hmem_contact_X y hy (by omega) x (D.xHi (colTop x) r1) (by have := D.hxy_ord (colTop x) r1; omega)
            (by rw [hrr]; exact (D.hxy_ord (colTop x) r1).1) (by rw [hrr])
          simpa only [hcol_eq] using hm
        by_cases hte : topS = []
        · have hstep_eq : D.xHi (topR k) r1 + 1 = D.xLo (topR k) r0 := by
            have := mt (cbSlice_ne_nil_iff (l := (D.pO (topR k)).verts) (lo := D.xHi (topR k) r1 + 1)
              (hi := D.xLo (topR k) r0 - 1) (by omega)).mpr (not_not.mpr hte); omega
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ hcon),
            _, List.mem_append_left _ (List.mem_append_right _ hhd_mem),
            by simpa only [hstep_eq] using path_adj_step (D.hpO_path (topR k)).1 (D.xHi (topR k) r1) (by omega)⟩
        · have hle := (cbSlice_ne_nil_iff _).mp hte
          have htop_mem : (D.pO (topR k)).verts[D.xHi (topR k) r1 + 1]'(by omega) ∈ topS :=
            (mem_cbSlice_iff _ _).mpr ⟨D.xHi (topR k) r1 + 1, le_rfl, hle, by omega, rfl⟩
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ hcon),
            _, List.mem_append_left _ (List.mem_append_left _ htop_mem),
            path_adj_step (D.hpO_path (topR k)).1 (D.xHi (topR k) r1) (by omega)⟩
    · exact (hne rfl).elim
  have hbranch_lt : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ), v ∈ branch y hy x → v < S.graph.n := by
    intro y hy x v hv
    simp only [branch, ccCbBranch, List.mem_append] at hv
    rcases hv with ((hC | hH) | hV) | hS
    · exact (hN.grounded _).1.2.2.2.2.1 v (hcontact_mem_C y hy x v hC)
    · exact (hN.grounded _).1.2.2.2.2.1 v (hhArc_mem_C y hy x v hH)
    · by_cases hyp : y < p
      · exact (D.hpO_path (colTop x)).1.2.2.2.1 v ((hvSeg_not_ring y hy x v hV).2.2.1 hyp).2.1
      · exact (D.hpO_path (colBot x)).1.2.2.2.1 v ((hvSeg_not_ring y hy x v hV).2.2.2 (by omega)).2.1
    · split_ifs at hS with hy1
      · dsimp only [seamList, ccCbSeamList] at hS
        split_ifs at hS with h0 h1
        · rcases (mem_cbSlice_iff _ v).mp hS with ⟨_, _, _, hk, rfl⟩
          exact (D.hpO_path _).1.2.2.2.1 _ (List.getElem_mem hk)
        · simp only [List.mem_append] at hS
          rcases hS with (hT | hX) | hB
          · rcases (mem_cbSlice_iff _ v).mp hT with ⟨_, _, _, hk, rfl⟩
            exact (D.hpO_path _).1.2.2.2.1 _ (List.getElem_mem hk)
          · exact (hX1_p _).2 v hX
          · rcases (mem_cbSlice_iff _ v).mp hB with ⟨_, _, _, hk, rfl⟩
            exact (D.hpO_path _).1.2.2.2.1 _ (List.getElem_mem hk)
        · simp only [List.mem_append] at hS
          rcases hS with (hT | hX) | hB
          · rcases (mem_cbSlice_iff _ v).mp hT with ⟨_, _, _, hk, rfl⟩
            exact (D.hpO_path _).1.2.2.2.1 _ (List.getElem_mem hk)
          · exact (hX2_p _).2 v hX
          · rcases (mem_cbSlice_iff _ v).mp hB with ⟨_, _, _, hk, rfl⟩
            exact (D.hpO_path _).1.2.2.2.1 _ (List.getElem_mem hk)
      · simp at hS
  exact ⟨hbranch_conn, hbranch_lt⟩

end

end Wall

end MinorDecomp

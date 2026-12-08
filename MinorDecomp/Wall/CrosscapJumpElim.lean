module

public import MinorDecomp.Wall.CrosscapOrthTrans
public import MinorDecomp.Wall.JumpElim
import MinorDecomp.Wram.FastArithHook

/-!
# `[GSW, Lemma 7.1]` jump-elimination step for crosscap transactions (`CrosscapJumpElim`)

Thin wrapper delegating `CrosscapOrthTransData.ring0_subset_innerHVerts` and
`CrosscapOrthTransData.jump_elim` to `OrthFullView` (`JumpElim.lean`) with `revY = false`.
-/

namespace MinorDecomp

namespace Wall

public section

/-- The `q`-th arc (`q : Fin (2 * w)`) of `C 0` partitioning `V(C 0)` around the `2w` contacts
of a `CrosscapOrthTransData` `D`. -/
@[expose] def CrosscapOrthTransData.ring0Arc {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (q : Fin (2 * w)) : List ℕ :=
  let r0 : Fin s := ⟨0, hs⟩
  let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
  let lo := D.cLo r0 q
  let hi := if h : q.1 + 1 < 2 * w then D.cLo r0 ⟨q.1 + 1, h⟩ - 1 else (D.ringCyc r0).verts.length - 1
  List.ofFn fun d : Fin (hi - lo + 1) =>
    ov[lo + d.1]'(by
      dsimp only [ov]; rw [List.length_rotate]
      have hb := D.hc_bounds r0 q
      have hd := d.2
      dsimp only [lo, hi] at hd ⊢
      split_ifs at hd ⊢ with h
      · have hs' := D.hc_strict r0 (show q < ⟨q.1 + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega))
        have hb2 := D.hc_bounds r0 ⟨q.1 + 1, h⟩
        omega
      · omega)

/-- The `i`-th inner subgraph vertex set `H_verts i = V(P_i ∩ CI_0) ∪ Q_{X, i} ∪ Q_{Y, i}` inside
`CI_0.verts`, where `Q_{Y, i} = D.ring0Arc (w + i)`. -/
@[expose] def CrosscapOrthTransData.innerHVerts {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (i : Fin w) : Set ℕ :=
  let r0 : Fin s := ⟨0, hs⟩
  {v | v ∈ (pathSlice (D.pO i) (D.xLo i r0) (D.yHi i r0)
          (by have := D.hxy_ord i r0; omega) (D.hxy_ord i r0).2.2.2.2).verts ∨
       v ∈ D.ring0Arc ⟨i.1, by omega⟩ ∨
       v ∈ D.ring0Arc ⟨w + i.1, by omega⟩}

/-- Every vertex of `C 0` belongs to `D.innerHVerts i` for some `i : Fin w`. -/
theorem CrosscapOrthTransData.ring0_subset_innerHVerts {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) {v : ℕ} (hv : v ∈ (C ⟨0, hs⟩).verts) :
    ∃ i : Fin w, v ∈ D.innerHVerts i :=
  D.toFullView.ring0_subset_innerHVerts hv

/-- **`[GSW, Lemma 7.1]` jump-elimination step for crosscap transactions (`pp_jumps` at
`d = 4, q = p ^ 3` + `kt_from_jumps`).** -/
theorem CrosscapOrthTransData.jump_elim {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {p B : ℕ} (hp : 5 ≤ p) (hB : 1 ≤ B) (hps : p < s) (hw : 97 * p ^ 3 * B ≤ w)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    ∃ (Z : Finset ℕ) (𝒴 : Finset (Fin w)) (starts : Fin (p ^ 3) → ℕ),
      Z.card < 8 * p ^ 3 ∧
      𝒴.card < 96 * p ^ 3 ∧
      (∀ z ∈ Z, z ∈ CI0.verts) ∧
      (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ D.innerHVerts i, v ∉ Z) ∧
      (∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z) ∧
      (∀ (J : List ℕ) (i₁ i₂ : Fin w),
        IsSimplePath S.graph.adj J → 2 ≤ J.length →
        (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z) →
        (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) →
        (∃ u ∈ D.innerHVerts i₁, J.head? = some u) →
        (∃ v ∈ D.innerHVerts i₂, J.getLast? = some v) →
        SeqIndep i₁ i₂ →
        i₁ ∈ 𝒴 ∧ i₂ ∈ 𝒴) ∧
      (∀ b : Fin (p ^ 3), starts b + B ≤ w) ∧
      (∀ b₁ b₂ : Fin (p ^ 3), b₁ < b₂ → starts b₁ + B ≤ starts b₂) ∧
      (∀ (b : Fin (p ^ 3)) (d : ℕ) (_hd : d < B) (hlt : starts b + d < w),
        (⟨starts b + d, hlt⟩ : Fin w) ∉ 𝒴) :=
  D.toFullView.jump_elim hS hCyl hp hB hps hw hnoKp

end

end Wall

end MinorDecomp

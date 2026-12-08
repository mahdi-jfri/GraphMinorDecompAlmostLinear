module

public import MinorDecomp.Maps.Rotation
public import MinorDecomp.Statement.Society
import Mathlib.Data.Fintype.Sum
import MinorDecomp.Wram.FastArithHook

/-!
# Combinatorial cylindrical renditions from sphere rotation systems

This file turns a connected sphere
`SignedRotation` (all positive edge signs, `eulerChar = 2`) with labeled vertices and two
distinguished faces (`outer` and `inner`) into a `MinorDecomp.Rendition`.

The core construction is `SignedRotation.double`, which doubles every edge `e` of an all-positive
valid connected `SignedRotation` into a parallel pair enclosing a 2-gon (bigon) face:
* The flags of `SR.double.toMap` split into two `⟨τ₀, τ₁⟩`-invariant halves (`isBigon = false` and
  `isBigon = true`).
* The map `SR.oldFlag : Fin SR.toMap.F → Fin SR.double.toMap.F` is a bijection onto the
  `isBigon = false` half that commutes strictly with `t0`, `t1`, `faceStep`, and vertex labels.
  Hence every face of `SR.toMap` embeds with identical `faceLength` and `AppearsAround`.
* The `isBigon = true` half splits into exactly `SR.m` bigon faces `SR.bigonFlag e`, one per edge
  `e : Fin SR.m`, whose two corners are the two endpoints `SR.vert (e, false)` and
  `SR.vert (e, true)`.
* Consequently, `SR.double.toMap` preserves `IsClosed` and `eulerChar` (`n - 2m + (F + m) = 2`).

Using `SR.double`, `exists_cylindrical_rendition_of_rotation` builds a valid cylindrical
`Rendition` of a simple society `S` with depth at most `d` by placing one 2-terminal non-vortex cell
in the bigon face of each outer-neighborhood edge and placing the vortex society at the inner face.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Edge doubling (`SignedRotation.double`) -/

section Double

/-- Equivalence `Fin (2 * m) ≃ Fin m × Bool` pairing each edge `e` with a copy bit `c : Bool`. -/
def doubleEdgeEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m × Bool where
  toFun x := (⟨x.1 / 2, by omega⟩, x.1 % 2 == 1)
  invFun p := ⟨2 * p.1.1 + p.2.toNat, by have := p.1.2; cases p.2 <;> dsimp <;> omega⟩
  left_inv x := by
    ext; dsimp only
    have hmod : x.1 % 2 = 0 ∨ x.1 % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h] <;> omega
  right_inv p := by
    rcases p with ⟨⟨e, he⟩, c⟩
    cases c <;> simp [Nat.mul_add_div, Nat.add_mod]

/-- Equivalence `Fin (2 * m) × Bool ≃ (Fin m × Bool) × Bool` splitting the doubled edge ends into
entry darts (`isExit = false`, `c = b`) and exit darts (`isExit = true`, `c = !b`). -/
def doubleDartEquiv (m : ℕ) : Fin (2 * m) × Bool ≃ (Fin m × Bool) × Bool where
  toFun p :=
    let ec := doubleEdgeEquiv m p.1
    ((ec.1, p.2), xor ec.2 p.2)
  invFun q :=
    ((doubleEdgeEquiv m).symm (q.1.1, xor q.2 q.1.2), q.1.2)
  left_inv p := by
    rcases p with ⟨e', b⟩
    dsimp only
    have hxor : xor (xor (doubleEdgeEquiv m e').2 b) b = (doubleEdgeEquiv m e').2 := by
      cases (doubleEdgeEquiv m e').2 <;> cases b <;> rfl
    rw [hxor]
    simp
  right_inv q := by
    rcases q with ⟨⟨e, b⟩, isExit⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    have hxor : xor (xor isExit b) b = isExit := by
      cases isExit <;> cases b <;> rfl
    simp [hxor]

/-- The cyclic rotation permutation on doubled darts `(d, isExit)`:
`entry d ↦ exit d` and `exit d ↦ entry (rot d)`. -/
def doubleRotAux {m : ℕ} (rot : Equiv.Perm (Fin m × Bool)) :
    Equiv.Perm ((Fin m × Bool) × Bool) where
  toFun q := if q.2 then (rot q.1, false) else (q.1, true)
  invFun q := if q.2 then (q.1, false) else (rot.symm q.1, true)
  left_inv q := by rcases q with ⟨d, s⟩; cases s <;> simp
  right_inv q := by rcases q with ⟨d, s⟩; cases s <;> simp

namespace SignedRotation

/-- Double every edge of `SR` into a parallel pair enclosing a 2-gon (bigon) face, keeping all
edge signs positive. -/
def double (SR : SignedRotation) : SignedRotation where
  n := SR.n
  m := 2 * SR.m
  vert p := SR.vert (doubleDartEquiv SR.m p).1
  rot := (doubleDartEquiv SR.m).trans ((doubleRotAux SR.rot).trans (doubleDartEquiv SR.m).symm)
  sign _ := true

/-- `doubleDartEquiv` typed directly on `Fin SR.double.m × Bool`. -/
abbrev doubleDart (SR : SignedRotation) : Fin SR.double.m × Bool ≃ (Fin SR.m × Bool) × Bool :=
  doubleDartEquiv SR.m

/-- Coordinate equivalence for flags of `SR.double.toMap`:
`((d, isExit), s)` where `d : Fin SR.m × Bool`, `isExit : Bool`, `s : Bool`. -/
def doubleFlagEquiv (SR : SignedRotation) :
    Fin SR.double.toMap.F ≃ ((Fin SR.m × Bool) × Bool) × Bool :=
  SR.double.toMapEquiv.trans (Equiv.prodCongr SR.doubleDart (Equiv.refl Bool))

private theorem doubleFlagEquiv_t0 (SR : SignedRotation) (x : Fin SR.double.toMap.F) :
    SR.doubleFlagEquiv (SR.double.toMap.t0 x) =
      let q := SR.doubleFlagEquiv x
      (((q.1.1.1, !q.1.1.2), !q.1.2), !q.2) := by
  change (SR.doubleDart (SR.double.toMapEquiv (SR.double.toMap.t0 x)).1,
      (SR.double.toMapEquiv (SR.double.toMap.t0 x)).2) = _
  rw [toMapEquiv_t0]
  dsimp only
  set p := SR.double.toMapEquiv x
  have hsign : SR.double.sign p.1.1 = true := rfl
  rw [hsign]
  change (doubleDartEquiv SR.m (p.1.1, !p.1.2), xor p.2 true) =
    let q := (doubleDartEquiv SR.m p.1, p.2)
    (((q.1.1.1, !q.1.1.2), !q.1.2), !q.2)
  dsimp only [doubleDartEquiv, Equiv.coe_fn_mk]
  have hxor : xor (doubleEdgeEquiv SR.m p.1.1).2 (!p.1.2) =
      !xor (doubleEdgeEquiv SR.m p.1.1).2 p.1.2 := by
    cases (doubleEdgeEquiv SR.m p.1.1).2 <;> cases p.1.2 <;> rfl
  have hs : xor p.2 true = !p.2 := by cases p.2 <;> rfl
  rw [hxor, hs]

private theorem doubleFlagEquiv_t1 (SR : SignedRotation) (x : Fin SR.double.toMap.F) :
    SR.doubleFlagEquiv (SR.double.toMap.t1 x) =
      let q := SR.doubleFlagEquiv x
      (if q.2 then doubleRotAux SR.rot q.1 else (doubleRotAux SR.rot).symm q.1, !q.2) := by
  change (SR.doubleDart (SR.double.toMapEquiv (SR.double.toMap.t1 x)).1,
      (SR.double.toMapEquiv (SR.double.toMap.t1 x)).2) = _
  rw [toMapEquiv_t1]
  dsimp only
  set p := SR.double.toMapEquiv x
  have hrot : ∀ d : Fin SR.double.m × Bool, SR.doubleDart (SR.double.rot d) =
      doubleRotAux SR.rot (SR.doubleDart d) := fun d => by
    change doubleDartEquiv SR.m
      ((doubleDartEquiv SR.m).symm (doubleRotAux SR.rot (doubleDartEquiv SR.m d))) = _
    exact Equiv.apply_symm_apply _ _
  have hrot_symm : ∀ d : Fin SR.double.m × Bool, SR.doubleDart (SR.double.rot.symm d) =
      (doubleRotAux SR.rot).symm (SR.doubleDart d) := fun d => by
    apply (doubleRotAux SR.rot).injective
    rw [Equiv.apply_symm_apply, ← hrot, Equiv.apply_symm_apply]
  change (SR.doubleDart (if p.2 then SR.double.rot p.1 else SR.double.rot.symm p.1), !p.2) =
    (if p.2 then doubleRotAux SR.rot (SR.doubleDart p.1)
     else (doubleRotAux SR.rot).symm (SR.doubleDart p.1), !p.2)
  cases p.2
  · simp [hrot_symm]
  · simp [hrot]

theorem double_isValid {SR : SignedRotation} (hV : SR.IsValid) : SR.double.IsValid := by
  have hrot_conj : ∀ d : Fin SR.double.m × Bool,
      SR.doubleDart (SR.double.rot d) = doubleRotAux SR.rot (SR.doubleDart d) := by
    intro d
    change doubleDartEquiv SR.m
      ((doubleDartEquiv SR.m).symm (doubleRotAux SR.rot (doubleDartEquiv SR.m d))) = _
    exact Equiv.apply_symm_apply _ _
  refine ⟨?_, ?_, ?_⟩
  · intro d
    change SR.vert (SR.doubleDart (SR.double.rot d)).1 = SR.vert (SR.doubleDart d).1
    rw [hrot_conj]
    rcases h : SR.doubleDart d with ⟨d₀, isExit⟩
    cases isExit
    · rfl
    · exact hV.1 d₀
  · intro v
    obtain ⟨d₀, hd₀⟩ := hV.2.1 v
    refine ⟨SR.doubleDart.symm (d₀, false), ?_⟩
    change SR.vert (SR.doubleDart (SR.doubleDart.symm (d₀, false))).1 = v
    rw [Equiv.apply_symm_apply]
    exact hd₀
  · intro d₁ d₂ hv
    change SR.vert (SR.doubleDart d₁).1 = SR.vert (SR.doubleDart d₂).1 at hv
    obtain ⟨k, hk⟩ := hV.2.2 (SR.doubleDart d₁).1 (SR.doubleDart d₂).1 hv
    have hiter : ∀ (n : ℕ) (q : (Fin SR.m × Bool) × Bool),
        (doubleRotAux SR.rot)^[2 * n] q = (SR.rot^[n] q.1, q.2) := by
      intro n
      induction n with
      | zero => intro q; rfl
      | succ n ih =>
        intro q
        rw [show 2 * (n + 1) = 2 + 2 * n by omega, Function.iterate_add_apply, ih]
        rcases q with ⟨d, b⟩
        cases b <;> simp [doubleRotAux, Function.iterate_succ_apply']
    have hconj : ∀ (t : ℕ) (d : Fin SR.double.m × Bool),
        SR.doubleDart (SR.double.rot^[t] d) =
          (doubleRotAux SR.rot)^[t] (SR.doubleDart d) := by
      intro t
      induction t with
      | zero => intro d; rfl
      | succ t ih =>
        intro d
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hrot_conj, ih]
    rcases h1 : SR.doubleDart d₁ with ⟨x₁, b₁⟩
    rcases h2 : SR.doubleDart d₂ with ⟨x₂, b₂⟩
    rw [h1, h2] at hk
    cases b₁ <;> cases b₂
    · refine ⟨2 * k, SR.doubleDart.injective ?_⟩
      rw [hconj, h1, hiter, hk, h2]
    · refine ⟨2 * k + 1, SR.doubleDart.injective ?_⟩
      rw [hconj, h1, Function.iterate_succ_apply', hiter, hk, h2]; rfl
    · obtain ⟨k', hk'⟩ := hV.2.2 (SR.rot x₁) x₂ ((hV.1 x₁).trans (by simpa [h1, h2] using hv))
      refine ⟨2 * k' + 1, SR.doubleDart.injective ?_⟩
      rw [hconj, h1, Function.iterate_succ_apply,
        show doubleRotAux SR.rot (x₁, true) = (SR.rot x₁, false) from rfl, hiter, hk', h2]
    · refine ⟨2 * k, SR.doubleDart.injective ?_⟩
      rw [hconj, h1, hiter, hk, h2]

theorem double_isConnected {SR : SignedRotation} (hC : SR.IsConnected) : SR.double.IsConnected := by
  refine ⟨by have := hC.1; change 0 < 2 * SR.m; omega, ?_⟩
  have hne : Nonempty (Fin SR.double.n) := hC.2.nonempty
  refine ⟨fun u v => ?_⟩
  obtain ⟨w⟩ := hC.2 u v
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases hab with ⟨hne_ab, e, he⟩
    have hadj : SR.double.adj.Adj a b := by
      refine ⟨hne_ab, (doubleEdgeEquiv SR.m).symm (e, false), ?_⟩
      simpa [double, doubleDartEquiv] using he
    exact hadj.reachable.trans ih

/-- Whether a flag of `SR.double.toMap` lies in one of the `SR.m` new bigon faces (`true`) or in
one of the original faces of `SR.toMap` (`false`). -/
def isBigonFlag (SR : SignedRotation) (x : Fin SR.double.toMap.F) : Bool :=
  xor (SR.doubleFlagEquiv x).1.2 (SR.doubleFlagEquiv x).2

/-- Embed a flag of `SR.toMap` into the `isBigonFlag = false` half of `SR.double.toMap`. -/
def oldFlag (SR : SignedRotation) (x : Fin SR.toMap.F) : Fin SR.double.toMap.F :=
  SR.doubleFlagEquiv.symm (((SR.toMapEquiv x).1, (SR.toMapEquiv x).2), (SR.toMapEquiv x).2)

/-- The canonical flag of the bigon face created from edge `e : Fin SR.m`. -/
def bigonFlag (SR : SignedRotation) (e : Fin SR.m) : Fin SR.double.toMap.F :=
  SR.doubleFlagEquiv.symm (((e, true), true), false)

theorem isBigonFlag_t0 (SR : SignedRotation) (x : Fin SR.double.toMap.F) :
    SR.isBigonFlag (SR.double.toMap.t0 x) = SR.isBigonFlag x := by
  unfold isBigonFlag
  rw [doubleFlagEquiv_t0]
  dsimp only
  cases (SR.doubleFlagEquiv x).1.2 <;> cases (SR.doubleFlagEquiv x).2 <;> rfl

theorem isBigonFlag_t1 (SR : SignedRotation) (x : Fin SR.double.toMap.F) :
    SR.isBigonFlag (SR.double.toMap.t1 x) = SR.isBigonFlag x := by
  unfold isBigonFlag
  rw [doubleFlagEquiv_t1]
  dsimp only
  cases h1 : (SR.doubleFlagEquiv x).1.2 <;> cases h2 : (SR.doubleFlagEquiv x).2 <;>
    simp [doubleRotAux, h1]

theorem isBigonFlag_oldFlag (SR : SignedRotation) (x : Fin SR.toMap.F) :
    SR.isBigonFlag (SR.oldFlag x) = false := by
  simp [isBigonFlag, oldFlag]

theorem isBigonFlag_bigonFlag (SR : SignedRotation) (e : Fin SR.m) :
    SR.isBigonFlag (SR.bigonFlag e) = true := by
  simp [isBigonFlag, bigonFlag]

theorem oldFlag_injective (SR : SignedRotation) : Function.Injective SR.oldFlag := by
  intro x y h
  have h' := congrArg SR.doubleFlagEquiv h
  simp only [oldFlag, Equiv.apply_symm_apply, Prod.mk.injEq] at h'
  exact SR.toMapEquiv.injective (Prod.ext h'.1.1 h'.2)

theorem oldFlag_t0 {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true) (x : Fin SR.toMap.F) :
    SR.double.toMap.t0 (SR.oldFlag x) = SR.oldFlag (SR.toMap.t0 x) := by
  apply SR.doubleFlagEquiv.injective
  rw [doubleFlagEquiv_t0]
  simp only [oldFlag, Equiv.apply_symm_apply, toMapEquiv_t0, hpos]
  cases (SR.toMapEquiv x).2 <;> rfl

theorem oldFlag_t1 (SR : SignedRotation) (x : Fin SR.toMap.F) :
    SR.double.toMap.t1 (SR.oldFlag x) = SR.oldFlag (SR.toMap.t1 x) := by
  apply SR.doubleFlagEquiv.injective
  rw [doubleFlagEquiv_t1]
  simp only [oldFlag, Equiv.apply_symm_apply, toMapEquiv_t1]
  cases (SR.toMapEquiv x).2 <;> rfl

theorem oldFlag_faceStep {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true)
    (x : Fin SR.toMap.F) :
    SR.double.toMap.faceStep (SR.oldFlag x) = SR.oldFlag (SR.toMap.faceStep x) := by
  unfold Map.faceStep
  rw [oldFlag_t0 hpos, oldFlag_t1]

theorem oldFlag_faceStep_iterate {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true)
    (k : ℕ) (x : Fin SR.toMap.F) :
    SR.double.toMap.faceStep^[k] (SR.oldFlag x) = SR.oldFlag (SR.toMap.faceStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, oldFlag_faceStep hpos]

theorem oldFlag_faceLength {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true)
    (x : Fin SR.toMap.F) :
    SR.double.toMap.faceLength (SR.oldFlag x) = SR.toMap.faceLength x := by
  have hiff : ∀ k, Function.IsPeriodicPt SR.double.toMap.faceStep k (SR.oldFlag x) ↔
      Function.IsPeriodicPt SR.toMap.faceStep k x := fun k => by
    change SR.double.toMap.faceStep^[k] (SR.oldFlag x) = SR.oldFlag x ↔
      SR.toMap.faceStep^[k] x = x
    rw [oldFlag_faceStep_iterate hpos, SR.oldFlag_injective.eq_iff]
  have hmem : SR.double.toMap.faceStep^[SR.toMap.faceLength x] (SR.oldFlag x) = SR.oldFlag x := by
    rw [oldFlag_faceStep_iterate hpos, Map.faceStep_iterate_faceLength]
  have hmem2 : SR.toMap.faceStep^[SR.double.toMap.faceLength (SR.oldFlag x)] x = x := by
    apply SR.oldFlag_injective
    rw [← oldFlag_faceStep_iterate hpos, Map.faceStep_iterate_faceLength]
  by_cases h : x ∈ Function.periodicPts SR.toMap.faceStep
  · have hpos1 : 0 < SR.toMap.faceLength x := Function.minimalPeriod_pos_of_mem_periodicPts h
    have hmem' : SR.oldFlag x ∈ Function.periodicPts SR.double.toMap.faceStep :=
      ⟨SR.toMap.faceLength x, hpos1, hmem⟩
    have hpos2 : 0 < SR.double.toMap.faceLength (SR.oldFlag x) :=
      Function.minimalPeriod_pos_of_mem_periodicPts hmem'
    exact le_antisymm
      (Function.IsPeriodicPt.minimalPeriod_le hpos1 hmem)
      (Function.IsPeriodicPt.minimalPeriod_le hpos2 hmem2)
  · have hnot : SR.oldFlag x ∉ Function.periodicPts SR.double.toMap.faceStep := by
      rintro ⟨k, hk, hper⟩
      exact h ⟨k, hk, (hiff k).mp hper⟩
    rw [Map.faceLength, Map.faceLength,
      Function.minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr hnot,
      Function.minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr h]

theorem double_vert_oldFlag (SR : SignedRotation) (x : Fin SR.toMap.F) :
    SR.double.vert (SR.double.toMapEquiv (SR.oldFlag x)).1 = SR.vert (SR.toMapEquiv x).1 := by
  change SR.vert (SR.doubleFlagEquiv (SR.oldFlag x)).1.1 = SR.vert (SR.toMapEquiv x).1
  simp [oldFlag]

/-- On the `isBigonFlag = true` half, the original edge `e : Fin SR.m` is invariant under `t0`
and `t1`. -/
private theorem bigon_edge_t0 {SR : SignedRotation} (x : Fin SR.double.toMap.F) :
    (SR.doubleFlagEquiv (SR.double.toMap.t0 x)).1.1.1 = (SR.doubleFlagEquiv x).1.1.1 := by
  rw [doubleFlagEquiv_t0]

private theorem bigon_edge_t1 {SR : SignedRotation} {x : Fin SR.double.toMap.F}
    (hb : SR.isBigonFlag x = true) :
    (SR.doubleFlagEquiv (SR.double.toMap.t1 x)).1.1.1 = (SR.doubleFlagEquiv x).1.1.1 := by
  rw [doubleFlagEquiv_t1]
  unfold isBigonFlag at hb
  cases h1 : (SR.doubleFlagEquiv x).1.2 <;> cases h2 : (SR.doubleFlagEquiv x).2 <;>
    simp [doubleRotAux, h1, h2] at hb ⊢

/-- Face classification for `SR.double.toMap`: either an old face (`Quot SR.toMap.fStep`) or a
bigon face (`Fin SR.m`). -/
def doubleFaceCls (SR : SignedRotation) (x : Fin SR.double.toMap.F) :
    Quot SR.toMap.fStep ⊕ Fin SR.m :=
  if SR.isBigonFlag x then
    Sum.inr (SR.doubleFlagEquiv x).1.1.1
  else
    Sum.inl (Quot.mk SR.toMap.fStep (SR.toMapEquiv.symm
      ((SR.doubleFlagEquiv x).1.1, (SR.doubleFlagEquiv x).2)))

theorem doubleFaceCls_oldFlag (SR : SignedRotation) (x : Fin SR.toMap.F) :
    SR.doubleFaceCls (SR.oldFlag x) = Sum.inl (Quot.mk SR.toMap.fStep x) := by
  unfold doubleFaceCls
  rw [isBigonFlag_oldFlag]
  simp [oldFlag]

theorem doubleFaceCls_bigonFlag (SR : SignedRotation) (e : Fin SR.m) :
    SR.doubleFaceCls (SR.bigonFlag e) = Sum.inr e := by
  unfold doubleFaceCls
  rw [isBigonFlag_bigonFlag]
  simp [bigonFlag]

private theorem doubleFaceCls_eq_of_fStep {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true)
    {x y : Fin SR.double.toMap.F} (h : SR.double.toMap.fStep x y) :
    SR.doubleFaceCls x = SR.doubleFaceCls y := by
  rcases h with rfl | rfl
  · -- `y = t0 x`
    unfold doubleFaceCls
    rw [SR.isBigonFlag_t0 x]
    split_ifs with hb
    · exact congrArg Sum.inr (bigon_edge_t0 x).symm
    · apply congrArg Sum.inl
      have hxb : (SR.doubleFlagEquiv x).1.2 = (SR.doubleFlagEquiv x).2 := by
        unfold isBigonFlag at hb
        cases h1 : (SR.doubleFlagEquiv x).1.2 <;> cases h2 : (SR.doubleFlagEquiv x).2 <;>
          simp [h1, h2] at hb ⊢
      let x₀ : Fin SR.toMap.F :=
        SR.toMapEquiv.symm ((SR.doubleFlagEquiv x).1.1, (SR.doubleFlagEquiv x).2)
      have hx : x = SR.oldFlag x₀ := by
        apply SR.doubleFlagEquiv.injective
        simp only [oldFlag, Equiv.apply_symm_apply, x₀]
        exact Prod.ext (Prod.ext rfl hxb) rfl
      have ht0 : SR.double.toMap.t0 x = SR.oldFlag (SR.toMap.t0 x₀) := by
        rw [hx, oldFlag_t0 hpos]
      have h1 : SR.toMapEquiv.symm ((SR.doubleFlagEquiv (SR.double.toMap.t0 x)).1.1,
          (SR.doubleFlagEquiv (SR.double.toMap.t0 x)).2) = SR.toMap.t0 x₀ := by
        rw [ht0]; simp [oldFlag]
      rw [h1]
      exact Quot.sound (Or.inl rfl)
  · -- `y = t1 x`
    unfold doubleFaceCls
    rw [SR.isBigonFlag_t1 x]
    split_ifs with hb
    · exact congrArg Sum.inr (bigon_edge_t1 hb).symm
    · apply congrArg Sum.inl
      have hxb : (SR.doubleFlagEquiv x).1.2 = (SR.doubleFlagEquiv x).2 := by
        unfold isBigonFlag at hb
        cases h1 : (SR.doubleFlagEquiv x).1.2 <;> cases h2 : (SR.doubleFlagEquiv x).2 <;>
          simp [h1, h2] at hb ⊢
      let x₀ : Fin SR.toMap.F :=
        SR.toMapEquiv.symm ((SR.doubleFlagEquiv x).1.1, (SR.doubleFlagEquiv x).2)
      have hx : x = SR.oldFlag x₀ := by
        apply SR.doubleFlagEquiv.injective
        simp only [oldFlag, Equiv.apply_symm_apply, x₀]
        exact Prod.ext (Prod.ext rfl hxb) rfl
      have ht1 : SR.double.toMap.t1 x = SR.oldFlag (SR.toMap.t1 x₀) := by
        rw [hx, oldFlag_t1]
      have h1 : SR.toMapEquiv.symm ((SR.doubleFlagEquiv (SR.double.toMap.t1 x)).1.1,
          (SR.doubleFlagEquiv (SR.double.toMap.t1 x)).2) = SR.toMap.t1 x₀ := by
        rw [ht1]; simp [oldFlag]
      rw [h1]
      exact Quot.sound (Or.inr rfl)

private theorem sameFace_double_iff_cls {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true)
    {x y : Fin SR.double.toMap.F} :
    SR.double.toMap.SameFace x y ↔ SR.doubleFaceCls x = SR.doubleFaceCls y := by
  constructor
  · intro h
    rw [Map.sameFace_iff_eqvGen] at h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel _ _ hr => exact doubleFaceCls_eq_of_fStep hpos hr
  · intro hcls
    rw [Map.sameFace_iff_eqvGen]
    unfold doubleFaceCls at hcls
    cases hbx : SR.isBigonFlag x <;> cases hby : SR.isBigonFlag y <;> simp [hbx, hby] at hcls
    · -- Both in old faces
      have hsf : SR.toMap.SameFace
          (SR.toMapEquiv.symm ((SR.doubleFlagEquiv x).1.1, (SR.doubleFlagEquiv x).2))
          (SR.toMapEquiv.symm ((SR.doubleFlagEquiv y).1.1, (SR.doubleFlagEquiv y).2)) :=
        hcls
      have hxb : (SR.doubleFlagEquiv x).1.2 = (SR.doubleFlagEquiv x).2 := by
        unfold isBigonFlag at hbx
        cases h1 : (SR.doubleFlagEquiv x).1.2 <;> cases h2 : (SR.doubleFlagEquiv x).2 <;>
          simp [h1, h2] at hbx ⊢
      have hyb : (SR.doubleFlagEquiv y).1.2 = (SR.doubleFlagEquiv y).2 := by
        unfold isBigonFlag at hby
        cases h1 : (SR.doubleFlagEquiv y).1.2 <;> cases h2 : (SR.doubleFlagEquiv y).2 <;>
          simp [h1, h2] at hby ⊢
      let x₀ := SR.toMapEquiv.symm ((SR.doubleFlagEquiv x).1.1, (SR.doubleFlagEquiv x).2)
      let y₀ := SR.toMapEquiv.symm ((SR.doubleFlagEquiv y).1.1, (SR.doubleFlagEquiv y).2)
      have hx : x = SR.oldFlag x₀ := by
        apply SR.doubleFlagEquiv.injective
        simp only [oldFlag, Equiv.apply_symm_apply, x₀]
        exact Prod.ext (Prod.ext rfl hxb) rfl
      have hy : y = SR.oldFlag y₀ := by
        apply SR.doubleFlagEquiv.injective
        simp only [oldFlag, Equiv.apply_symm_apply, y₀]
        exact Prod.ext (Prod.ext rfl hyb) rfl
      rw [hx, hy]
      have hmap : ∀ a b : Fin SR.toMap.F, Relation.EqvGen SR.toMap.fStep a b →
          Relation.EqvGen SR.double.toMap.fStep (SR.oldFlag a) (SR.oldFlag b) := by
        intro a b hab
        induction hab with
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        | rel u v huv =>
          rcases huv with rfl | rfl
          · exact Relation.EqvGen.rel _ _ (Or.inl (oldFlag_t0 hpos u).symm)
          · exact Relation.EqvGen.rel _ _ (Or.inr (oldFlag_t1 SR u).symm)
      exact hmap x₀ y₀ (Map.sameFace_iff_eqvGen.mp hsf)
    · -- Both in bigon faces of the same edge `e`
      have he : (SR.doubleFlagEquiv x).1.1.1 = (SR.doubleFlagEquiv y).1.1.1 := hcls
      have to_canon : ∀ z : Fin SR.double.toMap.F, SR.isBigonFlag z = true →
          Relation.EqvGen SR.double.toMap.fStep z
            (SR.bigonFlag (SR.doubleFlagEquiv z).1.1.1) := by
        intro z hbz
        set q := SR.doubleFlagEquiv z
        have hz : z = SR.doubleFlagEquiv.symm q := (SR.doubleFlagEquiv.symm_apply_apply z).symm
        rcases hq : q with ⟨⟨⟨e, b⟩, isExit⟩, s⟩
        have hbz' : xor isExit s = true := by simpa [isBigonFlag, q, hq] using hbz
        have hstep_t1 : ∀ (b' : Bool),
            SR.double.toMap.fStep
              (SR.doubleFlagEquiv.symm (((e, b'), false), true))
              (SR.doubleFlagEquiv.symm (((e, b'), true), false)) := by
          intro b'
          right
          apply SR.doubleFlagEquiv.injective
          rw [doubleFlagEquiv_t1]
          simp [doubleRotAux]
        have hstep_t0 :
            SR.double.toMap.fStep
              (SR.doubleFlagEquiv.symm (((e, false), true), false))
              (SR.doubleFlagEquiv.symm (((e, true), false), true)) := by
          left
          apply SR.doubleFlagEquiv.injective
          rw [doubleFlagEquiv_t0]
          simp
        rw [hz, hq]
        change Relation.EqvGen SR.double.toMap.fStep
          (SR.doubleFlagEquiv.symm (((e, b), isExit), s))
          (SR.doubleFlagEquiv.symm (((e, true), true), false))
        cases b <;> cases isExit <;> cases s <;> simp at hbz'
        · exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ (hstep_t1 false))
            (Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.rel _ _ hstep_t0)
              (Relation.EqvGen.rel _ _ (hstep_t1 true)))
        · exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ hstep_t0)
            (Relation.EqvGen.rel _ _ (hstep_t1 true))
        · exact Relation.EqvGen.rel _ _ (hstep_t1 true)
        · exact Relation.EqvGen.refl _
      have hx := to_canon x hbx
      have hy := to_canon y hby
      rw [he] at hx
      exact Relation.EqvGen.trans _ _ _ hx hy.symm

theorem double_sameFace_old_iff {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true)
    (x y : Fin SR.toMap.F) :
    SR.double.toMap.SameFace (SR.oldFlag x) (SR.oldFlag y) ↔ SR.toMap.SameFace x y := by
  rw [sameFace_double_iff_cls hpos, doubleFaceCls_oldFlag, doubleFaceCls_oldFlag]
  exact ⟨fun h => Sum.inl.inj h, fun h => congrArg Sum.inl h⟩

theorem double_not_sameFace_bigon_old {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true)
    (e : Fin SR.m) (x : Fin SR.toMap.F) :
    ¬ SR.double.toMap.SameFace (SR.bigonFlag e) (SR.oldFlag x) := by
  rw [sameFace_double_iff_cls hpos, doubleFaceCls_bigonFlag, doubleFaceCls_oldFlag]
  simp

theorem double_sameFace_bigon_iff {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true)
    (e₁ e₂ : Fin SR.m) :
    SR.double.toMap.SameFace (SR.bigonFlag e₁) (SR.bigonFlag e₂) ↔ e₁ = e₂ := by
  rw [sameFace_double_iff_cls hpos, doubleFaceCls_bigonFlag, doubleFaceCls_bigonFlag]
  exact ⟨fun h => Sum.inr.inj h, fun h => congrArg Sum.inr h⟩

theorem card_fStep_double {SR : SignedRotation} (hpos : ∀ e, SR.sign e = true) :
    Nat.card (Quot SR.double.toMap.fStep) = Nat.card (Quot SR.toMap.fStep) + SR.m := by
  have hcls : ∀ a b, SR.double.toMap.fStep a b → SR.doubleFaceCls a = SR.doubleFaceCls b :=
    fun _ _ h => doubleFaceCls_eq_of_fStep hpos h
  let f : Quot SR.double.toMap.fStep → Quot SR.toMap.fStep ⊕ Fin SR.m :=
    Quot.lift SR.doubleFaceCls hcls
  have hinj : Function.Injective f := by
    intro a b hab
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y => exact (sameFace_double_iff_cls hpos).mpr hab
  have hsurj : Function.Surjective f := by
    rintro (q | e)
    · induction q using Quot.ind with
      | _ x => exact ⟨Quot.mk _ (SR.oldFlag x), doubleFaceCls_oldFlag SR x⟩
    · exact ⟨Quot.mk _ (SR.bigonFlag e), doubleFaceCls_bigonFlag SR e⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)]
  have : Finite (Quot SR.toMap.fStep) := Finite.of_surjective (Quot.mk _) Quot.exists_rep
  rw [Nat.card_sum, Nat.card_fin]

theorem double_eulerChar {SR : SignedRotation} (hV : SR.IsValid) (hpos : ∀ e, SR.sign e = true) :
    SR.double.toMap.eulerChar = SR.toMap.eulerChar := by
  unfold Map.eulerChar
  rw [card_vStep_toMap (double_isValid hV), card_eStep_toMap, card_fStep_double hpos,
    card_vStep_toMap hV, card_eStep_toMap]
  dsimp only [double]
  omega

/-- The bigon face of edge `e` has length `2`, and its two corners are at `SR.vert (e, true)`
and `SR.vert (e, false)`. -/
theorem bigonFlag_faceStep_one (SR : SignedRotation) (e : Fin SR.m) :
    SR.double.toMap.faceStep (SR.bigonFlag e) =
      SR.doubleFlagEquiv.symm (((e, false), true), false) := by
  apply SR.doubleFlagEquiv.injective
  unfold Map.faceStep
  rw [doubleFlagEquiv_t1, doubleFlagEquiv_t0]
  simp [bigonFlag, doubleRotAux]

theorem bigonFlag_faceStep_two (SR : SignedRotation) (e : Fin SR.m) :
    SR.double.toMap.faceStep^[2] (SR.bigonFlag e) = SR.bigonFlag e := by
  change SR.double.toMap.faceStep (SR.double.toMap.faceStep (SR.bigonFlag e)) = SR.bigonFlag e
  rw [bigonFlag_faceStep_one]
  apply SR.doubleFlagEquiv.injective
  unfold Map.faceStep
  rw [doubleFlagEquiv_t1, doubleFlagEquiv_t0]
  simp [bigonFlag, doubleRotAux]

theorem bigonFlag_faceLength (SR : SignedRotation) (e : Fin SR.m) :
    SR.double.toMap.faceLength (SR.bigonFlag e) = 2 := by
  have h1 : SR.double.toMap.faceStep (SR.bigonFlag e) ≠ SR.bigonFlag e := by
    rw [bigonFlag_faceStep_one]
    intro h
    have h' := congrArg (fun z => (SR.doubleFlagEquiv z).1.1.2) h
    simp [bigonFlag] at h'
  have h2 := SR.bigonFlag_faceStep_two e
  have hle : SR.double.toMap.faceLength (SR.bigonFlag e) ≤ 2 :=
    Function.IsPeriodicPt.minimalPeriod_le (by omega) h2
  have hpos : 0 < SR.double.toMap.faceLength (SR.bigonFlag e) :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨2, by omega, h2⟩
  have hne1 : SR.double.toMap.faceLength (SR.bigonFlag e) ≠ 1 := by
    intro heq
    have := Function.iterate_minimalPeriod (f := SR.double.toMap.faceStep) (x := SR.bigonFlag e)
    unfold Map.faceLength at heq
    rw [heq] at this
    exact h1 this
  omega

/-- Build a `NodeMap` on `SR.toMap` from a vertex labelling `vertLabel : Fin SR.n → Option ℕ`. -/
def toNodeMap (SR : SignedRotation) (vertLabel : Fin SR.n → Option ℕ) : NodeMap where
  toMap := SR.toMap
  lab x := vertLabel (SR.vert (SR.toMapEquiv x).1)

theorem toNodeMap_isValid {SR : SignedRotation} {vertLabel : Fin SR.n → Option ℕ}
    (hV : SR.IsValid) (hC : SR.IsConnected)
    (hinj : ∀ u₁ u₂ v, vertLabel u₁ = some v → vertLabel u₂ = some v → u₁ = u₂) :
    (SR.toNodeMap vertLabel).IsValid := by
  refine ⟨toMap_isClosed hV hC, fun x => ⟨?_, ?_⟩, fun x y v hx hy => ?_⟩
  · let x' : Fin SR.toMap.F := x
    change vertLabel (SR.vert (SR.toMapEquiv (SR.toMap.t1 x')).1) =
      vertLabel (SR.vert (SR.toMapEquiv x').1)
    rw [toMapEquiv_t1]
    dsimp only
    split_ifs
    · rw [hV.1]
    · have h := hV.1 (SR.rot.symm (SR.toMapEquiv x').1)
      rw [Equiv.apply_symm_apply] at h
      rw [h]
  · let x' : Fin SR.toMap.F := x
    change vertLabel (SR.vert (SR.toMapEquiv (SR.toMap.t2 x')).1) =
      vertLabel (SR.vert (SR.toMapEquiv x').1)
    rw [toMapEquiv_t2]
  · exact (sameVertex_toMap_iff hV).mpr (hinj _ _ v hx hy)

theorem double_toNodeMap_appearsAround_old {SR : SignedRotation} {vertLabel : Fin SR.n → Option ℕ}
    (hpos : ∀ e, SR.sign e = true) {x₀ : Fin SR.toMap.F} {ω : List ℕ}
    (ha : (SR.toNodeMap vertLabel).AppearsAround x₀ ω) :
    (SR.double.toNodeMap vertLabel).AppearsAround (SR.oldFlag x₀) ω := by
  obtain ⟨x, hfx, pos, hmono, hlt, hlab⟩ := ha
  let x' : Fin SR.toMap.F := x
  refine ⟨SR.oldFlag x', (double_sameFace_old_iff hpos x₀ x').mpr hfx, pos, hmono, ?_, ?_⟩
  · intro i
    change pos i < SR.double.toMap.faceLength (SR.oldFlag x')
    rw [oldFlag_faceLength hpos]
    exact hlt i
  · intro i
    change vertLabel (SR.double.vert
      (SR.double.toMapEquiv (SR.double.toMap.faceStep^[pos i] (SR.oldFlag x'))).1) = some ω[i]
    rw [oldFlag_faceStep_iterate hpos, double_vert_oldFlag]
    exact hlab i

theorem double_toNodeMap_appearsAround_bigon {SR : SignedRotation} {vertLabel : Fin SR.n → Option ℕ}
    (hV : SR.IsValid) (hC : SR.IsConnected) {e : Fin SR.m} {u v : ℕ}
    (h0 : vertLabel (SR.vert (e, false)) = some u)
    (h1 : vertLabel (SR.vert (e, true)) = some v) :
    (SR.double.toNodeMap vertLabel).AppearsAround (SR.bigonFlag e) [u, v] := by
  have hcl : (SR.double.toNodeMap vertLabel).IsClosed :=
    toMap_isClosed (double_isValid hV) (double_isConnected hC)
  -- First show `[v, u]` appears around `bigonFlag e`, then rotate by `1` to `[u, v]`!
  have hvu : (SR.double.toNodeMap vertLabel).AppearsAround (SR.bigonFlag e) [v, u] := by
    refine ⟨SR.bigonFlag e, rfl, fun i => i.1, fun _ _ h => h, ?_, ?_⟩
    · intro i
      change i.1 < SR.double.toMap.faceLength (SR.bigonFlag e)
      rw [SR.bigonFlag_faceLength e]
      exact i.2
    · intro i
      fin_cases i
      · change vertLabel (SR.double.vert (SR.double.toMapEquiv (SR.bigonFlag e)).1) = some v
        have h' : SR.double.vert (SR.double.toMapEquiv (SR.bigonFlag e)).1 = SR.vert (e, true) := by
          dsimp only [double]
          change SR.vert (SR.doubleFlagEquiv (SR.bigonFlag e)).1.1 = _
          simp [bigonFlag]
        rw [h', h1]
      · change vertLabel (SR.double.vert
          (SR.double.toMapEquiv (SR.double.toMap.faceStep (SR.bigonFlag e))).1) = some u
        rw [bigonFlag_faceStep_one]
        have h' : SR.double.vert (SR.double.toMapEquiv
            (SR.doubleFlagEquiv.symm (((e, false), true), false))).1 = SR.vert (e, false) := by
          dsimp only [double]
          change SR.vert (SR.doubleFlagEquiv
            (SR.doubleFlagEquiv.symm (((e, false), true), false))).1.1 = _
          simp
        rw [h', h0]
  have hrot := NodeMap.appearsAround_rotate hcl 1 hvu
  simpa using hrot

end SignedRotation

end Double

/-! ## Step C4: Assembling a cylindrical rendition from a doubled sphere rotation -/

section RenditionFromRotation

/-- Build a valid cylindrical rendition of depth at most `d` for a simple society `S` from:
* an all-positive valid connected sphere `SignedRotation` `SR` (`SR.toMap.eulerChar = 2`),
* a partial vertex labelling `vertLabel : Fin SR.n → Option ℕ` whose labeled vertices are a set
  `V₂ ⊆ {v | v < S.graph.n}`,
* a partition of `S`'s edges into vortex edges `E₁` (on vortex vertices `V₁` and cyclic terminal
  list `Ω₁` with `V₁ ∩ V₂ = Ω₁`) and planar edges `E₂` mapped injectively into `Fin SR.m` with
  matching endpoints,
* two distinct faces `f_out` and `f_in` of `SR.toMap` carrying `S.sites` and `Ω₁` respectively,
* and the depth bound `d` on transactions of the vortex society `(V₁, E₁, Ω₁)`. -/
theorem exists_cylindrical_rendition_of_rotation {S : Society} (hS : S.IsValid)
    (hsimp : S.graph.IsSimple)
    (SR : SignedRotation) (hV : SR.IsValid) (hC : SR.IsConnected)
    (hpos : ∀ e, SR.sign e = true) (heuler : SR.toMap.eulerChar = 2)
    (vertLabel : Fin SR.n → Option ℕ)
    (hlab_inj : ∀ u₁ u₂ v, vertLabel u₁ = some v → vertLabel u₂ = some v → u₁ = u₂)
    (V₁ : List ℕ) (E₁ : List ℕ) (Ω₁ : List ℕ) (E₂ : List ℕ)
    (hΩ₁_nodup : Ω₁.Nodup)
    (hΩ₁_sub_V₁ : ∀ v ∈ Ω₁, v ∈ V₁)
    (hV₁_lt : ∀ v ∈ V₁, v < S.graph.n)
    (hV₂_lt : ∀ u v, vertLabel u = some v → v < S.graph.n)
    (hV_cover : ∀ v < S.graph.n, (∃ u, vertLabel u = some v) ∨ v ∈ V₁)
    (hinter : ∀ v, v ∈ V₁ → (∃ u, vertLabel u = some v) → v ∈ Ω₁)
    (hE₁_ends : ∀ j ∈ E₁, ∃ h : j < S.graph.m,
      (S.graph.edge ⟨j, h⟩).1 ∈ V₁ ∧ (S.graph.edge ⟨j, h⟩).2 ∈ V₁)
    (hE₂_nodup : E₂.Nodup)
    (hE_part : ∀ j < S.graph.m, (j ∈ E₁ ∧ j ∉ E₂) ∨ (j ∉ E₁ ∧ j ∈ E₂))
    (edgeMap : ∀ j ∈ E₂, Fin SR.m)
    (hedgeMap_inj : ∀ j₁ (h1 : j₁ ∈ E₂) j₂ (h2 : j₂ ∈ E₂), edgeMap j₁ h1 = edgeMap j₂ h2 → j₁ = j₂)
    (hedgeMap_ends : ∀ j (hj : j ∈ E₂), ∃ h : j < S.graph.m,
      (vertLabel (SR.vert (edgeMap j hj, false)) = some (S.graph.edge ⟨j, h⟩).1 ∧
       vertLabel (SR.vert (edgeMap j hj, true)) = some (S.graph.edge ⟨j, h⟩).2) ∨
      (vertLabel (SR.vert (edgeMap j hj, false)) = some (S.graph.edge ⟨j, h⟩).2 ∧
       vertLabel (SR.vert (edgeMap j hj, true)) = some (S.graph.edge ⟨j, h⟩).1))
    (f_out f_in : Fin SR.toMap.F)
    (hne_face : ¬ SR.toMap.SameFace f_out f_in)
    (hout : (SR.toNodeMap vertLabel).AppearsAround f_out S.sites)
    (hin : (SR.toNodeMap vertLabel).AppearsAround f_in Ω₁)
    {d : ℕ}
    (hdepth : ∀ T : Transaction,
      T.IsTransactionIn S.graph {v | v ∈ V₁} {j | j ∈ E₁} Ω₁ → T.paths.length ≤ d) :
    ∃ R : Rendition, R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d := by
  let M : NodeMap := SR.double.toNodeMap vertLabel
  have hM_valid : M.IsValid :=
    SR.double.toNodeMap_isValid (SR.double_isValid hV) (SR.double_isConnected hC) hlab_inj
  have hM_euler : M.eulerChar = 2 := by
    change SR.double.toMap.eulerChar = 2
    rw [SR.double_eulerChar hV hpos, heuler]
  have hIsNode_iff : ∀ v, M.IsNode v ↔ ∃ u : Fin SR.n, vertLabel u = some v := by
    intro v
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨SR.double.vert (SR.double.toMapEquiv x).1, hx⟩
    · rintro ⟨u, hu⟩
      obtain ⟨d₀, hd₀⟩ := (SR.double_isValid hV).2.1 u
      exact ⟨SR.double.toMapEquiv.symm (d₀, false), by simp [M, SignedRotation.toNodeMap, hd₀, hu]⟩
  -- Build the center cell `c₀` and one ordinary 2-terminal cell per edge in `E₂`
  let c₀ : Cell := ⟨Ω₁, V₁, E₁, (SR.oldFlag f_in).1⟩
  let edgeCell : (i : Fin E₂.length) → Cell := fun i =>
    let j := E₂[i]
    let hj : j ∈ E₂ := List.getElem_mem i.2
    let hjm : j < S.graph.m := (hedgeMap_ends j hj).choose
    let e := S.graph.edge ⟨j, hjm⟩
    ⟨[e.1, e.2], [e.1, e.2], [j], (SR.bigonFlag (edgeMap j hj)).1⟩
  let R : Rendition := ⟨M, (SR.oldFlag f_out).1, c₀ :: List.ofFn edgeCell, 0⟩
  have hR_cells_len : R.cells.length = 1 + E₂.length := by simp [R]; omega
  refine ⟨R, ?_, ?_, ?_⟩
  · -- `R.IsRendition S`
    refine ⟨hM_valid, hM_euler, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `∀ v, M.IsNode v → v < S.graph.n`
      intro v hv
      obtain ⟨u, hu⟩ := (hIsNode_iff v).mp hv
      exact hV₂_lt u v hu
    · -- Outer face carries `S.sites`
      exact ⟨(SR.oldFlag f_out).2, SR.double_toNodeMap_appearsAround_old hpos hout⟩
    · -- Each cell has nodup terminals ⊆ verts < n and appears around its face
      intro c hc
      simp only [R, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩
      · exact ⟨hΩ₁_nodup, hΩ₁_sub_V₁, hV₁_lt, (SR.oldFlag f_in).2,
          SR.double_toNodeMap_appearsAround_old hpos hin⟩
      · dsimp only [edgeCell]
        set j := E₂[i]
        have hj : j ∈ E₂ := List.getElem_mem i.2
        have hspec := (hedgeMap_ends j hj).choose_spec
        set hjm := (hedgeMap_ends j hj).choose
        set e := S.graph.edge ⟨j, hjm⟩
        have hne_ends : e.1 ≠ e.2 := hsimp.2.1 e (List.getElem_mem hjm)
        have he_lt : e.1 < S.graph.n ∧ e.2 < S.graph.n := hS.1 e (List.getElem_mem hjm)
        refine ⟨by simp [hne_ends], fun _ h => h, ?_, (SR.bigonFlag (edgeMap j hj)).2, ?_⟩
        · intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact he_lt.1
          · exact he_lt.2
        · rcases hspec with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact SR.double_toNodeMap_appearsAround_bigon hV hC h0 h1
          · have ha := SR.double_toNodeMap_appearsAround_bigon hV hC h0 h1
            have hrot := NodeMap.appearsAround_rotate hM_valid.1 1 ha
            have hrot' : M.AppearsAround (SR.bigonFlag (edgeMap j hj)) [e.1, e.2] := by
              simpa using hrot
            exact hrot'
    · -- Every cell's face differs from the outer face
      intro c hc hcf hof
      simp only [R, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩
      · intro hsf
        exact hne_face ((SR.double_sameFace_old_iff hpos f_out f_in).mp hsf.symm)
      · exact SR.double_not_sameFace_bigon_old hpos (edgeMap E₂[i] (List.getElem_mem i.2)) f_out
    · -- Distinct cells occupy distinct faces
      intro i j hij hi hj
      rcases i with ⟨i, hi_len⟩
      rcases j with ⟨j, hj_len⟩
      have hij' : i ≠ j := fun h => hij (Fin.ext h)
      cases i with
      | zero =>
        cases j with
        | zero => exact (hij' rfl).elim
        | succ j' =>
          have hj'' : j' < E₂.length := by simpa [R] using hj_len
          intro hsf
          have hsf' : SR.double.toMap.SameFace
              (SR.bigonFlag (edgeMap E₂[j'] (List.getElem_mem hj'')))
              (SR.oldFlag f_in) := by
            unfold Map.SameFace at hsf ⊢
            simpa [R, M, c₀, edgeCell, SignedRotation.toNodeMap] using hsf.symm
          exact SR.double_not_sameFace_bigon_old hpos _ _ hsf'
      | succ i' =>
        have hi'' : i' < E₂.length := by simpa [R] using hi_len
        cases j with
        | zero =>
          intro hsf
          have hsf' : SR.double.toMap.SameFace
              (SR.bigonFlag (edgeMap E₂[i'] (List.getElem_mem hi'')))
              (SR.oldFlag f_in) := by
            simpa [R, M, c₀, edgeCell, SignedRotation.toNodeMap, Fin.eta] using hsf
          exact SR.double_not_sameFace_bigon_old hpos _ _ hsf'
        | succ j' =>
          have hj'' : j' < E₂.length := by simpa [R] using hj_len
          intro hsf
          have hsf' : SR.double.toMap.SameFace
              (SR.bigonFlag (edgeMap E₂[i'] (List.getElem_mem hi'')))
              (SR.bigonFlag (edgeMap E₂[j'] (List.getElem_mem hj''))) := by
            simpa [R, M, edgeCell, SignedRotation.toNodeMap, Fin.eta] using hsf
          have heq_e := (SR.double_sameFace_bigon_iff hpos _ _).mp hsf'
          have heq_j := hedgeMap_inj _ (List.getElem_mem hi'') _ (List.getElem_mem hj'') heq_e
          have heq_idx := (List.Nodup.getElem_inj_iff hE₂_nodup).mp heq_j
          exact hij' (by omega)
    · -- Every edge in every cell is valid and has both ends in `c.verts`
      intro c hc j hj
      simp only [R, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩
      · exact hE₁_ends j hj
      · simp only [edgeCell, List.mem_singleton] at hj
        subst hj
        refine ⟨(hedgeMap_ends E₂[i] (List.getElem_mem i.2)).choose, ?_, ?_⟩ <;> simp [edgeCell]
    · -- Every edge `j < S.graph.m` belongs to a unique cell
      intro j hj
      rcases hE_part j hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
      · refine ⟨⟨0, by simp [R]⟩, by simpa [R, c₀] using hj1, ?_⟩
        intro i' hi'
        rcases i' with ⟨i', hi'_len⟩
        cases i' with
        | zero => rfl
        | succ k =>
          have hk : k < E₂.length := by simpa [R] using hi'_len
          have hmem : j = E₂[k] := by simpa [R, edgeCell] using hi'
          exact (hj2 (hmem ▸ List.getElem_mem hk)).elim
      · obtain ⟨k, hk, hEk⟩ := List.getElem_of_mem hj2
        refine ⟨⟨k + 1, by simp [R]; omega⟩, by simpa [R, edgeCell] using hEk.symm, ?_⟩
        intro i' hi'
        rcases i' with ⟨i', hi'_len⟩
        cases i' with
        | zero => exact (hj1 (by simpa [R, c₀] using hi')).elim
        | succ k' =>
          have hk' : k' < E₂.length := by simpa [R] using hi'_len
          have hmem : j = E₂[k'] := by simpa [R, edgeCell] using hi'
          have heq : k' = k := (List.Nodup.getElem_inj_iff hE₂_nodup).mp (hmem.symm.trans hEk.symm)
          exact Fin.ext (show k' + 1 = k + 1 by omega)
    · -- Every vertex `< S.graph.n` is a node or lies in some cell
      intro v hv
      rcases hV_cover v hv with ⟨u, hu⟩ | hv1
      · exact Or.inl ((hIsNode_iff v).mpr ⟨u, hu⟩)
      · exact Or.inr ⟨c₀, by simp [R], hv1⟩
    · -- Every node in a cell is a terminal of that cell
      intro c hc v hv hnode
      simp only [R, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩
      · exact hinter v hv ((hIsNode_iff v).mp hnode)
      · exact hv
    · -- Any vertex in two distinct cells is a node
      intro i j hij v hvi hvj
      have hcell_isNode : ∀ k : Fin E₂.length, v ∈ (edgeCell k).verts → M.IsNode v := by
        intro k hvk
        have hspec := (hedgeMap_ends E₂[k] (List.getElem_mem k.2)).choose_spec
        simp only [edgeCell, List.mem_cons, List.not_mem_nil, or_false] at hvk
        rw [hIsNode_iff]
        rcases hspec with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rcases hvk with rfl | rfl
          · exact ⟨_, h0⟩
          · exact ⟨_, h1⟩
        · rcases hvk with rfl | rfl
          · exact ⟨_, h1⟩
          · exact ⟨_, h0⟩
      rcases i with ⟨i, hi_len⟩
      rcases j with ⟨j, hj_len⟩
      have hij' : i ≠ j := fun h => hij (Fin.ext h)
      cases i with
      | zero =>
        cases j with
        | zero => exact (hij' rfl).elim
        | succ j' =>
          have hj'' : j' < E₂.length := by simpa [R] using hj_len
          exact hcell_isNode ⟨j', hj''⟩ (by simpa [R] using hvj)
      | succ i' =>
        have hi'' : i' < E₂.length := by simpa [R] using hi_len
        exact hcell_isNode ⟨i', hi''⟩ (by simpa [R] using hvi)
  · -- `R.IsCylindrical`
    refine ⟨by simp [R], ?_⟩
    intro ⟨i, hi⟩ hne0
    cases i with
    | zero => exact (hne0 rfl).elim
    | succ k =>
      have hk : k < E₂.length := by simpa [R] using hi
      simp [R, edgeCell]
  · -- `R.DepthAtMost S d`
    intro c hc h4 T hT
    simp only [R, List.mem_cons, List.mem_ofFn] at hc
    rcases hc with rfl | ⟨i, rfl⟩
    · exact hdepth T hT
    · simp [edgeCell] at h4

end RenditionFromRotation

end MinorDecomp

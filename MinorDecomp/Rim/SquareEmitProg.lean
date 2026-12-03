module

public import MinorDecomp.Rim.SquareTemplates

/-!
# Verified Word-RAM runtime emitter for `squareGridDynFormula p`

This file implements and verifies `squareEmitMod : Module String`, a single deterministic
Word-RAM module (independent of `d`, `b`, and `p`) whose entry `emitSquareGridDyn` writes
`(squareGridDynFormula p).encode` at address `q` in polynomial time and space `O(p^8)`:

* `squareGridDynFormula_encode_length_le`: explicit polynomial length bound
  `(squareGridDynFormula p).encode.length ≤ squareEmitLenBound p`.
* `msoToDyn_compile_bounds`: generic structural bound on `EmitAtom.eval` and `EmitAtom.constVal`
  for `compileDynVS`, avoiding unfolding `noK5NoK33In`.
* `ringVertProc`, `emitSqPrefix`, `emitSqC12`, `emitSqC3`, `emitSqC456`, `emitSqC78`,
  `emitSquareGridDyn`, and `squareEmitMod_meets`.
-/

@[expose] public section

open WordRAM WordRAM.Sep MinorDecomp.Mso MinorDecomp.Dyn

namespace MinorDecomp

/-! ## Polynomial length bound and template word bounds -/

/-- Constant overhead of `(squareGridDynFormula p).encode` (opaque in `tplC9to11.length`). -/
def sqStaticLen : ℕ :=
  sqHdr.length + tplC4Hdr.length + tplC56.length + tplC9to11.length + 30

/-- Maximum length of the six iterated clause templates. -/
def sqTplMax : ℕ :=
  max tplVConnC.length
    (max tplVDisjC.length
      (max tplEdgeBetwC.length
        (max tplSegConnC.length
          (max tplUniqEdgeC.length tplNoEdgeC.length))))

/-- Explicit polynomial upper bound (`O(p^8)`) on `(squareGridDynFormula p).encode.length`. -/
def squareEmitLenBound (p : ℕ) : ℕ :=
  let h := hParam p
  let N := h * h
  let L := ringLen h 0
  sqStaticLen + 2 * (N + 3) + 7 * L +
    (N + N * N + 2 * N + L + L + L * L) * sqTplMax

private lemma flatMap_length_le_mul {α β : Type*} (l : List α) (f : α → List β) (K : ℕ)
    (hK : ∀ x ∈ l, (f x).length ≤ K) :
    (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := hK a (List.mem_cons_self ..)
    have htl := ih (fun x hx => hK x (List.mem_cons_of_mem a hx))
    have : (tl.length + 1) * K = tl.length * K + K := Nat.succ_mul _ _
    wr_omega

private lemma flatMap_length_eq_mul {α β : Type*} (l : List α) (f : α → List β) (K : ℕ)
    (hK : ∀ x ∈ l, (f x).length = K) :
    (l.flatMap f).length = l.length * K := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hK a (List.mem_cons_self ..), ih (fun x hx => hK x (List.mem_cons_of_mem a hx)),
      Nat.succ_mul, Nat.add_comm]

theorem grid_edges_length_le (h : ℕ) : (grid h h).edges.length ≤ 2 * (h * h) := by
  simp only [grid, List.length_append]
  have h1 : ((List.range h).flatMap fun i =>
      (List.range (h - 1)).map fun j => (gridVertex h i j, gridVertex h i (j + 1))).length ≤ h * h := by
    calc _ ≤ (List.range h).length * (h - 1) :=
          flatMap_length_le_mul _ _ _ (fun _ _ => by simp)
      _ = h * (h - 1) := by simp
      _ ≤ h * h := Nat.mul_le_mul_left h (Nat.sub_le h 1)
  have h2 : ((List.range (h - 1)).flatMap fun i =>
      (List.range h).map fun j => (gridVertex h i j, gridVertex h (i + 1) j)).length ≤ h * h := by
    calc _ ≤ (List.range (h - 1)).length * h :=
          flatMap_length_le_mul _ _ _ (fun _ _ => by simp)
      _ = (h - 1) * h := by simp
      _ ≤ h * h := Nat.mul_le_mul_right h (Nat.sub_le h 1)
  wr_omega

/-- Explicit polynomial size bound `(squareGridDynFormula p).encode.length ≤ squareEmitLenBound p`. -/
theorem squareGridDynFormula_encode_length_le (p : ℕ) :
    (squareGridDynFormula p).encode.length ≤ squareEmitLenBound p := by
  rw [squareGridDynFormula_encode_eq p]
  dsimp only [squareEmitLenBound, sqStaticLen]
  wr_set h := hParam p
  wr_set N := h * h
  wr_set L := ringLen h 0
  wr_set cIdx := gridVertex h (gridCenterRow p) (gridCenterRow p)
  have hM1 : tplVConnC.length ≤ sqTplMax := le_max_left _ _
  have hM2 : tplVDisjC.length ≤ sqTplMax := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM3 : tplEdgeBetwC.length ≤ sqTplMax :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM4 : tplSegConnC.length ≤ sqTplMax :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hM5 : tplUniqEdgeC.length ≤ sqTplMax :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hM6 : tplNoEdgeC.length ≤ sqTplMax :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hp1 : ((List.range (N + 3)).flatMap fun i => [11, 1 + i]).length = 2 * (N + 3) := by
    rw [flatMap_length_eq_mul _ _ 2 (fun _ _ => rfl), List.length_range, Nat.mul_comm]
  have hc1 : (sqC1Words N).length ≤ 3 + N * sqTplMax := by
    unfold sqC1Words; simp only [List.length_cons, List.length_append, List.length_nil]
    have hle := flatMap_length_le_mul (List.range N)
      (fun g => tplVConnC.map (EmitAtom.eval (N - g) 0 (N + 4))) sqTplMax
      (fun _ _ => by simp [hM1])
    simp only [List.length_range] at hle; wr_omega
  have hc2 : (sqC2Words N).length ≤ 3 + N * N * sqTplMax := by
    unfold sqC2Words; simp only [List.length_cons, List.length_append, List.length_nil]
    have hle := flatMap_length_le_mul (List.range N)
      (fun g₁ => (List.range N).flatMap fun g₂ =>
        if g₁ < g₂ then tplVDisjC.map (EmitAtom.eval (N - g₁) (N - g₂) 0) else [])
      (N * sqTplMax) (fun g₁ _ => by
        have h2 := flatMap_length_le_mul (List.range N)
          (fun g₂ => if g₁ < g₂ then tplVDisjC.map (EmitAtom.eval (N - g₁) (N - g₂) 0) else [])
          sqTplMax (fun _ _ => by split_ifs <;> simp [hM2])
        simpa using h2)
    simp only [List.length_range, ← Nat.mul_assoc] at hle; wr_omega
  have hc3 : (sqC3Words h N).length ≤ 3 + 2 * N * sqTplMax := by
    unfold sqC3Words; simp only [List.length_cons, List.length_append, List.length_nil]
    have hle := flatMap_length_le_mul (grid h h).edges
      (fun e => tplEdgeBetwC.map (EmitAtom.eval (N - e.1) (N - e.2) 0)) sqTplMax
      (fun _ _ => by simp [hM3])
    have he := grid_edges_length_le h
    have hmul : (grid h h).edges.length * sqTplMax ≤ (2 * N) * sqTplMax :=
      Nat.mul_le_mul_right sqTplMax he
    wr_omega
  have hc4 : (sqC4Words h N L).length = tplC4Hdr.length + 7 * L + 1 := by
    unfold sqC4Words; simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    rw [flatMap_length_eq_mul _ _ 7 (fun _ _ => rfl), List.length_range, Nat.mul_comm]
  have hc56 : (sqC56Words N).length = tplC56.length := by simp [sqC56Words]
  have hc7 : (sqC7Words h N L).length ≤ 3 + L * sqTplMax := by
    unfold sqC7Words; simp only [List.length_cons, List.length_append, List.length_nil]
    have hle := flatMap_length_le_mul (List.range L)
      (fun k => tplSegConnC.map (EmitAtom.eval (N + 1) (N - ringVert h 0 k) (N + 4))) sqTplMax
      (fun _ _ => by simp [hM4])
    simp only [List.length_range] at hle; wr_omega
  have hc8a : (sqC8aWords h N L).length ≤ 3 + L * sqTplMax := by
    unfold sqC8aWords; simp only [List.length_cons, List.length_append, List.length_nil]
    have hle := flatMap_length_le_mul (List.range L)
      (fun k => tplUniqEdgeC.map (EmitAtom.eval (N - ringVert h 0 k)
        (N - ringVert h 0 ((k + 1) % L)) 0)) sqTplMax
      (fun _ _ => by simp [hM5])
    simp only [List.length_range] at hle; wr_omega
  have hc8b : (sqC8bWords h N L).length ≤ 3 + L * L * sqTplMax := by
    unfold sqC8bWords; simp only [List.length_cons, List.length_append, List.length_nil]
    have hle := flatMap_length_le_mul (List.range L)
      (fun k₁ => (List.range L).flatMap fun k₂ =>
        if k₁ < k₂ ∧ k₂ ≠ (k₁ + 1) % L ∧ k₁ ≠ (k₂ + 1) % L then
          tplNoEdgeC.map (EmitAtom.eval (N - ringVert h 0 k₁) (N - ringVert h 0 k₂) 0) else [])
      (L * sqTplMax) (fun k₁ _ => by
        have h2 := flatMap_length_le_mul (List.range L)
          (fun k₂ => if k₁ < k₂ ∧ k₂ ≠ (k₁ + 1) % L ∧ k₁ ≠ (k₂ + 1) % L then
            tplNoEdgeC.map (EmitAtom.eval (N - ringVert h 0 k₁) (N - ringVert h 0 k₂) 0) else [])
          sqTplMax (fun _ _ => by split_ifs <;> simp [hM6])
        simpa using h2)
    simp only [List.length_range, ← Nat.mul_assoc] at hle; wr_omega
  have hc9 : (sqC9to11Words N cIdx).length = tplC9to11.length := by simp [sqC9to11Words]
  simp only [List.length_append, List.length_cons, List.length_nil, hp1, hc4, hc56, hc9]
  have hdist : (N + N * N + 2 * N + L + L + L * L) * sqTplMax =
      N * sqTplMax + N * N * sqTplMax + 2 * N * sqTplMax +
      L * sqTplMax + L * sqTplMax + L * L * sqTplMax := by
    simp only [Nat.add_mul]
  wr_omega

/-- Generic structural bound on `eval` and `constVal` for `compileDynVS fVS (msoToDyn φ)`. -/
theorem msoToDyn_compile_bounds {nv ne nV nE : ℕ} (φ : Mso.Formula 2 1 nv ne nV nE)
    (fVS : ℕ → EmitAtom) {a b c M C : ℕ}
    (hM : 13 ≤ M) (hC : 13 ≤ C)
    (hnv : nv + φ.qDepth < M ∧ nv + φ.qDepth < C)
    (hne : ne + φ.qDepth < M ∧ ne + φ.qDepth < C)
    (hnE : nE + φ.qDepth < M ∧ nE + φ.qDepth < C)
    (hfVS : ∀ X < nV + φ.qDepth, (fVS X).eval a b c < M ∧ (fVS X).constVal < C) :
    ∀ x ∈ compileDynVS fVS (msoToDyn φ), x.eval a b c < M ∧ x.constVal < C := by
  induction φ with
  | vEq u v =>
    intro x hx; simp [msoToDyn, compileDynVS] at hx
    rcases hx with rfl | rfl | rfl <;> simp [EmitAtom.eval, EmitAtom.constVal] <;> wr_omega
  | eEq u v =>
    intro x hx; simp [msoToDyn, compileDynVS] at hx
    rcases hx with rfl | rfl | rfl <;> simp [EmitAtom.eval, EmitAtom.constVal] <;> wr_omega
  | inc u e =>
    intro x hx; simp [msoToDyn, compileDynVS] at hx
    rcases hx with rfl | rfl | rfl <;> simp [EmitAtom.eval, EmitAtom.constVal] <;> wr_omega
  | vLab col u =>
    intro x hx; dsimp only [msoToDyn] at hx; split_ifs at hx <;> simp [compileDynVS] at hx
    · rcases hx with rfl | rfl | rfl <;> simp [EmitAtom.eval, EmitAtom.constVal] <;> wr_omega
    · rcases hx with rfl | rfl | rfl | rfl <;> simp [EmitAtom.eval, EmitAtom.constVal] <;> wr_omega
  | eLab _ _ =>
    intro x hx; simp [msoToDyn, compileDynVS] at hx
    rcases hx with rfl | rfl <;> simp [EmitAtom.eval, EmitAtom.constVal] <;> wr_omega
  | vMem u X =>
    intro x hx; simp [msoToDyn, compileDynVS] at hx
    rcases hx with rfl | rfl | rfl
    · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
    · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
    · exact hfVS _ (by wr_omega)
  | eMem e Y =>
    intro x hx; simp [msoToDyn, compileDynVS] at hx
    rcases hx with rfl | rfl | rfl <;> simp [EmitAtom.eval, EmitAtom.constVal] <;> wr_omega
  | bot =>
    intro x hx; simp [msoToDyn, compileDynVS] at hx; subst hx
    simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
  | neg φ ih =>
    intro x hx; simp only [msoToDyn, compileDynVS, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
    · exact ih hnv hne hnE hfVS x hx
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro x hx; simp only [msoToDyn, compileDynVS, List.mem_cons, List.mem_append] at hx
    have hq1 : φ₁.qDepth ≤ (φ₁.and φ₂).qDepth := Nat.le_max_left _ _
    have hq2 : φ₂.qDepth ≤ (φ₁.and φ₂).qDepth := Nat.le_max_right _ _
    rcases hx with rfl | hx | hx
    · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
    · exact ih₁ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩
        (fun X hX => hfVS X (by wr_omega)) x hx
    · exact ih₂ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩
        (fun X hX => hfVS X (by wr_omega)) x hx
  | exV φ ih =>
    intro x hx; simp only [msoToDyn, compileDynVS, List.mem_cons] at hx
    have hqd : (Mso.Formula.exV φ).qDepth = φ.qDepth + 1 := rfl
    rcases hx with rfl | rfl | hx
    · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
    · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
    · exact ih ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩
        (fun X hX => hfVS X (by wr_omega)) x hx
  | exE φ ih =>
    intro x hx; simp only [msoToDyn, compileDynVS, List.mem_cons] at hx
    have hqd : (Mso.Formula.exE φ).qDepth = φ.qDepth + 1 := rfl
    rcases hx with rfl | rfl | hx
    · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
    · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
    · exact ih ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩
        (fun X hX => hfVS X (by wr_omega)) x hx
  | exVS φ ih =>
    intro x hx; simp only [msoToDyn, compileDynVS, List.mem_cons] at hx
    have hqd : (Mso.Formula.exVS φ).qDepth = φ.qDepth + 1 := rfl
    rcases hx with rfl | rfl | hx
    · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
    · exact hfVS _ (by wr_omega)
    · exact ih ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩
        (fun X hX => hfVS X (by wr_omega)) x hx
  | exES φ ih =>
    intro x hx; simp only [msoToDyn, compileDynVS, List.mem_cons] at hx
    have hqd : (Mso.Formula.exES φ).qDepth = φ.qDepth + 1 := rfl
    rcases hx with rfl | rfl | hx
    · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
    · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
    · exact ih ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩
        (fun X hX => hfVS X (by wr_omega)) x hx

theorem sqHdr_lt_32 : ∀ x ∈ sqHdr, x < 32 := by decide

private lemma protoC9to11_qDepth_lt : protoC9to11.qDepth < 20 := by decide

theorem tplVConnC_bounds {a c M : ℕ} (ha : a < M) (hc : c + 12 < M) (hM : 20 ≤ M) :
    ∀ x ∈ tplVConnC, x.eval a 0 c < M ∧ x.constVal < M := by
  intro x hx; simp only [tplVConnC, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
  · have hq : protoVConn.qDepth < 10 := by decide
    refine msoToDyn_compile_bounds protoVConn fVSVConn (by wr_omega) (by wr_omega)
      ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ (fun X hX => ?_) x hx
    cases X with
    | zero => simp [fVSVConn, EmitAtom.eval, EmitAtom.constVal]; wr_omega
    | succ k => simp [fVSVConn, EmitAtom.eval, EmitAtom.constVal]; wr_omega

theorem tplVDisjC_bounds {a b M : ℕ} (ha : a < M) (hb : b < M) (hM : 20 ≤ M) :
    ∀ x ∈ tplVDisjC, x.eval a b 0 < M ∧ x.constVal < M := by
  intro x hx; simp only [tplVDisjC, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
  · have hq : protoVDisj.qDepth < 10 := by decide
    refine msoToDyn_compile_bounds protoVDisj fVS2 (by wr_omega) (by wr_omega)
      ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ (fun X hX => ?_) x hx
    match X with
    | 0 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega
    | 1 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega
    | k + 2 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega

theorem tplEdgeBetwC_bounds {a b M : ℕ} (ha : a < M) (hb : b < M) (hM : 20 ≤ M) :
    ∀ x ∈ tplEdgeBetwC, x.eval a b 0 < M ∧ x.constVal < M := by
  intro x hx; simp only [tplEdgeBetwC, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
  · have hq : protoEdgeBetw.qDepth < 10 := by decide
    refine msoToDyn_compile_bounds protoEdgeBetw fVS2 (by wr_omega) (by wr_omega)
      ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ (fun X hX => ?_) x hx
    match X with
    | 0 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega
    | 1 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega
    | k + 2 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega

theorem tplC4Hdr_bounds {a M : ℕ} (ha : a < M) (hM : 20 ≤ M) :
    ∀ x ∈ tplC4Hdr, x.eval a 0 0 < M ∧ x.constVal < M := by
  intro x hx
  simp only [tplC4Hdr, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [EmitAtom.eval, EmitAtom.constVal] <;> wr_omega

theorem tplC56_bounds {a M : ℕ} (ha : a < M) (hM : 20 ≤ M) :
    ∀ x ∈ tplC56, x.eval a 0 0 < M ∧ x.constVal < M := by
  intro x hx; simp only [tplC56, List.mem_append, List.mem_cons] at hx
  have hq5 : protoC5.qDepth < 10 := by decide
  have hq6 : protoC6.qDepth < 10 := by decide
  rcases hx with (rfl | hx) | (rfl | hx)
  · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
  · refine msoToDyn_compile_bounds protoC5 fVS1 (by wr_omega) (by wr_omega)
      ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ (fun X hX => ?_) x hx
    cases X <;> simp [fVS1, EmitAtom.eval, EmitAtom.constVal] <;> wr_omega
  · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
  · refine msoToDyn_compile_bounds protoC6 fVS1 (by wr_omega) (by wr_omega)
      ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ (fun X hX => ?_) x hx
    cases X <;> simp [fVS1, EmitAtom.eval, EmitAtom.constVal] <;> wr_omega

theorem tplSegConnC_bounds {a b c M : ℕ} (ha : a < M) (hb : b < M) (hc : c + 12 < M) (hM : 20 ≤ M) :
    ∀ x ∈ tplSegConnC, x.eval a b c < M ∧ x.constVal < M := by
  intro x hx; simp only [tplSegConnC, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
  · have hq : protoSegConn.qDepth < 10 := by decide
    refine msoToDyn_compile_bounds protoSegConn fVS2 (by wr_omega) (by wr_omega)
      ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ (fun X hX => ?_) x hx
    match X with
    | 0 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega
    | 1 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega
    | k + 2 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega

theorem tplUniqEdgeC_bounds {a b M : ℕ} (ha : a < M) (hb : b < M) (hM : 20 ≤ M) :
    ∀ x ∈ tplUniqEdgeC, x.eval a b 0 < M ∧ x.constVal < M := by
  intro x hx; simp only [tplUniqEdgeC, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
  · have hq : protoUniqEdge.qDepth < 10 := by decide
    refine msoToDyn_compile_bounds protoUniqEdge fVS2 (by wr_omega) (by wr_omega)
      ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ (fun X hX => ?_) x hx
    match X with
    | 0 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega
    | 1 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega
    | k + 2 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega

theorem tplNoEdgeC_bounds {a b M : ℕ} (ha : a < M) (hb : b < M) (hM : 20 ≤ M) :
    ∀ x ∈ tplNoEdgeC, x.eval a b 0 < M ∧ x.constVal < M := by
  intro x hx; simp only [tplNoEdgeC, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [EmitAtom.eval, EmitAtom.constVal]; wr_omega
  · have hq : protoNoEdge.qDepth < 10 := by decide
    refine msoToDyn_compile_bounds protoNoEdge fVS2 (by wr_omega) (by wr_omega)
      ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ (fun X hX => ?_) x hx
    match X with
    | 0 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega
    | 1 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega
    | k + 2 => simp [fVS2, EmitAtom.eval, EmitAtom.constVal]; wr_omega

theorem tplC9to11_bounds {a b c M : ℕ} (ha : a + 2 < M) (hb : b < M) (hc : c + 25 < M) (hM : 32 ≤ M) :
    ∀ x ∈ tplC9to11, x.eval a b c < M ∧ x.constVal < M := by
  have hq := protoC9to11_qDepth_lt
  refine msoToDyn_compile_bounds protoC9to11 fVS9to11 (by wr_omega) (by wr_omega)
    ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ ⟨by wr_omega, by wr_omega⟩ (fun X hX => ?_)
  match X with
  | 0 => simp [fVS9to11, EmitAtom.eval, EmitAtom.constVal]; wr_omega
  | 1 => simp [fVS9to11, EmitAtom.eval, EmitAtom.constVal]; wr_omega
  | 2 => simp [fVS9to11, EmitAtom.eval, EmitAtom.constVal]; wr_omega
  | 3 => simp [fVS9to11, EmitAtom.eval, EmitAtom.constVal]; wr_omega
  | 4 => simp [fVS9to11, EmitAtom.eval, EmitAtom.constVal]; wr_omega
  | k + 5 => simp [fVS9to11, EmitAtom.eval, EmitAtom.constVal]; wr_omega

private lemma free_split1 (a n : ℕ) :
    Assn.free a (1 + n) = (a ↦ 0) * Assn.free (a + 1) n := by
  rw [Assn.free_add']; simp [Assn.free]

/-! ## Word-RAM helper procedures -/

/-- Compute `ringVert h 0 k` for `5 ≤ h` and `k < 4 * (h - 1)` in `≤ 80` steps. -/
wram_def ringVertProc (h, k) {
  s := h - 1
  if k < s {
    return k
  }
  s2 := 2 * s
  if k < s2 {
    r := k - s
    return r * h + s
  }
  s3 := 3 * s
  if k < s3 {
    c := s3 - k
    return s * h + c
  }
  s4 := 4 * s
  r := s4 - k
  return r * h
}

def ringVertSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (h, k) args =>
    ⌜args = [h, k] ∧ 5 ≤ h ∧ k < ringLen h 0 ∧ h * h < 2 ^ w⌝ * $ (80 : ℤ)
  post := fun (h, k) args v =>
    ⌜args = [h, k] ∧ v = ringVert h 0 k⌝

theorem ringVertProc_meets {w : ℕ} {P : Program} {f : ℕ}
    (hp : P.procs[f]? = some ringVertProc) :
    Meets w P f (ringVertSpec w) := by
  sep_enter ⟨h, k⟩ with hh5 hkL hfit
  have hk4 : k < 4 * (h - 1) := by simpa [ringLen] using hkL
  have h4s : 4 * (h - 1) < h * h := by
    have : 4 * (h - 1) + 4 = 4 * h := by wr_omega
    wr_nlinarith
  have hhlt : h < 2 ^ w := by wr_nlinarith
  sep_step; sep_step
  · have hr : ringVert h 0 k = k := by
      simp [ringVert, ringCoord, gridVertex, show k < h - 1 by wr_omega]
    sep_run
  · sep_step; sep_step; sep_step
    · have hkm : k - (h - 1) < h := by wr_omega
      have hr : ringVert h 0 k = (k - (h - 1)) * h + (h - 1) := by
        simp [ringVert, ringCoord, gridVertex, show ¬ k < h - 1 by wr_omega, show k < 2 * (h - 1) by wr_omega]
      have hle_hh : (k - (h - 1)) * h + h ≤ h * h := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right h (by wr_omega)
      have hfit1 : (k - (h - 1)) * h < 2 ^ w := by wr_omega
      have hfit2 : (k - (h - 1)) * h + (h - 1) < 2 ^ w := by wr_omega
      sep_run
    · sep_step; sep_step; sep_step
      · have hr : ringVert h 0 k = (h - 1) * h + (3 * (h - 1) - k) := by
          simp only [ringVert, ringCoord, gridVertex, show ¬ k < h - 1 by wr_omega,
            show ¬ k < 2 * (h - 1) by wr_omega, show k < 3 * (h - 1) by wr_omega, ↓reduceIte,
            Nat.mul_zero, Nat.sub_zero, Nat.zero_add]
          congr 1; wr_omega
        have hle_hh : (h - 1) * h + h = h * h := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by wr_omega)]
        have hfit1 : (h - 1) * h < 2 ^ w := by wr_omega
        have hfit2 : (h - 1) * h + (3 * (h - 1) - k) < 2 ^ w := by wr_omega
        sep_run
      · sep_step
        have hr : ringVert h 0 k = (4 * (h - 1) - k) * h := by
          simp only [ringVert, ringCoord, gridVertex, show ¬ k < h - 1 by wr_omega,
            show ¬ k < 2 * (h - 1) by wr_omega, show ¬ k < 3 * (h - 1) by wr_omega, ↓reduceIte,
            Nat.mul_zero, Nat.sub_zero, Nat.zero_add, Nat.add_zero]
          congr 1; wr_omega
        have hlt_hh : (4 * (h - 1) - k) * h < h * h :=
          Nat.mul_lt_mul_of_pos_right (by wr_omega) (by wr_omega)
        have hfit1 : (4 * (h - 1) - k) * h < 2 ^ w := by wr_omega
        sep_run

/-- Emit `sqHdr ++ ((List.range (N + 3)).flatMap fun i => [11, 1 + i]) ++ [12, 0]`. -/
wram_def emitSqPrefix (pHdr : ℕ) (q, N) {
  q := pHdr(q)
  lim := N + 3
  for i in 0 .. lim {
    mem[q] := 11
    q := q + 1
    mem[q] := 1 + i
    q := q + 1
  }
  mem[q] := 12
  q := q + 1
  mem[q] := 0
  q := q + 1
  return q
}

def sqPrefixWords (N : ℕ) : List ℕ :=
  sqHdr ++ ((List.range (N + 3)).flatMap fun i => [11, 1 + i]) ++ [12, 0]

theorem sqPrefixWords_length (N : ℕ) : (sqPrefixWords N).length = sqHdr.length + 2 * (N + 3) + 2 := by
  unfold sqPrefixWords
  rw [List.length_append, List.length_append, flatMap_length_eq_mul _ _ 2 (fun _ _ => rfl),
    List.length_range]; simp; wr_omega

def emitSqPrefixSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (q, N, r) args =>
    ⌜args = [q, N] ∧ q + (sqPrefixWords N).length < 2 ^ w ∧ N + 32 < 2 ^ w⌝ *
    Assn.free q ((sqPrefixWords N).length + r) * $ ((50 * N + 500 : ℕ) : ℤ)
  post := fun (q, N, r) args v =>
    ⌜args = [q, N] ∧ v = q + (sqPrefixWords N).length⌝ *
    Assn.list q (sqPrefixWords N) * Assn.free (q + (sqPrefixWords N).length) r

theorem emitSqPrefix_meets {w : ℕ} {P : Program} {f pHdr : ℕ}
    (hp : P.procs[f]? = some (emitSqPrefix pHdr))
    (hHdr : Meets w P pHdr (emitConstSpec w sqHdr)) :
    Meets w P f (emitSqPrefixSpec w) := by
  sep_enter ⟨q, N, r⟩ with hfit hN32
  have hplen := sqPrefixWords_length N
  have hsh : sqHdr.length = 18 := rfl
  have hfree0 : Assn.free q ((sqPrefixWords N).length + r) =
      Assn.free q (sqHdr.length + (2 * (N + 3) + 2 + r)) := by congr 1; wr_omega
  have hsqw : ∀ x ∈ sqHdr, x < 2 ^ w := fun x hx => lt_trans (sqHdr_lt_32 x hx) (by wr_omega)
  sep_apply hfree0
  sep_step from (q, 2 * (N + 3) + 2 + r)
  sep_step
  have hinit : Assn.free (q + sqHdr.length) (2 * (N + 3) + 2 + r) =
      Assn.list (q + sqHdr.length) ((List.range 0).flatMap fun j => [11, 1 + j]) *
      Assn.free (q + sqHdr.length + 2 * 0) (2 * (N + 3 - 0) + 2 + r) := by simp
  sep_apply hinit
  sep_for fun i =>
    (⟨[q + sqHdr.length + 2 * i, N, N + 3, i], i ≤ N + 3,
      30 * (N + 3 - i) + 40,
      [Assn.list q sqHdr,
       Assn.list (q + sqHdr.length) ((List.range i).flatMap fun j => [11, 1 + j]),
       Assn.free (q + sqHdr.length + 2 * i) (2 * (N + 3 - i) + 2 + r)]⟩ : SInv)
  · have hsplit : Assn.free (q + sqHdr.length + 2 * i) (2 * (N + 3 - i) + 2 + r) =
        (q + sqHdr.length + 2 * i ↦ 0) * (q + sqHdr.length + 2 * i + 1 ↦ 0) *
        Assn.free (q + sqHdr.length + 2 * (i + 1)) (2 * (N + 3 - (i + 1)) + 2 + r) := by
      have heq1 : 2 * (N + 3 - i) + 2 + r = 1 + (1 + (2 * (N + 3 - (i + 1)) + 2 + r)) := by wr_omega
      rw [heq1, free_split1, free_split1]
      have : q + sqHdr.length + 2 * i + 1 + 1 = q + sqHdr.length + 2 * (i + 1) := by wr_omega
      rw [this]; ac_rfl
    sep_apply hsplit
    sep_step; sep_step; sep_step
    have hgrow : Assn.list (q + sqHdr.length) ((List.range i).flatMap fun j => [11, 1 + j]) *
        (q + sqHdr.length + 2 * i ↦ 11) * (q + sqHdr.length + 2 * i + 1 ↦ 1 + i) =
        Assn.list (q + sqHdr.length) ((List.range (i + 1)).flatMap fun j => [11, 1 + j]) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append,
        flatMap_length_eq_mul _ _ 2 (fun _ _ => rfl), List.length_range, Nat.mul_comm i 2]
      simp only [Assn.list_cons, Assn.list_nil, mul_one]; ac_rfl
    sep_apply hgrow
    sep_step
  · have hsplit2 : Assn.free (q + sqHdr.length + 2 * (N + 3)) (2 * (N + 3 - (N + 3)) + 2 + r) =
        (q + sqHdr.length + 2 * (N + 3) ↦ 0) * (q + sqHdr.length + 2 * (N + 3) + 1 ↦ 0) *
        Assn.free (q + (sqPrefixWords N).length) r := by
      rw [show 2 * (N + 3 - (N + 3)) + 2 + r = 1 + (1 + r) by wr_omega, free_split1, free_split1]
      have : q + sqHdr.length + 2 * (N + 3) + 1 + 1 = q + (sqPrefixWords N).length := by wr_omega
      rw [this]; ac_rfl
    sep_apply hsplit2
    sep_step; sep_step; sep_step; sep_step
    have hmerge : Assn.list q sqHdr *
        Assn.list (q + sqHdr.length) ((List.range (N + 3)).flatMap fun j => [11, 1 + j]) *
        (q + sqHdr.length + 2 * (N + 3) ↦ 12) * (q + sqHdr.length + 2 * (N + 3) + 1 ↦ 0) =
        Assn.list q (sqPrefixWords N) := by
      unfold sqPrefixWords
      rw [Assn.list_append, Assn.list_append, List.length_append,
        flatMap_length_eq_mul _ _ 2 (fun _ _ => rfl), List.length_range, Nat.mul_comm (N + 3) 2]
      simp only [Assn.list_cons, Assn.list_nil, mul_one, ← Nat.add_assoc]; ac_rfl
    sep_apply hmerge
    sep_run

/-- Emit `sqC1Words N ++ sqC2Words N`. -/
wram_def emitSqC12 (pVConn pVDisj : ℕ) (q, N) {
  mem[q] := 8
  q := q + 1
  for g in 0 .. N {
    q := pVConn(q, N - g, 0, N + 4)
    skip
  }
  mem[q] := 7
  q := q + 1
  mem[q] := 0
  q := q + 1
  mem[q] := 8
  q := q + 1
  for g1 in 0 .. N {
    for g2 in g1 + 1 .. N {
      q := pVDisj(q, N - g1, N - g2, 0)
      skip
    }
    skip
  }
  mem[q] := 7
  q := q + 1
  mem[q] := 0
  q := q + 1
  return q
}

/-- Emit `sqC3Words h N`. -/
wram_def emitSqC3 (pEdge : ℕ) (q, h, N) {
  mem[q] := 8
  q := q + 1
  hm1 := h - 1
  for i in 0 .. h {
    for j in 0 .. hm1 {
      u := i * h + j
      v := u + 1
      q := pEdge(q, N - u, N - v, 0)
      skip
    }
    skip
  }
  for i in 0 .. hm1 {
    for j in 0 .. h {
      u := i * h + j
      v := u + h
      q := pEdge(q, N - u, N - v, 0)
      skip
    }
    skip
  }
  mem[q] := 7
  q := q + 1
  mem[q] := 0
  q := q + 1
  return q
}

/-- Emit `sqC4Words h N L ++ sqC56Words N`. -/
wram_def emitSqC456 (pC4Hdr pC56 pRing : ℕ) (q, h, N, L) {
  q := pC4Hdr(q, N + 1, 0, 0)
  for k in 0 .. L {
    rv := pRing(h, k)
    mem[q] := 7
    mem[q + 1] := 8
    mem[q + 2] := 7
    mem[q + 3] := 4
    mem[q + 4] := 1
    mem[q + 5] := N - rv
    mem[q + 6] := 7
    q := q + 7
  }
  mem[q] := 0
  q := q + 1
  q := pC56(q, N + 1, 0, 0)
  return q
}

/-- Emit `sqC7Words h N L ++ sqC8aWords h N L ++ sqC8bWords h N L`. -/
wram_def emitSqC78 (pSeg pUniq pNoEdge pRing : ℕ) (q, h, N, L) {
  mem[q] := 8
  q := q + 1
  for k in 0 .. L {
    rv := pRing(h, k)
    q := pSeg(q, N + 1, N - rv, N + 4)
    skip
  }
  mem[q] := 7
  q := q + 1
  mem[q] := 0
  q := q + 1
  mem[q] := 8
  q := q + 1
  for k in 0 .. L {
    r1 := pRing(h, k)
    k2 := (k + 1) % L
    r2 := pRing(h, k2)
    q := pUniq(q, N - r1, N - r2, 0)
    skip
  }
  mem[q] := 7
  q := q + 1
  mem[q] := 0
  q := q + 1
  mem[q] := 8
  q := q + 1
  for k1 in 0 .. L {
    for k2 in k1 + 1 .. L {
      n1 := (k1 + 1) % L
      n2 := (k2 + 1) % L
      if k2 == n1 { skip } else {
        if k1 == n2 { skip } else {
          r1 := pRing(h, k1)
          r2 := pRing(h, k2)
          q := pNoEdge(q, N - r1, N - r2, 0)
          skip
        }
      }
    }
    skip
  }
  mem[q] := 7
  q := q + 1
  mem[q] := 0
  q := q + 1
  return q
}

/-- Top-level procedure writing `(squareGridDynFormula p).encode` at `q` and returning
`q + (squareGridDynFormula p).encode.length`. -/
wram_def emitSquareGridDyn (pPref pC12 pC3 pC456 pC78 pC9 : ℕ) (q, p) {
  p2 := p * p
  h := 8 * p2 + 2 * p + 5
  N := h * h
  L := 4 * (h - 1)
  c := 4 * p2 + p + 2
  cIdx := c * h + c
  q := pPref(q, N)
  q := pC12(q, N)
  q := pC3(q, h, N)
  q := pC456(q, h, N, L)
  q := pC78(q, h, N, L)
  q := pC9(q, N + 1, N - cIdx, N + 4)
  return q
}

/-! ## Specifications and correctness proofs (opaque in template ASTs) -/

private theorem range_flatMap_split_gt (N g1 : ℕ) (f : ℕ → List ℕ) :
    ((List.range N).flatMap fun g2 => if g1 < g2 then f g2 else []) =
      ((List.range (N - (g1 + 1))).flatMap fun j => f (g1 + 1 + j)) := by
  have hsub : ∀ k, ((List.range k).flatMap fun g2 => if g1 < g2 then f g2 else []) =
      ((List.range (k - (g1 + 1))).flatMap fun j => f (g1 + 1 + j)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      by_cases hlt : g1 < k
      · have heq : k + 1 - (g1 + 1) = (k - (g1 + 1)) + 1 := by wr_omega
        rw [heq, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        simp only [hlt, ↓reduceIte, show g1 + 1 + (k - (g1 + 1)) = k by wr_omega]
      · have h0 : k + 1 - (g1 + 1) = 0 := by wr_omega
        have h1 : k - (g1 + 1) = 0 := by wr_omega
        simp [hlt, h0, h1]
  exact hsub N

private theorem emitSqC12_meets_aux {w : ℕ} {P : Program} {f pVConn pVDisj : ℕ}
    (t1 t2 : List EmitAtom)
    (ht1 : ∀ N a c, a ≤ N → c = N + 4 → N + 32 < 2 ^ w →
      ∀ x ∈ t1, x.eval a 0 c < 2 ^ w ∧ x.constVal < 2 ^ w)
    (ht2 : ∀ N a b, a ≤ N → b ≤ N → N + 32 < 2 ^ w →
      ∀ x ∈ t2, x.eval a b 0 < 2 ^ w ∧ x.constVal < 2 ^ w)
    (hp : P.procs[f]? = some (emitSqC12 pVConn pVDisj))
    (h1 : Meets w P pVConn (emitSubstSpec w t1))
    (h2 : Meets w P pVDisj (emitSubstSpec w t2)) :
    let out1 (N : ℕ) := 8 :: ((List.range N).flatMap fun g => t1.map (EmitAtom.eval (N - g) 0 (N + 4))) ++ [7, 0]
    let out2 (N : ℕ) := 8 :: ((List.range N).flatMap fun g₁ =>
      (List.range N).flatMap fun g₂ => if g₁ < g₂ then t2.map (EmitAtom.eval (N - g₁) (N - g₂) 0) else []) ++ [7, 0]
    let out (N : ℕ) := out1 N ++ out2 N
    Meets w P f
      { pre := fun (q, N, r) args =>
          ⌜args = [q, N] ∧ q + (out N).length < 2 ^ w ∧ N + 32 < 2 ^ w⌝ *
          Assn.free q ((out N).length + r) *
          $ ((N * (11 * t1.length + 50) + N * N * (11 * t2.length + 50) + 60 * N + 300 : ℕ) : ℤ)
        post := fun (q, N, r) args v =>
          ⌜args = [q, N] ∧ v = q + (out N).length⌝ *
          Assn.list q (out N) * Assn.free (q + (out N).length) r } := by
  intro out1 out2 out
  sep_enter ⟨q, N, r⟩ with hfit hN32
  let pref1 (g : ℕ) := (List.range g).flatMap fun i => t1.map (EmitAtom.eval (N - i) 0 (N + 4))
  have hpref1_len : ∀ g, (pref1 g).length = g * t1.length := fun g => by
    simp only [pref1]; rw [flatMap_length_eq_mul _ _ t1.length (fun _ _ => by simp), List.length_range]
  have hout1_len : (out1 N).length = N * t1.length + 3 := by
    simp only [out1, List.length_cons, List.length_append, List.length_nil]
    have := hpref1_len N; simp only [pref1] at this; wr_omega
  have hout_len : (out N).length = (out1 N).length + (out2 N).length := List.length_append
  have hs0 : Assn.free q ((out N).length + r) =
      (q ↦ 0) * Assn.free (q + 1) (N * t1.length + (2 + (out2 N).length + r)) := by
    rw [show (out N).length + r = 1 + (N * t1.length + (2 + (out2 N).length + r)) by wr_omega, Assn.free_add']
    simp [Assn.free]
  sep_apply hs0
  sep_step; sep_step
  have hinit1 : Assn.free (q + 1) (N * t1.length + (2 + (out2 N).length + r)) =
      Assn.list (q + 1) (pref1 0) *
      Assn.free (q + 1 + 0 * t1.length) ((N - 0) * t1.length + (2 + (out2 N).length + r)) := by
    simp [pref1]
  sep_apply hinit1
  sep_for fun g =>
    (⟨[q + 1 + g * t1.length, N, g, 0, 0], g ≤ N,
      (N - g) * (11 * t1.length + 40) + N * N * (11 * t2.length + 50) + 60 * N + 240,
      [q ↦ 8, Assn.list (q + 1) (pref1 g),
       Assn.free (q + 1 + g * t1.length) ((N - g) * t1.length + (2 + (out2 N).length + r))]⟩ : SInv)
  · have hrem : Assn.free (q + 1 + g * t1.length) ((N - g) * t1.length + (2 + (out2 N).length + r)) =
        Assn.free (q + 1 + g * t1.length) (t1.length + ((N - (g + 1)) * t1.length + (2 + (out2 N).length + r))) := by
      congr 1; rw [show N - g = (N - (g + 1)) + 1 by wr_omega, Nat.succ_mul]; wr_omega
    sep_apply hrem
    have hht1 : ∀ x ∈ t1, x.eval (N - g) 0 (N + 4) < 2 ^ w ∧ x.constVal < 2 ^ w :=
      ht1 N (N - g) (N + 4) (by wr_omega) rfl (by wr_omega)
    have hqlt1 : q + 1 + g * t1.length + t1.length < 2 ^ w := by
      have : (g + 1) * t1.length ≤ N * t1.length := Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.succ_mul] at this; wr_omega
    sep_step from (q + 1 + g * t1.length, N - g, 0, N + 4,
      (N - (g + 1)) * t1.length + (2 + (out2 N).length + r))
    have hgrow : Assn.list (q + 1) (pref1 g) *
        Assn.list (q + 1 + g * t1.length) (t1.map (EmitAtom.eval (N - g) 0 (N + 4))) =
        Assn.list (q + 1) (pref1 (g + 1)) := by
      rw [show pref1 (g + 1) = pref1 g ++ t1.map (EmitAtom.eval (N - g) 0 (N + 4)) by
        simp only [pref1, List.range_succ, List.flatMap_append, List.flatMap_singleton]]
      rw [Assn.list_append, hpref1_len g]
    sep_apply hgrow
    have hq1 : q + 1 + g * t1.length + t1.length = q + 1 + (g + 1) * t1.length := by
      rw [Nat.succ_mul]; wr_omega
    have hc1 : (N - g) * (11 * t1.length + 40) =
        (N - (g + 1)) * (11 * t1.length + 40) + (11 * t1.length + 40) := by
      rw [show N - g = (N - (g + 1)) + 1 by wr_omega, Nat.succ_mul]
    sep_step
  · let p2 := q + (out1 N).length
    let body2 := (List.range N).flatMap fun g₁ =>
      (List.range N).flatMap fun g₂ => if g₁ < g₂ then t2.map (EmitAtom.eval (N - g₁) (N - g₂) 0) else []
    have hout2_len : (out2 N).length = body2.length + 3 := by simp [out2, body2]
    have hsplit_mid : Assn.free (q + 1 + N * t1.length) ((N - N) * t1.length + (2 + (out2 N).length + r)) =
        (q + 1 + N * t1.length ↦ 0) * (q + 1 + N * t1.length + 1 ↦ 0) * (p2 ↦ 0) *
        Assn.free (p2 + 1) (body2.length + (2 + r)) := by
      rw [show (N - N) * t1.length + (2 + (out2 N).length + r) =
        1 + (1 + (1 + (body2.length + (2 + r)))) by simp only [Nat.sub_self, Nat.zero_mul]; wr_omega,
        free_split1, free_split1, free_split1]
      have ha1 : q + 1 + N * t1.length + 1 + 1 = p2 := by simp [p2, hout1_len]; wr_omega
      rw [ha1]; ac_rfl
    sep_apply hsplit_mid
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hmerge1 : (q ↦ 8) * Assn.list (q + 1) (pref1 N) *
        (q + 1 + N * t1.length ↦ 7) * (q + 1 + N * t1.length + 1 ↦ 0) =
        Assn.list q (out1 N) := by
      simp only [out1, List.cons_append, Assn.list_cons, Assn.list_append]
      rw [show (List.range N).flatMap (fun g => t1.map (EmitAtom.eval (N - g) 0 (N + 4))) = pref1 N from rfl,
        hpref1_len N]
      simp only [Assn.list_nil, mul_one]; ac_rfl
    sep_apply hmerge1
    let row2 (g₁ : ℕ) := (List.range N).flatMap fun g₂ =>
      if g₁ < g₂ then t2.map (EmitAtom.eval (N - g₁) (N - g₂) 0) else []
    let pref2 (g₁ : ℕ) := (List.range g₁).flatMap row2
    let suff2 (g₁ : ℕ) := (List.range (N - g₁)).flatMap fun d => row2 (g₁ + d)
    have hps2 : ∀ g₁ ≤ N, pref2 g₁ ++ suff2 g₁ = body2 := fun g₁ hg₁ => by
      simp only [pref2, suff2, body2]
      have hcat : List.range g₁ ++ (List.range (N - g₁)).map (g₁ + ·) = List.range N := by
        apply List.ext_getElem (by simp; wr_omega)
        intro idx h1 h2
        by_cases hlt : idx < g₁
        · rw [List.getElem_append_left (by simp; wr_omega)]; simp
        · rw [List.getElem_append_right (by simp; wr_omega)]; simp; wr_omega
      rw [← List.flatMap_map (f := fun d => g₁ + d), ← List.flatMap_append, hcat]
    have hps2_len : ∀ g₁ ≤ N, (pref2 g₁).length + (suff2 g₁).length = body2.length := fun g₁ hg₁ => by
      rw [← List.length_append, hps2 g₁ hg₁]
    have hinit2 : Assn.free (p2 + 1) (body2.length + (2 + r)) =
        Assn.list (p2 + 1) (pref2 0) * Assn.free (p2 + 1 + (pref2 0).length) ((suff2 0).length + (2 + r)) := by
      have hs0' : suff2 0 = body2 := by simpa [pref2] using hps2 0 (Nat.zero_le N)
      simp [pref2, hs0']
    sep_apply hinit2
    sep_for (fun g1 (g2v : ℕ) =>
      (⟨[p2 + 1 + (pref2 g1).length, N, N, g1, g2v], g1 ≤ N,
        (N - g1) * (N * (11 * t2.length + 50) + 45) + 120,
        [Assn.list q (out1 N), p2 ↦ 8, Assn.list (p2 + 1) (pref2 g1),
         Assn.free (p2 + 1 + (pref2 g1).length) ((suff2 g1).length + (2 + r))]⟩ : SInv)) with g2v
    · have hsuff_split : suff2 g1 = row2 g1 ++ suff2 (g1 + 1) := by
        simp only [suff2]
        rw [show N - g1 = (N - (g1 + 1)) + 1 by wr_omega, List.range_succ_eq_map,
          List.flatMap_cons, List.flatMap_map, Nat.add_zero]
        congr 1
        refine List.flatMap_congr fun x _ => ?_
        exact congrArg row2 (by wr_omega)
      have hrow_eq : row2 g1 = (List.range (N - (g1 + 1))).flatMap fun j =>
          t2.map (EmitAtom.eval (N - g1) (N - (g1 + 1 + j)) 0) :=
        range_flatMap_split_gt N g1 (fun g2 => t2.map (EmitAtom.eval (N - g1) (N - g2) 0))
      have hrow_len : (row2 g1).length = (N - (g1 + 1)) * t2.length := by
        rw [hrow_eq, flatMap_length_eq_mul _ _ t2.length (fun _ _ => by simp), List.length_range]
      let p2row (k : ℕ) := (List.range k).flatMap fun j =>
        t2.map (EmitAtom.eval (N - g1) (N - (g1 + 1 + j)) 0)
      have hinit_in : Assn.free (p2 + 1 + (pref2 g1).length) ((suff2 g1).length + (2 + r)) =
          Assn.list (p2 + 1 + (pref2 g1).length) (p2row (g1 + 1 - (g1 + 1))) *
          Assn.free (p2 + 1 + (pref2 g1).length + (g1 + 1 - (g1 + 1)) * t2.length)
            ((N - (g1 + 1)) * t2.length + ((suff2 (g1 + 1)).length + (2 + r))) := by
        simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, p2row, List.range_zero,
          List.flatMap_nil, Assn.list_nil, one_mul]
        congr 1; rw [hsuff_split, List.length_append, hrow_len]; wr_omega
      sep_apply hinit_in
      sep_for fun g2 =>
        (⟨[p2 + 1 + (pref2 g1).length + (g2 - (g1 + 1)) * t2.length, N, N, g1, g2],
          g1 + 1 ≤ g2 ∧ g2 ≤ N,
          (N - g2) * (11 * t2.length + 40) +
          (N - (g1 + 1)) * (N * (11 * t2.length + 50) + 45) + 125,
          [Assn.list q (out1 N), p2 ↦ 8, Assn.list (p2 + 1) (pref2 g1),
           Assn.list (p2 + 1 + (pref2 g1).length) (p2row (g2 - (g1 + 1))),
           Assn.free (p2 + 1 + (pref2 g1).length + (g2 - (g1 + 1)) * t2.length)
             ((N - g2) * t2.length + ((suff2 (g1 + 1)).length + (2 + r)))]⟩ : SInv)
      · have hrem2 : Assn.free (p2 + 1 + (pref2 g1).length + (g2 - (g1 + 1)) * t2.length)
            ((N - g2) * t2.length + ((suff2 (g1 + 1)).length + (2 + r))) =
            Assn.free (p2 + 1 + (pref2 g1).length + (g2 - (g1 + 1)) * t2.length)
              (t2.length + ((N - (g2 + 1)) * t2.length + ((suff2 (g1 + 1)).length + (2 + r)))) := by
          congr 1; rw [show N - g2 = (N - (g2 + 1)) + 1 by wr_omega, Nat.succ_mul]; wr_omega
        sep_apply hrem2
        have hqlt2 : p2 + 1 + (pref2 g1).length + (g2 - (g1 + 1)) * t2.length + t2.length < 2 ^ w := by
          have hb := hps2_len g1 (by wr_omega)
          have h1' : (g2 - (g1 + 1) + 1) * t2.length ≤ (row2 g1).length := by
            rw [hrow_len]; exact Nat.mul_le_mul_right _ (by wr_omega)
          rw [Nat.succ_mul] at h1'
          have h2' : (row2 g1).length ≤ (suff2 g1).length := by
            rw [hsuff_split, List.length_append]; wr_omega
          simp only [p2] at *; wr_omega
        have hht2 : ∀ x ∈ t2, x.eval (N - g1) (N - g2) 0 < 2 ^ w ∧ x.constVal < 2 ^ w :=
          ht2 N (N - g1) (N - g2) (by wr_omega) (by wr_omega) (by wr_omega)
        sep_step from (p2 + 1 + (pref2 g1).length + (g2 - (g1 + 1)) * t2.length, N - g1, N - g2, 0,
          (N - (g2 + 1)) * t2.length + ((suff2 (g1 + 1)).length + (2 + r)))
        have hp2row_len : ∀ k, (p2row k).length = k * t2.length := fun k => by
          simp only [p2row]; rw [flatMap_length_eq_mul _ _ t2.length (fun _ _ => by simp), List.length_range]
        have hgrow2 : Assn.list (p2 + 1 + (pref2 g1).length) (p2row (g2 - (g1 + 1))) *
            Assn.list (p2 + 1 + (pref2 g1).length + (g2 - (g1 + 1)) * t2.length)
              (t2.map (EmitAtom.eval (N - g1) (N - g2) 0)) =
            Assn.list (p2 + 1 + (pref2 g1).length) (p2row (g2 + 1 - (g1 + 1))) := by
          rw [show p2row (g2 + 1 - (g1 + 1)) = p2row (g2 - (g1 + 1)) ++ t2.map (EmitAtom.eval (N - g1) (N - g2) 0) by
            rw [show g2 + 1 - (g1 + 1) = (g2 - (g1 + 1)) + 1 by wr_omega]
            simp only [p2row, List.range_succ, List.flatMap_append, List.flatMap_singleton,
              show g1 + 1 + (g2 - (g1 + 1)) = g2 by wr_omega]]
          rw [Assn.list_append, hp2row_len]
        sep_apply hgrow2
        have hq2 : p2 + 1 + (pref2 g1).length + (g2 - (g1 + 1)) * t2.length + t2.length =
            p2 + 1 + (pref2 g1).length + (g2 + 1 - (g1 + 1)) * t2.length := by
          rw [show g2 + 1 - (g1 + 1) = (g2 - (g1 + 1)) + 1 by wr_omega, Nat.succ_mul]; wr_omega
        have hc2 : (N - g2) * (11 * t2.length + 40) =
            (N - (g2 + 1)) * (11 * t2.length + 40) + (11 * t2.length + 40) := by
          rw [show N - g2 = (N - (g2 + 1)) + 1 by wr_omega, Nat.succ_mul]
        sep_step
      · have hgrow1 : Assn.list (p2 + 1) (pref2 g1) *
            Assn.list (p2 + 1 + (pref2 g1).length) (p2row (N - (g1 + 1))) =
            Assn.list (p2 + 1) (pref2 (g1 + 1)) := by
          rw [show p2row (N - (g1 + 1)) = row2 g1 from hrow_eq.symm]
          simp only [pref2, List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append]
        sep_apply hgrow1
        have hq3 : p2 + 1 + (pref2 g1).length + (N - (g1 + 1)) * t2.length =
            p2 + 1 + (pref2 (g1 + 1)).length := by
          simp only [pref2, List.range_succ, List.flatMap_append, List.flatMap_singleton,
            List.length_append, hrow_len]; wr_omega
        have hfree3 : Assn.free (p2 + 1 + (pref2 g1).length + (N - (g1 + 1)) * t2.length)
            ((N - N) * t2.length + ((suff2 (g1 + 1)).length + (2 + r))) =
            Assn.free (p2 + 1 + (pref2 (g1 + 1)).length) ((suff2 (g1 + 1)).length + (2 + r)) := by
          rw [hq3]; congr 1; simp
        sep_apply hfree3
        sep_step
    · have hpf : pref2 N = body2 := rfl
      have hsplit_end : Assn.free (p2 + 1 + (pref2 N).length) ((suff2 N).length + (2 + r)) =
          (p2 + 1 + body2.length ↦ 0) * (p2 + 1 + body2.length + 1 ↦ 0) *
          Assn.free (q + (out N).length) r := by
        have hsf : (suff2 N).length = 0 := by simp [suff2]
        rw [hpf, hsf, Nat.zero_add, show 2 + r = 1 + (1 + r) by wr_omega, free_split1, free_split1]
        have : p2 + 1 + body2.length + 1 + 1 = q + (out N).length := by simp [p2, hout_len, hout2_len]; wr_omega
        rw [this]; ac_rfl
      sep_apply hsplit_end
      rw [hpf]
      sep_step; sep_step; sep_step; sep_step
      have hmerge2 : Assn.list q (out1 N) * (p2 ↦ 8) * Assn.list (p2 + 1) body2 *
          (p2 + 1 + body2.length ↦ 7) * (p2 + 1 + body2.length + 1 ↦ 0) =
          Assn.list q (out N) := by
        simp only [out, out2, List.cons_append, p2, Assn.list_append, Assn.list_cons, body2,
          Assn.list_nil, mul_one]; ac_rfl
      sep_apply hmerge2
      sep_run
    · have hc0 : N * (N * (11 * t2.length + 50) + 45) = N * N * (11 * t2.length + 50) + 45 * N := by
        rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm N 45]
      have h0 : (N - N) * (11 * t1.length + 40) = 0 := by simp
      have hp0 : (pref2 0).length = 0 := rfl
      wr_omega

private theorem emitSqC3_meets_aux {w : ℕ} {P : Program} {f pEdge : ℕ}
    (tE : List EmitAtom)
    (htE : ∀ N a b, a ≤ N → b ≤ N → N + 32 < 2 ^ w →
      ∀ x ∈ tE, x.eval a b 0 < 2 ^ w ∧ x.constVal < 2 ^ w)
    (hp : P.procs[f]? = some (emitSqC3 pEdge))
    (hE : Meets w P pEdge (emitSubstSpec w tE)) :
    let out (h N : ℕ) :=
      8 :: ((grid h h).edges.flatMap fun e => tE.map (EmitAtom.eval (N - e.1) (N - e.2) 0)) ++ [7, 0]
    Meets w P f
      { pre := fun (q, h, N, r) args =>
          ⌜args = [q, h, N] ∧ 5 ≤ h ∧ N = h * h ∧ q + (out h N).length < 2 ^ w ∧ N + 32 < 2 ^ w⌝ *
          Assn.free q ((out h N).length + r) *
          $ ((2 * N * (11 * tE.length + 65) + 120 * h + 300 : ℕ) : ℤ)
        post := fun (q, h, N, r) args v =>
          ⌜args = [q, h, N] ∧ v = q + (out h N).length⌝ *
          Assn.list q (out h N) * Assn.free (q + (out h N).length) r } := by
  intro out
  sep_enter ⟨q, h, N, r⟩ with hh5 hNh hfit hN32
  subst hNh
  let horizRow (i : ℕ) :=
    ((List.range (h - 1)).map fun j => (gridVertex h i j, gridVertex h i (j + 1))).flatMap
      fun e => tE.map (EmitAtom.eval (h * h - e.1) (h * h - e.2) 0)
  let vertRow (i : ℕ) :=
    ((List.range h).map fun j => (gridVertex h i j, gridVertex h (i + 1) j)).flatMap
      fun e => tE.map (EmitAtom.eval (h * h - e.1) (h * h - e.2) 0)
  let horizAll := (List.range h).flatMap horizRow
  let vertAll := (List.range (h - 1)).flatMap vertRow
  have hgrid_eq : ((grid h h).edges.flatMap fun e => tE.map (EmitAtom.eval (h * h - e.1) (h * h - e.2) 0)) =
      horizAll ++ vertAll := by
    simp only [grid, List.flatMap_append, horizAll, vertAll, horizRow, vertRow, List.flatMap_assoc]
  have hhr_len : ∀ i, (horizRow i).length = (h - 1) * tE.length := fun i => by
    simp only [horizRow]; rw [flatMap_length_eq_mul _ _ tE.length (fun _ _ => by simp)]; simp
  have hvr_len : ∀ i, (vertRow i).length = h * tE.length := fun i => by
    simp only [vertRow]; rw [flatMap_length_eq_mul _ _ tE.length (fun _ _ => by simp)]; simp
  have hha_len : horizAll.length = h * (h - 1) * tE.length := by
    simp only [horizAll]; rw [flatMap_length_eq_mul _ _ ((h - 1) * tE.length) (fun i _ => hhr_len i),
      List.length_range, Nat.mul_assoc]
  have hva_len : vertAll.length = (h - 1) * h * tE.length := by
    simp only [vertAll]; rw [flatMap_length_eq_mul _ _ (h * tE.length) (fun i _ => hvr_len i),
      List.length_range, Nat.mul_assoc]
  have hout_len : (out h (h * h)).length = horizAll.length + vertAll.length + 3 := by
    simp only [out, hgrid_eq, List.length_cons, List.length_append, List.length_nil]
  have hs0 : Assn.free q ((out h (h * h)).length + r) =
      (q ↦ 0) * Assn.free (q + 1) (horizAll.length + (vertAll.length + 2 + r)) := by
    rw [show (out h (h * h)).length + r = 1 + (horizAll.length + (vertAll.length + 2 + r)) by wr_omega,
      Assn.free_add']
    simp [Assn.free]
  sep_apply hs0
  sep_step; sep_step; sep_step
  -- Phase 1: horizontal edges
  let hp1 (i : ℕ) := (List.range i).flatMap horizRow
  have hhp1_len : ∀ i, (hp1 i).length = i * (h - 1) * tE.length := fun i => by
    simp only [hp1]; rw [flatMap_length_eq_mul _ _ ((h - 1) * tE.length) (fun k _ => hhr_len k),
      List.length_range, Nat.mul_assoc]
  have hinit1 : Assn.free (q + 1) (horizAll.length + (vertAll.length + 2 + r)) =
      Assn.list (q + 1) (hp1 0) *
      Assn.free (q + 1 + 0 * (h - 1) * tE.length) ((h - 0) * (h - 1) * tE.length + (vertAll.length + 2 + r)) := by
    simp [hp1, hha_len]
  sep_apply hinit1
  sep_for (fun i (tmp : ℕ × ℕ × ℕ) =>
    (⟨[q + 1 + i * (h - 1) * tE.length, h, h * h, h - 1, i, tmp.1, tmp.2.1, tmp.2.2], i ≤ h,
      (h - i) * ((h - 1) * (11 * tE.length + 65) + 45) +
      (h - 1) * (h * (11 * tE.length + 65) + 55) + 180,
      [q ↦ 8, Assn.list (q + 1) (hp1 i),
       Assn.free (q + 1 + i * (h - 1) * tE.length)
         ((h - i) * (h - 1) * tE.length + (vertAll.length + 2 + r))]⟩ : SInv)) with ⟨jv, uv, vv⟩
  · let rowP (j : ℕ) := ((List.range j).map fun k => (gridVertex h i k, gridVertex h i (k + 1))).flatMap
      fun e => tE.map (EmitAtom.eval (h * h - e.1) (h * h - e.2) 0)
    have hinit_in : Assn.free (q + 1 + i * (h - 1) * tE.length)
        ((h - i) * (h - 1) * tE.length + (vertAll.length + 2 + r)) =
        Assn.list (q + 1 + i * (h - 1) * tE.length) (rowP 0) *
        Assn.free (q + 1 + i * (h - 1) * tE.length + 0 * tE.length)
          ((h - 1 - 0) * tE.length + ((h - (i + 1)) * (h - 1) * tE.length + (vertAll.length + 2 + r))) := by
      simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero, rowP, List.range_zero, List.map_nil,
        List.flatMap_nil, Assn.list_nil, one_mul]
      congr 1
      rw [show h - i = (h - (i + 1)) + 1 by wr_omega, Nat.succ_mul, Nat.add_mul]; wr_omega
    sep_apply hinit_in
    sep_for (fun j (uv2 : ℕ × ℕ) =>
      (⟨[q + 1 + i * (h - 1) * tE.length + j * tE.length, h, h * h, h - 1, i, j, uv2.1, uv2.2],
        j ≤ h - 1,
        (h - 1 - j) * (11 * tE.length + 55) +
        (h - (i + 1)) * ((h - 1) * (11 * tE.length + 65) + 45) +
        (h - 1) * (h * (11 * tE.length + 65) + 55) + 185,
        [q ↦ 8, Assn.list (q + 1) (hp1 i),
         Assn.list (q + 1 + i * (h - 1) * tE.length) (rowP j),
         Assn.free (q + 1 + i * (h - 1) * tE.length + j * tE.length)
           ((h - 1 - j) * tE.length + ((h - (i + 1)) * (h - 1) * tE.length + (vertAll.length + 2 + r)))]⟩ : SInv))
      with ⟨u0, v0⟩
    · have hu_lt : i * h + j < h * h := gridVertex_lt (by wr_omega) (by wr_omega)
      have hv_lt : i * h + j + 1 < h * h := by
        have := gridVertex_lt (r := h) (c := h) (i := i) (j := j + 1) (by wr_omega) (by wr_omega)
        simp only [gridVertex] at this; wr_omega
      have hih_lt : i * h < 2 ^ w := by wr_omega
      sep_step; sep_step
      have hrem : Assn.free (q + 1 + i * (h - 1) * tE.length + j * tE.length)
          ((h - 1 - j) * tE.length + ((h - (i + 1)) * (h - 1) * tE.length + (vertAll.length + 2 + r))) =
          Assn.free (q + 1 + i * (h - 1) * tE.length + j * tE.length)
            (tE.length + ((h - 1 - (j + 1)) * tE.length + ((h - (i + 1)) * (h - 1) * tE.length + (vertAll.length + 2 + r)))) := by
        congr 1; rw [show h - 1 - j = (h - 1 - (j + 1)) + 1 by wr_omega, Nat.succ_mul]; wr_omega
      sep_apply hrem
      have hqltH : q + 1 + i * (h - 1) * tE.length + j * tE.length + tE.length < 2 ^ w := by
        have : (i * (h - 1) + j + 1) * tE.length ≤ h * (h - 1) * tE.length := by
          refine Nat.mul_le_mul_right _ ?_
          have hle : (i + 1) * (h - 1) ≤ h * (h - 1) := Nat.mul_le_mul_right _ (by wr_omega)
          rw [Nat.succ_mul] at hle; wr_omega
        simp only [Nat.add_mul, Nat.one_mul] at this; wr_omega
      have hhtH : ∀ x ∈ tE, x.eval (h * h - (i * h + j)) (h * h - (i * h + j + 1)) 0 < 2 ^ w ∧ x.constVal < 2 ^ w :=
        htE (h * h) _ _ (by wr_omega) (by wr_omega) (by wr_omega)
      sep_step from (q + 1 + i * (h - 1) * tE.length + j * tE.length,
        h * h - (i * h + j), h * h - (i * h + j + 1), 0,
        (h - 1 - (j + 1)) * tE.length + ((h - (i + 1)) * (h - 1) * tE.length + (vertAll.length + 2 + r)))
      have hrowP_len : ∀ k, (rowP k).length = k * tE.length := fun k => by
        simp only [rowP]; rw [flatMap_length_eq_mul _ _ tE.length (fun _ _ => by simp)]; simp
      have hgrow : Assn.list (q + 1 + i * (h - 1) * tE.length) (rowP j) *
          Assn.list (q + 1 + i * (h - 1) * tE.length + j * tE.length)
            (tE.map (EmitAtom.eval (h * h - (i * h + j)) (h * h - (i * h + j + 1)) 0)) =
          Assn.list (q + 1 + i * (h - 1) * tE.length) (rowP (j + 1)) := by
        rw [show rowP (j + 1) = rowP j ++ tE.map (EmitAtom.eval (h * h - (i * h + j)) (h * h - (i * h + j + 1)) 0) by
          simp only [rowP, List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
            List.flatMap_singleton, gridVertex, Nat.add_assoc]]
        rw [Assn.list_append, hrowP_len]
      sep_apply hgrow
      have hq1 : q + 1 + i * (h - 1) * tE.length + j * tE.length + tE.length =
          q + 1 + i * (h - 1) * tE.length + (j + 1) * tE.length := by rw [Nat.succ_mul]; wr_omega
      have hcr : (h - 1 - j) * (11 * tE.length + 55) =
          (h - 1 - (j + 1)) * (11 * tE.length + 55) + (11 * tE.length + 55) := by
        rw [show h - 1 - j = (h - 1 - (j + 1)) + 1 by wr_omega, Nat.succ_mul]
      sep_step
    · have hgrow : Assn.list (q + 1) (hp1 i) *
          Assn.list (q + 1 + i * (h - 1) * tE.length) (rowP (h - 1)) =
          Assn.list (q + 1) (hp1 (i + 1)) := by
        have : rowP (h - 1) = horizRow i := rfl
        rw [this]
        simp only [hp1, List.range_succ, List.flatMap_append, List.flatMap_singleton,
          Assn.list_append, hhp1_len i]
      sep_apply hgrow
      have hq1 : q + 1 + i * (h - 1) * tE.length + (h - 1) * tE.length =
          q + 1 + (i + 1) * (h - 1) * tE.length := by rw [Nat.succ_mul, Nat.add_mul]; wr_omega
      have hfree1 : Assn.free (q + 1 + i * (h - 1) * tE.length + (h - 1) * tE.length)
          ((h - 1 - (h - 1)) * tE.length + ((h - (i + 1)) * (h - 1) * tE.length + (vertAll.length + 2 + r))) =
          Assn.free (q + 1 + (i + 1) * (h - 1) * tE.length)
            ((h - (i + 1)) * (h - 1) * tE.length + (vertAll.length + 2 + r)) := by
        rw [hq1]; congr 1; simp
      sep_apply hfree1
      sep_step
  · -- Phase 2: vertical edges
    let vp1 (i : ℕ) := (List.range i).flatMap vertRow
    have hvp1_len : ∀ i, (vp1 i).length = i * h * tE.length := fun i => by
      simp only [vp1]; rw [flatMap_length_eq_mul _ _ (h * tE.length) (fun k _ => hvr_len k),
        List.length_range, Nat.mul_assoc]
    have hinit2 : Assn.free (q + 1 + h * (h - 1) * tE.length)
        ((h - h) * (h - 1) * tE.length + (vertAll.length + 2 + r)) =
        Assn.list (q + 1 + horizAll.length) (vp1 0) *
        Assn.free (q + 1 + horizAll.length + 0 * h * tE.length) ((h - 1 - 0) * h * tE.length + (2 + r)) := by
      simp [vp1, hha_len, hva_len, Nat.add_assoc]
    sep_apply hinit2
    sep_for (fun i (tmp : ℕ × ℕ × ℕ) =>
      (⟨[q + 1 + horizAll.length + i * h * tE.length, h, h * h, h - 1, i, tmp.1, tmp.2.1, tmp.2.2],
        i ≤ h - 1,
        (h - 1 - i) * (h * (11 * tE.length + 65) + 45) + 120,
        [q ↦ 8, Assn.list (q + 1) (hp1 h),
         Assn.list (q + 1 + horizAll.length) (vp1 i),
         Assn.free (q + 1 + horizAll.length + i * h * tE.length)
           ((h - 1 - i) * h * tE.length + (2 + r))]⟩ : SInv)) with ⟨jv, uv, vv⟩
    · let rowV (j : ℕ) := ((List.range j).map fun k => (gridVertex h i k, gridVertex h (i + 1) k)).flatMap
        fun e => tE.map (EmitAtom.eval (h * h - e.1) (h * h - e.2) 0)
      have hinit_in : Assn.free (q + 1 + horizAll.length + i * h * tE.length)
          ((h - 1 - i) * h * tE.length + (2 + r)) =
          Assn.list (q + 1 + horizAll.length + i * h * tE.length) (rowV 0) *
          Assn.free (q + 1 + horizAll.length + i * h * tE.length + 0 * tE.length)
            ((h - 0) * tE.length + ((h - 1 - (i + 1)) * h * tE.length + (2 + r))) := by
        simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero, rowV, List.range_zero, List.map_nil,
          List.flatMap_nil, Assn.list_nil, one_mul]
        congr 1; rw [show h - 1 - i = (h - 1 - (i + 1)) + 1 by wr_omega, Nat.succ_mul, Nat.add_mul]; wr_omega
      sep_apply hinit_in
      sep_for (fun j (uv2 : ℕ × ℕ) =>
        (⟨[q + 1 + horizAll.length + i * h * tE.length + j * tE.length, h, h * h, h - 1, i, j, uv2.1, uv2.2],
          j ≤ h,
          (h - j) * (11 * tE.length + 55) +
          (h - 1 - (i + 1)) * (h * (11 * tE.length + 65) + 45) + 125,
          [q ↦ 8, Assn.list (q + 1) (hp1 h),
           Assn.list (q + 1 + horizAll.length) (vp1 i),
           Assn.list (q + 1 + horizAll.length + i * h * tE.length) (rowV j),
           Assn.free (q + 1 + horizAll.length + i * h * tE.length + j * tE.length)
             ((h - j) * tE.length + ((h - 1 - (i + 1)) * h * tE.length + (2 + r)))]⟩ : SInv))
        with ⟨u0, v0⟩
      · have hu_lt : i * h + j < h * h := gridVertex_lt (by wr_omega) (by wr_omega)
        have hv_eq : i * h + j + h = (i + 1) * h + j := by rw [Nat.succ_mul]; wr_omega
        have hv_lt : i * h + j + h < h * h := by rw [hv_eq]; exact gridVertex_lt (by wr_omega) (by wr_omega)
        have hih_lt : i * h < 2 ^ w := by wr_omega
        sep_step; sep_step
        have hrem : Assn.free (q + 1 + horizAll.length + i * h * tE.length + j * tE.length)
            ((h - j) * tE.length + ((h - 1 - (i + 1)) * h * tE.length + (2 + r))) =
            Assn.free (q + 1 + horizAll.length + i * h * tE.length + j * tE.length)
              (tE.length + ((h - (j + 1)) * tE.length + ((h - 1 - (i + 1)) * h * tE.length + (2 + r)))) := by
          congr 1; rw [show h - j = (h - (j + 1)) + 1 by wr_omega, Nat.succ_mul]; wr_omega
        sep_apply hrem
        have hqltV : q + 1 + horizAll.length + i * h * tE.length + j * tE.length + tE.length < 2 ^ w := by
          have : (i * h + j + 1) * tE.length ≤ (h - 1) * h * tE.length := by
            refine Nat.mul_le_mul_right _ ?_
            have hle : (i + 1) * h ≤ (h - 1) * h := Nat.mul_le_mul_right _ (by wr_omega)
            rw [Nat.succ_mul] at hle; wr_omega
          simp only [Nat.add_mul, Nat.one_mul] at this; wr_omega
        have hhtV : ∀ x ∈ tE, x.eval (h * h - (i * h + j)) (h * h - (i * h + j + h)) 0 < 2 ^ w ∧ x.constVal < 2 ^ w :=
          htE (h * h) _ _ (by wr_omega) (by wr_omega) (by wr_omega)
        sep_step from (q + 1 + horizAll.length + i * h * tE.length + j * tE.length,
          h * h - (i * h + j), h * h - (i * h + j + h), 0,
          (h - (j + 1)) * tE.length + ((h - 1 - (i + 1)) * h * tE.length + (2 + r)))
        have hrowV_len : ∀ k, (rowV k).length = k * tE.length := fun k => by
          simp only [rowV]; rw [flatMap_length_eq_mul _ _ tE.length (fun _ _ => by simp)]; simp
        have hgrow : Assn.list (q + 1 + horizAll.length + i * h * tE.length) (rowV j) *
            Assn.list (q + 1 + horizAll.length + i * h * tE.length + j * tE.length)
              (tE.map (EmitAtom.eval (h * h - (i * h + j)) (h * h - (i * h + j + h)) 0)) =
            Assn.list (q + 1 + horizAll.length + i * h * tE.length) (rowV (j + 1)) := by
          rw [show rowV (j + 1) = rowV j ++ tE.map (EmitAtom.eval (h * h - (i * h + j)) (h * h - (i * h + j + h)) 0) by
            rw [hv_eq]
            simp only [rowV, List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
              List.flatMap_singleton, gridVertex]]
          rw [Assn.list_append, hrowV_len]
        sep_apply hgrow
        have hq1 : q + 1 + horizAll.length + i * h * tE.length + j * tE.length + tE.length =
            q + 1 + horizAll.length + i * h * tE.length + (j + 1) * tE.length := by
          rw [Nat.succ_mul]; wr_omega
        have hcr : (h - j) * (11 * tE.length + 55) =
            (h - (j + 1)) * (11 * tE.length + 55) + (11 * tE.length + 55) := by
          rw [show h - j = (h - (j + 1)) + 1 by wr_omega, Nat.succ_mul]
        sep_step
      · have hgrow : Assn.list (q + 1 + horizAll.length) (vp1 i) *
            Assn.list (q + 1 + horizAll.length + i * h * tE.length) (rowV h) =
            Assn.list (q + 1 + horizAll.length) (vp1 (i + 1)) := by
          have : rowV h = vertRow i := rfl
          rw [this]
          simp only [vp1, List.range_succ, List.flatMap_append, List.flatMap_singleton,
            Assn.list_append, hvp1_len i]
        sep_apply hgrow
        have hq1 : q + 1 + horizAll.length + i * h * tE.length + h * tE.length =
            q + 1 + horizAll.length + (i + 1) * h * tE.length := by
          rw [Nat.succ_mul, Nat.add_mul]; wr_omega
        have hfree1 : Assn.free (q + 1 + horizAll.length + i * h * tE.length + h * tE.length)
            ((h - h) * tE.length + ((h - 1 - (i + 1)) * h * tE.length + (2 + r))) =
            Assn.free (q + 1 + horizAll.length + (i + 1) * h * tE.length)
              ((h - 1 - (i + 1)) * h * tE.length + (2 + r)) := by
          rw [hq1]; congr 1; simp
        sep_apply hfree1
        sep_step
    · have hsplit_end : Assn.free (q + 1 + horizAll.length + (h - 1) * h * tE.length)
          ((h - 1 - (h - 1)) * h * tE.length + (2 + r)) =
          (q + 1 + horizAll.length + vertAll.length ↦ 0) *
          (q + 1 + horizAll.length + vertAll.length + 1 ↦ 0) *
          Assn.free (q + (out h (h * h)).length) r := by
        rw [show (h - 1 - (h - 1)) * h * tE.length + (2 + r) = 1 + (1 + r) by simp; wr_omega,
          free_split1, free_split1, ← hva_len]
        have : q + 1 + horizAll.length + vertAll.length + 1 + 1 =
            q + (out h (h * h)).length := by wr_omega
        rw [this]; ac_rfl
      sep_apply hsplit_end
      have hq_end1 : q + 1 + horizAll.length + (h - 1) * h * tE.length =
          q + 1 + horizAll.length + vertAll.length := by rw [hva_len]
      have hq_end2 : q + 1 + horizAll.length + vertAll.length + 1 + 1 =
          q + (out h (h * h)).length := by wr_omega
      have hmerge : (q ↦ 8) * Assn.list (q + 1) (hp1 h) *
          Assn.list (q + 1 + horizAll.length) (vp1 (h - 1)) *
          (q + 1 + horizAll.length + vertAll.length ↦ 7) *
          (q + 1 + horizAll.length + vertAll.length + 1 ↦ 0) =
          Assn.list q (out h (h * h)) := by
        have hp1_eq : hp1 h = horizAll := rfl
        have vp1_eq : vp1 (h - 1) = vertAll := rfl
        rw [hp1_eq, vp1_eq]
        simp only [out, hgrid_eq, List.cons_append, Assn.list_cons, Assn.list_append, Assn.list_nil,
          mul_one, List.length_append, ← Nat.add_assoc]; ac_rfl
      sep_step; sep_step; sep_step; sep_step
      sep_apply hmerge
      sep_run

private theorem emitSqC456_meets_aux {w : ℕ} {P : Program} {f pC4Hdr pC56 pRing : ℕ}
    (t4 t56 : List EmitAtom)
    (ht4 : ∀ N, N + 32 < 2 ^ w → ∀ x ∈ t4, x.eval (N + 1) 0 0 < 2 ^ w ∧ x.constVal < 2 ^ w)
    (ht56 : ∀ N, N + 32 < 2 ^ w → ∀ x ∈ t56, x.eval (N + 1) 0 0 < 2 ^ w ∧ x.constVal < 2 ^ w)
    (hp : P.procs[f]? = some (emitSqC456 pC4Hdr pC56 pRing))
    (h4 : Meets w P pC4Hdr (emitSubstSpec w t4))
    (h56 : Meets w P pC56 (emitSubstSpec w t56))
    (hR : Meets w P pRing (ringVertSpec w)) :
    let out (h N L : ℕ) :=
      t4.map (EmitAtom.eval (N + 1) 0 0) ++
      ((List.range L).flatMap fun k => [7, 8, 7, 4, 1, N - ringVert h 0 k, 7]) ++ [0] ++
      t56.map (EmitAtom.eval (N + 1) 0 0)
    Meets w P f
      { pre := fun (q, h, N, L, r) args =>
          ⌜args = [q, h, N, L] ∧ 5 ≤ h ∧ N = h * h ∧ L = ringLen h 0 ∧
            q + (out h N L).length < 2 ^ w ∧ N + 32 < 2 ^ w⌝ *
          Assn.free q ((out h N L).length + r) *
          $ ((11 * t4.length + 11 * t56.length + 180 * L + 250 : ℕ) : ℤ)
        post := fun (q, h, N, L, r) args v =>
          ⌜args = [q, h, N, L] ∧ v = q + (out h N L).length⌝ *
          Assn.list q (out h N L) * Assn.free (q + (out h N L).length) r } := by
  intro out
  sep_enter ⟨q, h, N, L, r⟩ with hh5 hNh hLh hfit hN32
  subst hNh; subst hLh
  have hout_len : (out h (h * h) (ringLen h 0)).length =
      t4.length + 7 * ringLen h 0 + 1 + t56.length := by
    simp only [out, List.length_append, List.length_map, List.length_cons, List.length_nil]
    rw [flatMap_length_eq_mul _ _ 7 (fun _ _ => rfl), List.length_range, Nat.mul_comm]
  have hfree0 : Assn.free q ((out h (h * h) (ringLen h 0)).length + r) =
      Assn.free q (t4.length + (7 * ringLen h 0 + 1 + t56.length + r)) := by congr 1; wr_omega
  have hht4 : ∀ x ∈ t4, x.eval (h * h + 1) 0 0 < 2 ^ w ∧ x.constVal < 2 ^ w := ht4 (h * h) (by wr_omega)
  sep_apply hfree0
  sep_step from (q, h * h + 1, 0, 0, 7 * ringLen h 0 + 1 + t56.length + r)
  have hinit : Assn.free (q + t4.length) (7 * ringLen h 0 + 1 + t56.length + r) =
      Assn.list (q + t4.length) ((List.range 0).flatMap fun j => [7, 8, 7, 4, 1, h * h - ringVert h 0 j, 7]) *
      Assn.free (q + t4.length + 7 * 0) (7 * (ringLen h 0 - 0) + (1 + t56.length + r)) := by
    simp [Nat.add_assoc]
  sep_apply hinit
  sep_for (fun k (rv0 : ℕ) =>
    (⟨[q + t4.length + 7 * k, h, h * h, ringLen h 0, k, rv0], k ≤ ringLen h 0,
      11 * t56.length + 170 * (ringLen h 0 - k) + 150,
      [Assn.list q (t4.map (EmitAtom.eval (h * h + 1) 0 0)),
       Assn.list (q + t4.length) ((List.range k).flatMap fun j => [7, 8, 7, 4, 1, h * h - ringVert h 0 j, 7]),
       Assn.free (q + t4.length + 7 * k) (7 * (ringLen h 0 - k) + (1 + t56.length + r))]⟩ : SInv))
    with rv0
  · sep_step from (h, k)
    have hsplit7 : Assn.free (q + t4.length + 7 * k) (7 * (ringLen h 0 - k) + (1 + t56.length + r)) =
        (q + t4.length + 7 * k ↦ 0) * (q + t4.length + 7 * k + 1 ↦ 0) *
        (q + t4.length + 7 * k + 2 ↦ 0) * (q + t4.length + 7 * k + 3 ↦ 0) *
        (q + t4.length + 7 * k + 4 ↦ 0) * (q + t4.length + 7 * k + 5 ↦ 0) *
        (q + t4.length + 7 * k + 6 ↦ 0) *
        Assn.free (q + t4.length + 7 * (k + 1)) (7 * (ringLen h 0 - (k + 1)) + (1 + t56.length + r)) := by
      have heq : 7 * (ringLen h 0 - k) + (1 + t56.length + r) =
          1 + (1 + (1 + (1 + (1 + (1 + (1 + (7 * (ringLen h 0 - (k + 1)) + (1 + t56.length + r)))))))) := by wr_omega
      rw [heq, free_split1, free_split1, free_split1, free_split1, free_split1, free_split1, free_split1]
      have e1 : q + t4.length + 7 * k + 1 + 1 = q + t4.length + 7 * k + 2 := by wr_omega
      have e2 : q + t4.length + 7 * k + 2 + 1 = q + t4.length + 7 * k + 3 := by wr_omega
      have e3 : q + t4.length + 7 * k + 3 + 1 = q + t4.length + 7 * k + 4 := by wr_omega
      have e4 : q + t4.length + 7 * k + 4 + 1 = q + t4.length + 7 * k + 5 := by wr_omega
      have e5 : q + t4.length + 7 * k + 5 + 1 = q + t4.length + 7 * k + 6 := by wr_omega
      have e6 : q + t4.length + 7 * k + 6 + 1 = q + t4.length + 7 * (k + 1) := by wr_omega
      rw [e1, e2, e3, e4, e5, e6]; ac_rfl
    sep_apply hsplit7
    have hrv_lt : ringVert h 0 k < h * h := ringVert_lt (by wr_omega) hhi
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hgrow : Assn.list (q + t4.length) ((List.range k).flatMap fun j => [7, 8, 7, 4, 1, h * h - ringVert h 0 j, 7]) *
        (q + t4.length + 7 * k ↦ 7) * (q + t4.length + 7 * k + 1 ↦ 8) *
        (q + t4.length + 7 * k + 2 ↦ 7) * (q + t4.length + 7 * k + 3 ↦ 4) *
        (q + t4.length + 7 * k + 4 ↦ 1) * (q + t4.length + 7 * k + 5 ↦ h * h - ringVert h 0 k) *
        (q + t4.length + 7 * k + 6 ↦ 7) =
        Assn.list (q + t4.length) ((List.range (k + 1)).flatMap fun j => [7, 8, 7, 4, 1, h * h - ringVert h 0 j, 7]) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append,
        flatMap_length_eq_mul _ _ 7 (fun _ _ => rfl), List.length_range, Nat.mul_comm k 7]
      simp only [Assn.list_cons, Assn.list_nil, mul_one]
      have e1 : q + t4.length + 7 * k + 1 + 1 = q + t4.length + 7 * k + 2 := by wr_omega
      have e2 : q + t4.length + 7 * k + 2 + 1 = q + t4.length + 7 * k + 3 := by wr_omega
      have e3 : q + t4.length + 7 * k + 3 + 1 = q + t4.length + 7 * k + 4 := by wr_omega
      have e4 : q + t4.length + 7 * k + 4 + 1 = q + t4.length + 7 * k + 5 := by wr_omega
      have e5 : q + t4.length + 7 * k + 5 + 1 = q + t4.length + 7 * k + 6 := by wr_omega
      rw [e1, e2, e3, e4, e5]; ac_rfl
    sep_apply hgrow
    sep_step
  · have hsplit1 : Assn.free (q + t4.length + 7 * ringLen h 0) (7 * (ringLen h 0 - ringLen h 0) + (1 + t56.length + r)) =
        (q + t4.length + 7 * ringLen h 0 ↦ 0) *
        Assn.free (q + t4.length + 7 * ringLen h 0 + 1) (t56.length + r) := by
      rw [show 7 * (ringLen h 0 - ringLen h 0) + (1 + t56.length + r) = 1 + (t56.length + r) by wr_omega,
        free_split1]
    sep_apply hsplit1
    sep_step; sep_step
    have hht56 : ∀ x ∈ t56, x.eval (h * h + 1) 0 0 < 2 ^ w ∧ x.constVal < 2 ^ w := ht56 (h * h) (by wr_omega)
    sep_step from (q + t4.length + 7 * ringLen h 0 + 1, h * h + 1, 0, 0, r)
    have hmerge : Assn.list q (t4.map (EmitAtom.eval (h * h + 1) 0 0)) *
        Assn.list (q + t4.length) ((List.range (ringLen h 0)).flatMap fun j => [7, 8, 7, 4, 1, h * h - ringVert h 0 j, 7]) *
        (q + t4.length + 7 * ringLen h 0 ↦ 0) *
        Assn.list (q + t4.length + 7 * ringLen h 0 + 1) (t56.map (EmitAtom.eval (h * h + 1) 0 0)) =
        Assn.list q (out h (h * h) (ringLen h 0)) := by
      have h7len : ((List.range (ringLen h 0)).flatMap fun j => [7, 8, 7, 4, 1, h * h - ringVert h 0 j, 7]).length =
          7 * ringLen h 0 := by
        rw [flatMap_length_eq_mul _ _ 7 (fun _ _ => rfl), List.length_range, Nat.mul_comm]
      simp only [out, Assn.list_append, List.length_append, List.length_map, h7len,
        List.length_singleton, Assn.list_singleton, ← Nat.add_assoc]
    sep_apply hmerge
    sep_run

set_option maxHeartbeats 1200000 in
private theorem emitSqC78_meets_aux {w : ℕ} {P : Program} {f pSeg pUniq pNoEdge pRing : ℕ}
    (tS tU tN : List EmitAtom)
    (htS : ∀ N b, b ≤ N → N + 32 < 2 ^ w → ∀ x ∈ tS, x.eval (N + 1) b (N + 4) < 2 ^ w ∧ x.constVal < 2 ^ w)
    (htU : ∀ N a b, a ≤ N → b ≤ N → N + 32 < 2 ^ w → ∀ x ∈ tU, x.eval a b 0 < 2 ^ w ∧ x.constVal < 2 ^ w)
    (htN : ∀ N a b, a ≤ N → b ≤ N → N + 32 < 2 ^ w → ∀ x ∈ tN, x.eval a b 0 < 2 ^ w ∧ x.constVal < 2 ^ w)
    (hp : P.procs[f]? = some (emitSqC78 pSeg pUniq pNoEdge pRing))
    (hS : Meets w P pSeg (emitSubstSpec w tS))
    (hU : Meets w P pUniq (emitSubstSpec w tU))
    (hN : Meets w P pNoEdge (emitSubstSpec w tN))
    (hR : Meets w P pRing (ringVertSpec w)) :
    let out7 (h N L : ℕ) :=
      8 :: ((List.range L).flatMap fun k => tS.map (EmitAtom.eval (N + 1) (N - ringVert h 0 k) (N + 4))) ++ [7, 0]
    let out8a (h N L : ℕ) :=
      8 :: ((List.range L).flatMap fun k =>
        tU.map (EmitAtom.eval (N - ringVert h 0 k) (N - ringVert h 0 ((k + 1) % L)) 0)) ++ [7, 0]
    let out8b (h N L : ℕ) :=
      8 :: ((List.range L).flatMap fun k₁ => (List.range L).flatMap fun k₂ =>
        if k₁ < k₂ ∧ k₂ ≠ (k₁ + 1) % L ∧ k₁ ≠ (k₂ + 1) % L then
          tN.map (EmitAtom.eval (N - ringVert h 0 k₁) (N - ringVert h 0 k₂) 0) else []) ++ [7, 0]
    let out (h N L : ℕ) := out7 h N L ++ out8a h N L ++ out8b h N L
    Meets w P f
      { pre := fun (q, h, N, L, r) args =>
          ⌜args = [q, h, N, L] ∧ 5 ≤ h ∧ N = h * h ∧ L = ringLen h 0 ∧
            q + (out h N L).length < 2 ^ w ∧ N + 32 < 2 ^ w⌝ *
          Assn.free q ((out h N L).length + r) *
          $ ((L * (11 * tS.length + 11 * tU.length + 400) +
              L * L * (11 * tN.length + 300) + 60 * L + 400 : ℕ) : ℤ)
        post := fun (q, h, N, L, r) args v =>
          ⌜args = [q, h, N, L] ∧ v = q + (out h N L).length⌝ *
          Assn.list q (out h N L) * Assn.free (q + (out h N L).length) r } := by
  intro out7 out8a out8b out
  sep_enter ⟨q, h, N, L, r⟩ with hh5 hNh hLh hfit hN32
  subst hNh; subst hLh
  have hLpos : 8 ≤ ringLen h 0 := ringLen_pos (by wr_omega)
  have hLlt : ringLen h 0 < 2 ^ w := by
    have : 4 * (h - 1) + 4 = 4 * h := by wr_omega
    have : ringLen h 0 < h * h := by simp [ringLen]; wr_nlinarith
    wr_omega
  let p7 (k : ℕ) := (List.range k).flatMap fun j => tS.map (EmitAtom.eval (h * h + 1) (h * h - ringVert h 0 j) (h * h + 4))
  let p8a (k : ℕ) := (List.range k).flatMap fun j =>
    tU.map (EmitAtom.eval (h * h - ringVert h 0 j) (h * h - ringVert h 0 ((j + 1) % ringLen h 0)) 0)
  have hp7_len : ∀ k, (p7 k).length = k * tS.length := fun k => by
    simp only [p7]; rw [flatMap_length_eq_mul _ _ tS.length (fun _ _ => by simp), List.length_range]
  have hp8a_len : ∀ k, (p8a k).length = k * tU.length := fun k => by
    simp only [p8a]; rw [flatMap_length_eq_mul _ _ tU.length (fun _ _ => by simp), List.length_range]
  have ho7_len : (out7 h (h * h) (ringLen h 0)).length = ringLen h 0 * tS.length + 3 := by
    simp only [out7, List.length_cons, List.length_append, List.length_nil]
    have := hp7_len (ringLen h 0); simp only [p7] at this; wr_omega
  have ho8a_len : (out8a h (h * h) (ringLen h 0)).length = ringLen h 0 * tU.length + 3 := by
    simp only [out8a, List.length_cons, List.length_append, List.length_nil]
    have := hp8a_len (ringLen h 0); simp only [p8a] at this; wr_omega
  have hout_len : (out h (h * h) (ringLen h 0)).length =
      (out7 h (h * h) (ringLen h 0)).length + (out8a h (h * h) (ringLen h 0)).length +
      (out8b h (h * h) (ringLen h 0)).length := by simp only [out, List.length_append]
  have hs0 : Assn.free q ((out h (h * h) (ringLen h 0)).length + r) =
      (q ↦ 0) * Assn.free (q + 1) (ringLen h 0 * tS.length + (2 + (out8a h (h * h) (ringLen h 0)).length +
        (out8b h (h * h) (ringLen h 0)).length + r)) := by
    rw [show (out h (h * h) (ringLen h 0)).length + r =
      1 + (ringLen h 0 * tS.length + (2 + (out8a h (h * h) (ringLen h 0)).length +
        (out8b h (h * h) (ringLen h 0)).length + r)) by wr_omega, Assn.free_add']
    simp [Assn.free]
  sep_apply hs0
  sep_step; sep_step
  have hinit7 : Assn.free (q + 1) (ringLen h 0 * tS.length + (2 + (out8a h (h * h) (ringLen h 0)).length +
        (out8b h (h * h) (ringLen h 0)).length + r)) =
      Assn.list (q + 1) (p7 0) * Assn.free (q + 1 + 0 * tS.length)
        ((ringLen h 0 - 0) * tS.length + (2 + (out8a h (h * h) (ringLen h 0)).length +
        (out8b h (h * h) (ringLen h 0)).length + r)) := by simp [p7]
  sep_apply hinit7
  -- Loop C7
  sep_for (fun k (rv0 : ℕ) =>
    (⟨[q + 1 + k * tS.length, h, h * h, ringLen h 0, k, rv0, 0, 0, 0, 0, 0, 0], k ≤ ringLen h 0,
      (ringLen h 0 - k) * (11 * tS.length + 130) +
      ringLen h 0 * (11 * tU.length + 230) +
      ringLen h 0 * ringLen h 0 * (11 * tN.length + 300) + 60 * ringLen h 0 + 340,
      [q ↦ 8, Assn.list (q + 1) (p7 k),
       Assn.free (q + 1 + k * tS.length)
         ((ringLen h 0 - k) * tS.length + (2 + (out8a h (h * h) (ringLen h 0)).length +
           (out8b h (h * h) (ringLen h 0)).length + r))]⟩ : SInv)) with rv0
  · sep_step from (h, k)
    have hrv_lt : ringVert h 0 k < h * h := ringVert_lt (by wr_omega) hhi
    have hrem : Assn.free (q + 1 + k * tS.length)
        ((ringLen h 0 - k) * tS.length + (2 + (out8a h (h * h) (ringLen h 0)).length +
          (out8b h (h * h) (ringLen h 0)).length + r)) =
        Assn.free (q + 1 + k * tS.length)
          (tS.length + ((ringLen h 0 - (k + 1)) * tS.length + (2 + (out8a h (h * h) (ringLen h 0)).length +
          (out8b h (h * h) (ringLen h 0)).length + r))) := by
      congr 1; rw [show ringLen h 0 - k = (ringLen h 0 - (k + 1)) + 1 by wr_omega, Nat.succ_mul]; wr_omega
    sep_apply hrem
    have hqlt7 : q + 1 + k * tS.length + tS.length < 2 ^ w := by
      have : (k + 1) * tS.length ≤ ringLen h 0 * tS.length := Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.succ_mul] at this; wr_omega
    have hhtS : ∀ x ∈ tS, x.eval (h * h + 1) (h * h - ringVert h 0 k) (h * h + 4) < 2 ^ w ∧ x.constVal < 2 ^ w :=
      htS (h * h) _ (by wr_omega) (by wr_omega)
    sep_step from (q + 1 + k * tS.length, h * h + 1, h * h - ringVert h 0 k, h * h + 4,
      (ringLen h 0 - (k + 1)) * tS.length + (2 + (out8a h (h * h) (ringLen h 0)).length +
        (out8b h (h * h) (ringLen h 0)).length + r))
    have hgrow : Assn.list (q + 1) (p7 k) *
        Assn.list (q + 1 + k * tS.length)
          (tS.map (EmitAtom.eval (h * h + 1) (h * h - ringVert h 0 k) (h * h + 4))) =
        Assn.list (q + 1) (p7 (k + 1)) := by
      rw [show p7 (k + 1) = p7 k ++ tS.map (EmitAtom.eval (h * h + 1) (h * h - ringVert h 0 k) (h * h + 4)) by
        simp only [p7, List.range_succ, List.flatMap_append, List.flatMap_singleton]]
      rw [Assn.list_append, hp7_len k]
    sep_apply hgrow
    have hq1 : q + 1 + k * tS.length + tS.length = q + 1 + (k + 1) * tS.length := by
      rw [Nat.succ_mul]; wr_omega
    have hcr : (ringLen h 0 - k) * (11 * tS.length + 130) =
        (ringLen h 0 - (k + 1)) * (11 * tS.length + 130) + (11 * tS.length + 130) := by
      rw [show ringLen h 0 - k = (ringLen h 0 - (k + 1)) + 1 by wr_omega, Nat.succ_mul]
    sep_step
  · let q8a := q + (out7 h (h * h) (ringLen h 0)).length
    have hs1 : Assn.free (q + 1 + ringLen h 0 * tS.length)
        ((ringLen h 0 - ringLen h 0) * tS.length + (2 + (out8a h (h * h) (ringLen h 0)).length +
          (out8b h (h * h) (ringLen h 0)).length + r)) =
        (q + 1 + ringLen h 0 * tS.length ↦ 0) * (q + 1 + ringLen h 0 * tS.length + 1 ↦ 0) *
        (q8a ↦ 0) * Assn.free (q8a + 1) (ringLen h 0 * tU.length + (2 + (out8b h (h * h) (ringLen h 0)).length + r)) := by
      rw [show (ringLen h 0 - ringLen h 0) * tS.length + (2 + (out8a h (h * h) (ringLen h 0)).length +
        (out8b h (h * h) (ringLen h 0)).length + r) =
        1 + (1 + (1 + (ringLen h 0 * tU.length + (2 + (out8b h (h * h) (ringLen h 0)).length + r)))) by
          simp only [Nat.sub_self, Nat.zero_mul]; wr_omega,
        free_split1, free_split1, free_split1]
      have ha1 : q + 1 + ringLen h 0 * tS.length + 1 + 1 = q8a := by simp [q8a, ho7_len]; wr_omega
      rw [ha1]; ac_rfl
    sep_apply hs1
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hm7 : (q ↦ 8) * Assn.list (q + 1) (p7 (ringLen h 0)) *
        (q + 1 + ringLen h 0 * tS.length ↦ 7) * (q + 1 + ringLen h 0 * tS.length + 1 ↦ 0) =
        Assn.list q (out7 h (h * h) (ringLen h 0)) := by
      simp only [out7, List.cons_append, Assn.list_cons, Assn.list_append]
      rw [show (List.range (ringLen h 0)).flatMap _ = p7 (ringLen h 0) from rfl, hp7_len]
      simp only [Assn.list_nil, mul_one]; ac_rfl
    sep_apply hm7
    have hinit8a : Assn.free (q8a + 1) (ringLen h 0 * tU.length + (2 + (out8b h (h * h) (ringLen h 0)).length + r)) =
        Assn.list (q8a + 1) (p8a 0) * Assn.free (q8a + 1 + 0 * tU.length)
          ((ringLen h 0 - 0) * tU.length + (2 + (out8b h (h * h) (ringLen h 0)).length + r)) := by
      simp [p8a]
    sep_apply hinit8a
    -- Loop C8a
    sep_for (fun k (tmp : ℕ × ℕ × ℕ) =>
      (⟨[q8a + 1 + k * tU.length, h, h * h, ringLen h 0, k, rv0, tmp.1, tmp.2.1, tmp.2.2, 0, 0, 0],
        k ≤ ringLen h 0,
        (ringLen h 0 - k) * (11 * tU.length + 220) +
        ringLen h 0 * ringLen h 0 * (11 * tN.length + 300) + 60 * ringLen h 0 + 260,
        [Assn.list q (out7 h (h * h) (ringLen h 0)), q8a ↦ 8,
         Assn.list (q8a + 1) (p8a k),
         Assn.free (q8a + 1 + k * tU.length)
           ((ringLen h 0 - k) * tU.length + (2 + (out8b h (h * h) (ringLen h 0)).length + r))]⟩ : SInv))
      with ⟨r1v, k2v, r2v⟩
    · sep_step from (h, k)
      sep_step
      have hk2lt : (k + 1) % ringLen h 0 < ringLen h 0 := Nat.mod_lt _ (by wr_omega)
      sep_step from (h, (k + 1) % ringLen h 0)
      have hr1 : ringVert h 0 k < h * h := ringVert_lt (by wr_omega) hhi
      have hr2 : ringVert h 0 ((k + 1) % ringLen h 0) < h * h := ringVert_lt (by wr_omega) hk2lt
      have hrem : Assn.free (q8a + 1 + k * tU.length)
          ((ringLen h 0 - k) * tU.length + (2 + (out8b h (h * h) (ringLen h 0)).length + r)) =
          Assn.free (q8a + 1 + k * tU.length)
            (tU.length + ((ringLen h 0 - (k + 1)) * tU.length + (2 + (out8b h (h * h) (ringLen h 0)).length + r))) := by
        congr 1; rw [show ringLen h 0 - k = (ringLen h 0 - (k + 1)) + 1 by wr_omega, Nat.succ_mul]; wr_omega
      sep_apply hrem
      have hqlt8a : q8a + 1 + k * tU.length + tU.length < 2 ^ w := by
        have : (k + 1) * tU.length ≤ ringLen h 0 * tU.length := Nat.mul_le_mul_right _ (by wr_omega)
        rw [Nat.succ_mul] at this; simp only [q8a] at *; wr_omega
      have hhtU : ∀ x ∈ tU, x.eval (h * h - ringVert h 0 k) (h * h - ringVert h 0 ((k + 1) % ringLen h 0)) 0 < 2 ^ w ∧ x.constVal < 2 ^ w :=
        htU (h * h) _ _ (by wr_omega) (by wr_omega) (by wr_omega)
      sep_step from (q8a + 1 + k * tU.length, h * h - ringVert h 0 k,
        h * h - ringVert h 0 ((k + 1) % ringLen h 0), 0,
        (ringLen h 0 - (k + 1)) * tU.length + (2 + (out8b h (h * h) (ringLen h 0)).length + r))
      have hgrow : Assn.list (q8a + 1) (p8a k) *
          Assn.list (q8a + 1 + k * tU.length)
            (tU.map (EmitAtom.eval (h * h - ringVert h 0 k) (h * h - ringVert h 0 ((k + 1) % ringLen h 0)) 0)) =
          Assn.list (q8a + 1) (p8a (k + 1)) := by
        rw [show p8a (k + 1) = p8a k ++
            tU.map (EmitAtom.eval (h * h - ringVert h 0 k) (h * h - ringVert h 0 ((k + 1) % ringLen h 0)) 0) by
          simp only [p8a, List.range_succ, List.flatMap_append, List.flatMap_singleton]]
        rw [Assn.list_append, hp8a_len k]
      sep_apply hgrow
      have hq1 : q8a + 1 + k * tU.length + tU.length = q8a + 1 + (k + 1) * tU.length := by
        rw [Nat.succ_mul]; wr_omega
      have hcr : (ringLen h 0 - k) * (11 * tU.length + 220) =
          (ringLen h 0 - (k + 1)) * (11 * tU.length + 220) + (11 * tU.length + 220) := by
        rw [show ringLen h 0 - k = (ringLen h 0 - (k + 1)) + 1 by wr_omega, Nat.succ_mul]
      sep_step
    · let q8b := q + (out7 h (h * h) (ringLen h 0)).length + (out8a h (h * h) (ringLen h 0)).length
      let cell8b (k₁ k₂ : ℕ) :=
        if k₂ ≠ (k₁ + 1) % ringLen h 0 ∧ k₁ ≠ (k₂ + 1) % ringLen h 0 then
          tN.map (EmitAtom.eval (h * h - ringVert h 0 k₁) (h * h - ringVert h 0 k₂) 0) else []
      let row8b (k₁ : ℕ) := (List.range (ringLen h 0)).flatMap fun k₂ =>
        if k₁ < k₂ then cell8b k₁ k₂ else []
      let body8b := (List.range (ringLen h 0)).flatMap row8b
      have hbody8b_eq : out8b h (h * h) (ringLen h 0) = 8 :: body8b ++ [7, 0] := by
        simp only [out8b, body8b, row8b, cell8b]
        congr 1; congr 1
        refine List.flatMap_congr fun k₁ _ => List.flatMap_congr fun k₂ _ => ?_
        by_cases h1 : k₁ < k₂ <;> by_cases h2 : k₂ ≠ (k₁ + 1) % ringLen h 0 ∧ k₁ ≠ (k₂ + 1) % ringLen h 0 <;>
          simp [h1, h2]
      have ho8b_len : (out8b h (h * h) (ringLen h 0)).length = body8b.length + 3 := by
        rw [hbody8b_eq]; simp
      have hs2 : Assn.free (q8a + 1 + ringLen h 0 * tU.length)
          ((ringLen h 0 - ringLen h 0) * tU.length + (2 + (out8b h (h * h) (ringLen h 0)).length + r)) =
          (q8a + 1 + ringLen h 0 * tU.length ↦ 0) * (q8a + 1 + ringLen h 0 * tU.length + 1 ↦ 0) *
          (q8b ↦ 0) * Assn.free (q8b + 1) (body8b.length + (2 + r)) := by
        rw [show (ringLen h 0 - ringLen h 0) * tU.length + (2 + (out8b h (h * h) (ringLen h 0)).length + r) =
          1 + (1 + (1 + (body8b.length + (2 + r)))) by simp only [Nat.sub_self, Nat.zero_mul]; wr_omega,
          free_split1, free_split1, free_split1]
        have ha1 : q8a + 1 + ringLen h 0 * tU.length + 1 + 1 = q8b := by simp [q8b, q8a, ho8a_len]; wr_omega
        rw [ha1]; ac_rfl
      sep_apply hs2
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      have hm8a : Assn.list q (out7 h (h * h) (ringLen h 0)) * (q8a ↦ 8) *
          Assn.list (q8a + 1) (p8a (ringLen h 0)) *
          (q8a + 1 + ringLen h 0 * tU.length ↦ 7) * (q8a + 1 + ringLen h 0 * tU.length + 1 ↦ 0) =
          Assn.list q (out7 h (h * h) (ringLen h 0) ++ out8a h (h * h) (ringLen h 0)) := by
        simp only [out8a, List.cons_append, q8a, Assn.list_append, Assn.list_cons]
        rw [show (List.range (ringLen h 0)).flatMap _ = p8a (ringLen h 0) from rfl, hp8a_len]
        simp only [Assn.list_nil, mul_one]; ac_rfl
      sep_apply hm8a
      let pref8b (k₁ : ℕ) := (List.range k₁).flatMap row8b
      let suff8b (k₁ : ℕ) := (List.range (ringLen h 0 - k₁)).flatMap fun d => row8b (k₁ + d)
      have hps8b : ∀ k₁ ≤ ringLen h 0, pref8b k₁ ++ suff8b k₁ = body8b := fun k₁ hk₁ => by
        simp only [pref8b, suff8b, body8b]
        have hcat : List.range k₁ ++ (List.range (ringLen h 0 - k₁)).map (k₁ + ·) = List.range (ringLen h 0) := by
          apply List.ext_getElem (by simp; wr_omega)
          intro idx h1 h2
          by_cases hlt : idx < k₁
          · rw [List.getElem_append_left (by simp; wr_omega)]; simp
          · rw [List.getElem_append_right (by simp; wr_omega)]; simp; wr_omega
        rw [← List.flatMap_map (f := fun d => k₁ + d), ← List.flatMap_append, hcat]
      have hps8b_len : ∀ k₁ ≤ ringLen h 0, (pref8b k₁).length + (suff8b k₁).length = body8b.length :=
        fun k₁ hk₁ => by rw [← List.length_append, hps8b k₁ hk₁]
      have hinit8b : Assn.free (q8b + 1) (body8b.length + (2 + r)) =
          Assn.list (q8b + 1) (pref8b 0) * Assn.free (q8b + 1 + (pref8b 0).length) ((suff8b 0).length + (2 + r)) := by
        have hs0' : suff8b 0 = body8b := by simpa [pref8b] using hps8b 0 (Nat.zero_le _)
        simp [pref8b, hs0']
      sep_apply hinit8b
      -- Loop C8b
      sep_for (fun k1 (tmp : ℕ × ℕ × ℕ × ℕ × ℕ) =>
        (⟨[q8b + 1 + (pref8b k1).length, h, h * h, ringLen h 0, ringLen h 0, rv0,
           tmp.1, tmp.2.1, tmp.2.2.1, k1, tmp.2.2.2.1, tmp.2.2.2.2],
          k1 ≤ ringLen h 0,
          (ringLen h 0 - k1) * (ringLen h 0 * (11 * tN.length + 300) + 45) + 140,
          [Assn.list q (out7 h (h * h) (ringLen h 0) ++ out8a h (h * h) (ringLen h 0)), q8b ↦ 8,
           Assn.list (q8b + 1) (pref8b k1),
           Assn.free (q8b + 1 + (pref8b k1).length) ((suff8b k1).length + (2 + r))]⟩ : SInv))
        with ⟨r1v2, k2v2, r2v2, n1v, n2v⟩
      · have hsuff_split : suff8b k1 = row8b k1 ++ suff8b (k1 + 1) := by
          simp only [suff8b]
          rw [show ringLen h 0 - k1 = (ringLen h 0 - (k1 + 1)) + 1 by wr_omega,
            List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.add_zero]
          congr 1; refine List.flatMap_congr fun x _ => congrArg row8b (by wr_omega)
        have hrow_eq : row8b k1 = (List.range (ringLen h 0 - (k1 + 1))).flatMap fun j => cell8b k1 (k1 + 1 + j) :=
          range_flatMap_split_gt (ringLen h 0) k1 (cell8b k1)
        let rPref (k₂ : ℕ) := (List.range (k₂ - (k1 + 1))).flatMap fun j => cell8b k1 (k1 + 1 + j)
        let rSuff (k₂ : ℕ) := (List.range (ringLen h 0 - k₂)).flatMap fun j => cell8b k1 (k₂ + j)
        have hrps : ∀ k₂, k1 + 1 ≤ k₂ → k₂ ≤ ringLen h 0 → rPref k₂ ++ rSuff k₂ = row8b k1 := by
          intro k₂ hlo hhi
          rw [hrow_eq]; simp only [rPref, rSuff]
          have hcat : List.range (k₂ - (k1 + 1)) ++
              (List.range (ringLen h 0 - k₂)).map (fun j => (k₂ - (k1 + 1)) + j) =
              List.range (ringLen h 0 - (k1 + 1)) := by
            apply List.ext_getElem (by simp; wr_omega)
            intro idx h1 h2
            by_cases hlt : idx < k₂ - (k1 + 1)
            · rw [List.getElem_append_left (by simp; wr_omega)]; simp
            · rw [List.getElem_append_right (by simp; wr_omega)]; simp; wr_omega
          rw [← hcat, List.flatMap_append, List.flatMap_map]
          congr 1; refine List.flatMap_congr fun j _ => ?_
          simp only [show k1 + 1 + (k₂ - (k1 + 1) + j) = k₂ + j by wr_omega]
        have hinit_in : Assn.free (q8b + 1 + (pref8b k1).length) ((suff8b k1).length + (2 + r)) =
            Assn.list (q8b + 1 + (pref8b k1).length) (rPref (k1 + 1)) *
            Assn.free (q8b + 1 + (pref8b k1).length + (rPref (k1 + 1)).length)
              ((rSuff (k1 + 1)).length + ((suff8b (k1 + 1)).length + (2 + r))) := by
          have hrs0 : rSuff (k1 + 1) = row8b k1 := by
            simpa [rPref] using hrps (k1 + 1) le_rfl (by wr_omega)
          simp only [rPref, Nat.sub_self, List.range_zero, List.flatMap_nil, List.length_nil,
            Nat.add_zero, Assn.list_nil, one_mul, hrs0]
          congr 1; rw [hsuff_split, List.length_append]; wr_omega
        sep_apply hinit_in
        sep_for (fun k2 (tmp2 : ℕ × ℕ × ℕ × ℕ) =>
          (⟨[q8b + 1 + (pref8b k1).length + (rPref k2).length, h, h * h, ringLen h 0, ringLen h 0, rv0,
             tmp2.1, k2, tmp2.2.1, k1, tmp2.2.2.1, tmp2.2.2.2],
            k1 + 1 ≤ k2 ∧ k2 ≤ ringLen h 0,
            (ringLen h 0 - k2) * (11 * tN.length + 280) +
            (ringLen h 0 - (k1 + 1)) * (ringLen h 0 * (11 * tN.length + 300) + 45) + 145,
            [Assn.list q (out7 h (h * h) (ringLen h 0) ++ out8a h (h * h) (ringLen h 0)), q8b ↦ 8,
             Assn.list (q8b + 1) (pref8b k1),
             Assn.list (q8b + 1 + (pref8b k1).length) (rPref k2),
             Assn.free (q8b + 1 + (pref8b k1).length + (rPref k2).length)
               ((rSuff k2).length + ((suff8b (k1 + 1)).length + (2 + r)))]⟩ : SInv))
          with ⟨r1w, r2w, n1w, n2w⟩
        · have hrs_split : rSuff k2 = cell8b k1 k2 ++ rSuff (k2 + 1) := by
            simp only [rSuff]
            rw [show ringLen h 0 - k2 = (ringLen h 0 - (k2 + 1)) + 1 by wr_omega,
              List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.add_zero]
            congr 1; refine List.flatMap_congr fun x _ => congrArg (cell8b k1) (by wr_omega)
          have hrp_grow : rPref (k2 + 1) = rPref k2 ++ cell8b k1 k2 := by
            simp only [rPref, show k2 + 1 - (k1 + 1) = (k2 - (k1 + 1)) + 1 by wr_omega,
              List.range_succ, List.flatMap_append, List.flatMap_singleton,
              show k1 + 1 + (k2 - (k1 + 1)) = k2 by wr_omega]
          have hcr : (ringLen h 0 - k2) * (11 * tN.length + 280) =
              (ringLen h 0 - (k2 + 1)) * (11 * tN.length + 280) + (11 * tN.length + 280) := by
            rw [show ringLen h 0 - k2 = (ringLen h 0 - (k2 + 1)) + 1 by wr_omega, Nat.succ_mul]
          sep_step; sep_step; sep_step
          · -- k2 = (k1 + 1) % L -> skip
            have hcell : cell8b k1 k2 = [] := by simp [cell8b, show k2 = (k1 + 1) % ringLen h 0 by wr_omega]
            have hrp_eq : rPref (k2 + 1) = rPref k2 := by rw [hrp_grow, hcell, List.append_nil]
            have hrs_eq : rSuff k2 = rSuff (k2 + 1) := by rw [hrs_split, hcell, List.nil_append]
            rw [← hrp_eq, hrs_eq]; sep_step
          · -- k2 ≠ (k1 + 1) % L
            sep_step
            · -- k1 = (k2 + 1) % L -> skip
              have hcell : cell8b k1 k2 = [] := by simp [cell8b, show k1 = (k2 + 1) % ringLen h 0 by wr_omega]
              have hrp_eq : rPref (k2 + 1) = rPref k2 := by rw [hrp_grow, hcell, List.append_nil]
              have hrs_eq : rSuff k2 = rSuff (k2 + 1) := by rw [hrs_split, hcell, List.nil_append]
              rw [← hrp_eq, hrs_eq]; sep_step
            · -- k2 ≠ n1 and k1 ≠ n2 -> emit pNoEdge
              have hcell : cell8b k1 k2 =
                  tN.map (EmitAtom.eval (h * h - ringVert h 0 k1) (h * h - ringVert h 0 k2) 0) := by
                simp [cell8b, show k2 ≠ (k1 + 1) % ringLen h 0 by wr_omega,
                  show k1 ≠ (k2 + 1) % ringLen h 0 by wr_omega]
              sep_step from (h, k1)
              sep_step from (h, k2)
              have hr1 : ringVert h 0 k1 < h * h := ringVert_lt (by wr_omega) (by wr_omega)
              have hr2 : ringVert h 0 k2 < h * h := ringVert_lt (by wr_omega) (by wr_omega)
              have hrem : Assn.free (q8b + 1 + (pref8b k1).length + (rPref k2).length)
                  ((rSuff k2).length + ((suff8b (k1 + 1)).length + (2 + r))) =
                  Assn.free (q8b + 1 + (pref8b k1).length + (rPref k2).length)
                    (tN.length + ((rSuff (k2 + 1)).length + ((suff8b (k1 + 1)).length + (2 + r)))) := by
                congr 1; rw [hrs_split, List.length_append, hcell, List.length_map]; wr_omega
              sep_apply hrem
              have hqlt8b : q8b + 1 + (pref8b k1).length + (rPref k2).length + tN.length < 2 ^ w := by
                have h1' := hps8b_len k1 (by wr_omega)
                have h2' : (rPref k2).length + tN.length ≤ (row8b k1).length := by
                  rw [← hrps k2 (by wr_omega) (by wr_omega), List.length_append, hrs_split, List.length_append,
                    hcell, List.length_map]; wr_omega
                have h3' : (row8b k1).length ≤ (suff8b k1).length := by
                  rw [hsuff_split, List.length_append]; wr_omega
                simp only [q8b] at *; wr_omega
              have hhtN : ∀ x ∈ tN, x.eval (h * h - ringVert h 0 k1) (h * h - ringVert h 0 k2) 0 < 2 ^ w ∧ x.constVal < 2 ^ w :=
                htN (h * h) _ _ (by wr_omega) (by wr_omega) (by wr_omega)
              sep_step from (q8b + 1 + (pref8b k1).length + (rPref k2).length,
                h * h - ringVert h 0 k1, h * h - ringVert h 0 k2, 0,
                (rSuff (k2 + 1)).length + ((suff8b (k1 + 1)).length + (2 + r)))
              have hgrow : Assn.list (q8b + 1 + (pref8b k1).length) (rPref k2) *
                  Assn.list (q8b + 1 + (pref8b k1).length + (rPref k2).length)
                    (tN.map (EmitAtom.eval (h * h - ringVert h 0 k1) (h * h - ringVert h 0 k2) 0)) =
                  Assn.list (q8b + 1 + (pref8b k1).length) (rPref (k2 + 1)) := by
                rw [hrp_grow, ← hcell, Assn.list_append]
              sep_apply hgrow
              have hq1 : q8b + 1 + (pref8b k1).length + (rPref k2).length + tN.length =
                  q8b + 1 + (pref8b k1).length + (rPref (k2 + 1)).length := by
                rw [hrp_grow, List.length_append, hcell, List.length_map]; wr_omega
              sep_step
        · have hrp_eq : rPref (ringLen h 0) = row8b k1 := by
            simpa [rSuff] using hrps (ringLen h 0) (by wr_omega) le_rfl
          have hrs_eq : (rSuff (ringLen h 0)).length = 0 := by simp [rSuff]
          have hgrow : Assn.list (q8b + 1) (pref8b k1) *
              Assn.list (q8b + 1 + (pref8b k1).length) (rPref (ringLen h 0)) =
              Assn.list (q8b + 1) (pref8b (k1 + 1)) := by
            rw [hrp_eq]; simp only [pref8b, List.range_succ, List.flatMap_append, List.flatMap_singleton,
              Assn.list_append]
          sep_apply hgrow
          have hq1 : q8b + 1 + (pref8b k1).length + (rPref (ringLen h 0)).length =
              q8b + 1 + (pref8b (k1 + 1)).length := by
            rw [hrp_eq]; simp only [pref8b, List.range_succ, List.flatMap_append, List.flatMap_singleton,
              List.length_append]; wr_omega
          have hfree1 : Assn.free (q8b + 1 + (pref8b k1).length + (rPref (ringLen h 0)).length)
              ((rSuff (ringLen h 0)).length + ((suff8b (k1 + 1)).length + (2 + r))) =
              Assn.free (q8b + 1 + (pref8b (k1 + 1)).length) ((suff8b (k1 + 1)).length + (2 + r)) := by
            rw [hq1, hrs_eq, Nat.zero_add]
          sep_apply hfree1
          sep_step
        · have hc_in : (ringLen h 0 - k1) * (ringLen h 0 * (11 * tN.length + 300) + 45) =
              (ringLen h 0 - (k1 + 1)) * (ringLen h 0 * (11 * tN.length + 300) + 45) +
              (ringLen h 0 * (11 * tN.length + 300) + 45) := by
            rw [show ringLen h 0 - k1 = (ringLen h 0 - (k1 + 1)) + 1 by wr_omega, Nat.succ_mul]
          have hle_n : (ringLen h 0 - (k1 + 1)) * (11 * tN.length + 300) ≤
              ringLen h 0 * (11 * tN.length + 300) := Nat.mul_le_mul (by wr_omega) le_rfl
          have hle_c : (ringLen h 0 - (k1 + 1)) * (11 * tN.length + 280) ≤
              (ringLen h 0 - (k1 + 1)) * (11 * tN.length + 300) := Nat.mul_le_mul_left _ (by wr_omega)
          have hrp0 : (rPref (k1 + 1)).length = 0 := by simp [rPref]
          wr_omega
      · have hpf : pref8b (ringLen h 0) = body8b := rfl
        have hs_end : Assn.free (q8b + 1 + (pref8b (ringLen h 0)).length) ((suff8b (ringLen h 0)).length + (2 + r)) =
            (q8b + 1 + body8b.length ↦ 0) * (q8b + 1 + body8b.length + 1 ↦ 0) *
            Assn.free (q + (out h (h * h) (ringLen h 0)).length) r := by
          have hsf : (suff8b (ringLen h 0)).length = 0 := by simp [suff8b]
          rw [hpf, hsf, Nat.zero_add, show 2 + r = 1 + (1 + r) by wr_omega, free_split1, free_split1]
          have : q8b + 1 + body8b.length + 1 + 1 = q + (out h (h * h) (ringLen h 0)).length := by
            simp [q8b, hout_len, ho8b_len]; wr_omega
          rw [this]; ac_rfl
        sep_apply hs_end
        rw [hpf]
        sep_step; sep_step; sep_step; sep_step
        have hm_all : Assn.list q (out7 h (h * h) (ringLen h 0) ++ out8a h (h * h) (ringLen h 0)) *
            (q8b ↦ 8) * Assn.list (q8b + 1) body8b *
            (q8b + 1 + body8b.length ↦ 7) * (q8b + 1 + body8b.length + 1 ↦ 0) =
            Assn.list q (out h (h * h) (ringLen h 0)) := by
          simp only [out, hbody8b_eq, List.cons_append, q8b, Assn.list_append, List.length_append,
            Assn.list_cons, Assn.list_nil, mul_one]; ac_rfl
        sep_apply hm_all
        sep_run
      · have hc0 : ringLen h 0 * (ringLen h 0 * (11 * tN.length + 300) + 45) =
            ringLen h 0 * ringLen h 0 * (11 * tN.length + 300) + 45 * ringLen h 0 := by
          rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm (ringLen h 0) 45]
        have hp8b0 : (pref8b 0).length = 0 := rfl
        have h0 : (ringLen h 0 - ringLen h 0) * (11 * tU.length + 220) = 0 := by simp
        wr_omega

/-! ## Top-level specification and `squareEmitMod` -/

/-- Polynomial time budget (`O(p^8)`) of `emitSquareGridDyn`. -/
def squareEmitCost (p : ℕ) : ℕ :=
  let h := hParam p
  let N := h * h
  let L := ringLen h 0
  50 * N + 500 +
  (N * (11 * tplVConnC.length + 50) + N * N * (11 * tplVDisjC.length + 50) + 60 * N + 300) +
  (2 * N * (11 * tplEdgeBetwC.length + 65) + 120 * h + 300) +
  (11 * tplC4Hdr.length + 11 * tplC56.length + 180 * L + 250) +
  (L * (11 * tplSegConnC.length + 11 * tplUniqEdgeC.length + 400) +
    L * L * (11 * tplNoEdgeC.length + 300) + 60 * L + 400) +
  (11 * tplC9to11.length + 5) + 500

/-- Specification of `emitSquareGridDyn`: writes `(squareGridDynFormula p).encode` at `q` in
polynomial space `squareEmitLenBound p` and polynomial time `squareEmitCost p`. -/
def emitSquareGridDynSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (q, p, r) args =>
    ⌜args = [q, p] ∧ q + squareEmitLenBound p < 2 ^ w⌝ *
    Assn.free q ((squareGridDynFormula p).encode.length + r) *
    $ ((squareEmitCost p : ℕ) : ℤ)
  post := fun (q, p, r) args v =>
    ⌜args = [q, p] ∧ v = q + (squareGridDynFormula p).encode.length⌝ *
    Assn.list q (squareGridDynFormula p).encode *
    Assn.free (q + (squareGridDynFormula p).encode.length) r

/-- Concrete specs for the four sub-emitters instantiated with the actual square-grid templates. -/
def emitSqC12Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (q, N, r) args =>
    ⌜args = [q, N] ∧ q + (sqC1Words N ++ sqC2Words N).length < 2 ^ w ∧ N + 32 < 2 ^ w⌝ *
    Assn.free q ((sqC1Words N ++ sqC2Words N).length + r) *
    $ ((N * (11 * tplVConnC.length + 50) + N * N * (11 * tplVDisjC.length + 50) + 60 * N + 300 : ℕ) : ℤ)
  post := fun (q, N, r) args v =>
    ⌜args = [q, N] ∧ v = q + (sqC1Words N ++ sqC2Words N).length⌝ *
    Assn.list q (sqC1Words N ++ sqC2Words N) * Assn.free (q + (sqC1Words N ++ sqC2Words N).length) r

def emitSqC3Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (q, h, N, r) args =>
    ⌜args = [q, h, N] ∧ 5 ≤ h ∧ N = h * h ∧ q + (sqC3Words h N).length < 2 ^ w ∧ N + 32 < 2 ^ w⌝ *
    Assn.free q ((sqC3Words h N).length + r) *
    $ ((2 * N * (11 * tplEdgeBetwC.length + 65) + 120 * h + 300 : ℕ) : ℤ)
  post := fun (q, h, N, r) args v =>
    ⌜args = [q, h, N] ∧ v = q + (sqC3Words h N).length⌝ *
    Assn.list q (sqC3Words h N) * Assn.free (q + (sqC3Words h N).length) r

def emitSqC456Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (q, h, N, L, r) args =>
    ⌜args = [q, h, N, L] ∧ 5 ≤ h ∧ N = h * h ∧ L = ringLen h 0 ∧
      q + (sqC4Words h N L ++ sqC56Words N).length < 2 ^ w ∧ N + 32 < 2 ^ w⌝ *
    Assn.free q ((sqC4Words h N L ++ sqC56Words N).length + r) *
    $ ((11 * tplC4Hdr.length + 11 * tplC56.length + 180 * L + 250 : ℕ) : ℤ)
  post := fun (q, h, N, L, r) args v =>
    ⌜args = [q, h, N, L] ∧ v = q + (sqC4Words h N L ++ sqC56Words N).length⌝ *
    Assn.list q (sqC4Words h N L ++ sqC56Words N) *
    Assn.free (q + (sqC4Words h N L ++ sqC56Words N).length) r

def emitSqC78Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (q, h, N, L, r) args =>
    ⌜args = [q, h, N, L] ∧ 5 ≤ h ∧ N = h * h ∧ L = ringLen h 0 ∧
      q + (sqC7Words h N L ++ sqC8aWords h N L ++ sqC8bWords h N L).length < 2 ^ w ∧ N + 32 < 2 ^ w⌝ *
    Assn.free q ((sqC7Words h N L ++ sqC8aWords h N L ++ sqC8bWords h N L).length + r) *
    $ ((L * (11 * tplSegConnC.length + 11 * tplUniqEdgeC.length + 400) +
        L * L * (11 * tplNoEdgeC.length + 300) + 60 * L + 400 : ℕ) : ℤ)
  post := fun (q, h, N, L, r) args v =>
    ⌜args = [q, h, N, L] ∧ v = q + (sqC7Words h N L ++ sqC8aWords h N L ++ sqC8bWords h N L).length⌝ *
    Assn.list q (sqC7Words h N L ++ sqC8aWords h N L ++ sqC8bWords h N L) *
    Assn.free (q + (sqC7Words h N L ++ sqC8aWords h N L ++ sqC8bWords h N L).length) r

set_option maxHeartbeats 1200000 in
theorem emitSquareGridDyn_meets {w : ℕ} {P : Program} {f pPref pC12 pC3 pC456 pC78 pC9 : ℕ}
    (hp : P.procs[f]? = some (emitSquareGridDyn pPref pC12 pC3 pC456 pC78 pC9))
    (hPref : Meets w P pPref (emitSqPrefixSpec w))
    (hC12 : Meets w P pC12 (emitSqC12Spec w))
    (hC3 : Meets w P pC3 (emitSqC3Spec w))
    (hC456 : Meets w P pC456 (emitSqC456Spec w))
    (hC78 : Meets w P pC78 (emitSqC78Spec w))
    (hC9 : Meets w P pC9 (emitSubstSpec w tplC9to11)) :
    Meets w P f (emitSquareGridDynSpec w) := by
  sep_enter ⟨q, p, r⟩ with hfit
  wr_set h := hParam p
  wr_set N := h * h
  wr_set L := ringLen h 0
  wr_set c := gridCenterRow p
  wr_set cIdx := gridVertex h c c
  have hh5 : 5 ≤ h := hParam_ge_five p
  have hlen_le : (squareGridDynFormula p).encode.length ≤ squareEmitLenBound p :=
    squareGridDynFormula_encode_length_le p
  have hN32 : N + 32 < 2 ^ w := by
    have : 2 * (N + 3) + 30 ≤ squareEmitLenBound p := by
      simp only [squareEmitLenBound, sqStaticLen, N, h]; wr_omega
    wr_omega
  have hh_lt : h < N := by show h < h * h; wr_nlinarith
  have hp2_lt : 8 * (p * p) < h := by
    have : h = 8 * (p * p) + 2 * p + 5 := by simp [h, hParam]; ring
    wr_omega
  have hc_lt : c < h := by
    have h1 : h = 8 * (p * p) + 2 * p + 5 := by simp [h, hParam]; ring
    have h2 : c = 4 * (p * p) + p + 2 := by simp [c, gridCenterRow]; ring
    wr_omega
  have hcIdx_lt : cIdx < N := gridVertex_lt hc_lt hc_lt
  have hL_lt : L < N := by
    have h1 : L = 4 * (h - 1) := rfl
    have h2 : 4 * (h - 1) + 4 = 4 * h := by wr_omega
    show L < h * h; wr_nlinarith
  have hh_eq : 8 * (p * p) + 2 * p + 5 = h := by simp [h, hParam]; ring
  have hc_eq : 4 * (p * p) + p + 2 = c := by simp [c, gridCenterRow]; ring
  have hL_eq : 4 * (h - 1) = L := rfl
  have hcIdx_eq : c * h + c = cIdx := rfl
  sep_step; sep_step
  have hh1_eq : h_1 = h := by rw [hh_1, hh_eq]
  have hNfit1 : h_1 * h_1 < 2 ^ w := by rw [hh1_eq]; exact lt_trans (by wr_omega : N < N + 32) hN32
  have hN1_eq : h_1 * h_1 = N := by rw [hh1_eq]
  sep_step; sep_step
  have hL1_eq : L_1 = L := by rw [hL_1, hh1_eq, hL_eq]
  sep_step
  have hc1_eq : c_1 = c := by rw [hc_1, hc_eq]
  have hch_fit : c_1 * h_1 < 2 ^ w := by
    rw [hc1_eq, hh1_eq]; have : c * h ≤ cIdx := Nat.le_add_right _ _; wr_omega
  have hchc_fit : c_1 * h_1 + c_1 < 2 ^ w := by rw [hc1_eq, hh1_eq, hcIdx_eq]; wr_omega
  sep_step
  have hcIdx1_eq : cIdx_1 = cIdx := by rw [hcIdx_1, hc1_eq, hh1_eq, hcIdx_eq]
  have hdecomp : (squareGridDynFormula p).encode =
      sqPrefixWords N ++ (sqC1Words N ++ sqC2Words N) ++ sqC3Words h N ++
      (sqC4Words h N L ++ sqC56Words N) ++
      (sqC7Words h N L ++ sqC8aWords h N L ++ sqC8bWords h N L) ++
      sqC9to11Words N cIdx := by
    rw [squareGridDynFormula_encode_eq p]
    simp only [sqPrefixWords, List.append_assoc, h, N, L, c, cIdx]
  wr_set s1 := sqPrefixWords N
  wr_set s2 := sqC1Words N ++ sqC2Words N
  wr_set s3 := sqC3Words h N
  wr_set s4 := sqC4Words h N L ++ sqC56Words N
  wr_set s5 := sqC7Words h N L ++ sqC8aWords h N L ++ sqC8bWords h N L
  wr_set s6 := sqC9to11Words N cIdx
  have hlen6 : (squareGridDynFormula p).encode.length =
      s1.length + s2.length + s3.length + s4.length + s5.length + tplC9to11.length := by
    rw [hdecomp]; simp only [List.length_append, s6, sqC9to11Words, List.length_map]
  have hqfit : q + (s1.length + s2.length + s3.length + s4.length + s5.length + tplC9to11.length) < 2 ^ w := by
    wr_omega
  have hfit1 : q + (sqPrefixWords N).length < 2 ^ w := by show q + s1.length < 2 ^ w; wr_omega
  have hfit2 : q + s1.length + (sqC1Words N ++ sqC2Words N).length < 2 ^ w := by show q + s1.length + s2.length < 2 ^ w; wr_omega
  have hfit3 : q + s1.length + s2.length + (sqC3Words h N).length < 2 ^ w := by show q + s1.length + s2.length + s3.length < 2 ^ w; wr_omega
  have hfit4 : q + s1.length + s2.length + s3.length + (sqC4Words h N L ++ sqC56Words N).length < 2 ^ w := by
    show q + s1.length + s2.length + s3.length + s4.length < 2 ^ w; wr_omega
  have hfit5 : q + s1.length + s2.length + s3.length + s4.length +
      (sqC7Words h N L ++ sqC8aWords h N L ++ sqC8bWords h N L).length < 2 ^ w := by
    show q + s1.length + s2.length + s3.length + s4.length + s5.length < 2 ^ w; wr_omega
  have hfit6 : q + s1.length + s2.length + s3.length + s4.length + s5.length + tplC9to11.length < 2 ^ w := by wr_omega
  have hfree0 : Assn.free q ((squareGridDynFormula p).encode.length + r) =
      Assn.free q (s1.length + (s2.length + s3.length + s4.length + s5.length + tplC9to11.length + r)) :=
    congrArg (Assn.free q) (by rw [hlen6]; simp only [Nat.add_assoc])
  sep_apply hfree0
  sep_step from (q, N, s2.length + s3.length + s4.length + s5.length + tplC9to11.length + r)
  have hfree1 : Assn.free (q + s1.length) (s2.length + s3.length + s4.length + s5.length + tplC9to11.length + r) =
      Assn.free (q + s1.length) (s2.length + (s3.length + s4.length + s5.length + tplC9to11.length + r)) :=
    congrArg (Assn.free _) (by simp only [Nat.add_assoc])
  sep_apply hfree1
  sep_step from (q + s1.length, N, s3.length + s4.length + s5.length + tplC9to11.length + r)
  have hfree2 : Assn.free (q + s1.length + s2.length) (s3.length + s4.length + s5.length + tplC9to11.length + r) =
      Assn.free (q + s1.length + s2.length) (s3.length + (s4.length + s5.length + tplC9to11.length + r)) :=
    congrArg (Assn.free _) (by simp only [Nat.add_assoc])
  sep_apply hfree2
  sep_step from (q + s1.length + s2.length, h, N, s4.length + s5.length + tplC9to11.length + r)
  have hfree3 : Assn.free (q + s1.length + s2.length + s3.length) (s4.length + s5.length + tplC9to11.length + r) =
      Assn.free (q + s1.length + s2.length + s3.length) (s4.length + (s5.length + tplC9to11.length + r)) :=
    congrArg (Assn.free _) (by simp only [Nat.add_assoc])
  sep_apply hfree3
  sep_step from (q + s1.length + s2.length + s3.length, h, N, L, s5.length + tplC9to11.length + r)
  have hfree4 : Assn.free (q + s1.length + s2.length + s3.length + s4.length) (s5.length + tplC9to11.length + r) =
      Assn.free (q + s1.length + s2.length + s3.length + s4.length) (s5.length + (tplC9to11.length + r)) :=
    congrArg (Assn.free _) (by simp only [Nat.add_assoc])
  sep_apply hfree4
  sep_step from (q + s1.length + s2.length + s3.length + s4.length, h, N, L, tplC9to11.length + r)
  have hht9 : ∀ x ∈ tplC9to11, x.eval (N + 1) (N - cIdx) (N + 4) < 2 ^ w ∧ x.constVal < 2 ^ w :=
    tplC9to11_bounds (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
  sep_step from (q + s1.length + s2.length + s3.length + s4.length + s5.length,
    N + 1, N - cIdx, N + 4, r)
  have hmerge : Assn.list q s1 * Assn.list (q + s1.length) s2 *
      Assn.list (q + s1.length + s2.length) s3 *
      Assn.list (q + s1.length + s2.length + s3.length) s4 *
      Assn.list (q + s1.length + s2.length + s3.length + s4.length) s5 *
      Assn.list (q + s1.length + s2.length + s3.length + s4.length + s5.length)
        (tplC9to11.map (EmitAtom.eval (N + 1) (N - cIdx) (N + 4))) =
      Assn.list q (squareGridDynFormula p).encode := by
    rw [hdecomp]
    simp only [Assn.list_append, List.length_append, s6, sqC9to11Words, Nat.add_assoc]
  sep_apply hmerge
  have hfin : q + s1.length + s2.length + s3.length + s4.length + s5.length + tplC9to11.length =
      q + (squareGridDynFormula p).encode.length := by wr_omega
  sep_run
  have hcost : squareEmitCost p =
      50 * N + 500 +
      (N * (11 * tplVConnC.length + 50) + N * N * (11 * tplVDisjC.length + 50) + 60 * N + 300) +
      (2 * N * (11 * tplEdgeBetwC.length + 65) + 120 * h + 300) +
      (11 * tplC4Hdr.length + 11 * tplC56.length + 180 * L + 250) +
      (L * (11 * tplSegConnC.length + 11 * tplUniqEdgeC.length + 400) +
        L * L * (11 * tplNoEdgeC.length + 300) + 60 * L + 400) +
      (11 * tplC9to11.length + 5) + 500 := rfl
  rw [hcost]; push_cast; wr_omega

/-- Linkable deterministic module emitting `(squareGridDynFormula p).encode` at run time. -/
def squareEmitMod : Module String :=
  ⟨[("emitSquareGridDyn", fun idx =>
      emitSquareGridDyn (idx "sqPref") (idx "sqC12") (idx "sqC3")
        (idx "sqC456") (idx "sqC78") (idx "sqTplC9")),
    ("sqPref", fun idx => emitSqPrefix (idx "sqHdrProc")),
    ("sqC12", fun idx => emitSqC12 (idx "sqTplVConn") (idx "sqTplVDisj")),
    ("sqC3", fun idx => emitSqC3 (idx "sqTplEdge")),
    ("sqC456", fun idx => emitSqC456 (idx "sqTplC4Hdr") (idx "sqTplC56") (idx "sqRingVert")),
    ("sqC78", fun idx => emitSqC78 (idx "sqTplSeg") (idx "sqTplUniq") (idx "sqTplNoEdge") (idx "sqRingVert")),
    ("sqRingVert", fun _ => ringVertProc),
    ("sqHdrProc", fun _ => emitConstProc sqHdr),
    ("sqTplVConn", fun _ => emitSubstProc tplVConnC),
    ("sqTplVDisj", fun _ => emitSubstProc tplVDisjC),
    ("sqTplEdge", fun _ => emitSubstProc tplEdgeBetwC),
    ("sqTplC4Hdr", fun _ => emitSubstProc tplC4Hdr),
    ("sqTplC56", fun _ => emitSubstProc tplC56),
    ("sqTplSeg", fun _ => emitSubstProc tplSegConnC),
    ("sqTplUniq", fun _ => emitSubstProc tplUniqEdgeC),
    ("sqTplNoEdge", fun _ => emitSubstProc tplNoEdgeC),
    ("sqTplC9", fun _ => emitSubstProc tplC9to11)]⟩

theorem squareEmitMod_noRand : squareEmitMod.NoRand := by
  intro q hq idx
  simp only [squareEmitMod, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · wram_no_rand
  · wram_no_rand
  · wram_no_rand
  · wram_no_rand
  · wram_no_rand
  · wram_no_rand
  · wram_no_rand
  · exact emitConstProc_noRand sqHdr
  · exact emitSubstProc_noRand tplVConnC
  · exact emitSubstProc_noRand tplVDisjC
  · exact emitSubstProc_noRand tplEdgeBetwC
  · exact emitSubstProc_noRand tplC4Hdr
  · exact emitSubstProc_noRand tplC56
  · exact emitSubstProc_noRand tplSegConnC
  · exact emitSubstProc_noRand tplUniqEdgeC
  · exact emitSubstProc_noRand tplNoEdgeC
  · exact emitSubstProc_noRand tplC9to11

theorem squareEmitMod_names_nodup : squareEmitMod.names.Nodup := by decide

theorem squareEmitMod_meets {w : ℕ} {P : Program} {idx : String → ℕ}
    (hP : squareEmitMod.Placed P idx) :
    Meets w P (idx "emitSquareGridDyn") (emitSquareGridDynSpec w) := by
  have hHdr := emitConstProc_meets (w := w) sqHdr
    (hP.get (n := "sqHdrProc") (b := fun _ => emitConstProc sqHdr) (by simp [squareEmitMod]))
  have hRV := ringVertProc_meets (w := w)
    (hP.get (n := "sqRingVert") (b := fun _ => ringVertProc) (by simp [squareEmitMod]))
  have hVC := emitSubstProc_meets (w := w) tplVConnC
    (hP.get (n := "sqTplVConn") (b := fun _ => emitSubstProc tplVConnC) (by simp [squareEmitMod]))
  have hVD := emitSubstProc_meets (w := w) tplVDisjC
    (hP.get (n := "sqTplVDisj") (b := fun _ => emitSubstProc tplVDisjC) (by simp [squareEmitMod]))
  have hEd := emitSubstProc_meets (w := w) tplEdgeBetwC
    (hP.get (n := "sqTplEdge") (b := fun _ => emitSubstProc tplEdgeBetwC) (by simp [squareEmitMod]))
  have hC4 := emitSubstProc_meets (w := w) tplC4Hdr
    (hP.get (n := "sqTplC4Hdr") (b := fun _ => emitSubstProc tplC4Hdr) (by simp [squareEmitMod]))
  have h56 := emitSubstProc_meets (w := w) tplC56
    (hP.get (n := "sqTplC56") (b := fun _ => emitSubstProc tplC56) (by simp [squareEmitMod]))
  have hSg := emitSubstProc_meets (w := w) tplSegConnC
    (hP.get (n := "sqTplSeg") (b := fun _ => emitSubstProc tplSegConnC) (by simp [squareEmitMod]))
  have hUq := emitSubstProc_meets (w := w) tplUniqEdgeC
    (hP.get (n := "sqTplUniq") (b := fun _ => emitSubstProc tplUniqEdgeC) (by simp [squareEmitMod]))
  have hNo := emitSubstProc_meets (w := w) tplNoEdgeC
    (hP.get (n := "sqTplNoEdge") (b := fun _ => emitSubstProc tplNoEdgeC) (by simp [squareEmitMod]))
  have hC9 := emitSubstProc_meets (w := w) tplC9to11
    (hP.get (n := "sqTplC9") (b := fun _ => emitSubstProc tplC9to11) (by simp [squareEmitMod]))
  have hPref := emitSqPrefix_meets
    (hP.get (n := "sqPref") (b := fun idx => emitSqPrefix (idx "sqHdrProc")) (by simp [squareEmitMod])) hHdr
  have hC12 : Meets w P (idx "sqC12") (emitSqC12Spec w) :=
    emitSqC12_meets_aux tplVConnC tplVDisjC
      (fun N a c ha hc hN => by subst hc; exact tplVConnC_bounds (by wr_omega) (by wr_omega) (by wr_omega))
      (fun N a b ha hb hN => tplVDisjC_bounds (by wr_omega) (by wr_omega) (by wr_omega))
      (hP.get (n := "sqC12") (b := fun idx => emitSqC12 (idx "sqTplVConn") (idx "sqTplVDisj")) (by simp [squareEmitMod]))
      hVC hVD
  have hC3 : Meets w P (idx "sqC3") (emitSqC3Spec w) :=
    emitSqC3_meets_aux tplEdgeBetwC
      (fun N a b ha hb hN => tplEdgeBetwC_bounds (by wr_omega) (by wr_omega) (by wr_omega))
      (hP.get (n := "sqC3") (b := fun idx => emitSqC3 (idx "sqTplEdge")) (by simp [squareEmitMod])) hEd
  have hC456 : Meets w P (idx "sqC456") (emitSqC456Spec w) :=
    emitSqC456_meets_aux tplC4Hdr tplC56
      (fun N hN => tplC4Hdr_bounds (by wr_omega) (by wr_omega))
      (fun N hN => tplC56_bounds (by wr_omega) (by wr_omega))
      (hP.get (n := "sqC456") (b := fun idx => emitSqC456 (idx "sqTplC4Hdr") (idx "sqTplC56") (idx "sqRingVert")) (by simp [squareEmitMod]))
      hC4 h56 hRV
  have hC78 : Meets w P (idx "sqC78") (emitSqC78Spec w) :=
    emitSqC78_meets_aux tplSegConnC tplUniqEdgeC tplNoEdgeC
      (fun N b hb hN => tplSegConnC_bounds (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega))
      (fun N a b ha hb hN => tplUniqEdgeC_bounds (by wr_omega) (by wr_omega) (by wr_omega))
      (fun N a b ha hb hN => tplNoEdgeC_bounds (by wr_omega) (by wr_omega) (by wr_omega))
      (hP.get (n := "sqC78") (b := fun idx => emitSqC78 (idx "sqTplSeg") (idx "sqTplUniq") (idx "sqTplNoEdge") (idx "sqRingVert")) (by simp [squareEmitMod]))
      hSg hUq hNo hRV
  exact emitSquareGridDyn_meets
    (hP.get (n := "emitSquareGridDyn") (b := fun idx =>
      emitSquareGridDyn (idx "sqPref") (idx "sqC12") (idx "sqC3")
        (idx "sqC456") (idx "sqC78") (idx "sqTplC9")) (by simp [squareEmitMod]))
    hPref hC12 hC3 hC456 hC78 hC9

end MinorDecomp

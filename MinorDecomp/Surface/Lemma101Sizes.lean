module

public import MinorDecomp.Nest.Lemma102
public import MinorDecomp.Nest.Lemma105
import Mathlib.Computability.Partrec
import MinorDecomp.Wram.FastArithHook

/-!
# The sizes of Lemma 10.1

The proof of Lemma 10.1 (`lem:r5g-local`, Section 10) grows the surface one
band at a time, in at most `h = C(p, 2)` stages, with `p = |V(H)|`. A disk at stage `j` needs
`s_j` cycles and `s_j` radial paths. The sizes are computed backwards from the last stage:
`s_h = max {M, 10}`, and for `j = h - 1, …, 0`,

  `n = s_{j+1}`, `r = D n`, `B = B_p(r)`, `T = T(p, B)`, `s_j = T + 4p² + (10D + 1) n + 20`,

with the mesh order `M` of Lemma 10.9, the constant `D` of Lemma 10.7, `B_p` of Lemma 10.5
(`crossingBudget`) and `T` of Lemma 10.2 (`fillOrderBound m`, where `m` is the constant of
Lemma 10.8). Then `σ = s_0 + M + h (D + 3) + 10`, and `Q` is the larger of the height of
Lemma 13.1 at `(p, σ)` and `3σ + 5`.

This file defines these numbers, proves that they are computable, and proves the inequalities
that the proof of Lemma 10.1 uses: each stage has room for the test radial paths, the restricted
graph and the band (`surfaceCrop_add_le`), the sizes shrink from stage to stage, and `σ` bounds the
apices, the genus, the breadth and the depth (`le_surfaceSigma_*`).
-/

@[expose] public section

namespace MinorDecomp

/-- The restriction index `c = T + 8r + 8` of a stage whose next stage has size `n`, with `r = D n`,
`B = B_p(r)` and `T = T(p, B)` (Lemma 10.1, pseudocode step 2). -/
def surfaceCrop (m : ℕ → ℕ → ℕ) (p D n : ℕ) : ℕ :=
  fillOrderBound m p (crossingBudget p (D * n)) + 8 * (D * n) + 8

/-- The size `s_j = T + 4p² + (10D + 1) n + 20` of a stage whose next stage has size `n`
(Lemma 10.1), with `T = T(p, B_p(D n))`. -/
def surfaceStep (m : ℕ → ℕ → ℕ) (p D n : ℕ) : ℕ :=
  fillOrderBound m p (crossingBudget p (D * n)) + 4 * p ^ 2 + (10 * D + 1) * n + 20

/-- The size `s_{h-k}` of the stage `k` steps before the last one: `s_h = max {M, 10}`, and each
step back applies `surfaceStep` (Lemma 10.1). -/
def surfaceSizeFrom (m : ℕ → ℕ → ℕ) (p D M : ℕ) : ℕ → ℕ
  | 0 => max M 10
  | k + 1 => surfaceStep m p D (surfaceSizeFrom m p D M k)

/-- The size `s_j` of stage `j ≤ h` (Lemma 10.1). -/
def surfaceSize (m : ℕ → ℕ → ℕ) (p h D M j : ℕ) : ℕ :=
  surfaceSizeFrom m p D M (h - j)

/-- The bound `σ = s_0 + M + h (D + 3) + 10` of Lemma 10.1, with `h = C(p, 2)`. -/
def surfaceSigma (m : ℕ → ℕ → ℕ) (p D M : ℕ) : ℕ :=
  surfaceSize m p (p.choose 2) D M 0 + M + p.choose 2 * (D + 3) + 10

/-- The wall height `Q` of Lemma 10.1: at least the height `Qc p σ` of Lemma 13.1 at
`(p, σ)`, and at least `3σ + 5`. -/
def surfaceHeight (Qc : ℕ → ℕ → ℕ) (p σ : ℕ) : ℕ :=
  max (Qc p σ) (3 * σ + 5)

end MinorDecomp

end

public section

namespace MinorDecomp

variable {m : ℕ → ℕ → ℕ} {p D M n : ℕ}

/-! ## One stage -/

/-- The size of a stage is at least the size of the next one. -/
theorem le_surfaceStep (m : ℕ → ℕ → ℕ) (p D n : ℕ) : n ≤ surfaceStep m p D n := by
  unfold surfaceStep
  have : n ≤ (10 * D + 1) * n := Nat.le_mul_of_pos_left n (by omega)
  omega

/-- The restricted graph and the `D n` cycles of the band fit below cycle `s_j - 1`:
`c + D n + 2 ≤ s_j` (Lemma 10.1). -/
theorem surfaceCrop_add_le (m : ℕ → ℕ → ℕ) (p D n : ℕ) :
    surfaceCrop m p D n + D * n + 2 ≤ surfaceStep m p D n := by
  unfold surfaceCrop surfaceStep
  have : (10 * D + 1) * n = 10 * (D * n) + n := by ring
  omega

/-- The `T` test radial paths and the `n` radial paths of the next stage fit among the `s_j` radial
paths. -/
theorem fill_add_le_surfaceStep (m : ℕ → ℕ → ℕ) (p D n : ℕ) :
    fillOrderBound m p (crossingBudget p (D * n)) + n ≤ surfaceStep m p D n := by
  unfold surfaceStep
  have : n ≤ (10 * D + 1) * n := Nat.le_mul_of_pos_left n (by omega)
  omega

/-- The `4p² + 1` cycles that Lemma 10.5 needs after cycle `C_T` fit inside the stage. -/
theorem fill_add_rings_lt_surfaceStep (m : ℕ → ℕ → ℕ) (p D n : ℕ) :
    fillOrderBound m p (crossingBudget p (D * n)) + 4 * p ^ 2 + 1 < surfaceStep m p D n := by
  unfold surfaceStep
  omega

/-- The budget `B_p(r)` of Lemma 10.5 is at least `8r`. -/
theorem eight_mul_le_crossingBudget (p r : ℕ) : 8 * r ≤ crossingBudget p r := by
  unfold crossingBudget
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have h1 : r < 37 ^ r := Nat.lt_pow_self (by norm_num)
  have h2 : 37 ^ (r + 1) ≤ 37 ^ (36 * max (4 * r) (2 * p ^ 2)) :=
    Nat.pow_le_pow_right (by norm_num) (by
      have : 4 * r ≤ max (4 * r) (2 * p ^ 2) := le_max_left _ _
      omega)
  calc 8 * r ≤ 37 * 37 ^ r := by omega
    _ = 37 ^ (r + 1) := by ring
    _ ≤ _ := h2

/-- The budget `B_p(r)` of Lemma 10.5 is at least `2` once `p ≥ 1`. -/
theorem two_le_crossingBudget {p : ℕ} (hp : 1 ≤ p) (r : ℕ) : 2 ≤ crossingBudget p r := by
  unfold crossingBudget
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp
  have h1 : 1 ≤ 36 * max (4 * r) (2 * p ^ 2) := by
    have : 2 * p ^ 2 ≤ max (4 * r) (2 * p ^ 2) := le_max_right _ _
    omega
  calc 2 ≤ 37 ^ 1 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h1

/-! ## The sizes of the stages -/

theorem surfaceSizeFrom_zero (m : ℕ → ℕ → ℕ) (p D M : ℕ) :
    surfaceSizeFrom m p D M 0 = max M 10 := rfl

theorem surfaceSizeFrom_succ (m : ℕ → ℕ → ℕ) (p D M k : ℕ) :
    surfaceSizeFrom m p D M (k + 1) = surfaceStep m p D (surfaceSizeFrom m p D M k) := rfl

/-- The sizes grow going back from the last stage. -/
theorem surfaceSizeFrom_mono (m : ℕ → ℕ → ℕ) (p D M : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    surfaceSizeFrom m p D M k ≤ surfaceSizeFrom m p D M l := by
  induction hkl with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_surfaceStep m p D _)

/-- Every stage has at least `max {M, 10}` cycles and radial paths. -/
theorem max_le_surfaceSizeFrom (m : ℕ → ℕ → ℕ) (p D M k : ℕ) :
    max M 10 ≤ surfaceSizeFrom m p D M k :=
  surfaceSizeFrom_mono m p D M (Nat.zero_le k)

/-- Every stage is at most the first one. -/
theorem surfaceSize_le_zero (m : ℕ → ℕ → ℕ) (p h D M j : ℕ) :
    surfaceSize m p h D M j ≤ surfaceSize m p h D M 0 :=
  surfaceSizeFrom_mono m p D M (by omega)

/-! ## The bounds `σ` and `Q` -/

/-- `σ ≥ 10` (Lemma 10.1, statement). -/
theorem ten_le_surfaceSigma (m : ℕ → ℕ → ℕ) (p D M : ℕ) : 10 ≤ surfaceSigma m p D M := by
  unfold surfaceSigma
  omega

/-- The first stage and the `M + 2` cycles of the mesh fit among the `σ` cycles of Lemma 13.1. -/
theorem le_surfaceSigma_rings (m : ℕ → ℕ → ℕ) (p D M : ℕ) :
    surfaceSize m p (p.choose 2) D M 0 + M + 2 ≤ surfaceSigma m p D M := by
  unfold surfaceSigma
  omega

/-- The apices of Lemma 10.1 (at most `h` from Lemma 13.1, `D` for each of at most `h` bands, and
`s_0` from the fill) are at most `σ`. -/
theorem le_surfaceSigma_apices (m : ℕ → ℕ → ℕ) (p D M : ℕ) :
    p.choose 2 + p.choose 2 * D + surfaceSize m p (p.choose 2) D M 0 ≤
      surfaceSigma m p D M := by
  unfold surfaceSigma
  have : p.choose 2 * (D + 3) = p.choose 2 * D + 3 * p.choose 2 := by ring
  omega

/-- The Euler genus, at most `2h`, is at most `σ`. -/
theorem le_surfaceSigma_genus (m : ℕ → ℕ → ℕ) (p D M : ℕ) :
    2 * p.choose 2 ≤ surfaceSigma m p D M := by
  unfold surfaceSigma
  have : p.choose 2 * (D + 3) = p.choose 2 * D + 3 * p.choose 2 := by ring
  omega

/-- The breadth and the depth of the fill, at most `s_0`, are at most `σ`. -/
theorem le_surfaceSigma_fill (m : ℕ → ℕ → ℕ) (p D M j : ℕ) :
    surfaceSize m p (p.choose 2) D M j ≤ surfaceSigma m p D M := by
  have := surfaceSize_le_zero m p (p.choose 2) D M j
  unfold surfaceSigma
  omega

/-- `Q ≥ 3σ + 5` (Lemma 10.1, statement). -/
theorem le_surfaceHeight (Qc : ℕ → ℕ → ℕ) (p σ : ℕ) : 3 * σ + 5 ≤ surfaceHeight Qc p σ :=
  le_max_right _ _

/-- `Q` is at least the height of Lemma 13.1 at `(p, σ)`. -/
theorem le_surfaceHeight_wall (Qc : ℕ → ℕ → ℕ) (p σ : ℕ) : Qc p σ ≤ surfaceHeight Qc p σ :=
  le_max_left _ _

/-! ## Computability -/

private theorem primrec_max : Primrec₂ (fun a b : ℕ => max a b) := by
  have h : (fun a b : ℕ => max a b) = fun a b => a + (b - a) := by
    funext a b; omega
  rw [h]
  exact Primrec.nat_add.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd Primrec.fst)

/-- `B_p(r)` is computable. -/
theorem computable_crossingBudget : Computable₂ crossingBudget := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hL : Primrec₂ (fun p r : ℕ => max (4 * r) (2 * p ^ 2)) :=
    primrec_max.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.const 2) (hpow.comp Primrec.fst (Primrec.const 2)))
  exact (hpow.comp (Primrec.const 37)
    (Primrec.nat_mul.comp (Primrec.const 36) hL)).to_comp

/-- The size of one stage is computable in `(p, D, n)`, when `m` is. -/
theorem computable_surfaceStep (hm : Computable₂ m) :
    Computable (fun x : ℕ × ℕ × ℕ => surfaceStep m x.1 x.2.1 x.2.2) := by
  unfold surfaceStep
  have hDn : Computable (fun x : ℕ × ℕ × ℕ => x.2.1 * x.2.2) :=
    Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
  have hT : Computable (fun x : ℕ × ℕ × ℕ =>
      fillOrderBound m x.1 (crossingBudget x.1 (x.2.1 * x.2.2))) :=
    (fillOrderBound_computable hm).comp Computable.fst
      (computable_crossingBudget.comp Computable.fst hDn)
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hp2 : Computable (fun x : ℕ × ℕ × ℕ => 4 * x.1 ^ 2) :=
    (Primrec.nat_mul.comp (Primrec.const 4) (hpow.comp Primrec.fst (Primrec.const 2))).to_comp
  have hn : Computable (fun x : ℕ × ℕ × ℕ => (10 * x.2.1 + 1) * x.2.2) :=
    (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 10)
        (Primrec.fst.comp Primrec.snd)) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd)).to_comp
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hT hp2) hn)
    (Computable.const 20)

/-- `surfaceSizeFrom` agrees with a `Nat.rec`, for computability. -/
private theorem surfaceSizeFrom_eq_rec (m : ℕ → ℕ → ℕ) (p D M k : ℕ) :
    surfaceSizeFrom m p D M k =
      Nat.rec (motive := fun _ => ℕ) (max M 10)
        (fun _ IH => surfaceStep m p D IH) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [surfaceSizeFrom_succ, ih]

/-- An iteration `st^[k] (g x)` is computable when `g` and `st` are. -/
private theorem computable_rec_iter {α : Type} [Primcodable α] {g : α → ℕ} {st : α → ℕ → ℕ}
    (hg : Computable g) (hst : Computable₂ st) :
    Computable (fun x : α × ℕ =>
      Nat.rec (motive := fun _ => ℕ) (g x.1) (fun _ IH => st x.1 IH) x.2) := by
  have hh : Computable₂ (fun (x : α × ℕ) (y : ℕ × ℕ) => st x.1 y.2) :=
    hst.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd)
  exact Computable.nat_rec (f := fun x : α × ℕ => x.2) (g := fun x : α × ℕ => g x.1)
    (h := fun (x : α × ℕ) (y : ℕ × ℕ) => st x.1 y.2) Computable.snd (hg.comp Computable.fst) hh

/-- The sizes `s_{h-k}` are computable in `(p, D, M, k)`, when `m` is. -/
theorem computable_surfaceSizeFrom (hm : Computable₂ m) :
    Computable (fun x : (ℕ × ℕ × ℕ) × ℕ => surfaceSizeFrom m x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have hstep := computable_surfaceStep hm
  have h1 : Computable (fun q : (ℕ × ℕ × ℕ) × ℕ => ((q.1.1, q.1.2.1, q.2) : ℕ × ℕ × ℕ)) :=
    Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
        Computable.snd)
  have hst : Computable₂ (fun (a : ℕ × ℕ × ℕ) (n : ℕ) => surfaceStep m a.1 a.2.1 n) :=
    (hstep.comp h1).of_eq fun q => rfl
  have hg : Computable (fun a : ℕ × ℕ × ℕ => max a.2.2 10) :=
    primrec_max.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 10)
  exact (computable_rec_iter hg hst).of_eq fun x => (surfaceSizeFrom_eq_rec m _ _ _ _).symm

/-- `σ` is computable in `(p, D, M)`, when `m` is. -/
theorem computable_surfaceSigma (hm : Computable₂ m) :
    Computable (fun x : ℕ × ℕ × ℕ => surfaceSigma m x.1 x.2.1 x.2.2) := by
  have hch : Primrec (fun p : ℕ => p.choose 2) := by
    have h : (fun p : ℕ => p.choose 2) = fun p => p * (p - 1) / 2 := by
      funext p; exact Nat.choose_two_right p
    rw [h]
    exact Primrec.nat_div.comp (Primrec.nat_mul.comp Primrec.id
      (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))) (Primrec.const 2)
  have hs0 : Computable (fun x : ℕ × ℕ × ℕ => surfaceSize m x.1 (x.1.choose 2) x.2.1 x.2.2 0) := by
    unfold surfaceSize
    exact (computable_surfaceSizeFrom hm).comp (Computable.pair Computable.id
      (Primrec.nat_sub.to_comp.comp (hch.to_comp.comp Computable.fst) (Computable.const 0)))
  unfold surfaceSigma
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hs0
      (Computable.snd.comp Computable.snd))
      (Primrec.nat_mul.to_comp.comp (hch.to_comp.comp Computable.fst)
        (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
          (Computable.const 3))))
    (Computable.const 10)

/-- `Q` is computable in `(p, σ)`, when the height of Lemma 13.1 is. -/
theorem computable_surfaceHeight {Qc : ℕ → ℕ → ℕ} (hQ : Computable₂ Qc) :
    Computable₂ (surfaceHeight Qc) := by
  unfold surfaceHeight
  exact primrec_max.to_comp.comp hQ
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 3) Computable.snd) (Computable.const 5))

end MinorDecomp

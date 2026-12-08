module

public import MinorDecomp.Drivers.DecomposeContracts
import Mathlib.Computability.Primrec.List
import MinorDecomp.Wram.FastArithHook

/-!
# Bounds for the small-input branch of Decompose

The fallback is used below the joint threshold. There are finitely many
represented graph sizes to charge for each encoded target. Its space
bound controls answer length, and the maximum of its time bounds over
those sizes contributes a computable constant.
-/

@[expose] public section

namespace MinorDecomp

/-- Recover the represented size from the two words of a target header. -/
def encodedTargetSize (target : List ℕ) : ℕ :=
  target.getD 0 0 + target.getD 1 0

@[simp] theorem encodedTargetSize_encode (H : Graph) :
    encodedTargetSize H.encode = H.size := rfl

theorem computable_encodedTargetSize : Computable encodedTargetSize :=
  Primrec.nat_add.to_comp.comp
    ((Primrec.list_getD 0).to_comp.comp Computable.id (Computable.const 0))
    ((Primrec.list_getD 0).to_comp.comp Computable.id (Computable.const 1))

/-- A target-only coefficient for all answers below the outer threshold. -/
def smallDecompositionOutputCoeff (d : ℕ) (θ : List ℕ → ℕ) (target : List ℕ) : ℕ :=
  (encodedTargetSize target + θ target + 2) ^ (d + 1)

theorem computable_smallDecompositionOutputCoeff (d : ℕ) {θ : List ℕ → ℕ}
    (hθ : Computable θ) : Computable (smallDecompositionOutputCoeff d θ) :=
  (computable_pow_const (d + 1)).comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp computable_encodedTargetSize hθ) (Computable.const 2))

/-- An answer stored in the fallback workspace meets the linear output
bound of Theorem 2.1 on inputs below the outer threshold. -/
theorem smallDecomposition_output_le {d : ℕ} {θ : List ℕ → ℕ} {H G : Graph} {out : List ℕ}
    (hG : G.size < θ H.encode) (hout : out.length ≤ smallDecompositionSpace d H G) :
    out.length ≤ smallDecompositionOutputCoeff d θ H.encode * (G.size + 1) := by
  have hbase : H.size + G.size + 2 ≤ H.size + θ H.encode + 2 :=
    Nat.add_le_add_right (Nat.add_le_add_left hG.le _) _
  calc
    out.length ≤ smallDecompositionSpace d H G := hout
    _ ≤ smallDecompositionOutputCoeff d θ H.encode := by
      unfold smallDecompositionSpace smallDecompositionOutputCoeff
      rw [encodedTargetSize_encode]
      exact Nat.pow_le_pow_left hbase _
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- Cap the fallback time below the outer threshold, including a linear
pass over the fallback workspace if the answer needs to be copied. -/
def smallDecompositionTimeCap (d copyCost : ℕ) (T : List ℕ → ℕ → ℕ)
    (θ : List ℕ → ℕ) (target : List ℕ) : ℕ :=
  maxPrefix (fun t n => T t n + copyCost * (encodedTargetSize t + n + 2) ^ (d + 1))
    target (θ target)

theorem computable_smallDecompositionTimeCap (d copyCost : ℕ)
    {T : List ℕ → ℕ → ℕ} {θ : List ℕ → ℕ} (hT : Computable₂ T) (hθ : Computable θ) :
    Computable (smallDecompositionTimeCap d copyCost T θ) := by
  have hsize : Computable₂ (fun (t : List ℕ) (n : ℕ) => encodedTargetSize t + n + 2) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (computable_encodedTargetSize.comp Computable.fst)
        Computable.snd) (Computable.const 2)
  have hcost : Computable₂ (fun t n =>
      T t n + copyCost * (encodedTargetSize t + n + 2) ^ (d + 1)) :=
    Primrec.nat_add.to_comp.comp hT (Primrec.nat_mul.to_comp.comp (Computable.const copyCost)
      ((computable_pow_const (d + 1)).comp hsize))
  exact (computable₂_maxPrefix hcost).comp Computable.id hθ

/-- All fallback calls below the threshold are covered by the time cap. -/
theorem smallDecomposition_time_le {d copyCost : ℕ} {T : List ℕ → ℕ → ℕ}
    {θ : List ℕ → ℕ} {H G : Graph} (hG : G.size < θ H.encode) :
    T H.encode G.size + copyCost * smallDecompositionSpace d H G ≤
      smallDecompositionTimeCap d copyCost T θ H.encode := by
  exact le_maxPrefix (f := fun t n =>
    T t n + copyCost * (encodedTargetSize t + n + 2) ^ (d + 1)) hG

end MinorDecomp

module

public import MinorDecomp.Lean.SmallLeanRfMem
import MinorDecomp.Wram.FastArithHook

/-!
# The parent of a node of the refinement, as a program (Lemma 15.13)

In the refinement of Korhonen's Lemma 15.13, the nodes whose bags lie in
`S` are contracted into their parents. `RfData.par` gives the parent of a kept node: its kept
strict ancestor of the greatest depth. This file computes it.

* `rfDepth` computes `RfData.depth`, and `rfAnc` tests `RfData.Anc`, both from `slDM`.
* `rfParOf` runs the scan of `RfData.par` over the marks of the kept nodes.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- `rfDepth` computes the depth of the node `i` of the pre-refinement. -/
wram_def rfDepth (dm, K, t1, t2, i) {
  if i < K {
    d := mem[dm + i * K + t2]
    return d + 1
  }
  if i < K + K {
    j := i - K
    d := mem[dm + j * K + t1]
    return d + 1
  }
  return 0
}

/-- The spec of `rfDepth` on `(x, i)`. -/
def rfDepthSpec (w : ℕ) : Spec (RfData × ℕ) where
  pre := fun (x, i) args => ⨆ (dm : ℕ),
    ⌜args = [dm, x.D.k, x.t₁, x.t₂, i] ∧ RfWords w x.G.n x.D.k⌝ * Assn.list dm x.D.slDM
  post := fun (x, i) args r => ⨆ (dm : ℕ),
    ⌜args = [dm, x.D.k, x.t₁, x.t₂, i] ∧ r = x.depth i⌝ * Assn.list dm x.D.slDM

theorem rfDepth_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some rfDepth) :
    Meets w p f ((rfDepthSpec w).withCost fun _ _ => 40) := by
  sep_enter ⟨x, i⟩ with hwd
  have hK : 0 < x.D.k := x.k_pos
  have hT : x.D.tree.IsTree := x.hD.2.2.1
  have hfit := hwd.2
  have h1 := x.t₁.2
  have h2 := x.t₂.2
  sep_step
  · have hl : i * x.D.k + x.t₂ < x.D.slDM.length := by rw [TreeDecomp.length_slDM]; wr_nlinarith
    have e := x.D.getElem_slDM hcond h2 hl
    have b := x.D.tdist_lt hT i x.t₂ hK
    sep_step
    sep_step
    sep_run
    unfold RfData.depth
    simp only [hcond, ↓reduceIte]
    wr_omega
  · sep_step
    sep_step
    · have hl : (i - x.D.k) * x.D.k + x.t₁ < x.D.slDM.length := by
        rw [TreeDecomp.length_slDM]
        have : i - x.D.k < x.D.k := by wr_omega
        wr_nlinarith
      have e := x.D.getElem_slDM (show i - x.D.k < x.D.k by wr_omega) h1 hl
      have b := x.D.tdist_lt hT (i - x.D.k) x.t₁ hK
      sep_step
      sep_step
      sep_step
      sep_step
      sep_run
      unfold RfData.depth
      simp only [show ¬ i < x.D.k by wr_omega, show i < x.D.k + x.D.k by wr_omega, ↓reduceIte]
      subst hj
      rw [hd, e]
    · sep_run
      unfold RfData.depth
      simp only [show ¬ i < x.D.k by wr_omega, show ¬ i < x.D.k + x.D.k by wr_omega, ↓reduceIte]

/-- `rfOnPath` tests `dist(a, ρ) = dist(a, b) + dist(b, ρ)`, that is, `b` lies on the path from
`a` to `ρ`. -/
wram_def rfOnPath (dm, K, a, b, rho) {
  if mem[dm + a * K + rho] == mem[dm + a * K + b] + mem[dm + b * K + rho] {
    return 1
  }
  return 0
}

/-- The spec of `rfOnPath` on `(D, a, b, ρ)`. -/
def rfOnPathSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ × ℕ) where
  pre := fun (D, a, b, ρ) args => ⨆ (dm : ℕ),
    ⌜args = [dm, D.k, a, b, ρ] ∧ a < D.k ∧ b < D.k ∧ ρ < D.k ∧ D.tree.IsTree ∧
      D.k + D.k < 2 ^ w⌝ * Assn.list dm D.slDM
  post := fun (D, a, b, ρ) args r => ⨆ (dm : ℕ),
    ⌜args = [dm, D.k, a, b, ρ] ∧
      r = if D.tdist a ρ = D.tdist a b + D.tdist b ρ then 1 else 0⌝ * Assn.list dm D.slDM

theorem rfOnPath_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some rfOnPath) :
    Meets w p f ((rfOnPathSpec w).withCost fun _ _ => 40) := by
  sep_enter ⟨D, a, b, ρ⟩ with ha hb hρ hT hKK
  have b2 := D.tdist_lt hT a b (by wr_omega)
  have b3 := D.tdist_lt hT b ρ (by wr_omega)
  have hl1 : a * D.k + ρ < D.slDM.length := by rw [TreeDecomp.length_slDM]; wr_nlinarith
  have hl2 : a * D.k + b < D.slDM.length := by rw [TreeDecomp.length_slDM]; wr_nlinarith
  have hl3 : b * D.k + ρ < D.slDM.length := by rw [TreeDecomp.length_slDM]; wr_nlinarith
  have e1 := D.getElem_slDM ha hρ hl1
  have e2 := D.getElem_slDM ha hb hl2
  have e3 := D.getElem_slDM hb hρ hl3
  sep_step
  · rw [e1, e2, e3] at hcond
    sep_run
  · rw [e1, e2, e3] at hcond
    sep_run

/-- `rfAnc` tests whether `j` is a strict ancestor of `i` in the pre-refinement. -/
wram_def rfAnc (op : ℕ) (dm, K, t1, t2, j, i) {
  if i < K + K {
    if j == K + K {
      return 1
    }
    if j == i {
      return 0
    }
    if i < K {
      if j < K {
        r := op(dm, K, i, j, t2)
        return r
      }
      return 0
    }
    if j < K {
      return 0
    }
    if j < K + K {
      a := i - K
      b := j - K
      r := op(dm, K, a, b, t1)
      return r
    }
  }
  return 0
}

open Classical in
/-- The spec of `rfAnc` on `(x, j, i)`. -/
def rfAncSpec (w : ℕ) : Spec (RfData × ℕ × ℕ) where
  pre := fun (x, j, i) args => ⨆ (dm : ℕ),
    ⌜args = [dm, x.D.k, x.t₁, x.t₂, j, i] ∧ RfWords w x.G.n x.D.k⌝ * Assn.list dm x.D.slDM
  post := fun (x, j, i) args r => ⨆ (dm : ℕ),
    ⌜args = [dm, x.D.k, x.t₁, x.t₂, j, i] ∧ r = if x.Anc j i then 1 else 0⌝ *
      Assn.list dm x.D.slDM

theorem rfAnc_meets {w : ℕ} {p : Program} {f op : ℕ} (hp : p.procs[f]? = some (rfAnc op))
    (hop : Meets w p op ((rfOnPathSpec w).withCost fun _ _ => 40)) :
    Meets w p f ((rfAncSpec w).withCost fun _ _ => 120) := by
  classical
  sep_enter ⟨x, j, i⟩ with hwd
  have hfit := hwd.2
  have h1 := x.t₁.2
  have h2 := x.t₂.2
  have hT : x.D.tree.IsTree := x.hD.2.2.1
  have hKK : x.D.k + x.D.k < 2 ^ w := by wr_omega
  sep_step
  · sep_step
    sep_step
    · sep_run
      unfold RfData.Anc
      first | wr_omega | simp [hcond_1, hcond]
    · sep_step
      sep_step
      sep_step
      · sep_run
        refine zero_eq_ite_of_not ?_
        unfold RfData.Anc; wr_omega
      · sep_step
        sep_step
        sep_step
        · sep_step
          sep_step
          · sep_step
            sep_step from ((x.D, i, j, (x.t₂ : ℕ)) : TreeDecomp × ℕ × ℕ × ℕ)
            sep_run
            have e : x.Anc j i ↔ x.D.tdist i x.t₂ = x.D.tdist i j + x.D.tdist j x.t₂ := by
              unfold RfData.Anc; wr_omega
            rw [hr]
            exact if_congr e.symm rfl rfl
          · sep_step
            sep_run
            refine zero_eq_ite_of_not ?_
            unfold RfData.Anc; wr_omega
        · sep_step
          sep_step
          sep_step
          · sep_run
            refine zero_eq_ite_of_not ?_
            unfold RfData.Anc; wr_omega
          · sep_step
            sep_step
            · sep_step
              sep_step
              sep_step
              sep_step
              sep_step
              sep_step from ((x.D, i - x.D.k, j - x.D.k, (x.t₁ : ℕ)) : TreeDecomp × ℕ × ℕ × ℕ)
              sep_run
              have e : x.Anc j i ↔ x.D.tdist (i - x.D.k) x.t₁ =
                  x.D.tdist (i - x.D.k) (j - x.D.k) + x.D.tdist (j - x.D.k) x.t₁ := by
                unfold RfData.Anc; wr_omega
              rw [hr]
              exact if_congr e.symm rfl rfl
            · sep_step
              sep_run
              refine zero_eq_ite_of_not ?_
              unfold RfData.Anc; wr_omega
  · sep_step
    sep_run
    refine zero_eq_ite_of_not ?_
    unfold RfData.Anc; wr_omega

namespace RfData

variable (x : RfData)

/-- The marks of the kept nodes of the pre-refinement. -/
noncomputable def keptL : List ℕ :=
  (List.range (x.D.k + x.D.k + 1)).map fun i => if x.Kept i then 1 else 0

@[simp] lemma length_keptL : x.keptL.length = x.D.k + x.D.k + 1 := by simp [keptL]

lemma getElem_keptL {j : ℕ} (hj : j < x.keptL.length) :
    x.keptL[j] = if x.Kept j then 1 else 0 := by
  simp [keptL]

open Classical in
/-- The scan of `par i` after the nodes before `j`. -/
noncomputable def parUpTo (i j : ℕ) : ℕ :=
  (List.range j).foldl (argmaxStep (fun j => x.Anc j i ∧ x.Kept j) x.depth) (x.D.k + x.D.k)

open Classical in
lemma parUpTo_succ (i j : ℕ) : x.parUpTo i (j + 1) =
    argmaxStep (fun j => x.Anc j i ∧ x.Kept j) x.depth (x.parUpTo i j) j := by
  simp only [parUpTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma parUpTo_lt (i j : ℕ) : x.parUpTo i j < x.D.k + x.D.k + 1 := by
  classical
  rcases (foldl_argmax x.depth (List.range j) (x.D.k + x.D.k)
    (P := fun j => x.Anc j i ∧ x.Kept j)).1 with h | h
  · unfold parUpTo; rw [h]; wr_omega
  · exact x.anc_lt h.1

end RfData

/-- `rfParOf` computes the parent `par(i)`: the scan over all nodes `j` of the pre-refinement,
which keeps the kept strict ancestor of `i` of the greatest depth. The marks of the kept nodes are
at `kp`. -/
wram_def rfParOf (an dp : ℕ) (dm, K, t1, t2, kp, i) {
  b := K + K
  for j in 0 .. K + K + 1 {
    a := an(dm, K, t1, t2, j, i)
    if a == 1 {
      if mem[kp + j] == 1 {
        db := dp(dm, K, t1, t2, b)
        dj := dp(dm, K, t1, t2, j)
        if db < dj {
          b := j
        }
      }
    }
    a := 0
    db := 0
    dj := 0
  }
  return b
}

/-- The spec of `rfParOf` on `(x, i)`. -/
def rfParOfSpec (w : ℕ) : Spec (RfData × ℕ) where
  pre := fun (x, i) args => ⨆ (dm : ℕ) (kp : ℕ),
    ⌜args = [dm, x.D.k, x.t₁, x.t₂, kp, i] ∧ RfWords w x.G.n x.D.k⌝ *
      Assn.list dm x.D.slDM * Assn.list kp x.keptL
  post := fun (x, i) args r => ⨆ (dm : ℕ) (kp : ℕ),
    ⌜args = [dm, x.D.k, x.t₁, x.t₂, kp, i] ∧ r = x.par i⌝ *
      Assn.list dm x.D.slDM * Assn.list kp x.keptL

theorem rfParOf_meets {w : ℕ} {p : Program} {f an dp : ℕ} (hp : p.procs[f]? = some (rfParOf an dp))
    (han : Meets w p an ((rfAncSpec w).withCost fun _ _ => 120))
    (hdp : Meets w p dp ((rfDepthSpec w).withCost fun _ _ => 40)) :
    Meets w p f ((rfParOfSpec w).withCost fun x _ => 320 * (x.1.D.k + x.1.D.k + 1) + 40) := by
  classical
  sep_enter ⟨x, i⟩ with hwd
  have hfit := hwd.2
  sep_step
  -- initial best node matches `parUpTo i 0`
  have hb0 : b = x.parUpTo i 0 := by simpa [RfData.parUpTo] using hb
  sep_for fun j => ⟨[dm, x.D.k, x.t₁, x.t₂, kp, i, x.parUpTo i j, j, 0, 0, 0],
    j ≤ x.D.k + x.D.k + 1, 300 * (x.D.k + x.D.k + 1 - j) + 10,
    [Assn.list dm x.D.slDM, Assn.list kp x.keptL]⟩
  · have h1 : 300 * (x.D.k + x.D.k + 1 - j) = 300 * (x.D.k + x.D.k + 1 - (j + 1)) + 300 := by
      wr_omega
    have hb := x.parUpTo_lt i j
    have hb' := x.parUpTo_lt i (j + 1)
    have hl : j < x.keptL.length := by rw [RfData.length_keptL]; exact hhi
    have ek := x.getElem_keptL hl
    have es := x.parUpTo_succ i j
    sep_step from ((x, j, i) : RfData × ℕ × ℕ)
    sep_step
    · rw [ha, ite_one_eq_one] at hcond
      sep_step
      · rw [ek, ite_one_eq_one] at hcond_1
        sep_step
        sep_step from ((x, x.parUpTo i j) : RfData × ℕ)
        sep_step
        sep_step from ((x, j) : RfData × ℕ)
        sep_step
        · subst_vars
          have e : x.parUpTo i (j + 1) = j := by
            rw [es]; unfold RfData.argmaxStep; exact ite_eq_left_iff.mpr fun h => absurd ⟨⟨hcond, hcond_1⟩, hcond_2⟩ h
          sep_step
          sep_run
        · subst_vars
          have e : x.parUpTo i (j + 1) = x.parUpTo i j := by
            rw [es]; unfold RfData.argmaxStep; exact ite_eq_right_iff.mpr fun h => absurd h.2 (not_lt.mpr hcond_2)
          rw [← e]
          sep_run
      · rw [ek, Ne, ite_one_eq_one] at hcond_1
        have e : x.parUpTo i (j + 1) = x.parUpTo i j := by
          rw [es]; unfold RfData.argmaxStep; exact ite_eq_right_iff.mpr fun h => absurd h.1.2 hcond_1
        rw [← e]
        sep_step
        sep_run
    · rw [ha, Ne, ite_one_eq_one] at hcond
      have e : x.parUpTo i (j + 1) = x.parUpTo i j := by
        rw [es]; unfold RfData.argmaxStep; exact ite_eq_right_iff.mpr fun h => absurd h.1.1 hcond
      rw [← e]
      sep_step
      sep_run
  · sep_run

end MinorDecomp

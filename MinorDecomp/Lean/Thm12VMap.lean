module

public import MinorDecomp.Lean.BodlLiftBag
import MinorDecomp.Wram.FastArithHook

/-!
# The vertex map of a torso (for Theorem 1.2)

The primal graph of a torso that the program builds has the vertices `0, …, n - 1`; vertex `i`
stands for the arena vertex `vOut[i]`, which stands for the vertex `vGlob[vOut[i]]` of `G`. The
program `thVMap` writes the list `vMap[i] = vGlob[vOut[i]]` for `i < n`, in `O(n)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Write `vGlob[vOut[i]]` at `vP + i` for `i < n`. -/
wram_def thVMap (vOutP, vGlobP, n, vP) {
  for i in 0 .. n {
    v := mem[vOutP + i]
    g := mem[vGlobP + v]
    mem[vP + i] := g
    v := 0
    g := 0
  }
  return 0
}

/-- The list `vGlob[vOut[i]]` for `i < n`. -/
def thVMapList (vOut vGlob : List ℕ) (n : ℕ) : List ℕ :=
  (List.range n).map fun i => vGlob.getD (vOut.getD i 0) 0

lemma length_thVMapList (vOut vGlob : List ℕ) (n : ℕ) : (thVMapList vOut vGlob n).length = n := by
  simp [thVMapList]

lemma getD_thVMapList (vOut vGlob : List ℕ) {n i : ℕ} (hi : i < n) :
    (thVMapList vOut vGlob n).getD i 0 = vGlob.getD (vOut.getD i 0) 0 := by
  simp [thVMapList, List.getD_eq_getElem?_getD, hi]

/-- The spec of `thVMap`. The input is `(vOut, vGlob, n)`. -/
def thVMapSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (vOut, vGlob, n) args => ⨆ (vOutP : ℕ) (vGlobP : ℕ) (vP : ℕ),
    ⌜args = [vOutP, vGlobP, n, vP] ∧ n ≤ vOut.length ∧
      (∀ i < n, vOut.getD i 0 < vGlob.length) ∧ vOutP + vOut.length < 2 ^ w ∧
      vGlobP + vGlob.length < 2 ^ w ∧ vP + n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list vOutP vOut * Assn.list vGlobP vGlob * Assn.list vP (List.replicate n 0)
  post := fun (vOut, vGlob, n) args r => ⨆ (vOutP : ℕ) (vGlobP : ℕ) (vP : ℕ),
    ⌜args = [vOutP, vGlobP, n, vP] ∧ r = 0⌝ *
    Assn.list vOutP vOut * Assn.list vGlobP vGlob * Assn.list vP (thVMapList vOut vGlob n)

private lemma thVMapList_succ (vOut vGlob : List ℕ) (i : ℕ) :
    thVMapList vOut vGlob (i + 1) = thVMapList vOut vGlob i ++ [vGlob.getD (vOut.getD i 0) 0] := by
  simp [thVMapList, List.range_succ]

set_option maxHeartbeats 1000000 in
theorem thVMap_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some thVMap) :
    Meets w p f ((thVMapSpec w).withCost fun x _ => 40 * x.2.2 + 30) := by
  sep_enter ⟨vOut, vGlob, n⟩ with hn hlt hvO hvG hvP hw1
  sep_apply (show Assn.list vP (List.replicate n 0) =
    Assn.list vP (thVMapList vOut vGlob 0 ++ List.replicate (n - 0) 0) by simp [thVMapList])
  sep_for fun i => ⟨[vOutP, vGlobP, n, vP, i, 0, 0],
    i ≤ n,
    30 * (n - i) + 10,
    [Assn.list vOutP vOut, Assn.list vGlobP vGlob,
      Assn.list vP (thVMapList vOut vGlob i ++ List.replicate (n - i) 0)]⟩
  · have hi : i < n := by wr_omega
    have hv := hlt i hi
    have h1 : vOut[i]'(by wr_omega) = vOut.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step; rw [h1] at *
    have h2 : vGlob[vOut.getD i 0]'hv = vGlob.getD (vOut.getD i 0) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    sep_step; rw [h2] at *
    have hlen : (thVMapList vOut vGlob i ++ List.replicate (n - i) 0).length = n := by
      simp only [List.length_append, length_thVMapList, List.length_replicate]; wr_omega
    sep_step
    rw [hg, lf_set_append_zeros' _ _ _ _ (length_thVMapList vOut vGlob i) (by wr_omega),
      ← thVMapList_succ, show n - i - 1 = n - (i + 1) by wr_omega]
    sep_step
    sep_step
  · rw [Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_step

end MinorDecomp

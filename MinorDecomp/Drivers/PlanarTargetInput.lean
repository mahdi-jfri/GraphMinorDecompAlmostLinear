module

public import MinorDecomp.Drivers.PlanarTarget
public import MinorDecomp.Drivers.PlanarIncidenceBuild
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Planarity of the encoded target

Read the target header, build its incidence arrays, and return the flag
used to choose the branch of Decompose.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Planarity

/-- Read and test the target graph at the beginning of the input. -/
wram_def testPlanarTargetInput (buildP testP : ℕ) (a, h) {
  n := mem[a]
  m := mem[a + 1]
  work := buildP(a + 2, n, m, h)
  o := h + 4 * m + 4 * m
  nb := o + n + 1
  ed := o + (n + 1 + 2 * m) + n + 1
  flag := testP(o, nb, ed, n, m, work)
  return flag
}

/-- The word requirement covers the incidence arrays and the planarity workspace. -/
def testPlanarTargetInputSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (H, r) args => ⨆ (a : ℕ) (h : ℕ),
    let build := planarIncidenceSpace H.n H.m
    let test := planaritySpace H.n H.m
    ⌜args = [a, h] ∧ H.IsSimple ∧ 4 < 2 ^ w ∧ a + H.encode.length < 2 ^ w ∧
      h + build + test < 2 ^ w⌝ *
    Assn.list a H.encode * Assn.tank h (build + (test + r))
  post := fun (H, r) args v => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, h] ∧ (v = 0 ∨ v = 1) ∧ (v = 1 ↔ H.EmbedsIn 2 True)⌝ *
    Assn.list a H.encode *
    Assn.tank (h + planarIncidenceSpace H.n H.m + planaritySpace H.n H.m) r

private theorem graph_input_cells (H : Graph) (a : ℕ) :
    Assn.list a H.encode = (a ↦ H.n) * (a + 1 ↦ H.m) * Assn.list (a + 2) (edgeCells H.edges) := by
  simp only [Graph.encode, encPairs, edgeCells, Assn.list_cons, Graph.m, mul_assoc]

/-- The encoded target test takes linear time in the represented target size. -/
theorem testPlanarTargetInput_meets {w : ℕ} {p : Program} {f buildP testP : ℕ}
    (hp : p.procs[f]? = some (testPlanarTargetInput buildP testP))
    (hb : Meets w p buildP ((buildPlanarIncidenceSpec w).withCost fun x _ =>
      600 * (x.1.n + x.1.m + 1)))
    (ht : Meets w p testP ((planarTargetSpec w).withCost fun H _ => planarityCost H.n H.m + 20)) :
    Meets w p f ((testPlanarTargetInputSpec w).withCost fun x _ =>
      8300 * (x.1.n + x.1.m + 1)) := by
  sep_enter ⟨H, r⟩ with hH hw ha hspace
  let build := planarIncidenceSpace H.n H.m
  let test := planaritySpace H.n H.m
  have hspace' : h + build + test < 2 ^ w := hspace
  have hbuild : build = 8 * H.m + (H.n + 1 + 2 * H.m) + (H.n + 1 + 2 * H.m) := rfl
  have htest : test = 64 * (H.n + H.m + 2) := rfl
  have ha1 : a + 1 < 2 ^ w := by
    have hl : 2 ≤ H.encode.length := by simp [Graph.encode, encPairs]
    wr_omega
  have ha2 : a + 2 < 2 ^ w := by
    have hl : 2 ≤ H.encode.length := by simp [Graph.encode, encPairs]
    wr_omega
  sep_apply graph_input_cells H a
  sep_step
  sep_step
  sep_step from (H, test + r)
  rw [hwork]
  sep_apply Assn.tank_take (h + build) test r
  sep_apply (show Assn.list (h + build) (List.replicate test 0) = Assn.free (h + build) test from rfl)
  sep_step
  rw [ho]
  sep_step
  rw [hnb]
  sep_step
  rw [hed]
  sep_step from H with hflag hiff
  sep_apply (graph_input_cells H a).symm
  unfold incArrays
  sep_run
  simp only [planarityCost]
  wr_omega

end MinorDecomp

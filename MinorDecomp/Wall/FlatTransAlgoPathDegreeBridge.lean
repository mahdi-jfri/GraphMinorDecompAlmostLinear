module

public import MinorDecomp.Wall.FlatTransAlgoPathShift
public import MinorDecomp.Wall.FlatTransAlgoDegreeUpdate
public import MinorDecomp.Wall.FlatTransAlgoGrowForest
import MinorDecomp.Wram.FastArithHook

/-!
# Agreement of recorded path degrees with the forest graph

For GSW Lemma 7.1, path recording and the mathematical graph
extension add exactly the same edges in the same order. The single-edge
degree agreement and the path-shift identities prove that the stored
degrees continue to describe the whole extended forest. No traversal of
that forest is needed by the program.
-/

namespace MinorDecomp.Wall

public section

/-- Recording a simple path that otherwise avoids the forest preserves the
agreement between its stored degrees and its mathematical graph degrees. -/
theorem flatPathDegree_agrees {G : SimpleGraph ℕ} {a b : ℕ}
    (p : G.Walk a b) (F : FinSubgraph G) (ha : a ∈ F.verts)
    {n : ℕ} (parents kids : List ℕ)
    (hparents : parents.length = n) (hkids : kids.length = n)
    (hdegrees : ∀ v < n, flatForestDegree n parents kids v = F.deg v)
    (hp : p.IsPath) (hmeet : ∀ v ∈ p.support, v ∈ F.verts → v = a)
    (hbound : ∀ v ∈ p.support, v < n) :
    ∀ v < n, flatForestDegree n
      (flatPathParents parents p.support p.length)
      (flatPathKids kids p.support p.length) v = (flatGrowForestPath p F ha).deg v := by
  induction p generalizing F parents kids with
  | nil => exact hdegrees
  | @cons a c b hadj rest ih =>
    obtain ⟨hcF, hmeet'⟩ := flatGrowForestPath_cons_fresh hadj rest F ha hp hmeet
    have haN : a < n := hbound a List.mem_cons_self
    have hcN : c < n := hbound c (List.mem_cons_of_mem _ rest.start_mem_support)
    have hhead : rest.support.getD 0 0 = c := by cases rest <;> rfl
    have hnext := flatForestDegree_attach_agrees F hparents hkids hdegrees haN hcN ha hcF hadj
    have hbound' : ∀ v ∈ rest.support, v < n := fun v hv =>
      hbound v (List.mem_cons_of_mem _ hv)
    have hstep := ih (flatAddForestLeaf F a c ha hadj)
      (flatAddForestLeaf_child_mem F a c ha hadj)
      (parents.set c a) (kids.set a (kids.getD a 0 + 1))
      (by simpa only [List.length_set] using hparents)
      (by simpa only [List.length_set] using hkids) hnext hp.of_cons hmeet' hbound'
    simpa only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.length_cons,
      flatPathParents_cons, flatPathKids_cons, hhead, flatGrowForestPath] using hstep

/-- At a degree-two attachment and at the new vertices of a simple extension,
initial child counts are at most two. This supplies the recording program's
precondition from agreement with the mathematical forest. -/
theorem flatPathDegree_initial_counts {G : SimpleGraph ℕ} {a b : ℕ}
    (p : G.Walk a b) (F : FinSubgraph G) {n : ℕ} (parents kids : List ℕ)
    (hdegrees : ∀ v < n, flatForestDegree n parents kids v = F.deg v)
    (hmeet : ∀ v ∈ p.support, v ∈ F.verts → v = a)
    (hattach : F.deg a ≤ 2) (hbound : ∀ v ∈ p.support, v < n) :
    ∀ v ∈ p.support, kids.getD v 0 ≤ 2 := by
  intro v hv
  have h := hdegrees v (hbound v hv)
  have hdeg : F.deg v ≤ 2 := by
    by_cases hvF : v ∈ F.verts
    · have heq := hmeet v hv hvF
      simpa only [heq] using hattach
    · rw [F.deg_eq_zero_of_not_mem hvF]
      exact Nat.zero_le _
  dsimp only [flatForestDegree] at h
  wr_omega

end

end MinorDecomp.Wall

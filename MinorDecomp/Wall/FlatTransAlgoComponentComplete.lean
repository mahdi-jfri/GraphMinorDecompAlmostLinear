module

public import MinorDecomp.Wram.ComponentsOff
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import MinorDecomp.Wram.FastArithHook

/-!
# Completeness of the component-boundary search

A disjoint terminal path considered by the stopping argument of
GSW Lemma 7.1 either is a direct edge or has internal vertices outside the
barrier. In the latter case all its internal vertices have one component
label. Both endpoints therefore occur in that component's boundary list.
This file proves that fact directly from the existing `compOff` output.
-/

namespace MinorDecomp.Wall

public section

/-- A path of at least two edges, with endpoints in the removed set and
internal vertices outside it, places both endpoints on one component boundary. -/
theorem flatCompOff_path_boundary {G : Graph} {X : Set ℕ} {count : ℕ}
    {labels : List ℕ} {neighbors : ℕ → List ℕ}
    (hout : Wram.IsCompOff G X count labels neighbors)
    {a b : ℕ} (p : G.adj.Walk a b) (hlen : 2 ≤ p.length)
    (hbound : ∀ v ∈ p.support, v < G.n) (ha : a ∈ X) (hb : b ∈ X)
    (hinner : ∀ i, 0 < i → i < p.length → p.getVert i ∉ X) :
    ∃ c < count, a ∈ neighbors c ∧ b ∈ neighbors c := by
  have hbounded (i : ℕ) : p.getVert i < G.n := hbound _ (p.getVert_mem_support i)
  have hfirstX : p.getVert 1 ∉ X := hinner 1 (by wr_omega) (by wr_omega)
  have hlabels : ∀ i, 1 ≤ i → i < p.length →
      labels.getD (p.getVert i) 0 = labels.getD (p.getVert 1) 0 := by
    intro i
    induction i with
    | zero => intro h; wr_omega
    | succ i ih =>
      intro hi0 hiLast
      by_cases hi : i = 0
      · subst i
        rfl
      · have hi0' : 0 < i := by wr_omega
        have hiLast' : i < p.length := by wr_omega
        have hiX := hinner i hi0' hiLast'
        have hjX := hinner (i + 1) (by wr_omega) hiLast
        have hadj : (G.adj.induce {v : ℕ | v < G.n ∧ v ∉ X}).Adj
            ⟨p.getVert i, hbounded i, hiX⟩ ⟨p.getVert (i + 1), hbounded (i + 1), hjX⟩ :=
          p.adj_getVert_succ hiLast'
        have heq := (hout.2.2.2.2.1 _ (hbounded i) hiX _ (hbounded (i + 1)) hjX).mpr hadj.reachable
        exact heq.symm.trans (ih (by wr_omega) hiLast')
  let c := labels.getD (p.getVert 1) 0
  have hc : c < count := hout.2.2.2.1 _ (hbounded 1) hfirstX
  have hboundary := (hout.2.2.2.2.2.2.2 c hc).2
  refine ⟨c, hc, ?_, ?_⟩
  · apply (hboundary a).mpr
    refine ⟨hbound a p.start_mem_support, ha, p.getVert 1, hbounded 1, hfirstX, rfl, ?_⟩
    have hadj := p.adj_getVert_succ (i := 0) (by wr_omega)
    simpa only [p.getVert_zero] using hadj.symm
  · apply (hboundary b).mpr
    have hi0 : 0 < p.length - 1 := by wr_omega
    have hiLast : p.length - 1 < p.length := by wr_omega
    refine ⟨hbound b p.end_mem_support, hb, p.getVert (p.length - 1),
      hbounded _, hinner _ hi0 hiLast, hlabels _ (by wr_omega) hiLast, ?_⟩
    have hadj := p.adj_getVert_succ hiLast
    have heq : p.length - 1 + 1 = p.length := by wr_omega
    simpa only [heq, p.getVert_length] using hadj

end

end MinorDecomp.Wall

module

public import MinorDecomp.Dyn.WramRefineDriverDfsInv
public import MinorDecomp.Dyn.WramRefineDriverZeta
public import MinorDecomp.Dyn.WramRefineDriverSpec
import MinorDecomp.Wram.FastArithHook

/-!
# The read-only data of the blockage search of `refRefine`

The blockage search of `refRefine` (`refLazyProfileDFS`) reads the arrays of the dynamic
structure and the marks of the closure `X`. Its specification asks that they satisfy
`RefDfsROValid`. This file proves that from the input facts of `refRefine` (`RefDynValid`) and
the output of the closure stage.

* `refClosureRun_verts_mem`: the vertices of each state of the closure automaton are vertices of
  the graph.
* `refDfsROOfDyn`: the read-only data, made of the arrays of the dynamic structure and the marks.
* `refDfsROValid_of_dyn`: the bridge.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD
open scoped Classical

section RefDfsBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each vertex of a state of the closure automaton is a vertex of the graph. By Lemma A.4 a state
at `v` is a pair `(d_T(Y), torso{Y ∪ adh(v)})`, and `Y ∪ adh(v)` lies in the bags of the subtree
of `v`. -/
lemma refClosureRun_verts_mem {c ℓ : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary) (v : V) :
    ∀ p ∈ refClosureRun c ℓ AT hAT hbin v, ∀ x ∈ p.2.verts, x ∈ VG := by
  rintro ⟨p, H⟩ hp x hx
  have hA4 := lemma_A_4 c ℓ (BoundariedTD.ofAnnotatedTD AT) (ofAnnotatedTD_isBoundariedTD hAT)
    hbin v
  simp only [refClosureRun] at hp
  rw [hA4] at hp
  obtain ⟨Y, hY, -, rfl⟩ := mem_reps_iff.mp hp
  have hsub : ((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT)
      v).verts ⊆ VG := by
    intro u hu
    rw [ofAnnotatedTD_inducedBG_verts hAT] at hu
    obtain ⟨w, _, huw⟩ := (AT.mem_bags_iff).mp hu
    exact hAT.1.1 w huw
  simp only [torsoFinGraph, Finset.mem_union] at hx
  rcases hx with hx | hx
  · exact hsub (Finset.mem_sdiff.mp (hY.1 hx)).1
  · exact hsub (((BoundariedTD.ofAnnotatedTD AT).inducedBG (ofAnnotatedTD_isBoundariedTD hAT)
      v).bnd_sub hx)

/-- The read-only data of the blockage search: the parameters of the closure automaton at
`k`, the tree arrays, bags, edge matrices and closure states of the dynamic structure, and the
marks `inX` of the closure. -/
def refDfsROOfDyn (k n : ℕ) (h : DynHdr) (a : DynTDArrays) (inX : List ℕ) : RefDfsROData :=
  ⟨leanSmallClosureC k, dynEllAut k, h.cap, n, a.par, a.left, a.right, a.bagLen, a.bag, a.edges,
    a.clState, inX⟩

/-- **The read-only data of the blockage search is valid.** The arrays come from the exact
representation of `D` (`RefDynValid.clRep`), the marks from the closure stage, and the target
property of each state from Claim A.8 with Lemma A.4. The lists `qsOf` of the states are the
ones that the closure rows encode. -/
theorem refDfsROValid_of_dyn {ws M k numColors m : ℕ} {φ : MSO2Formula numColors} {h : DynHdr}
    {a : DynTDArrays} {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)}
    {nid : Fin m → ℕ} {W : Finset (Fin m)} (hv : RefDynValid M k φ h a s D nid W)
    (hpref : D.tree.IsPrefix W) (hne : W.Nonempty) {lam : Fin m → ℕ × FinGraph}
    (hlam : IsLambdaOn (leanSmallClosureC k) D hv.isAnn (D.tree.appendices W) lam)
    {inX xToV vToX : List ℕ} (hX : MarkSetRep s.n inX xToV vToX (lambdaVerts D W lam))
    (hws : h.cap * dynScl k + h.cap * (dynBagCap k * dynBagCap k) + s.n +
      clMaxVerts (leanSmallClosureC k) (dynEllAut k) *
        clMaxVerts (leanSmallClosureC k) (dynEllAut k) + 2 * dynBagCap k + 128 < 2 ^ ws) :
    ∃ qsOf : Fin m → List (ℕ × FinGraph),
      RefDfsROValid ws s.adj (Finset.range s.n) (lambdaVerts D W lam) D hv.isAnn W
        (refClosureRun (leanSmallClosureC k) (dynEllAut k) D hv.isAnn hv.isBin) nid qsOf
        (refDfsROOfDyn k s.n h a inX) := by
  have hR := hv.clRep
  have hWS := hR.wellSized
  unfold FlatTD.WellSized at hWS
  obtain ⟨-, hpl, hll, hrl, hbll, hbag, hedg, -, -, -, -, hstl⟩ := hWS
  obtain ⟨hXlen, -, -, hXget, -, -, -⟩ := hX
  unfold RefDfsROValid
  refine ⟨fun v => (hR.state_eq v).choose, hpl, hll, hrl, hbll, hbag, hedg, hstl, hXlen, hXget,
    ?_, hR.nid_inj, hR.nid_lt, fun v => hv.width_all v,
    fun v u hu => Finset.mem_range.mp (hv.isAnn.1.1 v hu), hR.bagLen_eq, hR.bag_eq,
    hR.edgeMat_eq, fun v => ?_, fun v => ?_, fun v hvW => ?_, hws⟩
  · -- the marks are `0` or `1`
    intro b hb
    simp only [refDfsROOfDyn] at hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hget := hXget i (hXlen ▸ hi)
    rw [List.getD_eq_getElem _ _ hi] at hget
    rw [hget]
    split_ifs <;> simp
  · -- the parent
    have hp := hR.parent_eq v
    cases hpv : D.tree.parent v <;> simp only [hpv] at hp ⊢ <;> exact hp
  · -- the children
    obtain ⟨h00, h10, h01, h11, hlle, hrle⟩ := hR.children_eq v
    simp only [refDfsROOfDyn]
    simp only [DynTDArrays.toClFlatTD] at h00 h10 h01 h11 hlle hrle
    refine ⟨fun hl => ?_, fun hr => ?_, fun c hc => ?_, fun hl hr => ?_⟩
    · rcases Nat.lt_or_ge (a.right.getD (nid v) h.cap) h.cap with hr | hr
      · obtain ⟨y, z, -, hy, -, hch⟩ := h11 hl hr
        exact ⟨y, by rw [hch]; simp, hy.symm⟩
      · obtain ⟨y, hy, hch⟩ := h10 hl (le_antisymm hrle hr)
        exact ⟨y, by rw [hch]; simp, hy.symm⟩
    · rcases Nat.lt_or_ge (a.left.getD (nid v) h.cap) h.cap with hl | hl
      · obtain ⟨y, z, -, -, hz, hch⟩ := h11 hl hr
        exact ⟨z, by rw [hch]; simp, hz.symm⟩
      · obtain ⟨z, hz, hch⟩ := h01 (le_antisymm hlle hl) hr
        exact ⟨z, by rw [hch]; simp, hz.symm⟩
    · rcases Nat.lt_or_ge (a.left.getD (nid v) h.cap) h.cap with hl | hl <;>
        rcases Nat.lt_or_ge (a.right.getD (nid v) h.cap) h.cap with hr | hr
      · obtain ⟨y, z, -, hy, hz, hch⟩ := h11 hl hr
        rw [hch, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact Or.inl hy.symm
        · exact Or.inr hz.symm
      · obtain ⟨y, hy, hch⟩ := h10 hl (le_antisymm hrle hr)
        rw [hch, Finset.mem_singleton] at hc
        subst hc
        exact Or.inl hy.symm
      · obtain ⟨z, hz, hch⟩ := h01 (le_antisymm hlle hl) hr
        rw [hch, Finset.mem_singleton] at hc
        subst hc
        exact Or.inr hz.symm
      · rw [h00 (le_antisymm hlle hl) (le_antisymm hrle hr)] at hc
        simp at hc
    · obtain ⟨y, z, hyz, hy, hz, -⟩ := h11 hl hr
      rw [← hy, ← hz]
      exact fun he => hyz (hR.nid_inj he)
  · -- the closure states outside `W`
    obtain ⟨hrep, -, hlen0, henc⟩ := (hR.state_eq v).choose_spec
    refine ⟨hrep, fun q hq u hu => ?_, hlen0, henc, ?_⟩
    · exact Finset.mem_range.mp (refClosureRun_verts_mem hv.isAnn hv.isBin v q
        ((hrep.2.1 q).mp hq) u hu)
    · have hA8 := claim_A_8 hv.isAnn hv.isBin hpref hne hlam hvW
      have hA4 := lemma_A_4 (leanSmallClosureC k) (dynEllAut k) (BoundariedTD.ofAnnotatedTD D)
        (ofAnnotatedTD_isBoundariedTD hv.isAnn) hv.isBin v
      dsimp only
      simp only [refClosureRun]
      rw [hA4]
      exact ⟨hA8.1, hA8.2.2⟩

end RefDfsBridge

end MinorDecomp.Dyn

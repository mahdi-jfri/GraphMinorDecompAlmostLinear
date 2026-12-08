module

public import MinorDecomp.Lean.TangleUnbrAlgoStarInstall
import MinorDecomp.Wram.FastArithHook

/-!
# Invariant for the arena loop of Lemma 11.4's initial star

After the first `i` source edges have been processed, the center's arena has
exactly the edges numbered below `i`, with their singleton boundaries as
incidences. Each corresponding tree edge stores that boundary in original
vertex labels. The adhesion cursor and incidence count are the sum of these
boundary sizes. The invariant follows from the actual insertion postconditions.
-/

@[expose] public section

namespace MinorDecomp

/-- Incidences inserted for the first `i` edges of the initial star. -/
def connChipStarAdhSum (G : HGraph ℕ ℕ) (i : ℕ) : ℕ :=
  ∑ e ∈ Finset.range i, G.lam {e}

/-- One additional source edge adds its singleton boundary size. -/
theorem connChipStarAdhSum_succ (G : HGraph ℕ ℕ) (i : ℕ) :
    connChipStarAdhSum G (i+1) = connChipStarAdhSum G i + G.lam {i} := by
  exact Finset.sum_range_succ _ _

/-- Proof invariant of the initial star's arena loop. Vertex labels in the
source are local arena labels, translated by `S.vGlob` in the stored adhesions. -/
structure ConnChipStarArenaInv (G : HGraph ℕ ℕ) (S : SBDState) (i startInc : ℕ) : Prop where
  structural : S.StructValid
  edgeNext : S.hg.edgeNext = i
  numEdges : S.hg.numEdges = i
  edges : S.hg.toHGraph.edges = Finset.range i
  incNext : S.hg.incNext = startInc + connChipStarAdhSum G i
  totalInc : S.hg.totalInc = connChipStarAdhSum G i
  inc : ∀ e < i, S.hg.toHGraph.inc e = G.bd {e}
  cursor : S.adhNext = 1 + connChipStarAdhSum G i
  adhesion : ∀ e < i, ∃ slots,
    ValidSLL (S.teAdhHead.getD (e+1) 0) S.aNext S.adhNext slots ∧
    slots.length = G.lam {e} ∧
    (slots.map (fun a => S.aVert.getD a 0)).toFinset =
      (G.bd {e}).image (fun v => S.vGlob.getD v 0)
  adhesionLen : ∀ e < i, S.teAdhLen.getD (e+1) 0 = G.lam {e}

/-- The empty arena and adhesion pool satisfy the loop invariant before
any source edge is processed. -/
theorem connChipStarArenaInv_initial {G : HGraph ℕ ℕ} {S : SBDState}
    (hS : S.StructValid) (hE : S.hg.edgeNext = 0) (hnum : S.hg.numEdges = 0)
    (hedges : S.hg.toHGraph.edges = ∅) (htotal : S.hg.totalInc = 0)
    (hadh : S.adhNext = 1) :
    ConnChipStarArenaInv G S 0 S.hg.incNext := by
  refine ⟨hS,hE,hnum,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using hedges
  · simp [connChipStarAdhSum]
  · simpa [connChipStarAdhSum] using htotal
  · intro e he; wr_omega
  · simpa [connChipStarAdhSum] using hadh
  · intro e he; wr_omega
  · intro e he; wr_omega

/-- The postconditions of one actual installation advance the loop
invariant. No property of the unprocessed source edges is assumed. -/
theorem connChipStarArenaInv_step {G : HGraph ℕ ℕ} {S : SBDState} {i startInc : ℕ}
    (hI : ConnChipStarArenaInv G S i startInc)
    {hg : HGState} {aV aN slots vs : List ℕ} {len : ℕ}
    (hstate : (connChipStarInstalled S hg aV aN slots len).StructValid)
    (hE : hg.edgeNext = S.hg.edgeNext + 1)
    (hedges : hg.toHGraph.edges = insert S.hg.edgeNext S.hg.toHGraph.edges)
    (hincN : hg.incNext = S.hg.incNext + len)
    (htotal : hg.totalInc = S.hg.totalInc + len)
    (hinc : hg.toHGraph.inc S.hg.edgeNext = (vs.take len).toFinset)
    (hother : ∀ e ≠ S.hg.edgeNext, hg.toHGraph.inc e = S.hg.toHGraph.inc e)
    (hbd : (vs.take len).toFinset = G.bd {i}) (hlen : len = G.lam {i})
    (hsll : ValidSLL (slots.headD 0) aN (S.adhNext+len) slots)
    (hslotsLen : slots.length = len)
    (hmap : slots.map (fun a => aV.getD a 0) =
      ((vs.take len).map (fun v => S.vGlob.getD v 0)).reverse)
    (hold : ∀ a < S.adhNext,
      aV.getD a 0 = S.aVert.getD a 0 ∧ aN.getD a 0 = S.aNext.getD a 0)
    (hroomH : i+1 < S.teAdhHead.length) (hroomL : i+1 < S.teAdhLen.length) :
    ConnChipStarArenaInv G (connChipStarInstalled S hg aV aN slots len) (i+1) startInc := by
  have hedges' : hg.toHGraph.edges = Finset.range (i+1) := by
    rw [hedges,hI.edgeNext,hI.edges,Finset.range_add_one]
  refine ⟨hstate,?_,?_,hedges',?_,?_,?_,?_,?_,?_⟩
  · change hg.edgeNext = i+1
    rw [hE,hI.edgeNext]
  · change hg.numEdges = i+1
    have hv : hg.Valid := hstate.hg_valid
    rw [hv.numEdges_eq,hedges',Finset.card_range]
  · change hg.incNext = _
    rw [hincN,hI.incNext,connChipStarAdhSum_succ,hlen]
    wr_omega
  · change hg.totalInc = _
    rw [htotal,hI.totalInc,connChipStarAdhSum_succ,hlen]
  · intro e he
    change hg.toHGraph.inc e = _
    by_cases hei : e = i
    · subst e
      simpa only [hI.edgeNext] using hinc.trans hbd
    · rw [hother e (by rw [hI.edgeNext]; exact hei)]
      exact hI.inc e (by wr_omega)
  · change S.adhNext + len = _
    rw [hI.cursor,connChipStarAdhSum_succ,hlen]
    wr_omega
  · intro e he
    by_cases hei : e = i
    · subst e
      refine ⟨slots,?_,hslotsLen.trans hlen,?_⟩
      · change ValidSLL ((S.teAdhHead.set (S.hg.edgeNext+1) (slots.headD 0)).getD (i+1) 0)
          aN (S.adhNext+len) slots
        rw [hI.edgeNext,List.getD_eq_getElem?_getD,List.getElem?_set_self hroomH,
          Option.getD_some]
        exact hsll
      · change (slots.map (fun a => aV.getD a 0)).toFinset = _
        rw [hmap,List.toFinset_reverse]
        change _ = (G.bd {i}).image (fun v => S.vGlob.getD v 0)
        rw [← hbd]
        ext v
        simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
    · obtain ⟨old,hs,hsl,hm⟩ := hI.adhesion e (by wr_omega)
      have hp := connChipStarInstalled_preserves_adhesion
        (hg := hg) (slots := slots) (len := len) (by rw [hI.edgeNext]; wr_omega) hs hold
      exact ⟨old,hp.1,hsl,hp.2 ▸ hm⟩
  · intro e he
    change (S.teAdhLen.set (S.hg.edgeNext+1) len).getD (e+1) 0 = _
    rw [hI.edgeNext]
    by_cases hei : e = i
    · subst e
      rw [List.getD_eq_getElem?_getD,List.getElem?_set_self hroomL,Option.getD_some]
      exact hlen
    · rw [List.getD_eq_getElem?_getD,List.getElem?_set_ne (by wr_omega),
        ← List.getD_eq_getElem?_getD]
      exact hI.adhesionLen e (by wr_omega)

end MinorDecomp

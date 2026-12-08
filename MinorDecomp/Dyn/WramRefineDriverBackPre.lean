module

public import MinorDecomp.Dyn.WramRefineDriverAfter
public import MinorDecomp.Dyn.WramRefineDriverRebuild

import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# The two rebuilds after the graft

After the graft (`refGraftStage`) the arrays hold the new decomposition `D'`, but the heights,
sizes, component sizes and states of the new nodes are not set yet. The rebuild stage
(`refRebuildStage`) recomputes them along the list `ord` of the new nodes. This file gives its
input and the facts before and after it.

* `refBackScrNeed`: the scratch that the rebuild stage needs, with room for the bounds on the
  word size of the two rebuilds.
* `refBackRebuildIn`: the input of the rebuild stage. The tree arrays and the heights are the
  ones of the graft. The sizes, component sizes and states are the old arrays: they are exact at
  the kept nodes, and the rebuild sets them at the new nodes.
* `refBack_rebuildPre`: the pre of the rebuild stage (`refClRebuildPre`, `refWitRebuildPre`).
  The kept nodes are exact by `refKept_clExact`, and after the closure rebuild by
  `refKept_witExact`.
* `refBack_coreValid`: after the rebuild stage the arrays hold `D'` as `DynTDCoreValid` asks
  (`refRebuildDone_exact`, `refAfter_coreValid`).
* `RefGraftOut.explored_le`: the drop of the potential bounds the explored part of the closure of
  the graft, which bounds the cost of `refRefine`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD MinorDecomp MinorDecomp.Mso

section RefBackPre

/-- The scratch of the rebuild stage after the graft: the three rows and the larger scratch of
the two evaluators (`RefRebuildIn.scrSize`), and room for the word bounds of the two rebuilds. -/
def refBackScrNeed (k n cap : ℕ) : ℕ :=
  3 * (dynEllAut k + 1) + clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) +
    witEvalScrWords (dynEllAut k) + 2 * leanSmallClosureC k * (cap + 1) + 4 * cap + 2 * n + 128

/-- The input of the rebuild stage after the graft, with the capacity `cap`, the bag size `ell`
and the two row sizes `S` and `witS` as the header gives them. The graft left the arrays `a'`;
the sizes, component sizes and states are still the old arrays `a`. -/
noncomputable def refBackRebuildIn {numColors m' : ℕ} (k cap ell S witS : ℕ)
    (s : ColoredGraph numColors) (φ : MSO2Formula numColors) (a a' : DynTDArrays)
    (ord : List ℕ) (D' : AnnotatedTD (Fin m')) (nid' : Fin m' → ℕ)
    (hAT' : D'.IsAnnotatedTD s.adj (Finset.range s.n)) (hbin' : D'.tree.IsBinary) :
    RefRebuildIn ClosureState
      (WitnessStateOf (dynEllAut k) (witnessDTA (dynEllAut k) numColors φ).numStates) :=
  ⟨⟨cap, ell, S, clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k), ord, a'.par, a'.left,
      a'.right, a'.bagLen, a'.bag, a'.edges, ⟨a'.height, a.size, a.cmp, a.clState⟩,
      refHbOf D' nid', refQOf nid' (refClRun k hAT' hbin') ∅, [leanSmallClosureC k, dynEllAut k]⟩,
    witS, witEvalScrWords (dynEllAut k), a.witState,
    refQOf nid' (refWitRun k s.colorMask φ hAT' hbin') (refWitQ0 (dynEllAut k) numColors φ),
    witCtxList (dynEllAut k) s.n numColors s.colorMask (witnessDTA (dynEllAut k) numColors φ)⟩

variable {numColors m m' : ℕ} {M k : ℕ} {φ : MSO2Formula numColors} {h h' : DynHdr}
  {a a' : DynTDArrays} {s : ColoredGraph numColors} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
  {W : Finset (Fin m)} {D' : AnnotatedTD (Fin m')} {nid' : Fin m' → ℕ} {ord : List ℕ}

/-- The new decomposition has at most `cap` nodes, and the list of the new nodes has at most
`cap` entries, since the slots are distinct and below `cap`. -/
lemma refBack_sizes (hrep' : RefActiveRep s.n k s.adj h' a' D' nid')
    (hord : RefNewOrderOk D nid D' nid' ord) : m' ≤ h'.cap ∧ ord.length ≤ h'.cap := by
  constructor
  · have := Fintype.card_le_of_injective
      (fun v : Fin m' => (⟨nid' v, hrep'.nid_lt v⟩ : Fin h'.cap))
      (fun x y hxy => hrep'.nid_inj (congrArg Fin.val hxy))
    simpa using this
  · have hsub : ord.toFinset ⊆ Finset.range h'.cap := fun x hx => by
      obtain ⟨y, rfl⟩ := hord.mem x (List.mem_toFinset.mp hx)
      exact Finset.mem_range.mpr (hrep'.nid_lt y)
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hord.nodup, Finset.card_range] at this

/-- **The pre of the rebuild stage after the graft.** The closure rebuild starts from the heights
of the graft and the old sizes, component sizes and closure states, which are exact at the kept
nodes (`refKept_clExact`). After any run of the closure rebuild all nodes are exact
(`refRebuildDone_exact`), so the old witness states are exact at the kept nodes
(`refKept_witExact`). The word bound `hws` covers the bounds of both rebuilds, since the new
decomposition and the list have at most `cap` entries (`refBack_sizes`). -/
theorem refBack_rebuildPre {ws cap ell S witS : ℕ} (hv : RefDynValid M k φ h a s D nid W)
    (hfix : h'.FixedEq h) (hrep' : RefActiveRep s.n k s.adj h' a' D' nid')
    (hord : RefNewOrderOk D nid D' nid' ord) (hAT' : D'.IsAnnotatedTD s.adj (Finset.range s.n))
    (hbin' : D'.tree.IsBinary) (hW' : D'.toRootedTD.WidthAtMost (leanDynWidth k))
    (hc : cap = h.cap) (he : ell = dynEllAut k) (hS : S = dynScl k)
    (hwS : witS = dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates)
    (hws : h.cap * (dynBagCap k * dynBagCap k) + h.cap * dynScl k +
      (8 + s.n + treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
        (witnessDTA (dynEllAut k) numColors φ).numStates *
        (witnessDTA (dynEllAut k) numColors φ).numStates) +
      h.cap * dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates +
      refBackScrNeed k s.n h.cap ≤ 2 ^ ws) :
    TdRebuildPre ws (fun e => closureAutomaton (leanSmallClosureC k) e)
        (clStateRowRep (leanSmallClosureC k)) (clAutCtxOk (leanSmallClosureC k))
        (clAutExtraPre (leanSmallClosureC k) ws)
        (refBackRebuildIn k cap ell S witS s φ a a' ord D' nid' hAT' hbin').cl ∧
      ∀ dyn : TdDynArrays, RefRebuildDone (fun e => closureAutomaton (leanSmallClosureC k) e)
          (clStateRowRep (leanSmallClosureC k))
          (refBackRebuildIn k cap ell S witS s φ a a' ord D' nid' hAT' hbin').cl dyn →
        TdRebuildPre ws
          (witAutFamily (dynEllAut k) numColors s.colorMask (witnessDTA (dynEllAut k) numColors φ))
          (witStateRepFamily (dynEllAut k) s.n (witnessDTA (dynEllAut k) numColors φ).numStates)
          (witCtxOk (dynEllAut k) s.n numColors s.colorMask (witnessDTA (dynEllAut k) numColors φ))
          (witExtraPre (dynEllAut k) s.n numColors (witnessDTA (dynEllAut k) numColors φ) ws)
          ((refBackRebuildIn k cap ell S witS s φ a a' ord D' nid' hAT' hbin').witAt dyn) := by
  rw [hc, he, hS, hwS]
  have hcap : h'.cap = h.cap := hfix.2.2.2.2.2.2.1.symm
  rw [← hcap]
  obtain ⟨hm', hord'⟩ := refBack_sizes hrep' hord
  rw [hcap] at hm' hord'
  have hWe : D'.toRootedTD.WidthAtMost (dynEllAut k) := fun t =>
    (hW' t).trans (by unfold dynEllAut; wr_omega)
  obtain ⟨-, -, -, -, -, -, -, -, hsL, hcL, -, hstL⟩ := hv.clRep.wellSized
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwL⟩ := hv.witRep.wellSized
  have hkept := refKept_clExact hv hrep' hord hAT' hbin'
  unfold refBackScrNeed at hws
  refine ⟨?_, fun dyn hinv => ?_⟩
  · refine refClRebuildPre hrep' hAT' hbin' hWe hord.nodup hord.mem hord.bottomUp
      hrep'.height_len (by rw [hcap]; exact hsL) (by rw [hcap]; exact hcL)
      (by rw [hcap]; exact hstL) hkept ?_
    rw [hcap]
    have : 2 * leanSmallClosureC k * (m' + 1) ≤ 2 * leanSmallClosureC k * (h.cap + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    unfold dynBagCap at hws ⊢
    wr_omega
  · obtain ⟨-, hhL, hsL', hcL', hstL', -⟩ := id hinv
    have hcl := refRebuildDone_exact hrep' hAT' hord.bottomUp hkept hinv
    have hkeptW := refKept_witExact hv hrep' hord hAT' hbin' hcl
    refine refWitRebuildPre hrep' hAT' hbin' hWe hord.nodup hord.mem hord.bottomUp hhL hsL' hcL'
      (by rw [hcap]; exact hwL) hkeptW ?_
    rw [hcap]
    unfold dynBagCap at hws ⊢
    wr_omega

/-- **After the rebuild stage the arrays hold `D'`** as `DynTDCoreValid` asks: both rebuilds
make every node exact (`refRebuildDone_exact`, with `refKept_clExact` and `refKept_witExact` for
the kept nodes), and the rest is the output of the graft (`refAfter_coreValid`). -/
theorem refBack_coreValid {cap ell S witS : ℕ} (hv : RefDynValid M k φ h a s D nid W)
    (hfix : h'.FixedEq h) (hrep' : RefActiveRep s.n k s.adj h' a' D' nid')
    (hord : RefNewOrderOk D nid D' nid' ord) (hAT' : D'.IsAnnotatedTD s.adj (Finset.range s.n))
    (hbin' : D'.tree.IsBinary) (hW' : D'.toRootedTD.WidthAtMost (leanDynWidth k))
    (hc : cap = h.cap) (he : ell = dynEllAut k) (hS : S = dynScl k)
    (hwS : witS = dynSwit k (witnessDTA (dynEllAut k) numColors φ).numStates)
    {hL₁ sL₁ cL₁ stCl hL sL cL stWit : List ℕ}
    (hcl : RefRebuildDone (fun e => closureAutomaton (leanSmallClosureC k) e)
      (clStateRowRep (leanSmallClosureC k))
      (refBackRebuildIn k cap ell S witS s φ a a' ord D' nid' hAT' hbin').cl ⟨hL₁, sL₁, cL₁, stCl⟩)
    (hwit : RefRebuildDone
      (witAutFamily (dynEllAut k) numColors s.colorMask (witnessDTA (dynEllAut k) numColors φ))
      (witStateRepFamily (dynEllAut k) s.n (witnessDTA (dynEllAut k) numColors φ).numStates)
      ((refBackRebuildIn k cap ell S witS s φ a a' ord D' nid' hAT' hbin').witAt
        ⟨hL₁, sL₁, cL₁, stCl⟩)
      ⟨hL, sL, cL, stWit⟩) :
    DynTDCoreValid M k φ h'
      ⟨a'.par, a'.left, a'.right, a'.bagLen, a'.bag, a'.edges, a'.dep, hL, sL, cL, a'.top, stCl,
        stWit, a'.freeStack⟩ s D' nid' := by
  rw [hc, he, hS, hwS, hfix.2.2.2.2.2.2.1] at hcl hwit
  have hclE := refRebuildDone_exact hrep' hAT' hord.bottomUp
    (refKept_clExact hv hrep' hord hAT' hbin') hcl
  have hwitE := refRebuildDone_exact hrep' hAT' hord.bottomUp
    (refKept_witExact hv hrep' hord hAT' hbin' hclE) hwit
  obtain ⟨-, -, -, -, hstCl, -⟩ := hcl
  obtain ⟨-, hhL, hsL, hcL, hstW, -⟩ := hwit
  exact refAfter_coreValid hv hfix hrep' hAT' hbin' hW' hclE hwitE hhL hsL hcL hstCl hstW

/-- **The drop of the potential at the closure of the graft**: the explored part of the closure
`X` that the graft got is at most the drop of the potential plus the slack. This is
`RefGraftOut.props` with its closure named: `D'` is isomorphic to the refined decomposition for
`X` (`RefGraftOut.refined`), which obeys the inequality of Lemma 5.23
(`RefGraftPre.final_props`). -/
theorem RefGraftOut.explored_le {d : RefGraftIn} {h' : DynHdr} {a' : DynTDArrays} {m' : ℕ}
    {D' : AnnotatedTD (Fin m')} {nid' : Fin m' → ℕ} {ord : List ℕ}
    (ho : RefGraftOut d h' a' D' nid' ord) (hp : RefGraftPre d) :
    (exploration d.G (Finset.range d.n) d.D.toRootedTD d.W.toFinset d.X \ d.W.toFinset).card +
        tdPotential (leanDynWidth d.k) D'.toRootedTD ≤
      tdPotential (leanDynWidth d.k) d.D.toRootedTD +
        refPotSlack d.M d.k d.D.toRootedTD d.W.toFinset := by
  obtain ⟨leafOf, xsOf, hc, ⟨e⟩⟩ := ho.refined hp
  obtain ⟨-, -, -, g4⟩ := hp.final_props hc
  rw [← e.tdPotential_eq] at g4
  have hH : (0 : ℤ) ≤ (∑ t ∈ d.W.toFinset, d.D.tree.height t : ℤ) := by positivity
  wr_omega

end RefBackPre

end MinorDecomp.Dyn

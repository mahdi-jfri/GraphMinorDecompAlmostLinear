module

public import MinorDecomp.Lean.DownSicTurn
public import MinorDecomp.Lean.DownWLStep
import MinorDecomp.Wram.FastArithHook

/-!
# One turn of the loop of Lemma 9.2

The turn of the node `y = q[i]`, by the program `dwStep` of Lemma 9.9 with Case 3 of Lemma 9.2
(`scCase3Spec`). Its proof is an immediate specialization of `dwStep_meets_gen`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

namespace SBDState

/-- **One turn of Lemma 9.2.** -/
abbrev scStepSpec (w : ℕ) : Spec DwStepIn :=
  dwStepSpecGen w ScPre ScInv ScOut

theorem scStep_meets {w : ℕ} {p : Program} {f psKidsP kidsP case3P : ℕ}
    (hp : p.procs[f]? = some (dwStep psKidsP kidsP case3P))
    (hpsk : Meets w p psKidsP ((dwPsKidsSpec w).withCost fun x _ =>
      80 * (x.S.nodeHalfEdges x.y).length + 30))
    (hkids : Meets w p kidsP ((dwKidsSpec w).withCost fun x _ =>
      700 * x.S0.kSize x.hs + 1400 * x.hs.length + 30))
    (hc3 : Meets w p case3P ((scCase3Spec w).withCost fun x _ =>
      dwSplitCost x.kk x.kk (x.S.childArena x.y).length
        (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)) + 100)) :
    Meets w p f ((scStepSpec w).withCost fun x _ => dwStepCost x.k (saF x.S0 (x.q.getD x.i 0))) :=
  dwStep_meets_gen (Mid := ScMid) (βFn := fun _ _ kk => kk)
    hp hpsk hkids hc3
    (fun hP => ⟨hP.va, hP.top, by have := hP.k_pos; wr_omega⟩)
    (fun hI => ⟨hI.va, hI.capN, hI.ps_len, fun y hy =>
      ⟨(hI.unr y hy).1, (hI.unr y hy).2.1⟩⟩)
    (fun hP hI hi hint => hI.turnSizes hP hi hint)
    (fun hP hC hI hR hi hint htc => hI.kidsCtx hP hC hR hi hint htc)
    (fun hP hI hi hint hch => hI.case2 hP hi hint hch)
    (fun hM => ⟨hM.root, hM.capN, hM.adh⟩)
    (fun hP hI hM hi hint hr hR1 => hM.root_end hP hI hi hint hr hR1)
    (fun hP hI hM hi hint hyr hK => hM.case2Sizes hP hI hi hint hyr hK)
    (fun hP hC hI hM hi hint hyr hK hR1 => hM.famCtx hP hC hI hi hint hyr hK hR1)
    (fun _ _ _ _ _ _ => le_rfl)
    (fun hP hI hM hi hint hyr hK hR1 hxG hxL hxS hxy hxk hok hps1 hps2 =>
      hM.case3_end hP hI hi hint hyr hK hR1 hxG hxL hxS hxy hxk hok hps1 hps2)
    (fun hP hI hR hi hl => hI.leaf_end hP hR hi hl)

end SBDState

end MinorDecomp

module

public import MinorDecomp.Lean.DownSicLoop
public import MinorDecomp.Lean.DownWLMain
import MinorDecomp.Lean.SmallAdhesionCost
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 9.2 as a program

**Korhonen, Lemma 9.2** (`lem:algdownwlsemicon`). The program is `dwMain` of Lemma 9.9 with the
loop of Lemma 9.2 (`scLoop_meets`). Its proof is an immediate specialization of `dwMain_meets_gen`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std Finset

namespace MinorDecomp

open DownWL

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- The hypotheses of Lemma 9.2 on the store `S₀`: `ScPre` without the order of the nodes. -/
structure ScHyp (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) : Prop where
  k_pos : 1 ≤ k
  va : S0.ValidAdh G
  adh : ∀ hV : S0.Valid G, hV.toSBD.adhSize ≤ 2 * k
  root_int : S0.nIsLeaf.getD S0.root 0 = 0
  unbr : ∀ x < S0.capN, S0.nActive.getD x 0 = 1 → S0.nIsLeaf.getD x 0 = 0 →
    G.IsUnbreakableSet (2 * k) k (bagOf G S0 x)

lemma ScHyp.pre {k : ℕ} {S0 : SBDState} {q : List ℕ} (h : ScHyp G k S0) (hq : S0.IsTopOrder q) :
    ScPre G k S0 q :=
  ⟨h.k_pos, h.va, h.adh, h.root_int, hq, h.unbr⟩

/-- **Lemma 9.2.** -/
abbrev scMainSpec (w : ℕ) : Spec DwMainIn :=
  dwMainSpecGen w ScHyp ScOut

theorem scMain_meets {w : ℕ} {p : Program} {f bfsP loopP : ℕ}
    (hp : p.procs[f]? = some (dwMain bfsP loopP))
    (hbfs : Meets w p bfsP ((saBfsSpec w).withCost fun x _ => 100 * bfsWork x.2.2.1 [] + 60))
    (hloop : Meets w p loopP ((scLoopSpec w).withCost fun x _ =>
      dwSum x.S0 x.k x.q + 100 * x.q.length + 30)) :
    Meets w p f ((scMainSpec w).withCost fun x _ =>
      dwTotal x.k x.G + 800 * x.G.edges.card + 200) :=
  dwMain_meets_gen hp hbfs hloop (fun h => h.va) (fun h => h.adh) (fun h hq => h.pre hq)

end SBDState

end MinorDecomp

module

public import MinorDecomp.Lean.HGraphStore
import MinorDecomp.Wram.FastArithHook

/-!
# Reading the end of a copied hypergraph allocation

The torso copy returns its descriptor base and leaves the unused tank just
past the copied store. The canonical descriptor's last two arrays have the
same incidence capacity, so their address difference recovers that capacity.
Adding it to the last array's address gives the tank base in constant time.
This lets the initial-star caller continue allocation without building any
capacity into its code.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def connChipHGEnd (descP) {
  previous := mem[descP + 11]
  last := mem[descP + 12]
  return last + (last - previous)
}

/-- The next free address after a canonical copied hypergraph descriptor.
Only the descriptor is read; all incidence arrays stay framed by the caller. -/
def connChipHGEndSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (h,capV,capE,capI) args =>
    ⌜args = [h] ∧ h + hgSpace capV capE capI < 2^w⌝ *
    Assn.list h (mkHGLayout h capV capE capI).descList
  post := fun (h,capV,capE,capI) args result =>
    ⌜args = [h] ∧ result = h+hgSpace capV capE capI⌝ *
    Assn.list h (mkHGLayout h capV capE capI).descList

/-- The descriptor end address is read in at most 40 steps. -/
theorem connChipHGEnd_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipHGEnd) :
    Meets w prog f ((connChipHGEndSpec w).withCost fun _ _ => 40) := by
  sep_enter ⟨h,capV,capE,capI⟩ with hw
  have hlen : (mkHGLayout h capV capE capI).descList.length = 13 := rfl
  have hret : (mkHGLayout h capV capE capI).eiNextP +
      ((mkHGLayout h capV capE capI).eiNextP - (mkHGLayout h capV capE capI).viNextP) =
      h+hgSpace capV capE capI := by
    simp only [mkHGLayout,hgSpace]
    wr_omega
  have h11 : h+11 < 2^w := by unfold hgSpace at hw; wr_omega
  have h12 : h+12 < 2^w := by unfold hgSpace at hw; wr_omega
  sep_step
  sep_step
  change previous = (mkHGLayout h capV capE capI).viNextP at hprevious
  change last = (mkHGLayout h capV capE capI).eiNextP at hlast
  sep_run

/-- The copied hypergraph's owned arrays after its descriptor is separated. -/
def connChipHGRestAssn (L : HGLayout) (S : HGState) : Assn :=
  Assn.list L.hdrP [S.edgeNext,S.incNext,S.numEdges,S.totalInc] *
  Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP S.vMark *
  Assn.list L.eActiveP S.eActive * Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
  Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
  Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext * Assn.list L.eiNextP S.eiNext

/-- Separate the descriptor query's footprint and keep every array framed. -/
theorem connChipHGAssn_split (L : HGLayout) (S : HGState) :
    hgAssn L S = Assn.list L.descP L.descList * connChipHGRestAssn L S := by
  unfold hgAssn connChipHGRestAssn
  ac_rfl

/-- Whole-store contract of the same descriptor query, with all arrays kept
by the frame rule. -/
def connChipHGEndStoreSpec (w : ℕ) : Spec (ℕ × HGState) where
  pre := fun (h,S) args =>
    ⌜args = [h] ∧ h+hgSpace S.capV S.capE S.capI < 2^w⌝ *
    hgAssn (mkHGLayout h S.capV S.capE S.capI) S
  post := fun (h,S) args result =>
    ⌜args = [h] ∧ result = h+hgSpace S.capV S.capE S.capI⌝ *
    hgAssn (mkHGLayout h S.capV S.capE S.capI) S

/-- The whole-store query reuses the descriptor proof and the frame rule;
its cost remains 40. -/
theorem connChipHGEnd_store_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipHGEnd) :
    Meets w prog f ((connChipHGEndStoreSpec w).withCost fun _ _ => 40) := by
  obtain ⟨body,hbody,ht⟩ := connChipHGEnd_meets hp
  refine ⟨body,hbody,fun ⟨h,S⟩ args => ?_⟩
  refine (((ht (h,S.capV,S.capE,S.capI) args).frame
    (connChipHGRestAssn (mkHGLayout h S.capV S.capE S.capI) S)).mono_pre
      (fun regs => ?_)).mono_post (fun o regs => ?_)
  · simp only [Spec.withCost,connChipHGEndSpec,connChipHGEndStoreSpec,connChipHGAssn_split]
    apply le_of_eq
    ac_rfl
  · simp only [Spec.withCost,connChipHGEndSpec,connChipHGEndStoreSpec,connChipHGAssn_split]
    apply le_of_eq
    ac_rfl

end MinorDecomp

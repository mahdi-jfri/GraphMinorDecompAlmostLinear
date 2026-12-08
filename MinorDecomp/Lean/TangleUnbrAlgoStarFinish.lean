module

public import MinorDecomp.Lean.SBDStore
public import MinorDecomp.Lean.SBDContractHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Final header of the initial star in Lemma 11.4

After building the tree arrays and inserting the singleton boundaries, the
initializer writes the allocation cursors and the center's torso size.
There are `m+1` nodes, `m` tree edges, and `n` arena vertices. The adhesion
pool starts at slot one, so its final cursor `adh` gives `adh-1` incidences.
The center's size is therefore `m+adh-1`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Store after the final cursor and center-size writes of the initial star. -/
def connChipStarFinished (S : SBDState) (m n adh : ℕ) : SBDState :=
  { S with nodeNext := m+1
           teNext := m+1
           adhNext := adh
           vNext := n
           root := 0
           nSize := S.nSize.set 0 (m+adh-1) }

/-- The completed header respects the store's structural capacities. -/
theorem connChipStarFinished_structValid {S : SBDState} {m n adh : ℕ}
    (hS : S.StructValid) (hN : m+1 ≤ S.capN) (hTE : m+1 ≤ S.capTE)
    (hA : 1 ≤ adh) (hAc : adh ≤ S.capA) (hV : n ≤ S.hg.capV) :
    (connChipStarFinished S m n adh).StructValid := by
  exact ⟨hS.len_nActive,hS.len_nIsLeaf,hS.len_nLeafEdge,hS.len_nDeg,
    by simpa only [connChipStarFinished,List.length_set] using hS.len_nSize,
    hS.len_nParEdge,hS.len_nEdgeHead,hS.len_teActive,hS.len_teAdhHead,hS.len_teAdhLen,
    hS.len_hNode,hS.len_hOpp,hS.len_hEdge,hS.len_hPrev,hS.len_hNext,hS.len_hTorsoE,
    hS.len_aVert,hS.len_aNext,hS.len_vGlob,hS.len_eToH,hS.len_gMark,
    hN,by dsimp only [connChipStarFinished]; wr_omega,hTE,hA,hAc,hV,hS.hg_valid,hS.gMark_zero⟩

wram_def connChipStarFinish (descP, m, n, adh) {
  hdr := mem[descP]
  sizeP := mem[descP + 6]
  mem[hdr] := m + 1
  mem[hdr + 1] := m + 1
  mem[hdr + 2] := adh
  mem[hdr + 3] := n
  mem[hdr + 4] := 0
  mem[sizeP] := m + adh - 1
  return 0
}

/-- The final initialization writes require capacity for the completed star
and a word large enough for the center-size calculation. -/
def connChipStarFinishSpec (w : ℕ) : Spec (SBDLayout × SBDState × ℕ × ℕ × ℕ) where
  pre := fun (L,S,m,n,adh) args =>
    ⌜args = [L.descP,m,n,adh] ∧ S.StructValid ∧ L.AddrsOk S w ∧
      m+1 ≤ S.capN ∧ m+1 ≤ S.capTE ∧ 1 ≤ adh ∧ adh ≤ S.capA ∧
      n ≤ S.hg.capV ∧ m+adh < 2 ^ w⌝ * sbdAssn L S
  post := fun (L,S,m,n,adh) args result =>
    ⌜args = [L.descP,m,n,adh] ∧ result = 0 ∧
      (connChipStarFinished S m n adh).StructValid⌝ *
    sbdAssn L (connChipStarFinished S m n adh)

/-- Writing the completed initial-star header takes at most 150 steps. -/
theorem connChipStarFinish_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipStarFinish) :
    Meets w prog f ((connChipStarFinishSpec w).withCost fun _ _ => 150) := by
  sep_enter ⟨L,S,m,n,adh⟩ with hS hL hN hTE hA hAc hV hw
  have hnew := connChipStarFinished_structValid hS hN hTE hA hAc hV
  have hd := hL.descP
  have hh := hL.hdrP
  have hs := hL.nSizeP
  have hsize : 0 < S.nSize.length := by rw [hS.len_nSize]; wr_omega
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step
  sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbd_list_five_eq L.hdrP S.nodeNext S.teNext S.adhNext S.vNext S.root)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (sbd_list_five_eq L.hdrP (m+1) (m+1) adh n 0).symm
  sep_apply (sbdNodeAssn_unfold L S)
  sep_step
  simp only [sbdEdgeAssn,sbdAdhAssn,sbdArenaAssn]
  sep_run
  simp only [connChipStarFinished,sbdAssn,sbdNodeAssn,sbdEdgeAssn,sbdAdhAssn,sbdArenaAssn]
  sep_entail

end MinorDecomp

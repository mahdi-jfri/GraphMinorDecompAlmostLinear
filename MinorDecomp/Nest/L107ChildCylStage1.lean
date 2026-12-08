module

public import MinorDecomp.Nest.L107ChildCylStageSpecs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Proof of Child Cylinder Core Stage 1 (`L107ChildCylStage1`)

Proves `l107ChildCylStage1_meets`: `l107ChildCylStage1` meets `l107ChildCylStage1Spec w` with
cost `l107ChildCylStage1Cost s.B.words.length`, loading sphere peeling slices into `bLoad` via
`l107LoadPeelSlices` and running 1- or 2-cut sphere peeling into `bPeel` via `l107ChildPeel1Or2`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

private lemma l107_split_load_exact (s : L107PeelInput) (bLoad : ℕ) :
    let sphLen := s.B.words.length
    let F := s.B.M.F
    let topW := (s.B.Γ (BandSphere.top s.n)).map Fin.val
    let mW := s.mCycWords
    Assn.free bLoad (6 * sphLen + 6) =
      Assn.free bLoad F * Assn.free (bLoad + F) (sphLen - F) *
      Assn.free (bLoad + sphLen) F * Assn.free (bLoad + sphLen + F) (sphLen - F) *
      Assn.free (bLoad + 2 * sphLen) F * Assn.free (bLoad + 2 * sphLen + F) (sphLen - F) *
      Assn.free (bLoad + 3 * sphLen) F * Assn.free (bLoad + 3 * sphLen + F) (sphLen - F) *
      Assn.free (bLoad + 4 * sphLen) topW.length * Assn.free (bLoad + 4 * sphLen + topW.length) (sphLen - topW.length) *
      Assn.free (bLoad + 5 * sphLen) mW.length * Assn.free (bLoad + 5 * sphLen + mW.length) (sphLen - mW.length) *
      Assn.free (bLoad + 6 * sphLen) 6 := by
  intro sphLen F topW mW
  have hF : 4 * F + 1 ≤ sphLen := s.B.sph_F_le_words
  obtain ⟨htop, hmL⟩ := l107CylCore_top_m_le s.B s.m s.hm
  change Assn.free bLoad (l107CylSzLoad sphLen) = _
  rw [l107_split_load bLoad sphLen,
      l107_free_split_sub bLoad F sphLen (by wr_omega),
      l107_free_split_sub (bLoad + sphLen) F sphLen (by wr_omega),
      l107_free_split_sub (bLoad + 2 * sphLen) F sphLen (by wr_omega),
      l107_free_split_sub (bLoad + 3 * sphLen) F sphLen (by wr_omega),
      l107_free_split_sub (bLoad + 4 * sphLen) topW.length sphLen htop,
      l107_free_split_sub (bLoad + 5 * sphLen) mW.length sphLen hmL]
  simp only [mul_assoc]

private lemma l107_split_peel_exact (s : L107PeelInput) (bPeel : ℕ) :
    let sphLen := s.B.words.length
    let F := s.B.M.F
    let topLen := (s.B.Γ (BandSphere.top s.n)).length
    let mLen := s.mCycWords.length
    Assn.free bPeel (17 * sphLen + 3) =
      Assn.free bPeel F * Assn.free (bPeel + F) (sphLen - F) *
      Assn.free (bPeel + sphLen) F * Assn.free (bPeel + sphLen + F) (sphLen - F) *
      Assn.free (bPeel + 2 * sphLen) F * Assn.free (bPeel + 2 * sphLen + F) (sphLen - F) *
      Assn.free (bPeel + 3 * sphLen) F * Assn.free (bPeel + 3 * sphLen + F) (sphLen - F) *
      Assn.free (bPeel + 4 * sphLen) F * Assn.free (bPeel + 4 * sphLen + F) (sphLen - F) *
      Assn.free (bPeel + 5 * sphLen) F * Assn.free (bPeel + 5 * sphLen + F) (sphLen - F) *
      Assn.free (bPeel + 6 * sphLen) F * Assn.free (bPeel + 6 * sphLen + F) (sphLen - F) *
      Assn.free (bPeel + 7 * sphLen) 3 *
      Assn.free (bPeel + 7 * sphLen + 3) (l107PeelTwoScratch F topLen mLen) *
      Assn.free (bPeel + 7 * sphLen + 3 + l107PeelTwoScratch F topLen mLen)
        (10 * sphLen - l107PeelTwoScratch F topLen mLen) := by
  intro sphLen F topLen mLen
  have hF : 4 * F + 1 ≤ sphLen := s.B.sph_F_le_words
  obtain ⟨htop, hmL⟩ := l107CylCore_top_m_le s.B s.m s.hm
  have htop' : topLen ≤ sphLen := by simpa [topLen] using htop
  have hscr : l107PeelTwoScratch F topLen mLen ≤ 10 * sphLen :=
    l107CylCore_peel_scratch_le hF htop' hmL
  change Assn.free bPeel (l107CylSzPeel sphLen) = _
  rw [l107_split_peel bPeel sphLen,
      l107_free_split_sub bPeel F sphLen (by wr_omega),
      l107_free_split_sub (bPeel + sphLen) F sphLen (by wr_omega),
      l107_free_split_sub (bPeel + 2 * sphLen) F sphLen (by wr_omega),
      l107_free_split_sub (bPeel + 3 * sphLen) F sphLen (by wr_omega),
      l107_free_split_sub (bPeel + 4 * sphLen) F sphLen (by wr_omega),
      l107_free_split_sub (bPeel + 5 * sphLen) F sphLen (by wr_omega),
      l107_free_split_sub (bPeel + 6 * sphLen) F sphLen (by wr_omega),
      l107_free_split_sub (bPeel + 7 * sphLen + 3) (l107PeelTwoScratch F topLen mLen) (10 * sphLen) hscr]
  simp only [mul_assoc]

private noncomputable def l107Stage1SphHide (s : L107PeelInput) (sphP : ℕ) : Assn :=
  Assn.list sphP s.B.words

private noncomputable def l107Stage1LoadLists (s : L107PeelInput) (bLoad sphLen : ℕ) : Assn :=
  Assn.list bLoad (mapT0Table s.B.M.toMap) *
  Assn.list (bLoad + sphLen) (mapT1Table s.B.M.toMap) *
  Assn.list (bLoad + 2 * sphLen) (mapT2Table s.B.M.toMap) *
  Assn.list (bLoad + 3 * sphLen) (nodeMapLabEnc s.B.M) *
  Assn.list (bLoad + 4 * sphLen) ((s.B.Γ (BandSphere.top s.n)).map Fin.val) *
  Assn.list (bLoad + 5 * sphLen) s.mCycWords

private noncomputable def l107Stage1LoadSlack (s : L107PeelInput) (bLoad sphLen : ℕ) : Assn :=
  Assn.free (bLoad + s.B.M.F) (sphLen - s.B.M.F) *
  Assn.free (bLoad + sphLen + s.B.M.F) (sphLen - s.B.M.F) *
  Assn.free (bLoad + 2 * sphLen + s.B.M.F) (sphLen - s.B.M.F) *
  Assn.free (bLoad + 3 * sphLen + s.B.M.F) (sphLen - s.B.M.F) *
  Assn.free (bLoad + 4 * sphLen + ((s.B.Γ (BandSphere.top s.n)).map Fin.val).length)
    (sphLen - ((s.B.Γ (BandSphere.top s.n)).map Fin.val).length) *
  Assn.free (bLoad + 5 * sphLen + s.mCycWords.length) (sphLen - s.mCycWords.length)

private lemma l107Stage1Load_fold (s : L107PeelInput) (bLoad : ℕ) :
    l107Stage1LoadLists s bLoad s.B.words.length *
    l107Stage1LoadSlack s bLoad s.B.words.length *
    Assn.list (bLoad + 6 * s.B.words.length)
      [s.B.M.F, s.B.fOpen.1, s.B.fOut.1, s.B.cells.length,
       ((s.B.Γ (BandSphere.top s.n)).map Fin.val).length, s.mCycWords.length] =
    l107Stage1LoadHeap s bLoad := by
  dsimp only [l107Stage1LoadLists, l107Stage1LoadSlack, l107Stage1LoadHeap]
  ac_rfl

private lemma l107Stage1Peel_fold (s : L107PeelInput) (bPeel : ℕ) (outM inTop otn : List ℕ) :
    let sphLen := s.B.words.length
    let F := s.B.M.F
    let M_c := s.B.l107PeelMap s.m s.hm
    Assn.list bPeel outM * Assn.free (bPeel + F) (sphLen - F) *
    Assn.list (bPeel + sphLen) inTop * Assn.free (bPeel + sphLen + F) (sphLen - F) *
    Assn.list (bPeel + 2 * sphLen) otn * Assn.free (bPeel + 2 * sphLen + F) (sphLen - F) *
    Assn.list (bPeel + 3 * sphLen) (mapT0Table M_c.toMap) *
      Assn.free (bPeel + 3 * sphLen + M_c.F) (F - M_c.F) *
      Assn.free (bPeel + 3 * sphLen + F) (sphLen - F) *
    Assn.list (bPeel + 4 * sphLen) (mapT1Table M_c.toMap) *
      Assn.free (bPeel + 4 * sphLen + M_c.F) (F - M_c.F) *
      Assn.free (bPeel + 4 * sphLen + F) (sphLen - F) *
    Assn.list (bPeel + 5 * sphLen) (mapT2Table M_c.toMap) *
      Assn.free (bPeel + 5 * sphLen + M_c.F) (F - M_c.F) *
      Assn.free (bPeel + 5 * sphLen + F) (sphLen - F) *
    Assn.list (bPeel + 6 * sphLen) (nodeMapLabEnc M_c) *
      Assn.free (bPeel + 6 * sphLen + M_c.F) (F - M_c.F) *
      Assn.free (bPeel + 6 * sphLen + F) (sphLen - F) *
    Assn.list (bPeel + 7 * sphLen) [M_c.F, (s.B.l107PeelOuterF s.m s.hm).1, (s.B.l107PeelCenterF s.m s.hm).1] *
    Assn.block (bPeel + 7 * sphLen + 3) (10 * sphLen) =
    l107Stage1PeelHeap s bPeel outM inTop otn := by
  dsimp only [l107Stage1PeelHeap]
  ac_rfl

set_option maxHeartbeats 200000 in
/-- Stage 1 (`l107ChildCylStage1`) meets `l107ChildCylStage1Spec w`. -/
public theorem l107ChildCylStage1_meets {w : ℕ} {p : Program} {f loadPeelP peelP : ℕ}
    (hp : p.procs[f]? = some (l107ChildCylStage1 loadPeelP peelP))
    (hLoad : Meets w p loadPeelP ((l107LoadPeelSlicesSpec w).withCost fun s _ =>
      l107LoadPeelSlicesCost s.B.words.length))
    (hPeel : Meets w p peelP ((l107ChildPeel1Or2Spec w).withCost fun s _ =>
      l107ChildPeel1Or2Cost s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length)) :
    Meets w p f ((l107ChildCylStage1Spec w).withCost fun s _ =>
      l107ChildCylStage1Cost s.B.words.length) := by
  sep_enter s with hw2 hsphP hbLoad hbPeel
  dsimp only [l107ChildCylStage1Cost, l107CylSzLoad, l107CylSzPeel] at *
  wr_set sphW := s.B.words with hsphW
  wr_set sphLen := sphW.length with hsphLen
  clear_value sphW sphLen
  have hsph1 : 1 ≤ sphLen := by
    have := s.B.sph_F_le_words; rw [hsphLen, hsphW]; wr_omega
  have hw20 : 20 < 2 ^ w := by wr_omega
  -- Phase 1: compute bLoad offsets FIRST (with clean 3-hyp context!), then split & call loadPeelP
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst pT2 pLab pTop pMCyc metaP
  have hspLoad := l107_split_load_exact s bLoad
  rw [← hsphW, ← hsphLen] at hspLoad
  sep_apply hspLoad
  clear hspLoad
  have hsphL : Assn.list sphP sphW = Assn.list sphP s.B.words := by rw [hsphW]
  sep_apply hsphL
  clear hsphL
  have hF_le : 4 * s.B.M.F + 1 ≤ sphLen := by rw [hsphLen, hsphW]; exact s.B.sph_F_le_words
  have htop_le : ((s.B.Γ (BandSphere.top s.n)).map Fin.val).length ≤ sphLen := by
    rw [hsphLen, hsphW]; exact (l107CylCore_top_m_le s.B s.m s.hm).1
  have hmL_le : s.mCycWords.length ≤ sphLen := by
    rw [hsphLen, hsphW]; exact (l107CylCore_top_m_le s.B s.m s.hm).2
  have hsphP_orig : sphP + s.B.words.length < 2 ^ w := by rw [← hsphW, ← hsphLen]; exact hsphP
  have hcost_load : l107LoadPeelSlicesCost s.B.words.length = 120 * sphLen + 350 := by
    rw [← hsphW, ← hsphLen]; rfl
  sep_step from s
  rw [hcost_load]
  clear hcost_load hsphP_orig hsphP hLoad hF_le htop_le hmL_le
  -- Hide sphP + bLoad tables/slacks so the 5 mem[metaP + i] loads scan ONLY metaP!
  sep_apply (show Assn.list sphP s.B.words = l107Stage1SphHide s sphP from rfl)
  sep_apply (show Assn.list bLoad (mapT0Table s.B.M.toMap) *
      Assn.list (bLoad + sphLen) (mapT1Table s.B.M.toMap) *
      Assn.list (bLoad + 2 * sphLen) (mapT2Table s.B.M.toMap) *
      Assn.list (bLoad + 3 * sphLen) (nodeMapLabEnc s.B.M) *
      Assn.list (bLoad + 4 * sphLen) ((s.B.Γ (BandSphere.top s.n)).map Fin.val) *
      Assn.list (bLoad + 5 * sphLen) s.mCycWords = l107Stage1LoadLists s bLoad sphLen from rfl)
  sep_apply (show Assn.free (bLoad + s.B.M.F) (sphLen - s.B.M.F) *
      Assn.free (bLoad + sphLen + s.B.M.F) (sphLen - s.B.M.F) *
      Assn.free (bLoad + 2 * sphLen + s.B.M.F) (sphLen - s.B.M.F) *
      Assn.free (bLoad + 3 * sphLen + s.B.M.F) (sphLen - s.B.M.F) *
      Assn.free (bLoad + 4 * sphLen + ((s.B.Γ (BandSphere.top s.n)).map Fin.val).length)
        (sphLen - ((s.B.Γ (BandSphere.top s.n)).map Fin.val).length) *
      Assn.free (bLoad + 5 * sphLen + s.mCycWords.length) (sphLen - s.mCycWords.length) =
      l107Stage1LoadSlack s bLoad sphLen from rfl)
  -- Read metadata from metaP (ONLY metaP is an Assn.list in heap!)
  sep_step; sep_step; sep_step; sep_step; sep_step
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hF hfOpen hfOut htopLen hmLen
  subst F fOpen fOut topLen mLen
  -- Phase 2: compute all 9 bPeel offsets FIRST (with clean context!)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst otnP mT0P mT1P mT2P mLabP peelResP
  -- Now unwrap the 6 peel-input lists, split bPeel, introduce bounds, and call peelP!
  sep_apply (show l107Stage1LoadLists s bLoad sphLen =
      Assn.list bLoad (mapT0Table s.B.M.toMap) *
      Assn.list (bLoad + sphLen) (mapT1Table s.B.M.toMap) *
      Assn.list (bLoad + 2 * sphLen) (mapT2Table s.B.M.toMap) *
      Assn.list (bLoad + 3 * sphLen) (nodeMapLabEnc s.B.M) *
      Assn.list (bLoad + 4 * sphLen) ((s.B.Γ (BandSphere.top s.n)).map Fin.val) *
      Assn.list (bLoad + 5 * sphLen) s.mCycWords from rfl)
  have hspPeel := l107_split_peel_exact s bPeel
  rw [← hsphW, ← hsphLen] at hspPeel
  sep_apply hspPeel
  clear hspPeel
  have hF_le : 4 * s.B.M.F + 1 ≤ sphLen := by rw [hsphLen, hsphW]; exact s.B.sph_F_le_words
  have htop_le : (s.B.Γ (BandSphere.top s.n)).length ≤ sphLen := by
    have h := (l107CylCore_top_m_le s.B s.m s.hm).1
    simp only [List.length_map] at h; rw [hsphLen, hsphW]; exact h
  have hmL_le : s.mCycWords.length ≤ sphLen := by
    rw [hsphLen, hsphW]; exact (l107CylCore_top_m_le s.B s.m s.hm).2
  have hscr_le : l107PeelTwoScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length ≤
      10 * sphLen := l107CylCore_peel_scratch_le hF_le htop_le hmL_le
  have hcost_peel : l107ChildPeel1Or2Cost s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length ≤
      2000 * (sphLen + 1) := l107CylCore_peel_cost_le hF_le htop_le hmL_le
  have htop_map : ((s.B.Γ (BandSphere.top s.n)).map Fin.val).length = (s.B.Γ (BandSphere.top s.n)).length :=
    List.length_map _
  sep_step from s
  clear hPeel hF_le htop_le hmL_le htop_map
  -- Collapse peelScrP slack, then fold bLoad and bPeel into 2 single atoms!
  sep_apply (l107_block_free_le_block (a := bPeel + 7 * sphLen + 3)
    (k := l107PeelTwoScratch s.B.M.F (s.B.Γ (BandSphere.top s.n)).length s.mCycWords.length)
    (n := 10 * sphLen) hscr_le)
  clear hscr_le
  sep_apply (show Assn.list bLoad (mapT0Table s.B.M.toMap) *
      Assn.list (bLoad + sphLen) (mapT1Table s.B.M.toMap) *
      Assn.list (bLoad + 2 * sphLen) (mapT2Table s.B.M.toMap) *
      Assn.list (bLoad + 3 * sphLen) (nodeMapLabEnc s.B.M) *
      Assn.list (bLoad + 4 * sphLen) ((s.B.Γ (BandSphere.top s.n)).map Fin.val) *
      Assn.list (bLoad + 5 * sphLen) s.mCycWords = l107Stage1LoadLists s bLoad sphLen from rfl)
  have hfoldLoad := l107Stage1Load_fold s bLoad
  rw [← hsphW, ← hsphLen] at hfoldLoad
  sep_apply hfoldLoad
  clear hfoldLoad
  sep_apply (show l107Stage1SphHide s sphP = Assn.list sphP s.B.words from rfl)
  have hfoldPeel := l107Stage1Peel_fold s bPeel outM inTop otn
  rw [← hsphW, ← hsphLen] at hfoldPeel
  sep_apply hfoldPeel
  clear hfoldPeel
  have hv : L107Stage1OutValid s outM inTop otn :=
    ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩
  sep_step

end MinorDecomp

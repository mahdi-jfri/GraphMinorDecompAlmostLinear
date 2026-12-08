module

public import MinorDecomp.Lean.TangleUnbrAlgoClamp
import MinorDecomp.Wram.FastArithHook

/-!
# Post-star workspace layout and carving for Korhonen, Lemma 11.4

This file defines the pure address record `ConnChipPostStarAddrs` for the post-star workspace
of Lemma 11.4 starting at `curP`, proves once-for-all word-fit and tank-carving lemmas for it,
and verifies `connChipPostLayout`, which reads the five geometry words at `geomP[0..4]`,
allocates the two empty work queues, writes the 25-word `cfgP` descriptor and 3-word `stateP`
header, and returns `nextWorkP`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- Pure address layout for the post-star workspace of Lemma 11.4 starting at `curP`. -/
structure ConnChipPostStarAddrs where
  curP : ℕ
  T : ℕ
  m : ℕ
  s : ℕ
  r : ℕ
  capN : ℕ
  capE : ℕ
  stride : ℕ
  /-- The `capVG` of the star store (a ghost value, not in memory). -/
  capVG0 : ℕ

namespace ConnChipPostStarAddrs

def cfgP (A : ConnChipPostStarAddrs) : ℕ := A.curP
def stateP (A : ConnChipPostStarAddrs) : ℕ := A.curP + 25
def qCap (A : ConnChipPostStarAddrs) : ℕ := A.m + (A.T + 2) * A.m
def nodeQ (A : ConnChipPostStarAddrs) : ℕ := A.stateP + 3
def edgeQ (A : ConnChipPostStarAddrs) : ℕ := A.nodeQ + (A.qCap + 2)
def outPairP (A : ConnChipPostStarAddrs) : ℕ := A.edgeQ + (A.qCap + 2)
def descTableP (A : ConnChipPostStarAddrs) : ℕ := A.outPairP + 2
def fwdTableP (A : ConnChipPostStarAddrs) : ℕ := A.descTableP + A.capN
def reverseP (A : ConnChipPostStarAddrs) : ℕ := A.fwdTableP + A.capN
def fwd0P (A : ConnChipPostStarAddrs) : ℕ := A.reverseP + A.capE
def emP (A : ConnChipPostStarAddrs) : ℕ := A.fwd0P + 2 * (A.m + 1)
def emAP (A : ConnChipPostStarAddrs) : ℕ := A.emP + 2 * (A.m + 1)
def cntP (A : ConnChipPostStarAddrs) : ℕ := A.emAP + 2 * (A.m + 1)
def seedOutP (A : ConnChipPostStarAddrs) : ℕ := A.cntP + (A.s + 2)
def cArBufP (A : ConnChipPostStarAddrs) : ℕ := A.seedOutP + 2
def vOutP (A : ConnChipPostStarAddrs) : ℕ := A.cArBufP + A.T
def bdOutP (A : ConnChipPostStarAddrs) : ℕ := A.vOutP + A.T * A.r
def gBdOutP (A : ConnChipPostStarAddrs) : ℕ := A.bdOutP + A.T * A.r
def touchedP (A : ConnChipPostStarAddrs) : ℕ := A.gBdOutP + A.T * A.r
def mapOutP (A : ConnChipPostStarAddrs) : ℕ := A.touchedP + 2 * (A.T * A.r)
def scratchHdrP (A : ConnChipPostStarAddrs) : ℕ := A.mapOutP + A.T
def seedPtr (A : ConnChipPostStarAddrs) : ℕ := A.scratchHdrP + 6
def seedSize (A : ConnChipPostStarAddrs) : ℕ := (A.T + 4) * A.m * A.stride
def localPtr (A : ConnChipPostStarAddrs) : ℕ := A.seedPtr + A.seedSize
def localSize (A : ConnChipPostStarAddrs) : ℕ := A.m * (50 * (A.r + 1) * (A.T + 1))
def fwdPtr (A : ConnChipPostStarAddrs) : ℕ := A.localPtr + A.localSize
def fwdSize (A : ConnChipPostStarAddrs) : ℕ := A.m * (2 * (A.T + 1))
def nextWorkP (A : ConnChipPostStarAddrs) : ℕ := A.fwdPtr + A.fwdSize

/-- Construct the loop configuration record `ConnChipCfg` from `A`. -/
def toCfg (A : ConnChipPostStarAddrs) (G0 : HGraph ℕ ℕ) (L : SBDLayout) (kB : ℕ) : ConnChipCfg where
  G0 := G0
  L := L
  cfgP := A.cfgP
  stateP := A.stateP
  nodeQ := A.nodeQ
  edgeQ := A.edgeQ
  qCap := A.qCap
  outPairP := A.outPairP
  descTableP := A.descTableP
  fwdTableP := A.fwdTableP
  reverseP := A.reverseP
  emP := A.emP
  emAP := A.emAP
  cntP := A.cntP
  seedOutP := A.seedOutP
  s := A.s
  kB := kB
  r := A.r
  m := A.m
  cArBufP := A.cArBufP
  vOutP := A.vOutP
  bdOutP := A.bdOutP
  gBdOutP := A.gBdOutP
  touchedP := A.touchedP
  mapOutP := A.mapOutP
  scratchHdrP := A.scratchHdrP
  capVG0 := A.capVG0

/-- Canonical address layout for parameters `(curP, m, s, kB, r, capN, capE)`, with the ghost
`capVG0` of the star store. -/
def mkStd (curP m s kB r capN capE capVG0 : ℕ) : ConnChipPostStarAddrs where
  curP := curP
  T := 3 * (s + 1) ^ r
  m := m
  s := s
  r := r
  capN := capN
  capE := capE
  stride := connChipSeedStride s kB r
  capVG0 := capVG0

lemma nextWorkP_eq (A : ConnChipPostStarAddrs) (kB : ℕ)
    (hT : A.T = 3 * (A.s + 1) ^ A.r) (hStr : A.stride = connChipSeedStride A.s kB A.r) :
    A.nextWorkP = A.curP + connChipPostStarSpace A.s kB A.r A.m A.capN A.capE := by
  unfold nextWorkP fwdPtr fwdSize localPtr localSize seedPtr seedSize scratchHdrP mapOutP
    touchedP gBdOutP bdOutP vOutP cArBufP seedOutP cntP emAP emP fwd0P reverseP fwdTableP
    descTableP outPairP edgeQ nodeQ qCap stateP connChipPostStarSpace
  dsimp only
  rw [← hT, ← hStr]
  have h1 : 2 * (A.T * A.r) = 2 * A.T * A.r := by ring
  wr_omega

lemma stride_pos (s kB r : ℕ) : 1 ≤ connChipSeedStride s kB r := by
  unfold connChipSeedStride connChipSeedSlotWidth; wr_omega

/-- All intermediate addresses and products fit in `w` bits when `A.nextWorkP + 2 < 2 ^ w`. -/
structure WordBounds (A : ConnChipPostStarAddrs) (w : ℕ) : Prop where
  hState : A.stateP < 2 ^ w
  hNodeQ : A.nodeQ < 2 ^ w
  hEdgeQ : A.edgeQ < 2 ^ w
  hOutPair : A.outPairP < 2 ^ w
  hDesc : A.descTableP < 2 ^ w
  hFwdT : A.fwdTableP < 2 ^ w
  hRev : A.reverseP < 2 ^ w
  hFwd0 : A.fwd0P < 2 ^ w
  hEm : A.emP < 2 ^ w
  hEmA : A.emAP + 2 < 2 ^ w
  hCnt : A.cntP < 2 ^ w
  hSeedOut : A.seedOutP < 2 ^ w
  hCAr : A.cArBufP < 2 ^ w
  hVOut : A.vOutP < 2 ^ w
  hBdOut : A.bdOutP < 2 ^ w
  hGBdOut : A.gBdOutP < 2 ^ w
  hTouched : A.touchedP < 2 ^ w
  hMapOut : A.mapOutP < 2 ^ w
  hSh : A.scratchHdrP < 2 ^ w
  hSeedP : A.seedPtr < 2 ^ w
  hLocalP : A.localPtr + 2 < 2 ^ w
  hFwdP : A.fwdPtr + 2 < 2 ^ w
  hNextW : A.nextWorkP + 2 < 2 ^ w
  hQCap : A.qCap + 2 < 2 ^ w
  hM2 : 2 * (A.m + 1) < 2 ^ w
  hTr : A.T * A.r < 2 ^ w
  h2Tr : 2 * (A.T * A.r) < 2 ^ w
  hT4m : (A.T + 4) * A.m < 2 ^ w
  hSeedSz : A.seedSize < 2 ^ w
  h50r : 50 * (A.r + 1) < 2 ^ w
  h50rT : 50 * (A.r + 1) * (A.T + 1) < 2 ^ w
  hLocalSz : A.localSize < 2 ^ w
  h2T1 : 2 * (A.T + 1) + 2 < 2 ^ w
  hFwdSz : A.fwdSize < 2 ^ w
  hStride : A.stride + 2 < 2 ^ w
  hT2 : A.T + 2 < 2 ^ w

lemma wordBounds_of_nextWorkP (A : ConnChipPostStarAddrs) {w : ℕ}
    (hm : 1 ≤ A.m) (hStr : 1 ≤ A.stride) (hNext : A.nextWorkP + 2 < 2 ^ w) :
    A.WordBounds w := by
  have h01 : A.stateP ≤ A.nodeQ := Nat.le_add_right _ _
  have h02 : A.nodeQ ≤ A.edgeQ := Nat.le_add_right _ _
  have h03 : A.edgeQ ≤ A.outPairP := Nat.le_add_right _ _
  have h04 : A.outPairP ≤ A.descTableP := Nat.le_add_right _ _
  have h05 : A.descTableP ≤ A.fwdTableP := Nat.le_add_right _ _
  have h06 : A.fwdTableP ≤ A.reverseP := Nat.le_add_right _ _
  have h07 : A.reverseP ≤ A.fwd0P := Nat.le_add_right _ _
  have h08 : A.fwd0P ≤ A.emP := Nat.le_add_right _ _
  have h09 : A.emP ≤ A.emAP := Nat.le_add_right _ _
  have h10 : A.emAP ≤ A.cntP := Nat.le_add_right _ _
  have h11 : A.cntP ≤ A.seedOutP := Nat.le_add_right _ _
  have h12 : A.seedOutP ≤ A.cArBufP := Nat.le_add_right _ _
  have h13 : A.cArBufP ≤ A.vOutP := Nat.le_add_right _ _
  have h14 : A.vOutP ≤ A.bdOutP := Nat.le_add_right _ _
  have h15 : A.bdOutP ≤ A.gBdOutP := Nat.le_add_right _ _
  have h16 : A.gBdOutP ≤ A.touchedP := Nat.le_add_right _ _
  have h17 : A.touchedP ≤ A.mapOutP := Nat.le_add_right _ _
  have h18 : A.mapOutP ≤ A.scratchHdrP := Nat.le_add_right _ _
  have h19 : A.scratchHdrP ≤ A.seedPtr := Nat.le_add_right _ _
  have h20 : A.seedPtr ≤ A.localPtr := Nat.le_add_right _ _
  have h21 : A.localPtr ≤ A.fwdPtr := Nat.le_add_right _ _
  have h22 : A.fwdPtr ≤ A.nextWorkP := Nat.le_add_right _ _
  have hQCap_le : A.qCap + 2 ≤ A.edgeQ := Nat.le_add_left _ _
  have hM2_le : 2 * (A.m + 1) ≤ A.emP := Nat.le_add_left _ _
  have hTr_le : A.T * A.r ≤ A.bdOutP := Nat.le_add_left _ _
  have h2Tr_le : 2 * (A.T * A.r) ≤ A.mapOutP := Nat.le_add_left _ _
  have hSeedSz_le : A.seedSize ≤ A.localPtr := Nat.le_add_left _ _
  have hLocalSz_le : A.localSize ≤ A.fwdPtr := Nat.le_add_left _ _
  have hFwdSz_le : A.fwdSize ≤ A.nextWorkP := Nat.le_add_left _ _
  have hT4m_le : (A.T + 4) * A.m ≤ A.seedSize := Nat.le_mul_of_pos_right _ hStr
  have hStr_le : A.stride ≤ A.seedSize :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.add_pos_right _ (by decide)) hm)
  have h50rT_le : 50 * (A.r + 1) * (A.T + 1) ≤ A.localSize := Nat.le_mul_of_pos_left _ hm
  have h50r_le : 50 * (A.r + 1) ≤ 50 * (A.r + 1) * (A.T + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2T1_le : 2 * (A.T + 1) ≤ A.fwdSize := Nat.le_mul_of_pos_left _ hm
  have hT2_le : A.T + 2 ≤ A.qCap := le_trans (Nat.le_mul_of_pos_right _ hm) (Nat.le_add_left _ _)
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

lemma staticOk_of_wordBounds (A : ConnChipPostStarAddrs) (G0 : HGraph ℕ ℕ) (L : SBDLayout)
    (kB w : ℕ) (hT : A.T = 3 * (A.s + 1) ^ A.r)
    (hStr : A.stride = connChipSeedStride A.s kB A.r)
    (hWB : A.WordBounds w)
    (hm3 : 3 ≤ A.m) (hG_edges : G0.edges.card = A.m)
    (hks : kB + 1 ≤ A.s) (hkB_le_r : kB ≤ A.r)
    (hTr_fit : 1 + 2 * A.r * (A.T + 1) + 2 < 2 ^ w)
    (hT_sum_fit : A.T + 2 * (A.T * A.r) + 2 < 2 ^ w)
    (hSize_fit : (A.r + 1) * (A.m + 1) + A.T * A.r + 2 < 2 ^ w)
    (h17 : 17 < 2 ^ w) :
    (A.toCfg G0 L kB).StaticOk w := by
  have hCT : (A.toCfg G0 L kB).T = A.T := hT.symm
  have h2Tr : 2 * A.T * A.r = 2 * (A.T * A.r) := by ring
  refine
    { hm := hm3
      hG_edges := hG_edges
      hks := hks
      hkB_le_r := hkB_le_r
      hqCap := by change A.m + (3 * (A.s + 1) ^ A.r + 2) * A.m ≤ A.qCap; rw [← hT]; exact le_rfl
      hcfgAddr := hWB.hState
      hstateAddr := hWB.hNodeQ
      houtPairAddr := hWB.hDesc
      hseedOutAddr := hWB.hCAr
      hscratchHdrAddr := hWB.hSeedP
      hcntAddr := hWB.hSeedOut
      hemAddr := lt_of_le_of_lt (Nat.le_add_right _ 2) hWB.hEmA
      hemAAddr := hWB.hCnt
      hcArAddr := by change A.cArBufP + (A.toCfg G0 L kB).T < 2 ^ w; rw [hCT]; exact hWB.hVOut
      hvOutAddr := by change A.vOutP + (A.toCfg G0 L kB).T * A.r < 2 ^ w; rw [hCT]; exact hWB.hBdOut
      hbdOutAddr := by change A.bdOutP + (A.toCfg G0 L kB).T * A.r < 2 ^ w; rw [hCT]; exact hWB.hGBdOut
      hgBdOutAddr := by change A.gBdOutP + (A.toCfg G0 L kB).T * A.r < 2 ^ w; rw [hCT]; exact hWB.hTouched
      htouchedAddr := by
        change A.touchedP + 2 * (A.toCfg G0 L kB).T * A.r < 2 ^ w
        rw [hCT, h2Tr]; exact hWB.hMapOut
      hmapOutAddr := by change A.mapOutP + (A.toCfg G0 L kB).T < 2 ^ w; rw [hCT]; exact hWB.hSh
      hW_fit := by change connChipSeedStride A.s kB A.r + 2 < 2 ^ w; rw [← hStr]; exact hWB.hStride
      hT_fit := by rw [hCT]; exact hWB.h2T1
      hTr_fit := by change 1 + 2 * A.r * ((A.toCfg G0 L kB).T + 1) + 2 < 2 ^ w; rw [hCT]; exact hTr_fit
      hT_sum_fit := by change (A.toCfg G0 L kB).T + 2 * ((A.toCfg G0 L kB).T * A.r) + 2 < 2 ^ w; rw [hCT]; exact hT_sum_fit
      hSize_fit := by change (A.r + 1) * (A.m + 1) + (A.toCfg G0 L kB).T * A.r + 2 < 2 ^ w; rw [hCT]; exact hSize_fit
      h17 := h17 }

end ConnChipPostStarAddrs

/-- Opaque box holding the post-`fwd0P` tail buffers of `ConnChipCfg.stateAssn`. -/
def postStarTailAssn (C : ConnChipCfg) (seedPtr seedRem localPtr localRem fwdPtr fwdRem : ℕ) : Assn :=
  Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
  Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
  Assn.list C.cntP (List.replicate (C.s + 2) 0) *
  (C.seedOutP ↦ 0) * (C.seedOutP + 1 ↦ 0) *
  Assn.tank seedPtr seedRem *
  Assn.tank localPtr localRem *
  Assn.tank fwdPtr fwdRem *
  Assn.list C.cArBufP (List.replicate C.T 0) *
  Assn.list C.vOutP (List.replicate (C.T * C.r) 0) *
  Assn.list C.bdOutP (List.replicate (C.T * C.r) 0) *
  Assn.list C.gBdOutP (List.replicate (C.T * C.r) 0) *
  Assn.list C.touchedP (List.replicate (2 * C.T * C.r) 0) *
  Assn.list C.mapOutP (List.replicate C.T 0) *
  (C.scratchHdrP ↦ 0) * (C.scratchHdrP + 1 ↦ 0) *
  (C.scratchHdrP + 2 ↦ 0) * (C.scratchHdrP + 3 ↦ 0) *
  (C.scratchHdrP + 4 ↦ 0) * (C.scratchHdrP + 5 ↦ 0)

/-- Carve all tail buffers starting at `C.emP` from one contiguous tank. -/
lemma carvePostStarTail (C : ConnChipCfg) (seedPtr seedRem localPtr localRem fwdPtr fwdRem rem : ℕ)
    (h1 : C.emAP = C.emP + 2 * (C.m + 1))
    (h2 : C.cntP = C.emAP + 2 * (C.m + 1))
    (h3 : C.seedOutP = C.cntP + (C.s + 2))
    (h4 : C.cArBufP = C.seedOutP + 2)
    (h5 : C.vOutP = C.cArBufP + C.T)
    (h6 : C.bdOutP = C.vOutP + C.T * C.r)
    (h7 : C.gBdOutP = C.bdOutP + C.T * C.r)
    (h8 : C.touchedP = C.gBdOutP + C.T * C.r)
    (h9 : C.mapOutP = C.touchedP + 2 * C.T * C.r)
    (h10 : C.scratchHdrP = C.mapOutP + C.T)
    (h11 : seedPtr = C.scratchHdrP + 6)
    (h12 : localPtr = seedPtr + seedRem)
    (h13 : fwdPtr = localPtr + localRem) :
    Assn.tank C.emP (2 * (C.m + 1) + 2 * (C.m + 1) + (C.s + 2) + 2 +
        C.T + C.T * C.r + C.T * C.r + C.T * C.r + 2 * C.T * C.r + C.T + 6 +
        seedRem + localRem + fwdRem + rem) ≤
      postStarTailAssn C seedPtr seedRem localPtr localRem fwdPtr fwdRem *
      Assn.tank (fwdPtr + fwdRem) rem * Assn.gc := by
  have stepL : ∀ (p n rest : ℕ), Assn.tank p (n + rest) ≤
      Assn.list p (List.replicate n 0) * Assn.tank (p + n) rest * Assn.gc := tank_split_list
  let r14 := fwdRem + rem
  let r13 := localRem + r14
  let r12 := seedRem + r13
  let r11 := 6 + r12
  let r10 := C.T + r11
  let r9 := 2 * C.T * C.r + r10
  let r8 := C.T * C.r + r9
  let r7 := C.T * C.r + r8
  let r6 := C.T * C.r + r7
  let r5 := C.T + r6
  let r4 := 2 + r5
  let r3 := (C.s + 2) + r4
  let r2 := 2 * (C.m + 1) + r3
  have hlen : 2 * (C.m + 1) + 2 * (C.m + 1) + (C.s + 2) + 2 +
      C.T + C.T * C.r + C.T * C.r + C.T * C.r + 2 * C.T * C.r + C.T + 6 +
      seedRem + localRem + fwdRem + rem = 2 * (C.m + 1) + r2 := by
    dsimp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]; wr_omega
  rw [hlen]
  have g1 := stepL C.emP (2 * (C.m + 1)) r2
  have g2 := stepL C.emAP (2 * (C.m + 1)) r3
  have g3 := stepL C.cntP (C.s + 2) r4
  have g4 := tank_split_2 C.seedOutP r5
  have g5 := stepL C.cArBufP C.T r6
  have g6 := stepL C.vOutP (C.T * C.r) r7
  have g7 := stepL C.bdOutP (C.T * C.r) r8
  have g8 := stepL C.gBdOutP (C.T * C.r) r9
  have g9 := stepL C.touchedP (2 * C.T * C.r) r10
  have g10 := stepL C.mapOutP C.T r11
  have g11 := tank_split_6 C.scratchHdrP r12
  have g12 : Assn.tank seedPtr r12 = Assn.tank seedPtr seedRem * Assn.tank localPtr r13 := by
    rw [h12]; exact tank_split_add seedPtr seedRem r13
  have g13 : Assn.tank localPtr r13 = Assn.tank localPtr localRem * Assn.tank fwdPtr r14 := by
    rw [h13]; exact tank_split_add localPtr localRem r14
  have g14 : Assn.tank fwdPtr r14 = Assn.tank fwdPtr fwdRem * Assn.tank (fwdPtr + fwdRem) rem :=
    tank_split_add fwdPtr fwdRem rem
  rw [← h1] at g1; rw [← h2] at g2; rw [← h3] at g3; rw [← h4] at g4
  rw [← h5] at g5; rw [← h6] at g6; rw [← h7] at g7; rw [← h8] at g8
  rw [← h9] at g9; rw [← h10] at g10; rw [← h11] at g11
  have chain : ∀ {A B C1 D : Assn}, A ≤ B * C1 * Assn.gc → C1 ≤ D * Assn.gc → A ≤ B * D * Assn.gc := by
    intro A B C1 D hA hC
    calc A ≤ B * C1 * Assn.gc := hA
      _ ≤ B * (D * Assn.gc) * Assn.gc := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hC) le_rfl
      _ = B * D * Assn.gc := by rw [mul_assoc, mul_assoc, Assn.gc_mul_gc, ← mul_assoc]
  have h123 : Assn.tank seedPtr r12 ≤
      (Assn.tank seedPtr seedRem * Assn.tank localPtr localRem * Assn.tank fwdPtr fwdRem *
        Assn.tank (fwdPtr + fwdRem) rem) * Assn.gc := by
    rw [g12, g13, g14]
    calc _ = (Assn.tank seedPtr seedRem * Assn.tank localPtr localRem * Assn.tank fwdPtr fwdRem *
              Assn.tank (fwdPtr + fwdRem) rem) * 1 := by simp [mul_assoc]
      _ ≤ _ := Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc
  have hA := chain g11 h123
  have hB := chain g10 hA
  have hC := chain g9 hB
  have hD := chain g8 hC
  have hE := chain g7 hD
  have hF := chain g6 hE
  have hG := chain g5 hF
  have hH := chain g4 hG
  have hI := chain g3 hH
  have hJ := chain g2 hI
  have hK := chain g1 hJ
  refine le_trans hK (Assn.mul_le_mul_of_le ?_ le_rfl)
  unfold postStarTailAssn
  let s1 := Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
    Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
    Assn.list C.cntP (List.replicate (C.s + 2) 0) *
    (C.seedOutP ↦ 0) * (C.seedOutP + 1 ↦ 0)
  let s2 := Assn.list C.cArBufP (List.replicate C.T 0) *
    Assn.list C.vOutP (List.replicate (C.T * C.r) 0) *
    Assn.list C.bdOutP (List.replicate (C.T * C.r) 0) *
    Assn.list C.gBdOutP (List.replicate (C.T * C.r) 0) *
    Assn.list C.touchedP (List.replicate (2 * C.T * C.r) 0) *
    Assn.list C.mapOutP (List.replicate C.T 0) *
    (C.scratchHdrP ↦ 0) * (C.scratchHdrP + 1 ↦ 0) *
    (C.scratchHdrP + 2 ↦ 0) * (C.scratchHdrP + 3 ↦ 0) *
    (C.scratchHdrP + 4 ↦ 0) * (C.scratchHdrP + 5 ↦ 0)
  let s3 := Assn.tank seedPtr seedRem * Assn.tank localPtr localRem * Assn.tank fwdPtr fwdRem
  have hL :
      Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
      (Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
      (Assn.list C.cntP (List.replicate (C.s + 2) 0) *
      ((C.seedOutP ↦ 0) * (C.seedOutP + 1 ↦ 0) *
      (Assn.list C.cArBufP (List.replicate C.T 0) *
      (Assn.list C.vOutP (List.replicate (C.T * C.r) 0) *
      (Assn.list C.bdOutP (List.replicate (C.T * C.r) 0) *
      (Assn.list C.gBdOutP (List.replicate (C.T * C.r) 0) *
      (Assn.list C.touchedP (List.replicate (2 * C.T * C.r) 0) *
      (Assn.list C.mapOutP (List.replicate C.T 0) *
      ((C.scratchHdrP ↦ 0) * (C.scratchHdrP + 1 ↦ 0) *
       (C.scratchHdrP + 2 ↦ 0) * (C.scratchHdrP + 3 ↦ 0) *
       (C.scratchHdrP + 4 ↦ 0) * (C.scratchHdrP + 5 ↦ 0) *
      (Assn.tank seedPtr seedRem * Assn.tank localPtr localRem * Assn.tank fwdPtr fwdRem *
       Assn.tank (fwdPtr + fwdRem) rem))))))))))) =
      s1 * s2 * s3 * Assn.tank (fwdPtr + fwdRem) rem := by
    dsimp only [s1, s2, s3]; simp only [mul_assoc]
  have hR :
      Assn.list C.emP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.emAP (List.replicate (2 * (C.m + 1)) 0) *
      Assn.list C.cntP (List.replicate (C.s + 2) 0) *
      (C.seedOutP ↦ 0) * (C.seedOutP + 1 ↦ 0) *
      Assn.tank seedPtr seedRem * Assn.tank localPtr localRem * Assn.tank fwdPtr fwdRem *
      Assn.list C.cArBufP (List.replicate C.T 0) *
      Assn.list C.vOutP (List.replicate (C.T * C.r) 0) *
      Assn.list C.bdOutP (List.replicate (C.T * C.r) 0) *
      Assn.list C.gBdOutP (List.replicate (C.T * C.r) 0) *
      Assn.list C.touchedP (List.replicate (2 * C.T * C.r) 0) *
      Assn.list C.mapOutP (List.replicate C.T 0) *
      (C.scratchHdrP ↦ 0) * (C.scratchHdrP + 1 ↦ 0) *
      (C.scratchHdrP + 2 ↦ 0) * (C.scratchHdrP + 3 ↦ 0) *
      (C.scratchHdrP + 4 ↦ 0) * (C.scratchHdrP + 5 ↦ 0) *
      Assn.tank (fwdPtr + fwdRem) rem =
      s1 * s3 * s2 * Assn.tank (fwdPtr + fwdRem) rem := by
    dsimp only [s1, s2, s3]; simp only [mul_assoc]
  rw [hL, hR]
  exact le_of_eq (by ac_rfl)

/-- Opaque box holding all post-`edgeQ` carved buffers from `outPairP` through `nextWorkP + rem`. -/
def postStarRestBox (A : ConnChipPostStarAddrs) (G0 : HGraph ℕ ℕ) (L : SBDLayout)
    (kB rem : ℕ) : Assn :=
  (A.outPairP ↦ 0) * (A.outPairP + 1 ↦ 0) *
  Assn.list A.descTableP (List.replicate A.capN 0) *
  Assn.list A.fwdTableP (List.replicate A.capN 0) *
  Assn.list A.reverseP (List.replicate A.capE 0) *
  Assn.list A.fwd0P (List.replicate (2 * (A.m + 1)) 0) *
  postStarTailAssn (A.toCfg G0 L kB) A.seedPtr A.seedSize A.localPtr A.localSize A.fwdPtr A.fwdSize *
  Assn.tank A.nextWorkP rem

/-- Carve the entire post-star tank at `A.curP` in one lemma into `cfgP`, `stateP`, the two queue
tanks, and the opaque `postStarRestBox`. -/
lemma ConnChipPostStarAddrs.carve_all (A : ConnChipPostStarAddrs) (G0 : HGraph ℕ ℕ)
    (L : SBDLayout) (kB rem : ℕ)
    (hT : A.T = 3 * (A.s + 1) ^ A.r) (hStr : A.stride = connChipSeedStride A.s kB A.r) :
    Assn.tank A.curP (connChipPostStarSpace A.s kB A.r A.m A.capN A.capE + rem) ≤
      Assn.list A.cfgP (List.replicate 25 0) *
      Assn.list A.stateP (List.replicate 3 0) *
      Assn.tank A.nodeQ (A.qCap + 2) *
      Assn.tank A.edgeQ (A.qCap + 2) *
      postStarRestBox A G0 L kB rem * Assn.gc := by
  let C := A.toCfg G0 L kB
  have hCT : C.T = A.T := hT.symm
  let tailLen := 2 * (C.m + 1) + 2 * (C.m + 1) + (C.s + 2) + 2 +
    C.T + C.T * C.r + C.T * C.r + C.T * C.r + 2 * C.T * C.r + C.T + 6 +
    A.seedSize + A.localSize + A.fwdSize + rem
  let r7 := 2 * (A.m + 1) + tailLen
  let r6 := A.capE + r7
  let r5 := A.capN + r6
  let r4 := A.capN + r5
  let r3 := 2 + r4
  let r2 := (A.qCap + 2) + r3
  let r1 := (A.qCap + 2) + r2
  let r0 := 3 + r1
  have hLenEq : connChipPostStarSpace A.s kB A.r A.m A.capN A.capE + rem = 25 + r0 := by
    unfold connChipPostStarSpace
    dsimp only [r0, r1, r2, r3, r4, r5, r6, r7, tailLen, C, ConnChipPostStarAddrs.toCfg,
      ConnChipPostStarAddrs.qCap, ConnChipPostStarAddrs.seedSize,
      ConnChipPostStarAddrs.localSize, ConnChipPostStarAddrs.fwdSize, ConnChipCfg.T]
    rw [← hT, ← hStr]; wr_omega
  rw [hLenEq]
  have chain : ∀ {P Q S T : Assn}, P ≤ Q * S * Assn.gc → S ≤ T * Assn.gc → P ≤ Q * T * Assn.gc := by
    intro P Q S T hP hS
    calc P ≤ Q * S * Assn.gc := hP
      _ ≤ Q * (T * Assn.gc) * Assn.gc := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hS) le_rfl
      _ = Q * T * Assn.gc := by rw [mul_assoc, mul_assoc, Assn.gc_mul_gc, ← mul_assoc]
  have g0 := tank_split_list A.cfgP 25 r0
  have g1 := tank_split_list A.stateP 3 r1
  have g2 : Assn.tank A.nodeQ r1 ≤ Assn.tank A.nodeQ (A.qCap + 2) * Assn.tank A.edgeQ r2 * Assn.gc := by
    rw [tank_split_add A.nodeQ (A.qCap + 2) r2]
    exact le_trans (le_of_eq (mul_one _).symm) (Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc)
  have g3 : Assn.tank A.edgeQ r2 ≤ Assn.tank A.edgeQ (A.qCap + 2) * Assn.tank A.outPairP r3 * Assn.gc := by
    rw [tank_split_add A.edgeQ (A.qCap + 2) r3]
    exact le_trans (le_of_eq (mul_one _).symm) (Assn.mul_le_mul_of_le le_rfl Assn.one_le_gc)
  have g4 := tank_split_2 A.outPairP r4
  have g5 := tank_split_list A.descTableP A.capN r5
  have g6 := tank_split_list A.fwdTableP A.capN r6
  have g7 := tank_split_list A.reverseP A.capE r7
  have g8 := tank_split_list A.fwd0P (2 * (A.m + 1)) tailLen
  have g9 : Assn.tank A.emP tailLen ≤
      postStarTailAssn C A.seedPtr A.seedSize A.localPtr A.localSize A.fwdPtr A.fwdSize *
      Assn.tank A.nextWorkP rem * Assn.gc :=
    carvePostStarTail C A.seedPtr A.seedSize A.localPtr A.localSize A.fwdPtr A.fwdSize rem
      rfl rfl rfl rfl (by change A.vOutP = A.cArBufP + C.T; rw [hCT]; rfl)
      (by change A.bdOutP = A.vOutP + C.T * A.r; rw [hCT]; rfl)
      (by change A.gBdOutP = A.bdOutP + C.T * A.r; rw [hCT]; rfl)
      (by change A.touchedP = A.gBdOutP + C.T * A.r; rw [hCT]; rfl)
      (by change A.mapOutP = A.touchedP + 2 * C.T * A.r; rw [hCT]; unfold mapOutP; congr 1; ring)
      (by change A.scratchHdrP = A.mapOutP + C.T; rw [hCT]; rfl)
      rfl rfl rfl
  have h89 := chain g8 g9
  have h79 := chain g7 h89
  have h69 := chain g6 h79
  have h59 := chain g5 h69
  have h49 := chain g4 h59
  have h39 := chain g3 h49
  have h29 := chain g2 h39
  have h19 := chain g1 h29
  have h09 := chain g0 h19
  refine le_trans h09 (Assn.mul_le_mul_of_le ?_ le_rfl)
  unfold postStarRestBox
  exact le_of_eq (by dsimp only [C]; simp only [mul_assoc])

/-! ## `connChipPostLayoutA`, `connChipPostLayoutB`, and `connChipPostLayout` -/

/-- Part A of post-star layout: allocate the two empty queues, compute `outPairP..cArBufP`,
write `cfgP[0..10]`, and return `cArBufP`. -/
wram_def connChipPostLayoutA (qNewP : ℕ)
    (starH, curP, geomP, m, s, kB, r, capN, capE) {
  T := mem[geomP]
  qCap := m + (T + 2) * m
  nodeQ := curP + 28
  edgeQ := qNewP(nodeQ, qCap)
  outPairP := qNewP(edgeQ, qCap)
  p := outPairP + 2
  mem[curP] := starH
  mem[curP + 1] := nodeQ
  mem[curP + 2] := edgeQ
  mem[curP + 3] := outPairP
  mem[curP + 4] := p
  p := p + capN
  mem[curP + 5] := p
  p := p + capN
  mem[curP + 6] := p
  p := p + capE
  m2 := 2 * (m + 1)
  p := p + m2
  mem[curP + 7] := p
  p := p + m2
  mem[curP + 8] := p
  p := p + m2
  mem[curP + 9] := p
  p := p + (s + 2)
  mem[curP + 10] := p
  return p + 2
}

/-- Part B of post-star layout: read `geomP[0..4]`, write `cfgP[11..24]` and `stateP[0..2]`,
and return `nextWorkP`. -/
wram_def connChipPostLayoutB (curP, cArBufP, geomP, m, s, kB, r) {
  T := mem[geomP]
  v := mem[geomP + 1]
  mem[curP + 11] := v
  v := mem[geomP + 2]
  mem[curP + 12] := v
  v := mem[geomP + 3]
  mem[curP + 13] := v
  stride := mem[geomP + 4]
  mem[curP + 14] := stride
  mem[curP + 15] := s
  mem[curP + 16] := kB
  mem[curP + 17] := r
  mem[curP + 18] := cArBufP
  Tr := T * r
  p := cArBufP + T
  mem[curP + 19] := p
  p := p + Tr
  mem[curP + 20] := p
  p := p + Tr
  mem[curP + 21] := p
  p := p + Tr
  mem[curP + 22] := p
  p := p + 2 * Tr
  mem[curP + 23] := p
  p := p + T
  mem[curP + 24] := p
  p := p + 6
  mem[curP + 25] := p
  sz := (T + 4) * m * stride
  p := p + sz
  mem[curP + 26] := p
  sz := m * (50 * (r + 1) * (T + 1))
  p := p + sz
  mem[curP + 27] := p
  sz := m * (2 * (T + 1))
  return p + sz
}

/-- Combined post-star layout procedure: calls `partAP` then `partBP` and returns `nextWorkP`. -/
wram_def connChipPostLayout (partAP partBP : ℕ)
    (starH, curP, geomP, m, s, kB, r, capN, capE) {
  cArBufP := partAP(starH, curP, geomP, m, s, kB, r, capN, capE)
  nextWorkP := partBP(curP, cArBufP, geomP, m, s, kB, r)
  return nextWorkP
}

private lemma list_11_open (p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ) :
    Assn.list p [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] =
      (p ↦ a0) * (p + 1 ↦ a1) * (p + 2 ↦ a2) * (p + 3 ↦ a3) * (p + 4 ↦ a4) *
      (p + 5 ↦ a5) * (p + 6 ↦ a6) * (p + 7 ↦ a7) * (p + 8 ↦ a8) * (p + 9 ↦ a9) *
      (p + 10 ↦ a10) := by
  simp only [Assn.list, mul_one, mul_assoc]

private lemma list_14_open (p a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℕ) :
    Assn.list p [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] =
      (p ↦ a0) * (p + 1 ↦ a1) * (p + 2 ↦ a2) * (p + 3 ↦ a3) * (p + 4 ↦ a4) *
      (p + 5 ↦ a5) * (p + 6 ↦ a6) * (p + 7 ↦ a7) * (p + 8 ↦ a8) * (p + 9 ↦ a9) *
      (p + 10 ↦ a10) * (p + 11 ↦ a11) * (p + 12 ↦ a12) * (p + 13 ↦ a13) := by
  simp only [Assn.list, mul_one, mul_assoc]

private lemma list_25_split_11_14 (p : ℕ) :
    Assn.list p (List.replicate 25 0) =
      Assn.list p [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] *
      Assn.list (p + 11) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  have h : List.replicate 25 0 =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
  rw [h, Assn.list_append]; rfl

private lemma cfgList_join_11_14 (C : ConnChipCfg) :
    Assn.list C.cfgP [C.L.descP, C.nodeQ, C.edgeQ, C.outPairP, C.descTableP, C.fwdTableP,
        C.reverseP, C.emP, C.emAP, C.cntP, C.seedOutP] *
      Assn.list (C.cfgP + 11) [connChipSeedSlotWidth C.s C.kB C.r, connChipSeedOutLen C.s C.kB C.r,
        connChipSeedWorkW C.s C.kB C.r, connChipSeedStride C.s C.kB C.r,
        C.s, C.kB, C.r, C.cArBufP, C.vOutP, C.bdOutP, C.gBdOutP, C.touchedP,
        C.mapOutP, C.scratchHdrP] =
      Assn.list C.cfgP C.cfgList :=
  (Assn.list_append C.cfgP [C.L.descP, C.nodeQ, C.edgeQ, C.outPairP, C.descTableP, C.fwdTableP,
      C.reverseP, C.emP, C.emAP, C.cntP, C.seedOutP]
    [connChipSeedSlotWidth C.s C.kB C.r, connChipSeedOutLen C.s C.kB C.r,
      connChipSeedWorkW C.s C.kB C.r, connChipSeedStride C.s C.kB C.r,
      C.s, C.kB, C.r, C.cArBufP, C.vOutP, C.bdOutP, C.gBdOutP, C.touchedP,
      C.mapOutP, C.scratchHdrP]).symm

/-- Input bundle for `connChipPostLayoutSpec` (and parts A and B). -/
structure ConnChipPostLayoutIn where
  G0 : HGraph ℕ ℕ
  L : SBDLayout
  A : ConnChipPostStarAddrs
  kB : ℕ
  rem : ℕ

def connChipPostLayoutASpec (w : ℕ) : Spec (SBDLayout × ConnChipPostStarAddrs × ℕ) where
  pre := fun (L, A, kB) args => ⨆ (geomP : ℕ),
    ⌜args = [L.descP, A.curP, geomP, A.m, A.s, kB, A.r, A.capN, A.capE] ∧
      A.WordBounds w ∧ geomP + 5 < 2 ^ w⌝ *
    (geomP ↦ A.T) *
    Assn.list A.cfgP [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] *
    Assn.tank A.nodeQ (A.qCap + 2) *
    Assn.tank A.edgeQ (A.qCap + 2)
  post := fun (L, A, kB) args res => ⨆ (geomP : ℕ),
    ⌜args = [L.descP, A.curP, geomP, A.m, A.s, kB, A.r, A.capN, A.capE] ∧
      res = A.cArBufP⌝ *
    (geomP ↦ A.T) *
    Assn.list A.cfgP [L.descP, A.nodeQ, A.edgeQ, A.outPairP, A.descTableP, A.fwdTableP,
      A.reverseP, A.emP, A.emAP, A.cntP, A.seedOutP] *
    Assn.queue A.nodeQ A.qCap 0 [] *
    Assn.queue A.edgeQ A.qCap 0 []

theorem connChipPostLayoutA_meets {w : ℕ} {prog : Program} {f qNewP : ℕ}
    (hp : prog.procs[f]? = some (connChipPostLayoutA qNewP))
    (hqNew : Meets w prog qNewP ((queueNewSpec w).withCost fun _ _ => 10)) :
    Meets w prog f ((connChipPostLayoutASpec w).withCost fun _ _ => 220) := by
  sep_enter ⟨L, A, kB⟩ with hWB hGeomW
  have hbT2 : A.T + 2 < 2 ^ w := hWB.hT2
  have hbQCap : A.m + (A.T + 2) * A.m + 2 < 2 ^ w := hWB.hQCap
  have hbNodeQ : A.curP + 28 < 2 ^ w := hWB.hNodeQ
  have hbEdgeQ : A.nodeQ + (A.qCap + 2) < 2 ^ w := hWB.hEdgeQ
  have hbOutPair : A.edgeQ + (A.qCap + 2) < 2 ^ w := hWB.hOutPair
  have hbDesc : A.outPairP + 2 < 2 ^ w := hWB.hDesc
  have hbFwdT : A.descTableP + A.capN < 2 ^ w := hWB.hFwdT
  have hbRev : A.fwdTableP + A.capN < 2 ^ w := hWB.hRev
  have hbFwd0 : A.reverseP + A.capE < 2 ^ w := hWB.hFwd0
  have hbM2 : 2 * (A.m + 1) < 2 ^ w := hWB.hM2
  have hbEm : A.fwd0P + 2 * (A.m + 1) < 2 ^ w := hWB.hEm
  have hbEmA : A.emP + 2 * (A.m + 1) < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ 2) hWB.hEmA
  have hbCnt : A.emAP + 2 * (A.m + 1) < 2 ^ w := hWB.hCnt
  have hbSeedOut : A.cntP + (A.s + 2) < 2 ^ w := hWB.hSeedOut
  have hbCAr : A.seedOutP + 2 < 2 ^ w := hWB.hCAr
  clear hWB
  sep_apply list_11_open A.cfgP 0 0 0 0 0 0 0 0 0 0 0
  sep_step; sep_step; sep_step
  have hQCapEq : qCap = A.qCap := hqCap; subst hQCapEq
  have hNodeQEq : nodeQ = A.nodeQ := by rw [hnodeQ]; unfold ConnChipPostStarAddrs.nodeQ ConnChipPostStarAddrs.stateP; wr_omega
  subst hNodeQEq
  sep_step from (A.qCap, 0)
  sep_apply (Assn.noDebt_tank (A.nodeQ + A.qCap + 2) 0).le_gc
  have hEdgeQEq : edgeQ = A.edgeQ := by rw [hedgeQ]; unfold ConnChipPostStarAddrs.edgeQ; wr_omega
  subst hEdgeQEq
  sep_step from (A.qCap, 0)
  sep_apply (Assn.noDebt_tank (A.edgeQ + A.qCap + 2) 0).le_gc
  have hOutPairEq : outPairP = A.outPairP := by rw [houtPairP]; unfold ConnChipPostStarAddrs.outPairP; wr_omega
  subst hOutPairEq
  sep_step; change p = A.descTableP at hp_1; rcases hp_1 with rfl
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; change p = A.fwdTableP at hp_1; rcases hp_1 with rfl
  sep_step
  sep_step; change p = A.reverseP at hp_1; rcases hp_1 with rfl
  sep_step
  sep_step; change p = A.fwd0P at hp_1; rcases hp_1 with rfl
  sep_step; rcases hm2 with rfl
  sep_step; change p = A.emP at hp_1; rcases hp_1 with rfl
  sep_step
  sep_step; change p = A.emAP at hp_1; rcases hp_1 with rfl
  sep_step
  sep_step; change p = A.cntP at hp_1; rcases hp_1 with rfl
  sep_step
  sep_step; change p = A.seedOutP at hp_1; rcases hp_1 with rfl
  sep_step
  sep_apply (list_11_open A.cfgP L.descP A.nodeQ A.edgeQ A.outPairP A.descTableP A.fwdTableP
    A.reverseP A.emP A.emAP A.cntP A.seedOutP).symm
  sep_run

def connChipPostLayoutBSpec (w : ℕ) : Spec (ConnChipPostStarAddrs × ℕ) where
  pre := fun (A, kB) args => ⨆ (geomP : ℕ),
    ⌜args = [A.curP, A.cArBufP, geomP, A.m, A.s, kB, A.r] ∧
      A.stride = connChipSeedStride A.s kB A.r ∧
      A.WordBounds w ∧ geomP + 5 < 2 ^ w⌝ *
    (geomP ↦ A.T) *
    (geomP + 1 ↦ connChipSeedSlotWidth A.s kB A.r) *
    (geomP + 2 ↦ connChipSeedOutLen A.s kB A.r) *
    (geomP + 3 ↦ connChipSeedWorkW A.s kB A.r) *
    (geomP + 4 ↦ A.stride) *
    Assn.list (A.cfgP + 11) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] *
    Assn.list A.stateP [0, 0, 0]
  post := fun (A, kB) args res => ⨆ (geomP : ℕ),
    ⌜args = [A.curP, A.cArBufP, geomP, A.m, A.s, kB, A.r] ∧
      res = A.nextWorkP⌝ *
    Assn.list (A.cfgP + 11) [connChipSeedSlotWidth A.s kB A.r, connChipSeedOutLen A.s kB A.r,
      connChipSeedWorkW A.s kB A.r, connChipSeedStride A.s kB A.r,
      A.s, kB, A.r, A.cArBufP, A.vOutP, A.bdOutP, A.gBdOutP, A.touchedP,
      A.mapOutP, A.scratchHdrP] *
    Assn.list A.stateP [A.seedPtr, A.localPtr, A.fwdPtr]

theorem connChipPostLayoutB_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipPostLayoutB) :
    Meets w prog f ((connChipPostLayoutBSpec w).withCost fun _ _ => 240) := by
  sep_enter ⟨A, kB⟩ with hStrEq hWB hGeomW
  have hbNodeQ : A.curP + 28 < 2 ^ w := hWB.hNodeQ
  have hbTr : A.T * A.r < 2 ^ w := hWB.hTr
  have hbVOut : A.cArBufP + A.T < 2 ^ w := hWB.hVOut
  have hbBdOut : A.vOutP + A.T * A.r < 2 ^ w := hWB.hBdOut
  have hbGBdOut : A.bdOutP + A.T * A.r < 2 ^ w := hWB.hGBdOut
  have hbTouched : A.gBdOutP + A.T * A.r < 2 ^ w := hWB.hTouched
  have hb2Tr : 2 * (A.T * A.r) < 2 ^ w := hWB.h2Tr
  have hbMapOut : A.touchedP + 2 * (A.T * A.r) < 2 ^ w := hWB.hMapOut
  have hbSh : A.mapOutP + A.T < 2 ^ w := hWB.hSh
  have hbSeedP : A.scratchHdrP + 6 < 2 ^ w := hWB.hSeedP
  have hbT4m : (A.T + 4) * A.m < 2 ^ w := hWB.hT4m
  have hbSeedSz : (A.T + 4) * A.m * A.stride < 2 ^ w := hWB.hSeedSz
  have hbLocalP : A.seedPtr + A.seedSize < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ 2) hWB.hLocalP
  have hb50r : 50 * (A.r + 1) < 2 ^ w := hWB.h50r
  have hb50rT : 50 * (A.r + 1) * (A.T + 1) < 2 ^ w := hWB.h50rT
  have hbLocalSz : A.m * (50 * (A.r + 1) * (A.T + 1)) < 2 ^ w := hWB.hLocalSz
  have hbFwdP : A.localPtr + A.localSize < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ 2) hWB.hFwdP
  have hb2T1 : 2 * (A.T + 1) < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ 2) hWB.h2T1
  have hbFwdSz : A.m * (2 * (A.T + 1)) < 2 ^ w := hWB.hFwdSz
  have hbNextW : A.fwdPtr + A.fwdSize < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ 2) hWB.hNextW
  clear hWB
  sep_apply list_14_open (A.cfgP + 11) 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  sep_apply list_3_open A.stateP 0 0 0
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (Assn.noDebt_pointsTo geomP A.T).le_gc
  sep_apply (Assn.noDebt_pointsTo (geomP + 1) (connChipSeedSlotWidth A.s kB A.r)).le_gc
  sep_apply (Assn.noDebt_pointsTo (geomP + 2) (connChipSeedOutLen A.s kB A.r)).le_gc
  sep_apply (Assn.noDebt_pointsTo (geomP + 3) (connChipSeedWorkW A.s kB A.r)).le_gc
  sep_apply (Assn.noDebt_pointsTo (geomP + 4) A.stride).le_gc
  sep_step; sep_step; sep_step; sep_step
  sep_step -- Tr := T * r
  rcases hTr with rfl
  sep_step -- p := cArBufP + T
  change p = A.vOutP at hp_1; rcases hp_1 with rfl
  sep_step -- mem[curP + 19] := p
  sep_step -- p := p + Tr
  change p = A.bdOutP at hp_1; rcases hp_1 with rfl
  sep_step -- mem[curP + 20] := p
  sep_step -- p := p + Tr
  change p = A.gBdOutP at hp_1; rcases hp_1 with rfl
  sep_step -- mem[curP + 21] := p
  sep_step -- p := p + Tr
  change p = A.touchedP at hp_1; rcases hp_1 with rfl
  sep_step -- mem[curP + 22] := p
  sep_step -- p := p + 2 * Tr
  change p = A.mapOutP at hp_1; rcases hp_1 with rfl
  sep_step -- mem[curP + 23] := p
  sep_step -- p := p + T
  change p = A.scratchHdrP at hp_1; rcases hp_1 with rfl
  sep_step -- mem[curP + 24] := p
  sep_step -- p := p + 6
  change p = A.seedPtr at hp_1; rcases hp_1 with rfl
  sep_step -- mem[curP + 25] := p
  sep_step -- sz := (T + 4) * m * stride
  change sz = A.seedSize at hsz; rcases hsz with rfl
  sep_step -- p := p + sz
  change p = A.localPtr at hp_1; rcases hp_1 with rfl
  sep_step -- mem[curP + 26] := p
  sep_step -- sz := m * (50 * (r + 1) * (T + 1))
  change sz = A.localSize at hsz; rcases hsz with rfl
  sep_step -- p := p + sz
  change p = A.fwdPtr at hp_1; rcases hp_1 with rfl
  sep_step -- mem[curP + 27] := p
  sep_step -- sz := m * (2 * (T + 1))
  change sz = A.fwdSize at hsz; rcases hsz with rfl
  rcases hv with rfl; rcases hv_1 with rfl; rcases hv_2 with rfl
  rw [hStrEq] at *
  sep_apply (list_14_open (A.cfgP + 11) (connChipSeedSlotWidth A.s kB A.r)
    (connChipSeedOutLen A.s kB A.r) (connChipSeedWorkW A.s kB A.r)
    (connChipSeedStride A.s kB A.r) A.s kB A.r A.cArBufP A.vOutP A.bdOutP A.gBdOutP
    A.touchedP A.mapOutP A.scratchHdrP).symm
  sep_apply (list_3_open A.stateP A.seedPtr A.localPtr A.fwdPtr).symm
  sep_run

def connChipPostLayoutSpec (w : ℕ) : Spec ConnChipPostLayoutIn where
  pre := fun I args => ⨆ (geomP : ℕ),
    let A := I.A
    ⌜args = [I.L.descP, A.curP, geomP, A.m, A.s, I.kB, A.r, A.capN, A.capE] ∧
      A.T = 3 * (A.s + 1) ^ A.r ∧ A.stride = connChipSeedStride A.s I.kB A.r ∧
      1 ≤ A.m ∧ I.kB + 1 ≤ A.s ∧
      geomP + 5 < 2 ^ w ∧
      A.curP + connChipPostStarSpace A.s I.kB A.r A.m A.capN A.capE + 2 < 2 ^ w⌝ *
    (geomP ↦ A.T) *
    (geomP + 1 ↦ connChipSeedSlotWidth A.s I.kB A.r) *
    (geomP + 2 ↦ connChipSeedOutLen A.s I.kB A.r) *
    (geomP + 3 ↦ connChipSeedWorkW A.s I.kB A.r) *
    (geomP + 4 ↦ A.stride) *
    Assn.tank A.curP (connChipPostStarSpace A.s I.kB A.r A.m A.capN A.capE + I.rem)
  post := fun I args res => ⨆ (geomP : ℕ),
    let A := I.A
    let C := A.toCfg I.G0 I.L I.kB
    ⌜args = [I.L.descP, A.curP, geomP, A.m, A.s, I.kB, A.r, A.capN, A.capE] ∧
      res = A.nextWorkP⌝ *
    Assn.list C.cfgP C.cfgList *
    Assn.list C.stateP [A.seedPtr, A.localPtr, A.fwdPtr] *
    Assn.queue C.nodeQ C.qCap 0 [] *
    Assn.queue C.edgeQ C.qCap 0 [] *
    postStarRestBox A I.G0 I.L I.kB I.rem

theorem connChipPostLayout_meets {w : ℕ} {prog : Program} {f partAP partBP : ℕ}
    (hp : prog.procs[f]? = some (connChipPostLayout partAP partBP))
    (hA : Meets w prog partAP ((connChipPostLayoutASpec w).withCost fun _ _ => 220))
    (hB : Meets w prog partBP ((connChipPostLayoutBSpec w).withCost fun _ _ => 240)) :
    Meets w prog f ((connChipPostLayoutSpec w).withCost fun _ _ => 500) := by
  sep_enter ⟨G0, L, A, kB, rem⟩ with hT_eq hStr_eq hm hks hGeomW hTankW
  let C := A.toCfg G0 L kB
  have hNextEq : A.nextWorkP = A.curP + connChipPostStarSpace A.s kB A.r A.m A.capN A.capE :=
    A.nextWorkP_eq kB hT_eq hStr_eq
  have hStrPos : 1 ≤ A.stride := hStr_eq ▸ ConnChipPostStarAddrs.stride_pos A.s kB A.r
  have hWB : A.WordBounds w := A.wordBounds_of_nextWorkP hm hStrPos (by rw [hNextEq]; exact hTankW)
  sep_apply A.carve_all G0 L kB rem hT_eq hStr_eq
  sep_apply list_25_split_11_14 A.cfgP
  sep_apply list_rep_3_eq A.stateP
  sep_step from (L, A, kB)
  sep_step from (A, kB)
  have hJoin :
      Assn.list A.cfgP [L.descP, A.nodeQ, A.edgeQ, A.outPairP, A.descTableP, A.fwdTableP,
        A.reverseP, A.emP, A.emAP, A.cntP, A.seedOutP] *
      Assn.list (A.cfgP + 11) [connChipSeedSlotWidth A.s kB A.r, connChipSeedOutLen A.s kB A.r,
        connChipSeedWorkW A.s kB A.r, connChipSeedStride A.s kB A.r,
        A.s, kB, A.r, A.cArBufP, A.vOutP, A.bdOutP, A.gBdOutP, A.touchedP,
        A.mapOutP, A.scratchHdrP] =
      Assn.list C.cfgP C.cfgList := cfgList_join_11_14 C
  sep_apply hJoin
  sep_run
  change ($ _) * (Assn.queue A.nodeQ A.qCap 0 [] *
      (Assn.queue A.edgeQ A.qCap 0 [] * Assn.list A.stateP [A.seedPtr, A.localPtr, A.fwdPtr])) ≤
    Assn.list A.stateP [A.seedPtr, A.localPtr, A.fwdPtr] *
      (Assn.queue A.nodeQ A.qCap 0 [] * Assn.queue A.edgeQ A.qCap 0 []) * Assn.gc
  have hc : ($ ((500 : ℤ) - ↑220 - 11 - ↑240 - 11)) ≤ Assn.gc :=
    Assn.credits_le_gc (by norm_num)
  calc ($ _) * (Assn.queue A.nodeQ A.qCap 0 [] *
        (Assn.queue A.edgeQ A.qCap 0 [] * Assn.list A.stateP [A.seedPtr, A.localPtr, A.fwdPtr]))
      = Assn.list A.stateP [A.seedPtr, A.localPtr, A.fwdPtr] *
        (Assn.queue A.nodeQ A.qCap 0 [] * Assn.queue A.edgeQ A.qCap 0 []) * ($ _) := by ac_rfl
    _ ≤ _ := Assn.mul_le_mul_of_le le_rfl hc

end MinorDecomp

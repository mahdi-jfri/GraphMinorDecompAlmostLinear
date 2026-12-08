module

public import MinorDecomp.Society.DiskContract
public import MinorDecomp.Society.LiftAlgoSpec
public import Mathlib.Computability.Partrec
import MinorDecomp.Society.LiftAlgoMath1
import MinorDecomp.Society.LiftAlgoBridge
import MinorDecomp.Society.LiftAlgoPhase1
import MinorDecomp.Society.LiftAlgoFrame
import MinorDecomp.Society.LiftAlgoFrame2
import MinorDecomp.Society.LiftAlgoEmit
import MinorDecomp.Society.LiftAlgoDrivers
import MinorDecomp.Society.LiftAlgoPhase4
import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time word-RAM algorithm for Lemma 8.7 (`Lift`)

This file implements and verifies the linear-time word-RAM algorithm for **Lemma 8.7 (Lifting
through terminal partitions)** (Section 8) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), assuming `DiskContract` (`MinorDecomp/Society/DiskContract.lean`):

> Let `s` and `d` be nonnegative integer bounds on attachment order and depth, respectively. Let
> `R` be a vertex set, and let `Ω` be a cyclic order on a subset of `R`. Suppose `G` and `J` are
> formed from the same graph on `R` and corresponding lists of pieces. Each edge is assigned to
> one piece. Distinct pieces meet only in their listed attachment vertices in `R`, and each piece
> has at most `s` attachment vertices. Corresponding pieces realize the same disjoint terminal
> partitions. Each piece of `J` is a clique on the attachment set or is connected and has an
> interior component adjacent to every attachment vertex. Given a depth-`d` cylindrical rendition
> of a society `(J, Ω)` that has no vortex-free disk rendition, find a cylindrical rendition of
> `(G, Ω)` of depth at most `d + 2⌊s/2⌋ + 6`, in linear represented time for fixed `s`.

## Algorithm pipeline (`lift_main`)

1. **`lift_run_phase1_disk`**: runs `lift_phase1a` (locate `c_H`, classify external pieces),
   `lift_phase1b` (emit `S_cap_algo.encode`, `capKind`, `capOrig`), and `DiskContract.entry` on
   `S_cap_algo` to obtain the vortex-free disk rendition `R_cap`.
2. **`lift_run_phase23`**: runs `lift_phase2a` (`isRemV`, `isMark`), `lift_phase2b` (outer boundary
   cycle, BFS 1, `isCompE`, `t1Comp`), and `lift_phase3` (BFS 2, `onW`, `repFlag`, BFS 3 fallback,
   rotation, and stack loop erasure to extract `(C_D, D_algo)`).
3. **`lift_phase4`**: runs `lift_phase4a`, `lift_phase4b1`, and `lift_phase4b2` to peel `M_out_G`
   and emit `R_G_algo.encode` into `outBuf`, writing `(outBuf, R_G.encode.length)` at `hp, hp + 1`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Linear time/space constant `C(s)` for Lemma 8.7 given the linear constant `C_disk` of
`DiskContract`. -/
def liftTimeConst (C_disk s : ℕ) : ℕ :=
  200 * (s + 1) + 12000 * C_disk + 6000

theorem computable_liftTimeConst (C_disk : ℕ) : Computable (liftTimeConst C_disk) := by
  unfold liftTimeConst
  have hid : Computable (fun s : ℕ => s) := Computable.id
  have hc1 : Computable (fun _ : ℕ => 1) := Computable.const 1
  have hc200 : Computable (fun _ : ℕ => 200) := Computable.const 200
  have hcRest : Computable (fun _ : ℕ => 12000 * C_disk + 6000) :=
    Computable.const (12000 * C_disk + 6000)
  have hs1 := Primrec.nat_add.to_comp.comp hid hc1
  have ht1 := Primrec.nat_mul.to_comp.comp hc200 hs1
  have hsum := Primrec.nat_add.to_comp.comp ht1 hcRest
  simpa [Nat.add_assoc] using hsum

end

/-! ## Private arithmetic and memory-splitting helpers -/

private lemma cells_length_le_flatMap_encode (cells : List Cell) :
    cells.length ≤ (cells.flatMap Cell.encode).length := by
  induction cells with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have hc : 1 ≤ c.encode.length := by
      unfold Cell.encode encList
      simp only [List.length_append, List.length_cons]; wr_omega
    wr_omega

private lemma cH_encode_length_le_RJ (D : LiftInputData) (hD : D.IsValid) :
    D.cH.encode.length ≤ D.R_J.encode.length := by
  have hcH_lt : D.R_J.center < D.R_J.cells.length := hD.2.2.2.2.2.2.2.2.1.1
  have hcH_eq : D.R_J.cells[D.R_J.center]'hcH_lt = D.cH := by
    unfold LiftInputData.cH; rw [List.getD_eq_getElem _ _ hcH_lt]
  have hcH_mem : D.cH ∈ D.R_J.cells := hcH_eq ▸ List.getElem_mem hcH_lt
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hcH_mem
  have h1 : D.cH.encode.length ≤ (D.R_J.cells.flatMap Cell.encode).length := by
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    simp only [List.length_append]; wr_omega
  have h2 := rendition_encode_length_eq D.R_J
  wr_omega

private lemma rj_encode_split_cH (D : LiftInputData) (hD : D.IsValid) :
    ∃ pre post : List ℕ,
      D.R_J.encode = pre ++ encList D.C ++ post ∧
      pre.length = 3 + 4 * D.R_J.map.F +
        ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode).length := by
  have hcH_lt : D.R_J.center < D.R_J.cells.length := hD.2.2.2.2.2.2.2.2.1.1
  have hcH_eq : D.R_J.cells[D.R_J.center]'hcH_lt = D.cH := by
    unfold LiftInputData.cH; rw [List.getD_eq_getElem _ _ hcH_lt]
  have hcells_split : D.R_J.cells =
      D.R_J.cells.take D.R_J.center ++ D.cH :: D.R_J.cells.drop (D.R_J.center + 1) := by
    rw [← hcH_eq, List.cons_getElem_drop_succ (h := hcH_lt), List.take_append_drop]
  let hdr := [D.R_J.map.F] ++ rendT0 D.R_J ++ rendT1 D.R_J ++ rendT2 D.R_J ++
    rendLab D.R_J ++ [D.R_J.outer, D.R_J.cells.length]
  let pre := hdr ++ (D.R_J.cells.take D.R_J.center).flatMap Cell.encode
  let post := (encList D.cH.verts ++ encList D.cH.edges ++ [D.cH.face]) ++
    (D.R_J.cells.drop (D.R_J.center + 1)).flatMap Cell.encode ++ [D.R_J.center]
  refine ⟨pre, post, ?_, ?_⟩
  · have hparts := rendition_encode_parts D.R_J
    rw [hparts, congrArg (List.flatMap Cell.encode) hcells_split, List.flatMap_append, List.flatMap_cons]
    simp only [pre, post, hdr, LiftInputData.C, Cell.encode, List.append_assoc]
  · simp only [pre, hdr, List.length_append, List.length_cons, List.length_nil,
      rendT0_length, rendT1_length, rendT2_length, rendLab_length]
    wr_omega

private lemma rcap_list_split (p : ℕ) (R : Rendition) :
    Assn.list p R.encode =
      (p ↦ R.map.F) *
      Assn.list (p + 1) (rendT0 R) *
      Assn.list (p + 1 + R.map.F) (rendT1 R) *
      Assn.list (p + 1 + 2 * R.map.F) (rendT2 R) *
      Assn.list (p + 1 + 3 * R.map.F) (rendLab R) *
      (p + 1 + 4 * R.map.F ↦ R.outer) *
      (p + 2 + 4 * R.map.F ↦ R.cells.length) *
      Assn.list (p + 3 + 4 * R.map.F) (R.cells.flatMap Cell.encode) *
      (p + 3 + 4 * R.map.F + (R.cells.flatMap Cell.encode).length ↦ R.center) := by
  have hparts := rendition_encode_parts R
  rw [hparts]
  simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
    List.length_append, List.length_cons, List.length_nil,
    rendT0_length, rendT1_length, rendT2_length, rendLab_length]
  have h0 : p + (0 + 1) = p + 1 := by wr_omega
  have h1 : p + (1 + R.map.F) = p + 1 + R.map.F := by wr_omega
  have h2 : p + (1 + R.map.F + R.map.F) = p + 1 + 2 * R.map.F := by wr_omega
  have h3 : p + (1 + R.map.F + R.map.F + R.map.F) = p + 1 + 3 * R.map.F := by wr_omega
  have h4 : p + (1 + R.map.F + R.map.F + R.map.F + R.map.F) = p + 1 + 4 * R.map.F := by wr_omega
  have h5 : p + 1 + 4 * R.map.F + 1 = p + 2 + 4 * R.map.F := by wr_omega
  have h6 : p + (1 + R.map.F + R.map.F + R.map.F + R.map.F + 1 + 1) = p + 3 + 4 * R.map.F := by wr_omega
  have h7 : p + (1 + R.map.F + R.map.F + R.map.F + R.map.F + 1 + 1 +
      (R.cells.flatMap Cell.encode).length) =
      p + 3 + 4 * R.map.F + (R.cells.flatMap Cell.encode).length := by wr_omega
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, mul_assoc]

private lemma rcap_parts_le_block (p : ℕ) (R : Rendition) :
    (p ↦ R.map.F) *
    Assn.list (p + 1) (rendT0 R) *
    Assn.list (p + 1 + R.map.F) (rendT1 R) *
    Assn.list (p + 1 + 2 * R.map.F) (rendT2 R) *
    Assn.list (p + 1 + 3 * R.map.F) (rendLab R) *
    (p + 1 + 4 * R.map.F ↦ R.outer) *
    (p + 2 + 4 * R.map.F ↦ R.cells.length) *
    Assn.list (p + 3 + 4 * R.map.F) (R.cells.flatMap Cell.encode) *
    (p + 3 + 4 * R.map.F + (R.cells.flatMap Cell.encode).length ↦ R.center) ≤
    Assn.block p R.encode.length := by
  rw [← rcap_list_split p R]
  exact lift_list_le_block_eq rfl

private lemma lift_size_bounds (D : LiftInputData) (hD : D.IsValid) (C_disk : ℕ) :
    let N := D.inputSize
    let T := liftTimeConst C_disk D.s * (N + 1)
    let maxM := D.J.m + D.G.m + D.Ω.length + 4 * D.mC
    T = 200 * ((D.s + 1) * (N + 1)) + 12000 * (C_disk * (N + 1)) + 6000 * (N + 1) ∧
    D.mC ≤ D.R_J.encode.length ∧
    D.Ω.length ≤ D.J.n ∧
    D.R_J.cells.length ≤ D.R_J.encode.length ∧
    D.cH.encode.length ≤ D.R_J.encode.length ∧
    (encLists D.portsList).length ≤ (D.s + 1) * (N + 1) ∧
    D.G_cap_algo.m ≤ maxM ∧
    C_disk * (D.S_cap_algo.size + 1) ≤ 7 * (C_disk * (N + 1)) ∧
    D.nCap ≤ N ∧
    D.baseG ≤ D.nCap ∧
    maxM ≤ 4 * N ∧
    18 + (D.J.n + D.J.n + D.J.m + D.k) + (3 + D.Ω.length + 4 * maxM) +
      C_disk * (D.S_cap_algo.size + 1) ≤ T := by
  dsimp only
  have hmC := D.mC_le_RJ_encode hD
  have hΩ := D.Ω_length_le_Jn hD
  have hcH := cH_encode_length_le_RJ D hD
  have hRJlen := rendition_encode_length_eq D.R_J
  have hRJcells : D.R_J.cells.length ≤ D.R_J.encode.length := by
    have := cells_length_le_flatMap_encode D.R_J.cells; wr_omega
  have hports : (encLists D.portsList).length ≤ (D.s + 1) * (D.inputSize + 1) := by
    have h1 := D.encLists_portsList_length_le hD
    have hk : D.k ≤ D.inputSize := by unfold LiftInputData.inputSize; wr_omega
    wr_nlinarith
  have hm := D.G_cap_algo_m_le
  have hS := D.S_cap_algo_size_le hD
  have hDisk : C_disk * (D.S_cap_algo.size + 1) ≤ 7 * (C_disk * (D.inputSize + 1)) := by
    have h1 : D.S_cap_algo.size + 1 ≤ 7 * (D.inputSize + 1) := by wr_omega
    calc C_disk * (D.S_cap_algo.size + 1)
        ≤ C_disk * (7 * (D.inputSize + 1)) := Nat.mul_le_mul_left C_disk h1
      _ = 7 * (C_disk * (D.inputSize + 1)) := by ring
  have hT : liftTimeConst C_disk D.s * (D.inputSize + 1) =
      200 * ((D.s + 1) * (D.inputSize + 1)) +
      12000 * (C_disk * (D.inputSize + 1)) + 6000 * (D.inputSize + 1) := by
    unfold liftTimeConst; ring
  have hN : D.inputSize = (D.G.n + D.G.m) + (D.J.n + D.J.m) + D.R_J.encode.length + D.k := rfl
  have hnCap : D.nCap = D.J.n + D.mC + D.G.n := rfl
  have hbase : D.baseG = D.J.n + D.mC := rfl
  refine ⟨hT, hmC, hΩ, hRJcells, hcH, hports, hm, hDisk, ?_, ?_, ?_, ?_⟩ <;> wr_omega

/-! ## Stage 1 wrapper: `lift_run_phase1_disk` (Phases 1a, 1b, and `Disk`) -/

/-- Stage 1 wrapper: runs `lift_phase1a`, `lift_phase1b`, and `Disk` on `S_cap_algo`, writes
`[cHPtr, extArr, capKind, capOrig, pRcap, rCapLen]` to `out6`, and returns `hp2a`. -/
wram_def lift_run_phase1_disk (p1a p1b diskP : ℕ)
    (pG, pJ, pΩ, pPorts, pOVG, pOVJ, pOEG, pOEJ, pBase, pRJ, hp1, out6) {
  outP1a := hp1
  outP1b := hp1 + 3
  hp1a := hp1 + 7
  hp1b := p1a(pJ, pPorts, pOVJ, pOEJ, pRJ, hp1a, outP1a)
  cHPtr := mem[outP1a]
  extArr := mem[outP1a + 1]
  inHE := mem[outP1a + 2]
  diskHdr := p1b(pG, pJ, pΩ, pOVG, pOEG, pOEJ, pBase, cHPtr, extArr, inHE, hp1b, outP1b)
  capBuf := mem[outP1b]
  capLen := mem[outP1b + 1]
  capKind := mem[outP1b + 2]
  capOrig := mem[outP1b + 3]
  hp2a := diskP(capBuf, capLen, diskHdr)
  pRcap := mem[diskHdr + 2]
  rCapLen := mem[diskHdr + 3]
  mem[out6] := cHPtr
  mem[out6 + 1] := extArr
  mem[out6 + 2] := capKind
  mem[out6 + 3] := capOrig
  mem[out6 + 4] := pRcap
  mem[out6 + 5] := rCapLen
  return hp2a
}

def lift_run_phase1_diskSpec (w C_disk : ℕ) : Spec (LiftInputData × List ℕ × ℕ) where
  pre := fun (D, out6_0, rDisk) args =>
    ⨆ (pG : ℕ) (pJ : ℕ) (pΩ : ℕ) (pPorts : ℕ) (pOVG : ℕ) (pOVJ : ℕ)
      (pOEG : ℕ) (pOEJ : ℕ) (pBase : ℕ) (pRJ : ℕ) (hp1 : ℕ) (out6 : ℕ),
      let maxM := D.J.m + D.G.m + D.Ω.length + 4 * D.mC
      let heap1a := D.J.n + D.J.n + D.J.m + D.k
      let heap1b := 3 + D.Ω.length + 4 * maxM
      let diskBud := C_disk * (D.S_cap_algo.size + 1)
      ⌜args = [pG, pJ, pΩ, pPorts, pOVG, pOVJ, pOEG, pOEJ, pBase, pRJ, hp1, out6] ∧
        D.IsValid ∧ out6_0.length = 6 ∧
        pG + D.G.encode.length < 2 ^ w ∧ pJ + D.J.encode.length < 2 ^ w ∧
        pΩ + (encList D.Ω).length < 2 ^ w ∧ pPorts + (encLists D.portsList).length < 2 ^ w ∧
        pOVG + D.G.n < 2 ^ w ∧ pOVJ + D.J.n < 2 ^ w ∧
        pOEG + D.G.m < 2 ^ w ∧ pOEJ + D.J.m < 2 ^ w ∧
        pBase + D.J.m < 2 ^ w ∧ pRJ + D.R_J.encode.length < 2 ^ w ∧
        hp1 + (7 + heap1a + heap1b + diskBud) + rDisk < 2 ^ w ∧
        out6 + 6 < 2 ^ w ∧ D.nCap < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list pG D.G.encode * Assn.list pJ D.J.encode * Assn.list pΩ (encList D.Ω) *
      Assn.list pPorts (encLists D.portsList) *
      Assn.list pOVG D.ownerVG * Assn.list pOVJ D.ownerVJ *
      Assn.list pOEG D.ownerEG * Assn.list pOEJ D.ownerEJ *
      Assn.list pBase D.baseJtoG * Assn.list pRJ D.R_J.encode *
      Assn.free hp1 (7 + heap1a + heap1b + diskBud + rDisk) *
      Assn.list out6 out6_0
  post := fun (D, _out6_0, rDisk) args hp2a =>
    ⨆ (pG : ℕ) (pJ : ℕ) (pΩ : ℕ) (pPorts : ℕ) (pOVG : ℕ) (pOVJ : ℕ)
      (pOEG : ℕ) (pOEJ : ℕ) (pBase : ℕ) (pRJ : ℕ) (hp1 : ℕ) (out6 : ℕ)
      (B_cap : Finset ℕ) (R_cap : Rendition) (pRcap : ℕ),
      let maxM := D.J.m + D.G.m + D.Ω.length + 4 * D.mC
      let heap1a := D.J.n + D.J.n + D.J.m + D.k
      let heap1b := 3 + D.Ω.length + 4 * maxM
      let diskBud := C_disk * (D.S_cap_algo.size + 1)
      let cHOff := 3 + 4 * D.R_J.map.F + ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode).length
      let extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
      let extPtr := hp1 + 7 + D.J.n + D.J.n + D.J.m
      let hp1b := hp1 + 7 + heap1a
      let ckPtr := hp1b + 3 + D.Ω.length + 2 * maxM
      let coPtr := ckPtr + maxM
      let diskHdr := hp1b + heap1b
      ⌜args = [pG, pJ, pΩ, pPorts, pOVG, pOVJ, pOEG, pOEJ, pBase, pRJ, hp1, out6] ∧
        diskHdr + 4 ≤ pRcap ∧ pRcap + R_cap.encode.length ≤ hp2a ∧
        hp2a ≤ diskHdr + diskBud ∧
        DiskBagGuarantees D.S_cap_algo B_cap ∧
        R_cap.IsRendition D.S_cap_algo ∧
        DiskCellStructure D.S_cap_algo B_cap R_cap ∧
        IsDiskMap D.S_cap_algo B_cap R_cap ∧
        R_cap.encode.length ≤ 7 * C_disk * (D.inputSize + 1)⌝ *
      Assn.list pG D.G.encode * Assn.list pJ D.J.encode * Assn.list pΩ (encList D.Ω) *
      Assn.list pPorts (encLists D.portsList) *
      Assn.list pOVG D.ownerVG * Assn.list pOVJ D.ownerVJ *
      Assn.list pOEG D.ownerEG * Assn.list pOEJ D.ownerEJ *
      Assn.list pBase D.baseJtoG * Assn.list pRJ D.R_J.encode *
      Assn.block hp1 (extPtr - hp1) *
      Assn.list extPtr extArr *
      Assn.block (extPtr + D.k) (ckPtr - (extPtr + D.k)) *
      Assn.list ckPtr D.capKind *
      Assn.block (ckPtr + D.capKind.length) (coPtr - (ckPtr + D.capKind.length)) *
      Assn.list coPtr D.capOrig *
      Assn.block (coPtr + D.capOrig.length) (pRcap - (coPtr + D.capOrig.length)) *
      Assn.list pRcap R_cap.encode *
      Assn.block (pRcap + R_cap.encode.length) (hp2a - (pRcap + R_cap.encode.length)) *
      Assn.free hp2a rDisk *
      Assn.list out6 [pRJ + cHOff, extPtr, ckPtr, coPtr, pRcap, R_cap.encode.length]

private lemma stage1_free_split (hp1 heap1a heap1b diskBud rDisk : ℕ) :
    Assn.free hp1 (7 + heap1a + heap1b + diskBud + rDisk) =
    Assn.list hp1 (List.replicate 3 0) *
    Assn.list (hp1 + 3) (List.replicate 4 0) *
    Assn.free (hp1 + 7) heap1a *
    Assn.free (hp1 + 7 + heap1a) heap1b *
    Assn.free (hp1 + 7 + heap1a + heap1b) (diskBud + rDisk) := by
  have h0 : 7 + heap1a + heap1b + diskBud + rDisk =
      (3 + 4 + heap1a + heap1b) + (diskBud + rDisk) := by wr_omega
  rw [h0,
    lift_free_split hp1 (3 + 4 + heap1a + heap1b) (diskBud + rDisk),
    lift_free_split hp1 (3 + 4 + heap1a) heap1b,
    lift_free_split hp1 (3 + 4) heap1a,
    lift_free_split hp1 3 4]
  have h1 : hp1 + (3 + 4) = hp1 + 7 := by wr_omega
  have h2 : hp1 + (3 + 4 + heap1a) = hp1 + 7 + heap1a := by wr_omega
  have h3 : hp1 + (3 + 4 + heap1a + heap1b) = hp1 + 7 + heap1a + heap1b := by wr_omega
  rw [h1, h2, h3]; rfl

private lemma stage1_collapse_before_ext {hp1 nJ mJ : ℕ} {l1a l1b inHE : List ℕ}
    (h1a : l1a.length = 3) (h1b : l1b.length = 4) (hinHE : inHE.length = mJ) :
    Assn.list hp1 l1a * Assn.list (hp1 + 3) l1b *
    Assn.block (hp1 + 7) (nJ + nJ) * Assn.list (hp1 + 7 + nJ + nJ) inHE ≤
    Assn.block hp1 (hp1 + 7 + nJ + nJ + mJ - hp1) := by
  have b1 := lift_list_le_block_eq (a := hp1) h1a
  have b2 := lift_list_le_block_eq (a := hp1 + 3) h1b
  have b3 := lift_list_le_block_eq (a := hp1 + 7 + nJ + nJ) hinHE
  calc _ ≤ Assn.block hp1 3 * Assn.block (hp1 + 3) 4 *
        Assn.block (hp1 + 7) (nJ + nJ) * Assn.block (hp1 + 7 + nJ + nJ) mJ :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' b1 b2) (le_refl _)) b3
    _ = Assn.block hp1 (hp1 + 7 + nJ + nJ + mJ - hp1) := by
        rw [lift_block_merge (by wr_omega), lift_block_merge (by wr_omega), lift_block_merge (by wr_omega)]
        congr 1; wr_omega

private lemma stage1_collapse_scap {a len ckPtr : ℕ} {l : List ℕ}
    (hl : l.length = len) (hle : a + len ≤ ckPtr) :
    Assn.list a l * Assn.block (a + len) (ckPtr - (a + len)) ≤
    Assn.block a (ckPtr - a) := by
  have b1 := lift_list_le_block_eq (a := a) hl
  calc _ ≤ Assn.block a len * Assn.block (a + len) (ckPtr - (a + len)) :=
        mul_le_mul' b1 (le_refl _)
    _ = Assn.block a (ckPtr - a) := by
        rw [lift_block_merge rfl]; congr 1; wr_omega

private lemma stage1_collapse_after_co {coPtr coLen maxM bPtr pRcap v0 rLen : ℕ} {M_B : List ℕ}
    (hco : coLen ≤ maxM) (h1 : coPtr + maxM + 4 ≤ bPtr) (h2 : bPtr + M_B.length ≤ pRcap) :
    let diskHdr := coPtr + maxM
    Assn.block (coPtr + coLen) (maxM - coLen) *
    (diskHdr ↦ v0) * (diskHdr + 1 ↦ bPtr) * (diskHdr + 2 ↦ pRcap) * (diskHdr + 3 ↦ rLen) *
    Assn.block (diskHdr + 4) (bPtr - (diskHdr + 4)) *
    Assn.list bPtr M_B *
    Assn.block (bPtr + M_B.length) (pRcap - (bPtr + M_B.length)) ≤
    Assn.block (coPtr + coLen) (pRcap - (coPtr + coLen)) := by
  dsimp only
  have b0 := lift_block_of_pt (a := coPtr + maxM) (v := v0)
  have b1 := lift_block_of_pt (a := coPtr + maxM + 1) (v := bPtr)
  have b2 := lift_block_of_pt (a := coPtr + maxM + 2) (v := pRcap)
  have b3 := lift_block_of_pt (a := coPtr + maxM + 3) (v := rLen)
  have bMB := lift_list_le_block_eq (a := bPtr) (l := M_B) rfl
  calc _ ≤ Assn.block (coPtr + coLen) (maxM - coLen) *
        Assn.block (coPtr + maxM) 1 * Assn.block (coPtr + maxM + 1) 1 *
        Assn.block (coPtr + maxM + 2) 1 * Assn.block (coPtr + maxM + 3) 1 *
        Assn.block (coPtr + maxM + 4) (bPtr - (coPtr + maxM + 4)) *
        Assn.block bPtr M_B.length * Assn.block (bPtr + M_B.length) (pRcap - (bPtr + M_B.length)) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
          (mul_le_mul' (le_refl _) b0) b1) b2) b3) (le_refl _)) bMB) (le_refl _)
    _ = Assn.block (coPtr + coLen) (pRcap - (coPtr + coLen)) := by
        rw [lift_block_merge (by wr_omega), lift_block_merge (by wr_omega), lift_block_merge (by wr_omega),
          lift_block_merge (by wr_omega), lift_block_merge (by wr_omega), lift_block_merge (by wr_omega),
          lift_block_merge (by wr_omega)]
        congr 1; wr_omega

set_option maxHeartbeats 1600000 in
theorem lift_run_phase1_disk_meets {w C_disk : ℕ} {prog : Program} {f p1a p1b diskP : ℕ}
    (hproc : prog.procs[f]? = some (lift_run_phase1_disk p1a p1b diskP))
    (hP1a : Meets w prog p1a ((lift_phase1aSpec w).withCost fun x _ =>
      160 * x.1.R_J.cells.length + 30 * x.1.k +
      90 * x.1.cH.encode.length + 100 * (encLists x.1.portsList).length + 450))
    (hP1b : Meets w prog p1b ((lift_phase1bSpec w).withCost fun x _ =>
      140 * x.1.J.m + 145 * x.1.G.m + 115 * x.1.Ω.length + 365 * x.1.mC + 450))
    (hDisk : Meets w prog diskP (diskSpec w C_disk)) :
    Meets w prog f ((lift_run_phase1_diskSpec w C_disk).withCost fun x _ =>
      160 * x.1.R_J.cells.length + 30 * x.1.k + 90 * x.1.cH.encode.length +
      100 * (encLists x.1.portsList).length + 140 * x.1.J.m + 145 * x.1.G.m +
      115 * x.1.Ω.length + 365 * x.1.mC + C_disk * (x.1.S_cap_algo.size + 1) + 1100) := by
  sep_enter ⟨D, out6_0, rDisk⟩ with hD hout6l hfitG hfitJ hfitΩ hfitPorts hfitOVG hfitOVJ
    hfitOEG hfitOEJ hfitBase hfitRJ hfithp hfitOut6 hnCapFit hw3
  wr_set maxM := D.J.m + D.G.m + D.Ω.length + 4 * D.mC
  wr_set heap1a := D.J.n + D.J.n + D.J.m + D.k
  wr_set heap1b := 3 + D.Ω.length + 4 * maxM
  wr_set diskBud := C_disk * (D.S_cap_algo.size + 1)
  sep_apply (stage1_free_split hp1 heap1a heap1b diskBud rDisk)
  sep_step -- outP1a := hp1
  sep_step -- outP1b := hp1 + 3
  sep_step -- hp1a := hp1 + 7
  -- Call 1: `lift_phase1a`
  sep_step from (D, List.replicate 3 0)
  focus
    subst hhp1b
    sep_step; simp only [List.getElem_cons_zero] at hcHPtr; subst hcHPtr
    sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hextArr; subst hextArr
    sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hinHE; subst hinHE
    obtain ⟨rjPre, rjPost, hRJ_split, hrjPre_len⟩ := rj_encode_split_cH D hD
    have hRJ_cH_fit : pRJ + rjPre.length + (encList D.C).length < 2 ^ w := by
      have hlen : D.R_J.encode.length = rjPre.length + (encList D.C).length + rjPost.length := by
        rw [hRJ_split]; simp [List.length_append]; wr_omega
      wr_omega
    sep_apply (congrArg (Assn.list pRJ) hRJ_split)
    sep_apply Assn.list_append pRJ (rjPre ++ encList D.C) rjPost
    sep_apply Assn.list_append pRJ rjPre (encList D.C)
    -- Call 2: `lift_phase1b`
    sep_step from (D, List.replicate 4 0)
    focus
      subst hdiskHdr
      -- Reassemble `D.R_J.encode`:
      sep_apply (Assn.list_append pRJ rjPre (encList D.C)).symm
      sep_apply (Assn.list_append pRJ (rjPre ++ encList D.C) rjPost).symm
      sep_apply (congrArg (Assn.list pRJ) hRJ_split.symm)
      sep_step; simp only [List.getElem_cons_zero] at hcapBuf; subst hcapBuf
      sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hcapLen; subst hcapLen
      sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hcapKind; subst hcapKind
      sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hcapOrig; subst hcapOrig
      have hScap_len := (phase1_S_cap_encode D).2.2.2.2
      have hΩenc_len : (encList D.Ω).length = D.Ω.length + 1 := by simp [encList]
      have hm_le := D.G_cap_algo_m_le
      have hKlen : D.capKind.length = D.G_cap_algo.m := by
        rw [← (phase1_S_cap_encode D).2.1, List.length_map, (phase1_S_cap_encode D).2.2.2.1]
      have hOlen : D.capOrig.length = D.G_cap_algo.m := by
        rw [← (phase1_S_cap_encode D).2.2.1, List.length_map, (phase1_S_cap_encode D).2.2.2.1]
      -- Call 3: `Disk`
      sep_step from (D.S_cap_algo, rDisk)
        with hbPtr_lo hbPtr_hi hout_hi hhp2a_hi hMB_len hMB_set hBG hDiskRes
      focus
        have hdw_le : (diskWords res).length ≤ diskBud := by wr_omega
        obtain ⟨R_cap, rfl, hdw_eq, hR_rend, _hR_ord, hDCS, hDM, hRcap_le⟩ :=
          disk_result_extract D hD hDiskRes hdw_le
        have hRcap_pos : 0 < R_cap.encode.length := by
          simpa [diskWords] using diskWords_length_pos_of_some R_cap
        rw [hdw_eq] at hout_hi hdw_le ⊢
        sep_step -- pRcap := mem[diskHdr + 2]
        sep_step; subst hrCapLen -- rCapLen := mem[diskHdr + 3]
        -- Collapse intermediate scratch around `extArr`, `capKind`, `capOrig`, `R_cap`:
        wr_set hp1b_a := hp1 + 7 + D.J.n + D.J.n + D.J.m + D.k
        wr_set ckPtr := hp1b_a + 3 + D.Ω.length + 2 * maxM
        wr_set coPtr := ckPtr + maxM
        sep_apply stage1_collapse_before_ext (hp1 := hp1) (nJ := D.J.n) (mJ := D.J.m)
          rfl rfl (by rw [markListFun_length, List.length_replicate])
        sep_apply stage1_collapse_scap (a := hp1b_a) (len := D.S_cap_algo.encode.length)
          (ckPtr := ckPtr) (l := D.S_cap_algo.encode) rfl (by wr_omega)
        sep_apply stage1_collapse_after_co (coPtr := coPtr) (coLen := D.capOrig.length)
          (maxM := maxM) (bPtr := bPtr) (pRcap := outPtr) (v0 := diskFlag (some R_cap))
          (rLen := R_cap.encode.length) (M_B := M_B) (by wr_omega) hbPtr_lo hbPtr_hi
        sep_apply (show Assn.block (ckPtr + D.capKind.length) (maxM - D.capKind.length) =
            Assn.block (ckPtr + D.capKind.length) (coPtr - (ckPtr + D.capKind.length)) from by
          congr 1; wr_omega)
        sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
        have hout6_set :
            ((((((out6_0.set 0 (pRJ + (3 + 4 * D.R_J.map.F + ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode).length))).set 1
              (hp1 + 7 + D.J.n + D.J.n + D.J.m)).set 2 ckPtr).set 3 coPtr).set 4 outPtr).set 5 R_cap.encode.length) =
            [pRJ + (3 + 4 * D.R_J.map.F + ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode).length),
              hp1 + 7 + D.J.n + D.J.n + D.J.m, ckPtr, coPtr, outPtr, R_cap.encode.length] := by
          rcases out6_0 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
            simp only [List.length_nil, List.length_cons] at hout6l <;> try wr_omega
          rfl
        rw [hout6_set]
        sep_step
        sep_exists pG, pJ, pΩ, pPorts, pOVG, pOVJ, pOEG, pOEJ, pBase, pRJ, hp1, out6, B, R_cap, outPtr
        · simp only [List.cons.injEq, true_and, and_true]; exact ⟨by wr_omega, by wr_omega⟩
        · dsimp only [diskBud]; push_cast; wr_omega
      all_goals exact D.S_cap_algo_isValid hD

/-! ## Stage 2 wrapper: `lift_run_phase23` (Phases 2a, 2b, and 3) -/

/-- Stage 2 wrapper: loads `nG, nJ, mC, baseG, nCap`, runs `lift_phase2a`, `lift_phase2b`, and
`lift_phase3`, writes `[stkF, stkV, lenD]` to `out3`, and returns `hp4`. -/
wram_def lift_run_phase23 (p2a p2b p3 : ℕ)
    (pG, pJ, pΩ, pPorts, pOVJ, cHPtr, extArr, capKind, pRcap, hp2a, out3) {
  nG := mem[pG]
  nJ := mem[pJ]
  mC := mem[cHPtr]
  baseG := nJ + mC
  nCap := baseG + nG
  pMark := p2a(pJ, pPorts, pOVJ, cHPtr, extArr, capKind, nCap, pRcap, hp2a)
  hp2b := pMark + nCap
  pCE := p2b(pRcap, pMark, nJ, baseG, nCap, hp2b)
  F := mem[pRcap]
  pT1C := pCE + F
  hp3 := pT1C + F
  hp4 := p3(pRcap, pΩ, nJ, nCap, pCE, pT1C, hp3, out3)
  return hp4
}

def lift_run_phase23Spec (w : ℕ) : Spec (LiftInputData × Finset ℕ × Rendition × List ℕ) where
  pre := fun (D, B_cap, R_cap, out3_0) args =>
    ⨆ (pG : ℕ) (pJ : ℕ) (pΩ : ℕ) (pPorts : ℕ) (pOVJ : ℕ) (cHPtr : ℕ)
      (extPtr : ℕ) (pCK : ℕ) (pRcap : ℕ) (hp2a : ℕ) (out3 : ℕ),
      let F := R_cap.map.F
      let extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
      let heap23 := (D.J.n + D.nCap + D.nCap) + (6 * F + D.nCap) + (4 * F + 5 * D.nCap + 5)
      ⌜args = [pG, pJ, pΩ, pPorts, pOVJ, cHPtr, extPtr, pCK, pRcap, hp2a, out3] ∧
        D.IsValid ∧ DiskBagGuarantees D.S_cap_algo B_cap ∧
        R_cap.IsRendition D.S_cap_algo ∧ DiskCellStructure D.S_cap_algo B_cap R_cap ∧
        IsDiskMap D.S_cap_algo B_cap R_cap ∧ out3_0.length = 3 ∧
        pG + D.G.encode.length < 2 ^ w ∧ pJ + D.J.encode.length < 2 ^ w ∧
        pΩ + (encList D.Ω).length < 2 ^ w ∧ pPorts + (encLists D.portsList).length < 2 ^ w ∧
        pOVJ + D.J.n < 2 ^ w ∧ cHPtr + (encList D.C).length < 2 ^ w ∧
        extPtr + D.k < 2 ^ w ∧ pCK + D.capKind.length < 2 ^ w ∧
        pRcap + R_cap.encode.length < 2 ^ w ∧
        hp2a + heap23 < 2 ^ w ∧ out3 + 3 < 2 ^ w ∧
        F + 1 < 2 ^ w ∧ R_cap.cells.length + 1 < 2 ^ w ∧ D.nCap + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pG D.G.encode * Assn.list pJ D.J.encode * Assn.list pΩ (encList D.Ω) *
      Assn.list pPorts (encLists D.portsList) * Assn.list pOVJ D.ownerVJ *
      Assn.list cHPtr (encList D.C) * Assn.list extPtr extArr * Assn.list pCK D.capKind *
      (pRcap ↦ F) *
      Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + F) (rendT1 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      Assn.list (pRcap + 1 + 3 * F) (rendLab R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      (pRcap + 2 + 4 * F ↦ R_cap.cells.length) *
      Assn.list (pRcap + 3 + 4 * F) (R_cap.cells.flatMap Cell.encode) *
      Assn.free hp2a heap23 *
      Assn.list out3 out3_0
  post := fun (D, _B_cap, R_cap, _out3_0) args hp4 =>
    ⨆ (pG : ℕ) (pJ : ℕ) (pΩ : ℕ) (pPorts : ℕ) (pOVJ : ℕ) (cHPtr : ℕ)
      (extPtr : ℕ) (pCK : ℕ) (pRcap : ℕ) (hp2a : ℕ) (out3 : ℕ)
      (f_in : Fin R_cap.map.F) (C_D : List (Fin R_cap.map.F)) (D_algo : List ℕ),
      let F := R_cap.map.F
      let extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
      let heap2a := D.J.n + D.nCap + D.nCap
      let heap2b := 6 * F + D.nCap
      let heap3 := 4 * F + 5 * D.nCap + 5
      let stkFPtr := hp2a + heap2a + heap2b + 2 * F + 5 * D.nCap + 5
      let stkVPtr := stkFPtr + F
      ⌜args = [pG, pJ, pΩ, pPorts, pOVJ, cHPtr, extPtr, pCK, pRcap, hp2a, out3] ∧
        hp4 = hp2a + heap2a + heap2b + heap3 ∧
        0 < C_D.length ∧ C_D.length ≤ F ∧ D_algo.length = C_D.length ∧
        D.AlgoCycleValid R_cap f_in C_D D_algo⌝ *
      Assn.list pG D.G.encode * Assn.list pJ D.J.encode * Assn.list pΩ (encList D.Ω) *
      Assn.list pPorts (encLists D.portsList) * Assn.list pOVJ D.ownerVJ *
      Assn.list cHPtr (encList D.C) * Assn.list extPtr extArr * Assn.list pCK D.capKind *
      (pRcap ↦ F) *
      Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + F) (rendT1 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      Assn.list (pRcap + 1 + 3 * F) (rendLab R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      (pRcap + 2 + 4 * F ↦ R_cap.cells.length) *
      Assn.list (pRcap + 3 + 4 * F) (R_cap.cells.flatMap Cell.encode) *
      Assn.block hp2a (stkFPtr - hp2a) *
      Assn.list stkFPtr (C_D.map Fin.val) *
      Assn.block (stkFPtr + C_D.length) (F - C_D.length) *
      Assn.list stkVPtr D_algo *
      Assn.block (stkVPtr + D_algo.length) (F - D_algo.length) *
      Assn.list out3 [stkFPtr, stkVPtr, C_D.length]

private lemma stage23_free_split (hp2a nJ nCap F : ℕ) :
    Assn.free hp2a ((nJ + nCap + nCap) + (6 * F + nCap) + (4 * F + 5 * nCap + 5)) =
    Assn.free hp2a (nJ + nCap + nCap) *
    Assn.free (hp2a + (nJ + nCap + nCap)) (6 * F + nCap) *
    Assn.free (hp2a + (nJ + nCap + nCap) + (6 * F + nCap)) (4 * F + 5 * nCap + 5) := by
  rw [lift_free_split hp2a ((nJ + nCap + nCap) + (6 * F + nCap)) (4 * F + 5 * nCap + 5),
    lift_free_split hp2a (nJ + nCap + nCap) (6 * F + nCap)]
  have h : hp2a + ((nJ + nCap + nCap) + (6 * F + nCap)) =
      hp2a + (nJ + nCap + nCap) + (6 * F + nCap) := by wr_omega
  rw [h]

private lemma stage23_collapse_pre_stk {hp2a nJ nCap F : ℕ} {isMark isCompE t1Comp : List ℕ}
    (hm : isMark.length = nCap) (hce : isCompE.length = F) (ht1 : t1Comp.length = F) :
    let heap2a := nJ + nCap + nCap
    let heap2b := 6 * F + nCap
    Assn.block hp2a (nJ + nCap) * Assn.list (hp2a + nJ + nCap) isMark *
    Assn.block (hp2a + heap2a) (4 * F + nCap) *
    Assn.list (hp2a + heap2a + 4 * F + nCap) isCompE *
    Assn.list (hp2a + heap2a + 4 * F + nCap + F) t1Comp *
    Assn.block (hp2a + heap2a + heap2b) (2 * F + 5 * nCap + 5) ≤
    Assn.block hp2a (hp2a + heap2a + heap2b + 2 * F + 5 * nCap + 5 - hp2a) := by
  dsimp only
  have bm := lift_list_le_block_eq (a := hp2a + nJ + nCap) hm
  have bce := lift_list_le_block_eq (a := hp2a + (nJ + nCap + nCap) + 4 * F + nCap) hce
  have bt1 := lift_list_le_block_eq (a := hp2a + (nJ + nCap + nCap) + 4 * F + nCap + F) ht1
  calc _ ≤ Assn.block hp2a (nJ + nCap) * Assn.block (hp2a + nJ + nCap) nCap *
        Assn.block (hp2a + (nJ + nCap + nCap)) (4 * F + nCap) *
        Assn.block (hp2a + (nJ + nCap + nCap) + 4 * F + nCap) F *
        Assn.block (hp2a + (nJ + nCap + nCap) + 4 * F + nCap + F) F *
        Assn.block (hp2a + (nJ + nCap + nCap) + (6 * F + nCap)) (2 * F + 5 * nCap + 5) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (le_refl _) bm)
          (le_refl _)) bce) bt1) (le_refl _)
    _ = Assn.block hp2a (hp2a + (nJ + nCap + nCap) + (6 * F + nCap) + 2 * F + 5 * nCap + 5 - hp2a) := by
        rw [lift_block_merge (by wr_omega), lift_block_merge (by wr_omega), lift_block_merge (by wr_omega),
          lift_block_merge (by wr_omega), lift_block_merge (by wr_omega)]
        congr 1; wr_omega

set_option maxHeartbeats 1600000 in
theorem lift_run_phase23_meets {w : ℕ} {prog : Program} {f p2a p2b p3 : ℕ}
    (hproc : prog.procs[f]? = some (lift_run_phase23 p2a p2b p3))
    (hP2a : Meets w prog p2a ((lift_phase2aSpec w).withCost fun x _ =>
      75 * x.1.J.n + 75 * (encLists x.1.portsList).length + 35 * x.1.mC +
      150 * (x.2.cells.flatMap Cell.encode).length + 140 * x.2.cells.length + 350))
    (hP2b : Meets w prog p2b ((lift_phase2bSpec w).withCost fun x _ =>
      670 * x.2.2.1.map.F + 400))
    (hP3 : Meets w prog p3 ((lift_phase3Spec w).withCost fun x _ =>
      710 * x.2.2.1.map.F + 105 * x.1.nCap + 120 * x.1.Ω.length + 650)) :
    Meets w prog f ((lift_run_phase23Spec w).withCost fun x _ =>
      75 * x.1.J.n + 75 * (encLists x.1.portsList).length + 35 * x.1.mC +
      150 * (x.2.2.1.cells.flatMap Cell.encode).length + 140 * x.2.2.1.cells.length +
      1380 * x.2.2.1.map.F + 105 * x.1.nCap + 120 * x.1.Ω.length + 1600) := by
  sep_enter ⟨D, B_cap, R_cap, out3_0⟩ with hD hBG hR hDCS hDM hout3l
    hfitG hfitJ hfitΩ hfitPorts hfitOVJ hfitC hfitExt hfitCK hfitRc hfithp hfitOut3
    hFfit hclFit hnCapFit hw1
  wr_set F := R_cap.map.F
  have hGenc : D.G.encode = [D.G.n, D.G.m] ++ liftFlatPairs D.G.edges := graph_encode_eq_liftFlatPairs D.G
  have hJenc : D.J.encode = [D.J.n, D.J.m] ++ liftFlatPairs D.J.edges := graph_encode_eq_liftFlatPairs D.J
  have hGlen : 2 ≤ D.G.encode.length := by rw [hGenc]; simp
  have hJlen : 2 ≤ D.J.encode.length := by rw [hJenc]; simp
  have hG0 : D.G.encode[0]'(by wr_omega) = D.G.n := by simp [hGenc]
  have hJ0 : D.J.encode[0]'(by wr_omega) = D.J.n := by simp [hJenc]
  have hClen : 0 < (encList D.C).length := by simp [encList]
  have hC0 : (encList D.C)[0]'hClen = D.mC := rfl
  have hbase_eq : D.baseG = D.J.n + D.mC := rfl
  have hnCap_eq : D.nCap = D.baseG + D.G.n := rfl
  sep_apply (stage23_free_split hp2a D.J.n D.nCap F)
  sep_step; rw [hG0] at hnG; subst hnG
  sep_step; rw [hJ0] at hnJ; subst hnJ
  sep_step; rw [hC0] at hmC; subst hmC
  sep_step; change baseG = D.baseG at hbaseG; subst hbaseG
  sep_step; change nCap = D.nCap at hnCap; subst hnCap
  -- Call 1: `lift_phase2a`
  sep_step from (D, R_cap) with hisMark_len hisMark_iff
  focus
    subst hpMark
    sep_step; subst hhp2b
    -- Call 2: `lift_phase2b`
    sep_step from (D, B_cap, R_cap, isMark)
      with hCEl ht1Cl hCEiff hCE_t0 hCE_t2 ht1c_lt ht1c_eq hσ_cl hσ_inj hσ_cov ht2_t0
    focus
      subst hpCE
      sep_step; subst hF_1 -- F := mem[pRcap]
      sep_step; subst hpT1C
      sep_step; subst hhp3
      -- Call 3: `lift_phase3`
      sep_step from (D, B_cap, R_cap, isCompE, t1Comp, out3_0)
        with hCD_pos hCD_le hD_len hACV
      focus
        subst hhp4
        sep_apply stage23_collapse_pre_stk (hp2a := hp2a) (nJ := D.J.n) (nCap := D.nCap) (F := F)
          hisMark_len hCEl ht1Cl
        sep_step
        sep_exists pG, pJ, pΩ, pPorts, pOVJ, cHPtr, extPtr, pCK, pRcap, hp2a, out3, f_in, C_D, D_algo
        simp only [List.cons.injEq, and_true]; exact ⟨by wr_omega, by wr_omega⟩
    all_goals
      exact fun v hv => (hisMark_iff v hv).2

/-! ## Stage 3 wrapper: `lift_run_phase4_wrap` (header reads + `lift_phase4`) -/

/-- Stage 3 wrapper: loads `[stkF, stkV, lenD]` from `out3` and `nG, mG, nJ, mC, baseG`, then runs
`lift_phase4` and returns `hpEnd`. -/
wram_def lift_run_phase4_wrap (p4 : ℕ)
    (pG, pJ, cHPtr, capKind, capOrig, pRcap, rCapLen, hp4, out3, out2) {
  stkF := mem[out3]
  stkV := mem[out3 + 1]
  lenD := mem[out3 + 2]
  nG := mem[pG]
  mG := mem[pG + 1]
  nJ := mem[pJ]
  mC := mem[cHPtr]
  baseG := nJ + mC
  hpEnd := p4(pRcap, rCapLen, capKind, capOrig, nJ, baseG, nG, mG, stkF, stkV, lenD, hp4, out2)
  return hpEnd
}

def lift_run_phase4_wrapSpec (w : ℕ) : Spec (Phase4Input × ℕ × ℕ) where
  pre := fun (x, pStkF, pStkV) args =>
    ⨆ (pG : ℕ) (pJ : ℕ) (cHPtr : ℕ) (pCK : ℕ) (pCO : ℕ) (pRcap : ℕ)
      (hp4 : ℕ) (out3 : ℕ) (out2 : ℕ),
      let D := x.D; let B_cap := x.B_cap; let R_cap := x.R_cap
      let F := R_cap.map.F
      let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
      ⌜args = [pG, pJ, cHPtr, pCK, pCO, pRcap, R_cap.encode.length, hp4, out3, out2] ∧
        D.IsValid ∧ DiskBagGuarantees D.S_cap_algo B_cap ∧
        R_cap.IsRendition D.S_cap_algo ∧ DiskCellStructure D.S_cap_algo B_cap R_cap ∧
        IsDiskMap D.S_cap_algo B_cap R_cap ∧
        D.AlgoCycleValid R_cap x.f_in x.C_D x.D_algo ∧
        x.C_D.length = x.D_algo.length ∧ x.C_D.length ≤ F ∧ x.out2_0.length = 2 ∧
        pG + D.G.encode.length < 2 ^ w ∧ pJ + D.J.encode.length < 2 ^ w ∧
        cHPtr + (encList D.C).length < 2 ^ w ∧
        pRcap + R_cap.encode.length < 2 ^ w ∧
        pCK + D.capKind.length < 2 ^ w ∧ pCO + D.capOrig.length < 2 ^ w ∧
        pStkF + x.C_D.length < 2 ^ w ∧ pStkV + x.D_algo.length < 2 ^ w ∧
        hp4 + (6 * F + D.G.n + D.G.m + 2 + outCap) < 2 ^ w ∧
        out3 + 3 < 2 ^ w ∧ out2 + 2 < 2 ^ w ∧
        D.J.n < 2 ^ w ∧ D.baseG < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pG D.G.encode * Assn.list pJ D.J.encode * Assn.list cHPtr (encList D.C) *
      (pRcap ↦ F) *
      Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + F) (rendT1 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      Assn.list (pRcap + 1 + 3 * F) (rendLab R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      (pRcap + 2 + 4 * F ↦ R_cap.cells.length) *
      Assn.list (pRcap + 3 + 4 * F) (R_cap.cells.flatMap Cell.encode) *
      Assn.list pCK D.capKind * Assn.list pCO D.capOrig *
      Assn.list pStkF (x.C_D.map Fin.val) * Assn.list pStkV x.D_algo *
      Assn.list out3 [pStkF, pStkV, x.C_D.length] *
      Assn.free hp4 (6 * F + D.G.n + D.G.m + 2 + outCap) *
      Assn.list out2 x.out2_0
  post := fun (x, pStkF, pStkV) args ret =>
    ⨆ (pG : ℕ) (pJ : ℕ) (cHPtr : ℕ) (pCK : ℕ) (pCO : ℕ) (pRcap : ℕ)
      (hp4 : ℕ) (out3 : ℕ) (out2 : ℕ) (R_G : Rendition),
      let D := x.D; let R_cap := x.R_cap
      let F := R_cap.map.F
      let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
      let outBuf := hp4 + (6 * F + D.G.n + D.G.m + 2)
      ⌜args = [pG, pJ, cHPtr, pCK, pCO, pRcap, R_cap.encode.length, hp4, out3, out2] ∧
        ret = outBuf + outCap ∧
        R_G.encode.length ≤ outCap ∧
        R_G.IsRendition ⟨D.G, D.Ω⟩ ∧ R_G.IsCylindrical ∧
        R_G.DepthAtMost ⟨D.G, D.Ω⟩ (D.d + 2 * (D.s / 2) + 6)⌝ *
      Assn.list pG D.G.encode * Assn.list pJ D.J.encode * Assn.list cHPtr (encList D.C) *
      (pRcap ↦ F) *
      Assn.list (pRcap + 1) (rendT0 R_cap) *
      Assn.list (pRcap + 1 + F) (rendT1 R_cap) *
      Assn.list (pRcap + 1 + 2 * F) (rendT2 R_cap) *
      Assn.list (pRcap + 1 + 3 * F) (rendLab R_cap) *
      (pRcap + 1 + 4 * F ↦ R_cap.outer) *
      (pRcap + 2 + 4 * F ↦ R_cap.cells.length) *
      Assn.list (pRcap + 3 + 4 * F) (R_cap.cells.flatMap Cell.encode) *
      Assn.list pCK D.capKind * Assn.list pCO D.capOrig *
      Assn.list pStkF (x.C_D.map Fin.val) * Assn.list pStkV x.D_algo *
      Assn.list out3 [pStkF, pStkV, x.C_D.length] *
      Assn.block hp4 (6 * F + D.G.n + D.G.m + 2) *
      Assn.list outBuf R_G.encode *
      Assn.block (outBuf + R_G.encode.length) (outCap - R_G.encode.length) *
      Assn.list out2 [outBuf, R_G.encode.length]

set_option maxHeartbeats 1200000 in
theorem lift_run_phase4_wrap_meets {w : ℕ} {prog : Program} {f p4 : ℕ}
    (hproc : prog.procs[f]? = some (lift_run_phase4_wrap p4))
    (hP4 : Meets w prog p4 ((lift_phase4Spec w).withCost fun x _ =>
      720 * x.R_cap.map.F + 185 * (x.R_cap.cells.flatMap Cell.encode).length +
      70 * x.D.G.n + 70 * x.D.G.m + 950)) :
    Meets w prog f ((lift_run_phase4_wrapSpec w).withCost fun x _ =>
      720 * x.1.R_cap.map.F + 185 * (x.1.R_cap.cells.flatMap Cell.encode).length +
      70 * x.1.D.G.n + 70 * x.1.D.G.m + 1010) := by
  sep_enter ⟨x, pStkF, pStkV⟩ with hD hBG hR hDCS hDM hACV hDlen hCD_le hout2l
    hfitG hfitJ hfitC hfitRc hfitCK hfitCO hfitSF hfitSV hfithp hfitOut3 hfitOut2
    hJnFit hbaseFit hw1
  have hGenc : x.D.G.encode = [x.D.G.n, x.D.G.m] ++ liftFlatPairs x.D.G.edges :=
    graph_encode_eq_liftFlatPairs x.D.G
  have hJenc : x.D.J.encode = [x.D.J.n, x.D.J.m] ++ liftFlatPairs x.D.J.edges :=
    graph_encode_eq_liftFlatPairs x.D.J
  have hGlen : 2 ≤ x.D.G.encode.length := by rw [hGenc]; simp
  have hJlen : 2 ≤ x.D.J.encode.length := by rw [hJenc]; simp
  have hG0 : x.D.G.encode[0]'(by wr_omega) = x.D.G.n := by simp [hGenc]
  have hG1 : x.D.G.encode[1]'(by wr_omega) = x.D.G.m := by simp [hGenc]
  have hJ0 : x.D.J.encode[0]'(by wr_omega) = x.D.J.n := by simp [hJenc]
  have hClen : 0 < (encList x.D.C).length := by simp [encList]
  have hC0 : (encList x.D.C)[0]'hClen = x.D.mC := rfl
  sep_step; simp only [List.getElem_cons_zero] at hstkF; subst hstkF
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hstkV; subst hstkV
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlenD; subst hlenD
  sep_step; rw [hG0] at hnG; subst hnG
  sep_step; rw [hG1] at hmG; subst hmG
  sep_step; rw [hJ0] at hnJ; subst hnJ
  sep_step; rw [hC0] at hmC; subst hmC
  sep_step; change baseG = x.D.baseG at hbaseG; subst hbaseG
  sep_step from x with hRG_len_le hRG_rend hRG_cyl hRG_depth
  focus
    subst hhpEnd
    sep_run

/-! ## Stage 4 wrapper: `lift_run_post_disk` (Phases 2, 3, and 4) -/

/-- Stage 4 wrapper: reads `[cHPtr, extArr, capKind, capOrig, pRcap, rCapLen]` from `out6`, runs
`pRun23` (Phases 2a, 2b, 3) and `p4wrap` (Phase 4), and returns `hpEnd`. -/
wram_def lift_run_post_disk (pRun23 p4wrap : ℕ)
    (pG, pJ, pΩ, pPorts, pOVJ, out6, out3, out2, hp2a) {
  rCH := mem[out6]
  rExt := mem[out6 + 1]
  rCK := mem[out6 + 2]
  rCO := mem[out6 + 3]
  rRc := mem[out6 + 4]
  rRcL := mem[out6 + 5]
  hp4 := pRun23(pG, pJ, pΩ, pPorts, pOVJ, rCH, rExt, rCK, rRc, hp2a, out3)
  hpEnd := p4wrap(pG, pJ, rCH, rCK, rCO, rRc, rRcL, hp4, out3, out2)
  return hpEnd
}

/-- Ghost state bundle for `lift_run_post_diskSpec`, carrying the five pointers stored in `out6`
so `sep_step` instantiates them in O(1) without searching over heap atoms. -/
structure PostDiskInput where
  D : LiftInputData
  B_cap : Finset ℕ
  R_cap : Rendition
  out3_0 : List ℕ
  out2_0 : List ℕ
  cHPtr : ℕ
  extPtr : ℕ
  pCK : ℕ
  pCO : ℕ
  pRcap : ℕ

def lift_run_post_diskSpec (w : ℕ) : Spec PostDiskInput where
  pre := fun x args =>
    ⨆ (pG : ℕ) (pJ : ℕ) (pΩ : ℕ) (pPorts : ℕ) (pOVJ : ℕ)
      (out6 : ℕ) (out3 : ℕ) (out2 : ℕ) (hp2a : ℕ),
      let D := x.D; let B_cap := x.B_cap; let R_cap := x.R_cap
      let F := R_cap.map.F
      let extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
      let heap23 := (D.J.n + D.nCap + D.nCap) + (6 * F + D.nCap) + (4 * F + 5 * D.nCap + 5)
      let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
      let heap4 := 6 * F + D.G.n + D.G.m + 2 + outCap
      ⌜args = [pG, pJ, pΩ, pPorts, pOVJ, out6, out3, out2, hp2a] ∧
        D.IsValid ∧ DiskBagGuarantees D.S_cap_algo B_cap ∧
        R_cap.IsRendition D.S_cap_algo ∧ DiskCellStructure D.S_cap_algo B_cap R_cap ∧
        IsDiskMap D.S_cap_algo B_cap R_cap ∧
        x.out3_0.length = 3 ∧ x.out2_0.length = 2 ∧
        pG + D.G.encode.length < 2 ^ w ∧ pJ + D.J.encode.length < 2 ^ w ∧
        pΩ + (encList D.Ω).length < 2 ^ w ∧ pPorts + (encLists D.portsList).length < 2 ^ w ∧
        pOVJ + D.J.n < 2 ^ w ∧ x.cHPtr + (encList D.C).length < 2 ^ w ∧
        x.extPtr + D.k < 2 ^ w ∧ x.pCK + D.capKind.length < 2 ^ w ∧
        x.pCO + D.capOrig.length < 2 ^ w ∧ x.pRcap + R_cap.encode.length < 2 ^ w ∧
        out6 + 6 < 2 ^ w ∧ out3 + 3 < 2 ^ w ∧ out2 + 2 < 2 ^ w ∧
        hp2a + (heap23 + heap4) < 2 ^ w ∧
        F + 1 < 2 ^ w ∧ R_cap.cells.length + 1 < 2 ^ w ∧ D.nCap + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pG D.G.encode * Assn.list pJ D.J.encode * Assn.list pΩ (encList D.Ω) *
      Assn.list pPorts (encLists D.portsList) * Assn.list pOVJ D.ownerVJ *
      Assn.list x.cHPtr (encList D.C) * Assn.list x.extPtr extArr *
      Assn.list x.pCK D.capKind * Assn.list x.pCO D.capOrig *
      Assn.list x.pRcap R_cap.encode *
      Assn.list out6 [x.cHPtr, x.extPtr, x.pCK, x.pCO, x.pRcap, R_cap.encode.length] *
      Assn.list out3 x.out3_0 * Assn.list out2 x.out2_0 *
      Assn.free hp2a (heap23 + heap4)
  post := fun x args ret =>
    ⨆ (pG : ℕ) (pJ : ℕ) (pΩ : ℕ) (pPorts : ℕ) (pOVJ : ℕ)
      (out6 : ℕ) (out3 : ℕ) (out2 : ℕ) (hp2a : ℕ) (R_G : Rendition),
      let D := x.D; let R_cap := x.R_cap
      let F := R_cap.map.F
      let extArr := (List.range D.k).map fun i => if D.extFlag i then 1 else 0
      let heap23 := (D.J.n + D.nCap + D.nCap) + (6 * F + D.nCap) + (4 * F + 5 * D.nCap + 5)
      let outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
      let heap4 := 6 * F + D.G.n + D.G.m + 2 + outCap
      let outBuf := hp2a + heap23 + (6 * F + D.G.n + D.G.m + 2)
      ⌜args = [pG, pJ, pΩ, pPorts, pOVJ, out6, out3, out2, hp2a] ∧
        ret = hp2a + (heap23 + heap4) ∧
        R_G.encode.length ≤ outCap ∧
        R_G.IsRendition ⟨D.G, D.Ω⟩ ∧ R_G.IsCylindrical ∧
        R_G.DepthAtMost ⟨D.G, D.Ω⟩ (D.d + 2 * (D.s / 2) + 6)⌝ *
      Assn.list pG D.G.encode * Assn.list pJ D.J.encode * Assn.list pΩ (encList D.Ω) *
      Assn.list pPorts (encLists D.portsList) * Assn.list pOVJ D.ownerVJ *
      Assn.list x.cHPtr (encList D.C) * Assn.list x.extPtr extArr *
      Assn.list x.pCK D.capKind * Assn.list x.pCO D.capOrig *
      Assn.block x.pRcap R_cap.encode.length *
      Assn.list out6 [x.cHPtr, x.extPtr, x.pCK, x.pCO, x.pRcap, R_cap.encode.length] *
      Assn.block out3 3 *
      Assn.block hp2a (outBuf - hp2a) *
      Assn.list outBuf R_G.encode *
      Assn.block (outBuf + R_G.encode.length) (outCap - R_G.encode.length) *
      Assn.list out2 [outBuf, R_G.encode.length]

private lemma post_disk_collapse_hp2a {hp2a stkF lenC F hp4 nG mG : ℕ}
    {lStkF lStkV : List ℕ}
    (hSF : lStkF.length = lenC) (hSV : lStkV.length = lenC)
    (h6' : hp2a ≤ stkF) (h7 : lenC ≤ F) (h8 : stkF + F + F = hp4) :
    Assn.block hp2a (stkF - hp2a) *
    Assn.list stkF lStkF * Assn.block (stkF + lenC) (F - lenC) *
    Assn.list (stkF + F) lStkV * Assn.block (stkF + F + lenC) (F - lenC) *
    Assn.block hp4 (6 * F + nG + mG + 2) ≤
    Assn.block hp2a (hp4 + (6 * F + nG + mG + 2) - hp2a) := by
  have bSF := lift_list_le_block_eq (a := stkF) hSF
  have bSV := lift_list_le_block_eq (a := stkF + F) hSV
  calc _ ≤ Assn.block hp2a (stkF - hp2a) *
        Assn.block stkF lenC * Assn.block (stkF + lenC) (F - lenC) *
        Assn.block (stkF + F) lenC * Assn.block (stkF + F + lenC) (F - lenC) *
        Assn.block hp4 (6 * F + nG + mG + 2) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
          (le_refl _) bSF) (le_refl _)) bSV) (le_refl _)) (le_refl _)
    _ = Assn.block hp2a (hp4 + (6 * F + nG + mG + 2) - hp2a) := by
        rw [lift_block_merge (by wr_omega), lift_block_merge (by wr_omega), lift_block_merge (by wr_omega),
          lift_block_merge (by wr_omega), lift_block_merge (by wr_omega)]
        congr 1; wr_omega

set_option maxHeartbeats 1600000 in
theorem lift_run_post_disk_meets {w : ℕ} {prog : Program} {f pRun23 p4wrap : ℕ}
    (hproc : prog.procs[f]? = some (lift_run_post_disk pRun23 p4wrap))
    (hRun23 : Meets w prog pRun23 ((lift_run_phase23Spec w).withCost fun x _ =>
      75 * x.1.J.n + 75 * (encLists x.1.portsList).length + 35 * x.1.mC +
      150 * (x.2.2.1.cells.flatMap Cell.encode).length + 140 * x.2.2.1.cells.length +
      1380 * x.2.2.1.map.F + 105 * x.1.nCap + 120 * x.1.Ω.length + 1600))
    (hP4w : Meets w prog p4wrap ((lift_run_phase4_wrapSpec w).withCost fun x _ =>
      720 * x.1.R_cap.map.F + 185 * (x.1.R_cap.cells.flatMap Cell.encode).length +
      70 * x.1.D.G.n + 70 * x.1.D.G.m + 1010)) :
    Meets w prog f ((lift_run_post_diskSpec w).withCost fun x _ =>
      75 * x.D.J.n + 75 * (encLists x.D.portsList).length + 35 * x.D.mC +
      335 * (x.R_cap.cells.flatMap Cell.encode).length + 140 * x.R_cap.cells.length +
      2100 * x.R_cap.map.F + 105 * x.D.nCap + 120 * x.D.Ω.length +
      70 * x.D.G.n + 70 * x.D.G.m + 2700) := by
  sep_enter ⟨D, B_cap, R_cap, out3_0, out2_0, cHPtr, extPtr, pCK, pCO, pRcap⟩
    with hD hBG hR hDCS hDM hout3l hout2l
    hfitG hfitJ hfitΩ hfitPorts hfitOVJ hfitC hfitExt hfitCK hfitCO hfitRc
    hfitOut6 hfitOut3 hfitOut2 hfithp hFfit hclFit hnCapFit hw1
  wr_set F := R_cap.map.F
  have hbase_le : D.baseG ≤ D.nCap := Nat.le_add_right _ _
  have hJn_le : D.J.n ≤ D.baseG := Nat.le_add_right _ _
  wr_set heap23 := (D.J.n + D.nCap + D.nCap) + (6 * F + D.nCap) + (4 * F + 5 * D.nCap + 5)
  wr_set outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
  wr_set heap4 := 6 * F + D.G.n + D.G.m + 2 + outCap
  sep_apply lift_free_split hp2a heap23 heap4
  sep_apply rcap_list_split pRcap R_cap
  sep_step; simp only [List.getElem_cons_zero] at hrCH; subst rCH
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hrExt; subst rExt
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hrCK; subst rCK
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hrCO; subst rCO
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hrRc; subst rRc
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hrRcL; subst rRcL
  -- Call 1: `lift_run_phase23`
  sep_step from (D, B_cap, R_cap, out3_0) with hCD_pos hCD_le hD_len hACV
  focus
    subst hhp4
    -- Call 2: `lift_run_phase4_wrap`
    wr_set stkFPtr := hp2a + (D.J.n + D.nCap + D.nCap) + (6 * F + D.nCap) + 2 * F + 5 * D.nCap + 5
    sep_step from ((⟨D, B_cap, R_cap, f_in, C_D, D_algo, out2_0⟩ : Phase4Input), stkFPtr, stkFPtr + F)
      with hRG_len_le hRG_rend hRG_cyl hRG_depth
    focus
      subst hhpEnd
      sep_apply rcap_parts_le_block pRcap R_cap
      sep_apply post_disk_collapse_hp2a (hp2a := hp2a) (stkF := stkFPtr) (lenC := C_D.length)
        (F := F) (hp4 := hp2a + heap23) (nG := D.G.n) (mG := D.G.m)
        (by simp) hD_len (by wr_omega) hCD_le (by wr_omega)
      sep_apply lift_list_le_block_eq (a := out3)
        (l := [stkFPtr, stkFPtr + F, C_D.length]) (n := 3) rfl
      sep_step

/-! ## Top-level procedure `lift_main` and its correctness theorem -/

/-- Top-level word-RAM procedure for Lemma 8.7 (`Lift`): reads the 10-word input header at `inPtr`,
runs `pRun1Disk` (Phases 1a, 1b, `Disk`) and `pPostDisk` (Phases 2, 3, 4), leaving
`[outBuf, R_G.encode.length]` at `hp, hp + 1`, and returns `hpEnd`. -/
wram_def lift_main (pRun1Disk pPostDisk : ℕ) (s, d, inPtr, hp) {
  pG := mem[inPtr]
  pJ := mem[inPtr + 1]
  pΩ := mem[inPtr + 2]
  pPorts := mem[inPtr + 3]
  pOVG := mem[inPtr + 4]
  pOVJ := mem[inPtr + 5]
  pOEG := mem[inPtr + 6]
  pOEJ := mem[inPtr + 7]
  pBase := mem[inPtr + 8]
  pRJ := mem[inPtr + 9]
  out2 := hp
  out6 := hp + 2
  out3 := hp + 8
  hp1 := hp + 11
  hp2a := pRun1Disk(pG, pJ, pΩ, pPorts, pOVG, pOVJ, pOEG, pOEJ, pBase, pRJ, hp1, out6)
  hpEnd := pPostDisk(pG, pJ, pΩ, pPorts, pOVJ, out6, out3, out2, hp2a)
  return hpEnd
}

private lemma main_init_free_split (hp T r total1 rDisk : ℕ) (h : T + r = 11 + total1 + rDisk) :
    Assn.free hp (T + r) =
    Assn.list hp (List.replicate 2 0) *
    Assn.list (hp + 2) (List.replicate 6 0) *
    Assn.list (hp + 8) (List.replicate 3 0) *
    Assn.free (hp + 11) (total1 + rDisk) := by
  have h0 : T + r = (2 + 6 + 3) + (total1 + rDisk) := by wr_omega
  rw [h0,
    lift_free_split hp (2 + 6 + 3) (total1 + rDisk),
    lift_free_split hp (2 + 6) 3,
    lift_free_split hp 2 6]
  have h1 : hp + (2 + 6) = hp + 8 := by wr_omega
  have h2 : hp + (2 + 6 + 3) = hp + 11 := by wr_omega
  rw [h1, h2]; rfl

private lemma main_post_free_split (hp2a rDisk heapTail r : ℕ)
    (h : heapTail + r ≤ rDisk) :
    Assn.free hp2a rDisk =
    Assn.free hp2a heapTail *
    Assn.free (hp2a + heapTail) r *
    Assn.free (hp2a + heapTail + r) (rDisk - (heapTail + r)) := by
  have h0 : rDisk = (heapTail + r) + (rDisk - (heapTail + r)) := by wr_omega
  conv_lhs => rw [h0]
  rw [lift_free_split hp2a (heapTail + r) (rDisk - (heapTail + r)),
    lift_free_split hp2a heapTail r, Nat.add_assoc]

private lemma main_collapse_a {hp extPtr k ckPtr : ℕ}
    {l6 extArr ck : List ℕ}
    (h6 : l6.length = 6) (hext : extArr.length = k)
    (h1 : hp + 11 ≤ extPtr) (h2 : extPtr + k ≤ ckPtr) :
    Assn.list (hp + 2) l6 * Assn.block (hp + 8) 3 *
    Assn.block (hp + 11) (extPtr - (hp + 11)) *
    Assn.list extPtr extArr *
    Assn.block (extPtr + k) (ckPtr - (extPtr + k)) *
    Assn.list ckPtr ck ≤
    Assn.block (hp + 2) (ckPtr + ck.length - (hp + 2)) := by
  have b6 := lift_list_le_block_eq (a := hp + 2) h6
  have bext := lift_list_le_block_eq (a := extPtr) hext
  have bck := lift_list_le_block_eq (a := ckPtr) (l := ck) rfl
  calc _ ≤ Assn.block (hp + 2) 6 * Assn.block (hp + 8) 3 *
        Assn.block (hp + 11) (extPtr - (hp + 11)) *
        Assn.block extPtr k *
        Assn.block (extPtr + k) (ckPtr - (extPtr + k)) *
        Assn.block ckPtr ck.length :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' b6 (le_refl _))
          (le_refl _)) bext) (le_refl _)) bck
    _ = Assn.block (hp + 2) (ckPtr + ck.length - (hp + 2)) := by
        rw [lift_block_merge (by wr_omega), lift_block_merge (by wr_omega), lift_block_merge (by wr_omega),
          lift_block_merge (by wr_omega), lift_block_merge (by wr_omega)]
        congr 1; wr_omega

private lemma main_collapse_b {hp ckEnd coPtr pRcap rLen hp2a outBuf : ℕ}
    {co : List ℕ}
    (h0 : hp + 2 ≤ ckEnd) (h3' : ckEnd ≤ coPtr) (h4 : coPtr + co.length ≤ pRcap)
    (h5 : pRcap + rLen ≤ hp2a) (h6' : hp2a ≤ outBuf) :
    Assn.block (hp + 2) (ckEnd - (hp + 2)) *
    Assn.block ckEnd (coPtr - ckEnd) *
    Assn.list coPtr co *
    Assn.block (coPtr + co.length) (pRcap - (coPtr + co.length)) *
    Assn.block pRcap rLen *
    Assn.block (pRcap + rLen) (hp2a - (pRcap + rLen)) *
    Assn.block hp2a (outBuf - hp2a) ≤
    Assn.block (hp + 2) (outBuf - (hp + 2)) := by
  have bco := lift_list_le_block_eq (a := coPtr) (l := co) rfl
  calc _ ≤ Assn.block (hp + 2) (ckEnd - (hp + 2)) *
        Assn.block ckEnd (coPtr - ckEnd) *
        Assn.block coPtr co.length *
        Assn.block (coPtr + co.length) (pRcap - (coPtr + co.length)) *
        Assn.block pRcap rLen *
        Assn.block (pRcap + rLen) (hp2a - (pRcap + rLen)) *
        Assn.block hp2a (outBuf - hp2a) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
          (le_refl _) (le_refl _)) bco) (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _)
    _ = Assn.block (hp + 2) (outBuf - (hp + 2)) := by
        rw [lift_block_merge (by wr_omega), lift_block_merge (by wr_omega), lift_block_merge (by wr_omega),
          lift_block_merge (by wr_omega), lift_block_merge (by wr_omega), lift_block_merge (by wr_omega)]
        congr 1; wr_omega

private lemma lift_heap_tail_le {N C_disk s T r total1 nJ nCap nG mG F rLen
    heap1a heap1b diskBud : ℕ}
    (hT : T = 200 * ((s + 1) * (N + 1)) + 12000 * (C_disk * (N + 1)) + 6000 * (N + 1))
    (htot : total1 = 7 + heap1a + heap1b + diskBud)
    (hpref : 18 + heap1a + heap1b + diskBud ≤ T)
    (h1a : heap1a ≤ 2 * N)
    (h1b : heap1b ≤ 3 + 17 * N)
    (hdisk : diskBud ≤ 7 * (C_disk * (N + 1)))
    (hnJ : nJ ≤ N) (hnCap : nCap ≤ N) (hnG : nG + mG ≤ N)
    (hF : 4 * F ≤ 7 * (C_disk * (N + 1)))
    (hrLen : rLen ≤ 7 * (C_disk * (N + 1))) :
    ((nJ + nCap + nCap) + (6 * F + nCap) + (4 * F + 5 * nCap + 5)) +
      (6 * F + nG + mG + 2 + (2 * rLen + nG + mG + 10)) + r ≤
    T + r - (11 + total1) := by
  wr_omega

private lemma lift_main_cost_le {N C_disk s T : ℕ}
    {rjc k cHl portsL mJ mG lenΩ mC diskBud nJ cellEnc cellsL F nCap nG : ℕ}
    (hT : T = 200 * ((s + 1) * (N + 1)) + 12000 * (C_disk * (N + 1)) + 6000 * (N + 1))
    (hrjc : rjc ≤ N) (hk : k ≤ N) (hcHl : cHl ≤ N)
    (hports : portsL ≤ (s + 1) * (N + 1))
    (hmJ : mJ ≤ N) (hmG : mG ≤ N) (hlenΩ : lenΩ ≤ N) (hmC : mC ≤ N)
    (hdisk : diskBud ≤ 7 * (C_disk * (N + 1)))
    (hnJ : nJ ≤ N) (hcellEnc : cellEnc ≤ 7 * (C_disk * (N + 1)))
    (hcellsL : cellsL ≤ cellEnc)
    (hF : 4 * F ≤ 7 * (C_disk * (N + 1)))
    (hnCap : nCap ≤ N) (hnG : nG ≤ N) :
    (160 * rjc + 30 * k + 90 * cHl + 100 * portsL + 140 * mJ + 145 * mG +
      115 * lenΩ + 365 * mC + diskBud + 1100) +
    (75 * nJ + 75 * portsL + 35 * mC + 335 * cellEnc + 140 * cellsL +
      2100 * F + 105 * nCap + 120 * lenΩ + 70 * nG + 70 * mG + 2700) + 500 ≤ T := by
  wr_omega

private lemma lift_main_fits {w hp T r total1 heap1a heap1b diskBud maxM
    nJ mJ k lenΩ kLen oLen pRcap rLen hp2a heap23 heap4 F cellEnc clLen nCap N : ℕ}
    (hHeapFit : hp + T + r < 2 ^ w)
    (hNfit : N + 2 < 2 ^ w)
    (hnCap_le : nCap ≤ N)
    (htot : total1 = 7 + heap1a + heap1b + diskBud)
    (hpref : 18 + heap1a + heap1b + diskBud ≤ T)
    (h1a : heap1a = nJ + nJ + mJ + k)
    (h1b : heap1b = 3 + lenΩ + 4 * maxM)
    (hkLen : kLen ≤ maxM) (hoLen : oLen ≤ maxM)
    (hpRcap_lo : hp + 11 + 7 + heap1a + heap1b + 4 ≤ pRcap)
    (hpRcap_hi : pRcap + rLen ≤ hp2a)
    (hhp2a_hi : hp2a ≤ hp + 11 + 7 + heap1a + heap1b + diskBud)
    (hHeap_tail : (heap23 + heap4) + r ≤ T + r - (11 + total1))
    (hrLen_eq : rLen = 4 + 4 * F + cellEnc)
    (hcl_le : clLen ≤ cellEnc) :
    hp2a + (heap23 + heap4) ≤ hp + T ∧
    hp + 2 ≤ hp2a ∧
    hp2a + (heap23 + heap4) < 2 ^ w ∧
    F + 1 < 2 ^ w ∧
    clLen + 1 < 2 ^ w ∧
    nCap + 1 < 2 ^ w ∧
    (hp + 11 + 7 + nJ + nJ + mJ) + k < 2 ^ w ∧
    (hp + 11 + 7 + heap1a + 3 + lenΩ + 2 * maxM) + kLen < 2 ^ w ∧
    (hp + 11 + 7 + heap1a + 3 + lenΩ + 2 * maxM + maxM) + oLen < 2 ^ w ∧
    pRcap + rLen < 2 ^ w ∧
    (hp + 11 + 7 + heap1a + 3 + lenΩ + 2 * maxM) + kLen ≤
      (hp + 11 + 7 + heap1a + 3 + lenΩ + 2 * maxM + maxM) ∧
    (hp + 11 + 7 + heap1a + 3 + lenΩ + 2 * maxM + maxM) + oLen ≤ pRcap ∧
    hp + 2 + 6 < 2 ^ w ∧ hp + 8 + 3 < 2 ^ w ∧ hp + 2 < 2 ^ w ∧ 1 < 2 ^ w := by
  wr_omega

set_option maxHeartbeats 1600000 in
theorem lift_main_meets {w C_disk : ℕ} {prog : Program} {f pRun1Disk pPostDisk : ℕ}
    (hproc : prog.procs[f]? = some (lift_main pRun1Disk pPostDisk))
    (hRun1 : Meets w prog pRun1Disk ((lift_run_phase1_diskSpec w C_disk).withCost fun x _ =>
      160 * x.1.R_J.cells.length + 30 * x.1.k + 90 * x.1.cH.encode.length +
      100 * (encLists x.1.portsList).length + 140 * x.1.J.m + 145 * x.1.G.m +
      115 * x.1.Ω.length + 365 * x.1.mC + C_disk * (x.1.S_cap_algo.size + 1) + 1100))
    (hPost : Meets w prog pPostDisk ((lift_run_post_diskSpec w).withCost fun x _ =>
      75 * x.D.J.n + 75 * (encLists x.D.portsList).length + 35 * x.D.mC +
      335 * (x.R_cap.cells.flatMap Cell.encode).length + 140 * x.R_cap.cells.length +
      2100 * x.R_cap.map.F + 105 * x.D.nCap + 120 * x.D.Ω.length +
      70 * x.D.G.n + 70 * x.D.G.m + 2700)) :
    Meets w prog f (liftSpec w (fun s N => liftTimeConst C_disk s * (N + 1))) := by
  sep_enter ⟨D, ptrs, inPtr, hp, r⟩ with hD hsFit hdFit hFits hHeapFit
  rcases hFits with ⟨hNfit, hInFit, hfitG, hfitJ, hfitΩ, hfitPorts, hfitOVG, hfitOVJ,
    hfitOEG, hfitOEJ, hfitBase, hfitRJ⟩
  wr_set N := D.inputSize
  wr_set T := liftTimeConst C_disk D.s * (N + 1)
  wr_set maxM := D.J.m + D.G.m + D.Ω.length + 4 * D.mC
  wr_set heap1a := D.J.n + D.J.n + D.J.m + D.k
  wr_set heap1b := 3 + D.Ω.length + 4 * maxM
  wr_set diskBud := C_disk * (D.S_cap_algo.size + 1)
  obtain ⟨hT_eq, hmC_le, hΩ_le, hRJcells_le, hcH_le, hports_le, hm_le, hDisk_le,
    hnCap_le, hbase_le, hmaxM_le, hHeap_pref⟩ := lift_size_bounds D hD C_disk
  change T = 200 * ((D.s + 1) * (N + 1)) + 12000 * (C_disk * (N + 1)) + 6000 * (N + 1) at hT_eq
  change (encLists D.portsList).length ≤ (D.s + 1) * (N + 1) at hports_le
  change C_disk * (D.S_cap_algo.size + 1) ≤ 7 * (C_disk * (N + 1)) at hDisk_le
  change D.nCap ≤ N at hnCap_le
  change maxM ≤ 4 * N at hmaxM_le
  change 18 + heap1a + heap1b + diskBud ≤ T at hHeap_pref
  have hN_def : N = (D.G.n + D.G.m) + (D.J.n + D.J.m) + D.R_J.encode.length + D.k := rfl
  have hSN_pos : 1 ≤ (D.s + 1) * (N + 1) := by wr_nlinarith
  have hw_big : 6000 < 2 ^ w := by wr_omega
  have hInputUnpack : liftInputAssn inPtr ptrs D =
      Assn.list inPtr [ptrs.pG, ptrs.pJ, ptrs.pΩ, ptrs.pPorts, ptrs.pOVG, ptrs.pOVJ,
        ptrs.pOEG, ptrs.pOEJ, ptrs.pBase, ptrs.pRJ] *
      Assn.list ptrs.pG D.G.encode * Assn.list ptrs.pJ D.J.encode *
      Assn.list ptrs.pΩ (encList D.Ω) * Assn.list ptrs.pPorts (encLists D.portsList) *
      Assn.list ptrs.pOVG D.ownerVG * Assn.list ptrs.pOVJ D.ownerVJ *
      Assn.list ptrs.pOEG D.ownerEG * Assn.list ptrs.pOEJ D.ownerEJ *
      Assn.list ptrs.pBase D.baseJtoG * Assn.list ptrs.pRJ D.R_J.encode := rfl
  sep_apply hInputUnpack
  wr_set total1 := 7 + heap1a + heap1b + diskBud
  wr_set rDisk := T + r - (11 + total1)
  sep_apply main_init_free_split hp T r total1 rDisk (by wr_omega)
  sep_step; simp only [List.getElem_cons_zero] at hpG; subst hpG
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpJ; subst hpJ
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpΩ; subst hpΩ
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpPorts; subst hpPorts
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpOVG; subst hpOVG
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpOVJ; subst hpOVJ
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpOEG; subst hpOEG
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpOEJ; subst hpOEJ
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpBase; subst hpBase
  sep_step; simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpRJ; subst hpRJ
  sep_step -- out2 := hp
  sep_step -- out6 := hp + 2
  sep_step -- out3 := hp + 8
  sep_step -- hp1 := hp + 11
  -- Call 1: `lift_run_phase1_disk`
  sep_step from (D, List.replicate 6 0, rDisk)
    with hpRcap_lo hpRcap_hi hhp2a_hi hBG hR_rend hDCS hDM hRcap_le
  focus
    wr_set F := R_cap.map.F
    have hRcap_len_eq := rendition_encode_length_eq R_cap
    have hRcap_cells_le : R_cap.cells.length ≤ (R_cap.cells.flatMap Cell.encode).length :=
      cells_length_le_flatMap_encode R_cap.cells
    have hRcap_le' : R_cap.encode.length ≤ 7 * (C_disk * (N + 1)) := by
      simpa [Nat.mul_assoc] using hRcap_le
    have hKlen : D.capKind.length = D.G_cap_algo.m := by
      rw [← (phase1_S_cap_encode D).2.1, List.length_map, (phase1_S_cap_encode D).2.2.2.1]
    have hOlen : D.capOrig.length = D.G_cap_algo.m := by
      rw [← (phase1_S_cap_encode D).2.2.1, List.length_map, (phase1_S_cap_encode D).2.2.2.1]
    wr_set heap23 := (D.J.n + D.nCap + D.nCap) + (6 * F + D.nCap) + (4 * F + 5 * D.nCap + 5)
    wr_set outCap := 2 * R_cap.encode.length + D.G.n + D.G.m + 10
    wr_set heap4 := 6 * F + D.G.n + D.G.m + 2 + outCap
    have hF_le : 4 * F ≤ 7 * (C_disk * (N + 1)) := by wr_omega
    have hCellEnc_le : (R_cap.cells.flatMap Cell.encode).length ≤ 7 * (C_disk * (N + 1)) := by wr_omega
    have hHeap_tail : (heap23 + heap4) + r ≤ rDisk :=
      lift_heap_tail_le hT_eq rfl hHeap_pref (by wr_omega) (by wr_omega) hDisk_le
        (by wr_omega) hnCap_le (by wr_omega) hF_le hRcap_le'
    have hCost_le := lift_main_cost_le (rjc := D.R_J.cells.length) (k := D.k)
      (cHl := D.cH.encode.length) (portsL := (encLists D.portsList).length)
      (mJ := D.J.m) (mG := D.G.m) (lenΩ := D.Ω.length) (mC := D.mC)
      (diskBud := diskBud) (nJ := D.J.n) (cellEnc := (R_cap.cells.flatMap Cell.encode).length)
      (cellsL := R_cap.cells.length) (F := F) (nCap := D.nCap) (nG := D.G.n)
      hT_eq (le_trans hRJcells_le (by wr_omega)) (by wr_omega) (le_trans hcH_le (by wr_omega))
      hports_le (by wr_omega) (by wr_omega) (le_trans hΩ_le (by wr_omega)) (le_trans hmC_le (by wr_omega))
      hDisk_le (by wr_omega) hCellEnc_le hRcap_cells_le hF_le hnCap_le (by wr_omega)
    have hEnd_le_T : hp2a + (heap23 + heap4) ≤ hp + T ∧
        hp + 2 ≤ hp2a ∧
        hp2a + (heap23 + heap4) < 2 ^ w ∧
        F + 1 < 2 ^ w ∧
        R_cap.cells.length + 1 < 2 ^ w ∧
        D.nCap + 1 < 2 ^ w ∧
        (hp + 11 + 7 + D.J.n + D.J.n + D.J.m) + D.k < 2 ^ w ∧
        (hp + 11 + 7 + heap1a + 3 + D.Ω.length + 2 * maxM) + D.capKind.length < 2 ^ w ∧
        (hp + 11 + 7 + heap1a + 3 + D.Ω.length + 2 * maxM + maxM) + D.capOrig.length < 2 ^ w ∧
        pRcap + R_cap.encode.length < 2 ^ w ∧
        (hp + 11 + 7 + heap1a + 3 + D.Ω.length + 2 * maxM) + D.capKind.length ≤
          (hp + 11 + 7 + heap1a + 3 + D.Ω.length + 2 * maxM + maxM) ∧
        (hp + 11 + 7 + heap1a + 3 + D.Ω.length + 2 * maxM + maxM) + D.capOrig.length ≤ pRcap ∧
        hp + 2 + 6 < 2 ^ w ∧ hp + 8 + 3 < 2 ^ w ∧ hp + 2 < 2 ^ w ∧ 1 < 2 ^ w :=
      lift_main_fits hHeapFit hNfit hnCap_le rfl hHeap_pref rfl rfl (by wr_omega) (by wr_omega)
        hpRcap_lo hpRcap_hi hhp2a_hi hHeap_tail hRcap_len_eq hRcap_cells_le
    rcases hEnd_le_T with ⟨hEnd_le_T, hHp2_le_hp2a, hHp2a_tail_fit, hF_fit, hcl_fit, hnCap_fit,
      hExt_fit, hCK_fit, hCO_fit, hRcap_fit, hCK_le_co, hCO_le_rc,
      hOut6_fit, hOut3_fit, hOut2_fit, hw1⟩
    sep_apply main_post_free_split hp2a rDisk (heap23 + heap4) r hHeap_tail
    obtain ⟨rjPre, rjPost, hRJ_split, hrjPre_len⟩ := rj_encode_split_cH D hD
    have hRJ_cH_fit : ptrs.pRJ + (3 + 4 * D.R_J.map.F + ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode).length) +
        (encList D.C).length < 2 ^ w := by
      have hlen : D.R_J.encode.length = rjPre.length + (encList D.C).length + rjPost.length := by
        rw [hRJ_split]; simp [List.length_append]; wr_omega
      wr_omega
    sep_apply (congrArg (Assn.list ptrs.pRJ) hRJ_split)
    sep_apply Assn.list_append ptrs.pRJ (rjPre ++ encList D.C) rjPost
    sep_apply Assn.list_append ptrs.pRJ rjPre (encList D.C)
    have hPreAddr : ptrs.pRJ + rjPre.length =
        ptrs.pRJ + (3 + 4 * D.R_J.map.F + ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode).length) := by
      rw [hrjPre_len]
    rw [hPreAddr]
    -- Clear bulky size-bound inequalities so internal `omega` in `sep_step`/`sep_exists` stays fast:
    clear hT_eq hmC_le hΩ_le hRJcells_le hcH_le hports_le hm_le hDisk_le hnCap_le hbase_le
      hmaxM_le hHeap_pref hN_def hSN_pos hw_big hRcap_len_eq hRcap_cells_le hRcap_le hRcap_le'
      hF_le hCellEnc_le hHeap_tail hKlen hOlen hpRcap_lo hhp2a_hi hNfit hsFit hdFit hInFit
      hfitOVG hfitOEG hfitOEJ hfitBase hfitRJ hHeapFit
    -- Call 2: `lift_run_post_disk`
    wr_set cHPtr := ptrs.pRJ + (3 + 4 * D.R_J.map.F + ((D.R_J.cells.take D.R_J.center).flatMap Cell.encode).length)
    wr_set extPtr := hp + 11 + 7 + D.J.n + D.J.n + D.J.m
    wr_set hp1b_a := hp + 11 + 7 + heap1a
    wr_set ckPtr := hp1b_a + 3 + D.Ω.length + 2 * maxM
    wr_set coPtr := ckPtr + maxM
    sep_step from (⟨D, B_cap, R_cap, List.replicate 3 0, List.replicate 2 0,
        cHPtr, extPtr, ckPtr, coPtr, pRcap⟩ : PostDiskInput)
      with hRG_len_le hRG_rend hRG_cyl hRG_depth
    focus
      subst hhpEnd
      -- Reassemble `D.R_J.encode`:
      rw [← hPreAddr]
      sep_apply (Assn.list_append ptrs.pRJ rjPre (encList D.C)).symm
      sep_apply (Assn.list_append ptrs.pRJ (rjPre ++ encList D.C) rjPost).symm
      sep_apply (congrArg (Assn.list ptrs.pRJ) hRJ_split.symm)
      wr_set outBuf := hp2a + heap23 + (6 * F + D.G.n + D.G.m + 2)
      sep_apply (Assn.list_cons hp outBuf [R_G.encode.length])
      sep_apply (Assn.list_cons (hp + 1) R_G.encode.length [])
      sep_apply main_collapse_a (hp := hp) (extPtr := extPtr) (k := D.k)
        (ckPtr := ckPtr) rfl (by simp) (by wr_omega) (by wr_omega)
      sep_apply main_collapse_b (hp := hp) (ckEnd := ckPtr + D.capKind.length)
        (coPtr := coPtr) (pRcap := pRcap) (rLen := R_cap.encode.length)
        (hp2a := hp2a) (outBuf := outBuf)
        (by wr_omega) hCK_le_co hCO_le_rc hpRcap_hi (by wr_omega)
      sep_apply (show Assn.block (outBuf + R_G.encode.length) (outCap - R_G.encode.length) =
          Assn.block (outBuf + R_G.encode.length) (hp2a + (heap23 + heap4) - (outBuf + R_G.encode.length)) from by
        congr 1; wr_omega)
      dsimp only [liftSpec, liftInputAssn, LiftPtrs.toList]
      sep_step

public section

end

end MinorDecomp

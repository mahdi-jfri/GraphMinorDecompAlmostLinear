module

public import MinorDecomp.Nest.L107ChildEmitA
public import MinorDecomp.Nest.L107ChildEmitB
public import MinorDecomp.Nest.L107ChildEmitC
public import MinorDecomp.Nest.L107ChildEmitD
import WordRAM.Sep.Tactic

/-!
# Child Cylinder `encParts` Assembly Emitters (`L107ChildCylEmitAll`)

Straight-line Word-RAM assembly procedures that emit the entire `encParts` encoding of a child
cylinder from its prepared arrays, working purely on plain lists (independent of `BandKind`):

1. `l107EmitSites`: maps `topList` through `vInv` in forward (`rev = 0`) or reverse (`rev ≠ 0`)
   order.
2. `l107EmitCylP0To3`: writes the `encParts` header `[nParts, hdrLen]` and emits parts `0..3`
   (`meta`, child graph, society vertices, host rendition `R_c`) together with their 4 part-end
   offsets.
3. `l107EmitCylP4To8`: emits parts `4..8` (traced map `T_c.map`, outer/center flags, shrunk faces
   `sf.1`/`sf.2`, zero arc-choice array) together with their 5 part-end offsets.
4. `l107EmitCylTail`: emits the 6 variable-length part families (`ringsV`, `ringsE`, `raysV`,
   `raysE`, `masks`, `chords`) together with their `3*q + 2*nG + 1 + nSurv` part-end offsets.
5. `assn_encParts_three_split`: assembles the header, 3 end-offset slices, and 3 body slices into
   a single `Assn.list outP (encParts allParts)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 0. Three-part `encParts` assembly lemma -/

public section

lemma assn_encParts_three_split (outP : ℕ) (pA pB pC : List (List ℕ)) :
    let all := pA ++ pB ++ pC
    let hdrLen := all.length + 2
    let curA := hdrLen + pA.flatten.length
    let curB := curA + pB.flatten.length
    (outP ↦ all.length) * (outP + 1 ↦ hdrLen) *
      Assn.list (outP + 2) (partEnds hdrLen pA) *
      Assn.list (outP + 2 + pA.length) (partEnds curA pB) *
      Assn.list (outP + 2 + pA.length + pB.length) (partEnds curB pC) *
      Assn.list (outP + hdrLen) pA.flatten *
      Assn.list (outP + curA) pB.flatten *
      Assn.list (outP + curB) pC.flatten =
    Assn.list outP (encParts all) := by
  intro all hdrLen curA curB
  have hpe : partEnds hdrLen all =
      partEnds hdrLen pA ++ partEnds curA pB ++ partEnds curB pC := by
    simp only [all, partEnds_append, curA, curB, List.length_flatten, List.map_append,
      List.sum_append, Nat.add_assoc]
  have hhdr : (outP + 1 ↦ hdrLen) * Assn.list (outP + 2) (partEnds hdrLen pA) *
      Assn.list (outP + 2 + pA.length) (partEnds curA pB) *
      Assn.list (outP + 2 + pA.length + pB.length) (partEnds curB pC) =
      Assn.list (outP + 1) (partStarts hdrLen all) := by
    rw [← cons_partEnds, hpe, Assn.list_cons, Assn.list_append, Assn.list_append,
      List.length_append, partEnds_length, partEnds_length]
    have ha1 : outP + 1 + 1 = outP + 2 := by wr_omega
    have ha2 : outP + 1 + 1 + pA.length = outP + 2 + pA.length := by wr_omega
    have ha3 : outP + 1 + 1 + (pA.length + pB.length) = outP + 2 + pA.length + pB.length := by wr_omega
    rw [ha1, ha2, ha3]; simp only [mul_assoc]
  have hbody : Assn.list (outP + hdrLen) pA.flatten *
      Assn.list (outP + curA) pB.flatten *
      Assn.list (outP + curB) pC.flatten =
      Assn.list (outP + all.length + 2) all.flatten := by
    have hfl : all.flatten = pA.flatten ++ pB.flatten ++ pC.flatten := by
      simp [all, List.flatten_append]
    rw [hfl, Assn.list_append, Assn.list_append]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (congrArg (Assn.list · _) (by dsimp [hdrLen]; wr_omega))
      (congrArg (Assn.list · _) (by dsimp [curA, hdrLen]; wr_omega)))
      (congrArg (Assn.list · _) (by dsimp [curB, curA, hdrLen]; simp [List.length_append]; wr_omega))
  rw [← assn_encParts_assemble outP all, ← hhdr, ← hbody]
  simp only [mul_assoc]

end

/-! ## 1. `l107EmitSites`: forward or reversed mapped society vertex list -/

@[expose] public section

/-- Emit `(if rev = 0 then top else top.reverse).map (fun v => tbl.getD v 0)` at `dst`. -/
wram_def l107EmitSites (liftP revMapP : ℕ) (rev, topP, topLen, tblP, dst) {
  if rev == 0 {
    tmp := liftP(topP, topLen, tblP, dst)
  } else {
    tmp := revMapP(topP, tblP, dst, topLen)
  }
  return 0
}

def l107EmitSitesCost (len : ℕ) : ℕ := 65 * len + 45

def l107EmitSitesSpec (w : ℕ) : Spec (Bool × List ℕ × List ℕ) where
  pre := fun (rev, xs, tbl) args => ⨆ (src : ℕ) (pTbl : ℕ) (dst : ℕ),
    ⌜args = [rev.toNat, src, xs.length, pTbl, dst] ∧ 1 < 2 ^ w ∧
      (∀ x ∈ xs, x < tbl.length) ∧
      src + xs.length < 2 ^ w ∧ pTbl + tbl.length < 2 ^ w ∧ dst + xs.length < 2 ^ w⌝ *
    Assn.list src xs * Assn.list pTbl tbl * Assn.free dst xs.length
  post := fun (rev, xs, tbl) args ret => ⨆ (src : ℕ) (pTbl : ℕ) (dst : ℕ),
    ⌜args = [rev.toNat, src, xs.length, pTbl, dst] ∧ ret = 0⌝ *
    Assn.list src xs * Assn.list pTbl tbl *
    Assn.list dst ((if rev then xs.reverse else xs).map fun x => tbl.getD x 0)

end

public theorem l107EmitSites_meets {w : ℕ} {p : Program} {f liftP revMapP : ℕ}
    (hp : p.procs[f]? = some (l107EmitSites liftP revMapP))
    (hlift : Meets w p liftP ((l107LiftCycleSpec w).withCost fun x _ => l107LiftCycleCost x.1.length))
    (hrev : Meets w p revMapP ((l107CopyRevMapSpec w).withCost fun x _ => l107CopyRevMapCost x.1.length)) :
    Meets w p f ((l107EmitSitesSpec w).withCost fun x _ => l107EmitSitesCost x.2.1.length) := by
  sep_enter s with hw1 hdom hsrc htbl hdst
  rcases s with ⟨rev, xs, tbl⟩
  dsimp only [l107EmitSitesCost, l107LiftCycleCost, l107CopyRevMapCost] at *
  cases rev
  · simp only [Bool.toNat_false]
    sep_step
    sep_step from (xs, tbl)
    sep_step
  · simp only [Bool.toNat_true]
    sep_step
    sep_step from (xs, tbl)
    sep_step

/-! ## 2. `l107EmitCylP0To3`: header and parts 0..3 -/

@[expose] public section

/-- Write the `encParts` header `[nParts, hdrLen]`, emit parts `0..3` (`meta`, child graph,
society vertices, and host rendition `R_c`) together with their 4 part-end offsets at
`outP + 2 .. outP + 5`, and return the updated body cursor. -/
wram_def l107EmitCylP0To3 (liftP sitesP graphP nodeMapP survCellsP : ℕ)
    (nParts, q, nG, nCells, nSurv, vLen, eLen, rev, topLen, ctrPortsLen, vCtrLen, eCtrLen,
      Fc, outerF, ctrF, sphP, gEdgesP, eListP, vCtrP, eCtrP, vInvP, eInvP, survKsP, otnP,
      topP, ctrPortsP, rcT0P, rcT1P, rcT2P, rcLabP, outP) {
  hdrLen := nParts + 2
  mem[outP] := nParts
  mem[outP + 1] := hdrLen
  cur := hdrLen
  -- Part 0: [q, nG, 1 + nSurv]
  mem[outP + cur] := q
  mem[outP + cur + 1] := nG
  mem[outP + cur + 2] := 1 + nSurv
  cur := cur + 3
  mem[outP + 2] := cur
  -- Part 1: compacted child graph
  tmp := graphP(gEdgesP, eListP, eLen, vLen, vInvP, outP + cur)
  cur := cur + 2 + 2 * eLen
  mem[outP + 3] := cur
  -- Part 2: mapped society vertex list
  tmp := sitesP(rev, topP, topLen, vInvP, outP + cur)
  cur := cur + topLen
  mem[outP + 4] := cur
  -- Part 3: host rendition R_c
  tmp := nodeMapP(Fc, rcT0P, rcT1P, rcT2P, rcLabP, outP + cur)
  cur := cur + 1 + 4 * Fc
  mem[outP + cur] := outerF
  mem[outP + cur + 1] := 1 + nSurv
  cur := cur + 2
  mem[outP + cur] := ctrPortsLen
  tmp := liftP(ctrPortsP, ctrPortsLen, vInvP, outP + cur + 1)
  cur := cur + 1 + ctrPortsLen
  mem[outP + cur] := vCtrLen
  tmp := liftP(vCtrP, vCtrLen, vInvP, outP + cur + 1)
  cur := cur + 1 + vCtrLen
  mem[outP + cur] := eCtrLen
  tmp := liftP(eCtrP, eCtrLen, eInvP, outP + cur + 1)
  cur := cur + 1 + eCtrLen
  mem[outP + cur] := ctrF
  cur := cur + 1
  sLen := survCellsP(sphP, nCells, survKsP, nSurv, otnP, vInvP, eInvP, outP + cur)
  cur := cur + sLen
  mem[outP + cur] := 0
  cur := cur + 1
  mem[outP + 5] := cur
  return cur
}

structure L107EmitP0To3Input where
  nParts : ℕ
  q : ℕ
  nG : ℕ
  nCells : ℕ
  cells : List Cell
  sphParts : List (List ℕ)
  gEdges : List (ℕ × ℕ)
  vLen : ℕ
  eList : List ℕ
  rev : Bool
  top : List ℕ
  ctrPorts : List ℕ
  vCtr : List ℕ
  eCtr : List ℕ
  vInv : List ℕ
  eInv : List ℕ
  survKs : List ℕ
  otn : List ℕ
  rcT0 : List ℕ
  rcT1 : List ℕ
  rcT2 : List ℕ
  rcLab : List ℕ
  outerF : ℕ
  ctrF : ℕ
  bodyCap : ℕ

/-- The 4 parts `[p0, p1, p2, p3]` emitted by `l107EmitCylP0To3`. -/
def l107CylP0To3Parts (s : L107EmitP0To3Input) : List (List ℕ) :=
  let p0 := [s.q, s.nG, 1 + s.survKs.length]
  let p1 := s.vLen :: encPairs (s.eList.map fun e =>
    (s.vInv.getD (s.gEdges.getD e (0, 0)).1 0, s.vInv.getD (s.gEdges.getD e (0, 0)).2 0))
  let p2 := (if s.rev then s.top.reverse else s.top).map fun v => s.vInv.getD v 0
  let ctrCell : Cell := ⟨s.ctrPorts.map fun v => s.vInv.getD v 0,
    s.vCtr.map fun v => s.vInv.getD v 0, s.eCtr.map fun e => s.eInv.getD e 0, s.ctrF⟩
  let p3 := (s.rcT0.length :: (s.rcT0 ++ s.rcT1 ++ s.rcT2 ++ s.rcLab)) ++
    [s.outerF, 1 + s.survKs.length] ++ ctrCell.encode ++
    l107SurvCellsOut s.sphParts s.nCells s.cells s.survKs s.otn s.vInv s.eInv ++ [0]
  [p0, p1, p2, p3]

def l107EmitCylP0To3Cost (eLen topLen Fc ctrPortsLen vCtrLen eCtrLen survOutLen nSurv : ℕ) : ℕ :=
  95 * eLen + 65 * topLen + 80 * Fc + 50 * (ctrPortsLen + vCtrLen + eCtrLen) +
    200 * survOutLen + 220 * nSurv + 800

def l107EmitCylP0To3Spec (w : ℕ) : Spec L107EmitP0To3Input where
  pre := fun s args =>
    let sphW := encParts s.sphParts
    let gFlat := s.gEdges.flatMap fun p => [p.1, p.2]
    let ps := l107CylP0To3Parts s
    let hdrLen := s.nParts + 2
    ⨆ (sphP : ℕ) (gEdgesP : ℕ) (eListP : ℕ) (vCtrP : ℕ) (eCtrP : ℕ)
      (vInvP : ℕ) (eInvP : ℕ) (survKsP : ℕ) (otnP : ℕ) (topP : ℕ) (ctrPortsP : ℕ)
      (rcT0P : ℕ) (rcT1P : ℕ) (rcT2P : ℕ) (rcLabP : ℕ) (outP : ℕ),
      ⌜args = [s.nParts, s.q, s.nG, s.nCells, s.survKs.length, s.vLen, s.eList.length,
          s.rev.toNat, s.top.length, s.ctrPorts.length, s.vCtr.length, s.eCtr.length,
          s.rcT0.length, s.outerF, s.ctrF, sphP, gEdgesP, eListP, vCtrP, eCtrP,
          vInvP, eInvP, survKsP, otnP, topP, ctrPortsP, rcT0P, rcT1P, rcT2P, rcLabP, outP] ∧
        1 < 2 ^ w ∧
        s.rcT1.length = s.rcT0.length ∧ s.rcT2.length = s.rcT0.length ∧
        s.rcLab.length = s.rcT0.length ∧
        ps.flatten.length ≤ s.bodyCap ∧
        (∀ e ∈ s.eList, e < s.gEdges.length ∧
          (s.gEdges.getD e (0, 0)).1 < s.vInv.length ∧
          (s.gEdges.getD e (0, 0)).2 < s.vInv.length) ∧
        (∀ v ∈ s.top, v < s.vInv.length) ∧
        (∀ v ∈ s.ctrPorts, v < s.vInv.length) ∧
        (∀ v ∈ s.vCtr, v < s.vInv.length) ∧
        (∀ e ∈ s.eCtr, e < s.eInv.length) ∧
        (∀ k ∈ s.survKs,
          k < s.nCells ∧ k < s.cells.length ∧
          3 + s.nCells + k < s.sphParts.length ∧
          s.sphParts.getD (3 + k) [] = (s.cells.getD k ⟨[], [], [], 0⟩).encode ∧
          0 < (s.sphParts.getD (3 + s.nCells + k) []).length ∧
          (s.sphParts.getD (3 + s.nCells + k) []).getD 0 0 < s.otn.length ∧
          (∀ v ∈ (s.cells.getD k ⟨[], [], [], 0⟩).ports, v < s.vInv.length) ∧
          (∀ v ∈ (s.cells.getD k ⟨[], [], [], 0⟩).verts, v < s.vInv.length) ∧
          (∀ e ∈ (s.cells.getD k ⟨[], [], [], 0⟩).edges, e < s.eInv.length)) ∧
        sphP + sphW.length < 2 ^ w ∧ gEdgesP + gFlat.length < 2 ^ w ∧
        eListP + s.eList.length < 2 ^ w ∧ vCtrP + s.vCtr.length < 2 ^ w ∧
        eCtrP + s.eCtr.length < 2 ^ w ∧ vInvP + s.vInv.length < 2 ^ w ∧
        eInvP + s.eInv.length < 2 ^ w ∧ survKsP + s.survKs.length < 2 ^ w ∧
        otnP + s.otn.length < 2 ^ w ∧ topP + s.top.length < 2 ^ w ∧
        ctrPortsP + s.ctrPorts.length < 2 ^ w ∧
        outP + hdrLen + s.bodyCap < 2 ^ w ∧ 4 ≤ s.nParts ∧ 1 + s.survKs.length < 2 ^ w⌝ *
      Assn.list sphP sphW * Assn.list gEdgesP gFlat * Assn.list eListP s.eList *
      Assn.list vCtrP s.vCtr * Assn.list eCtrP s.eCtr *
      Assn.list vInvP s.vInv * Assn.list eInvP s.eInv *
      Assn.list survKsP s.survKs * Assn.list otnP s.otn *
      Assn.list topP s.top * Assn.list ctrPortsP s.ctrPorts *
      Assn.list rcT0P s.rcT0 * Assn.list rcT1P s.rcT1 *
      Assn.list rcT2P s.rcT2 * Assn.list rcLabP s.rcLab *
      Assn.free outP 6 * Assn.free (outP + hdrLen) s.bodyCap
  post := fun s args ret =>
    let sphW := encParts s.sphParts
    let gFlat := s.gEdges.flatMap fun p => [p.1, p.2]
    let ps := l107CylP0To3Parts s
    let hdrLen := s.nParts + 2
    ⨆ (sphP : ℕ) (gEdgesP : ℕ) (eListP : ℕ) (vCtrP : ℕ) (eCtrP : ℕ)
      (vInvP : ℕ) (eInvP : ℕ) (survKsP : ℕ) (otnP : ℕ) (topP : ℕ) (ctrPortsP : ℕ)
      (rcT0P : ℕ) (rcT1P : ℕ) (rcT2P : ℕ) (rcLabP : ℕ) (outP : ℕ),
      ⌜args = [s.nParts, s.q, s.nG, s.nCells, s.survKs.length, s.vLen, s.eList.length,
          s.rev.toNat, s.top.length, s.ctrPorts.length, s.vCtr.length, s.eCtr.length,
          s.rcT0.length, s.outerF, s.ctrF, sphP, gEdgesP, eListP, vCtrP, eCtrP,
          vInvP, eInvP, survKsP, otnP, topP, ctrPortsP, rcT0P, rcT1P, rcT2P, rcLabP, outP] ∧
        ret = hdrLen + ps.flatten.length⌝ *
      Assn.list sphP sphW * Assn.list gEdgesP gFlat * Assn.list eListP s.eList *
      Assn.list vCtrP s.vCtr * Assn.list eCtrP s.eCtr *
      Assn.list vInvP s.vInv * Assn.list eInvP s.eInv *
      Assn.list survKsP s.survKs * Assn.list otnP s.otn *
      Assn.list topP s.top * Assn.list ctrPortsP s.ctrPorts *
      Assn.list rcT0P s.rcT0 * Assn.list rcT1P s.rcT1 *
      Assn.list rcT2P s.rcT2 * Assn.list rcLabP s.rcLab *
      (outP ↦ s.nParts) * (outP + 1 ↦ hdrLen) *
      Assn.list (outP + 2) (partEnds hdrLen ps) *
      Assn.list (outP + hdrLen) ps.flatten *
      Assn.free (outP + hdrLen + ps.flatten.length) (s.bodyCap - ps.flatten.length)

end

public lemma l107_free_split_sub (p a b : ℕ) (h : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  have hb : b = a + (b - a) := by wr_omega
  conv_lhs => rw [hb]
  exact Assn.free_add' p a (b - a)

private lemma l107_free6_pts (p : ℕ) :
    Assn.free p 6 =
      (p ↦ 0) * (p + 1 ↦ 0) * (p + 2 ↦ 0) * (p + 3 ↦ 0) * (p + 4 ↦ 0) * (p + 5 ↦ 0) := by
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
    mul_one, ← mul_assoc]

set_option maxHeartbeats 800000 in
public theorem l107EmitCylP0To3_meets {w : ℕ} {p : Program}
    {f liftP sitesP graphP nodeMapP survCellsP : ℕ}
    (hp : p.procs[f]? = some (l107EmitCylP0To3 liftP sitesP graphP nodeMapP survCellsP))
    (hlift : Meets w p liftP ((l107LiftCycleSpec w).withCost fun x _ => l107LiftCycleCost x.1.length))
    (hsites : Meets w p sitesP ((l107EmitSitesSpec w).withCost fun x _ => l107EmitSitesCost x.2.1.length))
    (hgraph : Meets w p graphP ((l107EmitGraphSpec w).withCost fun s _ => l107EmitGraphCost s.eList.length))
    (hmap : Meets w p nodeMapP ((l107EmitNodeMapSpec w).withCost fun s _ => l107EmitNodeMapCost s.t0.length))
    (hsurv : Meets w p survCellsP ((l107EmitSurvCellsSpec w).withCost fun s _ =>
      l107EmitSurvCellsCost
        (l107SurvCellsOut s.sphParts s.nCells s.cells s.survKs s.otn s.vInv s.eInv).length
        s.survKs.length)) :
    Meets w p f ((l107EmitCylP0To3Spec w).withCost fun s _ =>
      l107EmitCylP0To3Cost s.eList.length s.top.length s.rcT0.length s.ctrPorts.length
        s.vCtr.length s.eCtr.length
        (l107SurvCellsOut s.sphParts s.nCells s.cells s.survKs s.otn s.vInv s.eInv).length
        s.survKs.length) := by
  sep_enter s with hw1 ht1L ht2L hlbL hcap hge htopD hcpD hvcD hecD hsurvD
    hsphP hgeP heLP hvcP hecP hvIP heIP hskP hotnP htopP hcpP houtP hnP4 hnS1
  rcases s with ⟨nParts, q, nG, nCells, cells, sphParts, gEdges, vLen, eList, rev, top,
    ctrPorts, vCtr, eCtr, vInv, eInv, survKs, otn, rcT0, rcT1, rcT2, rcLab, outerF, ctrF, bodyCap⟩
  dsimp only [l107EmitCylP0To3Cost, l107LiftCycleCost, l107EmitSitesCost, l107EmitGraphCost,
    l107EmitNodeMapCost, l107EmitSurvCellsCost] at *
  let Fc := rcT0.length
  let nSurv := survKs.length
  let hdrLen := nParts + 2
  let survOut := l107SurvCellsOut sphParts nCells cells survKs otn vInv eInv
  let edgesOut := eList.map fun e =>
    (vInv.getD (gEdges.getD e (0, 0)).1 0, vInv.getD (gEdges.getD e (0, 0)).2 0)
  let p0 := [q, nG, 1 + nSurv]
  let p1 := vLen :: encPairs edgesOut
  let p2 := (if rev then top.reverse else top).map fun v => vInv.getD v 0
  let ctrCell : Cell := ⟨ctrPorts.map fun v => vInv.getD v 0,
    vCtr.map fun v => vInv.getD v 0, eCtr.map fun e => eInv.getD e 0, ctrF⟩
  let mapW := Fc :: (rcT0 ++ rcT1 ++ rcT2 ++ rcLab)
  let p3 := mapW ++ [outerF, 1 + nSurv] ++ ctrCell.encode ++ survOut ++ [0]
  have hp1_len : p1.length = 2 + 2 * eList.length := by
    have hfm : ∀ ls : List (ℕ × ℕ), (ls.flatMap fun p => [p.1, p.2]).length = 2 * ls.length := by
      intro ls; induction ls with | nil => simp | cons a tl ih => simp [ih]; wr_omega
    simp only [p1, encPairs, List.length_cons, hfm, edgesOut, List.length_map]; wr_omega
  have hp2_len : p2.length = top.length := by cases rev <;> simp [p2]
  have hmap_len : mapW.length = 4 * Fc + 1 := by
    simp [mapW, Fc, ht1L, ht2L, hlbL]; wr_omega
  have hctr_len : ctrCell.encode.length = 4 + ctrPorts.length + vCtr.length + eCtr.length := by
    simp [ctrCell, Cell.encode, encList]; wr_omega
  have hp3_len : p3.length =
      (4 * Fc + 1) + 2 + (1 + ctrPorts.length) + (1 + vCtr.length) + (1 + eCtr.length) + 1 +
      survOut.length + 1 := by
    simp [p3, hmap_len, hctr_len]; wr_omega
  have hfl_len : (l107CylP0To3Parts ⟨nParts, q, nG, nCells, cells, sphParts, gEdges, vLen, eList,
      rev, top, ctrPorts, vCtr, eCtr, vInv, eInv, survKs, otn, rcT0, rcT1, rcT2, rcLab,
      outerF, ctrF, bodyCap⟩).flatten.length = 3 + p1.length + p2.length + p3.length := by
    simp [l107CylP0To3Parts, p1, p2, p3, edgesOut, ctrCell, mapW, survOut, Fc, nSurv]
    wr_omega
  have hfl_le : 3 + p1.length + p2.length + p3.length ≤ bodyCap := by wr_omega
  -- Split outP[0..5] and bodyCap
  sep_apply (l107_free6_pts outP)
  sep_step; sep_step; sep_step; sep_step
  -- Part 0 (3 words)
  sep_apply (l107_free_split_sub (outP + hdrLen) 3 bodyCap (by wr_omega))
  have hf3 : Assn.free (outP + hdrLen) 3 =
      (outP + hdrLen ↦ 0) * (outP + hdrLen + 1 ↦ 0) * (outP + hdrLen + 2 ↦ 0) := by
    simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
      mul_one, ← mul_assoc]
  sep_apply hf3
  sep_step; sep_step; sep_step; sep_step; (try subst cur); sep_step
  -- Part 1 (2 + 2 * eList.length words)
  let c1 := hdrLen + 3
  sep_apply (show Assn.free (outP + hdrLen + 3) (bodyCap - 3) =
      Assn.free (outP + c1) (2 + 2 * eList.length) *
      Assn.free (outP + (c1 + 2 + 2 * eList.length)) (bodyCap - 3 - (2 + 2 * eList.length)) by
    rw [show outP + hdrLen + 3 = outP + c1 by dsimp [c1]; wr_omega,
      l107_free_split_sub (outP + c1) (2 + 2 * eList.length) (bodyCap - 3) (by wr_omega)]
    congr 1; congr 1; wr_omega)
  sep_step from (⟨gEdges, eList, vLen, vInv⟩ : L107EmitGraphInput)
  sep_step; (try subst cur); sep_step
  -- Part 2 (top.length words)
  let c2 := c1 + 2 + 2 * eList.length
  sep_apply (show Assn.free (outP + c2) (bodyCap - 3 - (2 + 2 * eList.length)) =
      Assn.free (outP + c2) top.length *
      Assn.free (outP + (c2 + top.length)) (bodyCap - 3 - (2 + 2 * eList.length) - top.length) by
    rw [l107_free_split_sub (outP + c2) top.length _ (by wr_omega)]
    congr 1; congr 1; wr_omega)
  sep_step from (rev, top, vInv)
  sep_step; (try subst cur); sep_step
  -- Part 3: map (4*Fc+1) + [outerF, 1+nSurv] (2) + ctrCell + survOut + [0]
  let c3 := c2 + top.length
  let rem3 := bodyCap - 3 - (2 + 2 * eList.length) - top.length
  sep_apply (show Assn.free (outP + c3) rem3 =
      Assn.free (outP + c3) (4 * Fc + 1) *
      Assn.free (outP + (c3 + 1 + 4 * Fc)) (rem3 - (4 * Fc + 1)) by
    rw [l107_free_split_sub (outP + c3) (4 * Fc + 1) rem3 (by wr_omega)]
    congr 1; congr 1; wr_omega)
  sep_step from (⟨rcT0, rcT1, rcT2, rcLab⟩ : L107EmitNodeMapInput)
  sep_step; (try subst cur)
  let c3a := c3 + 1 + 4 * Fc
  let rem3a := rem3 - (4 * Fc + 1)
  sep_apply (show Assn.free (outP + c3a) rem3a =
      (outP + c3a ↦ 0) * (outP + c3a + 1 ↦ 0) *
      Assn.free (outP + (c3a + 2)) (rem3a - 2) by
    rw [l107_free_split_sub (outP + c3a) 2 rem3a (by wr_omega)]
    simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
      mul_one]
    exact congrArg (((outP + c3a ↦ 0) * (outP + c3a + 1 ↦ 0)) * ·)
      (congrArg (Assn.list · _) (by wr_omega)))
  sep_step; sep_step; sep_step; (try subst cur)
  -- ctrPorts
  let c3b := c3a + 2
  let rem3b := rem3a - 2
  sep_apply (show Assn.free (outP + c3b) rem3b =
      (outP + c3b ↦ 0) * Assn.free (outP + c3b + 1) ctrPorts.length *
      Assn.free (outP + (c3b + 1 + ctrPorts.length)) (rem3b - (1 + ctrPorts.length)) by
    rw [l107_free_split_sub (outP + c3b) (1 + ctrPorts.length) rem3b (by wr_omega),
      Assn.free_add' (outP + c3b) 1 ctrPorts.length]
    simp only [Assn.free, List.replicate_one, Assn.list_singleton, mul_assoc]
    congr 1; congr 1; congr 1; wr_omega)
  sep_step
  sep_step from (ctrPorts, vInv)
  sep_step; (try subst cur)
  -- vCtr
  let c3c := c3b + 1 + ctrPorts.length
  let rem3c := rem3b - (1 + ctrPorts.length)
  sep_apply (show Assn.free (outP + c3c) rem3c =
      (outP + c3c ↦ 0) * Assn.free (outP + c3c + 1) vCtr.length *
      Assn.free (outP + (c3c + 1 + vCtr.length)) (rem3c - (1 + vCtr.length)) by
    rw [l107_free_split_sub (outP + c3c) (1 + vCtr.length) rem3c (by wr_omega),
      Assn.free_add' (outP + c3c) 1 vCtr.length]
    simp only [Assn.free, List.replicate_one, Assn.list_singleton, mul_assoc]
    congr 1; congr 1; congr 1; wr_omega)
  sep_step
  sep_step from (vCtr, vInv)
  sep_step; (try subst cur)
  -- eCtr
  let c3d := c3c + 1 + vCtr.length
  let rem3d := rem3c - (1 + vCtr.length)
  sep_apply (show Assn.free (outP + c3d) rem3d =
      (outP + c3d ↦ 0) * Assn.free (outP + c3d + 1) eCtr.length *
      Assn.free (outP + (c3d + 1 + eCtr.length)) (rem3d - (1 + eCtr.length)) by
    rw [l107_free_split_sub (outP + c3d) (1 + eCtr.length) rem3d (by wr_omega),
      Assn.free_add' (outP + c3d) 1 eCtr.length]
    simp only [Assn.free, List.replicate_one, Assn.list_singleton, mul_assoc]
    congr 1; congr 1; congr 1; wr_omega)
  sep_step
  sep_step from (eCtr, eInv)
  sep_step; (try subst cur)
  -- ctrF
  let c3e := c3d + 1 + eCtr.length
  let rem3e := rem3d - (1 + eCtr.length)
  sep_apply (show Assn.free (outP + c3e) rem3e =
      (outP + c3e ↦ 0) * Assn.free (outP + (c3e + 1)) (rem3e - 1) by
    rw [l107_free_split_sub (outP + c3e) 1 rem3e (by wr_omega)]
    simp only [Assn.free, List.replicate_one, Assn.list_singleton]
    exact congrArg ((outP + c3e ↦ 0) * ·) (congrArg (Assn.list · _) (by wr_omega)))
  sep_step; sep_step; (try subst cur)
  -- surviving cells + trailing [0]
  let c3f := c3e + 1
  let rem3f := rem3e - 1
  sep_apply (show Assn.free (outP + c3f) rem3f =
      Assn.free (outP + c3f) survOut.length *
      (outP + (c3f + survOut.length) ↦ 0) *
      Assn.free (outP + (c3f + survOut.length + 1)) (rem3f - survOut.length - 1) by
    rw [l107_free_split_sub (outP + c3f) (survOut.length + 1) rem3f (by wr_omega),
      Assn.free_add' (outP + c3f) survOut.length 1]
    simp only [Assn.free, List.replicate_one, Assn.list_singleton, mul_assoc]
    congr 1; congr 1
    · congr 1; wr_omega
    · congr 1; wr_omega)
  sep_step from (⟨sphParts, nCells, cells, survKs, otn, vInv, eInv, survOut.length⟩ :
    L107EmitSurvCellsInput)
  (try subst sLen)
  sep_apply (show Assn.free (outP + c3f + survOut.length) (survOut.length - survOut.length) = 1 by
    simp)
  have hcur_lt : outP + (nParts + 2 + 3 + 2 + 2 * eList.length + top.length + 1 + 4 * rcT0.length +
      2 + 1 + ctrPorts.length + 1 + vCtr.length + 1 + eCtr.length + 1) +
      (l107SurvCellsOut sphParts nCells cells survKs otn vInv eInv).length + 1 < 2 ^ w := by
    change outP + c3f + survOut.length + 1 < 2 ^ w; wr_omega
  sep_step; (try subst cur); sep_step; sep_step; (try subst cur); sep_step
  -- Assemble header partEnds and body flatten
  have hpe_eq : (outP + 2 ↦ c1) * (outP + 3 ↦ c2) * (outP + 4 ↦ c3) *
      (outP + 5 ↦ c3f + survOut.length + 1) =
      Assn.list (outP + 2) (partEnds hdrLen [p0, p1, p2, p3]) := by
    simp only [partEnds, partStarts, List.tail_cons, Assn.list_cons, Assn.list_nil, mul_one,
      ← mul_assoc, show p0.length = 3 from rfl, hp1_len, hp2_len, hp3_len]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (congrArg (outP + 2 ↦ ·) (by wr_omega))
      (congrArg₂ (· ↦ ·) (by wr_omega) (by wr_omega)))
      (congrArg₂ (· ↦ ·) (by wr_omega) (by wr_omega)))
      (congrArg₂ (· ↦ ·) (by wr_omega) (by wr_omega))
  have hbody_eq :
      (outP + hdrLen ↦ q) * (outP + hdrLen + 1 ↦ nG) * (outP + hdrLen + 2 ↦ 1 + nSurv) *
      Assn.list (outP + c1) p1 * Assn.list (outP + c2) p2 *
      Assn.list (outP + c3) mapW * (outP + c3a ↦ outerF) * (outP + c3a + 1 ↦ 1 + nSurv) *
      (outP + c3b ↦ ctrPorts.length) * Assn.list (outP + c3b + 1) (ctrPorts.map fun v => vInv.getD v 0) *
      (outP + c3c ↦ vCtr.length) * Assn.list (outP + c3c + 1) (vCtr.map fun v => vInv.getD v 0) *
      (outP + c3d ↦ eCtr.length) * Assn.list (outP + c3d + 1) (eCtr.map fun e => eInv.getD e 0) *
      (outP + c3e ↦ ctrF) * Assn.list (outP + c3f) survOut *
      (outP + (c3f + survOut.length) ↦ 0) =
      Assn.list (outP + hdrLen) ([p0, p1, p2, p3].flatten) := by
    have hfl : [p0, p1, p2, p3].flatten =
        p0 ++ p1 ++ p2 ++ mapW ++ [outerF, 1 + nSurv] ++
        (ctrPorts.length :: ctrPorts.map fun v => vInv.getD v 0) ++
        (vCtr.length :: vCtr.map fun v => vInv.getD v 0) ++
        (eCtr.length :: eCtr.map fun e => eInv.getD e 0) ++
        [ctrF] ++ survOut ++ [0] := by
      simp [p3, ctrCell, Cell.encode, encList, List.append_assoc]
    rw [hfl]
    simp only [p0, Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one, mul_assoc,
      List.length_append, List.length_cons, List.length_nil, List.length_map,
      hp1_len, hp2_len, hmap_len]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl
      (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (· ↦ _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
        (congrArg (· ↦ _) (by wr_omega)))))))))))))))))
  have hrem_eq : Assn.free (outP + (c3f + survOut.length + 1)) (rem3f - survOut.length - 1) =
      Assn.free (outP + hdrLen + (l107CylP0To3Parts ⟨nParts, q, nG, nCells, cells, sphParts, gEdges,
          vLen, eList, rev, top, ctrPorts, vCtr, eCtr, vInv, eInv, survKs, otn, rcT0, rcT1, rcT2,
          rcLab, outerF, ctrF, bodyCap⟩).flatten.length)
        (bodyCap - (l107CylP0To3Parts ⟨nParts, q, nG, nCells, cells, sphParts, gEdges,
          vLen, eList, rev, top, ctrPorts, vCtr, eCtr, vInv, eInv, survKs, otn, rcT0, rcT1, rcT2,
          rcLab, outerF, ctrF, bodyCap⟩).flatten.length) := by
    rw [hfl_len]; congr 1 <;> wr_omega
  sep_apply hpe_eq
  sep_apply hbody_eq
  sep_apply hrem_eq
  sep_step
  have hL : [p0, p1, p2, p3].flatten.length = 3 + p1.length + p2.length + p3.length := by
    simp [p0]; wr_omega
  change c3f + survOut.length + 1 = hdrLen + [p0, p1, p2, p3].flatten.length
  wr_omega


end MinorDecomp

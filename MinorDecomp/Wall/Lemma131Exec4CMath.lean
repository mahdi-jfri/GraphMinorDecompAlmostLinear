module

public import MinorDecomp.Wall.Lemma131Exec4BMath
public import MinorDecomp.Wall.Lemma131RunPhase4C
import MinorDecomp.Wram.FastArithHook

/-!
# Stage-4C Executor Definitions, Specs, and Math Bridges (`l131Stage4C`) for Lemma 13.1

Defines the Stage-4C capacity helper (`l131CalcCapCP`), coordinators (`l131Stage4CHi`,
`l131Stage4C`), their space/cost functions, the final Lemma 13.1 mathematical postcondition
(`Lemma131WallOut`, quantified over every `T_work : TracedMap S_work R_work` and carrying the three
working-disk collapse-side facts of `L131CollapsePre`), the specifications (`l131CalcCapCPSpec`,
`l131Stage4CHiSpec`, `l131Stage4CSpec`), and the pure mathematical bridge (`S4C_Math`,
`s4c_math_facts`) invoking `lemma131_concrete_stage2_forall` for **Lemma 13.1** (`lem:wall-state`,
Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

@[expose] public section

/-! ## 1. Affine Instance, Space/Cost, and Procedures -/

/-- Total heap space consumed by Stage 4C (cycles, radial paths, and marked rows). -/
def l131Stage4CSpace (m σ n : ℕ) : ℕ :=
  l131RunPhase4RingsRadSpace m σ (l131CapCwork σ n) (l131CapP σ n)

/-- Total time budget for `l131Stage4C`. -/
def l131Stage4CCost (m σ n : ℕ) : ℕ :=
  100 + l131RunPhase4RingsRadCost m σ (6 * σ + 21) n + 280 + 260 + 300

/-- Compute `l131CapCwork σ n = 2 * σ * n + 2 * σ + 1`. -/
wram_def l131CalcCapCP (sigma, n) {
  sn := sigma * n
  capC := sn + sn; capC := capC + sigma; capC := capC + sigma; capC := capC + 1
  return capC
}

def l131CalcCapCPSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (σ, n) args =>
    ⌜args = [σ, n] ∧ l131CapCwork σ n < 2 ^ w⌝
  post := fun (σ, n) args ret =>
    ⌜args = [σ, n] ∧ ret = l131CapCwork σ n⌝

/-- Second half of Stage 4C: writes the 23-word Lemma 13.1 output header at `hp .. hp + 22`
via `l131WriteHeaderA` and `l131WriteHeaderB`, returning `0`. -/
wram_def l131Stage4CHi (hdrAP hdrBP : ℕ) (pCAHp, pS3A, pS3B, pS4A, pS4B, p4RR, hp) {
  pP3Tr := mem[pS3A + 0]; pP3P1 := mem[pS3A + 1]
  p3B1 := mem[pS3B + 0]; p3BE := mem[pS3B + 2]
  p4V := mem[pS4A + 2]
  p4E := mem[pS4B + 0]; p4Soc := mem[pS4B + 1]; p4Rend := mem[pS4B + 2]
  tmp := hdrAP(pCAHp, p3BE, p3B1, pP3Tr, pP3P1, p4Soc, hp)
  tmp := hdrBP(p4Rend, p4V, p4E, p4RR, hp)
  return 0
}

/-- Stage-4C coordinator: computes `capC` and `capP`, emits `encodeCycles C_work`,
`Transaction.encode P_work`, and `encList rows`, writes the 23-word header at `hp .. hp + 22`,
and returns `vEnd`. -/
wram_def l131Stage4C (calcCapCP ringsRadP hiP : ℕ)
    (pCAHp, pS2, pS3A, pS3B, pS4A, pS4B, p4RR, hp) {
  pWD := mem[pS2 + 0]; pP2A := mem[pS2 + 1]; pP2 := pP2A + 21
  n := mem[pP2A + 1]; sigma := mem[pP2 + 4]
  pP3Tr := mem[pS3A + 0]; p3BV := mem[pS3B + 1]; pVOut := p3BV + 10
  p4Post := mem[pS4A + 1]; p4V := mem[pS4A + 2]; p4E := mem[pS4B + 0]
  capC := calcCapCP(sigma, n); capP := capC + sigma
  vEnd := ringsRadP(pWD, pP2A, pP2, pP3Tr, pVOut, p4Post, p4V, p4E, capC, capP, p4RR)
  tmp := hiP(pCAHp, pS3A, pS3B, pS4A, pS4B, p4RR, hp)
  return vEnd
}

/-! ## 2. Stage-4C Specifications and Lemma 13.1 Mathematical Postcondition -/

structure L131Stage4CHiInput where
  (zCnt pZList pMz mW : ℕ)
  (outSph pePtrs outL outF1 outSoc outR vOut4 ePtrs outC outRR : List ℕ)
  (pCAHp pS3A pS3B pS4A pS4B p4RR hp : ℕ)
  (pP3Tr pP3P1 pNext3A p3B1 p3BV p3BE pNext3B p4P2 p4Post p4V pNext4A p4E p4Soc p4Rend pNext4B : ℕ)

def L131Stage4CHiInput.PreOk (w : ℕ) (u : L131Stage4CHiInput) : Prop :=
  1 < 2 ^ w ∧
  u.outSph.length = 2 ∧ u.pePtrs.length = 12 ∧ u.outL.length = 2 ∧
  u.outF1.length = 3 ∧ u.outSoc.length = 2 ∧ u.outR.length = 2 ∧
  u.vOut4.length = 4 ∧ u.ePtrs.length = 10 ∧ u.outC.length = 2 ∧ u.outRR.length = 4 ∧
  u.pCAHp + 3 < 2 ^ w ∧ u.pS3A + 3 < 2 ^ w ∧ u.pS3B + 4 < 2 ^ w ∧
  u.pS4A + 4 < 2 ^ w ∧ u.pS4B + 4 < 2 ^ w ∧
  u.p3BE + 23 < 2 ^ w ∧ u.p3B1 + 27 < 2 ^ w ∧ u.pP3Tr + 12 < 2 ^ w ∧
  u.pP3P1 + 18 < 2 ^ w ∧ u.p4Soc + 9 < 2 ^ w ∧ u.p4Rend + 26 < 2 ^ w ∧
  u.p4V + 14 < 2 ^ w ∧ u.p4E + 19 < 2 ^ w ∧ u.p4RR + 16 < 2 ^ w ∧
  u.hp + 23 < 2 ^ w

def l131Stage4CHiSpec (w : ℕ) : Spec L131Stage4CHiInput where
  pre := fun u args =>
    ⌜args = [u.pCAHp, u.pS3A, u.pS3B, u.pS4A, u.pS4B, u.p4RR, u.hp] ∧ u.PreOk w⌝ *
    (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz) *
    Assn.list u.pS3A [u.pP3Tr, u.pP3P1, u.pNext3A] *
    Assn.list u.pS3B [u.p3B1, u.p3BV, u.p3BE, u.pNext3B] *
    Assn.list u.pS4A [u.p4P2, u.p4Post, u.p4V, u.pNext4A] *
    Assn.list u.pS4B [u.p4E, u.p4Soc, u.p4Rend, u.pNext4B] *
    Assn.list (u.p3BE + 21) u.outSph * Assn.list (u.p3B1 + 15) u.pePtrs *
    Assn.list (u.pP3Tr + 10) u.outL * Assn.list (u.pP3P1 + 15) u.outF1 *
    Assn.list (u.p4Soc + 7) u.outSoc * Assn.list (u.p4Rend + 24) u.outR *
    Assn.list (u.p4V + 10) u.vOut4 * Assn.list (u.p4E + 8) u.ePtrs *
    Assn.list (u.p4E + 18) [u.mW] * Assn.list (u.p4RR + 10) u.outC *
    Assn.list (u.p4RR + 12) u.outRR * Assn.free u.hp 23
  post := fun u args ret =>
    ⌜args = [u.pCAHp, u.pS3A, u.pS3B, u.pS4A, u.pS4B, u.p4RR, u.hp] ∧ ret = 0⌝ *
    Assn.list u.hp [u.zCnt, u.pZList, u.pMz, 1,
      u.outSph.getD 0 0, u.outSph.getD 1 0, u.pePtrs.getD 2 0, u.outL.getD 1 0,
      u.outF1.getD 1 0, u.outF1.getD 2 0, u.outSoc.getD 0 0, u.outSoc.getD 1 0,
      u.outR.getD 0 0, u.outR.getD 1 0, u.vOut4.getD 0 0, u.vOut4.getD 1 0,
      u.ePtrs.getD 1 0, u.mW, u.outC.getD 0 0, u.outC.getD 1 0,
      u.outRR.getD 0 0, u.outRR.getD 1 0, u.outRR.getD 2 0]

/-- All mathematical conclusions of **Lemma 13.1** (`MinorDecomp/Wall/Lemma131.lean`),
quantified over every traced map `T_work : TracedMap S_work R_work`, together with the three
working-disk collapse-side facts required by `L131CollapsePre`
(`MinorDecomp/Wall/L131CollapseMath.lean`). -/
def Lemma131WallOut {G : Graph} {σ hW : ℕ} (hσ : 10 ≤ σ) (W : Wall G hW hW)
    (Z : Finset ℕ) (R_sph : SurfaceRendition) (Γ_work_sph : List (Fin R_sph.map.F))
    (f_e f_ext : Fin R_sph.map.F) (S_work : Society) (R_work : Rendition)
    (vs_work : List ℕ) (edges_work : List (Fin G.m))
    (C_work : Fin σ → Cycle) (P_work : Fin σ → Path) (rows : Fin (3 * σ + 4) → Fin hW) : Prop :=
  let Ω_work := Γ_work_sph.filterMap R_sph.map.lab
  ∃ (hR_work : R_work.IsRendition S_work) (hCyl_work : R_work.IsCylindrical),
    ∀ (T_work : TracedMap S_work R_work),
      ∃ (hNest : T_work.IsNest hR_work C_work),
        let Γ_work : Fin σ → List (Fin T_work.map.F) := fun i =>
          T_work.fullTrace hR_work (hNest.grounded i) (hNest.avoids_center i)
        R_sph.IsRenditionOff G Z ∧ R_sph.map.eulerChar = 2 ∧
        R_sph.map.toMap.IsCycle Γ_work_sph ∧
        ¬ R_sph.map.toMap.SameFaceSide Γ_work_sph f_e f_ext ∧
        (∀ c ∈ R_sph.cells, ∀ hc : c.face < R_sph.map.F,
          R_sph.map.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ → c.IsOrdinary) ∧
        R_work.center = 0 ∧
        vs_work.Nodup ∧ (∀ v ∈ vs_work, v ∈ Finset.range G.n \ Z) ∧
        S_work.graph.n = vs_work.length ∧
        edges_work.Nodup ∧
        S_work.graph.edges = edges_work.map (fun e => (vs_work.idxOf (G.edge e).1, vs_work.idxOf (G.edge e).2)) ∧
        S_work.sites = Ω_work.map vs_work.idxOf ∧
        (∀ a b : Fin σ, a ≠ b → Disjoint {v | v ∈ (P_work a).verts} {v | v ∈ (P_work b).verts}) ∧
        (∀ (arcChoice : Fin R_work.cells.length → Bool) (k : Fin σ),
          T_work.IsOrthogonal arcChoice (by wr_omega : 0 < σ) Γ_work C_work (P_work k)) ∧
        (∀ k : Fin σ, (P_work k).last ∈ (R_work.cells[R_work.center]'hCyl_work.1).ports) ∧
        (∀ k : Fin σ, ∃ (a₀ a₁ : Fin σ → ℕ),
          (∀ i : Fin σ, a₀ i ≤ a₁ i ∧ a₁ i < (P_work k).verts.length ∧
            (∀ t : Fin (P_work k).verts.length, (P_work k).verts[t] ∈ (C_work i).verts ↔ a₀ i ≤ t.1 ∧ t.1 ≤ a₁ i) ∧
            (∀ t : Fin (P_work k).edges.length, (P_work k).edges[t] ∈ (C_work i).edges ↔ a₀ i ≤ t.1 ∧ t.1 < a₁ i)) ∧
          (∀ i j : Fin σ, i < j → a₁ j < a₀ i)) ∧
        (∀ a b : Fin σ, a < b → S_work.sites.idxOf (P_work a).first < S_work.sites.idxOf (P_work b).first) ∧
        Function.Injective rows ∧
        (∀ m : Fin (3 * σ + 4),
          ∃ v ∈ Ω_work, v ∈ W.rowVerts (rows m).1 ∧
            ∃ c ∈ R_sph.cells, ∃ hc : c.face < R_sph.map.F,
              R_sph.map.toMap.SameFaceSide Γ_work_sph f_ext ⟨c.face, hc⟩ ∧
              c.IsOrdinary ∧ v ∈ c.ports) ∧
        (∀ c ∈ Γ_work_sph, ∃ v, R_sph.map.lab c = some v) ∧
        (∀ v : ℕ, v ∈ vs_work ↔
          v ∈ Finset.range G.n \ Z ∧
            ((∃ z : Fin R_sph.map.F, R_sph.map.lab z = some v ∧
                (R_sph.map.toMap.SameFaceSide Γ_work_sph f_e z ∨
                 R_sph.map.toMap.SameFaceSide Γ_work_sph f_e (R_sph.map.t2 z))) ∨
             ∃ c ∈ R_sph.cells, ∃ hc : c.face < R_sph.map.F,
               R_sph.map.toMap.SameFaceSide Γ_work_sph f_e ⟨c.face, hc⟩ ∧ v ∈ c.verts)) ∧
        (∀ e : Fin G.m, e ∈ edges_work ↔
          ∃ c ∈ R_sph.cells, ∃ hc : c.face < R_sph.map.F,
            R_sph.map.toMap.SameFaceSide Γ_work_sph f_e ⟨c.face, hc⟩ ∧ e.1 ∈ c.edges)

/-- Input bundle for Stage 4C. -/
structure L131Stage4CInput where
  s : L131Stage3BInput
  o4 : L131Stage4AOut s
  (pS4A pS4B p4RR hp hW : ℕ)
  W : Wall s.u.G hW hW
  hr0_le : claim13AR0 s.u.p (6 * s.u.σ + 21) s.u.a₀.1 + 2 + (6 * s.u.σ + 21) ≤ hW
  hr0_sub : ∀ i < 6 * s.u.σ + 21,
    (candSubwallInterior (by have := s.u.hσ; wr_omega : 3 ≤ 6 * s.u.σ + 21) s.u.W₀ s.u.a₀).rowVerts i ⊆
      W.rowVerts (claim13AR0 s.u.p (6 * s.u.σ + 21) s.u.a₀.1 + 2 + i)

noncomputable def L131Stage4CInput.C_work (x : L131Stage4CInput) : Fin x.s.u.σ → Cycle :=
  fun i => layerLiftedCycle x.s.u.d x.o4.vToWork x.o4.eToWork (4 + i.1)

noncomputable def L131Stage4CInput.P_work (x : L131Stage4CInput) : Fin x.s.u.σ → Path :=
  fun k => radialTrimmedPath x.s.u.d (List.range x.s.u.G.m) x.o4.onW x.s.o.omM
    x.o4.vToWork x.o4.eToWork ((2 * x.s.u.σ + 6) - k.1) x.s.u.σ

def L131Stage4CInput.rows (x : L131Stage4CInput) : Fin (3 * x.s.u.σ + 4) → Fin x.hW :=
  fun m => ⟨x.s.u.d.rInt + (x.s.u.σ + 7) + m.1, by
    have := x.hr0_le
    have hr : x.s.u.d.rInt = claim13AR0 x.s.u.p (6 * x.s.u.σ + 21) x.s.u.a₀.1 + 2 := rfl
    have := m.2; wr_omega⟩

def l131Stage4CSpec (w : ℕ) : Spec L131Stage4CInput where
  pre := fun x args =>
    let s := x.s; let u := s.u; let o := s.o; let o4 := x.o4
    let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length; let oeLen := u.origE.length
    let h := 6 * u.σ + 21; let lenE := o.Γ_e.length; let lenW := o.Γ_w.length
    let kSph := o.keptSphIdxs.length; let fSph := o.M_sph.F
    ⌜args = [u.pCAHp, u.pBuf, s.pS3A, s.pS3B, x.pS4A, x.pS4B, x.p4RR, x.hp] ∧ 1 < 2 ^ w ∧
      u.d.Fits w ∧
      u.Z.card = u.zCnt ∧
      (∀ i : Fin u.zCnt, u.zList.getD i.1 0 ∈ u.Z) ∧
      Function.Injective (fun i : Fin u.zCnt => u.zList.getD i.1 0) ∧
      u.pCAHp + 3 < 2 ^ w ∧
      u.d.rInt + 4 * u.σ + 11 < 2 ^ w ∧ 2 * u.σ + 14 < 2 ^ w ∧
      u.pG + u.G.encode.length < 2 ^ w ∧
      u.pBuf + l131Stage2Space u.G.n u.G.m oeLen rLen nC < 2 ^ w ∧
      s.pS3A + l131Stage3ASpace u.G.n h o.T.map.F < 2 ^ w ∧
      s.pS3B + l131Stage3BSpace lenE lenW nC u.G.n u.G.m rLen < 2 ^ w ∧
      x.pS4A + l131Stage4ASpace lenW u.G.n kSph nC fSph < 2 ^ w ∧
      x.pS4B + l131Stage4BSpace u.G.n u.G.m rLen o4.annIdxs.length < 2 ^ w ∧
      x.p4RR + l131Stage4CSpace u.G.m u.σ u.G.n < 2 ^ w ∧
      x.hp + 23 < 2 ^ w⌝ *
    l131Stage4BOutAssn s o4 x.pS4A x.pS4B *
    Assn.free x.hp 23 *
    Assn.free x.p4RR (l131Stage4CSpace u.G.m u.σ u.G.n)
  post := fun x args ret =>
    let s := x.s; let u := s.u; let o := s.o; let o4 := x.o4
    let nC := u.s₀.R.cells.length
    let lenE := o.Γ_e.length; let lenW := o.Γ_w.length
    let kSph := o.keptSphIdxs.length; let fSph := o.M_sph.F
    let kAnn := o4.annIdxs.length
    let capS := l131CapS u.G.n u.G.m
    let capC := l131CapCwork u.σ u.G.n; let capP := l131CapP u.σ u.G.n
    let p3B1 := s.pS3B + 4
    let p3BV := p3B1 + l131RunPhase3SphPESpace lenE lenW nC u.G.m
    let p3BE := p3BV + l131RunPhase3SphVSpace u.G.n
    let pGws := p3B1 + 29 + 4 + lenE
    let pRsph := p3BE + 23
    let p4P2 := x.pS4A + 4
    let p4Post := p4P2 + l131RunPhase4Peel2Space u.G.n fSph
    let p4V := p4Post + l131RunPhase4PostSpace lenW u.G.n kSph nC
    let pVsW := p4V + 14 + u.G.n
    let p4E := x.pS4B + 4
    let p4Soc := p4E + l131RunPhase4EdgesSpace u.G.m kAnn capS
    let p4Rend := p4Soc + 9
    let pEW := p4E + 19 + u.G.m
    let pSwork := pEW + u.G.m + u.G.m + u.G.m + 3 + (kAnn + 2) + (kAnn + 1) + u.G.m
    let pRwork := p4Rend + 26
    let pCwork := x.p4RR + 16
    let pPwork := pCwork + capC + u.G.m + 4
    let pRows := pPwork + capP
    let encC := encodeCycles (List.ofFn x.C_work)
    let encP := Transaction.encode ⟨List.ofFn x.P_work⟩
    let encR := encList (List.ofFn fun m => (x.rows m).1)
    ⌜args = [u.pCAHp, u.pBuf, s.pS3A, s.pS3B, x.pS4A, x.pS4B, x.p4RR, x.hp] ∧
      ret = x.p4RR + l131Stage4CSpace u.G.m u.σ u.G.n ∧
      Lemma131WallOut u.hσ x.W u.Z o.R_sph o.Γ_work_sph o.f_e o.f_ext
        o4.S_work o4.R_work o4.vs_work o4.edges_work x.C_work x.P_work x.rows⌝ *
    Assn.list u.pG u.G.encode *
    Assn.list u.pZList u.zList *
    Assn.list u.pMz u.mz *
    Assn.list x.hp [u.zCnt, u.pZList, u.pMz, 1,
      pRsph, o.R_sph.encode.length, pGws, o.Γ_work_sph.length, o.f_e.1, o.f_ext.1,
      pSwork, o4.S_work.encode.length, pRwork, o4.R_work.encode.length,
      pVsW, o4.vs_work.length, pEW, o4.edges_work.length,
      pCwork, encC.length, pPwork, encP.length, pRows] *
    Assn.list pRsph o.R_sph.encode *
    Assn.list pGws (o.Γ_work_sph.map Fin.val) *
    Assn.list pSwork o4.S_work.encode *
    Assn.list pRwork o4.R_work.encode *
    Assn.list pVsW o4.vs_work *
    Assn.list pEW (o4.edges_work.map Fin.val) *
    Assn.list pCwork encC *
    Assn.list pPwork encP *
    Assn.list pRows encR

/-! ## 3. Pure Mathematical Bridges for Stage 4C -/

structure S4C_Math (x : L131Stage4CInput) : Prop where
  hWall : Lemma131WallOut x.s.u.hσ x.W x.s.u.Z x.s.o.R_sph x.s.o.Γ_work_sph x.s.o.f_e x.s.o.f_ext
    x.o4.S_work x.o4.R_work x.o4.vs_work x.o4.edges_work x.C_work x.P_work x.rows
  hRings_pre : ∀ r < x.s.u.σ,
    let d := x.s.u.d; let cs := layerCoords d.h (r + 4)
    WallCoordCycleValid d.gHV d.gHE d.gVV d.gVE x.o4.eToWork d.Q d.rInt d.jInt
      (cs.map Prod.fst) (cs.map Prod.snd) ∧
    (layerRawEs d x.o4.eToWork (r + 4)).length ≤ x.s.u.G.n + 1 ∧
    (∀ v ∈ layerRawVs d (r + 4), v < x.o4.vToWork.length)
  hRad_pre : ∀ (pWD pBuf : ℕ) (pOnW pOnE pVTW pETW : ℕ),
    let rm : RadMaps := ⟨pOnW, pOnE, pVTW, pETW, x.o4.onW, x.s.o.omM, x.o4.vToWork, x.o4.eToWork⟩
    ∀ k < x.s.u.σ,
      (BuildRadialInput.mk pWD x.s.u.d (2 * x.s.u.σ + 6 - k) x.s.u.σ
        (List.range x.s.u.G.m) pBuf rm (x.s.u.G.n + 1) [] 0).Valid
  hEncC_le : (encodeCycles (List.ofFn x.C_work)).length ≤ l131CapCwork x.s.u.σ x.s.u.G.n
  hEncP_le : (Transaction.encode ⟨List.ofFn x.P_work⟩).length ≤ l131CapP x.s.u.σ x.s.u.G.n
  honW_len : x.o4.onW.length = x.s.u.G.n
  honE_len : x.s.o.omM.length = x.s.u.G.n
  hRings_eq : ∀ (pWD capC capV capCwork : ℕ),
    (LiftAllRingsInput.mk pWD x.s.u.d x.s.u.σ x.o4.vToWork x.o4.eToWork capC capV capCwork).rings x.s.u.σ =
      List.ofFn x.C_work
  hRad_eq : ∀ (pWD pOnW pOnE pVTW pETW capV capP : ℕ),
    let rm : RadMaps := ⟨pOnW, pOnE, pVTW, pETW, x.o4.onW, x.s.o.omM, x.o4.vToWork, x.o4.eToWork⟩
    (BuildAllRadialsInput.mk pWD x.s.u.d x.s.u.σ (List.range x.s.u.G.m) 0 rm capV capP).radials x.s.u.σ =
      List.ofFn x.P_work
  hRows_eq : markedRowsList x.s.u.d.rInt x.s.u.σ = List.ofFn (fun m => (x.rows m).1)

end

private lemma list_range_map_eq_ofFn {α : Type*} (n : ℕ) (f : ℕ → α) (g : Fin n → α)
    (h : ∀ i : Fin n, f i.1 = g i) :
    (List.range n).map f = List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact h ⟨i, hi1⟩

private lemma markSlice_rep0_e4c (xs : List ℕ) (n v : ℕ) (hv : v < n) :
    (markSliceFold xs 0 1 (List.replicate n 0) xs.length).getD v 0 = if v ∈ xs then 1 else 0 := by
  rw [markSliceFold_getD xs 0 1 (List.replicate n 0) xs.length v (by simp [hv])]
  have hmem : (∃ j < xs.length, xs.getD (0 + j) 0 = v) ↔ v ∈ xs := by
    simp only [Nat.zero_add]
    constructor
    · rintro ⟨j, hj, rfl⟩; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    · intro hv'; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv'
      exact ⟨j, hj, List.getD_eq_getElem _ _ hj⟩
  by_cases h : v ∈ xs
  · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hx => h (hmem.mp hx)), ite_eq_right h,
        List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]

public lemma s4c_math_facts (x : L131Stage4CInput)
    (hZcard : x.s.u.Z.card = x.s.u.zCnt)
    (hZmem : ∀ i : Fin x.s.u.zCnt, x.s.u.zList.getD i.1 0 ∈ x.s.u.Z)
    (hZinj : Function.Injective (fun i : Fin x.s.u.zCnt => x.s.u.zList.getD i.1 0)) :
    S4C_Math x := by
  classical
  let s := x.s; let u := s.u; let o := s.o; let o4 := x.o4
  have hM4A := s4a_math_facts s o4 hZcard hZmem hZinj
  have hM4B := s4b_math_facts s o4 hZcard hZmem hZinj
  have hΩw_len : o4.Ω_work.length = o.Γ_work_sph.length := by
    rw [← hM4A.hOmW_eq]; simp [o]
  have honW_len : o4.onW.length = u.G.n := by
    unfold L131Stage4AOut.onW; rw [markSliceFold_length, List.length_replicate]
  have honE_len : o.omM.length = u.G.n := by
    unfold L131Stage3AOut.omM sphereOmMark; dsimp only; rw [markSliceFold_length, List.length_replicate]
  have hΩw_eq : o4.Ω_work = o.Γ_w.filterMap o.T.map.lab := by
    unfold L131Stage4AOut.Ω_work L131Stage3AOut.Γ_work_sph
    rw [List.filterMap_map]
    apply List.filterMap_congr
    intro c hc
    have hc_k : c ∈ o.kept₁ := by
      simp only [L131Stage3AOut.kept₁, keptFlagsBySide, List.mem_filter, List.mem_finRange, true_and,
        Bool.or_eq_true, beq_iff_eq]
      exact Or.inl ((o.hside₁ c).mpr (Relation.EqvGen.symm _ _ (o.hCw_in_e c hc)))
    have hlt : o.kept₁.idxOf c < o.M_sph.F := List.idxOf_lt_length_of_mem hc_k
    dsimp only [o, s] at hlt ⊢
    simp only [Function.comp_apply, dite_eq_left hlt]
    change o.M_sph.lab ⟨o.kept₁.idxOf c, hlt⟩ = o.T.map.lab c
    unfold L131Stage3AOut.M_sph
    rw [concretePeelMap_lab]
    exact congrArg x.s.o.T.map.lab (List.getElem_idxOf (List.idxOf_lt_length_of_mem hc_k))
  have honW : ∀ v < u.G.n, o4.onW.getD v 0 ≠ 0 ↔ v ∈ o.T.trackNodes o.Γ_w := fun v hv => by
    have hm := markSlice_rep0_e4c o4.Ω_work u.G.n v hv
    unfold L131Stage4AOut.onW
    rw [← hΩw_len, hm, hΩw_eq]
    simp only [TracedMap.trackNodes, Set.mem_ofPred_eq, List.mem_filterMap]
    by_cases h : ∃ a ∈ o.Γ_w, o.T.map.lab a = some v <;> simp [h]
  have honE : ∀ v < u.G.n, o.omM.getD v 0 ≠ 0 ↔ v ∈ o.T.trackNodes o.Γ_e := fun v hv => by
    have hm := markSlice_rep0_e4c o.Ω_e u.G.n v hv
    change (markSliceFold o.Ω_e 0 1 (List.replicate u.G.n 0) o.Ω_e.length).getD v 0 ≠ 0 ↔ _
    rw [hm]
    simp only [L131Stage3AOut.Ω_e, TracedMap.trackNodes, Set.mem_ofPred_eq, List.mem_filterMap]
    by_cases h : ∃ a ∈ o.Γ_e, o.T.map.lab a = some v <;> simp [h]
  let C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ u.σ + 7 → Cycle := fun ℓ _ _ =>
    ⟨layerRawVs u.d ℓ, layerRawEs u.d u.gToComp ℓ⟩
  have hStage2 :=
    lemma131_concrete_stage2_forall u.hG u.hσ x.W u.W₀ u.a₀ x.hr0_le x.hr0_sub u.hdisjZ u.hFT.1 u.hFT.2.1
      o.hR0_len o.hR0_ports o.hR0_verts o.hR0_edges o.hR0_pcomp o.hR_cyl o.hOrd o.hCyl
      o.T o.hT_lab_comp u.d rfl rfl rfl rfl rfl rfl rfl rfl rfl
      C_comp (fun _ _ _ => rfl) o.hC_all (hGe := o.hGe) (hAve := o.hAve)
      (hG3 := o.hG3) (hAv3 := o.hAv3) (hGw := o.hGw) (hAvw := o.hAvw)
      (hG6 := o.hG6) (hAv6 := o.hAv6) o.hsep_e o.hper_e o.hsep_w o.hlab_3 o.hlab_6
      o.hCw_in_e o.h3_in_e o.h6_in_w o.h6_in_e o.side₁ o.hside₁ o.hf_e_lt o.hf_ext_lt
      o4.side₂ o4.hside₂ o4.hf_work_lt o4.hf_e_work_lt
      o4.onW o.omM o4.vToWork o4.eToWork honW honE hM4B.hVTW_eq hM4B.hETW_len.symm.le hM4B.hETW_eq
  rcases hStage2 with ⟨hR_work, hCyl_work, hAll⟩
  obtain ⟨T_work₀⟩ := exists_tracedMap hR_work hCyl_work
  obtain ⟨_, hNest₀, hRing_pre, hRad_pre,
    _, _, _, _, _, _, _, _, hsn₀, _, _, _, _, hPo₀, _, _, _, _, _, _, _, _⟩ := hAll T_work₀
  have hWall : Lemma131WallOut u.hσ x.W u.Z o.R_sph o.Γ_work_sph o.f_e o.f_ext
      o4.S_work o4.R_work o4.vs_work o4.edges_work x.C_work x.P_work x.rows := by
    refine ⟨hR_work, hCyl_work, fun T_work => ?_⟩
    obtain ⟨_, hNest, _, _, hRs1, hRs2, hRs3, hRs4, hRs5, hcen0, hvn, hvm, hsn, hen, hse, hss,
      hPd, hPo, hPp, hPi, hPord, hRinj, hRext, hC1_lab, hC1_vs_iff, hC1_ew_iff⟩ := hAll T_work
    exact ⟨hNest, hRs1, hRs2, hRs3, hRs4, hRs5, hcen0, hvn, hvm, hsn, hen, hse, hss,
      hPd, hPo, hPp, hPi, hPord, hRinj, hRext, hC1_lab, hC1_vs_iff, hC1_ew_iff⟩
  have hRings_eq : ∀ pWD capC capV capCwork,
      (LiftAllRingsInput.mk pWD u.d u.σ o4.vToWork o4.eToWork capC capV capCwork).rings u.σ =
        List.ofFn x.C_work := fun _ _ _ _ =>
    list_range_map_eq_ofFn u.σ _ _ fun i => by
      dsimp only [L131Stage4CInput.C_work]; rw [Nat.add_comm]
  have hRad_eq : ∀ pWD pOnW pOnE pVTW pETW capV capP,
      (BuildAllRadialsInput.mk pWD u.d u.σ (List.range u.G.m) 0
        ⟨pOnW, pOnE, pVTW, pETW, o4.onW, o.omM, o4.vToWork, o4.eToWork⟩ capV capP).radials u.σ =
        List.ofFn x.P_work := fun _ _ _ _ _ _ _ =>
    list_range_map_eq_ofFn u.σ _ _ fun i => rfl
  have hRows_eq : markedRowsList u.d.rInt u.σ = List.ofFn (fun m => (x.rows m).1) :=
    list_range_map_eq_ofFn (3 * u.σ + 4) _ _ fun m => by
      dsimp only [L131Stage4CInput.rows, u, s]; wr_omega
  have hEncC_le : (encodeCycles (List.ofFn x.C_work)).length ≤ l131CapCwork u.σ u.G.n := by
    refine encodeCycles_length_le x.C_work fun i => ?_
    have hc := (hNest₀.grounded i).1
    have hlen_e : (x.C_work i).edges.length ≤ u.G.n := by
      dsimp only [L131Stage4CInput.C_work]; rw [layerLiftedCycle]; exact (hRing_pre i).2.1
    exact ⟨hc.2.1.symm, hlen_e⟩
  have hEncP_le : (Transaction.encode ⟨List.ofFn x.P_work⟩).length ≤ l131CapP u.σ u.G.n := by
    refine transaction_encode_length_le x.P_work fun k => ?_
    have hp := (hPo₀ (fun _ => false) k).1.1
    have hsn₀' : o4.S_work.graph.n = o4.vs_work.length := hsn₀
    have hsub : (x.P_work k).verts.toFinset ⊆ Finset.range u.G.n := fun v hv => by
      have hv_lt : v < o4.S_work.graph.n := hp.2.2.2.1 v (List.mem_toFinset.mp hv)
      have hvs_le : o4.vs_work.length ≤ u.G.n := by
        unfold L131Stage4AOut.vs_work concreteVsWork
        exact le_trans (List.length_filter_le _ _) (by simp [u, s])
      rw [hsn₀'] at hv_lt; exact Finset.mem_range.mpr (by wr_omega)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (show (x.P_work k).verts.Nodup from hp.2.1), Finset.card_range] at hcard
    have hpe : (x.P_work k).verts.length = (x.P_work k).edges.length + 1 := hp.2.2.1.symm
    exact ⟨hpe, by wr_omega⟩
  refine ⟨hWall, ?_, ?_, hEncC_le, hEncP_le, honW_len, honE_len, hRings_eq, hRad_eq, hRows_eq⟩
  · intro r hr
    obtain ⟨h1, h2, h3⟩ := hRing_pre ⟨r, hr⟩
    rw [Nat.add_comm r 4]
    exact ⟨h1, Nat.le_succ_of_le h2, fun v hv => hM4B.hVTW_len.symm ▸ h3 v hv⟩
  · intro pWD pBuf pOnW pOnE pVTW pETW rm k hk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hRad_pre ⟨k, hk⟩
    dsimp only [u, s] at h1 h2 h3 h4 h5 h6 h7
    refine ⟨h1, by dsimp only; wr_omega, h4, h5, fun t ht => ?_,
      fun t ht => hM4B.hETW_len.symm ▸ h7 t ht⟩
    have hv := h6 t (by dsimp only at ht ⊢; wr_omega)
    exact ⟨honW_len.symm ▸ hv, honE_len.symm ▸ hv, hM4B.hVTW_len.symm ▸ hv⟩

end MinorDecomp.Wall

module

public import MinorDecomp.Wall.Lemma131AlgoSpec
public import MinorDecomp.Wall.Lemma131Exec4C
public import WordRAM.Sep.Bridge
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 4C as the top of Lemma 13.1 calls it

`l131Stage4C_meets` (`Lemma131Exec4C.lean`) proves that stage 4C meets `l131Stage4CSpec`. The top of
the program (`Lemma131AlgoTail.lean`) calls stage 4C through `l131S4CSpec`
(`Lemma131AlgoSpec.lean`). The pre of `l131S4CSpec` has the facts of the pre of `l131Stage4CSpec`,
and also the order of the buffers of stages 3B to 4C. The posts differ in two ways.

* The post of `l131Stage4CSpec` gives the statement of Lemma 13.1 as `Lemma131WallOut`: for every
  traced map, the clauses of Lemma 13.1 and three facts about the working disk. The post of
  `l131S4CSpec` gives `L131WallOutAll`, where the three facts come before the traced map. Every
  cylindrical rendition has a traced map (`exists_tracedMap`), so the first gives the second
  (`l131WallOutAll_of_wallOut`).
* The post of `l131S4CSpec` also says that the nine output arrays end below the returned pointer.
  Each array lies in the buffer of its stage, and the buffers come in order. The facts
  `S3B_Math`, `S4A_Math`, `S4B_Math` and `S4C_Math` bound the length of each array by the room
  for it (`l131S4C_ends_le`).

`l131S4C_meets_of_stage4C` puts the two together.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

@[expose] public section

/-- The statement of Lemma 13.1 for every traced map, in the form of `l131Stage4CSpec`, gives it in
the form of `l131S4CSpec`. The three facts about the working disk come from one traced map, which
exists by `exists_tracedMap`. -/
theorem l131WallOutAll_of_wallOut {G : Graph} {σ hW : ℕ} (hσ : 10 ≤ σ) (hσ' : 0 < σ)
    (W : Wall G hW hW) (Z : Finset ℕ) (R_sph : SurfaceRendition)
    (Γ_work_sph : List (Fin R_sph.map.F)) (f_e f_ext : Fin R_sph.map.F)
    (S_work : Society) (R_work : Rendition) (vs_work : List ℕ) (edges_work : List (Fin G.m))
    (C_work : Fin σ → Cycle) (P_work : Fin σ → Path) (rows : Fin (3 * σ + 4) → Fin hW)
    (h : Lemma131WallOut hσ W Z R_sph Γ_work_sph f_e f_ext S_work R_work vs_work edges_work
      C_work P_work rows) :
    L131WallOutAll hσ' W Z R_sph Γ_work_sph f_e f_ext S_work R_work vs_work edges_work C_work
      P_work rows := by
  obtain ⟨hR, hCyl, hT⟩ := h
  obtain ⟨T₀⟩ := exists_tracedMap hR hCyl
  obtain ⟨_, h0⟩ := hT T₀
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlab, hvs, hes⟩ := h0
  refine ⟨hlab, hvs, hes, hR, hCyl, fun T => ?_⟩
  obtain ⟨hNest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, -, -, -⟩ := hT T
  exact ⟨hNest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19⟩

/-- The nine output arrays of stage 4C end below the returned pointer `p4RR + l131S4CSpace`, at
the addresses that `l131Stage4CSpec` gives them. Each array fits in the room of its buffer, by the
bounds of `S3B_Math`, `S4A_Math`, `S4B_Math` and `S4C_Math`, and the buffers come in order. -/
theorem l131S4C_ends_le (y : L131S4CIn) (hZcard : y.s.u.Z.card = y.s.u.zCnt)
    (hZmem : ∀ i : Fin y.s.u.zCnt, y.s.u.zList.getD i.1 0 ∈ y.s.u.Z)
    (hZinj : Function.Injective (fun i : Fin y.s.u.zCnt => y.s.u.zList.getD i.1 0))
    (h3B : y.s.pS3B + l131Stage3BSpace y.s.o.Γ_e.length y.s.o.Γ_w.length y.s.u.s₀.R.cells.length
      y.s.u.G.n y.s.u.G.m y.s.u.s₀.R.encode.length ≤ y.pS4A)
    (h4A : y.pS4A + l131Stage4ASpace y.s.o.Γ_w.length y.s.u.G.n y.s.o.keptSphIdxs.length
      y.s.u.s₀.R.cells.length y.s.o.M_sph.F ≤ y.pS4B)
    (h4B : y.pS4B + l131Stage4BSpace y.s.u.G.n y.s.u.G.m y.s.u.s₀.R.encode.length
      y.o4.annIdxs.length ≤ y.p4RR) :
    let s := y.s; let u := s.u; let o := s.o; let o4 := y.o4
    let x : L131Stage4CInput := ⟨s, o4, y.pS4A, y.pS4B, y.p4RR, y.hp, y.hW, y.W, y.hr0_le,
      y.hr0_sub⟩
    let nC := u.s₀.R.cells.length
    let lenE := o.Γ_e.length; let lenW := o.Γ_w.length
    let kSph := o.keptSphIdxs.length; let fSph := o.M_sph.F
    let kAnn := o4.annIdxs.length
    let v := y.p4RR + l131S4CSpace u.G.m u.σ u.G.n
    let p3B1 := s.pS3B + 4
    let p3BE := p3B1 + l131RunPhase3SphPESpace lenE lenW nC u.G.m + l131RunPhase3SphVSpace u.G.n
    let p4V := y.pS4A + 4 + l131RunPhase4Peel2Space u.G.n fSph +
      l131RunPhase4PostSpace lenW u.G.n kSph nC
    let p4E := y.pS4B + 4
    let p4Soc := p4E + l131RunPhase4EdgesSpace u.G.m kAnn (l131CapS u.G.n u.G.m)
    let pEW := p4E + 19 + u.G.m
    let pPwork := y.p4RR + 16 + l131CapCwork u.σ u.G.n + u.G.m + 4
    p3BE + 23 + o.R_sph.encode.length ≤ v ∧ p3B1 + 29 + 4 + lenE + o.Γ_work_sph.length ≤ v ∧
      pEW + u.G.m + u.G.m + u.G.m + 3 + (kAnn + 2) + (kAnn + 1) + u.G.m +
        o4.S_work.encode.length ≤ v ∧
      p4Soc + 9 + 26 + o4.R_work.encode.length ≤ v ∧
      p4V + 14 + u.G.n + o4.vs_work.length ≤ v ∧ pEW + o4.edges_work.length ≤ v ∧
      y.p4RR + 16 + (encodeCycles (List.ofFn x.C_work)).length ≤ v ∧
      pPwork + (Transaction.encode ⟨List.ofFn x.P_work⟩).length ≤ v ∧
      pPwork + l131CapP u.σ u.G.n + (encList (List.ofFn fun m => (x.rows m).1)).length ≤ v := by
  dsimp only
  have hM3 := s3b_math_facts y.s.u y.s.o hZcard hZmem hZinj
  have hM4A := s4a_math_facts y.s y.o4 hZcard hZmem hZinj
  have hM4B := s4b_math_facts y.s y.o4 hZcard hZmem hZinj
  have hM4C := s4c_math_facts ⟨y.s, y.o4, y.pS4A, y.pS4B, y.p4RR, y.hp, y.hW, y.W, y.hr0_le,
    y.hr0_sub⟩ hZcard hZmem hZinj
  have hEncC := hM4C.hEncC_le
  have hEncP := hM4C.hEncP_le
  dsimp only at hEncC hEncP
  have hGws : y.s.o.Γ_work_sph.length = y.s.o.Γ_w.length := by simp [L131Stage3AOut.Γ_work_sph]
  have hRsph := hM3.hRsph_len
  have hVsW := hM4A.hVsW_le
  have hRw := hM4B.hRwork_le
  have hEW := hM4B.hEW_len_le
  have hSw := hM4B.hSw_len
  have hSwle := hM4B.hSw_le
  simp only [l131Stage3BSpace, l131RunPhase3SphEmitSpace, l131RunPhase3SphPESpace, l131Phase3SphPESpace,
    l131Stage4ASpace, l131RunPhase4VertsSpace, l131Stage4BSpace, l131RunPhase4EdgesSpace,
    l131Phase4WorkEdgesSpace, l131RunPhase4RendSpace, l131CapS] at h3B h4A h4B hSwle
  simp only [encList, List.length_cons, List.length_ofFn, l131S4CSpace, l131RunPhase4RingsRadSpace,
    l131Phase4RadRowsSpace, l131RunPhase3SphPESpace, l131Phase3SphPESpace, l131RunPhase4EdgesSpace,
    l131Phase4WorkEdgesSpace, l131CapS]
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega⟩

/-- Stage 4C meets `l131S4CSpec`, the spec by which the top of the program calls it, when it meets
`l131Stage4CSpec`. The pre facts are the same, the buffers are the same, and so is the cost. The
post facts come from `l131WallOutAll_of_wallOut` and `l131S4C_ends_le`. -/
theorem l131S4C_meets_of_stage4C {w : ℕ} {p : Program} {f : ℕ}
    (h : Meets w p f ((l131Stage4CSpec w).withCost fun x _ =>
      l131Stage4CCost x.s.u.G.m x.s.u.σ x.s.u.G.n)) :
    Meets w p f ((l131S4CSpec w).withCost fun x _ => l131S4CCost x.s.u.G.m x.s.u.σ x.s.u.G.n) := by
  refine Meets.weaken h fun y args _ hh c _ hpre => ?_
  have hfacts : args = [y.s.u.pCAHp, y.s.u.pBuf, y.s.pS3A, y.s.pS3B, y.pS4A, y.pS4B, y.p4RR,
      y.hp] ∧ L131S4CPre w y := by
    simp only [Spec.withCost, l131S4CSpec, mul_assoc, Assn.pure_mul_apply] at hpre
    exact hpre.1
  obtain ⟨hargs, hP⟩ := hfacts
  have hP' := hP
  unfold L131S4CPre at hP'
  obtain ⟨h1, h2, hZcard, hZmem, hZinj, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h3B,
    h4A, h4B⟩ := hP'
  have hSp : l131S4CSpace = l131Stage4CSpace := rfl
  have hCo : l131S4CCost = l131Stage4CCost := rfl
  let x : L131Stage4CInput := ⟨y.s, y.o4, y.pS4A, y.pS4B, y.p4RR, y.hp, y.hW, y.W, y.hr0_le,
    y.hr0_sub⟩
  refine ⟨x, ?_, fun v => ?_⟩
  · have hle : ((l131S4CSpec w).withCost fun x _ => l131S4CCost x.s.u.G.m x.s.u.σ x.s.u.G.n).pre y
        args ≤ ((l131Stage4CSpec w).withCost fun x _ =>
          l131Stage4CCost x.s.u.G.m x.s.u.σ x.s.u.G.n).pre x args := by
      simp only [Spec.withCost, l131S4CSpec, l131Stage4CSpec, hSp, hCo, x]
      gcongr
      rintro h' c' ⟨-, h0⟩
      exact ⟨⟨hargs, h1, h2, hZcard, hZmem, hZinj, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16⟩, h0⟩
    exact hle hh c hpre
  · have hE := l131S4C_ends_le y hZcard hZmem hZinj h3B h4A h4B
    dsimp only at hE
    refine le_trans ?_ (Assn.le_mul_gc _)
    simp only [Spec.withCost, l131S4CSpec, l131Stage4CSpec]
    let s := y.s; let u := s.u; let o := s.o; let o4 := y.o4
    let nC := u.s₀.R.cells.length
    let lenE := o.Γ_e.length; let lenW := o.Γ_w.length
    let kSph := o.keptSphIdxs.length; let fSph := o.M_sph.F
    let kAnn := o4.annIdxs.length
    refine Assn.le_iSup_of x.C_work (Assn.le_iSup_of x.P_work (Assn.le_iSup_of x.rows
      (Assn.le_iSup_of (s.pS3B + 4 + l131RunPhase3SphPESpace lenE lenW nC u.G.m +
        l131RunPhase3SphVSpace u.G.n + 23)
      (Assn.le_iSup_of (s.pS3B + 4 + 29 + 4 + lenE)
      (Assn.le_iSup_of (y.pS4B + 4 + 19 + u.G.m + u.G.m + u.G.m + u.G.m + 3 + (kAnn + 2) +
        (kAnn + 1) + u.G.m)
      (Assn.le_iSup_of (y.pS4B + 4 + l131RunPhase4EdgesSpace u.G.m kAnn (l131CapS u.G.n u.G.m) + 9 +
        26)
      (Assn.le_iSup_of (y.pS4A + 4 + l131RunPhase4Peel2Space u.G.n fSph +
        l131RunPhase4PostSpace lenW u.G.n kSph nC + 14 + u.G.n)
      (Assn.le_iSup_of (y.pS4B + 4 + 19 + u.G.m)
      (Assn.le_iSup_of (y.p4RR + 16)
      (Assn.le_iSup_of (y.p4RR + 16 + l131CapCwork u.σ u.G.n + u.G.m + 4)
      (Assn.le_iSup_of (y.p4RR + 16 + l131CapCwork u.σ u.G.n + u.G.m + 4 + l131CapP u.σ u.G.n)
        ?_)))))))))))
    simp only [l131OutAssn, l131Header, mul_assoc]
    gcongr
    rintro h' c' ⟨⟨hargs', hret, hWO⟩, h0⟩
    refine ⟨⟨hargs', hret, ?_⟩, h0⟩
    subst hret
    unfold L131OutFacts
    exact ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1,
      hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2,
      l131WallOutAll_of_wallOut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hWO⟩

end

end MinorDecomp.Wall

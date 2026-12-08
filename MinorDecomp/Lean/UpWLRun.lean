module

public import MinorDecomp.Lean.UpWLTurn
public import MinorDecomp.Lean.DownWLLemma43
import MinorDecomp.Wram.FastArithHook

/-!
# The loop of Main Lemma 4.4

The loop of Main Lemma 4.4 goes through a top-down order `q` of the nodes
of the start `S₀`. At place `i` it tests the node `t = q[i]` (`upTest`). If `t` is an active
internal node outside `P`, it takes a step for `t` (`upStep`) and stays at place `i`. Otherwise
it goes to place `i + 1`. The invariant of the loop is `UpLoopInv` at place `i`
(`UpLoopInv.next` for a skip, `UpStepOk.inv` for a step). At the end the invariant gives the
output of Main Lemma 4.4 (`UpLoopInv.out`).

Each step makes the measure `upMeas` smaller, so the loop ends. Two potentials pay for the steps.
The room potential `upPhiR` pays for the new entries of the store, and the time potential
`upPhiT` pays for the time. Case 1 costs `O(‖torso(t)‖)`, which is the drop of `upPsi`, and every
step makes `upMeas` smaller by at least one. Case 2 takes `tk` words of a tank, so the tank needs
`tk (upMeas + 1)` words.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState DownWL HGraph

variable {G : HGraph ℕ ℕ} {S S' S0 : SBDState} {k s : ℕ} {q : List ℕ} {i : ℕ} {ps ps' : List ℕ}

/-- The room potential: `upRoom2 + 1` entries for each unit of the measure, and the sizes of the
torsos of the internal nodes outside `P`. -/
@[expose] def upPhiR (G : HGraph ℕ ℕ) (S0 S : SBDState) (ps : List ℕ) (wd : UpWd) : ℕ :=
  (upRoom2 wd + 1) * upMeas G S0 S ps + upPsi S0 S ps

/-- The time potential: `upCK + 100` steps for each unit of the measure, and `700` steps for each
word of the torsos of the internal nodes outside `P`. -/
@[expose] def upPhiT (G : HGraph ℕ ℕ) (S0 S : SBDState) (ps : List ℕ) (wd : UpWd) : ℕ :=
  (upCK wd + 100) * upMeas G S0 S ps + 700 * upPsi S0 S ps

/-- A step makes `a · upMeas + b · upPsi` smaller by at least `a + b c`. -/
lemma SBDState.UpStepOk.drop {c : ℕ} (h : UpStepOk G k s S0 q i S ps S' ps' c) (a b : ℕ) :
    a * upMeas G S0 S' ps' + b * upPsi S0 S' ps' + a + b * c ≤
      a * upMeas G S0 S ps + b * upPsi S0 S ps := by
  have h1 := Nat.mul_le_mul_left a h.meas
  have h2 := Nat.mul_le_mul_left b h.pot
  rw [Nat.mul_add, Nat.mul_one] at h1
  rw [Nat.mul_add] at h2
  wr_omega

/-- The start of the loop: `P = {root}`, marked by `ps₀ = [0, …, 0]` with `ps₀[root] = 1`. -/
theorem upLoopInv_init (hVA : S0.ValidAdh G) (hq : S0.IsTopOrder q)
    (hadh : hVA.1.toSBD.adhSize ≤ 2 * k) (hroot : 2 ≤ S0.activeTree.degree hVA.1.rootN)
    (hwl : ∀ u : S0.ActiveNode, u.1 ≠ S0.root → G.IsWellLinked (downSide G S0 u.1))
    (hunbr : hVA.1.toSBD.IsUnbreakable s k) :
    UpLoopInv G k s S0 q 0 S0 ((List.replicate S0.capN 0).set S0.root 1) := by
  have hV := hVA.1
  have hrc : S0.root < S0.capN := lt_of_lt_of_le hV.root_lt hV.nodeNext_le
  have hP : upP S0 S0 ((List.replicate S0.capN 0).set S0.root 1) = {S0.root} := by
    ext x
    rw [mem_upP, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h | h⟩
      · by_contra hne
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)] at h
        by_cases hxl : x < S0.capN
        · rw [List.getElem?_replicate_of_lt hxl] at h
          simp at h
        · rw [List.getElem?_eq_none (by simp; wr_omega)] at h
          simp at h
      · wr_omega
    · rintro rfl
      refine ⟨hV.root_lt, Or.inl ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; exact hrc)]
      simp
  refine ⟨hVA, ?_, by simp, rfl, le_rfl, fun x hx hxP => ?_⟩
  · rw [hP]
    exact upInvAt_init hVA hadh hroot hwl hunbr
  · refine ⟨?_, Or.inr rfl⟩
    rw [List.drop_zero]
    exact (hq.mem_iff x.1).mpr ⟨x.2.1, x.2.2⟩

/-- The fixed facts of the loop: the start `S₀` with its order `q[0..n)`, the work areas, the
room `M` of `S₀`, the tank, and the buffers. -/
structure UpRunCtx (w : ℕ) (G : HGraph ℕ ℕ) (k s : ℕ) (S0 : SBDState) (q : List ℕ) (n : ℕ)
    (ps0 : List ℕ) (wd : UpWd) (wdP E M fr R psP tcLen tcP o2P qP : ℕ) : Prop where
  v0 : S0.Valid G
  top : S0.IsTopOrder (q.take n)
  n_le : n ≤ q.length
  k1 : 1 ≤ k
  ok : wd.Ok w k s wdP E
  capE : S0.hg.capE = E
  caps : DwCaps w S0 M
  room : upPhiR G S0 S0 ps0 wd + saBound k G + upRoom2 wd ≤ M
  tank : wd.tk * (upMeas G S0 S0 ps0 + 1) ≤ R
  frW : fr + R < 2 ^ w
  psW : psP + S0.capN < 2 ^ w
  tc : saBound k G ≤ tcLen
  tcW : tcP + tcLen < 2 ^ w
  o2W : o2P + 2 < 2 ^ w
  qW : qP + q.length < 2 ^ w

/-- The invariant of the loop at place `i`, with the store `S`, the marks `ps` and the tank at
`f`: the invariant of Main Lemma 4.4, the new entries paid by the drop of the room potential, and
`tk` words of the tank for each unit of the measure. -/
structure UpRunInv (w : ℕ) (G : HGraph ℕ ℕ) (L : SBDLayout) (k s : ℕ) (S0 : SBDState)
    (q : List ℕ) (n : ℕ) (ps0 : List ℕ) (wd : UpWd) (fr R : ℕ) (i : ℕ) (S : SBDState)
    (ps : List ℕ) (f : ℕ) : Prop where
  i_le : i ≤ n
  inv : UpLoopInv G k s S0 (q.take n) i S ps
  res : DwRes L w S0 (upPhiR G S0 S0 ps0 wd - upPhiR G S0 S ps wd) S
  phiR : upPhiR G S0 S ps wd ≤ upPhiR G S0 S0 ps0 wd
  phiT : upPhiT G S0 S ps wd ≤ upPhiT G S0 S0 ps0 wd
  f_ge : fr ≤ f
  tank : f - fr + wd.tk * (upMeas G S0 S ps + 1) ≤ R

/-- **The loop of Main Lemma 4.4.** -/
wram_def upLoop (testP stepP : ℕ) (sbdDescP, qP, n, psP, wdP, tcP, o2P) {
  i := 0
  t := 0
  c := 0
  z := 0
  while i < n {
    t := mem[qP + i]
    c := testP(sbdDescP, t, psP)
    if c == 1 {
      z := stepP(sbdDescP, t, psP, wdP, tcP, o2P)
    } else {
      i := i + 1
    }
  }
  return 0
}

/-- The input of `upLoop`: the start `S₀`, the buffer `q` whose first `n` words are a top-down
order of the nodes of `S₀`, the marks `ps₀` of `P = {root}`, the work areas, the room `M`, the
tank at `fr` of `R` words, and the scratch list `tc` of Case 1. -/
structure UpRunIn where
  G : HGraph ℕ ℕ
  L : SBDLayout
  k : ℕ
  s : ℕ
  S0 : SBDState
  q : List ℕ
  n : ℕ
  ps0 : List ℕ
  wd : UpWd
  E : ℕ
  M : ℕ
  fr : ℕ
  R : ℕ
  tc : List ℕ

/-- **The loop of Main Lemma 4.4.** From the start of the loop (`UpLoopInv` at place `0`),
`upLoop` reaches the invariant at the end, with at most `upPhiR` new entries in each array of
the store. -/
@[expose] def upLoopSpec (w : ℕ) : Spec UpRunIn where
  pre := fun x args => ⨆ (qP : ℕ) (psP : ℕ) (wdP : ℕ) (tcP : ℕ) (o2P : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, qP, x.n, psP, wdP, tcP, o2P] ∧
      UpRunCtx w x.G x.k x.s x.S0 x.q x.n x.ps0 x.wd wdP x.E x.M x.fr x.R psP x.tc.length tcP
        o2P qP ∧
      UpLoopInv x.G x.k x.s x.S0 (x.q.take x.n) 0 x.S0 x.ps0 ∧ x.L.AddrsOk x.S0 w⌝ *
    sbdAssn x.L x.S0 * Assn.list qP x.q * Assn.list psP x.ps0 * Assn.list wdP x.wd.desc *
    x.wd.areas x.E * (x.wd.frP ↦ x.fr) * Assn.tank x.fr x.R * Assn.list tcP x.tc *
    (o2P ↦ a0) * (o2P + 1 ↦ a1)
  post := fun x args r => ⨆ (qP : ℕ) (psP : ℕ) (wdP : ℕ) (tcP : ℕ) (o2P : ℕ) (S' : SBDState)
      (ps' : List ℕ) (tc' : List ℕ) (b0 : ℕ) (b1 : ℕ) (f : ℕ),
    ⌜args = [x.L.descP, qP, x.n, psP, wdP, tcP, o2P] ∧ r = 0 ∧
      UpLoopInv x.G x.k x.s x.S0 (x.q.take x.n) x.n S' ps' ∧
      DwRes x.L w x.S0 (upPhiR x.G x.S0 x.S0 x.ps0 x.wd) S' ∧ tc'.length = x.tc.length⌝ *
    sbdAssn x.L S' * Assn.list qP x.q * Assn.list psP ps' * Assn.list wdP x.wd.desc *
    x.wd.areas x.E * (x.wd.frP ↦ f) * Assn.list tcP tc' * (o2P ↦ b0) * (o2P + 1 ↦ b1)

set_option maxHeartbeats 8000000 in
theorem upLoop_meets {w : ℕ} {pr : Program} {f testP stepP : ℕ}
    (hp : pr.procs[f]? = some (upLoop testP stepP))
    (htest : Meets w pr testP ((upTestSpec w).withCost fun _ _ => 60))
    (hstep : Meets w pr stepP ((upStepSpec w).withCost fun x _ =>
      700 * upCp x.S (x.q.getD x.i 0) x.wd + upCK x.wd)) :
    Meets w pr f ((upLoopSpec w).withCost fun x _ =>
      upPhiT x.G x.S0 x.S0 x.ps0 x.wd + 100 * x.n + 50) := by
  sep_enter ⟨G, L, k, s, S0, q, n, ps0, wd, E, M, fr, R, tc⟩ with hC hJ0 hA0
  have hn := hC.n_le
  have hqn : (q.take n).length = n := by simp; wr_omega
  have hres0 : DwRes L w S0 (upPhiR G S0 S0 ps0 wd - upPhiR G S0 S0 ps0 wd) S0 := by
    rw [Nat.sub_self]; exact DwRes.init hA0
  have hinit : UpRunInv w G L k s S0 q n ps0 wd fr R 0 S0 ps0 fr :=
    ⟨Nat.zero_le _, hJ0, hres0, le_rfl, le_rfl, le_rfl, by have := hC.tank; wr_omega⟩
  have hfrW := hC.frW; have hpsW := hC.psW; have htcW := hC.tcW; have ho2W := hC.o2W
  have hqW := hC.qW
  sep_step; sep_step; sep_step; sep_step
  sep_while (fun (a : ℕ × SBDState × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, qP, n, psP, wdP, tcP, o2P, a.1, a.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.2],
      UpRunInv w G L k s S0 q n ps0 wd fr R a.1 a.2.1 a.2.2.1 a.2.2.2.2.2.2.1 ∧
        a.2.2.2.1.length = tc.length,
      upPhiT G S0 a.2.1 a.2.2.1 wd + 100 * (n - a.1) + 30,
      [sbdAssn L a.2.1, Assn.list qP q, Assn.list psP a.2.2.1, Assn.list wdP wd.desc,
        wd.areas E, wd.frP ↦ a.2.2.2.2.2.2.1,
        Assn.tank a.2.2.2.2.2.2.1 (R - (a.2.2.2.2.2.2.1 - fr)), Assn.list tcP a.2.2.2.1,
        o2P ↦ a.2.2.2.2.1, o2P + 1 ↦ a.2.2.2.2.2.1]⟩ : SInv))
    (fun a => (n - a.1) + upMeas G S0 a.2.1 a.2.2.1)
    from (0, S0, ps0, tc, a0, a1, fr, 0, 0, 0)
    with ⟨i, S, ps, tcc, c0, c1, fp, tv, cv, zv⟩
  · have hI := hinv; have htcl := hinv_1
    have hJ := hI.inv
    have hres := hI.res
    have hin : i < n := by simpa using hcond
    have hiq : i < q.length := by wr_omega
    have hqi : q[i]'hiq = (q.take n).getD i 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [hqn]; exact hin), List.getElem_take]
    have htq_mem : (q.take n).getD i 0 ∈ q.take n := by
      rw [List.getD_eq_getElem _ _ (by rw [hqn]; exact hin)]
      exact List.getElem_mem _
    obtain ⟨htq_lt0, htq_act0⟩ := (hC.top.mem_iff _).mp htq_mem
    have hcapN : S.capN = S0.capN := hres.capN
    have htq_lt : (q.take n).getD i 0 < S.capN := by wr_omega
    have hpsl : ps.length = S.capN := hJ.ps_len
    have hAd : L.AddrsOk S w := hres.addrs
    have hpsW' : psP + S.capN < 2 ^ w := by wr_omega
    have hVS : S.Valid G := hJ.va.1
    sep_step; rw [hqi]
    sep_step from (⟨G, L, S, ps, (q.take n).getD i 0⟩ : UpTestIn)
    sep_step
    · -- The node is still to be done: a step.
      have hfact : UpTestFact S ps ((q.take n).getD i 0) := by
        by_contra hno
        have hcdef : c = if UpTestFact S ps ((q.take n).getD i 0) then 1 else 0 := by
          assumption
        have hc1 : c = 1 := by simpa using hcond_1
        rw [ite_eq_right hno] at hcdef
        wr_omega
      obtain ⟨h_act, h_int, h_ps⟩ := hfact
      have hnn := hC.v0.active_lt _ htq_lt0 htq_act0
      have htodo : UpNeedsStep S0 S ps ((q.take n).getD i 0) := by
        refine ⟨htq_lt, h_act, h_int, fun hP => ?_⟩
        rw [mem_upP] at hP
        rcases hP.2 with h | h
        · wr_omega
        · wr_omega
      have hU := hI.phiR
      have hroom := hC.room
      have hcaps : DwCaps w S (M - (upPhiR G S0 S0 ps0 wd - upPhiR G S0 S ps wd)) :=
        DwCaps.of_res hC.caps hres (by wr_omega)
      have hctx : UpStepCtx w G L k s S0 (q.take n) i S ps wd wdP E
          (M - (upPhiR G S0 S0 ps0 wd - upPhiR G S0 S ps wd)) psP :=
        ⟨hJ, hC.top, htodo, hC.k1, hC.ok, hres.capE.trans hC.capE, hcaps, by wr_omega, hAd,
          by wr_omega⟩
      have htank := hI.tank
      have hfge := hI.f_ge
      have htk1 : wd.tk ≤ wd.tk * (upMeas G S0 S ps + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
      have hsb := hC.tc
      sep_step from (⟨G, L, k, s, S0, q.take n, i, S, ps, wd, E,
        M - (upPhiR G S0 S0 ps0 wd - upPhiR G S0 S ps wd), fp, R - (fp - fr), tcc⟩ : UpStepIn)
      all_goals
        have hok : UpStepOk G k s S0 (q.take n) i S ps S' ps'
            (upCp S ((q.take n).getD i 0) wd) := by assumption
        have hres' : DwRes L w S (upCp S ((q.take n).getD i 0) wd + upRoom2 wd) S' := by
          assumption
        have hct : upCt S ((q.take n).getD i 0) wd ≤ wd.tk := by assumption
        have htc' : tc'.length = tcc.length := by assumption
        have hdR := hok.drop (upRoom2 wd + 1) 1
        have hdT := hok.drop (upCK wd + 100) 700
        have hdK := hok.drop wd.tk 0
        simp only [Nat.zero_mul, Nat.add_zero] at hdK
        have hmeas := hok.meas
        have hphiR : upPhiR G S0 S' ps' wd + upCp S ((q.take n).getD i 0) wd + upRoom2 wd + 1 ≤
            upPhiR G S0 S ps wd := by unfold upPhiR; wr_omega
        have hphiT : upPhiT G S0 S' ps' wd + 700 * upCp S ((q.take n).getD i 0) wd +
            upCK wd + 100 ≤ upPhiT G S0 S ps wd := by unfold upPhiT; wr_omega
        have e1 : wd.tk * (upMeas G S0 S' ps' + 1) = wd.tk * upMeas G S0 S' ps' + wd.tk := by
          ring
        have e2 : wd.tk * (upMeas G S0 S ps + 1) = wd.tk * upMeas G S0 S ps + wd.tk := by ring
        have hphiT0 := hI.phiT
        first
          | exact ⟨hI.i_le, hok.inv, (hres.trans hres').mono (by wr_omega), by wr_omega, by wr_omega,
              by wr_omega, by wr_omega⟩
          | wr_omega
    · -- The node is done: the next place.
      have hnot : ¬ UpTestFact S ps ((q.take n).getD i 0) := by
        intro hfact
        have hcdef : c = if UpTestFact S ps ((q.take n).getD i 0) then 1 else 0 := by
          assumption
        have hc1 : c ≠ 1 := by simpa using hcond_1
        rw [ite_eq_left hfact] at hcdef
        exact hc1 hcdef
      have hskip : ∀ tN : S.ActiveNode, tN.1 = (q.take n).getD i 0 →
          2 ≤ S.activeTree.degree tN → tN.1 ∈ upP S0 S ps := by
        intro tN htN hdeg
        have hl : S.nIsLeaf.getD tN.1 0 = 0 := (hJ.va.1.two_le_degree_iff tN).mp hdeg
        have hps : ps.getD tN.1 0 ≠ 0 := fun h0 => hnot (htN ▸ ⟨tN.2.2, hl, h0⟩)
        rw [mem_upP]
        exact ⟨hJ.va.1.active_lt tN.1 tN.2.1 tN.2.2, Or.inl (by wr_omega)⟩
      have hJ' := hJ.next hskip
      have hI' : UpRunInv w G L k s S0 q n ps0 wd fr R (i + 1) S ps fp :=
        ⟨by wr_omega, hJ', hI.res, hI.phiR, hI.phiT, hI.f_ge, hI.tank⟩
      sep_step
  · have hI := hinv; have htcl := hinv_1
    have hin : i = n := by have := hI.i_le; wr_omega
    subst hin
    have hJ := hI.inv
    have hres : DwRes L w S0 (upPhiR G S0 S0 ps0 wd) S := hI.res.mono (Nat.sub_le _ _)
    sep_run

end MinorDecomp

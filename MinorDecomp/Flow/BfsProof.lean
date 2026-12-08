module

public import MinorDecomp.Flow.ProgramDefs
import MinorDecomp.Wram.FastArithHook

/-!
# Verification of residual-graph BFS procedures

This file proves the WordRAM specifications and linear-time bounds for:

* `flowBfsScanOut` (`flowBfsScanOut_meets`): scans the incidences of `outNode u` in
  `O((inc u).length + 1)` steps using `enqueue` from `WordRAM/Std/Stack.lean`.
* `flowBfsRound` (`flowBfsRound_meets`): performs one complete BFS round in the split-vertex
  residual graph in `O(n + start (incNbr inc) n + 1)` steps using `fill` (`WordRAM/Std/Array.lean`),
  `enqueue`/`dequeue`/`queueSize` (`WordRAM/Std/Stack.lean`), and `flowBfsScanOut`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Flow

/-! ## Helper lemmas on `getD`, `set`, `drop`, and `FlowBfsInv` -/

private theorem getD_set_ne {l : List ℕ} {i j v : ℕ} (h : j ≠ i) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, Ne.symm h]

private theorem getD_set_self {l : List ℕ} {i v : ℕ} (h : i < l.length) :
    (l.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem drop_append_singleton {l : List ℕ} {hd x : ℕ} (hle : hd ≤ l.length) :
    (l ++ [x]).drop hd = l.drop hd ++ [x] := by
  rw [List.drop_append_of_le_length hle]

/-- **Core BFS relaxation step**: adding an unvisited child `y` of `p = Qs[hd]` along a valid
`ResStep` preserves `FlowBfsInv`. -/
private theorem FlowBfsInv.addChild {G : Graph} {V A B : Set ℕ} {f : FlowState} {n hd : ℕ}
    {Qs vis par parE : List ℕ} {found : ℕ}
    (hi : FlowBfsInv G V A B f n hd Qs vis par parE found)
    (hhd : hd < Qs.length) {y e : ℕ} (hy_lt : y < n + n) (hvis0 : vis.getD y 0 = 0)
    (hyV : (SplitNode.ofNat n y).vertex ∈ V)
    (hstep : ResStep G V A B f (SplitNode.ofNat n (Qs.getD hd 0)) (SplitNode.ofNat n y)
      (if n ≤ Qs.getD hd 0 ∧ y < n ∧ Qs.getD hd 0 - n ≠ y then some e else none))
    {found' : ℕ}
    (hfound' :
      (found' = found ∧ (found = n + n → ∀ b, b ∈ V → b ∈ B → y ≠ b + n)) ∨
      (found' = y ∧ ∃ b, b ∈ V ∧ b ∈ B ∧ y = b + n)) :
    let p := Qs.getD hd 0
    let parE' := if n ≤ p ∧ y < n ∧ p - n ≠ y then parE.set y e else parE
    FlowBfsInv G V A B f n hd (Qs ++ [y]) (vis.set y 1) (par.set y p) parE' found' := by
  intro p parE'
  have hnot : y ∉ Qs := fun h => (hi.vis_iff y hy_lt).mp h hvis0
  have hy_vis : y < vis.length := by rw [hi.vis_len]; exact hy_lt
  have hy_par : y < par.length := by rw [hi.par_len]; exact hy_lt
  have hparE_len : parE'.length = n := by
    dsimp only [parE']; split_ifs <;> simp [hi.parE_len]
  have hparE_other : ∀ z, z ≠ y → parE'.getD z 0 = parE.getD z 0 := by
    intro z hz; dsimp only [parE']; split_ifs
    · exact getD_set_ne hz
    · rfl
  refine ⟨by simp [hi.vis_len], by simp [hi.par_len], hparE_len,
    by simp; have := hi.hd_le; wr_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hi.nodup, List.nodup_singleton y, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    intro h; subst h; exact hnot ha
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hi.lt x hx
    · simp only [List.mem_singleton] at hx; exact hx ▸ hy_lt
  · intro x hx
    by_cases hxy : x = y
    · subst hxy
      rw [getD_set_self hy_vis]
      simp
    · rw [getD_set_ne hxy, List.mem_append, List.mem_singleton, hi.vis_iff x hx]
      simp [hxy]
  · intro i hi_lt
    simp only [List.length_append, List.length_singleton] at hi_lt
    by_cases hilt : i < Qs.length
    · have hget : (Qs ++ [y])[i]'(by simp; wr_omega) = Qs[i]'hilt := List.getElem_append_left hilt
      have hne : Qs[i]'hilt ≠ y := fun h => hnot (h ▸ List.getElem_mem hilt)
      rw [hget]; dsimp only
      rw [getD_set_ne hne, hparE_other _ hne]
      obtain ⟨hV, hpar⟩ := hi.parent_ok i hilt
      refine ⟨hV, ?_⟩
      rcases hpar with hroot | ⟨j, hji, hpj, hst⟩
      · exact Or.inl hroot
      · right
        refine ⟨j, hji, ?_, ?_⟩
        · have hjget : (Qs ++ [y])[j]'(by simp; wr_omega) = Qs[j]'(by wr_omega) :=
            List.getElem_append_left (by wr_omega)
          rw [hjget]; exact hpj
        · have hjget : (Qs ++ [y])[j]'(by simp; wr_omega) = Qs[j]'(by wr_omega) :=
            List.getElem_append_left (by wr_omega)
          rw [hjget]; exact hst
    · have hieq : i = Qs.length := by wr_omega
      subst hieq
      have hget : (Qs ++ [y])[Qs.length]'(by simp) = y := by
        rw [List.getElem_append_right le_rfl]; simp
      rw [hget]; dsimp only
      rw [getD_set_self hy_par]
      refine ⟨hyV, Or.inr ⟨hd, hhd, ?_, ?_⟩⟩
      · have hjget : (Qs ++ [y])[hd]'(by simp; wr_omega) = Qs[hd]'hhd :=
          List.getElem_append_left hhd
        rw [hjget, show p = Qs[hd]'hhd from List.getD_eq_getElem _ _ hhd]
      · have hjget : (Qs ++ [y])[hd]'(by simp; wr_omega) = Qs[hd]'hhd :=
          List.getElem_append_left hhd
        rw [hjget, ← List.getD_eq_getElem _ 0 hhd]
        by_cases hcond : n ≤ Qs.getD hd 0 ∧ y < n ∧ Qs.getD hd 0 - n ≠ y
        · have hy_parE : y < parE.length := by rw [hi.parE_len]; exact hcond.2.1
          have hpe : parE'.getD y 0 = e := by
            dsimp only [parE']
            rw [show (if n ≤ p ∧ y < n ∧ p - n ≠ y then parE.set y e else parE) = parE.set y e by
              split_ifs
              · rfl
              · exact absurd hcond ‹_›]
            exact getD_set_self hy_parE
          rw [show (if n ≤ Qs.getD hd 0 ∧ y < n ∧ Qs.getD hd 0 - n ≠ y then some e else none) = some e by
            split_ifs; rfl] at hstep
          rw [show (if n ≤ Qs.getD hd 0 ∧ y < n ∧ Qs.getD hd 0 - n ≠ y then some (parE'.getD y 0) else none) =
              some (parE'.getD y 0) by split_ifs; rfl, hpe]
          exact hstep
        · rw [show (if n ≤ Qs.getD hd 0 ∧ y < n ∧ Qs.getD hd 0 - n ≠ y then some e else none) = none by
            split_ifs; rfl] at hstep
          rw [show (if n ≤ Qs.getD hd 0 ∧ y < n ∧ Qs.getD hd 0 - n ≠ y then some (parE'.getD y 0) else none) = none by
            split_ifs; rfl]
          exact hstep
  · intro x hx z e' hz
    rw [List.take_append_of_le_length hi.hd_le] at hx
    exact List.mem_append_left _ (hi.closed x hx z e' hz)
  · intro v hvV hvA
    exact List.mem_append_left _ (hi.sources v hvV hvA)
  · rcases hfound' with ⟨rfl, hnoY⟩ | ⟨rfl, b, hbV, hbB, hyb⟩
    · rcases hi.found_ok with ⟨rfl, hno⟩ | ⟨hmem, b, hbV, hbB, hfb⟩
      · left
        refine ⟨rfl, fun b hbV hbB hmem => ?_⟩
        rcases List.mem_append.mp hmem with hm | hm
        · exact hno b hbV hbB hm
        · simp only [List.mem_singleton] at hm
          exact hnoY rfl b hbV hbB hm.symm
      · exact Or.inr ⟨List.mem_append_left _ hmem, b, hbV, hbB, hfb⟩
    · exact Or.inr ⟨by simp, b, hbV, hbB, hyb⟩

/-- Advancing `hd` to `hd + 1` once all residual neighbors of `Qs[hd]` are in `Qs`. -/
private theorem FlowBfsInv.advanceHd {G : Graph} {V A B : Set ℕ} {f : FlowState} {n hd : ℕ}
    {Qs vis par parE : List ℕ} {found : ℕ}
    (hi : FlowBfsInv G V A B f n hd Qs vis par parE found) (hhd : hd < Qs.length)
    (hclose : ∀ y e?, ResStep G V A B f (SplitNode.ofNat n (Qs.getD hd 0)) y e? → y.toNat n ∈ Qs) :
    FlowBfsInv G V A B f n (hd + 1) Qs vis par parE found := by
  refine ⟨hi.vis_len, hi.par_len, hi.parE_len, by wr_omega, hi.nodup, hi.lt, hi.vis_iff,
    hi.parent_ok, ?_, hi.sources, hi.found_ok⟩
  intro x hx y e? hstep
  rw [List.take_add_one, List.getElem?_eq_getElem hhd, Option.toList_some] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hi.closed x hx y e? hstep
  · simp only [List.mem_singleton] at hx; subst hx
    rw [← List.getD_eq_getElem _ 0 hhd] at hstep
    exact hclose y e? hstep

/-! ## Pure model and verification of `flowBfsScanOut` -/

/-- One step of scanning an incidence `(v, eIdx)` of `outNode u`. -/
def scanOutStep (u n : ℕ) (markV markA : List ℕ)
    (st : List ℕ × List ℕ × List ℕ × List ℕ) (p : ℕ × ℕ) :
    List ℕ × List ℕ × List ℕ × List ℕ :=
  let (Qs, vis, par, parE) := st
  if p.1 ≠ u ∧ markV.getD p.1 0 ≠ 0 ∧ markA.getD p.1 0 = 0 ∧ vis.getD p.1 0 = 0 then
    (Qs ++ [p.1], vis.set p.1 1, par.set p.1 (u + n), parE.set p.1 p.2)
  else st

/-- Scanning a list of incidences `ps` of `outNode u`. -/
def scanOutRun (u n : ℕ) (markV markA : List ℕ)
    (st : List ℕ × List ℕ × List ℕ × List ℕ) (ps : List (ℕ × ℕ)) :
    List ℕ × List ℕ × List ℕ × List ℕ :=
  ps.foldl (scanOutStep u n markV markA) st

private theorem scanOutStep_spec {G : Graph} {markV markA : List ℕ} {B : Set ℕ} {f : FlowState}
    {hd u : ℕ} (hG : G.IsValid) (hmV : markV.length = G.n) (hmA : markA.length = G.n)
    (_hu : u < G.n) (huV : u ∈ markSet markV) (huB : u ∉ B)
    {Qs vis par parE : List ℕ} {found : ℕ}
    (hi : FlowBfsInv G (markSet markV) (markSet markA) B f G.n hd Qs vis par parE found)
    (hhd : hd < Qs.length) (hcur : Qs.getD hd 0 = u + G.n)
    {p : ℕ × ℕ} (hp : ∃ h : p.2 < G.m, Joins (G.edge ⟨p.2, h⟩) u p.1) :
    let st' := scanOutStep u G.n markV markA (Qs, vis, par, parE) p
    FlowBfsInv G (markSet markV) (markSet markA) B f G.n hd st'.1 st'.2.1 st'.2.2.1 st'.2.2.2 found ∧
    (∃ new, st'.1 = Qs ++ new ∧ ∀ z ∈ new, z < G.n) ∧
    (p.1 ≠ u → p.1 ∈ markSet markV → p.1 ∉ markSet markA → p.1 ∈ st'.1) := by
  obtain ⟨he, hjoin⟩ := hp
  have hv_lt : p.1 < G.n := by
    have hv := hG (G.edge ⟨p.2, he⟩) (List.getElem_mem he)
    rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2 ▸ hv.2; exact h1 ▸ hv.1]
  dsimp only [scanOutStep]
  split_ifs with hcond
  · rcases hcond with ⟨hne, hvV, hvA, hvis0⟩
    have hv_inV : p.1 ∈ markSet markV := ⟨hmV ▸ hv_lt, hvV⟩
    have hv_notA : p.1 ∉ markSet markA := fun h => h.2 hvA
    have hof_p : SplitNode.ofNat G.n (Qs.getD hd 0) = .outNode u := by
      rw [hcur]; simp [SplitNode.ofNat, show ¬ (u + G.n < G.n) by wr_omega]
    have hof_y : SplitNode.ofNat G.n p.1 = .inNode p.1 := by
      simp [SplitNode.ofNat, hv_lt]
    have hcond_if : G.n ≤ Qs.getD hd 0 ∧ p.1 < G.n ∧ Qs.getD hd 0 - G.n ≠ p.1 := by
      rw [hcur]; exact ⟨by wr_omega, hv_lt, by wr_omega⟩
    have hstep : ResStep G (markSet markV) (markSet markA) B f
        (SplitNode.ofNat G.n (Qs.getD hd 0)) (SplitNode.ofNat G.n p.1)
        (if G.n ≤ Qs.getD hd 0 ∧ p.1 < G.n ∧ Qs.getD hd 0 - G.n ≠ p.1 then some p.2 else none) := by
      rw [show (if G.n ≤ Qs.getD hd 0 ∧ p.1 < G.n ∧ Qs.getD hd 0 - G.n ≠ p.1 then some p.2 else none) = some p.2 by
        split_ifs; rfl, hof_p, hof_y]
      exact ResStep.fwdEdge huV hv_inV huB hv_notA hne.symm he hjoin
    have hinv' := hi.addChild hhd (y := p.1) (e := p.2) (by wr_omega) hvis0
      (by rw [hof_y]; exact hv_inV) hstep (Or.inl ⟨rfl, fun _ b _ _ => by wr_omega⟩)
    dsimp only at hinv'
    rw [hcur] at hinv'
    rw [show (if G.n ≤ u + G.n ∧ p.1 < G.n ∧ u + G.n - G.n ≠ p.1 then parE.set p.1 p.2 else parE) =
        parE.set p.1 p.2 by split_ifs <;> [rfl; wr_omega]] at hinv'
    refine ⟨hinv', ⟨[p.1], rfl, fun z hz => by simp at hz; exact hz ▸ hv_lt⟩, fun _ _ _ => by simp⟩
  · refine ⟨hi, ⟨[], by simp, by simp⟩, fun hne hvV hvA => ?_⟩
    have h1 : markV.getD p.1 0 ≠ 0 := hvV.2
    have h2 : markA.getD p.1 0 = 0 := by
      by_contra hnz; exact hvA ⟨hmA ▸ hv_lt, hnz⟩
    have h3 : vis.getD p.1 0 ≠ 0 := fun h0 => hcond ⟨hne, h1, h2, h0⟩
    exact (hi.vis_iff p.1 (by wr_omega)).mpr h3

private theorem scanOutRun_spec {G : Graph} {markV markA : List ℕ} {B : Set ℕ} {f : FlowState}
    {hd u : ℕ} (hG : G.IsValid) (hmV : markV.length = G.n) (hmA : markA.length = G.n)
    (hu : u < G.n) (huV : u ∈ markSet markV) (huB : u ∉ B)
    {ps : List (ℕ × ℕ)} (hps : ∀ p ∈ ps, ∃ h : p.2 < G.m, Joins (G.edge ⟨p.2, h⟩) u p.1) :
    ∀ {Qs vis par parE : List ℕ} {found : ℕ},
      FlowBfsInv G (markSet markV) (markSet markA) B f G.n hd Qs vis par parE found →
      hd < Qs.length → Qs.getD hd 0 = u + G.n →
      let st' := scanOutRun u G.n markV markA (Qs, vis, par, parE) ps
      FlowBfsInv G (markSet markV) (markSet markA) B f G.n hd st'.1 st'.2.1 st'.2.2.1 st'.2.2.2 found ∧
      (∃ new, st'.1 = Qs ++ new ∧ ∀ z ∈ new, z < G.n) ∧
      (∀ p ∈ ps, p.1 ≠ u → p.1 ∈ markSet markV → p.1 ∉ markSet markA → p.1 ∈ st'.1) := by
  induction ps with
  | nil =>
    intro Qs vis par parE found hi _ _
    exact ⟨hi, ⟨[], by simp [scanOutRun], by simp⟩, by simp⟩
  | cons p rest ih =>
    intro Qs vis par parE found hi hhd hcur
    have hp := hps p (List.mem_cons_self ..)
    have hrest := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    obtain ⟨hi1, ⟨new1, hq1, hlt1⟩, hp1⟩ :=
      scanOutStep_spec hG hmV hmA hu huV huB hi hhd hcur hp
    generalize hst1 : scanOutStep u G.n markV markA (Qs, vis, par, parE) p = st1 at hi1 hq1 hp1
    rcases st1 with ⟨Qs1, vis1, par1, parE1⟩
    simp only at hi1 hq1 hp1
    have hhd1 : hd < Qs1.length := by rw [hq1]; simp; wr_omega
    have hcur1 : Qs1.getD hd 0 = u + G.n := by
      rw [hq1, List.getD_append _ _ _ _ hhd]; exact hcur
    obtain ⟨hi2, ⟨new2, hq2, hlt2⟩, hall2⟩ := ih hrest hi1 hhd1 hcur1
    have hrun : scanOutRun u G.n markV markA (Qs, vis, par, parE) (p :: rest) =
        scanOutRun u G.n markV markA (Qs1, vis1, par1, parE1) rest := by
      simp only [scanOutRun, List.foldl_cons, hst1]
    rw [hrun]
    refine ⟨hi2, ⟨new1 ++ new2, by rw [hq2, hq1, List.append_assoc], fun z hz => ?_⟩, ?_⟩
    · rcases List.mem_append.mp hz with hz | hz
      · exact hlt1 z hz
      · exact hlt2 z hz
    · intro q hq hne hqV hqA
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [hq2]; exact List.mem_append_left _ (hp1 hne hqV hqA)
      · exact hall2 q hq hne hqV hqA

private theorem scanOutRun_take_succ {u n : ℕ} {markV markA : List ℕ}
    {st : List ℕ × List ℕ × List ℕ × List ℕ} {ps : List (ℕ × ℕ)} {r : ℕ} (hr : r < ps.length) :
    scanOutRun u n markV markA st (ps.take (r + 1)) =
      scanOutStep u n markV markA (scanOutRun u n markV markA st (ps.take r)) (ps[r]'hr) := by
  simp only [scanOutRun, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **Correctness and cost of `flowBfsScanOut`**: scans the incidences of `outNode u` in
`110 * (inc u).length + 45` steps. -/
theorem flowBfsScanOut_meets {w : ℕ} {p : Program} {f enqP : ℕ}
    (hp : p.procs[f]? = some (flowBfsScanOut enqP))
    (henq : Meets w p enqP (enqueueSpec.withCost fun _ _ => 24)) :
    Meets w p f (flowBfsScanOutSpec.withCost fun x _ => 110 * (x.inc x.u).length + 45) := by
  sep_enter ⟨G, inc, markA, markV, B, fl, hd, Qs, vis, par, parE, found, u⟩
    with hG hinc hmA hmV hu hhd hcur huV huB hinv
  sep_apply (adj_eq o b G.n (incNbr inc)).symm
  have hlo := length_offsets G.n (incNbr inc)
  have hO0 : (offsets G.n (incNbr inc))[u]'(by wr_omega) = start (incNbr inc) u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets G.n (incNbr inc))[u + 1]'(by wr_omega) = start (incNbr inc) u + (inc u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ, length_incNbr]
  sep_words
  have hun_word : u + G.n < 2 ^ w := by
    have hvis_len := hinv.vis_len
    have hvis_ne : vis ≠ [] := by intro h; simp [h] at hvis_len; wr_omega
    have := hwords_6 hvis_ne
    wr_omega
  sep_step
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hS0 : scanOutRun u G.n markV markA (Qs, vis, par, parE)
      ((inc u).take (start (incNbr inc) u - start (incNbr inc) u)) = (Qs, vis, par, parE) := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (fun S => Assn.list visA S.2.1) hS0).symm
  sep_apply (congrArg (fun S => Assn.list parA S.2.2.1) hS0).symm
  sep_apply (congrArg (fun S => Assn.list parEA S.2.2.2) hS0).symm
  sep_apply (congrArg (fun S => Assn.queue q (G.n + G.n) (hd + 1) (S.1.drop (hd + 1))) hS0).symm
  sep_for (fun j (t : ℕ × ℕ) =>
    let S := scanOutRun u G.n markV markA (Qs, vis, par, parE) ((inc u).take (j - start (incNbr inc) u))
    ⟨[o, b, e, G.n, mA, mV, visA, parA, parEA, q, u,
      start (incNbr inc) u, start (incNbr inc) u + (inc u).length, u + G.n, j, t.1, t.2],
     start (incNbr inc) u ≤ j,
     100 * (start (incNbr inc) u + (inc u).length - j) + 5,
     [Assn.list o (offsets G.n (incNbr inc)),
      Assn.list b (targets G.n (incNbr inc)),
      Assn.list e (targets G.n (incEdge inc)),
      Assn.list mA markA, Assn.list mV markV,
      Assn.list visA S.2.1, Assn.list parA S.2.2.1, Assn.list parEA S.2.2.2,
      Assn.queue q (G.n + G.n) (hd + 1) (S.1.drop (hd + 1))]⟩) with ⟨v, r⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = start (incNbr inc) u + k := ⟨j - start (incNbr inc) u, by wr_omega⟩
    have hk : k < (inc u).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start (incNbr inc) u + k + 1 - start (incNbr inc) u = k + 1 by wr_omega,
      scanOutRun_take_succ hk]
    have hps_take : ∀ q ∈ (inc u).take k, ∃ h : q.2 < G.m, Joins (G.edge ⟨q.2, h⟩) u q.1 :=
      fun q hq => hinc.1 u hu q (List.mem_of_mem_take hq)
    obtain ⟨hinvS, ⟨newS, hQS, _⟩, _⟩ :=
      scanOutRun_spec hG hmV hmA hu huV huB hps_take hinv hhd hcur
    generalize hS : scanOutRun u G.n markV markA (Qs, vis, par, parE) ((inc u).take k) = S at hinvS hQS ⊢
    rcases S with ⟨Qs', vis', par', parE'⟩
    simp only at hinvS hQS ⊢
    have hlt_tgt := length_targets G.n (incNbr inc)
    have hlt_eid := length_targets_incEdge inc G.n
    have hsu := start_succ (incNbr inc) u
    have hsn := start_mono (incNbr inc) (show u + 1 ≤ G.n by wr_omega)
    have hlen_nbr := length_incNbr inc u
    have hlen_ed := length_incEdge inc u
    have hT : (targets G.n (incNbr inc))[start (incNbr inc) u + k]'(by wr_omega) = ((inc u)[k]'hk).1 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu (by wr_omega)]
      simp [incNbr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hE : (targets G.n (incEdge inc))[start (incNbr inc) u + k]'(by wr_omega) = ((inc u)[k]'hk).2 := by
      rw [← List.getD_eq_getElem _ 0, ← start_incEdge inc u, targets_getD hu (by wr_omega)]
      simp [incEdge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hp_valid := hinc.1 u hu ((inc u)[k]'hk) (List.getElem_mem hk)
    have hv_lt : ((inc u)[k]'hk).1 < G.n := by
      obtain ⟨he, hj⟩ := hp_valid
      have hv := hG (G.edge ⟨((inc u)[k]'hk).2, he⟩) (List.getElem_mem he)
      rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2 ▸ hv.2; exact h1 ▸ hv.1]
    have hvis_len := hinvS.vis_len
    have hpar_len := hinvS.par_len
    have hparE_len := hinvS.parE_len
    sep_step
    rw [hT] at hv_1; subst hv_1
    wr_set v₀ := ((inc u)[k]'hk).1
    wr_set e₀ := ((inc u)[k]'hk).2
    have hgetV : markV[v₀]'(by wr_omega) = markV.getD v₀ 0 := (List.getD_eq_getElem _ _ _).symm
    have hgetA : markA[v₀]'(by wr_omega) = markA.getD v₀ 0 := (List.getD_eq_getElem _ _ _).symm
    have hgetVis : vis'[v₀]'(by wr_omega) = vis'.getD v₀ 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step
    · -- `v₀ = u`: skip
      have hneg : ¬ (v₀ ≠ u ∧ markV.getD v₀ 0 ≠ 0 ∧ markA.getD v₀ 0 = 0 ∧ vis'.getD v₀ 0 = 0) := by
        intro h; exact h.1 hcond
      have hstep_eq : scanOutStep u G.n markV markA (Qs', vis', par', parE') ((inc u)[k]'hk) =
          (Qs', vis', par', parE') := by
        change scanOutStep u G.n markV markA (Qs', vis', par', parE') (v₀, e₀) = _
        dsimp only [scanOutStep]; split_ifs; rfl
      rw [hstep_eq]
      sep_run
    · -- `v₀ ≠ u`
      sep_step
      · -- `markV[v₀] ≠ 0`
        sep_step
        · -- `markA[v₀] = 0`
          sep_step
          · -- `vis'[v₀] = 0`: relax!
            have hcondAll : v₀ ≠ u ∧ markV.getD v₀ 0 ≠ 0 ∧ markA.getD v₀ 0 = 0 ∧ vis'.getD v₀ 0 = 0 :=
              ⟨hcond, hgetV ▸ hcond_1, hgetA ▸ hcond_2, hgetVis ▸ hcond_3⟩
            have hq_lt : Qs'.length < G.n + G.n := hinvS.length_lt (by wr_omega) hcondAll.2.2.2
            have hhd_le' : hd + 1 ≤ Qs'.length := by rw [hQS]; simp; wr_omega
            have hdrop_len : hd + 1 + (Qs'.drop (hd + 1)).length < G.n + G.n := by
              rw [List.length_drop]; wr_omega
            have hstep_eq : scanOutStep u G.n markV markA (Qs', vis', par', parE') ((inc u)[k]'hk) =
                (Qs' ++ [v₀], vis'.set v₀ 1, par'.set v₀ (u + G.n), parE'.set v₀ e₀) := by
              change scanOutStep u G.n markV markA (Qs', vis', par', parE') (v₀, e₀) = _
              dsimp only [scanOutStep]; split_ifs; rfl
            rw [hstep_eq]
            sep_run
            exact (drop_append_singleton hhd_le').symm
          · -- `vis'[v₀] ≠ 0`
            have hneg : ¬ (v₀ ≠ u ∧ markV.getD v₀ 0 ≠ 0 ∧ markA.getD v₀ 0 = 0 ∧ vis'.getD v₀ 0 = 0) :=
              fun h => hcond_3 (hgetVis.trans h.2.2.2)
            have hstep_eq : scanOutStep u G.n markV markA (Qs', vis', par', parE') ((inc u)[k]'hk) =
                (Qs', vis', par', parE') := by
              change scanOutStep u G.n markV markA (Qs', vis', par', parE') (v₀, e₀) = _
              dsimp only [scanOutStep]; split_ifs; rfl
            rw [hstep_eq]
            sep_run
        · -- `markA[v₀] ≠ 0`
          have hneg : ¬ (v₀ ≠ u ∧ markV.getD v₀ 0 ≠ 0 ∧ markA.getD v₀ 0 = 0 ∧ vis'.getD v₀ 0 = 0) :=
            fun h => hcond_2 (hgetA.trans h.2.2.1)
          have hstep_eq : scanOutStep u G.n markV markA (Qs', vis', par', parE') ((inc u)[k]'hk) =
              (Qs', vis', par', parE') := by
            change scanOutStep u G.n markV markA (Qs', vis', par', parE') (v₀, e₀) = _
            dsimp only [scanOutStep]; split_ifs; rfl
          rw [hstep_eq]
          sep_run
      · -- `markV[v₀] = 0`
        have hneg : ¬ (v₀ ≠ u ∧ markV.getD v₀ 0 ≠ 0 ∧ markA.getD v₀ 0 = 0 ∧ vis'.getD v₀ 0 = 0) :=
          fun h => h.2.1 (hgetV.symm.trans hcond_1)
        have hstep_eq : scanOutStep u G.n markV markA (Qs', vis', par', parE') ((inc u)[k]'hk) =
            (Qs', vis', par', parE') := by
          change scanOutStep u G.n markV markA (Qs', vis', par', parE') (v₀, e₀) = _
          dsimp only [scanOutStep]; split_ifs; rfl
        rw [hstep_eq]
        sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    obtain ⟨hinvF, hnewF, hallF⟩ := scanOutRun_spec hG hmV hmA hu huV huB (hinc.1 u hu) hinv hhd hcur
    wr_set S := scanOutRun u G.n markV markA (Qs, vis, par, parE) (inc u)
    sep_apply adj_eq o b G.n (incNbr inc)
    sep_step

/-! ## Pure init and degree-sum helpers for `flowBfsRound` -/

/-- One step of enqueueing sources `v ∈ V ∩ A`. -/
def initSrcStep (n : ℕ) (markV markA : List ℕ) (st : List ℕ × List ℕ × List ℕ) (v : ℕ) :
    List ℕ × List ℕ × List ℕ :=
  let (Qs, vis, par) := st
  if markV.getD v 0 ≠ 0 ∧ markA.getD v 0 ≠ 0 then
    (Qs ++ [v], vis.set v 1, par.set v (n + n))
  else st

/-- Enqueueing all sources among `0, ..., i - 1`. -/
def initSrcRun (n : ℕ) (markV markA : List ℕ) (vis₀ par₀ : List ℕ) (i : ℕ) :
    List ℕ × List ℕ × List ℕ :=
  (List.range i).foldl (initSrcStep n markV markA) ([], vis₀, par₀)

private theorem initSrcRun_succ (n : ℕ) (markV markA vis₀ par₀ : List ℕ) (i : ℕ) :
    initSrcRun n markV markA vis₀ par₀ (i + 1) =
      initSrcStep n markV markA (initSrcRun n markV markA vis₀ par₀ i) i := by
  simp only [initSrcRun, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem initSrcRun_spec {n : ℕ} {markV markA par₀ : List ℕ}
    (hmV : markV.length = n) (hmA : markA.length = n) (hpar₀ : par₀.length = n + n) :
    ∀ i ≤ n,
      let S := initSrcRun n markV markA (List.replicate (n + n) 0) par₀ i
      S.2.1.length = n + n ∧ S.2.2.length = n + n ∧
      S.1.Nodup ∧ (∀ x ∈ S.1, x < i ∧ x ∈ markSet markV ∧ x ∈ markSet markA) ∧
      (∀ v < i, v ∈ markSet markV → v ∈ markSet markA → v ∈ S.1) ∧
      (∀ x < n + n, x ∈ S.1 ↔ S.2.1.getD x 0 ≠ 0) ∧
      (∀ x ∈ S.1, S.2.2.getD x 0 = n + n) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by simp [initSrcRun], by simp [initSrcRun, hpar₀], List.nodup_nil,
      by simp [initSrcRun], by simp, fun x hx => ?_, by simp [initSrcRun]⟩
    simp [initSrcRun, List.getD_eq_getElem?_getD, hx]
  | succ i ih =>
    intro hi
    obtain ⟨hvl, hpl, hnd, hmem, hsrc, hvis, hpar⟩ := ih (by wr_omega)
    rw [initSrcRun_succ]
    generalize hS : initSrcRun n markV markA (List.replicate (n + n) 0) par₀ i = S at hvl hpl hnd hmem hsrc hvis hpar ⊢
    rcases S with ⟨Qs, vis, par⟩
    simp only at hvl hpl hnd hmem hsrc hvis hpar ⊢
    unfold initSrcStep
    split_ifs with hcond
    · have hiV : i ∈ markSet markV := ⟨by wr_omega, hcond.1⟩
      have hiA : i ∈ markSet markA := ⟨by wr_omega, hcond.2⟩
      have hnot : i ∉ Qs := fun h => by have := (hmem i h).1; wr_omega
      refine ⟨by simp [hvl], by simp [hpl], ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton i, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        intro h; subst h; exact hnot ha
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · have := hmem x hx; exact ⟨by wr_omega, this.2.1, this.2.2⟩
        · simp only [List.mem_singleton] at hx; subst hx; exact ⟨by wr_omega, hiV, hiA⟩
      · intro v hv hvV hvA
        by_cases hvi : v = i
        · subst hvi; simp
        · exact List.mem_append_left _ (hsrc v (by wr_omega) hvV hvA)
      · intro x hx
        by_cases hxi : x = i
        · subst hxi; rw [getD_set_self (by wr_omega)]; simp
        · rw [getD_set_ne hxi, List.mem_append, List.mem_singleton, hvis x hx]; simp [hxi]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · have hxi : x ≠ i := fun h => hnot (h ▸ hx)
          rw [getD_set_ne hxi]; exact hpar x hx
        · simp only [List.mem_singleton] at hx; subst hx; exact getD_set_self (by wr_omega)
    · refine ⟨hvl, hpl, hnd, ?_, ?_, hvis, hpar⟩
      · intro x hx; have := hmem x hx; exact ⟨by wr_omega, this.2.1, this.2.2⟩
      · intro v hv hvV hvA
        by_cases hvi : v = i
        · subst hvi; exact absurd ⟨hvV.2, hvA.2⟩ hcond
        · exact hsrc v (by wr_omega) hvV hvA

private theorem initSrcRun_bfsInv {G : Graph} {markV markA markB par₀ parE : List ℕ} {f : FlowState}
    (hmV : markV.length = G.n) (hmA : markA.length = G.n)
    (hpar₀ : par₀.length = G.n + G.n) (hparE : parE.length = G.n) :
    let S := initSrcRun G.n markV markA (List.replicate (G.n + G.n) 0) par₀ G.n
    FlowBfsInv G (markSet markV) (markSet markA) (markSet markB) f G.n 0 S.1 S.2.1 S.2.2 parE (G.n + G.n) := by
  obtain ⟨hvl, hpl, hnd, hmem, hsrc, hvis, hpar⟩ := initSrcRun_spec hmV hmA hpar₀ G.n le_rfl
  generalize hS : initSrcRun G.n markV markA (List.replicate (G.n + G.n) 0) par₀ G.n = S
    at hvl hpl hnd hmem hsrc hvis hpar ⊢
  rcases S with ⟨Qs, vis, par⟩
  simp only at hvl hpl hnd hmem hsrc hvis hpar ⊢
  refine ⟨hvl, hpl, hparE, Nat.zero_le _, hnd, fun x hx => by have := (hmem x hx).1; wr_omega, hvis,
    ?_, by simp, fun v hvV hvA => hsrc v (hmV ▸ hvV.1) hvV hvA, ?_⟩
  · intro i hi
    have hmi := hmem (Qs[i]'hi) (List.getElem_mem hi)
    have hof : (SplitNode.ofNat G.n (Qs[i]'hi)).vertex = Qs[i]'hi := by
      simp [SplitNode.ofNat, hmi.1, SplitNode.vertex]
    exact ⟨by rw [hof]; exact hmi.2.1, Or.inl ⟨hpar _ (List.getElem_mem hi), Qs[i]'hi, hmi.2.1, hmi.2.2, rfl⟩⟩
  · left
    refine ⟨rfl, fun b hbV _ hbQ => ?_⟩
    have := (hmem (b + G.n) hbQ).1
    wr_omega

/-- Sum of `inc` lengths for `outNode` entries `x ≥ n` in a list `l` of split nodes. -/
def outDegSum (inc : ℕ → List (ℕ × ℕ)) (n : ℕ) (l : List ℕ) : ℕ :=
  (l.map fun x => if n ≤ x then (inc (x - n)).length else 0).sum

private theorem outDegSum_take_succ (inc : ℕ → List (ℕ × ℕ)) (n : ℕ) {l : List ℕ} {hd : ℕ}
    (hhd : hd < l.length) :
    outDegSum inc n (l.take (hd + 1)) =
      outDegSum inc n (l.take hd) + if n ≤ l[hd]'hhd then (inc (l[hd]'hhd - n)).length else 0 := by
  simp only [outDegSum, List.take_add_one, List.getElem?_eq_getElem hhd, Option.toList_some,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

private theorem outDegSum_le (inc : ℕ → List (ℕ × ℕ)) (n : ℕ) {l : List ℕ}
    (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n + n) :
    outDegSum inc n l ≤ start (incNbr inc) n := by
  have h1 : outDegSum inc n l =
      (((l.filter (n ≤ ·)).map fun x => x - n).map fun u => (inc u).length).sum := by
    induction l with
    | nil => simp [outDegSum]
    | cons x xs ih =>
      simp only [outDegSum, List.map_cons, List.sum_cons, List.filter_cons]
      have hnd' := (List.nodup_cons.mp hnd).2
      have hlt' := fun z hz => hlt z (List.mem_cons_of_mem _ hz)
      by_cases hx : n ≤ x
      · simp only [hx, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
        exact congrArg ((inc (x - n)).length + ·) (ih hnd' hlt')
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih hnd' hlt'
  rw [h1]
  wr_set us := (l.filter (n ≤ ·)).map fun x => x - n
  have hus_nd : us.Nodup := by
    refine List.Nodup.map_on ?_ (hnd.filter _)
    intro x hx y hy hxy
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    wr_omega
  have hus_lt : ∀ u ∈ us, u < n := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    have := hlt x hx.1; wr_omega
  rw [start, ← List.sum_toFinset _ hus_nd, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  have hsub : us.toFinset ⊆ Finset.range n := fun u hu =>
    Finset.mem_range.mpr (hus_lt u (List.mem_toFinset.mp hu))
  calc ∑ u ∈ us.toFinset, (inc u).length
      = ∑ u ∈ us.toFinset, (incNbr inc u).length :=
        Finset.sum_congr rfl fun u _ => (length_incNbr inc u).symm
    _ ≤ ∑ u ∈ Finset.range n, (incNbr inc u).length :=
        Finset.sum_le_sum_of_subset hsub

/-! ## Verification of `flowBfsRound` -/

/-- Explicit cost of one BFS round: `O(n + start (incNbr inc) n + 1)`. -/
def bfsRoundCost (n totalInc : ℕ) : ℕ :=
  600 * n + 110 * totalInc + 100

set_option maxHeartbeats 600000 in
/-- **Correctness and cost of `flowBfsRound`**: one BFS round in the split-vertex residual graph
runs in `O(n + start (incNbr inc) n + 1)` steps. -/
theorem flowBfsRound_meets {w : ℕ} {p : Program} {f fillP enqP deqP qszP scanOutP : ℕ}
    (hp : p.procs[f]? = some (flowBfsRound fillP enqP deqP qszP scanOutP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (henq : Meets w p enqP (enqueueSpec.withCost fun _ _ => 24))
    (hdeq : Meets w p deqP (dequeueSpec.withCost fun _ _ => 17))
    (hqsz : Meets w p qszP (queueSizeSpec.withCost fun _ _ => 8))
    (hscan : Meets w p scanOutP (flowBfsScanOutSpec.withCost fun x _ => 110 * (x.inc x.u).length + 45)) :
    Meets w p f ((flowBfsRoundSpec w).withCost fun x _ => bfsRoundCost x.G.n (start (incNbr x.inc) x.G.n)) := by
  sep_enter ⟨G, inc, markA, markB, markV, fl, vis₀, par₀, parE₀⟩
    with hG hinc hmA hmB hmV hfl hvis₀ hpar₀ hparE₀ hnnw hw1
  sep_step
  sep_step
  sep_apply block_open_two q (G.n + G.n)
  sep_step
  sep_step
  sep_apply queue_of_zeros q (G.n + G.n)
  -- Prepare `initSrcRun` at `i = 0`
  have hI0 : initSrcRun G.n markV markA (List.replicate (G.n + G.n) 0) par₀ 0 =
      ([], List.replicate (G.n + G.n) 0, par₀) := rfl
  sep_apply (congrArg (fun S => Assn.list visA S.2.1) hI0).symm
  sep_apply (congrArg (fun S => Assn.list parA S.2.2) hI0).symm
  sep_apply (congrArg (fun S => Assn.queue q (G.n + G.n) 0 S.1) hI0).symm
  sep_for (fun i (r : ℕ) =>
    let S := initSrcRun G.n markV markA (List.replicate (G.n + G.n) 0) par₀ i
    ⟨[o, b, e, G.n, mA, mB, mV, usedA, prevVA, visA, parA, parEA, q, G.n + G.n, r, i, 0, 0, 0, 0, 0],
     i ≤ G.n,
     80 * (G.n - i) + (460 * G.n + 110 * start (incNbr inc) G.n + 60),
     [Assn.adj o b G.n (incNbr inc), Assn.list e (targets G.n (incEdge inc)),
      Assn.list mA markA, Assn.list mB markB, Assn.list mV markV,
      Assn.list usedA (usedList G.n fl), Assn.list prevVA (prevVList G.n fl),
      Assn.list visA S.2.1, Assn.list parA S.2.2, Assn.list parEA parE₀,
      Assn.queue q (G.n + G.n) 0 S.1]⟩) with r
  · rw [initSrcRun_succ]
    obtain ⟨hvl, hpl, hnd, hmem, -, -, -⟩ := initSrcRun_spec hmV hmA hpar₀ v (by wr_omega)
    generalize hS : initSrcRun G.n markV markA (List.replicate (G.n + G.n) 0) par₀ v = S
      at hvl hpl hnd hmem ⊢
    rcases S with ⟨Qs, vis, par⟩
    simp only at hvl hpl hnd hmem ⊢
    have hqle : Qs.length ≤ v := by
      rw [← List.toFinset_card_of_nodup hnd]
      calc Qs.toFinset.card ≤ (Finset.range v).card :=
            Finset.card_le_card fun z hz => Finset.mem_range.mpr (hmem z (List.mem_toFinset.mp hz)).1
        _ = v := Finset.card_range v
    have hgetV : markV[v]'(by wr_omega) = markV.getD v 0 := (List.getD_eq_getElem _ _ _).symm
    have hgetA : markA[v]'(by wr_omega) = markA.getD v 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step
    · sep_step
      · have hcondAll : markV.getD v 0 ≠ 0 ∧ markA.getD v 0 ≠ 0 := ⟨hgetV ▸ hcond, hgetA ▸ hcond_1⟩
        have hstep_eq : initSrcStep G.n markV markA (Qs, vis, par) v =
            (Qs ++ [v], vis.set v 1, par.set v (G.n + G.n)) := by
          dsimp only [initSrcStep]; split_ifs; rfl
        rw [hstep_eq]; sep_run
      · have hneg : ¬ (markV.getD v 0 ≠ 0 ∧ markA.getD v 0 ≠ 0) :=
          fun h => h.2 (hgetA.symm.trans hcond_1)
        have hstep_eq : initSrcStep G.n markV markA (Qs, vis, par) v = (Qs, vis, par) := by
          dsimp only [initSrcStep]; split_ifs; rfl
        rw [hstep_eq]; sep_run
    · have hneg : ¬ (markV.getD v 0 ≠ 0 ∧ markA.getD v 0 ≠ 0) :=
        fun h => h.1 (hgetV.symm.trans hcond)
      have hstep_eq : initSrcStep G.n markV markA (Qs, vis, par) v = (Qs, vis, par) := by
        dsimp only [initSrcStep]; split_ifs; rfl
      rw [hstep_eq]; sep_run
  · -- After source initialization loop: enter BFS `while` loop
    clear hinv
    have hinv0 := initSrcRun_bfsInv (G := G) (markB := markB) (f := fl) hmV hmA hpar₀ hparE₀
    generalize hS : initSrcRun G.n markV markA (List.replicate (G.n + G.n) 0) par₀ G.n = S at hinv0 ⊢
    rcases S with ⟨Qs₀, vis₁, par₁⟩
    simp only at hinv0 ⊢
    sep_step
    sep_step
    sep_while
      (fun (st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let (hd, Qs, vis, par, parE, found, r, x, y, u) := st
        (⟨[o, b, e, G.n, mA, mB, mV, usedA, prevVA, visA, parA, parEA, q,
           G.n + G.n, r, G.n, found, (Qs.drop hd).length, x, y, u],
          FlowBfsInv G (markSet markV) (markSet markA) (markSet markB) fl G.n hd Qs vis par parE found,
          230 * (G.n + G.n - hd) +
            110 * (start (incNbr inc) G.n - outDegSum inc G.n (Qs.take hd)) + 15,
          [Assn.adj o b G.n (incNbr inc), Assn.list e (targets G.n (incEdge inc)),
           Assn.list mA markA, Assn.list mB markB, Assn.list mV markV,
           Assn.list usedA (usedList G.n fl), Assn.list prevVA (prevVList G.n fl),
           Assn.list visA vis, Assn.list parA par, Assn.list parEA parE,
           Assn.queue q (G.n + G.n) hd (Qs.drop hd)]⟩ : SInv))
      (fun st => G.n + G.n - st.1)
      from (0, Qs₀, vis₁, par₁, parE₀, G.n + G.n, r, 0, 0, 0)
      with ⟨hd, Qs, vis, par, parE, found, r_w, x_w, y_w, u_w⟩
    · -- Loop body: `(Qs.drop hd).length ≠ 0`, so `hd < Qs.length`
      have hhd : hd < Qs.length := by
        have := hinv.hd_le; rw [List.length_drop] at hcond; wr_omega
      have hle_q := hinv.length_le
      have hx_lt : Qs[hd]'hhd < G.n + G.n := hinv.lt _ (List.getElem_mem hhd)
      have hx_getD : Qs.getD hd 0 = Qs[hd]'hhd := List.getD_eq_getElem _ _ hhd
      have hxV : (SplitNode.ofNat G.n (Qs[hd]'hhd)).vertex ∈ markSet markV :=
        (hinv.parent_ok hd hhd).1
      have hdrop_cons : Qs.drop hd = (Qs[hd]'hhd) :: Qs.drop (hd + 1) :=
        List.drop_eq_getElem_cons hhd
      have hdeg_step := outDegSum_take_succ inc G.n hhd
      have hdeg_le := outDegSum_le inc G.n (hinv.nodup.sublist (List.take_sublist (hd + 1) Qs))
        (fun z hz => hinv.lt z (List.mem_of_mem_take hz))
      have hvis_len := hinv.vis_len
      have hpar_len := hinv.par_len
      have hparE_len := hinv.parE_len
      sep_apply (congrArg (Assn.queue q (G.n + G.n) hd) hdrop_cons)
      sep_step
      wr_set x := Qs[hd]'hhd
      sep_step
      · -- Branch `x < G.n`: `ofNat G.n x = inNode x`
        have hof_x : SplitNode.ofNat G.n x = .inNode x := by simp [SplitNode.ofNat, hcond_1]
        have hxV' : x ∈ markSet markV := by rwa [hof_x] at hxV
        have hused_get : (usedList G.n fl)[x]'(by rw [length_usedList]; exact hcond_1) =
            if fl.used x then 1 else 0 := usedList_getElem fl _
        sep_step
        · -- `used[x] == 0`, i.e., `fl.used x = false`: relax `fwdVert: inNode x → outNode x`
          have hfl_u : fl.used x = false := by
            rw [hused_get] at hcond_2; cases h : fl.used x <;> simp [h] at hcond_2 ⊢
          have hstep_fv : ResStep G (markSet markV) (markSet markA) (markSet markB) fl
              (SplitNode.ofNat G.n (Qs.getD hd 0)) (SplitNode.ofNat G.n (x + G.n))
              (if G.n ≤ Qs.getD hd 0 ∧ x + G.n < G.n ∧ Qs.getD hd 0 - G.n ≠ x + G.n then some 0 else none) := by
            rw [hx_getD, hof_x]
            simp only [show ¬ (G.n ≤ x) by wr_omega, false_and, ↓reduceIte,
              SplitNode.ofNat, show ¬ (x + G.n < G.n) by wr_omega, Nat.add_sub_cancel]
            exact ResStep.fwdVert hxV' hfl_u
          have hclose_of : ∀ {Qs' : List ℕ}, x + G.n ∈ Qs' →
              ∀ y e?, ResStep G (markSet markV) (markSet markA) (markSet markB) fl
                (SplitNode.ofNat G.n (Qs'.getD hd 0)) y e? →
                Qs'.getD hd 0 = x → y.toNat G.n ∈ Qs' := by
            intro Qs' hmem y e? hs hq
            rw [hq, hof_x] at hs
            cases hs with
            | fwdVert _ _ => exact hmem
            | bwdEdge hprev =>
              rw [hfl.prevV_eq_none_of_not_used hfl_u] at hprev; cases hprev
          sep_step; sep_step
          subst hy
          have hgetVis : vis[x + G.n]'(by wr_omega) = vis.getD (x + G.n) 0 :=
            (List.getD_eq_getElem _ _ _).symm
          sep_step
          · -- `vis[x + n] == 0`
            have hqlt : Qs.length < G.n + G.n := hinv.length_lt (by wr_omega) (hgetVis ▸ hcond_3)
            have hdrop_lt : hd + 1 + (Qs.drop (hd + 1)).length < G.n + G.n := by
              rw [List.length_drop]; wr_omega
            have hgetB : markB[x]'(by wr_omega) = markB.getD x 0 := (List.getD_eq_getElem _ _ _).symm
            sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
            have hdrop_app := (drop_append_singleton (x := x + G.n) (by wr_omega : hd + 1 ≤ Qs.length)).symm
            sep_apply (congrArg (Assn.queue q (G.n + G.n) (hd + 1)) hdrop_app)
            sep_step
            · -- `markB[x] ≠ 0`: `x ∈ B`
              have hxB : x ∈ markSet markB := ⟨by wr_omega, hgetB ▸ hcond_4⟩
              sep_step
              · -- `found == n + n`: update `found := x + n`
                have hinv1 := hinv.addChild hhd (y := x + G.n) (e := 0) (by wr_omega)
                  (hgetVis ▸ hcond_3) (by simp [SplitNode.ofNat, show ¬ (x + G.n < G.n) by wr_omega, SplitNode.vertex, hxV'])
                  hstep_fv (Or.inr ⟨rfl, x, hxV', hxB, rfl⟩)
                simp only [hx_getD, show ¬ (G.n ≤ x) by wr_omega, false_and, ↓reduceIte] at hinv1
                have hinv2 := hinv1.advanceHd (by simp; wr_omega)
                  (fun y e? hs => hclose_of (by simp) y e? hs (by rw [List.getD_append _ _ _ _ hhd, hx_getD]))
                have htake_eq : (Qs ++ [x + G.n]).take (hd + 1) = Qs.take (hd + 1) :=
                  List.take_append_of_le_length (by wr_omega)
                sep_run
                rw [htake_eq, hdeg_step]; simp only [show ¬ (G.n ≤ x) by wr_omega, ↓reduceIte, add_zero]
                push_cast; wr_omega
              · -- `found ≠ n + n`: keep `found`
                have hinv1 := hinv.addChild hhd (y := x + G.n) (e := 0) (by wr_omega)
                  (hgetVis ▸ hcond_3) (by simp [SplitNode.ofNat, show ¬ (x + G.n < G.n) by wr_omega, SplitNode.vertex, hxV'])
                  hstep_fv (Or.inl ⟨rfl, fun h => absurd h hcond_5⟩)
                simp only [hx_getD, show ¬ (G.n ≤ x) by wr_omega, false_and, ↓reduceIte] at hinv1
                have hinv2 := hinv1.advanceHd (by simp; wr_omega)
                  (fun y e? hs => hclose_of (by simp) y e? hs (by rw [List.getD_append _ _ _ _ hhd, hx_getD]))
                have htake_eq : (Qs ++ [x + G.n]).take (hd + 1) = Qs.take (hd + 1) :=
                  List.take_append_of_le_length (by wr_omega)
                sep_run
                rw [htake_eq, hdeg_step]; simp only [show ¬ (G.n ≤ x) by wr_omega, ↓reduceIte, add_zero]
                push_cast; wr_omega
            · -- `markB[x] == 0`: `x ∉ B`
              have hxnotB : x ∉ markSet markB := fun h => h.2 (hgetB.symm.trans hcond_4)
              have hinv1 := hinv.addChild hhd (y := x + G.n) (e := 0) (by wr_omega)
                (hgetVis ▸ hcond_3) (by simp [SplitNode.ofNat, show ¬ (x + G.n < G.n) by wr_omega, SplitNode.vertex, hxV'])
                hstep_fv (Or.inl ⟨rfl, fun _ b _ hbB heq => hxnotB (by rwa [show x = b by wr_omega])⟩)
              simp only [hx_getD, show ¬ (G.n ≤ x) by wr_omega, false_and, ↓reduceIte] at hinv1
              have hinv2 := hinv1.advanceHd (by simp; wr_omega)
                (fun y e? hs => hclose_of (by simp) y e? hs (by rw [List.getD_append _ _ _ _ hhd, hx_getD]))
              have htake_eq : (Qs ++ [x + G.n]).take (hd + 1) = Qs.take (hd + 1) :=
                List.take_append_of_le_length (by wr_omega)
              sep_run
              rw [htake_eq, hdeg_step]; simp only [show ¬ (G.n ≤ x) by wr_omega, ↓reduceIte, add_zero]
              push_cast; wr_omega
          · -- `vis[x + n] ≠ 0`: already in `Qs`
            have hmem : x + G.n ∈ Qs := (hinv.vis_iff (x + G.n) (by wr_omega)).mpr (hgetVis ▸ hcond_3)
            have hinv2 := hinv.advanceHd hhd (fun y e? hs => hclose_of hmem y e? hs hx_getD)
            sep_run
        · -- `used[x] ≠ 0`, i.e., `fl.used x = true`: relax `bwdEdge: inNode x → outNode u` if `prevV[x] < n`
          have hfl_u : fl.used x = true := by
            rw [hused_get] at hcond_2; cases h : fl.used x <;> simp [h] at hcond_2 ⊢
          have hprev_get : (prevVList G.n fl)[x]'(by rw [length_prevVList]; exact hcond_1) =
              (fl.prevV x).getD G.n := prevVList_getElem fl _
          sep_step; sep_step
          rw [hprev_get] at hu; subst hu
          sep_step
          · -- `(fl.prevV x).getD G.n < G.n`, so `fl.prevV x = some u`
            have hprev_some : ∃ u, fl.prevV x = some u ∧ u < G.n := by
              cases hp : fl.prevV x with
              | none => simp [hp] at hcond_3
              | some u => exact ⟨u, rfl, by simpa [hp] using hcond_3⟩
            obtain ⟨u, hprev_eq, hu_lt⟩ := hprev_some
            have hgetD_u : (fl.prevV x).getD G.n = u := by simp [hprev_eq]
            have hnv_eq : fl.nextV u = some x := (hfl.nextV_prevV u x).mpr hprev_eq
            have huV : u ∈ markSet markV := hfl.used_mem_V u (hfl.used_of_nextV hnv_eq).1
            have hunotB : u ∉ markSet markB := hfl.not_mem_B_of_nextV hnv_eq
            have hstep_be : ResStep G (markSet markV) (markSet markA) (markSet markB) fl
                (SplitNode.ofNat G.n (Qs.getD hd 0)) (SplitNode.ofNat G.n (u + G.n))
                (if G.n ≤ Qs.getD hd 0 ∧ u + G.n < G.n ∧ Qs.getD hd 0 - G.n ≠ u + G.n then some 0 else none) := by
              rw [hx_getD, hof_x]
              simp only [show ¬ (G.n ≤ x) by wr_omega, false_and, ↓reduceIte,
                SplitNode.ofNat, show ¬ (u + G.n < G.n) by wr_omega, Nat.add_sub_cancel]
              exact ResStep.bwdEdge hprev_eq
            have hclose_be : ∀ {Qs' : List ℕ}, u + G.n ∈ Qs' →
                ∀ y e?, ResStep G (markSet markV) (markSet markA) (markSet markB) fl
                  (SplitNode.ofNat G.n (Qs'.getD hd 0)) y e? →
                  Qs'.getD hd 0 = x → y.toNat G.n ∈ Qs' := by
              intro Qs' hmem y e? hs hq
              rw [hq, hof_x] at hs
              cases hs with
              | fwdVert _ hu0 => simp [hfl_u] at hu0
              | bwdEdge hp' =>
                rw [hprev_eq, Option.some.injEq] at hp'; subst hp'; exact hmem
            sep_step; sep_step
            rw [hgetD_u] at hy; subst hy
            have hgetVis : vis[u + G.n]'(by wr_omega) = vis.getD (u + G.n) 0 :=
              (List.getD_eq_getElem _ _ _).symm
            sep_step
            · -- `vis[u + n] == 0`
              have hqlt : Qs.length < G.n + G.n := hinv.length_lt (by wr_omega) (hgetVis ▸ hcond_4)
              have hdrop_lt : hd + 1 + (Qs.drop (hd + 1)).length < G.n + G.n := by
                rw [List.length_drop]; wr_omega
              sep_step; sep_step; sep_step; sep_step; sep_step
              have hdrop_app := (drop_append_singleton (x := u + G.n) (by wr_omega : hd + 1 ≤ Qs.length)).symm
              sep_apply (congrArg (Assn.queue q (G.n + G.n) (hd + 1)) hdrop_app)
              have hinv1 := hinv.addChild hhd (y := u + G.n) (e := 0) (by wr_omega)
                (hgetVis ▸ hcond_4)
                (by simp [SplitNode.ofNat, show ¬ (u + G.n < G.n) by wr_omega, SplitNode.vertex, huV])
                hstep_be
                (Or.inl ⟨rfl, fun _ b _ hbB heq => hunotB (by rwa [show u = b by wr_omega])⟩)
              simp only [hx_getD, show ¬ (G.n ≤ x) by wr_omega, false_and, ↓reduceIte] at hinv1
              have hinv2 := hinv1.advanceHd (by simp; wr_omega)
                (fun y e? hs => hclose_be (by simp) y e? hs (by rw [List.getD_append _ _ _ _ hhd, hx_getD]))
              have htake_eq : (Qs ++ [u + G.n]).take (hd + 1) = Qs.take (hd + 1) :=
                List.take_append_of_le_length (by wr_omega)
              sep_run
              rw [htake_eq, hdeg_step]; simp only [show ¬ (G.n ≤ x) by wr_omega, ↓reduceIte, add_zero]
              push_cast; wr_omega
            · -- `vis[u + n] ≠ 0`
              have hmem : u + G.n ∈ Qs := (hinv.vis_iff (u + G.n) (by wr_omega)).mpr (hgetVis ▸ hcond_4)
              have hinv2 := hinv.advanceHd hhd (fun y e? hs => hclose_be hmem y e? hs hx_getD)
              sep_run
          · -- `(fl.prevV x).getD G.n ≥ G.n`: so `fl.prevV x = none` (dead end!)
            have hprev_none : fl.prevV x = none := by
              cases hp : fl.prevV x with
              | none => rfl
              | some u =>
                have huV := hfl.used_mem_V u (hfl.used_of_nextV ((hfl.nextV_prevV u x).mpr hp)).1
                have hu_lt : u < G.n := hmV ▸ huV.1
                simp [hp] at hcond_3; wr_omega
            have hinv2 := hinv.advanceHd hhd fun y e? hs => by
              rw [hx_getD, hof_x] at hs
              cases hs with
              | fwdVert _ hu0 => simp [hfl_u] at hu0
              | bwdEdge hp' => rw [hprev_none] at hp'; cases hp'
            sep_run
      · -- Branch `x ≥ G.n`: `u = x - G.n < G.n`, `ofNat G.n x = outNode u`
        have hu_lt : x - G.n < G.n := by wr_omega
        have hof_x : SplitNode.ofNat G.n x = .outNode (x - G.n) := by
          simp [SplitNode.ofNat, hcond_1]
        have huV : x - G.n ∈ markSet markV := by rwa [hof_x] at hxV
        have hux : x - G.n + G.n = x := by wr_omega
        have hclose_out : ∀ {Qs' : List ℕ},
            Qs'.getD hd 0 = x →
            (fl.used (x - G.n) = true → x - G.n ∈ Qs') →
            (x - G.n ∉ markSet markB → ∀ p ∈ inc (x - G.n),
              p.1 ≠ x - G.n → p.1 ∈ markSet markV → p.1 ∉ markSet markA → p.1 ∈ Qs') →
            ∀ y e?, ResStep G (markSet markV) (markSet markA) (markSet markB) fl
              (SplitNode.ofNat G.n (Qs'.getD hd 0)) y e? → y.toNat G.n ∈ Qs' := by
          intro Qs' hq hbwd hfwd y e? hs
          rw [hq, hof_x] at hs
          cases hs with
          | bwdVert hu => exact hbwd hu
          | fwdEdge _ hvV huB hvA hne he hjoin =>
            have hmem_inc : (_, _) ∈ inc (x - G.n) := hinc.2.1 ⟨_, he⟩ (x - G.n) _ hjoin
            exact hfwd huB _ hmem_inc hne.symm hvV hvA
        have hgetB : markB[x - G.n]'(by wr_omega) = markB.getD (x - G.n) 0 :=
          (List.getD_eq_getElem _ _ _).symm
        -- First handle `u := x - n` and the backward vertex arc `outNode u → inNode u`
        sep_step; sep_step
        subst hu
        have hused_get : (usedList G.n fl)[x - G.n]'(by rw [length_usedList]; exact hu_lt) =
            if fl.used (x - G.n) then 1 else 0 := usedList_getElem fl _
        sep_step; sep_step
        · -- `used[u] ≠ 0`: `fl.used u = true`
          have hfl_u : fl.used (x - G.n) = true := by
            rw [hused_get] at hcond_2; cases h : fl.used (x - G.n) <;> simp [h] at hcond_2 ⊢
          have hgetVis : vis[x - G.n]'(by wr_omega) = vis.getD (x - G.n) 0 :=
            (List.getD_eq_getElem _ _ _).symm
          sep_step
          · -- `vis[u] == 0`: add `u` to queue!
            have hqlt : Qs.length < G.n + G.n := hinv.length_lt (by wr_omega) (hgetVis ▸ hcond_3)
            have hdrop_lt : hd + 1 + (Qs.drop (hd + 1)).length < G.n + G.n := by
              rw [List.length_drop]; wr_omega
            sep_step; sep_step; sep_step; sep_step; sep_step
            have hdrop_app := (drop_append_singleton (x := x - G.n) (by wr_omega : hd + 1 ≤ Qs.length)).symm
            sep_apply (congrArg (Assn.queue q (G.n + G.n) (hd + 1)) hdrop_app)
            have hstep_bv : ResStep G (markSet markV) (markSet markA) (markSet markB) fl
                (SplitNode.ofNat G.n (Qs.getD hd 0)) (SplitNode.ofNat G.n (x - G.n))
                (if G.n ≤ Qs.getD hd 0 ∧ x - G.n < G.n ∧ Qs.getD hd 0 - G.n ≠ x - G.n then some 0 else none) := by
              rw [hx_getD, hof_x]
              simp only [show ¬ (x - G.n ≠ x - G.n) from not_not.mpr rfl, and_false, ↓reduceIte,
                SplitNode.ofNat, hu_lt]
              exact ResStep.bwdVert hfl_u
            have hinv1 := hinv.addChild hhd (y := x - G.n) (e := 0) (by wr_omega)
              (hgetVis ▸ hcond_3) (by simp [SplitNode.ofNat, hu_lt, SplitNode.vertex, huV])
              hstep_bv (Or.inl ⟨rfl, fun _ b _ _ => by wr_omega⟩)
            simp only [hx_getD, show ¬ (x - G.n ≠ x - G.n) from not_not.mpr rfl, and_false, ↓reduceIte] at hinv1
            have hhd1 : hd < (Qs ++ [x - G.n]).length := by simp; wr_omega
            have hcur1 : (Qs ++ [x - G.n]).getD hd 0 = x - G.n + G.n := by
              rw [List.getD_append _ _ _ _ hhd, hx_getD, hux]
            have htake1 : (Qs ++ [x - G.n]).take (hd + 1) = Qs.take (hd + 1) :=
              List.take_append_of_le_length (by wr_omega)
            sep_step
            · -- `markB[u] == 0`: call `scanOutP`!
              have hunotB : x - G.n ∉ markSet markB := fun h => h.2 (hgetB.symm.trans hcond_4)
              sep_step from ⟨G, inc, markA, markV, markSet markB, fl, hd, Qs ++ [x - G.n],
                vis.set (x - G.n) 1, par.set (x - G.n) x, parE, found, x - G.n⟩
                with hnew_s hall_s hinv_s
              obtain ⟨new_s, hQs_eq, _⟩ := hnew_s
              have hhd_s : hd < Qs'.length := by rw [hQs_eq]; simp; wr_omega
              have htake_s : Qs'.take (hd + 1) = Qs.take (hd + 1) := by
                rw [hQs_eq, List.take_append_of_le_length (by simp; wr_omega), htake1]
              have hcur_s : Qs'.getD hd 0 = x := by
                rw [hQs_eq, List.getD_append _ _ _ _ hhd1, hcur1, hux]
              have hinv2 := hinv_s.advanceHd hhd_s
                (hclose_out hcur_s (fun _ => by rw [hQs_eq]; simp) (fun _ => hall_s))
              sep_run
              rw [htake_s, hdeg_step]; simp only [show G.n ≤ x by wr_omega, ↓reduceIte]
              push_cast; wr_omega
            · -- `markB[u] ≠ 0`: `u ∈ B`, no forward edges
              have huB : x - G.n ∈ markSet markB := ⟨by wr_omega, hgetB ▸ hcond_4⟩
              have hinv2 := hinv1.advanceHd hhd1
                (hclose_out (hcur1.trans hux) (fun _ => by simp) (fun h => absurd huB h))
              sep_run
              rw [htake1, hdeg_step]; simp only [show G.n ≤ x by wr_omega, ↓reduceIte]
              push_cast; wr_omega
          · -- `vis[u] ≠ 0`: `u` already in `Qs`
            have hu_mem : x - G.n ∈ Qs := (hinv.vis_iff (x - G.n) (by wr_omega)).mpr (hgetVis ▸ hcond_3)
            sep_step; sep_step
            · -- `markB[u] == 0`: call `scanOutP`!
              have hunotB : x - G.n ∉ markSet markB := fun h => h.2 (hgetB.symm.trans hcond_4)
              sep_step from ⟨G, inc, markA, markV, markSet markB, fl, hd, Qs, vis, par, parE, found, x - G.n⟩
                with hnew_s hall_s hinv_s
              obtain ⟨new_s, hQs_eq, _⟩ := hnew_s
              have hhd_s : hd < Qs'.length := by rw [hQs_eq]; simp; wr_omega
              have htake_s : Qs'.take (hd + 1) = Qs.take (hd + 1) := by
                rw [hQs_eq, List.take_append_of_le_length (by wr_omega)]
              have hcur_s : Qs'.getD hd 0 = x := by
                rw [hQs_eq, List.getD_append _ _ _ _ hhd, hx_getD]
              have hinv2 := hinv_s.advanceHd hhd_s
                (hclose_out hcur_s (fun _ => by rw [hQs_eq]; exact List.mem_append_left _ hu_mem) (fun _ => hall_s))
              sep_run
              rw [htake_s, hdeg_step]; simp only [show G.n ≤ x by wr_omega, ↓reduceIte]
              push_cast; wr_omega
            · -- `markB[u] ≠ 0`: `u ∈ B`
              have huB : x - G.n ∈ markSet markB := ⟨by wr_omega, hgetB ▸ hcond_4⟩
              have hinv2 := hinv.advanceHd hhd
                (hclose_out hx_getD (fun _ => hu_mem) (fun h => absurd huB h))
              sep_run
        · -- `used[u] == 0`: `fl.used u = false`, no backward vertex arc
          have hfl_u : fl.used (x - G.n) = false := by
            rw [hused_get] at hcond_2; cases h : fl.used (x - G.n) <;> simp [h] at hcond_2 ⊢
          sep_step; sep_step
          · -- `markB[u] == 0`: call `scanOutP`!
            have hunotB : x - G.n ∉ markSet markB := fun h => h.2 (hgetB.symm.trans hcond_3)
            sep_step from ⟨G, inc, markA, markV, markSet markB, fl, hd, Qs, vis, par, parE, found, x - G.n⟩
              with hnew_s hall_s hinv_s
            obtain ⟨new_s, hQs_eq, _⟩ := hnew_s
            have hhd_s : hd < Qs'.length := by rw [hQs_eq]; simp; wr_omega
            have htake_s : Qs'.take (hd + 1) = Qs.take (hd + 1) := by
              rw [hQs_eq, List.take_append_of_le_length (by wr_omega)]
            have hcur_s : Qs'.getD hd 0 = x := by
              rw [hQs_eq, List.getD_append _ _ _ _ hhd, hx_getD]
            have hinv2 := hinv_s.advanceHd hhd_s
              (hclose_out hcur_s (fun h => by simp [hfl_u] at h) (fun _ => hall_s))
            sep_run
            rw [htake_s, hdeg_step]; simp only [show G.n ≤ x by wr_omega, ↓reduceIte]
            push_cast; wr_omega
          · -- `markB[u] ≠ 0`: `u ∈ B`
            have huB : x - G.n ∈ markSet markB := ⟨by wr_omega, hgetB ▸ hcond_3⟩
            have hinv2 := hinv.advanceHd hhd
              (hclose_out hx_getD (fun h => by simp [hfl_u] at h) (fun h => absurd huB h))
            sep_run
    · -- Exit `while`: `(Qs.drop hd).length = 0`, so `hd = Qs.length`!
      have hhd_eq : hd = Qs.length := by
        have := hinv.hd_le; rw [List.length_drop] at hcond; wr_omega
      subst hhd_eq
      have hfound_le : found ≤ G.n + G.n := by
        rcases hinv.found_ok with ⟨rfl, _⟩ | ⟨hmem, _⟩
        · exact le_rfl
        · exact (hinv.lt _ hmem).le
      sep_apply queue_le_block q (G.n + G.n) Qs.length (Qs.drop Qs.length)
      sep_step
      sep_exists o, b, e, mA, mB, mV, usedA, prevVA, visA, parA, parEA, q, Qs, vis, par, parE
      have hle_q := hinv.length_le
      have hdeg_le := outDegSum_le inc G.n (hinv.nodup.sublist (List.take_sublist Qs.length Qs))
        (fun z hz => hinv.lt z (List.mem_of_mem_take hz))
      wr_omega
  · simp only [bfsRoundCost]; push_cast; wr_omega

end MinorDecomp.Flow

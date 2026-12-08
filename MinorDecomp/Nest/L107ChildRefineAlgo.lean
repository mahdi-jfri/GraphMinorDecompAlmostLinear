module

public import MinorDecomp.Nest.L107ChildPeelLabN
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Strictly Linear 2-Terminal Boundary Cell Refinement (`L107ChildRefineAlgo`)

Implements and verifies deterministic in-place 2-terminal boundary cell refinement matching
`l107ChildRefineList` (`L107ChildRefineMath.lean`) in strictly linear `O(M.F + nBdry + 1)` time:

- `l107FindOneCorner`: walks the `faceStep`-orbit of `f` to return `l107ChildFindCorner M f v` in
  `O(M.faceLength f + 1)` time.
- `l107ChildRefineBdry`: refines all `nBdry` pairwise face-disjoint 2-terminal boundary cells in
  place via `l107FindOneCorner` and `pcAddEdge`, proving `∑ i, M.faceLength (faces i) ≤ M.F` so
  total runtime is `O(M.F + nBdry + 1)`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Pure face-length and refinement-prefix helpers -/

private lemma faceStep_injective {M : Map} (hM : M.IsClosed) : Function.Injective M.faceStep := by
  intro a b h
  have h1 := congrArg M.t1 h
  simp only [Map.faceStep, hM.t1_t1] at h1
  have h2 := congrArg M.t0 h1
  simpa [hM.t0_t0] using h2

private lemma sum_faceLength_le_F {M : Map} (hM : M.IsClosed) {k : ℕ}
    (faces : Fin k → Fin M.F)
    (hdisj : ∀ i j : Fin k, i ≠ j → ¬ M.SameFace (faces i) (faces j)) :
    (Finset.univ.sum fun i : Fin k => M.faceLength (faces i)) ≤ M.F := by
  let S : Fin k → Finset (Fin M.F) := fun i =>
    (Finset.range (M.faceLength (faces i))).image fun t => M.faceStep^[t] (faces i)
  have hcard : ∀ i : Fin k, (S i).card = M.faceLength (faces i) := fun i => by
    dsimp only [S]
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hper : M.faceStep^[b - a] (faces i) = faces i := by
          apply (faceStep_injective hM).iterate a
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
          exact hab.symm
        have hle := (show Function.IsPeriodicPt M.faceStep (b - a) (faces i) from hper).minimalPeriod_le (by wr_omega)
        change M.faceLength (faces i) ≤ b - a at hle
        wr_omega
      · have hper : M.faceStep^[a - b] (faces i) = faces i := by
          apply (faceStep_injective hM).iterate b
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt)]
          exact hab
        have hle := (show Function.IsPeriodicPt M.faceStep (a - b) (faces i) from hper).minimalPeriod_le (by wr_omega)
        change M.faceLength (faces i) ≤ a - b at hle
        wr_omega
  have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro z hzi hzj
    rcases Finset.mem_image.mp hzi with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hzj with ⟨t₂, _, heq⟩
    have hs1 : M.SameFace (faces i) (M.faceStep^[t₁] (faces i)) := M.sameFace_faceStep_iterate _ _
    have hs2 : M.SameFace (faces j) (M.faceStep^[t₁] (faces i)) := heq ▸ M.sameFace_faceStep_iterate _ _
    exact hdisj i j hij (hs1.trans hs2.symm)
  calc (Finset.univ.sum fun i : Fin k => M.faceLength (faces i))
      = Finset.univ.sum (fun i => (S i).card) := Finset.sum_congr rfl fun i _ => (hcard i).symm
    _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hpw).symm
    _ ≤ Fintype.card (Fin M.F) := Finset.card_le_univ _
    _ = M.F := Fintype.card_fin M.F

private lemma faceLength_addEdge_untouched {M : Map} (hM : M.IsClosed) {x y u : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) (hu : ¬ M.SameFace x u) :
    (M.addEdge x y).faceLength (M.oldFlag u) = M.faceLength u := by
  have hper : ∀ t, Function.IsPeriodicPt (M.addEdge x y).faceStep t (M.oldFlag u) ↔
      Function.IsPeriodicPt M.faceStep t u := fun t => by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, map_addEdge_faceStep_untouched hM hxy hne hu]
    exact ⟨fun h => Fin.ext (congrArg (Fin.val (n := M.F + 4)) h), fun h => congrArg M.oldFlag h⟩
  have hpos1 := (Map.addEdge_isClosed hM hxy hne).faceLength_pos (M.oldFlag u)
  have hpos2 := hM.faceLength_pos u
  apply le_antisymm
  · exact ((hper (M.faceLength u)).mpr (M.faceStep_iterate_faceLength u)).minimalPeriod_le hpos2
  · exact ((hper ((M.addEdge x y).faceLength (M.oldFlag u))).mp
      ((M.addEdge x y).faceStep_iterate_faceLength (M.oldFlag u))).minimalPeriod_le hpos1

private lemma labN_eq_succ_iff (M : NodeMap) (z : Fin M.F) (v : ℕ) :
    M.labN z.1 = v + 1 ↔ M.lab z = some v := by
  simp only [NodeMap.labN, z.2, ↓reduceDIte]
  cases M.lab z with
  | none => simp [labCode]
  | some a => simp [labCode]

/-! ## 2. `l107FindOneCorner`: deterministic orbit corner search in `O(faceLength f + 1)` -/

@[expose] public section

/-- Walk the `faceStep`-orbit of `f` once and return `(l107ChildFindCorner M f v).1`. -/
wram_def l107FindOneCorner (t0, t1, lb, f, v) {
  xv := f
  cv := v + 1
  z := f
  done := 0
  k := 0
  while done == 0 {
    lz := mem[lb + z]
    if lz == cv { xv := z }
    z0 := mem[t0 + z]
    z := mem[t1 + z0]
    k := k + 1
    if z == f { done := 1 }
  }
  return xv
}

def l107FindOneCornerCost (fl : ℕ) : ℕ := 60 * fl + 50

structure L107FindCornerInput where
  M : NodeMap
  cap : ℕ
  f : Fin M.F
  v : ℕ

def l107FindOneCornerSpec (w : ℕ) : Spec L107FindCornerInput where
  pre := fun s args => ⨆ (t0 : ℕ) (t1 : ℕ) (lb : ℕ),
    ⌜args = [t0, t1, lb, s.f.1, s.v] ∧
      s.M.toMap.IsClosed ∧ s.M.F ≤ s.cap ∧
      s.v + 1 < 2 ^ w ∧ 1 < 2 ^ w ∧
      t0 + s.cap < 2 ^ w ∧ t1 + s.cap < 2 ^ w ∧ lb + s.cap < 2 ^ w⌝ *
    Assn.list t0 (tab s.cap s.M.t0N) * Assn.list t1 (tab s.cap s.M.t1N) *
    Assn.list lb (tab s.cap s.M.labN)
  post := fun s args ret => ⨆ (t0 : ℕ) (t1 : ℕ) (lb : ℕ),
    ⌜args = [t0, t1, lb, s.f.1, s.v] ∧ ret = (l107ChildFindCorner s.M s.f s.v).1⌝ *
    Assn.list t0 (tab s.cap s.M.t0N) * Assn.list t1 (tab s.cap s.M.t1N) *
    Assn.list lb (tab s.cap s.M.labN)

end

public theorem l107FindOneCorner_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107FindOneCorner) :
    Meets w p f ((l107FindOneCornerSpec w).withCost fun s _ =>
      l107FindOneCornerCost (s.M.faceLength s.f)) := by
  sep_enter s with hM hcap hv hw1 ht0 ht1 hlb
  rcases s with ⟨M, cap, f0, v⟩
  dsimp only [l107FindOneCornerCost] at *
  have hfl_pos : 0 < M.faceLength f0 := hM.faceLength_pos f0
  have hloop_step : ∀ k : ℕ,
      (if M.labN (M.faceStep^[k] f0).1 = v + 1 then (M.faceStep^[k] f0).1
        else (l107ChildFindLoop M f0 v k).1) = (l107ChildFindLoop M f0 v (k + 1)).1 := fun k => by
    conv_rhs => unfold l107ChildFindLoop
    by_cases h : M.lab (M.faceStep^[k] f0) = some v
    · rw [ite_eq_left h, ite_eq_left ((labN_eq_succ_iff M _ v).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h ((labN_eq_succ_iff M _ v).mp hc))]
  sep_step; sep_step; sep_step; sep_step; sep_step
  rw [show f0.1 = (l107ChildFindLoop M f0 v 0).1 from rfl] at hxv
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[t0, t1, lb, f0.1, v,
      (l107ChildFindLoop M f0 v st.1).1, v + 1, (M.faceStep^[st.1] f0).1,
      st.2.1, st.1, st.2.2.1, st.2.2.2],
     st.1 ≤ M.faceLength f0 ∧ (st.2.1 = 0 ↔ st.1 < M.faceLength f0),
     52 * (M.faceLength f0 - st.1) + 12,
     [Assn.list t0 (tab cap M.t0N), Assn.list t1 (tab cap M.t1N),
      Assn.list lb (tab cap M.labN)]⟩)
    (fun st => M.faceLength f0 - st.1)
    with ⟨k, d, lzOld, z0Old⟩
  · have hk_lt : k < M.faceLength f0 := by wr_omega
    have hfl_le : M.faceLength f0 ≤ M.F := surf_faceLength_le M.toMap f0
    let zk := M.faceStep^[k] f0
    have hzk_lt : zk.1 < cap := lt_of_lt_of_le zk.2 hcap
    have hz0_lt : (M.t0 zk).1 < cap := lt_of_lt_of_le (M.t0 zk).2 hcap
    have hg_lb : (tab cap M.labN)[zk.1]'(by simp; wr_omega) = M.labN zk.1 := by simp
    have hg_t0 : (tab cap M.t0N)[zk.1]'(by simp; wr_omega) = (M.t0 zk).1 := by simp [Map.t0N_val]
    have hg_t1 : (tab cap M.t1N)[(M.t0 zk).1]'(by simp; wr_omega) = (M.faceStep^[k + 1] f0).1 := by
      simp [Map.t1N_val, zk, Function.iterate_succ_apply']; rfl
    have hstep_eq : (M.faceStep^[k + 1] f0).1 = f0.1 ↔ k + 1 = M.faceLength f0 := by
      constructor
      · intro heq
        have hper : Function.IsPeriodicPt M.faceStep (k + 1) f0 := Fin.ext heq
        have hle := hper.minimalPeriod_le (by wr_omega)
        change M.faceLength f0 ≤ k + 1 at hle
        wr_omega
      · intro hk1; rw [hk1, M.faceStep_iterate_faceLength f0]
    sep_step; (try subst lz); rw [hg_lb]
    sep_step
    · -- M.labN zk = v + 1
      sep_step
      have hxu : zk.1 = (l107ChildFindLoop M f0 v (k + 1)).1 := by
        rw [← hloop_step k, ite_eq_left hcond_1]
      sep_step; (try subst z0); rw [hg_t0]
      sep_step; (try subst z); rw [hg_t1]
      rw [hxv]; change _ at *; rw [hxu]
      sep_step
      sep_step
      · have hk1 : k + 1 = M.faceLength f0 := hstep_eq.mp hcond_2
        sep_step
      · have hne1 : k + 1 ≠ M.faceLength f0 := fun h => hcond_2 (hstep_eq.mpr h)
        sep_step
    · -- M.labN zk ≠ v + 1
      sep_step
      have hxu : (l107ChildFindLoop M f0 v k).1 = (l107ChildFindLoop M f0 v (k + 1)).1 := by
        rw [← hloop_step k, ite_eq_right hcond_1]
      sep_step; (try subst z0); rw [hg_t0]
      sep_step; (try subst z); rw [hg_t1]
      rw [hxu]
      sep_step
      sep_step
      · have hk1 : k + 1 = M.faceLength f0 := hstep_eq.mp hcond_2
        sep_step
      · have hne1 : k + 1 ≠ M.faceLength f0 := fun h => hcond_2 (hstep_eq.mpr h)
        sep_step
  · have hk_eq : k = M.faceLength f0 := by wr_omega
    rw [hk_eq]
    sep_step

/-! ## 3. `l107ChildRefineBdry`: strictly linear in-place 2-terminal boundary refinement -/

/-- One step of `l107RefinePref`: refine boundary cell `k` if in bounds. -/
private noncomputable def l107RefineStep (M : NodeMap) (cells : List Cell)
    (faces : Fin cells.length → Fin M.F) (k : ℕ) (Mk : NodeMap) : NodeMap :=
  if hk : k < cells.length then
    let f0 := (faces ⟨k, hk⟩).1
    if hf : f0 < Mk.F then
      l107ChildRefineOne Mk ⟨f0, hf⟩ ((cells[k]'hk).ports.getD 0 0) ((cells[k]'hk).ports.getD 1 0)
    else Mk
  else Mk

/-- Prefix of `l107ChildRefineList` after refining the first `k` boundary cells. -/
private noncomputable def l107RefinePref (M : NodeMap) (cells : List Cell)
    (faces : Fin cells.length → Fin M.F) : ℕ → NodeMap
  | 0 => M
  | k + 1 => l107RefineStep M cells faces k (l107RefinePref M cells faces k)

private lemma l107RefinePref_F (M : NodeMap) (cells : List Cell)
    (faces : Fin cells.length → Fin M.F) {k : ℕ} (hk : k ≤ cells.length) :
    (l107RefinePref M cells faces k).F = M.F + 4 * k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have hj : j < cells.length := by wr_omega
    have hFj : (l107RefinePref M cells faces j).F = M.F + 4 * j := ih (by wr_omega)
    have hfj : (faces ⟨j, hj⟩).1 < (l107RefinePref M cells faces j).F := by
      rw [hFj]; have := (faces ⟨j, hj⟩).2; wr_omega
    change (l107RefineStep M cells faces j (l107RefinePref M cells faces j)).F = M.F + 4 * (j + 1)
    unfold l107RefineStep
    rw [dite_eq_left hj, dite_eq_left hfj]
    rw [l107ChildRefineOne, l107ChildAddEdgeMap_F, hFj]
    wr_omega

private lemma l107RefinePref_succ (M : NodeMap) (cells : List Cell)
    (faces : Fin cells.length → Fin M.F) {k : ℕ} (hk : k < cells.length) :
    let Mk := l107RefinePref M cells faces k
    let fk : Fin Mk.F := ⟨(faces ⟨k, hk⟩).1, by rw [l107RefinePref_F M cells faces (by wr_omega)]; have := (faces ⟨k, hk⟩).2; wr_omega⟩
    l107RefinePref M cells faces (k + 1) =
      Mk.addEdge (l107ChildFindCorner Mk fk ((cells[k]'hk).ports.getD 0 0))
                 (l107ChildFindCorner Mk fk ((cells[k]'hk).ports.getD 1 0)) := by
  dsimp only
  have hfk : (faces ⟨k, hk⟩).1 < (l107RefinePref M cells faces k).F := by
    rw [l107RefinePref_F M cells faces (by wr_omega)]; have := (faces ⟨k, hk⟩).2; wr_omega
  change l107RefineStep M cells faces k (l107RefinePref M cells faces k) = _
  unfold l107RefineStep
  rw [dite_eq_left hk, dite_eq_left hfk]
  exact l107ChildAddEdgeMap_eq _ _ _

private lemma l107RefinePref_full (M : NodeMap) (cells : List Cell)
    (faces : Fin cells.length → Fin M.F) :
    l107RefinePref M cells faces cells.length = l107ChildRefineList M cells faces := by
  suffices ∀ (k : ℕ) (M : NodeMap) (cells : List Cell) (faces : Fin cells.length → Fin M.F),
      k = cells.length → l107RefinePref M cells faces k = l107ChildRefineList M cells faces from
    this cells.length M cells faces rfl
  intro k
  induction k with
  | zero =>
    intro M cells faces hk
    cases cells with
    | nil => rfl
    | cons _ _ => simp at hk
  | succ k ih =>
    intro M cells faces hk
    cases cells with
    | nil => simp at hk
    | cons hd tl =>
      have hktl : k = tl.length := by simpa using hk
      let M₁ := l107ChildRefineOne M (faces ⟨0, by simp⟩) (hd.ports.getD 0 0) (hd.ports.getD 1 0)
      let faces₁ : Fin tl.length → Fin M₁.F := fun i =>
        M.toMap.oldFlag (faces ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      have hshift : ∀ j ≤ tl.length,
          l107RefinePref M (hd :: tl) faces (j + 1) = l107RefinePref M₁ tl faces₁ j := by
        intro j
        induction j with
        | zero =>
          intro _
          rw [l107RefinePref_succ M (hd :: tl) faces (by simp : 0 < (hd :: tl).length)]
          exact (l107ChildAddEdgeMap_eq M _ _).symm
        | succ j ihj =>
          intro hj
          have hj_lt : j < tl.length := by wr_omega
          have heq := ihj (by wr_omega)
          have h1 : j + 1 < (hd :: tl).length := by simp; wr_omega
          rw [l107RefinePref_succ M (hd :: tl) faces h1, l107RefinePref_succ M₁ tl faces₁ hj_lt]
          have htr : ∀ (A B : NodeMap) (hAB : A = B) (fa : Fin A.F) (fb : Fin B.F)
              (hfa : fa.1 = fb.1) (u v : ℕ),
              A.addEdge (l107ChildFindCorner A fa u) (l107ChildFindCorner A fa v) =
              B.addEdge (l107ChildFindCorner B fb u) (l107ChildFindCorner B fb v) := by
            intro A B hAB fa fb hfa u v; subst hAB; obtain rfl : fa = fb := Fin.ext hfa; rfl
          exact htr _ _ heq _ _ rfl _ _
      rw [hshift k (le_of_eq hktl)]
      exact ih M₁ tl faces₁ hktl

/-- Invariant maintained across steps `k ≤ cells.length` of `l107RefinePref`: validity, untouched
faces for `j ≥ k` (same `faceLength` and `AppearsAround`), and pairwise disjointness of remaining
faces. -/
private lemma l107RefinePref_inv {M : NodeMap} (hM : M.IsValid) {cells : List Cell}
    {faces : Fin cells.length → Fin M.F}
    (hlen2 : ∀ i : Fin cells.length, cells[i].ports.length = 2)
    (hnd : ∀ i : Fin cells.length, cells[i].ports.Nodup)
    (happ : ∀ i : Fin cells.length, M.AppearsAround (faces i) cells[i].ports)
    (hdisj : ∀ i j : Fin cells.length, i ≠ j → ¬ M.SameFace (faces i) (faces j)) :
    ∀ (k : ℕ) (hk : k ≤ cells.length),
      let Mk := l107RefinePref M cells faces k
      Mk.IsValid ∧
      (∀ (j : Fin cells.length), k ≤ j.1 →
        let fj : Fin Mk.F := ⟨(faces j).1, by rw [l107RefinePref_F M cells faces hk]; have := (faces j).2; wr_omega⟩
        Mk.faceLength fj = M.faceLength (faces j) ∧
        Mk.AppearsAround fj cells[j].ports ∧
        (∀ (j' : Fin cells.length), k ≤ j'.1 → j ≠ j' →
          let fj' : Fin Mk.F := ⟨(faces j').1, by rw [l107RefinePref_F M cells faces hk]; have := (faces j').2; wr_omega⟩
          ¬ Mk.SameFace fj fj')) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨hM, fun j _ => ⟨rfl, happ j, fun j' _ hne => hdisj j j' hne⟩⟩
  | succ k ih =>
    intro hk
    have hk_lt : k < cells.length := by wr_omega
    obtain ⟨hMk_v, hMk_rem⟩ := ih (by wr_omega)
    let Mk := l107RefinePref M cells faces k
    have hMkF : Mk.F = M.F + 4 * k := l107RefinePref_F M cells faces (by wr_omega)
    let fk : Fin Mk.F := ⟨(faces ⟨k, hk_lt⟩).1, by rw [hMkF]; have := (faces ⟨k, hk_lt⟩).2; wr_omega⟩
    obtain ⟨_, happ_k, hdisj_k⟩ := hMk_rem ⟨k, hk_lt⟩ le_rfl
    have h2k : (cells[k]'hk_lt).ports.length = 2 := hlen2 ⟨k, hk_lt⟩
    have hndk : (cells[k]'hk_lt).ports.Nodup := hnd ⟨k, hk_lt⟩
    let u := (cells[k]'hk_lt).ports.getD 0 0
    let v := (cells[k]'hk_lt).ports.getD 1 0
    have hu_mem : u ∈ (cells[k]'hk_lt).ports := by
      dsimp only [u]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
    have hv_mem : v ∈ (cells[k]'hk_lt).ports := by
      dsimp only [v]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
    have huv_ne : u ≠ v := by
      dsimp only [u, v]
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
      intro heq
      have := (List.Nodup.getElem_inj_iff hndk).mp heq
      wr_omega
    obtain ⟨hx_orb, hx_lab⟩ := l107ChildFindCorner_spec hMk_v happ_k hu_mem
    obtain ⟨hy_orb, hy_lab⟩ := l107ChildFindCorner_spec hMk_v happ_k hv_mem
    let x := l107ChildFindCorner Mk fk u
    let y := l107ChildFindCorner Mk fk v
    have hxy_orb : Mk.SameFaceOrbit x y :=
      Mk.toMap.sameFaceOrbit_trans (hMk_v.1.sameFaceOrbit_symm hx_orb) hy_orb
    have hxy_ne : x ≠ y := fun h => huv_ne (Option.some.inj (hx_lab.symm.trans ((congrArg Mk.lab h).trans hy_lab)))
    have hstep_eq : l107RefinePref M cells faces (k + 1) = Mk.addEdge x y :=
      l107RefinePref_succ M cells faces hk_lt
    have hMk1_v : (Mk.addEdge x y).IsValid := by
      have hBM : ({ toNodeMap := Mk, real := fun _ => false } : BaseMap).IsValid :=
        ⟨hMk_v, fun _ => ⟨rfl, rfl⟩, fun _ h => by simp at h, fun _ _ h => by simp at h⟩
      have hv := (BaseMap.addEdge_isValid hBM hxy_orb hxy_ne).1
      rwa [show (BaseMap.addEdge ⟨Mk, fun _ => false⟩ x y).toNodeMap = Mk.addEdge x y from
        l107ChildAddEdgeMap_eq Mk x y] at hv
    have hgoal : (Mk.addEdge x y).IsValid ∧
      (∀ (j : Fin cells.length), k + 1 ≤ j.1 →
        let fj : Fin (Mk.addEdge x y).F :=
          ⟨(faces j).1, by rw [← hstep_eq, l107RefinePref_F M cells faces hk]; have := (faces j).2; wr_omega⟩
        (Mk.addEdge x y).faceLength fj = M.faceLength (faces j) ∧
        (Mk.addEdge x y).AppearsAround fj cells[j].ports ∧
        (∀ (j' : Fin cells.length), k + 1 ≤ j'.1 → j ≠ j' →
          let fj' : Fin (Mk.addEdge x y).F :=
            ⟨(faces j').1, by rw [← hstep_eq, l107RefinePref_F M cells faces hk]; have := (faces j').2; wr_omega⟩
          ¬ (Mk.addEdge x y).SameFace fj fj')) := by
      refine ⟨hMk1_v, fun j hj => ?_⟩
      have hj_ne : (⟨k, hk_lt⟩ : Fin cells.length) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; wr_omega
      obtain ⟨hfl_j, happ_j, hdisj_j⟩ := hMk_rem j (by wr_omega)
      let fj : Fin Mk.F := ⟨(faces j).1, by rw [hMkF]; have := (faces j).2; wr_omega⟩
      have hnot_sf : ¬ Mk.SameFace x fj := fun h =>
        hdisj_k j (by wr_omega) hj_ne ((Map.IsClosed.sameFace_of_sameFaceOrbit hx_orb).trans h)
      refine ⟨(faceLength_addEdge_untouched hMk_v.1 hxy_orb hxy_ne hnot_sf).trans hfl_j, ?_, ?_⟩
      · have happ' := BaseMap.addEdge_appearsAround_untouched (M := ⟨Mk, fun _ => false⟩)
          hMk_v.1 hxy_orb hnot_sf happ_j
        have hconv : ∀ (M0 : NodeMap) (x0 y0 : Fin M0.F) (f0 : Fin (M0.F + 4)) (ps0 : List ℕ),
            (BaseMap.addEdge ⟨M0, fun _ => false⟩ x0 y0).toNodeMap.AppearsAround f0 ps0 →
            (M0.addEdge x0 y0).AppearsAround f0 ps0 := by
          intro M0 x0 y0 f0 ps0 h; cases M0; exact h
        exact hconv Mk x y (Mk.toMap.oldFlag fj) cells[j].ports happ'
      · intro j' hj' hjj'
        let fj' : Fin Mk.F := ⟨(faces j').1, by rw [hMkF]; have := (faces j').2; wr_omega⟩
        have hsf_iff := Map.addEdge_sameFace_untouched_iff hMk_v.1 hxy_orb hxy_ne hnot_sf fj'
        exact fun h => hdisj_j j' (by wr_omega) hjj' (hsf_iff.mp h)
    have htransfer : ∀ (M' : NodeMap) (heq : M' = Mk.addEdge x y)
        (hF' : ∀ j : Fin cells.length, (faces j).1 < M'.F),
        M'.IsValid ∧
        (∀ (j : Fin cells.length), k + 1 ≤ j.1 →
          let fj : Fin M'.F := ⟨(faces j).1, hF' j⟩
          M'.faceLength fj = M.faceLength (faces j) ∧
          M'.AppearsAround fj cells[j].ports ∧
          (∀ (j' : Fin cells.length), k + 1 ≤ j'.1 → j ≠ j' →
            let fj' : Fin M'.F := ⟨(faces j').1, hF' j'⟩
            ¬ M'.SameFace fj fj')) := by
      intro M' heq hF'
      subst heq
      exact hgoal
    exact htransfer (l107RefinePref M cells faces (k + 1)) hstep_eq
      (fun j => by rw [l107RefinePref_F M cells faces hk]; have := (faces j).2; wr_omega)

@[expose] public section

/-- Refine all `nBdry` 2-terminal boundary cells in place on `(t0, t1, t2, lb)`, matching
`l107ChildRefineList` in `O(M.F + nBdry + 1)` time. -/
wram_def l107ChildRefineBdry (findP addP : ℕ)
    (t0, t1, t2, lb, F0, faces, pU, pV, nBdry) {
  fc := F0
  for k in 0 .. nBdry {
    f := mem[faces + k]
    u := mem[pU + k]
    v := mem[pV + k]
    xu := findP(t0, t1, lb, f, u)
    xv := findP(t0, t1, lb, f, v)
    tmp := addP(t0, t1, t2, lb, xu, xv, fc)
    fc := fc + 4
  }
  return fc
}

def l107ChildRefineBdryCost (F nBdry : ℕ) : ℕ :=
  120 * F + 420 * nBdry + 60

structure L107RefineBdryInput where
  M : NodeMap
  cap : ℕ
  cells : List Cell
  faces : Fin cells.length → Fin M.F

def l107ChildRefineBdrySpec (w : ℕ) : Spec L107RefineBdryInput where
  pre := fun s args => ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ)
      (pFaces : ℕ) (pU : ℕ) (pV : ℕ),
    ⌜args = [t0, t1, t2, lb, s.M.F, pFaces, pU, pV, s.cells.length] ∧
      s.M.IsValid ∧
      (∀ i : Fin s.cells.length, s.cells[i].ports.length = 2) ∧
      (∀ i : Fin s.cells.length, s.cells[i].ports.Nodup) ∧
      (∀ i : Fin s.cells.length, s.M.AppearsAround (s.faces i) s.cells[i].ports) ∧
      (∀ i j : Fin s.cells.length, i ≠ j → ¬ s.M.SameFace (s.faces i) (s.faces j)) ∧
      s.M.F + 4 * s.cells.length ≤ s.cap ∧ s.cap < 2 ^ w ∧ 1 < 2 ^ w ∧
      (∀ i : Fin s.cells.length, s.cells[i].ports.getD 0 0 + 1 < 2 ^ w ∧
        s.cells[i].ports.getD 1 0 + 1 < 2 ^ w) ∧
      t0 + s.cap < 2 ^ w ∧ t1 + s.cap < 2 ^ w ∧ t2 + s.cap < 2 ^ w ∧ lb + s.cap < 2 ^ w ∧
      pFaces + s.cells.length < 2 ^ w ∧ pU + s.cells.length < 2 ^ w ∧
      pV + s.cells.length < 2 ^ w⌝ *
    Assn.list t0 (tab s.cap s.M.t0N) * Assn.list t1 (tab s.cap s.M.t1N) *
    Assn.list t2 (tab s.cap s.M.t2N) * Assn.list lb (tab s.cap s.M.labN) *
    Assn.list pFaces (List.ofFn fun i => (s.faces i).1) *
    Assn.list pU (s.cells.map fun c => c.ports.getD 0 0) *
    Assn.list pV (s.cells.map fun c => c.ports.getD 1 0)
  post := fun s args ret =>
    let M' := l107ChildRefineList s.M s.cells s.faces
    ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ)
      (pFaces : ℕ) (pU : ℕ) (pV : ℕ),
    ⌜args = [t0, t1, t2, lb, s.M.F, pFaces, pU, pV, s.cells.length] ∧ ret = M'.F⌝ *
    Assn.list t0 (tab s.cap M'.t0N) * Assn.list t1 (tab s.cap M'.t1N) *
    Assn.list t2 (tab s.cap M'.t2N) * Assn.list lb (tab s.cap M'.labN) *
    Assn.list pFaces (List.ofFn fun i => (s.faces i).1) *
    Assn.list pU (s.cells.map fun c => c.ports.getD 0 0) *
    Assn.list pV (s.cells.map fun c => c.ports.getD 1 0)

end

public theorem l107ChildRefineBdry_meets {w : ℕ} {p : Program} {f findP addP : ℕ}
    (hp : p.procs[f]? = some (l107ChildRefineBdry findP addP))
    (hFind : Meets w p findP ((l107FindOneCornerSpec w).withCost fun s _ =>
      l107FindOneCornerCost (s.M.faceLength s.f)))
    (hAdd : Meets w p addP ((pcAddEdgeSpec w).withCost fun _ _ => 200)) :
    Meets w p f ((l107ChildRefineBdrySpec w).withCost fun s _ =>
      l107ChildRefineBdryCost s.M.F s.cells.length) := by
  sep_enter s with hM hlen2 hnd happ hdisj hcap hcapW hw1 hpW ht0 ht1 ht2 hlb hpF hpU hpV
  rcases s with ⟨M, cap, cells, faces⟩
  dsimp only [l107ChildRefineBdryCost] at *
  have hinv := l107RefinePref_inv hM hlen2 hnd happ hdisj
  have hsum_le : (Finset.univ.sum fun i : Fin cells.length => M.faceLength (faces i)) ≤ M.F :=
    sum_faceLength_le_F hM.1 faces hdisj
  let remSum : ℕ → ℕ := fun k =>
    (Finset.univ.filter fun i : Fin cells.length => k ≤ i.1).sum fun i => M.faceLength (faces i)
  have hrem0 : remSum 0 ≤ M.F := by simpa [remSum] using hsum_le
  have hrem_step : ∀ (k : ℕ) (hk : k < cells.length),
      remSum k = M.faceLength (faces ⟨k, hk⟩) + remSum (k + 1) := fun k hk => by
    dsimp only [remSum]
    have hsplit : (Finset.univ.filter fun i : Fin cells.length => k ≤ i.1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin cells.length => k + 1 ≤ i.1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      wr_omega
    have hnotmem : (⟨k, hk⟩ : Fin cells.length) ∉
        Finset.univ.filter (fun i : Fin cells.length => k + 1 ≤ i.1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
  sep_step -- fc := F0
  sep_for (fun k (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[t0, t1, t2, lb, M.F, pFaces, pU, pV, cells.length,
      M.F + 4 * k, k, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     k ≤ cells.length,
     120 * remSum k + 400 * (cells.length - k) + 12,
     [Assn.list t0 (tab cap (l107RefinePref M cells faces k).t0N),
      Assn.list t1 (tab cap (l107RefinePref M cells faces k).t1N),
      Assn.list t2 (tab cap (l107RefinePref M cells faces k).t2N),
      Assn.list lb (tab cap (l107RefinePref M cells faces k).labN),
      Assn.list pFaces (List.ofFn fun i => (faces i).1),
      Assn.list pU (cells.map fun c => c.ports.getD 0 0),
      Assn.list pV (cells.map fun c => c.ports.getD 1 0)]⟩) with st
  · have hk : k < cells.length := by wr_omega
    obtain ⟨hMk_v, hMk_rem⟩ := hinv k (by wr_omega)
    let Mk := l107RefinePref M cells faces k
    have hMkF : Mk.F = M.F + 4 * k := l107RefinePref_F M cells faces (by wr_omega)
    let fk : Fin Mk.F := ⟨(faces ⟨k, hk⟩).1, by rw [hMkF]; have := (faces ⟨k, hk⟩).2; wr_omega⟩
    have hfl_eq : Mk.faceLength fk = M.faceLength (faces ⟨k, hk⟩) := (hMk_rem ⟨k, hk⟩ le_rfl).1
    let uk := (cells[k]'hk).ports.getD 0 0
    let vk := (cells[k]'hk).ports.getD 1 0
    have hFl : (List.ofFn fun i : Fin cells.length => (faces i).1).length = cells.length := List.length_ofFn
    have hUl : (cells.map fun c => c.ports.getD 0 0).length = cells.length := List.length_map _
    have hVl : (cells.map fun c => c.ports.getD 1 0).length = cells.length := List.length_map _
    have hfg : (List.ofFn fun i : Fin cells.length => (faces i).1)[k]'(by simp [hk]) = fk.1 := by
      simp [fk]
    have hug : (cells.map fun c => c.ports.getD 0 0)[k]'(by simp [hk]) = uk := by simp [uk]
    have hvg : (cells.map fun c => c.ports.getD 1 0)[k]'(by simp [hk]) = vk := by simp [vk]
    have hrem_eq := hrem_step k hk
    sep_step; (try subst f_1); rw [hfg]
    sep_step; (try subst u); rw [hug]
    sep_step; (try subst v); rw [hvg]
    have hpWk := hpW ⟨k, hk⟩
    have huW : uk + 1 < 2 ^ w := hpWk.1
    have hvW : vk + 1 < 2 ^ w := hpWk.2
    have hMk_cl : Mk.toMap.IsClosed := hMk_v.1
    sep_step from (⟨Mk, cap, fk, uk⟩ : L107FindCornerInput)
    sep_step from (⟨Mk, cap, fk, vk⟩ : L107FindCornerInput)
    let xu0 := l107ChildFindCorner Mk fk uk
    let xv0 := l107ChildFindCorner Mk fk vk
    rw [← hMkF]
    sep_step from (⟨Mk, cap, xu0, xv0⟩ : (M : NodeMap) × ℕ × Fin M.F × Fin M.F)
    have hnext : Mk.addEdge xu0 xv0 = l107RefinePref M cells faces (k + 1) :=
      (l107RefinePref_succ M cells faces hk).symm
    have ht0' : (Mk.addEdge xu0 xv0).t0N = (l107RefinePref M cells faces (k + 1)).t0N := by rw [hnext]
    have ht1' : (Mk.addEdge xu0 xv0).t1N = (l107RefinePref M cells faces (k + 1)).t1N := by rw [hnext]
    have ht2' : (Mk.addEdge xu0 xv0).t2N = (l107RefinePref M cells faces (k + 1)).t2N := by rw [hnext]
    have hlb' : (Mk.addEdge xu0 xv0).labN = (l107RefinePref M cells faces (k + 1)).labN := by rw [hnext]
    have hfk_val : fk.1 = (faces ⟨k, hk⟩).1 := rfl
    rw [ht0', ht1', ht2', hlb', hfl_eq, hfk_val, hMkF]
    dsimp only [l107FindOneCornerCost]
    sep_step
  · have hfull := l107RefinePref_full M cells faces
    have hF_full := l107ChildRefineList_F M cells faces
    rw [hfull, ← hF_full]
    sep_step

end MinorDecomp

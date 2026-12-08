module

public import MinorDecomp.Nest.BandAlgoRectCutMath
public import MinorDecomp.Surface.PasteMaps
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Linear-Time Word-RAM Non-Vortex Cell Refinement (P2 Procs)

This file implements and verifies the linear-time Word-RAM procedures for non-vortex cell
refinement in Piece 2 of Lemma 10.7:

1. `rectScanStep` / `rectScanStep_meets`: constant-time terminal-match check for one face-orbit
   flag.
2. `rectScanCell` / `rectScanCell_meets`: scans a single non-vortex cell's face orbit once in
   `O(M.faceLength f)` time, returning the exact corner flags of `scanFaceCornersDet`.
3. `rectRefineCell` / `rectRefineCell_meets`: refines one non-vortex cell in place using `0`, `1`,
   or `3` calls to `pcAddEdge`, computing `refineCellDet M c` in `O(M.faceLength f + 1)` time.
4. `rectRefineOrdCells` / `rectRefineOrdCells_meets`: refines all non-vortex cells `i ≠ center`
   in place, computing `refineOrdCellsDet M cells center` in total `O(M.F + |cells|)` time.
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Pure Helpers for Face-Orbit Corner Scanning and Cell Encoding -/

@[expose] public section

/-- Classify whether label code `c` is a first-seen match for `p0` (`1`), `p1` (`2`),
`p2` (`3`, when `np = 3`), or no match (`0`). -/
def scanStepClass (c np p0 p1 p2 s0 s1 s2 : ℕ) : ℕ :=
  if c = p0 ∧ s0 = 0 then 1
  else if c = p1 ∧ s1 = 0 then 2
  else if np = 3 ∧ c = p2 ∧ s2 = 0 then 3
  else 0

/-- State `(cs, s0, s1, s2)` after scanning `steps` flags along `M.faceStep` from `f`. -/
def scanCellRec (M : NodeMap) (np p0 p1 p2 : ℕ) (f : Fin M.F) :
    ℕ → List ℕ × ℕ × ℕ × ℕ
  | 0 => ([], 0, 0, 0)
  | k + 1 =>
    let st := scanCellRec M np p0 p1 p2 f k
    let cur := M.faceStep^[k] f
    let hit := scanStepClass (M.labN cur.1) np p0 p1 p2 st.2.1 st.2.2.1 st.2.2.2
    if hit = 1 then (st.1 ++ [cur.1], 1, st.2.2.1, st.2.2.2)
    else if hit = 2 then (st.1 ++ [cur.1], st.2.1, 1, st.2.2.2)
    else if hit = 3 then (st.1 ++ [cur.1], st.2.1, st.2.2.1, 1)
    else st

/-- Encoded terminal `k` of a cell (`p + 1`, or `0` if `k ≥ c.ports.length`). -/
def cellPortCode (c : Cell) (k : ℕ) : ℕ :=
  if h : k < c.ports.length then c.ports[k] + 1 else 0

/-- Pure prefix of `refineOrdCellsDet` after processing indices `0 .. k - 1`. -/
def refineOrdPrefix (M : NodeMap) (cells : List Cell) (center : ℕ) (k : ℕ) : NodeMap :=
  let ordPref := ((List.finRange cells.length).take k).filter (fun i => decide (i.1 ≠ center))
  refineCellsListDet M (ordPref.map fun i => cells[i])

end

/-! ## 2. Equivalence of `scanCellRec` with `scanFaceCornersDet` -/

private theorem scanCellRec_len_le (M : NodeMap) (np p0 p1 p2 : ℕ) (f : Fin M.F) (k : ℕ) :
    (scanCellRec M np p0 p1 p2 f k).1.length =
      (scanCellRec M np p0 p1 p2 f k).2.1 + (scanCellRec M np p0 p1 p2 f k).2.2.1 +
      (scanCellRec M np p0 p1 p2 f k).2.2.2 ∧
    (scanCellRec M np p0 p1 p2 f k).2.1 ≤ 1 ∧
    (scanCellRec M np p0 p1 p2 f k).2.2.1 ≤ 1 ∧
    (scanCellRec M np p0 p1 p2 f k).2.2.2 ≤ 1 ∧
    (np ≠ 3 → (scanCellRec M np p0 p1 p2 f k).2.2.2 = 0) := by
  induction k with
  | zero => simp [scanCellRec]
  | succ k ih =>
    rcases ih with ⟨hlen, h0, h1, h2, hnp⟩
    unfold scanCellRec
    dsimp only
    wr_set st := scanCellRec M np p0 p1 p2 f k
    by_cases hcls1 : scanStepClass (M.labN (M.faceStep^[k] f).1) np p0 p1 p2 st.2.1 st.2.2.1 st.2.2.2 = 1
    · rw [ite_eq_left hcls1]
      have hs0 : st.2.1 = 0 := by unfold scanStepClass at hcls1; split_ifs at hcls1 with ha <;> first | exact ha.2 | wr_omega
      simp only [List.length_append, List.length_singleton]; exact ⟨by wr_omega, le_rfl, h1, h2, hnp⟩
    · rw [ite_eq_right hcls1]
      by_cases hcls2 : scanStepClass (M.labN (M.faceStep^[k] f).1) np p0 p1 p2 st.2.1 st.2.2.1 st.2.2.2 = 2
      · rw [ite_eq_left hcls2]
        have hs1 : st.2.2.1 = 0 := by unfold scanStepClass at hcls2; split_ifs at hcls2 with _ hb <;> first | exact hb.2 | wr_omega
        simp only [List.length_append, List.length_singleton]; exact ⟨by wr_omega, h0, le_rfl, h2, hnp⟩
      · rw [ite_eq_right hcls2]
        by_cases hcls3 : scanStepClass (M.labN (M.faceStep^[k] f).1) np p0 p1 p2 st.2.1 st.2.2.1 st.2.2.2 = 3
        · rw [ite_eq_left hcls3]
          have hc3 : np = 3 ∧ st.2.2.2 = 0 := by
            unfold scanStepClass at hcls3; split_ifs at hcls3 with _ _ hc <;> first | exact ⟨hc.1, hc.2.2⟩ | wr_omega
          simp only [List.length_append, List.length_singleton]
          exact ⟨by wr_omega, h0, h1, le_rfl, fun h => (h hc3.1).elim⟩
        · rw [ite_eq_right hcls3]
          exact ⟨hlen, h0, h1, h2, hnp⟩

private theorem scanFaceOrbitAux_step (M : NodeMap) (ports : List ℕ)
    (n : ℕ) (f : Fin M.F) (k : ℕ) (seen : List ℕ) (acc : List (ℕ × Fin M.F × ℕ)) :
    scanFaceOrbitAux M ports (n + 1) (M.faceStep^[k] f) k seen acc =
      match M.lab (M.faceStep^[k] f) with
      | some p =>
        if p ∈ ports ∧ p ∉ seen then
          scanFaceOrbitAux M ports n (M.faceStep^[k + 1] f) (k + 1) (p :: seen)
            ((k, M.faceStep^[k] f, p) :: acc)
        else
          scanFaceOrbitAux M ports n (M.faceStep^[k + 1] f) (k + 1) seen acc
      | none =>
        scanFaceOrbitAux M ports n (M.faceStep^[k + 1] f) (k + 1) seen acc := by
  simp only [scanFaceOrbitAux, Function.iterate_succ_apply']
  rfl

private theorem scanFaceOrbitAux_eq_fold (M : NodeMap) (ports : List ℕ) (f : Fin M.F) :
    ∀ (n k : ℕ) (seen : List ℕ) (acc : List (ℕ × Fin M.F × ℕ)),
      ((scanFaceOrbitAux M ports n (M.faceStep^[k] f) k seen acc).map fun t => t.2.1.1) =
        acc.reverse.map (fun t => t.2.1.1) ++
          ((scanFaceOrbitAux M ports n (M.faceStep^[k] f) k seen []).map fun t => t.2.1.1) := by
  intro n
  induction n with
  | zero => intro k seen acc; simp [scanFaceOrbitAux]
  | succ n ih =>
    intro k seen acc
    rw [scanFaceOrbitAux_step, scanFaceOrbitAux_step]
    cases hlab : M.lab (M.faceStep^[k] f) with
    | none => exact ih (k + 1) seen acc
    | some p =>
      dsimp only
      split_ifs
      · rw [ih (k + 1) (p :: seen) ((k, M.faceStep^[k] f, p) :: acc),
            ih (k + 1) (p :: seen) [(k, M.faceStep^[k] f, p)]]
        simp [List.append_assoc]
      · exact ih (k + 1) seen acc

private theorem scanFaceOrbitAux_seen_congr (M : NodeMap) (ports : List ℕ) (f : Fin M.F) :
    ∀ (m q : ℕ) (s₁ s₂ : List ℕ) (acc : List (ℕ × Fin M.F × ℕ)),
      (∀ x ∈ ports, x ∈ s₁ ↔ x ∈ s₂) →
      scanFaceOrbitAux M ports m (M.faceStep^[q] f) q s₁ acc =
      scanFaceOrbitAux M ports m (M.faceStep^[q] f) q s₂ acc := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _; rfl
  | succ m ih =>
    intro q s₁ s₂ acc hiff
    rw [scanFaceOrbitAux_step, scanFaceOrbitAux_step]
    cases M.lab (M.faceStep^[q] f) with
    | none => exact ih (q + 1) s₁ s₂ acc hiff
    | some x =>
      dsimp only
      have hcond : (x ∈ ports ∧ x ∉ s₁) ↔ (x ∈ ports ∧ x ∉ s₂) :=
        ⟨fun ⟨hx, hn⟩ => ⟨hx, fun h => hn ((hiff x hx).mpr h)⟩,
         fun ⟨hx, hn⟩ => ⟨hx, fun h => hn ((hiff x hx).mp h)⟩⟩
      by_cases hc : x ∈ ports ∧ x ∉ s₁
      · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
        exact ih (q + 1) (x :: s₁) (x :: s₂) _ (fun z hz => by
          simp only [List.mem_cons]; exact or_congr_right (hiff z hz))
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mpr h))]
        exact ih (q + 1) s₁ s₂ acc hiff

private theorem scanCellRec_eq_scanFaceCornersDet {M : NodeMap} (hM : M.IsClosed)
    {f : Fin M.F} {ports : List ℕ} (hnd : ports.Nodup)
    (h23 : ports.length = 2 ∨ ports.length = 3) :
    (scanCellRec M ports.length
      (if h : 0 < ports.length then ports[0] + 1 else 0)
      (if h : 1 < ports.length then ports[1] + 1 else 0)
      (if h : 2 < ports.length then ports[2] + 1 else 0)
      f (M.faceLength f)).1 =
    (scanFaceCornersDet M f ports).map (fun t => t.2.1.1) := by
  let np := ports.length
  let p0 := if h : 0 < ports.length then ports[0] + 1 else 0
  let p1 := if h : 1 < ports.length then ports[1] + 1 else 0
  let p2 := if h : 2 < ports.length then ports[2] + 1 else 0
  have h0_lt : 0 < ports.length := by wr_omega
  have h1_lt : 1 < ports.length := by wr_omega
  have hp0 : p0 = ports[0] + 1 := dite_eq_left h0_lt
  have hp1 : p1 = ports[1] + 1 := dite_eq_left h1_lt
  have hne01 : ports[0] ≠ ports[1] := fun h => by
    have := (List.Nodup.getElem_inj_iff hnd).mp h; wr_omega
  have hgen : ∀ (rem k : ℕ),
      let st := scanCellRec M np p0 p1 p2 f k
      let seen : List ℕ :=
        (if st.2.1 = 1 then [ports[0]] else []) ++
        (if st.2.2.1 = 1 then [ports[1]] else []) ++
        (if h2 : 2 < ports.length then if st.2.2.2 = 1 then [ports[2]] else [] else [])
      (scanCellRec M np p0 p1 p2 f (k + rem)).1 =
        st.1 ++ (scanFaceOrbitAux M ports rem (M.faceStep^[k] f) k seen []).map (fun t => t.2.1.1) := by
    intro rem
    induction rem with
    | zero => intro k; simp [scanFaceOrbitAux]
    | succ rem ih =>
      intro k
      dsimp only
      have hkr : k + (rem + 1) = (k + 1) + rem := by wr_omega
      rw [hkr, ih (k + 1), scanFaceOrbitAux_step]
      have hst_inv := scanCellRec_len_le M np p0 p1 p2 f k
      wr_set st := scanCellRec M np p0 p1 p2 f k
      let seen : List ℕ :=
        (if st.2.1 = 1 then [ports[0]] else []) ++
        (if st.2.2.1 = 1 then [ports[1]] else []) ++
        (if h2 : 2 < ports.length then if st.2.2.2 = 1 then [ports[2]] else [] else [])
      have hlabN : M.labN (M.faceStep^[k] f).1 = labCode (M.lab (M.faceStep^[k] f)) := by
        simp [NodeMap.labN]
      cases hlab : M.lab (M.faceStep^[k] f) with
      | none =>
        have hc0 : M.labN (M.faceStep^[k] f).1 = 0 := by rw [hlabN, hlab]; rfl
        have hcls : scanStepClass 0 np p0 p1 p2 st.2.1 st.2.2.1 st.2.2.2 = 0 := by
          unfold scanStepClass
          have h1 : ¬ (0 = p0 ∧ st.2.1 = 0) := by wr_omega
          have h2 : ¬ (0 = p1 ∧ st.2.2.1 = 0) := by wr_omega
          have h3 : ¬ (np = 3 ∧ 0 = p2 ∧ st.2.2.2 = 0) := by
            rintro ⟨h3', hc, _⟩
            have hp2 : p2 = ports[2]'(by wr_omega) + 1 := dite_eq_left (by wr_omega)
            wr_omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        have hstep_eq : scanCellRec M np p0 p1 p2 f (k + 1) = st := by
          unfold scanCellRec; dsimp only
          rw [show scanCellRec M np p0 p1 p2 f k = st from rfl, hc0, hcls]; simp
        rw [hstep_eq]
      | some v =>
        have hcv : M.labN (M.faceStep^[k] f).1 = v + 1 := by rw [hlabN, hlab]; rfl
        have hmem_ports : v ∈ ports ↔ v = ports[0] ∨ v = ports[1] ∨ ∃ h2 : 2 < ports.length, v = ports[2] := by
          rcases h23 with h2 | h3
          · cases ports with
            | nil => simp at h2
            | cons a tl => cases tl with
              | nil => simp at h2
              | cons b tl2 => cases tl2 with
                | nil => simp
                | cons _ _ => simp at h2
          · cases ports with
            | nil => simp at h3
            | cons a tl => cases tl with
              | nil => simp at h3
              | cons b tl2 => cases tl2 with
                | nil => simp at h3
                | cons c tl3 => cases tl3 with
                  | nil => simp
                  | cons _ _ => simp at h3
        by_cases hv0 : v = ports[0] ∧ st.2.1 = 0
        · have hcls : scanStepClass (v + 1) np p0 p1 p2 st.2.1 st.2.2.1 st.2.2.2 = 1 := by
            unfold scanStepClass; exact ite_eq_left ⟨by wr_omega, hv0.2⟩
          have hst1 : scanCellRec M np p0 p1 p2 f (k + 1) = (st.1 ++ [(M.faceStep^[k] f).1], 1, st.2.2.1, st.2.2.2) := by
            unfold scanCellRec; dsimp only
            rw [show scanCellRec M np p0 p1 p2 f k = st from rfl, hcv, hcls]; simp
          have hnot_seen : v ∉ seen := by
            intro hmem
            simp only [seen, List.mem_append] at hmem
            rcases hmem with ((h0 | h1) | h2)
            · simp [hv0.2] at h0
            · by_cases hs1 : st.2.2.1 = 1
              · simp [hs1] at h1; exact hne01 (hv0.1.symm.trans h1)
              · simp [hs1] at h1
            · by_cases h2lt : 2 < ports.length
              · by_cases hs2 : st.2.2.2 = 1
                · simp [h2lt, hs2] at h2
                  have := (List.Nodup.getElem_inj_iff hnd).mp (hv0.1.symm.trans h2); wr_omega
                · simp [h2lt, hs2] at h2
              · simp [h2lt] at h2
          have hcond_v : v ∈ ports ∧ v ∉ seen := ⟨hv0.1 ▸ List.getElem_mem h0_lt, hnot_seen⟩
          rw [hst1]; dsimp only; rw [ite_eq_left hcond_v]
          rw [scanFaceOrbitAux_eq_fold M ports f rem (k + 1) (v :: seen) [(k, M.faceStep^[k] f, v)]]
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
            List.map_nil, List.append_assoc]
          congr 2; apply congrArg (List.map fun t : ℕ × Fin M.F × ℕ => t.2.1.1)
          apply scanFaceOrbitAux_seen_congr
          intro x _
          simp only [seen, List.mem_cons, List.mem_append, hv0.1, hv0.2, Nat.zero_ne_one,
            ite_true, ite_false, List.not_mem_nil, false_or, or_assoc]
        · by_cases hv1 : v = ports[1] ∧ st.2.2.1 = 0
          · have hcls : scanStepClass (v + 1) np p0 p1 p2 st.2.1 st.2.2.1 st.2.2.2 = 2 := by
              unfold scanStepClass
              rw [ite_eq_right (fun h => hne01 (by wr_omega)), ite_eq_left ⟨by wr_omega, hv1.2⟩]
            have hst1 : scanCellRec M np p0 p1 p2 f (k + 1) = (st.1 ++ [(M.faceStep^[k] f).1], st.2.1, 1, st.2.2.2) := by
              unfold scanCellRec; dsimp only
              rw [show scanCellRec M np p0 p1 p2 f k = st from rfl, hcv, hcls]; simp
            have hnot_seen : v ∉ seen := by
              intro hmem
              simp only [seen, List.mem_append] at hmem
              rcases hmem with ((h0 | h1) | h2)
              · by_cases hs0 : st.2.1 = 1
                · simp [hs0] at h0; exact hne01 (h0.symm.trans hv1.1)
                · simp [hs0] at h0
              · simp [hv1.2] at h1
              · by_cases h2lt : 2 < ports.length
                · by_cases hs2 : st.2.2.2 = 1
                  · simp [h2lt, hs2] at h2
                    have := (List.Nodup.getElem_inj_iff hnd).mp (hv1.1.symm.trans h2); wr_omega
                  · simp [h2lt, hs2] at h2
                · simp [h2lt] at h2
            have hcond_v : v ∈ ports ∧ v ∉ seen := ⟨hv1.1 ▸ List.getElem_mem h1_lt, hnot_seen⟩
            rw [hst1]; dsimp only; rw [ite_eq_left hcond_v]
            rw [scanFaceOrbitAux_eq_fold M ports f rem (k + 1) (v :: seen) [(k, M.faceStep^[k] f, v)]]
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
              List.map_nil, List.append_assoc]
            congr 2; apply congrArg (List.map fun t : ℕ × Fin M.F × ℕ => t.2.1.1)
            apply scanFaceOrbitAux_seen_congr
            intro x _
            simp only [seen, List.mem_cons, List.mem_append, hv1.1, hv1.2, Nat.zero_ne_one,
              ite_true, ite_false, List.not_mem_nil, or_false]
            exact or_left_comm
          · by_cases hv2 : ∃ h2 : 2 < ports.length, v = ports[2] ∧ st.2.2.2 = 0
            · obtain ⟨h2lt, hv2_eq, hs2_0⟩ := hv2
              have hnp3 : np = 3 := by wr_omega
              have hp2 : p2 = ports[2] + 1 := dite_eq_left h2lt
              have hne02 : ports[0] ≠ ports[2] := fun h => by
                have := (List.Nodup.getElem_inj_iff hnd).mp h; wr_omega
              have hne12 : ports[1] ≠ ports[2] := fun h => by
                have := (List.Nodup.getElem_inj_iff hnd).mp h; wr_omega
              have hcls : scanStepClass (v + 1) np p0 p1 p2 st.2.1 st.2.2.1 st.2.2.2 = 3 := by
                unfold scanStepClass
                rw [ite_eq_right (fun h => hne02 (by wr_omega)),
                    ite_eq_right (fun h => hne12 (by wr_omega)),
                    ite_eq_left ⟨hnp3, by wr_omega, hs2_0⟩]
              have hst1 : scanCellRec M np p0 p1 p2 f (k + 1) = (st.1 ++ [(M.faceStep^[k] f).1], st.2.1, st.2.2.1, 1) := by
                unfold scanCellRec; dsimp only
                rw [show scanCellRec M np p0 p1 p2 f k = st from rfl, hcv, hcls]; simp
              have hnot_seen : v ∉ seen := by
                intro hmem
                simp only [seen, List.mem_append] at hmem
                rcases hmem with ((h0 | h1) | h2)
                · by_cases hs0 : st.2.1 = 1
                  · simp [hs0] at h0; exact hne02 (h0.symm.trans hv2_eq)
                  · simp [hs0] at h0
                · by_cases hs1 : st.2.2.1 = 1
                  · simp [hs1] at h1; exact hne12 (h1.symm.trans hv2_eq)
                  · simp [hs1] at h1
                · simp [h2lt, hs2_0] at h2
              have hcond_v : v ∈ ports ∧ v ∉ seen := ⟨hv2_eq ▸ List.getElem_mem h2lt, hnot_seen⟩
              rw [hst1]; dsimp only; rw [ite_eq_left hcond_v]
              rw [scanFaceOrbitAux_eq_fold M ports f rem (k + 1) (v :: seen) [(k, M.faceStep^[k] f, v)]]
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
                List.map_nil, List.append_assoc]
              congr 2; apply congrArg (List.map fun t : ℕ × Fin M.F × ℕ => t.2.1.1)
              apply scanFaceOrbitAux_seen_congr
              intro x _
              simp only [seen, List.mem_cons, List.mem_append, h2lt, dite_true, hv2_eq, hs2_0,
                Nat.zero_ne_one, ite_true, ite_false, List.not_mem_nil, or_false]
              rw [← or_assoc, or_comm]
            · have hcls : scanStepClass (v + 1) np p0 p1 p2 st.2.1 st.2.2.1 st.2.2.2 = 0 := by
                unfold scanStepClass
                rw [ite_eq_right (fun h => hv0 ⟨by wr_omega, h.2⟩),
                    ite_eq_right (fun h => hv1 ⟨by wr_omega, h.2⟩),
                    ite_eq_right (fun h => by
                      have h2lt : 2 < ports.length := by wr_omega
                      have hp2 : p2 = ports[2] + 1 := dite_eq_left h2lt
                      exact hv2 ⟨h2lt, by wr_omega, h.2.2⟩)]
              have hst1 : scanCellRec M np p0 p1 p2 f (k + 1) = st := by
                unfold scanCellRec; dsimp only
                rw [show scanCellRec M np p0 p1 p2 f k = st from rfl, hcv, hcls]; simp
              have hnot_cond : ¬ (v ∈ ports ∧ v ∉ seen) := by
                rintro ⟨hvp, hvns⟩
                rcases hmem_ports.mp hvp with rfl | rfl | ⟨h2lt, rfl⟩
                · have hs0 : st.2.1 = 1 := by
                    have := hst_inv.2.1; by_contra h; exact hv0 ⟨rfl, by wr_omega⟩
                  exact hvns (by simp [seen, hs0])
                · have hs1 : st.2.2.1 = 1 := by
                    have := hst_inv.2.2.1; by_contra h; exact hv1 ⟨rfl, by wr_omega⟩
                  exact hvns (by simp [seen, hs1])
                · have hs2 : st.2.2.2 = 1 := by
                    have := hst_inv.2.2.2.1; by_contra h; exact hv2 ⟨h2lt, rfl, by wr_omega⟩
                  exact hvns (by simp [seen, h2lt, hs2])
              dsimp only
              rw [hst1, ite_eq_right hnot_cond]
  have h0 := hgen (M.faceLength f) 0
  simp only [Nat.zero_add, scanCellRec, List.nil_append, Nat.zero_ne_one, ite_false,
    dite_eq_ite, ite_self, List.append_nil, Function.iterate_zero, id] at h0
  rw [h0]
  unfold scanFaceCornersDet
  rw [facePeriodDet_eq hM f]

/-! ## 3. Word-RAM `rectScanStep` and `rectScanCell` (`O(M.faceLength f)`) -/

@[expose] public section

/-- Constant-time classification of one face-orbit label code (`scanStepClass`). -/
wram_def rectScanStep (c, np, p0, p1, p2, s0, s1, s2) {
  if c == p0 {
    if s0 == 0 { return 1 }
  }
  if c == p1 {
    if s1 == 0 { return 2 }
  }
  if np == 3 {
    if c == p2 {
      if s2 == 0 { return 3 }
    }
  }
  return 0
}

/-- Specification of `rectScanStep`. -/
def rectScanStepSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (c, np, p0, p1, p2, s0, s1, s2) args =>
    ⌜args = [c, np, p0, p1, p2, s0, s1, s2] ∧ 4 < 2 ^ w⌝
  post := fun (c, np, p0, p1, p2, s0, s1, s2) args ret =>
    ⌜args = [c, np, p0, p1, p2, s0, s1, s2] ∧ ret = scanStepClass c np p0 p1 p2 s0 s1 s2⌝

/-- Scan the face orbit of `f` once in `O(M.faceLength f)` time, writing into `out[0..found-1]`
the first corner flag of each distinct terminal in `{p0, p1}` (`np = 2`) or `{p0, p1, p2}`
(`np = 3`). -/
wram_def rectScanCell (scanStep : ℕ) (t0, t1, lb, f, fc, np, p0, p1, p2, out) {
  step := 0
  cur := f
  found := 0
  s0 := 0
  s1 := 0
  s2 := 0
  done := 0
  while done == 0 {
    c := mem[lb + cur]
    hit := scanStep(c, np, p0, p1, p2, s0, s1, s2)
    if hit == 1 {
      mem[out + found] := cur
      found := found + 1
      s0 := 1
    } else {
      if hit == 2 {
        mem[out + found] := cur
        found := found + 1
        s1 := 1
      } else {
        if hit == 3 {
          mem[out + found] := cur
          found := found + 1
          s2 := 1
        }
      }
    }
    y := mem[t0 + cur]
    cur := mem[t1 + y]
    step := step + 1
    if cur == f {
      done := 1
    }
  }
  return found
}

/-- Input for `rectScanCell`. -/
structure RectScanCellInput where
  M : NodeMap
  cap : ℕ
  f : Fin M.F
  np : ℕ
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ

/-- Cost of `rectScanCell`: strictly linear in `M.faceLength f`. -/
def rectScanCellCost (L : ℕ) : ℕ := 140 * L + 40

/-- Specification of `rectScanCell`: writes `(scanCellRec M np p0 p1 p2 f (M.faceLength f)).1`
into `out` and returns its length, in `O(M.faceLength f)` time. -/
def rectScanCellSpec (w : ℕ) : Spec RectScanCellInput where
  pre := fun x args =>
    ⨆ (t0 : ℕ) (t1 : ℕ) (lb : ℕ) (out : ℕ),
      ⌜args = [t0, t1, lb, x.f.1, x.M.F, x.np, x.p0, x.p1, x.p2, out] ∧
        x.M.IsClosed ∧ x.M.F ≤ x.cap ∧ (x.np = 2 ∨ x.np = 3) ∧
        out + 3 < 2 ^ w ∧ x.M.F + 1 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list t0 (tab x.cap x.M.t0N) * Assn.list t1 (tab x.cap x.M.t1N) *
      Assn.list lb (tab x.cap x.M.labN) * Assn.free out 3
  post := fun x args ret =>
    let cs := (scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f (x.M.faceLength x.f)).1
    ⨆ (t0 : ℕ) (t1 : ℕ) (lb : ℕ) (out : ℕ),
      ⌜args = [t0, t1, lb, x.f.1, x.M.F, x.np, x.p0, x.p1, x.p2, out] ∧ ret = cs.length⌝ *
      Assn.list t0 (tab x.cap x.M.t0N) * Assn.list t1 (tab x.cap x.M.t1N) *
      Assn.list lb (tab x.cap x.M.labN) * Assn.list out (cs ++ List.replicate (3 - cs.length) 0)

end

public theorem rectScanStep_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some rectScanStep) :
    Meets w p fn ((rectScanStepSpec w).withCost fun _ _ => 45) := by
  sep_enter ⟨c, np, p0, p1, p2, s0, s1, s2⟩ with hw4
  sep_run
  all_goals first | wr_omega | (unfold scanStepClass; split_ifs <;> simp_all)

set_option maxHeartbeats 800000 in
public theorem rectScanCell_meets {w : ℕ} {p : Program} {fn scanStep : ℕ}
    (hp : p.procs[fn]? = some (rectScanCell scanStep))
    (hstep : Meets w p scanStep ((rectScanStepSpec w).withCost fun _ _ => 45)) :
    Meets w p fn ((rectScanCellSpec w).withCost fun x _ => rectScanCellCost (x.M.faceLength x.f)) := by
  sep_enter x with hMc hcap hnp hout hwF hw4
  have hLpos := hMc.faceLength_pos x.f
  have hLle := surf_faceLength_le x.M.toMap x.f
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hfree3 : Assn.free out 3 = Assn.list out ((scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f 0).1 ++
      List.replicate (3 - (scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f 0).1.length) 0) := rfl
  sep_apply hfree3
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let r := scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f q.1
    (⟨[t0, t1, lb, x.f.1, x.M.F, x.np, x.p0, x.p1, x.p2, out,
      q.1, (x.M.faceStep^[q.1] x.f).1, r.1.length, r.2.1, r.2.2.1, r.2.2.2,
      q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2],
     q.1 ≤ x.M.faceLength x.f ∧ (q.2.1 = 0 ↔ q.1 < x.M.faceLength x.f),
     130 * (x.M.faceLength x.f - q.1) + 12,
     [Assn.list t0 (tab x.cap x.M.t0N), Assn.list t1 (tab x.cap x.M.t1N),
      Assn.list lb (tab x.cap x.M.labN),
      Assn.list out (r.1 ++ List.replicate (3 - r.1.length) 0)]⟩ : SInv))
    (fun q => x.M.faceLength x.f - q.1) from (0, 0, 0, 0, 0) with ⟨step, done, c0, h0, y0⟩
  · have hstep_lt : step < x.M.faceLength x.f := hinv_1.mp hcond
    have hcur_lt : (x.M.faceStep^[step] x.f).1 < x.M.F := (x.M.faceStep^[step] x.f).2
    have hinv_r := scanCellRec_len_le x.M x.np x.p0 x.p1 x.p2 x.f step
    wr_set r := scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f step
    have hcur0_lt : (x.M.t0 (x.M.faceStep^[step] x.f)).1 < x.M.F := (x.M.t0 _).2
    have gt0 : (tab x.cap x.M.t0N)[(x.M.faceStep^[step] x.f).1]'(by simp; wr_omega) =
        (x.M.t0 (x.M.faceStep^[step] x.f)).1 := by simp [Map.t0N_val]
    have gt1 : (tab x.cap x.M.t1N)[(x.M.t0 (x.M.faceStep^[step] x.f)).1]'(by simp; wr_omega) =
        (x.M.faceStep^[step + 1] x.f).1 := by
      simp only [surf_getElem_tab, Map.t1N_val, Function.iterate_succ_apply']; rfl
    have glb : (tab x.cap x.M.labN)[(x.M.faceStep^[step] x.f).1]'(by simp; wr_omega) =
        x.M.labN (x.M.faceStep^[step] x.f).1 := by simp
    sep_step; rw [glb] at hc
    sep_step from (c, x.np, x.p0, x.p1, x.p2, r.2.1, r.2.2.1, r.2.2.2)
    have hhit_val : hit = scanStepClass (x.M.labN (x.M.faceStep^[step] x.f).1) x.np x.p0 x.p1 x.p2 r.2.1 r.2.2.1 r.2.2.2 := by
      rw [hhit, hc]
    have hper_iff : (x.M.faceStep^[step + 1] x.f).1 = x.f.1 ↔ step + 1 = x.M.faceLength x.f := by
      constructor
      · intro h
        have hper : x.M.faceStep^[step + 1] x.f = x.f := Fin.ext h
        have hge := (show Function.IsPeriodicPt x.M.faceStep (step + 1) x.f from hper).minimalPeriod_le (by wr_omega)
        change x.M.faceLength x.f ≤ step + 1 at hge; wr_omega
      · intro h; rw [h]; exact congrArg Fin.val (x.M.toMap.faceStep_iterate_faceLength x.f)
    sep_step
    · have hs0_0 : r.2.1 = 0 := by
        have h1 : scanStepClass (x.M.labN (x.M.faceStep^[step] x.f).1) x.np x.p0 x.p1 x.p2 r.2.1 r.2.2.1 r.2.2.2 = 1 :=
          hhit_val.symm.trans hcond_1
        unfold scanStepClass at h1; split_ifs at h1 with ha <;> first | exact ha.2 | wr_omega
      have hr_lt3 : r.1.length < 3 := by wr_omega
      have hrec : scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f (step + 1) =
          (r.1 ++ [(x.M.faceStep^[step] x.f).1], 1, r.2.2.1, r.2.2.2) := by
        unfold scanCellRec; dsimp only
        rw [show scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f step = r from rfl, ← hhit_val, hcond_1]; simp
      sep_step; sep_step; rw [surf_set_acc r.1 (by wr_omega)]
      sep_step; sep_step; sep_step
      sep_step; rw [gt0] at hy
      sep_step; have hcur_1' : cur = (x.M.faceStep^[step + 1] x.f).1 := by simpa only [hy, gt1] using hcur
      sep_step
      sep_step
      · have hper_eq : step + 1 = x.M.faceLength x.f := hper_iff.mp (hcur_1'.symm.trans hcond_2)
        sep_run
        all_goals first | (rw [hrec]; done) | (rw [hrec]; simp; done) | (rw [hrec]; simp; wr_omega)
      · have hne : step + 1 ≠ x.M.faceLength x.f := fun h => hcond_2 (hcur_1'.trans (hper_iff.mpr h))
        sep_run
        all_goals first | (rw [hrec]; done) | (rw [hrec]; simp; done) | (rw [hrec]; simp; wr_omega)
    · sep_step
      · have hs1_0 : r.2.2.1 = 0 := by
          have h1 : scanStepClass (x.M.labN (x.M.faceStep^[step] x.f).1) x.np x.p0 x.p1 x.p2 r.2.1 r.2.2.1 r.2.2.2 = 2 :=
            hhit_val.symm.trans hcond_2
          unfold scanStepClass at h1; split_ifs at h1 with _ hb <;> first | exact hb.2 | wr_omega
        have hr_lt3 : r.1.length < 3 := by wr_omega
        have hrec : scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f (step + 1) =
            (r.1 ++ [(x.M.faceStep^[step] x.f).1], r.2.1, 1, r.2.2.2) := by
          unfold scanCellRec; dsimp only
          rw [show scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f step = r from rfl, ← hhit_val, hcond_2]; simp
        sep_step; sep_step; rw [surf_set_acc r.1 (by wr_omega)]
        sep_step; sep_step; sep_step
        sep_step; rw [gt0] at hy
        sep_step; have hcur_1' : cur = (x.M.faceStep^[step + 1] x.f).1 := by simpa only [hy, gt1] using hcur
        sep_step
        sep_step
        · have hper_eq : step + 1 = x.M.faceLength x.f := hper_iff.mp (hcur_1'.symm.trans hcond_3)
          sep_run
          all_goals first | (rw [hrec]; done) | (rw [hrec]; simp; done) | (rw [hrec]; simp; wr_omega)
        · have hne : step + 1 ≠ x.M.faceLength x.f := fun h => hcond_3 (hcur_1'.trans (hper_iff.mpr h))
          sep_run
          all_goals first | (rw [hrec]; done) | (rw [hrec]; simp; done) | (rw [hrec]; simp; wr_omega)
      · sep_step
        · have hs2_0 : r.2.2.2 = 0 := by
            have h1 : scanStepClass (x.M.labN (x.M.faceStep^[step] x.f).1) x.np x.p0 x.p1 x.p2 r.2.1 r.2.2.1 r.2.2.2 = 3 :=
              hhit_val.symm.trans hcond_3
            unfold scanStepClass at h1; split_ifs at h1 with _ _ hc' <;> first | exact hc'.2.2 | wr_omega
          have hr_lt3 : r.1.length < 3 := by wr_omega
          have hrec : scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f (step + 1) =
              (r.1 ++ [(x.M.faceStep^[step] x.f).1], r.2.1, r.2.2.1, 1) := by
            unfold scanCellRec; dsimp only
            rw [show scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f step = r from rfl, ← hhit_val, hcond_3]; simp
          sep_step; sep_step; rw [surf_set_acc r.1 (by wr_omega)]
          sep_step; sep_step; sep_step
          sep_step; rw [gt0] at hy
          sep_step; have hcur_1' : cur = (x.M.faceStep^[step + 1] x.f).1 := by simpa only [hy, gt1] using hcur
          sep_step
          sep_step
          · have hper_eq : step + 1 = x.M.faceLength x.f := hper_iff.mp (hcur_1'.symm.trans hcond_4)
            sep_run
            all_goals first | (rw [hrec]; done) | (rw [hrec]; simp; done) | (rw [hrec]; simp; wr_omega)
          · have hne : step + 1 ≠ x.M.faceLength x.f := fun h => hcond_4 (hcur_1'.trans (hper_iff.mpr h))
            sep_run
            all_goals first | (rw [hrec]; done) | (rw [hrec]; simp; done) | (rw [hrec]; simp; wr_omega)
        · have hrec : scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f (step + 1) = r := by
            unfold scanCellRec; dsimp only
            rw [show scanCellRec x.M x.np x.p0 x.p1 x.p2 x.f step = r from rfl,
                ← hhit_val, ite_eq_right hcond_1, ite_eq_right hcond_2, ite_eq_right hcond_3]
          sep_step; sep_step; rw [gt0] at hy
          sep_step; have hcur_1' : cur = (x.M.faceStep^[step + 1] x.f).1 := by simpa only [hy, gt1] using hcur
          sep_step
          sep_step
          · have hper_eq : step + 1 = x.M.faceLength x.f := hper_iff.mp (hcur_1'.symm.trans hcond_4)
            sep_run
            all_goals rw [hrec]
          · have hne : step + 1 ≠ x.M.faceLength x.f := fun h => hcond_4 (hcur_1'.trans (hper_iff.mpr h))
            sep_run
  · have hstep_eq : step = x.M.faceLength x.f := by
      have hnot : ¬ step < x.M.faceLength x.f := fun h => hcond (hinv_1.mpr h)
      wr_omega
    subst hstep_eq
    sep_run
  · dsimp only [rectScanCellCost]; wr_omega

/-! ## 4. Word-RAM Single-Cell and Multi-Cell Refinement (`rectRefineCell`, `rectRefineOrdCells`) -/

@[expose] public section

/-- Refine one non-vortex cell `(f, np, p0, p1, p2)` in place using `rectScanCell` and `0`, `1`,
or `3` calls to `pcAddEdge`, returning the updated flag count `fc'`. -/
wram_def rectRefineCell (scanCell addEdge : ℕ) (t0, t1, t2, lb, fc, f, np, p0, p1, p2, tmp3) {
  if np == 2 {
    cnt := scanCell(t0, t1, lb, f, fc, np, p0, p1, p2, tmp3)
    x0 := mem[tmp3 + 0]
    x1 := mem[tmp3 + 1]
    r := addEdge(t0, t1, t2, lb, x0, x1, fc)
    return fc + 4
  } else {
    if np == 3 {
      cnt := scanCell(t0, t1, lb, f, fc, np, p0, p1, p2, tmp3)
      x0 := mem[tmp3 + 0]
      x1 := mem[tmp3 + 1]
      x2 := mem[tmp3 + 2]
      y0 := fc + 2
      r := addEdge(t0, t1, t2, lb, x0, x1, fc)
      fc := fc + 4
      r := addEdge(t0, t1, t2, lb, x1, x2, fc)
      fc := fc + 4
      r := addEdge(t0, t1, t2, lb, x2, y0, fc)
      fc := fc + 4
      return fc
    } else {
      return fc
    }
  }
}

/-- Input for `rectRefineCell`. -/
structure RectRefineCellInput where
  M : NodeMap
  cap : ℕ
  c : Cell

/-- Cost of `rectRefineCell`: `O(M.faceLength f + 1)`. -/
def rectRefineCellCost (L : ℕ) : ℕ := rectScanCellCost L + 720

/-- Specification of `rectRefineCell`: turns `(tab cap M.*)` into `(tab cap (refineCellDet M c).*)`. -/
def rectRefineCellSpec (w : ℕ) : Spec RectRefineCellInput where
  pre := fun x args =>
    ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (tmp3 : ℕ),
      ⌜args = [t0, t1, t2, lb, x.M.F, x.c.face, x.c.ports.length,
               cellPortCode x.c 0, cellPortCode x.c 1, cellPortCode x.c 2, tmp3] ∧
        x.M.IsValid ∧ x.c.ports.Nodup ∧ x.c.ports.length ≤ 3 ∧
        (∃ h : x.c.face < x.M.F, x.M.AppearsAround ⟨x.c.face, h⟩ x.c.ports) ∧
        x.M.F + 12 ≤ x.cap ∧ x.cap + 4 < 2 ^ w ∧ tmp3 + 3 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list t0 (tab x.cap x.M.t0N) * Assn.list t1 (tab x.cap x.M.t1N) *
      Assn.list t2 (tab x.cap x.M.t2N) * Assn.list lb (tab x.cap x.M.labN) *
      Assn.free tmp3 3
  post := fun x args ret =>
    let M' := refineCellDet x.M x.c
    ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (tmp3 : ℕ),
      ⌜args = [t0, t1, t2, lb, x.M.F, x.c.face, x.c.ports.length,
               cellPortCode x.c 0, cellPortCode x.c 1, cellPortCode x.c 2, tmp3] ∧
        ret = M'.F ∧ M'.F ≤ x.M.F + 12⌝ *
      Assn.list t0 (tab x.cap M'.t0N) * Assn.list t1 (tab x.cap M'.t1N) *
      Assn.list t2 (tab x.cap M'.t2N) * Assn.list lb (tab x.cap M'.labN) *
      Assn.block tmp3 3

/-- Refine all non-vortex cells `i ≠ center` in place, computing `refineOrdCellsDet M cells center`.
-/
wram_def rectRefineOrdCells (refineCell : ℕ)
    (t0, t1, t2, lb, fc, nCells, center, pFaces, pNPorts, pP0, pP1, pP2, pTmp) {
  for i in 0 .. nCells {
    if i == center {
      nop := 0
    } else {
      f := mem[pFaces + i]
      np := mem[pNPorts + i]
      p0 := mem[pP0 + i]
      p1 := mem[pP1 + i]
      p2 := mem[pP2 + i]
      fc := refineCell(t0, t1, t2, lb, fc, f, np, p0, p1, p2, pTmp + 3 * i)
      nop := 0
    }
  }
  return fc
}

/-- Input for `rectRefineOrdCells`. -/
structure RectRefineOrdCellsInput where
  M : NodeMap
  cap : ℕ
  cells : List Cell
  center : ℕ

/-- Cost of `rectRefineOrdCells`: strictly linear `O(M.F + cells.length)`. -/
def rectRefineOrdCellsCost (F nCells : ℕ) : ℕ := 140 * F + 860 * nCells + 40

/-- Specification of `rectRefineOrdCells`: turns `(tab cap M.*)` in place into the tables of
`refineOrdCellsDet M cells center` in `O(M.F + cells.length)` time. -/
def rectRefineOrdCellsSpec (w : ℕ) : Spec RectRefineOrdCellsInput where
  pre := fun x args =>
    ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (pFaces : ℕ) (pNPorts : ℕ)
      (pP0 : ℕ) (pP1 : ℕ) (pP2 : ℕ) (pTmp : ℕ),
      ⌜args = [t0, t1, t2, lb, x.M.F, x.cells.length, x.center,
               pFaces, pNPorts, pP0, pP1, pP2, pTmp] ∧
        x.M.IsValid ∧
        (∀ i : Fin x.cells.length, i.1 ≠ x.center →
          x.cells[i].ports.Nodup ∧ x.cells[i].ports.length ≤ 3 ∧
          ∃ h : x.cells[i].face < x.M.F, x.M.AppearsAround ⟨x.cells[i].face, h⟩ x.cells[i].ports) ∧
        (∀ i j : Fin x.cells.length, i ≠ j → i.1 ≠ x.center → j.1 ≠ x.center →
          ∀ (hi : x.cells[i].face < x.M.F) (hj : x.cells[j].face < x.M.F),
            ¬ x.M.SameFace ⟨x.cells[i].face, hi⟩ ⟨x.cells[j].face, hj⟩) ∧
        x.M.F + 12 * x.cells.length ≤ x.cap ∧ x.cap + 4 < 2 ^ w ∧
        pFaces + x.cells.length < 2 ^ w ∧ pNPorts + x.cells.length < 2 ^ w ∧
        pP0 + x.cells.length < 2 ^ w ∧ pP1 + x.cells.length < 2 ^ w ∧
        pP2 + x.cells.length < 2 ^ w ∧ pTmp + 3 * x.cells.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list t0 (tab x.cap x.M.t0N) * Assn.list t1 (tab x.cap x.M.t1N) *
      Assn.list t2 (tab x.cap x.M.t2N) * Assn.list lb (tab x.cap x.M.labN) *
      Assn.list pFaces (x.cells.map Cell.face) *
      Assn.list pNPorts (x.cells.map fun c => c.ports.length) *
      Assn.list pP0 (x.cells.map fun c => cellPortCode c 0) *
      Assn.list pP1 (x.cells.map fun c => cellPortCode c 1) *
      Assn.list pP2 (x.cells.map fun c => cellPortCode c 2) *
      Assn.free pTmp (3 * x.cells.length)
  post := fun x args ret =>
    let M' := refineOrdCellsDet x.M x.cells x.center
    ⨆ (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (lb : ℕ) (pFaces : ℕ) (pNPorts : ℕ)
      (pP0 : ℕ) (pP1 : ℕ) (pP2 : ℕ) (pTmp : ℕ),
      ⌜args = [t0, t1, t2, lb, x.M.F, x.cells.length, x.center,
               pFaces, pNPorts, pP0, pP1, pP2, pTmp] ∧
        ret = M'.F ∧ M'.F ≤ x.M.F + 12 * x.cells.length⌝ *
      Assn.list t0 (tab x.cap M'.t0N) * Assn.list t1 (tab x.cap M'.t1N) *
      Assn.list t2 (tab x.cap M'.t2N) * Assn.list lb (tab x.cap M'.labN) *
      Assn.list pFaces (x.cells.map Cell.face) *
      Assn.list pNPorts (x.cells.map fun c => c.ports.length) *
      Assn.list pP0 (x.cells.map fun c => cellPortCode c 0) *
      Assn.list pP1 (x.cells.map fun c => cellPortCode c 1) *
      Assn.list pP2 (x.cells.map fun c => cellPortCode c 2) *
      Assn.block pTmp (3 * x.cells.length)

end

set_option maxHeartbeats 800000 in
public theorem rectRefineCell_meets {w : ℕ} {p : Program} {fn scanCell addEdge : ℕ}
    (hp : p.procs[fn]? = some (rectRefineCell scanCell addEdge))
    (hscan : Meets w p scanCell ((rectScanCellSpec w).withCost fun x _ => rectScanCellCost (x.M.faceLength x.f)))
    (hadd : Meets w p addEdge ((pcAddEdgeSpec w).withCost fun _ _ => 200)) :
    Meets w p fn ((rectRefineCellSpec w).withCost fun x _ =>
      rectRefineCellCost (if h : x.c.face < x.M.F then x.M.faceLength ⟨x.c.face, h⟩ else 0)) := by
  sep_enter x with hMv hnd hle3 hfa hcap hwcap htmp hw4
  obtain ⟨hf, happ⟩ := hfa
  have hL_eq : (if h : x.c.face < x.M.F then x.M.faceLength ⟨x.c.face, h⟩ else 0) =
      x.M.faceLength ⟨x.c.face, hf⟩ := dite_eq_left hf
  rw [hL_eq]
  have hMcl : x.M.IsClosed := hMv.1
  sep_step
  · have hcs_eq := scanCellRec_eq_scanFaceCornersDet hMcl (f := ⟨x.c.face, hf⟩) hnd (Or.inl hcond)
    obtain ⟨hres_len, _, _, _, _⟩ := scanFaceCornersDet_spec hMv hnd happ
    have hscan_len : (scanFaceCornersDet x.M ⟨x.c.face, hf⟩ x.c.ports).length = 2 := by wr_omega
    cases hres : scanFaceCornersDet x.M ⟨x.c.face, hf⟩ x.c.ports with
    | nil => simp [hres] at hscan_len
    | cons t0' tl1 =>
      cases tl1 with
      | nil => simp [hres] at hscan_len
      | cons t1' tl2 =>
        cases tl2 with
        | cons _ _ => simp [hres] at hscan_len
        | nil =>
          have hcs_val : (scanCellRec x.M x.c.ports.length (cellPortCode x.c 0)
              (cellPortCode x.c 1) (cellPortCode x.c 2) ⟨x.c.face, hf⟩
              (x.M.faceLength ⟨x.c.face, hf⟩)).1 = [t0'.2.1.1, t1'.2.1.1] := by
            simpa [cellPortCode, hres] using hcs_eq
          have hdef : refineCellDet x.M x.c = x.M.addEdge t0'.2.1 t1'.2.1 := by
            unfold refineCellDet
            rw [dite_eq_left ⟨hf, Or.inl hcond⟩]
            change refineCellAtCorners x.M ((scanFaceCornersDet x.M ⟨x.c.face, hf⟩ x.c.ports).map fun t => t.2.1) = _
            rw [hres]; rfl
          sep_step from (⟨x.M, x.cap, ⟨x.c.face, hf⟩, x.c.ports.length,
            cellPortCode x.c 0, cellPortCode x.c 1, cellPortCode x.c 2⟩ : RectScanCellInput)
          rw [hcs_val]
          sep_step; sep_step
          obtain rfl : x0 = t0'.2.1.1 := by simpa using hx0
          obtain rfl : x1 = t1'.2.1.1 := by simpa using hx1
          let arg1 : (M : NodeMap) × ℕ × Fin M.F × Fin M.F := ⟨x.M, x.cap, t0'.2.1, t1'.2.1⟩
          sep_step from arg1
          sep_apply (show Assn.list tmp3 [t0'.2.1.1, t1'.2.1.1, 0] ≤ Assn.block tmp3 3 from Assn.list_le_block rfl)
          sep_run
          all_goals first
            | (dsimp only [arg1]; rw [hdef])
            | (rw [hdef]; show x.M.F + 4 ≤ x.M.F + 12; wr_omega)
            | (try dsimp only [arg1, rectRefineCellCost, rectScanCellCost]; wr_omega)
  · sep_step
    · have hcs_eq := scanCellRec_eq_scanFaceCornersDet hMcl (f := ⟨x.c.face, hf⟩) hnd (Or.inr hcond_1)
      obtain ⟨hres_len, _, _, _, _⟩ := scanFaceCornersDet_spec hMv hnd happ
      have hscan_len : (scanFaceCornersDet x.M ⟨x.c.face, hf⟩ x.c.ports).length = 3 := by wr_omega
      cases hres : scanFaceCornersDet x.M ⟨x.c.face, hf⟩ x.c.ports with
      | nil => simp [hres] at hscan_len
      | cons t0' tl1 =>
        cases tl1 with
        | nil => simp [hres] at hscan_len
        | cons t1' tl2 =>
          cases tl2 with
          | nil => simp [hres] at hscan_len
          | cons t2' tl3 =>
            cases tl3 with
            | cons _ _ => simp [hres] at hscan_len
            | nil =>
              have hcs_val : (scanCellRec x.M x.c.ports.length (cellPortCode x.c 0)
                  (cellPortCode x.c 1) (cellPortCode x.c 2) ⟨x.c.face, hf⟩
                  (x.M.faceLength ⟨x.c.face, hf⟩)).1 = [t0'.2.1.1, t1'.2.1.1, t2'.2.1.1] := by
                simpa [cellPortCode, hres] using hcs_eq
              let M₁ := x.M.addEdge t0'.2.1 t1'.2.1
              let y₁ : Fin M₁.F := x.M.toMap.oldFlag t1'.2.1
              let y₂ : Fin M₁.F := x.M.toMap.oldFlag t2'.2.1
              let y₀ : Fin M₁.F := x.M.toMap.newFlag2
              let M₂ := M₁.addEdge y₁ y₂
              let z₂ : Fin M₂.F := M₁.toMap.oldFlag y₂
              let z₀ : Fin M₂.F := M₁.toMap.oldFlag y₀
              let M₃ := M₂.addEdge z₂ z₀
              have hdef : refineCellDet x.M x.c = M₃ := by
                unfold refineCellDet
                rw [dite_eq_left ⟨hf, Or.inr hcond_1⟩]
                change refineCellAtCorners x.M ((scanFaceCornersDet x.M ⟨x.c.face, hf⟩ x.c.ports).map fun t => t.2.1) = _
                rw [hres]; rfl
              sep_step from (⟨x.M, x.cap, ⟨x.c.face, hf⟩, x.c.ports.length,
                cellPortCode x.c 0, cellPortCode x.c 1, cellPortCode x.c 2⟩ : RectScanCellInput)
              rw [hcs_val]
              sep_step; sep_step; sep_step; sep_step
              obtain rfl : x0 = t0'.2.1.1 := by simpa using hx0
              obtain rfl : x1 = t1'.2.1.1 := by simpa using hx1
              obtain rfl : x2 = t2'.2.1.1 := by simpa using hx2
              let arg1 : (M : NodeMap) × ℕ × Fin M.F × Fin M.F := ⟨x.M, x.cap, t0'.2.1, t1'.2.1⟩
              let arg2 : (M : NodeMap) × ℕ × Fin M.F × Fin M.F := ⟨M₁, x.cap, y₁, y₂⟩
              let arg3 : (M : NodeMap) × ℕ × Fin M.F × Fin M.F := ⟨M₂, x.cap, z₂, z₀⟩
              sep_step from arg1
              sep_step
              sep_step from arg2
              sep_step
              -- match y0 register to z₀ for the third addEdge call
              have hy0_z0 : y0 = arg3.2.2.2.1 := hy0
              sep_step from arg3
              sep_step
              sep_apply (show Assn.list tmp3 [t0'.2.1.1, t1'.2.1.1, t2'.2.1.1] ≤ Assn.block tmp3 3 from Assn.list_le_block rfl)
              have hM3F : (refineCellDet x.M x.c).F = x.M.F + 12 := hdef ▸ rfl
              sep_run
              all_goals first
                | (dsimp only [arg3]; rw [hdef])
                | (try dsimp only [arg1, arg2, arg3, M₁, M₂, M₃, rectRefineCellCost, rectScanCellCost] at *;
                   wr_omega)
    · have hdef : refineCellDet x.M x.c = x.M := by
        unfold refineCellDet
        rw [dite_eq_right (fun h => h.2.elim hcond hcond_1)]
      sep_apply (Assn.free_le_block tmp3 3)
      sep_run
      all_goals first | (rw [hdef]; done) | (rw [hdef]; wr_omega) |
        (dsimp only [rectRefineCellCost, rectScanCellCost]; wr_omega)

/-- Disjoint faces have face lengths summing to at most `M.F`. -/
private theorem sum_faceLength_disjoint {M : Map} (hM : M.IsClosed)
    (fs : List (Fin M.F))
    (hdist : ∀ a b : Fin fs.length, a ≠ b → ¬ M.SameFace fs[a] fs[b]) :
    (fs.map M.faceLength).sum ≤ M.F := by
  classical
  have hpart : ∀ k (hk : k ≤ fs.length),
      ((fs.take k).map M.faceLength).sum =
        (Finset.univ.filter fun z : Fin M.F => ∃ i : Fin k, M.SameFaceOrbit fs[i.1] z).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih (by wr_omega)]
      let S1 := Finset.univ.filter fun z : Fin M.F => ∃ i : Fin k, M.SameFaceOrbit fs[i.1] z
      let S2 := Finset.univ.filter fun z : Fin M.F => M.SameFaceOrbit fs[k] z
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        rintro z hz1 hz2
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
        obtain ⟨i, m1, hm1⟩ := hz1
        obtain ⟨m2, hm2⟩ := hz2
        have hne : (⟨i.1, by wr_omega⟩ : Fin fs.length) ≠ ⟨k, by wr_omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; wr_omega
        have hsf1 : M.SameFace fs[i.1] z := hm1 ▸ M.sameFace_faceStep_iterate _ m1
        have hsf2 : M.SameFace fs[k] z := hm2 ▸ M.sameFace_faceStep_iterate _ m2
        exact hdist _ _ hne (hsf1.trans hsf2.symm)
      have hunion : (Finset.univ.filter fun z : Fin M.F => ∃ i : Fin (k + 1), M.SameFaceOrbit fs[i.1] z) =
          S1 ∪ S2 := by
        ext z; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hik : i.1 < k
          · exact Or.inl ⟨⟨i.1, hik⟩, hi⟩
          · have hke : i.1 = k := by wr_omega
            exact Or.inr (by simpa [hke] using hi)
        · rintro (⟨i, hi⟩ | hk')
          · exact ⟨⟨i.1, by wr_omega⟩, hi⟩
          · exact ⟨⟨k, by wr_omega⟩, hk'⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      have hcard : S2.card = M.faceLength fs[k] := by
        rw [← hM.card_faceOrbit_eq_faceLength fs[k], Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact hcard.symm
  have hfull := hpart fs.length le_rfl
  rw [List.take_length] at hfull
  rw [hfull]
  have hle := Finset.card_le_univ (Finset.univ.filter fun z : Fin M.F =>
    ∃ i : Fin fs.length, M.SameFaceOrbit fs[i.1] z)
  simpa [Fintype.card_fin] using hle

private theorem refineOrdPrefix_succ (M : NodeMap) (cells : List Cell) (center : ℕ)
    {k : ℕ} (hk : k < cells.length) :
    refineOrdPrefix M cells center (k + 1) =
      if k = center then refineOrdPrefix M cells center k
      else refineCellDet (refineOrdPrefix M cells center k) cells[k] := by
  unfold refineOrdPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk])]
  simp only [List.getElem_finRange, Option.toList_some, List.filter_append, List.filter_cons,
    List.filter_nil]
  by_cases hkc : k = center
  · simp [hkc]
  · simp only [Fin.val_cast, Fin.getElem_fin, decide_eq_true hkc, ite_true,
      ite_eq_right hkc, List.map_append, List.map_singleton]
    have hfold : ∀ (M0 : NodeMap) (l : List Cell) (c : Cell),
        refineCellsListDet M0 (l ++ [c]) = refineCellDet (refineCellsListDet M0 l) c := by
      intro M0 l c
      induction l generalizing M0 with
      | nil => rfl
      | cons a l ih => exact ih (refineCellDet M0 a)
    exact hfold M _ _

set_option maxHeartbeats 1000000 in
public theorem rectRefineOrdCells_meets {w : ℕ} {p : Program} {fn refineCell : ℕ}
    (hp : p.procs[fn]? = some (rectRefineOrdCells refineCell))
    (href : Meets w p refineCell ((rectRefineCellSpec w).withCost fun x _ =>
      rectRefineCellCost (if h : x.c.face < x.M.F then x.M.faceLength ⟨x.c.face, h⟩ else 0))) :
    Meets w p fn ((rectRefineOrdCellsSpec w).withCost fun x _ =>
      rectRefineOrdCellsCost x.M.F x.cells.length) := by
  sep_enter x with hMv hord hdist hcap hwcap hpF hpN hp0 hp1 hp2 hpT hw4
  let remFaceSum (k : ℕ) : ℕ :=
    (((List.finRange x.cells.length).drop k).filter (fun i => decide (i.1 ≠ x.center))).map
      (fun i => if h : x.cells[i].face < x.M.F then x.M.faceLength ⟨x.cells[i].face, h⟩ else 0) |>.sum
  have hsum0 : remFaceSum 0 ≤ x.M.F := by
    let ord := (List.finRange x.cells.length).filter (fun i => decide (i.1 ≠ x.center))
    have hord_nd : ord.Nodup := (List.nodup_finRange _).filter _
    let fs : List (Fin x.M.F) := ord.pmap (fun i hi => ⟨x.cells[i].face, hi⟩) (fun i hi => by
      simp only [ord, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
      exact (hord i hi).2.2.choose)
    have hlen_eq : fs.length = ord.length := List.length_pmap
    have hfs_dist : ∀ a b : Fin fs.length, a ≠ b → ¬ x.M.SameFace fs[a] fs[b] := by
      intro a b hab
      have ha : a.1 < ord.length := hlen_eq ▸ a.2
      have hb : b.1 < ord.length := hlen_eq ▸ b.2
      have hi_ne : ord[a.1]'ha ≠ ord[b.1]'hb := fun h =>
        hab (Fin.ext ((List.Nodup.getElem_inj_iff hord_nd).mp h))
      have ha_c : (ord[a.1]'ha).1 ≠ x.center := by
        have hm := List.getElem_mem ha
        simp only [ord, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm; exact hm
      have hb_c : (ord[b.1]'hb).1 ≠ x.center := by
        have hm := List.getElem_mem hb
        simp only [ord, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm; exact hm
      have hfa : fs[a] = ⟨x.cells[ord[a.1]'ha].face, (hord _ ha_c).2.2.choose⟩ := by simp [fs]
      have hfb : fs[b] = ⟨x.cells[ord[b.1]'hb].face, (hord _ hb_c).2.2.choose⟩ := by simp [fs]
      rw [hfa, hfb]
      exact hdist _ _ hi_ne ha_c hb_c _ _
    have hmap_eq : (fs.map x.M.toMap.faceLength) =
        ord.map (fun i => if h : x.cells[i].face < x.M.F then x.M.faceLength ⟨x.cells[i].face, h⟩ else 0) := by
      apply List.ext_getElem (by simp [fs])
      intro i h1 h2
      have hi : i < ord.length := by simpa [fs] using h1
      have hi_c : (ord[i]'hi).1 ≠ x.center := by
        have hm := List.getElem_mem hi
        simp only [ord, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm; exact hm
      have hlt : x.cells[ord[i]'hi].face < x.M.F := (hord _ hi_c).2.2.choose
      simp only [fs, List.getElem_map, List.getElem_pmap, dite_eq_left hlt]
    have := sum_faceLength_disjoint hMv.1 fs hfs_dist
    rw [hmap_eq] at this
    simpa [remFaceSum, ord] using this
  have hpref_spec : ∀ k ≤ x.cells.length,
      let Mk := refineOrdPrefix x.M x.cells x.center k
      Mk.IsValid ∧ x.M.F ≤ Mk.F ∧ Mk.F ≤ x.M.F + 12 * k ∧
      (∀ (i : Fin x.cells.length) (_ : k ≤ i.1) (hic : i.1 ≠ x.center),
        ∃ h : x.cells[i].face < Mk.F,
          Mk.AppearsAround ⟨x.cells[i].face, h⟩ x.cells[i].ports ∧
          Mk.faceLength ⟨x.cells[i].face, h⟩ =
            x.M.faceLength ⟨x.cells[i].face, (hord i hic).2.2.choose⟩) := by
    intro k hk
    let ordPref := ((List.finRange x.cells.length).take k).filter (fun i => decide (i.1 ≠ x.center))
    have hnd_p : ordPref.Nodup := ((List.nodup_finRange _).sublist (List.take_sublist _ _)).filter _
    let csP : List Cell := ordPref.map fun i => x.cells[i]
    have hcsP_props : ∀ c ∈ csP, c.ports.Nodup ∧ c.ports.length ≤ 3 ∧
        ∃ h : c.face < x.M.F, x.M.AppearsAround ⟨c.face, h⟩ c.ports := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      simp only [ordPref, List.mem_filter, decide_eq_true_eq] at hi
      exact hord i hi.2
    have hcsP_dist : ∀ a b : Fin csP.length, a ≠ b →
        ∀ (ha : csP[a].face < x.M.F) (hb : csP[b].face < x.M.F),
          ¬ x.M.SameFace ⟨csP[a].face, ha⟩ ⟨csP[b].face, hb⟩ := by
      intro a b hab ha hb
      have ha' : a.1 < ordPref.length := by simpa [csP] using a.2
      have hb' : b.1 < ordPref.length := by simpa [csP] using b.2
      have hne : ordPref[a.1]'ha' ≠ ordPref[b.1]'hb' := fun h =>
        hab (Fin.ext ((List.Nodup.getElem_inj_iff hnd_p).mp h))
      have hac : (ordPref[a.1]'ha').1 ≠ x.center := by
        have := List.getElem_mem ha'; simp only [ordPref, List.mem_filter, decide_eq_true_eq] at this; exact this.2
      have hbc : (ordPref[b.1]'hb').1 ≠ x.center := by
        have := List.getElem_mem hb'; simp only [ordPref, List.mem_filter, decide_eq_true_eq] at this; exact this.2
      have hca : csP[a] = x.cells[ordPref[a.1]'ha'] := by simp [csP]
      have hcb : csP[b] = x.cells[ordPref[b.1]'hb'] := by simp [csP]
      have hfa : (⟨csP[a].face, ha⟩ : Fin x.M.F) = ⟨x.cells[ordPref[a.1]'ha'].face, hca ▸ ha⟩ := by
        congr 1; exact congrArg Cell.face hca
      have hfb : (⟨csP[b].face, hb⟩ : Fin x.M.F) = ⟨x.cells[ordPref[b.1]'hb'].face, hcb ▸ hb⟩ := by
        congr 1; exact congrArg Cell.face hcb
      rw [hfa, hfb]; exact hdist _ _ hne hac hbc _ _
    obtain ⟨ms, hms_eq⟩ := refineCellsListDet_spec hMv csP hcsP_props hcsP_dist
    have hF_le12 : ∀ (M0 : NodeMap) (l : List Cell), (refineCellsListDet M0 l).F ≤ M0.F + 12 * l.length := by
      intro M0 l
      induction l generalizing M0 with
      | nil => simp [refineCellsListDet]
      | cons c l ih =>
        have hstep : (refineCellDet M0 c).F ≤ M0.F + 12 := by
          unfold refineCellDet; split_ifs
          · unfold refineCellAtCorners
            cases (scanFaceCornersDet M0 _ _).map (fun t => t.2.1) with
            | nil => exact Nat.le_add_right M0.F 12
            | cons a tl1 =>
              cases tl1 with
              | nil => exact Nat.le_add_right M0.F 12
              | cons b tl2 =>
                cases tl2 with
                | nil => show M0.F + 4 ≤ M0.F + 12; wr_omega
                | cons d tl3 =>
                  cases tl3 with
                  | nil => show M0.F + 4 + 4 + 4 ≤ M0.F + 12; wr_omega
                  | cons _ _ => exact Nat.le_add_right M0.F 12
          · exact Nat.le_add_right M0.F 12
        have := ih (refineCellDet M0 c)
        simp only [refineCellsListDet, List.length_cons] at this ⊢; wr_omega
    have hord_len : csP.length ≤ k := by
      have h1 : ordPref.length ≤ ((List.finRange x.cells.length).take k).length := List.length_filter_le _ _
      simp only [csP, List.length_map, List.length_take, List.length_finRange] at h1 ⊢; wr_omega
    have hMk_eq : refineOrdPrefix x.M x.cells x.center k = ms.M'.toNodeMap := hms_eq.symm
    refine ⟨hMk_eq ▸ ms.valid.1, hMk_eq ▸ ms.hF, le_trans (hF_le12 x.M csP) (by wr_omega), fun i hik hic => ?_⟩
    obtain ⟨hf0, happ0⟩ := (hord i hic).2.2
    have hunt : ∀ c ∈ csP, ∀ hcf : c.face < x.M.F, ¬ x.M.SameFace ⟨c.face, hcf⟩ ⟨x.cells[i].face, hf0⟩ := by
      intro c hc hcf
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      simp only [ordPref, List.mem_filter, decide_eq_true_eq] at hj
      have hj_lt : j.1 < k := by
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj.1
        simp only [List.length_take, List.length_finRange, Nat.min_eq_left hk] at hidx
        simp only [List.getElem_take, List.getElem_finRange] at hget
        have hv : idx = j.1 := by simpa using congrArg Fin.val hget
        wr_omega
      exact hdist j i (fun h => by rw [h] at hj_lt; wr_omega) hj.2 hic hcf hf0
    have hf_mk : x.cells[i].face < ms.M'.toNodeMap.F := Nat.lt_of_lt_of_le hf0 ms.hF
    have hfl_eq : ms.M'.toNodeMap.faceLength ⟨x.cells[i].face, hf_mk⟩ = x.M.faceLength ⟨x.cells[i].face, hf0⟩ := by
      have hiter : ∀ t, ms.M'.toNodeMap.faceStep^[t] ⟨x.cells[i].face, hf_mk⟩ =
          ⟨(x.M.faceStep^[t] ⟨x.cells[i].face, hf0⟩).1,
            Nat.lt_of_lt_of_le (x.M.faceStep^[t] ⟨x.cells[i].face, hf0⟩).2 ms.hF⟩ := by
        intro t; induction t with
        | zero => rfl
        | succ t iht =>
          rw [Function.iterate_succ_apply', iht, Function.iterate_succ_apply']
          exact ms.untouched_faceStep _ (fun c hc hcf h =>
            hunt c hc hcf (h.trans (x.M.toMap.sameFace_faceStep_iterate _ t).symm))
      apply le_antisymm
      · exact (show Function.IsPeriodicPt ms.M'.toNodeMap.faceStep (x.M.faceLength ⟨x.cells[i].face, hf0⟩)
          ⟨x.cells[i].face, hf_mk⟩ from by
          show ms.M'.toNodeMap.faceStep^[x.M.faceLength ⟨x.cells[i].face, hf0⟩] ⟨x.cells[i].face, hf_mk⟩ = _
          rw [hiter, x.M.toMap.faceStep_iterate_faceLength]).minimalPeriod_le (hMv.1.faceLength_pos _)
      · exact (show Function.IsPeriodicPt x.M.faceStep (ms.M'.toNodeMap.faceLength ⟨x.cells[i].face, hf_mk⟩)
          ⟨x.cells[i].face, hf0⟩ from by
          have h1 := ms.M'.toNodeMap.toMap.faceStep_iterate_faceLength ⟨x.cells[i].face, hf_mk⟩
          rw [hiter] at h1
          have h2 : (x.M.faceStep^[ms.M'.toNodeMap.faceLength ⟨x.cells[i].face, hf_mk⟩] ⟨x.cells[i].face, hf0⟩).1 =
              x.cells[i].face := congrArg Fin.val h1
          exact Fin.ext h2).minimalPeriod_le (ms.valid.1.1.faceLength_pos _)
    rw [hMk_eq]
    refine ⟨hf_mk, ms.untouched_appears ⟨x.cells[i].face, hf0⟩ hunt _ happ0, hfl_eq⟩
  have hfree0 : Assn.free pTmp (3 * x.cells.length) =
      Assn.block pTmp (3 * 0) * Assn.free (pTmp + 3 * 0) (3 * (x.cells.length - 0)) := by
    simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Assn.block_zero, one_mul]
  sep_apply hfree0
  sep_for (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let Mi := refineOrdPrefix x.M x.cells x.center i
    ⟨[t0, t1, t2, lb, Mi.F, x.cells.length, x.center,
      pFaces, pNPorts, pP0, pP1, pP2, pTmp, i,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
     i ≤ x.cells.length,
     140 * remFaceSum i + 830 * (x.cells.length - i) + 4,
     [Assn.list t0 (tab x.cap Mi.t0N), Assn.list t1 (tab x.cap Mi.t1N),
      Assn.list t2 (tab x.cap Mi.t2N), Assn.list lb (tab x.cap Mi.labN),
      Assn.list pFaces (x.cells.map Cell.face),
      Assn.list pNPorts (x.cells.map fun c => c.ports.length),
      Assn.list pP0 (x.cells.map fun c => cellPortCode c 0),
      Assn.list pP1 (x.cells.map fun c => cellPortCode c 1),
      Assn.list pP2 (x.cells.map fun c => cellPortCode c 2),
      Assn.block pTmp (3 * i),
      Assn.free (pTmp + 3 * i) (3 * (x.cells.length - i))]⟩) with ⟨nop0, f0, np0, p00, p10, p20⟩
  · have hi_lt : i < x.cells.length := by wr_omega
    have hstep_pref := refineOrdPrefix_succ x.M x.cells x.center hi_lt
    have hrem_step : remFaceSum i =
        (if i = x.center then 0
         else if h : x.cells[i].face < x.M.F then x.M.faceLength ⟨x.cells[i].face, h⟩ else 0) +
        remFaceSum (i + 1) := by
      dsimp only [remFaceSum]
      have hdrop : (List.finRange x.cells.length).drop i =
          ⟨i, hi_lt⟩ :: (List.finRange x.cells.length).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi_lt])]; simp
      rw [hdrop, List.filter_cons]
      by_cases hic : i = x.center
      · simp [hic]
      · simp [hic]
    have hsplit_tmp : Assn.free (pTmp + 3 * i) (3 * (x.cells.length - i)) =
        Assn.free (pTmp + 3 * i) 3 * Assn.free (pTmp + 3 * (i + 1)) (3 * (x.cells.length - (i + 1))) := by
      rw [show pTmp + 3 * (i + 1) = (pTmp + 3 * i) + 3 by wr_omega, ← Assn.free_add']
      congr 1; wr_omega
    sep_apply hsplit_tmp
    sep_step
    · have hblock_merge : Assn.block pTmp (3 * i) * Assn.free (pTmp + 3 * i) 3 ≤
          Assn.block pTmp (3 * (i + 1)) := by
        rw [show 3 * (i + 1) = 3 * i + 3 by wr_omega, Assn.block_add]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)
      sep_apply hblock_merge
      have hpref_eq : refineOrdPrefix x.M x.cells x.center (i + 1) = refineOrdPrefix x.M x.cells x.center i := by
        rw [hstep_pref, ite_eq_left hcond]
      have hrem_eq : remFaceSum i = remFaceSum (i + 1) := by
        rw [hrem_step, ite_eq_left hcond, Nat.zero_add]
      sep_run
      all_goals rw [hpref_eq]
    · obtain ⟨hMi_val, hMi_Fge, hMi_Fle, hMi_rem⟩ := hpref_spec i (by wr_omega)
      obtain ⟨hfi, happ_i, hfl_i⟩ := hMi_rem ⟨i, hi_lt⟩ le_rfl hcond
      have hfi' : x.cells[i].face < (refineOrdPrefix x.M x.cells x.center i).F := hfi
      have happ_i' : (refineOrdPrefix x.M x.cells x.center i).AppearsAround ⟨x.cells[i].face, hfi'⟩ x.cells[i].ports := happ_i
      have hci_nd : x.cells[i].ports.Nodup := (hord ⟨i, hi_lt⟩ hcond).1
      have hci_le3 : x.cells[i].ports.length ≤ 3 := (hord ⟨i, hi_lt⟩ hcond).2.1
      have hci_f0 : x.cells[i].face < x.M.F := (hord ⟨i, hi_lt⟩ hcond).2.2.choose
      sep_step; sep_step; sep_step; sep_step; sep_step
      sep_step from (⟨refineOrdPrefix x.M x.cells x.center i, x.cap, x.cells[i]⟩ : RectRefineCellInput)
      have hblock_merge : Assn.block pTmp (3 * i) * Assn.block (pTmp + 3 * i) 3 =
          Assn.block pTmp (3 * (i + 1)) := by
        rw [show 3 * (i + 1) = 3 * i + 3 by wr_omega, Assn.block_add]
      sep_apply hblock_merge
      have hL_cell : (if h : x.cells[i].face < (refineOrdPrefix x.M x.cells x.center i).F then
          (refineOrdPrefix x.M x.cells x.center i).faceLength ⟨x.cells[i].face, h⟩ else 0) =
          x.M.faceLength ⟨x.cells[i].face, hci_f0⟩ := by
        rw [dite_eq_left hfi']; exact hfl_i
      have hpref_eq : refineOrdPrefix x.M x.cells x.center (i + 1) =
          refineCellDet (refineOrdPrefix x.M x.cells x.center i) x.cells[i] := by
        rw [hstep_pref, ite_eq_right hcond]
      sep_run
      all_goals first
        | exact ⟨hfi', happ_i'⟩
        | (rw [hL_cell, hrem_step, ite_eq_right hcond, dite_eq_left hci_f0]
           dsimp only [rectRefineCellCost, rectScanCellCost]; wr_omega)
  · have hfin_eq : refineOrdPrefix x.M x.cells x.center x.cells.length =
        refineOrdCellsDet x.M x.cells x.center := by
      unfold refineOrdPrefix refineOrdCellsDet
      rw [List.take_of_length_le (by simp)]
    obtain ⟨_, _, hFle, _⟩ := hpref_spec x.cells.length le_rfl
    have hfree0' : Assn.free (pTmp + 3 * x.cells.length) (3 * (x.cells.length - x.cells.length)) = 1 := by
      simp [Assn.free]
    sep_apply hfree0'
    sep_run
    rw [← hfin_eq]; exact hFle
  · dsimp only [rectRefineOrdCellsCost]; wr_omega

end MinorDecomp

module

public import MinorDecomp.Society.CompactAlgoMath
public import MinorDecomp.Society.LiftAlgoSpec
public import MinorDecomp.Wram.Induced
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Shared `EdgeAssembly` construction and `LiftInputData` array builders for Lemma 8.1 (`Cylinder`)

Both lifting calls inside **Lemma 8.1 (`Cylinder`, Section 8)** of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* — lifting a
depth-`d` cylindrical rendition from the clique torso `T` to the relabeled reduced graph `J_σ`
(`s = 3`), and then from `J` to the relabeled input `G_π` (`s = 6 * u + 15`) — share the exact same
geometric shape: a graph `G` whose base set `R` has already been relabeled to `Finset.range nR`, its
induced base graph `C_R = Wram.inducedGraph G (cylPrefixMarks nR G.n)`, its off-`R` components
`Wram.IsCompOff G (Finset.range nR) numC L N`, and a replacement graph
`J = compactGraph C_R numC N id H_rep`.

This file provides:
1. **`edgeAssemblies_of_compactGraph`**: builds `EdgeAssembly G C_R (Finset.range nR) ports P_G`
   and `EdgeAssembly J C_R (Finset.range nR) ports P_J` together with `terminalFolio` equality,
   `IsCompactPiece`, and `LiftInputData.ArraysValid` for the flat arrays `cylPortsList`,
   `cylOwnerVG`, `cylOwnerVJ`, `cylOwnerEG`, `cylOwnerEJ`, `cylBaseJtoG`.
2. Five verified linear-time word-RAM array builders (`cylMarkPrefix`, `cylEmitPortsList`,
   `cylEmitOwnerVG`, `cylEmitOwnerEG`, `cylFillVal`) used by both `CylCompactLift` and
   `CylTorsoBuild`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## Pure definitions of prefix marks and flat `LiftInputData` arrays -/

/-- Mark array of length `n` marking `{0, …, nR - 1}` with `1` and `{nR, …, n - 1}` with `0`. -/
def cylPrefixMarks (nR n : ℕ) : List ℕ :=
  List.replicate nR 1 ++ List.replicate (n - nR) 0

/-- Terminal lists `N 0, …, N (numC - 1)` for `LiftInputData.portsList`. -/
def cylPortsList (numC : ℕ) (N : ℕ → List ℕ) : List (List ℕ) :=
  (List.range numC).map N

/-- Vertex ownership array for `G`: `0` on `R = {0..nR-1}`, `L[v] + 1` on private vertices. -/
def cylOwnerVG (L : List ℕ) (numC : ℕ) : List ℕ :=
  L.map fun lv => if lv < numC then lv + 1 else 0

/-- Edge ownership array for `G`: `0` on base edges in `C_R`, `edgeOwner + 1` on piece edges. -/
def cylOwnerEG (G : Graph) (L : List ℕ) (numC : ℕ) : List ℕ :=
  (List.range G.m).map fun j =>
    let o := edgeOwner G L numC j
    if o < numC then o + 1 else 0

/-- Vertex ownership array for `J = compactGraph C_R numC N id H_rep`. -/
def cylOwnerVJ (baseN numC : ℕ) (N : ℕ → List ℕ) (H_rep : ℕ → Graph) : List ℕ :=
  List.replicate baseN 0 ++
    (List.range numC).flatMap fun c => List.replicate ((H_rep c).n - (N c).length) (c + 1)

/-- Edge ownership array for `J = compactGraph C_R numC N id H_rep`. -/
def cylOwnerEJ (baseM numC : ℕ) (H_rep : ℕ → Graph) : List ℕ :=
  List.replicate baseM 0 ++
    (List.range numC).flatMap fun c => List.replicate (H_rep c).m (c + 1)

/-- Base-edge back-map for `J`: `origE` on `0 .. C_R.m - 1`, padded with `0` to `J.m`. -/
def cylBaseJtoG (origE : List ℕ) (jM : ℕ) : List ℕ :=
  Wram.padList jM origE

/-- Cumulative edge offset in `J` before component `c`'s replacement edges. -/
def cylEdgeOff (C_R : Graph) (H_rep : ℕ → Graph) : ℕ → ℕ
  | 0 => C_R.m
  | c + 1 => cylEdgeOff C_R H_rep c + (H_rep c).m

theorem length_cylPrefixMarks {nR n : ℕ} (h : nR ≤ n) :
    (cylPrefixMarks nR n).length = n := by
  simp [cylPrefixMarks]; wr_omega

theorem markPred_cylPrefixMarks {nR n v : ℕ} (h : nR ≤ n) :
    Wram.markPred (cylPrefixMarks nR n) v = decide (v < nR) := by
  unfold Wram.markPred cylPrefixMarks
  by_cases hv : v < nR
  · simp only [hv, decide_true]
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by simp [hv]),
      List.getElem_replicate]
    decide
  · simp only [hv, decide_false]
    by_cases hvn : v < n
    · rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega),
        List.getElem_replicate]
      decide
    · rw [List.getD_eq_default _ _ (by simp; wr_omega)]
      decide

theorem markSet_cylPrefixMarks {nR n : ℕ} (h : nR ≤ n) :
    Wram.markSet (cylPrefixMarks nR n) = (Finset.range nR : Set ℕ) := by
  ext v
  simp only [Wram.markSet, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range,
    length_cylPrefixMarks h]
  have hpred := markPred_cylPrefixMarks (v := v) h
  unfold Wram.markPred at hpred
  constructor
  · rintro ⟨_, hne⟩
    have ht : decide (v < nR) = true := hpred ▸ decide_eq_true hne
    exact of_decide_eq_true ht
  · intro hv
    refine ⟨lt_of_lt_of_le hv h, ?_⟩
    have ht : decide ((cylPrefixMarks nR n).getD v 0 ≠ 0) = true := hpred.trans (decide_eq_true hv)
    exact of_decide_eq_true ht

theorem subNewId_cylPrefixMarks {nR n v : ℕ} (h : nR ≤ n) (hv : v ≤ nR) :
    Wram.subNewId (Wram.markPred (cylPrefixMarks nR n)) v = v := by
  unfold Wram.subNewId
  have hfilt : (List.range v).filter (Wram.markPred (cylPrefixMarks nR n)) = List.range v := by
    rw [List.filter_eq_self]
    intro x hx
    rw [markPred_cylPrefixMarks h, decide_eq_true_eq]
    have := List.mem_range.mp hx
    wr_omega
  rw [hfilt, List.length_range]

theorem inducedOrigV_cylPrefixMarks {G : Graph} {nR : ℕ} (h : nR ≤ G.n) :
    Wram.inducedOrigV G (cylPrefixMarks nR G.n) = List.range nR := by
  unfold Wram.inducedOrigV Wram.subOrigV
  have hsplit : List.range G.n = List.range nR ++ (List.range G.n).drop nR := by
    conv_lhs => rw [← List.take_append_drop nR (List.range G.n)]
    rw [List.take_range, min_eq_left h]
  rw [hsplit, List.filter_append]
  have h1 : (List.range nR).filter (Wram.markPred (cylPrefixMarks nR G.n)) = List.range nR := by
    rw [List.filter_eq_self]
    intro x hx; rw [markPred_cylPrefixMarks h, decide_eq_true_eq]; exact List.mem_range.mp hx
  have h2 : ((List.range G.n).drop nR).filter (Wram.markPred (cylPrefixMarks nR G.n)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop, List.getElem_range, markPred_cylPrefixMarks h, decide_eq_true_eq]
    wr_omega
  rw [h1, h2, List.append_nil]

theorem inducedGraph_cylPrefixMarks_n {G : Graph} {nR : ℕ} (h : nR ≤ G.n) :
    (Wram.inducedGraph G (cylPrefixMarks nR G.n)).n = nR := by
  change (Wram.inducedOrigV G (cylPrefixMarks nR G.n)).length = nR
  rw [inducedOrigV_cylPrefixMarks h, List.length_range]

theorem inducedGraph_cylPrefixMarks_edges {G : Graph} {nR : ℕ} (h : nR ≤ G.n) :
    (Wram.inducedGraph G (cylPrefixMarks nR G.n)).edges =
      (Wram.inducedOrigE G (cylPrefixMarks nR G.n)).map fun j => G.edges.getD j (0, 0) := by
  unfold Wram.inducedGraph Wram.subGraph Wram.subEdges Wram.inducedOrigE
  refine List.map_congr_left fun j hj => ?_
  have hj' := (Wram.mem_subOrigE_iff.mp hj).2
  simp only [Wram.inducedEdgePred, Bool.and_eq_true, markPred_cylPrefixMarks h, decide_eq_true_eq] at hj'
  dsimp only
  rw [subNewId_cylPrefixMarks h (le_of_lt hj'.1), subNewId_cylPrefixMarks h (le_of_lt hj'.2)]

theorem length_cylPortsList_enc (numC : ℕ) (N : ℕ → List ℕ) :
    (encLists (cylPortsList numC N)).length = 1 + numC + start N numC := by
  unfold encLists cylPortsList
  have haux : ∀ k : ℕ, (((List.range k).map N).flatMap encList).length = k + start N k := by
    intro k; induction k with
    | zero => simp [start]
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
        List.flatMap_singleton, List.length_append, ih, encList, List.length_cons, start_succ]
      wr_omega
  rw [List.length_cons, haux numC]; wr_omega

theorem length_cylOwnerVJ (baseN numC : ℕ) (N : ℕ → List ℕ) (H_rep : ℕ → Graph) :
    (cylOwnerVJ baseN numC N H_rep).length = privOff H_rep N baseN numC := by
  unfold cylOwnerVJ
  rw [List.length_append, List.length_replicate]
  have haux : ∀ r : ℕ,
      baseN + ((List.range r).flatMap fun c => List.replicate ((H_rep c).n - (N c).length) (c + 1)).length =
        privOff H_rep N baseN r := by
    intro r; induction r with
    | zero => simp [privOff]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        List.length_replicate, privOff]; wr_omega
  exact haux numC

theorem cylEdgeOff_eq_length (C_R : Graph) (N : ℕ → List ℕ) (embR : ℕ → ℕ) (H_rep : ℕ → Graph)
    (r : ℕ) :
    (compactEdgesPrefix C_R N embR H_rep r).length = cylEdgeOff C_R H_rep r := by
  induction r with
  | zero => simp [compactEdgesPrefix, cylEdgeOff, Graph.m]
  | succ k ih =>
    rw [compactEdgesPrefix_succ, List.length_append, ih, cylEdgeOff, mapRepEdges, List.length_map]
    rfl

theorem cylEdgeOff_mono (C_R : Graph) (H_rep : ℕ → Graph) {a b : ℕ} (h : a ≤ b) :
    cylEdgeOff C_R H_rep a ≤ cylEdgeOff C_R H_rep b := by
  induction b with
  | zero =>
    have ha : a = 0 := by wr_omega
    rw [ha]
  | succ k ih =>
    by_cases hak : a ≤ k
    · exact le_trans (ih hak) (by simp [cylEdgeOff])
    · have ha : a = k + 1 := by wr_omega
      rw [ha]

theorem length_cylOwnerEJ (C_R : Graph) (numC : ℕ) (H_rep : ℕ → Graph) :
    (cylOwnerEJ C_R.m numC H_rep).length = cylEdgeOff C_R H_rep numC := by
  unfold cylOwnerEJ
  rw [List.length_append, List.length_replicate]
  have haux : ∀ r : ℕ,
      C_R.m + ((List.range r).flatMap fun c => List.replicate (H_rep c).m (c + 1)).length =
        cylEdgeOff C_R H_rep r := by
    intro r; induction r with
    | zero => simp [cylEdgeOff]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        List.length_replicate, cylEdgeOff]; wr_omega
  exact haux numC

end

/-! ## Pure theorem `edgeAssemblies_of_compactGraph` -/

private lemma compactEdgesPrefix_getElem_base {C_R : Graph} {N : ℕ → List ℕ} {embR : ℕ → ℕ}
    {H_rep : ℕ → Graph} {numC b : ℕ} (hb : b < C_R.m) :
    (compactEdgesPrefix C_R N embR H_rep numC)[b]'(by
      rw [cylEdgeOff_eq_length]; exact lt_of_lt_of_le hb (cylEdgeOff_mono C_R H_rep (Nat.zero_le _))) =
      C_R.edges[b]'hb := by
  unfold compactEdgesPrefix
  exact List.getElem_append_left hb

private lemma compactEdgesPrefix_getElem_piece {C_R : Graph} {N : ℕ → List ℕ} {embR : ℕ → ℕ}
    {H_rep : ℕ → Graph} {numC c f : ℕ} (hc : c < numC) (hf : f < (H_rep c).m) :
    (compactEdgesPrefix C_R N embR H_rep numC)[cylEdgeOff C_R H_rep c + f]'(by
      rw [cylEdgeOff_eq_length]
      have h1 : cylEdgeOff C_R H_rep c + f < cylEdgeOff C_R H_rep (c + 1) := by
        simp [cylEdgeOff]; wr_omega
      exact lt_of_lt_of_le h1 (cylEdgeOff_mono C_R H_rep (Nat.succ_le_of_lt hc))) =
      (mapRepVert N embR c (privOff H_rep N C_R.n c) ((H_rep c).edges[f]'hf).1,
       mapRepVert N embR c (privOff H_rep N C_R.n c) ((H_rep c).edges[f]'hf).2) := by
  have hprefix : ∀ r (hr : c < r),
      (compactEdgesPrefix C_R N embR H_rep r)[cylEdgeOff C_R H_rep c + f]'(by
        rw [cylEdgeOff_eq_length]
        have h1 : cylEdgeOff C_R H_rep c + f < cylEdgeOff C_R H_rep (c + 1) := by
          simp only [cylEdgeOff]; exact Nat.add_lt_add_left hf _
        exact lt_of_lt_of_le h1 (cylEdgeOff_mono C_R H_rep (Nat.succ_le_of_lt hr))) =
      (mapRepVert N embR c (privOff H_rep N C_R.n c) ((H_rep c).edges[f]'hf).1,
       mapRepVert N embR c (privOff H_rep N C_R.n c) ((H_rep c).edges[f]'hf).2) := by
    intro r hr
    induction r with
    | zero => wr_omega
    | succ k ih =>
      simp only [compactEdgesPrefix_succ]
      by_cases hck : c < k
      · rw [List.getElem_append_left (by
          rw [cylEdgeOff_eq_length]
          exact lt_of_lt_of_le (by simp [cylEdgeOff]; wr_omega) (cylEdgeOff_mono C_R H_rep (Nat.succ_le_of_lt hck)))]
        exact ih hck
      · have hceq : c = k := by wr_omega
        subst hceq
        have hlen := cylEdgeOff_eq_length C_R N embR H_rep c
        rw [List.getElem_append_right (by wr_omega)]
        simp only [mapRepEdges, List.getElem_map]
        have hsub : cylEdgeOff C_R H_rep c + f - (compactEdgesPrefix C_R N embR H_rep c).length = f := by wr_omega
        simp only [hsub]
        rfl
  exact hprefix numC hc

private lemma cylOwnerVJ_getD_base {baseN numC : ℕ} {N : ℕ → List ℕ} {H_rep : ℕ → Graph}
    {v : ℕ} (hv : v < baseN) :
    (cylOwnerVJ baseN numC N H_rep).getD v 0 = 0 := by
  unfold cylOwnerVJ
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by simp [hv]),
    List.getElem_replicate]

private lemma cylOwnerVJ_getD_piece {baseN numC : ℕ} {N : ℕ → List ℕ} {H_rep : ℕ → Graph}
    {c k : ℕ} (hc : c < numC) (hk : k < (H_rep c).n - (N c).length) :
    (cylOwnerVJ baseN numC N H_rep).getD (privOff H_rep N baseN c + k) 0 = c + 1 := by
  have haux : ∀ r, c < r →
      (cylOwnerVJ baseN r N H_rep).getD (privOff H_rep N baseN c + k) 0 = c + 1 := by
    intro r hr
    induction r with
    | zero => wr_omega
    | succ m ih =>
      have hstep : cylOwnerVJ baseN (m + 1) N H_rep =
          cylOwnerVJ baseN m N H_rep ++ List.replicate ((H_rep m).n - (N m).length) (m + 1) := by
        unfold cylOwnerVJ
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      rw [hstep]
      by_cases hcm : c < m
      · have hlt : privOff H_rep N baseN c + k < (cylOwnerVJ baseN m N H_rep).length := by
          rw [length_cylOwnerVJ]
          exact lt_of_lt_of_le (by simp [privOff]; wr_omega) (privOff_mono H_rep N baseN (Nat.succ_le_of_lt hcm))
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hlt,
          ← List.getD_eq_getElem _ _ hlt]
        exact ih hcm
      · have hceq : c = m := by wr_omega
        subst hceq
        have hlen := length_cylOwnerVJ baseN c N H_rep
        rw [List.getD_eq_getElem _ _ (by simp [hlen]; wr_omega), List.getElem_append_right (by wr_omega),
          List.getElem_replicate]
  exact haux numC hc

private lemma cylOwnerEJ_getD_base {C_R : Graph} {numC : ℕ} {H_rep : ℕ → Graph}
    {e : ℕ} (he : e < C_R.m) :
    (cylOwnerEJ C_R.m numC H_rep).getD e 0 = 0 := by
  unfold cylOwnerEJ
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left (by simp [he]),
    List.getElem_replicate]

private lemma cylOwnerEJ_getD_piece {C_R : Graph} {numC : ℕ} {H_rep : ℕ → Graph}
    {c f : ℕ} (hc : c < numC) (hf : f < (H_rep c).m) :
    (cylOwnerEJ C_R.m numC H_rep).getD (cylEdgeOff C_R H_rep c + f) 0 = c + 1 := by
  have haux : ∀ r, c < r →
      (cylOwnerEJ C_R.m r H_rep).getD (cylEdgeOff C_R H_rep c + f) 0 = c + 1 := by
    intro r hr
    induction r with
    | zero => wr_omega
    | succ m ih =>
      have hstep : cylOwnerEJ C_R.m (m + 1) H_rep =
          cylOwnerEJ C_R.m m H_rep ++ List.replicate (H_rep m).m (m + 1) := by
        unfold cylOwnerEJ
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      rw [hstep]
      by_cases hcm : c < m
      · have hlt : cylEdgeOff C_R H_rep c + f < (cylOwnerEJ C_R.m m H_rep).length := by
          rw [length_cylOwnerEJ]
          exact lt_of_lt_of_le (by simp [cylEdgeOff]; wr_omega) (cylEdgeOff_mono C_R H_rep (Nat.succ_le_of_lt hcm))
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hlt,
          ← List.getD_eq_getElem _ _ hlt]
        exact ih hcm
      · have hceq : c = m := by wr_omega
        subst hceq
        have hlen := length_cylOwnerEJ C_R c H_rep
        rw [List.getD_eq_getElem _ _ (by simp [hlen]; wr_omega), List.getElem_append_right (by wr_omega),
          List.getElem_replicate]
  exact haux numC hc

public section

/-- Given a valid graph `G` with base vertex set `R = Finset.range nR` (`nR ≤ G.n`), its off-`R`
components `Wram.IsCompOff G (Finset.range nR) numC L N`, and replacement graphs `H_rep` satisfying
the Lemma 8.4/8.7 piece guarantees, construct both `EdgeAssembly G C_R (Finset.range nR) ports P_G`
and `EdgeAssembly J C_R (Finset.range nR) ports P_J` for `J = compactGraph C_R numC N id H_rep`,
together with `terminalFolio` equality, `IsCompactPiece`, and `LiftInputData.ArraysValid` for the
concrete flat word-RAM arrays. -/
theorem edgeAssemblies_of_compactGraph
    {G : Graph} (hG : G.IsValid) {nR numC : ℕ} (hnR : nR ≤ G.n)
    {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G (Finset.range nR : Set ℕ) numC L N)
    {H_rep : ℕ → Graph}
    (hH_simple : ∀ c < numC, (H_rep c).IsSimple)
    (hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n)
    (hH_tf : ∀ c < numC,
      terminalFolio (H_rep c) (Finset.range (N c).length) =
        terminalFolio (bucketPieceGraph G L N numC c) (Finset.range (N c).length))
    (hH_shape : ∀ c < numC,
      IsPortClique (H_rep c) (N c).length ∨ HasFullPrivateComp (H_rep c) (N c).length) :
    let M_R := cylPrefixMarks nR G.n
    let C_R := Wram.inducedGraph G M_R
    let origE := Wram.inducedOrigE G M_R
    let J := compactGraph C_R numC N id H_rep
    let R : Finset ℕ := Finset.range nR
    J.IsValid ∧ C_R.n = nR ∧
    ∃ (ports : Fin numC → Finset ℕ)
      (P_G P_J : ∀ i : Fin numC, Piece (ports i))
      (A_G : EdgeAssembly G C_R R ports P_G)
      (A_J : EdgeAssembly J C_R R ports P_J),
      (∀ i, ports i = (N i.1).toFinset) ∧
      (∀ i, (P_G i).terminalFolio = (P_J i).terminalFolio) ∧
      (∀ i, (P_J i).IsCompactPiece) ∧
      (∀ Ω s d R_J,
        (LiftInputData.mk G J C_R Ω R numC s d ports (cylPortsList numC N) P_G P_J A_G A_J
          (cylOwnerVG L numC) (cylOwnerVJ C_R.n numC N H_rep)
          (cylOwnerEG G L numC) (cylOwnerEJ C_R.m numC H_rep)
          (cylBaseJtoG origE J.m) R_J).ArraysValid) := by
  classical
  intro M_R C_R origE J R
  have hCR_n : C_R.n = nR := inducedGraph_cylPrefixMarks_n hnR
  have hCR_edges : C_R.edges = origE.map fun j => G.edges.getD j (0, 0) :=
    inducedGraph_cylPrefixMarks_edges hnR
  have hCR_m : C_R.m = origE.length := by simp [Graph.m, hCR_edges]
  have hCR_valid : C_R.IsValid := Wram.inducedGraph_isValid hG M_R
  have ⟨hL_len, hnumC_le, hLX, hLnotX, hLreach, hLsurj, _, hN⟩ := hComp
  let ports (c : Fin numC) : Finset ℕ := (N c.1).toFinset
  have hports_sub : ∀ c : Fin numC, ports c ⊆ R := fun c p hp =>
    ((hN c.1 c.2).2 p).mp (List.mem_toFinset.mp hp) |>.2.1
  have hports_card : ∀ c : Fin numC, (ports c).card = (N c.1).length := fun c =>
    List.toFinset_card_of_nodup (hN c.1 c.2).1
  let Vc (c : Fin numC) : List ℕ := pieceVerts L G.n numC c.1
  have hNV_disj : ∀ c : Fin numC, List.Disjoint (N c.1) (Vc c) := by
    intro c v hvN hvV
    have hvR : v ∈ (R : Set ℕ) := ((hN c.1 c.2).2 v).mp hvN |>.2.1
    have hV := (mem_pieceVerts_iff L G.n numC c.2).mp hvV
    rw [hLX v hV.1 hvR] at hV; wr_omega
  have hNV_nd : ∀ c : Fin numC, (N c.1 ++ Vc c).Nodup := fun c =>
    List.nodup_append.mpr ⟨(hN c.1 c.2).1, pieceVerts_nodup L G.n numC c.2,
      fun a ha b hb hEq => hNV_disj c (hEq ▸ ha) hb⟩
  let P_G (c : Fin numC) : Piece (ports c) :=
    { graph := bucketPieceGraph G L N numC c.1
      portVert := fun p => (N c.1 ++ Vc c).idxOf p
      valid := by rw [bucketPieceGraph_eq_compPieceGraph hG hComp c.2]; exact compPieceGraph_isValid
      portVert_lt := fun p hp =>
        List.idxOf_lt_length_of_mem (List.mem_append_left _ (List.mem_toFinset.mp hp))
      portVert_inj := fun p₁ hp₁ p₂ hp₂ hEq => by
        have h1 : p₁ ∈ N c.1 ++ Vc c := List.mem_append_left _ (List.mem_toFinset.mp hp₁)
        have h2 : p₂ ∈ N c.1 ++ Vc c := List.mem_append_left _ (List.mem_toFinset.mp hp₂)
        have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h1)
        have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h2)
        rw [← g1, ← g2]; simp [hEq] }
  have hPG_pv_lt : ∀ c : Fin numC, ∀ p ∈ ports c, (P_G c).portVert p < (N c.1).length := fun c p hp => by
    have hpN : p ∈ N c.1 := List.mem_toFinset.mp hp
    change (N c.1 ++ Vc c).idxOf p < (N c.1).length
    rw [List.idxOf_append_of_mem hpN]
    exact List.idxOf_lt_length_of_mem hpN
  have hPG_idx : ∀ c : Fin numC, ∀ i < (N c.1).length,
      (N c.1).getD i 0 ∈ ports c ∧ (P_G c).portVert ((N c.1).getD i 0) = i := fun c i hi => by
    have hiNV : i < (N c.1 ++ Vc c).length := by simp; wr_omega
    have hget : (N c.1).getD i 0 = (N c.1 ++ Vc c)[i]'hiNV := by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]
    refine ⟨List.mem_toFinset.mpr (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi), ?_⟩
    change (N c.1 ++ Vc c).idxOf ((N c.1).getD i 0) = i
    rw [hget]
    exact List.Nodup.idxOf_getElem (hNV_nd c) i hiNV
  let P_J (c : Fin numC) : Piece (ports c) :=
    { graph := H_rep c.1
      portVert := (P_G c).portVert
      valid := (hH_simple c.1 c.2).1
      portVert_lt := fun p hp => lt_of_lt_of_le (hPG_pv_lt c p hp) (hH_ge c.1 c.2)
      portVert_inj := (P_G c).portVert_inj }
  -- Helper lemmas for `origE` and `pieceEdgeIds` partitioning `Fin G.m`.
  have horigE_mem_iff : ∀ j : ℕ, j ∈ origE ↔ j < G.m ∧
      (G.edges.getD j (0, 0)).1 < nR ∧ (G.edges.getD j (0, 0)).2 < nR := fun j => by
    simp only [origE, M_R, Wram.inducedOrigE, Wram.inducedEdgePred, Wram.mem_subOrigE_iff,
      Bool.and_eq_true, markPred_cylPrefixMarks hnR, decide_eq_true_eq]
  have horigE_nd : origE.Nodup := Wram.subOrigE_nodup G _
  have horigE_lt : ∀ b : Fin C_R.m, origE[b.1]'(hCR_m ▸ b.2) < G.m := fun b =>
    (horigE_mem_iff _).mp (List.getElem_mem _) |>.1
  have hpieceE_lt : ∀ (c : Fin numC) (f : Fin (P_G c).graph.m),
      (pieceEdgeIds G L numC c.1)[f.1]'(by simpa [P_G, bucketPieceGraph, Graph.m] using f.2) < G.m := fun c f => by
    wr_set j := (pieceEdgeIds G L numC c.1)[f.1]'(by simpa [P_G, bucketPieceGraph, Graph.m] using f.2)
    have hmem : j ∈ pieceEdgeIds G L numC c.1 := List.getElem_mem _
    rw [pieceEdgeIds_eq_filter G L numC c.2, List.mem_filter, List.mem_range] at hmem
    exact hmem.1
  have hpieceE_owner : ∀ (c : Fin numC) (f : Fin (P_G c).graph.m),
      edgeOwner G L numC ((pieceEdgeIds G L numC c.1)[f.1]'(by simpa [P_G, bucketPieceGraph, Graph.m] using f.2)) = c.1 := fun c f => by
    wr_set j := (pieceEdgeIds G L numC c.1)[f.1]'(by simpa [P_G, bucketPieceGraph, Graph.m] using f.2)
    have hmem : j ∈ pieceEdgeIds G L numC c.1 := List.getElem_mem _
    rw [pieceEdgeIds_eq_filter G L numC c.2, List.mem_filter, decide_eq_true_eq] at hmem
    exact hmem.2
  have howner_base_iff : ∀ j < G.m, edgeOwner G L numC j = numC ↔ j ∈ origE := fun j hj => by
    have hlt := hG (G.edges[j]'hj) (List.getElem_mem hj)
    have hge1 : (G.edges.getD j (0, 0)).1 < G.n := by rw [List.getD_eq_getElem _ _ hj]; exact hlt.1
    have hge2 : (G.edges.getD j (0, 0)).2 < G.n := by rw [List.getD_eq_getElem _ _ hj]; exact hlt.2
    rw [horigE_mem_iff]
    unfold edgeOwner; dsimp only
    constructor
    · intro ho
      refine ⟨hj, ?_, ?_⟩
      · by_contra h1
        have hnotR : (G.edges.getD j (0, 0)).1 ∉ (R : Set ℕ) := by
          simp only [R, Finset.mem_coe, Finset.mem_range]; exact h1
        have hL1 : L.getD (G.edges.getD j (0, 0)).1 0 < numC := hLnotX _ hge1 hnotR
        simp only [hL1, ↓reduceIte] at ho; wr_omega
      · by_contra h2
        have hnotR : (G.edges.getD j (0, 0)).2 ∉ (R : Set ℕ) := by
          simp only [R, Finset.mem_coe, Finset.mem_range]; exact h2
        have hL2 : L.getD (G.edges.getD j (0, 0)).2 0 < numC := hLnotX _ hge2 hnotR
        by_cases h1 : L.getD (G.edges.getD j (0, 0)).1 0 < numC
        · simp only [h1, ↓reduceIte] at ho; wr_omega
        · simp only [h1, ↓reduceIte, hL2] at ho; wr_omega
    · rintro ⟨_, h1, h2⟩
      have hL1 : L.getD (G.edges.getD j (0, 0)).1 0 = G.n :=
        hLX _ hge1 (by simp only [Finset.mem_coe, Finset.mem_range]; exact h1)
      have hL2 : L.getD (G.edges.getD j (0, 0)).2 0 = G.n :=
        hLX _ hge2 (by simp only [Finset.mem_coe, Finset.mem_range]; exact h2)
      have hng : ¬ G.n < numC := by wr_omega
      rw [hL1, hL2]; simp [hng]
  have howner_le : ∀ j < G.m, edgeOwner G L numC j ≤ numC := fun j _ => by
    unfold edgeOwner; dsimp only; split_ifs <;> wr_omega
  -- Construct `A_G : EdgeAssembly G C_R R ports P_G`.
  let A_G : EdgeAssembly G C_R R ports P_G :=
    { base_edges_in_R := fun e he => by
        have h := hCR_valid e he; rw [hCR_n] at h
        exact ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2⟩
      R_lt := fun v hv => lt_of_lt_of_le (Finset.mem_range.mp hv) hnR
      ports_subset := hports_sub
      emb := fun c v => (N c.1 ++ Vc c).getD v 0
      emb_lt := fun c v hv => by
        have hv' : v < (N c.1 ++ Vc c).length := hv
        rw [List.getD_eq_getElem _ _ hv']
        rcases List.mem_append.mp (List.getElem_mem hv') with h1 | h2
        · exact (((hN c.1 c.2).2 _).mp h1).1
        · exact ((mem_pieceVerts_iff L G.n numC c.2).mp h2).1
      emb_inj := fun c u hu v hv hEq => by
        have hu' : u < (N c.1 ++ Vc c).length := hu
        have hv' : v < (N c.1 ++ Vc c).length := hv
        dsimp only at hEq
        rw [List.getD_eq_getElem _ _ hu', List.getD_eq_getElem _ _ hv'] at hEq
        exact (List.Nodup.getElem_inj_iff (hNV_nd c)).mp hEq
      emb_port := fun c p hp =>
        getD_idxOf_of_mem (List.mem_append_left _ (List.mem_toFinset.mp hp))
      emb_mem_R := fun c v hv => by
        have hv' : v < (N c.1 ++ Vc c).length := hv
        rw [List.getD_eq_getElem _ _ hv']
        constructor
        · intro hvR
          rcases List.mem_append.mp (List.getElem_mem hv') with h1 | h2
          · exact ⟨_, List.mem_toFinset.mpr h1, List.Nodup.idxOf_getElem (hNV_nd c) v hv'⟩
          · have hV := (mem_pieceVerts_iff L G.n numC c.2).mp h2
            rw [hLX _ hV.1 (Finset.mem_coe.mpr hvR)] at hV; wr_omega
        · rintro ⟨p, hp, rfl⟩
          have hp_mem : p ∈ N c.1 ++ Vc c := List.mem_append_left _ (List.mem_toFinset.mp hp)
          change (N c.1 ++ Vc c)[(N c.1 ++ Vc c).idxOf p]'hv' ∈ R
          rw [List.getElem_idxOf]; exact hports_sub c hp
      private_disjoint := fun c₁ c₂ hne u hu v hv hEq => by
        by_contra hnotR
        have hu' : u < (N c₁.1 ++ Vc c₁).length := hu
        have hv' : v < (N c₂.1 ++ Vc c₂).length := hv
        rw [List.getD_eq_getElem _ _ hu', List.getD_eq_getElem _ _ hv'] at hEq
        rw [List.getD_eq_getElem _ _ hu'] at hnotR
        rcases List.mem_append.mp (List.getElem_mem hu') with h1 | h2
        · exact hnotR (hports_sub c₁ (List.mem_toFinset.mpr h1))
        · rcases List.mem_append.mp (List.getElem_mem hv') with h3 | h4
          · exact hnotR (hEq ▸ hports_sub c₂ (List.mem_toFinset.mpr h3))
          · have hL1 := ((mem_pieceVerts_iff L G.n numC c₁.2).mp h2).2
            have hL2 := ((mem_pieceVerts_iff L G.n numC c₂.2).mp h4).2
            rw [hEq] at hL1
            exact hne (Fin.ext (hL1.symm.trans hL2))
      vert_cover := fun w hw => by
        by_cases hwR : w ∈ R
        · exact Or.inl hwR
        · right
          have hLw : L.getD w 0 < numC := hLnotX w hw (fun h => hwR (Finset.mem_coe.mp h))
          let c : Fin numC := ⟨L.getD w 0, hLw⟩
          have hwV : w ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLw).mpr ⟨hw, rfl⟩
          have hw_mem : w ∈ N c.1 ++ Vc c := List.mem_append_right _ hwV
          exact ⟨c, (N c.1 ++ Vc c).idxOf w, List.idxOf_lt_length_of_mem hw_mem,
            getD_idxOf_of_mem hw_mem⟩
      baseEdge := fun b => ⟨origE[b.1]'(hCR_m ▸ b.2), horigE_lt b⟩
      pieceEdge := fun c f =>
        ⟨(pieceEdgeIds G L numC c.1)[f.1]'(by simpa [P_G, bucketPieceGraph, Graph.m] using f.2),
         hpieceE_lt c f⟩
      baseEdge_eq := fun b => by
        simp only [Graph.edge]
        have heq : C_R.edges[b.1]'b.2 = G.edges.getD (origE[b.1]'(hCR_m ▸ b.2)) (0, 0) := by
          simp only [hCR_edges, List.getElem_map]
        rw [heq, List.getD_eq_getElem _ _ (horigE_lt b)]
      pieceEdge_eq := fun c f => by
        wr_set j := (pieceEdgeIds G L numC c.1)[f.1]'(by simpa [P_G, bucketPieceGraph, Graph.m] using f.2)
        have hj_lt : j < G.m := hpieceE_lt c f
        have hown : edgeOwner G L numC j = c.1 := hpieceE_owner c f
        have hmem_e := (edgeOwner_eq_iff hG hComp c.2 hj_lt).mp hown
        have hmem1 : (G.edges.getD j (0, 0)).1 ∈ N c.1 ++ Vc c := by
          rcases hmem_e with ⟨h1, _⟩ | ⟨_, h1⟩
          · exact List.mem_append_right _ h1
          · exact h1
        have hmem2 : (G.edges.getD j (0, 0)).2 ∈ N c.1 ++ Vc c := by
          rcases hmem_e with ⟨_, h2⟩ | ⟨h2, _⟩
          · exact h2
          · exact List.mem_append_right _ h2
        have hpe : (P_G c).graph.edge f =
            ((N c.1 ++ Vc c).idxOf (G.edges.getD j (0, 0)).1,
             (N c.1 ++ Vc c).idxOf (G.edges.getD j (0, 0)).2) := by
          simp only [Graph.edge, P_G, bucketPieceGraph, List.getElem_map, Vc, j]
        rw [hpe, getD_idxOf_of_mem hmem1, getD_idxOf_of_mem hmem2]
        simp only [Graph.edge]
        exact (List.getD_eq_getElem G.edges (0, 0) hj_lt).symm
      baseEdge_inj := fun b₁ b₂ hEq => by
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        exact Fin.ext ((List.Nodup.getElem_inj_iff horigE_nd).mp hval)
      pieceEdge_inj := fun c f₁ f₂ hEq => by
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        have hnd : (pieceEdgeIds G L numC c.1).Nodup := by
          rw [pieceEdgeIds_eq_filter G L numC c.2]
          exact List.Nodup.filter _ List.nodup_range
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
      base_piece_disjoint := fun b c f hEq => by
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        have hmem : origE[b.1]'(hCR_m ▸ b.2) ∈ origE := List.getElem_mem _
        have ho1 := (howner_base_iff _ (horigE_lt b)).mpr hmem
        have ho2 := hpieceE_owner c f
        rw [hval] at ho1; wr_omega
      piece_edge_disjoint := fun c₁ c₂ hne f₁ f₂ hEq => by
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        have ho1 := hpieceE_owner c₁ f₁
        have ho2 := hpieceE_owner c₂ f₂
        rw [hval] at ho1
        exact hne (Fin.ext (ho1.symm.trans ho2))
      edge_cover := fun e => by
        by_cases he : edgeOwner G L numC e.1 < numC
        · right
          let c : Fin numC := ⟨edgeOwner G L numC e.1, he⟩
          have hmem : e.1 ∈ pieceEdgeIds G L numC c.1 := by
            rw [pieceEdgeIds_eq_filter G L numC c.2, List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨e.2, rfl⟩
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
          exact ⟨c, ⟨i, by simpa [P_G, bucketPieceGraph, Graph.m] using hi⟩, Fin.ext hget⟩
        · left
          have ho : edgeOwner G L numC e.1 = numC := by have := howner_le e.1 e.2; wr_omega
          have hmem : e.1 ∈ origE := (howner_base_iff e.1 e.2).mp ho
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
          exact ⟨⟨i, hCR_m ▸ hi⟩, Fin.ext hget⟩ }
  -- Prove `J.IsValid` and construct `A_J : EdgeAssembly J C_R R ports P_J`.
  have hemb_lt_J : ∀ (c : Fin numC) (v : ℕ), v < (H_rep c.1).n →
      mapRepVert N id c.1 (privOff H_rep N C_R.n c.1) v < J.n := fun c v hv => by
    unfold mapRepVert
    split_ifs with hlt
    · have hp : (N c.1).getD v 0 ∈ ports c := (hPG_idx c v hlt).1
      have hR : (N c.1).getD v 0 < C_R.n := by rw [hCR_n]; exact Finset.mem_range.mp (hports_sub c hp)
      exact lt_of_lt_of_le hR (base_le_privOff H_rep N C_R.n numC)
    · have h1 : privOff H_rep N C_R.n c.1 + (v - (N c.1).length) < privOff H_rep N C_R.n (c.1 + 1) := by
        simp only [privOff]; wr_omega
      exact lt_of_lt_of_le h1 (privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt c.2))
  have hJ_valid : J.IsValid := fun e he => by
    simp only [J, compactGraph, compactEdgesPrefix, List.mem_append, List.mem_flatMap,
      List.mem_range] at he
    rcases he with heCR | ⟨c, hc, heH⟩
    · have hlt := hCR_valid e heCR
      exact ⟨lt_of_lt_of_le hlt.1 (base_le_privOff H_rep N C_R.n numC),
        lt_of_lt_of_le hlt.2 (base_le_privOff H_rep N C_R.n numC)⟩
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp heH
      have hlt := (hH_simple c hc).1 e₀ he₀
      exact ⟨hemb_lt_J ⟨c, hc⟩ e₀.1 hlt.1, hemb_lt_J ⟨c, hc⟩ e₀.2 hlt.2⟩
  have hJm_eq : J.m = cylEdgeOff C_R H_rep numC := cylEdgeOff_eq_length C_R N id H_rep numC
  let A_J : EdgeAssembly J C_R R ports P_J :=
    { base_edges_in_R := A_G.base_edges_in_R
      R_lt := fun v hv => lt_of_lt_of_le (hCR_n.symm ▸ Finset.mem_range.mp hv) (base_le_privOff H_rep N C_R.n numC)
      ports_subset := hports_sub
      emb := fun c v => mapRepVert N id c.1 (privOff H_rep N C_R.n c.1) v
      emb_lt := hemb_lt_J
      emb_inj := fun c u hu v hv hEq => by
        dsimp only [mapRepVert] at hEq
        split_ifs at hEq with hu_lt hv_lt hv_lt
        · have h1 := (hPG_idx c u hu_lt).2
          have h2 := (hPG_idx c v hv_lt).2
          simp only [id_eq] at hEq; rw [hEq] at h1; exact h1.symm.trans h2
        · have h1 : (N c.1).getD u 0 < C_R.n := by
            rw [hCR_n]; exact Finset.mem_range.mp (hports_sub c (hPG_idx c u hu_lt).1)
          have h2 := base_le_privOff H_rep N C_R.n c.1
          simp only [id_eq] at hEq; wr_omega
        · have h1 : (N c.1).getD v 0 < C_R.n := by
            rw [hCR_n]; exact Finset.mem_range.mp (hports_sub c (hPG_idx c v hv_lt).1)
          have h2 := base_le_privOff H_rep N C_R.n c.1
          simp only [id_eq] at hEq; wr_omega
        · wr_omega
      emb_port := fun c p hp => by
        have hlt : (P_J c).portVert p < (N c.1).length := hPG_pv_lt c p hp
        dsimp only [mapRepVert]
        simp only [hlt, ↓reduceIte, id_eq]
        have hpN : p ∈ N c.1 := List.mem_toFinset.mp hp
        have hidx : (P_J c).portVert p = (N c.1).idxOf p := by
          change (N c.1 ++ Vc c).idxOf p = (N c.1).idxOf p
          exact List.idxOf_append_of_mem hpN
        rw [hidx]; exact getD_idxOf_of_mem hpN
      emb_mem_R := fun c v hv => by
        dsimp only [mapRepVert]
        simp only [R, Finset.mem_range, ← hCR_n]
        split_ifs with hv_lt
        · have hp := hPG_idx c v hv_lt
          refine ⟨fun _ => ⟨_, hp.1, hp.2⟩, fun _ => ?_⟩
          rw [hCR_n]; exact Finset.mem_range.mp (hports_sub c hp.1)
        · refine ⟨fun hlt => by have := base_le_privOff H_rep N C_R.n c.1; wr_omega, ?_⟩
          rintro ⟨p, hp, rfl⟩; exact absurd (hPG_pv_lt c p hp) hv_lt
      private_disjoint := fun c₁ c₂ hne u hu v hv hEq => by
        change u < (H_rep c₁.1).n at hu
        change v < (H_rep c₂.1).n at hv
        dsimp only [mapRepVert] at hEq ⊢
        simp only [R, Finset.mem_range, ← hCR_n]
        by_cases hu_lt : u < (N c₁.1).length <;> by_cases hv_lt : v < (N c₂.1).length
        · simp only [hu_lt, ↓reduceIte, id_eq]
          rw [hCR_n]; exact Finset.mem_range.mp (hports_sub c₁ (hPG_idx c₁ u hu_lt).1)
        · simp only [hu_lt, ↓reduceIte, id_eq]
          rw [hCR_n]; exact Finset.mem_range.mp (hports_sub c₁ (hPG_idx c₁ u hu_lt).1)
        · simp only [hu_lt, hv_lt, ↓reduceIte, id_eq] at hEq
          have h1 : (N c₂.1).getD v 0 < C_R.n := by
            rw [hCR_n]; exact Finset.mem_range.mp (hports_sub c₂ (hPG_idx c₂ v hv_lt).1)
          have h2 := base_le_privOff H_rep N C_R.n c₁.1; wr_omega
        · exfalso
          simp only [hu_lt, hv_lt, ↓reduceIte] at hEq
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · have h1 : privOff H_rep N C_R.n c₁.1 + (u - (N c₁.1).length) <
                privOff H_rep N C_R.n (c₁.1 + 1) := by simp only [privOff]; wr_omega
            have h2 := privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt hlt)
            rw [Nat.succ_eq_add_one] at h2; wr_omega
          · have h1 : privOff H_rep N C_R.n c₂.1 + (v - (N c₂.1).length) <
                privOff H_rep N C_R.n (c₂.1 + 1) := by simp only [privOff]; wr_omega
            have h2 := privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt hgt)
            rw [Nat.succ_eq_add_one] at h2; wr_omega
      vert_cover := fun w hw => by
        by_cases hwCR : w < C_R.n
        · exact Or.inl (Finset.mem_range.mpr (hCR_n ▸ hwCR))
        · right
          have hfind : ∀ m ≤ numC, C_R.n ≤ w → w < privOff H_rep N C_R.n m →
              ∃ c : Fin numC, privOff H_rep N C_R.n c.1 ≤ w ∧
                w < privOff H_rep N C_R.n (c.1 + 1) := by
            intro m hm hw_ge hw_lt
            induction m with
            | zero => simp [privOff] at hw_lt; wr_omega
            | succ r ih =>
              by_cases hwr : w < privOff H_rep N C_R.n r
              · exact ih (by wr_omega) hwr
              · exact ⟨⟨r, by wr_omega⟩, by dsimp only; wr_omega, by simpa using hw_lt⟩
          obtain ⟨c, hc_le, hc_lt⟩ := hfind numC le_rfl (by wr_omega) hw
          let v := (N c.1).length + (w - privOff H_rep N C_R.n c.1)
          have hv_lt : v < (H_rep c.1).n := by simp only [privOff] at hc_lt; wr_omega
          refine ⟨c, v, hv_lt, ?_⟩
          dsimp only [mapRepVert]
          have hnot : ¬ v < (N c.1).length := by wr_omega
          simp only [hnot, ↓reduceIte]; wr_omega
      baseEdge := fun b => ⟨b.1, by rw [hJm_eq]; exact lt_of_lt_of_le b.2 (cylEdgeOff_mono C_R H_rep (Nat.zero_le _))⟩
      pieceEdge := fun c f =>
        ⟨cylEdgeOff C_R H_rep c.1 + f.1, by
          rw [hJm_eq]
          have h1 : cylEdgeOff C_R H_rep c.1 + f.1 < cylEdgeOff C_R H_rep (c.1 + 1) := by
            simp only [cylEdgeOff]; exact Nat.add_lt_add_left f.2 _
          exact lt_of_lt_of_le h1 (cylEdgeOff_mono C_R H_rep (Nat.succ_le_of_lt c.2))⟩
      baseEdge_eq := fun b => by
        simp only [Graph.edge, J, compactGraph]
        exact compactEdgesPrefix_getElem_base b.2
      pieceEdge_eq := fun c f => by
        simp only [Graph.edge, J, compactGraph, P_J]
        exact compactEdgesPrefix_getElem_piece c.2 f.2
      baseEdge_inj := fun b₁ b₂ hEq => Fin.ext (by simpa using congrArg Fin.val hEq)
      pieceEdge_inj := fun c f₁ f₂ hEq => by
        have hval := congrArg Fin.val hEq; dsimp only at hval
        exact Fin.ext (by wr_omega)
      base_piece_disjoint := fun b c f hEq => by
        have hval := congrArg Fin.val hEq; dsimp only at hval
        have hge := cylEdgeOff_mono C_R H_rep (Nat.zero_le c.1)
        simp only [cylEdgeOff] at hge; wr_omega
      piece_edge_disjoint := fun c₁ c₂ hne f₁ f₂ hEq => by
        have hval := congrArg Fin.val hEq; dsimp only at hval
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have h1 : cylEdgeOff C_R H_rep c₁.1 + f₁.1 < cylEdgeOff C_R H_rep (c₁.1 + 1) := by
            simp [cylEdgeOff]; exact f₁.2
          have h2 := cylEdgeOff_mono C_R H_rep (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_eq_add_one] at h2; wr_omega
        · have h1 : cylEdgeOff C_R H_rep c₂.1 + f₂.1 < cylEdgeOff C_R H_rep (c₂.1 + 1) := by
            simp [cylEdgeOff]; exact f₂.2
          have h2 := cylEdgeOff_mono C_R H_rep (Nat.succ_le_of_lt hgt)
          rw [Nat.succ_eq_add_one] at h2; wr_omega
      edge_cover := fun e => by
        by_cases he : e.1 < C_R.m
        · exact Or.inl ⟨⟨e.1, he⟩, rfl⟩
        · right
          have hfind : ∀ m ≤ numC, C_R.m ≤ e.1 → e.1 < cylEdgeOff C_R H_rep m →
              ∃ c : Fin numC, cylEdgeOff C_R H_rep c.1 ≤ e.1 ∧
                e.1 < cylEdgeOff C_R H_rep (c.1 + 1) := by
            intro m hm hge hlt
            induction m with
            | zero => simp [cylEdgeOff] at hlt; wr_omega
            | succ r ih =>
              by_cases her : e.1 < cylEdgeOff C_R H_rep r
              · exact ih (by wr_omega) her
              · exact ⟨⟨r, by wr_omega⟩, by dsimp only; wr_omega, by simpa using hlt⟩
          obtain ⟨c, hc_le, hc_lt⟩ := hfind numC le_rfl (by wr_omega) (hJm_eq ▸ e.2)
          exact ⟨c, ⟨e.1 - cylEdgeOff C_R H_rep c.1, by
              change e.1 - cylEdgeOff C_R H_rep c.1 < (H_rep c.1).m
              simp only [cylEdgeOff] at hc_lt; wr_omega⟩,
            Fin.ext (by dsimp only; wr_omega)⟩ }
  -- Prove `(P_G c).terminalFolio = (P_J c).terminalFolio` and `(P_J c).IsCompactPiece`.
  have hrange_eq : ∀ c : Fin numC, (ports c).image (P_G c).portVert = Finset.range (N c.1).length := fun c => by
    ext i; simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hPG_pv_lt c p hp
    · intro hi; exact ⟨(N c.1).getD i 0, (hPG_idx c i hi).1, (hPG_idx c i hi).2⟩
  have hterm : ∀ c : Fin numC, (P_G c).terminalFolio = (P_J c).terminalFolio := fun c => by
    simp only [Piece.terminalFolio, terminalFolioVia_eq_iff]
    intro Rrow hRrow
    have htfc := (hH_tf c.1 c.2).symm
    rw [terminalFolio_eq_iff] at htfc
    let R' : Row (Finset.range (N c.1).length) :=
      { n := Rrow.n, graph := Rrow.graph
        label := fun u => (Rrow.label u).image (P_G c).portVert
        label_subset := fun u i hi => by
          rw [← hrange_eq c]
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_image.mpr ⟨p, Rrow.label_subset u hp, rfl⟩
        label_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]; intro i hiu hiv
          obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hiu
          obtain ⟨p₂, hp₂, hEq⟩ := Finset.mem_image.mp hiv
          have := (P_G c).portVert_inj (Rrow.label_subset v hp₂) (Rrow.label_subset u hp₁) hEq
          subst this; exact Finset.disjoint_left.mp (Rrow.label_disjoint u v huv) hp₁ hp₂ }
    have hR'_tp : R'.IsTerminalPartition :=
      ⟨hRrow.1, by have : R'.detail = Rrow.detail := by unfold Row.detail; congr 1; ext u; simp [R']
                   rw [this, hRrow.2]⟩
    have hmod_iff : ∀ G0 : Graph, (Rrow.map (P_G c).portVert (P_G c).portVert_inj).HasModel G0 ↔ R'.HasModel G0 := fun G0 => by
      constructor <;> rintro ⟨Mrow⟩
      · exact ⟨{
          branch := Mrow.branch, branch_subset := Mrow.branch_subset,
          branch_connected := Mrow.branch_connected, branch_disjoint := Mrow.branch_disjoint,
          branch_inter_names := fun u => (congrArg (Mrow.branch u ∩ ·) (hrange_eq c).symm).trans (Mrow.branch_inter_names u),
          has_join := Mrow.has_join }⟩
      · exact ⟨{
          branch := Mrow.branch, branch_subset := Mrow.branch_subset,
          branch_connected := Mrow.branch_connected, branch_disjoint := Mrow.branch_disjoint,
          branch_inter_names := fun u => (congrArg (Mrow.branch u ∩ ·) (hrange_eq c)).trans (Mrow.branch_inter_names u),
          has_join := Mrow.has_join }⟩
    change (Rrow.map (P_G c).portVert (P_G c).portVert_inj).HasModel (bucketPieceGraph G L N numC c.1) ↔
      (Rrow.map (P_G c).portVert (P_G c).portVert_inj).HasModel (H_rep c.1)
    rw [hmod_iff, hmod_iff]
    exact htfc R' hR'_tp
  have hcompact : ∀ c : Fin numC, (P_J c).IsCompactPiece := fun c => by
    rcases hH_shape c.1 c.2 with ⟨_, hHn, hclq⟩ | ⟨_, _, hconn, D, hDne, hDsub, hDconn, _, hDadj⟩
    · left
      refine ⟨fun v hv => ?_, fun u hu v hv hne => ?_⟩
      · have hv' : v < (N c.1).length := hHn ▸ hv
        exact ⟨(N c.1).getD v 0, (hPG_idx c v hv').1, (hPG_idx c v hv').2⟩
      · exact hclq _ (hPG_pv_lt c u hu) _ (hPG_pv_lt c v hv)
          (fun hEq => hne ((P_G c).portVert_inj hu hv hEq))
    · right
      refine ⟨hconn, D, fun w hw => ?_, hDconn, fun p hp => hDadj _ (hPG_pv_lt c p hp)⟩
      have hws := Finset.mem_sdiff.mp (hDsub hw)
      refine ⟨Finset.mem_range.mp hws.1, ?_⟩
      rintro ⟨p, hp, rfl⟩
      exact hws.2 (Finset.mem_range.mpr (hPG_pv_lt c p hp))
  refine ⟨hJ_valid, hCR_n, ports, P_G, P_J, A_G, A_J, fun _ => rfl, hterm, hcompact, ?_⟩
  -- Prove `ArraysValid`.
  intro Ω s d R_J
  refine ⟨by simp [cylPortsList], ?_, by simp [cylOwnerVG, hL_len], ?_,
    length_cylOwnerVJ C_R.n numC N H_rep, ?_, by simp [cylOwnerEG], ?_,
    by rw [length_cylOwnerEJ C_R numC H_rep, hJm_eq], ?_,
    Wram.length_padList (by rw [← hCR_m, hJm_eq]; exact cylEdgeOff_mono C_R H_rep (Nat.zero_le _)), ?_⟩
  · -- `portsList`
    intro i
    have hget : (cylPortsList numC N).getD i.1 [] = N i.1 := by
      rw [List.getD_eq_getElem _ _ (by simp [cylPortsList, i.2])]; simp [cylPortsList]
    rw [hget]; exact ⟨(hN i.1 i.2).1, rfl⟩
  · -- `ownerVG`
    intro v hv
    dsimp only at hv ⊢
    have hget : (cylOwnerVG L numC).getD v 0 = if L.getD v 0 < numC then L.getD v 0 + 1 else 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [cylOwnerVG, hL_len, hv]),
        List.getD_eq_getElem _ _ (by wr_omega)]
      simp [cylOwnerVG]
    rw [hget]
    constructor
    · constructor
      · intro h0; by_contra hvR
        have hlt := hLnotX v hv (fun h => hvR (Finset.mem_coe.mp h))
        simp only [hlt, ↓reduceIte] at h0; wr_omega
      · intro hvR
        rw [hLX v hv (Finset.mem_coe.mpr hvR)]
        have hng : ¬ G.n < numC := by wr_omega
        simp [hng]
    · intro i
      constructor
      · intro hi
        split_ifs at hi with hlt
        have hLv : L.getD v 0 = i.1 := by wr_omega
        have hvR : v ∉ R := fun h => by rw [hLX v hv (Finset.mem_coe.mpr h)] at hLv; wr_omega
        have hvV : v ∈ Vc i := (mem_pieceVerts_iff L G.n numC i.2).mpr ⟨hv, hLv⟩
        have hv_mem : v ∈ N i.1 ++ Vc i := List.mem_append_right _ hvV
        exact ⟨hvR, (N i.1 ++ Vc i).idxOf v, List.idxOf_lt_length_of_mem hv_mem,
          getD_idxOf_of_mem hv_mem⟩
      · rintro ⟨hvR, x, hx, hEq⟩
        have hx' : x < (N i.1 ++ Vc i).length := hx
        dsimp only [A_G] at hEq
        rw [List.getD_eq_getElem _ _ hx'] at hEq
        rcases List.mem_append.mp (List.getElem_mem hx') with h1 | h2
        · exfalso; exact hvR (hEq ▸ hports_sub i (List.mem_toFinset.mpr h1))
        · have hLv := ((mem_pieceVerts_iff L G.n numC i.2).mp h2).2
          rw [hEq] at hLv; rw [hLv]; simp [i.2]
  · -- `ownerVJ`
    intro v hv
    constructor
    · by_cases hvR : v < C_R.n
      · rw [cylOwnerVJ_getD_base hvR]; simp [R, ← hCR_n, hvR]
      · have hnotR : v ∉ R := by simp [R, ← hCR_n]; wr_omega
        obtain ⟨c, x, hx, hEq⟩ := (A_J.vert_cover v hv).resolve_left hnotR
        have hx_ge : ¬ x < (N c.1).length := fun hlt => by
          have : A_J.emb c x ∈ R := (A_J.emb_mem_R c x hx).mpr
            ⟨(N c.1).getD x 0, (hPG_idx c x hlt).1, (hPG_idx c x hlt).2⟩
          exact hnotR (hEq ▸ this)
        have hv_eq : v = privOff H_rep N C_R.n c.1 + (x - (N c.1).length) := by
          dsimp only [A_J, mapRepVert] at hEq; simp only [hx_ge, ↓reduceIte] at hEq; exact hEq.symm
        rw [hv_eq, cylOwnerVJ_getD_piece c.2 (by change x < (H_rep c.1).n at hx; wr_omega)]
        simp [hv_eq ▸ hnotR]
    · intro i
      constructor
      · intro hi
        by_cases hvR : v < C_R.n
        · rw [cylOwnerVJ_getD_base hvR] at hi; wr_omega
        · have hnotR : v ∉ R := by simp [R, ← hCR_n]; wr_omega
          obtain ⟨c, x, hx, hEq⟩ := (A_J.vert_cover v hv).resolve_left hnotR
          have hx_ge : ¬ x < (N c.1).length := fun hlt => by
            have : A_J.emb c x ∈ R := (A_J.emb_mem_R c x hx).mpr
              ⟨(N c.1).getD x 0, (hPG_idx c x hlt).1, (hPG_idx c x hlt).2⟩
            exact hnotR (hEq ▸ this)
          have hv_eq : v = privOff H_rep N C_R.n c.1 + (x - (N c.1).length) := by
            dsimp only [A_J, mapRepVert] at hEq; simp only [hx_ge, ↓reduceIte] at hEq; exact hEq.symm
          rw [hv_eq, cylOwnerVJ_getD_piece c.2 (by change x < (H_rep c.1).n at hx; wr_omega)] at hi
          have hci : c = i := Fin.ext (by wr_omega)
          subst hci; exact ⟨hnotR, x, hx, hEq⟩
      · rintro ⟨hvR, x, hx, hEq⟩
        have hx_ge : ¬ x < (N i.1).length := fun hlt => by
          have : A_J.emb i x ∈ R := (A_J.emb_mem_R i x hx).mpr
            ⟨(N i.1).getD x 0, (hPG_idx i x hlt).1, (hPG_idx i x hlt).2⟩
          exact hvR (hEq ▸ this)
        have hv_eq : v = privOff H_rep N C_R.n i.1 + (x - (N i.1).length) := by
          dsimp only [A_J, mapRepVert] at hEq; simp only [hx_ge, ↓reduceIte] at hEq; exact hEq.symm
        rw [hv_eq, cylOwnerVJ_getD_piece i.2 (by change x < (H_rep i.1).n at hx; wr_omega)]
  · -- `ownerEG`
    intro e
    dsimp only
    have hget : (cylOwnerEG G L numC).getD e.1 0 =
        if edgeOwner G L numC e.1 < numC then edgeOwner G L numC e.1 + 1 else 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [cylOwnerEG, e.2])]; simp [cylOwnerEG]
    rw [hget]
    constructor
    · constructor
      · intro h0
        by_cases hlt : edgeOwner G L numC e.1 < numC
        · simp only [hlt, ↓reduceIte] at h0; wr_omega
        · have ho : edgeOwner G L numC e.1 = numC := by have := howner_le e.1 e.2; wr_omega
          obtain ⟨i, hi, hget'⟩ := List.getElem_of_mem ((howner_base_iff e.1 e.2).mp ho)
          exact ⟨⟨i, hCR_m ▸ hi⟩, Fin.ext hget'⟩
      · rintro ⟨b, rfl⟩
        have hmem : origE[b.1]'(hCR_m ▸ b.2) ∈ origE := List.getElem_mem _
        have ho := (howner_base_iff _ (horigE_lt b)).mpr hmem
        change (if edgeOwner G L numC _ < numC then _ else 0) = 0
        rw [ho]; simp
    · intro i
      constructor
      · intro hi
        by_cases hlt : edgeOwner G L numC e.1 < numC
        · simp only [hlt, ↓reduceIte] at hi
          have ho : edgeOwner G L numC e.1 = i.1 := by wr_omega
          have hmem : e.1 ∈ pieceEdgeIds G L numC i.1 := by
            rw [pieceEdgeIds_eq_filter G L numC i.2, List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨e.2, ho⟩
          obtain ⟨k, hk, hget'⟩ := List.getElem_of_mem hmem
          exact ⟨⟨k, by simpa [P_G, bucketPieceGraph, Graph.m] using hk⟩, Fin.ext hget'⟩
        · simp only [hlt, ↓reduceIte] at hi; wr_omega
      · rintro ⟨f, rfl⟩
        have ho := hpieceE_owner i f
        change (if edgeOwner G L numC _ < numC then _ else 0) = i.1 + 1
        rw [ho]; simp [i.2]
  · -- `ownerEJ`
    intro e
    constructor
    · by_cases he : e.1 < C_R.m
      · rw [cylOwnerEJ_getD_base he]
        exact ⟨fun _ => ⟨⟨e.1, he⟩, rfl⟩, fun _ => rfl⟩
      · rcases A_J.edge_cover e with ⟨b, rfl⟩ | ⟨c, f, rfl⟩
        · exact absurd b.2 he
        · change (cylOwnerEJ C_R.m numC H_rep).getD (cylEdgeOff C_R H_rep c.1 + f.1) 0 = 0 ↔ _
          rw [cylOwnerEJ_getD_piece c.2 f.2]
          exact ⟨by wr_omega, fun ⟨b, hEq⟩ => absurd hEq (A_J.base_piece_disjoint b c f)⟩
    · intro i
      constructor
      · intro hi
        rcases A_J.edge_cover e with ⟨b, rfl⟩ | ⟨c, f, rfl⟩
        · change (cylOwnerEJ C_R.m numC H_rep).getD b.1 0 = i.1 + 1 at hi
          rw [cylOwnerEJ_getD_base b.2] at hi; wr_omega
        · change (cylOwnerEJ C_R.m numC H_rep).getD (cylEdgeOff C_R H_rep c.1 + f.1) 0 = i.1 + 1 at hi
          rw [cylOwnerEJ_getD_piece c.2 f.2] at hi
          have hci : c = i := Fin.ext (by wr_omega)
          subst hci; exact ⟨f, rfl⟩
      · rintro ⟨f, rfl⟩
        change (cylOwnerEJ C_R.m numC H_rep).getD (cylEdgeOff C_R H_rep i.1 + f.1) 0 = i.1 + 1
        rw [cylOwnerEJ_getD_piece i.2 f.2]
  · -- `baseJtoG`
    intro b
    change (Wram.padList J.m origE).getD b.1 0 = origE[b.1]'(hCR_m ▸ b.2)
    unfold Wram.padList
    have hb : b.1 < origE.length := hCR_m ▸ b.2
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hb]

end

@[expose] public section

/-! ## Word-RAM array builders for `LiftInputData` -/

private lemma padList_set_one {cap : ℕ} {xs : List ℕ} (h : xs.length < cap) (v : ℕ) :
    (Wram.padList cap xs).set xs.length v = Wram.padList cap (xs ++ [v]) := by
  unfold Wram.padList
  have h1 : ¬ xs.length < xs.length := Nat.lt_irrefl _
  rw [List.set_append, ite_eq_right_iff.mpr (fun hn => absurd hn h1), Nat.sub_self,
    show cap - xs.length = (cap - (xs.length + 1)) + 1 by wr_omega,
    List.replicate_succ, List.set_cons_zero, List.append_assoc]
  simp

private lemma edgeCells_getElem_even' {es : List (ℕ × ℕ)} {i : ℕ} (hi : i < es.length) :
    (edgeCells es)[i + i]'(by rw [length_edgeCells]; wr_omega) = (es[i]'hi).1 := by
  induction es generalizing i with
  | nil => simp at hi
  | cons p tl ih =>
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < tl.length := by simpa using hi
      have hidx : (k + 1) + (k + 1) = (k + k) + 2 := by wr_omega
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append, hidx,
        List.getElem_cons_succ]
      exact ih hk

private lemma edgeCells_getElem_odd' {es : List (ℕ × ℕ)} {i : ℕ} (hi : i < es.length) :
    (edgeCells es)[i + i + 1]'(by rw [length_edgeCells]; wr_omega) = (es[i]'hi).2 := by
  induction es generalizing i with
  | nil => simp at hi
  | cons p tl ih =>
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < tl.length := by simpa using hi
      have hidx : (k + 1) + (k + 1) + 1 = (k + k + 1) + 2 := by wr_omega
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append, hidx,
        List.getElem_cons_succ]
      exact ih hk

/-- Fill `dst[0..nR-1] := 1` and `dst[nR..n-1] := 0`, producing `cylPrefixMarks nR n`. -/
wram_def cylMarkPrefix (nR, n, dst) {
  for i in 0 .. nR {
    mem[dst + i] := 1
  }
  for i in nR .. n {
    mem[dst + i] := 0
  }
  return 0
}

def cylMarkPrefixSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (nR, n) args => ⨆ dst : ℕ,
    ⌜args = [nR, n, dst] ∧ nR ≤ n ∧ dst + n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.free dst n
  post := fun (nR, n) args v => ⨆ dst : ℕ,
    ⌜args = [nR, n, dst] ∧ v = 0⌝ *
    Assn.list dst (cylPrefixMarks nR n)

theorem cylMarkPrefix_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylMarkPrefix) :
    Meets w p f ((cylMarkPrefixSpec w).withCost fun x _ => 45 * x.2 + 50) := by
  sep_enter ⟨nR, n⟩ with hnR hdst hw1
  sep_apply (show Assn.free dst n =
      Assn.list dst (List.replicate nR 0) * Assn.list (dst + nR) (List.replicate (n - nR) 0) by
    have hsplit : n = nR + (n - nR) := by wr_omega
    conv_lhs => rw [hsplit]
    simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate])
  sep_for fun i =>
    ⟨[nR, n, dst, i], i ≤ nR, 20 * (nR - i) + 30 * (n - nR) + 30,
      [Assn.list dst (List.replicate i 1 ++ List.replicate (nR - i) 0),
       Assn.list (dst + nR) (List.replicate (n - nR) 0)]⟩
  · have hlen : (List.replicate i 1 ++ List.replicate (nR - i) 0).length = nR := by simp; wr_omega
    sep_run
    have hset : (List.replicate i 1 ++ List.replicate (nR - i) 0).set i 1 =
        List.replicate (i + 1) 1 ++ List.replicate (nR - (i + 1)) 0 := by
      have hne : ¬ i < (List.replicate i 1).length := by simp
      rw [List.set_append, ite_eq_right_iff.mpr (fun h => absurd h hne), List.length_replicate,
        Nat.sub_self, show nR - i = (nR - (i + 1)) + 1 by wr_omega, List.replicate_succ,
        List.set_cons_zero, List.replicate_succ', List.append_assoc]; rfl
    rw [hset]
  · simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_for fun i =>
      ⟨[nR, n, dst, i], nR ≤ i ∧ i ≤ n, 20 * (n - i) + 5,
        [Assn.list dst (List.replicate nR 1),
         Assn.list (dst + nR) (List.replicate (n - nR) 0)]⟩
    · have hlen : (List.replicate (n - nR) 0).length = n - nR := List.length_replicate
      have hidx : dst + i = (dst + nR) + (i - nR) := by wr_omega
      sep_step
    · sep_apply (show Assn.list dst (List.replicate nR 1) *
          Assn.list (dst + nR) (List.replicate (n - nR) 0) =
          Assn.list dst (cylPrefixMarks nR n) by
        unfold cylPrefixMarks
        rw [Assn.list_append, List.length_replicate])
      sep_run

/-- Fill `dst[lo..hi-1] := val` inside a buffer `xs` (length `L`, `hi ≤ L`). -/
wram_def cylFillVal (dst, lo, hi, val) {
  for i in lo .. hi {
    mem[dst + i] := val
  }
  return 0
}

/-- Pure model of `cylFillVal`: replace indices `[lo, hi)` of `xs` with `val`. -/
def fillRange (xs : List ℕ) (lo hi val : ℕ) : List ℕ :=
  (List.range xs.length).map fun i => if lo ≤ i ∧ i < hi then val else xs.getD i 0

theorem length_fillRange (xs : List ℕ) (lo hi val : ℕ) :
    (fillRange xs lo hi val).length = xs.length := by
  simp [fillRange]

theorem fillRange_self (xs : List ℕ) (lo val : ℕ) :
    fillRange xs lo lo val = xs := by
  refine List.ext_getElem (by simp [fillRange]) fun j hj _ => ?_
  simp only [fillRange, List.getElem_map, List.getElem_range]
  have hno : ¬ (lo ≤ j ∧ j < lo) := by wr_omega
  simp only [hno, ↓reduceIte]
  exact List.getD_eq_getElem xs 0 (by simpa [fillRange] using hj)

theorem fillRange_set {xs : List ℕ} {lo i val : ℕ} (hlo : lo ≤ i) (_hi : i < xs.length) :
    (fillRange xs lo i val).set i val = fillRange xs lo (i + 1) val := by
  refine List.ext_getElem (by simp [fillRange]) fun j hj _ => ?_
  have hj' : j < xs.length := by simpa [fillRange] using hj
  rw [List.getElem_set]
  simp only [fillRange, List.getElem_map, List.getElem_range]
  by_cases hij : i = j
  · subst hij; simp [hlo]
  · simp only [hij, ↓reduceIte]
    have hiff : (lo ≤ j ∧ j < i) ↔ (lo ≤ j ∧ j < i + 1) := by wr_omega
    simp [hiff]

theorem fillRange_padList_append {cap : ℕ} {pref : List ℕ} {k val : ℕ}
    (hle : pref.length + k ≤ cap) :
    fillRange (Wram.padList cap pref) pref.length (pref.length + k) val =
      Wram.padList cap (pref ++ List.replicate k val) := by
  have hlen1 : (Wram.padList cap pref).length = cap := Wram.length_padList (by wr_omega)
  have hlen2 : (Wram.padList cap (pref ++ List.replicate k val)).length = cap :=
    Wram.length_padList (by simp; wr_omega)
  refine List.ext_getElem (by rw [length_fillRange, hlen1, hlen2]) fun j hj _ => ?_
  have hjc : j < cap := by rw [length_fillRange, hlen1] at hj; exact hj
  simp only [fillRange, hlen1, List.getElem_map, List.getElem_range]
  by_cases h1 : j < pref.length
  · have hno : ¬ (pref.length ≤ j ∧ j < pref.length + k) := by wr_omega
    simp only [hno, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by rw [hlen1]; exact hjc)]
    simp only [Wram.padList, List.getElem_append_left h1,
      List.getElem_append_left (by simp; wr_omega : j < (pref ++ List.replicate k val).length)]
  · by_cases h2 : j < pref.length + k
    · have hyes : pref.length ≤ j ∧ j < pref.length + k := ⟨by wr_omega, h2⟩
      simp only [hyes, and_self, ↓reduceIte]
      simp only [Wram.padList,
        List.getElem_append_left (by simp; wr_omega : j < (pref ++ List.replicate k val).length),
        List.getElem_append_right (by wr_omega : pref.length ≤ j), List.getElem_replicate]
    · have hno : ¬ (pref.length ≤ j ∧ j < pref.length + k) := by wr_omega
      simp only [hno, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by rw [hlen1]; exact hjc)]
      simp only [Wram.padList, List.getElem_append_right (by wr_omega : pref.length ≤ j),
        List.getElem_append_right (by simp; wr_omega : (pref ++ List.replicate k val).length ≤ j),
        List.getElem_replicate]

def cylFillValSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (xs, lo, hi, val) args => ⨆ dst : ℕ,
    ⌜args = [dst, lo, hi, val] ∧ lo ≤ hi ∧ hi ≤ xs.length ∧
      dst + xs.length < 2 ^ w ∧ val < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list dst xs
  post := fun (xs, lo, hi, val) args v => ⨆ dst : ℕ,
    ⌜args = [dst, lo, hi, val] ∧ v = 0⌝ *
    Assn.list dst (fillRange xs lo hi val)

theorem cylFillVal_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylFillVal) :
    Meets w p f ((cylFillValSpec w).withCost fun x _ => 25 * (x.2.2.1 - x.2.1) + 20) := by
  sep_enter ⟨xs, lo, hi, val⟩ with hlo hhi hdst hval hw1
  sep_apply (congrArg (Assn.list dst) (fillRange_self xs lo val).symm)
  sep_for fun i =>
    ⟨[dst, lo, hi, val, i], lo ≤ i ∧ i ≤ hi, 15 * (hi - i) + 5,
      [Assn.list dst (fillRange xs lo i val)]⟩
  · have hlen := length_fillRange xs lo i val
    sep_run
    rw [fillRange_set hlo_1 (by wr_omega)]
  · sep_run

/-- Emit `cylOwnerVG L numC` into `dst` (length `n`). -/
wram_def cylEmitOwnerVG (lPtr, n, numC, dst) {
  for i in 0 .. n {
    lv := mem[lPtr + i]
    if lv < numC {
      mem[dst + i] := lv + 1
    } else {
      mem[dst + i] := 0
    }
    lv := 0
  }
  return 0
}

def cylEmitOwnerVGSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (L, numC) args => ⨆ (lPtr : ℕ) (dst : ℕ),
    ⌜args = [lPtr, L.length, numC, dst] ∧
      lPtr + L.length < 2 ^ w ∧ dst + L.length < 2 ^ w ∧ numC + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list lPtr L * Assn.free dst L.length
  post := fun (L, numC) args v => ⨆ (lPtr : ℕ) (dst : ℕ),
    ⌜args = [lPtr, L.length, numC, dst] ∧ v = 0⌝ *
    Assn.list lPtr L * Assn.list dst (cylOwnerVG L numC)

theorem cylEmitOwnerVG_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylEmitOwnerVG) :
    Meets w p f ((cylEmitOwnerVGSpec w).withCost fun x _ => 45 * x.1.length + 25) := by
  sep_enter ⟨L, numC⟩ with hlP hdst hnc hw1
  let pref (k : ℕ) : List ℕ := cylOwnerVG (L.take k) numC
  have h0 : Wram.padList L.length (pref 0) = List.replicate L.length 0 := by simp [pref, cylOwnerVG, Wram.padList]
  sep_apply (show Assn.free dst L.length = Assn.list dst (Wram.padList L.length (pref 0)) by rw [h0]; rfl)
  sep_for fun i =>
    ⟨[lPtr, L.length, numC, dst, i, 0], i ≤ L.length, 35 * (L.length - i) + 5,
      [Assn.list lPtr L, Assn.list dst (Wram.padList L.length (pref i))]⟩
  · have hplen : (pref i).length = i := by simp [pref, cylOwnerVG, List.length_take]; wr_omega
    have hpad : (Wram.padList L.length (pref i)).length = L.length := Wram.length_padList (by wr_omega)
    have hsucc : pref (i + 1) = pref i ++ [if L[i]'hhi < numC then L[i]'hhi + 1 else 0] := by
      simp only [pref, cylOwnerVG, List.take_succ_eq_append_getElem hhi, List.map_append,
        List.map_singleton]
    have hset_one : ∀ v, (Wram.padList L.length (pref i)).set i v =
        Wram.padList L.length (pref i ++ [v]) := fun v => by
      have h1 := padList_set_one (cap := L.length) (xs := pref i) (by wr_omega) v
      rwa [hplen] at h1
    sep_step -- lv := mem[lPtr + i]
    sep_step -- if lv < numC
    · sep_step; sep_run
    · sep_step; sep_run
      rw [hset_one, hsucc, ite_eq_right_iff.mpr (fun h => absurd h (by wr_omega))]
  · sep_run
    have hfin : Wram.padList L.length (pref L.length) = cylOwnerVG L numC := by
      simp [pref, cylOwnerVG, Wram.padList]
    rw [hfin]

/-- Emit `cylOwnerEG G L numC` into `dst` (length `G.m`). -/
wram_def cylEmitOwnerEG (ePtr, m, lPtr, numC, dst) {
  for j in 0 .. m {
    u := mem[ePtr + j + j]
    v := mem[ePtr + j + j + 1]
    lu := mem[lPtr + u]
    lv := mem[lPtr + v]
    if lu < numC {
      mem[dst + j] := lu + 1
    } else {
      if lv < numC {
        mem[dst + j] := lv + 1
      } else {
        mem[dst + j] := 0
      }
    }
    u := 0
    v := 0
    lu := 0
    lv := 0
  }
  return 0
}

def cylEmitOwnerEGSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, L, numC) args => ⨆ (ePtr : ℕ) (lPtr : ℕ) (dst : ℕ),
    ⌜args = [ePtr, G.m, lPtr, numC, dst] ∧ G.IsValid ∧ L.length = G.n ∧
      ePtr + G.m + G.m < 2 ^ w ∧ lPtr + G.n < 2 ^ w ∧ dst + G.m < 2 ^ w ∧
      numC + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ePtr (edgeCells G.edges) * Assn.list lPtr L * Assn.free dst G.m
  post := fun (G, L, numC) args v => ⨆ (ePtr : ℕ) (lPtr : ℕ) (dst : ℕ),
    ⌜args = [ePtr, G.m, lPtr, numC, dst] ∧ v = 0⌝ *
    Assn.list ePtr (edgeCells G.edges) * Assn.list lPtr L *
    Assn.list dst (cylOwnerEG G L numC)

theorem cylEmitOwnerEG_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylEmitOwnerEG) :
    Meets w p f ((cylEmitOwnerEGSpec w).withCost fun x _ => 85 * x.1.m + 25) := by
  sep_enter ⟨G, L, numC⟩ with hG hLlen heP hlP hdst hnc hw1
  let pref (k : ℕ) : List ℕ :=
    (List.range k).map fun j => let o := edgeOwner G L numC j; if o < numC then o + 1 else 0
  have h0 : Wram.padList G.m (pref 0) = List.replicate G.m 0 := by simp [pref, Wram.padList]
  sep_apply (show Assn.free dst G.m = Assn.list dst (Wram.padList G.m (pref 0)) by rw [h0]; rfl)
  sep_for fun j =>
    ⟨[ePtr, G.m, lPtr, numC, dst, j, 0, 0, 0, 0], j ≤ G.m, 75 * (G.m - j) + 5,
      [Assn.list ePtr (edgeCells G.edges), Assn.list lPtr L,
       Assn.list dst (Wram.padList G.m (pref j))]⟩
  · have hplen : (pref j).length = j := by simp [pref]
    have hpad : (Wram.padList G.m (pref j)).length = G.m := Wram.length_padList (by wr_omega)
    have hec_len : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have hj_m : j < G.edges.length := hhi
    have he_lt := hG _ (List.getElem_mem hj_m)
    have hge1 : (edgeCells G.edges)[j + j]'(by rw [hec_len]; wr_omega) = (G.edges[j]'hj_m).1 :=
      edgeCells_getElem_even' hj_m
    have hge2 : (edgeCells G.edges)[j + j + 1]'(by rw [hec_len]; wr_omega) = (G.edges[j]'hj_m).2 :=
      edgeCells_getElem_odd' hj_m
    have hsucc : pref (j + 1) = pref j ++ [let o := edgeOwner G L numC j; if o < numC then o + 1 else 0] := by
      simp [pref, List.range_succ]
    have hown_eq : edgeOwner G L numC j =
        if L[(G.edges[j]'hj_m).1]'(by wr_omega) < numC then L[(G.edges[j]'hj_m).1]'(by wr_omega)
        else if L[(G.edges[j]'hj_m).2]'(by wr_omega) < numC then L[(G.edges[j]'hj_m).2]'(by wr_omega)
        else numC := by
      unfold edgeOwner; dsimp only
      rw [List.getD_eq_getElem G.edges (0, 0) hj_m,
        List.getD_eq_getElem L 0 (by wr_omega), List.getD_eq_getElem L 0 (by wr_omega)]
    have hset_one : ∀ val, (Wram.padList G.m (pref j)).set j val =
        Wram.padList G.m (pref j ++ [val]) := fun val => by
      have h1 := padList_set_one (cap := G.m) (xs := pref j) (by wr_omega) val
      rwa [hplen] at h1
    sep_step -- u
    sep_step -- v
    rw [hge1] at hu; subst hu
    rw [hge2] at hv; subst hv
    sep_step -- lu
    sep_step -- lv
    subst lu; subst lv
    sep_step -- if lu < numC
    · sep_step; sep_run
    · sep_step -- if lv < numC
      · sep_step; sep_run
        have h1 : ¬ L[(G.edges[j]'hj_m).1]'(by wr_omega) < numC := by wr_omega
        rw [hset_one, hsucc, hown_eq]
        simp only [h1, hcond_1, ↓reduceIte]
      · sep_step; sep_run
        have h1 : ¬ L[(G.edges[j]'hj_m).1]'(by wr_omega) < numC := by wr_omega
        have h2 : ¬ L[(G.edges[j]'hj_m).2]'(by wr_omega) < numC := by wr_omega
        rw [hset_one, hsucc, hown_eq]
        simp only [h1, h2, Nat.lt_irrefl, ↓reduceIte]
  · sep_run
    have hfin : Wram.padList G.m (pref G.m) = cylOwnerEG G L numC := by
      simp [pref, cylOwnerEG, Wram.padList]
    rw [hfin]

/-- Emit `encLists (cylPortsList numC N)` from `Assn.adj noff nlist numC N` into `dst` (pre-allocated
to `1 + numC + start N numC` words), returning `1 + numC + start N numC`. -/
wram_def cylEmitPortsList (noff, nlist, numC, dst) {
  mem[dst] := numC
  pos := 1
  c := 0
  while c < numC {
    s := mem[noff + c]
    e := mem[noff + c + 1]
    len := e - s
    mem[dst + pos] := len
    pos := pos + 1
    j := 0
    while j < len {
      mem[dst + pos] := mem[nlist + s + j]
      pos := pos + 1
      j := j + 1
    }
    c := c + 1
  }
  return pos
}

def cylEmitPortsListSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ)) where
  pre := fun (numC, N) args => ⨆ (noff : ℕ) (nlist : ℕ) (dst : ℕ),
    let tot := 1 + numC + start N numC
    ⌜args = [noff, nlist, numC, dst] ∧
      noff + numC + 1 < 2 ^ w ∧ nlist + start N numC < 2 ^ w ∧
      dst + tot < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj noff nlist numC N * Assn.free dst tot
  post := fun (numC, N) args v => ⨆ (noff : ℕ) (nlist : ℕ) (dst : ℕ),
    ⌜args = [noff, nlist, numC, dst] ∧ v = 1 + numC + start N numC⌝ *
    Assn.adj noff nlist numC N * Assn.list dst (encLists (cylPortsList numC N))

theorem cylEmitPortsList_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cylEmitPortsList) :
    Meets w p f ((cylEmitPortsListSpec w).withCost fun x _ => 100 * x.1 + 45 * start x.2 x.1 + 60) := by
  sep_enter ⟨numC, N⟩ with hno hnl hdst hw1
  wr_set tot := 1 + numC + start N numC
  rw [← adj_eq]
  have hoff_len : (offsets numC N).length = numC + 1 := length_offsets numC N
  have htar_len : (targets numC N).length = start N numC := length_targets numC N
  let prefC (c : ℕ) : List ℕ := numC :: ((List.range c).map N).flatMap encList
  have hprefC_len : ∀ c, (prefC c).length = 1 + c + start N c := fun c => by
    have haux : ∀ k : ℕ, (((List.range k).map N).flatMap encList).length = k + start N k := by
      intro k; induction k with
      | zero => simp [start]
      | succ r ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatMap_append,
          List.flatMap_singleton, List.length_append, ih, encList, List.length_cons, start_succ]
        wr_omega
    simp [prefC, haux c]; wr_omega
  sep_step -- mem[dst] := numC
  sep_step -- pos := 1
  sep_step -- c := 0
  have hinit : (List.replicate tot 0).set 0 numC = Wram.padList tot (prefC 0) := by
    have h1 := padList_set_one (cap := tot) (xs := []) (by simp [tot]) numC
    simpa [prefC, Wram.padList] using h1
  sep_apply (show Assn.list dst ((List.replicate tot 0).set 0 numC) =
      Assn.list dst (Wram.padList tot (prefC 0)) by rw [hinit])
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[noff, nlist, numC, dst, 1 + st.1 + start N st.1, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      st.1 ≤ numC,
      90 * (numC - st.1) + 40 * (start N numC - start N st.1) + 30,
      [Assn.list noff (offsets numC N),
       Assn.list nlist (targets numC N),
       Assn.list dst (Wram.padList tot (prefC st.1))]⟩ : SInv))
    (fun st => numC - st.1) from (0, 0, 0, 0, 0) with ⟨c, s0, e0, l0, j0⟩
  · have hc : c < numC := by wr_omega
    have hsc_le : start N c + (N c).length = start N (c + 1) := (start_succ N c).symm
    have hsc1_le : start N (c + 1) ≤ start N numC := start_mono N (Nat.succ_le_of_lt hc)
    have hoff_c : (offsets numC N)[c]'(by rw [hoff_len]; wr_omega) = start N c := by
      rw [← List.getD_eq_getElem _ 0 (by rw [hoff_len]; wr_omega)]; exact offsets_getD (G := N) (by wr_omega)
    have hoff_c1 : (offsets numC N)[c + 1]'(by rw [hoff_len]; wr_omega) = start N (c + 1) := by
      rw [← List.getD_eq_getElem _ 0 (by rw [hoff_len]; wr_omega)]; exact offsets_getD (G := N) (by wr_omega)
    have hpad_len : (Wram.padList tot (prefC c)).length = tot :=
      Wram.length_padList (by rw [hprefC_len]; wr_omega)
    sep_step -- s := mem[noff + c]
    sep_step -- e := mem[noff + c + 1]
    rw [hoff_c] at hs; subst hs
    rw [hoff_c1] at he; subst he
    sep_step -- len := e - s
    have hlen_eq : len = (N c).length := by wr_omega
    subst hlen_eq
    sep_step -- mem[dst + pos] := len
    sep_step -- pos := pos + 1
    sep_step -- j := 0
    have hset_len : (Wram.padList tot (prefC c)).set (1 + c + start N c) (N c).length =
        Wram.padList tot (prefC c ++ [(N c).length]) := by
      have h1 := padList_set_one (cap := tot) (xs := prefC c) (by rw [hprefC_len]; wr_omega) (N c).length
      rwa [hprefC_len] at h1
    sep_apply (show Assn.list dst ((Wram.padList tot (prefC c)).set (1 + c + start N c) (N c).length) =
        Assn.list dst (Wram.padList tot (prefC c ++ [(N c).length] ++ (N c).take 0)) by
      rw [hset_len]; simp)
    sep_while (fun j =>
      (⟨[noff, nlist, numC, dst, 1 + c + start N c + 1 + j, c, start N c, start N (c + 1), (N c).length, j],
        j ≤ (N c).length,
        90 * (numC - (c + 1)) + 40 * (start N numC - start N (c + 1)) + 30 * ((N c).length - j) + 50,
        [Assn.list noff (offsets numC N),
         Assn.list nlist (targets numC N),
         Assn.list dst (Wram.padList tot (prefC c ++ [(N c).length] ++ (N c).take j))]⟩ : SInv))
      (fun j => (N c).length - j) from 0 with j
    · have hj : j < (N c).length := by wr_omega
      have hcur_len : (prefC c ++ [(N c).length] ++ (N c).take j).length = 1 + c + start N c + 1 + j := by
        simp [hprefC_len, List.length_take]; wr_omega
      have hpad_j : (Wram.padList tot (prefC c ++ [(N c).length] ++ (N c).take j)).length = tot :=
        Wram.length_padList (by wr_omega)
      have htar_j : (targets numC N)[start N c + j]'(by rw [htar_len]; wr_omega) = (N c)[j]'hj := by
        rw [← List.getD_eq_getElem _ 0 (by rw [htar_len]; wr_omega), targets_getD hc hj,
          List.getD_eq_getElem _ 0 hj]
      sep_step -- mem[dst + pos] := mem[nlist + s + j]
      have hset_j : (Wram.padList tot (prefC c ++ [(N c).length] ++ (N c).take j)).set
            (1 + c + start N c + 1 + j) ((targets numC N)[start N c + j]'(by rw [htar_len]; wr_omega)) =
          Wram.padList tot (prefC c ++ [(N c).length] ++ (N c).take (j + 1)) := by
        have h1 := padList_set_one (cap := tot)
          (xs := prefC c ++ [(N c).length] ++ (N c).take j) (by wr_omega) ((N c)[j]'hj)
        rw [hcur_len] at h1
        rw [htar_j, h1, List.take_succ_eq_append_getElem hj, List.append_assoc]
      sep_apply (congrArg (Assn.list dst) hset_j)
      sep_run
    · have hj_eq : j = (N c).length := by wr_omega
      subst j
      have hdone : prefC c ++ [(N c).length] ++ (N c).take (N c).length = prefC (c + 1) := by
        rw [List.take_length]
        simp [prefC, encList, List.range_succ, List.map_append, List.flatMap_append]
      sep_apply (show Assn.list dst (Wram.padList tot (prefC c ++ [(N c).length] ++ (N c).take (N c).length)) =
          Assn.list dst (Wram.padList tot (prefC (c + 1))) by rw [hdone])
      sep_run
  · have hc_eq : c = numC := by wr_omega
    subst c
    have hfin : Wram.padList tot (prefC numC) = encLists (cylPortsList numC N) := by
      have hlen : (prefC numC).length = tot := hprefC_len numC
      unfold Wram.padList
      rw [hlen, Nat.sub_self, List.replicate_zero, List.append_nil]
      simp [prefC, encLists, cylPortsList]
    sep_apply (show Assn.list dst (Wram.padList tot (prefC numC)) =
        Assn.list dst (encLists (cylPortsList numC N)) by rw [hfin])
    sep_apply (adj_eq noff nlist numC N)
    sep_run

end

end MinorDecomp

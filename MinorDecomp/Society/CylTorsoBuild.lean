module

public import MinorDecomp.Society.CylCompactLift
public import MinorDecomp.Society.CylMath2
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Clique-torso construction, `LiftInputData` arrays, and loop padding for Lemma 8.1 (`Cylinder`)

In the non-rural (`flag = 0`) branch of **Lemma 8.1 (`Cylinder`)** of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026), `Disk` returns a 4-linked bag `B` of the reduced society `(J, Ω')`.
After relabeling `J → J_σ` so that `B` becomes `Finset.range nB`, every off-`B` component has at
most `3` terminals in `B`, so replacing each component by its terminal clique yields the clique
torso `T` of `J_σ` on `Finset.range nB` (`T.adj = J_σ.torso (Finset.range nB)`, `T.n = nB`,
`T.m ≤ J_σ.m + 3 * J_σ.n`).

This file provides:
1. Pure mathematics (`torso_adj_eq_compactGraph`, `cylTorso_props_of_compOff`) proving that
   `compactGraph C_B numC N id (fun c => portCliqueGraph (N c).length)` has `adj = J_σ.torso (Finset.range nB)`,
   together with `EdgeAssembly`, `terminalFolio` equality, `IsCompactPiece 3`, and
   `LiftInputData.ArraysValid` for lifting a rendition from `T` back to `J_σ` at `s = 3`.
2. Linear-time word-RAM procedures `cylTorsoOneStep`, `cylTorsoLoop`, `cylTorsoPhase2`, and
   `cylTorsoBuild` (reusing `cylCompactPhase1`, `emitSmallClique`, `cylFillVal`, and
   `cylCompactEmitLift`).
3. Linear-time word-RAM procedure `cylEmitPadSociety` emitting `(Society.mk (padLoops T Ω_T pad) Ω_T).encode`
   for `FindRim` so that `minSz ≤ (padLoops T Ω_T pad).size`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## Section 1: Pure mathematics for the 4-linked clique torso -/

/-- Terminal-clique replacement graph for component `c` of a 4-linked bag. -/
def torsoRep (N : ℕ → List ℕ) (c : ℕ) : Graph :=
  portCliqueGraph (N c).length

theorem torso_privOff_eq (N : ℕ → List ℕ) (base c : ℕ) :
    privOff (torsoRep N) N base c = base := by
  induction c with
  | zero => rfl
  | succ k ih =>
    simp only [privOff, torsoRep, portCliqueGraph, Nat.sub_self, Nat.add_zero, ih]

theorem torso_compactGraph_n (C_B : Graph) (numC : ℕ) (N : ℕ → List ℕ) :
    (compactGraph C_B numC N id (torsoRep N)).n = C_B.n :=
  torso_privOff_eq N C_B.n numC

theorem portCliqueGraph_m_le_three {s : ℕ} (hs : s ≤ 3) : (portCliqueGraph s).m ≤ 3 := by
  rcases Nat.le_succ_iff.mp hs with hs2 | rfl
  · rcases Nat.le_succ_iff.mp hs2 with hs1 | rfl
    · rcases Nat.le_succ_iff.mp hs1 with hs0 | rfl
      · have : s = 0 := Nat.le_zero.mp hs0; subst this; decide
      · decide
    · decide
  · decide

theorem torso_edgeOff_le {C_B : Graph} {N : ℕ → List ℕ} {numC : ℕ}
    (hN3 : ∀ c < numC, (N c).length ≤ 3) :
    ∀ c ≤ numC, cylEdgeOff C_B (torsoRep N) c ≤ C_B.m + 3 * c := by
  intro c hc
  induction c with
  | zero => simp [cylEdgeOff]
  | succ k ih =>
    have hk : k < numC := by wr_omega
    have hm : (torsoRep N k).m ≤ 3 := portCliqueGraph_m_le_three (hN3 k hk)
    have h1 := ih (by wr_omega)
    simp only [cylEdgeOff]; wr_omega

theorem torso_compactGraph_m_le {C_B : Graph} {N : ℕ → List ℕ} {numC : ℕ}
    (hN3 : ∀ c < numC, (N c).length ≤ 3) :
    (compactGraph C_B numC N id (torsoRep N)).m ≤ C_B.m + 3 * numC := by
  change (compactEdgesPrefix C_B N id (torsoRep N) numC).length ≤ _
  rw [cylEdgeOff_eq_length]
  exact torso_edgeOff_le hN3 numC le_rfl

theorem cylOwnerVJ_torso (baseN numC : ℕ) (N : ℕ → List ℕ) :
    cylOwnerVJ baseN numC N (torsoRep N) = List.replicate baseN 0 := by
  unfold cylOwnerVJ torsoRep
  have hempty : ((List.range numC).flatMap fun c =>
      List.replicate ((portCliqueGraph (N c).length).n - (N c).length) (c + 1)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro c _
    simp [portCliqueGraph]
  rw [hempty, List.append_nil]

private lemma inducedGraph_cylPrefixMarks_adj {J : Graph} {nB u v : ℕ}
    (_hJ : J.IsValid) (hnB : nB ≤ J.n) :
    (Wram.inducedGraph J (cylPrefixMarks nB J.n)).adj.Adj u v ↔
      u < nB ∧ v < nB ∧ J.adj.Adj u v := by
  wr_set M := cylPrefixMarks nB J.n
  wr_set C_B := Wram.inducedGraph J M
  have hCB_edges : C_B.edges = (Wram.inducedOrigE J M).map
      (fun j => J.edges.getD j (0, 0)) := inducedGraph_cylPrefixMarks_edges hnB
  have hmem_oe : ∀ j, j ∈ Wram.inducedOrigE J M ↔
      j < J.m ∧ (J.edges.getD j (0, 0)).1 < nB ∧ (J.edges.getD j (0, 0)).2 < nB := fun j => by
    simp only [Wram.inducedOrigE, Wram.subOrigE, Wram.inducedEdgePred, List.mem_filter,
      List.mem_range, Bool.and_eq_true, M, markPred_cylPrefixMarks hnB, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, e, he, hjoin⟩
    rw [hCB_edges, List.mem_map] at he
    obtain ⟨j, hj, rfl⟩ := he
    obtain ⟨hj_lt, h1, h2⟩ := (hmem_oe j).mp hj
    have hmem : J.edges.getD j (0, 0) ∈ J.edges := by
      rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2, hne, _, hmem, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨h2, h1, hne, _, hmem, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨hu, hv, hne, e, he, hjoin⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    refine ⟨hne, J.edges.getD j (0, 0), ?_, ?_⟩
    · rw [hCB_edges, List.mem_map]
      refine ⟨j, (hmem_oe j).mpr ⟨hj, ?_, ?_⟩, rfl⟩
      · rw [List.getD_eq_getElem _ _ hj]
        rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · rw [List.getD_eq_getElem _ _ hj]
        rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · rw [List.getD_eq_getElem _ _ hj]; exact hjoin

/-- The reduced graph obtained by replacing every off-`Finset.range nB` component of `J` with its
terminal clique has the exact adjacency relation of `J.torso (Finset.range nB)`. -/
theorem torso_adj_eq_compactGraph {J : Graph} {nB numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hJ : J.IsValid) (hnB : nB ≤ J.n)
    (hComp : Wram.IsCompOff J (Finset.range nB : Set ℕ) numC L N) :
    (compactGraph (Wram.inducedGraph J (cylPrefixMarks nB J.n)) numC N id (torsoRep N)).adj =
      J.torso (Finset.range nB) := by
  wr_set C_B := Wram.inducedGraph J (cylPrefixMarks nB J.n)
  wr_set T := compactGraph C_B numC N id (torsoRep N)
  ext a b
  rw [Graph.torso_adj_iff]
  have hT_edges : T.edges = C_B.edges ++
      (List.range numC).flatMap fun c => mapRepEdges N id c (privOff (torsoRep N) N C_B.n c) (torsoRep N c) := rfl
  constructor
  · rintro ⟨hne, e, he, hjoin⟩
    rw [hT_edges, List.mem_append] at he
    rcases he with heCB | heClq
    · have hCB_adj : C_B.adj.Adj a b := ⟨hne, e, heCB, hjoin⟩
      obtain ⟨ha, hb, hadjJ⟩ := (inducedGraph_cylPrefixMarks_adj hJ hnB).mp hCB_adj
      exact ⟨hne, Finset.mem_range.mpr ha, Finset.mem_range.mpr hb, Or.inl hadjJ⟩
    · rw [List.mem_flatMap] at heClq
      obtain ⟨c, hcR, heM⟩ := heClq
      have hc : c < numC := List.mem_range.mp hcR
      simp only [mapRepEdges, List.mem_map] at heM
      obtain ⟨e₀, he₀, rfl⟩ := heM
      have he₀_lt := (portCliqueGraph_isSimple (N c).length).1 e₀ he₀
      have he1_lt : e₀.1 < (N c).length := he₀_lt.1
      have he2_lt : e₀.2 < (N c).length := he₀_lt.2
      simp only [mapRepVert, he1_lt, he2_lt, ↓reduceIte, id_eq] at hjoin
      have haN : a ∈ N c := by
        rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [List.getD_eq_getElem _ _ he1_lt]; exact List.getElem_mem he1_lt
        · rw [List.getD_eq_getElem _ _ he2_lt]; exact List.getElem_mem he2_lt
      have hbN : b ∈ N c := by
        rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [List.getD_eq_getElem _ _ he2_lt]; exact List.getElem_mem he2_lt
        · rw [List.getD_eq_getElem _ _ he1_lt]; exact List.getElem_mem he1_lt
      obtain ⟨_, haB, u, hu_lt, huB, hLu, hua⟩ := ((hComp.2.2.2.2.2.2.2 c hc).2 a).mp haN
      obtain ⟨_, hbB, v, hv_lt, hvB, hLv, hvb⟩ := ((hComp.2.2.2.2.2.2.2 c hc).2 b).mp hbN
      have hreach : (J.adj.induce {x : ℕ | x < J.n ∧ x ∉ (Finset.range nB : Set ℕ)}).Reachable
          ⟨u, hu_lt, huB⟩ ⟨v, hv_lt, hvB⟩ :=
        (hComp.2.2.2.2.1 u hu_lt huB v hv_lt hvB).mp (hLu.trans hLv.symm)
      refine ⟨hne, Finset.mem_coe.mp haB, Finset.mem_coe.mp hbB, Or.inr ?_⟩
      have hu_nB : u ∉ Finset.range nB := fun h => huB (Finset.mem_coe.mpr h)
      have hv_nB : v ∉ Finset.range nB := fun h => hvB (Finset.mem_coe.mpr h)
      refine ⟨u, ⟨hu_lt, hu_nB⟩, ?_, ?_⟩
      · rw [Graph.mem_compOffNbr_iff]
        exact ⟨Finset.mem_coe.mp haB, u, Graph.mem_compOff_iff.mpr ⟨⟨hu_lt, hu_nB⟩, SimpleGraph.Reachable.refl _⟩, hua⟩
      · rw [Graph.mem_compOffNbr_iff]
        exact ⟨Finset.mem_coe.mp hbB, v, Graph.mem_compOff_iff.mpr ⟨⟨hv_lt, hv_nB⟩, hreach⟩, hvb⟩
  · rintro ⟨hne, haB, hbB, hJadj | ⟨w, hw, haN, hbN⟩⟩
    · have hCB_adj : C_B.adj.Adj a b :=
        (inducedGraph_cylPrefixMarks_adj hJ hnB).mpr ⟨Finset.mem_range.mp haB, Finset.mem_range.mp hbB, hJadj⟩
      obtain ⟨_, e, he, hjoin⟩ := hCB_adj
      exact ⟨hne, e, by rw [hT_edges]; exact List.mem_append_left _ he, hjoin⟩
    · rw [Graph.mem_compOffNbr_iff] at haN hbN
      obtain ⟨_, u, huC, hua⟩ := haN
      obtain ⟨_, v, hvC, hvb⟩ := hbN
      obtain ⟨hu, hwu⟩ := Graph.mem_compOff_iff.mp huC
      obtain ⟨hv, hwv⟩ := Graph.mem_compOff_iff.mp hvC
      have ha_lt : a < J.n := lt_of_lt_of_le (Finset.mem_range.mp haB) hnB
      have hb_lt : b < J.n := lt_of_lt_of_le (Finset.mem_range.mp hbB) hnB
      have hwB' : w ∉ (Finset.range nB : Set ℕ) := fun h => hw.2 (Finset.mem_coe.mp h)
      have huB' : u ∉ (Finset.range nB : Set ℕ) := fun h => hu.2 (Finset.mem_coe.mp h)
      have hvB' : v ∉ (Finset.range nB : Set ℕ) := fun h => hv.2 (Finset.mem_coe.mp h)
      have hc : L.getD w 0 < numC := hComp.2.2.2.1 w hw.1 hwB'
      wr_set c := L.getD w 0
      have hLu : L.getD u 0 = c := ((hComp.2.2.2.2.1 w hw.1 hwB' u hu.1 huB').mpr hwu).symm
      have hLv : L.getD v 0 = c := ((hComp.2.2.2.2.1 w hw.1 hwB' v hv.1 hvB').mpr hwv).symm
      have ha_in : a ∈ N c := ((hComp.2.2.2.2.2.2.2 c hc).2 a).mpr
        ⟨ha_lt, Finset.mem_coe.mpr haB, u, hu.1, huB', hLu, hua⟩
      have hb_in : b ∈ N c := ((hComp.2.2.2.2.2.2.2 c hc).2 b).mpr
        ⟨hb_lt, Finset.mem_coe.mpr hbB, v, hv.1, hvB', hLv, hvb⟩
      obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha_in
      obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb_in
      have hne_idx : ia ≠ ib := fun h => hne (by subst h; rfl)
      have hadj_clq : (portCliqueGraph (N c).length).adj.Adj ia ib :=
        portCliqueGraph_adj_iff.mpr ⟨hia, hib, hne_idx⟩
      obtain ⟨_, e₀, he₀, hjoin₀⟩ := hadj_clq
      have he₀_lt := (portCliqueGraph_isSimple (N c).length).1 e₀ he₀
      have he1_lt : e₀.1 < (N c).length := he₀_lt.1
      have he2_lt : e₀.2 < (N c).length := he₀_lt.2
      refine ⟨hne, (mapRepVert N id c (privOff (torsoRep N) N C_B.n c) e₀.1,
                    mapRepVert N id c (privOff (torsoRep N) N C_B.n c) e₀.2), ?_, ?_⟩
      · rw [hT_edges]; apply List.mem_append_right
        rw [List.mem_flatMap]
        exact ⟨c, List.mem_range.mpr hc, List.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩
      · simp only [mapRepVert, he1_lt, he2_lt, ↓reduceIte, id_eq]
        rw [List.getD_eq_getElem _ _ he1_lt, List.getD_eq_getElem _ _ he2_lt]
        rcases hjoin₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩

/-- Bundled pure properties of the clique torso `T` built from a 4-linked bag `Finset.range nB`
of `(J, Ω_T)`. Supplies every pure hypothesis for both `rimHypotheses_of_compaction_torso` and
`Lift` at `s = 3`. -/
structure CylTorsoProps (nB : ℕ) (J : Graph) (Ω_T : List ℕ) (T : Graph)
    (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) : Prop where
  tEq : T = compactGraph (Wram.inducedGraph J (cylPrefixMarks nB J.n)) numC N id (torsoRep N)
  tValid : T.IsValid
  tN : T.n = nB
  tM_le : T.m ≤ J.m + 3 * J.n
  tAdj : T.adj = J.torso (Finset.range nB)
  numC_le : numC ≤ J.n
  lLen : L.length = J.n
  origE_le : (Wram.inducedOrigE J (cylPrefixMarks nB J.n)).length ≤ T.m
  nLe3 : ∀ c < numC, (N c).length ≤ 3
  startN_le : start N numC ≤ J.m + J.m
  hComp : Wram.IsCompOff J (Finset.range nB : Set ℕ) numC L N
  edgeAssm :
    let C_B := Wram.inducedGraph J (cylPrefixMarks nB J.n)
    let origE := Wram.inducedOrigE J (cylPrefixMarks nB J.n)
    ∃ (ports : Fin numC → Finset ℕ) (P_J P_T : ∀ i : Fin numC, Piece (ports i))
      (A_J : EdgeAssembly J C_B (Finset.range nB) ports P_J)
      (A_T : EdgeAssembly T C_B (Finset.range nB) ports P_T),
      (∀ i, ports i = (N i.1).toFinset) ∧
      (∀ i, (P_J i).terminalFolio = (P_T i).terminalFolio) ∧
      (∀ i, (P_T i).IsCompactPiece) ∧
      (∀ (d : ℕ) (R_T : Rendition),
        (LiftInputData.mk J T C_B Ω_T (Finset.range nB) numC 3 d ports
          (cylPortsList numC N) P_J P_T A_J A_T
          (cylOwnerVG L numC) (cylOwnerVJ C_B.n numC N (torsoRep N))
          (cylOwnerEG J L numC) (cylOwnerEJ C_B.m numC (torsoRep N))
          (cylBaseJtoG origE T.m) R_T).ArraysValid)

private lemma compOff_port_len_le_3 {J : Graph} {Ω : Finset ℕ} {nB numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ}
    (hLinked : IsLinkedBag J Ω (Finset.range nB) 4)
    (hComp : Wram.IsCompOff J (Finset.range nB : Set ℕ) numC L N) :
    ∀ c < numC, (N c).length ≤ 3 := fun c hc => by
  obtain ⟨w, hw_lt, hwR, hLw⟩ := hComp.2.2.2.2.2.1 c hc
  have hsub : (N c).toFinset ⊆ omittedCompNbrs J (Finset.range nB) w := fun p hp => by
    obtain ⟨_, hpR, u, hu_lt, huR, hLu, hadj⟩ :=
      ((hComp.2.2.2.2.2.2.2 c hc).2 p).mp (List.mem_toFinset.mp hp)
    rw [mem_omittedCompNbrs_iff ⟨hw_lt, hwR⟩]
    exact ⟨hpR, u, ⟨hu_lt, huR⟩,
      (hComp.2.2.2.2.1 w hw_lt hwR u hu_lt huR).mp (hLw.trans hLu.symm), hadj⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hComp.2.2.2.2.2.2.2 c hc).1] at hcard
  have hlt := lt_of_le_of_lt hcard (hLinked.2.2.1 w hw_lt hwR)
  wr_omega

theorem mk_cylTorsoProps {J : Graph} {Ω_T : List ℕ} {nB numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hJ : J.IsValid) (hnB : nB ≤ J.n)
    (hLinked : IsLinkedBag J Ω_T.toFinset (Finset.range nB) 4)
    (hComp : Wram.IsCompOff J (Finset.range nB : Set ℕ) numC L N)
    (hstartN : start N numC ≤ J.m + J.m) :
    CylTorsoProps nB J Ω_T
      (compactGraph (Wram.inducedGraph J (cylPrefixMarks nB J.n)) numC N id (torsoRep N))
      numC L N := by
  have hN3 := compOff_port_len_le_3 hLinked hComp
  have hCR_n : (Wram.inducedGraph J (cylPrefixMarks nB J.n)).n = nB := inducedGraph_cylPrefixMarks_n hnB
  have hCR_m_le : (Wram.inducedGraph J (cylPrefixMarks nB J.n)).m ≤ J.m := by
    change (Wram.subGraph J _ _).m ≤ J.m; rw [Wram.subGraph_m]; exact Wram.subOrigE_length_le J _
  have hOE_len : (Wram.inducedOrigE J (cylPrefixMarks nB J.n)).length =
      (Wram.inducedGraph J (cylPrefixMarks nB J.n)).m := by
    change (Wram.subOrigE J _).length = (Wram.subGraph J _ _).m; rw [Wram.subGraph_m]
  have hEdgeAssm := edgeAssemblies_of_compactGraph hJ hnB hComp (H_rep := torsoRep N)
    (fun c _ => portCliqueGraph_isSimple (N c).length)
    (fun c _ => le_rfl)
    (fun c hc => by
      have hpriv := bucketPieceGraph_priv_conn_and_adj hJ hComp hc
      exact (small_port_piece_terminalFolio_eq_clique (hN3 c hc) hpriv.2.1
        hpriv.2.2.1 hpriv.2.2.2.1 hpriv.2.2.2.2).symm)
    (fun c _ => Or.inl (portCliqueGraph_isPortClique (N c).length))
  obtain ⟨ports, P_J, P_T, A_J, A_T, hp1, hp2, hp3, hp4⟩ := hEdgeAssm.2.2
  have htN : (compactGraph (Wram.inducedGraph J (cylPrefixMarks nB J.n)) numC N id (torsoRep N)).n = nB := by
    rw [torso_compactGraph_n, hCR_n]
  have htM : (compactGraph (Wram.inducedGraph J (cylPrefixMarks nB J.n)) numC N id (torsoRep N)).m ≤
      J.m + 3 * J.n := by
    have h1 := torso_compactGraph_m_le (C_B := Wram.inducedGraph J (cylPrefixMarks nB J.n)) hN3
    have hnumC := hComp.2.1
    wr_omega
  have hOE_le : (Wram.inducedOrigE J (cylPrefixMarks nB J.n)).length ≤
      (compactGraph (Wram.inducedGraph J (cylPrefixMarks nB J.n)) numC N id (torsoRep N)).m := by
    rw [hOE_len]
    change (Wram.inducedGraph J (cylPrefixMarks nB J.n)).m ≤
      (compactEdgesPrefix (Wram.inducedGraph J (cylPrefixMarks nB J.n)) N id (torsoRep N) numC).length
    rw [cylEdgeOff_eq_length]
    exact cylEdgeOff_mono _ _ (Nat.zero_le _)
  exact ⟨rfl, hEdgeAssm.1, htN, htM, torso_adj_eq_compactGraph hJ hnB hComp,
    hComp.2.1, hComp.1, hOE_le, hN3, hstartN, hComp,
    ⟨ports, P_J, P_T, A_J, A_T, hp1, hp2, hp3, fun d R_T => hp4 Ω_T 3 d R_T⟩⟩

/-! ## Section 2: Word-RAM clique-torso loop (`cylTorsoOneStep` and `cylTorsoLoop`) -/

/-- Emit terminal-clique edges for component `c` into `outE` and fill `oejPtr[curM..nextM)` with
`c + 1`. -/
wram_def cylTorsoOneStep (smallClqP fillP : ℕ)
    (noff, nlist, embR, outE, stPtr, oejPtr, c) {
  no0 := mem[noff + c]
  no1 := mem[noff + c + 1]
  s := no1 - no0
  curM := mem[stPtr + 1]
  nextM := smallClqP(nlist, no0, s, embR, outE, curM)
  d := fillP(oejPtr, curM, nextM, c + 1)
  mem[stPtr + 1] := nextM
  return 0
}

def cylTorsoOneStepSpec (w : ℕ) :
    Spec (Graph × ℕ × (ℕ → List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (C_B, numC, N, embRList, capE, c) args =>
    ⨆ (noff : ℕ) (nlist : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ) (oejPtr : ℕ),
    let embFn := fun x => embRList.getD x 0
    let es := compactEdgesPrefix C_B N embFn (torsoRep N) c
    let oej := cylOwnerEJ C_B.m c (torsoRep N)
    ⌜args = [noff, nlist, embR, outE, stPtr, oejPtr, c] ∧
      c < numC ∧ (N c).length ≤ 3 ∧
      (∀ x ∈ N c, x < embRList.length) ∧
      es.length + (N c).length * (N c).length ≤ capE ∧
      oejPtr + capE < 2 ^ w ∧ c + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj noff nlist numC N *
    Assn.list embR embRList *
    Assn.list outE (Wram.padList (capE + capE) (edgeCells es)) *
    (stPtr + 1 ↦ es.length) *
    Assn.list oejPtr (Wram.padList capE oej) *
    $ (1200 : ℤ)
  post := fun (C_B, numC, N, embRList, capE, c) args v =>
    ⨆ (noff : ℕ) (nlist : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ) (oejPtr : ℕ),
    let embFn := fun x => embRList.getD x 0
    let es' := compactEdgesPrefix C_B N embFn (torsoRep N) (c + 1)
    let oej' := cylOwnerEJ C_B.m (c + 1) (torsoRep N)
    ⌜args = [noff, nlist, embR, outE, stPtr, oejPtr, c] ∧ v = 0⌝ *
    Assn.adj noff nlist numC N *
    Assn.list embR embRList *
    Assn.list outE (Wram.padList (capE + capE) (edgeCells es')) *
    (stPtr + 1 ↦ es'.length) *
    Assn.list oejPtr (Wram.padList capE oej')

theorem cylTorsoOneStep_meets {w : ℕ} {p : Program} {f smallClqP fillP : ℕ}
    (hp_proc : p.procs[f]? = some (cylTorsoOneStep smallClqP fillP))
    (hclq : Meets w p smallClqP ((emitSmallCliqueSpec w).withCost fun x _ =>
      75 * (x.2.1 x.2.2.2.1).length * (x.2.1 x.2.2.2.1).length +
        65 * (x.2.1 x.2.2.2.1).length + 35))
    (hfill : Meets w p fillP ((cylFillValSpec w).withCost fun x _ => 25 * (x.2.2.1 - x.2.1) + 25)) :
    Meets w p f (cylTorsoOneStepSpec w) := by
  sep_enter ⟨C_B, numC, N, embRList, capE, c⟩ with hc hN3 hNlt hcapE hoejFit hc1Fit hw1
  have hcapFit : capE < 2 ^ w := by wr_omega
  wr_set embFn := fun x => embRList.getD x 0
  wr_set es := compactEdgesPrefix C_B N embFn (torsoRep N) c
  wr_set oej := cylOwnerEJ C_B.m c (torsoRep N)
  have hoff_len : (offsets numC N).length = numC + 1 := length_offsets numC N
  have hoff_c : (offsets numC N)[c]'(by wr_omega) = start N c := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD (G := N) (by wr_omega)
  have hoff_c1 : (offsets numC N)[c + 1]'(by wr_omega) = start N (c + 1) := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD (G := N) (by wr_omega)
  have hsc : start N c + (N c).length = start N (c + 1) := (start_succ N c).symm
  sep_apply (adj_eq noff nlist numC N).symm
  sep_step -- no0
  sep_step -- no1
  rw [hoff_c] at hno0; subst hno0
  rw [hoff_c1] at hno1; subst hno1
  sep_step -- s := no1 - no0
  have hs_eq : s = (N c).length := by wr_omega
  subst hs_eq
  sep_step -- curM := mem[stPtr + 1]
  have hbase_eq : privOff (torsoRep N) N C_B.n c = C_B.n := torso_privOff_eq N C_B.n c
  sep_step from (numC, N, embRList, c, es, capE, C_B.n) -- nextM := smallClqP(...)
  have hclq_eq : es ++ mapRepEdges N embFn c C_B.n (portCliqueGraph (N c).length) =
      compactEdgesPrefix C_B N embFn (torsoRep N) (c + 1) := by
    simp only [es, compactEdgesPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc, torsoRep, hbase_eq]
  have hclq_len : (mapRepEdges N embFn c C_B.n (portCliqueGraph (N c).length)).length =
      (torsoRep N c).m := by simp [mapRepEdges, torsoRep, Graph.m]
  have hclq_m_le : (torsoRep N c).m ≤ 3 := portCliqueGraph_m_le_three hN3
  have hoej_len : oej.length = es.length := by
    rw [length_cylOwnerEJ C_B c (torsoRep N), cylEdgeOff_eq_length]
  have hnext_eq : nextM = oej.length + (torsoRep N c).m := by
    rw [hnextM, List.length_append, hclq_len, hoej_len]
  have hnext_le_cap : nextM ≤ capE := by
    have hm_le_sq : (torsoRep N c).m ≤ (N c).length * (N c).length := by
      have haux : ∀ s ≤ 3, (portCliqueGraph s).m ≤ s * s := by
        intro s hs
        rcases Nat.le_succ_iff.mp hs with h2 | rfl
        · rcases Nat.le_succ_iff.mp h2 with h1 | rfl
          · rcases Nat.le_succ_iff.mp h1 with h0 | rfl
            · have : s = 0 := Nat.le_zero.mp h0; subst this; decide
            · decide
          · decide
        · decide
      exact haux _ hN3
    wr_omega
  have hpad_len : (Wram.padList capE oej).length = capE := Wram.length_padList (by wr_omega)
  sep_step from (Wram.padList capE oej, es.length, nextM, c + 1) -- d := fillP(...)
  have hfill_eq : fillRange (Wram.padList capE oej) es.length nextM (c + 1) =
      Wram.padList capE (cylOwnerEJ C_B.m (c + 1) (torsoRep N)) := by
    rw [← hoej_len, hnext_eq, fillRange_padList_append (by wr_omega)]
    unfold oej cylOwnerEJ
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  sep_apply (congrArg (Assn.list oejPtr) hfill_eq)
  sep_apply (congrArg (fun ps => Assn.list outE (Wram.padList (capE + capE) (edgeCells ps))) hclq_eq)
  sep_apply (adj_eq noff nlist numC N)
  sep_step -- mem[stPtr + 1] := nextM
  have hnextM' : nextM = (compactEdgesPrefix C_B N embFn (torsoRep N) (c + 1)).length := by
    rw [hclq_eq] at hnextM; exact hnextM
  sep_apply (congrArg (fun m => (stPtr + 1 ↦ m)) hnextM')
  sep_step -- return 0
  · have hs_le : (N c).length ≤ 3 := hN3
    have hsq : (N c).length * (N c).length ≤ 9 := Nat.mul_le_mul hs_le hs_le
    have h75 : 75 * (N c).length * (N c).length = 75 * ((N c).length * (N c).length) := by ring
    wr_omega

/-- Loop over all components `c = 0 .. numC - 1`, emitting terminal-clique edges and `ownerEJ`. -/
wram_def cylTorsoLoop (stepP : ℕ) (noff, nlist, embR, outE, stPtr, oejPtr, numC) {
  for c in 0 .. numC {
    d := stepP(noff, nlist, embR, outE, stPtr, oejPtr, c)
    d := 0
  }
  return 0
}

def cylTorsoLoopSpec (w : ℕ) :
    Spec (Graph × ℕ × (ℕ → List ℕ) × List ℕ × ℕ) where
  pre := fun (C_B, numC, N, embRList, capE) args =>
    ⨆ (noff : ℕ) (nlist : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ) (oejPtr : ℕ),
    ⌜args = [noff, nlist, embR, outE, stPtr, oejPtr, numC] ∧
      (∀ c < numC, (N c).length ≤ 3) ∧
      (∀ c < numC, ∀ x ∈ N c, x < embRList.length) ∧
      C_B.m + 9 * numC ≤ capE ∧ oejPtr + capE < 2 ^ w ∧ numC + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj noff nlist numC N *
    Assn.list embR embRList *
    Assn.list outE (Wram.padList (capE + capE) (edgeCells C_B.edges)) *
    (stPtr + 1 ↦ C_B.m) *
    Assn.list oejPtr (Wram.padList capE (List.replicate C_B.m 0)) *
    $ ((1250 * numC + 40 : ℕ) : ℤ)
  post := fun (C_B, numC, N, embRList, capE) args v =>
    ⨆ (noff : ℕ) (nlist : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ) (oejPtr : ℕ),
    let embFn := fun x => embRList.getD x 0
    let T := compactGraph C_B numC N embFn (torsoRep N)
    ⌜args = [noff, nlist, embR, outE, stPtr, oejPtr, numC] ∧ v = 0⌝ *
    Assn.adj noff nlist numC N *
    Assn.list embR embRList *
    Assn.list outE (Wram.padList (capE + capE) (edgeCells T.edges)) *
    (stPtr + 1 ↦ T.m) *
    Assn.list oejPtr (Wram.padList capE (cylOwnerEJ C_B.m numC (torsoRep N)))

theorem cylTorsoLoop_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hp_proc : p.procs[f]? = some (cylTorsoLoop stepP))
    (hstep : Meets w p stepP (cylTorsoOneStepSpec w)) :
    Meets w p f (cylTorsoLoopSpec w) := by
  sep_enter ⟨C_B, numC, N, embRList, capE⟩ with hN3 hNlt hcapE hcapFit hncFit hw1
  wr_set embFn := fun x => embRList.getD x 0
  have h0e : C_B.edges = compactEdgesPrefix C_B N embFn (torsoRep N) 0 := by simp [compactEdgesPrefix]
  have h0m : C_B.m = (compactEdgesPrefix C_B N embFn (torsoRep N) 0).length := by simp [compactEdgesPrefix, Graph.m]
  have h0o : List.replicate C_B.m 0 = cylOwnerEJ C_B.m 0 (torsoRep N) := by simp [cylOwnerEJ]
  sep_apply (congrArg (fun ps => Assn.list outE (Wram.padList (capE + capE) (edgeCells ps))) h0e)
  sep_apply (congrArg (fun m => (stPtr + 1 ↦ m)) h0m)
  sep_apply (congrArg (fun os => Assn.list oejPtr (Wram.padList capE os)) h0o)
  sep_for fun c =>
    ⟨[noff, nlist, embR, outE, stPtr, oejPtr, numC, c, 0],
     c ≤ numC,
     1235 * (numC - c) + 15,
     [Assn.adj noff nlist numC N,
      Assn.list embR embRList,
      Assn.list outE (Wram.padList (capE + capE)
        (edgeCells (compactEdgesPrefix C_B N embFn (torsoRep N) c))),
      (stPtr + 1 ↦ (compactEdgesPrefix C_B N embFn (torsoRep N) c).length),
      Assn.list oejPtr (Wram.padList capE (cylOwnerEJ C_B.m c (torsoRep N)))]⟩
  · have hN3_c : (N c).length ≤ 3 := hN3 c hhi
    have hNlt_c := hNlt c hhi
    have hlen_c : (compactEdgesPrefix C_B N embFn (torsoRep N) c).length ≤ C_B.m + 3 * c := by
      rw [cylEdgeOff_eq_length]; exact torso_edgeOff_le hN3 c (le_of_lt hhi)
    have hsq : (N c).length * (N c).length ≤ 9 := Nat.mul_le_mul hN3_c hN3_c
    have hcap_c : (compactEdgesPrefix C_B N embFn (torsoRep N) c).length + (N c).length * (N c).length ≤ capE := by
      wr_omega
    have hc1_lt : c + 1 < 2 ^ w := by wr_omega
    sep_step from (C_B, numC, N, embRList, capE, c)
    sep_run
  · have hm_eq : (compactEdgesPrefix C_B N embFn (torsoRep N) numC).length =
        (compactGraph C_B numC N embFn (torsoRep N)).m := rfl
    sep_apply (congrArg (fun m => (stPtr + 1 ↦ m)) hm_eq)
    sep_run

/-! ## Section 3: `cylTorsoPhase2` and `cylTorsoBuild` -/

/-- Phase 2 of clique-torso construction: copy `C_B.edges`, run `cylTorsoLoop`, then emit all
`LiftInputData` arrays and header via `cylCompactEmitLift`, returning `endHp`. -/
wram_def cylTorsoPhase2 (copyP loopP emitLiftP : ℕ)
    (jPtr, n, m, crN, crM, crE, origEPtr, hEmb, hOff, numC, omPtr, hdrPtr, hBk) {
  n3 := n + n + n
  capE := m + n3 + n3 + n3
  stPtr := hBk
  ovjPtr := stPtr + 5 + capE + capE
  oejPtr := ovjPtr + crN
  hpEnd := oejPtr + capE
  mem[stPtr] := crN
  mem[stPtr + 1] := crM
  mem[stPtr + 2] := hpEnd
  d0 := copyP(crE, stPtr + 5, crM + crM)
  d1 := loopP(hOff + n, hOff + n + n + 1, hEmb, stPtr + 5, stPtr, oejPtr, numC)
  endHp := emitLiftP(jPtr, n, m, crM, origEPtr, stPtr, hOff, numC, omPtr, ovjPtr, oejPtr, hdrPtr)
  return endHp
}

def cylTorsoPhase2Space (n m crN : ℕ) : ℕ :=
  let capE := m + 9 * n
  5 + (capE + capE) + crN + capE

def cylTorsoPhase2Cost (n m crM numC startN : ℕ) : ℕ :=
  (17 * (crM + crM) + 10) + (1250 * numC + 40) + cylEmitLiftCost n m crM numC startN + 120

/-- Bundled scratch heap for `cylTorsoBuild` (mirrors `cylCompactScrAssn` with `ovj` exact length `nB`). -/
def cylTorsoScrAssn (hp hBk stPtr tEncLen ovjPtr oejPtr capE tM : ℕ) : Assn :=
  Assn.block hp (hBk - hp) *
  Assn.block hBk (stPtr + 3 - hBk) *
  Assn.block (stPtr + 3 + tEncLen) (ovjPtr - (stPtr + 3 + tEncLen)) *
  Assn.block (oejPtr + tM) (capE - tM)

/-- Collapse `cylTorsoScrAssn * Assn.list (stPtr + 3) T.encode * cylLiftLiveAssn` into one
contiguous `Assn.block hp (endHp - hp)`. -/
theorem cylTorso_collapse {hp hBk stPtr ovjPtr oejPtr capE hpEnd gN gM pLen : ℕ}
    {T : Graph} {ports : List (List ℕ)} {ovg ovj oeg oej base : List ℕ}
    (h1 : hp ≤ hBk) (h2 : hBk ≤ stPtr + 3)
    (h3 : stPtr + 3 + T.encode.length ≤ ovjPtr)
    (h4 : ovjPtr + T.n = oejPtr) (h5 : oejPtr + capE = hpEnd) (h6 : T.m ≤ capE)
    (hpLen_eq : (encLists ports).length = pLen)
    (hovg_len : ovg.length = gN) (hovj_len : ovj.length = T.n)
    (hoeg_len : oeg.length = gM) (hoej_len : oej.length = T.m)
    (hbase_len : base.length = T.m) :
    let endHp := hpEnd + pLen + gN + gM + T.m
    cylTorsoScrAssn hp hBk stPtr T.encode.length ovjPtr oejPtr capE T.m *
    Assn.list (stPtr + 3) T.encode *
    cylLiftLiveAssn hpEnd pLen gN gM ovjPtr oejPtr ports ovg ovj oeg oej base ≤
    Assn.block hp (endHp - hp) := by
  intro endHp
  unfold cylTorsoScrAssn cylLiftLiveAssn
  calc _ = Assn.block hp (hBk - hp) * Assn.block hBk (stPtr + 3 - hBk) *
            Assn.list (stPtr + 3) T.encode *
            Assn.block (stPtr + 3 + T.encode.length) (ovjPtr - (stPtr + 3 + T.encode.length)) *
            Assn.list ovjPtr ovj *
            Assn.list oejPtr oej * Assn.block (oejPtr + T.m) (capE - T.m) *
            Assn.list hpEnd (encLists ports) *
            Assn.list (hpEnd + pLen) ovg *
            Assn.list (hpEnd + pLen + gN) oeg *
            Assn.list (hpEnd + pLen + gN + gM) base := by ac_rfl
    _ ≤ Assn.block hp (hBk - hp) * Assn.block hBk (stPtr + 3 - hBk) *
            Assn.block (stPtr + 3) T.encode.length *
            Assn.block (stPtr + 3 + T.encode.length) (ovjPtr - (stPtr + 3 + T.encode.length)) *
            Assn.block ovjPtr T.n *
            Assn.block oejPtr T.m * Assn.block (oejPtr + T.m) (capE - T.m) *
            Assn.block hpEnd pLen *
            Assn.block (hpEnd + pLen) gN *
            Assn.block (hpEnd + pLen + gN) gM *
            Assn.block (hpEnd + pLen + gN + gM) T.m := by
          gcongr
          · exact Assn.list_le_block rfl
          · exact Assn.list_le_block hovj_len
          · exact Assn.list_le_block hoej_len
          · exact Assn.list_le_block hpLen_eq
          · exact Assn.list_le_block hovg_len
          · exact Assn.list_le_block hoeg_len
          · exact Assn.list_le_block hbase_len
    _ = Assn.block hp (endHp - hp) := by
          rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
            block_merge_eq (by wr_omega)]
          exact congrArg (Assn.block hp) (by wr_omega)

def cylTorsoPhase2Spec (w : ℕ) :
    Spec (Graph × Graph × ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (J, C_B, nB, numC, L, N, origE, hBk, r) args =>
    ⨆ (jPtr : ℕ) (crE : ℕ) (origEPtr : ℕ) (hEmb : ℕ) (hOff : ℕ) (omPtr : ℕ) (hdrPtr : ℕ),
    let embRList := embRListStep (List.range nB) J.n nB
    let capE := J.m + 9 * J.n
    let u_ph2 := cylTorsoPhase2Space J.n J.m C_B.n
    let u_emitMax := cylEmitLiftSpace J.n J.m numC (start N numC) capE
    ⌜args = [jPtr, J.n, J.m, C_B.n, C_B.m, crE, origEPtr, hEmb, hOff, numC, omPtr, hdrPtr, hBk] ∧
      J.IsValid ∧ nB ≤ J.n ∧ C_B.n = nB ∧ C_B.m ≤ J.m ∧ origE.length = C_B.m ∧
      Wram.IsCompOff J (Finset.range nB : Set ℕ) numC L N ∧
      (∀ c < numC, (N c).length ≤ 3) ∧
      jPtr + J.encode.length < 2 ^ w ∧
      origEPtr + origE.length < 2 ^ w ∧
      hOff + J.n + J.n + 1 + start N numC < 2 ^ w ∧
      omPtr < 2 ^ w ∧ hdrPtr + 10 < 2 ^ w ∧ 2 < 2 ^ w ∧
      hBk + (u_ph2 + u_emitMax) + r < 2 ^ w⌝ *
    Assn.list jPtr J.encode *
    Assn.list crE (edgeCells C_B.edges) *
    Assn.list origEPtr origE *
    Assn.list hEmb embRList *
    Assn.list hOff L *
    Assn.adj (hOff + J.n) (hOff + J.n + J.n + 1) numC N *
    Assn.free hdrPtr 10 *
    Assn.free hBk ((u_ph2 + u_emitMax) + r) *
    $ (cylTorsoPhase2Cost J.n J.m C_B.m numC (start N numC) : ℤ)
  post := fun (J, C_B, nB, numC, L, N, origE, hBk, r) args v =>
    ⨆ (jPtr : ℕ) (crE : ℕ) (origEPtr : ℕ) (hEmb : ℕ) (hOff : ℕ) (omPtr : ℕ) (hdrPtr : ℕ),
    let embRList := embRListStep (List.range nB) J.n nB
    let capE := J.m + 9 * J.n
    let T := compactGraph C_B numC N id (torsoRep N)
    let ovjPtr := hBk + 5 + (capE + capE)
    let oejPtr := ovjPtr + C_B.n
    let hpEnd := oejPtr + capE
    let pLen := 1 + numC + start N numC
    let ptrs : LiftPtrs := ⟨jPtr, hBk + 3, omPtr, hpEnd, hpEnd + pLen, ovjPtr,
      hpEnd + pLen + J.n, oejPtr, hpEnd + pLen + J.n + J.m, 0⟩
    ⌜args = [jPtr, J.n, J.m, C_B.n, C_B.m, crE, origEPtr, hEmb, hOff, numC, omPtr, hdrPtr, hBk] ∧
      T.n = nB ∧ T.m ≤ capE ∧ origE.length ≤ T.m ∧
      v = hpEnd + pLen + J.n + J.m + T.m⌝ *
    Assn.list jPtr J.encode *
    Assn.list crE (edgeCells C_B.edges) *
    Assn.list origEPtr origE *
    Assn.list hEmb embRList *
    Assn.list hOff L *
    Assn.adj (hOff + J.n) (hOff + J.n + J.n + 1) numC N *
    Assn.list hdrPtr ptrs.toList *
    Assn.block hBk 3 *
    Assn.block (hBk + 3 + T.encode.length) (ovjPtr - (hBk + 3 + T.encode.length)) *
    Assn.block (oejPtr + T.m) (capE - T.m) *
    Assn.list (hBk + 3) T.encode *
    cylLiftLiveAssn hpEnd pLen J.n J.m ovjPtr oejPtr
      (cylPortsList numC N) (cylOwnerVG L numC) (cylOwnerVJ C_B.n numC N (torsoRep N))
      (cylOwnerEG J L numC) (cylOwnerEJ C_B.m numC (torsoRep N)) (cylBaseJtoG origE T.m) *
    Assn.free v r

private lemma cylTorsoPhase2_pack {hBk ovjPtr oejPtr capE hpEnd pLen jN jM : ℕ}
    {T : Graph} {ports : List (List ℕ)} {ovg ovj oeg oej base : List ℕ}
    (hovj : ovjPtr = hBk + 5 + (capE + capE))
    (hTm : T.m ≤ capE) (hoej_len : oej.length = T.m) :
    Assn.block hBk 3 *
    (hBk + 3 ↦ T.n) * (hBk + 4 ↦ T.m) *
    Assn.list (hBk + 5) (Wram.padList (capE + capE) (edgeCells T.edges)) *
    Assn.list ovjPtr ovj *
    Assn.list oejPtr (Wram.padList capE oej) *
    Assn.list hpEnd (encLists ports) *
    Assn.list (hpEnd + pLen) ovg *
    Assn.list (hpEnd + pLen + jN) oeg *
    Assn.list (hpEnd + pLen + jN + jM) base ≤
    Assn.block hBk 3 *
    Assn.block (hBk + 3 + T.encode.length) (ovjPtr - (hBk + 3 + T.encode.length)) *
    Assn.block (oejPtr + T.m) (capE - T.m) *
    Assn.list (hBk + 3) T.encode *
    cylLiftLiveAssn hpEnd pLen jN jM ovjPtr oejPtr ports ovg ovj oeg oej base := by
  have hTenc_len : T.encode.length = 2 + (T.m + T.m) := by rw [graph_encode_length T]; wr_omega
  have hTenc : (hBk + 3 ↦ T.n) * (hBk + 4 ↦ T.m) * Assn.list (hBk + 5) (edgeCells T.edges) =
      Assn.list (hBk + 3) T.encode := by
    rw [Wram.list_encode_eq (hBk + 3) T]
  have hpadE : Assn.list (hBk + 5) (Wram.padList (capE + capE) (edgeCells T.edges)) ≤
      Assn.list (hBk + 5) (edgeCells T.edges) *
      Assn.block (hBk + 3 + T.encode.length) (ovjPtr - (hBk + 3 + T.encode.length)) := by
    unfold Wram.padList
    rw [Assn.list_append, length_edgeCells]
    refine Assn.mul_le_mul_of_le le_rfl ?_
    have h1 : Assn.list (hBk + 5 + (T.m + T.m)) (List.replicate (capE + capE - (T.m + T.m)) 0) ≤
        Assn.block (hBk + 5 + (T.m + T.m)) (capE + capE - (T.m + T.m)) :=
      Assn.list_le_block List.length_replicate
    have h2 : Assn.block (hBk + 5 + (T.m + T.m)) (capE + capE - (T.m + T.m)) =
        Assn.block (hBk + 3 + T.encode.length) (ovjPtr - (hBk + 3 + T.encode.length)) := by
      congr 1 <;> wr_omega
    exact h2 ▸ h1
  have hpadO : Assn.list oejPtr (Wram.padList capE oej) ≤
      Assn.list oejPtr oej * Assn.block (oejPtr + T.m) (capE - T.m) := by
    unfold Wram.padList
    rw [Assn.list_append, hoej_len]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block List.length_replicate)
  unfold cylLiftLiveAssn
  calc _ ≤ Assn.block hBk 3 * (hBk + 3 ↦ T.n) * (hBk + 4 ↦ T.m) *
            (Assn.list (hBk + 5) (edgeCells T.edges) *
              Assn.block (hBk + 3 + T.encode.length) (ovjPtr - (hBk + 3 + T.encode.length))) *
            Assn.list ovjPtr ovj *
            (Assn.list oejPtr oej * Assn.block (oejPtr + T.m) (capE - T.m)) *
            Assn.list hpEnd (encLists ports) *
            Assn.list (hpEnd + pLen) ovg *
            Assn.list (hpEnd + pLen + jN) oeg *
            Assn.list (hpEnd + pLen + jN + jM) base := by gcongr
    _ = Assn.block hBk 3 *
            Assn.block (hBk + 3 + T.encode.length) (ovjPtr - (hBk + 3 + T.encode.length)) *
            Assn.block (oejPtr + T.m) (capE - T.m) *
            ((hBk + 3 ↦ T.n) * (hBk + 4 ↦ T.m) * Assn.list (hBk + 5) (edgeCells T.edges)) *
            (Assn.list hpEnd (encLists ports) * Assn.list (hpEnd + pLen) ovg *
              Assn.list ovjPtr ovj * Assn.list (hpEnd + pLen + jN) oeg *
              Assn.list oejPtr oej * Assn.list (hpEnd + pLen + jN + jM) base) := by ac_rfl
    _ = _ := by rw [hTenc]

private lemma cylTorso_embR_congr {J C_B : Graph} {nB numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hnB : nB ≤ J.n) (hComp : Wram.IsCompOff J (Finset.range nB : Set ℕ) numC L N) :
    compactGraph C_B numC N (fun x => (embRListStep (List.range nB) J.n nB).getD x 0) (torsoRep N) =
      compactGraph C_B numC N id (torsoRep N) := by
  have hget : ∀ x < nB, (embRListStep (List.range nB) J.n nB).getD x 0 = x := fun x hx => by
    have hnd : (List.range nB).Nodup := List.nodup_range
    have hlt : ∀ i < (List.range nB).length, (List.range nB).getD i 0 < J.n := fun i hi => by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_range]; simp at hi; wr_omega
    have h := embRListStep_getD_of_nodup hnd hlt (r := nB) (by simp) hx
    rwa [List.getD_eq_getElem (List.range nB) 0 (by simp [hx]), List.getElem_range] at h
  unfold compactGraph compactEdgesPrefix; congr 2
  refine List.flatMap_congr fun c hc => ?_
  have hc' : c < numC := List.mem_range.mp hc
  unfold mapRepEdges
  refine List.map_congr_left fun e _ => ?_
  have hmv : ∀ v, mapRepVert N (fun x => (embRListStep (List.range nB) J.n nB).getD x 0) c
      (privOff (torsoRep N) N C_B.n c) v =
      mapRepVert N id c (privOff (torsoRep N) N C_B.n c) v := fun v => by
    unfold mapRepVert; split_ifs with hv
    · have hmem : (N c).getD v 0 ∈ N c := by rw [List.getD_eq_getElem _ _ hv]; exact List.getElem_mem hv
      have hlt : (N c).getD v 0 < nB := Finset.mem_range.mp (((hComp.2.2.2.2.2.2.2 c hc').2 _).mp hmem).2.1
      exact hget _ hlt
    · rfl
  exact Prod.ext (hmv e.1) (hmv e.2)

theorem cylTorsoPhase2_meets {w : ℕ} {p : Program} {f copyP loopP emitLiftP : ℕ}
    (hp_proc : p.procs[f]? = some (cylTorsoPhase2 copyP loopP emitLiftP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hloop : Meets w p loopP (cylTorsoLoopSpec w))
    (hemit : Meets w p emitLiftP (cylCompactEmitLiftSpec w)) :
    Meets w p f (cylTorsoPhase2Spec w) := by
  sep_enter ⟨J, C_B, nB, numC, L, N, origE, hBk, r⟩ with
    hJ hnB hCB_n hCB_m hOE_len hComp hN3 hjFit hoeFit hoffFit homFit hhdrFit hw2 hfit
  have hnumC_le : numC ≤ J.n := hComp.2.1
  have hL_len : L.length = J.n := hComp.1
  wr_set capE := J.m + 9 * J.n
  wr_set embRList := embRListStep (List.range nB) J.n nB
  have hemb_len : embRList.length = J.n := length_embRListStep _ J.n nB
  have hfit_all : hBk + 5 + (capE + capE) + C_B.n + capE +
      cylEmitLiftSpace J.n J.m numC (start N numC) capE + r < 2 ^ w := by
    unfold cylTorsoPhase2Space at hfit; dsimp only [capE] at hfit ⊢; wr_linarith only [hfit]
  have hn3_lt : J.n + J.n + J.n < 2 ^ w := by dsimp only [capE] at hfit_all; wr_linarith only [hfit_all]
  have hcapE_lt : capE < 2 ^ w := by wr_linarith only [hfit_all]
  have hnc1_lt : numC + 1 < 2 ^ w := by wr_linarith only [hnumC_le, hoffFit]
  have hw1 : 1 < 2 ^ w := by wr_linarith only [hw2]
  -- Split `Assn.free hBk` into header (5) + outE (2*capE) + ovj (C_B.n) + oej (capE) + emitMax + r.
  let u_emitMax := cylEmitLiftSpace J.n J.m numC (start N numC) capE
  have hsp_split : (cylTorsoPhase2Space J.n J.m C_B.n + u_emitMax) + r =
      5 + ((capE + capE) + (C_B.n + (capE + (u_emitMax + r)))) := by
    unfold cylTorsoPhase2Space; dsimp only [capE, u_emitMax]; ring
  sep_apply (congrArg (Assn.free hBk) hsp_split)
  sep_apply free_split hBk 5 _
  sep_apply free_split (hBk + 5) (capE + capE) _
  sep_apply free_split (hBk + 5 + (capE + capE)) C_B.n _
  sep_apply free_split (hBk + 5 + (capE + capE) + C_B.n) capE (u_emitMax + r)
  have h5_eq : Assn.free hBk 5 =
      (hBk ↦ 0) * (hBk + 1 ↦ 0) * (hBk + 2 ↦ 0) * (hBk + 3 ↦ 0) * (hBk + 4 ↦ 0) := by
    simp [Assn.free, Assn.list, mul_assoc]
  sep_apply h5_eq
  sep_step -- n3 := n + n + n
  have hcapE_lt1 : J.m + n3 + n3 + n3 < 2 ^ w := by dsimp only [capE] at hfit_all; wr_linarith only [hn3, hfit_all]
  sep_step -- capE := m + n3 + n3 + n3
  have hcapE_eq : capE_1 = capE := by dsimp only [capE]; wr_linarith only [hcapE_1, hn3]
  sep_step -- stPtr := hBk
  have hovj_lt : hBk + 5 + capE_1 + capE_1 < 2 ^ w := by wr_linarith only [hcapE_eq, hfit_all]
  sep_step -- ovjPtr := stPtr + 5 + capE + capE
  have hovj_eq : ovjPtr = hBk + 5 + (capE + capE) := by wr_linarith only [hovjPtr, hcapE_eq]
  have hoej_lt : ovjPtr + C_B.n < 2 ^ w := by wr_linarith only [hovj_eq, hfit_all]
  sep_step -- oejPtr := ovjPtr + crN
  have hoej_eq : oejPtr = hBk + 5 + (capE + capE) + C_B.n := by wr_linarith only [hoejPtr, hovj_eq]
  have hhpEnd_lt : oejPtr + capE_1 < 2 ^ w := by wr_linarith only [hoej_eq, hcapE_eq, hfit_all]
  sep_step -- hpEnd := oejPtr + capE
  let hpEnd := hBk + 5 + (capE + capE) + C_B.n + capE
  have hhpEnd_eq : oejPtr + capE_1 = hpEnd := by dsimp only [hpEnd]; wr_linarith only [hoej_eq, hcapE_eq]
  sep_step; sep_step; sep_step -- mem[stPtr..stPtr+2]
  -- Copy `C_B.edges` into `hBk + 5`.
  have hcrm2_le : C_B.m + C_B.m ≤ capE + capE := by dsimp only [capE]; wr_omega
  have hout_split : capE + capE = (C_B.m + C_B.m) + (capE + capE - (C_B.m + C_B.m)) := by wr_omega
  sep_apply (congrArg (Assn.free (hBk + 5)) hout_split)
  sep_apply free_split (hBk + 5) (C_B.m + C_B.m) (capE + capE - (C_B.m + C_B.m))
  have hcrE_len : (edgeCells C_B.edges).length = C_B.m + C_B.m := length_edgeCells _
  sep_apply (show Assn.free (hBk + 5) (C_B.m + C_B.m) =
      Assn.list (hBk + 5) (List.replicate (C_B.m + C_B.m) 0) from rfl)
  sep_step from (edgeCells C_B.edges, List.replicate (C_B.m + C_B.m) 0) -- d0 := copyP(...)
  sep_apply (show Assn.list (hBk + 5) (edgeCells C_B.edges) *
      Assn.free (hBk + 5 + (C_B.m + C_B.m)) (capE + capE - (C_B.m + C_B.m)) =
      Assn.list (hBk + 5) (Wram.padList (capE + capE) (edgeCells C_B.edges)) by
    unfold Wram.padList Assn.free; rw [hcrE_len, Assn.list_append, hcrE_len])
  -- Prepare `oejPtr` for `cylTorsoLoop`.
  sep_apply (congrArg (fun a => Assn.free a capE) hoej_eq.symm)
  have hoej_init : Assn.free oejPtr capE =
      Assn.list oejPtr (Wram.padList capE (List.replicate C_B.m 0)) := by
    unfold Wram.padList Assn.free
    rw [List.length_replicate, ← List.replicate_add]
    have h1 : C_B.m + (capE - C_B.m) = capE := by dsimp only [capE]; wr_omega
    rw [h1]
  sep_apply hoej_init
  have hNlt_emb : ∀ c < numC, ∀ x ∈ N c, x < embRList.length := fun c hc x hx => by
    rw [hemb_len]; exact ((hComp.2.2.2.2.2.2.2 c hc).2 x).mp hx |>.1
  have hcap_loop : C_B.m + 9 * numC ≤ capE := by dsimp only [capE]; wr_omega
  sep_step from (C_B, numC, N, embRList, capE) -- d1 := loopP(...)
  -- Congruence `embRList.getD · 0` = `id` on `compactGraph`.
  have hT_congr : compactGraph C_B numC N (fun x => embRList.getD x 0) (torsoRep N) =
      compactGraph C_B numC N id (torsoRep N) :=
    cylTorso_embR_congr hnB hComp
  generalize hT_def : compactGraph C_B numC N id (torsoRep N) = T
  rw [hT_def] at hT_congr
  sep_apply (congrArg (fun g0 : Graph => Assn.list (hBk + 5) (Wram.padList (capE + capE) (edgeCells g0.edges))) hT_congr)
  sep_apply (congrArg (fun g0 : Graph => (hBk + 1 ↦ g0.m)) hT_congr)
  have hTn_eq : T.n = C_B.n := by rw [← hT_def]; exact torso_compactGraph_n C_B numC N
  have hTm_le_3 : T.m ≤ C_B.m + 3 * numC := by rw [← hT_def]; exact torso_compactGraph_m_le hN3
  have hTm_le_capE : T.m ≤ capE := by dsimp only [capE]; wr_omega
  have hOE_le_Tm : origE.length ≤ T.m := by
    rw [hOE_len, ← hT_def]; change C_B.m ≤ (compactEdgesPrefix C_B N id (torsoRep N) numC).length
    rw [cylEdgeOff_eq_length]; exact cylEdgeOff_mono C_B (torsoRep N) (Nat.zero_le _)
  have hu_emit_le : cylEmitLiftSpace J.n J.m numC (start N numC) T.m ≤ u_emitMax := by
    dsimp only [u_emitMax, cylEmitLiftSpace]; wr_linarith only [hTm_le_capE]
  have hrem_emit : u_emitMax + r =
      cylEmitLiftSpace J.n J.m numC (start N numC) T.m +
        ((u_emitMax - cylEmitLiftSpace J.n J.m numC (start N numC) T.m) + r) := by
    have := Nat.add_sub_of_le hu_emit_le; wr_linarith only [this]
  sep_apply (congrArg (fun a => (hBk + 2 ↦ a)) hhpEnd_eq)
  sep_apply (congrArg (Assn.free hpEnd) hrem_emit)
  sep_apply (congrArg (fun n => (hBk ↦ n)) hTn_eq.symm)
  have hst5_lt : hBk + 5 < 2 ^ w := by wr_linarith only [hfit_all]
  have hovj_lt' : ovjPtr < 2 ^ w := by wr_linarith only [hovj_eq, hfit_all]
  have hoej_lt' : oejPtr < 2 ^ w := by wr_linarith only [hoej_eq, hfit_all]
  have hTn_lt' : T.n < 2 ^ w := by wr_linarith only [hTn_eq, hfit_all]
  have hhp_emit_fit : hpEnd + cylEmitLiftSpace J.n J.m numC (start N numC) T.m +
      ((u_emitMax - cylEmitLiftSpace J.n J.m numC (start N numC) T.m) + r) < 2 ^ w := by
    dsimp only [hpEnd]; wr_linarith only [hrem_emit, hfit_all]
  sep_step from (J, T, numC, L, N, origE, hpEnd,
      (u_emitMax - cylEmitLiftSpace J.n J.m numC (start N numC) T.m) + r) -- endHp := emitLiftP(...)
  -- Pack output heap via `cylTorsoPhase2_pack`.
  sep_apply (congrArg (fun a => Assn.free a C_B.n) hovj_eq.symm)
  have hovj_eq_list : Assn.free ovjPtr C_B.n = Assn.list ovjPtr (cylOwnerVJ C_B.n numC N (torsoRep N)) := by
    rw [cylOwnerVJ_torso]; rfl
  sep_apply hovj_eq_list
  have hoej_len_T : (cylOwnerEJ C_B.m numC (torsoRep N)).length = T.m := by
    rw [length_cylOwnerEJ, ← cylEdgeOff_eq_length C_B N id (torsoRep N) numC, ← hT_def]; rfl
  sep_apply cylTorsoPhase2_pack hovj_eq hTm_le_capE hoej_len_T
  let endHp' := hpEnd + (1 + numC + start N numC) + J.n + J.m + T.m
  have hfree_gc : Assn.free endHp' ((u_emitMax - cylEmitLiftSpace J.n J.m numC (start N numC) T.m) + r) ≤
      Assn.free endHp' r * Assn.gc := by
    rw [show (u_emitMax - cylEmitLiftSpace J.n J.m numC (start N numC) T.m) + r =
        r + (u_emitMax - cylEmitLiftSpace J.n J.m numC (start N numC) T.m) by ring,
      free_split]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
  sep_apply hfree_gc
  subst hovj_eq hoej_eq
  rw [← hT_def] at hTn_eq hTm_le_capE hOE_le_Tm ⊢
  sep_step -- return endHp
  · unfold cylTorsoPhase2Cost; rw [hOE_len]; push_cast; wr_linarith

/-- Top-level clique-torso builder on relabeled `(J_σ, Ω_T)` with 4-linked bag `Finset.range nB`,
returning `endHp` and storing the 10-word `LiftPtrs` header at `hdrPtr`. -/
wram_def cylTorsoBuild (ph1P ph2P : ℕ) (jPtr, omPtr, nB, hdrPtr, hp) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  numC := ph1P(jPtr, n, m, nB, hp)
  n2 := n + n
  m2g := m + m
  hInd := hp + n2 + 1 + m2g + m2g
  hEmb := hInd + 2 + m2g + n2 + m
  hOff := hEmb + n
  hBk := hOff + n2 + n2 + m2g + 2
  crN := mem[hInd]
  crM := mem[hInd + 1]
  endHp := ph2P(jPtr, n, m, crN, crM, hInd + 2, hInd + 2 + m2g + n, hEmb, hOff, numC, omPtr, hdrPtr, hBk)
  return endHp
}

/-- Linear space/time budget of `cylTorsoBuild` (`O(J.size + 1)`). -/
def cylTorsoBuildSpace (sz : ℕ) : ℕ := 60 * sz + 20

def cylTorsoBuildCost (sz : ℕ) : ℕ := 4000 * sz + 1500

def cylTorsoBuildSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (J, Ω_T, nB, r) args =>
    ⨆ (jPtr : ℕ) (omPtr : ℕ) (hdrPtr : ℕ) (hp : ℕ),
    ⌜args = [jPtr, omPtr, nB, hdrPtr, hp] ∧
      (Society.mk J Ω_T).IsValid ∧ nB ≤ J.n ∧
      IsLinkedBag J Ω_T.toFinset (Finset.range nB) 4 ∧
      jPtr + J.encode.length < 2 ^ w ∧
      omPtr + (encList Ω_T).length < 2 ^ w ∧
      hdrPtr + 10 < 2 ^ w ∧
      hp + cylTorsoBuildSpace J.size + r < 2 ^ w⌝ *
    Assn.list jPtr J.encode *
    Assn.free hdrPtr 10 *
    Assn.free hp (cylTorsoBuildSpace J.size + r) *
    $ (cylTorsoBuildCost J.size : ℤ)
  post := fun (J, Ω_T, nB, r) args v =>
    ⨆ (jPtr : ℕ) (omPtr : ℕ) (hdrPtr : ℕ) (hp : ℕ)
      (T : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ) (hBk : ℕ),
    let C_B := Wram.inducedGraph J (cylPrefixMarks nB J.n)
    let origE := Wram.inducedOrigE J (cylPrefixMarks nB J.n)
    let capE := J.m + 9 * J.n
    let ovjPtr := hBk + 5 + (capE + capE)
    let oejPtr := ovjPtr + C_B.n
    let hpEnd := oejPtr + capE
    let pLen := 1 + numC + start N numC
    let ptrs : LiftPtrs := ⟨jPtr, hBk + 3, omPtr, hpEnd, hpEnd + pLen, ovjPtr,
      hpEnd + pLen + J.n, oejPtr, hpEnd + pLen + J.n + J.m, 0⟩
    ⌜args = [jPtr, omPtr, nB, hdrPtr, hp] ∧
      CylTorsoProps nB J Ω_T T numC L N ∧
      T.m ≤ capE ∧
      hp ≤ hBk ∧ hBk + 3 + T.encode.length ≤ ovjPtr ∧
      ovjPtr + T.n = oejPtr ∧ oejPtr + capE = hpEnd ∧
      v = hpEnd + pLen + J.n + J.m + T.m ∧
      v ≤ hp + cylTorsoBuildSpace J.size⌝ *
    Assn.list jPtr J.encode *
    Assn.list hdrPtr ptrs.toList *
    cylTorsoScrAssn hp hBk hBk T.encode.length ovjPtr oejPtr capE T.m *
    Assn.list (hBk + 3) T.encode *
    cylLiftLiveAssn hpEnd pLen J.n J.m ovjPtr oejPtr
      (cylPortsList numC N) (cylOwnerVG L numC) (cylOwnerVJ C_B.n numC N (torsoRep N))
      (cylOwnerEG J L numC) (cylOwnerEJ C_B.m numC (torsoRep N)) (cylBaseJtoG origE T.m) *
    Assn.free v r

private lemma cylTorso_pack_scr {hp hBk tEncLen ovjPtr oejPtr capE tM : ℕ} :
    Assn.block hp (hBk - hp) *
    Assn.block hBk 3 *
    Assn.block (hBk + 3 + tEncLen) (ovjPtr - (hBk + 3 + tEncLen)) *
    Assn.block (oejPtr + tM) (capE - tM) ≤
    cylTorsoScrAssn hp hBk hBk tEncLen ovjPtr oejPtr capE tM := by
  unfold cylTorsoScrAssn
  have h1 : hBk + 3 - hBk = 3 := by wr_omega
  rw [h1]

private lemma cylTorsoPhase1_rew {a1 b1 a2 b2 a3 b3 gN gM numC : ℕ} {C_B : Graph}
    {origE embR L : List ℕ} {N : ℕ → List ℕ}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    (a1 ↦ C_B.n) * (a1 + 1 ↦ C_B.m) * Assn.list (a1 + 2) (edgeCells C_B.edges) *
    Assn.list (a1 + 2 + (gM + gM) + gN) origE *
    Assn.list a2 embR * Assn.list a3 L * Assn.adj (a3 + gN) (a3 + gN + gN + 1) numC N =
    (b1 ↦ C_B.n) * (b1 + 1 ↦ C_B.m) * Assn.list (b1 + 2) (edgeCells C_B.edges) *
    Assn.list (b1 + 2 + (gM + gM) + gN) origE *
    Assn.list b2 embR * Assn.list b3 L * Assn.adj (b3 + gN) (b3 + gN + gN + 1) numC N := by
  subst h1 h2 h3; rfl

theorem cylTorsoBuild_meets {w : ℕ} {p : Program} {f ph1P ph2P : ℕ}
    (hp_proc : p.procs[f]? = some (cylTorsoBuild ph1P ph2P))
    (hph1 : Meets w p ph1P (cylCompactPhase1Spec w))
    (hph2 : Meets w p ph2P (cylTorsoPhase2Spec w)) :
    Meets w p f (cylTorsoBuildSpec w) := by
  sep_enter ⟨J, Ω_T, nB, r⟩ with hSJ hnB hLinked hjFit homFit hhdrFit hhpFit
  have hJ : J.IsValid := hSJ.1
  have hJsz : J.size = J.n + J.m := rfl
  have hw2 : 2 < 2 ^ w := by unfold cylTorsoBuildSpace at hhpFit; wr_omega
  have hph1_le : cylPhase1Space J.n J.m ≤ cylTorsoBuildSpace J.size := by
    unfold cylPhase1Space cylTorsoBuildSpace; rw [hJsz]; wr_omega
  have hph1_pre_fit : hp + cylPhase1Space J.n J.m < 2 ^ w := by wr_linarith only [hph1_le, hhpFit]
  sep_apply Wram.list_encode_eq jPtr J
  sep_step -- n := mem[jPtr]
  sep_step -- m := mem[jPtr + 1]
  sep_apply (Wram.list_encode_eq jPtr J).symm
  have hsp1_eq : cylTorsoBuildSpace J.size + r =
      cylPhase1Space J.n J.m + ((cylTorsoBuildSpace J.size - cylPhase1Space J.n J.m) + r) := by
    have := Nat.add_sub_of_le hph1_le; wr_linarith only [this]
  sep_apply (congrArg (Assn.free hp) hsp1_eq)
  sep_apply free_split hp (cylPhase1Space J.n J.m) _
  sep_step from (J, nB, hp) with hComp hstartN -- numC := ph1P(...)
  generalize hCB_def : Wram.inducedGraph J (cylPrefixMarks nB J.n) = C_B
  generalize hOE_def : Wram.inducedOrigE J (cylPrefixMarks nB J.n) = origE
  generalize hemb_def : embRListStep (List.range nB) J.n nB = embRList
  have hCB_n : C_B.n = nB := by rw [← hCB_def]; exact inducedGraph_cylPrefixMarks_n hnB
  have hCB_m_le : C_B.m ≤ J.m := by
    rw [← hCB_def]; change (Wram.subGraph J _ _).m ≤ J.m; rw [Wram.subGraph_m]; exact Wram.subOrigE_length_le J _
  have hOE_len : origE.length = C_B.m := by
    rw [← hCB_def, ← hOE_def]; change (Wram.subOrigE J _).length = (Wram.subGraph J _ _).m; rw [Wram.subGraph_m]
  have hemb_len : embRList.length = J.n := by rw [← hemb_def]; exact length_embRListStep _ J.n nB
  have hnumC_le : numC ≤ J.n := hComp.2.1
  have hL_len : L.length = J.n := hComp.1
  have hN3 : ∀ c < numC, (N c).length ≤ 3 := compOff_port_len_le_3 hLinked hComp
  have hph1_fit : hp + J.n + (J.n + 1 + (J.m + J.m) + (J.m + J.m)) +
      (1 + 1 + (J.m + J.m) + J.n + J.m + J.n) + J.n +
      (J.n + (J.n + 1) + (J.m + J.m) + J.n + J.n + 1) < 2 ^ w := by
    unfold cylPhase1Space at hph1_le; wr_linarith only [hph1_le, hhpFit]
  sep_step -- n2 := n + n
  sep_step -- m2g := m + m
  have hhInd_lt : hp + n2 + 1 + m2g + m2g < 2 ^ w := by wr_linarith only [hn2, hm2g, hph1_fit]
  sep_step -- hInd
  have hhInd_eq : hInd = hp + J.n + (J.n + 1 + (J.m + J.m) + (J.m + J.m)) := by wr_linarith only [hhInd, hn2, hm2g]
  have hhEmb_lt : hInd + 2 + m2g + n2 + J.m < 2 ^ w := by wr_linarith only [hhInd_eq, hn2, hm2g, hph1_fit]
  sep_step -- hEmb
  have hhEmb_eq : hEmb = hp + J.n + (J.n + 1 + (J.m + J.m) + (J.m + J.m)) +
      (1 + 1 + (J.m + J.m) + J.n + J.m + J.n) := by wr_linarith only [hhEmb, hhInd_eq, hn2, hm2g]
  have hhOff_lt : hEmb + J.n < 2 ^ w := by wr_linarith only [hhEmb_eq, hph1_fit]
  sep_step -- hOff
  have hhOff_eq : hOff = hp + J.n + (J.n + 1 + (J.m + J.m) + (J.m + J.m)) +
      (1 + 1 + (J.m + J.m) + J.n + J.m + J.n) + J.n := by wr_linarith only [hhOff, hhEmb_eq]
  have hhBk_lt : hOff + n2 + n2 + m2g + 2 < 2 ^ w := by wr_linarith only [hhOff_eq, hn2, hm2g, hph1_fit]
  sep_step -- hBk
  have hhBk_eq : hBk = hp + cylPhase1Space J.n J.m := by
    unfold cylPhase1Space; wr_linarith only [hhBk, hhOff_eq, hn2, hm2g]
  sep_apply cylTorsoPhase1_rew (C_B := C_B) (origE := origE) (embR := embRList) (L := L) (N := N)
    hhInd_eq.symm hhEmb_eq.symm hhOff_eq.symm
  sep_step; sep_step -- crN, crM
  let capE := J.m + 9 * J.n
  let u_ph2 := cylTorsoPhase2Space J.n J.m C_B.n
  let u_emitMax := cylEmitLiftSpace J.n J.m numC (start N numC) capE
  have htot_sp : cylPhase1Space J.n J.m + u_ph2 + u_emitMax ≤ cylTorsoBuildSpace J.size := by
    dsimp only [u_ph2, u_emitMax, capE]
    unfold cylPhase1Space cylTorsoPhase2Space cylEmitLiftSpace cylTorsoBuildSpace
    dsimp only; rw [hJsz]; wr_omega
  let tailSp := cylTorsoBuildSpace J.size - cylPhase1Space J.n J.m - u_ph2 - u_emitMax
  have hrem_split : (cylTorsoBuildSpace J.size - cylPhase1Space J.n J.m) + r =
      (u_ph2 + u_emitMax) + (tailSp + r) := by
    dsimp only [tailSp]; wr_omega
  have hph2_fit : hBk + (cylTorsoPhase2Space J.n J.m C_B.n +
      cylEmitLiftSpace J.n J.m numC (start N numC) (J.m + 9 * J.n)) + (tailSp + r) < 2 ^ w := by
    dsimp only [u_ph2, u_emitMax, capE] at hrem_split; wr_linarith only [hhBk_eq, hsp1_eq, hrem_split, hhpFit]
  have hhInd2_lt : hInd + 2 < 2 ^ w := by wr_linarith only [hhInd_eq, hph1_fit]
  have hhInd2mn_lt : hInd + 2 + m2g + J.n < 2 ^ w := by wr_linarith only [hhInd_eq, hm2g, hph1_fit]
  have hoe_fit : hInd + 2 + m2g + J.n + origE.length < 2 ^ w := by
    wr_linarith only [hhInd_eq, hm2g, hOE_len, hCB_m_le, hph1_fit]
  have hoff_fit : hOff + J.n + J.n + 1 + start N numC < 2 ^ w := by
    wr_linarith only [hhOff_eq, hstartN, hph1_fit]
  have hom_lt : omPtr < 2 ^ w := by wr_linarith only [homFit]
  sep_apply (congrArg (fun a => Assn.free a ((cylTorsoBuildSpace J.size - cylPhase1Space J.n J.m) + r)) hhBk_eq.symm)
  sep_apply (congrArg (Assn.free hBk) hrem_split)
  sep_apply (congrArg (fun a => Assn.list (hInd + 2 + a + J.n) origE) (show J.m + J.m = m2g by wr_linarith only [hm2g]))
  dsimp only [u_ph2, u_emitMax, capE]
  sep_step from (J, C_B, nB, numC, L, N, origE, hBk, tailSp + r)
    with hTn_eq hTm_le_capE hOE_le_Tm hend_eq -- endHp := ph2P(...)
  sep_apply (congrArg (fun a => Assn.list (hInd + 2 + a + J.n) origE) (show m2g = J.m + J.m by wr_linarith only [hm2g]))
  sep_apply cylTorsoPhase1_rew (C_B := C_B) (origE := origE) (embR := embRList) (L := L) (N := N)
    hhInd_eq hhEmb_eq hhOff_eq
  sep_apply cylPhase1_collapse hCB_m_le (by wr_linarith only [hOE_len, hCB_m_le]) hemb_len hL_len hnumC_le hstartN
  sep_apply (congrArg (Assn.block hp) (show cylPhase1Space J.n J.m = hBk - hp by
    exact Nat.eq_sub_of_add_eq (by wr_linarith only [hhBk_eq])))
  generalize hT_def : compactGraph C_B numC N id (torsoRep N) = T
  rw [hT_def] at hTn_eq hTm_le_capE hOE_le_Tm hend_eq
  sep_apply cylTorso_pack_scr
  have hfree_gc : Assn.free endHp (tailSp + r) ≤ Assn.free endHp r * Assn.gc := by
    rw [show tailSp + r = r + tailSp by ring, free_split]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _).le_gc
  sep_apply hfree_gc
  have hTenc_len : T.encode.length = 2 + (T.m + T.m) := by rw [graph_encode_length T]; ring
  have hProps : CylTorsoProps nB J Ω_T T numC L N := by
    rw [← hT_def, ← hCB_def]
    exact mk_cylTorsoProps hJ hnB hLinked hComp hstartN
  have hBk_ge : hp ≤ hBk := by wr_linarith only [hhBk_eq]
  have hovj_ge : hBk + 3 + T.encode.length ≤ hBk + 5 + (capE + capE) := by
    dsimp only [capE]; wr_omega
  have hoej_eq' : hBk + 5 + (capE + capE) + T.n = hBk + 5 + (capE + capE) + C_B.n := by wr_omega
  have hend_le : endHp ≤ hp + cylTorsoBuildSpace J.size := by
    have h1 : endHp ≤ hp + cylPhase1Space J.n J.m + u_ph2 + u_emitMax := by
      dsimp only [u_ph2, u_emitMax, cylTorsoPhase2Space, cylEmitLiftSpace, capE]
      wr_linarith only [hend_eq, hhBk_eq, hTm_le_capE]
    wr_linarith only [h1, htot_sp]
  have htot_ct : cylPhase1Cost J.n J.m + cylTorsoPhase2Cost J.n J.m C_B.m numC (start N numC) + 150 ≤
      cylTorsoBuildCost J.size := by
    unfold cylPhase1Cost cylTorsoPhase2Cost cylEmitLiftCost cylTorsoBuildCost
      Wram.incBuildCost Wram.inducedSubgraphCost Wram.compOffCost
    rw [hJsz]; wr_omega
  rw [← hCB_def] at hoej_eq' htot_ct ⊢
  rw [← hOE_def]
  sep_step -- return endHp

/-! ## Section 4: `cylEmitPadSociety` — emit `(Society.mk (padLoops T Ω_T pad) Ω_T).encode` -/

/-- Emit `(Society.mk (padLoops T Ω_T pad) Ω_T).encode` at `dst`, where
`pad = minSz - (T.n + T.m)` (`0` when `minSz ≤ T.n + T.m`). Returns the end pointer
`dst + (Society.mk (padLoops T Ω_T pad) Ω_T).encode.length`. -/
wram_def cylEmitPadSociety (copyP : ℕ) (tPtr, omPtr, minSz, dst) {
  tN := mem[tPtr]
  tM := mem[tPtr + 1]
  sz := tN + tM
  pad := 0
  if sz < minSz {
    pad := minSz - sz
  }
  mem[dst] := tN
  mem[dst + 1] := tM + pad
  tM2 := tM + tM
  d1 := copyP(tPtr + 2, dst + 2, tM2)
  w0 := mem[omPtr + 1]
  eEnd := dst + 2 + tM2
  for i in 0 .. pad {
    mem[eEnd + i + i] := w0
    mem[eEnd + i + i + 1] := w0
  }
  omLen := mem[omPtr]
  omDst := eEnd + pad + pad
  d2 := copyP(omPtr, omDst, omLen + 1)
  return omDst + omLen + 1
}

/-- Number of padding loops needed so `(padLoops T Ω pad).size ≥ minSz`. -/
def cylPadCount (T : Graph) (minSz : ℕ) : ℕ :=
  minSz - T.size

theorem cylPadCount_size_ge (T : Graph) (Ω : List ℕ) (minSz : ℕ) :
    minSz ≤ (padLoops T Ω (cylPadCount T minSz)).size := by
  unfold Graph.size cylPadCount
  rw [padLoops_m]
  simp only [padLoops, Graph.size]; wr_omega

def cylEmitPadSocietySpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (T, Ω, minSz, r) args =>
    ⨆ (tPtr : ℕ) (omPtr : ℕ) (dst : ℕ),
    let pad := cylPadCount T minSz
    let S_pad : Society := ⟨padLoops T Ω pad, Ω⟩
    ⌜args = [tPtr, omPtr, minSz, dst] ∧
      (Society.mk T Ω).IsValid ∧ 0 < Ω.length ∧
      tPtr + T.encode.length < 2 ^ w ∧
      omPtr + (encList Ω).length < 2 ^ w ∧
      minSz < 2 ^ w ∧ T.size < 2 ^ w ∧
      dst + S_pad.encode.length + r < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list tPtr T.encode *
    Assn.list omPtr (encList Ω) *
    Assn.free dst (S_pad.encode.length + r) *
    $ ((50 * T.m + 50 * pad + 25 * Ω.length + 220 : ℕ) : ℤ)
  post := fun (T, Ω, minSz, r) args v =>
    ⨆ (tPtr : ℕ) (omPtr : ℕ) (dst : ℕ),
    let pad := cylPadCount T minSz
    let S_pad : Society := ⟨padLoops T Ω pad, Ω⟩
    ⌜args = [tPtr, omPtr, minSz, dst] ∧ v = dst + S_pad.encode.length⌝ *
    Assn.list tPtr T.encode *
    Assn.list omPtr (encList Ω) *
    Assn.list dst S_pad.encode *
    Assn.free v r

private lemma padList_set_two_loop {cap k : ℕ} (hk : k < cap) (w0 : ℕ) :
    ((Wram.padList (cap + cap) (edgeCells (List.replicate k (w0, w0)))).set (k + k) w0).set
      (k + k + 1) w0 =
    Wram.padList (cap + cap) (edgeCells (List.replicate (k + 1) (w0, w0))) := by
  have h1 := Wram.padList_set_two (cap := cap) (es := List.replicate k (w0, w0))
    (by simp [hk]) w0 w0
  simp only [List.length_replicate] at h1
  simpa [edgeCells, List.flatMap_append, List.replicate_succ'] using h1

theorem cylEmitPadSociety_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp_proc : p.procs[f]? = some (cylEmitPadSociety copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f (cylEmitPadSocietySpec w) := by
  sep_enter ⟨T, Ω, minSz, r⟩ with hST hΩ_pos htFit homFit hminFit hTszFit hdstFit hw1
  wr_set pad := cylPadCount T minSz
  wr_set S_pad : Society := ⟨padLoops T Ω pad, Ω⟩
  have hTp_m : (padLoops T Ω pad).m = T.m + pad := padLoops_m T Ω pad
  have hSp_len : S_pad.encode.length = 2 + (T.m + T.m) + (pad + pad) + (Ω.length + 1) := by
    simp only [S_pad, Society.encode, List.length_append, graph_encode_length, hTp_m,
      encList, List.length_cons]
    ring
  have hdst_all : dst + 2 + (T.m + T.m) + (pad + pad) + (Ω.length + 1) + r < 2 ^ w := by
    rw [hSp_len] at hdstFit; wr_omega
  have ht2 : tPtr + 2 < 2 ^ w := by have := graph_encode_length T; wr_omega
  -- Split `Assn.free dst (S_pad.encode.length + r)`
  have hsp_split : S_pad.encode.length + r =
      2 + ((T.m + T.m) + ((pad + pad) + ((Ω.length + 1) + r))) := by
    rw [hSp_len]; ring
  sep_apply (congrArg (Assn.free dst) hsp_split)
  sep_apply free_split dst 2 _
  sep_apply free_split (dst + 2) (T.m + T.m) _
  sep_apply free_split (dst + 2 + (T.m + T.m)) (pad + pad) _
  sep_apply free_split (dst + 2 + (T.m + T.m) + (pad + pad)) (Ω.length + 1) r
  have h2_eq : Assn.free dst 2 = (dst ↦ 0) * (dst + 1 ↦ 0) := by simp [Assn.free, Assn.list]
  sep_apply h2_eq
  sep_apply Wram.list_encode_eq tPtr T
  sep_step -- tN := mem[tPtr]
  sep_step -- tM := mem[tPtr + 1]
  sep_step -- sz := tN + tM
  sep_step -- pad := 0
  sep_step -- if sz < minSz
  · sep_step -- pad := minSz - sz
    have hpad_eq : minSz - (T.n + T.m) = pad := by dsimp only [pad, cylPadCount, Graph.size]
    sep_step; sep_step; sep_step -- mem[dst], mem[dst+1], tM2
    sep_apply (congrArg (fun v => (dst + 1 ↦ T.m + v)) hpad_eq)
    sep_apply (show Assn.free (dst + 2) (T.m + T.m) = Assn.list (dst + 2) (List.replicate (T.m + T.m) 0) from rfl)
    have htE_len : (edgeCells T.edges).length = T.m + T.m := length_edgeCells _
    sep_step from (edgeCells T.edges, List.replicate (T.m + T.m) 0) -- d1 := copyP(...)
    sep_apply (Wram.list_encode_eq tPtr T).symm
    have hom_len1 : 1 < (encList Ω).length := by simp [encList]; wr_omega
    have hom_get1 : (encList Ω)[1]'hom_len1 = Ω.getD 0 0 := by
      simp only [encList, List.getElem_cons_succ]
      exact (List.getD_eq_getElem Ω 0 hΩ_pos).symm
    sep_step -- w0 := mem[omPtr + 1]
    rw [hom_get1] at hw0; subst hw0
    sep_step -- eEnd := dst + 2 + tM2
    have heEnd_eq : eEnd = dst + 2 + (T.m + T.m) := by wr_omega
    sep_apply (congrArg (fun a => Assn.free a (pad + pad)) heEnd_eq.symm)
    sep_apply (show Assn.free eEnd (pad + pad) =
        Assn.list eEnd (Wram.padList (pad + pad) (edgeCells (List.replicate 0 (Ω.getD 0 0, Ω.getD 0 0)))) by
      simp [Assn.free, Wram.padList, edgeCells])
    sep_for fun i =>
      ⟨[tPtr, omPtr, minSz, dst, T.n, T.m, sz, pad, tM2, 0, Ω.getD 0 0, eEnd, i, 0, 0, 0],
       i ≤ pad, 30 * (pad - i) + 30 + (17 * (Ω.length + 1) + 10) + 40,
       [Assn.list tPtr T.encode, Assn.list omPtr (encList Ω),
        (dst ↦ T.n), (dst + 1 ↦ T.m + pad),
        Assn.list (dst + 2) (edgeCells T.edges),
        Assn.list eEnd (Wram.padList (pad + pad) (edgeCells (List.replicate i (Ω.getD 0 0, Ω.getD 0 0)))),
        Assn.free (dst + 2 + (T.m + T.m) + (pad + pad)) (Ω.length + 1),
        Assn.free (dst + 2 + (T.m + T.m) + (pad + pad) + (Ω.length + 1)) r]⟩
    · have hhi' : i < pad := by wr_omega
      have hpad_len : (Wram.padList (pad + pad)
          (edgeCells (List.replicate i (Ω.getD 0 0, Ω.getD 0 0)))).length = pad + pad :=
        Wram.length_padList (by rw [length_edgeCells, List.length_replicate]; wr_omega)
      sep_step; sep_step
      exact padList_set_two_loop hhi' (Ω.getD 0 0)
    · have hfull_pad : Wram.padList (pad + pad) (edgeCells (List.replicate pad (Ω.getD 0 0, Ω.getD 0 0))) =
          edgeCells (List.replicate pad (Ω.getD 0 0, Ω.getD 0 0)) := by
        unfold Wram.padList
        rw [length_edgeCells, List.length_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
      sep_apply (congrArg (Assn.list eEnd) hfull_pad)
      sep_step -- omLen := mem[omPtr]
      have hom_eq : omLen = Ω.length := by simpa [encList] using homLen
      subst hom_eq
      sep_step -- omDst := eEnd + pad + pad
      have homDst_eq : omDst = dst + 2 + (T.m + T.m) + (pad + pad) := by wr_omega
      sep_apply (congrArg (fun a => Assn.free a (Ω.length + 1)) homDst_eq.symm)
      sep_apply (show Assn.free omDst (Ω.length + 1) = Assn.list omDst (List.replicate (Ω.length + 1) 0) from rfl)
      have henc_len : (encList Ω).length = Ω.length + 1 := by simp [encList]
      sep_step from (encList Ω, List.replicate (Ω.length + 1) 0) -- d2 := copyP(...)
      -- Merge `dst .. omDst + Ω.length + 1` into `Assn.list dst S_pad.encode`.
      sep_apply (congrArg (fun a => Assn.list a (edgeCells (List.replicate pad (Ω.getD 0 0, Ω.getD 0 0)))) heEnd_eq)
      sep_apply (congrArg (fun a => Assn.list a (encList Ω)) homDst_eq)
      have hmerge : (dst ↦ T.n) * (dst + 1 ↦ T.m + pad) *
          Assn.list (dst + 2) (edgeCells T.edges) *
          Assn.list (dst + 2 + (T.m + T.m)) (edgeCells (List.replicate pad (Ω.getD 0 0, Ω.getD 0 0))) *
          Assn.list (dst + 2 + (T.m + T.m) + (pad + pad)) (encList Ω) =
          Assn.list dst S_pad.encode := by
        have h1 : Assn.list (dst + 2) (edgeCells T.edges) *
            Assn.list (dst + 2 + (T.m + T.m)) (edgeCells (List.replicate pad (Ω.getD 0 0, Ω.getD 0 0))) =
            Assn.list (dst + 2) (edgeCells (padLoops T Ω pad).edges) := by
          simp only [padLoops, edgeCells, List.flatMap_append]
          rw [Assn.list_append, ← htE_len]; rfl
        have h2 : (dst ↦ T.n) * (dst + 1 ↦ T.m + pad) *
            Assn.list (dst + 2) (edgeCells (padLoops T Ω pad).edges) =
            Assn.list dst (padLoops T Ω pad).encode := by
          rw [Wram.list_encode_eq dst (padLoops T Ω pad), hTp_m]; rfl
        calc _ = ((dst ↦ T.n) * (dst + 1 ↦ T.m + pad) *
                  (Assn.list (dst + 2) (edgeCells T.edges) *
                   Assn.list (dst + 2 + (T.m + T.m)) (edgeCells (List.replicate pad (Ω.getD 0 0, Ω.getD 0 0))))) *
                  Assn.list (dst + 2 + (T.m + T.m) + (pad + pad)) (encList Ω) := by ac_rfl
          _ = Assn.list dst (padLoops T Ω pad).encode *
                  Assn.list (dst + (padLoops T Ω pad).encode.length) (encList Ω) := by
                rw [h1, h2, graph_encode_length, hTp_m]; congr 2; ring
          _ = Assn.list dst S_pad.encode := by
                unfold S_pad Society.encode; rw [Assn.list_append]
      sep_apply hmerge
      have hret_eq : omDst + Ω.length + 1 = dst + S_pad.encode.length := by wr_omega
      sep_apply (congrArg (fun a => Assn.free a r) (show dst + 2 + (T.m + T.m) + (pad + pad) + (Ω.length + 1) =
        dst + S_pad.encode.length by wr_omega))
      sep_step -- return omDst + omLen + 1
  · have hpad0 : pad = 0 := by dsimp only [pad, cylPadCount, Graph.size]; wr_omega
    sep_step; sep_step; sep_step; sep_step -- skip, mem[dst], mem[dst+1], tM2
    sep_apply (show Assn.free (dst + 2) (T.m + T.m) = Assn.list (dst + 2) (List.replicate (T.m + T.m) 0) from rfl)
    have htE_len : (edgeCells T.edges).length = T.m + T.m := length_edgeCells _
    sep_step from (edgeCells T.edges, List.replicate (T.m + T.m) 0) -- d1 := copyP(...)
    sep_apply (Wram.list_encode_eq tPtr T).symm
    have hom_len1 : 1 < (encList Ω).length := by simp [encList]; wr_omega
    have hom_get1 : (encList Ω)[1]'hom_len1 = Ω.getD 0 0 := by
      simp only [encList, List.getElem_cons_succ]
      exact (List.getD_eq_getElem Ω 0 hΩ_pos).symm
    sep_step -- w0
    sep_step -- eEnd
    have heEnd_eq : eEnd = dst + 2 + (T.m + T.m) := by wr_omega
    -- `pad = 0`, so the `for i in 0 .. 0` loop runs 0 times!
    sep_for fun i =>
      ⟨[tPtr, omPtr, minSz, dst, T.n, T.m, sz, 0, tM2, 0, w0, eEnd, i, 0, 0, 0],
       i ≤ 0, (17 * (Ω.length + 1) + 10) + 80,
       [Assn.list tPtr T.encode, Assn.list omPtr (encList Ω),
        (dst ↦ T.n), (dst + 1 ↦ T.m + 0),
        Assn.list (dst + 2) (edgeCells T.edges),
        Assn.free (dst + 2 + (T.m + T.m)) (pad + pad),
        Assn.free (dst + 2 + (T.m + T.m) + (pad + pad)) (Ω.length + 1),
        Assn.free (dst + 2 + (T.m + T.m) + (pad + pad) + (Ω.length + 1)) r]⟩
    · wr_omega
    · sep_step -- omLen
      have hom_eq : omLen = Ω.length := by simpa [encList] using homLen
      subst hom_eq
      sep_step -- omDst := eEnd + 0 + 0
      have homDst_eq : omDst = dst + 2 + (T.m + T.m) + (pad + pad) := by wr_omega
      sep_apply (congrArg (fun a => Assn.free a (Ω.length + 1)) homDst_eq.symm)
      sep_apply (show Assn.free omDst (Ω.length + 1) = Assn.list omDst (List.replicate (Ω.length + 1) 0) from rfl)
      have henc_len : (encList Ω).length = Ω.length + 1 := by simp [encList]
      sep_step from (encList Ω, List.replicate (Ω.length + 1) 0)
      sep_apply (congrArg (fun a => Assn.list a (encList Ω)) homDst_eq)
      have hpad_nil : Assn.free (dst + 2 + (T.m + T.m)) (pad + pad) = 1 := by simp [hpad0, Assn.free]
      sep_apply hpad_nil
      have hmerge0 : (dst ↦ T.n) * (dst + 1 ↦ T.m + 0) *
          Assn.list (dst + 2) (edgeCells T.edges) *
          Assn.list (dst + 2 + (T.m + T.m) + (pad + pad)) (encList Ω) =
          Assn.list dst S_pad.encode := by
        have hTp0 : padLoops T Ω pad = T := by simp [padLoops, hpad0]
        have h1 : (dst ↦ T.n) * (dst + 1 ↦ T.m + 0) * Assn.list (dst + 2) (edgeCells T.edges) =
            Assn.list dst T.encode := by
          rw [Nat.add_zero, Wram.list_encode_eq dst T]; rfl
        calc _ = ((dst ↦ T.n) * (dst + 1 ↦ T.m + 0) * Assn.list (dst + 2) (edgeCells T.edges)) *
                  Assn.list (dst + T.encode.length) (encList Ω) := by
                rw [hpad0, graph_encode_length]; congr 2; ring
          _ = Assn.list dst S_pad.encode := by
                rw [h1]; unfold S_pad Society.encode; rw [hTp0, Assn.list_append]
      sep_apply hmerge0
      have hret_eq : omDst + Ω.length + 1 = dst + S_pad.encode.length := by wr_omega
      sep_apply (congrArg (fun a => Assn.free a r) (show dst + 2 + (T.m + T.m) + (pad + pad) + (Ω.length + 1) =
        dst + S_pad.encode.length by wr_omega))
      sep_step -- return omDst + omLen + 1

end

end MinorDecomp

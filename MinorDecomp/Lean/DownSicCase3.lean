module

public import MinorDecomp.Lean.DownSicSplitNode
public import MinorDecomp.Lean.DownWLCase3
import WordRAM.Std.Sort

/-!
# Lemma 9.2 at one node, inside the loop

The program `dwCase3` of Lemma 9.9 takes the number of the procedure that splits a node. With
`scSplitNode` it runs Lemma 9.2 at the node `y`: it reads
`n = |A|` from the degree of `y`, cuts the work areas and the scratch space to size, calls
`scSplitNode`, moves the pointer of the tank past the words it used, and sets `ps[y] = 1` when
`y` was split.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

namespace SBDState

/-- What `scSplitNode` proves about its output: the parts `D` of Lemma 9.2 and the new store. -/
@[expose] def ScSplitOk (w : ℕ) (x : DwSplitIn) (D : List (List ℕ)) (S' : SBDState)
    (nodeOut' : List ℕ) : Prop :=
  D.flatten.Perm (x.S.childArena x.y) ∧ (∀ C ∈ D, C ≠ []) ∧
    (∀ C ∈ D, x.S.hg.toHGraph.IsSemiInternallyConnected C.toFinset) ∧
    (∀ C ∈ D, x.S.hg.toHGraph.bd C.toFinset ⊆ x.S.hg.toHGraph.inc (x.S.parArena x.y)) ∧
    D.length ≤ 2 ^ x.kk ∧
    ((D.length ≤ 1 ∧ S' = x.S) ∨ (2 ≤ D.length ∧ SplitFamilyPost (dwFam x D) S' nodeOut')) ∧
    x.L.AddrsOk S' w

/-- **Lemma 9.2 at one node, in the loop.** `dwCase3` with `scSplitNode` splits `y` by the parts
of Lemma 9.2, takes its scratch space from the tank, and sets `ps[y] = 1` when it split `y`. -/
@[expose] def scCase3Spec (w : ℕ) : Spec DwCase3In where
  pre := fun x args =>
    ⨆ (psP : ℕ) (hpP : ℕ) (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ) (hP : ℕ)
      (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ)
      (o2P : ℕ) (om2P : ℕ) (o0 : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ) (a1 : ℕ)
      (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      ⌜args = [x.L.descP, x.y, psP, x.kk, x.NB, hpP, aP, fP, tP, stP, outP, hP,
          nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        x.S.ValidAdh x.G ∧ x.y < x.S.capN ∧ x.S.nActive.getD x.y 0 = 1 ∧
        x.S.nIsLeaf.getD x.y 0 = 0 ∧ x.y ≠ x.S.root ∧
        (∀ hV : x.S.Valid x.G, hV.toSBD.adhSize ≤ x.kk) ∧ 1 ≤ x.kk ∧
        x.NB = 2 * 2 ^ x.kk ∧
        x.ps.length = x.S.capN ∧ (x.S.childArena x.y).length ≤ x.E ∧
        DwFamCtx w x.S x.y (x.S.childArena x.y).length
          (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)) ∧
        dwBlkWords x.NB x.kk x.E ≤ x.R ∧
        (x.S.nodeHalfEdges x.y).length ≤ x.A0.length ∧ x.E ≤ x.F.length ∧
        x.E ≤ x.T.length ∧ x.E ≤ x.stk.length ∧ x.E ≤ x.o.length ∧
        (x.S.childArena x.y).length ≤ x.nodeOut.length ∧
        lsSumInc x.S.hg.toHGraph (x.S.childArena x.y) ≤ x.vOut.length ∧
        lsSumInc x.S.hg.toHGraph (x.S.childArena x.y) ≤ x.bdOut.length ∧
        lsSumInc x.S.hg.toHGraph (x.S.childArena x.y) ≤ x.gBdOut.length ∧
        2 * lsSumInc x.S.hg.toHGraph (x.S.childArena x.y) ≤ x.touched.length ∧
        (x.S.childArena x.y).length ≤ x.mapOut.length ∧
        x.L.AddrsOk x.S w ∧ x.E + dwBlkWords x.NB x.kk x.E + 23 < 2 ^ w ∧ x.b + x.R < 2 ^ w ∧
        psP + x.S.capN < 2 ^ w ∧ hpP < 2 ^ w ∧
        aP + x.A0.length < 2 ^ w ∧ fP + x.F.length < 2 ^ w ∧ tP + x.T.length < 2 ^ w ∧
        stP + x.stk.length < 2 ^ w ∧ outP + x.o.length + 1 < 2 ^ w ∧ hP + 3 < 2 ^ w ∧
        nodeOutP + x.nodeOut.length < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
        bdOutP + x.bdOut.length < 2 ^ w ∧ gBdOutP + x.gBdOut.length < 2 ^ w ∧
        tcP + x.touched.length < 2 ^ w ∧ moP + x.mapOut.length < 2 ^ w ∧
        ohP + 2 < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
      sbdAssn x.L x.S * Assn.list psP x.ps * (hpP ↦ x.b) * Assn.tank x.b x.R *
      Assn.list aP x.A0 * Assn.list fP x.F * Assn.list tP x.T *
      Assn.list stP x.stk * (outP ↦ o0) * Assn.list (outP + 1) x.o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.list nodeOutP x.nodeOut * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
      Assn.list gBdOutP x.gBdOut * Assn.list tcP x.touched * Assn.list moP x.mapOut *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)
  post := fun x args v =>
    ⨆ (psP : ℕ) (hpP : ℕ) (aP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (outP : ℕ) (hP : ℕ)
      (nodeOutP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (gBdOutP : ℕ) (tcP : ℕ) (moP : ℕ) (ohP : ℕ)
      (o2P : ℕ) (om2P : ℕ) (D : List (List ℕ)) (S' : SBDState) (ps' : List ℕ) (A : List ℕ)
      (F : List ℕ) (T : List ℕ) (stk : List ℕ) (o : List ℕ) (nodeOut' : List ℕ)
      (vOut' : List ℕ) (bdOut' : List ℕ) (gBdOut' : List ℕ) (touched' : List ℕ)
      (mapOut' : List ℕ) (o0 : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (a0 : ℕ) (a1 : ℕ)
      (b0 : ℕ) (b1 : ℕ) (c0 : ℕ) (c1 : ℕ),
      ⌜args = [x.L.descP, x.y, psP, x.kk, x.NB, hpP, aP, fP, tP, stP, outP, hP,
          nodeOutP, vOutP, bdOutP, gBdOutP, tcP, moP, ohP, o2P, om2P] ∧
        v = D.length ∧ ScSplitOk w x.toSplit D S' nodeOut' ∧
        (2 ≤ D.length → ps' = x.ps.set x.y 1) ∧ (D.length ≤ 1 → ps' = x.ps) ∧
        A.length = x.A0.length ∧ F.length = x.F.length ∧ T.length = x.T.length ∧
        stk.length = x.stk.length ∧ o.length = x.o.length ∧
        nodeOut'.length = x.nodeOut.length ∧ vOut'.length = x.vOut.length ∧
        bdOut'.length = x.bdOut.length ∧ gBdOut'.length = x.gBdOut.length ∧
        touched'.length = x.touched.length ∧ mapOut'.length = x.mapOut.length⌝ *
      sbdAssn x.L S' * Assn.list psP ps' *
      (hpP ↦ x.b + dwBlkWords x.NB x.kk (x.S.childArena x.y).length) *
      Assn.tank (x.b + dwBlkWords x.NB x.kk (x.S.childArena x.y).length)
        (x.R - dwBlkWords x.NB x.kk (x.S.childArena x.y).length) *
      Assn.list aP A * Assn.list fP F * Assn.list tP T *
      Assn.list stP stk * (outP ↦ o0) * Assn.list (outP + 1) o *
      (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
      Assn.list nodeOutP nodeOut' * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      Assn.list gBdOutP gBdOut' * Assn.list tcP touched' * Assn.list moP mapOut' *
      (ohP ↦ a0) * (ohP + 1 ↦ a1) * (o2P ↦ b0) * (o2P + 1 ↦ b1) * (om2P ↦ c0) * (om2P + 1 ↦ c1)

set_option maxHeartbeats 2000000 in
theorem scCase3_meets {w : ℕ} {p : Program} {f splitP : ℕ}
    (hp : p.procs[f]? = some (dwCase3 splitP))
    (hsplit : Meets w p splitP ((scSplitNodeSpec w).withCost fun x _ =>
      dwSplitCost x.kk x.kk (x.S.childArena x.y).length
        (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)))) :
    Meets w p f ((scCase3Spec w).withCost fun x _ =>
      dwSplitCost x.kk x.kk (x.S.childArena x.y).length
        (lsSumInc x.S.hg.toHGraph (x.S.childArena x.y)) + 100) := by
  sep_enter ⟨G, L, S, y, kk, NB, E, ps, b, R, A0, F, T, stk, o, nodeOut, vOut, bdOut, gBdOut,
    touched, mapOut⟩ with hVA hyc hya hyl hyr hadh hk1 hNB hps hnE hFam hR hA0 hF hT hstk ho hno hvo
    hbdo hgbdo htc hmo hAd hwE hbR hpsP hhpP haP hfP htP hstP houtP hhP hnoP hvOP hbdOP hgbdOP
    htcP hmoP hohP ho2P hom2P
  have hV := hVA.1
  wr_set nA := (S.childArena y).length with hn_def
  have hlen := childArena_length hV ⟨y, hyc, hya⟩ hyr hyl
  change (S.childArena y).length + 1 = S.nDeg.getD y 0 at hlen
  have hy_d : y < S.nDeg.length := by rw [hV.len_nDeg]; exact hyc
  have hd_g : S.nDeg[y]'hy_d = S.nDeg.getD y 0 := (List.getD_eq_getElem _ _ _).symm
  have hblk := dwBlkWords_mono (NB := NB) (kk := kk) hnE
  have hNB1 : 1 ≤ NB := by rw [hNB]; have := Nat.one_le_two_pow (n := kk); wr_omega
  have hu1 : pwBlk (kk * nA) (kk * nA * kk) ≤ dwBlkWords NB kk nA := by
    unfold dwBlkWords; exact Nat.le_mul_of_pos_left _ hNB1
  have hu2 : 23 * (kk * nA) + 6 * (kk * nA * kk) + 10 = pwBlk (kk * nA) (kk * nA * kk) := rfl
  have hw_sI : kk * nA < 2 ^ w := by unfold pwBlk at hu1; wr_omega
  have hw_sQ : kk * nA * kk < 2 ^ w := by unfold pwBlk at hu1; wr_omega
  have hw_u : 23 * (kk * nA) + 6 * (kk * nA * kk) + 10 < 2 ^ w := by unfold pwBlk at hu1; wr_omega
  have hw_v : NB * (23 * (kk * nA) + 6 * (kk * nA * kk) + 10) < 2 ^ w := by
    rw [hu2]; unfold dwBlkWords at hblk hR; wr_omega
  have hw_bv : b + NB * (23 * (kk * nA) + 6 * (kk * nA * kk) + 10) < 2 ^ w := by
    rw [hu2]; unfold dwBlkWords at hblk hR; wr_omega
  have hD := hAd.descP; have hND := hAd.nDegP
  sep_apply (sbdAssn_unfold L S)
  sep_apply (sbd_list_23_eq L)
  sep_step
  sep_apply (sbd_list_23_eq L).symm
  sep_apply (sbdNodeAssn_unfold L S)
  sep_step; rw [hd_g] at *; try subst d
  sep_apply (sbdNodeAssn_unfold L S).symm
  sep_apply (sbdAssn_unfold L S).symm
  have hdA : S.nDeg.getD y 0 - 1 = nA := by wr_omega
  sep_step; rw [hdA] at *; try subst n
  sep_step; try subst sI
  sep_step; try subst sQ
  sep_step; try subst blkP
  have hnA : nA ≤ E := hnE
  have hsQ : kk * kk * nA = kk * nA * kk := by ring
  have hFl : (F.take nA).length = nA := by rw [List.length_take]; wr_omega
  have hTl : (T.take nA).length = nA := by rw [List.length_take]; wr_omega
  have hSl : (stk.take nA).length = nA := by rw [List.length_take]; wr_omega
  have hOl : (o.take nA).length = nA := by rw [List.length_take]; wr_omega
  have h23 : kk * nA ≤ pwBlk (kk * nA) (kk * nA * kk) := by unfold pwBlk; wr_omega
  have hw1 : nA + kk * nA + 2 < 2 ^ w := by wr_omega
  have hsQ' : kk * kk * (S.childArena y).length ≤ kk * nA * kk := by rw [← hn_def, hsQ]
  have hw_bu : b + NB * pwBlk (kk * nA) (kk * nA * kk) < 2 ^ w := by
    unfold dwBlkWords at hblk hR; wr_omega
  have htank : Assn.tank b R = Assn.tank b (NB * pwBlk (kk * nA) (kk * nA * kk)) *
      Assn.tank (b + dwBlkWords NB kk nA) (R - dwBlkWords NB kk nA) := by
    rw [show NB * pwBlk (kk * nA) (kk * nA * kk) = dwBlkWords NB kk nA from rfl, ← tank_add]
    congr 1; wr_omega
  sep_apply htank
  sep_apply (list_split fP (xs := F) (h := nA) (by wr_omega))
  sep_apply (list_split tP (xs := T) (h := nA) (by wr_omega))
  sep_apply (list_split stP (xs := stk) (h := nA) (by wr_omega))
  sep_apply (list_split (outP + 1) (xs := o) (h := nA) (by wr_omega))
  sep_step from (⟨G, L, S, y, kk, NB, A0, F.take nA, T.take nA, stk.take nA, o.take nA,
    nodeOut, vOut, bdOut, gBdOut, touched, mapOut⟩ : DwSplitIn)
  all_goals (try exact hsQ')
  have hF1 : F_1.length = nA := h_12
  have hT1 : T_1.length = nA := h_13
  have hS1 : stk_1.length = nA := h_14
  have hO1 : o_1.length = nA := h_15
  sep_apply (list_join fP (xs := F_1) (ys := F.drop nA) hF1)
  sep_apply (list_join tP (xs := T_1) (ys := T.drop nA) hT1)
  sep_apply (list_join stP (xs := stk_1) (ys := stk.drop nA) hS1)
  sep_apply (list_join (outP + 1) (xs := o_1) (ys := o.drop nA) hO1)
  have hFj : (F_1 ++ F.drop nA).length = F.length := by simp; wr_omega
  have hTj : (T_1 ++ T.drop nA).length = T.length := by simp; wr_omega
  have hSj : (stk_1 ++ stk.drop nA).length = stk.length := by simp; wr_omega
  have hOj : (o_1 ++ o.drop nA).length = o.length := by simp; wr_omega
  have hok : ScSplitOk w (DwCase3In.toSplit ⟨G, L, S, y, kk, NB, E, ps, b, R, A0, F, T, stk, o,
      nodeOut, vOut, bdOut, gBdOut, touched, mapOut⟩) D S' nodeOut' :=
    ⟨h_2, h_3, h_4, h_5, h_6, h_7, h_8⟩
  have hbv : b + NB * (23 * (kk * nA) + 6 * (kk * nA * kk) + 10) =
      b + dwBlkWords NB kk (S.childArena y).length := rfl
  sep_step; try subst u
  sep_step; try subst v
  sep_step
  rw [hbv] at *
  sep_step
  · have hyps : y < ps.length := by wr_omega
    sep_step
    sep_run
    all_goals (rw [← hn_def]; push_cast; wr_omega)
  · sep_run
    all_goals (rw [← hn_def]; push_cast; wr_omega)

end SBDState

end MinorDecomp

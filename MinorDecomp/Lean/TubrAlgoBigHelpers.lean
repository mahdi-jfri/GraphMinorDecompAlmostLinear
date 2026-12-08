module

public import MinorDecomp.Lean.TubrAlgoBigFind
public import MinorDecomp.Lean.HGraphDelBd

import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Shadow Torso Hypergraph Helpers for Korhonen, Lemma 13.11 (`lem:tubrtoubralgremovebigchipsalg`)

In **Korhonen, Lemma 13.11** (`tubrBig`), Lemma 7.3 (`lcChip`) must search ONLY the current root
torso `S.torsoHGraph 0`, without seeing edges belonging to already-split-off child torsos `t' ≠ 0`.
To keep `lcChip` completely isolated to `torso(0)`, `tubrBig` maintains a shadow hypergraph store
`H0 : HGState` isomorphic to `S.torsoHGraph 0` via `(id, fun e => h0ToS.getD e 0)`.

This file implements and verifies the four small helper procedures and the pure isomorphism-step
lemma used to initialize and update `H0`:

1. `tubrMapArr`: maps `cBuf[0..cLen-1]` through `h0ToS` into `dst[0..cLen-1]` (`O(cLen)`).
2. `tubrAddVerts`: adds all vertices in `vArr[0..vLen-1]` to an empty active edge `e` of `H0` via
   `hgAddInc` (`O(vLen)`).
3. `tubrDelEdges`: deletes all edges in `cBuf[0..cLen-1]` from `H0` via `hgDelEdge`
   (`O(edgeSetWork H0 C)`).
4. `tubrInitH0`: copies `St0.hg` (with edges `0..d-1`) into an empty `H0` and initializes
   `h0ToS[0..d-1] := [0..d-1]` and `Q[0..d-1] := [0..d-1]` (`O(d + totalInc)`).
5. `bigH0Iso_step`: preserves the shadow isomorphism `H0.toHGraph ≅ S.torsoHGraph 0` across one
   `sbdSplit` + `tubrDelEdges` + `hgAddEdge` + `tubrAddVerts` step.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep Finset HGraph

/-- Opaque frame wrapper for `TubrAlgoBigHelpers`. -/
private def bhFrame (A : Assn) : Assn := A

/-! ## Procedure 1: `tubrMapArr` -/

/-- Writes `dst[i] := map[src[i]]` for `i = 0 .. len - 1`. -/
wram_def tubrMapArr (srcP, len, mapP, dstP) {
  i := 0
  while i < len {
    x := mem[srcP + i]
    y := mem[mapP + x]
    mem[dstP + i] := y
    i := i + 1
  }
  return 0
}

private structure MapArrInv (src map dst : List ℕ) (len0 i : ℕ) : Prop where
  hi : i ≤ src.length
  hlen : dst.length = len0
  hpref : dst.take i = (src.take i).map fun x => map.getD x 0

/-- Specification of `tubrMapArr`. -/
def tubrMapArrSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨src, map, dst⟩ args => ⨆ (srcP : ℕ) (mapP : ℕ) (dstP : ℕ),
    ⌜args = [srcP, src.length, mapP, dstP] ∧
      src.length ≤ dst.length ∧
      (∀ x ∈ src, x < map.length) ∧
      srcP + src.length < 2 ^ w ∧ mapP + map.length < 2 ^ w ∧
      dstP + dst.length < 2 ^ w ∧ src.length + 1 < 2 ^ w⌝ *
    Assn.list srcP src * Assn.list mapP map * Assn.list dstP dst
  post := fun ⟨src, map, dst⟩ args r => ⨆ (srcP : ℕ) (mapP : ℕ) (dstP : ℕ) (dst' : List ℕ),
    ⌜args = [srcP, src.length, mapP, dstP] ∧ r = 0 ∧
      dst'.length = dst.length ∧
      dst'.take src.length = src.map fun x => map.getD x 0⌝ *
    Assn.list srcP src * Assn.list mapP map * Assn.list dstP dst'

theorem tubrMapArr_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tubrMapArr) :
    Meets w p f ((tubrMapArrSpec w).withCost fun x _ => 45 * x.1.length + 30) := by
  sep_enter ⟨src, map, dst⟩ with hdstL hlt hsrcP hmapP hdstP hlenW
  sep_step
  sep_while (fun (q : ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[srcP, src.length, mapP, dstP, q.1, q.2.2.1, q.2.2.2],
      MapArrInv src map q.2.1 dst.length q.1,
      45 * (src.length - q.1) + 15,
      [Assn.list srcP src, Assn.list mapP map, Assn.list dstP q.2.1]⟩ : SInv))
    (fun q => src.length - q.1)
    from (0, dst, 0, 0)
    with ⟨i, dstC, xO, yO⟩
  · have hi_lt : i < src.length := hcond
    have hx_lt : src[i]'hi_lt < map.length := hlt _ (List.getElem_mem hi_lt)
    have hy_g : map[src[i]'hi_lt]'hx_lt = map.getD (src[i]'hi_lt) 0 := (List.getD_eq_getElem _ _ _).symm
    have hlen_d : dstC.length = dst.length := hinv.hlen
    have hdstP' : dstP + dstC.length < 2 ^ w := by rw [hlen_d]; exact hdstP
    sep_step; sep_step; rw [hy_g] at hy; subst hy
    sep_step; sep_step
    refine ⟨by wr_omega, by rw [List.length_set, hlen_d], ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_set]; wr_omega),
      List.getElem_set_self, Option.toList_some, List.take_set_of_le (le_refl _), hinv.hpref,
      List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
      List.map_append, List.map_singleton]
  · have hi_eq : i = src.length := by have := hinv.hi; wr_omega
    subst hi_eq
    have hpref := hinv.hpref; rw [List.take_length] at hpref
    have hlen_d := hinv.hlen
    sep_run
  · exact ⟨Nat.zero_le _, rfl, by simp⟩

/-! ## Procedure 2: `tubrAddVerts` -/

/-- Adds every vertex in `vArrP[0 .. vLen - 1]` to active hyperedge `e` of `H0` via `hgAddInc`. -/
wram_def tubrAddVerts (addIncP : ℕ) (h0DescP, e, vArrP, vLen) {
  i := 0
  while i < vLen {
    v := mem[vArrP + i]
    u := addIncP(h0DescP, e, v)
    i := i + 1
  }
  return 0
}

/-- Input bundle for `tubrAddVertsSpec`. -/
structure AddVertsIn where
  L : HGLayout
  S : HGState
  e : ℕ
  vs : List ℕ

/-- Preconditions for `tubrAddVertsSpec`. -/
structure AddVertsIn.Ok (w : ℕ) (I : AddVertsIn) : Prop where
  hV : I.S.Valid
  he : I.e ∈ I.S.toHGraph.edges
  hinc0 : I.S.toHGraph.inc I.e = ∅
  hnd : I.vs.Nodup
  hvlt : ∀ v ∈ I.vs, v < I.S.capV
  hcapI : I.S.incNext + I.vs.length ≤ I.S.capI
  hdescP : I.L.descP + 13 < 2 ^ w
  hhdrP : I.L.hdrP + 4 < 2 ^ w
  hvDegP : I.L.vDegP + I.S.capV < 2 ^ w
  hvIHP : I.L.vIncHeadP + I.S.capV < 2 ^ w
  heSP : I.L.eSizeP + I.S.capE < 2 ^ w
  heIHP : I.L.eIncHeadP + I.S.capE < 2 ^ w
  hincVP : I.L.incVP + I.S.capI < 2 ^ w
  hincEP : I.L.incEP + I.S.capI < 2 ^ w
  hviPP : I.L.viPrevP + I.S.capI < 2 ^ w
  hviNP : I.L.viNextP + I.S.capI < 2 ^ w
  heiNP : I.L.eiNextP + I.S.capI < 2 ^ w
  htotW : I.S.totalInc + I.vs.length < 2 ^ w
  hdegW : ∀ v < I.S.capV, I.S.vDeg.getD v 0 + 1 < 2 ^ w
  hlenW : I.vs.length + 1 < 2 ^ w

/-- Postcondition of `tubrAddVertsSpec`. -/
structure AddVertsPost (I : AddVertsIn) (S' : HGState) : Prop where
  hV : S'.Valid
  caps : S'.capV = I.S.capV ∧ S'.capE = I.S.capE ∧ S'.capI = I.S.capI
  edgeNext : S'.edgeNext = I.S.edgeNext
  incNext : S'.incNext = I.S.incNext + I.vs.length
  numEdges : S'.numEdges = I.S.numEdges
  totalInc : S'.totalInc = I.S.totalInc + I.vs.length
  vDeg_le : ∀ v < I.S.capV, S'.vDeg.getD v 0 ≤ I.S.vDeg.getD v 0 + (if v ∈ I.vs then 1 else 0)
  edges : S'.toHGraph.edges = I.S.toHGraph.edges
  inc_e : S'.toHGraph.inc I.e = I.vs.toFinset
  inc_other : ∀ e' ≠ I.e, S'.toHGraph.inc e' = I.S.toHGraph.inc e'

/-- Specification of `tubrAddVerts`. -/
def tubrAddVertsSpec (w : ℕ) : Spec AddVertsIn where
  pre := fun I args => ⨆ (vArrP : ℕ),
    ⌜args = [I.L.descP, I.e, vArrP, I.vs.length] ∧
      I.Ok w ∧ vArrP + I.vs.length < 2 ^ w⌝ *
    hgAssn I.L I.S * Assn.list vArrP I.vs
  post := fun I args r => ⨆ (vArrP : ℕ) (S' : HGState),
    ⌜args = [I.L.descP, I.e, vArrP, I.vs.length] ∧ r = 0 ∧ AddVertsPost I S'⌝ *
    hgAssn I.L S' * Assn.list vArrP I.vs

private structure AddVertsLoopInv (I : AddVertsIn) (i : ℕ) (SC : HGState) : Prop where
  hi : i ≤ I.vs.length
  hV : SC.Valid
  caps : SC.capV = I.S.capV ∧ SC.capE = I.S.capE ∧ SC.capI = I.S.capI
  edgeNext : SC.edgeNext = I.S.edgeNext
  incNext : SC.incNext = I.S.incNext + i
  numEdges : SC.numEdges = I.S.numEdges
  totalInc : SC.totalInc = I.S.totalInc + i
  vDeg_le : ∀ v < I.S.capV, SC.vDeg.getD v 0 ≤ I.S.vDeg.getD v 0 + (if v ∈ I.vs.take i then 1 else 0)
  edges : SC.toHGraph.edges = I.S.toHGraph.edges
  inc_e : SC.toHGraph.inc I.e = (I.vs.take i).toFinset
  inc_other : ∀ e' ≠ I.e, SC.toHGraph.inc e' = I.S.toHGraph.inc e'

theorem tubrAddVerts_meets {w : ℕ} {p : Program} {f addIncP : ℕ}
    (hp : p.procs[f]? = some (tubrAddVerts addIncP))
    (hAI : Meets w p addIncP ((hgAddIncSpec w).withCost fun _ _ => 200)) :
    Meets w p f ((tubrAddVertsSpec w).withCost fun I _ => 240 * I.vs.length + 40) := by
  sep_enter I with hOk hvP
  have h1W : 1 < 2 ^ w := by have := hOk.hlenW; wr_omega
  sep_step
  sep_while (fun (q : ℕ × HGState × ℕ × ℕ) =>
    (⟨[I.L.descP, I.e, vArrP, I.vs.length, q.1, q.2.2.1, q.2.2.2],
      AddVertsLoopInv I q.1 q.2.1,
      240 * (I.vs.length - q.1) + 20,
      [hgAssn I.L q.2.1, Assn.list vArrP I.vs]⟩ : SInv))
    (fun q => I.vs.length - q.1)
    from (0, I.S, 0, 0)
    with ⟨i, SC, vO, uO⟩
  · have hi_lt : i < I.vs.length := hcond
    wr_set v := I.vs[i]'hi_lt
    have hv_capV : v < SC.capV := by rw [hinv.caps.1]; exact hOk.hvlt v (List.getElem_mem hi_lt)
    have hv_not : v ∉ SC.toHGraph.inc I.e := by
      rw [hinv.inc_e, List.mem_toFinset]
      intro hm
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
      have hj_lt : j < i := by rw [List.length_take] at hj; wr_omega
      have hget : I.vs[j]'(by wr_omega) = I.vs[i]'hi_lt := by
        have := List.getElem_take (xs := I.vs) (h := hj)
        exact this.symm.trans hjeq
      have hinj := List.nodup_iff_injective_getElem.mp hOk.hnd
      have := congrArg Fin.val (@hinj ⟨j, by wr_omega⟩ ⟨i, hi_lt⟩ hget)
      dsimp only at this; wr_omega
    have hv_not_tk : v ∉ I.vs.take i := by
      intro hm; exact hv_not (by rw [hinv.inc_e, List.mem_toFinset]; exact hm)
    have heC : I.e ∈ SC.toHGraph.edges := by rw [hinv.edges]; exact hOk.he
    have hcapI_c : SC.incNext < SC.capI := by rw [hinv.incNext, hinv.caps.2.2]; have := hOk.hcapI; wr_omega
    have htot_c : SC.totalInc + 1 < 2 ^ w := by rw [hinv.totalInc]; have := hOk.htotW; wr_omega
    have hdv_c : SC.vDeg.getD v 0 + 1 < 2 ^ w := by
      have h1 := hinv.vDeg_le v (hinv.caps.1 ▸ hv_capV)
      rw [ite_eq_right hv_not_tk, Nat.add_zero] at h1
      have h2 := hOk.hdegW v (hinv.caps.1 ▸ hv_capV); wr_omega
    have hse_c : SC.eSize.getD I.e 0 + 1 < 2 ^ w := by
      have h1 := hinv.hV.eSize_eq_card_inc heC
      rw [h1, hinv.inc_e, List.toFinset_card_of_nodup (hOk.hnd.take), List.length_take,
        Nat.min_eq_left (le_of_lt hi_lt)]
      have := hOk.hlenW; wr_omega
    have hcap_V := hinv.caps.1; have hcap_E := hinv.caps.2.1; have hcap_I := hinv.caps.2.2
    have hA_d := hOk.hdescP; have hA_h := hOk.hhdrP
    have hA_vD : I.L.vDegP + SC.capV < 2 ^ w := by rw [hcap_V]; exact hOk.hvDegP
    have hA_vH : I.L.vIncHeadP + SC.capV < 2 ^ w := by rw [hcap_V]; exact hOk.hvIHP
    have hA_eS : I.L.eSizeP + SC.capE < 2 ^ w := by rw [hcap_E]; exact hOk.heSP
    have hA_eH : I.L.eIncHeadP + SC.capE < 2 ^ w := by rw [hcap_E]; exact hOk.heIHP
    have hA_iV : I.L.incVP + SC.capI < 2 ^ w := by rw [hcap_I]; exact hOk.hincVP
    have hA_iE : I.L.incEP + SC.capI < 2 ^ w := by rw [hcap_I]; exact hOk.hincEP
    have hA_viP : I.L.viPrevP + SC.capI < 2 ^ w := by rw [hcap_I]; exact hOk.hviPP
    have hA_viN : I.L.viNextP + SC.capI < 2 ^ w := by rw [hcap_I]; exact hOk.hviNP
    have hA_eiN : I.L.eiNextP + SC.capI < 2 ^ w := by rw [hcap_I]; exact hOk.heiNP
    have hVC := hinv.hV
    sep_step -- v := mem[vArrP + i]
    sep_step from (I.L, SC, I.e, v)
    have hV' : (SC.addInc I.e v).Valid := by assumption
    have hedg' : (SC.addInc I.e v).toHGraph.edges = SC.toHGraph.edges := by assumption
    have hinc_e' : (SC.addInc I.e v).toHGraph.inc I.e = insert v (SC.toHGraph.inc I.e) := by assumption
    have hinc_o' : ∀ e' ≠ I.e, (SC.addInc I.e v).toHGraph.inc e' = SC.toHGraph.inc e' := by assumption
    sep_step -- i := i + 1
    refine ⟨by wr_omega, hV', hinv.caps, hinv.edgeNext, by dsimp only [HGState.addInc]; have := hinv.incNext; wr_omega,
      hinv.numEdges, by dsimp only [HGState.addInc]; have := hinv.totalInc; wr_omega,
      ?_, hedg'.trans hinv.edges, ?_, fun e' hne => (hinc_o' e' hne).trans (hinv.inc_other e' hne)⟩
    · intro u hu
      have htk1 : I.vs.take (i + 1) = I.vs.take i ++ [v] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
      dsimp only [HGState.addInc]
      by_cases huv : u = v
      · subst huv
        rw [hg_getD_set_self (by rw [hinv.hV.len_vDeg, hcap_V]; exact hu)]
        rw [htk1, ite_eq_left (List.mem_append_right _ (List.mem_singleton_self _))]
        have h1 := hinv.vDeg_le v hu
        rw [ite_eq_right hv_not_tk, Nat.add_zero] at h1; wr_omega
      · rw [hg_getD_set_ne (Ne.symm huv)]
        have h1 := hinv.vDeg_le u hu
        rw [htk1]
        by_cases hm : u ∈ I.vs.take i
        · rw [ite_eq_left hm] at h1; rw [ite_eq_left (List.mem_append_left _ hm)]; exact h1
        · rw [ite_eq_right hm] at h1
          rw [ite_eq_right (fun h => by rw [List.mem_append, List.mem_singleton] at h; exact h.elim hm huv)]
          exact h1
    · have htk1 : I.vs.take (i + 1) = I.vs.take i ++ [v] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
      rw [hinc_e', hinv.inc_e, htk1]
      ext x; simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_singleton]; tauto
  · have hi_eq : i = I.vs.length := by have := hinv.hi; wr_omega
    subst hi_eq
    have hPost : AddVertsPost I SC :=
      ⟨hinv.hV, hinv.caps, hinv.edgeNext, hinv.incNext, hinv.numEdges, hinv.totalInc,
       fun v hv => by simpa [List.take_length] using hinv.vDeg_le v hv,
       hinv.edges, by simpa [List.take_length] using hinv.inc_e, hinv.inc_other⟩
    sep_run
  · exact ⟨Nat.zero_le _, hOk.hV, ⟨rfl, rfl, rfl⟩, rfl, by wr_omega, rfl, by wr_omega,
      fun v _ => by simp, rfl, by simpa using hOk.hinc0, fun _ _ => rfl⟩

/-! ## Procedure 3: `tubrDelEdges` -/

/-- Deletes every hyperedge in `cBufP[0 .. cLen - 1]` from `H0` via `hgDelEdge`. -/
wram_def tubrDelEdges (delEdgeP : ℕ) (h0DescP, cBufP, cLen) {
  i := 0
  while i < cLen {
    e := mem[cBufP + i]
    u := delEdgeP(h0DescP, e)
    i := i + 1
  }
  return 0
}

/-- Input bundle for `tubrDelEdgesSpec`. -/
structure DelEdgesIn where
  L : HGLayout
  S : HGState
  C : List ℕ

/-- Preconditions for `tubrDelEdgesSpec`. -/
structure DelEdgesIn.Ok (w : ℕ) (I : DelEdgesIn) : Prop where
  hV : I.S.Valid
  hnd : I.C.Nodup
  hsub : ∀ e ∈ I.C, e ∈ I.S.toHGraph.edges
  hdescP : I.L.descP + 13 < 2 ^ w
  hhdrP : I.L.hdrP + 4 < 2 ^ w
  hvDegP : I.L.vDegP + I.S.capV < 2 ^ w
  hvIHP : I.L.vIncHeadP + I.S.capV < 2 ^ w
  heAP : I.L.eActiveP + I.S.capE < 2 ^ w
  heSP : I.L.eSizeP + I.S.capE < 2 ^ w
  heIHP : I.L.eIncHeadP + I.S.capE < 2 ^ w
  hincVP : I.L.incVP + I.S.capI < 2 ^ w
  hviPP : I.L.viPrevP + I.S.capI < 2 ^ w
  hviNP : I.L.viNextP + I.S.capI < 2 ^ w
  heiNP : I.L.eiNextP + I.S.capI < 2 ^ w
  hlenW : I.C.length + 1 < 2 ^ w

/-- Postcondition of `tubrDelEdgesSpec`. -/
structure DelEdgesPost (I : DelEdgesIn) (S' : HGState) : Prop where
  hV : S'.Valid
  caps : S'.capV = I.S.capV ∧ S'.capE = I.S.capE ∧ S'.capI = I.S.capI
  edgeNext : S'.edgeNext = I.S.edgeNext
  incNext : S'.incNext = I.S.incNext
  numEdges_le : S'.numEdges ≤ I.S.numEdges
  totalInc_le : S'.totalInc ≤ I.S.totalInc
  vDeg_le : ∀ v < I.S.capV, S'.vDeg.getD v 0 ≤ I.S.vDeg.getD v 0
  edges : S'.toHGraph.edges = I.S.toHGraph.edges \ I.C.toFinset
  inc_other : ∀ e ∉ I.C, S'.toHGraph.inc e = I.S.toHGraph.inc e

/-- Specification of `tubrDelEdges`. -/
def tubrDelEdgesSpec (w : ℕ) : Spec DelEdgesIn where
  pre := fun I args => ⨆ (cBufP : ℕ),
    ⌜args = [I.L.descP, cBufP, I.C.length] ∧
      I.Ok w ∧ cBufP + I.C.length < 2 ^ w⌝ *
    hgAssn I.L I.S * Assn.list cBufP I.C
  post := fun I args r => ⨆ (cBufP : ℕ) (S' : HGState),
    ⌜args = [I.L.descP, cBufP, I.C.length] ∧ r = 0 ∧ DelEdgesPost I S'⌝ *
    hgAssn I.L S' * Assn.list cBufP I.C

/-- Helper: `S.delEdge e` keeps caps, `edgeNext`, `incNext`, and does not increase `numEdges`,
`totalInc`, or `vDeg`. -/
private lemma delEdge_monotone {S : HGState} {e : ℕ} (hV : S.Valid) (he : e ∈ S.toHGraph.edges) :
    (S.delEdge e).capV = S.capV ∧ (S.delEdge e).capE = S.capE ∧ (S.delEdge e).capI = S.capI ∧
    (S.delEdge e).edgeNext = S.edgeNext ∧ (S.delEdge e).incNext = S.incNext ∧
    (S.delEdge e).numEdges ≤ S.numEdges ∧ (S.delEdge e).totalInc ≤ S.totalInc ∧
    ∀ v < S.capV, (S.delEdge e).vDeg.getD v 0 ≤ S.vDeg.getD v 0 := by
  have hres := S.delEdge_valid hV he
  have hv_le : ∀ (S0 : HGState) (slots : List ℕ) (v : ℕ),
      (S0.unlinkSlots slots).vDeg.getD v 0 ≤ S0.vDeg.getD v 0 := by
    intro S0 slots
    induction slots generalizing S0 with
    | nil => intro _; exact le_refl _
    | cons sl rest ih =>
      intro v
      refine (ih (S0.unlinkSlot sl) v).trans ?_
      dsimp only [HGState.unlinkSlot]
      by_cases h1 : v = S0.incV.getD sl 0
      · subst h1
        by_cases hlt : S0.incV.getD sl 0 < S0.vDeg.length
        · rw [hg_getD_set_self hlt]; exact Nat.sub_le _ 1
        · rw [List.set_eq_of_length_le (by wr_omega)]
      · rw [hg_getD_set_ne (Ne.symm h1)]
  have htot_le : (S.delEdge e).totalInc ≤ S.totalInc := by
    rw [hres.1.totalInc_eq, hV.totalInc_eq, hres.2.1]
    calc ∑ x ∈ S.toHGraph.edges.erase e, ((S.delEdge e).toHGraph.inc x).card
        = ∑ x ∈ S.toHGraph.edges.erase e, (S.toHGraph.inc x).card :=
            Finset.sum_congr rfl fun x hx => by rw [hres.2.2 x (Finset.mem_erase.mp hx).1]
      _ ≤ ∑ x ∈ S.toHGraph.edges, (S.toHGraph.inc x).card :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset e _)
  have hnum_le : (S.delEdge e).numEdges ≤ S.numEdges := by
    rw [hres.1.numEdges_eq, hV.numEdges_eq, hres.2.1]
    exact Finset.card_le_card (Finset.erase_subset e _)
  have hunl_fields : ∀ (S0 : HGState) (slots : List ℕ),
      (S0.unlinkSlots slots).capV = S0.capV ∧ (S0.unlinkSlots slots).capE = S0.capE ∧
      (S0.unlinkSlots slots).capI = S0.capI ∧ (S0.unlinkSlots slots).edgeNext = S0.edgeNext ∧
      (S0.unlinkSlots slots).incNext = S0.incNext := by
    intro S0 slots
    induction slots generalizing S0 with
    | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons sl rest ih => exact ih (S0.unlinkSlot sl)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hunl_fields S (S.eSlots e)
  exact ⟨h1, h2, h3, h4, h5, hnum_le, htot_le, fun v _ => hv_le S (S.eSlots e) v⟩

private structure DelEdgesLoopInv (I : DelEdgesIn) (i : ℕ) (SC : HGState) : Prop where
  hi : i ≤ I.C.length
  hV : SC.Valid
  caps : SC.capV = I.S.capV ∧ SC.capE = I.S.capE ∧ SC.capI = I.S.capI
  edgeNext : SC.edgeNext = I.S.edgeNext
  incNext : SC.incNext = I.S.incNext
  numEdges_le : SC.numEdges ≤ I.S.numEdges
  totalInc_le : SC.totalInc ≤ I.S.totalInc
  vDeg_le : ∀ v < I.S.capV, SC.vDeg.getD v 0 ≤ I.S.vDeg.getD v 0
  edges : SC.toHGraph.edges = I.S.toHGraph.edges \ (I.C.take i).toFinset
  inc_other : ∀ e ∉ I.C.take i, SC.toHGraph.inc e = I.S.toHGraph.inc e

private def delRemWork (G : HGraph ℕ ℕ) (C : List ℕ) (i : ℕ) : ℕ :=
  ((C.drop i).map fun e => (G.inc e).card + 1).sum

theorem tubrDelEdges_meets {w : ℕ} {p : Program} {f delEdgeP : ℕ}
    (hp : p.procs[f]? = some (tubrDelEdges delEdgeP))
    (hDE : Meets w p delEdgeP ((hgDelEdgeSpec w).withCost fun x _ =>
      180 * (x.2.1.toHGraph.inc x.2.2).card + 100)) :
    Meets w p f ((tubrDelEdgesSpec w).withCost fun I _ =>
      220 * edgeSetWork I.S.toHGraph I.C + 40) := by
  sep_enter I with hOk hcP
  have h1W : 1 < 2 ^ w := by have := hOk.hlenW; wr_omega
  sep_step
  sep_while (fun (q : ℕ × HGState × ℕ × ℕ) =>
    (⟨[I.L.descP, cBufP, I.C.length, q.1, q.2.2.1, q.2.2.2],
      DelEdgesLoopInv I q.1 q.2.1,
      220 * delRemWork I.S.toHGraph I.C q.1 + 20,
      [hgAssn I.L q.2.1, Assn.list cBufP I.C]⟩ : SInv))
    (fun q => I.C.length - q.1)
    from (0, I.S, 0, 0)
    with ⟨i, SC, eO, uO⟩
  · have hi_lt : i < I.C.length := hcond
    wr_set e := I.C[i]'hi_lt
    have he_not_tk : e ∉ I.C.take i := by
      intro hm
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
      have hj_lt : j < i := by rw [List.length_take] at hj; wr_omega
      have hget : I.C[j]'(by wr_omega) = I.C[i]'hi_lt :=
        (List.getElem_take (xs := I.C) (h := hj)).symm.trans hjeq
      have hinj := List.nodup_iff_injective_getElem.mp hOk.hnd
      have := congrArg Fin.val (@hinj ⟨j, by wr_omega⟩ ⟨i, hi_lt⟩ hget); dsimp only at this; wr_omega
    have heC : e ∈ SC.toHGraph.edges := by
      rw [hinv.edges, Finset.mem_sdiff, List.mem_toFinset]
      exact ⟨hOk.hsub e (List.getElem_mem hi_lt), he_not_tk⟩
    have hinc_eq : SC.toHGraph.inc e = I.S.toHGraph.inc e := hinv.inc_other e he_not_tk
    have hwork_step : delRemWork I.S.toHGraph I.C i =
        delRemWork I.S.toHGraph I.C (i + 1) + ((I.S.toHGraph.inc e).card + 1) := by
      unfold delRemWork
      rw [List.drop_eq_getElem_cons hi_lt, List.map_cons, List.sum_cons]
      change ((I.S.toHGraph.inc e).card + 1) + _ = _; wr_omega
    have hcap_V := hinv.caps.1; have hcap_E := hinv.caps.2.1; have hcap_I := hinv.caps.2.2
    have hA_d := hOk.hdescP; have hA_h := hOk.hhdrP
    have hA_vD : I.L.vDegP + SC.capV < 2 ^ w := by rw [hcap_V]; exact hOk.hvDegP
    have hA_vH : I.L.vIncHeadP + SC.capV < 2 ^ w := by rw [hcap_V]; exact hOk.hvIHP
    have hA_eA : I.L.eActiveP + SC.capE < 2 ^ w := by rw [hcap_E]; exact hOk.heAP
    have hA_eS : I.L.eSizeP + SC.capE < 2 ^ w := by rw [hcap_E]; exact hOk.heSP
    have hA_eH : I.L.eIncHeadP + SC.capE < 2 ^ w := by rw [hcap_E]; exact hOk.heIHP
    have hA_iV : I.L.incVP + SC.capI < 2 ^ w := by rw [hcap_I]; exact hOk.hincVP
    have hA_viP : I.L.viPrevP + SC.capI < 2 ^ w := by rw [hcap_I]; exact hOk.hviPP
    have hA_viN : I.L.viNextP + SC.capI < 2 ^ w := by rw [hcap_I]; exact hOk.hviNP
    have hA_eiN : I.L.eiNextP + SC.capI < 2 ^ w := by rw [hcap_I]; exact hOk.heiNP
    have hVC := hinv.hV
    have hlenW := hOk.hlenW
    sep_step -- e := mem[cBufP + i]
    sep_step from (I.L, SC, e)
    have hV' : (SC.delEdge e).Valid := by assumption
    have hedg' : (SC.delEdge e).toHGraph.edges = SC.toHGraph.edges.erase e := by assumption
    have hinc_o' : ∀ e' ≠ e, (SC.delEdge e).toHGraph.inc e' = SC.toHGraph.inc e' := by assumption
    obtain ⟨hc1, hc2, hc3, heN', hiN', hnum', htot', hvd'⟩ := delEdge_monotone hinv.hV heC
    sep_step -- i := i + 1
    · rw [hinc_eq, hwork_step]; wr_omega
    · refine ⟨by wr_omega, hV', ⟨hc1.trans hcap_V, hc2.trans hcap_E, hc3.trans hcap_I⟩,
        heN'.trans hinv.edgeNext, hiN'.trans hinv.incNext,
        hnum'.trans hinv.numEdges_le, htot'.trans hinv.totalInc_le,
        fun v hv => (hvd' v (hcap_V.symm ▸ hv)).trans (hinv.vDeg_le v hv), ?_, ?_⟩
      · rw [hedg', hinv.edges, List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
        ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, List.mem_toFinset, List.mem_append,
          List.mem_singleton]; tauto
      · intro e' he'
        rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
          List.mem_append, List.mem_singleton, not_or] at he'
        exact (hinc_o' e' he'.2).trans (hinv.inc_other e' he'.1)
  · have hi_eq : i = I.C.length := by have := hinv.hi; wr_omega
    subst hi_eq
    have hPost : DelEdgesPost I SC :=
      ⟨hinv.hV, hinv.caps, hinv.edgeNext, hinv.incNext, hinv.numEdges_le, hinv.totalInc_le,
       hinv.vDeg_le, by simpa [List.take_length] using hinv.edges,
       fun e he => hinv.inc_other e (by simpa [List.take_length] using he)⟩
    sep_run
  · have h0 : delRemWork I.S.toHGraph I.C 0 ≤ edgeSetWork I.S.toHGraph I.C := by
      unfold delRemWork edgeSetWork; simp
    wr_omega
  · exact ⟨Nat.zero_le _, hOk.hV, ⟨rfl, rfl, rfl⟩, rfl, rfl, le_refl _, le_refl _,
      fun _ _ => le_refl _, by simp, fun _ _ => rfl⟩

/-! ## Procedure 4: `tubrInitH0` -/

/-- Copies `src` (with edges `0 .. d - 1`) into an empty `H0`, and initializes
`h0ToS[0 .. d - 1] := [0 .. d - 1]` and `Q[0 .. d - 1] := [0 .. d - 1]`. -/
wram_def tubrInitH0 (extractIncP addEdgeP addVertsP : ℕ)
    (srcDescP, h0DescP, d, vTmpP, h0ToSP, qArrP) {
  srcEIncHP := mem[srcDescP + 6]
  srcIncVP := mem[srcDescP + 8]
  srcEiNP := mem[srcDescP + 12]
  e := 0
  while e < d {
    sz := extractIncP(srcEIncHP, srcIncVP, srcEiNP, e, vTmpP)
    eH := addEdgeP(h0DescP)
    u := addVertsP(h0DescP, eH, vTmpP, sz)
    mem[h0ToSP + e] := e
    mem[qArrP + e] := e
    e := e + 1
  }
  return 0
}

/-- Input bundle for `tubrInitH0Spec`. -/
structure InitH0In where
  srcL : HGLayout
  srcS : HGState
  h0L : HGLayout
  capV : ℕ
  capE : ℕ
  capI : ℕ
  d : ℕ
  vTmp : List ℕ
  h0ToS : List ℕ
  Q : List ℕ

/-- Preconditions for `tubrInitH0Spec`. -/
structure InitH0In.Ok (w : ℕ) (I : InitH0In) : Prop where
  hsrcV : I.srcS.Valid
  hsrcEdges : I.srcS.toHGraph.edges = Finset.range I.d
  hsrcVlt : ∀ e < I.d, ∀ v ∈ I.srcS.toHGraph.inc e, v < I.capV
  hcapI_pos : 1 ≤ I.capI
  hcapE : I.d ≤ I.capE
  hcapI : 1 + I.srcS.totalInc ≤ I.capI
  hvTmpL : ∀ e < I.d, (I.srcS.toHGraph.inc e).card ≤ I.vTmp.length
  hh0ToSL : I.d ≤ I.h0ToS.length
  hQL : I.d ≤ I.Q.length
  hsrcDescP : I.srcL.descP + 13 < 2 ^ w
  hsrcEIH : I.srcL.eIncHeadP + I.srcS.capE < 2 ^ w
  hsrcIncV : I.srcL.incVP + I.srcS.capI < 2 ^ w
  hsrcEiN : I.srcL.eiNextP + I.srcS.capI < 2 ^ w
  hh0DescP : I.h0L.descP + 13 < 2 ^ w
  hh0HdrP : I.h0L.hdrP + 4 < 2 ^ w
  hh0VDegP : I.h0L.vDegP + I.capV < 2 ^ w
  hh0VIHP : I.h0L.vIncHeadP + I.capV < 2 ^ w
  hh0EAP : I.h0L.eActiveP + I.capE < 2 ^ w
  hh0ESP : I.h0L.eSizeP + I.capE < 2 ^ w
  hh0EIHP : I.h0L.eIncHeadP + I.capE < 2 ^ w
  hh0IncVP : I.h0L.incVP + I.capI < 2 ^ w
  hh0IncEP : I.h0L.incEP + I.capI < 2 ^ w
  hh0ViPP : I.h0L.viPrevP + I.capI < 2 ^ w
  hh0ViNP : I.h0L.viNextP + I.capI < 2 ^ w
  hh0EiNP : I.h0L.eiNextP + I.capI < 2 ^ w
  hdW : I.d + 1 < 2 ^ w
  htotW : I.srcS.totalInc + 1 < 2 ^ w

/-- Postcondition of `tubrInitH0Spec`. -/
structure InitH0Post (I : InitH0In) (H0 : HGState) (vTmp' h0ToS' Q' : List ℕ) : Prop where
  hV : H0.Valid
  caps : H0.capV = I.capV ∧ H0.capE = I.capE ∧ H0.capI = I.capI
  edgeNext : H0.edgeNext = I.d
  incNext : H0.incNext = 1 + I.srcS.totalInc
  numEdges : H0.numEdges = I.d
  totalInc : H0.totalInc = I.srcS.totalInc
  vDeg_le : ∀ v < I.capV, H0.vDeg.getD v 0 ≤ I.d
  edges : H0.toHGraph.edges = Finset.range I.d
  inc_eq : ∀ e < I.d, H0.toHGraph.inc e = I.srcS.toHGraph.inc e
  len_vTmp : vTmp'.length = I.vTmp.length
  len_h0ToS : h0ToS'.length = I.h0ToS.length
  len_Q : Q'.length = I.Q.length
  h0ToS_eq : ∀ e < I.d, h0ToS'.getD e 0 = e
  Q_eq : ∀ e < I.d, Q'.getD e 0 = e

/-- Specification of `tubrInitH0`. -/
def tubrInitH0Spec (w : ℕ) : Spec InitH0In where
  pre := fun I args => ⨆ (vTmpP : ℕ) (h0ToSP : ℕ) (qArrP : ℕ),
    ⌜args = [I.srcL.descP, I.h0L.descP, I.d, vTmpP, h0ToSP, qArrP] ∧
      I.Ok w ∧
      vTmpP + I.vTmp.length < 2 ^ w ∧ h0ToSP + I.h0ToS.length < 2 ^ w ∧
      qArrP + I.Q.length < 2 ^ w⌝ *
    hgAssn I.srcL I.srcS * hgAssn I.h0L (emptyHGState I.capV I.capE I.capI) *
    Assn.list vTmpP I.vTmp * Assn.list h0ToSP I.h0ToS * Assn.list qArrP I.Q
  post := fun I args r => ⨆ (vTmpP : ℕ) (h0ToSP : ℕ) (qArrP : ℕ)
      (H0 : HGState) (vTmp' : List ℕ) (h0ToS' : List ℕ) (Q' : List ℕ),
    ⌜args = [I.srcL.descP, I.h0L.descP, I.d, vTmpP, h0ToSP, qArrP] ∧
      r = 0 ∧ InitH0Post I H0 vTmp' h0ToS' Q'⌝ *
    hgAssn I.srcL I.srcS * hgAssn I.h0L H0 *
    Assn.list vTmpP vTmp' * Assn.list h0ToSP h0ToS' * Assn.list qArrP Q'

private def initRemInc (G : HGraph ℕ ℕ) (d e : ℕ) : ℕ :=
  ∑ x ∈ Finset.Ico e d, (G.inc x).card

private structure InitH0LoopInv (I : InitH0In) (e : ℕ) (H0 : HGState)
    (vTmp h0ToS Q : List ℕ) : Prop where
  he : e ≤ I.d
  hV : H0.Valid
  caps : H0.capV = I.capV ∧ H0.capE = I.capE ∧ H0.capI = I.capI
  edgeNext : H0.edgeNext = e
  incNext : H0.incNext = 1 + ∑ x ∈ Finset.range e, (I.srcS.toHGraph.inc x).card
  numEdges : H0.numEdges = e
  totalInc : H0.totalInc = ∑ x ∈ Finset.range e, (I.srcS.toHGraph.inc x).card
  vDeg_le : ∀ v < I.capV, H0.vDeg.getD v 0 ≤ e
  edges : H0.toHGraph.edges = Finset.range e
  inc_eq : ∀ x < e, H0.toHGraph.inc x = I.srcS.toHGraph.inc x
  len_vTmp : vTmp.length = I.vTmp.length
  len_h0ToS : h0ToS.length = I.h0ToS.length
  len_Q : Q.length = I.Q.length
  h0ToS_eq : ∀ x < e, h0ToS.getD x 0 = x
  Q_eq : ∀ x < e, Q.getD x 0 = x

private lemma hgAssn_split_desc_bh (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.descP L.descList *
      bhFrame (Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
        Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
        Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
        Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext *
        Assn.list L.eiNextP S.eiNext) := by
  rw [tubr_hgAssn_unfold]; unfold bhFrame; ac_rfl

private lemma hgAssn_split_inc_bh (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.eIncHeadP S.eIncHead * Assn.list L.incVP S.incV * Assn.list L.eiNextP S.eiNext *
      bhFrame (Assn.list L.descP L.descList *
        Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
        Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead *
        Assn.list L.vMarkP S.vMark * Assn.list L.eActiveP S.eActive *
        Assn.list L.eSizeP S.eSize * Assn.list L.eMarkP S.eMark *
        Assn.list L.incEP S.incE * Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext) := by
  rw [tubr_hgAssn_unfold]; unfold bhFrame; ac_rfl

set_option maxHeartbeats 1000000 in
theorem tubrInitH0_meets {w : ℕ} {p : Program} {f extractIncP addEdgeP addVertsP : ℕ}
    (hp : p.procs[f]? = some (tubrInitH0 extractIncP addEdgeP addVertsP))
    (hExt : Meets w p extractIncP ((tubrExtractIncSpec w).withCost fun x _ =>
      45 * (x.1.toHGraph.inc x.2.1).card + 35))
    (hAE : Meets w p addEdgeP ((hgAddEdgeSpec w).withCost fun _ _ => 80))
    (hAV : Meets w p addVertsP ((tubrAddVertsSpec w).withCost fun I _ => 240 * I.vs.length + 40)) :
    Meets w p f ((tubrInitH0Spec w).withCost fun I _ =>
      320 * (I.srcS.totalInc + I.d) + 120) := by
  sep_enter I with hOk hvTmpP hh0ToSP hqP
  have h1W : 1 < 2 ^ w := by have := hOk.hdW; wr_omega
  have hscr : hgAssn I.h0L (emptyHGState I.capV I.capE I.capI) *
      Assn.list vTmpP I.vTmp * Assn.list h0ToSP I.h0ToS * Assn.list qArrP I.Q =
      bhFrame (hgAssn I.h0L (emptyHGState I.capV I.capE I.capI) *
        Assn.list vTmpP I.vTmp * Assn.list h0ToSP I.h0ToS * Assn.list qArrP I.Q) := rfl
  sep_apply hscr
  sep_apply (hgAssn_split_desc_bh I.srcL I.srcS)
  sep_apply (tubr_hg_desc_eq I.srcL)
  have hSD : I.srcL.descP + 13 < 2 ^ w := hOk.hsrcDescP
  sep_step; subst hsrcEIncHP
  sep_step; subst hsrcIncVP
  sep_step; subst hsrcEiNP
  sep_apply (tubr_hg_desc_eq I.srcL).symm
  sep_apply (hgAssn_split_desc_bh I.srcL I.srcS).symm
  sep_apply hscr.symm
  sep_step -- e := 0
  have hsum_all : ∑ x ∈ Finset.range I.d, (I.srcS.toHGraph.inc x).card = I.srcS.totalInc := by
    rw [← hOk.hsrcEdges, ← hOk.hsrcV.totalInc_eq]
  sep_while (fun (q : ℕ × HGState × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[I.srcL.descP, I.h0L.descP, I.d, vTmpP, h0ToSP, qArrP,
       I.srcL.eIncHeadP, I.srcL.incVP, I.srcL.eiNextP, q.1,
       q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2],
      InitH0LoopInv I q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      320 * (initRemInc I.srcS.toHGraph I.d q.1 + (I.d - q.1)) + 30,
      [hgAssn I.srcL I.srcS, hgAssn I.h0L q.2.1,
       Assn.list vTmpP q.2.2.1, Assn.list h0ToSP q.2.2.2.1, Assn.list qArrP q.2.2.2.2.1]⟩ : SInv))
    (fun q => I.d - q.1)
    from (0, emptyHGState I.capV I.capE I.capI, I.vTmp, I.h0ToS, I.Q, 0, 0, 0)
    with ⟨e, H0C, vTmpC, h0ToSC, QC, szO, eHO, uO⟩
  · have he_lt : e < I.d := hcond
    have he_src : e ∈ I.srcS.toHGraph.edges := by rw [hOk.hsrcEdges, Finset.mem_range]; exact he_lt
    have hsum_split : ∑ x ∈ Finset.range (e + 1), (I.srcS.toHGraph.inc x).card =
        (∑ x ∈ Finset.range e, (I.srcS.toHGraph.inc x).card) + (I.srcS.toHGraph.inc e).card :=
      Finset.sum_range_succ _ e
    have hsum_le_tot : ∑ x ∈ Finset.range (e + 1), (I.srcS.toHGraph.inc x).card ≤ I.srcS.totalInc := by
      rw [← hsum_all]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by wr_omega))
    have hrem_step : initRemInc I.srcS.toHGraph I.d e =
        initRemInc I.srcS.toHGraph I.d (e + 1) + (I.srcS.toHGraph.inc e).card := by
      unfold initRemInc
      have h1 := Finset.add_sum_erase (Finset.Ico e I.d) (fun x => (I.srcS.toHGraph.inc x).card)
        (Finset.mem_Ico.mpr ⟨le_refl e, he_lt⟩)
      have hdiff : (Finset.Ico e I.d).erase e = Finset.Ico (e + 1) I.d := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; wr_omega
      rw [hdiff] at h1; wr_omega
    have hcard_le_tot : (I.srcS.toHGraph.inc e).card ≤ I.srcS.totalInc := by wr_omega
    have hvTmpP' : vTmpP + vTmpC.length < 2 ^ w := by rw [hinv.len_vTmp]; exact hvTmpP
    have hszW : (I.srcS.toHGraph.inc e).card + 1 < 2 ^ w := by have := hOk.htotW; wr_omega
    -- Step 1: `extractIncP`
    sep_apply (hgAssn_split_inc_bh I.srcL I.srcS)
    have hExtFr : hgAssn I.h0L H0C * Assn.list h0ToSP h0ToSC * Assn.list qArrP QC =
        bhFrame (hgAssn I.h0L H0C * Assn.list h0ToSP h0ToSC * Assn.list qArrP QC) := rfl
    sep_apply hExtFr
    have hsrcV := hOk.hsrcV; have hsrcEIH := hOk.hsrcEIH; have hsrcIncV := hOk.hsrcIncV; have hsrcEiN := hOk.hsrcEiN
    have hvTmpL_c : (I.srcS.toHGraph.inc e).card ≤ vTmpC.length := by rw [hinv.len_vTmp]; exact hOk.hvTmpL e he_lt
    sep_step from (I.srcS, e, vTmpC)
    have hvTmp'_len : dst'.length = vTmpC.length := by assumption
    have hvTmp'_nd : (dst'.take (I.srcS.toHGraph.inc e).card).Nodup := by assumption
    have hvTmp'_set : (dst'.take (I.srcS.toHGraph.inc e).card).toFinset = I.srcS.toHGraph.inc e := by assumption
    sep_apply hExtFr.symm
    sep_apply (hgAssn_split_inc_bh I.srcL I.srcS).symm
    -- Step 2: `addEdgeP` on `H0C`
    have hcapV_c := hinv.caps.1; have hcapE_c := hinv.caps.2.1; have hcapI_c := hinv.caps.2.2
    have hH0V := hinv.hV
    have heN_lt : H0C.edgeNext < H0C.capE := by rw [hinv.edgeNext, hcapE_c]; have := hOk.hcapE; wr_omega
    have hnumW : H0C.numEdges + 1 < 2 ^ w := by rw [hinv.numEdges]; have := hOk.hdW; wr_omega
    have hh0D := hOk.hh0DescP; have hh0H := hOk.hh0HdrP
    have hh0EA : I.h0L.eActiveP + H0C.capE < 2 ^ w := by rw [hcapE_c]; exact hOk.hh0EAP
    have hh0ES : I.h0L.eSizeP + H0C.capE < 2 ^ w := by rw [hcapE_c]; exact hOk.hh0ESP
    have hh0EIH : I.h0L.eIncHeadP + H0C.capE < 2 ^ w := by rw [hcapE_c]; exact hOk.hh0EIHP
    sep_step from (I.h0L, H0C)
    have hV1 : H0C.addEdge.Valid := by assumption
    have hedg1 : H0C.addEdge.toHGraph.edges = insert H0C.edgeNext H0C.toHGraph.edges := by assumption
    have hinc1_e : H0C.addEdge.toHGraph.inc H0C.edgeNext = ∅ := by assumption
    have hinc1_o : ∀ e' ≠ H0C.edgeNext, H0C.addEdge.toHGraph.inc e' = H0C.toHGraph.inc e' := by assumption
    rw [hinv.edgeNext] at hedg1 hinc1_e hinc1_o
    -- Step 3: `addVertsP` on `H0C.addEdge`, edge `e`, list `dst'.take sz`!
    wr_set sz := (I.srcS.toHGraph.inc e).card
    have hsz_le_dst' : sz ≤ dst'.length := by wr_omega
    have hvt_sp : Assn.list vTmpP dst' =
        Assn.list vTmpP (dst'.take sz) * Assn.list (vTmpP + sz) (dst'.drop sz) := by
      conv_lhs => rw [← List.take_append_drop sz dst']
      rw [Assn.list_append, List.length_take, Nat.min_eq_left hsz_le_dst']
    sep_apply hvt_sp
    have hvt_tk_len : (dst'.take sz).length = sz := by rw [List.length_take, Nat.min_eq_left hsz_le_dst']
    have hvtP_tk : vTmpP + (dst'.take sz).length < 2 ^ w := by rw [hvt_tk_len]; wr_omega
    let avIn : AddVertsIn := ⟨I.h0L, H0C.addEdge, e, dst'.take sz⟩
    have hAvOk : avIn.Ok w :=
      ⟨hV1, by rw [hedg1]; exact Finset.mem_insert_self _ _, hinc1_e, hvTmp'_nd,
       fun v hv => by
         dsimp only [avIn, HGState.addEdge]; rw [hcapV_c]
         exact hOk.hsrcVlt e he_lt v (hvTmp'_set ▸ List.mem_toFinset.mpr hv),
       by dsimp only [avIn, HGState.addEdge]; rw [hvt_tk_len, hinv.incNext, hcapI_c]; have := hOk.hcapI; wr_omega,
       hOk.hh0DescP, hOk.hh0HdrP,
       by dsimp only [avIn, HGState.addEdge]; rw [hcapV_c]; exact hOk.hh0VDegP,
       by dsimp only [avIn, HGState.addEdge]; rw [hcapV_c]; exact hOk.hh0VIHP,
       by dsimp only [avIn, HGState.addEdge]; rw [hcapE_c]; exact hOk.hh0ESP,
       by dsimp only [avIn, HGState.addEdge]; rw [hcapE_c]; exact hOk.hh0EIHP,
       by dsimp only [avIn, HGState.addEdge]; rw [hcapI_c]; exact hOk.hh0IncVP,
       by dsimp only [avIn, HGState.addEdge]; rw [hcapI_c]; exact hOk.hh0IncEP,
       by dsimp only [avIn, HGState.addEdge]; rw [hcapI_c]; exact hOk.hh0ViPP,
       by dsimp only [avIn, HGState.addEdge]; rw [hcapI_c]; exact hOk.hh0ViNP,
       by dsimp only [avIn, HGState.addEdge]; rw [hcapI_c]; exact hOk.hh0EiNP,
       by dsimp only [avIn, HGState.addEdge]; rw [hvt_tk_len, hinv.totalInc]; have := hOk.htotW; wr_omega,
       fun v hv => by
         dsimp only [avIn, HGState.addEdge] at hv ⊢
         have := hinv.vDeg_le v (hcapV_c ▸ hv); have := hOk.hdW; wr_omega,
       by dsimp only [avIn]; rw [hvt_tk_len]; exact hszW⟩
    have hsz_eq_tk : sz = (dst'.take sz).length := hvt_tk_len.symm
    have heN_eq_e : H0C.edgeNext = e := hinv.edgeNext
    sep_step from avIn
    have hAvP : AddVertsPost avIn S' := by assumption
    sep_apply hvt_sp.symm
    -- Step 4: write `h0ToS[e] := e`, `Q[e] := e`, `e := e + 1`!
    have he_h0ToS : e < h0ToSC.length := by rw [hinv.len_h0ToS]; have := hOk.hh0ToSL; wr_omega
    have he_Q : e < QC.length := by rw [hinv.len_Q]; have := hOk.hQL; wr_omega
    have hh0ToSP' : h0ToSP + h0ToSC.length < 2 ^ w := by rw [hinv.len_h0ToS]; exact hh0ToSP
    have hqP' : qArrP + QC.length < 2 ^ w := by rw [hinv.len_Q]; exact hqP
    sep_step; sep_step; sep_step
    refine ⟨by wr_omega, hAvP.hV,
        ⟨hAvP.caps.1.trans hcapV_c, hAvP.caps.2.1.trans hcapE_c, hAvP.caps.2.2.trans hcapI_c⟩,
        by have := hAvP.edgeNext; dsimp only [avIn, HGState.addEdge] at this; rw [this, hinv.edgeNext],
        by have := hAvP.incNext; dsimp only [avIn, HGState.addEdge] at this
           rw [this, hinv.incNext, hvt_tk_len, hsum_split]; wr_omega,
        by have := hAvP.numEdges; dsimp only [avIn, HGState.addEdge] at this; rw [this, hinv.numEdges],
        by have := hAvP.totalInc; dsimp only [avIn, HGState.addEdge] at this
           rw [this, hinv.totalInc, hvt_tk_len, hsum_split],
        fun v hv => by
          have h1 := hAvP.vDeg_le v (hcapV_c.symm ▸ hv)
          dsimp only [avIn, HGState.addEdge] at h1
          have h2 := hinv.vDeg_le v hv
          split_ifs at h1 <;> wr_omega,
        by have := hAvP.edges; dsimp only [avIn] at this; rw [this, hedg1, hinv.edges, Finset.range_add_one],
        fun x hx => by
          by_cases hxe : x = e
          · subst hxe; have := hAvP.inc_e; dsimp only [avIn] at this; rw [this, hvTmp'_set]
          · have := hAvP.inc_other x hxe; dsimp only [avIn] at this
            rw [this, hinc1_o x hxe, hinv.inc_eq x (by wr_omega)],
        hvTmp'_len.trans hinv.len_vTmp, by rw [List.length_set, hinv.len_h0ToS],
        by rw [List.length_set, hinv.len_Q],
        fun x hx => by
          by_cases hxe : x = e
          · subst hxe; exact hg_getD_set_self he_h0ToS
          · rw [hg_getD_set_ne (Ne.symm hxe)]; exact hinv.h0ToS_eq x (by wr_omega),
        fun x hx => by
          by_cases hxe : x = e
          · subst hxe; exact hg_getD_set_self he_Q
          · rw [hg_getD_set_ne (Ne.symm hxe)]; exact hinv.Q_eq x (by wr_omega)⟩
  · have he_eq : e = I.d := by have := hinv.he; wr_omega
    subst he_eq
    have hPost : InitH0Post I H0C vTmpC h0ToSC QC :=
      ⟨hinv.hV, hinv.caps, hinv.edgeNext, by rw [hinv.incNext, hsum_all],
       hinv.numEdges, by rw [hinv.totalInc, hsum_all], hinv.vDeg_le,
       hinv.edges, hinv.inc_eq, hinv.len_vTmp, hinv.len_h0ToS, hinv.len_Q,
       hinv.h0ToS_eq, hinv.Q_eq⟩
    sep_run
  · have hrem0 : initRemInc I.srcS.toHGraph I.d 0 = I.srcS.totalInc := by
      unfold initRemInc
      have : Finset.Ico 0 I.d = Finset.range I.d := by ext x; simp
      rw [this, hsum_all]
    rw [hrem0]; wr_omega
  · exact ⟨Nat.zero_le _, emptyHGState_valid hOk.hcapI_pos, ⟨rfl, rfl, rfl⟩,
      rfl, by simp [emptyHGState], rfl, by simp [emptyHGState],
      fun v hv => by simp [emptyHGState, hv],
      by simp [emptyHGState, HGState.toHGraph], fun _ h => by wr_omega,
      rfl, rfl, rfl, fun _ h => by wr_omega, fun _ h => by wr_omega⟩

/-! ## Pure shadow-isomorphism step lemma -/

/-- Preserves the shadow isomorphism `H0.toHGraph ≅ S.torsoHGraph 0` via
`(id, fun e => h0ToS.getD e 0)` across one split of root `0` along `C` (`H0` deletes `C` and adds
`eNewH` with incidence `bd(C)`; `S` splits along `C.map h0ToS` creating `eNewS` at half-edge
`2 * S.teNext`; `h0ToS` sets `eNewH ↦ eNewS`). -/
theorem bigH0Iso_step {Gc : HGraph ℕ ℕ} {S0 S1 : SBDState} {H0 H1 : HGState}
    {C mapOut h0ToS : List ℕ} {eNewH eNewS : ℕ}
    (hVA0 : S0.ValidAdh Gc) (_hVA1 : S1.ValidAdh Gc)
    (ht0_act : 0 < S0.capN ∧ S0.nActive.getD 0 0 = 1 ∧ S0.nIsLeaf.getD 0 0 = 0)
    (hIso0 : HGraphIso H0.toHGraph (S0.torsoHGraph 0) id (fun e => h0ToS.getD e 0))
    (hCsub : C.toFinset ⊆ H0.toHGraph.edges)
    (heNewH_not : eNewH ∉ H0.toHGraph.edges)
    (hH1_edges : H1.toHGraph.edges = insert eNewH (H0.toHGraph.edges \ C.toFinset))
    (hH1_inc_new : H1.toHGraph.inc eNewH = H0.toHGraph.bd C.toFinset)
    (hH1_inc_old : ∀ e ≠ eNewH, e ∈ H0.toHGraph.edges \ C.toFinset → H1.toHGraph.inc e = H0.toHGraph.inc e)
    (hSp : IsSplitState S0 S1 0 (C.map fun e => h0ToS.getD e 0) mapOut)
    (heNewS_eq : eNewS = S1.hTorsoE.getD (2 * S0.teNext) 0)
    (heNewH_lt : eNewH < h0ToS.length) :
    HGraphIso H1.toHGraph (S1.torsoHGraph 0) id (fun e => (h0ToS.set eNewH eNewS).getD e 0) := by
  let hV0 := hVA0.valid
  let t0 : S0.ActiveNode := ⟨0, ht0_act.1, ht0_act.2.1⟩
  have ht0_deg : 2 ≤ S0.activeTree.degree t0 := by
    by_contra hlt; have := (hV0.leaf_flag t0).1.mpr (by wr_omega)
    dsimp only [t0] at this; wr_omega
  wr_set CS := C.map fun e => h0ToS.getD e 0
  have hCS_fs : CS.toFinset = C.toFinset.image (fun e => h0ToS.getD e 0) := by
    ext x; simp [CS]
  have hh_in : 2 * S0.teNext ∈ S1.nodeHalfEdges 0 := (hSp.dll_t.2 (2 * S0.teNext)).mpr (Or.inl rfl)
  have heNewS_mem : eNewS ∈ S1.torsoEdgeSet 0 := by
    rw [heNewS_eq]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hh_in)
  have hArenaNew := hSp.arena_t (2 * S0.teNext) hh_in
  have heNewS_not_unsplit : ∀ e ∈ H0.toHGraph.edges \ C.toFinset, eNewS ≠ h0ToS.getD e 0 := by
    intro e he heq
    have he_tor0 : h0ToS.getD e 0 ∈ S0.torsoEdgeSet 0 := by
      rw [show S0.torsoEdgeSet 0 = (S0.torsoHGraph 0).edges from rfl, hIso0.edges_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp he).1
    have he_notCS : h0ToS.getD e 0 ∉ CS := by
      intro hm
      rw [← List.mem_toFinset, hCS_fs, Finset.mem_image] at hm
      obtain ⟨e', he'C, heq'⟩ := hm
      exact (Finset.mem_sdiff.mp he).2 ((hIso0.injE (hCsub he'C) (Finset.mem_sdiff.mp he).1 heq') ▸ he'C)
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he_tor0
    obtain ⟨h, hh0, hh_eq⟩ := he_tor0
    have hlt_h : h < 2 * S0.teNext := ((hV0.node_dll 0 ht0_act.1 ht0_act.2.1).1.bounds h hh0).2
    have hh1 : h ∈ S1.nodeHalfEdges 0 := (hSp.dll_t.2 h).mpr (Or.inr ⟨hh0, hh_eq.symm ▸ he_notCS⟩)
    have hhte : S1.hTorsoE.getD h 0 = S0.hTorsoE.getD h 0 :=
      hSp.arena_t_old_preserved h hh0 (hh_eq.symm ▸ he_notCS)
    have heToH1 : S1.eToH.getD (S1.hTorsoE.getD h 0) 0 = h := (hSp.arena_t h hh1).2.1
    have heToH_new : S1.eToH.getD eNewS 0 = 2 * S0.teNext := by rw [heNewS_eq]; exact hArenaNew.2.1
    rw [hhte, hh_eq, ← heq, heToH_new] at heToH1
    wr_omega
  -- Helper: two subsets of `S0.torsoVertSet 0` with the same `S0.vGlob`-image are equal!
  have hsub_eq_of_vGlob : ∀ A B : Finset ℕ,
      A ⊆ S0.torsoVertSet 0 → B ⊆ S0.torsoVertSet 0 →
      A.image (fun lv => S0.vGlob.getD lv 0) = B.image (fun lv => S0.vGlob.getD lv 0) →
      A = B := fun A B hA hB him => by
    ext lv
    constructor
    · intro hlv
      have hm : S0.vGlob.getD lv 0 ∈ B.image (fun u => S0.vGlob.getD u 0) :=
        him ▸ Finset.mem_image_of_mem _ hlv
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hm
      exact (hV0.arena_vGlob_inj t0 ht0_deg u (hB hu) lv (hA hlv) heq) ▸ hu
    · intro hlv
      have hm : S0.vGlob.getD lv 0 ∈ A.image (fun u => S0.vGlob.getD u 0) :=
        him.symm ▸ Finset.mem_image_of_mem _ hlv
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hm
      exact (hV0.arena_vGlob_inj t0 ht0_deg u (hA hu) lv (hB hlv) heq) ▸ hu
  have htv_lt_vN : ∀ lv ∈ S0.torsoVertSet 0, lv < S0.vNext := fun lv hlv => by
    obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp hlv
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he
    obtain ⟨h, hh, rfl⟩ := he
    exact (hV0.arena_verts_lt _ (hV0.arena_edge_of_half t0 ht0_deg h hh).1 lv hve).1
  have heNewS_inc : (S1.torsoHGraph 0).inc eNewS = (S0.torsoHGraph 0).bd CS.toFinset := by
    rw [S1.torsoHGraph_inc_of_mem heNewS_mem, heNewS_eq]
    have hCS_sub : CS.toFinset ⊆ S0.torsoEdgeSet 0 := by
      rw [hCS_fs]; intro x hx; obtain ⟨e, heC, rfl⟩ := Finset.mem_image.mp hx
      rw [show S0.torsoEdgeSet 0 = (S0.torsoHGraph 0).edges from rfl, hIso0.edges_eq]
      exact Finset.mem_image_of_mem _ (hCsub heC)
    have h1 := (arena_bd_image_eq_torso_bd hVA0 ht0_deg hCS_sub).2.2.1
    let φ0 := SBDState.torsoHGraph_iso_toSBD_torso hVA0 ht0_deg
    have h2 : ((S0.torsoHGraph 0).bd CS.toFinset).image (fun lv => S0.vGlob.getD lv 0) =
        (hV0.toSBD.torso t0).bd (CS.toFinset.image (arenaEdgeNbr hV0 t0 ht0_deg)) :=
      (φ0.bd_eq hCS_sub).symm
    have hbd_sub : (S0.torsoHGraph 0).bd CS.toFinset ⊆ S0.torsoVertSet 0 := fun lv hlv => by
      obtain ⟨e, heCS, hve⟩ := HGraph.mem_edgeVerts.mp ((S0.torsoHGraph 0).bd_subset_edgeVerts hCS_sub hlv)
      rw [S0.torsoHGraph_inc_of_mem (hCS_sub heCS)] at hve
      exact HGraph.mem_edgeVerts.mpr ⟨e, hCS_sub heCS, hve⟩
    refine hsub_eq_of_vGlob _ _ hArenaNew.2.2.2 hbd_sub ?_
    have him1 : (S1.hg.toHGraph.inc (S1.hTorsoE.getD (2 * S0.teNext) 0)).image (fun lv => S0.vGlob.getD lv 0) =
        (S1.hg.toHGraph.inc (S1.hTorsoE.getD (2 * S0.teNext) 0)).image (fun lv => S1.vGlob.getD lv 0) :=
      Finset.image_congr fun lv hlv => (hSp.vGlob_old lv (htv_lt_vN lv (hArenaNew.2.2.2 hlv))).symm
    rw [him1, hArenaNew.2.2.1, hSp.hNew.2.2.2.2.1, hSp.adh_new.2.2.2.2.1, h1]
    exact h2.symm
  have hunsplit : ∀ e ∈ H0.toHGraph.edges \ C.toFinset,
      h0ToS.getD e 0 ∈ S1.torsoEdgeSet 0 ∧
      (S1.torsoHGraph 0).inc (h0ToS.getD e 0) = (S0.torsoHGraph 0).inc (h0ToS.getD e 0) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have he_tor0 : h0ToS.getD e 0 ∈ S0.torsoEdgeSet 0 := by
      rw [show S0.torsoEdgeSet 0 = (S0.torsoHGraph 0).edges from rfl, hIso0.edges_eq]
      exact Finset.mem_image_of_mem _ he.1
    have he_notCS : h0ToS.getD e 0 ∉ CS := by
      intro hm
      rw [← List.mem_toFinset, hCS_fs, Finset.mem_image] at hm
      obtain ⟨e', he'C, heq⟩ := hm
      exact he.2 ((hIso0.injE (hCsub he'C) he.1 heq) ▸ he'C)
    have he_tor0' := he_tor0
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he_tor0'
    obtain ⟨h, hh0, hh_eq⟩ := he_tor0'
    have hlt_h : h < 2 * S0.teNext := ((hV0.node_dll 0 ht0_act.1 ht0_act.2.1).1.bounds h hh0).2
    have hact_te : S0.isActiveTE (S0.hEdge.getD h 0) := (((hV0.node_dll 0 ht0_act.1 ht0_act.2.1).2.2.1 h).mp hh0).1.1
    have hh1 : h ∈ S1.nodeHalfEdges 0 := (hSp.dll_t.2 h).mpr (Or.inr ⟨hh0, hh_eq.symm ▸ he_notCS⟩)
    have hhte : S1.hTorsoE.getD h 0 = h0ToS.getD e 0 :=
      (hSp.arena_t_old_preserved h hh0 (hh_eq.symm ▸ he_notCS)).trans hh_eq
    have hmem1 : h0ToS.getD e 0 ∈ S1.torsoEdgeSet 0 :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh1, hhte⟩)
    refine ⟨hmem1, ?_⟩
    rw [S1.torsoHGraph_inc_of_mem hmem1, S0.torsoHGraph_inc_of_mem he_tor0]
    have hAr1 := hSp.arena_t h hh1
    rw [hhte] at hAr1
    have hinc0_sub : S0.hg.toHGraph.inc (h0ToS.getD e 0) ⊆ S0.torsoVertSet 0 := fun lv hlv =>
      HGraph.mem_edgeVerts.mpr ⟨h0ToS.getD e 0, he_tor0, hlv⟩
    refine hsub_eq_of_vGlob _ _ hAr1.2.2.2 hinc0_sub ?_
    have him1 : (S1.hg.toHGraph.inc (h0ToS.getD e 0)).image (fun lv => S0.vGlob.getD lv 0) =
        (S1.hg.toHGraph.inc (h0ToS.getD e 0)).image (fun lv => S1.vGlob.getD lv 0) :=
      Finset.image_congr fun lv hlv => (hSp.vGlob_old lv (htv_lt_vN lv (hAr1.2.2.2 hlv))).symm
    have hte_lt : S0.hEdge.getD h 0 < S0.teNext := hact_te.2.1
    have hsll0 := (hV0.adh_sll (S0.hEdge.getD h 0) hact_te).1
    have hslots_eq : S1.teAdhSlots (S0.hEdge.getD h 0) = S0.teAdhSlots (S0.hEdge.getD h 0) := by
      unfold SBDState.teAdhSlots
      rw [(hSp.adh_old _ hte_lt).1]
      exact (slotWalk_eq_of_validSLL
        ((validSLL_mono_cap hsll0 hSp.adhNext_ge).congr_nxt fun s hs => (hSp.aPool_old s (hsll0.bounds s hs).2).2)
        hSp.struct'.adhNext_le).symm
    have hmap_a : (S1.teAdhSlots (S0.hEdge.getD h 0)).map (fun a => S1.aVert.getD a 0) =
        (S0.teAdhSlots (S0.hEdge.getD h 0)).map (fun a => S0.aVert.getD a 0) := by
      rw [hslots_eq]
      exact List.map_congr_left fun a ha => (hSp.aPool_old a (hsll0.bounds a ha).2).1
    rw [him1, hAr1.2.2.1, hSp.hEdge_old h hlt_h, hmap_a, ← hh_eq,
      (hV0.arena_edge_of_half t0 ht0_deg h hh0).2.2]
  refine ⟨fun _ _ _ _ h => h, ?_, ?_, ?_⟩
  · -- Injectivity on `H1.toHGraph.edges`
    intro a ha b hb hab
    dsimp only at hab
    rw [Finset.mem_coe, hH1_edges, Finset.mem_insert] at ha hb
    rcases ha with ha_eq | ha <;> rcases hb with hb_eq | hb
    · exact ha_eq.trans hb_eq.symm
    · have hne : b ≠ eNewH := fun h => heNewH_not (h ▸ (Finset.mem_sdiff.mp hb).1)
      rw [ha_eq, hg_getD_set_self heNewH_lt, hg_getD_set_ne hne.symm] at hab
      exact (heNewS_not_unsplit b hb hab).elim
    · have hne : a ≠ eNewH := fun h => heNewH_not (h ▸ (Finset.mem_sdiff.mp ha).1)
      rw [hb_eq, hg_getD_set_ne hne.symm, hg_getD_set_self heNewH_lt] at hab
      exact (heNewS_not_unsplit a ha hab.symm).elim
    · have hnea : a ≠ eNewH := fun h => heNewH_not (h ▸ (Finset.mem_sdiff.mp ha).1)
      have hneb : b ≠ eNewH := fun h => heNewH_not (h ▸ (Finset.mem_sdiff.mp hb).1)
      rw [hg_getD_set_ne hnea.symm, hg_getD_set_ne hneb.symm] at hab
      exact hIso0.injE (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hab
  · -- Edge set equality
    ext x
    simp only [Finset.mem_image, hH1_edges, Finset.mem_insert]
    constructor
    · intro hx
      have hx_set : x ∈ S1.torsoEdgeSet 0 := hx
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at hx_set
      obtain ⟨h, hh, rfl⟩ := hx_set
      rcases (hSp.dll_t.2 h).mp hh with rfl | hh_old
      · exact ⟨eNewH, Or.inl rfl, by rw [hg_getD_set_self heNewH_lt, heNewS_eq]⟩
      · obtain ⟨hh0, hnotC⟩ := hh_old
        have hx_old : S0.hTorsoE.getD h 0 ∈ (S0.torsoHGraph 0).edges :=
          List.mem_toFinset.mpr (List.mem_map_of_mem hh0)
        rw [hIso0.edges_eq, Finset.mem_image] at hx_old
        obtain ⟨e, he0, heq⟩ := hx_old
        have he_notC : e ∉ C.toFinset := fun hc => by
          have : S0.hTorsoE.getD h 0 ∈ CS := by
            rw [← List.mem_toFinset, hCS_fs]; exact Finset.mem_image.mpr ⟨e, hc, heq⟩
          exact hnotC this
        have hne : e ≠ eNewH := fun h => heNewH_not (h ▸ he0)
        have hht_eq : S1.hTorsoE.getD h 0 = S0.hTorsoE.getD h 0 :=
          hSp.arena_t_old_preserved h hh0 hnotC
        exact ⟨e, Or.inr (Finset.mem_sdiff.mpr ⟨he0, he_notC⟩), by rw [hg_getD_set_ne hne.symm, heq, hht_eq]⟩
    · rintro ⟨e, rfl | he, rfl⟩
      · rw [hg_getD_set_self heNewH_lt]; exact heNewS_mem
      · have hne : e ≠ eNewH := fun h => heNewH_not (h ▸ (Finset.mem_sdiff.mp he).1)
        rw [hg_getD_set_ne hne.symm]; exact (hunsplit e he).1
  · -- Incidence preservation
    intro e he
    simp only [Finset.image_id]
    rw [hH1_edges, Finset.mem_insert] at he
    rcases he with rfl | he
    · rw [hg_getD_set_self heNewH_lt, hH1_inc_new, heNewS_inc, hCS_fs]
      simpa only [Finset.image_id] using hIso0.bd_eq hCsub
    · have hne : e ≠ eNewH := fun h => heNewH_not (h ▸ (Finset.mem_sdiff.mp he).1)
      rw [hg_getD_set_ne hne.symm, hH1_inc_old e hne he, (hunsplit e he).2]
      simpa only [Finset.image_id] using hIso0.inc_eq e (Finset.mem_sdiff.mp he).1

end MinorDecomp

module

public import MinorDecomp.Lean.SBDContractValid
import MinorDecomp.Wram.FastArithHook

/-!
# Node splitting on dynamic superbranch decompositions (Korhonen, Lemma 8.2)

This file implements and verifies **Korhonen, Lemma 8.2 (`lem:sbdchippingalgo`)** from
*Linear-Time Algorithms for `k`-Edge-Connected Components, `k`-Lean Tree Decompositions, and More*,
arXiv:2411.02658v1, Section 8.2:

* `sbdMapGlobList`: map a list of local arena vertices through `vGlob` into a global vertex buffer
  in `O(len + 1)`.
* `sbdCheckParMoved`: branch-free helper tracking whether `nParEdge[t]` moved across the split.
* `IsSplitState`: the relation between the state before and after `sbdSplit`. The theorem
  `isSplitState_valid`, in `SBDSplitValid.lean`, shows that it gives `S'.Valid G`,
  `S'.ValidAdh G`, and `SuperbranchDecomp.IsSplitOf`.
* `sbdSplitMoveLoop` with its loop invariant and specification (its proof is in
  `SBDSplitMoveLoop.lean`), and `sbdSplit`, `sbdSplitSpec`, `sbdSplit_meets` (in `SBDSplit.lean`):
  deterministic Word-RAM procedure splitting an internal node `t` along `C ⊆ E(torso(t))` (`|C| ≥ 2`, `|C̄| ≥ 2`) into
  adjacent internal nodes `t` (carrying `C̄`) and `tC` (carrying `C`, returned) with new tree edge
  `teNew = S.teNext` of adhesion `bd_{torso(t)}(C)`, in time
  `O(∑_{e ∈ C} (|V(e)| + 1) + 1) ≤ O(|C| · (adhsize(𝒯) + 1) + 1)`.
  It also records the translated arena edge IDs `mapOut[i]` in `torso(tC)` for every `C[i]`, and
  preserves all arena edge IDs of `E(torso(t)) \ C` in `torso(t)` (supporting Lemmas 8.3 and 8.4).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

lemma validDLL_mono_cap {hd : ℕ} {prv nxt : List ℕ} {cap cap' : ℕ} {slots : List ℕ}
    (hdll : ValidDLL hd prv nxt cap slots) (hle : cap ≤ cap') :
    ValidDLL hd prv nxt cap' slots :=
  ⟨⟨hdll.nodup, fun x hx => ⟨(hdll.bounds x hx).1, lt_of_lt_of_le (hdll.bounds x hx).2 hle⟩,
    hdll.head_eq, hdll.step, hdll.last_zero⟩, hdll.first_prv, hdll.step_prv⟩

lemma validSLL_mono_cap {hd : ℕ} {nxt : List ℕ} {cap cap' : ℕ} {slots : List ℕ}
    (hsll : ValidSLL hd nxt cap slots) (hle : cap ≤ cap') :
    ValidSLL hd nxt cap' slots :=
  ⟨hsll.nodup, fun x hx => ⟨(hsll.bounds x hx).1, lt_of_lt_of_le (hsll.bounds x hx).2 hle⟩,
   hsll.head_eq, hsll.step, hsll.last_zero⟩

/-! ## Helper 1: `sbdMapGlobList` (`O(len + 1)`) -/

/-- Map `inBuf[0..len-1]` through `vGlob` into `outBuf[0..len-1]`, in `O(len + 1)`. -/
wram_def sbdMapGlobList (vGlobP, inP, outP, len) {
  i := 0
  while i < len {
    lv := mem[inP + i]
    gx := mem[vGlobP + lv]
    mem[outP + i] := gx
    i := i + 1
  }
  return 0
}

def sbdMapGlobListSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (vGlob, inBuf, outBuf, len) args =>
    ⨆ (vgP : ℕ) (inP : ℕ) (outP : ℕ),
      ⌜args = [vgP, inP, outP, len] ∧
        len ≤ inBuf.length ∧ len ≤ outBuf.length ∧ len + 1 < 2 ^ w ∧
        (∀ i < len, inBuf.getD i 0 < vGlob.length) ∧
        vgP + vGlob.length < 2 ^ w ∧ inP + inBuf.length < 2 ^ w ∧ outP + outBuf.length < 2 ^ w⌝ *
      Assn.list vgP vGlob * Assn.list inP inBuf * Assn.list outP outBuf
  post := fun (vGlob, inBuf, outBuf, len) args r =>
    ⨆ (vgP : ℕ) (inP : ℕ) (outP : ℕ) (outBuf' : List ℕ),
      ⌜args = [vgP, inP, outP, len] ∧ r = 0 ∧
        outBuf'.length = outBuf.length ∧
        outBuf'.take len = (inBuf.take len).map (fun lv => vGlob.getD lv 0)⌝ *
      Assn.list vgP vGlob * Assn.list inP inBuf * Assn.list outP outBuf'

private structure MapGlobInv (vGlob inBuf outBuf : List ℕ) (len i : ℕ) (ob : List ℕ) : Prop where
  hi : i ≤ len
  lenO : ob.length = outBuf.length
  pref : ob.take i = (inBuf.take i).map (fun lv => vGlob.getD lv 0)

theorem sbdMapGlobList_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdMapGlobList) :
    Meets w p f ((sbdMapGlobListSpec w).withCost fun x _ => 45 * x.2.2.2 + 30) := by
  sep_enter ⟨vGlob, inBuf, outBuf, len⟩ with hlenI hlenO hlenW hinB hvgP hinP houtP
  sep_step
  -- Registers: [vGlobP, inP, outP, len, i, lv, gx]
  sep_while (fun (q : ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[vgP, inP, outP, len, q.1, q.2.2.1, q.2.2.2],
      MapGlobInv vGlob inBuf outBuf len q.1 q.2.1,
      45 * (len - q.1) + 15,
      [Assn.list vgP vGlob, Assn.list inP inBuf, Assn.list outP q.2.1]⟩ : SInv))
    (fun q => len - q.1)
    from (0, outBuf, 0, 0)
    with ⟨i, ob, lv_r, gx_r⟩
  · have hiI : i < inBuf.length := by wr_omega
    have hiO : i < ob.length := by rw [hinv.lenO]; wr_omega
    have hlv_lt : inBuf.getD i 0 < vGlob.length := hinB i hcond
    have hlv_g : inBuf[i]'hiI = inBuf.getD i 0 := (List.getD_eq_getElem inBuf 0 hiI).symm
    have hgx_g : vGlob[inBuf.getD i 0]'hlv_lt = vGlob.getD (inBuf.getD i 0) 0 :=
      (List.getD_eq_getElem vGlob 0 hlv_lt).symm
    sep_step; rw [hlv_g]
    sep_step; rw [hgx_g] at hgx; subst hgx
    sep_step; sep_step
    · refine ⟨by wr_omega, by simp [hinv.lenO], ?_⟩
      have htake_ob : (ob.set i (vGlob.getD (inBuf.getD i 0) 0)).take (i + 1) =
          ob.take i ++ [vGlob.getD (inBuf.getD i 0) 0] := by
        rw [List.take_add_one, List.getElem?_set_self (by wr_omega), Option.toList_some,
          List.take_set_of_le (le_refl i)]
      have htake_in : inBuf.take (i + 1) = inBuf.take i ++ [inBuf.getD i 0] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hiI, Option.toList_some, hlv_g]
      rw [htake_ob, hinv.pref, htake_in, List.map_append, List.map_singleton]
  · have hieq : i = len := by have := hinv.hi; wr_omega
    subst i
    sep_run
    · exact hinv.lenO
    · exact hinv.pref
  · exact ⟨Nat.zero_le _, rfl, by simp⟩

/-! ## Helper 2: `sbdCheckParMoved` (`O(1)`) -/

/-- Return `1` if `0 < parT ∧ te = parT`, else `parMoved`, in `O(1)`. -/
wram_def sbdCheckParMoved (parT, te, parMoved) {
  if 0 < parT {
    if te == parT {
      return 1
    }
  }
  return parMoved
}

def sbdCheckParMovedSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (parT, te, parMoved) args => ⌜args = [parT, te, parMoved] ∧ 1 < 2 ^ w⌝
  post := fun (parT, te, parMoved) args r =>
    ⌜args = [parT, te, parMoved] ∧ r = if 0 < parT ∧ te = parT then 1 else parMoved⌝

theorem sbdCheckParMoved_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sbdCheckParMoved) :
    Meets w p f ((sbdCheckParMovedSpec w).withCost fun _ _ => 25) := by
  sep_enter ⟨parT, te, parMoved⟩ with hw1
  sep_step
  · sep_step
    · sep_run
    · sep_run
  · sep_run

/-! ## Pure bridge: arena boundary of `C ⊆ torsoEdgeSet t` equals `bd_{torso(t)}(C_nbrs)` -/

/-- Map an arena hyperedge `e ∈ torsoEdgeSet t` to the neighbor `s` of `t` across `eToH[e]`. -/
noncomputable def arenaEdgeNbr {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    (tN : S.ActiveNode) (ht : 2 ≤ S.activeTree.degree tN) (e : ℕ) : S.ActiveNode :=
  if he : e ∈ S.torsoEdgeSet tN.1 then
    let h := S.eToH.getD e 0
    have hh : h ∈ S.nodeHalfEdges tN.1 := by
      simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he
      obtain ⟨h', hh', rfl⟩ := he
      have h1 := (hV.arena_edge_of_half tN ht h' hh').2.1
      dsimp only [h]; rw [h1]; exact hh'
    have hact := ((hV.node_dll tN.1 tN.2.1 tN.2.2).2.2.1 h).mp hh
    have hv := hV.te_valid _ hact.1.1
    have hopp : S.hNode.getD (S.hOpp.getD h 0) 0 < S.nodeNext ∧
        S.nActive.getD (S.hNode.getD (S.hOpp.getD h 0) 0) 0 = 1 := by
      rcases hact.1.2 with heq | heq
      · rw [heq, hv.2.2.2.2.2.1]; exact ⟨hv.2.2.1, hv.2.2.2.1⟩
      · rw [heq, hv.2.2.2.2.2.2.1]; exact ⟨hv.1, hv.2.1⟩
    ⟨S.hNode.getD (S.hOpp.getD h 0) 0, lt_of_lt_of_le hopp.1 hV.nodeNext_le, hopp.2⟩
  else tN

lemma arenaEdgeNbr_val {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN) {e : ℕ} (he : e ∈ S.torsoEdgeSet tN.1) :
    (arenaEdgeNbr hV tN ht e).1 = S.hNode.getD (S.hOpp.getD (S.eToH.getD e 0) 0) 0 := by
  unfold arenaEdgeNbr; rw [dite_eq_left he]

lemma arenaEdgeNbr_adj {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN) {e : ℕ} (he : e ∈ S.torsoEdgeSet tN.1) :
    S.activeTree.Adj tN (arenaEdgeNbr hV tN ht e) := by
  have hh : S.eToH.getD e 0 ∈ S.nodeHalfEdges tN.1 := by
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he
    obtain ⟨h', hh', rfl⟩ := he
    rw [(hV.arena_edge_of_half tN ht h' hh').2.1]; exact hh'
  have hact := ((hV.node_dll tN.1 tN.2.1 tN.2.2).2.2.1 _).mp hh
  have hv := hV.te_valid _ hact.1.1
  wr_set h := S.eToH.getD e 0
  wr_set te := S.hEdge.getD h 0
  have hval : (arenaEdgeNbr hV tN ht e).1 = S.hNode.getD (S.hOpp.getD h 0) 0 := arenaEdgeNbr_val hV ht he
  rcases hact.1.2 with heq | heq
  · have hu : S.hNode.getD (2 * te) 0 = tN.1 := by rw [← heq]; exact hact.2
    have hv' : S.hNode.getD (2 * te + 1) 0 = (arenaEdgeNbr hV tN ht e).1 := by
      rw [hval, heq, hv.2.2.2.2.2.1]
    exact ⟨fun h0 => hv.2.2.2.2.1 (hu.trans ((congrArg Subtype.val h0).trans hv'.symm)),
      te, hact.1.1, Or.inl ⟨hu, hv'⟩⟩
  · have hv0 : S.hNode.getD (2 * te + 1) 0 = tN.1 := by rw [← heq]; exact hact.2
    have hu' : S.hNode.getD (2 * te) 0 = (arenaEdgeNbr hV tN ht e).1 := by
      rw [hval, heq, hv.2.2.2.2.2.2.1]
    exact ⟨fun h0 => hv.2.2.2.2.1 (hu'.trans ((congrArg Subtype.val h0).symm.trans hv0.symm)),
      te, hact.1.1, Or.inr ⟨hu', hv0⟩⟩

lemma arenaEdgeNbr_injOn {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN) :
    Set.InjOn (arenaEdgeNbr hV tN ht) (S.torsoEdgeSet tN.1 : Set ℕ) := by
  intro e₁ he₁ e₂ he₂ heq
  have h1 : S.eToH.getD e₁ 0 ∈ S.nodeHalfEdges tN.1 ∧ S.hTorsoE.getD (S.eToH.getD e₁ 0) 0 = e₁ := by
    simp only [Finset.mem_coe, SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he₁
    obtain ⟨h', hh', rfl⟩ := he₁
    rw [(hV.arena_edge_of_half tN ht h' hh').2.1]; exact ⟨hh', rfl⟩
  have h2 : S.eToH.getD e₂ 0 ∈ S.nodeHalfEdges tN.1 ∧ S.hTorsoE.getD (S.eToH.getD e₂ 0) 0 = e₂ := by
    simp only [Finset.mem_coe, SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he₂
    obtain ⟨h', hh', rfl⟩ := he₂
    rw [(hV.arena_edge_of_half tN ht h' hh').2.1]; exact ⟨hh', rfl⟩
  have hval := congrArg Subtype.val heq
  rw [arenaEdgeNbr_val hV ht he₁, arenaEdgeNbr_val hV ht he₂] at hval
  have hh_eq := (hV.node_dll tN.1 tN.2.1 tN.2.2).2.2.2 _ h1.1 _ h2.1 hval
  rw [← h1.2, hh_eq, h2.2]

lemma arenaEdgeNbr_image_all {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN) :
    (S.torsoEdgeSet tN.1).image (arenaEdgeNbr hV tN ht) = S.activeTree.neighborFinset tN := by
  ext s
  simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨e, he, rfl⟩; exact arenaEdgeNbr_adj hV ht he
  · rintro ⟨hne, te, hte, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · have hteV := hV.te_valid te hte
      have h2t : 2 * te ∈ S.nodeHalfEdges tN.1 := ((hV.node_dll tN.1 tN.2.1 tN.2.2).2.2.1 _).mpr
        ⟨⟨by rw [hteV.2.2.2.2.2.2.2.1]; exact hte, Or.inl (by rw [hteV.2.2.2.2.2.2.2.1])⟩, hu⟩
      have he_mem : S.hTorsoE.getD (2 * te) 0 ∈ S.torsoEdgeSet tN.1 :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨2 * te, h2t, rfl⟩)
      refine ⟨S.hTorsoE.getD (2 * te) 0, he_mem, Subtype.ext ?_⟩
      rw [arenaEdgeNbr_val hV ht he_mem, (hV.arena_edge_of_half tN ht _ h2t).2.1, hteV.2.2.2.2.2.1, hv]
    · have hteV := hV.te_valid te hte
      have h2t : 2 * te + 1 ∈ S.nodeHalfEdges tN.1 := ((hV.node_dll tN.1 tN.2.1 tN.2.2).2.2.1 _).mpr
        ⟨⟨by rw [hteV.2.2.2.2.2.2.2.2]; exact hte, Or.inr (by rw [hteV.2.2.2.2.2.2.2.2])⟩, hv⟩
      have he_mem : S.hTorsoE.getD (2 * te + 1) 0 ∈ S.torsoEdgeSet tN.1 :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨2 * te + 1, h2t, rfl⟩)
      refine ⟨S.hTorsoE.getD (2 * te + 1) 0, he_mem, Subtype.ext ?_⟩
      rw [arenaEdgeNbr_val hV ht he_mem, (hV.arena_edge_of_half tN ht _ h2t).2.1, hteV.2.2.2.2.2.2.1, hu]

lemma arena_inc_image_eq_adh {G : HGraph ℕ ℕ} {S : SBDState} (hVA : S.ValidAdh G)
    {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN) {e : ℕ} (he : e ∈ S.torsoEdgeSet tN.1) :
    (S.hg.toHGraph.inc e).image (fun lv => S.vGlob.getD lv 0) =
      (hVA.1.toSBD).adh (arenaEdgeNbr hVA.1 tN ht e) tN := by
  obtain ⟨hV, hadh⟩ := hVA
  have hh : S.eToH.getD e 0 ∈ S.nodeHalfEdges tN.1 ∧ S.hTorsoE.getD (S.eToH.getD e 0) 0 = e := by
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he
    obtain ⟨h', hh', rfl⟩ := he
    rw [(hV.arena_edge_of_half tN ht h' hh').2.1]; exact ⟨hh', rfl⟩
  wr_set h := S.eToH.getD e 0
  have hact := ((hV.node_dll tN.1 tN.2.1 tN.2.2).2.2.1 h).mp hh.1
  wr_set te := S.hEdge.getD h 0
  have hteV := hV.te_valid te hact.1.1
  have himg := (hV.arena_edge_of_half tN ht h hh.1).2.2
  rw [hh.2] at himg
  rw [himg, hadh te hact.1.1]
  let u : S.ActiveNode := ⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le hteV.1 hV.nodeNext_le, hteV.2.1⟩
  let v : S.ActiveNode := ⟨S.hNode.getD (2 * te + 1) 0, lt_of_lt_of_le hteV.2.2.1 hV.nodeNext_le, hteV.2.2.2.1⟩
  have huv : S.activeTree.Adj u v := ⟨fun h0 => hteV.2.2.2.2.1 (congrArg Subtype.val h0), te, hact.1.1, Or.inl ⟨rfl, rfl⟩⟩
  have hval : (arenaEdgeNbr hV tN ht e).1 = S.hNode.getD (S.hOpp.getD h 0) 0 := arenaEdgeNbr_val hV ht he
  rcases hact.1.2 with heq | heq
  · have hu_eq : u = tN := Subtype.ext (by dsimp only [u]; rw [← heq]; exact hact.2)
    have hv_eq : v = arenaEdgeNbr hV tN ht e := Subtype.ext (by dsimp only [v]; rw [hval, heq, hteV.2.2.2.2.2.1])
    change hV.toSBD.adh u v = _
    rw [← hV.toSBD.adh_symm huv, hu_eq, hv_eq]
  · have hv_eq : v = tN := Subtype.ext (by dsimp only [v]; rw [← heq]; exact hact.2)
    have hu_eq : u = arenaEdgeNbr hV tN ht e := Subtype.ext (by dsimp only [u]; rw [hval, heq, hteV.2.2.2.2.2.2.1])
    change hV.toSBD.adh u v = _
    rw [hu_eq, hv_eq]

/-- Because internal torsos are vertex-disjoint in the arena `S.hg`, the arena boundary
`S.hg.toHGraph.bd C` maps via `vGlob` bijectively onto `(hV.toSBD.torso tN).bd C_nbrs`. -/
theorem arena_bd_image_eq_torso_bd {G : HGraph ℕ ℕ} {S : SBDState} (hVA : S.ValidAdh G)
    {tN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree tN) {C : Finset ℕ}
    (hC : C ⊆ S.torsoEdgeSet tN.1) :
    let hV := hVA.1
    let C_nbrs := C.image (arenaEdgeNbr hV tN ht)
    C_nbrs ⊆ (hV.toSBD.torso tN).edges ∧
    C_nbrs.card = C.card ∧
    (S.hg.toHGraph.bd C).image (fun lv => S.vGlob.getD lv 0) = (hV.toSBD.torso tN).bd C_nbrs ∧
    (S.hg.toHGraph.bd C).card = (hV.toSBD.torso tN).lam C_nbrs ∧
    (∀ lv ∈ S.hg.toHGraph.bd C, lv ∈ S.torsoVertSet tN.1 ∧ lv < S.vNext ∧ S.vGlob.getD lv 0 < S.capVG) := by
  intro hV C_nbrs
  have hC_sub_edges : C ⊆ S.hg.toHGraph.edges := fun e he => by
    have heT := hC he
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at heT
    obtain ⟨h, hh, rfl⟩ := heT
    exact (hV.arena_edge_of_half tN ht h hh).1
  have hCn_sub : C_nbrs ⊆ (hV.toSBD.torso tN).edges := fun s hs => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    change _ ∈ S.activeTree.neighborFinset tN
    exact (SimpleGraph.mem_neighborFinset ..).mpr (arenaEdgeNbr_adj hV ht (hC he))
  have hCn_card : C_nbrs.card = C.card :=
    Finset.card_image_of_injOn ((arenaEdgeNbr_injOn hV ht).mono (Finset.coe_subset.mpr hC))
  have hbd_sub_tv : S.hg.toHGraph.bd C ⊆ S.torsoVertSet tN.1 :=
    (S.hg.toHGraph.bd_subset_edgeVerts hC_sub_edges).trans (S.hg.toHGraph.edgeVerts_mono hC)
  have hvGlob_inj_bd : Set.InjOn (fun lv => S.vGlob.getD lv 0) (S.hg.toHGraph.bd C : Set ℕ) :=
    fun a ha b hb hab => hV.arena_vGlob_inj tN ht a (hbd_sub_tv ha) b (hbd_sub_tv hb) hab
  have hbd_eq : (S.hg.toHGraph.bd C).image (fun lv => S.vGlob.getD lv 0) = (hV.toSBD.torso tN).bd C_nbrs := by
    ext gx
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨lv, hlv, rfl⟩
      obtain ⟨⟨e₁, he₁C, _, hlv₁⟩, ⟨e₂, he₂G, he₂notC, hlv₂⟩⟩ := HGraph.mem_bd.mp hlv
      -- `e₂` must also belong to `torsoEdgeSet tN.1` because `lv ∈ torsoVertSet tN.1` and torsos are vertex-disjoint!
      obtain ⟨y, hydeg, hyh, hyhe⟩ := hV.arena_edges_cover e₂ he₂G
      have hlv_y : lv ∈ S.torsoVertSet y.1 := HGraph.mem_edgeVerts.mpr
        ⟨e₂, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hyh, hyhe⟩), hlv₂⟩
      have hyt : y = tN := by
        by_contra hne
        exact Finset.disjoint_left.mp (hV.arena_verts_disj y tN hne hydeg ht) hlv_y (hbd_sub_tv hlv)
      subst y
      have he₂T : e₂ ∈ S.torsoEdgeSet tN.1 := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hyh, hyhe⟩)
      have hs₁ : arenaEdgeNbr hV tN ht e₁ ∈ C_nbrs := Finset.mem_image_of_mem _ he₁C
      have hs₂ : arenaEdgeNbr hV tN ht e₂ ∈ (hV.toSBD.torso tN).edges := by
        change _ ∈ S.activeTree.neighborFinset tN
        exact (SimpleGraph.mem_neighborFinset ..).mpr (arenaEdgeNbr_adj hV ht he₂T)
      have hs₂_not : arenaEdgeNbr hV tN ht e₂ ∉ C_nbrs := fun hm => by
        obtain ⟨e', he'C, heq⟩ := Finset.mem_image.mp hm
        exact he₂notC ((arenaEdgeNbr_injOn hV ht (hC he'C) he₂T heq) ▸ he'C)
      exact HGraph.mem_bd.mpr
        ⟨⟨arenaEdgeNbr hV tN ht e₁, hs₁, hCn_sub hs₁, by
            change S.vGlob.getD lv 0 ∈ hV.toSBD.adh (arenaEdgeNbr hV tN ht e₁) tN
            rw [← arena_inc_image_eq_adh hVA ht (hC he₁C)]; exact Finset.mem_image_of_mem _ hlv₁⟩,
         ⟨arenaEdgeNbr hV tN ht e₂, hs₂, hs₂_not, by
            change S.vGlob.getD lv 0 ∈ hV.toSBD.adh (arenaEdgeNbr hV tN ht e₂) tN
            rw [← arena_inc_image_eq_adh hVA ht he₂T]; exact Finset.mem_image_of_mem _ hlv₂⟩⟩
    · intro hgx
      obtain ⟨⟨s₁, hs₁C, _, hgx₁⟩, ⟨s₂, hs₂E, hs₂notC, hgx₂⟩⟩ := HGraph.mem_bd.mp hgx
      obtain ⟨e₁, he₁C, rfl⟩ := Finset.mem_image.mp hs₁C
      have hs₂_img : s₂ ∈ (S.torsoEdgeSet tN.1).image (arenaEdgeNbr hV tN ht) := by
        rw [arenaEdgeNbr_image_all hV ht]; exact hs₂E
      obtain ⟨e₂, he₂T, rfl⟩ := Finset.mem_image.mp hs₂_img
      have he₂notC : e₂ ∉ C := fun hm => hs₂notC (Finset.mem_image_of_mem _ hm)
      have h1 : gx ∈ (S.hg.toHGraph.inc e₁).image (fun lv => S.vGlob.getD lv 0) := by
        rw [arena_inc_image_eq_adh hVA ht (hC he₁C)]; exact hgx₁
      have h2 : gx ∈ (S.hg.toHGraph.inc e₂).image (fun lv => S.vGlob.getD lv 0) := by
        rw [arena_inc_image_eq_adh hVA ht he₂T]; exact hgx₂
      obtain ⟨lv₁, hlv₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨lv₂, hlv₂, hveq⟩ := Finset.mem_image.mp h2
      have hlv_eq : lv₁ = lv₂ := hV.arena_vGlob_inj tN ht
        lv₁ (HGraph.mem_edgeVerts.mpr ⟨e₁, hC he₁C, hlv₁⟩)
        lv₂ (HGraph.mem_edgeVerts.mpr ⟨e₂, he₂T, hlv₂⟩) hveq.symm
      subst hlv_eq
      have he₂G : e₂ ∈ S.hg.toHGraph.edges := by
        simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he₂T
        obtain ⟨h, hh, rfl⟩ := he₂T
        exact (hV.arena_edge_of_half tN ht h hh).1
      exact ⟨lv₁, HGraph.mem_bd.mpr ⟨⟨e₁, he₁C, hC_sub_edges he₁C, hlv₁⟩, ⟨e₂, he₂G, he₂notC, hlv₂⟩⟩, rfl⟩
  refine ⟨hCn_sub, hCn_card, hbd_eq, ?_, fun lv hlv => ?_⟩
  · unfold HGraph.lam; rw [← hbd_eq, Finset.card_image_of_injOn hvGlob_inj_bd]
  · have htv := hbd_sub_tv hlv
    obtain ⟨e, he, hlve⟩ := HGraph.mem_edgeVerts.mp htv
    simp only [SBDState.torsoEdgeSet, List.mem_toFinset, List.mem_map] at he
    obtain ⟨h, hh, rfl⟩ := he
    exact ⟨htv, hV.arena_verts_lt _ (hV.arena_edge_of_half tN ht h hh).1 lv hlve⟩

/-! ## Pure split post-state characterization and `ValidAdh` / `IsSplitOf` theorem -/

/-- Pure post-state relation of splitting internal node `t` along `C ⊆ E(torso(t))` (`|C| ≥ 2`,
`|C̄| ≥ 2`) into `t` (carrying `C̄`) and `tC = S.nodeNext` (carrying `C`), with new tree edge
`teNew = S.teNext` and translated arena edge IDs `mapOut`. -/
structure IsSplitState (S S' : SBDState) (t : ℕ) (C : List ℕ) (mapOut : List ℕ) : Prop where
  struct' : S'.StructValid
  t_lt : t < S.capN
  t_act : S.nActive.getD t 0 = 1
  t_int : S.nIsLeaf.getD t 0 = 0
  C_nd : C.Nodup
  C_sub : ∀ e ∈ C, e ∈ S.torsoEdgeSet t
  C_ge2 : 2 ≤ C.length
  C_compl_ge2 : C.length + 2 ≤ S.nDeg.getD t 0
  capN_eq : S'.capN = S.capN
  capTE_eq : S'.capTE = S.capTE
  capA_eq : S'.capA = S.capA
  capVG_eq : S'.capVG = S.capVG
  nodeNext_eq : S'.nodeNext = S.nodeNext + 1
  teNext_eq : S'.teNext = S.teNext + 1
  adhNext_ge : S.adhNext ≤ S'.adhNext
  vNext_ge : S.vNext ≤ S'.vNext
  nActive_tC : S'.nActive.getD S.nodeNext 0 = 1
  nActive_other : ∀ x ≠ S.nodeNext, S'.nActive.getD x 0 = S.nActive.getD x 0
  nIsLeaf_tC : S'.nIsLeaf.getD S.nodeNext 0 = 0
  nIsLeaf_other : ∀ x ≠ S.nodeNext, S'.nIsLeaf.getD x 0 = S.nIsLeaf.getD x 0
  nLeafEdge_other : ∀ x ≠ S.nodeNext, S'.nLeafEdge.getD x 0 = S.nLeafEdge.getD x 0
  nDeg_t : S'.nDeg.getD t 0 = S.nDeg.getD t 0 - C.length + 1
  nDeg_tC : S'.nDeg.getD S.nodeNext 0 = C.length + 1
  nDeg_other : ∀ x, x ≠ t → x ≠ S.nodeNext → S'.nDeg.getD x 0 = S.nDeg.getD x 0
  nSize_t : S'.nSize.getD t 0 =
    S.nSize.getD t 0 - (C.length + (C.map (fun e => (S.hg.toHGraph.inc e).card)).sum) +
      (1 + S.hg.toHGraph.lam C.toFinset)
  nSize_tC : S'.nSize.getD S.nodeNext 0 =
    (C.length + (C.map (fun e => (S.hg.toHGraph.inc e).card)).sum) +
      (1 + S.hg.toHGraph.lam C.toFinset)
  nSize_other : ∀ x, x ≠ t → x ≠ S.nodeNext → S'.nSize.getD x 0 = S.nSize.getD x 0
  root_eq : S'.root = S.root
  par_t : S'.nParEdge.getD t 0 =
    if 0 < S.nParEdge.getD t 0 ∧ (∃ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 = S.nParEdge.getD t 0)
    then S.teNext else S.nParEdge.getD t 0
  par_tC : S'.nParEdge.getD S.nodeNext 0 =
    if 0 < S.nParEdge.getD t 0 ∧ (∃ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 = S.nParEdge.getD t 0)
    then S.nParEdge.getD t 0 else S.teNext
  par_other : ∀ x, x ≠ t → x ≠ S.nodeNext → S'.nParEdge.getD x 0 = S.nParEdge.getD x 0
  teActive_new : S'.teActive.getD S.teNext 0 = 1
  teActive_other : ∀ te ≠ S.teNext, S'.teActive.getD te 0 = S.teActive.getD te 0
  adh_new :
    ValidSLL (S'.teAdhHead.getD S.teNext 0) S'.aNext S'.adhNext (S'.teAdhSlots S.teNext) ∧
    (S'.teAdhSlots S.teNext).length = S'.teAdhLen.getD S.teNext 0 ∧
    S'.teAdhLen.getD S.teNext 0 = S.hg.toHGraph.lam C.toFinset ∧
    ((S'.teAdhSlots S.teNext).map (fun a => S'.aVert.getD a 0)).Nodup ∧
    ((S'.teAdhSlots S.teNext).map (fun a => S'.aVert.getD a 0)).toFinset =
      (S.hg.toHGraph.bd C.toFinset).image (fun lv => S.vGlob.getD lv 0) ∧
    ∀ a ∈ S'.teAdhSlots S.teNext, S'.aVert.getD a 0 < S'.capVG
  adh_old : ∀ te < S.teNext, S'.teAdhHead.getD te 0 = S.teAdhHead.getD te 0 ∧
    S'.teAdhLen.getD te 0 = S.teAdhLen.getD te 0
  aPool_old : ∀ s < S.adhNext, S'.aVert.getD s 0 = S.aVert.getD s 0 ∧
    S'.aNext.getD s 0 = S.aNext.getD s 0
  hNew : S'.hNode.getD (2 * S.teNext) 0 = t ∧ S'.hNode.getD (2 * S.teNext + 1) 0 = S.nodeNext ∧
    S'.hOpp.getD (2 * S.teNext) 0 = 2 * S.teNext + 1 ∧ S'.hOpp.getD (2 * S.teNext + 1) 0 = 2 * S.teNext ∧
    S'.hEdge.getD (2 * S.teNext) 0 = S.teNext ∧ S'.hEdge.getD (2 * S.teNext + 1) 0 = S.teNext
  hOpp_old : ∀ h < 2 * S.teNext, S'.hOpp.getD h 0 = S.hOpp.getD h 0
  hEdge_old : ∀ h < 2 * S.teNext, S'.hEdge.getD h 0 = S.hEdge.getD h 0
  hNode_old : ∀ te, S.isActiveTE te → ∀ h ∈ [2 * te, 2 * te + 1],
    S'.hNode.getD h 0 = if S.hNode.getD h 0 = t ∧ S.hTorsoE.getD h 0 ∈ C then S.nodeNext else S.hNode.getD h 0
  dll_other : ∀ x < S.capN, S.nActive.getD x 0 = 1 → x ≠ t →
    S'.nodeHalfEdges x = S.nodeHalfEdges x ∧
    ValidDLL (S'.nEdgeHead.getD x 0) S'.hPrev S'.hNext (2 * S'.teNext) (S'.nodeHalfEdges x)
  dll_t : ValidDLL (S'.nEdgeHead.getD t 0) S'.hPrev S'.hNext (2 * S'.teNext) (S'.nodeHalfEdges t) ∧
    (∀ h, h ∈ S'.nodeHalfEdges t ↔ h = 2 * S.teNext ∨ (h ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD h 0 ∉ C))
  dll_tC : ValidDLL (S'.nEdgeHead.getD S.nodeNext 0) S'.hPrev S'.hNext (2 * S'.teNext) (S'.nodeHalfEdges S.nodeNext) ∧
    (∀ h, h ∈ S'.nodeHalfEdges S.nodeNext ↔ h = 2 * S.teNext + 1 ∨ (h ∈ S.nodeHalfEdges t ∧ S.hTorsoE.getD h 0 ∈ C))
  arena_other : ∀ x < S.capN, S.nActive.getD x 0 = 1 → S.nIsLeaf.getD x 0 = 0 → x ≠ t →
    ∀ h ∈ S.nodeHalfEdges x,
      S'.hTorsoE.getD h 0 = S.hTorsoE.getD h 0 ∧
      S'.hTorsoE.getD h 0 ∈ S'.hg.toHGraph.edges ∧
      S'.eToH.getD (S'.hTorsoE.getD h 0) 0 = h ∧
      S'.hg.toHGraph.inc (S'.hTorsoE.getD h 0) = S.hg.toHGraph.inc (S.hTorsoE.getD h 0)
  arena_t : ∀ h ∈ S'.nodeHalfEdges t,
    let he := S'.hTorsoE.getD h 0
    he ∈ S'.hg.toHGraph.edges ∧ S'.eToH.getD he 0 = h ∧
    (S'.hg.toHGraph.inc he).image (fun lv => S'.vGlob.getD lv 0) =
      ((S'.teAdhSlots (S'.hEdge.getD h 0)).map (fun a => S'.aVert.getD a 0)).toFinset ∧
    S'.hg.toHGraph.inc he ⊆ S.torsoVertSet t
  arena_t_old_preserved : ∀ h ∈ S.nodeHalfEdges t, S.hTorsoE.getD h 0 ∉ C →
    S'.hTorsoE.getD h 0 = S.hTorsoE.getD h 0
  arena_tC : ∀ h ∈ S'.nodeHalfEdges S.nodeNext,
    let he := S'.hTorsoE.getD h 0
    he ∈ S'.hg.toHGraph.edges ∧ S'.eToH.getD he 0 = h ∧
    (S'.hg.toHGraph.inc he).image (fun lv => S'.vGlob.getD lv 0) =
      ((S'.teAdhSlots (S'.hEdge.getD h 0)).map (fun a => S'.aVert.getD a 0)).toFinset ∧
    (∀ lv ∈ S'.hg.toHGraph.inc he, S.vNext ≤ lv)
  arena_cover : ∀ he ∈ S'.hg.toHGraph.edges,
    ∃ x < S'.capN, S'.nActive.getD x 0 = 1 ∧ S'.nIsLeaf.getD x 0 = 0 ∧
      S'.eToH.getD he 0 ∈ S'.nodeHalfEdges x ∧ S'.hTorsoE.getD (S'.eToH.getD he 0) 0 = he
  vGlob_old : ∀ lv < S.vNext, S'.vGlob.getD lv 0 = S.vGlob.getD lv 0
  arena_verts_lt : ∀ he ∈ S'.hg.toHGraph.edges, ∀ lv ∈ S'.hg.toHGraph.inc he,
    lv < S'.vNext ∧ S'.vGlob.getD lv 0 < S'.capVG
  arena_tC_vGlob_inj : ∀ lv₁ ∈ S'.torsoVertSet S.nodeNext, ∀ lv₂ ∈ S'.torsoVertSet S.nodeNext,
    S'.vGlob.getD lv₁ 0 = S'.vGlob.getD lv₂ 0 → lv₁ = lv₂
  mapOut_spec : ∀ i < C.length,
    let h := S.eToH.getD (C.getD i 0) 0
    mapOut.getD i 0 = S'.hTorsoE.getD h 0 ∧ mapOut.getD i 0 ∈ S'.torsoEdgeSet S.nodeNext

/-! ## Word-RAM Lemma 8.2: `sbdSplitMoveLoop` and `sbdSplit` -/

/-- Move loop of Lemma 8.2: for each `i < cLen`, copies arena edge `C[i]` of `torso(t)` into a
fresh edge `heDst` of `torso(tC)`, moves its half-edge `h` from `t`'s DLL to `tC`'s DLL, records
`mapOut[i] := heDst`, deletes `C[i]`, and accumulates `movedSum` and `parMoved`.
Reads `[vNext, tLen]` from `out2P`, writes `[vNext', tLen']` to `out2P` and `[movedSum, parMoved]`
to `outM2P`. -/
wram_def sbdSplitMoveLoop (checkParP addEdgeP copyGlobP unlinkHalfP linkHalfP delEdgeP : ℕ)
    (sbdDescP, t, tC, parT, cPtr, cLen, touchedP, mapOutP, out2P, outM2P) {
  hgDescP := mem[sbdDescP + 1]
  nEdgeHeadP := mem[sbdDescP + 8]
  teAdhLenP := mem[sbdDescP + 11]
  hNodeP := mem[sbdDescP + 12]
  hEdgeP := mem[sbdDescP + 14]
  hPrevP := mem[sbdDescP + 15]
  hNextP := mem[sbdDescP + 16]
  hTorsoEP := mem[sbdDescP + 17]
  vGlobP := mem[sbdDescP + 20]
  eToHP := mem[sbdDescP + 21]
  gMarkP := mem[sbdDescP + 22]
  vNext := mem[out2P]
  tLen := mem[out2P + 1]
  movedSum := 0
  parMoved := 0
  i := 0
  while i < cLen {
    heSrc := mem[cPtr + i]
    h := mem[eToHP + heSrc]
    te := mem[hEdgeP + h]
    alen := mem[teAdhLenP + te]
    movedSum := movedSum + alen
    parMoved := checkParP(parT, te, parMoved)
    heDst := addEdgeP(hgDescP)
    x := copyGlobP(hgDescP, vGlobP, gMarkP, touchedP, heSrc, heDst, vNext, tLen, out2P)
    vNext := mem[out2P]
    tLen := mem[out2P + 1]
    x := unlinkHalfP(nEdgeHeadP, hNodeP, hPrevP, hNextP, h)
    x := linkHalfP(nEdgeHeadP, hNodeP, hPrevP, hNextP, tC, h)
    mem[hTorsoEP + h] := heDst
    mem[eToHP + heDst] := h
    mem[mapOutP + i] := heDst
    x := delEdgeP(hgDescP, heSrc)
    i := i + 1
  }
  mem[out2P] := vNext
  mem[out2P + 1] := tLen
  mem[outM2P] := movedSum
  mem[outM2P + 1] := parMoved
  return 0
}

/-- Pre-loop state bundling the arrays modified by `sbdSplitMoveLoop`. -/
structure SplitLoopIn where
  L : SBDLayout
  S0 : SBDState
  t : ℕ
  tC : ℕ
  teNew : ℕ
  parT : ℕ
  C : List ℕ
  hg0 : HGState
  vGlob0 : List ℕ
  gMark0 : List ℕ
  eToH0 : List ℕ
  nEdgeHead0 : List ℕ
  hNode0 : List ℕ
  hPrev0 : List ℕ
  hNext0 : List ℕ
  hTorsoE0 : List ℕ
  teAdhLen0 : List ℕ
  hEdge0 : List ℕ
  touched0 : List ℕ
  mapOut0 : List ℕ
  vNext0 : ℕ
  tLen0 : ℕ
  slotsT0 : List ℕ
  slotsTC0 : List ℕ
  heNewT : ℕ
  heNewTC : ℕ

/-- Post-loop state returned by `sbdSplitMoveLoop`. -/
structure SplitLoopOut where
  hg : HGState
  vGlob : List ℕ
  gMark : List ℕ
  eToH : List ℕ
  nEdgeHead : List ℕ
  hNode : List ℕ
  hPrev : List ℕ
  hNext : List ℕ
  hTorsoE : List ℕ
  touched : List ℕ
  mapOut : List ℕ
  vNext : ℕ
  tLen : ℕ
  movedSum : ℕ
  parMoved : ℕ
  slotsT : List ℕ
  slotsTC : List ℕ

/-- Invariant of `sbdSplitMoveLoop` after processing `i ≤ C.length` edges of `C`. -/
structure SplitLoopInv (I : SplitLoopIn) (i : ℕ) (O : SplitLoopOut) : Prop where
  hi : i ≤ I.C.length
  hg_valid : O.hg.Valid
  capV : O.hg.capV = I.hg0.capV
  capE : O.hg.capE = I.hg0.capE
  capI : O.hg.capI = I.hg0.capI
  edgeNext : O.hg.edgeNext = I.hg0.edgeNext + i
  incNext : O.hg.incNext = I.hg0.incNext + ((I.C.take i).map fun e => (I.S0.hg.toHGraph.inc e).card).sum
  numEdges : O.hg.numEdges = I.hg0.numEdges
  totalInc : O.hg.totalInc = I.hg0.totalInc
  vDeg_le : ∀ v < I.hg0.capV, O.hg.vDeg.getD v 0 ≤ I.hg0.vDeg.getD v 0 + i
  lenVG : O.vGlob.length = I.hg0.capV
  lenGM : O.gMark.length = I.S0.capVG
  lenEToH : O.eToH.length = I.hg0.capE
  lenNEH : O.nEdgeHead.length = I.S0.capN
  lenHN : O.hNode.length = 2 * I.S0.capTE
  lenHP : O.hPrev.length = 2 * I.S0.capTE
  lenHX : O.hNext.length = 2 * I.S0.capTE
  lenHTE : O.hTorsoE.length = 2 * I.S0.capTE
  lenTC : O.touched.length = I.touched0.length
  lenMO : O.mapOut.length = I.mapOut0.length
  vN_lo : I.vNext0 ≤ O.vNext
  vN_hi : O.vNext ≤ I.vNext0 + ((I.C.take i).map fun e => (I.S0.hg.toHGraph.inc e).card).sum
  tL_lo : I.tLen0 ≤ O.tLen
  tL_hi : O.tLen ≤ I.tLen0 + ((I.C.take i).map fun e => (I.S0.hg.toHGraph.inc e).card).sum
  vG_old : ∀ lv < I.vNext0, O.vGlob.getD lv 0 = I.vGlob0.getD lv 0
  gM_inv : ∀ gx < I.S0.capVG, 0 < O.gMark.getD gx 0 →
    I.S0.vNext ≤ O.gMark.getD gx 0 - 1 ∧ O.gMark.getD gx 0 - 1 < O.vNext ∧
    O.vGlob.getD (O.gMark.getD gx 0 - 1) 0 = gx
  tc_b : ∀ j < O.tLen, O.touched.getD j 0 < I.S0.capVG
  tc_nz : ∀ gx < I.S0.capVG, O.gMark.getD gx 0 ≠ 0 → ∃ j < O.tLen, O.touched.getD j 0 = gx
  movedSum_eq : O.movedSum = ((I.C.take i).map fun e => (I.S0.hg.toHGraph.inc e).card).sum
  parMoved_eq : O.parMoved =
    if 0 < I.parT ∧ ∃ e ∈ I.C.take i, I.hEdge0.getD (I.S0.eToH.getD e 0) 0 = I.parT then 1 else 0
  -- DLL invariants
  dll_t : ValidDLL (O.nEdgeHead.getD I.t 0) O.hPrev O.hNext (2 * (I.teNew + 1)) O.slotsT
  dll_tC : ValidDLL (O.nEdgeHead.getD I.tC 0) O.hPrev O.hNext (2 * (I.teNew + 1)) O.slotsTC
  slotsT_mem : ∀ h, h ∈ O.slotsT ↔ h = 2 * I.teNew ∨ (h ∈ I.S0.nodeHalfEdges I.t ∧ I.S0.hTorsoE.getD h 0 ∉ I.C.take i)
  slotsTC_mem : ∀ h, h ∈ O.slotsTC ↔ h = 2 * I.teNew + 1 ∨ (h ∈ I.S0.nodeHalfEdges I.t ∧ I.S0.hTorsoE.getD h 0 ∈ I.C.take i)
  neh_other : ∀ x, x ≠ I.t → x ≠ I.tC → O.nEdgeHead.getD x 0 = I.nEdgeHead0.getD x 0
  hp_other : ∀ x, x ∉ I.slotsT0 → x ∉ I.slotsTC0 →
    O.hPrev.getD x 0 = I.hPrev0.getD x 0 ∧ O.hNext.getD x 0 = I.hNext0.getD x 0
  hNode_eq : ∀ h < 2 * (I.teNew + 1),
    O.hNode.getD h 0 =
      if h ∈ I.S0.nodeHalfEdges I.t ∧ I.S0.hTorsoE.getD h 0 ∈ I.C.take i then I.tC else I.hNode0.getD h 0
  -- Arena edge invariants
  edges_eq : ∀ he, he ∈ O.hg.toHGraph.edges ↔
    (he ∈ I.hg0.toHGraph.edges ∧ he ∉ I.C.take i) ∨
    (∃ j < i, he = I.hg0.edgeNext + j)
  inc_old : ∀ he ∈ I.hg0.toHGraph.edges, he ∉ I.C.take i →
    O.hg.toHGraph.inc he = I.hg0.toHGraph.inc he
  eToH_old : ∀ he < I.hg0.edgeNext, O.eToH.getD he 0 = I.eToH0.getD he 0
  hTorsoE_not_moved : ∀ h, ¬ (h ∈ I.S0.nodeHalfEdges I.t ∧ I.S0.hTorsoE.getD h 0 ∈ I.C.take i) →
    O.hTorsoE.getD h 0 = I.hTorsoE0.getD h 0
  moved_props : ∀ j < i,
    let e := I.C.getD j 0
    let h := I.S0.eToH.getD e 0
    let heDst := I.hg0.edgeNext + j
    O.hTorsoE.getD h 0 = heDst ∧ O.eToH.getD heDst 0 = h ∧ O.mapOut.getD j 0 = heDst ∧
    (∀ lv ∈ O.hg.toHGraph.inc heDst, I.S0.vNext ≤ lv ∧ lv < O.vNext ∧ O.vGlob.getD lv 0 < I.S0.capVG ∧
      O.gMark.getD (O.vGlob.getD lv 0) 0 = lv + 1) ∧
    (O.hg.toHGraph.inc heDst).image (fun lv => O.vGlob.getD lv 0) =
      (I.S0.hg.toHGraph.inc e).image (fun lu => I.S0.vGlob.getD lu 0)
  heNewTC_props : ∀ lv ∈ O.hg.toHGraph.inc I.heNewTC,
    I.S0.vNext ≤ lv ∧ lv < O.vNext ∧ O.vGlob.getD lv 0 < I.S0.capVG ∧
    O.gMark.getD (O.vGlob.getD lv 0) 0 = lv + 1

def splitLoopPre (w : ℕ) (I : SplitLoopIn) : Prop :=
  I.S0.StructValid ∧
  I.t < I.S0.capN ∧ I.S0.nActive.getD I.t 0 = 1 ∧ I.S0.nIsLeaf.getD I.t 0 = 0 ∧
  I.tC = I.S0.nodeNext ∧ I.tC < I.S0.capN ∧ I.t ≠ I.tC ∧
  I.teNew = I.S0.teNext ∧ I.teNew < I.S0.capTE ∧
  I.C.Nodup ∧ (∀ e ∈ I.C, e ∈ I.S0.torsoEdgeSet I.t) ∧
  -- `S0` properties needed inside the loop
  (∀ h, h ∈ I.S0.nodeHalfEdges I.t →
    let he := I.S0.hTorsoE.getD h 0
    he ∈ I.S0.hg.toHGraph.edges ∧ I.S0.eToH.getD he 0 = h ∧
    I.S0.hEdge.getD h 0 < I.teNew ∧
    (I.S0.hg.toHGraph.inc he).card = I.teAdhLen0.getD (I.hEdge0.getD h 0) 0 ∧
    (∀ lv ∈ I.S0.hg.toHGraph.inc he, lv < I.S0.vNext ∧ I.S0.vGlob.getD lv 0 < I.S0.capVG) ∧
    (∀ lv₁ ∈ I.S0.hg.toHGraph.inc he, ∀ lv₂ ∈ I.S0.hg.toHGraph.inc he,
      I.S0.vGlob.getD lv₁ 0 = I.S0.vGlob.getD lv₂ 0 → lv₁ = lv₂)) ∧
  (∀ h ∈ I.S0.nodeHalfEdges I.t, h < 2 * I.teNew ∧ 1 ≤ h) ∧
  (I.S0.nodeHalfEdges I.t).Nodup ∧
  -- Initial loop state `I` matches `SplitLoopInv I 0`
  I.hg0.Valid ∧ I.hg0.capV = I.S0.hg.capV ∧ I.hg0.capE = I.S0.hg.capE ∧ I.hg0.capI = I.S0.hg.capI ∧
  (∀ e ∈ I.C, e ∈ I.hg0.toHGraph.edges ∧ e < I.hg0.edgeNext ∧ I.hg0.toHGraph.inc e = I.S0.hg.toHGraph.inc e) ∧
  I.heNewTC ∈ I.hg0.toHGraph.edges ∧ I.heNewTC ∉ I.C ∧
  (∀ lv ∈ I.hg0.toHGraph.inc I.heNewTC,
    I.S0.vNext ≤ lv ∧ lv < I.vNext0 ∧ I.vGlob0.getD lv 0 < I.S0.capVG ∧
    I.gMark0.getD (I.vGlob0.getD lv 0) 0 = lv + 1) ∧
  I.S0.vNext ≤ I.vNext0 ∧
  (∀ lv < I.S0.vNext, I.vGlob0.getD lv 0 = I.S0.vGlob.getD lv 0) ∧
  (∀ gx < I.S0.capVG, 0 < I.gMark0.getD gx 0 →
    I.S0.vNext ≤ I.gMark0.getD gx 0 - 1 ∧ I.gMark0.getD gx 0 - 1 < I.vNext0 ∧
    I.vGlob0.getD (I.gMark0.getD gx 0 - 1) 0 = gx) ∧
  (∀ j < I.tLen0, I.touched0.getD j 0 < I.S0.capVG) ∧
  (∀ gx < I.S0.capVG, I.gMark0.getD gx 0 ≠ 0 → ∃ j < I.tLen0, I.touched0.getD j 0 = gx) ∧
  I.vGlob0.length = I.hg0.capV ∧ I.gMark0.length = I.S0.capVG ∧ I.eToH0.length = I.hg0.capE ∧
  I.nEdgeHead0.length = I.S0.capN ∧ I.hNode0.length = 2 * I.S0.capTE ∧
  I.hPrev0.length = 2 * I.S0.capTE ∧ I.hNext0.length = 2 * I.S0.capTE ∧
  I.hTorsoE0.length = 2 * I.S0.capTE ∧ I.teAdhLen0.length = I.S0.capTE ∧
  I.hEdge0.length = 2 * I.S0.capTE ∧
  (∀ e ∈ I.C, I.eToH0.getD e 0 = I.S0.eToH.getD e 0) ∧
  (∀ h ∈ I.S0.nodeHalfEdges I.t, I.hEdge0.getD h 0 = I.S0.hEdge.getD h 0 ∧ I.hNode0.getD h 0 = I.t) ∧
  ValidDLL (I.nEdgeHead0.getD I.t 0) I.hPrev0 I.hNext0 (2 * (I.teNew + 1)) I.slotsT0 ∧
  ValidDLL (I.nEdgeHead0.getD I.tC 0) I.hPrev0 I.hNext0 (2 * (I.teNew + 1)) I.slotsTC0 ∧
  (∀ h, h ∈ I.slotsT0 ↔ h = 2 * I.teNew ∨ h ∈ I.S0.nodeHalfEdges I.t) ∧
  (∀ h, h ∈ I.slotsTC0 ↔ h = 2 * I.teNew + 1) ∧
  -- Capacity and word-size bounds
  (let sumC := (I.C.map fun e => (I.S0.hg.toHGraph.inc e).card).sum
   I.vNext0 + sumC ≤ I.hg0.capV ∧
   I.hg0.edgeNext + I.C.length ≤ I.hg0.capE ∧
   I.hg0.incNext + sumC ≤ I.hg0.capI ∧
   I.tLen0 + sumC ≤ I.touched0.length ∧
   I.C.length ≤ I.mapOut0.length ∧
   I.vNext0 + sumC + 1 < 2 ^ w ∧
   I.tLen0 + sumC < 2 ^ w ∧
   I.hg0.numEdges + 2 < 2 ^ w ∧
   I.hg0.totalInc + sumC < 2 ^ w ∧
   (∀ lv < I.hg0.capV, I.hg0.vDeg.getD lv 0 + I.C.length + 1 < 2 ^ w) ∧
   I.C.length + 1 < 2 ^ w ∧
   sumC + 1 < 2 ^ w) ∧
  I.L.AddrsOk I.S0 w

def sbdSplitMoveLoopSpec (w : ℕ) : Spec SplitLoopIn where
  pre := fun I args =>
    ⨆ (cP : ℕ) (tcP : ℕ) (moP : ℕ) (o2P : ℕ) (om2P : ℕ) (m0 : ℕ) (m1 : ℕ),
      ⌜args = [I.L.descP, I.t, I.tC, I.parT, cP, I.C.length, tcP, moP, o2P, om2P] ∧
        splitLoopPre w I ∧
        cP + I.C.length < 2 ^ w ∧ tcP + I.touched0.length < 2 ^ w ∧
        moP + I.mapOut0.length < 2 ^ w ∧ o2P + 2 < 2 ^ w ∧ om2P + 2 < 2 ^ w⌝ *
      Assn.list I.L.descP I.L.descList *
      Assn.list I.L.nEdgeHeadP I.nEdgeHead0 *
      Assn.list I.L.teAdhLenP I.teAdhLen0 *
      Assn.list I.L.hNodeP I.hNode0 *
      Assn.list I.L.hEdgeP I.hEdge0 *
      Assn.list I.L.hPrevP I.hPrev0 *
      Assn.list I.L.hNextP I.hNext0 *
      Assn.list I.L.hTorsoEP I.hTorsoE0 *
      hgAssn I.L.hgL I.hg0 *
      Assn.list I.L.vGlobP I.vGlob0 *
      Assn.list I.L.eToHP I.eToH0 *
      Assn.list I.L.gMarkP I.gMark0 *
      Assn.list cP I.C *
      Assn.list tcP I.touched0 *
      Assn.list moP I.mapOut0 *
      (o2P ↦ I.vNext0) * (o2P + 1 ↦ I.tLen0) *
      (om2P ↦ m0) * (om2P + 1 ↦ m1)
  post := fun I args r =>
    ⨆ (cP : ℕ) (tcP : ℕ) (moP : ℕ) (o2P : ℕ) (om2P : ℕ) (O : SplitLoopOut),
      ⌜args = [I.L.descP, I.t, I.tC, I.parT, cP, I.C.length, tcP, moP, o2P, om2P] ∧
        r = 0 ∧ SplitLoopInv I I.C.length O⌝ *
      Assn.list I.L.descP I.L.descList *
      Assn.list I.L.nEdgeHeadP O.nEdgeHead *
      Assn.list I.L.teAdhLenP I.teAdhLen0 *
      Assn.list I.L.hNodeP O.hNode *
      Assn.list I.L.hEdgeP I.hEdge0 *
      Assn.list I.L.hPrevP O.hPrev *
      Assn.list I.L.hNextP O.hNext *
      Assn.list I.L.hTorsoEP O.hTorsoE *
      hgAssn I.L.hgL O.hg *
      Assn.list I.L.vGlobP O.vGlob *
      Assn.list I.L.eToHP O.eToH *
      Assn.list I.L.gMarkP O.gMark *
      Assn.list cP I.C *
      Assn.list tcP O.touched *
      Assn.list moP O.mapOut *
      (o2P ↦ O.vNext) * (o2P + 1 ↦ O.tLen) *
      (om2P ↦ O.movedSum) * (om2P + 1 ↦ O.parMoved)

end MinorDecomp

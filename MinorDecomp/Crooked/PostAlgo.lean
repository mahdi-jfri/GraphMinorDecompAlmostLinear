module

public import MinorDecomp.Crooked.MainMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Post-Hit Restricting & Emission Pipeline `crookedPathsPost` for Lemma 12.1

Given a realizing transaction `tx` in `augGridGraph S (4q - 4)` returned by `pathsOnAllowedPairs`,
`crookedPathsPost` runs the linear-time post-processing pipeline of Lemma 12.1 (`buildSitePos`,
`extractSegments`, `cropCapsLoop`, `cropVisitsLoop`, `finalizeTx`), writes `(outPtr, T.encode.length)`
into `(hp, hp + 1)`, packs all intermediate scratch buffers into `Assn.block pEnd (outPtr - pEnd)`,
and returns `outEnd = outPtr + T.encode.length`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

theorem cp_block_merge {a b k : ℕ} (hab : a ≤ b) :
    Assn.block a (b - a) * Assn.block b k = Assn.block a (b + k - a) := by
  have hb : b = a + (b - a) := by wr_omega
  conv_lhs => rhs; rw [hb]
  rw [← Assn.block_add]
  congr 1; wr_omega

theorem cp_tank_free_merge_gc {a b k1 k2 r : ℕ} (hab : a + k1 = b) :
    Assn.free b (k2 + r) * Assn.tank a (k1 + 0) ≤ Assn.free a r * Assn.gc := by
  calc Assn.free b (k2 + r) * Assn.tank a (k1 + 0)
      ≤ Assn.free b (k2 + r) * (Assn.free a (k1 + 0) * Assn.gc) :=
        Assn.mul_le_mul_of_le le_rfl (cp_tank_le_free_gc a (k1 + 0))
    _ = (Assn.free a (k1 + 0) * Assn.free b (k2 + r)) * Assn.gc := by ac_rfl
    _ ≤ (Assn.free a r * Assn.gc) * Assn.gc := by
        apply Assn.mul_le_mul_of_le _ le_rfl
        rw [Nat.add_zero, ← hab, ← cp_free_split,
          show k1 + (k2 + r) = r + (k1 + k2) by wr_omega, cp_free_split]
        exact Assn.mul_le_mul_of_le le_rfl (cp_free_le_gc (a + r) (k1 + k2))
    _ = Assn.free a r * Assn.gc := by rw [mul_assoc, Assn.gc_mul_gc]

private theorem cp_merge_post_blocks {pEnd gN txLen0 segsLen u sLen q : ℕ}
    (hseg : segsLen ≤ txLen0) :
    let segsPtr0 := pEnd + gN
    let slicesPtr0 := segsPtr0 + 6 * txLen0
    let pairsPtr0 := slicesPtr0 + (u + u)
    let ePtr0 := pairsPtr0 + (u + u)
    let capAtPtr0 := ePtr0 + (u + u)
    let out4Ptr0 := capAtPtr0 + sLen
    let chosenPtr0 := out4Ptr0 + 4
    let outPtr0 := chosenPtr0 + q
    Assn.block pEnd gN *
      Assn.block segsPtr0 (6 * segsLen) *
      Assn.block (segsPtr0 + 6 * segsLen) (6 * (txLen0 - segsLen)) *
      Assn.block slicesPtr0 (2 * u) *
      Assn.block pairsPtr0 (2 * u) *
      Assn.block ePtr0 (2 * u) *
      Assn.block capAtPtr0 sLen *
      Assn.block out4Ptr0 4 *
      Assn.block chosenPtr0 q =
      Assn.block pEnd (outPtr0 - pEnd) := by
  intro segsPtr0 slicesPtr0 pairsPtr0 ePtr0 capAtPtr0 out4Ptr0 chosenPtr0 outPtr0
  have hsegs : Assn.block segsPtr0 (6 * segsLen) *
      Assn.block (segsPtr0 + 6 * segsLen) (6 * (txLen0 - segsLen)) =
      Assn.block segsPtr0 (6 * txLen0) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  have h0 : Assn.block pEnd gN = Assn.block pEnd (segsPtr0 - pEnd) := by
    congr 1; dsimp only [segsPtr0]; wr_omega
  rw [h0, mul_assoc (Assn.block pEnd (segsPtr0 - pEnd)), hsegs,
    cp_block_merge (by dsimp only [segsPtr0]; wr_omega),
    show segsPtr0 + 6 * txLen0 = slicesPtr0 from rfl,
    cp_block_merge (by dsimp only [slicesPtr0, segsPtr0]; wr_omega),
    show slicesPtr0 + 2 * u = pairsPtr0 by dsimp only [pairsPtr0]; wr_omega,
    cp_block_merge (by dsimp only [pairsPtr0, slicesPtr0, segsPtr0]; wr_omega),
    show pairsPtr0 + 2 * u = ePtr0 by dsimp only [ePtr0]; wr_omega,
    cp_block_merge (by dsimp only [ePtr0, pairsPtr0, slicesPtr0, segsPtr0]; wr_omega),
    show ePtr0 + 2 * u = capAtPtr0 by dsimp only [capAtPtr0]; wr_omega,
    cp_block_merge (by dsimp only [capAtPtr0, ePtr0, pairsPtr0, slicesPtr0, segsPtr0]; wr_omega),
    show capAtPtr0 + sLen = out4Ptr0 from rfl,
    cp_block_merge (by dsimp only [out4Ptr0, capAtPtr0, ePtr0, pairsPtr0, slicesPtr0, segsPtr0]; wr_omega),
    show out4Ptr0 + 4 = chosenPtr0 from rfl,
    cp_block_merge (by dsimp only [chosenPtr0, out4Ptr0, capAtPtr0, ePtr0, pairsPtr0, slicesPtr0, segsPtr0]; wr_omega)]

structure CrookedPostInput where
  q : ℕ
  S : Society
  Ps : List Path
  F : TrimmedSegFamily S (2 * q - 2) Ps
  r : ℕ

def crookedPathsPostSpec (w : ℕ) : Spec CrookedPostInput where
  pre := fun inp args =>
    ⨆ (sPtr : ℕ) (txPtr : ℕ) (pEnd : ℕ) (hp : ℕ),
      let u := 2 * inp.q - 2
      let txWords := (Transaction.mk inp.Ps).encode
      ⌜args = [inp.q, sPtr, txPtr, txWords.length, pEnd, hp] ∧
        4 ≤ inp.q ∧ inp.S.IsValid ∧ 2 * u ≤ inp.S.sites.length ∧
        inp.Ps.length = u ∧
        txWords.length ≤ cpMaxSegs inp.q inp.S.size ∧
        (∀ k (hk : k < inp.Ps.length),
          (inp.Ps[k]'hk).verts.length = (inp.Ps[k]'hk).edges.length + 1) ∧
        (∀ k : Fin u, inp.F.chains k = splitPathSegs inp.S k.1 (inp.Ps.getD k.1 ⟨[], []⟩)
          (firstOrigIdx inp.S (inp.Ps.getD k.1 ⟨[], []⟩)) (lastOrigIdx inp.S (inp.Ps.getD k.1 ⟨[], []⟩))) ∧
        (∀ k : Fin u,
          let P := inp.Ps.getD k.1 ⟨[], []⟩
          P.verts.length = P.edges.length + 1 ∧
          firstOrigIdx inp.S P < lastOrigIdx inp.S P ∧
          lastOrigIdx inp.S P < P.verts.length ∧
          P.verts.getD (firstOrigIdx inp.S P) 0 ∈ inp.S.sites ∧
          P.verts.getD (lastOrigIdx inp.S P) 0 ∈ inp.S.sites) ∧
        sPtr + inp.S.encode.length < 2 ^ w ∧
        txPtr + txWords.length < 2 ^ w ∧
        hp + 2 < 2 ^ w ∧
        pEnd + cpPostSpace inp.q inp.S.size + inp.r < 2 ^ w⌝ *
      Assn.list sPtr inp.S.encode *
      Assn.list txPtr txWords *
      (hp ↦ 0) * (hp + 1 ↦ 0) *
      Assn.free pEnd (cpPostSpace inp.q inp.S.size + inp.r)
  post := fun inp args ret =>
    ⨆ (sPtr : ℕ) (txPtr : ℕ) (pEnd : ℕ) (hp : ℕ) (outPtr : ℕ) (T : Transaction),
      let txWords := (Transaction.mk inp.Ps).encode
      ⌜args = [inp.q, sPtr, txPtr, txWords.length, pEnd, hp] ∧
        ret = outPtr + T.encode.length ∧
        pEnd ≤ outPtr ∧
        outPtr + T.encode.length ≤ pEnd + cpPostSpace inp.q inp.S.size ∧
        T.IsTransaction inp.S ∧ T.IsCrooked inp.S.sites ∧ T.paths.length = inp.q⌝ *
      Assn.list sPtr inp.S.encode *
      Assn.list txPtr txWords *
      (hp ↦ outPtr) * (hp + 1 ↦ T.encode.length) *
      Assn.block pEnd (outPtr - pEnd) *
      Assn.list outPtr T.encode *
      Assn.free (outPtr + T.encode.length) inp.r

def crookedPathsPostCost (q N : ℕ) : ℕ :=
  2 * cpPostSpace q N + cpPostTime q N + 250

wram_def crookedPathsPost (sitePosP extSegP capLoopP visLoopP finP : ℕ)
    (q, sPtr, txPtr, txLen, pEnd, hp) {
  gN := mem[sPtr]
  gM := mem[sPtr + 1]
  n := mem[sPtr + 2 + gM + gM]
  u := q + q - 2
  m := u + u
  segsPtr := sitePosP(sPtr, pEnd)
  slicesPtr := segsPtr + 6 * txLen
  pairsPtr := slicesPtr + m
  ePtr := pairsPtr + m
  capAtPtr := ePtr + m
  out4Ptr := capAtPtr + n
  chosenPtr := out4Ptr + 4
  outPtr := chosenPtr + q
  totalSegs := extSegP(txPtr, u, gN, gM, n, txLen, pEnd, segsPtr, slicesPtr, pairsPtr, capAtPtr)
  t1 := capLoopP(u, n, totalSegs, segsPtr, slicesPtr, pairsPtr, ePtr, capAtPtr)
  t2 := visLoopP(u, segsPtr, slicesPtr, pairsPtr, ePtr, out4Ptr)
  outEnd := finP(q, u, txPtr, segsPtr, slicesPtr, pairsPtr, ePtr, chosenPtr, outPtr)
  mem[hp] := outPtr
  mem[hp + 1] := outEnd - outPtr
  return outEnd
}

set_option maxHeartbeats 800000 in
theorem crookedPathsPost_meets {w : ℕ} {p : Program}
    {f sitePosP extSegP capLoopP visLoopP finP : ℕ}
    (hp_proc : p.procs[f]? = some (crookedPathsPost sitePosP extSegP capLoopP visLoopP finP))
    (hsitePos : 1 < 2 ^ w → Meets w p sitePosP ((buildSitePosSpec w).withCost fun x _ => buildSitePosCost x.1.graph.n x.1.sites.length))
    (hextSeg : 1 < 2 ^ w → Meets w p extSegP ((extractSegmentsSpec w).withCost fun inp _ =>
      extractSegmentsCost inp.S.sites.length (Transaction.mk inp.Ps).encode.length inp.u))
    (hcapLoop : 1 < 2 ^ w → Meets w p capLoopP ((cropCapsLoopSpec w).withCost fun inp _ =>
      cropCapsLoopCost inp.S.sites.length inp.segs.length inp.u))
    (hvisLoop : 1 < 2 ^ w → Meets w p visLoopP ((cropVisitsLoopSpec w).withCost fun inp _ =>
      cropVisitsLoopCost inp.segs.length inp.u))
    (hfin : 1 < 2 ^ w → Meets w p finP ((finalizeTxSpec w).withCost fun inp _ =>
      finalizeTxCost inp.q (Transaction.mk inp.Ps).encode.length)) :
    Meets w p f ((crookedPathsPostSpec w).withCost fun inp _ => crookedPathsPostCost inp.q inp.S.size) := by
  sep_enter inp with hq hS h2u hPs_len htx_le hPs_pe hchains hpathProps hsfit htxfit hhpfit hpostfit
  rcases inp with ⟨q, S, Ps, F, r⟩
  dsimp only at hq hS h2u hPs_len htx_le hPs_pe hchains hpathProps hsfit htxfit hhpfit hpostfit ⊢
  let N := S.size
  let u := 2 * q - 2
  let m := 4 * q - 4
  let txLen0 := (Transaction.mk Ps).encode.length
  let outBud := 2 * txLen0 + 3 * q + 1
  let postSp := S.graph.n + 6 * txLen0 + (u + u) + (u + u) + (u + u) + S.sites.length + 4 + q + outBud
  have hsn : S.sites.length ≤ S.graph.n := society_sites_length_le_n hS
  have hgn_le : S.graph.n ≤ N := by simp [N, Society.size, Graph.size]
  have hgm_le : S.graph.m ≤ N := by simp [N, Society.size, Graph.size]
  have hs_len : S.encode.length = 2 + 2 * S.graph.m + 1 + S.sites.length := by
    have := society_encode_length S; wr_omega
  have hgN_get : S.encode[0]'(by wr_omega) = S.graph.n := society_encode_getElem_gN S
  have hgM_get : S.encode[1]'(by wr_omega) = S.graph.m := society_encode_getElem_gM S
  have hn_get : S.encode[2 + 2 * S.graph.m]'(by wr_omega) = S.sites.length := society_encode_getElem_sitesLen S
  have hpostSp_le : postSp ≤ cpPostSpace q N := by
    dsimp only [postSp, outBud, txLen0, cpPostSpace, N, u] at htx_le ⊢; wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hsitePos' := hsitePos hw1
  have hextSeg' := hextSeg hw1
  have hcapLoop' := hcapLoop hw1
  have hvisLoop' := hvisLoop hw1
  have hfin' := hfin hw1
  have h2q_lt : q + q < 2 ^ w := by
    have : 2 * u ≤ cpPostSpace q S.size := by unfold cpPostSpace; dsimp only [u]; wr_omega
    wr_omega
  have h4q_lt : u + u < 2 ^ w := by
    have : 4 * q ≤ cpPostSpace q S.size := by unfold cpPostSpace; dsimp only; wr_omega
    wr_omega
  obtain ⟨remTail, hremTail⟩ : ∃ x, cpPostSpace q N - postSp = x := ⟨_, rfl⟩
  have hsp_post : cpPostSpace q N + r = postSp + (remTail + r) := by wr_omega
  sep_apply (congrArg (Assn.free pEnd) hsp_post)
  sep_apply cp_free_split pEnd postSp (remTail + r)
  sep_apply (show Assn.free pEnd postSp = Assn.tank pEnd postSp * $ (-(postSp : ℤ)) by
    exact cp_free_eq_tank_debt pEnd postSp)
  have hcarve : postSp = S.graph.n + (6 * txLen0 + ((u + u) + ((u + u) + ((u + u) + (S.sites.length + (4 + (q + outBud))))))) := by
    dsimp only [postSp]; wr_omega
  sep_apply (congrArg (Assn.tank pEnd) hcarve)
  sep_apply Assn.tank_take pEnd S.graph.n _
  sep_apply Assn.tank_take (pEnd + S.graph.n) (6 * txLen0) _
  sep_apply Assn.tank_take (pEnd + S.graph.n + 6 * txLen0) (u + u) _
  sep_apply Assn.tank_take (pEnd + S.graph.n + 6 * txLen0 + (u + u)) (u + u) _
  sep_apply Assn.tank_take (pEnd + S.graph.n + 6 * txLen0 + (u + u) + (u + u)) (u + u) _
  sep_apply Assn.tank_take (pEnd + S.graph.n + 6 * txLen0 + (u + u) + (u + u) + (u + u)) S.sites.length _
  sep_apply Assn.tank_take (pEnd + S.graph.n + 6 * txLen0 + (u + u) + (u + u) + (u + u) + S.sites.length) 4 _
  sep_apply Assn.tank_take (pEnd + S.graph.n + 6 * txLen0 + (u + u) + (u + u) + (u + u) + S.sites.length + 4) q _
  have hlist_to_tank : ∀ (ptr k : ℕ), Assn.list ptr (List.replicate k 0) =
      Assn.tank ptr k * $ (-(k : ℤ)) := fun ptr k => by
    rw [← Assn.free, cp_free_eq_tank_debt]
  have hpost_fit : pEnd + postSp + (remTail + r) < 2 ^ w := by
    dsimp only [N] at hremTail hpostSp_le; wr_omega
  have hpost_fit' : pEnd + S.graph.n + 6 * txLen0 + (u + u) + (u + u) + (u + u) + S.sites.length + 4 + q + outBud + r < 2 ^ w := by
    dsimp only [postSp] at hpost_fit; wr_omega
  have hgm_lt : S.graph.m < 2 ^ w := by wr_omega
  have hgn_lt : S.graph.n < 2 ^ w := by wr_omega
  have hu4 : 4 ≤ u := by dsimp only [u]; wr_omega
  have hrep_u_len : (List.replicate (u + u) 0).length = 2 * u := by simp; wr_omega
  sep_step -- gN := mem[sPtr]
  sep_step -- gM := mem[sPtr + 1]
  have hgN_eq : gN = S.graph.n := hgN.trans hgN_get
  have hgM_eq : gM = S.graph.m := hgM.trans hgM_get
  subst hgN_eq; subst hgM_eq
  sep_step -- n := mem[sPtr + 2 + gM + gM]
  have hn_eq : n = S.sites.length := by
    rw [hn]; convert hn_get using 2; wr_omega
  subst hn_eq
  sep_step -- u := q + q - 2
  have hu_eq : u_1 = u := by dsimp only [u]; wr_omega
  subst hu_eq
  sep_step -- m := u + u
  sep_apply (show Assn.list pEnd (List.replicate S.graph.n 0) =
      Assn.tank pEnd (S.graph.n + 0) * $ (-(S.graph.n : ℤ)) by
    rw [Nat.add_zero]; exact hlist_to_tank pEnd S.graph.n)
  sep_step from (S, 0) -- segsPtr := sitePosP(sPtr, pEnd)
  subst hsegsPtr
  sep_apply (show Assn.tank (pEnd + S.graph.n) 0 = 1 by simp [Assn.tank])
  let segsPtr0 := pEnd + S.graph.n
  let slicesPtr0 := segsPtr0 + 6 * txLen0
  let pairsPtr0 := slicesPtr0 + (u + u)
  let ePtr0 := pairsPtr0 + (u + u)
  let capAtPtr0 := ePtr0 + (u + u)
  let out4Ptr0 := capAtPtr0 + S.sites.length
  let chosenPtr0 := out4Ptr0 + 4
  let outPtr0 := chosenPtr0 + q
  sep_step -- slicesPtr
  sep_step -- pairsPtr
  sep_step -- ePtr
  sep_step -- capAtPtr
  sep_step -- out4Ptr
  sep_step -- chosenPtr
  sep_step -- outPtr
  sep_apply (show Assn.list segsPtr0 (List.replicate (6 * txLen0) 0) =
      Assn.tank segsPtr0 (6 * txLen0) * $ (-(6 * txLen0 : ℤ)) by
    simpa using hlist_to_tank segsPtr0 (6 * txLen0))
  sep_apply (show Assn.list slicesPtr0 (List.replicate (u + u) 0) =
      Assn.tank slicesPtr0 (2 * u) * $ (-(m : ℤ)) by
    rw [show u + u = 2 * u by wr_omega, show m = 2 * u by dsimp only [m, u]; wr_omega]
    exact hlist_to_tank slicesPtr0 (2 * u))
  sep_apply (show Assn.list pairsPtr0 (List.replicate (u + u) 0) =
      Assn.tank pairsPtr0 (2 * u) * $ (-(m : ℤ)) by
    rw [show u + u = 2 * u by wr_omega, show m = 2 * u by dsimp only [m, u]; wr_omega]
    exact hlist_to_tank pairsPtr0 (2 * u))
  sep_apply (show Assn.list capAtPtr0 (List.replicate S.sites.length 0) =
      Assn.tank capAtPtr0 S.sites.length * $ (-(S.sites.length : ℤ)) by
    exact hlist_to_tank capAtPtr0 S.sites.length)
  sep_step from (⟨S, u, Ps, F, txLen0⟩ : ExtractSegInput)
  let segs0 := (flattenChains F).1
  let slices0 := (flattenChains F).2
  have hsegs0_le : segs0.length ≤ txLen0 := by assumption
  obtain ⟨chainBase, hbase_le, hbase_get, hbase_ord, hbase_cov, hinit_inv⟩ := initSlices_inv hS F
  sep_step from (⟨S, u, Ps, F, segs0, chainBase, slices0,
    List.replicate (u + u) 0, txLen0⟩ : CropCapsLoopInput)
  have hvis0 : VisitInv S u Ps F segs0 chainBase slices' := by assumption
  have houtE1_len : outE.length = 2 * u := by assumption
  sep_step from (⟨S, u, Ps, F, segs0, chainBase, slices', outE,
    List.replicate 4 0⟩ : CropVisitsLoopInput)
  have hvis1 : VisitInv S u Ps F segs0 chainBase slices'_1 := by assumption
  have htv1 : totalVisits slices'_1 ≤ 1 := by assumption
  have houtE2_len : outE_1.length = 2 * u := by assumption
  have hout4_len : out4.length = 4 := by assumption
  sep_step from (⟨S, q, Ps, F, segs0, chainBase, slices'_1, outE_1,
    List.replicate q 0, outBud, 0⟩ : FinalizeTxInput)
  have hT_len_le : T.encode.length ≤ outBud := by assumption
  have hT_tx : T.IsTransaction S := by assumption
  have hT_cr : T.IsCrooked S.sites := by assumption
  have hT_q : T.paths.length = q := by assumption
  have hslices2_len : slices'_2.length = u := by assumption
  have houtE3_len : outE_2.length = 2 * u := by assumption
  have hchosen_len : chosen.length = q := by assumption
  sep_apply Assn.list_le_block (a := pEnd) (n := S.graph.n) (l := sitePosTable S) (sitePosTable_length S)
  sep_apply Assn.list_le_block (a := segsPtr0) (n := 6 * segs0.length) (l := flatSegRecs Ps segs0) (flatSegRecs_length _ _)
  sep_apply cp_tank_le_block_gc (segsPtr0 + 6 * segs0.length) (6 * (txLen0 - segs0.length))
  sep_apply Assn.list_le_block (a := slicesPtr0) (n := 2 * u) (l := pairEnds slices'_2)
    (by rw [length_pairEnds, hslices2_len])
  sep_apply Assn.list_le_block (a := pairsPtr0) (n := 2 * u) (l := pairEnds (sliceIdxPairs segs0 slices'_2))
    (by rw [length_pairEnds, sliceIdxPairs, List.length_map, hslices2_len])
  sep_apply Assn.list_le_block (a := ePtr0) (n := 2 * u) (l := outE_2) houtE3_len
  sep_apply Assn.list_le_block (a := capAtPtr0) (n := S.sites.length) (l := applyCapAt (List.replicate S.sites.length txLen0) 0 segs0)
    (by rw [applyCapAt_length, List.length_replicate])
  sep_apply Assn.list_le_block (a := out4Ptr0) (n := 4) (l := out4) hout4_len
  sep_apply Assn.list_le_block (a := chosenPtr0) (n := q) (l := chosen) hchosen_len
  sep_apply cp_merge_post_blocks (pEnd := pEnd) (gN := S.graph.n) (txLen0 := txLen0)
    (segsLen := segs0.length) (u := u) (sLen := S.sites.length) (q := q) hsegs0_le
  sep_apply cp_tank_free_merge_gc (a := outPtr0 + T.encode.length) (b := pEnd + postSp)
    (k1 := outBud - T.encode.length) (k2 := remTail) (r := r)
    (by dsimp only [outPtr0, chosenPtr0, out4Ptr0, capAtPtr0, ePtr0, pairsPtr0, slicesPtr0,
          segsPtr0, postSp]; wr_omega)
  have hpostTime_le :
      buildSitePosCost S.graph.n S.sites.length +
      extractSegmentsCost S.sites.length txLen0 u +
      cropCapsLoopCost S.sites.length segs0.length u +
      cropVisitsLoopCost segs0.length u +
      finalizeTxCost q txLen0 ≤ cpPostTime q N := by
    dsimp only [cpPostTime, N, u] at htx_le ⊢
    have h1 : buildSitePosCost S.graph.n S.sites.length ≤ buildSitePosCost S.size S.size := by
      unfold buildSitePosCost; wr_omega
    have h2 : extractSegmentsCost S.sites.length txLen0 (2 * q - 2) ≤
        extractSegmentsCost S.size (cpMaxSegs q S.size) (2 * q - 2) := by
      unfold extractSegmentsCost; dsimp only [txLen0]; wr_omega
    have h3 : cropCapsLoopCost S.sites.length segs0.length (2 * q - 2) ≤
        cropCapsLoopCost S.size (cpMaxSegs q S.size) (2 * q - 2) := by
      unfold cropCapsLoopCost
      have := Nat.mul_le_mul_right (cropCapStepCost (2 * q - 2) + 55)
        (show segs0.length ≤ cpMaxSegs q S.size by dsimp only [txLen0] at hsegs0_le; wr_omega)
      wr_omega
    have h4 : cropVisitsLoopCost segs0.length (2 * q - 2) ≤
        cropVisitsLoopCost (cpMaxSegs q S.size) (2 * q - 2) := by
      unfold cropVisitsLoopCost
      have := Nat.mul_le_mul_right (cropVisitStepCost (2 * q - 2) + findTwoVisitsCost (2 * q - 2) + 50)
        (show segs0.length ≤ cpMaxSegs q S.size by dsimp only [txLen0] at hsegs0_le; wr_omega)
      wr_omega
    have h5 : finalizeTxCost q txLen0 ≤ finalizeTxCost q (cpMaxSegs q S.size) := by
      unfold finalizeTxCost emitFinalTxCost; dsimp only [txLen0]; wr_omega
    wr_omega
  have hcred_nat : postSp + S.graph.n + 6 * txLen0 + m + m + S.sites.length +
      buildSitePosCost S.graph.n S.sites.length +
      extractSegmentsCost S.sites.length txLen0 u +
      cropCapsLoopCost S.sites.length segs0.length u +
      cropVisitsLoopCost segs0.length u +
      finalizeTxCost q txLen0 + 250 ≤ crookedPathsPostCost q N := by
    dsimp only [crookedPathsPostCost, postSp, outBud, cpPostSpace, N, u, m]
      at hpostSp_le hpostTime_le htx_le ⊢
    wr_omega
  have hcast : (postSp : ℤ) + S.graph.n + 6 * txLen0 + m + m + S.sites.length +
      buildSitePosCost S.graph.n S.sites.length +
      extractSegmentsCost S.sites.length txLen0 u +
      cropCapsLoopCost S.sites.length segs0.length u +
      cropVisitsLoopCost segs0.length u +
      finalizeTxCost q txLen0 + 250 ≤ crookedPathsPostCost q N := by exact_mod_cast hcred_nat
  have hout_ge : pEnd ≤ outPtr0 := by
    dsimp only [outPtr0, chosenPtr0, out4Ptr0, capAtPtr0, ePtr0, pairsPtr0, slicesPtr0, segsPtr0]; wr_omega
  have hout_le : outPtr0 + T.encode.length ≤ pEnd + cpPostSpace q N := by
    dsimp only [outPtr0, chosenPtr0, out4Ptr0, capAtPtr0, ePtr0, pairsPtr0, slicesPtr0, segsPtr0, postSp]
      at hpostSp_le ⊢
    wr_omega
  sep_step -- mem[hp] := outPtr
  sep_step -- mem[hp + 1] := outEnd - outPtr
  sep_apply (show (hp + 1 ↦ (outPtr0 + T.encode.length) - outPtr0) = (hp + 1 ↦ T.encode.length) by
    congr 1; wr_omega)
  sep_step -- return outEnd
  dsimp only [u, m, N, txLen0, outBud, postSp, segs0] at hcast ⊢
  wr_linarith

end MinorDecomp

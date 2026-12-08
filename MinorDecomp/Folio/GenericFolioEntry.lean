module

public import MinorDecomp.Folio.GenericFolioBounds
import MinorDecomp.Wram.FastArithHook

/-!
# Entry-point verification for `[KPS, Lemma 8.1]` (`gfEntry_meets`)
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

private lemma entry_repack_find (k δ n m hp winIdx winLen : ℕ)
    {subFlat availL winL : List ℕ}
    (hsub : subFlat.length = (subsetsOfSize (2 * k + δ) (k + δ)).length * (k + δ))
    (hav : availL.length = 2 * k + δ)
    (hwin : winL.length = winLen)
    (hwin_le : winLen ≤ Flow.flowSpace n)
    (hwinIdx : winIdx < (subsetsOfSize (2 * k + δ) (k + δ)).length) :
    let K := k + δ
    let h' := 2 * k + δ
    let subs := subsetsOfSize h' K
    let slSz := trySliceSize n m
    let incSz := n + 1 + (m + m) + (m + m)
    let subTbl := hp + 6 + K
    let p1 := subTbl + subs.length * K
    let p2 := p1 + n + n
    let p3 := p2 + h'
    let p4 := p3 + n + n + (2 + (m + m)) + 2
    let p5 := p4 + winIdx * slSz + incSz
    Assn.block (hp + 6) K *
      Assn.list subTbl subFlat *
      Assn.block p1 (n + n) *
      Assn.list p2 availL *
      Assn.block p3 (n + n + (2 + (m + m)) + 2) *
      Assn.block p4 (winIdx * slSz + incSz) *
      Assn.list p5 winL *
      Assn.block (p5 + winLen) (Flow.flowSpace n - winLen) *
      Assn.block (p4 + (winIdx + 1) * slSz) ((subs.length - (winIdx + 1)) * slSz) ≤
    Assn.block (hp + 6) (gfFindSpace k δ n m) := by
  dsimp only
  wr_set K := k + δ; wr_set h' := 2 * k + δ; wr_set subs := subsetsOfSize h' K
  wr_set slSz := trySliceSize n m; wr_set incSz := n + 1 + (m + m) + (m + m)
  wr_set subTbl := hp + 6 + K; wr_set p1 := subTbl + subs.length * K
  wr_set p2 := p1 + n + n; wr_set p3 := p2 + h'
  wr_set p4 := p3 + n + n + (2 + (m + m)) + 2; wr_set p5 := p4 + winIdx * slSz + incSz
  have hb_sub := Assn.list_le_block (a := subTbl) hsub
  have hb_av := Assn.list_le_block (a := p2) hav
  have hb_win := Assn.list_le_block (a := p5) hwin
  have h1 : Assn.block p5 winLen * Assn.block (p5 + winLen) (Flow.flowSpace n - winLen) =
      Assn.block p5 (Flow.flowSpace n) := by
    rw [block_mul_block rfl, Nat.add_sub_of_le hwin_le]
  have h2 : Assn.block p4 (winIdx * slSz + incSz) * Assn.block p5 (Flow.flowSpace n) =
      Assn.block p4 ((winIdx + 1) * slSz) := by
    rw [block_mul_block (by dsimp only [p5]; wr_omega)]; congr 1
    have : slSz = incSz + Flow.flowSpace n := rfl
    rw [Nat.add_mul, Nat.one_mul, this]; wr_omega
  have h3 : Assn.block p4 ((winIdx + 1) * slSz) *
      Assn.block (p4 + (winIdx + 1) * slSz) ((subs.length - (winIdx + 1)) * slSz) =
      Assn.block p4 (subs.length * slSz) := by
    rw [block_mul_block rfl, ← Nat.add_mul, Nat.add_sub_of_le (by wr_omega)]
  calc _ ≤ Assn.block (hp + 6) K * Assn.block subTbl (subs.length * K) *
        Assn.block p1 (n + n) * Assn.block p2 h' *
        Assn.block p3 (n + n + (2 + (m + m)) + 2) *
        Assn.block p4 (winIdx * slSz + incSz) *
        Assn.block p5 winLen *
        Assn.block (p5 + winLen) (Flow.flowSpace n - winLen) *
        Assn.block (p4 + (winIdx + 1) * slSz) ((subs.length - (winIdx + 1)) * slSz) := by gcongr
    _ = Assn.block (hp + 6) K * Assn.block subTbl (subs.length * K) *
        Assn.block p1 (n + n) * Assn.block p2 h' *
        Assn.block p3 (n + n + (2 + (m + m)) + 2) *
        Assn.block p4 (subs.length * slSz) := by
        simp only [mul_assoc]
        rw [← mul_assoc (Assn.block p5 winLen), h1,
            ← mul_assoc (Assn.block p4 _), h2, h3]
    _ = Assn.block (hp + 6) (gfFindSpace k δ n m) := by
        rw [block_mul_block (a' := subTbl) rfl,
            block_mul_block (by dsimp only [p1, subTbl]; wr_omega),
            block_mul_block (by dsimp only [p2, p1, subTbl]; wr_omega),
            block_mul_block (by dsimp only [p3, p2, p1, subTbl]; wr_omega),
            block_mul_block (by dsimp only [p4, p3, p2, p1, subTbl]; wr_omega)]
        unfold gfFindSpace; congr 1; dsimp only [K, h', subs, slSz]; wr_omega

private lemma entry_repack_phase23 (k δ hp : ℕ) {G : Graph} (hG : G.IsValid)
    {metaL : List ℕ} (hmeta : metaL.length = 4) :
    let findSp := gfFindSpace k δ G.n G.m
    let p2Sp := gfPrepPhase2Space k δ G.n G.m
    let p3Sp := gfPhase3Space k δ G.n
    let rAddr := hp + 6 + findSp + gfRowGenScratch k δ + 2
    let incA := rAddr + (rowTable k δ).length
    Assn.list (hp + 2) metaL *
      Assn.block (hp + 6) findSp *
      Assn.block (hp + 6 + findSp) (gfRowGenScratch k δ + 2) *
      Assn.list rAddr (rowTable k δ) *
      Wram.incAssn incA (incA + G.n + 1) (incA + G.n + 1 + (G.m + G.m)) G *
      Assn.block (hp + 6 + findSp + p2Sp) p3Sp ≤
    Assn.block (hp + 2) (4 + findSp + (p2Sp + p3Sp)) := by
  dsimp only
  wr_set findSp := gfFindSpace k δ G.n G.m
  wr_set p2Sp := gfPrepPhase2Space k δ G.n G.m
  wr_set p3Sp := gfPhase3Space k δ G.n
  wr_set rAddr := hp + 6 + findSp + gfRowGenScratch k δ + 2
  wr_set incA := rAddr + (rowTable k δ).length
  wr_set incSz := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  have hinc : Wram.incAssn incA (incA + G.n + 1) (incA + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block incA incSz := by
    unfold Wram.incAssn Assn.adj
    have hnb_len : (targets G.n (Wram.incNbrList G)).length = G.m + G.m := by
      rw [length_targets]; exact Wram.start_incNbrList_eq hG
    have heb_len : (targets G.n (Wram.incEidList G)).length = G.m + G.m := by
      rw [length_targets, Wram.start_incEidList_eq]; exact Wram.start_incNbrList_eq hG
    calc _ ≤ Assn.block incA (G.n + 1) * Assn.block (incA + G.n + 1) (G.m + G.m) *
            Assn.block (incA + G.n + 1 + (G.m + G.m)) (G.m + G.m) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets ..))
            (Assn.list_le_block hnb_len)) (Assn.list_le_block heb_len)
      _ = Assn.block incA incSz := by
          rw [block_mul_block (by wr_omega), block_mul_block (by wr_omega)]
  have hb_meta := Assn.list_le_block (a := hp + 2) hmeta
  have hb_rt := Assn.list_le_block (a := rAddr) (n := (rowTable k δ).length) rfl
  have hp2_eq : gfRowGenScratch k δ + 2 + (rowTable k δ).length + incSz = p2Sp := rfl
  calc _ ≤ Assn.block (hp + 2) 4 * Assn.block (hp + 6) findSp *
        Assn.block (hp + 6 + findSp) (gfRowGenScratch k δ + 2) *
        Assn.block rAddr (rowTable k δ).length *
        Assn.block incA incSz *
        Assn.block (hp + 6 + findSp + p2Sp) p3Sp := by gcongr
    _ = Assn.block (hp + 2) (4 + findSp + (p2Sp + p3Sp)) := by
        rw [block_mul_block (by wr_omega),
            block_mul_block (by wr_omega),
            block_mul_block (by dsimp only [rAddr]; wr_omega),
            block_mul_block (by dsimp only [incA, rAddr]; wr_omega),
            block_mul_block (by rw [Nat.add_assoc (4 + findSp), Nat.add_assoc (4 + findSp), hp2_eq]; wr_omega)]
        congr 1; wr_omega

set_option maxHeartbeats 1200000 in
theorem gfEntry_meets {w : ℕ} {p : Program} {f runFindP prepPhase2P runBuildEmitP : ℕ}
    (hp : p.procs[f]? = some (gfEntry runFindP prepPhase2P runBuildEmitP))
    (hfind : ∀ k δ, Meets w p runFindP ((gfRunFindSpec w k δ).withCost fun x _ =>
      gfRunFindCost k δ x.1.n x.1.m))
    (hprep : ∀ k δ, Meets w p prepPhase2P ((gfPrepPhase2Spec w k δ).withCost fun x _ =>
      gfPrepPhase2Cost k δ x.1.n x.1.m))
    (hbe : ∀ k δ, Meets w p runBuildEmitP ((gfRunBuildEmitSpec w k δ).withCost fun x _ =>
      gfRunBuildEmitCost k δ x.1.n x.1.m x.2.2.1)) :
    Meets w p f (genericFolioSpec w fun x => genericFolioBudConst x.1 x.2) := by
  sep_enter inp with hG hXlen hXnd hXlt hh hM hMnd hg_fit hx_fit hbo_fit hbv_fit hce_fit hhp_fit
  wr_set k := inp.k; wr_set δ := inp.δ; wr_set K := k + δ; wr_set h' := 2 * k + δ
  wr_set subs := subsetsOfSize h' K
  wr_set slSz := trySliceSize inp.G.n inp.G.m
  wr_set bud := genericFolioBudConst k δ * (inp.G.size + 1)
  wr_set findSp := gfFindSpace k δ inp.G.n inp.G.m
  wr_set p2Sp := gfPrepPhase2Space k δ inp.G.n inp.G.m
  wr_set p3Sp := gfPhase3Space k δ inp.G.n
  wr_set beSp := gfBuildEmitSpace k δ inp.G.n inp.G.m
  wr_set outCap := genericFolioOutCap k δ inp.G.n
  wr_set used := 6 + findSp + beSp + outCap
  have hbeSp_def : beSp = p2Sp + p3Sp := rfl
  have hS_pos : 1 ≤ inp.G.size + 1 := by wr_omega
  have hbud_ge_const : genericFolioBudConst k δ ≤ bud := Nat.le_mul_of_pos_right _ hS_pos
  have hconst_b := genericFolioBudConst_bounds k δ
  have hused_le : used ≤ bud := by
    dsimp only [bud, used, findSp, beSp, outCap, Graph.size]
    exact genericFolio_space_le k δ inp.G.n inp.G.m
  have hg_enc : inp.G.encode.length = 2 + (inp.G.m + inp.G.m) := by
    have hlen : ∀ es : List (ℕ × ℕ), (es.flatMap fun p => [p.1, p.2]).length = 2 * es.length := by
      intro es; induction es with
      | nil => simp
      | cons e t ih => simp [ih]; wr_omega
    simp only [Graph.encode, encPairs, List.length_cons, hlen, Graph.m]; wr_omega
  have hg_fit' : gAddr + 2 + (inp.G.m + inp.G.m) < 2 ^ w := by rw [hg_enc] at hg_fit; wr_omega
  have hMe_w : inp.M.edge.length < 2 ^ w := by wr_omega
  -- Split `Assn.free hp (bud + inp.r)` into header(2), resMeta(4), findSp, p2Sp, p3Sp, outCap, preserved `r`, unused tail
  have hfree_all : Assn.free hp_1 (bud + inp.r) =
      Assn.free hp_1 2 *
      Assn.free (hp_1 + 2) 4 *
      Assn.free (hp_1 + 6) findSp *
      Assn.free (hp_1 + 6 + findSp) p2Sp *
      Assn.free (hp_1 + 6 + findSp + p2Sp) p3Sp *
      Assn.free (hp_1 + 6 + findSp + p2Sp + p3Sp) outCap *
      Assn.free (hp_1 + used) inp.r *
      Assn.free (hp_1 + used + inp.r) (bud - used) := by
    have hsum : bud + inp.r = 2 + (4 + (findSp + (p2Sp + (p3Sp + (outCap + (inp.r + (bud - used))))))) := by
      dsimp only [used, beSp, gfBuildEmitSpace, p2Sp, p3Sp]; wr_omega
    rw [hsum, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add]
    have ha1 : hp_1 + 2 + 4 = hp_1 + 6 := by wr_omega
    have hu1 : hp_1 + (6 + (findSp + (p2Sp + (p3Sp + outCap)))) = hp_1 + used := by
      dsimp only [used, beSp, gfBuildEmitSpace, p2Sp, p3Sp]; wr_omega
    simp only [Assn.free, Nat.add_assoc, ha1, hu1, mul_assoc]
  sep_apply hfree_all
  -- Pointer setup
  sep_step; sep_step -- resMeta := hp + 2, scratch := hp + 6
  -- Step 1: `gfRunFind`
  have hMM_unfold : minorModelAssn brOff brVerts clEdges inp.h inp.M =
      Assn.list brOff (offsets inp.h fun i => inp.M.branch.getD i []) *
      Assn.list brVerts (targets inp.h fun i => inp.M.branch.getD i []) *
      Assn.list clEdges inp.M.edge := rfl
  sep_apply hMM_unfold
  have hfind_kδ := hfind k δ
  sep_step from (inp.G, inp.X, inp.h, inp.M)
  sep_apply hMM_unfold.symm
  -- Read `[avail, wBuf, winFlow, s2]` from `resMeta`
  sep_step -- avail := mem[resMeta]
  sep_step -- wBuf := mem[resMeta + 1]
  sep_step -- winFlow := mem[resMeta + 2]
  sep_step -- s2 := mem[resMeta + 3]
  wr_set subTbl := hp_1 + 6 + K
  wr_set p1 := subTbl + subs.length * K
  wr_set p2 := p1 + inp.G.n + inp.G.n
  wr_set p3 := p2 + h'
  wr_set p4 := p3 + inp.G.n + inp.G.n + (2 + (inp.G.m + inp.G.m)) + 2
  wr_set incSz := inp.G.n + 1 + (inp.G.m + inp.G.m) + (inp.G.m + inp.G.m)
  wr_set p5 := p4 + winIdx * slSz + incSz
  have hav_eq : avail = p2 := by simpa [p2, p1, subTbl, K, h', subs] using havail
  have hwb_eq : wBuf = subTbl + winIdx * K := by simpa [subTbl, K] using hwBuf
  have hwf_eq : winFlow = p5 := by simpa [p5, p4, p3, p2, p1, subTbl, K, h', subs, slSz, incSz] using hwinFlow
  have hs2_eq : s2 = hp_1 + 6 + findSp := by simpa [findSp] using hs2
  subst hav_eq; subst hwb_eq; subst hwf_eq; subst hs2_eq
  -- Step 2: `gfPrepPhase2`
  have hprep_kδ := hprep k δ
  sep_step from (inp.G, [p2, subTbl + winIdx * K, p5, hp_1 + 6 + findSp])
  -- Split `subs.flatten` at `winIdx` so `wBuf` holds `S = subs[winIdx]`
  have hwin_lt : winIdx < subs.length := by assumption
  wr_set S := subs[winIdx]'hwin_lt
  have hS_getD : subs.getD winIdx [] = S := List.getD_eq_getElem subs [] hwin_lt
  have hps_S : Flow.IsDisjointABPaths (contractOnBranches inp.G inp.M (S.map ((availPrefix inp.M inp.X.toFinset h' inp.h).getD · 0)))
      (↑(Finset.range inp.G.n)) (↑inp.X.toFinset)
      (↑(branchRepSet inp.M (S.map ((availPrefix inp.M inp.X.toFinset h' inp.h).getD · 0)))) ps := by
    rwa [← hS_getD]
  have hsubs_len_K : ∀ s ∈ subs, s.length = K := fun s hs => (mem_subsetsOfSize_iff.mp hs).1
  obtain ⟨hflat, hpref_len⟩ := gf_flatten_split_at hsubs_len_K hwin_lt
  unfold gfFindOutAssn
  have hsub_split : Assn.list subTbl subs.flatten =
      Assn.list subTbl (subs.take winIdx).flatten *
      Assn.list (subTbl + winIdx * K) S *
      Assn.list (subTbl + winIdx * K + K) (subs.drop (winIdx + 1)).flatten := by
    rw [hflat, Assn.list_append, Assn.list_append, List.length_append, hpref_len,
      hsubs_len_K S (List.getElem_mem hwin_lt)]
    simp only [Nat.add_assoc]; rfl
  sep_apply hsub_split
  -- Establish hypotheses for `gfRunBuildEmit`
  wr_set availL := availPrefix inp.M inp.X.toFinset h' inp.h
  have hS_len : S.length = K := hsubs_len_K S (List.getElem_mem hwin_lt)
  have hS_pw : S.Pairwise (· < ·) := (mem_subsetsOfSize_iff.mp (List.getElem_mem hwin_lt)).2.1
  have hS_nd : S.Nodup := hS_pw.imp fun h => Nat.ne_of_lt h
  have hS_lt : ∀ idx ∈ S, idx < availL.length := fun idx hidx => by
    have := (mem_subsetsOfSize_iff.mp (List.getElem_mem hwin_lt)).2.2 idx hidx; wr_omega
  have havail_nd : availL.Nodup := (List.nodup_range.filter _).sublist (List.take_sublist _ _)
  have havail_lt : ∀ bi ∈ availL, bi < inp.h := fun bi hbi =>
    List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hbi)).1
  have havail_disj : ∀ bi ∈ availL, Disjoint (inp.M.branch.getD bi []).toFinset inp.X.toFinset := fun bi hbi =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hbi)).2
  have hW_nd : (S.map (availL.getD · 0)).Nodup := by
    refine List.Nodup.map_on ?_ hS_nd
    intro a ha b hb heq
    have ha' := hS_lt a ha; have hb' := hS_lt b hb
    rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at heq
    exact (List.Nodup.getElem_inj_iff havail_nd).mp heq
  have hW_disjX : ∀ bi ∈ S.map (availL.getD · 0), Disjoint (inp.M.branch.getD bi []).toFinset inp.X.toFinset := by
    intro bi hbi; rcases List.mem_map.mp hbi with ⟨idx, hidx, rfl⟩
    have hlt := hS_lt idx hidx
    rw [List.getD_eq_getElem _ _ hlt]; exact havail_disj _ (List.getElem_mem hlt)
  have hXcard : inp.X.toFinset.card = k := by rw [List.toFinset_card_of_nodup hXnd, hXlen]
  have hMod : inp.M.IsModel (completeGraph inp.h) inp.G := hM.1
  sep_apply (congrArg (Assn.list p5) (by assumption : winOut = 0 :: ps.length :: ps.flatMap Path.encode))
  have hwinOut_len_w : (0 :: ps.length :: ps.flatMap Path.encode).length < 2 ^ w := by
    have h1 : winOut.length ≤ 3 * inp.G.n + 3 := by assumption
    have h2 : (0 :: ps.length :: ps.flatMap Path.encode).length = winOut.length := by
      rw [← (by assumption : winOut = 0 :: ps.length :: ps.flatMap Path.encode)]
    have h3 : 4 * inp.G.n ≤ findSp := by unfold findSp gfFindSpace; dsimp only; wr_omega
    wr_omega
  have hp2_fit : hp_1 + 6 + findSp + gfRowGenScratch k δ + 2 + (rowTable k δ).length +
      inp.G.n + 1 + (inp.G.m + inp.G.m) + (inp.G.m + inp.G.m) < 2 ^ w := by
    have : gfPrepPhase2Space k δ inp.G.n inp.G.m =
        gfRowGenScratch k δ + 2 + (rowTable k δ).length + (inp.G.n + 1 + (inp.G.m + inp.G.m) + (inp.G.m + inp.G.m)) := rfl
    wr_omega
  -- Step 3: `gfRunBuildEmit`
  have hbe_kδ := hbe k δ
  sep_step from (inp.G, inp.M, inp.h, inp.X, availL, S, ps,
    hp_1 + 6 + findSp + gfRowGenScratch k δ + 2,
    hp_1 + 6 + findSp + gfRowGenScratch k δ + 2 + (rowTable k δ).length,
    hp_1 + 6 + findSp + p2Sp)
  -- Recombine `subs.flatten` and collapse `[hp + 2, outPtr)` into `Assn.block (hp + 2) (outPtr - (hp + 2))`
  sep_apply hsub_split.symm
  have hsub_len_f : subs.flatten.length = subs.length * K := subTable_length k δ
  have hwinOut_len : (0 :: ps.length :: ps.flatMap Path.encode).length = winOut.length := by
    rw [← (by assumption : winOut = 0 :: ps.length :: ps.flatMap Path.encode)]
  have hwinOut_le_fl : winOut.length ≤ Flow.flowSpace inp.G.n := by
    have h1 : winOut.length ≤ 3 * inp.G.n + 3 := by assumption
    unfold Flow.flowSpace; wr_omega
  sep_apply (entry_repack_find k δ inp.G.n inp.G.m hp_1 winIdx winOut.length
    hsub_len_f (by assumption : availL.length = h') hwinOut_len hwinOut_le_fl hwin_lt)
  sep_apply (entry_repack_phase23 k δ hp_1 hG (metaL := [_, _, _, _]) rfl)
  -- Drop unused tail `Assn.free (hp_1 + used + inp.r) (bud - used)` via `le_gc`
  have hgc_tail : Assn.free (hp_1 + used + inp.r) (bud - used) ≤ Assn.gc := (Assn.noDebt_list _ _).le_gc
  sep_apply hgc_tail
  have hv_eq : v = hp_1 + used := by
    have hv1 : v = hp_1 + 6 + findSp + p2Sp + p3Sp + outCap := by assumption
    rw [hv1]; dsimp only [used, beSp, gfBuildEmitSpace, p2Sp, p3Sp]; wr_omega
  have hv_le_bud : v ≤ hp_1 + bud := by rw [hv_eq]; wr_omega
  refine SE.ret (v := v) (EvalsTo.reg 16) (by rfl : (((Expr.reg 16).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
  unfold genericFolioSpec; dsimp only
  sep_exists gAddr, xAddr, brOff, brVerts, clEdges, hp_1, (hp_1 + 6 + findSp + p2Sp + p3Sp), out
  have hcost : (gfRunFindCost k δ inp.G.n inp.G.m : ℤ) + (gfPrepPhase2Cost k δ inp.G.n inp.G.m : ℤ) +
      (gfRunBuildEmitCost k δ inp.G.n inp.G.m inp.h : ℤ) + 200 ≤
      (genericFolioBudConst k δ : ℤ) * ((inp.G.n : ℤ) + (inp.G.m : ℤ) + 1) := by
    exact_mod_cast genericFolio_cost_le k δ inp.G.n inp.G.m inp.h (h_le_n_of_cliqueModel hM.1)
  have hnonneg : (0 : ℤ) ≤ ↑bud - 10 - ↑(gfRunFindCost k δ inp.G.n inp.G.m) - 20 - 7 -
      ↑(gfPrepPhase2Cost k δ inp.G.n inp.G.m) - 14 - ↑(gfRunBuildEmitCost k δ inp.G.n inp.G.m inp.h) - 14 - 2 := by
    dsimp only [bud]; unfold Graph.size; push_cast; ring_nf at hcost ⊢; wr_linarith only [hcost]
  -- remaining credit bound after `sep_exists`
  wr_linarith only [hnonneg]


end

end MinorDecomp

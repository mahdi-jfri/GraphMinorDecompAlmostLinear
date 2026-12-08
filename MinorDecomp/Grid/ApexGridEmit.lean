module

public import MinorDecomp.Grid.ApexGridEmitEdges
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2d emission procedures (`agEmitTopApex`) and `agEmitMod` for `[KPS, Lemma 5.7]`

This file completes Phase 2 emission on top of `MinorDecomp.Grid.ApexGridEmitEdges`, verifying
`agEmitTopApex` and assembling the deterministic Phase 2 module `agEmitMod`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ### Procedure 2.8: `agEmitTopApex` -/

/-- Emit `1 :: u :: (explicitTopApexModel p M Mgrid star).encode` at `outAddr[0 ..]` and return `outLen`. -/
wram_def agEmitTopApex (emitBrP emitEdP : ℕ)
    (brOff, brVerts, clEdges, par, attach, starLeaf, starChild, selIdx, selRows,
     p, q, c1, c2, tr, n, u, outAddr) {
  mem[outAddr] := 1
  mem[outAddr + 1] := u
  mem[outAddr + 2] := p * p
  pos := 3
  i := 0
  parI := 0
  j := 0
  kPos := 0
  while i < p {
    j := 0
    while j < p {
      if parI == 0 {
        kPos := j
      } else {
        kPos := p - 1 - j
      }
      pos := emitBrP(brOff, brVerts, par, attach, starLeaf, starChild, selIdx, selRows,
                     p, q, c1, c2, tr, n, i, kPos, parI, outAddr, pos)
      j := j + 1
    }
    i := i + 1
    parI := 1 - parI
  }
  pos := emitEdP(clEdges, selRows, p, q, c1, c2, tr, outAddr, pos)
  return pos
}

def agEmitTopApexSpec (w : ℕ) : Spec (AgEmitCtx × ℕ × List ℕ) where
  pre := fun (ctx, u, outBase) args =>
    let Mgrid := explicitGridModel ctx.q ctx.p ctx.c1 ctx.c2 ctx.tr ctx.selRows
    let star := agStarOf ctx.T₀ ctx.n ctx.p ctx.attArr ctx.sLeaf ctx.sChild ctx.selIdx
    let M' := explicitTopApexModel ctx.p ctx.M Mgrid star
    let out := 1 :: u :: M'.encode
    ⨆ (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ) (parA : ℕ) (attA : ℕ)
      (slA : ℕ) (scA : ℕ) (siA : ℕ) (srA : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, clEdges, parA, attA, slA, scA, siA, srA,
             ctx.p, ctx.q, ctx.c1, ctx.c2, ctx.tr, ctx.n, u, outAddr] ∧
      ctx.Valid w ∧ ctx.M.edge.length = (apexGrid ctx.q).m ∧
      u < ctx.n ∧ M'.branch.flatten.length ≤ ctx.n ∧ Mgrid.branch.flatten.length ≤ ctx.q * ctx.q ∧
      out.length ≤ outBase.length ∧
      (apexGrid ctx.q).m + ctx.q * ctx.q + 10 < 2 ^ w ∧ outBase.length < 2 ^ w⌝ *
      Assn.list brOff (offsets (ctx.q * ctx.q + 1) fun y => ctx.M.branch.getD y []) *
      Assn.list brVerts (targets (ctx.q * ctx.q + 1) fun y => ctx.M.branch.getD y []) *
      Assn.list clEdges ctx.M.edge *
      Assn.list parA ctx.par *
      Assn.list attA ctx.attArr *
      Assn.list slA ctx.sLeaf *
      Assn.list scA ctx.sChild *
      Assn.list siA ctx.selIdx *
      Assn.list srA ctx.selRows *
      Assn.list outAddr outBase
  post := fun (ctx, u, outBase) args res =>
    let Mgrid := explicitGridModel ctx.q ctx.p ctx.c1 ctx.c2 ctx.tr ctx.selRows
    let star := agStarOf ctx.T₀ ctx.n ctx.p ctx.attArr ctx.sLeaf ctx.sChild ctx.selIdx
    let M' := explicitTopApexModel ctx.p ctx.M Mgrid star
    let out := 1 :: u :: M'.encode
    ⨆ (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ) (parA : ℕ) (attA : ℕ)
      (slA : ℕ) (scA : ℕ) (siA : ℕ) (srA : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, clEdges, parA, attA, slA, scA, siA, srA,
             ctx.p, ctx.q, ctx.c1, ctx.c2, ctx.tr, ctx.n, u, outAddr] ∧
      res = out.length⌝ *
      Assn.list brOff (offsets (ctx.q * ctx.q + 1) fun y => ctx.M.branch.getD y []) *
      Assn.list brVerts (targets (ctx.q * ctx.q + 1) fun y => ctx.M.branch.getD y []) *
      Assn.list clEdges ctx.M.edge *
      Assn.list parA ctx.par *
      Assn.list attA ctx.attArr *
      Assn.list slA ctx.sLeaf *
      Assn.list scA ctx.sChild *
      Assn.list siA ctx.selIdx *
      Assn.list srA ctx.selRows *
      Assn.list outAddr (out ++ outBase.drop out.length)

def agEmitTopApexCost (n p q : ℕ) : ℕ := 50 * n + 100 * (q * q) + 870 * (p * p) + 150 * p + 300

set_option maxHeartbeats 1200000 in
theorem agEmitTopApex_meets {w : ℕ} {prog : Program} {f emitBrP emitEdP : ℕ}
    (hp : prog.procs[f]? = some (agEmitTopApex emitBrP emitEdP))
    (hbr : Meets w prog emitBrP ((agEmitOneBranchSpec w).withCost fun x _ =>
      agEmitOneBranchCost x.1 x.2.1 x.2.2.1))
    (hed : Meets w prog emitEdP ((agEmitEdgesSpec w).withCost fun x _ => agEmitEdgesCost x.2.1)) :
    Meets w prog f ((agEmitTopApexSpec w).withCost fun x _ =>
      agEmitTopApexCost x.1.n x.1.p x.1.q) := by
  sep_enter ⟨ctx, u, outBase⟩ with hctx hmEdgeL hu_lt hflatV hflatC hout_fit hqW houtW
  have ⟨htr, hR, _, _, _, _, _, _, _, _, hfitW, hw1⟩ := hctx
  have ⟨hp1, hpc1, hc12, hc2p, _, _, _⟩ := hR
  wr_set Mgrid := explicitGridModel ctx.q ctx.p ctx.c1 ctx.c2 ctx.tr ctx.selRows
  wr_set star := agStarOf ctx.T₀ ctx.n ctx.p ctx.attArr ctx.sLeaf ctx.sChild ctx.selIdx
  wr_set M' := explicitTopApexModel ctx.p ctx.M Mgrid star
  have hMgrid_res := explicitGridModel_isModel (tr := ctx.tr) hR
  have hMgrid_get := hMgrid_res.2.1
  have hMgrid_len : Mgrid.branch.length = ctx.p * ctx.p := hMgrid_res.1.1
  have hbr_eq_ij : ∀ i < ctx.p, ∀ j < ctx.p,
      M'.branch.getD (i * ctx.p + j) [] = agEmitBranchVerts ctx i j := by
    intro i hi j hj
    have hx : i * ctx.p + j < ctx.p * ctx.p := gridVertex_lt hi hj
    have hdiv : (i * ctx.p + j) / ctx.p = i := by
      rw [Nat.mul_comm i ctx.p, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (i * ctx.p + j) % ctx.p = j := by
      rw [Nat.mul_comm i ctx.p, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hget : M'.branch.getD (i * ctx.p + j) [] =
        ((Mgrid.branch.getD (i * ctx.p + j) []).flatMap fun y => ctx.M.branch.getD y []) ++ star ⟨i * ctx.p + j, hx⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [M', explicitTopApexModel, hx])]
      simp [M', explicitTopApexModel]
    rw [hget, hMgrid_get _ hx, hdiv, hmod]
    simp [agEmitBranchVerts, explicitBranchCells, star, agStarOf, List.flatMap_map, hdiv, hmod]
  let brAt : ℕ → List ℕ := fun idx => agEmitBranchVerts ctx (idx / ctx.p) (idx % ctx.p)
  let cAt : ℕ → ℕ := fun idx => (explicitBranchCoords ctx.p ctx.c1 ctx.c2 ctx.selRows (idx / ctx.p) (idx % ctx.p)).length
  let encPref : ℕ → List ℕ := fun k => ((List.range k).map brAt).flatMap encList
  let remV : ℕ → ℕ := fun k => (((List.range (ctx.p * ctx.p)).drop k).map fun idx => (brAt idx).length).sum
  let remC : ℕ → ℕ := fun k => (((List.range (ctx.p * ctx.p)).drop k).map cAt).sum
  have hbrAt_ij : ∀ i < ctx.p, ∀ j < ctx.p, brAt (i * ctx.p + j) = agEmitBranchVerts ctx i j := fun i _ j hj => by
    have hdiv : (i * ctx.p + j) / ctx.p = i := by
      rw [Nat.mul_comm i ctx.p, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (i * ctx.p + j) % ctx.p = j := by
      rw [Nat.mul_comm i ctx.p, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp [brAt, hdiv, hmod]
  have hcAt_ij : ∀ i < ctx.p, ∀ j < ctx.p, cAt (i * ctx.p + j) = (explicitBranchCoords ctx.p ctx.c1 ctx.c2 ctx.selRows i j).length := fun i _ j hj => by
    have hdiv : (i * ctx.p + j) / ctx.p = i := by
      rw [Nat.mul_comm i ctx.p, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (i * ctx.p + j) % ctx.p = j := by
      rw [Nat.mul_comm i ctx.p, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp [cAt, hdiv, hmod]
  have hM'br_eq : M'.branch = (List.range (ctx.p * ctx.p)).map brAt := by
    refine List.ext_getElem (by simp [M', explicitTopApexModel]) fun x hx1 hx2 => ?_
    have hx : x < ctx.p * ctx.p := by simp at hx2; exact hx2
    rw [List.getElem_map, List.getElem_range]
    have hi : x / ctx.p < ctx.p := Nat.div_lt_of_lt_mul hx
    have hj : x % ctx.p < ctx.p := Nat.mod_lt x (by wr_omega)
    have hidx : x / ctx.p * ctx.p + x % ctx.p = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x ctx.p
    rw [← List.getD_eq_getElem _ [] hx1, ← hidx, hbr_eq_ij _ hi _ hj]
    simp [brAt, hidx]
  have hremV_0 : remV 0 ≤ ctx.n := by
    dsimp only [remV]; rw [List.drop_zero]
    have : (((List.range (ctx.p * ctx.p)).map fun idx => (brAt idx).length)).sum = M'.branch.flatten.length := by
      rw [hM'br_eq, List.length_flatten, List.map_map]; rfl
    wr_omega
  have hremC_0 : remC 0 ≤ ctx.q * ctx.q := by
    dsimp only [remC]; rw [List.drop_zero]
    have hEq : ((List.range (ctx.p * ctx.p)).map cAt).sum = Mgrid.branch.flatten.length := by
      have hMg_eq : Mgrid.branch = (List.range (ctx.p * ctx.p)).map fun x =>
          explicitBranchCells ctx.q ctx.p ctx.c1 ctx.c2 ctx.tr ctx.selRows (x / ctx.p) (x % ctx.p) := by
        refine List.ext_getElem (by simp [hMgrid_len]) fun x hx1 hx2 => ?_
        have hx : x < ctx.p * ctx.p := by simp at hx2; exact hx2
        rw [← List.getD_eq_getElem _ [] hx1, hMgrid_get x hx]; simp
      rw [hMg_eq, List.length_flatten, List.map_map]
      congr 1; refine List.map_congr_left fun x _ => ?_
      simp [cAt, explicitBranchCells]
    wr_omega
  have hremV_split : ∀ k < ctx.p * ctx.p, remV k = (brAt k).length + remV (k + 1) := fun k hk => by
    dsimp only [remV]
    have hd : (List.range (ctx.p * ctx.p)).drop k = k :: (List.range (ctx.p * ctx.p)).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; wr_omega), List.getElem_range]
    rw [hd, List.map_cons, List.sum_cons]
  have hremC_split : ∀ k < ctx.p * ctx.p, remC k = cAt k + remC (k + 1) := fun k hk => by
    dsimp only [remC]
    have hd : (List.range (ctx.p * ctx.p)).drop k = k :: (List.range (ctx.p * ctx.p)).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; wr_omega), List.getElem_range]
    rw [hd, List.map_cons, List.sum_cons]
  have hencPref_succ : ∀ k, encPref (k + 1) = encPref k ++ encList (brAt k) := fun k => by
    simp [encPref, List.range_succ]
  have hfull_len : 3 + (encPref (ctx.p * ctx.p)).length + (encList M'.edge).length = (1 :: u :: M'.encode).length := by
    simp only [MinorModel.encode, encLists, List.length_cons, List.length_append, hM'br_eq, encPref]
    wr_omega
  have hencPref_le : ∀ k ≤ ctx.p * ctx.p,
      3 + (encPref k).length + (encList M'.edge).length ≤ outBase.length := fun k hk => by
    have hsub : (encPref k).length ≤ (encPref (ctx.p * ctx.p)).length := by
      dsimp only [encPref]
      exact (((ag_range_sublist hk).map brAt).flatMap encList).length_le
    have hfit' : (1 :: u :: M'.encode).length ≤ outBase.length := hout_fit
    wr_omega
  have hbase_ge3 : 3 ≤ outBase.length := by have := hencPref_le 0 (Nat.zero_le _); wr_omega
  have hpp_lt : ctx.p * ctx.p < 2 ^ w := by
    have : ctx.p * ctx.p ≤ ctx.q * ctx.q := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  sep_step -- mem[outAddr] := 1
  sep_step -- mem[outAddr + 1] := u
  sep_step -- mem[outAddr + 2] := p * p
  wr_set hdr : List ℕ := [1, u, ctx.p * ctx.p]
  have hhdr_eq : ((outBase.set 0 1).set 1 u).set 2 (ctx.p * ctx.p) =
      (hdr ++ encPref (0 * ctx.p)) ++ outBase.drop (hdr ++ encPref (0 * ctx.p)).length := by
    have h1 := ag_list_set_at_prefix_end (base := outBase) (pref := []) (val := 1) (by simp; wr_omega)
    have h2 := ag_list_set_at_prefix_end (base := outBase) (pref := [1]) (val := u) (by simp; wr_omega)
    have h3 := ag_list_set_at_prefix_end (base := outBase) (pref := [1, u]) (val := ctx.p * ctx.p) (by simp; wr_omega)
    simp only [List.length_nil, List.nil_append, List.drop_zero, List.singleton_append, Nat.zero_add] at h1
    simp only [List.length_singleton, List.singleton_append] at h2
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at h3
    rw [h1, h2, h3]; simp [hdr, encPref]
  sep_apply (congrArg (Assn.list outAddr) hhdr_eq)
  sep_step; sep_step; sep_step; sep_step; sep_step -- pos := 3, i := 0, parI := 0, j := 0, kPos := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let i := st.1; let j_ := st.2.1; let k_ := st.2.2
      let k := i * ctx.p
      ⟨[brOff, brVerts, clEdges, parA, attA, slA, scA, siA, srA,
        ctx.p, ctx.q, ctx.c1, ctx.c2, ctx.tr, ctx.n, u, outAddr, (hdr ++ encPref k).length, i, i % 2, j_, k_],
       i ≤ ctx.p,
       45 * remV k + 95 * remC k + 670 * (ctx.p * ctx.p - k) + 40 * (ctx.p - i) + agEmitEdgesCost ctx.p + 40,
       [Assn.list brOff (offsets (ctx.q * ctx.q + 1) fun y => ctx.M.branch.getD y []),
        Assn.list brVerts (targets (ctx.q * ctx.q + 1) fun y => ctx.M.branch.getD y []),
        Assn.list clEdges ctx.M.edge,
        Assn.list parA ctx.par,
        Assn.list attA ctx.attArr,
        Assn.list slA ctx.sLeaf,
        Assn.list scA ctx.sChild,
        Assn.list siA ctx.selIdx,
        Assn.list srA ctx.selRows,
        Assn.list outAddr ((hdr ++ encPref k) ++ outBase.drop (hdr ++ encPref k).length)]⟩)
    (fun st => ctx.p - st.1)
    from (0, 0, 0)
    with ⟨i, j_, k_⟩
  · have hi_lt : i < ctx.p := by wr_omega
    sep_step -- j := 0
    sep_while
      (fun (ist : ℕ × ℕ) =>
        let j := ist.1; let ki := ist.2
        let k := i * ctx.p + j
        ⟨[brOff, brVerts, clEdges, parA, attA, slA, scA, siA, srA,
          ctx.p, ctx.q, ctx.c1, ctx.c2, ctx.tr, ctx.n, u, outAddr, (hdr ++ encPref k).length, i, i % 2, j, ki],
         j ≤ ctx.p,
         45 * remV k + 95 * remC k + 670 * (ctx.p * ctx.p - k) + 40 * (ctx.p - (i + 1)) + agEmitEdgesCost ctx.p + 55,
         [Assn.list brOff (offsets (ctx.q * ctx.q + 1) fun y => ctx.M.branch.getD y []),
          Assn.list brVerts (targets (ctx.q * ctx.q + 1) fun y => ctx.M.branch.getD y []),
          Assn.list clEdges ctx.M.edge,
          Assn.list parA ctx.par,
          Assn.list attA ctx.attArr,
          Assn.list slA ctx.sLeaf,
          Assn.list scA ctx.sChild,
          Assn.list siA ctx.selIdx,
          Assn.list srA ctx.selRows,
          Assn.list outAddr ((hdr ++ encPref k) ++ outBase.drop (hdr ++ encPref k).length)]⟩)
      (fun ist => ctx.p - ist.1)
      from (0, k_)
      with ⟨j, ki⟩
    · have hj_lt : j < ctx.p := by wr_omega
      have hk_lt : i * ctx.p + j < ctx.p * ctx.p := gridVertex_lt hi_lt hj_lt
      have hrv := hremV_split (i * ctx.p + j) hk_lt
      have hrc := hremC_split (i * ctx.p + j) hk_lt
      have hba := hbrAt_ij i hi_lt j hj_lt
      have hca := hcAt_ij i hi_lt j hj_lt
      have hfit_k : (hdr ++ encPref (i * ctx.p + j)).length + (encList (agEmitBranchVerts ctx i j)).length ≤ outBase.length := by
        have h1 := hencPref_le (i * ctx.p + j + 1) (by wr_omega)
        rw [hencPref_succ, hba, List.length_append] at h1
        simp only [hdr, List.length_append, List.length_cons, List.length_nil] at h1 ⊢; wr_omega
      have hout_step : ((hdr ++ encPref (i * ctx.p + j)) ++ encList (agEmitBranchVerts ctx i j)) ++
          outBase.drop ((hdr ++ encPref (i * ctx.p + j)).length + (encList (agEmitBranchVerts ctx i j)).length) =
          (hdr ++ encPref (i * ctx.p + (j + 1))) ++ outBase.drop (hdr ++ encPref (i * ctx.p + (j + 1))).length := by
        rw [show i * ctx.p + (j + 1) = (i * ctx.p + j) + 1 by wr_omega, hencPref_succ, hba]
        simp only [List.append_assoc, List.length_append, Nat.add_assoc]
      have hpos_step : (hdr ++ encPref (i * ctx.p + j)).length + (encList (agEmitBranchVerts ctx i j)).length =
          (hdr ++ encPref (i * ctx.p + (j + 1))).length := by
        rw [show i * ctx.p + (j + 1) = (i * ctx.p + j) + 1 by wr_omega, hencPref_succ, hba,
          List.length_append, List.length_append, List.length_append, Nat.add_assoc]
      sep_step -- if parI == 0
      · have hev : i % 2 = 0 := by wr_omega
        have hkpos_eq : j = agPos ctx.p i j := by simp [agPos, hev]
        sep_step -- kPos := j
        sep_step from (ctx, i, j, outBase, hdr ++ encPref (i * ctx.p + j))
        sep_apply (congrArg (Assn.list outAddr) hout_step)
        sep_run
        have hidx_eq : i * ctx.p + (j + 1) = i * ctx.p + j + 1 := by wr_omega
        unfold agEmitOneBranchCost; rw [← hba, ← hca, hidx_eq]; push_cast; wr_omega
      · have hnev : ¬ i % 2 = 0 := by wr_omega
        have hkpos_eq : ctx.p - 1 - j = agPos ctx.p i j := by simp [agPos, hnev]
        sep_step -- kPos := p - 1 - j
        have hk_v : kPos = agPos ctx.p i j := by rw [hkPos, hkpos_eq]
        clear hkPos; subst kPos
        sep_step from (ctx, i, j, outBase, hdr ++ encPref (i * ctx.p + j))
        sep_apply (congrArg (Assn.list outAddr) hout_step)
        sep_run
        have hidx_eq : i * ctx.p + (j + 1) = i * ctx.p + j + 1 := by wr_omega
        unfold agEmitOneBranchCost; rw [← hba, ← hca, hidx_eq]; push_cast; wr_omega
    · have hj_eq : j = ctx.p := by wr_omega
      subst j
      have hmul_next : i * ctx.p + ctx.p = (i + 1) * ctx.p := by ring
      have hpar_flip : 1 - i % 2 = (i + 1) % 2 := by wr_omega
      have hout_row : (hdr ++ encPref (i * ctx.p + ctx.p)) ++ outBase.drop (hdr ++ encPref (i * ctx.p + ctx.p)).length =
          (hdr ++ encPref ((i + 1) * ctx.p)) ++ outBase.drop (hdr ++ encPref ((i + 1) * ctx.p)).length := by
        rw [hmul_next]
      sep_apply (congrArg (Assn.list outAddr) hout_row)
      sep_run
  · have hi_eq : i = ctx.p := by wr_omega
    subst i
    have hfit_ed : (hdr ++ encPref (ctx.p * ctx.p)).length +
        (encList ((explicitGridModel ctx.q ctx.p ctx.c1 ctx.c2 ctx.tr ctx.selRows).edge.map fun e => ctx.M.edge.getD e 0)).length ≤
        outBase.length := by
      have h1 := hencPref_le (ctx.p * ctx.p) (le_refl _)
      simp only [hdr, M', explicitTopApexModel, Mgrid, List.length_append, List.length_cons, List.length_nil] at h1 ⊢
      wr_omega
    sep_step from (ctx.M, ctx.p, ctx.q, ctx.c1, ctx.c2, ctx.tr, ctx.selRows, outBase, hdr ++ encPref (ctx.p * ctx.p))
    have hfin_eq : (hdr ++ encPref (ctx.p * ctx.p)) ++
        encList ((explicitGridModel ctx.q ctx.p ctx.c1 ctx.c2 ctx.tr ctx.selRows).edge.map fun e => ctx.M.edge.getD e 0) =
        1 :: u :: M'.encode := by
      simp only [hdr, encPref, MinorModel.encode, encLists, hM'br_eq]
      simp [M', explicitTopApexModel, Mgrid]
    have hfin_out : ((hdr ++ encPref (ctx.p * ctx.p)) ++
        encList ((explicitGridModel ctx.q ctx.p ctx.c1 ctx.c2 ctx.tr ctx.selRows).edge.map fun e => ctx.M.edge.getD e 0)) ++
        outBase.drop ((hdr ++ encPref (ctx.p * ctx.p)).length +
          (encList ((explicitGridModel ctx.q ctx.p ctx.c1 ctx.c2 ctx.tr ctx.selRows).edge.map fun e => ctx.M.edge.getD e 0)).length) =
        (1 :: u :: M'.encode) ++ outBase.drop (1 :: u :: M'.encode).length := by
      rw [← List.length_append, hfin_eq]
    sep_apply (congrArg (Assn.list outAddr) hfin_out)
    sep_step -- return pos
    rw [hpos, ← List.length_append, hfin_eq]; simp [M', star, Mgrid]
  · unfold agEmitTopApexCost agEmitEdgesCost; rw [Nat.zero_mul]; push_cast; wr_omega
  · simp [hdr, encPref]

/-- Phase 2 Word-RAM emission module for `[KPS, Lemma 5.7]`. -/
def agEmitMod : Module String :=
  ⟨[("agAppendCell", fun idx => agAppendCell (idx "copySlice")),
    ("agEmitHorizSeg", fun idx => agEmitHorizSeg (idx "agAppendCell")),
    ("agEmitVertSeg", fun idx => agEmitVertSeg (idx "agAppendCell")),
    ("agEmitStem", fun idx => agEmitStem (idx "agEmitVertSeg")),
    ("agEmitUTurn", fun idx => agEmitUTurn (idx "agEmitHorizSeg") (idx "agEmitVertSeg")),
    ("agAppendStarPath", fun _ => agAppendStarPath),
    ("agEmitOneBranch", fun idx => agEmitOneBranch (idx "agEmitHorizSeg") (idx "agEmitStem")
      (idx "agEmitUTurn") (idx "agAppendStarPath")),
    ("agEmitEdges", fun _ => agEmitEdges),
    ("agEmitTopApex", fun idx => agEmitTopApex (idx "agEmitOneBranch") (idx "agEmitEdges"))]⟩

theorem agEmitMod_noRand : agEmitMod.NoRand := by
  unfold agEmitMod; wram_no_rand


end

end MinorDecomp

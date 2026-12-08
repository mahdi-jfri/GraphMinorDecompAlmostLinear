module

public import MinorDecomp.Crooked.MainMath
public import MinorDecomp.Crooked.FitsAlgo
public import MinorDecomp.Crooked.PostAlgo
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# End-to-End Word-RAM Implementation of Lemma 12.1 (`CrookedPathsContract`)

This file assembles the verified components from `AugAlgo.lean`, `CheckAlgo.lean`, `SegAlgo.lean`,
`CropLoopAlgo.lean`, `FinalAlgo.lean`, `MainMath.lean`, `FitsAlgo.lean`, `PostAlgo.lean`, and
`MinorDecomp/Nest/CropAlgo.lean` into one deterministic Word-RAM module implementing **Lemma 12.1**
(`lem:r5s-selector`, Section 12) and proves
`crookedPathsContract_of_contracts : RootedMinorContract → CrookedPathsContract`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## Section 3: Main Word-RAM procedure `crookedPathsMain` -/

private theorem cp_merge_main_hit_blocks {h2 outPtr_p txLen pEnd outPtr : ℕ}
    (h1 : h2 ≤ outPtr_p) (h2p : outPtr_p + txLen ≤ pEnd) (h3 : pEnd ≤ outPtr) :
    Assn.block h2 (outPtr_p - h2) *
      Assn.block outPtr_p txLen *
      Assn.block (outPtr_p + txLen) (pEnd - (outPtr_p + txLen)) *
      Assn.block pEnd (outPtr - pEnd) =
      Assn.block h2 (outPtr - h2) := by
  rw [cp_block_merge h1, cp_block_merge (by wr_omega : h2 ≤ outPtr_p + txLen),
    show outPtr_p + txLen + (pEnd - (outPtr_p + txLen)) = pEnd by wr_omega,
    cp_block_merge (by wr_omega : h2 ≤ pEnd)]
  congr 1; wr_omega

/-- Main Word-RAM procedure of **Lemma 12.1** (`lem:r5s-selector`, Section 12):
reads `[q, sPtr, sLen, hp]` (`q ≥ 4`, `sPtr` holds `S.encode`), builds `(augGridGraph S (4q-4),
augTerminals S (4q-4))` and `rotatedCrookedMatchings (2q-2)`, invokes `pathsOnAllowedPairs`
(`RootedMinor` at `d = 0`), and on a hit delegates to `crookedPathsPost` to trim arms, extract
segments, restrict all caps and visits, and emit a proper crooked transaction of order `q`, writing
`(outPtr, outLen)` at `(hp, hp + 1)` and returning the new heap top `v`. -/
wram_def crookedPathsMain
    (buildAugP genRotP pairsP postP : ℕ)
    (q, sPtr, sLen, hp) {
  gN := mem[sPtr]
  gM := mem[sPtr + 1]
  n := mem[sPtr + 2 + gM + gM]
  u := q + q - 2
  m := u + u
  if n < m {
    mem[hp] := hp + 2
    mem[hp + 1] := 0
    return hp + 2
  } else {
    gPtr := hp + 2
    xPtr := buildAugP(sPtr, m, gPtr)
    msHp := xPtr + m
    msPtr := msHp + u
    pHp := genRotP(u, msHp)
    pEnd := pairsP(gPtr, xPtr, m, msPtr, pHp)
    txPtr := mem[pHp]
    txLen := mem[pHp + 1]
    if txLen == 0 {
      mem[hp] := hp + 2
      mem[hp + 1] := 0
      return pEnd
    } else {
      outEnd := postP(q, sPtr, txPtr, txLen, pEnd, hp)
      return outEnd
    }
  }
}

set_option maxHeartbeats 800000 in
theorem crookedPathsMain_meets {w : ℕ} {p : Program}
    {f buildAugP genRotP pairsP postP : ℕ}
    {T_RM : ℕ × ℕ → ℕ → ℕ}
    (hp_proc : p.procs[f]? = some (crookedPathsMain buildAugP genRotP pairsP postP))
    (hbuild : 1 < 2 ^ w → Meets w p buildAugP ((buildAugGridSpec w).withCost fun x _ => buildAugGridCost x.1 x.2.1))
    (hgen : 1 < 2 ^ w → Meets w p genRotP ((genRotCrookedMatchingsSpec w).withCost fun x _ => genRotCrookedMatchingsCost x.1))
    (hpairs : 6 < 2 ^ w → Meets w p pairsP (pathsOnAllowedPairsSpec w T_RM))
    (hpost : 1 < 2 ^ w → Meets w p postP ((crookedPathsPostSpec w).withCost fun inp _ => crookedPathsPostCost inp.q inp.S.size)) :
    Meets w p f (crookedPathsSpec w (crookedPathsBudget T_RM)) := by
  sep_enter ⟨q, S, r⟩ with hq hS hsfit hhpfit
  let N := S.size
  let u := 2 * q - 2
  let m := 4 * q - 4
  let bud := crookedPathsBudget T_RM q N
  have hhpfit' : h + bud + r < 2 ^ w := hhpfit
  have hbud_ge : 500 ≤ bud := by
    dsimp only [bud, crookedPathsBudget, crookedPathsNonRM]; wr_omega
  have hw6 : 6 < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hbuild' := hbuild hw1
  have hgen' := hgen hw1
  have hpairs' := hpairs hw6
  have hpost' := hpost hw1
  have hsn : S.sites.length ≤ S.graph.n := society_sites_length_le_n hS
  have hgn_le : S.graph.n ≤ N := by simp [N, Society.size, Graph.size]
  have hgm_le : S.graph.m ≤ N := by simp [N, Society.size, Graph.size]
  have hs_len : S.encode.length = 2 + 2 * S.graph.m + 1 + S.sites.length := by
    have := society_encode_length S; wr_omega
  have hgN_get : S.encode[0]'(by wr_omega) = S.graph.n := society_encode_getElem_gN S
  have hgM_get : S.encode[1]'(by wr_omega) = S.graph.m := society_encode_getElem_gM S
  have hn_get : S.encode[2 + 2 * S.graph.m]'(by wr_omega) = S.sites.length := society_encode_getElem_sitesLen S
  -- Split `Assn.free h (bud + r)` into 2-word header + rest:
  have hbud_sp0 : bud + r = 2 + ((bud - 2) + r) := by wr_omega
  sep_apply (congrArg (Assn.free h) hbud_sp0)
  sep_apply cp_free_split h 2 ((bud - 2) + r)
  have hhdr : Assn.free h 2 = (h ↦ 0) * (h + 1 ↦ 0) := by
    simp [Assn.free, Assn.list_cons, Assn.list_nil]
  sep_apply hhdr
  sep_step -- gN := mem[sPtr]
  sep_step -- gM := mem[sPtr + 1]
  have hgN_eq : gN = S.graph.n := hgN.trans hgN_get
  have hgM_eq : gM = S.graph.m := hgM.trans hgM_get
  subst hgN_eq; subst hgM_eq
  sep_step -- n := mem[sPtr + 2 + gM + gM]
  have hn_eq : n = S.sites.length := by
    rw [hn]; convert hn_get using 2; wr_omega
  subst hn_eq
  have h2q_lt : q + q < 2 ^ w := by
    have : 2 * u ≤ cpAugSpace q N := by unfold cpAugSpace; dsimp only [u]; wr_omega
    dsimp only [bud, crookedPathsBudget, crookedPathsNonRM] at hhpfit'; wr_omega
  have h4q_lt : u + u < 2 ^ w := by
    have : 4 * q ≤ cpAugSpace q N := by unfold cpAugSpace; wr_omega
    dsimp only [bud, crookedPathsBudget, crookedPathsNonRM] at hhpfit'; wr_omega
  sep_step -- u := q + q - 2
  have hu_eq : u_1 = u := by dsimp only [u]; wr_omega
  subst hu_eq
  sep_step -- m := u + u
  sep_step -- if n < m
  · -- Branch 1: `S.sites.length < 4 * q - 4` -> immediate miss!
    have hmiss : CrookedPathsResult q S none :=
      lemma_12_1_small_sites hS hq (by dsimp only [u] at hcond; wr_omega)
    sep_apply (show Assn.free (h + 2) (bud - 2 + r) =
        Assn.free (h + 2) r * Assn.free (h + 2 + r) (bud - 2) by
      rw [Nat.add_comm (bud - 2) r, cp_free_split])
    sep_apply cp_free_le_gc (h + 2 + r) (bud - 2)
    sep_step -- mem[hp] := hp + 2
    sep_step -- mem[hp + 1] := 0
    sep_apply (show (h + 1 ↦ 0) = (h + 1 ↦ (crookedPathsWords none).length) *
        Assn.block (h + 2) (h + 2 - (h + 2)) * Assn.list (h + 2) (crookedPathsWords none) *
        Assn.block (h + 2 + (crookedPathsWords none).length) (h + 2 - (h + 2 + (crookedPathsWords none).length)) by
      simp [crookedPathsWords, Assn.block_zero])
    sep_step -- return hp + 2
    all_goals (dsimp only [bud, crookedPathsBudget, crookedPathsNonRM, N] at hhpfit' ⊢; push_cast; wr_omega)
  · -- Branch 2: `4 * q - 4 ≤ S.sites.length`!
    have hn_ge : m ≤ S.sites.length := by dsimp only [m, u] at *; wr_omega
    have hn1 : 1 ≤ S.sites.length := by dsimp only [m] at hn_ge; wr_omega
    let G' := augGridGraph S m
    let X' := augTerminals S m
    let ms := rotatedCrookedMatchings u
    have hG'_val : G'.IsValid := augGridGraph_isValid hS m
    have hX'_len : X'.length = m := augTerminals_length S m
    have hX'_nd : X'.Nodup := augTerminals_nodup S m
    have hX'_lt : ∀ v ∈ X', v < G'.n := augTerminals_lt S m
    have hms_pm : ∀ M ∈ ms, IsPartialMatching X'.length M := by
      intro M hM
      rw [hX'_len]
      have h := rotatedCrookedMatchings_isPartialMatching M hM
      rwa [show 2 * u = m by dsimp only [m, u]; wr_omega] at h
    have hG'_ge : N ≤ G'.size := augGridGraph_size_ge S m
    have hG'_le : G'.size ≤ 12 * q * N + 8 * q := by
      have h1 := augGridGraph_size_le hS m
      have h3m : 3 * m + 2 = 12 * q - 10 := by dsimp only [m]; wr_omega
      have h2m : 2 * m = 8 * q - 8 := by dsimp only [m]; wr_omega
      rw [h3m, h2m] at h1
      have hmul : (12 * q - 10) * S.size ≤ 12 * q * S.size := Nat.mul_le_mul_right S.size (by wr_omega)
      dsimp only [G', N] at h1 ⊢; wr_omega
    have hG'_n_le : G'.n ≤ G'.size := by simp [Graph.size]
    have hG'_m_le : G'.m ≤ G'.size := by simp [Graph.size]
    have haugSp_le : buildAugGridSpace S m ≤ cpAugSpace q N := by
      unfold buildAugGridSpace cpAugSpace
      rw [augGridGraph_encode_length]
      have hm_le : (augGridGraph S m).m ≤ 12 * q * N + 8 * q := le_trans hG'_m_le hG'_le
      dsimp only [m] at *; wr_omega
    have haugC_le : buildAugGridCost S m ≤ cpAugCost q N := by
      unfold buildAugGridCost cpAugCost
      have h1 : m * (100 * S.sites.length + 340) ≤ (4 * q) * (100 * N + 340) :=
        Nat.mul_le_mul (by dsimp only [m]; wr_omega) (by wr_omega)
      wr_omega
    have hrows_le : (encodeConcreteRows (ms.map (matchingConcreteRow X'.length))).length ≤ rotRowsCap q := by
      rw [hX'_len]; exact rotRowsLen_le hq
    let rows := ms.map (matchingConcreteRow X'.length)
    let pBud := pairsBudget T_RM X'.length ms.length (encodeConcreteRows rows).length G'.size
    have hpBud_le : pBud ≤ cpPairsNonRM q N + rmEnv T_RM q N := by
      dsimp only [pBud, pairsBudget, cpPairsNonRM]
      have hK_le : ms.length ≤ u * Nat.factorial u := rotatedCrookedMatchings_length_le u
      have henc_le : encodeMatchingRowsCost X'.length ms.length ≤
          encodeMatchingRowsCost m (u * Nat.factorial u) := by
        rw [hX'_len]; unfold encodeMatchingRowsCost
        have := Nat.mul_le_mul_left (130 * m + 220) hK_le; wr_omega
      have hrm_le : T_RM (X'.length, 0) (G'.size + (encodeConcreteRows rows).length) ≤ rmEnv T_RM q N := by
        rw [hX'_len]
        exact le_rmEnv (by wr_omega) (by dsimp only [rows]; wr_omega)
      have htw_le : trimWorkSpace X'.length G'.size G'.size ≤
          trimWorkSpace m (12 * q * N + 8 * q) (12 * q * N + 8 * q) := by
        rw [hX'_len]; unfold trimWorkSpace; exact Nat.mul_le_mul_left m (by wr_omega)
      have hto_le : trimOutSpace X'.length G'.size ≤ trimOutSpace m (12 * q * N + 8 * q) := by
        rw [hX'_len]; unfold trimOutSpace
        exact Nat.add_le_add_left
          (Nat.mul_le_mul_left m (show 2 * G'.size + 3 ≤ 2 * (12 * q * N + 8 * q) + 3 by wr_omega)) 1
      have htc_le : trimWitnessToPathsCost X'.length G'.size G'.size ≤
          trimWitnessToPathsCost m (12 * q * N + 8 * q) (12 * q * N + 8 * q) := by
        rw [hX'_len]; unfold trimWitnessToPathsCost
        exact Nat.add_le_add_right
          (Nat.mul_le_mul_left m (show 210 * G'.size + 400 * G'.size + 700 ≤
            210 * (12 * q * N + 8 * q) + 400 * (12 * q * N + 8 * q) + 700 by wr_omega)) 300
      rw [hX'_len] at henc_le hrm_le htw_le hto_le htc_le ⊢
      dsimp only [rows, m, u] at hrows_le henc_le hrm_le htw_le hto_le htc_le ⊢
      wr_omega
    have h6G_lt : 6 * (G'.n + G'.m) + 3 < 2 ^ w := by
      have h1 : 6 * (G'.n + G'.m) + 3 ≤ trimWorkSpace m (12 * q * N + 8 * q) (12 * q * N + 8 * q) := by
        unfold trimWorkSpace
        have hm1 : 1 ≤ m := by dsimp only [m]; wr_omega
        have h2 : 1 * (6 * (G'.n + G'.m) + 3) ≤ m * (6 * (12 * q * N + 8 * q + (12 * q * N + 8 * q)) + 3) :=
          Nat.mul_le_mul hm1 (by simp [Graph.size] at hG'_le; wr_omega)
        wr_omega
      have h2 : trimWorkSpace m (12 * q * N + 8 * q) (12 * q * N + 8 * q) ≤ bud := by
        dsimp only [bud, crookedPathsBudget, crookedPathsNonRM, cpPairsNonRM, m]; wr_omega
      wr_omega
    -- Split `Assn.free (h + 2) (bud - 2 + r)` into `buildAugGridSpace`, `genRotCrookedSpace`, and rest!
    let augSp := buildAugGridSpace S m
    let genSp := genRotCrookedSpace u
    let remAfterGen := bud - 2 - augSp - genSp
    have hsp_ge : 2 + augSp + genSp + pBud + cpPostSpace q N ≤ bud := by
      dsimp only [bud, crookedPathsBudget, crookedPathsNonRM, augSp, genSp, u]; wr_omega
    have hsplit1 : bud - 2 + r = augSp + (genSp + (remAfterGen + r)) := by
      dsimp only [remAfterGen]; wr_omega
    sep_apply (congrArg (Assn.free (h + 2)) hsplit1)
    sep_apply cp_free_split (h + 2) augSp (genSp + (remAfterGen + r))
    sep_apply cp_free_split (h + 2 + augSp) genSp (remAfterGen + r)
    -- Step 1: `gPtr := hp + 2`; `xPtr := buildAugP(sPtr, m, gPtr)`
    have hG'_n_lt : (augGridGraph S m).n < 2 ^ w := by dsimp only [G'] at h6G_lt; wr_omega
    have hG'_m_lt : (augGridGraph S m).m < 2 ^ w := by dsimp only [G'] at h6G_lt; wr_omega
    sep_step -- gPtr := hp + 2
    sep_apply (show Assn.free (h + 2) augSp = Assn.tank (h + 2) (augSp + 0) * $ (-(augSp : ℤ)) by
      rw [Nat.add_zero]; exact cp_free_eq_tank_debt (h + 2) augSp)
    sep_step from (S, m, 0) -- xPtr := buildAugP(sPtr, m, gPtr)
    subst hxPtr
    sep_apply (show Assn.tank (h + 2 + augSp) 0 = 1 by simp [Assn.tank])
    -- Step 2: `msHp := xPtr + m`; `msPtr := msHp + u`; `pHp := genRotP(u, msHp)`
    have hmsHp_eq : h + 2 + G'.encode.length + m = h + 2 + augSp := by
      dsimp only [augSp, buildAugGridSpace, G']; wr_omega
    have h3u_lt : 3 * u < 2 ^ w := by
      have : 3 * u ≤ genSp := by
        dsimp only [genSp, genRotCrookedSpace]
        have hf1 : 1 ≤ Nat.factorial u := Nat.factorial_pos u
        have h1 : 1 * (1 + 2 * u) ≤ u * Nat.factorial u * (1 + 2 * u) :=
          Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_left u hf1; dsimp only [u] at *; wr_omega)
        wr_omega
      wr_omega
    have hmsHp_lt : h + 2 + (augGridGraph S m).encode.length + (u + u) < 2 ^ w := by
      dsimp only [augSp, buildAugGridSpace, m, u] at hsp_ge hhpfit' ⊢; wr_omega
    sep_step -- msHp := xPtr + m
    have hmsHp_val : msHp = h + 2 + augSp := by
      rw [hmsHp, ← hmsHp_eq, h_2]
    subst hmsHp_val
    have hmsPtr_lt : h + 2 + augSp + u < 2 ^ w := by
      dsimp only [genSp, genRotCrookedSpace] at hsp_ge hhpfit' ⊢; wr_omega
    sep_step -- msPtr := msHp + u
    sep_apply (show Assn.free (h + 2 + augSp) genSp =
        Assn.tank (h + 2 + augSp) (genSp + 0) * $ (-(genSp : ℤ)) by
      rw [Nat.add_zero]; exact cp_free_eq_tank_debt (h + 2 + augSp) genSp)
    sep_step from (u, 0) -- pHp := genRotP(u, msHp)
    subst hpHp
    let msLen := (encodeMatchings ms).length
    have hmsLen_le : msLen ≤ 1 + u * Nat.factorial u * (1 + 2 * u) := by assumption
    -- Merge leftover tank from `genRotP` with `Assn.free (h + 2 + augSp + genSp) (remAfterGen + r)`:
    let pHp0 := h + 2 + augSp + u + msLen
    let extraGen := genSp - u - msLen
    let remAfterPairs := extraGen + remAfterGen - pBud
    sep_apply cp_tank_le_free_gc pHp0 (extraGen + 0)
    have hfree_p : Assn.free pHp0 (extraGen + 0) * Assn.free (h + 2 + augSp + genSp) (remAfterGen + r) =
        Assn.free pHp0 (pBud + (remAfterPairs + r)) := by
      rw [Nat.add_zero,
        show h + 2 + augSp + genSp = pHp0 + extraGen by
          dsimp only [pHp0, extraGen, genSp, genRotCrookedSpace]; wr_omega,
        ← cp_free_split]
      congr 1; dsimp only [remAfterPairs, extraGen, remAfterGen]; wr_omega
    sep_apply hfree_p
    -- Step 3: `pEnd := pairsP(gPtr, xPtr, m, msPtr, pHp)`
    have hpairs_fit : h + 2 + augSp + u + (encodeMatchings (rotatedCrookedMatchings u)).length +
        pairsBudget T_RM X'.length ms.length (encodeConcreteRows (List.map (matchingConcreteRow X'.length) ms)).length
          G'.size + (remAfterPairs + r) < 2 ^ w := by
      dsimp only [remAfterPairs, extraGen, remAfterGen, pBud, rows, ms, msLen, genSp, genRotCrookedSpace]
        at hsp_ge hhpfit' hmsLen_le ⊢
      wr_omega
    sep_step from (G', X', ms, remAfterPairs + r) -- pEnd := pairsP(...)
    have hpOut_ge : pHp0 + 2 ≤ outPtr := by assumption
    have hpOut_le : outPtr + (allowedPairsWords res).length ≤ pEnd := by assumption
    have hpEnd_le : pEnd ≤ pHp0 + pBud := by assumption
    have hpRes : AllowedPairsResult G' X' ms res := by assumption
    sep_step -- txPtr := mem[pHp]
    sep_step -- txLen := mem[pHp + 1]
    -- Convert `G'.encode`, `X'`, `ms` into blocks so `[h + 2, pHp0 + 2)` is one contiguous block!
    sep_apply Assn.list_le_block (a := h + 2) (l := G'.encode) rfl
    sep_apply Assn.list_le_block (a := h + 2 + G'.encode.length) (l := X') hX'_len
    sep_apply Assn.list_le_block (a := h + 2 + augSp + u) (l := encodeMatchings ms) rfl
    sep_apply cp_point_le_block pHp0 outPtr
    sep_apply cp_point_le_block (pHp0 + 1) (allowedPairsWords res).length
    have hmerge_pre : Assn.block (h + 2) G'.encode.length *
        Assn.block (h + 2 + G'.encode.length) m *
        Assn.block (h + 2 + augSp) u *
        Assn.block (h + 2 + augSp + u) msLen *
        Assn.block pHp0 1 * Assn.block (pHp0 + 1) 1 *
        Assn.block (pHp0 + 2) (outPtr - (pHp0 + 2)) =
        Assn.block (h + 2) (outPtr - (h + 2)) := by
      rw [← Assn.block_add,
        show G'.encode.length + m = augSp by rfl,
        ← Assn.block_add,
        show h + 2 + augSp + u = h + 2 + (augSp + u) by wr_omega,
        ← Assn.block_add,
        show pHp0 = h + 2 + (augSp + u + msLen) by dsimp only [pHp0]; wr_omega,
        ← Assn.block_add,
        show h + 2 + (augSp + u + msLen) + 1 = h + 2 + (augSp + u + msLen + 1) by wr_omega,
        ← Assn.block_add,
        show h + 2 + (augSp + u + msLen) + 2 = h + 2 + (augSp + u + msLen + 1 + 1) by wr_omega,
        ← Assn.block_add]
      congr 1; dsimp only [pHp0] at hpOut_ge; wr_omega
    sep_apply hmerge_pre
    sep_step -- if txLen == 0
    · -- Branch 2a: `txLen = 0` -> miss!
      have hres_none : res = none := (allowedPairsWords_length_eq_zero_iff res).mp (htxLen.symm.trans hcond_1)
      subst hres_none
      have hmiss : CrookedPathsResult q S none := lemma_12_1_miss_of_allowedPairs hS hq hpRes
      simp only [allowedPairsWords, List.length_nil, Assn.list_nil, Nat.add_zero] at hpOut_le ⊢
      have hmerge_miss : Assn.block (h + 2) (outPtr - (h + 2)) *
          Assn.block outPtr (pEnd - outPtr) = Assn.block (h + 2) (pEnd - (h + 2)) := by
        rw [cp_block_merge (by dsimp only [pHp0] at hpOut_ge; wr_omega)]
        congr 1; dsimp only [pHp0] at hpOut_ge; wr_omega
      sep_apply hmerge_miss
      sep_apply (show Assn.free pEnd (remAfterPairs + r) =
          Assn.free pEnd r * Assn.free (pEnd + r) remAfterPairs by
        rw [Nat.add_comm remAfterPairs r, cp_free_split])
      sep_apply cp_free_le_gc (pEnd + r) remAfterPairs
      have hmiss_ge : h + 2 ≤ pEnd := by dsimp only [pHp0] at hpOut_ge; wr_omega
      have hmiss_le : pEnd ≤ h + bud := by
        have h1 : pHp0 + pBud ≤ h + bud := by
          dsimp only [pHp0, bud, crookedPathsBudget, crookedPathsNonRM, genSp, genRotCrookedSpace, msLen, N, u]
            at haugSp_le hpBud_le hmsLen_le ⊢
          wr_omega
        wr_omega
      have hmiss_cred_nat : augSp + buildAugGridCost S m + genSp + genRotCrookedMatchingsCost u +
          pBud + 200 ≤ bud := by
        dsimp only [bud, crookedPathsBudget, crookedPathsNonRM, genSp, N, u] at haugSp_le haugC_le hpBud_le ⊢
        wr_omega
      have hmiss_cred : (augSp : ℤ) + buildAugGridCost S m + genSp + genRotCrookedMatchingsCost u +
          pBud + 200 ≤ bud := by exact_mod_cast hmiss_cred_nat
      sep_step -- mem[hp] := hp + 2
      sep_step -- mem[hp + 1] := 0
      sep_apply (show (h + 1 ↦ 0) * Assn.block (h + 2) (pEnd - (h + 2)) =
          (h + 1 ↦ (crookedPathsWords none).length) *
          Assn.block (h + 2) (h + 2 - (h + 2)) * Assn.list (h + 2) (crookedPathsWords none) *
          Assn.block (h + 2 + (crookedPathsWords none).length) (pEnd - (h + 2 + (crookedPathsWords none).length)) by
        simp [crookedPathsWords, Assn.block_zero])
      sep_step -- return pEnd
      all_goals (first
        | (dsimp only [bud, N] at hmiss_ge hmiss_le ⊢; wr_omega)
        | (simp only [crookedPathsWords, List.length_nil] at *; wr_omega)
        | (dsimp only [bud, augSp, genSp, pBud, u, m, N] at hmiss_cred ⊢; wr_linarith))
    · -- Branch 2b: `txLen > 0` -> hit! `res = some tx`!
      cases hres_eq : res with
      | none =>
        rw [hres_eq] at htxLen; simp [allowedPairsWords] at htxLen; exact (hcond_1 htxLen).elim
      | some tx =>
        subst hres_eq
        simp only [allowedPairsWords] at hpOut_le hcond_1 htxLen ⊢
        subst htxLen
        obtain ⟨M, hM_mem, hReal⟩ := hpRes
        have ⟨hPs_len, htx_le⟩ := realizesMatching_tx_encode_le hS hq hM_mem hReal
        have htx_eq : Transaction.mk tx.paths = tx := by cases tx; rfl
        rw [htx_eq] at htx_le
        have hReal' : RealizesMatching (augGridGraph S (2 * u)) (augTerminals S (2 * u)) M tx.paths := by
          simpa only [show 2 * u = m by dsimp only [m, u]; wr_omega] using hReal
        obtain ⟨F, hchains⟩ := lemma_12_1_trim_arms hS (u := u) (by dsimp only [u]; wr_omega)
          (by dsimp only [m, u] at hn_ge; wr_omega) hM_mem hReal'
        have hpathProps := realizesMatching_pathProps hS (u := u) (by dsimp only [u]; wr_omega)
          (by dsimp only [m, u] at hn_ge; wr_omega) hM_mem hReal' hchains
        have hPs_pe : ∀ k (hk : k < tx.paths.length),
            (tx.paths[k]'hk).verts.length = (tx.paths[k]'hk).edges.length + 1 := by
          intro k hk
          have hp := (hpathProps ⟨k, by wr_omega⟩).1
          rwa [List.getD_eq_getElem tx.paths ⟨[], []⟩ hk] at hp
        have hpostSp_rem : cpPostSpace q N ≤ remAfterPairs := by
          dsimp only [remAfterPairs, extraGen, remAfterGen, genSp, genRotCrookedSpace, msLen]
            at hsp_ge hmsLen_le ⊢
          wr_omega
        obtain ⟨remPostTail, hremPostTail⟩ : ∃ x, remAfterPairs - cpPostSpace q N = x := ⟨_, rfl⟩
        have hfree_post_sp : remAfterPairs + r = cpPostSpace q N + (remPostTail + r) := by wr_omega
        sep_apply (congrArg (Assn.free pEnd) hfree_post_sp)
        have htx_fit : outPtr + tx.encode.length < 2 ^ w := by
          dsimp only [pHp0, genSp, genRotCrookedSpace, msLen] at hpEnd_le hsp_ge hhpfit' hmsLen_le ⊢; wr_omega
        have hhp2_fit : h + 2 < 2 ^ w := by wr_omega
        have hpost_fit : pEnd + cpPostSpace q N + (remPostTail + r) < 2 ^ w := by
          dsimp only [remAfterPairs, extraGen, remAfterGen, pHp0, genSp, genRotCrookedSpace, msLen]
            at hpEnd_le hsp_ge hhpfit' hmsLen_le hremPostTail ⊢; wr_omega
        sep_step from (⟨q, S, tx.paths, F, remPostTail + r⟩ : CrookedPostInput) -- outEnd := postP(...)
        have hout_ge_pEnd : pEnd ≤ outPtr_1 := by assumption
        have hout_le_post : outPtr_1 + T.encode.length ≤ pEnd + cpPostSpace q N := by assumption
        have hT_tx : T.IsTransaction S := by assumption
        have hT_cr : T.IsCrooked S.sites := by assumption
        have hT_q : T.paths.length = q := by assumption
        sep_apply Assn.list_le_block (a := outPtr) (n := tx.encode.length) (l := tx.encode) rfl
        sep_apply cp_merge_main_hit_blocks (h2 := h + 2) (outPtr_p := outPtr) (txLen := tx.encode.length)
          (pEnd := pEnd) (outPtr := outPtr_1)
          (by dsimp only [pHp0] at hpOut_ge; wr_omega) hpOut_le hout_ge_pEnd
        sep_apply (show Assn.free (outPtr_1 + T.encode.length) (remPostTail + r) =
            Assn.free (outPtr_1 + T.encode.length) r *
            Assn.free (outPtr_1 + T.encode.length + r) remPostTail by
          rw [Nat.add_comm remPostTail r, cp_free_split])
        sep_apply cp_free_le_gc (outPtr_1 + T.encode.length + r) remPostTail
        have hhit_ge : h + 2 ≤ outPtr_1 := by dsimp only [pHp0] at hpOut_ge; wr_omega
        have hhit_le : outPtr_1 + T.encode.length ≤ h + bud := by
          have h1 : pHp0 + pBud + cpPostSpace q N ≤ h + bud := by
            dsimp only [pHp0, bud, crookedPathsBudget, crookedPathsNonRM, genSp, genRotCrookedSpace, msLen, N, u]
              at haugSp_le hpBud_le hmsLen_le ⊢
            wr_omega
          wr_omega
        have hcred_nat : augSp + buildAugGridCost S m + genSp + genRotCrookedMatchingsCost u +
            pBud + crookedPathsPostCost q N + 200 ≤ bud := by
          dsimp only [bud, crookedPathsBudget, crookedPathsNonRM, crookedPathsPostCost, genSp, N, u]
            at haugSp_le haugC_le hpBud_le ⊢
          wr_linarith only [haugSp_le, haugC_le, hpBud_le]
        have hcast : (augSp : ℤ) + buildAugGridCost S m + genSp + genRotCrookedMatchingsCost u +
            pBud + crookedPathsPostCost q N + 200 ≤ bud := by exact_mod_cast hcred_nat
        sep_apply (show (h + 1 ↦ T.encode.length) =
            (h + 1 ↦ (crookedPathsWords (some T)).length) by simp [crookedPathsWords])
        sep_apply (show Assn.list outPtr_1 T.encode =
            Assn.list outPtr_1 (crookedPathsWords (some T)) *
            Assn.block (outPtr_1 + (crookedPathsWords (some T)).length)
              ((outPtr_1 + T.encode.length) - (outPtr_1 + (crookedPathsWords (some T)).length)) by
          simp [crookedPathsWords, Assn.block_zero])
        sep_step -- return outEnd
        all_goals (first
          | ((try simp only [crookedPathsWords]);
              dsimp only [bud, N] at hhit_ge hhit_le ⊢; wr_omega)
          | (dsimp only [bud, augSp, genSp, pBud, u, m, N] at hcast ⊢; wr_linarith))


/-! ## Section 5: Linked deterministic `Module String` and `CrookedPathsContract` -/

/-- All `"cp.*"` procedures implementing Lemma 12.1 and its threshold tester, parameterized only by
the procedure names of `RootedMinor`'s query and threshold-tester entries. -/
def cpAlgoMod (rmQueryName rmFitsName : String) : Module String :=
  ⟨[("cp.pathsOnAllowedPairs", fun idx => pathsOnAllowedPairs
      (idx "nest.encodeMatchingRows") (idx rmQueryName) (idx "nest.trimWitnessToPaths")),
    ("cp.unrankOnePerm", fun _ => unrankOnePerm),
    ("cp.copyAugWords", fun _ => copyAugWords),
    ("cp.writeAugHorizRow", fun _ => writeAugHorizRow),
    ("cp.writeAugHoriz", fun idx => writeAugHoriz (idx "cp.writeAugHorizRow")),
    ("cp.writeAugVertRow", fun _ => writeAugVertRow),
    ("cp.writeAugVert", fun idx => writeAugVert (idx "cp.writeAugVertRow")),
    ("cp.writeAugTermEdges", fun _ => writeAugTermEdges),
    ("cp.writeAugBotEdges", fun _ => writeAugBotEdges),
    ("cp.writeAugTerms", fun _ => writeAugTerms),
    ("cp.buildAugGrid", fun idx => buildAugGrid
      (idx "cp.copyAugWords") (idx "cp.writeAugHoriz") (idx "cp.writeAugVert")
      (idx "cp.writeAugTermEdges") (idx "cp.writeAugBotEdges") (idx "cp.writeAugTerms")),
    ("cp.emitRotCrookedPerm", fun _ => emitRotCrookedPerm),
    ("cp.genRotCrookedShift", fun idx => genRotCrookedShift
      (idx "cp.unrankOnePerm") (idx "cp.emitRotCrookedPerm")),
    ("cp.genRotCrookedMatchings", fun idx => genRotCrookedMatchings (idx "cp.genRotCrookedShift")),
    ("cp.insertOne", fun _ => insertOne),
    ("cp.sortArr", fun idx => sortArr (idx "cp.insertOne")),
    ("cp.inRangeW", fun _ => inRangeW),
    ("cp.eqPairW", fun _ => eqPairW),
    ("cp.checkPairSplit", fun idx => checkPairSplit (idx "cp.inRangeW") (idx "cp.eqPairW")),
    ("cp.checkCrookedSplitAt", fun idx => checkCrookedSplitAt (idx "cp.checkPairSplit")),
    ("cp.findCrookedSplit", fun idx => findCrookedSplit
      (idx "cp.sortArr") (idx "cp.checkCrookedSplitAt")),
    ("cp.betweenPosW", fun _ => betweenPosW),
    ("cp.crossesPosW", fun idx => crossesPosW (idx "cp.betweenPosW")),
    ("cp.buildSitePos", fun _ => buildSitePos),
    ("cp.copySliceWords", fun _ => copySliceWords),
    ("cp.findFirstOrigBuf", fun _ => findFirstOrigBuf),
    ("cp.findLastOrigBuf", fun _ => findLastOrigBuf),
    ("cp.writeOneSegRec", fun _ => writeOneSegRec),
    ("cp.extractOnePathSegs", fun idx => extractOnePathSegs
      (idx "cp.findFirstOrigBuf") (idx "cp.findLastOrigBuf") (idx "cp.writeOneSegRec")),
    ("cp.extractSegStep", fun idx => extractSegStep (idx "cp.extractOnePathSegs")),
    ("cp.extractSegments", fun idx => extractSegments (idx "cp.extractSegStep")),
    ("cp.emitFinalTx", fun idx => emitFinalTx (idx "cp.copySliceWords")),
    ("cp.trySingleCrop", fun idx => trySingleCrop (idx "cp.findCrookedSplit")),
    ("cp.doDoubleCrop", fun idx => doDoubleCrop (idx "cp.findCrookedSplit")),
    ("cp.findActiveSlice", fun _ => findActiveSlice),
    ("cp.cropCapStep", fun idx => cropCapStep
      (idx "cp.findActiveSlice") (idx "cp.trySingleCrop") (idx "cp.doDoubleCrop")),
    ("cp.cropCapsLoop", fun idx => cropCapsLoop (idx "cp.cropCapStep")),
    ("cp.findTwoVisits", fun _ => findTwoVisits),
    ("cp.cropVisitStep", fun idx => cropVisitStep
      (idx "cp.trySingleCrop") (idx "cp.doDoubleCrop")),
    ("cp.cropVisitsLoop", fun idx => cropVisitsLoop
      (idx "cp.findTwoVisits") (idx "cp.cropVisitStep")),
    ("cp.touches4", fun _ => touches4),
    ("cp.prevMod2u", fun _ => prevMod2u),
    ("cp.finalizeThin", fun idx => finalizeThin
      (idx "cp.findCrookedSplit") (idx "cp.touches4") (idx "cp.prevMod2u")),
    ("cp.finalizeCross", fun idx => finalizeCross (idx "cp.crossesPosW")),
    ("cp.finalizeTx", fun idx => finalizeTx
      (idx "cp.trySingleCrop") (idx "cp.finalizeThin") (idx "cp.finalizeCross") (idx "cp.emitFinalTx")),
    ("cp.crookedPathsPost", fun idx => crookedPathsPost
      (idx "cp.buildSitePos") (idx "cp.extractSegments") (idx "cp.cropCapsLoop")
      (idx "cp.cropVisitsLoop") (idx "cp.finalizeTx")),
    ("cp.crookedPathsMain", fun idx => crookedPathsMain
      (idx "cp.buildAugGrid") (idx "cp.genRotCrookedMatchings") (idx "cp.pathsOnAllowedPairs")
      (idx "cp.crookedPathsPost")),
    ("cp.crookedPathsFits", fun idx => crookedPathsFits (idx rmFitsName))]⟩

/-- Combined deterministic `Module String` linking `RootedMinor` (under prefix `"rm."`),
`arrayMod`/`incMod`/`trimMod` (under prefix `"nest."`), and `cpAlgoMod` (under prefix `"cp."`). -/
def crookedPathsCombinedMod (rmMod : Module String) (rmQueryEntry rmFitsEntry : String) :
    Module String :=
  ⟨linkProcs
    [renameModule ("rm." ++ ·) rmMod,
     renameModule ("nest." ++ ·) arrayMod,
     renameModule ("nest." ++ ·) incMod,
     renameModule ("nest." ++ ·) trimMod,
     cpAlgoMod ("rm." ++ rmQueryEntry) ("rm." ++ rmFitsEntry)]⟩

private theorem cp_prefix_injective (pref : String) : Function.Injective (pref ++ ·) := by
  intro a b h
  have h1 : (pref ++ a).toList = (pref ++ b).toList := congrArg String.toList h
  simp only [String.toList_append] at h1
  exact String.ext (List.append_cancel_left h1)

private theorem cp_pref_ne_rm_nest (a b : String) : "rm." ++ a ≠ "nest." ++ b := by
  intro h; have := congrArg (fun s : String => s.toList.head?) h; simp [String.toList_append] at this

private theorem cp_nest_names_nodup :
    (arrayMod.names ++ incMod.names ++ trimMod.names).Nodup := by
  fast_names_nodup

private theorem cpAlgoMod_names_nodup (q f : String) : (cpAlgoMod q f).names.Nodup := by
  simp only [cpAlgoMod, Module.names, List.map_cons, List.map_nil]
  fast_names_nodup

private theorem cpAlgoMod_noRand (q f : String) : (cpAlgoMod q f).NoRand := by
  unfold cpAlgoMod; wram_no_rand

private theorem crookedPathsCombinedMod_noRand {rmMod : Module String} (hrm : rmMod.NoRand)
    (q f : String) : (crookedPathsCombinedMod rmMod q f).NoRand := by
  intro proc hproc idx
  simp only [crookedPathsCombinedMod, linkProcs, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append] at hproc
  rcases hproc with h | h | h | h | h
  · exact renameModule_noRand ("rm." ++ ·) hrm proc h idx
  · have harray : arrayMod.NoRand := by unfold arrayMod; wram_no_rand
    exact renameModule_noRand ("nest." ++ ·) harray proc h idx
  · exact renameModule_noRand ("nest." ++ ·) incMod_noRand proc h idx
  · exact renameModule_noRand ("nest." ++ ·) trimMod_noRand proc h idx
  · exact cpAlgoMod_noRand ("rm." ++ q) ("rm." ++ f) proc h idx

private theorem crookedPathsCombinedMod_names_nodup {rmMod : Module String}
    (hrm : rmMod.names.Nodup) (q f : String) :
    (crookedPathsCombinedMod rmMod q f).names.Nodup := by
  have hEq : (crookedPathsCombinedMod rmMod q f).names =
      rmMod.names.map ("rm." ++ ·) ++
      (arrayMod.names ++ incMod.names ++ trimMod.names).map ("nest." ++ ·) ++
      (cpAlgoMod ("rm." ++ q) ("rm." ++ f)).names := by
    simp only [crookedPathsCombinedMod, Module.names, linkProcs, renameModule, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, List.map_map, List.append_assoc]
    rfl
  rw [hEq]
  have h1 : (rmMod.names.map ("rm." ++ ·)).Nodup := hrm.map (cp_prefix_injective "rm.")
  have h2 : ((arrayMod.names ++ incMod.names ++ trimMod.names).map ("nest." ++ ·)).Nodup :=
    cp_nest_names_nodup.map (cp_prefix_injective "nest.")
  have h3 : (cpAlgoMod ("rm." ++ q) ("rm." ++ f)).names.Nodup := cpAlgoMod_names_nodup _ _
  have hcp_pref : ∀ y ∈ (cpAlgoMod ("rm." ++ q) ("rm." ++ f)).names,
      y.toList.head? = some 'c' := by
    intro y hy
    simp only [cpAlgoMod, Module.names, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [List.nodup_append]
  refine ⟨?_, h3, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h1, h2, ?_⟩
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact cp_pref_ne_rm_nest a b
  · intro x hx y hy hxy
    have hyc := hcp_pref y hy
    rw [← hxy] at hyc
    rcases List.mem_append.mp hx with hx1 | hx2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx1; simp [String.toList_append] at hyc
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx2; simp [String.toList_append] at hyc

set_option maxHeartbeats 800000 in
/-- **Lemma 12.1 (`CrookedPathsContract`) from
`RootedMinorContract` (Lemma 14.1).**

Builds one deterministic Word-RAM `Module String` (independent of `q`) whose entry
`"cp.crookedPathsMain"` implements Lemma 12.1 in deterministic almost-linear time
`O_q((N + 2)^{1 + o(1)})` and whose threshold tester `"cp.crookedPathsFits"` implements
`thresholdFitsSpec`. -/
public theorem crookedPathsContract_of_contracts (hRM : RootedMinorContract) :
    CrookedPathsContract := by
  obtain ⟨T_RM, _, _, θ_RM, dSpace_RM, dFits_RM, dT_RM, T_f_RM,
    hT_al, _, _, hθ_comp, hTf_al, hTf_poly, hcap_RM,
    rmMod, _, queryEntry, _, _, fitsEntry,
    hrm_nr, hrm_nd, _, _, _, _, _, hrm_meets⟩ := hRM
  refine ⟨crookedPathsBudget T_RM, cpThresh θ_RM, 2 * dSpace_RM + 3, 3 * dFits_RM + 22,
    3 * dT_RM + 23, cpFitsCost T_f_RM,
    almostLinear_crookedPathsBudget hT_al,
    computable_cpThresh hθ_comp,
    almostLinear_cpFitsCost hTf_al,
    cpFitsCost_le_fitsSpace hTf_poly,
    fun q N hq hN => crookedPathsBudget_poly_cap (fun a d k hk => (hcap_RM a d k hk).1 k le_rfl) hq hN,
    crookedPathsCombinedMod rmMod queryEntry fitsEntry,
    "cp.crookedPathsMain", "cp.crookedPathsFits",
    crookedPathsCombinedMod_noRand hrm_nr queryEntry fitsEntry,
    crookedPathsCombinedMod_names_nodup hrm_nd queryEntry fitsEntry,
    by simp [crookedPathsCombinedMod, Module.names, linkProcs, renameModule, cpAlgoMod],
    by simp [crookedPathsCombinedMod, Module.names, linkProcs, renameModule, cpAlgoMod],
    ?_⟩
  intro w p idx hpl
  have hsub : ∀ m ∈ [renameModule ("rm." ++ ·) rmMod,
      renameModule ("nest." ++ ·) arrayMod,
      renameModule ("nest." ++ ·) incMod,
      renameModule ("nest." ++ ·) trimMod,
      cpAlgoMod ("rm." ++ queryEntry) ("rm." ++ fitsEntry)], m.Placed p idx := by
    intro m hm n b hq
    exact hpl n b (List.mem_flatMap.mpr ⟨m, hm, hq⟩)
  have hpl_rm : rmMod.Placed p (idx ∘ ("rm." ++ ·)) := placed_of_renameModule (hsub _ (by simp))
  have hpl_arr : arrayMod.Placed p (idx ∘ ("nest." ++ ·)) := placed_of_renameModule (hsub _ (by simp))
  have hpl_inc : incMod.Placed p (idx ∘ ("nest." ++ ·)) := placed_of_renameModule (hsub _ (by simp))
  have hpl_trim : trimMod.Placed p (idx ∘ ("nest." ++ ·)) := placed_of_renameModule (hsub _ (by simp))
  have hpl_cp : (cpAlgoMod ("rm." ++ queryEntry) ("rm." ++ fitsEntry)).Placed p idx := hsub _ (by simp)
  have hRM_all := hrm_meets w p (idx ∘ ("rm." ++ ·)) hpl_rm
  have hQ := hRM_all.2.1
  have hRMFits := hRM_all.2.2.2.2
  -- Instantiate all verified helpers (parameterized by `hw1 : 1 < 2 ^ w` / `hw6 : 6 < 2 ^ w`):
  have hPairs : 6 < 2 ^ w → Meets w p (idx "cp.pathsOnAllowedPairs") (pathsOnAllowedPairsSpec w T_RM) := by
    intro hw6
    have hTrim := trimMod_meets hw6 hpl_trim hpl_inc hpl_arr
    exact pathsOnAllowedPairs_meets
      (hpl_cp.get (n := "cp.pathsOnAllowedPairs") (b := fun i => pathsOnAllowedPairs
        (i "nest.encodeMatchingRows") (i ("rm." ++ queryEntry)) (i "nest.trimWitnessToPaths"))
        (by first | mem_step | simp [cpAlgoMod]))
      hTrim.1 hQ hTrim.2.1
  have hBuild : 1 < 2 ^ w → Meets w p (idx "cp.buildAugGrid")
      ((buildAugGridSpec w).withCost fun x _ => buildAugGridCost x.1 x.2.1) := by
    intro hw1
    exact buildAugGrid_meets hw1
      (hpl_cp.get (n := "cp.buildAugGrid") (b := fun i => buildAugGrid
        (i "cp.copyAugWords") (i "cp.writeAugHoriz") (i "cp.writeAugVert")
        (i "cp.writeAugTermEdges") (i "cp.writeAugBotEdges") (i "cp.writeAugTerms")) (by first | mem_step | simp [cpAlgoMod]))
      (copyAugWords_meets hw1 (hpl_cp.get (n := "cp.copyAugWords") (b := fun _ => copyAugWords) (by first | mem_step | simp [cpAlgoMod])))
      (writeAugHoriz_meets hw1
        (hpl_cp.get (n := "cp.writeAugHoriz") (b := fun i => writeAugHoriz (i "cp.writeAugHorizRow")) (by first | mem_step | simp [cpAlgoMod]))
        (writeAugHorizRow_meets hw1 (hpl_cp.get (n := "cp.writeAugHorizRow") (b := fun _ => writeAugHorizRow) (by first | mem_step | simp [cpAlgoMod]))))
      (writeAugVert_meets hw1
        (hpl_cp.get (n := "cp.writeAugVert") (b := fun i => writeAugVert (i "cp.writeAugVertRow")) (by first | mem_step | simp [cpAlgoMod]))
        (writeAugVertRow_meets hw1 (hpl_cp.get (n := "cp.writeAugVertRow") (b := fun _ => writeAugVertRow) (by first | mem_step | simp [cpAlgoMod]))))
      (writeAugTermEdges_meets hw1 (hpl_cp.get (n := "cp.writeAugTermEdges") (b := fun _ => writeAugTermEdges) (by first | mem_step | simp [cpAlgoMod])))
      (writeAugBotEdges_meets hw1 (hpl_cp.get (n := "cp.writeAugBotEdges") (b := fun _ => writeAugBotEdges) (by first | mem_step | simp [cpAlgoMod])))
      (writeAugTerms_meets hw1 (hpl_cp.get (n := "cp.writeAugTerms") (b := fun _ => writeAugTerms) (by first | mem_step | simp [cpAlgoMod])))
  have hGen : 1 < 2 ^ w → Meets w p (idx "cp.genRotCrookedMatchings")
      ((genRotCrookedMatchingsSpec w).withCost fun x _ => genRotCrookedMatchingsCost x.1) := by
    intro hw1
    exact genRotCrookedMatchings_meets hw1
      (hpl_cp.get (n := "cp.genRotCrookedMatchings") (b := fun i => genRotCrookedMatchings (i "cp.genRotCrookedShift")) (by first | mem_step | simp [cpAlgoMod]))
      (genRotCrookedShift_meets hw1
        (hpl_cp.get (n := "cp.genRotCrookedShift") (b := fun i => genRotCrookedShift
          (i "cp.unrankOnePerm") (i "cp.emitRotCrookedPerm")) (by first | mem_step | simp [cpAlgoMod]))
        (unrankOnePerm_meets hw1 (hpl_cp.get (n := "cp.unrankOnePerm") (b := fun _ => unrankOnePerm) (by first | mem_step | simp [cpAlgoMod])))
        (emitRotCrookedPerm_meets hw1 (hpl_cp.get (n := "cp.emitRotCrookedPerm") (b := fun _ => emitRotCrookedPerm) (by first | mem_step | simp [cpAlgoMod]))))
  have hFind : 1 < 2 ^ w → Meets w p (idx "cp.findCrookedSplit")
      ((findCrookedSplitSpec w).withCost fun x _ => findCrookedSplitCost x.1.length) := by
    intro hw1
    exact findCrookedSplit_meets hw1
      (hpl_cp.get (n := "cp.findCrookedSplit") (b := fun i => findCrookedSplit
        (i "cp.sortArr") (i "cp.checkCrookedSplitAt")) (by first | mem_step | simp [cpAlgoMod]))
      (sortArr_meets hw1
        (hpl_cp.get (n := "cp.sortArr") (b := fun i => sortArr (i "cp.insertOne")) (by first | mem_step | simp [cpAlgoMod]))
        (insertOne_meets hw1 (hpl_cp.get (n := "cp.insertOne") (b := fun _ => insertOne) (by first | mem_step | simp [cpAlgoMod]))))
      (checkCrookedSplitAt_meets hw1
        (hpl_cp.get (n := "cp.checkCrookedSplitAt") (b := fun i => checkCrookedSplitAt (i "cp.checkPairSplit")) (by first | mem_step | simp [cpAlgoMod]))
        (checkPairSplit_meets hw1
          (hpl_cp.get (n := "cp.checkPairSplit") (b := fun i => checkPairSplit (i "cp.inRangeW") (i "cp.eqPairW")) (by first | mem_step | simp [cpAlgoMod]))
          (inRangeW_meets hw1 (hpl_cp.get (n := "cp.inRangeW") (b := fun _ => inRangeW) (by first | mem_step | simp [cpAlgoMod])))
          (eqPairW_meets hw1 (hpl_cp.get (n := "cp.eqPairW") (b := fun _ => eqPairW) (by first | mem_step | simp [cpAlgoMod])))))
  have hCrossW : 1 < 2 ^ w → Meets w p (idx "cp.crossesPosW")
      ((crossesPosWSpec w).withCost fun _ _ => crossesPosWCost) := by
    intro hw1
    exact crossesPosW_meets hw1
      (hpl_cp.get (n := "cp.crossesPosW") (b := fun i => crossesPosW (i "cp.betweenPosW")) (by first | mem_step | simp [cpAlgoMod]))
      (betweenPosW_meets hw1 (hpl_cp.get (n := "cp.betweenPosW") (b := fun _ => betweenPosW) (by first | mem_step | simp [cpAlgoMod])))
  have hSitePos : 1 < 2 ^ w → Meets w p (idx "cp.buildSitePos")
      ((buildSitePosSpec w).withCost fun x _ => buildSitePosCost x.1.graph.n x.1.sites.length) := by
    intro hw1
    exact buildSitePos_meets hw1 (hpl_cp.get (n := "cp.buildSitePos") (b := fun _ => buildSitePos) (by first | mem_step | simp [cpAlgoMod]))
  have hExtSeg : 1 < 2 ^ w → Meets w p (idx "cp.extractSegments")
      ((extractSegmentsSpec w).withCost fun inp _ =>
        extractSegmentsCost inp.S.sites.length (Transaction.mk inp.Ps).encode.length inp.u) := by
    intro hw1
    exact extractSegments_meets hw1
      (hpl_cp.get (n := "cp.extractSegments") (b := fun i => extractSegments (i "cp.extractSegStep")) (by first | mem_step | simp [cpAlgoMod]))
      (extractSegStep_meets hw1
        (hpl_cp.get (n := "cp.extractSegStep") (b := fun i => extractSegStep (i "cp.extractOnePathSegs")) (by first | mem_step | simp [cpAlgoMod]))
        (extractOnePathSegs_meets hw1
          (hpl_cp.get (n := "cp.extractOnePathSegs") (b := fun i => extractOnePathSegs
            (i "cp.findFirstOrigBuf") (i "cp.findLastOrigBuf") (i "cp.writeOneSegRec")) (by first | mem_step | simp [cpAlgoMod]))
          (findFirstOrigBuf_meets hw1 (hpl_cp.get (n := "cp.findFirstOrigBuf") (b := fun _ => findFirstOrigBuf) (by first | mem_step | simp [cpAlgoMod])))
          (findLastOrigBuf_meets hw1 (hpl_cp.get (n := "cp.findLastOrigBuf") (b := fun _ => findLastOrigBuf) (by first | mem_step | simp [cpAlgoMod])))
          (writeOneSegRec_meets hw1 (hpl_cp.get (n := "cp.writeOneSegRec") (b := fun _ => writeOneSegRec) (by first | mem_step | simp [cpAlgoMod])))))
  have hSingle : 1 < 2 ^ w → Meets w p (idx "cp.trySingleCrop")
      ((trySingleCropSpec w).withCost fun x _ => trySingleCropCost x.1.length) := by
    intro hw1
    exact trySingleCrop_meets hw1
      (hpl_cp.get (n := "cp.trySingleCrop") (b := fun i => trySingleCrop (i "cp.findCrookedSplit")) (by first | mem_step | simp [cpAlgoMod]))
      (hFind hw1)
  have hDouble : 1 < 2 ^ w → Meets w p (idx "cp.doDoubleCrop")
      ((doDoubleCropSpec w).withCost fun x _ => doDoubleCropCost x.1.length) := by
    intro hw1
    exact doDoubleCrop_meets hw1
      (hpl_cp.get (n := "cp.doDoubleCrop") (b := fun i => doDoubleCrop (i "cp.findCrookedSplit")) (by first | mem_step | simp [cpAlgoMod]))
      (hFind hw1)
  have hCapLoop : 1 < 2 ^ w → Meets w p (idx "cp.cropCapsLoop")
      ((cropCapsLoopSpec w).withCost fun inp _ =>
        cropCapsLoopCost inp.S.sites.length inp.segs.length inp.u) := by
    intro hw1
    exact cropCapsLoop_meets hw1
      (hpl_cp.get (n := "cp.cropCapsLoop") (b := fun i => cropCapsLoop (i "cp.cropCapStep")) (by first | mem_step | simp [cpAlgoMod]))
      (cropCapStep_meets hw1
        (hpl_cp.get (n := "cp.cropCapStep") (b := fun i => cropCapStep
          (i "cp.findActiveSlice") (i "cp.trySingleCrop") (i "cp.doDoubleCrop")) (by first | mem_step | simp [cpAlgoMod]))
        (findActiveSlice_meets hw1 (hpl_cp.get (n := "cp.findActiveSlice") (b := fun _ => findActiveSlice) (by first | mem_step | simp [cpAlgoMod])))
        (hSingle hw1) (hDouble hw1))
  have hVisLoop : 1 < 2 ^ w → Meets w p (idx "cp.cropVisitsLoop")
      ((cropVisitsLoopSpec w).withCost fun inp _ =>
        cropVisitsLoopCost inp.segs.length inp.u) := by
    intro hw1
    exact cropVisitsLoop_meets hw1
      (hpl_cp.get (n := "cp.cropVisitsLoop") (b := fun i => cropVisitsLoop
        (i "cp.findTwoVisits") (i "cp.cropVisitStep")) (by first | mem_step | simp [cpAlgoMod]))
      (findTwoVisits_meets hw1 (hpl_cp.get (n := "cp.findTwoVisits") (b := fun _ => findTwoVisits) (by first | mem_step | simp [cpAlgoMod])))
      (cropVisitStep_meets hw1
        (hpl_cp.get (n := "cp.cropVisitStep") (b := fun i => cropVisitStep
          (i "cp.trySingleCrop") (i "cp.doDoubleCrop")) (by first | mem_step | simp [cpAlgoMod]))
        (hSingle hw1) (hDouble hw1))
  have hFin : 1 < 2 ^ w → Meets w p (idx "cp.finalizeTx")
      ((finalizeTxSpec w).withCost fun inp _ =>
        finalizeTxCost inp.q (Transaction.mk inp.Ps).encode.length) := by
    intro hw1
    exact finalizeTx_meets hw1
      (hpl_cp.get (n := "cp.finalizeTx") (b := fun i => finalizeTx
        (i "cp.trySingleCrop") (i "cp.finalizeThin") (i "cp.finalizeCross") (i "cp.emitFinalTx")) (by first | mem_step | simp [cpAlgoMod]))
      (hSingle hw1)
      (finalizeThin_meets hw1
        (hpl_cp.get (n := "cp.finalizeThin") (b := fun i => finalizeThin
          (i "cp.findCrookedSplit") (i "cp.touches4") (i "cp.prevMod2u")) (by first | mem_step | simp [cpAlgoMod]))
        (hFind hw1)
        (touches4_meets hw1 (hpl_cp.get (n := "cp.touches4") (b := fun _ => touches4) (by first | mem_step | simp [cpAlgoMod])))
        (prevMod2u_meets hw1 (hpl_cp.get (n := "cp.prevMod2u") (b := fun _ => prevMod2u) (by first | mem_step | simp [cpAlgoMod]))))
      (finalizeCross_meets hw1
        (hpl_cp.get (n := "cp.finalizeCross") (b := fun i => finalizeCross (i "cp.crossesPosW")) (by first | mem_step | simp [cpAlgoMod]))
        (hCrossW hw1))
      (emitFinalTx_meets hw1
        (hpl_cp.get (n := "cp.emitFinalTx") (b := fun i => emitFinalTx (i "cp.copySliceWords")) (by first | mem_step | simp [cpAlgoMod]))
        (copySliceWords_meets hw1 (hpl_cp.get (n := "cp.copySliceWords") (b := fun _ => copySliceWords) (by first | mem_step | simp [cpAlgoMod]))))
  have hPost : 1 < 2 ^ w → Meets w p (idx "cp.crookedPathsPost")
      ((crookedPathsPostSpec w).withCost fun inp _ => crookedPathsPostCost inp.q inp.S.size) := by
    intro _
    exact crookedPathsPost_meets
      (hpl_cp.get (n := "cp.crookedPathsPost") (b := fun i => crookedPathsPost
        (i "cp.buildSitePos") (i "cp.extractSegments") (i "cp.cropCapsLoop")
        (i "cp.cropVisitsLoop") (i "cp.finalizeTx")) (by first | mem_step | simp [cpAlgoMod]))
      hSitePos hExtSeg hCapLoop hVisLoop hFin
  refine ⟨?_, ?_⟩
  · exact crookedPathsMain_meets
      (hpl_cp.get (n := "cp.crookedPathsMain") (b := fun i => crookedPathsMain
        (i "cp.buildAugGrid") (i "cp.genRotCrookedMatchings") (i "cp.pathsOnAllowedPairs")
        (i "cp.crookedPathsPost")) (by first | mem_step | simp [cpAlgoMod]))
      hBuild hGen hPairs hPost
  · exact crookedPathsFits_meets
      (hpl_cp.get (n := "cp.crookedPathsFits") (b := fun i => crookedPathsFits (i ("rm." ++ fitsEntry)))
        (by first | mem_step | simp [cpAlgoMod]))
      hRMFits

end MinorDecomp

module

public import MinorDecomp.Torso.Lemma71Procs
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Vortex emission Word-RAM procedures for Lemma 7.1 (`Lemma71Emit`)

This file implements and verifies the surviving-vortex emission procedures for **Lemma 7.1**
(`Lemma71Algo.lean`), writing each surviving vortex `W'` in `Vortex.encode` format with:
- surviving society vertices `W.sites.filter (· ∉ Z)`,
- deduplicated surviving vertices (`Nodup`, `toFinset = W.verts.toFinset \ Z`),
- kept edges from `[vfLo, vfHi)` where `keep[e] ≠ 0`,
- deduplicated merged bags (`Nodup`, `toFinset = mergedBagL W markZ Z r`),
- compressed face `vFaces'[k]`,
and proving `SurvivingVortexSpec` plus the static output bound `W'.encode.length ≤ W.encode.length`
in strictly linear time `O(W.encode.length + (vfHi - vfLo) + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## 1. `l71EmitSites` -/

/-- Emit `encList (W.sites.filter (markZ[·] == 0))` at `outPtr` and write `survIdxL W markZ` into
`survIdxBuf[0..k)`, returning `k`. -/
wram_def l71EmitSites (sitesPtr, sLen, markZ, survIdxBuf, outPtr) {
  cnt := 0
  j := 0
  while j < sLen {
    v := mem[sitesPtr + j]
    if mem[markZ + v] == 0 {
      mem[outPtr + 1 + cnt] := v
      mem[survIdxBuf + cnt] := j
      cnt := cnt + 1
    }
    v := 0
    j := j + 1
  }
  mem[outPtr] := cnt
  return cnt
}

structure L71EmitSitesInput where
  W : Vortex
  markZ : List ℕ
  outCap : ℕ

def l71EmitSitesSpec (w : ℕ) : Spec L71EmitSitesInput where
  pre := fun s args => ⨆ (sPtr : ℕ) (mzPtr : ℕ) (siPtr : ℕ) (outPtr : ℕ),
    ⌜args = [sPtr, s.W.sites.length, mzPtr, siPtr, outPtr] ∧
      (∀ v ∈ s.W.sites, v < s.markZ.length) ∧
      1 + s.W.sites.length ≤ s.outCap ∧
      sPtr + s.W.sites.length < 2 ^ w ∧
      mzPtr + s.markZ.length < 2 ^ w ∧
      siPtr + s.W.sites.length < 2 ^ w ∧
      outPtr + s.outCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list sPtr s.W.sites *
    Assn.list mzPtr s.markZ *
    Assn.block siPtr s.W.sites.length *
    Assn.block outPtr s.outCap
  post := fun s args k => ⨆ (sPtr : ℕ) (mzPtr : ℕ) (siPtr : ℕ) (outPtr : ℕ),
    let sites' := s.W.sites.filter fun v => decide (s.markZ.getD v 0 = 0)
    let sIdx := survIdxL s.W s.markZ
    ⌜args = [sPtr, s.W.sites.length, mzPtr, siPtr, outPtr] ∧
      k = sites'.length ∧ k = sIdx.length ∧ 1 + k ≤ s.outCap⌝ *
    Assn.list sPtr s.W.sites *
    Assn.list mzPtr s.markZ *
    Assn.list siPtr sIdx * Assn.block (siPtr + sIdx.length) (s.W.sites.length - sIdx.length) *
    Assn.list outPtr (encList sites') *
    Assn.block (outPtr + (1 + sites'.length)) (s.outCap - (1 + sites'.length))

theorem l71EmitSites_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l71EmitSites) :
    Meets w p f ((l71EmitSitesSpec w).withCost fun s _ => 75 * s.W.sites.length + 40) := by
  sep_enter s with hs hcap hsF hmF hsiF houtF hw1
  wr_set sites := s.W.sites
  wr_set pred : ℕ → Bool := fun v => decide (s.markZ.getD v 0 = 0)
  wr_set idxP : ℕ → Bool := fun j => decide (s.markZ.getD (sites.getD j 0) 0 = 0)
  rw [show s.outCap = 1 + (s.outCap - 1) by wr_omega]
  sep_apply l71_block_split outPtr 1 (s.outCap - 1)
  sep_apply l71_list_of_block outPtr 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨z0, rfl⟩
  sep_apply Assn.list_singleton outPtr z0
  sep_step; sep_step
  sep_while (fun j : ℕ =>
      let st := (sites.take j).filter pred
      let si := (List.range j).filter idxP
      ⟨[sPtr, sites.length, mzPtr, siPtr, outPtr, st.length, j, 0],
        j ≤ sites.length ∧ st.length = si.length,
        65 * (sites.length - j) + 15,
        [Assn.list sPtr sites,
         Assn.list mzPtr s.markZ,
         Assn.list siPtr si,
         Assn.block (siPtr + si.length) (sites.length - si.length),
         (outPtr ↦ z0),
         Assn.list (outPtr + 1) st,
         Assn.block (outPtr + 1 + st.length) (s.outCap - 1 - st.length)]⟩)
    (fun j => sites.length - j) from 0 with j
  · have hj_lt : j < sites.length := hcond
    have hv_lt : sites[j] < s.markZ.length := hs _ (List.getElem_mem hj_lt)
    wr_set st := (sites.take j).filter pred
    wr_set si := (List.range j).filter idxP
    have hst_le : st.length ≤ j := (List.length_filter_le _ _).trans (by simp)
    have hst_next : (sites.take (j + 1)).filter pred =
        st ++ if pred sites[j] then [sites[j]] else [] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some, List.filter_append]
      congr 1; cases h : pred sites[j] <;> simp [h]
    have hsi_next : (List.range (j + 1)).filter idxP =
        si ++ if idxP j then [j] else [] := by
      rw [List.range_succ, List.filter_append]
      congr 1; cases h : idxP j <;> simp [h]
    have hpeq : idxP j = pred sites[j] := by
      simp only [idxP, pred, l71_getD_lt hj_lt]
    sep_step
    sep_step -- if markZ[v] == 0
    · have hpt : pred sites[j] = true := by
        simp only [pred, decide_eq_true_eq, l71_getD_lt hv_lt]; exact hcond_1
      have hit : idxP j = true := hpeq.trans hpt
      rw [show s.outCap - 1 - st.length = 1 + (s.outCap - 1 - (st.length + 1)) by wr_omega]
      sep_apply l71_block_split (outPtr + 1 + st.length) 1 (s.outCap - 1 - (st.length + 1))
      sep_apply l71_list_of_block (outPtr + 1 + st.length) 1
      rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zo, rfl⟩
      sep_apply Assn.list_singleton (outPtr + 1 + st.length) zo
      rw [show sites.length - si.length = 1 + (sites.length - (si.length + 1)) by wr_omega]
      sep_apply l71_block_split (siPtr + si.length) 1 (sites.length - (si.length + 1))
      sep_apply l71_list_of_block (siPtr + si.length) 1
      rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zi, rfl⟩
      sep_apply Assn.list_singleton (siPtr + si.length) zi
      rw [← hinv_1]
      sep_step; sep_step; sep_step; sep_step; sep_step; subst hcnt
      have hjo : Assn.list (outPtr + 1) st * (outPtr + 1 + st.length ↦ sites[j]) =
          Assn.list (outPtr + 1) (st ++ [sites[j]]) := by rw [Assn.list_append, Assn.list_singleton]
      have hji : Assn.list siPtr si * (siPtr + st.length ↦ j) =
          Assn.list siPtr (si ++ [j]) := by rw [hinv_1, Assn.list_append, Assn.list_singleton]
      sep_apply hjo; sep_apply hji
      rw [← show (sites.take (j + 1)).filter pred = st ++ [sites[j]] by rw [hst_next, hpt]; simp,
        ← show (List.range (j + 1)).filter idxP = si ++ [j] by rw [hsi_next, hit]; simp,
        show st.length + 1 = ((sites.take (j + 1)).filter pred).length by rw [hst_next, hpt]; simp,
        show outPtr + 1 + st.length + 1 = outPtr + 1 + ((sites.take (j + 1)).filter pred).length by
          rw [hst_next, hpt]; simp; wr_omega,
        show siPtr + st.length + 1 = siPtr + ((List.range (j + 1)).filter idxP).length by
          rw [hsi_next, hit]; simp [hinv_1]; wr_omega,
        show sites.length - ((sites.take (j + 1)).filter pred).length =
          sites.length - ((List.range (j + 1)).filter idxP).length by
          rw [hst_next, hsi_next, hpt, hit]; simp [hinv_1]]
      sep_step; sep_step
    · have hpf : pred sites[j] = false := by
        simp only [pred, decide_eq_false_iff_not, l71_getD_lt hv_lt]; exact hcond_1
      have hif : idxP j = false := hpeq.trans hpf
      rw [← show (sites.take (j + 1)).filter pred = st by rw [hst_next, hpf]; simp,
        ← show (List.range (j + 1)).filter idxP = si by rw [hsi_next, hif]; simp]
      sep_step; sep_step; sep_step
  · have hj_eq : j = sites.length := by wr_omega
    subst hj_eq
    have hsi_eq : List.filter idxP (List.range sites.length) = survIdxL s.W s.markZ := rfl
    rw [List.take_length, hsi_eq] at hinv_1
    rw [List.take_length, hsi_eq]
    sep_step -- mem[outPtr] := cnt
    have henc : (outPtr ↦ (sites.filter pred).length) * Assn.list (outPtr + 1) (sites.filter pred) =
        Assn.list outPtr (encList (sites.filter pred)) := by rw [encList, Assn.list_cons]
    sep_apply henc
    have hle : 1 + (sites.filter pred).length ≤ s.outCap := by
      have : (sites.filter pred).length ≤ sites.length := List.length_filter_le _ _
      wr_omega
    rw [show outPtr + 1 + (sites.filter pred).length = outPtr + (1 + (sites.filter pred).length) by wr_omega,
      show s.outCap - 1 - (sites.filter pred).length = s.outCap - (1 + (sites.filter pred).length) by wr_omega]
    sep_run
  · simp; sep_entail

/-! ## 2. `l71EmitDedupVerts` -/

/-- Emit `encList verts'` at `outPtr` containing deduplicated entries of `verts` with `markZ[v] = 0`,
using `stamp[v] < tick` (setting `stamp[v] := tick`), returning `verts'.length`. -/
wram_def l71EmitDedupVerts (vertsPtr, vLen, markZ, stampPtr, tick, outPtr) {
  cnt := 0
  i := 0
  while i < vLen {
    v := mem[vertsPtr + i]
    if mem[markZ + v] == 0 {
      if mem[stampPtr + v] < tick {
        mem[stampPtr + v] := tick
        mem[outPtr + 1 + cnt] := v
        cnt := cnt + 1
      }
    }
    v := 0
    i := i + 1
  }
  mem[outPtr] := cnt
  return cnt
}

structure L71EmitDedupInput where
  verts : List ℕ
  markZ : List ℕ
  Z : Finset ℕ
  stamp : List ℕ
  tick : ℕ
  outCap : ℕ

def l71EmitDedupVertsSpec (w : ℕ) : Spec L71EmitDedupInput where
  pre := fun s args => ⨆ (vPtr : ℕ) (mzPtr : ℕ) (stPtr : ℕ) (outPtr : ℕ),
    ⌜args = [vPtr, s.verts.length, mzPtr, stPtr, s.tick, outPtr] ∧
      s.stamp.length = s.markZ.length ∧
      (∀ v ∈ s.verts, v < s.markZ.length) ∧
      (∀ v < s.markZ.length, s.markZ.getD v 0 ≠ 0 ↔ v ∈ s.Z) ∧
      (∀ v < s.markZ.length, s.stamp.getD v 0 < s.tick) ∧
      1 + s.verts.length ≤ s.outCap ∧
      vPtr + s.verts.length < 2 ^ w ∧
      mzPtr + s.markZ.length < 2 ^ w ∧
      stPtr + s.markZ.length < 2 ^ w ∧
      outPtr + s.outCap < 2 ^ w ∧ s.tick < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list vPtr s.verts *
    Assn.list mzPtr s.markZ *
    Assn.list stPtr s.stamp *
    Assn.block outPtr s.outCap
  post := fun s args vCnt => ⨆ (vPtr : ℕ) (mzPtr : ℕ) (stPtr : ℕ) (outPtr : ℕ)
      (stamp' : List ℕ) (verts' : List ℕ),
    ⌜args = [vPtr, s.verts.length, mzPtr, stPtr, s.tick, outPtr] ∧
      vCnt = verts'.length ∧ verts'.length ≤ s.verts.length ∧
      verts'.Nodup ∧ verts'.toFinset = s.verts.toFinset \ s.Z ∧
      stamp'.length = s.markZ.length ∧
      (∀ v < s.markZ.length, stamp'.getD v 0 ≤ s.tick)⌝ *
    Assn.list vPtr s.verts *
    Assn.list mzPtr s.markZ *
    Assn.list stPtr stamp' *
    Assn.list outPtr (encList verts') *
    Assn.block (outPtr + (1 + verts'.length)) (s.outCap - (1 + verts'.length))

theorem l71EmitDedupVerts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l71EmitDedupVerts) :
    Meets w p f ((l71EmitDedupVertsSpec w).withCost fun s _ => 85 * s.verts.length + 40) := by
  sep_enter s with hstL hvLt hZiff hstLt hcap hvF hmF hstF houtF htkF hw1
  rw [show s.outCap = 1 + (s.outCap - 1) by wr_omega]
  sep_apply l71_block_split outPtr 1 (s.outCap - 1)
  sep_apply l71_list_of_block outPtr 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨z0, rfl⟩
  sep_apply Assn.list_singleton outPtr z0
  sep_step; sep_step
  sep_while (fun st : ℕ × List ℕ × List ℕ =>
      let i := st.1; let stm := st.2.1; let out := st.2.2
      ⟨[vPtr, s.verts.length, mzPtr, stPtr, s.tick, outPtr, out.length, i, 0],
        i ≤ s.verts.length ∧ out.length ≤ i ∧ stm.length = s.markZ.length ∧
          out.Nodup ∧ out.toFinset = (s.verts.take i).toFinset \ s.Z ∧
          (∀ v < s.markZ.length, stm.getD v 0 ≤ s.tick) ∧
          (∀ v < s.markZ.length, stm.getD v 0 = s.tick ↔ v ∈ out),
        75 * (s.verts.length - i) + 15,
        [Assn.list vPtr s.verts,
         Assn.list mzPtr s.markZ,
         Assn.list stPtr stm,
         (outPtr ↦ z0),
         Assn.list (outPtr + 1) out,
         Assn.block (outPtr + 1 + out.length) (s.outCap - 1 - out.length)]⟩)
    (fun st => s.verts.length - st.1)
    from (0, s.stamp, []) with ⟨i, stm, out⟩
  · have hi_lt : i < s.verts.length := hcond
    have hv_lt : s.verts[i] < s.markZ.length := hvLt _ (List.getElem_mem hi_lt)
    have htake : (s.verts.take (i + 1)).toFinset = (s.verts.take i).toFinset ∪ {s.verts[i]} := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
        List.toFinset_append]; simp
    sep_step; subst hv
    sep_step -- if markZ[v] == 0
    · have hv_notZ : s.verts[i] ∉ s.Z := fun h =>
        ((hZiff _ hv_lt).mpr h) (by rw [l71_getD_lt hv_lt]; exact hcond_1)
      sep_step -- if stamp[v] < tick
      · have hv_notOut : s.verts[i] ∉ out := fun h => by
          have := (hinv_6 _ hv_lt).mpr h
          rw [l71_getD_lt (by wr_omega)] at this; wr_omega
        rw [show s.outCap - 1 - out.length = 1 + (s.outCap - 1 - (out.length + 1)) by wr_omega]
        sep_apply l71_block_split (outPtr + 1 + out.length) 1 (s.outCap - 1 - (out.length + 1))
        sep_apply l71_list_of_block (outPtr + 1 + out.length) 1
        rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zo, rfl⟩
        sep_apply Assn.list_singleton (outPtr + 1 + out.length) zo
        sep_step; sep_step; sep_step; sep_step; sep_step; subst hcnt
        have hjoin : Assn.list (outPtr + 1) out * (outPtr + 1 + out.length ↦ s.verts[i]) =
            Assn.list (outPtr + 1) (out ++ [s.verts[i]]) := by
          rw [Assn.list_append, Assn.list_singleton]
        sep_apply hjoin
        rw [show outPtr + 1 + out.length + 1 = outPtr + 1 + (out ++ [s.verts[i]]).length by simp; wr_omega,
          show s.outCap - 1 - (out.length + 1) = s.outCap - 1 - (out ++ [s.verts[i]]).length by simp]
        sep_step; sep_step
        · exact List.nodup_append.mpr ⟨hinv_3, List.nodup_singleton _, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact fun h => hv_notOut (h ▸ hx)⟩
        · rw [List.toFinset_append, hinv_4, htake, Finset.union_sdiff_distrib]
          have : ({s.verts[i]} : Finset ℕ) \ s.Z = {s.verts[i]} :=
            Finset.sdiff_eq_self_of_disjoint (by simp [hv_notZ])
          simp [this]
        · intro x hx
          rw [l71_getD_set (by wr_omega)]
          split_ifs
          · exact le_rfl
          · exact hinv_5 x hx
        · intro x hx
          rw [l71_getD_set (by wr_omega), List.mem_append, List.mem_singleton]
          by_cases hxe : x = s.verts[i]
          · subst hxe; simp
          · simp only [hxe, ↓reduceIte, or_false]; exact hinv_6 x hx
      · have hv_memOut : s.verts[i] ∈ out := by
          have hle := hinv_5 _ hv_lt
          rw [l71_getD_lt (by wr_omega)] at hle
          exact (hinv_6 _ hv_lt).mp (by rw [l71_getD_lt (by wr_omega)]; wr_omega)
        sep_run
        rw [htake, Finset.union_sdiff_distrib, ← hinv_4]
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨heq, _⟩ => heq ▸ List.mem_toFinset.mpr hv_memOut⟩
    · have hv_inZ : s.verts[i] ∈ s.Z := (hZiff _ hv_lt).mp (by rw [l71_getD_lt hv_lt]; exact hcond_1)
      sep_run
      rw [htake, Finset.union_sdiff_distrib, ← hinv_4]
      have : ({s.verts[i]} : Finset ℕ) \ s.Z = ∅ := by ext x; simp; intro rfl; exact hv_inZ
      rw [this, Finset.union_empty]
  · have hi_eq : i = s.verts.length := by wr_omega
    subst hi_eq
    rw [List.take_length] at hinv_4
    sep_step -- mem[outPtr] := cnt
    have henc : (outPtr ↦ out.length) * Assn.list (outPtr + 1) out =
        Assn.list outPtr (encList out) := by rw [encList, Assn.list_cons]
    sep_apply henc
    rw [show outPtr + 1 + out.length = outPtr + (1 + out.length) by wr_omega,
      show s.outCap - 1 - out.length = s.outCap - (1 + out.length) by wr_omega]
    sep_run
  · simp; sep_entail
  · intro v hv; exact le_of_lt (hstLt v hv)
  · intro v hv; have := hstLt v hv; simp only [List.not_mem_nil, iff_false]; wr_omega

/-! ## 3. `l71EmitKeptEdges` -/

/-- Emit `encPairs edges'` at `outPtr` for all `e ∈ [lo, hi)` with `keep[e] ≠ 0`, returning
`edges'.length`. -/
wram_def l71EmitKeptEdges (edgesPtr, lo, hi, keepPtr, outPtr) {
  cnt := 0
  e := lo
  while e < hi {
    if mem[keepPtr + e] {
      u := mem[edgesPtr + (e + e)]
      v := mem[edgesPtr + (e + e) + 1]
      mem[outPtr + 1 + (cnt + cnt)] := u
      mem[outPtr + 1 + (cnt + cnt) + 1] := v
      cnt := cnt + 1
      u := 0
      v := 0
    }
    e := e + 1
  }
  mem[outPtr] := cnt
  return cnt
}

structure L71EmitKeptEdgesInput where
  es : List (ℕ × ℕ)
  keep : List ℕ
  lo : ℕ
  hi : ℕ
  outCap : ℕ

def l71EmitKeptEdgesSpec (w : ℕ) : Spec L71EmitKeptEdgesInput where
  pre := fun s args => ⨆ (ePtr : ℕ) (kPtr : ℕ) (outPtr : ℕ),
    ⌜args = [ePtr, s.lo, s.hi, kPtr, outPtr] ∧
      s.lo ≤ s.hi ∧ s.hi ≤ s.es.length ∧ s.keep.length = s.es.length ∧
      1 + 2 * (s.hi - s.lo) ≤ s.outCap ∧
      ePtr + (s.es.length + s.es.length) < 2 ^ w ∧
      kPtr + s.es.length < 2 ^ w ∧
      outPtr + s.outCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ePtr (edgeCells s.es) *
    Assn.list kPtr s.keep *
    Assn.block outPtr s.outCap
  post := fun s args eCnt => ⨆ (ePtr : ℕ) (kPtr : ℕ) (outPtr : ℕ),
    let out := l71MarkedSlice s.es s.keep s.lo s.hi
    ⌜args = [ePtr, s.lo, s.hi, kPtr, outPtr] ∧
      eCnt = out.length ∧ out.length ≤ s.hi - s.lo⌝ *
    Assn.list ePtr (edgeCells s.es) *
    Assn.list kPtr s.keep *
    Assn.list outPtr (encPairs out) *
    Assn.block (outPtr + (1 + (out.length + out.length))) (s.outCap - (1 + (out.length + out.length)))

theorem l71EmitKeptEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l71EmitKeptEdges) :
    Meets w p f ((l71EmitKeptEdgesSpec w).withCost fun s _ => 95 * (s.hi - s.lo) + 40) := by
  sep_enter s with hlo hhi hkL hcap heF hkF houtF hw1
  rw [show s.outCap = 1 + (s.outCap - 1) by wr_omega]
  sep_apply l71_block_split outPtr 1 (s.outCap - 1)
  sep_apply l71_list_of_block outPtr 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨z0, rfl⟩
  sep_apply Assn.list_singleton outPtr z0
  sep_step; sep_step
  sep_while (fun d : ℕ =>
      let cur := l71MarkedSlice s.es s.keep s.lo (s.lo + d)
      ⟨[ePtr, s.lo, s.hi, kPtr, outPtr, cur.length, s.lo + d, 0, 0],
        d ≤ s.hi - s.lo,
        85 * (s.hi - s.lo - d) + 15,
        [Assn.list ePtr (edgeCells s.es),
         Assn.list kPtr s.keep,
         (outPtr ↦ z0),
         Assn.list (outPtr + 1) (edgeCells cur),
         Assn.block (outPtr + 1 + (cur.length + cur.length))
           (s.outCap - 1 - (cur.length + cur.length))]⟩)
    (fun d => s.hi - s.lo - d) from 0 with d
  · have hd_lt : d < s.hi - s.lo := by wr_omega
    have he_lt : s.lo + d < s.es.length := by wr_omega
    wr_set cur := l71MarkedSlice s.es s.keep s.lo (s.lo + d)
    have hcur_le : cur.length ≤ d := by
      unfold cur l71MarkedSlice; rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hstep_sl : l71MarkedSlice s.es s.keep s.lo (s.lo + (d + 1)) =
        cur ++ if s.keep.getD (s.lo + d) 0 ≠ 0 then [s.es.getD (s.lo + d) (0, 0)] else [] := by
      unfold cur l71MarkedSlice
      have h1 : s.lo + (d + 1) - s.lo = d + 1 := by wr_omega
      have h2 : s.lo + d - s.lo = d := by wr_omega
      rw [h1, h2, List.range_succ, List.filter_append, List.map_append]
      congr 1; simp only [List.filter_cons, List.filter_nil, List.getD]
      by_cases hnz : s.keep[s.lo + d]?.getD 0 = 0 <;> simp [hnz]
    sep_step -- if keep[e]
    · have hnz : s.keep.getD (s.lo + d) 0 ≠ 0 := by rw [l71_getD_lt (by wr_omega)]; exact hcond_1
      have hed_len : (edgeCells s.es).length = s.es.length + s.es.length := length_edgeCells s.es
      have hget_u := l71_edgeCells_getElem_even he_lt
      have hget_v := l71_edgeCells_getElem_odd he_lt
      rw [show s.outCap - 1 - (cur.length + cur.length) =
          2 + (s.outCap - 1 - ((cur.length + 1) + (cur.length + 1))) by wr_omega]
      sep_apply l71_block_split (outPtr + 1 + (cur.length + cur.length)) 2
        (s.outCap - 1 - ((cur.length + 1) + (cur.length + 1)))
      sep_apply l71_list_of_block (outPtr + 1 + (cur.length + cur.length)) 2
      obtain ⟨ze0, ze1, rfl⟩ : ∃ a b, l = [a, b] := by
        have hl2 : l.length = 2 := by assumption
        rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        all_goals simp at hl2
        exact ⟨a, b, rfl⟩
      sep_apply (show Assn.list (outPtr + 1 + (cur.length + cur.length)) [ze0, ze1] =
          (outPtr + 1 + (cur.length + cur.length) ↦ ze0) *
          (outPtr + 1 + (cur.length + cur.length) + 1 ↦ ze1) by
        simp [Assn.list_cons])
      sep_step; sep_step; rw [hget_u] at hu; subst hu
      sep_step; sep_step
      have hv' : v = (s.es[s.lo + d]'he_lt).2 := by rw [hv, ← hget_v]; congr 1; wr_omega
      subst hv'
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; subst hcnt
      sep_step; sep_step; sep_step
      have hjoin : Assn.list (outPtr + 1) (edgeCells cur) *
          (outPtr + 1 + (cur.length + cur.length) ↦ (s.es[s.lo + d]'he_lt).1) *
          (outPtr + 1 + (cur.length + cur.length) + 1 ↦ (s.es[s.lo + d]'he_lt).2) =
          Assn.list (outPtr + 1) (edgeCells (cur ++ [s.es[s.lo + d]'he_lt])) := by
        unfold edgeCells
        rw [List.flatMap_append, List.flatMap_singleton, Assn.list_append,
          show (List.flatMap (fun e : ℕ × ℕ => [e.1, e.2]) cur).length = cur.length + cur.length from
            length_edgeCells cur,
          Assn.list_cons, Assn.list_singleton, mul_assoc]
      sep_apply hjoin
      rw [← show l71MarkedSlice s.es s.keep s.lo (s.lo + (d + 1)) = cur ++ [s.es[s.lo + d]'he_lt] by
        rw [hstep_sl, ite_eq_left hnz, List.getD_eq_getElem _ _ he_lt]]
      rw [show cur.length + 1 = (l71MarkedSlice s.es s.keep s.lo (s.lo + (d + 1))).length by
            rw [hstep_sl, ite_eq_left hnz]; simp,
        show outPtr + 1 + (cur.length + cur.length) + 2 =
            outPtr + 1 + ((l71MarkedSlice s.es s.keep s.lo (s.lo + (d + 1))).length +
              (l71MarkedSlice s.es s.keep s.lo (s.lo + (d + 1))).length) by
          rw [hstep_sl, ite_eq_left hnz]; simp; wr_omega]
      sep_step
    · have hz : ¬ s.keep.getD (s.lo + d) 0 ≠ 0 := by rw [l71_getD_lt (by wr_omega)]; exact not_not.mpr hcond_1
      have hcur_eq : cur = l71MarkedSlice s.es s.keep s.lo (s.lo + (d + 1)) := by
        rw [hstep_sl, ite_eq_right hz]; simp
      rw [hcur_eq]
      sep_step; sep_step
  · have hd_eq : d = s.hi - s.lo := by wr_omega
    subst hd_eq
    have hhi_eq : s.lo + (s.hi - s.lo) = s.hi := by wr_omega
    rw [hhi_eq]
    sep_step -- mem[outPtr] := cnt
    wr_set out := l71MarkedSlice s.es s.keep s.lo s.hi
    have henc : (outPtr ↦ out.length) * Assn.list (outPtr + 1) (edgeCells out) =
        Assn.list outPtr (encPairs out) := by rw [encPairs, Assn.list_cons]; rfl
    sep_apply henc
    have hle : out.length ≤ s.hi - s.lo := by
      unfold out l71MarkedSlice; rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    rw [show outPtr + 1 + (out.length + out.length) = outPtr + (1 + (out.length + out.length)) by wr_omega,
      show s.outCap - 1 - (out.length + out.length) = s.outCap - (1 + (out.length + out.length)) by wr_omega]
    sep_run
  · simp [l71MarkedSlice, edgeCells]; sep_entail
  · simp [l71MarkedSlice]

/-! ## 4. Merged-bag emission: `l71EmitOneOldBag`, `l71EmitMergedBagRange`, `l71EmitMergedBags` -/

/-- Append unseen vertices (`markZ[v] == 0 ∧ stamp[v] < tick`) from one old bag `src[0..bLen)`
into `outCur + bCnt`, updating `stamp[v] := tick`, and return the new `bCnt`. -/
wram_def l71EmitOneOldBag (srcPtr, bLen, markZ, stampPtr, tick, outCur, bCnt) {
  t := 0
  while t < bLen {
    v := mem[srcPtr + t]
    if mem[markZ + v] == 0 {
      if mem[stampPtr + v] < tick {
        mem[stampPtr + v] := tick
        mem[outCur + bCnt] := v
        bCnt := bCnt + 1
      }
    }
    v := 0
    t := t + 1
  }
  return bCnt
}

structure L71EmitOneOldBagInput where
  bag : List ℕ
  markZ : List ℕ
  Z : Finset ℕ
  stamp : List ℕ
  tick : ℕ
  pref : List ℕ
  outCap : ℕ

def l71EmitOneOldBagSpec (w : ℕ) : Spec L71EmitOneOldBagInput where
  pre := fun s args => ⨆ (srcPtr : ℕ) (mzPtr : ℕ) (stPtr : ℕ) (outCur : ℕ),
    ⌜args = [srcPtr, s.bag.length, mzPtr, stPtr, s.tick, outCur, s.pref.length] ∧
      s.stamp.length = s.markZ.length ∧
      (∀ v ∈ s.bag, v < s.markZ.length) ∧
      (∀ v < s.markZ.length, s.markZ.getD v 0 ≠ 0 ↔ v ∈ s.Z) ∧
      s.pref.Nodup ∧
      (∀ v < s.markZ.length, s.stamp.getD v 0 ≤ s.tick) ∧
      (∀ v < s.markZ.length, s.stamp.getD v 0 = s.tick ↔ v ∈ s.pref) ∧
      s.pref.length + s.bag.length ≤ s.outCap ∧
      srcPtr + s.bag.length < 2 ^ w ∧
      mzPtr + s.markZ.length < 2 ^ w ∧
      stPtr + s.markZ.length < 2 ^ w ∧
      outCur + s.outCap < 2 ^ w ∧ s.tick < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list srcPtr s.bag *
    Assn.list mzPtr s.markZ *
    Assn.list stPtr s.stamp *
    Assn.list outCur s.pref *
    Assn.block (outCur + s.pref.length) (s.outCap - s.pref.length)
  post := fun s args newCnt => ⨆ (srcPtr : ℕ) (mzPtr : ℕ) (stPtr : ℕ) (outCur : ℕ)
      (stamp' : List ℕ) (out' : List ℕ),
    ⌜args = [srcPtr, s.bag.length, mzPtr, stPtr, s.tick, outCur, s.pref.length] ∧
      newCnt = out'.length ∧ out'.length ≤ s.pref.length + s.bag.length ∧
      out'.Nodup ∧ out'.toFinset = s.pref.toFinset ∪ (s.bag.toFinset \ s.Z) ∧
      stamp'.length = s.markZ.length ∧
      (∀ v < s.markZ.length, stamp'.getD v 0 ≤ s.tick) ∧
      (∀ v < s.markZ.length, stamp'.getD v 0 = s.tick ↔ v ∈ out')⌝ *
    Assn.list srcPtr s.bag *
    Assn.list mzPtr s.markZ *
    Assn.list stPtr stamp' *
    Assn.list outCur out' *
    Assn.block (outCur + out'.length) (s.outCap - out'.length)

theorem l71EmitOneOldBag_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l71EmitOneOldBag) :
    Meets w p f ((l71EmitOneOldBagSpec w).withCost fun s _ => 85 * s.bag.length + 35) := by
  sep_enter s with hstL hbLt hZiff hpNd hstLe hstIff hcap hsF hmF hstF houtF htkF hw1
  sep_step -- t := 0
  sep_while (fun st : ℕ × List ℕ × List ℕ =>
      let t := st.1; let stm := st.2.1; let out := st.2.2
      ⟨[srcPtr, s.bag.length, mzPtr, stPtr, s.tick, outCur, out.length, t, 0],
        t ≤ s.bag.length ∧ out.length ≤ s.pref.length + t ∧ stm.length = s.markZ.length ∧
          out.Nodup ∧ out.toFinset = s.pref.toFinset ∪ ((s.bag.take t).toFinset \ s.Z) ∧
          (∀ v < s.markZ.length, stm.getD v 0 ≤ s.tick) ∧
          (∀ v < s.markZ.length, stm.getD v 0 = s.tick ↔ v ∈ out),
        75 * (s.bag.length - t) + 15,
        [Assn.list srcPtr s.bag,
         Assn.list mzPtr s.markZ,
         Assn.list stPtr stm,
         Assn.list outCur out,
         Assn.block (outCur + out.length) (s.outCap - out.length)]⟩)
    (fun st => s.bag.length - st.1)
    from (0, s.stamp, s.pref) with ⟨t, stm, out⟩
  · have ht_lt : t < s.bag.length := hcond
    have hv_lt : s.bag[t] < s.markZ.length := hbLt _ (List.getElem_mem ht_lt)
    have htake : (s.bag.take (t + 1)).toFinset = (s.bag.take t).toFinset ∪ {s.bag[t]} := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht_lt, Option.toList_some,
        List.toFinset_append]; simp
    sep_step; subst hv
    sep_step -- if markZ[v] == 0
    · have hv_notZ : s.bag[t] ∉ s.Z := fun h =>
        ((hZiff _ hv_lt).mpr h) (by rw [l71_getD_lt hv_lt]; exact hcond_1)
      sep_step -- if stamp[v] < tick
      · have hv_notOut : s.bag[t] ∉ out := fun h => by
          have := (hinv_6 _ hv_lt).mpr h
          rw [l71_getD_lt (by wr_omega)] at this; wr_omega
        rw [show s.outCap - out.length = 1 + (s.outCap - (out.length + 1)) by wr_omega]
        sep_apply l71_block_split (outCur + out.length) 1 (s.outCap - (out.length + 1))
        sep_apply l71_list_of_block (outCur + out.length) 1
        rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zo, rfl⟩
        sep_apply Assn.list_singleton (outCur + out.length) zo
        sep_step; sep_step; sep_step; sep_step; sep_step; subst hbCnt
        have hjoin : Assn.list outCur out * (outCur + out.length ↦ s.bag[t]) =
            Assn.list outCur (out ++ [s.bag[t]]) := by rw [Assn.list_append, Assn.list_singleton]
        sep_apply hjoin
        rw [show outCur + out.length + 1 = outCur + (out ++ [s.bag[t]]).length by simp; wr_omega,
          show s.outCap - (out.length + 1) = s.outCap - (out ++ [s.bag[t]]).length by simp]
        sep_step; sep_step
        · exact List.nodup_append.mpr ⟨hinv_3, List.nodup_singleton _, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact fun h => hv_notOut (h ▸ hx)⟩
        · rw [List.toFinset_append, hinv_4, htake,
            Finset.union_sdiff_distrib, Finset.union_assoc]
          have : ({s.bag[t]} : Finset ℕ) \ s.Z = {s.bag[t]} :=
            Finset.sdiff_eq_self_of_disjoint (by simp [hv_notZ])
          simp [this]
        · intro x hx
          rw [l71_getD_set (by wr_omega)]
          split_ifs
          · exact le_rfl
          · exact hinv_5 x hx
        · intro x hx
          rw [l71_getD_set (by wr_omega), List.mem_append, List.mem_singleton]
          by_cases hxe : x = s.bag[t]
          · subst hxe; simp
          · simp only [hxe, ↓reduceIte, or_false]; exact hinv_6 x hx
      · have hv_memOut : s.bag[t] ∈ out := by
          have hle := hinv_5 _ hv_lt
          rw [l71_getD_lt (by wr_omega)] at hle
          exact (hinv_6 _ hv_lt).mp (by rw [l71_getD_lt (by wr_omega)]; wr_omega)
        sep_run
        rw [htake, Finset.union_sdiff_distrib, ← Finset.union_assoc, ← hinv_4]
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨heq, _⟩ => heq ▸ List.mem_toFinset.mpr hv_memOut⟩
    · have hv_inZ : s.bag[t] ∈ s.Z := (hZiff _ hv_lt).mp (by rw [l71_getD_lt hv_lt]; exact hcond_1)
      sep_run
      rw [htake, Finset.union_sdiff_distrib, ← Finset.union_assoc, ← hinv_4]
      have : ({s.bag[t]} : Finset ℕ) \ s.Z = ∅ := by ext x; simp; intro rfl; exact hv_inZ
      rw [this, Finset.union_empty]
  · have ht_eq : t = s.bag.length := by wr_omega
    subst ht_eq
    rw [List.take_length] at hinv_4
    sep_run

/-- Emit one merged bag `encList bag'` at `outPtr` by scanning old bags `j ∈ [jLo, jHi)` starting
at `bagPtr`, storing the updated `bagPtr` in `mem[infoPtr]` and returning `bag'.length`. -/
wram_def l71EmitMergedBagRange (oneBagP : ℕ)
    (bagPtr, jLo, jHi, markZ, stampPtr, tick, outPtr, infoPtr) {
  bCnt := 0
  j := jLo
  while j < jHi {
    oldLen := mem[bagPtr]
    bCnt := oneBagP(bagPtr + 1, oldLen, markZ, stampPtr, tick, outPtr + 1, bCnt)
    bagPtr := bagPtr + 1 + oldLen
    oldLen := 0
    j := j + 1
  }
  mem[outPtr] := bCnt
  mem[infoPtr] := bagPtr
  return bCnt
}

/-- Word length of old bags `[a, b)` in `bags.flatMap encList`. -/
def l71BagsSliceLen (bags : List (List ℕ)) (a b : ℕ) : ℕ :=
  (((bags.drop a).take (b - a)).flatMap encList).length

/-- Sum of bag lengths of old bags `[a, b)`. -/
def l71BagsVertSum (bags : List (List ℕ)) (a b : ℕ) : ℕ :=
  (((bags.drop a).take (b - a)).map List.length).sum

lemma l71BagsSliceLen_succ {bags : List (List ℕ)} {a b : ℕ} (hab : a ≤ b) (hb : b < bags.length) :
    l71BagsSliceLen bags a (b + 1) = l71BagsSliceLen bags a b + (1 + (bags[b]'hb).length) := by
  unfold l71BagsSliceLen
  have h1 : b + 1 - a = (b - a) + 1 := by wr_omega
  have hlt : b - a < (bags.drop a).length := by simp; wr_omega
  rw [h1, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    List.flatMap_append, List.flatMap_singleton, List.length_append, encList, List.length_cons]
  have hget : (bags.drop a)[b - a]'hlt = bags[b]'hb := by
    rw [List.getElem_drop]; congr 1; wr_omega
  rw [hget]; wr_omega

lemma l71BagsVertSum_succ {bags : List (List ℕ)} {a b : ℕ} (hab : a ≤ b) (hb : b < bags.length) :
    l71BagsVertSum bags a (b + 1) = l71BagsVertSum bags a b + (bags[b]'hb).length := by
  unfold l71BagsVertSum
  have h1 : b + 1 - a = (b - a) + 1 := by wr_omega
  have hlt : b - a < (bags.drop a).length := by simp; wr_omega
  rw [h1, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    List.map_append, List.sum_append]
  have hget : (bags.drop a)[b - a]'hlt = bags[b]'hb := by
    rw [List.getElem_drop]; congr 1; wr_omega
  simp [hget]

structure L71EmitRangeInput where
  bags : List (List ℕ)
  jLo : ℕ
  jHi : ℕ
  markZ : List ℕ
  Z : Finset ℕ
  stamp : List ℕ
  tick : ℕ
  outCap : ℕ

def l71EmitMergedBagRangeSpec (w : ℕ) : Spec L71EmitRangeInput where
  pre := fun s args => ⨆ (bagPtr : ℕ) (mzPtr : ℕ) (stPtr : ℕ) (outPtr : ℕ) (infoPtr : ℕ),
    ⌜args = [bagPtr, s.jLo, s.jHi, mzPtr, stPtr, s.tick, outPtr, infoPtr] ∧
      s.jLo ≤ s.jHi ∧ s.jHi ≤ s.bags.length ∧
      s.stamp.length = s.markZ.length ∧
      (∀ b ∈ s.bags, ∀ v ∈ b, v < s.markZ.length) ∧
      (∀ v < s.markZ.length, s.markZ.getD v 0 ≠ 0 ↔ v ∈ s.Z) ∧
      (∀ v < s.markZ.length, s.stamp.getD v 0 < s.tick) ∧
      1 + l71BagsVertSum s.bags s.jLo s.jHi ≤ s.outCap ∧
      bagPtr + l71BagsSliceLen s.bags s.jLo s.jHi < 2 ^ w ∧
      mzPtr + s.markZ.length < 2 ^ w ∧
      stPtr + s.markZ.length < 2 ^ w ∧
      outPtr + s.outCap < 2 ^ w ∧
      infoPtr + 1 < 2 ^ w ∧ s.tick < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list bagPtr (((s.bags.drop s.jLo).take (s.jHi - s.jLo)).flatMap encList) *
    Assn.list mzPtr s.markZ *
    Assn.list stPtr s.stamp *
    Assn.block outPtr s.outCap *
    Assn.block infoPtr 1
  post := fun s args bCnt => ⨆ (bagPtr : ℕ) (mzPtr : ℕ) (stPtr : ℕ) (outPtr : ℕ) (infoPtr : ℕ)
      (stamp' : List ℕ) (bag' : List ℕ),
    ⌜args = [bagPtr, s.jLo, s.jHi, mzPtr, stPtr, s.tick, outPtr, infoPtr] ∧
      bCnt = bag'.length ∧ bag'.length ≤ l71BagsVertSum s.bags s.jLo s.jHi ∧
      bag'.Nodup ∧
      bag'.toFinset =
        ((Finset.Ico s.jLo s.jHi).biUnion fun j => (s.bags.getD j []).toFinset) \ s.Z ∧
      stamp'.length = s.markZ.length ∧
      (∀ v < s.markZ.length, stamp'.getD v 0 ≤ s.tick)⌝ *
    Assn.list bagPtr (((s.bags.drop s.jLo).take (s.jHi - s.jLo)).flatMap encList) *
    Assn.list mzPtr s.markZ *
    Assn.list stPtr stamp' *
    Assn.list outPtr (encList bag') *
    Assn.block (outPtr + (1 + bag'.length)) (s.outCap - (1 + bag'.length)) *
    (infoPtr ↦ bagPtr + l71BagsSliceLen s.bags s.jLo s.jHi)

theorem l71EmitMergedBagRange_meets {w : ℕ} {p : Program} {f oneBagP : ℕ}
    (hp : p.procs[f]? = some (l71EmitMergedBagRange oneBagP))
    (hone : Meets w p oneBagP ((l71EmitOneOldBagSpec w).withCost fun s _ => 85 * s.bag.length + 35)) :
    Meets w p f ((l71EmitMergedBagRangeSpec w).withCost fun s _ =>
      100 * l71BagsSliceLen s.bags s.jLo s.jHi + 80 * (s.jHi - s.jLo) + 60) := by
  sep_enter s with hlo hhi hstL hbLt hZiff hstLt hcap hbgF hmF hstF houtF hinfoF htkF hw1
  wr_set slice := (s.bags.drop s.jLo).take (s.jHi - s.jLo)
  have hslice_len : slice.length = s.jHi - s.jLo := by simp [slice]; wr_omega
  rw [show s.outCap = 1 + (s.outCap - 1) by wr_omega]
  sep_apply l71_block_split outPtr 1 (s.outCap - 1)
  sep_apply l71_list_of_block outPtr 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨z0, rfl⟩
  sep_apply Assn.list_singleton outPtr z0
  sep_apply l71_list_of_block infoPtr 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zi, rfl⟩
  sep_apply Assn.list_singleton infoPtr zi
  sep_step; sep_step
  have hsl0 : Assn.list bagPtr (slice.flatMap encList) =
      Assn.list bagPtr ((slice.take 0).flatMap encList) *
      Assn.list (bagPtr + l71BagsSliceLen s.bags s.jLo s.jLo) ((slice.drop 0).flatMap encList) := by
    simp [l71BagsSliceLen]
  sep_apply hsl0
  sep_while (fun st : ℕ × List ℕ × List ℕ =>
      let d := st.1; let stm := st.2.1; let out := st.2.2
      let off := l71BagsSliceLen s.bags s.jLo (s.jLo + d)
      ⟨[bagPtr + off, s.jLo, s.jHi, mzPtr, stPtr, s.tick, outPtr, infoPtr,
        out.length, s.jLo + d, 0],
        d ≤ s.jHi - s.jLo ∧ out.length ≤ l71BagsVertSum s.bags s.jLo (s.jLo + d) ∧
          stm.length = s.markZ.length ∧ out.Nodup ∧
          out.toFinset = ((Finset.Ico s.jLo (s.jLo + d)).biUnion fun j => (s.bags.getD j []).toFinset) \ s.Z ∧
          (∀ v < s.markZ.length, stm.getD v 0 ≤ s.tick) ∧
          (∀ v < s.markZ.length, stm.getD v 0 = s.tick ↔ v ∈ out),
        100 * (l71BagsSliceLen s.bags s.jLo s.jHi - off) + 75 * (s.jHi - s.jLo - d) + 25,
        [Assn.list bagPtr ((slice.take d).flatMap encList),
         Assn.list (bagPtr + off) ((slice.drop d).flatMap encList),
         Assn.list mzPtr s.markZ,
         Assn.list stPtr stm,
         (outPtr ↦ z0),
         (infoPtr ↦ zi),
         Assn.list (outPtr + 1) out,
         Assn.block (outPtr + 1 + out.length) (s.outCap - 1 - out.length)]⟩)
    (fun st => s.jHi - s.jLo - st.1)
    from (0, s.stamp, []) with ⟨d, stm, out⟩
  · have hd_lt : d < s.jHi - s.jLo := by wr_omega
    have hj_lt : s.jLo + d < s.bags.length := by wr_omega
    wr_set bg := s.bags[s.jLo + d]'hj_lt
    have hbg_eq : slice[d]'(by wr_omega) = bg := by
      simp [slice, bg, List.getElem_take, List.getElem_drop]
    wr_set off := l71BagsSliceLen s.bags s.jLo (s.jLo + d)
    have hoff_next : l71BagsSliceLen s.bags s.jLo (s.jLo + (d + 1)) = off + (1 + bg.length) := by
      have := l71BagsSliceLen_succ (bags := s.bags) (a := s.jLo) (b := s.jLo + d) (by wr_omega) hj_lt
      simpa [show s.jLo + d + 1 = s.jLo + (d + 1) by wr_omega, off, bg] using this
    have hvsum_next : l71BagsVertSum s.bags s.jLo (s.jLo + (d + 1)) =
        l71BagsVertSum s.bags s.jLo (s.jLo + d) + bg.length := by
      have := l71BagsVertSum_succ (bags := s.bags) (a := s.jLo) (b := s.jLo + d) (by wr_omega) hj_lt
      simpa [show s.jLo + d + 1 = s.jLo + (d + 1) by wr_omega, bg] using this
    have hoff_le : off + (1 + bg.length) ≤ l71BagsSliceLen s.bags s.jLo s.jHi := by
      rw [← hoff_next]
      unfold l71BagsSliceLen
      have hsub : (s.bags.drop s.jLo).take (s.jLo + (d + 1) - s.jLo) =
          slice.take (d + 1) := by
        simp [slice, List.take_take, show min (d + 1) (s.jHi - s.jLo) = d + 1 by wr_omega]
      rw [hsub]
      change ((slice.take (d + 1)).flatMap encList).length ≤ (slice.flatMap encList).length
      have hsp := List.take_append_drop (d + 1) slice
      conv_rhs => rw [← hsp, List.flatMap_append, List.length_append]
      wr_omega
    have hvsum_le : l71BagsVertSum s.bags s.jLo (s.jLo + (d + 1)) ≤ l71BagsVertSum s.bags s.jLo s.jHi := by
      unfold l71BagsVertSum
      have hsub : (s.bags.drop s.jLo).take (s.jLo + (d + 1) - s.jLo) = slice.take (d + 1) := by
        simp [slice, List.take_take, show min (d + 1) (s.jHi - s.jLo) = d + 1 by wr_omega]
      rw [hsub]
      change ((slice.take (d + 1)).map List.length).sum ≤ (slice.map List.length).sum
      have hsp := List.take_append_drop (d + 1) slice
      conv_rhs => rw [← hsp, List.map_append, List.sum_append]
      wr_omega
    have hdrop : (slice.drop d).flatMap encList =
        bg.length :: bg ++ (slice.drop (d + 1)).flatMap encList := by
      rw [List.drop_eq_getElem_cons (by wr_omega), hbg_eq, List.flatMap_cons, encList, List.cons_append]
    sep_apply (show Assn.list (bagPtr + off) ((slice.drop d).flatMap encList) =
        (bagPtr + off ↦ bg.length) * Assn.list (bagPtr + off + 1) bg *
        Assn.list (bagPtr + off + 1 + bg.length) ((slice.drop (d + 1)).flatMap encList) by
      rw [hdrop, List.cons_append, Assn.list_cons, Assn.list_append, mul_assoc])
    sep_step
    have hbg_v : ∀ v ∈ bg, v < s.markZ.length := hbLt bg (List.getElem_mem hj_lt)
    sep_step from ⟨bg, s.markZ, s.Z, stm, s.tick, out, s.outCap - 1⟩
      with hout'_le hout'_nd hout'_fin hst'_l hst'_le hst'_iff
    have htk_len : ((slice.take d).flatMap encList).length = off := by
      unfold off l71BagsSliceLen
      have : (s.bags.drop s.jLo).take (s.jLo + d - s.jLo) = slice.take d := by
        simp [slice, List.take_take, show min d (s.jHi - s.jLo) = d by wr_omega]
      rw [this]
    have hmerge : Assn.list bagPtr ((slice.take d).flatMap encList) *
        (bagPtr + off ↦ bg.length) * Assn.list (bagPtr + off + 1) bg =
        Assn.list bagPtr ((slice.take (d + 1)).flatMap encList) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some, hbg_eq,
        List.flatMap_append, List.flatMap_singleton, encList, Assn.list_append, Assn.list_cons,
        htk_len, mul_assoc]
    sep_apply hmerge
    rw [show bagPtr + off + 1 + bg.length = bagPtr + l71BagsSliceLen s.bags s.jLo (s.jLo + (d + 1)) by
        rw [hoff_next]; wr_omega]
    sep_step; sep_step; sep_step
    rw [hout'_fin, hinv_4, ← Finset.union_sdiff_distrib]
    congr 1; ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro (⟨j, ⟨h1, h2⟩, hv⟩ | hv)
      · exact ⟨j, ⟨h1, by wr_omega⟩, hv⟩
      · exact ⟨s.jLo + d, ⟨by wr_omega, by wr_omega⟩, by rw [List.getD_eq_getElem _ _ hj_lt]; exact hv⟩
    · rintro ⟨j, ⟨h1, h2⟩, hv⟩
      by_cases hjeq : j = s.jLo + d
      · right; subst hjeq; rw [List.getD_eq_getElem _ _ hj_lt] at hv; exact hv
      · left; exact ⟨j, ⟨h1, by wr_omega⟩, hv⟩
  · have hd_eq : d = s.jHi - s.jLo := by wr_omega
    subst hd_eq
    have hhi_eq : s.jLo + (s.jHi - s.jLo) = s.jHi := by wr_omega
    rw [hhi_eq] at hinv_1 hinv_4 ⊢
    simp only [show slice.take (s.jHi - s.jLo) = slice by exact List.take_of_length_le (by wr_omega),
      show slice.drop (s.jHi - s.jLo) = [] by exact List.drop_eq_nil_of_le (by wr_omega),
      List.flatMap_nil, Assn.list_nil]
    sep_step; sep_step
    have henc : (outPtr ↦ out.length) * Assn.list (outPtr + 1) out =
        Assn.list outPtr (encList out) := by rw [encList, Assn.list_cons]
    sep_apply henc
    rw [show outPtr + 1 + out.length = outPtr + (1 + out.length) by wr_omega,
      show s.outCap - 1 - out.length = s.outCap - (1 + out.length) by wr_omega]
    sep_run
  · simp [l71BagsSliceLen]; sep_entail
  · simp [l71BagsSliceLen]
  · intro v hv; exact le_of_lt (hstLt v hv)
  · intro v hv; have := hstLt v hv; simp only [List.not_mem_nil, iff_false]; wr_omega

/-- Emit `encLists bags'` at `outPtr` for all surviving society vertices `r = 0..k-1`, storing the
updated `tick` in `mem[infoPtr]` and returning `outEnd = outPtr + (encLists bags').length`. -/
wram_def l71EmitMergedBags (rangeBagP : ℕ)
    (bagsPtr, sLen, survIdxBuf, k, markZ, stampPtr, tick, outPtr, infoPtr) {
  mem[outPtr] := k
  outCur := outPtr + 1
  bagPtr := bagsPtr + 1
  j := 0
  r := 0
  while r < k {
    if r + 1 < k {
      jHi := mem[survIdxBuf + r] + 1
    } else {
      jHi := sLen
    }
    tick := tick + 1
    bCnt := rangeBagP(bagPtr, j, jHi, markZ, stampPtr, tick, outCur, infoPtr)
    bagPtr := mem[infoPtr]
    outCur := outCur + 1 + bCnt
    j := jHi
    jHi := 0
    bCnt := 0
    r := r + 1
  }
  mem[infoPtr] := tick
  return outCur
}

structure L71EmitMergedBagsInput where
  W : Vortex
  markZ : List ℕ
  Z : Finset ℕ
  stamp : List ℕ
  tick : ℕ
  outCap : ℕ

def l71EmitMergedBagsSpec (w : ℕ) : Spec L71EmitMergedBagsInput where
  pre := fun s args => ⨆ (bPtr : ℕ) (siPtr : ℕ) (mzPtr : ℕ) (stPtr : ℕ) (outPtr : ℕ) (infoPtr : ℕ),
    let sIdx := survIdxL s.W s.markZ
    ⌜args = [bPtr, s.W.sites.length, siPtr, sIdx.length, mzPtr, stPtr, s.tick, outPtr, infoPtr] ∧
      s.W.bags.length = s.W.sites.length ∧
      s.stamp.length = s.markZ.length ∧
      (∀ b ∈ s.W.bags, ∀ v ∈ b, v < s.markZ.length) ∧
      (∀ v < s.markZ.length, s.markZ.getD v 0 ≠ 0 ↔ v ∈ s.Z) ∧
      (∀ v < s.markZ.length, s.stamp.getD v 0 ≤ s.tick) ∧
      1 + (s.W.bags.flatMap encList).length ≤ s.outCap ∧
      bPtr + 1 + (s.W.bags.flatMap encList).length < 2 ^ w ∧
      siPtr + sIdx.length < 2 ^ w ∧
      mzPtr + s.markZ.length < 2 ^ w ∧
      stPtr + s.markZ.length < 2 ^ w ∧
      outPtr + s.outCap < 2 ^ w ∧
      infoPtr + 1 < 2 ^ w ∧ s.tick + sIdx.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list bPtr (encLists s.W.bags) *
    Assn.list siPtr sIdx *
    Assn.list mzPtr s.markZ *
    Assn.list stPtr s.stamp *
    Assn.block outPtr s.outCap *
    Assn.block infoPtr 1
  post := fun s args outEnd => ⨆ (bPtr : ℕ) (siPtr : ℕ) (mzPtr : ℕ) (stPtr : ℕ) (outPtr : ℕ)
      (infoPtr : ℕ) (stamp' : List ℕ) (bags' : List (List ℕ)),
    let sIdx := survIdxL s.W s.markZ
    ⌜args = [bPtr, s.W.sites.length, siPtr, sIdx.length, mzPtr, stPtr, s.tick, outPtr, infoPtr] ∧
      outEnd = outPtr + (encLists bags').length ∧
      (encLists bags').length ≤ 1 + (s.W.bags.flatMap encList).length ∧
      bags'.length = sIdx.length ∧
      (∀ r (hr : r < bags'.length),
        (bags'[r]'hr).Nodup ∧ (bags'[r]'hr).toFinset = mergedBagL s.W s.markZ s.Z r) ∧
      stamp'.length = s.markZ.length ∧
      (∀ v < s.markZ.length, stamp'.getD v 0 ≤ s.tick + sIdx.length)⌝ *
    Assn.list bPtr (encLists s.W.bags) *
    Assn.list siPtr sIdx *
    Assn.list mzPtr s.markZ *
    Assn.list stPtr stamp' *
    Assn.list outPtr (encLists bags') *
    Assn.block outEnd (s.outCap - (encLists bags').length) *
    (infoPtr ↦ s.tick + sIdx.length)

private lemma l71_blockLo_eq_zero (W : Vortex) (markZ : List ℕ) :
    blockLoL W markZ 0 = 0 := by simp [blockLoL]

private lemma l71_blockHi_eq_nextLo (W : Vortex) (markZ : List ℕ) {r : ℕ}
    (hr : r + 1 < (survIdxL W markZ).length) :
    blockHiL W markZ r = blockLoL W markZ (r + 1) := by
  have hr' : r < (survIdxL W markZ).length := by wr_omega
  unfold blockHiL blockLoL; simp [hr, hr']

private lemma l71_blockLo_le_hi (W : Vortex) (markZ : List ℕ) {r : ℕ}
    (hr : r < (survIdxL W markZ).length) :
    blockLoL W markZ r ≤ blockHiL W markZ r ∧ blockHiL W markZ r ≤ W.sites.length := by
  have h1 : ∀ a b (ha : a < (survIdxL W markZ).length) (hb : b < (survIdxL W markZ).length), a < b →
      (survIdxL W markZ)[a]'ha < (survIdxL W markZ)[b]'hb := by
    intro a b ha hb hab
    have hp : (survIdxL W markZ).Pairwise (· < ·) := by
      unfold survIdxL
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij
    exact (List.pairwise_iff_getElem.mp hp) a b ha hb hab
  have hlt : ∀ a (ha : a < (survIdxL W markZ).length), (survIdxL W markZ)[a]'ha < W.sites.length := by
    intro a ha; exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem ha)).1
  unfold blockLoL blockHiL
  split_ifs with h0 h1' h2' h3' <;> try wr_omega
  · exact ⟨Nat.zero_le _, Nat.succ_le_of_lt (hlt r hr)⟩
  · have := h1 (r - 1) r (by wr_omega) hr (by wr_omega)
    exact ⟨Nat.succ_le_succ (Nat.le_of_lt this), Nat.succ_le_of_lt (hlt r hr)⟩
  · exact ⟨Nat.succ_le_of_lt (hlt (r - 1) (by wr_omega)), le_rfl⟩

private lemma l71_bags_slice_split (bags : List (List ℕ)) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (_hc : c ≤ bags.length) :
    ((bags.drop a).take (c - a)) =
      ((bags.drop a).take (b - a)) ++ ((bags.drop b).take (c - b)) := by
  have h1 : c - a = (b - a) + (c - b) := by wr_omega
  rw [h1, List.take_add, List.drop_drop, show a + (b - a) = b by wr_omega]

set_option maxHeartbeats 800000 in
theorem l71EmitMergedBags_meets {w : ℕ} {p : Program} {f rangeBagP : ℕ}
    (hp : p.procs[f]? = some (l71EmitMergedBags rangeBagP))
    (hrange : Meets w p rangeBagP ((l71EmitMergedBagRangeSpec w).withCost fun s _ =>
      100 * l71BagsSliceLen s.bags s.jLo s.jHi + 80 * (s.jHi - s.jLo) + 60)) :
    Meets w p f ((l71EmitMergedBagsSpec w).withCost fun s _ =>
      250 * (s.W.bags.flatMap encList).length + 220 * s.W.sites.length + 100) := by
  sep_enter s with hblen hstL hbLt hZiff hstLe hcap hbF hsiF hmF hstF houtF hinfoF htkF hw1
  wr_set sIdx := survIdxL s.W s.markZ
  wr_set k := sIdx.length
  wr_set totBag := (s.W.bags.flatMap encList).length
  have hk_le : k ≤ s.W.sites.length := (List.length_filter_le _ _).trans (by simp)
  have hcurJ : ∀ r, r ≤ k →
      let jPos := if r = 0 then 0 else if r < k then blockLoL s.W s.markZ r else s.W.sites.length
      jPos ≤ s.W.sites.length := fun r hr => by
    dsimp only
    split_ifs with h0 hlt
    · exact Nat.zero_le _
    · exact (l71_blockLo_le_hi s.W s.markZ hlt).1.trans (l71_blockLo_le_hi s.W s.markZ hlt).2
    · exact le_rfl
  wr_set jAt : ℕ → ℕ := fun r =>
    if r = 0 then 0 else if r < k then blockLoL s.W s.markZ r else s.W.sites.length
  have hjAt_step : ∀ r, r < k → jAt r = blockLoL s.W s.markZ r ∧ jAt (r + 1) = blockHiL s.W s.markZ r := by
    intro r hr
    constructor
    · dsimp [jAt]; by_cases h0 : r = 0
      · subst h0; simp [l71_blockLo_eq_zero]
      · simp [h0, hr]
    · dsimp [jAt]; by_cases h1 : r + 1 < k
      · simp [h1, l71_blockHi_eq_nextLo s.W s.markZ h1]
      · have h1' : ¬ r + 1 < (survIdxL s.W s.markZ).length := h1
        simp [h1, h1', blockHiL]
  rw [show s.outCap = 1 + (s.outCap - 1) by wr_omega]
  sep_apply l71_block_split outPtr 1 (s.outCap - 1)
  sep_apply l71_list_of_block outPtr 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨z0, rfl⟩
  sep_apply Assn.list_singleton outPtr z0
  sep_apply (show Assn.list bPtr (encLists s.W.bags) =
      (bPtr ↦ s.W.bags.length) * Assn.list (bPtr + 1) (s.W.bags.flatMap encList) by
    rw [encLists, Assn.list_cons])
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hbg0 : Assn.list (bPtr + 1) (s.W.bags.flatMap encList) =
      Assn.list (bPtr + 1) ((s.W.bags.take (jAt 0)).flatMap encList) *
      Assn.list (bPtr + 1 + l71BagsSliceLen s.W.bags 0 (jAt 0))
        ((s.W.bags.drop (jAt 0)).flatMap encList) := by
    simp [jAt, l71BagsSliceLen]
  sep_apply hbg0
  sep_while (fun st : ℕ × List ℕ × List (List ℕ) =>
      let r := st.1; let stm := st.2.1; let bgs := st.2.2
      let j := jAt r
      let bOff := l71BagsSliceLen s.W.bags 0 j
      let outLen := (bgs.flatMap encList).length
      ⟨[bPtr, s.W.sites.length, siPtr, k, mzPtr, stPtr, s.tick + r, outPtr, infoPtr,
        outPtr + 1 + outLen, bPtr + 1 + bOff, j, r, 0, 0],
        r ≤ k ∧ bgs.length = r ∧ outLen ≤ bOff ∧
          (∀ i (hi : i < bgs.length), (bgs[i]'hi).Nodup ∧
            (bgs[i]'hi).toFinset = mergedBagL s.W s.markZ s.Z i) ∧
          stm.length = s.markZ.length ∧
          (∀ v < s.markZ.length, stm.getD v 0 ≤ s.tick + r),
        100 * (totBag - bOff) + 80 * (s.W.sites.length - j) + 120 * (k - r) + 30,
        [(bPtr ↦ s.W.bags.length),
         (outPtr ↦ k),
         Assn.list (bPtr + 1) ((s.W.bags.take j).flatMap encList),
         Assn.list (bPtr + 1 + bOff) ((s.W.bags.drop j).flatMap encList),
         Assn.list siPtr sIdx,
         Assn.list mzPtr s.markZ,
         Assn.list stPtr stm,
         Assn.list (outPtr + 1) (bgs.flatMap encList),
         Assn.block (outPtr + 1 + outLen) (s.outCap - 1 - outLen),
         Assn.block infoPtr 1]⟩)
    (fun st => k - st.1)
    from (0, s.stamp, []) with ⟨r, stm, bgs⟩
  · have hr_lt : r < k := hcond
    obtain ⟨hj_lo, hj_hi⟩ := hjAt_step r hr_lt
    obtain ⟨hlo_le_hi, hhi_le_s⟩ := l71_blockLo_le_hi s.W s.markZ hr_lt
    wr_set jLo := jAt r
    wr_set jHi := jAt (r + 1)
    have hj_ord : jLo ≤ jHi ∧ jHi ≤ s.W.bags.length := by rw [hj_lo, hj_hi, hblen]; exact ⟨hlo_le_hi, hhi_le_s⟩
    wr_set bOff := l71BagsSliceLen s.W.bags 0 jLo
    wr_set slLen := l71BagsSliceLen s.W.bags jLo jHi
    wr_set bOff' := l71BagsSliceLen s.W.bags 0 jHi
    have hbOff_next : bOff' = bOff + slLen := by
      unfold bOff' bOff slLen l71BagsSliceLen
      have hsp := l71_bags_slice_split s.W.bags (Nat.zero_le jLo) hj_ord.1 hj_ord.2
      simp only [List.drop_zero, Nat.sub_zero] at hsp ⊢
      rw [hsp, List.flatMap_append, List.length_append]
    have hbOff'_le : bOff' ≤ totBag := by
      unfold bOff' l71BagsSliceLen totBag
      simp only [List.drop_zero, Nat.sub_zero]
      have hsp := List.take_append_drop jHi s.W.bags
      conv_rhs => rw [← hsp, List.flatMap_append, List.length_append]
      wr_omega
    have hjHi_val : (if r + 1 < k then sIdx[r]'(by wr_omega) + 1 else s.W.sites.length) = jHi := by
      rw [hj_hi]; unfold blockHiL; split_ifs with h <;> rfl
    have hdrop_split : (s.W.bags.drop jLo).flatMap encList =
        ((s.W.bags.drop jLo).take (jHi - jLo)).flatMap encList ++
        (s.W.bags.drop jHi).flatMap encList := by
      conv_lhs => rw [← List.take_append_drop (jHi - jLo) (s.W.bags.drop jLo)]
      rw [List.drop_drop, Nat.add_sub_of_le hj_ord.1, List.flatMap_append]
    sep_apply (show Assn.list (bPtr + 1 + bOff) ((s.W.bags.drop jLo).flatMap encList) =
        Assn.list (bPtr + 1 + bOff) (((s.W.bags.drop jLo).take (jHi - jLo)).flatMap encList) *
        Assn.list (bPtr + 1 + bOff + slLen) ((s.W.bags.drop jHi).flatMap encList) by
      rw [hdrop_split, Assn.list_append]; rfl)
    -- Step the `if r + 1 < k` to compute `jHi`
    have h1_plus_vsum : 1 + l71BagsVertSum s.W.bags jLo jHi ≤ slLen := by
      have hne : jLo < jHi := by
        rw [hj_lo, hj_hi]
        have hlt_s : (survIdxL s.W s.markZ)[r]'hr_lt < s.W.sites.length :=
          List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hr_lt)).1
        have hp : (survIdxL s.W s.markZ).Pairwise (· < ·) := by
          unfold survIdxL; refine List.Pairwise.filter _ ?_
          rw [List.pairwise_iff_getElem]; intro i1 i2 _ _ hij; simpa using hij
        unfold blockLoL blockHiL
        have hr_lt' : r < (survIdxL s.W s.markZ).length := hr_lt
        have hr1 : r = 0 ∨ r - 1 < (survIdxL s.W s.markZ).length := by wr_omega
        split_ifs with h0 h1 h2 h3
        · wr_omega
        · wr_omega
        · have := (List.pairwise_iff_getElem.mp hp) (r - 1) r (by wr_omega) hr_lt (by wr_omega); wr_omega
        · have := (List.pairwise_iff_getElem.mp hp) (r - 1) r (by wr_omega) hr_lt (by wr_omega); wr_omega
        · wr_omega
        · wr_omega
      have hne_sl : 1 ≤ ((s.W.bags.drop jLo).take (jHi - jLo)).length := by simp; wr_omega
      have hgen : ∀ l : List (List ℕ), 1 ≤ l.length →
          1 + (l.map List.length).sum ≤ (l.flatMap encList).length := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, encList, List.length_append, List.length_cons]
          have h0 : (xs.map List.length).sum ≤ (xs.flatMap encList).length := by
            clear * -; induction xs with
            | nil => simp
            | cons y ys ihy => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, encList,
                List.length_append, List.length_cons]; wr_omega
          wr_omega
      exact hgen _ hne_sl
    have hcap_rem : 1 + l71BagsVertSum s.W.bags jLo jHi ≤ s.outCap - 1 - (bgs.flatMap encList).length := by wr_omega
    have hst_lt_next : ∀ v < s.markZ.length, stm.getD v 0 < s.tick + r + 1 := fun v hv => by
      have := hinv_5 v hv; wr_omega
    -- Compute `jHi` via `if r + 1 < k`
    sep_step -- if r + 1 < k
    · have hjHi_e : sIdx[r]'(by wr_omega) + 1 = jHi := by rw [← hjHi_val, ite_eq_left hcond_1]
      sep_step with hj_eq; rw [hjHi_e] at hj_eq; subst hj_eq
      sep_step -- tick := tick + 1
      sep_step from ⟨s.W.bags, jLo, jHi, s.markZ, s.Z, stm, s.tick + r + 1,
          s.outCap - 1 - (bgs.flatMap encList).length⟩
        with hbCnt_eq hbg'_le hbg'_nd hbg'_fin hst'_l hst'_le
      subst hbCnt_eq
      sep_step with hbp_eq; subst hbp_eq
      sep_step; subst houtCur; sep_step; sep_step; sep_step
      have hinfo_b : (infoPtr ↦ bPtr + 1 + bOff + slLen) ≤ Assn.block infoPtr 1 := by
        simpa [Assn.list_singleton] using (Assn.list_le_block (a := infoPtr) (l := [bPtr + 1 + bOff + slLen]) rfl)
      sep_apply hinfo_b
      have htk_b : ((s.W.bags.take jLo).flatMap encList).length = bOff := by
        simp [bOff, l71BagsSliceLen]
      have hjoin_in : Assn.list (bPtr + 1) ((s.W.bags.take jLo).flatMap encList) *
          Assn.list (bPtr + 1 + bOff) (((s.W.bags.drop jLo).take (jHi - jLo)).flatMap encList) =
          Assn.list (bPtr + 1) ((s.W.bags.take jHi).flatMap encList) := by
        have hsp := l71_bags_slice_split s.W.bags (Nat.zero_le jLo) hj_ord.1 hj_ord.2
        simp only [List.drop_zero, Nat.sub_zero] at hsp
        rw [hsp, List.flatMap_append, Assn.list_append, htk_b]
      have hjoin_out : Assn.list (outPtr + 1) (bgs.flatMap encList) *
          Assn.list (outPtr + 1 + (bgs.flatMap encList).length) (encList bag') =
          Assn.list (outPtr + 1) ((bgs ++ [bag']).flatMap encList) := by
        rw [List.flatMap_append, List.flatMap_singleton, Assn.list_append]
      sep_apply hjoin_in; sep_apply hjoin_out
      rw [show bPtr + 1 + bOff + slLen = bPtr + 1 + bOff' by wr_omega,
        show outPtr + 1 + (bgs.flatMap encList).length + 1 + bag'.length =
          outPtr + 1 + ((bgs ++ [bag']).flatMap encList).length by
          rw [List.flatMap_append, List.flatMap_singleton, List.length_append, encList, List.length_cons]; wr_omega,
        show outPtr + 1 + (bgs.flatMap encList).length + (1 + bag'.length) =
          outPtr + 1 + ((bgs ++ [bag']).flatMap encList).length by
          rw [List.flatMap_append, List.flatMap_singleton, List.length_append, encList, List.length_cons]; wr_omega,
        show s.outCap - 1 - (bgs.flatMap encList).length - (1 + bag'.length) =
          s.outCap - 1 - ((bgs ++ [bag']).flatMap encList).length by
          rw [List.flatMap_append, List.flatMap_singleton, List.length_append, encList, List.length_cons]; wr_omega]
      sep_step
      · rw [show l71BagsSliceLen s.W.bags 0 (jAt (r + 1)) = bOff + slLen from hbOff_next,
          show l71BagsSliceLen s.W.bags jLo jHi = slLen from rfl,
          show jAt (r + 1) = jHi from rfl]; wr_omega
      · rw [List.flatMap_append, List.flatMap_singleton, List.length_append, encList, List.length_cons,
          show l71BagsSliceLen s.W.bags 0 (jAt (r + 1)) = bOff + slLen from hbOff_next]; wr_omega
      · intro i hi
        by_cases hir : i < r
        · rw [List.getElem_append_left (by wr_omega)]; exact hinv_3 i (by wr_omega)
        · have hieq : i = r := by simp [hinv_1] at hi; wr_omega
          subst hieq
          rw [List.getElem_append_right (by wr_omega)]
          simp only [hinv_1, Nat.sub_self, List.getElem_singleton]
          refine ⟨hbg'_nd, ?_⟩
          rw [hbg'_fin, hj_lo, hj_hi]; rfl
    · have hjHi_e : s.W.sites.length = jHi := by rw [← hjHi_val, ite_eq_right (by wr_omega)]
      sep_step with hj_eq; rw [hjHi_e] at hj_eq; subst hj_eq
      sep_step -- tick := tick + 1
      sep_step from ⟨s.W.bags, jLo, jHi, s.markZ, s.Z, stm, s.tick + r + 1,
          s.outCap - 1 - (bgs.flatMap encList).length⟩
        with hbCnt_eq hbg'_le hbg'_nd hbg'_fin hst'_l hst'_le
      subst hbCnt_eq
      sep_step with hbp_eq; subst hbp_eq
      sep_step; subst houtCur; sep_step; sep_step; sep_step
      have hinfo_b : (infoPtr ↦ bPtr + 1 + bOff + slLen) ≤ Assn.block infoPtr 1 := by
        simpa [Assn.list_singleton] using (Assn.list_le_block (a := infoPtr) (l := [bPtr + 1 + bOff + slLen]) rfl)
      sep_apply hinfo_b
      have htk_b : ((s.W.bags.take jLo).flatMap encList).length = bOff := by
        simp [bOff, l71BagsSliceLen]
      have hjoin_in : Assn.list (bPtr + 1) ((s.W.bags.take jLo).flatMap encList) *
          Assn.list (bPtr + 1 + bOff) (((s.W.bags.drop jLo).take (jHi - jLo)).flatMap encList) =
          Assn.list (bPtr + 1) ((s.W.bags.take jHi).flatMap encList) := by
        have hsp := l71_bags_slice_split s.W.bags (Nat.zero_le jLo) hj_ord.1 hj_ord.2
        simp only [List.drop_zero, Nat.sub_zero] at hsp
        rw [hsp, List.flatMap_append, Assn.list_append, htk_b]
      have hjoin_out : Assn.list (outPtr + 1) (bgs.flatMap encList) *
          Assn.list (outPtr + 1 + (bgs.flatMap encList).length) (encList bag') =
          Assn.list (outPtr + 1) ((bgs ++ [bag']).flatMap encList) := by
        rw [List.flatMap_append, List.flatMap_singleton, Assn.list_append]
      sep_apply hjoin_in; sep_apply hjoin_out
      rw [show bPtr + 1 + bOff + slLen = bPtr + 1 + bOff' by wr_omega,
        show outPtr + 1 + (bgs.flatMap encList).length + 1 + bag'.length =
          outPtr + 1 + ((bgs ++ [bag']).flatMap encList).length by
          rw [List.flatMap_append, List.flatMap_singleton, List.length_append, encList, List.length_cons]; wr_omega,
        show outPtr + 1 + (bgs.flatMap encList).length + (1 + bag'.length) =
          outPtr + 1 + ((bgs ++ [bag']).flatMap encList).length by
          rw [List.flatMap_append, List.flatMap_singleton, List.length_append, encList, List.length_cons]; wr_omega,
        show s.outCap - 1 - (bgs.flatMap encList).length - (1 + bag'.length) =
          s.outCap - 1 - ((bgs ++ [bag']).flatMap encList).length by
          rw [List.flatMap_append, List.flatMap_singleton, List.length_append, encList, List.length_cons]; wr_omega]
      sep_step
      · rw [show l71BagsSliceLen s.W.bags 0 (jAt (r + 1)) = bOff + slLen from hbOff_next,
          show l71BagsSliceLen s.W.bags jLo jHi = slLen from rfl,
          show jAt (r + 1) = jHi from rfl]; wr_omega
      · rw [List.flatMap_append, List.flatMap_singleton, List.length_append, encList, List.length_cons,
          show l71BagsSliceLen s.W.bags 0 (jAt (r + 1)) = bOff + slLen from hbOff_next]; wr_omega
      · intro i hi
        by_cases hir : i < r
        · rw [List.getElem_append_left (by wr_omega)]; exact hinv_3 i (by wr_omega)
        · have hieq : i = r := by simp [hinv_1] at hi; wr_omega
          subst hieq
          rw [List.getElem_append_right (by wr_omega)]
          simp only [hinv_1, Nat.sub_self, List.getElem_singleton]
          refine ⟨hbg'_nd, ?_⟩
          rw [hbg'_fin, hj_lo, hj_hi]; rfl
  · have hr_eq : r = k := by wr_omega
    subst hr_eq
    -- Reassemble `s.W.bags.flatMap encList`
    have htk_len : ((s.W.bags.take (jAt k)).flatMap encList).length = l71BagsSliceLen s.W.bags 0 (jAt k) := by
      simp [l71BagsSliceLen]
    have hrejoin : Assn.list (bPtr + 1) ((s.W.bags.take (jAt k)).flatMap encList) *
        Assn.list (bPtr + 1 + l71BagsSliceLen s.W.bags 0 (jAt k)) ((s.W.bags.drop (jAt k)).flatMap encList) =
        Assn.list (bPtr + 1) (s.W.bags.flatMap encList) := by
      rw [← htk_len, ← Assn.list_append, ← List.flatMap_append, List.take_append_drop]
    sep_apply hrejoin
    sep_apply (show (bPtr ↦ s.W.bags.length) * Assn.list (bPtr + 1) (s.W.bags.flatMap encList) =
        Assn.list bPtr (encLists s.W.bags) by rw [encLists, Assn.list_cons])
    sep_apply l71_list_of_block infoPtr 1
    rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zi, rfl⟩
    sep_apply Assn.list_singleton infoPtr zi
    sep_step -- mem[infoPtr] := tick
    have henc : (outPtr ↦ k) * Assn.list (outPtr + 1) (bgs.flatMap encList) =
        Assn.list outPtr (encLists bgs) := by rw [encLists, Assn.list_cons, hinv_1]
    sep_apply henc
    have hbOff_le_tot : l71BagsSliceLen s.W.bags 0 (jAt k) ≤ totBag := by
      unfold l71BagsSliceLen totBag; simp only [List.drop_zero, Nat.sub_zero]
      have hsp := List.take_append_drop (jAt k) s.W.bags
      conv_rhs => rw [← hsp, List.flatMap_append, List.length_append]
      wr_omega
    have hel : (encLists bgs).length = 1 + (bgs.flatMap encList).length := by simp [encLists]; wr_omega
    have hjk_le : jAt k ≤ s.W.sites.length := hcurJ k le_rfl
    rw [show outPtr + 1 + (bgs.flatMap encList).length = outPtr + (encLists bgs).length by wr_omega,
      show s.outCap - 1 - (bgs.flatMap encList).length = s.outCap - (encLists bgs).length by wr_omega]
    sep_run
  · simp [jAt, l71BagsSliceLen]; sep_entail

/-! ## 5. `l71EmitOneVortex` and `l71EmitAllVortices` -/

/-- Emit one surviving vortex `W'` at `outPtr`, storing updated `tick` in `mem[infoPtr]` and
returning `outEnd = outPtr + W'.encode.length`. -/
wram_def l71EmitOneVortex (skipP sitesP vertsP edgesP bagsP : ℕ)
    (vp, markZ, gVortFPtr, vfLo, vfHi, keepPtr, faceVal, stampPtr, tick, survIdxBuf, outPtr, infoPtr) {
  tmp := skipP(vp, infoPtr)
  vPtr := mem[infoPtr]
  ePtr := mem[infoPtr + 1]
  bPtr := mem[infoPtr + 2]
  sLen := mem[vp]
  vLen := mem[vPtr]
  k := sitesP(vp + 1, sLen, markZ, survIdxBuf, outPtr)
  cur := outPtr + 1 + k
  tick := tick + 1
  vCnt := vertsP(vPtr + 1, vLen, markZ, stampPtr, tick, cur)
  cur := cur + 1 + vCnt
  eCnt := edgesP(gVortFPtr + 2, vfLo, vfHi, keepPtr, cur)
  cur := cur + 1 + eCnt + eCnt
  cur := bagsP(bPtr, sLen, survIdxBuf, k, markZ, stampPtr, tick, cur, infoPtr)
  mem[cur] := faceVal
  return cur + 1
}

structure L71EmitOneVortexInput where
  W : Vortex
  markZ : List ℕ
  Z : Finset ℕ
  GvF : Graph
  vfLo : ℕ
  vfHi : ℕ
  keep : List ℕ
  faceVal : ℕ
  stamp : List ℕ
  tick : ℕ
  outCap : ℕ

def l71EmitOneVortexSpec (w : ℕ) : Spec L71EmitOneVortexInput where
  pre := fun s args => ⨆ (vp : ℕ) (mzPtr : ℕ) (gvfPtr : ℕ) (kPtr : ℕ) (stPtr : ℕ)
      (siPtr : ℕ) (outPtr : ℕ) (infoPtr : ℕ),
    ⌜args = [vp, mzPtr, gvfPtr, s.vfLo, s.vfHi, kPtr, s.faceVal, stPtr, s.tick, siPtr, outPtr, infoPtr] ∧
      s.W.bags.length = s.W.sites.length ∧
      (∀ v ∈ s.W.sites, v < s.markZ.length) ∧
      (∀ v ∈ s.W.verts, v < s.markZ.length) ∧
      (∀ b ∈ s.W.bags, ∀ v ∈ b, v < s.markZ.length) ∧
      (∀ v < s.markZ.length, s.markZ.getD v 0 ≠ 0 ↔ v ∈ s.Z) ∧
      s.stamp.length = s.markZ.length ∧
      (∀ v < s.markZ.length, s.stamp.getD v 0 ≤ s.tick) ∧
      s.vfLo ≤ s.vfHi ∧ s.vfHi ≤ s.GvF.m ∧ s.keep.length = s.GvF.m ∧
      s.vfHi - s.vfLo ≤ s.W.edges.length ∧
      s.W.encode.length ≤ s.outCap ∧
      vp + s.W.encode.length < 2 ^ w ∧
      mzPtr + s.markZ.length < 2 ^ w ∧
      gvfPtr + s.GvF.encode.length < 2 ^ w ∧
      kPtr + s.GvF.m < 2 ^ w ∧
      stPtr + s.markZ.length < 2 ^ w ∧
      siPtr + s.W.sites.length < 2 ^ w ∧
      outPtr + s.outCap < 2 ^ w ∧
      infoPtr + 4 < 2 ^ w ∧
      s.tick + 1 + (survIdxL s.W s.markZ).length + 1 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list vp s.W.encode *
    Assn.list mzPtr s.markZ *
    Assn.list gvfPtr s.GvF.encode *
    Assn.list kPtr s.keep *
    Assn.list stPtr s.stamp *
    Assn.block siPtr s.W.sites.length *
    Assn.block outPtr s.outCap *
    Assn.block infoPtr 4
  post := fun s args outEnd => ⨆ (vp : ℕ) (mzPtr : ℕ) (gvfPtr : ℕ) (kPtr : ℕ) (stPtr : ℕ)
      (siPtr : ℕ) (outPtr : ℕ) (infoPtr : ℕ) (stamp' : List ℕ) (W' : Vortex),
    ⌜args = [vp, mzPtr, gvfPtr, s.vfLo, s.vfHi, kPtr, s.faceVal, stPtr, s.tick, siPtr, outPtr, infoPtr] ∧
      outEnd = outPtr + W'.encode.length ∧
      W'.encode.length ≤ s.W.encode.length ∧
      W'.sites = s.W.sites.filter (fun v => decide (s.markZ.getD v 0 = 0)) ∧
      W'.verts.Nodup ∧ W'.verts.toFinset = s.W.verts.toFinset \ s.Z ∧
      W'.edges = l71MarkedSlice s.GvF.edges s.keep s.vfLo s.vfHi ∧
      W'.bags.length = (survIdxL s.W s.markZ).length ∧
      (∀ r (hr : r < W'.bags.length),
        (W'.bags[r]'hr).Nodup ∧ (W'.bags[r]'hr).toFinset = mergedBagL s.W s.markZ s.Z r) ∧
      W'.face = s.faceVal ∧
      stamp'.length = s.markZ.length ∧
      (∀ v < s.markZ.length, stamp'.getD v 0 ≤ s.tick + 1 + (survIdxL s.W s.markZ).length)⌝ *
    Assn.list vp s.W.encode *
    Assn.list mzPtr s.markZ *
    Assn.list gvfPtr s.GvF.encode *
    Assn.list kPtr s.keep *
    Assn.list stPtr stamp' *
    Assn.block siPtr s.W.sites.length *
    Assn.list outPtr W'.encode *
    Assn.block outEnd (s.outCap - W'.encode.length) *
    (infoPtr ↦ s.tick + 1 + (survIdxL s.W s.markZ).length) * Assn.block (infoPtr + 1) 3

theorem l71EmitOneVortex_meets {w : ℕ} {p : Program} {f skipP sitesP vertsP edgesP bagsP : ℕ}
    (hp : p.procs[f]? = some (l71EmitOneVortex skipP sitesP vertsP edgesP bagsP))
    (hskip : Meets w p skipP ((l71SkipVortexSpec w).withCost fun W _ => 50 * W.bags.length + 95))
    (hsites : Meets w p sitesP ((l71EmitSitesSpec w).withCost fun s _ => 75 * s.W.sites.length + 40))
    (hverts : Meets w p vertsP ((l71EmitDedupVertsSpec w).withCost fun s _ => 85 * s.verts.length + 40))
    (hedges : Meets w p edgesP ((l71EmitKeptEdgesSpec w).withCost fun s _ => 95 * (s.hi - s.lo) + 40))
    (hbags : Meets w p bagsP ((l71EmitMergedBagsSpec w).withCost fun s _ =>
      250 * (s.W.bags.flatMap encList).length + 220 * s.W.sites.length + 100)) :
    Meets w p f ((l71EmitOneVortexSpec w).withCost fun s _ =>
      600 * s.W.encode.length + 420) := by
  sep_enter s with hblen hsLt hvLt hbLt hZiff hstL hstLe hvLo hvHi hkL hvLe hcap
    hvpF hmF hgvfF hkF hstF hsiF houtF hinfoF htkF hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hWlen := l71_vortex_encode_len_eq s.W
  sep_step from s.W with htmp_eq; subst htmp_eq
  sep_step with hvPtr_eq; subst hvPtr_eq
  sep_step with hePtr_eq; subst hePtr_eq
  sep_step with hbPtr_eq; subst hbPtr_eq
  -- Fold `infoPtr` back to `Assn.block infoPtr 1 * Assn.block (infoPtr + 1) 3`
  have hinfo_13 : (infoPtr ↦ vp + 1 + s.W.sites.length) *
      (infoPtr + 1 ↦ vp + 1 + s.W.sites.length + 1 + s.W.verts.length) *
      (infoPtr + 2 ↦ vp + 1 + s.W.sites.length + 1 + s.W.verts.length + 1 + (s.W.edges.length + s.W.edges.length)) *
      (infoPtr + 3 ↦ s.W.face) ≤ Assn.block infoPtr 1 * Assn.block (infoPtr + 1) 3 := by
    have h1 : (infoPtr ↦ vp + 1 + s.W.sites.length) ≤ Assn.block infoPtr 1 := by
      simpa [Assn.list_singleton] using (Assn.list_le_block (a := infoPtr) (l := [vp + 1 + s.W.sites.length]) rfl)
    have h3 : Assn.list (infoPtr + 1)
        [vp + 1 + s.W.sites.length + 1 + s.W.verts.length,
         vp + 1 + s.W.sites.length + 1 + s.W.verts.length + 1 + (s.W.edges.length + s.W.edges.length),
         s.W.face] ≤ Assn.block (infoPtr + 1) 3 := Assn.list_le_block rfl
    have h3' : (infoPtr + 1 ↦ vp + 1 + s.W.sites.length + 1 + s.W.verts.length) *
        (infoPtr + 2 ↦ vp + 1 + s.W.sites.length + 1 + s.W.verts.length + 1 + (s.W.edges.length + s.W.edges.length)) *
        (infoPtr + 3 ↦ s.W.face) ≤ Assn.block (infoPtr + 1) 3 := by
      simpa [Assn.list_cons, Assn.list_singleton, mul_assoc] using h3
    exact le_trans (le_of_eq (by ac_rfl)) (Assn.mul_le_mul_of_le h1 h3')
  sep_apply hinfo_13
  sep_apply l71_vortex_encode_split vp s.W
  sep_step with hsl_eq; subst hsl_eq
  sep_step with hvl_eq; subst hvl_eq
  -- Step 1: `l71EmitSites`
  sep_step from ⟨s.W, s.markZ, s.outCap⟩ with hk_eq2 hk_le
  subst hk
  wr_set sites' := s.W.sites.filter fun v => decide (s.markZ.getD v 0 = 0)
  have hs'_le : sites'.length ≤ s.W.sites.length := List.length_filter_le _ _
  sep_step; subst hcur -- cur := outPtr + 1 + k
  sep_step -- tick := tick + 1
  -- Step 2: `l71EmitDedupVerts`
  have hcur1 : outPtr + (1 + sites'.length) = outPtr + 1 + sites'.length := by wr_omega
  rw [hcur1]
  have hst_lt1 : ∀ v < s.markZ.length, s.stamp.getD v 0 < s.tick + 1 := fun v hv => by
    have := hstLe v hv; wr_omega
  sep_step from ⟨s.W.verts, s.markZ, s.Z, s.stamp, s.tick + 1, s.outCap - (1 + sites'.length)⟩
    with hvCnt_eq hv'_le hv'_nd hv'_fin hst1_l hst1_le
  subst hvCnt_eq
  sep_step; subst hcur -- cur := cur + 1 + vCnt
  -- Step 3: `l71EmitKeptEdges`
  sep_apply list_encode_eq gvfPtr s.GvF
  have hgvf2_a : gvfPtr + 1 + 1 = gvfPtr + 2 := by wr_omega
  have hgvf2_fit : gvfPtr + 2 + (s.GvF.m + s.GvF.m) < 2 ^ w := by
    have : s.GvF.encode.length = 2 + 2 * s.GvF.m := by
      unfold Graph.encode encPairs; simp [Graph.m, List.length_flatMap]; wr_omega
    wr_omega
  -- bounds for kept-edges call using edges.length
  have hgvf2_fit' : gvfPtr + 2 + (s.GvF.edges.length + s.GvF.edges.length) < 2 ^ w := hgvf2_fit
  have hk_fit' : kPtr + s.GvF.edges.length < 2 ^ w := by show kPtr + s.GvF.m < 2 ^ w; wr_omega
  rw [hgvf2_a]
  have hcur2 : outPtr + 1 + sites'.length + (1 + verts'.length) =
      outPtr + 1 + sites'.length + 1 + verts'.length := by wr_omega
  rw [hcur2]
  sep_step from ⟨s.GvF.edges, s.keep, s.vfLo, s.vfHi,
      s.outCap - (1 + sites'.length) - (1 + verts'.length)⟩
    with he'_le heCnt_eq
  subst heCnt_eq
  wr_set edges' := l71MarkedSlice s.GvF.edges s.keep s.vfLo s.vfHi
  rw [← hgvf2_a]
  sep_apply (list_encode_eq gvfPtr s.GvF).symm
  sep_step; subst hcur -- cur := cur + 1 + eCnt + eCnt
  -- Step 4: `l71EmitMergedBags`
  wr_set cur3 := outPtr + 1 + sites'.length + 1 + verts'.length + 1 + edges'.length + edges'.length
  have hcur3 : outPtr + 1 + sites'.length + 1 + verts'.length + (1 + (edges'.length + edges'.length)) = cur3 := by
    dsimp [cur3]; wr_omega
  rw [hcur3]
  wr_set bPtr := vp + 1 + s.W.sites.length + 1 + s.W.verts.length + 1 + (s.W.edges.length + s.W.edges.length)
  have hb_enc : (bPtr ↦ s.W.bags.length) * Assn.list (bPtr + 1) (s.W.bags.flatMap encList) =
      Assn.list bPtr (encLists s.W.bags) := by rw [encLists, Assn.list_cons]
  sep_apply hb_enc
  have hsi_fit : siPtr + (survIdxL s.W s.markZ).length < 2 ^ w := by wr_omega
  rw [hk_eq2]
  sep_step from ⟨s.W, s.markZ, s.Z, stamp', s.tick + 1,
      s.outCap - (1 + sites'.length) - (1 + verts'.length) - (1 + (edges'.length + edges'.length))⟩
    with hb'_enc_le hb'_len hb'_spec hst2_l hst2_le houtB_eq
  subst houtB_eq
  sep_apply hb_enc.symm
  sep_apply (l71_vortex_encode_split vp s.W).symm
  -- Fold `survIdxBuf` back to `Assn.block siPtr s.W.sites.length`
  have hsi_blk : Assn.list siPtr (survIdxL s.W s.markZ) *
      Assn.block (siPtr + (survIdxL s.W s.markZ).length) (s.W.sites.length - (survIdxL s.W s.markZ).length) ≤
      Assn.block siPtr s.W.sites.length := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl) ?_
    rw [l71_block_add_eq rfl, show (survIdxL s.W s.markZ).length + (s.W.sites.length - (survIdxL s.W s.markZ).length) =
      s.W.sites.length by wr_omega]
  sep_apply hsi_blk
  -- Step 5: write `faceVal`
  wr_set remCap := s.outCap - (1 + sites'.length) - (1 + verts'.length) -
    (1 + (edges'.length + edges'.length)) - (encLists bags').length
  have hrem_pos : 1 ≤ remCap := by dsimp [remCap]; wr_omega
  rw [show remCap = 1 + (remCap - 1) by wr_omega]
  sep_apply l71_block_split (cur3 + (encLists bags').length) 1 (remCap - 1)
  sep_apply l71_list_of_block (cur3 + (encLists bags').length) 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨zf, rfl⟩
  sep_apply Assn.list_singleton (cur3 + (encLists bags').length) zf
  sep_step -- mem[cur] := faceVal
  let W' : Vortex := ⟨sites', verts', edges', bags', s.faceVal⟩
  have hW'_enc : Assn.list outPtr (encList sites') *
      Assn.list (outPtr + 1 + sites'.length) (encList verts') *
      Assn.list (outPtr + 1 + sites'.length + 1 + verts'.length) (encPairs edges') *
      Assn.list cur3 (encLists bags') *
      (cur3 + (encLists bags').length ↦ s.faceVal) = Assn.list outPtr W'.encode := by
    have h1 : (encList sites').length = 1 + sites'.length := by simp [encList]; wr_omega
    have h2 : (encList verts').length = 1 + verts'.length := by simp [encList]; wr_omega
    have h3 : (encPairs edges').length = 1 + (edges'.length + edges'.length) := by
      have he : (edgeCells edges').length = edges'.length + edges'.length := length_edgeCells edges'
      unfold encPairs
      change (edges'.length :: edgeCells edges').length = 1 + (edges'.length + edges'.length)
      simp [he]; wr_omega
    simp only [W', Vortex.encode, Assn.list_append, Assn.list_singleton, List.length_append,
      h1, h2, h3, cur3]
    rw [show outPtr + (1 + sites'.length) = outPtr + 1 + sites'.length by wr_omega,
      show outPtr + (1 + sites'.length + (1 + verts'.length)) =
        outPtr + 1 + sites'.length + 1 + verts'.length by wr_omega,
      show outPtr + (1 + sites'.length + (1 + verts'.length) + (1 + (edges'.length + edges'.length))) =
        outPtr + 1 + sites'.length + 1 + verts'.length + 1 + edges'.length + edges'.length by wr_omega,
      show outPtr + (1 + sites'.length + (1 + verts'.length) + (1 + (edges'.length + edges'.length)) + (encLists bags').length) =
        outPtr + 1 + sites'.length + 1 + verts'.length + 1 + edges'.length + edges'.length + (encLists bags').length by wr_omega]
  sep_apply hW'_enc
  have hW'_len : W'.encode.length =
      (1 + sites'.length) + (1 + verts'.length) + (1 + (edges'.length + edges'.length)) +
      (encLists bags').length + 1 := by
    have h1 : (encList sites').length = 1 + sites'.length := by simp [encList]; wr_omega
    have h2 : (encList verts').length = 1 + verts'.length := by simp [encList]; wr_omega
    have h3 : (encPairs edges').length = 1 + (edges'.length + edges'.length) := by
      have he : (edgeCells edges').length = edges'.length + edges'.length := length_edgeCells edges'
      unfold encPairs
      change (edges'.length :: edgeCells edges').length = 1 + (edges'.length + edges'.length)
      simp [he]; wr_omega
    simp only [W', Vortex.encode, List.length_append, List.length_singleton, h1, h2, h3]
  have hW'_le : W'.encode.length ≤ s.W.encode.length := by wr_omega
  rw [show cur3 + (encLists bags').length + 1 = outPtr + W'.encode.length by dsimp [cur3]; wr_omega,
    show remCap - 1 = s.outCap - W'.encode.length by dsimp [remCap]; wr_omega]
  have hb_l := l71_vortex_bags_len_le_enc s.W
  have hs_l := l71_vortex_sites_len_le_enc s.W
  have hv_l := l71_vortex_verts_len_le_enc s.W
  have he_l := l71_vortex_edges_len_le_enc s.W
  sep_run

/-- Emit all surviving vortices `k = 0..sCnt-1` sequentially starting at `outPtr`, returning
`outEnd = outPtr + (vortices'.flatMap Vortex.encode).length`. -/
wram_def l71EmitAllVortices (emitOneP : ℕ)
    (survPtrs, sCnt, markZ, gVortFPtr, vfStart, vfEnd, keepPtr, vFaces, stampPtr, survIdxBuf, outPtr, infoPtr) {
  cur := outPtr
  tick := 0
  k := 0
  while k < sCnt {
    vp := mem[survPtrs + k]
    lo := mem[vfStart + k]
    hi := mem[vfEnd + k]
    fv := mem[vFaces + k]
    cur := emitOneP(vp, markZ, gVortFPtr, lo, hi, keepPtr, fv, stampPtr, tick, survIdxBuf, cur, infoPtr)
    tick := mem[infoPtr]
    vp := 0
    lo := 0
    hi := 0
    fv := 0
    k := k + 1
  }
  return cur
}

structure L71EmitAllInput where
  vortices : List Vortex
  survPtrs : List ℕ
  vStart : ℕ
  markZ : List ℕ
  Z : Finset ℕ
  GvF : Graph
  vfStart : List ℕ
  vfEnd : List ℕ
  keep : List ℕ
  vFaces : List ℕ
  stamp0 : List ℕ
  maxSites : ℕ
  outCap : ℕ

def l71EmitAllVorticesSpec (w : ℕ) : Spec L71EmitAllInput where
  pre := fun s args => ⨆ (spPtr : ℕ) (mzPtr : ℕ) (gvfPtr : ℕ) (vfsPtr : ℕ) (vfePtr : ℕ)
      (kPtr : ℕ) (vfPtr : ℕ) (stPtr : ℕ) (siPtr : ℕ) (outPtr : ℕ) (infoPtr : ℕ),
    let survFin := l71SurvFin s.vortices s.markZ
    ⌜args = [spPtr, survFin.length, mzPtr, gvfPtr, vfsPtr, vfePtr, kPtr, vfPtr, stPtr, siPtr, outPtr, infoPtr] ∧
      s.survPtrs.length = survFin.length ∧
      (∀ k : Fin survFin.length, s.survPtrs.getD k.1 0 = s.vStart + l71VortOff s.vortices (survFin[k]).1) ∧
      (∀ W ∈ s.vortices, W.bags.length = W.sites.length ∧ W.sites.length ≤ s.maxSites ∧
        (∀ v ∈ W.sites, v < s.markZ.length) ∧ (∀ v ∈ W.verts, v < s.markZ.length) ∧
        (∀ b ∈ W.bags, ∀ v ∈ b, v < s.markZ.length)) ∧
      (∀ v < s.markZ.length, s.markZ.getD v 0 ≠ 0 ↔ v ∈ s.Z) ∧
      s.vfStart.length = survFin.length ∧ s.vfEnd.length = survFin.length ∧
      s.keep.length = s.GvF.m ∧ s.vFaces.length = survFin.length ∧
      (∀ k : Fin survFin.length,
        s.vfStart.getD k.1 0 ≤ s.vfEnd.getD k.1 0 ∧
        s.vfEnd.getD k.1 0 ≤ s.GvF.m ∧
        s.vfEnd.getD k.1 0 - s.vfStart.getD k.1 0 ≤ (s.vortices[survFin[k]]).edges.length) ∧
      s.stamp0.length = s.markZ.length ∧ (∀ v < s.markZ.length, s.stamp0.getD v 0 = 0) ∧
      (s.vortices.flatMap Vortex.encode).length ≤ s.outCap ∧
      s.vStart + (s.vortices.flatMap Vortex.encode).length < 2 ^ w ∧
      spPtr + survFin.length < 2 ^ w ∧ mzPtr + s.markZ.length < 2 ^ w ∧
      gvfPtr + s.GvF.encode.length < 2 ^ w ∧
      vfsPtr + survFin.length < 2 ^ w ∧ vfePtr + survFin.length < 2 ^ w ∧
      kPtr + s.GvF.m < 2 ^ w ∧ vfPtr + survFin.length < 2 ^ w ∧
      stPtr + s.markZ.length < 2 ^ w ∧ siPtr + s.maxSites < 2 ^ w ∧
      outPtr + s.outCap < 2 ^ w ∧ infoPtr + 4 < 2 ^ w ∧
      survFin.length + (s.vortices.flatMap Vortex.encode).length + 2 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list s.vStart (s.vortices.flatMap Vortex.encode) *
    Assn.list spPtr s.survPtrs *
    Assn.list mzPtr s.markZ *
    Assn.list gvfPtr s.GvF.encode *
    Assn.list vfsPtr s.vfStart *
    Assn.list vfePtr s.vfEnd *
    Assn.list kPtr s.keep *
    Assn.list vfPtr s.vFaces *
    Assn.list stPtr s.stamp0 *
    Assn.block siPtr s.maxSites *
    Assn.block outPtr s.outCap *
    Assn.block infoPtr 4
  post := fun s args outEnd => ⨆ (spPtr : ℕ) (mzPtr : ℕ) (gvfPtr : ℕ) (vfsPtr : ℕ) (vfePtr : ℕ)
      (kPtr : ℕ) (vfPtr : ℕ) (stPtr : ℕ) (siPtr : ℕ) (outPtr : ℕ) (infoPtr : ℕ)
      (stamp' : List ℕ) (vortices' : List Vortex),
    let survFin := l71SurvFin s.vortices s.markZ
    ⌜args = [spPtr, survFin.length, mzPtr, gvfPtr, vfsPtr, vfePtr, kPtr, vfPtr, stPtr, siPtr, outPtr, infoPtr] ∧
      outEnd = outPtr + (vortices'.flatMap Vortex.encode).length ∧
      (vortices'.flatMap Vortex.encode).length ≤ (s.vortices.flatMap Vortex.encode).length ∧
      vortices'.length = survFin.length ∧
      (∀ (k : Fin survFin.length) (hk : k.1 < vortices'.length),
        let W0 := s.vortices[survFin[k]]
        let W' := vortices'[k.1]'hk
        W'.sites = W0.sites.filter (fun v => decide (s.markZ.getD v 0 = 0)) ∧
        W'.verts.Nodup ∧ W'.verts.toFinset = W0.verts.toFinset \ s.Z ∧
        W'.edges = l71MarkedSlice s.GvF.edges s.keep (s.vfStart.getD k.1 0) (s.vfEnd.getD k.1 0) ∧
        W'.bags.length = (survIdxL W0 s.markZ).length ∧
        (∀ r (hr : r < W'.bags.length),
          (W'.bags[r]'hr).Nodup ∧ (W'.bags[r]'hr).toFinset = mergedBagL W0 s.markZ s.Z r) ∧
        W'.face = s.vFaces.getD k.1 0) ∧
      stamp'.length = s.markZ.length⌝ *
    Assn.list s.vStart (s.vortices.flatMap Vortex.encode) *
    Assn.list spPtr s.survPtrs *
    Assn.list mzPtr s.markZ *
    Assn.list gvfPtr s.GvF.encode *
    Assn.list vfsPtr s.vfStart *
    Assn.list vfePtr s.vfEnd *
    Assn.list kPtr s.keep *
    Assn.list vfPtr s.vFaces *
    Assn.list stPtr stamp' *
    Assn.block siPtr s.maxSites *
    Assn.list outPtr (vortices'.flatMap Vortex.encode) *
    Assn.block outEnd (s.outCap - (vortices'.flatMap Vortex.encode).length) *
    Assn.block infoPtr 4

set_option maxHeartbeats 800000 in
theorem l71EmitAllVortices_meets {w : ℕ} {p : Program} {f emitOneP : ℕ}
    (hp : p.procs[f]? = some (l71EmitAllVortices emitOneP))
    (hemit : Meets w p emitOneP ((l71EmitOneVortexSpec w).withCost fun s _ => 600 * s.W.encode.length + 420)) :
    Meets w p f ((l71EmitAllVorticesSpec w).withCost fun s _ =>
      620 * (s.vortices.flatMap Vortex.encode).length + 520 * s.vortices.length + 80) := by
  sep_enter s with hspL hspEq hVprops hZiff hvfsL hvfeL hkL hvfL hvfOrd hstL hst0 hcap
    hvF hspF hmF hgvfF hvfsF hvfeF hkF hvfF hstF hsiF houtF hinfoF htkF hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set survFin := l71SurvFin s.vortices s.markZ
  wr_set totEnc := (s.vortices.flatMap Vortex.encode).length
  wr_set remEnc : ℕ → ℕ := fun k => ((survFin.drop k).map fun i => (s.vortices[i]).encode.length).sum
  wr_set prefEnc : ℕ → ℕ := fun k => ((survFin.take k).map fun i => (s.vortices[i]).encode.length).sum
  have hsum_all : ((survFin.map fun i => (s.vortices[i]).encode.length).sum) ≤ totEnc := by
    have h1 : (s.vortices.flatMap Vortex.encode).length = (s.vortices.map fun W => W.encode.length).sum := by
      rw [List.length_flatMap]
    rw [show totEnc = (s.vortices.map fun W => W.encode.length).sum from h1]
    have hgen : ∀ l : List (Fin s.vortices.length), l.Nodup →
        (l.map fun i => (s.vortices[i]).encode.length).sum ≤ (s.vortices.map fun W => W.encode.length).sum := by
      intro l hnd
      have hsum_vs : (s.vortices.map fun W => W.encode.length).sum =
          ∑ i : Fin s.vortices.length, (s.vortices[i]).encode.length := by
        have : s.vortices.map (fun W => W.encode.length) =
            List.ofFn fun i : Fin s.vortices.length => (s.vortices[i]).encode.length := by
          apply List.ext_getElem (by simp); intro j hj1 _; simp
        rw [this, List.sum_ofFn]
      have hsum_l : (l.map fun i => (s.vortices[i]).encode.length).sum =
          ∑ i ∈ l.toFinset, (s.vortices[i]).encode.length := by
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
      rw [hsum_l, hsum_vs]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact hgen survFin ((List.nodup_finRange _).filter _)
  have hpref_rem : ∀ k, prefEnc k + remEnc k ≤ totEnc := fun k => by
    have hsp := List.take_append_drop k survFin
    have heq : prefEnc k + remEnc k = (survFin.map fun i => (s.vortices[i]).encode.length).sum := by
      dsimp [prefEnc, remEnc]; rw [← List.sum_append, ← List.map_append, hsp]
    wr_omega
  have hsurv_le_b : survFin.length ≤ s.vortices.length := (List.length_filter_le _ _).trans (by simp)
  sep_step; sep_step; sep_step
  sep_while (fun st : ℕ × ℕ × List ℕ × List Vortex =>
      let k := st.1; let tk := st.2.1; let stm := st.2.2.1; let vs' := st.2.2.2
      let outLen := (vs'.flatMap Vortex.encode).length
      ⟨[spPtr, survFin.length, mzPtr, gvfPtr, vfsPtr, vfePtr, kPtr, vfPtr, stPtr, siPtr, outPtr, infoPtr,
        outPtr + outLen, tk, k, 0, 0, 0, 0],
        k ≤ survFin.length ∧ vs'.length = k ∧ outLen ≤ prefEnc k ∧ tk ≤ k + prefEnc k ∧
          (∀ (j : Fin survFin.length) (_ : j.1 < k) (hj : j.1 < vs'.length),
            let W0 := s.vortices[survFin[j]]
            let W' := vs'[j.1]'hj
            W'.sites = W0.sites.filter (fun v => decide (s.markZ.getD v 0 = 0)) ∧
            W'.verts.Nodup ∧ W'.verts.toFinset = W0.verts.toFinset \ s.Z ∧
            W'.edges = l71MarkedSlice s.GvF.edges s.keep (s.vfStart.getD j.1 0) (s.vfEnd.getD j.1 0) ∧
            W'.bags.length = (survIdxL W0 s.markZ).length ∧
            (∀ r (hr : r < W'.bags.length),
              (W'.bags[r]'hr).Nodup ∧ (W'.bags[r]'hr).toFinset = mergedBagL W0 s.markZ s.Z r) ∧
            W'.face = s.vFaces.getD j.1 0) ∧
          stm.length = s.markZ.length ∧ (∀ v < s.markZ.length, stm.getD v 0 ≤ tk),
        620 * remEnc k + 520 * (survFin.length - k) + 25,
        [Assn.list s.vStart (s.vortices.flatMap Vortex.encode),
         Assn.list spPtr s.survPtrs,
         Assn.list mzPtr s.markZ,
         Assn.list gvfPtr s.GvF.encode,
         Assn.list vfsPtr s.vfStart,
         Assn.list vfePtr s.vfEnd,
         Assn.list kPtr s.keep,
         Assn.list vfPtr s.vFaces,
         Assn.list stPtr stm,
         Assn.block siPtr s.maxSites,
         Assn.list outPtr (vs'.flatMap Vortex.encode),
         Assn.block (outPtr + outLen) (s.outCap - outLen),
         Assn.block infoPtr 4]⟩)
    (fun st => survFin.length - st.1)
    from (0, 0, s.stamp0, []) with ⟨k, tk, stm, vs'⟩
  · have hk_lt : k < survFin.length := hcond
    wr_set idx := survFin[k]'hk_lt
    wr_set Wk := s.vortices[idx]
    have hWk_mem : Wk ∈ s.vortices := List.getElem_mem idx.2
    obtain ⟨hWk_bl, hWk_ms, hWk_s, hWk_v, hWk_b⟩ := hVprops Wk hWk_mem
    obtain ⟨hvf_lo_hi, hvf_hi_m, hvf_diff⟩ := hvfOrd ⟨k, hk_lt⟩
    -- edge slice bound in terms of Wk
    have hvf_diff' : s.vfEnd.getD k 0 - s.vfStart.getD k 0 ≤ Wk.edges.length := hvf_diff
    have hpref_next : prefEnc (k + 1) = prefEnc k + Wk.encode.length := by
      dsimp [prefEnc]
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
        List.map_append, List.sum_append]; simp [Wk, idx]
    have hrem_step : remEnc k = Wk.encode.length + remEnc (k + 1) := by
      dsimp [remEnc]
      rw [List.drop_eq_getElem_cons hk_lt, List.map_cons, List.sum_cons]; rfl
    have hpr_le := hpref_rem (k + 1)
    have hsurv_len_le : (survIdxL Wk s.markZ).length ≤ Wk.encode.length := by
      have h1 : (survIdxL Wk s.markZ).length ≤ Wk.sites.length := (List.length_filter_le _ _).trans (by simp)
      have h2 := l71_vortex_sites_len_le_enc Wk; wr_omega
    have hvp_val : s.survPtrs[k]'(by wr_omega) = s.vStart + l71VortOff s.vortices idx.1 := by
      rw [← l71_getD_lt (by wr_omega)]; exact hspEq ⟨k, hk_lt⟩
    have hvp_fit : s.vStart + l71VortOff s.vortices idx.1 + Wk.encode.length < 2 ^ w := by
      have h1 := l71VortOff_succ idx.2
      have h2 := l71VortOff_le (vs := s.vortices) (i := idx.1 + 1)
      have h3 : Wk = s.vortices[idx.1]'idx.2 := rfl
      rw [h3]; wr_omega
    have hlo_val : s.vfStart[k]'(by wr_omega) = s.vfStart.getD k 0 := (l71_getD_lt (by wr_omega)).symm
    have hhi_val : s.vfEnd[k]'(by wr_omega) = s.vfEnd.getD k 0 := (l71_getD_lt (by wr_omega)).symm
    have hfv_val : s.vFaces[k]'(by wr_omega) = s.vFaces.getD k 0 := (l71_getD_lt (by wr_omega)).symm
    sep_step with hvp_eq; rw [hvp_val] at hvp_eq; subst hvp_eq
    sep_step with hlo_eq; rw [hlo_val] at hlo_eq; subst hlo_eq
    sep_step with hhi_eq; rw [hhi_val] at hhi_eq; subst hhi_eq
    sep_step with hfv_eq; rw [hfv_val] at hfv_eq; subst hfv_eq
    -- Expose `Wk.encode` and split `siPtr` block
    sep_apply l71_vortices_split s.vStart idx.2
    rw [show s.maxSites = Wk.sites.length + (s.maxSites - Wk.sites.length) by wr_omega]
    sep_apply l71_block_split siPtr Wk.sites.length (s.maxSites - Wk.sites.length)
    sep_step from ⟨Wk, s.markZ, s.Z, s.GvF, s.vfStart.getD k 0, s.vfEnd.getD k 0, s.keep,
        s.vFaces.getD k 0, stm, tk, s.outCap - (vs'.flatMap Vortex.encode).length⟩
      with hW'_le hW'_s hW'_vnd hW'_vf hW'_e hW'_bl hW'_bs hW'_fc hst'_l hst'_le hcur_eq
    subst hcur_eq
    sep_step with htk_eq; subst htk_eq -- tick := mem[infoPtr]
    -- Reassemble `infoPtr`, `siPtr`, `s.vortices`, and `vs' ++ [W']`
    have hinfo_re : (infoPtr ↦ tk + 1 + (survIdxL Wk s.markZ).length) * Assn.block (infoPtr + 1) 3 ≤
        Assn.block infoPtr 4 := by
      have h1 : (infoPtr ↦ tk + 1 + (survIdxL Wk s.markZ).length) ≤ Assn.block infoPtr 1 := by
        simpa [Assn.list_singleton] using (Assn.list_le_block (a := infoPtr) (l := [tk + 1 + (survIdxL Wk s.markZ).length]) rfl)
      exact le_trans (Assn.mul_le_mul_of_le h1 le_rfl) (le_of_eq (l71_block_add_eq rfl))
    sep_apply hinfo_re
    sep_apply (l71_block_split siPtr Wk.sites.length (s.maxSites - Wk.sites.length)).symm
    rw [show Wk.sites.length + (s.maxSites - Wk.sites.length) = s.maxSites by wr_omega]
    sep_apply (l71_vortices_split s.vStart idx.2).symm
    have hjoin_out : Assn.list outPtr (vs'.flatMap Vortex.encode) *
        Assn.list (outPtr + (vs'.flatMap Vortex.encode).length) W'.encode =
        Assn.list outPtr ((vs' ++ [W']).flatMap Vortex.encode) := by
      rw [List.flatMap_append, List.flatMap_singleton, Assn.list_append]
    sep_apply hjoin_out
    have hlen_app : ((vs' ++ [W']).flatMap Vortex.encode).length =
        (vs'.flatMap Vortex.encode).length + W'.encode.length := by
      rw [List.flatMap_append, List.flatMap_singleton, List.length_append]
    rw [show outPtr + (vs'.flatMap Vortex.encode).length + W'.encode.length =
          outPtr + ((vs' ++ [W']).flatMap Vortex.encode).length by rw [hlen_app]; wr_omega,
      show s.outCap - (vs'.flatMap Vortex.encode).length - W'.encode.length =
          s.outCap - ((vs' ++ [W']).flatMap Vortex.encode).length by rw [hlen_app]; wr_omega]
    sep_step; sep_step; sep_step; sep_step; sep_step
    intro j hj hjl
    by_cases hjk : j.1 < k
    · rw [List.getElem_append_left (by wr_omega)]; exact hinv_4 j hjk (by wr_omega)
    · have hjeq : j.1 = k := by wr_omega
      have hjfin : j = ⟨k, hk_lt⟩ := Fin.ext hjeq
      subst hjfin
      rw [List.getElem_append_right (by wr_omega)]
      simp only [hinv_1, Nat.sub_self, List.getElem_singleton]
      exact ⟨hW'_s, hW'_vnd, hW'_vf, hW'_e, hW'_bl, hW'_bs, hW'_fc⟩
  · have hk_eq : k = survFin.length := by wr_omega
    subst hk_eq
    have hle_tot : (vs'.flatMap Vortex.encode).length ≤ totEnc := by
      have := hpref_rem survFin.length; wr_omega
    sep_run
    intro j hj; exact hinv_4 j j.2 hj
  · have hrem0 : remEnc 0 ≤ totEnc := by simpa [remEnc] using hsum_all
    simp only [List.flatMap_nil, List.length_nil, Nat.add_zero, Nat.sub_zero, Assn.list_nil]
    sep_entail
  · intro v hv; rw [hst0 v hv]

end MinorDecomp

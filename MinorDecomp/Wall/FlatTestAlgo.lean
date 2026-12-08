module

public import MinorDecomp.Wall.FlatTestMath
public import MinorDecomp.Society.DiskContract
public import MinorDecomp.Wram.Module
import WordRAM.Sep.Tactic
import WordRAM.Std.Array
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastNames
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time word-RAM wall flatness test (Section 13)

This file implements and verifies the deterministic linear-time word-RAM flatness test of
Section 13 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026), linking `MinorDecomp.Wram.wramGraphMod`,
`WordRAM.Std.arrayMod`, and `DiskContract` (`MinorDecomp/Society/DiskContract.lean`):

> For the theorem's flatness test, search from the interior after removing the perimeter. Restore
> the perimeter and induce on these vertices to get the compass. Lemma 8.3 tests its
> opposite-corner paths in linear time and gives its non-vortex cells with their original edge
> copies. Isolated vertices cost one additional scan.

## Main exports
* `markCompHit`, `markCompVerts`, `scanIdx`, `emitCompassSoc`: helper procedures.
* `flatTestCore` (`flatTestCoreSpec`): runs `compOff`, `markCompHit`, `markCompVerts`,
  `inducedSubgraph`, `emitCompassSoc`, and `Disk` given precomputed CSR `(o, nb)`.
* `flatTestMain` (`flatTestSpec`): standalone entry point running `incBuild` followed by
  `flatTestCore`.
* `flatTest_algo`: given `DiskContract`, builds one deterministic linkable `Module String`
  (`NoRand ∧ names.Nodup`) independent of wall dimensions `h, r`, running in linear time and space
  `(C_disk + 1100) * (G.size + 1)` with direct `< 2 ^ w` preconditions, whose return flag
  satisfies `diskFlag res = 1 ↔ W.IsFlat` and `diskFlag res = 0 ↔ ¬ W.IsFlat` (returning an
  explicit vortex-free disk rendition of the induced compass society together with `origV, origE`
  on a hit).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Local free/tank/block helpers -/

private theorem ft_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private class FtPullFree (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) : Prop where
  perm : Hs.Perm (Assn.free a n :: Hs')

private instance (a n : ℕ) (Hs : List Assn) : FtPullFree a n (Assn.free a n :: Hs) Hs where
  perm := List.Perm.refl _

private instance (a n : ℕ) (x : Assn) (Hs Hs' : List Assn) [h : FtPullFree a n Hs Hs'] :
    FtPullFree a n (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

private theorem ft_pull_free_to_tank {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : FtPullFree a n Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Assn.tank a n :: Hs') s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a n :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

private theorem ft_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

private theorem ft_block_merge {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private theorem ft_adj_le_block {o b n : ℕ} {G : ℕ → List ℕ} {tot : ℕ}
    (hb : b = o + n + 1) (htot : start G n = tot) :
    Assn.adj o b n G ≤ Assn.block o (n + 1 + tot) := by
  rw [← adj_eq, hb]
  have h1 : Assn.list o (offsets n G) ≤ Assn.block o (n + 1) :=
    Assn.list_le_block (length_offsets n G)
  have h2 : Assn.list (o + n + 1) (targets n G) ≤ Assn.block (o + (n + 1)) tot := by
    rw [show o + (n + 1) = o + n + 1 by wr_omega]
    exact Assn.list_le_block (by rw [length_targets, htot])
  exact le_trans (Assn.mul_le_mul_of_le h1 h2) (le_of_eq (Assn.block_add o (n + 1) tot).symm)

private theorem ft_incAssn_le_block {h : ℕ} {G : Graph} (hG : G.IsValid) :
    Wram.incAssn h (h + G.n + 1) (h + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block h (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  rw [Wram.incAssn_eq]
  have h1 : Assn.adj h (h + G.n + 1) G.n (Wram.incNbrList G) ≤
      Assn.block h (G.n + 1 + (G.m + G.m)) :=
    ft_adj_le_block rfl (Wram.start_incNbrList_eq hG)
  have h2 : Assn.list (h + G.n + 1 + (G.m + G.m)) (targets G.n (Wram.incEidList G)) ≤
      Assn.block (h + (G.n + 1 + (G.m + G.m))) (G.m + G.m) := by
    rw [show h + (G.n + 1 + (G.m + G.m)) = h + G.n + 1 + (G.m + G.m) by wr_omega]
    exact Assn.list_le_block (Wram.length_targets_incEidList hG)
  exact le_trans (Assn.mul_le_mul_of_le h1 h2)
    (le_of_eq (Assn.block_add h (G.n + 1 + (G.m + G.m)) (G.m + G.m)).symm)

/-! ## Procedure 1: `markCompHit` -/

/-- Mark every component ID `k < n` that contains a vertex `i` with `mem[mIn + i] ≠ 0`. -/
wram_def markCompHit (n, lab, mIn, hit) {
  k := 0
  for i in 0 .. n {
    if mem[mIn + i] {
      k := mem[lab + i]
      if k < n {
        mem[hit + k] := 1
      }
    }
  }
  return 0
}

/-- Specification of `markCompHit`: writes `compHitList n L M_in` over a zeroed `n`-word array. -/
def markCompHitSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, L, M_in) args => ⨆ (lab : ℕ) (mIn : ℕ) (hit : ℕ),
    ⌜args = [n, lab, mIn, hit] ∧ L.length = n ∧ M_in.length = n ∧ 1 < 2 ^ w⌝ *
      Assn.list lab L * Assn.list mIn M_in * Assn.list hit (List.replicate n 0)
  post := fun (n, L, M_in) args ret => ⨆ (lab : ℕ) (mIn : ℕ) (hit : ℕ),
    ⌜args = [n, lab, mIn, hit] ∧ ret = 0⌝ *
      Assn.list lab L * Assn.list mIn M_in * Assn.list hit (compHitList n L M_in)

theorem markCompHit_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some markCompHit) :
    Meets w p f ((markCompHitSpec w).withCost fun x _ => 55 * x.1 + 30) := by
  sep_enter ⟨n, L, M_in⟩ with hLlen hMlen hw1
  sep_run
  sep_for (fun i k_t =>
    ⟨[n, lab, mIn, hit, k_t, i], i ≤ n, 40 * (n - i) + 10,
      [Assn.list lab L, Assn.list mIn M_in, Assn.list hit (compHitPrefix n L M_in i)]⟩) with k_t
  · have hplen : (compHitPrefix n L M_in i).length = n := length_compHitPrefix n L M_in i
    have hm_get : M_in[i]'(by wr_omega) = M_in.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hl_get : L[i]'(by wr_omega) = L.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[mIn + i]
    · sep_step -- k := mem[lab + i]
      rw [hl_get]
      sep_step -- if k < n
      · sep_step -- mem[hit + k] := 1
        have hstep : (compHitPrefix n L M_in i).set (L.getD i 0) 1 =
            compHitPrefix n L M_in (i + 1) := by
          simp only [compHitPrefix, hm_get] at hcond ⊢
          rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim),
              ite_eq_left_iff.mpr (fun h => (h hcond_1).elim)]
        rw [hstep]
      · have hstep : compHitPrefix n L M_in i = compHitPrefix n L M_in (i + 1) := by
          simp only [compHitPrefix, hm_get] at hcond ⊢
          rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim),
              ite_eq_right_iff.mpr (fun h => by wr_omega)]
        rw [hstep]; sep_run
    · have hstep : compHitPrefix n L M_in i = compHitPrefix n L M_in (i + 1) := by
        simp only [compHitPrefix, hm_get] at hcond ⊢
        rw [ite_eq_right_iff.mpr (fun h => by wr_omega)]
      rw [hstep]; sep_run
  · sep_run

/-! ## Procedure 2: `markCompVerts` -/

/-- Mark every vertex `i < n` that lies in `M_per` or in a component marked in `hit`. -/
wram_def markCompVerts (n, lab, mPer, hit, mComp) {
  k := 0
  for i in 0 .. n {
    if mem[mPer + i] {
      mem[mComp + i] := 1
    } else {
      k := mem[lab + i]
      if k < n {
        if mem[hit + k] {
          mem[mComp + i] := 1
        }
      }
    }
  }
  return 0
}

/-- Specification of `markCompVerts`: writes `compassMarkList n L M_per hitL` over a zeroed
`n`-word array. -/
def markCompVertsSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, L, M_per, hitL) args => ⨆ (lab : ℕ) (mPer : ℕ) (hit : ℕ) (mComp : ℕ),
    ⌜args = [n, lab, mPer, hit, mComp] ∧ L.length = n ∧ M_per.length = n ∧ hitL.length = n ∧
      1 < 2 ^ w⌝ *
      Assn.list lab L * Assn.list mPer M_per * Assn.list hit hitL *
      Assn.list mComp (List.replicate n 0)
  post := fun (n, L, M_per, hitL) args ret => ⨆ (lab : ℕ) (mPer : ℕ) (hit : ℕ) (mComp : ℕ),
    ⌜args = [n, lab, mPer, hit, mComp] ∧ ret = 0⌝ *
      Assn.list lab L * Assn.list mPer M_per * Assn.list hit hitL *
      Assn.list mComp (compassMarkList n L M_per hitL)

theorem markCompVerts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some markCompVerts) :
    Meets w p f ((markCompVertsSpec w).withCost fun x _ => 70 * x.1 + 30) := by
  sep_enter ⟨n, L, M_per, hitL⟩ with hLlen hMlen hHlen hw1
  sep_run
  sep_for (fun i k_t =>
    ⟨[n, lab, mPer, hit, mComp, k_t, i], i ≤ n, 55 * (n - i) + 10,
      [Assn.list lab L, Assn.list mPer M_per, Assn.list hit hitL,
       Assn.list mComp (compassMarkPrefix n L M_per hitL i)]⟩) with k_t
  · have hplen : (compassMarkPrefix n L M_per hitL i).length = n :=
      length_compassMarkPrefix n L M_per hitL i
    have hm_get : M_per[i]'(by wr_omega) = M_per.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hl_get : L[i]'(by wr_omega) = L.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[mPer + i]
    · sep_step -- mem[mComp + i] := 1
      have hstep : (compassMarkPrefix n L M_per hitL i).set i 1 =
          compassMarkPrefix n L M_per hitL (i + 1) := by
        simp only [compassMarkPrefix, hm_get] at hcond ⊢
        rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim)]
      rw [hstep]
    · sep_step -- k := mem[lab + i]
      rw [hl_get]
      sep_step -- if k < n
      · have hh_get : hitL[L.getD i 0]'(by wr_omega) = hitL.getD (L.getD i 0) 0 :=
          (List.getD_eq_getElem _ _ _).symm
        sep_step -- if mem[hit + k]
        · sep_step -- mem[mComp + i] := 1
          have hstep : (compassMarkPrefix n L M_per hitL i).set i 1 =
              compassMarkPrefix n L M_per hitL (i + 1) := by
            simp only [compassMarkPrefix, hm_get, hh_get] at hcond hcond_2 ⊢
            rw [ite_eq_right_iff.mpr (fun h => by wr_omega),
                ite_eq_left_iff.mpr (fun h => (h ⟨hcond_1, hcond_2⟩).elim)]
          rw [hstep]
        · have hstep : compassMarkPrefix n L M_per hitL i =
              compassMarkPrefix n L M_per hitL (i + 1) := by
            simp only [compassMarkPrefix, hm_get, hh_get] at hcond hcond_2 ⊢
            rw [ite_eq_right_iff.mpr (fun h => by wr_omega),
                ite_eq_right_iff.mpr (fun h => by wr_omega)]
          rw [hstep]; sep_run
      · have hstep : compassMarkPrefix n L M_per hitL i =
            compassMarkPrefix n L M_per hitL (i + 1) := by
          simp only [compassMarkPrefix, hm_get] at hcond ⊢
          rw [ite_eq_right_iff.mpr (fun h => by wr_omega),
              ite_eq_right_iff.mpr (fun h => by wr_omega)]
        rw [hstep]; sep_run
  · sep_run

/-! ## Procedure 3: `scanIdx` -/

/-- Scan `ov[0 .. nc - 1]` and return the index of `target` (computing `scanIdxPrefix`). -/
wram_def scanIdx (ov, nc, target) {
  res := 0
  for i in 0 .. nc {
    if mem[ov + i] == target {
      res := i
    }
  }
  return res
}

/-- Specification of `scanIdx`: returns `scanIdxPrefix origV target origV.length`. -/
def scanIdxSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (origV, target) args => ⨆ (ov : ℕ),
    ⌜args = [ov, origV.length, target] ∧ 1 < 2 ^ w⌝ * Assn.list ov origV
  post := fun (origV, target) args ret => ⨆ (ov : ℕ),
    ⌜args = [ov, origV.length, target] ∧ ret = scanIdxPrefix origV target origV.length⌝ *
      Assn.list ov origV

theorem scanIdx_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some scanIdx) :
    Meets w p f ((scanIdxSpec w).withCost fun x _ => 40 * x.1.length + 25) := by
  sep_enter ⟨origV, target⟩ with hw1
  sep_run
  sep_for fun i =>
    ⟨[ov, origV.length, target, scanIdxPrefix origV target i, i], i ≤ origV.length,
      25 * (origV.length - i) + 5, [Assn.list ov origV]⟩
  · have hget : origV[i]'hhi = origV.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[ov + i] == target
    · sep_step
      simp only [scanIdxPrefix]
      rw [← hget, ite_eq_left_iff.mpr (fun h => (h hcond).elim)]
    · have hstep : scanIdxPrefix origV target i = scanIdxPrefix origV target (i + 1) := by
        simp only [scanIdxPrefix]
        rw [← hget, ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
      rw [hstep]; sep_run
  · sep_run

/-! ## Procedure 4: `emitCompassSoc` -/

/-- Copy `(inducedGraph G M_comp).encode` to `out`, locate the four renumbered corners in `origV`,
append `encList [c₀', c₁', c₂', c₃']`, and return the encoded society length `7 + 2 * mc`. -/
wram_def emitCompassSoc (copyP scanP : ℕ) (gc, ov, c0, c1, c2, c3, out) {
  nc := mem[gc]
  mc := mem[gc + 1]
  len := 2 + mc + mc
  x := copyP(gc, out, len)
  i0 := scanP(ov, nc, c0)
  i1 := scanP(ov, nc, c1)
  i2 := scanP(ov, nc, c2)
  i3 := scanP(ov, nc, c3)
  mem[out + len] := 4
  mem[out + len + 1] := i0
  mem[out + len + 2] := i1
  mem[out + len + 3] := i2
  mem[out + len + 4] := i3
  return len + 5
}

/-- Specification of `emitCompassSoc`: writes `(compassInducedSociety W M_comp).encode` at `out`
and returns its length `7 + 2 * (inducedGraph G M_comp).m`. -/
def emitCompassSocSpec (w : ℕ) :
    Spec (Σ (G : Graph) (h r : ℕ), Wall G h r × List ℕ) where
  pre := fun ⟨G, h, r, W, M_comp⟩ args => ⨆ (gc : ℕ) (ov : ℕ) (out : ℕ),
    ⌜args = [gc, ov, W.corner 0, W.corner 1, W.corner 2, W.corner 3, out] ∧
      G.IsValid ∧ 2 ≤ h ∧ 2 ≤ r ∧ M_comp.length = G.n ∧ markSet M_comp = W.compassVerts ∧
      out + 7 + 2 * (inducedGraph G M_comp).m < 2 ^ w⌝ *
      Assn.list gc (inducedGraph G M_comp).encode *
      Assn.list ov (inducedOrigV G M_comp) *
      Assn.free out (7 + 2 * (inducedGraph G M_comp).m)
  post := fun ⟨G, _h, _r, W, M_comp⟩ args ret => ⨆ (gc : ℕ) (ov : ℕ) (out : ℕ),
    ⌜args = [gc, ov, W.corner 0, W.corner 1, W.corner 2, W.corner 3, out] ∧
      ret = (compassInducedSociety W M_comp).encode.length⌝ *
      Assn.list gc (inducedGraph G M_comp).encode *
      Assn.list ov (inducedOrigV G M_comp) *
      Assn.list out (compassInducedSociety W M_comp).encode

private theorem emitCompassSoc_corner_scan {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) {M_comp : List ℕ} (hM : markSet M_comp = W.compassVerts) (k : Fin 4) :
    scanIdxPrefix (inducedOrigV G M_comp) (W.corner k) (inducedOrigV G M_comp).length =
      subNewId (markPred M_comp) (W.corner k) := by
  have hlt : W.corner k < G.n := W.corner_lt hh hr k
  have hmem : W.corner k ∈ W.compassVerts :=
    W.verts_subset_compassVerts (Or.inl ⟨elemWallCorner h r k, elemWallCorner_mem_verts hh hr k, rfl⟩)
  have hms : W.corner k ∈ markSet M_comp := hM.symm ▸ hmem
  exact scanIdxPrefix_subOrigV hlt (decide_eq_true hms.2)

theorem emitCompassSoc_meets {w : ℕ} {p : Program} {f copyP scanP : ℕ}
    (hproc : p.procs[f]? = some (emitCompassSoc copyP scanP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hscan : Meets w p scanP ((scanIdxSpec w).withCost fun x _ => 40 * x.1.length + 25)) :
    Meets w p f ((emitCompassSocSpec w).withCost fun x _ =>
      160 * x.1.n + 40 * x.1.m + 250) := by
  sep_enter ⟨G, h, r, W, M_comp⟩ with hG hh hr hMlen hM hw5
  wr_set Gc := inducedGraph G M_comp
  wr_set origV := inducedOrigV G M_comp
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hGc_len : Gc.encode.length = 2 + Gc.m + Gc.m := by
    have := graph_encode_length Gc; wr_omega
  have hGc_n : Gc.n = origV.length := rfl
  have hGc_n_le : origV.length ≤ G.n := subOrigV_length_le G.n (markPred M_comp)
  have hGc_m_le : Gc.m ≤ G.m := by
    rw [show Gc = inducedGraph G M_comp from rfl, inducedGraph, subGraph_m]
    exact subOrigE_length_le G (inducedEdgePred M_comp)
  have hGc_0 : Gc.encode[0]'(by wr_omega) = Gc.n := by simp [Graph.encode]
  have hGc_1 : Gc.encode[1]'(by wr_omega) = Gc.m := by simp [Graph.encode, encPairs, Graph.m]
  have hsplit_free : Assn.free out (7 + 2 * Gc.m) =
      Assn.list out (List.replicate (2 + Gc.m + Gc.m) 0) *
      (out + (2 + Gc.m + Gc.m) ↦ 0) *
      (out + (2 + Gc.m + Gc.m) + 1 ↦ 0) *
      (out + (2 + Gc.m + Gc.m) + 2 ↦ 0) *
      (out + (2 + Gc.m + Gc.m) + 3 ↦ 0) *
      (out + (2 + Gc.m + Gc.m) + 4 ↦ 0) := by
    wr_set L := 2 + Gc.m + Gc.m
    have h7 : 7 + 2 * Gc.m = L + (1 + (1 + (1 + (1 + 1)))) := by wr_omega
    rw [h7, ft_free_split out L, ft_free_split (out + L) 1,
      ft_free_split (out + L + 1) 1, ft_free_split (out + L + 1 + 1) 1,
      ft_free_split (out + L + 1 + 1 + 1) 1]
    simp only [Assn.free, List.replicate_one, Assn.list_cons, Assn.list_nil, mul_one]
    have ha1 : out + L + 1 + 1 = out + L + 2 := by wr_omega
    have ha2 : out + L + 1 + 1 + 1 = out + L + 3 := by wr_omega
    have ha3 : out + L + 1 + 1 + 1 + 1 = out + L + 4 := by wr_omega
    rw [ha1, ha2, ha3]
    ac_rfl
  sep_apply hsplit_free
  sep_step; rw [hGc_0, hGc_n] at hnc; subst hnc
  sep_step; rw [hGc_1] at hmc; subst hmc
  sep_step -- len := 2 + mc + mc
  sep_step from (Gc.encode, List.replicate (2 + Gc.m + Gc.m) 0) -- copyP
  sep_step from (origV, W.corner 0) -- i0
  sep_step from (origV, W.corner 1) -- i1
  sep_step from (origV, W.corner 2) -- i2
  sep_step from (origV, W.corner 3) -- i3
  rw [emitCompassSoc_corner_scan hh hr W hM 0] at hi0; subst hi0
  rw [emitCompassSoc_corner_scan hh hr W hM 1] at hi1; subst hi1
  rw [emitCompassSoc_corner_scan hh hr W hM 2] at hi2; subst hi2
  rw [emitCompassSoc_corner_scan hh hr W hM 3] at hi3; subst hi3
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hsoc_list : Assn.list out Gc.encode *
      (out + (2 + Gc.m + Gc.m) ↦ 4) *
      (out + (2 + Gc.m + Gc.m) + 1 ↦ subNewId (markPred M_comp) (W.corner 0)) *
      (out + (2 + Gc.m + Gc.m) + 2 ↦ subNewId (markPred M_comp) (W.corner 1)) *
      (out + (2 + Gc.m + Gc.m) + 3 ↦ subNewId (markPred M_comp) (W.corner 2)) *
      (out + (2 + Gc.m + Gc.m) + 4 ↦ subNewId (markPred M_comp) (W.corner 3)) =
      Assn.list out (compassInducedSociety W M_comp).encode := by
    have hGc_len' : (inducedGraph G M_comp).encode.length = 2 + Gc.m + Gc.m := hGc_len
    simp only [Society.encode, compassInducedSociety, encList, List.length_cons, List.length_nil,
      Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one, hGc_len']
    change Assn.list out (inducedGraph G M_comp).encode * _ * _ * _ * _ * _ = _
    have ha1 : out + (2 + Gc.m + Gc.m) + 1 = out + (2 + Gc.m + Gc.m + 1) := by wr_omega
    have ha2 : out + (2 + Gc.m + Gc.m) + 2 = out + (2 + Gc.m + Gc.m + 1 + 1) := by wr_omega
    have ha3 : out + (2 + Gc.m + Gc.m) + 3 = out + (2 + Gc.m + Gc.m + 1 + 1 + 1) := by wr_omega
    have ha4 : out + (2 + Gc.m + Gc.m) + 4 = out + (2 + Gc.m + Gc.m + 1 + 1 + 1 + 1) := by wr_omega
    rw [ha1, ha2, ha3, ha4]
    ac_rfl
  sep_apply hsoc_list
  have hsoc_len : (compassInducedSociety W M_comp).encode.length = 2 + Gc.m + Gc.m + 5 := by
    simp only [Society.encode, compassInducedSociety, encList, List.length_append, List.length_cons,
      List.length_nil]
    have h1 : (inducedGraph G M_comp).encode.length = 2 + Gc.m + Gc.m := hGc_len
    wr_omega
  sep_step -- return len + 5

/-! ## Budgets and specifications for `flatTestCore` and `flatTestMain` -/

/-- Time and space budget of `flatTestCore` (given precomputed CSR `(o, nb)` and `Disk` constant
`C_disk`): strictly linear in `G.size + 1`. -/
def flatTestCoreBudget (C_disk : ℕ) (G : Graph) : ℕ :=
  (C_disk + 900) * (G.size + 1)

/-- Time and space budget of standalone `flatTestMain` (building CSR via `incBuild` then calling
`flatTestCore`): strictly linear in `G.size + 1`. -/
def flatTestBudget (C_disk : ℕ) (G : Graph) : ℕ :=
  (C_disk + 1400) * (G.size + 1)

/-- Logical postcondition of the wall flatness test (Section 13):
1. `markSet M_comp = W.compassVerts` and `M_comp.length = G.n`;
2. `DiskBagGuarantees (compassInducedSociety W M_comp) B` and
   `DiskResult (compassInducedSociety W M_comp) B res`;
3. `diskFlag res = 1 ↔ W.IsFlat` and `diskFlag res = 0 ↔ ¬ W.IsFlat` (equivalently
   `res.isSome ↔ W.IsFlat`). -/
def FlatTestResult {G : Graph} {h r : ℕ} (W : Wall G h r)
    (M_comp : List ℕ) (B : Finset ℕ) (res : Option Rendition) : Prop :=
  M_comp.length = G.n ∧
  markSet M_comp = W.compassVerts ∧
  DiskBagGuarantees (compassInducedSociety W M_comp) B ∧
  DiskResult (compassInducedSociety W M_comp) B res ∧
  (diskFlag res = 1 ↔ W.IsFlat) ∧
  (diskFlag res = 0 ↔ ¬ W.IsFlat)

/-- Fixed workspace size (in words) used by `flatTestBuildSoc`: `compOff` (`4n + 2m + 2`),
`hit` (`n`), `mComp` (`n`), `inducedSubgraph` (`2 + 2n + 3m`), and `S_comp.encode` (`7 + 2m`). -/
def buildSocSpace (n m : ℕ) : ℕ :=
  (n + (n + 1) + (m + m) + n + n + 1) + n + n + (1 + 1 + (m + m) + n + m + n) + (7 + (m + m))

/-- Step cost of `flatTestBuildSoc` (including tank-conversion credits). -/
def buildSocCost (n m : ℕ) : ℕ :=
  650 * n + 350 * m + 700

/-- Phase 1 of the wall flatness test: runs `compOff`, `markCompHit`, `markCompVerts`,
`inducedSubgraph`, and `emitCompassSoc` in `buildSocSpace G.n G.m` cells starting at `p1`, and
returns `(compassInducedSociety W M_comp).encode.length`. -/
wram_def flatTestBuildSoc (compOffP markHitP markVertsP indP emitSocP : ℕ)
    (g, o, nb, mPer, mIn, c0, c1, c2, c3, p1) {
  n := mem[g]
  m := mem[g + 1]
  m2 := m + m
  c := compOffP(o, nb, n, mPer, p1)
  p2 := p1 + n + n + 1 + m2 + n + n + 1
  hit := p2
  mComp := p2 + n
  x := markHitP(n, p1, mIn, hit)
  x := markVertsP(n, p1, mPer, hit, mComp)
  p3 := mComp + n
  p4 := indP(g, mComp, p3)
  ov := p3 + 2 + m2
  socLen := emitSocP(p3, ov, c0, c1, c2, c3, p4)
  return socLen
}

/-- Specification of `flatTestBuildSoc`: constructs `M_comp` (`markSet M_comp = W.compassVerts`),
`origV`, `origE`, and `(compassInducedSociety W M_comp).encode` inside `buildSocSpace G.n G.m`
cells from `p1`. -/
def flatTestBuildSocSpec (w : ℕ) :
    Spec (Σ (G : Graph) (h r : ℕ), Wall G h r × List ℕ × List ℕ) where
  pre := fun ⟨G, h, r, W, M_per, M_in⟩ args =>
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (mPer : ℕ) (mIn : ℕ) (p1 : ℕ),
      ⌜args = [g, o, nb, mPer, mIn, W.corner 0, W.corner 1, W.corner 2, W.corner 3, p1] ∧
        G.IsValid ∧ 2 ≤ h ∧ 2 ≤ r ∧
        M_per.length = G.n ∧ M_in.length = G.n ∧
        markSet M_per = W.perimeterVerts ∧ markSet M_in = W.insideVerts ∧
        g + G.encode.length < 2 ^ w ∧
        p1 + buildSocSpace G.n G.m < 2 ^ w ∧ 5 < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.adj o nb G.n (incNbrList G) *
      Assn.list mPer M_per * Assn.list mIn M_in *
      Assn.free p1 (buildSocSpace G.n G.m)
  post := fun ⟨G, _h, _r, W, M_per, M_in⟩ args socLen =>
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (mPer : ℕ) (mIn : ℕ) (p1 : ℕ)
      (ovPtr : ℕ) (oePtr : ℕ) (socPtr : ℕ) (M_comp : List ℕ),
      ⌜args = [g, o, nb, mPer, mIn, W.corner 0, W.corner 1, W.corner 2, W.corner 3, p1] ∧
        ovPtr = p1 + G.n + G.n + 1 + (G.m + G.m) + G.n + G.n + 1 + G.n + G.n + 2 + (G.m + G.m) ∧
        oePtr = ovPtr + G.n ∧
        socPtr = ovPtr + G.n + G.m + G.n ∧
        M_comp.length = G.n ∧ markSet M_comp = W.compassVerts ∧
        socLen = (compassInducedSociety W M_comp).encode.length⌝ *
      Assn.list g G.encode * Assn.adj o nb G.n (incNbrList G) *
      Assn.list mPer M_per * Assn.list mIn M_in *
      Assn.block p1 (ovPtr - p1) *
      Assn.list ovPtr (inducedOrigV G M_comp) *
      Assn.block (ovPtr + (inducedOrigV G M_comp).length)
        (oePtr - (ovPtr + (inducedOrigV G M_comp).length)) *
      Assn.list oePtr (inducedOrigE G M_comp) *
      Assn.block (oePtr + (inducedOrigE G M_comp).length)
        (socPtr - (oePtr + (inducedOrigE G M_comp).length)) *
      Assn.list socPtr (compassInducedSociety W M_comp).encode *
      Assn.free (socPtr + (compassInducedSociety W M_comp).encode.length)
        (7 + (G.m + G.m) - (compassInducedSociety W M_comp).encode.length)

/-- Core flatness test procedure (given precomputed CSR `(o, nb)` of `G`): runs `flatTestBuildSoc`
and `Disk`, writes the 7-word header `[flag, outPtr, outLen, ovPtr, ovLen, oePtr, oeLen]` at
`hp..hp+6`, and returns the new heap pointer `vDisk`. -/
wram_def flatTestCore (buildSocP diskP : ℕ)
    (g, o, nb, mPer, mIn, c0, c1, c2, c3, hp) {
  n := mem[g]
  m := mem[g + 1]
  m2 := m + m
  p1 := hp + 7
  socLen := buildSocP(g, o, nb, mPer, mIn, c0, c1, c2, c3, p1)
  p3 := p1 + n + n + 1 + m2 + n + n + 1 + n + n
  ov := p3 + 2 + m2
  oe := ov + n
  p4 := p3 + 2 + m2 + n + m + n
  p5 := p4 + 7 + m2
  vDisk := diskP(p4, socLen, p5)
  nc := mem[p4]
  mc := mem[p4 + 1]
  mem[hp] := mem[p5]
  mem[hp + 1] := mem[p5 + 2]
  mem[hp + 2] := mem[p5 + 3]
  mem[hp + 3] := ov
  mem[hp + 4] := nc
  mem[hp + 5] := oe
  mem[hp + 6] := mc
  return vDisk
}

/-- Specification of `flatTestCore` (given precomputed CSR `(o, nb)`). -/
def flatTestCoreSpec (w C_disk : ℕ) :
    Spec (Σ (G : Graph) (h r : ℕ), Wall G h r × List ℕ × List ℕ × ℕ) where
  pre := fun ⟨G, h, r, W, M_per, M_in, rem⟩ args =>
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (mPer : ℕ) (mIn : ℕ) (hp : ℕ),
      ⌜args = [g, o, nb, mPer, mIn, W.corner 0, W.corner 1, W.corner 2, W.corner 3, hp] ∧
        G.IsValid ∧ 2 ≤ h ∧ 2 ≤ r ∧
        M_per.length = G.n ∧ M_in.length = G.n ∧
        markSet M_per = W.perimeterVerts ∧ markSet M_in = W.insideVerts ∧
        g + G.encode.length < 2 ^ w ∧
        hp + flatTestCoreBudget C_disk G + rem < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.adj o nb G.n (incNbrList G) *
      Assn.list mPer M_per * Assn.list mIn M_in *
      Assn.free hp (flatTestCoreBudget C_disk G + rem) *
      $ (flatTestCoreBudget C_disk G : ℤ)
  post := fun ⟨G, _h, _r, W, M_per, M_in, rem⟩ args v =>
    ⨆ (g : ℕ) (o : ℕ) (nb : ℕ) (mPer : ℕ) (mIn : ℕ) (hp : ℕ)
      (ovPtr : ℕ) (oePtr : ℕ) (outPtr : ℕ)
      (M_comp : List ℕ) (B : Finset ℕ) (res : Option Rendition),
      ⌜args = [g, o, nb, mPer, mIn, W.corner 0, W.corner 1, W.corner 2, W.corner 3, hp] ∧
        hp + 7 ≤ ovPtr ∧
        ovPtr + (inducedOrigV G M_comp).length ≤ oePtr ∧
        oePtr + (inducedOrigE G M_comp).length ≤ outPtr ∧
        outPtr + (diskWords res).length ≤ v ∧
        v ≤ hp + flatTestCoreBudget C_disk G ∧
        FlatTestResult W M_comp B res⌝ *
      Assn.list g G.encode * Assn.adj o nb G.n (incNbrList G) *
      Assn.list mPer M_per * Assn.list mIn M_in *
      (hp ↦ diskFlag res) * (hp + 1 ↦ outPtr) * (hp + 2 ↦ (diskWords res).length) *
      (hp + 3 ↦ ovPtr) * (hp + 4 ↦ (inducedOrigV G M_comp).length) *
      (hp + 5 ↦ oePtr) * (hp + 6 ↦ (inducedOrigE G M_comp).length) *
      Assn.block (hp + 7) (ovPtr - (hp + 7)) *
      Assn.list ovPtr (inducedOrigV G M_comp) *
      Assn.block (ovPtr + (inducedOrigV G M_comp).length)
        (oePtr - (ovPtr + (inducedOrigV G M_comp).length)) *
      Assn.list oePtr (inducedOrigE G M_comp) *
      Assn.block (oePtr + (inducedOrigE G M_comp).length)
        (outPtr - (oePtr + (inducedOrigE G M_comp).length)) *
      Assn.list outPtr (diskWords res) *
      Assn.block (outPtr + (diskWords res).length) (v - (outPtr + (diskWords res).length)) *
      Assn.free v rem

/-- Standalone wall flatness test (Section 13): builds CSR via `incBuild` and
delegates to `flatTestCore`, copying the 7-word output header to `hp..hp+6`. -/
wram_def flatTestMain (incBuildP coreP : ℕ) (g, mPer, mIn, c0, c1, c2, c3, hp) {
  n := mem[g]
  pInc := hp + 7
  pCore := incBuildP(g, pInc)
  vEnd := coreP(g, pInc, pInc + n + 1, mPer, mIn, c0, c1, c2, c3, pCore)
  mem[hp] := mem[pCore]
  mem[hp + 1] := mem[pCore + 1]
  mem[hp + 2] := mem[pCore + 2]
  mem[hp + 3] := mem[pCore + 3]
  mem[hp + 4] := mem[pCore + 4]
  mem[hp + 5] := mem[pCore + 5]
  mem[hp + 6] := mem[pCore + 6]
  return vEnd
}

/-- Specification of standalone `flatTestMain` (Section 13). -/
def flatTestSpec (w C_disk : ℕ) :
    Spec (Σ (G : Graph) (h r : ℕ), Wall G h r × List ℕ × List ℕ × ℕ) where
  pre := fun ⟨G, h, r, W, M_per, M_in, rem⟩ args =>
    ⨆ (g : ℕ) (mPer : ℕ) (mIn : ℕ) (hp : ℕ),
      ⌜args = [g, mPer, mIn, W.corner 0, W.corner 1, W.corner 2, W.corner 3, hp] ∧
        G.IsValid ∧ 2 ≤ h ∧ 2 ≤ r ∧
        M_per.length = G.n ∧ M_in.length = G.n ∧
        markSet M_per = W.perimeterVerts ∧ markSet M_in = W.insideVerts ∧
        g + G.encode.length < 2 ^ w ∧
        hp + flatTestBudget C_disk G + rem < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.list mPer M_per * Assn.list mIn M_in *
      Assn.free hp (flatTestBudget C_disk G + rem) *
      $ (flatTestBudget C_disk G : ℤ)
  post := fun ⟨G, _h, _r, W, M_per, M_in, rem⟩ args v =>
    ⨆ (g : ℕ) (mPer : ℕ) (mIn : ℕ) (hp : ℕ)
      (ovPtr : ℕ) (oePtr : ℕ) (outPtr : ℕ)
      (M_comp : List ℕ) (B : Finset ℕ) (res : Option Rendition),
      ⌜args = [g, mPer, mIn, W.corner 0, W.corner 1, W.corner 2, W.corner 3, hp] ∧
        hp + 7 ≤ ovPtr ∧
        ovPtr + (inducedOrigV G M_comp).length ≤ oePtr ∧
        oePtr + (inducedOrigE G M_comp).length ≤ outPtr ∧
        outPtr + (diskWords res).length ≤ v ∧
        v ≤ hp + flatTestBudget C_disk G ∧
        FlatTestResult W M_comp B res⌝ *
      Assn.list g G.encode * Assn.list mPer M_per * Assn.list mIn M_in *
      (hp ↦ diskFlag res) * (hp + 1 ↦ outPtr) * (hp + 2 ↦ (diskWords res).length) *
      (hp + 3 ↦ ovPtr) * (hp + 4 ↦ (inducedOrigV G M_comp).length) *
      (hp + 5 ↦ oePtr) * (hp + 6 ↦ (inducedOrigE G M_comp).length) *
      Assn.block (hp + 7) (ovPtr - (hp + 7)) *
      Assn.list ovPtr (inducedOrigV G M_comp) *
      Assn.block (ovPtr + (inducedOrigV G M_comp).length)
        (oePtr - (ovPtr + (inducedOrigV G M_comp).length)) *
      Assn.list oePtr (inducedOrigE G M_comp) *
      Assn.block (oePtr + (inducedOrigE G M_comp).length)
        (outPtr - (oePtr + (inducedOrigE G M_comp).length)) *
      Assn.list outPtr (diskWords res) *
      Assn.block (outPtr + (diskWords res).length) (v - (outPtr + (diskWords res).length)) *
      Assn.free v rem

/-! ## Verification of `flatTestCore` and `flatTestMain` -/

private theorem flatTestResult_of_disk {G : Graph} (hG : G.IsValid) {h r : ℕ}
    (hh : 2 ≤ h) (hr : 2 ≤ r) (W : Wall G h r) {M_comp : List ℕ}
    (hMlen : M_comp.length = G.n) (hM : markSet M_comp = W.compassVerts)
    {B : Finset ℕ} {res : Option Rendition}
    (hBG : DiskBagGuarantees (compassInducedSociety W M_comp) B)
    (hRes : DiskResult (compassInducedSociety W M_comp) B res) :
    FlatTestResult W M_comp B res := by
  have hiff_ord := compassInducedSociety_hasOrdinaryRendition_iff hG hh hr W hMlen hM
  have hiff_cross := compassInducedSociety_hasProperCross_iff hG hh hr W hMlen hM
  refine ⟨hMlen, hM, hBG, hRes, ?_, ?_⟩
  · cases res with
    | none =>
      simp only [diskFlag, zero_ne_one, false_iff]
      exact hiff_cross.mp hRes
    | some R =>
      simp only [diskFlag, true_iff]
      exact hiff_ord.mp ⟨R, hRes.1, hRes.2.1⟩
  · cases res with
    | none =>
      simp only [diskFlag, true_iff]
      exact hiff_cross.mp hRes
    | some R =>
      simp only [diskFlag, one_ne_zero, false_iff, not_not]
      exact hiff_ord.mp ⟨R, hRes.1, hRes.2.1⟩

private theorem collapse_co_to_p3 {p1 n m c : ℕ} {L hitL M_comp : List ℕ}
    {N : ℕ → List ℕ}
    (hL : L.length = n) (hc : c ≤ n) (hst : start N c ≤ m + m)
    (hhit : hitL.length = n) (hM : M_comp.length = n) :
    let p2 := p1 + n + n + 1 + (m + m) + n + n + 1
    let p3 := p2 + n + n
    Assn.list p1 L *
      Assn.adj (p1 + n) (p1 + n + n + 1) c N *
      Assn.block (p1 + n + (c + 1)) (n - c) *
      Assn.block (p1 + n + n + 1 + start N c) (m + m - start N c) *
      Assn.block (p1 + n + n + 1 + (m + m)) (n + n + 1) *
      Assn.list p2 hitL *
      Assn.list (p2 + n) M_comp ≤
      Assn.block p1 (p3 - p1) := by
  dsimp only
  wr_set p2 := p1 + n + n + 1 + (m + m) + n + n + 1
  wr_set p3 := p2 + n + n
  have h1 : Assn.list p1 L ≤ Assn.block p1 n := Assn.list_le_block hL
  have h2 : Assn.adj (p1 + n) (p1 + n + n + 1) c N ≤
      Assn.block (p1 + n) (c + 1) * Assn.block (p1 + n + n + 1) (start N c) := by
    rw [← adj_eq]
    exact Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets c N))
      (Assn.list_le_block (length_targets c N))
  have hhit_b : Assn.list p2 hitL ≤ Assn.block p2 n := Assn.list_le_block hhit
  have hm_b : Assn.list (p2 + n) M_comp ≤ Assn.block (p2 + n) n := Assn.list_le_block hM
  calc _ ≤ Assn.block p1 n *
        (Assn.block (p1 + n) (c + 1) * Assn.block (p1 + n + n + 1) (start N c)) *
        Assn.block (p1 + n + (c + 1)) (n - c) *
        Assn.block (p1 + n + n + 1 + start N c) (m + m - start N c) *
        Assn.block (p1 + n + n + 1 + (m + m)) (n + n + 1) *
        Assn.block p2 n *
        Assn.block (p2 + n) n :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2)
          le_rfl) le_rfl) le_rfl) hhit_b) hm_b
    _ = Assn.block p1 n *
        (Assn.block (p1 + n) (c + 1) * Assn.block (p1 + n + (c + 1)) (n - c)) *
        (Assn.block (p1 + n + n + 1) (start N c) *
          Assn.block (p1 + n + n + 1 + start N c) (m + m - start N c)) *
        Assn.block (p1 + n + n + 1 + (m + m)) (n + n + 1) *
        Assn.block p2 n * Assn.block (p2 + n) n := by ac_rfl
    _ = Assn.block p1 (p3 - p1) := by
      have hm1 : Assn.block (p1 + n) (c + 1) * Assn.block (p1 + n + (c + 1)) (n - c) =
          Assn.block (p1 + n) (n + 1) := by
        rw [ft_block_merge rfl]; congr 1; wr_omega
      have hm2 : Assn.block (p1 + n + n + 1) (start N c) *
          Assn.block (p1 + n + n + 1 + start N c) (m + m - start N c) =
          Assn.block (p1 + n + n + 1) (m + m) := by
        rw [ft_block_merge rfl]; congr 1; wr_omega
      rw [hm1, hm2, ft_block_merge rfl, ft_block_merge (by wr_omega), ft_block_merge (by wr_omega),
        ft_block_merge (by wr_omega), ft_block_merge (by wr_omega)]
      exact congrArg (Assn.block p1) (by wr_omega)

private theorem collapse_p3_to_ov {p1 p3 m : ℕ} {Gc : Graph}
    (hp3_ge : p1 ≤ p3) (hGcm : Gc.m ≤ m) :
    Assn.block p1 (p3 - p1) *
      Assn.list p3 Gc.encode *
      Assn.block (p3 + 1 + 1 + (Gc.m + Gc.m)) (m + m - (Gc.m + Gc.m)) ≤
      Assn.block p1 (p3 + 2 + (m + m) - p1) := by
  have hgc_len : Gc.encode.length = 2 + (Gc.m + Gc.m) := by
    have := graph_encode_length Gc; wr_omega
  have hgc_b : Assn.list p3 Gc.encode ≤ Assn.block p3 (2 + (Gc.m + Gc.m)) :=
    Assn.list_le_block hgc_len
  calc _ ≤ Assn.block p1 (p3 - p1) *
        Assn.block p3 (2 + (Gc.m + Gc.m)) *
        Assn.block (p3 + 1 + 1 + (Gc.m + Gc.m)) (m + m - (Gc.m + Gc.m)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hgc_b) le_rfl
    _ = Assn.block p1 (p3 + 2 + (m + m) - p1) := by
      rw [ft_block_merge (by wr_omega), ft_block_merge (by wr_omega)]
      exact congrArg (Assn.block p1) (by wr_omega)

private theorem collapse_oe_to_p4 {p3 n m : ℕ} {origE : List ℕ} (hoe : origE.length ≤ m) :
    let oe := p3 + 2 + (m + m) + n
    let p4 := p3 + 1 + 1 + (m + m) + n + m + n
    Assn.block (oe + origE.length) (m - origE.length) *
      Assn.block (p3 + 1 + 1 + (m + m) + n + m) n =
      Assn.block (oe + origE.length) (p4 - (oe + origE.length)) := by
  dsimp only
  rw [ft_block_merge (by wr_omega)]
  exact congrArg (Assn.block _) (by wr_omega)

private theorem collapse_p4_to_out {oe p4 m bPtr outPtr : ℕ}
    {origE socWords M_B : List ℕ} {f0 f1 f2 f3 : ℕ}
    (hoe : oe + origE.length ≤ p4) (hsoc : socWords.length ≤ 7 + (m + m))
    (h1 : p4 + 7 + (m + m) + 4 ≤ bPtr)
    (h2 : bPtr + M_B.length ≤ outPtr) :
    let p5 := p4 + 7 + (m + m)
    Assn.block (oe + origE.length) (p4 - (oe + origE.length)) *
      Assn.list p4 socWords *
      Assn.free (p4 + socWords.length) (7 + (m + m) - socWords.length) *
      (p5 ↦ f0) * (p5 + 1 ↦ f1) * (p5 + 2 ↦ f2) * (p5 + 3 ↦ f3) *
      Assn.block (p5 + 4) (bPtr - (p5 + 4)) *
      Assn.list bPtr M_B *
      Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) ≤
      Assn.block (oe + origE.length) (outPtr - (oe + origE.length)) := by
  dsimp only
  wr_set p5 := p4 + 7 + (m + m)
  have hsoc_b : Assn.list p4 socWords ≤ Assn.block p4 socWords.length := Assn.list_le_block rfl
  have hfree_b : Assn.free (p4 + socWords.length) (7 + (m + m) - socWords.length) ≤
      Assn.block (p4 + socWords.length) (7 + (m + m) - socWords.length) :=
    Assn.list_le_block (by simp)
  have hmb_b : Assn.list bPtr M_B ≤ Assn.block bPtr M_B.length := Assn.list_le_block rfl
  have hhdr : (p5 ↦ f0) * (p5 + 1 ↦ f1) * (p5 + 2 ↦ f2) * (p5 + 3 ↦ f3) ≤
      Assn.block p5 4 := by
    calc _ ≤ Assn.block p5 1 * Assn.block (p5 + 1) 1 * Assn.block (p5 + 2) 1 *
            Assn.block (p5 + 3) 1 :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (ft_pt_le_block _ _) (ft_pt_le_block _ _)) (ft_pt_le_block _ _)) (ft_pt_le_block _ _)
      _ = Assn.block p5 4 := by
        rw [ft_block_merge rfl, ft_block_merge (by wr_omega), ft_block_merge (by wr_omega)]
  have hstep : Assn.block (oe + origE.length) (p4 - (oe + origE.length)) *
      Assn.list p4 socWords *
      Assn.free (p4 + socWords.length) (7 + (m + m) - socWords.length) *
      ((p5 ↦ f0) * (p5 + 1 ↦ f1) * (p5 + 2 ↦ f2) * (p5 + 3 ↦ f3)) *
      Assn.block (p5 + 4) (bPtr - (p5 + 4)) *
      Assn.list bPtr M_B *
      Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) ≤
      Assn.block (oe + origE.length) (p4 - (oe + origE.length)) *
      Assn.block p4 socWords.length *
      Assn.block (p4 + socWords.length) (7 + (m + m) - socWords.length) *
      Assn.block p5 4 *
      Assn.block (p5 + 4) (bPtr - (p5 + 4)) *
      Assn.block bPtr M_B.length *
      Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) :=
    Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        le_rfl hsoc_b) hfree_b) hhdr) le_rfl) hmb_b) le_rfl
  calc _ = Assn.block (oe + origE.length) (p4 - (oe + origE.length)) *
        Assn.list p4 socWords *
        Assn.free (p4 + socWords.length) (7 + (m + m) - socWords.length) *
        ((p5 ↦ f0) * (p5 + 1 ↦ f1) * (p5 + 2 ↦ f2) * (p5 + 3 ↦ f3)) *
        Assn.block (p5 + 4) (bPtr - (p5 + 4)) *
        Assn.list bPtr M_B *
        Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) := by ac_rfl
    _ ≤ _ := hstep
    _ = Assn.block (oe + origE.length) (outPtr - (oe + origE.length)) := by
      rw [ft_block_merge (by wr_omega), ft_block_merge (by wr_omega), ft_block_merge (by wr_omega),
        ft_block_merge (by wr_omega), ft_block_merge (by wr_omega), ft_block_merge (by wr_omega)]
      exact congrArg (Assn.block _) (by wr_omega)

private lemma buildSoc_credit_le (n m : ℕ) :
    (n + (n + 1) + (m + m) + n + n + 1) + (1 + 1 + (m + m) + n + m + n) +
      compOffCost n m + (55 * n + 30) + (70 * n + 30) +
      inducedSubgraphCost n m + (160 * n + 40 * m + 250) + 120 ≤
      buildSocCost n m := by
  simp only [buildSocCost, compOffCost, inducedSubgraphCost]; wr_omega

set_option maxHeartbeats 600000 in
theorem flatTestBuildSoc_meets {w : ℕ} {p : Program}
    {f compOffP markHitP markVertsP indP emitSocP : ℕ}
    (hproc : p.procs[f]? = some (flatTestBuildSoc compOffP markHitP markVertsP indP emitSocP))
    (hco : Meets w p compOffP ((compOffSpec w).withCost fun x _ => compOffCost x.1.n x.1.m))
    (hmh : Meets w p markHitP ((markCompHitSpec w).withCost fun x _ => 55 * x.1 + 30))
    (hmv : Meets w p markVertsP ((markCompVertsSpec w).withCost fun x _ => 70 * x.1 + 30))
    (hind : Meets w p indP ((inducedSubgraphSpec w).withCost fun x _ =>
      inducedSubgraphCost x.1.n x.1.m))
    (hemit : Meets w p emitSocP ((emitCompassSocSpec w).withCost fun x _ =>
      160 * x.1.n + 40 * x.1.m + 250)) :
    Meets w p f ((flatTestBuildSocSpec w).withCost fun x _ => buildSocCost x.1.n x.1.m) := by
  sep_enter ⟨G, h, r, W, M_per, M_in⟩ with hG hh hr hPerLen hInLen hPer hIn hgfit hp1fit hw5
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hGenc_len : G.encode.length = 2 + G.m + G.m := by
    have := graph_encode_length G; wr_omega
  have hG0 : G.encode[0]'(by wr_omega) = G.n := by simp [Graph.encode]
  have hG1 : G.encode[1]'(by wr_omega) = G.m := by simp [Graph.encode, encPairs, Graph.m]
  wr_set sCO := G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1
  wr_set sInd := 1 + 1 + (G.m + G.m) + G.n + G.m + G.n
  wr_set sSoc := 7 + (G.m + G.m)
  have hsp_eq : buildSocSpace G.n G.m = sCO + (G.n + (G.n + (sInd + sSoc))) := by
    simp only [buildSocSpace, sCO, sInd, sSoc]; wr_omega
  sep_apply (congrArg (Assn.free p1) hsp_eq)
  sep_apply ft_free_split p1 sCO (G.n + (G.n + (sInd + sSoc)))
  sep_apply ft_free_split (p1 + sCO) G.n (G.n + (sInd + sSoc))
  sep_apply ft_free_split (p1 + sCO + G.n) G.n (sInd + sSoc)
  sep_apply ft_free_split (p1 + sCO + G.n + G.n) sInd sSoc
  apply ft_pull_free_to_tank (a := p1) (n := sCO)
  apply ft_pull_free_to_tank (a := p1 + sCO + G.n + G.n) (n := sInd)
  sep_step; rw [hG0] at hn; subst hn
  sep_step; rw [hG1] at hm; subst hm
  sep_step -- m2 := m + m
  unfold compOffSpec compOffAssn at hco
  sep_step from (G, M_per, 0) with hCO hstartN -- c := compOffP(...)
  have hLlen : L.length = G.n := hCO.1
  have hc_le : c ≤ G.n := hCO.2.1
  sep_step -- p2 := ...
  have hp2_eq : p2 = p1 + sCO := by wr_omega
  sep_step -- hit := p2
  sep_step -- mComp := p2 + n
  have hhit_free : Assn.free (p1 + sCO) G.n = Assn.list p2 (List.replicate G.n 0) := by
    rw [hp2_eq]; rfl
  have hmcomp_free : Assn.free (p1 + sCO + G.n) G.n =
      Assn.list (p2 + G.n) (List.replicate G.n 0) := by
    rw [hp2_eq]; rfl
  sep_apply hhit_free
  sep_apply hmcomp_free
  sep_step from (G.n, L, M_in) -- markHitP
  wr_set hitL := compHitList G.n L M_in
  have hhitLen : hitL.length = G.n := length_compHitList G.n L M_in
  sep_step from (G.n, L, M_per, hitL) -- markVertsP
  wr_set M_comp := compassMarkList G.n L M_per hitL
  have hMcompLen : M_comp.length = G.n := length_compassMarkList G.n L M_per hitL
  have hMcompSet : markSet M_comp = W.compassVerts :=
    markSet_compassMarkList hh hr W hPerLen hInLen hPer hIn hCO
  sep_step -- p3 := mComp + n
  have hp3_eq : p3 = p1 + sCO + G.n + G.n := by wr_omega
  have hind_tank : Assn.tank (p1 + sCO + G.n + G.n) sInd = Assn.tank p3 (sInd + 0) := by
    rw [hp3_eq]; simp
  sep_apply hind_tank
  sep_step from (G, M_comp, 0) -- p4 := indP(...)
  have hco_blk := collapse_co_to_p3 (p1 := p1) (n := G.n) (m := G.m) (c := c)
    (L := L) (hitL := hitL) (M_comp := M_comp) (N := N) hLlen hc_le hstartN hhitLen hMcompLen
  have hco_blk' : Assn.list p1 L *
      Assn.adj (p1 + G.n) (p1 + G.n + G.n + 1) c N *
      Assn.block (p1 + G.n + (c + 1)) (G.n - c) *
      Assn.block (p1 + G.n + G.n + 1 + start N c) (G.m + G.m - start N c) *
      Assn.block (p1 + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
      Assn.list p2 hitL *
      Assn.list mComp M_comp ≤ Assn.block p1 (p3 - p1) := by
    have he1 : p2 = p1 + G.n + G.n + 1 + (G.m + G.m) + G.n + G.n + 1 := by wr_omega
    have he2 : mComp = p1 + G.n + G.n + 1 + (G.m + G.m) + G.n + G.n + 1 + G.n := by wr_omega
    have he3 : p3 = p1 + G.n + G.n + 1 + (G.m + G.m) + G.n + G.n + 1 + G.n + G.n := by wr_omega
    rw [he1, he2, he3]; exact hco_blk
  sep_apply hco_blk'
  have htank0_1 : Assn.tank (p1 + sCO) 0 = 1 := by simp [Assn.tank, Assn.free]
  have htank0_2 : Assn.tank (p3 + sInd) 0 = 1 := by simp [Assn.tank, Assn.free]
  sep_apply htank0_1
  sep_apply htank0_2
  unfold subGraphAssn
  wr_set Gc := inducedGraph G M_comp
  wr_set origV := inducedOrigV G M_comp
  wr_set origE := inducedOrigE G M_comp
  wr_set S_comp := compassInducedSociety W M_comp
  have hGc_m_le : Gc.m ≤ G.m := by
    rw [show Gc = inducedGraph G M_comp from rfl, inducedGraph, subGraph_m]
    exact subOrigE_length_le G (inducedEdgePred M_comp)
  have hov_le : origV.length ≤ G.n := subOrigV_length_le G.n (markPred M_comp)
  have hoe_le : origE.length ≤ G.m := subOrigE_length_le G (inducedEdgePred M_comp)
  have hGc_len : Gc.encode.length = 2 + Gc.m + Gc.m := by
    have := graph_encode_length Gc; wr_omega
  have hGc_len' : (inducedGraph G M_comp).encode.length = 2 + Gc.m + Gc.m := hGc_len
  sep_step -- ov := p3 + 2 + m2
  have hp4_eq : p4 = p1 + sCO + G.n + G.n + sInd := by wr_omega
  have hsoc_len : S_comp.encode.length = 7 + 2 * Gc.m := by
    simp only [S_comp, Society.encode, compassInducedSociety, encList, List.length_append,
      List.length_cons, List.length_nil]
    wr_omega
  have hsoc_split : Assn.free (p1 + sCO + G.n + G.n + sInd) sSoc =
      Assn.free p4 (7 + 2 * Gc.m) * Assn.free (p4 + (7 + 2 * Gc.m)) (sSoc - (7 + 2 * Gc.m)) := by
    rw [← hp4_eq, ← ft_free_split]; congr 1; wr_omega
  sep_apply hsoc_split
  have hp4_fit : p4 + 7 + 2 * (inducedGraph G M_comp).m < 2 ^ w := by
    have hgm : (inducedGraph G M_comp).m ≤ G.m := hGc_m_le
    simp only [buildSocSpace] at hp1fit
    wr_omega
  sep_step from ⟨G, h, r, W, M_comp⟩ -- socLen := emitSocP(...)
  have hp3_blk := collapse_p3_to_ov (p1 := p1) (p3 := p3) (m := G.m) (Gc := Gc) (by wr_omega) hGc_m_le
  have hoe_blk := collapse_oe_to_p4 (p3 := p3) (n := G.n) (m := G.m) (origE := origE) hoe_le
  have hfree_soc_eq :
      Assn.free (p4 + (7 + 2 * Gc.m)) (sSoc - (7 + 2 * Gc.m)) =
      Assn.free (p4 + S_comp.encode.length) (7 + (G.m + G.m) - S_comp.encode.length) := by
    congr 1 <;> wr_omega
  have hov_blk_eq :
      Assn.block (p3 + 1 + 1 + (G.m + G.m) + origV.length) (G.n - origV.length) =
      Assn.block (ov + origV.length) (ov + G.n - (ov + origV.length)) := by
    congr 1 <;> wr_omega
  have hoe_list_eq :
      Assn.list (p3 + 1 + 1 + (G.m + G.m) + G.n) origE = Assn.list (ov + G.n) origE := by
    congr 1; wr_omega
  have hoe_blk_eq :
      Assn.block (p3 + 2 + (G.m + G.m) + G.n + origE.length)
        (p3 + 1 + 1 + (G.m + G.m) + G.n + G.m + G.n - (p3 + 2 + (G.m + G.m) + G.n + origE.length)) =
      Assn.block (ov + G.n + origE.length) (p4 - (ov + G.n + origE.length)) := by
    congr 1 <;> wr_omega
  have hp3_blk_eq :
      Assn.block p1 (p3 + 2 + (G.m + G.m) - p1) = Assn.block p1 (ov - p1) := by
    congr 1; wr_omega
  have hcred := buildSoc_credit_le G.n G.m
  sep_apply hp3_blk
  sep_apply hp3_blk_eq
  sep_apply hoe_blk
  sep_apply hov_blk_eq
  sep_apply hoe_list_eq
  sep_apply hoe_blk_eq
  sep_apply hfree_soc_eq
  sep_step -- return socLen

private lemma compassSoc_encode_len {G : Graph} {h r : ℕ} (W : Wall G h r) (M_comp : List ℕ) :
    (compassInducedSociety W M_comp).encode.length = 7 + 2 * (inducedGraph G M_comp).m := by
  have hlen := graph_encode_length (inducedGraph G M_comp)
  simp only [Society.encode, compassInducedSociety, encList, List.length_append,
    List.length_cons, List.length_nil]
  wr_omega

private lemma compassSoc_encode_get0 {G : Graph} {h r : ℕ} (W : Wall G h r) (M_comp : List ℕ)
    (h0 : 0 < (compassInducedSociety W M_comp).encode.length) :
    (compassInducedSociety W M_comp).encode[0]'h0 = (inducedOrigV G M_comp).length := by
  simp [Society.encode, compassInducedSociety, Graph.encode, inducedGraph, inducedOrigV, subGraph]

private lemma compassSoc_encode_get1 {G : Graph} {h r : ℕ} (W : Wall G h r) (M_comp : List ℕ)
    (h1 : 1 < (compassInducedSociety W M_comp).encode.length) :
    (compassInducedSociety W M_comp).encode[1]'h1 = (inducedOrigE G M_comp).length := by
  simp [Society.encode, compassInducedSociety, Graph.encode, encPairs, inducedGraph,
    inducedOrigE, subGraph, subEdges]

private lemma flatTestCore_credit_le (C_disk n m sSize : ℕ) (hs : sSize ≤ n + m) :
    buildSocCost n m + C_disk * (sSize + 1) + 200 ≤ (C_disk + 900) * (n + m + 1) := by
  have h1 : C_disk * (sSize + 1) ≤ C_disk * (n + m + 1) :=
    Nat.mul_le_mul_left C_disk (Nat.add_le_add_right hs 1)
  have h2 : (C_disk + 900) * (n + m + 1) = C_disk * (n + m + 1) + 900 * (n + m + 1) :=
    Nat.add_mul C_disk 900 (n + m + 1)
  simp only [buildSocCost] at *
  wr_omega

set_option maxHeartbeats 1200000 in
theorem flatTestCore_meets {w C_disk : ℕ} {p : Program}
    {f buildSocP diskP : ℕ}
    (hproc : p.procs[f]? = some (flatTestCore buildSocP diskP))
    (hbs : Meets w p buildSocP ((flatTestBuildSocSpec w).withCost fun x _ =>
      buildSocCost x.1.n x.1.m))
    (hdisk : Meets w p diskP (diskSpec w C_disk)) :
    Meets w p f (flatTestCoreSpec w C_disk) := by
  sep_enter ⟨G, h, r, W, M_per, M_in, rem⟩ with hG hh hr hPerLen hInLen hPer hIn hgfit hhpfit
  wr_set B := flatTestCoreBudget C_disk G
  have hw5 : 5 < 2 ^ w := by
    have : 900 ≤ B := by simp only [B, flatTestCoreBudget, Nat.add_mul]; wr_omega
    wr_omega
  have hGenc_len : G.encode.length = 2 + G.m + G.m := by
    have := graph_encode_length G; wr_omega
  have hG0 : G.encode[0]'(by wr_omega) = G.n := by simp [Graph.encode]
  have hG1 : G.encode[1]'(by wr_omega) = G.m := by simp [Graph.encode, encPairs, Graph.m]
  wr_set sBuild := buildSocSpace G.n G.m
  have hpre_le : 7 + sBuild + C_disk * (G.size + 1) ≤ B := by
    have hB_eq : B = C_disk * (G.size + 1) + 900 * (G.size + 1) :=
      Nat.add_mul C_disk 900 (G.size + 1)
    simp only [sBuild, buildSocSpace, Graph.size] at *; wr_omega
  have hB_split : B + rem = 7 + (sBuild + (B - 7 - sBuild + rem)) := by wr_omega
  sep_apply (congrArg (Assn.free hp) hB_split)
  sep_apply ft_free_split hp 7 (sBuild + (B - 7 - sBuild + rem))
  sep_apply ft_free_split (hp + 7) sBuild (B - 7 - sBuild + rem)
  have hhdr7 : Assn.free hp 7 =
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) *
      (hp + 4 ↦ 0) * (hp + 5 ↦ 0) * (hp + 6 ↦ 0) := by
    rw [show (7 : ℕ) = 1 + (1 + (1 + (1 + (1 + (1 + 1))))) by wr_omega,
      ft_free_split, ft_free_split, ft_free_split, ft_free_split, ft_free_split, ft_free_split]
    simp only [Assn.free, List.replicate_one, Assn.list_cons, Assn.list_nil, mul_one]
    have e2 : hp + 1 + 1 = hp + 2 := by wr_omega
    have e3 : hp + 1 + 1 + 1 = hp + 3 := by wr_omega
    have e4 : hp + 1 + 1 + 1 + 1 = hp + 4 := by wr_omega
    have e5 : hp + 1 + 1 + 1 + 1 + 1 = hp + 5 := by wr_omega
    have e6 : hp + 1 + 1 + 1 + 1 + 1 + 1 = hp + 6 := by wr_omega
    rw [e2, e3, e4, e5, e6]; ac_rfl
  sep_apply hhdr7
  sep_step; rw [hG0] at hn; subst hn
  sep_step; rw [hG1] at hm; subst hm
  sep_step -- m2 := m + m
  sep_step -- p1 := hp + 7
  sep_step from ⟨G, h, r, W, M_per, M_in⟩
    with hov_eq hoe_eq hp4_eq hMcompLen hMcompSet hsocEq -- socLen := buildSocP(...)
  have hGc_m_le : (inducedGraph G M_comp).m ≤ G.m := by
    rw [inducedGraph, subGraph_m]; exact subOrigE_length_le G (inducedEdgePred M_comp)
  have hov_le : (inducedOrigV G M_comp).length ≤ G.n := subOrigV_length_le G.n (markPred M_comp)
  have hoe_le : (inducedOrigE G M_comp).length ≤ G.m := subOrigE_length_le G (inducedEdgePred M_comp)
  have hsoc_len : (compassInducedSociety W M_comp).encode.length =
      7 + 2 * (inducedGraph G M_comp).m := compassSoc_encode_len W M_comp
  have hS0 : ∀ h0, (compassInducedSociety W M_comp).encode[0]'h0 =
      (inducedOrigV G M_comp).length := fun h0 => compassSoc_encode_get0 W M_comp h0
  have hS1 : ∀ h1, (compassInducedSociety W M_comp).encode[1]'h1 =
      (inducedOrigE G M_comp).length := fun h1 => compassSoc_encode_get1 W M_comp h1
  have hS_valid : (compassInducedSociety W M_comp).IsValid :=
    compassInducedSociety_isValid hG hh hr W hMcompSet
  have hS_size : (compassInducedSociety W M_comp).size ≤ G.size :=
    compassInducedSociety_size_le W M_comp
  have hFT_of : ∀ (B_1 : Finset ℕ) (res : Option Rendition),
      DiskBagGuarantees (compassInducedSociety W M_comp) B_1 →
      DiskResult (compassInducedSociety W M_comp) B_1 res →
      FlatTestResult W M_comp B_1 res :=
    fun _ _ hBG hDRes => flatTestResult_of_disk hG hh hr W hMcompLen hMcompSet hBG hDRes
  revert hsoc_len hS0 hS1 hS_valid hS_size hFT_of hsocEq
  generalize hS_eq : compassInducedSociety W M_comp = S_comp
  intro hsocEq hsoc_len hS0 hS1 hS_valid hS_size hFT_of
  sep_step -- p3 := ...
  sep_step -- ov := ...
  sep_step -- oe := ...
  sep_step -- p4 := ...
  have hp4_p5_fit : p4 + 7 + m2 < 2 ^ w := by
    simp only [sBuild, buildSocSpace] at hpre_le; wr_omega
  sep_step -- p5 := ...
  have hov_align : ov = ovPtr := by wr_omega
  have hoe_align : oe = oePtr := by wr_omega
  have hp4_align : p4 = socPtr := by wr_omega
  have hDisk_le : C_disk * (S_comp.size + 1) ≤ B - 7 - sBuild := by
    have : C_disk * (S_comp.size + 1) ≤ C_disk * (G.size + 1) :=
      Nat.mul_le_mul_left C_disk (Nat.add_le_add_right hS_size 1)
    wr_omega
  wr_set remDisk := (B - 7 - sBuild - C_disk * (S_comp.size + 1)) + rem
  have hdisk_free : Assn.free (hp + 7 + sBuild) (B - 7 - sBuild + rem) =
      Assn.free p5 (C_disk * (S_comp.size + 1) + remDisk) := by
    have ha : hp + 7 + sBuild = p5 := by simp only [sBuild, buildSocSpace]; wr_omega
    have hb : B - 7 - sBuild + rem = C_disk * (S_comp.size + 1) + remDisk := by wr_omega
    rw [ha, hb]
  sep_apply hdisk_free
  have hsoc_at_p4 : Assn.list socPtr S_comp.encode = Assn.list p4 S_comp.encode := by
    rw [hp4_align]
  sep_apply hsoc_at_p4
  have hp5_eq_sBuild : p5 = hp + 7 + sBuild := by simp only [sBuild, buildSocSpace]; wr_omega
  have hp5_disk_fit : p5 + C_disk * (S_comp.size + 1) + remDisk < 2 ^ w := by wr_omega
  sep_step from (S_comp, remDisk)
    with hdiskArgs hbp1 hbp2 houtv hvle hMBl hMBs hBG hDRes -- vDisk := diskP(...)
  sep_step; rw [hS0 (by wr_omega)] at hnc; subst hnc
  sep_step; rw [hS1 (by wr_omega)] at hmc; subst hmc
  sep_step -- mem[hp] := mem[p5]
  sep_step -- mem[hp + 1] := mem[p5 + 2]
  sep_step -- mem[hp + 2] := mem[p5 + 3]
  sep_step -- mem[hp + 3] := ov
  sep_step -- mem[hp + 4] := nc
  sep_step -- mem[hp + 5] := oe
  sep_step -- mem[hp + 6] := mc
  have hrem_split : Assn.free vDisk remDisk =
      Assn.free vDisk rem *
      Assn.free (vDisk + rem) (B - 7 - sBuild - C_disk * (S_comp.size + 1)) := by
    rw [show remDisk = rem + (B - 7 - sBuild - C_disk * (S_comp.size + 1)) by wr_omega]
    exact ft_free_split vDisk rem _
  sep_apply hrem_split
  have hmid_blk := collapse_p4_to_out (oe := oePtr) (p4 := socPtr) (m := G.m)
    (bPtr := bPtr) (outPtr := outPtr) (origE := inducedOrigE G M_comp)
    (socWords := S_comp.encode) (M_B := M_B)
    (f0 := diskFlag res) (f1 := bPtr) (f2 := outPtr) (f3 := (diskWords res).length)
    (by wr_omega) (by wr_omega) (by wr_omega) hbp2
  have hmid_blk' :
      Assn.block (oePtr + (inducedOrigE G M_comp).length)
        (socPtr - (oePtr + (inducedOrigE G M_comp).length)) *
      Assn.list p4 S_comp.encode *
      Assn.free (socPtr + S_comp.encode.length) (7 + (G.m + G.m) - S_comp.encode.length) *
      (p5 ↦ diskFlag res) * (p5 + 1 ↦ bPtr) * (p5 + 2 ↦ outPtr) *
      (p5 + 3 ↦ (diskWords res).length) *
      Assn.block (p5 + 4) (bPtr - (p5 + 4)) *
      Assn.list bPtr M_B *
      Assn.block (bPtr + M_B.length) (outPtr - (bPtr + M_B.length)) ≤
      Assn.block (oePtr + (inducedOrigE G M_comp).length)
        (outPtr - (oePtr + (inducedOrigE G M_comp).length)) := by
    have hp5_eq' : p5 = socPtr + 7 + (G.m + G.m) := by wr_omega
    rw [hp4_align, hp5_eq']; exact hmid_blk
  have hcred_core : buildSocCost G.n G.m + C_disk * (S_comp.size + 1) + 200 ≤ B :=
    flatTestCore_credit_le C_disk G.n G.m S_comp.size hS_size
  have hcred_int : (buildSocCost G.n G.m : ℤ) + (C_disk : ℤ) * ((S_comp.size : ℤ) + 1) + 200 ≤
      (B : ℤ) := by exact_mod_cast hcred_core
  have hvDisk_le_budget : vDisk ≤ hp + flatTestCoreBudget C_disk G := by
    change vDisk ≤ hp + B; wr_omega
  have hFT : FlatTestResult W M_comp B_1 res := hFT_of B_1 res hBG hDRes
  have hov_pt : (hp + 3 ↦ ov) = (hp + 3 ↦ ovPtr) := by rw [hov_align]
  have hoe_pt : (hp + 5 ↦ oe) = (hp + 5 ↦ oePtr) := by rw [hoe_align]
  sep_apply hov_pt
  sep_apply hoe_pt
  sep_apply hmid_blk'
  sep_step -- return vDisk
  sep_exists g, o, nb, mPer, mIn, hp, ovPtr, oePtr, outPtr, M_comp, B_1, res

set_option maxHeartbeats 800000 in
theorem flatTestMain_meets {w C_disk : ℕ} {p : Program} {f incP coreP : ℕ}
    (hproc : p.procs[f]? = some (flatTestMain incP coreP))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hcore : Meets w p coreP (flatTestCoreSpec w C_disk)) :
    Meets w p f (flatTestSpec w C_disk) := by
  sep_enter ⟨G, h, r, W, M_per, M_in, rem⟩ with hG hh hr hPerLen hInLen hPer hIn hgfit hhpfit
  wr_set B := flatTestBudget C_disk G
  wr_set Bcore := flatTestCoreBudget C_disk G
  wr_set sInc := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  have hGenc_len : G.encode.length = 2 + G.m + G.m := by
    have := graph_encode_length G; wr_omega
  have hG0 : G.encode[0]'(by wr_omega) = G.n := by simp [Graph.encode]
  have hB_ge : 7 + sInc + Bcore ≤ B := by
    have h1 : B = C_disk * (G.size + 1) + 1400 * (G.size + 1) := Nat.add_mul C_disk 1400 (G.size + 1)
    have h2 : Bcore = C_disk * (G.size + 1) + 900 * (G.size + 1) := Nat.add_mul C_disk 900 (G.size + 1)
    simp only [sInc, Graph.size] at *; wr_omega
  have hcred_main : sInc + incBuildCost G.n G.m + Bcore + 200 ≤ B := by
    have h1 : B = C_disk * (G.size + 1) + 1400 * (G.size + 1) := Nat.add_mul C_disk 1400 (G.size + 1)
    have h2 : Bcore = C_disk * (G.size + 1) + 900 * (G.size + 1) := Nat.add_mul C_disk 900 (G.size + 1)
    simp only [sInc, incBuildCost, Graph.size] at *; wr_omega
  have hB_split : B + rem = 7 + (sInc + (Bcore + ((B - 7 - sInc - Bcore) + rem))) := by wr_omega
  sep_apply (congrArg (Assn.free hp) hB_split)
  sep_apply ft_free_split hp 7 (sInc + (Bcore + ((B - 7 - sInc - Bcore) + rem)))
  sep_apply ft_free_split (hp + 7) sInc (Bcore + ((B - 7 - sInc - Bcore) + rem))
  have hhdr7 : Assn.free hp 7 =
      (hp ↦ 0) * (hp + 1 ↦ 0) * (hp + 2 ↦ 0) * (hp + 3 ↦ 0) *
      (hp + 4 ↦ 0) * (hp + 5 ↦ 0) * (hp + 6 ↦ 0) := by
    rw [show (7 : ℕ) = 1 + (1 + (1 + (1 + (1 + (1 + 1))))) by wr_omega,
      ft_free_split, ft_free_split, ft_free_split, ft_free_split, ft_free_split, ft_free_split]
    simp only [Assn.free, List.replicate_one, Assn.list_cons, Assn.list_nil, mul_one]
    have e2 : hp + 1 + 1 = hp + 2 := by wr_omega
    have e3 : hp + 1 + 1 + 1 = hp + 3 := by wr_omega
    have e4 : hp + 1 + 1 + 1 + 1 = hp + 4 := by wr_omega
    have e5 : hp + 1 + 1 + 1 + 1 + 1 = hp + 5 := by wr_omega
    have e6 : hp + 1 + 1 + 1 + 1 + 1 + 1 = hp + 6 := by wr_omega
    rw [e2, e3, e4, e5, e6]; ac_rfl
  sep_apply hhdr7
  apply ft_pull_free_to_tank (a := hp + 7) (n := sInc)
  sep_step; rw [hG0] at hn; subst hn
  sep_step -- pInc := hp + 7
  sep_step from (G, 0) -- pCore := incBuildP(g, pInc)
  sep_apply Wram.incAssn_eq (hp + 7) (hp + 7 + G.n + 1) (hp + 7 + G.n + 1 + (G.m + G.m)) G
  wr_set remCore := (B - 7 - sInc - Bcore) + rem
  have hpCore_eq : pCore = hp + 7 + sInc := by wr_omega
  have hfree_core : Assn.free (hp + 7 + sInc) (Bcore + remCore) =
      Assn.free pCore (Bcore + remCore) := by rw [hpCore_eq]
  sep_apply hfree_core
  sep_step from ⟨G, h, r, W, M_per, M_in, remCore⟩
    with hov1 hov2 hoe2 hout2 hvle hFT -- vEnd := coreP(...)
  -- Copy the 7-word output header from `pCore..pCore+6` to `hp..hp+6`
  sep_step -- mem[hp] := mem[pCore]
  sep_step -- mem[hp + 1] := mem[pCore + 1]
  sep_step -- mem[hp + 2] := mem[pCore + 2]
  sep_step -- mem[hp + 3] := mem[pCore + 3]
  sep_step -- mem[hp + 4] := mem[pCore + 4]
  sep_step -- mem[hp + 5] := mem[pCore + 5]
  sep_step -- mem[hp + 6] := mem[pCore + 6]
  sep_step -- return vEnd
  -- Collapse `incAssn` + old 7-word header at `pCore` + `block (pCore + 7) (ovPtr - (pCore + 7))`
  sep_apply (Wram.incAssn_eq (hp + 7) (hp + 7 + G.n + 1) (hp + 7 + G.n + 1 + (G.m + G.m)) G).symm
  sep_apply ft_incAssn_le_block (h := hp + 7) hG
  have hhdr_blk : (pCore ↦ diskFlag res) * (pCore + 1 ↦ outPtr) *
      (pCore + 2 ↦ (diskWords res).length) * (pCore + 3 ↦ ovPtr) *
      (pCore + 4 ↦ (inducedOrigV G M_comp).length) * (pCore + 5 ↦ oePtr) *
      (pCore + 6 ↦ (inducedOrigE G M_comp).length) ≤ Assn.block pCore 7 := by
    calc _ ≤ Assn.block pCore 1 * Assn.block (pCore + 1) 1 * Assn.block (pCore + 2) 1 *
            Assn.block (pCore + 3) 1 * Assn.block (pCore + 4) 1 * Assn.block (pCore + 5) 1 *
            Assn.block (pCore + 6) 1 :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
            (ft_pt_le_block _ _) (ft_pt_le_block _ _)) (ft_pt_le_block _ _))
            (ft_pt_le_block _ _)) (ft_pt_le_block _ _)) (ft_pt_le_block _ _))
          (ft_pt_le_block _ _)
      _ = Assn.block pCore 7 := by
        rw [ft_block_merge rfl, ft_block_merge (by wr_omega), ft_block_merge (by wr_omega),
          ft_block_merge (by wr_omega), ft_block_merge (by wr_omega), ft_block_merge (by wr_omega)]
  have hmerge_pre :
      Assn.block (hp + 7) sInc * Assn.block pCore 7 *
        Assn.block (pCore + 7) (ovPtr - (pCore + 7)) =
      Assn.block (hp + 7) (ovPtr - (hp + 7)) := by
    rw [ft_block_merge (by wr_omega), ft_block_merge (by wr_omega)]
    exact congrArg (Assn.block (hp + 7)) (by wr_omega)
  sep_apply hhdr_blk
  sep_apply hmerge_pre
  have hrem_split : Assn.free vEnd remCore =
      Assn.free vEnd rem * Assn.free (vEnd + rem) (B - 7 - sInc - Bcore) := by
    rw [show remCore = rem + (B - 7 - sInc - Bcore) by wr_omega]
    exact ft_free_split vEnd rem (B - 7 - sInc - Bcore)
  sep_apply hrem_split
  have htank0 : Assn.tank (hp + 7 + sInc) 0 = 1 := by simp [Assn.tank, Assn.free]
  sep_apply htank0
  sep_exists g, mPer, mIn, hp, ovPtr, oePtr, outPtr, M_comp, B_1, res

/-! ## Linkable module and `flatTest_algo` theorem -/

/-- Helper module for the wall flatness test (prefix `"ft_"`), parameterized by the prefixed name
of `Disk`'s entry procedure. Link alongside `wramGraphMod`, `arrayMod`, and `renameModule`. -/
def flatTestMod (diskEntryName : String) : Module String :=
  ⟨[("ft_markCompHit", fun _ => markCompHit),
    ("ft_markCompVerts", fun _ => markCompVerts),
    ("ft_scanIdx", fun _ => scanIdx),
    ("ft_emitCompassSoc", fun idx => emitCompassSoc (idx "copy") (idx "ft_scanIdx")),
    ("ft_buildSoc", fun idx => flatTestBuildSoc (idx "compOff") (idx "ft_markCompHit")
      (idx "ft_markCompVerts") (idx "inducedSubgraph") (idx "ft_emitCompassSoc")),
    ("ft_core", fun idx => flatTestCore (idx "ft_buildSoc") (idx diskEntryName)),
    ("ft_main", fun idx => flatTestMain (idx "incBuild") (idx "ft_core"))]⟩

theorem flatTestMod_noRand (diskEntryName : String) : (flatTestMod diskEntryName).NoRand := by
  unfold flatTestMod; wram_no_rand

private theorem flatTestMod_names (diskEntryName : String) :
    (flatTestMod diskEntryName).names =
      ["ft_markCompHit", "ft_markCompVerts", "ft_scanIdx", "ft_emitCompassSoc",
       "ft_buildSoc", "ft_core", "ft_main"] := rfl

private theorem flatTest_base_nodup :
    (["ft_markCompHit", "ft_markCompVerts", "ft_scanIdx", "ft_emitCompassSoc",
      "ft_buildSoc", "ft_core", "ft_main"] ++ wramGraphMod.names ++ arrayMod.names).Nodup := by
  fast_names_nodup

private theorem flatTest_base_not_ftdisk :
    ∀ y ∈ ["ft_markCompHit", "ft_markCompVerts", "ft_scanIdx", "ft_emitCompassSoc",
      "ft_buildSoc", "ft_core", "ft_main"] ++ wramGraphMod.names ++ arrayMod.names,
      y.toList.take 7 ≠ "ftdisk_".toList := by
  fast_names_no_prefix

/-- **Linear-time word-RAM wall flatness test (Section 13).**
Assuming `DiskContract`, there exist a fixed linear constant `C_disk` and one deterministic
linkable `Module String` `m` (`m.NoRand ∧ m.names.Nodup`), independent of wall dimensions `h, r`,
providing `coreEntry` (`flatTestCoreSpec w C_disk`) and `mainEntry` (`flatTestSpec w C_disk`) at
every word size `w`. -/
theorem flatTest_algo (hDisk : DiskContract) :
    ∃ (C_disk : ℕ) (m : Module String) (coreEntry mainEntry : String),
      m.NoRand ∧ m.names.Nodup ∧ coreEntry ∈ m.names ∧ mainEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx coreEntry) (flatTestCoreSpec w C_disk) ∧
        Meets w p (idx mainEntry) (flatTestSpec w C_disk) := by
  rcases hDisk with ⟨C_disk, mDisk, entryDisk, suppliedDisk, hDiskNoRand, hDiskNodup,
    hEntryDisk, _, hDiskMeets⟩
  let mDisk' := renameModule (fun s => "ftdisk_" ++ s) mDisk
  let mFT := flatTestMod ("ftdisk_" ++ entryDisk)
  let mAll : Module String :=
    ⟨mFT.procs ++ wramGraphMod.procs ++ arrayMod.procs ++ mDisk'.procs⟩
  have hNoRand : mAll.NoRand := by
    intro q hq idx
    simp only [mAll, List.mem_append] at hq
    rcases hq with ((hq | hq) | hq) | hq
    · exact flatTestMod_noRand _ q hq idx
    · exact wramGraphMod_noRand q hq idx
    · exact (by unfold arrayMod; wram_no_rand : arrayMod.NoRand) q hq idx
    · exact renameModule_noRand _ hDiskNoRand q hq idx
  have hBaseNodup : (mFT.names ++ wramGraphMod.names ++ arrayMod.names).Nodup := by
    rw [show mFT.names = _ from flatTestMod_names _]; exact flatTest_base_nodup
  have hDisjDisk : ∀ x ∈ mFT.names ++ wramGraphMod.names ++ arrayMod.names,
      x ∉ mDisk'.names := by
    intro x hx hxd
    rw [show mFT.names = _ from flatTestMod_names _] at hx
    rw [renameModule_names, List.mem_map] at hxd
    rcases hxd with ⟨s, _, rfl⟩
    have hneq := flatTest_base_not_ftdisk _ hx
    apply hneq
    simp [String.toList_append]
  have hNodup : mAll.names.Nodup := by
    have hnames : mAll.names =
        (mFT.names ++ wramGraphMod.names ++ arrayMod.names) ++ mDisk'.names := by
      simp [mAll, Module.names, List.map_append, List.append_assoc]
    rw [hnames, List.nodup_append]
    refine ⟨hBaseNodup, renameModule_names_nodup (fun a b h => by simpa using h) hDiskNodup,
      fun a ha b hb hab => hDisjDisk a ha (hab ▸ hb)⟩
  refine ⟨C_disk, mAll, "ft_core", "ft_main", hNoRand, hNodup,
    by simp [mAll, mFT, flatTestMod, Module.names],
    by simp [mAll, mFT, flatTestMod, Module.names], ?_⟩
  intro w p idx hpAll
  have hpFT : mFT.Placed p idx := fun n b hq => hpAll n b (by simp [mAll, hq])
  have hpWram : wramGraphMod.Placed p idx := fun n b hq => hpAll n b (by simp [mAll, hq])
  have hpArr : arrayMod.Placed p idx := fun n b hq => hpAll n b (by simp [mAll, hq])
  have hpDisk' : mDisk'.Placed p idx := fun n b hq => hpAll n b (by simp [mAll, hq])
  have hpDisk : mDisk.Placed p (idx ∘ fun s => "ftdisk_" ++ s) := placed_of_renameModule hpDisk'
  have hDiskEntry : Meets w p (idx ("ftdisk_" ++ entryDisk)) (diskSpec w C_disk) :=
    (hDiskMeets w p (idx ∘ fun s => "ftdisk_" ++ s) hpDisk).1
  have hCopy := copy_meets (w := w)
    (arrayMod_get hpArr (n := "copy") (s := copy) (by first | mem_step | simp [arrayMod]))
  have hPre := prefixSums_meets (w := w)
    (arrayMod_get hpArr (n := "prefixSums") (s := prefixSums) (by first | mem_step | simp [arrayMod]))
  have hMH := markCompHit_meets (w := w)
    (hpFT.get (n := "ft_markCompHit") (b := fun _ => markCompHit) (by first | mem_step | simp [mFT, flatTestMod]))
  have hMV := markCompVerts_meets (w := w)
    (hpFT.get (n := "ft_markCompVerts") (b := fun _ => markCompVerts) (by first | mem_step | simp [mFT, flatTestMod]))
  have hScan := scanIdx_meets (w := w)
    (hpFT.get (n := "ft_scanIdx") (b := fun _ => scanIdx) (by first | mem_step | simp [mFT, flatTestMod]))
  have hEmit := emitCompassSoc_meets
    (hpFT.get (n := "ft_emitCompassSoc")
      (b := fun idx => emitCompassSoc (idx "copy") (idx "ft_scanIdx"))
      (by first | mem_step | simp [mFT, flatTestMod])) hCopy hScan
  have hpInc := wramGraphMod_placed_inc hpWram
  have hpCO := wramGraphMod_placed_compOff hpWram
  have hpInd := wramGraphMod_placed_induced hpWram
  have hCore : Meets w p (idx "ft_core") (flatTestCoreSpec w C_disk) := by
    by_cases hw : 1 < 2 ^ w
    · have hCO := compOff_meets hw
        (hpCO.get (n := "compOff") (b := fun idx => compOff (idx "compOffLoop")) (by first | mem_step | simp [compOffMod]))
        (compOffLoop_meets hw
          (hpCO.get (n := "compOffLoop") (b := fun idx => compOffLoop (idx "compOffBfs")) (by first | mem_step | simp [compOffMod]))
          (compOffBfs_meets hw
            (hpCO.get (n := "compOffBfs") (b := fun idx => compOffBfs (idx "compOffScan")) (by first | mem_step | simp [compOffMod]))
            (compOffScan_meets hw
              (hpCO.get (n := "compOffScan") (b := fun _ => compOffScan) (by first | mem_step | simp [compOffMod])))))
      have hInd := inducedSubgraph_meets hw
        (hpInd.get (n := "inducedSubgraph") (b := fun _ => inducedSubgraph) (by first | mem_step | simp [inducedMod]))
      have hBS := flatTestBuildSoc_meets
        (hpFT.get (n := "ft_buildSoc")
          (b := fun idx => flatTestBuildSoc (idx "compOff") (idx "ft_markCompHit")
            (idx "ft_markCompVerts") (idx "inducedSubgraph") (idx "ft_emitCompassSoc"))
          (by first | mem_step | simp [mFT, flatTestMod]))
        hCO hMH hMV hInd hEmit
      exact flatTestCore_meets
        (hpFT.get (n := "ft_core")
          (b := fun idx => flatTestCore (idx "ft_buildSoc") (idx ("ftdisk_" ++ entryDisk)))
          (by first | mem_step | simp [mFT, flatTestMod]))
        hBS hDiskEntry
    · have hproc := hpFT.get (n := "ft_core")
        (b := fun idx => flatTestCore (idx "ft_buildSoc") (idx ("ftdisk_" ++ entryDisk)))
        (by first | mem_step | simp [mFT, flatTestMod])
      sep_enter ⟨G, h, r, W, M_per, M_in, rem⟩ with _ _ _ _ _ _ _ _ hfit
      have : 900 ≤ flatTestCoreBudget C_disk G := by
        simp only [flatTestCoreBudget, Nat.add_mul]; wr_omega
      wr_omega
  have hMain : Meets w p (idx "ft_main") (flatTestSpec w C_disk) := by
    by_cases hw : 1 < 2 ^ w
    · have hInc := incBuild_meets hw
        (hpInc.get (n := "incBuild")
          (b := fun idx => incBuild (idx "incCount") (idx "prefixSums") (idx "incFill"))
          (by first | mem_step | simp [incMod]))
        (incCount_meets hw (hpInc.get (n := "incCount") (b := fun _ => incCount) (by first | mem_step | simp [incMod])))
        hPre
        (incFill_meets hw (hpInc.get (n := "incFill") (b := fun _ => incFill) (by first | mem_step | simp [incMod])))
      exact flatTestMain_meets
        (hpFT.get (n := "ft_main")
          (b := fun idx => flatTestMain (idx "incBuild") (idx "ft_core"))
          (by first | mem_step | simp [mFT, flatTestMod]))
        hInc hCore
    · have hproc := hpFT.get (n := "ft_main")
        (b := fun idx => flatTestMain (idx "incBuild") (idx "ft_core"))
        (by first | mem_step | simp [mFT, flatTestMod])
      sep_enter ⟨G, h, r, W, M_per, M_in, rem⟩ with _ _ _ _ _ _ _ _ hfit
      have : 1400 ≤ flatTestBudget C_disk G := by
        simp only [flatTestBudget, Nat.add_mul]; wr_omega
      wr_omega
  exact ⟨hCore, hMain⟩

end MinorDecomp

module

public import MinorDecomp.Nest.L107ChildBounds
public import MinorDecomp.Nest.L107ChildPeelAlgoMain
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Word-RAM Helpers and Callee Contracts (`L107ChildPrepSpecs`)

Provides:
1. Zero-copy `encParts` focusing and assembly lemmas (`assn_list_split_sub`, `encParts_drop_take`,
   `assn_list_encParts_focus`, `assn_encParts_assemble`).
2. Small verified Word-RAM copy/relabel helpers (`l107CopyMap`, `l107CopyRevMap`, `l107CopyLabMap`).
3. Kind-generic Word-RAM `Spec`s (valid for EVERY `κ : BandKind`) for the external procedures
   `l107ChildBuildOpeningSetsSpec w`, `l107ChildRayEndsAndInnerSpec w` and
   `l107ChildHostFillSpec w`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## 1. Zero-copy `encParts` focusing and assembly lemmas -/

public section

theorem assn_list_split_sub (p : ℕ) (L : List ℕ) (a len : ℕ) (h : a + len ≤ L.length) :
    Assn.list p L =
      Assn.list p (L.take a) * Assn.list (p + a) ((L.drop a).take len) *
      Assn.list (p + a + len) (L.drop (a + len)) := by
  have h1 : L = L.take a ++ (L.drop a).take len ++ L.drop (a + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlen1 : (L.take a).length = a := List.length_take_of_le (by wr_omega)
  have hlen2 : ((L.drop a).take len).length = len := by
    rw [List.length_take, List.length_drop]; wr_omega
  conv_lhs => rw [h1]
  rw [Assn.list_append, Assn.list_append, List.length_append, hlen1, hlen2, Nat.add_assoc]

theorem l107_encParts_drop_take (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    ((encParts ls).drop (partStart ls i)).take (ls.getD i []).length = ls.getD i [] := by
  have hle : partStart ls i + (ls.getD i []).length ≤ (encParts ls).length :=
    partStart_add_le ls hi
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop]; wr_omega
  · intro j hj1 hj2
    rw [List.getElem_take, List.getElem_drop]
    have hlt : partStart ls i + j < (encParts ls).length := by wr_omega
    rw [← List.getD_eq_getElem _ 0 hlt, encParts_getD_part ls hi hj2,
      List.getD_eq_getElem _ 0 hj2]

theorem assn_list_encParts_focus (p : ℕ) (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    Assn.list p (encParts ls) =
      Assn.list p ((encParts ls).take (partStart ls i)) *
      Assn.list (p + partStart ls i) (ls.getD i []) *
      Assn.list (p + partStart ls i + (ls.getD i []).length)
        ((encParts ls).drop (partStart ls i + (ls.getD i []).length)) := by
  have hle := partStart_add_le ls hi
  rw [assn_list_split_sub p (encParts ls) (partStart ls i) (ls.getD i []).length hle,
    l107_encParts_drop_take ls hi]

theorem encParts_partStart_sub (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    partStart ls (i + 1) - partStart ls i = (ls.getD i []).length := by
  rw [partStart_succ ls hi]; wr_omega

theorem assn_encParts_assemble (p : ℕ) (ls : List (List ℕ)) :
    (p ↦ ls.length) * Assn.list (p + 1) (partStarts (ls.length + 2) ls) *
      Assn.list (p + ls.length + 2) ls.flatten =
    Assn.list p (encParts ls) := by
  unfold encParts
  rw [Assn.list_append, Assn.list_cons, List.length_cons, partStarts_length]
  have haddr : p + (ls.length + 1 + 1) = p + ls.length + 2 := by wr_omega
  rw [haddr, mul_assoc]

end

/-! ## 2. Reusable Word-RAM copy/relabel helpers -/

@[expose] public section

/-- Copy `len` words from `src` in reverse to `dst`, mapping each word `x` through `tbl[x]`. -/
wram_def l107CopyRevMap (src, tbl, dst, len) {
  for i in 0 .. len {
    j := len - 1 - i
    x := mem[src + j]
    y := mem[tbl + x]
    mem[dst + i] := y
  }
  return 0
}

def l107CopyRevMapCost (len : ℕ) : ℕ := 60 * len + 30

def l107CopyRevMapSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, tbl) args => ⨆ (src : ℕ) (pTbl : ℕ) (dst : ℕ),
    ⌜args = [src, pTbl, dst, xs.length] ∧ 1 < 2 ^ w ∧
      (∀ x ∈ xs, x < tbl.length) ∧
      src + xs.length < 2 ^ w ∧ pTbl + tbl.length < 2 ^ w ∧ dst + xs.length < 2 ^ w⌝ *
    Assn.list src xs * Assn.list pTbl tbl * Assn.free dst xs.length
  post := fun (xs, tbl) args ret => ⨆ (src : ℕ) (pTbl : ℕ) (dst : ℕ),
    ⌜args = [src, pTbl, dst, xs.length] ∧ ret = 0⌝ *
    Assn.list src xs * Assn.list pTbl tbl *
    Assn.list dst (xs.reverse.map fun x => tbl.getD x 0)

/-- Relabel `len` encoded `NodeMap` label words (`0` stays `0`, `v + 1` becomes `tbl[v] + 1`). -/
wram_def l107CopyLabMap (src, tbl, dst, len) {
  for i in 0 .. len {
    c := mem[src + i]
    if c == 0 {
      mem[dst + i] := 0
    } else {
      v := c - 1
      y := mem[tbl + v]
      mem[dst + i] := y + 1
    }
  }
  return 0
}

def l107CopyLabMapCost (len : ℕ) : ℕ := 75 * len + 30

def l107CopyLabMapSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, tbl) args => ⨆ (src : ℕ) (pTbl : ℕ) (dst : ℕ),
    ⌜args = [src, pTbl, dst, xs.length] ∧ 1 < 2 ^ w ∧
      (∀ c ∈ xs, c = 0 ∨ c - 1 < tbl.length) ∧
      (∀ v < tbl.length, tbl.getD v 0 + 1 < 2 ^ w) ∧
      src + xs.length < 2 ^ w ∧ pTbl + tbl.length < 2 ^ w ∧ dst + xs.length < 2 ^ w⌝ *
    Assn.list src xs * Assn.list pTbl tbl * Assn.free dst xs.length
  post := fun (xs, tbl) args ret => ⨆ (src : ℕ) (pTbl : ℕ) (dst : ℕ),
    ⌜args = [src, pTbl, dst, xs.length] ∧ ret = 0⌝ *
    Assn.list src xs * Assn.list pTbl tbl *
    Assn.list dst (xs.map fun c => if c = 0 then 0 else tbl.getD (c - 1) 0 + 1)

end

private lemma list_set_pref_at_prep {α : Type*} {A D : List α} {k : ℕ} {v : α}
    (hA : A.length = k) (hk : k < D.length) :
    (A ++ D.drop k).set k v = (A ++ [v]) ++ D.drop (k + 1) := by
  have hdrop : D.drop k = D[k]'hk :: D.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hdrop, List.set_append, ite_eq_right (by wr_omega), hA, Nat.sub_self, List.set_cons_zero,
    List.append_assoc, List.singleton_append]

public theorem l107CopyRevMap_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107CopyRevMap) :
    Meets w p f ((l107CopyRevMapSpec w).withCost fun x _ => l107CopyRevMapCost x.1.length) := by
  sep_enter ⟨xs, tbl⟩ with hw1 hdom hsrc htbl hdst
  dsimp only [l107CopyRevMapCost]
  let out := xs.reverse.map fun x => tbl.getD x 0
  have houtL : out.length = xs.length := by simp [out]
  let D := List.replicate xs.length 0
  have hDlen : D.length = xs.length := List.length_replicate
  have hinitD : Assn.free dst xs.length = Assn.list dst (out.take 0 ++ D.drop 0) := by
    simp [Assn.free, D]
  sep_apply hinitD
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[src, pTbl, dst, xs.length, i, st.1, st.2.1, st.2.2],
     i ≤ xs.length,
     50 * (xs.length - i) + 12,
     [Assn.list src xs, Assn.list pTbl tbl,
      Assn.list dst (out.take i ++ D.drop i)]⟩) with st
  · have hi : i < xs.length := by wr_omega
    have hj : xs.length - 1 - i < xs.length := by wr_omega
    have hx_lt : xs[xs.length - 1 - i]'hj < tbl.length := hdom _ (List.getElem_mem hj)
    have hout_i : out[i]'(houtL.symm ▸ hi) = tbl[xs[xs.length - 1 - i]'hj]'hx_lt := by
      simp only [out, List.getElem_map, List.getElem_reverse]
      exact List.getD_eq_getElem tbl 0 hx_lt
    have hset : (out.take i ++ D.drop i).set i (tbl[xs[xs.length - 1 - i]'hj]'hx_lt) =
        out.take (i + 1) ++ D.drop (i + 1) := by
      rw [list_set_pref_at_prep (by simp [houtL]; wr_omega) (by rw [hDlen]; exact hi), ← hout_i,
        List.take_succ_eq_append_getElem (houtL.symm ▸ hi)]
    sep_step
    sep_step
    sep_step
    sep_step
  · simp only [D, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil,
      List.take_of_length_le (le_of_eq houtL)]
    sep_step

public theorem l107CopyLabMap_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107CopyLabMap) :
    Meets w p f ((l107CopyLabMapSpec w).withCost fun x _ => l107CopyLabMapCost x.1.length) := by
  sep_enter ⟨xs, tbl⟩ with hw1 hdom hval hsrc htbl hdst
  dsimp only [l107CopyLabMapCost]
  let g : ℕ → ℕ := fun c => if c = 0 then 0 else tbl.getD (c - 1) 0 + 1
  let out := xs.map g
  have houtL : out.length = xs.length := List.length_map _
  let D := List.replicate xs.length 0
  have hDlen : D.length = xs.length := List.length_replicate
  have hinitD : Assn.free dst xs.length = Assn.list dst (out.take 0 ++ D.drop 0) := by
    simp [Assn.free, D]
  sep_apply hinitD
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[src, pTbl, dst, xs.length, i, st.1, st.2.1, st.2.2],
     i ≤ xs.length,
     60 * (xs.length - i) + 12,
     [Assn.list src xs, Assn.list pTbl tbl,
      Assn.list dst (out.take i ++ D.drop i)]⟩) with st
  · have hi : i < xs.length := by wr_omega
    sep_step
    sep_step
    · have hout_i : out[i]'(houtL.symm ▸ hi) = 0 := by simp [out, g, *]
      have hset : (out.take i ++ D.drop i).set i 0 = out.take (i + 1) ++ D.drop (i + 1) := by
        rw [list_set_pref_at_prep (by simp [houtL]; wr_omega) (by rw [hDlen]; exact hi), ← hout_i,
          List.take_succ_eq_append_getElem (houtL.symm ▸ hi)]
      sep_step
    · have hv_lt : xs[i]'hi - 1 < tbl.length := by
        rcases hdom _ (List.getElem_mem hi) with h0 | hlt
        · exfalso; wr_omega
        · exact hlt
      have hy_lt : tbl[xs[i]'hi - 1]'hv_lt + 1 < 2 ^ w := by
        have := hval _ hv_lt; rwa [List.getD_eq_getElem tbl 0 hv_lt] at this
      have hout_i : out[i]'(houtL.symm ▸ hi) = tbl[xs[i]'hi - 1]'hv_lt + 1 := by
        simp only [out, g, List.getElem_map]
        split_ifs with h0
        · exfalso; wr_omega
        · rw [List.getD_eq_getElem tbl 0 hv_lt]
      have hset : (out.take i ++ D.drop i).set i (tbl[xs[i]'hi - 1]'hv_lt + 1) =
          out.take (i + 1) ++ D.drop (i + 1) := by
        rw [list_set_pref_at_prep (by simp [houtL]; wr_omega) (by rw [hDlen]; exact hi), ← hout_i,
          List.take_succ_eq_append_getElem (houtL.symm ▸ hi)]
      sep_step
      sep_step
      sep_step
  · simp only [D, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil,
      List.take_of_length_le (le_of_eq houtL)]
    sep_step

/-! ## 3. Kind-generic Spec: `l107ChildBuildOpeningSetsSpec` -/

@[expose] public section

/-- Logical input for `l107ChildBuildOpeningSets`, valid for ANY `κ : BandKind`. -/
structure L107BuildSetsInput where
  D : ℕ → ℕ
  p : ℕ
  n : ℕ
  S : Society
  R : Rendition
  T : TracedMap S R
  hR : R.IsRendition S
  arcChoice : Fin R.cells.length → Bool
  s : ℕ
  C : Fin s → Cycle
  hN : T.IsNest hR C
  K : ℕ
  P : Fin K → Path
  c : ℕ
  κ : BandKind
  r : ℕ
  blk : Fin (κ.blocks * r) → Fin K
  L : List Path
  Gd : List Path
  gpairs : List (ℕ × ℕ)
  nG : Fin κ.openings → ℕ
  gap : (o : Fin κ.openings) → Fin (nG o) → Fin K
  d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap
  m : ℕ
  q : ℕ
  hmq : m + q = 3 * n
  Z₂ : Finset ℕ
  side : ℕ → Option (Fin κ.openings)
  hA : d.IsAssign m Z₂ side
  o : Fin κ.openings
  outM : List ℕ
  inTop : List ℕ
  houtM_len : outM.length = (d.sph o).M.F
  houtM_iff : ∀ z : Fin (d.sph o).M.F, outM.getD z.1 0 = 1 ↔ (d.sph o).outM m z
  houtM_01 : ∀ z < (d.sph o).M.F, outM.getD z 0 = 0 ∨ outM.getD z 0 = 1
  hinTop_len : inTop.length = (d.sph o).M.F
  hinTop_iff : ∀ z : Fin (d.sph o).M.F, inTop.getD z.1 0 = 1 ↔ (d.sph o).inTop z
  hinTop_01 : ∀ z < (d.sph o).M.F, inTop.getD z 0 = 0 ∨ inTop.getD z 0 = 1

def l107ChildBuildSetsScratch (nV nE sphLen : ℕ) : ℕ :=
  32 * (nV + nE + sphLen + 1)

def l107ChildBuildSetsCost (nV nE sphLen : ℕ) : ℕ :=
  1000 * (nV + nE + sphLen + 1)

/-- Kind-generic Word-RAM contract for `l107ChildBuildOpeningSets`. -/
noncomputable def l107ChildBuildOpeningSetsSpec (w : ℕ) : Spec L107BuildSetsInput where
  pre := fun s args =>
    let B := s.d.sph s.o
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let nC := B.cells.length
    let scrLen := l107ChildBuildSetsScratch nV nE B.words.length
    ⨆ (gEdgesP : ℕ) (regVP : ℕ) (regEP : ℕ) (coreVP : ℕ) (coreEP : ℕ) (z2P : ℕ) (sideP : ℕ)
      (sphP : ℕ) (outMP : ℕ) (inTopP : ℕ)
      (vListP : ℕ) (eListP : ℕ) (vCtrP : ℕ) (eCtrP : ℕ) (vInvP : ℕ) (eInvP : ℕ)
      (eCtrMaskP : ℕ) (rimSP : ℕ) (survKsP : ℕ) (isIntP : ℕ) (resP : ℕ) (scrP : ℕ),
      ⌜args = [nV, nE, s.m, s.n, s.o.1, gEdgesP, regVP, regEP, coreVP, coreEP, z2P, sideP,
               sphP, outMP, inTopP, vListP, eListP, vCtrP, eCtrP, vInvP, eInvP,
               eCtrMaskP, rimSP, survKsP, isIntP, resP, scrP] ∧
        s.S.graph.IsValid ∧ 2 < 2 ^ w ∧
        s.κ.openings + 1 < 2 ^ w ∧ nV + 1 < 2 ^ w ∧ nE + 1 < 2 ^ w ∧
        gEdgesP + 2 * nE < 2 ^ w ∧
        regVP + nV < 2 ^ w ∧ regEP + nE < 2 ^ w ∧
        coreVP + nV < 2 ^ w ∧ coreEP + nE < 2 ^ w ∧
        z2P + nV < 2 ^ w ∧ sideP + nV < 2 ^ w ∧
        sphP + B.words.length < 2 ^ w ∧
        outMP + B.M.F < 2 ^ w ∧ inTopP + B.M.F < 2 ^ w ∧
        vListP + nV < 2 ^ w ∧ eListP + nE < 2 ^ w ∧
        vCtrP + nV < 2 ^ w ∧ eCtrP + nE < 2 ^ w ∧
        vInvP + nV < 2 ^ w ∧ eInvP + nE < 2 ^ w ∧
        eCtrMaskP + nE < 2 ^ w ∧ rimSP + nV < 2 ^ w ∧
        survKsP + nC < 2 ^ w ∧ isIntP + nC < 2 ^ w ∧
        resP + 5 < 2 ^ w ∧ scrP + scrLen < 2 ^ w⌝ *
      Assn.list gEdgesP (s.S.graph.edges.flatMap fun p => [p.1, p.2]) *
      Assn.list regVP (setMask nV (s.d.regV s.m)) *
      Assn.list regEP (setMask nE (s.d.regE s.m)) *
      Assn.list coreVP (setMask nV B.coreV) *
      Assn.list coreEP (setMask nE B.coreE) *
      Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
      Assn.list sideP (sideWords nV s.side) *
      Assn.list sphP B.words *
      Assn.list outMP s.outM * Assn.list inTopP s.inTop *
      Assn.free vListP nV * Assn.free eListP nE *
      Assn.free vCtrP nV * Assn.free eCtrP nE *
      Assn.free vInvP nV * Assn.free eInvP nE *
      Assn.free eCtrMaskP nE * Assn.free rimSP nV *
      Assn.free survKsP nC * Assn.free isIntP nC *
      Assn.free resP 5 * Assn.free scrP scrLen *
      $ (l107ChildBuildSetsCost nV nE B.words.length : ℤ)
  post := fun s args ret =>
    let B := s.d.sph s.o
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let nC := B.cells.length
    let scrLen := l107ChildBuildSetsScratch nV nE B.words.length
    let vList := l107ChildSetList nV (s.d.holeV s.m s.Z₂ s.side s.o)
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let V_ctr := setList nV (s.d.ctrV s.m s.Z₂ s.side s.o)
    let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
    let survKs := B.l107PeelSurvKs s.m
    let isIntW := List.ofFn fun j => (B.l107PeelIsInt s.m (by have := s.hmq; wr_omega) j).toNat
    ⨆ (gEdgesP : ℕ) (regVP : ℕ) (regEP : ℕ) (coreVP : ℕ) (coreEP : ℕ) (z2P : ℕ) (sideP : ℕ)
      (sphP : ℕ) (outMP : ℕ) (inTopP : ℕ)
      (vListP : ℕ) (eListP : ℕ) (vCtrP : ℕ) (eCtrP : ℕ) (vInvP : ℕ) (eInvP : ℕ)
      (eCtrMaskP : ℕ) (rimSP : ℕ) (survKsP : ℕ) (isIntP : ℕ) (resP : ℕ) (scrP : ℕ),
      ⌜args = [nV, nE, s.m, s.n, s.o.1, gEdgesP, regVP, regEP, coreVP, coreEP, z2P, sideP,
               sphP, outMP, inTopP, vListP, eListP, vCtrP, eCtrP, vInvP, eInvP,
               eCtrMaskP, rimSP, survKsP, isIntP, resP, scrP] ∧ ret = 0⌝ *
      Assn.list gEdgesP (s.S.graph.edges.flatMap fun p => [p.1, p.2]) *
      Assn.list regVP (setMask nV (s.d.regV s.m)) *
      Assn.list regEP (setMask nE (s.d.regE s.m)) *
      Assn.list coreVP (setMask nV B.coreV) *
      Assn.list coreEP (setMask nE B.coreE) *
      Assn.list z2P (setMask nV (s.Z₂ : Set ℕ)) *
      Assn.list sideP (sideWords nV s.side) *
      Assn.list sphP B.words *
      Assn.list outMP s.outM * Assn.list inTopP s.inTop *
      Assn.list vListP vList * Assn.free (vListP + vList.length) (nV - vList.length) *
      Assn.list eListP eList * Assn.free (eListP + eList.length) (nE - eList.length) *
      Assn.list vCtrP V_ctr * Assn.free (vCtrP + V_ctr.length) (nV - V_ctr.length) *
      Assn.list eCtrP E_ctr * Assn.free (eCtrP + E_ctr.length) (nE - E_ctr.length) *
      Assn.list vInvP (List.ofFn fun v : Fin nV => l107ChildVInv vList v.1) *
      Assn.list eInvP (List.ofFn fun e : Fin nE => l107ChildEInv eList e.1) *
      Assn.list eCtrMaskP (setMask nE (s.d.ctrE s.m s.Z₂ s.side s.o)) *
      Assn.list rimSP (setMask nV (s.d.rimS s.m s.o)) *
      Assn.list survKsP (survKs.map Fin.val) *
        Assn.free (survKsP + survKs.length) (nC - survKs.length) *
      Assn.list isIntP isIntW * Assn.free (isIntP + isIntW.length) (nC - isIntW.length) *
      Assn.list resP [vList.length, eList.length, V_ctr.length, E_ctr.length, survKs.length] *
      Assn.block scrP scrLen

/-! ## 4. Kind-generic Spec: `l107ChildRayEndsAndInnerSpec` -/

/-- Logical input for `l107ChildRayEndsAndInner`, valid for ANY `κ : BandKind`. -/
structure L107RayInnerInput where
  D : ℕ → ℕ
  p : ℕ
  n : ℕ
  S : Society
  R : Rendition
  T : TracedMap S R
  hR : R.IsRendition S
  arcChoice : Fin R.cells.length → Bool
  s : ℕ
  C : Fin s → Cycle
  hN : T.IsNest hR C
  K : ℕ
  P : Fin K → Path
  c : ℕ
  κ : BandKind
  r : ℕ
  blk : Fin (κ.blocks * r) → Fin K
  L : List Path
  Gd : List Path
  gpairs : List (ℕ × ℕ)
  nG : Fin κ.openings → ℕ
  gap : (o : Fin κ.openings) → Fin (nG o) → Fin K
  d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap
  hs : 0 < s
  hP : T.IsRays hR arcChoice hN hs P
  hgap : ∀ o, StrictMono (gap o)
  m : ℕ
  q : ℕ
  hmq : m + q = 3 * n
  Z₂ : Finset ℕ
  side : ℕ → Option (Fin κ.openings)
  hA : d.IsAssign m Z₂ side
  o : Fin κ.openings

def l107ChildRayInnerScratch (sphLen nE : ℕ) : ℕ :=
  32 * (sphLen + nE + 1)

def l107ChildRayInnerCost (n cylLen sphLen : ℕ) : ℕ :=
  2000 * (n + 1) * (cylLen + sphLen + 1)

/-- Kind-generic Word-RAM contract for `l107ChildRayEndsAndInner`. -/
noncomputable def l107ChildRayEndsAndInnerSpec (w : ℕ) : Spec L107RayInnerInput where
  pre := fun s args =>
    let B := s.d.sph s.o
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let survKs := B.l107PeelSurvKs s.m
    let scrLen := l107ChildRayInnerScratch B.words.length nE
    ⨆ (cylP : ℕ) (gapP : ℕ) (cutP : ℕ) (rimSP : ℕ) (sphP : ℕ) (survKsP : ℕ)
      (eCtrMaskP : ℕ) (eListP : ℕ) (eInvP : ℕ) (rayEndsP : ℕ) (masksP : ℕ) (scrP : ℕ),
      ⌜args = [s.q, s.m, s.n, s.nG s.o, cylP, gapP, cutP, rimSP, sphP, survKsP, survKs.length,
               eCtrMaskP, eListP, eList.length, eInvP, rayEndsP, masksP, scrP] ∧
        2 < 2 ^ w ∧
        cylP + cylEnc.length < 2 ^ w ∧
        gapP + s.nG s.o < 2 ^ w ∧ cutP + s.nG s.o < 2 ^ w ∧
        rimSP + nV < 2 ^ w ∧ sphP + B.words.length < 2 ^ w ∧
        survKsP + survKs.length < 2 ^ w ∧
        eCtrMaskP + nE < 2 ^ w ∧ eListP + eList.length < 2 ^ w ∧ eInvP + nE < 2 ^ w ∧
        rayEndsP + s.nG s.o < 2 ^ w ∧ masksP + s.q * eList.length < 2 ^ w ∧
        scrP + scrLen < 2 ^ w⌝ *
      Assn.list cylP cylEnc *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.list cutP (List.ofFn fun k => s.d.cut s.o k) *
      Assn.list rimSP (setMask nV (s.d.rimS s.m s.o)) *
      Assn.list sphP B.words *
      Assn.list survKsP (survKs.map Fin.val) *
      Assn.list eCtrMaskP (setMask nE (s.d.ctrE s.m s.Z₂ s.side s.o)) *
      Assn.list eListP eList *
      Assn.list eInvP (List.ofFn fun e : Fin nE => l107ChildEInv eList e.1) *
      Assn.free rayEndsP (s.nG s.o) *
      Assn.free masksP (s.q * eList.length) *
      Assn.free scrP scrLen *
      $ (l107ChildRayInnerCost s.n cylEnc.length B.words.length : ℤ)
  post := fun s args ret =>
    let B := s.d.sph s.o
    let nV := s.S.graph.n
    let nE := s.S.graph.m
    let cylEnc := encodeCylinder s.T s.hR s.arcChoice s.hN s.P
    let eList := l107ChildSetList nE (s.d.holeE s.m s.Z₂ s.side s.o)
    let E_ctr := setList nE (s.d.ctrE s.m s.Z₂ s.side s.o)
    let survKs := B.l107PeelSurvKs s.m
    let scrLen := l107ChildRayInnerScratch B.words.length nE
    let rayEnds := List.ofFn fun k => s.d.rayEnd (m := s.m) s.hP (by have := s.hmq; wr_omega) s.o k
    let masksFlat := (List.ofFn fun i : Fin s.q =>
      l107ChildInnerMask B s.m s.q (by have := s.hmq; wr_omega) E_ctr eList i).flatten
    ⨆ (cylP : ℕ) (gapP : ℕ) (cutP : ℕ) (rimSP : ℕ) (sphP : ℕ) (survKsP : ℕ)
      (eCtrMaskP : ℕ) (eListP : ℕ) (eInvP : ℕ) (rayEndsP : ℕ) (masksP : ℕ) (scrP : ℕ),
      ⌜args = [s.q, s.m, s.n, s.nG s.o, cylP, gapP, cutP, rimSP, sphP, survKsP, survKs.length,
               eCtrMaskP, eListP, eList.length, eInvP, rayEndsP, masksP, scrP] ∧ ret = 0⌝ *
      Assn.list cylP cylEnc *
      Assn.list gapP (List.ofFn fun k => (s.gap s.o k).1) *
      Assn.list cutP (List.ofFn fun k => s.d.cut s.o k) *
      Assn.list rimSP (setMask nV (s.d.rimS s.m s.o)) *
      Assn.list sphP B.words *
      Assn.list survKsP (survKs.map Fin.val) *
      Assn.list eCtrMaskP (setMask nE (s.d.ctrE s.m s.Z₂ s.side s.o)) *
      Assn.list eListP eList *
      Assn.list eInvP (List.ofFn fun e : Fin nE => l107ChildEInv eList e.1) *
      Assn.list rayEndsP rayEnds *
      Assn.list masksP masksFlat *
      Assn.block scrP scrLen

/-! ## 5. Kind-generic W4 Spec: `l107ChildHostFillSpec` -/

/-- Logical input for `l107ChildHostFillWords`, valid for ANY `k = κ.openings`. -/
structure L107HostFillInput where
  G : Graph
  H : Rendition
  hout_lt : H.outer < H.map.F
  k : ℕ
  hole : Fin k → Fin H.cells.length
  hinj : Function.Injective hole
  Vh : Fin k → Set ℕ
  Eh : Fin k → Set ℕ
  Vf : Set ℕ
  Ef : Set ℕ
  dstCap : ℕ
  -- Where the list of the vertices and the list of the edges of each vortex cell are. They are
  -- part of the input, so that the post keeps the same places.
  vPtrs : Fin k → ℕ
  ePtrs : Fin k → ℕ

def l107ChildHostFillScratch (hostLen k : ℕ) : ℕ :=
  16 * (hostLen + k + 1)

def l107ChildHostFillCost (hostLen nV nE k : ℕ) : ℕ :=
  1000 * (hostLen + (k + 1) * (nV + nE) + 1)

/-- Separating conjunction of `Assn.list` over `Fin k`. -/
def assnSepFin {k : ℕ} (f : Fin k → Assn) : Assn :=
  (List.ofFn f).foldr (· * ·) Assn.emp

/-- Kind-generic Word-RAM contract for `l107ChildHostFillWords`. -/
noncomputable def l107ChildHostFillSpec (w : ℕ) : Spec L107HostFillInput where
  pre := fun s args =>
    let hostEnc := s.H.encode
    let vLists := fun o : Fin s.k => l107ChildSetList s.G.n (s.Vh o)
    let eLists := fun o : Fin s.k => l107ChildSetList s.G.m (s.Eh o)
    let vfList := l107ChildSetList s.G.n s.Vf
    let efList := l107ChildSetList s.G.m s.Ef
    let outEnc := (l107ChildHostRend s.G s.H s.hout_lt s.hole s.Vh s.Eh s.Vf s.Ef).encode
    let scrLen := l107ChildHostFillScratch hostEnc.length s.k
    let vPtrs := s.vPtrs
    let ePtrs := s.ePtrs
    ⨆ (hostP : ℕ) (holesP : ℕ) (vPtrsP : ℕ) (vLensP : ℕ) (ePtrsP : ℕ) (eLensP : ℕ)
      (vfP : ℕ) (efP : ℕ) (dstP : ℕ) (scrP : ℕ),
      ⌜args = [s.k, hostP, hostEnc.length, holesP, vPtrsP, vLensP, ePtrsP, eLensP,
               vfP, vfList.length, efP, efList.length, dstP, scrP] ∧
        outEnc.length ≤ s.dstCap ∧ 2 < 2 ^ w ∧
        s.H.map.F + 4 < 2 ^ w ∧ s.H.cells.length + 1 < 2 ^ w ∧
        hostP + hostEnc.length < 2 ^ w ∧ holesP + s.k < 2 ^ w ∧
        vPtrsP + s.k < 2 ^ w ∧ vLensP + s.k < 2 ^ w ∧
        ePtrsP + s.k < 2 ^ w ∧ eLensP + s.k < 2 ^ w ∧
        (∀ o : Fin s.k, vPtrs o + (vLists o).length < 2 ^ w ∧
          ePtrs o + (eLists o).length < 2 ^ w) ∧
        vfP + vfList.length < 2 ^ w ∧ efP + efList.length < 2 ^ w ∧
        dstP + s.dstCap < 2 ^ w ∧ scrP + scrLen < 2 ^ w⌝ *
      Assn.list hostP hostEnc *
      Assn.list holesP (List.ofFn fun o => (s.hole o).1) *
      Assn.list vPtrsP (List.ofFn vPtrs) *
      Assn.list vLensP (List.ofFn fun o => (vLists o).length) *
      Assn.list ePtrsP (List.ofFn ePtrs) *
      Assn.list eLensP (List.ofFn fun o => (eLists o).length) *
      assnSepFin (fun o => Assn.list (vPtrs o) (vLists o)) *
      assnSepFin (fun o => Assn.list (ePtrs o) (eLists o)) *
      Assn.list vfP vfList * Assn.list efP efList *
      Assn.free dstP s.dstCap * Assn.free scrP scrLen *
      $ (l107ChildHostFillCost hostEnc.length s.G.n s.G.m s.k : ℤ)
  post := fun s args ret =>
    let hostEnc := s.H.encode
    let vLists := fun o : Fin s.k => l107ChildSetList s.G.n (s.Vh o)
    let eLists := fun o : Fin s.k => l107ChildSetList s.G.m (s.Eh o)
    let vfList := l107ChildSetList s.G.n s.Vf
    let efList := l107ChildSetList s.G.m s.Ef
    let outEnc := (l107ChildHostRend s.G s.H s.hout_lt s.hole s.Vh s.Eh s.Vf s.Ef).encode
    let scrLen := l107ChildHostFillScratch hostEnc.length s.k
    let vPtrs := s.vPtrs
    let ePtrs := s.ePtrs
    ⨆ (hostP : ℕ) (holesP : ℕ) (vPtrsP : ℕ) (vLensP : ℕ) (ePtrsP : ℕ) (eLensP : ℕ)
      (vfP : ℕ) (efP : ℕ) (dstP : ℕ) (scrP : ℕ),
      ⌜args = [s.k, hostP, hostEnc.length, holesP, vPtrsP, vLensP, ePtrsP, eLensP,
               vfP, vfList.length, efP, efList.length, dstP, scrP] ∧
        ret = outEnc.length⌝ *
      Assn.list hostP hostEnc *
      Assn.list holesP (List.ofFn fun o => (s.hole o).1) *
      Assn.list vPtrsP (List.ofFn vPtrs) *
      Assn.list vLensP (List.ofFn fun o => (vLists o).length) *
      Assn.list ePtrsP (List.ofFn ePtrs) *
      Assn.list eLensP (List.ofFn fun o => (eLists o).length) *
      assnSepFin (fun o => Assn.list (vPtrs o) (vLists o)) *
      assnSepFin (fun o => Assn.list (ePtrs o) (eLists o)) *
      Assn.list vfP vfList * Assn.list efP efList *
      Assn.list dstP outEnc * Assn.free (dstP + outEnc.length) (s.dstCap - outEnc.length) *
      Assn.block scrP scrLen

end

end MinorDecomp

module

public import MinorDecomp.Nest.BandAlgoCropMath
public import MinorDecomp.Wall.Lemma131EmitEncode
public import WordRAM.Sep.Spec
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Leaf Word-RAM Procedures for Piece 1 (Restriction and Compaction)

Implements and verifies five deterministic linear-time Word-RAM leaf procedures computing the
pure functions of `BandAlgoCropMath.lean` verbatim:

1. `cropReadPartMeta`: reads `(partStart ls i, (ls.getD i []).length)` from `encParts ls`
   (`encodeCylinder`) in `O(1)`.
2. `cropAscCompact`: scans a `0/1` mask of length `N` in ascending order, outputting
   `kept = ascCompactList N mask` and an inverse index array `inv` matching `kept.idxOf` on
   all kept elements (`O(N + 1)`).
3. `cropCompactGraph`: emits `(compactGraphDet G vMask eMask).encode` directly from `G.encode`,
   `keptE`, and `vInv` (`O(m' + 1)`).
4. `cropLastInMask`: computes `lastIdxInMask mask vs` in a single scan (`O(|vs| + 1)`).
5. `cropPullVertMask`: computes `pullVertMask keptV maskOld` (`M_CI0` on `S_g`) in `O(n' + 1)`.
-/

namespace MinorDecomp.Nest

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wall

/-! ## Helper Lemmas on `Graph.encode` and `ascCompactList` Prefixes -/

private lemma flatMap_pairs_length (ps : List (ℕ × ℕ)) :
    (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length := by
  induction ps with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]; wr_omega

private lemma graph_encode_length (G : Graph) :
    G.encode.length = 2 + 2 * G.m := by
  unfold Graph.encode encPairs Graph.m
  simp only [List.length_cons, flatMap_pairs_length]
  wr_omega

private lemma flatMap_pairs_getElem (ps : List (ℕ × ℕ)) (i : ℕ) (hi : i < ps.length) :
    (ps.flatMap fun p => [p.1, p.2])[2 * i]'(by rw [flatMap_pairs_length]; wr_omega) = (ps[i]'hi).1 ∧
    (ps.flatMap fun p => [p.1, p.2])[2 * i + 1]'(by rw [flatMap_pairs_length]; wr_omega) = (ps[i]'hi).2 := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' < tl.length := by simpa using hi
      have h1 := ih i' hi'
      simpa [List.flatMap_cons, show 2 * (i' + 1) = (2 * i') + 2 by wr_omega] using h1

private lemma graph_encode_edge_getElem (G : Graph) (e : ℕ) (he : e < G.m) :
    G.encode[2 + 2 * e]'(by rw [graph_encode_length]; wr_omega) = (G.edge ⟨e, he⟩).1 ∧
    G.encode[2 + 2 * e + 1]'(by rw [graph_encode_length]; wr_omega) = (G.edge ⟨e, he⟩).2 := by
  have hpair := flatMap_pairs_getElem G.edges e he
  unfold Graph.encode encPairs Graph.edge
  simpa [show 2 + 2 * e = (2 * e) + 2 by wr_omega, show 2 + 2 * e + 1 = (2 * e + 1) + 2 by wr_omega]
    using hpair

private lemma ascCompactList_succ (mask : List ℕ) (i : ℕ) :
    ascCompactList (i + 1) mask =
      if mask.getD i 0 != 0 then ascCompactList i mask ++ [i] else ascCompactList i mask := by
  unfold ascCompactList
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs <;> simp

private lemma ascCompactList_length_le (N : ℕ) (mask : List ℕ) :
    (ascCompactList N mask).length ≤ N := by
  unfold ascCompactList
  exact le_trans (List.length_filter_le _ _) (by simp)

private lemma ascCompactList_idxOf_extend (mask : List ℕ) {i N : ℕ} (hi : i < N)
    (hmask : mask.getD i 0 ≠ 0) :
    (ascCompactList N mask).idxOf i = (ascCompactList i mask).length := by
  have hsplit : ascCompactList N mask =
      ascCompactList i mask ++ [i] ++
        ((List.range' (i + 1) (N - (i + 1))).filter fun j => mask.getD j 0 != 0) := by
    unfold ascCompactList
    have hr : List.range N = List.range i ++ [i] ++ List.range' (i + 1) (N - (i + 1)) := by
      apply List.ext_getElem
      · simp; wr_omega
      · intro t ht1 ht2
        rw [List.getElem_range]
        by_cases hti : t < i
        · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
            List.getElem_range]
        · by_cases hteq : t = i
          · subst hteq
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
            simp
          · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_range']
            simp only [List.length_append, List.length_range, List.length_cons, List.length_nil]
            wr_omega
    rw [hr, List.filter_append, List.filter_append, List.filter_cons, List.filter_nil,
      bne_iff_ne.mpr hmask]
    simp
  have hnotmem : i ∉ ascCompactList i mask := by
    intro hm
    have := (mem_ascCompactList i mask i).mp hm
    wr_omega
  rw [hsplit, List.append_assoc, List.idxOf_append_of_notMem hnotmem]
  simp

private def ascInvPrefix (mask : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun i =>
    if mask.getD i 0 != 0 then (ascCompactList i mask).length else 0

private lemma ascInvPrefix_length (mask : List ℕ) (k : ℕ) :
    (ascInvPrefix mask k).length = k := by
  simp [ascInvPrefix]

private lemma ascInvPrefix_succ (mask : List ℕ) (i : ℕ) :
    ascInvPrefix mask (i + 1) =
      ascInvPrefix mask i ++ [if mask.getD i 0 != 0 then (ascCompactList i mask).length else 0] := by
  unfold ascInvPrefix
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]

private lemma ascInvPrefix_getD_eq_idxOf (mask : List ℕ) (N : ℕ) {i : ℕ} (hi : i < N)
    (hmask : mask.getD i 0 ≠ 0) :
    (ascInvPrefix mask N).getD i 0 = (ascCompactList N mask).idxOf i := by
  rw [List.getD_eq_getElem _ _ (by simp [ascInvPrefix, hi])]
  simp only [ascInvPrefix, List.getElem_map, List.getElem_range, bne_iff_ne.mpr hmask, ↓reduceIte]
  exact (ascCompactList_idxOf_extend mask hi hmask).symm

/-! ## 1. `cropReadPartMeta`: Read Part Offset and Length from `encParts` in `O(1)` -/

@[expose] public section

/-- Read `(partStart ls i, (ls.getD i []).length)` from `encParts ls` at `pEnc` into `pOut[0..1]`,
returning the part length. -/
wram_def cropReadPartMeta (pEnc, i, pOut) {
  s := mem[pEnc + i + 1]
  e := mem[pEnc + i + 2]
  len := e - s
  mem[pOut + 0] := s
  mem[pOut + 1] := len
  return len
}

def cropReadPartMetaSpec (w : ℕ) : Spec (List (List ℕ) × ℕ) where
  pre := fun ⟨ls, i⟩ args =>
    ⨆ (pEnc : ℕ) (pOut : ℕ),
      ⌜args = [pEnc, i, pOut] ∧ i < ls.length ∧
        pEnc + (encParts ls).length < 2 ^ w ∧ pOut + 2 < 2 ^ w⌝ *
      Assn.list pEnc (encParts ls) * Assn.free pOut 2
  post := fun ⟨ls, i⟩ args ret =>
    ⨆ (pEnc : ℕ) (pOut : ℕ),
      ⌜args = [pEnc, i, pOut] ∧ ret = (ls.getD i []).length⌝ *
      Assn.list pEnc (encParts ls) *
      Assn.list pOut [partStart ls i, (ls.getD i []).length]

def cropReadPartMetaCost : ℕ := 50

end

public theorem cropReadPartMeta_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cropReadPartMeta) :
    Meets w p f ((cropReadPartMetaSpec w).withCost fun _ _ => cropReadPartMetaCost) := by
  sep_enter ⟨ls, i⟩ with hi hpEnc hpOut
  dsimp only [cropReadPartMetaCost]
  have hlen := encParts_length ls
  have hlt1 : i + 1 < (encParts ls).length := by wr_omega
  have hlt2 : i + 2 < (encParts ls).length := by wr_omega
  have hs : (encParts ls)[i + 1]'hlt1 = partStart ls i := by
    rw [← List.getD_eq_getElem _ 0 hlt1]
    exact encParts_getD_start ls (Nat.le_of_lt hi)
  have he : (encParts ls)[i + 2]'hlt2 = partStart ls (i + 1) := by
    rw [← List.getD_eq_getElem _ 0 hlt2]
    exact encParts_getD_start ls (Nat.succ_le_of_lt hi)
  have hsub : partStart ls (i + 1) - partStart ls i = (ls.getD i []).length := by
    rw [partStart_succ ls hi]; wr_omega
  have hfree : Assn.free pOut 2 = Assn.list pOut [0, 0] := by simp [Assn.free]
  sep_apply hfree
  sep_step; (try subst s); rw [hs]
  sep_step; (try subst e); rw [he]
  sep_step; (try subst len); rw [hsub]
  sep_step
  sep_step
  sep_step

/-! ## 2. `cropAscCompact`: Ascending Mask Compaction in `O(N + 1)` -/

@[expose] public section

/-- Scan `mask[0 .. N - 1]` in ascending order, writing `kept = ascCompactList N mask` to `pKept`,
inverse indices `inv` to `pInv`, and returning `kept.length`. -/
wram_def cropAscCompact (pMask, N, pKept, pInv) {
  k := 0
  for i in 0 .. N {
    b := mem[pMask + i]
    if b == 0 {
      mem[pInv + i] := 0
    } else {
      mem[pKept + k] := i
      mem[pInv + i] := k
      k := k + 1
    }
  }
  return k
}

def cropAscCompactSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun ⟨N, mask⟩ args =>
    ⨆ (pMask : ℕ) (pKept : ℕ) (pInv : ℕ),
      ⌜args = [pMask, N, pKept, pInv] ∧ mask.length = N ∧
        pMask + N < 2 ^ w ∧ pKept + N < 2 ^ w ∧ pInv + N < 2 ^ w⌝ *
      Assn.list pMask mask * Assn.free pKept N * Assn.free pInv N
  post := fun ⟨N, mask⟩ args ret =>
    let kept := ascCompactList N mask
    ⨆ (pMask : ℕ) (pKept : ℕ) (pInv : ℕ) (inv : List ℕ),
      ⌜args = [pMask, N, pKept, pInv] ∧ ret = kept.length ∧
        inv.length = N ∧
        (∀ i < N, mask.getD i 0 ≠ 0 → inv.getD i 0 = kept.idxOf i)⌝ *
      Assn.list pMask mask *
      Assn.list pKept kept * Assn.free (pKept + kept.length) (N - kept.length) *
      Assn.list pInv inv

def cropAscCompactCost (N : ℕ) : ℕ := 140 * N + 60

end

set_option maxHeartbeats 400000 in
public theorem cropAscCompact_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some cropAscCompact) :
    Meets w p f ((cropAscCompactSpec w).withCost fun x _ => cropAscCompactCost x.1) := by
  sep_enter ⟨N, mask⟩ with hmaskL hpMask hpKept hpInv
  dsimp only [cropAscCompactCost]
  let D := List.replicate N 0
  have hDlen : D.length = N := List.length_replicate
  have hinitK : Assn.free pKept N = Assn.list pKept (ascCompactList 0 mask ++ D.drop (ascCompactList 0 mask).length) := by
    simp [Assn.free, ascCompactList, D]
  have hinitI : Assn.free pInv N = Assn.list pInv (ascInvPrefix mask 0 ++ D.drop 0) := by
    simp [Assn.free, ascInvPrefix, D]
  sep_apply hinitK; sep_apply hinitI
  sep_step
  sep_for (fun i (b : ℕ) =>
    ⟨[pMask, N, pKept, pInv, (ascCompactList i mask).length, i, b],
     i ≤ N,
     110 * (N - i) + 20,
     [Assn.list pMask mask,
      Assn.list pKept (ascCompactList i mask ++ D.drop (ascCompactList i mask).length),
      Assn.list pInv (ascInvPrefix mask i ++ D.drop i)]⟩) with b
  · have hi : i < N := by wr_omega
    have hkle : (ascCompactList i mask).length ≤ i := ascCompactList_length_le i mask
    have hKlen : (ascCompactList i mask ++ D.drop (ascCompactList i mask).length).length = N := by
      simp [hDlen]; wr_omega
    have hIlen : (ascInvPrefix mask i ++ D.drop i).length = N := by
      simp [ascInvPrefix_length, hDlen]; wr_omega
    sep_step
    have hgetM : mask[i]'(by wr_omega) = mask.getD i 0 := (List.getD_eq_getElem mask 0 (by wr_omega)).symm
    sep_step
    · have hz' : mask.getD i 0 = 0 := by rw [← hgetM]; exact hcond
      have hkeepK : ascCompactList (i + 1) mask = ascCompactList i mask := by
        rw [ascCompactList_succ, hz']; simp
      have hsetI : (ascInvPrefix mask i ++ D.drop i).set i 0 =
          ascInvPrefix mask (i + 1) ++ D.drop (i + 1) := by
        have h1 := list_set_pref_at_emit (D := D) (pref := ascInvPrefix mask i)
          (i := i) (v := 0) (ascInvPrefix_length mask i) (by rw [hDlen]; wr_omega)
        rw [h1, ascInvPrefix_succ, hz']; simp
      sep_step
    · have hnz' : mask.getD i 0 ≠ 0 := by rw [← hgetM]; exact hcond
      have hsetK : (ascCompactList i mask ++ D.drop (ascCompactList i mask).length).set
          (ascCompactList i mask).length i =
          ascCompactList (i + 1) mask ++ D.drop (ascCompactList (i + 1) mask).length := by
        have h1 := list_set_pref_at_emit (D := D) (pref := ascCompactList i mask)
          (i := (ascCompactList i mask).length) (v := i) rfl (by rw [hDlen]; wr_omega)
        rw [h1, ascCompactList_succ, bne_iff_ne.mpr hnz']; simp
      have hsetI : (ascInvPrefix mask i ++ D.drop i).set i (ascCompactList i mask).length =
          ascInvPrefix mask (i + 1) ++ D.drop (i + 1) := by
        have h1 := list_set_pref_at_emit (D := D) (pref := ascInvPrefix mask i)
          (i := i) (v := (ascCompactList i mask).length) (ascInvPrefix_length mask i) (by rw [hDlen]; wr_omega)
        rw [h1, ascInvPrefix_succ, bne_iff_ne.mpr hnz']; simp
      have hlenSucc : (ascCompactList (i + 1) mask).length = (ascCompactList i mask).length + 1 := by
        rw [ascCompactList_succ, bne_iff_ne.mpr hnz']; simp
      sep_step; rw [hsetK]
      sep_step; rw [hsetI]
      sep_step
  · have hsplitK : Assn.list pKept (ascCompactList N mask ++ D.drop (ascCompactList N mask).length) =
        Assn.list pKept (ascCompactList N mask) *
        Assn.free (pKept + (ascCompactList N mask).length) (N - (ascCompactList N mask).length) := by
      rw [Assn.list_append, Assn.free]
      congr 2
      simp [D, List.drop_replicate]
    have hfinI : ascInvPrefix mask N ++ D.drop N = ascInvPrefix mask N := by
      simp [D]
    rw [hfinI]
    sep_apply hsplitK
    sep_step
    · exact ascInvPrefix_length mask N
    · intro i hi hnz
      exact ascInvPrefix_getD_eq_idxOf mask N hi hnz

/-! ## 3. `cropCompactGraph`: Emit `(compactGraphDet G vMask eMask).encode` in `O(m' + 1)` -/

@[expose] public section

/-- Emit `(compactGraphDet G vMask eMask).encode` from `G.encode`, `keptE`, `n'`, and `vInv`,
returning the emitted word length `2 + 2 * m'`. -/
wram_def cropCompactGraph (pG, pKeptE, m', n', pVInv, pOut) {
  mem[pOut + 0] := n'
  mem[pOut + 1] := m'
  for j in 0 .. m' {
    e := mem[pKeptE + j]
    u := mem[pG + 2 + 2 * e]
    v := mem[pG + 2 + 2 * e + 1]
    nu := mem[pVInv + u]
    nv := mem[pVInv + v]
    mem[pOut + 2 + 2 * j] := nu
    mem[pOut + 2 + 2 * j + 1] := nv
  }
  return 2 + 2 * m'
}

structure CompactGraphInput where
  G : Graph
  vMask : List ℕ
  eMask : List ℕ
  vInv : List ℕ

def cropCompactGraphSpec (w : ℕ) : Spec CompactGraphInput where
  pre := fun x args =>
    let keptV := ascCompactList x.G.n x.vMask
    let keptE := ascCompactList x.G.m x.eMask
    ⨆ (pG : ℕ) (pKeptE : ℕ) (pVInv : ℕ) (pOut : ℕ),
      ⌜args = [pG, pKeptE, keptE.length, keptV.length, pVInv, pOut] ∧
        x.vInv.length = x.G.n ∧
        (∀ e ∈ keptE, ∃ h : e < x.G.m,
          (x.G.edge ⟨e, h⟩).1 < x.G.n ∧ (x.G.edge ⟨e, h⟩).2 < x.G.n ∧
          x.vInv.getD (x.G.edge ⟨e, h⟩).1 0 = keptV.idxOf (x.G.edge ⟨e, h⟩).1 ∧
          x.vInv.getD (x.G.edge ⟨e, h⟩).2 0 = keptV.idxOf (x.G.edge ⟨e, h⟩).2) ∧
        pG + x.G.encode.length < 2 ^ w ∧
        pKeptE + keptE.length < 2 ^ w ∧
        pVInv + x.G.n < 2 ^ w ∧
        pOut + (2 + 2 * keptE.length) < 2 ^ w⌝ *
      Assn.list pG x.G.encode *
      Assn.list pKeptE keptE *
      Assn.list pVInv x.vInv *
      Assn.free pOut (2 + 2 * keptE.length)
  post := fun x args ret =>
    let keptV := ascCompactList x.G.n x.vMask
    let keptE := ascCompactList x.G.m x.eMask
    ⨆ (pG : ℕ) (pKeptE : ℕ) (pVInv : ℕ) (pOut : ℕ),
      ⌜args = [pG, pKeptE, keptE.length, keptV.length, pVInv, pOut] ∧
        ret = 2 + 2 * keptE.length⌝ *
      Assn.list pG x.G.encode *
      Assn.list pKeptE keptE *
      Assn.list pVInv x.vInv *
      Assn.list pOut (compactGraphDet x.G x.vMask x.eMask).encode

def cropCompactGraphCost (m' : ℕ) : ℕ := 200 * m' + 80

end

set_option maxHeartbeats 400000 in
public theorem cropCompactGraph_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some cropCompactGraph) :
    Meets w p f ((cropCompactGraphSpec w).withCost fun x _ =>
      cropCompactGraphCost (ascCompactList x.G.m x.eMask).length) := by
  sep_enter x with hvInvL hkeptE hpG hpKeptE hpVInv hpOut
  dsimp only [cropCompactGraphCost]
  wr_set keptV := ascCompactList x.G.n x.vMask
  wr_set keptE := ascCompactList x.G.m x.eMask
  let Gc := compactGraphDet x.G x.vMask x.eMask
  have hGcm : Gc.m = keptE.length := by simp [Gc, compactGraphDet, Graph.m, keptE]
  have hGcLen : Gc.encode.length = 2 + 2 * keptE.length := by
    rw [graph_encode_length, hGcm]
  let D := List.replicate (2 + 2 * keptE.length) 0
  have hDlen : D.length = 2 + 2 * keptE.length := List.length_replicate
  have hGc0 : Gc.encode[0]'(by wr_omega) = keptV.length := by
    simp [Gc, compactGraphDet, Graph.encode, keptV]
  have hGc1 : Gc.encode[1]'(by wr_omega) = keptE.length := by
    simp [Gc, compactGraphDet, Graph.encode, encPairs, keptE]
  have hGcE : ∀ (j : ℕ) (hj : j < keptE.length),
      let e := keptE[j]'hj
      ∀ (he : e < x.G.m),
        Gc.encode[2 + 2 * j]'(by wr_omega) = keptV.idxOf (x.G.edge ⟨e, he⟩).1 ∧
        Gc.encode[2 + 2 * j + 1]'(by wr_omega) = keptV.idxOf (x.G.edge ⟨e, he⟩).2 := by
    intro j hj e he
    have hj' : j < Gc.m := hGcm.symm ▸ hj
    have hge := graph_encode_edge_getElem Gc j hj'
    have hedge : Gc.edge ⟨j, hj'⟩ = (keptV.idxOf (x.G.edge ⟨e, he⟩).1, keptV.idxOf (x.G.edge ⟨e, he⟩).2) := by
      change (keptE.map fun e =>
        if h : e < x.G.m then (keptV.idxOf (x.G.edge ⟨e, h⟩).1, keptV.idxOf (x.G.edge ⟨e, h⟩).2) else (0, 0))[j]'(by simp [hj]) = _
      rw [List.getElem_map]
      exact dite_eq_left he
    rw [hedge] at hge
    exact hge
  let pref (k : ℕ) := Gc.encode.take (2 + 2 * k) ++ D.drop (2 + 2 * k)
  have hinit : Assn.free pOut (2 + 2 * keptE.length) = Assn.list pOut D := by simp [Assn.free, D]
  sep_apply hinit
  sep_step
  sep_step
  have hpref0 : (D.set 0 keptV.length).set 1 keptE.length = pref 0 := by
    apply List.ext_getElem
    · simp [pref, D, hGcLen]
    · intro t ht1 ht2
      rcases t with _ | _ | t'
      · rw [List.getElem_set_ne (by wr_omega), List.getElem_set_self]
        rw [List.getElem_append_left (by simp [hGcLen]), List.getElem_take, hGc0]
      · rw [List.getElem_set_self]
        rw [List.getElem_append_left (by simp [hGcLen]), List.getElem_take, hGc1]
      · rw [List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega)]
        rw [List.getElem_append_right (by simp [hGcLen])]
        simp [D]
  rw [hpref0]
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pG, pKeptE, keptE.length, keptV.length, pVInv, pOut, j,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     j ≤ keptE.length,
     140 * (keptE.length - j) + 25,
     [Assn.list pG x.G.encode, Assn.list pKeptE keptE, Assn.list pVInv x.vInv,
      Assn.list pOut (pref j)]⟩) with st
  · have hj : j < keptE.length := by wr_omega
    obtain ⟨he, hu_lt, hv_lt, hu_inv, hv_inv⟩ := hkeptE (keptE[j]'hj) (List.getElem_mem hj)
    have hGlen : x.G.encode.length = 2 + 2 * x.G.m := graph_encode_length x.G
    obtain ⟨hGu, hGv⟩ := graph_encode_edge_getElem x.G (keptE[j]'hj) he
    have hGu' : x.G.encode[2 * keptE[j] + 2]'(by wr_omega) = (x.G.edge ⟨keptE[j]'hj, he⟩).1 := by
      have : 2 * keptE[j] + 2 = 2 + 2 * keptE[j] := by wr_omega
      simpa only [this] using hGu
    have hGv' : x.G.encode[2 * keptE[j] + 3]'(by wr_omega) = (x.G.edge ⟨keptE[j]'hj, he⟩).2 := by
      have : 2 * keptE[j] + 3 = 2 + 2 * keptE[j] + 1 := by wr_omega
      simpa only [this] using hGv
    obtain ⟨hGcu, hGcv⟩ := hGcE j hj he
    have hprefL : (pref j).length = 2 + 2 * keptE.length := by
      simp [pref, hGcLen, hDlen]; wr_omega
    have hnu : x.vInv[(x.G.edge ⟨keptE[j]'hj, he⟩).1]'(by wr_omega) = keptV.idxOf (x.G.edge ⟨keptE[j]'hj, he⟩).1 :=
      (List.getD_eq_getElem x.vInv 0 (by wr_omega)).symm.trans hu_inv
    have hnv : x.vInv[(x.G.edge ⟨keptE[j]'hj, he⟩).2]'(by wr_omega) = keptV.idxOf (x.G.edge ⟨keptE[j]'hj, he⟩).2 :=
      (List.getD_eq_getElem x.vInv 0 (by wr_omega)).symm.trans hv_inv
    sep_step
    sep_step; subst u; rw [hGu']
    sep_step; subst v; rw [hGv']
    sep_step; subst nu; rw [hnu]
    sep_step; subst nv; rw [hnv]
    have hset1 : (pref j).set (2 * j + 2) (keptV.idxOf (x.G.edge ⟨keptE[j]'hj, he⟩).1) =
        Gc.encode.take (2 + 2 * j + 1) ++ D.drop (2 + 2 * j + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := Gc.encode.take (2 + 2 * j))
        (i := 2 + 2 * j) (v := keptV.idxOf (x.G.edge ⟨keptE[j]'hj, he⟩).1)
        (by simp [hGcLen]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show 2 * j + 2 = 2 + 2 * j by wr_omega, show pref j = _ from rfl, h1]; congr 1
      rw [List.take_succ_eq_append_getElem (by wr_omega), hGcu]
    have hset2 : (Gc.encode.take (2 + 2 * j + 1) ++ D.drop (2 + 2 * j + 1)).set
        (2 * j + 3) (keptV.idxOf (x.G.edge ⟨keptE[j]'hj, he⟩).2) = pref (j + 1) := by
      have h1 := list_set_pref_at_emit (D := D) (pref := Gc.encode.take (2 + 2 * j + 1))
        (i := 2 + 2 * j + 1) (v := keptV.idxOf (x.G.edge ⟨keptE[j]'hj, he⟩).2)
        (by simp [hGcLen]; wr_omega) (by rw [hDlen]; wr_omega)
      rw [show 2 * j + 3 = 2 + 2 * j + 1 by wr_omega, h1]
      have hidx : 2 + 2 * (j + 1) = 2 + 2 * j + 1 + 1 := by wr_omega
      dsimp only [pref]; rw [hidx]; congr 1
      rw [← hGcv, ← List.take_succ_eq_append_getElem (by wr_omega)]
    sep_step; rw [hset1]
    sep_step
  · have hfin : pref keptE.length = Gc.encode := by simp [pref, hGcLen, D]
    rw [hfin]
    have hret_lt : 2 + 2 * keptE.length < 2 ^ w := by wr_omega
    sep_step

/-! ## 4. `cropLastInMask`: Compute `lastIdxInMask mask vs` in `O(|vs| + 1)` -/

@[expose] public section

/-- Scan `vs[0 .. len - 1]` and return the last index `i` with `mask[vs[i]] ≠ 0` (or `0` if none),
matching `lastIdxInMask mask vs` verbatim. -/
wram_def cropLastInMask (pMask, pVs, len) {
  best := 0
  for i in 0 .. len {
    v := mem[pVs + i]
    b := mem[pMask + v]
    if b == 0 {
      tmp := 0
    } else {
      best := i
    }
  }
  return best
}

def cropLastInMaskSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun ⟨mask, vs⟩ args =>
    ⨆ (pMask : ℕ) (pVs : ℕ),
      ⌜args = [pMask, pVs, vs.length] ∧
        (∀ v ∈ vs, v < mask.length) ∧
        pMask + mask.length < 2 ^ w ∧ pVs + vs.length < 2 ^ w⌝ *
      Assn.list pMask mask * Assn.list pVs vs
  post := fun ⟨mask, vs⟩ args ret =>
    ⨆ (pMask : ℕ) (pVs : ℕ),
      ⌜args = [pMask, pVs, vs.length] ∧ ret = lastIdxInMask mask vs⌝ *
      Assn.list pMask mask * Assn.list pVs vs

def cropLastInMaskCost (len : ℕ) : ℕ := 120 * len + 40

end

private lemma lastIdxInMaskAux_append_singleton (mask : List ℕ) :
    ∀ (l : List ℕ) (v idx best : ℕ),
      lastIdxInMaskAux mask (l ++ [v]) idx best =
        if mask.getD v 0 != 0 then idx + l.length else lastIdxInMaskAux mask l idx best := by
  intro l
  induction l with
  | nil => intro v idx best; simp [lastIdxInMaskAux]
  | cons a as ih =>
    intro v idx best
    simp only [List.cons_append, lastIdxInMaskAux, ih, List.length_cons]
    split_ifs <;> wr_omega

private lemma lastIdxInMask_take_succ (mask vs : List ℕ) {i : ℕ} (hi : i < vs.length) :
    lastIdxInMask mask (vs.take (i + 1)) =
      if mask.getD (vs[i]'hi) 0 != 0 then i else lastIdxInMask mask (vs.take i) := by
  unfold lastIdxInMask
  rw [List.take_succ_eq_append_getElem hi, lastIdxInMaskAux_append_singleton,
    List.length_take_of_le (Nat.le_of_lt hi), Nat.zero_add]

public theorem cropLastInMask_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some cropLastInMask) :
    Meets w p f ((cropLastInMaskSpec w).withCost fun x _ => cropLastInMaskCost x.2.length) := by
  sep_enter ⟨mask, vs⟩ with hvsLt hpMask hpVs
  dsimp only [cropLastInMaskCost]
  sep_step
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[pMask, pVs, vs.length, lastIdxInMask mask (vs.take i), i, st.1, st.2.1, st.2.2],
     i ≤ vs.length,
     90 * (vs.length - i) + 15,
     [Assn.list pMask mask, Assn.list pVs vs]⟩) with st
  · have hi : i < vs.length := by wr_omega
    have hvi : vs[i]'hi < mask.length := hvsLt _ (List.getElem_mem hi)
    sep_step
    sep_step; subst b
    have hgetM : mask[vs[i]'hi]'hvi = mask.getD (vs[i]'hi) 0 :=
      (List.getD_eq_getElem mask 0 hvi).symm
    sep_step
    · have hz' : mask.getD (vs[i]'hi) 0 = 0 := by rw [← hgetM]; exact hcond
      have hstep : lastIdxInMask mask (vs.take (i + 1)) = lastIdxInMask mask (vs.take i) := by
        rw [lastIdxInMask_take_succ mask vs hi, hz']; simp
      sep_step
    · have hnz' : mask.getD (vs[i]'hi) 0 ≠ 0 := by rw [← hgetM]; exact hcond
      have hstep : lastIdxInMask mask (vs.take (i + 1)) = i := by
        rw [lastIdxInMask_take_succ mask vs hi, bne_iff_ne.mpr hnz']; simp
      sep_step
  · rw [List.take_length]
    sep_step

/-! ## 5. `cropPullVertMask`: Compute `pullVertMask keptV maskOld` (`M_CI0`) in `O(n' + 1)` -/

@[expose] public section

/-- Pull a vertex mask `maskOld` back through `keptV` of length `n'`, writing
`pullVertMask keptV maskOld` to `pOut` and returning `n'`. -/
wram_def cropPullVertMask (pKeptV, n', pMaskOld, pOut) {
  for u in 0 .. n' {
    v := mem[pKeptV + u]
    b := mem[pMaskOld + v]
    if b == 0 {
      mem[pOut + u] := 0
    } else {
      mem[pOut + u] := 1
    }
  }
  return n'
}

def cropPullVertMaskSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun ⟨keptV, maskOld⟩ args =>
    ⨆ (pKeptV : ℕ) (pMaskOld : ℕ) (pOut : ℕ),
      ⌜args = [pKeptV, keptV.length, pMaskOld, pOut] ∧
        (∀ v ∈ keptV, v < maskOld.length) ∧
        pKeptV + keptV.length < 2 ^ w ∧
        pMaskOld + maskOld.length < 2 ^ w ∧
        pOut + keptV.length < 2 ^ w⌝ *
      Assn.list pKeptV keptV * Assn.list pMaskOld maskOld * Assn.free pOut keptV.length
  post := fun ⟨keptV, maskOld⟩ args ret =>
    ⨆ (pKeptV : ℕ) (pMaskOld : ℕ) (pOut : ℕ),
      ⌜args = [pKeptV, keptV.length, pMaskOld, pOut] ∧ ret = keptV.length⌝ *
      Assn.list pKeptV keptV * Assn.list pMaskOld maskOld *
      Assn.list pOut (pullVertMask keptV maskOld)

def cropPullVertMaskCost (n' : ℕ) : ℕ := 130 * n' + 40

end

public theorem cropPullVertMask_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some cropPullVertMask) :
    Meets w p f ((cropPullVertMaskSpec w).withCost fun x _ => cropPullVertMaskCost x.1.length) := by
  sep_enter ⟨keptV, maskOld⟩ with hlt hpKeptV hpMaskOld hpOut
  dsimp only [cropPullVertMaskCost]
  let out := pullVertMask keptV maskOld
  have houtL : out.length = keptV.length := by simp [out, pullVertMask]
  let D := List.replicate keptV.length 0
  have hDlen : D.length = keptV.length := List.length_replicate
  let pref (k : ℕ) := out.take k ++ D.drop k
  have hinit : Assn.free pOut keptV.length = Assn.list pOut (pref 0) := by simp [Assn.free, pref, D]
  sep_apply hinit
  sep_for (fun u (st : ℕ × ℕ) =>
    ⟨[pKeptV, keptV.length, pMaskOld, pOut, u, st.1, st.2],
     u ≤ keptV.length,
     100 * (keptV.length - u) + 15,
     [Assn.list pKeptV keptV, Assn.list pMaskOld maskOld, Assn.list pOut (pref u)]⟩) with st
  · have hu : u < keptV.length := by wr_omega
    have hvu : keptV[u]'hu < maskOld.length := hlt _ (List.getElem_mem hu)
    have hprefL : (pref u).length = keptV.length := by simp [pref, houtL, hDlen]; wr_omega
    sep_step
    sep_step; subst b
    have hgetM : maskOld[keptV[u]'hu]'hvu = maskOld.getD (keptV[u]'hu) 0 :=
      (List.getD_eq_getElem maskOld 0 hvu).symm
    sep_step
    · have hz' : maskOld.getD (keptV[u]'hu) 0 = 0 := by rw [← hgetM]; exact hcond
      have hset : (pref u).set u 0 = pref (u + 1) := by
        have h1 := list_set_pref_at_emit (D := D) (pref := out.take u) (i := u) (v := 0)
          (by simp [houtL]; wr_omega) (by rw [hDlen]; wr_omega)
        rw [show pref u = _ from rfl, h1]; congr 1
        rw [List.take_succ_eq_append_getElem (by wr_omega)]
        simp only [out, pullVertMask, List.getElem_map]
        rw [hz']; simp
      sep_step
    · have hnz' : maskOld.getD (keptV[u]'hu) 0 ≠ 0 := by rw [← hgetM]; exact hcond
      have hset : (pref u).set u 1 = pref (u + 1) := by
        have h1 := list_set_pref_at_emit (D := D) (pref := out.take u) (i := u) (v := 1)
          (by simp [houtL]; wr_omega) (by rw [hDlen]; wr_omega)
        rw [show pref u = _ from rfl, h1]; congr 1
        rw [List.take_succ_eq_append_getElem (by wr_omega)]
        simp only [out, pullVertMask, List.getElem_map]
        rw [bne_iff_ne.mpr hnz']; simp
      sep_step
  · have hfin : pref keptV.length = out := by simp [pref, houtL, D]
    rw [hfin]
    sep_step

end MinorDecomp.Nest

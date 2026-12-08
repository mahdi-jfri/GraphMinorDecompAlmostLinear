module

public import MinorDecomp.Nest.L107ChildHostMath
public import WordRAM.Std.Array
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# W4: Deterministic Host Fill Sub-Procedures (`L107ChildHostProcs`)

Verified deterministic Word-RAM helper procedures for the host step of Lemma 10.7's children step,
valid for every `κ : BandKind` and every level `m ≤ 3 * n`:

- `l107HostBuildHoleMap`: fills a scratch lookup table `holeMap[0 .. nc - 1]` with `o + 1` at each
  `hole o` and `0` elsewhere in `O(k)` time.
- `l107HostEmitMapAndHdr`: writes `(l107ChildAddLoopMap H.map ⟨H.outer, hout_lt⟩).encode ++
  [H.outer, H.cells.length + 1]` at `dst` using `WordRAM.Std.copySpec`, without assuming
  `H.map.IsValid`.
- `l107HostEmitOneCell`: emits either the unchanged cell `H.cells[i]` or the replaced vortex cell
  `⟨H.cells[i].ports, vList o, eList o, H.cells[i].face⟩` at `dstPos` in `O(cLen + outLen)` time
  using `holeMap` and `WordRAM.Std.copySpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## 0. Array-of-lists ownership and encoding split helpers -/

@[expose] public section

/-- Ownership of `k` lists stored at pointer array `ptrs`. -/
def l107HostListArray (ptrs : List ℕ) (xss : List (List ℕ)) : Assn :=
  ((ptrs.zip xss).map fun (p, xs) => Assn.list p xs).prod

end

public section

lemma l107HostListArray_extract (ptrs : List ℕ) (xss : List (List ℕ))
    (hlen : xss.length = ptrs.length) (o : Fin ptrs.length) :
    l107HostListArray ptrs xss =
      Assn.list (ptrs[o.1]'o.2) (xss[o.1]'(hlen.symm ▸ o.2)) *
      l107HostListArray (ptrs.eraseIdx o.1) (xss.eraseIdx o.1) := by
  induction ptrs generalizing xss with
  | nil => exact Fin.elim0 o
  | cons p ps ih =>
    cases xss with
    | nil => simp at hlen
    | cons xs xss =>
      rcases o with ⟨val, hval⟩
      cases val with
      | zero => rfl
      | succ k =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hk : k < ps.length := by simp at hval; wr_omega
        have hrest := ih xss hlen ⟨k, hk⟩
        simp only [l107HostListArray, List.zip_cons_cons, List.map_cons, List.prod_cons,
          List.eraseIdx_cons_succ, List.getElem_cons_succ] at hrest ⊢
        rw [hrest]; ac_rfl

end

public lemma l107HostMap_split (H : Rendition) :
    H.encode = [H.map.F] ++ List.ofFn (fun z : Fin H.map.F => (H.map.t0 z).1) ++
      List.ofFn (fun z : Fin H.map.F => (H.map.t1 z).1) ++
      List.ofFn (fun z : Fin H.map.F => (H.map.t2 z).1) ++
      List.ofFn (fun z : Fin H.map.F => labCode (H.map.lab z)) ++
      [H.outer, H.cells.length] ++ H.cells.flatMap Cell.encode ++ [H.center] := by
  simp [Rendition.encode, NodeMap.encode, Map.encode, List.append_assoc]

public lemma l107HostCell_split (c : Cell) :
    c.encode = encList c.ports ++ encList c.verts ++ encList c.edges ++ [c.face] := rfl

public lemma l107HostMap_encode_len (M : NodeMap) : M.encode.length = 1 + 4 * M.F := by
  simp [NodeMap.encode, Map.encode]; wr_omega

public lemma l107Host_encode_len (H : Rendition) :
    H.encode.length = 4 + 4 * H.map.F + (H.cells.flatMap Cell.encode).length := by
  simp [Rendition.encode, l107HostMap_encode_len]; wr_omega

public lemma l107Host_cells_length_le_flatMap (cs : List Cell) :
    cs.length ≤ (cs.flatMap Cell.encode).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Cell.encode, encList]
    wr_omega

/-! ## 1. `l107HostBuildHoleMap` -/

@[expose] public section

/-- Lookup table of length `nc` storing `o.1 + 1` at index `(hole o).1` and `0` elsewhere. -/
noncomputable def l107HostHoleMap {nc k : ℕ} (hole : Fin k → Fin nc) : List ℕ :=
  List.ofFn fun i : Fin nc =>
    if h : ∃ o : Fin k, hole o = i then h.choose.1 + 1 else 0

/-- Fill `holeMapPtr[0 .. nc - 1]` (initially zero) with `o + 1` at each `holes[o]`. -/
wram_def l107HostBuildHoleMap (nOpenings, holesPtr, holeMapPtr) {
  for o in 0 .. nOpenings {
    h := mem[holesPtr + o]
    mem[holeMapPtr + h] := o + 1
  }
  return 0
}

def l107HostBuildHoleMapCost (k : ℕ) : ℕ := 35 * k + 25

structure L107HostBuildHoleMapInput where
  nc : ℕ
  k : ℕ
  hole : Fin k → Fin nc
  hinj : Function.Injective hole

def l107HostBuildHoleMapSpec (w : ℕ) : Spec L107HostBuildHoleMapInput where
  pre := fun s args =>
    let holesL := List.ofFn fun o : Fin s.k => (s.hole o).1
    ⨆ (pHoles : ℕ) (pHoleMap : ℕ),
      ⌜args = [s.k, pHoles, pHoleMap] ∧ 1 < 2 ^ w ∧
        s.k + 1 < 2 ^ w ∧ pHoles + s.k < 2 ^ w ∧ pHoleMap + s.nc < 2 ^ w⌝ *
      Assn.list pHoles holesL * Assn.free pHoleMap s.nc
  post := fun s args ret =>
    let holesL := List.ofFn fun o : Fin s.k => (s.hole o).1
    ⨆ (pHoles : ℕ) (pHoleMap : ℕ),
      ⌜args = [s.k, pHoles, pHoleMap] ∧ ret = 0⌝ *
      Assn.list pHoles holesL * Assn.list pHoleMap (l107HostHoleMap s.hole)

end

public theorem l107HostBuildHoleMap_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l107HostBuildHoleMap) :
    Meets w p f ((l107HostBuildHoleMapSpec w).withCost fun s _ =>
      l107HostBuildHoleMapCost s.k) := by
  sep_enter s with hw1 hk1 hpHoles hpHoleMap
  rcases s with ⟨nc, k, hole, hinj⟩
  dsimp only [l107HostBuildHoleMapCost] at *
  let holesL := List.ofFn fun o : Fin k => (hole o).1
  have hholesL : holesL.length = k := by simp [holesL]
  let prefMap : ℕ → List ℕ := fun t =>
    List.ofFn fun i : Fin nc =>
      if h : ∃ o : Fin k, o.1 < t ∧ hole o = i then h.choose.1 + 1 else 0
  have hprefLen : ∀ t, (prefMap t).length = nc := fun t => by simp [prefMap]
  have hpref0 : Assn.free pHoleMap nc = Assn.list pHoleMap (prefMap 0) := by
    change Assn.list pHoleMap (List.replicate nc 0) = Assn.list pHoleMap (prefMap 0)
    congr 1
    apply List.ext_getElem (by simp [prefMap])
    intro i hi _
    simp [prefMap]
  sep_apply hpref0
  sep_for (fun o (hOld : ℕ) =>
    ⟨[k, pHoles, pHoleMap, o, hOld], o ≤ k, 24 * (k - o) + 12,
     [Assn.list pHoles holesL, Assn.list pHoleMap (prefMap o)]⟩) with hOld
  · have ho : o < k := by wr_omega
    let fo : Fin k := ⟨o, ho⟩
    have hget : holesL[o]'(by simp [holesL, ho]) = (hole fo).1 := by
      simp [holesL, fo]
    have hlt : (hole fo).1 < nc := (hole fo).2
    have hplen : (prefMap o).length = nc := hprefLen o
    sep_step; (try subst h); rw [hget]
    sep_step
    have hstep : (prefMap o).set (hole fo).1 (o + 1) = prefMap (o + 1) := by
      apply List.ext_getElem (by simp [prefMap])
      intro j hj _
      have hj' : j < nc := by simp [prefMap] at hj; exact hj
      by_cases heq : j = (hole fo).1
      · subst heq
        rw [List.getElem_set_self, List.getElem_ofFn]
        have hex : ∃ o' : Fin k, o'.1 < o + 1 ∧ hole o' = hole fo := ⟨fo, by simp [fo], rfl⟩
        rw [dite_eq_left hex]
        have hch := hinj hex.choose_spec.2
        rw [hch]
      · rw [List.getElem_set_ne (Ne.symm heq), List.getElem_ofFn, List.getElem_ofFn]
        have hiff : (∃ o' : Fin k, o'.1 < o ∧ hole o' = ⟨j, hj'⟩) ↔
            (∃ o' : Fin k, o'.1 < o + 1 ∧ hole o' = ⟨j, hj'⟩) := by
          constructor
          · rintro ⟨o', h1, h2⟩; exact ⟨o', by wr_omega, h2⟩
          · rintro ⟨o', h1, h2⟩
            have hne : o' ≠ fo := fun h => heq (by rw [← h]; exact (congrArg Fin.val h2).symm)
            have hne' : o'.1 ≠ o := fun h => hne (Fin.ext h)
            exact ⟨o', by wr_omega, h2⟩
        by_cases hex : ∃ o' : Fin k, o'.1 < o ∧ hole o' = ⟨j, hj'⟩
        · have hex' := hiff.mp hex
          rw [dite_eq_left hex, dite_eq_left hex']
          have hch := hinj (hex.choose_spec.2.trans hex'.choose_spec.2.symm)
          rw [hch]
        · rw [dite_eq_right hex, dite_eq_right (fun h => hex (hiff.mpr h))]
    exact hstep
  · have hfull : prefMap k = l107HostHoleMap hole := by
      apply List.ext_getElem (by simp [prefMap, l107HostHoleMap])
      intro j hj _
      have hj' : j < nc := by simp [prefMap] at hj; exact hj
      simp only [prefMap, l107HostHoleMap, List.getElem_ofFn]
      have hiff : (∃ o' : Fin k, o'.1 < k ∧ hole o' = ⟨j, hj'⟩) ↔
          ∃ o' : Fin k, hole o' = ⟨j, hj'⟩ :=
        ⟨fun ⟨o', _, h⟩ => ⟨o', h⟩, fun ⟨o', h⟩ => ⟨o', o'.2, h⟩⟩
      by_cases hex : ∃ o' : Fin k, hole o' = ⟨j, hj'⟩
      · have hex' := hiff.mpr hex
        rw [dite_eq_left hex', dite_eq_left hex]
        have hch := hinj (hex'.choose_spec.2.trans hex.choose_spec.symm)
        rw [hch]
      · rw [dite_eq_right (fun h => hex (hiff.mp h)), dite_eq_right hex]
    rw [hfull]
    sep_step

/-! ## 2. `l107HostEmitMapAndHdr` -/

/-- Exact `NodeMap.encode` formula for `l107ChildAddLoopMap M x` without assuming `M.IsValid`,
writing `M.t1 x ↦ M.F + 1` before `x ↦ M.F` so `x` always takes precedence as in `Map.addLoop`. -/
public theorem l107HostAddLoopMap_encode (M : NodeMap) (x : Fin M.F) :
    (l107ChildAddLoopMap M x).encode =
      [M.F + 4] ++ l107ChildAddLoopT0 M.toMap ++
        (((List.ofFn (fun z : Fin M.F => (M.t1 z).1)).set (M.t1 x).1 (M.F + 1)).set x.1 M.F ++
          [x.1, (M.t1 x).1, M.F + 3, M.F + 2]) ++
        l107ChildAddLoopT2 M.toMap ++ l107ChildAddLoopLab M x := by
  have ht0 : List.ofFn (fun z : Fin (l107ChildAddLoopMap M x).F =>
      ((l107ChildAddLoopMap M x).t0 z).1) = l107ChildAddLoopT0 M.toMap := by
    unfold l107ChildAddLoopT0
    apply List.ext_getElem (by simp [l107ChildAddLoopMap_F])
    intro i h1 _
    have hi : i < M.F + 4 := by rw [List.length_ofFn, l107ChildAddLoopMap_F] at h1; exact h1
    rw [List.getElem_ofFn]
    by_cases hlt : i < M.F
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      change (M.toMap.extT0 ⟨i, hi⟩).1 = (M.t0 ⟨i, hlt⟩).1
      simp [Map.extT0, hlt, Map.oldFlag]
    · rw [List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_ofFn]
      change (M.toMap.extT0 ⟨i, hi⟩).1 = _
      have hcases : i = M.F ∨ i = M.F + 1 ∨ i = M.F + 2 ∨ i = M.F + 3 := by wr_omega
      rcases hcases with rfl | rfl | rfl | rfl <;>
        simp [Map.extT0, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
  have ht1 : List.ofFn (fun z : Fin (l107ChildAddLoopMap M x).F =>
      ((l107ChildAddLoopMap M x).t1 z).1) =
        (((List.ofFn (fun z : Fin M.F => (M.t1 z).1)).set (M.t1 x).1 (M.F + 1)).set x.1 M.F ++
          [x.1, (M.t1 x).1, M.F + 3, M.F + 2]) := by
    apply List.ext_getElem (by simp [l107ChildAddLoopMap_F])
    intro i h1 _
    have hi : i < M.F + 4 := by rw [List.length_ofFn, l107ChildAddLoopMap_F] at h1; exact h1
    rw [List.getElem_ofFn]
    by_cases hlt : i < M.F
    · rw [List.getElem_append_left (by simp [hlt])]
      change ((M.toMap.addLoop x).t1 ⟨i, hi⟩).1 = _
      simp only [Map.addLoop, dite_eq_left hlt]
      by_cases h0x : (⟨i, hlt⟩ : Fin M.F) = x
      · have hi0 : i = x.1 := congrArg Fin.val h0x
        rw [ite_eq_left h0x]
        simp only [Map.newFlag0, hi0]
        rw [List.getElem_set_self]
      · have hi0 : i ≠ x.1 := fun h => h0x (Fin.ext h)
        rw [ite_eq_right h0x, List.getElem_set_ne (Ne.symm hi0)]
        by_cases h1x : (⟨i, hlt⟩ : Fin M.F) = M.t1 x
        · have hi1 : i = (M.t1 x).1 := congrArg Fin.val h1x
          rw [ite_eq_left h1x]
          simp only [Map.newFlag1, hi1]
          rw [List.getElem_set_self]
        · have hi1 : i ≠ (M.t1 x).1 := fun h => h1x (Fin.ext h)
          rw [ite_eq_right h1x, List.getElem_set_ne (Ne.symm hi1), List.getElem_ofFn]
          rfl
    · rw [List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_set, List.length_ofFn]
      change ((M.toMap.addLoop x).t1 ⟨i, hi⟩).1 = _
      have hcases : i = M.F ∨ i = M.F + 1 ∨ i = M.F + 2 ∨ i = M.F + 3 := by wr_omega
      rcases hcases with rfl | rfl | rfl | rfl <;>
        simp [Map.addLoop, Map.oldFlag, Map.newFlag2, Map.newFlag3]
  have ht2 : List.ofFn (fun z : Fin (l107ChildAddLoopMap M x).F =>
      ((l107ChildAddLoopMap M x).t2 z).1) = l107ChildAddLoopT2 M.toMap := by
    unfold l107ChildAddLoopT2
    apply List.ext_getElem (by simp [l107ChildAddLoopMap_F])
    intro i h1 _
    have hi : i < M.F + 4 := by rw [List.length_ofFn, l107ChildAddLoopMap_F] at h1; exact h1
    rw [List.getElem_ofFn]
    by_cases hlt : i < M.F
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      change (M.toMap.extT2 ⟨i, hi⟩).1 = (M.t2 ⟨i, hlt⟩).1
      simp [Map.extT2, hlt, Map.oldFlag]
    · rw [List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_ofFn]
      change (M.toMap.extT2 ⟨i, hi⟩).1 = _
      have hcases : i = M.F ∨ i = M.F + 1 ∨ i = M.F + 2 ∨ i = M.F + 3 := by wr_omega
      rcases hcases with rfl | rfl | rfl | rfl <;>
        simp [Map.extT2, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
  have hlab : List.ofFn (fun z : Fin (l107ChildAddLoopMap M x).F =>
      labCode ((l107ChildAddLoopMap M x).lab z)) = l107ChildAddLoopLab M x := by
    unfold l107ChildAddLoopLab
    apply List.ext_getElem (by simp [l107ChildAddLoopMap_F])
    intro i h1 _
    have hi : i < M.F + 4 := by rw [List.length_ofFn, l107ChildAddLoopMap_F] at h1; exact h1
    rw [List.getElem_ofFn]
    by_cases hlt : i < M.F
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      change labCode ((BaseMap.addLoop ⟨M, fun _ => false⟩ x).lab ⟨i, hi⟩) = _
      simp only [hlt, labCode, dite_eq_left]
      rfl
    · rw [List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_ofFn]
      have hcases : i = M.F ∨ i = M.F + 1 ∨ i = M.F + 2 ∨ i = M.F + 3 := by wr_omega
      rcases hcases with rfl | rfl | rfl | rfl <;>
        (simp [l107ChildAddLoopMap, labCode]; rfl)
  simp only [NodeMap.encode, Map.encode, List.cons_append, List.nil_append, List.append_assoc]
  rw [ht0, ht1, ht2, hlab, l107ChildAddLoopMap_F]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

@[expose] public section

/-- Write `(l107ChildAddLoopMap H.map ⟨H.outer, hout_lt⟩).encode ++ [H.outer, H.cells.length + 1]`
at `dst` using `copyP`, returning `dst + H.map.encode.length + 18`. -/
wram_def l107HostEmitMapAndHdr (copyP : ℕ) (hostPtr, dst) {
  F := mem[hostPtr]
  F4 := F + 4
  f2 := F + F
  f3 := f2 + F
  f4 := f3 + F
  outer := mem[hostPtr + (1 + f4)]
  nc := mem[hostPtr + (2 + f4)]
  t1x := mem[hostPtr + (1 + F + outer)]
  lx := mem[hostPtr + (1 + f3 + outer)]
  mem[dst] := F4
  pos := dst + 1
  tmp := copyP(hostPtr + 1, pos, F)
  mem[pos + F] := F + 1
  mem[pos + (F + 1)] := F
  mem[pos + (F + 2)] := F + 3
  mem[pos + (F + 3)] := F + 2
  pos := pos + F4
  tmp := copyP(hostPtr + (1 + F), pos, F)
  mem[pos + t1x] := F + 1
  mem[pos + outer] := F
  mem[pos + F] := outer
  mem[pos + (F + 1)] := t1x
  mem[pos + (F + 2)] := F + 3
  mem[pos + (F + 3)] := F + 2
  pos := pos + F4
  tmp := copyP(hostPtr + (1 + f2), pos, F)
  mem[pos + F] := F + 2
  mem[pos + (F + 1)] := F + 3
  mem[pos + (F + 2)] := F
  mem[pos + (F + 3)] := F + 1
  pos := pos + F4
  tmp := copyP(hostPtr + (1 + f3), pos, F)
  mem[pos + F] := lx
  mem[pos + (F + 1)] := lx
  mem[pos + (F + 2)] := lx
  mem[pos + (F + 3)] := lx
  pos := pos + F4
  mem[pos] := outer
  mem[pos + 1] := nc + 1
  return pos + 2
}

def l107HostEmitMapAndHdrCost (F : ℕ) : ℕ := 80 * F + 380

structure L107HostEmitMapInput where
  H : Rendition
  hout_lt : H.outer < H.map.F

def l107HostEmitMapAndHdrSpec (w : ℕ) : Spec L107HostEmitMapInput where
  pre := fun s args =>
    ⨆ (pHost : ℕ) (pDst : ℕ),
      ⌜args = [pHost, pDst] ∧ 4 < 2 ^ w ∧
        s.H.cells.length + 1 < 2 ^ w ∧
        pHost + s.H.encode.length < 2 ^ w ∧
        pDst + s.H.map.encode.length + 18 < 2 ^ w⌝ *
      Assn.list pHost s.H.encode * Assn.free pDst (s.H.map.encode.length + 18)
  post := fun s args ret =>
    let M' := l107ChildAddLoopMap s.H.map ⟨s.H.outer, s.hout_lt⟩
    ⨆ (pHost : ℕ) (pDst : ℕ),
      ⌜args = [pHost, pDst] ∧ ret = pDst + s.H.map.encode.length + 18⌝ *
      Assn.list pHost s.H.encode *
      Assn.list pDst (M'.encode ++ [s.H.outer, s.H.cells.length + 1])

end

set_option maxHeartbeats 800000 in
public theorem l107HostEmitMapAndHdr_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l107HostEmitMapAndHdr copyP))
    (hCopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((l107HostEmitMapAndHdrSpec w).withCost fun s _ =>
      l107HostEmitMapAndHdrCost s.H.map.F) := by
  sep_enter s with hw4 hnc1 hpHost hpDst
  rcases s with ⟨H, hout_lt⟩
  dsimp only [l107HostEmitMapAndHdrCost] at *
  let F := H.map.F
  let outF : Fin F := ⟨H.outer, hout_lt⟩
  let t0L := List.ofFn fun z : Fin F => (H.map.t0 z).1
  let t1L := List.ofFn fun z : Fin F => (H.map.t1 z).1
  let t2L := List.ofFn fun z : Fin F => (H.map.t2 z).1
  let labL := List.ofFn fun z : Fin F => labCode (H.map.lab z)
  have hmLen : H.map.encode.length = 1 + 4 * F := l107HostMap_encode_len H.map
  have hhLen : H.encode.length = 4 + 4 * F + (H.cells.flatMap Cell.encode).length :=
    l107Host_encode_len H
  have hhost_split : Assn.list pHost H.encode =
      Assn.list pHost [F] *
      Assn.list (pHost + 1) t0L *
      Assn.list (pHost + (1 + F)) t1L *
      Assn.list (pHost + (1 + 2 * F)) t2L *
      Assn.list (pHost + (1 + 3 * F)) labL *
      Assn.list (pHost + (1 + 4 * F)) [H.outer, H.cells.length] *
      Assn.list (pHost + (3 + 4 * F)) (H.cells.flatMap Cell.encode ++ [H.center]) := by
    rw [l107HostMap_split H, List.append_assoc _ (H.cells.flatMap Cell.encode) [H.center]]
    simp only [Assn.list_append, List.length_append, List.length_ofFn, List.length_cons,
      List.length_nil]
    repeat (first | rfl | (apply congrArg₂ (· * ·)) | (congr 1; wr_omega))
  have hdst_split : Assn.free pDst (H.map.encode.length + 18) =
      Assn.list pDst [0] *
      Assn.list (pDst + 1) (List.replicate F 0) * Assn.list (pDst + 1 + F) [0, 0, 0, 0] *
      Assn.list (pDst + 1 + (F + 4)) (List.replicate F 0) *
        Assn.list (pDst + 1 + (F + 4) + F) [0, 0, 0, 0] *
      Assn.list (pDst + 1 + 2 * (F + 4)) (List.replicate F 0) *
        Assn.list (pDst + 1 + 2 * (F + 4) + F) [0, 0, 0, 0] *
      Assn.list (pDst + 1 + 3 * (F + 4)) (List.replicate F 0) *
        Assn.list (pDst + 1 + 3 * (F + 4) + F) [0, 0, 0, 0] *
      Assn.list (pDst + 1 + 4 * (F + 4)) [0, 0] := by
    rw [hmLen, show 1 + 4 * F + 18 = 1 + F + 4 + F + 4 + F + 4 + F + 4 + 2 by wr_omega]
    simp only [Assn.free_add']
    simp only [Assn.free]
    repeat (first | rfl | (apply congrArg₂ (· * ·)) | (congr 1; wr_omega))
  have ht1x_g : t1L.getD H.outer 0 = (H.map.t1 outF).1 := by
    dsimp only [t1L]; rw [List.getD_eq_getElem _ _ (by simp; exact hout_lt), List.getElem_ofFn]
  have hlx_g : labL.getD H.outer 0 = labCode (H.map.lab outF) := by
    dsimp only [labL]; rw [List.getD_eq_getElem _ _ (by simp; exact hout_lt), List.getElem_ofFn]
  have ht1x_lt : (H.map.t1 outF).1 < F := (H.map.t1 outF).2
  sep_apply hhost_split; sep_apply hdst_split
  sep_step; (try subst F_1); simp only [List.getElem_cons_zero]
  sep_step; sep_step; sep_step; sep_step
  (try subst F4); (try subst f2); (try subst f3); (try subst f4)
  rw [show F + F = 2 * F by wr_omega, show 2 * F + F = 3 * F by wr_omega,
      show 3 * F + F = 4 * F by wr_omega]
  have ht0L : t0L.length = F := by simp [t0L]
  have ht1L : t1L.length = F := by simp [t1L]
  have ht2L : t2L.length = F := by simp [t2L]
  have hlabL : labL.length = F := by simp [labL]
  sep_step; (try subst outer)
  sep_step; (try subst nc)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  sep_step; (try subst t1x); rw [← List.getD_eq_getElem _ 0 (by simp [t1L]; exact hout_lt), ht1x_g]
  sep_step; (try subst lx); rw [← List.getD_eq_getElem _ 0 (by simp [labL]; exact hout_lt), hlx_g]
  sep_step; sep_step
  -- t0
  sep_step from ((t0L, List.replicate F 0) : List ℕ × List ℕ)
  sep_step; sep_step; sep_step; sep_step; sep_step; (try subst pos)
  -- t1
  sep_step from ((t1L, List.replicate F 0) : List ℕ × List ℕ)
  sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; (try subst pos)
  -- t2
  rw [show pDst + 1 + (F + 4) + (F + 4) = pDst + 1 + 2 * (F + 4) by wr_omega]
  sep_step from ((t2L, List.replicate F 0) : List ℕ × List ℕ)
  sep_step; sep_step; sep_step; sep_step; sep_step; (try subst pos)
  -- lab
  rw [show pDst + 1 + 2 * (F + 4) + (F + 4) = pDst + 1 + 3 * (F + 4) by wr_omega]
  sep_step from ((labL, List.replicate F 0) : List ℕ × List ℕ)
  sep_step; sep_step; sep_step; sep_step; sep_step; (try subst pos)
  -- outer, nc + 1
  rw [show pDst + 1 + 3 * (F + 4) + (F + 4) = pDst + 1 + 4 * (F + 4) by wr_omega]
  sep_step; sep_step
  -- Re-merge host and dst
  sep_apply hhost_split.symm
  have hdst_merge :
      Assn.list pDst (([0] : List ℕ).set 0 (F + 4)) *
      Assn.list (pDst + 1) t0L *
      Assn.list (pDst + 1 + F) ((((([0, 0, 0, 0] : List ℕ).set 0 (F + 1)).set 1 F).set 2 (F + 3)).set 3 (F + 2)) *
      Assn.list (pDst + 1 + (F + 4)) ((t1L.set (H.map.t1 outF).1 (F + 1)).set H.outer F) *
      Assn.list (pDst + 1 + (F + 4) + F) ((((([0, 0, 0, 0] : List ℕ).set 0 H.outer).set 1 (H.map.t1 outF).1).set 2 (F + 3)).set 3 (F + 2)) *
      Assn.list (pDst + 1 + 2 * (F + 4)) t2L *
      Assn.list (pDst + 1 + 2 * (F + 4) + F) ((((([0, 0, 0, 0] : List ℕ).set 0 (F + 2)).set 1 (F + 3)).set 2 F).set 3 (F + 1)) *
      Assn.list (pDst + 1 + 3 * (F + 4)) labL *
      Assn.list (pDst + 1 + 3 * (F + 4) + F) ((((([0, 0, 0, 0] : List ℕ).set 0 (labCode (H.map.lab outF))).set 1 (labCode (H.map.lab outF))).set 2 (labCode (H.map.lab outF))).set 3 (labCode (H.map.lab outF))) *
      Assn.list (pDst + 1 + 4 * (F + 4)) (([0, 0] : List ℕ).set 0 H.outer |>.set 1 (H.cells.length + 1)) =
      Assn.list pDst ((l107ChildAddLoopMap H.map outF).encode ++ [H.outer, H.cells.length + 1]) := by
    rw [l107HostAddLoopMap_encode H.map outF]
    unfold l107ChildAddLoopT0 l107ChildAddLoopT2 l107ChildAddLoopLab
    simp only [Assn.list_append, List.set_cons_zero, List.set_cons_succ, List.length_cons,
      List.length_nil, List.length_ofFn, List.length_set, List.length_append, Nat.add_assoc,
      mul_assoc]
    dsimp only [F, t0L, t1L, t2L, labL, outF, labCode]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg₂ (· * ·) (congrArg (Assn.list · _) (by wr_omega))
      (congrArg (Assn.list · _) (by wr_omega))))))))))
  sep_apply hdst_merge
  sep_step

/-! ## 3. `l107HostEmitOneCell` -/

@[expose] public section

/-- Emit cell `cellIdx` (unchanged if not a hole, or with `verts`/`edges` replaced by
`vList o`/`eList o` if `hole o = cellIdx`) into `dstPos` using the `O(1)` lookup table
`holeMapPtr`, returning the new `dstPos`. -/
wram_def l107HostEmitOneCell (copyP : ℕ)
    (vListPtrs, vListLens, eListPtrs, eListLens, holeMapPtr,
      srcPos, pLen, cLen, cFace, dstPos, cellIdx) {
  hit := mem[holeMapPtr + cellIdx]
  if hit == 0 {
    tmp := copyP(srcPos, dstPos, cLen)
    dstPos := dstPos + cLen
  } else {
    o := hit - 1
    pW := 1 + pLen
    tmp := copyP(srcPos, dstPos, pW)
    dstPos := dstPos + pW
    vp := mem[vListPtrs + o]
    vl := mem[vListLens + o]
    mem[dstPos] := vl
    tmp := copyP(vp, dstPos + 1, vl)
    dstPos := dstPos + 1 + vl
    ep := mem[eListPtrs + o]
    el := mem[eListLens + o]
    mem[dstPos] := el
    tmp := copyP(ep, dstPos + 1, el)
    dstPos := dstPos + 1 + el
    mem[dstPos] := cFace
    dstPos := dstPos + 1
  }
  return dstPos
}

def l107HostEmitOneCellCost (cLen outLen : ℕ) : ℕ :=
  30 * (cLen + outLen) + 180

structure L107HostEmitOneCellInput where
  G : Graph
  H : Rendition
  k : ℕ
  hole : Fin k → Fin H.cells.length
  hinj : Function.Injective hole
  Vh : Fin k → Set ℕ
  Eh : Fin k → Set ℕ
  vPtrs : List ℕ
  ePtrs : List ℕ
  i : Fin H.cells.length

noncomputable def l107HostOutCell (G : Graph) (H : Rendition) {k : ℕ}
    (hole : Fin k → Fin H.cells.length) (Vh Eh : Fin k → Set ℕ) (i : Fin H.cells.length) : Cell :=
  match HostFill.holeOf hole i with
  | some o => ⟨H.cells[i].ports, l107ChildSetList G.n (Vh o), l107ChildSetList G.m (Eh o),
      H.cells[i].face⟩
  | none => H.cells[i]

def l107HostEmitOneCellSpec (w : ℕ) : Spec L107HostEmitOneCellInput where
  pre := fun s args =>
    let vLists := List.ofFn fun o : Fin s.k => l107ChildSetList s.G.n (s.Vh o)
    let eLists := List.ofFn fun o : Fin s.k => l107ChildSetList s.G.m (s.Eh o)
    let vLens := vLists.map List.length
    let eLens := eLists.map List.length
    let c := s.H.cells[s.i]
    let cOut := l107HostOutCell s.G s.H s.hole s.Vh s.Eh s.i
    ⨆ (pVPtrs : ℕ) (pVLens : ℕ) (pEPtrs : ℕ) (pELens : ℕ) (pHoleMap : ℕ)
      (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pVPtrs, pVLens, pEPtrs, pELens, pHoleMap,
        pSrc, c.ports.length, c.encode.length, c.face, pDst, s.i.1] ∧
        4 < 2 ^ w ∧
        s.vPtrs.length = s.k ∧ s.ePtrs.length = s.k ∧
        pVPtrs + s.k < 2 ^ w ∧ pVLens + s.k < 2 ^ w ∧
        pEPtrs + s.k < 2 ^ w ∧ pELens + s.k < 2 ^ w ∧
        pHoleMap + s.H.cells.length < 2 ^ w ∧
        pSrc + c.encode.length < 2 ^ w ∧ pDst + cOut.encode.length < 2 ^ w⌝ *
      Assn.list pVPtrs s.vPtrs * Assn.list pVLens vLens *
      Assn.list pEPtrs s.ePtrs * Assn.list pELens eLens *
      Assn.list pHoleMap (l107HostHoleMap s.hole) *
      l107HostListArray s.vPtrs vLists * l107HostListArray s.ePtrs eLists *
      Assn.list pSrc c.encode * Assn.free pDst cOut.encode.length
  post := fun s args ret =>
    let vLists := List.ofFn fun o : Fin s.k => l107ChildSetList s.G.n (s.Vh o)
    let eLists := List.ofFn fun o : Fin s.k => l107ChildSetList s.G.m (s.Eh o)
    let vLens := vLists.map List.length
    let eLens := eLists.map List.length
    let c := s.H.cells[s.i]
    let cOut := l107HostOutCell s.G s.H s.hole s.Vh s.Eh s.i
    ⨆ (pVPtrs : ℕ) (pVLens : ℕ) (pEPtrs : ℕ) (pELens : ℕ) (pHoleMap : ℕ)
      (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pVPtrs, pVLens, pEPtrs, pELens, pHoleMap,
        pSrc, c.ports.length, c.encode.length, c.face, pDst, s.i.1] ∧
        ret = pDst + cOut.encode.length⌝ *
      Assn.list pVPtrs s.vPtrs * Assn.list pVLens vLens *
      Assn.list pEPtrs s.ePtrs * Assn.list pELens eLens *
      Assn.list pHoleMap (l107HostHoleMap s.hole) *
      l107HostListArray s.vPtrs vLists * l107HostListArray s.ePtrs eLists *
      Assn.list pSrc c.encode * Assn.list pDst cOut.encode

end

set_option maxHeartbeats 1200000 in
public theorem l107HostEmitOneCell_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l107HostEmitOneCell copyP))
    (hCopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((l107HostEmitOneCellSpec w).withCost fun s _ =>
      l107HostEmitOneCellCost s.H.cells[s.i].encode.length
        (l107HostOutCell s.G s.H s.hole s.Vh s.Eh s.i).encode.length) := by
  sep_enter s with hw4 hvPL hePL hpVPtrs hpVLens hpEPtrs hpELens hpHoleMap hpSrc hpDst
  rcases s with ⟨G, H, k, hole, hinj, Vh, Eh, vPtrs, ePtrs, i⟩
  dsimp only [l107HostEmitOneCellCost] at *
  let c := H.cells[i]
  let cOut := l107HostOutCell G H hole Vh Eh i
  have hhmLen : (l107HostHoleMap hole).length = H.cells.length := by simp [l107HostHoleMap]
  have hhmGet : (l107HostHoleMap hole)[i.1]'(by simp [l107HostHoleMap]) =
      if h : ∃ o : Fin k, hole o = i then h.choose.1 + 1 else 0 := by
    simp [l107HostHoleMap]
  sep_step; (try subst hit); rw [hhmGet]
  sep_step
  · have hno : ¬ ∃ o : Fin k, hole o = i := by
      intro hex; rw [dite_eq_left hex] at hcond; wr_omega
    have hhole_none : HostFill.holeOf hole i = none := by
      rcases h : HostFill.holeOf hole i with _ | o
      · rfl
      · exact absurd ⟨o, HostFill.holeOf_some h⟩ hno
    have hcout_eq : cOut = c := by simp [cOut, l107HostOutCell, hhole_none, c]
    have hcl_eq : (l107HostOutCell G H hole Vh Eh i).encode.length = H.cells[i].encode.length :=
      congrArg (fun x => x.encode.length) hcout_eq
    have hfree_eq : Assn.free pDst cOut.encode.length =
        Assn.list pDst (List.replicate c.encode.length 0) := by rw [hcout_eq]; rfl
    sep_apply hfree_eq
    sep_step
    sep_step from ((c.encode, List.replicate c.encode.length 0) : List ℕ × List ℕ)
    sep_step
    sep_step
    · exact congrArg Cell.encode hcout_eq.symm
    · dsimp only [c]; wr_omega
  · have hex : ∃ o : Fin k, hole o = i := by
      by_contra hno; rw [dite_eq_right hno] at hcond; wr_omega
    let o : Fin k := hex.choose
    have ho_eq : hole o = i := hex.choose_spec
    have hhole_some : HostFill.holeOf hole i = some o := by
      rw [← ho_eq]; exact HostFill.holeOf_hole hinj o
    have hhit_eq : (if h : ∃ o : Fin k, hole o = i then h.choose.1 + 1 else 0) = o.1 + 1 :=
      dite_eq_left hex
    have hcout_eq : cOut = ⟨c.ports, l107ChildSetList G.n (Vh o), l107ChildSetList G.m (Eh o), c.face⟩ := by
      simp [cOut, l107HostOutCell, hhole_some, c]
    let vLists := List.ofFn fun o' : Fin k => l107ChildSetList G.n (Vh o')
    let eLists := List.ofFn fun o' : Fin k => l107ChildSetList G.m (Eh o')
    let vl := (l107ChildSetList G.n (Vh o)).length
    let el := (l107ChildSetList G.m (Eh o)).length
    have hcout_len : cOut.encode.length = (1 + c.ports.length) + 1 + vl + 1 + el + 1 := by
      rw [hcout_eq]; simp [Cell.encode, encList, vl, el]; wr_omega
    have hcp_eq : H.cells[i].ports.length = c.ports.length := rfl
    have hcenc_eq : H.cells[i].encode.length = c.encode.length := rfl
    have hcl_out_eq : (l107HostOutCell G H hole Vh Eh i).encode.length = cOut.encode.length := rfl
    have hsrc_split : Assn.list pSrc c.encode =
        Assn.list pSrc (encList c.ports) *
        Assn.list (pSrc + (1 + c.ports.length)) (encList c.verts ++ encList c.edges ++ [c.face]) := by
      rw [l107HostCell_split c, List.append_assoc, List.append_assoc, Assn.list_append,
        ← List.append_assoc]
      congr 2; simp [encList]; wr_omega
    have hdst_split : Assn.free pDst cOut.encode.length =
        Assn.list pDst (List.replicate (1 + c.ports.length) 0) *
        Assn.list (pDst + (1 + c.ports.length)) [0] *
        Assn.list (pDst + (1 + c.ports.length) + 1) (List.replicate vl 0) *
        Assn.list (pDst + (1 + c.ports.length) + 1 + vl) [0] *
        Assn.list (pDst + (1 + c.ports.length) + 1 + vl + 1) (List.replicate el 0) *
        Assn.list (pDst + (1 + c.ports.length) + 1 + vl + 1 + el) [0] := by
      rw [hcout_len, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
      simp only [Assn.free]
      repeat (first | rfl | (apply congrArg₂ (· * ·)) | (congr 1; wr_omega))
    have hvSplit := l107HostListArray_extract vPtrs vLists (by simp [vLists, hvPL]) ⟨o.1, by wr_omega⟩
    have heSplit := l107HostListArray_extract ePtrs eLists (by simp [eLists, hePL]) ⟨o.1, by wr_omega⟩
    have hvList_get : vLists[o.1]'(by simp [vLists]) = l107ChildSetList G.n (Vh o) := by
      simp [vLists]
    have heList_get : eLists[o.1]'(by simp [eLists]) = l107ChildSetList G.m (Eh o) := by
      simp [eLists]
    rw [hvList_get] at hvSplit
    rw [heList_get] at heSplit
    have hvLensL : (List.map List.length (List.ofFn fun o' : Fin k => l107ChildSetList G.n (Vh o'))).length = k := by simp
    have heLensL : (List.map List.length (List.ofFn fun o' : Fin k => l107ChildSetList G.m (Eh o'))).length = k := by simp
    have hvLen_get : (List.map List.length (List.ofFn fun o' : Fin k => l107ChildSetList G.n (Vh o')))[o.1]'(by simp) = vl := by
      simp [vl]
    have heLen_get : (List.map List.length (List.ofFn fun o' : Fin k => l107ChildSetList G.m (Eh o')))[o.1]'(by simp) = el := by
      simp [el]
    have hpLen_le : 1 + H.cells[i].ports.length ≤ H.cells[i].encode.length := by
      simp [Cell.encode, encList]; wr_omega
    rw [hhit_eq]
    sep_apply hsrc_split; sep_apply hdst_split; sep_apply hvSplit; sep_apply heSplit
    sep_step; sep_step; (try subst o_1)
    sep_step; sep_step; (try subst pW)
    have hports_len : (encList c.ports).length = 1 + H.cells[i].ports.length := by
      simp [encList, c]; wr_omega
    sep_step
    sep_step from ((encList c.ports, List.replicate (1 + c.ports.length) 0) : List ℕ × List ℕ)
    sep_step; sep_step; (try subst dstPos)
    sep_step; sep_step; (try subst vp)
    sep_step; sep_step; (try subst vl_1); rw [hvLen_get]
    sep_step; sep_step
    sep_step
    sep_step from ((l107ChildSetList G.n (Vh o), List.replicate vl 0) : List ℕ × List ℕ)
    sep_step; sep_step; (try subst dstPos)
    sep_step; sep_step; (try subst ep)
    sep_step; sep_step; (try subst el_1); rw [heLen_get]
    sep_step; sep_step
    sep_step
    sep_step from ((l107ChildSetList G.m (Eh o), List.replicate el 0) : List ℕ × List ℕ)
    sep_step; sep_step; (try subst dstPos)
    sep_step; sep_step
    sep_step
    sep_apply hsrc_split.symm; sep_apply hvSplit.symm; sep_apply heSplit.symm
    have hdst_merge :
        Assn.list pDst (encList c.ports) *
        Assn.list (pDst + (1 + c.ports.length)) (([0] : List ℕ).set 0 vl) *
        Assn.list (pDst + (1 + c.ports.length) + 1) (l107ChildSetList G.n (Vh o)) *
        Assn.list (pDst + (1 + c.ports.length) + 1 + vl) (([0] : List ℕ).set 0 el) *
        Assn.list (pDst + (1 + c.ports.length) + 1 + vl + 1) (l107ChildSetList G.m (Eh o)) *
        Assn.list (pDst + (1 + c.ports.length) + 1 + vl + 1 + el) (([0] : List ℕ).set 0 c.face) =
        Assn.list pDst cOut.encode := by
      rw [hcout_eq]
      simp only [Cell.encode, encList, List.cons_append, List.append_assoc, Assn.list_append,
        Assn.list_cons, Assn.list_nil, List.set_cons_zero, mul_one, mul_assoc]
      simp only [vl, el]
      repeat (first | rfl | (apply congrArg₂ (· * ·)) | (congr 1; wr_omega))
    sep_apply hdst_merge
    rw [show dstPos = pDst + cOut.encode.length by rw [hdstPos, hcout_len]; dsimp only [c]; wr_omega]
    sep_step


end MinorDecomp

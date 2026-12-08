module

public import MinorDecomp.Surface.CylAlgo
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The first cycles and radial paths of a cylinder, as a program

The program of Lemma 10.1 (`lem:r5g-local`, Section 10) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), keeps the cylinder of the current disk in memory as `encodeCylinder`. Stage `0`, a hit and
the fill each continue on the first cycles and radial paths of a cylinder. This file writes them.

* `writeRange`: write `a, a + 1, …, a + n - 1` in a free block (`writeRangeSpec`).
* `CylData`: a cylinder as the index of a specification, with its words `enc` and the words
  `restrictWords s' K'` of its first `s'` cycles and `K'` radial paths (`CylData.restrictWords_eq`).
* `restrictCyl`: from the words of a cylinder, write the words of its first `s'` cycles and `K'`
  radial paths (`restrictCylSpec`), in time `200 |enc| + 300` and at most `2 |enc|` words of memory
  (`restrictCyl_meets`). It writes the list `restrictSel` of the parts to keep, then calls
  `copyParts`, and then writes the new counts.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-- Write `a, a + 1, …, a + n - 1` at `ptr`. -/
wram_def writeRange (ptr, a, n) {
  for j in 0 .. n {
    mem[ptr + j] := a + j
  }
  return 0
}

/-- `writeRange` fills a free block of `n` words with `List.range' a n`. -/
def writeRangeSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (a, n) args => ⨆ ptr : ℕ,
    ⌜args = [ptr, a, n] ∧ 1 < 2 ^ w ∧ ptr + n < 2 ^ w ∧ a + n < 2 ^ w⌝ * Assn.free ptr n
  post := fun (a, n) args v => ⨆ ptr : ℕ,
    ⌜args = [ptr, a, n] ∧ v = 0⌝ * Assn.list ptr (List.range' a n)

/-- `writeRange` meets `writeRangeSpec` in time `16 n + 12`. -/
theorem writeRange_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some writeRange) :
    Meets w p f ((writeRangeSpec w).withCost fun x _ => 16 * x.2 + 12) := by
  sep_enter ⟨a, n⟩ with hw hptr han
  sep_apply (show Assn.free ptr n = Assn.list ptr
      ((List.range' a n).take 0 ++ (List.replicate n 0).drop 0) by simp [Assn.free])
  sep_for fun j => ⟨[ptr, a, n, j], j ≤ n, 7 * (n - j) + 2,
    [Assn.list ptr ((List.range' a n).take j ++ (List.replicate n 0).drop j)]⟩
  · have hl : ((List.range' a n).take j ++ (List.replicate n 0).drop j).length = n := by
      simp; wr_omega
    sep_step
    exact set_take_append_drop (by simp; wr_omega) (by simp) (by simp)
  · sep_run

/-- The words of `encParts` of a list of parts that starts with `[a, b, c]`, with `a` and `b`
replaced. -/
theorem encParts_set_counts (a b c a' b' : ℕ) (rest : List (List ℕ)) :
    ((encParts ([a, b, c] :: rest)).set (rest.length + 3) a').set (rest.length + 4) b' =
      encParts ([a', b', c] :: rest) := by
  have hH : (encParts ([a, b, c] :: rest)) =
      ((rest.length + 1) :: partStarts (rest.length + 3) ([a, b, c] :: rest)) ++
        ([a, b, c] ++ rest.flatten) := by
    simp [encParts]
  have hH' : (encParts ([a', b', c] :: rest)) =
      ((rest.length + 1) :: partStarts (rest.length + 3) ([a, b, c] :: rest)) ++
        ([a', b', c] ++ rest.flatten) := by
    simp [encParts, partStarts]
  have hl : ((rest.length + 1) :: partStarts (rest.length + 3) ([a, b, c] :: rest)).length =
      rest.length + 3 := by
    simp [partStarts_length]
  generalize ((rest.length + 1) :: partStarts (rest.length + 3) ([a, b, c] :: rest)) = X
    at hH hH' hl
  rw [hH, hH', List.set_append_right _ _ (by wr_omega), hl, Nat.sub_self,
    List.set_append_right _ _ (by wr_omega), hl, show rest.length + 4 - (rest.length + 3) = 1 by wr_omega]
  simp

section Restrict

variable {S : Society} {R : Rendition} (T : TracedMap S R) (hR : R.IsRendition S)
  (arcChoice : Fin R.cells.length → Bool) {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
  {K : ℕ} (P : Fin K → Path)

private theorem sum_take_le (L : List (List ℕ)) (k : ℕ) :
    ((L.take k).map List.length).sum ≤ (L.map List.length).sum := by
  rw [← List.length_flatten, ← List.length_flatten]
  exact ((List.take_sublist k L).flatten).length_le

/-- The first `s'` cycles and `K'` radial paths of a cylinder take no more words than the cylinder.
-/
theorem encodeCylinder_restrict_length_le {s' K' : ℕ} (hs' : s' ≤ s) (hK' : K' ≤ K) :
    (encodeCylinder T hR arcChoice (hN.restrict s' hs')
        (fun k : Fin K' => P ⟨k.1, Nat.lt_of_lt_of_le k.2 hK'⟩)).length ≤
      (encodeCylinder T hR arcChoice hN P).length := by
  wr_set H : List (List ℕ) := [S.graph.encode, S.sites, R.encode, T.map.encode,
      [T.outerFlag.1, T.centerFlag.1],
      List.ofFn (fun i => (T.shrunkFace (fun _ => false) i).1),
      List.ofFn (fun i => (T.shrunkFace (fun _ => true) i).1),
      List.ofFn (fun i => (arcChoice i).toNat)] with hH
  wr_set A := List.ofFn (fun i => (C i).verts) with hA
  wr_set B := List.ofFn (fun i => (C i).edges) with hB
  wr_set D := List.ofFn (fun k => (P k).verts) with hD
  wr_set E := List.ofFn (fun k => (P k).edges) with hE
  wr_set F := List.ofFn (fun i => T.innerMask arcChoice
      (T.fullTrace hR (hN.grounded i) (hN.avoids_center i))) with hF
  wr_set G := List.ofFn T.chordWords with hG
  have h1 : cylParts T hR arcChoice hN P =
      [s, K, R.cells.length] :: (H ++ A ++ B ++ D ++ E ++ F ++ G) := by
    simp only [cylParts, H, A, B, D, E, F, G]; rfl
  have h2 : cylParts T hR arcChoice (hN.restrict s' hs')
        (fun k : Fin K' => P ⟨k.1, Nat.lt_of_lt_of_le k.2 hK'⟩) =
      [s', K', R.cells.length] :: (H ++ A.take s' ++ B.take s' ++ D.take K' ++ E.take K' ++
        F.take s' ++ G) := by
    rw [hA, hB, hD, hE, hF, take_ofFn _ hs', take_ofFn _ hs', take_ofFn _ hK', take_ofFn _ hK',
      take_ofFn _ hs']
    simp only [cylParts, H, G]; rfl
  unfold encodeCylinder
  rw [h1, h2, encParts_length, encParts_length]
  simp only [List.length_cons, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.length_append, List.length_take]
  have := sum_take_le A s'
  have := sum_take_le B s'
  have := sum_take_le D K'
  have := sum_take_le E K'
  have := sum_take_le F s'
  have : min s' A.length ≤ A.length := Nat.min_le_right _ _
  have : min s' B.length ≤ B.length := Nat.min_le_right _ _
  have : min K' D.length ≤ D.length := Nat.min_le_right _ _
  have : min K' E.length ≤ E.length := Nat.min_le_right _ _
  have : min s' F.length ≤ F.length := Nat.min_le_right _ _
  wr_omega

end Restrict

/-- A cylinder, as an index of specifications: the society `S`, the rendition `R` with its traced
map `T` and sides `arcChoice`, the `s` cycles `C` of the nest `hN`, and the `K` radial paths `P`. -/
structure CylData where
  /-- The society. -/
  S : Society
  /-- The rendition. -/
  R : Rendition
  /-- The traced map. -/
  T : TracedMap S R
  /-- `R` is a rendition of `S`. -/
  hR : R.IsRendition S
  /-- The side chosen in each cell with two terminals. -/
  arcChoice : Fin R.cells.length → Bool
  /-- The number of cycles. -/
  s : ℕ
  /-- The cycles. -/
  C : Fin s → Cycle
  /-- The cycles form a nest. -/
  hN : T.IsNest hR C
  /-- The number of radial paths. -/
  K : ℕ
  /-- The radial paths. -/
  P : Fin K → Path

namespace CylData

/-- The parts of the cylinder. -/
noncomputable def parts (c : CylData) : List (List ℕ) :=
  cylParts c.T c.hR c.arcChoice c.hN c.P

/-- The words of the cylinder. -/
noncomputable def enc (c : CylData) : List ℕ :=
  encodeCylinder c.T c.hR c.arcChoice c.hN c.P

/-- The words of the first `s'` cycles and `K'` radial paths of the cylinder, read from its parts.
-/
noncomputable def restrictWords (c : CylData) (s' K' : ℕ) : List ℕ :=
  encParts ([s', K', c.R.cells.length] :: selParts c.parts (restrictSel c.s c.K s' K'
    c.R.cells.length))

/-- With `s' ≤ s` and `K' ≤ K`, `restrictWords` are the words of the first `s'` cycles and `K'`
radial paths. -/
theorem restrictWords_eq (c : CylData) {s' K' : ℕ} (hs : s' ≤ c.s) (hK : K' ≤ c.K) :
    c.restrictWords s' K' = encodeCylinder c.T c.hR c.arcChoice (c.hN.restrict s' hs)
      (fun k : Fin K' => c.P ⟨k.1, Nat.lt_of_lt_of_le k.2 hK⟩) := by
  rw [encodeCylinder, cylParts_restrict c.T c.hR c.arcChoice c.hN c.P hs hK]
  rfl

end CylData

/-- Write the first `s2` cycles and `K2` radial paths of the cylinder at `cyl`: the list of the
parts to keep at `hp`, then the words of the new cylinder after it. Returns where they start. -/
wram_def restrictCyl (rangeP partsP : ℕ) (cyl, s2, K2, hp) {
  st0 := mem[cyl + 1]
  ns := mem[cyl + st0]
  nK := mem[cyl + st0 + 1]
  nc := mem[cyl + st0 + 2]
  k2 := 9 + 3 * s2 + 2 * K2 + nc
  mem[hp] := 0
  t := rangeP(hp + 1, 1, 8 + s2)
  t := rangeP(hp + 9 + s2, 9 + ns, s2)
  t := rangeP(hp + 9 + 2 * s2, 9 + 2 * ns, K2)
  t := rangeP(hp + 9 + 2 * s2 + K2, 9 + 2 * ns + nK, K2)
  t := rangeP(hp + 9 + 2 * s2 + 2 * K2, 9 + 2 * ns + 2 * nK, s2)
  t := rangeP(hp + 9 + 3 * s2 + 2 * K2, 9 + 3 * ns + 2 * nK, nc)
  out := hp + k2
  t := partsP(cyl, hp, k2, out)
  mem[out + k2 + 2] := s2
  mem[out + k2 + 3] := K2
  return out
}

/-- `restrictCyl` writes the first `s'` cycles and `K'` radial paths of a cylinder
(`restrictWords`), in at most twice the words of the cylinder. -/
noncomputable def restrictCylSpec (w : ℕ) : Spec (CylData × ℕ × ℕ × ℕ) where
  pre := fun (c, s', K', rem) args => ⨆ (cyl : ℕ) (hp : ℕ),
    ⌜args = [cyl, s', K', hp] ∧ s' ≤ c.s ∧ K' ≤ c.K ∧ 1 < 2 ^ w ∧
      cyl + c.enc.length < 2 ^ w ∧ hp + 2 * c.enc.length + rem < 2 ^ w⌝ *
    Assn.list cyl c.enc * Assn.free hp (2 * c.enc.length + rem)
  post := fun (c, s', K', rem) args v => ⨆ (cyl : ℕ) (hp : ℕ),
    ⌜args = [cyl, s', K', hp] ∧ hp ≤ v ∧
      v + (c.restrictWords s' K').length ≤ hp + 2 * c.enc.length⌝ *
    Assn.list cyl c.enc * Assn.block hp (v - hp) * Assn.list v (c.restrictWords s' K') *
    Assn.block (v + (c.restrictWords s' K').length)
      (hp + 2 * c.enc.length - (v + (c.restrictWords s' K').length)) *
    Assn.free (hp + 2 * c.enc.length) rem

private theorem getElem_of_getD {l : List ℕ} {i v : ℕ} (h : l.getD i 0 = v) (hi : i < l.length) :
    l[i] = v := by
  rw [← List.getD_eq_getElem l 0 hi]; exact h

private theorem free_cut (h n r h' : ℕ) (e : h + n = h') :
    Assn.free h (n + r) = Assn.free h n * Assn.free h' r := by
  subst e; exact Assn.free_add' h n r

private theorem free_one (a : ℕ) : Assn.free a 1 = (a ↦ 0) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]

private theorem list_append' {a b : ℕ} {l₁ l₂ : List ℕ} (h : a + l₁.length = b) :
    Assn.list a (l₁ ++ l₂) = Assn.list a l₁ * Assn.list b l₂ := by
  subst h; exact Assn.list_append a l₁ l₂

set_option maxHeartbeats 2000000 in
/-- `restrictCyl` meets `restrictCylSpec`, given the specs of `writeRange` and `copyParts`, in
time `200 |enc| + 300`. -/
theorem restrictCyl_meets {w : ℕ} {p : Program} {f rangeP partsP : ℕ}
    (hproc : p.procs[f]? = some (restrictCyl rangeP partsP))
    (hrange : Meets w p rangeP ((writeRangeSpec w).withCost fun x _ => 16 * x.2 + 12))
    (hparts : Meets w p partsP ((copyPartsSpec w).withCost fun x _ =>
      80 * x.2.length + 21 * (selParts x.1 x.2).flatten.length + 50)) :
    Meets w p f ((restrictCylSpec w).withCost fun x _ => 200 * x.1.enc.length + 300) := by
  sep_enter ⟨⟨S, R, T, hR, ac, s, C, hN, K, P⟩, s', K', rem⟩ with hs' hK' hw hcyl hhp
  have henc : CylData.enc ⟨S, R, T, hR, ac, s, C, hN, K, P⟩ = encodeCylinder T hR ac hN P := rfl
  rw [henc] at hcyl hhp ⊢
  wr_set ls := cylParts T hR ac hN P with hls
  wr_set enc := encodeCylinder T hR ac hN P with henc'
  have hlen_ls : ls.length = 9 + 3 * s + 2 * K + R.cells.length := cylParts_length T hR ac hN P
  have hEnc : enc = encParts ls := rfl
  have hElen : ls.length + 2 ≤ enc.length := by rw [hEnc, encParts_length]; wr_omega
  have hstart : ∀ i ≤ ls.length, enc.getD (i + 1) 0 = partStart ls i :=
    fun i hi => encParts_getD_start ls hi
  have hP0 : partStart ls 0 = ls.length + 2 := by simp [partStart]
  have hpart0 : ls.getD 0 [] = [s, K, R.cells.length] := cylParts_getD_counts T hR ac hN P
  have hword0 : ∀ j < 3, enc.getD (partStart ls 0 + j) 0 = [s, K, R.cells.length].getD j 0 := by
    intro j hj
    rw [hEnc, encParts_getD_part ls (by wr_omega) (by rw [hpart0]; simpa using hj), hpart0]
  have w1 : enc.getD 1 0 = partStart ls 0 := hstart 0 (by wr_omega)
  have hE5 : partStart ls 0 + 3 ≤ enc.length := by
    have h1 := partStart_succ ls (i := 0) (by wr_omega)
    rw [hpart0] at h1
    have h2 := partStart_mono ls (show 1 ≤ ls.length by wr_omega)
    rw [partStart_length, ← hEnc] at h2
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at h1
    wr_omega
  have ws : enc.getD (partStart ls 0) 0 = s := by
    have := hword0 0 (by wr_omega); rwa [Nat.add_zero] at this
  have wK : enc.getD (partStart ls 0 + 1) 0 = K := hword0 1 (by wr_omega)
  have wn : enc.getD (partStart ls 0 + 2) 0 = R.cells.length := hword0 2 (by wr_omega)
  sep_step
  rw [getElem_of_getD w1 (by wr_omega)]
  sep_step
  have e := (hns.trans (getElem_of_getD ws (by wr_omega))).symm; subst e
  sep_step
  have e := (hnK.trans (getElem_of_getD wK (by wr_omega))).symm; subst e
  sep_step
  have e := (hnc.trans (getElem_of_getD wn (by wr_omega))).symm; subst e
  sep_step
  subst hk2
  wr_set sel := restrictSel s K s' K' R.cells.length with hsel
  have hsel_len : sel.length = 8 + 3 * s' + 2 * K' + R.cells.length := by
    simp only [hsel, restrictSel, List.length_append, List.length_range']; wr_omega
  have hsel0 : selParts ls (0 :: sel) = [s, K, R.cells.length] :: selParts ls sel := by
    simp only [selParts, List.map_cons, hpart0]
  have hRW : CylData.restrictWords ⟨S, R, T, hR, ac, s, C, hN, K, P⟩ s' K' =
      encParts ([s', K', R.cells.length] :: selParts ls sel) := rfl
  have hL2eq : (encParts (selParts ls (0 :: sel))).length =
      (encParts ([s', K', R.cells.length] :: selParts ls sel)).length := by
    rw [hsel0, encParts_length, encParts_length]; simp
  have hL2le : (encParts ([s', K', R.cells.length] :: selParts ls sel)).length ≤ enc.length := by
    have := encodeCylinder_restrict_length_le T hR ac hN P hs' hK'
    rw [← CylData.restrictWords_eq ⟨S, R, T, hR, ac, s, C, hN, K, P⟩ hs' hK'] at this
    exact this
  obtain ⟨L2, hL2⟩ : ∃ L2, (encParts ([s', K', R.cells.length] :: selParts ls sel)).length = L2 :=
    ⟨_, rfl⟩
  rw [hL2] at hL2le hL2eq
  have hfree : Assn.free hp (2 * enc.length + rem) = (hp ↦ 0) * (Assn.free (hp + 1) (8 + s') *
      (Assn.free (hp + 9 + s') s' * (Assn.free (hp + 9 + 2 * s') K' *
      (Assn.free (hp + 9 + 2 * s' + K') K' * (Assn.free (hp + 9 + 2 * s' + 2 * K') s' *
      (Assn.free (hp + 9 + 3 * s' + 2 * K') R.cells.length *
      (Assn.free (hp + (9 + 3 * s' + 2 * K' + R.cells.length)) L2 *
      (Assn.free (hp + (9 + 3 * s' + 2 * K' + R.cells.length) + L2)
        (2 * enc.length - (9 + 3 * s' + 2 * K' + R.cells.length) - L2) *
      Assn.free (hp + 2 * enc.length) rem)))))))) := by
    conv_lhs => rw [show 2 * enc.length + rem = 1 + ((8 + s') + (s' + (K' + (K' + (s' +
      (R.cells.length + (L2 + ((2 * enc.length - (9 + 3 * s' + 2 * K' + R.cells.length) - L2) +
      rem)))))))) by wr_omega]
    rw [free_cut hp 1 _ (hp + 1) rfl, free_cut (hp + 1) (8 + s') _ (hp + 9 + s') (by wr_omega),
      free_cut _ s' _ (hp + 9 + 2 * s') (by wr_omega),
      free_cut _ K' _ (hp + 9 + 2 * s' + K') (by wr_omega),
      free_cut _ K' _ (hp + 9 + 2 * s' + 2 * K') (by wr_omega),
      free_cut _ s' _ (hp + 9 + 3 * s' + 2 * K') (by wr_omega),
      free_cut _ R.cells.length _ (hp + (9 + 3 * s' + 2 * K' + R.cells.length)) (by wr_omega),
      free_cut _ L2 _ (hp + (9 + 3 * s' + 2 * K' + R.cells.length) + L2) rfl,
      free_cut _ (2 * enc.length - (9 + 3 * s' + 2 * K' + R.cells.length) - L2) _
        (hp + 2 * enc.length) (by wr_omega), free_one]
  sep_apply hfree
  sep_step
  sep_step from (1, 8 + s')
  sep_step from (9 + s, s')
  sep_step from (9 + 2 * s, K')
  sep_step from (9 + 2 * s + K, K')
  sep_step from (9 + 2 * s + 2 * K, s')
  sep_step from (9 + 3 * s + 2 * K, R.cells.length)
  sep_apply (show (hp ↦ 0) * (((((Assn.list (hp + 1) (List.range' 1 (8 + s')) *
      Assn.list (hp + 9 + s') (List.range' (9 + s) s')) *
      Assn.list (hp + 9 + 2 * s') (List.range' (9 + 2 * s) K')) *
      Assn.list (hp + 9 + 2 * s' + K') (List.range' (9 + 2 * s + K) K')) *
      Assn.list (hp + 9 + 2 * s' + 2 * K') (List.range' (9 + 2 * s + 2 * K) s')) *
      Assn.list (hp + 9 + 3 * s' + 2 * K') (List.range' (9 + 3 * s + 2 * K) R.cells.length)) =
      Assn.list hp (0 :: sel) by
    rw [hsel, restrictSel, Assn.list_cons,
      list_append' (b := hp + 9 + 3 * s' + 2 * K')
        (by simp only [List.length_append, List.length_range']; wr_omega),
      list_append' (b := hp + 9 + 2 * s' + 2 * K')
        (by simp only [List.length_append, List.length_range']; wr_omega),
      list_append' (b := hp + 9 + 2 * s' + K')
        (by simp only [List.length_append, List.length_range']; wr_omega),
      list_append' (b := hp + 9 + 2 * s')
        (by simp only [List.length_append, List.length_range']; wr_omega),
      list_append' (b := hp + 9 + s') (by simp only [List.length_range']; wr_omega)])
  sep_step
  subst hout
  have hsel_lt : ∀ i ∈ 0 :: sel, i < ls.length := by
    intro i hi
    simp only [hsel, restrictSel, List.mem_cons, List.mem_append, List.mem_range'_1] at hi
    wr_omega
  sep_apply (show Assn.free (hp + (9 + 3 * s' + 2 * K' + R.cells.length)) L2 =
      Assn.free (hp + (9 + 3 * s' + 2 * K' + R.cells.length))
        (encParts (selParts ls (0 :: sel))).length by rw [hL2eq])
  sep_apply (show Assn.list cyl enc = Assn.list cyl (encParts ls) from rfl)
  -- encoded cylinder fits in a word
  have hcyl_parts : cyl + (encParts ls).length < 2 ^ w := by rw [← hEnc]; exact hcyl
  sep_step from (ls, 0 :: sel)
  rw [hsel0]
  rw [hsel0] at hL2eq
  have hrestlen : (selParts ls sel).length = 8 + 3 * s' + 2 * K' + R.cells.length := by
    simp only [selParts, List.length_map]; exact hsel_len
  have hL2big : 9 + 3 * s' + 2 * K' + R.cells.length + 5 ≤ L2 := by
    rw [← hL2eq, encParts_length]; simp only [List.length_cons, List.map_cons, List.sum_cons]
    simp only [List.length_nil]
    wr_omega
  sep_step
  sep_step
  have hset : ((encParts ([s, K, R.cells.length] :: selParts ls sel)).set
      (3 * s' + 2 * K' + R.cells.length + 11) s').set
      (3 * s' + 2 * K' + R.cells.length + 12) K' =
      CylData.restrictWords ⟨S, R, T, hR, ac, s, C, hN, K, P⟩ s' K' := by
    rw [hRW, show 3 * s' + 2 * K' + R.cells.length + 11 = (selParts ls sel).length + 3 by wr_omega,
      show 3 * s' + 2 * K' + R.cells.length + 12 = (selParts ls sel).length + 4 by wr_omega]
    exact encParts_set_counts _ _ _ _ _ _
  rw [hset]
  have hRWlen : (CylData.restrictWords ⟨S, R, T, hR, ac, s, C, hN, K, P⟩ s' K').length = L2 := by
    rw [hRW]; exact hL2
  sep_apply (Assn.list_le_block (a := hp) (l := 0 :: sel)
    (n := 9 + 3 * s' + 2 * K' + R.cells.length) (by simp only [List.length_cons]; wr_omega))
  sep_apply (Assn.free_le_block (hp + (9 + 3 * s' + 2 * K' + R.cells.length) + L2)
    (2 * enc.length - (9 + 3 * s' + 2 * K' + R.cells.length) - L2))
  sep_apply (show Assn.list cyl (encParts ls) =
    Assn.list cyl (CylData.enc ⟨S, R, T, hR, ac, s, C, hN, K, P⟩) from rfl)
  sep_run
  all_goals simp only [hRWlen, show CylData.enc ⟨S, R, T, hR, ac, s, C, hN, K, P⟩ = enc from rfl]
  · rw [show hp + 2 * enc.length - (hp + (9 + 3 * s' + 2 * K' + R.cells.length) + L2) =
      2 * enc.length - (9 + 3 * s' + 2 * K' + R.cells.length) - L2 by wr_omega]
    have hfl : ([s, K, R.cells.length] :: selParts ls sel).flatten.length ≤ L2 := by
      rw [← hL2eq, encParts_length, List.length_flatten]; wr_omega
    sep_entail
  · wr_omega

end MinorDecomp

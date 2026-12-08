module

public import MinorDecomp.Mso.WramAutomataRecover
import MinorDecomp.Wram.FastArithHook

/-!
# Witness decoding for Word-RAM tree-automaton evaluation (`decodeOneSet`, `decodeSets`)
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Mso

/-! ## 6. Witness decoding (`decodeOneSet` and `decodeSets`) -/

/-- Pure extraction of all `x < k` whose node `nodeMap[x]` has bit `bit` set in `val`. -/
def extractBitList (nodeMap val : List ℕ) (bit : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
      let prev := extractBitList nodeMap val bit k
      if ((val.getD (nodeMap.getD k 0) 0) >>> bit) &&& 1 = 1 then prev ++ [k] else prev

theorem bit_testBit_iff (v bit : ℕ) :
    ((v >>> bit) &&& 1 = 1) ↔ v.testBit bit = true := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit,
    Nat.and_comm 1, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have : (v / 2 ^ bit) % 2 < 2 := Nat.mod_lt _ (by wr_omega)
  cases h : (v / 2 ^ bit) % 2 <;> simp_all <;> wr_omega

theorem extractBitList_length_le (nodeMap val : List ℕ) (bit k : ℕ) :
    (extractBitList nodeMap val bit k).length ≤ k := by
  induction k with
  | zero => simp [extractBitList]
  | succ k ih =>
    unfold extractBitList; dsimp only
    split_ifs
    · simp only [List.length_append, List.length_singleton]; wr_omega
    · wr_omega

theorem mem_extractBitList_iff (nodeMap val : List ℕ) (bit k x : ℕ) :
    x ∈ extractBitList nodeMap val bit k ↔
      x < k ∧ (val.getD (nodeMap.getD x 0) 0).testBit bit = true := by
  induction k with
  | zero => simp [extractBitList]
  | succ k ih =>
    unfold extractBitList; dsimp only
    split_ifs with h
    · rw [bit_testBit_iff] at h
      rw [List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by wr_omega, h2⟩
        · exact ⟨by wr_omega, h⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with hlt | rfl
        · exact Or.inl ⟨hlt, h2⟩
        · exact Or.inr rfl
    · rw [ih]
      rw [bit_testBit_iff] at h
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by wr_omega, h2⟩
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with hlt | rfl
        · exact ⟨hlt, h2⟩
        · exact absurd h2 h

theorem extractBitList_nodup (nodeMap val : List ℕ) (bit k : ℕ) :
    (extractBitList nodeMap val bit k).Nodup := by
  induction k with
  | zero => simp [extractBitList]
  | succ k ih =>
    unfold extractBitList; dsimp only
    split_ifs
    · refine List.nodup_append.mpr ⟨ih, List.nodup_singleton k, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; rw [hb]
      have := ((mem_extractBitList_iff nodeMap val bit k a).mp ha).1
      wr_omega
    · exact ih

/-- Extract one witness set for bit `bit` into `outAddr[pos .. pos + cnt]` (length prefix at `pos`,
elements at `pos + 1 .. pos + cnt`), returning `pos + cnt + 1`. -/
wram_def decodeOneSet (n, nodeMap, val, bit, outAddr, pos) {
  cnt := 0
  for k in 0 .. n {
    u := mem[nodeMap + k]
    v := mem[val + u]
    b := (v >>> bit) &&& 1
    if b == 1 {
      cnt := cnt + 1
      mem[outAddr + (pos + cnt)] := k
    }
  }
  mem[outAddr + pos] := cnt
  res := pos + cnt + 1
  return res
}

structure DecodeOneSetInput where
  n : ℕ
  nodeMap : List ℕ
  val : List ℕ
  bit : ℕ
  pos : ℕ
  rem : ℕ

def decodeOneSetSpec (w : ℕ) : Spec DecodeOneSetInput where
  pre := fun x args =>
    ⨆ nmAddr : ℕ, ⨆ valAddr : ℕ, ⨆ outAddr : ℕ,
      ⌜args = [x.n, nmAddr, valAddr, x.bit, outAddr, x.pos] ∧
        x.nodeMap.length = x.n ∧
        (∀ i < x.n, x.nodeMap.getD i 0 < x.val.length) ∧
        x.n + 1 ≤ x.rem ∧
        x.pos + x.n + 1 < 2 ^ w⌝ *
      Assn.list nmAddr x.nodeMap *
      Assn.list valAddr x.val *
      Assn.free (outAddr + x.pos) x.rem
  post := fun x args v =>
    let xs := extractBitList x.nodeMap x.val x.bit x.n
    ⨆ nmAddr : ℕ, ⨆ valAddr : ℕ, ⨆ outAddr : ℕ,
      ⌜args = [x.n, nmAddr, valAddr, x.bit, outAddr, x.pos] ∧
        v = x.pos + (encList xs).length⌝ *
      Assn.list nmAddr x.nodeMap *
      Assn.list valAddr x.val *
      Assn.list (outAddr + x.pos) (encList xs) *
      Assn.free (outAddr + x.pos + (encList xs).length) (x.rem - (encList xs).length)

private theorem set_zero_append_singleton (xs : List ℕ) (rem x : ℕ) (h : xs.length + 1 < rem) :
    ((0 :: xs) ++ List.replicate (rem - (xs.length + 1)) 0).set (xs.length + 1) x =
      (0 :: (xs ++ [x])) ++ List.replicate (rem - (xs.length + 2)) 0 := by
  have hrep : List.replicate (rem - (xs.length + 1)) 0 =
      0 :: List.replicate (rem - (xs.length + 2)) 0 := by
    rw [show rem - (xs.length + 1) = (rem - (xs.length + 2)) + 1 by wr_omega, List.replicate_succ]
  rw [hrep, show xs.length + 1 = (0 :: xs).length by simp, List.set_append_right _ _ le_rfl,
    Nat.sub_self, List.set_cons_zero]
  simp [List.append_assoc]

theorem decodeOneSet_meets {w : ℕ} {p : Program} {f : ℕ}
    (hw : 2 < 2 ^ w) (hp : p.procs[f]? = some decodeOneSet) :
    Meets w p f ((decodeOneSetSpec w).withCost fun x _ => 80 * x.n + 50) := by
  sep_enter x with hnm_len hnm_lt hrem_ge hpos_w
  sep_words
  have hout_w : outAddr + x.pos + x.rem ≤ 2 ^ w := (by assumption : 0 < x.rem → _) (by wr_omega)
  sep_step -- cnt := 0
  sep_apply (show Assn.free (outAddr + x.pos) x.rem ≤
      Assn.list (outAddr + x.pos) ((0 :: extractBitList x.nodeMap x.val x.bit 0) ++
        List.replicate (x.rem - ((extractBitList x.nodeMap x.val x.bit 0).length + 1)) 0) * Assn.gc by
    have h1 : x.rem = 1 + (x.rem - 1) := by wr_omega
    simp only [extractBitList, List.length_nil, Nat.zero_add, List.cons_append, List.nil_append]
    rw [Assn.free, h1, List.replicate_add]
    simp [Assn.list_cons, Assn.list_nil]; exact Assn.le_mul_gc _)
  sep_for (fun k (tmp : ℕ × ℕ × ℕ × ℕ) =>
    let xs := extractBitList x.nodeMap x.val x.bit k
    ⟨[x.n, nmAddr, valAddr, x.bit, outAddr, x.pos, xs.length, k,
      tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2],
      k ≤ x.n,
      60 * (x.n - k) + 25,
      [Assn.list nmAddr x.nodeMap,
       Assn.list valAddr x.val,
       Assn.list (outAddr + x.pos) ((0 :: xs) ++ List.replicate (x.rem - (xs.length + 1)) 0)]⟩)
    with ⟨u0, v0, b0, res0⟩
  · generalize hxs : extractBitList x.nodeMap x.val x.bit k = xs
    have hxs_le : xs.length ≤ k := by rw [← hxs]; exact extractBitList_length_le ..
    have hbuf_len : ((0 :: xs) ++ List.replicate (x.rem - (xs.length + 1)) 0).length = x.rem := by
      simp; wr_omega
    have hu_eq : x.nodeMap[k]'(by wr_omega) = x.nodeMap.getD k 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hu_lt : x.nodeMap.getD k 0 < x.val.length := hnm_lt k (by wr_omega)
    have hv_eq : x.val[x.nodeMap.getD k 0]'hu_lt = x.val.getD (x.nodeMap.getD k 0) 0 :=
      (List.getD_eq_getElem _ _ hu_lt).symm
    have hstep_eq : extractBitList x.nodeMap x.val x.bit (k + 1) =
        if ((x.val.getD (x.nodeMap.getD k 0) 0) >>> x.bit) &&& 1 = 1 then xs ++ [k] else xs := by
      dsimp only [extractBitList]; rw [hxs]
    rw [hstep_eq]
    sep_step -- u := mem[nodeMap + k]
    rw [hu_eq] at *; try subst u
    sep_step -- v := mem[val + u]
    rw [hv_eq] at *; try subst v
    sep_step -- b := (v >>> bit) &&& 1
    try subst b
    sep_step -- if b == 1
    · simp only [show ((x.val.getD (x.nodeMap.getD k 0) 0) >>> x.bit) &&& 1 = 1 by wr_omega, ↓reduceIte]
      sep_step -- cnt := cnt + 1
      subst cnt
      have hidx_eq : outAddr + (x.pos + (xs.length + 1)) = (outAddr + x.pos) + (xs.length + 1) := by wr_omega
      sep_step -- mem[outAddr + (pos + cnt)] := k
      rw [set_zero_append_singleton xs x.rem k (by wr_omega)]
      simp only [List.length_append, List.length_singleton]
    · simp only [show ¬ ((x.val.getD (x.nodeMap.getD k 0) 0) >>> x.bit) &&& 1 = 1 by wr_omega, ↓reduceIte]
      sep_run
  · generalize hxs : extractBitList x.nodeMap x.val x.bit x.n = xs
    have hxs_le : xs.length ≤ x.n := by rw [← hxs]; exact extractBitList_length_le ..
    have hbuf_len : ((0 :: xs) ++ List.replicate (x.rem - (xs.length + 1)) 0).length = x.rem := by
      simp; wr_omega
    sep_step -- mem[outAddr + pos] := cnt
    sep_step -- res := pos + cnt + 1
    have hres_eq : res = x.pos + (encList xs).length := by simp [encList]; wr_omega
    have hset0 : ((0 :: xs) ++ List.replicate (x.rem - (xs.length + 1)) 0).set 0 xs.length =
        encList xs ++ List.replicate (x.rem - (encList xs).length) 0 := by
      simp [encList]
    rw [hset0]
    sep_apply (show Assn.list (outAddr + x.pos) (encList xs ++ List.replicate (x.rem - (encList xs).length) 0) ≤
        Assn.list (outAddr + x.pos) (encList xs) *
        Assn.free (outAddr + x.pos + (encList xs).length) (x.rem - (encList xs).length) * Assn.gc by
      rw [Assn.list_append]; exact Assn.le_mul_gc _)
    sep_run

/-- Decode all `nV` vertex sets and `nE` edge sets into `outAddr` as `encodeWitness vLists eLists`. -/
wram_def decodeSets (dec1P : ℕ) (nV, nE, n, m, vertNode, edgeNode, val, outAddr) {
  mem[outAddr + 0] := nV
  pos := 1
  for i in 0 .. nV {
    pos := dec1P(n, vertNode, val, i, outAddr, pos)
    bit := 0
  }
  mem[outAddr + pos] := nE
  pos := pos + 1
  for j in 0 .. nE {
    bit := nV + j
    pos := dec1P(m, edgeNode, val, bit, outAddr, pos)
    bit := 0
  }
  return pos
}

structure DecodeSetsInput where
  n : ℕ
  m : ℕ
  vertNode : List ℕ
  edgeNode : List ℕ
  val : List ℕ

/-- Decoded vertex witness lists from `vertNode` and `val`. -/
def decodedVLists (nV n : ℕ) (vertNode val : List ℕ) : List (List ℕ) :=
  (List.range nV).map fun i => extractBitList vertNode val i n

/-- Decoded edge witness lists from `edgeNode` and `val`. -/
def decodedELists (nV nE m : ℕ) (edgeNode val : List ℕ) : List (List ℕ) :=
  (List.range nE).map fun j => extractBitList edgeNode val (nV + j) m

theorem decodedVLists_length (nV n : ℕ) (vertNode val : List ℕ) :
    (decodedVLists nV n vertNode val).length = nV := by simp [decodedVLists]

theorem decodedELists_length (nV nE m : ℕ) (edgeNode val : List ℕ) :
    (decodedELists nV nE m edgeNode val).length = nE := by simp [decodedELists]

theorem length_flatMap_encList_take_v (nV n : ℕ) (vertNode val : List ℕ) (i : ℕ) :
    (((decodedVLists nV n vertNode val).take i).flatMap encList).length ≤ i * (n + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases hi : i < nV
    · rw [List.take_succ_eq_append_getElem (by simp [decodedVLists, hi]),
        List.flatMap_append, List.length_append, List.flatMap_singleton]
      have hget : (decodedVLists nV n vertNode val)[i]'(by simp [decodedVLists, hi]) =
          extractBitList vertNode val i n := by simp [decodedVLists]
      rw [hget]
      have hlen := extractBitList_length_le vertNode val i n
      simp only [encList, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]; wr_omega
    · rw [List.take_of_length_le (by simp [decodedVLists]; wr_omega)]
      rw [List.take_of_length_le (by simp [decodedVLists]; wr_omega)] at ih
      rw [Nat.add_mul, Nat.one_mul]; wr_omega

theorem length_flatMap_encList_take_e (nV nE m : ℕ) (edgeNode val : List ℕ) (j : ℕ) :
    (((decodedELists nV nE m edgeNode val).take j).flatMap encList).length ≤ j * (m + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < nE
    · rw [List.take_succ_eq_append_getElem (by simp [decodedELists, hj]),
        List.flatMap_append, List.length_append, List.flatMap_singleton]
      have hget : (decodedELists nV nE m edgeNode val)[j]'(by simp [decodedELists, hj]) =
          extractBitList edgeNode val (nV + j) m := by simp [decodedELists]
      rw [hget]
      have hlen := extractBitList_length_le edgeNode val (nV + j) m
      simp only [encList, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]; wr_omega
    · rw [List.take_of_length_le (by simp [decodedELists]; wr_omega)]
      rw [List.take_of_length_le (by simp [decodedELists]; wr_omega)] at ih
      rw [Nat.add_mul, Nat.one_mul]; wr_omega

def decodeSetsSpec (w nV nE : ℕ) : Spec DecodeSetsInput where
  pre := fun x args =>
    ⨆ vnAddr : ℕ, ⨆ enAddr : ℕ, ⨆ valAddr : ℕ, ⨆ outAddr : ℕ,
      ⌜args = [nV, nE, x.n, x.m, vnAddr, enAddr, valAddr, outAddr] ∧
        x.vertNode.length = x.n ∧
        x.edgeNode.length = x.m ∧
        (∀ i < x.n, x.vertNode.getD i 0 < x.val.length) ∧
        (∀ j < x.m, x.edgeNode.getD j 0 < x.val.length) ∧
        witnessBound nV nE x.n x.m < 2 ^ w ∧
        nV + nE < 2 ^ w⌝ *
      Assn.list vnAddr x.vertNode *
      Assn.list enAddr x.edgeNode *
      Assn.list valAddr x.val *
      Assn.free outAddr (witnessBound nV nE x.n x.m)
  post := fun x args v =>
    let vLists := decodedVLists nV x.n x.vertNode x.val
    let eLists := decodedELists nV nE x.m x.edgeNode x.val
    let enc := encodeWitness vLists eLists
    ⨆ vnAddr : ℕ, ⨆ enAddr : ℕ, ⨆ valAddr : ℕ, ⨆ outAddr : ℕ,
      ⌜args = [nV, nE, x.n, x.m, vnAddr, enAddr, valAddr, outAddr] ∧
        v = enc.length ∧ enc.length ≤ witnessBound nV nE x.n x.m⌝ *
      Assn.list vnAddr x.vertNode *
      Assn.list enAddr x.edgeNode *
      Assn.list valAddr x.val *
      Assn.list outAddr enc *
      Assn.free (outAddr + enc.length) (witnessBound nV nE x.n x.m - enc.length)

def decodeSetsCost (nV nE n m : ℕ) : ℕ :=
  nV * (80 * n + 110) + nE * (80 * m + 110) + 100

theorem decodeSets_meets {w nV nE : ℕ} {p : Program} {f dec1P : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (decodeSets dec1P))
    (hdec1 : Meets w p dec1P ((decodeOneSetSpec w).withCost fun x _ => 80 * x.n + 50)) :
    Meets w p f ((decodeSetsSpec w nV nE).withCost fun x _ => decodeSetsCost nV nE x.n x.m) := by
  sep_enter x with hvn_len hen_len hvn_lt hen_lt hwb_w hnvne_w
  wr_set cap := witnessBound nV nE x.n x.m
  have hcap_eq : cap = 1 + nV * (x.n + 1) + 1 + nE * (x.m + 1) := by
    unfold cap witnessBound; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]; wr_omega
  sep_words
  have hout_w : outAddr + cap ≤ 2 ^ w := (by assumption : 0 < cap → _) (by wr_omega)
  have hcost_v : ∀ i < nV,
      ((nV - i) * (80 * x.n + 90) + nE * (80 * x.m + 100) + 60 : ℤ) -
      ((nV - (i + 1)) * (80 * x.n + 90) + nE * (80 * x.m + 100) + 60 : ℤ) =
      (80 * x.n + 90 : ℕ) := by
    intro i hi
    have hnat : (nV - i) * (80 * x.n + 90) = (nV - (i + 1)) * (80 * x.n + 90) + (80 * x.n + 90) := by
      rw [show nV - i = (nV - (i + 1)) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    have h1 : (((nV - i) * (80 * x.n + 90) : ℕ) : ℤ) =
        (((nV - (i + 1)) * (80 * x.n + 90) : ℕ) : ℤ) + ((80 * x.n + 90 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at h1 ⊢; wr_linarith
  have hcost_e : ∀ j < nE,
      ((nE - j) * (80 * x.m + 90) + 25 : ℤ) -
      ((nE - (j + 1)) * (80 * x.m + 90) + 25 : ℤ) =
      (80 * x.m + 90 : ℕ) := by
    intro j hj
    have hnat : (nE - j) * (80 * x.m + 90) = (nE - (j + 1)) * (80 * x.m + 90) + (80 * x.m + 90) := by
      rw [show nE - j = (nE - (j + 1)) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    have h1 : (((nE - j) * (80 * x.m + 90) : ℕ) : ℤ) =
        (((nE - (j + 1)) * (80 * x.m + 90) : ℕ) : ℤ) + ((80 * x.m + 90 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at h1 ⊢; wr_linarith
  sep_apply (show Assn.free outAddr cap ≤
      Assn.free outAddr 1 * Assn.free (outAddr + 1) (cap - 1) * Assn.gc by
    conv_lhs => rw [show cap = 1 + (cap - 1) by wr_omega]
    rw [Assn.free_add']; exact Assn.le_mul_gc _)
  sep_step -- mem[outAddr + 0] := nV
  sep_step -- pos := 1
  sep_apply (show Assn.list outAddr [nV] * Assn.free (outAddr + 1) (cap - 1) ≤
      Assn.list outAddr (nV :: ((decodedVLists nV x.n x.vertNode x.val).take 0).flatMap encList) *
      Assn.free (outAddr + (nV :: ((decodedVLists nV x.n x.vertNode x.val).take 0).flatMap encList).length)
        (cap - (nV :: ((decodedVLists nV x.n x.vertNode x.val).take 0).flatMap encList).length) * Assn.gc by
    simp; exact Assn.le_mul_gc _)
  have hcost_entry1 : 0 ≤ (decodeSetsCost nV nE x.n x.m : ℤ) - 9 - (((nV - 0) * 9 + 8 : ℕ) : ℤ) -
      (((nV : ℤ) - ((0 : ℕ) : ℤ)) * (80 * x.n + 90) + nE * (80 * x.m + 100) + 60) := by
    unfold decodeSetsCost
    have h1 : nV * (80 * x.n + 110) = nV * (80 * x.n + 90) + nV * 9 + 11 * nV := by ring
    have h2 : nE * (80 * x.m + 110) = nE * (80 * x.m + 100) + 10 * nE := by ring
    have h3 : (((nV * (80 * x.n + 110) : ℕ) : ℤ)) =
        nV * (80 * x.n + 90) + nV * 9 + 11 * nV := by exact_mod_cast h1
    have h4 : (((nE * (80 * x.m + 110) : ℕ) : ℤ)) =
        nE * (80 * x.m + 100) + 10 * nE := by exact_mod_cast h2
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]; push_cast; wr_linarith
  sep_for (fun i (tmp : ℕ × ℕ) =>
    let pref := nV :: ((decodedVLists nV x.n x.vertNode x.val).take i).flatMap encList
    ⟨[nV, nE, x.n, x.m, vnAddr, enAddr, valAddr, outAddr, pref.length, i, tmp.1, tmp.2],
      i ≤ nV,
      (nV - i) * (80 * x.n + 90) + nE * (80 * x.m + 100) + 60,
      [Assn.list vnAddr x.vertNode, Assn.list enAddr x.edgeNode, Assn.list valAddr x.val,
       Assn.list outAddr pref, Assn.free (outAddr + pref.length) (cap - pref.length)]⟩)
    with ⟨j0, bit0⟩
  · have hcs := hcost_v i hhi
    have hpref_le : (nV :: ((decodedVLists nV x.n x.vertNode x.val).take i).flatMap encList).length ≤
        1 + i * (x.n + 1) := by
      simp only [List.length_cons]
      have := length_flatMap_encList_take_v nV x.n x.vertNode x.val i
      wr_omega
    have hrem_ge : x.n + 1 ≤ cap - (nV :: ((decodedVLists nV x.n x.vertNode x.val).take i).flatMap encList).length := by
      have h1 : (i + 1) * (x.n + 1) ≤ nV * (x.n + 1) := Nat.mul_le_mul_right (x.n + 1) hhi
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hpos_w : (nV :: ((decodedVLists nV x.n x.vertNode x.val).take i).flatMap encList).length + x.n + 1 < 2 ^ w := by
      have h1 : (i + 1) * (x.n + 1) ≤ nV * (x.n + 1) := Nat.mul_le_mul_right (x.n + 1) hhi
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    sep_step from (⟨x.n, x.vertNode, x.val, i,
      (nV :: ((decodedVLists nV x.n x.vertNode x.val).take i).flatMap encList).length,
      cap - (nV :: ((decodedVLists nV x.n x.vertNode x.val).take i).flatMap encList).length⟩ : DecodeOneSetInput) -- dec1P
    have htake_succ : nV :: ((decodedVLists nV x.n x.vertNode x.val).take (i + 1)).flatMap encList =
        (nV :: ((decodedVLists nV x.n x.vertNode x.val).take i).flatMap encList) ++
        encList (extractBitList x.vertNode x.val i x.n) := by
      rw [List.take_succ_eq_append_getElem (by simp [decodedVLists, hhi]),
        List.flatMap_append, List.flatMap_singleton, List.cons_append]
      simp [decodedVLists]
    sep_apply (show Assn.list outAddr (nV :: ((decodedVLists nV x.n x.vertNode x.val).take i).flatMap encList) *
        Assn.list (outAddr + (nV :: ((decodedVLists nV x.n x.vertNode x.val).take i).flatMap encList).length)
          (encList (extractBitList x.vertNode x.val i x.n)) *
        Assn.free (outAddr + (nV :: ((decodedVLists nV x.n x.vertNode x.val).take i).flatMap encList).length +
          (encList (extractBitList x.vertNode x.val i x.n)).length)
          (cap - (nV :: ((decodedVLists nV x.n x.vertNode x.val).take i).flatMap encList).length -
            (encList (extractBitList x.vertNode x.val i x.n)).length) ≤
        Assn.list outAddr (nV :: ((decodedVLists nV x.n x.vertNode x.val).take (i + 1)).flatMap encList) *
        Assn.free (outAddr + (nV :: ((decodedVLists nV x.n x.vertNode x.val).take (i + 1)).flatMap encList).length)
          (cap - (nV :: ((decodedVLists nV x.n x.vertNode x.val).take (i + 1)).flatMap encList).length) * Assn.gc by
      conv_rhs => rw [htake_succ, Assn.list_append, List.length_append, ← Nat.sub_sub, ← Nat.add_assoc]
      exact Assn.le_mul_gc _)
    have hpos_eq : (nV :: ((decodedVLists nV x.n x.vertNode x.val).take (i + 1)).flatMap encList).length =
        (nV :: ((decodedVLists nV x.n x.vertNode x.val).take i).flatMap encList).length +
        (encList (extractBitList x.vertNode x.val i x.n)).length := by
      rw [htake_succ, List.length_append]
    sep_run
  · have hv_eq : nV :: ((decodedVLists nV x.n x.vertNode x.val).take nV).flatMap encList =
        encLists (decodedVLists nV x.n x.vertNode x.val) := by
      have : (decodedVLists nV x.n x.vertNode x.val).take nV = decodedVLists nV x.n x.vertNode x.val :=
        List.take_of_length_le (by simp [decodedVLists])
      rw [this]; unfold encLists; simp [decodedVLists]
    have hv_len : (((decodedVLists nV x.n x.vertNode x.val).take nV).flatMap encList).length + 1 =
        (encLists (decodedVLists nV x.n x.vertNode x.val)).length := by
      rw [← hv_eq]; rfl
    rw [hv_eq, hv_len]
    have hv_len_le : (encLists (decodedVLists nV x.n x.vertNode x.val)).length ≤ 1 + nV * (x.n + 1) := by
      rw [← hv_eq, List.length_cons]
      have := length_flatMap_encList_take_v nV x.n x.vertNode x.val nV; wr_omega
    sep_apply (show Assn.free (outAddr + (encLists (decodedVLists nV x.n x.vertNode x.val)).length)
          (cap - (encLists (decodedVLists nV x.n x.vertNode x.val)).length) ≤
        Assn.free (outAddr + (encLists (decodedVLists nV x.n x.vertNode x.val)).length) 1 *
        Assn.free (outAddr + (encLists (decodedVLists nV x.n x.vertNode x.val)).length + 1)
          (cap - ((encLists (decodedVLists nV x.n x.vertNode x.val)).length + 1)) * Assn.gc by
      conv_lhs => rw [show cap - (encLists (decodedVLists nV x.n x.vertNode x.val)).length =
        1 + (cap - ((encLists (decodedVLists nV x.n x.vertNode x.val)).length + 1)) by wr_omega]
      rw [Assn.free_add']; exact Assn.le_mul_gc _)
    sep_step -- mem[outAddr + pos] := nE
    sep_step -- pos := pos + 1
    sep_apply (show Assn.list outAddr (encLists (decodedVLists nV x.n x.vertNode x.val)) *
        Assn.list (outAddr + (encLists (decodedVLists nV x.n x.vertNode x.val)).length) [nE] *
        Assn.free (outAddr + (encLists (decodedVLists nV x.n x.vertNode x.val)).length + 1)
          (cap - ((encLists (decodedVLists nV x.n x.vertNode x.val)).length + 1)) ≤
        Assn.list outAddr (encLists (decodedVLists nV x.n x.vertNode x.val) ++
          (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take 0).flatMap encList)) *
        Assn.free (outAddr + (encLists (decodedVLists nV x.n x.vertNode x.val) ++
          (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take 0).flatMap encList)).length)
          (cap - (encLists (decodedVLists nV x.n x.vertNode x.val) ++
          (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take 0).flatMap encList)).length) * Assn.gc by
      simp only [List.take_zero, List.flatMap_nil, List.length_append, List.length_singleton,
        ← Assn.list_append, Nat.add_assoc]
      exact Assn.le_mul_gc _)
    have hcost_entry2 : (nE * (80 * x.m + 100) + 60 : ℤ) - 11 - (((nE - 0) * 9 + 8 : ℕ) : ℤ) -
        (((nE - 0 : ℕ) : ℤ) * (80 * x.m + 90) + 25) ≥ 0 := by
      have h2 : nE * (80 * x.m + 100) = nE * (80 * x.m + 90) + nE * 9 + nE := by ring
      have h4 : (((nE * (80 * x.m + 100) : ℕ) : ℤ)) =
          nE * (80 * x.m + 90) + nE * 9 + nE := by exact_mod_cast h2
      simp only [Nat.sub_zero]; push_cast; wr_linarith
    sep_for (fun j (bit0 : ℕ) =>
      let pref := encLists (decodedVLists nV x.n x.vertNode x.val) ++
        (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList)
      ⟨[nV, nE, x.n, x.m, vnAddr, enAddr, valAddr, outAddr, pref.length, nV, bit0, j],
        j ≤ nE,
        (nE - j) * (80 * x.m + 90) + 25,
        [Assn.list vnAddr x.vertNode, Assn.list enAddr x.edgeNode, Assn.list valAddr x.val,
         Assn.list outAddr pref, Assn.free (outAddr + pref.length) (cap - pref.length)]⟩)
      with bit0
    · have hcs := hcost_e j hhi
      have hpref_le : (encLists (decodedVLists nV x.n x.vertNode x.val) ++
          (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList)).length ≤
          1 + nV * (x.n + 1) + 1 + j * (x.m + 1) := by
        simp only [List.length_append, List.length_cons]
        have := length_flatMap_encList_take_e nV nE x.m x.edgeNode x.val j
        wr_omega
      have hrem_ge : x.m + 1 ≤ cap - (encLists (decodedVLists nV x.n x.vertNode x.val) ++
          (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList)).length := by
        have h1 : (j + 1) * (x.m + 1) ≤ nE * (x.m + 1) := Nat.mul_le_mul_right (x.m + 1) hhi
        rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
      have hpos_w : (encLists (decodedVLists nV x.n x.vertNode x.val) ++
          (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList)).length + x.m + 1 < 2 ^ w := by
        have h1 : (j + 1) * (x.m + 1) ≤ nE * (x.m + 1) := Nat.mul_le_mul_right (x.m + 1) hhi
        rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
      sep_step -- bit := nV + j
      sep_step from (⟨x.m, x.edgeNode, x.val, nV + j,
        (encLists (decodedVLists nV x.n x.vertNode x.val) ++
          (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList)).length,
        cap - (encLists (decodedVLists nV x.n x.vertNode x.val) ++
          (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList)).length⟩ : DecodeOneSetInput) -- dec1P
      have htake_succ : encLists (decodedVLists nV x.n x.vertNode x.val) ++
            (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take (j + 1)).flatMap encList) =
          (encLists (decodedVLists nV x.n x.vertNode x.val) ++
            (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList)) ++
          encList (extractBitList x.edgeNode x.val (nV + j) x.m) := by
        have hlen_e : j < (decodedELists nV nE x.m x.edgeNode x.val).length := by simp [decodedELists, hhi]
        rw [List.take_succ_eq_append_getElem hlen_e,
          List.flatMap_append, List.flatMap_singleton]
        simp [decodedELists, List.cons_append, List.append_assoc]
      sep_apply (show Assn.list outAddr (encLists (decodedVLists nV x.n x.vertNode x.val) ++
            (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList)) *
          Assn.list (outAddr + (encLists (decodedVLists nV x.n x.vertNode x.val) ++
            (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList)).length)
            (encList (extractBitList x.edgeNode x.val (nV + j) x.m)) *
          Assn.free (outAddr + (encLists (decodedVLists nV x.n x.vertNode x.val) ++
            (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList)).length +
            (encList (extractBitList x.edgeNode x.val (nV + j) x.m)).length)
            (cap - (encLists (decodedVLists nV x.n x.vertNode x.val) ++
              (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList)).length -
              (encList (extractBitList x.edgeNode x.val (nV + j) x.m)).length) ≤
          Assn.list outAddr (encLists (decodedVLists nV x.n x.vertNode x.val) ++
            (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take (j + 1)).flatMap encList)) *
          Assn.free (outAddr + (encLists (decodedVLists nV x.n x.vertNode x.val) ++
            (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take (j + 1)).flatMap encList)).length)
            (cap - (encLists (decodedVLists nV x.n x.vertNode x.val) ++
            (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take (j + 1)).flatMap encList)).length) * Assn.gc by
        have h1 := Assn.list_append (a := outAddr)
          (encLists (decodedVLists nV x.n x.vertNode x.val) ++
            (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList))
          (encList (extractBitList x.edgeNode x.val (nV + j) x.m))
        have h2 := @List.length_append ℕ
          (encLists (decodedVLists nV x.n x.vertNode x.val) ++
            (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList))
          (encList (extractBitList x.edgeNode x.val (nV + j) x.m))
        rw [htake_succ, h1, h2, ← Nat.sub_sub, ← Nat.add_assoc]
        exact Assn.le_mul_gc _)
      have hpos_eq : (encLists (decodedVLists nV x.n x.vertNode x.val) ++
          (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take (j + 1)).flatMap encList)).length =
        (encLists (decodedVLists nV x.n x.vertNode x.val) ++
          (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take j).flatMap encList)).length +
        (encList (extractBitList x.edgeNode x.val (nV + j) x.m)).length := by
        rw [htake_succ, List.length_append]
      sep_run
    · have he_eq : encLists (decodedVLists nV x.n x.vertNode x.val) ++
            (nE :: ((decodedELists nV nE x.m x.edgeNode x.val).take nE).flatMap encList) =
          encodeWitness (decodedVLists nV x.n x.vertNode x.val) (decodedELists nV nE x.m x.edgeNode x.val) := by
        have : (decodedELists nV nE x.m x.edgeNode x.val).take nE =
            decodedELists nV nE x.m x.edgeNode x.val :=
          List.take_of_length_le (by simp [decodedELists])
        rw [this]; unfold encodeWitness encLists; simp [decodedELists]
      have he_len_le : (encodeWitness (decodedVLists nV x.n x.vertNode x.val)
          (decodedELists nV nE x.m x.edgeNode x.val)).length ≤ cap := by
        rw [← he_eq, List.length_append, List.length_cons]
        have := length_flatMap_encList_take_e nV nE x.m x.edgeNode x.val nE
        wr_omega
      rw [he_eq]
      sep_run

/-- Pure bridge: `decodedVLists` and `decodedELists` satisfy `IsWitnessLists (E.decodeAssign W)`. -/
theorem decodedLists_isWitnessLists {L : LabelledGraph} {D : TreeDecomp} {lv le k nV nE nT : ℕ}
    (B : BagEncoding L D lv le k)
    {tLabel tLeft tRight vertNode edgeNode val : List ℕ}
    (AT : IsArrayTreeOf (treeAlphabetSize k lv le) nT tLabel tLeft tRight B.tree)
    (hvert_pos : ∀ v : Fin L.graph.n, ∃ h : vertNode.getD v.1 0 < nT,
      AT.pos ⟨vertNode.getD v.1 0, h⟩ = B.vertPos v)
    (hedge_pos : ∀ e : Fin L.graph.m, ∃ h : edgeNode.getD e.1 0 < nT,
      AT.pos ⟨edgeNode.getD e.1 0, h⟩ = B.edgePos e) :
    let W : Fin (nV + nE) → Pos → Bool := fun i pos =>
      if hp : B.tree.ValidPos pos then
        (val.getD (AT.pos_surj pos hp).choose.1 0).testBit i.1
      else false
    IsWitnessLists (B.toValidTreeEncoding.decodeAssign W)
      (decodedVLists nV L.graph.n vertNode val)
      (decodedELists nV nE L.graph.m edgeNode val) := by
  intro W
  refine ⟨decodedVLists_length .., decodedELists_length .., fun i => ?_, fun j => ?_⟩
  · refine ⟨by simp [decodedVLists], ?_, ?_⟩
    · simp only [decodedVLists, List.getElem_map, List.getElem_range]
      exact extractBitList_nodup ..
    · ext x
      simp only [decodedVLists, List.getElem_map, List.getElem_range, List.mem_toFinset,
        mem_extractBitList_iff, ValidTreeEncoding.decodeAssign]
      constructor
      · rintro ⟨hx, hbit⟩
        rw [show x = (⟨x, hx⟩ : Fin L.graph.n).1 from rfl, B.toValidTreeEncoding.mem_decodeVSet_iff]
        obtain ⟨hv_lt, hv_pos⟩ := hvert_pos ⟨x, hx⟩
        have hvalid : B.tree.ValidPos (B.vertPos ⟨x, hx⟩) := hv_pos ▸ AT.pos_valid ⟨vertNode.getD x 0, hv_lt⟩
        have hch : (AT.pos_surj (B.vertPos ⟨x, hx⟩) hvalid).choose = ⟨vertNode.getD x 0, hv_lt⟩ :=
          AT.pos_inj ((AT.pos_surj _ hvalid).choose_spec.trans hv_pos.symm)
        simp only [BagEncoding.toValidTreeEncoding, W, hvalid, ↓reduceDIte, hch]
        exact hbit
      · intro hW
        have hx : x < L.graph.n := Finset.mem_range.mp (B.toValidTreeEncoding.decodeVSet_subset _ hW)
        refine ⟨hx, ?_⟩
        rw [show x = (⟨x, hx⟩ : Fin L.graph.n).1 from rfl, B.toValidTreeEncoding.mem_decodeVSet_iff] at hW
        obtain ⟨hv_lt, hv_pos⟩ := hvert_pos ⟨x, hx⟩
        have hvalid : B.tree.ValidPos (B.vertPos ⟨x, hx⟩) := hv_pos ▸ AT.pos_valid ⟨vertNode.getD x 0, hv_lt⟩
        have hch : (AT.pos_surj (B.vertPos ⟨x, hx⟩) hvalid).choose = ⟨vertNode.getD x 0, hv_lt⟩ :=
          AT.pos_inj ((AT.pos_surj _ hvalid).choose_spec.trans hv_pos.symm)
        simp only [BagEncoding.toValidTreeEncoding, W, hvalid, ↓reduceDIte, hch] at hW
        exact hW
  · refine ⟨by simp [decodedELists], ?_, ?_⟩
    · simp only [decodedELists, List.getElem_map, List.getElem_range]
      exact extractBitList_nodup ..
    · ext x
      simp only [decodedELists, List.getElem_map, List.getElem_range, List.mem_toFinset,
        mem_extractBitList_iff, ValidTreeEncoding.decodeAssign]
      constructor
      · rintro ⟨hx, hbit⟩
        rw [show x = (⟨x, hx⟩ : Fin L.graph.m).1 from rfl, B.toValidTreeEncoding.mem_decodeESet_iff]
        obtain ⟨he_lt, he_pos⟩ := hedge_pos ⟨x, hx⟩
        have hvalid : B.tree.ValidPos (B.edgePos ⟨x, hx⟩) := he_pos ▸ AT.pos_valid ⟨edgeNode.getD x 0, he_lt⟩
        have hch : (AT.pos_surj (B.edgePos ⟨x, hx⟩) hvalid).choose = ⟨edgeNode.getD x 0, he_lt⟩ :=
          AT.pos_inj ((AT.pos_surj _ hvalid).choose_spec.trans he_pos.symm)
        simp only [BagEncoding.toValidTreeEncoding, W, hvalid, ↓reduceDIte, hch]
        exact hbit
      · intro hW
        have hx : x < L.graph.m := Finset.mem_range.mp (B.toValidTreeEncoding.decodeESet_subset _ hW)
        refine ⟨hx, ?_⟩
        rw [show x = (⟨x, hx⟩ : Fin L.graph.m).1 from rfl, B.toValidTreeEncoding.mem_decodeESet_iff] at hW
        obtain ⟨he_lt, he_pos⟩ := hedge_pos ⟨x, hx⟩
        have hvalid : B.tree.ValidPos (B.edgePos ⟨x, hx⟩) := he_pos ▸ AT.pos_valid ⟨edgeNode.getD x 0, he_lt⟩
        have hch : (AT.pos_surj (B.edgePos ⟨x, hx⟩) hvalid).choose = ⟨edgeNode.getD x 0, he_lt⟩ :=
          AT.pos_inj ((AT.pos_surj _ hvalid).choose_spec.trans he_pos.symm)
        simp only [BagEncoding.toValidTreeEncoding, W, hvalid, ↓reduceDIte, hch] at hW
        exact hW

end MinorDecomp.Mso

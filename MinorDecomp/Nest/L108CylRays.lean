module

public import MinorDecomp.Nest.L108CylRaysMath
public import MinorDecomp.Surface.LetterAlgo
public import WordRAM.Std.Array
public import WordRAM.Module
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Cylinder radial path reindexing on the Word-RAM (a step of `splitEntry`)

Given an encoded cylinder `encodeCylinder T hR arcChoice hN P` at `cylP` and an array of `k'`
radial path indices `f : Fin k' → Fin K` at `fP`, this module writes the reindexed cylinder
`encodeCylinder T hR arcChoice hN (P ∘ f)` in linear time with zero scratch space.

Only part `0` (`[s, K, cells]`) and the `2K` radial path parts (vertices and edges) change; the head
parts `1 .. 8 + 2s` and the tail parts `9 + 2s + 2K .. N - 1` are copied verbatim with shifted
part-start offsets.

* `l108CylRaysShift` (`l108CylRaysShift_meets`): writes a shifted slice of part-start offsets.
* `l108CylRaysCopy` (`l108CylRaysCopy_meets`): copies `k'` selected parts and writes their starts.
* `l108CylRaysW` (`l108CylRaysW_meets`): zero-scratch direct writer into `Assn.free dst out.length`,
  returning `out.length` in time `120 * out.length + 400`.
* `l108CylRays` (`l108CylRays_meets`): entry-spec wrapper writing `(outPtr, outLen)` at `hp` and
  the encoded cylinder at `hp + 2`.
* `l108CylRaysMod` (`l108CylRaysMod_noRand`): self-contained deterministic `Module String`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-! ## Shifting part-start offsets -/

/-- Copy `cnt` start offsets from `cylP + sOff` to `dst + dOff`, rebasing them from `aBase` to
`cur`. -/
wram_def l108CylRaysShift (cylP, sOff, dst, dOff, cnt, cur, aBase) {
  for i in 0 .. cnt {
    v := mem[cylP + sOff + i]
    d := v - aBase
    mem[dst + dOff + i] := cur + d
  }
  return 0
}

/-- The shifted list written by `l108CylRaysShift`. -/
def l108CylShiftWords (E : List ℕ) (sOff cnt cur aBase : ℕ) : List ℕ :=
  List.ofFn (fun j : Fin cnt => cur + (E.getD (sOff + j.1) 0 - aBase))

/-- Specification of `l108CylRaysShift`. -/
def l108CylRaysShiftSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun ⟨E, sOff, cnt, cur, aBase⟩ args => ⨆ (cylP : ℕ) (dst : ℕ) (dOff : ℕ),
    ⌜args = [cylP, sOff, dst, dOff, cnt, cur, aBase] ∧ 1 < 2 ^ w ∧
      cylP + E.length < 2 ^ w ∧ dst + dOff + cnt < 2 ^ w ∧
      sOff + cnt ≤ E.length ∧
      ∀ j < cnt, aBase ≤ E.getD (sOff + j) 0 ∧ cur + (E.getD (sOff + j) 0 - aBase) < 2 ^ w⌝ *
    Assn.list cylP E * Assn.free (dst + dOff) cnt
  post := fun ⟨E, sOff, cnt, cur, aBase⟩ args v => ⨆ (cylP : ℕ) (dst : ℕ) (dOff : ℕ),
    ⌜args = [cylP, sOff, dst, dOff, cnt, cur, aBase] ∧ v = 0⌝ *
    Assn.list cylP E * Assn.list (dst + dOff) (l108CylShiftWords E sOff cnt cur aBase)

/-- Updating index `i` of `L.take i ++ (replicate L.length 0).drop i` with `L[i]` advances the
prefix by one. -/
private theorem l108Cyl_set_take_drop {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    (L.take i ++ (List.replicate L.length 0).drop i).set i (L[i]'hi) =
      L.take (i + 1) ++ (List.replicate L.length 0).drop (i + 1) := by
  apply List.ext_getElem
  · simp; wr_omega
  · intro k h1 h2
    by_cases hk : k = i
    · subst hk
      rw [List.getElem_set_self, List.getElem_append_left (by simp; wr_omega), List.getElem_take]
    · rw [List.getElem_set_ne (Ne.symm hk)]
      by_cases hlt : k < i
      · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
          List.getElem_take, List.getElem_take]
      · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
        simp

/-- `l108CylRaysShift` meets `l108CylRaysShiftSpec` in time `50 * cnt + 20`. -/
theorem l108CylRaysShift_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l108CylRaysShift) :
    Meets w p f ((l108CylRaysShiftSpec w).withCost fun ⟨_, _, cnt, _, _⟩ _ => 50 * cnt + 20) := by
  sep_enter ⟨E, sOff, cnt, cur, aBase⟩ with hw hcyl hdst hs hok
  let out := l108CylShiftWords E sOff cnt cur aBase
  have houtLen : out.length = cnt := by simp [out, l108CylShiftWords]
  sep_apply (show Assn.free (dst + dOff) cnt =
      Assn.list (dst + dOff) (out.take 0 ++ (List.replicate cnt 0).drop 0) by simp [Assn.free])
  sep_for (fun i (st : ℕ × ℕ) =>
      ⟨[cylP, sOff, dst, dOff, cnt, cur, aBase, i, st.1, st.2],
        i ≤ cnt, 40 * (cnt - i) + 2,
        [Assn.list cylP E,
          Assn.list (dst + dOff) (out.take i ++ (List.replicate cnt 0).drop i)]⟩)
    with ⟨v0, d0⟩
  · have hstep := hok i hhi
    have hcurLen : (out.take i ++ (List.replicate cnt 0).drop i).length = cnt := by
      simp [houtLen]; wr_omega
    have hEelem : E[sOff + i]'(by wr_omega) = E.getD (sOff + i) 0 :=
      (List.getD_eq_getElem E 0 (by wr_omega)).symm
    sep_step
    sep_step
    sep_step
    have hset : (out.take i ++ (List.replicate cnt 0).drop i).set i
        (cur + (E[sOff + i]'(by wr_omega) - aBase)) =
        out.take (i + 1) ++ (List.replicate cnt 0).drop (i + 1) := by
      have hi' : i < out.length := by wr_omega
      have hval : cur + (E[sOff + i]'(by wr_omega) - aBase) = out[i]'hi' := by
        rw [hEelem]; simp [out, l108CylShiftWords]
      rw [hval, ← houtLen]
      exact l108Cyl_set_take_drop hi'
    rw [hv, hset]
  · rw [List.take_of_length_le (by wr_omega), List.drop_replicate, Nat.sub_self, List.replicate_zero,
      List.append_nil]
    sep_step

/-- Shifting the part-start table of `encParts ls` produces `l108CylStartsInit`. -/
theorem l108CylShiftWords_encParts (ls : List (List ℕ)) {i cnt : ℕ} (h : i + cnt ≤ ls.length)
    (cur : ℕ) :
    l108CylShiftWords (encParts ls) (1 + i) cnt cur (partStart ls i) =
      l108CylStartsInit cur ((ls.drop i).take cnt) := by
  rw [← l108CylStartsInit_of_slice ls h cur]
  unfold l108CylShiftWords
  congr 1
  funext j
  have h1 : 1 + i + j.1 = (i + j.1) + 1 := by wr_omega
  rw [h1, encParts_getD_start ls (by wr_omega)]

/-! ## Copying selected radial path parts -/

/-- Copy `k'` parts selected by `mem[fP + 0 .. k' - 1]` from `encParts ls` at `cylP` into `dst`,
writing their new start offsets at `dst + dstHdrBase` and their payloads starting at `dst + cur0`.
Returns the new cursor offset `cur`. -/
wram_def l108CylRaysCopy (copyP : ℕ) (cylP, fP, k', srcPartBase, dstHdrBase, dst, cur0) {
  cur := cur0
  for j in 0 .. k' {
    idx := mem[fP + j]
    sa := mem[cylP + 1 + srcPartBase + idx]
    sb := mem[cylP + 2 + srcPartBase + idx]
    len := sb - sa
    mem[dst + dstHdrBase + j] := cur
    z := copyP(cylP, sa, dst + cur, 0, len)
    cur := cur + len
  }
  return cur
}

/-- Logical index for `l108CylRaysCopy`. -/
structure L108CylRaysCopyIdx where
  ls : List (List ℕ)
  srcPartBase : ℕ
  K : ℕ
  k' : ℕ
  f : Fin k' → Fin K
  cur0 : ℕ

/-- The list of selected parts for `l108CylRaysCopy`. -/
def L108CylRaysCopyIdx.sel (I : L108CylRaysCopyIdx) : List (List ℕ) :=
  List.ofFn (fun j : Fin I.k' => I.ls.getD (I.srcPartBase + (I.f j).1) [])

/-- Specification of `l108CylRaysCopy`. -/
def l108CylRaysCopySpec (w : ℕ) : Spec L108CylRaysCopyIdx where
  pre := fun I args => ⨆ (cylP : ℕ) (fP : ℕ) (dstHdrBase : ℕ) (dst : ℕ),
    ⌜args = [cylP, fP, I.k', I.srcPartBase, dstHdrBase, dst, I.cur0] ∧ 1 < 2 ^ w ∧
      I.srcPartBase + I.K ≤ I.ls.length ∧
      cylP + (encParts I.ls).length < 2 ^ w ∧
      fP + I.k' < 2 ^ w ∧
      dst + dstHdrBase + I.k' < 2 ^ w ∧
      dst + I.cur0 + I.sel.flatten.length < 2 ^ w⌝ *
    Assn.list cylP (encParts I.ls) *
    Assn.list fP (List.ofFn (fun j : Fin I.k' => (I.f j).1)) *
    Assn.free (dst + dstHdrBase) I.k' *
    Assn.free (dst + I.cur0) I.sel.flatten.length
  post := fun I args v => ⨆ (cylP : ℕ) (fP : ℕ) (dstHdrBase : ℕ) (dst : ℕ),
    ⌜args = [cylP, fP, I.k', I.srcPartBase, dstHdrBase, dst, I.cur0] ∧
      v = I.cur0 + I.sel.flatten.length⌝ *
    Assn.list cylP (encParts I.ls) *
    Assn.list fP (List.ofFn (fun j : Fin I.k' => (I.f j).1)) *
    Assn.list (dst + dstHdrBase) (l108CylStartsInit I.cur0 I.sel) *
    Assn.list (dst + I.cur0) I.sel.flatten

/-- `l108CylRaysCopy` meets `l108CylRaysCopySpec` in time `21 * sel.flatten.length + 90 * k' + 25`.
-/
theorem l108CylRaysCopy_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (l108CylRaysCopy copyP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((l108CylRaysCopySpec w).withCost fun I _ =>
      21 * I.sel.flatten.length + 90 * I.k' + 25) := by
  sep_enter I with hw hbase hcyl hfP hhdr hdst
  let E := encParts I.ls
  let fW := List.ofFn (fun j : Fin I.k' => (I.f j).1)
  let sel := I.sel
  let starts := l108CylStartsInit I.cur0 sel
  have hfWLen : fW.length = I.k' := by simp [fW]
  have hselLen : sel.length = I.k' := by simp [sel, L108CylRaysCopyIdx.sel]
  have hstartsLen : starts.length = I.k' := by rw [l108CylStartsInit_length, hselLen]
  sep_apply (show Assn.free (dst + dstHdrBase) I.k' =
      Assn.list (dst + dstHdrBase) (starts.take 0 ++ (List.replicate I.k' 0).drop 0) by
    simp [Assn.free])
  sep_apply (show Assn.free (dst + I.cur0) sel.flatten.length =
      Assn.list (dst + I.cur0) (sel.take 0).flatten *
        Assn.free (dst + I.cur0 + (sel.take 0).flatten.length) (sel.drop 0).flatten.length by
    simp)
  sep_step
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[cylP, fP, I.k', I.srcPartBase, dstHdrBase, dst, I.cur0,
          I.cur0 + (sel.take j).flatten.length, j, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
        j ≤ I.k', 21 * (sel.drop j).flatten.length + 75 * (I.k' - j) + 2,
        [Assn.list cylP E,
          Assn.list fP fW,
          Assn.list (dst + dstHdrBase) (starts.take j ++ (List.replicate I.k' 0).drop j),
          Assn.list (dst + I.cur0) (sel.take j).flatten,
          Assn.free (dst + I.cur0 + (sel.take j).flatten.length) (sel.drop j).flatten.length]⟩)
    with ⟨idx0, sa0, sb0, len0, z0⟩
  · have hfVal : fW[j]'(by wr_omega) = (I.f ⟨j, hhi⟩).1 := by
      simp [fW]
    have hidxLt : (I.f ⟨j, hhi⟩).1 < I.K := (I.f ⟨j, hhi⟩).2
    have hpartLt : I.srcPartBase + (I.f ⟨j, hhi⟩).1 < I.ls.length := by wr_omega
    have hElen : E.length = I.ls.length + 2 + I.ls.flatten.length := by
      rw [encParts_length, List.length_flatten]
    have hsaVal : E[1 + I.srcPartBase + (I.f ⟨j, hhi⟩).1]'(by wr_omega) =
        partStart I.ls (I.srcPartBase + (I.f ⟨j, hhi⟩).1) := by
      rw [← List.getD_eq_getElem _ 0,
        show 1 + I.srcPartBase + (I.f ⟨j, hhi⟩).1 = (I.srcPartBase + (I.f ⟨j, hhi⟩).1) + 1 by wr_omega]
      exact encParts_getD_start I.ls (by wr_omega)
    have hsbVal : E[2 + I.srcPartBase + (I.f ⟨j, hhi⟩).1]'(by wr_omega) =
        partStart I.ls (I.srcPartBase + (I.f ⟨j, hhi⟩).1 + 1) := by
      rw [← List.getD_eq_getElem _ 0,
        show 2 + I.srcPartBase + (I.f ⟨j, hhi⟩).1 =
          (I.srcPartBase + (I.f ⟨j, hhi⟩).1 + 1) + 1 by wr_omega]
      exact encParts_getD_start I.ls (by wr_omega)
    have hsucc : partStart I.ls (I.srcPartBase + (I.f ⟨j, hhi⟩).1 + 1) =
        partStart I.ls (I.srcPartBase + (I.f ⟨j, hhi⟩).1) +
          (I.ls.getD (I.srcPartBase + (I.f ⟨j, hhi⟩).1) []).length :=
      partStart_succ I.ls hpartLt
    have hpartBound : partStart I.ls (I.srcPartBase + (I.f ⟨j, hhi⟩).1) +
        (I.ls.getD (I.srcPartBase + (I.f ⟨j, hhi⟩).1) []).length ≤ E.length := by
      rw [← hsucc]
      exact le_trans (partStart_mono I.ls (by wr_omega)) (partStart_length I.ls).le
    have hselj : sel[j]'(by wr_omega) = I.ls.getD (I.srcPartBase + (I.f ⟨j, hhi⟩).1) [] := by
      simp [sel, L108CylRaysCopyIdx.sel]
    have hdropSplit : sel.drop j = (sel[j]'(by wr_omega)) :: sel.drop (j + 1) :=
      List.drop_eq_getElem_cons (by wr_omega)
    have hdropLen : (sel.drop j).flatten.length =
        (I.ls.getD (I.srcPartBase + (I.f ⟨j, hhi⟩).1) []).length +
          (sel.drop (j + 1)).flatten.length := by
      rw [hdropSplit, List.flatten_cons, List.length_append, hselj]
    have htakeSucc : (sel.take (j + 1)).flatten =
        (sel.take j).flatten ++ I.ls.getD (I.srcPartBase + (I.f ⟨j, hhi⟩).1) [] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
        List.flatten_append, List.flatten_singleton, hselj]
    have htotal : (sel.take j).flatten.length + (sel.drop j).flatten.length = sel.flatten.length := by
      rw [← List.length_append, ← List.flatten_append, List.take_append_drop]
    have hdst' : dst + I.cur0 + sel.flatten.length < 2 ^ w := hdst
    have hhdrLen : (starts.take j ++ (List.replicate I.k' 0).drop j).length = I.k' := by
      simp [hstartsLen]; wr_omega
    let plen := (I.ls.getD (I.srcPartBase + (I.f ⟨j, hhi⟩).1) []).length
    sep_step
    simp only [hfVal]
    sep_step
    obtain rfl : sa = partStart I.ls (I.srcPartBase + (I.f ⟨j, hhi⟩).1) := by
      rw [hsa]; convert hsaVal using 2; wr_omega
    sep_step
    obtain rfl : sb = partStart I.ls (I.srcPartBase + (I.f ⟨j, hhi⟩).1 + 1) := by
      rw [hsb]; convert hsbVal using 2; wr_omega
    sep_step
    obtain rfl : len = plen := by rw [hlen, hsucc]; dsimp [plen]; wr_omega
    sep_step
    have hset : (starts.take j ++ (List.replicate I.k' 0).drop j).set j
        (I.cur0 + (sel.take j).flatten.length) =
        starts.take (j + 1) ++ (List.replicate I.k' 0).drop (j + 1) := by
      have hj' : j < starts.length := by wr_omega
      have hval : I.cur0 + (sel.take j).flatten.length = starts[j]'hj' := by
        dsimp only [starts]
        rw [l108CylStartsInit_getElem _ _ (by wr_omega), List.length_flatten]
      rw [hval, ← hstartsLen]
      exact l108Cyl_set_take_drop hj'
    rw [hset]
    sep_apply (show Assn.free (dst + I.cur0 + (sel.take j).flatten.length)
          (sel.drop j).flatten.length =
        Assn.list (dst + (I.cur0 + (sel.take j).flatten.length)) (List.replicate plen 0) *
          Assn.free (dst + I.cur0 + (sel.take (j + 1)).flatten.length)
            (sel.drop (j + 1)).flatten.length by
      rw [hdropLen, Assn.free_add', Assn.free]
      have ha1 : dst + I.cur0 + (sel.take j).flatten.length =
          dst + (I.cur0 + (sel.take j).flatten.length) := by wr_omega
      have ha2 : dst + I.cur0 + (sel.take j).flatten.length + plen =
          dst + I.cur0 + (sel.take (j + 1)).flatten.length := by
        rw [htakeSucc, List.length_append]; wr_omega
      dsimp only [plen] at ha2 ⊢
      rw [ha2, ha1])
    sep_step from (E, List.replicate plen 0,
      partStart I.ls (I.srcPartBase + (I.f ⟨j, hhi⟩).1), 0, plen)
    have hslice : (List.replicate plen 0).take 0 ++
        ((E.drop (partStart I.ls (I.srcPartBase + (I.f ⟨j, hhi⟩).1))).take plen ++
          (List.replicate plen 0).drop (0 + plen)) =
        I.ls.getD (I.srcPartBase + (I.f ⟨j, hhi⟩).1) [] := by
      simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
        List.replicate_zero, List.append_nil]
      rw [hlen]
      exact encParts_part I.ls hpartLt
    rw [hslice]
    sep_apply (show Assn.list (dst + I.cur0) (sel.take j).flatten *
          Assn.list (dst + (I.cur0 + (sel.take j).flatten.length))
            (I.ls.getD (I.srcPartBase + (I.f ⟨j, hhi⟩).1) []) =
        Assn.list (dst + I.cur0) (sel.take (j + 1)).flatten by
      rw [htakeSucc, Assn.list_append]
      congr 2; wr_omega)
    sep_step
    rw [show I.cur0 + (sel.take j).flatten.length + plen =
        I.cur0 + (sel.take (j + 1)).flatten.length by
      rw [htakeSucc, List.length_append]; wr_omega]
  · rw [List.take_of_length_le (by wr_omega), List.take_of_length_le (by wr_omega),
      List.drop_of_length_le (by wr_omega), List.drop_replicate, Nat.sub_self, List.replicate_zero,
      List.append_nil, List.flatten_nil, List.length_nil, Assn.free_zero]
    sep_step
  · simp [sel]; wr_omega

/-! ## Direct zero-scratch writer `l108CylRaysW` -/

/-- Direct zero-scratch writer for `encodeCylinder T hR arcChoice hN (P ∘ f)`. Reads the input
cylinder at `cylP` and the `k'` radial path indices at `fP`, writes the reindexed cylinder into
`Assn.free dst out.length`, and returns `out.length`. -/
wram_def l108CylRaysW (copyP shiftP raysCP : ℕ) (cylP, fP, k', dst) {
  b0Old := mem[cylP + 1]
  s := mem[cylP + b0Old]
  kOld := mem[cylP + b0Old + 1]
  nc := mem[cylP + b0Old + 2]
  m1 := 8 + 2 * s
  m2 := s + nc
  nNew := 1 + m1 + k' + k' + m2
  b0New := nNew + 2
  mem[dst] := nNew
  mem[dst + 1] := b0New
  mem[dst + b0New] := s
  mem[dst + b0New + 1] := k'
  mem[dst + b0New + 2] := nc
  cur := b0New + 3
  aS := mem[cylP + 2]
  aE := mem[cylP + 2 + m1]
  lenA := aE - aS
  z1 := shiftP(cylP, 2, dst, 2, m1, cur, aS)
  z2 := copyP(cylP, aS, dst + cur, 0, lenA)
  cur := cur + lenA
  cur := raysCP(cylP, fP, k', 1 + m1, 2 + m1, dst, cur)
  cur := raysCP(cylP, fP, k', 1 + m1 + kOld, 2 + m1 + k', dst, cur)
  tStartIdx := 1 + m1 + kOld + kOld
  bS := mem[cylP + 1 + tStartIdx]
  bE := mem[cylP + 1 + tStartIdx + m2]
  lenB := bE - bS
  z3 := shiftP(cylP, 1 + tStartIdx, dst, 2 + m1 + k' + k', m2, cur, bS)
  z4 := copyP(cylP, bS, dst + cur, 0, lenB)
  cur := cur + lenB
  mem[dst + 1 + nNew] := cur
  return cur
}

/-- Logical index for cylinder radial path reindexing. -/
structure L108CylRaysIdx where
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
  k' : ℕ
  f : Fin k' → Fin K

/-- Input cylinder words for `L108CylRaysIdx`. -/
noncomputable def L108CylRaysIdx.inEnc (I : L108CylRaysIdx) : List ℕ :=
  encodeCylinder I.T I.hR I.arcChoice I.hN I.P

/-- Output (reindexed) cylinder words for `L108CylRaysIdx`. -/
noncomputable def L108CylRaysIdx.outEnc (I : L108CylRaysIdx) : List ℕ :=
  encodeCylinder I.T I.hR I.arcChoice I.hN (I.P ∘ I.f)

/-- Word array representing `I.f`. -/
def L108CylRaysIdx.fWords (I : L108CylRaysIdx) : List ℕ :=
  List.ofFn (fun j : Fin I.k' => (I.f j).1)

/-- Time bound for `l108CylRaysW`: linear in `I.outEnc.length`. -/
def l108CylRaysWCost (outLen : ℕ) : ℕ :=
  120 * outLen + 400

/-- Specification of the direct writer `l108CylRaysW`. -/
def l108CylRaysWSpec (w : ℕ) : Spec L108CylRaysIdx where
  pre := fun I args => ⨆ (cylP : ℕ) (fP : ℕ) (dst : ℕ),
    ⌜args = [cylP, fP, I.k', dst] ∧ 1 < 2 ^ w ∧
      cylP + I.inEnc.length < 2 ^ w ∧ fP + I.k' < 2 ^ w ∧
      dst + I.outEnc.length < 2 ^ w⌝ *
    Assn.list cylP I.inEnc * Assn.list fP I.fWords * Assn.free dst I.outEnc.length
  post := fun I args v => ⨆ (cylP : ℕ) (fP : ℕ) (dst : ℕ),
    ⌜args = [cylP, fP, I.k', dst] ∧ v = I.outEnc.length⌝ *
    Assn.list cylP I.inEnc * Assn.list fP I.fWords * Assn.list dst I.outEnc

set_option maxHeartbeats 2000000 in
/-- `l108CylRaysW` meets `l108CylRaysWSpec` in time `120 * I.outEnc.length + 400`. -/
theorem l108CylRaysW_meets {w : ℕ} {p : Program} {f copyP shiftP raysCP : ℕ}
    (hp : p.procs[f]? = some (l108CylRaysW copyP shiftP raysCP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hshift : Meets w p shiftP ((l108CylRaysShiftSpec w).withCost fun x _ =>
      50 * x.2.2.1 + 20))
    (hrays : Meets w p raysCP ((l108CylRaysCopySpec w).withCost fun I _ =>
      21 * I.sel.flatten.length + 90 * I.k' + 25)) :
    Meets w p f ((l108CylRaysWSpec w).withCost fun I _ => l108CylRaysWCost I.outEnc.length) := by
  sep_enter I with hw hcyl hfP hdst
  let s := I.s
  let K := I.K
  let nc := I.R.cells.length
  let k' := I.k'
  let m1 := 8 + 2 * s
  let m2 := s + nc
  let nOld := 9 + 3 * s + 2 * K + nc
  let nNew := 9 + 3 * s + 2 * k' + nc
  let b0New := nNew + 2
  let tIdx := 1 + m1 + K + K
  -- Abstract `ls, A, RV', RE', B` so `sep_step` never unfolds `cylParts`
  obtain ⟨ls, A, RV', RE', B, hInEq, hlsLen, hAlen, hBlen, hRV'len, hRE'len, hOutEq, hpart0,
      hADrop, hBDrop, hRV'sel, hRE'sel⟩ :
      ∃ (ls A RV' RE' B : List (List ℕ)),
        I.inEnc = encParts ls ∧
        ls.length = nOld ∧
        A.length = m1 ∧
        B.length = m2 ∧
        RV'.length = k' ∧
        RE'.length = k' ∧
        I.outEnc =
          [nNew, b0New] ++
            l108CylStartsInit (b0New + 3) A ++
            l108CylStartsInit (b0New + 3 + A.flatten.length) RV' ++
            l108CylStartsInit (b0New + 3 + A.flatten.length + RV'.flatten.length) RE' ++
            l108CylStartsInit (b0New + 3 + A.flatten.length + RV'.flatten.length +
              RE'.flatten.length) B ++
            [b0New + 3 + A.flatten.length + RV'.flatten.length + RE'.flatten.length +
              B.flatten.length] ++
            [s, k', nc] ++ A.flatten ++ RV'.flatten ++ RE'.flatten ++ B.flatten ∧
        ls.getD 0 [] = [s, K, nc] ∧
        (ls.drop 1).take m1 = A ∧
        (ls.drop tIdx).take m2 = B ∧
        List.ofFn (fun j : Fin k' => ls.getD (1 + m1 + (I.f j).1) []) = RV' ∧
        List.ofFn (fun j : Fin k' => ls.getD (1 + m1 + K + (I.f j).1) []) = RE' := by
    refine ⟨cylParts I.T I.hR I.arcChoice I.hN I.P,
      l108CylHeadParts I.T I.arcChoice (C := I.C),
      List.ofFn (fun j : Fin k' => (I.P (I.f j)).verts),
      List.ofFn (fun j : Fin k' => (I.P (I.f j)).edges),
      l108CylTailParts I.T I.hR I.arcChoice I.hN,
      rfl, cylParts_length I.T I.hR I.arcChoice I.hN I.P,
      l108CylHeadParts_length I.T I.arcChoice (C := I.C),
      l108CylTailParts_length I.T I.hR I.arcChoice I.hN,
      by simp, by simp, ?_,
      cylParts_getD_counts I.T I.hR I.arcChoice I.hN I.P,
      l108Cyl_drop_head I.T I.hR I.arcChoice I.hN I.P, ?_, ?_, ?_⟩
    · simpa only [L108CylRaysIdx.outEnc, Function.comp_apply] using
        l108Cyl_enc_eq I.T I.hR I.arcChoice I.hN (I.P ∘ I.f)
    · simpa only [tIdx, m1, m2, show 1 + (8 + 2 * s) + K + K = 9 + 2 * s + 2 * K by wr_omega] using
        l108Cyl_drop_tail I.T I.hR I.arcChoice I.hN I.P
    · congr 1; funext j
      have h1 : 1 + m1 + (I.f j).1 = 9 + 2 * s + (I.f j).1 := by dsimp [m1]; wr_omega
      simpa [h1] using cylParts_getD_rayVerts I.T I.hR I.arcChoice I.hN I.P (I.f j)
    · congr 1; funext j
      have h1 : 1 + m1 + K + (I.f j).1 = 9 + 2 * s + K + (I.f j).1 := by dsimp [m1]; wr_omega
      simpa [h1] using cylParts_getD_rayEdges I.T I.hR I.arcChoice I.hN I.P (I.f j)
  let enc := encParts ls
  let bA := b0New + 3
  let bRV := bA + A.flatten.length
  let bRE := bRV + RV'.flatten.length
  let bB := bRE + RE'.flatten.length
  let bEnd := bB + B.flatten.length
  have hEncLen : enc.length = nOld + 2 + ls.flatten.length := by
    rw [encParts_length, hlsLen, List.length_flatten]
  have hOutLen : I.outEnc.length = bEnd := by
    have h := congrArg List.length hOutEq
    simp only [List.length_append, List.length_cons, List.length_nil, l108CylStartsInit_length,
      hAlen, hRV'len, hRE'len, hBlen] at h
    dsimp only [bEnd, bB, bRE, bRV, bA, b0New, nNew, m1, m2] at h ⊢
    wr_omega
  -- Read part 0 values from input cylinder
  have hb0Old : enc[1]'(by wr_omega) = partStart ls 0 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start ls (by wr_omega)
  have hb0Old_val : partStart ls 0 = nOld + 2 := by simp [partStart, hlsLen]
  have hpart0_lt : partStart ls 0 + 3 ≤ enc.length := by
    have h := partStart_add_le ls (i := 0) (by wr_omega)
    rw [hpart0] at h
    exact h
  have hsRead : enc[partStart ls 0]'(by wr_omega) = s := by
    rw [← List.getD_eq_getElem _ 0]
    have h := encParts_getD_part ls (i := 0) (j := 0) (by wr_omega) (by rw [hpart0]; simp)
    rw [hpart0] at h; exact h
  have hKRead : enc[partStart ls 0 + 1]'(by wr_omega) = K := by
    rw [← List.getD_eq_getElem _ 0]
    have h := encParts_getD_part ls (i := 0) (j := 1) (by wr_omega) (by rw [hpart0]; simp)
    rw [hpart0] at h; exact h
  have hncRead : enc[partStart ls 0 + 2]'(by wr_omega) = nc := by
    rw [← List.getD_eq_getElem _ 0]
    have h := encParts_getD_part ls (i := 0) (j := 2) (by wr_omega) (by rw [hpart0]; simp)
    rw [hpart0] at h; exact h
  -- Head and tail slice facts
  have haSRead : enc[2]'(by wr_omega) = partStart ls 1 := by
    rw [← List.getD_eq_getElem _ 0]; exact encParts_getD_start ls (by wr_omega)
  have haERead : enc[2 + m1]'(by wr_omega) = partStart ls (1 + m1) := by
    rw [← List.getD_eq_getElem _ 0, show 2 + m1 = (1 + m1) + 1 by wr_omega]
    exact encParts_getD_start ls (by wr_omega)
  have hAEndLe : partStart ls (1 + m1) ≤ (encParts ls).length :=
    le_trans (partStart_mono ls (by wr_omega)) (partStart_length ls).le
  have hAMono : partStart ls 1 ≤ partStart ls (1 + m1) := partStart_mono ls (by wr_omega)
  have hALenDiff : partStart ls (1 + m1) - partStart ls 1 = A.flatten.length := by
    have h := congrArg List.length (encParts_slice ls (i := 1) (j := 1 + m1) (by wr_omega))
    simp only [List.length_take, List.length_drop, show 1 + m1 - 1 = m1 by wr_omega, hADrop] at h
    wr_omega
  have hAEndLe' : partStart ls 1 + A.flatten.length ≤ enc.length := by
    change partStart ls 1 + A.flatten.length ≤ (encParts ls).length; wr_omega
  have hASlice : (enc.drop (partStart ls 1)).take A.flatten.length = A.flatten := by
    rw [← hALenDiff]
    simpa only [show 1 + m1 - 1 = m1 by wr_omega, hADrop] using
      encParts_slice ls (i := 1) (j := 1 + m1) (by wr_omega)
  have hbSRead : enc[1 + tIdx]'(by wr_omega) = partStart ls tIdx := by
    rw [← List.getD_eq_getElem _ 0, show 1 + tIdx = tIdx + 1 by wr_omega]
    exact encParts_getD_start ls (by wr_omega)
  have hbERead : enc[1 + tIdx + m2]'(by wr_omega) = partStart ls (tIdx + m2) := by
    rw [← List.getD_eq_getElem _ 0, show 1 + tIdx + m2 = (tIdx + m2) + 1 by wr_omega]
    exact encParts_getD_start ls (by wr_omega)
  have hBEndLe : partStart ls (tIdx + m2) ≤ (encParts ls).length :=
    le_trans (partStart_mono ls (by wr_omega)) (partStart_length ls).le
  have hBMono : partStart ls tIdx ≤ partStart ls (tIdx + m2) := partStart_mono ls (by wr_omega)
  have hBLenDiff : partStart ls (tIdx + m2) - partStart ls tIdx = B.flatten.length := by
    have h := congrArg List.length (encParts_slice ls (i := tIdx) (j := tIdx + m2) (by wr_omega))
    simp only [List.length_take, List.length_drop, show tIdx + m2 - tIdx = m2 by wr_omega, hBDrop] at h
    wr_omega
  have hBEndLe' : partStart ls tIdx + B.flatten.length ≤ enc.length := by
    change partStart ls tIdx + B.flatten.length ≤ (encParts ls).length; wr_omega
  have hBSlice : (enc.drop (partStart ls tIdx)).take B.flatten.length = B.flatten := by
    rw [← hBLenDiff]
    simpa only [show tIdx + m2 - tIdx = m2 by wr_omega, hBDrop] using
      encParts_slice ls (i := tIdx) (j := tIdx + m2) (by wr_omega)
  -- Radial path selection indices
  let idxV : L108CylRaysCopyIdx := ⟨ls, 1 + m1, K, k', I.f, bRV⟩
  let idxE : L108CylRaysCopyIdx := ⟨ls, 1 + m1 + K, K, k', I.f, bRE⟩
  have hSelV : idxV.sel = RV' := hRV'sel
  have hSelE : idxE.sel = RE' := hRE'sel
  have hVk : idxV.k' = k' := rfl
  have hEk : idxE.k' = k' := rfl
  have hVbase : idxV.srcPartBase = 1 + m1 := rfl
  have hEbase : idxE.srcPartBase = 1 + m1 + K := rfl
  have hVlen : idxV.srcPartBase + idxV.K ≤ idxV.ls.length := by dsimp [idxV, m1, nOld] at hlsLen ⊢; wr_omega
  have hElen : idxE.srcPartBase + idxE.K ≤ idxE.ls.length := by dsimp [idxE, m1, nOld] at hlsLen ⊢; wr_omega
  have hVcyl : cylP + (encParts idxV.ls).length < 2 ^ w := by rw [← hInEq]; exact hcyl
  have hEcyl : cylP + (encParts idxE.ls).length < 2 ^ w := by rw [← hInEq]; exact hcyl
  have hVcur0 : idxV.cur0 = bRV := rfl
  have hEcur0 : idxE.cur0 = bRE := rfl
  have hbRV_def : bRV = bA + A.flatten.length := rfl
  have hbRE_def : bRE = bRV + RV'.flatten.length := rfl
  have hbB_def : bB = bRE + RE'.flatten.length := rfl
  have hbEnd_def : bEnd = bB + B.flatten.length := rfl
  have hbA_def : bA = b0New + 3 := rfl
  have hb0_def : b0New = nNew + 2 := rfl
  have hnNew_def : nNew = 9 + 3 * s + 2 * k' + nc := rfl
  have hbEndDef : bEnd = 9 + 3 * s + 2 * k' + nc + 5 + A.flatten.length + RV'.flatten.length +
      RE'.flatten.length + B.flatten.length := by wr_omega
  have hm1_def : m1 = 8 + 2 * s := rfl
  have hm2_def : m2 = s + nc := rfl
  have hk'_def : k' = I.k' := rfl
  have htIdx_def : tIdx = 1 + m1 + K + K := rfl
  -- Split output free buffer after reading part 0 and computing sizes
  sep_apply (show Assn.list cylP I.inEnc = Assn.list cylP enc by rw [hInEq])
  sep_apply (show Assn.free dst I.outEnc.length = Assn.free dst bEnd by rw [hOutLen])
  have hcyl' : cylP + enc.length < 2 ^ w := by
    change cylP + (encParts ls).length < 2 ^ w; rw [← hInEq]; exact hcyl
  have hdst' : dst + bEnd < 2 ^ w := by rw [← hOutLen]; exact hdst
  sep_step
  simp only [hb0Old]
  sep_step
  obtain rfl : s_1 = s := hs_1.trans hsRead
  sep_step
  obtain rfl : kOld = K := hkOld.trans hKRead
  sep_step
  obtain rfl : nc_1 = nc := hnc_1.trans hncRead
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (l108Cyl_free_split dst nNew m1 k' m2 A.flatten.length RV'.flatten.length
    RE'.flatten.length B.flatten.length (by dsimp [nNew, m1, m2]; wr_omega))
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [haSRead]
  sep_step
  obtain rfl : aE = partStart ls (1 + m1) := by
    rw [haE]; convert haERead using 2; wr_omega
  sep_step
  -- shiftP for head starts
  have hShiftA : ∀ j < m1,
      partStart ls 1 ≤ enc.getD (2 + j) 0 ∧ bA + (enc.getD (2 + j) 0 - partStart ls 1) < 2 ^ w := by
    intro j hj
    have h1 : 2 + j = (1 + j) + 1 := by wr_omega
    rw [h1, encParts_getD_start ls (by wr_omega)]
    have hmj := partStart_mono ls (show 1 ≤ 1 + j by wr_omega)
    have hmj2 := partStart_mono ls (show 1 + j ≤ 1 + m1 by wr_omega)
    exact ⟨hmj, by wr_omega⟩
  sep_step from (enc, 2, m1, bA, partStart ls 1)
  rw [show l108CylShiftWords enc 2 m1 bA (partStart ls 1) = l108CylStartsInit bA A by
    rw [show (2 : ℕ) = 1 + 1 from rfl, l108CylShiftWords_encParts ls (by wr_omega) bA, hADrop]]
  -- copyP for head payload
  sep_apply (show Assn.free (dst + bA) A.flatten.length =
      Assn.list (dst + bA) (List.replicate A.flatten.length 0) from rfl)
  sep_step from (enc, List.replicate A.flatten.length 0, partStart ls 1, 0, A.flatten.length)
  rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
    List.replicate_zero, List.append_nil, hASlice]
  sep_step
  -- raysCP for radial path vertices
  have hVlt : dst + idxV.cur0 + idxV.sel.flatten.length < 2 ^ w := by
    rw [hSelV]; dsimp [idxV, bRV, bRE, bB, bEnd] at hdst' ⊢; wr_omega
  sep_apply (show Assn.free (dst + 2 + m1) k' = Assn.free (dst + (2 + m1)) k' by
    congr 1; wr_omega)
  sep_apply (show Assn.free (dst + bRV) RV'.flatten.length =
      Assn.free (dst + idxV.cur0) idxV.sel.flatten.length by rw [hSelV])
  sep_step from idxV
  rw [hSelV]
  -- raysCP for radial path edges
  have hElt : dst + idxE.cur0 + idxE.sel.flatten.length < 2 ^ w := by
    rw [hSelE]; dsimp [idxE, bRE, bB, bEnd] at hdst' ⊢; wr_omega
  sep_apply (show Assn.free (dst + 2 + m1 + k') k' = Assn.free (dst + (2 + m1 + k')) k' by
    congr 1; wr_omega)
  sep_apply (show Assn.free (dst + bRE) RE'.flatten.length =
      Assn.free (dst + idxE.cur0) idxE.sel.flatten.length by rw [hSelE])
  sep_step from idxE
  rw [hSelE]
  -- tail offset reads
  sep_step
  have hEncE : (encParts idxE.ls).length = nOld + 2 + ls.flatten.length := hEncLen
  have htStart_lt : tStartIdx + 1 < (encParts idxE.ls).length := by dsimp [nOld, m1] at *; wr_omega
  have htEnd_lt : 1 + tStartIdx + m2 < (encParts idxE.ls).length := by dsimp [nOld, m1, m2] at *; wr_omega
  sep_step
  obtain rfl : bS = partStart ls tIdx := by
    rw [hbS]; convert hbSRead using 2; wr_omega
  sep_step
  obtain rfl : bE = partStart ls (tIdx + m2) := by
    rw [hbE]; convert hbERead using 2; wr_omega
  sep_step
  -- shiftP for tail starts
  have hShiftB : ∀ j < m2,
      partStart ls tIdx ≤ enc.getD (1 + tIdx + j) 0 ∧
        bB + (enc.getD (1 + tIdx + j) 0 - partStart ls tIdx) < 2 ^ w := by
    intro j hj
    have h1 : 1 + tIdx + j = (tIdx + j) + 1 := by wr_omega
    rw [h1, encParts_getD_start ls (by wr_omega)]
    have hmj := partStart_mono ls (show tIdx ≤ tIdx + j by wr_omega)
    have hmj2 := partStart_mono ls (show tIdx + j ≤ tIdx + m2 by wr_omega)
    exact ⟨hmj, by wr_omega⟩
  sep_apply (show Assn.free (dst + 2 + m1 + k' + k') m2 =
      Assn.free (dst + (2 + m1 + k' + k')) m2 by congr 1; wr_omega)
  sep_step from (enc, 1 + tIdx, m2, bB, partStart ls tIdx)
  rw [show l108CylShiftWords enc (1 + tIdx) m2 bB (partStart ls tIdx) = l108CylStartsInit bB B by
    rw [l108CylShiftWords_encParts ls (by wr_omega) bB, hBDrop]]
  -- copyP for tail payload
  sep_apply (show Assn.free (dst + bB) B.flatten.length =
      Assn.list (dst + bB) (List.replicate B.flatten.length 0) from rfl)
  sep_step from (enc, List.replicate B.flatten.length 0, partStart ls tIdx, 0, B.flatten.length)
  rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, Nat.sub_self,
    List.replicate_zero, List.append_nil, hBSlice]
  sep_step
  sep_step
  -- Rejoin the 12 slots into `Assn.list dst I.outEnc`
  sep_apply (show Assn.list (dst + (2 + m1)) (l108CylStartsInit bRV RV') =
      Assn.list (dst + 2 + m1) (l108CylStartsInit bRV RV') by congr 1; wr_omega)
  sep_apply (show Assn.list (dst + (2 + m1 + k')) (l108CylStartsInit bRE RE') =
      Assn.list (dst + 2 + m1 + k') (l108CylStartsInit bRE RE') by congr 1; wr_omega)
  sep_apply (show Assn.list (dst + (2 + m1 + k' + k')) (l108CylStartsInit bB B) =
      Assn.list (dst + 2 + m1 + k' + k') (l108CylStartsInit bB B) by congr 1; wr_omega)
  have hJoin := l108Cyl_list_join dst nNew b0New bEnd s k' nc
    (l108CylStartsInit bA A) (l108CylStartsInit bRV RV')
    (l108CylStartsInit bRE RE') (l108CylStartsInit bB B)
    A.flatten RV'.flatten RE'.flatten B.flatten
    (by simp only [l108CylStartsInit_length, hAlen, hRV'len, hRE'len, hBlen]; dsimp [nNew, m1, m2]; wr_omega)
    rfl
  rw [← hOutEq] at hJoin
  simp only [l108CylStartsInit_length, hAlen, hRV'len, hRE'len] at hJoin
  sep_apply hJoin
  sep_apply (show Assn.list cylP enc = Assn.list cylP I.inEnc by rw [hInEq])
  sep_step
  -- Close cost bound
  dsimp only [l108CylRaysWCost]
  wr_omega

/-! ## Entry-spec wrapper `l108CylRays` and module `l108CylRaysMod` -/

/-- Entry procedure of `l108CylRays`: writes `encodeCylinder T hR arcChoice hN (P ∘ f)` at `hp + 2`,
stores `(hp + 2, out.length)` at `hp .. hp + 1`, and returns `hp + 2 + out.length`. -/
wram_def l108CylRays (raysWP : ℕ) (cylP, fP, k', hp) {
  len := raysWP(cylP, fP, k', hp + 2)
  mem[hp] := hp + 2
  mem[hp + 1] := len
  return hp + 2 + len
}

/-- Time bound for `l108CylRays`: linear in `I.outEnc.length` (and hence in `I.inEnc.length`
whenever `I.f` is injective, by `l108Cyl_encode_length_le_of_inj`). -/
def l108CylRaysCost (outLen : ℕ) : ℕ :=
  120 * outLen + 450

/-- Specification of `l108CylRays` in the entry-spec layout: input cylinder at `cylP`, index array
at `fP`, free block at `hp`, output pointer and length at `hp .. hp + 1`, output cylinder at
`outPtr`, and remaining free block at `v`. -/
def l108CylRaysSpec (w : ℕ) : Spec (L108CylRaysIdx × ℕ) where
  pre := fun ⟨I, rem⟩ args => ⨆ (cylP : ℕ) (fP : ℕ) (hp : ℕ),
    ⌜args = [cylP, fP, I.k', hp] ∧ 1 < 2 ^ w ∧
      cylP + I.inEnc.length < 2 ^ w ∧ fP + I.k' < 2 ^ w ∧
      hp + 2 + I.outEnc.length + rem < 2 ^ w⌝ *
    Assn.list cylP I.inEnc * Assn.list fP I.fWords *
    Assn.free hp (2 + I.outEnc.length + rem)
  post := fun ⟨I, rem⟩ args v => ⨆ (cylP : ℕ) (fP : ℕ) (hp : ℕ) (outPtr : ℕ),
    ⌜args = [cylP, fP, I.k', hp] ∧ outPtr = hp + 2 ∧ v = outPtr + I.outEnc.length⌝ *
    Assn.list cylP I.inEnc * Assn.list fP I.fWords *
    (hp ↦ outPtr) * (hp + 1 ↦ I.outEnc.length) *
    Assn.list outPtr I.outEnc * Assn.free v rem

/-- `l108CylRays` meets `l108CylRaysSpec` in time `120 * I.outEnc.length + 450`. -/
theorem l108CylRays_meets {w : ℕ} {p : Program} {f raysWP : ℕ}
    (hf : p.procs[f]? = some (l108CylRays raysWP))
    (hraysW : Meets w p raysWP ((l108CylRaysWSpec w).withCost fun I _ =>
      l108CylRaysWCost I.outEnc.length)) :
    Meets w p f ((l108CylRaysSpec w).withCost fun ⟨I, _⟩ _ => l108CylRaysCost I.outEnc.length) := by
  sep_enter ⟨I, rem⟩ with hw hcyl hfP hhp
  have e1 : ∀ a, Assn.free a 1 = (a ↦ 0) := fun a => by simp [Assn.free]
  sep_apply (show Assn.free hp (2 + I.outEnc.length + rem) =
      (hp ↦ 0) * (hp + 1 ↦ 0) * Assn.free (hp + 2) I.outEnc.length *
        Assn.free (hp + 2 + I.outEnc.length) rem by
    rw [show 2 + I.outEnc.length + rem = 1 + 1 + I.outEnc.length + rem by wr_omega,
      Assn.free_add', Assn.free_add', Assn.free_add', e1, e1,
      show hp + (1 + 1) = hp + 2 by wr_omega,
      show hp + (1 + 1 + I.outEnc.length) = hp + 2 + I.outEnc.length by wr_omega])
  sep_step from I
  sep_step
  sep_step
  sep_step
  unfold l108CylRaysCost l108CylRaysWCost; wr_omega

/-- Self-contained Word-RAM module for cylinder radial path reindexing. -/
def l108CylRaysMod : Module String :=
  ⟨[("l108cr:entry", fun i => l108CylRays (i "l108cr:w")),
    ("l108cr:w", fun i => l108CylRaysW (i "l108cr:copy") (i "l108cr:shift") (i "l108cr:rays")),
    ("l108cr:shift", fun _ => l108CylRaysShift),
    ("l108cr:rays", fun i => l108CylRaysCopy (i "l108cr:copy")),
    ("l108cr:copy", fun _ => copySlice)]⟩

theorem l108CylRaysMod_noRand : l108CylRaysMod.NoRand := by
  unfold l108CylRaysMod; wram_no_rand

theorem l108CylRaysMod_names_nodup : l108CylRaysMod.names.Nodup :=
  nodup_of_check (by decide)

/-- When `l108CylRaysMod` is placed in `p`, `"l108cr:entry"` meets `l108CylRaysSpec` and
`"l108cr:w"` meets `l108CylRaysWSpec`. -/
theorem l108CylRaysMod_meetsW {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : l108CylRaysMod.Placed p idx) :
    Meets w p (idx "l108cr:w")
      ((l108CylRaysWSpec w).withCost fun I _ => l108CylRaysWCost I.outEnc.length) := by
  have hcopy := copySlice_meets (w := w)
    (hpl.get (n := "l108cr:copy") (b := fun _ => copySlice) (by first | mem_step | simp [l108CylRaysMod]))
  have hshift := l108CylRaysShift_meets (w := w)
    (hpl.get (n := "l108cr:shift") (b := fun _ => l108CylRaysShift) (by first | mem_step | simp [l108CylRaysMod]))
  have hrays := l108CylRaysCopy_meets
    (hpl.get (n := "l108cr:rays") (b := fun i => l108CylRaysCopy (i "l108cr:copy"))
      (by first | mem_step | simp [l108CylRaysMod])) hcopy
  exact l108CylRaysW_meets
    (hpl.get (n := "l108cr:w")
      (b := fun i => l108CylRaysW (i "l108cr:copy") (i "l108cr:shift") (i "l108cr:rays"))
      (by first | mem_step | simp [l108CylRaysMod])) hcopy hshift hrays

/-- When `l108CylRaysMod` is placed in `p`, `"l108cr:entry"` meets `l108CylRaysSpec`. -/
theorem l108CylRaysMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : l108CylRaysMod.Placed p idx) :
    Meets w p (idx "l108cr:entry")
      ((l108CylRaysSpec w).withCost fun ⟨I, _⟩ _ => l108CylRaysCost I.outEnc.length) :=
  l108CylRays_meets
    (hpl.get (n := "l108cr:entry") (b := fun i => l108CylRays (i "l108cr:w"))
      (by first | mem_step | simp [l108CylRaysMod])) (l108CylRaysMod_meetsW hpl)

end

end MinorDecomp

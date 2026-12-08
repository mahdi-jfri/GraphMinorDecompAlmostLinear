module

public import MinorDecomp.Dyn.WramRefineGraftComp2c
public import MinorDecomp.Dyn.WramRefineExpand
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3a: Copying `D_X` and Locating Component Target Leaves (`WramRefineGraftTree1`)

Verifies the first half of Phase 3 (attaching component trees into `D_X`):

1. `refGraftCopyRow` (`refGraftCopyRow_meets`): copies `len` words from `pSrc` to `pDst`
   in `O(len + 1)` time.
2. `refGraftCopyDXMeta` (`refGraftCopyDXMeta_meets`): copies `xPar/xLeft/xRight/xBL[0..mX)`
   into `locPar/locLeft/locRight/locBL[0..mX)`, remapping `capX ↦ localCap`, in `O(mX + 1)` time.
3. `refGraftMarkBagTop` & `refGraftClearBagMapV`: marks `mapV[v] := val` (when `mapV[v] == 0`)
   or clears `mapV[v] := 0` over a bag row of length `bl` in `O(bl + 1)` time.
4. `refGraftBfsS` (`refGraftBfsS_meets`) & `refGraftClearMapVS` (`refGraftClearMapVS_meets`):
   top-down BFS on the unexpanded tree `S` (`0..ms-1`, children `xLeft[ms+r], xRight[ms+r]`)
   computing `depS[r]` and `mapV[v] = top_S(v) + 1`, plus cleanup restoring `mapV` to `0`, in
   `O(ms * (B + 1) + 1)` time.
5. `refGraftDeepestTopWram` (`refGraftDeepestTop_meets`), `refGraftFindOneLeaf`
   (`refGraftFindOneLeaf_meets`), and `refGraftFindLeavesLoop` (`refGraftFindLeavesLoop_meets`):
   for every `cid < numComps`, locates the deepest top node
   `r* < ms` of `iface[cid]` and invokes `refFindSubsetLeaf` (`refineExpandMod`) to find
   `targetLeaf[cid] < mX`, in `O(numComps * (B² + 1) + 1)` time.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep

/-! ## Section 1: List-Prefix Split Helper & `refGraftCopyRow` -/

section RefGraftCopyRow

/-- Splits `Assn.list p xs` at prefix length `k ≤ xs.length`. -/
lemma refGraft_assn_split_take {p k : ℕ} {xs : List ℕ} (hk : k ≤ xs.length) :
    Assn.list p xs = Assn.list p (xs.take k) * Assn.list (p + k) (xs.drop k) := by
  conv_lhs => rw [← List.take_append_drop k xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hk]

/-- Pure model of copying `k` words from `src` into `dst`. -/
def refGraftCopyRowModel (src : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, dst => dst
  | k + 1, dst => (refGraftCopyRowModel src k dst).set k (src.getD k 0)

lemma refGraftCopyRowModel_length (src : List ℕ) (k : ℕ) (dst : List ℕ) :
    (refGraftCopyRowModel src k dst).length = dst.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [refGraftCopyRowModel, ih]

lemma refGraftCopyRowModel_eq (src dst : List ℕ) (k : ℕ)
    (hsrc : k ≤ src.length) (hdst : k ≤ dst.length) :
    refGraftCopyRowModel src k dst = src.take k ++ dst.drop k := by
  induction k with
  | zero => simp [refGraftCopyRowModel]
  | succ k ih =>
    have h1 := ih (by wr_omega) (by wr_omega)
    dsimp only [refGraftCopyRowModel]
    rw [h1]
    apply List.ext_getElem
    · simp only [List.length_set, List.length_append, List.length_take, List.length_drop]; wr_omega
    · intro i hi1 hi2
      by_cases hik : i = k
      · subst hik
        rw [List.getElem_set_self, List.getElem_append_left (by rw [List.length_take]; wr_omega),
          List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
      · rw [List.getElem_set_ne (Ne.symm hik)]
        by_cases hlt : i < k
        · rw [List.getElem_append_left (by rw [List.length_take]; wr_omega), List.getElem_take,
            List.getElem_append_left (by rw [List.length_take]; wr_omega), List.getElem_take]
        · have hgt : k + 1 ≤ i := by wr_omega
          rw [List.getElem_append_right (by rw [List.length_take]; wr_omega),
            List.getElem_append_right (by rw [List.length_take]; wr_omega),
            List.getElem_drop, List.getElem_drop]
          have hlen1 : (src.take k).length = k := by rw [List.length_take]; wr_omega
          have hlen2 : (src.take (k + 1)).length = k + 1 := by rw [List.length_take]; wr_omega
          congr 1; wr_omega

/-- Copies `len` words from `pSrc[0..len)` to `pDst[0..len)` in `O(len + 1)` time. -/
wram_def refGraftCopyRow (pSrc, pDst, len) {
  i := 0
  while i < len {
    x := mem[pSrc + i]
    mem[pDst + i] := x
    i := i + 1
  }
  return 0
}

def refGraftCopyRowSpec (ws : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (len, src, dst) args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, pDst, len] ∧ len ≤ src.length ∧ len ≤ dst.length ∧ len + 16 < 2 ^ ws⌝ *
      Assn.list pSrc src * Assn.list pDst dst
  post := fun (len, src, dst) args o =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, pDst, len] ∧ o = 0⌝ *
      Assn.list pSrc src * Assn.list pDst (src.take len ++ dst.drop len)

private irreducible_def RefGraftCopyRowInv (len : ℕ) (src dst0 : List ℕ)
    (i : ℕ) (dstCur : List ℕ) : Prop :=
  i ≤ len ∧ dstCur = refGraftCopyRowModel src i dst0

set_option maxHeartbeats 400000 in
theorem refGraftCopyRow_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftCopyRow) :
    Meets ws prog f ((refGraftCopyRowSpec ws).withCost fun (len, _, _) _ => 35 * len + 25) := by
  sep_enter ⟨len, src, dst⟩ with hsrc hdst hws
  sep_words
  have hpS_end : 0 < src.length → pSrc + src.length ≤ 2 ^ ws := fun h => hwords (List.ne_nil_of_length_pos h)
  have hpD_end : 0 < dst.length → pDst + dst.length ≤ 2 ^ ws := fun h => hwords_2 (List.ne_nil_of_length_pos h)
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ =>
    (⟨[pSrc, pDst, len, st.1, st.2.2],
      RefGraftCopyRowInv len src dst st.1 st.2.1,
      35 * (len - st.1) + 12,
      [Assn.list pSrc src, Assn.list pDst st.2.1]⟩ : SInv))
    (fun st => len - st.1)
    from (0, dst, 0)
    with ⟨i, dstCur, x0⟩
  · rw [RefGraftCopyRowInv_def] at hinv
    rcases hinv with ⟨hi_le, hdst_eq⟩
    have hi_lt : i < len := by wr_omega
    have hdst_len : dstCur.length = dst.length := by rw [hdst_eq, refGraftCopyRowModel_length]
    have hpS_i : pSrc + i < 2 ^ ws := by have := hpS_end (by wr_omega); wr_omega
    have hpD_i : pDst + i < 2 ^ ws := by have := hpD_end (by wr_omega); wr_omega
    sep_step -- x := mem[pSrc + i]
    sep_step -- mem[pDst + i] := x
    have hinv' : RefGraftCopyRowInv len src dst (i + 1) (dstCur.set i (src[i]'(by wr_omega))) := by
      rw [RefGraftCopyRowInv_def]; dsimp only [refGraftCopyRowModel]
      rw [← hdst_eq, List.getD_eq_getElem _ _ (by wr_omega)]
      exact ⟨by wr_omega, rfl⟩
    sep_step -- i := i + 1
  · rw [RefGraftCopyRowInv_def] at hinv
    rcases hinv with ⟨hi_le, hdst_eq⟩
    have hi_eq : i = len := by wr_omega
    rw [hi_eq] at hdst_eq; subst hdst_eq
    rw [refGraftCopyRowModel_eq src dst len hsrc hdst]
    sep_step -- return 0
  · rw [RefGraftCopyRowInv_def]; exact ⟨Nat.zero_le _, rfl⟩

end RefGraftCopyRow

/-! ## Section 2: Copying `D_X` Metadata (`refGraftCopyDXMeta`) -/

section RefGraftCopyDX

/-- Pure model copying `k` nodes of `D_X` metadata (`xPar/xLeft/xRight/xBL`) into
`locPar/locLeft/locRight/locBL`, remapping `capX ↦ localCap`. -/
def refGraftCopyDXMetaModel (capX localCap : ℕ)
    (xPar xLeft xRight xBL : List ℕ) :
    ℕ → List ℕ × List ℕ × List ℕ × List ℕ → List ℕ × List ℕ × List ℕ × List ℕ
  | 0, st => st
  | k + 1, st =>
    let st' := refGraftCopyDXMetaModel capX localCap xPar xLeft xRight xBL k st
    let p := xPar.getD k capX
    let l := xLeft.getD k capX
    let r := xRight.getD k capX
    let bl := xBL.getD k 0
    (st'.1.set k (if p == capX then localCap else p),
     st'.2.1.set k (if l == capX then localCap else l),
     st'.2.2.1.set k (if r == capX then localCap else r),
     st'.2.2.2.set k bl)

lemma refGraftCopyDXMetaModel_lengths (capX localCap : ℕ)
    (xPar xLeft xRight xBL : List ℕ) (k : ℕ) (st : List ℕ × List ℕ × List ℕ × List ℕ) :
    let r := refGraftCopyDXMetaModel capX localCap xPar xLeft xRight xBL k st
    r.1.length = st.1.length ∧ r.2.1.length = st.2.1.length ∧
    r.2.2.1.length = st.2.2.1.length ∧ r.2.2.2.length = st.2.2.2.length := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    dsimp only [refGraftCopyDXMetaModel]
    simp [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]

/-- Copies `D_X` tree links and bag lengths for `0 .. mX - 1`, remapping `capX ↦ localCap`. -/
wram_def refGraftCopyDXMeta
    (mX, capX, localCap, pXPar, pXLeft, pXRight, pXBL, pLocPar, pLocLeft, pLocRight, pLocBL) {
  u := 0
  while u < mX {
    p := mem[pXPar + u]
    if p == capX { p := localCap } else { p := p }
    mem[pLocPar + u] := p
    l := mem[pXLeft + u]
    if l == capX { l := localCap } else { l := l }
    mem[pLocLeft + u] := l
    r := mem[pXRight + u]
    if r == capX { r := localCap } else { r := r }
    mem[pLocRight + u] := r
    bl := mem[pXBL + u]
    mem[pLocBL + u] := bl
    u := u + 1
  }
  return 0
}

structure RefGraftCopyDXMetaIn where
  mX : ℕ
  capX : ℕ
  localCap : ℕ
  xPar : List ℕ
  xLeft : List ℕ
  xRight : List ℕ
  xBL : List ℕ
  locPar0 : List ℕ
  locLeft0 : List ℕ
  locRight0 : List ℕ
  locBL0 : List ℕ

def refGraftCopyDXMetaSpec (ws : ℕ) : Spec RefGraftCopyDXMetaIn where
  pre := fun d args =>
    ⨆ (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ),
      ⌜args = [d.mX, d.capX, d.localCap, pXPar, pXLeft, pXRight, pXBL,
               pLocPar, pLocLeft, pLocRight, pLocBL] ∧
        d.mX ≤ d.xPar.length ∧ d.mX ≤ d.xLeft.length ∧ d.mX ≤ d.xRight.length ∧ d.mX ≤ d.xBL.length ∧
        d.mX ≤ d.locPar0.length ∧ d.mX ≤ d.locLeft0.length ∧
        d.mX ≤ d.locRight0.length ∧ d.mX ≤ d.locBL0.length ∧
        d.mX + d.capX + d.localCap + 32 < 2 ^ ws⌝ *
      Assn.list pXPar d.xPar * Assn.list pXLeft d.xLeft * Assn.list pXRight d.xRight *
      Assn.list pXBL d.xBL *
      Assn.list pLocPar d.locPar0 * Assn.list pLocLeft d.locLeft0 *
      Assn.list pLocRight d.locRight0 * Assn.list pLocBL d.locBL0
  post := fun d args o =>
    ⨆ (pXPar : ℕ) (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ)
      (pLocPar : ℕ) (pLocLeft : ℕ) (pLocRight : ℕ) (pLocBL : ℕ),
      let r := refGraftCopyDXMetaModel d.capX d.localCap d.xPar d.xLeft d.xRight d.xBL d.mX
        (d.locPar0, d.locLeft0, d.locRight0, d.locBL0)
      ⌜args = [d.mX, d.capX, d.localCap, pXPar, pXLeft, pXRight, pXBL,
               pLocPar, pLocLeft, pLocRight, pLocBL] ∧ o = 0⌝ *
      Assn.list pXPar d.xPar * Assn.list pXLeft d.xLeft * Assn.list pXRight d.xRight *
      Assn.list pXBL d.xBL *
      Assn.list pLocPar r.1 * Assn.list pLocLeft r.2.1 *
      Assn.list pLocRight r.2.2.1 * Assn.list pLocBL r.2.2.2

private irreducible_def RefGraftCopyDXMetaInv (d : RefGraftCopyDXMetaIn)
    (u : ℕ) (st : List ℕ × List ℕ × List ℕ × List ℕ) : Prop :=
  u ≤ d.mX ∧ st = refGraftCopyDXMetaModel d.capX d.localCap d.xPar d.xLeft d.xRight d.xBL u
    (d.locPar0, d.locLeft0, d.locRight0, d.locBL0)

set_option maxHeartbeats 800000 in
theorem refGraftCopyDXMeta_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftCopyDXMeta) :
    Meets ws prog f ((refGraftCopyDXMetaSpec ws).withCost fun d _ => 110 * d.mX + 30) := by
  sep_enter d with hxp hxl hxr hxbl hlp hll hlr hlbl hws
  sep_words
  have hpXP : 0 < d.xPar.length → pXPar + d.xPar.length ≤ 2 ^ ws := fun h => hwords (List.ne_nil_of_length_pos h)
  have hpXL : 0 < d.xLeft.length → pXLeft + d.xLeft.length ≤ 2 ^ ws := fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpXR : 0 < d.xRight.length → pXRight + d.xRight.length ≤ 2 ^ ws := fun h => hwords_3 (List.ne_nil_of_length_pos h)
  have hpXBL : 0 < d.xBL.length → pXBL + d.xBL.length ≤ 2 ^ ws := fun h => hwords_4 (List.ne_nil_of_length_pos h)
  have hpLP : 0 < d.locPar0.length → pLocPar + d.locPar0.length ≤ 2 ^ ws := fun h => hwords_5 (List.ne_nil_of_length_pos h)
  have hpLL : 0 < d.locLeft0.length → pLocLeft + d.locLeft0.length ≤ 2 ^ ws := fun h => hwords_6 (List.ne_nil_of_length_pos h)
  have hpLR : 0 < d.locRight0.length → pLocRight + d.locRight0.length ≤ 2 ^ ws := fun h => hwords_7 (List.ne_nil_of_length_pos h)
  have hpLBL : 0 < d.locBL0.length → pLocBL + d.locBL0.length ≤ 2 ^ ws := fun h => hwords_8 (List.ne_nil_of_length_pos h)
  sep_step -- u := 0
  sep_while (fun st : ℕ × (List ℕ × List ℕ × List ℕ × List ℕ) × ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.mX, d.capX, d.localCap, pXPar, pXLeft, pXRight, pXBL, pLocPar, pLocLeft, pLocRight, pLocBL,
       st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      RefGraftCopyDXMetaInv d st.1 st.2.1,
      110 * (d.mX - st.1) + 12,
      [Assn.list pXPar d.xPar, Assn.list pXLeft d.xLeft, Assn.list pXRight d.xRight, Assn.list pXBL d.xBL,
       Assn.list pLocPar st.2.1.1, Assn.list pLocLeft st.2.1.2.1,
       Assn.list pLocRight st.2.1.2.2.1, Assn.list pLocBL st.2.1.2.2.2]⟩ : SInv))
    (fun st => d.mX - st.1)
    from (0, (d.locPar0, d.locLeft0, d.locRight0, d.locBL0), 0, 0, 0, 0)
    with ⟨u, stCur, p0, l0, r0, bl0⟩
  · rw [RefGraftCopyDXMetaInv_def] at hinv
    rcases hinv with ⟨hu_le, hst_eq⟩
    have hu_lt : u < d.mX := by wr_omega
    have hlens := refGraftCopyDXMetaModel_lengths d.capX d.localCap d.xPar d.xLeft d.xRight d.xBL u
      (d.locPar0, d.locLeft0, d.locRight0, d.locBL0)
    rw [← hst_eq] at hlens
    have hpXP_u : pXPar + u < 2 ^ ws := by have := hpXP (by wr_omega); wr_omega
    have hpXL_u : pXLeft + u < 2 ^ ws := by have := hpXL (by wr_omega); wr_omega
    have hpXR_u : pXRight + u < 2 ^ ws := by have := hpXR (by wr_omega); wr_omega
    have hpXBL_u : pXBL + u < 2 ^ ws := by have := hpXBL (by wr_omega); wr_omega
    have hpLP_u : pLocPar + u < 2 ^ ws := by have := hpLP (by wr_omega); wr_omega
    have hpLL_u : pLocLeft + u < 2 ^ ws := by have := hpLL (by wr_omega); wr_omega
    have hpLR_u : pLocRight + u < 2 ^ ws := by have := hpLR (by wr_omega); wr_omega
    have hpLBL_u : pLocBL + u < 2 ^ ws := by have := hpLBL (by wr_omega); wr_omega
    wr_set pv := d.xPar[u]'(by wr_omega)
    wr_set lv := d.xLeft[u]'(by wr_omega)
    wr_set rv := d.xRight[u]'(by wr_omega)
    wr_set blv := d.xBL[u]'(by wr_omega)
    have hp_get : d.xPar.getD u d.capX = pv := List.getD_eq_getElem _ _ (by wr_omega)
    have hl_get : d.xLeft.getD u d.capX = lv := List.getD_eq_getElem _ _ (by wr_omega)
    have hr_get : d.xRight.getD u d.capX = rv := List.getD_eq_getElem _ _ (by wr_omega)
    have hbl_get : d.xBL.getD u 0 = blv := List.getD_eq_getElem _ _ (by wr_omega)
    sep_step -- p := mem[pXPar + u]
    sep_step -- if p == capX
    · -- p == capX
      sep_step -- p := localCap
      sep_step -- mem[pLocPar + u] := p
      sep_step -- l := mem[pXLeft + u]
      sep_step -- if l == capX
      · sep_step; sep_step; sep_step; sep_step -- l := localCap; mem; r := mem; if r == capX
        · sep_step; sep_step; sep_step; sep_step
          have hinv' : RefGraftCopyDXMetaInv d (u + 1)
              (stCur.1.set u d.localCap, stCur.2.1.set u d.localCap, stCur.2.2.1.set u d.localCap, stCur.2.2.2.set u blv) := by
            rw [RefGraftCopyDXMetaInv_def]; dsimp only [refGraftCopyDXMetaModel]
            rw [← hst_eq, hp_get, hl_get, hr_get, hbl_get]
            have h1 : (pv == d.capX) = true := beq_iff_eq.mpr (by wr_omega)
            have h2 : (lv == d.capX) = true := beq_iff_eq.mpr (by wr_omega)
            have h3 : (rv == d.capX) = true := beq_iff_eq.mpr (by wr_omega)
            rw [h1, h2, h3]; exact ⟨by wr_omega, rfl⟩
          sep_step
        · sep_step; sep_step; sep_step; sep_step
          have hinv' : RefGraftCopyDXMetaInv d (u + 1)
              (stCur.1.set u d.localCap, stCur.2.1.set u d.localCap, stCur.2.2.1.set u rv, stCur.2.2.2.set u blv) := by
            rw [RefGraftCopyDXMetaInv_def]; dsimp only [refGraftCopyDXMetaModel]
            rw [← hst_eq, hp_get, hl_get, hr_get, hbl_get]
            have h1 : (pv == d.capX) = true := beq_iff_eq.mpr (by wr_omega)
            have h2 : (lv == d.capX) = true := beq_iff_eq.mpr (by wr_omega)
            have h3 : (rv == d.capX) = false := beq_false_of_ne (by wr_omega)
            rw [h1, h2, h3]; exact ⟨by wr_omega, rfl⟩
          sep_step
      · sep_step; sep_step; sep_step; sep_step
        · sep_step; sep_step; sep_step; sep_step
          have hinv' : RefGraftCopyDXMetaInv d (u + 1)
              (stCur.1.set u d.localCap, stCur.2.1.set u lv, stCur.2.2.1.set u d.localCap, stCur.2.2.2.set u blv) := by
            rw [RefGraftCopyDXMetaInv_def]; dsimp only [refGraftCopyDXMetaModel]
            rw [← hst_eq, hp_get, hl_get, hr_get, hbl_get]
            have h1 : (pv == d.capX) = true := beq_iff_eq.mpr (by wr_omega)
            have h2 : (lv == d.capX) = false := beq_false_of_ne (by wr_omega)
            have h3 : (rv == d.capX) = true := beq_iff_eq.mpr (by wr_omega)
            rw [h1, h2, h3]; exact ⟨by wr_omega, rfl⟩
          sep_step
        · sep_step; sep_step; sep_step; sep_step
          have hinv' : RefGraftCopyDXMetaInv d (u + 1)
              (stCur.1.set u d.localCap, stCur.2.1.set u lv, stCur.2.2.1.set u rv, stCur.2.2.2.set u blv) := by
            rw [RefGraftCopyDXMetaInv_def]; dsimp only [refGraftCopyDXMetaModel]
            rw [← hst_eq, hp_get, hl_get, hr_get, hbl_get]
            have h1 : (pv == d.capX) = true := beq_iff_eq.mpr (by wr_omega)
            have h2 : (lv == d.capX) = false := beq_false_of_ne (by wr_omega)
            have h3 : (rv == d.capX) = false := beq_false_of_ne (by wr_omega)
            rw [h1, h2, h3]; exact ⟨by wr_omega, rfl⟩
          sep_step
    · -- p ≠ capX
      sep_step -- p := p
      sep_step -- mem[pLocPar + u] := p
      sep_step -- l := mem[pXLeft + u]
      sep_step -- if l == capX
      · sep_step; sep_step; sep_step; sep_step
        · sep_step; sep_step; sep_step; sep_step
          have hinv' : RefGraftCopyDXMetaInv d (u + 1)
              (stCur.1.set u pv, stCur.2.1.set u d.localCap, stCur.2.2.1.set u d.localCap, stCur.2.2.2.set u blv) := by
            rw [RefGraftCopyDXMetaInv_def]; dsimp only [refGraftCopyDXMetaModel]
            rw [← hst_eq, hp_get, hl_get, hr_get, hbl_get]
            have h1 : (pv == d.capX) = false := beq_false_of_ne (by wr_omega)
            have h2 : (lv == d.capX) = true := beq_iff_eq.mpr (by wr_omega)
            have h3 : (rv == d.capX) = true := beq_iff_eq.mpr (by wr_omega)
            rw [h1, h2, h3]; exact ⟨by wr_omega, rfl⟩
          sep_step
        · sep_step; sep_step; sep_step; sep_step
          have hinv' : RefGraftCopyDXMetaInv d (u + 1)
              (stCur.1.set u pv, stCur.2.1.set u d.localCap, stCur.2.2.1.set u rv, stCur.2.2.2.set u blv) := by
            rw [RefGraftCopyDXMetaInv_def]; dsimp only [refGraftCopyDXMetaModel]
            rw [← hst_eq, hp_get, hl_get, hr_get, hbl_get]
            have h1 : (pv == d.capX) = false := beq_false_of_ne (by wr_omega)
            have h2 : (lv == d.capX) = true := beq_iff_eq.mpr (by wr_omega)
            have h3 : (rv == d.capX) = false := beq_false_of_ne (by wr_omega)
            rw [h1, h2, h3]; exact ⟨by wr_omega, rfl⟩
          sep_step
      · sep_step; sep_step; sep_step; sep_step
        · sep_step; sep_step; sep_step; sep_step
          have hinv' : RefGraftCopyDXMetaInv d (u + 1)
              (stCur.1.set u pv, stCur.2.1.set u lv, stCur.2.2.1.set u d.localCap, stCur.2.2.2.set u blv) := by
            rw [RefGraftCopyDXMetaInv_def]; dsimp only [refGraftCopyDXMetaModel]
            rw [← hst_eq, hp_get, hl_get, hr_get, hbl_get]
            have h1 : (pv == d.capX) = false := beq_false_of_ne (by wr_omega)
            have h2 : (lv == d.capX) = false := beq_false_of_ne (by wr_omega)
            have h3 : (rv == d.capX) = true := beq_iff_eq.mpr (by wr_omega)
            rw [h1, h2, h3]; exact ⟨by wr_omega, rfl⟩
          sep_step
        · sep_step; sep_step; sep_step; sep_step
          have hinv' : RefGraftCopyDXMetaInv d (u + 1)
              (stCur.1.set u pv, stCur.2.1.set u lv, stCur.2.2.1.set u rv, stCur.2.2.2.set u blv) := by
            rw [RefGraftCopyDXMetaInv_def]; dsimp only [refGraftCopyDXMetaModel]
            rw [← hst_eq, hp_get, hl_get, hr_get, hbl_get]
            have h1 : (pv == d.capX) = false := beq_false_of_ne (by wr_omega)
            have h2 : (lv == d.capX) = false := beq_false_of_ne (by wr_omega)
            have h3 : (rv == d.capX) = false := beq_false_of_ne (by wr_omega)
            rw [h1, h2, h3]; exact ⟨by wr_omega, rfl⟩
          sep_step
  · rw [RefGraftCopyDXMetaInv_def] at hinv
    rcases hinv with ⟨hu_le, hst_eq⟩
    have hu_eq : u = d.mX := by wr_omega
    subst hu_eq; subst hst_eq
    sep_step -- return 0
  · rw [RefGraftCopyDXMetaInv_def]; exact ⟨Nat.zero_le _, rfl⟩

end RefGraftCopyDX

/-! ## Section 3: Top-Down BFS on `S` (`refGraftBfsS`) & `mapV` Cleanup -/

section RefGraftBfsS

/-- Pure model of marking `mapV[bagRow[j]] := val` whenever `mapV[bagRow[j]] == 0`. -/
def refGraftMarkBagTopModel (bagRow : List ℕ) (val : ℕ) : ℕ → List ℕ → List ℕ
  | 0, mapV => mapV
  | k + 1, mapV =>
    let mv := refGraftMarkBagTopModel bagRow val k mapV
    let v := bagRow.getD k 0
    if mv.getD v 0 == 0 then mv.set v val else mv

lemma refGraftMarkBagTopModel_length (bagRow : List ℕ) (val k : ℕ) (mapV : List ℕ) :
    (refGraftMarkBagTopModel bagRow val k mapV).length = mapV.length := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [refGraftMarkBagTopModel]; split_ifs <;> simp [ih]

/-- Marks `mapV[v] := val` for every `v ∈ bagRow[0..bl)` with `mapV[v] == 0`. -/
wram_def refGraftMarkBagTop (pBagRow, bl, val, pMapV) {
  j := 0
  while j < bl {
    v := mem[pBagRow + j]
    cur := mem[pMapV + v]
    if cur == 0 {
      mem[pMapV + v] := val
    } else {
      cur := cur
    }
    j := j + 1
  }
  return 0
}

def refGraftMarkBagTopSpec (ws : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (bl, val, bagRow, mapV0) args =>
    ⨆ (pBagRow : ℕ) (pMapV : ℕ),
      ⌜args = [pBagRow, bl, val, pMapV] ∧ bl ≤ bagRow.length ∧
        (∀ j < bl, bagRow.getD j 0 < mapV0.length) ∧
        bl + val + 16 < 2 ^ ws⌝ *
      Assn.list pBagRow bagRow * Assn.list pMapV mapV0
  post := fun (bl, val, bagRow, mapV0) args o =>
    ⨆ (pBagRow : ℕ) (pMapV : ℕ),
      ⌜args = [pBagRow, bl, val, pMapV] ∧ o = 0⌝ *
      Assn.list pBagRow bagRow * Assn.list pMapV (refGraftMarkBagTopModel bagRow val bl mapV0)

private irreducible_def RefGraftMarkBagTopInv (bl val : ℕ) (bagRow mapV0 : List ℕ)
    (j : ℕ) (mv : List ℕ) : Prop :=
  j ≤ bl ∧ mv = refGraftMarkBagTopModel bagRow val j mapV0

set_option maxHeartbeats 500000 in
theorem refGraftMarkBagTop_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftMarkBagTop) :
    Meets ws prog f ((refGraftMarkBagTopSpec ws).withCost fun (bl, _, _, _) _ => 55 * bl + 25) := by
  sep_enter ⟨bl, val, bagRow, mapV0⟩ with hbl hdom hws
  sep_words
  have hpB_end : 0 < bagRow.length → pBagRow + bagRow.length ≤ 2 ^ ws := fun h => hwords (List.ne_nil_of_length_pos h)
  have hpM_end : 0 < mapV0.length → pMapV + mapV0.length ≤ 2 ^ ws := fun h => hwords_2 (List.ne_nil_of_length_pos h)
  sep_step -- j := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pBagRow, bl, val, pMapV, st.1, st.2.2.1, st.2.2.2],
      RefGraftMarkBagTopInv bl val bagRow mapV0 st.1 st.2.1,
      55 * (bl - st.1) + 12,
      [Assn.list pBagRow bagRow, Assn.list pMapV st.2.1]⟩ : SInv))
    (fun st => bl - st.1)
    from (0, mapV0, 0, 0)
    with ⟨j, mvCur, v0, c0⟩
  · rw [RefGraftMarkBagTopInv_def] at hinv
    rcases hinv with ⟨hj_le, hmv_eq⟩
    have hj_lt : j < bl := by wr_omega
    have hmv_len : mvCur.length = mapV0.length := by rw [hmv_eq, refGraftMarkBagTopModel_length]
    wr_set vVal := bagRow[j]'(by wr_omega)
    have hv_get : bagRow.getD j 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hv_lt : vVal < mapV0.length := by rw [← hv_get]; exact hdom j hj_lt
    have hpB_j : pBagRow + j < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
    have hpM_v : pMapV + vVal < 2 ^ ws := by have := hpM_end (by wr_omega); wr_omega
    wr_set cVal := mvCur[vVal]'(by wr_omega)
    have hc_get : mvCur.getD vVal 0 = cVal := List.getD_eq_getElem _ _ (by wr_omega)
    sep_step -- v := mem[pBagRow + j]
    sep_step -- cur := mem[pMapV + v]
    sep_step -- if cur == 0
    · sep_step -- mem[pMapV + v] := val
      have hinv' : RefGraftMarkBagTopInv bl val bagRow mapV0 (j + 1) (mvCur.set vVal val) := by
        rw [RefGraftMarkBagTopInv_def]; dsimp only [refGraftMarkBagTopModel]
        rw [← hmv_eq, hv_get, hc_get, beq_iff_eq.mpr (by dsimp only [cVal, vVal]; wr_omega)]
        exact ⟨by wr_omega, rfl⟩
      sep_step -- j := j + 1
    · sep_step -- cur := cur
      have hinv' : RefGraftMarkBagTopInv bl val bagRow mapV0 (j + 1) mvCur := by
        rw [RefGraftMarkBagTopInv_def]; dsimp only [refGraftMarkBagTopModel]
        rw [← hmv_eq, hv_get, hc_get, beq_false_of_ne (by dsimp only [cVal, vVal]; wr_omega)]
        exact ⟨by wr_omega, rfl⟩
      sep_step -- j := j + 1
  · rw [RefGraftMarkBagTopInv_def] at hinv
    rcases hinv with ⟨hj_le, hmv_eq⟩
    have hj_eq : j = bl := by wr_omega
    subst hj_eq; subst hmv_eq
    sep_step -- return 0
  · rw [RefGraftMarkBagTopInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-- Pure model of clearing `mapV[bagRow[j]] := 0` for `j < k`. -/
def refGraftClearBagMapVModel (bagRow : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, mapV => mapV
  | k + 1, mapV => (refGraftClearBagMapVModel bagRow k mapV).set (bagRow.getD k 0) 0

lemma refGraftClearBagMapVModel_length (bagRow : List ℕ) (k : ℕ) (mapV : List ℕ) :
    (refGraftClearBagMapVModel bagRow k mapV).length = mapV.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [refGraftClearBagMapVModel, ih]

/-- Sets `mapV[v] := 0` for every `v ∈ bagRow[0..bl)`. -/
wram_def refGraftClearBagMapV (pBagRow, bl, pMapV) {
  j := 0
  while j < bl {
    v := mem[pBagRow + j]
    mem[pMapV + v] := 0
    j := j + 1
  }
  return 0
}

def refGraftClearBagMapVSpec (ws : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (bl, bagRow, mapV0) args =>
    ⨆ (pBagRow : ℕ) (pMapV : ℕ),
      ⌜args = [pBagRow, bl, pMapV] ∧ bl ≤ bagRow.length ∧
        (∀ j < bl, bagRow.getD j 0 < mapV0.length) ∧ bl + 16 < 2 ^ ws⌝ *
      Assn.list pBagRow bagRow * Assn.list pMapV mapV0
  post := fun (bl, bagRow, mapV0) args o =>
    ⨆ (pBagRow : ℕ) (pMapV : ℕ),
      ⌜args = [pBagRow, bl, pMapV] ∧ o = 0⌝ *
      Assn.list pBagRow bagRow * Assn.list pMapV (refGraftClearBagMapVModel bagRow bl mapV0)

private irreducible_def RefGraftClearBagInv (bl : ℕ) (bagRow mapV0 : List ℕ)
    (j : ℕ) (mv : List ℕ) : Prop :=
  j ≤ bl ∧ mv = refGraftClearBagMapVModel bagRow j mapV0

set_option maxHeartbeats 400000 in
theorem refGraftClearBagMapV_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftClearBagMapV) :
    Meets ws prog f ((refGraftClearBagMapVSpec ws).withCost fun (bl, _, _) _ => 35 * bl + 25) := by
  sep_enter ⟨bl, bagRow, mapV0⟩ with hbl hdom hws
  sep_words
  have hpB_end : 0 < bagRow.length → pBagRow + bagRow.length ≤ 2 ^ ws := fun h => hwords (List.ne_nil_of_length_pos h)
  have hpM_end : 0 < mapV0.length → pMapV + mapV0.length ≤ 2 ^ ws := fun h => hwords_2 (List.ne_nil_of_length_pos h)
  sep_step -- j := 0
  sep_while (fun st : ℕ × List ℕ × ℕ =>
    (⟨[pBagRow, bl, pMapV, st.1, st.2.2],
      RefGraftClearBagInv bl bagRow mapV0 st.1 st.2.1,
      35 * (bl - st.1) + 12,
      [Assn.list pBagRow bagRow, Assn.list pMapV st.2.1]⟩ : SInv))
    (fun st => bl - st.1)
    from (0, mapV0, 0)
    with ⟨j, mvCur, v0⟩
  · rw [RefGraftClearBagInv_def] at hinv
    rcases hinv with ⟨hj_le, hmv_eq⟩
    have hj_lt : j < bl := by wr_omega
    have hmv_len : mvCur.length = mapV0.length := by rw [hmv_eq, refGraftClearBagMapVModel_length]
    wr_set vVal := bagRow[j]'(by wr_omega)
    have hv_get : bagRow.getD j 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hv_lt : vVal < mapV0.length := by rw [← hv_get]; exact hdom j hj_lt
    have hpB_j : pBagRow + j < 2 ^ ws := by have := hpB_end (by wr_omega); wr_omega
    have hpM_v : pMapV + vVal < 2 ^ ws := by have := hpM_end (by wr_omega); wr_omega
    sep_step -- v := mem[pBagRow + j]
    sep_step -- mem[pMapV + v] := 0
    have hinv' : RefGraftClearBagInv bl bagRow mapV0 (j + 1) (mvCur.set vVal 0) := by
      rw [RefGraftClearBagInv_def]; dsimp only [refGraftClearBagMapVModel]
      rw [← hmv_eq, hv_get]; exact ⟨by wr_omega, rfl⟩
    sep_step -- j := j + 1
  · rw [RefGraftClearBagInv_def] at hinv
    rcases hinv with ⟨hj_le, hmv_eq⟩
    have hj_eq : j = bl := by wr_omega
    subst hj_eq; subst hmv_eq
    sep_step -- return 0
  · rw [RefGraftClearBagInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-- Pure model of clearing `mapV` across all `r < k` bags of `S`. -/
def refGraftClearMapVSModel (B : ℕ) (xBL xBag : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, mv => mv
  | k + 1, mv =>
    let mv' := refGraftClearMapVSModel B xBL xBag k mv
    refGraftClearBagMapVModel (flatRow xBag B k) (xBL.getD k 0) mv'

lemma refGraftClearMapVSModel_length (B : ℕ) (xBL xBag : List ℕ) (k : ℕ) (mv : List ℕ) :
    (refGraftClearMapVSModel B xBL xBag k mv).length = mv.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [refGraftClearMapVSModel, refGraftClearBagMapVModel_length, ih]

/-- Restores `mapV[v] := 0` across all nodes `r = 0 .. ms - 1` of `S`. -/
wram_def refGraftClearMapVS (clearBagP : ℕ) (ms, B, pXBL, pXBag, pMapV) {
  r := 0
  while r < ms {
    bl := mem[pXBL + r]
    rOff := r * B
    _u := clearBagP(pXBag + rOff, bl, pMapV)
    r := r + 1
  }
  return 0
}

structure RefGraftClearMapVSIn where
  ms : ℕ
  B : ℕ
  capX : ℕ
  xBL : List ℕ
  xBag : List ℕ
  mapV0 : List ℕ

def refGraftClearMapVSSpec (ws : ℕ) : Spec RefGraftClearMapVSIn where
  pre := fun d args =>
    ⨆ (pXBL : ℕ) (pXBag : ℕ) (pMapV : ℕ),
      ⌜args = [d.ms, d.B, pXBL, pXBag, pMapV] ∧
        d.ms ≤ d.capX ∧ d.xBL.length = d.capX ∧ d.xBag.length = d.capX * d.B ∧
        (∀ r < d.ms, d.xBL.getD r 0 ≤ d.B ∧
          ∀ j < d.xBL.getD r 0, (flatRow d.xBag d.B r).getD j 0 < d.mapV0.length) ∧
        d.capX * d.B + d.ms + d.B + 32 < 2 ^ ws⌝ *
      Assn.list pXBL d.xBL * Assn.list pXBag d.xBag * Assn.list pMapV d.mapV0
  post := fun d args o =>
    ⨆ (pXBL : ℕ) (pXBag : ℕ) (pMapV : ℕ),
      ⌜args = [d.ms, d.B, pXBL, pXBag, pMapV] ∧ o = 0⌝ *
      Assn.list pXBL d.xBL * Assn.list pXBag d.xBag *
      Assn.list pMapV (refGraftClearMapVSModel d.B d.xBL d.xBag d.ms d.mapV0)

private irreducible_def RefGraftClearMapVSInv (d : RefGraftClearMapVSIn)
    (r : ℕ) (mv : List ℕ) : Prop :=
  r ≤ d.ms ∧ mv = refGraftClearMapVSModel d.B d.xBL d.xBag r d.mapV0

set_option maxHeartbeats 600000 in
theorem refGraftClearMapVS_meets {ws : ℕ} {prog : Program} {f clearBagP : ℕ}
    (hp : prog.procs[f]? = some (refGraftClearMapVS clearBagP))
    (hclr : Meets ws prog clearBagP ((refGraftClearBagMapVSpec ws).withCost fun (bl, _, _) _ => 35 * bl + 25)) :
    Meets ws prog f ((refGraftClearMapVSSpec ws).withCost fun d _ => d.ms * (35 * d.B + 65) + 30) := by
  sep_enter d with hms hxbl hxbf hdom hws
  sep_words
  have hpBL_end : 0 < d.xBL.length → pXBL + d.xBL.length ≤ 2 ^ ws := fun h => hwords (List.ne_nil_of_length_pos h)
  have hpBag_end : 0 < d.xBag.length → pXBag + d.xBag.length ≤ 2 ^ ws := fun h => hwords_2 (List.ne_nil_of_length_pos h)
  sep_step -- r := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.ms, d.B, pXBL, pXBag, pMapV, st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      RefGraftClearMapVSInv d st.1 st.2.1,
      (d.ms - st.1) * (35 * d.B + 65) + 12,
      [Assn.list pXBL d.xBL, Assn.list pXBag d.xBag, Assn.list pMapV st.2.1]⟩ : SInv))
    (fun st => d.ms - st.1)
    from (0, d.mapV0, 0, 0, 0)
    with ⟨r, mvCur, bl0, ro0, u0⟩
  · rw [RefGraftClearMapVSInv_def] at hinv
    rcases hinv with ⟨hr_le, hmv_eq⟩
    have hr_lt : r < d.ms := by wr_omega
    have hr_cap : r < d.capX := by wr_omega
    obtain ⟨hbl_le, hdom_r⟩ := hdom r hr_lt
    have hmv_len : mvCur.length = d.mapV0.length := by rw [hmv_eq, refGraftClearMapVSModel_length]
    wr_set blVal := d.xBL[r]'(by wr_omega)
    have hbl_get : d.xBL.getD r 0 = blVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hbl_get] at hbl_le hdom_r
    have hpBL_r : pXBL + r < 2 ^ ws := by have := hpBL_end (by wr_omega); wr_omega
    have hrOff_ws : r * d.B < 2 ^ ws := by have := Nat.mul_le_mul_right d.B (le_of_lt hr_cap); wr_omega
    have hrOff_lt : pXBag + r * d.B < 2 ^ ws := by
      by_cases hB0 : d.B = 0
      · rw [hB0]; simp; assumption
      · have := hpBag_end (by rw [hxbf]; exact Nat.mul_pos (by wr_omega) (by wr_omega))
        have h1 : (r + 1) * d.B ≤ d.capX * d.B := Nat.mul_le_mul_right d.B hr_cap
        have h2 : r * d.B + d.B = (r + 1) * d.B := by ring
        wr_omega
    have hrow_len : (flatRow d.xBag d.B r).length = d.B := flatRow_length hxbf hr_cap
    sep_step -- bl := mem[pXBL + r]
    sep_step -- rOff := r * B
    sep_apply (assn_flat_split_row pXBag hxbf hr_cap)
    sep_step from ((blVal, flatRow d.xBag d.B r, mvCur))
    sep_apply (assn_flat_split_row pXBag hxbf hr_cap).symm
    have hinv' : RefGraftClearMapVSInv d (r + 1) (refGraftClearBagMapVModel (flatRow d.xBag d.B r) blVal mvCur) := by
      rw [RefGraftClearMapVSInv_def]; dsimp only [refGraftClearMapVSModel]
      rw [← hmv_eq, hbl_get]; exact ⟨by wr_omega, rfl⟩
    sep_step -- r := r + 1
    · intro j hj; rw [hmv_len]; exact hdom_r j hj
  · rw [RefGraftClearMapVSInv_def] at hinv
    rcases hinv with ⟨hr_le, hmv_eq⟩
    have hr_eq : r = d.ms := by wr_omega
    subst hr_eq; subst hmv_eq
    sep_step -- return 0
  · rw [RefGraftClearMapVSInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-- Pure BFS step model on `S` (`0..ms-1`, children `xLeft[ms+r], xRight[ms+r]`).
State is `(tail, queue, depS, mapV)`. -/
def refGraftBfsSStepModel (ms B capX : ℕ) (xLeft xRight xBL xBag : List ℕ)
    (head : ℕ) (st : ℕ × List ℕ × List ℕ × List ℕ) : ℕ × List ℕ × List ℕ × List ℕ :=
  let (tail, q, depS, mapV) := st
  let r := q.getD head 0
  let bl := xBL.getD r 0
  let mapV1 := refGraftMarkBagTopModel (flatRow xBag B r) (r + 1) bl mapV
  let dR := depS.getD r 0
  let c1 := xLeft.getD (ms + r) capX
  let (tail1, q1, depS1) :=
    if c1 < capX then (tail + 1, q.set tail c1, depS.set c1 (dR + 1)) else (tail, q, depS)
  let c2 := xRight.getD (ms + r) capX
  let (tail2, q2, depS2) :=
    if c2 < capX then (tail1 + 1, q1.set tail1 c2, depS1.set c2 (dR + 1)) else (tail1, q1, depS1)
  (tail2, q2, depS2, mapV1)

def refGraftBfsSModel (ms B capX : ℕ) (xLeft xRight xBL xBag : List ℕ) :
    ℕ → ℕ × List ℕ × List ℕ × List ℕ → ℕ × List ℕ × List ℕ × List ℕ
  | 0, st => st
  | k + 1, st =>
    refGraftBfsSStepModel ms B capX xLeft xRight xBL xBag k
      (refGraftBfsSModel ms B capX xLeft xRight xBL xBag k st)

lemma refGraftBfsSStepModel_lengths (ms B capX : ℕ) (xLeft xRight xBL xBag : List ℕ)
    (head : ℕ) (st : ℕ × List ℕ × List ℕ × List ℕ) :
    let res := refGraftBfsSStepModel ms B capX xLeft xRight xBL xBag head st
    res.2.1.length = st.2.1.length ∧ res.2.2.1.length = st.2.2.1.length ∧
    res.2.2.2.length = st.2.2.2.length := by
  dsimp only [refGraftBfsSStepModel]
  refine ⟨?_, ?_, refGraftMarkBagTopModel_length ..⟩
  · split_ifs <;> simp
  · split_ifs <;> simp

lemma refGraftBfsSModel_lengths (ms B capX : ℕ) (xLeft xRight xBL xBag : List ℕ)
    (k : ℕ) (st : ℕ × List ℕ × List ℕ × List ℕ) :
    let res := refGraftBfsSModel ms B capX xLeft xRight xBL xBag k st
    res.2.1.length = st.2.1.length ∧ res.2.2.1.length = st.2.2.1.length ∧
    res.2.2.2.length = st.2.2.2.length := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    have h := refGraftBfsSStepModel_lengths ms B capX xLeft xRight xBL xBag k
      (refGraftBfsSModel ms B capX xLeft xRight xBL xBag k st)
    exact ⟨h.1.trans ih.1, h.2.1.trans ih.2.1, h.2.2.trans ih.2.2⟩

/-- Top-down BFS on `S` (`0..ms-1`) computing `depS[r]` and `mapV[v] := top_S(v) + 1`. -/
wram_def refGraftBfsS (markTopP : ℕ)
    (ms, rootX, B, capX, pXLeft, pXRight, pXBL, pXBag, pQueue, pDepS, pMapV) {
  mem[pQueue + 0] := rootX
  mem[pDepS + rootX] := 0
  head := 0
  tail := 1
  while head < tail {
    r := mem[pQueue + head]
    head := head + 1
    bl := mem[pXBL + r]
    rOff := r * B
    _u := markTopP(pXBag + rOff, bl, r + 1, pMapV)
    dR := mem[pDepS + r]
    c1 := mem[pXLeft + (ms + r)]
    if c1 < capX {
      mem[pDepS + c1] := dR + 1
      mem[pQueue + tail] := c1
      tail := tail + 1
    } else {
      tail := tail
    }
    c2 := mem[pXRight + (ms + r)]
    if c2 < capX {
      mem[pDepS + c2] := dR + 1
      mem[pQueue + tail] := c2
      tail := tail + 1
    } else {
      tail := tail
    }
  }
  return tail
}

structure RefGraftBfsSIn where
  ms : ℕ
  rootX : ℕ
  B : ℕ
  capX : ℕ
  xLeft : List ℕ
  xRight : List ℕ
  xBL : List ℕ
  xBag : List ℕ
  queue0 : List ℕ
  depS0 : List ℕ
  mapV0 : List ℕ

/-- Validity predicate for `refGraftBfsS` (ensuring BFS visits `ms` nodes cleanly). -/
irreducible_def RefGraftBfsSValid (d : RefGraftBfsSIn) : Prop :=
  let st0 := (1, d.queue0.set 0 d.rootX, d.depS0.set d.rootX 0, d.mapV0)
  0 < d.ms ∧ d.rootX < d.ms ∧ 2 * d.ms ≤ d.capX ∧
  d.xLeft.length = d.capX ∧ d.xRight.length = d.capX ∧
  d.xBL.length = d.capX ∧ d.xBag.length = d.capX * d.B ∧
  d.queue0.length = d.ms ∧ d.depS0.length = d.ms ∧
  (∀ k < d.ms,
    let st := refGraftBfsSModel d.ms d.B d.capX d.xLeft d.xRight d.xBL d.xBag k st0
    let r := st.2.1.getD k 0
    let c1 := d.xLeft.getD (d.ms + r) d.capX
    let c2 := d.xRight.getD (d.ms + r) d.capX
    k < st.1 ∧ st.1 ≤ d.ms ∧ r < d.ms ∧
    d.xBL.getD r 0 ≤ d.B ∧
    (∀ j < d.xBL.getD r 0, (flatRow d.xBag d.B r).getD j 0 < d.mapV0.length) ∧
    st.2.2.1.getD r 0 < d.ms ∧
    (c1 < d.capX → c1 < d.ms ∧ st.1 < d.ms) ∧
    (c2 < d.capX → c2 < d.ms ∧ (if c1 < d.capX then st.1 + 1 else st.1) < d.ms)) ∧
  (refGraftBfsSModel d.ms d.B d.capX d.xLeft d.xRight d.xBL d.xBag d.ms st0).1 = d.ms

def refGraftBfsSSpec (ws : ℕ) : Spec RefGraftBfsSIn where
  pre := fun d args =>
    ⨆ (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ) (pQueue : ℕ) (pDepS : ℕ) (pMapV : ℕ),
      ⌜args = [d.ms, d.rootX, d.B, d.capX, pXLeft, pXRight, pXBL, pXBag, pQueue, pDepS, pMapV] ∧
        RefGraftBfsSValid d ∧
        d.capX * d.B + d.capX + 2 * d.ms + d.B + 64 < 2 ^ ws⌝ *
      Assn.list pXLeft d.xLeft * Assn.list pXRight d.xRight * Assn.list pXBL d.xBL *
      Assn.list pXBag d.xBag * Assn.list pQueue d.queue0 * Assn.list pDepS d.depS0 *
      Assn.list pMapV d.mapV0
  post := fun d args o =>
    ⨆ (pXLeft : ℕ) (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ) (pQueue : ℕ) (pDepS : ℕ) (pMapV : ℕ),
      let st0 := (1, d.queue0.set 0 d.rootX, d.depS0.set d.rootX 0, d.mapV0)
      let res := refGraftBfsSModel d.ms d.B d.capX d.xLeft d.xRight d.xBL d.xBag d.ms st0
      ⌜args = [d.ms, d.rootX, d.B, d.capX, pXLeft, pXRight, pXBL, pXBag, pQueue, pDepS, pMapV] ∧
        o = res.1⌝ *
      Assn.list pXLeft d.xLeft * Assn.list pXRight d.xRight * Assn.list pXBL d.xBL *
      Assn.list pXBag d.xBag * Assn.list pQueue res.2.1 * Assn.list pDepS res.2.2.1 *
      Assn.list pMapV res.2.2.2

private irreducible_def RefGraftBfsSInv (d : RefGraftBfsSIn)
    (head tail : ℕ) (q depS mv : List ℕ) : Prop :=
  let st0 := (1, d.queue0.set 0 d.rootX, d.depS0.set d.rootX 0, d.mapV0)
  let res := refGraftBfsSModel d.ms d.B d.capX d.xLeft d.xRight d.xBL d.xBag head st0
  head ≤ d.ms ∧ tail = res.1 ∧ q = res.2.1 ∧ depS = res.2.2.1 ∧ mv = res.2.2.2

set_option maxHeartbeats 1200000 in
theorem refGraftBfsS_meets {ws : ℕ} {prog : Program} {f markTopP : ℕ}
    (hp : prog.procs[f]? = some (refGraftBfsS markTopP))
    (hmark : Meets ws prog markTopP ((refGraftMarkBagTopSpec ws).withCost fun (bl, _, _, _) _ => 55 * bl + 25)) :
    Meets ws prog f ((refGraftBfsSSpec ws).withCost fun d _ => d.ms * (55 * d.B + 145) + 45) := by
  sep_enter d with hvalid hws
  sep_words
  rw [RefGraftBfsSValid_def] at hvalid
  rcases hvalid with ⟨hms_pos, hroot_lt, h2ms, hxlL, hxrL, hxblL, hxbfL, hqL, hdL, hsteps, hfin⟩
  have hpXL : pXLeft + d.xLeft.length ≤ 2 ^ ws := hwords (List.ne_nil_of_length_pos (by wr_omega))
  have hpXR : pXRight + d.xRight.length ≤ 2 ^ ws := hwords_2 (List.ne_nil_of_length_pos (by wr_omega))
  have hpXBL : pXBL + d.xBL.length ≤ 2 ^ ws := hwords_3 (List.ne_nil_of_length_pos (by wr_omega))
  have hpXBag : 0 < d.xBag.length → pXBag + d.xBag.length ≤ 2 ^ ws := fun h => hwords_4 (List.ne_nil_of_length_pos h)
  have hpQ : pQueue + d.queue0.length ≤ 2 ^ ws := hwords_5 (List.ne_nil_of_length_pos (by wr_omega))
  have hpD : pDepS + d.depS0.length ≤ 2 ^ ws := hwords_6 (List.ne_nil_of_length_pos (by wr_omega))
  have hpD_root : pDepS + d.rootX < 2 ^ ws := by wr_omega
  sep_step -- mem[pQueue + 0] := rootX
  sep_step -- mem[pDepS + rootX] := 0
  sep_step -- head := 0
  sep_step -- tail := 1
  sep_while (fun st : ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.ms, d.rootX, d.B, d.capX, pXLeft, pXRight, pXBL, pXBag, pQueue, pDepS, pMapV,
       st.1, st.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1,
       st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.2],
      RefGraftBfsSInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1,
      (d.ms - st.1) * (55 * d.B + 145) + 12,
      [Assn.list pXLeft d.xLeft, Assn.list pXRight d.xRight, Assn.list pXBL d.xBL,
       Assn.list pXBag d.xBag, Assn.list pQueue st.2.2.1, Assn.list pDepS st.2.2.2.1,
       Assn.list pMapV st.2.2.2.2.1]⟩ : SInv))
    (fun st => d.ms - st.1)
    from (0, 1, d.queue0.set 0 d.rootX, d.depS0.set d.rootX 0, d.mapV0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨head, tail, qCur, depCur, mvCur, r0, bl0, ro0, u0, d0, c10, c20⟩
  · rw [RefGraftBfsSInv_def] at hinv
    rcases hinv with ⟨hh_le, ht_eq, hq_eq, hd_eq, hmv_eq⟩
    have hh_lt : head < d.ms := by
      by_contra hge
      have hheq : head = d.ms := by wr_omega
      subst hheq; rw [hfin] at ht_eq; wr_omega
    have hst_k := hsteps head hh_lt
    dsimp only at hst_k
    rw [← ht_eq, ← hq_eq, ← hd_eq] at hst_k
    rcases hst_k with ⟨_, ht_le, hr_lt, hbl_le, hdom_r, hdR_lt, hc1_ok, hc2_ok⟩
    have hlens := refGraftBfsSModel_lengths d.ms d.B d.capX d.xLeft d.xRight d.xBL d.xBag head
      (1, d.queue0.set 0 d.rootX, d.depS0.set d.rootX 0, d.mapV0)
    dsimp only at hlens
    rw [← hq_eq, ← hd_eq, ← hmv_eq] at hlens
    have hq_len : qCur.length = d.ms := by rw [hlens.1, List.length_set, hqL]
    have hd_len : depCur.length = d.ms := by rw [hlens.2.1, List.length_set, hdL]
    have hmv_len : mvCur.length = d.mapV0.length := hlens.2.2
    wr_set rVal := qCur[head]'(by wr_omega)
    have hr_get : qCur.getD head 0 = rVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hr_get] at hr_lt hbl_le hdom_r hdR_lt hc1_ok hc2_ok
    have hr_cap : rVal < d.capX := by wr_omega
    wr_set blVal := d.xBL[rVal]'(by wr_omega)
    have hbl_get : d.xBL.getD rVal 0 = blVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hbl_get] at hbl_le hdom_r
    wr_set dRVal := depCur[rVal]'(by wr_omega)
    have hdR_get : depCur.getD rVal 0 = dRVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hdR_get] at hdR_lt
    wr_set c1Val := d.xLeft[d.ms + rVal]'(by wr_omega)
    wr_set c2Val := d.xRight[d.ms + rVal]'(by wr_omega)
    have hc1_get : d.xLeft.getD (d.ms + rVal) d.capX = c1Val := List.getD_eq_getElem _ _ (by wr_omega)
    have hc2_get : d.xRight.getD (d.ms + rVal) d.capX = c2Val := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hc1_get] at hc1_ok hc2_ok
    rw [hc2_get] at hc2_ok
    have hpQ_h : pQueue + head < 2 ^ ws := by wr_omega
    have hpBL_r : pXBL + rVal < 2 ^ ws := by wr_omega
    have hpD_r : pDepS + rVal < 2 ^ ws := by wr_omega
    have hpXL_r : pXLeft + (d.ms + rVal) < 2 ^ ws := by wr_omega
    have hpXR_r : pXRight + (d.ms + rVal) < 2 ^ ws := by wr_omega
    have hrOff_ws : rVal * d.B < 2 ^ ws := by have := Nat.mul_le_mul_right d.B (le_of_lt hr_cap); wr_omega
    have hrOff_lt : pXBag + rVal * d.B < 2 ^ ws := by
      by_cases hB0 : d.B = 0
      · rw [hB0]; simp; assumption
      · have := hpXBag (by rw [hxbfL]; exact Nat.mul_pos (by wr_omega) (by wr_omega))
        have h1 : (rVal + 1) * d.B ≤ d.capX * d.B := Nat.mul_le_mul_right d.B hr_cap
        have h2 : rVal * d.B + d.B = (rVal + 1) * d.B := by ring
        wr_omega
    have hrow_len : (flatRow d.xBag d.B rVal).length = d.B := flatRow_length hxbfL hr_cap
    sep_step -- r := mem[pQueue + head]
    sep_step -- head := head + 1
    sep_step -- bl := mem[pXBL + r]
    sep_step -- rOff := r * B
    have hro1 : rOff = rVal * d.B := hrOff; subst hro1
    sep_apply (assn_flat_split_row pXBag hxbfL hr_cap)
    sep_step from ((blVal, rVal + 1, flatRow d.xBag d.B rVal, mvCur))
    sep_apply (assn_flat_split_row pXBag hxbfL hr_cap).symm
    sep_step -- dR := mem[pDepS + r]
    have hdR_eq : dR = dRVal := by dsimp only [dRVal, rVal]; wr_omega
    subst hdR_eq
    sep_step -- c1 := mem[pXLeft + (ms + r)]
    have hc1_eq : c1 = c1Val := by dsimp only [c1Val, rVal]; wr_omega
    subst hc1_eq
    sep_step -- if c1 < capX
    · -- c1 < capX
      have hc1_lt : c1Val < d.capX := by wr_omega
      obtain ⟨hc1_ms, ht_lt⟩ := hc1_ok hc1_lt
      have hpD_c1 : pDepS + c1Val < 2 ^ ws := by wr_omega
      have hpQ_t : pQueue + tail < 2 ^ ws := by wr_omega
      sep_step -- seq_assoc
      sep_step -- mem[pDepS + c1] := dR + 1
      sep_step -- seq_assoc
      sep_step -- mem[pQueue + tail] := c1
      sep_step -- tail := tail + 1
      sep_step -- c2 := mem[pXRight + (ms + r)]
      have hc2_eq : c2 = c2Val := by dsimp only [c2Val, rVal]; wr_omega
      subst hc2_eq
      sep_step -- if c2 < capX
      · have hc2_lt : c2Val < d.capX := by wr_omega
        obtain ⟨hc2_ms, ht1_lt⟩ := hc2_ok hc2_lt
        rw [ite_eq_left_iff.mpr fun h => absurd hc1_lt h] at ht1_lt
        have hpD_c2 : pDepS + c2Val < 2 ^ ws := by wr_omega
        have hpQ_t1 : pQueue + (tail + 1) < 2 ^ ws := by wr_omega
        sep_step -- mem[pDepS + c2] := dR + 1
        sep_step -- mem[pQueue + tail] := c2
        have hinv' : RefGraftBfsSInv d (head + 1) (tail + 1 + 1)
            ((qCur.set tail c1Val).set (tail + 1) c2Val)
            ((depCur.set c1Val (dRVal + 1)).set c2Val (dRVal + 1))
            (refGraftMarkBagTopModel (flatRow d.xBag d.B rVal) (rVal + 1) blVal mvCur) := by
          rw [RefGraftBfsSInv_def]; dsimp only [refGraftBfsSModel, refGraftBfsSStepModel]
          rw [← ht_eq, ← hq_eq, ← hd_eq, ← hmv_eq, hr_get, hbl_get, hdR_get, hc1_get, hc2_get]
          rw [ite_eq_left_iff.mpr fun h => absurd hc1_lt h,
            ite_eq_left_iff.mpr fun h => absurd hc2_lt h]
          exact ⟨by wr_omega, rfl, rfl, rfl, rfl⟩
        sep_step -- tail := tail + 1
      · have hc2_ge : ¬ c2Val < d.capX := by wr_omega
        have hinv' : RefGraftBfsSInv d (head + 1) (tail + 1)
            (qCur.set tail c1Val) (depCur.set c1Val (dRVal + 1))
            (refGraftMarkBagTopModel (flatRow d.xBag d.B rVal) (rVal + 1) blVal mvCur) := by
          rw [RefGraftBfsSInv_def]; dsimp only [refGraftBfsSModel, refGraftBfsSStepModel]
          rw [← ht_eq, ← hq_eq, ← hd_eq, ← hmv_eq, hr_get, hbl_get, hdR_get, hc1_get, hc2_get]
          rw [ite_eq_left_iff.mpr fun h => absurd hc1_lt h,
            ite_eq_right_iff.mpr fun h => absurd h hc2_ge]
          exact ⟨by wr_omega, rfl, rfl, rfl, rfl⟩
        sep_step -- tail := tail
    · -- ¬ (c1 < capX)
      have hc1_ge : ¬ c1Val < d.capX := by wr_omega
      sep_step -- tail := tail
      sep_step -- c2 := mem[pXRight + (ms + r)]
      have hc2_eq : c2 = c2Val := by dsimp only [c2Val, rVal]; wr_omega
      subst hc2_eq
      sep_step -- if c2 < capX
      · have hc2_lt : c2Val < d.capX := by wr_omega
        obtain ⟨hc2_ms, ht1_lt⟩ := hc2_ok hc2_lt
        rw [ite_eq_right_iff.mpr fun h => absurd h hc1_ge] at ht1_lt
        have hpD_c2 : pDepS + c2Val < 2 ^ ws := by wr_omega
        have hpQ_t : pQueue + tail < 2 ^ ws := by wr_omega
        sep_step -- mem[pDepS + c2] := dR + 1
        sep_step -- mem[pQueue + tail] := c2
        have hinv' : RefGraftBfsSInv d (head + 1) (tail + 1)
            (qCur.set tail c2Val) (depCur.set c2Val (dRVal + 1))
            (refGraftMarkBagTopModel (flatRow d.xBag d.B rVal) (rVal + 1) blVal mvCur) := by
          rw [RefGraftBfsSInv_def]; dsimp only [refGraftBfsSModel, refGraftBfsSStepModel]
          rw [← ht_eq, ← hq_eq, ← hd_eq, ← hmv_eq, hr_get, hbl_get, hdR_get, hc1_get, hc2_get]
          rw [ite_eq_right_iff.mpr fun h => absurd h hc1_ge,
            ite_eq_left_iff.mpr fun h => absurd hc2_lt h]
          exact ⟨by wr_omega, rfl, rfl, rfl, rfl⟩
        sep_step -- tail := tail + 1
      · have hc2_ge : ¬ c2Val < d.capX := by wr_omega
        have hinv' : RefGraftBfsSInv d (head + 1) tail qCur depCur
            (refGraftMarkBagTopModel (flatRow d.xBag d.B rVal) (rVal + 1) blVal mvCur) := by
          rw [RefGraftBfsSInv_def]; dsimp only [refGraftBfsSModel, refGraftBfsSStepModel]
          rw [← ht_eq, ← hq_eq, ← hd_eq, ← hmv_eq, hr_get, hbl_get, hdR_get, hc1_get, hc2_get]
          rw [ite_eq_right_iff.mpr fun h => absurd h hc1_ge,
            ite_eq_right_iff.mpr fun h => absurd h hc2_ge]
          exact ⟨by wr_omega, rfl, rfl, rfl, rfl⟩
        sep_step -- tail := tail
    · intro j hj; rw [hmv_len]; exact hdom_r j hj
  · rw [RefGraftBfsSInv_def] at hinv
    rcases hinv with ⟨hh_le, ht_eq, hq_eq, hd_eq, hmv_eq⟩
    have hh_eq : head = d.ms := by
      by_contra hne
      have hlt : head < d.ms := by wr_omega
      have hst_k := hsteps head hlt
      dsimp only at hst_k
      rw [← ht_eq] at hst_k; wr_omega
    subst hh_eq; subst ht_eq; subst hq_eq; subst hd_eq; subst hmv_eq
    sep_step -- return tail
  · rw [RefGraftBfsSInv_def]; exact ⟨Nat.zero_le _, rfl, rfl, rfl, rfl⟩

end RefGraftBfsS

/-! ## Section 4: Deepest Top Node & Target Leaf Search (`refGraftFindLeavesLoop`) -/

section RefGraftFindLeaves

/-- Pure model of `refGraftDeepestTopWram`: finds the deepest `top_S(v)` across `ifaceRow[0..k)`
starting from `(rootX, 0)`. -/
def refGraftDeepestTopModel (ifaceRow mapV depS : List ℕ) (rootX : ℕ) : ℕ → ℕ × ℕ
  | 0 => (rootX, 0)
  | k + 1 =>
    let (bestR, bestD) := refGraftDeepestTopModel ifaceRow mapV depS rootX k
    let v := ifaceRow.getD k 0
    let r := mapV.getD v 0 - 1
    let dR := depS.getD r 0
    if bestD < dR then (r, dR) else (bestR, bestD)

/-- Returns the deepest `top_S(v)` over `v ∈ pIfaceRow[0..iLen)` (`rootX` if `iLen == 0`). -/
wram_def refGraftDeepestTopWram (pIfaceRow, iLen, rootX, pMapV, pDepS) {
  bestR := rootX
  bestD := 0
  j := 0
  while j < iLen {
    v := mem[pIfaceRow + j]
    r := mem[pMapV + v] - 1
    dR := mem[pDepS + r]
    if bestD < dR {
      bestR := r
      bestD := dR
    } else {
      bestR := bestR
    }
    j := j + 1
  }
  return bestR
}

def refGraftDeepestTopSpec (ws : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (iLen, rootX, ifaceRow, mapV, depS) args =>
    ⨆ (pIfaceRow : ℕ) (pMapV : ℕ) (pDepS : ℕ),
      ⌜args = [pIfaceRow, iLen, rootX, pMapV, pDepS] ∧
        iLen ≤ ifaceRow.length ∧
        (∀ j < iLen,
          let v := ifaceRow.getD j 0
          v < mapV.length ∧ 1 ≤ mapV.getD v 0 ∧ mapV.getD v 0 - 1 < depS.length) ∧
        iLen + 32 < 2 ^ ws⌝ *
      Assn.list pIfaceRow ifaceRow * Assn.list pMapV mapV * Assn.list pDepS depS
  post := fun (iLen, rootX, ifaceRow, mapV, depS) args o =>
    ⨆ (pIfaceRow : ℕ) (pMapV : ℕ) (pDepS : ℕ),
      ⌜args = [pIfaceRow, iLen, rootX, pMapV, pDepS] ∧
        o = (refGraftDeepestTopModel ifaceRow mapV depS rootX iLen).1⌝ *
      Assn.list pIfaceRow ifaceRow * Assn.list pMapV mapV * Assn.list pDepS depS

private irreducible_def RefGraftDeepestTopInv (iLen rootX : ℕ) (ifaceRow mapV depS : List ℕ)
    (j bestR bestD : ℕ) : Prop :=
  let res := refGraftDeepestTopModel ifaceRow mapV depS rootX j
  j ≤ iLen ∧ bestR = res.1 ∧ bestD = res.2

set_option maxHeartbeats 500000 in
theorem refGraftDeepestTop_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refGraftDeepestTopWram) :
    Meets ws prog f ((refGraftDeepestTopSpec ws).withCost fun (iLen, _, _, _, _) _ => 65 * iLen + 30) := by
  sep_enter ⟨iLen, rootX, ifaceRow, mapV, depS⟩ with hil hdom hws
  sep_words
  have hpI_end : 0 < ifaceRow.length → pIfaceRow + ifaceRow.length ≤ 2 ^ ws := fun h => hwords (List.ne_nil_of_length_pos h)
  have hpM_end : 0 < mapV.length → pMapV + mapV.length ≤ 2 ^ ws := fun h => hwords_2 (List.ne_nil_of_length_pos h)
  have hpD_end : 0 < depS.length → pDepS + depS.length ≤ 2 ^ ws := fun h => hwords_3 (List.ne_nil_of_length_pos h)
  sep_step -- bestR := rootX
  sep_step -- bestD := 0
  sep_step -- j := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pIfaceRow, iLen, rootX, pMapV, pDepS, st.2.1, st.2.2.1, st.1,
       st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      RefGraftDeepestTopInv iLen rootX ifaceRow mapV depS st.1 st.2.1 st.2.2.1,
      65 * (iLen - st.1) + 12,
      [Assn.list pIfaceRow ifaceRow, Assn.list pMapV mapV, Assn.list pDepS depS]⟩ : SInv))
    (fun st => iLen - st.1)
    from (0, rootX, 0, 0, 0, 0)
    with ⟨j, bestR, bestD, v0, r0, d0⟩
  · rw [RefGraftDeepestTopInv_def] at hinv
    rcases hinv with ⟨hj_le, hbR_eq, hbD_eq⟩
    have hj_lt : j < iLen := by wr_omega
    obtain ⟨hv_lt, hmv_pos, hr_lt⟩ := hdom j hj_lt
    wr_set vVal := ifaceRow[j]'(by wr_omega)
    have hv_get : ifaceRow.getD j 0 = vVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hv_get] at hv_lt hmv_pos hr_lt
    wr_set mvVal := mapV[vVal]'(by wr_omega)
    have hmv_get : mapV.getD vVal 0 = mvVal := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hmv_get] at hmv_pos hr_lt
    wr_set rVal := mvVal - 1
    wr_set dRVal := depS[rVal]'(by wr_omega)
    have hdR_get : depS.getD rVal 0 = dRVal := List.getD_eq_getElem _ _ (by wr_omega)
    have hpI_j : pIfaceRow + j < 2 ^ ws := by have := hpI_end (by wr_omega); wr_omega
    have hpM_v : pMapV + vVal < 2 ^ ws := by have := hpM_end (by wr_omega); wr_omega
    have hpD_r : pDepS + rVal < 2 ^ ws := by have := hpD_end (by wr_omega); wr_omega
    sep_step -- v := mem[pIfaceRow + j]
    sep_step -- r := mem[pMapV + v] - 1
    have hr1 : r = rVal := hr; subst hr1
    sep_step -- dR := mem[pDepS + r]
    sep_step -- if bestD < dR
    · have hlt : bestD < dRVal := by dsimp only [dRVal]; wr_omega
      sep_step -- seq_assoc
      sep_step -- bestR := r
      sep_step -- bestD := dR
      have hinv' : RefGraftDeepestTopInv iLen rootX ifaceRow mapV depS (j + 1) rVal dRVal := by
        rw [RefGraftDeepestTopInv_def]; dsimp only [refGraftDeepestTopModel]
        rw [← hbR_eq, ← hbD_eq, hv_get, hmv_get, hdR_get,
          ite_eq_left_iff.mpr fun h => absurd hlt h]
        exact ⟨by wr_omega, rfl, rfl⟩
      sep_step -- j := j + 1
    · have hge : ¬ bestD < dRVal := by dsimp only [dRVal]; wr_omega
      sep_step -- bestR := bestR
      have hinv' : RefGraftDeepestTopInv iLen rootX ifaceRow mapV depS (j + 1) bestR bestD := by
        rw [RefGraftDeepestTopInv_def]; dsimp only [refGraftDeepestTopModel]
        rw [← hbR_eq, ← hbD_eq, hv_get, hmv_get, hdR_get,
          ite_eq_right_iff.mpr fun h => absurd h hge]
        exact ⟨by wr_omega, rfl, rfl⟩
      sep_step -- j := j + 1
  · rw [RefGraftDeepestTopInv_def] at hinv
    rcases hinv with ⟨hj_le, hbR_eq, _⟩
    have hj_eq : j = iLen := by wr_omega
    subst hj_eq; subst hbR_eq
    sep_step -- return bestR
  · rw [RefGraftDeepestTopInv_def]; exact ⟨Nat.zero_le _, rfl, rfl⟩

/-- Pure model computing `targetLeaf[cid]` for one component `cid`. -/
def refGraftFindOneLeafModel (rootX B capX cid : ℕ)
    (xRight xBL xBag ifaceLen ifaceFlat mapV depS : List ℕ) : ℕ :=
  let iLen := ifaceLen.getD cid 0
  let ifaceRow := flatRow ifaceFlat B cid
  let rStar := (refGraftDeepestTopModel ifaceRow mapV depS rootX iLen).1
  let bl := xBL.getD rStar 0
  let base := xRight.getD rStar capX
  let srcBag := (flatRow xBag B rStar).take bl
  let subBag := ifaceRow.take iLen
  base + subsetMaskLeafGo (subsetBitmaskOf srcBag subBag) bl

/-- Finds the target leaf in `D_X` for a single component `cid` and stores it in `targetLeaf[cid]`. -/
wram_def refGraftFindOneLeaf (deepestP findLeafP : ℕ)
    (cid, rootX, B, pXRight, pXBL, pXBag, pIfaceLen, pIface, pMapV, pDepS, pTargetLeaf) {
  iLen := mem[pIfaceLen + cid]
  cOff := cid * B
  rStar := deepestP(pIface + cOff, iLen, rootX, pMapV, pDepS)
  bl := mem[pXBL + rStar]
  base := mem[pXRight + rStar]
  rOff := rStar * B
  leaf := findLeafP(pXBag + rOff, bl, pIface + cOff, iLen, base)
  mem[pTargetLeaf + cid] := leaf
  return 0
}

/-- Bundled read-only assertion for the 7 read-only arrays of `refGraftFindOneLeaf`. -/
irreducible_def RefGraftFindLeafROAssn (pXRight pXBL pXBag pIfaceLen pIface pMapV pDepS : ℕ)
    (xRight xBL xBag ifaceLen ifaceFlat mapV depS : List ℕ) : Assn :=
  Assn.list pXRight xRight * Assn.list pXBL xBL * Assn.list pXBag xBag *
  Assn.list pIfaceLen ifaceLen * Assn.list pIface ifaceFlat *
  Assn.list pMapV mapV * Assn.list pDepS depS

structure RefGraftFindOneLeafIn where
  cid : ℕ
  rootX : ℕ
  B : ℕ
  capX : ℕ
  numComps : ℕ
  xRight : List ℕ
  xBL : List ℕ
  xBag : List ℕ
  ifaceLen : List ℕ
  ifaceFlat : List ℕ
  mapV : List ℕ
  depS : List ℕ
  targetLeaf0 : List ℕ

irreducible_def RefGraftFindOneLeafValid (d : RefGraftFindOneLeafIn) : Prop :=
  let iLen := d.ifaceLen.getD d.cid 0
  let ifaceRow := flatRow d.ifaceFlat d.B d.cid
  let rStar := (refGraftDeepestTopModel ifaceRow d.mapV d.depS d.rootX iLen).1
  let bl := d.xBL.getD rStar 0
  let base := d.xRight.getD rStar d.capX
  d.cid < d.numComps ∧ d.rootX < d.depS.length ∧ d.depS.length ≤ d.capX ∧
  d.xRight.length = d.capX ∧ d.xBL.length = d.capX ∧ d.xBag.length = d.capX * d.B ∧
  d.ifaceLen.length = d.numComps ∧ d.ifaceFlat.length = d.numComps * d.B ∧
  d.targetLeaf0.length = d.numComps ∧
  iLen ≤ d.B ∧ bl ≤ d.B ∧ rStar < d.capX ∧
  (∀ j < iLen,
    let v := ifaceRow.getD j 0
    v < d.mapV.length ∧ 1 ≤ d.mapV.getD v 0 ∧ d.mapV.getD v 0 - 1 < d.depS.length) ∧
  base + (2 ^ (bl + 1) - 1) ≤ d.capX

def refGraftFindOneLeafSpec (ws : ℕ) : Spec RefGraftFindOneLeafIn where
  pre := fun d args =>
    ⨆ (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ) (pIfaceLen : ℕ) (pIface : ℕ)
      (pMapV : ℕ) (pDepS : ℕ) (pTargetLeaf : ℕ),
      ⌜args = [d.cid, d.rootX, d.B, pXRight, pXBL, pXBag, pIfaceLen, pIface, pMapV, pDepS, pTargetLeaf] ∧
        RefGraftFindOneLeafValid d ∧
        d.capX * d.B + d.numComps * d.B + d.capX + d.B + 64 < 2 ^ ws⌝ *
      RefGraftFindLeafROAssn pXRight pXBL pXBag pIfaceLen pIface pMapV pDepS
        d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat d.mapV d.depS *
      Assn.list pTargetLeaf d.targetLeaf0
  post := fun d args o =>
    ⨆ (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ) (pIfaceLen : ℕ) (pIface : ℕ)
      (pMapV : ℕ) (pDepS : ℕ) (pTargetLeaf : ℕ),
      let leaf := refGraftFindOneLeafModel d.rootX d.B d.capX d.cid
        d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat d.mapV d.depS
      ⌜args = [d.cid, d.rootX, d.B, pXRight, pXBL, pXBag, pIfaceLen, pIface, pMapV, pDepS, pTargetLeaf] ∧
        o = 0⌝ *
      RefGraftFindLeafROAssn pXRight pXBL pXBag pIfaceLen pIface pMapV pDepS
        d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat d.mapV d.depS *
      Assn.list pTargetLeaf (d.targetLeaf0.set d.cid leaf)

set_option maxHeartbeats 800000 in
theorem refGraftFindOneLeaf_meets {ws : ℕ} {prog : Program} {f deepestP findLeafP : ℕ} {Kmem : ℕ}
    (hp : prog.procs[f]? = some (refGraftFindOneLeaf deepestP findLeafP))
    (hdeep : Meets ws prog deepestP ((refGraftDeepestTopSpec ws).withCost fun (iLen, _, _, _, _) _ =>
      65 * iLen + 30))
    (hleaf : Meets ws prog findLeafP ((refFindSubsetLeafSpec ws).withCost fun (src, sub, _) _ =>
      src.length * (Kmem * (sub.length + 1) + 90) + 60)) :
    Meets ws prog f ((refGraftFindOneLeafSpec ws).withCost fun d _ =>
      d.B * (Kmem * (d.B + 1) + 155) + 160) := by
  sep_enter d with hvalid hws
  sep_apply (RefGraftFindLeafROAssn_def pXRight pXBL pXBag pIfaceLen pIface pMapV pDepS
    d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat d.mapV d.depS)
  sep_words
  rw [RefGraftFindOneLeafValid_def] at hvalid
  rcases hvalid with ⟨hcid_lt, hroot_lt, hdep_cap, hxrL, hxblL, hxbfL, hiL, hiFL, htL,
    hiLen_le, hbl_le, hrStar_lt, hdom, hbase_cap⟩
  wr_set iLenVal := d.ifaceLen.getD d.cid 0
  wr_set ifaceRow := flatRow d.ifaceFlat d.B d.cid
  wr_set rStarVal := (refGraftDeepestTopModel ifaceRow d.mapV d.depS d.rootX iLenVal).1
  wr_set blVal := d.xBL.getD rStarVal 0
  wr_set baseVal := d.xRight.getD rStarVal d.capX
  have hiLen_get : d.ifaceLen[d.cid]'(by wr_omega) = iLenVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hbl_get : d.xBL[rStarVal]'(by wr_omega) = blVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hbase_get : d.xRight[rStarVal]'(by wr_omega) = baseVal := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hpIL_c : pIfaceLen + d.cid < 2 ^ ws := by
    have hw : d.ifaceLen ≠ [] → pIfaceLen + d.ifaceLen.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBL_r : pXBL + rStarVal < 2 ^ ws := by
    have hw : d.xBL ≠ [] → pXBL + d.xBL.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpXR_r : pXRight + rStarVal < 2 ^ ws := by
    have hw : d.xRight ≠ [] → pXRight + d.xRight.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpTL_c : pTargetLeaf + d.cid < 2 ^ ws := by
    have hw : d.targetLeaf0 ≠ [] → pTargetLeaf + d.targetLeaf0.length ≤ 2 ^ ws := by assumption
    have := hw (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hcOff_ws : d.cid * d.B < 2 ^ ws := by have := Nat.mul_le_mul_right d.B (le_of_lt hcid_lt); wr_omega
  have hrOff_ws : rStarVal * d.B < 2 ^ ws := by have := Nat.mul_le_mul_right d.B (le_of_lt hrStar_lt); wr_omega
  have hflat_lt : ∀ (p idx cap : ℕ) (xs : List ℕ),
      (xs ≠ [] → p + xs.length ≤ 2 ^ ws) → p < 2 ^ ws →
      xs.length = cap * d.B → idx < cap → p + idx * d.B < 2 ^ ws := fun p idx cap xs hw hp hlen hidx => by
    by_cases hB0 : d.B = 0
    · rw [hB0]; simp; exact hp
    · have := hw (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
      have h1 : (idx + 1) * d.B ≤ cap * d.B := Nat.mul_le_mul_right d.B hidx
      have h2 : idx * d.B + d.B = (idx + 1) * d.B := by ring
      wr_omega
  have hcOff_lt : pIface + d.cid * d.B < 2 ^ ws := hflat_lt _ d.cid d.numComps d.ifaceFlat (by assumption) (by assumption) hiFL hcid_lt
  have hrOff_lt : pXBag + rStarVal * d.B < 2 ^ ws := hflat_lt _ rStarVal d.capX d.xBag (by assumption) (by assumption) hxbfL hrStar_lt
  have hifRow_len : ifaceRow.length = d.B := flatRow_length hiFL hcid_lt
  have hxRow_len : (flatRow d.xBag d.B rStarVal).length = d.B := flatRow_length hxbfL hrStar_lt
  have hsrc_len : ((flatRow d.xBag d.B rStarVal).take blVal).length = blVal := by
    rw [List.length_take, hxRow_len]; wr_omega
  have hsub_len : (ifaceRow.take iLenVal).length = iLenVal := by
    rw [List.length_take, hifRow_len]; wr_omega
  sep_step -- iLen := mem[pIfaceLen + cid]
  have hi1 : iLen = iLenVal := hiLen.trans hiLen_get; subst hi1
  sep_step -- cOff := cid * B
  sep_apply (assn_flat_split_row pIface hiFL hcid_lt)
  sep_step from ((iLenVal, d.rootX, ifaceRow, d.mapV, d.depS))
  have hr1 : rStar = rStarVal := hrStar; subst hr1
  sep_step -- bl := mem[pXBL + rStar]
  have hbl1 : bl = blVal := hbl.trans hbl_get; subst hbl1
  sep_step -- base := mem[pXRight + rStar]
  have hba1 : base = baseVal := hbase.trans hbase_get; subst hba1
  sep_step -- rOff := rStar * B
  sep_apply (assn_flat_split_row pXBag hxbfL hrStar_lt)
  sep_apply (refGraft_assn_split_take (p := pXBag + rStarVal * d.B) (k := blVal) (by wr_omega))
  sep_apply (refGraft_assn_split_take (p := pIface + d.cid * d.B) (k := iLenVal) (by wr_omega))
  sep_step from (((flatRow d.xBag d.B rStarVal).take blVal, ifaceRow.take iLenVal, baseVal))
  sep_apply (refGraft_assn_split_take (p := pXBag + rStarVal * d.B) (k := blVal) (by wr_omega)).symm
  sep_apply (refGraft_assn_split_take (p := pIface + d.cid * d.B) (k := iLenVal) (by wr_omega)).symm
  sep_apply (assn_flat_split_row pXBag hxbfL hrStar_lt).symm
  sep_apply (assn_flat_split_row pIface hiFL hcid_lt).symm
  sep_step -- mem[pTargetLeaf + cid] := leaf
  sep_apply (RefGraftFindLeafROAssn_def pXRight pXBL pXBag pIfaceLen pIface pMapV pDepS
    d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat d.mapV d.depS).symm
  subst hleaf_1
  have hleaf_eq : baseVal + subsetMaskLeafGo (subsetBitmaskOf ((flatRow d.xBag d.B rStarVal).take blVal)
      (ifaceRow.take iLenVal)) ((flatRow d.xBag d.B rStarVal).take blVal).length =
      refGraftFindOneLeafModel d.rootX d.B d.capX d.cid d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat d.mapV d.depS := by
    rw [hsrc_len]; rfl
  rw [hleaf_eq]
  sep_step -- return 0
  · rw [hsrc_len, hsub_len]
    have h1 : blVal * (Kmem * (iLenVal + 1) + 90) ≤ d.B * (Kmem * (d.B + 1) + 90) :=
      Nat.mul_le_mul hbl_le (Nat.add_le_add_right (Nat.mul_le_mul_left Kmem (by wr_omega)) 90)
    have h2 : d.B * (Kmem * (d.B + 1) + 90) + 65 * d.B = d.B * (Kmem * (d.B + 1) + 155) := by ring
    wr_omega
  · rw [hsrc_len, hsub_len]; have : 1 ≤ 2 ^ (blVal + 1) := Nat.one_le_two_pow; wr_omega

/-- Pure loop model filling `targetLeaf[0..k)`. -/
def refGraftFindLeavesLoopModel (rootX B capX : ℕ)
    (xRight xBL xBag ifaceLen ifaceFlat mapV depS : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, tl => tl
  | k + 1, tl =>
    (refGraftFindLeavesLoopModel rootX B capX xRight xBL xBag ifaceLen ifaceFlat mapV depS k tl).set k
      (refGraftFindOneLeafModel rootX B capX k xRight xBL xBag ifaceLen ifaceFlat mapV depS)

lemma refGraftFindLeavesLoopModel_length (rootX B capX : ℕ)
    (xRight xBL xBag ifaceLen ifaceFlat mapV depS : List ℕ) (k : ℕ) (tl : List ℕ) :
    (refGraftFindLeavesLoopModel rootX B capX xRight xBL xBag ifaceLen ifaceFlat mapV depS k tl).length =
      tl.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [refGraftFindLeavesLoopModel, ih]

/-- Loops `cid = 0 .. numComps - 1`, filling `targetLeaf[cid]` via `oneLeafP`. -/
wram_def refGraftFindLeavesLoop (oneLeafP : ℕ)
    (numComps, rootX, B, pXRight, pXBL, pXBag, pIfaceLen, pIface, pMapV, pDepS, pTargetLeaf) {
  cid := 0
  while cid < numComps {
    _u := oneLeafP(cid, rootX, B, pXRight, pXBL, pXBag, pIfaceLen, pIface, pMapV, pDepS, pTargetLeaf)
    cid := cid + 1
  }
  return 0
}

structure RefGraftFindLeavesLoopIn where
  numComps : ℕ
  rootX : ℕ
  B : ℕ
  capX : ℕ
  xRight : List ℕ
  xBL : List ℕ
  xBag : List ℕ
  ifaceLen : List ℕ
  ifaceFlat : List ℕ
  mapV : List ℕ
  depS : List ℕ
  targetLeaf0 : List ℕ

def refGraftFindLeavesLoopSpec (ws : ℕ) : Spec RefGraftFindLeavesLoopIn where
  pre := fun d args =>
    ⨆ (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ) (pIfaceLen : ℕ) (pIface : ℕ)
      (pMapV : ℕ) (pDepS : ℕ) (pTargetLeaf : ℕ),
      ⌜args = [d.numComps, d.rootX, d.B, pXRight, pXBL, pXBag, pIfaceLen, pIface, pMapV, pDepS, pTargetLeaf] ∧
        d.targetLeaf0.length = d.numComps ∧
        (∀ cid < d.numComps,
          RefGraftFindOneLeafValid (RefGraftFindOneLeafIn.mk cid d.rootX d.B d.capX d.numComps
            d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat d.mapV d.depS
            (refGraftFindLeavesLoopModel d.rootX d.B d.capX d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat
              d.mapV d.depS cid d.targetLeaf0))) ∧
        d.capX * d.B + d.numComps * d.B + d.capX + d.numComps + d.B + 64 < 2 ^ ws⌝ *
      RefGraftFindLeafROAssn pXRight pXBL pXBag pIfaceLen pIface pMapV pDepS
        d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat d.mapV d.depS *
      Assn.list pTargetLeaf d.targetLeaf0
  post := fun d args o =>
    ⨆ (pXRight : ℕ) (pXBL : ℕ) (pXBag : ℕ) (pIfaceLen : ℕ) (pIface : ℕ)
      (pMapV : ℕ) (pDepS : ℕ) (pTargetLeaf : ℕ),
      ⌜args = [d.numComps, d.rootX, d.B, pXRight, pXBL, pXBag, pIfaceLen, pIface, pMapV, pDepS, pTargetLeaf] ∧
        o = 0⌝ *
      RefGraftFindLeafROAssn pXRight pXBL pXBag pIfaceLen pIface pMapV pDepS
        d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat d.mapV d.depS *
      Assn.list pTargetLeaf (refGraftFindLeavesLoopModel d.rootX d.B d.capX d.xRight d.xBL d.xBag
        d.ifaceLen d.ifaceFlat d.mapV d.depS d.numComps d.targetLeaf0)

private irreducible_def RefGraftFindLeavesLoopInv (d : RefGraftFindLeavesLoopIn)
    (cid : ℕ) (tlCur : List ℕ) : Prop :=
  cid ≤ d.numComps ∧
  tlCur = refGraftFindLeavesLoopModel d.rootX d.B d.capX d.xRight d.xBL d.xBag
    d.ifaceLen d.ifaceFlat d.mapV d.depS cid d.targetLeaf0

set_option maxHeartbeats 600000 in
theorem refGraftFindLeavesLoop_meets {ws : ℕ} {prog : Program} {f oneLeafP : ℕ} {Kmem : ℕ}
    (hp : prog.procs[f]? = some (refGraftFindLeavesLoop oneLeafP))
    (hone : Meets ws prog oneLeafP ((refGraftFindOneLeafSpec ws).withCost fun d _ =>
      d.B * (Kmem * (d.B + 1) + 155) + 160)) :
    Meets ws prog f ((refGraftFindLeavesLoopSpec ws).withCost fun d _ =>
      d.numComps * (d.B * (Kmem * (d.B + 1) + 155) + 200) + 30) := by
  sep_enter d with htL hvalAll hws
  sep_words
  sep_step -- cid := 0
  sep_while (fun st : ℕ × List ℕ × ℕ =>
    (⟨[d.numComps, d.rootX, d.B, pXRight, pXBL, pXBag, pIfaceLen, pIface, pMapV, pDepS, pTargetLeaf,
       st.1, st.2.2],
      RefGraftFindLeavesLoopInv d st.1 st.2.1,
      (d.numComps - st.1) * (d.B * (Kmem * (d.B + 1) + 155) + 200) + 12,
      [RefGraftFindLeafROAssn pXRight pXBL pXBag pIfaceLen pIface pMapV pDepS
         d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat d.mapV d.depS,
       Assn.list pTargetLeaf st.2.1]⟩ : SInv))
    (fun st => d.numComps - st.1)
    from (0, d.targetLeaf0, 0)
    with ⟨cid, tlCur, u0⟩
  · rw [RefGraftFindLeavesLoopInv_def] at hinv
    rcases hinv with ⟨hc_le, htl_eq⟩
    have hc_lt : cid < d.numComps := by wr_omega
    have hval_c := hvalAll cid hc_lt
    rw [← htl_eq] at hval_c
    sep_step from (RefGraftFindOneLeafIn.mk cid d.rootX d.B d.capX d.numComps
      d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat d.mapV d.depS tlCur)
    have hinv' : RefGraftFindLeavesLoopInv d (cid + 1)
        (tlCur.set cid (refGraftFindOneLeafModel d.rootX d.B d.capX cid
          d.xRight d.xBL d.xBag d.ifaceLen d.ifaceFlat d.mapV d.depS)) := by
      rw [RefGraftFindLeavesLoopInv_def]; dsimp only [refGraftFindLeavesLoopModel]
      rw [← htl_eq]; exact ⟨by wr_omega, rfl⟩
    sep_step -- cid := cid + 1
  · rw [RefGraftFindLeavesLoopInv_def] at hinv
    rcases hinv with ⟨hc_le, htl_eq⟩
    have hc_eq : cid = d.numComps := by wr_omega
    subst hc_eq; subst htl_eq
    sep_step -- return 0
  · rw [RefGraftFindLeavesLoopInv_def]; exact ⟨Nat.zero_le _, rfl⟩

end RefGraftFindLeaves

end MinorDecomp.Dyn

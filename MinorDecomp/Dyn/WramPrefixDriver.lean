module

public import MinorDecomp.Dyn.WramPrefixList
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Top-Level Prefix-Rebuilding and Strengthening Drivers (`[Dyn2023, Lemma A.6 & Lemma 3.7]`)

Completes the outer prefix-rebuilding driver on top of `WramPrefixList.lean`:
* `tdRebuildBottomUp` (`O(k · (T_eval + ℓ + 2) + 1)`): recomputes `height`, `size`, `cmpsize`,
  and automaton state bottom-up along `order[0..k)` via `tdRecomputeNode`.
* `tdApplyPrefixUpdate` (`[Dyn2023, Lemma A.6]`): composes `tdInstallNodes`, `tdReattachApps`,
  `tdUpdateTopList` (on `T★` and `App`), `tdComputeDepths`, and `tdRebuildBottomUp`.
* `prefixDriverMod`, `prefixDriverMod_noRand`, `prefixDriverMod_meetsO`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: `tdRebuildBottomUp` (`O(k · (T_eval + ℓ + 2) + 1)`) -/

section TdRebuildBottomUp

/-- Mutable stats + state arrays updated during `tdRebuildBottomUp`. -/
structure TdDynArrays where
  hList : List ℕ
  sList : List ℕ
  cList : List ℕ
  stateFlat : List ℕ

/-- Pure bottom-up invariant: after recomputing `order[0..i)`, every recomputed node has exact
`height`, `size`, `cmpsize`, and `StateRep`, while untouched nodes keep `dyn0`. -/
def TdRebuildInv {Q : Type*} (_A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    (cap ell S : ℕ) (parList leftList rightList : List ℕ)
    (hbOf : ℕ → FinGraph) (qOf : ℕ → Q) (dyn0 : TdDynArrays) (order : List ℕ)
    (i : ℕ) (dyn : TdDynArrays) : Prop :=
  i ≤ order.length ∧
  dyn.hList.length = cap ∧ dyn.sList.length = cap ∧ dyn.cList.length = cap ∧
  dyn.stateFlat.length = cap * S ∧
  (∀ x < cap, (∀ j < i, order.getD j 0 ≠ x) →
    dyn.hList.getD x 0 = dyn0.hList.getD x 0 ∧
    dyn.sList.getD x 0 = dyn0.sList.getD x 0 ∧
    dyn.cList.getD x 0 = dyn0.cList.getD x 0 ∧
    flatRow dyn.stateFlat S x = flatRow dyn0.stateFlat S x) ∧
  (∀ j < i,
    let x := order.getD j 0
    let l := leftList.getD x cap
    let r := rightList.getD x cap
    let lh := if l < cap then dyn.hList.getD l 0 else 0
    let rh := if r < cap then dyn.hList.getD r 0 else 0
    let ls := if l < cap then dyn.sList.getD l 0 else 0
    let rs := if r < cap then dyn.sList.getD r 0 else 0
    let lc := if l < cap then dyn.cList.getD l 0 else 0
    let rc := if r < cap then dyn.cList.getD r 0 else 0
    let adhX : Finset ℕ := if parList.getD x cap = cap then ∅ else (hbOf x).verts ∩ (hbOf (parList.getD x cap)).verts
    dyn.hList.getD x 0 = 1 + max lh rh ∧
    dyn.sList.getD x 0 = 1 + ls + rs ∧
    dyn.cList.getD x 0 = lc + rc + ((hbOf x).verts.card - adhX.card) ∧
    StateRep ell adhX (qOf x) (flatRow dyn.stateFlat S x))

/-- Recomputes `height`, `size`, `cmpsize`, and automaton state for each `x ∈ order[0..k)`
in bottom-up order via `recompP` (`[Dyn2023, Lemma A.6]`). -/
wram_def tdRebuildBottomUp (recompP : ℕ)
    (pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pState,
     pOrder, k, cap, ell, S, pCtx, pScr) {
  i := 0
  while i < k {
    x := mem[pOrder + i]
    _r := recompP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pState,
                  cap, ell, S, x, pCtx, pScr)
    i := i + 1
  }
  return 0
}

structure TdRebuildIn (Q : Type*) where
  cap : ℕ
  ell : ℕ
  S : ℕ
  scrWords : ℕ
  order : List ℕ
  parList : List ℕ
  leftList : List ℕ
  rightList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  dyn0 : TdDynArrays
  hbOf : ℕ → FinGraph
  qOf : ℕ → Q
  ctx : List ℕ

/-- Induced `TdRecomputeNodeIn Q` at node `x` of `tdRebuildBottomUp`. -/
def TdRebuildIn.nodeAt {Q : Type*} (d : TdRebuildIn Q) (dyn : TdDynArrays) (x : ℕ) :
    TdRecomputeNodeIn Q :=
  let l := d.leftList.getD x d.cap
  let r := d.rightList.getD x d.cap
  let ord := tdChildOrder d.cap l r
  let y := ord.2.1
  let z := ord.2.2
  { cap := d.cap, ell := d.ell, S := d.S, scrWords := d.scrWords, x := x,
    parList := d.parList, leftList := d.leftList, rightList := d.rightList,
    blList := d.blList, bagFlat := d.bagFlat, edgesFlat := d.edgesFlat,
    hList := dyn.hList, sList := dyn.sList, cList := dyn.cList, stateFlat := dyn.stateFlat,
    HB := d.hbOf x, bp := (d.hbOf (d.parList.getD x d.cap)).verts,
    by_ := (d.hbOf y).verts, bz_ := (d.hbOf z).verts,
    qy := d.qOf y, qz := d.qOf z, ctx := d.ctx }

/-- Per-node validity hypothesis for bottom-up rebuilding along `d.order`. -/
def TdRebuildPre {Q : Type*} (ws : ℕ)
    (A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    (CtxOk : ∀ _ell : ℕ, List ℕ → Prop)
    (ExtraPre : TDAutEvalIn Q → Prop)
    (d : TdRebuildIn Q) : Prop :=
  let B := d.ell + 1
  d.order.Nodup ∧
  d.parList.length = d.cap ∧ d.leftList.length = d.cap ∧ d.rightList.length = d.cap ∧
  d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * B ∧ d.edgesFlat.length = d.cap * (B * B) ∧
  d.dyn0.hList.length = d.cap ∧ d.dyn0.sList.length = d.cap ∧ d.dyn0.cList.length = d.cap ∧
  d.dyn0.stateFlat.length = d.cap * d.S ∧
  CtxOk d.ell d.ctx ∧ 1 ≤ d.scrWords ∧
  d.cap + d.cap * (B * B) + d.cap * d.S + 3 * B + d.scrWords + d.order.length + 64 < 2 ^ ws ∧
  (∀ i (hi : i < d.order.length),
    let x := d.order[i]'hi
    let l := d.leftList.getD x d.cap
    let r := d.rightList.getD x d.cap
    let ord := tdChildOrder d.cap l r
    let y := ord.2.1
    let z := ord.2.2
    x < d.cap ∧ d.parList.getD x d.cap ≤ d.cap ∧
    (d.hbOf x).IsCanonical ∧ (d.hbOf x).verts.card ≤ B ∧
    d.blList.getD x 0 = (d.hbOf x).verts.card ∧
    flatRow d.bagFlat B x = encodeBagRow B (d.hbOf x).verts ∧
    flatRow d.edgesFlat (B * B) x = encodeClAdj B (d.hbOf x) ∧
    (d.parList.getD x d.cap < d.cap →
      d.parList.getD x d.cap ≠ x ∧
      d.blList.getD (d.parList.getD x d.cap) 0 = (d.hbOf (d.parList.getD x d.cap)).verts.card ∧
      (d.hbOf (d.parList.getD x d.cap)).verts.card ≤ B ∧
      flatRow d.bagFlat B (d.parList.getD x d.cap) = encodeBagRow B (d.hbOf (d.parList.getD x d.cap)).verts) ∧
    (ord.1 ≥ 1 →
      y < d.cap ∧ y ≠ x ∧ d.parList.getD y d.cap = x ∧
      d.blList.getD y 0 = (d.hbOf y).verts.card ∧ (d.hbOf y).verts.card ≤ B ∧
      flatRow d.bagFlat B y = encodeBagRow B (d.hbOf y).verts ∧
      (∀ j, i ≤ j → j < d.order.length → d.order.getD j 0 ≠ y) ∧
      ((∀ j < i, d.order.getD j 0 ≠ y) →
        StateRep d.ell ((d.hbOf y).verts ∩ (d.hbOf x).verts) (d.qOf y) (flatRow d.dyn0.stateFlat d.S y))) ∧
    (ord.1 = 2 →
      z < d.cap ∧ z ≠ x ∧ z ≠ y ∧ d.parList.getD z d.cap = x ∧
      d.blList.getD z 0 = (d.hbOf z).verts.card ∧ (d.hbOf z).verts.card ≤ B ∧
      flatRow d.bagFlat B z = encodeBagRow B (d.hbOf z).verts ∧
      (∀ j, i ≤ j → j < d.order.length → d.order.getD j 0 ≠ z) ∧
      ((∀ j < i, d.order.getD j 0 ≠ z) →
        StateRep d.ell ((d.hbOf z).verts ∩ (d.hbOf x).verts) (d.qOf z) (flatRow d.dyn0.stateFlat d.S z))) ∧
    (∀ dyn : TdDynArrays,
      TdRebuildInv A StateRep d.cap d.ell d.S d.parList d.leftList d.rightList d.hbOf d.qOf d.dyn0 d.order i dyn →
      let nd := d.nodeAt dyn x
      tdAutEvalResult A nd.toEvalIn = d.qOf x ∧
      ExtraPre nd.toEvalIn ∧
      (let lh := if l < d.cap then dyn.hList.getD l 0 else 0
       let rh := if r < d.cap then dyn.hList.getD r 0 else 0
       let ls := if l < d.cap then dyn.sList.getD l 0 else 0
       let rs := if r < d.cap then dyn.sList.getD r 0 else 0
       let lc := if l < d.cap then dyn.cList.getD l 0 else 0
       let rc := if r < d.cap then dyn.cList.getD r 0 else 0
       1 + max lh rh < 2 ^ ws ∧ 1 + ls + rs < 2 ^ ws ∧ lc + rc + B < 2 ^ ws)))

def tdRebuildBottomUpSpec {Q : Type*} (ws : ℕ)
    (A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    (CtxOk : ∀ _ell : ℕ, List ℕ → Prop)
    (ExtraPre : TDAutEvalIn Q → Prop) : Spec (TdRebuildIn Q) where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pHeight : ℕ) (pSize : ℕ) (pCmp : ℕ) (pState : ℕ) (pOrder : ℕ) (pCtx : ℕ) (pScr : ℕ),
      ⌜args = [pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pState,
          pOrder, d.order.length, d.cap, d.ell, d.S, pCtx, pScr] ∧
        TdRebuildPre ws A StateRep CtxOk ExtraPre d⌝ *
      Assn.list pPar d.parList * Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat *
      Assn.list pHeight d.dyn0.hList * Assn.list pSize d.dyn0.sList * Assn.list pCmp d.dyn0.cList *
      Assn.list pState d.dyn0.stateFlat * Assn.list pOrder d.order * Assn.list pCtx d.ctx *
      Assn.block pScr (3 * (d.ell + 1) + d.scrWords)
  post := fun d args _ =>
    ⨆ (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ)
      (pHeight : ℕ) (pSize : ℕ) (pCmp : ℕ) (pState : ℕ) (pOrder : ℕ) (pCtx : ℕ) (pScr : ℕ)
      (hL' : List ℕ) (sL' : List ℕ) (cL' : List ℕ) (stF' : List ℕ),
      ⌜args = [pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pState,
          pOrder, d.order.length, d.cap, d.ell, d.S, pCtx, pScr] ∧
        TdRebuildInv A StateRep d.cap d.ell d.S d.parList d.leftList d.rightList d.hbOf d.qOf
          d.dyn0 d.order d.order.length ⟨hL', sL', cL', stF'⟩⌝ *
      Assn.list pPar d.parList * Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat *
      Assn.list pHeight hL' * Assn.list pSize sL' * Assn.list pCmp cL' *
      Assn.list pState stF' * Assn.list pOrder d.order * Assn.list pCtx d.ctx *
      Assn.block pScr (3 * (d.ell + 1) + d.scrWords)

private lemma tdChildOrder_left_lt (cap l r : ℕ) (hl : l < cap) :
    (tdChildOrder cap l r).1 ≥ 1 ∧ (tdChildOrder cap l r).2.1 = l := by
  unfold tdChildOrder; by_cases hr : r < cap <;> simp [hl, hr]

private lemma tdChildOrder_both_lt (cap l r : ℕ) (hl : l < cap) (hr : r < cap) :
    (tdChildOrder cap l r).1 = 2 ∧ (tdChildOrder cap l r).2.2 = r := by
  unfold tdChildOrder; simp [hl, hr]

private lemma tdChildOrder_right_only (cap l r : ℕ) (hl : ¬ l < cap) (hr : r < cap) :
    (tdChildOrder cap l r).1 ≥ 1 ∧ (tdChildOrder cap l r).2.1 = r := by
  unfold tdChildOrder; simp [hl, hr]

private lemma tdRebuildInv_step {Q : Type*} {ws : ℕ}
    {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell : ℕ, List ℕ → Prop}
    {ExtraPre : TDAutEvalIn Q → Prop}
    {d : TdRebuildIn Q} {i : ℕ} {dyn : TdDynArrays} {sOut : List ℕ}
    (hpre : TdRebuildPre ws A StateRep CtxOk ExtraPre d)
    (hinv : TdRebuildInv A StateRep d.cap d.ell d.S d.parList d.leftList d.rightList d.hbOf d.qOf d.dyn0 d.order i dyn)
    (hi : i < d.order.length)
    (hsLen : sOut.length = d.S)
    (hsRep : StateRep d.ell
      (if d.parList.getD (d.order[i]'hi) d.cap = d.cap then ∅
       else (d.hbOf (d.order[i]'hi)).verts ∩ (d.hbOf (d.parList.getD (d.order[i]'hi) d.cap)).verts)
      (d.qOf (d.order[i]'hi)) sOut) :
    let x := d.order[i]'hi
    let l := d.leftList.getD x d.cap
    let r := d.rightList.getD x d.cap
    let lh := if l < d.cap then dyn.hList.getD l 0 else 0
    let rh := if r < d.cap then dyn.hList.getD r 0 else 0
    let ls := if l < d.cap then dyn.sList.getD l 0 else 0
    let rs := if r < d.cap then dyn.sList.getD r 0 else 0
    let lc := if l < d.cap then dyn.cList.getD l 0 else 0
    let rc := if r < d.cap then dyn.cList.getD r 0 else 0
    let adhX : Finset ℕ := if d.parList.getD x d.cap = d.cap then ∅ else (d.hbOf x).verts ∩ (d.hbOf (d.parList.getD x d.cap)).verts
    let dyn' : TdDynArrays :=
      { hList := dyn.hList.set x (1 + max lh rh)
        sList := dyn.sList.set x (1 + ls + rs)
        cList := dyn.cList.set x (lc + rc + ((d.hbOf x).verts.card - adhX.card))
        stateFlat := flatSetRow dyn.stateFlat d.S x sOut }
    TdRebuildInv A StateRep d.cap d.ell d.S d.parList d.leftList d.rightList d.hbOf d.qOf d.dyn0 d.order (i + 1) dyn' := by
  intro x l r lh rh ls rs lc rc adhX dyn'
  rcases hinv with ⟨hi_le, hhlen, hslen, hclen, hstlen, hpres, hdone⟩
  have hnodup := hpre.1
  have hni := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi
  have hx_cap : x < d.cap := hni.1
  have hx_get : d.order.getD i 0 = x := List.getD_eq_getElem _ _ hi
  have hgetD_set_ne : ∀ (xs : List ℕ) (a b v : ℕ), a ≠ b → (xs.set a v).getD b 0 = xs.getD b 0 := by
    intro xs a b v hab
    by_cases hb : b < xs.length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hb),
        List.getD_eq_getElem _ _ hb, List.getElem_set_ne hab]
    · rw [List.getD_eq_default _ _ (by rw [List.length_set]; wr_omega), List.getD_eq_default _ _ (by wr_omega)]
  have hgetD_set_self : ∀ (xs : List ℕ) (a v : ℕ), a < xs.length → (xs.set a v).getD a 0 = v := by
    intro xs a v ha
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact ha), List.getElem_set_self]
  refine ⟨by wr_omega, by simp [dyn', hhlen], by simp [dyn', hslen], by simp [dyn', hclen],
    flatSetRow_length hstlen hsLen hx_cap, ?_, ?_⟩
  · intro u hu hnot
    have hxu : x ≠ u := by rw [← hx_get]; exact hnot i (Nat.lt_succ_self i)
    obtain ⟨h1, h2, h3, h4⟩ := hpres u hu (fun j hj => hnot j (by wr_omega))
    refine ⟨by rw [hgetD_set_ne _ _ _ _ hxu, h1], by rw [hgetD_set_ne _ _ _ _ hxu, h2],
      by rw [hgetD_set_ne _ _ _ _ hxu, h3],
      by rw [flatRow_flatSetRow_ne hstlen hsLen hx_cap hu (Ne.symm hxu), h4]⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | rfl
    · have hj_len : j < d.order.length := by wr_omega
      wr_set u := d.order.getD j 0
      have hu_eq : u = d.order[j]'hj_len := List.getD_eq_getElem _ _ hj_len
      have hxu : x ≠ u := by
        rw [hu_eq]; intro heq
        have := (List.Nodup.getElem_inj_iff hnodup).mp heq
        wr_omega
      have hnj := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj_len
      have hu_cap : u < d.cap := hu_eq ▸ hnj.1
      have hord_u := hnj.2.2.2.2.2.2.2.2
      have hlu_ne : d.leftList.getD u d.cap < d.cap → d.leftList.getD u d.cap ≠ x := by
        intro hl_lt
        have hch := tdChildOrder_left_lt d.cap (d.leftList.getD u d.cap) (d.rightList.getD u d.cap) hl_lt
        have hne := (hord_u.1 (by rw [← hu_eq]; exact hch.1)).2.2.2.2.2.2.1 i (by wr_omega) hi
        rw [hx_get, ← hu_eq, hch.2] at hne; exact Ne.symm hne
      have hru_ne : d.rightList.getD u d.cap < d.cap → d.rightList.getD u d.cap ≠ x := by
        intro hr_lt
        by_cases hl_lt : d.leftList.getD u d.cap < d.cap
        · have hch := tdChildOrder_both_lt d.cap (d.leftList.getD u d.cap) (d.rightList.getD u d.cap) hl_lt hr_lt
          have hne := (hord_u.2.1 (by rw [← hu_eq]; exact hch.1)).2.2.2.2.2.2.2.1 i (by wr_omega) hi
          rw [hx_get, ← hu_eq, hch.2] at hne; exact Ne.symm hne
        · have hch := tdChildOrder_right_only d.cap (d.leftList.getD u d.cap) (d.rightList.getD u d.cap) hl_lt hr_lt
          have hne := (hord_u.1 (by rw [← hu_eq]; exact hch.1)).2.2.2.2.2.2.1 i (by wr_omega) hi
          rw [hx_get, ← hu_eq, hch.2] at hne; exact Ne.symm hne
      obtain ⟨dh, ds, dc, dst⟩ := hdone j hj_lt
      have hlh_eq : (if d.leftList.getD u d.cap < d.cap then dyn'.hList.getD (d.leftList.getD u d.cap) 0 else 0) =
          (if d.leftList.getD u d.cap < d.cap then dyn.hList.getD (d.leftList.getD u d.cap) 0 else 0) := by
        split_ifs with h1
        · exact hgetD_set_ne _ _ _ _ (Ne.symm (hlu_ne h1))
        · rfl
      have hrh_eq : (if d.rightList.getD u d.cap < d.cap then dyn'.hList.getD (d.rightList.getD u d.cap) 0 else 0) =
          (if d.rightList.getD u d.cap < d.cap then dyn.hList.getD (d.rightList.getD u d.cap) 0 else 0) := by
        split_ifs with h1
        · exact hgetD_set_ne _ _ _ _ (Ne.symm (hru_ne h1))
        · rfl
      have hls_eq : (if d.leftList.getD u d.cap < d.cap then dyn'.sList.getD (d.leftList.getD u d.cap) 0 else 0) =
          (if d.leftList.getD u d.cap < d.cap then dyn.sList.getD (d.leftList.getD u d.cap) 0 else 0) := by
        split_ifs with h1
        · exact hgetD_set_ne _ _ _ _ (Ne.symm (hlu_ne h1))
        · rfl
      have hrs_eq : (if d.rightList.getD u d.cap < d.cap then dyn'.sList.getD (d.rightList.getD u d.cap) 0 else 0) =
          (if d.rightList.getD u d.cap < d.cap then dyn.sList.getD (d.rightList.getD u d.cap) 0 else 0) := by
        split_ifs with h1
        · exact hgetD_set_ne _ _ _ _ (Ne.symm (hru_ne h1))
        · rfl
      have hlc_eq : (if d.leftList.getD u d.cap < d.cap then dyn'.cList.getD (d.leftList.getD u d.cap) 0 else 0) =
          (if d.leftList.getD u d.cap < d.cap then dyn.cList.getD (d.leftList.getD u d.cap) 0 else 0) := by
        split_ifs with h1
        · exact hgetD_set_ne _ _ _ _ (Ne.symm (hlu_ne h1))
        · rfl
      have hrc_eq : (if d.rightList.getD u d.cap < d.cap then dyn'.cList.getD (d.rightList.getD u d.cap) 0 else 0) =
          (if d.rightList.getD u d.cap < d.cap then dyn.cList.getD (d.rightList.getD u d.cap) 0 else 0) := by
        split_ifs with h1
        · exact hgetD_set_ne _ _ _ _ (Ne.symm (hru_ne h1))
        · rfl
      refine ⟨by dsimp only [dyn']; rw [hgetD_set_ne _ _ _ _ hxu, hlh_eq, hrh_eq]; exact dh,
        by dsimp only [dyn']; rw [hgetD_set_ne _ _ _ _ hxu, hls_eq, hrs_eq]; exact ds,
        by dsimp only [dyn']; rw [hgetD_set_ne _ _ _ _ hxu, hlc_eq, hrc_eq]; exact dc,
        by dsimp only [dyn']; rw [flatRow_flatSetRow_ne hstlen hsLen hx_cap hu_cap (Ne.symm hxu)]; exact dst⟩
    · have hord_x := hni.2.2.2.2.2.2.2.2
      have hl_ne : l < d.cap → l ≠ x := fun hl_lt => by
        have hch := tdChildOrder_left_lt d.cap l r hl_lt
        exact hch.2 ▸ (hord_x.1 hch.1).2.1
      have hr_ne : r < d.cap → r ≠ x := fun hr_lt => by
        by_cases hl_lt : l < d.cap
        · have hch := tdChildOrder_both_lt d.cap l r hl_lt hr_lt
          exact hch.2 ▸ (hord_x.2.1 hch.1).2.1
        · have hch := tdChildOrder_right_only d.cap l r hl_lt hr_lt
          exact hch.2 ▸ (hord_x.1 hch.1).2.1
      have hlh_eq : (if l < d.cap then dyn'.hList.getD l 0 else 0) = lh := by
        dsimp only [lh, dyn']; split_ifs with h1
        · exact hgetD_set_ne _ _ _ _ (Ne.symm (hl_ne h1))
        · rfl
      have hrh_eq : (if r < d.cap then dyn'.hList.getD r 0 else 0) = rh := by
        dsimp only [rh, dyn']; split_ifs with h1
        · exact hgetD_set_ne _ _ _ _ (Ne.symm (hr_ne h1))
        · rfl
      have hls_eq : (if l < d.cap then dyn'.sList.getD l 0 else 0) = ls := by
        dsimp only [ls, dyn']; split_ifs with h1
        · exact hgetD_set_ne _ _ _ _ (Ne.symm (hl_ne h1))
        · rfl
      have hrs_eq : (if r < d.cap then dyn'.sList.getD r 0 else 0) = rs := by
        dsimp only [rs, dyn']; split_ifs with h1
        · exact hgetD_set_ne _ _ _ _ (Ne.symm (hr_ne h1))
        · rfl
      have hlc_eq : (if l < d.cap then dyn'.cList.getD l 0 else 0) = lc := by
        dsimp only [lc, dyn']; split_ifs with h1
        · exact hgetD_set_ne _ _ _ _ (Ne.symm (hl_ne h1))
        · rfl
      have hrc_eq : (if r < d.cap then dyn'.cList.getD r 0 else 0) = rc := by
        dsimp only [rc, dyn']; split_ifs with h1
        · exact hgetD_set_ne _ _ _ _ (Ne.symm (hr_ne h1))
        · rfl
      simp only [hx_get]
      refine ⟨by rw [hlh_eq, hrh_eq]; exact hgetD_set_self _ _ _ (by wr_omega),
        by rw [hls_eq, hrs_eq]; exact hgetD_set_self _ _ _ (by wr_omega),
        by rw [hlc_eq, hrc_eq]; exact hgetD_set_self _ _ _ (by wr_omega),
        by dsimp only [dyn']; rw [flatRow_flatSetRow_self hstlen hsLen hx_cap]; exact hsRep⟩

private irreducible_def TdRebuildInvOp {Q : Type*} (A : ∀ ell : ℕ, DetTDAutomaton ell Q)
    (StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop)
    (cap ell S : ℕ) (parList leftList rightList : List ℕ)
    (hbOf : ℕ → FinGraph) (qOf : ℕ → Q) (dyn0 : TdDynArrays) (order : List ℕ)
    (i : ℕ) (dyn : TdDynArrays) : Prop :=
  TdRebuildInv A StateRep cap ell S parList leftList rightList hbOf qOf dyn0 order i dyn

private lemma tdRebuildInvOp_iff {Q : Type*} {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {cap ell S : ℕ} {parList leftList rightList : List ℕ}
    {hbOf : ℕ → FinGraph} {qOf : ℕ → Q} {dyn0 : TdDynArrays} {order : List ℕ}
    {i : ℕ} {dyn : TdDynArrays} :
    TdRebuildInvOp A StateRep cap ell S parList leftList rightList hbOf qOf dyn0 order i dyn ↔
      TdRebuildInv A StateRep cap ell S parList leftList rightList hbOf qOf dyn0 order i dyn := by
  rw [TdRebuildInvOp]

set_option maxHeartbeats 500000 in
theorem tdRebuildBottomUp_meets {Q : Type*} {ws : ℕ} {prog : Program} {f recompP : ℕ}
    {A : ∀ ell : ℕ, DetTDAutomaton ell Q}
    {StateRep : ∀ _ell : ℕ, Finset ℕ → Q → List ℕ → Prop}
    {CtxOk : ∀ _ell : ℕ, List ℕ → Prop}
    {ExtraPre : TDAutEvalIn Q → Prop}
    {Tnode : TdRecomputeNodeIn Q → ℕ} {Tmax : TdRebuildIn Q → ℕ}
    (hp : prog.procs[f]? = some (tdRebuildBottomUp recompP))
    (hrecomp : Meets ws prog recompP ((tdRecomputeNodeSpec ws A StateRep CtxOk ExtraPre).withCost fun d _ => Tnode d))
    (hTmax : ∀ d dyn x, Tnode (d.nodeAt dyn x) ≤ Tmax d) :
    Meets ws prog f ((tdRebuildBottomUpSpec ws A StateRep CtxOk ExtraPre).withCost fun d _ =>
      d.order.length * (Tmax d + 50) + 30) := by
  sep_enter d with hpre
  sep_words
  have h1_ws : 1 < 2 ^ ws := by
    have := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  wr_set stepC := Tmax d + 50 with hsc_def
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pState,
        pOrder, d.order.length, d.cap, d.ell, d.S, pCtx, pScr,
        st.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      TdRebuildInvOp A StateRep d.cap d.ell d.S d.parList d.leftList d.rightList d.hbOf d.qOf d.dyn0 d.order st.1
        ⟨st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1⟩,
      (d.order.length - st.1) * stepC + 12,
      [Assn.list pPar d.parList, Assn.list pLeft d.leftList, Assn.list pRight d.rightList,
       Assn.list pBagLen d.blList, Assn.list pBag d.bagFlat, Assn.list pEdges d.edgesFlat,
       Assn.list pHeight st.2.1, Assn.list pSize st.2.2.1, Assn.list pCmp st.2.2.2.1,
       Assn.list pState st.2.2.2.2.1, Assn.list pOrder d.order, Assn.list pCtx d.ctx,
       Assn.block pScr (3 * (d.ell + 1) + d.scrWords)]⟩ : SInv))
    (fun st => d.order.length - st.1)
    from (0, d.dyn0.hList, d.dyn0.sList, d.dyn0.cList, d.dyn0.stateFlat, 0, 0)
    with ⟨i, hL, sL, cL, stF, x0, r0⟩
  · wr_set dyn : TdDynArrays := ⟨hL, sL, cL, stF⟩
    have hinv0 := tdRebuildInvOp_iff.mp hinv
    have hi_lt : i < d.order.length := by have := hinv0.1; wr_omega
    wr_set x := d.order[i]'hi_lt
    have hpO_i : pOrder + i < 2 ^ ws := by
      have := hwords_11 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by
      have := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
    have h1_ws : 1 < 2 ^ ws := by
      have := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
    sep_step -- x := mem[pOrder + i]
    have hx1 : x_1 = x := hx_1
    subst hx1
    wr_set l := d.leftList.getD x d.cap
    wr_set r := d.rightList.getD x d.cap
    wr_set y := (tdChildOrder d.cap l r).2.1
    wr_set z := (tdChildOrder d.cap l r).2.2
    have hni := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi_lt
    have hdyn_ok := hni.2.2.2.2.2.2.2.2.2.2 dyn hinv0
    have hchild_state : ∀ c, c < d.cap → d.parList.getD c d.cap = x →
        ((∀ j < i, d.order.getD j 0 ≠ c) →
          StateRep d.ell ((d.hbOf c).verts ∩ (d.hbOf x).verts) (d.qOf c) (flatRow d.dyn0.stateFlat d.S c)) →
        StateRep d.ell ((d.hbOf c).verts ∩ (d.hbOf x).verts) (d.qOf c) (flatRow dyn.stateFlat d.S c) := by
      intro c hc_cap hc_par hfallback
      by_cases hex : ∃ j < i, d.order.getD j 0 = c
      · obtain ⟨j, hj, hjc⟩ := hex
        have hdone_j := (hinv0.2.2.2.2.2.2 j hj).2.2.2
        rw [hjc, hc_par] at hdone_j
        have hx_ne : x ≠ d.cap := by have := hni.1; wr_omega
        simp only [hx_ne, ↓reduceIte] at hdone_j
        exact hdone_j
      · push Not at hex
        have hsame := (hinv0.2.2.2.2.2.1 c hc_cap hex).2.2.2
        rw [hsame]; exact hfallback hex
    have hpre_nd_y : (tdChildOrder d.cap l r).1 ≥ 1 →
        y < d.cap ∧ y ≠ x ∧ d.parList.getD y d.cap = x ∧
        d.blList.getD y 0 = (d.hbOf y).verts.card ∧ (d.hbOf y).verts.card ≤ d.ell + 1 ∧
        flatRow d.bagFlat (d.ell + 1) y = encodeBagRow (d.ell + 1) (d.hbOf y).verts ∧
        StateRep d.ell ((d.hbOf y).verts ∩ (d.hbOf x).verts) (d.qOf y) (flatRow dyn.stateFlat d.S y) := by
      intro har
      obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6, _, hy8⟩ := hni.2.2.2.2.2.2.2.2.1 har
      exact ⟨hy1, hy2, hy3, hy4, hy5, hy6, hchild_state _ hy1 hy3 hy8⟩
    have hpre_nd_z : (tdChildOrder d.cap l r).1 = 2 →
        z < d.cap ∧ z ≠ x ∧ z ≠ y ∧ d.parList.getD z d.cap = x ∧
        d.blList.getD z 0 = (d.hbOf z).verts.card ∧ (d.hbOf z).verts.card ≤ d.ell + 1 ∧
        flatRow d.bagFlat (d.ell + 1) z = encodeBagRow (d.ell + 1) (d.hbOf z).verts ∧
        StateRep d.ell ((d.hbOf z).verts ∩ (d.hbOf x).verts) (d.qOf z) (flatRow dyn.stateFlat d.S z) := by
      intro har
      obtain ⟨hz1, hz2, hz3, hz4, hz5, hz6, hz7, _, hz9⟩ := hni.2.2.2.2.2.2.2.2.2.1 har
      exact ⟨hz1, hz2, hz3, hz4, hz5, hz6, hz7, hchild_state _ hz1 hz4 hz9⟩
    have hws_nd : d.cap + d.cap * ((d.ell + 1) * (d.ell + 1)) + d.cap * d.S +
        3 * (d.ell + 1) + d.scrWords + 64 < 2 ^ ws := by
      have := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
    have hTle : (Tnode (TdRecomputeNodeIn.mk d.cap d.ell d.S d.scrWords x
        d.parList d.leftList d.rightList d.blList d.bagFlat d.edgesFlat
        hL sL cL stF
        (d.hbOf x) (d.hbOf (d.parList.getD x d.cap)).verts (d.hbOf y).verts (d.hbOf z).verts
        (d.qOf y) (d.qOf z) d.ctx) : ℤ) ≤ Tmax d := Nat.cast_le.mpr (hTmax d dyn x)
    have hstep_split : ((d.order.length : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((d.order.length : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    have hpar_len := hpre.2.1
    have hleft_len := hpre.2.2.1
    have hright_len := hpre.2.2.2.1
    have hbl_len := hpre.2.2.2.2.1
    have hbag_len := hpre.2.2.2.2.2.1
    have hedg_len := hpre.2.2.2.2.2.2.1
    have hh_len := hinv0.2.1
    have hs_len := hinv0.2.2.1
    have hc_len := hinv0.2.2.2.1
    have hst_len := hinv0.2.2.2.2.1
    have hx_cap := hni.1
    have hpx_le := hni.2.1
    have hhb_can := hni.2.2.1
    have hhb_card := hni.2.2.2.1
    have hbl_x := hni.2.2.2.2.1
    have hbag_x := hni.2.2.2.2.2.1
    have hedg_x := hni.2.2.2.2.2.2.1
    have hpar_x := hni.2.2.2.2.2.2.2.1
    have hctx_ok := hpre.2.2.2.2.2.2.2.2.2.2.2.1
    have hscr_1 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hextra_ok := hdyn_ok.2.1
    have hst1 := hdyn_ok.2.2.1
    have hst2 := hdyn_ok.2.2.2.1
    have hst3 := hdyn_ok.2.2.2.2
    sep_step from (TdRecomputeNodeIn.mk d.cap d.ell d.S d.scrWords x
      d.parList d.leftList d.rightList d.blList d.bagFlat d.edgesFlat
      hL sL cL stF
      (d.hbOf x) (d.hbOf (d.parList.getD x d.cap)).verts (d.hbOf y).verts (d.hbOf z).verts
      (d.qOf y) (d.qOf z) d.ctx)
    have hsOut_rep' : StateRep d.ell
        (if d.parList.getD x d.cap = d.cap then ∅ else (d.hbOf x).verts ∩ (d.hbOf (d.parList.getD x d.cap)).verts)
        (d.qOf x) sOut := by
      rw [← hdyn_ok.1]; assumption
    have hinv' : TdRebuildInvOp A StateRep d.cap d.ell d.S d.parList d.leftList d.rightList d.hbOf d.qOf d.dyn0 d.order (i + 1)
        (TdDynArrays.mk
          (hL.set x (1 + max (if l < d.cap then hL.getD l 0 else 0) (if r < d.cap then hL.getD r 0 else 0)))
          (sL.set x (1 + (if l < d.cap then sL.getD l 0 else 0) + (if r < d.cap then sL.getD r 0 else 0)))
          (cL.set x ((if l < d.cap then cL.getD l 0 else 0) + (if r < d.cap then cL.getD r 0 else 0) +
            ((d.hbOf x).verts.card - (if d.parList.getD x d.cap = d.cap then ∅ else (d.hbOf x).verts ∩ (d.hbOf (d.parList.getD x d.cap)).verts).card)))
          (flatSetRow stF d.S x sOut)) :=
      tdRebuildInvOp_iff.mpr (tdRebuildInv_step hpre hinv0 hi_lt (by assumption) hsOut_rep')
    sep_step -- i := i + 1
  · have hinv0 := tdRebuildInvOp_iff.mp hinv
    have hi_eq : i = d.order.length := by have := hinv0.1; wr_omega
    subst hi_eq
    have h1_ws : 1 < 2 ^ ws := by
      have := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
    sep_step -- return 0
  · exact tdRebuildInvOp_iff.mpr ⟨Nat.zero_le _, hpre.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.1,
      hpre.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.1,
      fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun j hj => by wr_omega⟩

end TdRebuildBottomUp

/-! ## Section 2: `tdApplyPrefixUpdate` (`[Dyn2023, Lemma A.6]`) & `prefixDriverMod` -/

section PrefixDriverMod

/-- Phase 1 of `[Dyn2023, Lemma A.6]`: installs `T★`, reattaches `App`, and updates `top` on `T★` and `App`. -/
wram_def tdApplyPrefixGeom (instP reattP updTopP : ℕ)
    (pPar, pLeft, pRight, pBagLen, pBag, pEdges, pTop,
     pNodes, mNew, pNPar, pNLeft, pNRight, pNBL, pNBag, pNEdges,
     pApp, kApp, pAppPar, cap, B) {
  _r1 := instP(pPar, pLeft, pRight, pBagLen, pBag, pEdges,
               pNodes, mNew, pNPar, pNLeft, pNRight, pNBL, pNBag, pNEdges, B)
  _r2 := reattP(pPar, pApp, pAppPar, kApp)
  _r3 := updTopP(pPar, pBagLen, pBag, pTop, pNodes, mNew, cap, B)
  _r4 := updTopP(pPar, pBagLen, pBag, pTop, pApp, kApp, cap, B)
  return 0
}

/-- Full `[Dyn2023, Lemma A.6]` prefix-rebuilding driver:
1. Installs geometry of `T★`, reattaches `App`, and updates `top` (`tdApplyPrefixGeom`);
2. Updates `dep` top-down on `T★ ∪ App` (`tdComputeDepths`);
3. Recomputes `height`, `size`, `cmpsize`, and automaton state bottom-up on `T★` (`tdRebuildBottomUp`). -/
wram_def tdApplyPrefixUpdate (geomP depP rebuildP : ℕ)
    (pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pState, pTop, pDep,
     pNodes, mNew, pNPar, pNLeft, pNRight, pNBL, pNBag, pNEdges,
     pApp, kApp, pAppPar, pTopOrd, kTopOrd, pBotOrd, kBotOrd,
     cap, ell, S, pCtx, pScr) {
  B := ell + 1
  _r1 := geomP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pTop,
               pNodes, mNew, pNPar, pNLeft, pNRight, pNBL, pNBag, pNEdges,
               pApp, kApp, pAppPar, cap, B)
  _r2 := depP(pTopOrd, kTopOrd, pPar, pDep, cap)
  _r3 := rebuildP(pPar, pLeft, pRight, pBagLen, pBag, pEdges, pHeight, pSize, pCmp, pState,
                  pBotOrd, kBotOrd, cap, ell, S, pCtx, pScr)
  return 0
}

/-- Prefix-rebuilding driver module (`[Dyn2023, Lemma A.6 & Lemma 3.7]`), parameterized by the
automaton node-recompute procedure name (`"tdRecomputeNode"` or `"witRecomputeNode"`). -/
def prefixDriverMod (recompName : String) : Module String :=
  ⟨[
    ("tdUpdateTopList", fun i => tdUpdateTopList (i "tdUpdateTopOne")),
    ("tdCollectApps", fun i => tdCollectApps (i "tdSetMarks") (i "tdScanApps")),
    ("tdRebuildBottomUp", fun i => tdRebuildBottomUp (i recompName)),
    ("tdApplyPrefixGeom", fun i => tdApplyPrefixGeom
      (i "tdInstallNodes") (i "tdReattachApps") (i "tdUpdateTopList")),
    ("tdApplyPrefixUpdate", fun i => tdApplyPrefixUpdate
      (i "tdApplyPrefixGeom") (i "tdComputeDepths") (i "tdRebuildBottomUp"))
  ]⟩

theorem prefixDriverMod_noRand (recompName : String) : (prefixDriverMod recompName).NoRand := by
  wram_no_rand

theorem prefixDriverMod_meetsO_core :
    ∃ Ktop Kcol : ℕ, ∀ {ws : ℕ} {prog : Program} {idx : String → ℕ} {recompName : String},
      clCoreMod.Placed prog idx →
      prefixEngineMod.Placed prog idx →
      (prefixDriverMod recompName).Placed prog idx →
      Meets ws prog (idx "tdUpdateTopList")
        ((tdUpdateTopListSpec ws).withCost fun d _ =>
          Ktop * (d.nodes.length * (d.B * d.B + 1) + 1)) ∧
      Meets ws prog (idx "tdCollectApps")
        ((tdCollectAppsSpec ws).withCost fun (_, prefNodes, _, _, _) _ =>
          Kcol * (prefNodes.length + 1)) := by
  refine ⟨2 * 30 + 160 + 40, 2 * 40 + 120 + 50, fun {ws prog idx recompName} hc he hd => ?_⟩
  have hidx : Meets ws prog (idx "clIdxOf")
      ((clIdxOfSpec ws).withCost fun (xs, _) _ => 30 * (xs.length + 1)) :=
    (clIdxOf_meets (hc "clIdxOf" (fun _ => clIdxOf) (by first | mem_step | simp [clCoreMod]))).withCost_mono
      fun (xs, _) _ => by dsimp only; wr_omega
  have htop1 : Meets ws prog (idx "tdUpdateTopOne")
      ((tdUpdateTopOneSpec ws).withCost fun d _ => (2 * 30 + 160) * (d.B * d.B + 1)) :=
    (tdUpdateTopOne_meets (Tidx := fun l => 30 * (l + 1))
      (he "tdUpdateTopOne" (fun i => tdUpdateTopOne (i "clIdxOf")) (by first | mem_step | simp [prefixEngineMod]))
      hidx (fun _ _ h => Nat.mul_le_mul_left 30 (by wr_omega))).withCost_mono fun d _ => by
        have hB : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
        wr_nlinarith
  have h1 : Meets ws prog (idx "tdUpdateTopList")
      ((tdUpdateTopListSpec ws).withCost fun d _ =>
        (2 * 30 + 160 + 40) * (d.nodes.length * (d.B * d.B + 1) + 1)) :=
    (tdUpdateTopList_meets (Tupd := fun B => (2 * 30 + 160) * (B * B + 1))
      (hd "tdUpdateTopList" (fun i => tdUpdateTopList (i "tdUpdateTopOne"))
        (List.Mem.head _)) htop1).withCost_mono fun d _ => by wr_nlinarith
  have hmarks : Meets ws prog (idx "tdSetMarks")
      ((tdSetMarksSpec ws).withCost fun (nodes, _, _) _ => 40 * (nodes.length + 1)) :=
    (tdSetMarks_meets (he "tdSetMarks" (fun _ => tdSetMarks)
      (by first | mem_step | simp [prefixEngineMod]))).withCost_mono fun (nodes, _, _) _ => by dsimp only; wr_omega
  have hscan : Meets ws prog (idx "tdScanApps")
      ((tdScanAppsSpec ws).withCost fun (_, prefNodes, _, _, _, _) _ => 120 * (prefNodes.length + 1)) :=
    (tdScanApps_meets (he "tdScanApps" (fun _ => tdScanApps)
      (by first | mem_step | simp [prefixEngineMod]))).withCost_mono fun (_, prefNodes, _, _, _, _) _ => by
        dsimp only; wr_omega
  have h2 : Meets ws prog (idx "tdCollectApps")
      ((tdCollectAppsSpec ws).withCost fun (_, prefNodes, _, _, _) _ =>
        (2 * 40 + 120 + 50) * (prefNodes.length + 1)) :=
    (tdCollectApps_meets (Tmark := fun l => 40 * (l + 1)) (Tscan := fun l => 120 * (l + 1))
      (hd "tdCollectApps" (fun i => tdCollectApps (i "tdSetMarks") (i "tdScanApps"))
        (List.Mem.tail _ (List.Mem.head _))) hmarks hscan).withCost_mono
      fun (_, prefNodes, _, _, _) _ => by dsimp only; wr_omega
  exact ⟨h1, h2⟩

end PrefixDriverMod

end MinorDecomp.Dyn

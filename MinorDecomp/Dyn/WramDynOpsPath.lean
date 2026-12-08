module

public import MinorDecomp.Dyn.WramDynamicTD

import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Height-Fuelled Root-Path Walk and Height-Comparing Edge Deletion (`tdPathToRootH`, `dynClearEdgeH`)

Provides two depth-independent primitives for the steady-state dynamic treewidth operations (where
`DynTDCoreValid` maintains exact `height` rather than exact `dep`):

* `tdPathToRootH` (definitionally `tdPathToRoot`): walks `parent` pointers from `u` to the root
  into `pOut`, proved against `tdPathToRootHSpec` using an abstract strictly decreasing rank
  function bounded by `fuel` (instantiated with `fuel = heightL + 1` and `rank x = heightL - height x`
  or tree depth, needing no cached `dep` array).
* `dynClearEdgeH`: clears undirected edge `(u, v)` from `edgeMat[x]` where `x` is the node of
  smaller cached `height` among `top[u]` and `top[v]` (which equals `topEdgeNode u v` whenever
  `u` and `v` share a bag, since on any root path the descendant has strictly smaller height).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: `tdPathToRootH` (`O(fuel + 1)`) -/

section WramPathToRootH

private lemma dynBlockPopOne (p k : ℕ) (h : 0 < k) :
    Assn.block p k = (⨆ v : ℕ, Assn.list p [v]) * Assn.block (p + 1) (k - 1) := by
  have hk : k = 1 + (k - 1) := by wr_omega
  conv_lhs => rw [hk, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun v : ℕ => Assn.list p [v]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro v
    refine le_trans ?_ (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])
    simp

/-- Rank-based fuel independence for `tdPathModel`: any two fuels at least `rank cur + 1` produce
the exact same root path when `rank` strictly decreases along parent links below `cap`. -/
lemma tdPathToRootH_model_congr (cap : ℕ) (parList : List ℕ) (rank : ℕ → ℕ)
    (hdec : ∀ x < cap, parList.getD x cap < cap → rank (parList.getD x cap) < rank x)
    {f1 f2 cur : ℕ}
    (hf1 : cur < cap → rank cur + 1 ≤ f1)
    (hf2 : cur < cap → rank cur + 1 ≤ f2) :
    tdPathModel cap parList f1 cur = tdPathModel cap parList f2 cur := by
  induction f1 generalizing f2 cur with
  | zero =>
    have hnot : ¬ cur < cap := fun h => by have := hf1 h; wr_omega
    cases f2 <;> simp [tdPathModel, hnot]
  | succ f1 ih =>
    cases f2 with
    | zero =>
      have hnot : ¬ cur < cap := fun h => by have := hf2 h; wr_omega
      simp [tdPathModel, hnot]
    | succ f2 =>
      simp only [tdPathModel]
      split_ifs with hlt
      · congr 1
        refine ih (fun hp => ?_) (fun hp => ?_)
        · have := hdec cur hlt hp; have := hf1 hlt; wr_omega
        · have := hdec cur hlt hp; have := hf2 hlt; wr_omega
      · rfl

/-- Walks `parent` pointers from `u` to root, storing `[u, parent u, ..., root]` in `pOut`.
Definitionally identical to `tdPathToRoot`, verified with height-based fuel (`tdPathToRootHSpec`). -/
abbrev tdPathToRootH : Stmt := tdPathToRoot

/-- Input bundle for `tdPathToRootH`, parameterized by an explicit fuel upper bound `fuel`
(typically `heightL + 1`) and a ghost decreasing rank function `rank : ℕ → ℕ`. -/
structure DynPathHIn where
  cap : ℕ
  capOut : ℕ
  u : ℕ
  fuel : ℕ
  parList : List ℕ
  rank : ℕ → ℕ

/-- Specification of `tdPathToRootH`: walks `parent` pointers from `u` to the root using fuel
`d.fuel` (at least `d.rank d.u + 1` and at most `d.capOut`), returning `path.length` and writing
`path = tdPathModel d.cap d.parList d.fuel d.u` to `pOut`. -/
def tdPathToRootHSpec (ws : ℕ) : Spec DynPathHIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pOut : ℕ),
      ⌜args = [pPar, pOut, d.cap, d.u] ∧
        d.parList.length = d.cap ∧ d.u < d.cap ∧
        d.rank d.u + 1 ≤ d.fuel ∧ d.fuel ≤ d.capOut ∧
        (∀ x < d.cap, d.parList.getD x d.cap ≤ d.cap) ∧
        (∀ x < d.cap, d.parList.getD x d.cap < d.cap →
          d.rank (d.parList.getD x d.cap) < d.rank x) ∧
        d.cap + d.capOut + 16 < 2 ^ ws⌝ *
      Assn.list pPar d.parList *
      Assn.block pOut d.capOut
  post := fun d args o =>
    ⨆ (pPar : ℕ) (pOut : ℕ),
      let path := tdPathModel d.cap d.parList d.fuel d.u
      ⌜args = [pPar, pOut, d.cap, d.u] ∧ o = path.length⌝ *
      Assn.list pPar d.parList *
      Assn.list pOut path *
      Assn.block (pOut + path.length) (d.capOut - path.length)

private irreducible_def DynPathHInv (d : DynPathHIn) (cur : ℕ) (acc : List ℕ) : Prop :=
  let rem := if cur < d.cap then d.rank cur + 1 else 0
  cur ≤ d.cap ∧ acc.length + rem ≤ d.capOut ∧
  acc ++ tdPathModel d.cap d.parList rem cur =
    tdPathModel d.cap d.parList d.fuel d.u

set_option maxHeartbeats 600000 in
/-- Correctness and time bound `50 * d.fuel + 20` of `tdPathToRootH` without exact cached depths. -/
theorem tdPathToRootH_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdPathToRootH) :
    Meets ws prog f ((tdPathToRootHSpec ws).withCost fun d _ => 50 * d.fuel + 20) := by
  sep_enter d with hplen hu hrf hfuel hple hdec hws
  sep_apply (show Assn.block pOut d.capOut =
    ⨆ initO : List ℕ, ⌜initO.length = d.capOut⌝ * Assn.list pOut initO from rfl)
  sep_words
  have hpPar_end : pPar + d.cap ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpOut_end : pOut + d.capOut ≤ 2 ^ ws := by
    have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pOut) h)
  sep_apply (show Assn.block pOut d.capOut =
    Assn.list pOut [] * Assn.block (pOut + ([] : List ℕ).length) (d.capOut - ([] : List ℕ).length)
    from by simp)
  sep_step -- cur := u
  sep_step -- len := 0
  sep_while (fun st : ℕ × List ℕ =>
    let cur := st.1
    let acc := st.2
    let rem := if cur < d.cap then d.rank cur + 1 else 0
    (⟨[pPar, pOut, d.cap, d.u, cur, acc.length],
      DynPathHInv d cur acc,
      50 * rem + 12,
      [Assn.list pPar d.parList,
       Assn.list pOut acc,
       Assn.block (pOut + acc.length) (d.capOut - acc.length)]⟩ : SInv))
    (fun st => if st.1 < d.cap then d.rank st.1 + 1 else 0)
    from (d.u, []) with st
  · rcases st with ⟨cur, acc⟩
    rw [DynPathHInv_def] at hinv
    rcases hinv with ⟨hcur_le, hlen_le, hpath_eq⟩
    have hcur_lt : cur < d.cap := by wr_omega
    simp only [hcur_lt, ↓reduceIte] at hlen_le hpath_eq ⊢
    wr_set rem := d.rank cur + 1
    wr_set nxt := d.parList.getD cur d.cap
    have hnxt_le : nxt ≤ d.cap := hple cur hcur_lt
    have hpar_get : d.parList[cur]'(by wr_omega) = nxt := by
      rw [← List.getD_eq_getElem _ d.cap (by wr_omega)]
    have hnxt_rem : (if nxt < d.cap then d.rank nxt + 1 else 0) < d.rank cur + 1 := by
      split_ifs with hlt
      · have hlt' : d.parList.getD cur d.cap < d.cap := hlt
        have hdec_lt := hdec cur hcur_lt hlt'
        change d.rank nxt < d.rank cur at hdec_lt; wr_omega
      · wr_omega
    sep_apply (dynBlockPopOne (pOut + acc.length) (d.capOut - acc.length) (by wr_omega))
    sep_step -- mem[pOut + len] := cur
    sep_apply (show Assn.list pOut acc * Assn.list (pOut + acc.length) [cur] =
      Assn.list pOut (acc ++ [cur]) from (Assn.list_append _ _ _).symm)
    sep_apply (show Assn.block (pOut + acc.length + 1) (d.capOut - acc.length - 1) =
      Assn.block (pOut + (acc ++ [cur]).length) (d.capOut - (acc ++ [cur]).length) from by
      simp [Nat.add_assoc, Nat.sub_sub])
    sep_step -- len := len + 1
    have hinv' : DynPathHInv d nxt (acc ++ [cur]) := by
      rw [DynPathHInv_def]
      refine ⟨hnxt_le, by simp only [List.length_append, List.length_singleton]; wr_omega, ?_⟩
      have hunf : tdPathModel d.cap d.parList rem cur =
          cur :: tdPathModel d.cap d.parList (rem - 1) nxt := by
        simp only [rem, tdPathModel, hcur_lt, ↓reduceIte, Nat.add_sub_cancel]; rfl
      have hcongr : tdPathModel d.cap d.parList
          (if nxt < d.cap then d.rank nxt + 1 else 0) nxt =
          tdPathModel d.cap d.parList (rem - 1) nxt :=
        tdPathToRootH_model_congr d.cap d.parList d.rank hdec
          (fun h => by simp [h])
          (fun h => by
            have h' : d.parList.getD cur d.cap < d.cap := h
            have hdec_lt := hdec cur hcur_lt h'
            change d.rank nxt < d.rank cur at hdec_lt
            dsimp only [rem]; wr_omega)
      rw [hcongr, List.append_assoc, List.singleton_append, ← hunf]; exact hpath_eq
    sep_step -- cur := mem[pPar + cur]
    · rw [hpar_get]; dsimp only [rem]; wr_omega
    · rw [hpar_get]; simp only [hcur_lt, ↓reduceIte]; exact hnxt_rem
    · rw [hpar_get]; exact hinv'
  · rcases st with ⟨cur, acc⟩
    rw [DynPathHInv_def] at hinv
    rcases hinv with ⟨hcur_le, hlen_le, hpath_eq⟩
    have hcur_nlt : ¬ cur < d.cap := by wr_omega
    simp only [hcur_nlt, ↓reduceIte, tdPathModel, List.append_nil] at hlen_le hpath_eq ⊢
    subst hpath_eq
    sep_step -- return len
  · rw [DynPathHInv_def]
    simp only [hu, ↓reduceIte, List.length_nil, zero_add, List.nil_append, le_of_lt hu, true_and]
    refine ⟨by wr_omega, tdPathToRootH_model_congr d.cap d.parList d.rank hdec
      (fun _ => le_rfl) (fun _ => hrf)⟩

end WramPathToRootH

/-! ## Section 2: `dynClearEdgeH` (`O(B + 1)`) -/

section WramClearEdgeH

/-- Clears edge `(u, v)` from `edgeMat[x]` in `O(B + 1)` time, choosing `x` as whichever of
`top[u]` and `top[v]` has smaller cached `height` (hence deeper on the common root path, matching
`topEdgeNode u v` without using the `dep` array). Returns `x`. -/
wram_def dynClearEdgeH (idxOfP : ℕ)
    (pTop, pHeight, pBagLen, pBag, pEdges, B, u, v) {
  tu := mem[pTop + u]
  tv := mem[pTop + v]
  hu := mem[pHeight + tu]
  hv := mem[pHeight + tv]
  x := tu
  if hv < hu {
    x := tv
  }
  lx := mem[pBagLen + x]
  px := pBag + x * B
  i := idxOfP(px, lx, u)
  j := idxOfP(px, lx, v)
  pe := pEdges + x * (B * B)
  mem[pe + i * B + j] := 0
  mem[pe + j * B + i] := 0
  return x
}

/-- Input bundle for `dynClearEdgeH`. -/
structure DynClearEdgeHIn where
  cap : ℕ
  n : ℕ
  B : ℕ
  u : ℕ
  v : ℕ
  topList : List ℕ
  hList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  H : FinGraph

/-- Node slot selected by `dynClearEdgeH`: the node of smaller cached height among `top[u]` and
`top[v]` (breaking ties to `top[u]`). -/
def dynClearEdgeHNode (d : DynClearEdgeHIn) : ℕ :=
  let tu := d.topList.getD d.u 0
  let tv := d.topList.getD d.v 0
  if d.hList.getD tv 0 < d.hList.getD tu 0 then tv else tu

/-- Specification of `dynClearEdgeH`: clears `(u, v)` from row `x = dynClearEdgeHNode d` of
`edgesFlat` and returns `x`. -/
def dynClearEdgeHSpec (ws : ℕ) : Spec DynClearEdgeHIn where
  pre := fun d args =>
    ⨆ (pTop : ℕ) (pHeight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      let x := dynClearEdgeHNode d
      let tu := d.topList.getD d.u 0
      let tv := d.topList.getD d.v 0
      ⌜args = [pTop, pHeight, pBagLen, pBag, pEdges, d.B, d.u, d.v] ∧
        d.u < d.n ∧ d.v < d.n ∧ d.u ≠ d.v ∧
        d.topList.length = d.n ∧ d.hList.length = d.cap ∧ d.blList.length = d.cap ∧
        d.bagFlat.length = d.cap * d.B ∧ d.edgesFlat.length = d.cap * (d.B * d.B) ∧
        tu < d.cap ∧ tv < d.cap ∧
        d.H.IsCanonical ∧ d.H.verts.card ≤ d.B ∧ d.u ∈ d.H.verts ∧ d.v ∈ d.H.verts ∧
        d.blList.getD x 0 = d.H.verts.card ∧
        flatRow d.bagFlat d.B x = encodeBagRow d.B d.H.verts ∧
        flatRow d.edgesFlat (d.B * d.B) x = encodeClAdj d.B d.H ∧
        d.cap * (d.B * d.B) + d.n + 32 < 2 ^ ws⌝ *
      Assn.list pTop d.topList * Assn.list pHeight d.hList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat
  post := fun d args o =>
    ⨆ (pTop : ℕ) (pHeight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      let x := dynClearEdgeHNode d
      ⌜args = [pTop, pHeight, pBagLen, pBag, pEdges, d.B, d.u, d.v] ∧ o = x⌝ *
      Assn.list pTop d.topList * Assn.list pHeight d.hList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat *
      Assn.list pEdges (flatSetRow d.edgesFlat (d.B * d.B) x
        (encodeClAdj d.B ⟨d.H.verts, d.H.edges.erase s(d.u, d.v)⟩))

set_option maxHeartbeats 800000 in
/-- Exact correctness and time bound `2 * Tidx d.B + 120` of `dynClearEdgeH`. -/
theorem dynClearEdgeH_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ}
    {Tidx : ℕ → ℕ}
    (hp : prog.procs[f]? = some (dynClearEdgeH idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => Tidx xs.length))
    (hidx_mono : ∀ a b, a ≤ b → Tidx a ≤ Tidx b) :
    Meets ws prog f ((dynClearEdgeHSpec ws).withCost fun d _ => 2 * Tidx d.B + 120) := by
  sep_enter d with hu hv huv htoplen hlen hbllen hbaglen hedgelen htu_cap htv_cap
    hHcan hHcard huH hvH hblx hbagx hedgex hws
  sep_words
  wr_set tu := d.topList.getD d.u 0
  wr_set tv := d.topList.getD d.v 0
  wr_set x := dynClearEdgeHNode d
  have hB_pos : 0 < d.B := by
    have : 1 ≤ d.H.verts.card := Finset.card_pos.mpr ⟨d.u, huH⟩; wr_omega
  have hx_cap : x < d.cap := by
    dsimp only [x, dynClearEdgeHNode]; split_ifs <;> assumption
  have htu_get : d.topList[d.u]'(by wr_omega) = tu := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
  have htv_get : d.topList[d.v]'(by wr_omega) = tv := by rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
  have hhu_get : d.hList[tu]'(by wr_omega) = d.hList.getD tu 0 := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
  have hhv_get : d.hList[tv]'(by wr_omega) = d.hList.getD tv 0 := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]
  have hpBL_x : pBagLen + x < 2 ^ ws := by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hcapB_le : d.cap * d.B ≤ d.cap * (d.B * d.B) :=
    Nat.mul_le_mul_left d.cap (Nat.le_mul_self d.B)
  have hxB_ws : x * d.B < 2 ^ ws := by
    have := Nat.mul_lt_mul_of_pos_right hx_cap hB_pos; wr_omega
  have hBB_ws : d.B * d.B < 2 ^ ws := by
    have := Nat.le_mul_of_pos_left (d.B * d.B) (show 0 < d.cap by wr_omega); wr_omega
  have hxBB_ws : x * (d.B * d.B) < 2 ^ ws := by
    have := Nat.mul_lt_mul_of_pos_right hx_cap (Nat.mul_pos hB_pos hB_pos); wr_omega
  have hpx_ws : pBag + x * d.B < 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos (by wr_omega) hB_pos))
    have : x * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right hx_cap hB_pos; wr_omega
  have hpe_ws : pEdges + x * (d.B * d.B) < 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB_pos hB_pos)))
    have : x * (d.B * d.B) < d.cap * (d.B * d.B) := Nat.mul_lt_mul_of_pos_right hx_cap (Nat.mul_pos hB_pos hB_pos); wr_omega
  wr_set vs := d.H.verts.sort (· ≤ ·)
  wr_set i := vs.idxOf d.u
  wr_set j := vs.idxOf d.v
  have hi_lt : i < vs.length := List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr huH)
  have hj_lt : j < vs.length := List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr hvH)
  have hvs_len : vs.length = d.H.verts.card := Finset.length_sort _
  have hcap_pos : 0 < d.cap := by wr_omega
  have hvs_ws : vs.length + 2 < 2 ^ ws := by
    have h1 : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
    have h2 : d.B * d.B ≤ d.cap * (d.B * d.B) := Nat.le_mul_of_pos_left _ hcap_pos; wr_omega
  have hi_B : i < d.B := by wr_omega
  have hj_B : j < d.B := by wr_omega
  have hiB_lt : i * d.B + j < d.B * d.B := by
    have : (i + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B hi_B
    have : i * d.B + d.B = (i + 1) * d.B := by ring
    wr_omega
  have hjB_lt : j * d.B + i < d.B * d.B := by
    have : (j + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B hj_B
    have : j * d.B + d.B = (j + 1) * d.B := by ring
    wr_omega
  have hpe_end : pEdges + x * (d.B * d.B) + d.B * d.B ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB_pos hB_pos)))
    have : (x + 1) * (d.B * d.B) ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_right _ hx_cap
    have : x * (d.B * d.B) + d.B * d.B = (x + 1) * (d.B * d.B) := by ring
    wr_omega
  have hTidx_le : (Tidx vs.length : ℤ) ≤ Tidx d.B :=
    Nat.cast_le.mpr (hidx_mono _ _ (by wr_omega))
  have hclr_eq : clearSymAdj d.B (encodeClAdj d.B d.H) i j =
      encodeClAdj d.B ⟨d.H.verts, d.H.edges.erase s(d.u, d.v)⟩ :=
    clearSymAdj_encodeClAdj hHcan hHcard huH hvH huv
  sep_step -- tu := mem[pTop + u]
  have htu1 : tu_1 = tu := by rw [htu_1, htu_get]
  subst htu1
  sep_step -- tv := mem[pTop + v]
  have htv1 : tv_1 = tv := by rw [htv_1, htv_get]
  subst htv1
  sep_step -- hu := mem[pHeight + tu]
  have hhu' : hu_1 = d.hList.getD tu 0 := by rw [hhu_1, hhu_get]
  subst hhu'
  sep_step -- hv := mem[pHeight + tv]
  have hhv' : hv_1 = d.hList.getD tv 0 := by rw [hhv_1, hhv_get]
  subst hhv'
  sep_step -- x := tu
  sep_step -- if hv < hu
  · have hx_eq : x = tv := by
      dsimp only [x, dynClearEdgeHNode]
      change (if d.hList.getD tv 0 < d.hList.getD tu 0 then tv else tu) = tv
      simp only [show d.hList.getD tv 0 < d.hList.getD tu 0 by wr_omega, ↓reduceIte]
    have hpBL_tv : pBagLen + tv < 2 ^ ws := by rw [← hx_eq]; exact hpBL_x
    have htvB_ws : tv * d.B < 2 ^ ws := by rw [← hx_eq]; exact hxB_ws
    have htvBB_ws : tv * (d.B * d.B) < 2 ^ ws := by rw [← hx_eq]; exact hxBB_ws
    have hpx_tv_ws : pBag + tv * d.B < 2 ^ ws := by rw [← hx_eq]; exact hpx_ws
    have hpe_tv_ws : pEdges + tv * (d.B * d.B) < 2 ^ ws := by rw [← hx_eq]; exact hpe_ws
    sep_step -- x := tv
    sep_step -- lx := mem[pBagLen + x]
    have hlx' : lx = d.H.verts.card := by
      rw [hlx, ← List.getD_eq_getElem _ 0 (by wr_omega), ← hx_eq]; exact hblx
    subst hlx'
    sep_step -- px := pBag + x * B
    have hpx' : px = pBag + x * d.B := by rw [hpx, hx_eq]
    subst hpx'
    sep_apply (assn_flat_split_row pBag hbaglen hx_cap)
    sep_apply (show Assn.list (pBag + x * d.B) (flatRow d.bagFlat d.B x) =
      Assn.list (pBag + x * d.B) vs *
      Assn.list (pBag + x * d.B + d.H.verts.card) (List.replicate (d.B - d.H.verts.card) 0) from by
      rw [hbagx, assn_encodeBagRow_split])
    sep_step from (vs, d.u)
    have hi1 : i_1 = i := hi_1
    subst hi1
    sep_step from (vs, d.v)
    have hj1 : j_1 = j := hj_1
    subst hj1
    sep_apply (show Assn.list (pBag + x * d.B) vs *
        Assn.list (pBag + x * d.B + d.H.verts.card) (List.replicate (d.B - d.H.verts.card) 0) =
      Assn.list (pBag + x * d.B) (flatRow d.bagFlat d.B x) from by rw [hbagx, assn_encodeBagRow_split])
    sep_apply (assn_flat_split_row pBag hbaglen hx_cap).symm
    sep_step -- pe := pEdges + x * (B * B)
    have hpe' : pe = pEdges + x * (d.B * d.B) := by rw [hpe, hx_eq]
    subst hpe'
    sep_apply (assn_flat_split_row pEdges hedgelen hx_cap)
    sep_apply (show Assn.list (pEdges + x * (d.B * d.B)) (flatRow d.edgesFlat (d.B * d.B) x) =
      Assn.list (pEdges + x * (d.B * d.B)) (encodeClAdj d.B d.H) from congrArg _ hedgex)
    have hlen_adj : (encodeClAdj d.B d.H).length = d.B * d.B := encodeClAdj_length d.B d.H
    have hiB_len : i * d.B + j < (encodeClAdj d.B d.H).length := by wr_omega
    have hjB_len : j * d.B + i < ((encodeClAdj d.B d.H).set (i * d.B + j) 0).length := by
      rw [List.length_set]; wr_omega
    have hiB_ws : i * d.B < 2 ^ ws := by wr_omega
    have hjB_ws : j * d.B < 2 ^ ws := by wr_omega
    have hpe1_ws : pEdges + x * (d.B * d.B) + i * d.B < 2 ^ ws := by wr_omega
    have hpe2_ws : pEdges + x * (d.B * d.B) + i * d.B + j < 2 ^ ws := by wr_omega
    have hpe3_ws : pEdges + x * (d.B * d.B) + j * d.B < 2 ^ ws := by wr_omega
    have hpe4_ws : pEdges + x * (d.B * d.B) + j * d.B + i < 2 ^ ws := by wr_omega
    sep_step -- mem[pe + i * B + j] := 0
    sep_step -- mem[pe + j * B + i] := 0
    sep_apply (show Assn.list (pEdges + x * (d.B * d.B))
        (((encodeClAdj d.B d.H).set (i * d.B + j) 0).set (j * d.B + i) 0) =
      Assn.list (pEdges + x * (d.B * d.B))
        (encodeClAdj d.B ⟨d.H.verts, d.H.edges.erase s(d.u, d.v)⟩) from by
      change Assn.list _ (clearSymAdj d.B (encodeClAdj d.B d.H) i j) = _; rw [hclr_eq])
    sep_apply (assn_flat_set_row pEdges hedgelen (encodeClAdj_length d.B _) hx_cap).symm
    sep_step -- return x
  · have hx_eq : x = tu := by
      dsimp only [x, dynClearEdgeHNode]
      change (if d.hList.getD tv 0 < d.hList.getD tu 0 then tv else tu) = tu
      simp only [show ¬ d.hList.getD tv 0 < d.hList.getD tu 0 by wr_omega, ↓reduceIte]
    have hpBL_tu : pBagLen + tu < 2 ^ ws := by rw [← hx_eq]; exact hpBL_x
    have htuB_ws : tu * d.B < 2 ^ ws := by rw [← hx_eq]; exact hxB_ws
    have htuBB_ws : tu * (d.B * d.B) < 2 ^ ws := by rw [← hx_eq]; exact hxBB_ws
    have hpx_tu_ws : pBag + tu * d.B < 2 ^ ws := by rw [← hx_eq]; exact hpx_ws
    have hpe_tu_ws : pEdges + tu * (d.B * d.B) < 2 ^ ws := by rw [← hx_eq]; exact hpe_ws
    sep_step -- skip
    sep_step -- lx := mem[pBagLen + x]
    have hlx' : lx = d.H.verts.card := by
      rw [hlx, ← List.getD_eq_getElem _ 0 (by wr_omega), ← hx_eq]; exact hblx
    subst hlx'
    sep_step -- px := pBag + x * B
    have hpx' : px = pBag + x * d.B := by rw [hpx, hx_eq]
    subst hpx'
    sep_apply (assn_flat_split_row pBag hbaglen hx_cap)
    sep_apply (show Assn.list (pBag + x * d.B) (flatRow d.bagFlat d.B x) =
      Assn.list (pBag + x * d.B) vs *
      Assn.list (pBag + x * d.B + d.H.verts.card) (List.replicate (d.B - d.H.verts.card) 0) from by
      rw [hbagx, assn_encodeBagRow_split])
    sep_step from (vs, d.u)
    have hi1 : i_1 = i := hi_1
    subst hi1
    sep_step from (vs, d.v)
    have hj1 : j_1 = j := hj_1
    subst hj1
    sep_apply (show Assn.list (pBag + x * d.B) vs *
        Assn.list (pBag + x * d.B + d.H.verts.card) (List.replicate (d.B - d.H.verts.card) 0) =
      Assn.list (pBag + x * d.B) (flatRow d.bagFlat d.B x) from by rw [hbagx, assn_encodeBagRow_split])
    sep_apply (assn_flat_split_row pBag hbaglen hx_cap).symm
    sep_step -- pe := pEdges + x * (B * B)
    have hpe' : pe = pEdges + x * (d.B * d.B) := by rw [hpe, hx_eq]
    subst hpe'
    sep_apply (assn_flat_split_row pEdges hedgelen hx_cap)
    sep_apply (show Assn.list (pEdges + x * (d.B * d.B)) (flatRow d.edgesFlat (d.B * d.B) x) =
      Assn.list (pEdges + x * (d.B * d.B)) (encodeClAdj d.B d.H) from congrArg _ hedgex)
    have hlen_adj : (encodeClAdj d.B d.H).length = d.B * d.B := encodeClAdj_length d.B d.H
    have hiB_len : i * d.B + j < (encodeClAdj d.B d.H).length := by wr_omega
    have hjB_len : j * d.B + i < ((encodeClAdj d.B d.H).set (i * d.B + j) 0).length := by
      rw [List.length_set]; wr_omega
    have hiB_ws : i * d.B < 2 ^ ws := by wr_omega
    have hjB_ws : j * d.B < 2 ^ ws := by wr_omega
    have hpe1_ws : pEdges + x * (d.B * d.B) + i * d.B < 2 ^ ws := by wr_omega
    have hpe2_ws : pEdges + x * (d.B * d.B) + i * d.B + j < 2 ^ ws := by wr_omega
    have hpe3_ws : pEdges + x * (d.B * d.B) + j * d.B < 2 ^ ws := by wr_omega
    have hpe4_ws : pEdges + x * (d.B * d.B) + j * d.B + i < 2 ^ ws := by wr_omega
    sep_step -- mem[pe + i * B + j] := 0
    sep_step -- mem[pe + j * B + i] := 0
    sep_apply (show Assn.list (pEdges + x * (d.B * d.B))
        (((encodeClAdj d.B d.H).set (i * d.B + j) 0).set (j * d.B + i) 0) =
      Assn.list (pEdges + x * (d.B * d.B))
        (encodeClAdj d.B ⟨d.H.verts, d.H.edges.erase s(d.u, d.v)⟩) from by
      change Assn.list _ (clearSymAdj d.B (encodeClAdj d.B d.H) i j) = _; rw [hclr_eq])
    sep_apply (assn_flat_set_row pEdges hedgelen (encodeClAdj_length d.B _) hx_cap).symm
    sep_step -- return x

end WramClearEdgeH

end MinorDecomp.Dyn

module

public import MinorDecomp.Lean.CombineAlgoPhase2
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Phases 3 & 4 for Main Lemma 4.8: emitting the combined `TreeDecomp`

This file implements and proves the output-emission phases of **Korhonen, Main Lemma 4.8**
(`the:highlevel:leanimplication`):

* **Phase 3a** (`combineCopyOneBag`, `combineEmitOneTorsoBags`, `combineEmitTorsoBagsLoop`):
  emits all relabelled bags `combineTorsoBagsPre S tds S.nodeNext` into CSR arrays
  `(outBagOff, outBagData)`, returning `wordCur = combineTorsoBagWords S tds S.nodeNext`.
* **Phase 3b** (`combineEmitOneTorsoEdges`, `combineEmitTorsoEdgesLoop`):
  emits all shifted torso tree edges `combineTorsoEdgesPre S tds S.nodeNext` into `outEdge`,
  returning `edgeWordCur = 2 * combineTorsoEdgeCount S tds S.nodeNext`.
* **Phase 4** (`combineCopyAdhBag`, `combineEmitAdhLoop`):
  emits all internal adhesion bags `combineAdhBagsPre S S.teNext` into `(outBagOff, outBagData)`
  and all adhesion edges `combineAdhEdgesPre S tds attHalf S.teNext` into `outEdge`,
  returning `K' = combineOutNodes S tds`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure CSR-bag and flat-edge prefix invariants -/

/-- Prefix invariant for writing a list of bags `bags` into CSR arrays `(offList, dataList)`. -/
def BagsPrefixWritten (bags : List (List ℕ)) (offList dataList : List ℕ) : Prop :=
  (∀ i ≤ bags.length, offList.getD i 0 = ((bags.take i).map List.length).sum) ∧
  dataList.take ((bags.map List.length).sum) = bags.flatten

lemma BagsPrefixWritten.init {offList dataList : List ℕ} (h0 : offList.getD 0 0 = 0) :
    BagsPrefixWritten [] offList dataList :=
  ⟨fun i hi => by simp at hi; subst hi; exact h0, by simp⟩

/-- Extending `BagsPrefixWritten` by appending one bag `b` at the end. -/
lemma BagsPrefixWritten.append_bag {bags : List (List ℕ)} {b : List ℕ}
    {offList dataList dataList' : List ℕ}
    (hpre : BagsPrefixWritten bags offList dataList)
    (hoff_len : bags.length + 1 < offList.length)
    (hdata_keep : dataList'.take ((bags.map List.length).sum) = dataList.take ((bags.map List.length).sum))
    (hdata_new : (dataList'.drop ((bags.map List.length).sum)).take b.length = b) :
    BagsPrefixWritten (bags ++ [b])
      (offList.set (bags.length + 1) ((bags.map List.length).sum + b.length)) dataList' := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · rw [hg_getD_set_ne (by wr_omega : bags.length + 1 ≠ i)]
      rw [hpre.1 i (by wr_omega), List.take_append_of_le_length (by wr_omega)]
    · rw [hg_getD_set_self hoff_len, List.take_of_length_le (by simp), List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
  · have hsum : ((bags ++ [b]).map List.length).sum = (bags.map List.length).sum + b.length := by
      simp
    rw [hsum, List.flatten_append, List.flatten_singleton]
    have hsplit : dataList'.take ((bags.map List.length).sum + b.length) =
        dataList'.take ((bags.map List.length).sum) ++
        (dataList'.drop ((bags.map List.length).sum)).take b.length := by
      rw [List.take_add]
    rw [hsplit, hdata_keep, hpre.2, hdata_new]

/-- Converting `BagsPrefixWritten D.bags` on exact-sized buffers into `offsets` and `targets`. -/
lemma BagsPrefixWritten.to_adj {D : TreeDecomp} {offList dataList : List ℕ}
    (hW : BagsPrefixWritten D.bags offList dataList)
    (hoff_len : offList.length = D.k + 1)
    (hdata_len : dataList.length = start (cliqBags D) D.k) :
    offList = offsets D.k (cliqBags D) ∧ dataList = targets D.k (cliqBags D) := by
  have hstart_eq : ∀ i ≤ D.k, start (cliqBags D) i = ((D.bags.take i).map List.length).sum := by
    intro i hi
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have hi_lt : i < D.bags.length := hi
      rw [start_succ, ih (by wr_omega), List.take_add_one, List.getElem?_eq_getElem hi_lt,
        Option.toList_some, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      congr 1
      simp only [cliqBags, List.getD_eq_getElem D.bags [] hi_lt]
  have hsum_full : (D.bags.map List.length).sum = start (cliqBags D) D.k := by
    rw [hstart_eq D.k le_rfl]; dsimp only [TreeDecomp.k]; rw [List.take_length]
  constructor
  · apply List.ext_getElem
    · rw [hoff_len, length_offsets]
    · intro i hi1 hi2
      rw [List.getElem_eq_getD 0, List.getElem_eq_getD 0]
      have hi_le : i ≤ D.k := by wr_omega
      rw [hW.1 i hi_le, offsets_getD (cliqBags D) hi_le, hstart_eq i hi_le]
  · have hflat : D.bags.flatten = targets D.k (cliqBags D) := by
      unfold targets
      have hmap : ∀ l : List ℕ, l.flatMap (cliqBags D) = (l.map (cliqBags D)).flatten := by
        intro l; induction l <;> simp [*]
      rw [hmap]
      congr 1
      apply List.ext_getElem
      · simp [TreeDecomp.k]
      · intro i hi1 hi2
        have hi_lt : i < D.bags.length := hi1
        simp only [List.getElem_map, List.getElem_range, cliqBags, List.getD_eq_getElem D.bags [] hi_lt]
    rw [← hflat, ← hW.2, hsum_full, ← hdata_len, List.take_length]

/-- Exact sum of bag lengths in `combineOutTD`. -/
lemma combineOutTD_start_eq {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G)
    (tds : ℕ → TorsoTDData) (attHalf : List ℕ) :
    start (cliqBags (combineOutTD S tds attHalf)) (combineOutTD S tds attHalf).k =
      combineOutBagWords S tds := by
  have hstart_eq : ∀ (D : TreeDecomp), start (cliqBags D) D.k = (D.bags.map List.length).sum := by
    intro D
    suffices h : ∀ i ≤ D.k, start (cliqBags D) i = ((D.bags.take i).map List.length).sum by
      have h1 := h D.k le_rfl; dsimp only [TreeDecomp.k] at h1; rwa [List.take_length] at h1
    intro i hi
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have hi_lt : i < D.bags.length := hi
      rw [start_succ, ih (by wr_omega), List.take_add_one, List.getElem?_eq_getElem hi_lt,
        Option.toList_some, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      congr 1; simp only [cliqBags, List.getD_eq_getElem D.bags [] hi_lt]
  rw [hstart_eq]
  simp only [combineOutTD, List.map_append, List.sum_append, combineTorsoBagsPre_sum_len,
    combineAdhBagsPre_sum_len hV S.teNext le_rfl, combineOutBagWords]

/-! ## Phase 3a: emitting relabelled torso bags -/

/-- Copy one bag `bb[lo .. hi)` mapped through `vMap` into `outBagData[wordCur .. wordCur + (hi - lo))`,
returning `wordCur + (hi - lo)`. -/
wram_def combineCopyOneBag (bbP, vMapP, outBagDataP, lo, hi, wordCur) {
  w := wordCur
  for j in lo .. hi {
    lv := mem[bbP + j]
    gv := mem[vMapP + lv]
    mem[outBagDataP + w] := gv
    w := w + 1
  }
  return w
}

/-- Input bundle for `combineCopyOneBag`. -/
structure CombineCopyBagIn where
  bb : List ℕ
  vMap : List ℕ
  data0 : List ℕ
  lo : ℕ
  hi : ℕ
  wordCur : ℕ

def combineCopyOneBagSpec (w : ℕ) : Spec CombineCopyBagIn where
  pre := fun x args => ⨆ (bbP : ℕ) (vMapP : ℕ) (dataP : ℕ),
    ⌜args = [bbP, vMapP, dataP, x.lo, x.hi, x.wordCur] ∧
      x.lo ≤ x.hi ∧ x.hi ≤ x.bb.length ∧
      x.wordCur + (x.hi - x.lo) ≤ x.data0.length ∧
      (∀ j, x.lo ≤ j → j < x.hi → x.bb.getD j 0 < x.vMap.length) ∧
      1 < 2 ^ w ∧ bbP + x.bb.length < 2 ^ w ∧
      vMapP + x.vMap.length < 2 ^ w ∧ dataP + x.data0.length < 2 ^ w⌝ *
    Assn.list bbP x.bb * Assn.list vMapP x.vMap * Assn.list dataP x.data0
  post := fun x args r => ⨆ (bbP : ℕ) (vMapP : ℕ) (dataP : ℕ) (data' : List ℕ),
    ⌜args = [bbP, vMapP, dataP, x.lo, x.hi, x.wordCur] ∧
      r = x.wordCur + (x.hi - x.lo) ∧
      data'.length = x.data0.length ∧
      data'.take x.wordCur = x.data0.take x.wordCur ∧
      (data'.drop x.wordCur).take (x.hi - x.lo) =
        ((x.bb.drop x.lo).take (x.hi - x.lo)).map (fun lv => x.vMap.getD lv 0)⌝ *
    Assn.list bbP x.bb * Assn.list vMapP x.vMap * Assn.list dataP data'

theorem combineCopyOneBag_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some combineCopyOneBag) :
    Meets w p f ((combineCopyOneBagSpec w).withCost fun x _ => 50 * (x.hi - x.lo) + 30) := by
  sep_enter x with hlo hhi hcap hlvLt h1W hA1 hA2 hA3
  sep_step -- w := wordCur
  sep_for (fun j (q : List ℕ × ℕ × ℕ) =>
    (⟨[bbP, vMapP, dataP, x.lo, x.hi, x.wordCur, x.wordCur + (j - x.lo), j, q.2.1, q.2.2],
      x.lo ≤ j ∧ j ≤ x.hi ∧ q.1.length = x.data0.length ∧
        q.1.take x.wordCur = x.data0.take x.wordCur ∧
        (q.1.drop x.wordCur).take (j - x.lo) =
          ((x.bb.drop x.lo).take (j - x.lo)).map (fun lv => x.vMap.getD lv 0),
      35 * (x.hi - j) + 10,
      [Assn.list bbP x.bb, Assn.list vMapP x.vMap, Assn.list dataP q.1]⟩ : SInv))
    with ⟨dataCur, lv_r, gv_r⟩
  · have hj_bb : j < x.bb.length := by wr_omega
    have hlv_eq : x.bb[j]'hj_bb = x.bb.getD j 0 := (List.getD_eq_getElem _ 0 hj_bb).symm
    have hlv_lt : x.bb.getD j 0 < x.vMap.length := hlvLt j hinv hhi_1
    have hgv_eq : x.vMap[x.bb.getD j 0]'hlv_lt = x.vMap.getD (x.bb.getD j 0) 0 :=
      (List.getD_eq_getElem _ 0 hlv_lt).symm
    have hw_lt : x.wordCur + (j - x.lo) < dataCur.length := by wr_omega
    sep_step -- lv := mem[bbP + j]
    rw [hlv_eq] at hlv; subst hlv
    sep_step -- gv := mem[vMapP + lv]
    rw [hgv_eq] at hgv; subst hgv
    sep_step -- mem[dataP + w] := gv
    sep_step -- w := w + 1
    · rw [List.take_set_of_le (by wr_omega), hinv_3]
    · have hsub1 : j + 1 - x.lo = (j - x.lo) + 1 := by wr_omega
      rw [hsub1, List.drop_set, ite_eq_right (by wr_omega : ¬ x.wordCur + (j - x.lo) < x.wordCur),
        Nat.add_sub_cancel_left]
      have hlen_d : j - x.lo < (dataCur.drop x.wordCur).length := by simp; wr_omega
      have hset_len : j - x.lo < ((dataCur.drop x.wordCur).set (j - x.lo) (x.vMap.getD (x.bb.getD j 0) 0)).length := by
        rw [List.length_set]; exact hlen_d
      rw [List.take_add_one, List.getElem?_eq_getElem hset_len, List.getElem_set_self hset_len,
        Option.toList_some, List.take_set_of_le le_rfl, hinv_4]
      have hlen_b : j - x.lo < (x.bb.drop x.lo).length := by simp; wr_omega
      rw [List.take_add_one, List.getElem?_eq_getElem hlen_b, Option.toList_some,
        List.map_append, List.map_singleton]
      congr 2
      rw [List.getElem_drop, ← List.getD_eq_getElem x.bb 0, show x.lo + (j - x.lo) = j by wr_omega]
  · sep_run

/-- Emit all `kt` relabelled bags of one torso `T` starting at `(nodeCur, wordCur)`, returning the
new `wordCur`. -/
wram_def combineEmitOneTorsoBags (copyBagP : ℕ)
    (boP, bbP, vMapP, kt, outBagOffP, outBagDataP, nodeCur, wordCur) {
  w := wordCur
  for u in 0 .. kt {
    lo := mem[boP + u]
    hi := mem[boP + u + 1]
    w := copyBagP(bbP, vMapP, outBagDataP, lo, hi, w)
    mem[outBagOffP + nodeCur + u + 1] := w
  }
  return w
}

/-- Input bundle for `combineEmitOneTorsoBags`. -/
structure CombineEmitTorsoBagsIn where
  T : TorsoTDData
  bagsPre : List (List ℕ)
  off0 : List ℕ
  data0 : List ℕ

def combineEmitOneTorsoBagsSpec (w : ℕ) : Spec CombineEmitTorsoBagsIn where
  pre := fun x args => ⨆ (outOffP : ℕ) (outDataP : ℕ),
    let w0 := (x.bagsPre.map List.length).sum
    ⌜args = [x.T.layout.boP, x.T.layout.bbP, x.T.layout.vMapP, x.T.Dt.k,
             outOffP, outDataP, x.bagsPre.length, w0] ∧
      x.T.Dt.IsTreeDecomposition x.T.Pt ∧
      x.T.vMap.length = x.T.Pt.n ∧
      x.T.AddrsOk w ∧
      BagsPrefixWritten x.bagsPre x.off0 x.data0 ∧
      x.bagsPre.length + x.T.Dt.k < x.off0.length ∧
      w0 + start (cliqBags x.T.Dt) x.T.Dt.k ≤ x.data0.length ∧
      1 < 2 ^ w ∧ outOffP + x.off0.length < 2 ^ w ∧ outDataP + x.data0.length < 2 ^ w⌝ *
    Assn.adj x.T.layout.boP x.T.layout.bbP x.T.Dt.k (cliqBags x.T.Dt) *
    Assn.list x.T.layout.vMapP x.T.vMap *
    Assn.list outOffP x.off0 * Assn.list outDataP x.data0
  post := fun x args r => ⨆ (outOffP : ℕ) (outDataP : ℕ) (off' : List ℕ) (data' : List ℕ),
    let w0 := (x.bagsPre.map List.length).sum
    ⌜args = [x.T.layout.boP, x.T.layout.bbP, x.T.layout.vMapP, x.T.Dt.k,
             outOffP, outDataP, x.bagsPre.length, w0] ∧
      r = w0 + start (cliqBags x.T.Dt) x.T.Dt.k ∧
      off'.length = x.off0.length ∧
      data'.length = x.data0.length ∧
      BagsPrefixWritten (x.bagsPre ++ relabelBags x.T) off' data'⌝ *
    Assn.adj x.T.layout.boP x.T.layout.bbP x.T.Dt.k (cliqBags x.T.Dt) *
    Assn.list x.T.layout.vMapP x.T.vMap *
    Assn.list outOffP off' * Assn.list outDataP data'

theorem combineEmitOneTorsoBags_meets {w : ℕ} {p : Program} {f copyBagP : ℕ}
    (hp : p.procs[f]? = some (combineEmitOneTorsoBags copyBagP))
    (hcopy : Meets w p copyBagP ((combineCopyOneBagSpec w).withCost fun x _ => 50 * (x.hi - x.lo) + 30)) :
    Meets w p f ((combineEmitOneTorsoBagsSpec w).withCost fun x _ =>
      50 * start (cliqBags x.T.Dt) x.T.Dt.k + 90 * x.T.Dt.k + 40) := by
  sep_enter x with hDt hvLen hAd hPre hoffCap hdataCap h1W hOffP hDataP
  wr_set w0 := (x.bagsPre.map List.length).sum
  sep_apply (adj_eq x.T.layout.boP x.T.layout.bbP x.T.Dt.k (cliqBags x.T.Dt)).symm
  sep_step -- w := wordCur
  sep_for (fun u (q : List ℕ × List ℕ × ℕ × ℕ) =>
    (⟨[x.T.layout.boP, x.T.layout.bbP, x.T.layout.vMapP, x.T.Dt.k,
      outOffP, outDataP, x.bagsPre.length, w0,
      w0 + start (cliqBags x.T.Dt) u, u, q.2.2.1, q.2.2.2],
      u ≤ x.T.Dt.k ∧ q.1.length = x.off0.length ∧ q.2.1.length = x.data0.length ∧
        BagsPrefixWritten (x.bagsPre ++ (relabelBags x.T).take u) q.1 q.2.1,
      50 * (start (cliqBags x.T.Dt) x.T.Dt.k - start (cliqBags x.T.Dt) u) + 75 * (x.T.Dt.k - u) + 10,
      [Assn.list x.T.layout.boP (offsets x.T.Dt.k (cliqBags x.T.Dt)),
       Assn.list x.T.layout.bbP (targets x.T.Dt.k (cliqBags x.T.Dt)),
       Assn.list x.T.layout.vMapP x.T.vMap,
       Assn.list outOffP q.1, Assn.list outDataP q.2.1]⟩ : SInv))
    with ⟨offCur, dataCur, lo_r, hi_r⟩
  · have hlo_len := length_offsets x.T.Dt.k (cliqBags x.T.Dt)
    have hlt_len := length_targets x.T.Dt.k (cliqBags x.T.Dt)
    have hO0 : (offsets x.T.Dt.k (cliqBags x.T.Dt))[u]'(by wr_omega) = start (cliqBags x.T.Dt) u := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD (cliqBags x.T.Dt) (by wr_omega)]
    have hO1 : (offsets x.T.Dt.k (cliqBags x.T.Dt))[u + 1]'(by wr_omega) =
        start (cliqBags x.T.Dt) u + (cliqBags x.T.Dt u).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD (cliqBags x.T.Dt) (by wr_omega), start_succ]
    have hsn := start_mono (cliqBags x.T.Dt) (show u + 1 ≤ x.T.Dt.k by wr_omega)
    have hsu := start_succ (cliqBags x.T.Dt) u
    have hslice : ((targets x.T.Dt.k (cliqBags x.T.Dt)).drop (start (cliqBags x.T.Dt) u)).take
        (cliqBags x.T.Dt u).length = cliqBags x.T.Dt u := by
      apply List.ext_getElem
      · simp; wr_omega
      · intro r hr1 hr2
        rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0,
          targets_getD hhi hr2, List.getD_eq_getElem _ 0 hr2]
    have hlv_lt : ∀ j, start (cliqBags x.T.Dt) u ≤ j → j < start (cliqBags x.T.Dt) u + (cliqBags x.T.Dt u).length →
        (targets x.T.Dt.k (cliqBags x.T.Dt)).getD j 0 < x.T.vMap.length := by
      intro j hj1 hj2
      obtain ⟨r, rfl⟩ : ∃ r, j = start (cliqBags x.T.Dt) u + r := ⟨j - start (cliqBags x.T.Dt) u, by wr_omega⟩
      have hr : r < (cliqBags x.T.Dt u).length := by wr_omega
      rw [targets_getD hhi hr, hvLen]
      have hmem : (cliqBags x.T.Dt u).getD r 0 ∈ x.T.Dt.bag u := by
        rw [← mem_cliqBags_iff, List.getD_eq_getElem _ 0 hr]; exact List.getElem_mem hr
      exact hDt.2.2.2.2.1 ⟨u, hhi⟩ _ hmem
    sep_step -- lo := mem[boP + u]
    rw [hO0] at hlo_1; subst hlo_1
    sep_step -- hi := mem[boP + u + 1]
    rw [hO1] at hhi_1; subst hhi_1
    have hlo_le : start (cliqBags x.T.Dt) u ≤ start (cliqBags x.T.Dt) u + (cliqBags x.T.Dt u).length := by wr_omega
    have hhi_le : start (cliqBags x.T.Dt) u + (cliqBags x.T.Dt u).length ≤ (targets x.T.Dt.k (cliqBags x.T.Dt)).length := by wr_omega
    have hcap_copy : w0 + start (cliqBags x.T.Dt) u +
        (start (cliqBags x.T.Dt) u + (cliqBags x.T.Dt u).length - start (cliqBags x.T.Dt) u) ≤ dataCur.length := by wr_omega
    have hbbP_w : x.T.layout.bbP + (targets x.T.Dt.k (cliqBags x.T.Dt)).length < 2 ^ w := by rw [hlt_len]; exact hAd.bbP
    have hvMapP_w : x.T.layout.vMapP + x.T.vMap.length < 2 ^ w := hAd.vMapP
    have hDataP_w : outDataP + dataCur.length < 2 ^ w := by rw [hinv_2]; exact hDataP
    let copyIn : CombineCopyBagIn :=
      { bb := targets x.T.Dt.k (cliqBags x.T.Dt), vMap := x.T.vMap, data0 := dataCur,
        lo := start (cliqBags x.T.Dt) u, hi := start (cliqBags x.T.Dt) u + (cliqBags x.T.Dt u).length,
        wordCur := w0 + start (cliqBags x.T.Dt) u }
    sep_step from copyIn with hdata_l hdata_keep hdata_new hw_eq
    dsimp only [copyIn] at hw_eq hdata_l hdata_keep hdata_new ⊢
    have hw_val : w0 + start (cliqBags x.T.Dt) u +
        (start (cliqBags x.T.Dt) u + (cliqBags x.T.Dt u).length - start (cliqBags x.T.Dt) u) =
        w0 + start (cliqBags x.T.Dt) (u + 1) := by rw [hsu]; wr_omega
    rw [hw_val] at hw_eq; subst hw_eq
    have hoff_idx : x.bagsPre.length + u + 1 < offCur.length := by wr_omega
    sep_step -- mem[outBagOffP + nodeCur + u + 1] := w
    have hsum_pre : ((x.bagsPre ++ (relabelBags x.T).take u).map List.length).sum =
        w0 + start (cliqBags x.T.Dt) u := by
      rw [List.map_append, List.sum_append]
      congr 1
      have htake_rel : ((relabelBags x.T).take u).map List.length =
          (List.range u).map (fun r => (cliqBags x.T.Dt r).length) := by
        apply List.ext_getElem
        · simp [relabelBags_length]; wr_omega
        · intro r hr1 hr2
          have hr_lt : r < u := by simpa using hr2
          simp [relabelBags, List.getElem_take]
      rw [htake_rel]; rfl
    have hlen_pre : (x.bagsPre ++ (relabelBags x.T).take u).length = x.bagsPre.length + u := by
      rw [List.length_append, List.length_take, relabelBags_length, Nat.min_eq_left (by wr_omega)]
    have htake_next : x.bagsPre ++ (relabelBags x.T).take (u + 1) =
        (x.bagsPre ++ (relabelBags x.T).take u) ++ [(cliqBags x.T.Dt u).map (fun v => x.T.vMap.getD v 0)] := by
      rw [List.append_assoc]
      congr 1
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [relabelBags_length]; exact hhi),
        Option.toList_some]
      simp [relabelBags]
    have hbw_next : BagsPrefixWritten (x.bagsPre ++ (relabelBags x.T).take (u + 1))
        (offCur.set (x.bagsPre.length + u + 1) (w0 + start (cliqBags x.T.Dt) (u + 1))) data' := by
      rw [htake_next]
      have hbw := BagsPrefixWritten.append_bag (dataList' := data') hinv_3
        (b := (cliqBags x.T.Dt u).map (fun v => x.T.vMap.getD v 0))
        (by rw [hlen_pre]; exact hoff_idx)
        (by rw [hsum_pre]; exact hdata_keep)
        (by
          rw [hsum_pre, List.length_map]
          have hsub0 : start (cliqBags x.T.Dt) u + (cliqBags x.T.Dt u).length - start (cliqBags x.T.Dt) u =
              (cliqBags x.T.Dt u).length := by wr_omega
          rw [hsub0, hslice] at hdata_new
          exact hdata_new)
      rw [hlen_pre, hsum_pre, List.length_map,
        show w0 + start (cliqBags x.T.Dt) u + (cliqBags x.T.Dt u).length =
          w0 + start (cliqBags x.T.Dt) (u + 1) by wr_omega] at hbw
      exact hbw
    exact hbw_next
  · have htake_full : (relabelBags x.T).take x.T.Dt.k = relabelBags x.T := by
      rw [List.take_of_length_le (by rw [relabelBags_length])]
    rw [htake_full] at hinv_3
    sep_apply (adj_eq x.T.layout.boP x.T.layout.bbP x.T.Dt.k (cliqBags x.T.Dt))
    sep_run
  · simp only [List.take_zero, List.append_nil]
    exact hPre

/-- Phase 3a outer loop: emit relabelled bags for all active internal nodes `t < nodeNext`. -/
wram_def combineEmitTorsoBagsLoop (emitOneP : ℕ)
    (nActiveP, nIsLeafP, tdDescP, outBagOffP, outBagDataP, nodeNext) {
  nodeCur := 0
  wordCur := 0
  t := 0
  while t < nodeNext {
    act := mem[nActiveP + t]
    if act == 1 {
      lf := mem[nIsLeafP + t]
      if lf == 0 {
        dP := mem[tdDescP + t]
        kt := mem[dP + 1]
        boP := mem[dP + 4]
        bbP := mem[dP + 5]
        vMapP := mem[dP + 8]
        wordCur := emitOneP(boP, bbP, vMapP, kt, outBagOffP, outBagDataP, nodeCur, wordCur)
        nodeCur := nodeCur + kt
      }
    }
    t := t + 1
  }
  return wordCur
}

/-- Input bundle for `combineEmitTorsoBagsLoop`. -/
structure CombineEmitTorsoBagsLoopIn where
  G : HGraph ℕ ℕ
  PG : Graph
  k : ℕ
  S : SBDState
  tds : ℕ → TorsoTDData
  off0 : List ℕ
  data0 : List ℕ

def combineEmitTorsoBagsLoopCost (S : SBDState) (tds : ℕ → TorsoTDData) : ℕ :=
  90 * combineIntSum S (fun t => (tds t).tdSize) S.nodeNext + 140 * S.nodeNext + 40

def combineEmitTorsoBagsLoopSpec (w : ℕ) : Spec CombineEmitTorsoBagsLoopIn where
  pre := fun x args => ⨆ (nActP : ℕ) (nLeafP : ℕ) (tdP : ℕ) (outOffP : ℕ) (outDataP : ℕ),
    ⌜args = [nActP, nLeafP, tdP, outOffP, outDataP, x.S.nodeNext] ∧
      CombineMainPre x.G x.PG x.k x.S x.tds ∧
      (∀ t < x.S.nodeNext, combineIsInt x.S t = true → (x.tds t).AddrsOk w) ∧
      x.off0.getD 0 0 = 0 ∧
      combineOffAt x.S x.tds x.S.nodeNext < x.off0.length ∧
      combineTorsoBagWords x.S x.tds x.S.nodeNext ≤ x.data0.length ∧
      1 < 2 ^ w ∧ nActP + x.S.capN < 2 ^ w ∧ nLeafP + x.S.capN < 2 ^ w ∧
      tdP + x.S.nodeNext < 2 ^ w ∧ outOffP + x.off0.length < 2 ^ w ∧
      outDataP + x.data0.length < 2 ^ w⌝ *
    Assn.list nActP x.S.nActive * Assn.list nLeafP x.S.nIsLeaf *
    Assn.list tdP (combineTDDescList x.S x.tds) *
    torsoTDPrefixAssn x.S x.tds x.S.nodeNext *
    Assn.list outOffP x.off0 * Assn.list outDataP x.data0
  post := fun x args r => ⨆ (nActP : ℕ) (nLeafP : ℕ) (tdP : ℕ) (outOffP : ℕ) (outDataP : ℕ)
      (off' : List ℕ) (data' : List ℕ),
    ⌜args = [nActP, nLeafP, tdP, outOffP, outDataP, x.S.nodeNext] ∧
      r = combineTorsoBagWords x.S x.tds x.S.nodeNext ∧
      off'.length = x.off0.length ∧
      data'.length = x.data0.length ∧
      BagsPrefixWritten (combineTorsoBagsPre x.S x.tds x.S.nodeNext) off' data'⌝ *
    Assn.list nActP x.S.nActive * Assn.list nLeafP x.S.nIsLeaf *
    Assn.list tdP (combineTDDescList x.S x.tds) *
    torsoTDPrefixAssn x.S x.tds x.S.nodeNext *
    Assn.list outOffP off' * Assn.list outDataP data'

theorem combineEmitTorsoBagsLoop_meets {w : ℕ} {p : Program} {f emitOneP : ℕ}
    (hp : p.procs[f]? = some (combineEmitTorsoBagsLoop emitOneP))
    (hemit : Meets w p emitOneP ((combineEmitOneTorsoBagsSpec w).withCost fun x _ =>
      50 * start (cliqBags x.T.Dt) x.T.Dt.k + 90 * x.T.Dt.k + 40)) :
    Meets w p f ((combineEmitTorsoBagsLoopSpec w).withCost fun x _ =>
      combineEmitTorsoBagsLoopCost x.S x.tds) := by
  sep_enter x with hPre hTAd hoff0 hoffCap hdataCap h1W hActP hLeafP hTdP hOffP hDataP
  have hVA := hPre.hVA
  have hV := hVA.1
  have hSV := hV.toStructValid
  wr_set totTD := combineIntSum x.S (fun t => (x.tds t).tdSize) x.S.nodeNext
  sep_step; sep_step; sep_step
  sep_while (fun (q : ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[nActP, nLeafP, tdP, outOffP, outDataP, x.S.nodeNext,
       combineOffAt x.S x.tds q.1, combineTorsoBagWords x.S x.tds q.1, q.1,
       q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2],
      q.1 ≤ x.S.nodeNext ∧ q.2.1.length = x.off0.length ∧ q.2.2.1.length = x.data0.length ∧
        BagsPrefixWritten (combineTorsoBagsPre x.S x.tds q.1) q.2.1 q.2.2.1,
      90 * (totTD - combineIntSum x.S (fun t => (x.tds t).tdSize) q.1) + 140 * (x.S.nodeNext - q.1) + 15,
      [Assn.list nActP x.S.nActive, Assn.list nLeafP x.S.nIsLeaf,
       Assn.list tdP (combineTDDescList x.S x.tds),
       torsoTDPrefixAssn x.S x.tds x.S.nodeNext,
       Assn.list outOffP q.2.1, Assn.list outDataP q.2.2.1]⟩ : SInv))
    (fun q => x.S.nodeNext - q.1)
    from (0, x.off0, x.data0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨t, offCur, dataCur, act_r, lf_r, dP_r, kt_r, bo_r, bb_r, vMap_r⟩
  · have ht_cap : t < x.S.capN := lt_of_lt_of_le hcond hV.nodeNext_le
    have hact_len : t < x.S.nActive.length := by rw [hSV.len_nActive]; exact ht_cap
    have hlf_len : t < x.S.nIsLeaf.length := by rw [hSV.len_nIsLeaf]; exact ht_cap
    have htd_len : t < (combineTDDescList x.S x.tds).length := by simp [combineTDDescList, hcond]
    sep_step -- act := mem[nActP + t]
    rw [← List.getD_eq_getElem x.S.nActive 0 hact_len] at hact; subst hact
    sep_step -- if act == 1
    · have hact1 : x.S.nActive.getD t 0 = 1 := hcond_1
      sep_step; sep_step -- seq_assoc; lf := mem[nLeafP + t]
      rw [← List.getD_eq_getElem x.S.nIsLeaf 0 hlf_len] at hlf; subst hlf
      sep_step -- if lf == 0
      · have hlf0 : x.S.nIsLeaf.getD t 0 = 0 := hcond_2
        have hint : combineIsInt x.S t = true := (combineIsInt_eq_true x.S t).mpr ⟨hact1, hlf0⟩
        have ht_mem : t ∈ combineIntNums x.S x.S.nodeNext := (mem_combineIntNums x.S).mpr ⟨hcond, hact1, hlf0⟩
        obtain ⟨_, _, _, hvLen, _, _, _, hDt_lean, _⟩ := hPre.hTorso t ht_mem
        have hsucc_off : combineOffAt x.S x.tds (t + 1) = combineOffAt x.S x.tds t + (x.tds t).Dt.k := by
          rw [combineOffAt_succ, ite_eq_left hint]
        have hsucc_bw : combineTorsoBagWords x.S x.tds (t + 1) =
            combineTorsoBagWords x.S x.tds t + start (cliqBags (x.tds t).Dt) (x.tds t).Dt.k := by
          unfold combineTorsoBagWords; rw [combineIntSum_succ, ite_eq_left hint]
        have hsucc_td : combineIntSum x.S (fun u => (x.tds u).tdSize) (t + 1) =
            combineIntSum x.S (fun u => (x.tds u).tdSize) t + (x.tds t).tdSize := by
          rw [combineIntSum_succ, ite_eq_left hint]
        have hle_off : combineOffAt x.S x.tds (t + 1) ≤ combineOffAt x.S x.tds x.S.nodeNext :=
          combineIntSum_mono x.S _ (by wr_omega)
        have hle_bw : combineTorsoBagWords x.S x.tds (t + 1) ≤ combineTorsoBagWords x.S x.tds x.S.nodeNext :=
          combineIntSum_mono x.S _ (by wr_omega)
        have hle_td : combineIntSum x.S (fun u => (x.tds u).tdSize) (t + 1) ≤ totTD :=
          combineIntSum_mono x.S _ (by wr_omega)
        have hbags_succ : combineTorsoBagsPre x.S x.tds (t + 1) =
            combineTorsoBagsPre x.S x.tds t ++ relabelBags (x.tds t) := by
          unfold combineTorsoBagsPre
          rw [combineIntNums_succ, ite_eq_left hint, List.flatMap_append, List.flatMap_singleton]
        have hdP_val : (combineTDDescList x.S x.tds)[t]'htd_len = (x.tds t).layout.descP := by
          simp [combineTDDescList]
        sep_apply torsoTDPrefixAssn_split x.S x.tds hcond hint
        sep_apply torsoTDAssn_unfold (x.tds t)
        sep_apply torsoTD_descList_eq (x.tds t).layout (x.tds t).Pt.n (x.tds t).Dt.k (x.tds t).Dt.treeEdges.length
        sep_step; sep_step -- seq_assoc; dP := mem[tdP + t]
        rw [hdP_val] at hdP; subst hdP
        sep_step; sep_step -- kt
        try subst kt
        sep_step; sep_step -- boP
        try subst boP
        sep_step; sep_step -- bbP
        try subst bbP
        sep_step; sep_step -- vMapP
        try subst vMapP
        rw [← combineTorsoBagsPre_length x.S x.tds t, ← combineTorsoBagsPre_sum_len x.S x.tds t]
        sep_step -- seq_assoc
        have hDt_td : (x.tds t).Dt.IsTreeDecomposition (x.tds t).Pt := hDt_lean.1
        have hTAdt : (x.tds t).AddrsOk w := hTAd t hcond hint
        have hoff_c : (combineTorsoBagsPre x.S x.tds t).length + (x.tds t).Dt.k < offCur.length := by
          rw [combineTorsoBagsPre_length]; wr_omega
        have hdata_c : ((combineTorsoBagsPre x.S x.tds t).map List.length).sum +
            start (cliqBags (x.tds t).Dt) (x.tds t).Dt.k ≤ dataCur.length := by
          rw [combineTorsoBagsPre_sum_len]; wr_omega
        have hOffP_c : outOffP + offCur.length < 2 ^ w := by rw [hinv_1]; exact hOffP
        have hDataP_c : outDataP + dataCur.length < 2 ^ w := by rw [hinv_2]; exact hDataP
        let emitIn : CombineEmitTorsoBagsIn :=
          { T := x.tds t, bagsPre := combineTorsoBagsPre x.S x.tds t,
            off0 := offCur, data0 := dataCur }
        sep_step from emitIn with hoff_l' hdata_l' hbw' hw_res
        dsimp only [emitIn] at hw_res hoff_l' hdata_l' hbw' ⊢
        rw [combineTorsoBagsPre_sum_len] at hw_res
        rw [combineTorsoBagsPre_length]
        rw [← hsucc_bw] at hw_res
        sep_step -- nodeCur := nodeCur + kt
        rw [← hsucc_off] at hnodeCur
        rw [← hbags_succ] at hbw'
        sep_apply (torsoTD_descList_eq (x.tds t).layout (x.tds t).Pt.n (x.tds t).Dt.k (x.tds t).Dt.treeEdges.length).symm
        sep_apply (torsoTDAssn_unfold (x.tds t)).symm
        sep_apply (torsoTDPrefixAssn_split x.S x.tds hcond hint).symm
        sep_step -- t := t + 1
        rw [hsucc_td]; simp only [TorsoTDData.tdSize]; push_cast; wr_omega
      · have hlf_ne : x.S.nIsLeaf.getD t 0 ≠ 0 := hcond_2
        have hnint : combineIsInt x.S t ≠ true := by
          rw [ne_eq, combineIsInt_eq_true]; exact fun h => hlf_ne h.2
        have h1 : combineOffAt x.S x.tds (t + 1) = combineOffAt x.S x.tds t := by
          rw [combineOffAt_succ, ite_eq_right hnint, Nat.add_zero]
        have h2 : combineTorsoBagWords x.S x.tds (t + 1) = combineTorsoBagWords x.S x.tds t := by
          unfold combineTorsoBagWords; rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
        have h3 : combineIntSum x.S (fun u => (x.tds u).tdSize) (t + 1) =
            combineIntSum x.S (fun u => (x.tds u).tdSize) t := by
          rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
        have h4 : combineTorsoBagsPre x.S x.tds (t + 1) = combineTorsoBagsPre x.S x.tds t := by
          unfold combineTorsoBagsPre; rw [combineIntNums_succ, ite_eq_right hnint, List.append_nil]
        sep_step; sep_step
        rw [← h1, ← h2, ← h3] at *
        rw [h4]; exact hinv_3
    · have hact_ne : x.S.nActive.getD t 0 ≠ 1 := hcond_1
      have hnint : combineIsInt x.S t ≠ true := by
        rw [ne_eq, combineIsInt_eq_true]; exact fun h => hact_ne h.1
      have h1 : combineOffAt x.S x.tds (t + 1) = combineOffAt x.S x.tds t := by
        rw [combineOffAt_succ, ite_eq_right hnint, Nat.add_zero]
      have h2 : combineTorsoBagWords x.S x.tds (t + 1) = combineTorsoBagWords x.S x.tds t := by
        unfold combineTorsoBagWords; rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
      have h3 : combineIntSum x.S (fun u => (x.tds u).tdSize) (t + 1) =
          combineIntSum x.S (fun u => (x.tds u).tdSize) t := by
        rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
      have h4 : combineTorsoBagsPre x.S x.tds (t + 1) = combineTorsoBagsPre x.S x.tds t := by
        unfold combineTorsoBagsPre; rw [combineIntNums_succ, ite_eq_right hnint, List.append_nil]
      sep_step; sep_step
      rw [← h1, ← h2, ← h3] at *
      rw [h4]; exact hinv_3
  · have ht_eq : t = x.S.nodeNext := by wr_omega
    subst ht_eq
    sep_run
  · simp only [combineIntSum_zero, combineEmitTorsoBagsLoopCost]; wr_omega
  · exact BagsPrefixWritten.init hoff0

/-! ## Phase 3b: emitting shifted torso tree edges -/

/-- Copy `teLen` tree-edge pairs from `teP` shifted by `+ offT` into `outEdgeP[edgeWordCur ..)`. -/
wram_def combineEmitOneTorsoEdges (teP, teLen, offT, outEdgeP, edgeWordCur) {
  src := 0
  dst := edgeWordCur
  for i in 0 .. teLen {
    a := mem[teP + src]
    b := mem[teP + src + 1]
    mem[outEdgeP + dst] := offT + a
    mem[outEdgeP + dst + 1] := offT + b
    src := src + 2
    dst := dst + 2
  }
  return dst
}

/-- Input bundle for `combineEmitOneTorsoEdges`. -/
structure CombineEmitTorsoEdgesIn where
  T : TorsoTDData
  offT : ℕ
  edgesPre : List (ℕ × ℕ)
  outEdge0 : List ℕ

lemma edgeCells_append (E₁ E₂ : List (ℕ × ℕ)) :
    edgeCells (E₁ ++ E₂) = edgeCells E₁ ++ edgeCells E₂ := by
  simp [edgeCells]

lemma edgeCells_getD_even (E : List (ℕ × ℕ)) {i : ℕ} (hi : i < E.length) :
    (edgeCells E)[2 * i]'(by rw [length_edgeCells]; wr_omega) = (E[i]'hi).1 := by
  induction E generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => simp [edgeCells]
    | succ i =>
      have hi' : i < es.length := by simpa using hi
      have h2 : 2 * (i + 1) = 2 * i + 2 := by wr_omega
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append]
      exact ih hi'

lemma edgeCells_getD_odd (E : List (ℕ × ℕ)) {i : ℕ} (hi : i < E.length) :
    (edgeCells E)[2 * i + 1]'(by rw [length_edgeCells]; wr_omega) = (E[i]'hi).2 := by
  induction E generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => simp [edgeCells]
    | succ i =>
      have hi' : i < es.length := by simpa using hi
      simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append]
      exact ih hi'

def combineEmitOneTorsoEdgesSpec (w : ℕ) : Spec CombineEmitTorsoEdgesIn where
  pre := fun x args => ⨆ (outEdgeP : ℕ),
    ⌜args = [x.T.layout.teP, x.T.Dt.treeEdges.length, x.offT, outEdgeP, 2 * x.edgesPre.length] ∧
      x.T.Dt.IsTreeDecomposition x.T.Pt ∧
      x.T.AddrsOk w ∧
      x.offT + x.T.Dt.k < 2 ^ w ∧
      2 * (x.edgesPre.length + x.T.Dt.treeEdges.length) ≤ x.outEdge0.length ∧
      x.outEdge0.take (2 * x.edgesPre.length) = edgeCells x.edgesPre ∧
      1 < 2 ^ w ∧ outEdgeP + x.outEdge0.length < 2 ^ w⌝ *
    Assn.list x.T.layout.teP (edgeCells x.T.Dt.treeEdges) *
    Assn.list outEdgeP x.outEdge0
  post := fun x args r => ⨆ (outEdgeP : ℕ) (outEdge' : List ℕ),
    ⌜args = [x.T.layout.teP, x.T.Dt.treeEdges.length, x.offT, outEdgeP, 2 * x.edgesPre.length] ∧
      r = 2 * (x.edgesPre.length + x.T.Dt.treeEdges.length) ∧
      outEdge'.length = x.outEdge0.length ∧
      outEdge'.take (2 * (x.edgesPre.length + x.T.Dt.treeEdges.length)) =
        edgeCells (x.edgesPre ++ shiftTreeEdges x.T x.offT)⌝ *
    Assn.list x.T.layout.teP (edgeCells x.T.Dt.treeEdges) *
    Assn.list outEdgeP outEdge'

theorem combineEmitOneTorsoEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some combineEmitOneTorsoEdges) :
    Meets w p f ((combineEmitOneTorsoEdgesSpec w).withCost fun x _ =>
      80 * x.T.Dt.treeEdges.length + 35) := by
  sep_enter x with hDt hAd hoffW hcap htake0 h1W hOutP
  have hlen_ec : (edgeCells x.T.Dt.treeEdges).length = 2 * x.T.Dt.treeEdges.length := by
    rw [length_edgeCells]; wr_omega
  sep_step; sep_step
  sep_for (fun i (q : List ℕ × ℕ × ℕ) =>
    (⟨[x.T.layout.teP, x.T.Dt.treeEdges.length, x.offT, outEdgeP, 2 * x.edgesPre.length,
      2 * i, 2 * (x.edgesPre.length + i), i, q.2.1, q.2.2],
      i ≤ x.T.Dt.treeEdges.length ∧ q.1.length = x.outEdge0.length ∧
        q.1.take (2 * (x.edgesPre.length + i)) =
          edgeCells (x.edgesPre ++ (shiftTreeEdges x.T x.offT).take i),
      65 * (x.T.Dt.treeEdges.length - i) + 10,
      [Assn.list x.T.layout.teP (edgeCells x.T.Dt.treeEdges), Assn.list outEdgeP q.1]⟩ : SInv))
    with ⟨edgeCur, a_r, b_r⟩
  · have h2i_lt : 2 * i < (edgeCells x.T.Dt.treeEdges).length := by wr_omega
    have h2i1_lt : 2 * i + 1 < (edgeCells x.T.Dt.treeEdges).length := by wr_omega
    have he_mem : x.T.Dt.treeEdges[i]'hhi ∈ x.T.Dt.treeEdges := List.getElem_mem hhi
    have he_val := hDt.1 _ he_mem
    have ha_eq : (edgeCells x.T.Dt.treeEdges)[2 * i]'h2i_lt = (x.T.Dt.treeEdges[i]'hhi).1 :=
      edgeCells_getD_even x.T.Dt.treeEdges hhi
    have hb_eq : (edgeCells x.T.Dt.treeEdges)[2 * i + 1]'h2i1_lt = (x.T.Dt.treeEdges[i]'hhi).2 :=
      edgeCells_getD_odd x.T.Dt.treeEdges hhi
    have hd0_lt : 2 * (x.edgesPre.length + i) < edgeCur.length := by wr_omega
    have hd1_lt : 2 * (x.edgesPre.length + i) + 1 < edgeCur.length := by wr_omega
    sep_step -- a := mem[teP + 2*i]
    rw [ha_eq] at ha; subst ha
    sep_step -- b := mem[teP + 2*i + 1]
    rw [hb_eq] at hb; subst hb
    sep_step -- mem[outEdgeP + dst] := offT + a
    sep_step -- mem[outEdgeP + dst + 1] := offT + b
    sep_step -- src := src + 2
    sep_step -- dst := dst + 2
    have htake_next :
        ((edgeCur.set (2 * (x.edgesPre.length + i)) (x.offT + (x.T.Dt.treeEdges[i]'hhi).1)).set
          (2 * (x.edgesPre.length + i) + 1) (x.offT + (x.T.Dt.treeEdges[i]'hhi).2)).take
          (2 * (x.edgesPre.length + (i + 1))) =
        edgeCells (x.edgesPre ++ (shiftTreeEdges x.T x.offT).take (i + 1)) := by
      wr_set L1 := edgeCur.set (2 * (x.edgesPre.length + i)) (x.offT + (x.T.Dt.treeEdges[i]'hhi).1)
      wr_set L2 := L1.set (2 * (x.edgesPre.length + i) + 1) (x.offT + (x.T.Dt.treeEdges[i]'hhi).2)
      have hlen1 : L1.length = edgeCur.length := List.length_set
      have hlen2 : L2.length = edgeCur.length := by simp [L2, L1]
      have h2next : 2 * (x.edgesPre.length + (i + 1)) = (2 * (x.edgesPre.length + i) + 1) + 1 := by wr_omega
      rw [h2next, List.take_add_one, List.getElem?_eq_getElem (by rw [hlen2]; wr_omega), Option.toList_some,
        List.getElem_set_self (by rw [List.length_set, hlen1]; wr_omega), List.take_set_of_le le_rfl]
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hlen1]; wr_omega), Option.toList_some,
        List.getElem_set_self (by rw [List.length_set]; wr_omega), List.take_set_of_le le_rfl, hinv_2]
      have hshift_take : (shiftTreeEdges x.T x.offT).take (i + 1) =
          (shiftTreeEdges x.T x.offT).take i ++
          [(x.offT + (x.T.Dt.treeEdges[i]'hhi).1, x.offT + (x.T.Dt.treeEdges[i]'hhi).2)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [shiftTreeEdges]; exact hhi),
          Option.toList_some]
        simp [shiftTreeEdges]
      rw [hshift_take, ← List.append_assoc, edgeCells_append]
      simp [edgeCells, List.append_assoc]
    exact htake_next
  · have hfull : (shiftTreeEdges x.T x.offT).take x.T.Dt.treeEdges.length = shiftTreeEdges x.T x.offT := by
      rw [List.take_of_length_le (by simp [shiftTreeEdges])]
    rw [hfull] at hinv_2
    sep_run

/-- Phase 3b outer loop: emit shifted torso tree edges for all active internal nodes `t < nodeNext`. -/
wram_def combineEmitTorsoEdgesLoop (emitEdgesP : ℕ)
    (nActiveP, nIsLeafP, tdDescP, outEdgeP, nodeNext) {
  nodeCur := 0
  edgeWordCur := 0
  t := 0
  while t < nodeNext {
    act := mem[nActiveP + t]
    if act == 1 {
      lf := mem[nIsLeafP + t]
      if lf == 0 {
        dP := mem[tdDescP + t]
        kt := mem[dP + 1]
        teP := mem[dP + 6]
        teLen := mem[dP + 7]
        edgeWordCur := emitEdgesP(teP, teLen, nodeCur, outEdgeP, edgeWordCur)
        nodeCur := nodeCur + kt
      }
    }
    t := t + 1
  }
  return edgeWordCur
}

/-- Input bundle for `combineEmitTorsoEdgesLoop`. -/
structure CombineEmitTorsoEdgesLoopIn where
  G : HGraph ℕ ℕ
  PG : Graph
  k : ℕ
  S : SBDState
  tds : ℕ → TorsoTDData
  outEdge0 : List ℕ

def combineEmitTorsoEdgesLoopCost (S : SBDState) (tds : ℕ → TorsoTDData) : ℕ :=
  80 * combineIntSum S (fun t => (tds t).tdSize) S.nodeNext + 140 * S.nodeNext + 40

def combineEmitTorsoEdgesLoopSpec (w : ℕ) : Spec CombineEmitTorsoEdgesLoopIn where
  pre := fun x args => ⨆ (nActP : ℕ) (nLeafP : ℕ) (tdP : ℕ) (outEdgeP : ℕ),
    ⌜args = [nActP, nLeafP, tdP, outEdgeP, x.S.nodeNext] ∧
      CombineMainPre x.G x.PG x.k x.S x.tds ∧
      (∀ t < x.S.nodeNext, combineIsInt x.S t = true → (x.tds t).AddrsOk w) ∧
      combineOffAt x.S x.tds x.S.nodeNext < 2 ^ w ∧
      2 * combineTorsoEdgeCount x.S x.tds x.S.nodeNext ≤ x.outEdge0.length ∧
      1 < 2 ^ w ∧ nActP + x.S.capN < 2 ^ w ∧ nLeafP + x.S.capN < 2 ^ w ∧
      tdP + x.S.nodeNext < 2 ^ w ∧ outEdgeP + x.outEdge0.length < 2 ^ w⌝ *
    Assn.list nActP x.S.nActive * Assn.list nLeafP x.S.nIsLeaf *
    Assn.list tdP (combineTDDescList x.S x.tds) *
    torsoTDPrefixAssn x.S x.tds x.S.nodeNext *
    Assn.list outEdgeP x.outEdge0
  post := fun x args r => ⨆ (nActP : ℕ) (nLeafP : ℕ) (tdP : ℕ) (outEdgeP : ℕ) (outEdge' : List ℕ),
    ⌜args = [nActP, nLeafP, tdP, outEdgeP, x.S.nodeNext] ∧
      r = 2 * combineTorsoEdgeCount x.S x.tds x.S.nodeNext ∧
      outEdge'.length = x.outEdge0.length ∧
      outEdge'.take (2 * combineTorsoEdgeCount x.S x.tds x.S.nodeNext) =
        edgeCells (combineTorsoEdgesPre x.S x.tds x.S.nodeNext)⌝ *
    Assn.list nActP x.S.nActive * Assn.list nLeafP x.S.nIsLeaf *
    Assn.list tdP (combineTDDescList x.S x.tds) *
    torsoTDPrefixAssn x.S x.tds x.S.nodeNext *
    Assn.list outEdgeP outEdge'

theorem combineEmitTorsoEdgesLoop_meets {w : ℕ} {p : Program} {f emitEdgesP : ℕ}
    (hp : p.procs[f]? = some (combineEmitTorsoEdgesLoop emitEdgesP))
    (hemit : Meets w p emitEdgesP ((combineEmitOneTorsoEdgesSpec w).withCost fun x _ =>
      80 * x.T.Dt.treeEdges.length + 35)) :
    Meets w p f ((combineEmitTorsoEdgesLoopSpec w).withCost fun x _ =>
      combineEmitTorsoEdgesLoopCost x.S x.tds) := by
  sep_enter x with hPre hTAd hOffW hcap h1W hActP hLeafP hTdP hOutP
  have hVA := hPre.hVA
  have hV := hVA.1
  have hSV := hV.toStructValid
  wr_set totTD := combineIntSum x.S (fun t => (x.tds t).tdSize) x.S.nodeNext
  sep_step; sep_step; sep_step
  sep_while (fun (q : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[nActP, nLeafP, tdP, outEdgeP, x.S.nodeNext,
       combineOffAt x.S x.tds q.1, 2 * combineTorsoEdgeCount x.S x.tds q.1, q.1,
       q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2],
      q.1 ≤ x.S.nodeNext ∧ q.2.1.length = x.outEdge0.length ∧
        q.2.1.take (2 * combineTorsoEdgeCount x.S x.tds q.1) =
          edgeCells (combineTorsoEdgesPre x.S x.tds q.1),
      80 * (totTD - combineIntSum x.S (fun t => (x.tds t).tdSize) q.1) + 140 * (x.S.nodeNext - q.1) + 15,
      [Assn.list nActP x.S.nActive, Assn.list nLeafP x.S.nIsLeaf,
       Assn.list tdP (combineTDDescList x.S x.tds),
       torsoTDPrefixAssn x.S x.tds x.S.nodeNext,
       Assn.list outEdgeP q.2.1]⟩ : SInv))
    (fun q => x.S.nodeNext - q.1)
    from (0, x.outEdge0, 0, 0, 0, 0, 0, 0)
    with ⟨t, edgeCur, act_r, lf_r, dP_r, kt_r, teP_r, teLen_r⟩
  · have ht_cap : t < x.S.capN := lt_of_lt_of_le hcond hV.nodeNext_le
    have hact_len : t < x.S.nActive.length := by rw [hSV.len_nActive]; exact ht_cap
    have hlf_len : t < x.S.nIsLeaf.length := by rw [hSV.len_nIsLeaf]; exact ht_cap
    have htd_len : t < (combineTDDescList x.S x.tds).length := by simp [combineTDDescList, hcond]
    sep_step -- act := mem[nActP + t]
    rw [← List.getD_eq_getElem x.S.nActive 0 hact_len] at hact; subst hact
    sep_step -- if act == 1
    · have hact1 : x.S.nActive.getD t 0 = 1 := hcond_1
      sep_step; sep_step -- seq_assoc; lf := mem[nLeafP + t]
      rw [← List.getD_eq_getElem x.S.nIsLeaf 0 hlf_len] at hlf; subst hlf
      sep_step -- if lf == 0
      · have hlf0 : x.S.nIsLeaf.getD t 0 = 0 := hcond_2
        have hint : combineIsInt x.S t = true := (combineIsInt_eq_true x.S t).mpr ⟨hact1, hlf0⟩
        have ht_mem : t ∈ combineIntNums x.S x.S.nodeNext := (mem_combineIntNums x.S).mpr ⟨hcond, hact1, hlf0⟩
        obtain ⟨_, _, _, _, _, _, _, hDt_lean, _⟩ := hPre.hTorso t ht_mem
        have hsucc_off : combineOffAt x.S x.tds (t + 1) = combineOffAt x.S x.tds t + (x.tds t).Dt.k := by
          rw [combineOffAt_succ, ite_eq_left hint]
        have hsucc_ec : combineTorsoEdgeCount x.S x.tds (t + 1) =
            combineTorsoEdgeCount x.S x.tds t + (x.tds t).Dt.treeEdges.length := by
          unfold combineTorsoEdgeCount; rw [combineIntSum_succ, ite_eq_left hint]
        have hsucc_td : combineIntSum x.S (fun u => (x.tds u).tdSize) (t + 1) =
            combineIntSum x.S (fun u => (x.tds u).tdSize) t + (x.tds t).tdSize := by
          rw [combineIntSum_succ, ite_eq_left hint]
        have hle_off : combineOffAt x.S x.tds (t + 1) ≤ combineOffAt x.S x.tds x.S.nodeNext :=
          combineIntSum_mono x.S _ (by wr_omega)
        have hle_ec : combineTorsoEdgeCount x.S x.tds (t + 1) ≤ combineTorsoEdgeCount x.S x.tds x.S.nodeNext :=
          combineIntSum_mono x.S _ (by wr_omega)
        have hle_td : combineIntSum x.S (fun u => (x.tds u).tdSize) (t + 1) ≤ totTD :=
          combineIntSum_mono x.S _ (by wr_omega)
        have hedges_succ : combineTorsoEdgesPre x.S x.tds (t + 1) =
            combineTorsoEdgesPre x.S x.tds t ++ shiftTreeEdges (x.tds t) (combineOffAt x.S x.tds t) := by
          unfold combineTorsoEdgesPre
          rw [combineIntNums_succ, ite_eq_left hint, List.flatMap_append, List.flatMap_singleton]
        have hdP_val : (combineTDDescList x.S x.tds)[t]'htd_len = (x.tds t).layout.descP := by
          simp [combineTDDescList]
        sep_apply torsoTDPrefixAssn_split x.S x.tds hcond hint
        sep_apply torsoTDAssn_unfold (x.tds t)
        sep_apply torsoTD_descList_eq (x.tds t).layout (x.tds t).Pt.n (x.tds t).Dt.k (x.tds t).Dt.treeEdges.length
        sep_step; sep_step -- dP
        rw [hdP_val] at hdP; subst hdP
        sep_step; sep_step -- kt
        try subst kt
        sep_step; sep_step -- teP
        try subst teP
        sep_step; sep_step -- teLen
        try subst teLen
        rw [← combineTorsoEdgesPre_length x.S x.tds t]
        sep_step -- seq_assoc
        have hDt_td : (x.tds t).Dt.IsTreeDecomposition (x.tds t).Pt := hDt_lean.1
        have hTAdt : (x.tds t).AddrsOk w := hTAd t hcond hint
        have hoff_w : combineOffAt x.S x.tds t + (x.tds t).Dt.k < 2 ^ w := by wr_omega
        have hedge_c : 2 * ((combineTorsoEdgesPre x.S x.tds t).length + (x.tds t).Dt.treeEdges.length) ≤
            edgeCur.length := by rw [combineTorsoEdgesPre_length]; wr_omega
        have htake_c : edgeCur.take (2 * (combineTorsoEdgesPre x.S x.tds t).length) =
            edgeCells (combineTorsoEdgesPre x.S x.tds t) := by rw [combineTorsoEdgesPre_length]; exact hinv_2
        have hOutP_c : outEdgeP + edgeCur.length < 2 ^ w := by rw [hinv_1]; exact hOutP
        let emitEIn : CombineEmitTorsoEdgesIn :=
          { T := x.tds t, offT := combineOffAt x.S x.tds t,
            edgesPre := combineTorsoEdgesPre x.S x.tds t, outEdge0 := edgeCur }
        sep_step from emitEIn with hedge_l' htake' hew_res
        dsimp only [emitEIn] at hew_res hedge_l' htake' ⊢
        rw [combineTorsoEdgesPre_length, ← hsucc_ec] at hew_res htake'
        rw [← hedges_succ] at htake'
        sep_step -- nodeCur := nodeCur + kt
        rw [← hsucc_off] at hnodeCur
        sep_apply (torsoTD_descList_eq (x.tds t).layout (x.tds t).Pt.n (x.tds t).Dt.k (x.tds t).Dt.treeEdges.length).symm
        sep_apply (torsoTDAssn_unfold (x.tds t)).symm
        sep_apply (torsoTDPrefixAssn_split x.S x.tds hcond hint).symm
        sep_step -- t := t + 1
        rw [hsucc_td]; simp only [TorsoTDData.tdSize]; push_cast; wr_omega
      · have hlf_ne : x.S.nIsLeaf.getD t 0 ≠ 0 := hcond_2
        have hnint : combineIsInt x.S t ≠ true := by
          rw [ne_eq, combineIsInt_eq_true]; exact fun h => hlf_ne h.2
        have h1 : combineOffAt x.S x.tds (t + 1) = combineOffAt x.S x.tds t := by
          rw [combineOffAt_succ, ite_eq_right hnint, Nat.add_zero]
        have h2 : combineTorsoEdgeCount x.S x.tds (t + 1) = combineTorsoEdgeCount x.S x.tds t := by
          unfold combineTorsoEdgeCount; rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
        have h3 : combineIntSum x.S (fun u => (x.tds u).tdSize) (t + 1) =
            combineIntSum x.S (fun u => (x.tds u).tdSize) t := by
          rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
        have h4 : combineTorsoEdgesPre x.S x.tds (t + 1) = combineTorsoEdgesPre x.S x.tds t := by
          unfold combineTorsoEdgesPre; rw [combineIntNums_succ, ite_eq_right hnint, List.append_nil]
        sep_step; sep_step
    · have hact_ne : x.S.nActive.getD t 0 ≠ 1 := hcond_1
      have hnint : combineIsInt x.S t ≠ true := by
        rw [ne_eq, combineIsInt_eq_true]; exact fun h => hact_ne h.1
      have h1 : combineOffAt x.S x.tds (t + 1) = combineOffAt x.S x.tds t := by
        rw [combineOffAt_succ, ite_eq_right hnint, Nat.add_zero]
      have h2 : combineTorsoEdgeCount x.S x.tds (t + 1) = combineTorsoEdgeCount x.S x.tds t := by
        unfold combineTorsoEdgeCount; rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
      have h3 : combineIntSum x.S (fun u => (x.tds u).tdSize) (t + 1) =
          combineIntSum x.S (fun u => (x.tds u).tdSize) t := by
        rw [combineIntSum_succ, ite_eq_right hnint, Nat.add_zero]
      have h4 : combineTorsoEdgesPre x.S x.tds (t + 1) = combineTorsoEdgesPre x.S x.tds t := by
        unfold combineTorsoEdgesPre; rw [combineIntNums_succ, ite_eq_right hnint, List.append_nil]
      sep_step; sep_step
  · have ht_eq : t = x.S.nodeNext := by wr_omega
    subst ht_eq
    sep_run
  · simp only [combineIntSum_zero, combineEmitTorsoEdgesLoopCost]; wr_omega

/-! ## Phase 4: emitting internal adhesion bags and adhesion edges -/

/-- Copy one adhesion SLL starting at `head` directly into `outBagData[wordCur ..)` and return
`wordCur + slots.length`. -/
wram_def combineCopyAdhBag (aVertP, aNextP, head, outBagDataP, wordCur) {
  s := head
  w := wordCur
  while 0 < s {
    gv := mem[aVertP + s]
    mem[outBagDataP + w] := gv
    w := w + 1
    s := mem[aNextP + s]
  }
  return w
}

/-- Input bundle for `combineCopyAdhBag`. -/
structure CombineCopyAdhBagIn where
  aVert : List ℕ
  aNext : List ℕ
  head : ℕ
  slots : List ℕ
  data0 : List ℕ
  wordCur : ℕ

def combineCopyAdhBagSpec (w : ℕ) : Spec CombineCopyAdhBagIn where
  pre := fun x args => ⨆ (aVertP : ℕ) (aNextP : ℕ) (dataP : ℕ),
    ⌜args = [aVertP, aNextP, x.head, dataP, x.wordCur] ∧
      ValidSLL x.head x.aNext x.aVert.length x.slots ∧
      x.aNext.length = x.aVert.length ∧
      x.wordCur + x.slots.length ≤ x.data0.length ∧
      1 < 2 ^ w ∧ aVertP + x.aVert.length < 2 ^ w ∧
      aNextP + x.aNext.length < 2 ^ w ∧ dataP + x.data0.length < 2 ^ w⌝ *
    Assn.list aVertP x.aVert * Assn.list aNextP x.aNext * Assn.list dataP x.data0
  post := fun x args r => ⨆ (aVertP : ℕ) (aNextP : ℕ) (dataP : ℕ) (data' : List ℕ),
    ⌜args = [aVertP, aNextP, x.head, dataP, x.wordCur] ∧
      r = x.wordCur + x.slots.length ∧
      data'.length = x.data0.length ∧
      data'.take x.wordCur = x.data0.take x.wordCur ∧
      (data'.drop x.wordCur).take x.slots.length =
        x.slots.map (fun s => x.aVert.getD s 0)⌝ *
    Assn.list aVertP x.aVert * Assn.list aNextP x.aNext * Assn.list dataP data'

theorem combineCopyAdhBag_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some combineCopyAdhBag) :
    Meets w p f ((combineCopyAdhBagSpec w).withCost fun x _ => 40 * x.slots.length + 25) := by
  sep_enter x with hSLL hlenA hcap h1W hA1 hA2 hA3
  sep_step; sep_step
  sep_while (fun (q : ℕ × List ℕ × ℕ) =>
    (⟨[aVertP, aNextP, x.head, dataP, x.wordCur,
        if q.1 < x.slots.length then x.slots.getD q.1 0 else 0, x.wordCur + q.1, q.2.2],
      q.1 ≤ x.slots.length ∧ q.2.1.length = x.data0.length ∧
        q.2.1.take x.wordCur = x.data0.take x.wordCur ∧
        (q.2.1.drop x.wordCur).take q.1 = (x.slots.take q.1).map (fun s => x.aVert.getD s 0),
      40 * (x.slots.length - q.1) + 10,
      [Assn.list aVertP x.aVert, Assn.list aNextP x.aNext, Assn.list dataP q.2.1]⟩ : SInv))
    (fun q => x.slots.length - q.1)
    from (0, x.data0, 0) with ⟨i, dataCur, gv_r⟩
  · have hi_lt : i < x.slots.length := by
      by_contra hge; rw [ite_eq_right hge] at hcond; wr_omega
    rw [ite_eq_left hi_lt]
    wr_set s := x.slots.getD i 0
    have hs_mem : s ∈ x.slots := by
      dsimp only [s]; rw [List.getD_eq_getElem x.slots 0 hi_lt]; exact List.getElem_mem hi_lt
    have hs_bd := hSLL.bounds s hs_mem
    have hs_ltV : s < x.aVert.length := hs_bd.2
    have hs_ltN : s < x.aNext.length := by wr_omega
    have hgv_eq : x.aVert[s]'hs_ltV = x.aVert.getD s 0 := (List.getD_eq_getElem _ 0 hs_ltV).symm
    have hnxt_eq : x.aNext[s]'hs_ltN = if i + 1 < x.slots.length then x.slots.getD (i + 1) 0 else 0 := by
      rw [← List.getD_eq_getElem x.aNext 0 hs_ltN]
      by_cases hnext : i + 1 < x.slots.length
      · rw [ite_eq_left hnext]
        have hstep := hSLL.step i hnext
        dsimp only [s]; rw [List.getD_eq_getElem x.slots 0 hi_lt, List.getD_eq_getElem x.slots 0 hnext]; exact hstep
      · rw [ite_eq_right hnext]
        have hne : x.slots ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
        have hlast : x.slots.getLast hne = s := by
          rw [List.getLast_eq_getElem]; dsimp only [s]; rw [List.getD_eq_getElem x.slots 0 hi_lt]; congr 1; wr_omega
        rw [← hlast]; exact hSLL.last_zero hne
    have hw_lt : x.wordCur + i < dataCur.length := by wr_omega
    sep_step -- gv := mem[aVertP + s]
    rw [hgv_eq] at hgv; subst hgv
    sep_step -- mem[dataP + w] := gv
    sep_step -- w := w + 1
    sep_step -- s := mem[aNextP + s]
    have hkeep : (dataCur.set (x.wordCur + i) (x.aVert.getD s 0)).take x.wordCur =
        x.data0.take x.wordCur := by
      rw [List.take_set_of_le (by wr_omega), hinv_2]
    have hseg : ((dataCur.set (x.wordCur + i) (x.aVert.getD s 0)).drop x.wordCur).take (i + 1) =
        (x.slots.take (i + 1)).map (fun s => x.aVert.getD s 0) := by
      rw [List.drop_set, ite_eq_right (by wr_omega : ¬ x.wordCur + i < x.wordCur), Nat.add_sub_cancel_left]
      have hlen_d : i < (dataCur.drop x.wordCur).length := by simp; wr_omega
      have hset_len : i < ((dataCur.drop x.wordCur).set i (x.aVert.getD s 0)).length := by
        rw [List.length_set]; exact hlen_d
      rw [List.take_add_one, List.getElem?_eq_getElem hset_len, List.getElem_set_self hset_len,
        Option.toList_some, List.take_set_of_le le_rfl, hinv_3]
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
        List.map_append, List.map_singleton]
      congr 2; dsimp only [s]; rw [List.getD_eq_getElem x.slots 0 hi_lt]
    rw [hnxt_eq] at *
    sep_exists (i + 1, dataCur.set (x.wordCur + i) (x.aVert.getD s 0), x.aVert.getD s 0)
  · have hi_eq : i = x.slots.length := by
      by_contra hne
      have hlt : i < x.slots.length := by wr_omega
      rw [ite_eq_left hlt] at hcond
      have hs_mem : x.slots.getD i 0 ∈ x.slots := by
        rw [List.getD_eq_getElem x.slots 0 hlt]; exact List.getElem_mem hlt
      have := (hSLL.bounds _ hs_mem).1; wr_omega
    subst hi_eq
    have hfull : (dataCur.drop x.wordCur).take x.slots.length = x.slots.map (fun s => x.aVert.getD s 0) := by
      simpa [List.take_length] using hinv_3
    sep_run
  · have hhead : x.head = if 0 < x.slots.length then x.slots.getD 0 0 else 0 := by
      have hh := hSLL.head_eq
      rcases hslots : x.slots with _ | ⟨hd, tl⟩
      · simp [hh, hslots]
      · simp [hh, hslots]
    rw [← hhead]

/-- Phase 4: scan `te = 1 .. teNext - 1`, emitting one adhesion node `α_{te}` and two attachment
edges `(α_{te}, attHalf[2*te])`, `(α_{te}, attHalf[2*te+1])` for each active internal edge `te`.
Returns total node count `K' = N_bag + |E_int|`. -/
wram_def combineEmitAdhLoop (copyAdhP : ℕ)
    (nIsLeafP, teActiveP, teAdhHeadP, hNodeP, aVertP, aNextP, attHalfP,
     outBagOffP, outBagDataP, outEdgeP, teNext, nBag, wordCur0, edgeWordCur0) {
  nodeCur := nBag
  wordCur := wordCur0
  edgeWordCur := edgeWordCur0
  te := 1
  while te < teNext {
    act := mem[teActiveP + te]
    if act == 1 {
      h0 := te + te
      u := mem[hNodeP + h0]
      v := mem[hNodeP + h0 + 1]
      ulf := mem[nIsLeafP + u]
      if ulf == 0 {
        vlf := mem[nIsLeafP + v]
        if vlf == 0 {
          head := mem[teAdhHeadP + te]
          wordCur := copyAdhP(aVertP, aNextP, head, outBagDataP, wordCur)
          mem[outBagOffP + nodeCur + 1] := wordCur
          c1 := mem[attHalfP + h0]
          c2 := mem[attHalfP + h0 + 1]
          mem[outEdgeP + edgeWordCur] := nodeCur
          mem[outEdgeP + edgeWordCur + 1] := c1
          mem[outEdgeP + edgeWordCur + 2] := nodeCur
          mem[outEdgeP + edgeWordCur + 3] := c2
          edgeWordCur := edgeWordCur + 4
          nodeCur := nodeCur + 1
        }
      }
    }
    te := te + 1
  }
  return nodeCur
}

/-- Input bundle for `combineEmitAdhLoop`. -/
structure CombineEmitAdhLoopIn where
  G : HGraph ℕ ℕ
  PG : Graph
  k : ℕ
  S : SBDState
  tds : ℕ → TorsoTDData
  attHalf : List ℕ
  off0 : List ℕ
  data0 : List ℕ
  edge0 : List ℕ

def combineEmitAdhLoopCost (S : SBDState) : ℕ :=
  40 * combineAdhBagWords S S.teNext + 200 * S.teNext + 45

def combineEmitAdhLoopSpec (w : ℕ) : Spec CombineEmitAdhLoopIn where
  pre := fun x args =>
    ⨆ (nLeafP : ℕ) (teActP : ℕ) (teHeadP : ℕ) (hNodeP : ℕ) (aVertP : ℕ) (aNextP : ℕ)
      (attHalfP : ℕ) (outOffP : ℕ) (outDataP : ℕ) (outEdgeP : ℕ),
    ⌜args = [nLeafP, teActP, teHeadP, hNodeP, aVertP, aNextP, attHalfP,
             outOffP, outDataP, outEdgeP, x.S.teNext,
             combineOffAt x.S x.tds x.S.nodeNext,
             combineTorsoBagWords x.S x.tds x.S.nodeNext,
             2 * combineTorsoEdgeCount x.S x.tds x.S.nodeNext] ∧
      CombineMainPre x.G x.PG x.k x.S x.tds ∧
      CombineAttOk x.S x.tds x.attHalf ∧
      1 ≤ x.S.teNext ∧
      2 * x.S.teNext ≤ x.attHalf.length ∧
      x.off0.length = combineOutNodes x.S x.tds + 1 ∧
      x.data0.length = combineOutBagWords x.S x.tds ∧
      x.edge0.length = 2 * combineOutEdgeCount x.S x.tds ∧
      BagsPrefixWritten (combineTorsoBagsPre x.S x.tds x.S.nodeNext) x.off0 x.data0 ∧
      x.edge0.take (2 * combineTorsoEdgeCount x.S x.tds x.S.nodeNext) =
        edgeCells (combineTorsoEdgesPre x.S x.tds x.S.nodeNext) ∧
      combineOutNodes x.S x.tds < 2 ^ w ∧
      1 < 2 ^ w ∧
      nLeafP + x.S.capN < 2 ^ w ∧ teActP + x.S.capTE < 2 ^ w ∧
      teHeadP + x.S.capTE < 2 ^ w ∧ hNodeP + 2 * x.S.capTE < 2 ^ w ∧
      aVertP + x.S.capA < 2 ^ w ∧ aNextP + x.S.capA < 2 ^ w ∧
      attHalfP + x.attHalf.length < 2 ^ w ∧
      outOffP + x.off0.length < 2 ^ w ∧
      outDataP + x.data0.length < 2 ^ w ∧
      outEdgeP + x.edge0.length < 2 ^ w⌝ *
    Assn.list nLeafP x.S.nIsLeaf * Assn.list teActP x.S.teActive *
    Assn.list teHeadP x.S.teAdhHead * Assn.list hNodeP x.S.hNode *
    Assn.list aVertP x.S.aVert * Assn.list aNextP x.S.aNext *
    Assn.list attHalfP x.attHalf *
    Assn.list outOffP x.off0 * Assn.list outDataP x.data0 * Assn.list outEdgeP x.edge0
  post := fun x args r =>
    ⨆ (nLeafP : ℕ) (teActP : ℕ) (teHeadP : ℕ) (hNodeP : ℕ) (aVertP : ℕ) (aNextP : ℕ)
      (attHalfP : ℕ) (outOffP : ℕ) (outDataP : ℕ) (outEdgeP : ℕ),
    let D' := combineOutTD x.S x.tds x.attHalf
    ⌜args = [nLeafP, teActP, teHeadP, hNodeP, aVertP, aNextP, attHalfP,
             outOffP, outDataP, outEdgeP, x.S.teNext,
             combineOffAt x.S x.tds x.S.nodeNext,
             combineTorsoBagWords x.S x.tds x.S.nodeNext,
             2 * combineTorsoEdgeCount x.S x.tds x.S.nodeNext] ∧
      r = D'.k⌝ *
    Assn.list nLeafP x.S.nIsLeaf * Assn.list teActP x.S.teActive *
    Assn.list teHeadP x.S.teAdhHead * Assn.list hNodeP x.S.hNode *
    Assn.list aVertP x.S.aVert * Assn.list aNextP x.S.aNext *
    Assn.list attHalfP x.attHalf *
    Assn.adj outOffP outDataP D'.k (cliqBags D') *
    Assn.list outEdgeP (edgeCells D'.treeEdges)

private lemma combineIntTENums_one (S : SBDState) : combineIntTENums S 1 = [] := by
  simp [combineIntTENums, List.range_succ, combineIsIntTE]

private lemma combineAdhEdgesPre_succ (S : SBDState) (tds : ℕ → TorsoTDData)
    (attHalf : List ℕ) (m : ℕ) (hm : combineIsIntTE S m = true) :
    combineAdhEdgesPre S tds attHalf (m + 1) =
      combineAdhEdgesPre S tds attHalf m ++
      [(combineOffAt S tds S.nodeNext + (combineIntTENums S m).length, attHalf.getD (2 * m) 0),
       (combineOffAt S tds S.nodeNext + (combineIntTENums S m).length, attHalf.getD (2 * m + 1) 0)] := by
  unfold combineAdhEdgesPre
  rw [combineIntTENums_succ, ite_eq_left hm, List.zipIdx_append, List.zipIdx_singleton,
    Nat.zero_add, List.flatMap_append, List.flatMap_singleton]

set_option maxHeartbeats 800000 in
theorem combineEmitAdhLoop_meets {w : ℕ} {p : Program} {f copyAdhP : ℕ}
    (hp : p.procs[f]? = some (combineEmitAdhLoop copyAdhP))
    (hcopy : Meets w p copyAdhP ((combineCopyAdhBagSpec w).withCost fun x _ => 40 * x.slots.length + 25)) :
    Meets w p f ((combineEmitAdhLoopSpec w).withCost fun x _ => combineEmitAdhLoopCost x.S) := by
  sep_enter x with hPre hAtt hte1 hattLen hoffLen hdataLen hedgeLen hbw0 hedge0 hOutW h1W
    hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9 hA10
  have hVA := hPre.hVA
  have hV := hVA.1
  have hSV := hV.toStructValid
  wr_set nBag := combineOffAt x.S x.tds x.S.nodeNext
  wr_set bw0 := combineTorsoBagWords x.S x.tds x.S.nodeNext
  wr_set ec0 := combineTorsoEdgeCount x.S x.tds x.S.nodeNext
  wr_set totAdh := combineAdhBagWords x.S x.S.teNext
  sep_step; sep_step; sep_step; sep_step
  sep_while (fun (q : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[nLeafP, teActP, teHeadP, hNodeP, aVertP, aNextP, attHalfP,
       outOffP, outDataP, outEdgeP, x.S.teNext, nBag, bw0, 2 * ec0,
       nBag + (combineIntTENums x.S q.1).length,
       bw0 + combineAdhBagWords x.S q.1,
       2 * (ec0 + 2 * (combineIntTENums x.S q.1).length), q.1,
       q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.1,
       q.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2],
      1 ≤ q.1 ∧ q.1 ≤ x.S.teNext ∧
        q.2.1.length = x.off0.length ∧ q.2.2.1.length = x.data0.length ∧
        q.2.2.2.1.length = x.edge0.length ∧
        BagsPrefixWritten (combineTorsoBagsPre x.S x.tds x.S.nodeNext ++ combineAdhBagsPre x.S q.1)
          q.2.1 q.2.2.1 ∧
        q.2.2.2.1.take (2 * (ec0 + 2 * (combineIntTENums x.S q.1).length)) =
          edgeCells (combineTorsoEdgesPre x.S x.tds x.S.nodeNext ++
            combineAdhEdgesPre x.S x.tds x.attHalf q.1),
      40 * (totAdh - combineAdhBagWords x.S q.1) + 200 * (x.S.teNext - q.1) + 15,
      [Assn.list nLeafP x.S.nIsLeaf, Assn.list teActP x.S.teActive,
       Assn.list teHeadP x.S.teAdhHead, Assn.list hNodeP x.S.hNode,
       Assn.list aVertP x.S.aVert, Assn.list aNextP x.S.aNext,
       Assn.list attHalfP x.attHalf,
       Assn.list outOffP q.2.1, Assn.list outDataP q.2.2.1, Assn.list outEdgeP q.2.2.2.1]⟩ : SInv))
    (fun q => x.S.teNext - q.1)
    from (1, x.off0, x.data0, x.edge0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨te, offCur, dataCur, edgeCur, act_r, h0_r, u_r, v_r, ulf_r, vlf_r, head_r, c1_r, c2_r⟩
  · have hte_cap : te < x.S.capTE := lt_of_lt_of_le hcond hV.teNext_le
    have hact_len : te < x.S.teActive.length := by rw [hSV.len_teActive]; exact hte_cap
    sep_step -- act := mem[teActP + te]
    rw [← List.getD_eq_getElem x.S.teActive 0 hact_len] at hact; subst hact
    sep_step -- if act == 1
    · have hact1 : x.S.teActive.getD te 0 = 1 := hcond_1
      have hte_act : x.S.isActiveTE te := ⟨hinv, hcond, hact1⟩
      obtain ⟨hu_lt, hu_act, hv_lt, hv_act, _, _, _, _, _⟩ := hV.te_valid te hte_act
      have h2te_lt : te + te < x.S.hNode.length := by rw [hSV.len_hNode]; wr_omega
      have h2te1_lt : te + te + 1 < x.S.hNode.length := by rw [hSV.len_hNode]; wr_omega
      have h2te_eq : te + te = 2 * te := by wr_omega
      have hu_eq : x.S.hNode[te + te]'h2te_lt = x.S.hNode.getD (2 * te) 0 := by
        rw [← List.getD_eq_getElem _ 0 h2te_lt, h2te_eq]
      have hv_eq : x.S.hNode[te + te + 1]'h2te1_lt = x.S.hNode.getD (2 * te + 1) 0 := by
        rw [← List.getD_eq_getElem _ 0 h2te1_lt, h2te_eq]
      have hu_lf_lt : x.S.hNode.getD (2 * te) 0 < x.S.nIsLeaf.length := by
        rw [hSV.len_nIsLeaf]; exact lt_of_lt_of_le hu_lt hV.nodeNext_le
      have hv_lf_lt : x.S.hNode.getD (2 * te + 1) 0 < x.S.nIsLeaf.length := by
        rw [hSV.len_nIsLeaf]; exact lt_of_lt_of_le hv_lt hV.nodeNext_le
      sep_step; sep_step -- seq_assoc; h0 := te + te
      sep_step; sep_step -- u := mem[hNodeP + h0]
      rw [hu_eq] at hu; subst hu
      sep_step; sep_step -- v := mem[hNodeP + h0 + 1]
      rw [hv_eq] at hv; subst hv
      sep_step; sep_step -- ulf := mem[nIsLeafP + u]
      rw [← List.getD_eq_getElem x.S.nIsLeaf 0 hu_lf_lt] at hulf; subst hulf
      sep_step -- if ulf == 0
      · have hulf0 : x.S.nIsLeaf.getD (x.S.hNode.getD (2 * te) 0) 0 = 0 := hcond_2
        sep_step; sep_step -- vlf := mem[nIsLeafP + v]
        rw [← List.getD_eq_getElem x.S.nIsLeaf 0 hv_lf_lt] at hvlf; subst hvlf
        sep_step -- if vlf == 0
        · have hvlf0 : x.S.nIsLeaf.getD (x.S.hNode.getD (2 * te + 1) 0) 0 = 0 := hcond_3
          have hint : combineIsIntTE x.S te = true :=
            (combineIsIntTE_eq_true x.S te).mpr ⟨hinv, hact1, hulf0, hvlf0⟩
          have hsll := hV.adh_sll te hte_act
          have hte_head_lt : te < x.S.teAdhHead.length := by rw [hSV.len_teAdhHead]; exact hte_cap
          have hhead_eq : x.S.teAdhHead[te]'hte_head_lt = x.S.teAdhHead.getD te 0 :=
            (List.getD_eq_getElem _ 0 hte_head_lt).symm
          have hnums_succ : (combineIntTENums x.S (te + 1)).length = (combineIntTENums x.S te).length + 1 := by
            rw [combineIntTENums_succ, ite_eq_left hint, List.length_append, List.length_singleton]
          have hnums_le : (combineIntTENums x.S (te + 1)).length ≤ (combineIntTENums x.S x.S.teNext).length := by
            have h1 : combineEdgeSum x.S (fun _ => 1) (te + 1) ≤ combineEdgeSum x.S (fun _ => 1) x.S.teNext :=
              combineEdgeSum_mono x.S _ (by wr_omega)
            simp only [combineEdgeSum, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] at h1
            exact h1
          have hadh_succ : combineAdhBagWords x.S (te + 1) =
              combineAdhBagWords x.S te + x.S.teAdhLen.getD te 0 := by
            unfold combineAdhBagWords; rw [combineEdgeSum_succ, ite_eq_left hint]
          have hadh_le : combineAdhBagWords x.S (te + 1) ≤ totAdh :=
            combineEdgeSum_mono x.S _ (by wr_omega)
          have hsl_len : (x.S.teAdhSlots te).length = x.S.teAdhLen.getD te 0 := hsll.2.1
          have hsll_cap : ValidSLL (x.S.teAdhHead.getD te 0) x.S.aNext x.S.aVert.length (x.S.teAdhSlots te) :=
            hsll.1.mono_cap (by rw [hSV.len_aVert]; exact hV.adhNext_le)
          sep_step; sep_step -- head := mem[teAdhHeadP + te]
          rw [hhead_eq] at hhead; subst hhead
          sep_step -- seq_assoc
          have haLen_eq : x.S.aNext.length = x.S.aVert.length := by rw [hSV.len_aNext, hSV.len_aVert]
          have hdata_c : bw0 + combineAdhBagWords x.S te + (x.S.teAdhSlots te).length ≤ dataCur.length := by
            rw [hinv_3, hdataLen, combineOutBagWords]; wr_omega
          have hAV_w : aVertP + x.S.aVert.length < 2 ^ w := by rw [hSV.len_aVert]; exact hA5
          have hAN_w : aNextP + x.S.aNext.length < 2 ^ w := by rw [hSV.len_aNext]; exact hA6
          have hDataP_c : outDataP + dataCur.length < 2 ^ w := by rw [hinv_3]; exact hA9
          let copyAdhIn : CombineCopyAdhBagIn :=
            { aVert := x.S.aVert, aNext := x.S.aNext, head := x.S.teAdhHead.getD te 0,
              slots := x.S.teAdhSlots te, data0 := dataCur,
              wordCur := bw0 + combineAdhBagWords x.S te }
          sep_step from copyAdhIn with hdata_l' hdata_keep hdata_new hw_res
          dsimp only [copyAdhIn] at hw_res hdata_l' hdata_keep hdata_new ⊢
          have hw_next : bw0 + combineAdhBagWords x.S te + (x.S.teAdhSlots te).length =
              bw0 + combineAdhBagWords x.S (te + 1) := by wr_omega
          rw [hw_next] at hw_res; subst hw_res
          have hoff_idx : nBag + (combineIntTENums x.S te).length + 1 < offCur.length := by
            rw [hinv_2, hoffLen, combineOutNodes]; wr_omega
          have h2te_att : te + te < x.attHalf.length := by wr_omega
          have h2te1_att : te + te + 1 < x.attHalf.length := by wr_omega
          have hc1_eq : x.attHalf[te + te]'h2te_att = x.attHalf.getD (2 * te) 0 := by
            rw [← List.getD_eq_getElem _ 0 h2te_att, h2te_eq]
          have hc2_eq : x.attHalf[te + te + 1]'h2te1_att = x.attHalf.getD (2 * te + 1) 0 := by
            rw [← List.getD_eq_getElem _ 0 h2te1_att, h2te_eq]
          have hew_bound : 2 * (ec0 + 2 * (combineIntTENums x.S te).length) + 3 < edgeCur.length := by
            rw [hinv_4, hedgeLen, combineOutEdgeCount]; wr_omega
          sep_step; sep_step -- mem[outBagOffP + nodeCur + 1] := wordCur
          sep_step; sep_step -- c1
          rw [hc1_eq] at hc1; subst hc1
          sep_step; sep_step -- c2
          rw [hc2_eq] at hc2; subst hc2
          sep_step; sep_step -- edge 0
          sep_step; sep_step -- edge 1
          sep_step; sep_step -- edge 2
          sep_step; sep_step -- edge 3
          sep_step; sep_step -- edgeWordCur += 4
          sep_step -- nodeCur += 1
          -- Prove `BagsPrefixWritten` step and `edgeCur` prefix step BEFORE `te := te + 1`
          have hbags_succ : combineTorsoBagsPre x.S x.tds x.S.nodeNext ++ combineAdhBagsPre x.S (te + 1) =
              (combineTorsoBagsPre x.S x.tds x.S.nodeNext ++ combineAdhBagsPre x.S te) ++
              [(x.S.teAdhSlots te).map (fun s => x.S.aVert.getD s 0)] := by
            rw [List.append_assoc]; congr 1
            unfold combineAdhBagsPre
            rw [combineIntTENums_succ, ite_eq_left hint, List.map_append, List.map_singleton]
          have hlen_pre : (combineTorsoBagsPre x.S x.tds x.S.nodeNext ++ combineAdhBagsPre x.S te).length =
              nBag + (combineIntTENums x.S te).length := by
            rw [List.length_append, combineTorsoBagsPre_length, combineAdhBagsPre_length]
          have hsum_pre : ((combineTorsoBagsPre x.S x.tds x.S.nodeNext ++ combineAdhBagsPre x.S te).map List.length).sum =
              bw0 + combineAdhBagWords x.S te := by
            rw [List.map_append, List.sum_append, combineTorsoBagsPre_sum_len,
              combineAdhBagsPre_sum_len hV te (by wr_omega)]
          have hbw_next : BagsPrefixWritten
              (combineTorsoBagsPre x.S x.tds x.S.nodeNext ++ combineAdhBagsPre x.S (te + 1))
              (offCur.set (nBag + (combineIntTENums x.S te).length + 1) (bw0 + combineAdhBagWords x.S (te + 1)))
              data' := by
            rw [hbags_succ]
            have hbw := BagsPrefixWritten.append_bag (dataList' := data') hinv_5
              (b := (x.S.teAdhSlots te).map (fun s => x.S.aVert.getD s 0))
              (by rw [hlen_pre]; exact hoff_idx)
              (by rw [hsum_pre]; exact hdata_keep)
              (by rw [hsum_pre, List.length_map]; exact hdata_new)
            rw [hlen_pre, hsum_pre, List.length_map, hw_next] at hbw
            exact hbw
          have hedges_next :
              ((((edgeCur.set (2 * (ec0 + 2 * (combineIntTENums x.S te).length)) (nBag + (combineIntTENums x.S te).length)).set
                (2 * (ec0 + 2 * (combineIntTENums x.S te).length) + 1) (x.attHalf.getD (2 * te) 0)).set
                (2 * (ec0 + 2 * (combineIntTENums x.S te).length) + 2) (nBag + (combineIntTENums x.S te).length)).set
                (2 * (ec0 + 2 * (combineIntTENums x.S te).length) + 3) (x.attHalf.getD (2 * te + 1) 0)).take
                (2 * (ec0 + 2 * (combineIntTENums x.S (te + 1)).length)) =
              edgeCells (combineTorsoEdgesPre x.S x.tds x.S.nodeNext ++
                combineAdhEdgesPre x.S x.tds x.attHalf (te + 1)) := by
            wr_set base := 2 * (ec0 + 2 * (combineIntTENums x.S te).length)
            wr_set α := nBag + (combineIntTENums x.S te).length
            wr_set L1 := edgeCur.set base α
            wr_set L2 := L1.set (base + 1) (x.attHalf.getD (2 * te) 0)
            wr_set L3 := L2.set (base + 2) α
            wr_set L4 := L3.set (base + 3) (x.attHalf.getD (2 * te + 1) 0)
            have h4 : 2 * (ec0 + 2 * (combineIntTENums x.S (te + 1)).length) = (base + 3) + 1 := by
              rw [hnums_succ]; wr_omega
            rw [h4]
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [L4, L3, L2, L1]; wr_omega),
              Option.toList_some, List.getElem_set_self (by simp [L3, L2, L1]; wr_omega),
              List.take_set_of_le le_rfl]
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [L3, L2, L1]; wr_omega),
              Option.toList_some, List.getElem_set_self (by simp [L2, L1]; wr_omega),
              List.take_set_of_le le_rfl]
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [L2, L1]; wr_omega),
              Option.toList_some, List.getElem_set_self (by simp [L1]; wr_omega),
              List.take_set_of_le le_rfl]
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [L1]; wr_omega),
              Option.toList_some, List.getElem_set_self (by simp; wr_omega),
              List.take_set_of_le le_rfl, hinv_6]
            rw [combineAdhEdgesPre_succ x.S x.tds x.attHalf te hint, ← List.append_assoc, edgeCells_append]
            simp [edgeCells, List.append_assoc, α, nBag]
          sep_step -- te := te + 1
        · -- `vlf ≠ 0`
          have hnint : combineIsIntTE x.S te ≠ true := by
            rw [ne_eq, combineIsIntTE_eq_true]; exact fun h => hcond_3 h.2.2.2
          have h1 : combineIntTENums x.S (te + 1) = combineIntTENums x.S te := by
            rw [combineIntTENums_succ, ite_eq_right hnint, List.append_nil]
          have h2 : combineAdhBagWords x.S (te + 1) = combineAdhBagWords x.S te := by
            unfold combineAdhBagWords; rw [combineEdgeSum_succ, ite_eq_right hnint, Nat.add_zero]
          have h3 : combineAdhBagsPre x.S (te + 1) = combineAdhBagsPre x.S te := by
            unfold combineAdhBagsPre; rw [h1]
          have h4 : combineAdhEdgesPre x.S x.tds x.attHalf (te + 1) = combineAdhEdgesPre x.S x.tds x.attHalf te := by
            unfold combineAdhEdgesPre; rw [h1]
          sep_step; sep_step
          rw [← h1, ← h2] at *
          rw [h3]; exact hinv_5
      · -- `ulf ≠ 0`
        have hnint : combineIsIntTE x.S te ≠ true := by
          rw [ne_eq, combineIsIntTE_eq_true]; exact fun h => hcond_2 h.2.2.1
        have h1 : combineIntTENums x.S (te + 1) = combineIntTENums x.S te := by
          rw [combineIntTENums_succ, ite_eq_right hnint, List.append_nil]
        have h2 : combineAdhBagWords x.S (te + 1) = combineAdhBagWords x.S te := by
          unfold combineAdhBagWords; rw [combineEdgeSum_succ, ite_eq_right hnint, Nat.add_zero]
        have h3 : combineAdhBagsPre x.S (te + 1) = combineAdhBagsPre x.S te := by
          unfold combineAdhBagsPre; rw [h1]
        have h4 : combineAdhEdgesPre x.S x.tds x.attHalf (te + 1) = combineAdhEdgesPre x.S x.tds x.attHalf te := by
          unfold combineAdhEdgesPre; rw [h1]
        sep_step; sep_step
        rw [← h1, ← h2] at *
        rw [h3]; exact hinv_5
    · -- `act ≠ 1`
      have hnint : combineIsIntTE x.S te ≠ true := by
        rw [ne_eq, combineIsIntTE_eq_true]; exact fun h => hcond_1 h.2.1
      have h1 : combineIntTENums x.S (te + 1) = combineIntTENums x.S te := by
        rw [combineIntTENums_succ, ite_eq_right hnint, List.append_nil]
      have h2 : combineAdhBagWords x.S (te + 1) = combineAdhBagWords x.S te := by
        unfold combineAdhBagWords; rw [combineEdgeSum_succ, ite_eq_right hnint, Nat.add_zero]
      have h3 : combineAdhBagsPre x.S (te + 1) = combineAdhBagsPre x.S te := by
        unfold combineAdhBagsPre; rw [h1]
      have h4 : combineAdhEdgesPre x.S x.tds x.attHalf (te + 1) = combineAdhEdgesPre x.S x.tds x.attHalf te := by
        unfold combineAdhEdgesPre; rw [h1]
      sep_step; sep_step
      rw [← h1, ← h2] at *
      rw [h3]; exact hinv_5
  · have hte_eq : te = x.S.teNext := by wr_omega
    subst hte_eq
    wr_set D' := combineOutTD x.S x.tds x.attHalf
    have hDk : D'.k = nBag + (combineIntTENums x.S x.S.teNext).length :=
      combineOutTD_k x.S x.tds x.attHalf
    have hstart := combineOutTD_start_eq hV x.tds x.attHalf
    have ⟨hoff_eq, hdata_eq⟩ := BagsPrefixWritten.to_adj (D := D')
      hinv_5 (by rw [hinv_2, hoffLen, hDk]; rfl) (by rw [hinv_3, hdataLen, hstart])
    have hedge_eq : edgeCur = edgeCells D'.treeEdges := by
      have hlen_full : edgeCur.length = 2 * (ec0 + 2 * (combineIntTENums x.S x.S.teNext).length) := by
        rw [hinv_4, hedgeLen, combineOutEdgeCount]
      rw [← List.take_length (l := edgeCur), hlen_full]
      exact hinv_6
    rw [hoff_eq, hdata_eq, hedge_eq]
    sep_apply (adj_eq outOffP outDataP D'.k (cliqBags D'))
    sep_run
    exact hDk.symm
  · have h1_adh : combineAdhBagWords x.S 1 = 0 := by
      unfold combineAdhBagWords combineEdgeSum; rw [combineIntTENums_one]; rfl
    simp only [h1_adh, combineEmitAdhLoopCost]; wr_omega
  · have h1_bags : combineAdhBagsPre x.S 1 = [] := by
      unfold combineAdhBagsPre; rw [combineIntTENums_one]; rfl
    simpa [h1_bags] using hbw0
  · have h1_nums : combineIntTENums x.S 1 = [] := combineIntTENums_one x.S
    have h1_edges : combineAdhEdgesPre x.S x.tds x.attHalf 1 = [] := by
      unfold combineAdhEdgesPre; rw [h1_nums]; rfl
    simpa [h1_nums, h1_edges] using hedge0

end MinorDecomp

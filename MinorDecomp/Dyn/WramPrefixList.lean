module

public import MinorDecomp.Dyn.WramPrefixEngine
import MinorDecomp.Wram.FastArithHook

/-!
# Prefix-Update List Sweep Helpers (`tdUpdateTopList`, `tdCollectApps`)

Split from `WramPrefixDriver.lean` to keep per-file compilation well under 30 seconds:
* `tdUpdateTopList` (`O(k · B² + 1)`): sweeps `nodes[0..k)` calling `tdUpdateTopOne`.
* `tdCollectApps` (`O(kPref + 1)`): marks `T_pref`, collects `App(T_pref)` via `tdScanApps`,
  and clears the mark array back to `0`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: `tdUpdateTopList` (`O(k · B² + 1)`) -/

section TdUpdateTopList

/-- Pure model of `tdUpdateTopList`: sequentially runs `updateTopOneModel` for `nodes[0..i)`. -/
def updateTopListModel (cap : ℕ) (nodes parList : List ℕ) (bagOf : ℕ → Finset ℕ)
    (topList : List ℕ) : ℕ → List ℕ
  | 0 => topList
  | i + 1 =>
    let t := updateTopListModel cap nodes parList bagOf topList i
    let x := nodes.getD i 0
    let p := parList.getD x cap
    updateTopOneModel x (decide (p < cap)) ((bagOf x).sort (· ≤ ·)) ((bagOf p).sort (· ≤ ·))
      t (bagOf x).card

lemma updateTopListModel_length (cap : ℕ) (nodes parList : List ℕ) (bagOf : ℕ → Finset ℕ)
    (topList : List ℕ) (i : ℕ) :
    (updateTopListModel cap nodes parList bagOf topList i).length = topList.length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    dsimp only [updateTopListModel]
    rw [updateTopOneModel_length, ih]

/-- Updates `top[u] := x` for every `x ∈ nodes[0..k)` and `u ∈ bag(x) \ bag(parent(x))`
(`O(k · B² + 1)`). -/
wram_def tdUpdateTopList (updOneP : ℕ) (pPar, pBagLen, pBag, pTop, pNodes, k, cap, B) {
  i := 0
  while i < k {
    x := mem[pNodes + i]
    _r := updOneP(pPar, pBagLen, pBag, pTop, cap, B, x)
    i := i + 1
  }
  return 0
}

structure TdUpdateTopListIn where
  cap : ℕ
  n : ℕ
  B : ℕ
  nodes : List ℕ
  parList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  topList : List ℕ
  bagOf : ℕ → Finset ℕ

def tdUpdateTopListSpec (ws : ℕ) : Spec TdUpdateTopListIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pTop : ℕ) (pNodes : ℕ),
      ⌜args = [pPar, pBagLen, pBag, pTop, pNodes, d.nodes.length, d.cap, d.B] ∧
        d.parList.length = d.cap ∧ d.blList.length = d.cap ∧
        d.bagFlat.length = d.cap * d.B ∧ d.topList.length = d.n ∧
        (∀ i (hi : i < d.nodes.length),
          let x := d.nodes[i]'hi
          let p := d.parList.getD x d.cap
          x < d.cap ∧ p ≤ d.cap ∧
          d.blList.getD x 0 = (d.bagOf x).card ∧ (d.bagOf x).card ≤ d.B ∧
          flatRow d.bagFlat d.B x = encodeBagRow d.B (d.bagOf x) ∧
          (∀ u ∈ d.bagOf x, u < d.n) ∧
          (p < d.cap →
            p ≠ x ∧
            d.blList.getD p 0 = (d.bagOf p).card ∧ (d.bagOf p).card ≤ d.B ∧
            flatRow d.bagFlat d.B p = encodeBagRow d.B (d.bagOf p))) ∧
        d.cap * d.B + d.n + d.B + d.nodes.length + 32 < 2 ^ ws⌝ *
      Assn.list pPar d.parList * Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pTop d.topList * Assn.list pNodes d.nodes
  post := fun d args _ =>
    ⨆ (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pTop : ℕ) (pNodes : ℕ),
      ⌜args = [pPar, pBagLen, pBag, pTop, pNodes, d.nodes.length, d.cap, d.B]⌝ *
      Assn.list pPar d.parList * Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pTop (updateTopListModel d.cap d.nodes d.parList d.bagOf d.topList d.nodes.length) *
      Assn.list pNodes d.nodes

private irreducible_def TdUpdateTopListInv (d : TdUpdateTopListIn) (i : ℕ) (topCur : List ℕ) : Prop :=
  i ≤ d.nodes.length ∧
  topCur = updateTopListModel d.cap d.nodes d.parList d.bagOf d.topList i

set_option maxHeartbeats 400000 in
theorem tdUpdateTopList_meets {ws : ℕ} {prog : Program} {f updOneP : ℕ} {Tupd : ℕ → ℕ}
    (hp : prog.procs[f]? = some (tdUpdateTopList updOneP))
    (hupd : Meets ws prog updOneP ((tdUpdateTopOneSpec ws).withCost fun d _ => Tupd d.B)) :
    Meets ws prog f ((tdUpdateTopListSpec ws).withCost fun d _ =>
      d.nodes.length * (Tupd d.B + 40) + 30) := by
  sep_enter d with hplen hbllen hbaglen htlen hnodes hws
  sep_words
  wr_set stepC := Tupd d.B + 40 with hsc_def
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pPar, pBagLen, pBag, pTop, pNodes, d.nodes.length, d.cap, d.B, st.1, st.2.2.1, st.2.2.2],
      TdUpdateTopListInv d st.1 st.2.1,
      (d.nodes.length - st.1) * stepC + 12,
      [Assn.list pPar d.parList, Assn.list pBagLen d.blList, Assn.list pBag d.bagFlat,
       Assn.list pTop st.2.1, Assn.list pNodes d.nodes]⟩ : SInv))
    (fun st => d.nodes.length - st.1)
    from (0, d.topList, 0, 0)
    with ⟨i, topCur, x0, r0⟩
  · rw [TdUpdateTopListInv_def] at hinv
    rcases hinv with ⟨hi_le, htopCur⟩
    have hi_lt : i < d.nodes.length := by wr_omega
    obtain ⟨hx_cap, hpx_le, hblx, hbxB, hbagx, hbx_n, hpar_dat⟩ := hnodes i hi_lt
    wr_set x := d.nodes[i]'hi_lt
    have hx_get : d.nodes.getD i 0 = x := List.getD_eq_getElem _ _ hi_lt
    have htop_len : topCur.length = d.n := by rw [htopCur, updateTopListModel_length, htlen]
    have hpN_i : pNodes + i < 2 ^ ws := by have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    have hws_sub : d.cap * d.B + d.n + d.B + 32 < 2 ^ ws := by wr_omega
    have hstep_split : ((d.nodes.length : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((d.nodes.length : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    sep_step -- x := mem[pNodes + i]
    have hx1 : x_1 = x := hx_1
    subst hx1
    sep_step from (TdUpdateTopOneIn.mk d.cap d.n d.B x d.parList d.blList d.bagFlat topCur
      (d.bagOf x) (d.bagOf (d.parList.getD x d.cap)))
    have hinv' : TdUpdateTopListInv d (i + 1)
        (updateTopOneModel x (decide (d.parList.getD x d.cap < d.cap))
          ((d.bagOf x).sort (· ≤ ·)) ((d.bagOf (d.parList.getD x d.cap)).sort (· ≤ ·))
          topCur (d.bagOf x).card) := by
      rw [TdUpdateTopListInv_def]
      refine ⟨by wr_omega, ?_⟩
      rw [htopCur]; dsimp only [updateTopListModel]; rw [hx_get]
    sep_step -- i := i + 1
  · rw [TdUpdateTopListInv_def] at hinv
    rcases hinv with ⟨hi_le, htopCur⟩
    have hi_eq : i = d.nodes.length := by wr_omega
    subst hi_eq; subst htopCur
    sep_step -- return 0
  · rw [TdUpdateTopListInv_def]; exact ⟨Nat.zero_le _, rfl⟩

end TdUpdateTopList

/-! ## Section 2: `tdCollectApps` (`[Dyn2023, Lemma 3.7]`, `O(kPref + 1)`) -/

section TdCollectApps

lemma setMarksModel_getD {nodes mark : List ℕ} {val k x : ℕ}
    (hx : x < mark.length) :
    (setMarksModel nodes mark val k).getD x 0 =
      if ∃ j < k, nodes.getD j 0 = x then val else mark.getD x 0 := by
  induction k with
  | zero => simp [setMarksModel]
  | succ k ih =>
    dsimp only [setMarksModel]
    have hlen : (setMarksModel nodes mark val k).length = mark.length := setMarksModel_length ..
    by_cases heq : nodes.getD k 0 = x
    · rw [heq, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hx),
        List.getElem_set_self]
      have hex : ∃ j < k + 1, nodes.getD j 0 = x := ⟨k, Nat.lt_succ_self k, heq⟩
      simp only [hex, ↓reduceIte]
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hx),
        List.getElem_set_ne heq, ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hx), ih]
      have hiff : (∃ j < k + 1, nodes.getD j 0 = x) ↔ (∃ j < k, nodes.getD j 0 = x) := by
        constructor
        · rintro ⟨j, hj, hjx⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact ⟨j, hlt, hjx⟩
          · exact absurd hjx heq
        · rintro ⟨j, hj, hjx⟩; exact ⟨j, by wr_omega, hjx⟩
      simp only [hiff]

lemma setMarksModel_reset_zero {cap : ℕ} {nodes : List ℕ} :
    setMarksModel nodes (setMarksModel nodes (List.replicate cap 0) 1 nodes.length) 0 nodes.length =
      List.replicate cap 0 := by
  apply List.ext_getElem
  · rw [setMarksModel_length, setMarksModel_length]
  · intro x h1 h2
    have hx : x < cap := by simpa using h2
    have hlen1 : (setMarksModel nodes (List.replicate cap 0) 1 nodes.length).length = cap := by
      rw [setMarksModel_length, List.length_replicate]
    rw [← List.getD_eq_getElem _ 0 h1, setMarksModel_getD (by wr_omega)]
    rw [setMarksModel_getD (by simp; wr_omega)]
    simp [List.getElem_replicate, hx]

/-- Collects `App(T_pref)` into `pApp` in `O(|T_pref| + 1)` time using a zeroed mark array
`pMark[0..cap)`, leaving `pMark` zeroed again on return (`[Dyn2023, Lemma 3.7]`). -/
wram_def tdCollectApps (setMarksP scanAppsP : ℕ) (pPref, kPref, pLeft, pRight, pMark, cap, pApp) {
  _r1 := setMarksP(pPref, kPref, pMark, 1)
  out := scanAppsP(pPref, kPref, pLeft, pRight, pMark, cap, pApp)
  _r2 := setMarksP(pPref, kPref, pMark, 0)
  return out
}

def tdCollectAppsSpec (ws : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (cap, prefNodes, leftList, rightList, capApp) args =>
    ⨆ (pPref : ℕ) (pLeft : ℕ) (pRight : ℕ) (pMark : ℕ) (pApp : ℕ),
      ⌜args = [pPref, prefNodes.length, pLeft, pRight, pMark, cap, pApp] ∧
        leftList.length = cap ∧ rightList.length = cap ∧
        (∀ i (hi : i < prefNodes.length), prefNodes[i]'hi < cap) ∧
        2 * prefNodes.length ≤ capApp ∧
        cap + capApp + 32 < 2 ^ ws⌝ *
      Assn.list pPref prefNodes * Assn.list pLeft leftList * Assn.list pRight rightList *
      Assn.list pMark (List.replicate cap 0) * Assn.block pApp capApp
  post := fun (cap, prefNodes, leftList, rightList, capApp) args outLen =>
    ⨆ (pPref : ℕ) (pLeft : ℕ) (pRight : ℕ) (pMark : ℕ) (pApp : ℕ),
      let mark1 := setMarksModel prefNodes (List.replicate cap 0) 1 prefNodes.length
      let res := collectAppsModel cap prefNodes leftList rightList mark1 prefNodes.length
      ⌜args = [pPref, prefNodes.length, pLeft, pRight, pMark, cap, pApp] ∧ outLen = res.length⌝ *
      Assn.list pPref prefNodes * Assn.list pLeft leftList * Assn.list pRight rightList *
      Assn.list pMark (List.replicate cap 0) *
      Assn.list pApp res * Assn.block (pApp + res.length) (capApp - res.length)

theorem tdCollectApps_meets {ws : ℕ} {prog : Program} {f setMarksP scanAppsP : ℕ}
    {Tmark Tscan : ℕ → ℕ}
    (hp : prog.procs[f]? = some (tdCollectApps setMarksP scanAppsP))
    (hmark : Meets ws prog setMarksP ((tdSetMarksSpec ws).withCost fun (nodes, _, _) _ => Tmark nodes.length))
    (hscan : Meets ws prog scanAppsP ((tdScanAppsSpec ws).withCost fun (_, prefNodes, _, _, _, _) _ => Tscan prefNodes.length)) :
    Meets ws prog f ((tdCollectAppsSpec ws).withCost fun (_, prefNodes, _, _, _) _ =>
      2 * Tmark prefNodes.length + Tscan prefNodes.length + 50) := by
  sep_enter ⟨cap, prefNodes, leftList, rightList, capApp⟩ with hllen hrlen hplt hcapApp hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hmlen0 : (List.replicate cap 0).length = cap := List.length_replicate
  sep_step from (prefNodes, List.replicate cap 0, 1)
  wr_set mark1 := setMarksModel prefNodes (List.replicate cap 0) 1 prefNodes.length
  have hmlen1 : mark1.length = cap := by rw [setMarksModel_length, hmlen0]
  sep_step from (cap, prefNodes, leftList, rightList, mark1, capApp)
  sep_step from (prefNodes, mark1, 0)
  sep_apply (show Assn.list pMark (setMarksModel prefNodes mark1 0 prefNodes.length) =
    Assn.list pMark (List.replicate cap 0) from by rw [setMarksModel_reset_zero])
  sep_step -- return out

end TdCollectApps

end MinorDecomp.Dyn

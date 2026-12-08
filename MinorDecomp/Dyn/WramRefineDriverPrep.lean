module

public import MinorDecomp.Dyn.WramPrefixList

import Mathlib.Tactic.Linarith
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The preparation stage of the refinement driver (`refPrepStage`)

Before the closure stage, `refRefine` needs the appendices `App(W)` of the prefix `W`, a mark
array `isApp` that tells them apart from the nodes of `W`, and a bottom-up order of `W ∪ App(W)`
for the tree DP `zetaDPOnTD`. `refPrepStage` makes all three in time `O(|W| + 1)`:

* `tdCollectApps` lists the children of `W` that are not in `W`, using a zero mark array of
  `cap` words that it leaves zero;
* `tdSetMarks` writes `isApp[a] := 1` for each appendix `a` and `isApp[t] := 0` for each `t ∈ W`;
* `copy` puts `W` right after the appendices, so the order is `App(W) ++ W`.

The list `W` must be bottom-up, that is, each node of `W` comes before its parent. Then every
node of `W` comes after its children in `App(W) ++ W`, since a child is either an appendix or
an earlier node of `W`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

section RefPrepStage

/-- The preparation stage of `refRefine`. Lists `App(W)` at `pOrder` with `collectP`
(`tdCollectApps`), writes the marks `isApp` with `setMarksP` (`tdSetMarks`), and copies `W`
after the appendices with `copyP` (`copy`). Returns the number of appendices. -/
wram_def refPrepStage (collectP setMarksP copyP : ℕ)
    (pW, kW, pLeft, pRight, pMark, cap, pOrder, pIsApp) {
  nApp := collectP(pW, kW, pLeft, pRight, pMark, cap, pOrder)
  _a := setMarksP(pOrder, nApp, pIsApp, 1)
  _b := setMarksP(pW, kW, pIsApp, 0)
  _c := copyP(pW, pOrder + nApp, kW)
  return nApp
}

/-- Input of `refPrepStage`: the capacity `cap`, the prefix `W`, the child arrays, and the old
content of the mark array `isApp`. -/
structure RefPrepIn where
  cap : ℕ
  W : List ℕ
  leftList : List ℕ
  rightList : List ℕ
  isApp0 : List ℕ

/-- Every node that `tdCollectApps` lists is below `cap`. -/
lemma lt_of_mem_collectAppsModel {cap : ℕ} {prefNodes leftList rightList mark : List ℕ}
    {k x : ℕ} (hx : x ∈ collectAppsModel cap prefNodes leftList rightList mark k) : x < cap := by
  induction k with
  | zero => simp [collectAppsModel] at hx
  | succ k ih =>
    simp only [collectAppsModel, collectAppsNode, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact ih hx
    · split_ifs at hx with h
      · simp only [List.mem_singleton] at hx; rw [hx]; exact h.1
      · simp at hx
    · split_ifs at hx with h
      · simp only [List.mem_singleton] at hx; rw [hx]; exact h.1
      · simp at hx

/-- The appendices of `W` as `tdCollectApps` lists them. -/
def refPrepApps (d : RefPrepIn) : List ℕ :=
  collectAppsModel d.cap d.W d.leftList d.rightList
    (setMarksModel d.W (List.replicate d.cap 0) 1 d.W.length) d.W.length

/-- The mark array `isApp` after `refPrepStage`. -/
def refPrepIsApp (d : RefPrepIn) : List ℕ :=
  setMarksModel d.W (setMarksModel (refPrepApps d) d.isApp0 1 (refPrepApps d).length) 0
    d.W.length

/-- Specification of `refPrepStage`. The order at `pOrder` is `App(W) ++ W`, followed by the
unused part of its `3 * |W|` words. -/
def refPrepStageSpec (ws : ℕ) : Spec RefPrepIn where
  pre := fun d args =>
    ⨆ (pW : ℕ) (pLeft : ℕ) (pRight : ℕ) (pMark : ℕ) (pOrder : ℕ) (pIsApp : ℕ),
      ⌜args = [pW, d.W.length, pLeft, pRight, pMark, d.cap, pOrder, pIsApp] ∧
        d.leftList.length = d.cap ∧ d.rightList.length = d.cap ∧ d.isApp0.length = d.cap ∧
        (∀ t ∈ d.W, t < d.cap) ∧
        d.cap + 3 * d.W.length + 32 < 2 ^ ws⌝ *
      Assn.list pW d.W * Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pMark (List.replicate d.cap 0) * Assn.block pOrder (3 * d.W.length) *
      Assn.list pIsApp d.isApp0
  post := fun d args nApp =>
    ⨆ (pW : ℕ) (pLeft : ℕ) (pRight : ℕ) (pMark : ℕ) (pOrder : ℕ) (pIsApp : ℕ),
      ⌜args = [pW, d.W.length, pLeft, pRight, pMark, d.cap, pOrder, pIsApp] ∧
        nApp = (refPrepApps d).length ∧ (refPrepApps d).length ≤ 2 * d.W.length⌝ *
      Assn.list pW d.W * Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pMark (List.replicate d.cap 0) *
      Assn.list pOrder (refPrepApps d ++ d.W) *
      Assn.block (pOrder + (refPrepApps d).length + d.W.length)
        (3 * d.W.length - (refPrepApps d).length - d.W.length) *
      Assn.list pIsApp (refPrepIsApp d)

theorem refPrepStage_meets {ws : ℕ} {prog : Program} {f collectP setMarksP copyP : ℕ}
    {Kcol Kset Kcopy : ℕ}
    (hf : prog.procs[f]? = some (refPrepStage collectP setMarksP copyP))
    (hcol : Meets ws prog collectP ((tdCollectAppsSpec ws).withCost fun (_, W, _, _, _) _ =>
      Kcol * (W.length + 1)))
    (hset : Meets ws prog setMarksP ((tdSetMarksSpec ws).withCost fun (nodes, _, _) _ =>
      Kset * (nodes.length + 1)))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Kcopy * (x.1.length + 1))) :
    Meets ws prog f ((refPrepStageSpec ws).withCost fun d _ =>
      Kcol * (d.W.length + 1) + Kset * (2 * d.W.length + 1) + Kset * (d.W.length + 1) +
      Kcopy * (d.W.length + 1) + 40) := by
  sep_enter d with hlL hrL hiL hWlt hws
  sep_words
  have hWlt' : ∀ i (hi : i < d.W.length), d.W[i]'hi < d.cap :=
    fun i hi => hWlt _ (List.getElem_mem hi)
  have h2W : 2 * d.W.length ≤ 3 * d.W.length := by wr_omega
  sep_step from (d.cap, d.W, d.leftList, d.rightList, 3 * d.W.length)
  have hA : collectAppsModel d.cap d.W d.leftList d.rightList
      (setMarksModel d.W (List.replicate d.cap 0) 1 d.W.length) d.W.length = refPrepApps d := rfl
  rw [hA] at hnApp ⊢
  subst hnApp
  have hAle : (refPrepApps d).length ≤ 2 * d.W.length := collectAppsModel_length_le ..
  have hAlt : ∀ i (hi : i < (refPrepApps d).length), (refPrepApps d)[i]'hi < d.isApp0.length :=
    fun i hi => by rw [hiL]; exact lt_of_mem_collectAppsModel (List.getElem_mem hi)
  have hWlt2 : ∀ i (hi : i < d.W.length), d.W[i]'hi <
      (setMarksModel (refPrepApps d) d.isApp0 1 (refPrepApps d).length).length :=
    fun i hi => by rw [setMarksModel_length, hiL]; exact hWlt' i hi
  have hlen1 : (setMarksModel (refPrepApps d) d.isApp0 1 (refPrepApps d).length).length =
      d.cap := by rw [setMarksModel_length, hiL]
  sep_step from (refPrepApps d, d.isApp0, 1)
  sep_step from (d.W, setMarksModel (refPrepApps d) d.isApp0 1 (refPrepApps d).length, 0)
  sep_apply (show Assn.block (pOrder + (refPrepApps d).length)
      (3 * d.W.length - (refPrepApps d).length) =
    Assn.block (pOrder + (refPrepApps d).length) d.W.length *
    Assn.block (pOrder + (refPrepApps d).length + d.W.length)
      (3 * d.W.length - (refPrepApps d).length - d.W.length) from by
      rw [← Assn.block_add]; congr 1; wr_omega)
  sep_apply (show Assn.block (pOrder + (refPrepApps d).length) d.W.length =
    ⨆ l : List ℕ, ⌜l.length = d.W.length⌝ * Assn.list (pOrder + (refPrepApps d).length) l
    from rfl)
  have h1w : 1 < 2 ^ ws := by wr_omega
  sep_step from (d.W, l)
  sep_apply (Assn.list_append pOrder (refPrepApps d) d.W).symm
  sep_apply (show Assn.list pIsApp (setMarksModel d.W
      (setMarksModel (refPrepApps d) d.isApp0 1 (refPrepApps d).length) 0 d.W.length) =
    Assn.list pIsApp (refPrepIsApp d) from rfl)
  sep_step -- return nApp
  have hK : Kset * ((refPrepApps d).length + 1) ≤ Kset * (2 * d.W.length + 1) :=
    Nat.mul_le_mul_left Kset (by wr_omega)
  wr_omega

/-- The cost of `refPrepStage` up to a constant, `O(|W| + 1)`, for callees with the given
constants `Kc`, `Ks` and `Kp`. The constant is the same for every word size and program. -/
theorem refPrepStage_meetsO (Kc Ks Kp : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f collectP setMarksP copyP : ℕ},
      prog.procs[f]? = some (refPrepStage collectP setMarksP copyP) →
      Meets ws prog collectP ((tdCollectAppsSpec ws).withCost fun (_, W, _, _, _) _ =>
        Kc * (W.length + 1)) →
      Meets ws prog setMarksP ((tdSetMarksSpec ws).withCost fun (nodes, _, _) _ =>
        Ks * (nodes.length + 1)) →
      Meets ws prog copyP ((copySpec ws).withCost fun x _ => Kp * (x.1.length + 1)) →
      Meets ws prog f ((refPrepStageSpec ws).withCost fun d _ => K * (d.W.length + 1)) := by
  refine ⟨Kc + 3 * Ks + Kp + 40, fun hf hKc hKs hKp =>
    (refPrepStage_meets hf hKc hKs hKp).withCost_mono fun d _ => ?_⟩
  have h1 : Ks * (2 * d.W.length + 1) ≤ 2 * (Ks * (d.W.length + 1)) := by wr_nlinarith
  have h2 : (Kc + 3 * Ks + Kp + 40) * (d.W.length + 1) = Kc * (d.W.length + 1) +
      3 * (Ks * (d.W.length + 1)) + Kp * (d.W.length + 1) + 40 * (d.W.length + 1) := by ring
  wr_omega

/-! ## What the stage computes -/

lemma exists_getD_eq_iff_mem {l : List ℕ} {x : ℕ} :
    (∃ j < l.length, l.getD j 0 = x) ↔ x ∈ l := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨j, hj, by rw [← List.getD_eq_getElem _ 0 hj]; exact h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, hj, by rw [List.getD_eq_getElem _ 0 hj]; exact h⟩

/-- A node is listed by `tdCollectApps` after `k` steps exactly when it is a child, below `cap`
and with mark `0`, of one of the first `k` nodes of the prefix. -/
lemma mem_collectAppsModel_iff {cap : ℕ} {prefNodes leftList rightList mark : List ℕ}
    {k x : ℕ} :
    x ∈ collectAppsModel cap prefNodes leftList rightList mark k ↔
      ∃ j < k, (leftList.getD (prefNodes.getD j 0) cap = x ∨
        rightList.getD (prefNodes.getD j 0) cap = x) ∧ x < cap ∧ mark.getD x 0 = 0 := by
  induction k with
  | zero => simp [collectAppsModel]
  | succ k ih =>
    simp only [collectAppsModel, collectAppsNode, List.mem_append, ih]
    constructor
    · rintro (⟨j, hj, h⟩ | hx | hx)
      · exact ⟨j, by wr_omega, h⟩
      · split_ifs at hx with h
        · simp only [List.mem_singleton] at hx; subst hx
          exact ⟨k, by wr_omega, Or.inl rfl, h.1, h.2⟩
        · simp at hx
      · split_ifs at hx with h
        · simp only [List.mem_singleton] at hx; subst hx
          exact ⟨k, by wr_omega, Or.inr rfl, h.1, h.2⟩
        · simp at hx
    · rintro ⟨j, hj, hlr, hcap, hm⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact Or.inl ⟨j, hj', hlr, hcap, hm⟩
      · right
        rcases hlr with h | h
        · left; subst h
          simp only [hcap, hm, and_self, ↓reduceIte, List.mem_singleton]
        · right; subst h
          simp only [hcap, hm, and_self, ↓reduceIte, List.mem_singleton]

/-- The appendices that `refPrepStage` lists are the children of nodes of `W` that are below
`cap` and not in `W`. -/
lemma mem_refPrepApps_iff {d : RefPrepIn} {x : ℕ} :
    x ∈ refPrepApps d ↔
      (∃ t ∈ d.W, d.leftList.getD t d.cap = x ∨ d.rightList.getD t d.cap = x) ∧
        x < d.cap ∧ x ∉ d.W := by
  unfold refPrepApps
  rw [mem_collectAppsModel_iff]
  constructor
  · rintro ⟨j, hj, hlr, hcap, hm⟩
    have hjW : d.W.getD j 0 ∈ d.W := by
      rw [List.getD_eq_getElem _ 0 hj]; exact List.getElem_mem hj
    refine ⟨⟨_, hjW, hlr⟩, hcap, fun hxW => ?_⟩
    rw [setMarksModel_getD (by rw [List.length_replicate]; exact hcap)] at hm
    simp only [exists_getD_eq_iff_mem, hxW, ↓reduceIte, one_ne_zero] at hm
  · rintro ⟨⟨t, htW, hlr⟩, hcap, hxW⟩
    obtain ⟨j, hj, hjt⟩ := exists_getD_eq_iff_mem.mpr htW
    refine ⟨j, hj, by rw [hjt]; exact hlr, hcap, ?_⟩
    rw [setMarksModel_getD (by rw [List.length_replicate]; exact hcap)]
    simp only [exists_getD_eq_iff_mem, hxW, ↓reduceIte]
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_replicate]; exact hcap),
      List.getElem_replicate]

/-- The mark `isApp` after `refPrepStage`: `0` on `W`, `1` on the appendices, and unchanged
elsewhere. -/
lemma refPrepIsApp_getD {d : RefPrepIn} (hiL : d.isApp0.length = d.cap) {x : ℕ}
    (hx : x < d.cap) :
    (refPrepIsApp d).getD x 0 =
      if x ∈ d.W then 0 else if x ∈ refPrepApps d then 1 else d.isApp0.getD x 0 := by
  unfold refPrepIsApp
  rw [setMarksModel_getD (by rw [setMarksModel_length, hiL]; exact hx),
    setMarksModel_getD (by rw [hiL]; exact hx)]
  simp only [exists_getD_eq_iff_mem]

/-- If each child of a node of `W` has that node as its parent, and the two children of a node of
`W` differ, then `refPrepStage` lists each appendix once. -/
lemma refPrepApps_nodup {d : RefPrepIn} {parList : List ℕ} (hWnd : d.W.Nodup)
    (hpar : ∀ t ∈ d.W, ∀ c < d.cap,
      (d.leftList.getD t d.cap = c ∨ d.rightList.getD t d.cap = c) → parList.getD c d.cap = t)
    (hlr : ∀ t ∈ d.W, d.leftList.getD t d.cap < d.cap →
      d.leftList.getD t d.cap ≠ d.rightList.getD t d.cap) :
    (refPrepApps d).Nodup := by
  wr_set mark := setMarksModel d.W (List.replicate d.cap 0) 1 d.W.length
  have hmemW : ∀ j < d.W.length, d.W.getD j 0 ∈ d.W := fun j hj => by
    rw [List.getD_eq_getElem _ 0 hj]; exact List.getElem_mem hj
  have key : ∀ k ≤ d.W.length,
      (collectAppsModel d.cap d.W d.leftList d.rightList mark k).Nodup := by
    intro k
    induction k with
    | zero => intro _; simp [collectAppsModel]
    | succ k ih =>
      intro hk
      simp only [collectAppsModel]
      have hkW := hmemW k (by wr_omega)
      refine List.nodup_append.mpr ⟨ih (by wr_omega), ?_, ?_⟩
      · simp only [collectAppsNode]
        split_ifs with h1 h2 h2 <;> simp only [List.nil_append, List.append_nil,
          List.singleton_append, List.nodup_cons, List.mem_singleton, List.nodup_nil,
          List.not_mem_nil, not_false_eq_true, and_true]
        exact hlr _ hkW h1.1
      · intro a ha b hb hab
        subst hab
        obtain ⟨j, hj, hlrj, hcap, -⟩ := mem_collectAppsModel_iff.mp ha
        have hpa := hpar _ (hmemW j (by wr_omega)) a hcap hlrj
        have hbk : d.leftList.getD (d.W.getD k 0) d.cap = a ∨
            d.rightList.getD (d.W.getD k 0) d.cap = a := by
          simp only [collectAppsNode, List.mem_append] at hb
          rcases hb with hb | hb
          · split_ifs at hb
            · exact Or.inl (List.mem_singleton.mp hb).symm
            · simp at hb
          · split_ifs at hb
            · exact Or.inr (List.mem_singleton.mp hb).symm
            · simp at hb
        have hpb := hpar _ hkW a hcap hbk
        rw [hpa] at hpb
        rw [List.getD_eq_getElem _ 0 (by wr_omega), List.getD_eq_getElem _ 0 (by wr_omega)] at hpb
        have := (List.Nodup.getElem_inj_iff hWnd).mp hpb
        wr_omega
  exact key _ le_rfl

end RefPrepStage

end MinorDecomp.Dyn

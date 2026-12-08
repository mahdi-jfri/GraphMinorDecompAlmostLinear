module

public import MinorDecomp.Mso.WramRoot
import MinorDecomp.Wram.FastArithHook

/-!
# Greedy `(k + 1)`-coloring and vertex attachment on the Word-RAM

Given a labelled graph `L`, a width-`k` tree decomposition `D`, and a topological bag ordering
`ord` produced by `rootTree` (`WramRoot.lean`), this file computes in deterministic linear time:

1. For each vertex `v < n`, its highest bag `birth[v]` and a color `col[v] < k + 1` that is
   injective on every bag `D.bag t`.
2. For each bag `t < D.k`, its base-3 bag label `tLabel[t] = (codeBag (bagState t)).1`.
3. For each bag `t < D.k`, a left-leaning chain `tLeft[t]` of newly allocated `.vert` nodes (one
   per vertex born at `t`), recording each vertex's tree node index in `vertNode[v]`.

## Structure

* **Pure functional specification**: `firstZero`, `markInheritedFold`, `assignBornFold`,
  `colorBagStep`, `colorAllBagsFold`, and `colorAllBagsFold_spec`.
* **Word-RAM procedures**: `fillConst`, `findFreeColor`, `packBagCode`, `markInherited`,
  `assignBorn`, and `colorAllBags`, each proved with Layer 2 separation logic (`Meets`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp.Mso

/-! ## Indexing helpers for `bagOffsets` and `D.bags.flatten` -/

theorem bagOffsets_succ (D : TreeDecomp) {t : ℕ} (ht : t < D.k) :
    (bagOffsets D)[t + 1]'(by rw [length_bagOffsets]; wr_omega) =
      (bagOffsets D)[t]'(by rw [length_bagOffsets]; wr_omega) + (D.bags[t]'ht).length := by
  rw [bagOffsets_getElem D (by wr_omega), bagOffsets_getElem D (by wr_omega)]
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

theorem bagOffsets_le_total (D : TreeDecomp) {t : ℕ} (ht : t ≤ D.k) :
    (bagOffsets D)[t]'(by rw [length_bagOffsets]; wr_omega) ≤ bagTotalSize D := by
  rw [bagOffsets_getElem D ht]
  unfold bagTotalSize
  have hsplit : D.bags = D.bags.take t ++ D.bags.drop t := (List.take_append_drop t D.bags).symm
  conv_rhs => rw [hsplit]
  rw [List.map_append, List.sum_append]
  wr_omega

theorem flatten_bags_slice (D : TreeDecomp) {t : ℕ} (ht : t < D.k) :
    let bStart := (bagOffsets D)[t]'(by rw [length_bagOffsets]; wr_omega)
    let bEnd := (bagOffsets D)[t + 1]'(by rw [length_bagOffsets]; wr_omega)
    (D.bags.flatten.drop bStart).take (bEnd - bStart) = D.bags[t]'ht := by
  intro bStart bEnd
  have h1 : D.bags = D.bags.take t ++ D.bags[t]'ht :: D.bags.drop (t + 1) := by
    have hsplit := (List.take_append_drop t D.bags).symm
    have hdrop : D.bags.drop t = D.bags[t]'ht :: D.bags.drop (t + 1) := List.drop_eq_getElem_cons ht
    rw [hdrop] at hsplit
    exact hsplit
  have hbs : bStart = (D.bags.take t).flatten.length := by
    change (bagOffsets D)[t]'(by rw [length_bagOffsets]; wr_omega) = (D.bags.take t).flatten.length
    rw [bagOffsets_getElem D (by wr_omega), List.length_flatten]
  have hbe : bEnd - bStart = (D.bags[t]'ht).length := by
    have := bagOffsets_succ D ht
    dsimp only [bStart, bEnd] at *; wr_omega
  have hf : D.bags.flatten = (D.bags.take t).flatten ++ (D.bags[t]'ht ++ (D.bags.drop (t + 1)).flatten) := by
    conv_lhs => rw [h1]
    simp [List.flatten_append, List.flatten_cons]
  rw [hbe, hf, hbs, List.drop_left, List.take_left]

theorem flatten_bags_getElem (D : TreeDecomp) {t j : ℕ} (ht : t < D.k)
    (hj : j < (D.bags[t]'ht).length) :
    let bStart := (bagOffsets D)[t]'(by rw [length_bagOffsets]; wr_omega)
    D.bags.flatten[bStart + j]'(by
      rw [length_flatten_bags]
      have h1 := bagOffsets_succ D ht
      have h2 := bagOffsets_le_total D (show t + 1 ≤ D.k by wr_omega)
      dsimp only [bStart]; wr_omega) = (D.bags[t]'ht)[j]'hj := by
  intro bStart
  have hsl := flatten_bags_slice D ht
  dsimp only [bStart] at hsl ⊢
  have hget : ((D.bags.flatten.drop ((bagOffsets D)[t]'(by rw [length_bagOffsets]; wr_omega))).take
      ((bagOffsets D)[t + 1]'(by rw [length_bagOffsets]; wr_omega) -
        (bagOffsets D)[t]'(by rw [length_bagOffsets]; wr_omega)))[j]'(by rw [hsl]; exact hj) =
      (D.bags[t]'ht)[j]'hj := by
    simp only [hsl]
  rw [List.getElem_take, List.getElem_drop] at hget
  exact hget

/-- Helper: `getD` on `List.replicate`. -/
private theorem getD_replicate {n i : ℕ} (hi : i < n) (a d : ℕ) :
    (List.replicate n a).getD i d = a := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp

/-- Helper: `getD` after `set` at the same index. -/
private theorem getD_set_self (xs : List ℕ) {i : ℕ} (hi : i < xs.length) (v d : ℕ) :
    (xs.set i v).getD i d = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

/-- Helper: `getD` after `set` at a different index. -/
private theorem getD_set_ne (xs : List ℕ) {i j : ℕ} (hne : i ≠ j) (v d : ℕ) :
    (xs.set i v).getD j d = xs.getD j d := by
  by_cases hj : j < xs.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj,
      List.getElem_set_ne hne]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

/-! ## Pure functional greedy coloring -/

/-- Least index `c < U.length` with `U[c] = 0`, or `U.length` if all entries are nonzero. -/
def firstZeroAux (U : List ℕ) : ℕ → ℕ
  | 0 => U.length
  | fuel + 1 =>
    let i := U.length - (fuel + 1)
    if U.getD i 1 = 0 then i else firstZeroAux U fuel

/-- Least index `c < U.length` with `U[c] = 0`, or `U.length` if all entries are nonzero. -/
def firstZero (U : List ℕ) : ℕ :=
  firstZeroAux U U.length

theorem firstZeroAux_spec (U : List ℕ) (fuel : ℕ) (hf : fuel ≤ U.length) :
    let start := U.length - fuel
    let r := firstZeroAux U fuel
    start ≤ r ∧ r ≤ U.length ∧
    (∀ j, start ≤ j → j < r → U.getD j 1 ≠ 0) ∧
    (r < U.length → U.getD r 1 = 0) := by
  induction fuel with
  | zero =>
    dsimp only [firstZeroAux]
    exact ⟨le_rfl, le_rfl, fun j h1 h2 => by wr_omega, fun h => by wr_omega⟩
  | succ f ih =>
    dsimp only [firstZeroAux]
    split_ifs with h0
    · refine ⟨le_rfl, by wr_omega, fun j hj1 hj2 => by wr_omega, fun _ => h0⟩
    · have ⟨h1, h2, h3, h4⟩ := ih (by wr_omega)
      refine ⟨by wr_omega, h2, ?_, h4⟩
      intro j hj1 hj2
      by_cases hj : j = U.length - (f + 1)
      · subst hj; exact h0
      · exact h3 j (by wr_omega) hj2

theorem firstZero_spec (U : List ℕ) :
    firstZero U ≤ U.length ∧
    (∀ j < firstZero U, U.getD j 1 ≠ 0) ∧
    (firstZero U < U.length → U.getD (firstZero U) 1 = 0) := by
  have h := firstZeroAux_spec U U.length le_rfl
  simp only [Nat.sub_self, Nat.zero_le, forall_const] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem firstZero_lt_of_exists (U : List ℕ) (h : ∃ c < U.length, U.getD c 1 = 0) :
    firstZero U < U.length := by
  obtain ⟨c, hc, hzc⟩ := h
  have ⟨hle, hne, _⟩ := firstZero_spec U
  by_contra hge
  have heq : firstZero U = U.length := by wr_omega
  exact hne c (by wr_omega) hzc

/-- Pure functional pass 1 on bag entries `xs`: mark colors of already-visited vertices. -/
def markInheritedFold (visited col : List ℕ) (xs : List ℕ) (used bs : List ℕ) :
    List ℕ × List ℕ :=
  xs.foldl (fun (u, b) v =>
    if visited.getD v 0 = 1 then
      let c := col.getD v 0
      (u.set c 1, b.set c 1)
    else (u, b)) (used, bs)

theorem length_markInheritedFold (visited col xs used bs : List ℕ) :
    (markInheritedFold visited col xs used bs).1.length = used.length ∧
    (markInheritedFold visited col xs used bs).2.length = bs.length := by
  induction xs generalizing used bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons v vs ih =>
    unfold markInheritedFold at ih ⊢
    simp only [List.foldl_cons]
    split_ifs
    · have ⟨h1, h2⟩ := ih (used.set (col.getD v 0) 1) (bs.set (col.getD v 0) 1)
      simp only [List.length_set] at h1 h2; exact ⟨h1, h2⟩
    · exact ih used bs

theorem markInheritedFold_spec (visited col xs : List ℕ) (kPlus1 : ℕ)
    (hcol : ∀ v ∈ xs, visited.getD v 0 = 1 → col.getD v 0 < kPlus1) :
    let res := markInheritedFold visited col xs (List.replicate kPlus1 0) (List.replicate kPlus1 0)
    res.1.length = kPlus1 ∧ res.2.length = kPlus1 ∧
    (∀ c < kPlus1,
      (res.1.getD c 0 = 1 ↔ ∃ v ∈ xs, visited.getD v 0 = 1 ∧ col.getD v 0 = c) ∧
      (res.1.getD c 0 = 0 ∨ res.1.getD c 0 = 1) ∧
      res.2.getD c 0 = res.1.getD c 0) := by
  suffices ∀ (xs : List ℕ) (u b : List ℕ),
      u.length = kPlus1 → b.length = kPlus1 →
      (∀ c < kPlus1, (u.getD c 0 = 0 ∨ u.getD c 0 = 1) ∧ b.getD c 0 = u.getD c 0) →
      (∀ v ∈ xs, visited.getD v 0 = 1 → col.getD v 0 < kPlus1) →
      let res := markInheritedFold visited col xs u b
      res.1.length = kPlus1 ∧ res.2.length = kPlus1 ∧
      (∀ c < kPlus1,
        (res.1.getD c 0 = 1 ↔ u.getD c 0 = 1 ∨ ∃ v ∈ xs, visited.getD v 0 = 1 ∧ col.getD v 0 = c) ∧
        (res.1.getD c 0 = 0 ∨ res.1.getD c 0 = 1) ∧
        res.2.getD c 0 = res.1.getD c 0) by
    have h0 := this xs (List.replicate kPlus1 0) (List.replicate kPlus1 0)
      (List.length_replicate) (List.length_replicate)
      (fun c hc => ⟨Or.inl (getD_replicate hc 0 0), rfl⟩) hcol
    refine ⟨h0.1, h0.2.1, fun c hc => ?_⟩
    have hc0 := h0.2.2 c hc
    rw [getD_replicate hc 0 0] at hc0
    exact ⟨by simpa using hc0.1, hc0.2.1, hc0.2.2⟩
  intro xs
  induction xs with
  | nil =>
    intro u b hu hb hub _
    refine ⟨hu, hb, fun c hc => ?_⟩
    exact ⟨by simp [markInheritedFold], (hub c hc).1, (hub c hc).2⟩
  | cons v vs ih =>
    intro u b hu hb hub hcv
    have hcons : markInheritedFold visited col (v :: vs) u b =
        if visited.getD v 0 = 1 then
          markInheritedFold visited col vs (u.set (col.getD v 0) 1) (b.set (col.getD v 0) 1)
        else markInheritedFold visited col vs u b := by
      unfold markInheritedFold; simp only [List.foldl_cons]; split_ifs <;> rfl
    dsimp only
    rw [hcons]
    have hcv_tl : ∀ w ∈ vs, visited.getD w 0 = 1 → col.getD w 0 < kPlus1 :=
      fun w hw => hcv w (List.mem_cons_of_mem v hw)
    split_ifs with hvis
    · have hclt : col.getD v 0 < kPlus1 := hcv v (List.mem_cons_self ..) hvis
      have hub' : ∀ c < kPlus1, ((u.set (col.getD v 0) 1).getD c 0 = 0 ∨
          (u.set (col.getD v 0) 1).getD c 0 = 1) ∧
          (b.set (col.getD v 0) 1).getD c 0 = (u.set (col.getD v 0) 1).getD c 0 := by
        intro c hc
        by_cases hce : col.getD v 0 = c
        · rw [hce, getD_set_self u (by wr_omega), getD_set_self b (by wr_omega)]
          exact ⟨Or.inr rfl, rfl⟩
        · rw [getD_set_ne u hce, getD_set_ne b hce]
          exact hub c hc
      have hrec := ih (u.set (col.getD v 0) 1) (b.set (col.getD v 0) 1)
        (by simp [hu]) (by simp [hb]) hub' hcv_tl
      refine ⟨hrec.1, hrec.2.1, fun c hc => ?_⟩
      have hrc := hrec.2.2 c hc
      refine ⟨?_, hrc.2.1, hrc.2.2⟩
      rw [hrc.1]
      by_cases hce : col.getD v 0 = c
      · rw [hce, getD_set_self u (by wr_omega)]
        simp only [true_or, true_iff]
        right; exact ⟨v, List.mem_cons_self .., hvis, hce⟩
      · rw [getD_set_ne u hce]
        constructor
        · rintro (hu1 | ⟨w, hw, hwv, hwc⟩)
          · exact Or.inl hu1
          · exact Or.inr ⟨w, List.mem_cons_of_mem v hw, hwv, hwc⟩
        · rintro (hu1 | ⟨w, hw, hwv, hwc⟩)
          · exact Or.inl hu1
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact absurd hwc hce
            · exact Or.inr ⟨w, hw', hwv, hwc⟩
    · have hrec := ih u b hu hb hub hcv_tl
      refine ⟨hrec.1, hrec.2.1, fun c hc => ?_⟩
      have hrc := hrec.2.2 c hc
      refine ⟨?_, hrc.2.1, hrc.2.2⟩
      rw [hrc.1]
      constructor
      · rintro (hu1 | ⟨w, hw, hwv, hwc⟩)
        · exact Or.inl hu1
        · exact Or.inr ⟨w, List.mem_cons_of_mem v hw, hwv, hwc⟩
      · rintro (hu1 | ⟨w, hw, hwv, hwc⟩)
        · exact Or.inl hu1
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact absurd hwv hvis
          · exact Or.inr ⟨w, hw', hwv, hwc⟩

/-- State threaded through greedy coloring and vertex attachment. -/
structure ColorState where
  visited : List ℕ
  birth : List ℕ
  col : List ℕ
  tLabel : List ℕ
  tLeft : List ℕ
  vertNode : List ℕ
  nxt : ℕ

/-- State threaded through `assignBorn` for a single bag `t`. -/
structure BagAssignState extends ColorState where
  used : List ℕ
  bs : List ℕ

/-- One step of `assignBorn` on bag `t` for entry `v`. -/
def assignBornStep (lv baseVert t : ℕ) (vLabel : List ℕ) (st : BagAssignState) (v : ℕ) :
    BagAssignState :=
  if st.visited.getD v 0 = 0 then
    let c := firstZero st.used
    let vl := vLabel.getD v 0
    let code := baseVert + c * lv + vl
    let oldL := st.tLeft.getD t 0
    { visited := st.visited.set v 1
      birth := st.birth.set v t
      col := st.col.set v c
      used := st.used.set c 1
      bs := st.bs.set c 2
      tLabel := st.tLabel.set st.nxt code
      tLeft := (st.tLeft.set st.nxt oldL).set t st.nxt
      vertNode := st.vertNode.set v st.nxt
      nxt := st.nxt + 1 }
  else st

/-- Pure functional pass 2 on bag `t` with bag entries `xs`. -/
def assignBornFold (lv baseVert t : ℕ) (vLabel xs : List ℕ) (st : BagAssignState) :
    BagAssignState :=
  xs.foldl (assignBornStep lv baseVert t vLabel) st

theorem assignBornFold_lengths (lv baseVert t : ℕ) (vLabel xs : List ℕ) (st : BagAssignState) :
    let res := assignBornFold lv baseVert t vLabel xs st
    res.visited.length = st.visited.length ∧
    res.birth.length = st.birth.length ∧
    res.col.length = st.col.length ∧
    res.used.length = st.used.length ∧
    res.bs.length = st.bs.length ∧
    res.tLabel.length = st.tLabel.length ∧
    res.tLeft.length = st.tLeft.length ∧
    res.vertNode.length = st.vertNode.length := by
  induction xs generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons v vs ih =>
    unfold assignBornFold at ih ⊢
    simp only [List.foldl_cons]
    have hstep := ih (assignBornStep lv baseVert t vLabel st v)
    dsimp only [assignBornStep] at hstep ⊢
    split_ifs at hstep ⊢
    · simp only [List.length_set] at hstep; exact hstep
    · exact hstep

/-- Pack a list of trits (`0, 1, 2`) of length `n` using Horner's rule from the high index down. -/
def packBagListAux (bs : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let prev := packBagListAux bs j
    prev + prev + prev + bs.getD (bs.length - 1 - j) 0

/-- Pack a list of trits (`0, 1, 2`) into a base-3 natural number matching `packTernary`. -/
def packBagList (bs : List ℕ) : ℕ :=
  packBagListAux bs bs.length

theorem packBagListAux_eq_packTernary (bs : List ℕ) (hb : ∀ x ∈ bs, x < 3)
    (j : ℕ) (hj : j ≤ bs.length) :
    packBagListAux bs j =
      packTernary (fun i : Fin j =>
        ⟨bs[bs.length - j + i.1]'(by wr_omega), hb _ (List.getElem_mem _)⟩) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hprev := ih (by wr_omega)
    have hstep : packBagListAux bs (j + 1) =
        packBagListAux bs j + packBagListAux bs j + packBagListAux bs j +
          bs.getD (bs.length - 1 - j) 0 := rfl
    rw [hstep, hprev]
    simp only [packTernary]
    have h0 : bs.getD (bs.length - 1 - j) 0 = bs[bs.length - (j + 1) + 0]'(by wr_omega) := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      congr 1; wr_omega
    rw [h0]
    have hfun : (fun i : Fin j =>
        (⟨bs[bs.length - j + i.1]'(by wr_omega), hb _ (List.getElem_mem _)⟩ : Fin 3)) =
        (fun i : Fin j =>
        (⟨bs[bs.length - (j + 1) + i.succ.1]'(by wr_omega), hb _ (List.getElem_mem _)⟩ : Fin 3)) := by
      funext i; apply Fin.ext; dsimp only; congr 1
      have hi2 : i.1 < j := i.2
      simp only [Fin.val_succ]; wr_omega
    rw [hfun]
    simp only [Fin.val_zero]
    wr_omega

theorem packBagList_eq_packTernary {k : ℕ} (bs : List ℕ) (hlen : bs.length = k + 1)
    (hb : ∀ x ∈ bs, x < 3) :
    packBagList bs =
      packTernary (fun c : Fin (k + 1) => ⟨bs[c.1]'(by wr_omega), hb _ (List.getElem_mem _)⟩) := by
  unfold packBagList
  rw [packBagListAux_eq_packTernary bs hb bs.length le_rfl]
  have hcast : ∀ (n m : ℕ) (hnm : n = m) (f : Fin n → Fin 3) (g : Fin m → Fin 3),
      (∀ (i : ℕ) (hi : i < n), f ⟨i, hi⟩ = g ⟨i, hnm ▸ hi⟩) →
      packTernary f = packTernary g := by
    intro n m hnm; subst hnm; intro f g hfg
    congr 1; funext i; exact hfg i.1 i.2
  refine hcast bs.length (k + 1) hlen _ _ fun i hi => ?_
  apply Fin.ext; dsimp only; congr 1; wr_omega

/-- Process one bag `t` in `colorAllBags`. -/
def colorBagStep (k lv : ℕ) (D : TreeDecomp) (vLabel : List ℕ) (st : ColorState) (t : ℕ) :
    ColorState :=
  let baseVert := 3 ^ (k + 1) + 1
  let xs := D.bags.getD t []
  let (u1, b1) := markInheritedFold st.visited st.col xs
    (List.replicate (k + 1) 0) (List.replicate (k + 1) 0)
  let st2 := assignBornFold lv baseVert t vLabel xs
    { st with used := u1, bs := b1 }
  let code := packBagList st2.bs
  { visited := st2.visited
    birth := st2.birth
    col := st2.col
    tLabel := st2.tLabel.set t code
    tLeft := st2.tLeft
    vertNode := st2.vertNode
    nxt := st2.nxt }

/-- Initial `ColorState` before scanning any bags. -/
def initColorState (n kBags maxNodes : ℕ) : ColorState where
  visited := List.replicate n 0
  birth := List.replicate n 0
  col := List.replicate n 0
  tLabel := List.replicate maxNodes 0
  tLeft := List.replicate maxNodes maxNodes
  vertNode := List.replicate n 0
  nxt := kBags

/-- Full functional execution of `colorAllBags` along bag ordering `ord`. -/
def colorAllBagsFold (k lv : ℕ) (D : TreeDecomp) (vLabel ord : List ℕ) (st : ColorState) :
    ColorState :=
  ord.foldl (colorBagStep k lv D vLabel) st

/-! ## Correctness of the pure greedy coloring -/

/-- Left-leaning chain predicate in `tLeft`: starting from `head`, following `tLeft` visits
exactly the nodes `nodes` (ending at sentinel `maxNodes`). -/
def IsLeftChain (tLeft : List ℕ) (maxNodes : ℕ) : ℕ → List ℕ → Prop
  | head, [] => head = maxNodes
  | head, u :: us => head = u ∧ u < tLeft.length ∧ IsLeftChain tLeft maxNodes (tLeft.getD u 0) us

theorem isLeftChain_congr {tLeft tLeft' : List ℕ} {maxNodes head : ℕ} {us : List ℕ}
    (hch : IsLeftChain tLeft maxNodes head us)
    (hlen : tLeft'.length = tLeft.length)
    (hag : ∀ u ∈ us, tLeft'.getD u 0 = tLeft.getD u 0) :
    IsLeftChain tLeft' maxNodes head us := by
  induction us generalizing head with
  | nil => exact hch
  | cons u rest ih =>
    obtain ⟨heq, hult, hrest⟩ := hch
    refine ⟨heq, by wr_omega, ?_⟩
    rw [hag u (List.mem_cons_self ..)]
    exact ih hrest fun x hx => hag x (List.mem_cons_of_mem u hx)

theorem isLeftChain_prepend {tLeft : List ℕ} {maxNodes t nxt : ℕ} {us : List ℕ}
    (hch : IsLeftChain tLeft maxNodes (tLeft.getD t 0) us)
    (hnxt : nxt < tLeft.length) (hnot : nxt ∉ us) (ht : t < tLeft.length) (ht_ne : t ≠ nxt)
    (ht_not : t ∉ us) :
    let tLeft' := (tLeft.set nxt (tLeft.getD t 0)).set t nxt
    IsLeftChain tLeft' maxNodes (tLeft'.getD t 0) (nxt :: us) := by
  intro tLeft'
  have hget_t : tLeft'.getD t 0 = nxt :=
    getD_set_self (tLeft.set nxt (tLeft.getD t 0)) (by simp [ht]) nxt 0
  have hget_nxt : tLeft'.getD nxt 0 = tLeft.getD t 0 := by
    simp only [tLeft']
    rw [getD_set_ne _ ht_ne, getD_set_self _ hnxt]
  refine ⟨hget_t, by simp [tLeft', hnxt], ?_⟩
  rw [hget_nxt]
  refine isLeftChain_congr hch (by simp [tLeft']) fun u hu => ?_
  have hunxt : u ≠ nxt := fun h => hnot (h ▸ hu)
  have hut : u ≠ t := fun h => ht_not (h ▸ hu)
  simp only [tLeft']
  rw [getD_set_ne _ hut.symm, getD_set_ne _ hunxt.symm]

/-- Invariant maintained after processing the first `idx` bags of `ord`. -/
structure ColorInv (L : LabelledGraph) (D : TreeDecomp) (lv le k maxNodes : ℕ)
    (R : TreeRooting D) (ord : List ℕ) (idx : ℕ) (st : ColorState) : Prop where
  len_vis : st.visited.length = L.graph.n
  len_birth : st.birth.length = L.graph.n
  len_col : st.col.length = L.graph.n
  len_tLabel : st.tLabel.length = maxNodes
  len_tLeft : st.tLeft.length = maxNodes
  len_vertNode : st.vertNode.length = L.graph.n
  nxt_ge : D.k ≤ st.nxt
  nxt_eq : st.nxt = D.k + ((Finset.univ : Finset (Fin L.graph.n)).filter fun v => st.visited.getD v.1 0 = 1).card
  vis_bool : ∀ v : Fin L.graph.n, st.visited.getD v.1 0 = 0 ∨ st.visited.getD v.1 0 = 1
  vis_iff : ∀ v : Fin L.graph.n,
    st.visited.getD v.1 0 = 1 ↔ ∃ j < idx, ∃ hj : j < ord.length, v.1 ∈ D.bag (ord[j]'hj)
  birth_lt : ∀ v : Fin L.graph.n, st.visited.getD v.1 0 = 1 → st.birth.getD v.1 0 < D.k
  birth_seen : ∀ v : Fin L.graph.n, st.visited.getD v.1 0 = 1 →
    ∃ j < idx, ∃ hj : j < ord.length, ord[j]'hj = st.birth.getD v.1 0
  birth_mem : ∀ v : Fin L.graph.n, st.visited.getD v.1 0 = 1 → v.1 ∈ D.bag (st.birth.getD v.1 0)
  birth_anc : ∀ (v : Fin L.graph.n) (hv : st.visited.getD v.1 0 = 1) (t : Fin D.k),
    v.1 ∈ D.bag t → R.IsAncestor ⟨st.birth.getD v.1 0, birth_lt v hv⟩ t
  col_lt : ∀ v : Fin L.graph.n, st.visited.getD v.1 0 = 1 → st.col.getD v.1 0 < k + 1
  col_inj_seen : ∀ (j : ℕ) (hj : j < idx) (hjl : j < ord.length) (u v : Fin L.graph.n),
    u.1 ∈ D.bag (ord[j]'hjl) → v.1 ∈ D.bag (ord[j]'hjl) →
    st.col.getD u.1 0 = st.col.getD v.1 0 → u = v
  vertNode_range : ∀ v : Fin L.graph.n, st.visited.getD v.1 0 = 1 →
    D.k ≤ st.vertNode.getD v.1 0 ∧ st.vertNode.getD v.1 0 < st.nxt
  vertNode_inj : ∀ u v : Fin L.graph.n,
    st.visited.getD u.1 0 = 1 → st.visited.getD v.1 0 = 1 →
    st.vertNode.getD u.1 0 = st.vertNode.getD v.1 0 → u = v
  vertLabel : ∀ (v : Fin L.graph.n) (hv : st.visited.getD v.1 0 = 1)
    (hvl : v.1 < L.vLabel.length) (hlv : L.vLabel[v.1]'hvl < lv),
    st.tLabel.getD (st.vertNode.getD v.1 0) 0 =
      (codeVert (k := k) (lv := lv) (le := le) ⟨st.col.getD v.1 0, col_lt v hv⟩
        ⟨L.vLabel[v.1]'hvl, hlv⟩).1
  bagLabel_seen : ∀ (j : ℕ) (hj : j < idx) (hjl : j < ord.length),
    st.tLabel.getD (ord[j]'hjl) 0 =
      packTernary (fun c : Fin (k + 1) =>
        if ∃ v : Fin L.graph.n, v.1 ∈ D.bag (ord[j]'hjl) ∧ st.col.getD v.1 0 = c.1 ∧
            st.birth.getD v.1 0 = ord[j]'hjl then ⟨2, by wr_omega⟩
        else if ∃ v : Fin L.graph.n, v.1 ∈ D.bag (ord[j]'hjl) ∧ st.col.getD v.1 0 = c.1 then ⟨1, by wr_omega⟩
        else ⟨0, by wr_omega⟩)
  unseen_left : ∀ t : Fin D.k, (∀ j < idx, ∀ hj : j < ord.length, ord[j]'hj ≠ t.1) →
    st.tLeft.getD t.1 0 = maxNodes
  vertChains : ∀ t : Fin D.k, ∃ vs : List (Fin L.graph.n),
    vs.Nodup ∧
    (∀ v : Fin L.graph.n, v ∈ vs ↔ st.visited.getD v.1 0 = 1 ∧ st.birth.getD v.1 0 = t.1) ∧
    IsLeftChain st.tLeft maxNodes (st.tLeft.getD t.1 0) (vs.map fun v => st.vertNode.getD v.1 0)

theorem initColorState_inv (L : LabelledGraph) (D : TreeDecomp) (lv le k maxNodes : ℕ)
    (R : TreeRooting D) (ord : List ℕ) (hmax : D.k ≤ maxNodes) :
    ColorInv L D lv le k maxNodes R ord 0 (initColorState L.graph.n D.k maxNodes) where
  len_vis := List.length_replicate
  len_birth := List.length_replicate
  len_col := List.length_replicate
  len_tLabel := List.length_replicate
  len_tLeft := List.length_replicate
  len_vertNode := List.length_replicate
  nxt_ge := le_rfl
  nxt_eq := by
    have h0 : ∀ v : Fin L.graph.n, (List.replicate L.graph.n 0).getD v.1 0 = 0 := fun v =>
      getD_replicate v.2 0 0
    simp [initColorState, h0]
  vis_bool v := Or.inl (getD_replicate v.2 0 0)
  vis_iff v := by
    simp only [initColorState, getD_replicate v.2 0 0, zero_ne_one, false_iff, not_exists]
    intro j hj; wr_omega
  birth_lt v hv := by simp only [initColorState, getD_replicate v.2 0 0] at hv; wr_omega
  birth_seen v hv := by simp only [initColorState, getD_replicate v.2 0 0] at hv; wr_omega
  birth_mem v hv := by simp only [initColorState, getD_replicate v.2 0 0] at hv; wr_omega
  birth_anc v hv := by simp only [initColorState, getD_replicate v.2 0 0] at hv; wr_omega
  col_lt v hv := by simp only [initColorState, getD_replicate v.2 0 0] at hv; wr_omega
  col_inj_seen _ hj := by wr_omega
  vertNode_range v hv := by simp only [initColorState, getD_replicate v.2 0 0] at hv; wr_omega
  vertNode_inj u _ hu := by simp only [initColorState, getD_replicate u.2 0 0] at hu; wr_omega
  vertLabel v hv := by simp only [initColorState, getD_replicate v.2 0 0] at hv; wr_omega
  bagLabel_seen _ hj := by wr_omega
  unseen_left t _ := getD_replicate (by wr_omega : t.1 < maxNodes) maxNodes 0
  vertChains t := by
    refine ⟨[], List.nodup_nil, fun v => ?_, ?_⟩
    · simp only [List.not_mem_nil, initColorState, getD_replicate v.2 0 0, zero_ne_one,
        false_and, iff_self]
    · exact getD_replicate (by wr_omega : t.1 < maxNodes) maxNodes 0

/-- Inner invariant during pass 2 (`assignBornFold`) on bag `t = ord[idx]`. -/
private structure InnerBagInv (L : LabelledGraph) (D : TreeDecomp) (lv le k maxNodes : ℕ)
    (R : TreeRooting D) (ord : List ℕ) (idx : ℕ) (t : Fin D.k)
    (st0 : ColorState) (st : BagAssignState) (processed : List ℕ) : Prop where
  len_vis : st.visited.length = L.graph.n
  len_birth : st.birth.length = L.graph.n
  len_col : st.col.length = L.graph.n
  len_used : st.used.length = k + 1
  len_bs : st.bs.length = k + 1
  len_tLabel : st.tLabel.length = maxNodes
  len_tLeft : st.tLeft.length = maxNodes
  len_vertNode : st.vertNode.length = L.graph.n
  nxt_ge : st0.nxt ≤ st.nxt
  nxt_eq : st.nxt = D.k + ((Finset.univ : Finset (Fin L.graph.n)).filter fun v => st.visited.getD v.1 0 = 1).card
  vis_bool : ∀ v : Fin L.graph.n, st.visited.getD v.1 0 = 0 ∨ st.visited.getD v.1 0 = 1
  vis_mono : ∀ v : Fin L.graph.n, st0.visited.getD v.1 0 = 1 → st.visited.getD v.1 0 = 1
  vis_new_in_bag : ∀ v : Fin L.graph.n, st0.visited.getD v.1 0 = 0 → st.visited.getD v.1 0 = 1 →
    v.1 ∈ D.bag t
  vis_processed : ∀ v ∈ processed, st.visited.getD v 0 = 1
  old_unchanged : ∀ v : Fin L.graph.n, st0.visited.getD v.1 0 = 1 →
    st.birth.getD v.1 0 = st0.birth.getD v.1 0 ∧
    st.col.getD v.1 0 = st0.col.getD v.1 0 ∧
    st.vertNode.getD v.1 0 = st0.vertNode.getD v.1 0
  new_birth : ∀ v : Fin L.graph.n, st0.visited.getD v.1 0 = 0 → st.visited.getD v.1 0 = 1 →
    st.birth.getD v.1 0 = t.1
  col_lt : ∀ v : Fin L.graph.n, st.visited.getD v.1 0 = 1 → st.col.getD v.1 0 < k + 1
  col_inj_t : ∀ u v : Fin L.graph.n, u.1 ∈ D.bag t → v.1 ∈ D.bag t →
    st.visited.getD u.1 0 = 1 → st.visited.getD v.1 0 = 1 →
    st.col.getD u.1 0 = st.col.getD v.1 0 → u = v
  used_iff : ∀ c < k + 1,
    (st.used.getD c 0 = 1 ↔ ∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ st.visited.getD v.1 0 = 1 ∧ st.col.getD v.1 0 = c) ∧
    (st.used.getD c 0 = 0 ∨ st.used.getD c 0 = 1)
  bs_eq : ∀ c < k + 1,
    st.bs.getD c 0 =
      if ∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ st.visited.getD v.1 0 = 1 ∧
          st.col.getD v.1 0 = c ∧ st.birth.getD v.1 0 = t.1 then 2
      else if ∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ st.visited.getD v.1 0 = 1 ∧
          st.col.getD v.1 0 = c then 1
      else 0
  vertNode_range : ∀ v : Fin L.graph.n, st.visited.getD v.1 0 = 1 →
    D.k ≤ st.vertNode.getD v.1 0 ∧ st.vertNode.getD v.1 0 < st.nxt
  vertNode_inj : ∀ u v : Fin L.graph.n,
    st.visited.getD u.1 0 = 1 → st.visited.getD v.1 0 = 1 →
    st.vertNode.getD u.1 0 = st.vertNode.getD v.1 0 → u = v
  tLabel_old : ∀ i < st0.nxt, st.tLabel.getD i 0 = st0.tLabel.getD i 0
  vertLabel : ∀ (v : Fin L.graph.n) (hv : st.visited.getD v.1 0 = 1)
    (hvl : v.1 < L.vLabel.length) (hlv : L.vLabel[v.1]'hvl < lv),
    st.tLabel.getD (st.vertNode.getD v.1 0) 0 =
      (codeVert (k := k) (lv := lv) (le := le) ⟨st.col.getD v.1 0, col_lt v hv⟩
        ⟨L.vLabel[v.1]'hvl, hlv⟩).1
  tLeft_other : ∀ i < st0.nxt, i ≠ t.1 → st.tLeft.getD i 0 = st0.tLeft.getD i 0
  chain_t : ∃ vs : List (Fin L.graph.n),
    vs.Nodup ∧
    (∀ v : Fin L.graph.n, v ∈ vs ↔ st0.visited.getD v.1 0 = 0 ∧ st.visited.getD v.1 0 = 1) ∧
    IsLeftChain st.tLeft maxNodes (st.tLeft.getD t.1 0) (vs.map fun v => st.vertNode.getD v.1 0)

/-- Pigeonhole lemma: if `v ∈ D.bag t` is unvisited and `(D.bag t).card ≤ k + 1`, then
`firstZero st.used < k + 1`. -/
private theorem firstZero_used_lt {L : LabelledGraph} {D : TreeDecomp} {lv le k maxNodes : ℕ}
    {R : TreeRooting D} {ord : List ℕ} {idx : ℕ} {t : Fin D.k}
    {st0 : ColorState} {st : BagAssignState} {processed : List ℕ}
    (hW : WidthAtMost D k) (hinv : InnerBagInv L D lv le k maxNodes R ord idx t st0 st processed)
    {v : Fin L.graph.n} (hvt : v.1 ∈ D.bag t) (hv0 : st.visited.getD v.1 0 = 0) :
    firstZero st.used < k + 1 := by
  have hlen : st.used.length = k + 1 := hinv.len_used
  rw [← hlen]
  refine firstZero_lt_of_exists st.used ?_
  by_contra hnone
  push_neg at hnone
  -- Every color `c < k + 1` has `used[c] = 1`, hence comes from some visited vertex in `D.bag t`.
  let S : Finset ℕ := (D.bag t).filter (fun u => st.visited.getD u 0 = 1)
  have hv_not : v.1 ∉ S := by
    simp only [S, Finset.mem_filter, hv0, zero_ne_one, and_false, not_false_eq_true]
  have hS_ssub : S ⊂ D.bag t := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun h => hv_not (h ▸ hvt)⟩
  have hS_lt : S.card < k + 1 := lt_of_lt_of_le (Finset.card_lt_card hS_ssub) (hW t)
  -- Map `Fin (k + 1)` injectively? Even simpler: `Finset.range (k + 1) ⊆ S.image (fun u => st.col.getD u 0)`!
  have hsub : Finset.range (k + 1) ⊆ S.image (fun u => st.col.getD u 0) := by
    intro c hc
    have hclt : c < k + 1 := Finset.mem_range.mp hc
    have hne : st.used.getD c 1 ≠ 0 := hnone c (by wr_omega)
    have hget : st.used.getD c 0 = st.used.getD c 1 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    have hu1 : st.used.getD c 0 = 1 := by
      rcases (hinv.used_iff c hclt).2 with h0 | h1
      · wr_omega
      · exact h1
    obtain ⟨u, hut, huv, huc⟩ := (hinv.used_iff c hclt).1.mp hu1
    exact Finset.mem_image.mpr ⟨u.1, Finset.mem_filter.mpr ⟨hut, huv⟩, huc⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have himg := Finset.card_image_le (f := fun u => st.col.getD u 0) (s := S)
  wr_omega

/-- One step of `assignBornStep` preserves `InnerBagInv`. -/
private theorem assignBornStep_preserves_inner
    {L : LabelledGraph} {D : TreeDecomp} {lv le k maxNodes : ℕ}
    {R : TreeRooting D} {ord : List ℕ} {idx : ℕ} {t : Fin D.k}
    {st0 : ColorState} {st : BagAssignState} {processed : List ℕ}
    (hL : L.IsValid lv le) (hD : D.IsTreeDecomposition L.graph) (hW : WidthAtMost D k)
    (hmax : D.k + L.graph.n ≤ maxNodes)
    (h0_bool : ∀ u : Fin L.graph.n, st0.visited.getD u.1 0 = 0 ∨ st0.visited.getD u.1 0 = 1)
    (hinv : InnerBagInv L D lv le k maxNodes R ord idx t st0 st processed)
    {v : ℕ} (hv_bag : v ∈ D.bag t) :
    InnerBagInv L D lv le k maxNodes R ord idx t st0
      (assignBornStep lv (3 ^ (k + 1) + 1) t.1 L.vLabel st v) (processed ++ [v]) := by
  have hv_lt : v < L.graph.n := hD.2.2.2.2.1 t v hv_bag
  let vf : Fin L.graph.n := ⟨v, hv_lt⟩
  unfold assignBornStep
  split_ifs with hv0
  · wr_set c := firstZero st.used
    have hclt : c < k + 1 := firstZero_used_lt hW hinv (v := vf) hv_bag hv0
    have hc_free : st.used.getD c 0 = 0 := by
      have hz := (firstZero_spec st.used).2.2 (by rw [hinv.len_used]; exact hclt)
      rw [List.getD_eq_getElem _ _ (by rw [hinv.len_used]; exact hclt)] at hz ⊢
      exact hz
    have h_card_lt : ((Finset.univ : Finset (Fin L.graph.n)).filter fun u => st.visited.getD u.1 0 = 1).card < L.graph.n := by
      have hsub : ((Finset.univ : Finset (Fin L.graph.n)).filter fun u => st.visited.getD u.1 0 = 1) ⊂ Finset.univ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have hmem : vf ∈ (Finset.univ : Finset (Fin L.graph.n)).filter fun u => st.visited.getD u.1 0 = 1 :=
          h.symm ▸ Finset.mem_univ vf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, vf, hv0, zero_ne_one] at hmem
      have := Finset.card_lt_card hsub
      simpa [Fintype.card_fin] using this
    have hnxt_lt : st.nxt < maxNodes := by have := hinv.nxt_eq; wr_omega
    have hnxt_ge_k : D.k ≤ st.nxt := by have := hinv.nxt_eq; wr_omega
    have ht_lt : t.1 < maxNodes := by wr_omega
    have ht_ne_nxt : t.1 ≠ st.nxt := by wr_omega
    have hv0_st0 : st0.visited.getD v 0 = 0 := by
      rcases h0_bool vf with h0 | h1
      · exact h0
      · have h1' := hinv.vis_mono vf h1; dsimp only [vf] at h1'; wr_omega
    have hc_not_used : ∀ u : Fin L.graph.n, u.1 ∈ D.bag t → st.visited.getD u.1 0 = 1 →
        st.col.getD u.1 0 ≠ c := by
      intro u hut huv huc
      have h1 : st.used.getD c 0 = 1 := (hinv.used_iff c hclt).1.mpr ⟨u, hut, huv, huc⟩
      wr_omega
    have hfilt_eq : ((Finset.univ : Finset (Fin L.graph.n)).filter fun u => (st.visited.set v 1).getD u.1 0 = 1) =
        insert vf ((Finset.univ : Finset (Fin L.graph.n)).filter fun u => st.visited.getD u.1 0 = 1) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases huv : u = vf
      · subst huv
        simp only [vf, getD_set_self st.visited (by rw [hinv.len_vis]; exact hv_lt), true_or, iff_true]
      · have hne : v ≠ u.1 := fun h => huv (Fin.ext h.symm)
        simp only [getD_set_ne st.visited hne, huv, false_or]
    have hvf_not_filt : vf ∉ (Finset.univ : Finset (Fin L.graph.n)).filter fun u => st.visited.getD u.1 0 = 1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vf, hv0, zero_ne_one, not_false_eq_true]
    have hnxt_eq' : st.nxt + 1 = D.k + ((Finset.univ : Finset (Fin L.graph.n)).filter
        fun u => (st.visited.set v 1).getD u.1 0 = 1).card := by
      rw [hfilt_eq, Finset.card_insert_of_notMem hvf_not_filt, hinv.nxt_eq]; wr_omega
    have hcol_lt' : ∀ u : Fin L.graph.n, (st.visited.set v 1).getD u.1 0 = 1 → (st.col.set v c).getD u.1 0 < k + 1 := by
      intro u hu
      by_cases huv : u.1 = v
      · rw [huv, getD_set_self st.col (by rw [hinv.len_col]; exact hv_lt)]; exact hclt
      · rw [getD_set_ne st.visited (Ne.symm huv)] at hu
        rw [getD_set_ne st.col (Ne.symm huv)]
        exact hinv.col_lt u hu
    refine
      { len_vis := by simp [hinv.len_vis]
        len_birth := by simp [hinv.len_birth]
        len_col := by simp [hinv.len_col]
        len_used := by simp [hinv.len_used]
        len_bs := by simp [hinv.len_bs]
        len_tLabel := by simp [hinv.len_tLabel]
        len_tLeft := by simp [hinv.len_tLeft]
        len_vertNode := by simp [hinv.len_vertNode]
        nxt_ge := Nat.le_succ_of_le hinv.nxt_ge
        nxt_eq := hnxt_eq'
        vis_bool := fun u => by
          by_cases huv : u.1 = v
          · right; rw [huv, getD_set_self st.visited (by rw [hinv.len_vis]; exact hv_lt)]
          · rw [getD_set_ne st.visited (Ne.symm huv)]; exact hinv.vis_bool u
        vis_mono := fun u hu0 => by
          by_cases huv : u.1 = v
          · rw [huv, getD_set_self st.visited (by rw [hinv.len_vis]; exact hv_lt)]
          · rw [getD_set_ne st.visited (Ne.symm huv)]; exact hinv.vis_mono u hu0
        vis_new_in_bag := fun u hu0 hu1 => by
          by_cases huv : u.1 = v
          · rw [huv]; exact hv_bag
          · rw [getD_set_ne st.visited (Ne.symm huv)] at hu1
            exact hinv.vis_new_in_bag u hu0 hu1
        vis_processed := fun w hw => by
          rcases List.mem_append.mp hw with h1 | h2
          · by_cases hwv : w = v
            · rw [hwv, getD_set_self st.visited (by rw [hinv.len_vis]; exact hv_lt)]
            · rw [getD_set_ne st.visited (Ne.symm hwv)]; exact hinv.vis_processed w h1
          · simp only [List.mem_singleton] at h2; subst h2
            rw [getD_set_self st.visited (by rw [hinv.len_vis]; exact hv_lt)]
        old_unchanged := fun u hu0 => by
          have hne : v ≠ u.1 := fun h => by rw [h] at hv0_st0; wr_omega
          rw [getD_set_ne st.birth hne, getD_set_ne st.col hne, getD_set_ne st.vertNode hne]
          exact hinv.old_unchanged u hu0
        new_birth := fun u hu0 hu1 => by
          by_cases huv : u.1 = v
          · rw [huv, getD_set_self st.birth (by rw [hinv.len_birth]; exact hv_lt)]
          · rw [getD_set_ne st.visited (Ne.symm huv)] at hu1
            rw [getD_set_ne st.birth (Ne.symm huv)]
            exact hinv.new_birth u hu0 hu1
        col_lt := hcol_lt'
        col_inj_t := fun u w hut hwt huv hwv hcol_eq => by
          by_cases hu : u.1 = v
          · by_cases hw : w.1 = v
            · exact Fin.ext (hu.trans hw.symm)
            · rw [hu, getD_set_self st.col (by rw [hinv.len_col]; exact hv_lt),
                getD_set_ne st.col (Ne.symm hw)] at hcol_eq
              rw [getD_set_ne st.visited (Ne.symm hw)] at hwv
              exact absurd hcol_eq.symm (hc_not_used w hwt hwv)
          · by_cases hw : w.1 = v
            · rw [hw, getD_set_self st.col (by rw [hinv.len_col]; exact hv_lt),
                getD_set_ne st.col (Ne.symm hu)] at hcol_eq
              rw [getD_set_ne st.visited (Ne.symm hu)] at huv
              exact absurd hcol_eq (hc_not_used u hut huv)
            · rw [getD_set_ne st.visited (Ne.symm hu)] at huv
              rw [getD_set_ne st.visited (Ne.symm hw)] at hwv
              rw [getD_set_ne st.col (Ne.symm hu), getD_set_ne st.col (Ne.symm hw)] at hcol_eq
              exact hinv.col_inj_t u w hut hwt huv hwv hcol_eq
        used_iff := fun c' hc' => by
          by_cases hcc : c' = c
          · subst hcc
            rw [getD_set_self st.used (by rw [hinv.len_used]; exact hclt)]
            refine ⟨⟨fun _ => ⟨vf, hv_bag,
                getD_set_self st.visited (by rw [hinv.len_vis]; exact hv_lt) 1 0,
                getD_set_self st.col (by rw [hinv.len_col]; exact hv_lt) c 0⟩,
              fun _ => rfl⟩, Or.inr rfl⟩
          · rw [getD_set_ne st.used (Ne.symm hcc)]
            refine ⟨?_, (hinv.used_iff c' hc').2⟩
            rw [(hinv.used_iff c' hc').1]
            constructor
            · rintro ⟨u, hut, huv, huc⟩
              have hne : v ≠ u.1 := fun h => by rw [← h] at huv; wr_omega
              exact ⟨u, hut, by rw [getD_set_ne st.visited hne]; exact huv,
                by rw [getD_set_ne st.col hne]; exact huc⟩
            · rintro ⟨u, hut, huv, huc⟩
              by_cases hu : u.1 = v
              · rw [hu, getD_set_self st.col (by rw [hinv.len_col]; exact hv_lt)] at huc
                exact absurd huc.symm hcc
              · rw [getD_set_ne st.visited (Ne.symm hu)] at huv
                rw [getD_set_ne st.col (Ne.symm hu)] at huc
                exact ⟨u, hut, huv, huc⟩
        bs_eq := fun c' hc' => by
          by_cases hcc : c' = c
          · subst hcc
            rw [getD_set_self st.bs (by rw [hinv.len_bs]; exact hclt)]
            have hex : ∃ u : Fin L.graph.n, u.1 ∈ D.bag t ∧
                (st.visited.set v 1).getD u.1 0 = 1 ∧
                (st.col.set v c).getD u.1 0 = c ∧
                (st.birth.set v t.1).getD u.1 0 = t.1 :=
              ⟨vf, hv_bag,
                getD_set_self st.visited (by rw [hinv.len_vis]; exact hv_lt) 1 0,
                getD_set_self st.col (by rw [hinv.len_col]; exact hv_lt) c 0,
                getD_set_self st.birth (by rw [hinv.len_birth]; exact hv_lt) t.1 0⟩
            rw [if_pos hex]
          · rw [getD_set_ne st.bs (Ne.symm hcc), hinv.bs_eq c' hc']
            have hiff2 : (∃ u : Fin L.graph.n, u.1 ∈ D.bag t ∧ st.visited.getD u.1 0 = 1 ∧
                st.col.getD u.1 0 = c' ∧ st.birth.getD u.1 0 = t.1) ↔
                (∃ u : Fin L.graph.n, u.1 ∈ D.bag t ∧ (st.visited.set v 1).getD u.1 0 = 1 ∧
                (st.col.set v c).getD u.1 0 = c' ∧ (st.birth.set v t.1).getD u.1 0 = t.1) := by
              constructor
              · rintro ⟨u, hut, huv, huc, hub⟩
                have hne : v ≠ u.1 := fun h => by rw [← h] at huv; wr_omega
                exact ⟨u, hut, by rw [getD_set_ne st.visited hne]; exact huv,
                  by rw [getD_set_ne st.col hne]; exact huc,
                  by rw [getD_set_ne st.birth hne]; exact hub⟩
              · rintro ⟨u, hut, huv, huc, hub⟩
                by_cases hu : u.1 = v
                · rw [hu, getD_set_self st.col (by rw [hinv.len_col]; exact hv_lt)] at huc
                  exact absurd huc.symm hcc
                · rw [getD_set_ne st.visited (Ne.symm hu)] at huv
                  rw [getD_set_ne st.col (Ne.symm hu)] at huc
                  rw [getD_set_ne st.birth (Ne.symm hu)] at hub
                  exact ⟨u, hut, huv, huc, hub⟩
            have hiff1 : (∃ u : Fin L.graph.n, u.1 ∈ D.bag t ∧ st.visited.getD u.1 0 = 1 ∧
                st.col.getD u.1 0 = c') ↔
                (∃ u : Fin L.graph.n, u.1 ∈ D.bag t ∧ (st.visited.set v 1).getD u.1 0 = 1 ∧
                (st.col.set v c).getD u.1 0 = c') := by
              constructor
              · rintro ⟨u, hut, huv, huc⟩
                have hne : v ≠ u.1 := fun h => by rw [← h] at huv; wr_omega
                exact ⟨u, hut, by rw [getD_set_ne st.visited hne]; exact huv,
                  by rw [getD_set_ne st.col hne]; exact huc⟩
              · rintro ⟨u, hut, huv, huc⟩
                by_cases hu : u.1 = v
                · rw [hu, getD_set_self st.col (by rw [hinv.len_col]; exact hv_lt)] at huc
                  exact absurd huc.symm hcc
                · rw [getD_set_ne st.visited (Ne.symm hu)] at huv
                  rw [getD_set_ne st.col (Ne.symm hu)] at huc
                  exact ⟨u, hut, huv, huc⟩
            simp only [hiff2, hiff1]
        vertNode_range := fun u hu => by
          by_cases huv : u.1 = v
          · rw [huv, getD_set_self st.vertNode (by rw [hinv.len_vertNode]; exact hv_lt)]
            exact ⟨hnxt_ge_k, Nat.lt_succ_self _⟩
          · rw [getD_set_ne st.visited (Ne.symm huv)] at hu
            rw [getD_set_ne st.vertNode (Ne.symm huv)]
            have hr := hinv.vertNode_range u hu
            exact ⟨hr.1, Nat.lt_succ_of_lt hr.2⟩
        vertNode_inj := fun u w huv hwv heq => by
          by_cases hu : u.1 = v
          · by_cases hw : w.1 = v
            · exact Fin.ext (hu.trans hw.symm)
            · rw [hu, getD_set_self st.vertNode (by rw [hinv.len_vertNode]; exact hv_lt),
                getD_set_ne st.vertNode (Ne.symm hw)] at heq
              rw [getD_set_ne st.visited (Ne.symm hw)] at hwv
              have := (hinv.vertNode_range w hwv).2; wr_omega
          · by_cases hw : w.1 = v
            · rw [hw, getD_set_self st.vertNode (by rw [hinv.len_vertNode]; exact hv_lt),
                getD_set_ne st.vertNode (Ne.symm hu)] at heq
              rw [getD_set_ne st.visited (Ne.symm hu)] at huv
              have := (hinv.vertNode_range u huv).2; wr_omega
            · rw [getD_set_ne st.visited (Ne.symm hu)] at huv
              rw [getD_set_ne st.visited (Ne.symm hw)] at hwv
              rw [getD_set_ne st.vertNode (Ne.symm hu), getD_set_ne st.vertNode (Ne.symm hw)] at heq
              exact hinv.vertNode_inj u w huv hwv heq
        tLabel_old := fun i hi => by
          rw [getD_set_ne st.tLabel (by have := hinv.nxt_ge; wr_omega)]
          exact hinv.tLabel_old i hi
        vertLabel := fun u hu hvl hlv => by
          simp only [codeVert]
          by_cases huv : u.1 = v
          · have huf : u = vf := Fin.ext huv
            subst huf
            simp only [vf]
            rw [getD_set_self st.vertNode (by rw [hinv.len_vertNode]; exact hv_lt),
              getD_set_self st.tLabel (by rw [hinv.len_tLabel]; exact hnxt_lt),
              getD_set_self st.col (by rw [hinv.len_col]; exact hv_lt),
              List.getD_eq_getElem _ _ hvl]
          · rw [getD_set_ne st.visited (Ne.symm huv)] at hu
            have hvn_lt : st.vertNode.getD u.1 0 < st.nxt := (hinv.vertNode_range u hu).2
            rw [getD_set_ne st.vertNode (Ne.symm huv),
              getD_set_ne st.tLabel (by wr_omega),
              getD_set_ne st.col (Ne.symm huv)]
            exact hinv.vertLabel u hu hvl hlv
        tLeft_other := fun i hi hit => by
          have hine : st.nxt ≠ i := by have := hinv.nxt_ge; wr_omega
          rw [getD_set_ne _ (Ne.symm hit), getD_set_ne _ hine]
          exact hinv.tLeft_other i hi hit
        chain_t := by
          obtain ⟨vs, hnd, hmem, hch⟩ := hinv.chain_t
          have hvf_not : vf ∉ vs := fun h => by
            have h2 := ((hmem vf).mp h).2; dsimp only [vf] at h2; wr_omega
          have hmap_eq : vs.map (fun u : Fin L.graph.n => (st.vertNode.set v st.nxt).getD u.1 0) =
              vs.map (fun u : Fin L.graph.n => st.vertNode.getD u.1 0) := by
            refine List.map_congr_left fun u hu => ?_
            have hne : v ≠ u.1 := fun h => hvf_not (Fin.ext (show u.1 = vf.1 from h.symm) ▸ hu)
            exact getD_set_ne st.vertNode hne st.nxt 0
          have hnxt_not : st.nxt ∉ vs.map (fun u : Fin L.graph.n => st.vertNode.getD u.1 0) := by
            simp only [List.mem_map, not_exists, not_and]
            intro u hu heq
            have h1 := ((hmem u).mp hu).2
            have := (hinv.vertNode_range u h1).2
            wr_omega
          have ht_not : t.1 ∉ vs.map (fun u : Fin L.graph.n => st.vertNode.getD u.1 0) := by
            simp only [List.mem_map, not_exists, not_and]
            intro u hu heq
            have h1 := ((hmem u).mp hu).2
            have := (hinv.vertNode_range u h1).1
            wr_omega
          refine ⟨vf :: vs, List.nodup_cons.mpr ⟨hvf_not, hnd⟩, fun u => ?_, ?_⟩
          · simp only [List.mem_cons]
            constructor
            · rintro (rfl | hu)
              · exact ⟨hv0_st0, getD_set_self st.visited (by rw [hinv.len_vis]; exact hv_lt) 1 0⟩
              · obtain ⟨h0, h1⟩ := (hmem u).mp hu
                have hne : v ≠ u.1 := fun h => hvf_not (Fin.ext (show u.1 = vf.1 from h.symm) ▸ hu)
                exact ⟨h0, by rw [getD_set_ne st.visited hne]; exact h1⟩
            · rintro ⟨h0, h1⟩
              by_cases hu : u = vf
              · exact Or.inl hu
              · right
                have hne : v ≠ u.1 := fun h => hu (Fin.ext h.symm)
                rw [getD_set_ne st.visited hne] at h1
                exact (hmem u).mpr ⟨h0, h1⟩
          · simp only [List.map_cons, vf, getD_set_self st.vertNode (by rw [hinv.len_vertNode]; exact hv_lt),
              hmap_eq]
            exact isLeftChain_prepend hch (by rw [hinv.len_tLeft]; exact hnxt_lt) hnxt_not
              (by rw [hinv.len_tLeft]; exact ht_lt) ht_ne_nxt ht_not }
  · have hv1 : st.visited.getD v 0 = 1 := by
      rcases hinv.vis_bool vf with h0 | h1
      · exact absurd h0 hv0
      · exact h1
    exact
      { hinv with
        vis_processed := fun w hw => by
          rcases List.mem_append.mp hw with h1 | h2
          · exact hinv.vis_processed w h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hv1 }

/-- Safety condition for `assignBorn`: whenever an entry `xs[i]` is unvisited, a free color
`< k + 1` exists, `nxt < tLabel.length`, `nxt + 1 < 2 ^ w`, and the generated vertex code fits in a word `< 2 ^ w`. -/
def AssignBornSafe (w lv baseVert t : ℕ) (vLabel xs : List ℕ) (st : BagAssignState) : Prop :=
  ∀ (i : ℕ) (hi : i < xs.length),
    let st_i := assignBornFold lv baseVert t vLabel (xs.take i) st
    let v := xs[i]'hi
    st_i.visited.getD v 0 = 0 →
      firstZero st_i.used < st_i.used.length ∧
      st_i.nxt < st_i.tLabel.length ∧
      st_i.nxt + 1 < 2 ^ w ∧
      baseVert + firstZero st_i.used * lv + vLabel.getD v 0 < 2 ^ w

/-- Helper: `InnerBagInv` holds after folding over any prefix `xs.take i` of `D.bags[t]`. -/
private theorem assignBornFold_take_inner
    {L : LabelledGraph} {D : TreeDecomp} {lv le k maxNodes : ℕ}
    {R : TreeRooting D} {ord : List ℕ} {idx : ℕ} {t : Fin D.k}
    {st0 : ColorState} {st : BagAssignState}
    (hL : L.IsValid lv le) (hD : D.IsTreeDecomposition L.graph) (hW : WidthAtMost D k)
    (hmax : D.k + L.graph.n ≤ maxNodes)
    (h0_bool : ∀ u : Fin L.graph.n, st0.visited.getD u.1 0 = 0 ∨ st0.visited.getD u.1 0 = 1)
    (hinit : InnerBagInv L D lv le k maxNodes R ord idx t st0 st [])
    (i : ℕ) (hi : i ≤ (D.bags.getD t.1 []).length) :
    InnerBagInv L D lv le k maxNodes R ord idx t st0
      (assignBornFold lv (3 ^ (k + 1) + 1) t.1 L.vLabel ((D.bags.getD t.1 []).take i) st)
      ((D.bags.getD t.1 []).take i) := by
  induction i with
  | zero => simpa [assignBornFold] using hinit
  | succ i ih =>
    have hlt : i < (D.bags.getD t.1 []).length := by wr_omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    simp only [assignBornFold, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hv_bag : (D.bags.getD t.1 [])[i]'hlt ∈ D.bag t := by
      simp [TreeDecomp.bag, List.getElem_mem hlt]
    exact assignBornStep_preserves_inner hL hD hW hmax h0_bool (ih (by wr_omega)) hv_bag

/-- One outer step `colorBagStep` preserves `ColorInv` and ensures `AssignBornSafe`! -/
theorem colorBagStep_preserves_inv
    {w lv le k maxNodes : ℕ} {L : LabelledGraph} {D : TreeDecomp}
    {R : TreeRooting D} {ord : List ℕ} {idx : ℕ} {st : ColorState}
    (hL : L.IsValid lv le) (hD : D.IsTreeDecomposition L.graph) (hW : WidthAtMost D k)
    (hmax : D.k + L.graph.n ≤ maxNodes)
    (hmax_w : maxNodes < 2 ^ w)
    (hw : treeAlphabetSize k lv le < 2 ^ w)
    (hord_len : ord.length = D.k) (hord_nd : ord.Nodup)
    (hord_lt : ∀ x ∈ ord, x < D.k) (hord_mem : ∀ t < D.k, t ∈ ord)
    (hord_mono : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
      i ≤ j → R.depth ⟨ord[i]'hi, hord_lt _ (List.getElem_mem hi)⟩ ≤
        R.depth ⟨ord[j]'hj, hord_lt _ (List.getElem_mem hj)⟩)
    (hidx : idx < D.k)
    (hinv : ColorInv L D lv le k maxNodes R ord idx st) :
    let t : Fin D.k := ⟨ord[idx]'(by wr_omega), hord_lt _ (List.getElem_mem _)⟩
    let xs := D.bags.getD t.1 []
    let (u1, b1) := markInheritedFold st.visited st.col xs
      (List.replicate (k + 1) 0) (List.replicate (k + 1) 0)
    AssignBornSafe w lv (3 ^ (k + 1) + 1) t.1 L.vLabel xs { st with used := u1, bs := b1 } ∧
    ColorInv L D lv le k maxNodes R ord (idx + 1) (colorBagStep k lv D L.vLabel st t.1) := by
  intro t xs
  wr_set u1 := (markInheritedFold st.visited st.col xs (List.replicate (k + 1) 0) (List.replicate (k + 1) 0)).1
  wr_set b1 := (markInheritedFold st.visited st.col xs (List.replicate (k + 1) 0) (List.replicate (k + 1) 0)).2
  have ht_unseen : ∀ j < idx, ∀ hj : j < ord.length, ord[j]'hj ≠ t.1 := by
    intro j hj hjl heq
    have h1 := (List.nodup_iff_injective_getElem.mp hord_nd) (a₁ := ⟨j, hjl⟩) (a₂ := ⟨idx, by wr_omega⟩) heq
    have h2 : j = idx := congrArg Fin.val h1
    wr_omega
  -- Key property: if `u ∈ D.bag t` is already visited (`st.visited[u] = 1`), then `t ≠ root` and
  -- `u ∈ D.bag (R.parent t)`, and `R.parent t` appeared strictly before `idx` in `ord`!
  have hparent_seen : ∀ u : Fin L.graph.n, u.1 ∈ D.bag t → st.visited.getD u.1 0 = 1 →
      ∃ j < idx, ∃ hj : j < ord.length, ord[j]'hj = (R.parent t).1 ∧ u.1 ∈ D.bag (R.parent t) := by
    intro u hut huv
    obtain ⟨jb, hjb, hjbl, hjb_eq⟩ := hinv.birth_seen u huv
    have hanc := hinv.birth_anc u huv t hut
    have hne : (⟨st.birth.getD u.1 0, hinv.birth_lt u huv⟩ : Fin D.k) ≠ t := by
      intro heq
      have hbe : st.birth.getD u.1 0 = t.1 := congrArg Fin.val heq
      exact ht_unseen jb hjb hjbl (hjb_eq.trans hbe)
    have hprop : R.IsProperAncestor ⟨st.birth.getD u.1 0, hinv.birth_lt u huv⟩ t := ⟨hanc, hne⟩
    have hup : u.1 ∈ D.bag (R.parent t) :=
      R.mem_bag_parent hD u.2 (hinv.birth_mem u huv) hut hprop
    have htr : t ≠ R.root := by
      intro htr
      have hlt := R.depth_lt_of_isProperAncestor hprop
      rw [htr, R.depth_root] at hlt; wr_omega
    have hdp := R.depth_parent t htr
    obtain ⟨jp, hjp_l, hjp_eq⟩ := List.getElem_of_mem (hord_mem (R.parent t).1 (R.parent t).2)
    have hjp_lt : jp < idx := by
      by_contra hge
      have hle := hord_mono idx jp (by wr_omega) hjp_l (by wr_omega)
      have hpeq : (⟨ord[jp]'hjp_l, hord_lt _ (List.getElem_mem hjp_l)⟩ : Fin D.k) = R.parent t :=
        Fin.ext hjp_eq
      rw [hpeq] at hle
      change R.depth t ≤ R.depth (R.parent t) at hle
      wr_omega
    exact ⟨jp, hjp_lt, hjp_l, hjp_eq, hup⟩
  have hcol_xs : ∀ v ∈ xs, st.visited.getD v 0 = 1 → st.col.getD v 0 < k + 1 := by
    intro v hv hvis
    have hv_bag : v ∈ D.bag t := by simpa [TreeDecomp.bag, xs] using hv
    exact hinv.col_lt ⟨v, hD.2.2.2.2.1 t v hv_bag⟩ hvis
  have hmark := markInheritedFold_spec st.visited st.col xs (k + 1) hcol_xs
  have hu1_len : u1.length = k + 1 := hmark.1
  have hb1_len : b1.length = k + 1 := hmark.2.1
  -- Establish initial `InnerBagInv` for `st1 := { st with used := u1, bs := b1 }`
  let st1 : BagAssignState := { st with used := u1, bs := b1 }
  have hinit_inner : InnerBagInv L D lv le k maxNodes R ord idx t st st1 [] :=
    { len_vis := hinv.len_vis
      len_birth := hinv.len_birth
      len_col := hinv.len_col
      len_used := hu1_len
      len_bs := hb1_len
      len_tLabel := hinv.len_tLabel
      len_tLeft := hinv.len_tLeft
      len_vertNode := hinv.len_vertNode
      nxt_ge := le_rfl
      nxt_eq := hinv.nxt_eq
      vis_bool := hinv.vis_bool
      vis_mono := fun _ h => h
      vis_new_in_bag := fun _ h0 h1 => by dsimp only [st1] at h1; wr_omega
      vis_processed := fun _ h => by cases h
      old_unchanged := fun _ _ => ⟨rfl, rfl, rfl⟩
      new_birth := fun _ h0 h1 => by dsimp only [st1] at h1; wr_omega
      col_lt := hinv.col_lt
      col_inj_t := fun u v hut hvt huv hvv hce => by
        obtain ⟨jp, hjp, hjpl, hjp_eq, hup⟩ := hparent_seen u hut huv
        obtain ⟨_, _, _, _, hvp⟩ := hparent_seen v hvt hvv
        rw [← hjp_eq] at hup hvp
        exact hinv.col_inj_seen jp hjp hjpl u v hup hvp hce
      used_iff := fun c hc => by
        have hm := hmark.2.2 c hc
        refine ⟨?_, hm.2.1⟩
        rw [hm.1]
        constructor
        · rintro ⟨v, hv, hvis, hvc⟩
          have hv_bag : v ∈ D.bag t := by simpa [TreeDecomp.bag, xs] using hv
          exact ⟨⟨v, hD.2.2.2.2.1 t v hv_bag⟩, hv_bag, hvis, hvc⟩
        · rintro ⟨v, hvt, hvis, hvc⟩
          have hv : v.1 ∈ xs := by simpa [TreeDecomp.bag, xs] using hvt
          exact ⟨v.1, hv, hvis, hvc⟩
      bs_eq := fun c hc => by
        have hm := hmark.2.2 c hc
        have hno2 : ¬ ∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ st1.visited.getD v.1 0 = 1 ∧
            st1.col.getD v.1 0 = c ∧ st1.birth.getD v.1 0 = t.1 := by
          rintro ⟨v, _, hvis, _, hbt⟩
          obtain ⟨jb, hjb, hjbl, hjbe⟩ := hinv.birth_seen v hvis
          exact ht_unseen jb hjb hjbl (hjbe.trans hbt)
        rw [if_neg hno2]
        change b1.getD c 0 = _
        rw [hm.2.2]
        split_ifs with h1
        · obtain ⟨v, hvt, hvis, hvc⟩ := h1
          exact hm.1.mpr ⟨v.1, by simpa [TreeDecomp.bag, xs] using hvt, hvis, hvc⟩
        · rcases hm.2.1 with h0 | h1'
          · exact h0
          · exfalso; apply h1
            obtain ⟨v, hv, hvis, hvc⟩ := hm.1.mp h1'
            have hv_bag : v ∈ D.bag t := by simpa [TreeDecomp.bag, xs] using hv
            exact ⟨⟨v, hD.2.2.2.2.1 t v hv_bag⟩, hv_bag, hvis, hvc⟩
      vertNode_range := hinv.vertNode_range
      vertNode_inj := hinv.vertNode_inj
      tLabel_old := fun _ _ => rfl
      vertLabel := hinv.vertLabel
      tLeft_other := fun _ _ _ => rfl
      chain_t := ⟨[], List.nodup_nil, fun v => ⟨fun h => (by cases h), fun ⟨h0, h1⟩ =>
        (by dsimp only [st1] at h1; wr_omega)⟩, hinv.unseen_left t ht_unseen⟩ }
  -- 1. Prove `AssignBornSafe`
  have hsafe : AssignBornSafe w lv (3 ^ (k + 1) + 1) t.1 L.vLabel xs st1 := by
    unfold AssignBornSafe
    dsimp only
    intro i hi hvis0
    have hxs_eq : xs = D.bags.getD t.1 [] := rfl
    have hi_le : i ≤ (D.bags.getD t.1 []).length := by rw [← hxs_eq]; wr_omega
    have hinner_i := assignBornFold_take_inner hL hD hW hmax hinv.vis_bool hinit_inner i hi_le
    rw [← hxs_eq] at hinner_i
    have hv_bag : xs[i]'hi ∈ D.bag t := by
      have hm : xs[i]'hi ∈ xs := List.getElem_mem hi
      simpa [TreeDecomp.bag, xs] using hm
    have hv_lt : xs[i]'hi < L.graph.n := hD.2.2.2.2.1 t _ hv_bag
    have hc_lt : firstZero (assignBornFold lv (3 ^ (k + 1) + 1) t.1 L.vLabel (xs.take i) st1).used < k + 1 :=
      firstZero_used_lt hW hinner_i (v := ⟨xs[i]'hi, hv_lt⟩) hv_bag hvis0
    have hcard_lt : ((Finset.univ : Finset (Fin L.graph.n)).filter fun u =>
        (assignBornFold lv (3 ^ (k + 1) + 1) t.1 L.vLabel (xs.take i) st1).visited.getD u.1 0 = 1).card < L.graph.n := by
      have hsub : ((Finset.univ : Finset (Fin L.graph.n)).filter fun u =>
          (assignBornFold lv (3 ^ (k + 1) + 1) t.1 L.vLabel (xs.take i) st1).visited.getD u.1 0 = 1) ⊂ Finset.univ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have hm : (⟨xs[i]'hi, hv_lt⟩ : Fin L.graph.n) ∈ _ := h.symm ▸ Finset.mem_univ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvis0, zero_ne_one] at hm
      simpa [Fintype.card_fin] using Finset.card_lt_card hsub
    have hvl : xs[i]'hi < L.vLabel.length := by rw [hL.2.1]; exact hv_lt
    have hlv : L.vLabel[xs[i]'hi]'hvl < lv := hL.2.2.2.1 _ (List.getElem_mem hvl)
    have hcode_lt : 3 ^ (k + 1) + 1 +
        firstZero (assignBornFold lv (3 ^ (k + 1) + 1) t.1 L.vLabel (xs.take i) st1).used * lv +
        L.vLabel.getD (xs[i]'hi) 0 < treeAlphabetSize k lv le := by
      rw [List.getD_eq_getElem _ _ hvl]
      exact (codeVert (k := k) (lv := lv) (le := le) ⟨_, hc_lt⟩ ⟨_, hlv⟩).2
    refine ⟨by rw [hinner_i.len_used]; exact hc_lt,
      by rw [hinner_i.len_tLabel, hinner_i.nxt_eq]; wr_omega,
      by rw [hinner_i.nxt_eq]; wr_omega,
      lt_trans hcode_lt hw⟩
  -- 2. Prove `ColorInv` at `idx + 1`!
  have hfinal_inner := assignBornFold_take_inner hL hD hW hmax hinv.vis_bool hinit_inner (D.bags.getD t.1 []).length le_rfl
  rw [List.take_length] at hfinal_inner
  wr_set st2 := assignBornFold lv (3 ^ (k + 1) + 1) t.1 L.vLabel xs st1
  have hbs_lt3 : ∀ x ∈ st2.bs, x < 3 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
    have hclt : c < k + 1 := by rw [← hfinal_inner.len_bs]; exact hc
    have heq := hfinal_inner.bs_eq c hclt
    rw [List.getD_eq_getElem _ _ hc] at heq
    rw [heq]; split_ifs <;> wr_omega
  have hpack_eq : packBagList st2.bs =
      packTernary (fun c : Fin (k + 1) =>
        if ∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ st2.col.getD v.1 0 = c.1 ∧
            st2.birth.getD v.1 0 = t.1 then ⟨2, by wr_omega⟩
        else if ∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ st2.col.getD v.1 0 = c.1 then ⟨1, by wr_omega⟩
        else ⟨0, by wr_omega⟩) := by
    rw [packBagList_eq_packTernary st2.bs hfinal_inner.len_bs hbs_lt3]
    congr 1; funext c; apply Fin.ext
    have heq := hfinal_inner.bs_eq c.1 c.2
    rw [List.getD_eq_getElem _ _ (by rw [hfinal_inner.len_bs]; exact c.2)] at heq
    dsimp only; rw [heq]
    have hall_t : ∀ v : Fin L.graph.n, v.1 ∈ D.bag t → st2.visited.getD v.1 0 = 1 := fun v hvt =>
      hfinal_inner.vis_processed v.1 (by simpa [TreeDecomp.bag, xs] using hvt)
    have h2iff : (∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ st2.visited.getD v.1 0 = 1 ∧
        st2.col.getD v.1 0 = c.1 ∧ st2.birth.getD v.1 0 = t.1) ↔
        (∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ st2.col.getD v.1 0 = c.1 ∧ st2.birth.getD v.1 0 = t.1) :=
      ⟨fun ⟨v, h1, _, h3, h4⟩ => ⟨v, h1, h3, h4⟩, fun ⟨v, h1, h3, h4⟩ => ⟨v, h1, hall_t v h1, h3, h4⟩⟩
    have h1iff : (∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ st2.visited.getD v.1 0 = 1 ∧
        st2.col.getD v.1 0 = c.1) ↔
        (∃ v : Fin L.graph.n, v.1 ∈ D.bag t ∧ st2.col.getD v.1 0 = c.1) :=
      ⟨fun ⟨v, h1, _, h3⟩ => ⟨v, h1, h3⟩, fun ⟨v, h1, h3⟩ => ⟨v, h1, hall_t v h1, h3⟩⟩
    simp only [h2iff, h1iff]
    split_ifs <;> rfl
  have hvis_iff' : ∀ v : Fin L.graph.n,
      st2.visited.getD v.1 0 = 1 ↔ ∃ j < idx + 1, ∃ hj : j < ord.length, v.1 ∈ D.bag (ord[j]'hj) := by
    intro v
    constructor
    · intro hv1
      rcases hinv.vis_bool v with h0 | h1
      · exact ⟨idx, by wr_omega, by wr_omega, hfinal_inner.vis_new_in_bag v h0 hv1⟩
      · obtain ⟨j, hj, hjl, hmem⟩ := (hinv.vis_iff v).mp h1
        exact ⟨j, by wr_omega, hjl, hmem⟩
    · rintro ⟨j, hj, hjl, hmem⟩
      by_cases hje : j = idx
      · subst hje
        exact hfinal_inner.vis_processed v.1 (by simpa [TreeDecomp.bag, xs, t] using hmem)
      · exact hfinal_inner.vis_mono v ((hinv.vis_iff v).mpr ⟨j, by wr_omega, hjl, hmem⟩)
  have hbirth_lt' : ∀ v : Fin L.graph.n, st2.visited.getD v.1 0 = 1 → st2.birth.getD v.1 0 < D.k := by
    intro v hv1
    rcases hinv.vis_bool v with h0 | h1
    · rw [hfinal_inner.new_birth v h0 hv1]; exact t.2
    · rw [(hfinal_inner.old_unchanged v h1).1]; exact hinv.birth_lt v h1
  have hbirth_anc' : ∀ (v : Fin L.graph.n) (hv : st2.visited.getD v.1 0 = 1) (s : Fin D.k),
      v.1 ∈ D.bag s → R.IsAncestor ⟨st2.birth.getD v.1 0, hbirth_lt' v hv⟩ s := by
    intro v hv1 s hvs
    rcases hinv.vis_bool v with h0 | h1
    · have hbt : (⟨st2.birth.getD v.1 0, hbirth_lt' v hv1⟩ : Fin D.k) = t :=
        Fin.ext (hfinal_inner.new_birth v h0 hv1)
      rw [hbt]
      -- Use `TreeRooting.ancestor_of_first_in_order`!
      refine R.ancestor_of_first_in_order hD R.depth
        (fun u hu => by have := R.depth_parent u hu; wr_omega)
        v.2 (hfinal_inner.vis_new_in_bag v h0 hv1) (fun u huv => ?_) hvs
      obtain ⟨ju, hju_l, hju_eq⟩ := List.getElem_of_mem (hord_mem u.1 u.2)
      have hju_ge : idx ≤ ju := by
        by_contra hlt
        have := (hinv.vis_iff v).mpr ⟨ju, by wr_omega, hju_l, hju_eq ▸ huv⟩
        wr_omega
      have hle := hord_mono idx ju (by wr_omega) hju_l hju_ge
      have hueq : (⟨ord[ju]'hju_l, hord_lt _ (List.getElem_mem hju_l)⟩ : Fin D.k) = u :=
        Fin.ext hju_eq
      rw [hueq] at hle; exact hle
    · have hbeq : (⟨st2.birth.getD v.1 0, hbirth_lt' v hv1⟩ : Fin D.k) =
          ⟨st.birth.getD v.1 0, hinv.birth_lt v h1⟩ :=
        Fin.ext (hfinal_inner.old_unchanged v h1).1
      rw [hbeq]
      exact hinv.birth_anc v h1 s hvs
  have ht_lt_max : t.1 < maxNodes := by wr_omega
  refine ⟨hsafe, ?_⟩
  change ColorInv L D lv le k maxNodes R ord (idx + 1)
    { visited := st2.visited, birth := st2.birth, col := st2.col,
      tLabel := st2.tLabel.set t.1 (packBagList st2.bs),
      tLeft := st2.tLeft, vertNode := st2.vertNode, nxt := st2.nxt }
  exact
    { len_vis := hfinal_inner.len_vis
      len_birth := hfinal_inner.len_birth
      len_col := hfinal_inner.len_col
      len_tLabel := by simp [hfinal_inner.len_tLabel]
      len_tLeft := hfinal_inner.len_tLeft
      len_vertNode := hfinal_inner.len_vertNode
      nxt_ge := le_trans hinv.nxt_ge hfinal_inner.nxt_ge
      nxt_eq := hfinal_inner.nxt_eq
      vis_bool := hfinal_inner.vis_bool
      vis_iff := hvis_iff'
      birth_lt := hbirth_lt'
      birth_seen := fun v hv1 => by
        rcases hinv.vis_bool v with h0 | h1
        · exact ⟨idx, by wr_omega, by wr_omega, (hfinal_inner.new_birth v h0 hv1).symm⟩
        · obtain ⟨j, hj, hjl, hje⟩ := hinv.birth_seen v h1
          exact ⟨j, by wr_omega, hjl, hje.trans (hfinal_inner.old_unchanged v h1).1.symm⟩
      birth_mem := fun v hv1 => by
        rcases hinv.vis_bool v with h0 | h1
        · rw [hfinal_inner.new_birth v h0 hv1]; exact hfinal_inner.vis_new_in_bag v h0 hv1
        · rw [(hfinal_inner.old_unchanged v h1).1]; exact hinv.birth_mem v h1
      birth_anc := hbirth_anc'
      col_lt := hfinal_inner.col_lt
      col_inj_seen := fun j hj hjl u v hu hv hce => by
        by_cases hje : j = idx
        · subst hje
          exact hfinal_inner.col_inj_t u v hu hv
            (hfinal_inner.vis_processed u.1 (by simpa [TreeDecomp.bag, xs, t] using hu))
            (hfinal_inner.vis_processed v.1 (by simpa [TreeDecomp.bag, xs, t] using hv)) hce
        · have hu1 : st.visited.getD u.1 0 = 1 := (hinv.vis_iff u).mpr ⟨j, by wr_omega, hjl, hu⟩
          have hv1 : st.visited.getD v.1 0 = 1 := (hinv.vis_iff v).mpr ⟨j, by wr_omega, hjl, hv⟩
          rw [(hfinal_inner.old_unchanged u hu1).2.1, (hfinal_inner.old_unchanged v hv1).2.1] at hce
          exact hinv.col_inj_seen j (by wr_omega) hjl u v hu hv hce
      vertNode_range := hfinal_inner.vertNode_range
      vertNode_inj := hfinal_inner.vertNode_inj
      vertLabel := fun v hv1 hvl hlv => by
        change (st2.tLabel.set t.1 (packBagList st2.bs)).getD (st2.vertNode.getD v.1 0) 0 = _
        have hvn_ge : D.k ≤ st2.vertNode.getD v.1 0 := (hfinal_inner.vertNode_range v hv1).1
        rw [getD_set_ne st2.tLabel (by wr_omega)]
        exact hfinal_inner.vertLabel v hv1 hvl hlv
      bagLabel_seen := fun j hj hjl => by
        change (st2.tLabel.set t.1 (packBagList st2.bs)).getD (ord[j]'hjl) 0 = _
        by_cases hje : j = idx
        · subst hje
          rw [getD_set_self st2.tLabel (by rw [hfinal_inner.len_tLabel]; exact ht_lt_max)]
          exact hpack_eq
        · have hne : t.1 ≠ ord[j]'hjl := fun h => ht_unseen j (by wr_omega) hjl h.symm
          have ho_lt : ord[j]'hjl < st.nxt := lt_of_lt_of_le (hord_lt _ (List.getElem_mem hjl)) hinv.nxt_ge
          rw [getD_set_ne st2.tLabel hne, hfinal_inner.tLabel_old _ ho_lt, hinv.bagLabel_seen j (by wr_omega) hjl]
          congr 1; funext c
          have h2 : (∃ v : Fin L.graph.n, v.1 ∈ D.bag (ord[j]'hjl) ∧ st.col.getD v.1 0 = c.1 ∧
              st.birth.getD v.1 0 = ord[j]'hjl) ↔
              (∃ v : Fin L.graph.n, v.1 ∈ D.bag (ord[j]'hjl) ∧ st2.col.getD v.1 0 = c.1 ∧
              st2.birth.getD v.1 0 = ord[j]'hjl) := by
            constructor <;> rintro ⟨v, hvb, hvc, hvbir⟩
            · have hv1 := (hinv.vis_iff v).mpr ⟨j, by wr_omega, hjl, hvb⟩
              exact ⟨v, hvb, (hfinal_inner.old_unchanged v hv1).2.1.trans hvc,
                (hfinal_inner.old_unchanged v hv1).1.trans hvbir⟩
            · have hv1 := (hinv.vis_iff v).mpr ⟨j, by wr_omega, hjl, hvb⟩
              exact ⟨v, hvb, (hfinal_inner.old_unchanged v hv1).2.1.symm.trans hvc,
                (hfinal_inner.old_unchanged v hv1).1.symm.trans hvbir⟩
          have h1 : (∃ v : Fin L.graph.n, v.1 ∈ D.bag (ord[j]'hjl) ∧ st.col.getD v.1 0 = c.1) ↔
              (∃ v : Fin L.graph.n, v.1 ∈ D.bag (ord[j]'hjl) ∧ st2.col.getD v.1 0 = c.1) := by
            constructor <;> rintro ⟨v, hvb, hvc⟩
            · have hv1 := (hinv.vis_iff v).mpr ⟨j, by wr_omega, hjl, hvb⟩
              exact ⟨v, hvb, (hfinal_inner.old_unchanged v hv1).2.1.trans hvc⟩
            · have hv1 := (hinv.vis_iff v).mpr ⟨j, by wr_omega, hjl, hvb⟩
              exact ⟨v, hvb, (hfinal_inner.old_unchanged v hv1).2.1.symm.trans hvc⟩
          simp only [h2, h1]
      unseen_left := fun s hs => by
        have hne : s.1 ≠ t.1 := fun h => hs idx (by wr_omega) (by wr_omega) h.symm
        rw [hfinal_inner.tLeft_other s.1 (lt_of_lt_of_le s.2 hinv.nxt_ge) hne]
        exact hinv.unseen_left s fun j hj hjl => hs j (by wr_omega) hjl
      vertChains := fun s => by
        by_cases hst : s = t
        · subst hst
          obtain ⟨vs, hnd, hmem, hch⟩ := hfinal_inner.chain_t
          refine ⟨vs, hnd, fun v => ?_, hch⟩
          rw [hmem v]
          constructor
          · rintro ⟨h0, h1⟩; exact ⟨h1, hfinal_inner.new_birth v h0 h1⟩
          · rintro ⟨h1, hb⟩
            rcases hinv.vis_bool v with h0 | h1'
            · exact ⟨h0, h1⟩
            · exfalso
              rw [(hfinal_inner.old_unchanged v h1').1] at hb
              obtain ⟨jb, hjb, hjbl, hjbe⟩ := hinv.birth_seen v h1'
              exact ht_unseen jb hjb hjbl (hjbe.trans hb)
        · obtain ⟨vs, hnd, hmem, hch⟩ := hinv.vertChains s
          have hmap_eq : vs.map (fun v : Fin L.graph.n => st2.vertNode.getD v.1 0) =
              vs.map (fun v : Fin L.graph.n => st.vertNode.getD v.1 0) :=
            List.map_congr_left fun v hv => (hfinal_inner.old_unchanged v ((hmem v).mp hv).1).2.2
          refine ⟨vs, hnd, fun v => ?_, ?_⟩
          · rw [hmem v]
            constructor
            · rintro ⟨h1, hb⟩
              exact ⟨hfinal_inner.vis_mono v h1, (hfinal_inner.old_unchanged v h1).1.trans hb⟩
            · rintro ⟨h1, hb⟩
              rcases hinv.vis_bool v with h0 | h1'
              · have := hfinal_inner.new_birth v h0 h1
                exact absurd (Fin.ext (hb.symm.trans this)) hst
              · exact ⟨h1', (hfinal_inner.old_unchanged v h1').1.symm.trans hb⟩
          · rw [hmap_eq, hfinal_inner.tLeft_other s.1 (lt_of_lt_of_le s.2 hinv.nxt_ge) (fun h => hst (Fin.ext h))]
            refine isLeftChain_congr hch (by rw [hfinal_inner.len_tLeft, hinv.len_tLeft]) fun u hu => ?_
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
            have hvr := hinv.vertNode_range v ((hmem v).mp hv).1
            exact hfinal_inner.tLeft_other _ hvr.2 (by wr_omega) }

/-- Full induction: after processing any prefix `ord.take idx`, `ColorInv` holds. -/
theorem colorAllBagsFold_take_inv
    {w lv le k maxNodes : ℕ} {L : LabelledGraph} {D : TreeDecomp}
    {R : TreeRooting D} {ord : List ℕ}
    (hL : L.IsValid lv le) (hD : D.IsTreeDecomposition L.graph) (hW : WidthAtMost D k)
    (hmax : D.k + L.graph.n ≤ maxNodes)
    (hmax_w : maxNodes < 2 ^ w)
    (hw : treeAlphabetSize k lv le < 2 ^ w)
    (hord_len : ord.length = D.k) (hord_nd : ord.Nodup)
    (hord_lt : ∀ x ∈ ord, x < D.k) (hord_mem : ∀ t < D.k, t ∈ ord)
    (hord_mono : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
      i ≤ j → R.depth ⟨ord[i]'hi, hord_lt _ (List.getElem_mem hi)⟩ ≤
        R.depth ⟨ord[j]'hj, hord_lt _ (List.getElem_mem hj)⟩)
    (idx : ℕ) (hidx : idx ≤ D.k) :
    ColorInv L D lv le k maxNodes R ord idx
      (colorAllBagsFold k lv D L.vLabel (ord.take idx) (initColorState L.graph.n D.k maxNodes)) := by
  induction idx with
  | zero =>
    simpa [colorAllBagsFold] using initColorState_inv L D lv le k maxNodes R ord (by wr_omega)
  | succ idx ih =>
    have hlt : idx < ord.length := by wr_omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    simp only [colorAllBagsFold, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (colorBagStep_preserves_inv hL hD hW hmax hmax_w hw hord_len hord_nd hord_lt hord_mem hord_mono
      (by wr_omega) (ih (by wr_omega))).2

/-- At the end (`idx = D.k`), every vertex `v < n` is visited and `nxt = D.k + n`. -/
theorem colorInv_final_all_visited
    {L : LabelledGraph} {D : TreeDecomp} {lv le k maxNodes : ℕ}
    {R : TreeRooting D} {ord : List ℕ} {st : ColorState}
    (hD : D.IsTreeDecomposition L.graph) (hord_len : ord.length = D.k)
    (hord_mem : ∀ t < D.k, t ∈ ord)
    (hinv : ColorInv L D lv le k maxNodes R ord D.k st) :
    (∀ v : Fin L.graph.n, st.visited.getD v.1 0 = 1) ∧ st.nxt = D.k + L.graph.n := by
  have hall : ∀ v : Fin L.graph.n, st.visited.getD v.1 0 = 1 := by
    intro v
    obtain ⟨t, hvt⟩ := hD.2.2.2.2.2.1 v.1 v.2
    obtain ⟨j, hjl, hje⟩ := List.getElem_of_mem (hord_mem t.1 t.2)
    exact (hinv.vis_iff v).mpr ⟨j, by wr_omega, hjl, hje.symm ▸ hvt⟩
  refine ⟨hall, ?_⟩
  rw [hinv.nxt_eq]
  have hfilt : (Finset.univ : Finset (Fin L.graph.n)).filter (fun v => st.visited.getD v.1 0 = 1) =
      Finset.univ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hall v]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-! ## Word-RAM procedures for coloring and vertex attachment -/

/-- Write constant `val` into `arr[0 .. len)`. -/
wram_def fillConst (arr, len, val) {
  for i in 0 .. len {
    mem[arr + i] := val
  }
  return 0
}

def fillConstSpec : Spec (List ℕ × ℕ) where
  pre := fun (xs, val) args => ⨆ arr : ℕ,
    ⌜args = [arr, xs.length, val]⌝ * Assn.list arr xs
  post := fun (xs, val) args v => ⨆ arr : ℕ,
    ⌜args = [arr, xs.length, val] ∧ v = 0⌝ * Assn.list arr (List.replicate xs.length val)

theorem fillConst_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some fillConst) :
    Meets w p f (fillConstSpec.withCost fun x _ => 30 * x.1.length + 20) := by
  sep_enter ⟨xs, val⟩
  sep_apply (show Assn.list arr xs = Assn.list arr (List.replicate 0 val ++ xs.drop 0) by simp)
  sep_for (fun i =>
    ⟨[arr, xs.length, val, i], i ≤ xs.length, 20 * (xs.length - i) + 10,
      [Assn.list arr (List.replicate i val ++ xs.drop i)]⟩)
  · sep_run
    have hdrop : xs.drop i = xs[i]'(by wr_omega) :: xs.drop (i + 1) := List.drop_eq_getElem_cons (by wr_omega)
    have hrl : (List.replicate i val).length = i := List.length_replicate
    rw [hdrop, List.set_append_right _ _ (by wr_omega), hrl, Nat.sub_self, List.set_cons_zero,
      List.replicate_succ', List.append_assoc, List.singleton_append]
  · sep_run

/-- Return the least `c < kPlus1` with `mem[usedColor + c] == 0`, or `kPlus1` if none. -/
wram_def findFreeColor (usedColor, kPlus1) {
  c := 0
  while c < kPlus1 {
    u := mem[usedColor + c]
    if u == 0 {
      return c
    }
    c := c + 1
  }
  return c
}

def findFreeColorSpec : Spec (List ℕ) where
  pre := fun U args => ⨆ usedColor : ℕ,
    ⌜args = [usedColor, U.length]⌝ * Assn.list usedColor U
  post := fun U args v => ⨆ usedColor : ℕ,
    ⌜args = [usedColor, U.length] ∧ v = firstZero U⌝ * Assn.list usedColor U

theorem findFreeColor_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some findFreeColor) :
    Meets w p f (findFreeColorSpec.withCost fun U _ => 40 * U.length + 25) := by
  sep_enter U
  sep_step
  have hfz := firstZero_spec U
  sep_while (fun (cu : ℕ × ℕ) =>
    ⟨[usedColor, U.length, cu.1, cu.2],
      cu.1 ≤ firstZero U,
      30 * (U.length - cu.1) + 10,
      [Assn.list usedColor U]⟩)
    (fun cu => U.length - cu.1)
    with ⟨c, u⟩
  · sep_run
    · by_cases hlt : c < firstZero U
      · have hne : U.getD c 1 ≠ 0 := hfz.2.1 c hlt
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at hne
        exact absurd (by assumption) hne
      · wr_omega
    · by_contra hgt
      have heq : c = firstZero U := by wr_omega
      have hz := hfz.2.2 (by wr_omega)
      rw [← heq, List.getD_eq_getElem _ _ (by wr_omega)] at hz
      exact (by assumption : U[c] ≠ 0) hz
  · sep_run

/-- Pack `bagState[0 .. kPlus1)` (entries `< 3`) in base 3, returning `packBagList bs`. -/
wram_def packBagCode (kPlus1, bagState) {
  code := 0
  for j in 0 .. kPlus1 {
    c := kPlus1 - 1 - j
    trit := mem[bagState + c]
    code := code + code + code + trit
  }
  return code
}

def packBagCodeSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun bs args => ⨆ bagState : ℕ,
    ⌜args = [bs.length, bagState] ∧ (∀ x ∈ bs, x < 3) ∧ 3 ^ bs.length < 2 ^ w⌝ *
      Assn.list bagState bs
  post := fun bs args v => ⨆ bagState : ℕ,
    ⌜args = [bs.length, bagState] ∧ v = packBagList bs⌝ * Assn.list bagState bs

private theorem packBagListAux_lt (bs : List ℕ) (hb : ∀ x ∈ bs, x < 3) (j : ℕ) (hj : j ≤ bs.length) :
    packBagListAux bs j < 3 ^ j := by
  rw [packBagListAux_eq_packTernary bs hb j hj]
  exact packTernary_lt _

theorem packBagCode_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some packBagCode) :
    Meets w p f ((packBagCodeSpec w).withCost fun bs _ => 50 * bs.length + 25) := by
  sep_enter bs with hb h3w
  sep_step
  sep_for (fun j (ct : ℕ × ℕ) =>
    ⟨[bs.length, bagState, packBagListAux bs j, j, ct.1, ct.2], j ≤ bs.length,
      40 * (bs.length - j) + 10,
      [Assn.list bagState bs]⟩)
    with ⟨c, trit⟩
  · have hprev_lt : packBagListAux bs j < 3 ^ j := packBagListAux_lt bs hb j (by wr_omega)
    have htrit_lt : bs[bs.length - 1 - j]'(by wr_omega) < 3 := hb _ (List.getElem_mem _)
    have hpow_le : 3 ^ (j + 1) ≤ 3 ^ bs.length := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    have hpow_s : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    sep_run
    subst hc_1
    simp only [packBagListAux, List.getD_eq_getElem _ _ (by wr_omega : bs.length - 1 - j < bs.length)]
  · sep_run

/-- Pass 1 on bag slice `be[bStart .. bEnd)`: mark colors of already-visited vertices. -/
wram_def markInherited (beAddr, bStart, bEnd, visited, col, usedColor, bagState) {
  for j in bStart .. bEnd {
    v := mem[beAddr + j]
    vis := mem[visited + v]
    if vis == 1 {
      c := mem[col + v]
      mem[usedColor + c] := 1
      mem[bagState + c] := 1
    }
  }
  return 0
}

def markInheritedSpec : Spec (List ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (be, bStart, bEnd, vis, col, used, bs) args =>
    ⨆ beAddr : ℕ, ⨆ visAddr : ℕ, ⨆ colAddr : ℕ, ⨆ uAddr : ℕ, ⨆ bsAddr : ℕ,
      ⌜args = [beAddr, bStart, bEnd, visAddr, colAddr, uAddr, bsAddr] ∧
        bStart ≤ bEnd ∧ bEnd ≤ be.length ∧ vis.length = col.length ∧ used.length = bs.length ∧
        (∀ j, bStart ≤ j → j < bEnd → be.getD j 0 < vis.length) ∧
        (∀ j, bStart ≤ j → j < bEnd → vis.getD (be.getD j 0) 0 = 1 →
          col.getD (be.getD j 0) 0 < used.length)⌝ *
        Assn.list beAddr be * Assn.list visAddr vis * Assn.list colAddr col *
        Assn.list uAddr used * Assn.list bsAddr bs
  post := fun (be, bStart, bEnd, vis, col, used, bs) args v =>
    let xs := (be.drop bStart).take (bEnd - bStart)
    let res := markInheritedFold vis col xs used bs
    ⨆ beAddr : ℕ, ⨆ visAddr : ℕ, ⨆ colAddr : ℕ, ⨆ uAddr : ℕ, ⨆ bsAddr : ℕ,
      ⌜args = [beAddr, bStart, bEnd, visAddr, colAddr, uAddr, bsAddr] ∧ v = 0⌝ *
        Assn.list beAddr be * Assn.list visAddr vis * Assn.list colAddr col *
        Assn.list uAddr res.1 * Assn.list bsAddr res.2

private theorem slice_take_succ (be : List ℕ) {bStart j : ℕ} (hlo : bStart ≤ j) (hj : j < be.length) :
    (be.drop bStart).take (j + 1 - bStart) = (be.drop bStart).take (j - bStart) ++ [be[j]'hj] := by
  have heq : j + 1 - bStart = (j - bStart) + 1 := by wr_omega
  rw [heq, List.take_add_one]
  have hlt : j - bStart < (be.drop bStart).length := by simp; wr_omega
  rw [List.getElem?_eq_getElem hlt, Option.toList_some, List.getElem_drop]
  have hidx : bStart + (j - bStart) = j := by wr_omega
  simp only [hidx]

theorem markInherited_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some markInherited) :
    Meets w p f (markInheritedSpec.withCost fun x _ => 70 * (x.2.2.1 - x.2.1) + 30) := by
  sep_enter ⟨be, bStart, bEnd, vis, col, used, bs⟩ with hle hbe hvc hub hdom hcolb
  sep_apply (show Assn.list uAddr used =
      Assn.list uAddr (markInheritedFold vis col ((be.drop bStart).take (bStart - bStart)) used bs).1 by
    simp [markInheritedFold])
  sep_apply (show Assn.list bsAddr bs =
      Assn.list bsAddr (markInheritedFold vis col ((be.drop bStart).take (bStart - bStart)) used bs).2 by
    simp [markInheritedFold])
  sep_for (fun j (tmp : ℕ × ℕ × ℕ) =>
    let res := markInheritedFold vis col ((be.drop bStart).take (j - bStart)) used bs
    ⟨[beAddr, bStart, bEnd, visAddr, colAddr, uAddr, bsAddr, j, tmp.1, tmp.2.1, tmp.2.2],
      bStart ≤ j ∧ j ≤ bEnd,
      60 * (bEnd - j) + 10,
      [Assn.list beAddr be, Assn.list visAddr vis, Assn.list colAddr col,
       Assn.list uAddr res.1, Assn.list bsAddr res.2]⟩)
    with ⟨v, vs, c⟩
  · obtain ⟨hlen1, hlen2⟩ := length_markInheritedFold vis col ((be.drop bStart).take (j - bStart)) used bs
    have hv_lt : be[j]'(by wr_omega) < vis.length := by
      have := hdom j hlo hhi; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hcol_lt : vis[be[j]'(by wr_omega)]'(by wr_omega) = 1 → col[be[j]'(by wr_omega)]'(by wr_omega) < used.length := by
      intro h1
      have := hcolb j hlo hhi
      have h1' : be.getD j 0 = be[j]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      rw [h1', List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at this
      exact this h1
    sep_step
    sep_step
    sep_step
    · have hvis_eq : vis[be[j]'(by wr_omega)]'(by wr_omega) = 1 := by rw [← hvis_1]; exact hcond
      have hcl : col[be[j]'(by wr_omega)]'(by wr_omega) < used.length := hcol_lt hvis_eq
      sep_step
      sep_step
      sep_step
      sep_run
      all_goals (
        try rw [hc_1]
        rw [slice_take_succ be hlo (by wr_omega)]
        simp only [markInheritedFold, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.getD_eq_getElem _ _ (by wr_omega : be[j] < vis.length),
          List.getD_eq_getElem _ _ (by wr_omega : be[j] < col.length), hvis_eq, ↓reduceIte]
      )
    · have hvis_ne : vis[be[j]'(by wr_omega)]'(by wr_omega) ≠ 1 := by rw [← hvis_1]; exact hcond
      sep_run
      all_goals (
        rw [slice_take_succ be hlo (by wr_omega)]
        simp only [markInheritedFold, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.getD_eq_getElem _ _ (by wr_omega : be[j] < vis.length), hvis_ne, ↓reduceIte]
      )
  · sep_run

/-- Pass 2 on bag `t` (slice `be[bStart .. bEnd)`): color newly born vertices and prepend `.vert`
nodes to `tLeft[t]`. Returns the updated `nxt` node pointer. -/
wram_def assignBorn (findP : ℕ)
    (lv, baseVert, t, kPlus1, beAddr, bStart, bEnd, vlAddr,
     visited, birth, col, usedColor, bagState, tLabel, tLeft, vertNode, nextNode) {
  nxt := nextNode
  for j in bStart .. bEnd {
    v := mem[beAddr + j]
    vis := mem[visited + v]
    if vis == 0 {
      c := findP(usedColor, kPlus1)
      mem[visited + v] := 1
      mem[birth + v] := t
      mem[col + v] := c
      mem[usedColor + c] := 1
      mem[bagState + c] := 2
      vl := mem[vlAddr + v]
      code := baseVert + c * lv + vl
      mem[tLabel + nxt] := code
      oldL := mem[tLeft + t]
      mem[tLeft + nxt] := oldL
      mem[tLeft + t] := nxt
      mem[vertNode + v] := nxt
      nxt := nxt + 1
    }
  }
  return nxt
}

/-- Input bundle for `assignBornSpec`. -/
structure AssignBornInput where
  t : ℕ
  be : List ℕ
  bStart : ℕ
  bEnd : ℕ
  vLabel : List ℕ
  st : BagAssignState

def assignBornSpec (w lv baseVert : ℕ) : Spec AssignBornInput where
  pre := fun x args =>
    ⨆ beAddr : ℕ, ⨆ vlAddr : ℕ, ⨆ visAddr : ℕ, ⨆ birAddr : ℕ, ⨆ colAddr : ℕ,
    ⨆ uAddr : ℕ, ⨆ bsAddr : ℕ, ⨆ tlAddr : ℕ, ⨆ lAddr : ℕ, ⨆ vnAddr : ℕ,
      ⌜args = [lv, baseVert, x.t, x.st.used.length, beAddr, x.bStart, x.bEnd, vlAddr,
          visAddr, birAddr, colAddr, uAddr, bsAddr, tlAddr, lAddr, vnAddr, x.st.nxt] ∧
        lv < 2 ^ w ∧ baseVert < 2 ^ w ∧
        x.bStart ≤ x.bEnd ∧ x.bEnd ≤ x.be.length ∧
        x.st.visited.length = x.vLabel.length ∧
        x.st.birth.length = x.vLabel.length ∧
        x.st.col.length = x.vLabel.length ∧
        x.st.vertNode.length = x.vLabel.length ∧
        x.st.bs.length = x.st.used.length ∧
        x.st.tLabel.length = x.st.tLeft.length ∧
        x.t < x.st.tLeft.length ∧
        (∀ j, x.bStart ≤ j → j < x.bEnd → x.be.getD j 0 < x.vLabel.length) ∧
        AssignBornSafe w lv baseVert x.t x.vLabel ((x.be.drop x.bStart).take (x.bEnd - x.bStart)) x.st⌝ *
        Assn.list beAddr x.be * Assn.list vlAddr x.vLabel *
        Assn.list visAddr x.st.visited * Assn.list birAddr x.st.birth *
        Assn.list colAddr x.st.col * Assn.list uAddr x.st.used * Assn.list bsAddr x.st.bs *
        Assn.list tlAddr x.st.tLabel * Assn.list lAddr x.st.tLeft * Assn.list vnAddr x.st.vertNode
  post := fun x args v =>
    let xs := (x.be.drop x.bStart).take (x.bEnd - x.bStart)
    let res := assignBornFold lv baseVert x.t x.vLabel xs x.st
    ⨆ beAddr : ℕ, ⨆ vlAddr : ℕ, ⨆ visAddr : ℕ, ⨆ birAddr : ℕ, ⨆ colAddr : ℕ,
    ⨆ uAddr : ℕ, ⨆ bsAddr : ℕ, ⨆ tlAddr : ℕ, ⨆ lAddr : ℕ, ⨆ vnAddr : ℕ,
      ⌜args = [lv, baseVert, x.t, x.st.used.length, beAddr, x.bStart, x.bEnd, vlAddr,
          visAddr, birAddr, colAddr, uAddr, bsAddr, tlAddr, lAddr, vnAddr, x.st.nxt] ∧
        v = res.nxt⌝ *
        Assn.list beAddr x.be * Assn.list vlAddr x.vLabel *
        Assn.list visAddr res.visited * Assn.list birAddr res.birth *
        Assn.list colAddr res.col * Assn.list uAddr res.used * Assn.list bsAddr res.bs *
        Assn.list tlAddr res.tLabel * Assn.list lAddr res.tLeft * Assn.list vnAddr res.vertNode

theorem assignBorn_meets {w : ℕ} {p : Program} {f findP lv baseVert : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (assignBorn findP))
    (hfind : Meets w p findP (findFreeColorSpec.withCost fun U _ => 40 * U.length + 25)) :
    Meets w p f ((assignBornSpec w lv baseVert).withCost fun x _ =>
      (40 * x.st.used.length + 180) * (x.bEnd - x.bStart) + 40) := by
  sep_enter x with hlv_w hbv_w hle hbe hvl hbl hcl hvnl hub hll htlt hdom hsafe
  sep_step
  sep_for (fun j (tmp : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let cur := assignBornFold lv baseVert x.t x.vLabel ((x.be.drop x.bStart).take (j - x.bStart)) x.st
    ⟨[lv, baseVert, x.t, x.st.used.length, beAddr, x.bStart, x.bEnd, vlAddr,
        visAddr, birAddr, colAddr, uAddr, bsAddr, tlAddr, lAddr, vnAddr, x.st.nxt,
        cur.nxt, j, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2.1, tmp.2.2.2.2.2],
      x.bStart ≤ j ∧ j ≤ x.bEnd,
      (40 * x.st.used.length + 160) * (x.bEnd - j) + 15,
      [Assn.list beAddr x.be, Assn.list vlAddr x.vLabel,
       Assn.list visAddr cur.visited, Assn.list birAddr cur.birth,
       Assn.list colAddr cur.col, Assn.list uAddr cur.used, Assn.list bsAddr cur.bs,
       Assn.list tlAddr cur.tLabel, Assn.list lAddr cur.tLeft, Assn.list vnAddr cur.vertNode]⟩)
    with ⟨v, vs, c, vl, code, oldL⟩
  · generalize hcur : assignBornFold lv baseVert x.t x.vLabel ((x.be.drop x.bStart).take (j - x.bStart)) x.st = cur
    have hlens : cur.visited.length = x.st.visited.length ∧
        cur.birth.length = x.st.birth.length ∧
        cur.col.length = x.st.col.length ∧
        cur.used.length = x.st.used.length ∧
        cur.bs.length = x.st.bs.length ∧
        cur.tLabel.length = x.st.tLabel.length ∧
        cur.tLeft.length = x.st.tLeft.length ∧
        cur.vertNode.length = x.st.vertNode.length := by
      rw [← hcur]; exact assignBornFold_lengths lv baseVert x.t x.vLabel ((x.be.drop x.bStart).take (j - x.bStart)) x.st
    have hl1 : cur.visited.length = x.st.visited.length := hlens.1
    have hl2 : cur.birth.length = x.st.birth.length := hlens.2.1
    have hl3 : cur.col.length = x.st.col.length := hlens.2.2.1
    have hl4 : cur.used.length = x.st.used.length := hlens.2.2.2.1
    have hl5 : cur.bs.length = x.st.bs.length := hlens.2.2.2.2.1
    have hl6 : cur.tLabel.length = x.st.tLabel.length := hlens.2.2.2.2.2.1
    have hl7 : cur.tLeft.length = x.st.tLeft.length := hlens.2.2.2.2.2.2.1
    have hl8 : cur.vertNode.length = x.st.vertNode.length := hlens.2.2.2.2.2.2.2
    have hv_lt : x.be[j]'(by wr_omega) < x.vLabel.length := by
      have := hdom j hlo hhi; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have htake_eq : ((x.be.drop x.bStart).take (x.bEnd - x.bStart)).take (j - x.bStart) =
        (x.be.drop x.bStart).take (j - x.bStart) := by
      rw [List.take_take, Nat.min_eq_left (by wr_omega)]
    have hget_xs : ((x.be.drop x.bStart).take (x.bEnd - x.bStart))[j - x.bStart]'(by simp; wr_omega) =
        x.be[j]'(by wr_omega) := by
      rw [List.getElem_take, List.getElem_drop]
      have : x.bStart + (j - x.bStart) = j := by wr_omega
      simp only [this]
    have hsafe_j : cur.visited[x.be[j]'(by wr_omega)]'(by wr_omega) = 0 →
        firstZero cur.used < cur.used.length ∧ cur.nxt < cur.tLabel.length ∧
        cur.nxt + 1 < 2 ^ w ∧
        baseVert + firstZero cur.used * lv + x.vLabel[x.be[j]'(by wr_omega)]'(by wr_omega) < 2 ^ w := by
      intro hz
      have hs := hsafe (j - x.bStart) (by simp; wr_omega)
      rw [htake_eq, hget_xs, hcur] at hs
      have hz' : cur.visited.getD (x.be[j]'(by wr_omega)) 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hz
      have hres := hs hz'
      rw [List.getD_eq_getElem _ _ hv_lt] at hres
      exact hres
    have hstep_fold : assignBornFold lv baseVert x.t x.vLabel ((x.be.drop x.bStart).take (j + 1 - x.bStart)) x.st =
        assignBornStep lv baseVert x.t x.vLabel cur (x.be[j]'(by wr_omega)) := by
      rw [slice_take_succ x.be hlo (by wr_omega)]
      simp only [assignBornFold, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [← hcur]; rfl
    sep_step
    subst hv_1
    sep_step
    sep_step
    · -- `vis == 0`: newly born vertex!
      have hvis0 : cur.visited[x.be[j]'(by wr_omega)]'(by wr_omega) = 0 := by
        rw [← hvis]; exact hcond
      have hsf := hsafe_j hvis0
      have hfc : firstZero cur.used < x.st.used.length := by wr_omega
      have hnxt_w : cur.nxt + 1 < 2 ^ w := hsf.2.2.1
      have hclv_w : firstZero cur.used * lv < 2 ^ w := by wr_omega
      have hadd1_w : baseVert + firstZero cur.used * lv < 2 ^ w := by wr_omega
      have hstep_eq : assignBornFold lv baseVert x.t x.vLabel ((x.be.drop x.bStart).take (j + 1 - x.bStart)) x.st =
          { visited := cur.visited.set (x.be[j]'(by wr_omega)) 1
            birth := cur.birth.set (x.be[j]'(by wr_omega)) x.t
            col := cur.col.set (x.be[j]'(by wr_omega)) (firstZero cur.used)
            used := cur.used.set (firstZero cur.used) 1
            bs := cur.bs.set (firstZero cur.used) 2
            tLabel := cur.tLabel.set cur.nxt (baseVert + firstZero cur.used * lv + x.vLabel[x.be[j]'(by wr_omega)]'(by wr_omega))
            tLeft := (cur.tLeft.set cur.nxt (cur.tLeft[x.t]'(by wr_omega))).set x.t cur.nxt
            vertNode := cur.vertNode.set (x.be[j]'(by wr_omega)) cur.nxt
            nxt := cur.nxt + 1 } := by
        rw [hstep_fold]
        unfold assignBornStep
        have hz' : cur.visited.getD (x.be[j]'(by wr_omega)) 0 = 0 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hvis0
        simp only [hz', ↓reduceIte, List.getD_eq_getElem _ _ hv_lt,
          List.getD_eq_getElem _ _ (by wr_omega : x.t < cur.tLeft.length)]
      rw [hstep_eq]
      dsimp only
      sep_step from cur.used
      subst hc_1
      sep_step -- mem[visited + v] := 1
      sep_step -- mem[birth + v] := t
      sep_step -- mem[col + v] := c
      sep_step -- mem[usedColor + c] := 1
      sep_step -- mem[bagState + c] := 2
      sep_step -- vl := mem[vlAddr + v]
      subst hvl_1
      sep_step -- code := baseVert + c * lv + vl
      subst hcode_1
      sep_step -- mem[tLabel + nxt] := code
      sep_step -- oldL := mem[tLeft + t]
      subst holdL_1
      sep_step -- mem[tLeft + nxt] := oldL
      sep_step -- mem[tLeft + t] := nxt
      sep_step -- mem[vertNode + v] := nxt
      sep_step -- nxt := nxt + 1
    · -- `vis ≠ 0`: already visited vertex!
      have hvis_ne : cur.visited[x.be[j]'(by wr_omega)]'(by wr_omega) ≠ 0 := by
        rw [← hvis]; exact hcond
      have hstep_eq : assignBornFold lv baseVert x.t x.vLabel ((x.be.drop x.bStart).take (j + 1 - x.bStart)) x.st = cur := by
        rw [hstep_fold]
        unfold assignBornStep
        have hnz : cur.visited.getD (x.be[j]'(by wr_omega)) 0 ≠ 0 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hvis_ne
        simp only [hnz, ↓reduceIte]
      rw [hstep_eq]
      sep_run
  · sep_run
  all_goals (simp [assignBornFold, hnxt])

/-- Color all bags along topological order `ordAddr[0 .. kBags)`, returning `nxt = kBags + n`. -/
wram_def colorAllBags (fillP markP assignP packP : ℕ)
    (lv, baseVert, kPlus1, kBags, ordAddr, boAddr, beAddr, vlAddr,
     visited, birth, col, usedColor, bagState, tLabel, tLeft, vertNode) {
  nxt := kBags
  for idx in 0 .. kBags {
    t := mem[ordAddr + idx]
    bStart := mem[boAddr + t]
    bEnd := mem[boAddr + t + 1]
    r := fillP(usedColor, kPlus1, 0)
    r := fillP(bagState, kPlus1, 0)
    r := markP(beAddr, bStart, bEnd, visited, col, usedColor, bagState)
    nxt := assignP(lv, baseVert, t, kPlus1, beAddr, bStart, bEnd, vlAddr,
                   visited, birth, col, usedColor, bagState, tLabel, tLeft, vertNode, nxt)
    code := packP(kPlus1, bagState)
    mem[tLabel + t] := code
  }
  return nxt
}

/-- Input bundle for `colorAllBagsSpec`. -/
structure ColorAllBagsInput (lv le k : ℕ) where
  L : LabelledGraph
  D : TreeDecomp
  R : TreeRooting D
  ord : List ℕ
  maxNodes : ℕ

/-- Cost of `colorAllBags`: linear in `D.k + bagTotalSize D + 1`, with factor `O(k + 1)`. -/
def colorAllBagsCost (k : ℕ) (D : TreeDecomp) : ℕ :=
  (120 * (k + 1) + 300) * D.k + (40 * (k + 1) + 300) * bagTotalSize D + 100

def colorAllBagsSpec (w lv le k : ℕ) : Spec (ColorAllBagsInput lv le k) where
  pre := fun x args =>
    ⨆ ordAddr : ℕ, ⨆ boAddr : ℕ, ⨆ beAddr : ℕ, ⨆ vlAddr : ℕ,
    ⨆ visAddr : ℕ, ⨆ birAddr : ℕ, ⨆ colAddr : ℕ, ⨆ uAddr : ℕ, ⨆ bsAddr : ℕ,
    ⨆ tlAddr : ℕ, ⨆ lAddr : ℕ, ⨆ vnAddr : ℕ,
      ⌜args = [lv, 3 ^ (k + 1) + 1, k + 1, x.D.k, ordAddr, boAddr, beAddr, vlAddr,
          visAddr, birAddr, colAddr, uAddr, bsAddr, tlAddr, lAddr, vnAddr] ∧
        x.L.IsValid lv le ∧ x.D.IsTreeDecomposition x.L.graph ∧ WidthAtMost x.D k ∧
        x.D.k + x.L.graph.n ≤ x.maxNodes ∧ x.maxNodes < 2 ^ w ∧
        treeAlphabetSize k lv le < 2 ^ w ∧
        x.ord.length = x.D.k ∧ x.ord.Nodup ∧
        (∀ y ∈ x.ord, y < x.D.k) ∧ (∀ t < x.D.k, t ∈ x.ord) ∧
        (∀ (i j : ℕ) (hi : i < x.ord.length) (hj : j < x.ord.length)
          (h1 : x.ord[i]'hi < x.D.k) (h2 : x.ord[j]'hj < x.D.k),
          i ≤ j → x.R.depth ⟨x.ord[i]'hi, h1⟩ ≤ x.R.depth ⟨x.ord[j]'hj, h2⟩)⌝ *
        Assn.list ordAddr x.ord *
        Assn.list boAddr (bagOffsets x.D) *
        Assn.list beAddr x.D.bags.flatten *
        Assn.list vlAddr x.L.vLabel *
        Assn.free visAddr x.L.graph.n *
        Assn.free birAddr x.L.graph.n *
        Assn.free colAddr x.L.graph.n *
        Assn.free uAddr (k + 1) *
        Assn.free bsAddr (k + 1) *
        Assn.free tlAddr x.maxNodes *
        Assn.list lAddr (List.replicate x.maxNodes x.maxNodes) *
        Assn.free vnAddr x.L.graph.n
  post := fun x args v =>
    let stF := colorAllBagsFold k lv x.D x.L.vLabel x.ord (initColorState x.L.graph.n x.D.k x.maxNodes)
    ⨆ ordAddr : ℕ, ⨆ boAddr : ℕ, ⨆ beAddr : ℕ, ⨆ vlAddr : ℕ,
    ⨆ visAddr : ℕ, ⨆ birAddr : ℕ, ⨆ colAddr : ℕ, ⨆ uAddr : ℕ, ⨆ bsAddr : ℕ,
    ⨆ tlAddr : ℕ, ⨆ lAddr : ℕ, ⨆ vnAddr : ℕ,
      ⌜args = [lv, 3 ^ (k + 1) + 1, k + 1, x.D.k, ordAddr, boAddr, beAddr, vlAddr,
          visAddr, birAddr, colAddr, uAddr, bsAddr, tlAddr, lAddr, vnAddr] ∧
        v = stF.nxt⌝ *
        Assn.list ordAddr x.ord *
        Assn.list boAddr (bagOffsets x.D) *
        Assn.list beAddr x.D.bags.flatten *
        Assn.list vlAddr x.L.vLabel *
        Assn.list visAddr stF.visited *
        Assn.list birAddr stF.birth *
        Assn.list colAddr stF.col *
        Assn.block uAddr (k + 1) *
        Assn.block bsAddr (k + 1) *
        Assn.list tlAddr stF.tLabel *
        Assn.list lAddr stF.tLeft *
        Assn.list vnAddr stF.vertNode

/-- Remaining sum of bag lengths for bags `ord.drop idx`. -/
private def remBagSum (D : TreeDecomp) (ord : List ℕ) (idx : ℕ) : ℕ :=
  ((ord.drop idx).map fun t => (D.bags.getD t []).length).sum

private theorem remBagSum_zero (D : TreeDecomp) (ord : List ℕ)
    (hlen : ord.length = D.k) (hnd : ord.Nodup) (hlt : ∀ y ∈ ord, y < D.k) (hmem : ∀ t < D.k, t ∈ ord) :
    remBagSum D ord 0 = bagTotalSize D := by
  unfold remBagSum bagTotalSize
  rw [List.drop_zero]
  have hperm : ord.Perm (List.range D.k) := by
    refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun t => ?_
    simp only [List.mem_range]
    exact ⟨fun h => hlt t h, fun h => hmem t h⟩
  have hsum := (hperm.map fun t => (D.bags.getD t []).length).sum_eq
  rw [hsum]
  have hmap : (List.range D.k).map (fun t => (D.bags.getD t []).length) = D.bags.map List.length := by
    refine List.ext_getElem (by simp [TreeDecomp.k]) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa [TreeDecomp.k] using hi1)]
  rw [hmap]

private theorem remBagSum_step (D : TreeDecomp) (ord : List ℕ) {idx : ℕ} (hi : idx < ord.length) :
    remBagSum D ord idx = (D.bags.getD (ord[idx]'hi) []).length + remBagSum D ord (idx + 1) := by
  unfold remBagSum
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

set_option maxHeartbeats 600000 in
theorem colorAllBags_meets {w lv le k : ℕ} {p : Program} {f fillP markP assignP packP : ℕ}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (colorAllBags fillP markP assignP packP))
    (hfill : Meets w p fillP (fillConstSpec.withCost fun x _ => 30 * x.1.length + 20))
    (hmark : Meets w p markP (markInheritedSpec.withCost fun x _ => 70 * (x.2.2.1 - x.2.1) + 30))
    (hassign : Meets w p assignP ((assignBornSpec w lv (3 ^ (k + 1) + 1)).withCost fun x _ =>
      (40 * x.st.used.length + 180) * (x.bEnd - x.bStart) + 40))
    (hpack : Meets w p packP ((packBagCodeSpec w).withCost fun bs _ => 50 * bs.length + 25)) :
    Meets w p f ((colorAllBagsSpec w lv le k).withCost fun x _ => colorAllBagsCost k x.D) := by
  sep_enter x with hL hD hW hmax hmax_w htw hord_len hord_nd hord_lt hord_mem hord_mono
  have hkpos : 0 < x.D.k := pos_k_of_isTreeDecomposition hD
  have hvl_len : x.L.vLabel.length = x.L.graph.n := hL.2.1
  have hrem0 := remBagSum_zero x.D x.ord hord_len hord_nd hord_lt hord_mem
  have hbo_len := length_bagOffsets x.D
  have hbe_len := length_flatten_bags x.D
  have hck_entry : (120 * (k + 1) + 290) * x.D.k ≤ (120 * (k + 1) + 300) * x.D.k :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have hcb_entry : (40 * (k + 1) + 290) * remBagSum x.D x.ord 0 ≤ (40 * (k + 1) + 300) * bagTotalSize x.D := by
    rw [hrem0]; exact Nat.mul_le_mul_right _ (by wr_omega)
  sep_step
  -- Convert initial `Assn.free` arrays to `Assn.list` matching `initColorState`
  sep_apply (show Assn.free visAddr x.L.graph.n = Assn.list visAddr (List.replicate x.L.graph.n 0) from rfl)
  sep_apply (show Assn.free birAddr x.L.graph.n = Assn.list birAddr (List.replicate x.L.graph.n 0) from rfl)
  sep_apply (show Assn.free colAddr x.L.graph.n = Assn.list colAddr (List.replicate x.L.graph.n 0) from rfl)
  sep_apply (show Assn.free uAddr (k + 1) = Assn.list uAddr (List.replicate (k + 1) 0) from rfl)
  sep_apply (show Assn.free bsAddr (k + 1) = Assn.list bsAddr (List.replicate (k + 1) 0) from rfl)
  sep_apply (show Assn.free tlAddr x.maxNodes = Assn.list tlAddr (List.replicate x.maxNodes 0) from rfl)
  sep_apply (show Assn.free vnAddr x.L.graph.n = Assn.list vnAddr (List.replicate x.L.graph.n 0) from rfl)
  have h3pos : 0 < 3 ^ (k + 1) := Nat.pow_pos (by wr_omega)
  have hlv_w : lv < 2 ^ w := by
    unfold treeAlphabetSize at htw
    have : lv ≤ (k + 1) * lv := Nat.le_mul_of_pos_left lv (by wr_omega)
    wr_omega
  have hbv_w : 3 ^ (k + 1) + 1 < 2 ^ w := by unfold treeAlphabetSize at htw; wr_omega
  -- initial `nxt` matches the empty fold state
  have hnxt0 : nxt = (colorAllBagsFold k lv x.D x.L.vLabel (List.take 0 x.ord)
      (initColorState x.L.graph.n x.D.k x.maxNodes)).nxt := by
    rw [‹nxt = _›]; rfl
  sep_for (fun idx (ubt : List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let cur := colorAllBagsFold k lv x.D x.L.vLabel (x.ord.take idx)
      (initColorState x.L.graph.n x.D.k x.maxNodes)
    ⟨[lv, 3 ^ (k + 1) + 1, k + 1, x.D.k, ordAddr, boAddr, beAddr, vlAddr,
        visAddr, birAddr, colAddr, uAddr, bsAddr, tlAddr, lAddr, vnAddr,
        cur.nxt, idx, ubt.2.2.1, ubt.2.2.2.1, ubt.2.2.2.2.1, ubt.2.2.2.2.2.1, ubt.2.2.2.2.2.2],
      idx ≤ x.D.k ∧ ubt.1.length = k + 1 ∧ ubt.2.1.length = k + 1,
      (120 * (k + 1) + 290) * (x.D.k - idx) + (40 * (k + 1) + 290) * remBagSum x.D x.ord idx + 20,
      [Assn.list ordAddr x.ord, Assn.list boAddr (bagOffsets x.D),
       Assn.list beAddr x.D.bags.flatten, Assn.list vlAddr x.L.vLabel,
       Assn.list visAddr cur.visited, Assn.list birAddr cur.birth, Assn.list colAddr cur.col,
       Assn.list uAddr ubt.1, Assn.list bsAddr ubt.2.1,
       Assn.list tlAddr cur.tLabel, Assn.list lAddr cur.tLeft, Assn.list vnAddr cur.vertNode]⟩)
    with ⟨curU, curBs, t, bStart, bEnd, r, code⟩
  · -- Body for bag `t = x.ord[idx]`
    generalize hcur : colorAllBagsFold k lv x.D x.L.vLabel (x.ord.take idx)
      (initColorState x.L.graph.n x.D.k x.maxNodes) = cur
    have hinv_idx : ColorInv x.L x.D lv le k x.maxNodes x.R x.ord idx cur := by
      rw [← hcur]
      exact colorAllBagsFold_take_inv hL hD hW hmax hmax_w htw hord_len hord_nd hord_lt hord_mem
        (fun i j hi hj hij => hord_mono i j hi hj _ _ hij) idx (by wr_omega)
    have hpres := colorBagStep_preserves_inv hL hD hW hmax hmax_w htw hord_len hord_nd hord_lt hord_mem
      (fun i j hi hj hij => hord_mono i j hi hj _ _ hij) hhi hinv_idx
    have ht_lt : x.ord[idx]'(by wr_omega) < x.D.k := hord_lt _ (List.getElem_mem _)
    have hbo_succ := bagOffsets_succ x.D ht_lt
    have hbo_tot := bagOffsets_le_total x.D (show x.ord[idx]'(by wr_omega) + 1 ≤ x.D.k by wr_omega)
    have hsl := flatten_bags_slice x.D ht_lt
    have hgetD_bag : x.D.bags.getD (x.ord[idx]'(by wr_omega)) [] = x.D.bags[x.ord[idx]'(by wr_omega)]'ht_lt :=
      List.getD_eq_getElem _ _ ht_lt
    have hrem_st := remBagSum_step x.D x.ord (by wr_omega : idx < x.ord.length)
    rw [hgetD_bag] at hrem_st
    have hdom_slice : ∀ j, (bagOffsets x.D)[x.ord[idx]'(by wr_omega)]'(by wr_omega) ≤ j →
        j < (bagOffsets x.D)[x.ord[idx]'(by wr_omega) + 1]'(by wr_omega) →
        x.D.bags.flatten.getD j 0 < x.L.graph.n := by
      intro j hj1 hj2
      have hsub_lt : j - (bagOffsets x.D)[x.ord[idx]'(by wr_omega)]'(by wr_omega) < (x.D.bags[x.ord[idx]'(by wr_omega)]'ht_lt).length := by wr_omega
      have hf := flatten_bags_getElem x.D ht_lt hsub_lt
      have heq_idx : (bagOffsets x.D)[x.ord[idx]'(by wr_omega)]'(by wr_omega) +
          (j - (bagOffsets x.D)[x.ord[idx]'(by wr_omega)]'(by wr_omega)) = j := by wr_omega
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have hmem : x.D.bags.flatten[j]'(by wr_omega) ∈ x.D.bag (x.ord[idx]'(by wr_omega)) := by
        simp only [TreeDecomp.bag, hgetD_bag, List.mem_toFinset]
        have : x.D.bags.flatten[j]'(by wr_omega) = (x.D.bags[x.ord[idx]'(by wr_omega)]'ht_lt)[j - (bagOffsets x.D)[x.ord[idx]'(by wr_omega)]'(by wr_omega)]'hsub_lt := by
          simpa [heq_idx] using hf
        rw [this]; exact List.getElem_mem hsub_lt
      exact hD.2.2.2.2.1 ⟨x.ord[idx]'(by wr_omega), ht_lt⟩ _ hmem
    have hcol_slice : ∀ j, (bagOffsets x.D)[x.ord[idx]'(by wr_omega)]'(by wr_omega) ≤ j →
        j < (bagOffsets x.D)[x.ord[idx]'(by wr_omega) + 1]'(by wr_omega) →
        cur.visited.getD (x.D.bags.flatten.getD j 0) 0 = 1 →
        cur.col.getD (x.D.bags.flatten.getD j 0) 0 < k + 1 := by
      intro j hj1 hj2 hvis
      exact hinv_idx.col_lt ⟨_, hdom_slice j hj1 hj2⟩ hvis
    have hcur_vlen : cur.visited.length = x.L.graph.n := hinv_idx.len_vis
    have hcur_blen : cur.birth.length = x.L.graph.n := hinv_idx.len_birth
    have hcur_clen : cur.col.length = x.L.graph.n := hinv_idx.len_col
    have hcur_tllen : cur.tLabel.length = x.maxNodes := hinv_idx.len_tLabel
    have hcur_tllen2 : cur.tLeft.length = x.maxNodes := hinv_idx.len_tLeft
    have hcur_vnlen : cur.vertNode.length = x.L.graph.n := hinv_idx.len_vertNode
    sep_step -- t := mem[ordAddr + idx]
    subst ht_1
    sep_step -- bStart := mem[boAddr + t]
    sep_step -- bEnd := mem[boAddr + t + 1]
    have hdom_1 : ∀ j, bStart_1 ≤ j → j < bEnd_1 → x.D.bags.flatten.getD j 0 < cur.visited.length := by
      intro j hj1 hj2; rw [hcur_vlen]; exact hdom_slice j (by wr_omega) (by wr_omega)
    have hcol_1 : ∀ j, bStart_1 ≤ j → j < bEnd_1 → cur.visited.getD (x.D.bags.flatten.getD j 0) 0 = 1 →
        cur.col.getD (x.D.bags.flatten.getD j 0) 0 < curU.length := by
      intro j hj1 hj2 hv; rw [hinv_1]; exact hcol_slice j (by wr_omega) (by wr_omega) hv
    sep_step from (curU, 0) -- fillP(usedColor, k+1, 0)
    sep_step from (curBs, 0) -- fillP(bagState, k+1, 0)
    have hcu_len : curU.length = k + 1 := hinv_1
    have hcb_len : curBs.length = k + 1 := hinv_2
    sep_step from (x.D.bags.flatten, bStart_1, bEnd_1,
      cur.visited, cur.col, List.replicate curU.length 0, List.replicate curBs.length 0) -- markP
    generalize hmarkRes : markInheritedFold cur.visited cur.col
      ((x.D.bags.flatten.drop bStart_1).take (bEnd_1 - bStart_1))
      (List.replicate curU.length 0) (List.replicate curBs.length 0) = markRes
    have hslice_eq : (x.D.bags.flatten.drop bStart_1).take (bEnd_1 - bStart_1) = x.D.bags.getD (x.ord[idx]'(by wr_omega)) [] := by
      rw [hbStart_1, hbEnd_1, hsl, hgetD_bag]
    have hmark_len : markRes.1.length = k + 1 ∧ markRes.2.length = k + 1 := by
      rw [← hmarkRes]
      simpa [hcu_len, hcb_len] using length_markInheritedFold cur.visited cur.col
        ((x.D.bags.flatten.drop bStart_1).take (bEnd_1 - bStart_1))
        (List.replicate curU.length 0) (List.replicate curBs.length 0)
    have hml1 : markRes.1.length = k + 1 := hmark_len.1
    have hml2 : markRes.2.length = k + 1 := hmark_len.2
    have hsafe' : AssignBornSafe w lv (3 ^ (k + 1) + 1) (x.ord[idx]'(by wr_omega)) x.L.vLabel
        ((x.D.bags.flatten.drop bStart_1).take (bEnd_1 - bStart_1))
        { cur with used := markRes.1, bs := markRes.2 } := by
      have hs0 := hpres.1
      dsimp only at hs0
      rw [← hmarkRes, hcu_len, hcb_len, hslice_eq]
      exact hs0
    have hdom_abi : ∀ j, bStart_1 ≤ j → j < bEnd_1 → x.D.bags.flatten.getD j 0 < x.L.vLabel.length := by
      intro j hj1 hj2; rw [hvl_len]; exact hdom_slice j (by wr_omega) (by wr_omega)
    let abi : AssignBornInput :=
      { t := x.ord[idx]'(by wr_omega), be := x.D.bags.flatten,
        bStart := bStart_1, bEnd := bEnd_1,
        vLabel := x.L.vLabel, st := { cur with used := markRes.1, bs := markRes.2 } }
    have habi_le : abi.bStart ≤ abi.bEnd := by change bStart_1 ≤ bEnd_1; wr_omega
    have habi_be : abi.bEnd ≤ abi.be.length := by change bEnd_1 ≤ x.D.bags.flatten.length; wr_omega
    have habi_vl : abi.st.visited.length = abi.vLabel.length := by change cur.visited.length = x.L.vLabel.length; wr_omega
    have habi_bl : abi.st.birth.length = abi.vLabel.length := by change cur.birth.length = x.L.vLabel.length; wr_omega
    have habi_cl : abi.st.col.length = abi.vLabel.length := by change cur.col.length = x.L.vLabel.length; wr_omega
    have habi_vnl : abi.st.vertNode.length = abi.vLabel.length := by change cur.vertNode.length = x.L.vLabel.length; wr_omega
    have habi_ub : abi.st.bs.length = abi.st.used.length := by change markRes.2.length = markRes.1.length; wr_omega
    have habi_ll : abi.st.tLabel.length = abi.st.tLeft.length := by change cur.tLabel.length = cur.tLeft.length; wr_omega
    have habi_t : abi.t < abi.st.tLeft.length := by change x.ord[idx]'(by wr_omega) < cur.tLeft.length; wr_omega
    have habi_ul : abi.st.used.length = k + 1 := hml1
    sep_step from abi
    dsimp only [abi] at *
    subst hnxt_1
    generalize hst2 : assignBornFold lv (3 ^ (k + 1) + 1) (x.ord[idx]'(by wr_omega)) x.L.vLabel
      ((x.D.bags.flatten.drop bStart_1).take (bEnd_1 - bStart_1))
      { cur with used := markRes.1, bs := markRes.2 } = st2
    have hst2_lens : st2.visited.length = x.L.graph.n ∧ st2.birth.length = x.L.graph.n ∧
        st2.col.length = x.L.graph.n ∧ st2.used.length = k + 1 ∧ st2.bs.length = k + 1 ∧
        st2.tLabel.length = x.maxNodes ∧ st2.tLeft.length = x.maxNodes ∧
        st2.vertNode.length = x.L.graph.n := by
      rw [← hst2]
      have h := assignBornFold_lengths lv (3 ^ (k + 1) + 1) (x.ord[idx]'(by wr_omega)) x.L.vLabel
        ((x.D.bags.flatten.drop bStart_1).take (bEnd_1 - bStart_1))
        { cur with used := markRes.1, bs := markRes.2 }
      refine ⟨h.1.trans hcur_vlen, h.2.1.trans hcur_blen, h.2.2.1.trans hcur_clen,
        h.2.2.2.1.trans hml1, h.2.2.2.2.1.trans hml2, h.2.2.2.2.2.1.trans hcur_tllen,
        h.2.2.2.2.2.2.1.trans hcur_tllen2, h.2.2.2.2.2.2.2.trans hcur_vnlen⟩
    have hst2_u : st2.used.length = k + 1 := hst2_lens.2.2.2.1
    have hst2_b : st2.bs.length = k + 1 := hst2_lens.2.2.2.2.1
    have hst2_tl : st2.tLabel.length = x.maxNodes := hst2_lens.2.2.2.2.2.1
    have hbs_lt3 : ∀ z ∈ st2.bs, z < 3 := by
      rw [← hst2]
      have hmark_lt3 : ∀ z ∈ markRes.2, z < 3 := by
        rw [← hmarkRes, hcu_len, hcb_len, hslice_eq]
        have hcol_xs : ∀ v ∈ x.D.bags.getD (x.ord[idx]'(by wr_omega)) [],
            cur.visited.getD v 0 = 1 → cur.col.getD v 0 < k + 1 := by
          intro v hv hvis
          have hv_bag : v ∈ x.D.bag (x.ord[idx]'(by wr_omega)) := by simpa [TreeDecomp.bag] using hv
          exact hinv_idx.col_lt ⟨v, hD.2.2.2.2.1 ⟨x.ord[idx]'(by wr_omega), ht_lt⟩ v hv_bag⟩ hvis
        have hm := markInheritedFold_spec cur.visited cur.col _ (k + 1) hcol_xs
        intro z hz
        obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hz
        have hc' := hm.2.2 c (by rw [← hm.2.1]; exact hc)
        rw [List.getD_eq_getElem _ _ hc] at hc'
        rcases hc'.2.1 with h0 | h1 <;> wr_omega
      suffices ∀ (ys : List ℕ) (st : BagAssignState), (∀ z ∈ st.bs, z < 3) →
          ∀ z ∈ (assignBornFold lv (3 ^ (k + 1) + 1) (x.ord[idx]'(by wr_omega)) x.L.vLabel ys st).bs, z < 3 from
        this _ _ hmark_lt3
      intro ys
      induction ys with
      | nil => intro st h; exact h
      | cons y ys ih =>
        intro st h
        simp only [assignBornFold, List.foldl_cons]
        refine ih _ fun z hz => ?_
        unfold assignBornStep at hz
        split_ifs at hz
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
          by_cases hic : firstZero st.used = i
          · subst hic; rw [List.getElem_set_self]; wr_omega
          · rw [List.getElem_set_ne hic]
            exact h _ (List.getElem_mem (by simp at hi; exact hi))
        · exact h z hz
    have h3pow_lt : 3 ^ st2.bs.length < 2 ^ w := by
      rw [hst2_b]
      unfold treeAlphabetSize at htw; wr_omega
    have hstep_bag : colorAllBagsFold k lv x.D x.L.vLabel (x.ord.take (idx + 1))
        (initColorState x.L.graph.n x.D.k x.maxNodes) =
        { visited := st2.visited, birth := st2.birth, col := st2.col,
          tLabel := st2.tLabel.set (x.ord[idx]'(by wr_omega)) (packBagList st2.bs),
          tLeft := st2.tLeft, vertNode := st2.vertNode, nxt := st2.nxt } := by
      have htake_s : x.ord.take (idx + 1) = x.ord.take idx ++ [x.ord[idx]'(by wr_omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some]
      rw [htake_s]
      simp only [colorAllBagsFold, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change colorBagStep k lv x.D x.L.vLabel
        (colorAllBagsFold k lv x.D x.L.vLabel (x.ord.take idx)
          (initColorState x.L.graph.n x.D.k x.maxNodes)) (x.ord[idx]'(by wr_omega)) = _
      rw [hcur]
      unfold colorBagStep
      have hm' : markInheritedFold cur.visited cur.col
          ((x.D.bags.flatten.drop bStart_1).take (bEnd_1 - bStart_1))
          (List.replicate (k + 1) 0) (List.replicate (k + 1) 0) = markRes := by
        simpa [hcu_len, hcb_len] using hmarkRes
      simp only [← hslice_eq, hm', hst2]
    have hrem_mul : (40 * (k + 1) + 290) * remBagSum x.D x.ord idx =
        (40 * (k + 1) + 290) * (x.D.bags[x.ord[idx]'(by wr_omega)]'ht_lt).length +
        (40 * (k + 1) + 290) * remBagSum x.D x.ord (idx + 1) := by
      rw [hrem_st, Nat.mul_add]
    have hk_mul : (120 * (k + 1) + 290) * (x.D.k - idx) =
        (120 * (k + 1) + 290) + (120 * (k + 1) + 290) * (x.D.k - (idx + 1)) := by
      rw [show x.D.k - idx = 1 + (x.D.k - (idx + 1)) by wr_omega, Nat.mul_add, Nat.mul_one]
    have hcmul_le : (40 * markRes.1.length + 180) * (bEnd_1 - bStart_1) + 70 * (bEnd_1 - bStart_1) ≤
        (40 * (k + 1) + 290) * (x.D.bags[x.ord[idx]'(by wr_omega)]'ht_lt).length := by
      have hb_len : bEnd_1 - bStart_1 = (x.D.bags[x.ord[idx]'(by wr_omega)]'ht_lt).length := by wr_omega
      rw [hml1, hb_len, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by wr_omega)
    rw [hstep_bag]
    dsimp only
    sep_step from st2.bs
    subst hcode_1
    sep_step
    zify at hk_mul hrem_mul hcmul_le
    simp only [Nat.cast_sub (by wr_omega : idx ≤ x.D.k), Nat.cast_sub (by wr_omega : idx + 1 ≤ x.D.k),
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hk_mul hrem_mul hcmul_le ⊢
    wr_omega
  · rw [show x.ord.take x.D.k = x.ord by rw [← hord_len, List.take_length]]
    sep_apply (show Assn.list uAddr curU ≤ Assn.block uAddr (k + 1) * Assn.gc from
      le_trans (Assn.list_le_block (by wr_omega)) (Assn.le_mul_gc _))
    sep_apply (show Assn.list bsAddr curBs ≤ Assn.block bsAddr (k + 1) * Assn.gc from
      le_trans (Assn.list_le_block (by wr_omega)) (Assn.le_mul_gc _))
    sep_run
  · unfold colorAllBagsCost
    have h1 : (120 * (k + 1) + 290) * x.D.k + 9 * x.D.k ≤ (120 * (k + 1) + 300) * x.D.k := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (40 * (k + 1) + 290) * remBagSum x.D x.ord 0 ≤ (40 * (k + 1) + 300) * bagTotalSize x.D := hcb_entry
    zify at h1 h2
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at h1 h2 ⊢
    wr_omega

end MinorDecomp.Mso

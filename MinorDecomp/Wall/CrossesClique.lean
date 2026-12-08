module

public import MinorDecomp.Wall.MeshIntervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Clique minors forced by crosses (`[GSW, Lemma 4.2]`)

This file formalizes Lemma 4.2 (`lem:Kt_from_crosses`) of Gorsky, Seweryn, and Wiederrecht,
*Polynomial bounds for the Graph Minor Structure Theorem* (`arXiv:2504.02532v1`, `[GSW]`):

* `kt_from_crosses`: `[GSW, Lemma 4.2]`, proving that `H'_{c, 2t}` (`t ≥ 5`,
  `c ≥ (t - 3)(t - 4) / 2`) contains a `K_t` minor.
-/

namespace MinorDecomp

namespace Wall

/-! ## Proof of Lemma 4.2 (`lem:Kt_from_crosses`) -/

/-- The wire ordering `π_b` (`length b`) at the start of block `b`:
`π_1 = [0]`, `π_{b+1} = π_b.reverse ++ [b]`. -/
private def wireOrder : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | b + 1 => (wireOrder b).reverse ++ [b]

private lemma wireOrder_length (b : ℕ) : (wireOrder b).length = b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    cases b with
    | zero => rfl
    | succ b => simp [wireOrder, ih]

private lemma wireOrder_nodup (b : ℕ) : (wireOrder b).Nodup := by
  induction b with
  | zero => simp [wireOrder]
  | succ b ih =>
    cases b with
    | zero => simp [wireOrder]
    | succ b =>
      have hlt : ∀ x ∈ wireOrder (b + 1), x < b + 1 := by
        clear ih
        induction (b + 1) with
        | zero => simp [wireOrder]
        | succ k ihk =>
          cases k with
          | zero => simp [wireOrder]
          | succ k =>
            intro x hx
            simp only [wireOrder, List.mem_append, List.mem_reverse, List.mem_singleton] at hx
            rcases hx with h | rfl
            · have := ihk x h; omega
            · omega
      simp only [wireOrder, List.nodup_append, List.nodup_reverse, List.nodup_singleton,
        List.mem_reverse, List.mem_singleton, true_and]
      refine ⟨ih, fun x hx y hy heq => ?_⟩
      subst hy
      have := hlt x hx; omega

private lemma mem_wireOrder_iff {b x : ℕ} : x ∈ wireOrder b ↔ x < b := by
  induction b with
  | zero => simp [wireOrder]
  | succ b ih =>
    cases b with
    | zero => simp [wireOrder]
    | succ b =>
      simp only [wireOrder, List.mem_append, List.mem_reverse, List.mem_singleton, ih]
      omega

private lemma wireOrder_getElem_lt {b r : ℕ} (hr : r < b) :
    (wireOrder b)[r]'(by rw [wireOrder_length]; exact hr) < b :=
  mem_wireOrder_iff.mp (List.getElem_mem _)

private lemma wireOrder_succ_getElem_lt {b s : ℕ} (hb : 1 ≤ b) (hs : s < b) :
    (wireOrder (b + 1))[s]'(by rw [wireOrder_length]; omega) =
      (wireOrder b)[b - 1 - s]'(by rw [wireOrder_length]; omega) := by
  cases b with
  | zero => omega
  | succ b =>
    simp only [wireOrder]
    rw [List.getElem_append_left (by simp [wireOrder_length]; omega), List.getElem_reverse]
    congr 1; simp [wireOrder_length]

private lemma wireOrder_succ_getElem_last {b : ℕ} (hb : 1 ≤ b) :
    (wireOrder (b + 1))[b]'(by rw [wireOrder_length]; omega) = b := by
  cases b with
  | zero => omega
  | succ b =>
    simp only [wireOrder]
    rw [List.getElem_append_right (by simp [wireOrder_length])]
    simp [wireOrder_length]

/-- Starting column `x_b = 3 * (b * (b - 1) / 2)` of block `b`. -/
private def blockX (b : ℕ) : ℕ :=
  3 * (b * (b - 1) / 2)

private lemma blockX_succ (b : ℕ) : blockX (b + 1) = blockX b + 3 * b := by
  unfold blockX
  have heven : 2 ∣ b * (b - 1) := by
    rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (k + k - 1), ?_⟩
      rw [← two_mul, Nat.mul_assoc]
    · refine ⟨(2 * k + 1) * k, ?_⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_left_comm]
  have h1 : (b + 1) * b = b * (b - 1) + 2 * b := by
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.add_sub_cancel]
      calc (b + 1 + 1) * (b + 1) = (b + 1) * b + (b + 1) + (b + 1) := by
            rw [Nat.add_mul, one_mul, Nat.mul_succ]
        _ = (b + 1) * b + 2 * (b + 1) := by omega
  simp only [Nat.add_sub_cancel]
  rcases heven with ⟨q, hq⟩
  have h2 : (b + 1) * b = 2 * (q + b) := by omega
  rw [hq, h2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
  omega

private lemma blockX_mono {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) : blockX b₁ ≤ blockX b₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => rw [blockX_succ]; omega

/-- Block index `b ∈ [1, m - 1]` containing column `x ∈ [1, 3c - 1]` (or `m - 1` in the extension
tail `x > blockX m`). -/
private def colBlock (m x : ℕ) : ℕ :=
  (List.range (m - 1)).foldl (fun acc i => if blockX (i + 1) < x then i + 1 else acc) 1

private lemma colBlock_spec {m c b x : ℕ} (hm : 2 ≤ m) (hb1 : 1 ≤ b) (hbm : b < m)
    (hxlo : blockX b < x)
    (hxhi : x ≤ if b + 1 = m then 3 * c - 1 else blockX (b + 1)) :
    colBlock m x = b := by
  -- Prove by induction on `n ≤ m - 1` that the fold over `List.range n` produces
  -- `if blockX n < x then n else (if n = 0 then 1 else ...)`!
  have hfold : ∀ n : ℕ, n ≤ m - 1 →
      (List.range n).foldl (fun acc i => if blockX (i + 1) < x then i + 1 else acc) 1 =
        if n ≤ b then max n 1 else b := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hnm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      by_cases hnb : n + 1 ≤ b
      · have hlt : blockX (n + 1) < x := lt_of_le_of_lt (blockX_mono hnb) hxlo
        simp [hnb, hlt]
      · have hb_le : b + 1 ≤ n + 1 := by omega
        have hnot : ¬ (blockX (n + 1) < x) := by
          have : b + 1 ≠ m := by omega
          rw [ite_eq_right this] at hxhi
          have := blockX_mono hb_le
          omega
        by_cases hnb' : n ≤ b
        · have heq : n = b := by omega
          subst heq
          simp [hnb, hnot, hb1]
        · simp [hnb, hnb', hnot]
  have := hfold (m - 1) le_rfl
  unfold colBlock
  rw [this]
  split_ifs with h
  · omega
  · rfl

/-- Total, collision-free vertex owner assignment `owner t c y x : Option (Fin t)` for `H'_{c, 2t}`
(`t ≥ 5`, `c ≥ (t - 3) * (t - 4) / 2`). Every branch set in our `K_t`-model is contained in a
distinct fiber of `owner`, making pairwise disjointness immediate. -/
private def crossedOwner (t c y x : ℕ) : Option (Fin t) :=
  let m := t - 3
  let W := 3 * c + 1
  let H := 2 * t
  let c₀ := m * (m - 1) / 2
  if hvalid : 5 ≤ t ∧ c₀ ≤ c ∧ y < H ∧ x < W then
    if y = 0 then some ⟨m, by omega⟩
    else if y = H - 1 then some ⟨m + 1, by omega⟩
    else if x = 0 then some ⟨m, by omega⟩
    else if x = W - 1 then some ⟨m + 2, by omega⟩
    else
      -- Interior cell: `1 ≤ y ≤ 2t - 2`, `1 ≤ x ≤ 3c - 1`.
      let b := colBlock m x
      let xb := blockX b
      let xb_next := blockX (b + 1)
      -- Normalize `y` using vertical symmetry: for odd `b`, `y' = y`; for even `b`, `y' = H - 1 - y`.
      let y' := if b % 2 = 1 then y else H - 1 - y
      let outerSame : Fin t := if b % 2 = 1 then ⟨m, by omega⟩ else ⟨m + 1, by omega⟩
      let outerOpp : Fin t := if b % 2 = 1 then ⟨m + 1, by omega⟩ else ⟨m, by omega⟩
      if hb_lt : b < m then
        if hx_in : x ≤ xb_next ∧ xb < x then
          let k := (x - 1) / 3
          let rem := (x - 1) % 3
          let s := k - xb / 3
          let r := b - 1 - s
          if rem = 0 then
            if 1 ≤ y' ∧ y' ≤ r then
              let w := (wireOrder b).getD (y' - 1) 0
              if hw : w < t then some ⟨w, hw⟩ else none
            else if 1 + r ≤ y' ∧ y' ≤ t - 1 then
              let w := (wireOrder b).getD r 0
              if hw : w < t then some ⟨w, hw⟩ else none
            else if y' = t then
              some ⟨b, by omega⟩
            else if s = 0 then
              some outerOpp
            else if H - 1 - s ≤ y' then
              let w := (wireOrder b).getD (b - 1 - (H - 2 - y')) 0
              if hw : w < t then some ⟨w, hw⟩ else none
            else none
          else if rem = 1 then
            if 1 ≤ y' ∧ y' ≤ r then
              let w := (wireOrder b).getD (y' - 1) 0
              if hw : w < t then some ⟨w, hw⟩ else none
            else if y' = t - 1 then
              some ⟨b, by omega⟩
            else if t ≤ y' ∧ y' ≤ H - 2 - s then
              let w := (wireOrder b).getD r 0
              if hw : w < t then some ⟨w, hw⟩ else none
            else if H - 1 - s ≤ y' then
              let w := (wireOrder b).getD (b - 1 - (H - 2 - y')) 0
              if hw : w < t then some ⟨w, hw⟩ else none
            else if b + 1 = m ∧ x = W - 2 ∧ y' ≤ t - 2 then
              some outerSame
            else none
          else
            -- `rem = 2` (`x = 3k + 3`)
            if 1 ≤ y' ∧ y' ≤ r then
              let w := (wireOrder b).getD (y' - 1) 0
              if hw : w < t then some ⟨w, hw⟩ else none
            else if y' = t - 1 ∨ (y' = t ∧ (s + 1 < b ∨ b + 1 < m)) then
              some ⟨b, by omega⟩
            else if H - 2 - s ≤ y' then
              let w := (wireOrder b).getD (b - 1 - (H - 2 - y')) 0
              if hw : w < t then some ⟨w, hw⟩ else none
            else if s + 1 = b ∧ b + 1 < m ∧ t + 1 ≤ y' ∧ y' ≤ H - 2 - b then
              some ⟨b, by omega⟩
            else if b + 1 = m ∧ x = (if t = 5 then 3 else 3 * (c₀ - 1)) ∧ 2 ≤ y' ∧ y' ≤ t + 2 then
              some ⟨b, by omega⟩
            else none
        else
          -- Extension tail (`b = m - 1` and `xb_next < x ≤ W - 2`).
          if y' = t - 1 then
            some ⟨b, by omega⟩
          else if H - 1 - b ≤ y' then
            let w := (wireOrder b).getD (b - 1 - (H - 2 - y')) 0
            if hw : w < t then some ⟨w, hw⟩ else none
          else if x = W - 2 ∧ y' ≤ t - 2 then
            some outerSame
          else none
      else none
  else none

/-- Coordinate path helper: a list of coordinates `(y, x)` whose consecutive entries are adjacent
in `crossedGrid c (2 * t)`. -/
private def IsCrossedPath (c t : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  L ≠ [] ∧ (∀ p ∈ L, p.1 < 2 * t ∧ p.2 < 3 * c + 1) ∧
  ∀ (i : ℕ) (hi : i + 1 < L.length),
    (crossedGrid c (2 * t)).adj.Adj
      (crossedGridVertex c L[i].1 L[i].2) (crossedGridVertex c L[i + 1].1 L[i + 1].2)

private lemma IsCrossedPath.isConnectedSet {c t : ℕ} {L : List (ℕ × ℕ)} (h : IsCrossedPath c t L) :
    (crossedGrid c (2 * t)).IsConnectedSet {v | v ∈ L.map (fun p => crossedGridVertex c p.1 p.2)} := by
  apply isConnectedSet_of_chain (by simpa using h.1)
  intro i hi
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  exact h.2.2 i hi

/-- Horizontal segment `[(y, x₁), …, (y, x₂)]` (`x₁ ≤ x₂`). -/
private def hSeg (y x₁ x₂ : ℕ) : List (ℕ × ℕ) :=
  (List.range (x₂ + 1 - x₁)).map (fun d => (y, x₁ + d))

/-- Vertical segment `[(y₁, x), …, (y₂, x)]` (`y₁ ≤ y₂`). -/
private def vSeg (x y₁ y₂ : ℕ) : List (ℕ × ℕ) :=
  (List.range (y₂ + 1 - y₁)).map (fun d => (y₁ + d, x))

private lemma mem_hSeg_iff {y x₁ x₂ : ℕ} {p : ℕ × ℕ} (h : x₁ ≤ x₂) :
    p ∈ hSeg y x₁ x₂ ↔ p.1 = y ∧ x₁ ≤ p.2 ∧ p.2 ≤ x₂ := by
  simp only [hSeg, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p.2 - x₁, by omega, Prod.ext h1.symm (by omega)⟩

private lemma mem_vSeg_iff {x y₁ y₂ : ℕ} {p : ℕ × ℕ} (h : y₁ ≤ y₂) :
    p ∈ vSeg x y₁ y₂ ↔ y₁ ≤ p.1 ∧ p.1 ≤ y₂ ∧ p.2 = x := by
  simp only [vSeg, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨by omega, by omega, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p.1 - y₁, by omega, Prod.ext (by omega) h3.symm⟩

private lemma isConnectedSet_hSeg {c t y x₁ x₂ : ℕ} (hy : y < 2 * t) (hle : x₁ ≤ x₂)
    (hx₂ : x₂ < 3 * c + 1) :
    (crossedGrid c (2 * t)).IsConnectedSet
      {v | v ∈ (hSeg y x₁ x₂).map (fun p => crossedGridVertex c p.1 p.2)} := by
  apply IsCrossedPath.isConnectedSet
  refine ⟨by intro h; have := congrArg List.length h; simp [hSeg] at this; omega, ?_, ?_⟩
  · intro p hp; rw [mem_hSeg_iff hle] at hp; exact ⟨by omega, by omega⟩
  · intro i hi
    simp only [hSeg, List.length_map, List.length_range] at hi
    simp only [hSeg, List.getElem_map, List.getElem_range]
    have hstep : x₁ + (i + 1) = (x₁ + i) + 1 := by omega
    rw [hstep]
    exact crossedGrid_adj_horiz hy (by omega)

private lemma isConnectedSet_vSeg_nonseam {c t x y₁ y₂ : ℕ} (hle : y₁ ≤ y₂) (hy₂ : y₂ < 2 * t)
    (hx : x < 3 * c + 1) (hno : y₂ < t ∨ t ≤ y₁) :
    (crossedGrid c (2 * t)).IsConnectedSet
      {v | v ∈ (vSeg x y₁ y₂).map (fun p => crossedGridVertex c p.1 p.2)} := by
  apply IsCrossedPath.isConnectedSet
  refine ⟨by intro h; have := congrArg List.length h; simp [vSeg] at this; omega, ?_, ?_⟩
  · intro p hp; rw [mem_vSeg_iff hle] at hp; exact ⟨by omega, by omega⟩
  · intro i hi
    simp only [vSeg, List.length_map, List.length_range] at hi
    simp only [vSeg, List.getElem_map, List.getElem_range]
    have hstep : y₁ + (i + 1) = (y₁ + i) + 1 := by omega
    rw [hstep]
    have hne : (y₁ + i) + 1 ≠ (2 * t) / 2 := by rcases hno with h | h <;> omega
    exact crossedGrid_adj_vert_nonseam (by omega) hne hx

private lemma isConnectedSet_vSeg_bridge {c t k y₁ y₂ : ℕ} (ht : 1 ≤ t) (hk : k ≤ c)
    (hle : y₁ ≤ y₂) (hy₂ : y₂ < 2 * t) :
    (crossedGrid c (2 * t)).IsConnectedSet
      {v | v ∈ (vSeg (3 * k) y₁ y₂).map (fun p => crossedGridVertex c p.1 p.2)} := by
  apply IsCrossedPath.isConnectedSet
  refine ⟨by intro h; have := congrArg List.length h; simp [vSeg] at this; omega, ?_, ?_⟩
  · intro p hp; rw [mem_vSeg_iff hle] at hp; exact ⟨by omega, by omega⟩
  · intro i hi
    simp only [vSeg, List.length_map, List.length_range] at hi
    simp only [vSeg, List.getElem_map, List.getElem_range]
    have hstep : y₁ + (i + 1) = (y₁ + i) + 1 := by omega
    rw [hstep]
    by_cases hmid : y₁ + i + 1 = t
    · have h1 : y₁ + i = t - 1 := by omega
      rw [hmid, h1]
      exact crossedGrid_adj_seam_bridge ht hk
    · exact crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega)

/-- Helper: map coordinate lists to vertex lists and combine connected lists sharing an adjacent
pair of coordinates. -/
private lemma isConnectedSet_map_append {G : Graph} {L₁ L₂ : List (ℕ × ℕ)} {f : ℕ × ℕ → ℕ}
    (h1 : G.IsConnectedSet {v | v ∈ L₁.map f}) (h2 : G.IsConnectedSet {v | v ∈ L₂.map f})
    {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ L₁) (hp₂ : p₂ ∈ L₂) (hadj : G.adj.Adj (f p₁) (f p₂)) :
    G.IsConnectedSet {v | v ∈ (L₁ ++ L₂).map f} := by
  have heq : {v | v ∈ (L₁ ++ L₂).map f} = {v | v ∈ L₁.map f} ∪ {v | v ∈ L₂.map f} := by
    ext v; simp [List.map_append]
  rw [heq]
  exact isConnectedSet_union_of_adj h1 h2 (List.mem_map_of_mem hp₁) (List.mem_map_of_mem hp₂) hadj

/-- Mirror a coordinate list vertically across `y ↦ 2 * t - 1 - y`. -/
private def flipCoords (t : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.map (fun p => (2 * t - 1 - p.1, p.2))

private lemma crossedGrid_adj_flipY {c t y₁ x₁ y₂ x₂ : ℕ}
    (hy₁ : y₁ < 2 * t) (hx₁ : x₁ < 3 * c + 1) (_hy₂ : y₂ < 2 * t) (hx₂ : x₂ < 3 * c + 1)
    (hadj : (crossedGrid c (2 * t)).adj.Adj
      (crossedGridVertex c y₁ x₁) (crossedGridVertex c y₂ x₂)) :
    (crossedGrid c (2 * t)).adj.Adj
      (crossedGridVertex c (2 * t - 1 - y₁) x₁) (crossedGridVertex c (2 * t - 1 - y₂) x₂) := by
  rcases hadj with ⟨_, e, he, hjoins⟩
  have hmid : (2 * t) / 2 = t := by omega
  simp only [crossedGrid, hmid, List.mem_append] at he
  have hsym : ∀ a₁ b₁ a₂ b₂ : ℕ,
      a₁ < 2 * t → b₁ < 3 * c + 1 → a₂ < 2 * t → b₂ < 3 * c + 1 →
      ((crossedGridVertex c a₁ b₁ = crossedGridVertex c y₁ x₁ ∧
        crossedGridVertex c a₂ b₂ = crossedGridVertex c y₂ x₂) ∨
       (crossedGridVertex c a₁ b₁ = crossedGridVertex c y₂ x₂ ∧
        crossedGridVertex c a₂ b₂ = crossedGridVertex c y₁ x₁)) →
      (crossedGrid c (2 * t)).adj.Adj
        (crossedGridVertex c (2 * t - 1 - a₁) b₁) (crossedGridVertex c (2 * t - 1 - a₂) b₂) →
      (crossedGrid c (2 * t)).adj.Adj
        (crossedGridVertex c (2 * t - 1 - y₁) x₁) (crossedGridVertex c (2 * t - 1 - y₂) x₂) := by
    intro a₁ b₁ a₂ b₂ _ hb₁ _ hb₂ hj hres
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ⟨e1, e2⟩ := gridVertex_inj hb₁ hx₁ h1
      have ⟨e3, e4⟩ := gridVertex_inj hb₂ hx₂ h2
      rwa [← e1, ← e2, ← e3, ← e4]
    · have ⟨e1, e2⟩ := gridVertex_inj hb₁ hx₂ h1
      have ⟨e3, e4⟩ := gridVertex_inj hb₂ hx₁ h2
      rw [← e1, ← e2, ← e3, ← e4]; exact hres.symm
  rcases he with (((he1 | he2) | he3) | he4)
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he1
    rcases he1 with ⟨y, hy, x, hx, rfl⟩
    exact hsym y x y (x + 1) hy (by omega) hy (by omega) hjoins
      (crossedGrid_adj_horiz (by omega) (by omega))
  · simp only [List.mem_flatMap, List.mem_range] at he2
    rcases he2 with ⟨y, hy, he2'⟩
    split_ifs at he2' with hyn
    · simp at he2'
    · simp only [List.mem_map, List.mem_range] at he2'
      rcases he2' with ⟨x, hx, rfl⟩
      refine hsym y x (y + 1) x (by omega) hx (by omega) hx hjoins ?_
      have hsub : 2 * t - 1 - y = (2 * t - 1 - (y + 1)) + 1 := by omega
      rw [hsub]
      exact (crossedGrid_adj_vert_nonseam (by omega) (by omega) hx).symm
  · split_ifs at he3 with hcond
    · simp only [List.mem_map, List.mem_range] at he3
      rcases he3 with ⟨k, hk, rfl⟩
      refine hsym (t - 1) (3 * k) t (3 * k) (by omega) (by omega) hcond.2 (by omega) hjoins ?_
      have h1 : 2 * t - 1 - (t - 1) = t := by omega
      have h2 : 2 * t - 1 - t = t - 1 := by omega
      rw [h1, h2]
      exact (crossedGrid_adj_seam_bridge hcond.1 (by omega)).symm
    · simp at he3
  · split_ifs at he4 with hcond
    · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he4
      rcases he4 with ⟨k, hk, rfl | rfl⟩
      · refine hsym (t - 1) (3 * k + 1) t (3 * k + 2) (by omega) (by omega) hcond.2 (by omega) hjoins ?_
        have h1 : 2 * t - 1 - (t - 1) = t := by omega
        have h2 : 2 * t - 1 - t = t - 1 := by omega
        rw [h1, h2]
        exact (crossedGrid_adj_cross2 hcond.1 hk).symm
      · refine hsym (t - 1) (3 * k + 2) t (3 * k + 1) (by omega) (by omega) hcond.2 (by omega) hjoins ?_
        have h1 : 2 * t - 1 - (t - 1) = t := by omega
        have h2 : 2 * t - 1 - t = t - 1 := by omega
        rw [h1, h2]
        exact (crossedGrid_adj_cross1 hcond.1 hk).symm
    · simp at he4

private lemma isConnectedSet_flipCoords {c t : ℕ} {L : List (ℕ × ℕ)}
    (hb : ∀ p ∈ L, p.1 < 2 * t ∧ p.2 < 3 * c + 1)
    (hconn : (crossedGrid c (2 * t)).IsConnectedSet
      {v | v ∈ L.map (fun p => crossedGridVertex c p.1 p.2)}) :
    (crossedGrid c (2 * t)).IsConnectedSet
      {v | v ∈ (flipCoords t L).map (fun p => crossedGridVertex c p.1 p.2)} := by
  let S := {v | v ∈ L.map (fun p => crossedGridVertex c p.1 p.2)}
  let S' := {v | v ∈ (flipCoords t L).map (fun p => crossedGridVertex c p.1 p.2)}
  have hdec : ∀ v ∈ S, ∃ p ∈ L, crossedGridVertex c p.1 p.2 = v := fun v hv => List.mem_map.mp hv
  -- Graph homomorphism `S → S'` sending `(y, x)` to `(2t - 1 - y, x)`.
  let W := 3 * c + 1
  have hW : 0 < W := by omega
  let flipV : ℕ → ℕ := fun v => crossedGridVertex c (2 * t - 1 - v / W) (v % W)
  have hflip_eq : ∀ p : ℕ × ℕ, p.2 < W →
      flipV (crossedGridVertex c p.1 p.2) = crossedGridVertex c (2 * t - 1 - p.1) p.2 := by
    intro ⟨y, x⟩ hx
    unfold flipV crossedGridVertex gridVertex
    have hd : (y * W + x) / W = y := by
      rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt hx, Nat.add_zero]
    have hm : (y * W + x) % W = x := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    rw [hd, hm]
  have hmem_flip : ∀ v ∈ S, flipV v ∈ S' := by
    intro v hv
    rcases hdec v hv with ⟨p, hp, rfl⟩
    rw [hflip_eq p (hb p hp).2]
    exact List.mem_map.mpr ⟨(2 * t - 1 - p.1, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
  let emb : ((crossedGrid c (2 * t)).adj.induce S) →g ((crossedGrid c (2 * t)).adj.induce S') := {
    toFun := fun x => ⟨flipV x.1, hmem_flip x.1 x.2⟩
    map_rel' := by
      intro x y hadj
      rcases hdec x.1 x.2 with ⟨px, hpx, hpxe⟩
      rcases hdec y.1 y.2 with ⟨py, hpy, hpye⟩
      change (crossedGrid c (2 * t)).adj.Adj (flipV x.1) (flipV y.1)
      rw [← hpxe, ← hpye, hflip_eq px (hb px hpx).2, hflip_eq py (hb py hpy).2]
      exact crossedGrid_adj_flipY (hb px hpx).1 (hb px hpx).2 (hb py hpy).1 (hb py hpy).2
        (hpxe ▸ hpye ▸ hadj)
  }
  obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty
  refine { preconnected := ?_, nonempty := ⟨emb ⟨v₀, hv₀⟩⟩ }
  intro ⟨u', hu'⟩ ⟨v', hv'⟩
  rcases List.mem_map.mp hu' with ⟨p₁', hp₁', rfl⟩
  rcases List.mem_map.mp hp₁' with ⟨p₁, hp₁, rfl⟩
  rcases List.mem_map.mp hv' with ⟨p₂', hp₂', rfl⟩
  rcases List.mem_map.mp hp₂' with ⟨p₂, hp₂, rfl⟩
  have h1 : crossedGridVertex c p₁.1 p₁.2 ∈ S := List.mem_map.mpr ⟨p₁, hp₁, rfl⟩
  have h2 : crossedGridVertex c p₂.1 p₂.2 ∈ S := List.mem_map.mpr ⟨p₂, hp₂, rfl⟩
  obtain ⟨w⟩ := hconn.preconnected ⟨_, h1⟩ ⟨_, h2⟩
  have hr := (w.map emb).reachable
  have he1 : emb ⟨_, h1⟩ = ⟨crossedGridVertex c (2 * t - 1 - p₁.1) p₁.2, hu'⟩ :=
    Subtype.ext (hflip_eq p₁ (hb p₁ hp₁).2)
  have he2 : emb ⟨_, h2⟩ = ⟨crossedGridVertex c (2 * t - 1 - p₂.1) p₂.2, hv'⟩ :=
    Subtype.ext (hflip_eq p₂ (hb p₂ hp₂).2)
  rwa [he1, he2] at hr

/-- Segment of an existing wire `w = (wireOrder b)[r]` traversing block `b` (`1 ≤ b < m`)
in the canonical (odd `b`, TOP → BOT) orientation, ending at `endX`. -/
private def wireBlockOdd (t b s endX : ℕ) : List (ℕ × ℕ) :=
  let xb := blockX b
  let r := b - 1 - s
  let k := xb / 3 + s
  hSeg (1 + r) (xb + 1) (3 * k + 1) ++
  vSeg (3 * k + 1) (1 + r) (t - 1) ++
  vSeg (3 * k + 2) t (2 * t - 2 - s) ++
  hSeg (2 * t - 2 - s) (3 * k + 2) endX

/-- The new wire `b` weaving across block `b` (`1 ≤ b < m`) in the canonical (odd `b`)
orientation, plus its exit drop (if `b + 1 < m`) or right tail & pillar (if `b + 1 = m`). -/
private def newWireOdd (t c b : ℕ) : List (ℕ × ℕ) :=
  let m := t - 3
  let W := 3 * c + 1
  let xb := blockX b
  let xb_next := blockX (b + 1)
  let c₀ := m * (m - 1) / 2
  -- Weave across steps `s = 0 .. b - 1`:
  let weave : List (ℕ × ℕ) :=
    (List.range b).flatMap (fun s =>
      let k := xb / 3 + s
      if s + 1 < b ∨ b + 1 < m then
        [(t, 3 * k + 1), (t - 1, 3 * k + 2), (t - 1, 3 * k + 3), (t, 3 * k + 3)]
      else
        [(t, 3 * k + 1), (t - 1, 3 * k + 2)])
  if b + 1 < m then
    weave ++ vSeg xb_next t (2 * t - 2 - b)
  else
    let tail := hSeg (t - 1) (xb_next - 1) (W - 2)
    let pillar :=
      if t ≤ W then
        vSeg (if t = 5 then 3 else 3 * (c₀ - 1)) 2 (t + 2)
      else []
    weave ++ tail ++ pillar

/-- Complete coordinate list for branch `i : Fin t` in `H'_{c, 2t}` (`t ≥ 5`, `c ≥ c₀`). -/
public def crossedBranchCoords (t c : ℕ) (i : Fin t) : List (ℕ × ℕ) :=
  let m := t - 3
  let W := 3 * c + 1
  let H := 2 * t
  let endOf : ℕ → ℕ := fun b => if b + 1 = m then W - 2 else blockX (b + 1)
  if _hi : i.1 < m then
    -- Inner wire `i`: born in block `b₀ = i` (for `i ≥ 1`), then traverses blocks `b = max i 1 .. m - 1`
    -- (for `i = 0`, traverses blocks `1 .. m - 1`).
    let birth : List (ℕ × ℕ) :=
      if i.1 = 0 then []
      else if i.1 % 2 = 1 then newWireOdd t c i.1
      else flipCoords t (newWireOdd t c i.1)
    let blocks : List (ℕ × ℕ) :=
      (List.range (m - (i.1 + 1))).flatMap (fun d =>
        let b := i.1 + 1 + d
        let r := (wireOrder b).idxOf i.1
        let s := b - 1 - r
        let seg := wireBlockOdd t b s (endOf b)
        if b % 2 = 1 then seg else flipCoords t seg)
    birth ++ blocks
  else if i.1 = m then
    -- `Outer_Top`: row `0`, col `0` (`1..H-2`), fingers at `blockX b + 1` for even `b ∈ [2, m-1]`,
    -- plus final finger at `W - 2` if `m - 1` is odd.
    let base := hSeg 0 0 (W - 1) ++ vSeg 0 1 (H - 2)
    let fingers := (List.range m).flatMap (fun b =>
      if 2 ≤ b ∧ b % 2 = 0 then vSeg (blockX b + 1) 1 (t - 2) else [])
    let finFinger := if (m - 1) % 2 = 1 then vSeg (W - 2) 1 (t - 2) else []
    base ++ fingers ++ finFinger
  else if i.1 = m + 1 then
    -- `Outer_Bot`: row `H - 1`, fingers at `blockX b + 1` for odd `b ∈ [1, m-1]`,
    -- plus final finger at `W - 2` if `m - 1` is even.
    let base := hSeg (H - 1) 0 (W - 1)
    let fingers := (List.range m).flatMap (fun b =>
      if 1 ≤ b ∧ b % 2 = 1 then vSeg (blockX b + 1) (t + 1) (H - 2) else [])
    let finFinger := if (m - 1) % 2 = 0 then vSeg (W - 2) (t + 1) (H - 2) else []
    base ++ fingers ++ finFinger
  else
    -- `Outer_Right`: col `W - 1`, rows `1 .. H - 2`.
    vSeg (W - 1) 1 (H - 2)

private lemma c0_bounds {t c : ℕ} (ht : 5 ≤ t) (hc : (t - 3) * (t - 3 - 1) / 2 ≤ c) :
    1 ≤ (t - 3) * (t - 3 - 1) / 2 ∧
    (t = 5 → (t - 3) * (t - 3 - 1) / 2 = 1) ∧
    (6 ≤ t → 3 ≤ (t - 3) * (t - 3 - 1) / 2) ∧
    1 ≤ c ∧
    blockX (t - 3) ≤ 3 * c := by
  have h1 : 1 ≤ (t - 3) * (t - 3 - 1) / 2 := by
    have : 2 ≤ (t - 3) * (t - 3 - 1) :=
      Nat.mul_le_mul (show 2 ≤ t - 3 by omega) (show 1 ≤ t - 3 - 1 by omega)
    omega
  have hbm : blockX (t - 3) = 3 * ((t - 3) * (t - 3 - 1) / 2) := rfl
  refine ⟨h1, fun h => by subst h; rfl, fun h => ?_, by omega, by omega⟩
  have : 6 ≤ (t - 3) * (t - 3 - 1) :=
    Nat.mul_le_mul (show 3 ≤ t - 3 by omega) (show 2 ≤ t - 3 - 1 by omega)
  omega

private lemma blockX_bounds {t c b : ℕ} (hc : (t - 3) * (t - 3 - 1) / 2 ≤ c)
    (hb1 : 1 ≤ b) (hbm : b < t - 3) :
    let endX := if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1)
    3 * (blockX b / 3) = blockX b ∧
    blockX (b + 1) = blockX b + 3 * b ∧
    blockX (b + 1) ≤ 3 * c ∧
    endX ≤ 3 * c - 1 ∧
    (b + 1 = t - 3 → blockX (b + 1) = 3 * ((t - 3) * (t - 3 - 1) / 2)) := by
  have hxb_div : 3 * (blockX b / 3) = blockX b := by unfold blockX; omega
  have hxbn_eq : blockX (b + 1) = blockX b + 3 * b := blockX_succ b
  have hbm_eq : blockX (t - 3) = 3 * ((t - 3) * (t - 3 - 1) / 2) := rfl
  have hxbn_le : blockX (b + 1) ≤ 3 * c := by
    have hle1 : blockX (b + 1) ≤ blockX (t - 3) := blockX_mono (by omega)
    omega
  have hendX_le : (if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1)) ≤ 3 * c - 1 := by
    split_ifs with h
    · exact le_rfl
    · have h1 : blockX (b + 1 + 1) ≤ blockX (t - 3) := blockX_mono (by omega)
      rw [blockX_succ] at h1; omega
  exact ⟨hxb_div, hxbn_eq, hxbn_le, hendX_le, fun h => h ▸ hbm_eq⟩

private lemma cc_y_act_bounds {t y b : ℕ} (ht : 5 ≤ t) (hy1 : 1 ≤ y) (hy2 : y ≤ 2 * t - 2)
    (hb : b % 2 = 1 ∨ b % 2 = 0) :
    let ya := if b % 2 = 1 then y else 2 * t - 1 - y
    ya < 2 * t ∧ ya ≠ 0 ∧ ya ≠ 2 * t - 1 ∧
    (if b % 2 = 1 then ya else 2 * t - 1 - ya) = y := by
  rcases hb with h | h <;> (simp [h]; omega)

private lemma cc_s_lt_b {xb x b : ℕ} (hdiv : 3 * (xb / 3) = xb) (hx1 : xb < x) (hx2 : x ≤ xb + 3 * b) :
    (x - 1) / 3 - xb / 3 < b := by omega

private lemma cc_not_le_of_add {a y : ℕ} (h : 1 + a ≤ y) : ¬ (1 ≤ y ∧ y ≤ a) := by omega
private lemma cc_not_lt_top {t b s' y : ℕ} (hbm : b < t - 3) (hy : t + 1 ≤ y) :
    ¬ (1 ≤ y ∧ y ≤ b - 1 - s') ∧ ¬ (1 + (b - 1 - s') ≤ y ∧ y ≤ t - 1) ∧ y ≠ t := by omega
private lemma cc_not_ge_t {t b s' y : ℕ} (hbm : b < t - 3) (hy : t ≤ y) :
    ¬ (1 ≤ y ∧ y ≤ b - 1 - s') ∧ y ≠ t - 1 := by omega
private lemma cc_not_hi1 {t b s' y : ℕ} (hbm : b < t - 3) (hs' : s' < b) (hy : 2 * t - 1 - s' ≤ y) :
    ¬ (1 ≤ y ∧ y ≤ b - 1 - s') ∧ y ≠ t - 1 ∧ ¬ (t ≤ y ∧ y ≤ 2 * t - 2 - s') := by omega
private lemma cc_not_hi2 {t b s' y : ℕ} (hbm : b < t - 3) (hs' : s' < b) (hy : 2 * t - 2 - s' ≤ y) :
    ¬ (1 ≤ y ∧ y ≤ b - 1 - s') ∧ ¬ (y = t - 1 ∨ y = t ∧ (s' + 1 < b ∨ b + 1 < t - 3)) := by omega
private lemma cc_not_out_tm1 {t b y : ℕ} (hbm : b < t - 3) (hy : 2 * t - 1 - b ≤ y) : y ≠ t - 1 := by omega
private lemma cc_not_le_of_eq_t {t b s' y : ℕ} (hbm : b < t - 3) (hy : y = t) :
    ¬ (1 ≤ y ∧ y ≤ b - 1 - s') ∧ ¬ (1 + (b - 1 - s') ≤ y ∧ y ≤ t - 1) := by omega
private lemma cc_not_le_of_eq_tm1 {t b s' y : ℕ} (hbm : b < t - 3) (hy : y = t - 1) :
    ¬ (1 ≤ y ∧ y ≤ b - 1 - s') := by omega
private lemma cc_not_le_of_mid_or {t b s' y : ℕ} (hbm : b < t - 3)
    (hy : y = t - 1 ∨ y = t ∧ (s' + 1 < b ∨ b + 1 < t - 3)) :
    ¬ (1 ≤ y ∧ y ≤ b - 1 - s') := by rcases hy with h | ⟨h, _⟩ <;> omega
private lemma cc_not_drop_prev {t b s' y : ℕ} (hbm : b < t - 3) (hs' : s' + 1 = b)
    (hy1 : t + 1 ≤ y) (hy2 : y ≤ 2 * t - 2 - b) :
    ¬ (1 ≤ y ∧ y ≤ b - 1 - s') ∧
    ¬ (y = t - 1 ∨ y = t ∧ (s' + 1 < b ∨ b + 1 < t - 3)) ∧
    ¬ (2 * t - 2 - s' ≤ y) := by omega
private lemma cc_not_pillar_prev {t b s' y : ℕ} (h1 : b + 1 = t - 3) (h2 : b - 1 - s' < y)
    (h3 : y < 2 * t - 2 - s') :
    ¬ (1 ≤ y ∧ y ≤ b - 1 - s') ∧
    ¬ (2 * t - 2 - s' ≤ y) ∧
    ¬ (s' + 1 = b ∧ b + 1 < t - 3 ∧ t + 1 ≤ y ∧ y ≤ 2 * t - 2 - b) := by omega

private lemma wireBlockOdd_eval {t c b r w : ℕ} (ht : 5 ≤ t)
    (hc : (t - 3) * (t - 3 - 1) / 2 ≤ c) (hb1 : 1 ≤ b) (hbm : b < t - 3)
    (hr : r < b) (hw_eq : (wireOrder b)[r]'(by rw [wireOrder_length]; omega) = w)
    (hxb_div : 3 * (blockX b / 3) = blockX b)
    (hxbn_eq : blockX (b + 1) = blockX b + 3 * b)
    (hendX_le : (if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1)) ≤ 3 * c - 1)
    (y x : ℕ) (hy1 : 1 ≤ y) (hy2 : y ≤ 2 * t - 2) (hxl : blockX b < x)
    (hxr : x ≤ if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1))
    (hbpar : b % 2 = 1 ∨ b % 2 = 0)
    (hspec :
      if x ≤ blockX (b + 1) then
        let k' := (x - 1) / 3
        let rem := (x - 1) % 3
        let s' := k' - blockX b / 3
        let r' := b - 1 - s'
        (rem = 0 ∧ ((1 ≤ y ∧ y ≤ r' ∧ y - 1 = r) ∨
                    (1 + r' ≤ y ∧ y ≤ t - 1 ∧ r' = r) ∨
                    (t + 1 ≤ y ∧ s' ≠ 0 ∧ 2 * t - 1 - s' ≤ y ∧ b - 1 - (2 * t - 2 - y) = r))) ∨
        (rem = 1 ∧ ((1 ≤ y ∧ y ≤ r' ∧ y - 1 = r) ∨
                    (t ≤ y ∧ y ≤ 2 * t - 2 - s' ∧ r' = r) ∨
                    (2 * t - 1 - s' ≤ y ∧ b - 1 - (2 * t - 2 - y) = r))) ∨
        (rem = 2 ∧ ((1 ≤ y ∧ y ≤ r' ∧ y - 1 = r) ∨
                    (2 * t - 2 - s' ≤ y ∧ b - 1 - (2 * t - 2 - y) = r)))
      else
        2 * t - 1 - b ≤ y ∧ b - 1 - (2 * t - 2 - y) = r) :
    let y_act := if b % 2 = 1 then y else 2 * t - 1 - y
    crossedOwner t c y_act x = some ⟨w, by have := wireOrder_getElem_lt hr; omega⟩ := by
  dsimp only
  have hw_lt : w < b := hw_eq ▸ wireOrder_getElem_lt hr
  have hwt : w < t := by omega
  obtain ⟨hy_act_lt, hy_act_ne0, hy_act_neH, hy'_eq⟩ := cc_y_act_bounds ht hy1 hy2 hbpar
  have hx_lt : x < 3 * c + 1 := by omega
  have hx_ne0 : x ≠ 0 := by omega
  have hx_neW : x ≠ 3 * c + 1 - 1 := by omega
  have hcb : colBlock (t - 3) x = b := colBlock_spec (by omega) hb1 hbm hxl hxr
  have hgetD : ∀ idx : ℕ, idx = r → (wireOrder b).getD idx 0 = w := by
    intro idx hidx; rw [hidx]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [wireOrder_length]; omega : r < (wireOrder b).length),
      Option.getD_some, hw_eq]
  unfold crossedOwner; dsimp only
  rw [dite_eq_left ⟨ht, hc, hy_act_lt, hx_lt⟩, ite_eq_right hy_act_ne0, ite_eq_right hy_act_neH,
    ite_eq_right hx_ne0, ite_eq_right hx_neW]
  simp only [hcb, hbm, ↓reduceDIte, hy'_eq]
  by_cases hxin : x ≤ blockX (b + 1)
  · have hxin' : x ≤ blockX (b + 1) ∧ blockX b < x := ⟨hxin, hxl⟩
    simp only [hxin', and_self, ↓reduceDIte]
    simp only [hxin, ↓reduceIte] at hspec
    have hs'_lt : (x - 1) / 3 - blockX b / 3 < b := cc_s_lt_b hxb_div hxl (hxbn_eq ▸ hxin)
    rcases hspec with ⟨hrem, hc1 | hc2 | hc3⟩ | ⟨hrem, hc1 | hc2 | hc3⟩ | ⟨hrem, hc1 | hc2⟩
    · rw [ite_eq_left hrem, ite_eq_left ⟨hc1.1, hc1.2.1⟩]
      simp only [hgetD _ hc1.2.2, hwt, ↓reduceDIte]
    · rw [ite_eq_left hrem, ite_eq_right (cc_not_le_of_add hc2.1), ite_eq_left ⟨hc2.1, hc2.2.1⟩]
      simp only [hgetD _ hc2.2.2, hwt, ↓reduceDIte]
    · obtain ⟨h1, h2, h3⟩ := cc_not_lt_top (s' := (x - 1) / 3 - blockX b / 3) hbm hc3.1
      rw [ite_eq_left hrem, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
        ite_eq_right hc3.2.1, ite_eq_left hc3.2.2.1]
      simp only [hgetD _ hc3.2.2.2, hwt, ↓reduceDIte]
    · have h0 : ¬ ((x - 1) % 3 = 0) := by rw [hrem]; decide
      rw [ite_eq_right h0, ite_eq_left hrem, ite_eq_left ⟨hc1.1, hc1.2.1⟩]
      simp only [hgetD _ hc1.2.2, hwt, ↓reduceDIte]
    · have h0 : ¬ ((x - 1) % 3 = 0) := by rw [hrem]; decide
      obtain ⟨h1, h2⟩ := cc_not_ge_t (s' := (x - 1) / 3 - blockX b / 3) hbm hc2.1
      rw [ite_eq_right h0, ite_eq_left hrem, ite_eq_right h1, ite_eq_right h2,
        ite_eq_left ⟨hc2.1, hc2.2.1⟩]
      simp only [hgetD _ hc2.2.2, hwt, ↓reduceDIte]
    · have h0 : ¬ ((x - 1) % 3 = 0) := by rw [hrem]; decide
      obtain ⟨h1, h2, h3⟩ := cc_not_hi1 hbm hs'_lt hc3.1
      rw [ite_eq_right h0, ite_eq_left hrem, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
        ite_eq_left hc3.1]
      simp only [hgetD _ hc3.2, hwt, ↓reduceDIte]
    · have h0 : ¬ ((x - 1) % 3 = 0) := by rw [hrem]; decide
      have h1 : ¬ ((x - 1) % 3 = 1) := by rw [hrem]; decide
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left ⟨hc1.1, hc1.2.1⟩]
      simp only [hgetD _ hc1.2.2, hwt, ↓reduceDIte]
    · have h0 : ¬ ((x - 1) % 3 = 0) := by rw [hrem]; decide
      have h1 : ¬ ((x - 1) % 3 = 1) := by rw [hrem]; decide
      obtain ⟨h2, h3⟩ := cc_not_hi2 hbm hs'_lt hc2.1
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
        ite_eq_left hc2.1]
      simp only [hgetD _ hc2.2, hwt, ↓reduceDIte]
  · have hxin' : ¬ (x ≤ blockX (b + 1) ∧ blockX b < x) := fun h => hxin h.1
    simp only [hxin', ↓reduceDIte]
    simp only [hxin, ↓reduceIte] at hspec
    rw [ite_eq_right (cc_not_out_tm1 hbm hspec.1), ite_eq_left hspec.1]
    simp only [hgetD _ hspec.2, hwt, ↓reduceDIte]

private lemma wireBlockOdd_cond {t c b s xb3 xb_next endX : ℕ} (ht : 5 ≤ t)
    (hb1 : 1 ≤ b) (hbm : b < t - 3) (hs : s < b)
    (hxbn_eq : xb_next = 3 * xb3 + 3 * b) (hxbn_le : xb_next ≤ 3 * c)
    (hendX_le : endX ≤ 3 * c - 1) (h3k2_le : 3 * (xb3 + s) + 2 ≤ endX)
    (p : ℕ × ℕ) (hp : p ∈
      hSeg (1 + (b - 1 - s)) (3 * xb3 + 1) (3 * (xb3 + s) + 1) ++
      vSeg (3 * (xb3 + s) + 1) (1 + (b - 1 - s)) (t - 1) ++
      vSeg (3 * (xb3 + s) + 2) t (2 * t - 2 - s) ++
      hSeg (2 * t - 2 - s) (3 * (xb3 + s) + 2) endX) :
    let r := b - 1 - s
    (p.1 < 2 * t ∧ p.2 < 3 * c + 1) ∧
    (1 ≤ p.1 ∧ p.1 ≤ 2 * t - 2 ∧ 3 * xb3 < p.2 ∧ p.2 ≤ endX) ∧
    (if p.2 ≤ xb_next then
      let k' := (p.2 - 1) / 3
      let rem := (p.2 - 1) % 3
      let s' := k' - xb3
      let r' := b - 1 - s'
      (rem = 0 ∧ ((1 ≤ p.1 ∧ p.1 ≤ r' ∧ p.1 - 1 = r) ∨
                  (1 + r' ≤ p.1 ∧ p.1 ≤ t - 1 ∧ r' = r) ∨
                  (t + 1 ≤ p.1 ∧ s' ≠ 0 ∧ 2 * t - 1 - s' ≤ p.1 ∧ b - 1 - (2 * t - 2 - p.1) = r))) ∨
      (rem = 1 ∧ ((1 ≤ p.1 ∧ p.1 ≤ r' ∧ p.1 - 1 = r) ∨
                  (t ≤ p.1 ∧ p.1 ≤ 2 * t - 2 - s' ∧ r' = r) ∨
                  (2 * t - 1 - s' ≤ p.1 ∧ b - 1 - (2 * t - 2 - p.1) = r))) ∨
      (rem = 2 ∧ ((1 ≤ p.1 ∧ p.1 ≤ r' ∧ p.1 - 1 = r) ∨
                  (2 * t - 2 - s' ≤ p.1 ∧ b - 1 - (2 * t - 2 - p.1) = r)))
    else
      2 * t - 1 - b ≤ p.1 ∧ b - 1 - (2 * t - 2 - p.1) = r) := by
  dsimp only
  simp only [List.mem_append] at hp
  rcases hp with ((h1 | h2) | h3) | h4
  · rw [mem_hSeg_iff (by omega)] at h1
    rcases h1 with ⟨hy, hx1, hx2⟩
    have hxin : p.2 ≤ xb_next := by omega
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    rw [ite_eq_left hxin]
    have hdiv : 3 * ((p.2 - 1) / 3) + (p.2 - 1) % 3 = p.2 - 1 ∧ (p.2 - 1) % 3 < 3 :=
      ⟨Nat.div_add_mod (p.2 - 1) 3, Nat.mod_lt _ (by omega)⟩
    generalize (p.2 - 1) / 3 = k' at hdiv ⊢
    generalize (p.2 - 1) % 3 = rem at hdiv ⊢
    rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 by omega) with rfl | rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      by_cases heqx : p.2 = 3 * (xb3 + s) + 1
      · right; left; exact ⟨by omega, by omega, by omega⟩
      · left; exact ⟨by omega, by omega, by omega⟩
    · right; left; exact ⟨rfl, Or.inl ⟨by omega, by omega, by omega⟩⟩
    · right; right; exact ⟨rfl, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · rw [mem_vSeg_iff (by omega)] at h2
    rcases h2 with ⟨hy1, hy2, hx⟩
    have hxin : p.2 ≤ xb_next := by omega
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    rw [ite_eq_left hxin, hx]
    have hd : (3 * (xb3 + s) + 1 - 1) / 3 = xb3 + s := by omega
    have hm : (3 * (xb3 + s) + 1 - 1) % 3 = 0 := by omega
    rw [hd, hm]
    exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
  · rw [mem_vSeg_iff (by omega)] at h3
    rcases h3 with ⟨hy1, hy2, hx⟩
    have hxin : p.2 ≤ xb_next := by omega
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    rw [ite_eq_left hxin, hx]
    have hd : (3 * (xb3 + s) + 2 - 1) / 3 = xb3 + s := by omega
    have hm : (3 * (xb3 + s) + 2 - 1) % 3 = 1 := by omega
    rw [hd, hm]
    exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩)
  · rw [mem_hSeg_iff h3k2_le] at h4
    rcases h4 with ⟨hy, hx1, hx2⟩
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    by_cases hxin : p.2 ≤ xb_next
    · rw [ite_eq_left hxin]
      have hdiv : 3 * ((p.2 - 1) / 3) + (p.2 - 1) % 3 = p.2 - 1 ∧ (p.2 - 1) % 3 < 3 :=
        ⟨Nat.div_add_mod (p.2 - 1) 3, Nat.mod_lt _ (by omega)⟩
      generalize (p.2 - 1) / 3 = k' at hdiv ⊢
      generalize (p.2 - 1) % 3 = rem at hdiv ⊢
      rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 by omega) with rfl | rfl | rfl
      · left; exact ⟨rfl, Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)⟩
      · right; left; refine ⟨rfl, ?_⟩
        by_cases heqx : p.2 = 3 * (xb3 + s) + 2
        · right; left; exact ⟨by omega, by omega, by omega⟩
        · right; right; exact ⟨by omega, by omega⟩
      · right; right; exact ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
    · rw [ite_eq_right hxin]
      exact ⟨by omega, by omega⟩

/-- Helper: every coordinate in `wireBlockOdd t b s endX` has `crossedOwner = some w` (for odd `b`),
and its vertical reflection has `crossedOwner = some w` (for even `b`). -/
private lemma wireBlockOdd_owner {t c b s : ℕ} (ht : 5 ≤ t)
    (hc : (t - 3) * (t - 3 - 1) / 2 ≤ c) (hb1 : 1 ≤ b) (hbm : b < t - 3) (hs : s < b)
    (p : ℕ × ℕ) (hp : p ∈ wireBlockOdd t b s (if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1))) :
    let w := (wireOrder b)[b - 1 - s]'(by rw [wireOrder_length]; omega)
    (p.1 < 2 * t ∧ p.2 < 3 * c + 1) ∧
    (b % 2 = 1 → crossedOwner t c p.1 p.2 = some ⟨w, by have := wireOrder_getElem_lt (b := b) (r := b - 1 - s) (by omega); omega⟩) ∧
    (b % 2 = 0 → crossedOwner t c (2 * t - 1 - p.1) p.2 = some ⟨w, by have := wireOrder_getElem_lt (b := b) (r := b - 1 - s) (by omega); omega⟩) := by
  obtain ⟨hxb_div, hxbn_eq, hxbn_le, hendX_le, hlast_eq⟩ := blockX_bounds hc hb1 hbm
  have h3k2_le : 3 * (blockX b / 3 + s) + 2 ≤ if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1) := by
    split_ifs with h
    · have := hlast_eq h; omega
    · omega
  have hp' : p ∈
      hSeg (1 + (b - 1 - s)) (3 * (blockX b / 3) + 1) (3 * (blockX b / 3 + s) + 1) ++
      vSeg (3 * (blockX b / 3 + s) + 1) (1 + (b - 1 - s)) (t - 1) ++
      vSeg (3 * (blockX b / 3 + s) + 2) t (2 * t - 2 - s) ++
      hSeg (2 * t - 2 - s) (3 * (blockX b / 3 + s) + 2) (if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1)) := by
    simpa only [wireBlockOdd, hxb_div] using hp
  have h4 := wireBlockOdd_cond ht hb1 hbm hs (by omega) hxbn_le hendX_le h3k2_le p hp'
  rw [hxb_div] at h4
  refine ⟨h4.1, ?_, ?_⟩
  · intro hodd
    have := wireBlockOdd_eval ht hc hb1 hbm (by omega) rfl hxb_div hxbn_eq hendX_le
      p.1 p.2 h4.2.1.1 h4.2.1.2.1 h4.2.1.2.2.1 h4.2.1.2.2.2 (Or.inl hodd) h4.2.2
    simpa [hodd] using this
  · intro heven
    have := wireBlockOdd_eval ht hc hb1 hbm (by omega) rfl hxb_div hxbn_eq hendX_le
      p.1 p.2 h4.2.1.1 h4.2.1.2.1 h4.2.1.2.2.1 h4.2.1.2.2.2 (Or.inr heven) h4.2.2
    simpa [heven] using this

private lemma newWireOdd_eval {t c b : ℕ} (ht : 5 ≤ t)
    (hc : (t - 3) * (t - 3 - 1) / 2 ≤ c) (hb1 : 1 ≤ b) (hbm : b < t - 3)
    (hxb_div : 3 * (blockX b / 3) = blockX b)
    (hxbn_eq : blockX (b + 1) = blockX b + 3 * b)
    (hendX_le : (if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1)) ≤ 3 * c - 1)
    (y x : ℕ) (hy1 : 1 ≤ y) (hy2 : y ≤ 2 * t - 2) (hxl : blockX b < x)
    (hxr : x ≤ if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1))
    (hbpar : b % 2 = 1 ∨ b % 2 = 0)
    (hspec :
      if x ≤ blockX (b + 1) then
        let k' := (x - 1) / 3
        let rem := (x - 1) % 3
        let s' := k' - blockX b / 3
        let r' := b - 1 - s'
        (rem = 0 ∧ y = t) ∨
        (rem = 1 ∧ y = t - 1) ∨
        (rem = 2 ∧ ((y = t - 1 ∨ (y = t ∧ (s' + 1 < b ∨ b + 1 < t - 3))) ∨
                    (s' + 1 = b ∧ b + 1 < t - 3 ∧ t + 1 ≤ y ∧ y ≤ 2 * t - 2 - b) ∨
                    (b + 1 = t - 3 ∧ x = (if t = 5 then 3 else 3 * ((t - 3) * (t - 3 - 1) / 2 - 1)) ∧
                      2 ≤ y ∧ y ≤ t + 2 ∧ r' < y ∧ y < 2 * t - 2 - s')))
      else
        y = t - 1) :
    let y_act := if b % 2 = 1 then y else 2 * t - 1 - y
    crossedOwner t c y_act x = some ⟨b, by omega⟩ := by
  dsimp only
  obtain ⟨hy_act_lt, hy_act_ne0, hy_act_neH, hy'_eq⟩ := cc_y_act_bounds ht hy1 hy2 hbpar
  have hx_lt : x < 3 * c + 1 := by omega
  have hx_ne0 : x ≠ 0 := by omega
  have hx_neW : x ≠ 3 * c + 1 - 1 := by omega
  have hcb : colBlock (t - 3) x = b := colBlock_spec (by omega) hb1 hbm hxl hxr
  unfold crossedOwner; dsimp only
  rw [dite_eq_left ⟨ht, hc, hy_act_lt, hx_lt⟩, ite_eq_right hy_act_ne0, ite_eq_right hy_act_neH,
    ite_eq_right hx_ne0, ite_eq_right hx_neW]
  simp only [hcb, hbm, ↓reduceDIte, hy'_eq]
  by_cases hxin : x ≤ blockX (b + 1)
  · rw [dite_eq_left ⟨hxin, hxl⟩]
    rw [ite_eq_left hxin] at hspec
    rcases hspec with ⟨hrem, hy⟩ | ⟨hrem, hy⟩ | ⟨hrem, hc1 | hc2 | hc3⟩
    · obtain ⟨h1, h2⟩ := cc_not_le_of_eq_t (s' := (x - 1) / 3 - blockX b / 3) hbm hy
      rw [ite_eq_left hrem, ite_eq_right h1, ite_eq_right h2, ite_eq_left hy]
    · have h0 : ¬ ((x - 1) % 3 = 0) := by rw [hrem]; decide
      rw [ite_eq_right h0, ite_eq_left hrem,
        ite_eq_right (cc_not_le_of_eq_tm1 (s' := (x - 1) / 3 - blockX b / 3) hbm hy), ite_eq_left hy]
    · have h0 : ¬ ((x - 1) % 3 = 0) := by rw [hrem]; decide
      have h1 : ¬ ((x - 1) % 3 = 1) := by rw [hrem]; decide
      rw [ite_eq_right h0, ite_eq_right h1,
        ite_eq_right (cc_not_le_of_mid_or hbm hc1), ite_eq_left hc1]
    · have h0 : ¬ ((x - 1) % 3 = 0) := by rw [hrem]; decide
      have h1 : ¬ ((x - 1) % 3 = 1) := by rw [hrem]; decide
      obtain ⟨h2, h3, h4⟩ := cc_not_drop_prev hbm hc2.1 hc2.2.2.1 hc2.2.2.2
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hc2]
    · have h0 : ¬ ((x - 1) % 3 = 0) := by rw [hrem]; decide
      have h1 : ¬ ((x - 1) % 3 = 1) := by rw [hrem]; decide
      obtain ⟨h2, h3, h4⟩ := cc_not_pillar_prev hc3.1 hc3.2.2.2.2.1 hc3.2.2.2.2.2
      by_cases hmid : y = t - 1 ∨ (y = t ∧ ((x - 1) / 3 - blockX b / 3 + 1 < b ∨ b + 1 < t - 3))
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left hmid]
      · have h5 : b + 1 = t - 3 ∧ x = (if t = 5 then 3 else 3 * ((t - 3) * (t - 3 - 1) / 2 - 1)) ∧ 2 ≤ y ∧ y ≤ t + 2 :=
          ⟨hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2.1⟩
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right hmid,
          ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
  · have hxin' : ¬ (x ≤ blockX (b + 1) ∧ blockX b < x) := fun h => hxin h.1
    simp only [hxin', ↓reduceDIte]
    simp only [hxin, ↓reduceIte] at hspec
    simp only [hspec, ↓reduceIte]

/-- Helper: every coordinate in `newWireOdd t c b` has `crossedOwner = some b` (for odd `b`),
and its vertical reflection has `crossedOwner = some b` (for even `b`). -/
private lemma newWireOdd_owner {t c b : ℕ} (ht : 5 ≤ t)
    (hc : (t - 3) * (t - 3 - 1) / 2 ≤ c) (hb1 : 1 ≤ b) (hbm : b < t - 3)
    (p : ℕ × ℕ) (hp : p ∈ newWireOdd t c b) :
    (p.1 < 2 * t ∧ p.2 < 3 * c + 1) ∧
    (b % 2 = 1 → crossedOwner t c p.1 p.2 = some ⟨b, by omega⟩) ∧
    (b % 2 = 0 → crossedOwner t c (2 * t - 1 - p.1) p.2 = some ⟨b, by omega⟩) := by
  obtain ⟨hxb_div, hxbn_eq, hxbn_le, hendX_le, hlast_eq⟩ := blockX_bounds hc hb1 hbm
  obtain ⟨_, hc0_t5, hc0_t6, _, _⟩ := c0_bounds ht hc
  have hcond_p : (1 ≤ p.1 ∧ p.1 ≤ 2 * t - 2 ∧ blockX b < p.2 ∧
      p.2 ≤ (if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1))) ∧
      (if p.2 ≤ blockX (b + 1) then
        let k' := (p.2 - 1) / 3
        let rem := (p.2 - 1) % 3
        let s' := k' - blockX b / 3
        let r' := b - 1 - s'
        (rem = 0 ∧ p.1 = t) ∨
        (rem = 1 ∧ p.1 = t - 1) ∨
        (rem = 2 ∧ ((p.1 = t - 1 ∨ (p.1 = t ∧ (s' + 1 < b ∨ b + 1 < t - 3))) ∨
                    (s' + 1 = b ∧ b + 1 < t - 3 ∧ t + 1 ≤ p.1 ∧ p.1 ≤ 2 * t - 2 - b) ∨
                    (b + 1 = t - 3 ∧ p.2 = (if t = 5 then 3 else 3 * ((t - 3) * (t - 3 - 1) / 2 - 1)) ∧
                      2 ≤ p.1 ∧ p.1 ≤ t + 2 ∧ r' < p.1 ∧ p.1 < 2 * t - 2 - s')))
      else
        p.1 = t - 1) := by
    unfold newWireOdd at hp; dsimp only at hp
    have hxb_eq : blockX b = 3 * (blockX b / 3) := hxb_div.symm
    generalize blockX b / 3 = xb3 at hxb_div hxb_eq hxbn_eq hp ⊢
    generalize hc0_gen : (t - 3) * (t - 3 - 1) / 2 = c₀ at hc hlast_eq hc0_t5 hc0_t6 hp ⊢
    clear hc0_gen
    rw [hxb_eq] at hxbn_eq ⊢
    generalize blockX (b + 1) = xb_next at hxbn_eq hxbn_le hendX_le hlast_eq hp ⊢
    have hweave : ∀ q ∈ (List.range b).flatMap (fun s =>
        let k := xb3 + s
        if s + 1 < b ∨ b + 1 < t - 3 then
          [(t, 3 * k + 1), (t - 1, 3 * k + 2), (t - 1, 3 * k + 3), (t, 3 * k + 3)]
        else
          [(t, 3 * k + 1), (t - 1, 3 * k + 2)]),
        (1 ≤ q.1 ∧ q.1 ≤ 2 * t - 2 ∧ 3 * xb3 < q.2 ∧ q.2 ≤ (if b + 1 = t - 3 then 3 * c - 1 else xb_next)) ∧
        (q.2 ≤ xb_next ∧
         ((q.2 - 1) % 3 = 0 ∧ q.1 = t ∨
          (q.2 - 1) % 3 = 1 ∧ q.1 = t - 1 ∨
          (q.2 - 1) % 3 = 2 ∧ ((q.1 = t - 1 ∨ q.1 = t) ∧ ((q.2 - 1) / 3 - xb3 + 1 < b ∨ b + 1 < t - 3)))) := by
      intro q hq
      rw [List.mem_flatMap] at hq
      rcases hq with ⟨s, hs, hq'⟩
      rw [List.mem_range] at hs
      split_ifs at hq' with hcase
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl
        · refine ⟨⟨by omega, by omega, by omega, by split_ifs <;> omega⟩, by omega, Or.inl ⟨by omega, rfl⟩⟩
        · refine ⟨⟨by omega, by omega, by omega, by split_ifs <;> omega⟩, by omega, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
        · refine ⟨⟨by omega, by omega, by omega, by split_ifs <;> omega⟩, by omega, Or.inr (Or.inr ⟨by omega, Or.inl rfl, by omega⟩)⟩
        · refine ⟨⟨by omega, by omega, by omega, by split_ifs <;> omega⟩, by omega, Or.inr (Or.inr ⟨by omega, Or.inr rfl, by omega⟩)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · refine ⟨⟨by omega, by omega, by omega, by split_ifs <;> omega⟩, by omega, Or.inl ⟨by omega, rfl⟩⟩
        · refine ⟨⟨by omega, by omega, by omega, by split_ifs <;> omega⟩, by omega, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
    by_cases hblt : b + 1 < t - 3
    · rw [ite_eq_left hblt] at hp
      rw [List.mem_append] at hp
      rcases hp with hw | hv
      · have h := hweave p hw
        refine ⟨h.1, ?_⟩; rw [ite_eq_left h.2.1]
        rcases h.2.2 with h1 | h2 | ⟨h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h3, Or.inl (by rcases h4.1 with h' | h'; exact Or.inl h'; exact Or.inr ⟨h', h4.2⟩)⟩)
      · rw [mem_vSeg_iff (by omega : t ≤ 2 * t - 2 - b)] at hv
        rcases hv with ⟨hy1, hy2, hx⟩
        have hnotm : b + 1 ≠ t - 3 := by omega
        refine ⟨⟨by omega, by omega, by omega, by rw [ite_eq_right hnotm]; omega⟩, ?_⟩
        rw [ite_eq_left (by omega)]
        by_cases hyt : p.1 = t
        · exact Or.inr (Or.inr ⟨by omega, Or.inl (Or.inr ⟨hyt, Or.inr hblt⟩)⟩)
        · exact Or.inr (Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, hblt, by omega, by omega⟩)⟩)
    · rw [ite_eq_right hblt] at hp
      have hbm_eq : b + 1 = t - 3 := by omega
      have hxbn_c0 : xb_next = 3 * c₀ := hlast_eq hbm_eq
      simp only [List.mem_append] at hp
      rcases hp with (hw | ht_mem) | hp_mem
      · have h := hweave p hw
        refine ⟨h.1, ?_⟩; rw [ite_eq_left h.2.1]
        rcases h.2.2 with h1 | h2 | ⟨h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h3, Or.inl (by rcases h4.1 with h' | h'; exact Or.inl h'; exact Or.inr ⟨h', h4.2⟩)⟩)
      · rw [mem_hSeg_iff (by omega : xb_next - 1 ≤ 3 * c + 1 - 2)] at ht_mem
        rcases ht_mem with ⟨hy, hx1, hx2⟩
        refine ⟨⟨by omega, by omega, by omega, by rw [ite_eq_left hbm_eq]; omega⟩, ?_⟩
        by_cases hxin : p.2 ≤ xb_next
        · rw [ite_eq_left hxin]
          rcases (show p.2 = xb_next - 1 ∨ p.2 = xb_next by omega) with h1 | h2
          · exact Or.inr (Or.inl ⟨by omega, hy⟩)
          · exact Or.inr (Or.inr ⟨by omega, Or.inl (Or.inl hy)⟩)
        · simp only [hxin, ↓reduceIte]; exact hy
      · by_cases htle : t ≤ 3 * c + 1
        · simp only [htle, ↓reduceIte] at hp_mem
          by_cases ht5 : t = 5
          · simp only [ht5, ↓reduceIte] at hp_mem
            rw [mem_vSeg_iff (by omega : 2 ≤ 5 + 2)] at hp_mem
            rcases hp_mem with ⟨hy1, hy2, hx⟩
            have hc0_1 : c₀ = 1 := hc0_t5 ht5
            have hxin : p.2 ≤ xb_next := by omega
            refine ⟨⟨by omega, by omega, by omega, by simp only [hbm_eq, ↓reduceIte]; omega⟩, ?_⟩
            simp only [hxin, ↓reduceIte]
            refine Or.inr (Or.inr ⟨by omega, Or.inr (Or.inr ⟨hbm_eq, by simp [ht5, hx], hy1, by omega, ?_, ?_⟩)⟩)
            · rw [hx]; have : (3 - 1) / 3 = 0 := rfl; rw [this]; omega
            · rw [hx]; have : (3 - 1) / 3 = 0 := rfl; rw [this]; omega
          · simp only [ht5, ↓reduceIte] at hp_mem
            rw [mem_vSeg_iff (by omega : 2 ≤ t + 2)] at hp_mem
            rcases hp_mem with ⟨hy1, hy2, hx⟩
            have hc0_ge : 3 ≤ c₀ := hc0_t6 (by omega)
            have hxin : p.2 ≤ xb_next := by omega
            refine ⟨⟨by omega, by omega, by omega, by simp only [hbm_eq, ↓reduceIte]; omega⟩, ?_⟩
            simp only [hxin, ↓reduceIte]
            refine Or.inr (Or.inr ⟨by omega, Or.inr (Or.inr ⟨hbm_eq, by simp [ht5, hx], hy1, hy2, ?_, ?_⟩)⟩)
            · rw [hx]; have : (3 * (c₀ - 1) - 1) / 3 - xb3 = b - 2 := by omega
              rw [this]; omega
            · rw [hx]; have : (3 * (c₀ - 1) - 1) / 3 - xb3 = b - 2 := by omega
              rw [this]; omega
        · simp only [htle, ↓reduceIte] at hp_mem; simp at hp_mem
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
  · intro hodd
    have := newWireOdd_eval ht hc hb1 hbm hxb_div hxbn_eq hendX_le
      p.1 p.2 hcond_p.1.1 hcond_p.1.2.1 hcond_p.1.2.2.1 hcond_p.1.2.2.2 (Or.inl hodd) hcond_p.2
    simpa [hodd] using this
  · intro heven
    have := newWireOdd_eval ht hc hb1 hbm hxb_div hxbn_eq hendX_le
      p.1 p.2 hcond_p.1.1 hcond_p.1.2.1 hcond_p.1.2.2.1 hcond_p.1.2.2.2 (Or.inr heven) hcond_p.2
    simpa [heven] using this

/-- Every coordinate in `crossedBranchCoords t c i` lies in `[0, 2t) × [0, 3c + 1)` and has
`crossedOwner t c p.1 p.2 = some i`. -/
private lemma crossedBranchCoords_owner {t c : ℕ} (ht : 5 ≤ t)
    (hc : (t - 3) * (t - 3 - 1) / 2 ≤ c) (i : Fin t) (p : ℕ × ℕ)
    (hp : p ∈ crossedBranchCoords t c i) :
    (p.1 < 2 * t ∧ p.2 < 3 * c + 1) ∧ crossedOwner t c p.1 p.2 = some i := by
  obtain ⟨_, _, _, hc_pos, hbm_c⟩ := c0_bounds ht hc
  set m := t - 3 with hm_def
  set W := 3 * c + 1 with hW_def
  set H := 2 * t with hH_def
  unfold crossedBranchCoords at hp
  dsimp only at hp
  by_cases hi_lt : i.1 < t - 3
  · rw [dite_eq_left hi_lt] at hp
    rw [List.mem_append] at hp
    rcases hp with hbirth | hblk
    · by_cases hi0 : i.1 = 0
      · simp [hi0] at hbirth
      · simp only [hi0, ↓reduceIte] at hbirth
        by_cases hodd : i.1 % 2 = 1
        · simp only [hodd, ↓reduceIte] at hbirth
          have h := newWireOdd_owner ht hc (by omega) hi_lt p hbirth
          exact ⟨h.1, by simpa [Fin.ext_iff] using h.2.1 hodd⟩
        · have heven : i.1 % 2 = 0 := by omega
          simp only [hodd, ↓reduceIte, flipCoords, List.mem_map] at hbirth
          rcases hbirth with ⟨q, hq, rfl⟩
          have h := newWireOdd_owner ht hc (by omega) hi_lt q hq
          exact ⟨⟨by omega, h.1.2⟩, by simpa [Fin.ext_iff] using h.2.2 heven⟩
    · rw [List.mem_flatMap] at hblk
      rcases hblk with ⟨d, hd, hseg⟩
      rw [List.mem_range] at hd
      set b := i.1 + 1 + d
      have hb1 : 1 ≤ b := by omega
      have hbm : b < t - 3 := by omega
      have hi_mem : i.1 ∈ wireOrder b := mem_wireOrder_iff.mpr (by omega)
      set r := (wireOrder b).idxOf i.1
      have hr_lt : r < b := by
        have := List.idxOf_lt_length_of_mem hi_mem
        rw [wireOrder_length] at this; exact this
      set s := b - 1 - r
      have hs_lt : s < b := by omega
      have hrb : b - 1 - s = r := by omega
      have hget_i : (wireOrder b)[b - 1 - s]'(by rw [wireOrder_length]; omega) = i.1 := by
        have h1 := List.getElem_idxOf (x := i.1) (xs := wireOrder b) (by rw [wireOrder_length]; omega)
        simp [hrb, r]
      by_cases hodd : b % 2 = 1
      · simp only [hodd, ↓reduceIte] at hseg
        have h := wireBlockOdd_owner ht hc hb1 hbm hs_lt p hseg
        refine ⟨h.1, ?_⟩
        have h2 := h.2.1 hodd
        rw [h2]; congr 1; exact Fin.ext hget_i
      · have heven : b % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte, flipCoords, List.mem_map] at hseg
        rcases hseg with ⟨q, hq, rfl⟩
        have h := wireBlockOdd_owner ht hc hb1 hbm hs_lt q hq
        refine ⟨⟨by omega, h.1.2⟩, ?_⟩
        have h2 := h.2.2 heven
        rw [h2]; congr 1; exact Fin.ext hget_i
  · rw [dite_eq_right hi_lt] at hp
    -- Helper for fingers at `x = blockX b + 1` (`1 ≤ b < m`) and final finger at `x = W - 2`.
    have hfinger_owner : ∀ (b y : ℕ), 1 ≤ b → b < m → 1 ≤ y → y ≤ H - 2 →
        let x := blockX b + 1
        let y' := if b % 2 = 1 then y else H - 1 - y
        t + 1 ≤ y' →
        crossedOwner t c y x = some (if b % 2 = 1 then ⟨m + 1, by omega⟩ else ⟨m, by omega⟩) := by
      intro b y hb1 hbm hy1 hy2
      dsimp only
      intro hy'ge
      have hxb_div : 3 * (blockX b / 3) = blockX b := by unfold blockX; omega
      have hxbn_eq : blockX (b + 1) = blockX b + 3 * b := blockX_succ b
      have hxbn_le : blockX (b + 1) ≤ 3 * c := le_trans (blockX_mono (by omega)) hbm_c
      have hx_lt : blockX b + 1 < W := by omega
      have hx_le : blockX b + 1 ≤ (if b + 1 = m then 3 * c - 1 else blockX (b + 1)) := by
        split_ifs <;> omega
      have hcb : colBlock (t - 3) (blockX b + 1) = b :=
        colBlock_spec (by omega) hb1 hbm (by omega) hx_le
      unfold crossedOwner
      dsimp only
      rw [dite_eq_left ⟨ht, hc, by omega, hx_lt⟩, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      have hbm' : b < t - 3 := hbm
      simp only [hcb, hbm', ↓reduceDIte]
      rw [dite_eq_left ⟨by omega, by omega⟩]
      have hrem : (blockX b + 1 - 1) % 3 = 0 := by omega
      have hs0 : (blockX b + 1 - 1) / 3 - blockX b / 3 = 0 := by omega
      by_cases hbpar : b % 2 = 1
      · simp only [hbpar, ↓reduceIte] at hy'ge ⊢
        rw [ite_eq_left hrem, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hs0]
      · simp only [hbpar, ↓reduceIte, H] at hy'ge ⊢
        rw [ite_eq_left hrem, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hs0]
    have hfin_owner : ∀ (y : ℕ), 1 ≤ y → y ≤ H - 2 →
        let b := m - 1
        let y' := if b % 2 = 1 then y else H - 1 - y
        y' ≤ t - 2 →
        crossedOwner t c y (W - 2) =
          some (if b % 2 = 1 then ⟨m, by omega⟩ else ⟨m + 1, by omega⟩) := by
      intro y hy1 hy2
      dsimp only
      intro hy'le
      set b := m - 1 with hb_def
      have hb1 : 1 ≤ b := by omega
      have hbm : b < m := by omega
      have hbm_eq : b + 1 = m := by omega
      have hxbn_le : blockX (b + 1) ≤ 3 * c := by rw [hbm_eq]; exact hbm_c
      have hxb_lt : blockX b < W - 2 := by
        have h1 := blockX_succ b; omega
      have hcb : colBlock (t - 3) (W - 2) = b :=
        colBlock_spec (c := c) (by omega) hb1 hbm hxb_lt (by simp only [show b + 1 = t - 3 by omega, ↓reduceIte]; omega)
      unfold crossedOwner
      dsimp only
      rw [dite_eq_left ⟨ht, hc, by omega, by omega⟩, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      have hbm' : b < t - 3 := hbm
      simp only [hcb, hbm', ↓reduceDIte]
      by_cases hxin : W - 2 ≤ blockX (b + 1)
      · rw [dite_eq_left ⟨hxin, hxb_lt⟩]
        have hxb_div : 3 * (blockX b / 3) = blockX b := by unfold blockX; omega
        have hxbn_eq : blockX (b + 1) = blockX b + 3 * b := blockX_succ b
        have hxbn_3c : blockX (b + 1) = 3 * c := by omega
        have hrem1 : (W - 2 - 1) % 3 = 1 := by omega
        have hs_eq : (W - 2 - 1) / 3 - blockX b / 3 = b - 1 := by omega
        by_cases hbpar : b % 2 = 1
        · simp only [hbpar, ↓reduceIte] at hy'le ⊢
          rw [ite_eq_right (by omega), ite_eq_left hrem1, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hbm_eq, rfl, hy'le⟩]
        · simp only [hbpar, ↓reduceIte, H] at hy'le ⊢
          rw [ite_eq_right (by omega), ite_eq_left hrem1, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hbm_eq, rfl, hy'le⟩]
      · rw [dite_eq_right (fun h => hxin h.1)]
        by_cases hbpar : b % 2 = 1
        · simp only [hbpar, ↓reduceIte] at hy'le ⊢
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, hy'le⟩]
        · simp only [hbpar, ↓reduceIte, H] at hy'le ⊢
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, hy'le⟩]
    by_cases him : i.1 = t - 3
    · rw [ite_eq_left him] at hp
      have hi_eq : i = ⟨m, by omega⟩ := Fin.ext him
      rw [hi_eq]
      simp only [List.mem_append] at hp
      rcases hp with ((hrow | hcol) | hfing) | hfin
      · rw [mem_hSeg_iff (by omega)] at hrow
        rcases hrow with ⟨hy0, _, hx2⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold crossedOwner; dsimp only
        rw [dite_eq_left ⟨ht, hc, by omega, by omega⟩, ite_eq_left hy0]
      · rw [mem_vSeg_iff (by omega)] at hcol
        rcases hcol with ⟨hy1, hy2, hx0⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold crossedOwner; dsimp only
        rw [dite_eq_left ⟨ht, hc, by omega, by omega⟩, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hx0]
      · rw [List.mem_flatMap] at hfing
        rcases hfing with ⟨b, hb, hp'⟩
        rw [List.mem_range] at hb
        by_cases hcond : 2 ≤ b ∧ b % 2 = 0
        · simp only [hcond, and_self, ↓reduceIte] at hp'
          rw [mem_vSeg_iff (by omega)] at hp'
          rcases hp' with ⟨hy1, hy2, hx⟩
          have hxbn_le : blockX (b + 1) ≤ 3 * c := le_trans (blockX_mono (by omega)) hbm_c
          have := blockX_succ b
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [hx]
          have hf := hfinger_owner b p.1 (by omega) hb hy1 (by omega) (by simp [hcond.2]; omega)
          simpa [hcond.2] using hf
        · simp [hcond] at hp'
      · by_cases hodd : (t - 3 - 1) % 2 = 1
        · simp only [hodd, ↓reduceIte] at hfin
          rw [mem_vSeg_iff (by omega)] at hfin
          rcases hfin with ⟨hy1, hy2, hx⟩
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [hx]
          have hf := hfin_owner p.1 hy1 (by omega) (by simp [m, hodd]; omega)
          simpa [m, W, hodd] using hf
        · simp [hodd] at hfin
    · rw [ite_eq_right him] at hp
      by_cases him1 : i.1 = t - 3 + 1
      · rw [ite_eq_left him1] at hp
        have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext him1
        rw [hi_eq]
        simp only [List.mem_append] at hp
        rcases hp with (hrow | hfing) | hfin
        · rw [mem_hSeg_iff (by omega)] at hrow
          rcases hrow with ⟨hyH, _, hx2⟩
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          unfold crossedOwner; dsimp only
          rw [dite_eq_left ⟨ht, hc, by omega, by omega⟩, ite_eq_right (by omega), ite_eq_left hyH]
        · rw [List.mem_flatMap] at hfing
          rcases hfing with ⟨b, hb, hp'⟩
          rw [List.mem_range] at hb
          by_cases hcond : 1 ≤ b ∧ b % 2 = 1
          · simp only [hcond, and_self, ↓reduceIte] at hp'
            rw [mem_vSeg_iff (by omega)] at hp'
            rcases hp' with ⟨hy1, hy2, hx⟩
            have hxbn_le : blockX (b + 1) ≤ 3 * c := le_trans (blockX_mono (by omega)) hbm_c
            have := blockX_succ b
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [hx]
            have hf := hfinger_owner b p.1 hcond.1 hb (by omega) hy2 (by simp [hcond.2]; omega)
            simpa [hcond.2] using hf
          · simp [hcond] at hp'
        · by_cases hev : (t - 3 - 1) % 2 = 0
          · simp only [hev, ↓reduceIte] at hfin
            rw [mem_vSeg_iff (by omega)] at hfin
            rcases hfin with ⟨hy1, hy2, hx⟩
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [hx]
            have hf := hfin_owner p.1 (by omega) hy2 (by simp [m, hev]; omega)
            simpa [m, W, hev] using hf
          · simp [hev] at hfin
      · rw [ite_eq_right him1] at hp
        have hi_eq : i = ⟨m + 2, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
        rw [hi_eq]
        rw [mem_vSeg_iff (by omega)] at hp
        rcases hp with ⟨hy1, hy2, hx⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        unfold crossedOwner; dsimp only
        rw [dite_eq_left ⟨ht, hc, by omega, by omega⟩, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left hx]

/-- Connectivity of `wireBlockOdd t b s endX`. -/
private lemma wireBlockOdd_connected {t c b s : ℕ} (ht : 5 ≤ t)
    (hc : (t - 3) * (t - 3 - 1) / 2 ≤ c) (hb1 : 1 ≤ b) (hbm : b < t - 3) (hs : s < b) :
    let endX := if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1)
    (crossedGrid c (2 * t)).IsConnectedSet
      {v | v ∈ (wireBlockOdd t b s endX).map (fun p => crossedGridVertex c p.1 p.2)} := by
  obtain ⟨hxb_div, hxbn_eq, hxbn_le, hendX_le, hlast_eq⟩ := blockX_bounds hc hb1 hbm
  have h3k2_le : 3 * (blockX b / 3 + s) + 2 ≤ if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1) := by
    split_ifs with h
    · have := hlast_eq h; omega
    · omega
  clear hc hlast_eq
  set xb := blockX b with hxb_def
  set endX := if b + 1 = t - 3 then 3 * c - 1 else blockX (b + 1) with hendX_def
  set r := b - 1 - s with hr_def
  set k := xb / 3 + s with hk_def
  have hc1 := isConnectedSet_hSeg (c := c) (t := t) (y := 1 + r) (x₁ := xb + 1) (x₂ := 3 * k + 1)
    (by omega) (by omega) (by omega)
  have hc2 := isConnectedSet_vSeg_nonseam (c := c) (t := t) (x := 3 * k + 1) (y₁ := 1 + r)
    (y₂ := t - 1) (by omega) (by omega) (by omega) (Or.inl (by omega))
  have hc3 := isConnectedSet_vSeg_nonseam (c := c) (t := t) (x := 3 * k + 2) (y₁ := t)
    (y₂ := 2 * t - 2 - s) (by omega) (by omega) (by omega) (Or.inr le_rfl)
  have hc4 := isConnectedSet_hSeg (c := c) (t := t) (y := 2 * t - 2 - s) (x₁ := 3 * k + 2)
    (x₂ := endX) (by omega) h3k2_le (by omega)
  -- `hc1` shares `(1 + r, 3k + 1)` with `hc2`; `hc2` connects to `hc3` via cross1; `hc3` shares `(2t - 2 - s, 3k + 2)` with `hc4`.
  have hc12 : (crossedGrid c (2 * t)).IsConnectedSet
      {v | v ∈ (hSeg (1 + r) (xb + 1) (3 * k + 1) ++ vSeg (3 * k + 1) (1 + r) (t - 1)).map
        (fun p => crossedGridVertex c p.1 p.2)} := by
    have heq : {v | v ∈ (hSeg (1 + r) (xb + 1) (3 * k + 1) ++ vSeg (3 * k + 1) (1 + r) (t - 1)).map
        (fun p => crossedGridVertex c p.1 p.2)} =
        {v | v ∈ (hSeg (1 + r) (xb + 1) (3 * k + 1)).map (fun p => crossedGridVertex c p.1 p.2)} ∪
        {v | v ∈ (vSeg (3 * k + 1) (1 + r) (t - 1)).map (fun p => crossedGridVertex c p.1 p.2)} := by
      ext v; simp [List.map_append]
    rw [heq]
    -- Shared vertex `(1 + r, 3k + 1)` gives reachability in the union directly!
    have hsh1 : crossedGridVertex c (1 + r) (3 * k + 1) ∈
        (hSeg (1 + r) (xb + 1) (3 * k + 1)).map (fun p => crossedGridVertex c p.1 p.2) :=
      List.mem_map_of_mem ((mem_hSeg_iff (p := (1 + r, 3 * k + 1)) (by omega)).mpr ⟨rfl, by omega, le_rfl⟩)
    have hsh2 : crossedGridVertex c (1 + r + 1) (3 * k + 1) ∈
        (vSeg (3 * k + 1) (1 + r) (t - 1)).map (fun p => crossedGridVertex c p.1 p.2) :=
      List.mem_map_of_mem ((mem_vSeg_iff (p := (1 + r + 1, 3 * k + 1)) (by omega)).mpr ⟨by omega, by omega, rfl⟩)
    exact isConnectedSet_union_of_adj hc1 hc2 hsh1 hsh2
      (crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega))
  have hp_c12 : (t - 1, 3 * k + 1) ∈ hSeg (1 + r) (xb + 1) (3 * k + 1) ++ vSeg (3 * k + 1) (1 + r) (t - 1) :=
    List.mem_append_right _ ((mem_vSeg_iff (p := (t - 1, 3 * k + 1)) (by omega)).mpr ⟨by omega, le_rfl, rfl⟩)
  have hq_c3 : (t, 3 * k + 2) ∈ vSeg (3 * k + 2) t (2 * t - 2 - s) :=
    (mem_vSeg_iff (p := (t, 3 * k + 2)) (by omega)).mpr ⟨le_rfl, by omega, rfl⟩
  have hc123 := isConnectedSet_map_append hc12 hc3 hp_c12 hq_c3
    (crossedGrid_adj_cross1 (by omega) (by omega))
  -- For `hc123` to `hc4`: `(2t - 3 - s, 3k + 2)` in `hc3`
  -- is vertically adjacent to `(2t - 2 - s, 3k + 2)` in `hc4` (since `t < 2t - 2 - s`)!
  have hp_c123 : (2 * t - 3 - s, 3 * k + 2) ∈
      (hSeg (1 + r) (xb + 1) (3 * k + 1) ++ vSeg (3 * k + 1) (1 + r) (t - 1)) ++
      vSeg (3 * k + 2) t (2 * t - 2 - s) :=
    List.mem_append_right _ ((mem_vSeg_iff (p := (2 * t - 3 - s, 3 * k + 2)) (by omega)).mpr ⟨by omega, by omega, rfl⟩)
  have hq_c4 : (2 * t - 2 - s, 3 * k + 2) ∈ hSeg (2 * t - 2 - s) (3 * k + 2) endX :=
    (mem_hSeg_iff (p := (2 * t - 2 - s, 3 * k + 2)) h3k2_le).mpr ⟨rfl, le_rfl, h3k2_le⟩
  exact isConnectedSet_map_append hc123 hc4 hp_c123 hq_c4
    (by
      have hsub : 2 * t - 2 - s = (2 * t - 3 - s) + 1 := by omega
      rw [hsub]
      exact crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega))

/-- Connectivity of `newWireOdd t c b`. -/
private lemma newWireOdd_connected {t c b : ℕ} (ht : 5 ≤ t)
    (hc : (t - 3) * (t - 3 - 1) / 2 ≤ c) (hb1 : 1 ≤ b) (hbm : b < t - 3) :
    (crossedGrid c (2 * t)).IsConnectedSet
      {v | v ∈ (newWireOdd t c b).map (fun p => crossedGridVertex c p.1 p.2)} := by
  obtain ⟨hxb_div, hxbn_eq, hxbn_le, _, hlast_eq⟩ := blockX_bounds hc hb1 hbm
  obtain ⟨hc0_pos, hc0_t5, hc0_t6, hc_pos, _⟩ := c0_bounds ht hc
  set m := t - 3 with hm_def
  set W := 3 * c + 1 with hW_def
  set xb := blockX b with hxb_def
  set xb_next := blockX (b + 1) with hxbn_def
  unfold newWireOdd
  dsimp only
  generalize hc0_gen : (t - 3) * (t - 3 - 1) / 2 = c₀ at hc hlast_eq hc0_pos hc0_t5 hc0_t6 ⊢
  clear hc0_gen
  -- First prove the weave is connected by induction on prefix `n` (`1 ≤ n ≤ b`).
  let stepList : ℕ → List (ℕ × ℕ) := fun s =>
    let k := xb / 3 + s
    if s + 1 < b ∨ b + 1 < m then
      [(t, 3 * k + 1), (t - 1, 3 * k + 2), (t - 1, 3 * k + 3), (t, 3 * k + 3)]
    else
      [(t, 3 * k + 1), (t - 1, 3 * k + 2)]
  have hstep_conn : ∀ s < b, (crossedGrid c (2 * t)).IsConnectedSet
      {v | v ∈ (stepList s).map (fun p => crossedGridVertex c p.1 p.2)} := by
    intro s hs
    apply IsCrossedPath.isConnectedSet
    dsimp only [stepList]
    set k := xb / 3 + s with hk_def
    split_ifs with hcond
    · refine ⟨by simp, ?_, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        match i with
        | 0 =>
          dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact (crossedGrid_adj_cross2 (by omega) (by omega)).symm
        | 1 =>
          dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact crossedGrid_adj_horiz (by omega) (by omega)
        | 2 =>
          have heq : 3 * k + 3 = 3 * (k + 1) := by omega
          simpa only [List.getElem_cons_succ, List.getElem_cons_zero, heq] using
            crossedGrid_adj_seam_bridge (c := c) (t := t) (k := k + 1) (by omega) (by omega)
        | i + 3 => omega
    · refine ⟨by simp, ?_, ?_⟩
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact ⟨by omega, by omega⟩
      · intro i hi
        simp only [List.length_cons, List.length_nil] at hi
        match i with
        | 0 => exact (crossedGrid_adj_cross2 (by omega) (by omega)).symm
        | i + 1 => omega
  have hweave_pref : ∀ n : ℕ, 1 ≤ n → n ≤ b →
      (crossedGrid c (2 * t)).IsConnectedSet
        {v | v ∈ ((List.range n).flatMap stepList).map (fun p => crossedGridVertex c p.1 p.2)} := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _ hnb
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hn0 : n = 0
      · subst hn0; simpa using hstep_conn 0 (by omega)
      · have ih' := ih (by omega) (by omega)
        have hstep' := hstep_conn n (by omega)
        -- Previous step `n - 1` satisfies `(n - 1) + 1 < b`, so it contains `(t, 3 * (xb/3 + n - 1) + 3)`,
        -- horizontally adjacent to `(t, 3 * (xb/3 + n) + 1)` in `stepList n`!
        have hprev : (t, 3 * (xb / 3 + (n - 1)) + 3) ∈ (List.range n).flatMap stepList := by
          rw [List.mem_flatMap]
          refine ⟨n - 1, List.mem_range.mpr (by omega), ?_⟩
          dsimp only [stepList]
          rw [ite_eq_left (Or.inl (by omega))]
          simp
        have hcur : (t, 3 * (xb / 3 + n) + 1) ∈ stepList n := by
          dsimp only [stepList]; split_ifs <;> simp
        refine isConnectedSet_map_append ih' hstep' hprev hcur ?_
        have hnext : 3 * (xb / 3 + n) + 1 = (3 * (xb / 3 + (n - 1)) + 3) + 1 := by omega
        rw [hnext]
        exact crossedGrid_adj_horiz (by omega) (by omega)
  have hweave_conn := hweave_pref b hb1 le_rfl
  by_cases hblt : b + 1 < t - 3
  · rw [ite_eq_left hblt]
    have hdrop := isConnectedSet_vSeg_nonseam (c := c) (t := t) (x := xb_next)
      (y₁ := t) (y₂ := 2 * t - 2 - b) (by omega) (by omega) (by omega) (Or.inr le_rfl)
    -- Weave contains `(t - 1, xb_next)` (from step `b - 1`), connected via seam bridge to `(t, xb_next)` in drop!
    have hw_mem : (t - 1, xb_next) ∈ (List.range b).flatMap stepList := by
      rw [List.mem_flatMap]
      refine ⟨b - 1, List.mem_range.mpr (by omega), ?_⟩
      dsimp only [stepList]
      rw [ite_eq_left (Or.inr hblt)]
      have heq : 3 * (xb / 3 + (b - 1)) + 3 = xb_next := by omega
      simp [heq]
    have hq_drop : (t, xb_next) ∈ vSeg xb_next t (2 * t - 2 - b) :=
      (mem_vSeg_iff (p := (t, xb_next)) (by omega)).mpr ⟨le_rfl, by omega, rfl⟩
    refine isConnectedSet_map_append hweave_conn hdrop hw_mem hq_drop ?_
    have heq : xb_next = 3 * (xb_next / 3) := by omega
    conv_lhs => rw [heq]
    conv_rhs => rw [heq]
    exact crossedGrid_adj_seam_bridge (by omega) (by omega)
  · rw [ite_eq_right hblt]
    have hbm_eq : b + 1 = m := by omega
    have hxbn_c0 : xb_next = 3 * c₀ := hlast_eq hbm_eq
    have htail := isConnectedSet_hSeg (c := c) (t := t) (y := t - 1)
      (x₁ := xb_next - 1) (x₂ := W - 2) (by omega) (by omega) (by omega)
    -- Weave contains `(t, xb_next - 2)` (step `b - 1`), connected via cross2 to `(t - 1, xb_next - 1)` in tail!
    have hw_tail : (crossedGrid c (2 * t)).IsConnectedSet
        {v | v ∈ ((List.range b).flatMap stepList ++ hSeg (t - 1) (xb_next - 1) (W - 2)).map
          (fun p => crossedGridVertex c p.1 p.2)} := by
      have hw_mem : (t, 3 * (xb / 3 + (b - 1)) + 1) ∈ (List.range b).flatMap stepList := by
        rw [List.mem_flatMap]
        refine ⟨b - 1, List.mem_range.mpr (by omega), ?_⟩
        dsimp only [stepList]; split_ifs <;> simp
      have hq_tail : (t - 1, xb_next - 1) ∈ hSeg (t - 1) (xb_next - 1) (W - 2) :=
        (mem_hSeg_iff (p := (t - 1, xb_next - 1)) (by omega)).mpr ⟨rfl, le_rfl, by omega⟩
      refine isConnectedSet_map_append hweave_conn htail hw_mem hq_tail ?_
      have heq : xb_next - 1 = 3 * (xb / 3 + (b - 1)) + 2 := by omega
      rw [heq]
      exact (crossedGrid_adj_cross2 (by omega) (by omega)).symm
    by_cases htle : t ≤ W
    · rw [ite_eq_left htle]
      by_cases ht5 : t = 5
      · rw [ite_eq_left ht5]
        have hc0_1 : c₀ = 1 := hc0_t5 ht5
        have hpil := isConnectedSet_vSeg_bridge (c := c) (t := t) (k := 1) (y₁ := 2) (y₂ := t + 2)
          (by omega) (by omega) (by omega) (by omega)
        -- Tail contains `(t - 1, 2)` (since `xb_next - 1 = 2` at `t = 5`), horizontally adjacent to `(t - 1, 3)` in pillar!
        have hp_t : (t - 1, 2) ∈ (List.range b).flatMap stepList ++ hSeg (t - 1) (xb_next - 1) (W - 2) :=
          List.mem_append_right _ ((mem_hSeg_iff (p := (t - 1, 2)) (by omega)).mpr ⟨rfl, by omega, by omega⟩)
        have hq_p : (t - 1, 3) ∈ vSeg 3 2 (t + 2) :=
          (mem_vSeg_iff (p := (t - 1, 3)) (by omega)).mpr ⟨by omega, by omega, rfl⟩
        exact isConnectedSet_map_append hw_tail hpil hp_t hq_p
          (crossedGrid_adj_horiz (by omega) (by omega))
      · rw [ite_eq_right ht5]
        have hc0_ge : 3 ≤ c₀ := hc0_t6 (by omega)
        have hpil := isConnectedSet_vSeg_bridge (c := c) (t := t) (k := c₀ - 1) (y₁ := 2) (y₂ := t + 2)
          (by omega) (by omega) (by omega) (by omega)
        -- Weave step `b - 2` contains `(t - 1, 3 * (c₀ - 1) - 1)`, horizontally adjacent to `(t - 1, 3 * (c₀ - 1))` in pillar!
        have hw_mem : (t - 1, 3 * (xb / 3 + (b - 2)) + 2) ∈ (List.range b).flatMap stepList := by
          rw [List.mem_flatMap]
          refine ⟨b - 2, List.mem_range.mpr (by omega), ?_⟩
          dsimp only [stepList]
          rw [ite_eq_left (Or.inl (by omega))]; simp
        have hq_p : (t - 1, 3 * (c₀ - 1)) ∈ vSeg (3 * (c₀ - 1)) 2 (t + 2) :=
          (mem_vSeg_iff (p := (t - 1, 3 * (c₀ - 1))) (by omega)).mpr ⟨by omega, by omega, rfl⟩
        refine isConnectedSet_map_append hw_tail hpil (List.mem_append_left _ hw_mem) hq_p ?_
        have hstep : 3 * (c₀ - 1) = (3 * (xb / 3 + (b - 2)) + 2) + 1 := by omega
        rw [hstep]
        exact crossedGrid_adj_horiz (by omega) (by omega)
    · rw [ite_eq_right htle, List.append_nil]; exact hw_tail

/-- Connectivity of every branch `crossedBranchCoords t c i` (`i : Fin t`) in `H'_{c, 2t}`. -/
private lemma crossedBranchCoords_connected {t c : ℕ} (ht : 5 ≤ t)
    (hc : (t - 3) * (t - 3 - 1) / 2 ≤ c) (i : Fin t) :
    (crossedGrid c (2 * t)).IsConnectedSet
      {v | v ∈ (crossedBranchCoords t c i).map (fun p => crossedGridVertex c p.1 p.2)} := by
  obtain ⟨_, _, _, hc_pos, hbm_c⟩ := c0_bounds ht hc
  set m := t - 3 with hm_def
  set W := 3 * c + 1 with hW_def
  set H := 2 * t with hH_def
  unfold crossedBranchCoords
  dsimp only
  by_cases hi_lt : i.1 < t - 3
  · rw [dite_eq_left hi_lt]
    let endOf : ℕ → ℕ := fun b => if b + 1 = m then W - 2 else blockX (b + 1)
    let blkOf : ℕ → List (ℕ × ℕ) := fun b =>
      let r := (wireOrder b).idxOf i.1
      let s := b - 1 - r
      let seg := wireBlockOdd t b s (endOf b)
      if b % 2 = 1 then seg else flipCoords t seg
    -- Connectivity of a single block `blkOf b` (`i.1 + 1 ≤ b < m`), plus its entry and exit points!
    have hblk_conn : ∀ b, i.1 + 1 ≤ b → b < m →
        (crossedGrid c (2 * t)).IsConnectedSet
          {v | v ∈ (blkOf b).map (fun p => crossedGridVertex c p.1 p.2)} := by
      intro b hbi hbm
      have hi_mem : i.1 ∈ wireOrder b := mem_wireOrder_iff.mpr (by omega)
      have hr_lt : (wireOrder b).idxOf i.1 < b := by
        have := List.idxOf_lt_length_of_mem hi_mem; rw [wireOrder_length] at this; exact this
      dsimp only [blkOf]
      by_cases hodd : b % 2 = 1
      · rw [ite_eq_left hodd]
        exact wireBlockOdd_connected ht hc (by omega) hbm (by omega)
      · rw [ite_eq_right hodd]
        apply isConnectedSet_flipCoords
        · intro p hp
          exact (wireBlockOdd_owner ht hc (by omega) hbm (by omega) p hp).1
        · exact wireBlockOdd_connected ht hc (by omega) hbm (by omega)
    have hbirth_conn : i.1 ≠ 0 → (crossedGrid c (2 * t)).IsConnectedSet
        {v | v ∈ (if i.1 % 2 = 1 then newWireOdd t c i.1 else flipCoords t (newWireOdd t c i.1)).map
          (fun p => crossedGridVertex c p.1 p.2)} := by
      intro hi0
      by_cases hodd : i.1 % 2 = 1
      · rw [ite_eq_left hodd]; exact newWireOdd_connected ht hc (by omega) hi_lt
      · rw [ite_eq_right hodd]
        apply isConnectedSet_flipCoords
        · intro p hp; exact (newWireOdd_owner ht hc (by omega) hi_lt p hp).1
        · exact newWireOdd_connected ht hc (by omega) hi_lt
    clear hc
    -- Entry coordinate at `x = blockX b + 1` of `blkOf b`, and exit coordinate at `x = blockX (b + 1)` of `blkOf b` (`b + 1 < m`).
    have hblk_entry : ∀ b, i.1 + 1 ≤ b → b < m →
        let r := (wireOrder b).idxOf i.1
        let y_in := if b % 2 = 1 then 1 + r else H - 2 - r
        (y_in, blockX b + 1) ∈ blkOf b := by
      intro b hbi hbm
      have hi_mem : i.1 ∈ wireOrder b := mem_wireOrder_iff.mpr (by omega)
      have hr_lt : (wireOrder b).idxOf i.1 < b := by
        have := List.idxOf_lt_length_of_mem hi_mem; rw [wireOrder_length] at this; exact this
      have hxb_div : 3 * (blockX b / 3) = blockX b := by unfold blockX; omega
      dsimp only [blkOf]
      by_cases hodd : b % 2 = 1
      · simp only [hodd, ↓reduceIte, wireBlockOdd, List.mem_append]
        left; left; left
        rw [mem_hSeg_iff (by omega)]
        exact ⟨by omega, le_rfl, by omega⟩
      · simp only [hodd, ↓reduceIte, flipCoords, List.mem_map]
        refine ⟨(1 + (wireOrder b).idxOf i.1, blockX b + 1), ?_, Prod.ext (by omega) rfl⟩
        simp only [wireBlockOdd, List.mem_append]
        left; left; left
        rw [mem_hSeg_iff (by omega)]
        exact ⟨by omega, le_rfl, by omega⟩
    have hblk_exit : ∀ b, i.1 + 1 ≤ b → b + 1 < m →
        let r_next := (wireOrder (b + 1)).idxOf i.1
        let y_out := if (b + 1) % 2 = 1 then 1 + r_next else H - 2 - r_next
        (y_out, blockX (b + 1)) ∈ blkOf b := by
      intro b hbi hbm1
      have hi_mem : i.1 ∈ wireOrder b := mem_wireOrder_iff.mpr (by omega)
      have hr_lt : (wireOrder b).idxOf i.1 < b := by
        have := List.idxOf_lt_length_of_mem hi_mem; rw [wireOrder_length] at this; exact this
      set r := (wireOrder b).idxOf i.1
      set s := b - 1 - r
      -- Show `(wireOrder (b + 1)).idxOf i.1 = s`!
      have hr_next_eq : (wireOrder (b + 1)).idxOf i.1 = s := by
        have hget : (wireOrder (b + 1))[s]'(by rw [wireOrder_length]; omega) = i.1 := by
          rw [wireOrder_succ_getElem_lt (by omega) (by omega)]
          have h1 : b - 1 - s = r := by omega
          simpa only [h1] using List.getElem_idxOf (xs := wireOrder b) (x := i.1) (by rw [wireOrder_length]; omega)
        have hlt_len : s < (wireOrder (b + 1)).length := by rw [wireOrder_length]; omega
        have hidx_lt : (wireOrder (b + 1)).idxOf i.1 < (wireOrder (b + 1)).length :=
          List.idxOf_lt_length_of_mem (mem_wireOrder_iff.mpr (by omega))
        exact (nodup_getElem_inj (wireOrder_nodup (b + 1)) hidx_lt hlt_len
          ((List.getElem_idxOf hidx_lt).trans hget.symm))
      have hxb_div : 3 * (blockX b / 3) = blockX b := by unfold blockX; omega
      have hxbn_eq : blockX (b + 1) = blockX b + 3 * b := blockX_succ b
      have hend_eq : endOf b = blockX (b + 1) := by dsimp [endOf]; rw [ite_eq_right (by omega)]
      dsimp only [blkOf]
      rw [hr_next_eq]
      by_cases hodd : b % 2 = 1
      · have hnext_ev : (b + 1) % 2 = 0 := by omega
        simp only [hodd, hnext_ev, ↓reduceIte, wireBlockOdd, hend_eq, List.mem_append]
        right
        rw [mem_hSeg_iff (by omega)]
        exact ⟨rfl, by omega, le_rfl⟩
      · have hnext_odd : (b + 1) % 2 = 1 := by omega
        simp only [hodd, hnext_odd, ↓reduceIte, flipCoords, List.mem_map]
        refine ⟨(2 * t - 2 - s, blockX (b + 1)), ?_, Prod.ext (by omega) rfl⟩
        simp only [wireBlockOdd, hend_eq, List.mem_append]
        right
        rw [mem_hSeg_iff (by omega)]
        exact ⟨rfl, by omega, le_rfl⟩
    -- Prove by induction on `n` that `blocks` over `d < n` (`1 ≤ n ≤ m - (i.1 + 1)`) is connected!
    have hblocks_conn : ∀ n : ℕ, 1 ≤ n → n ≤ m - (i.1 + 1) →
        (crossedGrid c (2 * t)).IsConnectedSet
          {v | v ∈ ((List.range n).flatMap (fun d => blkOf (i.1 + 1 + d))).map
            (fun p => crossedGridVertex c p.1 p.2)} := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _ hnm
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases hn0 : n = 0
        · subst hn0; simpa using hblk_conn (i.1 + 1) le_rfl (by omega)
        · have ih' := ih (by omega) (by omega)
          have hcur := hblk_conn (i.1 + 1 + n) (by omega) (by omega)
          set b_prev := i.1 + 1 + (n - 1)
          have hbp_succ : b_prev + 1 = i.1 + 1 + n := by omega
          have hexit := hblk_exit b_prev (by omega) (by omega)
          have hentry := hblk_entry (b_prev + 1) (by omega) (by omega)
          have hex_in : ((if (b_prev + 1) % 2 = 1 then 1 + (wireOrder (b_prev + 1)).idxOf i.1
                else H - 2 - (wireOrder (b_prev + 1)).idxOf i.1), blockX (b_prev + 1)) ∈
              (List.range n).flatMap (fun d => blkOf (i.1 + 1 + d)) :=
            List.mem_flatMap.mpr ⟨n - 1, List.mem_range.mpr (by omega), hexit⟩
          rw [hbp_succ] at hex_in hentry
          refine isConnectedSet_map_append ih' hcur hex_in hentry ?_
          have h1 : blockX (i.1 + 1 + n) + 1 < 3 * c + 1 := by
            have hle1 : blockX (i.1 + 1 + n + 1) ≤ 3 * c := le_trans (blockX_mono (by omega)) hbm_c
            rw [blockX_succ] at hle1; omega
          have hi_mem : i.1 ∈ wireOrder (i.1 + 1 + n) := mem_wireOrder_iff.mpr (by omega)
          have hr_lt : (wireOrder (i.1 + 1 + n)).idxOf i.1 < i.1 + 1 + n := by
            have := List.idxOf_lt_length_of_mem hi_mem; rw [wireOrder_length] at this; exact this
          exact crossedGrid_adj_horiz (by split_ifs <;> omega) h1
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte, List.nil_append]
      have h0 := hblocks_conn (m - 1) (by omega) (by omega)
      simpa only [hi0, hm_def, hH_def, hW_def, blkOf, endOf] using h0
    · simp only [hi0, ↓reduceIte]
      by_cases hilast : i.1 + 1 = m
      · have hsub0 : t - 3 - (i.1 + 1) = 0 := by omega
        simp only [hsub0, List.range_zero, List.flatMap_nil, List.append_nil]
        exact hbirth_conn hi0
      · have hblks := hblocks_conn (m - (i.1 + 1)) (by omega) le_rfl
        -- Birth exits at `(y_out, blockX (i.1 + 1))` where `r_next = (wireOrder (i.1 + 1)).idxOf i.1 = i.1`!
        have hr_eq : (wireOrder (i.1 + 1)).idxOf i.1 = i.1 := by
          have hget := wireOrder_succ_getElem_last (b := i.1) (by omega)
          have hlt_len : i.1 < (wireOrder (i.1 + 1)).length := by rw [wireOrder_length]; omega
          have hidx_lt : (wireOrder (i.1 + 1)).idxOf i.1 < (wireOrder (i.1 + 1)).length :=
            List.idxOf_lt_length_of_mem (mem_wireOrder_iff.mpr (by omega))
          exact nodup_getElem_inj (wireOrder_nodup (i.1 + 1)) hidx_lt hlt_len
            ((List.getElem_idxOf hidx_lt).trans hget.symm)
        have hentry := hblk_entry (i.1 + 1) le_rfl (by omega)
        have hentry' : ((if (i.1 + 1) % 2 = 1 then 1 + i.1 else H - 2 - i.1), blockX (i.1 + 1) + 1) ∈
            blkOf (i.1 + 1) := by simpa only [hr_eq] using hentry
        have hent_in : ((if (i.1 + 1) % 2 = 1 then 1 + i.1 else H - 2 - i.1), blockX (i.1 + 1) + 1) ∈
            (List.range (m - (i.1 + 1))).flatMap (fun d => blkOf (i.1 + 1 + d)) :=
          List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), by simpa only [Nat.add_zero] using hentry'⟩
        have hbirth_exit : ((if (i.1 + 1) % 2 = 1 then 1 + i.1 else H - 2 - i.1), blockX (i.1 + 1)) ∈
            (if i.1 % 2 = 1 then newWireOdd t c i.1 else flipCoords t (newWireOdd t c i.1)) := by
          have hv_mem : (2 * t - 2 - i.1, blockX (i.1 + 1)) ∈ newWireOdd t c i.1 := by
            unfold newWireOdd; dsimp only; rw [ite_eq_left (by omega : i.1 + 1 < t - 3)]
            exact List.mem_append_right _ ((mem_vSeg_iff (by omega)).mpr ⟨by omega, le_rfl, rfl⟩)
          by_cases hodd : i.1 % 2 = 1
          · have hev : (i.1 + 1) % 2 = 0 := by omega
            simp only [hodd, hev, ↓reduceIte]; exact hv_mem
          · have hodd' : (i.1 + 1) % 2 = 1 := by omega
            simp only [hodd, hodd', ↓reduceIte, flipCoords, List.mem_map]
            exact ⟨(2 * t - 2 - i.1, blockX (i.1 + 1)), hv_mem, Prod.ext (by omega) rfl⟩
        refine isConnectedSet_map_append (hbirth_conn hi0) hblks hbirth_exit hent_in ?_
        have hxlt : blockX (i.1 + 1) + 1 < 3 * c + 1 := by
          have h1 : blockX (i.1 + 1 + 1) ≤ 3 * c := le_trans (blockX_mono (by omega)) hbm_c
          rw [blockX_succ] at h1; omega
        exact crossedGrid_adj_horiz (by split_ifs <;> omega) hxlt
  · rw [dite_eq_right hi_lt]
    clear hc
    by_cases him : i.1 = t - 3
    · rw [ite_eq_left him]
      have hbase : (crossedGrid c (2 * t)).IsConnectedSet
          {v | v ∈ (hSeg 0 0 (W - 1) ++ vSeg 0 1 (H - 2)).map (fun p => crossedGridVertex c p.1 p.2)} :=
        isConnectedSet_map_append
          (isConnectedSet_hSeg (by omega) (Nat.zero_le _) (by omega))
          (isConnectedSet_vSeg_bridge (k := 0) (by omega) (Nat.zero_le _) (by omega) (by omega))
          ((mem_hSeg_iff (p := (0, 0)) (Nat.zero_le _)).mpr ⟨rfl, le_rfl, Nat.zero_le _⟩)
          ((mem_vSeg_iff (p := (1, 0)) (by omega)).mpr ⟨le_rfl, by omega, rfl⟩)
          (crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega))
      have hbf : (crossedGrid c (2 * t)).IsConnectedSet
          {v | v ∈ ((hSeg 0 0 (W - 1) ++ vSeg 0 1 (H - 2)) ++
            (List.range m).flatMap (fun b => if 2 ≤ b ∧ b % 2 = 0 then vSeg (blockX b + 1) 1 (t - 2) else [])).map
            (fun p => crossedGridVertex c p.1 p.2)} := by
        have hstep : ∀ n ≤ m, (crossedGrid c (2 * t)).IsConnectedSet
            {v | v ∈ ((hSeg 0 0 (W - 1) ++ vSeg 0 1 (H - 2)) ++
              (List.range n).flatMap (fun b => if 2 ≤ b ∧ b % 2 = 0 then vSeg (blockX b + 1) 1 (t - 2) else [])).map
              (fun p => crossedGridVertex c p.1 p.2)} := by
          intro n; induction n with
          | zero => intro _; simpa using hbase
          | succ n ih =>
            intro hnm
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, ← List.append_assoc]
            by_cases hcond : 2 ≤ n ∧ n % 2 = 0
            · rw [ite_eq_left hcond]
              have hxn : blockX n + 1 < W := by
                have h1 : blockX (n + 1) ≤ 3 * c := le_trans (blockX_mono (by omega)) hbm_c
                rw [blockX_succ] at h1; omega
              have hp_h : (0, blockX n + 1) ∈ (hSeg 0 0 (W - 1) ++ vSeg 0 1 (H - 2)) ++
                  (List.range n).flatMap (fun b => if 2 ≤ b ∧ b % 2 = 0 then vSeg (blockX b + 1) 1 (t - 2) else []) :=
                List.mem_append_left _ (List.mem_append_left _
                  ((mem_hSeg_iff (p := (0, blockX n + 1)) (Nat.zero_le _)).mpr ⟨rfl, Nat.zero_le _, by omega⟩))
              have hq_v : (1, blockX n + 1) ∈ vSeg (blockX n + 1) 1 (t - 2) :=
                (mem_vSeg_iff (p := (1, blockX n + 1)) (by omega)).mpr ⟨le_rfl, by omega, rfl⟩
              exact isConnectedSet_map_append (ih (by omega))
                (isConnectedSet_vSeg_nonseam (by omega) (by omega) hxn (Or.inl (by omega)))
                hp_h hq_v (crossedGrid_adj_vert_nonseam (by omega) (by omega) hxn)
            · rw [ite_eq_right hcond, List.append_nil]; exact ih (by omega)
        exact hstep m le_rfl
      by_cases hodd : (t - 3 - 1) % 2 = 1
      · rw [ite_eq_left hodd]
        have hp_h : (0, W - 2) ∈ (hSeg 0 0 (W - 1) ++ vSeg 0 1 (H - 2)) ++
            (List.range m).flatMap (fun b => if 2 ≤ b ∧ b % 2 = 0 then vSeg (blockX b + 1) 1 (t - 2) else []) :=
          List.mem_append_left _ (List.mem_append_left _
            ((mem_hSeg_iff (p := (0, W - 2)) (Nat.zero_le _)).mpr ⟨rfl, Nat.zero_le _, by omega⟩))
        have hq_v : (1, W - 2) ∈ vSeg (W - 2) 1 (t - 2) :=
          (mem_vSeg_iff (p := (1, W - 2)) (by omega)).mpr ⟨le_rfl, by omega, rfl⟩
        exact isConnectedSet_map_append hbf
          (isConnectedSet_vSeg_nonseam (by omega) (by omega) (by omega) (Or.inl (by omega)))
          hp_h hq_v (crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega))
      · rw [ite_eq_right hodd, List.append_nil]; exact hbf
    · rw [ite_eq_right him]
      by_cases him1 : i.1 = t - 3 + 1
      · rw [ite_eq_left him1]
        have hbase := isConnectedSet_hSeg (c := c) (t := t) (y := H - 1) (x₁ := 0) (x₂ := W - 1)
          (by omega) (Nat.zero_le _) (by omega)
        have hbf : (crossedGrid c (2 * t)).IsConnectedSet
            {v | v ∈ (hSeg (H - 1) 0 (W - 1) ++
              (List.range m).flatMap (fun b => if 1 ≤ b ∧ b % 2 = 1 then vSeg (blockX b + 1) (t + 1) (H - 2) else [])).map
              (fun p => crossedGridVertex c p.1 p.2)} := by
          have hstep : ∀ n ≤ m, (crossedGrid c (2 * t)).IsConnectedSet
              {v | v ∈ (hSeg (H - 1) 0 (W - 1) ++
                (List.range n).flatMap (fun b => if 1 ≤ b ∧ b % 2 = 1 then vSeg (blockX b + 1) (t + 1) (H - 2) else [])).map
                (fun p => crossedGridVertex c p.1 p.2)} := by
            intro n; induction n with
            | zero => intro _; simpa using hbase
            | succ n ih =>
              intro hnm
              rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, ← List.append_assoc]
              by_cases hcond : 1 ≤ n ∧ n % 2 = 1
              · rw [ite_eq_left hcond]
                have hxn : blockX n + 1 < W := by
                  have h1 : blockX (n + 1) ≤ 3 * c := le_trans (blockX_mono (by omega)) hbm_c
                  rw [blockX_succ] at h1; omega
                have hp_h : (H - 1, blockX n + 1) ∈ hSeg (H - 1) 0 (W - 1) ++
                    (List.range n).flatMap (fun b => if 1 ≤ b ∧ b % 2 = 1 then vSeg (blockX b + 1) (t + 1) (H - 2) else []) :=
                  List.mem_append_left _ ((mem_hSeg_iff (p := (H - 1, blockX n + 1)) (Nat.zero_le _)).mpr ⟨rfl, Nat.zero_le _, by omega⟩)
                have hq_v : (H - 2, blockX n + 1) ∈ vSeg (blockX n + 1) (t + 1) (H - 2) :=
                  (mem_vSeg_iff (p := (H - 2, blockX n + 1)) (by omega)).mpr ⟨by omega, le_rfl, rfl⟩
                refine isConnectedSet_map_append (ih (by omega))
                  (isConnectedSet_vSeg_nonseam (by omega) (by omega) hxn (Or.inr (by omega)))
                  hp_h hq_v ?_
                have hsub : H - 1 = (H - 2) + 1 := by omega
                rw [hsub]
                exact (crossedGrid_adj_vert_nonseam (by omega) (by omega) hxn).symm
              · rw [ite_eq_right hcond, List.append_nil]; exact ih (by omega)
          exact hstep m le_rfl
        by_cases hev : (t - 3 - 1) % 2 = 0
        · rw [ite_eq_left hev]
          have hp_h : (H - 1, W - 2) ∈ hSeg (H - 1) 0 (W - 1) ++
              (List.range m).flatMap (fun b => if 1 ≤ b ∧ b % 2 = 1 then vSeg (blockX b + 1) (t + 1) (H - 2) else []) :=
            List.mem_append_left _ ((mem_hSeg_iff (p := (H - 1, W - 2)) (Nat.zero_le _)).mpr ⟨rfl, Nat.zero_le _, by omega⟩)
          have hq_v : (H - 2, W - 2) ∈ vSeg (W - 2) (t + 1) (H - 2) :=
            (mem_vSeg_iff (p := (H - 2, W - 2)) (by omega)).mpr ⟨by omega, le_rfl, rfl⟩
          refine isConnectedSet_map_append hbf
            (isConnectedSet_vSeg_nonseam (by omega) (by omega) (by omega) (Or.inr (by omega)))
            hp_h hq_v ?_
          have hsub : H - 1 = (H - 2) + 1 := by omega
          rw [hsub]
          exact (crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega)).symm
        · rw [ite_eq_right hev, List.append_nil]; exact hbf
      · rw [ite_eq_right him1]
        have heq : W - 1 = 3 * c := by omega
        rw [heq]
        exact isConnectedSet_vSeg_bridge (k := c) (by omega) le_rfl (by omega) (by omega)

/-- Every pair of distinct branches `i < j < t` has an adjacent pair of vertices in `H'_{c, 2t}`. -/
private lemma crossedBranchCoords_adj {t c : ℕ} (ht : 5 ≤ t)
    (hc : (t - 3) * (t - 3 - 1) / 2 ≤ c) {i j : Fin t} (hij : i.1 < j.1) :
    ∃ p ∈ crossedBranchCoords t c i, ∃ q ∈ crossedBranchCoords t c j,
      (crossedGrid c (2 * t)).adj.Adj
        (crossedGridVertex c p.1 p.2) (crossedGridVertex c q.1 q.2) := by
  obtain ⟨_, _, _, hc_pos, hbm_c⟩ := c0_bounds ht hc
  clear hc
  set m := t - 3 with hm_def
  set W := 3 * c + 1 with hW_def
  set H := 2 * t with hH_def
  by_cases hj_lt : j.1 < m
  · -- Case 1: Both `i < j < m` are inner wires!
    set b := j.1
    set r := (wireOrder b).idxOf i.1
    have hi_mem : i.1 ∈ wireOrder b := mem_wireOrder_iff.mpr hij
    have hr_lt : r < b := by
      have := List.idxOf_lt_length_of_mem hi_mem; rw [wireOrder_length] at this; exact this
    set s := b - 1 - r
    set k := blockX b / 3 + s
    have hxb_div : 3 * (blockX b / 3) = blockX b := by unfold blockX; omega
    have hxbn_eq : blockX (b + 1) = blockX b + 3 * b := blockX_succ b
    have hxbn_le : blockX (b + 1) ≤ 3 * c := le_trans (blockX_mono (by omega)) hbm_c
    have hp_odd : (t - 1, 3 * k + 1) ∈ wireBlockOdd t b s (if b + 1 = m then W - 2 else blockX (b + 1)) := by
      simp only [wireBlockOdd, List.mem_append]
      left; left; right
      exact (mem_vSeg_iff (by omega)).mpr ⟨by omega, le_rfl, rfl⟩
    have hq_odd : (t - 1, 3 * k + 2) ∈ newWireOdd t c b := by
      unfold newWireOdd; dsimp only
      have hw : (t - 1, 3 * k + 2) ∈ (List.range b).flatMap (fun s' =>
          let k' := blockX b / 3 + s'
          if s' + 1 < b ∨ b + 1 < t - 3 then
            [(t, 3 * k' + 1), (t - 1, 3 * k' + 2), (t - 1, 3 * k' + 3), (t, 3 * k' + 3)]
          else [(t, 3 * k' + 1), (t - 1, 3 * k' + 2)]) := by
        rw [List.mem_flatMap]
        refine ⟨s, List.mem_range.mpr (by omega), ?_⟩
        split_ifs <;> simp [k]
      by_cases hblt : b + 1 < t - 3
      · rw [ite_eq_left hblt]; exact List.mem_append_left _ hw
      · rw [ite_eq_right hblt]; exact List.mem_append_left _ (List.mem_append_left _ hw)
    by_cases hodd : b % 2 = 1
    · refine ⟨(t - 1, 3 * k + 1), ?_, (t - 1, 3 * k + 2), ?_,
        crossedGrid_adj_horiz (by omega) (by omega)⟩
      · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left (by omega : i.1 < t - 3)]
        apply List.mem_append_right; rw [List.mem_flatMap]
        refine ⟨b - (i.1 + 1), List.mem_range.mpr (by omega), ?_⟩
        have hbeq : i.1 + 1 + (b - (i.1 + 1)) = b := by omega
        simpa only [hbeq, hodd, ↓reduceIte] using hp_odd
      · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hj_lt]
        apply List.mem_append_left
        have hne0 : j.1 ≠ 0 := by omega
        have hodd' : j.1 % 2 = 1 := hodd
        simp only [hne0, hodd', ↓reduceIte]; exact hq_odd
    · refine ⟨(t, 3 * k + 1), ?_, (t, 3 * k + 2), ?_,
        crossedGrid_adj_horiz (by omega) (by omega)⟩
      · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left (by omega : i.1 < t - 3)]
        apply List.mem_append_right; rw [List.mem_flatMap]
        refine ⟨b - (i.1 + 1), List.mem_range.mpr (by omega), ?_⟩
        have hbeq : i.1 + 1 + (b - (i.1 + 1)) = b := by omega
        simp only [hbeq, hodd, ↓reduceIte, flipCoords, List.mem_map]
        exact ⟨(t - 1, 3 * k + 1), hp_odd, Prod.ext (by omega) rfl⟩
      · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hj_lt]
        apply List.mem_append_left
        have hne0 : j.1 ≠ 0 := by omega
        have hodd' : ¬ (j.1 % 2 = 1) := hodd
        simp only [hne0, hodd', ↓reduceIte, flipCoords, List.mem_map]
        exact ⟨(t - 1, 3 * k + 2), hq_odd, Prod.ext (by omega) rfl⟩
  · -- Case 2: `j` is one of the 3 outer branches (`m`, `m + 1`, `m + 2`).
    by_cases hjm : j.1 = m
    · -- `j = Outer_Top`, `i < m` (inner wire).
      have hi_lt : i.1 < m := by omega
      have hTop : crossedBranchCoords t c j =
          (hSeg 0 0 (W - 1) ++ vSeg 0 1 (H - 2)) ++
          (List.range m).flatMap (fun b => if 2 ≤ b ∧ b % 2 = 0 then vSeg (blockX b + 1) 1 (t - 2) else []) ++
          (if (m - 1) % 2 = 1 then vSeg (W - 2) 1 (t - 2) else []) := by
        unfold crossedBranchCoords; dsimp only
        rw [dite_eq_right (by omega), ite_eq_left hjm]
      by_cases hi0 : i.1 = 0
      · -- Wire `0` has `(1, 1)` (from block `1`, odd), adjacent to `(0, 1) ∈ Outer_Top`!
        refine ⟨(1, 1), ?_, (0, 1), ?_, (crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega)).symm⟩
        · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hi_lt]
          apply List.mem_append_right; rw [List.mem_flatMap]
          refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
          have hb1 : i.1 + 1 + 0 = 1 := by omega
          simp only [hb1, ↓reduceIte, wireBlockOdd, List.mem_append]
          left; left; left
          have hidx0 : (wireOrder 1).idxOf 0 = 0 := rfl
          rw [hi0]; simp only [Nat.add_zero]
          rw [hidx0, mem_hSeg_iff (by unfold blockX; omega)]
          exact ⟨rfl, by unfold blockX; omega, by unfold blockX; omega⟩
        · rw [hTop]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            ((mem_hSeg_iff (Nat.zero_le _)).mpr ⟨rfl, Nat.zero_le _, by omega⟩)))
      · by_cases hodd : i.1 % 2 = 1
        · by_cases hilast : i.1 + 1 = m
          · -- Last wire `i = m - 1` (odd): `(t - 1, W - 2)` adjacent to `(t - 2, W - 2)` on `Outer_Top`'s final finger!
            refine ⟨(t - 1, W - 2), ?_, (t - 2, W - 2), ?_, ?_⟩
            · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hi_lt]
              apply List.mem_append_left
              simp only [hi0, hodd, ↓reduceIte]
              unfold newWireOdd; dsimp only; rw [ite_eq_right (by omega : ¬ i.1 + 1 < t - 3)]
              apply List.mem_append_left; apply List.mem_append_right
              have hxbn_le : blockX (i.1 + 1) ≤ 3 * c := by rw [hilast]; exact hbm_c
              rw [mem_hSeg_iff (by omega)]
              exact ⟨rfl, by omega, le_rfl⟩
            · rw [hTop]
              apply List.mem_append_right
              have hm1_odd : (m - 1) % 2 = 1 := by omega
              rw [ite_eq_left hm1_odd]
              exact (mem_vSeg_iff (by omega)).mpr ⟨by omega, le_rfl, rfl⟩
            · have hsub : t - 1 = (t - 2) + 1 := by omega
              rw [hsub]
              exact (crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega)).symm
          · -- Odd `i < m - 1`: in block `b = i + 1` (even!), wire `i` has `r = i`, `s = 0`,
            -- so it crosses to top row `1` at `(1, blockX (i + 1) + 2)`, adjacent to `(0, blockX (i + 1) + 2) ∈ Outer_Top`!
            set b := i.1 + 1
            have hb_ev : b % 2 = 0 := by omega
            have hr_eq : (wireOrder b).idxOf i.1 = i.1 := by
              have hget := wireOrder_succ_getElem_last (b := i.1) (by omega)
              have hlt_len : i.1 < (wireOrder b).length := by rw [wireOrder_length]; omega
              have hidx_lt : (wireOrder b).idxOf i.1 < (wireOrder b).length :=
                List.idxOf_lt_length_of_mem (mem_wireOrder_iff.mpr (by omega))
              exact nodup_getElem_inj (wireOrder_nodup b) hidx_lt hlt_len
                ((List.getElem_idxOf hidx_lt).trans hget.symm)
            have hxb_div : 3 * (blockX b / 3) = blockX b := by unfold blockX; omega
            have hxbn_le : blockX (b + 1) ≤ 3 * c := le_trans (blockX_mono (by omega)) hbm_c
            have := blockX_succ b
            refine ⟨(1, blockX b + 2), ?_, (0, blockX b + 2), ?_,
              (crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega)).symm⟩
            · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hi_lt]
              apply List.mem_append_right; rw [List.mem_flatMap]
              refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
              have hb_ev' : ¬ ((i.1 + 1) % 2 = 1) := by omega
              simp only [Nat.add_zero, hb_ev', ↓reduceIte, flipCoords, List.mem_map]
              refine ⟨(2 * t - 2, blockX b + 2), ?_, Prod.ext (by omega) rfl⟩
              have hrb' : (wireOrder (i.1 + 1)).idxOf i.1 = i.1 := hr_eq
              simp only [wireBlockOdd, hrb', List.mem_append]
              left; right
              have hs0 : i.1 + 1 - 1 - i.1 = 0 := by omega
              have hxb_eq : blockX (i.1 + 1) = blockX b := rfl
              rw [hs0, hxb_eq, mem_vSeg_iff (by omega)]
              exact ⟨by omega, by omega, by omega⟩
            · rw [hTop]
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                ((mem_hSeg_iff (Nat.zero_le _)).mpr ⟨rfl, Nat.zero_le _, by omega⟩)))
        · -- Even `i ≥ 2`: `(t - 1, blockX i + 1)` in birth of `i`, adjacent to `(t - 2, blockX i + 1)` on `Outer_Top`'s finger `i`!
          have hi2 : 2 ≤ i.1 := by omega
          have hiev : i.1 % 2 = 0 := by omega
          have hxb_div : 3 * (blockX i.1 / 3) = blockX i.1 := by unfold blockX; omega
          have hxbn_le : blockX (i.1 + 1) ≤ 3 * c := le_trans (blockX_mono (by omega)) hbm_c
          have := blockX_succ i.1
          refine ⟨(t - 1, blockX i.1 + 1), ?_, (t - 2, blockX i.1 + 1), ?_, ?_⟩
          · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hi_lt]
            apply List.mem_append_left
            simp only [hi0, hodd, ↓reduceIte, flipCoords, List.mem_map]
            refine ⟨(t, blockX i.1 + 1), ?_, Prod.ext (by omega) rfl⟩
            unfold newWireOdd; dsimp only
            have hw : (t, blockX i.1 + 1) ∈ (List.range i.1).flatMap (fun s' =>
                let k' := blockX i.1 / 3 + s'
                if s' + 1 < i.1 ∨ i.1 + 1 < t - 3 then
                  [(t, 3 * k' + 1), (t - 1, 3 * k' + 2), (t - 1, 3 * k' + 3), (t, 3 * k' + 3)]
                else [(t, 3 * k' + 1), (t - 1, 3 * k' + 2)]) := by
              rw [List.mem_flatMap]
              refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
              split_ifs <;> simp [hxb_div]
            by_cases hblt : i.1 + 1 < t - 3
            · rw [ite_eq_left hblt]; exact List.mem_append_left _ hw
            · rw [ite_eq_right hblt]; exact List.mem_append_left _ (List.mem_append_left _ hw)
          · rw [hTop]
            apply List.mem_append_left; apply List.mem_append_right
            rw [List.mem_flatMap]
            refine ⟨i.1, List.mem_range.mpr hi_lt, ?_⟩
            rw [ite_eq_left ⟨hi2, hiev⟩]
            exact (mem_vSeg_iff (by omega)).mpr ⟨by omega, le_rfl, rfl⟩
          · have hsub : t - 1 = (t - 2) + 1 := by omega
            rw [hsub]
            exact (crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega)).symm
    · by_cases hjm1 : j.1 = m + 1
      · -- `j = Outer_Bot`!
        have hBot : crossedBranchCoords t c j =
            hSeg (H - 1) 0 (W - 1) ++
            (List.range m).flatMap (fun b => if 1 ≤ b ∧ b % 2 = 1 then vSeg (blockX b + 1) (t + 1) (H - 2) else []) ++
            (if (m - 1) % 2 = 0 then vSeg (W - 2) (t + 1) (H - 2) else []) := by
          unfold crossedBranchCoords; dsimp only
          rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hjm1]
        by_cases him : i.1 = m
        · -- `i = Outer_Top`, `j = Outer_Bot`: `(H - 2, 0) ∈ Outer_Top` adjacent to `(H - 1, 0) ∈ Outer_Bot`!
          refine ⟨(H - 2, 0), ?_, (H - 1, 0), ?_, ?_⟩
          · unfold crossedBranchCoords; dsimp only; rw [dite_eq_right (by omega), ite_eq_left him]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
              ((mem_vSeg_iff (by omega)).mpr ⟨by omega, le_rfl, rfl⟩)))
          · rw [hBot]
            exact List.mem_append_left _ (List.mem_append_left _
              ((mem_hSeg_iff (Nat.zero_le _)).mpr ⟨rfl, le_rfl, Nat.zero_le _⟩))
          · have hsub : H - 1 = (H - 2) + 1 := by omega
            rw [hsub]
            exact crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega)
        · -- `i < m` (inner wire) vs `Outer_Bot`: exact dual of `Outer_Top`!
          have hi_lt : i.1 < m := by omega
          by_cases hodd : i.1 % 2 = 1
          · -- Odd `i ≥ 1`: `(t, blockX i + 1)` in birth of `i`, adjacent to `(t + 1, blockX i + 1)` on `Outer_Bot`'s finger `i`!
            have hi0 : i.1 ≠ 0 := by omega
            have hxb_div : 3 * (blockX i.1 / 3) = blockX i.1 := by unfold blockX; omega
            have hxbn_le : blockX (i.1 + 1) ≤ 3 * c := le_trans (blockX_mono (by omega)) hbm_c
            have := blockX_succ i.1
            refine ⟨(t, blockX i.1 + 1), ?_, (t + 1, blockX i.1 + 1), ?_,
              crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega)⟩
            · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hi_lt]
              apply List.mem_append_left; simp only [hi0, hodd, ↓reduceIte]
              unfold newWireOdd; dsimp only
              have hw : (t, blockX i.1 + 1) ∈ (List.range i.1).flatMap (fun s' =>
                  let k' := blockX i.1 / 3 + s'
                  if s' + 1 < i.1 ∨ i.1 + 1 < t - 3 then
                    [(t, 3 * k' + 1), (t - 1, 3 * k' + 2), (t - 1, 3 * k' + 3), (t, 3 * k' + 3)]
                  else [(t, 3 * k' + 1), (t - 1, 3 * k' + 2)]) := by
                rw [List.mem_flatMap]
                refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
                split_ifs <;> simp [hxb_div]
              by_cases hblt : i.1 + 1 < t - 3
              · rw [ite_eq_left hblt]; exact List.mem_append_left _ hw
              · rw [ite_eq_right hblt]; exact List.mem_append_left _ (List.mem_append_left _ hw)
            · rw [hBot]
              apply List.mem_append_left; apply List.mem_append_right
              rw [List.mem_flatMap]
              refine ⟨i.1, List.mem_range.mpr hi_lt, ?_⟩
              rw [ite_eq_left ⟨by omega, hodd⟩]
              exact (mem_vSeg_iff (by omega)).mpr ⟨le_rfl, by omega, rfl⟩
          · -- Even `i` (including `0`):
            by_cases hilast : i.1 + 1 = m
            · -- Last wire `i = m - 1` (even, so `i ≥ 2`): `(t, W - 2)` adjacent to `(t + 1, W - 2)` on `Outer_Bot`'s final finger!
              have hi0 : i.1 ≠ 0 := by omega
              refine ⟨(t, W - 2), ?_, (t + 1, W - 2), ?_,
                crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega)⟩
              · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hi_lt]
                apply List.mem_append_left
                simp only [hi0, hodd, ↓reduceIte, flipCoords, List.mem_map]
                refine ⟨(t - 1, W - 2), ?_, Prod.ext (by omega) rfl⟩
                unfold newWireOdd; dsimp only; rw [ite_eq_right (by omega : ¬ i.1 + 1 < t - 3)]
                apply List.mem_append_left; apply List.mem_append_right
                have hxbn_le : blockX (i.1 + 1) ≤ 3 * c := by rw [hilast]; exact hbm_c
                rw [mem_hSeg_iff (by omega)]
                exact ⟨rfl, by omega, le_rfl⟩
              · rw [hBot]
                apply List.mem_append_right
                have hm1_ev : (m - 1) % 2 = 0 := by omega
                rw [ite_eq_left hm1_ev]
                exact (mem_vSeg_iff (by omega)).mpr ⟨le_rfl, by omega, rfl⟩
            · -- Even `i < m - 1`: in block `b = i + 1` (odd!), wire `i` has `r = i`, `s = 0`,
              -- so it crosses to bottom row `H - 2` at `(H - 2, blockX (i + 1) + 2)`, adjacent to `(H - 1, blockX (i + 1) + 2) ∈ Outer_Bot`!
              set b := i.1 + 1
              have hb_odd : b % 2 = 1 := by omega
              have hr_eq : (wireOrder b).idxOf i.1 = i.1 := by
                by_cases hi0 : i.1 = 0
                · have hb1 : b = 1 := by omega
                  rw [hi0, hb1]; rfl
                · have hget := wireOrder_succ_getElem_last (b := i.1) (by omega)
                  have hlt_len : i.1 < (wireOrder b).length := by rw [wireOrder_length]; omega
                  have hidx_lt : (wireOrder b).idxOf i.1 < (wireOrder b).length :=
                    List.idxOf_lt_length_of_mem (mem_wireOrder_iff.mpr (by omega))
                  exact nodup_getElem_inj (wireOrder_nodup b) hidx_lt hlt_len
                    ((List.getElem_idxOf hidx_lt).trans hget.symm)
              have hxb_div : 3 * (blockX b / 3) = blockX b := by unfold blockX; omega
              have hxbn_le : blockX (b + 1) ≤ 3 * c := le_trans (blockX_mono (by omega)) hbm_c
              have := blockX_succ b
              refine ⟨(H - 2, blockX b + 2), ?_, (H - 1, blockX b + 2), ?_, ?_⟩
              · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hi_lt]
                apply List.mem_append_right; rw [List.mem_flatMap]
                refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
                have hb_odd' : (i.1 + 1) % 2 = 1 := hb_odd
                have hrb' : (wireOrder (i.1 + 1)).idxOf i.1 = i.1 := hr_eq
                simp only [Nat.add_zero, hb_odd', ↓reduceIte, wireBlockOdd, hrb', List.mem_append]
                left; right
                have hs0 : i.1 + 1 - 1 - i.1 = 0 := by omega
                have hxb_eq : blockX (i.1 + 1) = blockX b := rfl
                rw [hs0, hxb_eq, mem_vSeg_iff (by omega)]
                exact ⟨by omega, le_rfl, by omega⟩
              · rw [hBot]
                exact List.mem_append_left _ (List.mem_append_left _
                  ((mem_hSeg_iff (Nat.zero_le _)).mpr ⟨rfl, Nat.zero_le _, by omega⟩))
              · have hsub : H - 1 = (H - 2) + 1 := by omega
                rw [hsub]
                exact crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega)
      · -- `j = Outer_Right` (`j.1 = m + 2`)!
        have hRight : crossedBranchCoords t c j = vSeg (W - 1) 1 (H - 2) := by
          unfold crossedBranchCoords; dsimp only
          rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases him : i.1 = m
        · -- `Outer_Top` vs `Outer_Right`: `(0, W - 1)` adjacent to `(1, W - 1)`!
          refine ⟨(0, W - 1), ?_, (1, W - 1), ?_,
            crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega)⟩
          · unfold crossedBranchCoords; dsimp only; rw [dite_eq_right (by omega), ite_eq_left him]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              ((mem_hSeg_iff (Nat.zero_le _)).mpr ⟨rfl, Nat.zero_le _, le_rfl⟩)))
          · rw [hRight]; exact (mem_vSeg_iff (by omega)).mpr ⟨le_rfl, by omega, rfl⟩
        · by_cases him1 : i.1 = m + 1
          · -- `Outer_Bot` vs `Outer_Right`: `(H - 1, W - 1)` adjacent to `(H - 2, W - 1)`!
            refine ⟨(H - 1, W - 1), ?_, (H - 2, W - 1), ?_, ?_⟩
            · unfold crossedBranchCoords; dsimp only; rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left him1]
              exact List.mem_append_left _ (List.mem_append_left _
                ((mem_hSeg_iff (Nat.zero_le _)).mpr ⟨rfl, Nat.zero_le _, le_rfl⟩))
            · rw [hRight]; exact (mem_vSeg_iff (by omega)).mpr ⟨by omega, le_rfl, rfl⟩
            · have hsub : H - 1 = (H - 2) + 1 := by omega
              rw [hsub]
              exact (crossedGrid_adj_vert_nonseam (by omega) (by omega) (by omega)).symm
          · -- Inner wire `i < m` vs `Outer_Right`: every wire `i` reaches col `W - 2` on some row `y ∈ [1, H - 2]`!
            have hi_lt : i.1 < m := by omega
            by_cases hilast : i.1 + 1 = m
            · -- Last wire `i = m - 1`: hits `(t - 1, W - 2)` (odd) or `(t, W - 2)` (even)!
              have hi0 : i.1 ≠ 0 := by omega
              have hxbn_le : blockX (i.1 + 1) ≤ 3 * c := by rw [hilast]; exact hbm_c
              by_cases hodd : i.1 % 2 = 1
              · refine ⟨(t - 1, W - 2), ?_, (t - 1, W - 1), ?_, ?_⟩
                · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hi_lt]
                  apply List.mem_append_left; simp only [hi0, hodd, ↓reduceIte]
                  unfold newWireOdd; dsimp only; rw [ite_eq_right (by omega : ¬ i.1 + 1 < t - 3)]
                  apply List.mem_append_left; apply List.mem_append_right
                  exact (mem_hSeg_iff (by omega)).mpr ⟨rfl, by omega, le_rfl⟩
                · rw [hRight]; exact (mem_vSeg_iff (by omega)).mpr ⟨by omega, by omega, rfl⟩
                · have hstep : W - 1 = (W - 2) + 1 := by omega
                  rw [hstep]; exact crossedGrid_adj_horiz (by omega) (by omega)
              · refine ⟨(t, W - 2), ?_, (t, W - 1), ?_, ?_⟩
                · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hi_lt]
                  apply List.mem_append_left; simp only [hi0, hodd, ↓reduceIte, flipCoords, List.mem_map]
                  refine ⟨(t - 1, W - 2), ?_, Prod.ext (by omega) rfl⟩
                  unfold newWireOdd; dsimp only; rw [ite_eq_right (by omega : ¬ i.1 + 1 < t - 3)]
                  apply List.mem_append_left; apply List.mem_append_right
                  exact (mem_hSeg_iff (by omega)).mpr ⟨rfl, by omega, le_rfl⟩
                · rw [hRight]; exact (mem_vSeg_iff (by omega)).mpr ⟨by omega, by omega, rfl⟩
                · have hstep : W - 1 = (W - 2) + 1 := by omega
                  rw [hstep]; exact crossedGrid_adj_horiz (by omega) (by omega)
            · -- Wire `i < m - 1`: traverses the last block `b = m - 1` and ends at col `W - 2`!
              set b := m - 1
              have hbm_eq : b + 1 = m := by omega
              set r := (wireOrder b).idxOf i.1
              have hr_lt : r < b := by
                have := List.idxOf_lt_length_of_mem (mem_wireOrder_iff.mpr (by omega : i.1 < b))
                rw [wireOrder_length] at this; exact this
              set s := b - 1 - r
              have hxb_div : 3 * (blockX b / 3) = blockX b := by unfold blockX; omega
              have hxbn_eq : blockX (b + 1) = blockX b + 3 * b := blockX_succ b
              have hxbn_le : blockX (b + 1) ≤ 3 * c := by rw [hbm_eq]; exact hbm_c
              have h3k2_le : 3 * (blockX b / 3 + s) + 2 ≤ W - 2 := by omega
              by_cases hodd : b % 2 = 1
              · refine ⟨(H - 2 - s, W - 2), ?_, (H - 2 - s, W - 1), ?_, ?_⟩
                · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hi_lt]
                  apply List.mem_append_right; rw [List.mem_flatMap]
                  refine ⟨b - (i.1 + 1), List.mem_range.mpr (by omega), ?_⟩
                  have hbeq : i.1 + 1 + (b - (i.1 + 1)) = b := by omega
                  simp only [hbeq, hodd, ↓reduceIte, wireBlockOdd, hbm_eq, hm_def, List.mem_append]
                  right
                  exact (mem_hSeg_iff (p := (H - 2 - s, W - 2)) h3k2_le).mpr ⟨by omega, h3k2_le, le_rfl⟩
                · rw [hRight]; exact (mem_vSeg_iff (by omega)).mpr ⟨by omega, by omega, rfl⟩
                · have hstep : W - 1 = (W - 2) + 1 := by omega
                  rw [hstep]; exact crossedGrid_adj_horiz (by omega) (by omega)
              · refine ⟨(1 + s, W - 2), ?_, (1 + s, W - 1), ?_, ?_⟩
                · unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hi_lt]
                  apply List.mem_append_right; rw [List.mem_flatMap]
                  refine ⟨b - (i.1 + 1), List.mem_range.mpr (by omega), ?_⟩
                  have hbeq : i.1 + 1 + (b - (i.1 + 1)) = b := by omega
                  simp only [hbeq, hodd, ↓reduceIte, flipCoords, List.mem_map]
                  refine ⟨(H - 2 - s, W - 2), ?_, Prod.ext (by omega) rfl⟩
                  simp only [wireBlockOdd, hbm_eq, hm_def, List.mem_append]
                  right
                  exact (mem_hSeg_iff (p := (H - 2 - s, W - 2)) h3k2_le).mpr ⟨by omega, h3k2_le, le_rfl⟩
                · rw [hRight]; exact (mem_vSeg_iff (by omega)).mpr ⟨by omega, by omega, rfl⟩
                · have hstep : W - 1 = (W - 2) + 1 := by omega
                  rw [hstep]; exact crossedGrid_adj_horiz (by omega) (by omega)

/-- Private explicit version of `kt_from_crosses` exposing the branch sets `crossedBranchCoords`. -/
public theorem kt_from_crosses_explicit {t c : ℕ} (ht : 5 ≤ t)
    (hc : (t - 3) * (t - 4) / 2 ≤ c) :
    ∃ M : MinorModel, M.IsModel (completeGraph t) (crossedGrid c (2 * t)) ∧
      ∀ x : Fin t, M.branchSet x.1 =
        {v | v ∈ (crossedBranchCoords t c x).map (fun p => crossedGridVertex c p.1 p.2)} := by
  have hc' : (t - 3) * (t - 3 - 1) / 2 ≤ c := by simpa [show t - 3 - 1 = t - 4 by omega] using hc
  let B : Fin (completeGraph t).n → List ℕ := fun x =>
    (crossedBranchCoords t c x).map (fun p => crossedGridVertex c p.1 p.2)
  have hres := exists_minorModel_of_branches (G := crossedGrid c (2 * t))
    (completeGraph_isValid t) B ?_ ?_ ?_ ?_
  · exact hres
  · intro x v hv
    rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
    have h := (crossedBranchCoords_owner ht hc' x p hp).1
    exact gridVertex_lt h.1 h.2
  · intro x; exact crossedBranchCoords_connected ht hc' x
  · intro x y hne
    rw [Set.disjoint_left]
    intro v hvx hvy
    rcases List.mem_map.mp hvx with ⟨px, hpx, rfl⟩
    rcases List.mem_map.mp hvy with ⟨py, hpy, heq⟩
    have hx := crossedBranchCoords_owner ht hc' x px hpx
    have hy := crossedBranchCoords_owner ht hc' y py hpy
    have ⟨e1, e2⟩ := gridVertex_inj hy.1.2 hx.1.2 heq
    have hpeq : px = py := Prod.ext e1.symm e2.symm
    subst hpeq
    have : some x = some y := hx.2.symm.trans hy.2
    exact hne (Option.some.inj this)
  · intro j
    have he := mem_completeGraph_edges_iff.mp (List.getElem_mem j.2)
    have h1 : ((completeGraph t).edge j).1 < t := by dsimp [Graph.edge]; omega
    have h2 : ((completeGraph t).edge j).2 < t := he.2
    obtain ⟨p, hp, q, hq, hadj⟩ := crossedBranchCoords_adj ht hc'
      (i := ⟨((completeGraph t).edge j).1, h1⟩) (j := ⟨((completeGraph t).edge j).2, h2⟩) he.1
    exact ⟨h1, h2, crossedGridVertex c p.1 p.2, List.mem_map_of_mem hp,
      crossedGridVertex c q.1 q.2, List.mem_map_of_mem hq, hadj⟩

/-- **Lemma 4.2 (`[GSW]`, `lem:Kt_from_crosses`), existence part:**
For every `t ≥ 5` and `c ≥ (t - 3)(t - 4) / 2`, the crossed grid `H'_{c, 2t}` contains a
`K_t`-minor model. -/
public theorem kt_from_crosses {t c : ℕ} (ht : 5 ≤ t)
    (hc : (t - 3) * (t - 4) / 2 ≤ c) :
    ∃ M : MinorModel, M.IsModel (completeGraph t) (crossedGrid c (2 * t)) :=
  let ⟨M, hM, _⟩ := kt_from_crosses_explicit ht hc
  ⟨M, hM⟩

/-- Every branch `x < t` of `crossedBranchCoords t c` (when `t ≥ 5, c ≥ (t-3)(t-4)/2, t ≤ 3c+1`)
either hits all `3c + 1 ≥ t` columns on row `2t - 1` (`x = t - 2`) or hits at least `t` distinct
rows of `H'_{c, 2t}` (`x ≠ t - 2`). -/
public lemma crossedBranchCoords_coverage {t c : ℕ} (ht : 5 ≤ t)
    (hc : (t - 3) * (t - 4) / 2 ≤ c) (hw : t ≤ 3 * c + 1) (x : Fin t) :
    (∀ col < 3 * c + 1, (2 * t - 1, col) ∈ crossedBranchCoords t c x) ∨
    (∃ S : Finset (Fin (2 * t)), t ≤ S.card ∧
      ∀ y ∈ S, ∃ col < 3 * c + 1, (y.1, col) ∈ crossedBranchCoords t c x) := by
  have hc' : (t - 3) * (t - 3 - 1) / 2 ≤ c := by simpa [show t - 3 - 1 = t - 4 by omega] using hc
  obtain ⟨hc₀_pos, _, _, hc_pos, hbm_c⟩ := c0_bounds ht hc'
  clear hc
  set m := t - 3 with hm_def
  set W := 3 * c + 1 with hW_def
  set H := 2 * t with hH_def
  -- Helper: a consecutive interval `[lo, hi]` (`lo ≤ hi < 2*t`, `hi + 1 - lo ≥ t`) gives a `Finset (Fin (2*t))` of size `≥ t`.
  have hinterval_rows : ∀ (lo hi : ℕ), lo ≤ hi → hi < 2 * t → t ≤ hi + 1 - lo →
      (∀ y, lo ≤ y → y ≤ hi → ∃ col < W, (y, col) ∈ crossedBranchCoords t c x) →
      ∃ S : Finset (Fin (2 * t)), t ≤ S.card ∧
        ∀ y ∈ S, ∃ col < W, (y.1, col) ∈ crossedBranchCoords t c x := by
    intro lo hi hle hhi hlen hmem
    let S : Finset (Fin (2 * t)) := Finset.univ.filter (fun y => lo ≤ y.1 ∧ y.1 ≤ hi)
    refine ⟨S, ?_, fun y hy => hmem y.1 (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hy).2.2⟩
    let f : Fin t → Fin (2 * t) := fun d => ⟨lo + d.1, by omega⟩
    have hinj : Function.Injective f := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    have hsub : Finset.univ.image f ⊆ S := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨d, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f]; omega, by dsimp [f]; omega⟩
    calc t = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hinj]; simp
      _ ≤ S.card := Finset.card_le_card hsub
  by_cases hxm1 : x.1 = m + 1
  · -- `Outer_Bot`: contains the entire bottom row `(2t - 1, col)` for all `col < 3c + 1`!
    left
    intro col hcol
    unfold crossedBranchCoords; dsimp only
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hxm1]
    exact List.mem_append_left _ (List.mem_append_left _
      ((mem_hSeg_iff (Nat.zero_le _)).mpr ⟨rfl, Nat.zero_le _, by omega⟩))
  · right
    by_cases hx_lt : x.1 < m
    · by_cases hlast : x.1 + 1 = m
      · -- Last inner wire `x = m - 1`: pillar hits `t + 1` consecutive rows!
        have hx0 : x.1 ≠ 0 := by omega
        have hxpil_lt : (if t = 5 then 3 else 3 * ((t - 3) * (t - 3 - 1) / 2 - 1)) < W := by
          have hc'' : (t - 3) * (t - 3 - 1) / 2 ≤ c := hc'
          have hpos : 1 ≤ (t - 3) * (t - 3 - 1) / 2 := hc₀_pos
          generalize (t - 3) * (t - 3 - 1) / 2 = c₀ at hc'' hpos ⊢
          split_ifs <;> omega
        by_cases hodd : x.1 % 2 = 1
        · refine hinterval_rows 2 (t + 2) (by omega) (by omega) (by omega) fun y hy1 hy2 => ?_
          refine ⟨if t = 5 then 3 else 3 * ((t - 3) * (t - 3 - 1) / 2 - 1), hxpil_lt, ?_⟩
          unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hx_lt]
          apply List.mem_append_left; simp only [hx0, hodd, ↓reduceIte]
          unfold newWireOdd; dsimp only; rw [ite_eq_right (by omega : ¬ x.1 + 1 < t - 3)]
          apply List.mem_append_right; rw [ite_eq_left hw]
          exact (mem_vSeg_iff (by omega)).mpr ⟨hy1, hy2, rfl⟩
        · refine hinterval_rows (t - 3) (2 * t - 3) (by omega) (by omega) (by omega) fun y hy1 hy2 => ?_
          refine ⟨if t = 5 then 3 else 3 * ((t - 3) * (t - 3 - 1) / 2 - 1), hxpil_lt, ?_⟩
          unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hx_lt]
          apply List.mem_append_left; simp only [hx0, hodd, ↓reduceIte, flipCoords, List.mem_map]
          refine ⟨(2 * t - 1 - y, if t = 5 then 3 else 3 * ((t - 3) * (t - 3 - 1) / 2 - 1)), ?_, Prod.ext (by omega) rfl⟩
          unfold newWireOdd; dsimp only; rw [ite_eq_right (by omega : ¬ x.1 + 1 < t - 3)]
          apply List.mem_append_right; rw [ite_eq_left hw]
          exact (mem_vSeg_iff (by omega)).mpr ⟨by omega, by omega, rfl⟩
      · -- Inner wire `x < m - 1`: in block `b = m - 1`, hits all rows `[1 + r .. 2t - 2 - s]` (or flipped `[1 + s .. 2t - 2 - r]`),
        -- length `2t - 2 - (r + s) = 2t - 2 - (b - 1) = t + 3 ≥ t`!
        clear hc' hc₀_pos
        set b := m - 1
        set r := (wireOrder b).idxOf x.1
        have hr_lt : r < b := by
          have := List.idxOf_lt_length_of_mem (mem_wireOrder_iff.mpr (by omega : x.1 < b))
          rw [wireOrder_length] at this; exact this
        set s := b - 1 - r
        set k := blockX b / 3 + s
        have hxb_div : 3 * (blockX b / 3) = blockX b := by unfold blockX; omega
        have hxbn_eq : blockX (b + 1) = blockX b + 3 * b := blockX_succ b
        have hxbn_le : blockX (b + 1) ≤ 3 * c := by rw [show b + 1 = m by omega]; exact hbm_c
        have hmem_odd : ∀ y, 1 + r ≤ y → y ≤ 2 * t - 2 - s →
            ∃ col < W, (y, col) ∈ wireBlockOdd t b s (if b + 1 = m then W - 2 else blockX (b + 1)) := by
          intro y hy1 hy2
          by_cases hyt : y ≤ t - 1
          · refine ⟨3 * k + 1, by omega, ?_⟩
            simp only [wireBlockOdd, List.mem_append]; left; left; right
            exact (mem_vSeg_iff (by omega)).mpr ⟨by omega, hyt, rfl⟩
          · refine ⟨3 * k + 2, by omega, ?_⟩
            simp only [wireBlockOdd, List.mem_append]; left; right
            exact (mem_vSeg_iff (by omega)).mpr ⟨by omega, hy2, rfl⟩
        by_cases hodd : b % 2 = 1
        · refine hinterval_rows (1 + r) (2 * t - 2 - s) (by omega) (by omega) (by omega) fun y hy1 hy2 => ?_
          obtain ⟨col, hcol, hp⟩ := hmem_odd y hy1 hy2
          refine ⟨col, hcol, ?_⟩
          unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hx_lt]
          apply List.mem_append_right; rw [List.mem_flatMap]
          refine ⟨b - (x.1 + 1), List.mem_range.mpr (by omega), ?_⟩
          have hbeq : x.1 + 1 + (b - (x.1 + 1)) = b := by omega
          simpa only [hbeq, hodd, ↓reduceIte] using hp
        · refine hinterval_rows (1 + s) (2 * t - 2 - r) (by omega) (by omega) (by omega) fun y hy1 hy2 => ?_
          obtain ⟨col, hcol, hp⟩ := hmem_odd (2 * t - 1 - y) (by omega) (by omega)
          refine ⟨col, hcol, ?_⟩
          unfold crossedBranchCoords; dsimp only; rw [dite_eq_left hx_lt]
          apply List.mem_append_right; rw [List.mem_flatMap]
          refine ⟨b - (x.1 + 1), List.mem_range.mpr (by omega), ?_⟩
          have hbeq : x.1 + 1 + (b - (x.1 + 1)) = b := by omega
          simp only [hbeq, hodd, ↓reduceIte, flipCoords, List.mem_map]
          exact ⟨(2 * t - 1 - y, col), hp, Prod.ext (by omega) rfl⟩
    · clear hc' hc₀_pos
      by_cases hxm : x.1 = m
      · -- `Outer_Top`: col `0` hits rows `1 .. 2t - 2` (`2t - 2 ≥ t` rows)!
        refine hinterval_rows 1 (2 * t - 2) (by omega) (by omega) (by omega) fun y hy1 hy2 => ?_
        refine ⟨0, by omega, ?_⟩
        unfold crossedBranchCoords; dsimp only; rw [dite_eq_right hx_lt, ite_eq_left hxm]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          ((mem_vSeg_iff (by omega)).mpr ⟨hy1, hy2, rfl⟩)))
      · -- `Outer_Right`: col `W - 1` hits rows `1 .. 2t - 2` (`2t - 2 ≥ t` rows)!
        refine hinterval_rows 1 (2 * t - 2) (by omega) (by omega) (by omega) fun y hy1 hy2 => ?_
        refine ⟨W - 1, by omega, ?_⟩
        unfold crossedBranchCoords; dsimp only; rw [dite_eq_right hx_lt, ite_eq_right hxm, ite_eq_right hxm1]
        exact (mem_vSeg_iff (by omega)).mpr ⟨hy1, hy2, rfl⟩


end Wall

end MinorDecomp

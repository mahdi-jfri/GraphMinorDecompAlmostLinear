module

public import MinorDecomp.Planarity.ChordSphere
public import MinorDecomp.Planarity.SolverCorrect
public import MinorDecomp.Planarity.LRNecessity
import MinorDecomp.Wram.FastArithHook

/-!
# Embedding Construction and Reverse Left-Right Planarity Criterion

This file formalizes the embedding phase of Brandes, *The Left-Right Planarity Test*
(2009, Section 5) and proves the reverse direction of the Left-Right Planarity Criterion:

* `outBucket`, `outOrdered`: partitions the `nestingDepth`-sorted outgoing edge list `out u`
  into `R_out` (reversed), `Mid`, and `L_out` according to `side`.
* `outOrdered_rules`: under `D.IsLRPartition side` and `LowptUniform D side`, any `e_a` before
  `e_b` in `outOrdered u` satisfies the three non-crossing return-edge rules.
* `buildRotSystem`: connects DFS components via bridge tree edges from the first root `r₀`,
  orders incoming back darts around each tree edge in reverse DFS Euler order (`inR`, `inL`),
  and produces a `RotationSystem` containing `G`.
* `buildRotSystem_spec`: proves `R.Contains G`, `R.IsSphereEmbedding` (via
  `ChordSphere.sphereEmbedding_of_eulerTour`), and the size bounds
  `R.n' ≤ max G.n 2` and `R.m' ≤ G.m + max G.n 2`.
* `hasLRPartition_iff_embedsIn_sphere`: full Left-Right Planarity Criterion
  `D.HasLRPartition ↔ G.EmbedsIn 2 True`.
-/

namespace MinorDecomp.Planarity

open Solver

/-! ## 1. Child ordering `outOrdered` and the three non-crossing rules -/

section OutOrdered

variable {G : Graph}

/-- Bucket classification (`0 = R_out`, `1 = Mid`, `2 = L_out`) of an outgoing edge `e ∈ out u`
given a `nestingDepth`-sorted outgoing list `out u` and back-edge side assignment `side`. -/
@[expose] public noncomputable def outBucket (D : DfsForest G) (out : ℕ → List ℕ) (side : ℕ → Bool)
    (u e : ℕ) : ℕ :=
  match out u with
  | [] => 1
  | [_] => 1
  | e₁ :: e₂ :: _ =>
    let lam := D.lowpt e₁
    if e = e₁ ∧ lam < D.lowpt e₂ then 1
    else if ∃ b ∈ D.returnEdges e, lam < retH D b ∧ side b = true then 0
    else if ∃ b ∈ D.returnEdges e, lam < retH D b ∧ side b = false then 2
    else 1

/-- Ordered outgoing edges of vertex `u` for Brandes' embedding phase:
`R_out` (in reverse `nestingDepth` order), then `Mid`, then `L_out`. -/
@[expose] public noncomputable def outOrdered (D : DfsForest G) (out : ℕ → List ℕ) (side : ℕ → Bool)
    (u : ℕ) : List ℕ :=
  ((out u).filter (fun e => outBucket D out side u e == 0)).reverse ++
  (out u).filter (fun e => outBucket D out side u e == 1) ++
  (out u).filter (fun e => outBucket D out side u e == 2)

/-- Helper: partitioning a list by a `{0, 1, 2}`-valued key with bucket 0 reversed is a
permutation of the original list. -/
private theorem perm_partition3 {α : Type*} (l : List α) (f : α → ℕ)
    (hf : ∀ x ∈ l, f x = 0 ∨ f x = 1 ∨ f x = 2) :
    ((l.filter (fun x => f x == 0)).reverse ++
      l.filter (fun x => f x == 1) ++
      l.filter (fun x => f x == 2)).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hft : ∀ x ∈ t, f x = 0 ∨ f x = 1 ∨ f x = 2 := fun x hx => hf x (List.mem_cons_of_mem _ hx)
    have iht := ih hft
    rcases hf a (List.mem_cons_self ..) with h0 | h1 | h2
    · simp only [List.filter_cons, h0, beq_self_eq_true, ↓reduceIte,
        show (0 == 1) = false from rfl, show (0 == 2) = false from rfl,
        Bool.false_eq_true, List.reverse_cons]
      have h1 : (((t.filter (fun x => f x == 0)).reverse ++ [a]) ++
          t.filter (fun x => f x == 1) ++ t.filter (fun x => f x == 2)).Perm
          (a :: ((t.filter (fun x => f x == 0)).reverse ++
            t.filter (fun x => f x == 1) ++ t.filter (fun x => f x == 2))) := by
        simp only [List.append_assoc]
        exact List.perm_middle
      exact h1.trans (iht.cons a)
    · simp only [List.filter_cons, h1, beq_self_eq_true, ↓reduceIte,
        show (1 == 0) = false from rfl, show (1 == 2) = false from rfl,
        Bool.false_eq_true]
      have h1' : ((t.filter (fun x => f x == 0)).reverse ++
          (a :: t.filter (fun x => f x == 1)) ++ t.filter (fun x => f x == 2)).Perm
          (a :: ((t.filter (fun x => f x == 0)).reverse ++
            t.filter (fun x => f x == 1) ++ t.filter (fun x => f x == 2))) := by
        simp only [List.append_assoc]
        exact List.perm_middle
      exact h1'.trans (iht.cons a)
    · simp only [List.filter_cons, h2, beq_self_eq_true, ↓reduceIte,
        show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
        Bool.false_eq_true]
      have h1' : ((t.filter (fun x => f x == 0)).reverse ++
          t.filter (fun x => f x == 1) ++ (a :: t.filter (fun x => f x == 2))).Perm
          (a :: ((t.filter (fun x => f x == 0)).reverse ++
            t.filter (fun x => f x == 1) ++ t.filter (fun x => f x == 2))) :=
        List.perm_middle
      exact h1'.trans (iht.cons a)

public theorem outBucket_range (D : DfsForest G) (out : ℕ → List ℕ) (side : ℕ → Bool) (u e : ℕ) :
    outBucket D out side u e = 0 ∨ outBucket D out side u e = 1 ∨ outBucket D out side u e = 2 := by
  unfold outBucket
  cases out u with
  | nil => right; left; rfl
  | cons e₁ rest =>
    cases rest with
    | nil => right; left; rfl
    | cons e₂ rest' =>
      dsimp only
      split_ifs <;> simp

public theorem outOrdered_perm (D : DfsForest G) (out : ℕ → List ℕ) (side : ℕ → Bool) (u : ℕ) :
    (outOrdered D out side u).Perm (out u) :=
  perm_partition3 (out u) (outBucket D out side u) (fun e _ => outBucket_range D out side u e)

/-- Precedence in a `Nodup` list: `x` appears strictly before `y` in `l`. -/
@[expose] public def Precedes {α : Type*} (l : List α) (x y : α) : Prop :=
  ∃ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j ∧ l[i]'hi = x ∧ l[j]'hj = y

private theorem precedes_of_pairwise {α : Type*} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) {x y : α} (h : Precedes l x y) : R x y := by
  obtain ⟨i, j, hi, hj, hlt, rfl, rfl⟩ := h
  exact (List.pairwise_iff_getElem.mp hp) i j hi hj hlt

private theorem precedes_filter {α : Type*} {l : List α} {p : α → Bool} {x y : α}
    (h : Precedes (l.filter p) x y) : Precedes l x y := by
  induction l with
  | nil =>
    obtain ⟨i, _, hi, _, _⟩ := h; simp at hi
  | cons a t ih =>
    simp only [List.filter_cons] at h
    split_ifs at h with ha
    · obtain ⟨i, j, hi, hj, hlt, hxi, hyj⟩ := h
      cases i with
      | zero =>
        cases j with
        | zero => wr_omega
        | succ j' =>
          simp only [List.getElem_cons_zero] at hxi
          simp only [List.getElem_cons_succ] at hyj
          have hym : y ∈ t := (List.mem_filter.mp (hyj ▸ List.getElem_mem _)).1
          obtain ⟨k, hk, htk⟩ := List.mem_iff_getElem.mp hym
          exact ⟨0, k + 1, by simp, by simp [hk], by wr_omega, hxi, by simpa using htk⟩
      | succ i' =>
        cases j with
        | zero => wr_omega
        | succ j' =>
          simp only [List.getElem_cons_succ] at hxi hyj
          obtain ⟨i₀, j₀, hi₀, hj₀, hlt₀, hx₀, hy₀⟩ :=
            ih ⟨i', j', by simpa using hi, by simpa using hj, by wr_omega, hxi, hyj⟩
          exact ⟨i₀ + 1, j₀ + 1, by simp [hi₀], by simp [hj₀], by wr_omega,
            by simpa using hx₀, by simpa using hy₀⟩
    · obtain ⟨i₀, j₀, hi₀, hj₀, hlt₀, hx₀, hy₀⟩ := ih h
      exact ⟨i₀ + 1, j₀ + 1, by simp [hi₀], by simp [hj₀], by wr_omega,
        by simpa using hx₀, by simpa using hy₀⟩

private theorem precedes_reverse {α : Type*} {l : List α} {x y : α}
    (h : Precedes l.reverse x y) : Precedes l y x := by
  obtain ⟨i, j, hi, hj, hlt, hxi, hyj⟩ := h
  rw [List.length_reverse] at hi hj
  rw [List.getElem_reverse] at hxi hyj
  refine ⟨l.length - 1 - j, l.length - 1 - i, by wr_omega, by wr_omega, by wr_omega, hyj, hxi⟩

private theorem precedes_append {α : Type*} {l₁ l₂ : List α} {x y : α}
    (h : Precedes (l₁ ++ l₂) x y) :
    Precedes l₁ x y ∨ (x ∈ l₁ ∧ y ∈ l₂) ∨ Precedes l₂ x y := by
  obtain ⟨i, j, hi, hj, hlt, hxi, hyj⟩ := h
  rw [List.length_append] at hi hj
  by_cases hj1 : j < l₁.length
  · left
    have hi1 : i < l₁.length := by wr_omega
    rw [List.getElem_append_left hi1] at hxi
    rw [List.getElem_append_left hj1] at hyj
    exact ⟨i, j, hi1, hj1, hlt, hxi, hyj⟩
  · by_cases hi1 : i < l₁.length
    · right; left
      rw [List.getElem_append_left hi1] at hxi
      rw [List.getElem_append_right (by wr_omega)] at hyj
      exact ⟨hxi ▸ List.getElem_mem hi1, hyj ▸ List.getElem_mem (by wr_omega)⟩
    · right; right
      rw [List.getElem_append_right (by wr_omega)] at hxi
      rw [List.getElem_append_right (by wr_omega)] at hyj
      exact ⟨i - l₁.length, j - l₁.length, by wr_omega, by wr_omega, by wr_omega, hxi, hyj⟩

/-- Helper: extract bucket relationship and original `out u` order from `Precedes (outOrdered ...)`. -/
private theorem precedes_outOrdered_cases {D : DfsForest G} {out : ℕ → List ℕ} {side : ℕ → Bool}
    {u e_a e_b : ℕ} (h : Precedes (outOrdered D out side u) e_a e_b) :
    e_a ∈ out u ∧ e_b ∈ out u ∧
    let ka := outBucket D out side u e_a
    let kb := outBucket D out side u e_b
    ka ≤ kb ∧
    (ka = 0 → kb = 0 → Precedes (out u) e_b e_a) ∧
    (ka = 2 → kb = 2 → Precedes (out u) e_a e_b) := by
  unfold outOrdered at h
  wr_set L0 := ((out u).filter (fun e => outBucket D out side u e == 0)).reverse
  wr_set L1 := (out u).filter (fun e => outBucket D out side u e == 1)
  wr_set L2 := (out u).filter (fun e => outBucket D out side u e == 2)
  have hmem0 : ∀ x ∈ L0, x ∈ out u ∧ outBucket D out side u x = 0 := fun x hx => by
    have := List.mem_filter.mp (List.mem_reverse.mp hx); exact ⟨this.1, beq_iff_eq.mp this.2⟩
  have hmem1 : ∀ x ∈ L1, x ∈ out u ∧ outBucket D out side u x = 1 := fun x hx => by
    have := List.mem_filter.mp hx; exact ⟨this.1, beq_iff_eq.mp this.2⟩
  have hmem2 : ∀ x ∈ L2, x ∈ out u ∧ outBucket D out side u x = 2 := fun x hx => by
    have := List.mem_filter.mp hx; exact ⟨this.1, beq_iff_eq.mp this.2⟩
  rcases precedes_append h with h01 | ⟨h01, h2⟩ | h22
  · rcases precedes_append h01 with h00 | ⟨h0, h1⟩ | h11
    · have hrev := precedes_reverse h00
      have horig := precedes_filter hrev
      have ha := hmem0 e_a (by obtain ⟨i, _, hi, _, _, rfl, _⟩ := h00; exact List.getElem_mem hi)
      have hb := hmem0 e_b (by obtain ⟨_, j, _, hj, _, _, rfl⟩ := h00; exact List.getElem_mem hj)
      exact ⟨ha.1, hb.1, by simp [ha.2, hb.2], fun _ _ => horig, fun h0 => by wr_omega⟩
    · have ha := hmem0 e_a h0
      have hb := hmem1 e_b h1
      exact ⟨ha.1, hb.1, by simp [ha.2, hb.2], fun _ h => by wr_omega, fun h => by wr_omega⟩
    · have ha := hmem1 e_a (by obtain ⟨i, _, hi, _, _, rfl, _⟩ := h11; exact List.getElem_mem hi)
      have hb := hmem1 e_b (by obtain ⟨_, j, _, hj, _, _, rfl⟩ := h11; exact List.getElem_mem hj)
      exact ⟨ha.1, hb.1, by simp [ha.2, hb.2], fun h => by wr_omega, fun h => by wr_omega⟩
  · rcases List.mem_append.mp h01 with h0 | h1
    · have ha := hmem0 e_a h0
      have hb := hmem2 e_b h2
      exact ⟨ha.1, hb.1, by simp [ha.2, hb.2], fun _ h => by wr_omega, fun h => by wr_omega⟩
    · have ha := hmem1 e_a h1
      have hb := hmem2 e_b h2
      exact ⟨ha.1, hb.1, by simp [ha.2, hb.2], fun h => by wr_omega, fun h => by wr_omega⟩
  · have horig := precedes_filter h22
    have ha := hmem2 e_a (by obtain ⟨i, _, hi, _, _, rfl, _⟩ := h22; exact List.getElem_mem hi)
    have hb := hmem2 e_b (by obtain ⟨_, j, _, hj, _, _, rfl⟩ := h22; exact List.getElem_mem hj)
    exact ⟨ha.1, hb.1, by simp [ha.2, hb.2], fun h => by wr_omega, fun _ _ => horig⟩

/-- **The three non-crossing rules of `outOrdered`**: under `D.IsLRPartition side` and
`LowptUniform D side`, for any `e_a` strictly preceding `e_b` in `outOrdered D out side u` and
any return edges `b_a ∈ D.returnEdges e_a`, `b_b ∈ D.returnEdges e_b`:
1. Never `L` before `R`: `¬ (side b_a = false ∧ side b_b = true)`.
2. On the `R` side, return heights are non-increasing: `retH D b_b ≤ retH D b_a`.
3. On the `L` side, return heights are non-decreasing: `retH D b_a ≤ retH D b_b`. -/
public theorem outOrdered_rules (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool}
    (hlr : D.IsLRPartition side) (hunif : LowptUniform D side)
    {u e_a e_b : ℕ} (hu : u < G.n) (hprec : Precedes (outOrdered D out side u) e_a e_b)
    {b_a b_b : ℕ} (hba : b_a ∈ D.returnEdges e_a) (hbb : b_b ∈ D.returnEdges e_b) :
    (¬ (side b_a = false ∧ side b_b = true)) ∧
    (side b_a = true → side b_b = true → retH D b_b ≤ retH D b_a) ∧
    (side b_a = false → side b_b = false → retH D b_a ≤ retH D b_b) := by
  have hnd_ord : (outOrdered D out side u).Nodup :=
    (outOrdered_perm D out side u).nodup_iff.mpr (hout.nodup u hu)
  have hne_ab : e_a ≠ e_b := by
    obtain ⟨i, j, hi, hj, hlt, rfl, rfl⟩ := hprec
    intro heq
    have := (List.Nodup.getElem_inj_iff hnd_ord).mp heq
    wr_omega
  obtain ⟨hea_mem, heb_mem, hkle, hrev0, hfwd2⟩ := precedes_outOrdered_cases hprec
  obtain ⟨hea_lt, hea_src⟩ := (hout.mem_iff u hu e_a).mp hea_mem
  obtain ⟨heb_lt, heb_src⟩ := (hout.mem_iff u hu e_b).mp heb_mem
  have hba_props := D.mem_returnEdges_props hG hba
  have hbb_props := D.mem_returnEdges_props hG hbb
  have hba_ge : D.lowpt e_a ≤ retH D b_a := hba_props.2.2.2.1
  have hbb_ge : D.lowpt e_b ≤ retH D b_b := hbb_props.2.2.2.1
  -- Since `e_a ≠ e_b` are both in `out u`, `out u = e₁ :: e₂ :: rest`.
  cases hout_u : out u with
  | nil => rw [hout_u] at hea_mem; cases hea_mem
  | cons e₁ rest =>
    cases rest with
    | nil =>
      rw [hout_u] at hea_mem heb_mem
      simp only [List.mem_singleton] at hea_mem heb_mem
      exact absurd (hea_mem.trans heb_mem.symm) hne_ab
    | cons e₂ rest' =>
      wr_set lam := D.lowpt e₁
      have he₁_mem : e₁ ∈ out u := by rw [hout_u]; exact List.mem_cons_self ..
      have he₂_mem : e₂ ∈ out u := by rw [hout_u]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      obtain ⟨he₁_lt, he₁_src⟩ := (hout.mem_iff u hu e₁).mp he₁_mem
      obtain ⟨he₂_lt, he₂_src⟩ := (hout.mem_iff u hu e₂).mp he₂_mem
      have hne_12 : e₁ ≠ e₂ := by
        have hnd := hout.nodup u hu
        rw [hout_u, List.nodup_cons] at hnd
        intro heq; exact hnd.1 (heq ▸ List.mem_cons_self ..)
      have hsorted := hout.sorted u hu
      have hmin_lam : ∀ e ∈ out u, lam ≤ D.lowpt e := by
        intro e he
        rw [hout_u] at he hsorted
        rcases List.mem_cons.mp he with rfl | he'
        · exact le_rfl
        · exact (D.nestingDepth_le_props ((List.pairwise_cons.mp hsorted).1 e he')).1
      have hlam_le_a : lam ≤ D.lowpt e_a := hmin_lam e_a hea_mem
      have hlam_le_b : lam ≤ D.lowpt e_b := hmin_lam e_b heb_mem
      have hlam_le_ba : lam ≤ retH D b_a := le_trans hlam_le_a hba_props.2.2.2.1
      have hlam_le_bb : lam ≤ retH D b_b := le_trans hlam_le_b hbb_props.2.2.2.1
      -- Helper: if `e ∈ out u` is NOT uniqueMin, then there exists `e' ∈ out u` with `e' ≠ e` and `lowpt e' = lam`.
      have hex_other_lam : ∀ e ∈ out u, ¬ (e = e₁ ∧ lam < D.lowpt e₂) →
          ∃ e' ∈ out u, e' ≠ e ∧ D.lowpt e' = lam := by
        intro e _ hnot
        by_cases he1 : e = e₁
        · subst he1
          have hle12 : lam ≤ D.lowpt e₂ := hmin_lam e₂ he₂_mem
          have hge12 : ¬ lam < D.lowpt e₂ := fun h => hnot ⟨rfl, h⟩
          exact ⟨e₂, he₂_mem, hne_12.symm, by wr_omega⟩
        · exact ⟨e₁, he₁_mem, fun h => he1 h.symm, rfl⟩
      -- Helper: if `e ∈ out u` is NOT uniqueMin, all return edges of `e` with `retH > lam` have the same `side`.
      have halike_lam : ∀ e ∈ out u, ¬ (e = e₁ ∧ lam < D.lowpt e₂) →
          ∀ x ∈ D.returnEdges e, ∀ y ∈ D.returnEdges e,
            lam < retH D x → lam < retH D y → side x = side y := by
        intro e he hnot x hx y hy hgx hgy
        obtain ⟨e', he', hne', hlp'⟩ := hex_other_lam e he hnot
        obtain ⟨he_lt, he_src⟩ := (hout.mem_iff u hu e).mp he
        obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff u hu e').mp he'
        exact hlr.alike hu he_lt he'_lt he_src he'_src hne'.symm hx hy
          (hlp' ▸ hgx) (hlp' ▸ hgy)
      -- Helper: characterize `outBucket D out side u e` for `e ∈ out u` when `¬ uniqueMin`.
      have hbucket_of_gt : ∀ e ∈ out u, ¬ (e = e₁ ∧ lam < D.lowpt e₂) →
          ∀ b ∈ D.returnEdges e, lam < retH D b →
            outBucket D out side u e = if side b then 0 else 2 := by
        intro e he hnot b hb hgt
        unfold outBucket
        rw [hout_u]
        dsimp only
        cases hsb : side b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot_t : ¬ ∃ b' ∈ D.returnEdges e, lam < retH D b' ∧ side b' = true := by
            rintro ⟨b', hb', hgt', hst'⟩
            have := halike_lam e he hnot b hb b' hb' hgt hgt'
            rw [hsb, hst'] at this; cases this
          have _hex_f : ∃ b' ∈ D.returnEdges e, lam < retH D b' ∧ side b' = false := ⟨b, hb, hgt, hsb⟩
          split_ifs <;> first | rfl | exact absurd ‹_› hnot
        · simp only [↓reduceIte]
          have _hex_t : ∃ b' ∈ D.returnEdges e, lam < retH D b' ∧ side b' = true := ⟨b, hb, hgt, hsb⟩
          split_ifs <;> first | rfl | exact absurd ‹_› hnot
      -- Helper: if `outBucket = 0`, `¬ uniqueMin` and `∃ b' ∈ returnEdges e, lam < retH b' ∧ side b' = true`.
      have hbucket0_spec : ∀ e ∈ out u, outBucket D out side u e = 0 →
          ¬ (e = e₁ ∧ lam < D.lowpt e₂) ∧ ∃ b' ∈ D.returnEdges e, lam < retH D b' ∧ side b' = true := by
        intro e _ hk0
        unfold outBucket at hk0; rw [hout_u] at hk0; dsimp only at hk0
        split_ifs at hk0 with h1 h2
        exact ⟨h1, h2⟩
      have hbucket2_spec : ∀ e ∈ out u, outBucket D out side u e = 2 →
          ¬ (e = e₁ ∧ lam < D.lowpt e₂) ∧ ∃ b' ∈ D.returnEdges e, lam < retH D b' ∧ side b' = false := by
        intro e _ hk2
        unfold outBucket at hk2; rw [hout_u] at hk2; dsimp only at hk2
        split_ifs at hk2 with h1 h2 h3 <;> try wr_omega
        exact ⟨h1, h3⟩
      -- Helper: if `e = e₁ ∧ lam < D.lowpt e₂`, then every OTHER `e' ∈ out u` (`e' ≠ e₁`) has `lam < D.lowpt e'`.
      have huniq_other_gt : lam < D.lowpt e₂ → ∀ e' ∈ out u, e' ≠ e₁ → lam < D.lowpt e' := by
        intro hlt2 e' he' hne'
        rw [hout_u] at he' hsorted
        rcases List.mem_cons.mp he' with rfl | he'2
        · exact absurd rfl hne'
        · rcases List.mem_cons.mp he'2 with rfl | he'3
          · exact hlt2
          · have h23 := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 e' he'3
            exact lt_of_lt_of_le hlt2 (D.nestingDepth_le_props h23).1
      -- Helper: `LowptUniform` at `u` for `retH = lam`.
      have hunif_u : ∀ x ∈ D.returnEdges e_a, ∀ y ∈ D.returnEdges e_b,
          retH D x = lam → retH D y = lam → side x = side y := fun x hx y hy h1 h2 =>
        (lowptUniform_iff_forall hout).mp hunif u hu e₁ he₁_mem hmin_lam e_a hea_mem e_b heb_mem
          x hx y hy h1 h2
      -- Helper: `Opposite` between `e_a` and `e_b`.
      have hopp_ab : ∀ x ∈ D.returnEdges e_a, ∀ y ∈ D.returnEdges e_b,
          D.lowpt e_b < retH D x → D.lowpt e_a < retH D y → side x ≠ side y := fun x hx y hy h1 h2 =>
        hlr.opposite hu hea_lt heb_lt hea_src heb_src hne_ab hx hy h1 h2
      -- Helper: `Precedes (out u) x y` implies `nestingDepth x ≤ nestingDepth y`.
      have hprec_nd : ∀ x y, Precedes (out u) x y → D.nestingDepth x ≤ D.nestingDepth y :=
        fun _ _ hp => precedes_of_pairwise hsorted hp
      refine ⟨?_, ?_, ?_⟩
      · -- Rule 1: `¬ (side b_a = false ∧ side b_b = true)`.
        rintro ⟨hsba, hsbb⟩
        have hnot_both_lam : ¬ (retH D b_a = lam ∧ retH D b_b = lam) := by
          rintro ⟨h1, h2⟩
          have := hunif_u b_a hba b_b hbb h1 h2
          rw [hsba, hsbb] at this; cases this
        by_cases hgt_a : lam < retH D b_a
        · by_cases huniq_a : e_a = e₁ ∧ lam < D.lowpt e₂
          · -- `e_a` is uniqueMin (`bucket = 1`), so `e_b ≠ e₁` has `lam < lowpt e_b ≤ retH b_b`,
            -- giving `bucket e_b = 0`, contradicting `bucket e_a ≤ bucket e_b`!
            have hka : outBucket D out side u e_a = 1 := by
              unfold outBucket; rw [hout_u]; dsimp only
              split_ifs with h1
              · rfl
              · exact absurd huniq_a h1
            have hgt_b : lam < retH D b_b :=
              lt_of_lt_of_le (huniq_other_gt huniq_a.2 e_b heb_mem (huniq_a.1 ▸ hne_ab.symm))
                hbb_props.2.2.2.1
            have hnot_b : ¬ (e_b = e₁ ∧ lam < D.lowpt e₂) := fun h => hne_ab (huniq_a.1.trans h.1.symm)
            have hkb : outBucket D out side u e_b = 0 := by
              rw [hbucket_of_gt e_b heb_mem hnot_b b_b hbb hgt_b, hsbb]; rfl
            wr_omega
          · -- `e_a` is not uniqueMin, so `bucket e_a = 2`, hence `bucket e_b = 2`.
            have hka : outBucket D out side u e_a = 2 := by
              rw [hbucket_of_gt e_a hea_mem huniq_a b_a hba hgt_a, hsba]; rfl
            have hkb : outBucket D out side u e_b = 2 := by
              rcases outBucket_range D out side u e_b with h | h | h <;> wr_omega
            obtain ⟨hnot_b, b_b', hbb', hgt_b', hsb'⟩ := hbucket2_spec e_b heb_mem hkb
            have hret_b : retH D b_b = lam := by
              by_contra hne_lam
              have hgt_b : lam < retH D b_b := by wr_omega
              have := halike_lam e_b heb_mem hnot_b b_b hbb b_b' hbb' hgt_b hgt_b'
              rw [hsbb, hsb'] at this; cases this
            have hlp_b : D.lowpt e_b = lam := by have := hbb_props.2.2.2.1; wr_omega
            have hlp_a : D.lowpt e_a = lam := by
              have hnd := hprec_nd e_a e_b (hfwd2 hka hkb)
              have := (D.nestingDepth_le_props hnd).1; wr_omega
            exact hopp_ab b_a hba b_b' hbb' (hlp_b ▸ hgt_a) (hlp_a ▸ hgt_b') (by rw [hsba, hsb'])
        · -- `retH b_a = lam`, hence `lam < retH b_b`.
          have hret_a : retH D b_a = lam := by wr_omega
          have hgt_b : lam < retH D b_b := by wr_omega
          by_cases huniq_b : e_b = e₁ ∧ lam < D.lowpt e₂
          · have := huniq_other_gt huniq_b.2 e_a hea_mem (huniq_b.1 ▸ hne_ab)
            have := hba_props.2.2.2.1; wr_omega
          · have hkb : outBucket D out side u e_b = 0 := by
              rw [hbucket_of_gt e_b heb_mem huniq_b b_b hbb hgt_b, hsbb]; rfl
            have hka : outBucket D out side u e_a = 0 := by wr_omega
            obtain ⟨_, b_a', hba', hgt_a', hsa'⟩ := hbucket0_spec e_a hea_mem hka
            have hlp_a : D.lowpt e_a = lam := by have := hba_props.2.2.2.1; wr_omega
            have hlp_b : D.lowpt e_b = lam := by
              have hnd := hprec_nd e_b e_a (hrev0 hka hkb)
              have := (D.nestingDepth_le_props hnd).1; wr_omega
            exact hopp_ab b_a' hba' b_b hbb (hlp_b ▸ hgt_a') (hlp_a ▸ hgt_b) (by rw [hsa', hsbb])
      · -- Rule 2: `side b_a = true → side b_b = true → retH D b_b ≤ retH D b_a`.
        intro hsba hsbb
        by_contra hlt_ab
        push Not at hlt_ab
        have hgt_b : lam < retH D b_b := by wr_omega
        by_cases huniq_b : e_b = e₁ ∧ lam < D.lowpt e₂
        · have hlp_a_gt : lam < D.lowpt e_a :=
            huniq_other_gt huniq_b.2 e_a hea_mem (huniq_b.1 ▸ hne_ab)
          have hlp_b : D.lowpt e_b = lam := by rw [huniq_b.1]
          exact hopp_ab b_a hba b_b hbb
            (by have := hba_props.2.2.2.1; wr_omega)
            (by have := hba_props.2.2.2.1; wr_omega)
            (by rw [hsba, hsbb])
        · have hkb : outBucket D out side u e_b = 0 := by
            rw [hbucket_of_gt e_b heb_mem huniq_b b_b hbb hgt_b, hsbb]; rfl
          have hka : outBucket D out side u e_a = 0 := by wr_omega
          obtain ⟨hnot_a, b_a', hba', hgt_a', hsa'⟩ := hbucket0_spec e_a hea_mem hka
          have hnd_ba := hprec_nd e_b e_a (hrev0 hka hkb)
          have hlp_le : D.lowpt e_b ≤ D.lowpt e_a := (D.nestingDepth_le_props hnd_ba).1
          by_cases hlt_ba : D.lowpt e_b < retH D b_a
          · exact hopp_ab b_a hba b_b hbb hlt_ba (by have := hba_props.2.2.2.1; wr_omega)
              (by rw [hsba, hsbb])
          · have heq_lp : D.lowpt e_b = D.lowpt e_a := by have := hba_props.2.2.2.1; wr_omega
            have heq_a : D.lowpt e_a = retH D b_a := by have := hba_props.2.2.2.1; wr_omega
            by_cases hlam_eq : D.lowpt e_a = lam
            · exact hopp_ab b_a' hba' b_b hbb (by wr_omega) (by wr_omega) (by rw [hsa', hsbb])
            · have hlp2_b : D.lowpt2 e_b < D.height (D.edgeSrc e_b) :=
                lowpt2_lt_of_returnEdge_gt hG hbb (by wr_omega)
              have hlp2_a : D.lowpt2 e_a < D.height (D.edgeSrc e_a) :=
                (D.nestingDepth_le_props hnd_ba).2 heq_lp hlp2_b
              obtain ⟨b_a2, hba2, hba2_h, hba2_gt⟩ := D.exists_returnEdge_lowpt2 hlp2_a
              have hsa2 : side b_a2 = true := by
                have := halike_lam e_a hea_mem hnot_a b_a2 hba2 b_a hba
                  (by unfold retH; wr_omega) (by wr_omega)
                rw [this, hsba]
              exact hopp_ab b_a2 hba2 b_b hbb (by unfold retH; wr_omega) (by wr_omega)
                (by rw [hsa2, hsbb])
      · -- Rule 3: `side b_a = false → side b_b = false → retH D b_a ≤ retH D b_b`.
        intro hsba hsbb
        by_contra hlt_ba
        push Not at hlt_ba
        have hgt_a : lam < retH D b_a := by wr_omega
        by_cases huniq_a : e_a = e₁ ∧ lam < D.lowpt e₂
        · have hlp_b_gt : lam < D.lowpt e_b :=
            huniq_other_gt huniq_a.2 e_b heb_mem (huniq_a.1 ▸ hne_ab.symm)
          have hlp_a : D.lowpt e_a = lam := by rw [huniq_a.1]
          exact hopp_ab b_a hba b_b hbb
            (by have := hbb_props.2.2.2.1; wr_omega)
            (by have := hbb_props.2.2.2.1; wr_omega)
            (by rw [hsba, hsbb])
        · have hka : outBucket D out side u e_a = 2 := by
            rw [hbucket_of_gt e_a hea_mem huniq_a b_a hba hgt_a, hsba]; rfl
          have hkb : outBucket D out side u e_b = 2 := by
            rcases outBucket_range D out side u e_b with h | h | h <;> wr_omega
          obtain ⟨hnot_b, b_b', hbb', hgt_b', hsb'⟩ := hbucket2_spec e_b heb_mem hkb
          have hnd_ab := hprec_nd e_a e_b (hfwd2 hka hkb)
          have hlp_le : D.lowpt e_a ≤ D.lowpt e_b := (D.nestingDepth_le_props hnd_ab).1
          by_cases hlt_ab : D.lowpt e_a < retH D b_b
          · exact hopp_ab b_a hba b_b hbb (by have := hbb_props.2.2.2.1; wr_omega) hlt_ab
              (by rw [hsba, hsbb])
          · have heq_lp : D.lowpt e_a = D.lowpt e_b := by have := hbb_props.2.2.2.1; wr_omega
            have heq_b : D.lowpt e_b = retH D b_b := by have := hbb_props.2.2.2.1; wr_omega
            by_cases hlam_eq : D.lowpt e_b = lam
            · exact hopp_ab b_a hba b_b' hbb' (by wr_omega) (by wr_omega) (by rw [hsba, hsb'])
            · have hlp2_a : D.lowpt2 e_a < D.height (D.edgeSrc e_a) :=
                lowpt2_lt_of_returnEdge_gt hG hba (by wr_omega)
              have hlp2_b : D.lowpt2 e_b < D.height (D.edgeSrc e_b) :=
                (D.nestingDepth_le_props hnd_ab).2 heq_lp hlp2_a
              obtain ⟨b_b2, hbb2, hbb2_h, hbb2_gt⟩ := D.exists_returnEdge_lowpt2 hlp2_b
              have hsb2 : side b_b2 = false := by
                have := halike_lam e_b heb_mem hnot_b b_b2 hbb2 b_b hbb
                  (by unfold retH; wr_omega) (by wr_omega)
                rw [this, hsbb]
              exact hopp_ab b_a hba b_b2 hbb2 (by wr_omega) (by unfold retH; wr_omega)
                (by rw [hsba, hsb2])

end OutOrdered

/-! ## 2. Extended DFS tree, rotation system construction, and augmented Euler tour -/

section EmbedConstruction

/-- Trivial 2-vertex, 1-added-edge spherical rotation system for graphs with `G.n ≤ 1`. -/
@[expose] public def trivialRotSystem : RotationSystem where
  n' := 2
  m' := 1
  ends := [(0, 1)]
  isOrig := [false]
  rot := [[0], [1]]

public theorem trivialRotSystem_spec {G : Graph} (hG : G.IsSimple) (hn : G.n ≤ 1) :
    trivialRotSystem.Contains G ∧ trivialRotSystem.IsSphereEmbedding ∧
      trivialRotSystem.n' ≤ max G.n 2 ∧ trivialRotSystem.m' ≤ G.m + max G.n 2 := by
  have hm0 : G.m = 0 := by
    by_contra hpos
    have hlt : 0 < G.m := Nat.pos_of_ne_zero hpos
    have hmem : G.edge ⟨0, hlt⟩ ∈ G.edges := List.getElem_mem hlt
    have hv := hG.1 _ hmem
    have hne := hG.2.1 _ hmem
    wr_omega
  have hC : trivialRotSystem.Contains G := by
    refine ⟨by dsimp [trivialRotSystem]; wr_omega, by dsimp [trivialRotSystem]; wr_omega, ?_, ?_⟩
    · intro j; exact absurd j.2 (by wr_omega)
    · intro e he
      have : e = 0 := by dsimp [trivialRotSystem] at he; wr_omega
      subst this; simp [trivialRotSystem, hm0]
  have hV : trivialRotSystem.IsValid := by
    refine ⟨by decide, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro e he; simp [trivialRotSystem] at he; subst he; decide
    · intro u hu; dsimp [trivialRotSystem] at hu; interval_cases u <;> decide
    · intro u hu d hd; dsimp [trivialRotSystem] at hu; interval_cases u <;> simp [trivialRotSystem] at hd <;> subst hd <;> decide
    · decide
  have hS : trivialRotSystem.IsSphereEmbedding := by
    refine sphereEmbedding_of_eulerTour trivialRotSystem hV (by decide) ?_ [0, 1] (by decide)
      id (fun _ => rfl) (fun a b h1 h2 _ => by dsimp at h2; wr_omega) ?_ 0 (by decide) ?_
    · intro u hu v hv
      dsimp [trivialRotSystem] at hu hv
      have h01 : Relation.ReflTransGen (fun a b => ∃ e < 1,
          trivialRotSystem.ends.getD e (0, 0) = (a, b) ∨
          trivialRotSystem.ends.getD e (0, 0) = (b, a)) 0 1 :=
        Relation.ReflTransGen.single ⟨0, by wr_omega, Or.inl rfl⟩
      have h10 : Relation.ReflTransGen (fun a b => ∃ e < 1,
          trivialRotSystem.ends.getD e (0, 0) = (a, b) ∨
          trivialRotSystem.ends.getD e (0, 0) = (b, a)) 1 0 :=
        Relation.ReflTransGen.single ⟨0, by wr_omega, Or.inr rfl⟩
      interval_cases u <;> interval_cases v
      · exact Relation.ReflTransGen.refl
      · exact h01
      · exact h10
      · exact Relation.ReflTransGen.refl
    · intro i; fin_cases i <;> decide
    · have : IsEmpty { i : Fin (2 * trivialRotSystem.m') // id i ≠ i } := ⟨fun ⟨_, h⟩ => h rfl⟩
      exact Nat.card_eq_zero.mpr (Or.inl this)
  exact ⟨hC, hS, by dsimp [trivialRotSystem]; wr_omega, by dsimp [trivialRotSystem]; wr_omega⟩

/-- The list of DFS roots (`parentEdge v = none`) in increasing vertex order. -/
@[expose] public def dfsRoots (G : Graph) (D : DfsForest G) : List ℕ :=
  (List.range G.n).filter fun v => D.parentEdge v == none

/-- The first DFS root (or `0` if none). -/
@[expose] public def primaryRoot (G : Graph) (D : DfsForest G) : ℕ :=
  (dfsRoots G D).headD 0

/-- Extra DFS roots (all roots other than `primaryRoot`), connected to `primaryRoot` by bridge
tree edges. -/
@[expose] public def extraRoots (G : Graph) (D : DfsForest G) : List ℕ :=
  (dfsRoots G D).tail

/-- Extended edge count `G.m + (extraRoots G D).length`. -/
@[expose] public def extM (G : Graph) (D : DfsForest G) : ℕ :=
  G.m + (extraRoots G D).length

/-- Extended `isTree` predicate: original tree edges plus all added bridge edges (`e ≥ G.m`). -/
@[expose] public def extIsTree (G : Graph) (D : DfsForest G) (e : ℕ) : Bool :=
  if e < G.m then D.isTree e else true

/-- Extended edge source: `D.edgeSrc e` for original edges, `primaryRoot G D` for bridges. -/
@[expose] public def extSrc (G : Graph) (D : DfsForest G) (e : ℕ) : ℕ :=
  if e < G.m then D.edgeSrc e else primaryRoot G D

/-- Extended edge target: `D.edgeDst e` for original edges, `extraRoots[e - G.m]` for bridges. -/
@[expose] public def extDst (G : Graph) (D : DfsForest G) (e : ℕ) : ℕ :=
  if e < G.m then D.edgeDst e else (extraRoots G D).getD (e - G.m) 0

/-- Endpoints list of the extended graph: first `G.m` edges are oriented by `D` (`(edgeSrc e, edgeDst e)`),
followed by the bridge edges from `primaryRoot G D` to each extra root. -/
@[expose] public def extEnds (G : Graph) (D : DfsForest G) : List (ℕ × ℕ) :=
  (List.range G.m).map (fun e => (D.edgeSrc e, D.edgeDst e)) ++
  (extraRoots G D).map (fun r => (primaryRoot G D, r))

/-- `isOrig` flags for the extended graph. -/
@[expose] public def extIsOrig (G : Graph) (D : DfsForest G) : List Bool :=
  List.replicate G.m true ++ List.replicate (extraRoots G D).length false

/-- Outgoing dart of oriented edge `e`: always `2 * e`, with `origin (outDart e) = extSrc e`. -/
@[expose] public def outDart (_G : Graph) (_D : DfsForest _G) (e : ℕ) : ℕ :=
  2 * e

/-- Incoming dart of oriented edge `e`: `twin (outDart e) = 2 * e + 1`, with `origin (inDart e) = extDst e`. -/
@[expose] public def inDart (G : Graph) (D : DfsForest G) (e : ℕ) : ℕ :=
  twin (outDart G D e)

/-- Bridge edge IDs leaving `primaryRoot G D`. -/
@[expose] public def bridgeEdges (G : Graph) (D : DfsForest G) : List ℕ :=
  (List.range (extraRoots G D).length).map (G.m + ·)

/-- Extended ordered outgoing edge list at vertex `u`. -/
@[expose] public noncomputable def outExt (G : Graph) (D : DfsForest G) (out : ℕ → List ℕ)
    (side : ℕ → Bool) (u : ℕ) : List ℕ :=
  if u = primaryRoot G D then outOrdered D out side u ++ bridgeEdges G D
  else outOrdered D out side u

/-- Extended incoming tree edge of vertex `v` (`none` only for `primaryRoot G D`). -/
@[expose] public def extParentEdge (G : Graph) (D : DfsForest G) (v : ℕ) : Option ℕ :=
  match D.parentEdge v with
  | some e => some e
  | none =>
    match (extraRoots G D).idxOf? v with
    | some j => some (G.m + j)
    | none => none

/-- Extended depth from `primaryRoot G D`. -/
@[expose] public def extDepth (G : Graph) (D : DfsForest G) (v : ℕ) : ℕ :=
  if D.root v = primaryRoot G D then D.height v else D.height v + 1

/-- DFS Euler order of back edges in the extended subtree of `u` (using `fuel` for recursion). -/
@[expose] public noncomputable def backOrderAux (G : Graph) (D : DfsForest G) (out : ℕ → List ℕ)
    (side : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, u =>
    (outExt G D out side u).flatMap fun e =>
      if extIsTree G D e then backOrderAux G D out side fuel (extDst G D e) else [e]

/-- DFS Euler order of back edges in the extended subtree of `u`. -/
@[expose] public noncomputable def backOrder (G : Graph) (D : DfsForest G) (out : ℕ → List ℕ)
    (side : ℕ → Bool) (u : ℕ) : List ℕ :=
  backOrderAux G D out side (G.n + 1 - extDepth G D u) u

/-- Incoming `R`-side back darts placed immediately before tree edge `c` at `extSrc c`. -/
@[expose] public noncomputable def inR (G : Graph) (D : DfsForest G) (out : ℕ → List ℕ)
    (side : ℕ → Bool) (c : ℕ) : List ℕ :=
  ((backOrder G D out side (extDst G D c)).reverse.filter
    (fun b => D.edgeDst b == extSrc G D c && side b == true)).map (inDart G D)

/-- Incoming `L`-side back darts placed immediately after tree edge `c` at `extSrc c`. -/
@[expose] public noncomputable def inL (G : Graph) (D : DfsForest G) (out : ℕ → List ℕ)
    (side : ℕ → Bool) (c : ℕ) : List ℕ :=
  ((backOrder G D out side (extDst G D c)).reverse.filter
    (fun b => D.edgeDst b == extSrc G D c && side b == false)).map (inDart G D)

/-- Rotation-list segment contributed by outgoing edge `e` at its source vertex. -/
@[expose] public noncomputable def edgeRot (G : Graph) (D : DfsForest G) (out : ℕ → List ℕ)
    (side : ℕ → Bool) (e : ℕ) : List ℕ :=
  if extIsTree G D e then
    inR G D out side e ++ [outDart G D e] ++ inL G D out side e
  else
    [outDart G D e]

/-- Cyclic rotation list at vertex `u < G.n` in the extended graph. -/
@[expose] public noncomputable def rotAt (G : Graph) (D : DfsForest G) (out : ℕ → List ℕ)
    (side : ℕ → Bool) (u : ℕ) : List ℕ :=
  (match extParentEdge G D u with | none => [] | some p => [inDart G D p]) ++
  (outExt G D out side u).flatMap (edgeRot G D out side)

/-- Brandes' spherical `RotationSystem` built from `(D, out, side)`. -/
@[expose] public noncomputable def buildRotSystem (G : Graph) (D : DfsForest G) (out : ℕ → List ℕ)
    (side : ℕ → Bool) : RotationSystem :=
  if G.n ≤ 1 then trivialRotSystem
  else
    { n' := G.n
      m' := extM G D
      ends := extEnds G D
      isOrig := extIsOrig G D
      rot := (List.range G.n).map (rotAt G D out side) }

/-- Augmented Euler tour of the extended subtree of `u` (using `fuel` for recursion). -/
@[expose] public noncomputable def tourSubtreeAux (G : Graph) (D : DfsForest G) (out : ℕ → List ℕ)
    (side : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, u =>
    (outExt G D out side u).flatMap fun e =>
      if extIsTree G D e then
        inR G D out side e ++ [outDart G D e] ++
          tourSubtreeAux G D out side fuel (extDst G D e) ++
          [inDart G D e] ++ inL G D out side e
      else
        [outDart G D e]

/-- Augmented Euler tour of the extended subtree of `u`. -/
@[expose] public noncomputable def tourSubtree (G : Graph) (D : DfsForest G) (out : ℕ → List ℕ)
    (side : ℕ → Bool) (u : ℕ) : List ℕ :=
  tourSubtreeAux G D out side (G.n + 1 - extDepth G D u) u

/-- Block of an outgoing edge `e` inside `tourSubtree (extSrc e)`. -/
@[expose] public noncomputable def edgeBlock (G : Graph) (D : DfsForest G) (out : ℕ → List ℕ)
    (side : ℕ → Bool) (e : ℕ) : List ℕ :=
  if extIsTree G D e then
    inR G D out side e ++ [outDart G D e] ++
      tourSubtree G D out side (extDst G D e) ++
      [inDart G D e] ++ inL G D out side e
  else
    [outDart G D e]

end EmbedConstruction

/-! ## 3. Structural properties of the extended DFS tree -/

section ExtTreeProps

variable {G : Graph}

public theorem dfsRoots_nodup (G : Graph) (D : DfsForest G) : (dfsRoots G D).Nodup :=
  List.Nodup.filter _ List.nodup_range

public theorem mem_dfsRoots {D : DfsForest G} {v : ℕ} :
    v ∈ dfsRoots G D ↔ v < G.n ∧ D.parentEdge v = none := by
  simp [dfsRoots]

public theorem dfsRoots_ne_nil {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n) :
    dfsRoots G D ≠ [] := by
  obtain ⟨hr_lt, hr_none, _⟩ := D.root_spec hG hn
  intro hnil
  have : D.root 0 ∈ dfsRoots G D := mem_dfsRoots.mpr ⟨hr_lt, hr_none⟩
  rw [hnil] at this; cases this

public theorem primaryRoot_cons {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n) :
    dfsRoots G D = primaryRoot G D :: extraRoots G D := by
  have hne := dfsRoots_ne_nil (D := D) hG hn
  cases hr : dfsRoots G D with
  | nil => exact absurd hr hne
  | cons r₀ rs => simp [primaryRoot, extraRoots, hr]

public theorem primaryRoot_spec {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n) :
    primaryRoot G D < G.n ∧ D.parentEdge (primaryRoot G D) = none ∧
    primaryRoot G D ∉ extraRoots G D := by
  have hcons := primaryRoot_cons (D := D) hG hn
  have hnd := dfsRoots_nodup G D
  rw [hcons, List.nodup_cons] at hnd
  have hm := mem_dfsRoots.mp (hcons ▸ List.mem_cons_self ..)
  exact ⟨hm.1, hm.2, hnd.1⟩

public theorem mem_extraRoots {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n) {v : ℕ} :
    v ∈ extraRoots G D ↔ v < G.n ∧ D.parentEdge v = none ∧ v ≠ primaryRoot G D := by
  have hcons := primaryRoot_cons (D := D) hG hn
  have hnd := dfsRoots_nodup G D
  rw [hcons, List.nodup_cons] at hnd
  constructor
  · intro hv
    have hm := mem_dfsRoots.mp (hcons ▸ List.mem_cons_of_mem _ hv)
    exact ⟨hm.1, hm.2, fun h => hnd.1 (h ▸ hv)⟩
  · rintro ⟨hv, hpe, hne⟩
    have hm := mem_dfsRoots.mpr ⟨hv, hpe⟩
    rw [hcons, List.mem_cons] at hm
    rcases hm with rfl | hv'
    · exact absurd rfl hne
    · exact hv'

public theorem extraRoots_nodup {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n) :
    (extraRoots G D).Nodup := by
  have hnd := dfsRoots_nodup G D
  rw [primaryRoot_cons hG hn, List.nodup_cons] at hnd
  exact hnd.2

public theorem extraRoots_length_lt {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n) :
    (extraRoots G D).length < G.n := by
  have hlen : (dfsRoots G D).length ≤ G.n := by
    have := List.length_filter_le (fun v => D.parentEdge v == none) (List.range G.n)
    simpa [dfsRoots] using this
  have hcons := primaryRoot_cons (D := D) hG hn
  rw [hcons, List.length_cons] at hlen
  wr_omega

public theorem extDepth_lt {D : DfsForest G} (hG : G.IsSimple) (_hn : 0 < G.n) {v : ℕ}
    (hv : v < G.n) : extDepth G D v ≤ G.n := by
  unfold extDepth
  have hh := D.height_lt_n hG hv
  split_ifs <;> wr_omega

public theorem extEdge_props {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n)
    {e : ℕ} (he : e < extM G D) :
    extSrc G D e < G.n ∧ extDst G D e < G.n ∧ extSrc G D e ≠ extDst G D e ∧
    (extEnds G D).getD e (0, 0) = (extSrc G D e, extDst G D e) := by
  have hpr := primaryRoot_spec (D := D) hG hn
  by_cases hlt : e < G.m
  · have het := D.edge_lt hG hlt
    refine ⟨by simp [extSrc, hlt, het.1], by simp [extDst, hlt, het.2.1],
      by simp [extSrc, extDst, hlt, het.2.2], ?_⟩
    unfold extEnds
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_map, List.length_range]; wr_omega),
      List.getElem_append_left (by simp [hlt])]
    simp [extSrc, extDst, hlt]
  · have hj : e - G.m < (extraRoots G D).length := by unfold extM at he; wr_omega
    have hmem : (extraRoots G D).getD (e - G.m) 0 ∈ extraRoots G D := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hex := (mem_extraRoots hG hn).mp hmem
    refine ⟨by simp [extSrc, hlt, hpr.1], by simp only [extDst, hlt, ↓reduceIte]; exact hex.1,
      by simp only [extSrc, extDst, hlt, ↓reduceIte]; exact hex.2.2.symm, ?_⟩
    unfold extEnds
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_map, List.length_range]; unfold extM at he; wr_omega),
      List.getElem_append_right (by simp; wr_omega)]
    simp only [List.getElem_map, List.length_map, List.length_range, extSrc, extDst, hlt, ↓reduceIte]
    change (primaryRoot G D, (extraRoots G D)[e - G.m]'hj) =
      (primaryRoot G D, (extraRoots G D).getD (e - G.m) 0)
    rw [List.getD_eq_getElem _ _ hj]

public theorem extTree_depth_succ {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n)
    {e : ℕ} (he : e < extM G D) (ht : extIsTree G D e = true) :
    extDepth G D (extDst G D e) = extDepth G D (extSrc G D e) + 1 := by
  by_cases hlt : e < G.m
  · simp only [extIsTree, hlt, ↓reduceIte] at ht
    simp only [extSrc, extDst, hlt, ↓reduceIte, extDepth]
    have hsucc := D.tree_height_succ hG hlt ht
    have hdst_lt := (D.edge_lt hG hlt).2.1
    have hpar : IsParent D.parentEdge D.edgeSrc (D.edgeSrc e) (D.edgeDst e) :=
      ⟨e, D.tree_parent e hlt ht, rfl⟩
    have hrt : D.root (D.edgeSrc e) = D.root (D.edgeDst e) :=
      D.root_eq_of_anc hG hdst_lt (Relation.ReflTransGen.single hpar)
    rw [hrt]; split_ifs <;> wr_omega
  · have hj : e - G.m < (extraRoots G D).length := by unfold extM at he; wr_omega
    have hmem : (extraRoots G D).getD (e - G.m) 0 ∈ extraRoots G D := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    obtain ⟨hr_lt, hr_none, hr_ne⟩ := (mem_extraRoots hG hn).mp hmem
    have hpr := primaryRoot_spec (D := D) hG hn
    have hpr_h : D.height (primaryRoot G D) = 0 := by
      have hs := D.parentEdge_spec (primaryRoot G D) hpr.1; rw [hpr.2.1] at hs; exact hs
    have hr_h : D.height ((extraRoots G D).getD (e - G.m) 0) = 0 := by
      have hs := D.parentEdge_spec _ hr_lt; rw [hr_none] at hs; exact hs
    have hpr_rt : D.root (primaryRoot G D) = primaryRoot G D := by
      unfold DfsForest.root; rw [hpr_h]; rfl
    have hr_rt : D.root ((extraRoots G D).getD (e - G.m) 0) = (extraRoots G D).getD (e - G.m) 0 := by
      unfold DfsForest.root; rw [hr_h]; rfl
    simp only [extSrc, extDst, hlt, ↓reduceIte, extDepth, hpr_rt, hr_rt, hr_ne, ↓reduceIte,
      hpr_h, hr_h]

public theorem outExt_mem_iff {D : DfsForest G} {out : ℕ → List ℕ} (hout : OutSorted G D out)
    {side : ℕ → Bool} (_hG : G.IsSimple) (_hn : 0 < G.n) {u : ℕ} (hu : u < G.n) (e : ℕ) :
    e ∈ outExt G D out side u ↔ e < extM G D ∧ extSrc G D e = u := by
  unfold outExt
  split_ifs with hpr
  · subst hpr
    simp only [List.mem_append, (outOrdered_perm D out side _).mem_iff, hout.mem_iff _ hu,
      bridgeEdges, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨hlt, hsrc⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨by unfold extM; wr_omega, by simp [extSrc, hlt, hsrc]⟩
      · exact ⟨by unfold extM; wr_omega, by simp [extSrc, show ¬ (G.m + j < G.m) by wr_omega]⟩
    · rintro ⟨hlt, hsrc⟩
      by_cases hm : e < G.m
      · left; exact ⟨hm, by simpa [extSrc, hm] using hsrc⟩
      · right; refine ⟨e - G.m, by unfold extM at hlt; wr_omega, by wr_omega⟩
  · simp only [(outOrdered_perm D out side _).mem_iff, hout.mem_iff _ hu]
    constructor
    · rintro ⟨hlt, hsrc⟩
      exact ⟨by unfold extM; wr_omega, by simp [extSrc, hlt, hsrc]⟩
    · rintro ⟨hlt, hsrc⟩
      by_cases hm : e < G.m
      · exact ⟨hm, by simpa [extSrc, hm] using hsrc⟩
      · simp [extSrc, hm] at hsrc; exact absurd hsrc.symm hpr

public theorem outExt_nodup {D : DfsForest G} {out : ℕ → List ℕ} (hout : OutSorted G D out)
    {side : ℕ → Bool} {u : ℕ} (hu : u < G.n) : (outExt G D out side u).Nodup := by
  unfold outExt
  have hnd1 : (outOrdered D out side u).Nodup :=
    (outOrdered_perm D out side u).nodup_iff.mpr (hout.nodup u hu)
  split_ifs with hpr
  · rw [List.nodup_append]
    refine ⟨hnd1, ?_, fun a ha b hb => ?_⟩
    · exact List.Nodup.map (fun _ _ h => by wr_omega) List.nodup_range
    · have ha_lt := ((hout.mem_iff u hu a).mp ((outOrdered_perm D out side u).mem_iff.mp ha)).1
      simp only [bridgeEdges, List.mem_map, List.mem_range] at hb
      obtain ⟨j, _, rfl⟩ := hb; wr_omega
  · exact hnd1

public theorem extParentEdge_spec {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n)
    {v : ℕ} (hv : v < G.n) :
    match extParentEdge G D v with
    | none => v = primaryRoot G D
    | some e => e < extM G D ∧ extIsTree G D e = true ∧ extDst G D e = v := by
  unfold extParentEdge
  have hs := D.parentEdge_spec v hv
  cases hpe : D.parentEdge v with
  | some e =>
    rw [hpe] at hs
    exact ⟨by unfold extM; wr_omega, by simp [extIsTree, hs.1, hs.2.1], by simp [extDst, hs.1, hs.2.2.1]⟩
  | none =>
    by_cases hpr : v = primaryRoot G D
    · have hnot : v ∉ extraRoots G D := hpr ▸ (primaryRoot_spec hG hn).2.2
      rw [List.idxOf?_eq_none_iff.mpr hnot]
      exact hpr
    · have hmem : v ∈ extraRoots G D := (mem_extraRoots hG hn).mpr ⟨hv, hpe, hpr⟩
      have hne : (extraRoots G D).idxOf? v ≠ none := fun h => (List.idxOf?_eq_none_iff.mp h) hmem
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
      rw [hj]
      have hjs := List.idxOf?_eq_some_iff.mp hj
      refine ⟨by have := hjs.1; unfold extM; wr_omega, by simp [extIsTree, show ¬ (G.m + j < G.m) by wr_omega], ?_⟩
      simp only [extDst, show ¬ (G.m + j < G.m) by wr_omega, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ hjs.1]; exact hjs.2.1

public theorem extTree_parent {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n)
    {e : ℕ} (he : e < extM G D) (ht : extIsTree G D e = true) :
    extParentEdge G D (extDst G D e) = some e := by
  unfold extParentEdge
  by_cases hlt : e < G.m
  · simp only [extIsTree, hlt, ↓reduceIte] at ht
    simp only [extDst, hlt, ↓reduceIte]
    rw [D.tree_parent e hlt ht]
  · simp only [extDst, hlt, ↓reduceIte]
    have hj : e - G.m < (extraRoots G D).length := by unfold extM at he; wr_omega
    have hmem : (extraRoots G D).getD (e - G.m) 0 ∈ extraRoots G D := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hpe := ((mem_extraRoots hG hn).mp hmem).2.1
    rw [hpe]
    have hget : (extraRoots G D).getD (e - G.m) 0 = (extraRoots G D)[e - G.m]'hj :=
      List.getD_eq_getElem _ _ hj
    have hidx : (extraRoots G D).idxOf? ((extraRoots G D).getD (e - G.m) 0) = some (e - G.m) := by
      rw [hget, List.idxOf?_eq_some_iff]
      refine ⟨hj, rfl, fun k hk heq => ?_⟩
      have := (List.Nodup.getElem_inj_iff (extraRoots_nodup hG hn)).mp heq
      wr_omega
    rw [hidx]
    exact congrArg some (by wr_omega)

/-- Extended ancestor relation in the spanning tree rooted at `primaryRoot G D`. -/
@[expose] public def ExtAnc (G : Graph) (D : DfsForest G) (u v : ℕ) : Prop :=
  IsAnc (extParentEdge G D) (extSrc G D) u v

public theorem extAnc_of_anc {D : DfsForest G} (hG : G.IsSimple) {u v : ℕ} (hv : v < G.n)
    (h : D.Anc u v) : ExtAnc G D u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨e, hpe, hsrc⟩ := hbc
    have hspec := D.parentEdge_spec c hv
    rw [hpe] at hspec
    have hb_lt := (D.edge_lt hG hspec.1).1
    refine Relation.ReflTransGen.tail (ih (hsrc ▸ hb_lt)) ⟨e, ?_, ?_⟩
    · unfold extParentEdge; rw [hpe]
    · simp [extSrc, hspec.1, hsrc]

public theorem extAnc_primaryRoot {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n)
    {v : ℕ} (hv : v < G.n) : ExtAnc G D (primaryRoot G D) v := by
  obtain ⟨hr_lt, hr_none, hr_anc⟩ := D.root_spec hG hv
  have h1 : ExtAnc G D (D.root v) v := extAnc_of_anc hG hv hr_anc
  by_cases hpr : D.root v = primaryRoot G D
  · exact hpr ▸ h1
  · have hmem : D.root v ∈ extraRoots G D := (mem_extraRoots hG hn).mpr ⟨hr_lt, hr_none, hpr⟩
    have hne : (extraRoots G D).idxOf? (D.root v) ≠ none := fun h => (List.idxOf?_eq_none_iff.mp h) hmem
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
    have hstep : IsParent (extParentEdge G D) (extSrc G D) (primaryRoot G D) (D.root v) := by
      refine ⟨G.m + j, ?_, by simp [extSrc, show ¬ (G.m + j < G.m) by wr_omega]⟩
      unfold extParentEdge; rw [hr_none, hj]
    exact Relation.ReflTransGen.head hstep h1

public theorem extAnc_depth_le {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n)
    {u v : ℕ} (hv : v < G.n) (h : ExtAnc G D u v) :
    u < G.n ∧ extDepth G D u ≤ extDepth G D v ∧ (extDepth G D u = extDepth G D v → u = v) := by
  induction h with
  | refl => exact ⟨hv, le_rfl, fun _ => rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨e, hpe, hsrc⟩ := hbc
    have hps := extParentEdge_spec (D := D) hG hn hv
    rw [hpe] at hps
    have hsrc_lt := (extEdge_props hG hn hps.1).1
    have hsucc := extTree_depth_succ hG hn hps.1 hps.2.1
    rw [hps.2.2, hsrc] at hsucc
    obtain ⟨hu_lt, hud, _⟩ := ih (hsrc ▸ hsrc_lt)
    exact ⟨hu_lt, by wr_omega, by wr_omega⟩

public theorem extAnc_antisymm {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n)
    {u v : ℕ} (hu : u < G.n) (hv : v < G.n) (h1 : ExtAnc G D u v) (h2 : ExtAnc G D v u) :
    u = v := by
  have hd1 := extAnc_depth_le hG hn hv h1
  have hd2 := extAnc_depth_le hG hn hu h2
  exact hd1.2.2 (by wr_omega)

private theorem extAnc_total_of_common_desc {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n)
    {u v w : ℕ} (hw : w < G.n) (hu : ExtAnc G D u w) (hv : ExtAnc G D v w) :
    ExtAnc G D u v ∨ ExtAnc G D v u := by
  induction hu with
  | refl => exact Or.inr hv
  | @tail b c _ hbc ih =>
    rcases Relation.ReflTransGen.cases_tail hv with rfl | ⟨b', hvb', hb'c⟩
    · exact Or.inl (Relation.ReflTransGen.tail ‹_› hbc)
    · have hbb' : b = b' := isParent_unique hbc hb'c
      subst hbb'
      obtain ⟨e, hpe, hsrc⟩ := hbc
      have hps := extParentEdge_spec (D := D) hG hn hw
      rw [hpe] at hps
      exact ih (hsrc ▸ (extEdge_props hG hn hps.1).1) hvb'

public theorem extAnc_exists_child {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n)
    {u w : ℕ} (hw : w < G.n) (h : ExtAnc G D u w) (hne : u ≠ w) :
    ∃ e < extM G D, extIsTree G D e = true ∧ extSrc G D e = u ∧ ExtAnc G D (extDst G D e) w := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail b c hub hbc ih =>
    obtain ⟨e, hpe, hsrc⟩ := hbc
    have hps := extParentEdge_spec (D := D) hG hn hw
    rw [hpe] at hps
    have hb_lt : b < G.n := hsrc ▸ (extEdge_props hG hn hps.1).1
    by_cases heq : u = b
    · subst heq
      exact ⟨e, hps.1, hps.2.1, hsrc, hps.2.2 ▸ Relation.ReflTransGen.refl⟩
    · obtain ⟨e', he', ht', hsrc', hanc'⟩ := ih hb_lt heq
      exact ⟨e', he', ht', hsrc', Relation.ReflTransGen.tail hanc' ⟨e, hpe, hsrc⟩⟩

public theorem extAnc_child_unique {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n)
    {u e₁ e₂ w : ℕ} (hw : w < G.n)
    (he₁ : e₁ < extM G D) (ht₁ : extIsTree G D e₁ = true) (hs₁ : extSrc G D e₁ = u)
    (he₂ : e₂ < extM G D) (ht₂ : extIsTree G D e₂ = true) (hs₂ : extSrc G D e₂ = u)
    (h1 : ExtAnc G D (extDst G D e₁) w) (h2 : ExtAnc G D (extDst G D e₂) w) : e₁ = e₂ := by
  have hd1 := extTree_depth_succ hG hn he₁ ht₁
  have hd2 := extTree_depth_succ hG hn he₂ ht₂
  rw [hs₁] at hd1; rw [hs₂] at hd2
  have hdst_eq : extDst G D e₁ = extDst G D e₂ := by
    rcases extAnc_total_of_common_desc hG hn hw h1 h2 with h | h
    · exact (extAnc_depth_le hG hn (extEdge_props hG hn he₂).2.1 h).2.2 (by wr_omega)
    · exact ((extAnc_depth_le hG hn (extEdge_props hG hn he₁).2.1 h).2.2 (by wr_omega)).symm
  have hp1 := extTree_parent hG hn he₁ ht₁
  have hp2 := extTree_parent hG hn he₂ ht₂
  rw [hdst_eq] at hp1
  rw [hp1] at hp2; exact Option.some.inj hp2

/-- `outDart` and `inDart` basic properties: `< 2 * extM`, `twin`, distinct, origins. -/
private theorem dart_props {D : DfsForest G} (hG : G.IsSimple) (hn : 0 < G.n)
    {e : ℕ} (he : e < extM G D) :
    outDart G D e < 2 * extM G D ∧ inDart G D e < 2 * extM G D ∧
    outDart G D e / 2 = e ∧ inDart G D e / 2 = e ∧
    outDart G D e ≠ inDart G D e ∧
    twin (outDart G D e) = inDart G D e ∧ twin (inDart G D e) = outDart G D e ∧
    (∀ R : RotationSystem, R.ends = extEnds G D →
      R.origin (outDart G D e) = extSrc G D e ∧ R.origin (inDart G D e) = extDst G D e) := by
  have hep := extEdge_props hG hn he
  have htw_inv : ∀ d, twin (twin d) = d := fun d => by dsimp only [twin]; split_ifs <;> wr_omega
  have ho : outDart G D e = 2 * e := rfl
  have hi : inDart G D e = 2 * e + 1 := by unfold inDart outDart twin; simp
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, rfl, htw_inv _, fun R hR => ?_⟩
  have hend : R.ends.getD e (0, 0) = (extSrc G D e, extDst G D e) := by
    rw [hR]; exact hep.2.2.2
  constructor
  · simp only [RotationSystem.origin, ho, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by wr_omega : 0 < 2), hend]
  · simp only [RotationSystem.origin, hi, show (2 * e + 1) % 2 = 1 by wr_omega, Nat.one_ne_zero,
      ↓reduceIte, show (2 * e + 1) / 2 = e by wr_omega, hend]

/-- `backOrderAux` is independent of `fuel` once `fuel ≥ G.n + 1 - extDepth u`. -/
private theorem backOrderAux_eq {D : DfsForest G} {out : ℕ → List ℕ} (hout : OutSorted G D out)
    {side : ℕ → Bool} (hG : G.IsSimple) (hn : 0 < G.n) :
    ∀ k₁ k₂ u, u < G.n → G.n + 1 - extDepth G D u ≤ k₁ → G.n + 1 - extDepth G D u ≤ k₂ →
      backOrderAux G D out side k₁ u = backOrderAux G D out side k₂ u
  | 0, _, u, hu, h1, _ => by have := extDepth_lt (D := D) hG hn hu; wr_omega
  | _, 0, u, hu, _, h2 => by have := extDepth_lt (D := D) hG hn hu; wr_omega
  | k₁ + 1, k₂ + 1, u, hu, h1, h2 => by
    simp only [backOrderAux]
    refine List.flatMap_congr fun e he => ?_
    obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn hu e).mp he
    split_ifs with ht
    · have hdst_lt := (extEdge_props hG hn he_lt).2.1
      have hsucc := extTree_depth_succ hG hn he_lt ht
      rw [he_src] at hsucc
      exact backOrderAux_eq hout hG hn k₁ k₂ (extDst G D e) hdst_lt (by wr_omega) (by wr_omega)
    · rfl

public theorem backOrder_unfold {D : DfsForest G} {out : ℕ → List ℕ} (hout : OutSorted G D out)
    {side : ℕ → Bool} (hG : G.IsSimple) (hn : 0 < G.n) {u : ℕ} (hu : u < G.n) :
    backOrder G D out side u =
      (outExt G D out side u).flatMap fun e =>
        if extIsTree G D e then backOrder G D out side (extDst G D e) else [e] := by
  unfold backOrder
  have hd := extDepth_lt (D := D) hG hn hu
  have hpos : G.n + 1 - extDepth G D u = (G.n - extDepth G D u) + 1 := by wr_omega
  rw [hpos]
  simp only [backOrderAux]
  refine List.flatMap_congr fun e he => ?_
  obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn hu e).mp he
  split_ifs with ht
  · have hdst_lt := (extEdge_props hG hn he_lt).2.1
    have hsucc := extTree_depth_succ hG hn he_lt ht
    rw [he_src] at hsucc
    exact backOrderAux_eq hout hG hn _ _ _ hdst_lt (by wr_omega) le_rfl
  · rfl

private theorem tourSubtreeAux_eq {D : DfsForest G} {out : ℕ → List ℕ} (hout : OutSorted G D out)
    {side : ℕ → Bool} (hG : G.IsSimple) (hn : 0 < G.n) :
    ∀ k₁ k₂ u, u < G.n → G.n + 1 - extDepth G D u ≤ k₁ → G.n + 1 - extDepth G D u ≤ k₂ →
      tourSubtreeAux G D out side k₁ u = tourSubtreeAux G D out side k₂ u
  | 0, _, u, hu, h1, _ => by have := extDepth_lt (D := D) hG hn hu; wr_omega
  | _, 0, u, hu, _, h2 => by have := extDepth_lt (D := D) hG hn hu; wr_omega
  | k₁ + 1, k₂ + 1, u, hu, h1, h2 => by
    simp only [tourSubtreeAux]
    refine List.flatMap_congr fun e he => ?_
    obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn hu e).mp he
    split_ifs with ht
    · have hdst_lt := (extEdge_props hG hn he_lt).2.1
      have hsucc := extTree_depth_succ hG hn he_lt ht
      rw [he_src] at hsucc
      rw [tourSubtreeAux_eq hout hG hn k₁ k₂ (extDst G D e) hdst_lt (by wr_omega) (by wr_omega)]
    · rfl

private theorem tourSubtree_unfold {D : DfsForest G} {out : ℕ → List ℕ} (hout : OutSorted G D out)
    {side : ℕ → Bool} (hG : G.IsSimple) (hn : 0 < G.n) {u : ℕ} (hu : u < G.n) :
    tourSubtree G D out side u = (outExt G D out side u).flatMap (edgeBlock G D out side) := by
  unfold tourSubtree
  have hd := extDepth_lt (D := D) hG hn hu
  have hpos : G.n + 1 - extDepth G D u = (G.n - extDepth G D u) + 1 := by wr_omega
  rw [hpos]
  simp only [tourSubtreeAux]
  refine List.flatMap_congr fun e he => ?_
  obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn hu e).mp he
  by_cases ht : extIsTree G D e = true
  · unfold edgeBlock
    simp only [ht, ↓reduceIte, tourSubtree]
    have hdst_lt := (extEdge_props hG hn he_lt).2.1
    have hsucc := extTree_depth_succ hG hn he_lt ht
    rw [he_src] at hsucc
    rw [tourSubtreeAux_eq (side := side) hout hG hn _ _ _ hdst_lt (by wr_omega) le_rfl]
  · unfold edgeBlock
    simp [ht]

/-- Exact membership and `Nodup` of `backOrder u`: every back edge whose source is in `u`'s
extended subtree appears once. -/
public theorem backOrder_spec {D : DfsForest G} {out : ℕ → List ℕ} (hout : OutSorted G D out)
    {side : ℕ → Bool} (hG : G.IsSimple) (hn : 0 < G.n) :
    ∀ k u, u < G.n → G.n + 1 - extDepth G D u = k →
      (backOrder G D out side u).Nodup ∧
      ∀ b, b ∈ backOrder G D out side u ↔
        b < G.m ∧ D.isTree b = false ∧ ExtAnc G D u (D.edgeSrc b) := by
  intro k
  induction k with
  | zero => intro u hu h; have := extDepth_lt (D := D) hG hn hu; wr_omega
  | succ k ih =>
    intro u hu hk
    rw [backOrder_unfold hout hG hn hu]
    have hbranch : ∀ e ∈ outExt G D out side u,
        (if extIsTree G D e then backOrder G D out side (extDst G D e) else [e]).Nodup ∧
        ∀ b, b ∈ (if extIsTree G D e then backOrder G D out side (extDst G D e) else [e]) ↔
          (if extIsTree G D e then b < G.m ∧ D.isTree b = false ∧ ExtAnc G D (extDst G D e) (D.edgeSrc b)
           else b = e) := by
      intro e he
      obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn hu e).mp he
      split_ifs with ht
      · have hdst_lt := (extEdge_props hG hn he_lt).2.1
        have hsucc := extTree_depth_succ hG hn he_lt ht
        rw [he_src] at hsucc
        exact ih (extDst G D e) hdst_lt (by wr_omega)
      · exact ⟨List.nodup_singleton e, fun b => List.mem_singleton⟩
    have hmem : ∀ b, b ∈ ((outExt G D out side u).flatMap fun e =>
        if extIsTree G D e then backOrder G D out side (extDst G D e) else [e]) ↔
        b < G.m ∧ D.isTree b = false ∧ ExtAnc G D u (D.edgeSrc b) := by
      intro b
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨e, he, hb⟩
        obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn hu e).mp he
        have hb' := ((hbranch e he).2 b).mp hb
        split_ifs at hb' with ht
        · obtain ⟨hb_lt, hb_bk, hanc⟩ := hb'
          have hstep : IsParent (extParentEdge G D) (extSrc G D) u (extDst G D e) :=
            ⟨e, extTree_parent hG hn he_lt ht, he_src⟩
          exact ⟨hb_lt, hb_bk, Relation.ReflTransGen.head hstep hanc⟩
        · subst hb'
          have hb_lt : b < G.m := by
            by_contra hge; simp [extIsTree, hge] at ht
          have hb_bk : D.isTree b = false := by
            simp only [extIsTree, hb_lt, ↓reduceIte] at ht
            exact Bool.eq_false_iff.mpr ht
          have hb_src : D.edgeSrc b = u := by simpa [extSrc, hb_lt] using he_src
          exact ⟨hb_lt, hb_bk, hb_src ▸ Relation.ReflTransGen.refl⟩
      · rintro ⟨hb_lt, hb_bk, hanc⟩
        have hb_src_lt := (D.edge_lt hG hb_lt).1
        by_cases heq : u = D.edgeSrc b
        · refine ⟨b, (outExt_mem_iff hout hG hn hu b).mpr
            ⟨by unfold extM; wr_omega, by simp [extSrc, hb_lt, heq]⟩, ?_⟩
          have hnt : extIsTree G D b = false := by simp [extIsTree, hb_lt, hb_bk]
          simp [hnt]
        · obtain ⟨e, he_lt, ht, hsrc, hanc'⟩ := extAnc_exists_child hG hn hb_src_lt hanc heq
          have he_mem := (outExt_mem_iff (side := side) hout hG hn hu e).mpr ⟨he_lt, hsrc⟩
          refine ⟨e, he_mem, ?_⟩
          have := ((hbranch e he_mem).2 b).mpr
          simp only [ht, ↓reduceIte] at this ⊢
          exact this ⟨hb_lt, hb_bk, hanc'⟩
    refine ⟨?_, hmem⟩
    rw [List.nodup_flatMap]
    refine ⟨fun e he => (hbranch e he).1, ?_⟩
    have hnd_out := outExt_nodup (side := side) hout hu
    refine List.Pairwise.imp_of_mem ?_ hnd_out
    intro e₁ e₂ he₁ he₂ hne b hb₁ hb₂
    obtain ⟨he₁_lt, he₁_src⟩ := (outExt_mem_iff hout hG hn hu e₁).mp he₁
    obtain ⟨he₂_lt, he₂_src⟩ := (outExt_mem_iff hout hG hn hu e₂).mp he₂
    have h1 := ((hbranch e₁ he₁).2 b).mp hb₁
    have h2 := ((hbranch e₂ he₂).2 b).mp hb₂
    split_ifs at h1 h2 with ht₁ ht₂ ht₂
    · have hb_src_lt := (D.edge_lt hG h1.1).1
      exact hne (extAnc_child_unique hG hn hb_src_lt he₁_lt ht₁ he₁_src he₂_lt ht₂ he₂_src h1.2.2 h2.2.2)
    · subst h2
      have hlt_b : b < G.m := h1.1
      have hsrc_b : D.edgeSrc b = u := by simpa [extSrc, hlt_b] using he₂_src
      have hd1 := extTree_depth_succ hG hn he₁_lt ht₁
      have hd2 := (extAnc_depth_le hG hn (hsrc_b ▸ hu) h1.2.2).2.1
      rw [he₁_src] at hd1; rw [hsrc_b] at hd2; wr_omega
    · subst h1
      have hlt_b : b < G.m := h2.1
      have hsrc_b : D.edgeSrc b = u := by simpa [extSrc, hlt_b] using he₁_src
      have hd1 := extTree_depth_succ hG hn he₂_lt ht₂
      have hd2 := (extAnc_depth_le hG hn (hsrc_b ▸ hu) h2.2.2).2.1
      rw [he₂_src] at hd1; rw [hsrc_b] at hd2; wr_omega
    · exact hne (h1.symm.trans h2)

/-- Exact characterization of `inR c` and `inL c` for a tree edge `c`. -/
private theorem inRL_spec {D : DfsForest G} {out : ℕ → List ℕ} (hout : OutSorted G D out)
    {side : ℕ → Bool} (hG : G.IsSimple) (hn : 0 < G.n)
    {c : ℕ} (hc : c < extM G D) (_ht : extIsTree G D c = true) :
    (inR G D out side c).Nodup ∧ (inL G D out side c).Nodup ∧
    (∀ d, d ∈ inR G D out side c ↔
      ∃ b < G.m, D.isTree b = false ∧ ExtAnc G D (extDst G D c) (D.edgeSrc b) ∧
        D.edgeDst b = extSrc G D c ∧ side b = true ∧ d = inDart G D b) ∧
    (∀ d, d ∈ inL G D out side c ↔
      ∃ b < G.m, D.isTree b = false ∧ ExtAnc G D (extDst G D c) (D.edgeSrc b) ∧
        D.edgeDst b = extSrc G D c ∧ side b = false ∧ d = inDart G D b) := by
  have hdst_lt := (extEdge_props hG hn hc).2.1
  have ⟨hbo_nd, hbo_mem⟩ := backOrder_spec (side := side) hout hG hn _ (extDst G D c) hdst_lt rfl
  have hinj : ∀ b₁ b₂, b₁ < G.m → b₂ < G.m → inDart G D b₁ = inDart G D b₂ → b₁ = b₂ := by
    intro b₁ b₂ h1 h2 heq
    have d1 := (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.2.1
    have d2 := (dart_props (D := D) hG hn (e := b₂) (by unfold extM; wr_omega)).2.2.2.1
    wr_omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine List.Nodup.map_on (fun b₁ h1 b₂ h2 heq => ?_) ((List.nodup_reverse.mpr hbo_nd).filter _)
    have hm1 := (hbo_mem b₁).mp (List.mem_reverse.mp (List.mem_filter.mp h1).1)
    have hm2 := (hbo_mem b₂).mp (List.mem_reverse.mp (List.mem_filter.mp h2).1)
    exact hinj b₁ b₂ hm1.1 hm2.1 heq
  · refine List.Nodup.map_on (fun b₁ h1 b₂ h2 heq => ?_) ((List.nodup_reverse.mpr hbo_nd).filter _)
    have hm1 := (hbo_mem b₁).mp (List.mem_reverse.mp (List.mem_filter.mp h1).1)
    have hm2 := (hbo_mem b₂).mp (List.mem_reverse.mp (List.mem_filter.mp h2).1)
    exact hinj b₁ b₂ hm1.1 hm2.1 heq
  · intro d; simp only [inR, List.mem_map, List.mem_filter, List.mem_reverse, hbo_mem,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨b, ⟨⟨h1, h2, h3⟩, h4, h5⟩, rfl⟩; exact ⟨b, h1, h2, h3, h4, h5, rfl⟩
    · rintro ⟨b, h1, h2, h3, h4, h5, rfl⟩; exact ⟨b, ⟨⟨h1, h2, h3⟩, h4, h5⟩, rfl⟩
  · intro d; simp only [inL, List.mem_map, List.mem_filter, List.mem_reverse, hbo_mem,
      Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨b, ⟨⟨h1, h2, h3⟩, h4, h5⟩, rfl⟩; exact ⟨b, h1, h2, h3, h4, h5, rfl⟩
    · rintro ⟨b, h1, h2, h3, h4, h5, rfl⟩; exact ⟨b, ⟨⟨h1, h2, h3⟩, h4, h5⟩, rfl⟩

/-- Every dart `< 2 * extM G D` appears in `rotAt u` iff `u = R.origin d`, and each `rotAt u` is
`Nodup`. -/
private theorem rotAt_spec {D : DfsForest G} {out : ℕ → List ℕ} (hout : OutSorted G D out)
    {side : ℕ → Bool} (hG : G.IsSimple) (hn : 2 ≤ G.n) {u : ℕ} (hu : u < G.n) :
    (rotAt G D out side u).Nodup ∧
    0 < (rotAt G D out side u).length ∧
    ∀ d, d ∈ rotAt G D out side u ↔
      ∃ e < extM G D, (d = outDart G D e ∧ extSrc G D e = u) ∨
        (d = inDart G D e ∧ extDst G D e = u) := by
  have hn0 : 0 < G.n := by wr_omega
  have hmem_er : ∀ e ∈ outExt G D out side u,
      (edgeRot G D out side e).Nodup ∧
      ∀ d, d ∈ edgeRot G D out side e ↔
        d = outDart G D e ∨
        (extIsTree G D e = true ∧
          ∃ b < G.m, D.isTree b = false ∧ ExtAnc G D (extDst G D e) (D.edgeSrc b) ∧
            D.edgeDst b = u ∧ d = inDart G D b) := by
    intro e he
    obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn0 hu e).mp he
    unfold edgeRot
    split_ifs with ht
    · obtain ⟨hR_nd, hL_nd, hR_mem, hL_mem⟩ := inRL_spec (side := side) hout hG hn0 he_lt ht
      have hdisj_RL : ∀ d, d ∈ inR G D out side e → d ∉ inL G D out side e := by
        intro d h1 h2
        obtain ⟨b₁, hb₁, _, _, _, hs₁, rfl⟩ := (hR_mem d).mp h1
        obtain ⟨b₂, hb₂, _, _, _, hs₂, heq⟩ := (hL_mem _).mp h2
        have d1 := (dart_props (D := D) hG hn0 (e := b₁) (by unfold extM; wr_omega)).2.2.2.1
        have d2 := (dart_props (D := D) hG hn0 (e := b₂) (by unfold extM; wr_omega)).2.2.2.1
        have : b₁ = b₂ := by wr_omega
        subst this; rw [hs₁] at hs₂; cases hs₂
      have hnot_out_R : outDart G D e ∉ inR G D out side e := by
        intro h1
        obtain ⟨b, hb, hbk, _, _, _, heq⟩ := (hR_mem _).mp h1
        have d1 := (dart_props hG hn0 he_lt).2.2.1
        have d2 := (dart_props (D := D) hG hn0 (e := b) (by unfold extM; wr_omega)).2.2.2.1
        have : e = b := by wr_omega
        subst this; simp [extIsTree, hb, hbk] at ht
      have hnot_out_L : outDart G D e ∉ inL G D out side e := by
        intro h1
        obtain ⟨b, hb, hbk, _, _, _, heq⟩ := (hL_mem _).mp h1
        have d1 := (dart_props hG hn0 he_lt).2.2.1
        have d2 := (dart_props (D := D) hG hn0 (e := b) (by unfold extM; wr_omega)).2.2.2.1
        have : e = b := by wr_omega
        subst this; simp [extIsTree, hb, hbk] at ht
      refine ⟨?_, fun d => ?_⟩
      · simp only [List.append_assoc, List.cons_append, List.nil_append,
          List.nodup_append, List.nodup_cons, List.mem_cons]
        refine ⟨hR_nd, ⟨fun h => hnot_out_L h, hL_nd⟩, fun x hx y hy heq => ?_⟩
        subst heq
        rcases hy with rfl | hy
        · exact hnot_out_R hx
        · exact hdisj_RL x hx hy
      · simp only [List.mem_append, List.mem_singleton, hR_mem, hL_mem, he_src, ht, true_and]
        constructor
        · rintro ((⟨b, h1, h2, h3, h4, _, rfl⟩ | rfl) | ⟨b, h1, h2, h3, h4, _, rfl⟩)
          · exact Or.inr ⟨b, h1, h2, h3, h4, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨b, h1, h2, h3, h4, rfl⟩
        · rintro (rfl | ⟨b, h1, h2, h3, h4, rfl⟩)
          · exact Or.inl (Or.inr rfl)
          · cases hsb : side b
            · exact Or.inr ⟨b, h1, h2, h3, h4, hsb, rfl⟩
            · exact Or.inl (Or.inl ⟨b, h1, h2, h3, h4, hsb, rfl⟩)
    · refine ⟨List.nodup_singleton _, fun d => ?_⟩
      simp [ht]
  -- Now prove `Nodup` and membership of `rotAt u`!
  have hmem_flat : ∀ d, d ∈ (outExt G D out side u).flatMap (edgeRot G D out side) ↔
      ∃ e < extM G D, (d = outDart G D e ∧ extSrc G D e = u) ∨
        (extIsTree G D e = false ∧ d = inDart G D e ∧ extDst G D e = u) := by
    intro d
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨e, he, hd⟩
      obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn0 hu e).mp he
      rcases ((hmem_er e he).2 d).mp hd with rfl | ⟨_, b, hb_lt, hbk, _, hbdst, rfl⟩
      · exact ⟨e, he_lt, Or.inl ⟨rfl, he_src⟩⟩
      · exact ⟨b, by unfold extM; wr_omega,
          Or.inr ⟨by simp [extIsTree, hb_lt, hbk], rfl, by simp [extDst, hb_lt, hbdst]⟩⟩
    · rintro ⟨e, he_lt, ⟨rfl, hsrc⟩ | ⟨hbk, rfl, hdst⟩⟩
      · have he_mem := (outExt_mem_iff (side := side) hout hG hn0 hu e).mpr ⟨he_lt, hsrc⟩
        exact ⟨e, he_mem, ((hmem_er e he_mem).2 _).mpr (Or.inl rfl)⟩
      · have he_m : e < G.m := by by_contra hge; simp [extIsTree, hge] at hbk
        have he_f : D.isTree e = false := by
          simp only [extIsTree, he_m, ↓reduceIte] at hbk; exact hbk
        have hdst' : D.edgeDst e = u := by simpa [extDst, he_m] using hdst
        have hanc_D : D.Anc u (D.edgeSrc e) := hdst' ▸ D.back_anc e he_m he_f
        have hsrc_lt := (D.edge_lt hG he_m).1
        have hne_su : u ≠ D.edgeSrc e := hdst' ▸ (D.edge_lt hG he_m).2.2.symm
        obtain ⟨c, hc_lt, hct, hc_src, hc_anc⟩ :=
          extAnc_exists_child hG hn0 hsrc_lt (extAnc_of_anc hG hsrc_lt hanc_D) hne_su
        have hc_mem := (outExt_mem_iff (side := side) hout hG hn0 hu c).mpr ⟨hc_lt, hc_src⟩
        exact ⟨c, hc_mem, ((hmem_er c hc_mem).2 _).mpr
          (Or.inr ⟨hct, e, he_m, he_f, hc_anc, hdst', rfl⟩)⟩
  have hnd_flat : ((outExt G D out side u).flatMap (edgeRot G D out side)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun e he => (hmem_er e he).1, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (outExt_nodup (side := side) hout hu)
    intro e₁ e₂ he₁ he₂ hne d hd₁ hd₂
    obtain ⟨he₁_lt, he₁_src⟩ := (outExt_mem_iff hout hG hn0 hu e₁).mp he₁
    obtain ⟨he₂_lt, he₂_src⟩ := (outExt_mem_iff hout hG hn0 hu e₂).mp he₂
    rcases ((hmem_er e₁ he₁).2 d).mp hd₁ with rfl | ⟨ht₁, b₁, hb₁, hbk₁, hanc₁, _, rfl⟩ <;>
    rcases ((hmem_er e₂ he₂).2 _).mp hd₂ with heq | ⟨ht₂, b₂, hb₂, hbk₂, hanc₂, _, heq⟩
    · have d1 := (dart_props hG hn0 he₁_lt).2.2.1
      have d2 := (dart_props hG hn0 he₂_lt).2.2.1
      exact hne (by wr_omega)
    · have d1 := (dart_props hG hn0 he₁_lt).2.2.1
      have d2 := (dart_props (D := D) hG hn0 (e := b₂) (by unfold extM; wr_omega)).2.2.2.1
      have hEq : e₁ = b₂ := by wr_omega
      subst hEq
      exact (dart_props hG hn0 he₁_lt).2.2.2.2.1 heq
    · have d1 := (dart_props (D := D) hG hn0 (e := b₁) (by unfold extM; wr_omega)).2.2.2.1
      have d2 := (dart_props hG hn0 he₂_lt).2.2.1
      have hEq : b₁ = e₂ := by wr_omega
      subst hEq
      exact (dart_props hG hn0 he₂_lt).2.2.2.2.1 heq.symm
    · have d1 := (dart_props (D := D) hG hn0 (e := b₁) (by unfold extM; wr_omega)).2.2.2.1
      have d2 := (dart_props (D := D) hG hn0 (e := b₂) (by unfold extM; wr_omega)).2.2.2.1
      have hEq : b₁ = b₂ := by wr_omega
      subst hEq
      have hsrc_lt := (D.edge_lt hG hb₁).1
      exact hne (extAnc_child_unique hG hn0 hsrc_lt he₁_lt ht₁ he₁_src he₂_lt ht₂ he₂_src hanc₁ hanc₂)
  have hmem_rot : ∀ d, d ∈ rotAt G D out side u ↔
      ∃ e < extM G D, (d = outDart G D e ∧ extSrc G D e = u) ∨
        (d = inDart G D e ∧ extDst G D e = u) := by
    intro d
    unfold rotAt
    rw [List.mem_append, hmem_flat]
    have hps := extParentEdge_spec (D := D) hG hn0 hu
    cases hpe : extParentEdge G D u with
    | none =>
      rw [hpe] at hps
      simp only [List.not_mem_nil, false_or]
      constructor
      · rintro ⟨e, he, h | ⟨_, h1, h2⟩⟩
        · exact ⟨e, he, Or.inl h⟩
        · exact ⟨e, he, Or.inr ⟨h1, h2⟩⟩
      · rintro ⟨e, he, h | ⟨rfl, hdst⟩⟩
        · exact ⟨e, he, Or.inl h⟩
        · cases ht : extIsTree G D e
          · exact ⟨e, he, Or.inr ⟨ht, rfl, hdst⟩⟩
          · have := extTree_parent hG hn0 he ht
            rw [hdst, hpe] at this; cases this
    | some p =>
      rw [hpe] at hps
      simp only [List.mem_singleton]
      constructor
      · rintro (rfl | ⟨e, he, h | ⟨_, h1, h2⟩⟩)
        · exact ⟨p, hps.1, Or.inr ⟨rfl, hps.2.2⟩⟩
        · exact ⟨e, he, Or.inl h⟩
        · exact ⟨e, he, Or.inr ⟨h1, h2⟩⟩
      · rintro ⟨e, he, h | ⟨rfl, hdst⟩⟩
        · exact Or.inr ⟨e, he, Or.inl h⟩
        · cases ht : extIsTree G D e
          · exact Or.inr ⟨e, he, Or.inr ⟨ht, rfl, hdst⟩⟩
          · have := extTree_parent hG hn0 he ht
            rw [hdst, hpe] at this
            left; congr 1; exact Option.some.inj this.symm
  have hnd_rot : (rotAt G D out side u).Nodup := by
    unfold rotAt
    have hps := extParentEdge_spec (D := D) hG hn0 hu
    cases hpe : extParentEdge G D u with
    | none => simpa using hnd_flat
    | some p =>
      rw [hpe] at hps
      rw [List.singleton_append, List.nodup_cons]
      refine ⟨fun hm => ?_, hnd_flat⟩
      obtain ⟨e, he, ⟨heq, _⟩ | ⟨hbk, heq, _⟩⟩ := (hmem_flat _).mp hm
      · have d1 := (dart_props hG hn0 hps.1).2.2.2.1
        have d2 := (dart_props hG hn0 he).2.2.1
        have : p = e := by wr_omega
        subst this; exact (dart_props hG hn0 hps.1).2.2.2.2.1 heq.symm
      · have d1 := (dart_props hG hn0 hps.1).2.2.2.1
        have d2 := (dart_props hG hn0 he).2.2.2.1
        have : p = e := by wr_omega
        subst this; rw [hps.2.1] at hbk; cases hbk
  have hpos_rot : 0 < (rotAt G D out side u).length := by
    have hps := extParentEdge_spec (D := D) hG hn0 hu
    cases hpe : extParentEdge G D u with
    | some p =>
      unfold rotAt; rw [hpe]; simp
    | none =>
      rw [hpe] at hps
      -- `u = primaryRoot G D`, and since `G.n ≥ 2`, there is another vertex `v ≠ u`, hence
      -- some child edge leaving `u`!
      obtain ⟨v, hv_lt, hv_ne⟩ : ∃ v < G.n, v ≠ u := by
        by_cases h0 : u = 0
        · exact ⟨1, by wr_omega, by wr_omega⟩
        · exact ⟨0, by wr_omega, fun h => h0 h.symm⟩
      have hanc := extAnc_primaryRoot (D := D) hG hn0 hv_lt
      rw [← hps] at hanc
      obtain ⟨e, he_lt, _, he_src, _⟩ := extAnc_exists_child hG hn0 hv_lt hanc hv_ne.symm
      have hmem_d : outDart G D e ∈ rotAt G D out side u :=
        (hmem_rot _).mpr ⟨e, he_lt, Or.inl ⟨rfl, he_src⟩⟩
      exact List.length_pos_of_mem hmem_d
  exact ⟨hnd_rot, hpos_rot, hmem_rot⟩

/-- `buildRotSystem` is valid, contains `G`, and satisfies the size bounds. -/
private theorem buildRotSystem_valid_contains {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool} (hG : G.IsSimple) (hn : 2 ≤ G.n) :
    let R := buildRotSystem G D out side
    R.IsValid ∧ R.Contains G ∧ R.n' ≤ max G.n 2 ∧ R.m' ≤ G.m + max G.n 2 := by
  have hn0 : 0 < G.n := by wr_omega
  have hnot1 : ¬ G.n ≤ 1 := by wr_omega
  wr_set R := buildRotSystem G D out side
  have hR_eq : R = RotationSystem.mk G.n (extM G D) (extEnds G D) (extIsOrig G D)
      ((List.range G.n).map (rotAt G D out side)) := by
    simp [R, buildRotSystem, hnot1]
  have hm_pos : 0 < extM G D := by
    obtain ⟨v, hv_lt, hv_ne⟩ : ∃ v < G.n, v ≠ primaryRoot G D := by
      by_cases h0 : primaryRoot G D = 0
      · exact ⟨1, by wr_omega, by wr_omega⟩
      · exact ⟨0, by wr_omega, fun h => h0 h.symm⟩
    obtain ⟨e, he_lt, _, _, _⟩ :=
      extAnc_exists_child hG hn0 hv_lt (extAnc_primaryRoot hG hn0 hv_lt) hv_ne.symm
    wr_omega
  have hV : R.IsValid := by
    rw [hR_eq]
    refine ⟨hm_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [extEnds, extM, Graph.m]
    · simp [extIsOrig, extM]
    · simp
    · intro p hp
      obtain ⟨e, he_lt, rfl⟩ := List.mem_iff_getElem.mp hp
      have he' : e < extM G D := by simp only [extEnds, List.length_append, List.length_map, List.length_range] at he_lt; unfold extM; wr_omega
      have hep := extEdge_props hG hn0 he'
      have hget : (extEnds G D)[e]'he_lt = (extEnds G D).getD e (0, 0) :=
        (List.getD_eq_getElem _ _ he_lt).symm
      rw [hget, hep.2.2.2]
      exact ⟨hep.1, hep.2.1, hep.2.2.1⟩
    · intro u hu
      rw [List.getD_eq_getElem _ _ (by simp [hu])]
      simpa using (rotAt_spec hout hG hn hu).2.1
    · intro u hu d hd
      rw [List.getD_eq_getElem _ _ (by simp [hu])] at hd
      simp only [List.getElem_map, List.getElem_range] at hd
      obtain ⟨e, he_lt, ⟨rfl, hsrc⟩ | ⟨rfl, hdst⟩⟩ := ((rotAt_spec hout hG hn hu).2.2 d).mp hd
      · have dp := dart_props hG hn0 he_lt
        exact ⟨dp.1, by rw [(dp.2.2.2.2.2.2.2 _ rfl).1, hsrc]⟩
      · have dp := dart_props hG hn0 he_lt
        exact ⟨dp.2.1, by rw [(dp.2.2.2.2.2.2.2 _ rfl).2, hdst]⟩
    · -- `R.rot.flatten.Perm (List.range (2 * extM G D))`: both are `Nodup` with the same elements!
      have hnd_fl : (((List.range G.n).map (rotAt G D out side)).flatten).Nodup := by
        rw [List.nodup_flatten]
        refine ⟨fun l hl => ?_, ?_⟩
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
          exact (rotAt_spec hout hG hn (List.mem_range.mp hu)).1
        · rw [List.pairwise_map]
          refine List.Pairwise.imp_of_mem ?_ List.nodup_range
          intro u v hu hv hne d hdu hdv
          obtain ⟨e₁, he₁, h1⟩ := ((rotAt_spec hout hG hn (List.mem_range.mp hu)).2.2 d).mp hdu
          obtain ⟨e₂, he₂, h2⟩ := ((rotAt_spec hout hG hn (List.mem_range.mp hv)).2.2 d).mp hdv
          have hdp1 := dart_props hG hn0 he₁
          have hdp2 := dart_props hG hn0 he₂
          have horig1 : (RotationSystem.mk G.n (extM G D) (extEnds G D) (extIsOrig G D) []).origin d = u := by
            rcases h1 with ⟨rfl, hsrc⟩ | ⟨rfl, hdst⟩
            · rw [(hdp1.2.2.2.2.2.2.2 _ rfl).1, hsrc]
            · rw [(hdp1.2.2.2.2.2.2.2 _ rfl).2, hdst]
          have horig2 : (RotationSystem.mk G.n (extM G D) (extEnds G D) (extIsOrig G D) []).origin d = v := by
            rcases h2 with ⟨rfl, hsrc⟩ | ⟨rfl, hdst⟩
            · rw [(hdp2.2.2.2.2.2.2.2 _ rfl).1, hsrc]
            · rw [(hdp2.2.2.2.2.2.2.2 _ rfl).2, hdst]
          exact hne (horig1.symm.trans horig2)
      refine (List.perm_ext_iff_of_nodup hnd_fl List.nodup_range).mpr fun d => ?_
      simp only [List.mem_flatten, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨l, ⟨u, hu, rfl⟩, hd⟩
        obtain ⟨e, he_lt, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := ((rotAt_spec hout hG hn hu).2.2 d).mp hd
        · exact (dart_props hG hn0 he_lt).1
        · exact (dart_props hG hn0 he_lt).2.1
      · intro hd_lt
        wr_set e := d / 2
        have he_lt : e < extM G D := by wr_omega
        have dp := dart_props hG hn0 he_lt
        have hep := extEdge_props hG hn0 he_lt
        have hcases : d = outDart G D e ∨ d = inDart G D e := by
          have ho := dp.2.2.1; have hi := dp.2.2.2.1; have hne := dp.2.2.2.2.1; wr_omega
        rcases hcases with hd_eq | hd_eq
        · rw [hd_eq]
          exact ⟨rotAt G D out side (extSrc G D e), ⟨extSrc G D e, hep.1, rfl⟩,
            ((rotAt_spec hout hG hn hep.1).2.2 _).mpr ⟨e, he_lt, Or.inl ⟨rfl, rfl⟩⟩⟩
        · rw [hd_eq]
          exact ⟨rotAt G D out side (extDst G D e), ⟨extDst G D e, hep.2.1, rfl⟩,
            ((rotAt_spec hout hG hn hep.2.1).2.2 _).mpr ⟨e, he_lt, Or.inr ⟨rfl, rfl⟩⟩⟩
  have hC : R.Contains G := by
    rw [hR_eq]
    refine ⟨le_rfl, by dsimp only [extM]; wr_omega, fun j => ?_, fun e he => ?_⟩
    · have h := (extEdge_props (D := D) hG hn0 (e := j.1) (by unfold extM; wr_omega)).2.2.2
      simp only [extSrc, extDst, j.2, ↓reduceIte] at h
      rw [h]
      have hj := D.edge_joins j.1 j.2
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact Prod.ext h1.symm h2.symm
      · right; exact Prod.ext h2.symm h1.symm
    · unfold extIsOrig
      rw [List.getD_eq_getElem _ _ (by simp [extM] at he ⊢; wr_omega)]
      by_cases hm : e < G.m
      · rw [List.getElem_append_left (by simp [hm])]; simp [hm]
      · rw [List.getElem_append_right (by simp; wr_omega)]; simp [hm]
  have hbd_n : R.n' ≤ max G.n 2 := by rw [hR_eq]; exact le_max_left _ _
  have hbd_m : R.m' ≤ G.m + max G.n 2 := by
    rw [hR_eq]; dsimp only [extM]
    have := extraRoots_length_lt (D := D) hG hn0
    wr_omega
  exact ⟨hV, hC, hbd_n, hbd_m⟩

end ExtTreeProps

/-! ## 4. Augmented Euler tour: permutation and local face-step relation -/

section TourStep

variable {G : Graph}

/-- The dart entering the vertex whose cyclic successor gives the next dart in `tourSubtree`:
`twin d` for tree darts, `d` for back darts. -/
private def enterDart (G : Graph) (D : DfsForest G) (d : ℕ) : ℕ :=
  if extIsTree G D (d / 2) then twin d else d

/-- `tourSubtree u` is `Nodup` and contains exactly the darts of edges whose source is in `u`'s
extended subtree (both darts for tree edges, `outDart` for back edges, plus `inDart` of back edges
returning to a vertex in `u`'s subtree). -/
private theorem tourSubtree_mem_and_nodup {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool} (hG : G.IsSimple) (hn : 0 < G.n) :
    ∀ k u, u < G.n → G.n + 1 - extDepth G D u = k →
      (tourSubtree G D out side u).Nodup ∧
      ∀ d, d ∈ tourSubtree G D out side u ↔
        ∃ e < extM G D,
          (d = outDart G D e ∧ ExtAnc G D u (extSrc G D e)) ∨
          (d = inDart G D e ∧ ExtAnc G D u (extDst G D e) ∧ extDst G D e ≠ u ∨
           (d = inDart G D e ∧ extIsTree G D e = false ∧ extDst G D e = u ∧
            ExtAnc G D u (extSrc G D e))) := by
  intro k
  induction k with
  | zero => intro u hu h; have := extDepth_lt (D := D) hG hn hu; wr_omega
  | succ k ih =>
    intro u hu hk
    rw [tourSubtree_unfold hout hG hn hu]
    -- Characterize each `edgeBlock e` for `e ∈ outExt u`.
    have hblk : ∀ e ∈ outExt G D out side u,
        (edgeBlock G D out side e).Nodup ∧
        ∀ d, d ∈ edgeBlock G D out side e ↔
          d = outDart G D e ∨
          (extIsTree G D e = true ∧
            (d = inDart G D e ∨
             (∃ e' < extM G D,
                (d = outDart G D e' ∧ ExtAnc G D (extDst G D e) (extSrc G D e')) ∨
                (d = inDart G D e' ∧ ExtAnc G D (extDst G D e) (extDst G D e') ∧
                  extDst G D e' ≠ extDst G D e) ∨
                (d = inDart G D e' ∧ extIsTree G D e' = false ∧
                  (extDst G D e' = extDst G D e ∨ extDst G D e' = u) ∧
                  ExtAnc G D (extDst G D e) (extSrc G D e'))))) := by
      intro e he
      obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn hu e).mp he
      unfold edgeBlock
      split_ifs with ht
      · have hdst_lt := (extEdge_props hG hn he_lt).2.1
        have hsucc := extTree_depth_succ hG hn he_lt ht
        rw [he_src] at hsucc
        obtain ⟨ht_nd, ht_mem⟩ := ih (extDst G D e) hdst_lt (by wr_omega)
        obtain ⟨hR_nd, hL_nd, hR_mem, hL_mem⟩ := inRL_spec (side := side) hout hG hn he_lt ht
        -- Helper: for any `d ∈ tourSubtree (extDst e)`, its edge `e'` has `extDepth (extSrc e') ≥ extDepth (extDst e)`,
        -- and if `d = inDart b` then `extDst b ≠ u` (since `extDepth u < extDepth (extDst e)`).
        have hd_tour_ne : ∀ d ∈ tourSubtree G D out side (extDst G D e),
            d ≠ outDart G D e ∧ d ≠ inDart G D e ∧
            d ∉ inR G D out side e ∧ d ∉ inL G D out side e := by
          intro d hd
          obtain ⟨e', he', h1 | h2 | h3⟩ := (ht_mem d).mp hd
          · rcases h1 with ⟨rfl, hanc⟩
            have hdepth := (extAnc_depth_le hG hn (extEdge_props hG hn he').1 hanc).2.1
            have hne_e : e' ≠ e := fun h => by subst h; rw [he_src] at hdepth; wr_omega
            have dp := dart_props hG hn he_lt
            have dp' := dart_props hG hn he'
            refine ⟨fun h => hne_e (by wr_omega), fun h => hne_e (by wr_omega), fun hr => ?_, fun hl => ?_⟩
            · obtain ⟨b, hb, _, _, _, _, heq⟩ := (hR_mem _).mp hr
              have dpb := dart_props (D := D) hG hn (e := b) (by unfold extM; wr_omega)
              have : e' = b := by wr_omega
              subst this; exact dp'.2.2.2.2.1 heq
            · obtain ⟨b, hb, _, _, _, _, heq⟩ := (hL_mem _).mp hl
              have dpb := dart_props (D := D) hG hn (e := b) (by unfold extM; wr_omega)
              have : e' = b := by wr_omega
              subst this; exact dp'.2.2.2.2.1 heq
          · rcases h2 with ⟨rfl, hanc, hne_d⟩
            have hne_e : e' ≠ e := fun h => by subst h; exact hne_d rfl
            have dp := dart_props hG hn he_lt
            have dp' := dart_props hG hn he'
            have hdepth := (extAnc_depth_le hG hn (extEdge_props hG hn he').2.1 hanc).2.1
            refine ⟨fun h => hne_e (by wr_omega), fun h => hne_e (by wr_omega), fun hr => ?_, fun hl => ?_⟩
            · obtain ⟨b, hb, _, _, hbdst, _, heq⟩ := (hR_mem _).mp hr
              have dpb := dart_props (D := D) hG hn (e := b) (by unfold extM; wr_omega)
              have : e' = b := by wr_omega
              subst this
              have : extDst G D e' = u := by simp [extDst, hb, hbdst, he_src]
              rw [this] at hdepth; wr_omega
            · obtain ⟨b, hb, _, _, hbdst, _, heq⟩ := (hL_mem _).mp hl
              have dpb := dart_props (D := D) hG hn (e := b) (by unfold extM; wr_omega)
              have : e' = b := by wr_omega
              subst this
              have : extDst G D e' = u := by simp [extDst, hb, hbdst, he_src]
              rw [this] at hdepth; wr_omega
          · rcases h3 with ⟨rfl, hbk, hdst_eq, _⟩
            have hne_e : e' ≠ e := fun h => by subst h; rw [ht] at hbk; cases hbk
            have dp := dart_props hG hn he_lt
            have dp' := dart_props hG hn he'
            refine ⟨fun h => hne_e (by wr_omega), fun h => hne_e (by wr_omega), fun hr => ?_, fun hl => ?_⟩
            · obtain ⟨b, hb, _, _, hbdst, _, heq⟩ := (hR_mem _).mp hr
              have dpb := dart_props (D := D) hG hn (e := b) (by unfold extM; wr_omega)
              have : e' = b := by wr_omega
              subst this
              have : extDst G D e' = u := by simp [extDst, hb, hbdst, he_src]
              rw [this] at hdst_eq
              have := extEdge_props hG hn he_lt; rw [he_src] at this; exact this.2.2.1 hdst_eq
            · obtain ⟨b, hb, _, _, hbdst, _, heq⟩ := (hL_mem _).mp hl
              have dpb := dart_props (D := D) hG hn (e := b) (by unfold extM; wr_omega)
              have : e' = b := by wr_omega
              subst this
              have : extDst G D e' = u := by simp [extDst, hb, hbdst, he_src]
              rw [this] at hdst_eq
              have := extEdge_props hG hn he_lt; rw [he_src] at this; exact this.2.2.1 hdst_eq
        have hdisj_RL : ∀ d ∈ inR G D out side e, d ∉ inL G D out side e := by
          intro d h1 h2
          obtain ⟨b₁, hb₁, _, _, _, hs₁, rfl⟩ := (hR_mem d).mp h1
          obtain ⟨b₂, hb₂, _, _, _, hs₂, heq⟩ := (hL_mem _).mp h2
          have d1 := (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.2.1
          have d2 := (dart_props (D := D) hG hn (e := b₂) (by unfold extM; wr_omega)).2.2.2.1
          have : b₁ = b₂ := by wr_omega
          subst this; rw [hs₁] at hs₂; cases hs₂
        have hnot_RL : ∀ d, (d = outDart G D e ∨ d = inDart G D e) →
            d ∉ inR G D out side e ∧ d ∉ inL G D out side e := by
          intro d hd
          have dd : d / 2 = e := by
            rcases hd with rfl | rfl
            · exact (dart_props hG hn he_lt).2.2.1
            · exact (dart_props hG hn he_lt).2.2.2.1
          constructor
          · intro hr
            obtain ⟨b, hb, hbk, _, _, _, rfl⟩ := (hR_mem d).mp hr
            have : e = b := by have := (dart_props (D := D) hG hn (e := b) (by unfold extM; wr_omega)).2.2.2.1; wr_omega
            subst this; simp [extIsTree, hb, hbk] at ht
          · intro hl
            obtain ⟨b, hb, hbk, _, _, _, rfl⟩ := (hL_mem d).mp hl
            have : e = b := by have := (dart_props (D := D) hG hn (e := b) (by unfold extM; wr_omega)).2.2.2.1; wr_omega
            subst this; simp [extIsTree, hb, hbk] at ht
        refine ⟨?_, fun d => ?_⟩
        · simp only [List.append_assoc, List.cons_append, List.nil_append,
            List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons]
          refine ⟨hR_nd, ⟨?_, ht_nd, ⟨(hnot_RL _ (Or.inr rfl)).2, hL_nd⟩, ?_⟩, ?_⟩
          · rintro (h | h | h)
            · exact (hd_tour_ne _ h).1 rfl
            · exact (dart_props hG hn he_lt).2.2.2.2.1 h
            · exact (hnot_RL _ (Or.inl rfl)).2 h
          · intro x hx y hy heq; subst heq
            rcases hy with hy | hy
            · exact (hd_tour_ne x hx).2.1 hy
            · exact (hd_tour_ne x hx).2.2.2 hy
          · intro x hx y hy heq; subst heq
            rcases hy with hy | hy | hy | hy
            · exact (hnot_RL _ (Or.inl hy)).1 hx
            · exact (hd_tour_ne x hy).2.2.1 hx
            · exact (hnot_RL _ (Or.inr hy)).1 hx
            · exact hdisj_RL x hx hy
        · simp only [List.mem_append, List.mem_singleton, hR_mem, hL_mem, ht_mem, ht, true_and, he_src]
          constructor
          · intro hd
            rcases hd with (((⟨b, hb, hbk, hanc, hbdst, _, rfl⟩ | rfl) |
                ⟨e', he', h1 | h2 | h3⟩) | rfl) | ⟨b, hb, hbk, hanc, hbdst, _, rfl⟩
            · exact Or.inr (Or.inr ⟨b, by unfold extM; wr_omega, Or.inr (Or.inr
                ⟨rfl, by simp [extIsTree, hb, hbk], Or.inr (by simp [extDst, hb, hbdst]),
                  by simpa [extSrc, hb] using hanc⟩)⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨e', he', Or.inl h1⟩)
            · exact Or.inr (Or.inr ⟨e', he', Or.inr (Or.inl h2)⟩)
            · exact Or.inr (Or.inr ⟨e', he', Or.inr (Or.inr ⟨h3.1, h3.2.1, Or.inl h3.2.2.1, h3.2.2.2⟩)⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨b, by unfold extM; wr_omega, Or.inr (Or.inr
                ⟨rfl, by simp [extIsTree, hb, hbk], Or.inr (by simp [extDst, hb, hbdst]),
                  by simpa [extSrc, hb] using hanc⟩)⟩)
          · rintro (rfl | rfl | ⟨e', he', h1 | h2 | ⟨rfl, hbk, hdst_or, hanc⟩⟩)
            · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
            · exact Or.inl (Or.inr rfl)
            · exact Or.inl (Or.inl (Or.inr ⟨e', he', Or.inl h1⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨e', he', Or.inr (Or.inl h2)⟩))
            · rcases hdst_or with hdst_e | hdst_u
              · exact Or.inl (Or.inl (Or.inr ⟨e', he', Or.inr (Or.inr ⟨rfl, hbk, hdst_e, hanc⟩)⟩))
              · have he'_m : e' < G.m := by by_contra hge; simp [extIsTree, hge] at hbk
                have he'_f : D.isTree e' = false := by simp [extIsTree, he'_m] at hbk; exact hbk
                have he'_dst : D.edgeDst e' = u := by simpa [extDst, he'_m] using hdst_u
                have he'_anc : ExtAnc G D (extDst G D e) (D.edgeSrc e') := by
                  simpa [extSrc, he'_m] using hanc
                cases hsb : side e'
                · exact Or.inr ⟨e', he'_m, he'_f, he'_anc, he'_dst, hsb, rfl⟩
                · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨e', he'_m, he'_f, he'_anc, he'_dst, hsb, rfl⟩)))
      · refine ⟨List.nodup_singleton _, fun d => ?_⟩
        simp [ht]
    -- Now combine across `e ∈ outExt u`!
    have hmem_all : ∀ d, d ∈ (outExt G D out side u).flatMap (edgeBlock G D out side) ↔
        ∃ e < extM G D,
          (d = outDart G D e ∧ ExtAnc G D u (extSrc G D e)) ∨
          (d = inDart G D e ∧ ExtAnc G D u (extDst G D e) ∧ extDst G D e ≠ u ∨
           (d = inDart G D e ∧ extIsTree G D e = false ∧ extDst G D e = u ∧
            ExtAnc G D u (extSrc G D e))) := by
      intro d
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨e, he, hd⟩
        obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn hu e).mp he
        rcases ((hblk e he).2 d).mp hd with rfl | ⟨ht, rfl | ⟨e', he', h1 | h2 | h3⟩⟩
        · exact ⟨e, he_lt, Or.inl ⟨rfl, he_src ▸ Relation.ReflTransGen.refl⟩⟩
        · have hstep : IsParent (extParentEdge G D) (extSrc G D) u (extDst G D e) :=
            ⟨e, extTree_parent hG hn he_lt ht, he_src⟩
          have hne_du : extDst G D e ≠ u := by
            have := (extEdge_props hG hn he_lt).2.2.1; rw [he_src] at this; exact this.symm
          exact ⟨e, he_lt, Or.inr (Or.inl ⟨rfl, Relation.ReflTransGen.single hstep, hne_du⟩)⟩
        · have hstep : IsParent (extParentEdge G D) (extSrc G D) u (extDst G D e) :=
            ⟨e, extTree_parent hG hn he_lt ht, he_src⟩
          exact ⟨e', he', Or.inl ⟨h1.1, Relation.ReflTransGen.head hstep h1.2⟩⟩
        · have hstep : IsParent (extParentEdge G D) (extSrc G D) u (extDst G D e) :=
            ⟨e, extTree_parent hG hn he_lt ht, he_src⟩
          have hne_du : extDst G D e' ≠ u := by
            intro heq; rw [heq] at h2
            have hd1 := extTree_depth_succ hG hn he_lt ht
            have hd2 := (extAnc_depth_le hG hn hu h2.2.1).2.1
            rw [he_src] at hd1; wr_omega
          exact ⟨e', he', Or.inr (Or.inl ⟨h2.1, Relation.ReflTransGen.head hstep h2.2.1, hne_du⟩)⟩
        · have hstep : IsParent (extParentEdge G D) (extSrc G D) u (extDst G D e) :=
            ⟨e, extTree_parent hG hn he_lt ht, he_src⟩
          rcases h3.2.2.1 with hdst_e | hdst_u
          · have hne_du : extDst G D e' ≠ u := by
              rw [hdst_e]; have := (extEdge_props hG hn he_lt).2.2.1; rw [he_src] at this; exact this.symm
            exact ⟨e', he', Or.inr (Or.inl ⟨h3.1, hdst_e ▸ Relation.ReflTransGen.single hstep, hne_du⟩)⟩
          · exact ⟨e', he', Or.inr (Or.inr ⟨h3.1, h3.2.1, hdst_u, Relation.ReflTransGen.head hstep h3.2.2.2⟩)⟩
      · rintro ⟨e', he', ⟨rfl, hanc⟩ | ⟨rfl, hanc, hne_d⟩ | ⟨rfl, hbk, hdst_u, hanc⟩⟩
        · have hsrc_lt := (extEdge_props hG hn he').1
          by_cases heq : u = extSrc G D e'
          · have he'_mem := (outExt_mem_iff (side := side) hout hG hn hu e').mpr ⟨he', heq.symm⟩
            exact ⟨e', he'_mem, ((hblk e' he'_mem).2 _).mpr (Or.inl rfl)⟩
          · obtain ⟨c, hc_lt, hct, hc_src, hc_anc⟩ := extAnc_exists_child hG hn hsrc_lt hanc heq
            have hc_mem := (outExt_mem_iff (side := side) hout hG hn hu c).mpr ⟨hc_lt, hc_src⟩
            exact ⟨c, hc_mem, ((hblk c hc_mem).2 _).mpr (Or.inr ⟨hct, Or.inr ⟨e', he', Or.inl ⟨rfl, hc_anc⟩⟩⟩)⟩
        · have hdst_lt := (extEdge_props hG hn he').2.1
          obtain ⟨c, hc_lt, hct, hc_src, hc_anc⟩ := extAnc_exists_child hG hn hdst_lt hanc hne_d.symm
          have hc_mem := (outExt_mem_iff (side := side) hout hG hn hu c).mpr ⟨hc_lt, hc_src⟩
          by_cases hcd : extDst G D e' = extDst G D c
          · cases ht' : extIsTree G D e'
            · have he'_m : e' < G.m := by by_contra hge; simp [extIsTree, hge] at ht'
              have he'_f : D.isTree e' = false := by simp [extIsTree, he'_m] at ht'; exact ht'
              have hsrc_lt := (D.edge_lt hG he'_m).1
              have hanc_s : ExtAnc G D (extDst G D c) (extSrc G D e') := by
                have hba := extAnc_of_anc hG hsrc_lt (D.back_anc e' he'_m he'_f)
                have h1 : extDst G D e' = D.edgeDst e' := by simp [extDst, he'_m]
                have h2 : extSrc G D e' = D.edgeSrc e' := by simp [extSrc, he'_m]
                rw [← hcd, h1, h2]; exact hba
              exact ⟨c, hc_mem, ((hblk c hc_mem).2 _).mpr
                (Or.inr ⟨hct, Or.inr ⟨e', he', Or.inr (Or.inr ⟨rfl, ht', Or.inl hcd, hanc_s⟩)⟩⟩)⟩
            · have hp1 := extTree_parent hG hn he' ht'
              have hp2 := extTree_parent hG hn hc_lt hct
              rw [hcd] at hp1; rw [hp1] at hp2
              have : e' = c := Option.some.inj hp2
              subst this
              exact ⟨e', hc_mem, ((hblk e' hc_mem).2 _).mpr (Or.inr ⟨hct, Or.inl rfl⟩)⟩
          · exact ⟨c, hc_mem, ((hblk c hc_mem).2 _).mpr
              (Or.inr ⟨hct, Or.inr ⟨e', he', Or.inr (Or.inl ⟨rfl, hc_anc, hcd⟩)⟩⟩)⟩
        · have hsrc_lt := (extEdge_props hG hn he').1
          have hne_s : u ≠ extSrc G D e' := by
            rw [← hdst_u]; exact (extEdge_props hG hn he').2.2.1.symm
          obtain ⟨c, hc_lt, hct, hc_src, hc_anc⟩ := extAnc_exists_child hG hn hsrc_lt hanc hne_s
          have hc_mem := (outExt_mem_iff (side := side) hout hG hn hu c).mpr ⟨hc_lt, hc_src⟩
          exact ⟨c, hc_mem, ((hblk c hc_mem).2 _).mpr
            (Or.inr ⟨hct, Or.inr ⟨e', he', Or.inr (Or.inr ⟨rfl, hbk, Or.inr hdst_u, hc_anc⟩)⟩⟩)⟩
    refine ⟨?_, hmem_all⟩
    -- Prove `Nodup` of the `flatMap`!
    rw [List.nodup_flatMap]
    refine ⟨fun e he => (hblk e he).1, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (outExt_nodup (side := side) hout hu)
    intro e₁ e₂ he₁ he₂ hne d hd₁ hd₂
    obtain ⟨he₁_lt, he₁_src⟩ := (outExt_mem_iff hout hG hn hu e₁).mp he₁
    obtain ⟨he₂_lt, he₂_src⟩ := (outExt_mem_iff hout hG hn hu e₂).mp he₂
    -- Directly show `d/2 = e` or `ExtAnc (extDst e) (extSrc (d/2))`!
    have hown' : ∀ e (he : e ∈ outExt G D out side u), d ∈ edgeBlock G D out side e →
        d / 2 = e ∨ (extIsTree G D e = true ∧ ExtAnc G D (extDst G D e) (extSrc G D (d / 2))) := by
      intro e he hde
      obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn hu e).mp he
      rcases ((hblk e he).2 d).mp hde with rfl | ⟨ht, rfl | ⟨e', he', h1 | h2 | h3⟩⟩
      · exact Or.inl (dart_props hG hn he_lt).2.2.1
      · exact Or.inl (dart_props hG hn he_lt).2.2.2.1
      · rcases h1 with ⟨rfl, hanc⟩
        rw [(dart_props hG hn he').2.2.1]; exact Or.inr ⟨ht, hanc⟩
      · rcases h2 with ⟨rfl, hanc, hne_d⟩
        rw [(dart_props hG hn he').2.2.2.1]
        -- `extDst e'` is a strict descendant of `extDst e`, so `extSrc e'` is a descendant of `extDst e`!
        cases ht' : extIsTree G D e'
        · have he'_m : e' < G.m := by by_contra hge; simp [extIsTree, hge] at ht'
          have he'_f : D.isTree e' = false := by simp [extIsTree, he'_m] at ht'; exact ht'
          have hsrc_lt := (D.edge_lt hG he'_m).1
          have hba := extAnc_of_anc hG hsrc_lt (D.back_anc e' he'_m he'_f)
          have h1' : extDst G D e' = D.edgeDst e' := by simp [extDst, he'_m]
          have h2' : extSrc G D e' = D.edgeSrc e' := by simp [extSrc, he'_m]
          exact Or.inr ⟨ht, hanc.trans (h1' ▸ h2' ▸ hba)⟩
        · have hp' : IsParent (extParentEdge G D) (extSrc G D) (extSrc G D e') (extDst G D e') :=
            ⟨e', extTree_parent hG hn he' ht', rfl⟩
          exact Or.inr ⟨ht, by
            rcases Relation.ReflTransGen.cases_tail hanc with heq | ⟨p, hp_anc, hp_step⟩
            · exact absurd heq hne_d
            · rw [isParent_unique hp' hp_step]; exact hp_anc⟩
      · rcases h3 with ⟨rfl, _, _, hanc⟩
        rw [(dart_props hG hn he').2.2.2.1]; exact Or.inr ⟨ht, hanc⟩
    rcases hown' e₁ he₁ hd₁ with heq1 | ⟨ht₁, hanc₁⟩ <;>
    rcases hown' e₂ he₂ hd₂ with heq2 | ⟨ht₂, hanc₂⟩
    · exact hne (heq1.symm.trans heq2)
    · rw [heq1, he₁_src] at hanc₂
      have hd1 := extTree_depth_succ hG hn he₂_lt ht₂
      have hd2 := (extAnc_depth_le hG hn hu hanc₂).2.1
      rw [he₂_src] at hd1; wr_omega
    · rw [heq2, he₂_src] at hanc₁
      have hd1 := extTree_depth_succ hG hn he₁_lt ht₁
      have hd2 := (extAnc_depth_le hG hn hu hanc₁).2.1
      rw [he₁_src] at hd1; wr_omega
    · have hd_lt : d / 2 < extM G D := by
        obtain ⟨e', he', h1 | h2 | h3⟩ := (hmem_all d).mp (List.mem_flatMap.mpr ⟨e₁, he₁, hd₁⟩)
        · rw [h1.1, (dart_props hG hn he').2.2.1]; exact he'
        · rw [h2.1, (dart_props hG hn he').2.2.2.1]; exact he'
        · rw [h3.1, (dart_props hG hn he').2.2.2.1]; exact he'
      have hsrc_lt := (extEdge_props hG hn hd_lt).1
      exact hne (extAnc_child_unique hG hn hsrc_lt he₁_lt ht₁ he₁_src he₂_lt ht₂ he₂_src hanc₁ hanc₂)

/-- `tourSubtree (primaryRoot G D)` is a permutation of `List.range (2 * extM G D)`. -/
private theorem tourSubtree_perm {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool} (hG : G.IsSimple) (hn : 0 < G.n) :
    (tourSubtree G D out side (primaryRoot G D)).Perm (List.range (2 * extM G D)) := by
  have hpr := primaryRoot_spec (D := D) hG hn
  obtain ⟨hnd, hmem⟩ := tourSubtree_mem_and_nodup hout hG hn _ (primaryRoot G D) hpr.1 rfl
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun d => ?_
  rw [hmem, List.mem_range]
  constructor
  · rintro ⟨e, he, ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _, _⟩⟩
    · exact (dart_props hG hn he).1
    · exact (dart_props hG hn he).2.1
    · exact (dart_props hG hn he).2.1
  · intro hd_lt
    wr_set e := d / 2
    have he_lt : e < extM G D := by wr_omega
    have dp := dart_props hG hn he_lt
    have hep := extEdge_props hG hn he_lt
    have hcases : d = outDart G D e ∨ d = inDart G D e := by
      have ho := dp.2.2.1; have hi := dp.2.2.2.1; have hne := dp.2.2.2.2.1; wr_omega
    rcases hcases with hd_eq | hd_eq
    · exact ⟨e, he_lt, Or.inl ⟨hd_eq, extAnc_primaryRoot hG hn hep.1⟩⟩
    · by_cases hdst_r : extDst G D e = primaryRoot G D
      · cases ht : extIsTree G D e
        · exact ⟨e, he_lt, Or.inr (Or.inr ⟨hd_eq, ht, hdst_r, extAnc_primaryRoot hG hn hep.1⟩)⟩
        · have hp := extTree_parent hG hn he_lt ht
          rw [hdst_r] at hp
          have hnone : extParentEdge G D (primaryRoot G D) = none := by
            unfold extParentEdge
            rw [hpr.2.1, List.idxOf?_eq_none_iff.mpr hpr.2.2]
          rw [hnone] at hp; cases hp
      · exact ⟨e, he_lt, Or.inr (Or.inl ⟨hd_eq, extAnc_primaryRoot hG hn hep.2.1, hdst_r⟩)⟩

/-- Helper: cyclic successor of `l[i]` in a `Nodup` list `l` is `l[(i + 1) % l.length]`. -/
private theorem nextInList_getElem {l : List ℕ} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    nextInList l (l[i]'hi) = l[(i + 1) % l.length]'(Nat.mod_lt _ (by wr_omega)) := by
  have hidx : l.idxOf? (l[i]'hi) = some i := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hi, rfl, fun j hj heq => ?_⟩
    have := (List.Nodup.getElem_inj_iff hnd).mp heq; wr_omega
  dsimp only [nextInList]; rw [hidx]; dsimp only
  exact List.getD_eq_getElem _ _ (Nat.mod_lt _ (by wr_omega))

/-- Helper: if `a, b` are adjacent (`l = pref ++ [a, b] ++ suff`) in a `Nodup` list `l`, then
`nextInList l a = b`. -/
private theorem nextInList_adj {l : List ℕ} (hnd : l.Nodup) {a b : ℕ}
    (hadj : ∃ p s, l = p ++ a :: b :: s) : nextInList l a = b := by
  obtain ⟨p, s, rfl⟩ := hadj
  have hi : p.length < (p ++ a :: b :: s).length := by simp
  have ha : (p ++ a :: b :: s)[p.length]'hi = a := by simp
  have hstep := nextInList_getElem hnd hi
  rw [ha] at hstep
  rw [hstep]
  have hlt : p.length + 1 < (p ++ a :: b :: s).length := by simp
  simp only [Nat.mod_eq_of_lt hlt]
  simp [List.getElem_append_right]

/-- Helper: if `l` is `Nodup` and `l = a :: rest`, then `nextInList l (l.getLast _) = a`. -/
private theorem nextInList_last {l : List ℕ} (hnd : l.Nodup) (hne : l ≠ []) :
    nextInList l (l.getLast hne) = l.head hne := by
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hi : l.length - 1 < l.length := by wr_omega
  have hlast : l[l.length - 1]'hi = l.getLast hne := (List.getLast_eq_getElem hne).symm
  rw [← hlast, nextInList_getElem hnd hi]
  have hmod : (l.length - 1 + 1) % l.length = 0 := by rw [Nat.sub_add_cancel hpos, Nat.mod_self]
  simp only [hmod]
  exact (List.head_eq_getElem hne).symm

/-- Adjacent-step property for a list `xs` with respect to `R.nextDart ∘ enterDart`. -/
private def AdjStep (G : Graph) (D : DfsForest G) (R : RotationSystem) (xs : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < xs.length),
    R.nextDart (enterDart G D (xs[i]'(by wr_omega))) = xs[i + 1]'hi

private theorem adjStep_append {D : DfsForest G} {R : RotationSystem} {xs ys : List ℕ}
    (hx : AdjStep G D R xs) (hy : AdjStep G D R ys)
    (hlink : ∀ (h1 : xs ≠ []) (h2 : ys ≠ []),
      R.nextDart (enterDart G D (xs.getLast h1)) = ys.head h2) :
    AdjStep G D R (xs ++ ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < xs.length
  · rw [List.getElem_append_left (by wr_omega), List.getElem_append_left h1]
    exact hx i h1
  · by_cases h2 : i < xs.length
    · have hi_eq : i = xs.length - 1 := by wr_omega
      have hx_ne : xs ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      have hy_ne : ys ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      rw [List.getElem_append_left h2, List.getElem_append_right (by wr_omega)]
      have hlast : xs[i]'h2 = xs.getLast hx_ne := by
        rw [List.getLast_eq_getElem hx_ne]; congr 1
      have hhead : ys[i + 1 - xs.length]'(by wr_omega) = ys.head hy_ne := by
        rw [List.head_eq_getElem hy_ne]; congr 1; wr_omega
      rw [hlast, hhead]
      exact hlink hx_ne hy_ne
    · rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by wr_omega)]
      have hidx : i + 1 - xs.length = (i - xs.length) + 1 := by wr_omega
      simp only [hidx]
      exact hy (i - xs.length) (by wr_omega)

/-- Inductive local-step invariant of `tourSubtree u`:
1. `AdjStep (tourSubtree u)`.
2. `tourSubtree u = [] ↔ (outExt u).flatMap edgeRot = []`.
3. When nonempty, `head (tourSubtree u) = head ((outExt u).flatMap edgeRot)` and
   `enterDart (getLast (tourSubtree u)) = getLast ((outExt u).flatMap edgeRot)`. -/
private theorem tourSubtree_adjStep {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool} (hG : G.IsSimple) (hn : 2 ≤ G.n) :
    let R := buildRotSystem G D out side
    ∀ k u, u < G.n → G.n + 1 - extDepth G D u = k →
      AdjStep G D R (tourSubtree G D out side u) ∧
      ((tourSubtree G D out side u = [] ↔
        ((outExt G D out side u).flatMap (edgeRot G D out side)) = []) ∧
       ∀ (h1 : tourSubtree G D out side u ≠ [])
         (h2 : ((outExt G D out side u).flatMap (edgeRot G D out side)) ≠ []),
         (tourSubtree G D out side u).head h1 =
           ((outExt G D out side u).flatMap (edgeRot G D out side)).head h2 ∧
         enterDart G D ((tourSubtree G D out side u).getLast h1) =
           ((outExt G D out side u).flatMap (edgeRot G D out side)).getLast h2) := by
  have hn0 : 0 < G.n := by wr_omega
  have hnot1 : ¬ G.n ≤ 1 := by wr_omega
  wr_set R := buildRotSystem G D out side
  have hR_ends : R.ends = extEnds G D := by simp [R, buildRotSystem, hnot1]
  have hR_rot : ∀ v < G.n, R.rot.getD v [] = rotAt G D out side v := by
    intro v hv
    simp only [R, buildRotSystem, hnot1, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp [hv])]
    simp
  -- Helper: if `a, b` are adjacent in `rotAt v`, then `R.nextDart a = b`.
  have hnext_adj : ∀ v < G.n, ∀ a b,
      (∃ p s, rotAt G D out side v = p ++ a :: b :: s) → R.nextDart a = b := by
    intro v hv a b hadj
    obtain ⟨p, s, hrot⟩ := hadj
    have ha_mem : a ∈ rotAt G D out side v := by rw [hrot]; simp
    obtain ⟨e, he_lt, ⟨rfl, hsrc⟩ | ⟨rfl, hdst⟩⟩ := ((rotAt_spec hout hG hn hv).2.2 a).mp ha_mem
    · have horig : R.origin (outDart G D e) = v := by
        rw [(dart_props hG hn0 he_lt).2.2.2.2.2.2.2 R hR_ends |>.1, hsrc]
      dsimp only [RotationSystem.nextDart]
      rw [horig, hR_rot v hv]
      exact nextInList_adj (rotAt_spec hout hG hn hv).1 ⟨p, s, hrot⟩
    · have horig : R.origin (inDart G D e) = v := by
        rw [(dart_props hG hn0 he_lt).2.2.2.2.2.2.2 R hR_ends |>.2, hdst]
      dsimp only [RotationSystem.nextDart]
      rw [horig, hR_rot v hv]
      exact nextInList_adj (rotAt_spec hout hG hn hv).1 ⟨p, s, hrot⟩
  -- Helper: for any back dart list `l` that is a contiguous sublist of `rotAt v`, `AdjStep l`!
  have hadj_back_sub : ∀ v < G.n, ∀ l,
      (∀ d ∈ l, extIsTree G D (d / 2) = false) →
      (∃ p s, rotAt G D out side v = p ++ l ++ s) →
      AdjStep G D R l := by
    intro v hv l hbk ⟨p, s, hrot⟩ i hi
    have hdi : extIsTree G D ((l[i]'(by wr_omega)) / 2) = false := hbk _ (List.getElem_mem _)
    simp only [enterDart, hdi, Bool.false_eq_true, ↓reduceIte]
    apply hnext_adj v hv
    refine ⟨p ++ l.take i, l.drop (i + 2) ++ s, ?_⟩
    have hsplit : l = l.take i ++ l[i]'(by wr_omega) :: l[i + 1]'hi :: l.drop (i + 2) := by
      have h1 := (List.take_append_drop i l).symm
      rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_getElem_cons hi] at h1
      exact h1
    have hsp : l ++ s = l.take i ++ l[i]'(by wr_omega) :: l[i + 1]'hi :: (l.drop (i + 2) ++ s) := by
      rw [← List.cons_append, ← List.cons_append, ← List.append_assoc, ← hsplit]
    rw [hrot, List.append_assoc, hsp, ← List.append_assoc]
  dsimp only
  intro k
  induction k with
  | zero => intro u hu h; have := extDepth_lt (D := D) hG hn0 hu; wr_omega
  | succ k ih =>
    intro u hu hk
    -- First prove the 3 properties for every `e ∈ outExt u` (each `edgeBlock e` vs `edgeRot e`),
    -- and note `edgeRot e` is ALWAYS nonempty (`outDart e ∈ edgeRot e`).
    have hblk_step : ∀ e ∈ outExt G D out side u,
        (∃ p s, rotAt G D out side u = p ++ edgeRot G D out side e ++ s) →
        AdjStep G D R (edgeBlock G D out side e) ∧
        ∀ (h1 : edgeBlock G D out side e ≠ []) (h2 : edgeRot G D out side e ≠ []),
          (edgeBlock G D out side e).head h1 = (edgeRot G D out side e).head h2 ∧
          enterDart G D ((edgeBlock G D out side e).getLast h1) =
            (edgeRot G D out side e).getLast h2 := by
      intro e he ⟨p, s, hrot_u⟩
      obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn0 hu e).mp he
      unfold edgeRot at hrot_u
      unfold edgeBlock edgeRot
      split_ifs with ht
      · simp only [ht, ↓reduceIte] at hrot_u
        have hdst_lt := (extEdge_props hG hn0 he_lt).2.1
        have hsucc := extTree_depth_succ hG hn0 he_lt ht
        rw [he_src] at hsucc
        obtain ⟨ih_adj, ih_nil, ih_ends⟩ := ih (extDst G D e) hdst_lt (by wr_omega)
        obtain ⟨_, _, hR_mem, hL_mem⟩ := inRL_spec (side := side) hout hG hn0 he_lt ht
        have hR_bk : ∀ d ∈ inR G D out side e, extIsTree G D (d / 2) = false := fun d hd => by
          obtain ⟨b, hb, hbk, _, _, _, rfl⟩ := (hR_mem d).mp hd
          rw [(dart_props (D := D) hG hn0 (e := b) (by unfold extM; wr_omega)).2.2.2.1]
          simp [extIsTree, hb, hbk]
        have hL_bk : ∀ d ∈ inL G D out side e, extIsTree G D (d / 2) = false := fun d hd => by
          obtain ⟨b, hb, hbk, _, _, _, rfl⟩ := (hL_mem d).mp hd
          rw [(dart_props (D := D) hG hn0 (e := b) (by unfold extM; wr_omega)).2.2.2.1]
          simp [extIsTree, hb, hbk]
        have hrot_v : rotAt G D out side (extDst G D e) =
            inDart G D e :: (outExt G D out side (extDst G D e)).flatMap (edgeRot G D out side) := by
          unfold rotAt; rw [extTree_parent hG hn0 he_lt ht]; rfl
        have hR_adj : AdjStep G D R (inR G D out side e) :=
          hadj_back_sub u hu _ hR_bk ⟨p, [outDart G D e] ++ inL G D out side e ++ s,
            by rw [hrot_u]; simp [List.append_assoc]⟩
        have hL_adj : AdjStep G D R (inL G D out side e) :=
          hadj_back_sub u hu _ hL_bk ⟨p ++ inR G D out side e ++ [outDart G D e], s,
            by rw [hrot_u]; simp [List.append_assoc]⟩
        have hout_ent : enterDart G D (outDart G D e) = inDart G D e := by
          unfold enterDart
          rw [(dart_props hG hn0 he_lt).2.2.1, ht]; simp [inDart]
        have hin_ent : enterDart G D (inDart G D e) = outDart G D e := by
          unfold enterDart
          rw [(dart_props hG hn0 he_lt).2.2.2.1, ht]; simp [(dart_props hG hn0 he_lt).2.2.2.2.2.2.1]
        have hnext_v_last : ∀ d,
            (rotAt G D out side (extDst G D e)).getLast (by rw [hrot_v]; simp) = d →
            R.nextDart d = inDart G D e := by
          intro d hd
          have hmem_v : d ∈ rotAt G D out side (extDst G D e) :=
            hd ▸ List.getLast_mem _
          have horig : R.origin d = extDst G D e := by
            obtain ⟨e', he', ⟨rfl, hsrc'⟩ | ⟨rfl, hdst'⟩⟩ :=
              ((rotAt_spec hout hG hn hdst_lt).2.2 d).mp hmem_v
            · rw [(dart_props hG hn0 he').2.2.2.2.2.2.2 R hR_ends |>.1, hsrc']
            · rw [(dart_props hG hn0 he').2.2.2.2.2.2.2 R hR_ends |>.2, hdst']
          dsimp only [RotationSystem.nextDart]
          rw [horig, hR_rot _ hdst_lt, ← hd, nextInList_last (rotAt_spec hout hG hn hdst_lt).1]
          simp [hrot_v]
        -- Build `AdjStep` of `[outDart e] ++ tourSubtree v ++ [inDart e]`!
        have hmid_adj : AdjStep G D R
            ([outDart G D e] ++ tourSubtree G D out side (extDst G D e) ++ [inDart G D e]) := by
          apply adjStep_append
          · apply adjStep_append (fun _ hi => by simp at hi) ih_adj
            intro _ h2
            simp only [List.getLast_singleton, hout_ent]
            have h2' : ((outExt G D out side (extDst G D e)).flatMap (edgeRot G D out side)) ≠ [] :=
              fun heq => h2 (ih_nil.mpr heq)
            rw [(ih_ends h2 h2').1]
            apply hnext_adj (extDst G D e) hdst_lt
            refine ⟨[], ((outExt G D out side (extDst G D e)).flatMap (edgeRot G D out side)).tail, ?_⟩
            rw [hrot_v]; simp [List.cons_head_tail h2']
          · exact fun _ hi => by simp at hi
          · intro h1 _
            simp only [List.head_singleton]
            by_cases htv : tourSubtree G D out side (extDst G D e) = []
            · have hflat_nil : ((outExt G D out side (extDst G D e)).flatMap (edgeRot G D out side)) = [] :=
                ih_nil.mp htv
              have hlast_eq : ([outDart G D e] ++ tourSubtree G D out side (extDst G D e)).getLast h1 =
                  outDart G D e := by simp [htv]
              rw [hlast_eq, hout_ent]
              exact hnext_v_last (inDart G D e) (by simp [hrot_v, hflat_nil])
            · have hflat_ne : ((outExt G D out side (extDst G D e)).flatMap (edgeRot G D out side)) ≠ [] :=
                fun heq => htv (ih_nil.mpr heq)
              rw [List.getLast_append_of_ne_nil _ htv, (ih_ends htv hflat_ne).2]
              apply hnext_v_last
              simp only [hrot_v, List.getLast_cons hflat_ne]
        -- Combine with `inR e` on the left and `inL e` on the right!
        have hall_adj : AdjStep G D R
            (inR G D out side e ++ [outDart G D e] ++
              tourSubtree G D out side (extDst G D e) ++ [inDart G D e] ++ inL G D out side e) := by
          have hrw : inR G D out side e ++ [outDart G D e] ++
              tourSubtree G D out side (extDst G D e) ++ [inDart G D e] ++ inL G D out side e =
            inR G D out side e ++
              (([outDart G D e] ++ tourSubtree G D out side (extDst G D e) ++ [inDart G D e]) ++
                inL G D out side e) := by simp [List.append_assoc]
          rw [hrw]
          apply adjStep_append hR_adj
          · apply adjStep_append hmid_adj hL_adj
            intro _ hL_ne
            rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_singleton, hin_ent]
            apply hnext_adj u hu
            refine ⟨p ++ inR G D out side e, (inL G D out side e).tail ++ s, ?_⟩
            have hL_eq : inL G D out side e = (inL G D out side e).head hL_ne :: (inL G D out side e).tail :=
              (List.cons_head_tail hL_ne).symm
            rw [hrot_u]
            calc p ++ (inR G D out side e ++ [outDart G D e] ++ inL G D out side e) ++ s
                = p ++ (inR G D out side e ++ [outDart G D e] ++
                    ((inL G D out side e).head hL_ne :: (inL G D out side e).tail)) ++ s := by rw [← hL_eq]
              _ = (p ++ inR G D out side e) ++ outDart G D e :: (inL G D out side e).head hL_ne ::
                    ((inL G D out side e).tail ++ s) := by
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
          · intro hR_ne _
            have hbk_last : extIsTree G D ((inR G D out side e).getLast hR_ne / 2) = false :=
              hR_bk _ (List.getLast_mem hR_ne)
            simp only [enterDart, hbk_last, Bool.false_eq_true, ↓reduceIte,
              List.append_assoc, List.cons_append, List.head_cons]
            apply hnext_adj u hu
            refine ⟨p ++ (inR G D out side e).dropLast, inL G D out side e ++ s, ?_⟩
            have hR_eq : inR G D out side e =
                (inR G D out side e).dropLast ++ [(inR G D out side e).getLast hR_ne] :=
              (List.dropLast_append_getLast hR_ne).symm
            rw [hrot_u]
            calc p ++ (inR G D out side e ++ [outDart G D e] ++ inL G D out side e) ++ s
                = p ++ (((inR G D out side e).dropLast ++ [(inR G D out side e).getLast hR_ne]) ++
                    [outDart G D e] ++ inL G D out side e) ++ s := by rw [← hR_eq]
              _ = (p ++ (inR G D out side e).dropLast) ++ (inR G D out side e).getLast hR_ne ::
                    outDart G D e :: (inL G D out side e ++ s) := by
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
        refine ⟨hall_adj, fun h1 h2 => ⟨?_, ?_⟩⟩
        · by_cases hR_nil : inR G D out side e = []
          · simp [hR_nil]
          · simp only [List.append_assoc]
            rw [List.head_append_of_ne_nil hR_nil, List.head_append_of_ne_nil hR_nil]
        · by_cases hL_nil : inL G D out side e = []
          · simp only [hL_nil, List.append_nil]
            rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_singleton, hin_ent,
              List.getLast_append_of_ne_nil _ (by simp), List.getLast_singleton]
          · rw [List.getLast_append_of_ne_nil _ hL_nil, List.getLast_append_of_ne_nil _ hL_nil]
            have hbk_last : extIsTree G D ((inL G D out side e).getLast hL_nil / 2) = false :=
              hL_bk _ (List.getLast_mem hL_nil)
            simp [enterDart, hbk_last]
      · refine ⟨fun _ hi => by simp at hi, fun _ _ => ⟨rfl, ?_⟩⟩
        simp [enterDart, (dart_props hG hn0 he_lt).2.2.1, ht]
    -- Now induct over suffixes `es` of `outExt u`!
    rw [tourSubtree_unfold hout hG hn0 hu]
    suffices ∀ (pref es : List ℕ),
        outExt G D out side u = pref ++ es →
        AdjStep G D R (es.flatMap (edgeBlock G D out side)) ∧
        ((es.flatMap (edgeBlock G D out side) = [] ↔ es.flatMap (edgeRot G D out side) = []) ∧
         ∀ (h1 : es.flatMap (edgeBlock G D out side) ≠ [])
           (h2 : es.flatMap (edgeRot G D out side) ≠ []),
           (es.flatMap (edgeBlock G D out side)).head h1 =
             (es.flatMap (edgeRot G D out side)).head h2 ∧
           enterDart G D ((es.flatMap (edgeBlock G D out side)).getLast h1) =
             (es.flatMap (edgeRot G D out side)).getLast h2) by
      exact this [] (outExt G D out side u) rfl
    intro pref es
    induction es generalizing pref with
    | nil =>
      intro _; refine ⟨fun _ hi => by simp at hi, ⟨Iff.rfl, fun h1 _ => absurd rfl h1⟩⟩
    | cons e rest ih_es =>
      intro hsplit
      have he_mem : e ∈ outExt G D out side u := by rw [hsplit]; simp
      have hrot_u : ∃ p s, rotAt G D out side u = p ++ edgeRot G D out side e ++ s := by
        refine ⟨(match extParentEdge G D u with | none => [] | some p => [inDart G D p]) ++
            pref.flatMap (edgeRot G D out side),
          rest.flatMap (edgeRot G D out side), ?_⟩
        unfold rotAt; rw [hsplit]; simp [List.append_assoc]
      obtain ⟨he_adj, he_ends⟩ := hblk_step e he_mem hrot_u
      obtain ⟨hr_adj, hr_nil, hr_ends⟩ := ih_es (pref ++ [e]) (by rw [hsplit]; simp)
      have he_blk_ne : edgeBlock G D out side e ≠ [] := by
        unfold edgeBlock; split_ifs <;> simp
      have he_rot_ne : edgeRot G D out side e ≠ [] := by
        unfold edgeRot; split_ifs <;> simp
      simp only [List.flatMap_cons]
      refine ⟨adjStep_append he_adj hr_adj (fun h1 h2 => ?_), ?_, ?_⟩
      · have h2' : rest.flatMap (edgeRot G D out side) ≠ [] := fun h => h2 (hr_nil.mpr h)
        rw [(he_ends h1 he_rot_ne).2, (hr_ends h2 h2').1]
        apply hnext_adj u hu
        refine ⟨(match extParentEdge G D u with | none => [] | some p => [inDart G D p]) ++
            pref.flatMap (edgeRot G D out side) ++ (edgeRot G D out side e).dropLast,
          (rest.flatMap (edgeRot G D out side)).tail, ?_⟩
        unfold rotAt; rw [hsplit]; simp only [List.flatMap_append, List.flatMap_cons]
        have hA := (List.dropLast_append_getLast he_rot_ne).symm
        have hB := (List.cons_head_tail h2').symm
        conv_lhs => rw [hA, hB]
        simp [List.append_assoc]
      · simp [he_blk_ne, he_rot_ne]
      · intro h1 h2
        refine ⟨?_, ?_⟩
        · rw [List.head_append_of_ne_nil he_blk_ne, List.head_append_of_ne_nil he_rot_ne]
          exact (he_ends he_blk_ne he_rot_ne).1
        · by_cases hrest : rest.flatMap (edgeBlock G D out side) = []
          · have hrest' : rest.flatMap (edgeRot G D out side) = [] := hr_nil.mp hrest
            simp only [hrest, hrest', List.append_nil]
            exact (he_ends he_blk_ne he_rot_ne).2
          · have hrest' : rest.flatMap (edgeRot G D out side) ≠ [] := fun h => hrest (hr_nil.mpr h)
            rw [List.getLast_append_of_ne_nil _ hrest, List.getLast_append_of_ne_nil _ hrest']
            exact (hr_ends hrest hrest').2

end TourStep

/-! ## 5. Non-crossing property of back edges in `tourSubtree (primaryRoot G D)` -/

section TourNonCrossing

variable {G : Graph}

/-- The non-crossing involution `τ` on `Fin (2 * extM G D)` induced by `L = tourSubtree r₀`:
fixes tree darts and swaps `(outDart b, inDart b)` for every back edge `b`. -/
private theorem back_order_in_tour {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool} (hG : G.IsSimple) (hn : 0 < G.n) :
    ∀ k u, u < G.n → G.n + 1 - extDepth G D u = k →
      ∀ b₁ b₂, Precedes (backOrder G D out side u) b₁ b₂ →
        Precedes (tourSubtree G D out side u) (outDart G D b₁) (outDart G D b₂) := by
  intro k
  induction k with
  | zero => intro u hu h; have := extDepth_lt (D := D) hG hn hu; wr_omega
  | succ k ih =>
    intro u hu hk b₁ b₂ hprec
    rw [backOrder_unfold hout hG hn hu] at hprec
    rw [tourSubtree_unfold hout hG hn hu]
    -- Helper: `Precedes (es.flatMap f) x y` vs `Precedes (es.flatMap g) (φ x) (φ y)` when
    -- `x ∈ f e → φ x ∈ g e` and `Precedes (f e) x y → Precedes (g e) (φ x) (φ y)`!
    have hmap_prec : ∀ (es : List ℕ), (∀ e ∈ es, e ∈ outExt G D out side u) →
        Precedes (es.flatMap fun e => if extIsTree G D e then backOrder G D out side (extDst G D e) else [e]) b₁ b₂ →
        Precedes (es.flatMap (edgeBlock G D out side)) (outDart G D b₁) (outDart G D b₂) := by
      intro es
      induction es with
      | nil => intro _ h; obtain ⟨i, _, hi, _, _⟩ := h; simp at hi
      | cons e rest ih_es =>
        intro hsub hp
        have he_mem := hsub e (List.mem_cons_self ..)
        obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn hu e).mp he_mem
        have hmem_to_blk : ∀ e' ∈ outExt G D out side u, ∀ b,
            b ∈ (if extIsTree G D e' then backOrder G D out side (extDst G D e') else [e']) →
            outDart G D b ∈ edgeBlock G D out side e' := by
          intro e' he' b hb
          obtain ⟨he'_lt, he'_src⟩ := (outExt_mem_iff hout hG hn hu e').mp he'
          unfold edgeBlock
          split_ifs at hb ⊢ with ht'
          · have hdst_lt := (extEdge_props hG hn he'_lt).2.1
            have hb_spec := ((backOrder_spec hout hG hn _ _ hdst_lt rfl).2 b).mp hb
            have htour_mem := (tourSubtree_mem_and_nodup (side := side) hout hG hn _ _ hdst_lt rfl).2 (outDart G D b)
            simp only [List.mem_append, List.mem_singleton]
            left; left; right
            exact htour_mem.mpr ⟨b, by unfold extM; wr_omega,
              Or.inl ⟨rfl, by simpa [extSrc, hb_spec.1] using hb_spec.2.2⟩⟩
          · rw [List.mem_singleton.mp hb]; exact List.mem_singleton_self _
        simp only [List.flatMap_cons] at hp ⊢
        rcases precedes_append hp with h1 | ⟨h1, h2⟩ | h2
        · -- Both inside `e`'s branch!
          have hblk_prec : Precedes (edgeBlock G D out side e) (outDart G D b₁) (outDart G D b₂) := by
            unfold edgeBlock
            split_ifs at h1 ⊢ with ht
            · have hdst_lt := (extEdge_props hG hn he_lt).2.1
              have hsucc := extTree_depth_succ hG hn he_lt ht
              rw [he_src] at hsucc
              have hmid := ih (extDst G D e) hdst_lt (by wr_omega) b₁ b₂ h1
              have hre : inR G D out side e ++ [outDart G D e] ++
                  tourSubtree G D out side (extDst G D e) ++ [inDart G D e] ++ inL G D out side e =
                  (inR G D out side e ++ [outDart G D e]) ++
                    tourSubtree G D out side (extDst G D e) ++
                    ([inDart G D e] ++ inL G D out side e) := by simp [List.append_assoc]
              rw [hre]
              obtain ⟨i, j, hi, hj, hlt, hxi, hyj⟩ := hmid
              wr_set p := inR G D out side e ++ [outDart G D e]
              refine ⟨p.length + i, p.length + j, by simp; wr_omega, by simp; wr_omega, by wr_omega, ?_, ?_⟩
              · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by wr_omega)]
                simp only [Nat.add_sub_cancel_left]; exact hxi
              · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by wr_omega)]
                simp only [Nat.add_sub_cancel_left]; exact hyj
            · obtain ⟨i, j, hi, hj, hlt, _, _⟩ := h1; simp at hi hj; wr_omega
          obtain ⟨i, j, hi, hj, hlt, hxi, hyj⟩ := hblk_prec
          refine ⟨i, j, by simp; wr_omega, by simp; wr_omega, hlt, ?_, ?_⟩
          · rw [List.getElem_append_left hi]; exact hxi
          · rw [List.getElem_append_left hj]; exact hyj
        · -- `b₁` in `e`'s branch, `b₂` in `rest`'s branch!
          have hm1 : outDart G D b₁ ∈ edgeBlock G D out side e := hmem_to_blk e he_mem b₁ h1
          obtain ⟨e₂, he₂, hb₂⟩ := List.mem_flatMap.mp h2
          have hm2 : outDart G D b₂ ∈ rest.flatMap (edgeBlock G D out side) :=
            List.mem_flatMap.mpr ⟨e₂, he₂, hmem_to_blk e₂ (hsub e₂ (List.mem_cons_of_mem _ he₂)) b₂ hb₂⟩
          obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hm1
          obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp hm2
          refine ⟨i, (edgeBlock G D out side e).length + j, by rw [List.length_append]; wr_omega,
            by rw [List.length_append]; wr_omega, by wr_omega, ?_, ?_⟩
          · rw [List.getElem_append_left hi]; exact hxi
          · rw [List.getElem_append_right (by wr_omega)]; simp only [Nat.add_sub_cancel_left]; exact hyj
        · -- Both in `rest`!
          obtain ⟨i, j, hi, hj, hlt, hxi, hyj⟩ :=
            ih_es (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) h2
          refine ⟨(edgeBlock G D out side e).length + i, (edgeBlock G D out side e).length + j,
            by rw [List.length_append]; wr_omega, by rw [List.length_append]; wr_omega, by wr_omega, ?_, ?_⟩
          · rw [List.getElem_append_right (by wr_omega)]; simp only [Nat.add_sub_cancel_left]; exact hxi
          · rw [List.getElem_append_right (by wr_omega)]; simp only [Nat.add_sub_cancel_left]; exact hyj
    exact hmap_prec (outExt G D out side u) (fun _ h => h) hprec

/-- Helper: if `l = p ++ m ++ s` and `Precedes m x y`, then `Precedes l x y`. -/
private theorem precedes_of_sublist_mid {α : Type*} {p m s : List α} {x y : α}
    (h : Precedes m x y) : Precedes (p ++ m ++ s) x y := by
  obtain ⟨i, j, hi, hj, hlt, hxi, hyj⟩ := h
  refine ⟨p.length + i, p.length + j, by simp; wr_omega, by simp; wr_omega, by wr_omega, ?_, ?_⟩
  · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by wr_omega)]
    simp only [Nat.add_sub_cancel_left]; exact hxi
  · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by wr_omega)]
    simp only [Nat.add_sub_cancel_left]; exact hyj

/-- Helper: if `x ∈ l₁` and `y ∈ l₂`, then `Precedes (l₁ ++ l₂) x y`. -/
private theorem precedes_of_mem_append {α : Type*} {l₁ l₂ : List α} {x y : α}
    (hx : x ∈ l₁) (hy : y ∈ l₂) : Precedes (l₁ ++ l₂) x y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  refine ⟨i, l₁.length + j, by simp; wr_omega, by simp; wr_omega, by wr_omega, ?_, ?_⟩
  · rw [List.getElem_append_left hi]
  · rw [List.getElem_append_right (by wr_omega)]; simp only [Nat.add_sub_cancel_left]

/-- Helper: if `x, y ∈ l` with `l.Nodup`, then `Precedes l x y` is transitive and irreflexive, and
`Precedes (p ++ m ++ s) x y` restricts to `Precedes m x y` when `x, y ∈ m`. -/
private theorem precedes_iff_idx_lt {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) :
    Precedes l (l[i]'hi) (l[j]'hj) ↔ i < j := by
  constructor
  · rintro ⟨i', j', hi', hj', hlt, h1, h2⟩
    have hi_eq := (List.Nodup.getElem_inj_iff hnd).mp h1
    have hj_eq := (List.Nodup.getElem_inj_iff hnd).mp h2
    wr_omega
  · intro hlt; exact ⟨i, j, hi, hj, hlt, rfl, rfl⟩

/-- Helper: `tourSubtree v` appears as a contiguous subinterval of `tourSubtree u` whenever
`ExtAnc G D u v`. -/
private theorem tourSubtree_contiguous {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool} (hG : G.IsSimple) (hn : 0 < G.n)
    {u v : ℕ} (hv : v < G.n) (hanc : ExtAnc G D u v) :
    ∃ p s, tourSubtree G D out side u = p ++ tourSubtree G D out side v ++ s := by
  induction hanc with
  | refl => exact ⟨[], [], by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨e, hpe, hsrc⟩ := hbc
    have hps := extParentEdge_spec (D := D) hG hn hv
    rw [hpe] at hps
    have hb_lt : b < G.n := hsrc ▸ (extEdge_props hG hn hps.1).1
    obtain ⟨p₁, s₁, h1⟩ := ih hb_lt
    have he_mem : e ∈ outExt G D out side b :=
      (outExt_mem_iff hout hG hn hb_lt e).mpr ⟨hps.1, hsrc⟩
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem he_mem
    have htb : tourSubtree G D out side b =
        (l₁.flatMap (edgeBlock G D out side) ++ inR G D out side e ++ [outDart G D e]) ++
          tourSubtree G D out side c ++
          ([inDart G D e] ++ inL G D out side e ++ l₂.flatMap (edgeBlock G D out side)) := by
      rw [tourSubtree_unfold hout hG hn hb_lt, hsplit]
      simp only [List.flatMap_append, List.flatMap_cons, edgeBlock, hps.2.1, ↓reduceIte,
        hps.2.2, List.append_assoc]
    refine ⟨p₁ ++ (l₁.flatMap (edgeBlock G D out side) ++ inR G D out side e ++ [outDart G D e]),
      ([inDart G D e] ++ inL G D out side e ++ l₂.flatMap (edgeBlock G D out side)) ++ s₁, ?_⟩
    rw [h1, htb]; simp [List.append_assoc]

/-- Helper: `edgeBlock c` appears as a contiguous subinterval of `tourSubtree (primaryRoot G D)` for
every edge `c < extM G D`. -/
private theorem edgeBlock_contiguous_root {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool} (hG : G.IsSimple) (hn : 0 < G.n)
    {c : ℕ} (hc : c < extM G D) :
    ∃ p s, tourSubtree G D out side (primaryRoot G D) = p ++ edgeBlock G D out side c ++ s := by
  have hsrc_lt := (extEdge_props hG hn hc).1
  obtain ⟨p₁, s₁, h1⟩ := tourSubtree_contiguous (side := side) hout hG hn hsrc_lt (extAnc_primaryRoot hG hn hsrc_lt)
  have hc_mem := (outExt_mem_iff (side := side) hout hG hn hsrc_lt c).mpr ⟨hc, rfl⟩
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hc_mem
  refine ⟨p₁ ++ l₁.flatMap (edgeBlock G D out side), l₂.flatMap (edgeBlock G D out side) ++ s₁, ?_⟩
  rw [h1, tourSubtree_unfold hout hG hn hsrc_lt, hsplit]
  simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- Helper: if `e₁` precedes `e₂` in `outExt u`, then every dart in `edgeBlock e₁` precedes every
dart in `edgeBlock e₂` in `tourSubtree (primaryRoot G D)`. -/
private theorem precedes_of_edgeBlock_order {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool} (hG : G.IsSimple) (hn : 0 < G.n)
    {u e₁ e₂ d₁ d₂ : ℕ} (hu : u < G.n)
    (hprec : Precedes (outExt G D out side u) e₁ e₂)
    (hd₁ : d₁ ∈ edgeBlock G D out side e₁) (hd₂ : d₂ ∈ edgeBlock G D out side e₂) :
    Precedes (tourSubtree G D out side (primaryRoot G D)) d₁ d₂ := by
  obtain ⟨p₀, s₀, h0⟩ := tourSubtree_contiguous (side := side) hout hG hn hu (extAnc_primaryRoot hG hn hu)
  rw [h0]
  apply precedes_of_sublist_mid
  rw [tourSubtree_unfold hout hG hn hu]
  obtain ⟨i, j, hi, hj, hlt, h1, h2⟩ := hprec
  wr_set es := outExt G D out side u
  have hsplit : es = es.take i ++ [e₁] ++ (es.drop (i + 1)).take (j - i - 1) ++ [e₂] ++ es.drop (j + 1) := by
    have hA := (List.take_append_drop i es).symm
    rw [List.drop_eq_getElem_cons hi, h1] at hA
    have hB := (List.take_append_drop (j - i - 1) (es.drop (i + 1))).symm
    have hj' : j - i - 1 < (es.drop (i + 1)).length := by simp; wr_omega
    rw [List.drop_eq_getElem_cons hj'] at hB
    have hget2 : (es.drop (i + 1))[j - i - 1]'hj' = e₂ := by
      rw [List.getElem_drop]; convert h2 using 2; wr_omega
    have hdrop2 : (es.drop (i + 1)).drop (j - i - 1 + 1) = es.drop (j + 1) := by
      rw [List.drop_drop]; congr 1; wr_omega
    rw [hget2, hdrop2] at hB
    calc es = es.take i ++ e₁ :: es.drop (i + 1) := hA
      _ = es.take i ++ e₁ :: ((es.drop (i + 1)).take (j - i - 1) ++ e₂ :: es.drop (j + 1)) := by rw [← hB]
      _ = es.take i ++ [e₁] ++ (es.drop (i + 1)).take (j - i - 1) ++ [e₂] ++ es.drop (j + 1) := by
          simp [List.append_assoc]
  rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hmid : Precedes
      ((edgeBlock G D out side e₁ ++ ((es.drop (i + 1)).take (j - i - 1)).flatMap (edgeBlock G D out side)) ++
        edgeBlock G D out side e₂) d₁ d₂ :=
    precedes_of_mem_append (List.mem_append_left _ hd₁) hd₂
  have hre : (es.take i).flatMap (edgeBlock G D out side) ++ edgeBlock G D out side e₁ ++
      ((es.drop (i + 1)).take (j - i - 1)).flatMap (edgeBlock G D out side) ++ edgeBlock G D out side e₂ ++
      (es.drop (j + 1)).flatMap (edgeBlock G D out side) =
      (es.take i).flatMap (edgeBlock G D out side) ++
      ((edgeBlock G D out side e₁ ++ ((es.drop (i + 1)).take (j - i - 1)).flatMap (edgeBlock G D out side)) ++
        edgeBlock G D out side e₂) ++
      (es.drop (j + 1)).flatMap (edgeBlock G D out side) := by simp [List.append_assoc]
  rw [hre]
  exact precedes_of_sublist_mid hmid

/-- Helper: LCA comparison for two back edges `b₁ ≠ b₂` whose sources have a common ancestor `w` in
`D` with `D.height (D.edgeDst b₁) < D.height w` and `D.height (D.edgeDst b₂) < D.height w`:
the relative order of `outDart b₁` and `outDart b₂` in `tourSubtree (primaryRoot G D)` obeys the
three rules of `outOrdered_rules`! -/
private theorem outDart_rules_of_common_anc {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool}
    (hG : G.IsSimple) (hn : 0 < G.n)
    (hlr : D.IsLRPartition side) (hunif : LowptUniform D side)
    {b₁ b₂ w : ℕ} (hb₁ : b₁ < G.m) (hbk₁ : D.isTree b₁ = false)
    (hb₂ : b₂ < G.m) (hbk₂ : D.isTree b₂ = false) (hne : b₁ ≠ b₂)
    (hw : w < G.n) (hanc₁ : D.Anc w (D.edgeSrc b₁)) (hanc₂ : D.Anc w (D.edgeSrc b₂))
    (hlt₁ : D.height (D.edgeDst b₁) < D.height w) (hlt₂ : D.height (D.edgeDst b₂) < D.height w) :
    (side b₁ = true → side b₂ = false →
      Precedes (tourSubtree G D out side (primaryRoot G D)) (outDart G D b₁) (outDart G D b₂)) ∧
    (side b₁ = true → side b₂ = true → retH D b₁ < retH D b₂ →
      Precedes (tourSubtree G D out side (primaryRoot G D)) (outDart G D b₂) (outDart G D b₁)) ∧
    (side b₁ = false → side b₂ = false → retH D b₁ < retH D b₂ →
      Precedes (tourSubtree G D out side (primaryRoot G D)) (outDart G D b₁) (outDart G D b₂)) := by
  have hs₁_lt := (D.edge_lt hG hb₁).1
  have hs₂_lt := (D.edge_lt hG hb₂).1
  -- Find a maximal-height common ancestor `v` of `src b₁` and `src b₂` (starting from `w`)!
  suffices ∃ v < G.n, D.Anc w v ∧ D.Anc v (D.edgeSrc b₁) ∧ D.Anc v (D.edgeSrc b₂) ∧
      ∃ e₁ e₂, e₁ ∈ outOrdered D out side v ∧ e₂ ∈ outOrdered D out side v ∧ e₁ ≠ e₂ ∧
        b₁ ∈ D.returnEdges e₁ ∧ b₂ ∈ D.returnEdges e₂ ∧
        outDart G D b₁ ∈ edgeBlock G D out side e₁ ∧
        outDart G D b₂ ∈ edgeBlock G D out side e₂ by
    obtain ⟨v, hv, _, _, _, e₁, e₂, he₁, he₂, hne_e, hret₁, hret₂, hblk₁, hblk₂⟩ := this
    have hnd_ord : (outOrdered D out side v).Nodup :=
      (outOrdered_perm D out side v).nodup_iff.mpr (hout.nodup v hv)
    obtain ⟨i₁, hi₁, hget₁⟩ := List.mem_iff_getElem.mp he₁
    obtain ⟨i₂, hi₂, hget₂⟩ := List.mem_iff_getElem.mp he₂
    have hi_ne : i₁ ≠ i₂ := fun h => hne_e (by subst h; exact hget₁.symm.trans hget₂)
    have hprec_ext : ∀ a b, Precedes (outOrdered D out side v) a b →
        Precedes (outExt G D out side v) a b := by
      intro a b hp
      unfold outExt
      split_ifs
      · obtain ⟨i, j, hi, hj, hlt, hx, hy⟩ := hp
        exact ⟨i, j, by simp; wr_omega, by simp; wr_omega, hlt,
          by rw [List.getElem_append_left hi]; exact hx,
          by rw [List.getElem_append_left hj]; exact hy⟩
      · exact hp
    have h12_or_21 : Precedes (outOrdered D out side v) e₁ e₂ ∨ Precedes (outOrdered D out side v) e₂ e₁ := by
      rcases Nat.lt_or_gt_of_ne hi_ne with h | h
      · exact Or.inl ⟨i₁, i₂, hi₁, hi₂, h, hget₁, hget₂⟩
      · exact Or.inr ⟨i₂, i₁, hi₂, hi₁, h, hget₂, hget₁⟩
    refine ⟨fun hs₁ hs₂ => ?_, fun hs₁ hs₂ hret => ?_, fun hs₁ hs₂ hret => ?_⟩
    · rcases h12_or_21 with h12 | h21
      · exact precedes_of_edgeBlock_order hout hG hn hv (hprec_ext e₁ e₂ h12) hblk₁ hblk₂
      · exfalso
        exact (outOrdered_rules hG hout hlr hunif hv h21 hret₂ hret₁).1 ⟨hs₂, hs₁⟩
    · rcases h12_or_21 with h12 | h21
      · exfalso
        have := (outOrdered_rules hG hout hlr hunif hv h12 hret₁ hret₂).2.1 hs₁ hs₂
        wr_omega
      · exact precedes_of_edgeBlock_order hout hG hn hv (hprec_ext e₂ e₁ h21) hblk₂ hblk₁
    · rcases h12_or_21 with h12 | h21
      · exact precedes_of_edgeBlock_order hout hG hn hv (hprec_ext e₁ e₂ h12) hblk₁ hblk₂
      · exfalso
        have := (outOrdered_rules hG hout hlr hunif hv h21 hret₂ hret₁).2.2 hs₂ hs₁
        wr_omega
  -- Construct the LCA `v` by strong induction on `G.n - D.height u` starting at `u = w`!
  suffices ∀ k u, u < G.n → G.n - D.height u = k →
      D.Anc w u → D.Anc u (D.edgeSrc b₁) → D.Anc u (D.edgeSrc b₂) →
      ∃ v < G.n, D.Anc w v ∧ D.Anc v (D.edgeSrc b₁) ∧ D.Anc v (D.edgeSrc b₂) ∧
        ∃ e₁ e₂, e₁ ∈ outOrdered D out side v ∧ e₂ ∈ outOrdered D out side v ∧ e₁ ≠ e₂ ∧
          b₁ ∈ D.returnEdges e₁ ∧ b₂ ∈ D.returnEdges e₂ ∧
          outDart G D b₁ ∈ edgeBlock G D out side e₁ ∧
          outDart G D b₂ ∈ edgeBlock G D out side e₂ by
    exact this (G.n - D.height w) w hw rfl Relation.ReflTransGen.refl hanc₁ hanc₂
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu hk hwu hu1 hu2
    have hlt_u1 : D.height (D.edgeDst b₁) < D.height u :=
      lt_of_lt_of_le hlt₁ (D.anc_height_le hG hu hwu)
    have hlt_u2 : D.height (D.edgeDst b₂) < D.height u :=
      lt_of_lt_of_le hlt₂ (D.anc_height_le hG hu hwu)
    -- Choose outgoing edge `e₁` of `u` leading to `b₁`, and `e₂` leading to `b₂`!
    have hex_edge : ∀ b, b < G.m → D.isTree b = false → D.Anc u (D.edgeSrc b) →
        D.height (D.edgeDst b) < D.height u →
        ∃ e < G.m, D.edgeSrc e = u ∧ b ∈ D.returnEdges e ∧
          outDart G D b ∈ edgeBlock G D out side e ∧
          (D.isTree e = true → D.Anc (D.edgeDst e) (D.edgeSrc b)) ∧
          (D.isTree e = false → e = b) := by
      intro b hb hbk hub hltb
      by_cases heq : u = D.edgeSrc b
      · refine ⟨b, hb, heq.symm, ?_, ?_, (fun ht => by rw [hbk] at ht; cases ht), fun _ => rfl⟩
        · simp [DfsForest.returnEdges, hb, hbk]
        · unfold edgeBlock; simp [extIsTree, hb, hbk]
      · obtain ⟨e, he_lt, het, he_src, he_anc⟩ := D.exists_child_anc hG (D.edge_lt hG hb).1 hub heq
        refine ⟨e, he_lt, he_src, ?_, ?_, (fun _ => he_anc), (fun hf => by rw [het] at hf; cases hf)⟩
        · simp only [DfsForest.returnEdges, he_lt, het, ↓reduceIte, Finset.mem_filter, Finset.mem_range]
          exact ⟨hb, hbk, he_anc, he_src ▸ hltb⟩
        · unfold edgeBlock
          have hxt : extIsTree G D e = true := by simp [extIsTree, he_lt, het]
          have hdst_lt := (D.edge_lt hG he_lt).2.1
          simp only [hxt, ↓reduceIte]
          simp only [List.mem_append, List.mem_singleton]
          left; left; right
          rw [(tourSubtree_mem_and_nodup hout hG hn _ _ (by simp [extDst, he_lt, hdst_lt]) rfl).2]
          refine ⟨b, by unfold extM; wr_omega, Or.inl ⟨rfl, ?_⟩⟩
          simp only [extDst, extSrc, he_lt, hb, ↓reduceIte]
          exact extAnc_of_anc hG (D.edge_lt hG hb).1 he_anc
    obtain ⟨e₁, he₁_lt, he₁_src, hret₁, hblk₁, ht₁_anc, hf₁_eq⟩ := hex_edge b₁ hb₁ hbk₁ hu1 hlt_u1
    obtain ⟨e₂, he₂_lt, he₂_src, hret₂, hblk₂, ht₂_anc, hf₂_eq⟩ := hex_edge b₂ hb₂ hbk₂ hu2 hlt_u2
    by_cases he_eq : e₁ = e₂
    · subst he_eq
      cases ht : D.isTree e₁
      · exact absurd ((hf₁_eq ht).symm.trans (hf₂_eq ht)) hne
      · have hdst_lt := (D.edge_lt hG he₁_lt).2.1
        have hsucc := D.tree_height_succ hG he₁_lt ht
        rw [he₁_src] at hsucc
        have hstep : IsParent D.parentEdge D.edgeSrc u (D.edgeDst e₁) :=
          ⟨e₁, D.tree_parent e₁ he₁_lt ht, he₁_src⟩
        have hlt_n := D.height_lt_n hG hdst_lt
        exact ih (G.n - D.height (D.edgeDst e₁)) (by wr_omega) (D.edgeDst e₁) hdst_lt rfl
          (Relation.ReflTransGen.tail hwu hstep) (ht₁_anc ht) (ht₂_anc ht)
    · exact ⟨u, hu, hwu, hu1, hu2, e₁, e₂,
        (outOrdered_perm D out side u).mem_iff.mpr ((hout.mem_iff u hu e₁).mpr ⟨he₁_lt, he₁_src⟩),
        (outOrdered_perm D out side u).mem_iff.mpr ((hout.mem_iff u hu e₂).mpr ⟨he₂_lt, he₂_src⟩),
        he_eq, hret₁, hret₂, hblk₁, hblk₂⟩

/-- **Non-crossing theorem for the augmented Euler tour**: under `D.IsLRPartition side` and
`LowptUniform D side`, the involution `τ` swapping `(outDart b, inDart b)` for every back edge `b`
(and fixing tree darts) is `NonCrossing` on `L = tourSubtree (primaryRoot G D)`. -/
private theorem tourSubtree_nonCrossing {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool}
    (hG : G.IsSimple) (hn : 0 < G.n)
    (hlr : D.IsLRPartition side) (hunif : LowptUniform D side) :
    let L := tourSubtree G D out side (primaryRoot G D)
    ∀ (b₁ b₂ : ℕ), b₁ < G.m → D.isTree b₁ = false → b₂ < G.m → D.isTree b₂ = false →
      ¬ (Precedes L (outDart G D b₁) (outDart G D b₂) ∧
         Precedes L (outDart G D b₂) (inDart G D b₁) ∧
         Precedes L (inDart G D b₁) (inDart G D b₂)) ∧
      ¬ (Precedes L (inDart G D b₁) (inDart G D b₂) ∧
         Precedes L (inDart G D b₂) (outDart G D b₁) ∧
         Precedes L (outDart G D b₁) (outDart G D b₂)) ∧
      ¬ (Precedes L (outDart G D b₁) (inDart G D b₂) ∧
         Precedes L (inDart G D b₂) (inDart G D b₁) ∧
         Precedes L (inDart G D b₁) (outDart G D b₂)) ∧
      ¬ (Precedes L (inDart G D b₁) (outDart G D b₂) ∧
         Precedes L (outDart G D b₂) (outDart G D b₁) ∧
         Precedes L (outDart G D b₁) (inDart G D b₂)) := by
  wr_set L := tourSubtree G D out side (primaryRoot G D)
  have hpr := primaryRoot_spec (D := D) hG hn
  have hL_nd : L.Nodup := (tourSubtree_perm hout hG hn).nodup_iff.mpr List.nodup_range
  -- Helper: `Precedes L` is irreflexive, asymmetric, transitive.
  have hprec_irrefl : ∀ x, ¬ Precedes L x x := by
    rintro x ⟨i, j, hi, hj, hlt, h1, h2⟩
    have := (List.Nodup.getElem_inj_iff hL_nd).mp (h1.trans h2.symm); wr_omega
  have hprec_trans : ∀ {x y z}, Precedes L x y → Precedes L y z → Precedes L x z := by
    rintro x y z ⟨i₁, j₁, hi₁, hj₁, hlt₁, h1, h2⟩ ⟨i₂, j₂, hi₂, hj₂, hlt₂, h3, h4⟩
    have heq := (List.Nodup.getElem_inj_iff hL_nd).mp (h2.trans h3.symm)
    exact ⟨i₁, j₂, hi₁, hj₂, by wr_omega, h1, h4⟩
  have hprec_asym : ∀ {x y}, Precedes L x y → ¬ Precedes L y x :=
    fun h1 h2 => hprec_irrefl _ (hprec_trans h1 h2)
  -- Helper: for any `b` (back edge), find its unique child edge `c` of `a = D.edgeDst b` containing `src b`!
  have hchild_of_back : ∀ b, b < G.m → D.isTree b = false →
      ∃ c < G.m, D.isTree c = true ∧ D.edgeSrc c = D.edgeDst b ∧ D.Anc (D.edgeDst c) (D.edgeSrc b) := by
    intro b hb hbk
    have hlt := D.edge_lt hG hb
    exact D.exists_child_anc hG hlt.1 (D.back_anc b hb hbk) hlt.2.2.symm
  -- Helper: for any back edge `b` and its child edge `c`, locate `inDart b` and `outDart b` inside `edgeBlock c`!
  have hlocate : ∀ b c, b < G.m → D.isTree b = false → c < G.m → D.isTree c = true →
      D.edgeSrc c = D.edgeDst b → D.Anc (D.edgeDst c) (D.edgeSrc b) →
      outDart G D b ∈ tourSubtree G D out side (extDst G D c) ∧
      inDart G D b ∈ (if side b then inR G D out side c else inL G D out side c) ∧
      (side b = true → Precedes L (inDart G D b) (outDart G D b)) ∧
      (side b = false → Precedes L (outDart G D b) (inDart G D b)) := by
    intro b c hb hbk hc hct hcsrc hanc
    have hdst_lt := (D.edge_lt hG hc).2.1
    have hanc_ext : ExtAnc G D (extDst G D c) (D.edgeSrc b) := by
      simp only [extDst, hc, ↓reduceIte]; exact extAnc_of_anc hG (D.edge_lt hG hb).1 hanc
    have hout_mem : outDart G D b ∈ tourSubtree G D out side (extDst G D c) := by
      rw [(tourSubtree_mem_and_nodup hout hG hn _ _ (by simp [extDst, hc, hdst_lt]) rfl).2]
      exact ⟨b, by unfold extM; wr_omega, Or.inl ⟨rfl, by simpa [extSrc, hb] using hanc_ext⟩⟩
    have hc_ext : c < extM G D := by unfold extM; wr_omega
    have hct_ext : extIsTree G D c = true := by simp [extIsTree, hc, hct]
    have hcsrc_ext : extSrc G D c = D.edgeDst b := by simp [extSrc, hc, hcsrc]
    obtain ⟨_, _, hR_mem, hL_mem⟩ := inRL_spec (side := side) hout hG hn hc_ext hct_ext
    have hin_mem : inDart G D b ∈ (if side b then inR G D out side c else inL G D out side c) := by
      cases hsb : side b
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hL_mem _).mpr ⟨b, hb, hbk, hanc_ext, hcsrc_ext.symm, hsb, rfl⟩
      · simp only [↓reduceIte]; exact (hR_mem _).mpr ⟨b, hb, hbk, hanc_ext, hcsrc_ext.symm, hsb, rfl⟩
    obtain ⟨p, s, hblk⟩ := edgeBlock_contiguous_root (side := side) hout hG hn hc_ext
    refine ⟨hout_mem, hin_mem, fun hsb => ?_, fun hsb => ?_⟩
    · simp only [hsb, ↓reduceIte] at hin_mem
      dsimp only [L]; rw [hblk]; apply precedes_of_sublist_mid
      unfold edgeBlock; simp only [hct_ext, ↓reduceIte]
      have hre : inR G D out side c ++ [outDart G D c] ++ tourSubtree G D out side (extDst G D c) ++
          [inDart G D c] ++ inL G D out side c =
          inR G D out side c ++ ([outDart G D c] ++ tourSubtree G D out side (extDst G D c) ++
          [inDart G D c] ++ inL G D out side c) := by simp [List.append_assoc]
      rw [hre]
      exact precedes_of_mem_append hin_mem (by simp [hout_mem])
    · simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hin_mem
      dsimp only [L]; rw [hblk]; apply precedes_of_sublist_mid
      unfold edgeBlock; simp only [hct_ext, ↓reduceIte]
      exact precedes_of_mem_append (by simp [hout_mem]) hin_mem
  -- Helper: if `x, y ∈ seg` and `z ∉ seg` where `L = p ++ seg ++ s`, then `z` is either BEFORE
  -- both `x, y` or AFTER both `x, y`!
  have houtside : ∀ seg, (∃ p s, L = p ++ seg ++ s) → ∀ {x y z}, x ∈ seg → y ∈ seg → z ∈ L → z ∉ seg →
      (Precedes L z x ∧ Precedes L z y) ∨ (Precedes L x z ∧ Precedes L y z) := by
    rintro seg ⟨p, s, hL⟩ x y z hx hy hz hz_not
    rw [hL, List.mem_append, List.mem_append] at hz
    rcases hz with (hp | hseg) | hs
    · left
      rw [hL]
      exact ⟨by rw [List.append_assoc]; exact precedes_of_mem_append hp (List.mem_append_left _ hx),
        by rw [List.append_assoc]; exact precedes_of_mem_append hp (List.mem_append_left _ hy)⟩
    · exact absurd hseg hz_not
    · right
      rw [hL]
      exact ⟨precedes_of_mem_append (List.mem_append_right _ hx) hs,
        precedes_of_mem_append (List.mem_append_right _ hy) hs⟩
  -- Helper: `Precedes (l.map f) (f x) (f y)` -> `Precedes l x y` when `f` is injective on `l`.
  have hprec_map_inv : ∀ {l : List ℕ} {f : ℕ → ℕ} {x y : ℕ},
      (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
      Precedes (l.map f) (f x) (f y) → x ∈ l → y ∈ l → Precedes l x y := by
    intro l f x y hinj ⟨i, j, hi, hj, hlt, h1, h2⟩ hx hy
    rw [List.length_map] at hi hj
    rw [List.getElem_map] at h1 h2
    have hxi : l[i]'hi = x := hinj _ (List.getElem_mem hi) _ hx h1
    have hyj : l[j]'hj = y := hinj _ (List.getElem_mem hj) _ hy h2
    exact ⟨i, j, hi, hj, hlt, hxi, hyj⟩
  -- Define `loDart b` and `hiDart b` so that `Precedes L (loDart b) (hiDart b)` ALWAYS holds!
  let loDart : ℕ → ℕ := fun b => if side b then inDart G D b else outDart G D b
  let hiDart : ℕ → ℕ := fun b => if side b then outDart G D b else inDart G D b
  have hlo_lt_hi : ∀ b, b < G.m → D.isTree b = false → Precedes L (loDart b) (hiDart b) := by
    intro b hb hbk
    obtain ⟨c, hc, hct, hcs, ha⟩ := hchild_of_back b hb hbk
    obtain ⟨_, _, hR, hL⟩ := hlocate b c hb hbk hc hct hcs ha
    dsimp only [loDart, hiDart]
    cases hs : side b
    · simpa using hL hs
    · simpa using hR hs
  -- Two-disjunct symmetric crossing predicate on ordered intervals `(loDart b, hiDart b)`!
  let Crosses : ℕ → ℕ → Prop := fun b₁ b₂ =>
    (Precedes L (loDart b₁) (loDart b₂) ∧ Precedes L (loDart b₂) (hiDart b₁) ∧ Precedes L (hiDart b₁) (hiDart b₂)) ∨
    (Precedes L (loDart b₂) (loDart b₁) ∧ Precedes L (loDart b₁) (hiDart b₂) ∧ Precedes L (hiDart b₂) (hiDart b₁))
  have hcore : ∀ b₁ b₂, b₁ < G.m → D.isTree b₁ = false → b₂ < G.m → D.isTree b₂ = false →
      ∀ c₁ c₂, c₁ < G.m → D.isTree c₁ = true → D.edgeSrc c₁ = D.edgeDst b₁ → D.Anc (D.edgeDst c₁) (D.edgeSrc b₁) →
      c₂ < G.m → D.isTree c₂ = true → D.edgeSrc c₂ = D.edgeDst b₂ → D.Anc (D.edgeDst c₂) (D.edgeSrc b₂) →
      (c₁ = c₂ ∨ D.Anc (D.edgeDst c₁) (D.edgeSrc c₂)) → ¬ Crosses b₁ b₂ := by
    intro b₁ b₂ hb₁ hbk₁ hb₂ hbk₂ c₁ c₂ hc₁ hct₁ hcs₁ ha₁ hc₂ hct₂ hcs₂ ha₂ hrel hcross
    have hne_b : b₁ ≠ b₂ := by
      intro heq; subst heq
      rcases hcross with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact hprec_irrefl _ h
    obtain ⟨hout₁, hin₁, hord₁R, hord₁L⟩ := hlocate b₁ c₁ hb₁ hbk₁ hc₁ hct₁ hcs₁ ha₁
    obtain ⟨hout₂, hin₂, hord₂R, hord₂L⟩ := hlocate b₂ c₂ hb₂ hbk₂ hc₂ hct₂ hcs₂ ha₂
    rcases hrel with rfl | hanc12
    · -- Case 1: `c₁ = c₂`!
      have hc_ext : c₁ < extM G D := by unfold extM; wr_omega
      have hct_ext : extIsTree G D c₁ = true := by simp [extIsTree, hc₁, hct₁]
      have hdst_lt := (D.edge_lt hG hc₁).2.1
      have hlt_h : D.height (D.edgeDst b₁) < D.height (D.edgeDst c₁) := by
        rw [← hcs₁, D.tree_height_succ hG hc₁ hct₁]; wr_omega
      have hlt_h2 : D.height (D.edgeDst b₂) < D.height (D.edgeDst c₁) := by
        rw [← hcs₂, D.tree_height_succ hG hc₁ hct₁]; wr_omega
      have hrules := outDart_rules_of_common_anc hout hG hn hlr hunif hb₁ hbk₁ hb₂ hbk₂ hne_b
        hdst_lt ha₁ ha₂ hlt_h hlt_h2
      have hrules' := outDart_rules_of_common_anc hout hG hn hlr hunif hb₂ hbk₂ hb₁ hbk₁ hne_b.symm
        hdst_lt ha₂ ha₁ hlt_h2 hlt_h
      -- Helper: for any `bx, by_` with `inDart bx, inDart by_` both in `inR c₁` (or both in `inL c₁`),
      -- `Precedes L (inDart bx) (inDart by_) → Precedes L (outDart by_) (outDart bx)`!
      have hrev_in : ∀ (bx by_ : ℕ) (s : Bool),
          bx < G.m → by_ < G.m →
          bx ∈ (backOrder G D out side (extDst G D c₁)).reverse.filter (fun b => D.edgeDst b == extSrc G D c₁ && side b == s) →
          by_ ∈ (backOrder G D out side (extDst G D c₁)).reverse.filter (fun b => D.edgeDst b == extSrc G D c₁ && side b == s) →
          Precedes L (inDart G D bx) (inDart G D by_) →
          Precedes L (outDart G D by_) (outDart G D bx) := by
        intro bx by_ s _ _ hfx hfy hpin
        obtain ⟨p, suff, hblk⟩ := edgeBlock_contiguous_root (side := side) hout hG hn hc_ext
        have hseg_prec : ∀ seg, (∃ p' s', L = p' ++ seg ++ s') →
            inDart G D bx ∈ seg → inDart G D by_ ∈ seg → Precedes seg (inDart G D bx) (inDart G D by_) := by
          rintro seg ⟨p', s', hL'⟩ hmx hmy
          obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hmx
          obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp hmy
          have hlt_ij : i < j := by
            have hLnd := hL_nd
            rw [hL'] at hLnd hpin
            have h1 : (p' ++ seg ++ s')[p'.length + i]'(by simp; wr_omega) = inDart G D bx := by
              rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by wr_omega)]
              simp only [Nat.add_sub_cancel_left]; exact hxi
            have h2 : (p' ++ seg ++ s')[p'.length + j]'(by simp; wr_omega) = inDart G D by_ := by
              rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by wr_omega)]
              simp only [Nat.add_sub_cancel_left]; exact hyj
            rw [← h1, ← h2] at hpin
            have := (precedes_iff_idx_lt hLnd _ _).mp hpin
            wr_omega
          exact ⟨i, j, hi, hj, hlt_ij, hxi, hyj⟩
        have hbo_nd_mem := backOrder_spec (side := side) hout hG hn _ (extDst G D c₁) (by simp [extDst, hc₁, hdst_lt]) rfl
        have hinj_in : ∀ a ∈ (backOrder G D out side (extDst G D c₁)).reverse.filter
            (fun b => D.edgeDst b == extSrc G D c₁ && side b == s),
            ∀ b ∈ (backOrder G D out side (extDst G D c₁)).reverse.filter
            (fun b => D.edgeDst b == extSrc G D c₁ && side b == s),
            inDart G D a = inDart G D b → a = b := by
          intro a ha b hb heq
          have ha_m := (hbo_nd_mem.2 a).mp (List.mem_reverse.mp (List.mem_filter.mp ha).1)
          have hb_m := (hbo_nd_mem.2 b).mp (List.mem_reverse.mp (List.mem_filter.mp hb).1)
          have d1 := (dart_props (D := D) hG hn (e := a) (by unfold extM; wr_omega)).2.2.2.1
          have d2 := (dart_props (D := D) hG hn (e := b) (by unfold extM; wr_omega)).2.2.2.1
          wr_omega
        have hmap_prec : Precedes (((backOrder G D out side (extDst G D c₁)).reverse.filter
            (fun b => D.edgeDst b == extSrc G D c₁ && side b == s)).map (inDart G D))
            (inDart G D bx) (inDart G D by_) := by
          cases s
          · exact hseg_prec (inL G D out side c₁)
              ⟨p ++ inR G D out side c₁ ++ [outDart G D c₁] ++
                tourSubtree G D out side (extDst G D c₁) ++ [inDart G D c₁], suff,
                by dsimp only [L]; rw [hblk]; unfold edgeBlock; simp only [hct_ext, ↓reduceIte, List.append_assoc]⟩
              (List.mem_map.mpr ⟨bx, hfx, rfl⟩) (List.mem_map.mpr ⟨by_, hfy, rfl⟩)
          · exact hseg_prec (inR G D out side c₁)
              ⟨p, [outDart G D c₁] ++ tourSubtree G D out side (extDst G D c₁) ++
                [inDart G D c₁] ++ inL G D out side c₁ ++ suff,
                by dsimp only [L]; rw [hblk]; unfold edgeBlock; simp only [hct_ext, ↓reduceIte, List.append_assoc]⟩
              (List.mem_map.mpr ⟨bx, hfx, rfl⟩) (List.mem_map.mpr ⟨by_, hfy, rfl⟩)
        have hbo_prec : Precedes (backOrder G D out side (extDst G D c₁)) by_ bx :=
          precedes_reverse (precedes_filter (hprec_map_inv hinj_in hmap_prec hfx hfy))
        have htour_prec := back_order_in_tour hout hG hn _ (extDst G D c₁)
          (by simp [extDst, hc₁, hdst_lt]) rfl by_ bx hbo_prec
        have hdst_c₁_lt : extDst G D c₁ < G.n := by simp [extDst, hc₁, hdst_lt]
        obtain ⟨p0, s0, hL0⟩ := tourSubtree_contiguous (side := side) hout hG hn
          hdst_c₁_lt (extAnc_primaryRoot (D := D) hG hn hdst_c₁_lt)
        dsimp only [L]; rw [hL0]; exact precedes_of_sublist_mid htour_prec
      have hfilt_mem : ∀ b, b < G.m → D.isTree b = false → D.edgeSrc c₁ = D.edgeDst b →
          D.Anc (D.edgeDst c₁) (D.edgeSrc b) →
          b ∈ (backOrder G D out side (extDst G D c₁)).reverse.filter
            (fun x => D.edgeDst x == extSrc G D c₁ && side x == side b) := by
        intro b hb hbk hcs ha
        rw [List.mem_filter, List.mem_reverse,
          (backOrder_spec hout hG hn _ (extDst G D c₁) (by simp [extDst, hc₁, hdst_lt]) rfl).2]
        refine ⟨⟨hb, hbk, by simp only [extDst, hc₁, ↓reduceIte]; exact extAnc_of_anc hG (D.edge_lt hG hb).1 ha⟩, ?_⟩
        simp [extSrc, hc₁, hcs]
      cases hs1 : side b₁ <;> cases hs2 : side b₂
      · -- Both `false` (`L`): `lo = out`, `hi = in`!
        have hf1 := hs1 ▸ hfilt_mem b₁ hb₁ hbk₁ hcs₁ ha₁
        have hf2 := hs2 ▸ hfilt_mem b₂ hb₂ hbk₂ hcs₂ ha₂
        dsimp only [Crosses, loDart, hiDart] at hcross
        simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte] at hcross
        rcases hcross with ⟨h12, _, h34⟩ | ⟨h12, _, h34⟩
        · exact hprec_asym h12 (hrev_in b₁ b₂ false hb₁ hb₂ hf1 hf2 h34)
        · exact hprec_asym h12 (hrev_in b₂ b₁ false hb₂ hb₁ hf2 hf1 h34)
      · -- `b₁ = L`, `b₂ = R`: `in₂ < out₂ < out₁ < in₁` (disjoint)!
        have h21 : Precedes L (outDart G D b₂) (outDart G D b₁) := hrules'.1 hs2 hs1
        have h2 := hord₂R hs2
        dsimp only [Crosses, loDart, hiDart] at hcross
        simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte] at hcross
        rcases hcross with ⟨h12, _, _⟩ | ⟨_, h23, _⟩
        · exact hprec_asym (hprec_trans h2 h21) h12
        · exact hprec_asym h21 h23
      · -- `b₁ = R`, `b₂ = L`: `in₁ < out₁ < out₂ < in₂` (disjoint)!
        have h12_out : Precedes L (outDart G D b₁) (outDart G D b₂) := hrules.1 hs1 hs2
        have h1 := hord₁R hs1
        dsimp only [Crosses, loDart, hiDart] at hcross
        simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte] at hcross
        rcases hcross with ⟨_, h23, _⟩ | ⟨h12, _, _⟩
        · exact hprec_asym h12_out h23
        · exact hprec_asym (hprec_trans h1 h12_out) h12
      · -- Both `true` (`R`): `lo = in`, `hi = out`!
        have hf1 := hs1 ▸ hfilt_mem b₁ hb₁ hbk₁ hcs₁ ha₁
        have hf2 := hs2 ▸ hfilt_mem b₂ hb₂ hbk₂ hcs₂ ha₂
        dsimp only [Crosses, loDart, hiDart] at hcross
        simp only [hs1, hs2, ↓reduceIte] at hcross
        rcases hcross with ⟨h12, _, h34⟩ | ⟨h12, _, h34⟩
        · exact hprec_asym h34 (hrev_in b₁ b₂ true hb₁ hb₂ hf1 hf2 h12)
        · exact hprec_asym h34 (hrev_in b₂ b₁ true hb₂ hb₁ hf2 hf1 h12)
    · -- Case 2: `D.Anc (D.edgeDst c₁) (D.edgeSrc c₂)`!
      have hc₂_ext : c₂ < extM G D := by unfold extM; wr_omega
      have hct₂_ext : extIsTree G D c₂ = true := by simp [extIsTree, hc₂, hct₂]
      have hdst₂_lt := (D.edge_lt hG hc₂).2.1
      have hblk₂_sub : ∃ p s, tourSubtree G D out side (extDst G D c₁) =
          p ++ edgeBlock G D out side c₂ ++ s := by
        have hsrc₂_lt : extSrc G D c₂ < G.n := by
          simp only [extSrc, hc₂, ↓reduceIte]; exact (D.edge_lt hG hc₂).1
        have hanc_ext : ExtAnc G D (extDst G D c₁) (extSrc G D c₂) := by
          simp only [extDst, extSrc, hc₁, hc₂, ↓reduceIte]
          exact extAnc_of_anc hG (D.edge_lt hG hc₂).1 hanc12
        obtain ⟨p₁, s₁, h1⟩ := tourSubtree_contiguous (side := side) hout hG hn hsrc₂_lt hanc_ext
        have hc₂_mem := (outExt_mem_iff (side := side) hout hG hn hsrc₂_lt c₂).mpr ⟨hc₂_ext, rfl⟩
        obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hc₂_mem
        refine ⟨p₁ ++ l₁.flatMap (edgeBlock G D out side), l₂.flatMap (edgeBlock G D out side) ++ s₁, ?_⟩
        rw [h1, tourSubtree_unfold hout hG hn hsrc₂_lt, hsplit]
        simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
      have hin₁_not_tour₁ : inDart G D b₁ ∉ tourSubtree G D out side (extDst G D c₁) := by
        intro hm
        have hc₁_ext : c₁ < extM G D := by unfold extM; wr_omega
        have hct₁_ext : extIsTree G D c₁ = true := by simp [extIsTree, hc₁, hct₁]
        obtain ⟨p, s, hL⟩ := edgeBlock_contiguous_root (side := side) hout hG hn hc₁_ext
        have hnd : (tourSubtree G D out side (primaryRoot G D)).Nodup := hL_nd
        rw [hL] at hnd
        have hnd_blk : (edgeBlock G D out side c₁).Nodup :=
          (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
        unfold edgeBlock at hnd_blk; simp only [hct₁_ext, ↓reduceIte] at hnd_blk
        cases hs1 : side b₁
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hin₁
          exact (List.nodup_append.mp hnd_blk).2.2 _ (by simp [hm]) _ hin₁ rfl
        · simp only [hs1, ↓reduceIte] at hin₁
          have hnd_r : (inR G D out side c₁ ++ ([outDart G D c₁] ++
              tourSubtree G D out side (extDst G D c₁) ++ [inDart G D c₁] ++ inL G D out side c₁)).Nodup := by
            simpa [List.append_assoc] using hnd_blk
          exact (List.nodup_append.mp hnd_r).2.2 _ hin₁ _ (by simp [hm]) rfl
      have hin₁_not_blk₂ : inDart G D b₁ ∉ edgeBlock G D out side c₂ := by
        intro hm
        obtain ⟨p, s, hsub⟩ := hblk₂_sub
        exact hin₁_not_tour₁ (by rw [hsub]; simp [hm])
      have hout₂_blk₂ : outDart G D b₂ ∈ edgeBlock G D out side c₂ := by
        unfold edgeBlock; simp only [hct₂_ext, ↓reduceIte]; simp [hout₂]
      have hin₂_blk₂ : inDart G D b₂ ∈ edgeBlock G D out side c₂ := by
        unfold edgeBlock; simp only [hct₂_ext, ↓reduceIte]
        cases hs2 : side b₂ <;> rw [hs2] at hin₂ <;> simp at hin₂ ⊢ <;> simp [hin₂]
      have hin₁_mem_L : inDart G D b₁ ∈ L :=
        (tourSubtree_perm hout hG hn).symm.subset (List.mem_range.mpr (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.1)
      have hout₁_mem_L : outDart G D b₁ ∈ L :=
        (tourSubtree_perm hout hG hn).symm.subset (List.mem_range.mpr (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).1)
      have hin₁_side_blk₂ : ∀ d ∈ edgeBlock G D out side c₂,
          (side b₁ = true → Precedes L (inDart G D b₁) d) ∧
          (side b₁ = false → Precedes L d (inDart G D b₁)) := by
        intro d hd
        obtain ⟨p₂, s₂, hsub⟩ := hblk₂_sub
        have hd_t1 : d ∈ tourSubtree G D out side (extDst G D c₁) := by rw [hsub]; simp [hd]
        have hc₁_ext : c₁ < extM G D := by unfold extM; wr_omega
        have hct₁_ext : extIsTree G D c₁ = true := by simp [extIsTree, hc₁, hct₁]
        obtain ⟨p₁, s₁, hL⟩ := edgeBlock_contiguous_root (side := side) hout hG hn hc₁_ext
        refine ⟨fun hs1 => ?_, fun hs1 => ?_⟩
        · simp only [hs1, ↓reduceIte] at hin₁
          dsimp only [L]; rw [hL]; apply precedes_of_sublist_mid
          unfold edgeBlock; simp only [hct₁_ext, ↓reduceIte]
          have hre : inR G D out side c₁ ++ [outDart G D c₁] ++ tourSubtree G D out side (extDst G D c₁) ++
              [inDart G D c₁] ++ inL G D out side c₁ =
              inR G D out side c₁ ++ ([outDart G D c₁] ++ tourSubtree G D out side (extDst G D c₁) ++
              [inDart G D c₁] ++ inL G D out side c₁) := by simp [List.append_assoc]
          rw [hre]
          exact precedes_of_mem_append hin₁ (by simp [hd_t1])
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hin₁
          dsimp only [L]; rw [hL]; apply precedes_of_sublist_mid
          unfold edgeBlock; simp only [hct₁_ext, ↓reduceIte]
          exact precedes_of_mem_append (by simp [hd_t1]) hin₁
      by_cases hout₁_in : outDart G D b₁ ∈ edgeBlock G D out side c₂
      · -- Subcase 2B(ii): `outDart b₁ ∈ edgeBlock c₂` -> `D.Anc (D.edgeDst c₂) (D.edgeSrc b₁)`!
        have hout₁_tour₂ : outDart G D b₁ ∈ tourSubtree G D out side (extDst G D c₂) := by
          unfold edgeBlock at hout₁_in; simp only [hct₂_ext, ↓reduceIte] at hout₁_in
          simp only [List.mem_append, List.mem_singleton] at hout₁_in
          rcases hout₁_in with (((hr | heq) | ht) | heq) | hl
          · obtain ⟨b', hb', _, _, _, _, heq⟩ := (inRL_spec (side := side) hout hG hn hc₂_ext hct₂_ext).2.2.1 _ |>.mp hr
            have d1 := (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.1
            have d2 := (dart_props (D := D) hG hn (e := b') (by unfold extM; wr_omega)).2.2.2.1
            have : b₁ = b' := by wr_omega
            subst this; exact absurd heq (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.2.2.1
          · have d1 := (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.1
            have d2 := (dart_props hG hn hc₂_ext).2.2.1
            have : b₁ = c₂ := by wr_omega
            subst this; rw [hct₂] at hbk₁; cases hbk₁
          · exact ht
          · have d1 := (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.1
            have d2 := (dart_props hG hn hc₂_ext).2.2.2.1
            have : b₁ = c₂ := by wr_omega
            subst this; rw [hct₂] at hbk₁; cases hbk₁
          · obtain ⟨b', hb', _, _, _, _, heq⟩ := (inRL_spec (side := side) hout hG hn hc₂_ext hct₂_ext).2.2.2 _ |>.mp hl
            have d1 := (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.1
            have d2 := (dart_props (D := D) hG hn (e := b') (by unfold extM; wr_omega)).2.2.2.1
            have : b₁ = b' := by wr_omega
            subst this; exact absurd heq (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.2.2.1
        have ha₁₂ : D.Anc (D.edgeDst c₂) (D.edgeSrc b₁) := by
          obtain ⟨e', he', ⟨heq, hanc'⟩ | ⟨heq, _, _⟩ | ⟨heq, _, _, _⟩⟩ :=
            ((tourSubtree_mem_and_nodup hout hG hn _ _ (by simp [extDst, hc₂, hdst₂_lt]) rfl).2 _).mp hout₁_tour₂
          · have d1 := (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.1
            have d2 := (dart_props hG hn he').2.2.1
            have : b₁ = e' := by wr_omega
            subst this
            simp only [extDst, extSrc, hc₂, hb₁, ↓reduceIte] at hanc'
            have hconv : ∀ v < G.n, ExtAnc G D (D.edgeDst c₂) v → D.Anc (D.edgeDst c₂) v := by
              intro v hv h
              induction h with
              | refl => exact Relation.ReflTransGen.refl
              | @tail x y hxy hstep ih =>
                obtain ⟨e, hpe, hsrc⟩ := hstep
                have hps := extParentEdge_spec (D := D) hG hn hv
                rw [hpe] at hps
                have hye : e < G.m := by
                  by_contra hge
                  have hx_pr : x = primaryRoot G D := by rw [← hsrc]; simp [extSrc, hge]
                  have hd1 := (extAnc_depth_le hG hn (hx_pr ▸ (primaryRoot_spec hG hn).1) hxy).2.1
                  have hpr_d : extDepth G D (primaryRoot G D) = 0 := by
                    have hpr_s := primaryRoot_spec (D := D) hG hn
                    have hh0 : D.height (primaryRoot G D) = 0 := by
                      have hs := D.parentEdge_spec _ hpr_s.1; rw [hpr_s.2.1] at hs; exact hs
                    unfold extDepth DfsForest.root; rw [hh0]; simp [DfsForest.rootAux]
                  have hc2_d := extTree_depth_succ hG hn hc₂_ext hct₂_ext
                  simp only [extDst, hc₂, ↓reduceIte] at hc2_d
                  rw [hx_pr, hpr_d] at hd1; wr_omega
                have hpe_D : D.parentEdge y = some e := by
                  unfold extParentEdge at hpe
                  cases hp : D.parentEdge y with
                  | some e0 => rw [hp] at hpe; exact congrArg some (Option.some.inj hpe)
                  | none =>
                    rw [hp] at hpe
                    cases hj : (extraRoots G D).idxOf? y with
                    | none => rw [hj] at hpe; cases hpe
                    | some j => rw [hj] at hpe; have := Option.some.inj hpe; wr_omega
                have hsrc_D : D.edgeSrc e = x := by simpa [extSrc, hye] using hsrc
                exact Relation.ReflTransGen.tail (ih (hsrc_D ▸ (D.edge_lt hG hye).1)) ⟨e, hpe_D, hsrc_D⟩
            exact hconv (D.edgeSrc b₁) (D.edge_lt hG hb₁).1 hanc'
          · have d1 := (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.1
            have d2 := (dart_props hG hn he').2.2.2.1
            have : b₁ = e' := by wr_omega
            subst this; exact absurd heq (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.2.2.1
          · have d1 := (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.1
            have d2 := (dart_props hG hn he').2.2.2.1
            have : b₁ = e' := by wr_omega
            subst this; exact absurd heq (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.2.2.2.1
        have hret_lt : retH D b₁ < retH D b₂ := by
          unfold retH
          rw [← hcs₁, ← hcs₂]
          have h1 := D.tree_height_succ hG hc₁ hct₁
          have h2 := D.anc_height_le hG (D.edge_lt hG hc₂).1 hanc12
          wr_omega
        have hlt_w2 : D.height (D.edgeDst b₂) < D.height (D.edgeDst c₂) := by
          rw [← hcs₂, D.tree_height_succ hG hc₂ hct₂]; wr_omega
        have hlt_w1 : D.height (D.edgeDst b₁) < D.height (D.edgeDst c₂) := by
          unfold retH at hret_lt; wr_omega
        have hrules := outDart_rules_of_common_anc hout hG hn hlr hunif hb₁ hbk₁ hb₂ hbk₂ hne_b
          hdst₂_lt ha₁₂ ha₂ hlt_w1 hlt_w2
        have hrules' := outDart_rules_of_common_anc hout hG hn hlr hunif hb₂ hbk₂ hb₁ hbk₁ hne_b.symm
          hdst₂_lt ha₂ ha₁₂ hlt_w2 hlt_w1
        cases hs1 : side b₁ <;> cases hs2 : side b₂
        · -- `b₁ = L, b₂ = L`: `out₁ < out₂ < in₂ < in₁` (nested)!
          have h12 := hrules.2.2 hs1 hs2 hret_lt
          have h34 := (hin₁_side_blk₂ _ hin₂_blk₂).2 hs1
          dsimp only [Crosses, loDart, hiDart] at hcross
          simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte] at hcross
          rcases hcross with ⟨_, _, hA⟩ | ⟨hA, _, _⟩
          · exact hprec_asym h34 hA
          · exact hprec_asym h12 hA
        · -- `b₁ = L, b₂ = R`: `in₂ < out₂ < out₁ < in₁` (nested)!
          have h23 := hrules'.1 hs2 hs1
          dsimp only [Crosses, loDart, hiDart] at hcross
          simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte] at hcross
          rcases hcross with ⟨hA, _, _⟩ | ⟨_, hA, _⟩
          · exact hprec_asym (hprec_trans (hord₂R hs2) h23) hA
          · exact hprec_asym h23 hA
        · -- `b₁ = R, b₂ = L`: `in₁ < out₁ < out₂ < in₂` (disjoint)!
          have h23 := hrules.1 hs1 hs2
          have h13 := (hin₁_side_blk₂ _ hout₂_blk₂).1 hs1
          dsimp only [Crosses, loDart, hiDart] at hcross
          simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte] at hcross
          rcases hcross with ⟨_, hA, _⟩ | ⟨hA, _, _⟩
          · exact hprec_asym h23 hA
          · exact hprec_asym h13 hA
        · -- `b₁ = R, b₂ = R`: `in₁ < in₂ < out₂ < out₁` (nested)!
          have h12 := (hin₁_side_blk₂ _ hin₂_blk₂).1 hs1
          have h34 := hrules.2.1 hs1 hs2 hret_lt
          dsimp only [Crosses, loDart, hiDart] at hcross
          simp only [hs1, hs2, ↓reduceIte] at hcross
          rcases hcross with ⟨_, _, hA⟩ | ⟨hA, _, _⟩
          · exact hprec_asym h34 hA
          · exact hprec_asym h12 hA
      · -- Subcase 2B(i): both `loDart b₁, hiDart b₁ ∉ edgeBlock c₂`, while `loDart b₂, hiDart b₂ ∈ edgeBlock c₂`!
        have hblk₂_L := edgeBlock_contiguous_root (side := side) hout hG hn hc₂_ext
        have hlo₂_blk : loDart b₂ ∈ edgeBlock G D out side c₂ := by
          dsimp only [loDart]; split_ifs <;> assumption
        have hhi₂_blk : hiDart b₂ ∈ edgeBlock G D out side c₂ := by
          dsimp only [hiDart]; split_ifs <;> assumption
        have hlo₁_L : loDart b₁ ∈ L := by dsimp only [loDart]; split_ifs <;> assumption
        have hhi₁_L : hiDart b₁ ∈ L := by dsimp only [hiDart]; split_ifs <;> assumption
        have hlo₁_not : loDart b₁ ∉ edgeBlock G D out side c₂ := by
          dsimp only [loDart]; split_ifs <;> assumption
        have hhi₁_not : hiDart b₁ ∉ edgeBlock G D out side c₂ := by
          dsimp only [hiDart]; split_ifs <;> assumption
        have h1 := houtside _ hblk₂_L hlo₂_blk hhi₂_blk hlo₁_L hlo₁_not
        have h2 := houtside _ hblk₂_L hlo₂_blk hhi₂_blk hhi₁_L hhi₁_not
        rcases h1 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases h2 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
        · rcases hcross with ⟨_, h, _⟩ | ⟨h, _, _⟩
          · exact hprec_asym hb1 h
          · exact hprec_asym ha1 h
        · rcases hcross with ⟨_, _, h⟩ | ⟨h, _, _⟩
          · exact hprec_asym hb2 h
          · exact hprec_asym ha1 h
        · exact hprec_asym (hlo_lt_hi b₁ hb₁ hbk₁) (hprec_trans hb1 ha1)
        · rcases hcross with ⟨h, _, _⟩ | ⟨_, h, _⟩
          · exact hprec_asym ha1 h
          · exact hprec_asym ha2 h
  -- Prove `¬ Crosses b₁ b₂` for ALL `b₁, b₂`!
  have hno_cross : ∀ b₁ b₂, b₁ < G.m → D.isTree b₁ = false → b₂ < G.m → D.isTree b₂ = false → ¬ Crosses b₁ b₂ := by
    intro b₁ b₂ hb₁ hbk₁ hb₂ hbk₂
    obtain ⟨c₁, hc₁, hct₁, hcs₁, ha₁⟩ := hchild_of_back b₁ hb₁ hbk₁
    obtain ⟨c₂, hc₂, hct₂, hcs₂, ha₂⟩ := hchild_of_back b₂ hb₂ hbk₂
    by_cases heqc : c₁ = c₂
    · exact hcore b₁ b₂ hb₁ hbk₁ hb₂ hbk₂ c₁ c₂ hc₁ hct₁ hcs₁ ha₁ hc₂ hct₂ hcs₂ ha₂ (Or.inl heqc)
    · by_cases h12 : D.Anc (D.edgeDst c₁) (D.edgeSrc c₂)
      · exact hcore b₁ b₂ hb₁ hbk₁ hb₂ hbk₂ c₁ c₂ hc₁ hct₁ hcs₁ ha₁ hc₂ hct₂ hcs₂ ha₂ (Or.inr h12)
      · by_cases h21 : D.Anc (D.edgeDst c₂) (D.edgeSrc c₁)
        · exact fun hc => hcore b₂ b₁ hb₂ hbk₂ hb₁ hbk₁ c₂ c₁ hc₂ hct₂ hcs₂ ha₂ hc₁ hct₁ hcs₁ ha₁
            (Or.inr h21) hc.symm
        · -- Disjoint blocks `edgeBlock c₁` and `edgeBlock c₂`!
          intro hcross
          have hc₁_ext : c₁ < extM G D := by unfold extM; wr_omega
          have hc₂_ext : c₂ < extM G D := by unfold extM; wr_omega
          have hct₁_ext : extIsTree G D c₁ = true := by simp [extIsTree, hc₁, hct₁]
          have hct₂_ext : extIsTree G D c₂ = true := by simp [extIsTree, hc₂, hct₂]
          obtain ⟨hout₁, hin₁, _, _⟩ := hlocate b₁ c₁ hb₁ hbk₁ hc₁ hct₁ hcs₁ ha₁
          obtain ⟨hout₂, hin₂, _, _⟩ := hlocate b₂ c₂ hb₂ hbk₂ hc₂ hct₂ hcs₂ ha₂
          have hout₁_blk : outDart G D b₁ ∈ edgeBlock G D out side c₁ := by
            unfold edgeBlock; simp only [hct₁_ext, ↓reduceIte]; simp [hout₁]
          have hin₁_blk : inDart G D b₁ ∈ edgeBlock G D out side c₁ := by
            unfold edgeBlock; simp only [hct₁_ext, ↓reduceIte]
            cases hs : side b₁ <;> rw [hs] at hin₁ <;> simp at hin₁ ⊢ <;> simp [hin₁]
          have hout₂_blk : outDart G D b₂ ∈ edgeBlock G D out side c₂ := by
            unfold edgeBlock; simp only [hct₂_ext, ↓reduceIte]; simp [hout₂]
          have hin₂_blk : inDart G D b₂ ∈ edgeBlock G D out side c₂ := by
            unfold edgeBlock; simp only [hct₂_ext, ↓reduceIte]
            cases hs : side b₂ <;> rw [hs] at hin₂ <;> simp at hin₂ ⊢ <;> simp [hin₂]
          have hdisj : ∀ d ∈ edgeBlock G D out side c₁, d ∉ edgeBlock G D out side c₂ := by
            intro d hd₁ hd₂
            have hconv_D : ∀ c, c < G.m → D.isTree c = true →
                ∀ v < G.n, ExtAnc G D (D.edgeDst c) v → D.Anc (D.edgeDst c) v := by
              intro c hc hct v hv h
              induction h with
              | refl => exact Relation.ReflTransGen.refl
              | @tail a b hab hstep ih =>
                obtain ⟨e, hpe, hsrc⟩ := hstep
                have hps := extParentEdge_spec (D := D) hG hn hv
                rw [hpe] at hps
                have hye : e < G.m := by
                  by_contra hge
                  have ha_pr : a = primaryRoot G D := by rw [← hsrc]; simp [extSrc, hge]
                  have hd1 := (extAnc_depth_le hG hn (ha_pr ▸ (primaryRoot_spec (D := D) hG hn).1) hab).2.1
                  have hpr_d : extDepth G D (primaryRoot G D) = 0 := by
                    have hpr_s := primaryRoot_spec (D := D) hG hn
                    have hh0 : D.height (primaryRoot G D) = 0 := by
                      have hs := D.parentEdge_spec _ hpr_s.1; rw [hpr_s.2.1] at hs; exact hs
                    unfold extDepth DfsForest.root; rw [hh0]; simp [DfsForest.rootAux]
                  have hcd := extTree_depth_succ (D := D) hG hn (e := c) (by unfold extM; wr_omega) (by simp [extIsTree, hc, hct])
                  simp only [extDst, hc, ↓reduceIte] at hcd
                  rw [ha_pr, hpr_d] at hd1; wr_omega
                have hpe_D : D.parentEdge b = some e := by
                  unfold extParentEdge at hpe
                  cases hp : D.parentEdge b with
                  | some e0 => rw [hp] at hpe; exact congrArg some (Option.some.inj hpe)
                  | none =>
                    rw [hp] at hpe
                    cases hj : (extraRoots G D).idxOf? b with
                    | none => rw [hj] at hpe; cases hpe
                    | some j => rw [hj] at hpe; have := Option.some.inj hpe; wr_omega
                have hsrc_D : D.edgeSrc e = a := by simpa [extSrc, hye] using hsrc
                exact Relation.ReflTransGen.tail (ih (hsrc_D ▸ (D.edge_lt hG hye).1)) ⟨e, hpe_D, hsrc_D⟩
            have hno_common : ∀ x < G.n, ¬ (ExtAnc G D (extDst G D c₁) x ∧ ExtAnc G D (extDst G D c₂) x) := by
              rintro x hx ⟨hx1, hx2⟩
              rcases extAnc_total_of_common_desc hG hn hx hx1 hx2 with hle | hle
              · have hne_d : extDst G D c₁ ≠ extDst G D c₂ := by
                  intro heq
                  have hp1 := extTree_parent hG hn hc₁_ext hct₁_ext
                  have hp2 := extTree_parent hG hn hc₂_ext hct₂_ext
                  rw [heq, hp2] at hp1; exact heqc (Option.some.inj hp1).symm
                have hpar2 : IsParent (extParentEdge G D) (extSrc G D) (extSrc G D c₂) (extDst G D c₂) :=
                  ⟨c₂, extTree_parent hG hn hc₂_ext hct₂_ext, rfl⟩
                have hle' : ExtAnc G D (extDst G D c₁) (extSrc G D c₂) := by
                  rcases Relation.ReflTransGen.cases_tail hle with h | ⟨p, hp, hstep⟩
                  · exact absurd h.symm hne_d
                  · rw [isParent_unique hpar2 hstep]; exact hp
                simp only [extDst, extSrc, hc₁, hc₂, ↓reduceIte] at hle'
                exact h12 (hconv_D c₁ hc₁ hct₁ _ (D.edge_lt hG hc₂).1 hle')
              · have hne_d : extDst G D c₂ ≠ extDst G D c₁ := by
                  intro heq
                  have hp1 := extTree_parent hG hn hc₁_ext hct₁_ext
                  have hp2 := extTree_parent hG hn hc₂_ext hct₂_ext
                  rw [heq, hp1] at hp2; exact heqc (Option.some.inj hp2)
                have hpar1 : IsParent (extParentEdge G D) (extSrc G D) (extSrc G D c₁) (extDst G D c₁) :=
                  ⟨c₁, extTree_parent hG hn hc₁_ext hct₁_ext, rfl⟩
                have hle' : ExtAnc G D (extDst G D c₂) (extSrc G D c₁) := by
                  rcases Relation.ReflTransGen.cases_tail hle with h | ⟨p, hp, hstep⟩
                  · exact absurd h.symm hne_d
                  · rw [isParent_unique hpar1 hstep]; exact hp
                simp only [extDst, extSrc, hc₁, hc₂, ↓reduceIte] at hle'
                exact h21 (hconv_D c₂ hc₂ hct₂ _ (D.edge_lt hG hc₁).1 hle')
            have hblk_anc : ∀ c (hc : c < extM G D) (hct : extIsTree G D c = true),
                d ∈ edgeBlock G D out side c →
                d / 2 < extM G D ∧ (d / 2 = c ∨ ExtAnc G D (extDst G D c) (extSrc G D (d / 2))) := by
              intro c hc hct hd
              unfold edgeBlock at hd; simp only [hct, ↓reduceIte] at hd
              simp only [List.mem_append, List.mem_singleton] at hd
              rcases hd with (((hr | rfl) | ht) | rfl) | hl
              · obtain ⟨b, hb, _, hanc, _, _, rfl⟩ := (inRL_spec (side := side) hout hG hn hc hct).2.2.1 _ |>.mp hr
                rw [(dart_props (D := D) hG hn (e := b) (by unfold extM; wr_omega)).2.2.2.1]
                exact ⟨by unfold extM; wr_omega, Or.inr (by simpa [extSrc, hb] using hanc)⟩
              · rw [(dart_props hG hn hc).2.2.1]; exact ⟨hc, Or.inl rfl⟩
              · have hdst_lt := (extEdge_props hG hn hc).2.1
                obtain ⟨e', he', ⟨rfl, hanc⟩ | ⟨rfl, hanc, hne_d⟩ | ⟨rfl, _, _, hanc⟩⟩ :=
                  ((tourSubtree_mem_and_nodup hout hG hn _ _ hdst_lt rfl).2 d).mp ht
                · rw [(dart_props hG hn he').2.2.1]; exact ⟨he', Or.inr hanc⟩
                · rw [(dart_props hG hn he').2.2.2.1]
                  cases ht' : extIsTree G D e'
                  · have he'_m : e' < G.m := by by_contra hge; simp [extIsTree, hge] at ht'
                    have he'_f : D.isTree e' = false := by simp [extIsTree, he'_m] at ht'; exact ht'
                    have hba := extAnc_of_anc hG (D.edge_lt hG he'_m).1 (D.back_anc e' he'_m he'_f)
                    have h1' : extDst G D e' = D.edgeDst e' := by simp [extDst, he'_m]
                    have h2' : extSrc G D e' = D.edgeSrc e' := by simp [extSrc, he'_m]
                    exact ⟨he', Or.inr (hanc.trans (h1' ▸ h2' ▸ hba))⟩
                  · have hp' : IsParent (extParentEdge G D) (extSrc G D) (extSrc G D e') (extDst G D e') :=
                      ⟨e', extTree_parent hG hn he' ht', rfl⟩
                    rcases Relation.ReflTransGen.cases_tail hanc with heq | ⟨p, hp, hstep⟩
                    · exact absurd heq hne_d
                    · rw [isParent_unique hp' hstep]; exact ⟨he', Or.inr hp⟩
                · rw [(dart_props hG hn he').2.2.2.1]; exact ⟨he', Or.inr hanc⟩
              · rw [(dart_props hG hn hc).2.2.2.1]; exact ⟨hc, Or.inl rfl⟩
              · obtain ⟨b, hb, _, hanc, _, _, rfl⟩ := (inRL_spec (side := side) hout hG hn hc hct).2.2.2 _ |>.mp hl
                rw [(dart_props (D := D) hG hn (e := b) (by unfold extM; wr_omega)).2.2.2.1]
                exact ⟨by unfold extM; wr_omega, Or.inr (by simpa [extSrc, hb] using hanc)⟩
            obtain ⟨hd_lt, h1⟩ := hblk_anc c₁ hc₁_ext hct₁_ext hd₁
            obtain ⟨_, h2⟩ := hblk_anc c₂ hc₂_ext hct₂_ext hd₂
            rcases h1 with heq1 | ha1' <;> rcases h2 with heq2 | ha2'
            · exact heqc (heq1.symm.trans heq2)
            · rw [heq1] at ha2'
              have hstep1 : IsParent (extParentEdge G D) (extSrc G D) (extSrc G D c₁) (extDst G D c₁) :=
                ⟨c₁, extTree_parent hG hn hc₁_ext hct₁_ext, rfl⟩
              exact hno_common (extDst G D c₁) (extEdge_props hG hn hc₁_ext).2.1
                ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.tail ha2' hstep1⟩
            · rw [heq2] at ha1'
              have hstep2 : IsParent (extParentEdge G D) (extSrc G D) (extSrc G D c₂) (extDst G D c₂) :=
                ⟨c₂, extTree_parent hG hn hc₂_ext hct₂_ext, rfl⟩
              exact hno_common (extDst G D c₂) (extEdge_props hG hn hc₂_ext).2.1
                ⟨Relation.ReflTransGen.tail ha1' hstep2, Relation.ReflTransGen.refl⟩
            · exact hno_common (extSrc G D (d / 2)) (extEdge_props hG hn hd_lt).1 ⟨ha1', ha2'⟩
          have hblk₂_L := edgeBlock_contiguous_root (side := side) hout hG hn hc₂_ext
          have hlo₂_blk : loDart b₂ ∈ edgeBlock G D out side c₂ := by dsimp only [loDart]; split_ifs <;> assumption
          have hhi₂_blk : hiDart b₂ ∈ edgeBlock G D out side c₂ := by dsimp only [hiDart]; split_ifs <;> assumption
          have hlo₁_L : loDart b₁ ∈ L := by
            dsimp only [loDart]; split_ifs
            · exact (tourSubtree_perm hout hG hn).symm.subset (List.mem_range.mpr (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.1)
            · exact (tourSubtree_perm hout hG hn).symm.subset (List.mem_range.mpr (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).1)
          have hhi₁_L : hiDart b₁ ∈ L := by
            dsimp only [hiDart]; split_ifs
            · exact (tourSubtree_perm hout hG hn).symm.subset (List.mem_range.mpr (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).1)
            · exact (tourSubtree_perm hout hG hn).symm.subset (List.mem_range.mpr (dart_props (D := D) hG hn (e := b₁) (by unfold extM; wr_omega)).2.1)
          have hlo₁_not : loDart b₁ ∉ edgeBlock G D out side c₂ := by
            dsimp only [loDart]; split_ifs
            · exact hdisj _ hin₁_blk
            · exact hdisj _ hout₁_blk
          have hhi₁_not : hiDart b₁ ∉ edgeBlock G D out side c₂ := by
            dsimp only [hiDart]; split_ifs
            · exact hdisj _ hout₁_blk
            · exact hdisj _ hin₁_blk
          have h1 := houtside _ hblk₂_L hlo₂_blk hhi₂_blk hlo₁_L hlo₁_not
          have h2 := houtside _ hblk₂_L hlo₂_blk hhi₂_blk hhi₁_L hhi₁_not
          rcases h1 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases h2 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
          · rcases hcross with ⟨_, h, _⟩ | ⟨h, _, _⟩
            · exact hprec_asym hb1 h
            · exact hprec_asym ha1 h
          · rcases hcross with ⟨_, _, h⟩ | ⟨h, _, _⟩
            · exact hprec_asym hb2 h
            · exact hprec_asym ha1 h
          · exact hprec_asym (hlo_lt_hi b₁ hb₁ hbk₁) (hprec_trans hb1 ha1)
          · rcases hcross with ⟨h, _, _⟩ | ⟨_, h, _⟩
            · exact hprec_asym ha1 h
            · exact hprec_asym ha2 h
  -- Finally deduce all 4 `NonCrossing` patterns from `¬ Crosses b₁ b₂` and `loDart < hiDart`!
  dsimp only
  intro b₁ b₂ hb₁ hbk₁ hb₂ hbk₂
  have hnc := hno_cross b₁ b₂ hb₁ hbk₁ hb₂ hbk₂
  have h1 := hlo_lt_hi b₁ hb₁ hbk₁
  have h2 := hlo_lt_hi b₂ hb₂ hbk₂
  dsimp only [Crosses, loDart, hiDart] at hnc h1 h2
  cases hs1 : side b₁ <;> cases hs2 : side b₂ <;>
    simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte] at hnc h1 h2
  · refine ⟨fun ⟨a, b, c⟩ => hnc (Or.inl ⟨a, b, c⟩),
      fun ⟨a, b, c⟩ => hprec_asym h1 (hprec_trans a b),
      fun ⟨a, b, c⟩ => hprec_asym h2 (hprec_trans b c),
      fun ⟨a, b, c⟩ => hprec_asym h1 (hprec_trans a b)⟩
  · refine ⟨fun ⟨a, b, c⟩ => hprec_asym h2 (hprec_trans b c),
      fun ⟨a, b, c⟩ => hprec_asym h1 (hprec_trans a b),
      fun ⟨a, b, c⟩ => hnc (Or.inl ⟨a, b, c⟩),
      fun ⟨a, b, c⟩ => hprec_asym h1 (hprec_trans a b)⟩
  · refine ⟨fun ⟨a, b, c⟩ => hprec_asym h1 (hprec_trans a b),
      fun ⟨a, b, c⟩ => hprec_asym h2 (hprec_trans b c),
      fun ⟨a, b, c⟩ => hprec_asym h1 (hprec_trans a b),
      fun ⟨a, b, c⟩ => hnc (Or.inl ⟨a, b, c⟩)⟩
  · refine ⟨fun ⟨a, b, c⟩ => hprec_asym h1 (hprec_trans a b),
      fun ⟨a, b, c⟩ => hnc (Or.inl ⟨a, b, c⟩),
      fun ⟨a, b, c⟩ => hprec_asym h1 (hprec_trans a b),
      fun ⟨a, b, c⟩ => hprec_asym h2 (hprec_trans b c)⟩

end TourNonCrossing

/-! ## 6. Main theorems: `buildRotSystem_spec` and full Left-Right Planarity Criterion -/

section Main

variable {G : Graph}

/-- **Main embedding theorem**: given a simple graph `G`, a DFS forest `D`, `nestingDepth`-sorted
outgoing lists `out`, and a `LowptUniform` left-right partition `side`, `buildRotSystem G D out side`
is a spherical embedding containing `G` with `R.n' ≤ max G.n 2` and `R.m' ≤ G.m + max G.n 2`. -/
public theorem buildRotSystem_spec (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool}
    (hlr : D.IsLRPartition side) (hunif : LowptUniform D side) :
    let R := buildRotSystem G D out side
    R.Contains G ∧ R.IsSphereEmbedding ∧
      R.n' ≤ max G.n 2 ∧ R.m' ≤ G.m + max G.n 2 := by
  by_cases hn1 : G.n ≤ 1
  · simp only [buildRotSystem, hn1, ↓reduceIte]
    exact trivialRotSystem_spec hG hn1
  · have hn2 : 2 ≤ G.n := by wr_omega
    have hn0 : 0 < G.n := by wr_omega
    wr_set R := buildRotSystem G D out side
    obtain ⟨hV, hC, hbn, hbm⟩ := buildRotSystem_valid_contains hout hG hn2
    refine ⟨hC, ?_, hbn, hbm⟩
    have hR_n : R.n' = G.n := by simp [R, buildRotSystem, hn1]
    have hR_m : R.m' = extM G D := by simp [R, buildRotSystem, hn1]
    have hR_ends : R.ends = extEnds G D := by simp [R, buildRotSystem, hn1]
    have hR_rot : ∀ v < G.n, R.rot.getD v [] = rotAt G D out side v := by
      intro v hv
      simp only [R, buildRotSystem, hn1, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp [hv])]; simp
    have hpos_m : 0 < R.m' := hV.1
    -- Connectedness of `R`: every `u < G.n` reaches `primaryRoot G D` along the extended spanning tree!
    have hconn : ∀ u < R.n', ∀ v < R.n',
        Relation.ReflTransGen (fun a b => ∃ e < R.m',
          R.ends.getD e (0, 0) = (a, b) ∨ R.ends.getD e (0, 0) = (b, a)) u v := by
      have hreach_root : ∀ u < G.n,
          Relation.ReflTransGen (fun a b => ∃ e < R.m',
            R.ends.getD e (0, 0) = (a, b) ∨ R.ends.getD e (0, 0) = (b, a)) (primaryRoot G D) u := by
        intro u hu
        have hanc := extAnc_primaryRoot (D := D) hG hn0 hu
        induction hanc with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hbc ih =>
          obtain ⟨e, hpe, hsrc⟩ := hbc
          have hps := extParentEdge_spec (D := D) hG hn0 hu
          rw [hpe] at hps
          have hb_lt : b < G.n := hsrc ▸ (extEdge_props hG hn0 hps.1).1
          have hstep : ∃ e' < R.m', R.ends.getD e' (0, 0) = (b, c) ∨ R.ends.getD e' (0, 0) = (c, b) := by
            refine ⟨e, hR_m ▸ hps.1, Or.inl ?_⟩
            rw [hR_ends, (extEdge_props hG hn0 hps.1).2.2.2, hsrc, hps.2.2]
          exact Relation.ReflTransGen.tail (ih hb_lt) hstep
      have hsym : ∀ a b,
          Relation.ReflTransGen (fun x y => ∃ e < R.m',
            R.ends.getD e (0, 0) = (x, y) ∨ R.ends.getD e (0, 0) = (y, x)) a b →
          Relation.ReflTransGen (fun x y => ∃ e < R.m',
            R.ends.getD e (0, 0) = (x, y) ∨ R.ends.getD e (0, 0) = (y, x)) b a := by
        intro a b h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y _ hxy ih =>
          obtain ⟨e, he, h1 | h2⟩ := hxy
          · exact Relation.ReflTransGen.head ⟨e, he, Or.inr h1⟩ ih
          · exact Relation.ReflTransGen.head ⟨e, he, Or.inl h2⟩ ih
      intro u hu v hv
      exact (hsym _ _ (hreach_root u (hR_n ▸ hu))).trans (hreach_root v (hR_n ▸ hv))
    -- Augmented Euler tour `L := tourSubtree (primaryRoot G D)`.
    wr_set L := tourSubtree G D out side (primaryRoot G D)
    have hL_perm : L.Perm (List.range (2 * R.m')) := by
      rw [hR_m]; exact tourSubtree_perm hout hG hn0
    have hL_len : L.length = 2 * R.m' := by rw [hL_perm.length_eq, List.length_range]
    have hL_nd : L.Nodup := hL_perm.nodup_iff.mpr List.nodup_range
    -- Bijection `eL : Fin (2 * R.m') ≃ Fin (2 * R.m')` sending `i ↦ L[i]`.
    let fL : Fin (2 * R.m') → Fin (2 * R.m') := fun i =>
      ⟨L[i.1]'(by wr_omega), List.mem_range.mp (hL_perm.subset (List.getElem_mem _))⟩
    have hfL_bij : Function.Bijective fL :=
      (Finite.injective_iff_bijective).mp fun i j hij => Fin.ext <|
        (List.Nodup.getElem_inj_iff hL_nd).mp (congrArg Fin.val hij)
    let eL : Fin (2 * R.m') ≃ Fin (2 * R.m') := Equiv.ofBijective fL hfL_bij
    -- Define the involution `τ : Fin (2 * R.m') → Fin (2 * R.m')`: fixes tree darts, swaps back darts!
    let τDart : Fin (2 * R.m') → Fin (2 * R.m') := fun d =>
      if extIsTree G D (d.1 / 2) then d else ⟨twin d.1, twin_lt d.2⟩
    let τ : Fin (2 * R.m') → Fin (2 * R.m') := fun i => eL.symm (τDart (eL i))
    have hτDart_inv : Function.Involutive τDart := by
      intro d; dsimp only [τDart]
      split_ifs with h1 h2
      · rfl
      · exfalso; rw [twin_div_two] at h2; exact h1 h2
      · apply Fin.ext; dsimp only [twin]; split_ifs <;> wr_omega
    have hτ_inv : Function.Involutive τ := fun i => by
      dsimp only [τ]; rw [Equiv.apply_symm_apply, hτDart_inv, Equiv.symm_apply_apply]
    -- Count non-fixed points of `τ`: `2 * k` where `k = back-edge count` and `R.n' + k = R.m' + 1`!
    -- Specifically, `k = (List.range G.m).countP (fun e => !D.isTree e)` = `extM G D + 1 - G.n`!
    have htree_count : ((List.range (extM G D)).filter (extIsTree G D)).length = G.n - 1 := by
      -- Bijection between `{ e < extM | extIsTree e = true }` and `{ v < G.n | v ≠ primaryRoot G D }` via `extDst`!
      have hpr := primaryRoot_spec (D := D) hG hn0
      let S_tree := (Finset.range (extM G D)).filter (fun e => extIsTree G D e = true)
      let S_vert := (Finset.range G.n).erase (primaryRoot G D)
      have hcard_eq : S_tree.card = S_vert.card := by
        refine Finset.card_bij (fun e _ => extDst G D e) ?_ ?_ ?_
        · intro e he
          simp only [S_tree, Finset.mem_filter, Finset.mem_range] at he
          simp only [S_vert, Finset.mem_erase, Finset.mem_range]
          refine ⟨fun h => ?_, (extEdge_props hG hn0 he.1).2.1⟩
          have hp := extTree_parent hG hn0 he.1 he.2
          rw [h] at hp
          have hnone : extParentEdge G D (primaryRoot G D) = none := by
            unfold extParentEdge; rw [hpr.2.1, List.idxOf?_eq_none_iff.mpr hpr.2.2]
          rw [hnone] at hp; cases hp
        · intro e₁ h1 e₂ h2 heq
          simp only [S_tree, Finset.mem_filter, Finset.mem_range] at h1 h2
          have hp1 := extTree_parent hG hn0 h1.1 h1.2
          have hp2 := extTree_parent hG hn0 h2.1 h2.2
          rw [heq, hp2] at hp1; exact (Option.some.inj hp1).symm
        · intro v hv
          simp only [S_vert, Finset.mem_erase, Finset.mem_range] at hv
          have hps := extParentEdge_spec (D := D) hG hn0 hv.2
          cases hpe : extParentEdge G D v with
          | none => rw [hpe] at hps; exact absurd hps hv.1
          | some e =>
            rw [hpe] at hps
            exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hps.1, hps.2.1⟩, hps.2.2⟩
      have hS_vert_card : S_vert.card = G.n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hpr.1), Finset.card_range]
      have hS_tree_len : S_tree.card = ((List.range (extM G D)).filter (extIsTree G D)).length := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        congr 1; ext e; simp [S_tree]
      wr_omega
    wr_set k := ((List.range (extM G D)).filter (fun e => !extIsTree G D e)).length
    have hk_sum : R.n' + k = R.m' + 1 := by
      have hlen_part : ∀ (l : List ℕ) (p : ℕ → Bool),
          (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
        intro l p; induction l with
        | nil => rfl
        | cons a t ih => cases hp : p a <;> simp [hp] <;> wr_omega
      have hlp := hlen_part (List.range (extM G D)) (extIsTree G D)
      rw [List.length_range] at hlp
      wr_omega
    have hnf : Nat.card { i : Fin (2 * R.m') // τ i ≠ i } = 2 * k := by
      have hbij1 : { i : Fin (2 * R.m') // τ i ≠ i } ≃ { d : Fin (2 * R.m') // τDart d ≠ d } :=
        { toFun := fun ⟨i, hi⟩ => ⟨eL i, fun h => hi (by dsimp [τ]; rw [h, Equiv.symm_apply_apply])⟩
          invFun := fun ⟨d, hd⟩ => ⟨eL.symm d, fun h => hd (by
            have h' := congrArg eL h; dsimp [τ] at h'; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'; exact h')⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (Equiv.symm_apply_apply eL i)
          right_inv := fun ⟨d, _⟩ => Subtype.ext (Equiv.apply_symm_apply eL d) }
      rw [Nat.card_congr hbij1]
      classical
      let S_nf : Finset (Fin (2 * R.m')) := Finset.univ.filter (fun d => τDart d ≠ d)
      let S_bk : Finset ℕ := (Finset.range (extM G D)).filter (fun e => !extIsTree G D e = true)
      have hSnf_eq : Nat.card { d : Fin (2 * R.m') // τDart d ≠ d } = S_nf.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hSbk_eq : S_bk.card = k := by
        dsimp only [k]
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        congr 1; ext e; simp [S_bk]
      have hcard_prod : S_nf.card = (S_bk ×ˢ (Finset.univ : Finset Bool)).card := by
        refine Finset.card_bij (fun d _ => (d.1 / 2, d.1 % 2 == 1)) ?_ ?_ ?_
        · intro d hd
          simp only [S_nf, Finset.mem_filter, Finset.mem_univ, true_and] at hd
          simp only [Finset.mem_product, S_bk, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, and_true]
          refine ⟨by wr_omega, ?_⟩
          cases ht : extIsTree G D (d.1 / 2)
          · rfl
          · exfalso; exact hd (by simp [τDart, ht])
        · intro d₁ _ d₂ _ heq
          have h1 : d₁.1 / 2 = d₂.1 / 2 := congrArg Prod.fst heq
          have h2 : (d₁.1 % 2 == 1) = (d₂.1 % 2 == 1) := congrArg Prod.snd heq
          apply Fin.ext
          by_cases hm : d₁.1 % 2 = 1 <;> simp [hm] at h2 <;> wr_omega
        · rintro ⟨e, b⟩ heb
          simp only [Finset.mem_product, S_bk, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, and_true] at heb
          have hbk : extIsTree G D e = false := by cases h : extIsTree G D e <;> simp_all
          refine ⟨⟨2 * e + b.toNat, by cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> wr_omega⟩, ?_, ?_⟩
          · simp only [S_nf, Finset.mem_filter, Finset.mem_univ, true_and]
            have hdiv : (2 * e + b.toNat) / 2 = e := by cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> wr_omega
            intro hEq
            have hval := congrArg Fin.val hEq
            simp only [τDart, hdiv, hbk, Bool.false_eq_true, ↓reduceIte, twin] at hval
            split_ifs at hval <;> wr_omega
          · refine Prod.ext (by cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> wr_omega) ?_
            cases b
            · simp
            · have : (2 * e + 1) % 2 = 1 := by wr_omega
              simp [this]
      rw [hSnf_eq, hcard_prod, Finset.card_product, hSbk_eq]
      change k * 2 = 2 * k; wr_omega
    -- Verify `NonCrossing τ` from `tourSubtree_nonCrossing`!
    have hnc : NonCrossing τ := by
      intro a b h1 h2 h3
      have ha_nf : τ a ≠ a := fun h => by rw [h] at h2; wr_omega
      have hb_nf : τ b ≠ b := fun h => by rw [h] at h3; wr_omega
      have ha_bk : extIsTree G D ((eL a).1 / 2) = false := by
        cases ht : extIsTree G D ((eL a).1 / 2)
        · rfl
        · exfalso; exact ha_nf (by dsimp [τ, τDart]; simp [ht])
      have hb_bk : extIsTree G D ((eL b).1 / 2) = false := by
        cases ht : extIsTree G D ((eL b).1 / 2)
        · rfl
        · exfalso; exact hb_nf (by dsimp [τ, τDart]; simp [ht])
      wr_set b₁ := (eL a).1 / 2
      wr_set b₂ := (eL b).1 / 2
      have hb₁_lt : b₁ < G.m := by by_contra hge; simp [extIsTree, hge] at ha_bk
      have hb₂_lt : b₂ < G.m := by by_contra hge; simp [extIsTree, hge] at hb_bk
      have hb₁_f : D.isTree b₁ = false := by simp [extIsTree, hb₁_lt] at ha_bk; exact ha_bk
      have hb₂_f : D.isTree b₂ = false := by simp [extIsTree, hb₂_lt] at hb_bk; exact hb_bk
      have hτa_val : (eL (τ a)).1 = twin (eL a).1 := by
        dsimp only [τ]; rw [Equiv.apply_symm_apply]; dsimp only [τDart]; rw [ha_bk]; rfl
      have hτb_val : (eL (τ b)).1 = twin (eL b).1 := by
        dsimp only [τ]; rw [Equiv.apply_symm_apply]; dsimp only [τDart]; rw [hb_bk]; rfl
      have hp1 : Precedes L (eL a).1 (eL b).1 := ⟨a.1, b.1, by wr_omega, by wr_omega, h1, rfl, rfl⟩
      have hp2 : Precedes L (eL b).1 (twin (eL a).1) :=
        ⟨b.1, (τ a).1, by wr_omega, by wr_omega, h2, rfl, hτa_val⟩
      have hp3 : Precedes L (twin (eL a).1) (twin (eL b).1) :=
        ⟨(τ a).1, (τ b).1, by wr_omega, by wr_omega, h3, hτa_val, hτb_val⟩
      have dp₁ := dart_props (D := D) hG hn0 (e := b₁) (by unfold extM; wr_omega)
      have dp₂ := dart_props (D := D) hG hn0 (e := b₂) (by unfold extM; wr_omega)
      have hca : (eL a).1 = outDart G D b₁ ∨ (eL a).1 = inDart G D b₁ := by
        have := dp₁.2.2.1; have := dp₁.2.2.2.1; have := dp₁.2.2.2.2.1; wr_omega
      have hcb : (eL b).1 = outDart G D b₂ ∨ (eL b).1 = inDart G D b₂ := by
        have := dp₂.2.2.1; have := dp₂.2.2.2.1; have := dp₂.2.2.2.2.1; wr_omega
      have hnc_tour := tourSubtree_nonCrossing hout hG hn0 hlr hunif b₁ b₂ hb₁_lt hb₁_f hb₂_lt hb₂_f
      rcases hca with ha_eq | ha_eq <;> rcases hcb with hb_eq | hb_eq
      · rw [ha_eq, hb_eq] at hp1 hp2 hp3
        rw [dp₁.2.2.2.2.2.1] at hp2 hp3; rw [dp₂.2.2.2.2.2.1] at hp3
        exact hnc_tour.1 ⟨hp1, hp2, hp3⟩
      · rw [ha_eq, hb_eq] at hp1 hp2 hp3
        rw [dp₁.2.2.2.2.2.1] at hp2 hp3; rw [dp₂.2.2.2.2.2.2.1] at hp3
        exact hnc_tour.2.2.1 ⟨hp1, hp2, hp3⟩
      · rw [ha_eq, hb_eq] at hp1 hp2 hp3
        rw [dp₁.2.2.2.2.2.2.1] at hp2 hp3; rw [dp₂.2.2.2.2.2.1] at hp3
        exact hnc_tour.2.2.2 ⟨hp1, hp2, hp3⟩
      · rw [ha_eq, hb_eq] at hp1 hp2 hp3
        rw [dp₁.2.2.2.2.2.2.1] at hp2 hp3; rw [dp₂.2.2.2.2.2.2.1] at hp3
        exact hnc_tour.2.1 ⟨hp1, hp2, hp3⟩
    -- Verify `hstep`: `R.nextDart (twin L[i]) = L[cycSucc (τ i)]`!
    have hstep : ∀ i : Fin (2 * R.m'),
        R.nextDart (twin (L[i.1]'(by wr_omega))) =
          L[(cycSucc (by wr_omega : 0 < 2 * R.m') (τ i)).1]'(by wr_omega) := by
      have hpr := primaryRoot_spec (D := D) hG hn0
      obtain ⟨hL_adj, hL_nil, hL_ends⟩ := tourSubtree_adjStep hout hG hn2 _ (primaryRoot G D) hpr.1 rfl
      have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      have hrot_pr : rotAt G D out side (primaryRoot G D) =
          (outExt G D out side (primaryRoot G D)).flatMap (edgeRot G D out side) := by
        unfold rotAt
        have hnone : extParentEdge G D (primaryRoot G D) = none := by
          unfold extParentEdge; rw [hpr.2.1, List.idxOf?_eq_none_iff.mpr hpr.2.2]
        rw [hnone]; rfl
      have hL_wrap : R.nextDart (enterDart G D (L.getLast hL_ne)) = L.head hL_ne := by
        have hflat_ne : (outExt G D out side (primaryRoot G D)).flatMap (edgeRot G D out side) ≠ [] :=
          fun h => hL_ne (hL_nil.mpr h)
        obtain ⟨hhead, hlast⟩ := hL_ends hL_ne hflat_ne
        rw [hhead, hlast]
        revert hflat_ne
        rw [← hrot_pr]
        intro hflat_ne _ _
        have hmem_last : (rotAt G D out side (primaryRoot G D)).getLast hflat_ne ∈
            rotAt G D out side (primaryRoot G D) := List.getLast_mem _
        have horig : R.origin ((rotAt G D out side (primaryRoot G D)).getLast hflat_ne) =
            primaryRoot G D := by
          obtain ⟨e', he', ⟨heq, hsrc'⟩ | ⟨heq, hdst'⟩⟩ :=
            ((rotAt_spec hout hG hn2 hpr.1).2.2 _).mp hmem_last
          · rw [heq, (dart_props hG hn0 he').2.2.2.2.2.2.2 R hR_ends |>.1, hsrc']
          · rw [heq, (dart_props hG hn0 he').2.2.2.2.2.2.2 R hR_ends |>.2, hdst']
        dsimp only [RotationSystem.nextDart]
        rw [horig, hR_rot _ hpr.1, nextInList_last (rotAt_spec hout hG hn2 hpr.1).1]
      have hstep_ent : ∀ j : Fin (2 * R.m'),
          R.nextDart (enterDart G D (L[j.1]'(by wr_omega))) =
            L[(cycSucc (by wr_omega : 0 < 2 * R.m') j).1]'(by wr_omega) := by
        intro j
        by_cases hj : j.1 + 1 < 2 * R.m'
        · have hmod : (j.1 + 1) % (2 * R.m') = j.1 + 1 := Nat.mod_eq_of_lt hj
          have hjL : j.1 + 1 < L.length := by rw [hL_len]; exact hj
          dsimp only [cycSucc]; simp only [hmod]
          exact hL_adj j.1 hjL
        · have hj_eq : j.1 = L.length - 1 := by wr_omega
          have hmod : (j.1 + 1) % (2 * R.m') = 0 := by
            rw [show j.1 + 1 = 2 * R.m' by wr_omega, Nat.mod_self]
          dsimp only [cycSucc]; simp only [hmod]
          have hlast_eq : L[j.1]'(by wr_omega) = L.getLast hL_ne := by
            rw [List.getLast_eq_getElem hL_ne]; congr 1
          have hhead_eq : L[0]'(by wr_omega) = L.head hL_ne := (List.head_eq_getElem hL_ne).symm
          rw [hlast_eq, hhead_eq]; exact hL_wrap
      intro i
      -- Key identity: `twin L[i] = enterDart L[τ i]`!
      have htw_eq : twin (L[i.1]'(by wr_omega)) = enterDart G D (L[(τ i).1]'(by wr_omega)) := by
        have hτ_val : L[(τ i).1]'(by wr_omega) = (τDart (eL i)).1 := by
          have := congrArg Fin.val (Equiv.apply_symm_apply eL (τDart (eL i)))
          exact this
        rw [hτ_val]
        dsimp only [τDart, enterDart]
        change twin (eL i).1 = _
        split_ifs with h1 h2
        · rfl
        · exfalso; rw [twin_div_two] at h2; exact h1 h2
        · rfl
      rw [htw_eq]
      exact hstep_ent (τ i)
    exact sphereEmbedding_of_eulerTour R hV hpos_m hconn L hL_perm τ hτ_inv hnc hstep k hk_sum hnf

/-- **Reverse direction of the Left-Right Planarity Criterion**: if a DFS forest `D` of a simple
graph `G` admits a left-right partition, then `G` embeds in the sphere. -/
public theorem embedsIn_sphere_of_hasLRPartition (hG : G.IsSimple) (D : DfsForest G)
    (h : D.HasLRPartition) : G.EmbedsIn 2 True := by
  -- Construct a `nestingDepth`-sorted outgoing edge list `out` for `D`.
  let out : ℕ → List ℕ := fun u =>
    ((List.range G.m).filter (fun e => D.edgeSrc e == u)).mergeSort
      (fun e₁ e₂ => decide (D.nestingDepth e₁ ≤ D.nestingDepth e₂))
  have hout : OutSorted G D out :=
    { mem_iff := fun u _ e => by
        simp only [out, (List.mergeSort_perm _ _).mem_iff, List.mem_filter, List.mem_range, beq_iff_eq]
      nodup := fun u _ =>
        ((List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_range.filter _))
      sorted := fun u _ => by
        have hp := List.pairwise_mergeSort (l := (List.range G.m).filter (fun e => D.edgeSrc e == u))
          (le := fun e₁ e₂ => decide (D.nestingDepth e₁ ≤ D.nestingDepth e₂))
          (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
          (fun a b => by
            by_cases h : D.nestingDepth a ≤ D.nestingDepth b
            · simp [h]
            · have h2 : D.nestingDepth b ≤ D.nestingDepth a := by wr_omega
              simp [h2])
        exact List.Pairwise.imp (fun h => of_decide_eq_true h) hp }
  -- Run the constraint solver `solveAll D out`! By completeness, it succeeds and produces a
  -- `LowptUniform` left-right partition `F.Eval (G.m + 1)`.
  have hsome : (solveAll D out).isSome := solveAll_complete hG hout h
  obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨_, hlr, hunif⟩ := solveAll_sound hG hout hF
  obtain ⟨hC, hS, _, _⟩ := buildRotSystem_spec hG hout hlr hunif
  exact hS.embedsIn hC

/-- **Full Left-Right Planarity Criterion** (de Fraysseix–Rosenstiehl 1982, Brandes 2009):
a simple graph `G` embeds in the sphere if and only if any (every) DFS forest `D` of `G` admits
a left-right partition. -/
public theorem hasLRPartition_iff_embedsIn_sphere (hG : G.IsSimple) (D : DfsForest G) :
    D.HasLRPartition ↔ G.EmbedsIn 2 True :=
  ⟨embedsIn_sphere_of_hasLRPartition hG D, fun h => embedsIn_sphere_imp_hasLRPartition hG h D⟩

end Main

end MinorDecomp.Planarity

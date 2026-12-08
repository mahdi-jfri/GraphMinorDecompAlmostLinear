module

public import MinorDecomp.Planarity.LRDef
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical model and correctness of the Brandes constraint solver

This file formalizes Brandes' conflict-pair constraint solver (Brandes, *The Left-Right Planarity
Test*, 2009, Section 4, Algorithms 3–5) together with its signed reference forest `(ref, flip)`,
over a `DfsForest G` whose outgoing edges are sorted by `D.nestingDepth`.

We prove both directions of correctness:
* **Soundness** (`solveAll_sound`): if `solveAll D out = some F`, then `F` is acyclic
  (`ForestInv G F`) and `D.IsLRPartition (F.Eval (G.m + 1))`.
* **Completeness** (`solveAll_complete`): if `D.HasLRPartition`, then `(solveAll D out).isSome`.

Each conflict pair `MPair` holds two lists `L, R : List ℕ` sorted in non-decreasing order of return
height `retH D b = D.height (D.edgeDst b)` and forming `ref`-chains in `F` from `getLast` (high)
down to `head` (low, with `F.ref head = none`). Consequently, every stack operation inspects only
`head?` and `getLast?` and links only at roots, matching the `O(n + m)` WordRAM implementation in
`SolverProg.lean` step for step.
-/

@[expose] public section

namespace MinorDecomp.Planarity

namespace Solver

variable {G : Graph}

/-! ## 1. Signed reference forest and acyclicity -/

/-- A signed reference forest on back edges: `side b = xor (flip b) (side r)` whenever
`ref b = some r`. -/
structure SignForest where
  ref : ℕ → Option ℕ
  flip : ℕ → Bool

/-- Empty reference forest (no constraints). -/
def SignForest.empty : SignForest := ⟨fun _ => none, fun _ => false⟩

/-- Add a link `b → r` with sign `fl` (`false` = same side, `true` = opposite side). -/
def SignForest.link (F : SignForest) (b r : ℕ) (fl : Bool) : SignForest :=
  ⟨Function.update F.ref b (some r), Function.update F.flip b fl⟩

/-- `side` respects every link in `F`. -/
def SignForest.Respects (F : SignForest) (side : ℕ → Bool) : Prop :=
  ∀ b r, F.ref b = some r → side b = xor (F.flip b) (side r)

/-- `F'` extends `F`: every existing link of `F` is preserved with the same sign in `F'`. -/
def SignForest.Extends (F F' : SignForest) : Prop :=
  ∀ b r, F.ref b = some r → F'.ref b = some r ∧ F'.flip b = F.flip b

theorem SignForest.extends_refl (F : SignForest) : F.Extends F :=
  fun _ _ h => ⟨h, rfl⟩

theorem SignForest.extends_trans {F₁ F₂ F₃ : SignForest}
    (h12 : F₁.Extends F₂) (h23 : F₂.Extends F₃) : F₁.Extends F₃ := fun b r h => by
  obtain ⟨h2, hf2⟩ := h12 b r h
  obtain ⟨h3, hf3⟩ := h23 b r h2
  exact ⟨h3, hf3.trans hf2⟩

theorem SignForest.respects_of_extends {F F' : SignForest} {side : ℕ → Bool}
    (hext : F.Extends F') (h : F'.Respects side) : F.Respects side := fun b r hbr => by
  obtain ⟨hbr', hfl'⟩ := hext b r hbr
  have := h b r hbr'
  rwa [hfl'] at this

theorem SignForest.extends_link {F : SignForest} {b r : ℕ} {fl : Bool}
    (hnone : F.ref b = none) : F.Extends (F.link b r fl) := by
  intro x y hxy
  have hne : x ≠ b := fun h => by rw [h, hnone] at hxy; cases hxy
  simp [SignForest.link, hne, hxy]

/-- Evaluate `F` up to `k` steps, assigning `false` to roots (`F.ref b = none`). -/
def SignForest.Eval (F : SignForest) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, b =>
    match F.ref b with
    | none => false
    | some r => xor (F.flip b) (F.Eval k r)

/-- Following `F.ref` from `b` reaches root `r` (where `F.ref r = none`) in `< k` steps. -/
def SignForest.ReachesRootTo (F : SignForest) (r : ℕ) : ℕ → ℕ → Prop
  | 0, _ => False
  | k + 1, b =>
    match F.ref b with
    | none => b = r
    | some p => F.ReachesRootTo r k p

theorem SignForest.reachesRootTo_mono {F : SignForest} {r k₁ k₂ b : ℕ}
    (h : F.ReachesRootTo r k₁ b) (hle : k₁ ≤ k₂) : F.ReachesRootTo r k₂ b := by
  induction k₁ generalizing k₂ b with
  | zero => exact False.elim h
  | succ k₁ ih =>
    cases k₂ with
    | zero => wr_omega
    | succ k₂ =>
      simp only [ReachesRootTo] at h ⊢
      cases href : F.ref b with
      | none => rw [href] at h; exact h
      | some p => rw [href] at h; exact ih h (by wr_omega)

theorem SignForest.reachesRootTo_of_none {F : SignForest} {b k : ℕ}
    (hk : 0 < k) (h : F.ref b = none) : F.ReachesRootTo b k b := by
  cases k with
  | zero => wr_omega
  | succ k => simp [ReachesRootTo, h]

theorem SignForest.eval_eq_of_reachesRootTo {F : SignForest} {r : ℕ} :
    ∀ {k₁ k₂ b}, F.ReachesRootTo r k₁ b → k₁ ≤ k₂ → F.Eval k₁ b = F.Eval k₂ b
  | 0, _, _, h, _ => False.elim h
  | k₁ + 1, 0, _, _, hle => by wr_omega
  | k₁ + 1, k₂ + 1, b, h, hle => by
    simp only [ReachesRootTo] at h
    simp only [Eval]
    cases href : F.ref b with
    | none => rfl
    | some p =>
      simp only [href] at h ⊢
      rw [eval_eq_of_reachesRootTo (k₁ := k₁) (k₂ := k₂) h (by wr_omega)]

/-- Pigeonhole: if every link stays inside `< m` and `b < m` reaches root `r` in some finite
number of steps `k`, then it reaches `r` in `< m + 1` steps. -/
theorem SignForest.reachesRootTo_bound {F : SignForest} {m r k b : ℕ}
    (hlt : ∀ x y, F.ref x = some y → x < m ∧ y < m)
    (hb : b < m) (h : F.ReachesRootTo r k b) : F.ReachesRootTo r (m + 1) b := by
  suffices ∀ (k : ℕ) (b : ℕ) (seen : List ℕ),
      b < m → seen.Nodup → (∀ x ∈ seen, x < m) →
      (∀ x ∈ seen, ∃ y, F.ref x = some y ∧ (y ∈ seen ∨ y = b)) →
      b ∉ seen → F.ReachesRootTo r k b →
      F.ReachesRootTo r (m - seen.length + 1) b by
    simpa using this k b [] hb List.nodup_nil (by simp) (by simp) (by simp) h
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ h; exact False.elim h
  | succ k ih =>
    intro b seen hb hnd hseen hclosed hnotmem hreach
    have hlen_lt : seen.length < m := by
      have hnd' : (b :: seen).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd⟩
      have hlt' : ∀ x ∈ b :: seen, x < m := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact hseen x hx
      have hcard : (b :: seen).toFinset.card ≤ (Finset.range m).card :=
        Finset.card_le_card fun x hx => Finset.mem_range.mpr (hlt' x (List.mem_toFinset.mp hx))
      rw [List.toFinset_card_of_nodup hnd', Finset.card_range, List.length_cons] at hcard
      wr_omega
    have hstep_eq : m - seen.length + 1 = (m - (seen.length + 1) + 1) + 1 := by wr_omega
    rw [hstep_eq]
    simp only [ReachesRootTo] at hreach ⊢
    cases href : F.ref b with
    | none => rw [href] at hreach; exact hreach
    | some p =>
      rw [href] at hreach
      have hp_lt : p < m := (hlt b p href).2
      have hp_notmem : p ∉ b :: seen := by
        intro hmem
        have htrap : ∀ t x, x ∈ b :: seen → ¬ F.ReachesRootTo r t x := by
          intro t
          induction t with
          | zero => intro _ _ h; exact h
          | succ t iht =>
            intro x hx hr
            simp only [ReachesRootTo] at hr
            rcases List.mem_cons.mp hx with rfl | hx'
            · rw [href] at hr; exact iht p hmem hr
            · obtain ⟨y, hfy, hy⟩ := hclosed x hx'
              rw [hfy] at hr
              rcases hy with hy' | hy'
              · exact iht y (List.mem_cons_of_mem _ hy') hr
              · rw [hy'] at hr; exact iht b (List.mem_cons_self ..) hr
        exact htrap k p hmem hreach
      have hih := ih p (b :: seen) hp_lt (List.nodup_cons.mpr ⟨hnotmem, hnd⟩)
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [hb, hseen x hx])
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨p, href, Or.inr rfl⟩
          · obtain ⟨y, hfy, hy⟩ := hclosed x hx
            rcases hy with hy' | hy'
            · exact ⟨y, hfy, Or.inl (List.mem_cons_of_mem _ hy')⟩
            · exact ⟨y, hfy, Or.inl (hy' ▸ List.mem_cons_self ..)⟩)
        hp_notmem hreach
      have hlen_eq : m - (b :: seen).length + 1 = m - (seen.length + 1) + 1 := rfl
      rwa [hlen_eq] at hih

/-- Linking a root `x` (`F.ref x = none`) to `y` preserves paths to any root `r ≠ x`. -/
theorem SignForest.reachesRootTo_link_ne {F : SignForest} {x y r k b : ℕ} {fl : Bool}
    (hnone : F.ref x = none) (hrx : r ≠ x) (h : F.ReachesRootTo r k b) :
    (F.link x y fl).ReachesRootTo r k b := by
  induction k generalizing b with
  | zero => exact False.elim h
  | succ k ih =>
    simp only [ReachesRootTo] at h ⊢
    by_cases hbx : b = x
    · subst hbx
      rw [hnone] at h
      exact absurd h.symm hrx
    · simp only [SignForest.link, Function.update_of_ne hbx]
      cases href : F.ref b with
      | none => rw [href] at h; exact h
      | some p => rw [href] at h; exact ih h

/-- Linking a root `x` (`F.ref x = none`) to `y` redirects any node reaching `x` to whatever
root `r ≠ x` node `y` reaches. -/
theorem SignForest.reachesRootTo_link_eq {F : SignForest} {x y r k₁ k₂ b : ℕ} {fl : Bool}
    (hnone : F.ref x = none) (hrx : r ≠ x)
    (hb : F.ReachesRootTo x k₁ b) (hy : F.ReachesRootTo r k₂ y) :
    (F.link x y fl).ReachesRootTo r (k₁ + k₂) b := by
  induction k₁ generalizing b with
  | zero => exact False.elim hb
  | succ k₁ ih =>
    have hadd : k₁ + 1 + k₂ = (k₁ + k₂) + 1 := by wr_omega
    rw [hadd]
    simp only [ReachesRootTo] at hb ⊢
    by_cases hbx : b = x
    · subst hbx
      simp only [SignForest.link, Function.update_self]
      exact SignForest.reachesRootTo_mono (reachesRootTo_link_ne hnone hrx hy) (by wr_omega)
    · simp only [SignForest.link, Function.update_of_ne hbx]
      cases href : F.ref b with
      | none => rw [href] at hb; exact absurd hb hbx
      | some p => rw [href] at hb; exact ih hb

/-- Forest invariant: every link stays inside `< G.m`, and every edge `b < G.m` reaches a root in
`< G.m + 1` steps. -/
structure ForestInv (G : Graph) (F : SignForest) : Prop where
  ref_lt : ∀ b r, F.ref b = some r → b < G.m ∧ r < G.m
  reaches : ∀ b < G.m, ∃ r < G.m, F.ReachesRootTo r (G.m + 1) b

theorem ForestInv.empty (G : Graph) : ForestInv G SignForest.empty where
  ref_lt := fun _ _ h => by simp [SignForest.empty] at h
  reaches := fun b hb => ⟨b, hb, SignForest.reachesRootTo_of_none (by wr_omega) rfl⟩

/-- Linking a root `x < G.m` (`F.ref x = none`) to `y < G.m` whose root is `r ≠ x` preserves
`ForestInv G`. -/
theorem ForestInv.link {F : SignForest} (hF : ForestInv G F)
    {x y r k : ℕ} {fl : Bool}
    (hx : x < G.m) (hy : y < G.m) (hnone : F.ref x = none)
    (hr_lt : r < G.m) (hrx : r ≠ x) (hy_reach : F.ReachesRootTo r k y) :
    ForestInv G (F.link x y fl) := by
  have href_lt : ∀ a b, (F.link x y fl).ref a = some b → a < G.m ∧ b < G.m := by
    intro a b hab
    by_cases hax : a = x
    · subst hax; simp only [SignForest.link, Function.update_self] at hab
      injection hab with h; subst h; exact ⟨hx, hy⟩
    · simp only [SignForest.link, Function.update_of_ne hax] at hab
      exact hF.ref_lt a b hab
  refine ⟨href_lt, fun b hb => ?_⟩
  obtain ⟨rb, hrb_lt, hreach⟩ := hF.reaches b hb
  by_cases hrbx : rb = x
  · subst hrbx
    exact ⟨r, hr_lt,
      SignForest.reachesRootTo_bound href_lt hb
        (SignForest.reachesRootTo_link_eq hnone hrx hreach hy_reach)⟩
  · exact ⟨rb, hrb_lt, SignForest.reachesRootTo_link_ne hnone hrbx hreach⟩

/-- If `ForestInv G F`, then `F.Eval (G.m + 1)` respects every link in `F`. -/
theorem ForestInv.eval_respects {F : SignForest} (hF : ForestInv G F) :
    F.Respects (F.Eval (G.m + 1)) := by
  intro b r hbr
  have hb_lt : b < G.m := (hF.ref_lt b r hbr).1
  obtain ⟨rt, _, hreach⟩ := hF.reaches b hb_lt
  simp only [SignForest.ReachesRootTo, hbr] at hreach
  simp only [SignForest.Eval, hbr]
  congr 1
  exact SignForest.eval_eq_of_reachesRootTo hreach (Nat.le_succ G.m)

/-! ## 2. Conflict pairs, return heights, sorted lists, and `ref`-chains -/

/-- A mathematical conflict pair `(L, R)`: two lists of back edges constrained to opposite sides.
Within each list, edges are stored from lowest return height (`head?`) to highest (`getLast?`). -/
structure MPair where
  L : List ℕ
  R : List ℕ
  deriving DecidableEq

/-- Swap the two sides of a conflict pair. -/
def MPair.swap (P : MPair) : MPair := ⟨P.R, P.L⟩

/-- Return height of a back edge `b` in `D`. -/
def retH (D : DfsForest G) (b : ℕ) : ℕ :=
  D.height (D.edgeDst b)

/-- A list of back edges is sorted in non-decreasing order of return height. -/
def SortedByH (D : DfsForest G) (l : List ℕ) : Prop :=
  l.Pairwise fun a b => retH D a ≤ retH D b

/-- `IsChainTail F prev rest`: each element of `rest` links with `flip = false` to its
predecessor starting from `prev`. -/
def IsChainTail (F : SignForest) : ℕ → List ℕ → Prop
  | _, [] => True
  | prev, y :: rest => F.ref y = some prev ∧ F.flip y = false ∧ IsChainTail F y rest

/-- `IsChain F l`: `l` is either empty, or `[x₀, …, x_k]` where `F.ref x₀ = none` and each
`x_{i+1}` links to `x_i` with `flip = false`. -/
def IsChain (F : SignForest) : List ℕ → Prop
  | [] => True
  | x :: rest => F.ref x = none ∧ IsChainTail F x rest

theorem isChainTail_mono_link {F : SignForest} {b r : ℕ} {fl : Bool} :
    ∀ {prev l}, b ∉ l → IsChainTail F prev l → IsChainTail (F.link b r fl) prev l
  | _, [], _, _ => trivial
  | prev, y :: rest, hnot, ⟨href, hfl, htail⟩ => by
    have hne : y ≠ b := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : b ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
    refine ⟨?_, ?_, isChainTail_mono_link hnot' htail⟩
    · simp [SignForest.link, hne, href]
    · simp [SignForest.link, hne, hfl]

theorem isChain_mono_link {F : SignForest} {b r : ℕ} {fl : Bool} {l : List ℕ}
    (hnot : b ∉ l) (hc : IsChain F l) : IsChain (F.link b r fl) l := by
  cases l with
  | nil => trivial
  | cons x rest =>
    have hne : x ≠ b := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : b ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
    exact ⟨by simp [SignForest.link, hne, hc.1], isChainTail_mono_link hnot' hc.2⟩

theorem isChainTail_of_agree {F F' : SignForest} :
    ∀ {prev l}, (∀ x ∈ l, F'.ref x = F.ref x ∧ F'.flip x = F.flip x) →
      IsChainTail F prev l → IsChainTail F' prev l
  | _, [], _, _ => trivial
  | prev, y :: rest, hag, ⟨href, hfl, htail⟩ => by
    have ⟨h1, h2⟩ := hag y (List.mem_cons_self ..)
    exact ⟨h1.trans href, h2.trans hfl,
      isChainTail_of_agree (fun x hx => hag x (List.mem_cons_of_mem _ hx)) htail⟩

theorem isChain_of_agree {F F' : SignForest} {l : List ℕ}
    (hag : ∀ x ∈ l, F'.ref x = F.ref x ∧ F'.flip x = F.flip x)
    (hc : IsChain F l) : IsChain F' l := by
  cases l with
  | nil => trivial
  | cons x rest =>
    exact ⟨(hag x (List.mem_cons_self ..)).1.trans hc.1,
      isChainTail_of_agree (fun z hz => hag z (List.mem_cons_of_mem _ hz)) hc.2⟩

theorem isChainTail_respects_eq {F : SignForest} {side : ℕ → Bool}
    (hresp : F.Respects side) :
    ∀ {prev l}, IsChainTail F prev l → ∀ x ∈ l, side x = side prev
  | _, [], _, _, h => nomatch h
  | prev, y :: rest, ⟨href, hfl, htail⟩, x, hx => by
    have hy : side y = side prev := by
      have := hresp y prev href
      simpa [hfl] using this
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hy
    · exact (isChainTail_respects_eq hresp htail x hx').trans hy

theorem isChain_respects_eq {F : SignForest} {side : ℕ → Bool}
    (hresp : F.Respects side) {l : List ℕ} (hc : IsChain F l) :
    ∀ a ∈ l, ∀ b ∈ l, side a = side b := by
  cases l with
  | nil => intro _ ha; exact nomatch ha
  | cons x rest =>
    intro a ha b hb
    have h1 : side a = side x := by
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · exact isChainTail_respects_eq hresp hc.2 a ha'
    have h2 : side b = side x := by
      rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact isChainTail_respects_eq hresp hc.2 b hb'
    exact h1.trans h2.symm

theorem isChainTail_reaches {F : SignForest} {r : ℕ} :
    ∀ {prev l k}, F.ReachesRootTo r k prev → IsChainTail F prev l →
      ∀ x ∈ l, F.ReachesRootTo r (k + l.length) x
  | _, [], _, _, _, _, hx => nomatch hx
  | prev, y :: rest, k, hprev, ⟨href, _, htail⟩, x, hx => by
    have hy : F.ReachesRootTo r (k + 1) y := by
      simp only [SignForest.ReachesRootTo, href]; exact hprev
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact SignForest.reachesRootTo_mono hy (by simp)
    · have := isChainTail_reaches hy htail x hx'
      exact SignForest.reachesRootTo_mono this (by simp; wr_omega)

theorem isChain_reaches_head {F : SignForest} {x : ℕ} {rest : List ℕ}
    (hc : IsChain F (x :: rest)) :
    ∀ y ∈ x :: rest, F.ReachesRootTo x (rest.length + 1) y := by
  have hx : F.ReachesRootTo x 1 x := SignForest.reachesRootTo_of_none (by wr_omega) hc.1
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact SignForest.reachesRootTo_mono hx (by wr_omega)
  · have := isChainTail_reaches hx hc.2 y hy'
    exact SignForest.reachesRootTo_mono this (by wr_omega)

theorem isChainTail_append {F : SignForest} {l₁ l₂ : List ℕ} {prev : ℕ} :
    ∀ {h : l₁ ≠ []}, IsChainTail F prev l₁ →
      IsChainTail F (l₁.getLast h) l₂ → IsChainTail F prev (l₁ ++ l₂) := by
  induction l₁ generalizing prev with
  | nil => intro h; exact absurd rfl h
  | cons a as ih =>
    intro h ⟨href, hfl, htail⟩ h2
    cases as with
    | nil =>
      simp only [List.getLast_singleton] at h2
      exact ⟨href, hfl, h2⟩
    | cons b bs =>
      refine ⟨href, hfl, ih (h := List.cons_ne_nil b bs) htail ?_⟩
      simpa using h2

/-- Link interval `l_hi` onto `l_lo` (`l_hi.head → l_lo.getLast` with `flip = false`),
returning `(F', l_lo ++ l_hi)`. -/
def linkIntervals (F : SignForest) (l_lo l_hi : List ℕ) : SignForest × List ℕ :=
  match l_lo.getLast?, l_hi with
  | some lo_hi, hi_lo :: _ => (F.link hi_lo lo_hi false, l_lo ++ l_hi)
  | _, _ => (F, l_lo ++ l_hi)

theorem linkIntervals_snd (F : SignForest) (l_lo l_hi : List ℕ) :
    (linkIntervals F l_lo l_hi).2 = l_lo ++ l_hi := by
  unfold linkIntervals
  cases l_lo.getLast? <;> cases l_hi <;> rfl

theorem linkIntervals_extends {F : SignForest} {l_lo l_hi : List ℕ}
    (hc2 : IsChain F l_hi) :
    F.Extends (linkIntervals F l_lo l_hi).1 := by
  unfold linkIntervals
  cases l_lo.getLast? with
  | none => exact SignForest.extends_refl F
  | some lo_hi =>
    cases l_hi with
    | nil => exact SignForest.extends_refl F
    | cons hi_lo rest => exact SignForest.extends_link hc2.1

theorem linkIntervals_unchanged {F : SignForest} {l_lo l_hi : List ℕ} {x : ℕ}
    (hx : x ∉ l_hi) :
    (linkIntervals F l_lo l_hi).1.ref x = F.ref x ∧
    (linkIntervals F l_lo l_hi).1.flip x = F.flip x := by
  unfold linkIntervals
  cases l_lo.getLast? with
  | none => exact ⟨rfl, rfl⟩
  | some lo_hi =>
    cases l_hi with
    | nil => exact ⟨rfl, rfl⟩
    | cons hi_lo rest =>
      have hne : x ≠ hi_lo := fun h => hx (h ▸ List.mem_cons_self ..)
      simp [SignForest.link, hne]

theorem linkIntervals_isChain {F : SignForest} {l_lo l_hi : List ℕ}
    (hc1 : IsChain F l_lo) (hc2 : IsChain F l_hi)
    (hnd2 : l_hi.Nodup) (hdisj : ∀ x ∈ l_lo, x ∉ l_hi) :
    IsChain (linkIntervals F l_lo l_hi).1 (l_lo ++ l_hi) := by
  unfold linkIntervals
  cases hlast : l_lo.getLast? with
  | none =>
    have hnil : l_lo = [] := List.getLast?_eq_none_iff.mp hlast
    subst hnil; simpa using hc2
  | some lo_hi =>
    cases l_hi with
    | nil => simpa using hc1
    | cons hi_lo rest =>
      have hne_lo : l_lo ≠ [] := fun h => by simp [h] at hlast
      have hlast_eq : l_lo.getLast hne_lo = lo_hi := by
        rw [List.getLast?_eq_some_getLast hne_lo] at hlast
        injection hlast
      have hnot_lo : hi_lo ∉ l_lo := fun hm => hdisj hi_lo hm (List.mem_cons_self ..)
      have hnot_rest : hi_lo ∉ rest := (List.nodup_cons.mp hnd2).1
      cases l_lo with
      | nil => exact absurd rfl hne_lo
      | cons a as =>
        have hne_a : a ≠ hi_lo := fun h => hnot_lo (h ▸ List.mem_cons_self ..)
        have hnot_as : hi_lo ∉ as := fun h => hnot_lo (List.mem_cons_of_mem _ h)
        simp only [List.cons_append]
        refine ⟨by simp [SignForest.link, hne_a, hc1.1], ?_⟩
        have htail_as : IsChainTail (F.link hi_lo lo_hi false) a as :=
          isChainTail_mono_link hnot_as hc1.2
        have htail_hi : IsChainTail (F.link hi_lo lo_hi false) lo_hi (hi_lo :: rest) :=
          ⟨by simp [SignForest.link], by simp [SignForest.link],
            isChainTail_mono_link hnot_rest hc2.2⟩
        cases as with
        | nil =>
          simp only [List.getLast_singleton] at hlast_eq
          subst hlast_eq
          exact htail_hi
        | cons b bs =>
          have hlast_bs : (b :: bs).getLast (List.cons_ne_nil b bs) = lo_hi := by
            simpa using hlast_eq
          exact isChainTail_append (h := List.cons_ne_nil b bs) htail_as (hlast_bs ▸ htail_hi)

theorem linkIntervals_forestInv {F : SignForest} (hF : ForestInv G F)
    {l_lo l_hi : List ℕ}
    (hc1 : IsChain F l_lo) (hc2 : IsChain F l_hi)
    (hlt1 : ∀ x ∈ l_lo, x < G.m) (hlt2 : ∀ x ∈ l_hi, x < G.m)
    (hdisj : ∀ x ∈ l_lo, x ∉ l_hi) :
    ForestInv G (linkIntervals F l_lo l_hi).1 := by
  unfold linkIntervals
  cases hlast : l_lo.getLast? with
  | none => exact hF
  | some lo_hi =>
    cases l_hi with
    | nil => exact hF
    | cons hi_lo rest =>
      cases l_lo with
      | nil => simp at hlast
      | cons a as =>
        have hlo_mem : lo_hi ∈ a :: as := List.mem_of_getLast? hlast
        have hne_a : a ≠ hi_lo := fun h => hdisj a (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
        exact hF.link (hlt2 hi_lo (List.mem_cons_self ..)) (hlt1 lo_hi hlo_mem) hc2.1
          (hlt1 a (List.mem_cons_self ..)) hne_a (isChain_reaches_head hc1 lo_hi hlo_mem)

/-- Filtering a `SortedByH` list by `retH < h` returns a prefix of the list. -/
theorem filter_lt_prefix_of_sorted {D : DfsForest G} {h : ℕ} :
    ∀ {l : List ℕ}, SortedByH D l →
      (l.filter fun b => decide (retH D b < h)) <+: l
  | [], _ => List.prefix_refl []
  | a :: as, hsort => by
    obtain ⟨ha, htail⟩ := List.pairwise_cons.mp hsort
    simp only [List.filter_cons]
    by_cases hlt : retH D a < h
    · simp only [decide_eq_true hlt]
      exact List.cons_prefix_cons.mpr ⟨rfl, filter_lt_prefix_of_sorted htail⟩
    · simp only [decide_eq_false hlt]
      have hnil : as.filter (fun b => decide (retH D b < h)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have hle := ha b hb
        simp only [decide_eq_true_eq]; wr_omega
      rw [hnil]
      exact List.nil_prefix

theorem isChainTail_of_prefix {F : SignForest} :
    ∀ {prev l₁ l₂}, l₁ <+: l₂ → IsChainTail F prev l₂ → IsChainTail F prev l₁
  | _, [], _, _, _ => trivial
  | _, _ :: _, [], hp, _ => nomatch hp
  | prev, a :: as, b :: bs, hp, ⟨href, hfl, htail⟩ => by
    obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
    exact ⟨href, hfl, isChainTail_of_prefix hp' htail⟩

theorem isChain_of_prefix {F : SignForest} {l₁ l₂ : List ℕ}
    (hp : l₁ <+: l₂) (hc : IsChain F l₂) : IsChain F l₁ := by
  cases l₁ with
  | nil => trivial
  | cons a as =>
    cases l₂ with
    | nil => exact nomatch hp
    | cons b bs =>
      obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
      exact ⟨hc.1, isChainTail_of_prefix hp' hc.2⟩

theorem sortedByH_append {D : DfsForest G} {l₁ l₂ : List ℕ}
    (h1 : SortedByH D l₁) (h2 : SortedByH D l₂)
    (hcross : ∀ a ∈ l₁, ∀ b ∈ l₂, retH D a ≤ retH D b) :
    SortedByH D (l₁ ++ l₂) :=
  List.pairwise_append.mpr ⟨h1, h2, hcross⟩

/-! ### Satisfaction and stack predicates -/

/-- A 2-coloring `side` satisfies conflict pair `P = (L, R)`. -/
def MPair.Sat (P : MPair) (side : ℕ → Bool) : Prop :=
  (∀ a ∈ P.L, ∀ b ∈ P.L, side a = side b) ∧
  (∀ a ∈ P.R, ∀ b ∈ P.R, side a = side b) ∧
  (∀ a ∈ P.L, ∀ b ∈ P.R, side a ≠ side b)

/-- A 2-coloring `side` satisfies stack `S` iff it satisfies every pair in `S`. -/
def StackSat (S : List MPair) (side : ℕ → Bool) : Prop :=
  ∀ P ∈ S, P.Sat side

theorem MPair.sat_swap {P : MPair} {side : ℕ → Bool} :
    P.swap.Sat side ↔ P.Sat side := by
  simp only [MPair.Sat, MPair.swap]
  constructor <;> rintro ⟨h1, h2, h3⟩
  · exact ⟨h2, h1, fun a ha b hb h => h3 b hb a ha h.symm⟩
  · exact ⟨h2, h1, fun a ha b hb h => h3 b hb a ha h.symm⟩

/-- All back edges appearing in conflict pair `P`. -/
def MPair.edges (P : MPair) : List ℕ := P.L ++ P.R

theorem MPair.mem_edges {P : MPair} {b : ℕ} : b ∈ P.edges ↔ b ∈ P.L ∨ b ∈ P.R :=
  List.mem_append

/-- All back edges appearing anywhere in stack `S`. -/
def stackEdges (S : List MPair) : List ℕ :=
  S.flatMap MPair.edges

theorem mem_stackEdges {S : List MPair} {b : ℕ} :
    b ∈ stackEdges S ↔ ∃ P ∈ S, b ∈ P.edges :=
  List.mem_flatMap

/-- Stack ordering invariant: higher pairs on `S` (earlier in the top-first list `S`) have return
heights greater than or equal to lower pairs on `S`. -/
def StackOrdered (D : DfsForest G) (S : List MPair) : Prop :=
  S.Pairwise fun P₁ P₂ => ∀ a ∈ P₁.edges, ∀ b ∈ P₂.edges, retH D b ≤ retH D a

/-- Whether an interval `l` has any edge with return height strictly above `h`. -/
def intervalHasAbove (D : DfsForest G) (l : List ℕ) (h : ℕ) : Bool :=
  l.any fun b => decide (h < retH D b)

theorem intervalHasAbove_iff {D : DfsForest G} {l : List ℕ} {h : ℕ} :
    intervalHasAbove D l h = true ↔ ∃ b ∈ l, h < retH D b := by
  simp [intervalHasAbove]

/-- For a sorted list `l`, `intervalHasAbove D l h` is decided in `O(1)` by its last element. -/
theorem intervalHasAbove_iff_getLast {D : DfsForest G} {l : List ℕ} (hs : SortedByH D l) (h : ℕ) :
    intervalHasAbove D l h = true ↔
      match l.getLast? with | none => False | some hi => h < retH D hi := by
  rw [intervalHasAbove_iff]
  cases hlast : l.getLast? with
  | none =>
    have hnil : l = [] := List.getLast?_eq_none_iff.mp hlast
    subst hnil; simp
  | some hi =>
    have hi_mem : hi ∈ l := List.mem_of_getLast? hlast
    constructor
    · rintro ⟨b, hb, hlt⟩
      -- Every element of a sorted list has `retH ≤ retH (getLast)`.
      have hle : retH D b ≤ retH D hi := by
        have hne : l ≠ [] := fun h0 => by simp [h0] at hlast
        have hlast_eq : l.getLast hne = hi := by
          rw [List.getLast?_eq_some_getLast hne] at hlast; injection hlast
        rw [← hlast_eq]
        clear hlast hlast_eq hi_mem hlt
        induction l with
        | nil => exact absurd rfl hne
        | cons a as ih =>
          cases as with
          | nil =>
            simp only [List.mem_singleton] at hb; subst hb; exact le_rfl
          | cons c cs =>
            obtain ⟨ha, htail⟩ := List.pairwise_cons.mp hs
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact ha _ (List.getLast_mem (List.cons_ne_nil c cs))
            · exact ih htail hb' (List.cons_ne_nil c cs)
      wr_omega
    · intro hlt; exact ⟨hi, hi_mem, hlt⟩

/-- Whether `P` has any edge with return height strictly above `h`. -/
def MPair.hasAbove (D : DfsForest G) (P : MPair) (h : ℕ) : Bool :=
  intervalHasAbove D P.L h || intervalHasAbove D P.R h

theorem MPair.hasAbove_iff {D : DfsForest G} {P : MPair} {h : ℕ} :
    P.hasAbove D h = true ↔ ∃ b ∈ P.edges, h < retH D b := by
  simp only [MPair.hasAbove, Bool.or_eq_true, intervalHasAbove_iff, MPair.mem_edges]
  constructor
  · rintro (⟨b, hb, hlt⟩ | ⟨b, hb, hlt⟩)
    · exact ⟨b, Or.inl hb, hlt⟩
    · exact ⟨b, Or.inr hb, hlt⟩
  · rintro ⟨b, hb | hb, hlt⟩
    · exact Or.inl ⟨b, hb, hlt⟩
    · exact Or.inr ⟨b, hb, hlt⟩

/-- Whether `P` has any edge with return height at least `h`. -/
def MPair.hasAtLeast (D : DfsForest G) (P : MPair) (h : ℕ) : Bool :=
  (P.L.any fun b => decide (h ≤ retH D b)) || (P.R.any fun b => decide (h ≤ retH D b))

theorem MPair.hasAtLeast_iff {D : DfsForest G} {P : MPair} {h : ℕ} :
    P.hasAtLeast D h = true ↔ ∃ b ∈ P.edges, h ≤ retH D b := by
  simp only [MPair.hasAtLeast, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, MPair.mem_edges]
  constructor
  · rintro (⟨b, hb, hle⟩ | ⟨b, hb, hle⟩)
    · exact ⟨b, Or.inl hb, hle⟩
    · exact ⟨b, Or.inr hb, hle⟩
  · rintro ⟨b, hb | hb, hle⟩
    · exact Or.inl ⟨b, hb, hle⟩
    · exact Or.inr ⟨b, hb, hle⟩

/-! ## 3. Brandes' stack operations and pure solver -/

/-- Step 1 of merging child stack `Se` (for sibling `e` after `e₁` with `lowpt1 = D.lowpt e₁` and
bottom representative `lowptRep` from `Sprev`): collapse all pairs of `Se` above `lowpt1` into a
single chain `rAcc`, linking any singleton at `lowpt1` to `lowptRep` with `flip = false`.
Fails (`none`) iff some pair in `Se` has BOTH `L` and `R` nonempty. -/
def collapseChild (D : DfsForest G) (lowpt1 : ℕ) (lowptRep : Option ℕ) :
    SignForest → List MPair → List ℕ → Option (SignForest × List ℕ)
  | F, [], rAcc => some (F, rAcc)
  | F, Q :: rest, rAcc =>
    if !Q.L.isEmpty && !Q.R.isEmpty then
      none
    else
      let es := Q.L ++ Q.R
      if intervalHasAbove D es lowpt1 then
        let (F', rAcc') := linkIntervals F es rAcc
        collapseChild D lowpt1 lowptRep F' rest rAcc'
      else
        let F' := match es with
          | b :: _ => lowptRep.elim F (fun r => F.link b r false)
          | [] => F
        collapseChild D lowpt1 lowptRep F' rest rAcc

/-- Step 2 of merging: pop every pair `Q` on `Sprev` with `Q.hasAbove D lowptE`, orienting its
above-`lowptE` side to `L`, and merge into `P` via `linkIntervals`. Fails (`none`) iff some
popped `Q` has edges strictly above `lowptE` on BOTH `L` and `R`. -/
def mergeOntoStack (D : DfsForest G) (lowptE : ℕ) :
    SignForest → List MPair → MPair → Option (SignForest × List MPair)
  | F, [], P =>
    if P.L.isEmpty && P.R.isEmpty then some (F, []) else some (F, [P])
  | F, Q :: rest, P =>
    if !Q.hasAbove D lowptE then
      if P.L.isEmpty && P.R.isEmpty then some (F, Q :: rest)
      else some (F, P :: Q :: rest)
    else
      let Q' := if intervalHasAbove D Q.R lowptE then Q.swap else Q
      if intervalHasAbove D Q'.R lowptE then
        none
      else
        let (F₁, L') := linkIntervals F Q'.L P.L
        let (F₂, R') := linkIntervals F₁ Q'.R P.R
        mergeOntoStack D lowptE F₂ rest ⟨L', R'⟩

/-- Merge sibling stack `Se` (for edge `e` with `lowptE = D.lowpt e`) onto `Sprev` (for earlier
siblings whose minimum lowpoint is `lowpt1`). -/
def mergeSibling (D : DfsForest G) (lowpt1 lowptE : ℕ) (F : SignForest)
    (Sprev Se : List MPair) : Option (SignForest × List MPair) :=
  let lowptRep := Sprev.getLast?.bind fun Q => Q.edges.head?
  match collapseChild D lowpt1 lowptRep F Se [] with
  | none => none
  | some (F₁, rAcc) => mergeOntoStack D lowptE F₁ Sprev ⟨[], rAcc⟩

/-- Trim a single pair `P` at height `h`, dropping all edges with `retH ≥ h` and recording an
opposite link (`flip = true`) in `F` whenever one (or both) nonempty side becomes empty. -/
def trimPair (D : DfsForest G) (h : ℕ) (F : SignForest) (P : MPair) :
    SignForest × Option MPair :=
  let L' := P.L.filter fun b => decide (retH D b < h)
  let R' := P.R.filter fun b => decide (retH D b < h)
  match L', R' with
  | [], [] =>
    let F' := match P.L, P.R with
      | a :: _, b :: _ => F.link a b true
      | _, _ => F
    (F', none)
  | [], r :: _ =>
    let F' := match P.L with
      | a :: _ => F.link a r true
      | [] => F
    (F', some ⟨[], R'⟩)
  | l :: _, [] =>
    let F' := match P.R with
      | b :: _ => F.link b l true
      | [] => F
    (F', some ⟨L', []⟩)
  | _, _ => (F, some ⟨L', R'⟩)

/-- Trim all back edges with `retH D b ≥ h` from the top of stack `S`, recording opposite links
for every dropped side in `F`. -/
def trimStack (D : DfsForest G) (h : ℕ) : SignForest → List MPair → SignForest × List MPair
  | F, [] => (F, [])
  | F, P :: rest =>
    if !P.hasAtLeast D h then
      (F, P :: rest)
    else
      match trimPair D h F P with
      | (F', none) => trimStack D h F' rest
      | (F', some P') => (F', P' :: rest)

/-- Valid outgoing-edge table sorted by `D.nestingDepth`. -/
structure OutSorted (G : Graph) (D : DfsForest G) (out : ℕ → List ℕ) : Prop where
  nodup : ∀ u < G.n, (out u).Nodup
  mem_iff : ∀ u < G.n, ∀ e, e ∈ out u ↔ e < G.m ∧ D.edgeSrc e = u
  sorted : ∀ u < G.n, (out u).Pairwise fun e₁ e₂ => D.nestingDepth e₁ ≤ D.nestingDepth e₂

/-- Merge a list of outgoing edges `es` of a vertex into `(F', S')`, threading `F`. -/
noncomputable def mergeOutList (D : DfsForest G) (solveE : SignForest → ℕ → Option (SignForest × List MPair))
    (F : SignForest) : List ℕ → Option (SignForest × List MPair)
  | [] => some (F, [])
  | e₁ :: rest =>
    match solveE F e₁ with
    | none => none
    | some (F₁, S₁) =>
      rest.foldlM (fun (Fcur, Scur) e =>
        match solveE Fcur e with
        | none => none
        | some (Fe, Se) => mergeSibling D (D.lowpt e₁) (D.lowpt e) Fe Scur Se) (F₁, S₁)

/-- Solve the LR constraints in the subtree of edge `e` with recursion fuel `d`. -/
noncomputable def solveEdge (D : DfsForest G) (out : ℕ → List ℕ) (F : SignForest) :
    ℕ → ℕ → Option (SignForest × List MPair)
  | 0, _ => none
  | d + 1, e =>
    if D.isTree e then
      match mergeOutList D (fun F' e' => solveEdge D out F' d e') F (out (D.edgeDst e)) with
      | none => none
      | some (F₁, S₁) => some (trimStack D (D.height (D.edgeSrc e)) F₁ S₁)
    else
      some (F, [⟨[], [e]⟩])

/-- Solve the LR constraints at a DFS root `r`, trimming the stack at height `0` to empty it. -/
noncomputable def solveVertex (D : DfsForest G) (out : ℕ → List ℕ) (F : SignForest) (r : ℕ) :
    Option SignForest :=
  match mergeOutList D (fun F' e' => solveEdge D out F' (G.n + 1) e') F (out r) with
  | none => none
  | some (F₁, S₁) => some (trimStack D 0 F₁ S₁).1

/-- Solve the LR constraints across all DFS trees (every root `v < G.n` with `parentEdge v = none`),
returning the complete signed reference forest `F` on success. -/
noncomputable def solveAll (D : DfsForest G) (out : ℕ → List ℕ) : Option SignForest :=
  (List.range G.n).foldlM (fun F v =>
    match D.parentEdge v with
    | none => solveVertex D out F v
    | some _ => some F) SignForest.empty

/-! ## 4. Subtree back-edge sets and local LR predicates -/

/-- Back edges belonging to edge `e`'s subtree: either `b = e` (when `e` is a back edge) or a back
edge `b` whose source is a descendant of `D.edgeDst e` (when `e` is a tree edge). -/
def subEdges (D : DfsForest G) (e : ℕ) (b : ℕ) : Prop :=
  b < G.m ∧ D.isTree b = false ∧
    (b = e ∨ (D.isTree e = true ∧ D.Anc (D.edgeDst e) (D.edgeSrc b)))

theorem mem_returnEdges_subEdges (hG : G.IsSimple) {D : DfsForest G} {e b : ℕ}
    (hb : b ∈ D.returnEdges e) : subEdges D e b := by
  have ⟨he, hb_lt, hb_back, _, _⟩ := D.mem_returnEdges_props hG hb
  simp only [DfsForest.returnEdges, he, ↓reduceIte] at hb
  split_ifs at hb with ht
  · simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨hb_lt, hb_back, Or.inr ⟨ht, hb.2.2.1⟩⟩
  · simp only [Finset.mem_singleton] at hb
    exact ⟨hb_lt, hb_back, Or.inl hb⟩

theorem subEdges_mono_tree {D : DfsForest G} {e e' b : ℕ}
    (he' : e' < G.m) (ht : D.isTree e = true) (hsrc : D.edgeSrc e' = D.edgeDst e)
    (hb : subEdges D e' b) : subEdges D e b := by
  obtain ⟨hb_lt, hb_back, rfl | ⟨ht', hanc'⟩⟩ := hb
  · exact ⟨hb_lt, hb_back, Or.inr ⟨ht, hsrc ▸ Relation.ReflTransGen.refl⟩⟩
  · have hstep : IsParent D.parentEdge D.edgeSrc (D.edgeDst e) (D.edgeDst e') :=
      ⟨e', D.tree_parent e' he' ht', hsrc⟩
    exact ⟨hb_lt, hb_back, Or.inr ⟨ht, Relation.ReflTransGen.head hstep hanc'⟩⟩

theorem subEdges_disjoint (hG : G.IsSimple) {D : DfsForest G} {e₁ e₂ b : ℕ}
    (he₁ : e₁ < G.m) (he₂ : e₂ < G.m) (hsrc : D.edgeSrc e₁ = D.edgeSrc e₂) (hne : e₁ ≠ e₂)
    (h1 : subEdges D e₁ b) (h2 : subEdges D e₂ b) : False := by
  obtain ⟨hb_lt, _, rfl | ⟨ht1, hanc1⟩⟩ := h1
  · obtain ⟨_, _, heq | ⟨ht2, hanc2⟩⟩ := h2
    · exact hne heq
    · have hlt := (D.anc_lt_and_height hG (D.edge_lt hG he₁).1 hanc2).2
      have hh2 := D.tree_height_succ hG he₂ ht2
      rw [hsrc] at hlt; wr_omega
  · obtain ⟨_, _, rfl | ⟨ht2, hanc2⟩⟩ := h2
    · have hlt := (D.anc_lt_and_height hG (D.edge_lt hG he₂).1 hanc1).2
      have hh1 := D.tree_height_succ hG he₁ ht1
      rw [← hsrc] at hlt; wr_omega
    · have hsb : D.edgeSrc b < G.n := (D.edge_lt hG hb_lt).1
      have htot := D.anc_total_of_common_desc hG hsb hanc1 hanc2
      have hh1 := D.tree_height_succ hG he₁ ht1
      have hh2 := D.tree_height_succ hG he₂ ht2
      rw [hsrc] at hh1
      have hdst : D.edgeDst e₁ = D.edgeDst e₂ := by
        rcases htot with h12 | h21
        · rcases Relation.ReflTransGen.cases_tail h12 with heq | ⟨z, h12', hstep⟩
          · exact heq.symm
          · have hlt2 := D.parent_height hG (D.edge_lt hG he₂).2.1 hstep
            obtain ⟨e', hpe', hsrc'⟩ := hstep
            have hz_lt : z < G.n := by
              have hs := D.parentEdge_spec _ (D.edge_lt hG he₂).2.1
              rw [hpe'] at hs; rw [← hsrc']; exact (D.edge_lt hG hs.1).1
            have hlt3 := (D.anc_lt_and_height hG hz_lt h12').2
            wr_omega
        · rcases Relation.ReflTransGen.cases_tail h21 with heq | ⟨z, h21', hstep⟩
          · exact heq
          · have hlt2 := D.parent_height hG (D.edge_lt hG he₁).2.1 hstep
            obtain ⟨e', hpe', hsrc'⟩ := hstep
            have hz_lt : z < G.n := by
              have hs := D.parentEdge_spec _ (D.edge_lt hG he₁).2.1
              rw [hpe'] at hs; rw [← hsrc']; exact (D.edge_lt hG hs.1).1
            have hlt3 := (D.anc_lt_and_height hG hz_lt h21').2
            wr_omega
      have hp1 := D.tree_parent e₁ he₁ ht1
      have hp2 := D.tree_parent e₂ he₂ ht2
      rw [hdst, hp2] at hp1
      injection hp1 with h
      exact hne h.symm

/-- Fork constraints at vertex `v` restricted to outgoing edges in `es`. -/
def ForkSat (D : DfsForest G) (es : List ℕ) (side : ℕ → Bool) : Prop :=
  (∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ →
    ∀ b₁ ∈ D.returnEdges e₁, ∀ b₂ ∈ D.returnEdges e₁,
      D.lowpt e₂ < retH D b₁ → D.lowpt e₂ < retH D b₂ → side b₁ = side b₂) ∧
  (∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ →
    ∀ b₁ ∈ D.returnEdges e₁, ∀ b₂ ∈ D.returnEdges e₂,
      D.lowpt e₂ < retH D b₁ → D.lowpt e₁ < retH D b₂ → side b₁ ≠ side b₂)

/-- Internal constraints strictly inside edge `e`'s subtree: every descendant vertex `w` of
`edgeDst e` (when `e` is a tree edge) satisfies `ForkSat D (out w) side`. -/
def SubtreeSat (D : DfsForest G) (out : ℕ → List ℕ) (e : ℕ) (side : ℕ → Bool) : Prop :=
  D.isTree e = true → ∀ w < G.n, D.Anc (D.edgeDst e) w → ForkSat D (out w) side

/-- Combined constraints for a list `es` of outgoing edges: fork constraints among `es`
and subtree constraints inside each `e ∈ es`. -/
def PrefixSat (D : DfsForest G) (out : ℕ → List ℕ) (es : List ℕ) (side : ℕ → Bool) : Prop :=
  ForkSat D es side ∧ ∀ e ∈ es, SubtreeSat D out e side

theorem isLRPartition_iff_forall_forkSat {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool} :
    D.IsLRPartition side ↔ ∀ v < G.n, ForkSat D (out v) side := by
  constructor
  · intro hLR v hv
    refine ⟨fun e₁ he₁ e₂ he₂ hne b₁ hb₁ b₂ hb₂ h1 h2 => ?_,
      fun e₁ he₁ e₂ he₂ hne b₁ hb₁ b₂ hb₂ h1 h2 => ?_⟩
    · obtain ⟨h1m, h1s⟩ := (hout.mem_iff v hv e₁).mp he₁
      obtain ⟨h2m, h2s⟩ := (hout.mem_iff v hv e₂).mp he₂
      exact hLR.1 v hv e₁ h1m e₂ h2m h1s h2s hne b₁ hb₁ b₂ hb₂ h1 h2
    · obtain ⟨h1m, h1s⟩ := (hout.mem_iff v hv e₁).mp he₁
      obtain ⟨h2m, h2s⟩ := (hout.mem_iff v hv e₂).mp he₂
      exact hLR.2 v hv e₁ h1m e₂ h2m h1s h2s hne b₁ hb₁ b₂ hb₂ h1 h2
  · intro hall
    refine ⟨fun v hv e₁ he₁ e₂ he₂ hs₁ hs₂ hne b₁ hb₁ b₂ hb₂ h1 h2 => ?_,
      fun v hv e₁ he₁ e₂ he₂ hs₁ hs₂ hne b₁ hb₁ b₂ hb₂ h1 h2 => ?_⟩
    · exact (hall v hv).1 e₁ ((hout.mem_iff v hv e₁).mpr ⟨he₁, hs₁⟩)
        e₂ ((hout.mem_iff v hv e₂).mpr ⟨he₂, hs₂⟩) hne b₁ hb₁ b₂ hb₂ h1 h2
    · exact (hall v hv).2 e₁ ((hout.mem_iff v hv e₁).mpr ⟨he₁, hs₁⟩)
        e₂ ((hout.mem_iff v hv e₂).mpr ⟨he₂, hs₂⟩) hne b₁ hb₁ b₂ hb₂ h1 h2

theorem subtreeSat_tree_iff (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {e : ℕ} (he : e < G.m) (htree : D.isTree e = true)
    {side : ℕ → Bool} :
    SubtreeSat D out e side ↔ PrefixSat D out (out (D.edgeDst e)) side := by
  have hv_lt : D.edgeDst e < G.n := (D.edge_lt hG he).2.1
  constructor
  · intro hsub
    refine ⟨hsub htree _ hv_lt Relation.ReflTransGen.refl, fun e' he' ht' w hw hanc => ?_⟩
    obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff _ hv_lt e').mp he'
    have hstep : IsParent D.parentEdge D.edgeSrc (D.edgeDst e) (D.edgeDst e') :=
      ⟨e', D.tree_parent e' he'_lt ht', he'_src⟩
    exact hsub htree w hw (Relation.ReflTransGen.head hstep hanc)
  · rintro ⟨hfork, hsub⟩ _ w hw hanc
    by_cases heq : D.edgeDst e = w
    · subst heq; exact hfork
    · obtain ⟨e', he'_lt, ht', hsrc', hanc'⟩ := D.exists_child_anc hG hw hanc heq
      exact hsub e' ((hout.mem_iff _ hv_lt e').mpr ⟨he'_lt, hsrc'⟩) ht' w hw hanc'

theorem prefixSat_singleton_iff {D : DfsForest G} {out : ℕ → List ℕ} {e : ℕ} {side : ℕ → Bool} :
    PrefixSat D out [e] side ↔ SubtreeSat D out e side := by
  constructor
  · exact fun h => h.2 e (List.mem_singleton_self e)
  · intro h
    refine ⟨⟨fun e₁ h1 e₂ h2 hne => ?_, fun e₁ h1 e₂ h2 hne => ?_⟩,
      fun e' h' => (List.mem_singleton.mp h') ▸ h⟩
    · simp only [List.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne
    · simp only [List.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne

theorem prefixSat_mono {D : DfsForest G} {out : ℕ → List ℕ} {es₁ es₂ : List ℕ} {side : ℕ → Bool}
    (hsub : ∀ e ∈ es₁, e ∈ es₂) (h : PrefixSat D out es₂ side) :
    PrefixSat D out es₁ side :=
  ⟨⟨fun e₁ h1 e₂ h2 => h.1.1 e₁ (hsub e₁ h1) e₂ (hsub e₂ h2),
    fun e₁ h1 e₂ h2 => h.1.2 e₁ (hsub e₁ h1) e₂ (hsub e₂ h2)⟩,
   fun e he => h.2 e (hsub e he)⟩

/-- Uniformity of `side` on minimum-lowpoint return edges over a list `es` of outgoing edges:
if `e₁ ∈ es` minimizes `D.lowpt` on `es`, then all return edges of edges in `es` at height
`D.lowpt e₁` receive the same `side`. -/
def LowptUniformAt (D : DfsForest G) (es : List ℕ) (side : ℕ → Bool) : Prop :=
  ∀ e₁ ∈ es, (∀ e ∈ es, D.lowpt e₁ ≤ D.lowpt e) →
    ∀ e_a ∈ es, ∀ e_b ∈ es, ∀ b_a ∈ D.returnEdges e_a, ∀ b_b ∈ D.returnEdges e_b,
      retH D b_a = D.lowpt e₁ → retH D b_b = D.lowpt e₁ → side b_a = side b_b

/-- Global uniformity of `side` on minimum-lowpoint return edges at every vertex `u < G.n`. -/
def LowptUniform (D : DfsForest G) (side : ℕ → Bool) : Prop :=
  ∀ u < G.n, ∀ e₁ < G.m, D.edgeSrc e₁ = u →
    (∀ e < G.m, D.edgeSrc e = u → D.lowpt e₁ ≤ D.lowpt e) →
    ∀ e_a < G.m, ∀ e_b < G.m, D.edgeSrc e_a = u → D.edgeSrc e_b = u →
    ∀ b_a ∈ D.returnEdges e_a, ∀ b_b ∈ D.returnEdges e_b,
      retH D b_a = D.lowpt e₁ → retH D b_b = D.lowpt e₁ → side b_a = side b_b

theorem lowptUniform_iff_forall {D : DfsForest G} {out : ℕ → List ℕ}
    (hout : OutSorted G D out) {side : ℕ → Bool} :
    LowptUniform D side ↔ ∀ u < G.n, LowptUniformAt D (out u) side := by
  constructor
  · intro h u hu e₁ he₁ hmin e_a hea e_b heb b_a hba b_b hbb ha hb
    obtain ⟨h1m, h1s⟩ := (hout.mem_iff u hu e₁).mp he₁
    obtain ⟨ham, has⟩ := (hout.mem_iff u hu e_a).mp hea
    obtain ⟨hbm, hbs⟩ := (hout.mem_iff u hu e_b).mp heb
    exact h u hu e₁ h1m h1s (fun e hem hes => hmin e ((hout.mem_iff u hu e).mpr ⟨hem, hes⟩))
      e_a ham e_b hbm has hbs b_a hba b_b hbb ha hb
  · intro h u hu e₁ h1m h1s hmin e_a ham e_b hbm has hbs b_a hba b_b hbb ha hb
    exact h u hu e₁ ((hout.mem_iff u hu e₁).mpr ⟨h1m, h1s⟩)
      (fun e he => let ⟨hem, hes⟩ := (hout.mem_iff u hu e).mp he; hmin e hem hes)
      e_a ((hout.mem_iff u hu e_a).mpr ⟨ham, has⟩)
      e_b ((hout.mem_iff u hu e_b).mpr ⟨hbm, hbs⟩) b_a hba b_b hbb ha hb

/-! ## 5. Stack invariant and verification of stack operations -/

/-- Full invariant of `(F, S)` for a list `es` of outgoing edges of vertex `u` (sorted by
`D.nestingDepth`, `Nodup`). -/
structure StackInv (D : DfsForest G) (out : ℕ → List ℕ) (es : List ℕ)
    (F : SignForest) (S : List MPair) : Prop where
  forest : ForestInv G F
  ordered : StackOrdered D S
  nonempty : ∀ P ∈ S, P.L ≠ [] ∨ P.R ≠ []
  sorted : ∀ P ∈ S, SortedByH D P.L ∧ SortedByH D P.R
  chains : ∀ P ∈ S, IsChain F P.L ∧ IsChain F P.R
  nodup : (stackEdges S).Nodup
  subset : ∀ b ∈ stackEdges S, ∃ e ∈ es, b ∈ D.returnEdges e
  rep : ∀ e ∈ es, ∀ b ∈ D.returnEdges e,
    ∃ r ∈ stackEdges S, retH D r = retH D b ∧ (∀ side, F.Respects side → side b = side r)
  min_isolated : ∀ e₁ ∈ es, (∀ e ∈ es, D.lowpt e₁ ≤ D.lowpt e) →
    ∀ P ∈ S, (∃ b ∈ P.edges, retH D b ≤ D.lowpt e₁) → P.edges.length ≤ 1
  min_unique : ∀ e₁ ∈ es, (∀ e ∈ es, D.lowpt e₁ ≤ D.lowpt e) →
    ∀ x ∈ stackEdges S, ∀ y ∈ stackEdges S, retH D x ≤ D.lowpt e₁ → retH D y ≤ D.lowpt e₁ → x = y
  unif_below : ∀ side, F.Respects side → ∀ e ∈ es, D.isTree e = true →
    ∀ w < G.n, D.Anc (D.edgeDst e) w → LowptUniformAt D (out w) side
  complete : ∀ side, PrefixSat D out es side → StackSat S side
  sound : ∀ side, F.Respects side → StackSat S side → PrefixSat D out es side

theorem StackInv.lowptUniform_of_respects {D : DfsForest G} {out : ℕ → List ℕ} {es : List ℕ}
    {F : SignForest} {S : List MPair} (hinv : StackInv D out es F S)
    {side : ℕ → Bool} (hresp : F.Respects side) : LowptUniformAt D es side := by
  intro e₁ he₁ hmin e_a hea e_b heb b_a hba b_b hbb ha hb
  obtain ⟨r_a, hra, hrah, hside_a⟩ := hinv.rep e_a hea b_a hba
  obtain ⟨r_b, hrb, hrbh, hside_b⟩ := hinv.rep e_b heb b_b hbb
  have heq := hinv.min_unique e₁ he₁ hmin r_a hra r_b hrb (by wr_omega) (by wr_omega)
  rw [hside_a side hresp, hside_b side hresp, heq]

/-- Helper: every edge in `stackEdges S` is `< G.m` and has `retH ≥ D.lowpt e` for its owning `e`. -/
theorem StackInv.edge_lt (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ} {es : List ℕ}
    {F : SignForest} {S : List MPair} (hinv : StackInv D out es F S)
    {b : ℕ} (hb : b ∈ stackEdges S) : b < G.m := by
  obtain ⟨_, _, hbret⟩ := hinv.subset b hb
  exact (D.mem_returnEdges_props hG hbret).2.1

theorem StackInv.edge_retH_ge (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ} {es : List ℕ}
    {F : SignForest} {S : List MPair} (hinv : StackInv D out es F S)
    {m : ℕ} (hm : ∀ e ∈ es, m ≤ D.lowpt e) {b : ℕ} (hb : b ∈ stackEdges S) :
    m ≤ retH D b := by
  obtain ⟨e, he, hbret⟩ := hinv.subset b hb
  have hle : D.lowpt e ≤ retH D b := (D.mem_returnEdges_props hG hbret).2.2.2.1
  exact le_trans (hm e he) hle

theorem StackInv.edge_subEdges (hG : G.IsSimple) {D : DfsForest G} {out : ℕ → List ℕ}
    {es : List ℕ} {F : SignForest} {S : List MPair} (hinv : StackInv D out es F S)
    {b : ℕ} (hb : b ∈ stackEdges S) :
    ∃ e ∈ es, subEdges D e b := by
  obtain ⟨e, he, hbret⟩ := hinv.subset b hb
  exact ⟨e, he, mem_returnEdges_subEdges hG hbret⟩

/-- `StackInv` transfers to an extended forest `F'` that agrees with `F` on `stackEdges S`. -/
theorem StackInv.transfer_forest {D : DfsForest G} {out : ℕ → List ℕ} {es : List ℕ}
    {F F' : SignForest} {S : List MPair} (hinv : StackInv D out es F S)
    (hF' : ForestInv G F') (hext : F.Extends F')
    (hag : ∀ x ∈ stackEdges S, F'.ref x = F.ref x ∧ F'.flip x = F.flip x) :
    StackInv D out es F' S where
  forest := hF'
  ordered := hinv.ordered
  nonempty := hinv.nonempty
  sorted := hinv.sorted
  chains := fun P hP =>
    ⟨isChain_of_agree (fun x hx => hag x (mem_stackEdges.mpr ⟨P, hP, MPair.mem_edges.mpr (Or.inl hx)⟩))
      (hinv.chains P hP).1,
     isChain_of_agree (fun x hx => hag x (mem_stackEdges.mpr ⟨P, hP, MPair.mem_edges.mpr (Or.inr hx)⟩))
      (hinv.chains P hP).2⟩
  nodup := hinv.nodup
  subset := hinv.subset
  rep := fun e he b hb => by
    obtain ⟨r, hr, hrh, hside⟩ := hinv.rep e he b hb
    exact ⟨r, hr, hrh, fun side hs => hside side (SignForest.respects_of_extends hext hs)⟩
  min_isolated := hinv.min_isolated
  min_unique := hinv.min_unique
  unif_below := fun side hs => hinv.unif_below side (SignForest.respects_of_extends hext hs)
  complete := hinv.complete
  sound := fun side hs hsat => hinv.sound side (SignForest.respects_of_extends hext hs) hsat

/-! ### Helper: `StackOrdered` and `nodup` utilities -/

private theorem nodup_flatMap_cons {P : MPair} {rest : List MPair}
    (h : (stackEdges (P :: rest)).Nodup) :
    P.L.Nodup ∧ P.R.Nodup ∧ (∀ x ∈ P.L, x ∉ P.R) ∧ (stackEdges rest).Nodup ∧
      (∀ x ∈ P.edges, x ∉ stackEdges rest) := by
  simp only [stackEdges, List.flatMap_cons, MPair.edges, List.nodup_append] at h
  refine ⟨h.1.1, h.1.2.1, fun x hx hy => h.1.2.2 x hx x hy rfl, h.2.1, fun x hx hy => ?_⟩
  exact h.2.2 x hx x hy rfl

private theorem stackEdges_swap (P : MPair) :
    ∀ x, x ∈ P.swap.edges ↔ x ∈ P.edges := fun x => by
  simp [MPair.swap, MPair.edges, or_comm]

private theorem mem_stackEdges_tail {P : MPair} {rest : List MPair} {x : ℕ}
    (h : x ∈ stackEdges rest) : x ∈ stackEdges (P :: rest) := by
  simp only [stackEdges, List.flatMap_cons, List.mem_append]
  exact Or.inr h

/-! ### Step 5A: `collapseChild` specification -/

/-- Clean inductive specification of `collapseChild D lowpt1 lowptRep F Se rAcc`. -/
theorem collapseChild_aux {D : DfsForest G} {lowpt1 : ℕ} {lowptRep : Option ℕ} :
    ∀ {F : SignForest} {Se : List MPair} {rAcc : List ℕ},
      ForestInv G F →
      (∀ r, lowptRep = some r → r < G.m ∧ F.ref r = none ∧ r ∉ stackEdges Se ∧ r ∉ rAcc) →
      StackOrdered D Se →
      (∀ Q ∈ Se, Q.L ≠ [] ∨ Q.R ≠ []) →
      (∀ Q ∈ Se, SortedByH D Q.L ∧ SortedByH D Q.R) →
      (∀ Q ∈ Se, IsChain F Q.L ∧ IsChain F Q.R) →
      (stackEdges Se).Nodup →
      (∀ x ∈ stackEdges Se, x < G.m ∧ lowpt1 ≤ retH D x) →
      (∀ Q ∈ Se, (∃ b ∈ Q.edges, retH D b ≤ lowpt1) → Q.edges.length ≤ 1) →
      SortedByH D rAcc →
      IsChain F rAcc →
      rAcc.Nodup →
      (∀ x ∈ rAcc, x < G.m ∧ lowpt1 < retH D x) →
      (∀ x ∈ stackEdges Se, x ∉ rAcc) →
      (∀ x ∈ stackEdges Se, ∀ y ∈ rAcc, retH D x ≤ retH D y) →
      match collapseChild D lowpt1 lowptRep F Se rAcc with
      | none => ∃ Q ∈ Se, Q.L ≠ [] ∧ Q.R ≠ []
      | some (F', rAcc') =>
        ForestInv G F' ∧
        F.Extends F' ∧
        (∀ x, x ∉ stackEdges Se → x ∉ rAcc → F'.ref x = F.ref x ∧ F'.flip x = F.flip x) ∧
        SortedByH D rAcc' ∧
        IsChain F' rAcc' ∧
        rAcc'.Nodup ∧
        (∀ x ∈ rAcc', x < G.m ∧ lowpt1 < retH D x) ∧
        (∀ x, x ∈ rAcc' ↔ x ∈ rAcc ∨ (x ∈ stackEdges Se ∧ lowpt1 < retH D x)) ∧
        (∀ Q ∈ Se, Q.L = [] ∨ Q.R = []) ∧
        (∀ b ∈ stackEdges Se, retH D b ≤ lowpt1 →
          match lowptRep with
          | none => True
          | some r => ∀ side, F'.Respects side → side b = side r) := by
  intro F Se
  induction Se generalizing F with
  | nil =>
    intro rAcc hF _ _ _ _ _ _ _ _ hsR hcR hndR hR _ _
    simp only [collapseChild]
    refine ⟨hF, SignForest.extends_refl F, fun _ _ _ => ⟨trivial, trivial⟩, hsR, hcR, hndR, hR,
      fun x => by simp [stackEdges], fun _ h => False.elim (List.not_mem_nil h),
      fun _ h _ => by simp [stackEdges] at h⟩
  | cons Q rest ih =>
    intro rAcc hF hrep hord hne hsort hch hnd hlt hiso hsR hcR hndR hR hdisj hordR
    simp only [collapseChild]
    by_cases htwo : (!Q.L.isEmpty && !Q.R.isEmpty) = true
    · simp only [htwo, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at htwo
      exact ⟨Q, List.mem_cons_self ..,
        List.ne_nil_of_mem htwo.1.choose_spec, List.ne_nil_of_mem htwo.2.choose_spec⟩
    · have htwo_f : (!Q.L.isEmpty && !Q.R.isEmpty) = false := Bool.eq_false_iff.mpr htwo
      simp only [htwo_f, Bool.false_eq_true, ↓reduceIte]
      have hone : Q.L = [] ∨ Q.R = [] := by
        cases hL : Q.L <;> cases hR' : Q.R
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp [hL, hR'] at htwo
      obtain ⟨hndL, hndR_Q, hdisjLR, hnd_rest, hdisj_Qrest⟩ := nodup_flatMap_cons hnd
      obtain ⟨hordQ, hord_rest⟩ := List.pairwise_cons.mp hord
      have hne_Q := hne Q (List.mem_cons_self ..)
      have hsort_Q := hsort Q (List.mem_cons_self ..)
      have hch_Q := hch Q (List.mem_cons_self ..)
      have hsort_es : SortedByH D (Q.L ++ Q.R) := by
        rcases hone with hL | hR'
        · rw [hL, List.nil_append]; exact hsort_Q.2
        · rw [hR', List.append_nil]; exact hsort_Q.1
      have hch_es : IsChain F (Q.L ++ Q.R) := by
        rcases hone with hL | hR'
        · rw [hL, List.nil_append]; exact hch_Q.2
        · rw [hR', List.append_nil]; exact hch_Q.1
      have hnd_es : (Q.L ++ Q.R).Nodup :=
        List.nodup_append.mpr ⟨hndL, hndR_Q, fun x hx y hy h => hdisjLR x hx (h ▸ hy)⟩
      have hlt_es : ∀ x ∈ Q.L ++ Q.R, x < G.m ∧ lowpt1 ≤ retH D x := fun x hx =>
        hlt x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., hx⟩)
      have hdisj_esR : ∀ x ∈ Q.L ++ Q.R, x ∉ rAcc := fun x hx =>
        hdisj x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., hx⟩)
      split_ifs with hab
      · have hall_gt : ∀ x ∈ Q.L ++ Q.R, lowpt1 < retH D x := by
          intro x hx
          by_contra hle
          push Not at hle
          have hlen1 := hiso Q (List.mem_cons_self ..) ⟨x, hx, hle⟩
          obtain ⟨y, hy, hylt⟩ := intervalHasAbove_iff.mp hab
          cases hes : Q.L ++ Q.R with
          | nil => rw [hes] at hx; exact nomatch hx
          | cons a as =>
            cases as with
            | nil =>
              rw [hes, List.mem_singleton] at hx hy
              subst hx; subst hy; wr_omega
            | cons b bs =>
              simp [MPair.edges, hes] at hlen1
        wr_set res := linkIntervals F (Q.L ++ Q.R) rAcc
        have hres2 : res.2 = (Q.L ++ Q.R) ++ rAcc := linkIntervals_snd F (Q.L ++ Q.R) rAcc
        have hF1 : ForestInv G res.1 :=
          linkIntervals_forestInv hF hch_es hcR (fun x hx => (hlt_es x hx).1)
            (fun x hx => (hR x hx).1) hdisj_esR
        have hext1 : F.Extends res.1 := linkIntervals_extends hcR
        have hch_rAcc1 : IsChain res.1 res.2 := by
          rw [hres2]; exact linkIntervals_isChain hch_es hcR hndR hdisj_esR
        have hch_rest1 : ∀ P ∈ rest, IsChain res.1 P.L ∧ IsChain res.1 P.R := by
          intro P hP
          have hdisjP : ∀ x ∈ P.edges, x ∉ rAcc := fun x hx =>
            hdisj x (mem_stackEdges.mpr ⟨P, List.mem_cons_of_mem _ hP, hx⟩)
          exact ⟨isChain_of_agree (fun x hx => linkIntervals_unchanged
              (hdisjP x (MPair.mem_edges.mpr (Or.inl hx)))) (hch P (List.mem_cons_of_mem _ hP)).1,
            isChain_of_agree (fun x hx => linkIntervals_unchanged
              (hdisjP x (MPair.mem_edges.mpr (Or.inr hx)))) (hch P (List.mem_cons_of_mem _ hP)).2⟩
        have hrep1 : ∀ r, lowptRep = some r → r < G.m ∧ res.1.ref r = none ∧
            r ∉ stackEdges rest ∧ r ∉ res.2 := by
          intro r hr
          obtain ⟨hrlt, hrnone, hrSe, hrR⟩ := hrep r hr
          have hr_notQ : r ∉ Q.L ++ Q.R := fun hm =>
            hrSe (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., hm⟩)
          have hr_notrest : r ∉ stackEdges rest := fun hm =>
            hrSe (mem_stackEdges_tail hm)
          refine ⟨hrlt, (linkIntervals_unchanged hrR).1.trans hrnone, hr_notrest, ?_⟩
          rw [hres2, List.mem_append]; rintro (h1 | h2) <;> [exact hr_notQ h1; exact hrR h2]
        have hsR1 : SortedByH D res.2 := by
          rw [hres2]
          exact sortedByH_append hsort_es hsR fun a ha b hb =>
            hordR a (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., ha⟩) b hb
        have hndR1 : res.2.Nodup := by
          rw [hres2]
          exact List.nodup_append.mpr ⟨hnd_es, hndR, fun x hx y hy h => hdisj_esR x hx (h ▸ hy)⟩
        have hR1 : ∀ x ∈ res.2, x < G.m ∧ lowpt1 < retH D x := by
          rw [hres2]
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact ⟨(hlt_es x h1).1, hall_gt x h1⟩
          · exact hR x h2
        have hdisj1 : ∀ x ∈ stackEdges rest, x ∉ res.2 := by
          rw [hres2]
          intro x hx hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact hdisj_Qrest x h1 hx
          · exact hdisj x (mem_stackEdges_tail hx) h2
        have hordR1 : ∀ x ∈ stackEdges rest, ∀ y ∈ res.2, retH D x ≤ retH D y := by
          rw [hres2]
          intro x hx y hy
          rcases List.mem_append.mp hy with h1 | h2
          · obtain ⟨P, hP, hxP⟩ := mem_stackEdges.mp hx
            exact hordQ P hP y h1 x hxP
          · exact hordR x (mem_stackEdges_tail hx) y h2
        have hrec := ih hF1 hrep1 hord_rest
          (fun P hP => hne P (List.mem_cons_of_mem _ hP))
          (fun P hP => hsort P (List.mem_cons_of_mem _ hP))
          hch_rest1 hnd_rest
          (fun x hx => hlt x (mem_stackEdges_tail hx))
          (fun P hP => hiso P (List.mem_cons_of_mem _ hP))
          hsR1 hch_rAcc1 hndR1 hR1 hdisj1 hordR1
        cases hcol : collapseChild D lowpt1 lowptRep res.1 rest res.2 with
        | none =>
          rw [hcol] at hrec
          obtain ⟨P, hP, h1, h2⟩ := hrec
          exact ⟨P, List.mem_cons_of_mem _ hP, h1, h2⟩
        | some p =>
          rw [hcol] at hrec
          obtain ⟨hFp, hextp, huncp, hsp, hchp, hndp, hRp, hmemp, honep, hlowp⟩ := hrec
          refine ⟨hFp, SignForest.extends_trans hext1 hextp, ?_, hsp, hchp, hndp, hRp, ?_, ?_, ?_⟩
          · intro x hxSe hxR
            have hxrest : x ∉ stackEdges rest := fun h => hxSe (mem_stackEdges_tail h)
            have hxQ : x ∉ Q.L ++ Q.R := fun h =>
              hxSe (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., h⟩)
            have hxres : x ∉ res.2 := by rw [hres2, List.mem_append]; rintro (h | h) <;> contradiction
            have h1 := huncp x hxrest hxres
            have h2 := linkIntervals_unchanged (F := F) (l_lo := Q.L ++ Q.R) hxR
            exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
          · intro x
            rw [hmemp x, hres2, List.mem_append]
            simp only [stackEdges, List.flatMap_cons, List.mem_append, MPair.edges]
            constructor
            · rintro ((hQ | hR') | ⟨hrest, hgt⟩)
              · exact Or.inr ⟨Or.inl hQ, hall_gt x (by simpa [List.mem_append] using hQ)⟩
              · exact Or.inl hR'
              · exact Or.inr ⟨Or.inr hrest, hgt⟩
            · rintro (hR' | ⟨hQ | hrest, hgt⟩)
              · exact Or.inl (Or.inr hR')
              · exact Or.inl (Or.inl hQ)
              · exact Or.inr ⟨hrest, hgt⟩
          · intro P hP
            rcases List.mem_cons.mp hP with rfl | hP'
            · exact hone
            · exact honep P hP'
          · intro b hb hble
            simp only [stackEdges, List.flatMap_cons, List.mem_append, MPair.edges] at hb
            rcases hb with hQ | hrest
            · have := hall_gt b (by simpa [List.mem_append] using hQ); wr_omega
            · exact hlowp b hrest hble
      · have hall_le : ∀ x ∈ Q.L ++ Q.R, retH D x ≤ lowpt1 := by
          intro x hx
          by_contra hgt
          push Not at hgt
          exact hab (intervalHasAbove_iff.mpr ⟨x, hx, hgt⟩)
        have hne_es : Q.L ++ Q.R ≠ [] := by
          rcases hne_Q with hL | hR'
          · simp [hL]
          · simp [hR']
        obtain ⟨b₀, bs, hes_eq⟩ := List.exists_cons_of_ne_nil hne_es
        have hb₀_mem : b₀ ∈ Q.L ++ Q.R := by rw [hes_eq]; exact List.mem_cons_self ..
        have hbs_nil : bs = [] := by
          have hlen1 := hiso Q (List.mem_cons_self ..) ⟨b₀, hb₀_mem, hall_le b₀ hb₀_mem⟩
          cases bs with
          | nil => rfl
          | cons c cs => simp [MPair.edges, hes_eq] at hlen1
        subst hbs_nil
        simp only [hes_eq]
        have hb₀_none : F.ref b₀ = none := by rw [hes_eq] at hch_es; exact hch_es.1
        have hb₀_lt : b₀ < G.m := (hlt_es b₀ hb₀_mem).1
        have hb₀_notrest : b₀ ∉ stackEdges rest := hdisj_Qrest b₀ hb₀_mem
        have hb₀_notR : b₀ ∉ rAcc := hdisj_esR b₀ hb₀_mem
        wr_set F1 : SignForest := lowptRep.elim F (fun r => F.link b₀ r false)
        have hF1 : ForestInv G F1 := by
          dsimp only [F1]
          cases hr : lowptRep with
          | none => exact hF
          | some r =>
            obtain ⟨hrlt, hrnone, hrSe, _⟩ := hrep r hr
            have hne_rb : r ≠ b₀ := fun h =>
              hrSe (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., h ▸ hb₀_mem⟩)
            exact hF.link hb₀_lt hrlt hb₀_none hrlt hne_rb
              (SignForest.reachesRootTo_of_none (k := 1) (by wr_omega) hrnone)
        have hext1 : F.Extends F1 := by
          dsimp only [F1]
          cases lowptRep with
          | none => exact SignForest.extends_refl F
          | some r => exact SignForest.extends_link hb₀_none
        have hunc1 : ∀ x, x ≠ b₀ → F1.ref x = F.ref x ∧ F1.flip x = F.flip x := by
          intro x hne_x
          dsimp only [F1]
          cases lowptRep with
          | none => exact ⟨rfl, rfl⟩
          | some r => simp [SignForest.link, hne_x]
        have hch_rest1 : ∀ P ∈ rest, IsChain F1 P.L ∧ IsChain F1 P.R := by
          intro P hP
          have hdisjP : ∀ x ∈ P.edges, x ≠ b₀ := fun x hx h =>
            hb₀_notrest (mem_stackEdges.mpr ⟨P, hP, h ▸ hx⟩)
          exact ⟨isChain_of_agree (fun x hx => hunc1 x (hdisjP x (MPair.mem_edges.mpr (Or.inl hx))))
              (hch P (List.mem_cons_of_mem _ hP)).1,
            isChain_of_agree (fun x hx => hunc1 x (hdisjP x (MPair.mem_edges.mpr (Or.inr hx))))
              (hch P (List.mem_cons_of_mem _ hP)).2⟩
        have hch_R1 : IsChain F1 rAcc :=
          isChain_of_agree (fun x hx => hunc1 x fun h => hb₀_notR (h ▸ hx)) hcR
        have hrep1 : ∀ r, lowptRep = some r → r < G.m ∧ F1.ref r = none ∧
            r ∉ stackEdges rest ∧ r ∉ rAcc := by
          intro r hr
          obtain ⟨hrlt, hrnone, hrSe, hrR⟩ := hrep r hr
          have hne_rb : r ≠ b₀ := fun h =>
            hrSe (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., h ▸ hb₀_mem⟩)
          exact ⟨hrlt, (hunc1 r hne_rb).1.trans hrnone,
            fun h => hrSe (mem_stackEdges_tail h), hrR⟩
        have hrec := ih hF1 hrep1 hord_rest
          (fun P hP => hne P (List.mem_cons_of_mem _ hP))
          (fun P hP => hsort P (List.mem_cons_of_mem _ hP))
          hch_rest1 hnd_rest
          (fun x hx => hlt x (mem_stackEdges_tail hx))
          (fun P hP => hiso P (List.mem_cons_of_mem _ hP))
          hsR hch_R1 hndR hR
          (fun x hx => hdisj x (mem_stackEdges_tail hx))
          (fun x hx => hordR x (mem_stackEdges_tail hx))
        cases hcol : collapseChild D lowpt1 lowptRep F1 rest rAcc with
        | none =>
          rw [hcol] at hrec
          obtain ⟨P, hP, h1, h2⟩ := hrec
          exact ⟨P, List.mem_cons_of_mem _ hP, h1, h2⟩
        | some p =>
          rw [hcol] at hrec
          obtain ⟨hFp, hextp, huncp, hsp, hchp, hndp, hRp, hmemp, honep, hlowp⟩ := hrec
          refine ⟨hFp, SignForest.extends_trans hext1 hextp, ?_, hsp, hchp, hndp, hRp, ?_, ?_, ?_⟩
          · intro x hxSe hxR
            have hxrest : x ∉ stackEdges rest := fun h => hxSe (mem_stackEdges_tail h)
            have hne_x : x ≠ b₀ := fun h =>
              hxSe (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., h ▸ hb₀_mem⟩)
            have h1 := huncp x hxrest hxR
            have h2 := hunc1 x hne_x
            exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
          · intro x
            rw [hmemp x]
            simp only [stackEdges, List.flatMap_cons, List.mem_append, MPair.edges]
            constructor
            · rintro (hR' | ⟨hrest, hgt⟩)
              · exact Or.inl hR'
              · exact Or.inr ⟨Or.inr hrest, hgt⟩
            · rintro (hR' | ⟨hQ | hrest, hgt⟩)
              · exact Or.inl hR'
              · have := hall_le x (by simpa [List.mem_append] using hQ); wr_omega
              · exact Or.inr ⟨hrest, hgt⟩
          · intro P hP
            rcases List.mem_cons.mp hP with rfl | hP'
            · exact hone
            · exact honep P hP'
          · intro b hb hble
            simp only [stackEdges, List.flatMap_cons, List.mem_append, MPair.edges] at hb
            rcases hb with hQ | hrest
            · have hb_eq : b = b₀ := by
                have : b ∈ Q.L ++ Q.R := by simpa [List.mem_append] using hQ
                rw [hes_eq, List.mem_singleton] at this; exact this
              subst hb_eq
              cases hr : lowptRep with
              | none => trivial
              | some r =>
                intro side hs
                have hs1 := SignForest.respects_of_extends hextp hs
                have hF1' : F1 = F.link b r false := by simp [F1, hr]
                rw [hF1'] at hs1
                have := hs1 b r (by simp [SignForest.link])
                simpa [SignForest.link] using this
            · exact hlowp b hrest hble

/-! ### Step 5B: `mergeOntoStack` specification -/

set_option maxHeartbeats 400000 in
/-- Inductive specification of `mergeOntoStack D lowptE F Sprev P`.
Notice we track a witness `b_star` (from the completeness proof) via a clean boolean predicate:
if `side` satisfies `StackSat Sprev side`, `P.Sat side`, and every `a ∈ stackEdges Sprev` with
`lowptE < retH D a` satisfies `side a ≠ c_R` while `P.L` has value `!c_R` and `P.R` has value `c_R`,
then `mergeOntoStack` succeeds and preserves `StackSat`! -/
theorem mergeOntoStack_aux {D : DfsForest G} {lowpt1 lowptE : ℕ} (h1E : lowpt1 ≤ lowptE) :
    ∀ {F : SignForest} {Sprev : List MPair} {P : MPair},
      ForestInv G F →
      StackOrdered D Sprev →
      (∀ Q ∈ Sprev, Q.L ≠ [] ∨ Q.R ≠ []) →
      (∀ Q ∈ Sprev, SortedByH D Q.L ∧ SortedByH D Q.R) →
      (∀ Q ∈ Sprev, IsChain F Q.L ∧ IsChain F Q.R) →
      (stackEdges Sprev).Nodup →
      (∀ x ∈ stackEdges Sprev, x < G.m ∧ lowpt1 ≤ retH D x) →
      (∀ Q ∈ Sprev, (∃ b ∈ Q.edges, retH D b ≤ lowpt1) → Q.edges.length ≤ 1) →
      SortedByH D P.L ∧ SortedByH D P.R →
      IsChain F P.L ∧ IsChain F P.R →
      P.L.Nodup ∧ P.R.Nodup ∧ (∀ x ∈ P.L, x ∉ P.R) →
      (∀ x ∈ P.edges, x < G.m ∧ lowpt1 < retH D x) →
      (∀ x ∈ stackEdges Sprev, x ∉ P.edges) →
      (∀ x ∈ stackEdges Sprev, ∀ y ∈ P.L, retH D x ≤ retH D y) →
      (∀ x ∈ stackEdges Sprev, retH D x ≤ lowptE → ∀ y ∈ P.R, retH D x ≤ retH D y) →
      match mergeOntoStack D lowptE F Sprev P with
      | none => ∃ Q ∈ Sprev,
          (∃ a ∈ Q.L, lowptE < retH D a) ∧ (∃ b ∈ Q.R, lowptE < retH D b)
      | some (F', Snew) =>
        ForestInv G F' ∧
        F.Extends F' ∧
        (∀ x, x ∉ stackEdges Sprev → x ∉ P.edges → F'.ref x = F.ref x ∧ F'.flip x = F.flip x) ∧
        StackOrdered D Snew ∧
        (∀ Q ∈ Snew, Q.L ≠ [] ∨ Q.R ≠ []) ∧
        (∀ Q ∈ Snew, SortedByH D Q.L ∧ SortedByH D Q.R) ∧
        (∀ Q ∈ Snew, IsChain F' Q.L ∧ IsChain F' Q.R) ∧
        (stackEdges Snew).Nodup ∧
        (∀ x, x ∈ stackEdges Snew ↔ x ∈ stackEdges Sprev ∨ x ∈ P.edges) ∧
        (∀ Q ∈ Snew, (∃ b ∈ Q.edges, retH D b ≤ lowpt1) → Q.edges.length ≤ 1) ∧
        -- Soundness: `StackSat Snew side` implies `StackSat Sprev side`, `P.Sat side`,
        -- AND all edges of `Sprev` above `lowptE` lie in the top pair's `L` (same side as `P.L`, opp to `P.R`).
        (∀ side, StackSat Snew side →
          StackSat Sprev side ∧ P.Sat side ∧
          (∀ a₁ ∈ stackEdges Sprev, ∀ a₂ ∈ stackEdges Sprev,
            lowptE < retH D a₁ → lowptE < retH D a₂ → side a₁ = side a₂) ∧
          (∀ a ∈ stackEdges Sprev, ∀ x ∈ P.L, lowptE < retH D a → side a = side x) ∧
          (∀ a ∈ stackEdges Sprev, ∀ b ∈ P.R, lowptE < retH D a → side a ≠ side b)) ∧
        -- Completeness: any `side` consistent with `Sprev`, `P`, and `c_R : Bool` satisfies `Snew`.
        (∀ (side : ℕ → Bool) (c_R : Bool),
          StackSat Sprev side → P.Sat side →
          (∀ x ∈ P.L, side x = !c_R) →
          (∀ y ∈ P.R, side y = c_R) →
          (∀ a ∈ stackEdges Sprev, lowptE < retH D a → side a = !c_R) →
          StackSat Snew side) := by
  intro F Sprev
  induction Sprev generalizing F with
  | nil =>
    intro P hF _ _ _ _ _ _ _ hsP hcP hndP hPlt _ _ _
    simp only [mergeOntoStack]
    split_ifs with hemp
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
      obtain ⟨hL, hR⟩ := hemp
      refine ⟨hF, SignForest.extends_refl F, fun _ _ _ => ⟨rfl, rfl⟩, List.Pairwise.nil,
        fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, List.nodup_nil,
        fun x => by simp [stackEdges, MPair.edges, hL, hR],
        fun _ h _ => by simp at h,
        fun side _ => ⟨fun _ h => by simp at h, by simp [MPair.Sat, hL, hR],
          fun _ h => by simp [stackEdges] at h,
          fun _ h => by simp [stackEdges] at h,
          fun _ h => by simp [stackEdges] at h⟩,
        fun _ _ _ _ _ _ _ _ h => by simp at h⟩
    · have hneP : P.L ≠ [] ∨ P.R ≠ [] := by
        by_contra h; push Not at h; simp [h.1, h.2] at hemp
      refine ⟨hF, SignForest.extends_refl F, fun _ _ _ => ⟨rfl, rfl⟩, List.pairwise_singleton _ _,
        fun Q hQ => (List.mem_singleton.mp hQ) ▸ hneP,
        fun Q hQ => (List.mem_singleton.mp hQ) ▸ hsP,
        fun Q hQ => (List.mem_singleton.mp hQ) ▸ hcP,
        by simp only [stackEdges, List.flatMap_singleton, MPair.edges, List.nodup_append]
           exact ⟨hndP.1, hndP.2.1, fun x hx y hy h => hndP.2.2 x hx (h ▸ hy)⟩,
        fun x => by simp [stackEdges],
        fun Q hQ hex => by
          rw [List.mem_singleton.mp hQ] at hex
          obtain ⟨b, hb, hle⟩ := hex
          have := (hPlt b hb).2; wr_omega,
        fun side hsat => ⟨fun _ h => by simp at h, hsat P (List.mem_singleton_self P),
          fun _ h => by simp [stackEdges] at h,
          fun _ h => by simp [stackEdges] at h,
          fun _ h => by simp [stackEdges] at h⟩,
        fun side _ _ hPsat _ _ _ Q hQ => (List.mem_singleton.mp hQ) ▸ hPsat⟩
  | cons Q rest ih =>
    intro P hF hord hne hsort hch hnd hlt hiso hsP hcP hndP hPlt hdisj hordPL hordPR
    simp only [mergeOntoStack]
    obtain ⟨hordQ, hord_rest⟩ := List.pairwise_cons.mp hord
    obtain ⟨hndQL, hndQR, hdisjQLR, hnd_rest, hdisj_Qrest⟩ := nodup_flatMap_cons hnd
    by_cases hnotab : (!Q.hasAbove D lowptE) = true
    · simp only [hnotab, ↓reduceIte]
      simp only [Bool.not_eq_true'] at hnotab
      -- Every edge in `Q :: rest` has `retH ≤ lowptE`!
      have hall_le : ∀ a ∈ stackEdges (Q :: rest), retH D a ≤ lowptE := by
        intro a ha
        simp only [stackEdges, List.flatMap_cons, List.mem_append] at ha
        rcases ha with haQ | harest
        · by_contra hgt; push Not at hgt
          have : Q.hasAbove D lowptE = true := MPair.hasAbove_iff.mpr ⟨a, haQ, hgt⟩
          rw [hnotab] at this; cases this
        · obtain ⟨R', hR', haR'⟩ := mem_stackEdges.mp harest
          obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ ∈ Q.edges := by
            rcases hne Q (List.mem_cons_self ..) with hL | hR
            · obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hL
              exact ⟨x, MPair.mem_edges.mpr (Or.inl (hx ▸ List.mem_cons_self ..))⟩
            · obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hR
              exact ⟨x, MPair.mem_edges.mpr (Or.inr (hx ▸ List.mem_cons_self ..))⟩
          have hle1 : retH D a ≤ retH D q₀ := hordQ R' hR' q₀ hq₀ a haR'
          have hle2 : retH D q₀ ≤ lowptE := by
            by_contra hgt; push Not at hgt
            have : Q.hasAbove D lowptE = true := MPair.hasAbove_iff.mpr ⟨q₀, hq₀, hgt⟩
            rw [hnotab] at this; cases this
          wr_omega
      split_ifs with hemp
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
        obtain ⟨hL, hR⟩ := hemp
        refine ⟨hF, SignForest.extends_refl F, fun _ _ _ => ⟨rfl, rfl⟩, hord, hne, hsort, hch, hnd,
          fun x => by simp [MPair.edges, hL, hR], hiso,
          fun side hsat => ⟨hsat, by simp [MPair.Sat, hL, hR],
            fun a₁ ha₁ _ _ hgt => by have := hall_le a₁ ha₁; wr_omega,
            fun a ha _ _ hgt => by have := hall_le a ha; wr_omega,
            fun a ha _ _ hgt => by have := hall_le a ha; wr_omega⟩,
          fun side _ hsat _ _ _ _ => hsat⟩
      · have hneP : P.L ≠ [] ∨ P.R ≠ [] := by
          by_contra h; push Not at h; simp [h.1, h.2] at hemp
        refine ⟨hF, SignForest.extends_refl F, fun _ _ _ => ⟨rfl, rfl⟩,
          List.pairwise_cons.mpr ⟨fun R' hR' a ha b hb => by
            have hbS : b ∈ stackEdges (Q :: rest) := mem_stackEdges.mpr ⟨R', hR', hb⟩
            rcases MPair.mem_edges.mp ha with haL | haR
            · exact hordPL b hbS a haL
            · exact hordPR b hbS (hall_le b hbS) a haR, hord⟩,
          fun R' hR' => by rcases List.mem_cons.mp hR' with rfl | h; exacts [hneP, hne R' h],
          fun R' hR' => by rcases List.mem_cons.mp hR' with rfl | h; exacts [hsP, hsort R' h],
          fun R' hR' => by rcases List.mem_cons.mp hR' with rfl | h; exacts [hcP, hch R' h],
          by rw [stackEdges, List.flatMap_cons, List.nodup_append]
             refine ⟨?_, hnd, fun x hx y hy h => hdisj y hy (h ▸ hx)⟩
             simp only [MPair.edges, List.nodup_append]
             exact ⟨hndP.1, hndP.2.1, fun x hx y hy h => hndP.2.2 x hx (h ▸ hy)⟩,
          fun x => by simp only [stackEdges, List.flatMap_cons, List.mem_append]; tauto,
          fun R' hR' hex => by
            rcases List.mem_cons.mp hR' with rfl | h
            · obtain ⟨b, hb, hle⟩ := hex; have := (hPlt b hb).2; wr_omega
            · exact hiso R' h hex,
          fun side hsat => ⟨fun R' hR' => hsat R' (List.mem_cons_of_mem _ hR'),
            hsat P (List.mem_cons_self ..),
            fun a₁ ha₁ _ _ hgt => by have := hall_le a₁ ha₁; wr_omega,
            fun a ha _ _ hgt => by have := hall_le a ha; wr_omega,
            fun a ha _ _ hgt => by have := hall_le a ha; wr_omega⟩,
          fun side _ hsat hPsat _ _ _ R' hR' => by
            rcases List.mem_cons.mp hR' with rfl | h
            · exact hPsat
            · exact hsat R' h⟩
    · have hnotab_f : (!Q.hasAbove D lowptE) = false := Bool.eq_false_iff.mpr hnotab
      simp only [hnotab_f, Bool.false_eq_true, ↓reduceIte]
      have habQ : Q.hasAbove D lowptE = true := by
        cases hq : Q.hasAbove D lowptE <;> simp [hq] at hnotab ⊢
      wr_set Q' : MPair := if intervalHasAbove D Q.R lowptE then Q.swap else Q
      have hQ'_edges : ∀ x, x ∈ Q'.edges ↔ x ∈ Q.edges := by
        intro x; simp only [Q']; split_ifs <;> [exact stackEdges_swap Q x; rfl]
      have hQ'_sat : ∀ side, Q'.Sat side ↔ Q.Sat side := by
        intro side; simp only [Q']; split_ifs <;> [exact MPair.sat_swap; rfl]
      have hQ'_sort : SortedByH D Q'.L ∧ SortedByH D Q'.R := by
        have h := hsort Q (List.mem_cons_self ..)
        simp only [Q']; split_ifs <;> [exact ⟨h.2, h.1⟩; exact h]
      have hQ'_ch : IsChain F Q'.L ∧ IsChain F Q'.R := by
        have h := hch Q (List.mem_cons_self ..)
        simp only [Q']; split_ifs <;> [exact ⟨h.2, h.1⟩; exact h]
      have hQ'_nd : Q'.L.Nodup ∧ Q'.R.Nodup ∧ (∀ x ∈ Q'.L, x ∉ Q'.R) := by
        simp only [Q']; split_ifs
        · exact ⟨hndQR, hndQL, fun x hx hy => hdisjQLR x hy hx⟩
        · exact ⟨hndQL, hndQR, hdisjQLR⟩
      by_cases habQR' : intervalHasAbove D Q'.R lowptE = true
      · simp only [habQR', ↓reduceIte]
        by_cases hQR : intervalHasAbove D Q.R lowptE = true
        · simp only [Q', hQR, ↓reduceIte, MPair.swap] at habQR'
          exact ⟨Q, List.mem_cons_self ..,
            intervalHasAbove_iff.mp habQR', intervalHasAbove_iff.mp hQR⟩
        · have hQR_f : intervalHasAbove D Q.R lowptE = false := Bool.eq_false_iff.mpr hQR
          simp only [Q', hQR_f, Bool.false_eq_true, ↓reduceIte] at habQR'
      · have habQR'_f : intervalHasAbove D Q'.R lowptE = false := Bool.eq_false_iff.mpr habQR'
        simp only [habQR'_f, Bool.false_eq_true, ↓reduceIte]
        have hQR'_le : ∀ x ∈ Q'.R, retH D x ≤ lowptE := by
          intro x hx
          by_contra hgt; push Not at hgt
          exact habQR' (intervalHasAbove_iff.mpr ⟨x, hx, hgt⟩)
        have hQL'_ab : ∃ a ∈ Q'.L, lowptE < retH D a := by
          obtain ⟨a, ha, hlt_a⟩ := MPair.hasAbove_iff.mp habQ
          rw [← hQ'_edges] at ha
          rcases MPair.mem_edges.mp ha with hL | hR
          · exact ⟨a, hL, hlt_a⟩
          · have := hQR'_le a hR; wr_omega
        have hQ'_gt1 : ∀ x ∈ Q'.edges, lowpt1 < retH D x := by
          intro x hx
          by_contra hle; push Not at hle
          have hlen1 := hiso Q (List.mem_cons_self ..) ⟨x, (hQ'_edges x).mp hx, hle⟩
          obtain ⟨a, ha, hlt_a⟩ := hQL'_ab
          have ha' : a ∈ Q.edges := (hQ'_edges a).mp (MPair.mem_edges.mpr (Or.inl ha))
          have hx' : x ∈ Q.edges := (hQ'_edges x).mp hx
          cases hQe : Q.edges with
          | nil => rw [hQe] at hx'; exact nomatch hx'
          | cons u us =>
            cases us with
            | nil =>
              rw [hQe, List.mem_singleton] at hx' ha'
              subst hx'; subst ha'; wr_omega
            | cons v vs => simp [hQe] at hlen1
        -- Now link `Q'.L` with `P.L`, then `Q'.R` with `P.R`.
        wr_set res1 := linkIntervals F Q'.L P.L
        wr_set res2 := linkIntervals res1.1 Q'.R P.R
        have hres1_2 : res1.2 = Q'.L ++ P.L := linkIntervals_snd F Q'.L P.L
        have hres2_2 : res2.2 = Q'.R ++ P.R := linkIntervals_snd res1.1 Q'.R P.R
        have hdisj_QL_PL : ∀ x ∈ Q'.L, x ∉ P.L := fun x hx h =>
          hdisj x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., (hQ'_edges x).mp (MPair.mem_edges.mpr (Or.inl hx))⟩)
            (MPair.mem_edges.mpr (Or.inl h))
        have hdisj_QR_PR : ∀ x ∈ Q'.R, x ∉ P.R := fun x hx h =>
          hdisj x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., (hQ'_edges x).mp (MPair.mem_edges.mpr (Or.inr hx))⟩)
            (MPair.mem_edges.mpr (Or.inr h))
        have hdisj_QR_PL : ∀ x ∈ Q'.R, x ∉ P.L := fun x hx h =>
          hdisj x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., (hQ'_edges x).mp (MPair.mem_edges.mpr (Or.inr hx))⟩)
            (MPair.mem_edges.mpr (Or.inl h))
        have hdisj_QL_PR : ∀ x ∈ Q'.L, x ∉ P.R := fun x hx h =>
          hdisj x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., (hQ'_edges x).mp (MPair.mem_edges.mpr (Or.inl hx))⟩)
            (MPair.mem_edges.mpr (Or.inr h))
        have hlt_QL : ∀ x ∈ Q'.L, x < G.m := fun x hx =>
          (hlt x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., (hQ'_edges x).mp (MPair.mem_edges.mpr (Or.inl hx))⟩)).1
        have hlt_QR : ∀ x ∈ Q'.R, x < G.m := fun x hx =>
          (hlt x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., (hQ'_edges x).mp (MPair.mem_edges.mpr (Or.inr hx))⟩)).1
        have hlt_PL : ∀ x ∈ P.L, x < G.m := fun x hx => (hPlt x (MPair.mem_edges.mpr (Or.inl hx))).1
        have hlt_PR : ∀ x ∈ P.R, x < G.m := fun x hx => (hPlt x (MPair.mem_edges.mpr (Or.inr hx))).1
        have hF1 : ForestInv G res1.1 :=
          linkIntervals_forestInv hF hQ'_ch.1 hcP.1 hlt_QL hlt_PL hdisj_QL_PL
        have hext1 : F.Extends res1.1 := linkIntervals_extends hcP.1
        have hch_L1 : IsChain res1.1 res1.2 := by
          rw [hres1_2]; exact linkIntervals_isChain hQ'_ch.1 hcP.1 hndP.1 hdisj_QL_PL
        have hch_QR1 : IsChain res1.1 Q'.R :=
          isChain_of_agree (fun x hx => linkIntervals_unchanged (hdisj_QR_PL x hx)) hQ'_ch.2
        have hch_PR1 : IsChain res1.1 P.R :=
          isChain_of_agree (fun x hx => linkIntervals_unchanged fun h => hndP.2.2 x h hx) hcP.2
        have hF2 : ForestInv G res2.1 :=
          linkIntervals_forestInv hF1 hch_QR1 hch_PR1 hlt_QR hlt_PR hdisj_QR_PR
        have hext2 : res1.1.Extends res2.1 := linkIntervals_extends hch_PR1
        have hch_R2 : IsChain res2.1 res2.2 := by
          rw [hres2_2]; exact linkIntervals_isChain hch_QR1 hch_PR1 hndP.2.1 hdisj_QR_PR
        have hch_L2 : IsChain res2.1 res1.2 := by
          refine isChain_of_agree (fun x hx => linkIntervals_unchanged ?_) hch_L1
          rw [hres1_2, List.mem_append] at hx
          rcases hx with h1 | h2
          · exact hdisj_QL_PR x h1
          · exact hndP.2.2 x h2
        have hch_rest2 : ∀ R' ∈ rest, IsChain res2.1 R'.L ∧ IsChain res2.1 R'.R := by
          intro R' hR'
          have hnotPL : ∀ x ∈ R'.edges, x ∉ P.L := fun x hx h =>
            hdisj x (mem_stackEdges.mpr ⟨R', List.mem_cons_of_mem _ hR', hx⟩) (MPair.mem_edges.mpr (Or.inl h))
          have hnotPR : ∀ x ∈ R'.edges, x ∉ P.R := fun x hx h =>
            hdisj x (mem_stackEdges.mpr ⟨R', List.mem_cons_of_mem _ hR', hx⟩) (MPair.mem_edges.mpr (Or.inr h))
          have hag : ∀ x ∈ R'.edges, res2.1.ref x = F.ref x ∧ res2.1.flip x = F.flip x := fun x hx => by
            have h2 := linkIntervals_unchanged (F := res1.1) (l_lo := Q'.R) (hnotPR x hx)
            have h1 := linkIntervals_unchanged (F := F) (l_lo := Q'.L) (hnotPL x hx)
            exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
          exact ⟨isChain_of_agree (fun x hx => hag x (MPair.mem_edges.mpr (Or.inl hx)))
              (hch R' (List.mem_cons_of_mem _ hR')).1,
            isChain_of_agree (fun x hx => hag x (MPair.mem_edges.mpr (Or.inr hx)))
              (hch R' (List.mem_cons_of_mem _ hR')).2⟩
        wr_set P' : MPair := ⟨res1.2, res2.2⟩
        have hP'_edges : ∀ x, x ∈ P'.edges ↔ x ∈ Q.edges ∨ x ∈ P.edges := fun x => by
          simp only [P', MPair.edges, hres1_2, hres2_2, List.mem_append]
          have := hQ'_edges x
          simp only [MPair.edges, List.mem_append] at this
          tauto
        have hsP' : SortedByH D P'.L ∧ SortedByH D P'.R := by
          refine ⟨?_, ?_⟩
          · simp only [P', hres1_2]
            exact sortedByH_append hQ'_sort.1 hsP.1 fun a ha b hb =>
              hordPL a (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., (hQ'_edges a).mp (MPair.mem_edges.mpr (Or.inl ha))⟩) b hb
          · simp only [P', hres2_2]
            exact sortedByH_append hQ'_sort.2 hsP.2 fun a ha b hb =>
              hordPR a (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., (hQ'_edges a).mp (MPair.mem_edges.mpr (Or.inr ha))⟩)
                (hQR'_le a ha) b hb
        have hndP' : P'.L.Nodup ∧ P'.R.Nodup ∧ (∀ x ∈ P'.L, x ∉ P'.R) := by
          simp only [P', hres1_2, hres2_2]
          refine ⟨List.nodup_append.mpr ⟨hQ'_nd.1, hndP.1, fun x hx y hy h => hdisj_QL_PL x hx (h ▸ hy)⟩,
            List.nodup_append.mpr ⟨hQ'_nd.2.1, hndP.2.1, fun x hx y hy h => hdisj_QR_PR x hx (h ▸ hy)⟩, ?_⟩
          intro x hx hy
          rcases List.mem_append.mp hx with h1 | h2 <;> rcases List.mem_append.mp hy with h3 | h4
          · exact hQ'_nd.2.2 x h1 h3
          · exact hdisj_QL_PR x h1 h4
          · exact hdisj_QR_PL x h3 h2
          · exact hndP.2.2 x h2 h4
        have hPlt' : ∀ x ∈ P'.edges, x < G.m ∧ lowpt1 < retH D x := by
          intro x hx
          rcases (hP'_edges x).mp hx with hQ | hP
          · exact ⟨(hlt x (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., hQ⟩)).1,
              hQ'_gt1 x ((hQ'_edges x).mpr hQ)⟩
          · exact hPlt x hP
        have hdisj' : ∀ x ∈ stackEdges rest, x ∉ P'.edges := by
          intro x hx hmem
          rcases (hP'_edges x).mp hmem with hQ | hP
          · exact hdisj_Qrest x hQ hx
          · exact hdisj x (mem_stackEdges_tail hx) hP
        have hordPL' : ∀ x ∈ stackEdges rest, ∀ y ∈ P'.L, retH D x ≤ retH D y := by
          intro x hx y hy
          simp only [P', hres1_2, List.mem_append] at hy
          rcases hy with hQ | hP
          · obtain ⟨R', hR', hxR'⟩ := mem_stackEdges.mp hx
            exact hordQ R' hR' y ((hQ'_edges y).mp (MPair.mem_edges.mpr (Or.inl hQ))) x hxR'
          · exact hordPL x (mem_stackEdges_tail hx) y hP
        have hordPR' : ∀ x ∈ stackEdges rest, retH D x ≤ lowptE → ∀ y ∈ P'.R, retH D x ≤ retH D y := by
          intro x hx hxle y hy
          simp only [P', hres2_2, List.mem_append] at hy
          rcases hy with hQ | hP
          · obtain ⟨R', hR', hxR'⟩ := mem_stackEdges.mp hx
            exact hordQ R' hR' y ((hQ'_edges y).mp (MPair.mem_edges.mpr (Or.inr hQ))) x hxR'
          · exact hordPR x (mem_stackEdges_tail hx) hxle y hP
        have hrec := ih hF2 hord_rest
          (fun R' hR' => hne R' (List.mem_cons_of_mem _ hR'))
          (fun R' hR' => hsort R' (List.mem_cons_of_mem _ hR'))
          hch_rest2 hnd_rest
          (fun x hx => hlt x (mem_stackEdges_tail hx))
          (fun R' hR' => hiso R' (List.mem_cons_of_mem _ hR'))
          hsP' ⟨hch_L2, hch_R2⟩ hndP' hPlt' hdisj' hordPL' hordPR'
        cases hm : mergeOntoStack D lowptE res2.1 rest P' with
        | none =>
          rw [hm] at hrec
          obtain ⟨R', hR', h1, h2⟩ := hrec
          exact ⟨R', List.mem_cons_of_mem _ hR', h1, h2⟩
        | some p =>
          rw [hm] at hrec
          obtain ⟨hFp, hextp, huncp, hordp, hnep, hsortp, hchp, hndp, hmemp, hisop, hsoundp, hcomp⟩ := hrec
          refine ⟨hFp, SignForest.extends_trans (SignForest.extends_trans hext1 hext2) hextp, ?_,
            hordp, hnep, hsortp, hchp, hndp, ?_, hisop, ?_, ?_⟩
          · intro x hxS hxP
            have hxrest : x ∉ stackEdges rest := fun h => hxS (mem_stackEdges_tail h)
            have hxQ : x ∉ Q.edges := fun h => hxS (mem_stackEdges.mpr ⟨Q, List.mem_cons_self .., h⟩)
            have hxP' : x ∉ P'.edges := fun h => by rcases (hP'_edges x).mp h with h1 | h2 <;> contradiction
            have h3 := huncp x hxrest hxP'
            have h2 := linkIntervals_unchanged (F := res1.1) (l_lo := Q'.R)
              (fun h => hxP (MPair.mem_edges.mpr (Or.inr h)))
            have h1 := linkIntervals_unchanged (F := F) (l_lo := Q'.L)
              (fun h => hxP (MPair.mem_edges.mpr (Or.inl h)))
            exact ⟨(h3.1.trans h2.1).trans h1.1, (h3.2.trans h2.2).trans h1.2⟩
          · intro x
            rw [hmemp x, hP'_edges x]
            simp only [stackEdges, List.flatMap_cons, List.mem_append]; tauto
          · intro side hsat
            obtain ⟨hsat_rest, hP'sat, hrest_eq, hrest_eqL, hrest_opp⟩ := hsoundp side hsat
            have hQ'sat : Q'.Sat side := by
              refine ⟨fun a ha b hb => hP'sat.1 a (by simp only [P', hres1_2, List.mem_append]; exact Or.inl ha) b (by simp only [P', hres1_2, List.mem_append]; exact Or.inl hb),
                fun a ha b hb => hP'sat.2.1 a (by simp only [P', hres2_2, List.mem_append]; exact Or.inl ha) b (by simp only [P', hres2_2, List.mem_append]; exact Or.inl hb),
                fun a ha b hb => hP'sat.2.2 a (by simp only [P', hres1_2, List.mem_append]; exact Or.inl ha) b (by simp only [P', hres2_2, List.mem_append]; exact Or.inl hb)⟩
            have hPsat : P.Sat side := by
              refine ⟨fun a ha b hb => hP'sat.1 a (by simp only [P', hres1_2, List.mem_append]; exact Or.inr ha) b (by simp only [P', hres1_2, List.mem_append]; exact Or.inr hb),
                fun a ha b hb => hP'sat.2.1 a (by simp only [P', hres2_2, List.mem_append]; exact Or.inr ha) b (by simp only [P', hres2_2, List.mem_append]; exact Or.inr hb),
                fun a ha b hb => hP'sat.2.2 a (by simp only [P', hres1_2, List.mem_append]; exact Or.inr ha) b (by simp only [P', hres2_2, List.mem_append]; exact Or.inr hb)⟩
            obtain ⟨a₀, ha₀L, _⟩ := hQL'_ab
            have ha₀P'L : a₀ ∈ P'.L := by simp only [P', hres1_2, List.mem_append]; exact Or.inl ha₀L
            have h_all_eq_a0 : ∀ a ∈ stackEdges (Q :: rest), lowptE < retH D a → side a = side a₀ := by
              intro a ha hgt
              simp only [stackEdges, List.flatMap_cons, List.mem_append] at ha
              rcases ha with haQ | harest
              · rw [← hQ'_edges] at haQ
                rcases MPair.mem_edges.mp haQ with haL | haR
                · exact hQ'sat.1 a haL a₀ ha₀L
                · have := hQR'_le a haR; wr_omega
              · exact hrest_eqL a harest a₀ ha₀P'L hgt
            refine ⟨fun R' hR' => by
                rcases List.mem_cons.mp hR' with rfl | h
                · exact (hQ'_sat side).mp hQ'sat
                · exact hsat_rest R' h,
              hPsat,
              fun a₁ ha₁ a₂ ha₂ h1 h2 => (h_all_eq_a0 a₁ ha₁ h1).trans (h_all_eq_a0 a₂ ha₂ h2).symm,
              fun a ha x hx hgt => (h_all_eq_a0 a ha hgt).trans
                (hP'sat.1 a₀ ha₀P'L x (by simp only [P', hres1_2, List.mem_append]; exact Or.inr hx)),
              fun a ha b hb hgt => by
                rw [h_all_eq_a0 a ha hgt]
                exact hP'sat.2.2 a₀ ha₀P'L b (by simp only [P', hres2_2, List.mem_append]; exact Or.inr hb)⟩
          · intro side c_R hsat hPsat hPL_val hPR_val hab_val
            have hQsat : Q.Sat side := hsat Q (List.mem_cons_self ..)
            have hQ'sat : Q'.Sat side := (hQ'_sat side).mpr hQsat
            obtain ⟨a₀, ha₀L, ha₀_gt⟩ := hQL'_ab
            have ha₀_val : side a₀ = !c_R :=
              hab_val a₀ (mem_stackEdges.mpr ⟨Q, List.mem_cons_self ..,
                (hQ'_edges a₀).mp (MPair.mem_edges.mpr (Or.inl ha₀L))⟩) ha₀_gt
            have hQ'L_val : ∀ x ∈ Q'.L, side x = !c_R := fun x hx =>
              (hQ'sat.1 x hx a₀ ha₀L).trans ha₀_val
            have hQ'R_val : ∀ y ∈ Q'.R, side y = c_R := fun y hy => by
              have hne_s : side y ≠ side a₀ := fun h => hQ'sat.2.2 a₀ ha₀L y hy h.symm
              rw [ha₀_val] at hne_s
              cases hc : c_R <;> cases hs : side y <;> simp [hc, hs] at hne_s ⊢
            have hP'L_val : ∀ x ∈ P'.L, side x = !c_R := by
              intro x hx
              simp only [P', hres1_2, List.mem_append] at hx
              rcases hx with h1 | h2
              · exact hQ'L_val x h1
              · exact hPL_val x h2
            have hP'R_val : ∀ y ∈ P'.R, side y = c_R := by
              intro y hy
              simp only [P', hres2_2, List.mem_append] at hy
              rcases hy with h1 | h2
              · exact hQ'R_val y h1
              · exact hPR_val y h2
            have hP'sat : P'.Sat side :=
              ⟨fun a ha b hb => (hP'L_val a ha).trans (hP'L_val b hb).symm,
               fun a ha b hb => (hP'R_val a ha).trans (hP'R_val b hb).symm,
               fun a ha b hb => by rw [hP'L_val a ha, hP'R_val b hb]; cases c_R <;> decide⟩
            exact hcomp side c_R (fun R' hR' => hsat R' (List.mem_cons_of_mem _ hR'))
              hP'sat hP'L_val hP'R_val (fun a ha => hab_val a (mem_stackEdges_tail ha))

end Solver

end MinorDecomp.Planarity

module

public import MinorDecomp.Lean.DownMultSplit
public import MinorDecomp.Lean.DownWLMain
import MinorDecomp.Wram.FastArithHook

/-!
# The chain of pair splits of one round of Lemma 9.4

One round of the fix of Lemma 9.4 (`lem:algdownwlsemiconmult`) at a node `t` takes the list `A`
of the hyperedges of `t` below its parent at the start of the round, with labels `cls` that are
equal exactly for equal vertex sets; the class with label `c` has the vertex set `X c`. It goes
through `A` once. For the hyperedge `e = A[i]` with label `c`:

* if `c` is new, it remembers `e` as the hyperedge `g_c` of the class;
* otherwise, while `t` has degree more than `3`, it splits `t` by `{g_c, e}`, and the new
  hyperedge becomes `g_c`.

`ChainExact` is the state after `i` steps while no split was skipped: the hyperedges of `t` below
its parent are the `g_c` of the labels seen and the rest of `A`, the rest of `A` keeps its vertex
sets, and `V(g_c) ⊆ X c`, with equality unless `c` has two members and none is left. The steps
keep it (`ChainExact.first`, `ChainExact.split`), and every split is by two different hyperedges
below the parent with the vertex set `X c` (`ChainExact.pair`). At the end, a vertex set that
two hyperedges below the parent share lies strictly inside the vertex set of a class with two
members (`ChainExact.repeat_ssubset`), which bounds the rounds.
-/

@[expose] public section

namespace MinorDecomp

open SBDState

variable {G : HGraph ℕ ℕ}

/-- The label `c` is among the first `i`. -/
def MuSeen (cls : List ℕ) (i c : ℕ) : Prop := ∃ j < i, cls.getD j 0 = c

/-- The label `c` is at a place from `i` to `n - 1`. -/
def MuLater (cls : List ℕ) (n i c : ℕ) : Prop := ∃ j, i ≤ j ∧ j < n ∧ cls.getD j 0 = c

/-- The label `c` is at two places below `n`. -/
def MuTwo (cls : List ℕ) (n c : ℕ) : Prop :=
  ∃ j₁ j₂, j₁ < j₂ ∧ j₂ < n ∧ cls.getD j₁ 0 = c ∧ cls.getD j₂ 0 = c

lemma muSeen_succ {cls : List ℕ} {i c : ℕ} :
    MuSeen cls (i + 1) c ↔ MuSeen cls i c ∨ cls.getD i 0 = c := by
  constructor
  · rintro ⟨j, hj, hjc⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Or.inl ⟨j, hj, hjc⟩
    · exact Or.inr hjc
  · rintro (⟨j, hj, hjc⟩ | h)
    · exact ⟨j, by wr_omega, hjc⟩
    · exact ⟨i, by wr_omega, h⟩

/-- **The state of the chain after `i` steps**, with `g c = last c - 1` the hyperedge of the
class `c`. -/
structure ChainExact (S : SBDState) (t : ℕ) (A cls : List ℕ) (X : ℕ → Finset ℕ)
    (last : ℕ → ℕ) (i : ℕ) : Prop where
  arena : ∀ e, e ∈ S.childArena t ↔
    (∃ c, MuSeen cls i c ∧ e = last c - 1) ∨ ∃ j, i ≤ j ∧ j < A.length ∧ A.getD j 0 = e
  incA : ∀ j, i ≤ j → j < A.length → S.hg.toHGraph.inc (A.getD j 0) = X (cls.getD j 0)
  incG : ∀ c, MuSeen cls i c → S.hg.toHGraph.inc (last c - 1) ⊆ X c ∧
    (S.hg.toHGraph.inc (last c - 1) = X c ∨ (MuTwo cls A.length c ∧ ¬ MuLater cls A.length i c))
  injG : ∀ c c', MuSeen cls i c → MuSeen cls i c' → last c - 1 = last c' - 1 → c = c'
  neA : ∀ c, MuSeen cls i c → ∀ j, i ≤ j → j < A.length → last c - 1 ≠ A.getD j 0

/-- The hypotheses on the round: `A` is the list of the hyperedges of `t` below its parent at
the start, without repeats, and the labels give the vertex sets. -/
structure ChainStart (S0 : SBDState) (t : ℕ) (A cls : List ℕ) (X : ℕ → Finset ℕ) : Prop where
  nd : A.Nodup
  arena : ∀ e, e ∈ S0.childArena t ↔ e ∈ A
  incX : ∀ j < A.length, S0.hg.toHGraph.inc (A.getD j 0) = X (cls.getD j 0)
  injX : ∀ j < A.length, ∀ j' < A.length, X (cls.getD j 0) = X (cls.getD j' 0) →
    cls.getD j 0 = cls.getD j' 0

lemma ChainStart.init {S0 : SBDState} {t : ℕ} {A cls : List ℕ} {X : ℕ → Finset ℕ}
    (h : ChainStart S0 t A cls X) : ChainExact S0 t A cls X (fun _ => 0) 0 := by
  refine ⟨fun e => ?_, fun j _ hj => h.incX j hj, fun c ⟨j, hj, _⟩ => absurd hj (by wr_omega),
    fun c _ ⟨j, hj, _⟩ => absurd hj (by wr_omega), fun c ⟨j, hj, _⟩ => absurd hj (by wr_omega)⟩
  rw [h.arena e]
  constructor
  · intro he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    exact Or.inr ⟨j, Nat.zero_le _, hj, List.getD_eq_getElem _ _ hj⟩
  · rintro (⟨c, ⟨j, hj, _⟩, _⟩ | ⟨j, -, hj, rfl⟩)
    · wr_omega
    · rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

section Steps

variable {S0 S : SBDState} {t : ℕ} {A cls : List ℕ} {X : ℕ → Finset ℕ} {last : ℕ → ℕ} {i : ℕ}

lemma getD_ne_of_nodup {A : List ℕ} (hnd : A.Nodup) {j j' : ℕ} (hj : j < A.length)
    (hj' : j' < A.length) (hne : j ≠ j') : A.getD j 0 ≠ A.getD j' 0 := by
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
  intro h
  exact hne ((List.Nodup.getElem_inj_iff hnd).mp h)

/-- **A new label**: the hyperedge `A[i]` becomes the hyperedge of its class. -/
theorem ChainExact.first (hS : ChainStart S0 t A cls X) (h : ChainExact S t A cls X last i)
    (hi : i < A.length) (hnew : ¬ MuSeen cls i (cls.getD i 0)) :
    ChainExact S t A cls X (Function.update last (cls.getD i 0) (A.getD i 0 + 1)) (i + 1) := by
  wr_set c := cls.getD i 0 with hc
  have hlast : ∀ c', MuSeen cls i c' → Function.update last c (A.getD i 0 + 1) c' = last c' :=
    fun c' hc' => Function.update_of_ne (fun (e : c' = c) => hnew (e ▸ hc')) _ _
  have hlastc : Function.update last c (A.getD i 0 + 1) c - 1 = A.getD i 0 := by simp
  refine ⟨fun e => ?_, fun j hj hjn => h.incA j (by wr_omega) hjn, fun c' hc' => ?_,
    fun c₁ c₂ h₁ h₂ heq => ?_, fun c' hc' j hj hjn => ?_⟩
  · rw [h.arena e]
    constructor
    · rintro (⟨c', hc', rfl⟩ | ⟨j, hj, hjn, rfl⟩)
      · exact Or.inl ⟨c', muSeen_succ.mpr (Or.inl hc'), by rw [hlast c' hc']⟩
      · rcases Nat.lt_or_ge i j with hij | hij
        · exact Or.inr ⟨j, hij, hjn, rfl⟩
        · have : j = i := by wr_omega
          subst this
          exact Or.inl ⟨c, muSeen_succ.mpr (Or.inr rfl), hlastc.symm⟩
    · rintro (⟨c', hc', rfl⟩ | ⟨j, hj, hjn, rfl⟩)
      · rcases muSeen_succ.mp hc' with hc' | rfl
        · exact Or.inl ⟨c', hc', by rw [hlast c' hc']⟩
        · exact Or.inr ⟨i, le_rfl, hi, hlastc.symm⟩
      · exact Or.inr ⟨j, by wr_omega, hjn, rfl⟩
  · rcases muSeen_succ.mp hc' with hc' | rfl
    · rw [hlast c' hc']
      obtain ⟨h1, h2⟩ := h.incG c' hc'
      refine ⟨h1, h2.imp_right fun ⟨h3, h4⟩ => ⟨h3, fun ⟨j, hj, hjn, hjc⟩ => h4 ⟨j, by wr_omega, hjn, hjc⟩⟩⟩
    · rw [hlastc, h.incA i le_rfl hi]
      exact ⟨le_rfl, Or.inl rfl⟩
  · rcases muSeen_succ.mp h₁ with h₁ | rfl <;> rcases muSeen_succ.mp h₂ with h₂ | h₂
    · rw [hlast c₁ h₁, hlast c₂ h₂] at heq
      exact h.injG c₁ c₂ h₁ h₂ heq
    · rw [hlast c₁ h₁, ← h₂, hlastc] at heq
      exact absurd heq (h.neA c₁ h₁ i le_rfl hi)
    · rw [hlastc, hlast c₂ h₂] at heq
      exact absurd heq.symm (h.neA c₂ h₂ i le_rfl hi)
    · exact h₂
  · rcases muSeen_succ.mp hc' with hc' | rfl
    · rw [hlast c' hc']
      exact h.neA c' hc' j (by wr_omega) hjn
    · rw [hlastc]
      exact getD_ne_of_nodup hS.nd hi hjn (by wr_omega)

/-- **The pair of a split**: when the label `c` of `A[i]` was seen, `g_c` and `A[i]` are two
different hyperedges of `t` below its parent, both with the vertex set `X c`. -/
theorem ChainExact.pair (h : ChainExact S t A cls X last i) (hi : i < A.length)
    (hseen : MuSeen cls i (cls.getD i 0)) :
    last (cls.getD i 0) - 1 ∈ S.childArena t ∧ A.getD i 0 ∈ S.childArena t ∧
      last (cls.getD i 0) - 1 ≠ A.getD i 0 ∧
      S.hg.toHGraph.inc (last (cls.getD i 0) - 1) = X (cls.getD i 0) ∧
      S.hg.toHGraph.inc (A.getD i 0) = X (cls.getD i 0) := by
  refine ⟨(h.arena _).mpr (Or.inl ⟨_, hseen, rfl⟩), (h.arena _).mpr (Or.inr ⟨i, le_rfl, hi, rfl⟩),
    h.neA _ hseen i le_rfl hi, ?_, h.incA i le_rfl hi⟩
  obtain ⟨-, h2 | ⟨-, h3⟩⟩ := h.incG _ hseen
  · exact h2
  · exact absurd ⟨i, le_rfl, hi, rfl⟩ h3

/-- **A split by `{g_c, A[i]}`**: the new hyperedge becomes `g_c`. -/
theorem ChainExact.split (hS : ChainStart S0 t A cls X) (h : ChainExact S t A cls X last i)
    (hVA : S.ValidAdh G) {S' : SBDState} {mapOut : List ℕ} (hi : i < A.length)
    (hseen : MuSeen cls i (cls.getD i 0))
    (hSp : IsSplitState S S' t [last (cls.getD i 0) - 1, A.getD i 0] mapOut) :
    ChainExact S' t A cls X
      (Function.update last (cls.getD i 0) (S'.hTorsoE.getD (2 * S.teNext) 0 + 1)) (i + 1) := by
  classical
  have hV := hVA.1
  wr_set c := cls.getD i 0 with hc
  wr_set g := last c - 1 with hg
  wr_set e := A.getD i 0 with he_def
  wr_set g' := S'.hTorsoE.getD (2 * S.teNext) 0 with hg'
  wr_set last' := Function.update last c (g' + 1) with hlast'_def
  obtain ⟨hgA, heA, hge, hgX, heX⟩ := h.pair hi hseen
  have hCa : ∀ x ∈ [g, e], x ∈ S.childArena t := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hgA
    · exact heA
  have hmemC : ∀ x, x ∈ [g, e] ↔ x = g ∨ x = e := by simp
  have hlast : ∀ c', c' ≠ c → last' c' = last c' := fun c' hc' => Function.update_of_ne hc' _ _
  have hlastc : last' c - 1 = g' := by simp [hlast'_def]
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN hSp.t_int
  -- An old hyperedge of `t` below the parent outside `{g, e}` keeps its vertex set.
  have hkeep : ∀ x ∈ S.childArena t, x ∉ [g, e] →
      S'.hg.toHGraph.inc x = S.hg.toHGraph.inc x := by
    intro x hx hxC
    obtain ⟨hh, hhm, -, rfl, -⟩ := hV.mem_childArena tN ht hx
    exact hSp.inc_keep hV hhm hxC
  -- The seen labels other than `c` keep their hyperedges, which are not `g` or `e`.
  have hother : ∀ c', MuSeen cls i c' → c' ≠ c →
      last c' - 1 ∈ S.childArena t ∧ last c' - 1 ∉ [g, e] := by
    intro c' hc' hne
    refine ⟨(h.arena _).mpr (Or.inl ⟨c', hc', rfl⟩), ?_⟩
    rw [hmemC]
    rintro (h1 | h1)
    · exact hne (h.injG c' c hc' hseen h1)
    · exact h.neA c' hc' i le_rfl hi h1
  have hlaterA : ∀ j, i + 1 ≤ j → j < A.length →
      A.getD j 0 ∈ S.childArena t ∧ A.getD j 0 ∉ [g, e] := by
    intro j hj hjn
    refine ⟨(h.arena _).mpr (Or.inr ⟨j, by wr_omega, hjn, rfl⟩), ?_⟩
    rw [hmemC]
    rintro (h1 | h1)
    · exact h.neA c hseen j (by wr_omega) hjn h1.symm
    · exact getD_ne_of_nodup hS.nd hjn hi (by wr_omega) h1
  have hCX : ∀ x ∈ [g, e].toFinset, S.hg.toHGraph.inc x = X c := by
    intro x hx
    rcases (hmemC x).mp (List.mem_toFinset.mp hx) with rfl | rfl
    · exact hgX
    · exact heX
  have hnew_sub : S'.hg.toHGraph.inc g' ⊆ X c := by
    rw [hg', hSp.inc_new hV]; exact bd_sub_of_inc_eq hCX
  refine ⟨fun x => ?_, fun j hj hjn => ?_, fun c' hc' => ?_, fun c₁ c₂ h₁ h₂ heq => ?_,
    fun c' hc' j hj hjn => ?_⟩
  · -- The arena below the parent.
    rw [hSp.mem_childArena_iff hV hCa x, h.arena x, hmemC]
    constructor
    · rintro (rfl | ⟨(⟨c', hc', rfl⟩ | ⟨j, hj, hjn, rfl⟩), hxC⟩)
      · exact Or.inl ⟨c, muSeen_succ.mpr (Or.inr rfl), hlastc.symm⟩
      · have hne : c' ≠ c := fun e' => hxC (Or.inl (by rw [e']))
        exact Or.inl ⟨c', muSeen_succ.mpr (Or.inl hc'), by rw [hlast c' hne]⟩
      · have hji : j ≠ i := fun e' => hxC (Or.inr (by rw [e']))
        exact Or.inr ⟨j, by wr_omega, hjn, rfl⟩
    · rintro (⟨c', hc', rfl⟩ | ⟨j, hj, hjn, rfl⟩)
      · by_cases hcc : c' = c
        · subst hcc; exact Or.inl hlastc
        · rw [hlast c' hcc]
          have hs : MuSeen cls i c' := (muSeen_succ.mp hc').resolve_right (fun hh => hcc hh.symm)
          have ⟨h1, h2⟩ := hother c' hs hcc
          exact Or.inr ⟨Or.inl ⟨c', hs, rfl⟩, fun hh => h2 ((hmemC _).mpr hh)⟩
      · have ⟨h1, h2⟩ := hlaterA j hj hjn
        exact Or.inr ⟨Or.inr ⟨j, by wr_omega, hjn, rfl⟩, fun hh => h2 ((hmemC _).mpr hh)⟩
  · -- The rest of `A` keeps its vertex sets.
    have ⟨h1, h2⟩ := hlaterA j hj hjn
    rw [hkeep _ h1 h2]
    exact h.incA j (by wr_omega) hjn
  · -- The hyperedges of the classes.
    by_cases hcc : c' = c
    · subst hcc
      rw [hlastc]
      refine ⟨hnew_sub, ?_⟩
      by_cases hl : MuLater cls A.length (i + 1) c
      · left
        obtain ⟨j, hj, hjn, hjc⟩ := hl
        have ⟨h1, h2⟩ := hlaterA j hj hjn
        rw [hg', hSp.inc_new hV]
        have hCH : [g, e].toFinset ⊆ S.hg.toHGraph.edges := fun x hx =>
          hV.torsoEdge_mem tN ht (childArena_sub_torso (hCa x (List.mem_toFinset.mp hx)))
        refine bd_eq_of_inc_eq hCH hCX ⟨g, by simp⟩
          (hV.torsoEdge_mem tN ht (childArena_sub_torso h1))
          (fun hh => h2 (List.mem_toFinset.mp hh)) ?_
        rw [h.incA j (by wr_omega) hjn, hjc]
      · right
        obtain ⟨j₀, hj₀, hj₀c⟩ := hseen
        exact ⟨⟨j₀, i, hj₀, hi, hj₀c, rfl⟩, hl⟩
    · rw [hlast c' hcc]
      have hs : MuSeen cls i c' := (muSeen_succ.mp hc').resolve_right (fun hh => hcc hh.symm)
      have ⟨h1, h2⟩ := hother c' hs hcc
      rw [hkeep _ h1 h2]
      obtain ⟨h3, h4⟩ := h.incG c' hs
      refine ⟨h3, h4.imp_right fun ⟨h5, h6⟩ => ⟨h5, fun ⟨j, hj, hjn, hjc⟩ => ?_⟩⟩
      rcases Nat.lt_or_ge i j with hij | hij
      · exact h6 ⟨j, by wr_omega, hjn, hjc⟩
      · exact hcc (by rw [← hjc]; congr 1; wr_omega)
  · -- Distinct classes have distinct hyperedges.
    by_cases hc₁ : c₁ = c <;> by_cases hc₂ : c₂ = c
    · rw [hc₁, hc₂]
    · rw [hc₁, hlastc, hlast c₂ hc₂] at heq
      have hs : MuSeen cls i c₂ := (muSeen_succ.mp h₂).resolve_right (fun hh => hc₂ hh.symm)
      have ⟨h1, h2⟩ := hother c₂ hs hc₂
      exact absurd heq (hSp.new_ne_kept hV h1 h2)
    · rw [hc₂, hlastc, hlast c₁ hc₁] at heq
      have hs : MuSeen cls i c₁ := (muSeen_succ.mp h₁).resolve_right (fun hh => hc₁ hh.symm)
      have ⟨h1, h2⟩ := hother c₁ hs hc₁
      exact absurd heq.symm (hSp.new_ne_kept hV h1 h2)
    · rw [hlast c₁ hc₁, hlast c₂ hc₂] at heq
      have hs₁ : MuSeen cls i c₁ := (muSeen_succ.mp h₁).resolve_right (fun hh => hc₁ hh.symm)
      have hs₂ : MuSeen cls i c₂ := (muSeen_succ.mp h₂).resolve_right (fun hh => hc₂ hh.symm)
      exact h.injG c₁ c₂ hs₁ hs₂ heq
  · -- The hyperedges of the classes are not in the rest of `A`.
    have ⟨h1, h2⟩ := hlaterA j hj hjn
    by_cases hcc : c' = c
    · subst hcc
      rw [hlastc]
      exact hSp.new_ne_kept hV h1 h2
    · rw [hlast c' hcc]
      have hs : MuSeen cls i c' := (muSeen_succ.mp hc').resolve_right (fun hh => hcc hh.symm)
      exact h.neA c' hs j (by wr_omega) hjn

/-- **The end of a round**: if two different hyperedges of `t` below its parent share the vertex
set `Y`, then `Y ⊊ X c` for a label `c` with two members. -/
theorem ChainExact.repeat_ssubset (hS : ChainStart S0 t A cls X)
    (h : ChainExact S t A cls X last A.length) {e₁ e₂ : ℕ} (h₁ : e₁ ∈ S.childArena t)
    (h₂ : e₂ ∈ S.childArena t) (hne : e₁ ≠ e₂)
    (heq : S.hg.toHGraph.inc e₁ = S.hg.toHGraph.inc e₂) :
    ∃ c, MuTwo cls A.length c ∧ S.hg.toHGraph.inc e₁ ⊂ X c := by
  have hfin : ∀ x ∈ S.childArena t, ∃ c, MuSeen cls A.length c ∧ x = last c - 1 := by
    intro x hx
    rcases (h.arena x).mp hx with h1 | ⟨j, hj, hjn, -⟩
    · exact h1
    · wr_omega
  obtain ⟨c₁, hs₁, rfl⟩ := hfin e₁ h₁
  obtain ⟨c₂, hs₂, rfl⟩ := hfin e₂ h₂
  have hc : c₁ ≠ c₂ := fun hc => hne (by rw [hc])
  obtain ⟨hsub₁, hor₁⟩ := h.incG c₁ hs₁
  obtain ⟨hsub₂, hor₂⟩ := h.incG c₂ hs₂
  -- Two labels that were seen have different vertex sets.
  have hX : X c₁ ≠ X c₂ := by
    obtain ⟨j₁, hj₁, rfl⟩ := hs₁
    obtain ⟨j₂, hj₂, rfl⟩ := hs₂
    exact fun hh => hc (hS.injX j₁ hj₁ j₂ hj₂ hh)
  rcases hor₁ with hor₁ | ⟨htwo₁, -⟩
  · rcases hor₂ with hor₂ | ⟨htwo₂, -⟩
    · exact absurd (hor₁.symm.trans (heq.trans hor₂)) hX
    · refine ⟨c₂, htwo₂, Finset.ssubset_iff_subset_ne.mpr ⟨heq ▸ hsub₂, fun hh => hX ?_⟩⟩
      rw [← hor₁, hh]
  · by_cases hh : S.hg.toHGraph.inc (last c₁ - 1) = X c₁
    · -- `Y = X c₁`, so `Y ⊊ X c₂`, and `c₂` has two members.
      have hsub : S.hg.toHGraph.inc (last c₁ - 1) ⊆ X c₂ := heq ▸ hsub₂
      have hne2 : S.hg.toHGraph.inc (last c₁ - 1) ≠ X c₂ := fun h2 => hX (hh.symm.trans h2)
      rcases hor₂ with hor₂ | ⟨htwo₂, -⟩
      · exact absurd (heq.trans hor₂) hne2
      · exact ⟨c₂, htwo₂, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne2⟩⟩
    · exact ⟨c₁, htwo₁, Finset.ssubset_iff_subset_ne.mpr ⟨hsub₁, hh⟩⟩

end Steps

/-! ## The rounds -/

/-- Every vertex set that two different hyperedges of `t` below its parent share has fewer than
`m` vertices. With `m = 0`, the vertex sets below the parent are distinct. -/
def MuBelow (S : SBDState) (t m : ℕ) : Prop :=
  ∀ e₁ ∈ S.childArena t, ∀ e₂ ∈ S.childArena t, e₁ ≠ e₂ →
    S.hg.toHGraph.inc e₁ = S.hg.toHGraph.inc e₂ → (S.hg.toHGraph.inc e₁).card < m

lemma MuBelow.zero {S : SBDState} {t : ℕ} (h : MuBelow S t 0) :
    ∀ e₁ ∈ S.childArena t, ∀ e₂ ∈ S.childArena t,
      S.hg.toHGraph.inc e₁ = S.hg.toHGraph.inc e₂ → e₁ = e₂ := by
  intro e₁ h₁ e₂ h₂ heq
  by_contra hne
  exact absurd (h e₁ h₁ e₂ h₂ hne heq) (Nat.not_lt_zero _)

/-- At the start, the vertex sets have at most `adhsize` vertices. -/
lemma muBelow_adhSize {S : SBDState} (hVA : S.ValidAdh G) {t : ℕ} (htc : t < S.capN)
    (hta : S.nActive.getD t 0 = 1) (htl : S.nIsLeaf.getD t 0 = 0) :
    MuBelow S t (hVA.1.toSBD.adhSize + 1) := by
  intro e₁ h₁ _ _ _ _
  let tN : S.ActiveNode := ⟨t, htc, hta⟩
  have ht : 2 ≤ S.activeTree.degree tN := hVA.1.two_le_degree' tN htl
  have := inc_card_le_adhSize hVA tN ht (childArena_sub_torso h₁)
  wr_omega

/-- **One round lowers the bound**: a shared vertex set at the end of a round lies strictly inside
a vertex set that two hyperedges shared at the start. -/
theorem ChainExact.round_below {S0 S : SBDState} {t : ℕ} {A cls : List ℕ} {X : ℕ → Finset ℕ}
    {last : ℕ → ℕ} (hS : ChainStart S0 t A cls X) (h : ChainExact S t A cls X last A.length)
    {m : ℕ} (hm : MuBelow S0 t (m + 1)) : MuBelow S t m := by
  intro e₁ h₁ e₂ h₂ hne heq
  obtain ⟨c, ⟨j₁, j₂, hj, hj₂, hc₁, hc₂⟩, hss⟩ := h.repeat_ssubset hS h₁ h₂ hne heq
  have hj₁ : j₁ < A.length := by wr_omega
  have hX₁ := hS.incX j₁ hj₁
  have hX₂ := hS.incX j₂ hj₂
  rw [hc₁] at hX₁
  rw [hc₂] at hX₂
  have hm1 := hm (A.getD j₁ 0) ((hS.arena _).mpr (by
      rw [List.getD_eq_getElem _ _ hj₁]; exact List.getElem_mem hj₁))
    (A.getD j₂ 0) ((hS.arena _).mpr (by
      rw [List.getD_eq_getElem _ _ hj₂]; exact List.getElem_mem hj₂))
    (getD_ne_of_nodup hS.nd hj₁ hj₂ (by wr_omega)) (hX₁.trans hX₂.symm)
  rw [hX₁] at hm1
  have := Finset.card_lt_card hss
  wr_omega

/-! ## The facts that every split of the fix keeps -/

/-- The facts of the output of Lemma 9.4 that hold all along the fix: those of Lemma 9.2, and
the multiplicity bound at the nodes in `Done` and at the nodes from `N0` on. -/
structure MuGlob (G : HGraph ℕ ℕ) (k N0 : ℕ) (Done : ℕ → Prop) (S : SBDState) : Prop where
  va : S.ValidAdh G
  adh : ∀ hV : S.Valid G, hV.toSBD.adhSize ≤ 2 * k
  root_int : S.nIsLeaf.getD S.root 0 = 0
  unbr : ∀ x < S.capN, S.nActive.getD x 0 = 1 → S.nIsLeaf.getD x 0 = 0 →
    G.IsUnbreakableSet (2 * k) k (bagOf G S x)
  sic : ∀ x < S.capN, S.nActive.getD x 0 = 1 → x ≠ S.root →
    G.IsSemiInternallyConnected (downSide G S x)
  mult : ∀ x < S.capN, S.nActive.getD x 0 = 1 → S.nIsLeaf.getD x 0 = 0 → (Done x ∨ N0 ≤ x) →
    multOf G S x ≤ 3

/-- **A split of the fix keeps `MuGlob`**: a split of a node `t < N0` that is not done, by two
different hyperedges below its parent with one vertex set. -/
theorem MuGlob.split {k N0 : ℕ} {Done : ℕ → Prop} {S S' : SBDState} {t g e : ℕ}
    {mapOut : List ℕ} (hG : MuGlob G k N0 Done S) (hSp : IsSplitState S S' t [g, e] mapOut)
    (hVA' : S'.ValidAdh G) (hg : g ∈ S.childArena t) (he : e ∈ S.childArena t)
    (hX : S.hg.toHGraph.inc g = S.hg.toHGraph.inc e) (htd : ¬ Done t) (htN : t < N0)
    (hN : N0 ≤ S.nodeNext) : MuGlob G k N0 Done S' := by
  have hVA := hG.va
  have hV := hVA.1
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN hSp.t_int
  have hCa : ∀ x ∈ [g, e], x ∈ S.childArena t := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hg
    · exact he
  have hCX : ∀ x ∈ [g, e], S.hg.toHGraph.inc x = S.hg.toHGraph.inc g := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rfl
    · exact hX.symm
  have hroot : S'.root = S.root := hSp.root_eq
  have hrootN : S.root ≠ S.nodeNext := (hV.root_lt).ne
  have hcap : S'.capN = S.capN := hSp.capN_eq
  -- An old node of `S'` other than the new one is an old node of `S`.
  have hold : ∀ x, x ≠ S.nodeNext → S'.nActive.getD x 0 = 1 → S.nActive.getD x 0 = 1 :=
    fun x hx h => (hSp.nActive_other x hx).symm.trans h
  refine ⟨hVA', ?_, ?_, fun x hx hxa hxl => ?_, fun x hx hxa hxr => ?_,
    fun x hx hxa hxl hxd => ?_⟩
  · exact hSp.adh_le_of_inc_eq hVA hCX (hG.adh hV)
      ((inc_card_le_adhSize hVA tN ht (childArena_sub_torso hg)).trans (hG.adh hV))
  · rw [hroot, hSp.nIsLeaf_other _ hrootN]; exact hG.root_int
  · -- The bags only shrink.
    by_cases hxn : x = S.nodeNext
    · rw [hxn]
      exact (hG.unbr t hSp.t_lt hSp.t_act hSp.t_int).mono le_rfl le_rfl
        (hSp.bagOf_new_subset hVA)
    · by_cases hxt : x = t
      · rw [hxt]
        exact (hG.unbr t hSp.t_lt hSp.t_act hSp.t_int).mono le_rfl le_rfl (hSp.bagOf_t_subset hVA)
      · let xN' : S'.ActiveNode := ⟨x, hx, hxa⟩
        rw [(hSp.bagOf_other hVA xN' hxt hxn).1]
        exact hG.unbr x (hcap ▸ hx) (hold x hxn hxa) ((hSp.nIsLeaf_other x hxn).symm.trans hxl)
  · -- The sides.
    by_cases hxn : x = S.nodeNext
    · rw [hxn]
      refine hSp.side_sic_of_inc_eq hVA hCa hCX fun y hy => ?_
      obtain ⟨h1, h2, h3, -⟩ := hV.nbrOf_child tN ht (hCa y hy)
      exact hG.sic _ h1 h2 h3
    · let xN : S.ActiveNode := ⟨x, hcap ▸ hx, hold x hxn hxa⟩
      have hxr' : x ≠ S.root := by rw [← hroot]; exact hxr
      rw [hSp.downSide_eq hVA (hSp.C_below hV hCa) xN hxr']
      exact hG.sic x (hcap ▸ hx) (hold x hxn hxa) hxr'
  · -- The multiplicities.
    by_cases hxn : x = S.nodeNext
    · rw [hxn]; exact hSp.multOf_new_le hVA' rfl
    · have hxt : x ≠ t := by
        rintro rfl
        rcases hxd with h | h
        · exact htd h
        · wr_omega
      let xN' : S'.ActiveNode := ⟨x, hx, hxa⟩
      rw [(hSp.bagOf_other hVA xN' hxt hxn).2]
      exact hG.mult x (hcap ▸ hx) (hold x hxn hxa) ((hSp.nIsLeaf_other x hxn).symm.trans hxl) hxd

/-- `MuGlob` with every node done is the input of Lemma 9.9 (`DwHyp`). -/
theorem MuGlob.dwHyp {k N0 : ℕ} {Done : ℕ → Prop} {S : SBDState} (hG : MuGlob G k N0 Done S)
    (hk : 1 ≤ k) (hall : ∀ x < S.capN, S.nActive.getD x 0 = 1 → S.nIsLeaf.getD x 0 = 0 →
      Done x ∨ N0 ≤ x) : DwHyp G k S :=
  ⟨hk, hG.va, hG.adh, hG.root_int, fun x hx hxa hxl => hG.mult x hx hxa hxl (hall x hx hxa hxl),
    hG.unbr, hG.sic⟩

end MinorDecomp

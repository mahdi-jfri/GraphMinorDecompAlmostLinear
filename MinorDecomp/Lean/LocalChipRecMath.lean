module

public import MinorDecomp.Lean.LocalChipAppend
public import MinorDecomp.Lean.LocalChipViol
import MinorDecomp.Wram.FastArithHook

/-!
# The facts behind the recursion of Korhonen's Lemma 7.3

A call of the recursion on the lists `I` and `X` either finds a multiplicity violator or writes
a list `As` of output sets. `LcOutOk` says what the output must be:
* every output set `A` has `I ⊆ A ⊆ E(G)`, `|V(A)| ≤ s`, `X ⊆ bd(A)`, `λ(A) ≤ kB` and at most
  `T` hyperedges;
* every set `A` of `LcCond` (the sets that Lemma 7.3 must list) is an output set;
* there are at most `lcBound` output sets, the bound on the number of calls of the recursion
  tree in the proof of Lemma 7.3.

The lemmas `LcOutOk.of_verts`, `LcOutOk.of_card`, `LcOutOk.emit` and `LcOutOk.noemit` are the
cases of a call that do not recurse, and `LcOutOk.branch` combines the two recursive calls.

The cost of a call is `lcRecCost`: the work `220 · edgeSetWork(I)` of computing `bd(I)`, and
`lcNodeCost` for each node of the recursion tree. The node cost is `p · (s + 1)^{O(r)}` times a
polynomial in `s`, `kB` and `r`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-! ## The output records -/

/-- The words of the output records `[|A|, A]` of the sets `As`. -/
@[expose] def lcEnc (As : List (List ℕ)) : List ℕ :=
  As.flatMap fun A => A.length :: A

lemma lcEnc_append (As Bs : List (List ℕ)) : lcEnc (As ++ Bs) = lcEnc As ++ lcEnc Bs := by
  simp [lcEnc]

lemma lcEnc_single (A : List ℕ) : lcEnc [A] = A.length :: A := by simp [lcEnc]

lemma length_lcEnc_le {As : List (List ℕ)} {T : ℕ} (h : ∀ A ∈ As, A.length ≤ T) :
    (lcEnc As).length ≤ As.length * (T + 1) := by
  induction As with
  | nil => simp [lcEnc]
  | cons A As ih =>
    have h1 := h A (List.mem_cons_self ..)
    have h2 := ih fun B hB => h B (List.mem_cons_of_mem A hB)
    simp only [lcEnc, List.flatMap_cons, List.length_append, List.length_cons] at h2 ⊢
    have : (As.length + 1) * (T + 1) = As.length * (T + 1) + (T + 1) := by ring
    wr_omega

/-! ## The bound on the outputs -/

/-- The number `|V(I) \ bd(I)|` of inner vertices of `I`. -/
@[expose] def lcInner (G : HGraph ℕ ℕ) (I : List ℕ) : ℕ :=
  (G.edgeVerts I.toFinset \ G.bd I.toFinset).card

/-- The bound on the number of calls below the call on `I` and `X`. -/
@[expose] def lcBound (G : HGraph ℕ ℕ) (s kB : ℕ) (I X : List ℕ) : ℕ :=
  chipTreeMaxNodes (s + 1 - lcInner G I) (kB + 1 - X.length)

lemma lcInner_le (G : HGraph ℕ ℕ) (I : List ℕ) : lcInner G I ≤ (G.edgeVerts I.toFinset).card :=
  Finset.card_le_card Finset.sdiff_subset

/-- The facts that an output set has. -/
@[expose] def LcSound (G : HGraph ℕ ℕ) (s kB T : ℕ) (I X A : List ℕ) : Prop :=
  A.Nodup ∧ A.length ≤ T ∧ I.toFinset ⊆ A.toFinset ∧ A.toFinset ⊆ G.edges ∧
    (G.edgeVerts A.toFinset).card ≤ s ∧ X.toFinset ⊆ G.bd A.toFinset ∧ G.lam A.toFinset ≤ kB

/-- The output `As` of the call on `I` and `X` is right. -/
structure LcOutOk (G : HGraph ℕ ℕ) (s kB T : ℕ) (I X : List ℕ) (As : List (List ℕ)) : Prop where
  sound : ∀ A ∈ As, LcSound G s kB T I X A
  complete : ∀ A, LcCond G s kB I.toFinset X.toFinset A → ∃ B ∈ As, B.toFinset = A
  count : As.length ≤ lcBound G s kB I X

namespace LcOutOk

variable {G : HGraph ℕ ℕ} {s kB T : ℕ} {I X : List ℕ}

/-- When `|V(I)| > s`, there is nothing to list. -/
lemma of_verts (h : s < (G.edgeVerts I.toFinset).card) : LcOutOk G s kB T I X [] :=
  ⟨by simp, fun A hA => absurd hA.verts_le (by wr_omega), by simp⟩

/-- When `|X| > kB`, there is nothing to list. -/
lemma of_card (hX : X.Nodup) (h : kB < X.length) : LcOutOk G s kB T I X [] := by
  refine ⟨by simp, fun A hA => ?_, by simp⟩
  have := hA.card_le
  rw [List.toFinset_card_of_nodup hX] at this
  wr_omega

/-- When `bd(I) ⊆ X ⊆ bd(I)`, the only set to list is `I`. -/
lemma emit (hI : I.Nodup) (hIE : I.toFinset ⊆ G.edges) (hT : I.length ≤ T)
    (hs : (G.edgeVerts I.toFinset).card ≤ s) (hk : X.length ≤ kB)
    (hb : G.bd I.toFinset ⊆ X.toFinset) (hX : X.toFinset ⊆ G.bd I.toFinset) :
    LcOutOk G s kB T I X [I] := by
  refine ⟨fun A hA => ?_, fun A hA => ⟨I, List.mem_singleton_self _, (hA.eq_of_bd hb).symm⟩,
    by simpa [lcBound] using one_le_chipTreeMaxNodes _ _⟩
  rw [List.mem_singleton] at hA
  subst hA
  refine ⟨hI, hT, le_rfl, hIE, hs, hX, ?_⟩
  exact (Finset.card_le_card hb).trans (List.toFinset_card_le X) |>.trans hk

/-- When `bd(I) ⊆ X` but `X ⊄ bd(I)`, there is nothing to list. -/
lemma noemit (hb : G.bd I.toFinset ⊆ X.toFinset) (hX : ¬ X.toFinset ⊆ G.bd I.toFinset) :
    LcOutOk G s kB T I X [] := by
  refine ⟨by simp, fun A hA => ?_, by simp⟩
  have h := hA.eq_of_bd hb
  subst h
  exact absurd hA.2.2.2.1 hX

/-- **The two recursive calls**. The first call lists the sets with
`v ∈ bd(A)`, the second those with `inc(v) ⊆ A`. -/
lemma branch {v : ℕ} {As₁ As₂ : List (List ℕ)} (hs : (G.edgeVerts I.toFinset).card ≤ s)
    (hk : X.length ≤ kB) (hv : v ∈ G.bd I.toFinset) (hvX : v ∉ X)
    (h₁ : LcOutOk G s kB T I (X ++ [v]) As₁)
    (sound₂ : ∀ A ∈ As₂, LcSound G s kB T I X A)
    (complete₂ : ∀ A, LcCond G s kB (I.toFinset ∪ G.incEdges v) X.toFinset A →
      ∃ B ∈ As₂, B.toFinset = A)
    (count₂ : As₂.length ≤ chipTreeMaxNodes (s - lcInner G I) (kB + 1 - X.length)) :
    LcOutOk G s kB T I X (As₁ ++ As₂) := by
  have hXv : (X ++ [v]).toFinset = insert v X.toFinset := by
    ext x; simp
  refine ⟨fun A hA => ?_, fun A hA => ?_, ?_⟩
  · rcases List.mem_append.mp hA with h | h
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h₁.sound A h
      refine ⟨h1, h2, h3, h4, h5, ?_, h7⟩
      rw [hXv] at h6
      exact (Finset.subset_insert _ _).trans h6
    · exact sound₂ A h
  · rcases hA.branch hv (by simpa using hvX) with h | h
    · rw [← hXv] at h
      obtain ⟨B, hB, hBA⟩ := h₁.complete A h
      exact ⟨B, List.mem_append_left _ hB, hBA⟩
    · obtain ⟨B, hB, hBA⟩ := complete₂ A h
      exact ⟨B, List.mem_append_right _ hB, hBA⟩
  · have h1 := h₁.count
    unfold lcBound at h1 ⊢
    simp only [List.length_append, List.length_singleton] at h1 ⊢
    have hin := lcInner_le G I
    have hst := chipTreeMaxNodes_step (s - lcInner G I) (kB - X.length)
    rw [show s + 1 - lcInner G I = s - lcInner G I + 1 by wr_omega,
      show kB + 1 - (X.length + 1) = kB - X.length by wr_omega] at h1
    rw [show s + 1 - lcInner G I = s - lcInner G I + 1 by wr_omega,
      show kB + 1 - X.length = kB - X.length + 1 by wr_omega]
    rw [show kB + 1 - X.length = kB - X.length + 1 by wr_omega] at count₂
    wr_omega

/-- The second call on the list `I'` of `I ∪ inc(v)` gives the facts that `branch` needs. -/
lemma child₂ {v : ℕ} {I' : List ℕ} {As₂ : List (List ℕ)} (h : LcOutOk G s kB T I' X As₂)
    (hI' : I'.toFinset = I.toFinset ∪ G.incEdges v) (hlt : lcInner G I < lcInner G I') :
    (∀ A ∈ As₂, LcSound G s kB T I X A) ∧
    (∀ A, LcCond G s kB (I.toFinset ∪ G.incEdges v) X.toFinset A → ∃ B ∈ As₂, B.toFinset = A) ∧
    As₂.length ≤ chipTreeMaxNodes (s - lcInner G I) (kB + 1 - X.length) := by
  refine ⟨fun A hA => ?_, fun A hA => h.complete A (hI' ▸ hA), ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.sound A hA
    refine ⟨h1, h2, ?_, h4, h5, h6, h7⟩
    rw [hI'] at h3
    exact Finset.subset_union_left.trans h3
  · have hc := h.count
    unfold lcBound at hc
    exact hc.trans (chipTreeMaxNodes_mono (by wr_omega) le_rfl)

/-- When `|V(Q)| > s` for some `Q ⊆ inc(v)`, the second call has nothing to list. -/
lemma skip₂ {v : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ G.incEdges v)
    (hbig : s < (G.edgeVerts Q).card) :
    ∀ A, LcCond G s kB (I.toFinset ∪ G.incEdges v) X.toFinset A → ∃ B ∈ ([] : List (List ℕ)),
      B.toFinset = A := by
  intro A hA
  have h1 : Q ⊆ A := hQ.trans (Finset.subset_union_right.trans hA.1)
  have h2 := Finset.card_le_card (G.edgeVerts_mono h1)
  have h3 := hA.2.2.1
  wr_omega

end LcOutOk

/-! ## Costs -/

lemma edgeSetWork_le_of_rank {G : HGraph ℕ ℕ} {C : List ℕ} {r : ℕ}
    (hC : ∀ e ∈ C, (G.inc e).card ≤ r) : edgeSetWork G C ≤ C.length * (r + 1) + 1 := by
  unfold edgeSetWork
  induction C with
  | nil => simp
  | cons e C ih =>
    have h1 := hC e (List.mem_cons_self ..)
    have h2 := ih fun x hx => hC x (List.mem_cons_of_mem e hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    rw [Nat.succ_mul]
    wr_omega

private lemma lcWork_le_of_rank {G : HGraph ℕ ℕ} {C : List ℕ} {r c : ℕ}
    (hC : ∀ e ∈ C, (G.inc e).card ≤ r) : lcWork G C c ≤ C.length * (60 * r + c) := by
  unfold lcWork
  induction C with
  | nil => simp
  | cons e C ih =>
    have h1 := hC e (List.mem_cons_self ..)
    have h2 := ih fun x hx => hC x (List.mem_cons_of_mem e hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    wr_nlinarith

/-- A bound on the cost of the violator search on `T + 1` hyperedges of rank at most `r`. -/
@[expose] def lcViolBound (T s r p : ℕ) : ℕ :=
  220 * ((T + 1) * (r + 1) + 1) + 80 * s + 17 * (T + 1) + 17 * p +
    r * (2 * ((T + 1) * (60 * r + 120)) + 40 * (s + 1) + 150) + 530

lemma lcViolCost_le {G : HGraph ℕ ℕ} {Q : List ℕ} {s r p T : ℕ}
    (hQ : ∀ e ∈ Q, (G.inc e).card ≤ r) (hl : Q.length = T + 1) :
    lcViolCost G Q s r p ≤ lcViolBound T s r p := by
  have h1 := edgeSetWork_le_of_rank hQ
  have h2 := lcWork_le_of_rank (c := 120) hQ
  rw [hl] at h1 h2
  unfold lcViolCost lcRoundsCost lcViolBound
  rw [hl]
  have h3 : r * (2 * lcWork G Q 120 + 40 * (s + 1) + 150) ≤
      r * (2 * ((T + 1) * (60 * r + 120)) + 40 * (s + 1) + 150) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  wr_omega

/-- The cost of one node of the recursion tree, without the work on `bd(I)` of the node. -/
@[expose] def lcNodeCost (s kB r p T : ℕ) : ℕ :=
  2 * lcViolBound T s r p + s * (30 * kB + 80) + kB * (30 * s + 80) + 300 * T +
    220 * (3 * (T * (r + 1)) + 2) + 1500

/-- The cost of the call on `I` and `X`. -/
@[expose] def lcRecCost (G : HGraph ℕ ℕ) (I X : List ℕ) (s kB r p T : ℕ) : ℕ :=
  220 * edgeSetWork G I + lcBound G s kB I X * lcNodeCost s kB r p T

end MinorDecomp

module

public import MinorDecomp.Lean.LocalKWLWalk
import MinorDecomp.Wram.FastArithHook

/-!
# Collecting `inc(X) \ A` (for Korhonen's Lemma 7.4)

For a guessed set `X ⊆ bd(A)`, the proof of Lemma 7.4 needs the
set `inc(X) \ A` (`kwInc`), which must lie in `B₁`. The program `kwCollect` builds a list `I` of
it, one vertex `v ∈ X` at a time. The marks of `A` and of `I` are kept in a mark array, and
`kwStep` walks at most `cap = |A| + T + 1` slots at `v` (`kwWalk`), appends the unmarked
hyperedges and marks them. If the walk stops early, then at least `T + 1 - |I|` of the slots
held new hyperedges, since at most `|A| + |I|` of them are marked (`kwNew_long`). So the list
has more than `T` hyperedges, and the program stops. In the end the marks of `I` are cleared.

Post (`KwColl`): `I` lists distinct hyperedges of `inc(X) \ A`, and all of them when
`|I| ≤ T`. This is the paper's test "`|inc(v) \ A| > p (s + 1)^{rank(G)}`" for all `v ∈ X` at
once: when `|I| > T`, the caller looks for a violator in `I`. The cost is
`O(|X| (|A| + T + 1))`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-! ## Marks and the new hyperedges -/

/-- The set `inc(X) \ A`: the hyperedges outside `A` at a vertex of `X`. -/
@[expose] def kwInc (G : HGraph ℕ ℕ) (X A : Finset ℕ) : Finset ℕ := X.biUnion G.incEdges \ A

private lemma mem_kwInc {G : HGraph ℕ ℕ} {X A : Finset ℕ} {e : ℕ} :
    e ∈ kwInc G X A ↔ (∃ v ∈ X, e ∈ G.incEdges v) ∧ e ∉ A := by
  simp [kwInc]

lemma kwInc_subset_edges (G : HGraph ℕ ℕ) (X A : Finset ℕ) : kwInc G X A ⊆ G.edges := by
  intro e he
  obtain ⟨⟨v, -, hv⟩, -⟩ := mem_kwInc.mp he
  exact (Finset.mem_filter.mp hv).1

private lemma lcMarks_append (em as bs : List ℕ) (val : ℕ) :
    lcMarks em (as ++ bs) val = lcMarks (lcMarks em as val) bs val := by
  simp [lcMarks, List.foldl_append]

private lemma kw_ext_getD {l₁ l₂ : List ℕ} (hl : l₁.length = l₂.length)
    (h : ∀ i, l₁.getD i 0 = l₂.getD i 0) : l₁ = l₂ :=
  List.ext_getElem hl fun i h1 h2 => by
    have := h i
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- Clearing the marks of `I` leaves the marks of `A`, when `I` and `A` are disjoint. -/
lemma lcMarks_unmark {n : ℕ} {A I : List ℕ} (hAI : ∀ e ∈ I, e ∉ A)
    (hlt : ∀ e ∈ A ++ I, e < n) :
    lcMarks (lcMarks (List.replicate n 0) (A ++ I) 1) I 0 = lcMarks (List.replicate n 0) A 1 := by
  have hl1 : ∀ e ∈ A ++ I, e < (List.replicate n 0).length := by simpa using hlt
  have hl2 : ∀ e ∈ I, e < (lcMarks (List.replicate n 0) (A ++ I) 1).length := by
    intro e he; rw [length_lcMarks, List.length_replicate]; exact hlt e (by simp [he])
  have hl3 : ∀ e ∈ A, e < (List.replicate n 0).length := by
    intro e he; simpa using hlt e (by simp [he])
  refine kw_ext_getD (by simp [length_lcMarks]) fun e => ?_
  rw [getD_lcMarks hl2, getD_lcMarks hl1, getD_lcMarks hl3]
  by_cases hI : e ∈ I
  · have hA : e ∉ A := hAI e hI
    simp [hI, hA]
  · by_cases hA : e ∈ A
    · simp [hI, hA]
    · simp [hI, hA]

variable {S : HGState} {v : ℕ}

private lemma kwNew_nodup (hV : S.Valid) (hv : v < S.capV) (cap : ℕ) (M : List ℕ) :
    (kwNew S v cap M).Nodup :=
  (((hV.vEdges_spec hv).1).sublist (List.take_sublist _ _)).filter _

private lemma mem_kwNew (hV : S.Valid) (hv : v < S.capV) {cap : ℕ} {M : List ℕ} {e : ℕ}
    (he : e ∈ kwNew S v cap M) : e ∈ S.toHGraph.incEdges v ∧ e ∉ M := by
  unfold kwNew at he
  rw [List.mem_filter] at he
  refine ⟨?_, by simpa using he.2⟩
  rw [← (hV.vEdges_spec hv).2]
  exact List.mem_toFinset.mpr (List.mem_of_mem_take he.1)

/-- When the walk sees all slots at `v`, it appends all of `inc(v) \ M`. -/
private lemma kwNew_full (hV : S.Valid) (hv : v < S.capV) {cap : ℕ} {M : List ℕ}
    (hc : (S.vEdges v).length ≤ cap) :
    (kwNew S v cap M).toFinset = S.toHGraph.incEdges v \ M.toFinset := by
  ext e
  rw [← (hV.vEdges_spec hv).2]
  simp [kwNew, List.take_of_length_le hc]

/-- When the walk stops early, at most `|M|` of the `cap` slots were marked. -/
private lemma kwNew_long (hV : S.Valid) (hv : v < S.capV) {cap : ℕ} {M : List ℕ}
    (hc : cap ≤ (S.vEdges v).length) : cap ≤ M.length + (kwNew S v cap M).length := by
  have hnd := ((hV.vEdges_spec hv).1).sublist (List.take_sublist cap (S.vEdges v))
  obtain ⟨Lt, hLt⟩ : ∃ Lt, Lt = (S.vEdges v).take cap := ⟨_, rfl⟩
  rw [← hLt] at hnd
  have hL : Lt.length = cap := by rw [hLt]; exact List.length_take_of_le hc
  have h1 := List.length_eq_length_filter_add (fun e => decide (e ∈ M)) (l := Lt)
  have h2 : (Lt.filter fun e => decide (e ∈ M)).length ≤ M.length := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    refine (Finset.card_le_card fun x hx => ?_).trans (List.toFinset_card_le M)
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
    exact List.mem_toFinset.mpr hx.2
  have h3 : (Lt.filter fun e => !decide (e ∈ M)) = kwNew S v cap M := by
    rw [kwNew, ← hLt]; simp
  rw [h3] at h1
  wr_omega

/-! ## One vertex: walk and mark -/

wram_def kwStep (walkP markP : ℕ) (descP, v, emP, iP, len, cap) {
  old := len
  len := walkP(descP, v, emP, iP, len, cap)
  n := len - old
  q := iP + old
  y := markP(emP, q, n, 1)
  return len
}

/-- `kwStep` appends `kwNew S v cap M` to the list of `I` and adds its marks. -/
@[expose] def kwStepSpec (w : ℕ) : Spec (HGLayout × HGState × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := (kwWalkSpec w).pre
  post := fun (L, S, v, M, I, rest, cap) args r => ⨆ (emP : ℕ) (iP : ℕ),
    ⌜args = [L.descP, v, emP, iP, I.length, cap] ∧ r = I.length + (kwNew S v cap M).length⌝ *
    hgAssn L S * Assn.list emP (lcMarks (List.replicate S.capE 0) (M ++ kwNew S v cap M) 1) *
    Assn.list iP (I ++ kwNew S v cap M ++ rest.drop (kwNew S v cap M).length)

theorem kwStep_meets {w : ℕ} {p : Program} {f walkP markP : ℕ}
    (hp : p.procs[f]? = some (kwStep walkP markP))
    (hwalk : Meets w p walkP ((kwWalkSpec w).withCost fun x _ => 60 * x.2.2.2.2.2.2 + 60))
    (hmark : Meets w p markP ((lcMarkListSpec w).withCost fun x _ => 22 * x.2.2.1 + 15)) :
    Meets w p f ((kwStepSpec w).withCost fun x _ => 90 * x.2.2.2.2.2.2 + 100) := by
  sep_enter ⟨L, S, v, M, I, rest, cap⟩ with hV hv hME hcap hcr hw hdesc hvH hiE hviN hiP
  sep_step
  sep_step from (L, S, v, M, I, rest, cap)
  obtain ⟨N, hN⟩ : ∃ N, N = kwNew S v cap M := ⟨_, rfl⟩
  rw [← hN] at hlen ⊢
  have hNl : N.length ≤ cap := by rw [hN]; exact length_kwNew_le S v cap M
  sep_step
  sep_step
  obtain rfl : n = N.length := by wr_omega
  have hNE : ∀ e ∈ N, e < S.capE := fun e he => by
    rw [hN] at he
    exact hV.vEdges_lt hv (List.mem_of_mem_take (List.mem_filter.mp he).1)
  sep_apply (show Assn.list iP (I ++ N ++ rest.drop N.length) =
    Assn.list iP I * Assn.list (iP + I.length) (N ++ rest.drop N.length) by
      rw [List.append_assoc, Assn.list_append])
  have hq' : q = iP + I.length := by wr_omega
  subst hq'
  have hNt : (N ++ rest.drop N.length).take N.length = N := List.take_left' rfl
  have hside : ∀ e ∈ (N ++ rest.drop N.length).take N.length,
      e < (lcMarks (List.replicate S.capE 0) M 1).length := by
    rw [hNt, length_lcMarks, List.length_replicate]; exact hNE
  sep_step from (lcMarks (List.replicate S.capE 0) M 1, N ++ rest.drop N.length, N.length, 1)
  rw [← lcMarks_append]
  sep_apply (Assn.list_append iP I (N ++ rest.drop N.length)).symm
  rw [← List.append_assoc]
  subst hN
  sep_run

/-! ## The loop over `X` -/

/-- What `kwCollect` gives: a list `I` of distinct hyperedges of `inc(X) \ A`, which is all of
`inc(X) \ A` when `|I| ≤ T`. -/
structure KwColl (G : HGraph ℕ ℕ) (A X : List ℕ) (T : ℕ) (I : List ℕ) : Prop where
  nodup : I.Nodup
  sub : I.toFinset ⊆ kwInc G X.toFinset A.toFinset
  full : I.length ≤ T → I.toFinset = kwInc G X.toFinset A.toFinset
  len : I.length ≤ A.length + 2 * T + 1

/-- The fact kept by the loop of `kwCollect` after the first `j` vertices of `X`. -/
structure KwCollInv (G : HGraph ℕ ℕ) (A X : List ℕ) (T j : ℕ) (I : List ℕ) : Prop where
  nodup : I.Nodup
  sub : I.toFinset ⊆ kwInc G X.toFinset A.toFinset
  full : I.length ≤ T → I.toFinset = kwInc G (X.take j).toFinset A.toFinset
  jle : j ≤ X.length
  run : j < X.length → I.length ≤ T
  len : I.length ≤ A.length + 2 * T + 1

private lemma kwCollInv_init (G : HGraph ℕ ℕ) (A X : List ℕ) (T : ℕ) : KwCollInv G A X T 0 [] where
  nodup := List.nodup_nil
  sub := by simp
  full _ := by simp [kwInc]
  jle := Nat.zero_le _
  run _ := Nat.zero_le _
  len := Nat.zero_le _

/-- One turn of the loop of `kwCollect`. -/
private lemma kwCollInv_step (hV : S.Valid) {A X I : List ℕ} {T j : ℕ}
    (hinv : KwCollInv S.toHGraph A X T j I) (hj : j < X.length) (hv : X[j] < S.capV) :
    KwCollInv S.toHGraph A X T (if T < (I ++ kwNew S X[j] (A.length + T + 1) (A ++ I)).length
      then X.length else j + 1) (I ++ kwNew S X[j] (A.length + T + 1) (A ++ I)) := by
  obtain ⟨hnd, hsub, hfull, hjle, hrun, hlen⟩ := hinv
  have hIT := hrun hj
  obtain ⟨N, hN⟩ : ∃ N, N = kwNew S X[j] (A.length + T + 1) (A ++ I) := ⟨_, rfl⟩
  rw [← hN]
  have hNd : N.Nodup := hN ▸ kwNew_nodup hV hv _ _
  have hNm : ∀ e ∈ N, e ∈ S.toHGraph.incEdges X[j] ∧ e ∉ A ++ I := fun e he =>
    mem_kwNew hV hv (hN ▸ he)
  have hNl : N.length ≤ A.length + T + 1 := hN ▸ length_kwNew_le _ _ _ _
  have hXj : X[j] ∈ X.toFinset := List.mem_toFinset.mpr (List.getElem_mem hj)
  have hsub' : (I ++ N).toFinset ⊆ kwInc S.toHGraph X.toFinset A.toFinset := by
    intro e he
    rw [List.toFinset_append, Finset.mem_union] at he
    rcases he with he | he
    · exact hsub he
    · obtain ⟨h1, h2⟩ := hNm e (List.mem_toFinset.mp he)
      exact mem_kwInc.mpr ⟨⟨X[j], hXj, h1⟩, fun h => h2 (by simp [List.mem_toFinset.mp h])⟩
  have hlen' : (I ++ N).length ≤ A.length + 2 * T + 1 := by simp; wr_omega
  have hnd' : (I ++ N).Nodup := List.nodup_append.mpr ⟨hnd, hNd, fun a ha b hb hab => by
    subst hab; exact (hNm a hb).2 (by simp [ha])⟩
  split_ifs with hT
  · exact ⟨hnd', hsub', fun h => absurd h (by wr_omega), le_rfl, fun h => absurd h (lt_irrefl _),
      hlen'⟩
  · have hT' : (I ++ N).length ≤ T := by wr_omega
    refine ⟨hnd', hsub', fun _ => ?_, hj, fun _ => hT', hlen'⟩
    have hdeg : (S.vEdges X[j]).length ≤ A.length + T + 1 := by
      by_contra hc
      have := kwNew_long hV hv (M := A ++ I) (le_of_lt (not_le.mp hc))
      rw [← hN] at this
      simp at this hT'
      wr_omega
    have hNf : N.toFinset = S.toHGraph.incEdges X[j] \ (A ++ I).toFinset :=
      hN ▸ kwNew_full hV hv hdeg
    have hIf := hfull hIT
    have htk := List.take_succ_eq_append_getElem hj
    have htk_sub : ∀ u ∈ (X.take j).toFinset, u ∈ (X.take (j + 1)).toFinset := fun u hu => by
      rw [htk, List.toFinset_append]; exact Finset.mem_union_left _ hu
    have hXj1 : X[j] ∈ (X.take (j + 1)).toFinset := by
      rw [htk, List.toFinset_append]; exact Finset.mem_union_right _ (by simp)
    have htk_cases : ∀ u ∈ (X.take (j + 1)).toFinset, u ∈ (X.take j).toFinset ∨ u = X[j] := by
      intro u hu
      rw [htk, List.toFinset_append, Finset.mem_union] at hu
      rcases hu with hu | hu
      · exact Or.inl hu
      · exact Or.inr (by simpa using hu)
    apply Finset.ext
    intro e
    rw [List.toFinset_append, Finset.mem_union, hNf, hIf]
    constructor
    · rintro (he | he)
      · obtain ⟨⟨u, hu, hue⟩, hA⟩ := mem_kwInc.mp he
        exact mem_kwInc.mpr ⟨⟨u, htk_sub u hu, hue⟩, hA⟩
      · obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
        exact mem_kwInc.mpr ⟨⟨X[j], hXj1, he1⟩, fun h => he2 (List.mem_toFinset.mpr
          (List.mem_append_left _ (List.mem_toFinset.mp h)))⟩
    · intro he
      obtain ⟨⟨u, hu, hue⟩, hA⟩ := mem_kwInc.mp he
      rcases htk_cases u hu with hu | rfl
      · exact Or.inl (mem_kwInc.mpr ⟨⟨u, hu, hue⟩, hA⟩)
      · by_cases hI : e ∈ kwInc S.toHGraph (X.take j).toFinset A.toFinset
        · exact Or.inl hI
        · refine Or.inr (Finset.mem_sdiff.mpr ⟨hue, fun h => ?_⟩)
          rcases List.mem_append.mp (List.mem_toFinset.mp h) with h | h
          · exact hA (List.mem_toFinset.mpr h)
          · exact hI (by rw [← hIf]; exact List.mem_toFinset.mpr h)

wram_def kwCollect (stepP markP : ℕ) (descP, xsP, xLen, emP, iP, aLen, T) {
  cap := aLen + T + 1
  len := 0
  j := 0
  while j < xLen {
    v := mem[xsP + j]
    len := stepP(descP, v, emP, iP, len, cap)
    if T < len {
      j := xLen
    } else {
      j := j + 1
    }
  }
  y := markP(emP, iP, len, 0)
  return len
}

/-- **Collecting `inc(X) \ A`.** The mark array holds the marks of `A` before and after. -/
@[expose] def kwCollectSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (L, S, A, X, buf, T) args => ⨆ (xsP : ℕ) (emP : ℕ) (iP : ℕ),
    ⌜args = [L.descP, xsP, X.length, emP, iP, A.length, T] ∧ S.Valid ∧
      (∀ v ∈ X, v < S.capV) ∧ (∀ e ∈ A, e < S.capE) ∧ A.length + 2 * T + 1 ≤ buf.length ∧
      buf.length + 1 < 2 ^ w ∧ A.length + T + 2 < 2 ^ w ∧ X.length + 1 < 2 ^ w ∧
      L.descP + 13 < 2 ^ w ∧ L.vIncHeadP + S.capV < 2 ^ w ∧ L.incEP + S.capI < 2 ^ w ∧
      L.viNextP + S.capI < 2 ^ w ∧ iP + buf.length < 2 ^ w ∧ xsP + X.length < 2 ^ w⌝ *
    hgAssn L S * Assn.list xsP X * Assn.list emP (lcMarks (List.replicate S.capE 0) A 1) *
    Assn.list iP buf
  post := fun (L, S, A, X, buf, T) args r => ⨆ (xsP : ℕ) (emP : ℕ) (iP : ℕ) (I : List ℕ),
    ⌜args = [L.descP, xsP, X.length, emP, iP, A.length, T] ∧ r = I.length ∧
      KwColl S.toHGraph A X T I⌝ *
    hgAssn L S * Assn.list xsP X * Assn.list emP (lcMarks (List.replicate S.capE 0) A 1) *
    Assn.list iP (I ++ buf.drop I.length)

/-- The cost of `kwCollect`. -/
@[expose] def kwCollectCost (a x T : ℕ) : ℕ := x * (90 * (a + T + 1) + 150) + 22 * (a + 2 * T + 1) + 100

set_option maxHeartbeats 1000000 in
theorem kwCollect_meets {w : ℕ} {p : Program} {f stepP markP : ℕ}
    (hp : p.procs[f]? = some (kwCollect stepP markP))
    (hstep : Meets w p stepP ((kwStepSpec w).withCost fun x _ => 90 * x.2.2.2.2.2.2 + 100))
    (hmark : Meets w p markP ((lcMarkListSpec w).withCost fun x _ => 22 * x.2.2.1 + 15)) :
    Meets w p f ((kwCollectSpec w).withCost fun x _ =>
      kwCollectCost x.2.2.1.length x.2.2.2.1.length x.2.2.2.2.2) := by
  sep_enter ⟨L, S, A, X, buf, T⟩ with hV hX hA hbuf hwb hwa hwx hdesc hvH hiE hviN hiP hxsP
  sep_step; sep_step; sep_step
  have hinit := kwCollInv_init S.toHGraph A X T
  obtain ⟨K, hK⟩ : ∃ K, K = 90 * (A.length + T + 1) + 150 := ⟨_, rfl⟩
  have hcost0 : (kwCollectCost A.length X.length T : ℤ) =
      ((X.length : ℤ) - ((0 : ℕ) : ℤ)) * K + (22 * (A.length + 2 * T + 1) + 60 : ℕ) + 40 := by
    unfold kwCollectCost; rw [hK]; push_cast; ring
  -- Registers: [descP, xsP, xLen, emP, iP, aLen, T, cap, len, j, v, y]
  sep_while (fun (q : ℕ × List ℕ × ℕ) =>
    (⟨[L.descP, xsP, X.length, emP, iP, A.length, T, A.length + T + 1, q.2.1.length, q.1,
       q.2.2, 0],
      KwCollInv S.toHGraph A X T q.1 q.2.1,
      (X.length - q.1) * K + (22 * (A.length + 2 * T + 1) + 60 : ℕ),
      [hgAssn L S, Assn.list xsP X,
        Assn.list emP (lcMarks (List.replicate S.capE 0) (A ++ q.2.1) 1),
        Assn.list iP (q.2.1 ++ buf.drop q.2.1.length)]⟩ : SInv))
    (fun q => X.length - q.1)
    from (0, [], 0)
    with ⟨j, I, v₀⟩
  · have hj : j < X.length := by wr_omega
    have hIT := hinv.run hj
    have hvX : X[j] < S.capV := hX _ (List.getElem_mem hj)
    sep_step
    have hIE : ∀ e ∈ A ++ I, e < S.capE := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact hA e h
      · exact lt_of_lt_of_le (hV.mem_edges_iff.mp (kwInc_subset_edges _ _ _
          (hinv.sub (List.mem_toFinset.mpr h)))).1 hV.edgeNext_le
    have hc1 : 1 ≤ A.length + T + 1 := by wr_omega
    have hc2 : A.length + T + 1 ≤ (buf.drop I.length).length := by simp; wr_omega
    have hc3 : I.length + (buf.drop I.length).length + 1 < 2 ^ w := by simp; wr_omega
    have hc4 : iP + (I.length + (buf.drop I.length).length) < 2 ^ w := by simp; wr_omega
    sep_step from (L, S, X[j], A ++ I, I, buf.drop I.length, A.length + T + 1)
    have hstep' := kwCollInv_step hV hinv hj hvX
    sep_apply (show Assn.list iP (I ++ kwNew S X[j] (A.length + T + 1) (A ++ I) ++
        (buf.drop I.length).drop (kwNew S X[j] (A.length + T + 1) (A ++ I)).length) =
      Assn.list iP ((I ++ kwNew S X[j] (A.length + T + 1) (A ++ I)) ++
        buf.drop (I ++ kwNew S X[j] (A.length + T + 1) (A ++ I)).length) by
          simp [List.drop_drop, Nat.add_comm])
    sep_apply (show Assn.list emP (lcMarks (List.replicate S.capE 0)
        (A ++ I ++ kwNew S X[j] (A.length + T + 1) (A ++ I)) 1) =
      Assn.list emP (lcMarks (List.replicate S.capE 0)
        (A ++ (I ++ kwNew S X[j] (A.length + T + 1) (A ++ I))) 1) by
          rw [List.append_assoc])
    have hNl := length_kwNew_le S X[j] (A.length + T + 1) (A ++ I)
    have e1 : ((X.length : ℤ) - (j : ℤ)) * (K : ℤ) =
        (K : ℤ) + ((X.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * (K : ℤ) := by push_cast; ring
    have e0 : ((X.length : ℤ) - (X.length : ℤ)) * (K : ℤ) = 0 := by ring
    have hnn : 0 ≤ ((X.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * (K : ℤ) :=
      mul_nonneg (by push_cast; wr_omega) (by positivity)
    sep_step
    · sep_step
      have hc : T < (I ++ kwNew S X[j] (A.length + T + 1) (A ++ I)).length := by simp; wr_omega
      simp only [hc, ↓reduceIte] at hstep'
      all_goals exact hstep'
    · sep_step
      have hc : ¬ T < (I ++ kwNew S X[j] (A.length + T + 1) (A ++ I)).length := by simp; wr_omega
      simp only [hc, ↓reduceIte] at hstep'
      all_goals exact hstep'
  · have hjX : j = X.length := by have := hinv.jle; wr_omega
    subst hjX
    obtain ⟨hnd, hsub, hfull, -, -, hlen⟩ := hinv
    rw [List.take_length] at hfull
    have hIA : ∀ e ∈ I, e ∉ A := fun e he h =>
      (mem_kwInc.mp (hsub (List.mem_toFinset.mpr he))).2 (List.mem_toFinset.mpr h)
    have hIE : ∀ e ∈ A ++ I, e < S.capE := by
      intro e he
      rcases List.mem_append.mp he with h | h
      · exact hA e h
      · exact lt_of_lt_of_le (hV.mem_edges_iff.mp (kwInc_subset_edges _ _ _
          (hsub (List.mem_toFinset.mpr h)))).1 hV.edgeNext_le
    have hIt : (I ++ buf.drop I.length).take I.length = I := List.take_left' rfl
    have hs1 : I.length ≤ (I ++ buf.drop I.length).length := by simp
    have hs2 : ∀ e ∈ (I ++ buf.drop I.length).take I.length,
        e < (lcMarks (List.replicate S.capE 0) (A ++ I) 1).length := by
      rw [hIt, length_lcMarks, List.length_replicate]
      exact fun e he => hIE e (List.mem_append_right _ he)
    sep_step from (lcMarks (List.replicate S.capE 0) (A ++ I) 1, I ++ buf.drop I.length,
      I.length, 0)
    rw [hIt, lcMarks_unmark hIA hIE]
    have e0 : ((X.length : ℤ) - (X.length : ℤ)) * (K : ℤ) = 0 := by ring
    sep_run
    all_goals exact ⟨hnd, hsub, hfull, hlen⟩

end MinorDecomp

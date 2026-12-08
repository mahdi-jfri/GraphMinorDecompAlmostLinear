module

public import MinorDecomp.Surface.Support
public import MinorDecomp.Surface.Words
public import MinorDecomp.Nest.Lemma105
public import MinorDecomp.Nest.KTW46
public import MinorDecomp.Nest.Lemma104
import MinorDecomp.Wram.FastArithHook

/-!
# A miss permits the fill

The proof of Lemma 10.1 (`lem:r5g-local`) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026): "If the chosen `T`
radial paths supported `B` disjoint crossing pairs by `C_T`, the next `4p² + 1` cycles and Lemma
10.5 would give a width-`r` letter by `C_{T+1}`, since `K_p` contains `H`. Read the ends starting at
the first test radial path. There are `k ≤ 2r` paths and `T ≥ 8r` test radial paths. Move the
matching to the first `2k` of them by the endpoint rotation in Section 10.4, using `C_{T+2}` as its
first cycle. [...] They would have given a hit."

`miss_letter` proves this step: `B` disjoint crossing pairs on the first `t` radial paths, agreeing
with them outside cycle `t - 1`, give a letter linkage of width `r` on the first radial paths,
agreeing with them outside cycle `t + 8r + 1`. It uses Lemma 10.5 (`lemma_10_5`) and the endpoint
rotation (`ktw_lemma_4_6`), here in the form `rotate_linkage`.

Both lemmas need the ends of the paths on the radial paths: a society vertex on a radial path is the
society end of the radial path (`IsRays.eq_first_of_mem_sites`), so a society vertex on a path that
agrees with radial paths outside a cycle is the society end of one of these radial paths
(`IsRays.site_of_coterminal`).
-/

namespace MinorDecomp

public section

/-- A vertex of a path is its first vertex, its last vertex, or an internal vertex. -/
theorem Path.mem_verts_cases {P : Path} {v : ℕ} (hv : v ∈ P.verts) :
    v = P.first ∨ v = P.last ∨ v ∈ P.inner := by
  obtain ⟨a, l, hl⟩ : ∃ a l, P.verts = a :: l := by
    cases h : P.verts with
    | nil => rw [h] at hv; simp at hv
    | cons a l => exact ⟨a, l, rfl⟩
  have hfirst : P.first = a := by simp [Path.first, hl]
  rw [hl] at hv
  rcases List.mem_cons.mp hv with rfl | hvl
  · exact Or.inl hfirst.symm
  · right
    have hne : l ≠ [] := List.ne_nil_of_mem hvl
    have hlast : P.last = l.getLast hne := by
      simp [Path.last, hl, List.getLastD_eq_getLast?, List.getLast?_cons,
        List.getLast?_eq_some_getLast hne]
    have hinner : P.inner = l.dropLast := by simp [Path.inner, hl]
    rw [hlast, hinner]
    rw [← List.dropLast_append_getLast hne] at hvl
    rcases List.mem_append.mp hvl with h | h
    · exact Or.inr h
    · exact Or.inl (List.mem_singleton.mp h)

/-- The first vertex of a nonempty path is one of its vertices. -/
theorem Path.first_mem_verts {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
  simp [Path.first, hl]

/-- The last vertex of a nonempty path is one of its vertices. -/
theorem Path.last_mem_verts {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  exact List.getLast_mem hne

/-- The internal vertices of the reversed path are internal vertices of the path. -/
theorem Path.mem_inner_of_mem_reverse_inner {P : Path} {v : ℕ} (h : v ∈ P.reverse.inner) :
    v ∈ P.inner := by
  unfold Path.inner Path.reverse at *
  simp only at h
  rw [List.tail_reverse, List.dropLast_reverse, List.mem_reverse] at h
  rwa [List.tail_dropLast] at h

/-- Two families of paths, path by path with the same vertices and edges, have the same union. -/
theorem unionPaths_ofFn_congr {k : ℕ} {Q Q' : Fin k → Path}
    (hv : ∀ q v, v ∈ (Q' q).verts ↔ v ∈ (Q q).verts)
    (he : ∀ q x, x ∈ (Q' q).edges ↔ x ∈ (Q q).edges) :
    unionPaths (List.ofFn Q') = unionPaths (List.ofFn Q) := by
  unfold unionPaths
  congr 1
  · ext v
    simp only [Set.mem_ofPred_eq, List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, h⟩
      exact ⟨_, ⟨q, rfl⟩, (hv q v).mp h⟩
    · rintro ⟨_, ⟨q, rfl⟩, h⟩
      exact ⟨_, ⟨q, rfl⟩, (hv q v).mpr h⟩
  · ext x
    simp only [Set.mem_ofPred_eq, List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, h⟩
      exact ⟨_, ⟨q, rfl⟩, (he q x).mp h⟩
    · rintro ⟨_, ⟨q, rfl⟩, h⟩
      exact ⟨_, ⟨q, rfl⟩, (he q x).mpr h⟩

/-- Two lists with the same members have the same union of paths. -/
theorem unionPaths_congr {l₁ l₂ : List Path} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    unionPaths l₁ = unionPaths l₂ := by
  simp only [unionPaths, h]

/-- **Crossing paths.** Two paths whose four ends lie on `Ω`, with distinct ends of the first path,
cross in the sense of Lemma 10.5 when their ends cross in the cyclic order of `Ω`. -/
theorem pathsCross_of_crosses {Ω : List ℕ} (hΩ : Ω.Nodup) {P Q : Path} (hP1 : P.first ∈ Ω)
    (hP2 : P.last ∈ Ω) (hQ1 : Q.first ∈ Ω) (hQ2 : Q.last ∈ Ω) (hne : P.first ≠ P.last)
    (h : Crosses Ω P.first P.last Q.first Q.last) : PathsCross Ω P Q := by
  wr_set Ω' := Ω.rotate (Ω.idxOf P.first) with hΩ'
  have hnd' : Ω'.Nodup := List.nodup_rotate.mpr hΩ
  have hcyc : CyclicSublist Ω' Ω := ⟨Ω.idxOf P.first, List.Sublist.refl _⟩
  have hmem : ∀ x ∈ Ω, x ∈ Ω' := fun x hx => List.mem_rotate.mpr hx
  rw [← Crosses.cyclicSublist_iff hΩ hcyc (hmem _ hP1) (hmem _ hP2) (hmem _ hQ1)
    (hmem _ hQ2)] at h
  have ha0 : Ω'.idxOf P.first = 0 := by
    rw [hΩ', CyclicSublist.idxOf_rotate hΩ _ hP1]
    have hi := List.idxOf_lt_length_iff.mpr hP1
    rw [Nat.mod_eq_of_lt hi, show Ω.idxOf P.first + (Ω.length - Ω.idxOf P.first) = Ω.length by
      wr_omega, Nat.mod_self]
  have hlt : ∀ x ∈ Ω, Ω'.idxOf x < Ω'.length := fun x hx =>
    List.idxOf_lt_length_iff.mpr (hmem x hx)
  have hb : Ω'.idxOf P.last ≠ 0 := fun h0 => hne (by
    exact (List.idxOf_inj (hmem _ hP1)).mp (ha0.trans h0.symm))
  have hsub : ∀ (a b c d : ℕ), a ∈ Ω → b ∈ Ω → c ∈ Ω → d ∈ Ω →
      Ω'.idxOf a < Ω'.idxOf b → Ω'.idxOf b < Ω'.idxOf c → Ω'.idxOf c < Ω'.idxOf d →
      [a, b, c, d].Sublist Ω' := by
    intro a b c d ha hb hc hd h1 h2 h3
    have hs := ofFn_getElem_sublist (xs := Ω')
      (fun i : Fin 4 => [Ω'.idxOf a, Ω'.idxOf b, Ω'.idxOf c, Ω'.idxOf d][i.1]'(by simp))
      (fun i => by
        fin_cases i
        · exact hlt a ha
        · exact hlt b hb
        · exact hlt c hc
        · exact hlt d hd)
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> wr_omega)
    have heq : (List.ofFn fun i : Fin 4 =>
        Ω'[[Ω'.idxOf a, Ω'.idxOf b, Ω'.idxOf c, Ω'.idxOf d][i.1]'(by simp)]'(by
          fin_cases i
          · exact hlt a ha
          · exact hlt b hb
          · exact hlt c hc
          · exact hlt d hd)) = [a, b, c, d] := by
      simp [List.ofFn_succ, List.getElem_idxOf]
    rw [heq] at hs
    exact hs
  unfold Crosses CyclicBetween at h
  rw [ha0] at h
  unfold PathsCross
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left (Nat.pos_of_ne_zero hb)] at h1
    rw [ite_eq_right (by wr_omega)] at h2
    left
    exact ⟨Ω.idxOf P.first, hsub _ _ _ _ hP1 hQ1 hP2 hQ2 (by wr_omega) (by wr_omega) (by wr_omega)⟩
  · rw [ite_eq_left (Nat.pos_of_ne_zero hb)] at h1
    rw [ite_eq_right (by wr_omega)] at h2
    right
    exact ⟨Ω.idxOf P.first, hsub _ _ _ _ hP1 hQ2 hP2 hQ1 (by wr_omega) (by wr_omega) (by wr_omega)⟩

namespace TracedMap

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
  {hs : 0 < s} {K : ℕ} {P : Fin K → Path}

/-- **A society vertex on a radial path is its society end.** In a nest with at least two cycles, a
society vertex on a radial path is the first vertex of the radial path. The internal vertices of a
radial path are not society vertices. Its last vertex lies in the inner graph of `C_0`, and a
society vertex lies in the outer graph, so a society vertex there would be a track node of `C_0`.
That node lies on the disk side of `C_1`, so it would also be a track node of `C_1`, but the cycles
are disjoint. -/
theorem IsRays.eq_first_of_mem_sites (hCyl : R.IsCylindrical)
    (hP : T.IsRays hR arcChoice hN hs P) (hs2 : 2 ≤ s) (c : Fin K) {v : ℕ}
    (hv : v ∈ (P c).verts) (hsite : v ∈ S.sites) : v = (P c).first := by
  obtain ⟨⟨hpath, -, hlast, hinner⟩, -⟩ := hP.1 c
  rcases Path.mem_verts_cases hv with h | h | h
  · exact h
  · exfalso
    rw [h] at hsite
    have hΓ₀ := T.fullTrace_isCycle hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)
    obtain ⟨-, -, hIO, -, -, -, hsitesO, -, -⟩ :=
      T.inner_outer_partition hR hCyl arcChoice hΓ₀ (hN.separates ⟨0, hs⟩)
    have h0 : (P c).last ∈ T.trackNodes
        (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) := by
      rw [← hIO]
      exact ⟨hlast, hsitesO _ hsite⟩
    obtain ⟨f, hf, hlab⟩ := h0
    have hdisk := hN.nested ⟨0, hs⟩ ⟨1, by wr_omega⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one) f hf
    have hΓ₁ := T.fullTrace_isCycle hR (hN.grounded ⟨1, by wr_omega⟩)
      (hN.avoids_center ⟨1, by wr_omega⟩)
    obtain ⟨-, -, hIO1, -, -, -, hsitesO1, -, -⟩ :=
      T.inner_outer_partition hR hCyl arcChoice hΓ₁ (hN.separates ⟨1, by wr_omega⟩)
    have h1 : (P c).last ∈ T.trackNodes
        (T.fullTrace hR (hN.grounded ⟨1, by wr_omega⟩) (hN.avoids_center ⟨1, by wr_omega⟩)) := by
      rw [← hIO1]
      exact ⟨Or.inr ⟨f, hlab, hdisk⟩, hsitesO1 _ hsite⟩
    have hC0 := T.trackNodes_fullTrace_subset hR (hN.grounded ⟨0, hs⟩)
      (hN.avoids_center ⟨0, hs⟩) ⟨f, hf, hlab⟩
    have hC1 := T.trackNodes_fullTrace_subset hR (hN.grounded ⟨1, by wr_omega⟩)
      (hN.avoids_center ⟨1, by wr_omega⟩) h1
    exact Set.disjoint_left.mp (hN.disjoint ⟨0, hs⟩ ⟨1, by wr_omega⟩
      (fun he => by simp [Fin.ext_iff] at he)) hC0 hC1
  · exact absurd hsite (hinner v h)

/-- Distinct radial paths have distinct society ends. -/
theorem IsRays.first_injective (hP : T.IsRays hR arcChoice hN hs P) {a b : Fin K}
    (h : (P a).first = (P b).first) : a = b := by
  by_contra hab
  have ha := Path.first_mem_verts (hP.isPath a).1
  have hb := Path.first_mem_verts (hP.isPath b).1
  rw [h] at ha
  exact Set.disjoint_left.mp (hP.2.1 a b hab) ha hb

/-- **A society vertex on a coterminal family lies at the end of a radial path.** Let a family of
paths agree outside cycle `i` with a list of radial paths. A society vertex on a path of the family
is the society end of one of these radial paths: the society vertex lies in the outer graph of cycle
`i`, so it lies on one of the radial paths, and it is the society end of that radial path by
`IsRays.eq_first_of_mem_sites`.
-/
theorem IsRays.site_of_coterminal (hCyl : R.IsCylindrical) (hP : T.IsRays hR arcChoice hN hs P)
    (hs2 : 2 ≤ s) {i : Fin s} {F rs : List Path}
    (hcot : IsCoterminal F rs (T.ringOuter hR arcChoice hN i))
    (hrs : ∀ ρ ∈ rs, ∃ c : Fin K, ρ = P c) {v : ℕ} (hsite : v ∈ S.sites)
    (hvF : ∃ f ∈ F, v ∈ f.verts) : ∃ c : Fin K, P c ∈ rs ∧ v = (P c).first := by
  have hΓ := T.fullTrace_isCycle hR (hN.grounded i) (hN.avoids_center i)
  obtain ⟨-, -, -, -, -, -, hsitesO, -, -⟩ :=
    T.inner_outer_partition hR hCyl arcChoice hΓ (hN.separates i)
  have hvO : v ∈ (T.ringOuter hR arcChoice hN i).verts := hsitesO v hsite
  have hv : v ∈ (unionPaths rs).verts ∩ (T.ringOuter hR arcChoice hN i).verts := by
    rw [← hcot.1]
    exact ⟨hvF, hvO⟩
  obtain ⟨ρ, hρ, hvρ⟩ := hv.1
  obtain ⟨c, rfl⟩ := hrs ρ hρ
  exact ⟨c, hρ, hP.eq_first_of_mem_sites hCyl hs2 c hvρ hsite⟩

/-- **Endpoint rotation** (Section 10.4, `par:rotate-ends`, from [KTW, Lemma 4.6], here
`ktw_lemma_4_6`). Let `Q` be `k ≥ 1` disjoint proper paths whose ends are `2k` society vertices `e`
in the cyclic order of the society, path `q` joining `e (pA q)` and `e (pB q)` in either direction,
every end used once. Suppose `Q` agrees outside cycle `t` with some of the first `t ≥ 4k` radial
paths. Then there is a linkage on the first `2k` radial paths with the pairs `(pA q, pB q)` that
agrees with its radial paths outside cycle `t + 4k + 1`. The ends of `Q` are the society ends of the
radial paths they lie on (`IsRays.site_of_coterminal`), and `ktw_lemma_4_6` on the cycles after `t`
moves them to the first `2k` radial paths. -/
theorem rotate_linkage (hS : S.IsValid) (hCyl : R.IsCylindrical)
    (hP : T.IsRays hR arcChoice hN hs P) {t k : ℕ} (hk : 1 ≤ k) (h4k : 4 * k ≤ t)
    (htK : t ≤ K) (hts : t + 4 * k + 2 ≤ s) (e : Fin (2 * k) → ℕ)
    (he : CyclicSublist (List.ofFn e) S.sites) (pA pB : Fin k → Fin (2 * k))
    (hpm : IsPartialMatching (2 * k) (List.ofFn fun q => ((pA q).1, (pB q).1)))
    (hcover : ∀ j, ∃ q, pA q = j ∨ pB q = j) (Q : Fin k → Path)
    (hQ_path : ∀ q, (Q q).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      ∀ v ∈ (Q q).inner, v ∉ S.sites)
    (hQ_disj : ∀ q₁ q₂, q₁ ≠ q₂ → Disjoint {v | v ∈ (Q q₁).verts} {v | v ∈ (Q q₂).verts})
    (hQ_ends : ∀ q, ((Q q).first = e (pA q) ∧ (Q q).last = e (pB q)) ∨
      ((Q q).first = e (pB q) ∧ (Q q).last = e (pA q)))
    {rs : List Path} (hrs : ∀ ρ ∈ rs, ∃ c : Fin K, c.1 < t ∧ ρ = P c)
    (hcot : IsCoterminal (List.ofFn Q) rs (T.ringOuter hR arcChoice hN ⟨t, by wr_omega⟩)) :
    ∃ L, IsRayLinkage S P (List.ofFn fun q => ((pA q).1, (pB q).1)) L
      (T.ringOuter hR arcChoice hN ⟨t + 4 * k + 1, by wr_omega⟩) := by
  classical
  have hs2 : 2 ≤ s := by wr_omega
  have he_inj : Function.Injective e := List.nodup_ofFn.mp (he.nodup hS.2.1)
  have hpne : ∀ q, pA q ≠ pB q := fun q h =>
    (hpm.1 _ (List.mem_ofFn.mpr ⟨q, rfl⟩)).2.2 (congrArg Fin.val h)
  have hPinj : ∀ a b : Fin K, P a = P b → a = b := fun a b h =>
    hP.first_injective (congrArg Path.first h)
  -- Each end `e j` is the society end of one of the radial paths `rs`.
  have hold : ∀ j : Fin (2 * k), ∃ c : Fin K, c.1 < t ∧ P c ∈ rs ∧ e j = (P c).first := by
    intro j
    obtain ⟨q, hq⟩ := hcover j
    have hne := (hQ_path q).1.1
    have hvF : ∃ f ∈ List.ofFn Q, e j ∈ f.verts := by
      refine ⟨Q q, List.mem_ofFn.mpr ⟨q, rfl⟩, ?_⟩
      rcases hq with rfl | rfl <;> rcases hQ_ends q with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1]; exact Path.first_mem_verts hne
      · rw [← h2]; exact Path.last_mem_verts hne
      · rw [← h2]; exact Path.last_mem_verts hne
      · rw [← h1]; exact Path.first_mem_verts hne
    have hsite : e j ∈ S.sites := he.subset _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    obtain ⟨c, hc, hcj⟩ := hP.site_of_coterminal hCyl hs2 hcot
      (fun ρ hρ => (hrs ρ hρ).imp fun _ h => h.2) hsite hvF
    obtain ⟨c', hc't, hc'⟩ := hrs _ hc
    obtain rfl := hPinj _ _ hc'
    exact ⟨c, hc't, hc, hcj⟩
  choose oldC holdt holdrs holdfirst using hold
  let P' : Fin t → Path := fun i => P ⟨i.1, by wr_omega⟩
  let oldSel : Fin (2 * k) → Fin t := fun j => ⟨(oldC j).1, holdt j⟩
  let newSel : Fin (2 * k) → Fin t := fun j => ⟨j.1, by wr_omega⟩
  -- The paths oriented from `e (pA q)` to `e (pB q)`.
  let Q'' : Fin k → Path := fun q => if (Q q).first = e (pA q) then Q q else (Q q).reverse
  have hQ''_ends : ∀ q, (Q'' q).first = e (pA q) ∧ (Q'' q).last = e (pB q) := by
    intro q
    have hne := (hQ_path q).1.1
    by_cases h : (Q q).first = e (pA q)
    · simp only [Q'', ite_eq_left h]
      rcases hQ_ends q with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact absurd (he_inj (h.symm.trans h1)) (hpne q)
    · simp only [Q'', ite_eq_right h]
      rcases hQ_ends q with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1 h
      · exact ⟨by rw [Path.reverse_first hne, h2], by rw [Path.reverse_last hne, h1]⟩
  have hQ''_v : ∀ q v, v ∈ (Q'' q).verts ↔ v ∈ (Q q).verts := by
    intro q v
    by_cases h : (Q q).first = e (pA q)
    · simp only [Q'', ite_eq_left h]
    · simp only [Q'', ite_eq_right h, Path.reverse, List.mem_reverse]
  have hQ''_e : ∀ q x, x ∈ (Q'' q).edges ↔ x ∈ (Q q).edges := by
    intro q x
    by_cases h : (Q q).first = e (pA q)
    · simp only [Q'', ite_eq_left h]
    · simp only [Q'', ite_eq_right h, Path.reverse, List.mem_reverse]
  have hQ''_path : ∀ q, (Q'' q).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      ∀ v ∈ (Q'' q).inner, v ∉ S.sites := by
    intro q
    by_cases h : (Q q).first = e (pA q)
    · simp only [Q'', ite_eq_left h]
      exact hQ_path q
    · simp only [Q'', ite_eq_right h]
      exact ⟨Path.reverse_isPathIn (hQ_path q).1,
        fun v hv => (hQ_path q).2 v (Path.mem_inner_of_mem_reverse_inner hv)⟩
  have hQ''_disj : ∀ q₁ q₂, q₁ ≠ q₂ →
      Disjoint {v | v ∈ (Q'' q₁).verts} {v | v ∈ (Q'' q₂).verts} := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    intro v h1 h2
    exact Set.disjoint_left.mp (hQ_disj q₁ q₂ hne) ((hQ''_v q₁ v).mp h1) ((hQ''_v q₂ v).mp h2)
  -- The old radial paths are exactly the radial paths `rs`.
  have hU_old : unionPaths (List.ofFn fun i => P' (oldSel i)) = unionPaths rs := by
    apply unionPaths_congr
    intro x
    constructor
    · intro hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact holdrs j
    · intro hx
      obtain ⟨c, hct, rfl⟩ := hrs x hx
      have hsite := hP.first_mem_sites c
      have hΓ := T.fullTrace_isCycle hR (hN.grounded ⟨t, by wr_omega⟩)
        (hN.avoids_center ⟨t, by wr_omega⟩)
      obtain ⟨-, -, -, -, -, -, hsitesO, -, -⟩ :=
        T.inner_outer_partition hR hCyl arcChoice hΓ (hN.separates ⟨t, by wr_omega⟩)
      have hv : (P c).first ∈ (unionPaths (List.ofFn Q)).verts ∩
          (T.ringOuter hR arcChoice hN ⟨t, by wr_omega⟩).verts := by
        rw [hcot.1]
        exact ⟨⟨P c, hx, Path.first_mem_verts (hP.isPath c).1⟩, hsitesO _ hsite⟩
      obtain ⟨f, hf, hvf⟩ := hv.1
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hf
      have hend : ∃ j, (P c).first = e j := by
        rcases Path.mem_verts_cases hvf with h | h | h
        · rcases hQ_ends q with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact ⟨_, h.trans h1⟩
          · exact ⟨_, h.trans h1⟩
        · rcases hQ_ends q with ⟨-, h2⟩ | ⟨-, h2⟩
          · exact ⟨_, h.trans h2⟩
          · exact ⟨_, h.trans h2⟩
        · exact absurd hsite ((hQ_path q).2 _ h)
      obtain ⟨j, hj⟩ := hend
      have hcj : c = oldC j := hP.first_injective (hj.trans (holdfirst j))
      exact List.mem_ofFn.mpr ⟨j, by rw [hcj]⟩
  have hb : t + (s - t) ≤ s := by wr_omega
  have hst' : 0 < s - t := by wr_omega
  have hN' := hN.shift t (s - t) hb
  have hold_cyc : CyclicSublist (List.ofFn fun i => (P' (oldSel i)).first) S.sites := by
    have : (List.ofFn fun i => (P' (oldSel i)).first) = List.ofFn e :=
      congrArg List.ofFn (funext fun i => (holdfirst i).symm)
    rw [this]
    exact he
  have hnew_cyc : CyclicSublist (List.ofFn fun i => (P' (newSel i)).first) S.sites := by
    refine CyclicSublist.of_sublist_left ?_ hP.2.2
    have hsub := ofFn_getElem_sublist (xs := List.ofFn fun i : Fin K => (P i).first)
      (fun i : Fin (2 * k) => i.1) (fun i => by simp; wr_omega) (fun i j hij => hij)
    have : (List.ofFn fun i : Fin (2 * k) =>
        (List.ofFn fun i : Fin K => (P i).first)[i.1]'(by simp; wr_omega)) =
        List.ofFn fun i => (P' (newSel i)).first := by
      simp [P', newSel]
    rwa [this] at hsub
  obtain ⟨Q', hQ'path, hQ'disj, hQ'ends, hQ'cot⟩ :=
    ktw_lemma_4_6 T hS hR hCyl arcChoice hN' hk (by wr_omega) h4k P'
      (fun c => IsOrthogonal.shift arcChoice hs hN (hP.1 _) t (s - t) hst' hb)
      (fun c₁ c₂ hne => hP.2.1 _ _ (fun h => hne (Fin.ext (by
        have := congrArg Fin.val h; exact this))))
      oldSel newSel hold_cyc hnew_cyc Q'' pA pB hpne hQ''_path hQ''_disj
      (fun q => ⟨(hQ''_ends q).1.trans (holdfirst _), (hQ''_ends q).2.trans (holdfirst _)⟩)
      (by
        unfold IsCoterminal
        rw [unionPaths_ofFn_congr hQ''_v hQ''_e, hU_old]
        exact hcot)
  -- The new linkage on the first `2k` radial paths.
  have hsel : ∀ x, x ∈ selectedRays P (List.ofFn fun q => ((pA q).1, (pB q).1)) ↔
      x ∈ List.ofFn fun i => P' (newSel i) := by
    intro x
    simp only [selectedRays, List.mem_flatMap, List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, hx⟩
      rw [dite_eq_left ⟨by wr_omega, by wr_omega⟩] at hx
      rcases List.mem_pair.mp hx with rfl | rfl
      · exact ⟨pA q, rfl⟩
      · exact ⟨pB q, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨q, hq⟩ := hcover j
      refine ⟨_, ⟨q, rfl⟩, ?_⟩
      rw [dite_eq_left ⟨by wr_omega, by wr_omega⟩]
      rcases hq with rfl | rfl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hfirst : ∀ (j : Fin (2 * k)),
      (List.ofFn fun i : Fin K => (P i).first).getD j.1 0 = (P' (newSel j)).first := by
    intro j
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_ofFn]
  have hget : ∀ a (ha : a < k), (List.ofFn Q').getD a ⟨[], []⟩ = Q' ⟨a, ha⟩ := fun a ha => by
    rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn]
  refine ⟨List.ofFn Q', ⟨fun q hq => ?_, hpm.2⟩, ⟨by simp, fun a ha => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hpm.1 q hq
    exact ⟨by wr_omega, by wr_omega, h3⟩
  · have ha' : a < k := by simpa using ha
    simp only [List.getElem_ofFn]
    rw [hget a ha']
    refine ⟨(hQ'path ⟨a, ha'⟩).1, ?_, ?_, fun w hw hwX => ?_⟩
    · rw [(hQ'ends ⟨a, ha'⟩).1, hfirst]
    · rw [(hQ'ends ⟨a, ha'⟩).2, hfirst]
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hwX
      exact (hQ'path ⟨a, ha'⟩).2 _ hw (hP.first_mem_sites i)
  · intro a ha b hb hab
    simp only [List.length_ofFn] at ha hb
    rw [hget a ha, hget b hb]
    exact hQ'disj ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Fin.val h))
  · intro a ha v hv
    simp only [List.length_ofFn] at ha
    rw [hget a ha] at hv
    exact (hQ'path ⟨a, ha⟩).2 v hv
  · unfold IsCoterminal
    rw [unionPaths_congr hsel]
    have hring : (⟨t + (4 * k + 1), by wr_omega⟩ : Fin s) = ⟨t + 4 * k + 1, by wr_omega⟩ :=
      Fin.ext (Nat.add_assoc t (4 * k) 1).symm
    have h := hQ'cot
    change IsCoterminal _ _ (T.ringOuter hR arcChoice hN ⟨t + (4 * k + 1), by wr_omega⟩) at h
    rw [hring] at h
    exact h

end TracedMap

/-! ## The ends of a letter -/

/-- The ends of a crosscap letter of width `r`: `x_0, …, x_{r-1}, y_0, …, y_{r-1}`. -/
private def crosscapEnd {r : ℕ} (x y : Fin r → ℕ) (j : Fin (2 * r)) : ℕ :=
  if h : j.1 < r then x ⟨j.1, h⟩ else y ⟨j.1 - r, by have := j.2; wr_omega⟩

private theorem ofFn_crosscapEnd {r : ℕ} (x y : Fin r → ℕ) :
    List.ofFn (crosscapEnd x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem (by simp; wr_omega)
  intro i h1 h2
  simp only [List.getElem_ofFn, crosscapEnd, List.getElem_append, List.length_ofFn]

/-- The ends of a handle letter of width `r`:
`xa_0, …, xa_{r-1}, xb_0, …, xb_{r-1}, ya_{r-1}, …, ya_0, yb_{r-1}, …, yb_0`. -/
private def handleEnd {r : ℕ} (xa ya xb yb : Fin r → ℕ) (j : Fin (2 * (2 * r))) : ℕ :=
  if h : j.1 < r then xa ⟨j.1, h⟩
  else if h' : j.1 < 2 * r then xb ⟨j.1 - r, by wr_omega⟩
  else if h'' : j.1 < 3 * r then ya ⟨3 * r - 1 - j.1, by wr_omega⟩
  else yb ⟨4 * r - 1 - j.1, by have := j.2; wr_omega⟩

private theorem ofFn_handleEnd {r : ℕ} (xa ya xb yb : Fin r → ℕ) :
    List.ofFn (handleEnd xa ya xb yb) =
      List.ofFn xa ++ List.ofFn xb ++ (List.ofFn ya).reverse ++ (List.ofFn yb).reverse := by
  apply List.ext_getElem (by simp; wr_omega)
  intro i h1 h2
  have hi4 : i < 4 * r := by simpa [show 2 * (2 * r) = 4 * r by ring] using h1
  simp only [List.getElem_ofFn, handleEnd, List.getElem_append, List.length_ofFn,
    List.length_append, List.length_reverse, List.getElem_reverse]
  by_cases ha : i < r
  · simp [ha, show i < r + r by wr_omega, show i < r + r + r by wr_omega]
  by_cases hb : i < 2 * r
  · simp [ha, hb, show i < r + r by wr_omega, show i < r + r + r by wr_omega]
  by_cases hc : i < 3 * r
  · simp only [ha, hb, hc, dite_false, dite_true, show ¬ i < r + r by wr_omega,
      show i < r + r + r by wr_omega]
    congr 1
    ext
    simp only
    wr_omega
  · simp only [ha, hb, hc, dite_false, show ¬ i < r + r by wr_omega,
      show ¬ i < r + r + r by wr_omega]
    congr 1
    ext
    simp only
    wr_omega

private theorem surfaceWordPairs_crosscap (r : ℕ) :
    surfaceWordPairs [.crosscap] r =
      List.ofFn fun q : Fin r => (q.1, (⟨r + q.1, by wr_omega⟩ : Fin (2 * r)).1) := by
  apply List.ext_getElem (by simp [surfaceWordPairs, surfaceWordPairsAux])
  intro i h1 h2
  simp [surfaceWordPairs, surfaceWordPairsAux]

/-- The partner of path `q` of a handle letter of width `r`. -/
private def handlePartner {r : ℕ} (q : Fin (2 * r)) : Fin (2 * (2 * r)) :=
  if h : q.1 < r then ⟨3 * r - 1 - q.1, by have := q.2; wr_omega⟩
  else ⟨5 * r - 1 - q.1, by have := q.2; wr_omega⟩

private theorem surfaceWordPairs_handle (r : ℕ) :
    surfaceWordPairs [.handle] r =
      List.ofFn fun q : Fin (2 * r) =>
        ((⟨q.1, by wr_omega⟩ : Fin (2 * (2 * r))).1, (handlePartner q).1) := by
  apply List.ext_getElem (by simp [surfaceWordPairs, surfaceWordPairsAux]; wr_omega)
  intro i h1 h2
  have hi : i < 2 * r := by simpa using h2
  simp only [surfaceWordPairs, surfaceWordPairsAux, List.append_nil, List.getElem_append,
    List.length_map, List.length_range, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    handlePartner]
  by_cases ha : i < r
  · simp [ha]
  · simp only [ha, dite_false, Prod.mk.injEq]
    wr_omega

private theorem handleEnd_xa {r : ℕ} (xa ya xb yb : Fin r → ℕ) (j : Fin (2 * (2 * r)))
    (h : j.1 < r) : handleEnd xa ya xb yb j = xa ⟨j.1, h⟩ := by
  simp [handleEnd, h]

private theorem handleEnd_xb {r : ℕ} (xa ya xb yb : Fin r → ℕ) (j : Fin (2 * (2 * r)))
    (h1 : r ≤ j.1) (h2 : j.1 < 2 * r) : handleEnd xa ya xb yb j = xb ⟨j.1 - r, by wr_omega⟩ := by
  simp [handleEnd, h2, show ¬ j.1 < r by wr_omega]

private theorem handleEnd_ya {r : ℕ} (xa ya xb yb : Fin r → ℕ) (j : Fin (2 * (2 * r)))
    (h1 : 2 * r ≤ j.1) (h2 : j.1 < 3 * r) :
    handleEnd xa ya xb yb j = ya ⟨3 * r - 1 - j.1, by wr_omega⟩ := by
  simp [handleEnd, h2, show ¬ j.1 < r by wr_omega, show ¬ j.1 < 2 * r by wr_omega]

private theorem handleEnd_yb {r : ℕ} (xa ya xb yb : Fin r → ℕ) (j : Fin (2 * (2 * r)))
    (h1 : 3 * r ≤ j.1) :
    handleEnd xa ya xb yb j = yb ⟨4 * r - 1 - j.1, by have := j.2; wr_omega⟩ := by
  simp [handleEnd, show ¬ j.1 < r by wr_omega, show ¬ j.1 < 2 * r by wr_omega,
    show ¬ j.1 < 3 * r by wr_omega]

private theorem handlePartner_val {r : ℕ} (q : Fin (2 * r)) :
    (handlePartner q).1 = if q.1 < r then 3 * r - 1 - q.1 else 5 * r - 1 - q.1 := by
  unfold handlePartner
  split_ifs <;> rfl

namespace TracedMap

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s : ℕ} {C : Fin s → Cycle} {hN : T.IsNest hR C}
  {hs : 0 < s} {K : ℕ} {P : Fin K → Path}

/-- **A miss permits the fill** (Lemma 10.1). Suppose the first `t` radial paths carry `B`
disjoint crossing pairs that agree with them outside cycle `t - 1`, where `B` is at least the
crossing budget of Lemma 10.5, the society has no `K_p` minor, `t ≥ 8r`, and the nest has more
than `t + 4p²` and at least `t + 8r + 2` cycles. Then there is a letter linkage of width `r` on the
first radial paths that agrees with them outside cycle `t + 8r + 1`. Lemma 10.5 gives a crosscap or
a handle letter of width `r` agreeing with some of the first `t` radial paths outside cycle `t`, and
`rotate_linkage` moves its `k ≤ 2r` paths to the first `2k` radial paths. -/
theorem miss_letter (hS : S.IsValid) (hCyl : R.IsCylindrical)
    (hP : T.IsRays hR arcChoice hN hs P) {p r B t : ℕ} (hp : 5 ≤ p) (hr : 4 ≤ r)
    (hB : crossingBudget p r ≤ B) (hKp : ¬ (completeGraph p).HasMinor S.graph)
    (h8r : 8 * r ≤ t) (htK : t ≤ K) (hts : t + 4 * p ^ 2 < s) (hts' : t + 8 * r + 2 ≤ s)
    (hcross : HasDisjointCrossingPairs S (fun i : Fin t => P ⟨i.1, by wr_omega⟩)
      (T.ringOuter hR arcChoice hN ⟨t - 1, by wr_omega⟩) B) :
    ∃ (ℓ : SurfaceLetter) (L : List Path), IsRayLinkage S P (surfaceWordPairs [ℓ] r) L
      (T.ringOuter hR arcChoice hN ⟨t + 8 * r + 1, by wr_omega⟩) := by
  classical
  have hs2 : 2 ≤ s := by wr_omega
  have hΩ : S.sites.Nodup := hS.2.1
  obtain ⟨Q₁, Q₂, sel, hsel, hQ, hcr, hcot⟩ := hcross
  let P85 : Fin (4 * B) → Path := fun i => P ⟨(sel i).1, by wr_omega⟩
  obtain ⟨hQpath, hQdisj, A, A', hA, hA', hAA', hQends⟩ := id hQ
  have hendsQ : ∀ f ∈ List.ofFn Q₁ ++ List.ofFn Q₂,
      f.first ∈ S.sites ∧ f.last ∈ S.sites ∧ f.first ≠ f.last := by
    intro f hf
    rcases hQends f hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨hA.mem_sites h1, hA'.mem_sites h2, fun he => ?_⟩
      rw [he] at h1
      exact Set.disjoint_left.mp hAA' h1 h2
    · refine ⟨hA'.mem_sites h1, hA.mem_sites h2, fun he => ?_⟩
      rw [he] at h1
      exact Set.disjoint_left.mp hAA' h2 h1
  -- The ends of the crossing pairs are the society ends of the chosen radial paths.
  have hQ_ends_in_P : ∀ v ∈ (Transaction.mk (List.ofFn Q₁ ++ List.ofFn Q₂)).ends,
      ∃ c : Fin (4 * B), v = (P85 c).first := by
    intro v hv
    simp only [Transaction.ends, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    obtain ⟨f, hf, hvf⟩ := hv
    have hne := (hQpath f hf).1.1
    have hsite : v ∈ S.sites := by
      rcases hvf with rfl | rfl
      · exact (hendsQ f hf).1
      · exact (hendsQ f hf).2.1
    have hvF : ∃ g ∈ List.ofFn Q₁ ++ List.ofFn Q₂, v ∈ g.verts := by
      refine ⟨f, hf, ?_⟩
      rcases hvf with rfl | rfl
      · exact Path.first_mem_verts hne
      · exact Path.last_mem_verts hne
    obtain ⟨c, hc, hvc⟩ := hP.site_of_coterminal hCyl hs2 hcot
      (fun ρ hρ => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hρ; exact ⟨_, rfl⟩) hsite hvF
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hc
    exact ⟨i, by rw [hvc, ← hi]⟩
  have hcross' : ∀ i : Fin B, PathsCross S.sites (Q₁ i) (Q₂ i) := by
    intro i
    have hf1 : Q₁ i ∈ List.ofFn Q₁ ++ List.ofFn Q₂ :=
      List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hf2 : Q₂ i ∈ List.ofFn Q₁ ++ List.ofFn Q₂ :=
      List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact pathsCross_of_crosses hΩ (hendsQ _ hf1).1 (hendsQ _ hf1).2.1 (hendsQ _ hf2).1
      (hendsQ _ hf2).2.1 (hendsQ _ hf1).2.2 (hcr i)
  have hlenQ : (List.ofFn Q₁ ++ List.ofFn Q₂).length = B + B := by simp
  have hrings : (⟨t - 1, by wr_omega⟩ : Fin s).1 + 4 * p ^ 2 + 1 < s := by
    show t - 1 + 4 * p ^ 2 + 1 < s
    wr_omega
  -- The chosen radial paths lie among the first `t` radial paths.
  have hrs : ∀ {m : ℕ} (rad : Fin m → Fin (4 * B)), ∀ ρ ∈ List.ofFn fun j => P85 (rad j),
      ∃ c : Fin K, c.1 < t ∧ ρ = P c := by
    intro m rad ρ hρ
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hρ
    exact ⟨_, (sel (rad j)).2, rfl⟩
  have hring : ∀ (h : t - 1 + 1 < s), (⟨t - 1 + 1, h⟩ : Fin s) = ⟨t, by wr_omega⟩ :=
    fun h => Fin.ext (show t - 1 + 1 = t by wr_omega)
  rcases lemma_10_5 T hS hR hCyl arcChoice hp hr hN ⟨t - 1, by wr_omega⟩ hrings P85
      (fun c => hP.1 _)
      (fun c₁ c₂ hne => hP.2.1 _ _ (fun h => hne (hsel (Fin.ext (by
        have := congrArg Fin.val h; exact this)))))
      hQ hQ_ends_in_P hcot hB
      (fun i => ⟨i.1, by simp only [List.length_append, List.length_ofFn]; wr_omega⟩)
      (fun i => ⟨B + i.1, by simp only [List.length_append, List.length_ofFn]; wr_omega⟩)
      ⟨fun i h => by have := congrArg Fin.val h; simp only at this; wr_omega,
        fun i j h => Fin.ext (by have := congrArg Fin.val h; simpa using this),
        fun i j h => Fin.ext (by have := congrArg Fin.val h; simp only at this; wr_omega),
        fun i j h => by have := congrArg Fin.val h; simp only at this; wr_omega⟩
      (fun i => by
        have h1 : (List.ofFn Q₁ ++ List.ofFn Q₂)[i.1]'(by rw [hlenQ]; wr_omega) = Q₁ i := by
          simp
        have h2 : (List.ofFn Q₁ ++ List.ofFn Q₂)[B + i.1]'(by rw [hlenQ]; wr_omega) = Q₂ i := by
          simp
        show PathsCross S.sites ((List.ofFn Q₁ ++ List.ofFn Q₂)[i.1]'(by rw [hlenQ]; wr_omega))
          ((List.ofFn Q₁ ++ List.ofFn Q₂)[B + i.1]'(by rw [hlenQ]; wr_omega))
        rw [h1, h2]
        exact hcross' i) 0 with
    hK | ⟨idx, radSel, hidx, -, hlet, hcot'⟩ | ⟨idxA, idxB, radSel, hiA, hiB, hAB, -, hlet, hcot'⟩
  · exact absurd hK hKp
  · -- A crosscap letter.
    obtain ⟨x, y, hxy, hsub⟩ := hlet
    let Qc : Fin r → Path := fun i => (List.ofFn Q₁ ++ List.ofFn Q₂)[idx i]
    have hpm := isPartialMatching_surfaceWordPairs [.crosscap] r
    have hbc : SurfaceWord.blockCount [.crosscap] * r = 2 * r := by
      rw [SurfaceWord.blockCount_singleton]; simp [letterFamilies]
    rw [hbc, surfaceWordPairs_crosscap] at hpm
    change IsCoterminal _ _ (T.ringOuter hR arcChoice hN ⟨t - 1 + 1, by wr_omega⟩) at hcot'
    rw [hring] at hcot'
    obtain ⟨L, hL⟩ := rotate_linkage hS hCyl hP (t := t) (k := r) (by wr_omega) (by wr_omega) htK
      (by wr_omega) (crosscapEnd x y) (by rw [ofFn_crosscapEnd]; exact ⟨_, hsub⟩)
      (fun q => ⟨q.1, by wr_omega⟩) (fun q => ⟨r + q.1, by wr_omega⟩) hpm
      (fun j => if hj : j.1 < r then ⟨⟨j.1, hj⟩, Or.inl (Fin.ext rfl)⟩
        else ⟨⟨j.1 - r, by wr_omega⟩, Or.inr (Fin.ext (by show r + (j.1 - r) = j.1; wr_omega))⟩)
      Qc (fun q => hQpath _ (List.getElem_mem _))
      (fun q₁ q₂ hne => Set.disjoint_left.mpr fun v h1 h2 =>
        hQdisj (idx q₁) (idx q₂) (hidx.ne hne) v h1 h2)
      (fun q => by
        have hcx : crosscapEnd x y ⟨q.1, by wr_omega⟩ = x q := by simp [crosscapEnd]
        have hcy : crosscapEnd x y ⟨r + q.1, by wr_omega⟩ = y q := by simp [crosscapEnd]
        have := hxy q
        rw [← hcx, ← hcy] at this
        exact this)
      (hrs radSel) hcot'
    refine ⟨.crosscap, L, ?_⟩
    rw [surfaceWordPairs_crosscap]
    exact hL.mono (ringOuter_anti arcChoice hN (Fin.mk_le_mk.mpr (by wr_omega)))
  · -- A handle letter.
    obtain ⟨xa, ya, xb, yb, hxa, hxb, hsub⟩ := hlet
    let Lq := List.ofFn Q₁ ++ List.ofFn Q₂
    let Qh : Fin (2 * r) → Path := fun q =>
      if h : q.1 < r then Lq[idxA ⟨q.1, h⟩] else Lq[idxB ⟨q.1 - r, by wr_omega⟩]
    have hpm := isPartialMatching_surfaceWordPairs [.handle] r
    have hbc : SurfaceWord.blockCount [.handle] * r = 2 * (2 * r) := by
      rw [SurfaceWord.blockCount_singleton]; simp [letterFamilies]; ring
    rw [hbc, surfaceWordPairs_handle] at hpm
    change IsCoterminal _ _ (T.ringOuter hR arcChoice hN ⟨t - 1 + 1, by wr_omega⟩) at hcot'
    rw [hring] at hcot'
    have hQh_mem : ∀ q, Qh q ∈ Lq := by
      intro q
      by_cases h : q.1 < r
      · simp only [Qh, dite_eq_left h]; exact List.getElem_mem _
      · simp only [Qh, dite_eq_right h]; exact List.getElem_mem _
    have hcot'' : IsCoterminal (List.ofFn Qh) (List.ofFn fun j => P85 (radSel j))
        (T.ringOuter hR arcChoice hN ⟨t, by wr_omega⟩) := by
      unfold IsCoterminal
      rw [unionPaths_congr (l₂ := List.ofFn (fun i => Lq[idxA i]) ++
        List.ofFn (fun i => Lq[idxB i])) (fun f => ?_)]
      · exact hcot'
      simp only [List.mem_append, List.mem_ofFn]
      constructor
      · rintro ⟨q, rfl⟩
        by_cases h : q.1 < r
        · exact Or.inl ⟨⟨q.1, h⟩, by simp only [Qh, dite_eq_left h]⟩
        · exact Or.inr ⟨⟨q.1 - r, by wr_omega⟩, by simp only [Qh, dite_eq_right h]⟩
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨⟨i.1, by wr_omega⟩, by simp [Qh]⟩
        · refine ⟨⟨r + i.1, by wr_omega⟩, ?_⟩
          simp [Qh]
    obtain ⟨L, hL⟩ := rotate_linkage hS hCyl hP (t := t) (k := 2 * r) (by wr_omega) (by wr_omega)
      htK (by wr_omega) (handleEnd xa ya xb yb) (by rw [ofFn_handleEnd]; exact ⟨_, hsub⟩)
      (fun q => ⟨q.1, by wr_omega⟩) handlePartner hpm
      (fun j => by
        by_cases h1 : j.1 < 2 * r
        · exact ⟨⟨j.1, h1⟩, Or.inl (Fin.ext rfl)⟩
        by_cases h2 : j.1 < 3 * r
        · refine ⟨⟨3 * r - 1 - j.1, by wr_omega⟩, Or.inr (Fin.ext ?_)⟩
          rw [handlePartner_val]
          split_ifs with hc <;> simp only at hc ⊢ <;> wr_omega
        · refine ⟨⟨5 * r - 1 - j.1, by wr_omega⟩, Or.inr (Fin.ext ?_)⟩
          rw [handlePartner_val]
          have := j.2
          split_ifs <;> simp only at * <;> wr_omega)
      Qh (fun q => hQpath _ (hQh_mem q))
      (fun q₁ q₂ hne => by
        refine Set.disjoint_left.mpr fun v h1 h2 => ?_
        by_cases ha : q₁.1 < r <;> by_cases hb : q₂.1 < r
        · simp only [Qh, dite_eq_left ha, dite_eq_left hb] at h1 h2
          exact hQdisj _ _ (hiA.ne fun h => hne (Fin.ext (by
            have := congrArg Fin.val h; simpa using this))) v h1 h2
        · simp only [Qh, dite_eq_left ha, dite_eq_right hb] at h1 h2
          exact hQdisj _ _ (hAB _ _) v h1 h2
        · simp only [Qh, dite_eq_right ha, dite_eq_left hb] at h1 h2
          exact hQdisj _ _ (fun h => hAB _ _ h.symm) v h1 h2
        · simp only [Qh, dite_eq_right ha, dite_eq_right hb] at h1 h2
          exact hQdisj _ _ (hiB.ne fun h => hne (Fin.ext (by
            have := congrArg Fin.val h; simp at this; wr_omega))) v h1 h2)
      (fun q => by
        by_cases h : q.1 < r
        · have he1 : handleEnd xa ya xb yb ⟨q.1, by wr_omega⟩ = xa ⟨q.1, h⟩ :=
            handleEnd_xa _ _ _ _ _ h
          have he2 : handleEnd xa ya xb yb (handlePartner q) = ya ⟨q.1, h⟩ := by
            rw [show handlePartner q = ⟨3 * r - 1 - q.1, by wr_omega⟩ from
              Fin.ext (by rw [handlePartner_val, ite_eq_left h])]
            rw [handleEnd_ya _ _ _ _ _ (by simp only; wr_omega) (by simp only; wr_omega)]
            congr 1
            ext
            simp only
            wr_omega
          have := hxa ⟨q.1, h⟩
          simp only [Qh, dite_eq_left h]
          rw [he1, he2]
          exact this
        · have he1 : handleEnd xa ya xb yb ⟨q.1, by wr_omega⟩ = xb ⟨q.1 - r, by wr_omega⟩ :=
            handleEnd_xb _ _ _ _ _ (by simp only; wr_omega) (by simp only; wr_omega)
          have he2 : handleEnd xa ya xb yb (handlePartner q) = yb ⟨q.1 - r, by wr_omega⟩ := by
            rw [show handlePartner q = ⟨5 * r - 1 - q.1, by wr_omega⟩ from
              Fin.ext (by rw [handlePartner_val, ite_eq_right h])]
            rw [handleEnd_yb _ _ _ _ _ (by simp only; wr_omega)]
            congr 1
            ext
            simp only
            wr_omega
          have := hxb ⟨q.1 - r, by wr_omega⟩
          simp only [Qh, dite_eq_right h]
          rw [he1, he2]
          exact this)
      (hrs radSel) hcot''
    refine ⟨.handle, L, ?_⟩
    rw [surfaceWordPairs_handle]
    have hring' : (⟨t + 4 * (2 * r) + 1, by wr_omega⟩ : Fin s) = ⟨t + 8 * r + 1, by wr_omega⟩ :=
      Fin.ext (by simp only; ring)
    rw [hring'] at hL
    exact hL

end TracedMap

end

end MinorDecomp

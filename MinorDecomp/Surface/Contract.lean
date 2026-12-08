module

public import MinorDecomp.Drivers.SurfaceContract
public import MinorDecomp.Surface.SurfaceModule
public import MinorDecomp.Surface.BudgetBound
public import MinorDecomp.Surface.PasteProg
public import MinorDecomp.Lean.Reclaim
public import MinorDecomp.Drivers.CappedFits
import WordRAM.Sep.Tactic
import all MinorDecomp.Grid.WallBuild
import MinorDecomp.Wram.FastArithHook

/-!
# `Surface` from the contracts of its parts

`surfaceContract_of_contracts` gives `SurfaceContract` (`Drivers/SurfaceContract.lean`) from the
program of Lemma 10.1 (`lemma101_program` of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)), the program of
the paste into a cell (`cellPasteContract`) and the threshold tester of `Drivers/CappedFits.lean`.

* **The wall.** A labelled wall `W` with `W.IsWall J Q` gives the wall `W.toWall hW` of Lemma
  10.1 with the same words (`surf_isWallWords`), and each of its rows lies in the same row of `W`
  (`surf_toWall_rowVerts`). So the output of Lemma 10.1 is an output of `Surface`
  (`surfaceResult_of_lemma101`).
* **The memory.** The program of Lemma 10.1 drops its work area in its post. `surfaceSpec` asks
  for the cells around the answer as blocks, and `surf_meets_reclaim` takes them back.
* **The time.** `surfEntryBud` bounds the budget of the program of Lemma 10.1 by a function of
  the code of `H` and the size of `J`, and it is almost linear (`almostLinear_surfEntryBud`).
* **The threshold.** The threshold `θ` is computable. It uses the constants of the almost linear
  costs of Lemmas 13.1, 10.7 and 10.8, which their contracts give only as computable functions. So
  no closed formula evaluates it. `exists_surfaceFits_of_computable` gives, for any computable
  `θ`, a computable `θ' ≥ θ` with a threshold tester (it runs a capped evaluator of the code of
  `θ'`). A larger threshold keeps the bounds of `SurfaceContract` true, so `θ'` is the threshold.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep

/-! ## The wall of a labelled wall -/

private theorem surf_toWall_subdiv {W : LabelledWall} {G : Graph} {Q : ℕ} (hW : W.IsWall G Q) :
    (W.toWall hW).subdiv = W.toSubdivision hW := rfl

/-- In `W.toWall hW`, the path of an edge `e` of the elementary wall is the path of `W` at an
index of `e`. -/
theorem surf_toWall_edgePath {W : LabelledWall} {G : Graph} {Q : ℕ} (hW : W.IsWall G Q)
    {e : Sym2 ℕ} (he : ∃ k : Fin (elemWallEdgePairs Q).length,
      s((elemWallEdgePairs Q)[k].1, (elemWallEdgePairs Q)[k].2) = e) :
    ∃ k : Fin (elemWallEdgePairs Q).length,
      s((elemWallEdgePairs Q)[k].1, (elemWallEdgePairs Q)[k].2) = e ∧
      (W.toWall hW).subdiv.edgePath e = W.edgePaths.getD k.1 ⟨[], []⟩ := by
  refine ⟨he.choose, he.choose_spec, ?_⟩
  rw [surf_toWall_subdiv]
  unfold LabelledWall.toSubdivision
  dsimp only
  rw [dite_eq_left he]

/-- Each edge of the elementary wall has an index in `elemWallEdgePairs`. -/
theorem surf_edge_index {Q u v : ℕ} (hadj : (elemWallAdj Q Q).Adj u v) :
    ∃ k : Fin (elemWallEdgePairs Q).length,
      s((elemWallEdgePairs Q)[k].1, (elemWallEdgePairs Q)[k].2) = s(u, v) := by
  rcases elemWallAdj_iff_mem_elemWallEdgePairs.mp hadj with h | h
  · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨k, hk⟩, by simp [hget]⟩
  · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨k, hk⟩, by simp [hget, Sym2.eq_swap]⟩

/-- **Row `i` of `W.toWall hW` lies in row `i` of `W`.** A branch vertex of the row is a branch
vertex of `W` in the same row. A vertex on the path of an edge `uv` of the row lies on the path
of `W` at the index of `uv`, and both ends of that index are `u` and `v`. -/
theorem surf_toWall_rowVerts {W : LabelledWall} {G : Graph} {Q : ℕ} (hW : W.IsWall G Q)
    (i : ℕ) : (W.toWall hW).rowVerts i ⊆ W.rowVerts i := by
  rcases W with ⟨WQ, vm, ep⟩
  obtain rfl : WQ = Q := hW.1
  intro x hx
  rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hx⟩
  · exact Or.inl ⟨u, hu, rfl⟩
  · obtain ⟨k, hks, hkp⟩ := surf_toWall_edgePath hW (surf_edge_index hadj)
    rw [hkp] at hx
    refine Or.inr ⟨k, ?_, ?_, hx⟩
    · rcases Sym2.eq_iff.mp hks with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1]; exact hu
      · rw [h1]; exact hv
    · rcases Sym2.eq_iff.mp hks with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [h2]; exact hv
      · rw [h2]; exact hu

/-- Both ends of an entry of `elemWallEdgePairs Q` are vertices of the elementary wall. -/
theorem surf_pair_mem {Q : ℕ} {p : ℕ × ℕ} (hp : p ∈ elemWallEdgePairs Q) :
    p.1 ∈ elemWallVerts Q Q ∧ p.2 ∈ elemWallVerts Q Q := by
  rcases mem_elemWallEdgePairs_iff.mp hp with
    ⟨i, hi, j, hj, hc1, hc2, rfl⟩ | ⟨i, hi, j, hj, _, hc1, hc2, rfl⟩
  · simp only [elemWallVerts, List.mem_toFinset, List.mem_map]
    exact ⟨⟨(i, j), mem_elemWallCoords_iff.mpr ⟨hi, by wr_omega, hc1⟩, rfl⟩,
      ⟨(i, j + 1), mem_elemWallCoords_iff.mpr ⟨hi, hj, hc2⟩, rfl⟩⟩
  · simp only [elemWallVerts, List.mem_toFinset, List.mem_map]
    exact ⟨⟨(i, j), mem_elemWallCoords_iff.mpr ⟨by wr_omega, hj, hc1⟩, rfl⟩,
      ⟨(i + 1, j), mem_elemWallCoords_iff.mpr ⟨hi, hj, hc2⟩, rfl⟩⟩

/-- **The words of a labelled wall are the words of its wall.** -/
theorem surf_isWallWords {W : LabelledWall} {G : Graph} {Q : ℕ} (hW : W.IsWall G Q) :
    IsWallWords (W.toWall hW) W.encode := by
  rcases W with ⟨WQ, vm, ep⟩
  obtain rfl : WQ = Q := hW.1
  have hlen : ep.length = (elemWallEdgePairs WQ).length := hW.2.2.2.1
  refine ⟨vm, ep, rfl, fun u _ => rfl, fun u _ v _ hadj => ?_, fun P hP => ?_⟩
  · obtain ⟨k, -, hkp⟩ := surf_toWall_edgePath hW (surf_edge_index hadj)
    rw [hkp]
    have hk : k.1 < ep.length := by rw [hlen]; exact k.2
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hP
    have hk' : k < (elemWallEdgePairs WQ).length := by rw [← hlen]; exact hk
    have hpair := List.getElem_mem hk'
    obtain ⟨hm1, hm2⟩ := surf_pair_mem hpair
    refine ⟨_, hm1, _, hm2, elemWallAdj_iff_mem_elemWallEdgePairs.mpr (Or.inl hpair), ?_⟩
    obtain ⟨k', hk's, hk'p⟩ := surf_toWall_edgePath hW (e := s((elemWallEdgePairs WQ)[k].1,
      (elemWallEdgePairs WQ)[k].2)) ⟨⟨k, hk'⟩, rfl⟩
    rw [hk'p]
    have hnd := elemWallEdgePairs_sym2_nodup WQ
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have h1 : ((elemWallEdgePairs WQ).map fun e => s(e.1, e.2))[k'.1]'(by simp) =
        ((elemWallEdgePairs WQ).map fun e => s(e.1, e.2))[k]'(by simp; exact hk') := by
      simpa using hk's
    have hfin := hinj (a₁ := ⟨k'.1, by simp⟩) (a₂ := ⟨k, by simpa using hk'⟩) h1
    have hkk : k'.1 = k := by simpa using congrArg Fin.val hfin
    rw [hkk, List.getD_eq_getElem _ _ hk]

/-! ## Taking back cells that depend on the output -/

/-- **Take back the cells of `D z o` after a run**, where `z` is the witness of the post. This is
`tri_reclaim` with cells that may depend on the witness `z` and the outcome `o`. -/
theorem surf_tri_reclaim {ι : Type*} {w : ℕ} {p : Program} {P : Regs → Assn} {s : Stmt}
    {Q : ι → Outcome → Regs → Assn} {D : ι → Outcome → Set ℕ}
    (ht : Tri w p P s (fun o ρ => (⨆ z, Q z o ρ) * Assn.gc))
    (hD : ∀ ρ h c, P ρ h c → ∀ z o ρ' h' c', Q z o ρ' h' c' →
      ∀ a ∈ D z o, h a ≠ none ∧ h' a = none) :
    Tri w p P s (fun o ρ => ⨆ z, Q z o ρ * ⨆ m, Assn.cells (D z o) m) := by
  classical
  intro st ω h hf c hPh hd hin hok hwo
  obtain ⟨o, st', k, h', c', hrun, hQgc, hd', hin', hok', hk⟩ :=
    ht st ω h hf c hPh hd hin hok hwo
  rw [Assn.mul_gc_mul_gc] at hQgc
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hQ1, hgc⟩ := hQgc
  obtain ⟨z, hQ1⟩ := (Assn.iSup_apply _ _ _).mp hQ1
  have hown : ∀ a ∈ D z o, h a ≠ none := fun a ha => (hD _ _ _ hPh z o _ _ _ hQ1 a ha).1
  have hQn : ∀ a ∈ D z o, h1 a = none := fun a ha => (hD _ _ _ hPh z o _ _ _ hQ1 a ha).2
  have hfD : ∀ a ∈ D z o, hf a = none := fun a ha =>
    (hd a).resolve_left (hown a ha)
  let hB : Heap := Heap.restrict (D z o) st'.mem
  let h2' : Heap := fun a => if a ∈ D z o then none else h2 a
  have hB_in : ∀ a, a ∈ D z o → hB a = some (st'.mem a) := fun a ha =>
    Heap.restrict_apply_of_mem ha
  have hB_out : ∀ a, a ∉ D z o → hB a = none := fun a ha => Heap.restrict_apply_of_not_mem ha
  have d1 : h1.Disjoint hB := fun a => by
    by_cases ha : a ∈ D z o
    · exact Or.inl (hQn a ha)
    · exact Or.inr (hB_out a ha)
  have d2 : (h1.union hB).Disjoint h2' := fun a => by
    by_cases ha : a ∈ D z o
    · exact Or.inr (by simp [h2', ha])
    · rcases hd12 a with h | h
      · exact Or.inl (by rw [Heap.union_apply, h, hB_out a ha]; rfl)
      · exact Or.inr (by simp [h2', ha, h])
  have hoff : ∀ a, a ∉ D z o → ((h1.union hB).union h2') a = (h1.union h2) a := fun a ha => by
    simp only [Heap.union_apply, hB_out a ha, h2', ha, ite_false]
    cases h1 a <;> rfl
  have hon : ∀ a, a ∈ D z o → ((h1.union hB).union h2') a = some (st'.mem a) := fun a ha => by
    simp only [Heap.union_apply, hQn a ha, hB_in a ha]
    rfl
  refine ⟨o, st', k, (h1.union hB).union h2', c1 + 0 + c2, hrun, ?_, ?_, ?_, ?_, by wr_omega⟩
  · refine ⟨h1.union hB, h2', c1 + 0, c2, d2, rfl, rfl, (Assn.iSup_apply _ _ _).mpr ⟨z,
      ⟨h1, hB, c1, 0, d1, rfl, rfl, hQ1, ?_⟩⟩, ?_⟩
    · exact (Assn.iSup_apply _ _ _).mpr ⟨st'.mem, rfl, rfl⟩
    · exact hgc
  · intro a
    by_cases ha : a ∈ D z o
    · exact Or.inr (hfD a ha)
    · rw [hoff a ha]; exact hd' a
  · intro a v hv
    by_cases ha : a ∈ D z o
    · rw [Heap.union_apply, hon a ha] at hv
      cases hv; rfl
    · rw [Heap.union_apply, hoff a ha] at hv
      exact hin' a v (by rw [Heap.union_apply]; exact hv)
  · intro a v hv
    by_cases ha : a ∈ D z o
    · obtain ⟨v0, hv0⟩ := Option.ne_none_iff_exists'.mp (hown a ha)
      exact hok a v0 hv0
    · rw [hoff a ha] at hv
      exact hok' a v hv

/-- **Take back the cells of `D x args v z` after a call**, where `z` is the witness of the post.
-/
theorem surf_meets_reclaim {α ι : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {Q : α → List ℕ → ℕ → ι → Assn} {D : α → List ℕ → ℕ → ι → Set ℕ} (hS : Meets w p f S)
    (hpost : ∀ x args v, S.post x args v ≤ (⨆ z, Q x args v z) * Assn.gc)
    (hD : ∀ x args h c, S.pre x args h c → ∀ v z h' c', Q x args v z h' c' →
      ∀ a ∈ D x args v z, h a ≠ none ∧ h' a = none) :
    Meets w p f ⟨S.pre, fun x args v => ⨆ z, Q x args v z * ⨆ m, Assn.cells (D x args v z) m⟩ := by
  obtain ⟨body, hb, ht⟩ := hS
  refine ⟨body, hb, fun x args => ?_⟩
  have ht' := (ht x args).mono_post (Q' := fun o _ => (⨆ z, Q x args o.value z) * Assn.gc)
    (fun o _ => hpost x args o.value)
  refine surf_tri_reclaim (Q := fun z o _ => Q x args o.value z)
    (D := fun z o => D x args o.value z) ht' (fun ρ h c hP z o ρ' h' c' hq => ?_)
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  exact hD x args h c hpre o.value z h' c' hq

/-- Two intervals of cells, one after the other, give two blocks. -/
theorem surf_cells_two_blocks {a b c d : ℕ} (hbc : b ≤ c) :
    (⨆ m, Assn.cells (Set.Ico a b ∪ Set.Ico c d) m) ≤
      Assn.block a (b - a) * Assn.block c (d - c) := by
  refine iSup_le fun m => ?_
  have hdis : Disjoint (Set.Ico a b) (Set.Ico c d) := by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    simp only [Set.mem_Ico] at hx hx'
    wr_omega
  rw [Assn.cells_union hdis]
  have hI : ∀ a b : ℕ, Set.Ico a b = Set.Ico a (a + (b - a)) := fun a b => by
    rcases Nat.le_total a b with h | h
    · rw [Nat.add_sub_cancel' h]
    · rw [Set.Ico_eq_empty_of_le h, Set.Ico_eq_empty_of_le (by wr_omega)]
  refine Assn.mul_le_mul_of_le ?_ ?_
  · rw [hI a b]
    exact le_trans (le_iSup (fun m => Assn.cells (Set.Ico a (a + (b - a))) m) m)
      (block_of_cells a (b - a))
  · rw [hI c d]
    exact le_trans (le_iSup (fun m => Assn.cells (Set.Ico c (c + (d - c))) m) m)
      (block_of_cells c (d - c))


private theorem surf_union_ne_none_left {h₁ h₂ : Heap} {a : ℕ} (h : h₁ a ≠ none) :
    (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]
  cases h₁a : h₁ a with
  | none => exact absurd h₁a h
  | some v => simp

private theorem surf_union_ne_none_right {h₁ h₂ : Heap} {a : ℕ} (h : h₂ a ≠ none) :
    (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]
  cases h₁a : h₁ a with
  | none => simpa using h
  | some v => simp

/-- A cell `a ↦ v` owns no cell of `D` when `a` is not in `D`. -/
theorem surf_avoids_pointsTo {D : Set ℕ} {a v : ℕ} (ha : a ∉ D) : Avoids D (a ↦ v) := by
  rintro h c ⟨rfl, -⟩ b hb
  exact Heap.single_apply_of_ne fun e => ha (e ▸ hb)

/-- A procedure whose pre never holds meets its specification. -/
theorem surf_meets_of_false {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α} {body : Stmt}
    (hb : p.procs[f]? = some body) (hS : ∀ x args h c, S.pre x args h c → False) :
    Meets w p f S :=
  ⟨body, hb, fun x args _ _ h _ c hP => (hS x args h c (Assn.pure_mul_apply.mp hP).2).elim⟩

/-! ## The output of Lemma 10.1 as the output of `Surface` -/

/-- **The output of Lemma 10.1 is an output of `Surface`.** The rows of `W.toWall hW` that the
result names give the set `S` of rows: they are `3σ + 4` distinct rows below `Q`, and row `i` of
`W.toWall hW` lies in row `i` of `W` (`surf_toWall_rowVerts`). -/
theorem surfaceResult_of_lemma101 {H J : Graph} {W : LabelledWall} {Q σ : ℕ} (hW : W.IsWall J Q)
    {A : List ℕ} {R : SurfaceRendition} (h : Lemma101Result H J σ Q (W.toWall hW) A R) :
    SurfaceResult H J W σ A R := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, rows, hinj, hrows⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, Finset.univ.image fun i => (rows i).1, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range, hW.1]
    exact (rows i).2
  · rw [Finset.card_image_of_injective _ fun i j hij => hinj (Fin.ext hij), Finset.card_univ,
      Fintype.card_fin]
    wr_omega
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c, hc, v, hv, hrow⟩ := hrows i
    exact ⟨c, hc, v, hv, surf_toWall_rowVerts hW _ hrow⟩

/-! ## The budget -/

/-- The largest value of an almost linear function below `N + 1` is almost linear in `N`. -/
theorem surf_almostLinear_maxPrefix {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    (hT : AlmostLinear T) : AlmostLinear (fun p N => maxPrefix T p (N + 1)) := by
  obtain ⟨C, hC, hb⟩ := hT
  refine ⟨C, hC, fun p N k => ?_⟩
  have key : ∀ K, K ≤ N + 1 →
      (maxPrefix T p K : ℝ) ≤ C p k * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    intro K
    induction K with
    | zero => intro _; simp only [maxPrefix, Nat.cast_zero]; positivity
    | succ K ih =>
      intro hK
      simp only [maxPrefix, Nat.cast_max]
      refine max_le (ih (by wr_omega)) ((hb p K k).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hKN : (K : ℝ) ≤ N := by exact_mod_cast (by wr_omega : K ≤ N)
      exact Real.rpow_le_rpow (by positivity) (by wr_linarith) (by positivity)
  exact key (N + 1) le_rfl

theorem surfComputable_boundP : Computable boundP := by
  have hI : Computable (@List.headI ℕ _) := Primrec.list_headI.to_comp
  have : boundP = fun code => max code.headI 5 := by
    funext code; cases code <;> rfl
  rw [this]
  exact Primrec.nat_max.to_comp.comp hI (Computable.const 5)

/-- `σ` as the program computes it is computable. -/
theorem surfComputable_boundSigma {m : ℕ → ℕ → ℕ} {D : ℕ → ℕ} (hm : Computable₂ m)
    (hD : Computable D) : Computable (boundSigma m D) := by
  have hp := surfComputable_boundP
  have hDp : Computable (fun code : List ℕ => surfaceD D (boundP code)) := by
    unfold surfaceD
    exact Primrec.nat_max.to_comp.comp (hD.comp hp) (Computable.const 1)
  exact (computable_surfaceSigma hm).comp
    (Computable.pair hp (Computable.pair hDp computable_surfaceMeshBound))

/-- `Q` as the program computes it is computable. -/
theorem surfComputable_boundHeight {m : ℕ → ℕ → ℕ} {D : ℕ → ℕ} (hm : Computable₂ m)
    (hD : Computable D) : Computable (boundHeight m D) :=
  (computable_surfaceHeight wallStateHeight_computable).comp surfComputable_boundP
    (surfComputable_boundSigma hm hD)

/-- The time and memory of the entry of `Surface` for a graph `H` with words `code` and an input
graph of size `s`: the largest time of the program of Lemma 10.1 (`surfMainBudOf`) on inputs of
size at most `3s + 22Q² + 5`, plus `σ + 30`. The size of an input is the number of vertices of
the graph plus the length of the words of the graph and of the wall. -/
noncomputable def surfEntryBud (F : SurfFns) (T_D : ℕ → ℕ) (c1 : ℕ × ℕ → ℕ) (code : List ℕ)
    (s : ℕ) : ℕ :=
  maxPrefix (surfMainBudOf F T_D c1) code
      (3 * s + (22 * boundHeight F.m F.D code * boundHeight F.m F.D code + 5) + 1) +
    (boundSigma F.m F.D code + 30)

theorem almostLinear_surfEntryBud {F : SurfFns} {T_D : ℕ → ℕ} {c1 : ℕ × ℕ → ℕ}
    (hm : Computable₂ F.m) (hD : Computable F.D) (hTm : Computable F.T_m)
    (hc107 : Computable F.c107) (hFB : AlmostLinear F.FB)
    (h104 : AlmostLinear (lemma104Budget F.T_RM)) (hTD : Computable T_D) (hc1 : Computable c1) :
    AlmostLinear (surfEntryBud F T_D c1) := by
  have hQ := surfComputable_boundHeight hm hD
  have hσ := surfComputable_boundSigma hm hD
  have hb : Computable fun code : List ℕ =>
      22 * boundHeight F.m F.D code * boundHeight F.m F.D code + 5 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 22) hQ) hQ) (Computable.const 5)
  have h1 := (surf_almostLinear_maxPrefix (almostLinear_surfMainBudOf hm hD hTm hc107 hFB h104 hTD
    hc1)).comp_size_linear (a := fun _ => 3) (Computable.const 3) hb
  exact h1.add (AlmostLinear.of_computable_const
    (Primrec.nat_add.to_comp.comp hσ (Computable.const 30)))

/-- The budget of Lemma 10.1 on the input of `Surface`, plus `σ + 30`, is at most
`surfEntryBud`: the input has size at most `3s + 22Q² + 5`. -/
theorem surf_bud_le {F : SurfFns} {T_D : ℕ → ℕ} {c1 : ℕ × ℕ → ℕ} {H J : Graph}
    {W : LabelledWall} (hW : W.IsWall J (boundHeight F.m F.D H.encode)) :
    surfMainBud F T_D c1 H (J.n + J.encode.length + W.encode.length) +
        (boundSigma F.m F.D H.encode + 30) ≤ surfEntryBud F T_D c1 H.encode J.size := by
  rw [surfMainBud_eq_of]
  unfold surfEntryBud
  have h1 := LabelledWall.encode_length_le hW
  have h2 := graph_encode_length J
  have hs : J.size = J.n + J.m := rfl
  generalize 22 * boundHeight F.m F.D H.encode * boundHeight F.m F.D H.encode = q at *
  have := le_maxPrefix (f := surfMainBudOf F T_D c1) (q := H.encode)
    (n := J.n + J.encode.length + W.encode.length) (k := 3 * J.size + (q + 5) + 1) (by wr_omega)
  wr_omega

/-! ## The entry of `Surface` -/

/-- The places of an output of Lemma 10.1: the places `a`, `j`, `wp`, `h` of the inputs and the
header, the place `y` of the words, and the answer `(Al, R)`. -/
structure SurfOut where
  /-- The place of the words of `H`. -/
  a : ℕ
  /-- The place of the words of `G`. -/
  j : ℕ
  /-- The place of the words of the wall. -/
  wp : ℕ
  /-- The place of the header. -/
  h : ℕ
  /-- The place of the answer. -/
  y : ℕ
  /-- The deleted vertices. -/
  Al : List ℕ
  /-- The surface rendition. -/
  R : SurfaceRendition

/-- The post of `lemma101Spec` for one output `z`. -/
noncomputable def surfPostQ (F : SurfFns) (T_D : ℕ → ℕ) (c1 : ℕ × ℕ → ℕ) (x : SurfIdx)
    (args : List ℕ) (v : ℕ) (z : SurfOut) : Assn :=
  ⌜args = [z.a, x.H.encode.length, z.j, x.G.encode.length, z.wp, x.wallEnc.length, z.h] ∧
      Lemma101Result x.H x.G (lemma101Sigma F.m F.D x.H.encode) x.hW x.W z.Al z.R ∧
      z.h + 2 ≤ z.y ∧ z.y + (surfaceOutWords z.Al z.R).length ≤ v ∧
      v ≤ z.h + surfMainBud F T_D c1 x.H (x.G.n + x.G.encode.length + x.wallEnc.length)⌝ *
    (Assn.list z.a x.H.encode * Assn.list z.j x.G.encode * Assn.list z.wp x.wallEnc *
      (z.h ↦ z.y) * (z.h + 1 ↦ (surfaceOutWords z.Al z.R).length) *
      Assn.list z.y (surfaceOutWords z.Al z.R) * Assn.free v x.rem)

/-- The cells that the program of Lemma 10.1 leaves out of its post: between the header and the
answer, and between the answer and the end `v`. -/
def surfGap (z : SurfOut) (v : ℕ) : Set ℕ :=
  Set.Ico (z.h + 2) z.y ∪ Set.Ico (z.y + (surfaceOutWords z.Al z.R).length) v

/-- **The program of Lemma 10.1 gives back the cells around its answer**: its post owns the cells
of `surfGap` again. -/
theorem surf_main_reclaim {w : ℕ} {p : Program} {f : ℕ} {F : SurfFns} {T_D : ℕ → ℕ}
    {c1 : ℕ × ℕ → ℕ} (hS : Meets w p f (lemma101Spec w F T_D c1)) :
    Meets w p f ⟨(lemma101Spec w F T_D c1).pre, fun x args v =>
      ⨆ z, surfPostQ F T_D c1 x args v z * ⨆ m, Assn.cells (surfGap z v) m⟩ := by
  refine surf_meets_reclaim hS (fun x args v => ?_) (fun x args h c hpre v z h' c' hq => ?_)
  · refine le_trans ?_ (Assn.le_mul_gc _)
    dsimp only [lemma101Spec]
    refine iSup_le fun a => iSup_le fun j => iSup_le fun wp => iSup_le fun h => iSup_le fun y =>
      iSup_le fun Al => iSup_le fun R => ?_
    refine Assn.le_iSup_of (⟨a, j, wp, h, y, Al, R⟩ : SurfOut) (le_of_eq ?_)
    simp only [surfPostQ, mul_assoc]
  · dsimp only [lemma101Spec] at hpre
    simp only [Assn.iSup_apply] at hpre
    obtain ⟨a0, j0, wp0, h0, hX⟩ := hpre
    obtain ⟨h1, hB, c1', cB, -, rfl, -, hX1, -⟩ := hX
    obtain ⟨h2, hfr, c2, cfr, hd2, rfl, -, hX2, hfrL⟩ := hX1
    obtain ⟨h3, hWl, c3, cW, hd3, rfl, -, hX3, hWL⟩ := hX2
    obtain ⟨h4, hJ, c4, cJ, hd4, rfl, -, hX4, hJL⟩ := hX3
    obtain ⟨h5, hH, c5, cH, -, rfl, -, ⟨hφ, -, -⟩, hHL⟩ := hX4
    simp only [surfPostQ] at hq
    obtain ⟨hψ, hrest⟩ := Assn.pure_mul_apply.mp hq
    have e := hφ.1.symm.trans hψ.1
    simp only [List.cons.injEq, and_true, true_and] at e
    obtain ⟨ea, ej, ewp, eh⟩ := e
    obtain ⟨-, -, hy, hyv, hvB⟩ := hψ
    have ofr := owns_list h0 (List.replicate (surfMainBud F T_D c1 x.H
      (x.G.n + x.G.encode.length + x.wallEnc.length) + x.rem) 0) hfr cfr hfrL
    have oH := owns_list a0 x.H.encode hH cH hHL
    have oJ := owns_list j0 x.G.encode hJ cJ hJL
    have oW := owns_list wp0 x.wallEnc hWl cW hWL
    simp only [List.length_replicate] at ofr
    have hsub : surfGap z v ⊆ Set.Ico h0 (h0 + (surfMainBud F T_D c1 x.H
        (x.G.n + x.G.encode.length + x.wallEnc.length) + x.rem)) := by
      intro b hb
      simp only [surfGap, Set.mem_union, Set.mem_Ico] at hb
      simp only [Set.mem_Ico]
      wr_omega
    have dis : ∀ (s : ℕ) (l : List ℕ) (hl : ∀ b ∈ Set.Ico s (s + l.length), b ∈
        Set.Ico h0 (h0 + (surfMainBud F T_D c1 x.H (x.G.n + x.G.encode.length + x.wallEnc.length) +
          x.rem)) → False), Disjoint (surfGap z v) (Set.Ico s (s + l.length)) :=
      fun s l hl => Set.disjoint_left.mpr fun b hb hb' => hl b hb' (hsub hb)
    have dH : Disjoint (surfGap z v) (Set.Ico z.a (z.a + x.H.encode.length)) := by
      rw [← ea]
      refine dis a0 x.H.encode fun b hb hb' => ?_
      rcases hd2 b with h | h
      · exact surf_union_ne_none_left (surf_union_ne_none_left
          (surf_union_ne_none_right (oH b hb))) h
      · exact ofr b hb' h
    have dJ : Disjoint (surfGap z v) (Set.Ico z.j (z.j + x.G.encode.length)) := by
      rw [← ej]
      refine dis j0 x.G.encode fun b hb hb' => ?_
      rcases hd2 b with h | h
      · exact surf_union_ne_none_left (surf_union_ne_none_right (oJ b hb)) h
      · exact ofr b hb' h
    have dW : Disjoint (surfGap z v) (Set.Ico z.wp (z.wp + x.wallEnc.length)) := by
      rw [← ewp]
      refine dis wp0 x.wallEnc fun b hb hb' => ?_
      rcases hd2 b with h | h
      · exact surf_union_ne_none_right (oW b hb) h
      · exact ofr b hb' h
    have dO : Disjoint (surfGap z v)
        (Set.Ico z.y (z.y + (surfaceOutWords z.Al z.R).length)) := by
      refine Set.disjoint_left.mpr fun b hb hb' => ?_
      simp only [surfGap, Set.mem_union, Set.mem_Ico] at hb hb'
      wr_omega
    have dF : Disjoint (surfGap z v) (Set.Ico v (v + (List.replicate x.rem 0).length)) := by
      refine Set.disjoint_left.mpr fun b hb hb' => ?_
      simp only [surfGap, Set.mem_union, Set.mem_Ico] at hb hb'
      wr_omega
    have av := Avoids.mul (Avoids.mul (Avoids.mul (Avoids.mul (Avoids.mul (Avoids.mul
      (avoids_list _ _ dH) (avoids_list _ _ dJ)) (avoids_list _ _ dW))
      (surf_avoids_pointsTo (a := z.h) (v := z.y) fun hb => by
        simp only [surfGap, Set.mem_union, Set.mem_Ico] at hb; wr_omega))
      (surf_avoids_pointsTo (a := z.h + 1) (v := (surfaceOutWords z.Al z.R).length) fun hb => by
        simp only [surfGap, Set.mem_union, Set.mem_Ico] at hb; wr_omega))
      (avoids_list _ _ dO)) (avoids_list v (List.replicate x.rem 0) dF)
    intro b hb
    refine ⟨surf_union_ne_none_left (surf_union_ne_none_right (ofr b (hsub hb))), ?_⟩
    exact av h' c' hrest b hb

/-- The pre of `Surface` gives the pre of Lemma 10.1, with the extra time and memory as garbage. -/
theorem surf_pre_le {w : ℕ} {F : SurfFns} {T_D : ℕ → ℕ} {c1 : ℕ × ℕ → ℕ} {H J : Graph}
    {W : LabelledWall} {r : ℕ} {args : List ℕ}
    (hW : W.IsWall J (boundHeight F.m F.D H.encode)) (hH5 : 5 ≤ H.n) :
    (surfaceSpec w (boundHeight F.m F.D) (boundSigma F.m F.D) (surfEntryBud F T_D c1)).pre
        (H, J, W, r) args ≤
      (lemma101Spec w F T_D c1).pre ⟨H, J, boundHeight F.m F.D H.encode, W.toWall hW, W.encode,
        surfEntryBud F T_D c1 H.encode J.size -
          surfMainBud F T_D c1 H (J.n + J.encode.length + W.encode.length) + r⟩ args * Assn.gc := by
  have hb := surf_bud_le (T_D := T_D) (c1 := c1) hW
  have h5 : 5 ≤ H.encode.headD 0 := hH5
  dsimp only [surfaceSpec, lemma101Spec]
  simp only [mul_assoc]
  refine iSup_le fun a => iSup_le fun j => iSup_le fun wp => iSup_le fun h => ?_
  rw [Assn.pure_mul_le]
  rintro ⟨hargs, hHs, hnp, hJs, hmin, -, ha, hj, hwp, hh⟩
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of a (Assn.le_iSup_of j
    (Assn.le_iSup_of wp (Assn.le_iSup_of h le_rfl)))) le_rfl)
  rw [mul_assoc]
  refine Assn.le_pure_mul ⟨hargs, hHs, hnp, hJs.1, hmin, (boundHeight_eq h5),
    surf_isWallWords hW, by rw [← boundSigma_eq h5]; wr_omega, by wr_omega, ha, hj, hwp,
    by wr_omega⟩ ?_
  rw [show surfMainBud F T_D c1 H (J.n + J.encode.length + W.encode.length) +
      (surfEntryBud F T_D c1 H.encode J.size -
        surfMainBud F T_D c1 H (J.n + J.encode.length + W.encode.length) + r) =
      surfEntryBud F T_D c1 H.encode J.size + r by wr_omega,
    Assn.credits_sub (surfEntryBud F T_D c1 H.encode J.size : ℤ)
      (surfMainBud F T_D c1 H (J.n + J.encode.length + W.encode.length) : ℤ)]
  simp only [← mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))

theorem surf_outWords_eq (A : List ℕ) (R : SurfaceRendition) :
    surfaceOutWords A R = surfaceWords A R := rfl

/-- The post of Lemma 10.1, with the cells around the answer, gives the post of `Surface`. -/
theorem surf_post_le {w : ℕ} {F : SurfFns} {T_D : ℕ → ℕ} {c1 : ℕ × ℕ → ℕ} {H J : Graph}
    {W : LabelledWall} {r : ℕ} {args : List ℕ} {v : ℕ}
    (hW : W.IsWall J (boundHeight F.m F.D H.encode))
    (hσ : boundSigma F.m F.D H.encode = lemma101Sigma F.m F.D H.encode) (z : SurfOut) :
    surfPostQ F T_D c1 ⟨H, J, boundHeight F.m F.D H.encode, W.toWall hW, W.encode,
        surfEntryBud F T_D c1 H.encode J.size -
          surfMainBud F T_D c1 H (J.n + J.encode.length + W.encode.length) + r⟩ args v z *
      (⨆ m, Assn.cells (surfGap z v) m) ≤
    (surfaceSpec w (boundHeight F.m F.D) (boundSigma F.m F.D) (surfEntryBud F T_D c1)).post
        (H, J, W, r) args v * Assn.gc := by
  have hb := surf_bud_le (T_D := T_D) (c1 := c1) hW
  dsimp only [surfPostQ, surfaceSpec, surfGap]
  refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
  rw [Assn.pure_mul_le]
  rintro ⟨hargs, hres, hy, hyv, hvB⟩
  refine le_trans (Assn.mul_le_mul_of_le le_rfl (surf_cells_two_blocks (by wr_omega))) ?_
  rw [show surfEntryBud F T_D c1 H.encode J.size -
      surfMainBud F T_D c1 H (J.n + J.encode.length + W.encode.length) + r =
      r + (surfEntryBud F T_D c1 H.encode J.size -
        surfMainBud F T_D c1 H (J.n + J.encode.length + W.encode.length)) by wr_omega, Assn.free_add']
  simp only [surf_outWords_eq] at hyv ⊢
  rw [hσ]
  sep_exists z.a, z.j, z.wp, z.h, z.y, z.Al, z.R
  all_goals exact surfaceResult_of_lemma101 hW hres


/-- **The entry of `Surface`**: where the program of Lemma 10.1 meets `lemma101Spec`, it meets
`surfaceSpec` with the height `boundHeight`, the bound `boundSigma` and the time `surfEntryBud`.
The cells around the answer come back by `surf_main_reclaim`, and the extra time and memory are
garbage. -/
theorem surf_entry_meets {w : ℕ} {p : Program} {f : ℕ} {F : SurfFns} {T_D : ℕ → ℕ}
    {c1 : ℕ × ℕ → ℕ} (hS : Meets w p f (lemma101Spec w F T_D c1)) :
    Meets w p f (surfaceSpec w (boundHeight F.m F.D) (boundSigma F.m F.D)
      (surfEntryBud F T_D c1)) := by
  have h1 := (surf_main_reclaim hS).conseq
    (S' := ⟨fun x args => (lemma101Spec w F T_D c1).pre x args * Assn.gc, fun x args v =>
      ⨆ z, surfPostQ F T_D c1 x args v z * ⨆ m, Assn.cells (surfGap z v) m⟩)
    (fun x args => le_rfl) (fun x args v => Assn.le_mul_gc _)
  refine h1.weaken fun y args _ h c _ hpre => ?_
  obtain ⟨H, J, W, r⟩ := y
  have hφ : H.IsSimple ∧ ¬ H.EmbedsIn 2 True ∧ W.IsWall J (boundHeight F.m F.D H.encode) := by
    dsimp only [surfaceSpec] at hpre
    simp only [Assn.iSup_apply, mul_assoc] at hpre
    obtain ⟨_, _, _, _, hX⟩ := hpre
    obtain ⟨⟨-, hHs, hnp, -, -, hW, -⟩, -⟩ := Assn.pure_mul_apply.mp hX
    exact ⟨hHs, hnp, hW⟩
  obtain ⟨hHs, hnp, hW⟩ := hφ
  have hH5 := five_le_n_of_not_planar hHs hnp
  exact ⟨⟨H, J, boundHeight F.m F.D H.encode, W.toWall hW, W.encode,
    surfEntryBud F T_D c1 H.encode J.size -
      surfMainBud F T_D c1 H (J.n + J.encode.length + W.encode.length) + r⟩,
    surf_pre_le hW hH5 h c hpre, fun v => iSup_le fun z => surf_post_le hW (boundSigma_eq hH5) z⟩

/-! ## The contract -/

/-- The module of `Surface`: the module of Lemma 10.1 with the prefix `S.` and the module of the
threshold tester with the prefix `F.`. -/
def surfContractMod (mS mF : Module String) : Module String :=
  ⟨(renameModule ("S." ++ ·) mS).procs ++ (renameModule ("F." ++ ·) mF).procs⟩

theorem surfContractMod_names (mS mF : Module String) :
    (surfContractMod mS mF).names = mS.names.map ("S." ++ ·) ++ mF.names.map ("F." ++ ·) := by
  have e : (surfContractMod mS mF).names =
      (renameModule ("S." ++ ·) mS).names ++ (renameModule ("F." ++ ·) mF).names := by
    simp [surfContractMod, Module.names]
  rw [e, renameModule_names, renameModule_names]

private theorem surf_pref_inj (q : String) : Function.Injective (q ++ ·) := by
  intro a b h
  have hl : (q ++ a).toList = (q ++ b).toList := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private theorem surf_pref_ne (a b : String) : "S." ++ a ≠ "F." ++ b := by
  intro h
  have hl := congrArg (fun s => s.toList.take 2) h
  simp only [String.toList_append] at hl
  rw [List.take_append_of_le_length (by decide), List.take_append_of_le_length (by decide)] at hl
  exact absurd hl (by decide)

/-- **`Surface` from the contracts of its parts** (Lemma 10.1, and the module
table). From the contracts of Lemma 13.1, Lemma 10.7, Lemma 10.8, Lemma 8.1 and Lemma
14.1, with the program of the paste into a cell (`cellPasteContract`), `Surface` meets its
contract. The entry is the program of Lemma 10.1, the bound entry is its bound evaluator, and the
fits entry is the tester of `exists_surfaceFits_of_computable` for a threshold above the one that
the costs need. -/
theorem surfaceContract_of_contracts (hC1 : Lemma131Contract) (h107 : Lemma107Hyp)
    (h107c : Lemma107Contract h107) (hSplitH : DiskSplitHyp) (hSplit : DiskSplitContract hSplitH)
    (hCyl : CylinderContract) (hRM : RootedMinorContract) : SurfaceContract := by
  obtain ⟨F, T_D, c1, T_Q, mod, hFm, hFD, hc1, hTQ, hTD, hTm, hc107, hFB, h104, hnr, hnd, hmain,
    hbnd, hmeets⟩ := lemma101_program hC1 h107 h107c hSplitH hSplit hCyl hRM cellPasteContract
  have hm : Computable₂ F.m := hFm ▸ hSplitH.hm_comp
  have hD : Computable F.D := hFD ▸ h107.D_comp
  have hTal := almostLinear_surfEntryBud hm hD hTm hc107 hFB h104 hTD hc1
  have hσc := surfComputable_boundSigma hm hD
  have hQc := surfComputable_boundHeight hm hD
  have hTbc := surfComputable_boundsCost hm hTm hD hTD hTQ
  have hTbal : AlmostLinear (fun code (_ : ℕ) => boundsCost F.m F.T_m F.D T_D T_Q code) :=
    AlmostLinear.of_computable_const hTbc
  obtain ⟨θT, hθTc, hθT⟩ := AlmostLinear.surf_threshold hTal
  obtain ⟨θb, hθbc, hθb⟩ := AlmostLinear.surf_threshold hTbal
  let θ : List ℕ → ℕ := fun code =>
    max (max (θT code) (θb code)) (max (boundSigma F.m F.D code) (boundHeight F.m F.D code))
  have hθc : Computable θ := Primrec.nat_max.to_comp.comp
    (Primrec.nat_max.to_comp.comp hθTc hθbc) (Primrec.nat_max.to_comp.comp hσc hQc)
  obtain ⟨θ', dFits, dT, T_f, mF, fE, hθ'c, hθθ', hTf, hTf_poly, hfnr, hfnd, hfE, hfm⟩ :=
    exists_surfaceFits_of_computable hθc
  have hpow : ∀ N : ℕ, N ≤ (N + 2) ^ 3 := fun N =>
    le_trans (Nat.le_add_right N 2) (Nat.le_self_pow (by norm_num) _)
  refine ⟨boundSigma F.m F.D, boundHeight F.m F.D, θ', 3, dFits, dT, surfEntryBud F T_D c1, T_f,
    fun code _ => boundsCost F.m F.T_m F.D T_D T_Q code, hσc, hQc, hθ'c, hTal, hTf, hTbal,
    hTf_poly,
    fun _ => ten_le_surfaceSigma _ _ _ _, fun _ => le_surfaceHeight _ _ _,
    fun code N hN' => ?_, surfContractMod mod mF, "S." ++ "sp.main", "F." ++ fE,
    "S." ++ "sb:bounds", ?_, ?_, ?_, ?_, ?_, fun w p idx hpl => ?_⟩
  · -- The tester's threshold `θ'` is at least `θ`, so `θ' code ≤ N` gives `θ code ≤ N`.
    have hN : θ code ≤ N := (hθθ' code).trans hN'
    have h1 : θT code ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have h2 : θb code ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have h3 : boundSigma F.m F.D code ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have h4 : boundHeight F.m F.D code ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    exact ⟨h3.trans (hpow N), h4.trans (hpow N), hθT code N h1, hθb code N h2⟩
  · intro q hq idx'
    rcases List.mem_append.mp hq with h | h
    · exact renameModule_noRand _ hnr q h idx'
    · exact renameModule_noRand _ hfnr q h idx'
  · rw [surfContractMod_names]
    refine List.nodup_append.mpr ⟨hnd.map (surf_pref_inj _), hfnd.map (surf_pref_inj _),
      fun a ha b hb => ?_⟩
    obtain ⟨a', -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', -, rfl⟩ := List.mem_map.mp hb
    exact surf_pref_ne a' b'
  · rw [surfContractMod_names]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hmain, rfl⟩)
  · rw [surfContractMod_names]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hfE, rfl⟩)
  · rw [surfContractMod_names]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hbnd, rfl⟩)
  have hS := placed_of_renameModule (f := ("S." ++ ·)) (m := mod)
    fun n b hq => hpl n b (List.mem_append_left _ hq)
  have hF := placed_of_renameModule (f := ("F." ++ ·)) (m := mF)
    fun n b hq => hpl n b (List.mem_append_right _ hq)
  refine ⟨?_, hfm w p _ hF, ?_⟩
  · by_cases hw : 6 < 2 ^ w
    · exact surf_entry_meets (hmeets w p _ hw hS).1
    obtain ⟨⟨n, b⟩, hq, hn⟩ := List.mem_map.mp hmain
    simp only at hn
    subst hn
    refine surf_meets_of_false (hS _ _ hq) fun x args h c hpre => ?_
    obtain ⟨H, J, W, r⟩ := x
    dsimp only [surfaceSpec] at hpre
    simp only [Assn.iSup_apply, mul_assoc] at hpre
    obtain ⟨_, _, _, _, hX⟩ := hpre
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, hh⟩, -⟩ := Assn.pure_mul_apply.mp hX
    have : 30 ≤ surfEntryBud F T_D c1 H.encode J.size := by unfold surfEntryBud; wr_omega
    wr_omega
  · by_cases hw : 6 < 2 ^ w
    · exact (hmeets w p _ hw hS).2
    obtain ⟨⟨n, b⟩, hq, hn⟩ := List.mem_map.mp hbnd
    simp only at hn
    subst hn
    refine surf_meets_of_false (hS _ _ hq) fun x args h c hpre => ?_
    obtain ⟨H, N, r⟩ := x
    dsimp only [surfaceBoundSpec] at hpre
    simp only [Assn.iSup_apply, mul_assoc] at hpre
    obtain ⟨_, _, hX⟩ := hpre
    obtain ⟨⟨-, -, -, hσ, -⟩, -⟩ := Assn.pure_mul_apply.mp hX
    have : 10 ≤ boundSigma F.m F.D H.encode := ten_le_surfaceSigma _ _ _ _
    wr_omega

end MinorDecomp

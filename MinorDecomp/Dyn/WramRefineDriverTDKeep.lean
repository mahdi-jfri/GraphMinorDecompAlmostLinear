module

public import MinorDecomp.Dyn.WramRefineDriverTD
public import MinorDecomp.Lean.Reclaim
import MinorDecomp.Wram.FastArithHook

/-!
# The shallow stage gives back all of its space

`refShallowStage` owns `refShallowSpace M w G` words at `hp`. Its post (`refShallowStageSpec`)
gives back the words below the end `hpEnd` of the output and `refShallowRest` zero words after
`hpEnd`. The words after these are thrown away (`Assn.gc`) inside `tdLeanToShallow` and inside the
lean contract `leanSpec`, which ends at some `v ≤ hp + leanBudget …`. But `refRefine` must give
back its whole scratch, since the dynamic structure calls it again and again on the same scratch.

The words are still there after the call: the stage owned them at the start, so the caller's frame
does not own them, and no part of the post owns them. So the caller may own them again
(`tri_reclaim` of `Lean/Reclaim.lean`). Here the words depend on the output `hpEnd`, so we use the
form of `tri_reclaim` whose cells may depend on the output and on the witness of the post. It is
`surf_tri_reclaim` of `Surface/Contract.lean`, copied here as `refTriReclaim` so that `Dyn` does not
import the surface files.

The result is `refShallowStage_keep`: `refShallowStage` meets `refShallowStageKeepSpec`, whose
post owns `Assn.block hpEnd (hp + refShallowSpace M w G - hpEnd)` in place of the zero words. No
file of the lean algorithm changes.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp

section RefReclaim


/-- **Take back the cells of `D z o` after a run**, where `z` is the witness of the post. This is
`tri_reclaim` with cells that may depend on the witness `z` and the outcome `o`. -/
theorem refTriReclaim {ι : Type*} {w : ℕ} {p : Program} {P : Regs → Assn} {s : Stmt}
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
theorem refMeetsReclaim {α ι : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {Q : α → List ℕ → ℕ → ι → Assn} {D : α → List ℕ → ℕ → ι → Set ℕ} (hS : Meets w p f S)
    (hpost : ∀ x args v, S.post x args v ≤ (⨆ z, Q x args v z) * Assn.gc)
    (hD : ∀ x args h c, S.pre x args h c → ∀ v z h' c', Q x args v z h' c' →
      ∀ a ∈ D x args v z, h a ≠ none ∧ h' a = none) :
    Meets w p f ⟨S.pre, fun x args v => ⨆ z, Q x args v z * ⨆ m, Assn.cells (D x args v z) m⟩ := by
  obtain ⟨body, hb, ht⟩ := hS
  refine ⟨body, hb, fun x args => ?_⟩
  have ht' := (ht x args).mono_post (Q' := fun o _ => (⨆ z, Q x args o.value z) * Assn.gc)
    (fun o _ => hpost x args o.value)
  refine refTriReclaim (Q := fun z o _ => Q x args o.value z)
    (D := fun z o => D x args o.value z) ht' (fun ρ h c hP z o ρ' h' c' hq => ?_)
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  exact hD x args h c hpre o.value z h' c' hq


/-- A heap that owns `a` on the left of a union owns `a` in the union. -/
theorem refUnion_ne_none_left {h₁ h₂ : Heap} {a : ℕ} (h : h₁ a ≠ none) :
    (h₁.union h₂) a ≠ none := by
  rw [Heap.union_apply]
  cases h₁a : h₁ a with
  | none => exact absurd h₁a h
  | some v => simp

/-- A block owns the cells of its interval. -/
theorem refOwns_block (a n : ℕ) : Owns (Set.Ico a (a + n)) (Assn.block a n) := by
  intro h c hh x hx
  obtain ⟨l, hl⟩ := (Assn.iSup_apply _ _ _).mp hh
  obtain ⟨hlen, hl⟩ := Assn.pure_mul_apply.mp hl
  rw [← hlen] at hx
  exact owns_list a l h c hl x hx

/-- An assertion behind a pure fact owns no cell of `D` if, under the fact, it owns none. -/
theorem refAvoids_pure_mul {D : Set ℕ} {φ : Prop} {P : Assn} (h : φ → Avoids D P) :
    Avoids D (⌜φ⌝ * P) := by
  intro hh c hP x hx
  obtain ⟨hφ, hP⟩ := Assn.pure_mul_apply.mp hP
  exact h hφ hh c hP x hx

/-- A block owns no cell of `D` when its interval misses `D`. -/
theorem refAvoids_block {D : Set ℕ} {a n : ℕ} (hD : Disjoint D (Set.Ico a (a + n))) :
    Avoids D (Assn.block a n) :=
  Avoids.iSup fun l => refAvoids_pure_mul fun hl => avoids_list a l (by rw [hl]; exact hD)

/-- Two intervals, one before the other, miss each other. -/
theorem refIco_disjoint {lo hi a n : ℕ} (h : a + n ≤ lo) :
    Disjoint (Set.Ico lo hi) (Set.Ico a (a + n)) :=
  Set.disjoint_left.mpr fun x hx hx' => by
    simp only [Set.mem_Ico] at hx hx'
    wr_omega

/-- The zero words `free v r` and the cells after them, up to `e`, give the block from `v` to `e`.
The other parts `L, A, B, C, H` of the assertion stay as they are. -/
theorem refFreeTail_le {φ : Prop} {L A B C H : Assn} {v r e : ℕ} (he : φ → v + r ≤ e) :
    ⌜φ⌝ * L * A * B * C * Assn.free v r * H * (⨆ m, Assn.cells (Set.Ico (v + r) e) m) ≤
      ⌜φ⌝ * L * A * B * C * Assn.block v (e - v) * H := by
  rw [show ⌜φ⌝ * L * A * B * C * Assn.free v r * H * (⨆ m, Assn.cells (Set.Ico (v + r) e) m) =
      ⌜φ⌝ * (L * A * B * C * H * (Assn.free v r * ⨆ m, Assn.cells (Set.Ico (v + r) e) m)) by
        ac_rfl,
    show ⌜φ⌝ * L * A * B * C * Assn.block v (e - v) * H =
      ⌜φ⌝ * (L * A * B * C * H * Assn.block v (e - v)) by ac_rfl, Assn.pure_mul_le]
  intro hφ
  have hle := he hφ
  have hcells : (⨆ m, Assn.cells (Set.Ico (v + r) e) m) ≤ Assn.block (v + r) (e - (v + r)) := by
    have h1 := block_of_cells (v + r) (e - (v + r))
    rwa [Nat.add_sub_cancel' hle] at h1
  have hfree : Assn.free v r ≤ Assn.block v r :=
    Assn.list_le_block (l := List.replicate r 0) (by simp)
  refine Assn.le_pure_mul hφ (mul_le_mul' le_rfl (le_trans (mul_le_mul' hfree hcells) ?_))
  rw [← Assn.block_add, show r + (e - (v + r)) = e - v by wr_omega]

end RefReclaim

/-! ## The shallow stage with all of its space -/

section RefShallowKeep

/-- The values that the post of `refShallowStageSpec` names. -/
structure RefShallowOut where
  pG : ℕ
  hp : ℕ
  pOutHdr : ℕ
  K : ℕ
  rootOut : ℕ
  ms : ℕ
  capOut : ℕ
  pOutPar : ℕ
  out : RcOutTD

/-- The facts of the post of `refShallowStageSpec` for the values `z`. -/
def RefShallowPostFacts (C : ℕ → ℕ) (C' : ℕ) (d : RefShallowIn) (args : List ℕ) (hpEnd : ℕ)
    (z : RefShallowOut) : Prop :=
  args = [d.w, d.M, z.pG, d.G.encode.length, z.hp, z.pOutHdr] ∧
    1 ≤ z.K ∧ z.K ≤ leanBudget (C (d.w + 2)) C' d.G ∧
    1 ≤ z.ms ∧ z.ms ≤ 4 * z.K ∧ z.ms ≤ z.capOut ∧ z.capOut ≤ 4 * z.K ∧
    z.out.outPar.getD z.rootOut z.capOut = z.capOut ∧
    z.hp ≤ z.pOutPar ∧ z.pOutPar + 4 * z.capOut + z.capOut * (9 * d.w + 9) ≤ hpEnd ∧
    hpEnd ≤ z.hp + leanShallowSpace (C (d.w + 2)) C' d.w d.G ∧
    hpEnd + refShallowRest C C' d ≤ z.hp + refShallowSpace d.M d.w d.G ∧
    RefShallowTD d.w d.G z.K z.rootOut z.ms z.capOut z.out

/-- The post of `refShallowStageSpec` for the values `z`, with the words `rest` after `hpEnd`
given by `R`. -/
def refShallowPostQ (C : ℕ → ℕ) (C' : ℕ) (d : RefShallowIn) (args : List ℕ) (hpEnd : ℕ)
    (z : RefShallowOut) (R : Assn) : Assn :=
  ⌜RefShallowPostFacts C C' d args hpEnd z⌝ *
    Assn.list z.pG d.G.encode *
    Assn.block z.hp (z.pOutPar - z.hp) *
    rcOutArraysAssn z.pOutPar z.capOut z.out *
    Assn.block (z.pOutPar + 4 * z.capOut + z.capOut * (9 * d.w + 9))
      (hpEnd - (z.pOutPar + 4 * z.capOut + z.capOut * (9 * d.w + 9))) *
    R *
    Assn.list z.pOutHdr [z.rootOut, z.ms, z.capOut, z.pOutPar, z.pOutPar + z.capOut,
      z.pOutPar + z.capOut + z.capOut, z.pOutPar + z.capOut + z.capOut + z.capOut,
      z.pOutPar + z.capOut + z.capOut + z.capOut + z.capOut, hpEnd]

/-- **Specification of `refShallowStage` with all of its space.** The pre is the pre of
`refShallowStageSpec`. The post is its post, but it owns all the words from `hpEnd` to the end
`hp + refShallowSpace M w G` of the space, as a block. -/
def refShallowStageKeepSpec (ws : ℕ) (C : ℕ → ℕ) (C' : ℕ) : Spec RefShallowIn where
  pre := (refShallowStageSpec ws C C').pre
  post := fun d args hpEnd =>
    ⨆ (pG : ℕ) (hp : ℕ) (pOutHdr : ℕ)
      (K_orig : ℕ) (rootOut : ℕ) (ms : ℕ) (capOut : ℕ) (pOutPar : ℕ) (out : RcOutTD),
      ⌜args = [d.w, d.M, pG, d.G.encode.length, hp, pOutHdr] ∧
        1 ≤ K_orig ∧ K_orig ≤ leanBudget (C (d.w + 2)) C' d.G ∧
        1 ≤ ms ∧ ms ≤ 4 * K_orig ∧ ms ≤ capOut ∧ capOut ≤ 4 * K_orig ∧
        out.outPar.getD rootOut capOut = capOut ∧
        hp ≤ pOutPar ∧ pOutPar + 4 * capOut + capOut * (9 * d.w + 9) ≤ hpEnd ∧
        hpEnd ≤ hp + leanShallowSpace (C (d.w + 2)) C' d.w d.G ∧
        hpEnd + refShallowRest C C' d ≤ hp + refShallowSpace d.M d.w d.G ∧
        RefShallowTD d.w d.G K_orig rootOut ms capOut out⌝ *
      Assn.list pG d.G.encode *
      Assn.block hp (pOutPar - hp) *
      rcOutArraysAssn pOutPar capOut out *
      Assn.block (pOutPar + 4 * capOut + capOut * (9 * d.w + 9))
        (hpEnd - (pOutPar + 4 * capOut + capOut * (9 * d.w + 9))) *
      Assn.block hpEnd (hp + refShallowSpace d.M d.w d.G - hpEnd) *
      Assn.list pOutHdr [rootOut, ms, capOut, pOutPar, pOutPar + capOut,
        pOutPar + capOut + capOut, pOutPar + capOut + capOut + capOut,
        pOutPar + capOut + capOut + capOut + capOut, hpEnd]

/-- The cells that `refShallowStageSpec` leaves out of its post: from the end of its zero words
to the end of the space. -/
def refShallowGap (C : ℕ → ℕ) (C' : ℕ) (d : RefShallowIn) (hpEnd : ℕ) (z : RefShallowOut) :
    Set ℕ :=
  Set.Ico (hpEnd + refShallowRest C C' d) (z.hp + refShallowSpace d.M d.w d.G)

/-- No part of the post of `refShallowStageSpec` owns a cell of the gap, when the graph and the
header lie outside the space. -/
theorem refShallowPostQ_avoids {C : ℕ → ℕ} {C' : ℕ} {d : RefShallowIn} {args : List ℕ}
    {hpEnd : ℕ} {z : RefShallowOut}
    (hG : Disjoint (Set.Ico z.hp (z.hp + refShallowSpace d.M d.w d.G))
      (Set.Ico z.pG (z.pG + d.G.encode.length)))
    (hH : Disjoint (Set.Ico z.hp (z.hp + refShallowSpace d.M d.w d.G))
      (Set.Ico z.pOutHdr (z.pOutHdr + 9))) :
    Avoids (refShallowGap C C' d hpEnd z)
      (refShallowPostQ C C' d args hpEnd z (Assn.free hpEnd (refShallowRest C C' d))) := by
  unfold refShallowPostQ
  simp only [mul_assoc]
  refine refAvoids_pure_mul fun hφ => ?_
  obtain ⟨-, -, -, -, -, -, -, -, hpo, hpoE, -, -, D_out, -, -, -, -, -, -, hflat⟩ := hφ
  obtain ⟨-, hlP, hlL, hlR, hlBL, hlBag, -⟩ := hflat
  have hsub : refShallowGap C C' d hpEnd z ⊆ Set.Ico z.hp (z.hp + refShallowSpace d.M d.w d.G) :=
    fun x hx => by
      simp only [refShallowGap, Set.mem_Ico] at hx ⊢
      wr_omega
  have hlo : ∀ a n, a + n ≤ hpEnd + refShallowRest C C' d →
      Disjoint (refShallowGap C C' d hpEnd z) (Set.Ico a (a + n)) := fun a n h =>
    refIco_disjoint h
  refine Avoids.mul (avoids_list _ _ (Disjoint.mono_left hsub hG))
    (Avoids.mul (refAvoids_block (hlo _ _ (by wr_omega))) (Avoids.mul ?_
    (Avoids.mul (refAvoids_block (hlo _ _ (by wr_omega)))
    (Avoids.mul (avoids_list _ _ (hlo _ _ (by simp)))
    (avoids_list _ _ (Disjoint.mono_left hsub (by simpa using hH)))))))
  rw [rcOutArraysAssn_def]
  refine Avoids.mul (Avoids.mul (Avoids.mul (Avoids.mul ?_ ?_) ?_) ?_) ?_ <;>
    refine avoids_list _ _ (hlo _ _ ?_) <;> wr_omega

/-- **`refShallowStage` gives back all of its space.** If it meets `refShallowStageSpec` with
some cost, it meets `refShallowStageKeepSpec` with the same cost. -/
theorem refShallowStage_keep {ws : ℕ} {prog : Program} {f : ℕ} {C : ℕ → ℕ} {C' : ℕ}
    {T : RefShallowIn → List ℕ → ℕ}
    (h : Meets ws prog f ((refShallowStageSpec ws C C').withCost T)) :
    Meets ws prog f ((refShallowStageKeepSpec ws C C').withCost T) := by
  have hR := refMeetsReclaim
    (Q := fun d args v z => refShallowPostQ C C' d args v z (Assn.free v (refShallowRest C C' d)))
    (D := fun d _ v z => refShallowGap C C' d v z) h ?_ ?_
  · refine Meets.weaken hR fun y args _ hh c _ hpre => ⟨y, hpre, fun v => ?_⟩
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine iSup_le fun z => ?_
    refine le_iSup_of_le z.pG (le_iSup_of_le z.hp (le_iSup_of_le z.pOutHdr (le_iSup_of_le z.K
      (le_iSup_of_le z.rootOut (le_iSup_of_le z.ms (le_iSup_of_le z.capOut
        (le_iSup_of_le z.pOutPar (le_iSup_of_le z.out ?_))))))))
    exact refFreeTail_le fun hφ => hφ.2.2.2.2.2.2.2.2.2.2.2.1
  · intro d args v
    refine le_trans ?_ (Assn.le_mul_gc _)
    dsimp only [Spec.withCost, refShallowStageSpec]
    refine iSup_le fun pG => iSup_le fun hp => iSup_le fun pOutHdr => iSup_le fun K =>
      iSup_le fun rootOut => iSup_le fun ms => iSup_le fun capOut => iSup_le fun pOutPar =>
      iSup_le fun out => ?_
    exact le_iSup_of_le (⟨pG, hp, pOutHdr, K, rootOut, ms, capOut, pOutPar, out⟩ : RefShallowOut)
      le_rfl
  · intro d args hh c hpre v z h' c' hq a ha
    obtain ⟨h1, h2, c1, c2, -, rfl, -, hX, -⟩ := hpre
    simp only [refShallowStageSpec, Assn.iSup_apply] at hX
    obtain ⟨pG0, hp0, pH0, hX⟩ := hX
    have hφ0 : args = [d.w, d.M, pG0, d.G.encode.length, hp0, pH0] := by
      have hX' := hX
      simp only [mul_assoc] at hX'
      exact (Assn.pure_mul_apply.mp hX').1.1
    have hown := Owns.mul_left (Owns.mul_right (refOwns_block hp0 _) _) _ h1 c1 hX
    have dH := disjoint_of_owns (Owns.mul_right (refOwns_block hp0 _) _) (refOwns_block pH0 9) hX
    obtain ⟨hA, hH, cA, cH, -, rfl, -, hXA, -⟩ := hX
    have dG := disjoint_of_owns (Owns.mul_right (owns_list pG0 _) _) (refOwns_block hp0 _) hXA
    have hφ : RefShallowPostFacts C C' d args v z := by
      have hq' := hq
      dsimp only [refShallowPostQ] at hq'
      simp only [mul_assoc] at hq'
      exact (Assn.pure_mul_apply.mp hq').1
    have e := hφ0.symm.trans hφ.1
    simp only [List.cons.injEq, and_true, true_and] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    refine ⟨refUnion_ne_none_left (hown a ?_), refShallowPostQ_avoids dG.symm dH h' c' hq a ha⟩
    obtain ⟨-, -, -, -, -, -, -, -, hpo, hpoE, -, -, -⟩ := hφ
    simp only [refShallowGap, Set.mem_Ico] at ha ⊢
    wr_omega

end RefShallowKeep

end MinorDecomp.Dyn

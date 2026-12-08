module

public import MinorDecomp.Folio.CliqueGroupMath
public import MinorDecomp.Folio.GenericFolioSpec
public import MinorDecomp.Folio.RowIsoHelpers
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Clique-Model Grouping for Lemma 14.1 (`groupCliqueModelProg`)

Implements and verifies deterministic Word-RAM procedures that convert a flat-encoded `K_h`-model
`M.encode = encLists M.branch ++ encList M.edge` (from `RowsOrCliqueContract`) into a deduplicated
`K_g`-model `M'` laid out in `minorModelAssn brOff brVerts clEdges g M'` (ready for the
generic-folio algorithm of `[KPS, Lemma 8.1]`):

1. `groupCliqueBranchesProg`: groups consecutive blocks of `a` branches (`q * a + r`, `r < a`) into
   `g` deduplicated branches (`M'.branch.getD q []` nodup, with the exact same branch sets as
   `groupCliqueModel h a g M`), fills `brOff[0..g]` and `brVerts[0..total-1]` (with `total ≤ J.n`),
   and skips the tail of `encLists M.branch` to return `ePtr = mPtr + (encLists M.branch).length`.
   (Also handles the base case `a = 0` by passing `groupSize = 1, g = h`!)
2. `groupCliqueEdgesProg`: extracts `M'.edge = (groupCliqueModel h a g M).edge` from `encList M.edge`
   at `ePtr` in `O(h²)` steps without division.
3. `cliqueGroupMod`: deterministic `Module String` bundling these procedures.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure deduplicated branch grouping -/

/-- Pure deduplication of one vertex list `vs` against a 0/1 `seen` array of length `n`, returning
`(seen', emitted)` where `emitted` lists the newly seen vertices in order. -/
def dedupVertsStep (seen : List ℕ) : List ℕ → List ℕ × List ℕ
  | [] => (seen, [])
  | v :: vs =>
    if seen.getD v 1 = 0 then
      let (seen', rest) := dedupVertsStep (seen.set v 1) vs
      (seen', v :: rest)
    else
      dedupVertsStep seen vs

theorem dedupVertsStep_length (seen vs : List ℕ) :
    (dedupVertsStep seen vs).1.length = seen.length := by
  induction vs generalizing seen with
  | nil => rfl
  | cons v vs ih =>
    unfold dedupVertsStep
    split_ifs
    · rw [ih, List.length_set]
    · exact ih seen

theorem dedupVertsStep_append (seen l₁ l₂ : List ℕ) :
    let r₁ := dedupVertsStep seen l₁
    let r₂ := dedupVertsStep r₁.1 l₂
    dedupVertsStep seen (l₁ ++ l₂) = (r₂.1, r₁.2 ++ r₂.2) := by
  induction l₁ generalizing seen with
  | nil => simp [dedupVertsStep]
  | cons v vs ih =>
    simp only [List.cons_append, dedupVertsStep]
    split_ifs with h0
    · have := ih (seen.set v 1)
      dsimp only at this ⊢
      rw [this]; rfl
    · exact ih seen

theorem dedupVertsStep_seen_and_mem {n : ℕ} {seen vs : List ℕ}
    (hlen : seen.length = n) (hvs : ∀ v ∈ vs, v < n) :
    (dedupVertsStep seen vs).1.length = n ∧
    (∀ x < n, (dedupVertsStep seen vs).1.getD x 1 = 0 ↔ seen.getD x 1 = 0 ∧ x ∉ vs) ∧
    (dedupVertsStep seen vs).2.Nodup ∧
    (∀ x, x ∈ (dedupVertsStep seen vs).2 ↔ x ∈ vs ∧ seen.getD x 1 = 0) := by
  induction vs generalizing seen with
  | nil => exact ⟨hlen, fun _ _ => by simp [dedupVertsStep], List.nodup_nil, fun _ => by simp [dedupVertsStep]⟩
  | cons v vs ih =>
    have hv_lt : v < n := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ u ∈ vs, u < n := fun u hu => hvs u (List.mem_cons_of_mem v hu)
    unfold dedupVertsStep
    by_cases h0 : seen.getD v 1 = 0
    · simp only [h0, ↓reduceIte]
      have hset_len : (seen.set v 1).length = n := by rw [List.length_set, hlen]
      have hget_set : ∀ x < n, (seen.set v 1).getD x 1 = if x = v then 1 else seen.getD x 1 := by
        intro x hx
        rw [List.getD_eq_getElem _ _ (by rw [hset_len]; exact hx),
          List.getD_eq_getElem _ _ (by rw [hlen]; exact hx), List.getElem_set]
        by_cases hxv : x = v
        · subst hxv; simp
        · simp [hxv, Ne.symm hxv]
      obtain ⟨hl, hzero, hnd, hmem⟩ := ih hset_len hvs'
      refine ⟨hl, fun x hx => ?_, List.nodup_cons.mpr ⟨fun hv_in => ?_, hnd⟩, fun x => ?_⟩
      · rw [hzero x hx, hget_set x hx]; by_cases hxv : x = v <;> simp [hxv]
      · have h1 := ((hmem v).mp hv_in).2; rw [hget_set v hv_lt] at h1; simp at h1
      · simp only [List.mem_cons, hmem x]
        by_cases hxv : x = v
        · subst hxv; exact ⟨fun _ => ⟨Or.inl rfl, h0⟩, fun _ => Or.inl rfl⟩
        · constructor
          · rintro (rfl | ⟨hxin, hxs⟩)
            · exact absurd rfl hxv
            · rw [hget_set x (hvs' x hxin)] at hxs; simp [hxv] at hxs; exact ⟨Or.inr hxin, hxs⟩
          · rintro ⟨rfl | hxin, hxs⟩
            · exact absurd rfl hxv
            · exact Or.inr ⟨hxin, by rw [hget_set x (hvs' x hxin)]; simp [hxv]; exact hxs⟩
    · simp only [h0, ↓reduceIte]
      obtain ⟨hl, hzero, hnd, hmem⟩ := ih hlen hvs'
      refine ⟨hl, fun x hx => ?_, hnd, fun x => ?_⟩
      · rw [hzero x hx]; by_cases hxv : x = v
        · subst hxv; exact ⟨fun h => absurd h.1 h0, fun h => absurd h.1 h0⟩
        · simp [hxv]
      · rw [hmem x]; by_cases hxv : x = v
        · subst hxv; exact ⟨fun h => absurd h.2 h0, fun h => absurd h.2 h0⟩
        · simp [hxv]

/-- Pure deduplicated grouped `MinorModel` with `g` branches (blocks of `a` branches of `M`),
matching `groupCliqueModel h a g M` on every branch set and on `edge`. -/
def dedupGroupModel (n h a g : ℕ) (M : MinorModel) : MinorModel where
  branch := (List.range g).map fun q =>
    (dedupVertsStep (List.replicate n 0)
      (((List.range a).map fun r => M.branch.getD (q * a + r) []).flatten)).2
  edge := (groupCliqueModel h a g M).edge

theorem dedupGroupModel_nodup {J : Graph} {h a g : ℕ} {M : MinorModel}
    (hga : g * a ≤ h) (hM : M.IsModel (completeGraph h) J) :
    ∀ q < g, ((dedupGroupModel J.n h a g M).branch.getD q []).Nodup := by
  intro q hq
  unfold dedupGroupModel
  rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range]
  have hvs : ∀ v ∈ (((List.range a).map fun r => M.branch.getD (q * a + r) []).flatten), v < J.n := by
    intro v hv
    simp only [List.mem_flatten, List.mem_map, List.mem_range] at hv
    obtain ⟨l, ⟨r, hr, rfl⟩, hvl⟩ := hv
    have hidx : q * a + r < h := by
      have : (q + 1) * a ≤ g * a := Nat.mul_le_mul_right a (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    exact hM.2.2.1 (q * a + r) hidx v hvl
  exact (dedupVertsStep_seen_and_mem (List.length_replicate) hvs).2.2.1

theorem dedupGroupModel_branchSet {J : Graph} {h a g : ℕ} {M : MinorModel}
    (hga : g * a ≤ h) (hM : M.IsModel (completeGraph h) J) :
    ∀ q < g, (dedupGroupModel J.n h a g M).branchSet q = (groupCliqueModel h a g M).branchSet q := by
  intro q hq
  ext v
  unfold MinorModel.branchSet dedupGroupModel
  simp only [Set.mem_ofPred_eq]
  rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_map, List.getElem_range]
  have hvs : ∀ u ∈ (((List.range a).map fun r => M.branch.getD (q * a + r) []).flatten), u < J.n := by
    intro u hu
    simp only [List.mem_flatten, List.mem_map, List.mem_range] at hu
    obtain ⟨l, ⟨r, hr, rfl⟩, hul⟩ := hu
    have hidx : q * a + r < h := by
      have : (q + 1) * a ≤ g * a := Nat.mul_le_mul_right a (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    exact hM.2.2.1 (q * a + r) hidx u hul
  rw [(dedupVertsStep_seen_and_mem (List.length_replicate) hvs).2.2.2 v]
  have hzero : ∀ u < J.n, (List.replicate J.n 0).getD u 1 = 0 := fun u hu => by
    rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_replicate]
  have hgbs := groupCliqueModel_branchSet (h := h) (a := a) (g := g) (M := M) hq (v := v)
  change v ∈ (groupCliqueModel h a g M).branch.getD q [] ↔ _ at hgbs
  constructor
  · rintro ⟨hv, _⟩
    rw [hgbs]
    simp only [List.mem_flatten, List.mem_map, List.mem_range] at hv
    obtain ⟨l, ⟨r, hr, rfl⟩, hvl⟩ := hv
    exact ⟨r, hr, hvl⟩
  · intro hv
    rw [hgbs] at hv
    obtain ⟨r, hr, hvr⟩ := hv
    have hmem : v ∈ (((List.range a).map fun r => M.branch.getD (q * a + r) []).flatten) := by
      simp only [List.mem_flatten, List.mem_map, List.mem_range]
      exact ⟨M.branch.getD (q * a + r) [], ⟨r, hr, rfl⟩, hvr⟩
    exact ⟨hmem, hzero v (hvs v hmem)⟩

/-- Any `MinorModel` with the same branch count, branch sets, and edge list as `M₀` inherits
`IsModel`. -/
theorem isModel_of_branchSet_eq {H G : Graph} (hH : H.IsValid) {M₁ M₂ : MinorModel}
    (hlen : M₁.branch.length = M₂.branch.length)
    (hbr : ∀ u < H.n, M₁.branchSet u = M₂.branchSet u)
    (he : M₁.edge = M₂.edge)
    (hM₂ : M₂.IsModel H G) : M₁.IsModel H G := by
  refine ⟨hlen.trans hM₂.1, he ▸ hM₂.2.1, ?_, ?_, ?_, ?_⟩
  · intro u hu; rw [hbr u hu]; exact hM₂.2.2.1 u hu
  · intro u hu; rw [hbr u hu]; exact hM₂.2.2.2.1 u hu
  · intro u hu v hv hne; rw [hbr u hu, hbr v hv]; exact hM₂.2.2.2.2.1 u hu v hv hne
  · intro j
    obtain ⟨hjm, a, ha, b, hb, hjoin⟩ := hM₂.2.2.2.2.2 j
    have hlt := hH (H.edge j) (List.getElem_mem j.2)
    have hedge_eq : M₁.edge.getD j.1 0 = M₂.edge.getD j.1 0 := congrArg (fun l => l.getD j.1 0) he
    refine ⟨hedge_eq.symm ▸ hjm, a, (hbr _ hlt.1).symm ▸ ha, b, (hbr _ hlt.2).symm ▸ hb, ?_⟩
    convert hjoin using 2; exact Fin.ext hedge_eq

theorem isWellLinkedClique_of_branchSet_eq {J : Graph} {X : Finset ℕ} {g : ℕ} {M₁ M₂ : MinorModel}
    (hlen : M₁.branch.length = M₂.branch.length)
    (hbr : ∀ q < g, M₁.branchSet q = M₂.branchSet q)
    (he : M₁.edge = M₂.edge)
    (hW : IsWellLinkedClique J X g M₂) : IsWellLinkedClique J X g M₁ := by
  have hCg : (completeGraph g).IsValid := fun e he => by
    have := mem_completeGraph_edges_iff.mp he; exact ⟨Nat.lt_trans this.1 this.2, this.2⟩
  refine ⟨isModel_of_branchSet_eq hCg hlen hbr he hW.1, fun q hq A B hsep hord hXA hdisj => ?_⟩
  exact hW.2 q hq A B hsep hord hXA (by rwa [← hbr q hq])

/-! ## Section 2: Helper lemmas for `completeGraphEdgeIdx` and `groupCliqueEdgesProg` -/

/-- Row start offset in `(completeGraph h).edges`: `∑_{i < u} (h - 1 - i)`. -/
def cliqueRowOff (h u : ℕ) : ℕ :=
  ((List.range u).map fun i => h - 1 - i).sum

theorem cliqueRowOff_succ (h u : ℕ) :
    cliqueRowOff h (u + 1) = cliqueRowOff h u + (h - 1 - u) := by
  unfold cliqueRowOff
  rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

theorem cliqueRowOff_add (h u r : ℕ) :
    cliqueRowOff h (u + r) = cliqueRowOff h u + ((List.range r).map fun j => h - 1 - (u + j)).sum := by
  induction r with
  | zero => simp [cliqueRowOff]
  | succ r ih =>
    rw [← Nat.add_assoc, cliqueRowOff_succ, ih, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, Nat.add_assoc]

theorem cliqueRowOff_le_completeGraph_m {h u : ℕ} (hu : u ≤ h) :
    cliqueRowOff h u ≤ (completeGraph h).m := by
  have hm : (completeGraph h).m = cliqueRowOff h h := by
    unfold completeGraph Graph.m cliqueRowOff
    simp only [List.length_flatMap]
    congr 1; apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    have hflt : ((List.range h).filterMap fun v => if i < v then some (i, v) else none).length = h - 1 - i := by
      have hgo : ∀ m, ((List.range m).filterMap fun v => if i < v then some (i, v) else none).length = m - (i + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.filterMap_append, List.length_append, ih]
          by_cases him : i < m <;> simp [him] <;> wr_omega
      simpa [Nat.sub_sub, Nat.add_comm] using hgo h
    exact hflt
  rw [hm]
  have hadd := cliqueRowOff_add h u (h - u)
  rw [Nat.add_sub_cancel' hu] at hadd
  wr_omega

/-- Word-RAM procedure extracting `M'.edge = (groupCliqueModel h a g M).edge` from `encList M.edge`
at `ePtr`, writing `(completeGraph g).m` edge IDs to `clEdgesOut` without division. -/
wram_def groupCliqueEdgesProg (h, a, g, ePtr, clEdgesOut) {
  rowOff := 0
  out := 0
  q1 := 0
  while q1 < g {
    u1 := q1 * a
    q2 := q1 + 1
    while q2 < g {
      u2 := q2 * a
      eIdx := rowOff + (u2 - u1 - 1)
      mem[clEdgesOut + out] := mem[ePtr + 1 + eIdx]
      out := out + 1
      q2 := q2 + 1
    }
    r := 0
    while r < a {
      rowOff := rowOff + (h - 1 - (u1 + r))
      r := r + 1
    }
    q1 := q1 + 1
  }
  return out
}

def groupCliqueEdgesSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × MinorModel) where
  pre := fun (h, a, g, M) args => ⨆ (ePtr : ℕ) (clEdgesOut : ℕ),
    ⌜args = [h, a, g, ePtr, clEdgesOut] ∧
      1 ≤ a ∧ g * a ≤ h ∧ M.edge.length = (completeGraph h).m ∧
      ePtr + (encList M.edge).length < 2 ^ w ∧
      clEdgesOut + (completeGraph g).m < 2 ^ w ∧
      h * h + 4 < 2 ^ w⌝ *
    Assn.list ePtr (encList M.edge) *
    Assn.block clEdgesOut (completeGraph g).m
  post := fun (h, a, g, M) args res => ⨆ (ePtr : ℕ) (clEdgesOut : ℕ),
    ⌜args = [h, a, g, ePtr, clEdgesOut] ∧ res = (completeGraph g).m⌝ *
    Assn.list ePtr (encList M.edge) *
    Assn.list clEdgesOut (groupCliqueModel h a g M).edge

def groupCliqueEdgesCost (h g : ℕ) : ℕ :=
  60 * (g * g) + 40 * h + 80 * g + 80

private lemma completeGraph_edges_prefix_eq (g : ℕ) :
    ∀ q1 ≤ g,
      ((List.range q1).flatMap fun i =>
        (List.range g).filterMap fun j => if i < j then some (i, j) else none) =
      (completeGraph g).edges.take (cliqueRowOff g q1) := by
  intro q1 hq1
  have hsplit : List.range g = List.range q1 ++ (List.range (g - q1)).map (q1 + ·) := by
    nth_rw 1 [show g = q1 + (g - q1) by wr_omega]; rw [List.range_add]
  have hlen : ((List.range q1).flatMap fun i =>
      (List.range g).filterMap fun j => if i < j then some (i, j) else none).length = cliqueRowOff g q1 := by
    rw [List.length_flatMap]; unfold cliqueRowOff; congr 1
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    have hgo : ∀ m, ((List.range m).filterMap fun v => if i < v then some (i, v) else none).length = m - (i + 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.filterMap_append, List.length_append, ih]
        by_cases him : i < m <;> simp [him] <;> wr_omega
    simpa [Nat.sub_sub, Nat.add_comm] using hgo g
  change _ = ((List.range g).flatMap fun i =>
      (List.range g).filterMap fun j => if i < j then some (i, j) else none).take (cliqueRowOff g q1)
  conv_rhs => arg 2; arg 2; rw [hsplit]
  rw [List.flatMap_append, List.take_append_of_le_length (le_of_eq hlen.symm), ← hlen, List.take_length]

theorem groupCliqueEdges_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some groupCliqueEdgesProg) :
    Meets w prog f ((groupCliqueEdgesSpec w).withCost fun x _ => groupCliqueEdgesCost x.1 x.2.2.1) := by
  sep_enter ⟨h, a, g, M⟩ with ha hga hMlen heW hclW hhW
  refine se_unpack_block (pre := [Assn.list ePtr (encList M.edge)]) (post := []) fun buf hbuf => ?_
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hgm_le : (completeGraph g).m ≤ g * g := by
    unfold completeGraph Graph.m
    have h1 : ∀ i < g, ((List.range g).filterMap fun j => if i < j then some (i, j) else none).length ≤ g := by
      intro i _
      calc ((List.range g).filterMap _).length ≤ (List.range g).length := List.length_filterMap_le _ _
        _ = g := List.length_range
    rw [List.length_flatMap]
    calc ((List.range g).map _).sum ≤ (List.replicate g g).sum := by
          have : ∀ k ≤ g, ((List.range k).map fun i => ((List.range g).filterMap fun j => if i < j then some (i, j) else none).length).sum ≤ k * g := by
            intro k hk; induction k with
            | zero => simp
            | succ k ih =>
              rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
                Nat.add_mul, Nat.one_mul]
              exact Nat.add_le_add (ih (by wr_omega)) (h1 k (by wr_omega))
          simpa [List.sum_replicate, smul_eq_mul] using this g le_rfl
      _ = g * g := by simp [List.sum_replicate, smul_eq_mul]
  have hhm_le : (completeGraph h).m ≤ h * h := by
    unfold completeGraph Graph.m
    have h1 : ∀ i < h, ((List.range h).filterMap fun j => if i < j then some (i, j) else none).length ≤ h := by
      intro i _
      calc ((List.range h).filterMap _).length ≤ (List.range h).length := List.length_filterMap_le _ _
        _ = h := List.length_range
    rw [List.length_flatMap]
    have : ∀ k ≤ h, ((List.range k).map fun i => ((List.range h).filterMap fun j => if i < j then some (i, j) else none).length).sum ≤ k * h := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (ih (by wr_omega)) (h1 k (by wr_omega))
    exact this h le_rfl
  have hge_len : (groupCliqueModel h a g M).edge.length = (completeGraph g).m := by
    simp [groupCliqueModel, Graph.m]
  have hg_le_h : g ≤ h := by wr_nlinarith
  sep_step -- rowOff := 0
  sep_step -- out := 0
  sep_step -- q1 := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let q1 := st.1; let u1_ := st.2.1; let q2_ := st.2.2.1; let u2_ := st.2.2.2.1
      let eIdx_ := st.2.2.2.2.1; let r_ := st.2.2.2.2.2.1; let curBuf := st.2.2.2.2.2.2
      let out := cliqueRowOff g q1
      ⟨[h, a, g, ePtr, clEdgesOut, cliqueRowOff h (q1 * a), out, q1, u1_, q2_, u2_, eIdx_, r_],
       q1 ≤ g ∧ curBuf.length = (completeGraph g).m ∧
         curBuf.take out = (groupCliqueModel h a g M).edge.take out,
       (g - q1) * (50 * g + 40 * a + 50) + 30,
       [Assn.list ePtr (encList M.edge), Assn.list clEdgesOut curBuf]⟩)
    (fun st => g - st.1)
    from (0, 0, 0, 0, 0, 0, buf)
    with ⟨q1, u1_, q2_, u2_, eIdx_, r_, curBuf⟩
  · have hq1_lt : q1 < g := by wr_omega
    have hu1_le : q1 * a ≤ h := by wr_nlinarith
    have hro_le : cliqueRowOff h (q1 * a) ≤ (completeGraph h).m := cliqueRowOff_le_completeGraph_m hu1_le
    have hout_le : cliqueRowOff g q1 ≤ (completeGraph g).m := cliqueRowOff_le_completeGraph_m (by wr_omega)
    sep_step -- u1 := q1 * a
    sep_step -- q2 := q1 + 1
    sep_while
      (fun (st2 : ℕ × ℕ × ℕ × List ℕ) =>
        let q2 := st2.1; let u2_2 := st2.2.1; let eIdx_2 := st2.2.2.1; let b2 := st2.2.2.2
        let out2 := cliqueRowOff g q1 + (q2 - (q1 + 1))
        ⟨[h, a, g, ePtr, clEdgesOut, cliqueRowOff h (q1 * a), out2, q1, q1 * a, q2, u2_2, eIdx_2, r_],
         q1 + 1 ≤ q2 ∧ q2 ≤ g ∧ b2.length = (completeGraph g).m ∧
           b2.take out2 = (groupCliqueModel h a g M).edge.take out2,
         45 * (g - q2) + 40 * a + 45 + (g - (q1 + 1)) * (50 * g + 40 * a + 50) + 30,
         [Assn.list ePtr (encList M.edge), Assn.list clEdgesOut b2]⟩)
      (fun st2 => g - st2.1)
      from (q1 + 1, u2_, eIdx_, curBuf)
      with ⟨q2, u2_2, eIdx_2, b2⟩
    · have hq2_lt : q2 < g := by wr_omega
      have hu1_lt_u2 : q1 * a < q2 * a := Nat.mul_lt_mul_of_pos_right (by wr_omega) (by wr_omega)
      have hu2_lt_h : q2 * a < h := by
        have : (q2 + 1) * a ≤ g * a := Nat.mul_le_mul_right a (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      have heIdx_eq : cliqueRowOff h (q1 * a) + (q2 * a - q1 * a - 1) =
          completeGraphEdgeIdx h (q1 * a) (q2 * a) := rfl
      have heIdx_lt : completeGraphEdgeIdx h (q1 * a) (q2 * a) < (completeGraph h).m :=
        completeGraphEdgeIdx_lt hu1_lt_u2 hu2_lt_h
      have heIdx_lt' : cliqueRowOff h (q1 * a) + (q2 * a - q1 * a - 1) < (completeGraph h).m := by
        rwa [heIdx_eq]
      have henc_len : (encList M.edge).length = 1 + (completeGraph h).m := by
        simp [encList, hMlen]; wr_omega
      have hout_eq : cliqueRowOff g q1 + (q2 - (q1 + 1)) = completeGraphEdgeIdx g q1 q2 := by
        unfold completeGraphEdgeIdx cliqueRowOff; wr_omega
      have hout_lt : cliqueRowOff g q1 + (q2 - (q1 + 1)) < (completeGraph g).m := by
        rw [hout_eq]; exact completeGraphEdgeIdx_lt (by wr_omega) hq2_lt
      have hedge_g : (completeGraph g).edges[cliqueRowOff g q1 + (q2 - (q1 + 1))]'hout_lt = (q1, q2) := by
        simp only [hout_eq]
        exact completeGraph_edge_at_idx (h := g) (u := q1) (v := q2) (by wr_omega) hq2_lt
      have hval_eq : (encList M.edge)[1 + (cliqueRowOff h (q1 * a) + (q2 * a - q1 * a - 1))]'(by
          wr_omega) =
          (groupCliqueModel h a g M).edge[cliqueRowOff g q1 + (q2 - (q1 + 1))]'(by rw [hge_len]; exact hout_lt) := by
        trans M.edge[cliqueRowOff h (q1 * a) + (q2 * a - q1 * a - 1)]'(by wr_omega)
        · unfold encList
          simp only [Nat.add_comm 1 _, List.getElem_cons_succ]
        · unfold groupCliqueModel
          rw [List.getElem_map]
          change M.edge[_] = M.edge.getD
            (completeGraphEdgeIdx h (((completeGraph g).edges[cliqueRowOff g q1 + (q2 - (q1 + 1))]'hout_lt).1 * a)
              (((completeGraph g).edges[cliqueRowOff g q1 + (q2 - (q1 + 1))]'hout_lt).2 * a)) 0
          rw [hedge_g]
          dsimp only
          rw [← heIdx_eq, List.getD_eq_getElem _ _ (by wr_omega)]
      sep_step -- u2 := q2 * a
      sep_step -- eIdx := rowOff + (u2 - u1 - 1)
      sep_step -- mem[clEdgesOut + out] := mem[ePtr + 1 + eIdx]
      sep_step -- out := out + 1
      sep_step -- q2 := q2 + 1
      · wr_set k := cliqueRowOff g q1 + (q2 - (q1 + 1))
        have hk1 : cliqueRowOff g q1 + (q2 + 1 - (q1 + 1)) = k + 1 := by wr_omega
        rw [hk1]
        rw [List.take_succ_eq_append_getElem (by simp [‹b2.length = (completeGraph g).m›]; exact hout_lt),
          List.take_succ_eq_append_getElem (by rw [hge_len]; exact hout_lt)]
        rw [List.take_set_of_le (le_refl k), ‹b2.take k = (groupCliqueModel h a g M).edge.take k›,
          List.getElem_set_self]
        congr 1; congr 1
        convert hval_eq using 2; wr_omega
    · have hq2eq : q2 = g := by wr_omega
      subst q2
      have hout_succ : cliqueRowOff g q1 + (g - (q1 + 1)) = cliqueRowOff g (q1 + 1) := by
        rw [cliqueRowOff_succ]; wr_omega
      sep_step -- r := 0
      sep_while
        (fun (r : ℕ) =>
          ⟨[h, a, g, ePtr, clEdgesOut, cliqueRowOff h (q1 * a + r), cliqueRowOff g (q1 + 1), q1, q1 * a, g, u2_2, eIdx_2, r],
           r ≤ a,
           35 * (a - r) + 25 + (g - (q1 + 1)) * (50 * g + 40 * a + 50) + 30,
           [Assn.list ePtr (encList M.edge), Assn.list clEdgesOut b2]⟩)
        (fun r => a - r)
        from 0
        with r
      · have hr_lt : r < a := by wr_omega
        have hur_lt : q1 * a + r < h := by
          have : (q1 + 1) * a ≤ g * a := Nat.mul_le_mul_right a (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
        have hro_next_le : cliqueRowOff h (q1 * a + r + 1) ≤ (completeGraph h).m :=
          cliqueRowOff_le_completeGraph_m (by wr_omega)
        have hro_succ : cliqueRowOff h (q1 * a + (r + 1)) = cliqueRowOff h (q1 * a + r) + (h - 1 - (q1 * a + r)) := by
          rw [← Nat.add_assoc, cliqueRowOff_succ]
        have hro_w : cliqueRowOff h (q1 * a + r) + (h - 1 - (q1 * a + r)) < 2 ^ w := by
          rw [← hro_succ, ← Nat.add_assoc]; wr_omega
        sep_step -- rowOff := rowOff + (h - 1 - (u1 + r))
        sep_step -- r := r + 1
      · have hreq : r = a := by wr_omega
        subst r
        have hmul_succ : q1 * a + a = (q1 + 1) * a := by ring
        rw [hmul_succ]
        sep_step -- q1 := q1 + 1
        · rw [← hout_succ]; exact ‹b2.take (cliqueRowOff g q1 + (g - (q1 + 1))) = _›
  · have hq1eq : q1 = g := by wr_omega
    subst q1
    have hfull : cliqueRowOff g g = (completeGraph g).m := by
      have h1 := completeGraph_edges_prefix_eq g g le_rfl
      have h2 : ((List.range g).flatMap fun i =>
          (List.range g).filterMap fun j => if i < j then some (i, j) else none) = (completeGraph g).edges := rfl
      rw [h2] at h1
      have hlen := congrArg List.length h1
      simp only [List.length_take] at hlen
      have hle := cliqueRowOff_le_completeGraph_m (h := g) le_rfl
      unfold Graph.m at *; wr_omega
    have hbuf_eq : curBuf = (groupCliqueModel h a g M).edge := by
      have ht := ‹curBuf.take (cliqueRowOff g g) = (groupCliqueModel h a g M).edge.take (cliqueRowOff g g)›
      rw [hfull, ← ‹curBuf.length = (completeGraph g).m›, List.take_length] at ht
      rw [‹curBuf.length = (completeGraph g).m›, ← hge_len, List.take_length] at ht
      exact ht
    sep_apply (congrArg (Assn.list clEdgesOut) hbuf_eq)
    sep_step -- return out
  · unfold groupCliqueEdgesCost
    have h0 : ((g : ℤ) - ↑(0 : ℕ)) * (50 * g + 40 * a + 50) = 50 * (↑g * ↑g) + 40 * (↑g * ↑a) + 50 * ↑g := by
      push_cast; ring
    have hgaZ : (↑g : ℤ) * ↑a ≤ ↑h := by exact_mod_cast hga
    rw [h0]; push_cast; wr_omega
  · simp [cliqueRowOff]

end MinorDecomp

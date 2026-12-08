module

public import MinorDecomp.Torso.Lemma61Chords
public import MinorDecomp.Society.OrderedBagsMath
public import MinorDecomp.Drivers.SurfaceContract
import MinorDecomp.Wram.FastArithHook

/-!
# Pure mathematical foundations for the Word-RAM algorithm of Lemma 6.1

This file supplies the pure mathematical definitions and theorems bridging the Word-RAM
vortex-processing loop of **Lemma 6.1 (An almost embedded supergraph of the torso)** (Section 6) to
`MinorDecomp/Society/OrderedBagsAlgo.lean` (Lemma 11.1) and `MinorDecomp/Torso/Lemma61Chords.lean`:

1. **First-seen deduplication and compact local vortex society (`dedupFirst`, `IsVmapFor`,
   `localVortexSociety`)**: compresses each vortex cell `c` onto `0, …, |c.verts.toFinset| - 1`
   in `O(c.encode.length)` time using one reusable `vmap[0..J.n-1]` array, proves
   `localVortexSociety_isValid` and `localVortexSociety_depth_le` (`S_loc.depth ≤ (c.toSociety J).depth`).
2. **Clique-pair emission (`cliquePairs`)**: emits all unordered pairs `(D[a], D[b])` (`a < b`)
   of each retained bag `D_i`, matching `Joins` iff `u ≠ v ∧ u ∈ D_i ∧ v ∈ D_i`.
3. **Lifting Lemma 11.1 output (`VortexResult`, `vortexResult_of_orderedBags`)**: lifts the output
   of `orderedBagsMain` on `localVortexSociety J c` back through `origV` to obtain a valid `Vortex`
   with `IsPathDecomposition`, bag order `≤ 2σ + 1`, and explicit encoding-size bound.
4. **Master bridge (`lemma61Algo_correct`)**: combines `OrdCellsMapResult R M'` with `VortexResult`
   on every vortex cell of `R` to obtain every mathematical conclusion of Lemma 6.1 (`K₀`, `L`,
   `E₀`, `deleteSet (J.torso K₀) A ≤ L`, `E₀.IsAlmostEmbedding L (K₀ \ A)`, `compOffNbr ≤ 3σ + 3`).
5. **Disjoint-vortex summation bounds**: sums `orderedBagsSpace`, `orderedBagsCostShape`, and
   `Vortex.encode.length` across all vortex cells using `R.DisjointVortexDisks` (`∑ nLoc ≤ J.n`).
-/

@[expose] public section

namespace MinorDecomp

open scoped BigOperators

/-! ## 1. First-seen deduplication and vertex renumbering map -/

/-- Left-to-right first-seen deduplication helper: appends each new element not already in `acc`. -/
def dedupFirstAux (acc : List ℕ) : List ℕ → List ℕ
  | [] => acc
  | v :: vs => if v ∈ acc then dedupFirstAux acc vs else dedupFirstAux (acc ++ [v]) vs

/-- Left-to-right first-seen deduplication of a vertex list, matching the `vmap[v] == n` scan. -/
def dedupFirst (xs : List ℕ) : List ℕ :=
  dedupFirstAux [] xs

lemma dedupFirstAux_nodup {acc xs : List ℕ} (h : acc.Nodup) : (dedupFirstAux acc xs).Nodup := by
  induction xs generalizing acc with
  | nil => exact h
  | cons v vs ih =>
    unfold dedupFirstAux
    split_ifs with hv
    · exact ih h
    · exact ih (List.nodup_append.mpr ⟨h, List.nodup_singleton v, fun a ha b hb heq =>
        hv (by simp only [List.mem_singleton] at hb; rw [← hb, ← heq]; exact ha)⟩)

lemma dedupFirst_nodup (xs : List ℕ) : (dedupFirst xs).Nodup :=
  dedupFirstAux_nodup List.nodup_nil

lemma mem_dedupFirstAux {acc xs : List ℕ} {x : ℕ} :
    x ∈ dedupFirstAux acc xs ↔ x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [dedupFirstAux]
  | cons v vs ih =>
    unfold dedupFirstAux
    split_ifs with hv
    · rw [ih]; constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem v h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl hv
          · exact Or.inr h
    · rw [ih]; simp only [List.mem_append, List.mem_cons]; tauto

lemma mem_dedupFirst {xs : List ℕ} {x : ℕ} : x ∈ dedupFirst xs ↔ x ∈ xs := by
  simp [dedupFirst, mem_dedupFirstAux]

lemma dedupFirst_toFinset (xs : List ℕ) : (dedupFirst xs).toFinset = xs.toFinset := by
  ext x; simp [mem_dedupFirst]

lemma dedupFirst_length_eq_card (xs : List ℕ) : (dedupFirst xs).length = xs.toFinset.card := by
  rw [← dedupFirst_toFinset, List.toFinset_card_of_nodup (dedupFirst_nodup xs)]

lemma dedupFirstAux_length_le (acc xs : List ℕ) :
    (dedupFirstAux acc xs).length ≤ acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp [dedupFirstAux]
  | cons v vs ih =>
    unfold dedupFirstAux
    split_ifs
    · have := ih acc; simp; wr_omega
    · have := ih (acc ++ [v]); simp at this ⊢; wr_omega

lemma dedupFirst_length_le (xs : List ℕ) : (dedupFirst xs).length ≤ xs.length := by
  simpa [dedupFirst] using dedupFirstAux_length_le [] xs

lemma dedupFirstAux_append (acc xs ys : List ℕ) :
    dedupFirstAux acc (xs ++ ys) = dedupFirstAux (dedupFirstAux acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.cons_append, dedupFirstAux]
    split_ifs <;> exact ih _

lemma dedupFirst_take_succ {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    dedupFirst (xs.take (i + 1)) =
      if xs[i]'hi ∈ dedupFirst (xs.take i) then dedupFirst (xs.take i)
      else dedupFirst (xs.take i) ++ [xs[i]'hi] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    dedupFirst, dedupFirstAux_append]
  rfl

/-- Predicate that an array `vm` of length `n` encodes the inverse of a duplicate-free list
`origV` of vertices `< n`, with sentinel `n` outside `origV`. -/
def IsVmapFor (n : ℕ) (origV vm : List ℕ) : Prop :=
  vm.length = n ∧
  origV.Nodup ∧
  (∀ v ∈ origV, v < n) ∧
  (∀ i (hi : i < origV.length), vm.getD (origV[i]'hi) 0 = i) ∧
  (∀ u < n, u ∉ origV → vm.getD u 0 = n)

lemma isVmapFor_nil (n : ℕ) : IsVmapFor n [] (List.replicate n n) := by
  refine ⟨List.length_replicate, List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
    fun _ hi => by simp at hi, fun u hu _ => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_replicate]

lemma isVmapFor_length_le {n : ℕ} {origV vm : List ℕ} (h : IsVmapFor n origV vm) :
    origV.length ≤ n := by
  have hsub : origV.toFinset ⊆ Finset.range n := fun v hv =>
    Finset.mem_range.mpr (h.2.2.1 v (List.mem_toFinset.mp hv))
  rw [← List.toFinset_card_of_nodup h.2.1]
  exact (Finset.card_le_card hsub).trans (by simp)

lemma isVmapFor_snoc {n : ℕ} {origV vm : List ℕ} (hvm : IsVmapFor n origV vm)
    {v : ℕ} (hv_lt : v < n) (hv_not : v ∉ origV) :
    IsVmapFor n (origV ++ [v]) (vm.set v origV.length) := by
  rcases hvm with ⟨hlen, hnd, hlt, hhit, hmiss⟩
  refine ⟨by simp [hlen],
    List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun a ha b hb heq =>
      hv_not (by simp only [List.mem_singleton] at hb; rw [← hb, ← heq]; exact ha)⟩,
    fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hlt x h1
      · simp only [List.mem_singleton] at h2; wr_omega,
    fun i hi => ?_, fun u hu hunot => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < origV.length
    · rw [List.getElem_append_left hilt]
      have hx_lt : origV[i]'hilt < n := hlt _ (List.getElem_mem hilt)
      have hne : origV[i]'hilt ≠ v := fun heq => hv_not (heq ▸ List.getElem_mem hilt)
      rw [List.getD_eq_getElem _ _ (by simp [hlen, hx_lt]),
        List.getElem_set_ne hne.symm, ← List.getD_eq_getElem _ _ (by wr_omega)]
      exact hhit i hilt
    · have hi_eq : i = origV.length := by wr_omega
      subst hi_eq
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [List.getD_eq_getElem _ _ (by simp [hlen, hv_lt]), List.getElem_set_self]
  · have hu_ne : u ≠ v := fun heq => hunot (by simp [heq])
    have hu_old : u ∉ origV := fun h => hunot (List.mem_append_left _ h)
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hu]),
      List.getElem_set_ne hu_ne.symm, ← List.getD_eq_getElem _ _ (by wr_omega)]
    exact hmiss u hu hu_old

lemma isVmapFor_mem_iff_ne {n : ℕ} {origV vm : List ℕ} (hvm : IsVmapFor n origV vm)
    {u : ℕ} (hu : u < n) :
    u ∈ origV ↔ vm.getD u 0 ≠ n := by
  have hle := isVmapFor_length_le hvm
  constructor
  · intro hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
    rw [hvm.2.2.2.1 i hi]; wr_omega
  · intro hne
    by_contra hnot
    exact hne (hvm.2.2.2.2 u hu hnot)

lemma isVmapFor_getD_lt {n : ℕ} {origV vm : List ℕ} (hvm : IsVmapFor n origV vm)
    {u : ℕ} (hu : u ∈ origV) :
    vm.getD u 0 < origV.length ∧ origV.getD (vm.getD u 0) 0 = u := by
  rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
  rw [hvm.2.2.2.1 i hi]
  exact ⟨hi, List.getD_eq_getElem _ _ hi⟩

lemma isVmapFor_clear_step {n : ℕ} {origV vm : List ℕ} (hvm : IsVmapFor n origV vm)
    {k : ℕ} (hk : k < origV.length) :
    let arr := (origV.take k).foldl (fun a v => a.set v n) vm
    arr.length = n ∧
    (∀ u < n, arr.getD u 0 = if u ∈ origV.drop k then vm.getD u 0 else n) := by
  induction k with
  | zero =>
    refine ⟨hvm.1, fun u hu => ?_⟩
    simp only [List.take_zero, List.foldl_nil, List.drop_zero]
    split_ifs with h
    · rfl
    · exact hvm.2.2.2.2 u hu h
  | succ k ih =>
    have hlt : k < origV.length := by wr_omega
    obtain ⟨hlen, hget⟩ := ih (by wr_omega)
    have htake : origV.take (k + 1) = origV.take k ++ [origV[k]'hlt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    wr_set arr := (origV.take k).foldl (fun a v => a.set v n) vm
    have hvk_lt : origV[k]'hlt < n := hvm.2.2.1 _ (List.getElem_mem hlt)
    refine ⟨by simp [hlen], fun u hu => ?_⟩
    by_cases huv : u = origV[k]'hlt
    · subst huv
      rw [List.getD_eq_getElem _ _ (by simp [hlen, hvk_lt]), List.getElem_set_self]
      have hnot : origV[k]'hlt ∉ origV.drop (k + 1) := by
        intro hm
        rcases List.mem_iff_getElem.mp hm with ⟨j, hj, hjeq⟩
        rw [List.getElem_drop] at hjeq
        have hlt2 : k + 1 + j < origV.length := by simp at hj; wr_omega
        have := (List.nodup_iff_injective_getElem.mp hvm.2.1)
          (a₁ := ⟨k + 1 + j, hlt2⟩) (a₂ := ⟨k, hlt⟩) hjeq
        have := congrArg Fin.val this; dsimp at this; wr_omega
      simp [hnot]
    · rw [List.getD_eq_getElem _ _ (by simp [hlen, hu]),
        List.getElem_set_ne (Ne.symm huv), ← List.getD_eq_getElem _ _ (by wr_omega), hget u hu]
      have hdrop : origV.drop k = origV[k]'hlt :: origV.drop (k + 1) := List.drop_eq_getElem_cons hlt
      simp only [hdrop, List.mem_cons, huv, false_or]

lemma isVmapFor_clear_all {n : ℕ} {origV vm : List ℕ} (hvm : IsVmapFor n origV vm) :
    origV.foldl (fun a v => a.set v n) vm = List.replicate n n := by
  cases h : origV.length with
  | zero =>
    have hnil : origV = [] := List.eq_nil_of_length_eq_zero h
    subst hnil
    apply List.ext_getElem (by simp [hvm.1])
    intro i hi1 hi2
    rw [List.getElem_replicate, ← List.getD_eq_getElem _ _ hi1]
    exact hvm.2.2.2.2 i (by simpa [hvm.1] using hi1) List.not_mem_nil
  | succ m =>
    have hstep := isVmapFor_clear_step hvm (k := m) (by wr_omega)
    have htake : origV = origV.take m ++ [origV[m]'(by wr_omega)] := by
      conv_lhs => rw [← List.take_length (l := origV), h]
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some]
    conv_lhs => rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    wr_set arr := (origV.take m).foldl (fun a v => a.set v n) vm
    have hvk_lt : origV[m]'(by wr_omega) < n := hvm.2.2.1 _ (List.getElem_mem _)
    apply List.ext_getElem (by simp [hstep.1])
    intro u hu1 hu2
    have hun : u < n := by simpa [hstep.1] using hu1
    rw [List.getElem_replicate]
    by_cases huv : u = origV[m]'(by wr_omega)
    · simp only [huv]
      exact List.getElem_set_self (by simpa [hstep.1] using hvk_lt)
    · rw [List.getElem_set_ne (Ne.symm huv), ← List.getD_eq_getElem _ _ (by wr_omega), hstep.2 u hun]
      have hdrop : origV.drop m = [origV[m]'(by wr_omega)] := by
        rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_nil_of_le (by wr_omega)]
      simp [hdrop, huv]

/-! ## 2. Compact local vortex society and depth preservation -/

/-- Build the compact local vortex society on `0, …, origV.length - 1` given `origV` and `vm`
satisfying `IsVmapFor J.n origV vm`. -/
def mkLocalVortexSociety (J : Graph) (c : Cell) (origV vm : List ℕ) : Society where
  graph :=
    { n := origV.length
      edges := c.edges.map fun j =>
        let e := J.edges.getD j (0, 0)
        (vm.getD e.1 0, vm.getD e.2 0) }
  sites := c.ports.map fun p => vm.getD p 0

lemma mkLocalVortexSociety_isValid {J : Graph} {A : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOff J A) {c : Cell} (hc : c ∈ R.cells)
    {origV vm : List ℕ} (hvm : IsVmapFor J.n origV vm)
    (horig_eq : origV.toFinset = c.verts.toFinset) :
    (mkLocalVortexSociety J c origV vm).IsValid := by
  have hmem_orig : ∀ v, v ∈ origV ↔ v ∈ c.verts := fun v => by
    have := Finset.ext_iff.mp horig_eq v; simpa using this
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
    obtain ⟨hjm, h1, h2⟩ := hR.cell_edge_ends hc hj
    rw [List.getD_eq_getElem _ _ hjm]
    exact ⟨(isVmapFor_getD_lt hvm ((hmem_orig _).mpr h1)).1,
      (isVmapFor_getD_lt hvm ((hmem_orig _).mpr h2)).1⟩
  · refine (hR.cell_ports_nodup hc).map_on fun a ha b hb heq => ?_
    have ha' := (hmem_orig a).mpr (hR.cell_ports_subset_verts hc ha)
    have hb' := (hmem_orig b).mpr (hR.cell_ports_subset_verts hc hb)
    have h1 := (isVmapFor_getD_lt hvm ha').2
    have h2 := (isVmapFor_getD_lt hvm hb').2
    rw [← h1, ← h2, heq]
  · intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact (isVmapFor_getD_lt hvm ((hmem_orig p).mpr (hR.cell_ports_subset_verts hc hp))).1

/-- Lift a local path through `origV` (preserving edge indices). -/
private def liftLocalPath (origV : List ℕ) (P : Path) : Path where
  verts := P.verts.map fun x => origV.getD x 0
  edges := P.edges

private lemma liftLocalPath_first (origV : List ℕ) {P : Path} (hne : P.verts ≠ []) :
    (liftLocalPath origV P).first = origV.getD P.first 0 := by
  cases h : P.verts with
  | nil => exact absurd h hne
  | cons a l => simp [liftLocalPath, Path.first, h]

private lemma liftLocalPath_last (origV : List ℕ) {P : Path} (hne : P.verts ≠ []) :
    (liftLocalPath origV P).last = origV.getD P.last 0 := by
  have haux : ∀ (l : List ℕ) (d : ℕ),
      (l.map fun x => origV.getD x 0).getLastD (origV.getD d 0) = origV.getD (l.getLastD d) 0 := by
    intro l
    induction l with
    | nil => intro d; rfl
    | cons a t ih => intro d; simp only [List.map_cons, List.getLastD_cons]; exact ih a
  cases hp : P.verts with
  | nil => exact absurd hp hne
  | cons a t =>
    simp only [liftLocalPath, Path.last, hp, List.map_cons, List.getLastD_cons]
    exact haux t a

private lemma liftLocalPath_inner (origV : List ℕ) (P : Path) :
    (liftLocalPath origV P).inner = P.inner.map fun x => origV.getD x 0 := by
  simp [liftLocalPath, Path.inner, List.map_tail, List.map_dropLast]

/-- **Depth preservation for compact local vortex societies**:
compressing a vortex cell `c` onto `0, …, |c.verts.toFinset| - 1` never increases society depth. -/
theorem mkLocalVortexSociety_depth_le {J : Graph} {A : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOff J A) {c : Cell} (hc : c ∈ R.cells)
    {origV vm : List ℕ} (hvm : IsVmapFor J.n origV vm)
    (horig_eq : origV.toFinset = c.verts.toFinset) :
    (mkLocalVortexSociety J c origV vm).depth ≤ (c.toSociety J).depth := by
  wr_set Sloc := mkLocalVortexSociety J c origV vm
  have hmem_orig : ∀ v, v ∈ origV ↔ v ∈ c.verts := fun v => by
    have := Finset.ext_iff.mp horig_eq v; simpa using this
  have horig_inj : ∀ x y, x < origV.length → y < origV.length →
      origV.getD x 0 = origV.getD y 0 → x = y := by
    intro x y hx hy heq
    rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at heq
    have := (List.nodup_iff_injective_getElem.mp hvm.2.1) (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) heq
    exact congrArg Fin.val this
  have hsite_lift : ∀ k < c.ports.length,
      origV.getD (Sloc.sites.getD k 0) 0 = c.ports.getD k 0 := by
    intro k hk
    have hkl : k < Sloc.sites.length := by simp [Sloc, mkLocalVortexSociety, hk]
    rw [List.getD_eq_getElem _ _ hkl, List.getD_eq_getElem _ _ hk]
    simp only [Sloc, mkLocalVortexSociety, List.getElem_map]
    exact (isVmapFor_getD_lt hvm ((hmem_orig _).mpr (hR.cell_ports_subset_verts hc (List.getElem_mem hk)))).2
  rw [Society.depth_le_iff]
  intro T hT
  let T' : Transaction := ⟨T.paths.map (liftLocalPath origV)⟩
  have hT'_ord : T'.paths.length = T.paths.length := by simp [T']
  suffices hT'_tx : T'.IsTransaction (c.toSociety J) by
    rw [← hT'_ord]
    exact Society.le_depth_of_isTransaction hT'_tx
  rcases hT with ⟨hpaths, hdisj, A_seg, B_seg, hA_seg, hB_seg, hAB_disj, hends⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Each lifted path is a proper path in `c.toSociety J`
    intro P' hP'
    rcases List.mem_map.mp hP' with ⟨P, hP, rfl⟩
    obtain ⟨⟨hne, hnd, hlen, hv_lt, hedges⟩, hinner⟩ := hpaths P hP
    refine ⟨⟨by simp [liftLocalPath, hne], ?_, by simp [liftLocalPath, hlen], ?_, ?_⟩, ?_⟩
    · refine hnd.map_on fun x hx y hy heq => horig_inj x y (hv_lt x hx) (hv_lt y hy) heq
    · intro u hu
      rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      have hxl : x < origV.length := hv_lt x hx
      rw [List.getD_eq_getElem _ _ hxl]
      exact hvm.2.2.1 _ (List.getElem_mem hxl)
    · intro i
      have hi : i.1 < P.edges.length := i.2
      obtain ⟨he_lt, _, hJ⟩ := hedges ⟨i.1, hi⟩
      have he_lt' : P.edges[i.1]'hi < (c.toSociety J).graph.m := by
        simpa [Sloc, mkLocalVortexSociety, Cell.toSociety, Graph.m] using he_lt
      refine ⟨he_lt', he_lt', ?_⟩
      have he_c : P.edges[i.1]'hi < c.edges.length := by
        simpa [Sloc, mkLocalVortexSociety, Graph.m] using he_lt
      have hce_mem : c.edges[P.edges[i.1]'hi]'he_c ∈ c.edges := List.getElem_mem he_c
      obtain ⟨hjm, hc1, hc2⟩ := hR.cell_edge_ends hc hce_mem
      have hl1 := (isVmapFor_getD_lt hvm ((hmem_orig _).mpr hc1)).2
      have hl2 := (isVmapFor_getD_lt hvm ((hmem_orig _).mpr hc2)).2
      have hi_v : i.1 < P.verts.length := by wr_omega
      have hi1_v : i.1 + 1 < P.verts.length := by wr_omega
      have hget_i : (liftLocalPath origV P).verts.getD i.1 0 = origV.getD (P.verts.getD i.1 0) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [liftLocalPath, hi_v]),
          List.getD_eq_getElem _ _ hi_v]; simp [liftLocalPath]
      have hget_i1 : (liftLocalPath origV P).verts.getD (i.1 + 1) 0 =
          origV.getD (P.verts.getD (i.1 + 1) 0) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [liftLocalPath, hi1_v]),
          List.getD_eq_getElem _ _ hi1_v]; simp [liftLocalPath]
      rw [hget_i, hget_i1]
      simp only [Cell.toSociety, Graph.edge, List.getElem_map, liftLocalPath]
      simp only [Sloc, mkLocalVortexSociety, Graph.edge, List.getElem_map, Fin.getElem_fin] at hJ
      have hgetJ : J.edges.getD (c.edges[P.edges[i.1]'hi]'he_c) (0, 0) =
          J.edge ⟨c.edges[P.edges[i.1]'hi]'he_c, hjm⟩ := List.getD_eq_getElem _ _ hjm
      change Joins (J.edges.getD (c.edges[P.edges[i.1]'hi]'he_c) (0, 0))
        (origV.getD (P.verts.getD i.1 0) 0) (origV.getD (P.verts.getD (i.1 + 1) 0) 0)
      rw [hgetJ] at hJ ⊢
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by rw [← h1, hl1], by rw [← h2, hl2]⟩
      · right; exact ⟨by rw [← h1, hl1], by rw [← h2, hl2]⟩
    · intro u hu hu_site
      rw [liftLocalPath_inner] at hu
      rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      have hx_v : x ∈ P.verts := by
        have h1 : P.verts.tail.dropLast ⊆ P.verts.tail := List.dropLast_subset _
        have h2 : P.verts.tail ⊆ P.verts := List.tail_subset _
        exact h2 (h1 hx)
      have hx_lt : x < origV.length := hv_lt x hx_v
      have hp_mem : origV.getD x 0 ∈ c.ports := hu_site
      have hv_x : vm.getD (origV.getD x 0) 0 = x := by
        rw [List.getD_eq_getElem _ _ hx_lt]; exact hvm.2.2.2.1 x hx_lt
      apply hinner x hx
      simp only [Sloc, mkLocalVortexSociety, List.mem_map]
      exact ⟨origV.getD x 0, hp_mem, hv_x⟩
  · -- Pairwise vertex-disjointness of lifted paths
    intro i j hij u hui huj
    have hi : i.1 < T.paths.length := by simpa [T'] using i.2
    have hj : j.1 < T.paths.length := by simpa [T'] using j.2
    have hij' : (⟨i.1, hi⟩ : Fin T.paths.length) ≠ ⟨j.1, hj⟩ :=
      fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
    simp only [T', Fin.getElem_fin, List.getElem_map, liftLocalPath, List.mem_map] at hui huj
    rcases hui with ⟨x, hx, rfl⟩
    rcases huj with ⟨y, hy, hxy⟩
    have hx_lt := (hpaths _ (List.getElem_mem hi)).1.2.2.2.1 x hx
    have hy_lt := (hpaths _ (List.getElem_mem hj)).1.2.2.2.1 y hy
    have heq : y = x := horig_inj y x hy_lt hx_lt hxy
    subst heq
    exact hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij' y hx hy
  · -- Lifted disjoint segments `A', B'` on `c.ports`
    rcases hA_seg with ⟨iA, lenA, hlenA, rfl⟩
    rcases hB_seg with ⟨iB, lenB, hlenB, rfl⟩
    have hslen : Sloc.sites.length = c.ports.length := by simp [Sloc, mkLocalVortexSociety]
    let A' : Set ℕ := {v | ∃ j < lenA, c.ports.getD ((iA + j) % c.ports.length) 0 = v}
    let B' : Set ℕ := {v | ∃ j < lenB, c.ports.getD ((iB + j) % c.ports.length) 0 = v}
    have hports_pos : ∀ k < lenA, (iA + k) % c.ports.length < c.ports.length := fun k _ => by
      by_cases hp0 : c.ports.length = 0
      · rw [hslen, hp0] at hlenA; wr_omega
      · exact Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)
    have hports_posB : ∀ k < lenB, (iB + k) % c.ports.length < c.ports.length := fun k _ => by
      by_cases hp0 : c.ports.length = 0
      · rw [hslen, hp0] at hlenB; wr_omega
      · exact Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)
    refine ⟨A', B', ⟨iA, lenA, hslen ▸ hlenA, rfl⟩, ⟨iB, lenB, hslen ▸ hlenB, rfl⟩, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro v ⟨j1, hj1, rfl⟩ ⟨j2, hj2, h2⟩
      have hk1 := hports_pos j1 hj1
      have hk2 := hports_posB j2 hj2
      have h1_eq := hsite_lift _ hk1
      have h2_eq := hsite_lift _ hk2
      have hlt1 : Sloc.sites.getD ((iA + j1) % c.ports.length) 0 < origV.length := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        exact (mkLocalVortexSociety_isValid hR hc hvm horig_eq).2.2 _ (List.getElem_mem _)
      have hlt2 : Sloc.sites.getD ((iB + j2) % c.ports.length) 0 < origV.length := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        exact (mkLocalVortexSociety_isValid hR hc hvm horig_eq).2.2 _ (List.getElem_mem _)
      have hloc_eq := horig_inj _ _ hlt1 hlt2 (by rw [h1_eq, h2_eq, h2])
      exact Set.disjoint_left.mp hAB_disj ⟨j1, hj1, by rw [hslen]⟩ ⟨j2, hj2, by rw [hslen, hloc_eq]⟩
    · intro P' hP'
      rcases List.mem_map.mp hP' with ⟨P, hP, rfl⟩
      have hne := (hpaths P hP).1.1
      rw [liftLocalPath_first origV hne, liftLocalPath_last origV hne]
      have hliftA : ∀ x, x ∈ {v | ∃ j < lenA, Sloc.sites.getD ((iA + j) % Sloc.sites.length) 0 = v} →
          origV.getD x 0 ∈ A' := by
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, hj, by rw [hslen, hsite_lift _ (hports_pos j hj)]⟩
      have hliftB : ∀ x, x ∈ {v | ∃ j < lenB, Sloc.sites.getD ((iB + j) % Sloc.sites.length) 0 = v} →
          origV.getD x 0 ∈ B' := by
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, hj, by rw [hslen, hsite_lift _ (hports_posB j hj)]⟩
      rcases hends P hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hliftA _ h1, hliftB _ h2⟩
      · exact Or.inr ⟨hliftB _ h1, hliftA _ h2⟩

/-! ## 3. Clique-pair emission on retained bags -/

/-- All ordered pairs `(xs[a], xs[b])` with `a < b < xs.length` for a fixed `a`. -/
def cliquePairsFrom (xs : List ℕ) (a : ℕ) : List (ℕ × ℕ) :=
  (List.range (xs.length - (a + 1))).map fun d => (xs.getD a 0, xs.getD (a + 1 + d) 0)

/-- All pairs `(xs[a], xs[b])` with `0 ≤ a < b < xs.length`. -/
def cliquePairs (xs : List ℕ) : List (ℕ × ℕ) :=
  (List.range xs.length).flatMap (cliquePairsFrom xs)

lemma length_cliquePairsFrom (xs : List ℕ) (a : ℕ) :
    (cliquePairsFrom xs a).length = xs.length - (a + 1) := by
  simp [cliquePairsFrom]

lemma length_cliquePairs_le (xs : List ℕ) :
    (cliquePairs xs).length ≤ xs.length * xs.length := by
  unfold cliquePairs
  rw [List.length_flatMap]
  have hle : ∀ k ∈ (List.range xs.length).map (fun a => (cliquePairsFrom xs a).length), k ≤ xs.length := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨a, _, rfl⟩
    rw [length_cliquePairsFrom]; wr_omega
  have hsum : ∀ ls : List ℕ, (∀ k ∈ ls, k ≤ xs.length) → ls.sum ≤ ls.length * xs.length := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hls a (List.mem_cons_self ..)
      have ht := ih fun k hk => hls k (List.mem_cons_of_mem a hk)
      wr_omega
  have := hsum _ hle
  simpa using this

lemma mem_cliquePairs_iff {xs : List ℕ} {e : ℕ × ℕ} :
    e ∈ cliquePairs xs ↔ ∃ a b, a < b ∧ b < xs.length ∧ e = (xs.getD a 0, xs.getD b 0) := by
  simp only [cliquePairs, cliquePairsFrom, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨a, ha, d, hd, rfl⟩
    exact ⟨a, a + 1 + d, by wr_omega, by wr_omega, rfl⟩
  · rintro ⟨a, b, hab, hb, rfl⟩
    exact ⟨a, by wr_omega, b - (a + 1), by wr_omega, by congr 2; wr_omega⟩

lemma joins_cliquePairs_iff {xs : List ℕ} (hnd : xs.Nodup) {u v : ℕ} :
    (∃ e ∈ cliquePairs xs, Joins e u v) ↔ u ≠ v ∧ u ∈ xs ∧ v ∈ xs := by
  constructor
  · rintro ⟨e, he, hJ⟩
    rcases mem_cliquePairs_iff.mp he with ⟨a, b, hab, hb, rfl⟩
    have ha : a < xs.length := by wr_omega
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hJ
    have hne : xs[a]'ha ≠ xs[b]'hb := fun heq => by
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq
      have := congrArg Fin.val this; dsimp at this; wr_omega
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, List.getElem_mem ha, List.getElem_mem hb⟩
    · exact ⟨hne.symm, List.getElem_mem hb, List.getElem_mem ha⟩
  · rintro ⟨hne, hu, hv⟩
    rcases List.mem_iff_getElem.mp hu with ⟨a, ha, rfl⟩
    rcases List.mem_iff_getElem.mp hv with ⟨b, hb, rfl⟩
    have hab_ne : a ≠ b := fun h => hne (by subst h; rfl)
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · refine ⟨(xs.getD a 0, xs.getD b 0), mem_cliquePairs_iff.mpr ⟨a, b, hlt, hb, rfl⟩,
        Or.inl ⟨List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb⟩⟩
    · refine ⟨(xs.getD b 0, xs.getD a 0), mem_cliquePairs_iff.mpr ⟨b, a, hgt, ha, rfl⟩,
        Or.inr ⟨List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ ha⟩⟩

/-! ## 4. Lifting `orderedBagsMain` output to a `Vortex` and `VortexResult` -/

/-- The `Vortex` produced by the Word-RAM algorithm for a single vortex cell `c` from the local
Lemma 11.1 output `(retAll_loc, Ds_loc)` and vertex back-map `origV`. -/
def liftedVortex (c : Cell) (origV retAll_loc : List ℕ) (Ds_loc : List (List ℕ)) : Vortex where
  sites := c.ports
  verts := retAll_loc.map fun x => origV.getD x 0
  edges := (Ds_loc.map fun D => D.map fun x => origV.getD x 0).flatMap cliquePairs
  bags := Ds_loc.map fun D => D.map fun x => origV.getD x 0
  face := c.face

/-- Postcondition for one processed vortex cell `c` of a rendition `R` of `J - A`, capturing
everything needed both for the correctness of Lemma 6.1 and for linear-size encoding bounds. -/
def VortexResult (J : Graph) (c : Cell) (σ : ℕ) (W : Vortex) : Prop :=
  W.sites = c.ports ∧
  W.face = c.face ∧
  W.verts.Nodup ∧
  W.verts.toFinset ⊆ c.verts.toFinset ∧
  W.IsPathDecomposition ∧
  (∀ b ∈ W.bags, b.toFinset.card ≤ 2 * σ + 1) ∧
  W.encode.length ≤ 5 + (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) * c.verts.toFinset.card ∧
  ∃ B : List (Finset ℕ),
    B.length = c.ports.length ∧
    (∀ i : Fin B.length, B[i] ⊆ c.verts.toFinset) ∧
    (∀ i : Fin c.ports.length, c.ports[i] ∈ B.getD i.1 ∅) ∧
    (∀ v ∈ c.verts, ∃ i : Fin B.length, v ∈ B[i]) ∧
    (∀ j ∈ c.edges, ∃ i : Fin B.length,
      (J.edges.getD j (0, 0)).1 ∈ B[i] ∧ (J.edges.getD j (0, 0)).2 ∈ B[i]) ∧
    (∀ v, ∀ i j l : Fin B.length, i ≤ j → j ≤ l → v ∈ B[i] → v ∈ B[l] → v ∈ B[j]) ∧
    PathAdhesionAtMost B σ ∧
    W.verts.toFinset = retainedSet c.ports B ∧
    (∀ i : Fin c.ports.length, (W.bags.getD i.1 []).toFinset = retainedBag c.ports B i.1) ∧
    ∀ u v, (∃ e ∈ W.edges, Joins e u v) ↔
      u ≠ v ∧ ∃ i : Fin c.ports.length, u ∈ retainedBag c.ports B i.1 ∧ v ∈ retainedBag c.ports B i.1

/-- Encoding-length bound for `Vortex.encode`. -/
lemma vortex_encode_length (W : Vortex) :
    W.encode.length =
      (1 + W.sites.length) + (1 + W.verts.length) + (1 + 2 * W.edges.length) +
      (1 + W.bags.length + (W.bags.map List.length).sum) + 1 := by
  unfold Vortex.encode encList encPairs encLists
  have hpairs : (W.edges.flatMap fun e => [e.1, e.2]).length = 2 * W.edges.length := by
    induction W.edges with
    | nil => simp
    | cons e es ih => simp [ih]; wr_omega
  have hlists : (W.bags.flatMap encList).length = W.bags.length + (W.bags.map List.length).sum := by
    induction W.bags with
    | nil => simp
    | cons b bs ih => simp [encList, ih]; wr_omega
  simp only [List.length_append, List.length_cons, List.length_nil, hpairs, hlists]
  wr_omega

/-- Pure lifting lemma: any output `(Ds_loc, Ps_loc, retAll_loc)` satisfying `orderedBagsSpec` on
`mkLocalVortexSociety J c origV vm` lifts via `liftedVortex` to `VortexResult J c σ W`. -/
theorem vortexResult_of_orderedBags {J : Graph} {A : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOff J A) {c : Cell} (hc : c ∈ R.cells) {σ : ℕ}
    {origV vm : List ℕ} (hvm : IsVmapFor J.n origV vm)
    (horig_eq : origV.toFinset = c.verts.toFinset)
    {Ds_loc Ps_loc : List (List ℕ)} {retAll_loc : List ℕ}
    (hDs_len : Ds_loc.length = (mkLocalVortexSociety J c origV vm).sites.length)
    (hPs_len : Ps_loc.length = (mkLocalVortexSociety J c origV vm).sites.length)
    (hPD : (mkLocalVortexSociety J c origV vm).graph.IsPathDecomposition (ordBagsOf Ds_loc Ps_loc))
    (hsites : ∀ i : Fin (mkLocalVortexSociety J c origV vm).sites.length,
      (mkLocalVortexSociety J c origV vm).sites[i] ∈ (ordBagsOf Ds_loc Ps_loc).getD i.1 ∅)
    (hadh : PathAdhesionAtMost (ordBagsOf Ds_loc Ps_loc) σ)
    (hlist : ∀ i : Fin (mkLocalVortexSociety J c origV vm).sites.length,
      (Ds_loc.getD i.1 []).Nodup ∧
      (Ds_loc.getD i.1 []).toFinset = retainedBag (mkLocalVortexSociety J c origV vm).sites (ordBagsOf Ds_loc Ps_loc) i.1 ∧
      (Ds_loc.getD i.1 []).length ≤ 2 * σ + 1)
    (hret_nd : retAll_loc.Nodup)
    (hret_len : retAll_loc.length ≤ origV.length)
    (hret_fin : retAll_loc.toFinset = retainedSet (mkLocalVortexSociety J c origV vm).sites (ordBagsOf Ds_loc Ps_loc)) :
    VortexResult J c σ (liftedVortex c origV retAll_loc Ds_loc) := by
  wr_set Sloc := mkLocalVortexSociety J c origV vm
  wr_set Bloc := ordBagsOf Ds_loc Ps_loc
  wr_set W := liftedVortex c origV retAll_loc Ds_loc
  have hslen : Sloc.sites.length = c.ports.length := by simp [Sloc, mkLocalVortexSociety]
  have hBloc_len : Bloc.length = c.ports.length := by
    simp [Bloc, ordBagsOf, hDs_len, hPs_len, hslen]
  have hmem_orig : ∀ v, v ∈ origV ↔ v ∈ c.verts := fun v => by
    have := Finset.ext_iff.mp horig_eq v; simpa using this
  have horig_inj : ∀ x y, x < origV.length → y < origV.length →
      origV.getD x 0 = origV.getD y 0 → x = y := by
    intro x y hx hy heq
    rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at heq
    have := (List.nodup_iff_injective_getElem.mp hvm.2.1) (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) heq
    exact congrArg Fin.val this
  have hBloc_lt : ∀ i : Fin Bloc.length, ∀ x ∈ Bloc[i], x < origV.length := fun i x hx =>
    Finset.mem_range.mp (hPD.2.2.1 i hx)
  -- Lift each local bag `Bloc[i]` through `origV.getD · 0`
  let f : ℕ → ℕ := fun x => origV.getD x 0
  let B : List (Finset ℕ) := Bloc.map fun b => b.image f
  have hB_len : B.length = c.ports.length := by simp [B, hBloc_len]
  have hf_inj_on : ∀ {S : Finset ℕ}, (∀ x ∈ S, x < origV.length) → Set.InjOn f (S : Set ℕ) :=
    fun hS x hx y hy heq => horig_inj x y (hS x hx) (hS y hy) heq
  have hB_getD : ∀ i : ℕ, B.getD i ∅ = (Bloc.getD i ∅).image f := by
    intro i
    by_cases hi : i < Bloc.length
    · rw [List.getD_eq_getElem _ _ (by simp [B, hi]), List.getD_eq_getElem _ _ hi]; simp [B]
    · rw [List.getD_eq_default _ _ (by simp [B]; wr_omega),
        List.getD_eq_default _ _ (by wr_omega)]; simp
  have hf_inter : ∀ {S₁ S₂ : Finset ℕ},
      (∀ x ∈ S₁, x < origV.length) → (∀ x ∈ S₂, x < origV.length) →
      S₁.image f ∩ S₂.image f = (S₁ ∩ S₂).image f := by
    intro S₁ S₂ h1 h2
    ext v; simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
      have heq := horig_inj y x (h2 y hy) (h1 x hx) hxy
      exact ⟨x, ⟨hx, heq ▸ hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
  have hBloc_getD_lt : ∀ i x, x ∈ Bloc.getD i ∅ → x < origV.length := by
    intro i x hx
    by_cases hi : i < Bloc.length
    · rw [List.getD_eq_getElem _ _ hi] at hx; exact hBloc_lt ⟨i, hi⟩ x hx
    · rw [List.getD_eq_default _ _ (by wr_omega)] at hx; exact absurd hx (Finset.notMem_empty x)
  have hsite_f : ∀ i : Fin c.ports.length, f (Sloc.sites.getD i.1 0) = c.ports.getD i.1 0 := by
    intro i
    rw [List.getD_eq_getElem _ _ (by rw [hslen]; exact i.2), List.getD_eq_getElem _ _ i.2]
    simp only [Sloc, mkLocalVortexSociety, List.getElem_map, f]
    exact (isVmapFor_getD_lt hvm ((hmem_orig _).mpr (hR.cell_ports_subset_verts hc (List.getElem_mem i.2)))).2
  have hsites_img : Sloc.sites.toFinset.image f = c.ports.toFinset := by
    ext v; simp only [Finset.mem_image, List.mem_toFinset, Sloc, mkLocalVortexSociety, List.mem_map, f]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [(isVmapFor_getD_lt hvm ((hmem_orig p).mpr (hR.cell_ports_subset_verts hc hp))).2]
      exact hp
    · intro hv
      exact ⟨vm.getD v 0, ⟨v, hv, rfl⟩,
        (isVmapFor_getD_lt hvm ((hmem_orig v).mpr (hR.cell_ports_subset_verts hc hv))).2⟩
  have hret_img : (retainedSet Sloc.sites Bloc).image f = retainedSet c.ports B := by
    unfold retainedSet
    rw [Finset.image_union, hsites_img]
    congr 1
    have hbl_eq : B.length - 1 = Bloc.length - 1 := by simp [B]
    rw [hbl_eq]
    ext v
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨x, ⟨i, hi, hxi⟩, rfl⟩
      refine ⟨i, hi, ?_⟩
      rw [hB_getD i, hB_getD (i + 1), hf_inter (hBloc_getD_lt i) (hBloc_getD_lt (i + 1))]
      exact Finset.mem_image.mpr ⟨x, hxi, rfl⟩
    · rintro ⟨i, hi, hvi⟩
      rw [hB_getD i, hB_getD (i + 1), hf_inter (hBloc_getD_lt i) (hBloc_getD_lt (i + 1)),
        Finset.mem_image] at hvi
      rcases hvi with ⟨x, hxi, rfl⟩
      exact ⟨x, ⟨i, hi, hxi⟩, rfl⟩
  have hretBag_img : ∀ i : Fin c.ports.length,
      (retainedBag Sloc.sites Bloc i.1).image f = retainedBag c.ports B i.1 := by
    intro i
    unfold retainedBag leftAdhesion rightAdhesion
    rw [Finset.image_union, Finset.image_union, Finset.image_singleton, hsite_f i]
    congr 1
    · congr 1
      split_ifs with h0
      · simp
      · rw [hB_getD (i.1 - 1), hB_getD i.1, hf_inter (hBloc_getD_lt (i.1 - 1)) (hBloc_getD_lt i.1)]
    · rw [hB_getD i.1, hB_getD (i.1 + 1), hf_inter (hBloc_getD_lt i.1) (hBloc_getD_lt (i.1 + 1))]
  -- Local bounds on `Ds_loc` and `retAll_loc`
  have hret_lt : ∀ x ∈ retAll_loc, x < origV.length := by
    intro x hx
    have hx' : x ∈ retainedSet Sloc.sites Bloc := hret_fin ▸ List.mem_toFinset.mpr hx
    simp only [retainedSet, Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_inter] at hx'
    rcases hx' with hxS | ⟨k, _, hxk, _⟩
    · exact (mkLocalVortexSociety_isValid hR hc hvm horig_eq).2.2 x hxS
    · exact hBloc_getD_lt k x hxk
  have hDloc_lt : ∀ i : Fin c.ports.length, ∀ x ∈ Ds_loc.getD i.1 [], x < origV.length := by
    intro i x hx
    have hx' : x ∈ retainedBag Sloc.sites Bloc i.1 :=
      (hlist ⟨i.1, hslen.symm ▸ i.2⟩).2.1 ▸ List.mem_toFinset.mpr hx
    have hsub_ret : retainedBag Sloc.sites Bloc i.1 ⊆ retainedSet Sloc.sites Bloc := by
      intro y hy
      simp only [retainedBag, leftAdhesion, rightAdhesion, retainedSet, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset] at hy ⊢
      rcases hy with (rfl | hL) | hR
      · left; rw [List.getD_eq_getElem _ _ (by rw [hslen]; exact i.2)]; exact List.getElem_mem _
      · split_ifs at hL with h0
        · exact absurd hL (Finset.notMem_empty y)
        · right; refine ⟨i.1 - 1, by wr_omega, ?_⟩; rwa [Nat.sub_add_cancel (by wr_omega)]
      · right
        have hi1 : i.1 + 1 < Bloc.length := by
          by_contra hge
          rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hR
          exact Finset.notMem_empty y (Finset.mem_inter.mp hR).2
        exact ⟨i.1, by wr_omega, hR⟩
    exact hret_lt x (List.mem_toFinset.mp (hret_fin.symm ▸ hsub_ret hx'))
  have hW_verts_nd : W.verts.Nodup :=
    hret_nd.map_on fun x hx y hy heq => horig_inj x y (hret_lt x hx) (hret_lt y hy) heq
  have hW_verts_fin : W.verts.toFinset = retainedSet c.ports B := by
    change (retAll_loc.map f).toFinset = retainedSet c.ports B
    rw [list_toFinset_map, hret_fin, hret_img]
  have hW_bags_len : W.bags.length = c.ports.length := by simp [W, liftedVortex, hDs_len, hslen]
  have hW_bags_getD : ∀ i : Fin c.ports.length,
      W.bags.getD i.1 [] = (Ds_loc.getD i.1 []).map f := by
    intro i
    have hiD : i.1 < Ds_loc.length := by rw [hDs_len, hslen]; exact i.2
    rw [List.getD_eq_getElem _ _ (by rw [hW_bags_len]; exact i.2),
      List.getD_eq_getElem _ _ hiD]
    simp [W, liftedVortex, f]
  have hW_bags_fin : ∀ i : Fin c.ports.length,
      (W.bags.getD i.1 []).toFinset = retainedBag c.ports B i.1 := by
    intro i
    rw [hW_bags_getD i, list_toFinset_map, (hlist ⟨i.1, hslen.symm ▸ i.2⟩).2.1, hretBag_img i]
  have hW_bags_nd : ∀ i : Fin c.ports.length, (W.bags.getD i.1 []).Nodup := fun i => by
    rw [hW_bags_getD i]
    exact (hlist ⟨i.1, hslen.symm ▸ i.2⟩).1.map_on fun x hx y hy heq =>
      horig_inj x y (hDloc_lt i x hx) (hDloc_lt i y hy) heq
  have hW_bags_card : ∀ b ∈ W.bags, b.toFinset.card ≤ 2 * σ + 1 := by
    intro b hb
    rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
    have hi' : i < c.ports.length := hW_bags_len ▸ hi
    have hget : W.bags[i]'hi = (Ds_loc.getD i []).map f := by
      rw [← List.getD_eq_getElem _ _ hi]; exact hW_bags_getD ⟨i, hi'⟩
    rw [hget]
    exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact (hlist ⟨i, hslen.symm ▸ hi'⟩).2.2)
  -- Path decomposition properties of `B`
  have hB_sub : ∀ i : Fin B.length, B[i] ⊆ c.verts.toFinset := by
    intro i v hv
    simp only [B, Fin.getElem_fin, List.getElem_map, Finset.mem_image, f] at hv
    rcases hv with ⟨x, hx, rfl⟩
    have hxl := hBloc_lt ⟨i.1, by simpa [B] using i.2⟩ x hx
    rw [List.getD_eq_getElem _ _ hxl, List.mem_toFinset]
    exact (hmem_orig _).mp (List.getElem_mem hxl)
  have hB_sites : ∀ i : Fin c.ports.length, c.ports[i] ∈ B.getD i.1 ∅ := by
    intro i
    rw [hB_getD i.1, Finset.mem_image]
    refine ⟨Sloc.sites[i.1]'(hslen.symm ▸ i.2), hsites ⟨i.1, hslen.symm ▸ i.2⟩, ?_⟩
    have := hsite_f i
    rw [List.getD_eq_getElem _ _ (hslen.symm ▸ i.2), List.getD_eq_getElem _ _ i.2] at this
    exact this
  have hB_vcov : ∀ v ∈ c.verts, ∃ i : Fin B.length, v ∈ B[i] := by
    intro v hv
    obtain ⟨hx_lt, hx_eq⟩ := isVmapFor_getD_lt hvm ((hmem_orig v).mpr hv)
    obtain ⟨i, hi⟩ := hPD.2.2.2.1 (vm.getD v 0) hx_lt
    refine ⟨⟨i.1, by simp [B, i.2]⟩, ?_⟩
    simp only [B, Fin.getElem_fin, List.getElem_map, Finset.mem_image, f]
    exact ⟨vm.getD v 0, hi, hx_eq⟩
  have hB_ecov : ∀ j ∈ c.edges, ∃ i : Fin B.length,
      (J.edges.getD j (0, 0)).1 ∈ B[i] ∧ (J.edges.getD j (0, 0)).2 ∈ B[i] := by
    intro j hj
    obtain ⟨hjm, h1, h2⟩ := hR.cell_edge_ends hc hj
    have he_mem : (vm.getD (J.edges.getD j (0, 0)).1 0, vm.getD (J.edges.getD j (0, 0)).2 0) ∈ Sloc.graph.edges := by
      simp only [Sloc, mkLocalVortexSociety, List.mem_map]; exact ⟨j, hj, rfl⟩
    obtain ⟨i, hi1, hi2⟩ := hPD.2.2.2.2.1 _ he_mem
    refine ⟨⟨i.1, by simp [B, i.2]⟩, ?_, ?_⟩
    · simp only [B, Fin.getElem_fin, List.getElem_map, Finset.mem_image, f]
      exact ⟨_, hi1, (isVmapFor_getD_lt hvm ((hmem_orig _).mpr (by rwa [List.getD_eq_getElem _ _ hjm]))).2⟩
    · simp only [B, Fin.getElem_fin, List.getElem_map, Finset.mem_image, f]
      exact ⟨_, hi2, (isVmapFor_getD_lt hvm ((hmem_orig _).mpr (by rwa [List.getD_eq_getElem _ _ hjm]))).2⟩
  have hB_int : ∀ v, ∀ i j l : Fin B.length, i ≤ j → j ≤ l → v ∈ B[i] → v ∈ B[l] → v ∈ B[j] := by
    intro v i j l hij hjl hvi hvl
    have hi : i.1 < Bloc.length := by simpa [B] using i.2
    have hj : j.1 < Bloc.length := by simpa [B] using j.2
    have hl : l.1 < Bloc.length := by simpa [B] using l.2
    simp only [B, Fin.getElem_fin, List.getElem_map, Finset.mem_image, f] at hvi hvl ⊢
    rcases hvi with ⟨x, hxi, rfl⟩
    rcases hvl with ⟨y, hyl, hxy⟩
    have heq := horig_inj y x (hBloc_lt ⟨l.1, hl⟩ y hyl) (hBloc_lt ⟨i.1, hi⟩ x hxi) hxy
    exact ⟨x, hPD.2.2.2.2.2 x ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩ hij hjl hxi (heq ▸ hyl), rfl⟩
  have hB_adh : PathAdhesionAtMost B σ := by
    intro i hi
    have hi' : i + 1 < Bloc.length := by simpa [B] using hi
    simp only [B, List.getElem_map]
    have hlt1 : ∀ x ∈ Bloc[i]'(by wr_omega), x < origV.length := hBloc_lt ⟨i, by wr_omega⟩
    have hlt2 : ∀ x ∈ Bloc[i + 1]'hi', x < origV.length := hBloc_lt ⟨i + 1, hi'⟩
    rw [hf_inter hlt1 hlt2]
    exact Finset.card_image_le.trans (hadh i hi')
  -- Edges `Joins` equivalence
  have hW_edges_joins : ∀ u v, (∃ e ∈ W.edges, Joins e u v) ↔
      u ≠ v ∧ ∃ i : Fin c.ports.length, u ∈ retainedBag c.ports B i.1 ∧ v ∈ retainedBag c.ports B i.1 := by
    intro u v
    constructor
    · rintro ⟨e, he, hJ⟩
      simp only [W, liftedVortex, List.mem_flatMap] at he
      rcases he with ⟨bag, hbag, he_cp⟩
      rcases List.mem_iff_getElem.mp hbag with ⟨i, hi, rfl⟩
      have hi' : i < c.ports.length := by simp [hDs_len, hslen] at hi; exact hi
      have hbag_eq : (Ds_loc.map fun D => D.map f)[i]'hi = W.bags.getD i [] := by
        rw [hW_bags_getD ⟨i, hi'⟩, List.getElem_map, List.getD_eq_getElem _ _ (by rw [hDs_len, hslen]; exact hi')]
      rw [hbag_eq] at he_cp
      obtain ⟨hne, hu, hv⟩ := (joins_cliquePairs_iff (hW_bags_nd ⟨i, hi'⟩)).mp ⟨e, he_cp, hJ⟩
      exact ⟨hne, ⟨i, hi'⟩, hW_bags_fin ⟨i, hi'⟩ ▸ List.mem_toFinset.mpr hu,
        hW_bags_fin ⟨i, hi'⟩ ▸ List.mem_toFinset.mpr hv⟩
    · rintro ⟨hne, i, hu, hv⟩
      have hu' : u ∈ W.bags.getD i.1 [] := List.mem_toFinset.mp ((hW_bags_fin i).symm ▸ hu)
      have hv' : v ∈ W.bags.getD i.1 [] := List.mem_toFinset.mp ((hW_bags_fin i).symm ▸ hv)
      obtain ⟨e, he_cp, hJ⟩ := (joins_cliquePairs_iff (hW_bags_nd i)).mpr ⟨hne, hu', hv'⟩
      refine ⟨e, ?_, hJ⟩
      simp only [W, liftedVortex, List.mem_flatMap]
      have hmem : W.bags.getD i.1 [] ∈ W.bags := by
        rw [List.getD_eq_getElem _ _ (by rw [hW_bags_len]; exact i.2)]; exact List.getElem_mem _
      exact ⟨W.bags.getD i.1 [], hmem, he_cp⟩
  -- `W.verts.toFinset ⊆ c.verts.toFinset`
  have hW_verts_sub : W.verts.toFinset ⊆ c.verts.toFinset := by
    intro v hv
    rw [List.mem_toFinset] at hv
    rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
    have hxl := hret_lt x hx
    rw [List.getD_eq_getElem _ _ hxl, List.mem_toFinset]
    exact (hmem_orig _).mp (List.getElem_mem hxl)
  -- `W.IsPathDecomposition`
  have hW_pd : W.IsPathDecomposition := by
    have hDi_eq_inter : ∀ i : Fin c.ports.length,
        retainedBag c.ports B i.1 = retainedSet c.ports B ∩ B.getD i.1 ∅ := by
      intro i
      rw [← hretBag_img i, ← hret_img, hB_getD i.1]
      have hBloc_len_loc : Bloc.length = (mkLocalVortexSociety J c origV vm).sites.length := by
        simp [Bloc, ordBagsOf, hDs_len, hPs_len]; rfl
      have hloc_inter := retainedBag_eq_inter hPD hBloc_len_loc hsites ⟨i.1, hslen.symm ▸ i.2⟩
      rw [hloc_inter]
      refine (hf_inter (fun x hx => ?_) (hBloc_getD_lt i.1)).symm
      exact hret_lt x (List.mem_toFinset.mp (hret_fin.symm ▸ hx))
    refine ⟨hW_bags_len, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [← List.mem_toFinset, hW_bags_fin j]
      simp only [retainedBag, Finset.mem_union, Finset.mem_singleton]
      exact Or.inl (Or.inl (List.getD_eq_getElem _ _ j.2).symm)
    · intro b hb v hv
      rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
      have hi' : i < c.ports.length := hW_bags_len ▸ hi
      rw [← List.mem_toFinset, hW_verts_fin]
      have hv1 : v ∈ retainedBag c.ports B i := by
        rw [← hW_bags_fin ⟨i, hi'⟩, List.getD_eq_getElem _ _ hi, List.mem_toFinset]; exact hv
      exact (Finset.mem_inter.mp (hDi_eq_inter ⟨i, hi'⟩ ▸ hv1)).1
    · intro v hv
      rw [← List.mem_toFinset, hW_verts_fin] at hv
      simp only [retainedSet, Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion,
        Finset.mem_range] at hv
      rcases hv with hvP | ⟨i, hi, hvi⟩
      · rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
        refine ⟨W.bags[k]'(by wr_omega), List.getElem_mem _, ?_⟩
        rw [← List.mem_toFinset, ← List.getD_eq_getElem _ _ (by wr_omega), hW_bags_fin ⟨k, hk⟩]
        simp only [retainedBag, Finset.mem_union, Finset.mem_singleton]
        exact Or.inl (Or.inl (List.getD_eq_getElem _ _ hk).symm)
      · have hi' : i < c.ports.length := by wr_omega
        refine ⟨W.bags[i]'(by wr_omega), List.getElem_mem _, ?_⟩
        rw [← List.mem_toFinset, ← List.getD_eq_getElem _ _ (by wr_omega), hW_bags_fin ⟨i, hi'⟩]
        exact Finset.mem_union_right _ hvi
    · intro e he
      simp only [W, liftedVortex, List.mem_flatMap] at he
      rcases he with ⟨b, hb, he_cp⟩
      rcases mem_cliquePairs_iff.mp he_cp with ⟨a, c_idx, hac, hc_lt, rfl⟩
      refine ⟨b, hb, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
      · rw [List.getD_eq_getElem _ _ hc_lt]; exact List.getElem_mem _
    · intro v i j l hij hjl hi hl
      have hl_lt : l < W.bags.length := by
        by_contra hge; rw [List.getD_eq_default _ _ (by wr_omega)] at hl; exact List.not_mem_nil hl
      have hl_p : l < c.ports.length := hW_bags_len ▸ hl_lt
      have hi_p : i < c.ports.length := by wr_omega
      have hj_p : j < c.ports.length := by wr_omega
      rw [← List.mem_toFinset, hW_bags_fin ⟨i, hi_p⟩, hDi_eq_inter ⟨i, hi_p⟩, Finset.mem_inter] at hi
      rw [← List.mem_toFinset, hW_bags_fin ⟨l, hl_p⟩, hDi_eq_inter ⟨l, hl_p⟩, Finset.mem_inter] at hl
      rw [← List.mem_toFinset, hW_bags_fin ⟨j, hj_p⟩, hDi_eq_inter ⟨j, hj_p⟩, Finset.mem_inter]
      refine ⟨hi.1, ?_⟩
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hi hl ⊢
      exact hB_int v ⟨i, by wr_omega⟩ ⟨j, by wr_omega⟩ ⟨l, by wr_omega⟩ hij hjl hi.2 hl.2
  -- Encoding-size bound `W.encode.length ≤ 5 + (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) * c.verts.toFinset.card`
  have hW_enc_le : W.encode.length ≤
      5 + (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) * c.verts.toFinset.card := by
    have hcard_eq : origV.length = c.verts.toFinset.card := by
      rw [← horig_eq, List.toFinset_card_of_nodup hvm.2.1]
    have ht_le : c.ports.length ≤ c.verts.toFinset.card := by
      rw [← List.toFinset_card_of_nodup (hR.cell_ports_nodup hc)]
      exact Finset.card_le_card fun v hv =>
        List.mem_toFinset.mpr (hR.cell_ports_subset_verts hc (List.mem_toFinset.mp hv))
    have hverts_le : W.verts.length ≤ c.verts.toFinset.card := by
      simp only [W, liftedVortex, List.length_map]; wr_omega
    have hbags_sum : (W.bags.map List.length).sum ≤ (2 * σ + 1) * c.ports.length := by
      have hall : ∀ b ∈ W.bags, b.length ≤ 2 * σ + 1 := by
        intro b hb
        rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
        have hi' : i < c.ports.length := hW_bags_len ▸ hi
        have hget : W.bags[i]'hi = (Ds_loc.getD i []).map f := by
          rw [← List.getD_eq_getElem _ _ hi]; exact hW_bags_getD ⟨i, hi'⟩
        rw [hget, List.length_map]; exact (hlist ⟨i, hslen.symm ▸ hi'⟩).2.2
      have hsum : ∀ bs : List (List ℕ), (∀ b ∈ bs, b.length ≤ 2 * σ + 1) →
          (bs.map List.length).sum ≤ (2 * σ + 1) * bs.length := by
        intro bs hbs
        induction bs with
        | nil => simp
        | cons b ts ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
          have h1 := hbs b (List.mem_cons_self ..)
          have h2 := ih fun x hx => hbs x (List.mem_cons_of_mem b hx)
          wr_omega
      simpa [hW_bags_len] using hsum W.bags hall
    have hedges_le : W.edges.length ≤ (2 * σ + 1) ^ 2 * c.ports.length := by
      have hall : ∀ b ∈ W.bags, (cliquePairs b).length ≤ (2 * σ + 1) ^ 2 := by
        intro b hb
        rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
        have hi' : i < c.ports.length := hW_bags_len ▸ hi
        have hget : W.bags[i]'hi = (Ds_loc.getD i []).map f := by
          rw [← List.getD_eq_getElem _ _ hi]; exact hW_bags_getD ⟨i, hi'⟩
        have hbl : (W.bags[i]'hi).length ≤ 2 * σ + 1 := by
          rw [hget, List.length_map]; exact (hlist ⟨i, hslen.symm ▸ hi'⟩).2.2
        calc (cliquePairs (W.bags[i]'hi)).length ≤ (W.bags[i]'hi).length * (W.bags[i]'hi).length :=
              length_cliquePairs_le _
          _ ≤ (2 * σ + 1) * (2 * σ + 1) := Nat.mul_le_mul hbl hbl
          _ = (2 * σ + 1) ^ 2 := (sq _).symm
      have hsum : ∀ bs : List (List ℕ), (∀ b ∈ bs, (cliquePairs b).length ≤ (2 * σ + 1) ^ 2) →
          (bs.flatMap cliquePairs).length ≤ (2 * σ + 1) ^ 2 * bs.length := by
        intro bs hbs
        induction bs with
        | nil => simp
        | cons b ts ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
          have h1 := hbs b (List.mem_cons_self ..)
          have h2 := ih fun x hx => hbs x (List.mem_cons_of_mem b hx)
          wr_omega
      change (W.bags.flatMap cliquePairs).length ≤ (2 * σ + 1) ^ 2 * c.ports.length
      rw [← hW_bags_len]; exact hsum W.bags hall
    rw [vortex_encode_length W]
    have h1 : W.sites.length = c.ports.length := rfl
    have h2 : W.bags.length = c.ports.length := hW_bags_len
    have h3 : (2 * (2 * σ + 1) ^ 2 + 2 * σ + 3) * c.ports.length ≤
        (2 * (2 * σ + 1) ^ 2 + 2 * σ + 3) * c.verts.toFinset.card :=
      Nat.mul_le_mul_left _ ht_le
    have h4 : 2 * W.edges.length ≤ 2 * (2 * σ + 1) ^ 2 * c.ports.length := by
      have := Nat.mul_le_mul_left 2 hedges_le; wr_linarith
    have h5 : (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) * c.verts.toFinset.card =
        (2 * (2 * σ + 1) ^ 2 + 2 * σ + 3) * c.verts.toFinset.card + c.verts.toFinset.card := by ring
    have h6 : (2 * (2 * σ + 1) ^ 2 + 2 * σ + 3) * c.ports.length =
        2 * (2 * σ + 1) ^ 2 * c.ports.length + (2 * σ + 1) * c.ports.length + 2 * c.ports.length := by ring
    wr_omega
  exact ⟨rfl, rfl, hW_verts_nd, hW_verts_sub, hW_pd, hW_bags_card, hW_enc_le,
    B, hB_len, hB_sub, hB_sites, hB_vcov, hB_ecov, hB_int, hB_adh,
    hW_verts_fin, hW_bags_fin, hW_edges_joins⟩

/-! ## 5. Master mathematical bridge for Lemma 6.1 -/

open scoped Classical in
/-- Full mathematical correctness theorem for the Word-RAM algorithm of Lemma 6.1:
combining `OrdCellsMapResult R M'` (from `ordCellsBuildMap`) with `VortexResult` on each vortex
cell of `R` (from `orderedBagsMain` + `liftedVortex`) yields all guarantees of Lemma 6.1 needed by
Lemma 7.1 and Lemma 5.1. -/
theorem lemma61Algo_correct {J : Graph} (hJ : J.IsValid) {A : Finset ℕ} (hA : A ⊆ Finset.range J.n)
    {R : SurfaceRendition} (hR : R.IsRenditionOff J A) {σ : ℕ}
    (hA_card : A.card ≤ σ) (hbreadth : R.breadth ≤ σ) (hdisj : R.DisjointVortexDisks)
    {M' : BaseMap} (hM' : OrdCellsMapResult R M')
    {vortices : List Vortex} (hlen_v : vortices.length = R.vortices.length)
    (hvort : ∀ i : Fin R.vortices.length, VortexResult J R.vortices[i] σ (vortices[i.1]'(by wr_omega))) :
    let K₀ : Finset ℕ := A ∪ (Finset.range J.n).filter (fun v => R.map.IsNode v) ∪
      (vortices.flatMap Vortex.verts).toFinset
    let E₀ : AlmostEmbedding := ⟨[], M', vortices⟩
    let L : SimpleGraph ℕ :=
      { Adj := fun u v => u ≠ v ∧ (M'.BaseAdj u v ∨ ∃ W ∈ vortices, ∃ e ∈ W.edges, Joins e u v)
        symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.imp (fun ha => ha.symm hM'.choose_spec.2.1)
          fun ⟨W, hW, e, he, hJ'⟩ => ⟨W, hW, e, he, Or.symm hJ'⟩⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
    A ⊆ K₀ ∧
    K₀ ⊆ Finset.range J.n ∧
    (∀ v, R.map.IsNode v → v ∈ K₀) ∧
    (∀ (w : ℕ) (hw : w < J.n ∧ w ∉ K₀), (J.compOffNbr K₀ w hw).card ≤ 3 * σ + 3) ∧
    deleteSet (J.torso K₀) A ≤ L ∧
    E₀.IsAlmostEmbedding L (K₀ \ A) ∧
    E₀.apex = [] ∧
    E₀.map.eulerChar = R.map.eulerChar ∧
    (E₀.map.IsOrientable ↔ R.map.IsOrientable) ∧
    E₀.vortices.length ≤ σ ∧
    (∀ W ∈ E₀.vortices, ∀ b ∈ W.bags, b.toFinset.card ≤ 2 * σ + 1) := by
  classical
  rcases hM' with ⟨hF_le, _, hM'_valid, hM'_chi, hM'_or, hM'_node, hM'_adj, hM'_unt⟩
  have hV_sub : Finset.range J.n \ A ⊆ Finset.range J.n := Finset.sdiff_subset
  -- Extract the `B` path decomposition witness for each vortex `i : Fin R.vortices.length`.
  have hB_ex : ∀ i : Fin R.vortices.length, ∃ B : List (Finset ℕ),
      let c := R.vortices[i]
      let W := vortices[i.1]'(by wr_omega)
      B.length = c.ports.length ∧
      (∀ k : Fin B.length, B[k] ⊆ c.verts.toFinset) ∧
      (∀ k : Fin c.ports.length, c.ports[k] ∈ B.getD k.1 ∅) ∧
      (∀ v ∈ c.verts, ∃ k : Fin B.length, v ∈ B[k]) ∧
      (∀ j ∈ c.edges, ∃ k : Fin B.length,
        (J.edges.getD j (0, 0)).1 ∈ B[k] ∧ (J.edges.getD j (0, 0)).2 ∈ B[k]) ∧
      (∀ v, ∀ k₁ k₂ k₃ : Fin B.length, k₁ ≤ k₂ → k₂ ≤ k₃ → v ∈ B[k₁] → v ∈ B[k₃] → v ∈ B[k₂]) ∧
      PathAdhesionAtMost B σ ∧
      W.verts.toFinset = retainedSet c.ports B ∧
      (∀ k : Fin c.ports.length, (W.bags.getD k.1 []).toFinset = retainedBag c.ports B k.1) ∧
      ∀ u v, (∃ e ∈ W.edges, Joins e u v) ↔
        u ≠ v ∧ ∃ k : Fin c.ports.length, u ∈ retainedBag c.ports B k.1 ∧ v ∈ retainedBag c.ports B k.1 :=
    fun i => (hvort i).2.2.2.2.2.2.2
  choose B hB_len hB_sub hB_sites hB_vcov hB_ecov hB_int hB_adh hW_D hW_Di hW_edges using hB_ex
  let K₀ : Finset ℕ := A ∪ (Finset.range J.n).filter (fun v => R.map.IsNode v) ∪
    (vortices.flatMap Vortex.verts).toFinset
  let E₀ : AlmostEmbedding := ⟨[], M', vortices⟩
  let L : SimpleGraph ℕ :=
    { Adj := fun u v => u ≠ v ∧ (M'.BaseAdj u v ∨ ∃ W ∈ vortices, ∃ e ∈ W.edges, Joins e u v)
      symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.imp (fun ha => ha.symm hM'_valid)
        fun ⟨W, hW, e, he, hJ'⟩ => ⟨W, hW, e, he, Or.symm hJ'⟩⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  -- Helper: membership in `(vortices.flatMap Vortex.verts).toFinset`
  have hmem_vverts : ∀ v, v ∈ (vortices.flatMap Vortex.verts).toFinset ↔
      ∃ i : Fin R.vortices.length, v ∈ retainedSet R.vortices[i].ports (B i) := by
    intro v
    simp only [List.mem_toFinset, List.mem_flatMap]
    constructor
    · rintro ⟨W, hW, hvW⟩
      rcases List.mem_iff_getElem.mp hW with ⟨idx, hidx, rfl⟩
      have hi : idx < R.vortices.length := hlen_v ▸ hidx
      exact ⟨⟨idx, hi⟩, hW_D ⟨idx, hi⟩ ▸ List.mem_toFinset.mpr hvW⟩
    · rintro ⟨i, hv⟩
      exact ⟨vortices[i.1]'(by wr_omega), List.getElem_mem _,
        List.mem_toFinset.mp ((hW_D i).symm ▸ hv)⟩
  have hD_sub_verts : ∀ i : Fin R.vortices.length,
      retainedSet R.vortices[i].ports (B i) ⊆ R.vortices[i].verts.toFinset :=
    fun i => (hW_D i) ▸ (hvort i).2.2.2.1
  have hD_sub_V : ∀ i : Fin R.vortices.length,
      ∀ v ∈ retainedSet R.vortices[i].ports (B i), v ∈ Finset.range J.n \ A :=
    fun i v hv => hR.cell_verts_subset (SurfaceRendition.mem_vortices_iff.mp (List.getElem_mem i.2)).1
      (List.mem_toFinset.mp (hD_sub_verts i hv))
  have hA_sub_K₀ : A ⊆ K₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have hK₀_sub : K₀ ⊆ Finset.range J.n := by
    intro v hv
    simp only [K₀, Finset.mem_union, Finset.mem_filter, hmem_vverts] at hv
    rcases hv with (hvA | ⟨hvR, _⟩) | ⟨i, hvD⟩
    · exact hA hvA
    · exact hvR
    · exact hV_sub (hD_sub_V i v hvD)
  have hnode_mem_K₀ : ∀ v, R.map.IsNode v → v ∈ K₀ := fun v hv =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hV_sub (hR.node_mem hv), hv⟩))
  have hK₀_sdiff_A : ∀ v, v ∈ K₀ \ A ↔
      R.map.IsNode v ∨ ∃ i : Fin R.vortices.length, v ∈ retainedSet R.vortices[i].ports (B i) := by
    intro v
    simp only [K₀, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, hmem_vverts]
    constructor
    · rintro ⟨(hvA | ⟨_, hvn⟩) | ⟨i, hvD⟩, hvnotA⟩
      · exact (hvnotA hvA).elim
      · exact Or.inl hvn
      · exact Or.inr ⟨i, hvD⟩
    · rintro (hvn | ⟨i, hvD⟩)
      · have hvV := hR.node_mem hvn
        exact ⟨Or.inl (Or.inr ⟨hV_sub hvV, hvn⟩), (Finset.mem_sdiff.mp hvV).2⟩
      · have hvV := hD_sub_V i v hvD
        exact ⟨Or.inr ⟨i, hvD⟩, (Finset.mem_sdiff.mp hvV).2⟩
  -- Key separation facts between cells and `K₀`
  have hord_inter_K₀ : ∀ c ∈ R.ordinaryCells, ∀ v ∈ c.verts, v ∈ K₀ \ A → v ∈ c.ports := by
    intro c hc v hv hK
    rcases SurfaceRendition.mem_ordinaryCells_iff.mp hc with ⟨hc_mem, hc_ord⟩
    rcases (hK₀_sdiff_A v).mp hK with hvn | ⟨i, hvD⟩
    · exact hR.node_in_cell_is_port hc_mem hv hvn
    · have hi_mem := SurfaceRendition.mem_vortices_iff.mp (List.getElem_mem i.2)
      have hne : c ≠ R.vortices[i] := fun heq =>
        (Cell.isVortex_iff_not_isOrdinary _).mp hi_mem.2 (heq ▸ hc_ord)
      exact hR.node_in_cell_is_port hc_mem hv
        (hR.shared_vert_is_node_of_ne hc_mem hi_mem.1 hne hv (List.mem_toFinset.mp (hD_sub_verts i hvD)))
  have hvort_inter_K₀ : ∀ i : Fin R.vortices.length, ∀ v ∈ R.vortices[i].verts,
      v ∈ K₀ \ A → v ∈ retainedSet R.vortices[i].ports (B i) := by
    intro i v hv hK
    have hi_mem := SurfaceRendition.mem_vortices_iff.mp (List.getElem_mem i.2)
    rcases (hK₀_sdiff_A v).mp hK with hvn | ⟨j, hvD⟩
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (hR.node_in_cell_is_port hi_mem.1 hv hvn))
    · by_cases hij : j = i
      · exact hij ▸ hvD
      · exfalso
        exact hdisj.vortices_verts_disjoint hR hij (List.mem_toFinset.mp (hD_sub_verts j hvD)) hv
  -- Helper lemmas for `B i` (`retainedBag_eq_inter`, `privateBag_unique_occ`)
  have hmem_adj_of_other : ∀ (i : Fin R.vortices.length) {v : ℕ} {k₁ k₂ : Fin (B i).length},
      v ∈ (B i)[k₁] → v ∈ (B i)[k₂] → k₂.1 ≠ k₁.1 →
      v ∈ leftAdhesion (B i) k₁.1 ∪ rightAdhesion (B i) k₁.1 := by
    intro i v k₁ k₂ h1 h2 hne
    rw [Finset.mem_union]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left; unfold leftAdhesion
      have hk1 : k₁.1 ≠ 0 := by wr_omega
      simp only [hk1, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ k₁.2, Finset.mem_inter]
      exact ⟨hB_int i v k₂ ⟨k₁.1 - 1, by wr_omega⟩ k₁ (by change k₂.1 ≤ k₁.1 - 1; wr_omega)
        (by change k₁.1 - 1 ≤ k₁.1; wr_omega) h2 h1, h1⟩
    · right; unfold rightAdhesion
      have hk1 : k₁.1 + 1 < (B i).length := by wr_omega
      rw [List.getD_eq_getElem _ _ k₁.2, List.getD_eq_getElem _ _ hk1, Finset.mem_inter]
      exact ⟨h1, hB_int i v k₁ ⟨k₁.1 + 1, hk1⟩ k₂ (by change k₁.1 ≤ k₁.1 + 1; wr_omega)
        (by change k₁.1 + 1 ≤ k₂.1; wr_omega) h1 h2⟩
  have hDi_inter : ∀ (i : Fin R.vortices.length) (k : Fin R.vortices[i].ports.length),
      retainedBag R.vortices[i].ports (B i) k.1 =
        retainedSet R.vortices[i].ports (B i) ∩ (B i).getD k.1 ∅ := by
    intro i k
    have hkB : k.1 < (B i).length := (hB_len i).symm ▸ k.2
    ext v
    simp only [retainedBag, retainedSet, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ((rfl | hvL) | hvR)
      · rw [List.getD_eq_getElem _ _ k.2]
        exact ⟨Or.inl (List.getElem_mem k.2), hB_sites i k⟩
      · unfold leftAdhesion at hvL
        by_cases hk0 : k.1 = 0
        · simp [hk0] at hvL
        · simp only [hk0, ↓reduceIte, Finset.mem_inter] at hvL
          exact ⟨Or.inr ⟨k.1 - 1, by wr_omega, by rwa [Nat.sub_add_cancel (by wr_omega)]⟩, hvL.2⟩
      · unfold rightAdhesion at hvR
        rw [Finset.mem_inter] at hvR
        have hk1 : k.1 + 1 < (B i).length := by
          by_contra hge; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hvR
          exact Finset.notMem_empty v hvR.2
        exact ⟨Or.inr ⟨k.1, by wr_omega, hvR⟩, hvR.1⟩
    · rintro ⟨hvD, hvBk⟩
      by_cases hvy : v = R.vortices[i].ports.getD k.1 0
      · exact Or.inl (Or.inl hvy)
      · have hvBk' : v ∈ (B i)[(⟨k.1, hkB⟩ : Fin (B i).length)] := by
          rwa [List.getD_eq_getElem _ _ hkB] at hvBk
        have hother : ∃ j : Fin (B i).length, v ∈ (B i)[j] ∧ j.1 ≠ k.1 := by
          rcases hvD with hvΩ | ⟨m, hm, hvm⟩
          · rcases List.mem_iff_getElem.mp hvΩ with ⟨j, hj, rfl⟩
            have hne : j ≠ k.1 := fun heq => hvy (by rw [List.getD_eq_getElem _ _ k.2]; simp [heq])
            have hvBj := hB_sites i ⟨j, hj⟩
            have hjB : j < (B i).length := (hB_len i).symm ▸ hj
            rw [List.getD_eq_getElem _ _ hjB] at hvBj
            exact ⟨⟨j, hjB⟩, hvBj, hne⟩
          · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hvm
            by_cases hmk : m = k.1
            · exact ⟨⟨m + 1, by wr_omega⟩, hvm.2, by dsimp; wr_omega⟩
            · exact ⟨⟨m, by wr_omega⟩, hvm.1, hmk⟩
        rcases hother with ⟨j, hvBj, hne⟩
        rcases Finset.mem_union.mp (hmem_adj_of_other i hvBk' hvBj hne) with hL | hR
        · exact Or.inl (Or.inr hL)
        · exact Or.inr hR
  have hPi_uniq : ∀ (i : Fin R.vortices.length) {k : Fin (B i).length} {v : ℕ},
      v ∈ privateBag R.vortices[i].ports (B i) k.1 →
      ∀ j : Fin (B i).length, v ∈ (B i)[j] → j.1 = k.1 := by
    intro i k v hv j hj
    by_contra hne
    rcases Finset.mem_sdiff.mp hv with ⟨hvBk, hvnotD⟩
    rw [List.getD_eq_getElem _ _ k.2] at hvBk
    apply hvnotD
    unfold retainedBag
    rcases Finset.mem_union.mp (hmem_adj_of_other i hvBk hj hne) with hL | hR
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hL)
    · exact Finset.mem_union_right _ hR
  have hedge_cell : ∀ u v, u ∉ A → v ∉ A → J.adj.Adj u v →
      ∃ c ∈ R.cells, ∃ j ∈ c.edges, ∃ hjm : j < J.m, Joins (J.edge ⟨j, hjm⟩) u v := by
    intro u v huA hvA hadj
    rcases hadj with ⟨_, e, he, hJuv⟩
    rcases List.mem_iff_getElem.mp he with ⟨j, hjm, rfl⟩
    have hends := hJ (J.edge ⟨j, hjm⟩) (List.getElem_mem hjm)
    have he1A : (J.edge ⟨j, hjm⟩).1 ∉ A := by
      rcases hJuv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1 ▸ huA; exact h1 ▸ hvA]
    have he2A : (J.edge ⟨j, hjm⟩).2 ∉ A := by
      rcases hJuv with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2 ▸ hvA; exact h2 ▸ huA]
    obtain ⟨idx, hje, _⟩ := hR.edge_unique_cell ⟨j, hjm⟩
      (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hends.1, he1A⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hends.2, he2A⟩)
    exact ⟨R.cells[idx], List.getElem_mem idx.2, j, hje, hjm, hJuv⟩
  -- Component neighbour bound `≤ 3σ + 3` and clique adjacency in `L`
  have hcomp_bound_and_clique : ∀ (w : ℕ) (hw : w < J.n ∧ w ∉ K₀),
      (J.compOffNbr K₀ w hw).card ≤ 3 * σ + 3 ∧
      ∀ a ∈ J.compOffNbr K₀ w hw, ∀ b ∈ J.compOffNbr K₀ w hw,
        a ≠ b → a ∉ A → b ∉ A → L.Adj a b := by
    intro w hw
    have hwA : w ∉ A := fun h => hw.2 (hA_sub_K₀ h)
    have hwnode : ¬ R.map.IsNode w := fun h => hw.2 (hnode_mem_K₀ w h)
    have hwV : w ∈ Finset.range J.n \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hw.1, hwA⟩
    obtain ⟨c, hc_mem, hwc⟩ : ∃ c ∈ R.cells, w ∈ c.verts :=
      (hR.vert_covered hwV).resolve_left hwnode
    by_cases hcord : c.IsOrdinary
    · have hc_ord : c ∈ R.ordinaryCells := SurfaceRendition.mem_ordinaryCells_iff.mpr ⟨hc_mem, hcord⟩
      have hwalk_sub : ∀ {b d : {v : ℕ // v < J.n ∧ v ∉ K₀}},
          (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ K₀}).Walk b d → b.1 ∈ c.verts → d.1 ∈ c.verts := by
        intro b d p
        induction p with
        | nil => exact id
        | @cons b d _ hbd _ ih =>
          intro hbc; apply ih
          obtain ⟨c', hc'_mem, j, hj, _, hJbd⟩ := hedge_cell b.1 d.1
            (fun h => b.2.2 (hA_sub_K₀ h)) (fun h => d.2.2 (hA_sub_K₀ h)) hbd
          obtain ⟨_, h1, h2⟩ := hR.cell_edge_ends hc'_mem hj
          have hbd_c' : b.1 ∈ c'.verts ∧ d.1 ∈ c'.verts := by
            rcases hJbd with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
            · exact ⟨e2 ▸ h2, e1 ▸ h1⟩
          have hc'eq : c' = c := by
            by_contra hne
            exact b.2.2 (hnode_mem_K₀ b.1 (hR.shared_vert_is_node_of_ne hc'_mem hc_mem hne hbd_c'.1 hbc))
          exact hc'eq ▸ hbd_c'.2
      have hcomp_sub : ∀ x ∈ J.compOff K₀ w hw, x ∈ c.verts := fun x hx => by
        obtain ⟨_, ⟨p⟩⟩ := Graph.mem_compOff_iff.mp hx; exact hwalk_sub p hwc
      have hnbr_sub : J.compOffNbr K₀ w hw ⊆ A ∪ c.ports.toFinset := by
        intro u hu
        obtain ⟨huK, x, hxC, hxu⟩ := Graph.mem_compOffNbr_iff.mp hu
        by_cases huA : u ∈ A
        · exact Finset.mem_union_left _ huA
        · refine Finset.mem_union_right _ (List.mem_toFinset.mpr ?_)
          have hx_off := Graph.compOff_mem_lt_and_notMem hxC
          obtain ⟨c', hc'_mem, j, hj, _, hJxu⟩ := hedge_cell x u
            (fun h => hx_off.2 (hA_sub_K₀ h)) huA hxu
          obtain ⟨_, h1, h2⟩ := hR.cell_edge_ends hc'_mem hj
          have hxu_c' : x ∈ c'.verts ∧ u ∈ c'.verts := by
            rcases hJxu with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
            · exact ⟨e2 ▸ h2, e1 ▸ h1⟩
          have hc'eq : c' = c := by
            by_contra hne
            exact hx_off.2 (hnode_mem_K₀ x (hR.shared_vert_is_node_of_ne hc'_mem hc_mem hne hxu_c'.1 (hcomp_sub x hxC)))
          exact hord_inter_K₀ c hc_ord u (hc'eq ▸ hxu_c'.2) (Finset.mem_sdiff.mpr ⟨huK, huA⟩)
      refine ⟨?_, ?_⟩
      · have h1 := Finset.card_le_card hnbr_sub
        have h2 := Finset.card_union_le A c.ports.toFinset
        have h3 := List.toFinset_card_le c.ports
        unfold Cell.IsOrdinary at hcord; wr_omega
      · intro a ha b hb hne haA hbA
        have haP : a ∈ c.ports := List.mem_toFinset.mp ((Finset.mem_union.mp (hnbr_sub ha)).resolve_left haA)
        have hbP : b ∈ c.ports := List.mem_toFinset.mp ((Finset.mem_union.mp (hnbr_sub hb)).resolve_left hbA)
        exact ⟨hne, Or.inl ((hM'_adj a b).mpr ⟨c, hc_ord, hne, haP, hbP⟩)⟩
    · have hc_vo : c.IsVortex := (Cell.isVortex_iff_not_isOrdinary c).mpr hcord
      have hc_vmem : c ∈ R.vortices := SurfaceRendition.mem_vortices_iff.mpr ⟨hc_mem, hc_vo⟩
      rcases List.mem_iff_getElem.mp hc_vmem with ⟨idx, hidx, rfl⟩
      let vi : Fin R.vortices.length := ⟨idx, hidx⟩
      have hw_notD : w ∉ retainedSet R.vortices[vi].ports (B vi) := fun h =>
        hw.2 (Finset.mem_union_right _ ((hmem_vverts w).mpr ⟨vi, h⟩))
      obtain ⟨kB, hwkB⟩ := hB_vcov vi w hwc
      have hk_p : kB.1 < R.vortices[vi].ports.length := (hB_len vi) ▸ kB.2
      let k : Fin R.vortices[vi].ports.length := ⟨kB.1, hk_p⟩
      have hwk : w ∈ privateBag R.vortices[vi].ports (B vi) k.1 :=
        Finset.mem_sdiff.mpr ⟨by rwa [List.getD_eq_getElem _ _ kB.2], fun h =>
          hw_notD (Finset.mem_inter.mp (hDi_inter vi k ▸ h)).1⟩
      have hmem_bag_edge : ∀ {x u : ℕ}, x ∈ privateBag R.vortices[vi].ports (B vi) k.1 →
          ∀ {j : ℕ}, j ∈ R.vortices[vi].edges → ∀ hjm : j < J.m,
          Joins (J.edge ⟨j, hjm⟩) x u → u ∈ (B vi).getD k.1 ∅ := by
        intro x u hxP j hj hjm hJxu
        obtain ⟨m, h1, h2⟩ := hB_ecov vi j hj
        rw [List.getD_eq_getElem _ _ hjm] at h1 h2
        have hxu : x ∈ (B vi)[m] ∧ u ∈ (B vi)[m] := by
          rcases hJxu with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
          · exact ⟨e2 ▸ h2, e1 ▸ h1⟩
        have hmk : m.1 = k.1 := hPi_uniq vi (k := kB) hxP m hxu.1
        rw [List.getD_eq_getElem _ _ kB.2]
        simpa only [Fin.getElem_fin, hmk] using hxu.2
      have hwalk_sub : ∀ {b d : {v : ℕ // v < J.n ∧ v ∉ K₀}},
          (J.adj.induce {v : ℕ | v < J.n ∧ v ∉ K₀}).Walk b d →
          b.1 ∈ privateBag R.vortices[vi].ports (B vi) k.1 →
          d.1 ∈ privateBag R.vortices[vi].ports (B vi) k.1 := by
        intro b d p
        induction p with
        | nil => exact id
        | @cons b d _ hbd _ ih =>
          intro hbP; apply ih
          obtain ⟨c', hc'_mem, j, hj, hjm, hJbd⟩ := hedge_cell b.1 d.1
            (fun h => b.2.2 (hA_sub_K₀ h)) (fun h => d.2.2 (hA_sub_K₀ h)) hbd
          obtain ⟨_, h1, h2⟩ := hR.cell_edge_ends hc'_mem hj
          have hbd_c' : b.1 ∈ c'.verts ∧ d.1 ∈ c'.verts := by
            rcases hJbd with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
            · exact ⟨e2 ▸ h2, e1 ▸ h1⟩
          have hb_in_vi : b.1 ∈ R.vortices[vi].verts := by
            have hbB := (Finset.mem_sdiff.mp hbP).1
            rw [List.getD_eq_getElem _ _ kB.2] at hbB
            exact List.mem_toFinset.mp (hB_sub vi kB hbB)
          have hc'eq : c' = R.vortices[vi] := by
            by_contra hne
            exact b.2.2 (hnode_mem_K₀ b.1 (hR.shared_vert_is_node_of_ne hc'_mem hc_mem hne hbd_c'.1 hb_in_vi))
          have hd_bag := hmem_bag_edge hbP (hc'eq ▸ hj) hjm hJbd
          refine Finset.mem_sdiff.mpr ⟨hd_bag, fun h => d.2.2 (Finset.mem_union_right _
            ((hmem_vverts d.1).mpr ⟨vi, (Finset.mem_inter.mp (hDi_inter vi k ▸ h)).1⟩))⟩
      have hcomp_sub : ∀ x ∈ J.compOff K₀ w hw, x ∈ privateBag R.vortices[vi].ports (B vi) k.1 :=
        fun x hx => by obtain ⟨_, ⟨p⟩⟩ := Graph.mem_compOff_iff.mp hx; exact hwalk_sub p hwk
      have hnbr_sub : J.compOffNbr K₀ w hw ⊆ A ∪ retainedBag R.vortices[vi].ports (B vi) k.1 := by
        intro u hu
        obtain ⟨huK, x, hxC, hxu⟩ := Graph.mem_compOffNbr_iff.mp hu
        by_cases huA : u ∈ A
        · exact Finset.mem_union_left _ huA
        · refine Finset.mem_union_right _ ?_
          have hx_off := Graph.compOff_mem_lt_and_notMem hxC
          have hxP := hcomp_sub x hxC
          obtain ⟨c', hc'_mem, j, hj, hjm, hJxu⟩ := hedge_cell x u
            (fun h => hx_off.2 (hA_sub_K₀ h)) huA hxu
          obtain ⟨_, h1, h2⟩ := hR.cell_edge_ends hc'_mem hj
          have hxu_c' : x ∈ c'.verts ∧ u ∈ c'.verts := by
            rcases hJxu with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
            · exact ⟨e2 ▸ h2, e1 ▸ h1⟩
          have hx_in_vi : x ∈ R.vortices[vi].verts := by
            have hxB := (Finset.mem_sdiff.mp hxP).1
            rw [List.getD_eq_getElem _ _ kB.2] at hxB
            exact List.mem_toFinset.mp (hB_sub vi kB hxB)
          have hc'eq : c' = R.vortices[vi] := by
            by_contra hne
            exact hx_off.2 (hnode_mem_K₀ x (hR.shared_vert_is_node_of_ne hc'_mem hc_mem hne hxu_c'.1 hx_in_vi))
          rw [hDi_inter vi k]
          exact Finset.mem_inter.mpr
            ⟨hvort_inter_K₀ vi u (hc'eq ▸ hxu_c'.2) (Finset.mem_sdiff.mpr ⟨huK, huA⟩),
             hmem_bag_edge hxP (hc'eq ▸ hj) hjm hJxu⟩
      refine ⟨?_, ?_⟩
      · have h1 := Finset.card_le_card hnbr_sub
        have h2 := Finset.card_union_le A (retainedBag R.vortices[vi].ports (B vi) k.1)
        have h3 := retainedBag_card_le (Ω := R.vortices[vi].ports) (hB_adh vi) k.1
        wr_omega
      · intro a ha b hb hne haA hbA
        have haD := (Finset.mem_union.mp (hnbr_sub ha)).resolve_left haA
        have hbD := (Finset.mem_union.mp (hnbr_sub hb)).resolve_left hbA
        exact ⟨hne, Or.inr ⟨vortices[vi.1]'(by wr_omega), List.getElem_mem _,
          (hW_edges vi a b).mpr ⟨hne, k, haD, hbD⟩⟩⟩
  -- `deleteSet (J.torso K₀) A ≤ L`
  have htorso_le : deleteSet (J.torso K₀) A ≤ L := by
    intro a b ⟨haA, hbA, hab_t⟩
    rw [Graph.torso_adj_iff] at hab_t
    rcases hab_t with ⟨hne, haK, hbK, hJ_or_comp⟩
    rcases hJ_or_comp with hJab | ⟨w, hw, haN, hbN⟩
    · obtain ⟨c, hc_mem, j, hj, hjm, hJab'⟩ := hedge_cell a b haA hbA hJab
      obtain ⟨_, h1, h2⟩ := hR.cell_edge_ends hc_mem hj
      have hab_c : a ∈ c.verts ∧ b ∈ c.verts := by
        rcases hJab' with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
        · exact ⟨e2 ▸ h2, e1 ▸ h1⟩
      by_cases hcord : c.IsOrdinary
      · have hc_ord : c ∈ R.ordinaryCells := SurfaceRendition.mem_ordinaryCells_iff.mpr ⟨hc_mem, hcord⟩
        exact ⟨hne, Or.inl ((hM'_adj a b).mpr ⟨c, hc_ord, hne,
          hord_inter_K₀ c hc_ord a hab_c.1 (Finset.mem_sdiff.mpr ⟨haK, haA⟩),
          hord_inter_K₀ c hc_ord b hab_c.2 (Finset.mem_sdiff.mpr ⟨hbK, hbA⟩)⟩)⟩
      · have hc_vo : c.IsVortex := (Cell.isVortex_iff_not_isOrdinary c).mpr hcord
        have hc_vmem : c ∈ R.vortices := SurfaceRendition.mem_vortices_iff.mpr ⟨hc_mem, hc_vo⟩
        rcases List.mem_iff_getElem.mp hc_vmem with ⟨idx, hidx, rfl⟩
        let vi : Fin R.vortices.length := ⟨idx, hidx⟩
        obtain ⟨k, hk1, hk2⟩ := hB_ecov vi j hj
        rw [List.getD_eq_getElem _ _ hjm] at hk1 hk2
        have hab_bag : a ∈ (B vi)[k] ∧ b ∈ (B vi)[k] := by
          rcases hJab' with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨e1 ▸ hk1, e2 ▸ hk2⟩
          · exact ⟨e2 ▸ hk2, e1 ▸ hk1⟩
        have hk_p : k.1 < R.vortices[vi].ports.length := (hB_len vi) ▸ k.2
        have haD : a ∈ retainedBag R.vortices[vi].ports (B vi) k.1 := by
          rw [hDi_inter vi ⟨k.1, hk_p⟩, Finset.mem_inter, List.getD_eq_getElem _ _ k.2]
          exact ⟨hvort_inter_K₀ vi a hab_c.1 (Finset.mem_sdiff.mpr ⟨haK, haA⟩), hab_bag.1⟩
        have hbD : b ∈ retainedBag R.vortices[vi].ports (B vi) k.1 := by
          rw [hDi_inter vi ⟨k.1, hk_p⟩, Finset.mem_inter, List.getD_eq_getElem _ _ k.2]
          exact ⟨hvort_inter_K₀ vi b hab_c.2 (Finset.mem_sdiff.mpr ⟨hbK, hbA⟩), hab_bag.2⟩
        exact ⟨hne, Or.inr ⟨vortices[vi.1]'(by wr_omega), List.getElem_mem _,
          (hW_edges vi a b).mpr ⟨hne, ⟨k.1, hk_p⟩, haD, hbD⟩⟩⟩
    · exact (hcomp_bound_and_clique w hw).2 a haN b hbN hne haA hbA
  -- Untouched vortex faces
  have hvort_untouched : ∀ i : Fin R.vortices.length, ∀ hfi : R.vortices[i].face < R.map.F,
      ∀ u : Fin R.map.F, R.map.SameFace ⟨R.vortices[i].face, hfi⟩ u →
        ∀ c ∈ R.ordinaryCells, ∀ hc : c.face < R.map.F, ¬ R.map.SameFace ⟨c.face, hc⟩ u := by
    intro i hfi u hsf c hc_ord hc_f hcu
    rcases SurfaceRendition.mem_ordinaryCells_iff.mp hc_ord with ⟨hc_mem, hcord⟩
    have hi_mem := SurfaceRendition.mem_vortices_iff.mp (List.getElem_mem i.2)
    have hne : c ≠ R.vortices[i] := fun heq =>
      (Cell.isVortex_iff_not_isOrdinary _).mp hi_mem.2 (heq ▸ hcord)
    exact hR.distinct_faces_of_ne hc_mem hi_mem.1 hne hc_f hfi (hcu.trans hsf.symm)
  -- Verify `E₀.IsAlmostEmbedding L (K₀ \ A)`
  have hAE : E₀.IsAlmostEmbedding L (K₀ \ A) := by
    refine ⟨hM'_valid, fun _ h => by simp [E₀] at h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      exact ⟨(hK₀_sdiff_A v).mpr (Or.inl ((hM'_node v).mp hv)), by simp [E₀]⟩
    · intro u v huv
      rcases huv with ⟨x, hr, hu, hv⟩
      have hne : u ≠ v := fun heq => (hM'_valid.2.2.1 x hr).2.2 (by rw [hu, hv, heq])
      exact ⟨hne, Or.inl ⟨x, hr, hu, hv⟩⟩
    · intro W hW
      rcases List.mem_iff_getElem.mp hW with ⟨idx, hidx, rfl⟩
      let i : Fin R.vortices.length := ⟨idx, hlen_v ▸ hidx⟩
      have hWi := hvort i
      refine ⟨fun v hv => ⟨(hK₀_sdiff_A v).mpr (Or.inr ⟨i, hW_D i ▸ List.mem_toFinset.mpr hv⟩),
        by simp [E₀]⟩, fun e he => ?_⟩
      obtain ⟨hne, k, h1, h2⟩ := (hW_edges i e.1 e.2).mp ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      refine ⟨List.mem_toFinset.mp ((hW_D i).symm ▸ (Finset.mem_inter.mp (hDi_inter i k ▸ h1)).1),
        List.mem_toFinset.mp ((hW_D i).symm ▸ (Finset.mem_inter.mp (hDi_inter i k ▸ h2)).1),
        hne, Or.inr ⟨vortices[idx]'hidx, List.getElem_mem hidx, e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
    · intro v hv _
      rcases (hK₀_sdiff_A v).mp hv with hvn | ⟨i, hvD⟩
      · exact Or.inl ((hM'_node v).mpr hvn)
      · exact Or.inr ⟨vortices[i.1]'(by wr_omega), List.getElem_mem _,
          List.mem_toFinset.mp ((hW_D i).symm ▸ hvD)⟩
    · intro u v huv _ _; exact huv.2
    · intro i j hij v hvi hvj
      have hi : i.1 < R.vortices.length := hlen_v ▸ i.2
      have hj : j.1 < R.vortices.length := hlen_v ▸ j.2
      have hij' : (⟨i.1, hi⟩ : Fin R.vortices.length) ≠ ⟨j.1, hj⟩ :=
        fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      have h1 : v ∈ (R.vortices[i.1]'hi).verts :=
        List.mem_toFinset.mp ((hvort ⟨i.1, hi⟩).2.2.2.1 (List.mem_toFinset.mpr hvi))
      have h2 : v ∈ (R.vortices[j.1]'hj).verts :=
        List.mem_toFinset.mp ((hvort ⟨j.1, hj⟩).2.2.2.1 (List.mem_toFinset.mpr hvj))
      exact hdisj.vortices_verts_disjoint hR hij' h1 h2
    · intro W hW
      rcases List.mem_iff_getElem.mp hW with ⟨idx, hidx, rfl⟩
      let i : Fin R.vortices.length := ⟨idx, hlen_v ▸ hidx⟩
      have hi_mem := (SurfaceRendition.mem_vortices_iff.mp (List.getElem_mem i.2)).1
      have hsites_eq : (vortices[idx]'hidx).sites = R.vortices[i].ports := (hvort i).1
      rw [hsites_eq]
      refine ⟨hR.cell_ports_nodup hi_mem, fun v => ?_⟩
      rw [hM'_node]
      conv_rhs => rw [← List.mem_toFinset, hW_D i]
      constructor
      · intro hp
        exact ⟨hR.port_isNode hi_mem hp, Finset.mem_union_left _ (List.mem_toFinset.mpr hp)⟩
      · rintro ⟨hvn, hvD⟩
        exact hR.node_in_cell_is_port hi_mem (List.mem_toFinset.mp (hD_sub_verts i hvD)) hvn
    · intro W hW
      rcases List.mem_iff_getElem.mp hW with ⟨idx, hidx, rfl⟩
      exact (hvort ⟨idx, hlen_v ▸ hidx⟩).2.2.2.2.1
    · intro W hW
      rcases List.mem_iff_getElem.mp hW with ⟨idx, hidx, rfl⟩
      let i : Fin R.vortices.length := ⟨idx, hlen_v ▸ hidx⟩
      have hi_mem := (SurfaceRendition.mem_vortices_iff.mp (List.getElem_mem i.2)).1
      obtain ⟨hfi, happ⟩ := hR.cell_appearsAround hi_mem
      have hs_eq : (vortices[idx]'hidx).sites = R.vortices[i].ports := (hvort i).1
      have hf_eq : (vortices[idx]'hidx).face = R.vortices[i].face := (hvort i).2.1
      rw [hs_eq, hf_eq]
      refine ⟨Nat.lt_of_lt_of_le hfi hF_le, ?_⟩
      exact (hM'_unt ⟨R.vortices[i].face, hfi⟩
        (hvort_untouched i hfi ⟨R.vortices[i].face, hfi⟩ (R.map.toMap.sameFace_refl _))).2.2.2.1
        R.vortices[i].ports happ
    · intro i j hij hiF hjF
      have hi : i.1 < R.vortices.length := hlen_v ▸ i.2
      have hj : j.1 < R.vortices.length := hlen_v ▸ j.2
      have hij' : (⟨i.1, hi⟩ : Fin R.vortices.length) ≠ ⟨j.1, hj⟩ :=
        fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      have hi_mem := (SurfaceRendition.mem_vortices_iff.mp (List.getElem_mem hi)).1
      have hj_mem := (SurfaceRendition.mem_vortices_iff.mp (List.getElem_mem hj)).1
      obtain ⟨hfi, _⟩ := hR.cell_appearsAround hi_mem
      obtain ⟨hfj, _⟩ := hR.cell_appearsAround hj_mem
      have hsf_iff := (hM'_unt ⟨R.vortices[i.1].face, hfi⟩
        (hvort_untouched ⟨i.1, hi⟩ hfi ⟨R.vortices[i.1].face, hfi⟩ (R.map.toMap.sameFace_refl _))).2.2.2.2
        ⟨R.vortices[j.1].face, hfj⟩
      intro hsf
      have hface_i : (⟨(vortices[i.1]'i.2).face, hiF⟩ : Fin M'.F) =
          ⟨R.vortices[i.1].face, Nat.lt_of_lt_of_le hfi hF_le⟩ :=
        Fin.ext (hvort ⟨i.1, hi⟩).2.1
      have hface_j : (⟨(vortices[j.1]'j.2).face, hjF⟩ : Fin M'.F) =
          ⟨R.vortices[j.1].face, Nat.lt_of_lt_of_le hfj hF_le⟩ :=
        Fin.ext (hvort ⟨j.1, hj⟩).2.1
      simp only [E₀, Fin.getElem_fin] at hsf
      rw [hface_i, hface_j] at hsf
      exact hR.vortices_faces_distinct hij' hfi hfj (hsf_iff.mp hsf)
  refine ⟨hA_sub_K₀, hK₀_sub, hnode_mem_K₀,
    fun w hw => (hcomp_bound_and_clique w hw).1,
    htorso_le, hAE, rfl, hM'_chi, hM'_or, hlen_v ▸ hbreadth, fun W hW b hb => ?_⟩
  rcases List.mem_iff_getElem.mp hW with ⟨idx, hidx, rfl⟩
  exact (hvort ⟨idx, hlen_v ▸ hidx⟩).2.2.2.2.2.1 b hb

/-! ## 6. Global space, encoding-size, and time summation bounds over disjoint vortices -/

/-- Sum of `c.verts.toFinset.card` over all vortex cells of `R` is at most `J.n` by
`DisjointVortexDisks`. -/
theorem sum_vortex_card_le {J : Graph} {A : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOff J A) (hdisj : R.DisjointVortexDisks) :
    (R.vortices.map fun c => c.verts.toFinset.card).sum ≤ J.n := by
  have hdisj_pw : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin R.vortices.length)) : Set (Fin R.vortices.length))
      (fun i => R.vortices[i].verts.toFinset) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    exact hdisj.vortices_verts_disjoint hR hij (List.mem_toFinset.mp hvi) (List.mem_toFinset.mp hvj)
  have hsub : (Finset.univ.biUnion fun i : Fin R.vortices.length => R.vortices[i].verts.toFinset) ⊆
      Finset.range J.n := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    have hi_mem := (SurfaceRendition.mem_vortices_iff.mp (List.getElem_mem i.2)).1
    exact Finset.sdiff_subset (hR.cell_verts_subset hi_mem (List.mem_toFinset.mp hvi))
  have hcard : ∑ i : Fin R.vortices.length, R.vortices[i].verts.toFinset.card ≤ J.n := by
    rw [← Finset.card_biUnion hdisj_pw]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hsum_eq : (R.vortices.map fun c => c.verts.toFinset.card).sum =
      ∑ i : Fin R.vortices.length, R.vortices[i].verts.toFinset.card := by
    have h1 : (R.vortices.map fun c => c.verts.toFinset.card) =
        List.ofFn fun i : Fin R.vortices.length => R.vortices[i].verts.toFinset.card := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp
    rw [h1, List.sum_ofFn]
  wr_omega

/-- Sum of `c.encode.length` over all cells of `R` is bounded by `R.encode.length`. -/
lemma sum_cells_encode_le (R : SurfaceRendition) :
    (R.cells.flatMap Cell.encode).length ≤ R.encode.length := by
  unfold SurfaceRendition.encode
  simp only [List.length_append, List.length_cons]
  wr_omega

/-- Upper bound on the total encoded length of `E₀.encode` produced by Lemma 6.1. -/
def lemma61E0Cap (σ n F0 cCnt : ℕ) : ℕ :=
  1 + (1 + 5 * (F0 + 12 * cCnt)) + 1 + 5 * cCnt + (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) * n

/-- Total heap space budget (in words) for the vortex-processing loop of Lemma 6.1 across all
cells of `R`. -/
def lemma61VortWorkSpace (σ n cCnt rEncLen : ℕ) : ℕ :=
  2 * rEncLen + 40 * ((σ + 2) * n + rEncLen) * (Nat.clog 2 n + 1) + 86 * n + 10 * cCnt

/-- Total heap space budget (in words) for `lemma61Main`:
`k0Mark` (`n`), `E₀.encode` (`e0Cap`), `vmap` (`n`), `stPtr` (`3`), `ordCellsMapSpace`, and
`lemma61VortWorkSpace`. -/
def lemma61Space (σ n F0 cCnt rEncLen : ℕ) : ℕ :=
  n + lemma61E0Cap σ n F0 cCnt + n + 3 +
    ordCellsMapSpace n F0 cCnt + lemma61VortWorkSpace σ n cCnt rEncLen

/-- Sum of `2 * c.encode.length + orderedBagsSpace σ nLoc mLoc t` across any sublist of vortex cells
is bounded by `lemma61VortWorkSpace`. -/
theorem sum_vortex_workSpace_le {J : Graph} {A : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOff J A) (hdisj : R.DisjointVortexDisks) (σ : ℕ) :
    (R.vortices.map fun c =>
      2 * c.encode.length + orderedBagsSpace σ c.verts.toFinset.card c.edges.length c.ports.length).sum ≤
      lemma61VortWorkSpace σ J.n R.cells.length R.encode.length := by
  -- Helper: bound each cell's `orderedBagsSpace` using `t ≤ nLoc ≤ J.n`.
  have hcell : ∀ c ∈ R.vortices,
      orderedBagsSpace σ c.verts.toFinset.card c.edges.length c.ports.length ≤
        40 * ((σ + 2) * c.verts.toFinset.card + c.edges.length) * (Nat.clog 2 J.n + 1) +
        86 * c.verts.toFinset.card + 10 := by
    intro c hc
    have hc_mem := (SurfaceRendition.mem_vortices_iff.mp hc).1
    wr_set nLoc := c.verts.toFinset.card
    wr_set mLoc := c.edges.length
    wr_set t := c.ports.length
    have ht_le : t ≤ nLoc := by
      dsimp only [t, nLoc]
      rw [← List.toFinset_card_of_nodup (hR.cell_ports_nodup hc_mem)]
      exact Finset.card_le_card fun v hv =>
        List.mem_toFinset.mpr (hR.cell_ports_subset_verts hc_mem (List.mem_toFinset.mp hv))
    have hn_le : nLoc ≤ J.n := by
      have hsub : c.verts.toFinset ⊆ Finset.range J.n := fun v hv =>
        Finset.sdiff_subset (hR.cell_verts_subset hc_mem (List.mem_toFinset.mp hv))
      exact (Finset.card_le_card hsub).trans (by simp)
    have hcl_le : Nat.clog 2 t + 1 ≤ Nat.clog 2 J.n + 1 :=
      Nat.add_le_add_right (Nat.clog_mono_right 2 (ht_le.trans hn_le)) 1
    have hw_le : nLoc + mLoc + (σ + 1) * (t - 1) ≤ (σ + 2) * nLoc + mLoc := by
      have h1 : (σ + 1) * (t - 1) ≤ (σ + 1) * nLoc := Nat.mul_le_mul_left _ (by wr_omega)
      have h2 : (σ + 2) * nLoc = (σ + 1) * nLoc + nLoc := by ring
      wr_omega
    have hmul : (nLoc + mLoc + (σ + 1) * (t - 1)) * (Nat.clog 2 t + 1) ≤
        ((σ + 2) * nLoc + mLoc) * (Nat.clog 2 J.n + 1) :=
      Nat.mul_le_mul hw_le hcl_le
    unfold orderedBagsSpace ordRecSpace ordPot
    have hmul40 : 40 * ((nLoc + mLoc + (σ + 1) * (t - 1)) * (Nat.clog 2 t + 1)) ≤
        40 * (((σ + 2) * nLoc + mLoc) * (Nat.clog 2 J.n + 1)) := Nat.mul_le_mul_left 40 hmul
    have hring : 40 * (((σ + 2) * nLoc + mLoc) * (Nat.clog 2 J.n + 1)) =
        40 * ((σ + 2) * nLoc + mLoc) * (Nat.clog 2 J.n + 1) := by ring
    wr_omega
  -- Sum over `R.vortices`:
  have hsum_step : ∀ (cs : List Cell),
      (∀ c ∈ cs, orderedBagsSpace σ c.verts.toFinset.card c.edges.length c.ports.length ≤
        40 * ((σ + 2) * c.verts.toFinset.card + c.edges.length) * (Nat.clog 2 J.n + 1) +
        86 * c.verts.toFinset.card + 10) →
      (cs.map fun c =>
        2 * c.encode.length + orderedBagsSpace σ c.verts.toFinset.card c.edges.length c.ports.length).sum ≤
        2 * (cs.map fun c => c.encode.length).sum +
        40 * ((σ + 2) * (cs.map fun c => c.verts.toFinset.card).sum +
          (cs.map fun c => c.edges.length).sum) * (Nat.clog 2 J.n + 1) +
        86 * (cs.map fun c => c.verts.toFinset.card).sum + 10 * cs.length := by
    intro cs hcs
    induction cs with
    | nil => simp
    | cons c ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hcs c (List.mem_cons_self ..)
      have h2 := ih fun x hx => hcs x (List.mem_cons_of_mem c hx)
      have hdist : 40 * ((σ + 2) * (c.verts.toFinset.card + (ts.map fun x => x.verts.toFinset.card).sum) +
            (c.edges.length + (ts.map fun x => x.edges.length).sum)) * (Nat.clog 2 J.n + 1) =
          40 * ((σ + 2) * c.verts.toFinset.card + c.edges.length) * (Nat.clog 2 J.n + 1) +
          40 * ((σ + 2) * (ts.map fun x => x.verts.toFinset.card).sum +
            (ts.map fun x => x.edges.length).sum) * (Nat.clog 2 J.n + 1) := by ring
      wr_omega
  have htot := hsum_step R.vortices hcell
  have hcard_le := sum_vortex_card_le hR hdisj
  have hlen_le : R.vortices.length ≤ R.cells.length := List.length_filter_le _ _
  have henc_le : (R.vortices.map fun c => c.encode.length).sum ≤ R.encode.length := by
    have hsub : (R.vortices.map fun c => c.encode.length).sum ≤ (R.cells.map fun c => c.encode.length).sum := by
      have haux : ∀ (l : List Cell) (p : Cell → Bool),
          ((l.filter p).map fun c => c.encode.length).sum ≤ (l.map fun c => c.encode.length).sum := by
        intro l p
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          cases p a <;> simp [List.map_cons, List.sum_cons] <;> wr_omega
      exact haux R.cells _
    have hflat : (R.cells.map fun c => c.encode.length).sum = (R.cells.flatMap Cell.encode).length := by
      rw [List.length_flatMap]
    exact hsub.trans (hflat ▸ sum_cells_encode_le R)
  have hedges_le : (R.vortices.map fun c => c.edges.length).sum ≤ R.encode.length := by
    have h1 : ∀ cs : List Cell, (cs.map fun c => c.edges.length).sum ≤ (cs.map fun c => c.encode.length).sum := by
      intro cs
      induction cs with
      | nil => simp
      | cons c ts ih =>
        simp only [List.map_cons, List.sum_cons]
        have hc_e : c.edges.length ≤ c.encode.length := by
          unfold Cell.encode encList; simp; wr_omega
        wr_omega
    exact (h1 R.vortices).trans henc_le
  have hmul_le : 40 * ((σ + 2) * (R.vortices.map fun c => c.verts.toFinset.card).sum +
        (R.vortices.map fun c => c.edges.length).sum) * (Nat.clog 2 J.n + 1) ≤
      40 * ((σ + 2) * J.n + R.encode.length) * (Nat.clog 2 J.n + 1) := by
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 ?_)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hcard_le) hedges_le
  unfold lemma61VortWorkSpace
  wr_omega

/-- Sum of `orderedBagsCostShape` across all vortex cells is
`O((σ + 1)^2 * (J.n + R.encode.length + 1) * (Nat.log 2 (J.n + 1) + 1))`. -/
theorem sum_vortex_ordCost_le {J : Graph} {A : Finset ℕ} {R : SurfaceRendition}
    (hR : R.IsRenditionOff J A) (hdisj : R.DisjointVortexDisks) (σ : ℕ) :
    (R.vortices.map fun c =>
      orderedBagsCostShape σ c.verts.toFinset.card c.edges.length c.ports.length).sum ≤
      (σ + 1) * ((σ + 2) * J.n + R.encode.length) * Nat.log 2 (J.n + 1) := by
  have hcell : ∀ c ∈ R.vortices,
      orderedBagsCostShape σ c.verts.toFinset.card c.edges.length c.ports.length ≤
        (σ + 1) * ((σ + 2) * c.verts.toFinset.card + c.edges.length) * Nat.log 2 (J.n + 1) := by
    intro c hc
    have hc_mem := (SurfaceRendition.mem_vortices_iff.mp hc).1
    wr_set nLoc := c.verts.toFinset.card
    wr_set mLoc := c.edges.length
    wr_set t := c.ports.length
    have ht_le : t ≤ nLoc := by
      dsimp only [t, nLoc]
      rw [← List.toFinset_card_of_nodup (hR.cell_ports_nodup hc_mem)]
      exact Finset.card_le_card fun v hv =>
        List.mem_toFinset.mpr (hR.cell_ports_subset_verts hc_mem (List.mem_toFinset.mp hv))
    have hn_le : nLoc ≤ J.n := by
      have hsub : c.verts.toFinset ⊆ Finset.range J.n := fun v hv =>
        Finset.sdiff_subset (hR.cell_verts_subset hc_mem (List.mem_toFinset.mp hv))
      exact (Finset.card_le_card hsub).trans (by simp)
    have hlog_le : Nat.log 2 (t + 1) ≤ Nat.log 2 (J.n + 1) := Nat.log_mono_right (by wr_omega)
    have hw_le : nLoc + mLoc + (σ + 1) * t ≤ (σ + 2) * nLoc + mLoc := by
      have h1 : (σ + 1) * t ≤ (σ + 1) * nLoc := Nat.mul_le_mul_left _ ht_le
      have h2 : (σ + 2) * nLoc = (σ + 1) * nLoc + nLoc := by ring
      wr_omega
    unfold orderedBagsCostShape
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hw_le) hlog_le
  have hsum_step : ∀ cs : List Cell,
      (∀ c ∈ cs, orderedBagsCostShape σ c.verts.toFinset.card c.edges.length c.ports.length ≤
        (σ + 1) * ((σ + 2) * c.verts.toFinset.card + c.edges.length) * Nat.log 2 (J.n + 1)) →
      (cs.map fun c => orderedBagsCostShape σ c.verts.toFinset.card c.edges.length c.ports.length).sum ≤
        (σ + 1) * ((σ + 2) * (cs.map fun c => c.verts.toFinset.card).sum +
          (cs.map fun c => c.edges.length).sum) * Nat.log 2 (J.n + 1) := by
    intro cs hcs
    induction cs with
    | nil => simp
    | cons c ts ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hcs c (List.mem_cons_self ..)
      have h2 := ih fun x hx => hcs x (List.mem_cons_of_mem c hx)
      have hdist : (σ + 1) * ((σ + 2) * (c.verts.toFinset.card + (ts.map fun x => x.verts.toFinset.card).sum) +
            (c.edges.length + (ts.map fun x => x.edges.length).sum)) * Nat.log 2 (J.n + 1) =
          (σ + 1) * ((σ + 2) * c.verts.toFinset.card + c.edges.length) * Nat.log 2 (J.n + 1) +
          (σ + 1) * ((σ + 2) * (ts.map fun x => x.verts.toFinset.card).sum +
            (ts.map fun x => x.edges.length).sum) * Nat.log 2 (J.n + 1) := by ring
      wr_omega
  have htot := hsum_step R.vortices hcell
  have hcard_le := sum_vortex_card_le hR hdisj
  have hedges_le : (R.vortices.map fun c => c.edges.length).sum ≤ R.encode.length := by
    have h1 : ∀ cs : List Cell, (cs.map fun c => c.edges.length).sum ≤ (cs.map fun c => c.encode.length).sum := by
      intro cs
      induction cs with
      | nil => simp
      | cons c ts ih =>
        simp only [List.map_cons, List.sum_cons]
        have hc_e : c.edges.length ≤ c.encode.length := by unfold Cell.encode encList; simp; wr_omega
        wr_omega
    have h2 : (R.vortices.map fun c => c.encode.length).sum ≤ (R.cells.map fun c => c.encode.length).sum := by
      have haux : ∀ (l : List Cell) (p : Cell → Bool),
          ((l.filter p).map fun c => c.encode.length).sum ≤ (l.map fun c => c.encode.length).sum := by
        intro l p
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          cases p a <;> simp [List.map_cons, List.sum_cons] <;> wr_omega
      exact haux R.cells _
    exact ((h1 R.vortices).trans h2).trans (by rw [← List.length_flatMap]; exact sum_cells_encode_le R)
  exact htot.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.mul_le_mul_left _ hcard_le) hedges_le)))

end MinorDecomp

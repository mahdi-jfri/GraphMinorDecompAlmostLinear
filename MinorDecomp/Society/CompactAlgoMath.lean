module

public import MinorDecomp.Drivers.AlmostLinear
public import MinorDecomp.Folio.Contract
public import MinorDecomp.Society.Compact
public import MinorDecomp.Wram.Components
public import MinorDecomp.Wram.ComponentsOff
public import WordRAM.Std.Adjacency
import MinorDecomp.Wram.FastArithHook

/-!
# Pure mathematics for the Lemma 8.4 word-RAM algorithm replacing components by bounded graphs

This file supplies the pure mathematical building blocks used by the word-RAM algorithm of
**Lemma 8.4** (`MinorDecomp/Society/CompactAlgoParts.lean` and
`MinorDecomp/Society/CompactAlgo.lean`):

1. **Almost-linear partition-sum closure (`sumBudget`, `sumBudget_almostLinear`):**
   If `T : ℕ × ℕ → ℕ → ℕ` is `AlmostLinear`, then the worst-case sum of `T (2 * (k - 1), 0)`
   over any partition of component piece sizes `ns` with `ns.length ≤ N` and `ns.sum ≤ k * N`
   is again `AlmostLinear` in `(k, N)`, proved via superadditivity `a^p + b^p ≤ (a + b)^p` for
   `a, b ≥ 0, p ≥ 1`.
2. **Simple-graph edge bound:** `IsSimple.m_le_sq` (`H.m ≤ H.n * H.n`).
3. **Bucketing component vertices and edges via `WordRAM.Std.adjOf`:**
   `vertPairs`, `edgePairs`, `pieceVerts`, `pieceEdgeIds`, proving:
   * `pieceVerts` and `pieceEdgeIds` partition the non-`R` vertices and non-`R`-incident edges
     across components `c < numC`;
   * the sum of component piece sizes is at most `k * G.size` (each of at most `G.n` components
     repeats at most `k - 1` terminals);
   * building `P_c` from `(N c, V c, E c)` gives `compPieceGraph G (N c) (V c)`.
4. **Protected private-neighbour list `X_c` and terminal-reachability trimming:**
   pure models `protScan`, `dedupAppend`, `portReachMarks`, proving the preconditions of
   `trimNoPortComps_spec` and `Wram.inducedGraph H₀ vis = trimNoPortComps H₀ s`.
5. **Assembled output graph `compactGraph` and `compactGraph_witness`:**
   builds the exact graph `J` written by the per-component loop and proves
   `Nonempty (CompactionWitness G Ω k (compactOrderBound m k) J)`.
-/

@[expose] public section

open WordRAM WordRAM.Std

namespace MinorDecomp

/-! ## Almost-linear partition-sum closure -/

/-- Superadditivity of `x ↦ x ^ p` on `[0, ∞)` for `p ≥ 1`. -/
theorem rpow_add_ge {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by wr_linarith
    have hb0 : b = 0 := by wr_linarith
    subst ha0; subst hb0
    have hp0 : p ≠ 0 := by wr_linarith
    simp [Real.zero_rpow hp0]
  · have hpos : 0 < a + b := lt_of_le_of_ne (by wr_linarith) (Ne.symm hab)
    have hpow_pos : 0 < (a + b) ^ p := Real.rpow_pos_of_pos hpos p
    have ha_le : a / (a + b) ≤ 1 := (div_le_one hpos).mpr (by wr_linarith)
    have hb_le : b / (a + b) ≤ 1 := (div_le_one hpos).mpr (by wr_linarith)
    have ha_nonneg : 0 ≤ a / (a + b) := div_nonneg ha hpos.le
    have hb_nonneg : 0 ≤ b / (a + b) := div_nonneg hb hpos.le
    have h1 : (a / (a + b)) ^ p ≤ a / (a + b) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ha_nonneg ha_le (by wr_linarith) hp
    have h2 : (b / (a + b)) ^ p ≤ b / (a + b) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hb_nonneg hb_le (by wr_linarith) hp
    have hsum : a ^ p / (a + b) ^ p + b ^ p / (a + b) ^ p ≤ 1 := by
      rw [← Real.div_rpow ha hpos.le, ← Real.div_rpow hb hpos.le]
      calc (a / (a + b)) ^ p + (b / (a + b)) ^ p
          ≤ a / (a + b) + b / (a + b) := add_le_add h1 h2
        _ = (a + b) / (a + b) := (add_div a b (a + b)).symm
        _ = 1 := div_self hab
    have hmul := mul_le_mul_of_nonneg_right hsum hpow_pos.le
    rw [add_mul, div_mul_cancel₀ _ hpow_pos.ne', div_mul_cancel₀ _ hpow_pos.ne', one_mul] at hmul
    exact hmul

/-- Superadditivity of `x ↦ x ^ p` over lists of non-negative reals for `p ≥ 1`. -/
theorem sum_rpow_le_rpow_sum {p : ℝ} (hp : 1 ≤ p) (xs : List ℝ) (hxs : ∀ x ∈ xs, 0 ≤ x) :
    (xs.map fun x => x ^ p).sum ≤ xs.sum ^ p := by
  induction xs with
  | nil =>
    have hp0 : p ≠ 0 := by wr_linarith
    simp [Real.zero_rpow hp0]
  | cons a tl ih =>
    have ha : 0 ≤ a := hxs a (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, 0 ≤ x := fun x hx => hxs x (List.mem_cons_of_mem a hx)
    have htl_sum : 0 ≤ tl.sum := List.sum_nonneg htl
    simp only [List.map_cons, List.sum_cons]
    calc a ^ p + (tl.map fun x => x ^ p).sum
        ≤ a ^ p + tl.sum ^ p := add_le_add le_rfl (ih htl)
      _ ≤ (a + tl.sum) ^ p := rpow_add_ge ha htl_sum hp

/-- Worst-case total cost of invoking `f` over a list of piece sizes `ns` with at most `N` pieces
and total piece size at most `k * N`. -/
noncomputable def sumBudget (f : ℕ → ℕ) (k N : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ ns : List ℕ, ns.length ≤ N ∧ ns.sum ≤ k * N ∧ m = (ns.map f).sum }

/-- Explicit upper bound on `((ns.map (T p)).sum : ℝ)` when `T` satisfies an almost-linear bound
at exponent `1 + 1 / (j + 1)`. -/
theorem sum_map_le_of_almostLinear_step {C_pj : ℕ} {f : ℕ → ℕ} {k N j : ℕ}
    (hf : ∀ s : ℕ, (f s : ℝ) ≤ (C_pj : ℝ) * ((s : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)))
    {ns : List ℕ} (hlen : ns.length ≤ N) (hsum : ns.sum ≤ k * N) :
    ((ns.map f).sum : ℝ) ≤
      ((C_pj * ((k + 2) * (k + 2)) : ℕ) : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) := by
  wr_set p : ℝ := 1 + 1 / ((j : ℝ) + 1)
  have hp1 : 1 ≤ p := by
    have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
    wr_linarith
  have hp2 : p ≤ 2 := by
    have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; wr_linarith [Nat.cast_nonneg (α := ℝ) j]
    wr_linarith
  have h1 : ((ns.map f).sum : ℝ) ≤ (C_pj : ℝ) * (ns.map fun (s : ℕ) => ((s : ℝ) + 2) ^ p).sum := by
    have haux : ∀ l : List ℕ, ((l.map f).sum : ℝ) ≤
        (C_pj : ℝ) * (l.map fun (s : ℕ) => ((s : ℝ) + 2) ^ p).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        rw [mul_add]
        exact add_le_add (hf a) ih
    exact haux ns
  have h2 : (ns.map fun (s : ℕ) => ((s : ℝ) + 2) ^ p).sum ≤
      ((ns.map fun (s : ℕ) => (s : ℝ) + 2).sum) ^ p := by
    have hmap : (ns.map fun (s : ℕ) => ((s : ℝ) + 2) ^ p) =
        (ns.map fun (s : ℕ) => (s : ℝ) + 2).map fun x => x ^ p := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact sum_rpow_le_rpow_sum hp1 _ (fun x hx => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      exact add_nonneg (Nat.cast_nonneg s) (by norm_num))
  have h3 : (ns.map fun (s : ℕ) => (s : ℝ) + 2).sum = (ns.sum : ℝ) + 2 * (ns.length : ℝ) := by
    have haux : ∀ l : List ℕ, (l.map fun (s : ℕ) => (s : ℝ) + 2).sum = (l.sum : ℝ) + 2 * (l.length : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        wr_linarith
    exact haux ns
  have h4 : (ns.sum : ℝ) + 2 * (ns.length : ℝ) ≤ ((k : ℝ) + 2) * ((N : ℝ) + 2) := by
    have hlen' : (ns.length : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hlen
    have hsum' : (ns.sum : ℝ) ≤ (k : ℝ) * (N : ℝ) := by exact_mod_cast hsum
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    wr_nlinarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by wr_linarith [Nat.cast_nonneg (α := ℝ) k]
  have hkp : ((k : ℝ) + 2) ^ p ≤ ((k : ℝ) + 2) * ((k : ℝ) + 2) := by
    calc ((k : ℝ) + 2) ^ p
        ≤ ((k : ℝ) + 2) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 hp2
      _ = ((k : ℝ) + 2) * ((k : ℝ) + 2) := by rw [Real.rpow_two, sq]
  have h5 : (((ns.map fun (s : ℕ) => (s : ℝ) + 2).sum) ^ p) ≤
      (((k : ℝ) + 2) * ((k : ℝ) + 2)) * ((N : ℝ) + 2) ^ p := by
    have hnonneg : 0 ≤ (ns.map fun (s : ℕ) => (s : ℝ) + 2).sum := by rw [h3]; positivity
    calc ((ns.map fun (s : ℕ) => (s : ℝ) + 2).sum) ^ p
        ≤ (((k : ℝ) + 2) * ((N : ℝ) + 2)) ^ p :=
          Real.rpow_le_rpow hnonneg (by rw [h3]; exact h4) (by wr_linarith)
      _ = ((k : ℝ) + 2) ^ p * ((N : ℝ) + 2) ^ p := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (((k : ℝ) + 2) * ((k : ℝ) + 2)) * ((N : ℝ) + 2) ^ p :=
          mul_le_mul_of_nonneg_right hkp (by positivity)
  have hcast_rhs : ((C_pj * ((k + 2) * (k + 2)) : ℕ) : ℝ) =
      (C_pj : ℝ) * (((k : ℝ) + 2) * ((k : ℝ) + 2)) := by push_cast; ring
  rw [hcast_rhs]
  calc ((ns.map f).sum : ℝ)
      ≤ (C_pj : ℝ) * (ns.map fun (s : ℕ) => ((s : ℝ) + 2) ^ p).sum := h1
    _ ≤ (C_pj : ℝ) * (((ns.map fun (s : ℕ) => (s : ℝ) + 2).sum) ^ p) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ ≤ (C_pj : ℝ) * ((((k : ℝ) + 2) * ((k : ℝ) + 2)) * ((N : ℝ) + 2) ^ p) :=
        mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
    _ = (C_pj : ℝ) * (((k : ℝ) + 2) * ((k : ℝ) + 2)) * ((N : ℝ) + 2) ^ p := by ring

theorem sumBudget_bddAbove {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    (hT : AlmostLinear T) (p : α) (k N : ℕ) :
    BddAbove { m : ℕ | ∃ ns : List ℕ, ns.length ≤ N ∧ ns.sum ≤ k * N ∧ m = (ns.map (T p)).sum } := by
  obtain ⟨C, _, hbound⟩ := hT
  refine ⟨C p 0 * ((k + 2) * (k + 2)) * ((N + 2) * (N + 2)), ?_⟩
  rintro m ⟨ns, hlen, hsum, rfl⟩
  have hreal := sum_map_le_of_almostLinear_step (fun s => hbound p s 0) hlen hsum
  have h1 : (1 + 1 / (((0 : ℕ) : ℝ) + 1)) = (2 : ℝ) := by norm_num
  rw [h1, Real.rpow_two, sq] at hreal
  have hcast : ((ns.map (T p)).sum : ℝ) ≤
      ((C p 0 * ((k + 2) * (k + 2)) * ((N + 2) * (N + 2)) : ℕ) : ℝ) := by
    have hcast_rhs : ((C p 0 * ((k + 2) * (k + 2)) * ((N + 2) * (N + 2)) : ℕ) : ℝ) =
        ((C p 0 * ((k + 2) * (k + 2)) : ℕ) : ℝ) * (((N : ℝ) + 2) * ((N : ℝ) + 2)) := by
      push_cast; ring
    exact hreal.trans_eq hcast_rhs.symm
  exact Nat.cast_le.mp hcast

theorem sum_map_le_sumBudget {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    (hT : AlmostLinear T) (p : α) {k N : ℕ} {ns : List ℕ}
    (hlen : ns.length ≤ N) (hsum : ns.sum ≤ k * N) :
    (ns.map (T p)).sum ≤ sumBudget (T p) k N :=
  le_csSup (sumBudget_bddAbove hT p k N) ⟨ns, hlen, hsum, rfl⟩

/-- Partition-sum closure of `AlmostLinear`: summing `T (f k)` over at most `N` pieces of total
size at most `k * N` is `AlmostLinear` in `(k, N)` for any computable parameter map `f : ℕ → α`. -/
theorem sumBudget_almostLinear {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    (hT : AlmostLinear T) {f : ℕ → α} (hf : Computable f) :
    AlmostLinear (fun k N => sumBudget (T (f k)) k N) := by
  have ⟨C, hC, hbound⟩ := hT
  let C' : ℕ → ℕ → ℕ := fun k j => C (f k) j * ((k + 2) * (k + 2))
  have hC' : Computable₂ C' := by
    have h1 : Computable₂ (fun k j => C (f k) j) :=
      hC.comp (hf.comp Computable.fst) Computable.snd
    have h2 : Computable (fun k : ℕ => (k + 2) * (k + 2)) :=
      Primrec.nat_mul.to_comp.comp
        (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
        (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
    exact Primrec.nat_mul.to_comp.comp h1 (h2.comp Computable.fst)
  refine ⟨C', hC', fun k N j => ?_⟩
  let S : Set ℕ := { m : ℕ | ∃ ns : List ℕ, ns.length ≤ N ∧ ns.sum ≤ k * N ∧
    m = (ns.map (T (f k))).sum }
  have hne : S.Nonempty := ⟨0, [], Nat.zero_le N, Nat.zero_le _, rfl⟩
  have hbdd : BddAbove S := sumBudget_bddAbove hT (f k) k N
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  obtain ⟨ns, hlen, hsum, heq⟩ := hmem
  change ((sSup S : ℕ) : ℝ) ≤ (C' k j : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1))
  rw [heq]
  exact sum_map_le_of_almostLinear_step (fun s => hbound (f k) s j) hlen hsum

/-! ## Simple-graph edge bound and piece word size -/

/-- Every simple graph `H` satisfies `H.m ≤ H.n * H.n`. -/
theorem isSimple_m_le_sq {H : Graph} (hH : H.IsSimple) : H.m ≤ H.n * H.n := by
  let g : ℕ × ℕ → ℕ × ℕ := fun e => (min e.1 e.2, max e.1 e.2)
  have hnd : (H.edges.map g).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hnd_sym := List.nodup_iff_injective_getElem.mp hH.2.2
    simp only [List.getElem_map] at hij
    have hi : i.1 < H.edges.length := by simpa using i.2
    have hj : j.1 < H.edges.length := by simpa using j.2
    have hsym : s((H.edges[i.1]'hi).1, (H.edges[i.1]'hi).2) =
        s((H.edges[j.1]'hj).1, (H.edges[j.1]'hj).2) := by
      have hmin : min (H.edges[i.1]'hi).1 (H.edges[i.1]'hi).2 =
          min (H.edges[j.1]'hj).1 (H.edges[j.1]'hj).2 := congrArg Prod.fst hij
      have hmax : max (H.edges[i.1]'hi).1 (H.edges[i.1]'hi).2 =
          max (H.edges[j.1]'hj).1 (H.edges[j.1]'hj).2 := congrArg Prod.snd hij
      rw [Sym2.eq_iff]
      rcases le_total (H.edges[i.1]'hi).1 (H.edges[i.1]'hi).2 with hle1 | hle1 <;>
        rcases le_total (H.edges[j.1]'hj).1 (H.edges[j.1]'hj).2 with hle2 | hle2
      · left; rw [min_eq_left hle1, min_eq_left hle2] at hmin
        rw [max_eq_right hle1, max_eq_right hle2] at hmax; exact ⟨hmin, hmax⟩
      · right; rw [min_eq_left hle1, min_eq_right hle2] at hmin
        rw [max_eq_right hle1, max_eq_left hle2] at hmax; exact ⟨hmin, hmax⟩
      · right; rw [min_eq_right hle1, min_eq_left hle2] at hmin
        rw [max_eq_left hle1, max_eq_right hle2] at hmax; exact ⟨hmax, hmin⟩
      · left; rw [min_eq_right hle1, min_eq_right hle2] at hmin
        rw [max_eq_left hle1, max_eq_left hle2] at hmax; exact ⟨hmax, hmin⟩
    have hfeq : (⟨i.1, by simpa using hi⟩ : Fin (H.edges.map fun e => s(e.1, e.2)).length) =
        ⟨j.1, by simpa using hj⟩ := hnd_sym (by simpa [List.getElem_map] using hsym)
    exact Fin.ext (congrArg (Fin.val : Fin (H.edges.map fun e => s(e.1, e.2)).length → ℕ) hfeq)
  have hsub : (H.edges.map g).toFinset ⊆ Finset.range H.n ×ˢ Finset.range H.n := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have hlt := hH.1 e he
    dsimp only [g]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by wr_omega), Finset.mem_range.mpr (by wr_omega)⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_product, Finset.card_range] at hcard
  exact hcard

/-! ## Bucketing component vertices and edges via `WordRAM.Std.adjOf` -/

/-- Key-value pair list for bucketing vertices `< n` by component label `L[w]` (sending `w ∈ R`,
whose label is `≥ numC`, to bucket `numC`). -/
def vertPairs (L : List ℕ) (n numC : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun w =>
    let lv := L.getD w 0
    (if lv < numC then lv else numC, w)

theorem length_vertPairs (L : List ℕ) (n numC : ℕ) : (vertPairs L n numC).length = n := by
  simp [vertPairs]

theorem vertPairs_fst_lt (L : List ℕ) (n numC : ℕ) :
    ∀ x ∈ vertPairs L n numC, x.1 < numC + 1 := by
  intro x hx
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
  dsimp only; split_ifs <;> wr_omega

/-- Component vertex list `V c := adjOf (vertPairs L G.n numC) c`. -/
def pieceVerts (L : List ℕ) (n numC c : ℕ) : List ℕ :=
  adjOf (vertPairs L n numC) c

theorem pieceVerts_eq_filter (L : List ℕ) (n numC : ℕ) {c : ℕ} (hc : c < numC) :
    pieceVerts L n numC c = (List.range n).filter (fun w => decide (L.getD w 0 = c)) := by
  unfold pieceVerts adjOf vertPairs
  rw [List.filter_map, List.map_map]
  have hcomp : (Prod.snd ∘ fun w => (if L.getD w 0 < numC then L.getD w 0 else numC, w)) = id := rfl
  rw [hcomp, List.map_id]
  congr 1; funext w
  dsimp only [Function.comp_def]
  by_cases hlt : L.getD w 0 < numC
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte, decide_eq_decide]
    exact ⟨fun h => by wr_omega, fun h => by wr_omega⟩

theorem pieceVerts_nodup (L : List ℕ) (n numC : ℕ) {c : ℕ} (hc : c < numC) :
    (pieceVerts L n numC c).Nodup := by
  rw [pieceVerts_eq_filter L n numC hc]
  exact List.nodup_range.sublist List.filter_sublist

theorem mem_pieceVerts_iff (L : List ℕ) (n numC : ℕ) {c w : ℕ} (hc : c < numC) :
    w ∈ pieceVerts L n numC c ↔ w < n ∧ L.getD w 0 = c := by
  rw [pieceVerts_eq_filter L n numC hc]
  simp

theorem sum_length_pieceVerts_le (L : List ℕ) (n numC : ℕ) :
    ((List.range numC).map fun c => (pieceVerts L n numC c).length).sum ≤ n := by
  have hle_succ : start (adjOf (vertPairs L n numC)) numC ≤
      start (adjOf (vertPairs L n numC)) (numC + 1) := by
    rw [start_succ]; wr_omega
  rw [start_adjOf_eq (vertPairs_fst_lt L n numC), length_vertPairs] at hle_succ
  have hsum_eq : ∀ k, ((List.range k).map fun c => (adjOf (vertPairs L n numC) c).length).sum =
      start (adjOf (vertPairs L n numC)) k := by
    intro k
    induction k with
    | zero => simp [start]
    | succ m ih =>
      simp [List.range_succ, start_succ, ih]
  exact (hsum_eq numC).trans_le hle_succ

/-- Component owner of edge `j < G.m`: `L[u]` if `L[u] < numC`, else `L[v]` if `L[v] < numC`,
else `numC` (meaning both ends lie in `R`). -/
def edgeOwner (G : Graph) (L : List ℕ) (numC j : ℕ) : ℕ :=
  let e := G.edges.getD j (0, 0)
  let lu := L.getD e.1 0
  let lv := L.getD e.2 0
  if lu < numC then lu else if lv < numC then lv else numC

theorem edgeOwner_lt (G : Graph) (L : List ℕ) (numC j : ℕ) :
    edgeOwner G L numC j < numC + 1 := by
  unfold edgeOwner; dsimp only; split_ifs <;> wr_omega

/-- Key-value pair list for bucketing edge IDs `j < G.m` by `edgeOwner G L numC j`. -/
def edgePairs (G : Graph) (L : List ℕ) (numC : ℕ) : List (ℕ × ℕ) :=
  (List.range G.m).map fun j => (edgeOwner G L numC j, j)

theorem length_edgePairs (G : Graph) (L : List ℕ) (numC : ℕ) :
    (edgePairs G L numC).length = G.m := by
  simp [edgePairs]

theorem edgePairs_fst_lt (G : Graph) (L : List ℕ) (numC : ℕ) :
    ∀ x ∈ edgePairs G L numC, x.1 < numC + 1 := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact edgeOwner_lt G L numC j

/-- Component edge-ID list `E c := adjOf (edgePairs G L numC) c`. -/
def pieceEdgeIds (G : Graph) (L : List ℕ) (numC c : ℕ) : List ℕ :=
  adjOf (edgePairs G L numC) c

theorem pieceEdgeIds_eq_filter (G : Graph) (L : List ℕ) (numC : ℕ) {c : ℕ} (_hc : c < numC) :
    pieceEdgeIds G L numC c = (List.range G.m).filter (fun j => decide (edgeOwner G L numC j = c)) := by
  unfold pieceEdgeIds adjOf edgePairs
  rw [List.filter_map, List.map_map]
  have hcomp : (Prod.snd ∘ fun j => (edgeOwner G L numC j, j)) = id := rfl
  rw [hcomp, List.map_id]
  rfl

theorem mem_pieceEdgeIds_iff (G : Graph) (L : List ℕ) (numC : ℕ) {c j : ℕ} (hc : c < numC) :
    j ∈ pieceEdgeIds G L numC c ↔ j < G.m ∧ edgeOwner G L numC j = c := by
  rw [pieceEdgeIds_eq_filter G L numC hc]
  simp

theorem sum_length_pieceEdgeIds_le (G : Graph) (L : List ℕ) (numC : ℕ) :
    ((List.range numC).map fun c => (pieceEdgeIds G L numC c).length).sum ≤ G.m := by
  have hle_succ : start (adjOf (edgePairs G L numC)) numC ≤
      start (adjOf (edgePairs G L numC)) (numC + 1) := by
    rw [start_succ]; wr_omega
  rw [start_adjOf_eq (edgePairs_fst_lt G L numC), length_edgePairs] at hle_succ
  have hsum_eq : ∀ k, ((List.range k).map fun c => (adjOf (edgePairs G L numC) c).length).sum =
      start (adjOf (edgePairs G L numC)) k := by
    intro k
    induction k with
    | zero => simp [start]
    | succ m ih => simp [List.range_succ, start_succ, ih]
  exact (hsum_eq numC).trans_le hle_succ

/-- Characterization of `edgeOwner G L numC j = c` under `IsCompOff`: an edge `j < G.m` belongs
to bucket `c < numC` iff at least one of its endpoints lies in component `c` (and then both
endpoints lie in `N c ∪ V c`). -/
theorem edgeOwner_eq_iff {G : Graph} (hG : G.IsValid) {X : Set ℕ} {numC : ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G X numC L N) {c j : ℕ}
    (hc : c < numC) (hj : j < G.m) :
    let e := G.edges.getD j (0, 0)
    edgeOwner G L numC j = c ↔
      ((e.1 ∈ pieceVerts L G.n numC c ∧ e.2 ∈ N c ++ pieceVerts L G.n numC c) ∨
       (e.2 ∈ pieceVerts L G.n numC c ∧ e.1 ∈ N c ++ pieceVerts L G.n numC c)) := by
  intro e
  have he_mem : e ∈ G.edges := by dsimp only [e]; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hlt := hG e he_mem
  obtain ⟨_, hc_le, hLX, hLnotX, hLreach, _, _, hN⟩ := hComp
  have hsame_comp : ∀ u v, u < G.n → v < G.n → u ∉ X → v ∉ X → G.adj.Adj u v →
      L.getD u 0 = L.getD v 0 := by
    intro u v hu hv huX hvX hadj
    exact (hLreach u hu huX v hv hvX).mpr (SimpleGraph.Adj.reachable hadj)
  have hport_of_adj : ∀ u p, u < G.n → u ∉ X → L.getD u 0 = c → p < G.n → p ∈ X →
      G.adj.Adj u p → p ∈ N c := by
    intro u p hu huX hLu hp hpX hadj
    exact ((hN c hc).2 p).mpr ⟨hp, hpX, u, hu, huX, hLu, hadj⟩
  constructor
  · intro hown
    unfold edgeOwner at hown
    dsimp only at hown
    split_ifs at hown with h1 h2
    · -- `L[e.1] = c < numC`, so `e.1 ∉ X` and `e.1 ∈ V c`.
      have he1X : e.1 ∉ X := fun hx => by rw [hLX e.1 hlt.1 hx] at h1; wr_omega
      have he1V : e.1 ∈ pieceVerts L G.n numC c :=
        (mem_pieceVerts_iff L G.n numC hc).mpr ⟨hlt.1, hown⟩
      left; refine ⟨he1V, ?_⟩
      by_cases he2X : e.2 ∈ X
      · have hne : e.1 ≠ e.2 := fun h => he1X (h ▸ he2X)
        have hadj : G.adj.Adj e.1 e.2 := ⟨hne, e, he_mem, Or.inl ⟨rfl, rfl⟩⟩
        exact List.mem_append_left _ (hport_of_adj e.1 e.2 hlt.1 he1X hown hlt.2 he2X hadj)
      · by_cases heq : e.1 = e.2
        · exact List.mem_append_right _ (heq ▸ he1V)
        · have hadj : G.adj.Adj e.1 e.2 := ⟨heq, e, he_mem, Or.inl ⟨rfl, rfl⟩⟩
          have hL2 : L.getD e.2 0 = c := (hsame_comp e.1 e.2 hlt.1 hlt.2 he1X he2X hadj).symm.trans hown
          exact List.mem_append_right _ ((mem_pieceVerts_iff L G.n numC hc).mpr ⟨hlt.2, hL2⟩)
    · -- `L[e.1] ≥ numC` (so `e.1 ∈ X`) and `L[e.2] = c < numC` (so `e.2 ∉ X`).
      have he1X : e.1 ∈ X := by
        by_contra hn; exact h1 (hLnotX e.1 hlt.1 hn)
      have he2X : e.2 ∉ X := fun hx => by rw [hLX e.2 hlt.2 hx] at h2; wr_omega
      have he2V : e.2 ∈ pieceVerts L G.n numC c :=
        (mem_pieceVerts_iff L G.n numC hc).mpr ⟨hlt.2, hown⟩
      have hne : e.2 ≠ e.1 := fun h => he2X (h ▸ he1X)
      have hadj : G.adj.Adj e.2 e.1 := ⟨hne, e, he_mem, Or.inr ⟨rfl, rfl⟩⟩
      right
      exact ⟨he2V, List.mem_append_left _ (hport_of_adj e.2 e.1 hlt.2 he2X hown hlt.1 he1X hadj)⟩
    · wr_omega
  · rintro (⟨he1V, _⟩ | ⟨he2V, _⟩)
    · have hL1 : L.getD e.1 0 = c := ((mem_pieceVerts_iff L G.n numC hc).mp he1V).2
      unfold edgeOwner; change (if L.getD e.1 0 < numC then L.getD e.1 0 else if L.getD e.2 0 < numC then L.getD e.2 0 else numC) = c
      rw [hL1]; simp only [hc, ↓reduceIte]
    · have hL2 : L.getD e.2 0 = c := ((mem_pieceVerts_iff L G.n numC hc).mp he2V).2
      unfold edgeOwner; change (if L.getD e.1 0 < numC then L.getD e.1 0 else if L.getD e.2 0 < numC then L.getD e.2 0 else numC) = c
      by_cases h1 : L.getD e.1 0 < numC
      · simp only [h1, ↓reduceIte]
        have he1X : e.1 ∉ X := fun hx => by rw [hLX e.1 hlt.1 hx] at h1; wr_omega
        have he2X : e.2 ∉ X := fun hx => by rw [hLX e.2 hlt.2 hx] at hL2; wr_omega
        by_cases heq : e.1 = e.2
        · rw [heq]; exact hL2
        · have hadj : G.adj.Adj e.1 e.2 := ⟨heq, e, he_mem, Or.inl ⟨rfl, rfl⟩⟩
          exact (hsame_comp e.1 e.2 hlt.1 hlt.2 he1X he2X hadj).trans hL2
      · simp only [h1, ↓reduceIte, hL2, hc]

/-- The piece graph built from bucketed `(N c, V c, E c)` is identically `compPieceGraph G (N c) (V c)`. -/
def bucketPieceGraph (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC c : ℕ) : Graph where
  n := (N c ++ pieceVerts L G.n numC c).length
  edges := (pieceEdgeIds G L numC c).map fun j =>
    let e := G.edges.getD j (0, 0)
    let verts := N c ++ pieceVerts L G.n numC c
    (verts.idxOf e.1, verts.idxOf e.2)

theorem bucketPieceGraph_eq_compPieceGraph {G : Graph} (hG : G.IsValid) {X : Set ℕ} {numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G X numC L N) {c : ℕ} (hc : c < numC) :
    bucketPieceGraph G L N numC c = compPieceGraph G (N c) (pieceVerts L G.n numC c) := by
  unfold bucketPieceGraph compPieceGraph
  congr 1
  rw [pieceEdgeIds_eq_filter G L numC hc]
  let P : ℕ × ℕ → Bool := fun e =>
    decide ((e.1 ∈ pieceVerts L G.n numC c ∧ e.2 ∈ N c ++ pieceVerts L G.n numC c) ∨
            (e.2 ∈ pieceVerts L G.n numC c ∧ e.1 ∈ N c ++ pieceVerts L G.n numC c))
  have hfilt : ((List.range G.m).filter fun j => decide (edgeOwner G L numC j = c)).map
      (fun j => G.edges.getD j (0, 0)) = G.edges.filter P := by
    have hEq_pred : ∀ j ∈ List.range G.m,
        decide (edgeOwner G L numC j = c) = P (G.edges.getD j (0, 0)) := by
      intro j hj
      simp only [P, decide_eq_decide]
      exact edgeOwner_eq_iff hG hComp hc (List.mem_range.mp hj)
    have hmap_range : G.edges = (List.range G.m).map (fun j => G.edges.getD j (0, 0)) := by
      refine List.ext_getElem (by simp [Graph.m]) fun j hj _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      exact (List.getD_eq_getElem G.edges (0, 0) hj).symm
    conv_rhs => rw [hmap_range]
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun j hj => ?_
    exact hEq_pred j hj
  rw [← hfilt, List.map_map]
  rfl

/-- Total size of all component pieces is at most `k * G.size` when every component has `< k`
terminals: each of the at most `G.n` components repeats at most `k - 1` terminals, while private
vertices `V c` and private-incident edges `E c` partition subsets of `V(G)` and `E(G)`. -/
theorem sum_piece_sizes_le {G : Graph} {X : Set ℕ} {numC k : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G X numC L N) (hk : 1 ≤ k)
    (hN_lt : ∀ c < numC, (N c).length < k) :
    ((List.range numC).map fun c => (bucketPieceGraph G L N numC c).size).sum ≤ k * G.size := by
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hV : ((List.range numC).map fun c => (pieceVerts L G.n numC c).length).sum ≤ G.n :=
    sum_length_pieceVerts_le L G.n numC
  have hE : ((List.range numC).map fun c => (pieceEdgeIds G L numC c).length).sum ≤ G.m :=
    sum_length_pieceEdgeIds_le G L numC
  have hN : ((List.range numC).map fun c => (N c).length).sum ≤ (k - 1) * numC := by
    have haux : ∀ m ≤ numC, ((List.range m).map fun c => (N c).length).sum ≤ (k - 1) * m := by
      intro m hm
      induction m with
      | zero => simp
      | succ r ih =>
        simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        have hr := ih (by wr_omega)
        have hNr := hN_lt r (by wr_omega)
        have hmul : (k - 1) * (r + 1) = (k - 1) * r + (k - 1) := by ring
        wr_omega
    exact haux numC le_rfl
  have hsplit : ((List.range numC).map fun c => (bucketPieceGraph G L N numC c).size).sum =
      ((List.range numC).map fun c => (N c).length).sum +
      ((List.range numC).map fun c => (pieceVerts L G.n numC c).length).sum +
      ((List.range numC).map fun c => (pieceEdgeIds G L numC c).length).sum := by
    have haux : ∀ l : List ℕ,
        (l.map fun c => (bucketPieceGraph G L N numC c).size).sum =
        (l.map fun c => (N c).length).sum +
        (l.map fun c => (pieceVerts L G.n numC c).length).sum +
        (l.map fun c => (pieceEdgeIds G L numC c).length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, bucketPieceGraph, Graph.size, Graph.m,
          List.length_append, List.length_map] at ih ⊢
        wr_omega
    exact haux (List.range numC)
  rw [hsplit]
  have hN' : (k - 1) * numC ≤ (k - 1) * G.n := Nat.mul_le_mul_left (k - 1) hnumC_le
  have hGsz : k * G.size = k * G.n + k * G.m := by simp [Graph.size, Nat.mul_add]
  have hkn : (k - 1) * G.n + G.n = k * G.n := by
    cases k with
    | zero => wr_omega
    | succ k' => simp [Nat.add_mul]
  have hkm : G.m ≤ k * G.m := Nat.le_mul_of_pos_left G.m (by wr_omega)
  wr_omega

/-- Each component piece satisfies `P_c.n ≤ G.n` and `P_c.m ≤ G.m`. -/
theorem bucketPieceGraph_n_m_le {G : Graph} {X : Set ℕ} {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G X numC L N) {c : ℕ} (hc : c < numC) :
    (bucketPieceGraph G L N numC c).n ≤ G.n ∧ (bucketPieceGraph G L N numC c).m ≤ G.m := by
  obtain ⟨_, hc_le, hLX, _, _, _, _, hN⟩ := hComp
  have hnd : (N c ++ pieceVerts L G.n numC c).Nodup := by
    refine List.nodup_append.mpr ⟨(hN c hc).1, pieceVerts_nodup L G.n numC hc, ?_⟩
    intro a ha b hb hEq
    subst hEq
    have haX : a ∈ X := ((hN c hc).2 a).mp ha |>.2.1
    have hLb := ((mem_pieceVerts_iff L G.n numC hc).mp hb).2
    have hlt := ((mem_pieceVerts_iff L G.n numC hc).mp hb).1
    rw [hLX a hlt haX] at hLb; wr_omega
  have hsub : (N c ++ pieceVerts L G.n numC c).toFinset ⊆ Finset.range G.n := by
    intro v hv
    rcases List.mem_append.mp (List.mem_toFinset.mp hv) with h1 | h2
    · exact Finset.mem_range.mpr (((hN c hc).2 v).mp h1).1
    · exact Finset.mem_range.mpr ((mem_pieceVerts_iff L G.n numC hc).mp h2).1
  have hn : (bucketPieceGraph G L N numC c).n ≤ G.n := by
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard
    exact hcard
  have hm : (bucketPieceGraph G L N numC c).m ≤ G.m := by
    simp only [bucketPieceGraph, Graph.m, List.length_map, pieceEdgeIds_eq_filter G L numC hc]
    exact le_trans (List.length_filter_le _ _) (by simp)
  exact ⟨hn, hm⟩

/-! ## Pure model of protected-neighbour list `X_c` and terminal-reachability trimming -/

/-- One-pass scan over `P.edges` recording, for each terminal `p < s`, a private neighbour `v ≥ s`.
-/
def protScan (s : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  es.foldl (fun prot e =>
    let prot1 := if e.1 < s ∧ s ≤ e.2 then prot.set e.1 e.2 else prot
    if e.2 < s ∧ s ≤ e.1 then prot1.set e.2 e.1 else prot1) (List.replicate s 0)

theorem length_protScan (s : ℕ) (es : List (ℕ × ℕ)) : (protScan s es).length = s := by
  unfold protScan
  suffices ∀ (acc : List ℕ), acc.length = s →
      (es.foldl (fun prot e =>
        let prot1 := if e.1 < s ∧ s ≤ e.2 then prot.set e.1 e.2 else prot
        if e.2 < s ∧ s ≤ e.1 then prot1.set e.2 e.1 else prot1) acc).length = s by
    exact this (List.replicate s 0) (List.length_replicate)
  induction es with
  | nil => intro acc h; exact h
  | cons e tl ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    refine ih _ ?_
    split_ifs <;> simp [hacc]

theorem protScan_take_succ (s : ℕ) (es : List (ℕ × ℕ)) {i : ℕ} (hi : i < es.length) :
    let prot := protScan s (es.take i)
    let e := es.getD i (0, 0)
    let prot1 := if e.1 < s ∧ s ≤ e.2 then prot.set e.1 e.2 else prot
    protScan s (es.take (i + 1)) = if e.2 < s ∧ s ≤ e.1 then prot1.set e.2 e.1 else prot1 := by
  simp only [protScan, List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.getD_eq_getElem _ _ hi]

/-- After scanning all edges of a valid piece `P`, every terminal `p < s` that has at least one
private neighbour `v ≥ s` gets a valid private neighbour `prot[p]` adjacent to `p` in `P`. -/
theorem protScan_spec {P : Graph} (hP : P.IsValid) {s : ℕ}
    (hadj_ex : ∀ p < s, ∃ v, s ≤ v ∧ v < P.n ∧ P.adj.Adj p v) :
    ∀ p < s, s ≤ (protScan s P.edges).getD p 0 ∧
      (protScan s P.edges).getD p 0 < P.n ∧
      P.adj.Adj p ((protScan s P.edges).getD p 0) := by
  have hinv : ∀ (k : ℕ) (hk : k ≤ P.edges.length) (p : ℕ) (hp : p < s),
      let v := (protScan s (P.edges.take k)).getD p 0
      (v = 0 ∧ ∀ j < k, let e := P.edges.getD j (0, 0);
        ¬((e.1 = p ∧ s ≤ e.2) ∨ (e.2 = p ∧ s ≤ e.1))) ∨
      (s ≤ v ∧ v < P.n ∧ P.adj.Adj p v) := by
    intro k hk
    induction k with
    | zero =>
      intro p hp
      left; refine ⟨by simp [protScan, hp], fun j hj => by wr_omega⟩
    | succ i ih =>
      intro p hp
      have hi : i < P.edges.length := by wr_omega
      have hstep := protScan_take_succ s P.edges hi
      dsimp only at hstep
      rw [hstep]
      wr_set prot := protScan s (P.edges.take i)
      wr_set e := P.edges.getD i (0, 0)
      have he_mem : e ∈ P.edges := by dsimp only [e]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      have he_lt := hP e he_mem
      have hprot_len : prot.length = s := length_protScan s (P.edges.take i)
      have hgetD_set : ∀ (l : List ℕ) (a b c : ℕ), a < l.length →
          (l.set a b).getD c 0 = if a = c then b else l.getD c 0 := by
        intro l a b c ha
        by_cases hc : c < l.length
        · rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getD_eq_getElem _ _ hc,
            List.getElem_set]
        · have hne : a ≠ c := by wr_omega
          simp only [hne, ↓reduceIte]
          rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]
      by_cases h2 : e.2 = p ∧ s ≤ e.1
      · have hcond2 : e.2 < s ∧ s ≤ e.1 := ⟨by wr_omega, h2.2⟩
        simp only [hcond2.1, hcond2.2, and_self, ↓reduceIte]
        rw [hgetD_set _ e.2 e.1 p (by split_ifs <;> simp [hprot_len]; all_goals wr_omega)]
        simp only [h2.1, ↓reduceIte]
        right
        refine ⟨h2.2, he_lt.1, ⟨by wr_omega, e, he_mem, Or.inr ⟨rfl, h2.1⟩⟩⟩
      · have hnot2_hit : (if e.2 < s ∧ s ≤ e.1 then
            (if e.1 < s ∧ s ≤ e.2 then prot.set e.1 e.2 else prot).set e.2 e.1
            else if e.1 < s ∧ s ≤ e.2 then prot.set e.1 e.2 else prot).getD p 0 =
            (if e.1 < s ∧ s ≤ e.2 then prot.set e.1 e.2 else prot).getD p 0 := by
          by_cases hc2 : e.2 < s ∧ s ≤ e.1
          · simp only [hc2.1, hc2.2, and_self, ↓reduceIte]
            rw [hgetD_set _ e.2 e.1 p (by split_ifs <;> simp [hprot_len]; all_goals wr_omega)]
            have hne : e.2 ≠ p := fun heq => h2 ⟨heq, hc2.2⟩
            simp only [hne, ↓reduceIte]
          · simp only [hc2, ↓reduceIte]
        rw [hnot2_hit]
        by_cases h1 : e.1 = p ∧ s ≤ e.2
        · have hcond1 : e.1 < s ∧ s ≤ e.2 := ⟨by wr_omega, h1.2⟩
          simp only [hcond1.1, hcond1.2, and_self, ↓reduceIte]
          rw [hgetD_set _ e.1 e.2 p (by wr_omega)]
          simp only [h1.1, ↓reduceIte]
          right
          refine ⟨h1.2, he_lt.2, ⟨by wr_omega, e, he_mem, Or.inl ⟨h1.1, rfl⟩⟩⟩
        · have hnot1_hit : (if e.1 < s ∧ s ≤ e.2 then prot.set e.1 e.2 else prot).getD p 0 =
              prot.getD p 0 := by
            by_cases hc1 : e.1 < s ∧ s ≤ e.2
            · simp only [hc1.1, hc1.2, and_self, ↓reduceIte]
              rw [hgetD_set _ e.1 e.2 p (by wr_omega)]
              have hne : e.1 ≠ p := fun heq => h1 ⟨heq, hc1.2⟩
              simp only [hne, ↓reduceIte]
            · simp only [hc1, ↓reduceIte]
          rw [hnot1_hit]
          rcases ih (by wr_omega) p hp with ⟨hv0, hnone⟩ | hgood
          · left
            refine ⟨hv0, fun j hj => ?_⟩
            by_cases hji : j < i
            · exact hnone j hji
            · have hjeq : j = i := by wr_omega
              subst hjeq
              dsimp only
              rintro (h1' | h2')
              · exact h1 h1'
              · exact h2 h2'
          · right; exact hgood
  intro p hp
  have hfull := hinv P.edges.length le_rfl p hp
  rw [List.take_length] at hfull
  rcases hfull with ⟨_, hnone⟩ | hgood
  · exfalso
    obtain ⟨v, hsv, _, hne, e, he_mem, hjoin⟩ := hadj_ex p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he_mem
    have hcontra := hnone j hj
    rw [List.getD_eq_getElem _ _ hj] at hcontra
    rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcontra (Or.inl ⟨h1, h2 ▸ hsv⟩)
    · exact hcontra (Or.inr ⟨h2, h1 ▸ hsv⟩)
  · exact hgood

/-- Deduplicate `prot[0..i-1]` onto the tail of `List.range s`: keep `prot[t]` iff it has not
appeared at any earlier index `j < t`. -/
def dedupProt (prot : List ℕ) (i : ℕ) : List ℕ :=
  ((List.range i).filter fun t =>
    decide (∀ j < t, prot.getD j 0 ≠ prot.getD t 0)).map fun t => prot.getD t 0

theorem dedupProt_zero (prot : List ℕ) : dedupProt prot 0 = [] := rfl

theorem dedupProt_succ (prot : List ℕ) (i : ℕ) :
    dedupProt prot (i + 1) =
      if ∀ j < i, prot.getD j 0 ≠ prot.getD i 0 then
        dedupProt prot i ++ [prot.getD i 0]
      else dedupProt prot i := by
  unfold dedupProt
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, List.map_append]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (of_decide_eq_true h1) h2
  · exact absurd (decide_eq_true h2) h1
  · simp

theorem dedupProt_nodup (prot : List ℕ) (i : ℕ) : (dedupProt prot i).Nodup := by
  induction i with
  | zero => exact List.nodup_nil
  | succ t ih =>
    rw [dedupProt_succ]
    split_ifs with h
    · rw [List.nodup_append]
      refine ⟨ih, List.nodup_singleton _, fun a ha b hb hEq => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb; subst hEq
      obtain ⟨j, hj, hget⟩ := List.mem_map.mp ha
      exact h j (List.mem_range.mp (List.mem_filter.mp hj).1) hget
    · exact ih

theorem dedupProt_length_le (prot : List ℕ) (i : ℕ) : (dedupProt prot i).length ≤ i := by
  unfold dedupProt
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem mem_dedupProt_iff (prot : List ℕ) (i x : ℕ) :
    x ∈ dedupProt prot i ↔ ∃ t < i, prot.getD t 0 = x := by
  induction i with
  | zero => simp [dedupProt_zero]
  | succ r ih =>
    rw [dedupProt_succ]
    split_ifs with h
    · simp only [List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨t, ht, rfl⟩ | rfl)
        · exact ⟨t, by wr_omega, rfl⟩
        · exact ⟨r, by wr_omega, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        by_cases htr : t < r
        · exact Or.inl ⟨t, htr, rfl⟩
        · have : t = r := by wr_omega
          subst this; exact Or.inr rfl
    · rw [ih]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, by wr_omega, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        by_cases htr : t < r
        · exact ⟨t, htr, rfl⟩
        · have : t = r := by wr_omega
          subst this
          push Not at h
          obtain ⟨j, hj, hEq⟩ := h
          exact ⟨j, hj, hEq⟩

/-- The protected-neighbour terminal list `X_c := List.range s ++ dedupProt (protScan s P.edges) s`. -/
def protectedX (s : ℕ) (P : Graph) : List ℕ :=
  List.range s ++ dedupProt (protScan s P.edges) s

theorem protectedX_spec {P : Graph} (hP : P.IsValid) {s : ℕ} (hsn : s ≤ P.n)
    (hadj_ex : ∀ p < s, ∃ v, s ≤ v ∧ v < P.n ∧ P.adj.Adj p v) :
    let X := protectedX s P
    X.Nodup ∧ s ≤ X.length ∧ X.length ≤ 2 * s ∧
    (∀ v ∈ X, v < P.n) ∧
    (∀ i < s, X.getD i 0 = i) ∧
    (∀ i, s ≤ i → i < X.length → s ≤ X.getD i 0 ∧ X.getD i 0 < P.n) ∧
    (∀ p < s, ∃ j, s ≤ j ∧ j < X.length ∧ P.adj.Adj p (X.getD j 0)) := by
  intro X
  have hprot := protScan_spec hP hadj_ex
  have hnd : X.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_range, dedupProt_nodup _ _, fun a ha b hb hEq => ?_⟩
    subst hEq
    obtain ⟨t, ht, rfl⟩ := (mem_dedupProt_iff _ _ _).mp hb
    have := List.mem_range.mp ha
    have := (hprot t ht).1
    wr_omega
  have hlen_ge : s ≤ X.length := by simp [X, protectedX]
  have hlen_le : X.length ≤ 2 * s := by
    have := dedupProt_length_le (protScan s P.edges) s
    simp only [X, protectedX, List.length_append, List.length_range]; wr_omega
  have hlt : ∀ v ∈ X, v < P.n := by
    intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact lt_of_lt_of_le (List.mem_range.mp h1) hsn
    · obtain ⟨t, ht, rfl⟩ := (mem_dedupProt_iff _ _ _).mp h2
      exact (hprot t ht).2.1
  have hports : ∀ i < s, X.getD i 0 = i := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simp [X, protectedX]; wr_omega)]
    simp only [X, protectedX]
    rw [List.getElem_append_left (by simp [hi]), List.getElem_range]
  have hpriv : ∀ i, s ≤ i → i < X.length → s ≤ X.getD i 0 ∧ X.getD i 0 < P.n := by
    intro i hge hilt
    rw [List.getD_eq_getElem _ _ hilt]
    simp only [X, protectedX]
    rw [List.getElem_append_right (by simp; wr_omega)]
    have hmem : (dedupProt (protScan s P.edges) s)[i - (List.range s).length]'(by
        simp [X, protectedX] at hilt ⊢; wr_omega) ∈ dedupProt (protScan s P.edges) s :=
      List.getElem_mem _
    obtain ⟨t, ht, hEq⟩ := (mem_dedupProt_iff _ _ _).mp hmem
    rw [← hEq]; exact ⟨(hprot t ht).1, (hprot t ht).2.1⟩
  have hprot_mem : ∀ p < s, ∃ j, s ≤ j ∧ j < X.length ∧ P.adj.Adj p (X.getD j 0) := by
    intro p hp
    have hmem : (protScan s P.edges).getD p 0 ∈ dedupProt (protScan s P.edges) s :=
      (mem_dedupProt_iff _ _ _).mpr ⟨p, hp, rfl⟩
    have hnot : (protScan s P.edges).getD p 0 ∉ List.range s := by
      intro h; have := List.mem_range.mp h; have := (hprot p hp).1; wr_omega
    have hin : (protScan s P.edges).getD p 0 ∈ X := List.mem_append_right _ hmem
    refine ⟨X.idxOf ((protScan s P.edges).getD p 0), ?_, List.idxOf_lt_length_of_mem hin, ?_⟩
    · simp only [X, protectedX]
      rw [List.idxOf_append_of_notMem hnot, List.length_range]; wr_omega
    · rw [getD_idxOf_of_mem hin]; exact (hprot p hp).2.2
  exact ⟨hnd, hlen_ge, hlen_le, hlt, hports, hpriv, hprot_mem⟩

/-- Mark list computed from component labels `LH` of `H₀`: `vis[v] = 1` iff `LH[v] = LH[p]` for
some terminal `p < s`. -/
def portReachCompHit (LH : List ℕ) (n s : ℕ) : List ℕ :=
  (List.range n).map fun c => if ∃ p < s, LH.getD p 0 = c then 1 else 0

def portReachMarks (LH : List ℕ) (n s : ℕ) : List ℕ :=
  (List.range n).map fun v => (portReachCompHit LH n s).getD (LH.getD v 0) 0

/-- When `H₀.IsValid`, `LH` satisfies `Wram.IsCompLabels H₀ numComp LH`, and `s ≤ H₀.n`,
`Wram.inducedGraph H₀` on `portReachMarks LH H₀.n s` equals `trimNoPortComps H₀ s`. -/
theorem inducedGraph_portReachMarks_eq_trim {H₀ : Graph} (hH₀ : H₀.IsValid) {numComp s : ℕ}
    {LH : List ℕ} (hLH : Wram.IsCompLabels H₀ numComp LH) (hsn : s ≤ H₀.n) :
    Wram.inducedGraph H₀ (portReachMarks LH H₀.n s) = trimNoPortComps H₀ s := by
  obtain ⟨_, hL_lt, hL_reach, hL_surj, _⟩ := hLH
  have hnum_le : numComp ≤ H₀.n := by
    have hsurj : Finset.range numComp ⊆ (Finset.range H₀.n).image (fun u => LH.getD u 0) := by
      intro c hc
      obtain ⟨u, hu, hLu⟩ := hL_surj c (Finset.mem_range.mp hc)
      exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, hLu⟩
    have hle := le_trans (Finset.card_le_card hsurj) Finset.card_image_le
    simp only [Finset.card_range] at hle; exact hle
  have hpred : ∀ v < H₀.n,
      Wram.markPred (portReachMarks LH H₀.n s) v = keptPortPred H₀ s v := by
    intro v hv
    have hLv : LH.getD v 0 < H₀.n := lt_of_lt_of_le (hL_lt v hv) hnum_le
    have hchLen : (portReachCompHit LH H₀.n s).length = H₀.n := by simp [portReachCompHit]
    have hget : (portReachMarks LH H₀.n s).getD v 0 =
        if ∃ p < s, LH.getD p 0 = LH.getD v 0 then 1 else 0 := by
      rw [portReachMarks, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map,
        List.getElem_range, List.getD_eq_getElem _ _ (by rw [hchLen]; exact hLv)]
      simp [portReachCompHit]
    rw [Bool.eq_iff_iff, keptPortPred_eq_true_iff]
    simp only [Wram.markPred, decide_eq_true_eq, hget]
    constructor
    · intro hne
      split_ifs at hne with hex
      · obtain ⟨p, hp, hEq⟩ := hex
        exact ⟨hv, p, hp, (hL_reach v hv p (lt_of_lt_of_le hp hsn)).mp hEq.symm⟩
      · exact absurd rfl hne
    · rintro ⟨_, p, hp, hreach⟩
      have hEq : LH.getD p 0 = LH.getD v 0 :=
        ((hL_reach v hv p (lt_of_lt_of_le hp hsn)).mpr hreach).symm
      have hex : ∃ p < s, LH.getD p 0 = LH.getD v 0 := ⟨p, hp, hEq⟩
      simp only [hex, ↓reduceIte]; wr_omega
  have hsubV : Wram.subOrigV H₀.n (Wram.markPred (portReachMarks LH H₀.n s)) =
      Wram.subOrigV H₀.n (keptPortPred H₀ s) := by
    unfold Wram.subOrigV
    exact List.filter_congr fun v hv => hpred v (List.mem_range.mp hv)
  have hnewId : ∀ v < H₀.n,
      Wram.subNewId (Wram.markPred (portReachMarks LH H₀.n s)) v =
      Wram.subNewId (keptPortPred H₀ s) v := by
    intro v hv
    unfold Wram.subNewId
    congr 1
    exact List.filter_congr fun u hu => hpred u (lt_trans (List.mem_range.mp hu) hv)
  have hsubE : Wram.subOrigE H₀ (Wram.inducedEdgePred (portReachMarks LH H₀.n s)) =
      Wram.subOrigE H₀ (fun e => keptPortPred H₀ s e.1 && keptPortPred H₀ s e.2) := by
    unfold Wram.subOrigE Wram.inducedEdgePred
    refine List.filter_congr fun j hj => ?_
    have hj' : j < H₀.m := List.mem_range.mp hj
    have he_mem : H₀.edges.getD j (0, 0) ∈ H₀.edges := by
      rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
    have hlt := hH₀ _ he_mem
    rw [hpred _ hlt.1, hpred _ hlt.2]
  unfold Wram.inducedGraph trimNoPortComps Wram.subGraph Wram.subEdges
  congr 1
  · exact congrArg List.length hsubV
  · rw [hsubE]
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < H₀.m := (Wram.mem_subOrigE_iff.mp hj).1
    have he_mem : H₀.edges.getD j (0, 0) ∈ H₀.edges := by
      rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
    have hlt := hH₀ _ he_mem
    dsimp only
    rw [hnewId _ hlt.1, hnewId _ hlt.2]

/-! ## Pure model of the assembled output graph `J` and `CompactionWitness` -/

/-- Starting vertex offset of component `c`'s private vertices in the reduced graph `J`. -/
def privOff (H_rep : ℕ → Graph) (N : ℕ → List ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | c + 1 => privOff H_rep N base c + ((H_rep c).n - (N c).length)

theorem privOff_mono (H_rep : ℕ → Graph) (N : ℕ → List ℕ) (base : ℕ) {a b : ℕ} (hab : a ≤ b) :
    privOff H_rep N base a ≤ privOff H_rep N base b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (Nat.le_add_right _ _)

theorem base_le_privOff (H_rep : ℕ → Graph) (N : ℕ → List ℕ) (base c : ℕ) :
    base ≤ privOff H_rep N base c :=
  privOff_mono H_rep N base (Nat.zero_le c)

/-- Vertex embedding of component `c`'s replacement graph `H_rep c` into `J`. -/
def mapRepVert (N : ℕ → List ℕ) (embR : ℕ → ℕ) (c base v : ℕ) : ℕ :=
  if v < (N c).length then embR ((N c).getD v 0) else base + (v - (N c).length)

/-- Edge list contributed to `J` by component `c`'s replacement graph `H`. -/
def mapRepEdges (N : ℕ → List ℕ) (embR : ℕ → ℕ) (c base : ℕ) (H : Graph) : List (ℕ × ℕ) :=
  H.edges.map fun e => (mapRepVert N embR c base e.1, mapRepVert N embR c base e.2)

/-- Edges of `J` emitted after processing the first `r` components `0, …, r - 1`. -/
def compactEdgesPrefix (C_R : Graph) (N : ℕ → List ℕ) (embR : ℕ → ℕ) (H_rep : ℕ → Graph)
    (r : ℕ) : List (ℕ × ℕ) :=
  C_R.edges ++ (List.range r).flatMap fun c =>
    mapRepEdges N embR c (privOff H_rep N C_R.n c) (H_rep c)

theorem compactEdgesPrefix_zero (C_R : Graph) (N : ℕ → List ℕ) (embR : ℕ → ℕ) (H_rep : ℕ → Graph) :
    compactEdgesPrefix C_R N embR H_rep 0 = C_R.edges := by
  simp [compactEdgesPrefix]

theorem compactEdgesPrefix_succ (C_R : Graph) (N : ℕ → List ℕ) (embR : ℕ → ℕ) (H_rep : ℕ → Graph)
    (r : ℕ) :
    compactEdgesPrefix C_R N embR H_rep (r + 1) =
      compactEdgesPrefix C_R N embR H_rep r ++
        mapRepEdges N embR r (privOff H_rep N C_R.n r) (H_rep r) := by
  simp [compactEdgesPrefix, List.range_succ, List.flatMap_append, List.append_assoc]

/-- The exact reduced graph `J` constructed by the word-RAM loop. -/
def compactGraph (C_R : Graph) (numC : ℕ) (N : ℕ → List ℕ) (embR : ℕ → ℕ)
    (H_rep : ℕ → Graph) : Graph where
  n := privOff H_rep N C_R.n numC
  edges := compactEdgesPrefix C_R N embR H_rep numC

/-- Main correctness bridge for the word-RAM algorithm of **Lemma 8.4**: if every component
`c < numC` is replaced by a simple graph `H_rep c` of order
`s_c ≤ (H_rep c).n ≤ compactOrderBound m k` preserving all terminal partitions on `Finset.range s_c`
and having either `IsPortClique` or `HasFullPrivateComp`, then `compactGraph C_R numC N embR H_rep`
admits a full `CompactionWitness G Ω k (compactOrderBound m k)`. -/
theorem compactGraph_witness {m : ℕ → ℕ} {G : Graph} (hG : G.IsValid)
    {Ω R : Finset ℕ} {k : ℕ} {M : List ℕ}
    (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ))
    (hLinked : IsLinkedBag G Ω R k)
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    {H_rep : ℕ → Graph}
    (hH_simple : ∀ c < numC, (H_rep c).IsSimple)
    (hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n)
    (hH_le : ∀ c < numC, (H_rep c).n ≤ compactOrderBound m k)
    (hH_tf : ∀ c < numC,
      terminalFolio (H_rep c) (Finset.range (N c).length) =
        terminalFolio (bucketPieceGraph G L N numC c) (Finset.range (N c).length))
    (hH_shape : ∀ c < numC,
      IsPortClique (H_rep c) (N c).length ∨ HasFullPrivateComp (H_rep c) (N c).length) :
    Nonempty (CompactionWitness G Ω k (compactOrderBound m k)
      (compactGraph (Wram.inducedGraph G M) numC N (Wram.subNewId (Wram.markPred M)) H_rep)) := by
  classical
  have hΩR : Ω ⊆ R := hLinked.1
  have hR_sub : R ⊆ Finset.range G.n := hLinked.2.1
  have hM_mem : ∀ v : ℕ, v < G.n ∧ M.getD v 0 ≠ 0 ↔ v ∈ R := by
    intro v
    have h := Set.ext_iff.mp hM_set v
    simpa [Wram.markSet, hM_len] using h
  let C_R : Graph := Wram.inducedGraph G M
  have hCR_valid : C_R.IsValid := Wram.inducedGraph_isValid hG M
  let embR : ℕ → ℕ := Wram.subNewId (Wram.markPred M)
  let origV : ℕ → ℕ := fun i => (Wram.inducedOrigV G M).getD i 0
  have hemb_lt : ∀ v ∈ R, embR v < C_R.n := fun v hv => by
    have h := (hM_mem v).mpr hv
    exact Wram.subNewId_lt h.1 (decide_eq_true h.2)
  have horig_mem : ∀ i < C_R.n, origV i ∈ R := fun i hi => by
    have h := Wram.subOrigV_getD_lt_and_pred hi
    exact (hM_mem _).mp ⟨h.1, of_decide_eq_true h.2⟩
  have hemb_orig : ∀ i < C_R.n, embR (origV i) = i := fun i hi =>
    Wram.subNewId_subOrigV_getD hi
  have horig_emb : ∀ v ∈ R, origV (embR v) = v := fun v hv => by
    have h := (hM_mem v).mpr hv
    exact Wram.subOrigV_getD_subNewId h.1 (decide_eq_true h.2)
  have hCR_adj : ∀ u < C_R.n, ∀ v < C_R.n, C_R.adj.Adj u v ↔ G.adj.Adj (origV u) (origV v) :=
    fun _ hu _ hv => Wram.inducedGraph_adj_iff hG M hu hv
  have ⟨hL_len, hnumC_le, hLX, hLnotX, hLreach, hLsurj, _, hN⟩ := hComp
  -- Terminals and original pieces indexed by `c : Fin numC`.
  let ports (c : Fin numC) : Finset ℕ := (N c.1).toFinset
  have hports_sub : ∀ c : Fin numC, ports c ⊆ R := fun c p hp =>
    ((hN c.1 c.2).2 p).mp (List.mem_toFinset.mp hp) |>.2.1
  have hports_card : ∀ c : Fin numC, (ports c).card = (N c.1).length := fun c =>
    List.toFinset_card_of_nodup (hN c.1 c.2).1
  have hports_lt : ∀ c : Fin numC, (ports c).card < k := by
    intro c
    obtain ⟨w, hw_lt, hwR, hLw⟩ := hLsurj c.1 c.2
    have hsub : ports c ⊆ omittedCompNbrs G R w := by
      intro p hp
      obtain ⟨_, hpR, u, hu_lt, huR, hLu, hadj⟩ := ((hN c.1 c.2).2 p).mp (List.mem_toFinset.mp hp)
      rw [mem_omittedCompNbrs_iff ⟨hw_lt, hwR⟩]
      exact ⟨hpR, u, ⟨hu_lt, huR⟩, (hLreach w hw_lt hwR u hu_lt huR).mp (hLw.trans hLu.symm), hadj⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (hLinked.2.2.1 w hw_lt hwR)
  let Vc (c : Fin numC) : List ℕ := pieceVerts L G.n numC c.1
  have hNV_disj : ∀ c : Fin numC, List.Disjoint (N c.1) (Vc c) := by
    intro c v hvN hvV
    have hvR : v ∈ R := ((hN c.1 c.2).2 v).mp hvN |>.2.1
    have hV := (mem_pieceVerts_iff L G.n numC c.2).mp hvV
    rw [hLX v hV.1 hvR] at hV; wr_omega
  have hNV_nd : ∀ c : Fin numC, (N c.1 ++ Vc c).Nodup := fun c =>
    List.nodup_append.mpr ⟨(hN c.1 c.2).1, pieceVerts_nodup L G.n numC c.2,
      fun a ha b hb hEq => hNV_disj c (hEq ▸ ha) hb⟩
  let P_orig (c : Fin numC) : Piece (ports c) :=
    { graph := compPieceGraph G (N c.1) (Vc c)
      portVert := fun p => (N c.1 ++ Vc c).idxOf p
      valid := compPieceGraph_isValid
      portVert_lt := fun p hp =>
        List.idxOf_lt_length_of_mem (List.mem_append_left _ (List.mem_toFinset.mp hp))
      portVert_inj := fun p₁ hp₁ p₂ hp₂ hEq => by
        have h1 : p₁ ∈ N c.1 ++ Vc c := List.mem_append_left _ (List.mem_toFinset.mp hp₁)
        have h2 : p₂ ∈ N c.1 ++ Vc c := List.mem_append_left _ (List.mem_toFinset.mp hp₂)
        have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h1)
        have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h2)
        rw [← g1, ← g2]; simp [hEq] }
  have hPorig_pv_lt : ∀ c : Fin numC, ∀ p ∈ ports c, (P_orig c).portVert p < (N c.1).length := by
    intro c p hp
    have hpN : p ∈ N c.1 := List.mem_toFinset.mp hp
    change (N c.1 ++ Vc c).idxOf p < (N c.1).length
    rw [List.idxOf_append_of_mem hpN]
    exact List.idxOf_lt_length_of_mem hpN
  have hPorig_idx : ∀ c : Fin numC, ∀ i < (N c.1).length,
      (N c.1).getD i 0 ∈ ports c ∧ (P_orig c).portVert ((N c.1).getD i 0) = i := by
    intro c i hi
    have hiNV : i < (N c.1 ++ Vc c).length := by simp; wr_omega
    have hget : (N c.1).getD i 0 = (N c.1 ++ Vc c)[i]'hiNV := by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]
    refine ⟨List.mem_toFinset.mpr (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi), ?_⟩
    change (N c.1 ++ Vc c).idxOf ((N c.1).getD i 0) = i
    rw [hget]
    exact List.Nodup.idxOf_getElem (hNV_nd c) i hiNV
  -- Verify `A_orig : Assembly G (inducedContext G R) ports P_orig`.
  have A_orig : Assembly G (inducedContext G R) ports P_orig :=
    { ports_subset := hports_sub
      ctx_lt := fun v hv => Finset.mem_range.mp (hR_sub hv)
      emb := fun c v => (N c.1 ++ Vc c).getD v 0
      emb_lt := fun c v hv => by
        have hv' : v < (N c.1 ++ Vc c).length := hv
        rw [List.getD_eq_getElem _ _ hv']
        rcases List.mem_append.mp (List.getElem_mem hv') with h1 | h2
        · exact (((hN c.1 c.2).2 _).mp h1).1
        · exact ((mem_pieceVerts_iff L G.n numC c.2).mp h2).1
      emb_inj := fun c u hu v hv hEq => by
        have hu' : u < (N c.1 ++ Vc c).length := hu
        have hv' : v < (N c.1 ++ Vc c).length := hv
        dsimp only at hEq
        rw [List.getD_eq_getElem _ _ hu', List.getD_eq_getElem _ _ hv'] at hEq
        exact (List.Nodup.getElem_inj_iff (hNV_nd c)).mp hEq
      emb_port := fun c p hp =>
        getD_idxOf_of_mem (List.mem_append_left _ (List.mem_toFinset.mp hp))
      emb_mem_ctx := fun c v hv => by
        have hv' : v < (N c.1 ++ Vc c).length := hv
        rw [List.getD_eq_getElem _ _ hv']
        constructor
        · intro hvR
          rcases List.mem_append.mp (List.getElem_mem hv') with h1 | h2
          · exact ⟨_, List.mem_toFinset.mpr h1, List.Nodup.idxOf_getElem (hNV_nd c) v hv'⟩
          · have hV := (mem_pieceVerts_iff L G.n numC c.2).mp h2
            rw [hLX _ hV.1 hvR] at hV; wr_omega
        · rintro ⟨p, hp, rfl⟩
          have hp_mem : p ∈ N c.1 ++ Vc c := List.mem_append_left _ (List.mem_toFinset.mp hp)
          change (N c.1 ++ Vc c)[(N c.1 ++ Vc c).idxOf p]'hv' ∈ R
          rw [List.getElem_idxOf]; exact hports_sub c hp
      private_disjoint := fun c₁ c₂ hne u hu v hv hEq => by
        by_contra hnotR
        have hu' : u < (N c₁.1 ++ Vc c₁).length := hu
        have hv' : v < (N c₂.1 ++ Vc c₂).length := hv
        rw [List.getD_eq_getElem _ _ hu', List.getD_eq_getElem _ _ hv'] at hEq
        rw [List.getD_eq_getElem _ _ hu'] at hnotR
        rcases List.mem_append.mp (List.getElem_mem hu') with h1 | h2
        · exact hnotR (hports_sub c₁ (List.mem_toFinset.mpr h1))
        · rcases List.mem_append.mp (List.getElem_mem hv') with h3 | h4
          · exact hnotR (hEq ▸ hports_sub c₂ (List.mem_toFinset.mpr h3))
          · have hL1 := ((mem_pieceVerts_iff L G.n numC c₁.2).mp h2).2
            have hL2 := ((mem_pieceVerts_iff L G.n numC c₂.2).mp h4).2
            rw [hEq] at hL1
            exact hne (Fin.ext (hL1.symm.trans hL2))
      vert_cover := fun w hw => by
        by_cases hwR : w ∈ R
        · exact Or.inl hwR
        · right
          have hLw : L.getD w 0 < numC := hLnotX w hw hwR
          let c : Fin numC := ⟨L.getD w 0, hLw⟩
          have hwV : w ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLw).mpr ⟨hw, rfl⟩
          have hw_mem : w ∈ N c.1 ++ Vc c := List.mem_append_right _ hwV
          exact ⟨c, (N c.1 ++ Vc c).idxOf w, List.idxOf_lt_length_of_mem hw_mem,
            getD_idxOf_of_mem hw_mem⟩
      adj_iff := fun u v => by
        constructor
        · intro hadj
          have hu_lt := (hG.adj_lt hadj).1
          have hv_lt := (hG.adj_lt hadj).2
          by_cases huR : u ∈ R <;> by_cases hvR : v ∈ R
          · exact Or.inl ⟨huR, hvR, hadj⟩
          · right
            have hLv : L.getD v 0 < numC := hLnotX v hv_lt hvR
            let c : Fin numC := ⟨L.getD v 0, hLv⟩
            have hvV : v ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLv).mpr ⟨hv_lt, rfl⟩
            have huN : u ∈ N c.1 := ((hN c.1 c.2).2 u).mpr ⟨hu_lt, huR, v, hv_lt, hvR, rfl, G.adj.adj_symm hadj⟩
            have hu_mem : u ∈ N c.1 ++ Vc c := List.mem_append_left _ huN
            have hv_mem : v ∈ N c.1 ++ Vc c := List.mem_append_right _ hvV
            refine ⟨c, _, List.idxOf_lt_length_of_mem hu_mem, _, List.idxOf_lt_length_of_mem hv_mem,
              ?_, getD_idxOf_of_mem hu_mem, getD_idxOf_of_mem hv_mem⟩
            rw [compPieceGraph_adj_iff (hNV_nd c) (List.idxOf_lt_length_of_mem hu_mem)
              (List.idxOf_lt_length_of_mem hv_mem)]
            simp only [List.getElem_idxOf]
            exact ⟨Or.inr hvV, hadj⟩
          · right
            have hLu : L.getD u 0 < numC := hLnotX u hu_lt huR
            let c : Fin numC := ⟨L.getD u 0, hLu⟩
            have huV : u ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLu).mpr ⟨hu_lt, rfl⟩
            have hvN : v ∈ N c.1 := ((hN c.1 c.2).2 v).mpr ⟨hv_lt, hvR, u, hu_lt, huR, rfl, hadj⟩
            have hu_mem : u ∈ N c.1 ++ Vc c := List.mem_append_right _ huV
            have hv_mem : v ∈ N c.1 ++ Vc c := List.mem_append_left _ hvN
            refine ⟨c, _, List.idxOf_lt_length_of_mem hu_mem, _, List.idxOf_lt_length_of_mem hv_mem,
              ?_, getD_idxOf_of_mem hu_mem, getD_idxOf_of_mem hv_mem⟩
            rw [compPieceGraph_adj_iff (hNV_nd c) (List.idxOf_lt_length_of_mem hu_mem)
              (List.idxOf_lt_length_of_mem hv_mem)]
            simp only [List.getElem_idxOf]
            exact ⟨Or.inl huV, hadj⟩
          · right
            have hLu : L.getD u 0 < numC := hLnotX u hu_lt huR
            let c : Fin numC := ⟨L.getD u 0, hLu⟩
            have hLv_eq : L.getD v 0 = L.getD u 0 :=
              ((hLreach u hu_lt huR v hv_lt hvR).mpr (SimpleGraph.Adj.reachable hadj)).symm
            have huV : u ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLu).mpr ⟨hu_lt, rfl⟩
            have hvV : v ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLu).mpr ⟨hv_lt, hLv_eq⟩
            have hu_mem : u ∈ N c.1 ++ Vc c := List.mem_append_right _ huV
            have hv_mem : v ∈ N c.1 ++ Vc c := List.mem_append_right _ hvV
            refine ⟨c, _, List.idxOf_lt_length_of_mem hu_mem, _, List.idxOf_lt_length_of_mem hv_mem,
              ?_, getD_idxOf_of_mem hu_mem, getD_idxOf_of_mem hv_mem⟩
            rw [compPieceGraph_adj_iff (hNV_nd c) (List.idxOf_lt_length_of_mem hu_mem)
              (List.idxOf_lt_length_of_mem hv_mem)]
            simp only [List.getElem_idxOf]
            exact ⟨Or.inl huV, hadj⟩
        · rintro (⟨_, _, hadj⟩ | ⟨c, a, ha, b, hb, hab, rfl, rfl⟩)
          · exact hadj
          · have ha' : a < (N c.1 ++ Vc c).length := ha
            have hb' : b < (N c.1 ++ Vc c).length := hb
            rw [compPieceGraph_adj_iff (hNV_nd c) ha' hb'] at hab
            rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb']
            exact hab.2 }
  -- Replacement pieces `P_new c` and direct `Assembly` for `J := compactGraph ...`.
  let P_new (c : Fin numC) : Piece ((ports c).image embR) :=
    { graph := H_rep c.1
      portVert := fun q => (P_orig c).portVert (origV q)
      valid := (hH_simple c.1 c.2).1
      portVert_lt := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        rw [horig_emb p (hports_sub c hp)]
        exact lt_of_lt_of_le (hPorig_pv_lt c p hp) (hH_ge c.1 c.2)
      portVert_inj := (reindexPiece (fun v hv => horig_emb v (hports_sub c hv)) (P_orig c)).portVert_inj }
  let J : Graph := compactGraph C_R numC N embR H_rep
  have hemb_lt_J : ∀ (c : Fin numC) (v : ℕ), v < (H_rep c.1).n →
      mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) v < J.n := by
    intro c v hv
    unfold mapRepVert
    split_ifs with hlt
    · have hp : (N c.1).getD v 0 ∈ ports c := (hPorig_idx c v hlt).1
      exact lt_of_lt_of_le (hemb_lt _ (hports_sub c hp)) (base_le_privOff H_rep N C_R.n numC)
    · have h1 : privOff H_rep N C_R.n c.1 + (v - (N c.1).length) < privOff H_rep N C_R.n (c.1 + 1) := by
        simp only [privOff]; wr_omega
      exact lt_of_lt_of_le h1 (privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt c.2))
  have hJ_valid : J.IsValid := by
    intro e he
    simp only [J, compactGraph, compactEdgesPrefix, List.mem_append, List.mem_flatMap,
      List.mem_range] at he
    rcases he with heCR | ⟨c, hc, heH⟩
    · have hlt := hCR_valid e heCR
      exact ⟨lt_of_lt_of_le hlt.1 (base_le_privOff H_rep N C_R.n numC),
        lt_of_lt_of_le hlt.2 (base_le_privOff H_rep N C_R.n numC)⟩
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp heH
      have hlt := (hH_simple c hc).1 e₀ he₀
      exact ⟨hemb_lt_J ⟨c, hc⟩ e₀.1 hlt.1, hemb_lt_J ⟨c, hc⟩ e₀.2 hlt.2⟩
  have A_new : Assembly J (Context.ofGraph C_R hCR_valid) (fun c => (ports c).image embR) P_new :=
    { ports_subset := fun c q hq => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_range.mpr (hemb_lt p (hports_sub c hp))
      ctx_lt := fun v hv => lt_of_lt_of_le (Finset.mem_range.mp hv) (base_le_privOff H_rep N C_R.n numC)
      emb := fun c v => mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) v
      emb_lt := hemb_lt_J
      emb_inj := fun c u hu v hv hEq => by
        dsimp only [mapRepVert] at hEq
        split_ifs at hEq with hu_lt hv_lt hv_lt
        · have hpu := (hPorig_idx c u hu_lt).1
          have hpv := (hPorig_idx c v hv_lt).1
          have horig_eq := congrArg origV hEq
          rw [horig_emb _ (hports_sub c hpu), horig_emb _ (hports_sub c hpv)] at horig_eq
          have h1 := (hPorig_idx c u hu_lt).2
          have h2 := (hPorig_idx c v hv_lt).2
          rw [horig_eq] at h1; exact h1.symm.trans h2
        · have hpu := (hPorig_idx c u hu_lt).1
          have h1 := hemb_lt _ (hports_sub c hpu)
          have h2 := base_le_privOff H_rep N C_R.n c.1
          wr_omega
        · have hpv := (hPorig_idx c v hv_lt).1
          have h1 := hemb_lt _ (hports_sub c hpv)
          have h2 := base_le_privOff H_rep N C_R.n c.1
          wr_omega
        · wr_omega
      emb_port := fun c q hq => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hpv : (P_new c).portVert (embR p) = (P_orig c).portVert p := by
          change (P_orig c).portVert (origV (embR p)) = _
          rw [horig_emb p (hports_sub c hp)]
        rw [hpv]
        have hlt : (P_orig c).portVert p < (N c.1).length := hPorig_pv_lt c p hp
        dsimp only [mapRepVert]
        simp only [hlt, ↓reduceIte]
        have hget : (N c.1).getD ((P_orig c).portVert p) 0 = p := by
          have hpN : p ∈ N c.1 := List.mem_toFinset.mp hp
          have hidx : (P_orig c).portVert p = (N c.1).idxOf p := by
            change (N c.1 ++ Vc c).idxOf p = (N c.1).idxOf p
            exact List.idxOf_append_of_mem hpN
          rw [hidx]; exact getD_idxOf_of_mem hpN
        rw [hget]
      emb_mem_ctx := fun c v hv => by
        dsimp only [mapRepVert, Context.ofGraph]
        simp only [Finset.mem_range]
        split_ifs with hv_lt
        · have hp := (hPorig_idx c v hv_lt).1
          constructor
          · intro _
            refine ⟨embR ((N c.1).getD v 0), Finset.mem_image.mpr ⟨_, hp, rfl⟩, ?_⟩
            change (P_orig c).portVert (origV (embR _)) = v
            rw [horig_emb _ (hports_sub c hp), (hPorig_idx c v hv_lt).2]
          · intro _; exact hemb_lt _ (hports_sub c hp)
        · constructor
          · intro hlt; have := base_le_privOff H_rep N C_R.n c.1; wr_omega
          · rintro ⟨q, hq, rfl⟩
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            have hlt : (P_new c).portVert (embR p) < (N c.1).length := by
              change (P_orig c).portVert (origV (embR p)) < _
              rw [horig_emb p (hports_sub c hp)]
              exact hPorig_pv_lt c p hp
            exact absurd hlt hv_lt
      private_disjoint := fun c₁ c₂ hne u hu v hv hEq => by
        change u < (H_rep c₁.1).n at hu
        change v < (H_rep c₂.1).n at hv
        dsimp only [mapRepVert, Context.ofGraph] at hEq ⊢
        simp only [Finset.mem_range]
        by_cases hu_lt : u < (N c₁.1).length <;> by_cases hv_lt : v < (N c₂.1).length
        · simp only [hu_lt, ↓reduceIte]
          exact hemb_lt _ (hports_sub c₁ (hPorig_idx c₁ u hu_lt).1)
        · simp only [hu_lt, ↓reduceIte]
          exact hemb_lt _ (hports_sub c₁ (hPorig_idx c₁ u hu_lt).1)
        · simp only [hu_lt, hv_lt, ↓reduceIte] at hEq
          have h1 := hemb_lt _ (hports_sub c₂ (hPorig_idx c₂ v hv_lt).1)
          have h2 := base_le_privOff H_rep N C_R.n c₁.1
          wr_omega
        · exfalso
          simp only [hu_lt, hv_lt, ↓reduceIte] at hEq
          have hne_val : c₁.1 ≠ c₂.1 := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have h1 : privOff H_rep N C_R.n c₁.1 + (u - (N c₁.1).length) <
                privOff H_rep N C_R.n (c₁.1 + 1) := by simp only [privOff]; wr_omega
            have h2 := privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt hlt)
            rw [Nat.succ_eq_add_one] at h2
            wr_omega
          · have h1 : privOff H_rep N C_R.n c₂.1 + (v - (N c₂.1).length) <
                privOff H_rep N C_R.n (c₂.1 + 1) := by simp only [privOff]; wr_omega
            have h2 := privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt hgt)
            rw [Nat.succ_eq_add_one] at h2
            wr_omega
      vert_cover := fun w hw => by
        by_cases hwCR : w < C_R.n
        · exact Or.inl (Finset.mem_range.mpr hwCR)
        · right
          -- Find the unique `c < numC` with `privOff c ≤ w < privOff (c + 1)`.
          have hfind : ∀ m ≤ numC, C_R.n ≤ w → w < privOff H_rep N C_R.n m →
              ∃ c : Fin numC, privOff H_rep N C_R.n c.1 ≤ w ∧
                w < privOff H_rep N C_R.n (c.1 + 1) := by
            intro m hm hw_ge hw_lt
            induction m with
            | zero => simp [privOff] at hw_lt; wr_omega
            | succ r ih =>
              by_cases hwr : w < privOff H_rep N C_R.n r
              · exact ih (by wr_omega) hwr
              · exact ⟨⟨r, by wr_omega⟩, by dsimp only; wr_omega, by simpa using hw_lt⟩
          obtain ⟨c, hc_le, hc_lt⟩ := hfind numC le_rfl (by wr_omega) hw
          let v := (N c.1).length + (w - privOff H_rep N C_R.n c.1)
          have hv_lt : v < (H_rep c.1).n := by simp only [privOff] at hc_lt; wr_omega
          refine ⟨c, v, hv_lt, ?_⟩
          dsimp only [mapRepVert]
          have hnot : ¬ v < (N c.1).length := by wr_omega
          simp only [hnot, ↓reduceIte]; wr_omega
      adj_iff := fun u v => by
        constructor
        · rintro ⟨hne, e, he, hjoin⟩
          simp only [J, compactGraph, compactEdgesPrefix, List.mem_append, List.mem_flatMap,
            List.mem_range] at he
          rcases he with heCR | ⟨c, hc, heH⟩
          · exact Or.inl ⟨hne, e, heCR, hjoin⟩
          · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp heH
            have hlt := (hH_simple c hc).1 e₀ he₀
            have hne₀ : e₀.1 ≠ e₀.2 := (hH_simple c hc).2.1 e₀ he₀
            right
            rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨⟨c, hc⟩, e₀.1, hlt.1, e₀.2, hlt.2, ⟨hne₀, e₀, he₀, Or.inl ⟨rfl, rfl⟩⟩, h1, h2⟩
            · exact ⟨⟨c, hc⟩, e₀.2, hlt.2, e₀.1, hlt.1, ⟨hne₀.symm, e₀, he₀, Or.inr ⟨rfl, rfl⟩⟩, h2, h1⟩
        · rintro (hadjCR | ⟨c, a, ha, b, hb, hab, rfl, rfl⟩)
          · obtain ⟨hne, e, heCR, hjoin⟩ := hadjCR
            exact ⟨hne, e, List.mem_append_left _ heCR, hjoin⟩
          · obtain ⟨hne₀, e₀, he₀, hjoin⟩ := hab
            have hlt := (hH_simple c.1 c.2).1 e₀ he₀
            have hne_emb : mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) a ≠
                mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) b := by
              intro hEq
              have hEq' : a = b := by
                dsimp only [mapRepVert] at hEq
                split_ifs at hEq with ha_lt hb_lt hb_lt
                · have hpa := (hPorig_idx c a ha_lt).1
                  have hpb := (hPorig_idx c b hb_lt).1
                  have horig_eq := congrArg origV hEq
                  rw [horig_emb _ (hports_sub c hpa), horig_emb _ (hports_sub c hpb)] at horig_eq
                  have h1 := (hPorig_idx c a ha_lt).2
                  have h2 := (hPorig_idx c b hb_lt).2
                  rw [horig_eq] at h1; exact h1.symm.trans h2
                · have := hemb_lt _ (hports_sub c (hPorig_idx c a ha_lt).1)
                  have := base_le_privOff H_rep N C_R.n c.1; wr_omega
                · have := hemb_lt _ (hports_sub c (hPorig_idx c b hb_lt).1)
                  have := base_le_privOff H_rep N C_R.n c.1; wr_omega
                · wr_omega
              exact hne₀ hEq'
            refine ⟨hne_emb, (mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) e₀.1,
                mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) e₀.2), ?_, ?_⟩
            · simp only [J, compactGraph, compactEdgesPrefix, List.mem_append, List.mem_flatMap,
                List.mem_range, mapRepEdges, List.mem_map]
              exact Or.inr ⟨c.1, c.2, e₀, he₀, rfl⟩
            · rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩ }
  have hrep_pv_range : ∀ c : Fin numC,
      ((ports c).image embR).image (P_new c).portVert = Finset.range (ports c).card := by
    intro c; rw [hports_card c]; ext i
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
      change (P_orig c).portVert (origV (embR p)) < (N c.1).length
      rw [horig_emb p (hports_sub c hp)]
      exact hPorig_pv_lt c p hp
    · intro hi
      obtain ⟨hp_mem, hp_pv⟩ := hPorig_idx c i hi
      refine ⟨embR ((N c.1).getD i 0), ⟨_, hp_mem, rfl⟩, ?_⟩
      change (P_orig c).portVert (origV (embR _)) = i
      rw [horig_emb _ (hports_sub c hp_mem), hp_pv]
  have hrep_term : ∀ c : Fin numC,
      (P_new c).terminalFolio =
        (reindexPiece (fun v hv => horig_emb v (hports_sub c hv)) (P_orig c)).terminalFolio := by
    intro c
    simp only [Piece.terminalFolio, terminalFolioVia_eq_iff]
    intro Rrow hRrow
    have htfc := hH_tf c.1 c.2
    rw [bucketPieceGraph_eq_compPieceGraph hG hComp c.2, terminalFolio_eq_iff] at htfc
    let R' : Row (Finset.range (N c.1).length) :=
      { n := Rrow.n
        graph := Rrow.graph
        label := fun u => (Rrow.label u).image (P_new c).portVert
        label_subset := fun u i hi => by
          rw [← hports_card c, ← hrep_pv_range c]
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_image.mpr ⟨q, Rrow.label_subset u hq, rfl⟩
        label_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]
          intro i hiu hiv
          obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hiu
          obtain ⟨q₂, hq₂, hEq⟩ := Finset.mem_image.mp hiv
          have := (P_new c).portVert_inj (Rrow.label_subset v hq₂) (Rrow.label_subset u hq₁) hEq
          subst this
          exact Finset.disjoint_left.mp (Rrow.label_disjoint u v huv) hq₁ hq₂ }
    have hR'_tp : R'.IsTerminalPartition := by
      refine ⟨hRrow.1, ?_⟩
      have : R'.detail = Rrow.detail := by unfold Row.detail; congr 1; ext u; simp [R']
      rw [this, hRrow.2]
    have hrange_eq : ((ports c).image embR).image (P_new c).portVert = Finset.range (N c.1).length := by
      rw [hrep_pv_range c, hports_card c]
    have h1 : (Rrow.map (P_new c).portVert (P_new c).portVert_inj).HasModel (H_rep c.1) ↔
        R'.HasModel (H_rep c.1) := by
      constructor <;> rintro ⟨Mrow⟩
      · exact ⟨{
          branch := Mrow.branch, branch_subset := Mrow.branch_subset,
          branch_connected := Mrow.branch_connected, branch_disjoint := Mrow.branch_disjoint,
          branch_inter_names := fun u =>
            (congrArg (Mrow.branch u ∩ ·) hrange_eq.symm).trans (Mrow.branch_inter_names u),
          has_join := Mrow.has_join }⟩
      · exact ⟨{
          branch := Mrow.branch, branch_subset := Mrow.branch_subset,
          branch_connected := Mrow.branch_connected, branch_disjoint := Mrow.branch_disjoint,
          branch_inter_names := fun u =>
            (congrArg (Mrow.branch u ∩ ·) hrange_eq).trans (Mrow.branch_inter_names u),
          has_join := Mrow.has_join }⟩
    have h2 : (Rrow.map (reindexPiece (fun v hv => horig_emb v (hports_sub c hv)) (P_orig c)).portVert
        (reindexPiece (fun v hv => horig_emb v (hports_sub c hv)) (P_orig c)).portVert_inj).HasModel
        (P_orig c).graph ↔ R'.HasModel (P_orig c).graph := by
      constructor <;> rintro ⟨Mrow⟩
      · exact ⟨{
          branch := Mrow.branch, branch_subset := Mrow.branch_subset,
          branch_connected := Mrow.branch_connected, branch_disjoint := Mrow.branch_disjoint,
          branch_inter_names := fun u =>
            (congrArg (Mrow.branch u ∩ ·) hrange_eq.symm).trans (Mrow.branch_inter_names u),
          has_join := Mrow.has_join }⟩
      · exact ⟨{
          branch := Mrow.branch, branch_subset := Mrow.branch_subset,
          branch_connected := Mrow.branch_connected, branch_disjoint := Mrow.branch_disjoint,
          branch_inter_names := fun u =>
            (congrArg (Mrow.branch u ∩ ·) hrange_eq).trans (Mrow.branch_inter_names u),
          has_join := Mrow.has_join }⟩
    change (Rrow.map (P_new c).portVert (P_new c).portVert_inj).HasModel (H_rep c.1) ↔
      (Rrow.map (reindexPiece (fun v hv => horig_emb v (hports_sub c hv)) (P_orig c)).portVert
        (reindexPiece (fun v hv => horig_emb v (hports_sub c hv)) (P_orig c)).portVert_inj).HasModel
        (P_orig c).graph
    rw [h1, h2]
    exact htfc R' hR'_tp
  have hLinks : ∀ S : Finset ℕ, S ⊆ Finset.range C_R.n → S.card ≤ k →
      J.HasDisjointPaths S (Ω.image embR) S.card := by
    intro S hS hSk
    have hSorig_sub : S.image origV ⊆ R := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact horig_mem i (Finset.mem_range.mp (hS hi))
    exact hasDisjointPaths_of_compaction hG hCR_valid hΩR hR_sub
      hemb_lt horig_mem hemb_orig horig_emb hCR_adj hports_sub A_orig A_new hrep_term hS
      (hLinked.2.2.2 (S.image origV) hSorig_sub (le_trans Finset.card_image_le hSk))
  exact ⟨{
    R := R, hLinked := hLinked, J_valid := hJ_valid,
    C_R := C_R, C_R_valid := hCR_valid,
    embR := embR, origV := origV,
    embR_lt := hemb_lt, origV_mem := horig_mem,
    embR_origV := hemb_orig, origV_embR := horig_emb,
    C_R_adj_iff := hCR_adj,
    numC := numC, ports := ports,
    ports_sub := hports_sub, ports_card_lt := hports_lt,
    P_orig := P_orig, A_orig := A_orig,
    P_new := P_new, A_new := A_new,
    rep_simple := fun c => hH_simple c.1 c.2,
    rep_order_le := fun c => hH_le c.1 c.2,
    rep_portVert_range := hrep_pv_range,
    rep_term_eq := hrep_term,
    rep_shape := fun c => by rw [hports_card c]; exact hH_shape c.1 c.2,
    hLinks := hLinks }⟩

/-- Under `Wram.IsCompOff`, every component `c < numC` has connected private vertex set
`Finset.Ico (N c).length (bucketPieceGraph G L N numC c).n` adjacent to every terminal
`i < (N c).length`, and `bucketPieceGraph G L N numC c` is valid with
`(N c).length ≤ (bucketPieceGraph ...).n`. -/
theorem bucketPieceGraph_priv_conn_and_adj {G : Graph} (hG : G.IsValid) {X : Set ℕ} {numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G X numC L N) {c : ℕ} (hc : c < numC) :
    let P := bucketPieceGraph G L N numC c
    let s := (N c).length
    let Cidx : Finset ℕ := Finset.Ico s P.n
    P.IsValid ∧ s ≤ P.n ∧
    Cidx ⊆ Finset.range P.n \ Finset.range s ∧
    P.IsConnectedSet (Cidx : Set ℕ) ∧
    (∀ i < s, ∃ u ∈ Cidx, P.adj.Adj u i) := by
  have ⟨_, _, hLX, _, hLreach, hLsurj, _, hN⟩ := hComp
  have hPeq : bucketPieceGraph G L N numC c = compPieceGraph G (N c) (pieceVerts L G.n numC c) :=
    bucketPieceGraph_eq_compPieceGraph hG hComp hc
  rw [hPeq]
  wr_set s := (N c).length
  wr_set Vc := pieceVerts L G.n numC c
  wr_set verts := N c ++ Vc
  have hdisj : List.Disjoint (N c) Vc := by
    intro v hvN hvV
    have hvX : v ∈ X := ((hN c hc).2 v).mp hvN |>.2.1
    have hV := (mem_pieceVerts_iff L G.n numC hc).mp hvV
    rw [hLX v hV.1 hvX] at hV; wr_omega
  have hnd : verts.Nodup :=
    List.nodup_append.mpr ⟨(hN c hc).1, pieceVerts_nodup L G.n numC hc,
      fun a ha b hb hEq => hdisj (hEq ▸ ha) hb⟩
  have hsn : s ≤ (compPieceGraph G (N c) Vc).n := by
    change s ≤ verts.length; simp [verts, s]
  let Cidx : Finset ℕ := Finset.Ico s (compPieceGraph G (N c) Vc).n
  have hCsub : Cidx ⊆ Finset.range (compPieceGraph G (N c) Vc).n \ Finset.range s := by
    intro v hv; have h := Finset.mem_Ico.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr h.2, by simp; wr_omega⟩
  have hCconn : (compPieceGraph G (N c) Vc).IsConnectedSet (Cidx : Set ℕ) := by
    obtain ⟨w₀, hw₀_lt, hw₀X, hLw₀⟩ := hLsurj c hc
    have hw₀V : w₀ ∈ Vc := (mem_pieceVerts_iff L G.n numC hc).mpr ⟨hw₀_lt, hLw₀⟩
    have hi₀_lt : verts.idxOf w₀ < verts.length :=
      List.idxOf_lt_length_of_mem (List.mem_append_right _ hw₀V)
    have hi₀_ge : s ≤ verts.idxOf w₀ := by
      rw [List.idxOf_append_of_notMem (fun h => hdisj h hw₀V)]; wr_omega
    refine { preconnected := fun x y => ?_, nonempty := ⟨⟨verts.idxOf w₀, Finset.mem_Ico.mpr ⟨hi₀_ge, hi₀_lt⟩⟩⟩ }
    have hVelem : ∀ u : (Cidx : Set ℕ),
        verts[u.1]'(Finset.mem_Ico.mp u.2).2 < G.n ∧
        verts[u.1]'(Finset.mem_Ico.mp u.2).2 ∉ X ∧
        L.getD (verts[u.1]'(Finset.mem_Ico.mp u.2).2) 0 = c := by
      intro u
      have hu := Finset.mem_Ico.mp u.2
      have hu_lt : u.1 < s + Vc.length := by simpa [compPieceGraph, s] using hu.2
      have hget : verts[u.1]'hu.2 = Vc[u.1 - s]'(by wr_omega) :=
        List.getElem_append_right (as := N c) (bs := Vc) hu.1
      have hmemV : verts[u.1]'hu.2 ∈ Vc := hget ▸ List.getElem_mem _
      have hV := (mem_pieceVerts_iff L G.n numC hc).mp hmemV
      have hnotX : verts[u.1]'hu.2 ∉ X := fun hX => by rw [hLX _ hV.1 hX] at hV; wr_omega
      exact ⟨hV.1, hnotX, hV.2⟩
    have hxV := hVelem x
    have hyV := hVelem y
    obtain ⟨q⟩ := (hLreach _ hxV.1 hxV.2.1 _ hyV.1 hyV.2.1).mp (hxV.2.2.trans hyV.2.2.symm)
    have hmap : ∀ {a b : {w : ℕ // w < G.n ∧ w ∉ X}}
        (p : (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ X}).Walk a b)
        (hLa : L.getD a.1 0 = c),
        L.getD b.1 0 = c ∧
          have haC : verts.idxOf a.1 ∈ Cidx := by
            have hm : a.1 ∈ Vc := (mem_pieceVerts_iff L G.n numC hc).mpr ⟨a.2.1, hLa⟩
            exact Finset.mem_Ico.mpr ⟨by rw [List.idxOf_append_of_notMem (fun h => hdisj h hm)]; wr_omega,
              List.idxOf_lt_length_of_mem (List.mem_append_right _ hm)⟩
          have hbC : verts.idxOf b.1 ∈ Cidx := by
            have hLb : L.getD b.1 0 = c :=
              ((hLreach a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2).mpr p.reachable).symm.trans hLa
            have hm : b.1 ∈ Vc := (mem_pieceVerts_iff L G.n numC hc).mpr ⟨b.2.1, hLb⟩
            exact Finset.mem_Ico.mpr ⟨by rw [List.idxOf_append_of_notMem (fun h => hdisj h hm)]; wr_omega,
              List.idxOf_lt_length_of_mem (List.mem_append_right _ hm)⟩
          ((compPieceGraph G (N c) Vc).adj.induce (Cidx : Set ℕ)).Reachable
            ⟨verts.idxOf a.1, haC⟩ ⟨verts.idxOf b.1, hbC⟩ := by
      intro a b p hLa
      induction p with
      | nil => exact ⟨hLa, SimpleGraph.Reachable.refl _⟩
      | @cons u v d huv rest ih =>
        have hLv : L.getD v.1 0 = c :=
          ((hLreach u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2).mpr huv.reachable).symm.trans hLa
        obtain ⟨hLd, hrest⟩ := ih hLv
        refine ⟨hLd, ?_⟩
        have huV : u.1 ∈ Vc := (mem_pieceVerts_iff L G.n numC hc).mpr ⟨u.2.1, hLa⟩
        have hvV : v.1 ∈ Vc := (mem_pieceVerts_iff L G.n numC hc).mpr ⟨v.2.1, hLv⟩
        have hu_lt := List.idxOf_lt_length_of_mem (List.mem_append_right (N c) huV)
        have hv_lt := List.idxOf_lt_length_of_mem (List.mem_append_right (N c) hvV)
        have huC : verts.idxOf u.1 ∈ Cidx := Finset.mem_Ico.mpr
          ⟨by rw [List.idxOf_append_of_notMem (fun h => hdisj h huV)]; wr_omega, hu_lt⟩
        have hvC : verts.idxOf v.1 ∈ Cidx := Finset.mem_Ico.mpr
          ⟨by rw [List.idxOf_append_of_notMem (fun h => hdisj h hvV)]; wr_omega, hv_lt⟩
        have hstep : ((compPieceGraph G (N c) Vc).adj.induce (Cidx : Set ℕ)).Adj
            ⟨verts.idxOf u.1, huC⟩ ⟨verts.idxOf v.1, hvC⟩ := by
          change (compPieceGraph G (N c) Vc).adj.Adj (verts.idxOf u.1) (verts.idxOf v.1)
          rw [compPieceGraph_adj_iff hnd hu_lt hv_lt]
          simp only [List.getElem_idxOf]
          exact ⟨Or.inl huV, huv⟩
        exact hstep.reachable.trans hrest
    obtain ⟨_, hr⟩ := hmap q hxV.2.2
    have hx_eq : verts.idxOf (verts[x.1]'(Finset.mem_Ico.mp x.2).2) = x.1 :=
      List.Nodup.idxOf_getElem hnd x.1 (Finset.mem_Ico.mp x.2).2
    have hy_eq : verts.idxOf (verts[y.1]'(Finset.mem_Ico.mp y.2).2) = y.1 :=
      List.Nodup.idxOf_getElem hnd y.1 (Finset.mem_Ico.mp y.2).2
    have hx' : ∀ h, (⟨verts.idxOf (verts[x.1]'(Finset.mem_Ico.mp x.2).2), h⟩ : (Cidx : Set ℕ)) = x :=
      fun _ => Subtype.ext hx_eq
    have hy' : ∀ h, (⟨verts.idxOf (verts[y.1]'(Finset.mem_Ico.mp y.2).2), h⟩ : (Cidx : Set ℕ)) = y :=
      fun _ => Subtype.ext hy_eq
    simpa only [hx', hy'] using hr
  have hCadj : ∀ i < s, ∃ u ∈ Cidx, (compPieceGraph G (N c) Vc).adj.Adj u i := by
    intro i hi
    have hpN : (N c)[i]'hi ∈ N c := List.getElem_mem hi
    obtain ⟨_, _, w, hw_lt, _, hLw, hadj⟩ := ((hN c hc).2 _).mp hpN
    have hwV : w ∈ Vc := (mem_pieceVerts_iff L G.n numC hc).mpr ⟨hw_lt, hLw⟩
    have hw_lt' := List.idxOf_lt_length_of_mem (List.mem_append_right (N c) hwV)
    have hw_ge : s ≤ verts.idxOf w := by
      rw [List.idxOf_append_of_notMem (fun h => hdisj h hwV)]; wr_omega
    refine ⟨verts.idxOf w, Finset.mem_Ico.mpr ⟨hw_ge, hw_lt'⟩, ?_⟩
    rw [compPieceGraph_adj_iff hnd hw_lt' (by simp; wr_omega)]
    simp only [List.getElem_idxOf]
    rw [List.getElem_append_left hi]
    exact ⟨Or.inl hwV, hadj⟩
  exact ⟨compPieceGraph_isValid, hsn, hCsub, hCconn, hCadj⟩

end MinorDecomp

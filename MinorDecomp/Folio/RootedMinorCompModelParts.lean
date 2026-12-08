module

public import MinorDecomp.Folio.RootedMinorCompValAlgo
public import MinorDecomp.Folio.RootedMinorRealizeAlgo
public import MinorDecomp.Folio.GlueAlgo
public import MinorDecomp.Folio.TableOpsMath
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 14.1 Model-Mode Component-Loop Parts (`RootedMinorCompModelParts`)

Provides the pure realization/cost bridge lemmas and the four small Word-RAM sub-procedures
forming one component iteration of Lemma 14.1 in model mode (`a ≥ 1`, any `d`):

1. Pure bridge lemmas:
   - `concreteRow_n_le`, `concreteRow_m_le`, `isFolioTable_length_le`: uniform bounds on every
     row and on the number of entries in any valid `IsFolioTable`.
   - `extractFolioVecCost_le_bound`: bounds `extractFolioVecCost s d (.inr entries)` purely by a
     computable function of `(s, d)`.
   - `matchesFolio_iff_folio_range_eq` and `exists_realizing_simple_of_kps613`: connects
     `realizeFromSrcProg` (with `srcMode = 1`, `checkAdj = 0`) to `folio H (Finset.range s) d =
     folio P (Finset.range s) d` and `[KPS, Lemma 6.13]`.
2. Word-RAM sub-procedures using a 22-word pointer table `arrs`:
   - `rmModOneRecProg`: builds `(P_c, List.range s)`, calls `recFullP`, copies `encodeFolioTable
     entries_c` into `tblData` and records `tblOff[c]`.
   - `rmModOneRealProg`: calls `realizeFromSrcProg` on `(P_c, List.range s, entries_c)` to obtain
     a bounded simple replacement `H_c` at `hPtr`, collapsing `[hp, hPtr)`.
   - `rmModOneGlueAProg`: updates `repN`, `repPrivOff`, `vOwner`, `outE`, `eSup`, `eLocU`,
     `eLocV`, and `stPtr[0..1]`.
   - `rmModOneGlueBProg`: updates `origVOff`, `portsData`, `origVData`, and `stPtr[3..4]`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

private lemma pure_eq_one' {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  simp [h]

private lemma free_le_gc (a n : ℕ) : Assn.free a n ≤ Assn.gc :=
  (Assn.noDebt_list a (List.replicate n 0)).le_gc

private lemma offsets_getElem_start'' (n : ℕ) (G : ℕ → List ℕ) {c : ℕ} (hc : c < n) :
    (offsets n G)[c]'(by rw [length_offsets]; wr_omega) = start G c ∧
    (offsets n G)[c + 1]'(by rw [length_offsets]; wr_omega) = start G c + (G c).length := by
  have h1 : (offsets n G)[c]'(by rw [length_offsets]; wr_omega) = start G c := by
    simp [offsets, List.getElem_map, List.getElem_range]
  have h2 : (offsets n G)[c + 1]'(by rw [length_offsets]; wr_omega) = start G (c + 1) := by
    simp [offsets, List.getElem_map, List.getElem_range]
  rw [start_succ] at h2
  exact ⟨h1, h2⟩

private lemma padList_split_append {cap : ℕ} {pref : List ℕ} {k : ℕ}
    (h : pref.length + k ≤ cap) :
    Wram.padList cap pref = pref ++ List.replicate k 0 ++ List.replicate (cap - (pref.length + k)) 0 := by
  unfold Wram.padList
  rw [List.append_assoc, ← List.replicate_add]
  congr 2; wr_omega

/-! ## Section 1: Pure folio-table bounds and realization bridge -/

theorem concreteRow_n_le {s d : ℕ} {R : ConcreteRow}
    (hR : R.IsValid s) (hdet : R.detail ≤ d) : R.graph.n ≤ s + d := by
  classical
  let nonEmpty := (Finset.range R.graph.n).filter fun u => R.labels.getD u [] ≠ []
  let empty := (Finset.range R.graph.n).filter fun u => R.labels.getD u [] = []
  have hpart : nonEmpty.card + empty.card = R.graph.n := by
    have hdisj : Disjoint nonEmpty empty := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : nonEmpty ∪ empty = Finset.range R.graph.n := by
      ext u; simp only [nonEmpty, empty, Finset.mem_union, Finset.mem_filter]
      by_cases h : R.labels.getD u [] = [] <;> simp_all
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hempty : empty.card ≤ d := by
    have heq : empty = ((List.range R.graph.n).filter fun u => (R.labels.getD u []).isEmpty).toFinset := by
      ext u; simp only [empty, Finset.mem_filter, Finset.mem_range, List.mem_toFinset,
        List.mem_filter, List.mem_range, List.isEmpty_iff]
    rw [heq, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    exact hdet
  have hnonEmpty : nonEmpty.card ≤ s := by
    have hex : ∀ u ∈ nonEmpty, ∃ x ∈ R.labels.getD u [], x < s := fun u hu => by
      have hu' := Finset.mem_filter.mp hu
      have hlt : u < R.graph.n := Finset.mem_range.mp hu'.1
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hu'.2
      exact ⟨x, hx, (hR.2.2.1 u hlt).2 x hx⟩
    choose f hf_mem hf_lt using fun u (hu : u ∈ nonEmpty) => hex u hu
    have hinj : ∀ u₁ (h1 : u₁ ∈ nonEmpty) u₂ (h2 : u₂ ∈ nonEmpty), f u₁ h1 = f u₂ h2 → u₁ = u₂ := by
      intro u₁ h1 u₂ h2 heq
      by_contra hne
      have hlt1 : u₁ < R.graph.n := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have hlt2 : u₂ < R.graph.n := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      have hdisj := hR.2.2.2 u₁ hlt1 u₂ hlt2 hne
      exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr (hf_mem u₁ h1))
        (heq ▸ List.mem_toFinset.mpr (hf_mem u₂ h2))
    have hcard_le : nonEmpty.attach.card ≤ (Finset.range s).card := by
      refine Finset.card_le_card_of_injOn (fun u => f u.1 u.2)
        (fun u _ => Finset.mem_range.mpr (hf_lt u.1 u.2))
        (fun u₁ _ u₂ _ h => Subtype.ext (hinj u₁.1 u₁.2 u₂.1 u₂.2 h))
    simpa only [Finset.card_attach, Finset.card_range] using hcard_le
  wr_omega

theorem concreteRow_m_le {s d : ℕ} {R : ConcreteRow}
    (hR : R.IsValid s) (hdet : R.detail ≤ d) : R.graph.m ≤ (s + d) * (s + d) :=
  le_trans (isSimple_m_le_sq hR.1) (Nat.mul_le_mul (concreteRow_n_le hR hdet) (concreteRow_n_le hR hdet))

theorem isFolioTable_length_le {P : Graph} {X : List ℕ} {hnd : X.Nodup} {d : ℕ}
    {entries : List (ConcreteRow × RowWitness)} (hft : IsFolioTable P X hnd d entries) :
    entries.length ≤ (allCanonicalRowSpecs X.length d).length := by
  classical
  have hex : ∀ i : Fin entries.length, ∃ j : Fin (allCanonicalRowSpecs X.length d).length,
      RowEquiv ((entries[i.1]'i.2).1.toRow X hnd (hft.1 _ (List.getElem_mem i.2)).1)
        (((allCanonicalRowSpecs X.length d)[j.1]'j.2).toConcreteRow.toRow X hnd
          ((allCanonicalRowSpecs X.length d)[j.1]'j.2).toConcreteRow_isValid) := by
    intro i
    have he := hft.1 _ (List.getElem_mem i.2)
    have hdet : ((entries[i.1]'i.2).1.toRow X hnd he.1).detail ≤ d := by
      rw [ConcreteRow.toRow_detail]; exact he.2.1
    obtain ⟨spec, hspec_mem, ⟨iso⟩⟩ := exists_iso_canonical_concreteRow hnd _ hdet
    obtain ⟨j, hj, hspec_eq⟩ := List.getElem_of_mem hspec_mem
    refine ⟨⟨j, hj⟩, ⟨?_⟩⟩
    simpa only [hspec_eq] using iso
  choose g hg using hex
  have hinj : Function.Injective g := fun i₁ i₂ hEq => by
    by_contra hne
    have hne' : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
    have h1 := hg i₁; have h2 := hg i₂
    rw [hEq] at h1
    obtain ⟨iso1⟩ := h1; obtain ⟨iso2⟩ := h2
    have heqv : RowEquiv ((entries[i₁.1]'i₁.2).1.toRow X hnd (hft.1 _ (List.getElem_mem i₁.2)).1)
        ((entries[i₂.1]'i₂.2).1.toRow X hnd (hft.1 _ (List.getElem_mem i₂.2)).1) :=
      ⟨iso1.trans iso2.symm⟩
    exact hft.2.1 i₁.1 i₁.2 i₂.1 i₂.2 hne' _ _ (Quotient.sound heqv)
  simpa using Fintype.card_le_of_injective g hinj

/-- Closed-form computable upper bound on `(encodeFolioTable entries).length` for any valid
detail-`d` folio table on a graph of size `sz` with `≤ a` named vertices. -/
def folioTableEncBound (a d sz : ℕ) : ℕ :=
  1 + gfNumRowsBound a d *
    (maxRowBufLen a d + 3 + 2 * (a + d) + (a + d) * (a + d) + sz)

lemma gfNumRowsBound_mono_a {s a d : ℕ} (hsa : s ≤ a) :
    gfNumRowsBound s d ≤ gfNumRowsBound a d := by
  unfold gfNumRowsBound
  have h1 : s + d + 1 ≤ a + d + 1 := by wr_omega
  have h2 : (s + d + 1) ^ s ≤ (a + d + 1) ^ a :=
    le_trans (Nat.pow_le_pow_left h1 s) (Nat.pow_le_pow_right (by wr_omega) hsa)
  have h3 : 2 ^ ((s + d) * (s + d)) ≤ 2 ^ ((a + d) * (a + d)) :=
    Nat.pow_le_pow_right (by wr_omega) (Nat.mul_le_mul (by wr_omega) (by wr_omega))
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

lemma maxRowBufLen_mono_a {s a d : ℕ} (hsa : s ≤ a) :
    maxRowBufLen s d ≤ maxRowBufLen a d := by
  unfold maxRowBufLen; dsimp only
  have hsq : (s + d) * (s + d) ≤ (a + d) * (a + d) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  wr_omega

lemma concreteRow_encode_length_le {s d : ℕ} {R : ConcreteRow}
    (hR : R.IsValid s) (hdet : R.detail ≤ d) :
    R.encode.length ≤ maxRowBufLen s d := by
  have hn := concreteRow_n_le hR hdet
  have hm := concreteRow_m_le hR hdet
  have hsum_lbl : (R.labels.map List.length).sum ≤ s := by
    have hdisj : ∀ k ≤ R.graph.n,
        ((List.range k).map fun u => (R.labels.getD u []).length).sum =
        ((Finset.range k).biUnion fun u => (R.labels.getD u []).toFinset).card := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          ih (by wr_omega), Finset.range_add_one, Finset.biUnion_insert, Finset.card_union_of_disjoint,
          List.toFinset_card_of_nodup (hR.2.2.1 k (by wr_omega)).1]
        · wr_omega
        · rw [Finset.disjoint_biUnion_right]
          intro u hu; exact hR.2.2.2 k (by wr_omega) u (by have := Finset.mem_range.mp hu; wr_omega)
            (by have := Finset.mem_range.mp hu; wr_omega)
    have hsub : ((Finset.range R.graph.n).biUnion fun u => (R.labels.getD u []).toFinset) ⊆ Finset.range s := by
      intro x hx
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_range.mpr ((hR.2.2.1 u (Finset.mem_range.mp hu)).2 x (List.mem_toFinset.mp hxu))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hmap : R.labels.map List.length = (List.range R.graph.n).map fun u => (R.labels.getD u []).length := by
      apply List.ext_getElem (by simp [hR.2.1])
      intro u hu _
      have hu' : u < R.labels.length := by simpa using hu
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hu']
    rw [hmap, hdisj R.graph.n le_rfl]; exact hcard
  have hfm : ∀ ls : List (List ℕ), (ls.flatMap encList).length = ls.length + (ls.map List.length).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons l t ih => simp [encList, ih]; wr_omega
  have hGenc : R.graph.encode.length = 2 + 2 * R.graph.m := graph_encode_length R.graph
  have hRenc : R.encode.length = R.graph.encode.length + (encLists R.labels).length := by
    simp [ConcreteRow.encode]
  unfold maxRowBufLen encLists at *; dsimp only at *
  rw [hRenc, hGenc, List.length_cons, hfm, hR.2.1]
  wr_omega

lemma rowWitness_encode_length_le {P : Graph} {X : List ℕ} {s d : ℕ}
    {R : ConcreteRow} {W : RowWitness}
    (hR : R.IsValid s) (hdet : R.detail ≤ d) (hW : W.IsValid P X R) :
    W.encode.length ≤ 3 + 2 * (s + d) + (s + d) * (s + d) + P.size := by
  have hn := concreteRow_n_le hR hdet
  have hm := concreteRow_m_le hR hdet
  have hfm : ∀ ls : List (List ℕ), (ls.flatMap encList).length = ls.length + (ls.map List.length).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons l t ih => simp [encList, ih]; wr_omega
  have hsum_br : (W.branches.map List.length).sum ≤ P.n := by
    have hdisj : ∀ k ≤ R.graph.n,
        ((List.range k).map fun u => (W.branches.getD u []).length).sum =
        ((Finset.range k).biUnion fun u => (W.branches.getD u []).toFinset).card := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          ih (by wr_omega), Finset.range_add_one, Finset.biUnion_insert, Finset.card_union_of_disjoint,
          List.toFinset_card_of_nodup (hW.2.2.2.1 k (by wr_omega)).1]
        · wr_omega
        · rw [Finset.disjoint_biUnion_right]
          intro u hu
          exact hW.2.2.2.2.1 k (by wr_omega) u (by have := Finset.mem_range.mp hu; wr_omega)
            (by have := Finset.mem_range.mp hu; wr_omega)
    have hsub : ((Finset.range R.graph.n).biUnion fun u => (W.branches.getD u []).toFinset) ⊆ Finset.range P.n := by
      intro v hv
      obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_range.mpr ((hW.2.2.2.1 u (Finset.mem_range.mp hu)).2.1 v hvu)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hmap : W.branches.map List.length = (List.range R.graph.n).map fun u => (W.branches.getD u []).length := by
      apply List.ext_getElem (by simp [hW.1])
      intro u hu _
      have hu' : u < W.branches.length := by simpa using hu
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hu']
    rw [hmap, hdisj R.graph.n le_rfl]; exact hcard
  have hsum_tr : (W.branchTrees.map List.length).sum ≤ P.m := by
    have htr_disj : ∀ u < R.graph.n, ∀ v < R.graph.n, u ≠ v →
        Disjoint (W.branchTrees.getD u []).toFinset (W.branchTrees.getD v []).toFinset := by
      intro u hu v hv huv
      rw [Finset.disjoint_left]
      intro eid he1 he2
      have h1 := ((hW.2.2.2.1 u hu).2.2.2.2.1 eid (List.mem_toFinset.mp he1)).2.1
      have h2 := ((hW.2.2.2.1 v hv).2.2.2.2.1 eid (List.mem_toFinset.mp he2)).2.1
      exact Finset.disjoint_left.mp (hW.2.2.2.2.1 u hu v hv huv) h1 h2
    have hdisj : ∀ k ≤ R.graph.n,
        ((List.range k).map fun u => (W.branchTrees.getD u []).length).sum =
        ((Finset.range k).biUnion fun u => (W.branchTrees.getD u []).toFinset).card := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          ih (by wr_omega), Finset.range_add_one, Finset.biUnion_insert, Finset.card_union_of_disjoint,
          List.toFinset_card_of_nodup (hW.2.2.2.1 k (by wr_omega)).2.2.2.1]
        · wr_omega
        · rw [Finset.disjoint_biUnion_right]
          intro u hu
          exact htr_disj k (by wr_omega) u (by have := Finset.mem_range.mp hu; wr_omega)
            (by have := Finset.mem_range.mp hu; wr_omega)
    have hsub : ((Finset.range R.graph.n).biUnion fun u => (W.branchTrees.getD u []).toFinset) ⊆ Finset.range P.m := by
      intro eid heid
      obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp heid
      exact Finset.mem_range.mpr ((hW.2.2.2.1 u (Finset.mem_range.mp hu)).2.2.2.2.1 eid (List.mem_toFinset.mp heu)).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    have hmap : W.branchTrees.map List.length = (List.range R.graph.n).map fun u => (W.branchTrees.getD u []).length := by
      apply List.ext_getElem (by simp [hW.2.1])
      intro u hu _
      have hu' : u < W.branchTrees.length := by simpa using hu
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hu']
    rw [hmap, hdisj R.graph.n le_rfl]; exact hcard
  have hWenc : W.encode.length =
      (encLists W.branches).length + (encLists W.branchTrees).length + (encList W.joinEdges).length := by
    simp [RowWitness.encode]; wr_omega
  unfold encLists at hWenc
  rw [hWenc, List.length_cons, List.length_cons, hfm, hfm,
    show (encList W.joinEdges).length = W.joinEdges.length + 1 by simp [encList],
    hW.1, hW.2.1, hW.2.2.1]
  have hPsz : P.size = P.n + P.m := rfl
  wr_omega

theorem encodeFolioTable_length_le_bound {P : Graph} {X : List ℕ} {hnd : X.Nodup} {a d : ℕ}
    {entries : List (ConcreteRow × RowWitness)} (hsa : X.length ≤ a)
    (hft : IsFolioTable P X hnd d entries) :
    (encodeFolioTable entries).length ≤ folioTableEncBound a d P.size := by
  have hlen : entries.length ≤ gfNumRowsBound a d :=
    le_trans (le_trans (isFolioTable_length_le hft) (allCanonicalRowSpecs_length_le_bound X.length d))
      (gfNumRowsBound_mono_a hsa)
  wr_set per := maxRowBufLen a d + 3 + 2 * (a + d) + (a + d) * (a + d) + P.size
  have hper : ∀ e ∈ entries, (e.1.encode ++ e.2.encode).length ≤ per := fun e he => by
    obtain ⟨hR, hdet, hW⟩ := hft.1 e he
    have h1 := le_trans (concreteRow_encode_length_le hR hdet) (maxRowBufLen_mono_a hsa)
    have h2 := rowWitness_encode_length_le hR hdet hW
    have hsq : (X.length + d) * (X.length + d) ≤ (a + d) * (a + d) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    rw [List.length_append]; dsimp only [per]; wr_omega
  have hsum_gen : ∀ ls : List (ConcreteRow × RowWitness),
      (∀ e ∈ ls, (e.1.encode ++ e.2.encode).length ≤ per) →
      (ls.flatMap fun p => p.1.encode ++ p.2.encode).length ≤ ls.length * per := by
    intro ls; induction ls with
    | nil => intro _; simp
    | cons e t ih =>
      intro hall
      rw [List.length_flatMap] at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have he := hall e List.mem_cons_self
      have ht := ih (fun x hx => hall x (List.mem_cons_of_mem e hx))
      have hmul : (t.length + 1) * per = t.length * per + per := by ring
      wr_omega
  have hsum := hsum_gen entries hper
  have hmul : entries.length * per ≤ gfNumRowsBound a d * per := Nat.mul_le_mul_right per hlen
  unfold encodeFolioTable folioTableEncBound
  rw [List.length_cons]
  dsimp only [per] at hsum hmul
  wr_omega

/-- Uniform upper bound on `extractFolioVecCost a d (.inr entries)` depending ONLY on `(a, d)`. -/
def extractFolioVecCostBound (a d : ℕ) : ℕ :=
  let K := a + d
  let nr := (allCanonicalRowSpecs a d).length
  let perSrc :=
    (20 * (K * K) + 80 * (K * K) + 100) * 2 +
    (20 * a + 50 * (K + a + 2) + 60 * K + 100) * 2 +
    20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
    3 * rmSkipEncListsCost K + 500
  let perRow := 80 * (1 + 2 * K + a + 1 + 2 * K * K) + 100 * K + 420 + nr * perSrc
  nr * perRow + 200

private lemma foldl_max_le_const {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ l, f x ≤ B) : l.foldl (fun acc x => max acc (f x)) B = B := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx : max B (f x) = B := Nat.max_eq_left (h x List.mem_cons_self)
    rw [hx]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem extractFolioVecCost_le_bound {P : Graph} {X : List ℕ} {hnd : X.Nodup} {d : ℕ}
    {entries : List (ConcreteRow × RowWitness)} (hft : IsFolioTable P X hnd d entries) :
    extractFolioVecCost X.length d (.inr entries) ≤ extractFolioVecCostBound X.length d := by
  wr_set a := X.length; wr_set K := a + d
  have hN : (entries.map Prod.fst).foldl (fun acc R => max acc R.graph.n) K = K :=
    foldl_max_le_const _ _ K (fun R hR => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hR
      exact concreteRow_n_le (hft.1 e he).1 (hft.1 e he).2.1)
  have hM : (entries.map Prod.fst).foldl (fun acc R => max acc R.graph.m) (K * K) = K * K :=
    foldl_max_le_const _ _ (K * K) (fun R hR => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hR
      exact concreteRow_m_le (hft.1 e he).1 (hft.1 e he).2.1)
  have hlen : entries.length ≤ (allCanonicalRowSpecs a d).length := isFolioTable_length_le hft
  unfold extractFolioVecCost extractFolioVecCostBound
  simp only [rowSrcRows, List.length_map]
  rw [show (entries.map Prod.fst).foldl (fun acc R => max acc R.graph.n) (a + d) = a + d from hN,
      show (entries.map Prod.fst).foldl (fun acc R => max acc R.graph.m) ((a + d) * (a + d)) = (a + d) * (a + d) from hM]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul_right _ hlen

theorem folioPresenceBools_of_isFolioTable {P : Graph} {X : List ℕ} {hnd : X.Nodup} {d : ℕ}
    {entries : List (ConcreteRow × RowWitness)} (hft : IsFolioTable P X hnd d entries)
    {idx : ℕ} (hidx : idx < (allCanonicalRowSpecs X.length d).length) :
    (folioPresenceBools X.length d (entries.map Prod.fst)).getD idx false = true ↔
      (((allCanonicalRowSpecs X.length d)[idx]'hidx).toConcreteRow.toRow X hnd
        ((allCanonicalRowSpecs X.length d)[idx]'hidx).toConcreteRow_isValid).HasModel P := by
  let spec := (allCanonicalRowSpecs X.length d)[idx]'hidx
  have hget : (folioPresenceBools X.length d (entries.map Prod.fst)).getD idx false =
      (entries.map Prod.fst).any (rowIsoCheck X.length spec.toConcreteRow) := by
    unfold folioPresenceBools
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map]
  rw [hget, List.any_eq_true]
  constructor
  · rintro ⟨R, hR_mem, hiso⟩
    obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hR_mem
    have he := hft.1 e he_mem
    have heqv := (rowIsoCheck_eq_true_iff hnd spec.toConcreteRow_isValid he.1).mp hiso
    obtain ⟨iso⟩ := heqv
    exact iso.hasModel_iff.mpr ⟨RowWitness.toRowModel hnd he.1 he.2.2⟩
  · intro hmod
    have hdet : (spec.toConcreteRow.toRow X hnd spec.toConcreteRow_isValid).detail ≤ d := by
      rw [ConcreteRow.toRow_detail]; exact spec.toConcreteRow_detail_le
    have hmemF : (⟦spec.toConcreteRow.toRow X hnd spec.toConcreteRow_isValid⟧ : RowClass X.toFinset) ∈
        folio P X.toFinset d := ⟨hdet, hmod⟩
    obtain ⟨e, he_mem, he_val, he_eq⟩ := hft.2.2 _ hmemF
    obtain ⟨iso⟩ := Quotient.exact he_eq
    refine ⟨e.1, List.mem_map.mpr ⟨e, he_mem, rfl⟩, ?_⟩
    exact (rowIsoCheck_eq_true_iff hnd spec.toConcreteRow_isValid he_val).mpr ⟨iso.symm⟩

private lemma toRow_congr_eq {X : List ℕ} {hnd : X.Nodup} {R₁ R₂ : ConcreteRow}
    (h : R₁ = R₂) (h1 : R₁.IsValid X.length) (h2 : R₂.IsValid X.length) :
    R₁.toRow X hnd h1 = R₂.toRow X hnd h2 := by
  subst h; rfl

theorem matchesFolio_iff_folio_range_eq {P : Graph} {s d : ℕ}
    {entries : List (ConcreteRow × RowWitness)}
    (hft : IsFolioTable P (List.range s) List.nodup_range d entries)
    {H : Graph} (hsH : s ≤ H.n) :
    matchesFolio s d (folioPresenceBools s d (entries.map Prod.fst)) H = true ↔
      folio H (Finset.range s) d = folio P (Finset.range s) d := by
  have hrange_fin : (List.range s).toFinset = Finset.range s := by ext x; simp
  rw [← hrange_fin]
  have hlen : (List.range s).length = s := List.length_range
  have hspec_cr : ∀ (a' : ℕ) (ha' : a' = s) (idx : ℕ) (hidx : idx < (allCanonicalRowSpecs s d).length)
      (hidx' : idx < (allCanonicalRowSpecs a' d).length),
      ((allCanonicalRowSpecs a' d)[idx]'hidx').toConcreteRow =
        ((allCanonicalRowSpecs s d)[idx]'hidx).toConcreteRow := by
    intro a' ha' idx _ _; subst ha'; rfl
  have hvec : ∀ idx (hidx : idx < (allCanonicalRowSpecs s d).length),
      (folioPresenceBools s d (entries.map Prod.fst)).getD idx false = true ↔
        (((allCanonicalRowSpecs s d)[idx]'hidx).toConcreteRow.toRow
          (List.range s) List.nodup_range
          (by rw [hlen]; exact ((allCanonicalRowSpecs s d)[idx]'hidx).toConcreteRow_isValid)).HasModel P := by
    intro idx hidx
    have hidx' : idx < (allCanonicalRowSpecs (List.range s).length d).length := by rw [hlen]; exact hidx
    have h1 := folioPresenceBools_of_isFolioTable hft (idx := idx) hidx'
    have hget_eq : (folioPresenceBools (List.range s).length d (entries.map Prod.fst)).getD idx false =
        (folioPresenceBools s d (entries.map Prod.fst)).getD idx false := by rw [hlen]
    rw [← hget_eq, h1]
    rw [toRow_congr_eq (hspec_cr (List.range s).length hlen idx hidx hidx')
      ((allCanonicalRowSpecs (List.range s).length d)[idx]'hidx').toConcreteRow_isValid
      (by rw [hlen]; exact ((allCanonicalRowSpecs s d)[idx]'hidx).toConcreteRow_isValid)]
  simp only [matchesFolio, List.all_eq_true, List.mem_range]
  constructor
  · intro hr
    rw [folio_eq_iff]
    intro R hdet
    obtain ⟨spec, hspec, ⟨iso⟩⟩ := exists_iso_canonical_concreteRow List.nodup_range R hdet
    obtain ⟨idx, hidx, hspec_eq⟩ := List.getElem_of_mem hspec
    have hidx' : idx < (allCanonicalRowSpecs s d).length := by rw [← hlen]; exact hidx
    have hri := hr idx hidx'
    simp only [List.getElem?_eq_getElem hidx', beq_iff_eq] at hri
    have h1 : rowHasModelBool H s ((allCanonicalRowSpecs s d)[idx]'hidx').toConcreteRow = true ↔
        (((allCanonicalRowSpecs s d)[idx]'hidx').toConcreteRow.toRow (List.range s) List.nodup_range
          (by rw [hlen]; exact ((allCanonicalRowSpecs s d)[idx]'hidx').toConcreteRow_isValid)).HasModel H :=
      rowHasModelBool_eq_true_iff hsH ((allCanonicalRowSpecs s d)[idx]'hidx').toConcreteRow_isValid
    have hvec_i := hvec idx hidx'
    have hiff_idx : (((allCanonicalRowSpecs s d)[idx]'hidx').toConcreteRow.toRow (List.range s) List.nodup_range
          (by rw [hlen]; exact ((allCanonicalRowSpecs s d)[idx]'hidx').toConcreteRow_isValid)).HasModel H ↔
        (((allCanonicalRowSpecs s d)[idx]'hidx').toConcreteRow.toRow (List.range s) List.nodup_range
          (by rw [hlen]; exact ((allCanonicalRowSpecs s d)[idx]'hidx').toConcreteRow_isValid)).HasModel P := by
      rw [← h1, hri, hvec_i]
    have hcr_eq : spec.toConcreteRow = ((allCanonicalRowSpecs s d)[idx]'hidx').toConcreteRow := by
      rw [← hspec_eq]; exact hspec_cr (List.range s).length hlen idx hidx' hidx
    rw [iso.hasModel_iff, iso.hasModel_iff, toRow_congr_eq hcr_eq spec.toConcreteRow_isValid _]
    exact hiff_idx
  · intro hfol idx hidx
    simp only [List.getElem?_eq_getElem hidx, beq_iff_eq]
    let spec := (allCanonicalRowSpecs s d)[idx]'hidx
    have h1 := rowHasModelBool_eq_true_iff (H := H) hsH spec.toConcreteRow_isValid
    have hdet : (spec.toConcreteRow.toRow (List.range s) List.nodup_range
        (by rw [hlen]; exact spec.toConcreteRow_isValid)).detail ≤ d := by
      rw [ConcreteRow.toRow_detail]; exact spec.toConcreteRow_detail_le
    have h2 := folio_eq_iff.mp hfol _ hdet
    have h3 : rowHasModelBool H s spec.toConcreteRow = true ↔
        (folioPresenceBools s d (entries.map Prod.fst)).getD idx false = true :=
      h1.trans (h2.trans (hvec idx hidx).symm)
    rw [List.getD_eq_getElem?_getD] at h3
    cases hb1 : rowHasModelBool H s spec.toConcreteRow <;>
      cases hb2 : (folioPresenceBools s d (entries.map Prod.fst))[idx]?.getD false <;> simp_all

theorem exists_realizing_simple_of_kps613
    {f : ℕ × ℕ → ℕ}
    (hf : ∀ (G : Graph) (X : List ℕ) (hnd : X.Nodup) (d : ℕ),
      G.IsValid → (∀ v ∈ X, v < G.n) →
      ∃ H : Graph, H.IsValid ∧ X.length ≤ H.n ∧ H.n ≤ f (X.length, d) ∧
        folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) d =
          folio G X.toFinset d)
    {P : Graph} (hP : P.IsValid) {s d : ℕ} (hsP : s ≤ P.n)
    {entries : List (ConcreteRow × RowWitness)}
    (hft : IsFolioTable P (List.range s) List.nodup_range d entries) :
    ∃ H₀ : Graph, H₀.IsSimple ∧ s ≤ H₀.n ∧ H₀.n ≤ f (s, d) ∧
      matchesFolio s d (folioPresenceBools s d (entries.map Prod.fst)) H₀ = true := by
  have hX_lt : ∀ v ∈ List.range s, v < P.n := fun v hv => lt_of_lt_of_le (List.mem_range.mp hv) hsP
  obtain ⟨H₀, hH₀_v, hH₀_ge, hH₀_le, hH₀_fol⟩ := hf P (List.range s) List.nodup_range d hP hX_lt
  simp only [List.length_range] at hH₀_ge hH₀_le
  obtain ⟨bits₀, _, hbits₀_adj⟩ := exists_bits_adj_eq hH₀_v
  let H₀' := graphOfBits H₀.n bits₀
  have hrange_fin : (List.range s).toFinset = Finset.range s := by ext x; simp
  have hfol_eq : folio H₀' (Finset.range s) d = folio P (Finset.range s) d := by
    have h1 : folioVia H₀' (List.range s).toFinset (fun v => (List.range s).idxOf v)
        (injOn_idxOf_toFinset List.nodup_range) d =
        folioVia H₀ (List.range s).toFinset (fun v => (List.range s).idxOf v)
        (injOn_idxOf_toFinset List.nodup_range) d := by
      rw [folioVia_eq_iff]; intro R _; exact hasModel_congr_adj rfl hbits₀_adj
    have h2 : folioVia H₀' (List.range s).toFinset (fun v => (List.range s).idxOf v)
        (injOn_idxOf_toFinset List.nodup_range) d = folio H₀' (List.range s).toFinset d := by
      rw [← folioVia_id H₀' (List.range s).toFinset d, folioVia_eq_iff]
      intro R _
      have hidx : ∀ v ∈ (List.range s).toFinset, (List.range s).idxOf v = v := fun v hv => by
        have hv' : v < s := by simpa using hv
        have hlt : v < (List.range s).length := by simp [hv']
        have hget : (List.range s).getD v 0 = v := by rw [List.getD_eq_getElem _ _ hlt, List.getElem_range]
        have := idxOf_getD_of_nodup List.nodup_range hlt
        rwa [hget] at this
      have himg : (List.range s).toFinset.image (fun v => (List.range s).idxOf v) =
          (List.range s).toFinset.image id := by
        ext x; simp only [Finset.mem_image, id_eq]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (hidx v hv).symm⟩
        · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, hidx v hv⟩
      have hlbl : ∀ u, (R.label u).image (fun v => (List.range s).idxOf v) = (R.label u).image id := by
        intro u; ext x; simp only [Finset.mem_image, id_eq]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (hidx v (R.label_subset u hv)).symm⟩
        · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, hidx v (R.label_subset u hv)⟩
      constructor <;> rintro ⟨M⟩
      · refine ⟨{
          branch := M.branch
          branch_subset := M.branch_subset
          branch_connected := M.branch_connected
          branch_disjoint := M.branch_disjoint
          branch_inter_names := fun u => by
            have := M.branch_inter_names u
            change M.branch u ∩ (List.range s).toFinset.image (fun v => (List.range s).idxOf v) =
              (R.label u).image (fun v => (List.range s).idxOf v) at this
            change M.branch u ∩ (List.range s).toFinset.image id = (R.label u).image id
            rw [← himg, ← hlbl u]; exact this
          has_join := M.has_join }⟩
      · refine ⟨{
          branch := M.branch
          branch_subset := M.branch_subset
          branch_connected := M.branch_connected
          branch_disjoint := M.branch_disjoint
          branch_inter_names := fun u => by
            have := M.branch_inter_names u
            change M.branch u ∩ (List.range s).toFinset.image id = (R.label u).image id at this
            change M.branch u ∩ (List.range s).toFinset.image (fun v => (List.range s).idxOf v) =
              (R.label u).image (fun v => (List.range s).idxOf v)
            rw [himg, hlbl u]; exact this
          has_join := M.has_join }⟩
    rw [← hrange_fin, ← h2, h1, hH₀_fol]
  exact ⟨H₀', graphOfBits_isSimple _ _, hH₀_ge, hH₀_le,
    (matchesFolio_iff_folio_range_eq hft (H := H₀') hH₀_ge).mpr hfol_eq⟩

/-! ## Section 2: Pointer-table layout and budgets for model-mode component loop -/

/-- Worst-case replacement order bound `f (s, d)` across all recursive arities `s < a`. -/
def rmModMaxBound (f : ℕ × ℕ → ℕ) (a d : ℕ) : ℕ :=
  (Finset.range a).sup fun s => f (s, d)

theorem le_rmModMaxBound {f : ℕ × ℕ → ℕ} {s a d : ℕ} (hs : s < a) :
    f (s, d) ≤ rmModMaxBound f a d :=
  Finset.le_sup (f := fun i => f (i, d)) (Finset.mem_range.mpr hs)

/-- Worst-case recursive model-mode budget across all arities `s < a`. -/
def rmModSubBudget (T_full : ℕ × ℕ → ℕ → ℕ) (a d N : ℕ) : ℕ :=
  (Finset.range a).sup fun s => T_full (s, d) N

theorem le_rmModSubBudget {T_full : ℕ × ℕ → ℕ → ℕ} {s a d N : ℕ} (hs : s < a) :
    T_full (s, d) N ≤ rmModSubBudget T_full a d N :=
  Finset.le_sup (f := fun i => T_full (i, d) N) (Finset.mem_range.mpr hs)

/-- Base realization space (at `gn = 0`) maximized over arities `s < a`. -/
def rmModRealSpaceBase (a d eBound : ℕ) : ℕ :=
  (Finset.range a).sup fun s => realizeFromSrcSpace s d eBound 0

theorem realizeFromSrcSpace_le_mod (a d eBound : ℕ) {s gn : ℕ} (hs : s < a) :
    realizeFromSrcSpace s d eBound gn ≤ rmModRealSpaceBase a d eBound + gn := by
  have hadd : realizeFromSrcSpace s d eBound gn = realizeFromSrcSpace s d eBound 0 + gn := by
    unfold realizeFromSrcSpace; wr_omega
  have hsup : realizeFromSrcSpace s d eBound 0 ≤ rmModRealSpaceBase a d eBound :=
    Finset.le_sup (f := fun i => realizeFromSrcSpace i d eBound 0) (Finset.mem_range.mpr hs)
  wr_omega

/-- Base realization cost (excluding `17 * gn + 90 * gm`) maximized over arities `s < a`. -/
def rmModRealCostBase (a d eBound : ℕ) : ℕ :=
  (Finset.range a).sup fun s =>
    gfGenRowTableCost s d + (17 * (s * s) + 10) + 10 + initXIdxCost s + 45 + 90 +
    extractFolioVecCostBound s d + findRealizingGraphBumpCost s d eBound + 500

theorem realizeFromSrcCost_le_mod {P : Graph} {s a d eBound : ℕ}
    {entries : List (ConcreteRow × RowWitness)}
    (hs : s < a) (hft : IsFolioTable P (List.range s) List.nodup_range d entries) :
    realizeFromSrcCost s d eBound P.n P.m (.inl (.inr entries)) ≤
      rmModRealCostBase a d eBound + 90 * P.size := by
  have hext := extractFolioVecCost_le_bound hft
  simp only [List.length_range] at hext
  have hsup : gfGenRowTableCost s d + (17 * (s * s) + 10) + 10 + initXIdxCost s + 45 + 90 +
      extractFolioVecCostBound s d + findRealizingGraphBumpCost s d eBound + 500 ≤
      rmModRealCostBase a d eBound :=
    Finset.le_sup (f := fun i =>
      gfGenRowTableCost i d + (17 * (i * i) + 10) + 10 + initXIdxCost i + 45 + 90 +
      extractFolioVecCostBound i d + findRealizingGraphBumpCost i d eBound + 500)
      (Finset.mem_range.mpr hs)
  unfold realizeFromSrcCost buildNamedAdjMatCost buildNamedAdjEdgesCost
  dsimp only
  generalize gfGenRowTableCost s d = c1 at hsup ⊢
  generalize initXIdxCost s = c2 at hsup ⊢
  generalize findRealizingGraphBumpCost s d eBound = c3 at hsup ⊢
  generalize rmModRealCostBase a d eBound = cBase at hsup ⊢
  generalize extractFolioVecCost s d (.inr entries) = cExt at hext ⊢
  generalize extractFolioVecCostBound s d = cExtB at hext hsup ⊢
  change c1 + ((17 * (s * s) + 10) + (17 * P.n + 10) + c2 + (90 * P.m + 45) + 90) +
    cExt + c3 + 500 ≤ cBase + 90 * (P.n + P.m)
  wr_omega

/-- Space allocated on the bump heap by `rmModOneProg` for a piece of size `sz`. -/
def rmModOneSpace (T_sub : ℕ → ℕ) (a d eBound sz : ℕ) : ℕ :=
  2 + 2 * sz + a + T_sub sz + rmModRealSpaceBase a d eBound + sz

/-- Cost of `rmModOneRecProg` on piece of size `sz`. -/
def rmModOneRecCost (T_sub : ℕ → ℕ) (a d sz : ℕ) : ℕ :=
  T_sub sz + 17 * folioTableEncBound a d sz + 110 * sz + 25 * a + 560

/-- Cost of `rmModOneRealProg` on piece of size `sz`. -/
def rmModOneRealCost (a d eBound sz : ℕ) : ℕ :=
  rmModRealCostBase a d eBound + 90 * sz + 180

/-- Cost of `rmModOneGlueAProg` with replacement order bound `M`. -/
def rmModOneGlueACost (M : ℕ) : ℕ :=
  170 * (M * M) + 14 * M + 320

/-- Cost of `rmModOneGlueBProg` on piece of size `sz` and terminal bound `a`. -/
def rmModOneGlueBCost (a sz : ℕ) : ℕ :=
  20 * sz + 65 * a + 280

/-- Total step cost of `rmModOneProg` on piece of size `sz`. -/
def rmModOneCost (T_sub : ℕ → ℕ) (a d eBound sz : ℕ) : ℕ :=
  rmModOneRecCost T_sub a d sz + rmModOneRealCost a d eBound sz +
  rmModOneGlueACost eBound + rmModOneGlueBCost a sz + 120

/-- Bundled 22-element pointer table for the model-mode component loop. -/
structure RmModArrs where
  e : ℕ
  noff : ℕ
  nlist : ℕ
  voff : ℕ
  vlist : ℕ
  eoff : ℕ
  elist : ℕ
  lid : ℕ
  embR : ℕ
  outE : ℕ
  stPtr : ℕ
  vOwner : ℕ
  eSup : ℕ
  eLocU : ℕ
  eLocV : ℕ
  repN : ℕ
  repPrivOff : ℕ
  portsData : ℕ
  origVOff : ℕ
  origVData : ℕ
  tblOff : ℕ
  tblData : ℕ

def RmModArrs.toList (A : RmModArrs) : List ℕ :=
  [A.e, A.noff, A.nlist, A.voff, A.vlist, A.eoff, A.elist, A.lid, A.embR, A.outE, A.stPtr,
   A.vOwner, A.eSup, A.eLocU, A.eLocV, A.repN, A.repPrivOff, A.portsData,
   A.origVOff, A.origVData, A.tblOff, A.tblData]

lemma RmModArrs.toList_length (A : RmModArrs) : A.toList.length = 22 := rfl

/-! ## Section 3: `rmModOneRecProg` -/

/-- Part 1 of component `c`: builds `(P_c, List.range s)` at `hp`, runs `recFullP`, copies
`entries_c` into `tblData` at `tblCur`, records `tblOff[c] := tblCur`, advances `stPtr[5]`,
and returns `hpAfterRec`. -/
wram_def rmModOneRecProg (buildPcP recFullP copyP : ℕ) (arrs, d, c) {
  e := mem[arrs]
  noff := mem[arrs + 1]
  nlist := mem[arrs + 2]
  voff := mem[arrs + 3]
  vlist := mem[arrs + 4]
  eoff := mem[arrs + 5]
  elist := mem[arrs + 6]
  lid := mem[arrs + 7]
  stPtr := mem[arrs + 10]
  tblOff := mem[arrs + 20]
  tblData := mem[arrs + 21]
  hp := mem[stPtr + 2]
  hpRec := buildPcP(e, noff, nlist, voff, vlist, eoff, elist, lid, c, hp)
  no0 := mem[noff + c]
  s := mem[noff + c + 1] - no0
  xPtr := hpRec - s
  hpAfterRec := recFullP(d, hp, xPtr, s, hpRec)
  tblPtr := mem[hpRec]
  tblLen := mem[hpRec + 1]
  tblCur := mem[stPtr + 5]
  mem[tblOff + c] := tblCur
  x := copyP(tblPtr, tblData + tblCur, tblLen)
  mem[stPtr + 5] := tblCur + tblLen
  return hpAfterRec
}

def RmModOneRecPre (w a : ℕ) (T_full : ℕ × ℕ → ℕ → ℕ)
    (G : Graph) (R : Finset ℕ) (numC d : ℕ) (L : List ℕ) (N : ℕ → List ℕ)
    (lid : List ℕ) (c hp : ℕ) (tblOffPref tblDataPref : List ℕ) (tblCap r : ℕ)
    (arrs : ℕ) (A : RmModArrs) : Prop :=
  let T_sub := rmModSubBudget T_full a d
  let P := bucketPieceGraph G L N numC c
  G.IsValid ∧ Wram.IsCompOff G (R : Set ℕ) numC L N ∧
  c < numC ∧ (N c).length < a ∧ lid.length = G.n ∧
  tblOffPref.length = c ∧
  tblDataPref.length + folioTableEncBound a d P.size ≤ tblCap ∧
  arrs + 22 < 2 ^ w ∧
  A.tblOff + (numC + 1) < 2 ^ w ∧ A.tblData + tblCap < 2 ^ w ∧
  G.n + 2 < 2 ^ w ∧ a + 2 < 2 ^ w ∧ tblCap + 2 < 2 ^ w ∧
  hp + (2 + 2 * P.size + a + T_sub P.size) + r < 2 ^ w ∧ 2 < 2 ^ w

def rmModOneRecSpec (w a : ℕ) (T_full : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Finset ℕ × ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ ×
          ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × RmModArrs) where
  pre := fun (G, R, numC, d, L, N, lid, c, hp, tblOffPref, tblDataPref, tblCap, r, A) args =>
    ⨆ arrs : ℕ,
    let T_sub := rmModSubBudget T_full a d
    let P := bucketPieceGraph G L N numC c
    ⌜args = [arrs, d, c] ∧
      RmModOneRecPre w a T_full G R numC d L N lid c hp tblOffPref tblDataPref tblCap r arrs A⌝ *
    Assn.list arrs A.toList *
    Assn.list A.e (edgeCells G.edges) *
    Assn.adj A.noff A.nlist numC N *
    Assn.adj A.voff A.vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj A.eoff A.elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list A.lid lid *
    (A.stPtr + 2 ↦ hp) * (A.stPtr + 5 ↦ tblDataPref.length) *
    Assn.list A.tblOff (Wram.padList (numC + 1) tblOffPref) *
    Assn.list A.tblData (Wram.padList tblCap tblDataPref) *
    Assn.free hp ((2 + 2 * P.size + a + T_sub P.size) + r)
  post := fun (G, _R, numC, d, L, N, _lid, c, hp, tblOffPref, tblDataPref, tblCap, r, A) args hpAfterRec =>
    ⨆ (arrs : ℕ) (lid' : List ℕ) (tblPtr : ℕ) (entries : List (ConcreteRow × RowWitness)),
    let T_sub := rmModSubBudget T_full a d
    let P := bucketPieceGraph G L N numC c
    let s := (N c).length
    let hpRec := hp + P.encode.length + s
    ⌜args = [arrs, d, c] ∧ lid'.length = G.n ∧
      hpRec + 2 ≤ tblPtr ∧ tblPtr + (encodeFolioTable entries).length ≤ hpAfterRec ∧
      hpAfterRec ≤ hp + (2 + 2 * P.size + a + T_sub P.size) ∧
      (encodeFolioTable entries).length ≤ T_sub P.size ∧
      (encodeFolioTable entries).length ≤ folioTableEncBound a d P.size ∧
      ∃ hnd : (List.range s).Nodup, IsFolioTable P (List.range s) hnd d entries⌝ *
    Assn.list arrs A.toList *
    Assn.list A.e (edgeCells G.edges) *
    Assn.adj A.noff A.nlist numC N *
    Assn.adj A.voff A.vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj A.eoff A.elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list A.lid lid' *
    (A.stPtr + 2 ↦ hp) * (A.stPtr + 5 ↦ tblDataPref.length + (encodeFolioTable entries).length) *
    Assn.list A.tblOff (Wram.padList (numC + 1) (tblOffPref ++ [tblDataPref.length])) *
    Assn.list A.tblData (Wram.padList tblCap (tblDataPref ++ encodeFolioTable entries)) *
    Assn.list hp P.encode *
    Assn.list (hp + P.encode.length) (List.range s) *
    (hpRec ↦ tblPtr) * (hpRec + 1 ↦ (encodeFolioTable entries).length) *
    Assn.block (hpRec + 2) (tblPtr - (hpRec + 2)) *
    Assn.list tblPtr (encodeFolioTable entries) *
    Assn.block (tblPtr + (encodeFolioTable entries).length)
      (hpAfterRec - (tblPtr + (encodeFolioTable entries).length)) *
    Assn.free hpAfterRec r

theorem rmModOneRec_meets {w a : ℕ} {T_full : ℕ × ℕ → ℕ → ℕ}
    {prog : Program} {f buildPcP recFullP copyP : ℕ}
    (hproc : prog.procs[f]? = some (rmModOneRecProg buildPcP recFullP copyP))
    (hbuildPc : Meets w prog buildPcP ((rmValBuildPieceSpec w).withCost fun x _ =>
      rmValBuildPieceCost (bucketPieceGraph x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2.2.1)
        (x.2.2.2.2.1 x.2.2.2.2.2.2.1).length))
    (hrec : Meets w prog recFullP ((rootedFolioSpec w T_full).below (fun x _ => x.2.2.1.length) a))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w prog f ((rmModOneRecSpec w a T_full).withCost fun x _ =>
      rmModOneRecCost (rmModSubBudget T_full a x.2.2.2.1) a x.2.2.2.1
        (bucketPieceGraph x.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2.2.2.1).size) := by
  sep_enter ⟨G, R, numC, d, L, N, lid, c, hp, tblOffPref, tblDataPref, tblCap, r, A⟩ with hpre
  wr_set T_sub := rmModSubBudget T_full a d
  wr_set P := bucketPieceGraph G L N numC c
  wr_set s := (N c).length
  have hG : G.IsValid := hpre.1
  have hComp : Wram.IsCompOff G (R : Set ℕ) numC L N := hpre.2.1
  have hc : c < numC := hpre.2.2.1
  have hsa : s < a := hpre.2.2.2.1
  have hhpW : hp + (2 + 2 * P.size + a + T_sub P.size) + r < 2 ^ w :=
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw2 : 2 < 2 ^ w := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hP_enc : P.encode.length = 2 + 2 * P.m := graph_encode_length P
  have hP_sz : P.size = P.n + P.m := rfl
  have hpriv := bucketPieceGraph_priv_conn_and_adj hG hComp hc
  have hs_le_Pn : s ≤ P.n := hpriv.2.1
  have hT_le : T_full (s, d) P.size ≤ T_sub P.size := le_rmModSubBudget hsa
  have hbpSp_eq : rmValBuildPieceSpace P s = P.encode.length + s := by unfold rmValBuildPieceSpace; wr_omega
  have hsp_le : P.encode.length + s + T_full (s, d) P.size ≤ 2 + 2 * P.size + a + T_sub P.size := by wr_omega
  wr_set padSp := 2 + 2 * P.size + a + T_sub P.size - (P.encode.length + s + T_full (s, d) P.size)
  have hsp_split : (2 + 2 * P.size + a + T_sub P.size) + r =
      rmValBuildPieceSpace P s + (T_full (s, d) P.size + (padSp + r)) := by
    dsimp only [padSp]; wr_omega
  -- Load pointer table entries
  have hALen : A.toList.length = 22 := A.toList_length
  have harrsW : arrs + 22 < 2 ^ w := hpre.2.2.2.2.2.2.2.1
  sep_step -- e
  sep_step -- noff
  sep_step -- nlist
  sep_step -- voff
  sep_step -- vlist
  sep_step -- eoff
  sep_step -- elist
  sep_step -- lid
  sep_step -- stPtr
  sep_step -- tblOff
  sep_step -- tblData
  simp only [RmModArrs.toList, List.getElem_cons_zero, List.getElem_cons_succ] at he hnoff hnlist hvoff hvlist heoff helist hlid_1 hstPtr htblOff htblData
  subst he hnoff hnlist hvoff hvlist heoff helist hlid_1 hstPtr htblOff htblData
  sep_step -- hp
  rw [hsp_split]
  sep_apply (free_split hp (rmValBuildPieceSpace P s) (T_full (s, d) P.size + (padSp + r)))
  have hbpPre : RmValBuildPiecePre w G R numC L N lid c hp :=
    ⟨hG, hComp, hc, hpre.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.1,
     by have := hpre.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [s] at hsa; wr_omega,
     by change hp + rmValBuildPieceSpace P s < 2 ^ w; wr_omega, hw2⟩
  sep_step from (G, R, numC, L, N, lid, c, hp) -- hpRec := buildPcP(...)
  clear hbpPre
  have hhpRec_eq : hpRec = hp + P.encode.length + s := ‹hpRec = _›
  subst hhpRec_eq
  have hNoff_len : (offsets numC N).length = numC + 1 := length_offsets numC N
  have hNoff := offsets_getElem_start'' numC N hc
  sep_apply (adj_eq A.noff A.nlist numC N).symm
  sep_step -- no0
  rw [hNoff.1] at hno0; subst hno0
  sep_step -- s
  rw [hNoff.2] at hs_1; simp only [Nat.add_sub_cancel_left] at hs_1; subst hs_1
  sep_apply adj_eq A.noff A.nlist numC N
  sep_step -- xPtr := hpRec - s
  have hxPtr_eq : xPtr = hp + P.encode.length := by wr_omega
  subst hxPtr_eq
  have hrange_len : (List.range s).length = s := List.length_range
  have hrange_nd : (List.range s).Nodup := List.nodup_range
  have hrange_lt : ∀ v ∈ List.range s, v < P.n := fun v hv =>
    lt_of_lt_of_le (List.mem_range.mp hv) hs_le_Pn
  have hP_valid : P.IsValid := hpriv.1
  sep_apply (show Assn.free (hp + rmValBuildPieceSpace P s) (T_full (s, d) P.size + (padSp + r)) =
      Assn.free (hp + P.encode.length + s) (T_full ((List.range s).length, d) P.size + (padSp + r)) by
    rw [hbpSp_eq, ← Nat.add_assoc, hrange_len])
  sep_step from (d, P, List.range s, padSp + r) -- hpAfterRec := recFullP(...)
  rw [hrange_len] at ‹hpAfterRec ≤ _›
  have htblLen_le : (encodeFolioTable entries).length ≤ T_sub P.size := by wr_omega
  have htblEnc_le : (encodeFolioTable entries).length ≤ folioTableEncBound a d P.size := by
    obtain ⟨hnd, hft⟩ := ‹∃ hnd : (List.range s).Nodup, IsFolioTable P (List.range s) hnd d entries›
    exact encodeFolioTable_length_le_bound (by rw [hrange_len]; wr_omega) hft
  sep_step -- tblPtr := mem[hpRec]
  sep_step -- tblLen := mem[hpRec + 1]
  sep_step -- tblCur := mem[stPtr + 5]
  have htbl_aux : tblOffPref.length = c ∧ tblDataPref.length + folioTableEncBound a d P.size ≤ tblCap ∧
      A.tblOff + (numC + 1) < 2 ^ w ∧ A.tblData + tblCap < 2 ^ w ∧ tblCap + 2 < 2 ^ w :=
    ⟨hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.1,
     hpre.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  clear hpre
  rcases htbl_aux with ⟨htop_len, htd_cap, htoW, htdW, htcW⟩
  have hto_padLen : (Wram.padList (numC + 1) tblOffPref).length = numC + 1 :=
    Wram.length_padList (by wr_omega)
  sep_step -- mem[tblOff + c] := tblCur
  have hto_next : (Wram.padList (numC + 1) tblOffPref).set c tblDataPref.length =
      Wram.padList (numC + 1) (tblOffPref ++ [tblDataPref.length]) := by
    rw [← htop_len]; exact Wram.padList_set_append (by wr_omega) _
  sep_apply (congrArg (Assn.list A.tblOff) hto_next)
  -- Split `tblData` at `tblDataPref.length` for `copyP`
  have htd_split : Assn.list A.tblData (Wram.padList tblCap tblDataPref) =
      Assn.list A.tblData tblDataPref *
      Assn.list (A.tblData + tblDataPref.length) (List.replicate (encodeFolioTable entries).length 0) *
      Assn.list (A.tblData + tblDataPref.length + (encodeFolioTable entries).length)
        (List.replicate (tblCap - (tblDataPref.length + (encodeFolioTable entries).length)) 0) := by
    rw [padList_split_append (k := (encodeFolioTable entries).length) (by wr_omega), Assn.list_append, Assn.list_append]
    simp only [List.length_append, List.length_replicate, Nat.add_assoc]
  sep_apply htd_split
  have hcopy_len : (encodeFolioTable entries).length =
      (List.replicate (encodeFolioTable entries).length 0).length := by simp
  sep_step from (encodeFolioTable entries, List.replicate (encodeFolioTable entries).length 0) -- copyP
  have htd_join : Assn.list A.tblData tblDataPref *
      Assn.list (A.tblData + tblDataPref.length) (encodeFolioTable entries) *
      Assn.list (A.tblData + tblDataPref.length + (encodeFolioTable entries).length)
        (List.replicate (tblCap - (tblDataPref.length + (encodeFolioTable entries).length)) 0) =
      Assn.list A.tblData (Wram.padList tblCap (tblDataPref ++ encodeFolioTable entries)) := by
    unfold Wram.padList
    rw [List.append_assoc, Assn.list_append, Assn.list_append, List.length_append]
    simp only [Nat.add_assoc, mul_assoc]
  sep_apply htd_join
  sep_step -- mem[stPtr + 5] := tblCur + tblLen
  sep_apply (show (A.stPtr + 5 ↦ tblLen + tblDataPref.length) =
      (A.stPtr + 5 ↦ tblDataPref.length + (encodeFolioTable entries).length) by
    congr 1; wr_omega)
  sep_apply (show Assn.free hpAfterRec (padSp + r) = Assn.free hpAfterRec r * Assn.free (hpAfterRec + r) padSp by
    rw [Nat.add_comm padSp r, free_split])
  sep_apply (free_le_gc (hpAfterRec + r) padSp)
  have hcr : (rmValBuildPieceCost P s : ℤ) + (T_full (s, d) P.size : ℤ) +
      (17 * (encodeFolioTable entries).length + 10 : ℤ) + 280 ≤
      (rmModOneRecCost T_sub a d P.size : ℤ) := by
    dsimp only [P, s, T_sub] at hT_le htblEnc_le hP_sz hsa ⊢
    unfold rmModOneRecCost rmValBuildPieceCost; push_cast; wr_omega
  refine SE.ret (EvalsTo.reg 19) rfl rfl ?_
  simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ arrs) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ lid') le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ outPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ entries) le_rfl)
  dsimp only
  have hret_pure : [arrs, d, c] = [arrs, d, c] ∧ lid'.length = G.n ∧
      hp + P.encode.length + s + 2 ≤ outPtr ∧
      outPtr + (encodeFolioTable entries).length ≤ hpAfterRec ∧
      hpAfterRec ≤ hp + (2 + 2 * P.size + a + T_sub P.size) ∧
      (encodeFolioTable entries).length ≤ T_sub P.size ∧
      (encodeFolioTable entries).length ≤ folioTableEncBound a d P.size ∧
      ∃ hnd : (List.range s).Nodup, IsFolioTable P (List.range s) hnd d entries :=
    ⟨rfl, ‹lid'.length = G.n›, by wr_omega, by wr_omega, by wr_omega, htblLen_le, htblEnc_le,
     ‹∃ hnd, IsFolioTable P (List.range s) hnd d entries›⟩
  rw [pure_eq_one' hret_pure, one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
    simp only [Expr.size]; rw [hrange_len] at *; dsimp only [P, s, T_sub] at hcr ⊢; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one]
  dsimp only [P, s]
  generalize Assn.list arrs A.toList = _R0
  generalize Assn.list A.e (edgeCells G.edges) = _R1
  generalize Assn.adj A.noff A.nlist numC N = _R2
  generalize Assn.adj A.voff A.vlist (numC + 1) (adjOf (vertPairs L G.n numC)) = _R3
  generalize Assn.adj A.eoff A.elist (numC + 1) (adjOf (edgePairs G L numC)) = _R4
  generalize Assn.list A.lid lid' = _R5
  generalize (A.stPtr + 2 ↦ hp) = _R6
  generalize (A.stPtr + 5 ↦ tblDataPref.length + (encodeFolioTable entries).length) = _R7
  generalize Assn.list A.tblOff (Wram.padList (numC + 1) (tblOffPref ++ [tblDataPref.length])) = _R8
  generalize Assn.list A.tblData (Wram.padList tblCap (tblDataPref ++ encodeFolioTable entries)) = _R9
  generalize Assn.list hp (bucketPieceGraph G L N numC c).encode = _R10
  generalize Assn.list (hp + (bucketPieceGraph G L N numC c).encode.length) (List.range (N c).length) = _R11
  generalize (hp + (bucketPieceGraph G L N numC c).encode.length + (N c).length ↦ outPtr) = _R12
  generalize (hp + (bucketPieceGraph G L N numC c).encode.length + (N c).length + 1 ↦ (encodeFolioTable entries).length) = _R13
  generalize Assn.block (hp + (bucketPieceGraph G L N numC c).encode.length + (N c).length + 2)
    (outPtr - (hp + (bucketPieceGraph G L N numC c).encode.length + (N c).length + 2)) = _R14
  generalize Assn.list outPtr (encodeFolioTable entries) = _R15
  generalize Assn.block (outPtr + (encodeFolioTable entries).length)
    (hpAfterRec - (outPtr + (encodeFolioTable entries).length)) = _R16
  generalize Assn.free hpAfterRec r = _R17
  exact le_of_eq (by ac_rfl)

/-! ## Section 4: `rmModOneRealProg` -/

/-- Part 2 of component `c`: runs `realizeFromSrcProg` on `(P_c, List.range s, entries_c)`,
stores `hpNext` at `stPtr + 2`, collapses `[hp, hPtr)`, and returns `hPtr`. -/
wram_def rmModOneRealProg (realizeP : ℕ) (arrs, d, c, hpAfterRec) {
  noff := mem[arrs + 1]
  stPtr := mem[arrs + 10]
  hp := mem[stPtr + 2]
  no0 := mem[noff + c]
  s := mem[noff + c + 1] - no0
  ce := mem[hp + 1]
  xPtr := hp + 2 + ce + ce
  hpRec := xPtr + s
  tblPtr := mem[hpRec]
  hpNext := realizeP(s, d, 0, hp, xPtr, 1, tblPtr, hpAfterRec)
  mem[stPtr + 2] := hpNext
  hPtr := mem[hpAfterRec]
  return hPtr
}

def RmModOneRealPre (w a : ℕ) (f : ℕ × ℕ → ℕ)
    (G : Graph) (R : Finset ℕ) (numC d : ℕ) (L : List ℕ) (N : ℕ → List ℕ)
    (c hp tblPtr hpAfterRec r arrs : ℕ) (_A : RmModArrs)
    (entries : List (ConcreteRow × RowWitness)) : Prop :=
  let eBound := rmModMaxBound f a d
  let P := bucketPieceGraph G L N numC c
  let s := (N c).length
  let hpRec := hp + P.encode.length + s
  G.IsValid ∧ Wram.IsCompOff G (R : Set ℕ) numC L N ∧
  c < numC ∧ s < a ∧
  hpRec + 2 ≤ tblPtr ∧ tblPtr + (encodeFolioTable entries).length ≤ hpAfterRec ∧
  (∃ hnd : (List.range s).Nodup, IsFolioTable P (List.range s) hnd d entries) ∧
  (∃ H₀ : Graph, H₀.IsSimple ∧ s ≤ H₀.n ∧ H₀.n ≤ eBound ∧
    matchesFolio s d (folioPresenceBools s d (entries.map Prod.fst)) H₀ = true) ∧
  arrs + 22 < 2 ^ w ∧
  hpAfterRec + (rmModRealSpaceBase a d eBound + P.size) + r < 2 ^ w ∧
  2 * G.m + 4 < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧
  eBound * eBound + 4 < 2 ^ w ∧
  (a + d) * (a + d) * 2 + 4 * (a + d) + 10 < 2 ^ w ∧
  (allCanonicalRowSpecs s d).length + 2 ^ ((s + d) * (s + d)) + 2 < 2 ^ w ∧
  (rowTable s d).length + 2 < 2 ^ w ∧
  maxRowBufLen s d + 4 < 2 ^ w

def rmModOneRealSpec (w a : ℕ) (f : ℕ × ℕ → ℕ) :
    Spec (Graph × Finset ℕ × ℕ × ℕ × List ℕ × (ℕ → List ℕ) ×
          ℕ × ℕ × ℕ × ℕ × ℕ × RmModArrs × List (ConcreteRow × RowWitness)) where
  pre := fun (G, R, numC, d, L, N, c, hp, tblPtr, hpAfterRec, r, A, entries) args =>
    ⨆ arrs : ℕ,
    let eBound := rmModMaxBound f a d
    let P := bucketPieceGraph G L N numC c
    let s := (N c).length
    let hpRec := hp + P.encode.length + s
    ⌜args = [arrs, d, c, hpAfterRec] ∧
      RmModOneRealPre w a f G R numC d L N c hp tblPtr hpAfterRec r arrs A entries⌝ *
    Assn.list arrs A.toList *
    Assn.adj A.noff A.nlist numC N *
    (A.stPtr + 2 ↦ hp) *
    Assn.list hp P.encode *
    Assn.list (hp + P.encode.length) (List.range s) *
    (hpRec ↦ tblPtr) * (hpRec + 1 ↦ (encodeFolioTable entries).length) *
    Assn.block (hpRec + 2) (tblPtr - (hpRec + 2)) *
    Assn.list tblPtr (encodeFolioTable entries) *
    Assn.block (tblPtr + (encodeFolioTable entries).length)
      (hpAfterRec - (tblPtr + (encodeFolioTable entries).length)) *
    Assn.free hpAfterRec ((rmModRealSpaceBase a d eBound + P.size) + r)
  post := fun (G, _R, numC, d, L, N, c, hp, _tblPtr, hpAfterRec, r, A, _entries) args hPtr =>
    ⨆ (arrs : ℕ) (H : Graph) (hpNext : ℕ),
    let eBound := rmModMaxBound f a d
    let P := bucketPieceGraph G L N numC c
    let s := (N c).length
    ⌜args = [arrs, d, c, hpAfterRec] ∧
      hp ≤ hPtr ∧ hPtr + H.encode.length ≤ hpNext ∧
      hpNext ≤ hpAfterRec + (rmModRealSpaceBase a d eBound + P.size) ∧
      H.IsSimple ∧ s ≤ H.n ∧ H.n ≤ eBound ∧
      folio H (Finset.range s) d = folio P (Finset.range s) d⌝ *
    Assn.list arrs A.toList *
    Assn.adj A.noff A.nlist numC N *
    (A.stPtr + 2 ↦ hpNext) *
    Assn.block hp (hPtr - hp) *
    Assn.list hPtr H.encode *
    Assn.block (hPtr + H.encode.length) (hpNext - (hPtr + H.encode.length)) *
    Assn.free hpNext r

private lemma merge_real_prefix {hp pcLen s hpRec tblPtr tblLen hpAfterRec hPtr hLen : ℕ}
    {P_enc X tblWords : List ℕ}
    (hP : P_enc.length = pcLen) (hX : X.length = s) (hT : tblWords.length = tblLen)
    (hrec : hpRec = hp + pcLen + s)
    (h1 : hpRec + 2 ≤ tblPtr) (h2 : tblPtr + tblLen ≤ hpAfterRec) (h3 : hpAfterRec + 2 ≤ hPtr) :
    Assn.list hp P_enc * Assn.list (hp + pcLen) X *
      (hpRec ↦ tblPtr) * (hpRec + 1 ↦ tblLen) *
      Assn.block (hpRec + 2) (tblPtr - (hpRec + 2)) * Assn.list tblPtr tblWords *
      Assn.block (tblPtr + tblLen) (hpAfterRec - (tblPtr + tblLen)) *
      (hpAfterRec ↦ hPtr) * (hpAfterRec + 1 ↦ hLen) *
      Assn.block (hpAfterRec + 2) (hPtr - (hpAfterRec + 2)) ≤
      Assn.block hp (hPtr - hp) := by
  have hA : (hpRec ↦ tblPtr) * (hpRec + 1 ↦ tblLen) *
      Assn.block (hpRec + 2) (tblPtr - (hpRec + 2)) * Assn.list tblPtr tblWords *
      Assn.block (tblPtr + tblLen) (hpAfterRec - (tblPtr + tblLen)) ≤
      Assn.block hpRec (hpAfterRec - hpRec) := by
    simpa only [hT] using headerOut_le_block (a := hpRec) (outPtr := tblPtr) (v := hpAfterRec)
      (xs := tblWords) h1 (by wr_omega)
  have hB : (hpAfterRec ↦ hPtr) * (hpAfterRec + 1 ↦ hLen) ≤ Assn.block hpAfterRec 2 :=
    le_trans (Assn.mul_le_mul_of_le (pt_le_block hpAfterRec hPtr) (pt_le_block (hpAfterRec + 1) hLen))
      (le_of_eq (block_merge_eq (a := hpAfterRec) (n := 1) (m := 1) rfl))
  calc _ = Assn.list hp P_enc * Assn.list (hp + pcLen) X *
            ((hpRec ↦ tblPtr) * (hpRec + 1 ↦ tblLen) *
              Assn.block (hpRec + 2) (tblPtr - (hpRec + 2)) * Assn.list tblPtr tblWords *
              Assn.block (tblPtr + tblLen) (hpAfterRec - (tblPtr + tblLen))) *
            ((hpAfterRec ↦ hPtr) * (hpAfterRec + 1 ↦ hLen)) *
            Assn.block (hpAfterRec + 2) (hPtr - (hpAfterRec + 2)) := by ac_rfl
    _ ≤ Assn.block hp pcLen * Assn.block (hp + pcLen) s * Assn.block hpRec (hpAfterRec - hpRec) *
          Assn.block hpAfterRec 2 * Assn.block (hpAfterRec + 2) (hPtr - (hpAfterRec + 2)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.list_le_block hP) (Assn.list_le_block hX)) hA) hB) le_rfl
    _ = Assn.block hp (hPtr - hp) := by
        rw [block_merge_eq rfl, block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
          block_merge_eq (by wr_omega)]
        exact congrArg (Assn.block hp) (by wr_omega)

theorem rmModOneReal_meets {w a : ℕ} {f : ℕ × ℕ → ℕ}
    {prog : Program} {fIdx realizeP : ℕ}
    (hproc : prog.procs[fIdx]? = some (rmModOneRealProg realizeP))
    (hreal : Meets w prog realizeP ((realizeFromSrcSpec w).withCost fun x _ =>
      realizeFromSrcCost x.2.1.length x.2.2.1 x.2.2.2.1 x.1.n x.1.m x.2.2.2.2.2.1)) :
    Meets w prog fIdx ((rmModOneRealSpec w a f).withCost fun x _ =>
      rmModOneRealCost a x.2.2.2.1 (rmModMaxBound f a x.2.2.2.1)
        (bucketPieceGraph x.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2.2.1).size) := by
  sep_enter ⟨G, R, numC, d, L, N, c, hp, tblPtr, hpAfterRec, r, A, entries⟩ with hpre
  wr_set eBound := rmModMaxBound f a d
  wr_set P := bucketPieceGraph G L N numC c
  wr_set s := (N c).length
  wr_set hpRec := hp + P.encode.length + s
  have hG : G.IsValid := hpre.1
  have hComp : Wram.IsCompOff G (R : Set ℕ) numC L N := hpre.2.1
  have hc : c < numC := hpre.2.2.1
  have hsa : s < a := hpre.2.2.2.1
  have htbl_lo : hpRec + 2 ≤ tblPtr := hpre.2.2.2.2.1
  have htbl_hi : tblPtr + (encodeFolioTable entries).length ≤ hpAfterRec := hpre.2.2.2.2.2.1
  obtain ⟨hnd_r, hft⟩ := hpre.2.2.2.2.2.2.1
  have hex_H0 := hpre.2.2.2.2.2.2.2.1
  have harrsW : arrs + 22 < 2 ^ w := hpre.2.2.2.2.2.2.2.2.1
  have hhpW : hpAfterRec + (rmModRealSpaceBase a d eBound + P.size) + r < 2 ^ w :=
    hpre.2.2.2.2.2.2.2.2.2.1
  have hP_enc : P.encode.length = 2 + 2 * P.m := graph_encode_length P
  have hP_nm : P.n ≤ G.n ∧ P.m ≤ G.m := bucketPieceGraph_n_m_le hComp hc
  have hpriv := bucketPieceGraph_priv_conn_and_adj hG hComp hc
  have hP_valid : P.IsValid := hpriv.1
  have hs_le_Pn : s ≤ P.n := hpriv.2.1
  have hrsp_le : realizeFromSrcSpace s d eBound P.n ≤ rmModRealSpaceBase a d eBound + P.size := by
    have h1 := realizeFromSrcSpace_le_mod a d eBound (gn := P.n) hsa
    have h2 : P.n ≤ P.size := Nat.le_add_right P.n P.m
    wr_omega
  wr_set padSp := rmModRealSpaceBase a d eBound + P.size - realizeFromSrcSpace s d eBound P.n
  have hsp_split : (rmModRealSpaceBase a d eBound + P.size) + r =
      realizeFromSrcSpace s d eBound P.n + (padSp + r) := by dsimp only [padSp]; wr_omega
  have hALen : A.toList.length = 22 := A.toList_length
  have hNoff_len : (offsets numC N).length = numC + 1 := length_offsets numC N
  have hNoff := offsets_getElem_start'' numC N hc
  have hP_enc_get1 : P.encode[1]'(by rw [hP_enc]; wr_omega) = P.m := rfl
  sep_step -- noff
  sep_step -- stPtr
  simp only [RmModArrs.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hnoff hstPtr
  subst hnoff hstPtr
  sep_step -- hp
  sep_apply (adj_eq A.noff A.nlist numC N).symm
  sep_step -- no0
  rw [hNoff.1] at hno0; subst hno0
  sep_step -- s
  rw [hNoff.2] at hs_1; simp only [Nat.add_sub_cancel_left] at hs_1; subst hs_1
  sep_apply adj_eq A.noff A.nlist numC N
  sep_step -- ce := mem[hp + 1]
  rw [hP_enc_get1] at hce; subst hce
  sep_step -- xPtr := hp + 2 + ce + ce
  have hxPtr_eq : xPtr = hp + P.encode.length := by wr_omega
  subst hxPtr_eq
  sep_step -- hpRec := xPtr + s
  have hhpRec_eq : hpRec_1 = hpRec := by dsimp only [hpRec]; wr_omega
  subst hhpRec_eq
  sep_step -- tblPtr := mem[hpRec]
  have hrange_len : (List.range s).length = s := List.length_range
  have hsd_le : s + d ≤ a + d := by wr_omega
  have hsd2_le : (s + d) * (s + d) ≤ (a + d) * (a + d) := Nat.mul_le_mul hsd_le hsd_le
  have hK2_a := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrealPre : RealizeFromSrcPre w P (List.range s) d eBound 0 (.inl (.inr entries)) (padSp + r)
      hp (hp + P.encode.length) tblPtr hpAfterRec := by
    refine ⟨hP_valid, List.nodup_range, fun v hv => lt_of_lt_of_le (List.mem_range.mp hv) hs_le_Pn,
      ?_, Or.inl rfl, ?_, ?_, by wr_omega, by wr_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨H₀, _, h1, h2, _⟩ := hex_H0; simp only [hrange_len]; wr_omega
    · refine ⟨fun R hR => ?_, fun e he => ?_, by simpa [rowSrcWords] using (by wr_omega : tblPtr + (encodeFolioTable entries).length < 2 ^ w), ?_⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hR
        have h1 := concreteRow_n_le (hft.1 e he).1 (hft.1 e he).2.1
        have h2 := concreteRow_m_le (hft.1 e he).1 (hft.1 e he).2.1
        have hK2s : (s + d) * (s + d) * 2 + 4 * (s + d) + 10 < 2 ^ w := by wr_omega
        exact ⟨(hft.1 e he).1, by rw [hrange_len] at h1; wr_omega, by rw [hrange_len] at h2; wr_omega⟩
      · have hv := (hft.1 e he).2.2
        exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
      · have hle : entries.length ≤ (allCanonicalRowSpecs (N c).length d).length := by
          have h := isFolioTable_length_le hft
          have hl : (List.range (N c).length).length = (N c).length := List.length_range
          rw [hl] at h
          exact h
        have hnrW : (allCanonicalRowSpecs (N c).length d).length +
            2 ^ (((N c).length + d) * ((N c).length + d)) + 2 < 2 ^ w :=
          hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simp only [rowSrcRows, List.length_map]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hle 2)
          (Nat.lt_of_le_of_lt
            (Nat.add_le_add_right
              (Nat.le_add_right (allCanonicalRowSpecs (N c).length d).length
                (2 ^ (((N c).length + d) * ((N c).length + d)))) 2)
            hnrW)
    · rw [hrange_len]
      simpa only [realizeSrcVec, rowSrcRows, Nat.zero_ne_one, ↓reduceIte] using hex_H0
    · rw [hrange_len]; dsimp only [padSp]; wr_omega
    · have := hpre.2.2.2.2.2.2.2.2.2.2.1; wr_omega
    · have := hpre.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
    · exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [hrange_len]; dsimp only [s] at hsd_le hsd2_le hK2_a ⊢; wr_omega
    · rw [hrange_len]; exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [hrange_len]; exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [hrange_len]; exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hpre
  rw [hsp_split]
  sep_apply (show Assn.free hpAfterRec (realizeFromSrcSpace s d eBound P.n + (padSp + r)) =
      Assn.free hpAfterRec (realizeFromSrcSpace (List.range s).length d eBound P.n + (padSp + r)) by
    rw [hrange_len])
  sep_step from (P, List.range s, d, eBound, 0, .inl (.inr entries), padSp + r) -- hpNext := realizeP(...)
  clear hrealPre
  have hle_Hn : s ≤ H.n := by simpa only [hrange_len] using ‹(List.range s).length ≤ H.n›
  have hhpNext_le : hpNext ≤ hpAfterRec + realizeFromSrcSpace s d eBound P.n := by
    simpa only [hrange_len] using ‹hpNext ≤ hpAfterRec + realizeFromSrcSpace (List.range s).length d eBound P.n›
  have hmatch : matchesFolio s d (folioPresenceBools s d (entries.map Prod.fst)) H = true := by
    simpa only [hrange_len, realizeSrcVec, rowSrcRows, Nat.zero_ne_one, ↓reduceIte] using h_8
  sep_step -- mem[stPtr + 2] := hpNext
  sep_step -- hPtr := mem[hpAfterRec]
  sep_apply (show Assn.free hpNext (padSp + r) = Assn.free hpNext r * Assn.free (hpNext + r) padSp by
    rw [Nat.add_comm padSp r, free_split])
  sep_apply (free_le_gc (hpNext + r) padSp)
  sep_apply (merge_real_prefix (hp := hp) (pcLen := P.encode.length) (s := s) (hpRec := hpRec)
    (tblPtr := tblPtr) (tblLen := (encodeFolioTable entries).length) (hpAfterRec := hpAfterRec)
    (hPtr := outPtr) rfl hrange_len rfl rfl htbl_lo htbl_hi (by wr_omega))
  have hH_fol : folio H (Finset.range s) d = folio P (Finset.range s) d :=
    (matchesFolio_iff_folio_range_eq hft hle_Hn).mp hmatch
  have hrc_le := realizeFromSrcCost_le_mod (a := a) (eBound := eBound) hsa hft
  have hcr : (realizeFromSrcCost s d eBound P.n P.m (.inl (.inr entries)) : ℤ) + 140 ≤
      (rmModOneRealCost a d eBound P.size : ℤ) := by
    dsimp only [eBound, P, s] at hrc_le ⊢
    unfold rmModOneRealCost; push_cast; wr_omega
  refine SE.ret (EvalsTo.reg 14) rfl rfl ?_
  simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ arrs) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ H) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hpNext) le_rfl)
  dsimp only
  have hret_pure : [arrs, d, c, hpAfterRec] = [arrs, d, c, hpAfterRec] ∧
      hp ≤ outPtr ∧ outPtr + H.encode.length ≤ hpNext ∧
      hpNext ≤ hpAfterRec + (rmModRealSpaceBase a d eBound + P.size) ∧
      H.IsSimple ∧ s ≤ H.n ∧ H.n ≤ eBound ∧
      folio H (Finset.range s) d = folio P (Finset.range s) d :=
    ⟨rfl, by dsimp only [hpRec] at *; wr_omega, by wr_omega, by wr_omega,
     ‹H.IsSimple›, hle_Hn, ‹H.n ≤ eBound›, hH_fol⟩
  rw [pure_eq_one' hret_pure, one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
    simp only [Expr.size]; rw [hrange_len]; dsimp only [P, s, eBound] at hcr ⊢; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one]
  generalize Assn.list arrs A.toList = _M0
  generalize Assn.adj A.noff A.nlist numC N = _M1
  generalize (A.stPtr + 2 ↦ hpNext) = _M2
  generalize Assn.block hp (outPtr - hp) = _M3
  generalize Assn.list outPtr H.encode = _M4
  generalize Assn.block (outPtr + H.encode.length) (hpNext - (outPtr + H.encode.length)) = _M5
  generalize Assn.free hpNext r = _M6
  exact le_of_eq (by ac_rfl)

/-! ## Section 5: `rmModOneGlueAProg` and `rmModOneGlueBProg` -/

/-- Part 3 of component `c`: records `repN[c]`, `repPrivOff[c]`, fills `vOwner`, emits mapped
edges into `outE`, records `eSup/eLocU/eLocV`, and updates `stPtr[0..1]`. -/
wram_def rmModOneGlueAProg (emitRepP fillP fillEdgeMetaP : ℕ) (arrs, c, hPtr) {
  noff := mem[arrs + 1]
  nlist := mem[arrs + 2]
  embR := mem[arrs + 8]
  outE := mem[arrs + 9]
  stPtr := mem[arrs + 10]
  vOwner := mem[arrs + 11]
  eSup := mem[arrs + 12]
  eLocU := mem[arrs + 13]
  eLocV := mem[arrs + 14]
  repN := mem[arrs + 15]
  repPrivOff := mem[arrs + 16]
  no0 := mem[noff + c]
  s := mem[noff + c + 1] - no0
  hn := mem[hPtr]
  curN := mem[stPtr]
  curM := mem[stPtr + 1]
  mem[repN + c] := hn
  mem[repPrivOff + c] := curN
  d1 := fillP(vOwner + curN, hn - s, c + 1)
  newM := emitRepP(hPtr, s, nlist, no0, embR, outE, curN, curM)
  d2 := fillEdgeMetaP(c, hPtr, curM, eSup, eLocU, eLocV)
  mem[stPtr] := curN + (hn - s)
  mem[stPtr + 1] := newM
  return 0
}

def RmModOneGlueAPre (w M : ℕ) (numC : ℕ) (N : ℕ → List ℕ) (embRList : List ℕ)
    (c : ℕ) (H : Graph) (es : List (ℕ × ℕ))
    (vOwnerPref eSupPref eLocUPref eLocVPref repNPref repPrivOffPref : List ℕ)
    (capV capE arrs hPtr : ℕ) (A : RmModArrs) : Prop :=
  c < numC ∧ H.IsSimple ∧ (N c).length ≤ H.n ∧ H.n ≤ M ∧
  (∀ x ∈ N c, x < embRList.length) ∧
  vOwnerPref.length + (H.n - (N c).length) ≤ capV ∧
  eSupPref.length = es.length ∧ eLocUPref.length = es.length ∧ eLocVPref.length = es.length ∧
  es.length + H.m ≤ capE ∧
  repNPref.length = c ∧ repPrivOffPref.length = c ∧
  arrs + 22 < 2 ^ w ∧ hPtr + H.encode.length < 2 ^ w ∧
  A.vOwner + capV < 2 ^ w ∧ A.eSup + capE < 2 ^ w ∧
  A.eLocU + capE < 2 ^ w ∧ A.eLocV + capE < 2 ^ w ∧
  A.repN + numC < 2 ^ w ∧ A.repPrivOff + numC < 2 ^ w ∧
  vOwnerPref.length + H.n < 2 ^ w ∧ capE + 2 < 2 ^ w ∧
  numC + 2 < 2 ^ w ∧ 2 * H.m + 4 < 2 ^ w ∧ 2 < 2 ^ w

def rmModOneGlueASpec (w M : ℕ) :
    Spec (ℕ × (ℕ → List ℕ) × List ℕ × ℕ × Graph × List (ℕ × ℕ) ×
          List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
          ℕ × ℕ × RmModArrs) where
  pre := fun (numC, N, embRList, c, H, es, vOwnerPref, eSupPref, eLocUPref, eLocVPref,
              repNPref, repPrivOffPref, capV, capE, A) args =>
    ⨆ (arrs : ℕ) (hPtr : ℕ),
    ⌜args = [arrs, c, hPtr] ∧
      RmModOneGlueAPre w M numC N embRList c H es vOwnerPref eSupPref eLocUPref eLocVPref
        repNPref repPrivOffPref capV capE arrs hPtr A⌝ *
    Assn.list arrs A.toList *
    Assn.adj A.noff A.nlist numC N *
    Assn.list A.embR embRList *
    Assn.list hPtr H.encode *
    Assn.list A.outE (Wram.padList (capE + capE) (edgeCells es)) *
    (A.stPtr ↦ vOwnerPref.length) * (A.stPtr + 1 ↦ es.length) *
    Assn.list A.vOwner (Wram.padList capV vOwnerPref) *
    Assn.list A.eSup (Wram.padList capE eSupPref) *
    Assn.list A.eLocU (Wram.padList capE eLocUPref) *
    Assn.list A.eLocV (Wram.padList capE eLocVPref) *
    Assn.list A.repN (Wram.padList numC repNPref) *
    Assn.list A.repPrivOff (Wram.padList numC repPrivOffPref)
  post := fun (numC, N, embRList, c, H, es, vOwnerPref, eSupPref, eLocUPref, eLocVPref,
               repNPref, repPrivOffPref, capV, capE, A) args res =>
    ⨆ (arrs : ℕ) (hPtr : ℕ),
    let s := (N c).length
    let mapped := mapRepEdges N (fun x => embRList.getD x 0) c vOwnerPref.length H
    ⌜args = [arrs, c, hPtr] ∧ res = 0⌝ *
    Assn.list arrs A.toList *
    Assn.adj A.noff A.nlist numC N *
    Assn.list A.embR embRList *
    Assn.list hPtr H.encode *
    Assn.list A.outE (Wram.padList (capE + capE) (edgeCells (es ++ mapped))) *
    (A.stPtr ↦ vOwnerPref.length + (H.n - s)) * (A.stPtr + 1 ↦ (es ++ mapped).length) *
    Assn.list A.vOwner (Wram.padList capV (vOwnerPref ++ List.replicate (H.n - s) (c + 1))) *
    Assn.list A.eSup (Wram.padList capE (eSupPref ++ List.replicate H.m (c + 1))) *
    Assn.list A.eLocU (Wram.padList capE (eLocUPref ++ H.edges.map Prod.fst)) *
    Assn.list A.eLocV (Wram.padList capE (eLocVPref ++ H.edges.map Prod.snd)) *
    Assn.list A.repN (Wram.padList numC (repNPref ++ [H.n])) *
    Assn.list A.repPrivOff (Wram.padList numC (repPrivOffPref ++ [vOwnerPref.length]))

theorem rmModOneGlueA_meets {w M : ℕ} {prog : Program} {f emitRepP fillP fillEdgeMetaP : ℕ}
    (hproc : prog.procs[f]? = some (rmModOneGlueAProg emitRepP fillP fillEdgeMetaP))
    (hemitRep : Meets w prog emitRepP ((emitReplacementSpec w).withCost fun x _ => 110 * x.1.m + 30))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hmeta : Meets w prog fillEdgeMetaP ((fillPieceEdgeMetaSpec w).withCost fun x _ => fillPieceEdgeMetaCost x.2.1.m)) :
    Meets w prog f ((rmModOneGlueASpec w M).withCost fun _ _ => rmModOneGlueACost M) := by
  sep_enter ⟨numC, N, embRList, c, H, es, vOwnerPref, eSupPref, eLocUPref, eLocVPref,
    repNPref, repPrivOffPref, capV, capE, A⟩ with hpre
  rcases hpre with ⟨hc, hH_simp, hsH, hHM, hNemb, hvCap, hesLen, hluLen, hlvLen, heCap,
    hrnLen, hrpoLen, harrsW, hhW, hvoW, hesW, hluW, hlvW, hrnW, hrpoW, hcurNW, hcapEW,
    hnumCW, h2mW, hw2⟩
  wr_set s := (N c).length
  have hALen : A.toList.length = 22 := A.toList_length
  have hNoff_len : (offsets numC N).length = numC + 1 := length_offsets numC N
  have hNoff := offsets_getElem_start'' numC N hc
  have hH_valid : H.IsValid := hH_simp.1
  have hH_enc : H.encode.length = 2 + 2 * H.m := graph_encode_length H
  have hH_m_le : H.m ≤ M * M := le_trans (isSimple_m_le_sq hH_simp) (Nat.mul_le_mul hHM hHM)
  have hrepN_padLen : (Wram.padList numC repNPref).length = numC := Wram.length_padList (by wr_omega)
  have hrepP_padLen : (Wram.padList numC repPrivOffPref).length = numC := Wram.length_padList (by wr_omega)
  sep_step -- noff
  sep_step -- nlist
  sep_step -- embR
  sep_step -- outE
  sep_step -- stPtr
  sep_step -- vOwner
  sep_step -- eSup
  sep_step -- eLocU
  sep_step -- eLocV
  sep_step -- repN
  sep_step -- repPrivOff
  simp only [RmModArrs.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hnoff hnlist hembR houtE hstPtr hvOwner heSup heLocU heLocV hrepN hrepPrivOff
  subst hnoff hnlist hembR houtE hstPtr hvOwner heSup heLocU heLocV hrepN hrepPrivOff
  sep_apply (adj_eq A.noff A.nlist numC N).symm
  sep_step -- no0
  rw [hNoff.1] at hno0; subst hno0
  sep_step -- s
  rw [hNoff.2] at hs_1; simp only [Nat.add_sub_cancel_left] at hs_1; subst hs_1
  sep_step -- hn := mem[hPtr]
  have hhn_eq : hn = H.n := by rw [‹hn = _›]; rfl
  subst hhn_eq
  sep_step -- curN := mem[stPtr]
  sep_step -- curM := mem[stPtr + 1]
  sep_step -- mem[repN + c] := hn
  have hrn_next : (Wram.padList numC repNPref).set c H.n = Wram.padList numC (repNPref ++ [H.n]) := by
    rw [← hrnLen]; exact Wram.padList_set_append (by wr_omega) _
  sep_apply (congrArg (Assn.list A.repN) hrn_next)
  sep_step -- mem[repPrivOff + c] := curN
  have hrpo_next : (Wram.padList numC repPrivOffPref).set c vOwnerPref.length =
      Wram.padList numC (repPrivOffPref ++ [vOwnerPref.length]) := by
    rw [← hrpoLen]; exact Wram.padList_set_append (by wr_omega) _
  sep_apply (congrArg (Assn.list A.repPrivOff) hrpo_next)
  -- Split `vOwner` for `fillP`
  have hvo_split : Assn.list A.vOwner (Wram.padList capV vOwnerPref) =
      Assn.list A.vOwner vOwnerPref *
      Assn.list (A.vOwner + vOwnerPref.length) (List.replicate (H.n - s) 0) *
      Assn.list (A.vOwner + vOwnerPref.length + (H.n - s))
        (List.replicate (capV - (vOwnerPref.length + (H.n - s))) 0) := by
    rw [padList_split_append hvCap, Assn.list_append, Assn.list_append]
    simp only [List.length_append, List.length_replicate, Nat.add_assoc]
  sep_apply hvo_split
  have hrep_len : H.n - (N c).length = (List.replicate (H.n - s) 0).length := by
    simp only [List.length_replicate, s]
  sep_step from (List.replicate (H.n - s) 0, c + 1) -- fillP
  have hvo_join : Assn.list A.vOwner vOwnerPref *
      Assn.list (A.vOwner + vOwnerPref.length) (List.replicate (List.replicate (H.n - s) 0).length (c + 1)) *
      Assn.list (A.vOwner + vOwnerPref.length + (H.n - s))
        (List.replicate (capV - (vOwnerPref.length + (H.n - s))) 0) =
      Assn.list A.vOwner (Wram.padList capV (vOwnerPref ++ List.replicate (H.n - s) (c + 1))) := by
    unfold Wram.padList
    rw [List.length_replicate, List.append_assoc, Assn.list_append, Assn.list_append,
      List.length_append, List.length_replicate]
    simp only [Nat.add_assoc, mul_assoc]
  sep_apply hvo_join
  sep_step from (H, numC, N, embRList, c, es, capE, vOwnerPref.length) -- newM := emitRepP(...)
  have hnm_eq : newM = (es ++ mapRepEdges N (fun x => embRList.getD x 0) c vOwnerPref.length H).length := ‹newM = _›
  subst hnm_eq
  sep_apply adj_eq A.noff A.nlist numC N
  have hmeta_arg : eSupPref.length = es.length := hesLen
  sep_step from (c, H, eSupPref, eLocUPref, eLocVPref, capE) -- fillEdgeMetaP(...)
  sep_step -- mem[stPtr] := curN + (hn - s)
  sep_step -- mem[stPtr + 1] := newM
  have hcr : (14 * (H.n - s) + 10 : ℤ) + (110 * H.m + 30) + (fillPieceEdgeMetaCost H.m : ℤ) + 220 ≤
      (rmModOneGlueACost M : ℤ) := by
    unfold rmModOneGlueACost fillPieceEdgeMetaCost
    have h1 : 170 * H.m ≤ 170 * (M * M) := Nat.mul_le_mul_left 170 hH_m_le
    push_cast; wr_omega
  refine SE.ret (EvalsTo.const (by wr_omega)) rfl rfl ?_
  simp only [Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ arrs) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hPtr) le_rfl)
  dsimp only
  rw [pure_eq_one' (⟨rfl, rfl⟩ : [arrs, c, hPtr] = [arrs, c, hPtr] ∧ (0 : ℕ) = 0), one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
    simp only [Expr.size, List.length_replicate]; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one]
  generalize Assn.list arrs A.toList = _A0
  generalize Assn.adj A.noff A.nlist numC N = _A1
  generalize Assn.list A.embR embRList = _A2
  generalize Assn.list hPtr H.encode = _A3
  generalize Assn.list A.outE (Wram.padList (capE + capE) (edgeCells (es ++ mapRepEdges N (fun x => embRList.getD x 0) c vOwnerPref.length H))) = _A4
  generalize (A.stPtr ↦ vOwnerPref.length + (H.n - s)) = _A5
  generalize (A.stPtr + 1 ↦ (es ++ mapRepEdges N (fun x => embRList.getD x 0) c vOwnerPref.length H).length) = _A6
  generalize Assn.list A.vOwner (Wram.padList capV (vOwnerPref ++ List.replicate (H.n - s) (c + 1))) = _A7
  generalize Assn.list A.eSup (Wram.padList capE (eSupPref ++ List.replicate H.m (c + 1))) = _A8
  generalize Assn.list A.eLocU (Wram.padList capE (eLocUPref ++ H.edges.map Prod.fst)) = _A9
  generalize Assn.list A.eLocV (Wram.padList capE (eLocVPref ++ H.edges.map Prod.snd)) = _A10
  generalize Assn.list A.repN (Wram.padList numC (repNPref ++ [H.n])) = _A11
  generalize Assn.list A.repPrivOff (Wram.padList numC (repPrivOffPref ++ [vOwnerPref.length])) = _A12
  exact le_of_eq (by ac_rfl)

/-- Part 4 of component `c`: records `origVOff[c]`, copies mapped terminals into `portsData` and
original vertices into `origVData`, advances `stPtr[4]`, and updates `eMax` in `stPtr[3]`. -/
wram_def rmModOneGlueBProg (copyPortsP copyOrigVP updMaxP : ℕ) (arrs, c, hPtr) {
  noff := mem[arrs + 1]
  nlist := mem[arrs + 2]
  voff := mem[arrs + 3]
  vlist := mem[arrs + 4]
  embR := mem[arrs + 8]
  stPtr := mem[arrs + 10]
  portsData := mem[arrs + 17]
  origVOff := mem[arrs + 18]
  origVData := mem[arrs + 19]
  no0 := mem[noff + c]
  s := mem[noff + c + 1] - no0
  vo0 := mem[voff + c]
  cv := mem[voff + c + 1] - vo0
  ovCur := mem[stPtr + 4]
  mem[origVOff + c] := ovCur
  d1 := copyPortsP(nlist, no0, s, embR, portsData + no0)
  d2 := copyOrigVP(nlist, no0, s, vlist, vo0, cv, origVData + ovCur)
  mem[stPtr + 4] := ovCur + s + cv
  hn := mem[hPtr]
  d3 := updMaxP(stPtr + 3, hn)
  return 0
}

def RmModOneGlueBPre (w a M : ℕ) (G : Graph) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ)
    (embRList : List ℕ) (c : ℕ) (H : Graph)
    (portsPref origVOffPref origVDataPref : List ℕ)
    (portsCap origVCap eMax arrs hPtr : ℕ) (A : RmModArrs) : Prop :=
  let V := adjOf (vertPairs L G.n numC)
  c < numC ∧ (N c).length < a ∧ H.n ≤ M ∧ eMax ≤ M ∧
  (∀ x ∈ N c, x < embRList.length) ∧
  portsPref.length = start N c ∧ portsPref.length + (N c).length ≤ portsCap ∧
  origVOffPref.length = c ∧
  origVDataPref.length + ((N c).length + (V c).length) ≤ origVCap ∧
  arrs + 22 < 2 ^ w ∧ hPtr + H.encode.length < 2 ^ w ∧
  A.nlist + start N numC < 2 ^ w ∧ A.vlist + start V (numC + 1) < 2 ^ w ∧
  A.embR + embRList.length < 2 ^ w ∧
  A.portsData + portsCap < 2 ^ w ∧
  A.origVOff + (numC + 1) < 2 ^ w ∧ A.origVData + origVCap < 2 ^ w ∧
  a + 2 < 2 ^ w ∧ M + 2 < 2 ^ w ∧ origVCap + 2 < 2 ^ w ∧ 2 < 2 ^ w

def rmModOneGlueBSpec (w a M : ℕ) :
    Spec (Graph × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × ℕ × Graph ×
          List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × RmModArrs) where
  pre := fun (G, numC, L, N, embRList, c, H, portsPref, origVOffPref, origVDataPref,
              portsCap, origVCap, eMax, A) args =>
    ⨆ (arrs : ℕ) (hPtr : ℕ),
    let V := adjOf (vertPairs L G.n numC)
    ⌜args = [arrs, c, hPtr] ∧
      RmModOneGlueBPre w a M G numC L N embRList c H portsPref origVOffPref origVDataPref
        portsCap origVCap eMax arrs hPtr A⌝ *
    Assn.list arrs A.toList *
    Assn.adj A.noff A.nlist numC N *
    Assn.adj A.voff A.vlist (numC + 1) V *
    Assn.list A.embR embRList *
    Assn.list hPtr H.encode *
    (A.stPtr + 3 ↦ eMax) * (A.stPtr + 4 ↦ origVDataPref.length) *
    Assn.list A.portsData (Wram.padList portsCap portsPref) *
    Assn.list A.origVOff (Wram.padList (numC + 1) origVOffPref) *
    Assn.list A.origVData (Wram.padList origVCap origVDataPref)
  post := fun (G, numC, L, N, embRList, c, H, portsPref, origVOffPref, origVDataPref,
               portsCap, origVCap, eMax, A) args res =>
    ⨆ (arrs : ℕ) (hPtr : ℕ),
    let V := adjOf (vertPairs L G.n numC)
    ⌜args = [arrs, c, hPtr] ∧ res = 0⌝ *
    Assn.list arrs A.toList *
    Assn.adj A.noff A.nlist numC N *
    Assn.adj A.voff A.vlist (numC + 1) V *
    Assn.list A.embR embRList *
    Assn.list hPtr H.encode *
    (A.stPtr + 3 ↦ max eMax H.n) * (A.stPtr + 4 ↦ origVDataPref.length + (N c).length + (V c).length) *
    Assn.list A.portsData (Wram.padList portsCap (portsPref ++ (N c).map fun x => embRList.getD x 0)) *
    Assn.list A.origVOff (Wram.padList (numC + 1) (origVOffPref ++ [origVDataPref.length])) *
    Assn.list A.origVData (Wram.padList origVCap (origVDataPref ++ (N c ++ V c)))

theorem rmModOneGlueB_meets {w a M : ℕ} {prog : Program} {f copyPortsP copyOrigVP updMaxP : ℕ}
    (hproc : prog.procs[f]? = some (rmModOneGlueBProg copyPortsP copyOrigVP updMaxP))
    (hcp : Meets w prog copyPortsP ((copyMappedPortsSpec w).withCost fun x _ =>
      copyMappedPortsCost (x.2.1 x.2.2.1).length))
    (hcov : Meets w prog copyOrigVP ((copyOrigVertsSpec w).withCost fun x _ =>
      copyOrigVertsCost (x.2.1 x.2.2.2).length (x.2.2.1 x.2.2.2).length))
    (hum : Meets w prog updMaxP ((updateMaxSpec w).withCost fun _ _ => 30)) :
    Meets w prog f ((rmModOneGlueBSpec w a M).withCost fun x _ =>
      rmModOneGlueBCost a (bucketPieceGraph x.1 x.2.2.1 x.2.2.2.1 x.2.1 x.2.2.2.2.2.1).size) := by
  sep_enter ⟨G, numC, L, N, embRList, c, H, portsPref, origVOffPref, origVDataPref,
    portsCap, origVCap, eMax, A⟩ with hpre
  rcases hpre with ⟨hc, hsa, hHM, heMaxM, hNemb, hpLen, hpCap, hovoLen, hovCap,
    harrsW, hhW, hnlW, hvlW, hembW, hpdW, hovoW, hovdW, haW, hMW, hovcW, hw2⟩
  wr_set V := adjOf (vertPairs L G.n numC)
  wr_set s := (N c).length
  wr_set cv := (V c).length
  have hc1 : c < numC + 1 := by wr_omega
  have hALen : A.toList.length = 22 := A.toList_length
  have hNoff_len : (offsets numC N).length = numC + 1 := length_offsets numC N
  have hVoff_len : (offsets (numC + 1) V).length = numC + 2 := length_offsets (numC + 1) V
  have hNoff := offsets_getElem_start'' numC N hc
  have hVoff := offsets_getElem_start'' (numC + 1) V hc1
  have hH_enc : 0 < H.encode.length := by simp [Graph.encode]
  have hovo_padLen : (Wram.padList (numC + 1) origVOffPref).length = numC + 1 :=
    Wram.length_padList (by wr_omega)
  sep_step -- noff
  sep_step -- nlist
  sep_step -- voff
  sep_step -- vlist
  sep_step -- embR
  sep_step -- stPtr
  sep_step -- portsData
  sep_step -- origVOff
  sep_step -- origVData
  simp only [RmModArrs.toList, List.getElem_cons_zero, List.getElem_cons_succ] at hnoff hnlist hvoff hvlist hembR hstPtr hportsData horigVOff horigVData
  subst hnoff hnlist hvoff hvlist hembR hstPtr hportsData horigVOff horigVData
  sep_apply (adj_eq A.noff A.nlist numC N).symm
  sep_apply (adj_eq A.voff A.vlist (numC + 1) V).symm
  sep_step -- no0
  rw [hNoff.1] at hno0; subst hno0
  sep_step -- s
  rw [hNoff.2] at hs_1; simp only [Nat.add_sub_cancel_left] at hs_1; subst hs_1
  sep_step -- vo0
  rw [hVoff.1] at hvo0; subst hvo0
  sep_step -- cv
  rw [hVoff.2] at hcv_1; simp only [Nat.add_sub_cancel_left] at hcv_1; subst hcv_1
  sep_step -- ovCur
  sep_step -- mem[origVOff + c] := ovCur
  have hovo_next : (Wram.padList (numC + 1) origVOffPref).set c origVDataPref.length =
      Wram.padList (numC + 1) (origVOffPref ++ [origVDataPref.length]) := by
    rw [← hovoLen]; exact Wram.padList_set_append (by wr_omega) _
  sep_apply (congrArg (Assn.list A.origVOff) hovo_next)
  -- Split `portsData` at `portsPref.length = start N c`
  have hpd_split : Assn.list A.portsData (Wram.padList portsCap portsPref) =
      Assn.list A.portsData portsPref *
      Assn.list (A.portsData + start N c) (List.replicate s 0) *
      Assn.list (A.portsData + start N c + s) (List.replicate (portsCap - (start N c + s)) 0) := by
    rw [padList_split_append hpCap, hpLen, Assn.list_append, Assn.list_append, hpLen]
    simp only [List.length_append, List.length_replicate, hpLen, Nat.add_assoc]
  sep_apply hpd_split
  sep_apply (Assn.list_le_block (a := A.portsData + start N c) (l := List.replicate s 0) (List.length_replicate))
  sep_step from (numC, N, c, embRList) -- copyPortsP
  have hpd_join : Assn.list A.portsData portsPref *
      Assn.list (A.portsData + start N c) ((N c).map fun x => embRList.getD x 0) *
      Assn.list (A.portsData + start N c + s) (List.replicate (portsCap - (start N c + s)) 0) =
      Assn.list A.portsData (Wram.padList portsCap (portsPref ++ (N c).map fun x => embRList.getD x 0)) := by
    unfold Wram.padList
    rw [List.append_assoc, Assn.list_append, Assn.list_append, hpLen, List.length_append, List.length_map, hpLen]
    simp only [s, Nat.add_assoc, mul_assoc]
  sep_apply hpd_join
  -- Split `origVData` at `origVDataPref.length`
  have hovd_split : Assn.list A.origVData (Wram.padList origVCap origVDataPref) =
      Assn.list A.origVData origVDataPref *
      Assn.list (A.origVData + origVDataPref.length) (List.replicate (s + cv) 0) *
      Assn.list (A.origVData + origVDataPref.length + (s + cv))
        (List.replicate (origVCap - (origVDataPref.length + (s + cv))) 0) := by
    rw [padList_split_append hovCap, Assn.list_append, Assn.list_append]
    simp only [List.length_append, List.length_replicate, Nat.add_assoc]
  sep_apply hovd_split
  sep_apply (Assn.list_le_block (a := A.origVData + origVDataPref.length)
    (l := List.replicate (s + cv) 0) List.length_replicate)
  sep_step from (numC, N, V, c) -- copyOrigVP
  have hovd_join : Assn.list A.origVData origVDataPref *
      Assn.list (A.origVData + origVDataPref.length) (N c ++ V c) *
      Assn.list (A.origVData + origVDataPref.length + (s + cv))
        (List.replicate (origVCap - (origVDataPref.length + (s + cv))) 0) =
      Assn.list A.origVData (Wram.padList origVCap (origVDataPref ++ (N c ++ V c))) := by
    simp only [Wram.padList, Assn.list_append, List.length_append, s, cv, Nat.add_assoc, mul_assoc]
  sep_apply hovd_join
  sep_apply adj_eq A.noff A.nlist numC N
  sep_apply adj_eq A.voff A.vlist (numC + 1) V
  sep_step -- mem[stPtr + 4] := ovCur + s + cv
  sep_step -- hn := mem[hPtr]
  have hhn_eq : hn = H.n := by rw [‹hn = _›]; rfl
  subst hhn_eq
  sep_step from (eMax, H.n) -- updMaxP(stPtr + 3, hn)
  have hP_n : (bucketPieceGraph G L N numC c).n = s + cv := by
    simp [bucketPieceGraph, pieceVerts, s, cv, V]
  have hP_sz_ge : s + cv ≤ (bucketPieceGraph G L N numC c).size := by
    have : (bucketPieceGraph G L N numC c).size =
        (bucketPieceGraph G L N numC c).n + (bucketPieceGraph G L N numC c).m := rfl
    wr_omega
  have hcr : (copyMappedPortsCost s : ℤ) + (copyOrigVertsCost s cv : ℤ) + 30 + 160 ≤
      (rmModOneGlueBCost a (bucketPieceGraph G L N numC c).size : ℤ) := by
    unfold rmModOneGlueBCost copyMappedPortsCost copyOrigVertsCost; push_cast; wr_omega
  refine SE.ret (EvalsTo.const (by wr_omega)) rfl rfl ?_
  simp only [Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ arrs) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hPtr) le_rfl)
  dsimp only
  rw [pure_eq_one' (⟨rfl, rfl⟩ : [arrs, c, hPtr] = [arrs, c, hPtr] ∧ (0 : ℕ) = 0), one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
    simp only [Expr.size]; dsimp only [s, cv, V] at hcr ⊢; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one]
  generalize Assn.list arrs A.toList = _B0
  generalize Assn.adj A.noff A.nlist numC N = _B1
  generalize Assn.adj A.voff A.vlist (numC + 1) V = _B2
  generalize Assn.list A.embR embRList = _B3
  generalize Assn.list hPtr H.encode = _B4
  generalize (A.stPtr + 3 ↦ max eMax H.n) = _B5
  generalize (A.stPtr + 4 ↦ origVDataPref.length + s + cv) = _B6
  generalize Assn.list A.portsData (Wram.padList portsCap (portsPref ++ (N c).map fun x => embRList.getD x 0)) = _B7
  generalize Assn.list A.origVOff (Wram.padList (numC + 1) (origVOffPref ++ [origVDataPref.length])) = _B8
  generalize Assn.list A.origVData (Wram.padList origVCap (origVDataPref ++ (N c ++ V c))) = _B9
  exact le_of_eq (by ac_rfl)

end MinorDecomp

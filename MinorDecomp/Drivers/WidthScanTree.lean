module

public import MinorDecomp.Drivers.WidthScanLists
import WordRAM.Syntax
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Reading the width certificate

Scan the encoded bags of a lean tree decomposition. The trailing tree edges
stay in memory. Lemma 5.3 interprets a failed scan using the oversized bag.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Scan the bag section of the full encoding of a lean decomposition. -/
wram_def scanLeanTree (checkP : ℕ) (a, tags, limit) {
  num := mem[a]
  ok := checkP(a + 1, num, tags, 1, limit)
  return ok
}

/-- A scan of a `(k+2)`-lean tree has the two outcomes of Lemma 5.3. -/
def scanLeanTreeSpec (w : ℕ) : Spec (Graph × TreeDecomp × ℕ) where
  pre := fun (G, D, k) args => ⨆ (a : ℕ) (m : ℕ),
    ⌜args = [a, m, widthTestBound k] ∧ D.IsLean G (k + 2) ∧
      1 < 2 ^ w ∧ widthTestBound k < 2 ^ w ∧
      a + D.encode.length < 2 ^ w ∧ m + G.n < 2 ^ w⌝ *
    Assn.list a D.encode * Assn.list m (List.replicate G.n 0)
  post := fun (G, D, k) args ok => ⨆ (a : ℕ) (m : ℕ) (tags : List ℕ),
    ⌜args = [a, m, widthTestBound k] ∧ tags.length = G.n ∧
      (ok = 1 ∧ WidthTestResult G k (some D) ∨ ok = 0 ∧ WidthTestResult G k none)⌝ *
    Assn.list a D.encode * Assn.list m tags

private theorem bag_bound_iff (D : TreeDecomp) (limit : ℕ) :
    (∀ bag ∈ D.bags, bag.toFinset.card ≤ limit) ↔
    ∀ t : Fin D.k, (D.bag t).card ≤ limit := by
  constructor
  · intro h t
    have ht : t.val < D.bags.length := t.isLt
    simpa only [TreeDecomp.bag, List.getD_eq_getElem _ _ ht] using
      h D.bags[t.val] (List.getElem_mem ht)
  · intro h bag hbag
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbag
    simpa only [TreeDecomp.bag, List.getD_eq_getElem _ _ hi] using h ⟨i, hi⟩

/-- The scan of the encoded lean tree classifies its bags in linear time.
An oversized bag certifies that the treewidth exceeds the tested width. -/
theorem scanLeanTree_meets {w : ℕ} {p : Program} {f checkP : ℕ}
    (hp : p.procs[f]? = some (scanLeanTree checkP))
    (hc : Meets w p checkP ((checkBagListsSpec w).withCost
      fun x _ => 120 * (x.1.flatMap encList).length + 20)) :
    Meets w p f ((scanLeanTreeSpec w).withCost fun x _ => 120 * x.2.1.encode.length + 45) := by
  classical
  sep_enter ⟨G, D, k⟩ with hlean hw hlim ha hm
  have henc : D.encode = D.bags.length :: (D.bags.flatMap encList ++ encPairs D.treeEdges) := rfl
  have hlen : D.encode.length = 1 + (D.bags.flatMap encList).length +
      (encPairs D.treeEdges).length := by
    rw [henc, List.length_cons, List.length_append]
    wr_omega
  have hnum : D.bags.length ≤ (D.bags.flatMap encList).length := by
    induction D.bags with
    | nil => simp
    | cons b bs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append, encList]
      wr_omega
  have hverts : ∀ bag ∈ D.bags, ∀ v ∈ bag, v < G.n := by
    intro bag hbag v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbag
    refine hlean.1.2.2.2.2.1 ⟨i, hi⟩ v ?_
    simpa only [TreeDecomp.bag, List.getD_eq_getElem _ _ hi, List.mem_toFinset] using hv
  rw [henc]
  sep_apply Assn.list_cons a D.bags.length _
  sep_apply Assn.list_append (a + 1) (D.bags.flatMap encList) (encPairs D.treeEdges)
  sep_step
  sep_step from (D.bags, List.replicate G.n 0, 1, widthTestBound k)
  have hresult : ok = 1 ∧ WidthTestResult G k (some D) ∨
      ok = 0 ∧ WidthTestResult G k none := by
    by_cases hall : ∀ bag ∈ D.bags, bag.toFinset.card ≤ widthTestBound k
    · exact Or.inl ⟨hok.trans (ite_eq_left hall), hlean.1, (bag_bound_iff _ _).mp hall⟩
    · have hnot : ¬ ∀ t : Fin D.k, (D.bag t).card ≤ widthTestBound k :=
        fun h => hall ((bag_bound_iff _ _).mpr h)
      obtain ⟨t, ht⟩ := not_forall.mp hnot
      exact Or.inr ⟨hok.trans (ite_eq_right hall),
        lemma_5_3_certificate hlean t (Nat.lt_of_not_ge ht)⟩
  have hfit : ok < 2 ^ w := by rcases hresult with h | h <;> rw [h.1] <;> wr_omega
  have htag : next.length = G.n := h_2.trans List.length_replicate
  sep_apply (Assn.list_append (a + 1) (D.bags.flatMap encList) (encPairs D.treeEdges)).symm
  sep_apply (Assn.list_cons a D.bags.length _).symm
  sep_run

end MinorDecomp

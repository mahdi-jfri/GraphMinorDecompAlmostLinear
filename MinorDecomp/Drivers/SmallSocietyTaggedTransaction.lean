module

public import MinorDecomp.Drivers.SmallSocietyTransactionCheck
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Checking a tagged transaction answer

The layout check either rejects the raw candidate or determines its
path list. The semantic check then decides the transaction branch of
`IsSocietyAnswer`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

private theorem encList_prefix_inj {xs ys a b : List ℕ}
    (h : encList xs ++ a = encList ys ++ b) : xs = ys ∧ a = b := by
  simp only [encList, List.cons_append, List.cons.injEq] at h
  exact List.append_inj h.2 h.1

private theorem path_prefix_inj {P Q : Path} {a b : List ℕ}
    (h : P.encode ++ a = Q.encode ++ b) : P = Q ∧ a = b := by
  simp only [Path.encode, List.append_assoc] at h
  obtain ⟨hv, ht⟩ := encList_prefix_inj h
  obtain ⟨he, hr⟩ := encList_prefix_inj ht
  refine ⟨?_, hr⟩
  cases P
  cases Q
  congr

/-- The encoded transaction has a unique interpretation. -/
theorem transaction_encode_injective : Function.Injective Transaction.encode := by
  have paths_inj (ps qs : List Path) (hl : ps.length = qs.length)
      (he : ps.flatMap Path.encode = qs.flatMap Path.encode) : ps = qs := by
    induction ps generalizing qs with
    | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
    | cons P ps ih =>
      cases qs with
      | nil => simp at hl
      | cons Q qs =>
        have hlen : ps.length = qs.length := by simpa using hl
        obtain ⟨rfl, ht⟩ := path_prefix_inj (by simpa only [List.flatMap_cons] using he)
        exact congrArg (P :: ·) (ih qs hlen ht)
  rintro ⟨ps⟩ ⟨qs⟩ h
  have hp := List.cons.inj h
  rw [paths_inj ps qs hp.1 hp.2]

private theorem flatPathWords_lengths (ps : List Path) :
    (ps.flatMap Path.verts).length ≤ (ps.flatMap Path.encode).length ∧
      2 * ps.length ≤ (ps.flatMap Path.encode).length := by
  induction ps with
  | nil => simp
  | cons P ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Path.encode, encList]
    wr_omega

/-- Check a tagged word string with the transaction layout and semantic tests. -/
wram_def checkedTaggedCrooked (layout decoded : ℕ) (ea, m, cap, sites, ns, b, n, q, h, need) {
  hasLayout := layout(b, n, q)
  if hasLayout == 0 { return 0 }
  e := h + n
  d := e + n
  ctx := d + n
  tmp := ctx + 4
  accepted := decoded(ea, m, cap, sites, ns, b + 2, n - 2, q, h, e, d, ctx, tmp, need)
  return accepted
}

/-- The regions used by the decoded test have room for any valid path layout. -/
def taggedCrookedScratch (h n : ℕ) : Assn :=
  Assn.block h n * Assn.block (h + n) n * Assn.list (h + n + n) (List.replicate n 0) *
    Assn.list (h + n + n + n) [0, 0, 0, 0] * Assn.list (h + n + n + n + 4) (List.replicate 4 0)

/-- This word-RAM specification decides the transaction disjunct of `IsSocietyAnswer`. -/
def checkedTaggedCrookedSpec (w : ℕ) : Spec (ℕ × Society × List ℕ × ℕ) where
  pre := fun (q, S, out, need) args => ⨆ (ea : ℕ) (sites : ℕ) (b : ℕ) (h : ℕ),
    ⌜args = [ea, S.graph.m, S.graph.n, sites, S.sites.length, b, out.length, q, h, need] ∧
      ea + S.graph.m + S.graph.m < 2 ^ w ∧ sites + S.sites.length < 2 ^ w ∧
      b + out.length < 2 ^ w ∧ h + 3 * out.length + 8 < 2 ^ w ∧
      S.sites.length + S.sites.length + 1 < 2 ^ w ∧ S.sites.Nodup⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites * Assn.list b out *
    taggedCrookedScratch h out.length *
    $ ((260 * q + 320 + decodedCrookedBudget out.length out.length q S.sites.length out.length : ℕ) : ℤ)
  post := fun (q, S, out, need) args r => ⨆ (ea : ℕ) (sites : ℕ) (b : ℕ) (h : ℕ),
    ⌜args = [ea, S.graph.m, S.graph.n, sites, S.sites.length, b, out.length, q, h, need] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∃ T : Transaction, T.IsTransaction S ∧ (need ≠ 0 → T.IsCrooked S.sites) ∧
        T.paths.length = q ∧ out = 0 :: T.encode)⌝ *
    Assn.list ea (edgeCells S.graph.edges) * Assn.list sites S.sites * Assn.list b out *
    Assn.block h (3 * out.length + 8)

private theorem taggedCrooked_blocks_join (h n : ℕ) :
    Assn.block h n * Assn.block (h + n) n * Assn.block (h + n + n) n *
      Assn.block (h + n + n + n) 4 * Assn.block (h + n + n + n + 4) 4 =
        Assn.block h (3 * n + 8) := by
  simp only [mul_assoc]
  rw [← Assn.block_add (h + n + n + n) 4 4, ← Assn.block_add (h + n + n) n (4 + 4),
    ← Assn.block_add (h + n) n (n + (4 + 4)), ← Assn.block_add h n (n + (n + (4 + 4)))]
  congr 1
  wr_omega

private theorem split_block_at (a n used : ℕ) (h : used ≤ n) :
    Assn.block a n = Assn.block a used * Assn.block (a + used) (n - used) := by
  conv_lhs => rw [← Nat.add_sub_of_le h]
  exact Assn.block_add _ _ _

private theorem split_zero_list (a n used : ℕ) (h : used ≤ n) :
    Assn.list a (List.replicate n 0) = Assn.list a (List.replicate used 0) *
      Assn.list (a + used) (List.replicate (n - used) 0) := by
  conv_lhs => rw [← Nat.add_sub_of_le h, List.replicate_add]
  rw [Assn.list_append, List.length_replicate]

/-- The tagged checker rejects all malformed words and accepts exactly crooked transactions. -/
theorem checkedTaggedCrooked_meets {w : ℕ} {p : Program} {f layout decoded : ℕ}
    (hp : p.procs[f]? = some (checkedTaggedCrooked layout decoded))
    (hLayout : Meets w p layout (checkedTransactionLayoutSpec w))
    (hDecoded : Meets w p decoded (checkedDecodedCrookedSpec w)) :
    Meets w p f (checkedTaggedCrookedSpec w) := by
  sep_enter ⟨q, S, out, need⟩ with hea hs hb hh hsum hnd
  have hw : 2 < 2 ^ w := by wr_omega
  sep_apply (show taggedCrookedScratch h out.length =
    Assn.block h out.length * Assn.block (h + out.length) out.length *
      Assn.list (h + out.length + out.length) (List.replicate out.length 0) *
      Assn.list (h + out.length + out.length + out.length) [0, 0, 0, 0] *
      Assn.list (h + out.length + out.length + out.length + 4) (List.replicate 4 0) from rfl)
  sep_step from (out, q) with hbit hLayoutResult
  sep_step
  · sep_apply Assn.list_le_block (a := h + out.length + out.length) List.length_replicate
    sep_apply Assn.list_le_block (a := h + out.length + out.length + out.length)
      (show [0, 0, 0, 0].length = 4 from rfl)
    sep_apply Assn.list_le_block (a := h + out.length + out.length + out.length + 4) List.length_replicate
    sep_apply taggedCrooked_blocks_join h out.length
    sep_run
    refine ⟨fun he => by wr_omega, ?_⟩
    rintro ⟨T, ht, _, hq, hOut⟩
    have hshape := fun P hP => (ht.1 P hP).1.2.2.1
    have := hLayoutResult.mpr ⟨T, hq, hshape, hOut⟩
    wr_omega
  · obtain ⟨T, hq, hshape, hOut⟩ := hLayoutResult.mp (by wr_omega)
    let words := T.paths.flatMap Path.encode
    let nv := (T.paths.flatMap Path.verts).length
    let en := T.ends.length
    let n := out.length
    have hLen : n = words.length + 2 := by
      simp only [n, hOut, Transaction.encode, List.length_cons, words]
    have hLen' : out.length = (T.paths.flatMap Path.encode).length + 2 := hLen
    have hSizes := flatPathWords_lengths T.paths
    have hv : nv ≤ n := by dsimp only [nv, words, n] at *; wr_omega
    have he : en ≤ n := by
      rw [show en = 2 * T.paths.length from pathEnds_length T.paths]
      dsimp only [words, n] at *
      wr_omega
    have hDecodedCost : decodedCrookedCost S T ≤ decodedCrookedBudget n n q S.sites.length n := by
      rw [decodedCrookedCost, hq]
      exact decodedCrookedBudget_le (by change words.length ≤ n; wr_omega) hv he
    change decodedCrookedCost S T ≤ decodedCrookedBudget out.length out.length q S.sites.length out.length
      at hDecodedCost
    have hCandidate : Assn.list b out = (b ↦ 0) * ((b + 1) ↦ q) * Assn.list (b + 2) words := by
      simp only [hOut, Transaction.encode, Assn.list_cons, ← hq, words]
      rw [show b + 1 + 1 = b + 2 by wr_omega]
      ac_rfl
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_apply hCandidate
    sep_apply split_block_at h n nv hv
    sep_apply split_block_at (h + n) n en he
    sep_apply split_zero_list (h + n + n) n en he
    sep_step from (S, T, need)
    have hgood : accepted = 1 ↔ T.IsTransaction S ∧ (need ≠ 0 → T.IsCrooked S.sites) := by assumption
    sep_apply hCandidate.symm
    sep_apply (split_block_at h n nv hv).symm
    sep_apply (split_block_at (h + n) n en he).symm
    sep_apply Assn.list_le_block (a := h + n + n + en) List.length_replicate
    sep_apply (split_block_at (h + n + n) n en he).symm
    sep_apply taggedCrooked_blocks_join h n
    have hh' : (decodedCrookedCost S T : ℤ) ≤
        decodedCrookedBudget out.length out.length q S.sites.length out.length :=
      by exact_mod_cast hDecodedCost
    sep_run
    rw [hgood]
    constructor
    · exact fun h => ⟨T, h.1, h.2, hq, hOut⟩
    · rintro ⟨U, hu, hc, _, hU⟩
      have heq : U = T := transaction_encode_injective (List.cons.inj (hU.symm.trans hOut)).2
      exact ⟨heq ▸ hu, heq ▸ hc⟩

end MinorDecomp

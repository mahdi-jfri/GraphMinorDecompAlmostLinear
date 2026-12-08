module

public import MinorDecomp.Wall.FlatTransAlgoContacts
public import WordRAM.Sep.Layouts
import MinorDecomp.Wram.FastArithHook

/-!
# Reading one connected contact interval

The input preparation for GSW Lemma 7.1 (arXiv:2504.02532v1) reads
the two connected contacts of a path with each nest cycle. This file reads one
contact from a Boolean cycle mark array. It searches for the next marked vertex,
then for the first unmarked vertex, and writes the resulting half-open interval.
If no marked vertex remains, both bounds equal the path length.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Read the next connected contact, writing its first index and exclusive end. -/
wram_def flatContactInterval (searchP : ℕ) (vp, n, rp, lo, out) {
  first := searchP(vp, n, rp, lo, 1)
  past := searchP(vp, n, rp, first, 0)
  mem[out] := first
  mem[out + 1] := past
  return past
}

/-- A Boolean mark array lets the two searches identify one whole contact.
The written interval starts at the first marked vertex at or after `lo` and
ends at the next unmarked vertex. If it exists, its first vertex is marked. -/
def flatContactIntervalSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (verts, marks, lo) args => ⨆ (vp : ℕ) (rp : ℕ) (out : ℕ),
    ⌜args = [vp, verts.length, rp, lo, out] ∧ 1 < 2 ^ w ∧ lo ≤ verts.length ∧
      (∀ v ∈ verts, v < marks.length) ∧ (∀ m ∈ marks, m ≤ 1) ∧ out + 2 < 2 ^ w⌝ *
    Assn.list vp verts * Assn.list rp marks * Assn.block out 2
  post := fun (verts, marks, lo) args v => ⨆ (vp : ℕ) (rp : ℕ) (out : ℕ) (first : ℕ),
    ⌜args = [vp, verts.length, rp, lo, out] ∧ lo ≤ first ∧ first ≤ v ∧ v ≤ verts.length ∧
      (∀ j, lo ≤ j → j < first → marks.getD (verts.getD j 0) 0 = 0) ∧
      (∀ j, first ≤ j → j < v → marks.getD (verts.getD j 0) 0 = 1) ∧
      (first < verts.length → marks.getD (verts.getD first 0) 0 = 1) ∧
      (v < verts.length → marks.getD (verts.getD v 0) 0 = 0)⌝ *
    Assn.list vp verts * Assn.list rp marks * (out ↦ first) * (out + 1 ↦ v)

/-- Reading a contact interval takes at most `60 * verts.length + 120` steps. -/
theorem flatContactInterval_meets {w : ℕ} {p : Program} {f searchP : ℕ}
    (hp : p.procs[f]? = some (flatContactInterval searchP))
    (hsearch : Meets w p searchP ((flatContactSearchSpec w).withCost fun x _ =>
      30 * (x.1.length - x.2.2.1) + 30)) :
    Meets w p f ((flatContactIntervalSpec w).withCost fun x _ =>
      60 * x.1.length + 120) := by
  sep_enter ⟨verts, marks, lo⟩ with hw hlo hverts hbool hout
  have hmark_le : ∀ j < verts.length, marks.getD (verts.getD j 0) 0 ≤ 1 := by
    intro j hj
    have hv := hverts _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem verts 0 hj, List.getD_eq_getElem marks 0 hv]
    exact hbool _ (List.getElem_mem hv)
  sep_step from (verts, marks, lo, 1) with hflo hfn hbefore hfirst
  sep_step from (verts, marks, first, 0) with hpfirst hpn hinside hpast
  have hzero : ∀ j, lo ≤ j → j < first → marks.getD (verts.getD j 0) 0 = 0 := by
    intro j hjlo hjfirst
    have hb := hmark_le j (lt_of_lt_of_le hjfirst hfn)
    have hn := hbefore j hjlo hjfirst
    wr_omega
  have hone : ∀ j, first ≤ j → j < past → marks.getD (verts.getD j 0) 0 = 1 := by
    intro j hjfirst hjpast
    have hb := hmark_le j (lt_of_lt_of_le hjpast hpn)
    have hn := hinside j hjfirst hjpast
    wr_omega
  sep_apply (Assn.block_succ out 1)
  sep_apply (Assn.block_succ (out + 1) 0)
  simp only [Assn.block_zero]
  sep_run

/-- The returned interval equals any supplied next connected contact. The known
contact bounds need not be supplied to the program. They only identify its output. -/
theorem flatContactInterval_unique {verts marks : List ℕ} {lo first past a b : ℕ}
    (hab : a < b) (hb : b ≤ verts.length) (hlo : lo ≤ a)
    (hbefore : ∀ j, lo ≤ j → j < a → marks.getD (verts.getD j 0) 0 = 0)
    (hcontact : ∀ j, a ≤ j → j < b → marks.getD (verts.getD j 0) 0 = 1)
    (hgap : b < verts.length → marks.getD (verts.getD b 0) 0 = 0)
    (hfirst_lo : lo ≤ first) (hfirst_past : first ≤ past) (hpast : past ≤ verts.length)
    (hscan_before : ∀ j, lo ≤ j → j < first → marks.getD (verts.getD j 0) 0 = 0)
    (hscan_contact : ∀ j, first ≤ j → j < past → marks.getD (verts.getD j 0) 0 = 1)
    (hscan_first : first < verts.length → marks.getD (verts.getD first 0) 0 = 1)
    (hscan_gap : past < verts.length → marks.getD (verts.getD past 0) 0 = 0) :
    first = a ∧ past = b := by
  have hfa : first = a := by
    apply Nat.le_antisymm
    · by_contra hn
      have hz := hscan_before a hlo (by wr_omega)
      have ho := hcontact a le_rfl hab
      wr_omega
    · by_contra hn
      have hz := hbefore first hfirst_lo (by wr_omega)
      have ho := hscan_first (by wr_omega)
      wr_omega
  refine ⟨hfa, ?_⟩
  apply Nat.le_antisymm
  · by_contra hn
    have hz := hgap (by wr_omega)
    have ho := hscan_contact b (by wr_omega) (by wr_omega)
    wr_omega
  · by_contra hn
    have hz := hscan_gap (by wr_omega)
    have ho := hcontact past (by wr_omega) (by wr_omega)
    wr_omega

end

end MinorDecomp.Wall

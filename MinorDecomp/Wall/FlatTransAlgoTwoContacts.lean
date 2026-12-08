module

public import MinorDecomp.Wall.FlatTransAlgoInterval
import MinorDecomp.Wram.FastArithHook

/-!
# Reading both contacts of a path with a cycle

An oriented transaction path in GSW Lemma 7.1 (arXiv:2504.02532v1)
has two disjoint connected contacts with each cycle, separated by an inward
middle vertex. This file reads the two contact intervals, using two calls of
the interval reader. The four bounds are specifications of the input mark
array, not arguments to the program.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Read the two contacts and write their four half-open bounds. -/
wram_def flatTwoContacts (intervalP : ℕ) (vp, n, rp, out) {
  past := intervalP(vp, n, rp, 0, out)
  past := intervalP(vp, n, rp, past, out + 2)
  return past
}

/-- Specification for a path with exactly two separated contacts. The four
bounds describe the Boolean cycle marks along the path and are ghost values.
The program reads only the path and mark arrays and writes four bounds. -/
def flatTwoContactsSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (verts, marks, a, b, c, d) args => ⨆ (vp : ℕ) (rp : ℕ) (out : ℕ),
    ⌜args = [vp, verts.length, rp, out] ∧ 1 < 2 ^ w ∧
      a < b ∧ b < c ∧ c < d ∧ d ≤ verts.length ∧
      (∀ v ∈ verts, v < marks.length) ∧ (∀ m ∈ marks, m ≤ 1) ∧
      (∀ j < verts.length, marks.getD (verts.getD j 0) 0 =
        if (a ≤ j ∧ j < b) ∨ (c ≤ j ∧ j < d) then 1 else 0) ∧
      out + 4 < 2 ^ w⌝ *
    Assn.list vp verts * Assn.list rp marks * Assn.block out 4
  post := fun (verts, marks, a, b, c, d) args v => ⨆ (vp : ℕ) (rp : ℕ) (out : ℕ),
    ⌜args = [vp, verts.length, rp, out] ∧ v = d⌝ *
    Assn.list vp verts * Assn.list rp marks *
    (out ↦ a) * (out + 1 ↦ b) * (out + 2 ↦ c) * (out + 3 ↦ d)

/-- Reading both contacts takes at most `120 * verts.length + 300` steps. -/
theorem flatTwoContacts_meets {w : ℕ} {p : Program} {f intervalP : ℕ}
    (hp : p.procs[f]? = some (flatTwoContacts intervalP))
    (hinterval : Meets w p intervalP ((flatContactIntervalSpec w).withCost fun x _ =>
      60 * x.1.length + 120)) :
    Meets w p f ((flatTwoContactsSpec w).withCost fun x _ =>
      120 * x.1.length + 300) := by
  sep_enter ⟨verts, marks, a, b, c, d⟩ with
    hw hab hbc hcd hdn hverts hbool hshape hout
  have hbefore : ∀ j, 0 ≤ j → j < a → marks.getD (verts.getD j 0) 0 = 0 := by
    intro j _ hja
    rw [hshape j (by wr_omega)]
    split <;> wr_omega
  have hfirstContact : ∀ j, a ≤ j → j < b → marks.getD (verts.getD j 0) 0 = 1 := by
    intro j haj hjb
    rw [hshape j (by wr_omega)]
    split <;> wr_omega
  have hfirstGap : b < verts.length → marks.getD (verts.getD b 0) 0 = 0 := by
    intro hbn
    rw [hshape b hbn]
    split <;> wr_omega
  have hbetween : ∀ j, b ≤ j → j < c → marks.getD (verts.getD j 0) 0 = 0 := by
    intro j hbj hjc
    rw [hshape j (by wr_omega)]
    split <;> wr_omega
  have hsecondContact : ∀ j, c ≤ j → j < d → marks.getD (verts.getD j 0) 0 = 1 := by
    intro j hcj hjd
    rw [hshape j (by wr_omega)]
    split <;> wr_omega
  have hsecondGap : d < verts.length → marks.getD (verts.getD d 0) 0 = 0 := by
    intro hdn'
    rw [hshape d hdn']
    split <;> wr_omega
  sep_apply (Assn.block_add out 2 2)
  sep_step from (verts, marks, 0) with hflo hfp hpn hsb hsc hsf hsg
  obtain ⟨hfirst, hpast⟩ := flatContactInterval_unique hab (by wr_omega) (by wr_omega)
    hbefore hfirstContact hfirstGap hflo hfp hpn hsb hsc hsf hsg
  subst first
  subst past
  sep_step from (verts, marks, b) with hflo hfp hpn hsb hsc hsf hsg
  obtain ⟨hfirst, hpast⟩ := flatContactInterval_unique hcd hdn (by wr_omega)
    hbetween hsecondContact hsecondGap hflo hfp hpn hsb hsc hsf hsg
  subst first
  subst past
  sep_run

end

end MinorDecomp.Wall

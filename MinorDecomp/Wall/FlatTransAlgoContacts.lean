module

public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Reading path contacts with a cycle

The input preparation in `OrthTransData.build`, used by GSW Lemma 7.1
(arXiv:2504.02532v1), reads the contact intervals of each oriented path with the
nest cycles. Given a vertex list and a cycle mark array, this file scans for the
next requested mark. Searching for one reads the next contact, and searching
for zero reads the first gap after a contact. Both arrays are preserved.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Search a path suffix for the next vertex with a requested cycle mark. -/
wram_def flatContactSearch (vp, n, rp, lo, key) {
  for i in lo .. n {
    if mem[rp + mem[vp + i]] == key { return i }
  }
  return n
}

/-- The returned index is the first requested mark at or after `lo`, or the
path length if none exists. The cycle and path arrays are preserved. -/
def flatContactSearchSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (verts, marks, lo, key) args => ⨆ (vp : ℕ) (rp : ℕ),
    ⌜args = [vp, verts.length, rp, lo, key] ∧ 1 < 2 ^ w ∧ lo ≤ verts.length ∧
      (∀ v ∈ verts, v < marks.length)⌝ * Assn.list vp verts * Assn.list rp marks
  post := fun (verts, marks, lo, key) args v => ⨆ (vp : ℕ) (rp : ℕ),
    ⌜args = [vp, verts.length, rp, lo, key] ∧ lo ≤ v ∧ v ≤ verts.length ∧
      (∀ j, lo ≤ j → j < v → marks.getD (verts.getD j 0) 0 ≠ key) ∧
      (v < verts.length → marks.getD (verts.getD v 0) 0 = key)⌝ *
    Assn.list vp verts * Assn.list rp marks

/-- Contact search takes at most `30 * (verts.length - lo) + 30` steps. -/
theorem flatContactSearch_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some flatContactSearch) :
    Meets w p f ((flatContactSearchSpec w).withCost fun x _ =>
      30 * (x.1.length - x.2.2.1) + 30) := by
  sep_enter ⟨verts, marks, lo, key⟩ with hw hlo hverts
  sep_for fun i => ⟨[vp, verts.length, rp, lo, key, i],
    lo ≤ i ∧ i ≤ verts.length ∧
      (∀ j, lo ≤ j → j < i → marks.getD (verts.getD j 0) 0 ≠ key),
    20 * (verts.length - i) + 10, [Assn.list vp verts, Assn.list rp marks]⟩
  · have hvidx : verts[i]'hhi < marks.length := hverts _ (List.getElem_mem hhi)
    have hvg := List.getD_eq_getElem verts 0 hhi
    have hmg := List.getD_eq_getElem marks 0 hvidx
    sep_run
    intro j hjlo hji
    rcases Nat.lt_or_ge j i with hlt | hge
    · exact hinv_2 j hjlo hlt
    · have heq : j = i := by wr_omega
      rw [heq, hvg, hmg]
      exact hcond
  · sep_run

end

end MinorDecomp.Wall

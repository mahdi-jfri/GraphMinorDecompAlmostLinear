module

public import MinorDecomp.Drivers.SmallSocietyFlags
public import MinorDecomp.Drivers.SmallSocietyOwnershipScan
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Layout of a tagged rendition candidate

Read the tag, bound the flag tables, then check the suffix that holds
the cells and their distinguished center.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Return the start of the tail, or zero if a tagged rendition has invalid layout. -/
wram_def checkedRenditionLayout (mapEnd tailOK : ℕ) (a, n) {
  if n == 0 { return 0 }
  tag := mem[a]
  if tag == 1 { skip } else { return 0 }
  tail := mapEnd(a, n, 1)
  if tail == 0 { return 0 }
  valid := tailOK(a, n, tail)
  if valid == 1 { return tail } else { return 0 }
}

/-- A candidate has a rendition tag, a complete map table, and a complete tail. -/
def checkedRenditionLayoutOffset (out : List ℕ) (r : ℕ) : Prop :=
  out ≠ [] ∧ out.getD 0 0 = 1 ∧
    checkedNodeMapEndOffset out 1 ≠ 0 ∧ r = checkedNodeMapEndOffset out 1 ∧ isRenditionTail out r

/-- The complete layout check does not change the candidate. -/
def checkedRenditionLayoutSpec (w : ℕ) : Spec (List ℕ) where
  pre := fun out args => ⨆ a : ℕ,
    ⌜args = [a, out.length] ∧ a + out.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list a out * $ ((300 * out.length + 360 : ℕ) : ℤ)
  post := fun out args r => ⨆ a : ℕ,
    ⌜args = [a, out.length] ∧ ∀ j, (r = j ∧ r ≠ 0) ↔ checkedRenditionLayoutOffset out j⌝ *
    Assn.list a out

/-- The tag and the two bounded cursors recognize the entire layout. -/
theorem checkedRenditionLayout_meets {w : ℕ} {p : Program} {f mapEnd tailOK : ℕ}
    (hp : p.procs[f]? = some (checkedRenditionLayout mapEnd tailOK))
    (hMap : Meets w p mapEnd (checkedNodeMapEndSpec w))
    (hTail : Meets w p tailOK (checkedRenditionTailSpec w)) :
    Meets w p f (checkedRenditionLayoutSpec w) := by
  sep_enter out with hfit hw
  sep_step
  · sep_run
    have hnil : out = [] := List.length_eq_zero_iff.mp hcond
    simp [checkedRenditionLayoutOffset, hnil]
  · sep_step
    have hzero : 0 < out.length := by wr_omega
    have hnon : out ≠ [] := List.ne_nil_of_length_pos hzero
    sep_step
    sep_step
    · sep_step
      sep_step from (out, 1)
      sep_step
      · sep_run
        simp [checkedRenditionLayoutOffset, hcond_2]
      · sep_step
        sep_step from (out, checkedNodeMapEndOffset out 1)
        have hGood : valid = 1 ↔ isRenditionTail out (checkedNodeMapEndOffset out 1) := by assumption
        have htag := (List.getD_eq_getElem out 0 hzero).trans hcond_1
        sep_step
        · sep_run
          intro j
          constructor
          · rintro ⟨rfl, _⟩
            exact ⟨hnon, htag, hcond_2, rfl, hGood.mp hcond_3⟩
          · rintro ⟨_, _, _, rfl, _⟩
            exact ⟨rfl, hcond_2⟩
        · sep_run
          intro j
          refine ⟨fun h => (h.2 rfl).elim, fun h => ?_⟩
          obtain ⟨_, _, _, rfl, hh⟩ := h
          exact (hcond_3 (hGood.mpr hh)).elim
    · sep_run
      intro j
      refine ⟨fun h => (h.2 rfl).elim, fun h => ?_⟩
      exact (hcond_1 ((List.getD_eq_getElem out 0 hzero).symm.trans h.2.1)).elim

/-- The validated prefix splits into a flag count and a table of exactly four words per flag. -/
theorem checkedRenditionLayoutOffset_iff {out : List ℕ} {r : ℕ} :
    checkedRenditionLayoutOffset out r ↔
      ∃ (F : ℕ) (raw : List ℕ),
        raw.length = 4 * F ∧ r = 2 + raw.length ∧
        out.take r = 1 :: F :: raw ∧ isRenditionTail out r := by
  constructor
  · rintro ⟨_, htag, hvalid, hr, hTail⟩
    unfold checkedNodeMapEndOffset at *
    split at hvalid
    · rename_i hrange
      have hn : 1 < out.length := hrange.1
      have hF : 4 * out.getD 1 0 ≤ out.length - 2 := by
        have hh := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp hrange.2
        wr_omega
      have heq : r = 2 + 4 * out.getD 1 0 := hr.trans (ite_eq_left hrange)
      have hrange' : r ≤ out.length := by wr_omega
      let raw := (out.drop 2).take (r - 2)
      have hl : raw.length = 4 * out.getD 1 0 := by
        dsimp only [raw]
        rw [List.length_take, List.length_drop, Nat.min_eq_left (by wr_omega)]
        wr_omega
      refine ⟨out.getD 1 0, raw, hl, by wr_omega, ?_, hTail⟩
      have hd := List.drop_eq_getElem_cons (l := out) (i := 1) hn
      have hOut := List.drop_eq_getElem_cons (l := out) (i := 0) (by wr_omega)
      rw [Nat.zero_add, hd] at hOut
      have hOut' : out = 1 :: out.getD 1 0 :: out.drop 2 := by
        rw [List.drop_zero] at hOut
        rw [List.getD_eq_getElem _ _ (show 0 < out.length by wr_omega)] at htag
        rw [htag, ← List.getD_eq_getElem _ _ hn] at hOut
        exact hOut
      conv_lhs => rw [hOut']
      rw [show r = r - 2 + 1 + 1 by wr_omega, List.take_succ_cons, List.take_succ_cons]
    · exact False.elim (hvalid rfl)
  · rintro ⟨F, raw, hlen, hr, hpre, hTail⟩
    have ht := congrArg List.length hpre
    have hn : r ≤ out.length := by
      simp only [List.length_take, List.length_cons] at ht
      wr_omega
    have hu : out = (1 :: F :: raw) ++ out.drop r := by
      rw [← hpre, List.take_append_drop]
    have ha : out.getD 0 0 = 1 := by
      conv_lhs => rw [hu]
      simp [List.cons_append]
    have hb : out.getD 1 0 = F := by
      conv_lhs => rw [hu]
      simp [List.cons_append]
    have hh : F ≤ (out.length - (1 + 1)) / 4 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      wr_omega
    have hcur : checkedNodeMapEndOffset out 1 = r := by
      unfold checkedNodeMapEndOffset
      rw [hb, ite_eq_left ⟨by wr_omega, hh⟩]
      wr_omega
    exact ⟨List.ne_nil_of_length_pos (by wr_omega), ha, by wr_omega, hcur.symm, hTail⟩

end MinorDecomp

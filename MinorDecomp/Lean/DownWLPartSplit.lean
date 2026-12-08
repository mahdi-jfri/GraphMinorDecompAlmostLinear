module

public import MinorDecomp.Lean.DownWLPartMath
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Splitting a part by its flags (for Lemma 9.6)

When Lemma 7.2 finds that a part `p` is not well-linked, it marks the hyperedges of one side
`B₁` with the flag `1`. The program `pwSplit` reorders `p` in place so that the flagged
hyperedges come first, in their order, followed by the others: the part becomes
`pwFlag p F ++ pwUnflag p F`, and `pwSplit` returns `|pwFlag p F|`. It writes the two sides into a
buffer in two passes and copies the buffer back (`WordRAM.Std.copy`). It takes `O(|p| + 1)`
steps.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

namespace DownWL

private lemma pw_take_succ {p F : List ℕ} {i : ℕ} (hi : i < p.length) (hF : F.length = p.length)
    (P : ℕ → Prop) [DecidablePred P] :
    ((p.take (i + 1)).zip (F.take (i + 1))).filter (fun q => P q.2) =
      ((p.take i).zip (F.take i)).filter (fun q => P q.2) ++
        (if P (F[i]'(hF ▸ hi)) then [(p[i], F[i]'(hF ▸ hi))] else []) := by
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (hF ▸ hi), Option.toList_some, Option.toList_some,
    List.zip_append (by simp; wr_omega), List.filter_append]
  congr 1
  simp only [List.zip_cons_cons, List.zip_nil_right, List.filter_cons, List.filter_nil]
  split_ifs with h1 h2 h2 <;> simp_all

lemma pwFlag_take_succ {p F : List ℕ} {i : ℕ} (hi : i < p.length) (hF : F.length = p.length) :
    pwFlag (p.take (i + 1)) (F.take (i + 1)) =
      pwFlag (p.take i) (F.take i) ++ (if F[i]'(hF ▸ hi) = 1 then [p[i]] else []) := by
  unfold pwFlag
  rw [pw_take_succ hi hF (fun b => b = 1), List.map_append]
  split_ifs <;> try simp

lemma pwUnflag_take_succ {p F : List ℕ} {i : ℕ} (hi : i < p.length) (hF : F.length = p.length) :
    pwUnflag (p.take (i + 1)) (F.take (i + 1)) =
      pwUnflag (p.take i) (F.take i) ++ (if F[i]'(hF ▸ hi) = 1 then [] else [p[i]]) := by
  unfold pwUnflag
  rw [pw_take_succ hi hF (fun b => b ≠ 1), List.map_append]
  split_ifs <;> try simp_all

private lemma length_pw_le (p F : List ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (((p.zip F).filter fun q => P q.2).map Prod.fst).length ≤ p.length := by
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma length_pwFlag_le (p F : List ℕ) : (pwFlag p F).length ≤ p.length :=
  length_pw_le p F (fun b => b = 1)

lemma length_pwFlag_add {p F : List ℕ} (hF : F.length = p.length) :
    (pwFlag p F).length + (pwUnflag p F).length = p.length := by
  have := (pwFlag_append_perm hF).length_eq
  simpa using this

lemma length_pwUnflag_take_le {p F : List ℕ} (hF : F.length = p.length) {j : ℕ}
    (hj : j ≤ p.length) :
    (pwUnflag (p.take j) (F.take j)).length ≤ (pwUnflag p F).length := by
  have key : ∀ m, j ≤ m → m ≤ p.length →
      (pwUnflag (p.take j) (F.take j)).length ≤ (pwUnflag (p.take m) (F.take m)).length := by
    intro m hjm
    induction m, hjm using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ m hjm ih =>
      intro hm
      rw [pwUnflag_take_succ (by wr_omega) hF, List.length_append]
      exact (ih (by wr_omega)).trans (Nat.le_add_right _ _)
  have := key p.length hj le_rfl
  rwa [List.take_length, List.take_of_length_le (by wr_omega : F.length ≤ p.length)] at this

/-- Writing `x` just after the prefix `B` of `B ++ T.drop |B|`. -/
private lemma set_append_drop {B T : List ℕ} (h : B.length < T.length) (x : ℕ) :
    (B ++ T.drop B.length).set B.length x = (B ++ [x]) ++ T.drop (B.length + 1) := by
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self]
  obtain ⟨y, ys, hys⟩ : ∃ y ys, T.drop B.length = y :: ys := by
    rcases hT : T.drop B.length with _ | ⟨y, ys⟩
    · have := congrArg List.length hT; simp at this; wr_omega
    · exact ⟨y, ys, rfl⟩
  have hd : T.drop (B.length + 1) = ys := by rw [← List.drop_drop, hys]; rfl
  rw [hys, List.set_cons_zero, hd]
  simp

end DownWL

/-- Reorder the part at `aP` so that the hyperedges with flag `1` come first. -/
wram_def pwSplit (copyP : ℕ) (aP, n, fP, tP) {
  c := 0
  for i in 0 .. n {
    if mem[fP + i] == 1 {
      mem[tP + c] := mem[aP + i]
      c := c + 1
    }
  }
  c1 := c
  for j in 0 .. n {
    if mem[fP + j] == 1 {
    } else {
      mem[tP + c] := mem[aP + j]
      c := c + 1
    }
  }
  z := copyP(tP, aP, n)
  return c1
}

/-- `pwSplit` makes no random choice. -/
theorem pwSplit_noRand (copyP : ℕ) :
    (pwSplit copyP).NoRand := by
  wram_no_rand

namespace DownWL

/-- `pwSplit` puts the flagged hyperedges of `p` first and returns their number. The input is
the part `p`, the flags `F` and the old contents `T` of the buffer. -/
@[expose] def pwSplitSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (p, F, T) args => ⨆ (aP : ℕ) (fP : ℕ) (tP : ℕ),
    ⌜args = [aP, p.length, fP, tP] ∧ F.length = p.length ∧ T.length = p.length ∧ 1 < 2 ^ w ∧
      aP + p.length < 2 ^ w ∧ fP + p.length < 2 ^ w ∧ tP + p.length < 2 ^ w⌝ *
    Assn.list aP p * Assn.list fP F * Assn.list tP T
  post := fun (p, F, _) args r => ⨆ (aP : ℕ) (fP : ℕ) (tP : ℕ),
    ⌜args = [aP, p.length, fP, tP] ∧ r = (pwFlag p F).length⌝ *
    Assn.list aP (pwFlag p F ++ pwUnflag p F) * Assn.list fP F *
    Assn.list tP (pwFlag p F ++ pwUnflag p F)

set_option maxHeartbeats 1000000 in
theorem pwSplit_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (pwSplit copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((pwSplitSpec w).withCost fun x _ => 100 * x.1.length + 120) := by
  sep_enter ⟨q, F, T⟩ with hF hT h1w haP hfP htP
  sep_step
  have htq : q.take q.length = q := List.take_length
  have htF : F.take q.length = F := List.take_of_length_le (by wr_omega)
  have hsum := length_pwFlag_add hF
  sep_for fun i => ⟨[aP, q.length, fP, tP, (pwFlag (q.take i) (F.take i)).length, i, 0, 0, 0],
    i ≤ q.length, 20 * (q.length - i) + 50 * q.length + 80,
    [Assn.list aP q, Assn.list fP F,
      Assn.list tP (pwFlag (q.take i) (F.take i) ++ T.drop (pwFlag (q.take i) (F.take i)).length)]⟩
  · have hs := pwFlag_take_succ hhi hF
    have hle := length_pwFlag_le (q.take i) (F.take i)
    simp only [List.length_take] at hle
    sep_step
    · sep_run
      rw [hs]; simp only [hcond, ↓reduceIte]; rw [set_append_drop (by wr_omega)]; simp
    · sep_run
  · rw [htq, htF]
    sep_step
    sep_for fun j => ⟨[aP, q.length, fP, tP,
        (pwFlag q F).length + (pwUnflag (q.take j) (F.take j)).length, q.length,
        (pwFlag q F).length, j, 0],
      j ≤ q.length, 20 * (q.length - j) + 17 * q.length + 60,
      [Assn.list aP q, Assn.list fP F,
        Assn.list tP (pwFlag q F ++ pwUnflag (q.take j) (F.take j) ++
          T.drop ((pwFlag q F).length + (pwUnflag (q.take j) (F.take j)).length))]⟩
    · have hs := pwUnflag_take_succ hhi hF
      have hle := length_pw_le (q.take j) (F.take j) (fun b => b ≠ 1)
      simp only [List.length_take] at hle
      have hmono := length_pwUnflag_take_le hF (j := j + 1) (by wr_omega)
      rw [hs] at hmono
      sep_step
      · sep_run
      · simp only [hcond, ↓reduceIte, List.length_append, List.length_singleton] at hmono
        sep_run
        all_goals rw [hs]; simp only [hcond, ↓reduceIte]
        all_goals first
          | (simp only [List.length_append, List.length_singleton]; wr_omega)
          | (have e : (pwFlag q F).length + (pwUnflag (List.take j q) (List.take j F)).length =
                (pwFlag q F ++ pwUnflag (List.take j q) (List.take j F)).length := by simp
             rw [e, set_append_drop (by rw [← e]; wr_omega)]
             simp only [List.length_append, List.length_singleton, List.append_assoc,
               List.cons_append]
             rw [Nat.add_assoc])
    · rw [htq, htF]
      have hdrop : T.drop ((pwFlag q F).length + (pwUnflag q F).length) = [] := by
        rw [hsum]; simp [hT]
      rw [hdrop, List.append_nil]
      have hlen : (pwFlag q F ++ pwUnflag q F).length = q.length := by simp [hsum]
      sep_step from (pwFlag q F ++ pwUnflag q F, q)
      sep_run
    all_goals (try simp [pwUnflag])

end DownWL

end MinorDecomp

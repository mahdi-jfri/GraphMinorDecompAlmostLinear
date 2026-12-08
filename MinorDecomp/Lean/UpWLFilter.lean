module

public import MinorDecomp.Lean.UpWLPartMath
import WordRAM.Std.ListFacts
import MinorDecomp.Wram.FastArithHook

/-!
# The part of a set in one torso

Lemma 7.4 runs on the whole arena of the superbranch store, so the set `B` it returns for Case 1
of Lemma 10.1 may hold hyperedges outside the torso of the node `nd`. The program `kpFilter`
keeps the hyperedges of `B` in the torso. It tests a hyperedge `e` by two reads: `eh[e]` is the
half-edge of `e`, and `hn[h]` is the node of the half-edge `h` (`kpIn`). It writes the kept
hyperedges at the start of an output array, in `O(|B| + 1)` steps.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The test of `kpFilter`: the node of the half-edge of `e` is `nd`. -/
@[expose] def kpIn (eh hn : List ℕ) (nd e : ℕ) : Prop := hn.getD (eh.getD e 0) 0 = nd

instance (eh hn : List ℕ) (nd e : ℕ) : Decidable (kpIn eh hn nd e) := by
  unfold kpIn; infer_instance

/-- The hyperedges of `B` that pass the test. -/
@[expose] def kpSel (eh hn : List ℕ) (nd : ℕ) (B : List ℕ) : List ℕ :=
  B.filter fun e => decide (kpIn eh hn nd e)

lemma kpSel_take_succ (eh hn : List ℕ) (nd : ℕ) {B : List ℕ} {j : ℕ} (hj : j < B.length) :
    kpSel eh hn nd (B.take (j + 1)) =
      kpSel eh hn nd (B.take j) ++ if kpIn eh hn nd B[j] then [B[j]] else [] := by
  unfold kpSel
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.filter_append]
  by_cases h : kpIn eh hn nd B[j] <;> simp [h]

lemma kpSel_length_le (eh hn : List ℕ) (nd : ℕ) (B : List ℕ) :
    (kpSel eh hn nd B).length ≤ B.length := List.length_filter_le _ _

lemma mem_kpSel {eh hn : List ℕ} {nd : ℕ} {B : List ℕ} {e : ℕ} :
    e ∈ kpSel eh hn nd B ↔ e ∈ B ∧ kpIn eh hn nd e := by
  simp [kpSel]

/-- Writing `v` after the prefix `P` of an array. -/
lemma kp_set_after {P Y : List ℕ} (hP : P.length < Y.length) (v : ℕ) :
    (P ++ Y.drop P.length).set P.length v = (P ++ [v]) ++ Y.drop (P.length + 1) := by
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.drop_eq_getElem_cons hP,
    List.set_cons_zero, List.append_assoc, List.singleton_append]

wram_def kpFilter (ehP, hnP, nd, bP, bl, dP) {
  c := 0
  for j in 0 .. bl {
    e := mem[bP + j]
    h := mem[ehP + e]
    t := mem[hnP + h]
    if t == nd {
      mem[dP + c] := e
      c := c + 1
    }
  }
  return c
}

/-- `kpFilter` writes the hyperedges among the first `bl` entries of `B` that pass the test at
the start of the array `Y`, and returns their number. -/
@[expose] def kpFilterSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (eh, hn, nd, B, bl, Y) args => ⨆ (ehP : ℕ) (hnP : ℕ) (bP : ℕ) (dP : ℕ),
    ⌜args = [ehP, hnP, nd, bP, bl, dP] ∧ bl ≤ B.length ∧ bl ≤ Y.length ∧
      (∀ e ∈ B.take bl, e < eh.length ∧ eh.getD e 0 < hn.length) ∧ bl + 1 < 2 ^ w⌝ *
    Assn.list ehP eh * Assn.list hnP hn * Assn.list bP B * Assn.list dP Y
  post := fun (eh, hn, nd, B, bl, Y) args v => ⨆ (ehP : ℕ) (hnP : ℕ) (bP : ℕ) (dP : ℕ),
    ⌜args = [ehP, hnP, nd, bP, bl, dP] ∧ v = (kpSel eh hn nd (B.take bl)).length⌝ *
    Assn.list ehP eh * Assn.list hnP hn * Assn.list bP B *
    Assn.list dP (kpSel eh hn nd (B.take bl) ++ Y.drop v)

theorem kpFilter_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some kpFilter) :
    Meets w p f ((kpFilterSpec w).withCost fun x _ => 50 * x.2.2.2.2.1 + 30) := by
  sep_enter ⟨eh, hn, nd, B, bl, Y⟩ with hbB hbY hin hw
  sep_step
  sep_for (fun j (t : ℕ × ℕ × ℕ) => ⟨[ehP, hnP, nd, bP, bl, dP,
      (kpSel eh hn nd (B.take j)).length, j, t.1, t.2.1, t.2.2],
      j ≤ bl, 40 * (bl - j) + 10,
      [Assn.list ehP eh, Assn.list hnP hn, Assn.list bP B,
        Assn.list dP (kpSel eh hn nd (B.take j) ++ Y.drop (kpSel eh hn nd (B.take j)).length)]⟩)
    with ⟨e0, h0, t0⟩
  · have hjB : j < B.length := by wr_omega
    have hmem : B[j] ∈ B.take bl := List.mem_iff_getElem.mpr
      ⟨j, by simp; wr_omega, by simp⟩
    obtain ⟨he1, he2⟩ := hin _ hmem
    have hc : (kpSel eh hn nd (B.take j)).length ≤ j :=
      (kpSel_length_le _ _ _ _).trans (by simp)
    have hsucc := kpSel_take_succ eh hn nd hjB
    sep_step
    sep_step
    have hh' : h = eh.getD B[j] 0 := by rw [hh]; exact (List.getD_eq_getElem _ _ he1).symm
    have hhn : h < hn.length := by rw [hh']; exact he2
    sep_step
    have ht' : hn[h] = hn.getD (eh.getD B[j] 0) 0 := by
      rw [← hh', List.getD_eq_getElem _ _ hhn]
    sep_step
    · have hk : kpIn eh hn nd B[j] := by unfold kpIn; rw [← ht']; exact hcond
      rw [hsucc, ite_eq_left hk]
      have hcY : (kpSel eh hn nd (B.take j)).length < Y.length := by wr_omega
      sep_step
      rw [kp_set_after hcY]
      sep_step

    · have hk : ¬ kpIn eh hn nd B[j] := by unfold kpIn; rw [← ht']; exact hcond
      rw [hsucc, ite_eq_right hk, List.append_nil]
      sep_step
  · sep_run

end MinorDecomp

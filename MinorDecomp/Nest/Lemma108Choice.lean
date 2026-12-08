module

public import MinorDecomp.Nest.Lemma108ChoiceProg
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The planar choice as a program (a step of `splitEntry`)

This file puts together the procedures of `Lemma108ChoiceProg.lean` into one procedure
`l108Choice`. From the words `πw` of the matching it writes the words of the planar choice of
Lemma 10.8: the `r` paths of the group (`l108SelWords`) and the guards
(`l108GuardBlock`, whose first `l108GuardWords` words are the guards). By
`SplitInput.exists_choice_words` (`Lemma108ChoiceMath.lean`), these are the words of a planar
choice `I.PlanarChoice r`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The good block of the planar choice, or `9` if there is none. -/
def l108ChC (πw : List ℕ) (r : ℕ) : ℕ := (l108GoodC πw πw.length r).getD 9

/-- The first path of the good block. -/
def l108ChLo (πw : List ℕ) (r : ℕ) : ℕ := l108Lo (l108Rs πw πw.length) r (l108ChC πw r)

/-- The last path of the good block. -/
def l108ChHi (πw : List ℕ) (r : ℕ) : ℕ := l108Hi (l108Rs πw πw.length) r (l108ChC πw r)

/-- The four words of the guards: the sole guard and three zeros, or the four extreme paths. -/
def l108GuardBlock (πw : List ℕ) (u lo hi : ℕ) : List ℕ :=
  match l108SoleM πw u lo hi with
  | some m => [m, 0, 0, 0]
  | none => [0, πw.idxOf (u - 1), πw.idxOf 0, u - 1]

/-- The guards are the first words of the block. -/
theorem l108GuardBlock_take (πw : List ℕ) (u lo hi : ℕ) :
    (l108GuardBlock πw u lo hi).take (l108GuardWords πw u lo hi).length =
      l108GuardWords πw u lo hi := by
  unfold l108GuardBlock l108GuardWords
  cases l108SoleM πw u lo hi <;> rfl

/-- `find` returns the place of a word of a list without repeats. -/
theorem l108_find_idxOf {xs : List ℕ} (hnd : xs.Nodup) {key v : ℕ} (hk : key ∈ xs)
    (hv : v ≤ xs.length) (hbefore : ∀ i < v, xs.getD i 0 ≠ key)
    (hat : v < xs.length → xs.getD v 0 = key) : v = xs.idxOf key := by
  have hj : xs.idxOf key < xs.length := List.idxOf_lt_length_of_mem hk
  have e : xs.getD (xs.idxOf key) 0 = key := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_idxOf hj
  exact l108_find_nodup hnd hj hv (by rw [e]; exact hbefore) (by rw [e]; exact hat)

/-- The `r` words of block `c` are the words of the group. -/
theorem l108_sel_eq {rs : List ℕ} {r c : ℕ} (h : c * r + r ≤ rs.length) :
    (rs.drop (c * r)).take r = List.ofFn fun j : Fin r => rs.getD (c * r + j) 0 := by
  apply List.ext_getElem
  · simp; wr_omega
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp at h2; wr_omega)]

/-- The scratch of `l108Choice`, as one block: the greedy family and the unmarked paths. -/
theorem l108_choice_scratch (sp u : ℕ) (U rs : List ℕ) (hU : U.length = u) (hrs : rs.length ≤ u) :
    Assn.list sp U * Assn.free (sp + u + rs.length) (u - rs.length) * Assn.list (sp + u) rs ≤
      Assn.block sp (2 * u) := by
  calc
    _ ≤ Assn.block sp U.length * Assn.block (sp + u + rs.length) (u - rs.length) *
        Assn.block (sp + u) rs.length := by
      gcongr
      · exact Assn.list_le_block rfl
      · exact Assn.free_le_block _ _
      · exact Assn.list_le_block rfl
    _ = _ := by
      rw [mul_assoc, mul_comm (Assn.block (sp + u + rs.length) _), ← Assn.block_add, hU,
        ← Assn.block_add]
      congr 1
      wr_omega

/-- The planar choice: the greedy family, the unmarked paths, the ends `0` and `u - 1`, the good
block, the words of the group and the guards. The group goes at `sp + 2u` and the four words of
the guards after it. -/
wram_def l108Choice (grP colP findP pickCP pickMP copyP : ℕ) (pw, u, r, sp) {
  z1 := grP(pw, sp, u)
  rsP := sp + u
  n := colP(sp, u, rsP)
  j0 := findP(pw, u, 0)
  e := u - 1
  ju := findP(pw, u, e)
  c := pickCP(pw, rsP, r, u, j0, ju)
  dst := rsP + u
  i := c * r
  z2 := copyP(rsP, i, dst, 0, r)
  lo := mem[rsP + i]
  k := i + r - 1
  hi := mem[rsP + k]
  m := pickMP(pw, u, lo, hi)
  g := dst + r
  if m < u {
    mem[g] := m
    return 1
  }
  mem[g] := 0
  mem[g + 1] := ju
  mem[g + 2] := j0
  mem[g + 3] := e
  return 4
}

/-- `l108Choice` writes the words of the planar choice. The pre asks that `πw` is a permutation of
`0, …, u - 1`, that a good block exists and that there are at least `9 r` unmarked paths, which
`SplitInput.exists_choice_words` gives. The first `2u` words of the free block come back as
scratch. -/
def l108ChoiceSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (πw, r) args => ⨆ (pw : ℕ) (sp : ℕ),
    ⌜args = [pw, πw.length, r, sp] ∧ 1 < 2 ^ w ∧ 1 ≤ r ∧ πw.Nodup ∧
      (∀ v < πw.length, v ∈ πw) ∧ (l108GoodC πw πw.length r).isSome ∧
      9 * r ≤ (l108Rs πw πw.length).length ∧ pw + πw.length < 2 ^ w ∧
      sp + 2 * πw.length + r + 4 < 2 ^ w⌝ *
    Assn.list pw πw * Assn.free sp (2 * πw.length + r + 4)
  post := fun (πw, r) args v => ⨆ (pw : ℕ) (sp : ℕ),
    ⌜args = [pw, πw.length, r, sp] ∧
      v = (l108GuardWords πw πw.length (l108ChLo πw r) (l108ChHi πw r)).length⌝ *
    Assn.list pw πw * Assn.list (sp + 2 * πw.length) (l108SelWords πw πw.length r (l108ChC πw r)) *
    Assn.list (sp + 2 * πw.length + r) (l108GuardBlock πw πw.length (l108ChLo πw r) (l108ChHi πw r)) *
    Assn.block sp (2 * πw.length)

/-- `l108Choice` meets `l108ChoiceSpec` in time `50 u² + 300 u + 30 r + 4000`, when its
procedures are `l108Greedy`, `l108Collect`, `find`, `l108PickC`, `l108PickM` and `copySlice`. -/
theorem l108Choice_meets {w : ℕ} {p : Program} {f grP colP findP pickCP pickMP copyP : ℕ}
    (hp : p.procs[f]? = some (l108Choice grP colP findP pickCP pickMP copyP))
    (hgr : Meets w p grP ((l108GreedySpec w).withCost fun x _ =>
      (50 * x.2.length + 70) * x.2.length + 20))
    (hcol : Meets w p colP ((l108CollectSpec w).withCost fun us _ => 30 * us.length + 20))
    (hfind : Meets w p findP ((findSpec w).withCost fun x _ => 20 * x.1.length + 20))
    (hpickC : Meets w p pickCP ((l108PickCSpec w).withCost fun _ _ => 3200))
    (hpickM : Meets w p pickMP ((l108PickMSpec w).withCost fun x _ => 70 * x.1.length + 20))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((l108ChoiceSpec w).withCost fun x _ =>
      50 * x.1.length * x.1.length + 300 * x.1.length + 30 * x.2 + 4000) := by
  sep_enter ⟨πw, r⟩ with hw hr hnd hperm hsome h9 hpw hsp
  have hRl := l108Zeros_length_le (l108Used πw πw.length) πw.length
  rw [← l108Rs_eq] at hRl
  have hu9 : 9 ≤ πw.length := by wr_omega
  rw [show 2 * πw.length + r + 4 = πw.length + (πw.length + (r + 4)) by wr_omega, Assn.free_add',
    Assn.free_add', Assn.free_add' _ r 4]
  sep_apply (show Assn.free sp πw.length = Assn.list sp (List.replicate πw.length 0) from rfl)
  sep_step from (πw, List.replicate πw.length 0)
  simp only [List.length_replicate]
  rw [show l108GrRun πw (List.replicate πw.length 0) (l108Pairs πw.length) =
    l108Used πw πw.length from rfl]
  have hUl := l108Used_length πw πw.length
  have hRs : l108Zeros (l108Used πw πw.length) (l108Used πw πw.length).length =
      l108Rs πw πw.length := by rw [hUl]; rfl
  sep_step
  sep_apply (show Assn.free (sp + πw.length) πw.length =
    Assn.free (sp + πw.length) (l108Used πw πw.length).length by rw [hUl])
  sep_step from (l108Used πw πw.length)
  rw [hRs, hUl]
  -- the ends `0` and `u - 1`
  sep_step from (πw, 0) with hv1 hv2 hv3
  obtain rfl : j0 = πw.idxOf 0 := l108_find_idxOf hnd (hperm 0 (by wr_omega)) hv1 hv2 hv3
  sep_step
  sep_step from (πw, πw.length - 1) with he hw1 hw2 hw3
  obtain rfl : ju = πw.idxOf (πw.length - 1) :=
    l108_find_idxOf hnd (hperm _ (by wr_omega)) hw1 hw2 hw3
  have hrs : ∀ x ∈ l108Rs πw πw.length, x < πw.length := fun x hx => (mem_l108Rs.mp hx).1
  have hj0 : πw.idxOf 0 < πw.length := List.idxOf_lt_length_of_mem (hperm 0 (by wr_omega))
  have hju : πw.idxOf (πw.length - 1) < πw.length :=
    List.idxOf_lt_length_of_mem (hperm _ (by wr_omega))
  have hcC : ((List.range 9).find? (l108GoodB πw (l108Rs πw πw.length) r (πw.idxOf 0)
      (πw.idxOf (πw.length - 1)))).getD 9 = l108ChC πw r := rfl
  have hc9 : l108ChC πw r < 9 := by
    obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hsome
    have := List.mem_of_find?_eq_some hc0
    unfold l108ChC; rw [hc0]; simpa using this
  generalize hRS : l108Rs πw πw.length = rs at *
  subst hrsP
  sep_step from (πw, rs, r, πw.idxOf 0, πw.idxOf (πw.length - 1))
  rotate_left
  · exact ⟨hw, hr, h9, hrs, hj0, hju, hpw, by wr_omega⟩
  rw [hcC] at hc
  subst hc
  -- the words of the group
  have hcr : l108ChC πw r * r + r ≤ rs.length := by
    have := l108_place_lt h9 hc9 (j := r - 1) (by wr_omega); wr_omega
  have hcrw : l108ChC πw r * r < 2 ^ w := by wr_omega
  sep_step
  sep_step
  sep_apply (show Assn.free (sp + πw.length + πw.length) r =
    Assn.list (sp + πw.length + πw.length) (List.replicate r 0) from rfl)
  sep_step from (rs, List.replicate r 0, l108ChC πw r * r, 0, r)
  have hsel : List.take 0 (List.replicate r 0) ++ (List.take r (List.drop (l108ChC πw r * r) rs) ++
      List.drop (0 + r) (List.replicate r 0)) = l108SelWords πw πw.length r (l108ChC πw r) := by
    unfold l108SelWords; rw [hRS]; simp only [List.take_zero, List.nil_append, zero_add,
      List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
    exact l108_sel_eq hcr
  rw [hsel]
  subst hdst
  -- the guards
  have hi1 : l108ChC πw r * r < rs.length := by wr_omega
  have hi2 : l108ChC πw r * r + r - 1 < rs.length := by wr_omega
  have hLo : l108ChLo πw r = rs[l108ChC πw r * r] := by
    unfold l108ChLo l108Lo; rw [hRS, List.getD_eq_getElem _ _ hi1]
  have hHi : l108ChHi πw r = rs[l108ChC πw r * r + r - 1] := by
    unfold l108ChHi l108Hi; rw [hRS, List.getD_eq_getElem _ _ (by wr_omega)]; congr 1; wr_omega
  have hlo : rs[l108ChC πw r * r] < πw.length := hrs _ (List.getElem_mem _)
  have hhi : rs[l108ChC πw r * r + r - 1] < πw.length := hrs _ (List.getElem_mem _)
  sep_step
  sep_step
  sep_step
  sep_step from (πw, rs[l108ChC πw r * r], rs[l108ChC πw r * r + r - 1])
  rw [← hLo, ← hHi] at hm
  sep_apply (l108_choice_scratch sp πw.length (l108Used πw πw.length) rs hUl hRl)
  have hS1 : m < πw.length →
      l108SoleM πw πw.length (l108ChLo πw r) (l108ChHi πw r) = some m := by
    intro hmu
    revert hm
    cases l108SoleM πw πw.length (l108ChLo πw r) (l108ChHi πw r) with
    | none => intro hm; simp at hm; wr_omega
    | some x => intro hm; simp at hm; rw [hm]
  have hS2 : ¬ m < πw.length → l108SoleM πw πw.length (l108ChLo πw r) (l108ChHi πw r) = none := by
    intro hmu
    revert hm
    cases h : l108SoleM πw πw.length (l108ChLo πw r) (l108ChHi πw r) with
    | none => intro _; rfl
    | some x =>
      intro hm
      unfold l108SoleM at h
      have := List.mem_of_find?_eq_some h
      simp at hm this; wr_omega
  sep_apply (show Assn.free (sp + πw.length + πw.length + r) 4 =
    Assn.list (sp + πw.length + πw.length + r) [0, 0, 0, 0] from rfl)
  sep_run
  · unfold l108GuardBlock; rw [hS1 hcond]; rfl
  · unfold l108GuardWords; rw [hS1 hcond]; rfl
  · have h1 : g + 1 - (sp + πw.length + πw.length + r) = 1 := by wr_omega
    have h2 : g + 2 - (sp + πw.length + πw.length + r) = 2 := by wr_omega
    have h3 : g + 3 - (sp + πw.length + πw.length + r) = 3 := by wr_omega
    rw [h1, h2, h3, he]
    unfold l108GuardBlock; rw [hS2 (by wr_omega)]; rfl
  · unfold l108GuardWords; rw [hS2 (by wr_omega)]; rfl

/-- **The words of `l108Choice` are a planar choice**. For a split input with
`9 r + 2 B ≤ u`, the words of `π` meet the pre of `l108ChoiceSpec`, and the words that `l108Choice`
writes are the group and the guards of a planar choice. -/
theorem SplitInput.choice_prog {p B x M : ℕ} (I : SplitInput p B x M) {r : ℕ} (hr : 1 ≤ r)
    (hu : 9 * r + 2 * B ≤ I.u) :
    (l108PiWords I.π).length = I.u ∧ (l108PiWords I.π).Nodup ∧
      (∀ v < I.u, v ∈ l108PiWords I.π) ∧ (l108GoodC (l108PiWords I.π) I.u r).isSome ∧
      9 * r ≤ (l108Rs (l108PiWords I.π) I.u).length ∧
      ∃ pc : I.PlanarChoice r,
        List.ofFn (fun j => (pc.sel j).1) =
          l108SelWords (l108PiWords I.π) I.u r (l108ChC (l108PiWords I.π) r) ∧
        pc.guards.map Fin.val = l108GuardWords (l108PiWords I.π) I.u
          (l108ChLo (l108PiWords I.π) r) (l108ChHi (l108PiWords I.π) r) := by
  obtain ⟨pc, c, hc, hsel, hg⟩ := I.exists_choice_words hr hu
  have hl : (l108PiWords I.π).length = I.u := by simp [l108PiWords]
  have hC : l108ChC (l108PiWords I.π) r = c := by unfold l108ChC; rw [hl, hc]; rfl
  have hrsl : I.u + 2 ≤ (l108Rs (l108PiWords I.π) I.u).length + 2 * B :=
    l108Rs_length (l108PiWords_getD I.π) I.no_perm_crosses
  refine ⟨hl, l108PiWords_nodup I.π, fun v hv => ?_, by rw [hc]; rfl, by wr_omega, pc, ?_, ?_⟩
  · simp only [l108PiWords, List.mem_ofFn]
    exact ⟨I.π.symm ⟨v, hv⟩, by simp⟩
  · rw [hC]; exact hsel
  · unfold l108ChLo l108ChHi; rw [hC, hl]; exact hg

end

end MinorDecomp

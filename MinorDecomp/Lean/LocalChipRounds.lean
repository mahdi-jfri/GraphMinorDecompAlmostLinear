module

public import MinorDecomp.Lean.LocalChipRound
import MinorDecomp.Wram.FastArithHook

/-!
# The rounds of the violator search of Korhonen's Lemma 7.3

`lcRounds` runs `r` rounds (`LocalChipRound.lean`) on a list `Q` of hyperedges whose vertices
carry numbers in the marks `vm`. Round `j` keeps the hyperedges whose number in place `j + 1`
(in increasing order) is the most common one. After the `r` rounds, the kept list `C` is a
sublist of `Q`, all its hyperedges agree on their numbers in the places `0, …, r`, and
`|Q| ≤ s1^r |C|` (`length_le_mul_countP`). Its cost is `r` times that of one round.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

private lemma lcWork_sublist {G : HGraph ℕ ℕ} {C Q : List ℕ} (h : C.Sublist Q) (c : ℕ) :
    lcWork G C c ≤ lcWork G Q c := by
  unfold lcWork
  exact (h.map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- The keys of a round lie in `1, …, s1`. -/
private lemma lcKey_mem {S : HGState} {vm : List ℕ} {t s1 : ℕ} (ht : t ≤ s1) (hs : 1 ≤ s1) (e : ℕ) :
    1 ≤ lcKey S vm t s1 e ∧ lcKey S vm t s1 e ≤ s1 := by
  refine ⟨?_, lcNxt_le _ _ _⟩
  rcases Nat.lt_or_ge t s1 with h | h
  · have := lt_lcNxt (l := lcIds S vm e) h; unfold lcKey; wr_omega
  · unfold lcKey; rw [show t = s1 by wr_omega, lcNxt_self]; exact hs

/-- The state of the rounds after `j` rounds: `C` is kept from `Q`, all its hyperedges have
number `t` in place `j`, they agree on the places `0, …, j`, and `|Q| ≤ s1^j |C|`. -/
structure LcRoundsInv (S : HGState) (vm Q : List ℕ) (s1 j : ℕ) (C : List ℕ) (t : ℕ) : Prop where
  sub : C.Sublist Q
  t_le : t ≤ s1
  at_j : ∀ e ∈ C, lcSeq (lcIds S vm e) s1 j = t
  agree : ∀ e ∈ C, ∀ e' ∈ C, ∀ i ≤ j, lcSeq (lcIds S vm e) s1 i = lcSeq (lcIds S vm e') s1 i
  size : Q.length ≤ s1 ^ j * C.length

private lemma lcRoundsInv_zero (S : HGState) (vm Q : List ℕ) (s1 : ℕ) :
    LcRoundsInv S vm Q s1 0 Q 0 :=
  ⟨List.Sublist.refl _, Nat.zero_le _, fun _ _ => rfl,
    fun _ _ _ _ i hi => by rw [show i = 0 by wr_omega]; rfl, by simp⟩

/-- One round keeps the state. -/
private lemma lcRoundsInv_step {S : HGState} {vm Q : List ℕ} {s1 j : ℕ} {C : List ℕ} {t d : ℕ}
    (hs : 1 ≤ s1) (h : LcRoundsInv S vm Q s1 j C t) (hd : d ≤ s1)
    (hmax : ∀ d', 1 ≤ d' → d' ≤ s1 →
      (lcCounts (lcKey S vm t s1) C (s1 + 1)).getD d' 0 ≤
        (lcCounts (lcKey S vm t s1) C (s1 + 1)).getD d 0) :
    LcRoundsInv S vm Q s1 (j + 1) (C.filter fun e => lcKey S vm t s1 e = d) d := by
  have hkey : ∀ e ∈ C, lcSeq (lcIds S vm e) s1 (j + 1) = lcKey S vm t s1 e := by
    intro e he
    simp only [lcSeq, lcKey, h.at_j e he]
  refine ⟨(List.filter_sublist).trans h.sub, hd, ?_, ?_, ?_⟩
  · intro e he
    have he' := List.mem_filter.mp he
    rw [hkey e he'.1]; simpa using he'.2
  · intro e he e' he' i hi
    have h1 := List.mem_filter.mp he
    have h2 := List.mem_filter.mp he'
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact h.agree e h1.1 e' h2.1 i (by wr_omega)
    · rw [show i = j + 1 by wr_omega, hkey e h1.1, hkey e' h2.1]
      simp only [decide_eq_true_eq] at h1 h2
      rw [h1.2, h2.2]
  · have hmax' : ∀ d', 1 ≤ d' → d' ≤ s1 → C.countP (fun e => lcKey S vm t s1 e = d') ≤
        C.countP (fun e => lcKey S vm t s1 e = d) := by
      intro d' h1 h2
      have := hmax d' h1 h2
      rwa [getD_lcCounts (by wr_omega), getD_lcCounts (by wr_omega)] at this
    have hl := length_le_mul_countP C (lcKey S vm t s1) s1 d
      (fun e _ => lcKey_mem h.t_le hs e) hmax'
    rw [List.countP_eq_length_filter] at hl
    calc Q.length ≤ s1 ^ j * C.length := h.size
      _ ≤ s1 ^ j * (s1 * (C.filter fun e => lcKey S vm t s1 e = d).length) :=
          Nat.mul_le_mul_left _ hl
      _ = s1 ^ (j + 1) * (C.filter fun e => lcKey S vm t s1 e = d).length := by ring

wram_def lcRounds (countP argP filterP : ℕ) (descP, cP, cLen, s1, cntP, r) {
  t := 0
  for j in 0 .. r {
    x := countP(descP, cP, cLen, t, s1, cntP)
    d := argP(cntP, s1)
    cLen := filterP(descP, cP, cLen, t, s1, d)
    t := d
  }
  return cLen
}

/-- The cost of `lcRounds` on `Q`: `r` rounds, each at most twice `lcWork Q` and `O(s1)`. -/
@[expose] def lcRoundsCost (G : HGraph ℕ ℕ) (Q : List ℕ) (s1 r : ℕ) : ℕ :=
  r * (2 * lcWork G Q 120 + 40 * s1 + 150) + 30

/-- `lcRounds` runs `r` rounds on the hyperedges `Q` at the start of the array at `cP`. It returns
the length of the kept list `C`, which then starts the array, with the facts of
`LcRoundsInv` at `j = r`. -/
@[expose] def lcRoundsSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (L, S, vm, Q, rest, s1, r) args => ⨆ (cP : ℕ) (cntP : ℕ),
    ⌜args = [L.descP, cP, Q.length, s1, cntP, r] ∧ S.Valid ∧ vm.length = S.capV ∧
      (∀ e ∈ Q, e ∈ S.toHGraph.edges) ∧ 1 ≤ s1 ∧ Q.length + 1 < 2 ^ w ∧ s1 + 1 < 2 ^ w ∧
      L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
      L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧
      L.eiNextP + S.capI < 2 ^ w ∧ cntP + (s1 + 1) < 2 ^ w⌝ *
    hgAssn L { S with vMark := vm } * Assn.list cP (Q ++ rest) *
    Assn.list cntP (List.replicate (s1 + 1) 0)
  post := fun (L, S, vm, Q, rest, s1, r) args v => ⨆ (cP : ℕ) (cntP : ℕ) (C : List ℕ)
      (rest' : List ℕ) (t : ℕ),
    ⌜args = [L.descP, cP, Q.length, s1, cntP, r] ∧ v = C.length ∧
      (C ++ rest').length = (Q ++ rest).length ∧ LcRoundsInv S vm Q s1 r C t⌝ *
    hgAssn L { S with vMark := vm } * Assn.list cP (C ++ rest') *
    Assn.list cntP (List.replicate (s1 + 1) 0)

theorem lcRounds_meets {w : ℕ} {p : Program} {f countP argP filterP : ℕ}
    (hp : p.procs[f]? = some (lcRounds countP argP filterP))
    (hcount : Meets w p countP ((lcCountSpec w).withCost fun x _ =>
      lcWork x.2.1.toHGraph x.2.2.2.1 120 + 30))
    (harg : Meets w p argP ((lcArgMaxSpec w).withCost fun x _ => 40 * x.2 + 30))
    (hfilter : Meets w p filterP ((lcFilterSpec w).withCost fun x _ =>
      lcWork x.2.1.toHGraph x.2.2.2.1 120 + 30)) :
    Meets w p f ((lcRoundsSpec w).withCost fun x _ =>
      lcRoundsCost x.2.1.toHGraph x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  sep_enter ⟨L, S, vm, Q, rest, s1, r⟩ with hV hlenM hQ hs1 hwQ hws hdesc hvM heH hiV heiN hcnt
  sep_step
  sep_for (fun j (st : List ℕ × List ℕ × ℕ × ℕ × ℕ) => ⟨[L.descP, cP, st.1.length, s1, cntP, r,
      st.2.2.1, j, st.2.2.2.1, st.2.2.2.2],
      j ≤ r ∧ (st.1 ++ st.2.1).length = (Q ++ rest).length ∧
        LcRoundsInv S vm Q s1 j st.1 st.2.2.1,
      (r - j) * (2 * lcWork S.toHGraph Q 120 + 40 * s1 + 140) + 10,
      [hgAssn L { S with vMark := vm }, Assn.list cP (st.1 ++ st.2.1),
        Assn.list cntP (List.replicate (s1 + 1) 0)]⟩) with ⟨C, rs, t, x0, d0⟩
  · have hI := hinv_2
    have hCsub : ∀ e ∈ C, e ∈ S.toHGraph.edges := fun e he => hQ e (hI.sub.subset he)
    have hCw : C.length + 1 < 2 ^ w := by
      have := hI.sub.length_le; wr_omega
    have hW := lcWork_sublist (G := S.toHGraph) hI.sub 120
    have hz0 : (lcCounts (lcKey S vm t s1) C (s1 + 1)).getD 0 0 = 0 := by
      rw [getD_lcCounts (by wr_omega), List.countP_eq_zero]
      intro e _
      have := lcKey_mem (S := S) (vm := vm) hI.t_le hs1 e
      simp only [decide_eq_true_eq]; wr_omega
    sep_step from (L, S, vm, C, rs, t, s1)
    sep_step from (lcCounts (lcKey S vm t s1) C (s1 + 1), s1)
    have hdle : d ≤ s1 := by assumption
    have hmax := h_1
    sep_step from (L, S, vm, C, rs, t, s1, d)
    have hstep := lcRoundsInv_step hs1 hI hdle hmax
    have hrm : r - j = (r - (j + 1)) + 1 := by wr_omega
    have hFl := List.length_filter_le (fun e => lcKey S vm t s1 e = d) C
    have hlen1 := hinv_1
    simp only [List.length_append] at hlen1
    sep_run
  · have hI := hinv_2
    sep_run
    sep_exists cP
    exact hI
  all_goals first
    | (simp; done)
    | exact lcRoundsInv_zero S vm Q s1
    | (unfold lcRoundsCost; simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]; push_cast; ring_nf;
       wr_nlinarith)

end MinorDecomp

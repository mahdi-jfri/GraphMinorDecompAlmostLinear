module

public import MinorDecomp.Nest.Lemma108MarkOps
public import MinorDecomp.Nest.Lemma108ProgPrep
public import MinorDecomp.Nest.Lemma108Sep
public import MinorDecomp.Flow.Spec
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The marks of the blue ends (a step of `splitEntry`)

The flow of the separation step runs from the blue ends of gap `0` to the blue
ends of gap `1` (`blueEnds I o`): the first vertices of the first `x` blue radial paths and of the
last `x` blue radial paths. The flow takes each set as a mark array (`markSet`). The state holds the
first vertex of each blue radial path through the start of its part (`l108_blue_ends`), so the
program reads it in two steps and puts `1` there.

* `l108MarkEnds`, `l108MarkEnds_meets`: put a word at the places `endsWords W base len`.
* `blueEnds_words`: the words read for gap `o` are the blue ends, from word `blueBase I o` on.
* `markSet_blueEnds`: the mark array is the mark array of `blueEnds I o`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

theorem l108_endsWords_succ (W : List ℕ) (base i : ℕ) :
    endsWords W base (i + 1) = endsWords W base i ++ [W.getD (W.getD (base + i) 0) 0] := by
  unfold endsWords
  rw [List.ofFn_succ_last]
  simp

theorem l108_endsWords_zero (W : List ℕ) (base : ℕ) : endsWords W base 0 = [] := rfl

/-- Put the word `a` at the places `W[W[base]], …, W[W[base + len - 1]]` of the mask at `mk`. -/
wram_def l108MarkEnds (wP, base, len, mk, a) {
  for i in 0 .. len {
    b := mem[wP + base + i]
    c := mem[wP + b]
    mem[mk + c] := a
  }
  return 0
}

/-- `l108MarkEnds` turns the mask `M` into `l108Put M (endsWords W base len) a`. -/
def l108MarkEndsSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (W, base, len, M, a) args => ⨆ (wP : ℕ) (mk : ℕ),
    ⌜args = [wP, base, len, mk, a] ∧ 1 < 2 ^ w ∧ base + len ≤ W.length ∧
      wP + W.length < 2 ^ w ∧ mk + M.length < 2 ^ w ∧ a < 2 ^ w ∧
      ∀ i < len, W.getD (base + i) 0 < W.length ∧ W.getD (W.getD (base + i) 0) 0 < M.length⌝ *
    Assn.list wP W * Assn.list mk M
  post := fun (W, base, len, M, a) args v => ⨆ (wP : ℕ) (mk : ℕ),
    ⌜args = [wP, base, len, mk, a] ∧ v = 0⌝ *
    Assn.list wP W * Assn.list mk (l108Put M (endsWords W base len) a)

/-- `l108MarkEnds` meets `l108MarkEndsSpec` in time `30 len + 20`. -/
theorem l108MarkEnds_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some l108MarkEnds) :
    Meets w p f ((l108MarkEndsSpec w).withCost fun x _ => 30 * x.2.2.1 + 20) := by
  sep_enter ⟨W, base, len, M, a⟩ with hw hlen hwP hmk ha hidx
  sep_apply (show Assn.list mk M = Assn.list mk (l108Put M (endsWords W base 0) a) by
    simp [l108_endsWords_zero, l108Put_nil])
  sep_for (fun i (st : ℕ × ℕ) => ⟨[wP, base, len, mk, a, i, st.1, st.2], i ≤ len,
    20 * (len - i) + 2,
    [Assn.list wP W, Assn.list mk (l108Put M (endsWords W base i) a)]⟩) with ⟨b0, c0⟩
  · obtain ⟨hi1, hi2⟩ := hidx i hhi
    have hg : W.getD (base + i) 0 = W[base + i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    rw [hg] at hi1 hi2
    have hg2 : W.getD W[base + i] 0 = W[W[base + i]]'hi1 := List.getD_eq_getElem _ _ hi1
    rw [hg2] at hi2
    sep_step
    subst hb
    sep_step
    subst hc
    sep_step
    · rw [l108_endsWords_succ, hg, hg2, ← l108Put_snoc]
  · sep_run

namespace SplitInput

variable {p B x M : ℕ} (I : SplitInput p B x M)

/-- The word of the state where the blue ends of gap `o` start to be pointed at: the parts of
the vertices of the blue radial paths start at word `10 + 2t + t / 2` of the header, and gap `1`
takes the last `x` of them. -/
def blueBase (o : ℕ) : ℕ :=
  10 + 2 * I.t + I.t / 2 + if o = 0 then 0 else I.t / 2 - x

theorem x_le_half : x ≤ I.t / 2 := by
  have := I.half_eq
  have := I.u_ge
  wr_omega

/-- **The words read for gap `o`** are the first vertices of its `x` blue legs. -/
theorem blueEnds_words (o : ℕ) :
    endsWords (encodeBankedCylinder I.cyl) (I.blueBase o) x =
      List.ofFn fun j : Fin x => (I.cyl.blue (I.blueLeg o j)).first := by
  have hx := I.x_le_half
  have ht : I.t = M * x := rfl
  by_cases ho : o = 0
  · have h := l108_blue_ends I.cyl (x := 0) (u := x) (by wr_omega)
    have e : I.blueBase o = 10 + 2 * (M * x) + M * x / 2 + 0 := by
      unfold blueBase; simp [ho]
    rw [e, h]
    unfold l108BlueEnds
    congr 1
    funext j
    congr 2
    unfold blueLeg
    simp only [ho, ↓reduceIte]
    exact Fin.ext (by simp)
  · have h := l108_blue_ends I.cyl (x := I.t / 2 - x) (u := x) (by wr_omega)
    have e : I.blueBase o = 10 + 2 * (M * x) + M * x / 2 + (I.t / 2 - x) := by
      unfold blueBase; simp [ho]
    rw [e, h]
    unfold l108BlueEnds
    congr 1
    funext j
    congr 2
    unfold blueLeg
    simp only [ho, ↓reduceIte]

theorem l108_endsWords_getD {enc : List ℕ} {base k i : ℕ} (h : i < k) :
    (endsWords enc base k).getD i 0 = enc.getD (enc.getD (base + i) 0) 0 := by
  have hl : i < (endsWords enc base k).length := by simpa [endsWords] using h
  rw [List.getD_eq_getElem _ _ hl]
  simp [endsWords]

/-- The first vertex of blue leg `j` of gap `o`, through the words of the state. -/
theorem blueEnds_getD (o : ℕ) {i : ℕ} (hi : i < x) :
    (encodeBankedCylinder I.cyl).getD ((encodeBankedCylinder I.cyl).getD (I.blueBase o + i) 0) 0 =
      (I.cyl.blue (I.blueLeg o ⟨i, hi⟩)).first := by
  rw [← l108_endsWords_getD hi, I.blueEnds_words o, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- The reads of `l108MarkEnds` for gap `o` stay inside the state, and the ends are vertices. -/
theorem blueEnds_ok (o : ℕ) :
    I.blueBase o + x ≤ (encodeBankedCylinder I.cyl).length ∧
    ∀ i < x, (encodeBankedCylinder I.cyl).getD (I.blueBase o + i) 0 <
        (encodeBankedCylinder I.cyl).length ∧
      (encodeBankedCylinder I.cyl).getD ((encodeBankedCylinder I.cyl).getD (I.blueBase o + i) 0)
        0 < I.S.graph.n := by
  have hx := I.x_le_half
  have ht : I.t = M * x := rfl
  have hte := I.cyl.ht_even
  have hok := l108_blue_ends_ok I.cyl (x := if o = 0 then 0 else I.t / 2 - x) (u := x)
    (by split_ifs <;> wr_omega)
  have he : encodeBankedCylinder I.cyl = encParts I.cyl.l108Parts := rfl
  have hl := I.cyl.l108Parts_length
  have hel := encParts_length I.cyl.l108Parts
  refine ⟨?_, fun i hi => ⟨(hok i hi).2, ?_⟩⟩
  · rw [he]
    unfold blueBase
    split_ifs <;> wr_omega
  · rw [I.blueEnds_getD o hi]
    have hp := I.cyl.blue_isPath (I.blueLeg o ⟨i, hi⟩)
    obtain ⟨v, l, hvl⟩ := List.exists_cons_of_ne_nil hp.1
    have hv := hp.2.2.2.1 v (by rw [hvl]; exact List.mem_cons_self)
    unfold Path.first
    rw [hvl]
    exact hv

/-- **The mark array of the blue ends of gap `o`.** -/
theorem markSet_blueEnds (o : ℕ) :
    Flow.markSet (l108Put (List.replicate I.S.graph.n 0)
      (endsWords (encodeBankedCylinder I.cyl) (I.blueBase o) x) 1) =
      (Drawn.blueEnds I o : Set ℕ) := by
  ext v
  rw [Finset.mem_coe, Drawn.mem_blueEnds]
  unfold Flow.markSet
  rw [Set.mem_ofPred_eq, l108Put_length, List.length_replicate, I.blueEnds_words o]
  constructor
  · rintro ⟨hv, hne⟩
    rw [l108Put_getD _ _ _ (by simpa using hv)] at hne
    by_cases hm : v ∈ List.ofFn fun j : Fin x => (I.cyl.blue (I.blueLeg o j)).first
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
      exact ⟨j, hj⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), List.getD_replicate (h := hv)] at hne
      exact absurd rfl hne
  · rintro ⟨j, rfl⟩
    have hok := ((I.blueEnds_ok o).2 j.1 j.2).2
    rw [I.blueEnds_getD o j.2] at hok
    have hmem : (I.cyl.blue (I.blueLeg o j)).first ∈
        List.ofFn fun j : Fin x => (I.cyl.blue (I.blueLeg o j)).first :=
      List.mem_ofFn.mpr ⟨j, rfl⟩
    refine ⟨hok, ?_⟩
    rw [l108Put_getD _ _ _ (by simpa using hok), ite_eq_left_of_eq_true _ _ (eq_true hmem)]
    exact one_ne_zero

end SplitInput

end

end MinorDecomp

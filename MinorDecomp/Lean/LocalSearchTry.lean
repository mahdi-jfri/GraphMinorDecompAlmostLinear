module

public import MinorDecomp.Lean.LocalSearchSplitMath
public import MinorDecomp.Flow.MainProof
import MinorDecomp.Wram.FastArithHook

/-!
# Trying one split (for Korhonen, Lemma 7.1)

Korhonen's proof of Lemma 7.1 (`lem:algffwlpre`) tries every split of
`bd(A)` into three parts and runs one flow for each. This file gives the program for one split.

`lsTrySplit` sets the three mark arrays of the split `D` with `lsSetMarks`. If the flow is asked
for at least one path, it runs `Flow.disjointPaths` in the work area at `h`. When the answer is a
separator it returns `1` and leaves the answer at `h`. Otherwise it fills the work area with zeros
again and returns `0`, so that the next split can use the same area.

When it returns `0`, the split is not good (`LsGood`): either no path is asked for, or some answer
of the flow is a set of paths. Lemma `ls_split_complete` says that a good split exists when the
bipartition asked for exists, so a search that sees no good split may report that none exists.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Helpers on the work area -/

/-- The answer of the flow and the rest of its area form one list of the size of the area. -/
lemma ls_list_block_le (a : ℕ) (out : List ℕ) (n : ℕ) (hle : out.length ≤ n) :
    Assn.list a out * Assn.block (a + out.length) (n - out.length) ≤
      ⨆ L : List ℕ, ⌜L.length = n ∧ out <+: L⌝ * Assn.list a L := by
  rw [Assn.block, Assn.mul_iSup]
  refine Assn.iSup_le_iff'.mpr fun l => ?_
  rw [mul_left_comm, Assn.pure_mul_le]
  intro hl
  rw [← Assn.list_append]
  exact Assn.le_iSup_of (out ++ l)
    (Assn.le_pure_mul ⟨by simp only [List.length_append]; wr_omega, List.prefix_append _ _⟩ le_rfl)

/-- Two tanks side by side form one tank. -/
lemma ls_tank_merge (a m n : ℕ) : Assn.tank a m * Assn.tank (a + m) n = Assn.tank a (m + n) := by
  simp only [Assn.tank, Assn.free, List.replicate_add, Assn.list_append, List.length_replicate,
    Nat.cast_add, Assn.credits_add]
  ac_rfl

/-- The free cells `Assn.free a n` sit somewhere in the list of atoms. -/
class LsPullFree (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) : Prop where
  perm : Hs.Perm (Assn.free a n :: Hs')

instance (a n : ℕ) (Hs : List Assn) : LsPullFree a n (Assn.free a n :: Hs) Hs where
  perm := List.Perm.refl _

instance (a n : ℕ) (x : Assn) (Hs Hs' : List Assn) [h : LsPullFree a n Hs Hs'] :
    LsPullFree a n (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

/-- Pay `n` credits to turn `n` free cells into a tank of size `n`. -/
theorem SE.ls_pull_tank {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : LsPullFree a n Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Assn.tank a n :: Hs') s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a n :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

/-! ## Good splits -/

/-- The number of paths that the flow is asked for on the split `D`. -/
def lsK (I D : List ℕ) (b₁ b₂ : ℕ) : ℕ :=
  lsFlowK b₁ b₂ I.length (lsPartCount D 2 I.length) (lsPartCount D 0 I.length)
    (lsPartCount D 1 I.length)

lemma lsK_le (I D : List ℕ) (b₁ b₂ : ℕ) : lsK I D b₁ b₂ ≤ I.length + 1 := by
  unfold lsK lsFlowK
  split_ifs <;> wr_omega

/-- The answers of the flow on the split `D`: from `Y₁` to `Y₂` in `G* - Y₀`. -/
def LsAnswer (H : Graph) (I D : List ℕ) (b₁ b₂ : ℕ) (out : List ℕ) : Prop :=
  Flow.IsDisjointPathsAnswer H ((Finset.range H.n \ lsPartSet I D 2 I.length : Finset ℕ) : Set ℕ)
    (lsPartSet I D 0 I.length : Set ℕ) (lsPartSet I D 1 I.length : Set ℕ) (lsK I D b₁ b₂) out

/-- A split is good when the flow is asked for at least one path and every answer is a
separator. -/
def LsGood (H : Graph) (I D : List ℕ) (b₁ b₂ : ℕ) : Prop :=
  0 < lsK I D b₁ b₂ ∧ ∀ out, LsAnswer H I D b₁ b₂ out → out.headD 0 = 1

/-- The flow cost for at most `β + 1` paths. -/
lemma disjointPathsCost_le_beta {n m k β : ℕ} (hk : k ≤ β + 1) :
    Flow.disjointPathsCost n m k ≤ (β + 1) * (900 * n + 250 * m + 250) + 280 * n + 260 := by
  unfold Flow.disjointPathsCost
  split_ifs
  · wr_omega
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _) _

/-! ## The program -/

/-- Set the marks of the split at `digP`, and run the flow when it is asked for a path. Return `1`
when the answer at `h` is a separator; otherwise fill the area at `h` with zeros and return `0`. -/
wram_def lsTrySplit (setMarksP flowP fillP : ℕ)
    (idxP, digP, beta, mA, mB, mV, o, b, e, n, b1, b2, h) {
  k := setMarksP(idxP, digP, beta, mA, mB, mV, n, b1, b2)
  r := 0
  if 0 < k {
    x := flowP(o, b, e, n, mA, mB, mV, k, h)
    t := mem[h]
    if t == 1 {
      r := 1
    } else {
      x := fillP(h, 14 * n + 5, 0)
    }
  }
  return r
}

/-- The cost of `lsTrySplit` on a graph with `n` vertices and `m` edges and a boundary of size
`β`. -/
def lsTryCost (n m β : ℕ) : ℕ := (β + 1) * (900 * n + 250 * m + 250) + 600 * n + 40 * β + 600

/-- The spec of `lsTrySplit`. The input is `(G*, I, D, mA, mB, mV, b₁, b₂, R)`, where `I` lists the
numbers of the boundary vertices in `G*`, `D` is the split, `mA, mB, mV` are the old contents of
the mark arrays, and `R` is the size of the tank after the work area. -/
def lsTrySplitSpec (w : ℕ) :
    Spec (Graph × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (H, I, D, mA, mB, mV, b₁, b₂, R) args =>
    ⨆ (idxP : ℕ) (digP : ℕ) (mAP : ℕ) (mBP : ℕ) (mVP : ℕ) (o : ℕ) (b : ℕ) (e : ℕ) (h : ℕ),
      ⌜args = [idxP, digP, I.length, mAP, mBP, mVP, o, b, e, H.n, b₁, b₂, h] ∧ H.IsValid ∧
        D.length = I.length ∧ (∀ t < I.length, I.getD t 0 < H.n) ∧
        (∀ t < I.length, D.getD t 0 < 3) ∧
        mA.length = H.n ∧ mB.length = H.n ∧ mV.length = H.n ∧ I.length + 1 < 2 ^ w ∧
        h + Flow.flowSpace H.n < 2 ^ w ∧ 15 < 2 ^ w⌝ *
      Wram.incAssn o b e H * Assn.list idxP I * Assn.list digP D *
      Assn.list mAP mA * Assn.list mBP mB * Assn.list mVP mV *
      Assn.list h (List.replicate (Flow.flowSpace H.n) 0) *
      Assn.tank (h + Flow.flowSpace H.n) R
  post := fun (H, I, D, _mA, _mB, _mV, b₁, b₂, R) args v =>
    ⨆ (idxP : ℕ) (digP : ℕ) (mAP : ℕ) (mBP : ℕ) (mVP : ℕ) (o : ℕ) (b : ℕ) (e : ℕ) (h : ℕ)
      (L : List ℕ),
      ⌜args = [idxP, digP, I.length, mAP, mBP, mVP, o, b, e, H.n, b₁, b₂, h] ∧
        L.length = Flow.flowSpace H.n ∧
        (v = 1 → ∃ out, out <+: L ∧ LsAnswer H I D b₁ b₂ out ∧ out.headD 0 = 1) ∧
        (v ≠ 1 → v = 0 ∧ L = List.replicate (Flow.flowSpace H.n) 0 ∧ ¬ LsGood H I D b₁ b₂)⌝ *
      Wram.incAssn o b e H * Assn.list idxP I * Assn.list digP D *
      Assn.list mAP (lsMarkArr H.n (lsPartSet I D 0 I.length) 1 0) *
      Assn.list mBP (lsMarkArr H.n (lsPartSet I D 1 I.length) 1 0) *
      Assn.list mVP (lsMarkArr H.n (lsPartSet I D 2 I.length) 0 1) *
      Assn.list h L * Assn.tank (h + Flow.flowSpace H.n) R

theorem lsTrySplit_meets {w : ℕ} {p : Program} {f setMarksP flowP fillP : ℕ}
    (hp : p.procs[f]? = some (lsTrySplit setMarksP flowP fillP))
    (hset : Meets w p setMarksP ((lsSetMarksSpec w).withCost fun x _ =>
      42 * x.1 + 40 * x.2.1.length + 140))
    (hflow : Meets w p flowP ((Flow.disjointPathsSpec w).withCost fun x _ =>
      Flow.disjointPathsCost x.G.n x.G.m x.k))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((lsTrySplitSpec w).withCost fun x _ =>
      lsTryCost x.1.n x.1.m x.2.1.length) := by
  sep_enter ⟨H, I, D, mA, mB, mV, b₁, b₂, R⟩ with hH hDI hIn hD3 hlA hlB hlV hw hhw hw15
  have hfs : Flow.flowSpace H.n = 14 * H.n + 5 := rfl
  have hY0 := lsPartSet_lt (D := D) (c := 0) le_rfl hIn
  have hY1 := lsPartSet_lt (D := D) (c := 1) le_rfl hIn
  have hkle := lsK_le I D b₁ b₂
  have hcost := disjointPathsCost_le_beta (n := H.n) (m := H.m) hkle
  sep_step from (H.n, I, D, mA, mB, mV, b₁, b₂)
  rw [← lsK] at hk
  subst hk
  sep_step
  sep_step
  · have hk0 : 0 < lsK I D b₁ b₂ := by assumption
    sep_apply (show Assn.list h (List.replicate (Flow.flowSpace H.n) 0) =
      Assn.free h (Flow.flowSpace H.n) from rfl)
    apply SE.ls_pull_tank (a := h) (n := Flow.flowSpace H.n)
    sep_apply (ls_tank_merge h (Flow.flowSpace H.n) R)
    sep_step
    sep_step from (⟨H, lsMarkArr H.n (lsPartSet I D 0 I.length) 1 0,
      lsMarkArr H.n (lsPartSet I D 1 I.length) 1 0, lsMarkArr H.n (lsPartSet I D 2 I.length) 0 1,
      lsK I D b₁ b₂, R⟩ : Flow.FlowInput) with hout_le hout_ans
    have hans : LsAnswer H I D b₁ b₂ out := by
      unfold LsAnswer
      rw [markSet_lsMarkArr_one hY0, markSet_lsMarkArr_one hY1,
        markSet_lsMarkArr_zero] at hout_ans
      exact hout_ans
    have hout_ne : out ≠ [] := by
      rcases hout_ans with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;>
        exact List.cons_ne_nil _ _
    clear hout_ans
    sep_apply (ls_list_block_le h out (Flow.flowSpace H.n) (by wr_omega))
    have hLpos : 0 < L.length := by
      have := h_2.length_le; have := List.length_pos_of_ne_nil hout_ne; wr_omega
    have hL0 : L[0]'hLpos = out.headD 0 := by
      obtain ⟨u, rfl⟩ := h_2
      cases out with
      | nil => exact absurd rfl hout_ne
      | cons a u' => rfl
    sep_step
    sep_step
    sep_step
    · have hhd : out.headD 0 = 1 := by rw [← hL0]; assumption
      sep_step
      sep_run
      · unfold lsTryCost; wr_omega
      · exact fun _ => ⟨out, h_2, hans, hhd⟩
    · have hhd : out.headD 0 ≠ 1 := by rw [← hL0]; assumption
      sep_step from (L, 0)
      sep_run
      · unfold lsTryCost; wr_omega
      · exact fun _ => ⟨rfl, by rw [h_1], fun hg => hhd (hg.2 out hans)⟩
    all_goals simp [length_lsMarkArr]
  · have hk0 : ¬ 0 < lsK I D b₁ b₂ := by wr_omega
    sep_run
    · unfold lsTryCost; wr_omega
    · exact fun _ => ⟨rfl, rfl, fun hg => hk0 hg.1⟩

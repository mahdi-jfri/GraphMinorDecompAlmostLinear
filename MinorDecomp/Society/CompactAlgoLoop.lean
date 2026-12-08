module

public import MinorDecomp.Folio.Contract
public import MinorDecomp.Society.CompactAlgoParts
public import MinorDecomp.Society.LinkedBagAlgo
public import MinorDecomp.Wram.Module
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.4 — Per-component replacement loop on the word RAM

This file implements and verifies the per-component machinery of **Lemma 8.4 (Replacing components
by bounded graphs)** (Section 8), used by `MinorDecomp/Society/CompactAlgo.lean`:

1. Block/free/tank arithmetic helpers (`incAssn_le_block`, `subGraphAssn_le_block`,
   `compOffAssn_le_block`, `adj_le_block`).
2. Explicit space and cost bounds (`trimSpace`, `trimCost`, `oneCompSpace`, and `oneCompCost`).
3. `trimAndEmit`: runs `Wram.incBuild`, `Wram.components`, `markPortReach`,
   `Wram.inducedSubgraph`, and `emitReplacement` on a bounded replacement `H₀` to discard private
   components with no terminal neighbour and emit `trimNoPortComps H₀ s` into the output buffer.
4. `compactOneComp`: handles one component `c < numC` off `R` (`emitSmallClique` when `|N c| ≤ 3`;
   `writeLocalIds` + `emitPieceGraph` + `buildProtectedX` + `RootedMinor` request (iii) +
   `trimAndEmit` when `4 ≤ |N c| < k`).
5. `compactLoop`: iterates `compactOneComp` over `c = 0, …, numC - 1`, threading the replacement
   family `H_rep`, vertex/edge counters, and bump-allocated heap block.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Common block, free, and tank helpers -/

theorem free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

theorem tank_split (a m n : ℕ) :
    Assn.tank a (m + n) = Assn.tank a m * Assn.tank (a + m) n := by
  simp only [Assn.tank, free_split, Nat.cast_add, Assn.credits_add]
  ac_rfl

theorem tank_le_free_gc (a n : ℕ) :
    Assn.tank a n ≤ Assn.free a n * Assn.gc := by
  rw [Assn.tank]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Nat.cast_nonneg n))

theorem SE.free_to_tank {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs₁ Hs₂ : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Hs₁ ++ Assn.tank a n :: Hs₂) s Q) :
    SE w p names l c (Hs₁ ++ Assn.free a n :: Hs₂) s Q := by
  unfold SE at h ⊢
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * (Hs₁ ++ Assn.free a n :: Hs₂).prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Hs₁ ++ Assn.tank a n :: Hs₂).prod) := by
    funext ρ
    simp only [List.prod_append, List.prod_cons, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

class PullFree (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) : Prop where
  perm : Hs.Perm (Assn.free a n :: Hs')

instance (a n : ℕ) (Hs : List Assn) : PullFree a n (Assn.free a n :: Hs) Hs where
  perm := List.Perm.refl _

instance (a n : ℕ) (x : Assn) (Hs Hs' : List Assn) [h : PullFree a n Hs Hs'] :
    PullFree a n (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

theorem SE.pull_free_to_tank {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : PullFree a n Hs Hs']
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

theorem free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block (by simp)

theorem pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

theorem block_merge_eq {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

theorem headerOut_le_block {a outPtr v : ℕ} {xs : List ℕ}
    (h1 : a + 2 ≤ outPtr) (h2 : outPtr + xs.length ≤ v) :
    (a ↦ outPtr) * (a + 1 ↦ xs.length) *
      Assn.block (a + 2) (outPtr - (a + 2)) *
      Assn.list outPtr xs *
      Assn.block (outPtr + xs.length) (v - (outPtr + xs.length)) ≤
      Assn.block a (v - a) := by
  have h12 : (a ↦ outPtr) * (a + 1 ↦ xs.length) ≤ Assn.block a 2 :=
    le_trans (Assn.mul_le_mul_of_le (pt_le_block a outPtr) (pt_le_block (a + 1) xs.length))
      (le_of_eq (block_merge_eq rfl))
  calc (a ↦ outPtr) * (a + 1 ↦ xs.length) *
        Assn.block (a + 2) (outPtr - (a + 2)) *
        Assn.list outPtr xs *
        Assn.block (outPtr + xs.length) (v - (outPtr + xs.length))
      ≤ Assn.block a 2 * Assn.block (a + 2) (outPtr - (a + 2)) *
        Assn.block outPtr xs.length *
        Assn.block (outPtr + xs.length) (v - (outPtr + xs.length)) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h12 le_rfl)
        (Assn.list_le_block rfl)) le_rfl
    _ = Assn.block a (v - a) := by
      rw [block_merge_eq rfl, block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
      exact congrArg (Assn.block a) (by wr_omega)

theorem adj_le_block {o b n : ℕ} {G : ℕ → List ℕ} {tot : ℕ}
    (hb : b = o + n + 1) (htot : start G n = tot) :
    Assn.adj o b n G ≤ Assn.block o (n + 1 + tot) := by
  rw [← adj_eq, hb]
  have h1 : Assn.list o (offsets n G) ≤ Assn.block o (n + 1) :=
    Assn.list_le_block (length_offsets n G)
  have h2 : Assn.list (o + n + 1) (targets n G) ≤ Assn.block (o + (n + 1)) tot := by
    rw [show o + (n + 1) = o + n + 1 by wr_omega]
    exact Assn.list_le_block (by rw [length_targets, htot])
  exact le_trans (Assn.mul_le_mul_of_le h1 h2) (le_of_eq (Assn.block_add o (n + 1) tot).symm)

theorem incAssn_le_block {h : ℕ} {G : Graph} (hG : G.IsValid) :
    Wram.incAssn h (h + G.n + 1) (h + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block h (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  rw [Wram.incAssn_eq]
  have h1 : Assn.adj h (h + G.n + 1) G.n (Wram.incNbrList G) ≤
      Assn.block h (G.n + 1 + (G.m + G.m)) :=
    adj_le_block rfl (Wram.start_incNbrList_eq hG)
  have h2 : Assn.list (h + G.n + 1 + (G.m + G.m)) (targets G.n (Wram.incEidList G)) ≤
      Assn.block (h + (G.n + 1 + (G.m + G.m))) (G.m + G.m) := by
    rw [show h + (G.n + 1 + (G.m + G.m)) = h + G.n + 1 + (G.m + G.m) by wr_omega]
    exact Assn.list_le_block (Wram.length_targets_incEidList hG)
  exact le_trans (Assn.mul_le_mul_of_le h1 h2)
    (le_of_eq (Assn.block_add h (G.n + 1 + (G.m + G.m)) (G.m + G.m)).symm)

theorem subGraphAssn_le_block {h n m : ℕ} {G' : Graph} {origV origE : List ℕ}
    (hm : G'.m ≤ m) (hn : origV.length ≤ n) (he : origE.length ≤ m) :
    Wram.subGraphAssn h n m G' origV origE ≤
      Assn.block h (1 + 1 + (m + m) + n + m + n) := by
  unfold Wram.subGraphAssn
  have h1 : Assn.list h G'.encode ≤ Assn.block h (1 + 1 + (G'.m + G'.m)) :=
    Assn.list_le_block (by rw [graph_encode_length]; wr_omega)
  have h2 : Assn.list (h + 1 + 1 + (m + m)) origV ≤
      Assn.block (h + 1 + 1 + (m + m)) origV.length := Assn.list_le_block rfl
  have h3 : Assn.list (h + 1 + 1 + (m + m) + n) origE ≤
      Assn.block (h + 1 + 1 + (m + m) + n) origE.length := Assn.list_le_block rfl
  have hA : Assn.list h G'.encode *
      Assn.block (h + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m)) ≤
      Assn.block h (1 + 1 + (m + m)) := by
    refine le_trans (Assn.mul_le_mul_of_le h1 le_rfl) ?_
    rw [block_merge_eq (by wr_omega)]
    exact le_of_eq (congrArg (Assn.block h) (by wr_omega))
  have hB : Assn.list (h + 1 + 1 + (m + m)) origV *
      Assn.block (h + 1 + 1 + (m + m) + origV.length) (n - origV.length) ≤
      Assn.block (h + 1 + 1 + (m + m)) n := by
    refine le_trans (Assn.mul_le_mul_of_le h2 le_rfl) ?_
    rw [block_merge_eq (by wr_omega)]
    exact le_of_eq (congrArg (Assn.block _) (by wr_omega))
  have hC : Assn.list (h + 1 + 1 + (m + m) + n) origE *
      Assn.block (h + 1 + 1 + (m + m) + n + origE.length) (m - origE.length) ≤
      Assn.block (h + 1 + 1 + (m + m) + n) m := by
    refine le_trans (Assn.mul_le_mul_of_le h3 le_rfl) ?_
    rw [block_merge_eq (by wr_omega)]
    exact le_of_eq (congrArg (Assn.block _) (by wr_omega))
  have hAB : Assn.block h (1 + 1 + (m + m)) * Assn.block (h + 1 + 1 + (m + m)) n =
      Assn.block h (1 + 1 + (m + m) + n) := block_merge_eq (by wr_omega)
  have hABC : Assn.block h (1 + 1 + (m + m) + n) * Assn.block (h + 1 + 1 + (m + m) + n) m =
      Assn.block h (1 + 1 + (m + m) + n + m) := block_merge_eq (by wr_omega)
  have hABCD : Assn.block h (1 + 1 + (m + m) + n + m) *
      Assn.block (h + 1 + 1 + (m + m) + n + m) n =
      Assn.block h (1 + 1 + (m + m) + n + m + n) := block_merge_eq (by wr_omega)
  calc Assn.list h G'.encode *
        Assn.block (h + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m)) *
        Assn.list (h + 1 + 1 + (m + m)) origV *
        Assn.block (h + 1 + 1 + (m + m) + origV.length) (n - origV.length) *
        Assn.list (h + 1 + 1 + (m + m) + n) origE *
        Assn.block (h + 1 + 1 + (m + m) + n + origE.length) (m - origE.length) *
        Assn.block (h + 1 + 1 + (m + m) + n + m) n
      = (Assn.list h G'.encode * Assn.block (h + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m))) *
        (Assn.list (h + 1 + 1 + (m + m)) origV *
          Assn.block (h + 1 + 1 + (m + m) + origV.length) (n - origV.length)) *
        (Assn.list (h + 1 + 1 + (m + m) + n) origE *
          Assn.block (h + 1 + 1 + (m + m) + n + origE.length) (m - origE.length)) *
        Assn.block (h + 1 + 1 + (m + m) + n + m) n := by ac_rfl
    _ ≤ Assn.block h (1 + 1 + (m + m)) *
        Assn.block (h + 1 + 1 + (m + m)) n *
        Assn.block (h + 1 + 1 + (m + m) + n) m *
        Assn.block (h + 1 + 1 + (m + m) + n + m) n :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hA hB) hC) le_rfl
    _ = Assn.block h (1 + 1 + (m + m) + n + m + n) := by rw [hAB, hABC, hABCD]

theorem compOffParts_le_block {h numC : ℕ} {G : Graph} {L : List ℕ} {N : ℕ → List ℕ}
    (hL : L.length = G.n) (hnumC : numC ≤ G.n) (hstart : start N numC ≤ G.m + G.m) :
    Assn.list h L *
    Assn.adj (h + G.n) (h + G.n + G.n + 1) numC N *
    Assn.block (h + G.n + (numC + 1)) (G.n - numC) *
    Assn.block (h + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) ≤
      Assn.block h (G.n + (G.n + 1) + (G.m + G.m)) := by
  rw [← adj_eq]
  have h1 : Assn.list h L ≤ Assn.block h G.n := Assn.list_le_block hL
  have h2 : Assn.list (h + G.n) (offsets numC N) ≤ Assn.block (h + G.n) (numC + 1) :=
    Assn.list_le_block (length_offsets numC N)
  have h3 : Assn.list (h + G.n + G.n + 1) (targets numC N) ≤
      Assn.block (h + G.n + G.n + 1) (start N numC) :=
    Assn.list_le_block (length_targets numC N)
  have hA : Assn.list (h + G.n) (offsets numC N) *
      Assn.block (h + G.n + (numC + 1)) (G.n - numC) ≤
      Assn.block (h + G.n) (G.n + 1) := by
    refine le_trans (Assn.mul_le_mul_of_le h2 le_rfl) ?_
    rw [block_merge_eq (by wr_omega)]
    exact le_of_eq (congrArg (Assn.block _) (by wr_omega))
  have hB : Assn.list (h + G.n + G.n + 1) (targets numC N) *
      Assn.block (h + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC) ≤
      Assn.block (h + G.n + G.n + 1) (G.m + G.m) := by
    refine le_trans (Assn.mul_le_mul_of_le h3 le_rfl) ?_
    rw [block_merge_eq (by wr_omega)]
    exact le_of_eq (congrArg (Assn.block _) (by wr_omega))
  have hM1 : Assn.block h G.n * Assn.block (h + G.n) (G.n + 1) =
      Assn.block h (G.n + (G.n + 1)) := block_merge_eq (by wr_omega)
  have hM2 : Assn.block h (G.n + (G.n + 1)) * Assn.block (h + G.n + G.n + 1) (G.m + G.m) =
      Assn.block h (G.n + (G.n + 1) + (G.m + G.m)) := block_merge_eq (by wr_omega)
  calc Assn.list h L *
        (Assn.list (h + G.n) (offsets numC N) * Assn.list (h + G.n + G.n + 1) (targets numC N)) *
        Assn.block (h + G.n + (numC + 1)) (G.n - numC) *
        Assn.block (h + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC)
      = Assn.list h L *
        (Assn.list (h + G.n) (offsets numC N) * Assn.block (h + G.n + (numC + 1)) (G.n - numC)) *
        (Assn.list (h + G.n + G.n + 1) (targets numC N) *
          Assn.block (h + G.n + G.n + 1 + start N numC) (G.m + G.m - start N numC)) := by ac_rfl
    _ ≤ Assn.block h G.n * Assn.block (h + G.n) (G.n + 1) *
        Assn.block (h + G.n + G.n + 1) (G.m + G.m) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 hA) hB
    _ = Assn.block h (G.n + (G.n + 1) + (G.m + G.m)) := by rw [hM1, hM2]

/-! ## Explicit space, cost, and word-size bounds -/

/-- Space allocated from `hp` by `trimAndEmit` on a simple graph `H₀` of order `≤ M`. -/
def trimSpace (M : ℕ) : ℕ := 8 * M * M + 8 * M + 10

/-- Step credit budget of `trimAndEmit` (including `Assn.tank` credits) on order `≤ M`. -/
def trimCost (M : ℕ) : ℕ := 550 * M * M + 450 * M + 650

/-- Space allocated by `compactOneComp` on component `c` with piece size `sz = s + cv + ce`,
terminal bound `k`, replacement order bound `M`, and `RootedMinor` budget `T_rm sz`. -/
def oneCompSpace (T_rm : ℕ → ℕ) (M k sz : ℕ) : ℕ :=
  (2 + 2 * sz) + 3 * k + T_rm sz + trimSpace M

/-- Step credit budget of `compactOneComp` on piece size `sz`, terminal bound `k`, order bound `M`.
-/
def oneCompCost (T_rm : ℕ → ℕ) (M k sz : ℕ) : ℕ :=
  T_rm sz + 350 * sz + 130 * k * k + 250 * k + trimCost M + 450

private lemma oneCompCost_large_le {T_rm : ℕ → ℕ} {M k s cv ce : ℕ} (hsk : s < k) :
    (45 * (s + cv) + 185 * ce + 40 * s * s + 125 * s + 260) +
      T_rm (s + cv + ce) + trimCost M + 100 ≤ oneCompCost T_rm M k (s + cv + ce) - 50 := by
  have hss : s * s ≤ k * k := Nat.mul_le_mul (le_of_lt hsk) (le_of_lt hsk)
  apply Nat.le_sub_of_add_le
  unfold oneCompCost; wr_nlinarith

/-- Worst-case `RootedMinor` graph-request budget across all arities `a < 2 * k`. -/
def rmMaxBudget (T_rm : ℕ × ℕ → ℕ → ℕ) (k N : ℕ) : ℕ :=
  (Finset.range (2 * k)).sup fun a => T_rm (a, 0) N

theorem le_rmMaxBudget {T_rm : ℕ × ℕ → ℕ → ℕ} {a k N : ℕ} (ha : a < 2 * k) :
    T_rm (a, 0) N ≤ rmMaxBudget T_rm k N :=
  Finset.le_sup (f := fun i => T_rm (i, 0) N) (Finset.mem_range.mpr ha)

private lemma computable_range_sup2 {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    Computable₂ (fun r j : ℕ => (Finset.range r).sup fun a => f a j) := by
  have hrec : Computable (fun p : ℕ × ℕ => (Finset.range p.1).sup fun a => f a p.2) := by
    have hstep : Computable₂ (fun (p : ℕ × ℕ) (acc : ℕ) => max acc (f p.1 p.2)) :=
      Primrec.nat_max.to_comp.comp Computable.snd (hf.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst))
    have hnat := Computable.nat_rec (f := fun p : ℕ × ℕ => p.1) (g := fun _ : ℕ × ℕ => 0)
      (h := fun (p : ℕ × ℕ) (q : ℕ × ℕ) => max q.2 (f q.1 p.2))
      Computable.fst (Computable.const 0)
      (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst)))
    have heq : (fun p : ℕ × ℕ => (Finset.range p.1).sup fun a => f a p.2) =
        fun p : ℕ × ℕ => Nat.rec 0 (fun r acc => max acc (f r p.2)) p.1 := by
      funext ⟨r, j⟩
      induction r with
      | zero => simp
      | succ n ih =>
        simp only [Finset.range_add_one, Finset.sup_insert] at ih ⊢
        rw [ih, max_comm]
    rw [heq]; exact hnat
  exact hrec

theorem rmMaxBudget_almostLinear {T_rm : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T_rm) :
    AlmostLinear (rmMaxBudget T_rm) := by
  obtain ⟨C, hC, hb⟩ := hT
  have hC0 : Computable₂ (fun a j : ℕ => C (a, 0) j) :=
    hC.comp (Computable.pair Computable.fst (Computable.const 0)) Computable.snd
  have hsup : Computable₂ (fun r j : ℕ => (Finset.range r).sup fun a => C (a, 0) j) :=
    computable_range_sup2 hC0
  have h2k : Computable (fun k : ℕ => 2 * k) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id
  refine ⟨fun k j => (Finset.range (2 * k)).sup fun a => C (a, 0) j,
    hsup.comp (h2k.comp Computable.fst) Computable.snd, fun k N j => ?_⟩
  have hle : ∀ a ∈ Finset.range (2 * k),
      (T_rm (a, 0) N : ℝ) ≤
        (((Finset.range (2 * k)).sup fun i => C (i, 0) j : ℕ) : ℝ) *
          ((N : ℝ) + 2) ^ (1 + 1 / ((j : ℝ) + 1)) := by
    intro a ha
    have hCa : C (a, 0) j ≤ (Finset.range (2 * k)).sup fun i => C (i, 0) j :=
      Finset.le_sup (f := fun i => C (i, 0) j) ha
    exact le_trans (hb (a, 0) N j)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCa) (by positivity))
  by_cases hk0 : 2 * k = 0
  · simp [rmMaxBudget, hk0]
  · have hne : (Finset.range (2 * k)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (by wr_omega)⟩
    obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range (2 * k)) hne
      (fun i => T_rm (i, 0) N)
    unfold rmMaxBudget
    rw [hmax]
    exact hle a ha

/-- Total space/time budget of calling `RootedMinor`'s order-bound evaluator on `a = 0, …, 2 * k - 1`. -/
def sumBoundCost (T_m : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((List.range (2 * k)).map T_m).sum

theorem computable_sumBoundCost {T_m : ℕ → ℕ} (hTm : Computable T_m) :
    Computable (sumBoundCost T_m) := by
  have hsum : Computable (fun r : ℕ => ((List.range r).map T_m).sum) := by
    have hnat := Computable.nat_rec (f := fun r : ℕ => r) (g := fun _ : ℕ => 0)
      (h := fun (_ : ℕ) (q : ℕ × ℕ) => q.2 + T_m q.1)
      Computable.id (Computable.const 0)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hTm.comp (Computable.fst.comp Computable.snd)))
    have heq : (fun r : ℕ => ((List.range r).map T_m).sum) =
        fun r : ℕ => Nat.rec 0 (fun a acc => acc + T_m a) r := by
      funext r
      induction r with
      | zero => simp
      | succ n ih =>
        simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        rw [ih]
    rw [heq]; exact hnat
  exact hsum.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)

/-! ## Good-replacement predicate for a single component `c < numC` -/

/-- `GoodCompRep m G L N numC k c H` asserts that `H` satisfies all mathematical properties
required of component `c`'s replacement in `compactGraph_witness`. -/
def GoodCompRep (m : ℕ → ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ) (numC k c : ℕ) (H : Graph) : Prop :=
  H.IsSimple ∧
  (N c).length ≤ H.n ∧
  H.n ≤ compactOrderBound m k ∧
  terminalFolio H (Finset.range (N c).length) =
    terminalFolio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) ∧
  (IsPortClique H (N c).length ∨ HasFullPrivateComp H (N c).length)

/-! ## Step A: `trimAndEmit` -/

/-- Trim private components of `H₀` with no terminal neighbour (`trimNoPortComps H₀ s`), emit the
mapped edges of `H` into `outE`, and update `(curN, curM, hp)` in `stPtr`. -/
wram_def trimAndEmit (incP compP markP indP emitRepP : ℕ)
    (h0Ptr, s, nlist, no0, embR, outE, stPtr) {
  curN := mem[stPtr]
  curM := mem[stPtr + 1]
  hp := mem[stPtr + 2]
  n0 := mem[h0Ptr]
  h1 := incP(h0Ptr, hp)
  nc := compP(hp, hp + n0 + 1, n0, h1)
  h2 := h1 + n0 + n0
  d := markP(h1, n0, s, h2, h2 + n0)
  h3 := h2 + n0 + n0
  h4 := indP(h0Ptr, h2 + n0, h3)
  newM := emitRepP(h3, s, nlist, no0, embR, outE, curN, curM)
  nh := mem[h3]
  mem[stPtr] := curN + (nh - s)
  mem[stPtr + 1] := newM
  mem[stPtr + 2] := h4
  return 0
}

def trimAndEmitSpec (w M : ℕ) :
    Spec (Graph × ℕ × (ℕ → List ℕ) × List ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (H₀, numC, N, embRList, c, es, cap, curN, hp, r) args =>
    ⨆ (h0Ptr : ℕ) (nlist : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ),
    let s := (N c).length
    ⌜args = [h0Ptr, s, nlist, start N c, embR, outE, stPtr] ∧
      H₀.IsSimple ∧ s ≤ H₀.n ∧ H₀.n ≤ M ∧ c < numC ∧
      (∀ x ∈ N c, x < embRList.length) ∧
      es.length + H₀.m ≤ cap ∧
      curN + H₀.n < 2 ^ w ∧ h0Ptr + 2 < 2 ^ w ∧
      hp + trimSpace M + r < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list h0Ptr H₀.encode *
    Assn.list nlist (targets numC N) * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells es)) *
    (stPtr ↦ curN) * (stPtr + 1 ↦ es.length) * (stPtr + 2 ↦ hp) *
    Assn.free hp (trimSpace M + r) * $ (trimCost M : ℤ)
  post := fun (H₀, numC, N, embRList, c, es, cap, curN, hp, r) args v =>
    ⨆ (h0Ptr : ℕ) (nlist : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ) (h4 : ℕ),
    let s := (N c).length
    let H := trimNoPortComps H₀ s
    let mapped := mapRepEdges N (fun x => embRList.getD x 0) c curN H
    ⌜args = [h0Ptr, s, nlist, start N c, embR, outE, stPtr] ∧ v = 0 ∧
      hp ≤ h4 ∧ h4 ≤ hp + trimSpace M⌝ *
    Assn.list h0Ptr H₀.encode *
    Assn.list nlist (targets numC N) * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells (es ++ mapped))) *
    (stPtr ↦ curN + (H.n - s)) * (stPtr + 1 ↦ (es ++ mapped).length) * (stPtr + 2 ↦ h4) *
    Assn.block hp (h4 - hp) * Assn.free h4 r

theorem trimAndEmit_meets {w M : ℕ} {p : Program} {f incP compP markP indP emitRepP : ℕ}
    (hp_proc : p.procs[f]? = some (trimAndEmit incP compP markP indP emitRepP))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hcomp : Meets w p compP ((Wram.componentsSpec w).withCost fun x _ => Wram.componentsCost x.1.n x.1.m))
    (hmark : Meets w p markP ((markPortReachSpec w).withCost fun x _ => 45 * x.2 + 55 * x.1.length + 50))
    (hind : Meets w p indP ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m))
    (hemit : Meets w p emitRepP ((emitReplacementSpec w).withCost fun x _ => 110 * x.1.m + 30)) :
    Meets w p f (trimAndEmitSpec w M) := by
  sep_enter ⟨H₀, numC, N, embRList, c, es, cap, curN, hp, r⟩ with
    hSimp hsH0 hH0M hc hNlt hcap hfitN hh0Fit hhpFit hw2
  wr_set s := (N c).length
  have hH0v : H₀.IsValid := hSimp.1
  have hH0m_le : H₀.m ≤ M * M :=
    le_trans (isSimple_m_le_sq hSimp) (Nat.mul_le_mul hH0M hH0M)
  let u1 := H₀.n + 1 + (H₀.m + H₀.m) + (H₀.m + H₀.m)
  let u2 := H₀.n + H₀.n
  let u3 := H₀.n + H₀.n
  let u4 := 1 + 1 + (H₀.m + H₀.m) + H₀.n + H₀.m + H₀.n
  have hu_le : u1 + u2 + u3 + u4 ≤ trimSpace M := by
    simp only [u1, u2, u3, u4, trimSpace]; wr_nlinarith
  -- Split `Assn.free hp (trimSpace M + r)` into `Assn.tank hp (trimSpace M)` + `Assn.free ... r`,
  -- then split the tank into `u1, u2, u3, u4` + leftover.
  sep_apply free_split hp (trimSpace M) r
  apply SE.free_to_tank (Hs₁ := [Assn.list h0Ptr H₀.encode, Assn.list nlist (targets numC N),
    Assn.list embR embRList, Assn.list outE (Wram.padList (cap + cap) (edgeCells es)),
    stPtr ↦ curN, stPtr + 1 ↦ es.length, stPtr + 2 ↦ hp])
  have hsplit_tank : trimSpace M = u1 + (u2 + (u3 + (u4 + (trimSpace M - (u1 + u2 + u3 + u4))))) := by
    wr_omega
  sep_apply (congrArg (Assn.tank hp) hsplit_tank)
  sep_apply tank_split hp u1 (u2 + (u3 + (u4 + (trimSpace M - (u1 + u2 + u3 + u4)))))
  sep_apply tank_split (hp + u1) u2 (u3 + (u4 + (trimSpace M - (u1 + u2 + u3 + u4))))
  sep_apply tank_split (hp + u1 + u2) u3 (u4 + (trimSpace M - (u1 + u2 + u3 + u4)))
  sep_apply tank_split (hp + u1 + u2 + u3) u4 (trimSpace M - (u1 + u2 + u3 + u4))
  sep_apply (show Assn.tank hp u1 = Assn.tank hp (u1 + 0) by simp)
  sep_apply (show Assn.tank (hp + u1) u2 = Assn.tank (hp + u1) (u2 + 0) by simp)
  sep_apply tank_le_free_gc (hp + u1 + u2) u3
  sep_apply (show Assn.tank (hp + u1 + u2 + u3) u4 = Assn.tank (hp + u1 + u2 + u3) (u4 + 0) by simp)
  sep_apply tank_le_free_gc (hp + u1 + u2 + u3 + u4) (trimSpace M - (u1 + u2 + u3 + u4))
  have hmerge_r : Assn.free (hp + u1 + u2 + u3 + u4) (trimSpace M - (u1 + u2 + u3 + u4)) *
      Assn.free (hp + trimSpace M) r =
      Assn.free (hp + u1 + u2 + u3 + u4) r *
      Assn.free (hp + u1 + u2 + u3 + u4 + r) (trimSpace M - (u1 + u2 + u3 + u4)) := by
    have h1 : hp + u1 + u2 + u3 + u4 + (trimSpace M - (u1 + u2 + u3 + u4)) = hp + trimSpace M := by wr_omega
    rw [← h1, ← free_split, Nat.add_comm (trimSpace M - (u1 + u2 + u3 + u4)) r, free_split]
  sep_apply hmerge_r
  have hcost_ge : trimSpace M + (Wram.incBuildCost H₀.n H₀.m + Wram.componentsCost H₀.n H₀.m +
      (45 * s + 55 * H₀.n + 50) + Wram.inducedSubgraphCost H₀.n H₀.m + (110 * H₀.m + 30) + 200) ≤
      trimCost M := by
    simp only [trimSpace, Wram.incBuildCost, Wram.componentsCost, Wram.inducedSubgraphCost, trimCost]
    wr_nlinarith
  sep_step -- curN
  sep_step -- curM
  sep_step -- hp
  sep_apply Wram.list_encode_eq h0Ptr H₀
  sep_step -- n0 := mem[h0Ptr]
  sep_apply (Wram.list_encode_eq h0Ptr H₀).symm
  -- Call `incBuild` (`r = 0`). Keep `h1, h2, h3, h4` opaque to keep `whnf` instant.
  sep_step from (H₀, 0) -- h1 := incP(h0Ptr, hp)
  have hh1_eq : h1 = hp + u1 := by simp only [u1]; wr_omega
  sep_apply Wram.incAssn_eq hp (hp + H₀.n + 1) (hp + H₀.n + 1 + (H₀.m + H₀.m)) H₀
  sep_apply (congrArg (fun a => Assn.tank a (u2 + 0)) hh1_eq.symm)
  -- Call `components` (unpacking `compLabelsAssn` directly).
  unfold Wram.componentsSpec Wram.compLabelsAssn at hcomp
  sep_step from (H₀, 0) with hLH -- nc := compP(hp, hp + n0 + 1, n0, h1)
  have hnc_le : nc ≤ H₀.n := by
    have hsub : Finset.range nc ⊆ (Finset.range H₀.n).image (fun u => L.getD u 0) := by
      intro k hk
      obtain ⟨u, hu, hLu⟩ := hLH.2.2.2.1 k (Finset.mem_range.mp hk)
      exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, hLu⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact le_trans hcard (le_trans Finset.card_image_le (by simp))
  have hLH_len : L.length = H₀.n := hLH.1
  have hLH_lt : ∀ u < L.length, L.getD u 0 < L.length := fun u hu => by
    rw [hLH_len] at hu ⊢
    exact lt_of_lt_of_le (hLH.2.1 u hu) hnc_le
  sep_step -- h2 := h1 + n0 + n0
  have hh2_eq : h2 = hp + u1 + u2 := by simp only [u1, u2]; wr_omega
  -- Split `Assn.free (hp + u1 + u2) u3` into `H₀.n + H₀.n` at address `h2`.
  sep_apply free_split (hp + u1 + u2) H₀.n H₀.n
  sep_apply (show Assn.free (hp + u1 + u2) H₀.n = Assn.list h2 (List.replicate L.length 0) by
    rw [← hh2_eq, hLH_len]; rfl)
  sep_apply (show Assn.free (hp + u1 + u2 + H₀.n) H₀.n = Assn.list (h2 + H₀.n) (List.replicate L.length 0) by
    rw [← hh2_eq, hLH_len]; rfl)
  sep_step from (L, s) -- d := markP(h1, n0, s, h2, h2 + n0)
  sep_step -- h3 := h2 + n0 + n0
  have hh3_eq : h3 = hp + u1 + u2 + u3 := by simp only [u1, u2, u3]; wr_omega
  -- Call `inducedSubgraph`.
  have hmarks_len : (portReachMarks L H₀.n s).length = H₀.n := by
    simp [portReachMarks]
  sep_apply (congrArg (fun a => Assn.tank a (u4 + 0)) hh3_eq.symm)
  sep_step from (H₀, portReachMarks L H₀.n s, 0) -- h4 := indP(h0Ptr, h2 + n0, h3)
  have hh4_eq : h4 = hp + u1 + u2 + u3 + u4 := by simp only [u1, u2, u3, u4]; wr_omega
  -- Identify `Wram.inducedGraph H₀ (portReachMarks L H₀.n s) = trimNoPortComps H₀ s`.
  have hHeq : Wram.inducedGraph H₀ (portReachMarks L H₀.n s) = trimNoPortComps H₀ s :=
    inducedGraph_portReachMarks_eq_trim hH0v hLH hsH0
  generalize hH_def : trimNoPortComps H₀ s = H at hHeq ⊢
  generalize horigV_def : Wram.inducedOrigV H₀ (portReachMarks L H₀.n s) = origV
  generalize horigE_def : Wram.inducedOrigE H₀ (portReachMarks L H₀.n s) = origE
  have hH_valid : H.IsValid := hHeq ▸ Wram.inducedGraph_isValid hH0v _
  have hH_n_ge : s ≤ H.n := hH_def ▸ (trimNoPortComps_n_bounds hsH0).1
  have hH_n_le : H.n ≤ H₀.n := hH_def ▸ (trimNoPortComps_n_bounds hsH0).2
  have hH_m_le : H.m ≤ H₀.m := by
    rw [← hHeq, Wram.inducedGraph, Wram.subGraph_m]; exact Wram.subOrigE_length_le H₀ _
  have horigV_le : origV.length ≤ H₀.n := horigV_def ▸ Wram.subOrigV_length_le H₀.n _
  have horigE_le : origE.length ≤ H₀.m := horigE_def ▸ Wram.subOrigE_length_le H₀ _
  sep_apply (congrArg (fun G => Wram.subGraphAssn h3 H₀.n H₀.m G origV origE) hHeq)
  unfold Wram.subGraphAssn
  -- Call `emitReplacement`.
  sep_step from (H, numC, N, embRList, c, es, cap, curN) -- newM := emitRepP(...)
  subst hnewM
  -- Read `nh := mem[h3]`.
  sep_apply Wram.list_encode_eq h3 H
  sep_step -- nh := mem[h3]
  sep_apply (Wram.list_encode_eq h3 H).symm
  -- Update `stPtr, stPtr + 1, stPtr + 2`.
  sep_step -- mem[stPtr] := curN + (nh - s)
  sep_step -- mem[stPtr + 1] := newM
  sep_step -- mem[stPtr + 2] := h4
  -- Collapse all scratch memory `[hp, h4)` into `Assn.block hp (h4 - hp)` before `return 0`.
  sep_apply (Wram.incAssn_eq hp (hp + H₀.n + 1) (hp + H₀.n + 1 + (H₀.m + H₀.m)) H₀).symm
  sep_apply incAssn_le_block hH0v
  have hblk2 : Assn.list h1 L * Assn.block (h1 + H₀.n) H₀.n ≤ Assn.block (hp + u1) u2 := by
    rw [hh1_eq]
    refine le_trans (Assn.mul_le_mul_of_le (Assn.list_le_block hLH_len) le_rfl) ?_
    exact le_of_eq (block_merge_eq (by wr_omega))
  have hblk3 : Assn.list h2 (portReachCompHit L H₀.n s) *
      Assn.list (h2 + H₀.n) (portReachMarks L H₀.n s) ≤ Assn.block (hp + u1 + u2) u3 := by
    rw [hh2_eq]
    have ha : (portReachCompHit L H₀.n s).length = H₀.n := by simp [portReachCompHit]
    refine le_trans (Assn.mul_le_mul_of_le (Assn.list_le_block ha) (Assn.list_le_block hmarks_len)) ?_
    exact le_of_eq (block_merge_eq (by wr_omega))
  have hblk4 :
      Assn.list h3 H.encode *
      Assn.block (h3 + 1 + 1 + (H.m + H.m)) (H₀.m + H₀.m - (H.m + H.m)) *
      Assn.list (h3 + 1 + 1 + (H₀.m + H₀.m)) origV *
      Assn.block (h3 + 1 + 1 + (H₀.m + H₀.m) + origV.length) (H₀.n - origV.length) *
      Assn.list (h3 + 1 + 1 + (H₀.m + H₀.m) + H₀.n) origE *
      Assn.block (h3 + 1 + 1 + (H₀.m + H₀.m) + H₀.n + origE.length) (H₀.m - origE.length) *
      Assn.block (h3 + 1 + 1 + (H₀.m + H₀.m) + H₀.n + H₀.m) H₀.n ≤
      Assn.block (hp + u1 + u2 + u3) u4 := by
    rw [hh3_eq]
    exact subGraphAssn_le_block hH_m_le horigV_le horigE_le
  sep_apply hblk2
  sep_apply hblk3
  sep_apply hblk4
  have hmerge : Assn.block hp u1 * Assn.block (hp + u1) u2 *
      Assn.block (hp + u1 + u2) u3 * Assn.block (hp + u1 + u2 + u3) u4 =
      Assn.block hp (h4 - hp) := by
    rw [block_merge_eq rfl, block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
    exact congrArg (Assn.block hp) (by wr_omega)
  sep_apply hmerge
  sep_apply (congrArg (fun a => Assn.free a r) hh4_eq.symm)
  sep_step -- return 0
  dsimp only [s] at hH_def
  all_goals (try rw [hH_def]; try simp only [Assn.free]; try sep_entail)

/-! ## Step B: `buildPieceAndX`, `compactLargeComp`, and `compactOneComp` -/

/-- Build the encoded piece graph `P_c` at `hp` and its protected terminal list `X_c` at
`hp + (2 + 2 * P_c.m)`, returning `|X_c|`. -/
wram_def buildPieceAndX (writeLidP emitPcP buildXP : ℕ)
    (e, nlist, voff, vlist, eoff, elist, lid, c, no0, s, hp) {
  vo0 := mem[voff + c]
  cv := mem[voff + c + 1] - vo0
  eo0 := mem[eoff + c]
  ce := mem[eoff + c + 1] - eo0
  d1 := writeLidP(nlist, no0, s, vlist, vo0, cv, lid)
  d2 := emitPcP(e, elist, eo0, ce, lid, s + cv, hp)
  xPtr := hp + 2 + ce + ce
  protPtr := xPtr + s + s
  xLen := buildXP(hp, s, xPtr, protPtr)
  return xLen
}

def buildPieceAndXSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (G, R, numC, L, N, lid, c, hp) args =>
    ⨆ (e : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ) (lidPtr : ℕ),
    let P := bucketPieceGraph G L N numC c
    let s := (N c).length
    ⌜args = [e, nlist, voff, vlist, eoff, elist, lidPtr, c, start N c, s, hp] ∧
      G.IsValid ∧ Wram.IsCompOff G (R : Set ℕ) numC L N ∧
      c < numC ∧ lid.length = G.n ∧ G.n < 2 ^ w ∧
      s + s < 2 ^ w ∧ hp + (2 + (P.m + P.m) + (s + s) + s) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list nlist (targets numC N) *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid *
    Assn.free hp (2 + (P.m + P.m) + (s + s) + s) *
    $ ((45 * P.n + 185 * P.m + 40 * s * s + 125 * s + 260 : ℕ) : ℤ)
  post := fun (G, _R, numC, L, N, _lid, c, hp) args v =>
    ⨆ (e : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ) (lidPtr : ℕ)
      (lid' : List ℕ),
    let P := bucketPieceGraph G L N numC c
    let s := (N c).length
    let X := protectedX s P
    let xPtr := hp + (2 + (P.m + P.m))
    ⌜args = [e, nlist, voff, vlist, eoff, elist, lidPtr, c, start N c, s, hp] ∧
      v = X.length ∧ lid'.length = G.n⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list nlist (targets numC N) *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid' *
    Assn.list hp P.encode *
    Assn.list xPtr X *
    Assn.block (xPtr + X.length) (s + s - X.length + s)

/-- Large-terminal branch (`4 ≤ s < k`) of `compactOneComp`: build `P_c` and `X_c`, invoke
`RootedMinor` request (iii), trim private components with no terminal neighbour, and emit the
replacement into `outE`. -/
wram_def compactLargeComp (buildPcXP rmP trimP : ℕ)
    (e, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr, c, no0, s) {
  hp := mem[stPtr + 2]
  xLen := buildPcXP(e, nlist, voff, vlist, eoff, elist, lid, c, no0, s, hp)
  ce := mem[hp + 1]
  xPtr := hp + 2 + ce + ce
  hpRm := xPtr + s + s + s
  hpAfterRm := rmP(hp, xPtr, xLen, hpRm)
  h0Ptr := mem[hpRm]
  mem[stPtr + 2] := hpAfterRm
  d3 := trimP(h0Ptr, s, nlist, no0, embR, outE, stPtr)
  return 0
}

def compactLargeCompSpec (w k : ℕ) (m : ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Finset ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ ×
      List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, R, numC, L, N, lid, embRList, c, es, cap, curN, hp, r) args =>
    ⨆ (e : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ)
      (lidPtr : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ),
    let M := compactOrderBound m k
    let P := bucketPieceGraph G L N numC c
    let T_max := rmMaxBudget T_rm k
    ⌜args = [e, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, c, start N c, (N c).length] ∧
      G.IsValid ∧ Wram.IsCompOff G (R : Set ℕ) numC L N ∧
      4 ≤ k ∧ c < numC ∧ 4 ≤ (N c).length ∧ (N c).length < k ∧
      lid.length = G.n ∧ (∀ x ∈ N c, x < embRList.length) ∧
      es.length + M * M ≤ cap ∧ cap < 2 ^ w ∧
      curN + M < 2 ^ w ∧ G.n < 2 ^ w ∧ 2 * k < 2 ^ w ∧
      hp + oneCompSpace T_max M k P.size + r < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list nlist (targets numC N) *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells es)) *
    (stPtr ↦ curN) * (stPtr + 1 ↦ es.length) * (stPtr + 2 ↦ hp) *
    Assn.free hp (oneCompSpace T_max M k P.size + r) *
    $ ((oneCompCost T_max M k P.size - 50 : ℕ) : ℤ)
  post := fun (G, _R, numC, L, N, _lid, embRList, c, es, cap, curN, hp, r) args v =>
    ⨆ (e : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ)
      (lidPtr : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ)
      (H : Graph) (lid' : List ℕ) (hpEnd : ℕ),
    let M := compactOrderBound m k
    let P := bucketPieceGraph G L N numC c
    let T_max := rmMaxBudget T_rm k
    let mapped := mapRepEdges N (fun x => embRList.getD x 0) c curN H
    ⌜args = [e, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, c, start N c, (N c).length] ∧
      v = 0 ∧ lid'.length = G.n ∧
      GoodCompRep m G L N numC k c H ∧
      hp ≤ hpEnd ∧ hpEnd ≤ hp + oneCompSpace T_max M k P.size⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.list nlist (targets numC N) *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid' * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells (es ++ mapped))) *
    (stPtr ↦ curN + (H.n - (N c).length)) * (stPtr + 1 ↦ (es ++ mapped).length) * (stPtr + 2 ↦ hpEnd) *
    Assn.block hp (hpEnd - hp) * Assn.free hpEnd r

/-- Process one component `c < numC` off `R`: if `|N c| ≤ 3` emit the terminal clique directly;
otherwise invoke `compactLargeComp`. -/
wram_def compactOneComp (largeP smallClqP : ℕ)
    (e, noff, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr, c) {
  no0 := mem[noff + c]
  s := mem[noff + c + 1] - no0
  if s < 4 {
    curM := mem[stPtr + 1]
    newM := smallClqP(nlist, no0, s, embR, outE, curM)
    mem[stPtr + 1] := newM
    return 0
  } else {
    d := largeP(e, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr, c, no0, s)
    return 0
  }
}

def compactOneCompSpec (w k : ℕ) (m : ℕ → ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Finset ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ ×
      List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, R, numC, L, N, lid, embRList, c, es, cap, curN, hp, r) args =>
    ⨆ (e : ℕ) (noff : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ)
      (lidPtr : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ),
    let M := compactOrderBound m k
    let P := bucketPieceGraph G L N numC c
    let T_max := rmMaxBudget T_rm k
    ⌜args = [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, c] ∧
      G.IsValid ∧ Wram.IsCompOff G (R : Set ℕ) numC L N ∧
      4 ≤ k ∧ c < numC ∧ (N c).length < k ∧
      lid.length = G.n ∧ (∀ x ∈ N c, x < embRList.length) ∧
      es.length + M * M ≤ cap ∧ cap < 2 ^ w ∧
      curN + M < 2 ^ w ∧ G.n < 2 ^ w ∧ 2 * k < 2 ^ w ∧
      hp + oneCompSpace T_max M k P.size + r < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.adj noff nlist numC N *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells es)) *
    (stPtr ↦ curN) * (stPtr + 1 ↦ es.length) * (stPtr + 2 ↦ hp) *
    Assn.free hp (oneCompSpace T_max M k P.size + r) *
    $ (oneCompCost T_max M k P.size : ℤ)
  post := fun (G, _R, numC, L, N, _lid, embRList, c, es, cap, curN, hp, r) args v =>
    ⨆ (e : ℕ) (noff : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ)
      (lidPtr : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ)
      (H : Graph) (lid' : List ℕ) (hpEnd : ℕ),
    let M := compactOrderBound m k
    let P := bucketPieceGraph G L N numC c
    let T_max := rmMaxBudget T_rm k
    let mapped := mapRepEdges N (fun x => embRList.getD x 0) c curN H
    ⌜args = [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, c] ∧ v = 0 ∧
      lid'.length = G.n ∧
      GoodCompRep m G L N numC k c H ∧
      hp ≤ hpEnd ∧ hpEnd ≤ hp + oneCompSpace T_max M k P.size⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.adj noff nlist numC N *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid' * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells (es ++ mapped))) *
    (stPtr ↦ curN + (H.n - (N c).length)) * (stPtr + 1 ↦ (es ++ mapped).length) * (stPtr + 2 ↦ hpEnd) *
    Assn.block hp (hpEnd - hp) * Assn.free hpEnd r

private lemma offsets_getElem_start (numC : ℕ) (F : ℕ → List ℕ) {c : ℕ} (hc : c < numC) :
    (offsets numC F)[c]'(by rw [length_offsets]; wr_omega) = start F c ∧
    (offsets numC F)[c + 1]'(by rw [length_offsets]; wr_omega) = start F c + (F c).length := by
  have h1 : (offsets numC F)[c]'(by rw [length_offsets]; wr_omega) = start F c := by
    simp [offsets, List.getElem_map, List.getElem_range]
  have h2 : (offsets numC F)[c + 1]'(by rw [length_offsets]; wr_omega) = start F (c + 1) := by
    simp [offsets, List.getElem_map, List.getElem_range]
  rw [start_succ] at h2
  exact ⟨h1, h2⟩

private lemma pieceEdgeIds_endpoints_mem {G : Graph} (hG : G.IsValid) {R : Finset ℕ} {numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    {c : ℕ} (hc : c < numC) :
    ∀ j ∈ pieceEdgeIds G L numC c, j < G.m ∧
      (G.edges.getD j (0, 0)).1 ∈ N c ++ pieceVerts L G.n numC c ∧
      (G.edges.getD j (0, 0)).2 ∈ N c ++ pieceVerts L G.n numC c := by
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hLu_eq := hComp.2.2.1
  have hLnot := hComp.2.2.2.1
  have hNspec := (hComp.2.2.2.2.2.2.2 c hc).2
  intro j hj
  have hj' := (mem_pieceEdgeIds_iff G L numC hc).mp hj
  have he_mem : G.edges.getD j (0, 0) ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ hj'.1]; exact List.getElem_mem hj'.1
  have hlt := hG _ he_mem
  have hown := hj'.2
  unfold edgeOwner at hown
  rcases heq : G.edges.getD j (0, 0) with ⟨u, v⟩
  rw [heq] at hlt hown he_mem
  refine ⟨hj'.1, ?_, ?_⟩
  · by_cases hlu : L.getD u 0 < numC
    · simp only [hlu, ↓reduceIte] at hown
      exact List.mem_append_right _ ((mem_pieceVerts_iff L G.n numC hc).mpr ⟨hlt.1, hown⟩)
    · simp only [hlu, ↓reduceIte] at hown
      by_cases hlv : L.getD v 0 < numC
      · simp only [hlv, ↓reduceIte] at hown
        have huR : u ∈ (R : Set ℕ) := by
          by_contra hnot; exact hlu (hLnot u hlt.1 hnot)
        have hvR : v ∉ (R : Set ℕ) := fun hvR => by rw [hLu_eq v hlt.2 hvR] at hlv; wr_omega
        have hne : u ≠ v := fun he => hvR (he ▸ huR)
        exact List.mem_append_left _ ((hNspec u).mpr ⟨hlt.1, huR, v, hlt.2, hvR, hown,
          ⟨hne.symm, (u, v), he_mem, Or.inr ⟨rfl, rfl⟩⟩⟩)
      · simp only [hlv, ↓reduceIte] at hown; wr_omega
  · by_cases hlv : L.getD v 0 < numC
    · by_cases hlu : L.getD u 0 < numC
      · simp only [hlu, ↓reduceIte] at hown
        have huR : u ∉ (R : Set ℕ) := fun huR => by rw [hLu_eq u hlt.1 huR] at hlu; wr_omega
        have hvR : v ∉ (R : Set ℕ) := fun hvR => by rw [hLu_eq v hlt.2 hvR] at hlv; wr_omega
        have hLv_eq : L.getD v 0 = c := by
          by_cases huv : u = v
          · rw [← huv]; exact hown
          · have hadj : G.adj.Adj u v := ⟨huv, (u, v), he_mem, Or.inl ⟨rfl, rfl⟩⟩
            have hr : (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ (R : Set ℕ)}).Reachable
                ⟨u, hlt.1, huR⟩ ⟨v, hlt.2, hvR⟩ :=
              SimpleGraph.Adj.reachable (by exact hadj)
            exact ((hComp.2.2.2.2.1 u hlt.1 huR v hlt.2 hvR).mpr hr).symm.trans hown
        exact List.mem_append_right _ ((mem_pieceVerts_iff L G.n numC hc).mpr ⟨hlt.2, hLv_eq⟩)
      · simp only [hlu, hlv, ↓reduceIte] at hown
        exact List.mem_append_right _ ((mem_pieceVerts_iff L G.n numC hc).mpr ⟨hlt.2, hown⟩)
    · by_cases hlu : L.getD u 0 < numC
      · simp only [hlu, ↓reduceIte] at hown
        have hvR : v ∈ (R : Set ℕ) := by
          by_contra hnot; exact hlv (hLnot v hlt.2 hnot)
        have huR : u ∉ (R : Set ℕ) := fun huR => by rw [hLu_eq u hlt.1 huR] at hlu; wr_omega
        have hne : u ≠ v := fun he => huR (he ▸ hvR)
        exact List.mem_append_left _ ((hNspec v).mpr ⟨hlt.2, hvR, u, hlt.1, huR, hown,
          ⟨hne, (u, v), he_mem, Or.inl ⟨rfl, rfl⟩⟩⟩)
      · simp only [hlu, hlv, ↓reduceIte] at hown; wr_omega

private lemma free_split3 (a n1 n2 n3 : ℕ) :
    Assn.free a (n1 + n2 + n3) =
      Assn.free a n1 * Assn.free (a + n1) n2 * Assn.free (a + n1 + n2) n3 := by
  have h1 : n1 + n2 + n3 = n1 + (n2 + n3) := by wr_omega
  rw [h1, free_split, free_split]
  simp only [mul_assoc, Nat.add_assoc]

private lemma merge_largeComp_scratch {hp pcLen xPtr s X_len hpRm outPtr hEncLen hpAfterRm h4 : ℕ}
    {P_enc X H_enc : List ℕ}
    (hP : P_enc.length = pcLen) (hX : X.length = X_len) (hX_le : X_len ≤ s + s)
    (hH : H_enc.length = hEncLen)
    (hx : xPtr = hp + pcLen) (hrm : hpRm = hp + pcLen + (s + s) + s)
    (hlo : hpRm + 2 ≤ outPtr) (hhi : outPtr + hEncLen ≤ hpAfterRm) (h4_lo : hpAfterRm ≤ h4) :
    Assn.list hp P_enc * Assn.list xPtr X *
      Assn.block (xPtr + X_len) (s + s - X_len + s) *
      (hpRm ↦ outPtr) * (hpRm + 1 ↦ hEncLen) *
      Assn.block (hpRm + 2) (outPtr - (hpRm + 2)) * Assn.list outPtr H_enc *
      Assn.block (outPtr + hEncLen) (hpAfterRm - (outPtr + hEncLen)) *
      Assn.block hpAfterRm (h4 - hpAfterRm) ≤ Assn.block hp (h4 - hp) := by
  calc
    _ ≤ Assn.block hp pcLen * Assn.block xPtr X_len *
          Assn.block (xPtr + X_len) (s + s - X_len + s) *
          Assn.block hpRm 1 * Assn.block (hpRm + 1) 1 *
          Assn.block (hpRm + 2) (outPtr - (hpRm + 2)) * Assn.block outPtr hEncLen *
          Assn.block (outPtr + hEncLen) (hpAfterRm - (outPtr + hEncLen)) *
          Assn.block hpAfterRm (h4 - hpAfterRm) := by
      gcongr
      · exact Assn.list_le_block hP
      · exact Assn.list_le_block hX
      · exact pt_le_block hpRm outPtr
      · exact pt_le_block (hpRm + 1) hEncLen
      · exact Assn.list_le_block hH
    _ = Assn.block hp (h4 - hp) := by
      have hXblk : Assn.block xPtr X_len * Assn.block (xPtr + X_len) (s + s - X_len + s) =
          Assn.block xPtr (s + s + s) := by
        rw [block_merge_eq rfl]; exact congrArg (Assn.block xPtr) (by wr_omega)
      have h1 : Assn.block hp pcLen * Assn.block xPtr (s + s + s) =
          Assn.block hp (pcLen + (s + s) + s) := by
        rw [block_merge_eq hx.symm]; exact congrArg (Assn.block hp) (by wr_omega)
      have h2 : Assn.block hp (pcLen + (s + s) + s) * Assn.block hpRm 1 =
          Assn.block hp (pcLen + (s + s) + s + 1) := block_merge_eq (by wr_omega)
      have h3 : Assn.block hp (pcLen + (s + s) + s + 1) * Assn.block (hpRm + 1) 1 =
          Assn.block hp (pcLen + (s + s) + s + 1 + 1) := block_merge_eq (by wr_omega)
      have h5 : Assn.block hp (pcLen + (s + s) + s + 1 + 1) *
            Assn.block (hpRm + 2) (outPtr - (hpRm + 2)) =
          Assn.block hp (outPtr - hp) := by
        rw [block_merge_eq (by wr_omega)]; exact congrArg (Assn.block hp) (by wr_omega)
      have h6 : Assn.block hp (outPtr - hp) * Assn.block outPtr hEncLen =
          Assn.block hp (outPtr + hEncLen - hp) := by
        rw [block_merge_eq (by wr_omega)]; exact congrArg (Assn.block hp) (by wr_omega)
      have h7 : Assn.block hp (outPtr + hEncLen - hp) *
            Assn.block (outPtr + hEncLen) (hpAfterRm - (outPtr + hEncLen)) =
          Assn.block hp (hpAfterRm - hp) := by
        rw [block_merge_eq (by wr_omega)]; exact congrArg (Assn.block hp) (by wr_omega)
      have h8 : Assn.block hp (hpAfterRm - hp) * Assn.block hpAfterRm (h4 - hpAfterRm) =
          Assn.block hp (h4 - hp) := by
        rw [block_merge_eq (by wr_omega)]; exact congrArg (Assn.block hp) (by wr_omega)
      calc
        _ = (Assn.block hp pcLen *
              (Assn.block xPtr X_len * Assn.block (xPtr + X_len) (s + s - X_len + s))) *
              Assn.block hpRm 1 * Assn.block (hpRm + 1) 1 *
              Assn.block (hpRm + 2) (outPtr - (hpRm + 2)) * Assn.block outPtr hEncLen *
              Assn.block (outPtr + hEncLen) (hpAfterRm - (outPtr + hEncLen)) *
              Assn.block hpAfterRm (h4 - hpAfterRm) := by ac_rfl
        _ = Assn.block hp (h4 - hp) := by rw [hXblk, h1, h2, h3, h5, h6, h7, h8]

theorem buildPieceAndX_meets {w : ℕ} {p : Program} {f writeLidP emitPcP buildXP : ℕ}
    (hp_proc : p.procs[f]? = some (buildPieceAndX writeLidP emitPcP buildXP))
    (hwrite : Meets w p writeLidP ((writeLocalIdsSpec w).withCost fun x _ =>
      45 * ((x.2.1 x.2.2.2.1).length + (x.2.2.1 x.2.2.2.1).length) + 45))
    (hemitPc : Meets w p emitPcP ((emitPieceGraphSpec w).withCost fun x _ =>
      80 * (pieceEdgeIds x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1).length + 40))
    (hbuildX : Meets w p buildXP ((buildProtectedXSpec w).withCost fun x _ =>
      105 * x.1.m + 40 * x.2 * x.2 + 125 * x.2 + 90)) :
    Meets w p f (buildPieceAndXSpec w) := by
  sep_enter ⟨G, R, numC, L, N, lid, c, hp⟩ with
    hG hComp hc hlid_len hGnFit hs2Fit hhpFit hw2
  wr_set P := bucketPieceGraph G L N numC c
  wr_set s := (N c).length
  wr_set V := adjOf (vertPairs L G.n numC)
  wr_set E := adjOf (edgePairs G L numC)
  have hc1 : c < numC + 1 := by wr_omega
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hVoff_len : (offsets (numC + 1) V).length = numC + 2 := length_offsets (numC + 1) V
  have hEoff_len : (offsets (numC + 1) E).length = numC + 2 := length_offsets (numC + 1) E
  have hVoff := offsets_getElem_start (numC + 1) V hc1
  have hEoff := offsets_getElem_start (numC + 1) E hc1
  sep_apply (adj_eq voff vlist (numC + 1) V).symm
  sep_apply (adj_eq eoff elist (numC + 1) E).symm
  sep_step -- vo0
  rw [hVoff.1] at hvo0; subst hvo0
  sep_step -- cv
  rw [hVoff.2] at hcv; simp only [Nat.add_sub_cancel_left] at hcv; subst hcv
  sep_step -- eo0
  rw [hEoff.1] at heo0; subst heo0
  sep_step -- ce
  rw [hEoff.2] at hce; simp only [Nat.add_sub_cancel_left] at hce; subst hce
  wr_set cv := (V c).length
  wr_set ce := (E c).length
  have hVc_eq : V c = pieceVerts L G.n numC c := rfl
  have hEc_eq : E c = pieceEdgeIds G L numC c := rfl
  have hP_n : P.n = s + cv := by simp [P, bucketPieceGraph, s, cv, hVc_eq]
  have hP_m : P.m = ce := by simp [P, bucketPieceGraph, Graph.m, ce, hEc_eq]
  have hP_nm_le : P.n ≤ G.n ∧ P.m ≤ G.m := bucketPieceGraph_n_m_le hComp hc
  have hN_lt_G : ∀ x ∈ N c, x < lid.length := fun x hx => by
    rw [hlid_len]; exact ((hComp.2.2.2.2.2.2.2 c hc).2 x).mp hx |>.1
  have hV_lt_G : ∀ x ∈ V c, x < lid.length := fun x hx => by
    rw [hlid_len]; exact ((mem_pieceVerts_iff L G.n numC hc).mp hx).1
  have hnv_fit : s + cv < 2 ^ w := by wr_omega
  sep_step from (numC, N, V, c, lid) -- d1 := writeLidP(...)
  sep_apply adj_eq voff vlist (numC + 1) V
  have hNV_disj : List.Disjoint (N c) (V c) := by
    intro v hvN hvV
    have hvR : v ∈ (R : Set ℕ) := ((hComp.2.2.2.2.2.2.2 c hc).2 v).mp hvN |>.2.1
    have hV' := (mem_pieceVerts_iff L G.n numC hc).mp hvV
    rw [hComp.2.2.1 v hV'.1 hvR] at hV'; wr_omega
  have hN_nd : (N c).Nodup := (hComp.2.2.2.2.2.2.2 c hc).1
  have hV_nd : (V c).Nodup := pieceVerts_nodup L G.n numC hc
  have hlid'_len0 : (setIdsStep (setIdsStep lid (N c) 0 s) (V c) s cv).length = G.n := by
    simp only [length_setIdsStep, hlid_len]
  have hlid'_idx0 : ∀ v ∈ N c ++ V c,
      (setIdsStep (setIdsStep lid (N c) 0 s) (V c) s cv).getD v 0 = (N c ++ V c).idxOf v := by
    have hV_lt' : ∀ x ∈ V c, x < (setIdsStep lid (N c) 0 s).length := by
      intro x hx; rw [length_setIdsStep]; exact hV_lt_G x hx
    intro v hv
    rcases List.mem_append.mp hv with hvN | hvV
    · have hnotV : v ∉ V c := fun h => hNV_disj hvN h
      have hstep2 := setIdsStep_getD_notMem (lid := setIdsStep lid (N c) 0 s) (xs := V c)
        (base := s) (r := cv) (v := v) hV_lt' le_rfl hnotV
      have hidx_lt : (N c).idxOf v < s := List.idxOf_lt_length_of_mem hvN
      have h1 : (setIdsStep lid (N c) 0 s).getD v 0 = 0 + (N c).idxOf v := by
        have := setIdsStep_getD_mem (lid := lid) (xs := N c) (base := 0) (r := s)
          hN_nd hN_lt_G le_rfl hidx_lt
        rw [getD_idxOf_of_mem hvN] at this; exact this
      rw [hstep2, h1, Nat.zero_add, List.idxOf_append_of_mem hvN]
    · have hnotN : v ∉ N c := fun h => hNV_disj h hvV
      have hidx_lt : (V c).idxOf v < cv := List.idxOf_lt_length_of_mem hvV
      have h2 := setIdsStep_getD_mem (lid := setIdsStep lid (N c) 0 s) (xs := V c) (base := s)
        (r := cv) hV_nd hV_lt' le_rfl hidx_lt
      rw [getD_idxOf_of_mem hvV] at h2
      rw [h2, List.idxOf_append_of_notMem hnotN]
  generalize hlid'_def : setIdsStep (setIdsStep lid (N c) 0 s) (V c) s cv = lid' at hlid'_len0 hlid'_idx0 ⊢
  clear hlid'_def
  have hE_mem := pieceEdgeIds_endpoints_mem hG hComp hc
  let pcLen := 2 + (ce + ce)
  have hfree_eq : 2 + (P.m + P.m) + (s + s) + s = pcLen + (s + s) + s := by
    simp only [pcLen, hP_m]
  sep_apply (congrArg (Assn.free hp) hfree_eq)
  sep_apply free_split3 hp pcLen (s + s) s
  have hpcFit : hp + 2 < 2 ^ w := by wr_omega
  have hNV_len_eq : (N c ++ pieceVerts L G.n numC c).length = s + cv := by
    simp [s, cv, hVc_eq]
  sep_apply (show Assn.free hp pcLen = Assn.list hp (List.replicate (2 + (ce + ce)) 0) by rfl)
  sep_step from (G, L, N, numC, c, lid') -- d2 := emitPcP(...)
  sep_apply adj_eq eoff elist (numC + 1) E
  sep_step -- xPtr := hp + 2 + ce + ce
  have hxPtr_eq : xPtr = hp + (2 + (P.m + P.m)) := by rw [hP_m]; wr_omega
  sep_step -- protPtr := xPtr + s + s
  have hprotPtr_eq : protPtr = hp + pcLen + (s + s) := by simp only [pcLen]; wr_omega
  sep_apply (show Assn.free (hp + pcLen) (s + s) = Assn.list xPtr (List.replicate (s + s) 0) by
    have : hp + pcLen = xPtr := by simp only [pcLen]; wr_omega
    rw [this]; rfl)
  sep_apply (show Assn.free (hp + pcLen + (s + s)) s = Assn.list protPtr (List.replicate s 0) by
    rw [← hprotPtr_eq]; rfl)
  have hpriv := bucketPieceGraph_priv_conn_and_adj hG hComp hc
  have hP_valid : P.IsValid := hpriv.1
  have hs_le_Pn : s ≤ P.n := hpriv.2.1
  sep_step from (P, s) -- xLen := buildXP(hp, s, xPtr, protPtr)
  subst hxLen
  have hadj_ex : ∀ p < s, ∃ v, s ≤ v ∧ v < P.n ∧ P.adj.Adj p v := fun p hp' => by
    obtain ⟨u, huC, hadj⟩ := hpriv.2.2.2.2 p hp'
    have hu := Finset.mem_Ico.mp huC
    exact ⟨u, hu.1, hu.2, P.adj.adj_symm hadj⟩
  have hXspec := protectedX_spec hpriv.1 hpriv.2.1 hadj_ex
  have hX_le_2s : (protectedX s P).length ≤ s + s := by
    have := hXspec.2.2.1; dsimp only [s, P] at *; wr_omega
  have hpadX : Wram.padList (s + s) (protectedX s P) =
      protectedX s P ++ List.replicate (s + s - (protectedX s P).length) 0 := rfl
  sep_apply (congrArg (Assn.list xPtr) hpadX)
  sep_apply Assn.list_append xPtr (protectedX s P) (List.replicate (s + s - (protectedX s P).length) 0)
  have htail : Assn.list (xPtr + (protectedX s P).length)
        (List.replicate (s + s - (protectedX s P).length) 0) *
      Assn.list protPtr (protScan s P.edges) ≤
      Assn.block (xPtr + (protectedX s P).length) (s + s - (protectedX s P).length + s) := by
    calc _ ≤ Assn.block (xPtr + (protectedX s P).length) (s + s - (protectedX s P).length) *
              Assn.block protPtr s := by
          gcongr
          · exact Assn.list_le_block List.length_replicate
          · exact Assn.list_le_block (length_protScan s P.edges)
      _ = Assn.block (xPtr + (protectedX s P).length) (s + s - (protectedX s P).length + s) :=
          block_merge_eq (by wr_omega)
  sep_apply htail
  sep_apply (congrArg (fun a => Assn.list a (protectedX s P)) hxPtr_eq)
  sep_apply (congrArg (fun a => Assn.block (a + (protectedX s P).length) (s + s - (protectedX s P).length + s))
    hxPtr_eq)
  have hP_m_eq : (bucketPieceGraph G L N numC c).m = ce := hP_m
  have hP_n_eq : (bucketPieceGraph G L N numC c).n = s + cv := hP_n
  have hE_len_eq : (pieceEdgeIds G L numC c).length = ce := rfl
  sep_step -- return xLen

theorem compactLargeComp_meets {w k : ℕ} {m : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {f buildPcXP rmP trimP : ℕ}
    (hp_proc : p.procs[f]? = some (compactLargeComp buildPcXP rmP trimP))
    (hbuildPcX : Meets w p buildPcXP (buildPieceAndXSpec w))
    (hrm : Meets w p rmP (rootedGraphSpec w m T_rm))
    (htrim : Meets w p trimP (trimAndEmitSpec w (compactOrderBound m k))) :
    Meets w p f (compactLargeCompSpec w k m T_rm) := by
  sep_enter ⟨G, R, numC, L, N, lid, embRList, c, es, cap, curN, hp, r⟩ with
    hG hComp hk4 hc hs4 hsk hlid_len hNlt hcap hcapFit hcurNFit hGnFit h2kFit hhpFit hw2
  wr_set T_max := rmMaxBudget T_rm k
  have hM3 : 3 ≤ compactOrderBound m k := three_le_compactOrderBound m k
  have hM_le_all : ∀ a < 2 * k, m a ≤ compactOrderBound m k := fun _ ha => le_compactOrderBound ha
  generalize hM_def : compactOrderBound m k = M at hM3 hM_le_all hcap hcurNFit hhpFit htrim ⊢
  have hGood_of_M : ∀ H, H.IsSimple → (N c).length ≤ H.n → H.n ≤ M →
      terminalFolio H (Finset.range (N c).length) =
        terminalFolio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) →
      (IsPortClique H (N c).length ∨ HasFullPrivateComp H (N c).length) →
      GoodCompRep m G L N numC k c H :=
    fun H h1 h2 h3 h4 h5 => ⟨h1, h2, hM_def ▸ h3, h4, h5⟩
  have hsp_M_lift : ∀ x sz, x ≤ hp + oneCompSpace T_max M k sz →
      x ≤ hp + oneCompSpace T_max (compactOrderBound m k) k sz :=
    fun _ _ h => hM_def ▸ h
  clear hM_def
  wr_set P := bucketPieceGraph G L N numC c
  wr_set s := (N c).length
  have hP_nm_le : P.n ≤ G.n ∧ P.m ≤ G.m := bucketPieceGraph_n_m_le hComp hc
  have hpriv := bucketPieceGraph_priv_conn_and_adj hG hComp hc
  have hP_sz : P.size = P.n + P.m := rfl
  let pcLen := 2 + (P.m + P.m)
  have hsp_ge0 : (pcLen + (s + s) + s) + T_max P.size + trimSpace M ≤ oneCompSpace T_max M k P.size := by
    simp only [pcLen, oneCompSpace, hP_sz]; wr_omega
  -- Extract properties of `X := protectedX s P` early so we know `T_rm (X.length, 0) P.size ≤ T_max P.size`.
  have hadj_ex : ∀ p < s, ∃ v, s ≤ v ∧ v < P.n ∧ P.adj.Adj p v := fun p hp' => by
    obtain ⟨u, huC, hadj⟩ := hpriv.2.2.2.2 p hp'
    have hu := Finset.mem_Ico.mp huC
    exact ⟨u, hu.1, hu.2, P.adj.adj_symm hadj⟩
  have hXspec := protectedX_spec hpriv.1 hpriv.2.1 hadj_ex
  have hX_lt_2k_pre : (protectedX s P).length < 2 * k := by
    have := hXspec.2.2.1; dsimp only [P, s] at *; wr_omega
  have hTrm_le : T_rm ((protectedX s P).length, 0) P.size ≤ T_max P.size :=
    le_rmMaxBudget hX_lt_2k_pre
  have hsp_ge : (pcLen + (s + s) + s) + T_rm ((protectedX s P).length, 0) P.size + trimSpace M ≤
      oneCompSpace T_max M k P.size := by wr_omega
  have hsp_split : oneCompSpace T_max M k P.size + r =
      (pcLen + (s + s) + s) + (T_rm ((protectedX s P).length, 0) P.size + (trimSpace M + r)) +
        (oneCompSpace T_max M k P.size -
          ((pcLen + (s + s) + s) + T_rm ((protectedX s P).length, 0) P.size + trimSpace M)) := by
    wr_omega
  sep_step -- hp := mem[stPtr + 2]
  sep_apply (congrArg (Assn.free hp) hsp_split)
  sep_apply free_split3 hp (pcLen + (s + s) + s)
    (T_rm ((protectedX s P).length, 0) P.size + (trimSpace M + r)) _
  have hs2Fit : s + s < 2 ^ w := by wr_omega
  have hpcBuildFit : hp + (2 + (P.m + P.m) + (s + s) + s) < 2 ^ w := by
    have : 2 + (P.m + P.m) + (s + s) + s ≤ oneCompSpace T_max M k P.size := by
      simp only [oneCompSpace, hP_sz]; wr_omega
    wr_omega
  sep_step from (G, R, numC, L, N, lid, c, hp) with hlid'_len -- xLen := buildPcXP(...)
  subst hxLen
  have hP_valid : P.IsValid := hpriv.1
  have hP_enc_len : P.encode.length = 2 + 2 * P.m := graph_encode_length P
  have hP_n_eq : P.n = s + (P.n - s) := by have := hpriv.2.1; dsimp only [P, s] at *; wr_omega
  dsimp only [s] at hXspec hX_lt_2k_pre hTrm_le hsp_ge hsp_split
  generalize hX_def : protectedX (N c).length P = X at hXspec hX_lt_2k_pre hTrm_le hsp_ge hsp_split ⊢
  dsimp only [P, pcLen] at *
  generalize hP_def : bucketPieceGraph G L N numC c = P_op at *
  have hsp_P_lift : ∀ x, x ≤ hp + oneCompSpace T_max M k P_op.size →
      x ≤ hp + oneCompSpace T_max (compactOrderBound m k) k (bucketPieceGraph G L N numC c).size :=
    fun x h => hsp_M_lift x _ (hP_def ▸ h)
  clear hP_def hX_def hsp_M_lift
  have hP_enc_get1 : P_op.encode[1]'(by rw [hP_enc_len]; wr_omega) = P_op.m := rfl
  sep_step -- ce := mem[hp + 1]
  rw [hP_enc_get1] at hce; subst hce
  sep_step -- xPtr := hp + 2 + ce + ce
  have hxPtr_eq : xPtr = hp + (2 + (P_op.m + P_op.m)) := by wr_omega
  sep_step -- hpRm := xPtr + s + s + s
  have hhpRm_eq : hpRm = hp + (2 + (P_op.m + P_op.m)) + (s + s) + s := by wr_omega
  -- Call `rmP` (`rootedGraphSpec`).
  have hX_nd : X.Nodup := hXspec.1
  have hX_lt : ∀ v ∈ X, v < P_op.n := hXspec.2.2.2.1
  have hhpFit' : hp + ((2 + (P_op.m + P_op.m) + (s + s) + s) + T_rm (X.length, 0) P_op.size + trimSpace M) + r < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hsp_ge hp) r) hhpFit
  have hhp_enc_fit : hp + P_op.encode.length < 2 ^ w := by
    rw [hP_enc_len]; exact Nat.lt_of_le_of_lt (by wr_omega) hhpFit'
  have hxPtr_fit : xPtr + X.length < 2 ^ w := by
    have h1 : X.length ≤ s + s := by have := hXspec.2.2.1; wr_omega
    rw [hxPtr_eq]; exact Nat.lt_of_le_of_lt (by wr_omega) hhpFit'
  have hhpRm_fit : hpRm + T_rm (X.length, 0) P_op.size + (trimSpace M + r) < 2 ^ w := by
    rw [hhpRm_eq]; exact Nat.lt_of_le_of_lt (by wr_omega) hhpFit'
  sep_apply (congrArg (fun a => Assn.list a X) hxPtr_eq.symm)
  sep_apply (congrArg (fun a => Assn.block (a + X.length) (s + s - X.length + s)) hxPtr_eq.symm)
  sep_apply (congrArg (fun a => Assn.free a (T_rm (X.length, 0) P_op.size + (trimSpace M + r))) hhpRm_eq.symm)
  sep_step from (P_op, X, trimSpace M + r) with hrm_lo hrm_hi hrm_bound hex_rep -- hpAfterRm := rmP(...)
  obtain ⟨hXnd, hH0_rep⟩ := hex_rep
  sep_step -- h0Ptr := mem[hpRm]
  sep_step -- mem[stPtr + 2] := hpAfterRm
  -- Call `trimAndEmit`.
  have hH0_simp : H.IsSimple := hH0_rep.1
  have hs_H0 : s ≤ H.n := le_trans hXspec.2.1 hH0_rep.2.1
  have hX_lt_2k : X.length < 2 * k := hX_lt_2k_pre
  have hH0_M : H.n ≤ M := le_trans hH0_rep.2.2.1 (hM_le_all _ hX_lt_2k)
  have hH0_m_le : H.m ≤ M * M :=
    le_trans (isSimple_m_le_sq hH0_simp) (Nat.mul_le_mul hH0_M hH0_M)
  have hcap_H0 : es.length + H.m ≤ cap := le_trans (Nat.add_le_add_left hH0_m_le es.length) hcap
  have hcurN_H0 : curN + H.n < 2 ^ w := Nat.lt_of_le_of_lt (Nat.add_le_add_left hH0_M curN) hcurNFit
  have htrim_fit : hpAfterRm + trimSpace M + r < 2 ^ w :=
    Nat.lt_of_le_of_lt (by wr_linarith only [hrm_bound]) hhpRm_fit
  have hout_fit : outPtr + 2 < 2 ^ w := by
    have hlen2 : 2 ≤ H.encode.length := by rw [graph_encode_length]; exact Nat.le_add_right 2 _
    wr_linarith only [hrm_hi, htrim_fit, hlen2]
  sep_step from (H, numC, N, embRList, c, es, cap, curN, hpAfterRm, r) with hh4_lo hh4_hi -- d3 := trimP(...)
  -- Prove `GoodCompRep m G L N numC k c (trimNoPortComps H s)`.
  have htrim_spec := trimNoPortComps_spec (by wr_linarith only [hs4]) hpriv.2.2.1 hpriv.2.2.2.1
    hXnd hXspec.2.1 hXspec.2.2.2.2.1
    (fun i hge hlt => Finset.mem_Ico.mpr (hXspec.2.2.2.2.2.1 i hge hlt))
    hXspec.2.2.2.2.2.2 hH0_rep
  have hgood : GoodCompRep m G L N numC k c (trimNoPortComps H s) :=
    hGood_of_M _ htrim_spec.2.1.1 htrim_spec.2.1.2.1
      (le_trans htrim_spec.1 (hM_le_all _ hX_lt_2k))
      htrim_spec.2.2 (Or.inr htrim_spec.2.1)
  dsimp only [s] at hgood
  generalize hH_trim : trimNoPortComps H (N c).length = Htrim at hgood ⊢
  clear hH_trim htrim_spec
  -- Collapse scratch `[hp, h4)` into `Assn.block hp (h4 - hp)`.
  have hX_le_2s : X.length ≤ (N c).length + (N c).length := by
    have := hXspec.2.2.1; wr_linarith only [this]
  have hrm_le_after : hpRm ≤ hpAfterRm :=
    le_trans (Nat.le_add_right hpRm 2) (le_trans hrm_lo (le_trans (Nat.le_add_right _ _) hrm_hi))
  sep_apply merge_largeComp_scratch
    (by rw [hP_enc_len]; ring) rfl hX_le_2s rfl hxPtr_eq hhpRm_eq hrm_lo hrm_hi hh4_lo
  have hcr_large : (45 * P_op.n + 185 * P_op.m + 40 * (N c).length * (N c).length +
      125 * (N c).length + 260) + T_rm (X.length, 0) P_op.size + trimCost M + 100 ≤
      oneCompCost T_max M k P_op.size - 50 := by
    have h1 := oneCompCost_large_le (T_rm := T_max) (M := M) (cv := P_op.n - s) (ce := P_op.m) hsk
    dsimp only [s] at h1
    rw [← hP_n_eq, ← hP_sz] at h1
    wr_omega
  have hhp_le_h4 : hp ≤ h4 := by wr_linarith only [hhpRm_eq, hrm_le_after, hh4_lo]
  have hh4_le_end : h4 ≤ hp + oneCompSpace T_max M k P_op.size := by
    wr_linarith only [hhpRm_eq, hrm_bound, hh4_hi, hsp_ge]
  have hh4_le_end' : h4 ≤ hp + oneCompSpace T_max (compactOrderBound m k) k (bucketPieceGraph G L N numC c).size :=
    hsp_P_lift h4 hh4_le_end
  sep_step -- return 0

theorem compactOneComp_meets {w k : ℕ} {m : ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ}
    {p : Program} {f largeP smallClqP : ℕ}
    (hp_proc : p.procs[f]? = some (compactOneComp largeP smallClqP))
    (hlarge : Meets w p largeP (compactLargeCompSpec w k m T_rm))
    (hsmall : Meets w p smallClqP ((emitSmallCliqueSpec w).withCost fun x _ =>
      75 * (x.2.1 x.2.2.2.1).length * (x.2.1 x.2.2.2.1).length +
      65 * (x.2.1 x.2.2.2.1).length + 35)) :
    Meets w p f (compactOneCompSpec w k m T_rm) := by
  sep_enter ⟨G, R, numC, L, N, lid, embRList, c, es, cap, curN, hp, r⟩ with
    hG hComp hk4 hc hsk hlid_len hNlt hcap hcapFit hcurNFit hGnFit h2kFit hhpFit hw2
  wr_set T_max := rmMaxBudget T_rm k
  have hM3 : 3 ≤ compactOrderBound m k := three_le_compactOrderBound m k
  generalize hM_def : compactOrderBound m k = M at hM3 hcap hcurNFit hhpFit ⊢
  have hGood_of_M : ∀ H, H.IsSimple → (N c).length ≤ H.n → H.n ≤ M →
      terminalFolio H (Finset.range (N c).length) =
        terminalFolio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) →
      (IsPortClique H (N c).length ∨ HasFullPrivateComp H (N c).length) →
      GoodCompRep m G L N numC k c H :=
    fun H h1 h2 h3 h4 h5 => ⟨h1, h2, hM_def ▸ h3, h4, h5⟩
  wr_set P := bucketPieceGraph G L N numC c
  wr_set s := (N c).length
  have hNoff_len : (offsets numC N).length = numC + 1 := length_offsets numC N
  have hNoff := offsets_getElem_start numC N hc
  sep_apply (adj_eq noff nlist numC N).symm
  sep_step -- no0 := mem[noff + c]
  rw [hNoff.1] at hno0; subst hno0
  sep_step -- s := mem[noff + c + 1] - no0
  rw [hNoff.2, Nat.add_sub_cancel_left] at hs_1; subst hs_1
  sep_step -- if s < 4
  · -- Small-terminal branch (`s ≤ 3`): emit terminal clique directly.
    have hs_le_M : s ≤ M := by wr_omega
    have hss_le_MM : s * s ≤ M * M := Nat.mul_le_mul hs_le_M hs_le_M
    have hss_le_kk : s * s ≤ k * k := Nat.mul_le_mul (le_of_lt hsk) (le_of_lt hsk)
    have hcap_s : es.length + s * s ≤ cap := le_trans (Nat.add_le_add_left hss_le_MM es.length) hcap
    sep_step -- curM := mem[stPtr + 1]
    sep_step from (numC, N, embRList, c, es, cap, curN) -- newM := smallClqP(...)
    subst hnewM
    sep_step -- mem[stPtr + 1] := newM
    sep_apply adj_eq noff nlist numC N
    have hcomm : oneCompSpace T_max M k P.size + r = r + oneCompSpace T_max M k P.size := Nat.add_comm _ _
    sep_apply (congrArg (Assn.free hp) hcomm)
    sep_apply free_split hp r (oneCompSpace T_max M k P.size)
    sep_apply (show Assn.free hp r = Assn.block hp (hp - hp) * Assn.free hp r by simp)
    have hgood : GoodCompRep m G L N numC k c (portCliqueGraph s) := by
      have hpriv := bucketPieceGraph_priv_conn_and_adj hG hComp hc
      refine hGood_of_M _ (portCliqueGraph_isSimple s) le_rfl (by simp [portCliqueGraph]; wr_omega) ?_
        (Or.inl (portCliqueGraph_isPortClique s))
      exact (small_port_piece_terminalFolio_eq_clique (by wr_omega) hpriv.2.1
        hpriv.2.2.1 hpriv.2.2.2.1 hpriv.2.2.2.2).symm
    have hsub0 : curN = curN + ((portCliqueGraph s).n - s) := by simp [portCliqueGraph]
    sep_apply (congrArg (fun x => stPtr ↦ x) hsub0)
    have hcr_small : 75 * (N c).length * (N c).length + 65 * (N c).length + 35 + 150 ≤
        oneCompCost T_max M k P.size := by
      have h1 : 75 * s * s ≤ 130 * k * k := by
        have := Nat.mul_le_mul_left 75 hss_le_kk
        have : 75 * (k * k) ≤ 130 * (k * k) := Nat.mul_le_mul_right (k * k) (by wr_omega)
        wr_linarith
      unfold oneCompCost; dsimp only [s] at h1 hsk ⊢; wr_omega
    generalize hH_clq : portCliqueGraph s = Hclq at hgood hsub0 ⊢
    sep_step -- return 0
  · -- Large-terminal branch (`4 ≤ s < k`): invoke `compactLargeComp`.
    have hs4 : 4 ≤ (N c).length := by wr_omega
    rw [← hM_def] at hcap hcurNFit hhpFit ⊢
    sep_step from (G, R, numC, L, N, lid, embRList, c, es, cap, curN, hp, r)
      with hlid' hGood' hhp_lo hhp_hi -- d := largeP(...)
    sep_apply adj_eq noff nlist numC N
    dsimp only [P, T_max] at *
    have h50 : 50 ≤ oneCompCost (rmMaxBudget T_rm k) (compactOrderBound m k) k
        (bucketPieceGraph G L N numC c).size := by
      unfold oneCompCost; wr_omega
    sep_step -- return 0

/-! ## Step C: `compactLoop` -/

/-- Remaining heap space required for components `c, c + 1, …, numC - 1`. -/
def loopRemSpace (T_rm : ℕ → ℕ) (M k : ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ)
    (numC c : ℕ) : ℕ :=
  (((List.range numC).drop c).map fun i =>
    oneCompSpace T_rm M k (bucketPieceGraph G L N numC i).size).sum

/-- Remaining step credit budget required for components `c, c + 1, …, numC - 1`. -/
def loopRemCost (T_rm : ℕ → ℕ) (M k : ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ)
    (numC c : ℕ) : ℕ :=
  (((List.range numC).drop c).map fun i =>
    oneCompCost T_rm M k (bucketPieceGraph G L N numC i).size).sum

theorem loopRemSpace_succ (T_rm : ℕ → ℕ) (M k : ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ)
    {numC c : ℕ} (hc : c < numC) :
    loopRemSpace T_rm M k G L N numC c =
      oneCompSpace T_rm M k (bucketPieceGraph G L N numC c).size +
        loopRemSpace T_rm M k G L N numC (c + 1) := by
  unfold loopRemSpace
  have hdrop : (List.range numC).drop c = c :: (List.range numC).drop (c + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hc]), List.getElem_range]
  rw [hdrop, List.map_cons, List.sum_cons]

theorem loopRemCost_succ (T_rm : ℕ → ℕ) (M k : ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ)
    {numC c : ℕ} (hc : c < numC) :
    loopRemCost T_rm M k G L N numC c =
      oneCompCost T_rm M k (bucketPieceGraph G L N numC c).size +
        loopRemCost T_rm M k G L N numC (c + 1) := by
  unfold loopRemCost
  have hdrop : (List.range numC).drop c = c :: (List.range numC).drop (c + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hc]), List.getElem_range]
  rw [hdrop, List.map_cons, List.sum_cons]

theorem loopRemSpace_end (T_rm : ℕ → ℕ) (M k : ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ)
    (numC : ℕ) : loopRemSpace T_rm M k G L N numC numC = 0 := by
  unfold loopRemSpace; rw [List.drop_eq_nil_of_le (by simp)]; rfl

theorem loopRemCost_end (T_rm : ℕ → ℕ) (M k : ℕ) (G : Graph) (L : List ℕ) (N : ℕ → List ℕ)
    (numC : ℕ) : loopRemCost T_rm M k G L N numC numC = 0 := by
  unfold loopRemCost; rw [List.drop_eq_nil_of_le (by simp)]; rfl

theorem privOff_le_add_mul {H_rep : ℕ → Graph} {N : ℕ → List ℕ} {base M c : ℕ}
    (hH : ∀ i < c, (H_rep i).n ≤ M) : privOff H_rep N base c ≤ base + c * M := by
  induction c with
  | zero => simp [privOff]
  | succ k ih =>
    have h1 := ih (fun i hi => hH i (by wr_omega))
    have h2 := hH k (by wr_omega)
    simp only [privOff, Nat.succ_mul]; wr_omega

theorem compactEdgesPrefix_length_le {C_R : Graph} {N : ℕ → List ℕ} {embR : ℕ → ℕ}
    {H_rep : ℕ → Graph} {M c : ℕ}
    (hH : ∀ i < c, (H_rep i).IsSimple ∧ (H_rep i).n ≤ M) :
    (compactEdgesPrefix C_R N embR H_rep c).length ≤ C_R.m + c * (M * M) := by
  induction c with
  | zero => simp [compactEdgesPrefix_zero, Graph.m]
  | succ k ih =>
    rw [compactEdgesPrefix_succ, List.length_append]
    have h1 := ih (fun i hi => hH i (by wr_omega))
    have hk := hH k (by wr_omega)
    have hlen : (mapRepEdges N embR k (privOff H_rep N C_R.n k) (H_rep k)).length ≤ M * M := by
      simp only [mapRepEdges, List.length_map]
      exact le_trans (isSimple_m_le_sq hk.1) (Nat.mul_le_mul hk.2 hk.2)
    rw [Nat.succ_mul]; wr_omega

/-- Loop over all components `c = 0, …, numC - 1`, invoking `compactOneComp` on each. -/
wram_def compactLoop (oneP : ℕ)
    (e, noff, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr, numC) {
  for c in 0 .. numC {
    d := oneP(e, noff, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr, c)
    d := 0
  }
  return 0
}

/-! ## Bounds on `loopRemSpace 0` and `loopRemCost 0` -/

theorem loopRemSpace_zero_le {T_rm : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T_rm)
    {M k : ℕ} (hk : 4 ≤ k) {G : Graph} {X : Set ℕ} {numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G X numC L N)
    (hNlt : ∀ c < numC, (N c).length < k) :
    loopRemSpace (rmMaxBudget T_rm k) M k G L N numC 0 ≤
      sumBudget (rmMaxBudget T_rm k) k G.size +
        (trimSpace M + 5 * k + 2) * G.size := by
  let sizes : List ℕ := (List.range numC).map fun i => (bucketPieceGraph G L N numC i).size
  have hsum_sz : sizes.sum ≤ k * G.size := sum_piece_sizes_le hComp (by wr_omega) hNlt
  have hlen_sz : sizes.length ≤ G.size := by
    simp only [sizes, List.length_map, List.length_range]
    exact le_trans hComp.2.1 (Nat.le_add_right G.n G.m)
  have hT_le : (sizes.map (rmMaxBudget T_rm k)).sum ≤
      sumBudget (rmMaxBudget T_rm k) k G.size :=
    sum_map_le_sumBudget (rmMaxBudget_almostLinear hT) k hlen_sz hsum_sz
  have hsplit : ∀ l : List ℕ,
      (l.map fun sz => oneCompSpace (rmMaxBudget T_rm k) M k sz).sum =
        (l.map (rmMaxBudget T_rm k)).sum + 2 * l.sum + (2 + 3 * k + trimSpace M) * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, oneCompSpace] at ih ⊢
      wr_linarith
  have hrew : loopRemSpace (rmMaxBudget T_rm k) M k G L N numC 0 =
      (sizes.map fun sz => oneCompSpace (rmMaxBudget T_rm k) M k sz).sum := by
    simp [loopRemSpace, sizes, List.map_map, Function.comp_def]
  rw [hrew, hsplit sizes]
  have h1 : 2 * sizes.sum ≤ 2 * (k * G.size) := Nat.mul_le_mul_left 2 hsum_sz
  have h2 : (2 + 3 * k + trimSpace M) * sizes.length ≤ (2 + 3 * k + trimSpace M) * G.size :=
    Nat.mul_le_mul_left _ hlen_sz
  wr_nlinarith

theorem loopRemCost_zero_le {T_rm : ℕ × ℕ → ℕ → ℕ} (hT : AlmostLinear T_rm)
    {M k : ℕ} (hk : 4 ≤ k) {G : Graph} {X : Set ℕ} {numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G X numC L N)
    (hNlt : ∀ c < numC, (N c).length < k) :
    loopRemCost (rmMaxBudget T_rm k) M k G L N numC 0 ≤
      sumBudget (rmMaxBudget T_rm k) k G.size +
        (trimCost M + 130 * k * k + 600 * k + 450) * G.size := by
  let sizes : List ℕ := (List.range numC).map fun i => (bucketPieceGraph G L N numC i).size
  have hsum_sz : sizes.sum ≤ k * G.size := sum_piece_sizes_le hComp (by wr_omega) hNlt
  have hlen_sz : sizes.length ≤ G.size := by
    simp only [sizes, List.length_map, List.length_range]
    exact le_trans hComp.2.1 (Nat.le_add_right G.n G.m)
  have hT_le : (sizes.map (rmMaxBudget T_rm k)).sum ≤
      sumBudget (rmMaxBudget T_rm k) k G.size :=
    sum_map_le_sumBudget (rmMaxBudget_almostLinear hT) k hlen_sz hsum_sz
  have hsplit : ∀ l : List ℕ,
      (l.map fun sz => oneCompCost (rmMaxBudget T_rm k) M k sz).sum =
        (l.map (rmMaxBudget T_rm k)).sum + 350 * l.sum +
          (130 * k * k + 250 * k + trimCost M + 450) * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, oneCompCost] at ih ⊢
      wr_linarith
  have hrew : loopRemCost (rmMaxBudget T_rm k) M k G L N numC 0 =
      (sizes.map fun sz => oneCompCost (rmMaxBudget T_rm k) M k sz).sum := by
    simp [loopRemCost, sizes, List.map_map, Function.comp_def]
  rw [hrew, hsplit sizes]
  have h1 : 350 * sizes.sum ≤ 350 * (k * G.size) := Nat.mul_le_mul_left 350 hsum_sz
  have h2 : (130 * k * k + 250 * k + trimCost M + 450) * sizes.length ≤
      (130 * k * k + 250 * k + trimCost M + 450) * G.size :=
    Nat.mul_le_mul_left _ hlen_sz
  wr_nlinarith

end MinorDecomp

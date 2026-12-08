module

public import MinorDecomp.Folio.RocPrepTree
public import MinorDecomp.Folio.RocPostorderMath
public import MinorDecomp.Folio.RocBagLoop
public import MinorDecomp.Wram.PartrecEval
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Runtime parameters and per-bag postorder stages for the rows-or-clique step of Lemma 14.1
(`RocPostorderBag`)

This file implements and verifies the runtime parameter setup and the three per-bag stages of the
bottom-up postorder pass of **the rows-or-clique step of Lemma 14.1** (Section 14) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

1. **Runtime parameter evaluation (`rocComputeParams1`, `rocComputeParams`):**
   Evaluates `m = rowsOrCliqueM h a`, `t = rowsOrCliqueT h`, `d' = max d h`,
   `eMax = rocEMaxOf eBound m d'`, `p = rocParamP h m eMax`, and `q = apexGridOrder h p` at run
   time via `partrecEval1_of_computable` / `partrecEval2_of_computable` and
   `apexGrid_contract.orderEntry`, storing the 10-word configuration header at `cfgPtr` in two
   5-word chunks (`[mode, h, a, d, d']` and `[m, t, eMax, p, q]`).
2. **Small bag helpers (`rocStore6`, `rocSumChildSepLens`, `rocBagAllocCh`):**
   Writes 6 consecutive words (`rocStore6`), sums child separator lengths
   `totSc = start (fun i => seps (C[i])) deg` (`rocSumChildSepLens`), and allocates a bag's local
   child separator CSR `(scOff, scVal)`, `basePtr`, `chGPtrArr`, and `(J.n, totChM)` (`rocBagAllocCh`).
3. **Stage A (`rocBagAssembleStage`):**
   Populates the remaining 7 words of the 13-word bag descriptor `descPtr` and calls
   `rocAssembleBag` to build `S_u_ren = S_u.map B_u.idxOf` and `J_u.encode`.
4. **Stage B (`rocBagProcessStage`):**
   Calls `rocProcessBag` (`rocProcessBag_of_contracts`) on `(J_u, S_u_ren)`; on `tag = 0` records
   `tblPtr` into `descPtr[12]` and `(tblPtr, tblLen)` into `statePtr[1..2]`; on `tag = 1` sets
   `cliqueFlag := 1` in `statePtr[0]`.
5. **Stage C (`rocBagSendUpStage`):**
   For a non-root bag finishing with `tag = 0`, builds `namedAdjMatrix J_u S_u_ren` via
   `rocBuildNamedAdj`, strips witnesses via `rocStripWitnesses` in model mode (`mode = 1`), calls
   `TableOpsContract.tableToGraph` to produce the bounded realizing simple graph `H_u`
   (`|S_u| ≤ H_u.n ≤ eMax`), stores `hPtr` into `allHPtrs[u]`, and proves the folio transfer
   `rocSendUp_child_folio_eq` required by `rocBagStep_props` at `u`'s parent.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 0: Small separation-logic block helpers -/

private lemma block_merge_pb {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Assn.block a (b - a) * Assn.block b (c - b) = Assn.block a (c - a) := by
  have h1 : a + (b - a) = b := by wr_omega
  have h2 : (b - a) + (c - b) = c - a := by wr_omega
  rw [← h2, Assn.block_add, h1]

private lemma pt_le_block1 {a v : ℕ} : (a ↦ v) ≤ Assn.block a 1 := by
  have h : (a ↦ v) = Assn.list a [v] := by simp only [Assn.list_cons, Assn.list_nil, mul_one]
  rw [h]; exact Assn.list_le_block rfl

private lemma pt_block_merge {a b v : ℕ} (hab : a + 1 ≤ b) :
    (a ↦ v) * Assn.block (a + 1) (b - (a + 1)) ≤ Assn.block a (b - a) := by
  calc (a ↦ v) * Assn.block (a + 1) (b - (a + 1))
      ≤ Assn.block a 1 * Assn.block (a + 1) (b - (a + 1)) :=
        Assn.mul_le_mul_of_le pt_le_block1 le_rfl
    _ = Assn.block a (b - a) := by
        rw [← Assn.block_add]; congr 1; wr_omega

private lemma pure_eq_one_pb {φ : Prop} (h : φ) : (⌜φ⌝ : Assn) = 1 := by
  rw [show φ = True from propext (iff_true_intro h), Assn.pure_true]

private lemma list_le_block_sub_pb {a b : ℕ} {l : List ℕ} (hl : a + l.length = b) :
    Assn.list a l ≤ Assn.block a (b - a) :=
  Assn.list_le_block (by wr_omega)

/-! ## Section 1: 6-word writer (`rocStore6`) and runtime parameter setup (`rocComputeParams`) -/

/-- Write 6 consecutive words at `p`. -/
wram_def rocStore6 (p, a0, a1, a2, a3, a4, a5) {
  mem[p] := a0
  mem[p + 1] := a1
  mem[p + 2] := a2
  mem[p + 3] := a3
  mem[p + 4] := a4
  mem[p + 5] := a5
  return 0
}

def rocStore6Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (p, a0, a1, a2, a3, a4, a5, xs) args =>
    ⌜args = [p, a0, a1, a2, a3, a4, a5] ∧ xs.length = 6 ∧ p + 6 < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    Assn.list p xs
  post := fun (p, a0, a1, a2, a3, a4, a5, _) args r =>
    ⌜args = [p, a0, a1, a2, a3, a4, a5] ∧ r = 0⌝ *
    Assn.list p [a0, a1, a2, a3, a4, a5]

theorem rocStore6_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocStore6) :
    Meets w p f ((rocStore6Spec w).withCost fun _ _ => 55) := by
  sep_enter ⟨ptr, a0, a1, a2, a3, a4, a5, xs⟩ with hlen hpW hw6
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try wr_omega
  have hsp : Assn.list ptr [x0, x1, x2, x3, x4, x5] =
      (ptr ↦ x0) * (ptr + 1 ↦ x1) * (ptr + 2 ↦ x2) * (ptr + 3 ↦ x3) *
      (ptr + 4 ↦ x4) * (ptr + 5 ↦ x5) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  sep_apply hsp
  sep_run
  have hsp' : Assn.list ptr [a0, a1, a2, a3, a4, a5] =
      (ptr ↦ a0) * (ptr + 1 ↦ a1) * (ptr + 2 ↦ a2) * (ptr + 3 ↦ a3) *
      (ptr + 4 ↦ a4) * (ptr + 5 ↦ a5) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  rw [hsp']; sep_entail

/-- Return `max a b` in `O(1)` time. -/
wram_def rocMax2 (a, b) {
  if a < b {
    return b
  } else {
    return a
  }
}

def rocMax2Spec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (a, b) args => ⌜args = [a, b] ∧ a < 2 ^ w ∧ b < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun (a, b) args r => ⌜args = [a, b] ∧ r = max a b⌝

theorem rocMax2_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocMax2) :
    Meets w p f ((rocMax2Spec w).withCost fun _ _ => 25) := by
  sep_enter ⟨a, b⟩ with ha hb hw1
  sep_step with hab
  · sep_step
  · sep_step

/-- Stage 1 of runtime parameter setup: evaluate `m = rowsOrCliqueM h a`, `t = rowsOrCliqueT h`,
and `eMax = rocEMaxOf eBound m d'`, storing `[m, t, eMax]` into `outPtr[0..2]` and returning `hp3`. -/
wram_def rocComputeParams1 (evalMP evalTP evalEMaxP : ℕ) (h, a, d', outPtr, hp) {
  hp1 := evalMP(h, a, hp)
  m := mem[hp]
  hp2 := evalTP(h, hp1)
  t := mem[hp1]
  hp3 := evalEMaxP(m, d', hp2)
  eMax := mem[hp2]
  mem[outPtr] := m
  mem[outPtr + 1] := t
  mem[outPtr + 2] := eMax
  return hp3
}

/-- Budget for `rocComputeParams1`. -/
def rocParams1Bud (T_m : ℕ × ℕ → ℕ) (T_t : ℕ → ℕ)
    (T_e : ℕ × ℕ → ℕ) (h a d' : ℕ) : ℕ :=
  let m := rowsOrCliqueM h a
  T_m (h, a) + T_t h + T_e (m, d') + 120

/-- Specification of `rocComputeParams1`. -/
def rocComputeParams1Spec (w : ℕ) (eBound : ℕ × ℕ → ℕ)
    (T_m : ℕ × ℕ → ℕ) (T_t : ℕ → ℕ) (T_e : ℕ × ℕ → ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (h, a, d', outPtr, hp, r) args =>
    let bud := rocParams1Bud T_m T_t T_e h a d'
    ⌜args = [h, a, d', outPtr, hp] ∧
      outPtr + 3 < 2 ^ w ∧
      hp + bud + r < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.free outPtr 3 *
    Assn.free hp (bud + r) *
    $ (bud : ℤ)
  post := fun (h, a, d', outPtr, hp, r) args v =>
    let m := rowsOrCliqueM h a
    let t := rowsOrCliqueT h
    let eMax := rocEMaxOf eBound m d'
    let bud := rocParams1Bud T_m T_t T_e h a d'
    ⌜args = [h, a, d', outPtr, hp] ∧ hp ≤ v ∧ v ≤ hp + bud⌝ *
    Assn.list outPtr [m, t, eMax] *
    Assn.block hp (v - hp) *
    Assn.free v r

theorem rocComputeParams1_meets {w : ℕ} {p : Program} {f evalMP evalTP evalEMaxP : ℕ}
    {eBound : ℕ × ℕ → ℕ} {T_m : ℕ × ℕ → ℕ} {T_t : ℕ → ℕ} {T_e : ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocComputeParams1 evalMP evalTP evalEMaxP))
    (hm : Meets w p evalMP (partrecEval2Spec w (fun x => rowsOrCliqueM x.1 x.2) T_m))
    (ht : Meets w p evalTP (partrecEval1Spec w rowsOrCliqueT T_t))
    (he : Meets w p evalEMaxP (partrecEval2Spec w (fun x => rocEMaxOf eBound x.1 x.2) T_e)) :
    Meets w p f (rocComputeParams1Spec w eBound T_m T_t T_e) := by
  sep_enter ⟨h, a, d', outPtr, hp0, r⟩ with houtW hhpW hw4
  wr_set m := rowsOrCliqueM h a
  wr_set t := rowsOrCliqueT h
  wr_set eMax := rocEMaxOf eBound m d'
  wr_set bud := rocParams1Bud T_m T_t T_e h a d'
  have hbud_eq : bud = T_m (h, a) + T_t h + T_e (m, d') + 120 := rfl
  have hfree1 : Assn.free hp0 (bud + r) =
      Assn.free hp0 (T_m (h, a) + (T_t h + (T_e (m, d') + (120 + r)))) :=
    congrArg (Assn.free hp0) (by wr_omega)
  have hout3 : Assn.free outPtr 3 = (outPtr ↦ 0) * (outPtr + 1 ↦ 0) * (outPtr + 2 ↦ 0) := by
    simp only [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one, mul_assoc]
  sep_apply hfree1
  sep_apply hout3
  sep_step from (h, a, T_t h + (T_e (m, d') + (120 + r))) -- hp1 := evalMP(h, a, hp)
  sep_step -- m := mem[hp]
  sep_step from (h, T_e (m, d') + (120 + r)) -- hp2 := evalTP(h, hp1)
  sep_step -- t := mem[hp1]
  sep_step from (m, d', 120 + r) -- hp3 := evalEMaxP(m, d', hp2)
  sep_step -- eMax := mem[hp2]
  sep_step -- mem[outPtr] := m
  sep_step -- mem[outPtr + 1] := t
  sep_step -- mem[outPtr + 2] := eMax
  have hout_fold : (outPtr ↦ m) * (outPtr + 1 ↦ t) * (outPtr + 2 ↦ eMax) =
      Assn.list outPtr [m, t, eMax] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  have hblk : (hp0 ↦ m) * Assn.block (hp0 + 1) (hp1 - (hp0 + 1)) *
      ((hp1 ↦ t) * Assn.block (hp1 + 1) (hp2 - (hp1 + 1))) *
      ((hp2 ↦ eMax) * Assn.block (hp2 + 1) (hp3 - (hp2 + 1))) ≤
      Assn.block hp0 (hp3 - hp0) := by
    calc _ ≤ Assn.block hp0 (hp1 - hp0) * Assn.block hp1 (hp2 - hp1) *
          Assn.block hp2 (hp3 - hp2) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (pt_block_merge ‹_›) (pt_block_merge ‹_›)) (pt_block_merge ‹_›)
      _ = Assn.block hp0 (hp3 - hp0) := by
        rw [block_merge_pb (by wr_omega) (by wr_omega), block_merge_pb (by wr_omega) (by wr_omega)]
  have hdrop : Assn.free hp3 (120 + r) ≤ Assn.free hp3 r * Assn.gc := by
    rw [Nat.add_comm 120 r, Assn.free_add']
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
  sep_apply hout_fold
  sep_apply hblk
  sep_apply hdrop
  sep_step -- return hp3

/-- Stage 2 of runtime parameter setup: read `(m, t, eMax)` from `outPtr[0..2]`, compute
`p = t * t * max m (eMax + 1)`, call `orderP(h, p, hp3)` to get `q = apexGridOrder h p`, store
`p, q` into `outPtr[3..4]`, and return `hp4`. -/
wram_def rocComputeParams2 (max2P orderP : ℕ) (h, outPtr, hp3) {
  m := mem[outPtr]
  t := mem[outPtr + 1]
  eMax := mem[outPtr + 2]
  e1 := eMax + 1
  mx := max2P(m, e1)
  tt := t * t
  p := tt * mx
  hp4 := orderP(h, p, hp3)
  q := mem[hp3]
  mem[outPtr + 3] := p
  mem[outPtr + 4] := q
  return hp4
}

/-- Specification of `rocComputeParams2`. -/
def rocComputeParams2Spec (w : ℕ) (T_q : ℕ × ℕ → ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (h, m, t, eMax, outPtr, hp3, r) args =>
    let pVal := t * t * max m (eMax + 1)
    let bud := T_q (h, pVal) + pVal + 140
    ⌜args = [h, outPtr, hp3] ∧
      1 ≤ m ∧ 2 ≤ t ∧
      h < 2 ^ w ∧ outPtr + 5 < 2 ^ w ∧
      hp3 + bud + r < 2 ^ w ∧ 5 < 2 ^ w⌝ *
    Assn.list outPtr [m, t, eMax] *
    (outPtr + 3 ↦ 0) * (outPtr + 4 ↦ 0) *
    Assn.free hp3 (bud + r) *
    $ (bud : ℤ)
  post := fun (h, m, t, eMax, outPtr, hp3, r) args v =>
    let pVal := t * t * max m (eMax + 1)
    let qVal := apexGridOrder h pVal
    let bud := T_q (h, pVal) + pVal + 140
    ⌜args = [h, outPtr, hp3] ∧ hp3 ≤ v ∧ v ≤ hp3 + bud⌝ *
    Assn.list outPtr [m, t, eMax, pVal, qVal] *
    Assn.block hp3 (v - hp3) *
    Assn.free v r

theorem rocComputeParams2_meets {w : ℕ} {p : Program} {f max2P orderP : ℕ}
    {T_q : ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocComputeParams2 max2P orderP))
    (hmax : Meets w p max2P ((rocMax2Spec w).withCost fun _ _ => 25))
    (hord : Meets w p orderP (apexGridOrderSpec w T_q)) :
    Meets w p f (rocComputeParams2Spec w T_q) := by
  sep_enter ⟨h, m, t, eMax, outPtr, hp3, r⟩ with hm1 ht2 hhW houtW hhp3W hw5
  wr_set pVal := t * t * max m (eMax + 1)
  wr_set qVal := apexGridOrder h pVal
  wr_set bud := T_q (h, pVal) + pVal + 140
  have htt_le : t * t ≤ pVal := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hmx_le : max m (eMax + 1) ≤ pVal := Nat.le_mul_of_pos_left _ (by wr_nlinarith)
  have h3_split : Assn.list outPtr [m, t, eMax] =
      (outPtr ↦ m) * (outPtr + 1 ↦ t) * (outPtr + 2 ↦ eMax) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  have hfree_sp : Assn.free hp3 (bud + r) =
      Assn.free hp3 (T_q (h, pVal) + (pVal + 140 + r)) :=
    congrArg (Assn.free hp3) (by dsimp only [bud]; wr_omega)
  sep_apply h3_split
  sep_apply hfree_sp
  sep_step -- m
  sep_step -- t
  sep_step -- eMax
  sep_step -- e1
  sep_step from (m, eMax + 1) -- mx := max2P(m, e1)
  have hmx_eq : mx = max m (eMax + 1) := ‹_›
  subst hmx_eq
  sep_step -- tt
  sep_step -- p
  have hp_eq : p_1 = pVal := by dsimp only [pVal]; assumption
  subst hp_eq
  sep_step from (h, pVal, pVal + 140 + r) -- hp4 := orderP(h, p, hp3)
  sep_step -- q := mem[hp3]
  sep_step -- mem[outPtr + 3] := p
  sep_step -- mem[outPtr + 4] := q
  have hout_fold : (outPtr ↦ m) * (outPtr + 1 ↦ t) * (outPtr + 2 ↦ eMax) *
      (outPtr + 3 ↦ pVal) * (outPtr + 4 ↦ qVal) =
      Assn.list outPtr [m, t, eMax, pVal, qVal] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  have hblk := pt_block_merge (a := hp3) (b := hp4) (v := qVal) ‹_›
  have hdrop : Assn.free hp4 (pVal + 140 + r) ≤ Assn.free hp4 r * Assn.gc := by
    rw [Nat.add_comm (pVal + 140) r, Assn.free_add']
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
  sep_apply hout_fold
  sep_apply hblk
  sep_apply hdrop
  sep_step -- return hp4
  dsimp only [pVal] at *; wr_omega

/-- Full runtime parameter setup: computes `d' = max d h`, `m = rowsOrCliqueM h a`,
`t = rowsOrCliqueT h`, `eMax = rocEMaxOf eBound m d'`, `p = t * t * max m (eMax + 1)`, and
`q = apexGridOrder h p`, storing `[mode, h, a, d, d']` at `cfgPtr` and `[m, t, eMax, p, q]` at
`cfgPtr + 5`, and returning `hp4`. -/
wram_def rocComputeParams (max2P p1P p2P store5P : ℕ) (mode, h, a, d, cfgPtr, hp) {
  d' := max2P(d, h)
  hp3 := p1P(h, a, d', cfgPtr + 5, hp)
  hp4 := p2P(h, cfgPtr + 5, hp3)
  ign := store5P(cfgPtr, mode, h, a, d, d')
  return hp4
}

/-- Computable budget for `rocComputeParams`, depending only on `(h, a, d)`. -/
def rocComputeParamsBud (eBound : ℕ × ℕ → ℕ) (T_m : ℕ × ℕ → ℕ) (T_t : ℕ → ℕ)
    (T_e T_q : ℕ × ℕ → ℕ) (h a d : ℕ) : ℕ :=
  let d' := rowsOrCliqueD' d h
  let m := rowsOrCliqueM h a
  let eMax := rocEMaxOf eBound m d'
  let p := rocParamP h m eMax
  rocParams1Bud T_m T_t T_e h a d' + T_q (h, p) + p + 350

private lemma pb_comp_add {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x + g x) :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma pb_comp_sub {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x - g x) :=
  Primrec.nat_sub.to_comp.comp hf hg

private lemma computable_rocD'_triple :
    Computable (fun x : ℕ × ℕ × ℕ => rowsOrCliqueD' x.2.2 x.1) := by
  have heq : (fun x : ℕ × ℕ × ℕ => rowsOrCliqueD' x.2.2 x.1) =
      fun x => x.2.2 + (x.1 - x.2.2) := by funext x; unfold rowsOrCliqueD'; wr_omega
  rw [heq]
  have hfst : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have hd : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  exact pb_comp_add hd (pb_comp_sub hfst hd)

private lemma pb_comp_pair_fst_snd1 {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun x : ℕ × ℕ × ℕ => f (x.1, x.2.1)) := by
  have hfst : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have ha : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  exact hf.comp (Computable.pair hfst ha)

private lemma pb_comp_pair2 {f : ℕ → ℕ → ℕ} {g h : ℕ × ℕ × ℕ → ℕ}
    (hf : Computable (fun p : ℕ × ℕ => f p.1 p.2)) (hg : Computable g) (hh : Computable h) :
    Computable (fun x : ℕ × ℕ × ℕ => f (g x) (h x)) :=
  hf.comp (Computable.pair hg hh)

private lemma pb_comp_triple3 {f : ℕ → ℕ → ℕ → ℕ} {g h : ℕ × ℕ × ℕ → ℕ}
    (hf : Computable (fun p : ℕ × ℕ × ℕ => f p.1 p.2.1 p.2.2))
    (hg : Computable g) (hh : Computable h) :
    Computable (fun x : ℕ × ℕ × ℕ => f x.1 (g x) (h x)) := by
  have hfst : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  exact hf.comp (Computable.pair hfst (Computable.pair hg hh))

private lemma computable_rocM_triple :
    Computable (fun x : ℕ × ℕ × ℕ => rowsOrCliqueM x.1 x.2.1) :=
  pb_comp_pair_fst_snd1 computable_rowsOrCliqueM

private lemma computable_rocParams1Bud_triple {T_m : ℕ × ℕ → ℕ} {T_t : ℕ → ℕ}
    {T_e : ℕ × ℕ → ℕ} (hTm : Computable T_m) (hTt : Computable T_t) (hTe : Computable T_e) :
    Computable (fun x : ℕ × ℕ × ℕ =>
      rocParams1Bud T_m T_t T_e x.1 x.2.1 (rowsOrCliqueD' x.2.2 x.1)) := by
  have hfst : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have h1 : Computable (fun x : ℕ × ℕ × ℕ => T_m (x.1, x.2.1)) := pb_comp_pair_fst_snd1 hTm
  have h2 : Computable (fun x : ℕ × ℕ × ℕ => T_t x.1) := hTt.comp hfst
  have h3 : Computable (fun x : ℕ × ℕ × ℕ =>
      T_e (rowsOrCliqueM x.1 x.2.1, rowsOrCliqueD' x.2.2 x.1)) :=
    pb_comp_pair2 (f := fun a b => T_e (a, b)) hTe computable_rocM_triple computable_rocD'_triple
  have h12 : Computable (fun x : ℕ × ℕ × ℕ => T_m (x.1, x.2.1) + T_t x.1) := pb_comp_add h1 h2
  have h123 := pb_comp_add h12 h3
  exact pb_comp_add h123 (Computable.const 120)

private lemma computable_rocParamP_triple {eBound : ℕ × ℕ → ℕ} (heB : Computable eBound) :
    Computable (fun x : ℕ × ℕ × ℕ =>
      rocParamP x.1 (rowsOrCliqueM x.1 x.2.1)
        (rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1))) := by
  have heMax : Computable (fun x : ℕ × ℕ × ℕ =>
      rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1)) :=
    pb_comp_pair2 (computable_rocEMaxOf heB) computable_rocM_triple computable_rocD'_triple
  exact pb_comp_triple3 computable_rocParamP computable_rocM_triple heMax

theorem computable_rocComputeParamsBud {eBound : ℕ × ℕ → ℕ} {T_m : ℕ × ℕ → ℕ} {T_t : ℕ → ℕ}
    {T_e T_q : ℕ × ℕ → ℕ}
    (heB : Computable eBound) (hTm : Computable T_m) (hTt : Computable T_t)
    (hTe : Computable T_e) (hTq : Computable T_q) :
    Computable (fun x : ℕ × ℕ × ℕ => rocComputeParamsBud eBound T_m T_t T_e T_q x.1 x.2.1 x.2.2) := by
  have hfst : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have hp := computable_rocParamP_triple heB
  have h1 := computable_rocParams1Bud_triple hTm hTt hTe
  have h2 := hTq.comp (Computable.pair hfst hp)
  have h12 := pb_comp_add h1 h2
  have h123 := pb_comp_add h12 hp
  exact pb_comp_add h123 (Computable.const 350)

/-- Named input for `rocComputeParamsSpec`. -/
structure RocComputeParamsInput where
  mode : ℕ
  h : ℕ
  a : ℕ
  d : ℕ
  cfgPtr : ℕ
  hp : ℕ
  r : ℕ

/-- Bundled 10-word runtime configuration header at `cfgPtr` (`5 + 5` words). -/
def rocCfgAssn (eBound : ℕ × ℕ → ℕ) (cfgPtr mode h a d : ℕ) : Assn :=
  let d' := rowsOrCliqueD' d h
  let m := rowsOrCliqueM h a
  let t := rowsOrCliqueT h
  let eMax := rocEMaxOf eBound m d'
  let p := t * t * max m (eMax + 1)
  let q := apexGridOrder h p
  Assn.list cfgPtr [mode, h, a, d, d'] *
  Assn.list (cfgPtr + 5) [m, t, eMax, p, q]

/-- Specification of `rocComputeParams`. -/
def rocComputeParamsSpec (w : ℕ) (eBound : ℕ × ℕ → ℕ)
    (T_m : ℕ × ℕ → ℕ) (T_t : ℕ → ℕ) (T_e T_q : ℕ × ℕ → ℕ) :
    Spec RocComputeParamsInput where
  pre := fun inp args =>
    let bud := rocComputeParamsBud eBound T_m T_t T_e T_q inp.h inp.a inp.d
    ⌜args = [inp.mode, inp.h, inp.a, inp.d, inp.cfgPtr, inp.hp] ∧
      inp.mode < 2 ^ w ∧ inp.h < 2 ^ w ∧ inp.a < 2 ^ w ∧ inp.d < 2 ^ w ∧
      inp.cfgPtr + 10 < 2 ^ w ∧
      inp.hp + bud + inp.r < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    Assn.free inp.cfgPtr 10 *
    Assn.free inp.hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v =>
    let bud := rocComputeParamsBud eBound T_m T_t T_e T_q inp.h inp.a inp.d
    ⌜args = [inp.mode, inp.h, inp.a, inp.d, inp.cfgPtr, inp.hp] ∧
      inp.hp ≤ v ∧ v ≤ inp.hp + bud⌝ *
    rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.a inp.d *
    Assn.block inp.hp (v - inp.hp) *
    Assn.free v inp.r

theorem rocComputeParams_meets {w : ℕ} {p : Program} {f max2P p1P p2P store5P : ℕ}
    {eBound : ℕ × ℕ → ℕ} {T_m : ℕ × ℕ → ℕ} {T_t : ℕ → ℕ} {T_e T_q : ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocComputeParams max2P p1P p2P store5P))
    (hmax : Meets w p max2P ((rocMax2Spec w).withCost fun _ _ => 25))
    (hp1 : Meets w p p1P (rocComputeParams1Spec w eBound T_m T_t T_e))
    (hp2 : Meets w p p2P (rocComputeParams2Spec w T_q))
    (hst5 : Meets w p store5P ((rocStore5Spec w).withCost fun _ _ => 45)) :
    Meets w p f (rocComputeParamsSpec w eBound T_m T_t T_e T_q) := by
  sep_enter inp with hmodeW hhW haW hdW hcfgW hhpW hw6
  wr_set d' := rowsOrCliqueD' inp.d inp.h
  wr_set m := rowsOrCliqueM inp.h inp.a
  wr_set t := rowsOrCliqueT inp.h
  wr_set eMax := rocEMaxOf eBound m d'
  wr_set pVal := t * t * max m (eMax + 1)
  wr_set p1Bud := rocParams1Bud T_m T_t T_e inp.h inp.a d'
  wr_set p2Bud := T_q (inp.h, pVal) + pVal + 140
  wr_set bud := rocComputeParamsBud eBound T_m T_t T_e T_q inp.h inp.a inp.d
  have hpVal_eq : pVal = rocParamP inp.h m eMax := rfl
  have hbud_eq : bud = p1Bud + p2Bud + 210 := by
    unfold bud rocComputeParamsBud; dsimp only
    change p1Bud + T_q (inp.h, rocParamP inp.h m eMax) + rocParamP inp.h m eMax + 350 = p1Bud + p2Bud + 210
    rw [← hpVal_eq]; dsimp only [p2Bud]; wr_omega
  have ht_ge2 : 2 ≤ t := two_le_rowsOrCliqueT inp.h
  have hm_ge1 : 1 ≤ m := one_le_rowsOrCliqueM inp.h inp.a
  have hcfg_split : Assn.free inp.cfgPtr 10 =
      Assn.list inp.cfgPtr (List.replicate 5 0) *
      Assn.free (inp.cfgPtr + 5) 3 *
      (inp.cfgPtr + 8 ↦ 0) * (inp.cfgPtr + 9 ↦ 0) := by
    have hf1 : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    rw [show (10 : ℕ) = 5 + (3 + (1 + 1)) by wr_omega,
      Assn.free_add' inp.cfgPtr 5 _, Assn.free_add' (inp.cfgPtr + 5) 3 _,
      show inp.cfgPtr + 5 + 3 = inp.cfgPtr + 8 by wr_omega,
      Assn.free_add' (inp.cfgPtr + 8) 1 1, hf1, hf1,
      show inp.cfgPtr + 8 + 1 = inp.cfgPtr + 9 by wr_omega]
    simp only [mul_assoc]; rfl
  have hfree_split : Assn.free inp.hp (bud + inp.r) =
      Assn.free inp.hp (p1Bud + (p2Bud + (210 + inp.r))) :=
    congrArg (Assn.free inp.hp) (by wr_omega)
  sep_apply hcfg_split
  sep_apply hfree_split
  sep_step from (inp.d, inp.h) -- d' := max2P(d, h)
  have hd'_var : d'_1 = d' := ‹_›
  subst hd'_var
  sep_step from (inp.h, inp.a, d', inp.cfgPtr + 5, inp.hp, p2Bud + (210 + inp.r)) -- p1P
  have h8 : inp.cfgPtr + 5 + 3 = inp.cfgPtr + 8 := by wr_omega
  have h9 : inp.cfgPtr + 5 + 4 = inp.cfgPtr + 9 := by wr_omega
  rw [← h8, ← h9]
  sep_step from (inp.h, m, t, eMax, inp.cfgPtr + 5, hp3, 210 + inp.r) -- p2P
  sep_step from (inp.cfgPtr, inp.mode, inp.h, inp.a, inp.d, d', List.replicate 5 0) -- store5P
  have hcfg_fold : Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, d'] *
      Assn.list (inp.cfgPtr + 5) [m, t, eMax, pVal, apexGridOrder inp.h pVal] =
      rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.a inp.d := rfl
  have hblk := block_merge_pb (a := inp.hp) (b := hp3) (c := hp4) ‹_› ‹_›
  have hdrop : Assn.free hp4 (210 + inp.r) ≤ Assn.free hp4 inp.r * Assn.gc := by
    rw [Nat.add_comm 210 inp.r, Assn.free_add']
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
  sep_apply hcfg_fold
  sep_apply hblk
  sep_apply hdrop
  sep_step -- return hp4
  all_goals
    first
    | wr_omega
    | (have hbud_eq' : rocComputeParamsBud eBound T_m T_t T_e T_q inp.h inp.a inp.d = p1Bud + p2Bud + 210 := hbud_eq
       have hTq_eq : T_q (inp.h, t * t * max m (eMax + 1)) = T_q (inp.h, pVal) := rfl
       have hp_eq : rocParamP inp.h m eMax = pVal := rfl
       try rw [hTq_eq] at *
       try rw [hp_eq] at *
       dsimp only [p1Bud, p2Bud] at hbud_eq' ⊢
       wr_omega)

/-! ## Section 2: Summing child separator lengths (`rocSumChildSepLens`) and allocating child CSR (`rocBagAllocCh`) -/

/-- Sum separator lengths `∑_{i < deg} |seps (C[i])|` from global separator offset array `soPtr`. -/
wram_def rocSumChildSepLens (deg, cPtr, soPtr) {
  tot := 0
  for i in 0 .. deg {
    c := mem[cPtr + i]
    lo := mem[soPtr + c]
    hi := mem[soPtr + c + 1]
    tot := tot + (hi - lo)
  }
  return tot
}

/-- Cost of `rocSumChildSepLens`. -/
def rocSumChildSepLensCost (deg : ℕ) : ℕ := 60 * deg + 30

/-- Specification of `rocSumChildSepLens`. -/
def rocSumChildSepLensSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (k, seps, C, cPtr, soPtr) args =>
    let chF : ℕ → List ℕ := fun i => seps (C.getD i 0)
    ⌜args = [C.length, cPtr, soPtr] ∧
      (∀ c ∈ C, c < k) ∧
      start chF C.length < 2 ^ w ∧
      cPtr + C.length < 2 ^ w ∧
      soPtr + (k + 1) < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list cPtr C *
    Assn.list soPtr (offsets k seps) *
    $ (rocSumChildSepLensCost C.length : ℤ)
  post := fun (k, seps, C, cPtr, soPtr) args v =>
    let chF : ℕ → List ℕ := fun i => seps (C.getD i 0)
    ⌜args = [C.length, cPtr, soPtr] ∧ v = start chF C.length⌝ *
    Assn.list cPtr C *
    Assn.list soPtr (offsets k seps)

theorem rocSumChildSepLens_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocSumChildSepLens) :
    Meets w p f (rocSumChildSepLensSpec w) := by
  sep_enter ⟨k, seps, C, cPtr, soPtr⟩ with hClt htotW hcW hsoW hw1
  let chF : ℕ → List ℕ := fun i => seps (C.getD i 0)
  wr_set deg := C.length
  sep_step -- tot := 0
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[deg, cPtr, soPtr, start chF i, i, st.1, st.2.1, st.2.2],
     i ≤ deg,
     (50 * (deg - i) + 15 : ℤ),
     [Assn.list cPtr C, Assn.list soPtr (offsets k seps)]⟩) with ⟨c0, lo0, hi0⟩
  · wr_set c := C[i]'hhi
    have hc_lt : c < k := hClt c (List.getElem_mem hhi)
    have hch_i : chF i = seps c := by dsimp only [chF]; rw [List.getD_eq_getElem _ _ hhi]
    have hso_len : (offsets k seps).length = k + 1 := length_offsets k seps
    have hlo_get : (offsets k seps)[c]'(by wr_omega) = start seps c := by simp [offsets]
    have hhi_get : (offsets k seps)[c + 1]'(by wr_omega) = start seps (c + 1) := by simp [offsets]
    have hsucc_s : start seps (c + 1) = start seps c + (seps c).length := start_succ seps c
    have hsucc_c : start chF (i + 1) = start chF i + (seps c).length := by rw [start_succ, hch_i]
    have hmono : start chF (i + 1) ≤ start chF deg := start_mono chF (by wr_omega)
    sep_words
    sep_step -- c
    sep_step -- lo
    sep_step -- hi
    rw [hlo_1, hhi_1, hlo_get, hhi_get]
    sep_step -- tot := tot + (hi - lo)
    all_goals (dsimp only [chF, deg] at htotW hsucc_c hmono ⊢; wr_omega)
  · sep_step -- return tot
  · simp only [Nat.sub_zero]; unfold rocSumChildSepLensCost; wr_omega

/-- Allocate and populate bag `u`'s local child-separator CSR `(scOff, scVal)`, `basePtr`,
`chGPtrArr`, and 2-word summary `(J.n, totChM)` starting at `scOffPtr`, returning `st2 + 2`. -/
wram_def rocBagAllocCh (sumP copyChP compBasesP : ℕ)
    (bLen, deg, cPtr, soPtr, svPtr, allHPtrs, scOffPtr) {
  totSc := sumP(deg, cPtr, soPtr)
  scValPtr := scOffPtr + deg + 1
  ign := copyChP(deg, cPtr, soPtr, svPtr, scOffPtr, scValPtr)
  basePtr := scValPtr + totSc
  chGPtrArr := basePtr + deg
  st2 := chGPtrArr + deg
  mem[st2] := bLen
  ign := compBasesP(deg, cPtr, scOffPtr, allHPtrs, chGPtrArr, basePtr, st2)
  return st2 + 2
}

/-- Named input for `rocBagAllocChSpec`. -/
structure RocBagAllocChInput where
  k : ℕ
  bLen : ℕ
  seps : ℕ → List ℕ
  C : List ℕ
  chGraphs : List Graph
  allHPtrs : List ℕ
  cPtr : ℕ
  soPtr : ℕ
  svPtr : ℕ
  allHPtrArr : ℕ
  scOffPtr : ℕ

/-- Exact word space consumed by `rocBagAllocCh`. -/
def rocBagAllocChSpace (deg totSc : ℕ) : ℕ :=
  (deg + 1) + totSc + deg + deg + 2

/-- Cost of `rocBagAllocCh`. -/
def rocBagAllocChCost (deg totSc : ℕ) : ℕ :=
  rocSumChildSepLensCost deg + rocCopyChildSepsCost deg totSc + rocComputeChBasesCost deg + 120

/-- Specification of `rocBagAllocCh`. -/
def rocBagAllocChSpec (w : ℕ) : Spec RocBagAllocChInput where
  pre := fun inp args =>
    let deg := inp.C.length
    let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
    let chSeps := inp.C.map inp.seps
    let totSc := start chF deg
    let chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
    let sp := rocBagAllocChSpace deg totSc
    ⌜args = [inp.bLen, deg, inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr, inp.scOffPtr] ∧
      inp.chGraphs.length = deg ∧
      inp.allHPtrs.length = inp.k ∧
      (∀ c ∈ inp.C, c < inp.k) ∧
      (∀ i < deg, (chSeps.getD i []).length ≤ (inp.chGraphs.getD i ⟨0, []⟩).n) ∧
      (∀ i < deg, (chGPtrs.getD i 0) + (inp.chGraphs.getD i ⟨0, []⟩).encode.length < 2 ^ w) ∧
      rocChBaseAt inp.bLen chSeps inp.chGraphs deg < 2 ^ w ∧
      rocChEdgeSum inp.chGraphs deg < 2 ^ w ∧
      inp.bLen < 2 ^ w ∧
      inp.cPtr + deg < 2 ^ w ∧
      inp.soPtr + (inp.k + 1) < 2 ^ w ∧
      inp.svPtr + start inp.seps inp.k < 2 ^ w ∧
      inp.allHPtrArr + inp.k < 2 ^ w ∧
      inp.scOffPtr + sp < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list inp.cPtr inp.C *
    Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
    Assn.list inp.allHPtrArr inp.allHPtrs *
    ((List.range deg).map fun i =>
      Assn.list (chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.free inp.scOffPtr sp *
    $ (rocBagAllocChCost deg totSc : ℤ)
  post := fun inp args v =>
    let deg := inp.C.length
    let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
    let chSeps := inp.C.map inp.seps
    let totSc := start chF deg
    let chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
    let scValPtr := inp.scOffPtr + deg + 1
    let basePtr := scValPtr + totSc
    let chGPtrArr := basePtr + deg
    let st2 := chGPtrArr + deg
    ⌜args = [inp.bLen, deg, inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr, inp.scOffPtr] ∧
      v = st2 + 2⌝ *
    Assn.list inp.cPtr inp.C *
    Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
    Assn.list inp.allHPtrArr inp.allHPtrs *
    ((List.range deg).map fun i =>
      Assn.list (chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.adj inp.scOffPtr scValPtr deg (fun i => chSeps.getD i []) *
    Assn.list basePtr (rocChBases inp.bLen chSeps inp.chGraphs) *
    Assn.list chGPtrArr chGPtrs *
    (st2 ↦ rocChBaseAt inp.bLen chSeps inp.chGraphs deg) *
    (st2 + 1 ↦ rocChEdgeSum inp.chGraphs deg)

theorem rocBagAllocCh_meets {w : ℕ} {p : Program} {f sumP copyChP compBasesP : ℕ}
    (hp : p.procs[f]? = some (rocBagAllocCh sumP copyChP compBasesP))
    (hsum : Meets w p sumP (rocSumChildSepLensSpec w))
    (hcopy : Meets w p copyChP (rocCopyChildSepsSpec w))
    (hcomp : Meets w p compBasesP (rocComputeChBasesSpec w)) :
    Meets w p f (rocBagAllocChSpec w) := by
  sep_enter inp with hcgLen halLen hClt hscLe hchGW hjnW htmW hbW hcW hsoW hsvW halW hscW hw2
  wr_set deg := inp.C.length
  let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
  wr_set chSeps := inp.C.map inp.seps
  wr_set totSc := start chF deg
  wr_set chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
  wr_set scValPtr := inp.scOffPtr + deg + 1
  wr_set basePtr := scValPtr + totSc
  wr_set chGPtrArr := basePtr + deg
  wr_set st2 := chGPtrArr + deg
  have hchF_eq : ∀ i < deg, chSeps.getD i [] = chF i := fun i hi => by
    dsimp only [chSeps, chF]
    rw [List.getD_eq_getElem _ _ (by simp; exact hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  have hadj_eq_chF : Assn.adj inp.scOffPtr scValPtr deg chF =
      Assn.adj inp.scOffPtr scValPtr deg (fun i => chSeps.getD i []) := by
    rw [← adj_eq, ← adj_eq]
    have hs : ∀ i ≤ deg, start chF i = start (fun j => chSeps.getD j []) i := by
      intro i hi; induction i with
      | zero => rfl
      | succ i ih => rw [start_succ, start_succ, ih (by wr_omega), hchF_eq i (by wr_omega)]
    have hoff : offsets deg chF = offsets deg (fun j => chSeps.getD j []) := by
      unfold offsets; apply List.map_congr_left; intro i hi
      exact hs i (by simp at hi; wr_omega)
    have htarg : targets deg chF = targets deg (fun j => chSeps.getD j []) := by
      unfold targets; apply List.flatMap_congr; intro i hi
      exact (hchF_eq i (List.mem_range.mp hi)).symm
    rw [hoff, htarg]
  have hfree_split : Assn.free inp.scOffPtr (rocBagAllocChSpace deg totSc) =
      Assn.free inp.scOffPtr (deg + 1) *
      Assn.free scValPtr totSc *
      Assn.free basePtr deg *
      Assn.free chGPtrArr deg *
      (st2 ↦ 0) * (st2 + 1 ↦ 0) := by
    have hf1 : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    have hsp : rocBagAllocChSpace deg totSc = (deg + 1) + (totSc + (deg + (deg + (1 + 1)))) := by
      unfold rocBagAllocChSpace; wr_omega
    rw [hsp, Assn.free_add' inp.scOffPtr (deg + 1) _,
      show inp.scOffPtr + (deg + 1) = scValPtr by dsimp only [scValPtr]; wr_omega,
      Assn.free_add' scValPtr totSc _,
      show scValPtr + totSc = basePtr by rfl,
      Assn.free_add' basePtr deg _,
      show basePtr + deg = chGPtrArr by rfl,
      Assn.free_add' chGPtrArr deg _,
      show chGPtrArr + deg = st2 by rfl,
      Assn.free_add' st2 1 1, hf1, hf1]
    simp only [mul_assoc]
  have htot_lt : start (fun i => inp.seps (inp.C.getD i 0)) deg < 2 ^ w := by
    unfold rocBagAllocChSpace at hscW; dsimp only [totSc, chF] at hscW; wr_omega
  sep_apply hfree_split
  sep_apply (adj_eq inp.soPtr inp.svPtr inp.k inp.seps).symm
  sep_step from (inp.k, inp.seps, inp.C, inp.cPtr, inp.soPtr) -- totSc := sumP(...)
  have htotSc_eq : totSc_1 = totSc := ‹_›
  subst htotSc_eq
  sep_apply (adj_eq inp.soPtr inp.svPtr inp.k inp.seps)
  sep_step -- scValPtr := scOffPtr + deg + 1
  have hscv_eq : scValPtr_1 = scValPtr := by dsimp only [scValPtr]; wr_omega
  subst hscv_eq
  sep_step from ⟨inp.k, inp.seps, inp.C, inp.cPtr, inp.soPtr, inp.svPtr,
    inp.scOffPtr, scValPtr, totSc⟩ -- copyChP
  rw [Nat.sub_self, Assn.free_zero]
  sep_step -- basePtr
  sep_step -- chGPtrArr
  sep_step -- st2
  have hign_eq : ign = totSc := ‹_›
  have hchg_eq : chGPtrArr_1 = chGPtrArr := by
    dsimp only [chGPtrArr, basePtr] at *; wr_omega
  subst hchg_eq
  sep_step -- mem[st2] := bLen
  sep_apply hadj_eq_chF
  sep_apply (adj_eq inp.scOffPtr scValPtr deg (fun i => chSeps.getD i [])).symm
  sep_step from ⟨inp.k, inp.bLen, inp.C, chSeps, inp.chGraphs, inp.allHPtrs,
    inp.cPtr, inp.scOffPtr, inp.allHPtrArr, chGPtrArr, basePtr, st2, 0⟩ -- compBasesP
  sep_apply (adj_eq inp.scOffPtr scValPtr deg (fun i => chSeps.getD i []))
  sep_step -- return st2 + 2
  all_goals
    dsimp only [deg, chF, chSeps, totSc, chGPtrs, scValPtr, basePtr, chGPtrArr, st2] at *
    try unfold rocBagAllocChCost rocBagAllocChSpace at *
    try simp only [List.length_map]
    try wr_omega

/-! ## Section 3: Stage A — Bag Assembly (`rocBagAssembleStage`) -/

/-- Stage A part 1: allocate child CSR + `basePtr` + `chGPtrArr` + `st2` via `allocChP` and store
the remaining 7 descriptor words at `descPtr + 6..descPtr + 12` via `store7P`, returning `sRenPtr`. -/
wram_def rocBagAssemblePrep (allocChP store7P : ℕ)
    (descPtr, deg, cPtr, soPtr, svPtr, allHPtrs) {
  bLen := mem[descPtr]
  sLen := mem[descPtr + 4]
  scOffPtr := descPtr + 13
  sRenPtr := allocChP(bLen, deg, cPtr, soPtr, svPtr, allHPtrs, scOffPtr)
  st2 := sRenPtr - 2
  chGPtrArr := st2 - deg
  basePtr := chGPtrArr - deg
  scValPtr := scOffPtr + deg + 1
  jPtr := sRenPtr + sLen
  ign := store7P(descPtr + 6, deg, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, 0)
  return sRenPtr
}

/-- Stage A of processing one bag `u`: call `rocBagAssemblePrep` (`prepP`), read `(jn, totChM)`
from `sRenPtr - 2..sRenPtr - 1`, and call `rocAssembleBag` (`asmP`), returning `hp1`. -/
wram_def rocBagAssembleStage (prepP asmP : ℕ)
    (gPtr, descPtr, deg, cPtr, soPtr, svPtr, allHPtrs, posBuf) {
  sRenPtr := prepP(descPtr, deg, cPtr, soPtr, svPtr, allHPtrs)
  st2 := sRenPtr - 2
  jn := mem[st2]
  totChM := mem[st2 + 1]
  hp1 := asmP(gPtr, descPtr, posBuf, sRenPtr, jn, totChM)
  return hp1
}

/-- Named input for `rocBagAssembleStageSpec`. -/
structure RocBagAssembleStageInput where
  G : Graph
  k : ℕ
  B : List ℕ
  hB_nd : B.Nodup
  ownedE : List ℕ
  S : List ℕ
  seps : ℕ → List ℕ
  C : List ℕ
  chGraphs : List Graph
  allHPtrs : List ℕ
  gPtr : ℕ
  descPtr : ℕ
  bPtr : ℕ
  oePtr : ℕ
  sPtr : ℕ
  cPtr : ℕ
  soPtr : ℕ
  svPtr : ℕ
  allHPtrArr : ℕ
  posBuf : ℕ

/-- Word space used by `rocBagAssembleStage` starting at `descPtr + 6` (after the 6 words written
at `descPtr..descPtr+5`), up to `hp1 = jPtr + J.encode.length`. -/
def rocBagAssembleStageTailSpace (deg totSc sLen jEncLen : ℕ) : ℕ :=
  7 + rocBagAllocChSpace deg totSc + sLen + jEncLen

/-- Cost of `rocBagAssembleStage`. -/
def rocBagAssembleStageCost (bLen oeLen sLen deg totSc totChM : ℕ) : ℕ :=
  rocBagAllocChCost deg totSc + rocAssembleBagCost bLen oeLen sLen deg totSc totChM + 220

/-- Bundled assembled-bag descriptor body (everything owned by bag `u` right after Stage A,
ready for Stage B, Stage C, and later `bagDescAssn` assembly). -/
def rocBagStageABody (G : Graph) (B ownedE S : List ℕ) (chSeps : List (List ℕ))
    (chGraphs : List Graph) (chGPtrs : List ℕ)
    (descPtr bPtr oePtr sPtr scOffPtr scValPtr basePtr chGPtrArr jPtr sRenPtr : ℕ)
    (tblPtr0 : ℕ) : Assn :=
  let deg := chGraphs.length
  let J := rocAssembledGraph G B ownedE chSeps chGraphs
  Assn.list descPtr [B.length, bPtr, ownedE.length, oePtr, S.length, sPtr,
    deg, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, tblPtr0] *
  Assn.adj scOffPtr scValPtr deg (fun i => (chSeps.getD i []).map B.idxOf) *
  Assn.list basePtr (rocChBases B.length chSeps chGraphs) *
  Assn.list chGPtrArr chGPtrs *
  ((List.range deg).map fun i =>
    Assn.list (chGPtrs.getD i 0) (chGraphs.getD i ⟨0, []⟩).encode).prod *
  Assn.block (chGPtrArr + deg) 2 *
  Assn.list sRenPtr (S.map fun x => B.idxOf x) *
  Assn.list jPtr J.encode

/-- Specification of `rocBagAssembleStage`. -/
def rocBagAssembleStageSpec (w : ℕ) : Spec RocBagAssembleStageInput where
  pre := fun inp args =>
    let deg := inp.C.length
    let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
    let chSeps := inp.C.map inp.seps
    let totSc := start chF deg
    let chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
    let J := rocAssembledGraph inp.G inp.B inp.ownedE chSeps inp.chGraphs
    let totChM := rocChEdgeSum inp.chGraphs deg
    let tailSp := rocBagAssembleStageTailSpace deg totSc inp.S.length J.encode.length
    ⌜args = [inp.gPtr, inp.descPtr, deg, inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr, inp.posBuf] ∧
      inp.chGraphs.length = deg ∧
      inp.allHPtrs.length = inp.k ∧
      (∀ c ∈ inp.C, c < inp.k) ∧
      (∀ v ∈ inp.B, v < inp.G.n) ∧
      (∀ v ∈ inp.S, v ∈ inp.B) ∧
      (∀ eid ∈ inp.ownedE, eid < inp.G.m ∧
        (inp.G.edges.getD eid (0, 0)).1 ∈ inp.B ∧ (inp.G.edges.getD eid (0, 0)).2 ∈ inp.B) ∧
      (∀ sc ∈ chSeps, ∀ v ∈ sc, v ∈ inp.B) ∧
      (∀ i < deg, (inp.chGraphs.getD i ⟨0, []⟩).IsValid) ∧
      (∀ i < deg, (chSeps.getD i []).length ≤ (inp.chGraphs.getD i ⟨0, []⟩).n) ∧
      (∀ i < deg, (chGPtrs.getD i 0) + (inp.chGraphs.getD i ⟨0, []⟩).encode.length < 2 ^ w) ∧
      J.n < 2 ^ w ∧ totChM < 2 ^ w ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.bPtr + inp.B.length < 2 ^ w ∧
      inp.oePtr + inp.ownedE.length < 2 ^ w ∧
      inp.sPtr + inp.S.length < 2 ^ w ∧
      inp.cPtr + deg < 2 ^ w ∧
      inp.soPtr + (inp.k + 1) < 2 ^ w ∧
      inp.svPtr + start inp.seps inp.k < 2 ^ w ∧
      inp.allHPtrArr + inp.k < 2 ^ w ∧
      inp.posBuf + inp.G.n < 2 ^ w ∧
      inp.descPtr + 6 + tailSp < 2 ^ w ∧ 13 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.bPtr inp.B *
    Assn.list inp.oePtr inp.ownedE *
    Assn.list inp.sPtr inp.S *
    Assn.list inp.cPtr inp.C *
    Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
    Assn.list inp.allHPtrArr inp.allHPtrs *
    ((List.range deg).map fun i =>
      Assn.list (chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list inp.posBuf (List.replicate inp.G.n 0) *
    Assn.list inp.descPtr [inp.B.length, inp.bPtr, inp.ownedE.length, inp.oePtr, inp.S.length, inp.sPtr] *
    Assn.free (inp.descPtr + 6) tailSp *
    $ (rocBagAssembleStageCost inp.B.length inp.ownedE.length inp.S.length deg totSc totChM : ℤ)
  post := fun inp args v =>
    let deg := inp.C.length
    let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
    let chSeps := inp.C.map inp.seps
    let totSc := start chF deg
    let chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
    let J := rocAssembledGraph inp.G inp.B inp.ownedE chSeps inp.chGraphs
    let scOffPtr := inp.descPtr + 13
    let scValPtr := scOffPtr + deg + 1
    let basePtr := scValPtr + totSc
    let chGPtrArr := basePtr + deg
    let sRenPtr := chGPtrArr + deg + 2
    let jPtr := sRenPtr + inp.S.length
    ⌜args = [inp.gPtr, inp.descPtr, deg, inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr, inp.posBuf] ∧
      v = jPtr + J.encode.length⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.bPtr inp.B *
    Assn.list inp.oePtr inp.ownedE *
    Assn.list inp.sPtr inp.S *
    Assn.list inp.cPtr inp.C *
    Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
    Assn.list inp.allHPtrArr inp.allHPtrs *
    Assn.list inp.posBuf (List.replicate inp.G.n 0) *
    rocBagStageABody inp.G inp.B inp.ownedE inp.S chSeps inp.chGraphs chGPtrs
      inp.descPtr inp.bPtr inp.oePtr inp.sPtr scOffPtr scValPtr basePtr chGPtrArr jPtr sRenPtr 0

@[irreducible] private def rocOpaque (A : Assn) : Assn := A

private lemma rocOpaque_eq (A : Assn) : A = rocOpaque A := by
  unfold rocOpaque; rfl

structure RocBagAssemblePrepInput where
  k : ℕ
  bLen : ℕ
  bPtr : ℕ
  oeLen : ℕ
  oePtr : ℕ
  sLen : ℕ
  sPtr : ℕ
  seps : ℕ → List ℕ
  C : List ℕ
  chGraphs : List Graph
  allHPtrs : List ℕ
  descPtr : ℕ
  cPtr : ℕ
  soPtr : ℕ
  svPtr : ℕ
  allHPtrArr : ℕ

def rocBagAssemblePrepCost (deg totSc : ℕ) : ℕ :=
  rocBagAllocChCost deg totSc + 160

def rocBagAssemblePrepSpec (w : ℕ) : Spec RocBagAssemblePrepInput where
  pre := fun inp args =>
    let deg := inp.C.length
    let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
    let chSeps := inp.C.map inp.seps
    let totSc := start chF deg
    let chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
    let jn := rocChBaseAt inp.bLen chSeps inp.chGraphs deg
    let totChM := rocChEdgeSum inp.chGraphs deg
    let scOffPtr := inp.descPtr + 13
    let sRenPtr := scOffPtr + rocBagAllocChSpace deg totSc
    ⌜args = [inp.descPtr, deg, inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr] ∧
      inp.chGraphs.length = deg ∧ inp.allHPtrs.length = inp.k ∧
      (∀ c ∈ inp.C, c < inp.k) ∧
      (∀ i < deg, (chSeps.getD i []).length ≤ (inp.chGraphs.getD i ⟨0, []⟩).n) ∧
      (∀ i < deg, (chGPtrs.getD i 0) + (inp.chGraphs.getD i ⟨0, []⟩).encode.length < 2 ^ w) ∧
      jn < 2 ^ w ∧ totChM < 2 ^ w ∧
      inp.bLen < 2 ^ w ∧ inp.sLen < 2 ^ w ∧
      inp.cPtr + deg < 2 ^ w ∧
      inp.soPtr + (inp.k + 1) < 2 ^ w ∧
      inp.svPtr + start inp.seps inp.k < 2 ^ w ∧
      inp.allHPtrArr + inp.k < 2 ^ w ∧
      sRenPtr + inp.sLen < 2 ^ w ∧ 13 < 2 ^ w⌝ *
    Assn.list inp.cPtr inp.C *
    Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
    Assn.list inp.allHPtrArr inp.allHPtrs *
    ((List.range deg).map fun i =>
      Assn.list (chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list inp.descPtr [inp.bLen, inp.bPtr, inp.oeLen, inp.oePtr, inp.sLen, inp.sPtr] *
    Assn.free (inp.descPtr + 6) (7 + rocBagAllocChSpace deg totSc) *
    $ (rocBagAssemblePrepCost deg totSc : ℤ)
  post := fun inp args v =>
    let deg := inp.C.length
    let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
    let chSeps := inp.C.map inp.seps
    let totSc := start chF deg
    let chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
    let jn := rocChBaseAt inp.bLen chSeps inp.chGraphs deg
    let totChM := rocChEdgeSum inp.chGraphs deg
    let scOffPtr := inp.descPtr + 13
    let scValPtr := scOffPtr + deg + 1
    let basePtr := scValPtr + totSc
    let chGPtrArr := basePtr + deg
    let st2 := chGPtrArr + deg
    let sRenPtr := st2 + 2
    let jPtr := sRenPtr + inp.sLen
    ⌜args = [inp.descPtr, deg, inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr] ∧
      v = sRenPtr⌝ *
    Assn.list inp.cPtr inp.C *
    Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
    Assn.list inp.allHPtrArr inp.allHPtrs *
    ((List.range inp.chGraphs.length).map fun i =>
      Assn.list (chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list inp.descPtr [inp.bLen, inp.bPtr, inp.oeLen, inp.oePtr, inp.sLen, inp.sPtr,
      inp.chGraphs.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, 0] *
    Assn.adj scOffPtr scValPtr inp.chGraphs.length (fun i => chSeps.getD i []) *
    Assn.list basePtr (rocChBases inp.bLen chSeps inp.chGraphs) *
    Assn.list chGPtrArr chGPtrs *
    (st2 ↦ jn) * (st2 + 1 ↦ totChM)

private lemma rocStageAPrep_re (C A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 : Assn) :
    C * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * (A9 * A10))))))))) =
    A2 * A3 * A4 * A5 * A1 * A6 * A7 * A8 * A9 * A10 * C := by ac_rfl

theorem rocBagAssemblePrep_meets {w : ℕ} {p : Program} {f allocChP store7P : ℕ}
    (hp : p.procs[f]? = some (rocBagAssemblePrep allocChP store7P))
    (halloc : Meets w p allocChP (rocBagAllocChSpec w))
    (hst7 : Meets w p store7P ((rocStore7Spec w).withCost fun _ _ => 60)) :
    Meets w p f (rocBagAssemblePrepSpec w) := by
  sep_enter inp with hcgLen halLen hClt hscLe hchGW hjnW htmW hbW hsW hcW hsoW hsvW halW hsRenW hw13
  wr_set deg := inp.C.length
  let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
  wr_set chSeps := inp.C.map inp.seps
  wr_set totSc := start chF deg
  wr_set chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
  wr_set scOffPtr := inp.descPtr + 13
  wr_set scValPtr := scOffPtr + deg + 1
  wr_set basePtr := scValPtr + totSc
  wr_set chGPtrArr := basePtr + deg
  wr_set st2 := chGPtrArr + deg
  wr_set sRenPtr := st2 + 2
  wr_set jPtr := sRenPtr + inp.sLen
  have hfree_split :
      Assn.free (inp.descPtr + 6) (7 + rocBagAllocChSpace deg totSc) =
      Assn.list (inp.descPtr + 6) (List.replicate 7 0) *
      Assn.free scOffPtr (rocBagAllocChSpace deg totSc) := by
    have h1 : inp.descPtr + 6 + 7 = scOffPtr := by
      change inp.descPtr + 6 + 7 = inp.descPtr + 13; wr_omega
    rw [Assn.free_add' (inp.descPtr + 6) 7 _, h1]; rfl
  have hdesc13W : inp.descPtr + 13 < 2 ^ w := by
    unfold rocBagAllocChSpace at hsRenW; dsimp only [scOffPtr] at hsRenW ⊢; wr_omega
  have hscOffW : scOffPtr + rocBagAllocChSpace deg totSc < 2 ^ w := by
    dsimp only [scOffPtr] at hsRenW ⊢; wr_omega
  have hsRenW' : sRenPtr + inp.sLen < 2 ^ w := by
    unfold rocBagAllocChSpace at hsRenW
    dsimp only [sRenPtr, st2, chGPtrArr, basePtr, scValPtr] at *; wr_omega
  sep_apply hfree_split
  sep_step -- bLen
  sep_step -- sLen
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbLen hsLen
  subst bLen sLen
  sep_step -- scOffPtr
  have hscOff_eq : scOffPtr_1 = scOffPtr := ‹_›
  subst hscOff_eq
  sep_step from ⟨inp.k, inp.bLen, inp.seps, inp.C, inp.chGraphs, inp.allHPtrs,
    inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr, scOffPtr⟩ -- allocChP
  have hsRen_eq : sRenPtr_1 = sRenPtr := by
    dsimp only [sRenPtr, st2, chGPtrArr, basePtr, scValPtr, totSc, chF, deg] at hsRenPtr_1 ⊢
    wr_omega
  subst hsRen_eq
  sep_step -- st2
  have hst2_eq : sRenPtr - 2 = st2 := by dsimp only [sRenPtr]; wr_omega
  rw [hst2_eq]
  sep_step -- chGPtrArr
  sep_step -- basePtr
  sep_step -- scValPtr
  sep_step -- jPtr
  have hchG_eq : st2 - deg = chGPtrArr := by dsimp only [st2]; wr_omega
  have hbase_var : basePtr_1 = basePtr := by
    dsimp only [chGPtrArr, st2] at hbasePtr_1 ⊢; wr_omega
  have hscv_eq : scValPtr_1 = scValPtr := by dsimp only [scValPtr]; wr_omega
  have hj_eq : jPtr_1 = jPtr := by dsimp only [jPtr]; wr_omega
  rw [hchG_eq]
  subst hbase_var hscv_eq hj_eq
  sep_step from (inp.descPtr + 6, deg, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, 0,
    List.replicate 7 0) -- store7P
  have hdesc_join :
      Assn.list inp.descPtr [inp.bLen, inp.bPtr, inp.oeLen, inp.oePtr, inp.sLen, inp.sPtr] *
      Assn.list (inp.descPtr + 6) [deg, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, 0] =
      Assn.list inp.descPtr [inp.bLen, inp.bPtr, inp.oeLen, inp.oePtr, inp.sLen, inp.sPtr,
        inp.chGraphs.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, 0] := by
    have hlen6 : (6 : ℕ) = [inp.bLen, inp.bPtr, inp.oeLen, inp.oePtr, inp.sLen, inp.sPtr].length := rfl
    rw [hlen6, ← Assn.list_append, hcgLen]; rfl
  have hadj_len :
      Assn.adj scOffPtr scValPtr deg (fun i => chSeps.getD i []) =
      Assn.adj scOffPtr scValPtr inp.chGraphs.length (fun i => chSeps.getD i []) := by
    rw [hcgLen]
  have hchg_len :
      ((List.range deg).map fun i =>
        Assn.list (chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod =
      ((List.range inp.chGraphs.length).map fun i =>
        Assn.list (chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod := by
    rw [hcgLen]
  sep_apply hdesc_join
  sep_apply hadj_len
  sep_apply hchg_len
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, Outcome.value, rocBagAssemblePrepSpec, Expr.size]
  rw [show [inp.descPtr, deg, inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr,
    inp.bLen, inp.sLen, scOffPtr, sRenPtr, st2, chGPtrArr, basePtr, scValPtr, jPtr, 0].getD 9 0 = sRenPtr from rfl]
  rw [pure_eq_one_pb (⟨rfl, rfl⟩ :
      [inp.descPtr, deg, inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr] =
      [inp.descPtr, inp.C.length, inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr] ∧
      sRenPtr = sRenPtr), one_mul]
  have hcred : 0 ≤ (rocBagAssemblePrepCost deg totSc : ℤ) -
      (rocBagAllocChCost deg totSc : ℤ) - 140 := by
    unfold rocBagAssemblePrepCost; wr_omega
  refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
    dsimp only [deg, totSc, chF] at hcred ⊢; wr_omega)) le_rfl).trans (le_of_eq ?_)
  simp only [List.prod_cons, List.prod_nil, mul_one]
  exact rocStageAPrep_re _ _ _ _ _ _ _ _ _ _ _

private lemma rocStageA_re (C A1 A2 A3 A4 A5 A6 A7 A8 A9 : Assn) :
    C * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * A9)))))))) =
    A5 * A6 * A7 * A8 * A1 * A2 * A3 * A9 * A4 * C := by ac_rfl

theorem rocBagAssembleStage_meets {w : ℕ} {p : Program} {f prepP asmP : ℕ}
    (hp : p.procs[f]? = some (rocBagAssembleStage prepP asmP))
    (hprep : Meets w p prepP (rocBagAssemblePrepSpec w))
    (hasm : Meets w p asmP (rocAssembleBagSpec w)) :
    Meets w p f (rocBagAssembleStageSpec w) := by
  sep_enter inp with hcgLen halLen hClt hBlt hSsub hOE hscSub hchVal hscLe hchGW
    hjnW htmW hgW hbW hoeW hsW hcW hsoW hsvW halW hpW hdW hw7
  wr_set deg := inp.C.length
  let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
  wr_set chSeps := inp.C.map inp.seps
  wr_set totSc := start chF deg
  wr_set chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
  wr_set J := rocAssembledGraph inp.G inp.B inp.ownedE chSeps inp.chGraphs
  wr_set totChM := rocChEdgeSum inp.chGraphs deg
  wr_set scOffPtr := inp.descPtr + 13
  wr_set scValPtr := scOffPtr + deg + 1
  wr_set basePtr := scValPtr + totSc
  wr_set chGPtrArr := basePtr + deg
  wr_set st2 := chGPtrArr + deg
  wr_set sRenPtr := st2 + 2
  wr_set jPtr := sRenPtr + inp.S.length
  have hJn_eq : J.n = rocChBaseAt inp.B.length chSeps inp.chGraphs deg := by
    dsimp only [J, rocAssembledGraph]; rw [hcgLen]
  have hfree_split :
      Assn.free (inp.descPtr + 6) (rocBagAssembleStageTailSpace deg totSc inp.S.length J.encode.length) =
      Assn.free (inp.descPtr + 6) (7 + rocBagAllocChSpace deg totSc) *
      Assn.free sRenPtr inp.S.length *
      Assn.free jPtr J.encode.length := by
    have hsp : rocBagAssembleStageTailSpace deg totSc inp.S.length J.encode.length =
        (7 + rocBagAllocChSpace deg totSc) + (inp.S.length + J.encode.length) := by
      unfold rocBagAssembleStageTailSpace; wr_omega
    have h1 : inp.descPtr + 6 + (7 + rocBagAllocChSpace deg totSc) = sRenPtr := by
      unfold rocBagAllocChSpace; dsimp only [sRenPtr, st2, chGPtrArr, basePtr, scValPtr, scOffPtr]; wr_omega
    rw [hsp, Assn.free_add' (inp.descPtr + 6) (7 + rocBagAllocChSpace deg totSc) _, h1,
      Assn.free_add' sRenPtr inp.S.length _]
    simp only [mul_assoc]; rfl
  have hsRenW : scOffPtr + rocBagAllocChSpace deg totSc + inp.S.length < 2 ^ w := by
    unfold rocBagAssembleStageTailSpace at hdW; dsimp only [scOffPtr]; wr_omega
  have hctx_op :
      Assn.list inp.gPtr inp.G.encode * Assn.list inp.bPtr inp.B *
      Assn.list inp.oePtr inp.ownedE * Assn.list inp.sPtr inp.S *
      Assn.list inp.posBuf (List.replicate inp.G.n 0) *
      Assn.free sRenPtr inp.S.length * Assn.free jPtr J.encode.length =
      rocOpaque (Assn.list inp.gPtr inp.G.encode * Assn.list inp.bPtr inp.B *
        Assn.list inp.oePtr inp.ownedE * Assn.list inp.sPtr inp.S *
        Assn.list inp.posBuf (List.replicate inp.G.n 0) *
        Assn.free sRenPtr inp.S.length * Assn.free jPtr J.encode.length) := rocOpaque_eq _
  sep_apply hfree_split
  sep_apply hctx_op
  sep_step from ⟨inp.k, inp.B.length, inp.bPtr, inp.ownedE.length, inp.oePtr, inp.S.length, inp.sPtr,
    inp.seps, inp.C, inp.chGraphs, inp.allHPtrs, inp.descPtr, inp.cPtr, inp.soPtr, inp.svPtr,
    inp.allHPtrArr⟩ -- prepP
  · have hsRen_eq : sRenPtr_1 = sRenPtr := ‹_›
    subst hsRen_eq
    sep_step -- st2
    have hst2_eq : sRenPtr - 2 = st2 := by dsimp only [sRenPtr]; wr_omega
    rw [hst2_eq]
    sep_step -- jn
    sep_step -- totChM
    have hjn_var : jn = J.n := by rw [hJn_eq]; assumption
    have htm_var : totChM_1 = totChM := ‹_›
    subst hjn_var htm_var
    have hst2_blk : (st2 ↦ rocChBaseAt inp.B.length chSeps inp.chGraphs deg) *
        (st2 + 1 ↦ rocChEdgeSum inp.chGraphs deg) ≤ Assn.block st2 2 := by
      have : (st2 ↦ rocChBaseAt inp.B.length chSeps inp.chGraphs deg) *
          (st2 + 1 ↦ rocChEdgeSum inp.chGraphs deg) =
          Assn.list st2 [rocChBaseAt inp.B.length chSeps inp.chGraphs deg,
            rocChEdgeSum inp.chGraphs deg] := by
        simp only [Assn.list_cons, Assn.list_nil, mul_one]
      rw [this]; exact Assn.list_le_block rfl
    have hframeA_op :
        Assn.list inp.cPtr inp.C * Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
        Assn.list inp.allHPtrArr inp.allHPtrs * Assn.block st2 2 =
        rocOpaque (Assn.list inp.cPtr inp.C * Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
          Assn.list inp.allHPtrArr inp.allHPtrs * Assn.block st2 2) := rocOpaque_eq _
    sep_apply hst2_blk
    sep_apply hframeA_op
    sep_apply hctx_op.symm
    have hchGW' : ∀ i (hi : i < inp.chGraphs.length),
        chGPtrs.getD i 0 + (inp.chGraphs[i]'hi).encode.length < 2 ^ w := fun i hi => by
      have h1 := hchGW i (by wr_omega)
      rwa [List.getD_eq_getElem _ _ hi] at h1
    have hscStart : start (fun i => chSeps.getD i []) inp.chGraphs.length = totSc := by
      rw [hcgLen]
      have : ∀ n ≤ deg, start (fun i => chSeps.getD i []) n = start chF n := by
        intro n hn; induction n with
        | zero => rfl
        | succ n ih =>
          rw [start_succ, start_succ, ih (by wr_omega)]
          dsimp only [chSeps, chF]
          rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map,
            List.getD_eq_getElem _ _ (by wr_omega)]
      exact this deg le_rfl
    have hsc_end : scValPtr + start (fun i => chSeps.getD i []) inp.chGraphs.length < 2 ^ w := by
      rw [hscStart]
      unfold rocBagAssembleStageTailSpace rocBagAllocChSpace at hdW
      dsimp only [scValPtr, scOffPtr] at *; wr_omega
    sep_step from ⟨inp.G, inp.B, inp.hB_nd, inp.ownedE, inp.S, chSeps, inp.chGraphs, chGPtrs,
      inp.gPtr, inp.descPtr, inp.bPtr, inp.oePtr, inp.sPtr, scOffPtr, scValPtr, basePtr,
      chGPtrArr, jPtr, 0, inp.posBuf, sRenPtr⟩ -- asmP
    · sep_apply hframeA_op.symm
      have hbody_fold :
          Assn.list inp.descPtr [inp.B.length, inp.bPtr, inp.ownedE.length, inp.oePtr, inp.S.length, inp.sPtr,
            inp.chGraphs.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, 0] *
          Assn.adj scOffPtr scValPtr inp.chGraphs.length (fun i => (chSeps.getD i []).map inp.B.idxOf) *
          Assn.list basePtr (rocChBases inp.B.length chSeps inp.chGraphs) *
          Assn.list chGPtrArr chGPtrs *
          ((List.range inp.chGraphs.length).map fun i =>
            Assn.list (chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
          Assn.block st2 2 *
          Assn.list sRenPtr (inp.S.map fun x => inp.B.idxOf x) *
          Assn.list jPtr J.encode =
          rocBagStageABody inp.G inp.B inp.ownedE inp.S chSeps inp.chGraphs chGPtrs
            inp.descPtr inp.bPtr inp.oePtr inp.sPtr scOffPtr scValPtr basePtr chGPtrArr jPtr sRenPtr 0 := by
        unfold rocBagStageABody; rw [hcgLen]
      sep_apply hbody_fold
      refine SE.ret (EvalsTo.reg _) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocBagAssembleStageSpec, Expr.size]
      rw [show [inp.gPtr, inp.descPtr, deg, inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr, inp.posBuf,
        sRenPtr, st2, J.n, totChM, hp1].getD 12 0 = hp1 from rfl]
      rw [pure_eq_one_pb (⟨rfl, by dsimp only [jPtr, sRenPtr, st2, chGPtrArr, basePtr, scValPtr, scOffPtr, J, chSeps, totSc, deg] at hhp1 ⊢; exact hhp1⟩ :
          [inp.gPtr, inp.descPtr, deg, inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr, inp.posBuf] =
          [inp.gPtr, inp.descPtr, inp.C.length, inp.cPtr, inp.soPtr, inp.svPtr, inp.allHPtrArr, inp.posBuf] ∧
          hp1 = jPtr + J.encode.length), one_mul]
      have hcred : 0 ≤ (rocBagAssembleStageCost inp.B.length inp.ownedE.length inp.S.length deg totSc totChM : ℤ) -
          (rocBagAssemblePrepCost deg totSc : ℤ) -
          (rocAssembleBagCost inp.B.length inp.ownedE.length inp.S.length deg totSc totChM : ℤ) - 50 := by
        unfold rocBagAssembleStageCost rocBagAssemblePrepCost; wr_omega
      have hstart_eq : start (fun i => chSeps.getD i []) inp.chGraphs.length = totSc := by
        rw [hcgLen]; dsimp only [totSc, chF, chSeps]
        suffices ∀ n ≤ deg, start (fun i => (inp.C.map inp.seps).getD i []) n =
            start (fun i => inp.seps (inp.C.getD i 0)) n from this deg le_rfl
        intro n hn; induction n with
        | zero => simp [start]
        | succ k ih =>
          rw [start_succ, start_succ, ih (by wr_omega)]
          have hk : k < inp.C.length := by dsimp only [deg] at hn; wr_omega
          rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getD_eq_getElem _ _ hk]
      refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
        rw [hstart_eq, hcgLen] at *; dsimp only [deg, chSeps, totSc, chF, totChM] at hcred ⊢; wr_omega)) le_rfl).trans (le_of_eq ?_)
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact rocStageA_re _ _ _ _ _ _ _ _ _ _
    all_goals
      first
      | (simp only [chSeps, chGPtrs, List.length_map, hcgLen, deg]; done)
      | (intro i hi; have h := hchVal i (by wr_omega); rwa [List.getD_eq_getElem _ _ hi] at h)
      | (dsimp only [deg, chSeps, chGPtrs, totChM, scOffPtr, scValPtr, basePtr, chGPtrArr, st2,
          sRenPtr, jPtr, J] at *
         unfold rocBagAssembleStageTailSpace rocBagAllocChSpace at hdW
         try rw [hcgLen] at *
         try wr_omega)
  · dsimp only [deg, chSeps, totSc, chF, chGPtrs, scOffPtr, J, totChM] at *
    rw [← hJn_eq]; wr_omega

/-! ## Section 4: Stage B — Process Bag (`rocBagProcessStage`) -/

/-- Update `descPtr[12]` and `statePtr` from the 3-word header written at `hp1` by `rocProcessBag`. -/
wram_def rocBagProcessUpdate (descPtr, statePtr, hp1) {
  tag := mem[hp1]
  tblPtr := mem[hp1 + 1]
  tblLen := mem[hp1 + 2]
  if tag == 0 {
    mem[descPtr + 12] := tblPtr
    mem[statePtr + 1] := tblPtr
    mem[statePtr + 2] := tblLen
  } else {
    mem[statePtr] := 1
  }
  return tag
}

/-- Specification of `rocBagProcessUpdate`. -/
def rocBagProcessUpdateSpec (w : ℕ) :
    Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (descHead, descPtr, statePtr, st1, st2, hp1, tag, tblPtr, tblLen) args =>
    ⌜args = [descPtr, statePtr, hp1] ∧
      descHead.length = 12 ∧
      descPtr + 13 < 2 ^ w ∧ statePtr + 3 < 2 ^ w ∧ hp1 + 3 < 2 ^ w ∧ 12 < 2 ^ w⌝ *
    Assn.list descPtr (descHead ++ [0]) *
    Assn.list statePtr [0, st1, st2] *
    (hp1 ↦ tag) * (hp1 + 1 ↦ tblPtr) * (hp1 + 2 ↦ tblLen) *
    $ (60 : ℤ)
  post := fun (descHead, descPtr, statePtr, st1, st2, hp1, tag, tblPtr, tblLen) args v =>
    ⌜args = [descPtr, statePtr, hp1] ∧ v = tag⌝ *
    Assn.list descPtr (descHead ++ [if tag = 0 then tblPtr else 0]) *
    Assn.list statePtr (if tag = 0 then [0, tblPtr, tblLen] else [1, st1, st2]) *
    Assn.block hp1 3

theorem rocBagProcessUpdate_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocBagProcessUpdate) :
    Meets w p f (rocBagProcessUpdateSpec w) := by
  sep_enter ⟨descHead, descPtr, statePtr, st1, st2, hp1, tag, tblPtr, tblLen⟩ with
    hdhLen hdescW hstW hhp1W hw12
  have hdesc_split : Assn.list descPtr (descHead ++ [0]) =
      Assn.list descPtr descHead * (descPtr + 12 ↦ 0) := by
    rw [Assn.list_append, hdhLen, Assn.list_cons, Assn.list_nil, mul_one]
  sep_apply hdesc_split
  sep_step -- tag
  sep_step -- tblPtr
  sep_step -- tblLen
  have h3_blk : (hp1 ↦ tag) * (hp1 + 1 ↦ tblPtr) * (hp1 + 2 ↦ tblLen) ≤ Assn.block hp1 3 := by
    have : (hp1 ↦ tag) * (hp1 + 1 ↦ tblPtr) * (hp1 + 2 ↦ tblLen) =
        Assn.list hp1 [tag, tblPtr, tblLen] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
    rw [this]; exact Assn.list_le_block rfl
  sep_apply h3_blk
  sep_step with htag0 -- if tag == 0
  · subst htag0
    sep_step -- un-nest seq
    sep_step -- mem[descPtr + 12] := tblPtr
    sep_step -- un-nest seq
    sep_step -- mem[statePtr + 1] := tblPtr
    rw [show [0, st1, st2].set 1 tblPtr = [0, tblPtr, st2] from rfl]
    sep_step -- mem[statePtr + 2] := tblLen
    rw [show [0, tblPtr, st2].set 2 tblLen = [0, tblPtr, tblLen] from rfl]
    have hdesc_join : Assn.list descPtr descHead * (descPtr + 12 ↦ tblPtr) =
        Assn.list descPtr (descHead ++ [tblPtr]) := by
      rw [Assn.list_append, hdhLen, Assn.list_cons, Assn.list_nil, mul_one]
    sep_apply hdesc_join
    sep_step -- return tag
  · sep_step -- mem[statePtr] := 1
    have hdesc_join : Assn.list descPtr descHead * (descPtr + 12 ↦ 0) =
        Assn.list descPtr (descHead ++ [0]) := by
      rw [Assn.list_append, hdhLen, Assn.list_cons, Assn.list_nil, mul_one]
    sep_apply hdesc_join
    simp only [List.set_cons_zero]
    sep_step -- return tag

/-- Stage B part 1: read parameters from `cfgPtr` and `(sLen, jPtr)` from `descPtr`, call
`rocProcessBag` (`procBagP`), and return `hp2`. -/
wram_def rocBagProcessCall (procBagP : ℕ) (cfgPtr, descPtr, sRenPtr, hp1) {
  mode := mem[cfgPtr]
  h := mem[cfgPtr + 1]
  d' := mem[cfgPtr + 4]
  t := mem[cfgPtr + 6]
  p := mem[cfgPtr + 8]
  q := mem[cfgPtr + 9]
  sLen := mem[descPtr + 4]
  jPtr := mem[descPtr + 11]
  hp2 := procBagP(mode, h, t, p, q, d', jPtr, sRenPtr, sLen, hp1)
  return hp2
}

/-- Stage B of processing one bag `u`: call `rocBagProcessCall` (`callP`) and `rocBagProcessUpdate`
(`updP`), returning `hp2`. -/
wram_def rocBagProcessStage (callP updP : ℕ) (cfgPtr, descPtr, sRenPtr, statePtr, hp1) {
  hp2 := callP(cfgPtr, descPtr, sRenPtr, hp1)
  ign := updP(descPtr, statePtr, hp1)
  return hp2
}

/-- Named input for `rocBagProcessStageSpec` (parameterized by plain `(m, eMax, d')` so the
specification never unfolds `rowsOrCliqueM` or `rocEMaxOf`). -/
structure RocBagProcessStageInput where
  mode : ℕ
  h : ℕ
  a : ℕ
  d : ℕ
  d' : ℕ
  m : ℕ
  eMax : ℕ
  J : Graph
  B : Finset ℕ
  S : List ℕ
  descHead : List ℕ
  cfgPtr : ℕ
  descPtr : ℕ
  sRenPtr : ℕ
  jPtr : ℕ
  statePtr : ℕ
  st1 : ℕ
  st2 : ℕ
  hp1 : ℕ
  r : ℕ

/-- Specification of `rocBagProcessStage`. -/
def rocBagProcessStageSpec (w : ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RocBagProcessStageInput where
  pre := fun inp args =>
    let t := rowsOrCliqueT inp.h
    let pVal := t * t * max inp.m (inp.eMax + 1)
    let qVal := apexGridOrder inp.h pVal
    let bud := T_bag (inp.h, inp.m, inp.eMax, inp.S.length, inp.d') inp.J.size
    ⌜args = [inp.cfgPtr, inp.descPtr, inp.sRenPtr, inp.statePtr, inp.hp1] ∧
      inp.J.IsValid ∧ inp.S.Nodup ∧
      RocBagPeelCond inp.h inp.m inp.eMax inp.J inp.B inp.S.toFinset ∧
      inp.descHead.length = 12 ∧
      inp.descHead.getD 4 0 = inp.S.length ∧
      inp.descHead.getD 11 0 = inp.jPtr ∧
      inp.cfgPtr + 10 < 2 ^ w ∧
      inp.descPtr + 13 < 2 ^ w ∧
      inp.sRenPtr + inp.S.length < 2 ^ w ∧
      inp.jPtr + inp.J.encode.length < 2 ^ w ∧
      inp.statePtr + 3 < 2 ^ w ∧
      inp.mode < 2 ^ w ∧ inp.h < 2 ^ w ∧ pVal < 2 ^ w ∧ inp.d' < 2 ^ w ∧
      inp.hp1 + bud + inp.r < 2 ^ w ∧ 13 < 2 ^ w⌝ *
    Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
    Assn.list (inp.cfgPtr + 5) [inp.m, t, inp.eMax, pVal, qVal] *
    Assn.list inp.descPtr (inp.descHead ++ [0]) *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.sRenPtr inp.S *
    Assn.list inp.statePtr [0, inp.st1, inp.st2] *
    Assn.free inp.hp1 (bud + inp.r) *
    $ ((bud + 160 : ℕ) : ℤ)
  post := fun inp args hp2 =>
    let t := rowsOrCliqueT inp.h
    let pVal := t * t * max inp.m (inp.eMax + 1)
    let qVal := apexGridOrder inp.h pVal
    let bud := T_bag (inp.h, inp.m, inp.eMax, inp.S.length, inp.d') inp.J.size
    ⨆ (tag : ℕ) (tblPtr : ℕ) (tbl : List ℕ),
      ⌜args = [inp.cfgPtr, inp.descPtr, inp.sRenPtr, inp.statePtr, inp.hp1] ∧
        (tag = 0 ∨ tag = 1) ∧
        inp.hp1 + 3 ≤ tblPtr ∧ tblPtr + tbl.length ≤ hp2 ∧ hp2 ≤ inp.hp1 + bud ∧
        IsRocBagOutput inp.mode inp.h inp.J inp.S inp.d' tag tbl⌝ *
      Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
      Assn.list (inp.cfgPtr + 5) [inp.m, t, inp.eMax, pVal, qVal] *
      Assn.list inp.descPtr (inp.descHead ++ [if tag = 0 then tblPtr else 0]) *
      Assn.list inp.jPtr inp.J.encode *
      Assn.list inp.sRenPtr inp.S *
      Assn.list inp.statePtr
        (if tag = 0 then [0, tblPtr, tbl.length] else [1, inp.st1, inp.st2]) *
      Assn.block inp.hp1 (tblPtr - inp.hp1) *
      Assn.list tblPtr tbl *
      Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) *
      Assn.free hp2 inp.r

/-- Specification of `rocBagProcessCall`. -/
def rocBagProcessCallSpec (w : ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RocBagProcessStageInput where
  pre := fun inp args =>
    let t := rowsOrCliqueT inp.h
    let pVal := t * t * max inp.m (inp.eMax + 1)
    let qVal := apexGridOrder inp.h pVal
    let bud := T_bag (inp.h, inp.m, inp.eMax, inp.S.length, inp.d') inp.J.size
    ⌜args = [inp.cfgPtr, inp.descPtr, inp.sRenPtr, inp.hp1] ∧
      inp.J.IsValid ∧ inp.S.Nodup ∧
      RocBagPeelCond inp.h inp.m inp.eMax inp.J inp.B inp.S.toFinset ∧
      inp.descHead.length = 12 ∧
      inp.descHead.getD 4 0 = inp.S.length ∧
      inp.descHead.getD 11 0 = inp.jPtr ∧
      inp.cfgPtr + 10 < 2 ^ w ∧
      inp.descPtr + 13 < 2 ^ w ∧
      inp.sRenPtr + inp.S.length < 2 ^ w ∧
      inp.jPtr + inp.J.encode.length < 2 ^ w ∧
      inp.mode < 2 ^ w ∧ inp.h < 2 ^ w ∧ pVal < 2 ^ w ∧ inp.d' < 2 ^ w ∧
      inp.hp1 + bud + inp.r < 2 ^ w ∧ 13 < 2 ^ w⌝ *
    Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
    Assn.list (inp.cfgPtr + 5) [inp.m, t, inp.eMax, pVal, qVal] *
    Assn.list inp.descPtr (inp.descHead ++ [0]) *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.sRenPtr inp.S *
    Assn.free inp.hp1 (bud + inp.r) *
    $ ((bud + 80 : ℕ) : ℤ)
  post := fun inp args hp2 =>
    let t := rowsOrCliqueT inp.h
    let pVal := t * t * max inp.m (inp.eMax + 1)
    let qVal := apexGridOrder inp.h pVal
    let bud := T_bag (inp.h, inp.m, inp.eMax, inp.S.length, inp.d') inp.J.size
    ⨆ (tag : ℕ) (tblPtr : ℕ) (tbl : List ℕ),
      ⌜args = [inp.cfgPtr, inp.descPtr, inp.sRenPtr, inp.hp1] ∧
        (tag = 0 ∨ tag = 1) ∧
        inp.hp1 + 3 ≤ tblPtr ∧ tblPtr + tbl.length ≤ hp2 ∧ hp2 ≤ inp.hp1 + bud ∧
        IsRocBagOutput inp.mode inp.h inp.J inp.S inp.d' tag tbl⌝ *
      Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
      Assn.list (inp.cfgPtr + 5) [inp.m, t, inp.eMax, pVal, qVal] *
      Assn.list inp.descPtr (inp.descHead ++ [0]) *
      Assn.list inp.jPtr inp.J.encode *
      Assn.list inp.sRenPtr inp.S *
      (inp.hp1 ↦ tag) * (inp.hp1 + 1 ↦ tblPtr) * (inp.hp1 + 2 ↦ tbl.length) *
      Assn.block (inp.hp1 + 3) (tblPtr - (inp.hp1 + 3)) *
      Assn.list tblPtr tbl *
      Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) *
      Assn.free hp2 inp.r

private lemma rocStageBCall_re (C A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 : Assn) :
    C * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * (A9 * (A10 * (A11 * A12))))))))))) =
    A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 * A12 * C := by ac_rfl

theorem rocBagProcessCall_meets {w : ℕ} {p : Program} {f procBagP : ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (rocBagProcessCall procBagP))
    (hpb : Meets w p procBagP (rocProcessBagSpec w T_bag)) :
    Meets w p f (rocBagProcessCallSpec w T_bag) := by
  sep_enter inp with hJ hSnd hcond hdhLen hdh4 hdh11 hcfgW hdescW hsRenW hjW
    hmodeW hhW hpW hd'W hhpW hw13
  wr_set t := rowsOrCliqueT inp.h
  wr_set pVal := t * t * max inp.m (inp.eMax + 1)
  wr_set qVal := apexGridOrder inp.h pVal
  wr_set bud := T_bag (inp.h, inp.m, inp.eMax, inp.S.length, inp.d') inp.J.size
  sep_step -- mode
  sep_step -- h
  sep_step -- d'
  sep_step -- t
  sep_step -- p
  sep_step -- q
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hmode hh hd' ht_1 hp_1 hq
  subst mode h d' t_1 p_1 q
  sep_step -- sLen
  sep_step -- jPtr
  have hsLen_eq : sLen = inp.S.length := by
    have h4 : (inp.descHead ++ [0])[4]'(by simp [hdhLen]) = inp.S.length := by
      rw [List.getElem_append_left (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hdh4
    wr_omega
  have hjPtr_eq : jPtr = inp.jPtr := by
    have h11 : (inp.descHead ++ [0])[11]'(by simp [hdhLen]) = inp.jPtr := by
      rw [List.getElem_append_left (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hdh11
    wr_omega
  subst hsLen_eq hjPtr_eq
  have hcfg_op :
      Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
      Assn.list (inp.cfgPtr + 5) [inp.m, t, inp.eMax, pVal, qVal] =
      rocOpaque (Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
        Assn.list (inp.cfgPtr + 5) [inp.m, t, inp.eMax, pVal, qVal]) := rocOpaque_eq _
  sep_apply hcfg_op
  sep_step from ⟨inp.mode, inp.h, inp.m, inp.eMax, inp.d', inp.J, inp.B, inp.S, inp.r⟩ -- procBagP
  sep_apply hcfg_op.symm
  have htag01 : tag = 0 ∨ tag = 1 := by
    rcases ‹IsRocBagOutput inp.mode inp.h inp.J inp.S inp.d' tag tbl› with ⟨h0, _⟩ | ⟨h1, _⟩
    · exact Or.inl h0
    · exact Or.inr h1
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, Outcome.value, rocBagProcessCallSpec, Expr.size]
  rw [show [inp.cfgPtr, inp.descPtr, inp.sRenPtr, inp.hp1,
    inp.mode, inp.h, inp.d', t, pVal, qVal, inp.S.length, inp.jPtr, hp2].getD 12 0 = hp2 from rfl]
  simp only [Assn.iSup_mul]
  refine Assn.le_iSup_of tag (Assn.le_iSup_of outPtr (Assn.le_iSup_of tbl ?_))
  rw [pure_eq_one_pb (⟨trivial, htag01, ‹_›, ‹_›, ‹_›, ‹_›⟩ :
      True ∧ (tag = 0 ∨ tag = 1) ∧ inp.hp1 + 3 ≤ outPtr ∧ outPtr + tbl.length ≤ hp2 ∧
      hp2 ≤ inp.hp1 + bud ∧ IsRocBagOutput inp.mode inp.h inp.J inp.S inp.d' tag tbl), one_mul]
  refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) le_rfl).trans (le_of_eq ?_)
  simp only [List.prod_cons, List.prod_nil, mul_one]
  exact rocStageBCall_re _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma rocStageB_hp1_blk {hp1 tblPtr : ℕ} (hle : hp1 + 3 ≤ tblPtr) :
    Assn.block hp1 3 * Assn.block (hp1 + 3) (tblPtr - (hp1 + 3)) =
    Assn.block hp1 (tblPtr - hp1) := by
  rw [← Assn.block_add]; congr 1; wr_omega

private lemma rocStageB_re (C A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 : Assn) :
    C * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * (A9 * A10))))))))) =
    A1 * A2 * A9 * A3 * A4 * A10 * A5 * A6 * A7 * A8 * C := by ac_rfl

theorem rocBagProcessStage_meets {w : ℕ} {p : Program} {f callP updP : ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (rocBagProcessStage callP updP))
    (hcall : Meets w p callP (rocBagProcessCallSpec w T_bag))
    (hupd : Meets w p updP (rocBagProcessUpdateSpec w)) :
    Meets w p f (rocBagProcessStageSpec w T_bag) := by
  sep_enter inp with hJ hSnd hcond hdhLen hdh4 hdh11 hcfgW hdescW hsRenW hjW hstW
    hmodeW hhW hpW hd'W hhpW hw13
  wr_set t := rowsOrCliqueT inp.h
  wr_set pVal := t * t * max inp.m (inp.eMax + 1)
  wr_set qVal := apexGridOrder inp.h pVal
  wr_set bud := T_bag (inp.h, inp.m, inp.eMax, inp.S.length, inp.d') inp.J.size
  sep_step from inp -- hp2 := callP(...)
  have hkeep_op :
      Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
      Assn.list (inp.cfgPtr + 5) [inp.m, t, inp.eMax, pVal, qVal] *
      Assn.list inp.jPtr inp.J.encode * Assn.list inp.sRenPtr inp.S =
      rocOpaque (Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
        Assn.list (inp.cfgPtr + 5) [inp.m, t, inp.eMax, pVal, qVal] *
        Assn.list inp.jPtr inp.J.encode * Assn.list inp.sRenPtr inp.S) := rocOpaque_eq _
  sep_apply hkeep_op
  sep_step from (inp.descHead, inp.descPtr, inp.statePtr, inp.st1, inp.st2, inp.hp1, tag, tblPtr, tbl.length) -- updP
  sep_apply (rocStageB_hp1_blk (hp1 := inp.hp1) (tblPtr := tblPtr) ‹_›)
  sep_apply hkeep_op.symm
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, Outcome.value, rocBagProcessStageSpec, Expr.size]
  rw [show [inp.cfgPtr, inp.descPtr, inp.sRenPtr, inp.statePtr, inp.hp1, hp2, tag].getD 5 0 = hp2 from rfl]
  simp only [Assn.iSup_mul]
  refine Assn.le_iSup_of tag (Assn.le_iSup_of tblPtr (Assn.le_iSup_of tbl ?_))
  rw [pure_eq_one_pb (⟨trivial, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ :
      True ∧ (tag = 0 ∨ tag = 1) ∧ inp.hp1 + 3 ≤ tblPtr ∧ tblPtr + tbl.length ≤ hp2 ∧
      hp2 ≤ inp.hp1 + bud ∧ IsRocBagOutput inp.mode inp.h inp.J inp.S inp.d' tag tbl), one_mul]
  refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) le_rfl).trans (le_of_eq ?_)
  simp only [List.prod_cons, List.prod_nil, mul_one]
  exact rocStageB_re _ _ _ _ _ _ _ _ _ _ _

/-! ## Section 5: Stage C — Non-root Send-Up (`rocBagSendUpStage`) -/

/-- Upper bound on `C_tg (s, d')` over all separator sizes `s < m`. -/
def rocCtgMax (C_tg : ℕ × ℕ → ℕ) (m d' : ℕ) : ℕ :=
  (Finset.range m).sup fun s => C_tg (s, d')

theorem le_rocCtgMax (C_tg : ℕ × ℕ → ℕ) {s m d' : ℕ} (hs : s < m) :
    C_tg (s, d') ≤ rocCtgMax C_tg m d' :=
  Finset.le_sup (f := fun s => C_tg (s, d')) (Finset.mem_range.mpr hs)

theorem computable_rocCtgMax {C_tg : ℕ × ℕ → ℕ} (hC : Computable C_tg) :
    Computable (fun x : ℕ × ℕ => rocCtgMax C_tg x.1 x.2) :=
  computable_rocEMaxOf hC

/-- Named input for `rocBagSendUpStageSpec`. -/
structure RocBagSendUpInput where
  mode : ℕ
  d' : ℕ
  u : ℕ
  k : ℕ
  J : Graph
  S : List ℕ
  hS_nd : S.Nodup
  tbl : List ℕ
  descList : List ℕ
  allHPtrs : List ℕ
  descPtr : ℕ
  sRenPtr : ℕ
  jPtr : ℕ
  tblPtr : ℕ
  allHPtrArr : ℕ
  hp2 : ℕ
  r : ℕ

/-- Explicit budget of `rocBagSendUpStage`. -/
def rocBagSendUpBud (C_tg : ℕ × ℕ → ℕ) (a d' jN jM tblLen : ℕ) : ℕ :=
  a * a + jN + (2 + tblLen) +
  rocBuildNamedAdjCost jN jM a +
  rocStripWitnessesCost tblLen +
  C_tg (a, d') * (tblLen + a * a + 1) + 200

/-- Specification of `rocBagSendUpStage`. -/
def rocBagSendUpStageSpec (w : ℕ) (eBound C_tg : ℕ × ℕ → ℕ) : Spec RocBagSendUpInput where
  pre := fun inp args =>
    let a := inp.S.length
    let bud := rocBagSendUpBud C_tg a inp.d' inp.J.n inp.J.m inp.tbl.length
    ⌜args = [inp.mode, inp.d', inp.u, inp.descPtr, inp.sRenPtr, inp.tblPtr, inp.tbl.length,
        inp.allHPtrArr, inp.hp2] ∧
      (inp.mode = 0 ∨ inp.mode = 1) ∧
      inp.u < inp.k ∧ inp.allHPtrs.length = inp.k ∧
      inp.J.IsValid ∧ (∀ v ∈ inp.S, v < inp.J.n) ∧
      IsRocQueryOutput inp.mode inp.J inp.S inp.d' inp.tbl ∧
      inp.descList.length = 13 ∧
      inp.descList.getD 4 0 = a ∧
      inp.descList.getD 11 0 = inp.jPtr ∧
      inp.descPtr + 13 < 2 ^ w ∧
      inp.sRenPtr + a < 2 ^ w ∧
      inp.jPtr + inp.J.encode.length < 2 ^ w ∧
      inp.tblPtr + inp.tbl.length < 2 ^ w ∧
      inp.allHPtrArr + inp.k < 2 ^ w ∧
      inp.hp2 + bud + inp.r < 2 ^ w ∧ 13 < 2 ^ w⌝ *
    Assn.list inp.descPtr inp.descList *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.sRenPtr inp.S *
    Assn.list inp.tblPtr inp.tbl *
    Assn.list inp.allHPtrArr inp.allHPtrs *
    Assn.free inp.hp2 (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args hp5 =>
    let a := inp.S.length
    let bud := rocBagSendUpBud C_tg a inp.d' inp.J.n inp.J.m inp.tbl.length
    ⨆ (hPtr : ℕ) (H : Graph),
      ⌜args = [inp.mode, inp.d', inp.u, inp.descPtr, inp.sRenPtr, inp.tblPtr, inp.tbl.length,
          inp.allHPtrArr, inp.hp2] ∧
        inp.hp2 ≤ hPtr ∧ hPtr + H.encode.length ≤ hp5 ∧ hp5 ≤ inp.hp2 + bud ∧
        H.IsSimple ∧ a ≤ H.n ∧ H.n ≤ eBound (a, inp.d') ∧
        (∀ i < a, ∀ j < a, H.adj.Adj i j ↔ inp.J.adj.Adj (inp.S.getD i 0) (inp.S.getD j 0)) ∧
        folioVia H inp.S.toFinset (fun u => inp.S.idxOf u) (injOn_idxOf_toFinset inp.hS_nd) inp.d' =
          folio inp.J inp.S.toFinset inp.d'⌝ *
      Assn.list inp.descPtr inp.descList *
      Assn.list inp.jPtr inp.J.encode *
      Assn.list inp.sRenPtr inp.S *
      Assn.list inp.tblPtr inp.tbl *
      Assn.list inp.allHPtrArr (inp.allHPtrs.set inp.u hPtr) *
      Assn.block inp.hp2 (hPtr - inp.hp2) *
      Assn.list hPtr H.encode *
      Assn.block (hPtr + H.encode.length) (hp5 - (hPtr + H.encode.length)) *
      Assn.free hp5 inp.r

private lemma encodeConcreteRows_map_fst_length_le (entries : List (ConcreteRow × RowWitness)) :
    (encodeConcreteRows (entries.map Prod.fst)).length ≤ (encodeFolioTable entries).length := by
  unfold encodeConcreteRows encodeFolioTable
  simp only [List.length_cons, List.length_map]
  suffices (entries.map Prod.fst |>.flatMap ConcreteRow.encode).length ≤
      (entries.flatMap fun e => e.1.encode ++ e.2.encode).length by wr_omega
  induction entries with
  | nil => simp
  | cons e tl ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append]
    wr_omega

private lemma rocSendUpMode1_blk {hp3 hp4 outPtr hLen : ℕ} {rowsEnc : List ℕ}
    (h4 : hp4 = hp3 + 2 + rowsEnc.length) (hlo : hp4 + 2 ≤ outPtr) :
    Assn.block hp3 2 * Assn.list (hp3 + 2) rowsEnc *
    ((hp4 ↦ outPtr) * (hp4 + 1 ↦ hLen) * Assn.block (hp4 + 2) (outPtr - (hp4 + 2))) ≤
    Assn.block hp3 (outPtr - hp3) := by
  have h1 : Assn.list (hp3 + 2) rowsEnc ≤ Assn.block (hp3 + 2) (hp4 - (hp3 + 2)) :=
    list_le_block_sub_pb (by wr_omega)
  have h2 : (hp4 ↦ outPtr) * (hp4 + 1 ↦ hLen) ≤ Assn.block hp4 ((hp4 + 2) - hp4) := by
    have : (hp4 ↦ outPtr) * (hp4 + 1 ↦ hLen) = Assn.list hp4 [outPtr, hLen] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one]
    rw [this]; exact Assn.list_le_block (by simp)
  have hB : Assn.block hp3 2 * Assn.block (hp3 + 2) (hp4 - (hp3 + 2)) =
      Assn.block hp3 (hp4 - hp3) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  have hC : Assn.block hp4 ((hp4 + 2) - hp4) * Assn.block (hp4 + 2) (outPtr - (hp4 + 2)) =
      Assn.block hp4 (outPtr - hp4) := block_merge_pb (by wr_omega) hlo
  calc _ ≤ (Assn.block hp3 2 * Assn.block (hp3 + 2) (hp4 - (hp3 + 2))) *
        (Assn.block hp4 ((hp4 + 2) - hp4) * Assn.block (hp4 + 2) (outPtr - (hp4 + 2))) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl h1) (Assn.mul_le_mul_of_le h2 le_rfl)
    _ = Assn.block hp3 (hp4 - hp3) * Assn.block hp4 (outPtr - hp4) := by rw [hB, hC]
    _ = Assn.block hp3 (outPtr - hp3) := block_merge_pb (by wr_omega) (by wr_omega)

private lemma rocSendUpMode0_blk {hp3 outPtr hLen : ℕ} (hlo : hp3 + 2 ≤ outPtr) :
    (hp3 ↦ outPtr) * (hp3 + 1 ↦ hLen) * Assn.block (hp3 + 2) (outPtr - (hp3 + 2)) ≤
    Assn.block hp3 (outPtr - hp3) := by
  have h2 : (hp3 ↦ outPtr) * (hp3 + 1 ↦ hLen) ≤ Assn.block hp3 ((hp3 + 2) - hp3) := by
    have : (hp3 ↦ outPtr) * (hp3 + 1 ↦ hLen) = Assn.list hp3 [outPtr, hLen] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one]
    rw [this]; exact Assn.list_le_block (by simp)
  exact (Assn.mul_le_mul_of_le h2 le_rfl).trans (le_of_eq (block_merge_pb (by wr_omega) hlo))

private lemma rocSendUpMode1_re (C A1 A2 A3 A4 A5 A6 A7 : Assn) :
    C * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * A7)))))) =
    A2 * A4 * A1 * A3 * A5 * A6 * A7 * C := by ac_rfl

private lemma rocSendUpMode0_re (C A1 A2 A3 A4 A5 A6 A7 : Assn) :
    C * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * A7)))))) =
    A2 * A3 * A1 * A4 * A5 * A6 * A7 * C := by ac_rfl

private lemma rocSendUpStage_re (C A1 A2 A3 A4 A5 A6 A7 A8 A9 : Assn) :
    C * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * A9)))))))) =
    A1 * A2 * A3 * A5 * A6 * A4 * A7 * A8 * A9 * C := by ac_rfl

/-- Helper for model-mode (`mode = 1`) Stage C: strip witnesses into `hp3 + 2` and invoke
`tableToGraphP`, storing `hPtr` into `allHPtrs[u]` and returning `hp5`. -/
wram_def rocBagSendUpMode1 (stripWitP tableToGraphP : ℕ)
    (sLen, d', u, tblPtr, adjPtr, allHPtrs, hp3) {
  rowsLen := stripWitP(tblPtr, hp3 + 2, hp3)
  hp4 := hp3 + 2 + rowsLen
  hp5 := tableToGraphP(sLen, d', hp3 + 2, adjPtr, hp4)
  hPtr := mem[hp4]
  mem[allHPtrs + u] := hPtr
  return hp5
}

structure RocBagSendUpMode1Input where
  d' : ℕ
  u : ℕ
  k : ℕ
  J : Graph
  S : List ℕ
  hS_nd : S.Nodup
  entries : List (ConcreteRow × RowWitness)
  allHPtrs : List ℕ
  tblPtr : ℕ
  adjPtr : ℕ
  allHPtrArr : ℕ
  hp3 : ℕ
  r : ℕ

def rocBagSendUpMode1Bud (C_tg : ℕ × ℕ → ℕ) (a d' tblLen : ℕ) : ℕ :=
  (2 + tblLen) + rocStripWitnessesCost tblLen + C_tg (a, d') * (tblLen + a * a + 1) + 100

def rocBagSendUpMode1Spec (w : ℕ) (eBound C_tg : ℕ × ℕ → ℕ) : Spec RocBagSendUpMode1Input where
  pre := fun inp args =>
    let a := inp.S.length
    let enc := encodeFolioTable inp.entries
    let bud := rocBagSendUpMode1Bud C_tg a inp.d' enc.length
    ⌜args = [a, inp.d', inp.u, inp.tblPtr, inp.adjPtr, inp.allHPtrArr, inp.hp3] ∧
      inp.u < inp.k ∧ inp.allHPtrs.length = inp.k ∧
      inp.J.IsValid ∧ (∀ v ∈ inp.S, v < inp.J.n) ∧
      IsFolioTable inp.J inp.S inp.hS_nd inp.d' inp.entries ∧
      inp.tblPtr + enc.length < 2 ^ w ∧
      inp.adjPtr + a * a < 2 ^ w ∧
      inp.allHPtrArr + inp.k < 2 ^ w ∧
      inp.hp3 + bud + inp.r < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list inp.tblPtr enc *
    Assn.list inp.adjPtr (namedAdjMatrix inp.J inp.S) *
    Assn.list inp.allHPtrArr inp.allHPtrs *
    Assn.free inp.hp3 (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args hp5 =>
    let a := inp.S.length
    let enc := encodeFolioTable inp.entries
    let bud := rocBagSendUpMode1Bud C_tg a inp.d' enc.length
    ⨆ (hPtr : ℕ) (H : Graph),
      ⌜args = [a, inp.d', inp.u, inp.tblPtr, inp.adjPtr, inp.allHPtrArr, inp.hp3] ∧
        inp.hp3 ≤ hPtr ∧ hPtr + H.encode.length ≤ hp5 ∧ hp5 ≤ inp.hp3 + bud ∧
        H.IsSimple ∧ a ≤ H.n ∧ H.n ≤ eBound (a, inp.d') ∧
        (∀ i < a, ∀ j < a, H.adj.Adj i j ↔ inp.J.adj.Adj (inp.S.getD i 0) (inp.S.getD j 0)) ∧
        folioVia H inp.S.toFinset (fun u => inp.S.idxOf u) (injOn_idxOf_toFinset inp.hS_nd) inp.d' =
          folio inp.J inp.S.toFinset inp.d'⌝ *
      Assn.list inp.tblPtr enc *
      Assn.list inp.adjPtr (namedAdjMatrix inp.J inp.S) *
      Assn.list inp.allHPtrArr (inp.allHPtrs.set inp.u hPtr) *
      Assn.block inp.hp3 (hPtr - inp.hp3) *
      Assn.list hPtr H.encode *
      Assn.block (hPtr + H.encode.length) (hp5 - (hPtr + H.encode.length)) *
      Assn.free hp5 inp.r

theorem rocBagSendUpMode1_meets {w : ℕ} {p : Program} {f stripWitP tableToGraphP : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocBagSendUpMode1 stripWitP tableToGraphP))
    (hstrip : Meets w p stripWitP (rocStripWitnessesSpec w))
    (htg : Meets w p tableToGraphP (tableToGraphSpec w eBound C_tg)) :
    Meets w p f (rocBagSendUpMode1Spec w eBound C_tg) := by
  sep_enter inp with hu_lt hallLen hJ hSlt hft htblW hadjW hallW hhpW hw2
  wr_set a := inp.S.length
  wr_set enc := encodeFolioTable inp.entries
  wr_set rows := inp.entries.map Prod.fst
  wr_set rowsEnc := encodeConcreteRows rows
  wr_set bud := rocBagSendUpMode1Bud C_tg a inp.d' enc.length
  have hrows_valid : IsFolioRows inp.J inp.S inp.hS_nd inp.d' rows := hft.toIsFolioRows
  have hrows_le : rowsEnc.length ≤ enc.length := encodeConcreteRows_map_fst_length_le inp.entries
  wr_set tgBud := C_tg (a, inp.d') * (rowsEnc.length + a * a + 1)
  have htgBud_le : tgBud ≤ C_tg (a, inp.d') * (enc.length + a * a + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have hrem_ge : 2 + enc.length + tgBud ≤ bud := by
    unfold bud rocBagSendUpMode1Bud; wr_omega
  have hfree1 : Assn.free inp.hp3 (bud + inp.r) =
      (inp.hp3 ↦ 0) * (inp.hp3 + 1 ↦ 0) * Assn.free (inp.hp3 + 2) enc.length *
      Assn.free (inp.hp3 + 2 + enc.length) (bud - (2 + enc.length) + inp.r) := by
    have hf1 : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    rw [show bud + inp.r = 1 + (1 + (enc.length + (bud - (2 + enc.length) + inp.r))) by wr_omega,
      Assn.free_add' inp.hp3 1 _, hf1, Assn.free_add' (inp.hp3 + 1) 1 _, hf1,
      show inp.hp3 + 1 + 1 = inp.hp3 + 2 by wr_omega,
      Assn.free_add' (inp.hp3 + 2) enc.length _]
    simp only [mul_assoc]
  sep_apply hfree1
  sep_step from ⟨inp.entries, inp.tblPtr, inp.hp3 + 2, enc.length, inp.hp3, 0, 0⟩ -- stripWitP
  have hrl_eq : rowsLen = rowsEnc.length := ‹_›
  subst hrl_eq
  sep_step -- hp4 := hp3 + 2 + rowsLen
  wr_set hp4_v := inp.hp3 + 2 + rowsEnc.length
  have hhp4_eq : hp4 = hp4_v := by dsimp only [hp4_v]; wr_omega
  subst hhp4_eq
  have hfree_tg :
      Assn.free hp4_v (enc.length - rowsEnc.length) *
      Assn.free (inp.hp3 + 2 + enc.length) (bud - (2 + enc.length) + inp.r) =
      Assn.free hp4_v (tgBud + (bud - 2 - rowsEnc.length - tgBud + inp.r)) := by
    rw [show inp.hp3 + 2 + enc.length = hp4_v + (enc.length - rowsEnc.length) by dsimp only [hp4_v]; wr_omega,
      ← Assn.free_add']
    congr 1; wr_omega
  sep_apply hfree_tg
  sep_step from ⟨inp.J, inp.S, inp.hS_nd, inp.d', rows, inp.hp3 + 2, inp.adjPtr, hp4_v,
    bud - 2 - rowsEnc.length - tgBud + inp.r⟩ -- tableToGraphP
  · sep_step -- hPtr := mem[hp4]
    sep_step -- mem[allHPtrs + u] := hPtr
    have hblk := rocSendUpMode1_blk (hp3 := inp.hp3) (hp4 := hp4_v) (outPtr := outPtr)
      (hLen := H.encode.length) (rowsEnc := rowsEnc) rfl ‹_›
    have hdrop : Assn.free hp5 (bud - 2 - rowsEnc.length - tgBud + inp.r) ≤ Assn.free hp5 inp.r * Assn.gc := by
      rw [Nat.add_comm (bud - 2 - rowsEnc.length - tgBud) inp.r, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
    sep_apply hblk
    sep_apply hdrop
    refine SE.ret (EvalsTo.reg _) rfl rfl ?_
    dsimp only [argRegs, Outcome.value, rocBagSendUpMode1Spec, Expr.size]
    rw [show [a, inp.d', inp.u, inp.tblPtr, inp.adjPtr, inp.allHPtrArr, inp.hp3,
      rowsEnc.length, hp4_v, hp5, outPtr].getD 9 0 = hp5 from rfl]
    simp only [Assn.iSup_mul]
    refine Assn.le_iSup_of outPtr (Assn.le_iSup_of H ?_)
    have hhp5_le : hp5 ≤ inp.hp3 + bud := by
      have h1 : hp5 ≤ hp4_v + tgBud := ‹_›
      dsimp only [hp4_v] at h1; wr_omega
    rw [pure_eq_one_pb (⟨rfl, by dsimp only [hp4_v] at *; wr_omega, ‹_›, hhp5_le,
        ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ :
        [a, inp.d', inp.u, inp.tblPtr, inp.adjPtr, inp.allHPtrArr, inp.hp3] =
        [inp.S.length, inp.d', inp.u, inp.tblPtr, inp.adjPtr, inp.allHPtrArr, inp.hp3] ∧
        inp.hp3 ≤ outPtr ∧ outPtr + H.encode.length ≤ hp5 ∧ hp5 ≤ inp.hp3 + bud ∧
        H.IsSimple ∧ a ≤ H.n ∧ H.n ≤ eBound (a, inp.d') ∧
        (∀ i < a, ∀ j < a, H.adj.Adj i j ↔ inp.J.adj.Adj (inp.S.getD i 0) (inp.S.getD j 0)) ∧
        folioVia H inp.S.toFinset (fun u => inp.S.idxOf u) (injOn_idxOf_toFinset inp.hS_nd) inp.d' =
          folio inp.J inp.S.toFinset inp.d'), one_mul]
    have hcred : 0 ≤ (bud : ℤ) - (rocStripWitnessesCost enc.length : ℤ) - (tgBud : ℤ) - 80 := by
      have h1 : rocStripWitnessesCost enc.length + tgBud + 80 ≤ bud := by
        unfold bud rocBagSendUpMode1Bud; wr_omega
      wr_omega
    refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc
      (by dsimp only [a, enc, rows, rowsEnc, tgBud] at hcred ⊢; wr_omega)) le_rfl).trans (le_of_eq ?_)
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact rocSendUpMode1_re _ _ _ _ _ _ _ _
  · rw [namedAdjMatrix_length]; dsimp only [a] at hadjW ⊢; wr_omega
  · dsimp only [a, rowsEnc, tgBud, hp4_v] at hhpW hrem_ge hrows_le ⊢; wr_omega

/-- Helper for value-mode (`mode = 0`) Stage C: invoke `tableToGraphP`, store `hPtr` into
`allHPtrs[u]`, and return `hp5`. -/
wram_def rocBagSendUpMode0 (tableToGraphP : ℕ)
    (sLen, d', u, tblPtr, adjPtr, allHPtrs, hp3) {
  hp5 := tableToGraphP(sLen, d', tblPtr, adjPtr, hp3)
  hPtr := mem[hp3]
  mem[allHPtrs + u] := hPtr
  return hp5
}

structure RocBagSendUpMode0Input where
  d' : ℕ
  u : ℕ
  k : ℕ
  J : Graph
  S : List ℕ
  hS_nd : S.Nodup
  rows : List ConcreteRow
  allHPtrs : List ℕ
  tblPtr : ℕ
  adjPtr : ℕ
  allHPtrArr : ℕ
  hp3 : ℕ
  r : ℕ

def rocBagSendUpMode0Bud (C_tg : ℕ × ℕ → ℕ) (a d' tblLen : ℕ) : ℕ :=
  C_tg (a, d') * (tblLen + a * a + 1) + 60

def rocBagSendUpMode0Spec (w : ℕ) (eBound C_tg : ℕ × ℕ → ℕ) : Spec RocBagSendUpMode0Input where
  pre := fun inp args =>
    let a := inp.S.length
    let enc := encodeConcreteRows inp.rows
    let bud := rocBagSendUpMode0Bud C_tg a inp.d' enc.length
    ⌜args = [a, inp.d', inp.u, inp.tblPtr, inp.adjPtr, inp.allHPtrArr, inp.hp3] ∧
      inp.u < inp.k ∧ inp.allHPtrs.length = inp.k ∧
      inp.J.IsValid ∧ (∀ v ∈ inp.S, v < inp.J.n) ∧
      IsFolioRows inp.J inp.S inp.hS_nd inp.d' inp.rows ∧
      inp.tblPtr + enc.length < 2 ^ w ∧
      inp.adjPtr + a * a < 2 ^ w ∧
      inp.allHPtrArr + inp.k < 2 ^ w ∧
      inp.hp3 + bud + inp.r < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list inp.tblPtr enc *
    Assn.list inp.adjPtr (namedAdjMatrix inp.J inp.S) *
    Assn.list inp.allHPtrArr inp.allHPtrs *
    Assn.free inp.hp3 (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args hp5 =>
    let a := inp.S.length
    let enc := encodeConcreteRows inp.rows
    let bud := rocBagSendUpMode0Bud C_tg a inp.d' enc.length
    ⨆ (hPtr : ℕ) (H : Graph),
      ⌜args = [a, inp.d', inp.u, inp.tblPtr, inp.adjPtr, inp.allHPtrArr, inp.hp3] ∧
        inp.hp3 ≤ hPtr ∧ hPtr + H.encode.length ≤ hp5 ∧ hp5 ≤ inp.hp3 + bud ∧
        H.IsSimple ∧ a ≤ H.n ∧ H.n ≤ eBound (a, inp.d') ∧
        (∀ i < a, ∀ j < a, H.adj.Adj i j ↔ inp.J.adj.Adj (inp.S.getD i 0) (inp.S.getD j 0)) ∧
        folioVia H inp.S.toFinset (fun u => inp.S.idxOf u) (injOn_idxOf_toFinset inp.hS_nd) inp.d' =
          folio inp.J inp.S.toFinset inp.d'⌝ *
      Assn.list inp.tblPtr enc *
      Assn.list inp.adjPtr (namedAdjMatrix inp.J inp.S) *
      Assn.list inp.allHPtrArr (inp.allHPtrs.set inp.u hPtr) *
      Assn.block inp.hp3 (hPtr - inp.hp3) *
      Assn.list hPtr H.encode *
      Assn.block (hPtr + H.encode.length) (hp5 - (hPtr + H.encode.length)) *
      Assn.free hp5 inp.r

theorem rocBagSendUpMode0_meets {w : ℕ} {p : Program} {f tableToGraphP : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocBagSendUpMode0 tableToGraphP))
    (htg : Meets w p tableToGraphP (tableToGraphSpec w eBound C_tg)) :
    Meets w p f (rocBagSendUpMode0Spec w eBound C_tg) := by
  sep_enter inp with hu_lt hallLen hJ hSlt hrows htblW hadjW hallW hhpW hw2
  wr_set a := inp.S.length
  wr_set enc := encodeConcreteRows inp.rows
  wr_set bud := rocBagSendUpMode0Bud C_tg a inp.d' enc.length
  wr_set tgBud := C_tg (a, inp.d') * (enc.length + a * a + 1)
  have hbud_eq : bud = tgBud + 60 := rfl
  have hfree1 : Assn.free inp.hp3 (bud + inp.r) =
      Assn.free inp.hp3 (tgBud + (60 + inp.r)) :=
    congrArg (Assn.free inp.hp3) (by wr_omega)
  sep_apply hfree1
  sep_step from ⟨inp.J, inp.S, inp.hS_nd, inp.d', inp.rows, inp.tblPtr, inp.adjPtr, inp.hp3,
    60 + inp.r⟩ -- tableToGraphP
  · sep_step -- hPtr := mem[hp3]
    sep_step -- mem[allHPtrs + u] := hPtr
    have hblk := rocSendUpMode0_blk (hp3 := inp.hp3) (outPtr := outPtr) (hLen := H.encode.length) ‹_›
    have hdrop : Assn.free hp5 (60 + inp.r) ≤ Assn.free hp5 inp.r * Assn.gc := by
      rw [Nat.add_comm 60 inp.r, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
    sep_apply hblk
    sep_apply hdrop
    refine SE.ret (EvalsTo.reg _) rfl rfl ?_
    dsimp only [argRegs, Outcome.value, rocBagSendUpMode0Spec, Expr.size]
    rw [show [a, inp.d', inp.u, inp.tblPtr, inp.adjPtr, inp.allHPtrArr, inp.hp3,
      hp5, outPtr].getD 7 0 = hp5 from rfl]
    simp only [Assn.iSup_mul]
    refine Assn.le_iSup_of outPtr (Assn.le_iSup_of H ?_)
    have hhp5_le : hp5 ≤ inp.hp3 + bud := by
      have h1 : hp5 ≤ inp.hp3 + tgBud := ‹_›
      wr_omega
    rw [pure_eq_one_pb (⟨rfl, by wr_omega, ‹_›, hhp5_le, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ :
        [a, inp.d', inp.u, inp.tblPtr, inp.adjPtr, inp.allHPtrArr, inp.hp3] =
        [inp.S.length, inp.d', inp.u, inp.tblPtr, inp.adjPtr, inp.allHPtrArr, inp.hp3] ∧
        inp.hp3 ≤ outPtr ∧ outPtr + H.encode.length ≤ hp5 ∧ hp5 ≤ inp.hp3 + bud ∧
        H.IsSimple ∧ a ≤ H.n ∧ H.n ≤ eBound (a, inp.d') ∧
        (∀ i < a, ∀ j < a, H.adj.Adj i j ↔ inp.J.adj.Adj (inp.S.getD i 0) (inp.S.getD j 0)) ∧
        folioVia H inp.S.toFinset (fun u => inp.S.idxOf u) (injOn_idxOf_toFinset inp.hS_nd) inp.d' =
          folio inp.J inp.S.toFinset inp.d'), one_mul]
    refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc
      (by dsimp only [a, enc, tgBud] at hbud_eq ⊢; wr_omega)) le_rfl).trans (le_of_eq ?_)
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact rocSendUpMode0_re _ _ _ _ _ _ _ _
  · rw [namedAdjMatrix_length]; dsimp only [a] at hadjW ⊢; wr_omega
  · dsimp only [a, enc, tgBud] at hbud_eq hhpW ⊢; wr_omega

/-- Stage C of processing a non-root bag `u` (`tag = 0`): build `namedAdjMatrix J S_ren` at `hp2`,
delegate to `sendUp1P` in model mode (`mode = 1`) or `sendUp0P` in value mode (`mode = 0`),
returning `hp5`. -/
wram_def rocBagSendUpStage (namedAdjP sendUp1P sendUp0P : ℕ)
    (mode, d', u, descPtr, sRenPtr, tblPtr, tblLen, allHPtrs, hp2) {
  sLen := mem[descPtr + 4]
  jPtr := mem[descPtr + 11]
  hp3 := namedAdjP(jPtr, sRenPtr, sLen, hp2)
  if mode == 1 {
    hp5 := sendUp1P(sLen, d', u, tblPtr, hp2, allHPtrs, hp3)
    return hp5
  } else {
    hp5 := sendUp0P(sLen, d', u, tblPtr, hp2, allHPtrs, hp3)
    return hp5
  }
}

private lemma rocSendUp_adj_blk {hp2 hp3 hPtr a jN : ℕ} {adj : List ℕ}
    (hadj : adj.length = a * a) (h3 : hp3 = hp2 + (a * a + jN)) (hle : hp3 ≤ hPtr) :
    Assn.list hp2 adj * Assn.block (hp2 + a * a) jN * Assn.block hp3 (hPtr - hp3) ≤
    Assn.block hp2 (hPtr - hp2) := by
  have h1 : Assn.list hp2 adj ≤ Assn.block hp2 (a * a) := Assn.list_le_block hadj
  have hA : Assn.block hp2 (a * a) * Assn.block (hp2 + a * a) jN = Assn.block hp2 (hp3 - hp2) := by
    rw [← Assn.block_add]; congr 1; wr_omega
  calc _ ≤ (Assn.block hp2 (a * a) * Assn.block (hp2 + a * a) jN) * Assn.block hp3 (hPtr - hp3) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 le_rfl) le_rfl
    _ = Assn.block hp2 (hp3 - hp2) * Assn.block hp3 (hPtr - hp3) := by rw [hA]
    _ = Assn.block hp2 (hPtr - hp2) := block_merge_pb (by wr_omega) hle

theorem rocBagSendUpStage_meets {w : ℕ} {p : Program} {f namedAdjP sendUp1P sendUp0P : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocBagSendUpStage namedAdjP sendUp1P sendUp0P))
    (hnadj : Meets w p namedAdjP (rocBuildNamedAdjSpec w))
    (hsu1 : Meets w p sendUp1P (rocBagSendUpMode1Spec w eBound C_tg))
    (hsu0 : Meets w p sendUp0P (rocBagSendUpMode0Spec w eBound C_tg)) :
    Meets w p f (rocBagSendUpStageSpec w eBound C_tg) := by
  sep_enter inp with hmode01 hu_lt hallLen hJ hSlt hqout hdLen hd4 hd11 hdescW hsRenW hjW htblW hallW hhpW hw13
  wr_set a := inp.S.length
  wr_set bud := rocBagSendUpBud C_tg a inp.d' inp.J.n inp.J.m inp.tbl.length
  wr_set adjSp := a * a + inp.J.n
  have hadjSp_le : adjSp ≤ bud := by
    unfold bud rocBagSendUpBud; dsimp only [adjSp]; wr_omega
  sep_step -- sLen
  sep_step -- jPtr
  have hsLen_eq : sLen = a := by
    have : inp.descList[4]'(by wr_omega) = a := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd4
    wr_omega
  have hjPtr_eq : jPtr = inp.jPtr := by
    have : inp.descList[11]'(by wr_omega) = inp.jPtr := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd11
    wr_omega
  subst hsLen_eq hjPtr_eq
  have hfree1 : Assn.free inp.hp2 (bud + inp.r) =
      Assn.free inp.hp2 adjSp * Assn.free (inp.hp2 + adjSp) (bud - adjSp + inp.r) := by
    rw [show bud + inp.r = adjSp + (bud - adjSp + inp.r) by wr_omega, Assn.free_add']
  sep_apply hfree1
  sep_step from ⟨inp.J, inp.S, inp.hS_nd, inp.jPtr, inp.sRenPtr, inp.hp2⟩ -- hp3 := namedAdjP(...)
  · have hhp3_eq : hp3 = inp.hp2 + adjSp := by dsimp only [adjSp, a] at hhp3 ⊢; wr_omega
    rw [← hhp3_eq]
    sep_step with hmode1 -- if mode == 1
    · -- Model mode (`mode = 1`)
      rw [hmode1] at hqout
      unfold IsRocQueryOutput at hqout
      simp only [one_ne_zero, ↓reduceIte] at hqout
      obtain ⟨entries, hnd', htbl_eq, hft⟩ := hqout
      wr_set m1Bud := rocBagSendUpMode1Bud C_tg a inp.d' (encodeFolioTable entries).length
      have hbud_eq : bud = rocBagSendUpBud C_tg a inp.d' inp.J.n inp.J.m (encodeFolioTable entries).length := by
        dsimp only [bud]; rw [htbl_eq]
      have hm1_le : m1Bud ≤ bud - adjSp := by
        have h1 : adjSp + m1Bud ≤ bud := by
          rw [hbud_eq]; unfold rocBagSendUpBud m1Bud rocBagSendUpMode1Bud; dsimp only [adjSp]; wr_omega
        wr_omega
      have hfree_m1 : Assn.free hp3 (bud - adjSp + inp.r) =
          Assn.free hp3 (m1Bud + (bud - adjSp - m1Bud + inp.r)) :=
        congrArg (Assn.free hp3) (by wr_omega)
      sep_apply hfree_m1
      rw [htbl_eq]
      sep_step from ⟨inp.d', inp.u, inp.k, inp.J, inp.S, inp.hS_nd, entries, inp.allHPtrs,
        inp.tblPtr, inp.hp2, inp.allHPtrArr, hp3, bud - adjSp - m1Bud + inp.r⟩ -- sendUp1P
      · have hblk := rocSendUp_adj_blk (namedAdjMatrix_length inp.J inp.S) hhp3_eq ‹_›
        have hdrop : Assn.free hp5 (bud - adjSp - m1Bud + inp.r) ≤ Assn.free hp5 inp.r * Assn.gc := by
          rw [Nat.add_comm (bud - adjSp - m1Bud) inp.r, Assn.free_add']
          exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
        sep_apply hblk
        sep_apply hdrop
        refine SE.ret (EvalsTo.reg _) rfl rfl ?_
        dsimp only [argRegs, Outcome.value, rocBagSendUpStageSpec, Expr.size]
        rw [show [inp.mode, inp.d', inp.u, inp.descPtr, inp.sRenPtr, inp.tblPtr,
          (encodeFolioTable entries).length, inp.allHPtrArr, inp.hp2, a, inp.jPtr, hp3,
          hp5].getD 12 0 = hp5 from rfl, htbl_eq]
        simp only [Assn.iSup_mul]
        refine Assn.le_iSup_of hPtr (Assn.le_iSup_of H ?_)
        have hhp5_le : hp5 ≤ inp.hp2 + rocBagSendUpBud C_tg a inp.d' inp.J.n inp.J.m
            (encodeFolioTable entries).length := by
          have h1 : hp5 ≤ hp3 + m1Bud := ‹_›
          wr_omega
        rw [pure_eq_one_pb (⟨trivial, by wr_omega, ‹_›, hhp5_le, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ :
            True ∧ inp.hp2 ≤ hPtr ∧ hPtr + H.encode.length ≤ hp5 ∧
            hp5 ≤ inp.hp2 + rocBagSendUpBud C_tg a inp.d' inp.J.n inp.J.m (encodeFolioTable entries).length ∧
            H.IsSimple ∧ a ≤ H.n ∧ H.n ≤ eBound (a, inp.d') ∧
            (∀ i < a, ∀ j < a, H.adj.Adj i j ↔ inp.J.adj.Adj (inp.S.getD i 0) (inp.S.getD j 0)) ∧
            folioVia H inp.S.toFinset (fun u => inp.S.idxOf u) (injOn_idxOf_toFinset inp.hS_nd) inp.d' =
              folio inp.J inp.S.toFinset inp.d'), one_mul]
        have hcred : 0 ≤ (bud : ℤ) - (rocBuildNamedAdjCost inp.J.n inp.J.m a : ℤ) - (m1Bud : ℤ) - 60 := by
          have h1 : rocBuildNamedAdjCost inp.J.n inp.J.m a + m1Bud + 60 ≤ bud := by
            rw [hbud_eq]; unfold rocBagSendUpBud m1Bud rocBagSendUpMode1Bud; wr_omega
          wr_omega
        refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by dsimp only [a, m1Bud] at hcred ⊢; wr_omega)) le_rfl).trans (le_of_eq ?_)
        simp only [List.prod_cons, List.prod_nil, mul_one]
        exact rocSendUpStage_re _ _ _ _ _ _ _ _ _ _
      · rwa [← htbl_eq]
      · dsimp only [a, m1Bud, adjSp] at hadjSp_le hhp3_eq hm1_le hhpW ⊢; wr_omega
    · -- Value mode (`mode = 0`)
      have hmode0 : inp.mode = 0 := by wr_omega
      rw [hmode0] at hqout
      unfold IsRocQueryOutput at hqout
      simp only [↓reduceIte] at hqout
      obtain ⟨rows, hnd', htbl_eq, hrows_ok⟩ := hqout
      wr_set m0Bud := rocBagSendUpMode0Bud C_tg a inp.d' (encodeConcreteRows rows).length
      have hbud_eq : bud = rocBagSendUpBud C_tg a inp.d' inp.J.n inp.J.m (encodeConcreteRows rows).length := by
        dsimp only [bud]; rw [htbl_eq]
      have hm0_le : m0Bud ≤ bud - adjSp := by
        have h1 : adjSp + m0Bud ≤ bud := by
          rw [hbud_eq]; unfold rocBagSendUpBud m0Bud rocBagSendUpMode0Bud; dsimp only [adjSp]; wr_omega
        wr_omega
      have hfree_m0 : Assn.free hp3 (bud - adjSp + inp.r) =
          Assn.free hp3 (m0Bud + (bud - adjSp - m0Bud + inp.r)) :=
        congrArg (Assn.free hp3) (by wr_omega)
      sep_apply hfree_m0
      rw [htbl_eq]
      sep_step from ⟨inp.d', inp.u, inp.k, inp.J, inp.S, inp.hS_nd, rows, inp.allHPtrs,
        inp.tblPtr, inp.hp2, inp.allHPtrArr, hp3, bud - adjSp - m0Bud + inp.r⟩ -- sendUp0P
      · have hblk := rocSendUp_adj_blk (namedAdjMatrix_length inp.J inp.S) hhp3_eq ‹_›
        have hdrop : Assn.free hp5 (bud - adjSp - m0Bud + inp.r) ≤ Assn.free hp5 inp.r * Assn.gc := by
          rw [Nat.add_comm (bud - adjSp - m0Bud) inp.r, Assn.free_add']
          exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
        sep_apply hblk
        sep_apply hdrop
        refine SE.ret (EvalsTo.reg _) rfl rfl ?_
        dsimp only [argRegs, Outcome.value, rocBagSendUpStageSpec, Expr.size]
        rw [show [inp.mode, inp.d', inp.u, inp.descPtr, inp.sRenPtr, inp.tblPtr,
          (encodeConcreteRows rows).length, inp.allHPtrArr, inp.hp2, a, inp.jPtr, hp3,
          hp5].getD 12 0 = hp5 from rfl, htbl_eq]
        simp only [Assn.iSup_mul]
        refine Assn.le_iSup_of hPtr (Assn.le_iSup_of H ?_)
        have hhp5_le : hp5 ≤ inp.hp2 + rocBagSendUpBud C_tg a inp.d' inp.J.n inp.J.m
            (encodeConcreteRows rows).length := by
          have h1 : hp5 ≤ hp3 + m0Bud := ‹_›
          wr_omega
        rw [pure_eq_one_pb (⟨trivial, by wr_omega, ‹_›, hhp5_le, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ :
            True ∧ inp.hp2 ≤ hPtr ∧ hPtr + H.encode.length ≤ hp5 ∧
            hp5 ≤ inp.hp2 + rocBagSendUpBud C_tg a inp.d' inp.J.n inp.J.m (encodeConcreteRows rows).length ∧
            H.IsSimple ∧ a ≤ H.n ∧ H.n ≤ eBound (a, inp.d') ∧
            (∀ i < a, ∀ j < a, H.adj.Adj i j ↔ inp.J.adj.Adj (inp.S.getD i 0) (inp.S.getD j 0)) ∧
            folioVia H inp.S.toFinset (fun u => inp.S.idxOf u) (injOn_idxOf_toFinset inp.hS_nd) inp.d' =
              folio inp.J inp.S.toFinset inp.d'), one_mul]
        have hcred : 0 ≤ (bud : ℤ) - (rocBuildNamedAdjCost inp.J.n inp.J.m a : ℤ) - (m0Bud : ℤ) - 60 := by
          have h1 : rocBuildNamedAdjCost inp.J.n inp.J.m a + m0Bud + 60 ≤ bud := by
            rw [hbud_eq]; unfold rocBagSendUpBud m0Bud rocBagSendUpMode0Bud; wr_omega
          wr_omega
        refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by dsimp only [a, m0Bud] at hcred ⊢; wr_omega)) le_rfl).trans (le_of_eq ?_)
        simp only [List.prod_cons, List.prod_nil, mul_one]
        exact rocSendUpStage_re _ _ _ _ _ _ _ _ _ _
      · rwa [← htbl_eq]
      · dsimp only [a, m0Bud, adjSp] at hadjSp_le hhp3_eq hm0_le hhpW ⊢; wr_omega
  · dsimp only [adjSp, a] at hadjSp_le hhpW ⊢; wr_omega

/-! ## Section 6: Pure folio transfer from Stage C to parent's `rocBagStep_props` -/

/-- Transfer the `tableToGraph` postcondition on `(J_u, S_u_ren)` to the exact `folioVia` equality
between `H_u` and `rocSubGraph u` along `S_u` required by `rocBagStep_props` at `u`'s parent. -/
theorem rocSendUp_child_folio_eq {G : Graph} {D : TreeDecomp} {d' : ℕ}
    (hT : D.tree.IsTree) (r u : Fin D.k) {dist high : List ℕ}
    {S : List ℕ} (hS_nd : S.Nodup) (hS_sub : ∀ v ∈ S, v ∈ bagFun D u.1)
    {J H : Graph}
    (hS_ren_nd : (S.map fun v => (bagFun D u.1).idxOf v).Nodup)
    (hH_fol : folioVia H (S.map fun v => (bagFun D u.1).idxOf v).toFinset
        (fun x => (S.map fun v => (bagFun D u.1).idxOf v).idxOf x)
        (injOn_idxOf_toFinset hS_ren_nd) d' =
      folio J (S.map fun v => (bagFun D u.1).idxOf v).toFinset d')
    (hJ_fol : folio J (S.map fun v => (bagFun D u.1).idxOf v).toFinset d' =
      folio (rocSubGraph G hT r dist high u) (S.map fun v => (bagFun D u.1).idxOf v).toFinset d')
    (hinj_sub : Set.InjOn (fun v => (rocSubVertList hT r u).idxOf v) (S.toFinset : Set ℕ)) :
    folioVia H S.toFinset (fun v => S.idxOf v) (injOn_idxOf_toFinset hS_nd) d' =
      folioVia (rocSubGraph G hT r dist high u) S.toFinset
        (fun v => (rocSubVertList hT r u).idxOf v) hinj_sub d' := by
  wr_set B := bagFun D u.1
  wr_set Sren := S.map fun v => B.idxOf v
  have hcomb : folioVia H Sren.toFinset (fun x => Sren.idxOf x) (injOn_idxOf_toFinset hS_ren_nd) d' =
      folio (rocSubGraph G hT r dist high u) Sren.toFinset d' := hH_fol.trans hJ_fol
  have hidx_eq : ∀ v ∈ S, Sren.idxOf (B.idxOf v) = S.idxOf v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hi' : i < Sren.length := by simpa [Sren] using hi
    have hget : Sren[i]'hi' = B.idxOf (S[i]'hi) := by simp [Sren]
    rw [← hget, List.Nodup.idxOf_getElem hS_ren_nd i hi', List.Nodup.idxOf_getElem hS_nd i hi]
  have hfin_eq : Sren.toFinset = S.toFinset.image (fun v => B.idxOf v) := by
    ext x; simp [Sren]
  have hinj_B : Set.InjOn (fun v => B.idxOf v) (S.toFinset : Set ℕ) := by
    intro a ha b hb hEq
    have haB := hS_sub a (List.mem_toFinset.mp ha)
    have hbB := hS_sub b (List.mem_toFinset.mp hb)
    dsimp only at hEq
    rw [← getD_idxOf_of_mem haB, ← getD_idxOf_of_mem hbB, hEq]
  rw [folioVia_eq_iff]
  intro R hR
  let R' : Row Sren.toFinset :=
    { n := R.n
      graph := R.graph
      label := fun x => (R.label x).image fun v => B.idxOf v
      label_subset := fun x => by
        rw [hfin_eq]; exact Finset.image_subset_image (R.label_subset x)
      label_disjoint := fun x y hxy => by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hz2
        have hab := hinj_B (R.label_subset x ha) (R.label_subset y hb) hEq.symm
        exact Finset.disjoint_left.mp (R.label_disjoint x y hxy) ha (hab ▸ hb) }
  have hR'_det : R'.detail ≤ d' := by
    have : R'.detail = R.detail := by unfold Row.detail; congr 1; ext x; simp [R']
    rwa [this]
  have hL : (R.map (fun v => S.idxOf v) (injOn_idxOf_toFinset hS_nd)).HasModel H ↔
      (R'.map (fun x => Sren.idxOf x) (injOn_idxOf_toFinset hS_ren_nd)).HasModel H := by
    have heq_img : S.toFinset.image (fun v => S.idxOf v) = Sren.toFinset.image (fun x => Sren.idxOf x) := by
      ext y; simp only [Finset.mem_image, hfin_eq, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨B.idxOf v, ⟨v, hv, rfl⟩, hidx_eq v (List.mem_toFinset.mp hv)⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, (hidx_eq v (List.mem_toFinset.mp hv)).symm⟩
    have heq_lbl : ∀ x : Fin R.n,
        (R.map (fun v => S.idxOf v) (injOn_idxOf_toFinset hS_nd)).label x =
        (R'.map (fun y => Sren.idxOf y) (injOn_idxOf_toFinset hS_ren_nd)).label x := fun x => by
      simp only [Row.map, R', Finset.image_image]
      exact Finset.image_congr fun v hv => (hidx_eq v (List.mem_toFinset.mp (R.label_subset x hv))).symm
    constructor
    · rintro ⟨N⟩
      exact ⟨RowModel.mk N.branch N.branch_subset N.branch_connected N.branch_disjoint
        (fun x => by
          have h := N.branch_inter_names x
          exact (congrArg (N.branch x ∩ ·) heq_img.symm).trans (h.trans (heq_lbl x)))
        N.has_join⟩
    · rintro ⟨N⟩
      exact ⟨RowModel.mk N.branch N.branch_subset N.branch_connected N.branch_disjoint
        (fun x => by
          have h := N.branch_inter_names x
          exact (congrArg (N.branch x ∩ ·) heq_img).trans (h.trans (heq_lbl x).symm))
        N.has_join⟩
  have hR_side : R'.HasModel (rocSubGraph G hT r dist high u) ↔
      (R.map (fun v => (rocSubVertList hT r u).idxOf v) hinj_sub).HasModel
        (rocSubGraph G hT r dist high u) := by
    have heq_img : Sren.toFinset = S.toFinset.image (fun v => (rocSubVertList hT r u).idxOf v) := by
      rw [hfin_eq]
      exact Finset.image_congr fun v hv =>
        (rocSubVertList_idxOf_bag hT r u (hS_sub v (List.mem_toFinset.mp hv))).symm
    have heq_lbl : ∀ x : Fin R.n, R'.label x =
        (R.map (fun v => (rocSubVertList hT r u).idxOf v) hinj_sub).label x := fun x => by
      simp only [Row.map, R']
      exact Finset.image_congr fun v hv =>
        (rocSubVertList_idxOf_bag hT r u (hS_sub v (List.mem_toFinset.mp (R.label_subset x hv)))).symm
    constructor
    · rintro ⟨N⟩
      exact ⟨RowModel.mk N.branch N.branch_subset N.branch_connected N.branch_disjoint
        (fun x => by
          have h := N.branch_inter_names x
          exact (congrArg (N.branch x ∩ ·) heq_img.symm).trans (h.trans (heq_lbl x)))
        N.has_join⟩
    · rintro ⟨N⟩
      exact ⟨RowModel.mk N.branch N.branch_subset N.branch_connected N.branch_disjoint
        (fun x => by
          have h := N.branch_inter_names x
          exact (congrArg (N.branch x ∩ ·) heq_img).trans (h.trans (heq_lbl x).symm))
        N.has_join⟩
  have hfol_mem : R'.HasModel (rocSubGraph G hT r dist high u) ↔
      (⟦R'⟧ : RowClass Sren.toFinset) ∈ folio (rocSubGraph G hT r dist high u) Sren.toFinset d' := by
    simp only [folio, Set.mem_ofPred_eq]
    exact ⟨fun hm => ⟨hR'_det, hm⟩, fun h => h.2⟩
  have hvia_mem : (R'.map (fun x => Sren.idxOf x) (injOn_idxOf_toFinset hS_ren_nd)).HasModel H ↔
      (⟦R'⟧ : RowClass Sren.toFinset) ∈
        folioVia H Sren.toFinset (fun x => Sren.idxOf x) (injOn_idxOf_toFinset hS_ren_nd) d' := by
    simp only [folioVia, Set.mem_ofPred_eq]
    exact ⟨fun hm => ⟨hR'_det, hm⟩, fun h => h.2⟩
  exact hL.trans (hvia_mem.trans (by rw [hcomb]; exact hfol_mem.symm.trans hR_side))

/-! ## Section 7: Linkable module `rocPostorderBagTopMod` -/

/-- Deterministic Word-RAM module bundling `rocStore6`, `rocMax2`, `rocComputeParams1`,
`rocComputeParams2`, `rocComputeParams`, `rocSumChildSepLens`, `rocBagAllocCh`,
`rocBagAssembleStage`, `rocBagProcessStage`, `rocBagSendUpMode1`, and `rocBagSendUpStage`. -/
def rocPostorderBagTopMod (evalM evalT evalEMax agOrder procBag tableToGraph : String) :
    Module String := ⟨[
  ("rocStore6", fun _ => rocStore6),
  ("rocMax2", fun _ => rocMax2),
  ("rocComputeParams1", fun idx => rocComputeParams1 (idx evalM) (idx evalT) (idx evalEMax)),
  ("rocComputeParams2", fun idx => rocComputeParams2 (idx "rocMax2") (idx agOrder)),
  ("rocComputeParams", fun idx => rocComputeParams (idx "rocMax2") (idx "rocComputeParams1")
    (idx "rocComputeParams2") (idx "rocStore5")),
  ("rocSumChildSepLens", fun _ => rocSumChildSepLens),
  ("rocBagAllocCh", fun idx => rocBagAllocCh (idx "rocSumChildSepLens") (idx "rocCopyChildSeps")
    (idx "rocComputeChBases")),
  ("rocBagAssemblePrep", fun idx => rocBagAssemblePrep (idx "rocBagAllocCh") (idx "rocStore7")),
  ("rocBagAssembleStage", fun idx => rocBagAssembleStage (idx "rocBagAssemblePrep")
    (idx "rocAssembleBag")),
  ("rocBagProcessUpdate", fun _ => rocBagProcessUpdate),
  ("rocBagProcessCall", fun idx => rocBagProcessCall (idx procBag)),
  ("rocBagProcessStage", fun idx => rocBagProcessStage (idx "rocBagProcessCall")
    (idx "rocBagProcessUpdate")),
  ("rocBagSendUpMode1", fun idx => rocBagSendUpMode1 (idx "rocStripWitnesses") (idx tableToGraph)),
  ("rocBagSendUpMode0", fun idx => rocBagSendUpMode0 (idx tableToGraph)),
  ("rocBagSendUpStage", fun idx => rocBagSendUpStage (idx "rocBuildNamedAdj")
    (idx "rocBagSendUpMode1") (idx "rocBagSendUpMode0"))
]⟩

theorem rocPostorderBagTopMod_noRand (evalM evalT evalEMax agOrder procBag tableToGraph : String) :
    (rocPostorderBagTopMod evalM evalT evalEMax agOrder procBag tableToGraph).NoRand := by
  unfold rocPostorderBagTopMod; wram_no_rand

end MinorDecomp

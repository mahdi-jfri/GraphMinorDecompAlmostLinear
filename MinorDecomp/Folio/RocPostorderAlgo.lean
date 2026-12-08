module

public import MinorDecomp.Folio.RocPostorderBag
public import MinorDecomp.Folio.RocPrepTree
import Mathlib.Computability.Primrec.List
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Bottom-up postorder DP loop for the rows-or-clique step of Lemma 14.1 (`RocPostorderAlgo`)

This file implements and verifies the bottom-up postorder dynamic-programming loop of
**the rows-or-clique step of Lemma 14.1** (Section 14) of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

1. **Superadditive & monotone `AlmostLinear` envelopes (`Section 2`):**
   - `rocSuperAdd T S`: supremum of `(ns.map T).sum` over all lists `ns` with `ns.sum ≤ S` and
     `ns.length ≤ S`, proved `AlmostLinear` via `sum_almostLinear_le`.
   - `rocTBagMono eBound T_bag`: monotone uniform envelope over `s < m` and `n ≤ N` of `T_bag`,
     proved `AlmostLinear` so every bag `u < k` gets a static budget `rocStaticBagBud` depending
     only on `RocPrepTreeOut` and `u`.
   - `rocPostLoopBud` and `almostLinear_rocPostLoopBud`.
2. **Bag records, `BagAssemblyView` construction, and postorder heap algebra (`Section 4`):**
   - `RocBagRec`, `RocBagRecValid`, `rocBagCoreAssn`, `rocPostLoopWork`.
   - `rocPendingPool_factor_children` (extracting `∏_{c ∈ C_u} H_c.encode` from the pending-child
     pool during Stage A and restoring it), `rocPostLoopWork_to_block` (collapsing all bags on
     early clique or value-mode exit), and `rocBagRec_to_bagAssemblyView` (building
     `BagAssemblyView` from a model-mode `RocBagRec`).
3. **Per-bag postorder step (`Section 5`):**
   - `rocPostInitDesc`: reads CSR slices for bag `u` from `hdrPtr` and writes `descPtr[0..5]`.
   - `rocPostRunAB`: runs `rocBagAssembleStage` then `rocBagProcessStage`.
   - `rocPostRunC`: when `flag = 0` and `u ≠ root`, runs `rocBagSendUpStage`.
   - `rocPostActiveBag`: combines `rocPostInitDesc`, `rocPostRunAB`, `rocPostRunC`.
   - `rocPostorderStep`: checks `mem[statePtr]` (early exit on `cliqueFlag = 1`), otherwise looks up
     `u = postOrd[idx]` and runs `rocPostActiveBag`.
4. **Full postorder loop (`Section 6`):**
   - `rocPostorderLoop`: partitions `[hpLoop, ...)` into `posBuf`, `allHPtrs`, `descPtrArr`,
     `statePtr` (all zero-initialized from `Assn.free`) and iterates `idx ∈ 0 .. k` calling
     `rocPostorderStep`.
   - `rocPostorderAlgoTopMod` and `NoRand`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Superadditive & monotone `AlmostLinear` envelopes and postorder budget -/

/-- Superadditive envelope of `T : ℕ → ℕ` at total size `S`: the supremum of `(ns.map T).sum`
over all lists `ns` with `ns.sum ≤ S` and `ns.length ≤ S`. -/
noncomputable def rocSuperAdd (T : ℕ → ℕ) (S : ℕ) : ℕ :=
  sSup { v : ℕ | ∃ ns : List ℕ, ns.sum ≤ S ∧ ns.length ≤ S ∧ v = (ns.map T).sum }

private lemma rocSuperAdd_bddAbove (T : ℕ → ℕ) (S : ℕ) :
    BddAbove { v : ℕ | ∃ ns : List ℕ, ns.sum ≤ S ∧ ns.length ≤ S ∧ v = (ns.map T).sum } := by
  refine ⟨S * (Finset.range (S + 1)).sup T, ?_⟩
  rintro v ⟨ns, hsum, hlen, rfl⟩
  have hstep : ∀ x ∈ ns, T x ≤ (Finset.range (S + 1)).sup T := fun x hx =>
    Finset.le_sup (f := T) (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (List.le_sum_of_mem hx) hsum)))
  have h1 : (ns.map T).sum ≤ ns.length * (Finset.range (S + 1)).sup T := by
    clear hsum hlen
    induction ns with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have ha := hstep a List.mem_cons_self
      have htl := ih fun x hx => hstep x (List.mem_cons_of_mem _ hx)
      wr_omega
  exact le_trans h1 (Nat.mul_le_mul_right _ hlen)

theorem le_rocSuperAdd (T : ℕ → ℕ) {ns : List ℕ} {S : ℕ}
    (hsum : ns.sum ≤ S) (hlen : ns.length ≤ S) :
    (ns.map T).sum ≤ rocSuperAdd T S :=
  le_csSup (rocSuperAdd_bddAbove T S) ⟨ns, hsum, hlen, rfl⟩

theorem almostLinear_rocSuperAdd {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    (hT : AlmostLinear T) : AlmostLinear (fun p S => rocSuperAdd (T p) S) := by
  obtain ⟨C, hC, hb⟩ := hT
  refine ⟨fun p k => 3 * C p k,
    Primrec.nat_mul.to_comp.comp (Computable.const 3) hC,
    fun p S k => ?_⟩
  have hne : ({ v : ℕ | ∃ ns : List ℕ, ns.sum ≤ S ∧ ns.length ≤ S ∧ v = (ns.map (T p)).sum }).Nonempty :=
    ⟨0, [], by simp, by simp, by simp⟩
  wr_set B : ℝ := ((3 * C p k : ℕ) : ℝ) * ((S : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))
  have hle_floor : rocSuperAdd (T p) S ≤ Nat.floor B := by
    apply csSup_le hne
    rintro v ⟨ns, hsum, hlen, rfl⟩
    exact Nat.le_floor (sum_almostLinear_le hb p ns S k hsum hlen)
  calc (rocSuperAdd (T p) S : ℝ) ≤ (Nat.floor B : ℝ) := Nat.cast_le.mpr hle_floor
    _ ≤ B := Nat.floor_le (by dsimp only [B]; positivity)

/-- Uniform maximum of `T_bag` over all separator sizes `s < rowsOrCliqueM h a`. -/
def rocTBagMax (eBound : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (p : ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  let h := p.1
  let a := p.2.1
  let d := p.2.2
  let d' := rowsOrCliqueD' d h
  let m := rowsOrCliqueM h a
  let eMax := rocEMaxOf eBound m d'
  (Finset.range m).sup fun s => T_bag (h, m, eMax, s, d') N

/-- Monotone envelope of `rocTBagMax` over all graph sizes `n ≤ N`. -/
def rocTBagMono (eBound : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (p : ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  (Finset.range (N + 1)).sup fun n => rocTBagMax eBound T_bag p n

theorem le_rocTBagMono (eBound : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    {h a d s n N : ℕ} (hs : s < rowsOrCliqueM h a) (hn : n ≤ N) :
    T_bag (h, rowsOrCliqueM h a, rocEMaxOf eBound (rowsOrCliqueM h a) (rowsOrCliqueD' d h), s,
      rowsOrCliqueD' d h) n ≤ rocTBagMono eBound T_bag (h, a, d) N := by
  have h1 : T_bag (h, rowsOrCliqueM h a, rocEMaxOf eBound (rowsOrCliqueM h a) (rowsOrCliqueD' d h), s,
      rowsOrCliqueD' d h) n ≤ rocTBagMax eBound T_bag (h, a, d) n :=
    Finset.le_sup (f := fun s' => T_bag (h, rowsOrCliqueM h a,
      rocEMaxOf eBound (rowsOrCliqueM h a) (rowsOrCliqueD' d h), s', rowsOrCliqueD' d h) n)
      (Finset.mem_range.mpr hs)
  have h2 : rocTBagMax eBound T_bag (h, a, d) n ≤ rocTBagMono eBound T_bag (h, a, d) N :=
    Finset.le_sup (f := fun n' => rocTBagMax eBound T_bag (h, a, d) n')
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact le_trans h1 h2

private lemma comp_pa_add {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x + g x) :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma comp_pa_mul {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x * g x) :=
  Primrec.nat_mul.to_comp.comp hf hg

private lemma comp_pa_pair_fst_snd1 {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun x : ℕ × ℕ × ℕ => f (x.1, x.2.1)) :=
  hf.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd))

private lemma comp_pa_d' : Computable (fun x : ℕ × ℕ × ℕ => rowsOrCliqueD' x.2.2 x.1) := by
  have heq : (fun x : ℕ × ℕ × ℕ => rowsOrCliqueD' x.2.2 x.1) =
      fun x => x.2.2 + (x.1 - x.2.2) := by funext x; unfold rowsOrCliqueD'; wr_omega
  rw [heq]
  have hfst : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have hd : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  exact comp_pa_add hd (Primrec.nat_sub.to_comp.comp hfst hd)

private lemma comp_pa_m : Computable (fun x : ℕ × ℕ × ℕ => rowsOrCliqueM x.1 x.2.1) :=
  comp_pa_pair_fst_snd1 computable_rowsOrCliqueM

private lemma pa_comp_pair2 {f : ℕ → ℕ → ℕ} {g h : ℕ × ℕ × ℕ → ℕ}
    (hf : Computable (fun p : ℕ × ℕ => f p.1 p.2))
    (hg : Computable g) (hh : Computable h) :
    Computable (fun x : ℕ × ℕ × ℕ => f (g x) (h x)) :=
  hf.comp (Computable.pair hg hh)

private lemma comp_pa_eMax {eBound : ℕ × ℕ → ℕ} (heB : Computable eBound) :
    Computable (fun x : ℕ × ℕ × ℕ =>
      rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1)) :=
  pa_comp_pair2 (computable_rocEMaxOf heB) comp_pa_m comp_pa_d'

private lemma comp_pa_ctgMax {C_tg : ℕ × ℕ → ℕ} (hC : Computable C_tg) :
    Computable (fun x : ℕ × ℕ × ℕ =>
      rocCtgMax C_tg (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1)) :=
  pa_comp_pair2 (computable_rocCtgMax hC) comp_pa_m comp_pa_d'

private lemma computable_range_sum_pa {α : Type} [Primcodable α] {g : α × ℕ → ℕ}
    (hg : Computable g) : Computable (fun p : α × ℕ => ((List.range p.2).map fun s => g (p.1, s)).sum) := by
  have hstep : Computable (fun x : (α × ℕ) × (ℕ × ℕ) => x.2.2 + g (x.1.1, x.2.1)) :=
    comp_pa_add (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  have hrec := Computable.nat_rec (f := fun p : α × ℕ => p.2) (g := fun _ : α × ℕ => 0)
    (h := fun (p : α × ℕ) (r : ℕ × ℕ) => r.2 + g (p.1, r.1))
    Computable.snd (Computable.const 0) hstep
  have heq : (fun p : α × ℕ => ((List.range p.2).map fun s => g (p.1, s)).sum) =
      fun p => Nat.rec (motive := fun _ => ℕ) 0 (fun s acc => acc + g (p.1, s)) p.2 := by
    funext ⟨a, n⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
  rwa [heq]

private lemma pa_comp_pair_id {α : Type} [Primcodable α] {f : α → ℕ → ℕ} {h : α → ℕ}
    (hf : Computable (fun p : α × ℕ => f p.1 p.2)) (hh : Computable h) :
    Computable (fun x : α => f x (h x)) :=
  hf.comp (Computable.pair Computable.id hh)

theorem almostLinear_rocTBagMono {eBound : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (heB : Computable eBound) (hT : AlmostLinear T_bag) :
    AlmostLinear (rocTBagMono eBound T_bag) := by
  obtain ⟨C, hC, hb⟩ := hT
  let C_sum : (ℕ × ℕ × ℕ) → ℕ → ℕ := fun p k =>
    let d' := rowsOrCliqueD' p.2.2 p.1
    let m := rowsOrCliqueM p.1 p.2.1
    let eMax := rocEMaxOf eBound m d'
    ((List.range m).map fun s => C (p.1, m, eMax, s, d') k).sum
  have hC_sum : Computable₂ C_sum := by
    let g : ((ℕ × ℕ × ℕ) × ℕ) × ℕ → ℕ := fun x =>
      let p := x.1.1; let k := x.1.2; let s := x.2
      let d' := rowsOrCliqueD' p.2.2 p.1
      let m := rowsOrCliqueM p.1 p.2.1
      let eMax := rocEMaxOf eBound m d'
      C (p.1, m, eMax, s, d') k
    have hg : Computable g := by
      have hp : Computable (fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => x.1.1) := Computable.fst.comp Computable.fst
      have hk : Computable (fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => x.1.2) := Computable.snd.comp Computable.fst
      have hs : Computable (fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => x.2) := Computable.snd
      have hh : Computable (fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => x.1.1.1) := Computable.fst.comp hp
      have hm : Computable (fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => rowsOrCliqueM x.1.1.1 x.1.1.2.1) :=
        comp_pa_m.comp hp
      have hd' : Computable (fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => rowsOrCliqueD' x.1.1.2.2 x.1.1.1) :=
        comp_pa_d'.comp hp
      have heM : Computable (fun x : ((ℕ × ℕ × ℕ) × ℕ) × ℕ =>
          rocEMaxOf eBound (rowsOrCliqueM x.1.1.1 x.1.1.2.1) (rowsOrCliqueD' x.1.1.2.2 x.1.1.1)) :=
        (comp_pa_eMax heB).comp hp
      exact hC.comp (Computable.pair hh (Computable.pair hm (Computable.pair heM (Computable.pair hs hd')))) hk
    have hsum : Computable (fun q : ((ℕ × ℕ × ℕ) × ℕ) × ℕ =>
        ((List.range q.2).map fun s => g (q.1, s)).sum) := computable_range_sum_pa hg
    have hm_pair : Computable (fun x : (ℕ × ℕ × ℕ) × ℕ => rowsOrCliqueM x.1.1 x.1.2.1) :=
      comp_pa_m.comp Computable.fst
    exact pa_comp_pair_id (f := fun x n => ((List.range n).map fun s => g (x, s)).sum) hsum hm_pair
  refine ⟨C_sum, hC_sum, fun p N k => ?_⟩
  wr_set d' := rowsOrCliqueD' p.2.2 p.1
  wr_set m := rowsOrCliqueM p.1 p.2.1
  wr_set eMax := rocEMaxOf eBound m d'
  have h1 : ∀ n ∈ Finset.range (N + 1),
      (rocTBagMax eBound T_bag p n : ℝ) ≤ (C_sum p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    intro n hn
    have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hrpow_mono : ((n : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) ≤ ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hn_le 2) (by positivity)
    have hmax_le : ∀ s ∈ Finset.range m,
        (T_bag (p.1, m, eMax, s, d') n : ℝ) ≤ (C_sum p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
      intro s hs
      have hCs : C (p.1, m, eMax, s, d') k ≤ C_sum p k :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨s, List.mem_range.mpr (Finset.mem_range.mp hs), rfl⟩)
      calc (T_bag (p.1, m, eMax, s, d') n : ℝ)
          ≤ (C (p.1, m, eMax, s, d') k : ℝ) * ((n : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := hb _ n k
        _ ≤ (C_sum p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
            mul_le_mul (Nat.cast_le.mpr hCs) hrpow_mono (by positivity) (Nat.cast_nonneg _)
    have hle_fl : rocTBagMax eBound T_bag p n ≤
        Nat.floor ((C_sum p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))) := by
      unfold rocTBagMax; apply Finset.sup_le; intro s hs
      exact Nat.le_floor (hmax_le s hs)
    exact le_trans (Nat.cast_le.mpr hle_fl) (Nat.floor_le (by positivity))
  have hle_fl : rocTBagMono eBound T_bag p N ≤
      Nat.floor ((C_sum p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))) := by
    unfold rocTBagMono; apply Finset.sup_le; intro n hn
    exact Nat.le_floor (h1 n hn)
  exact le_trans (Nat.cast_le.mpr hle_fl) (Nat.floor_le (by positivity))

/-- Static per-bag budget upper bound (both heap words and step credits) for one bag `u` with
bag length `bLen`, owned-edge length `oeLen`, separator length `sLen`, child degree `deg`,
total child separator length `totSc`, and static assembled-graph size bound `jBound`. -/
def rocStaticBagBud (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (h a d bLen oeLen sLen deg totSc jBound : ℕ) : ℕ :=
  let d' := rowsOrCliqueD' d h
  let m := rowsOrCliqueM h a
  let tb := rocTBagMono eBound T_bag (h, a, d) jBound
  let ctg := rocCtgMax C_tg m d'
  sLen + (17 * sLen + 10) +
  6 + rocBagAssembleStageTailSpace deg totSc sLen (2 + 2 * jBound) +
  rocBagAssembleStageCost bLen oeLen sLen deg totSc jBound +
  (tb + 200) +
  (m * m + jBound + (2 + tb) +
   rocBuildNamedAdjCost jBound jBound m +
   rocStripWitnessesCost tb +
   ctg * (tb + m * m + 1) + 300) + 600

/-- Static upper bound on `J_u.size` for bag `u` given `out : RocPrepTreeOut G X m` and `eMax`. -/
def rocBagJBound {G : Graph} {X : List ℕ} {m : ℕ} (out : RocPrepTreeOut G X m) (eMax u : ℕ) : ℕ :=
  (bagFun out.D u).length + (ownedEdgeIdsFun G out.dist out.high u).length +
    (childrenFun out.par out.r.1 out.D.k u).length * (eMax + eMax * eMax)

/-- Static per-bag budget specialized to bag `u` of `out : RocPrepTreeOut G X m`. -/
def rocBagBudAt (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    {G : Graph} {X : List ℕ} {m : ℕ} (out : RocPrepTreeOut G X m) (h d u : ℕ) : ℕ :=
  let d' := rowsOrCliqueD' d h
  let m0 := rowsOrCliqueM h X.length
  let eMax := rocEMaxOf eBound m0 d'
  let C := childrenFun out.par out.r.1 out.D.k u
  let sf := sepFun X out.r.1 out.high (bagFun out.D)
  let totSc := start (fun i => sf (C.getD i 0)) C.length
  rocStaticBagBud eBound C_tg T_bag h X.length d
    (bagFun out.D u).length
    (ownedEdgeIdsFun G out.dist out.high u).length
    (sf u).length C.length totSc
    (rocBagJBound out eMax u)

/-- Remaining static budget from postorder index `idx` to `k`. -/
def rocPostRemBud (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    {G : Graph} {X : List ℕ} {m : ℕ} (out : RocPrepTreeOut G X m) (h d idx : ℕ) : ℕ :=
  ((postorderList out.D.k out.dist |>.drop idx).map
    (rocBagBudAt eBound C_tg T_bag out h d)).sum

theorem rocPostRemBud_step (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    {G : Graph} {X : List ℕ} {m : ℕ} (out : RocPrepTreeOut G X m) (h d idx : ℕ)
    (hidx : idx < out.D.k) :
    rocPostRemBud eBound C_tg T_bag out h d idx =
      rocBagBudAt eBound C_tg T_bag out h d ((postorderList out.D.k out.dist).getD idx 0) +
      rocPostRemBud eBound C_tg T_bag out h d (idx + 1) := by
  have hlen : (postorderList out.D.k out.dist).length = out.D.k :=
    postorderList_length (Fin.pos out.r) out.dist
  have hidx' : idx < (postorderList out.D.k out.dist).length := by wr_omega
  unfold rocPostRemBud
  rw [List.drop_eq_getElem_cons hidx', List.map_cons, List.sum_cons,
    List.getD_eq_getElem _ _ hidx']

theorem rocPostRemBud_end (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    {G : Graph} {X : List ℕ} {m : ℕ} (out : RocPrepTreeOut G X m) (h d : ℕ) :
    rocPostRemBud eBound C_tg T_bag out h d out.D.k = 0 := by
  have hlen : (postorderList out.D.k out.dist).length = out.D.k :=
    postorderList_length (Fin.pos out.r) out.dist
  unfold rocPostRemBud
  rw [List.drop_eq_nil_of_le (by wr_omega)]; simp

/-- Total postorder loop budget as a pure function of `(h, a, d)` and `G.size`, independent of the
tree decomposition `D`. -/
noncomputable def rocPostLoopBud (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (p : ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  let h := p.1; let a := p.2.1; let d := p.2.2
  let d' := rowsOrCliqueD' d h
  let m := rowsOrCliqueM h a
  let eMax := rocEMaxOf eBound m d'
  let ctg := rocCtgMax C_tg m d'
  let L := C_lean m * (N + 1) + C'_lean * (N + a * a + 1)
  let S := L + N + L * (eMax + eMax * eMax + 1)
  (ctg + 250) * rocSuperAdd (rocTBagMono eBound T_bag (h, a, d)) S +
  (3000 * (ctg + 1) * (m * m + m + 1) + 5000) * (S + L + N + 1) + 5000

theorem almostLinear_rocPostLoopBud {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (hCl : Computable C_lean) (heB : Computable eBound) (hCtg : Computable C_tg)
    (hTbag : AlmostLinear T_bag) :
    AlmostLinear (rocPostLoopBud C_lean C'_lean eBound C_tg T_bag) := by
  have hSup : AlmostLinear (fun p S => rocSuperAdd (rocTBagMono eBound T_bag p) S) :=
    almostLinear_rocSuperAdd (almostLinear_rocTBagMono heB hTbag)
  let eF : ℕ × ℕ × ℕ → ℕ := fun p =>
    let eMax := rocEMaxOf eBound (rowsOrCliqueM p.1 p.2.1) (rowsOrCliqueD' p.2.2 p.1)
    eMax + eMax * eMax + 1
  have heF : Computable eF := by
    have he := comp_pa_eMax heB
    exact comp_pa_add (comp_pa_add he (comp_pa_mul he he)) (Computable.const 1)
  let lA : ℕ × ℕ × ℕ → ℕ := fun p => C_lean (rowsOrCliqueM p.1 p.2.1) + C'_lean
  let lB : ℕ × ℕ × ℕ → ℕ := fun p =>
    C_lean (rowsOrCliqueM p.1 p.2.1) + C'_lean * (p.2.1 * p.2.1 + 1)
  have hlA : Computable lA := comp_pa_add (hCl.comp comp_pa_m) (Computable.const C'_lean)
  have hlB : Computable lB := by
    have ha : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
    exact comp_pa_add (hCl.comp comp_pa_m)
      (comp_pa_mul (Computable.const C'_lean) (comp_pa_add (comp_pa_mul ha ha) (Computable.const 1)))
  let sA : ℕ × ℕ × ℕ → ℕ := fun p => lA p + 1 + lA p * eF p
  let sB : ℕ × ℕ × ℕ → ℕ := fun p => lB p + lB p * eF p
  have hsA : Computable sA := comp_pa_add (comp_pa_add hlA (Computable.const 1)) (comp_pa_mul hlA heF)
  have hsB : Computable sB := comp_pa_add hlB (comp_pa_mul hlB heF)
  have hS_eq : ∀ p N,
      let m := rowsOrCliqueM p.1 p.2.1
      let L := C_lean m * (N + 1) + C'_lean * (N + p.2.1 * p.2.1 + 1)
      L + N + L * eF p = sA p * N + sB p := fun p N => by
    dsimp only [lA, lB, sA, sB]; ring
  have hSup_lin : AlmostLinear (fun p N => rocSuperAdd (rocTBagMono eBound T_bag p) (sA p * N + sB p)) :=
    AlmostLinear.comp_size_linear hsA hsB hSup
  let c1 : ℕ × ℕ × ℕ → ℕ := fun p =>
    rocCtgMax C_tg (rowsOrCliqueM p.1 p.2.1) (rowsOrCliqueD' p.2.2 p.1) + 250
  have hc1 : Computable c1 := comp_pa_add (comp_pa_ctgMax hCtg) (Computable.const 250)
  let c2 : ℕ × ℕ × ℕ → ℕ := fun p =>
    let m := rowsOrCliqueM p.1 p.2.1
    let ctg := rocCtgMax C_tg m (rowsOrCliqueD' p.2.2 p.1)
    3000 * (ctg + 1) * (m * m + m + 1) + 5000
  have hc2 : Computable c2 := by
    have hm := comp_pa_m
    have hctg := comp_pa_ctgMax hCtg
    exact comp_pa_add
      (comp_pa_mul (comp_pa_mul (Computable.const 3000) (comp_pa_add hctg (Computable.const 1)))
        (comp_pa_add (comp_pa_add (comp_pa_mul hm hm) hm) (Computable.const 1)))
      (Computable.const 5000)
  have hterm1 : AlmostLinear (fun p N => c1 p * rocSuperAdd (rocTBagMono eBound T_bag p) (sA p * N + sB p)) :=
    AlmostLinear.mul_left hc1 hSup_lin
  have hterm2 : AlmostLinear (fun p N =>
      c2 p * ((sA p + lA p + 1) * N + (sB p + lB p + 1)) + 5000) :=
    AlmostLinear.add
      (AlmostLinear.mul_left hc2
        (AlmostLinear.linear
          (comp_pa_add (comp_pa_add hsA hlA) (Computable.const 1))
          (comp_pa_add (comp_pa_add hsB hlB) (Computable.const 1))))
      (AlmostLinear.const 5000)
  refine AlmostLinear.of_le (fun p N => ?_) (AlmostLinear.add hterm1 hterm2)
  unfold rocPostLoopBud
  dsimp only [c1, c2]
  have hS := hS_eq p N
  dsimp only [eF] at hS
  rw [hS]
  have hL : C_lean (rowsOrCliqueM p.1 p.2.1) * (N + 1) +
      C'_lean * (N + p.2.1 * p.2.1 + 1) = lA p * N + lB p := by
    dsimp only [lA, lB]; ring
  rw [hL]
  have hlin : (sA p * N + sB p) + (lA p * N + lB p) + N + 1 =
      (sA p + lA p + 1) * N + (sB p + lB p + 1) := by ring
  rw [hlin, show (p.1, p.2.1, p.2.2) = p from rfl, Nat.add_assoc]

private lemma rocStaticBagBud_le_500 (m ctg tb bL oL sL dg tS jB : ℕ)
    (h4 : 1 ≤ m) (hs : sL ≤ m) (htot : tS ≤ dg * m) :
    sL + (17 * sL + 10) +
    6 + (7 + (dg + 1 + tS + dg + dg + 2) + sL + (2 + 2 * jB)) +
    (60 * dg + 30 + (75 * dg + 30 * tS + 50) + (95 * dg + 55) + 120 +
      (80 * bL + 90 * oL + 50 * sL + 115 * dg + 50 * tS + 135 * jB + 410) + 220) +
    (tb + 200) +
    (m * m + jB + (2 + tb) +
     (40 * jB + 85 * jB + 40 * m + 150) +
     (230 * tb + 120) +
     ctg * (tb + m * m + 1) + 300) + 600 ≤
      (ctg + 250) * tb +
      (500 * (ctg + 1) * (m * m + m + 1) + 1200) * (bL + oL + dg + jB + 1) := by
  have h1 : tS ≤ (m * m + m + 1) * dg := by wr_nlinarith
  have h2 : ctg * (tb + m * m + 1) = ctg * tb + ctg * (m * m + 1) := by ring
  have h3 : ctg * (m * m + 1) ≤ (ctg + 1) * (m * m + m + 1) := by wr_nlinarith
  have h5 : m * m ≤ (ctg + 1) * (m * m + m + 1) := by wr_nlinarith
  have h6 : m ≤ (ctg + 1) * (m * m + m + 1) := by wr_nlinarith
  have h7 : 3 ≤ (ctg + 1) * (m * m + m + 1) := by wr_nlinarith
  have ht : (ctg + 250) * tb = ctg * tb + 250 * tb := by ring
  have hu : (500 * (ctg + 1) * (m * m + m + 1) + 1200) * (bL + oL + dg + jB + 1) =
      500 * ((ctg + 1) * (m * m + m + 1) * bL) + 500 * ((ctg + 1) * (m * m + m + 1) * oL) +
      500 * ((ctg + 1) * (m * m + m + 1) * dg) + 500 * ((ctg + 1) * (m * m + m + 1) * jB) +
      500 * ((ctg + 1) * (m * m + m + 1)) + 1200 * (bL + oL + dg + jB + 1) := by ring
  have h9 : (m * m + m + 1) * dg ≤ (ctg + 1) * (m * m + m + 1) * dg := by wr_nlinarith
  wr_omega

private lemma rocLoopLinCmp (ctg m S L Gsize Gn k : ℕ)
    (h4 : 1 ≤ m) (hGn : Gn ≤ Gsize) (hk : k ≤ L) :
    (500 * (ctg + 1) * (m * m + m + 1) + 1200) * (3 * (S + L + Gsize)) +
      Gn + 2 * k + 200 * k + 500 ≤
      (3000 * (ctg + 1) * (m * m + m + 1) + 5000) * (S + L + Gsize + 1) + 5000 := by
  have h1 : 1 ≤ (ctg + 1) * (m * m + m + 1) := by wr_nlinarith
  wr_nlinarith

theorem rocPostRemBud_zero_le_loopBud {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    (hk_le : out.D.k ≤ C_lean (rowsOrCliqueM h X.length) * (G.size + 1) +
        C'_lean * (G.size + X.length * X.length + 1))
    (hb_le : totalBagSize out.D ≤ C_lean (rowsOrCliqueM h X.length) * (G.size + 1) +
        C'_lean * (G.size + X.length * X.length + 1)) :
    rocPostRemBud eBound C_tg T_bag out h d 0 + G.n + 2 * out.D.k + 200 * out.D.k + 500 ≤
      rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (h, X.length, d) G.size := by
  let m := rowsOrCliqueM h X.length
  let d' := rowsOrCliqueD' d h
  let eMax := rocEMaxOf eBound m d'
  let ctg := rocCtgMax C_tg m d'
  let L := C_lean m * (G.size + 1) + C'_lean * (G.size + X.length * X.length + 1)
  let S := L + G.size + L * (eMax + eMax * eMax + 1)
  let sf := sepFun X out.r.1 out.high (bagFun out.D)
  have hk_le' : out.D.k ≤ L := hk_le
  have hb_le' : totalBagSize out.D ≤ L := hb_le
  have hXm : X.length < m := lt_rowsOrCliqueM h X.length
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  have hperm : (postorderList out.D.k out.dist).Perm (List.range out.D.k) :=
    postorderList_perm hk_pos out.dist
  have hrem0 : rocPostRemBud eBound C_tg T_bag out h d 0 =
      ((List.range out.D.k).map (rocBagBudAt eBound C_tg T_bag out h d)).sum := by
    unfold rocPostRemBud; rw [List.drop_zero]
    exact (hperm.map _).sum_eq
  have hhigh_lt : ∀ v < G.n, out.high.getD v 0 < out.D.k := fun v hv => by
    rw [out.hhigh v hv]; exact (highestBag out.hD_G out.r v hv).2
  -- Sum of `bagFun` lengths = `totalBagSize out.D ≤ L`
  have hsum_B : ((List.range out.D.k).map fun u => (bagFun out.D u).length).sum = totalBagSize out.D := by
    rw [totalBagSize_eq_sum]
    change ((List.range out.D.bags.length).map fun u => (out.D.bags.getD u []).length).sum =
      (out.D.bags.map List.length).sum
    suffices ∀ L0 : List (List ℕ), ((List.range L0.length).map fun u => (L0.getD u []).length).sum =
        (L0.map List.length).sum from this out.D.bags
    intro L0; induction L0 with
    | nil => simp
    | cons b tl ih =>
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
        List.map_map, Function.comp_def]
      exact congrArg (b.length + ·) ih
  -- Sum of `ownedEdgeIdsFun` lengths = `G.m`
  have hsum_OE : ((List.range out.D.k).map fun u => (ownedEdgeIdsFun G out.dist out.high u).length).sum = G.m := by
    have hst : ∀ n, ((List.range n).map fun u => (ownedEdgeIdsFun G out.dist out.high u).length).sum =
        start (ownedEdgeIdsFun G out.dist out.high) n := by
      intro n; induction n with
      | zero => simp [start]
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, start_succ]
    rw [hst]
    have hlt_own : ∀ e ∈ ownedEdgePairs G out.dist out.high, e.1 < out.D.k := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      have hj_lt : j < G.m := List.mem_range.mp hj
      have hge := hG _ (List.getElem_mem hj_lt)
      dsimp only; rw [List.getD_eq_getElem _ _ hj_lt]; dsimp only [rocEdgeOwner]; split_ifs
      · exact hhigh_lt _ hge.2
      · exact hhigh_lt _ hge.1
    rw [ownedEdgeIdsFun, start_adjOf_eq hlt_own, length_ownedEdgePairs]
  -- Sum of `childrenFun` lengths = `out.D.k - 1`
  have hsum_C : ((List.range out.D.k).map fun u => (childrenFun out.par out.r.1 out.D.k u).length).sum = out.D.k - 1 := by
    have hst : ∀ n, ((List.range n).map fun u => (childrenFun out.par out.r.1 out.D.k u).length).sum =
        start (childrenFun out.par out.r.1 out.D.k) n := by
      intro n; induction n with
      | zero => simp [start]
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, start_succ]
    rw [hst]
    have hlt_ch : ∀ e ∈ childrenPairs out.par out.r.1 out.D.k, e.1 < out.D.k := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      have ht_lt : t < out.D.k := List.mem_range.mp (List.mem_filter.mp ht).1
      have hne : t ≠ out.r.1 := of_decide_eq_true (List.mem_filter.mp ht).2
      exact (out.hpar.2 ⟨t, ht_lt⟩ (fun hEq => hne (congrArg Fin.val hEq))).1
    rw [childrenFun, start_adjOf_eq hlt_ch, length_childrenPairs out.r.2]
  -- Sum of `rocBagJBound` ≤ `S`
  have hsum_JB : ((List.range out.D.k).map (rocBagJBound out eMax)).sum ≤ S := by
    have h1 : ((List.range out.D.k).map (rocBagJBound out eMax)).sum =
        ((List.range out.D.k).map fun u => (bagFun out.D u).length).sum +
        ((List.range out.D.k).map fun u => (ownedEdgeIdsFun G out.dist out.high u).length).sum +
        ((List.range out.D.k).map fun u => (childrenFun out.par out.r.1 out.D.k u).length).sum *
          (eMax + eMax * eMax) := by
      suffices ∀ n, ((List.range n).map (rocBagJBound out eMax)).sum =
          ((List.range n).map fun u => (bagFun out.D u).length).sum +
          ((List.range n).map fun u => (ownedEdgeIdsFun G out.dist out.high u).length).sum +
          ((List.range n).map fun u => (childrenFun out.par out.r.1 out.D.k u).length).sum *
            (eMax + eMax * eMax) from this out.D.k
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, rocBagJBound, Nat.add_mul] at ih ⊢
        wr_omega
    rw [h1, hsum_B, hsum_OE, hsum_C]
    have hGm : G.m ≤ G.size := by unfold Graph.size; wr_omega
    have hmul : (out.D.k - 1) * (eMax + eMax * eMax) ≤ L * (eMax + eMax * eMax + 1) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    dsimp only [S]; wr_omega
  -- Apply `le_rocSuperAdd` to the `T_bag` sum
  have hTsum_le : ((List.range out.D.k).map fun u =>
        rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax u)).sum ≤
      rocSuperAdd (rocTBagMono eBound T_bag (h, X.length, d)) S := by
    have hmap : ((List.range out.D.k).map fun u =>
          rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax u)) =
        ((List.range out.D.k).map (rocBagJBound out eMax)).map
          (rocTBagMono eBound T_bag (h, X.length, d)) := by
      rw [List.map_map]; rfl
    rw [hmap]
    apply le_rocSuperAdd
    · exact hsum_JB
    · simp only [List.length_map, List.length_range]
      dsimp only [S]; wr_omega
  rw [hrem0]
  unfold rocPostLoopBud; dsimp only
  have hGn : G.n ≤ G.size := by unfold Graph.size; wr_omega
  have hGm : G.m ≤ G.size := by unfold Graph.size; wr_omega
  have h1 : (ctg + 250) * ((List.range out.D.k).map fun u =>
        rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax u)).sum ≤
      (ctg + 250) * rocSuperAdd (rocTBagMono eBound T_bag (h, X.length, d)) S :=
    Nat.mul_le_mul_left _ hTsum_le
  have hper' : ∀ u < out.D.k,
      rocBagBudAt eBound C_tg T_bag out h d u ≤
        (ctg + 250) * rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax u) +
        (500 * (ctg + 1) * (m * m + m + 1) + 1200) *
          ((bagFun out.D u).length + (ownedEdgeIdsFun G out.dist out.high u).length +
           (childrenFun out.par out.r.1 out.D.k u).length + rocBagJBound out eMax u + 1) := by
    intro u hu
    have hs_lt : (sf u).length < m :=
      sepFun_length_lt out.hLean out.r out.hpar out.hhigh_lean hXnd hXm out.hBnd ⟨u, hu⟩
    have htot : start (fun i => sf ((childrenFun out.par out.r.1 out.D.k u).getD i 0))
        (childrenFun out.par out.r.1 out.D.k u).length ≤
        (childrenFun out.par out.r.1 out.D.k u).length * m := by
      wr_set C := childrenFun out.par out.r.1 out.D.k u
      suffices ∀ j ≤ C.length, start (fun i => sf (C.getD i 0)) j ≤ j * m from this C.length le_rfl
      intro j hj; induction j with
      | zero => simp [start]
      | succ j ih =>
        rw [start_succ, Nat.add_mul, Nat.one_mul]
        have hcm : C.getD j 0 ∈ C := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have hc_lt : C.getD j 0 < out.D.k := (mem_childrenFun_iff.mp hcm).1
        have hsc : (sf (C.getD j 0)).length < m :=
          sepFun_length_lt out.hLean out.r out.hpar out.hhigh_lean hXnd hXm out.hBnd ⟨_, hc_lt⟩
        have := ih (by wr_omega); wr_omega
    unfold rocBagBudAt rocStaticBagBud rocBagAssembleStageTailSpace rocBagAllocChSpace
      rocBagAssembleStageCost rocBagAllocChCost rocSumChildSepLensCost
      rocCopyChildSepsCost rocComputeChBasesCost rocAssembleBagCost
      rocBuildNamedAdjCost rocStripWitnessesCost
    dsimp only
    exact rocStaticBagBud_le_500 m ctg
      (rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax u))
      (bagFun out.D u).length (ownedEdgeIdsFun G out.dist out.high u).length
      (sf u).length (childrenFun out.par out.r.1 out.D.k u).length
      (start (fun i => sf ((childrenFun out.par out.r.1 out.D.k u).getD i 0))
        (childrenFun out.par out.r.1 out.D.k u).length)
      (rocBagJBound out eMax u)
      (one_le_rowsOrCliqueM h X.length) (by wr_omega) htot
  have hsum_all' :
      ((List.range out.D.k).map (rocBagBudAt eBound C_tg T_bag out h d)).sum ≤
        (ctg + 250) * ((List.range out.D.k).map fun u =>
          rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax u)).sum +
        (500 * (ctg + 1) * (m * m + m + 1) + 1200) *
          (totalBagSize out.D + G.m + (out.D.k - 1) +
           ((List.range out.D.k).map (rocBagJBound out eMax)).sum + out.D.k) := by
    rw [← hsum_B, ← hsum_OE, ← hsum_C]
    suffices ∀ n ≤ out.D.k,
        ((List.range n).map (rocBagBudAt eBound C_tg T_bag out h d)).sum ≤
          (ctg + 250) * ((List.range n).map fun u =>
            rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax u)).sum +
          (500 * (ctg + 1) * (m * m + m + 1) + 1200) *
            (((List.range n).map fun u => (bagFun out.D u).length).sum +
             ((List.range n).map fun u => (ownedEdgeIdsFun G out.dist out.high u).length).sum +
             ((List.range n).map fun u => (childrenFun out.par out.r.1 out.D.k u).length).sum +
             ((List.range n).map (rocBagJBound out eMax)).sum + n) from this out.D.k le_rfl
    intro n hn; induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      have h1' := ih (by wr_omega); have h2' := hper' n (by wr_omega)
      wr_set A := 500 * (ctg + 1) * (m * m + m + 1) + 1200
      have hm1 : (ctg + 250) * (((List.range n).map fun u =>
            rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax u)).sum +
            rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax n)) =
          (ctg + 250) * ((List.range n).map fun u =>
            rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax u)).sum +
          (ctg + 250) * rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax n) :=
        Nat.mul_add _ _ _
      have hm2 : A * ((((List.range n).map fun u => (bagFun out.D u).length).sum + (bagFun out.D n).length) +
            (((List.range n).map fun u => (ownedEdgeIdsFun G out.dist out.high u).length).sum +
              (ownedEdgeIdsFun G out.dist out.high n).length) +
            (((List.range n).map fun u => (childrenFun out.par out.r.1 out.D.k u).length).sum +
              (childrenFun out.par out.r.1 out.D.k n).length) +
            (((List.range n).map (rocBagJBound out eMax)).sum + rocBagJBound out eMax n) + (n + 1)) =
          A * (((List.range n).map fun u => (bagFun out.D u).length).sum +
            ((List.range n).map fun u => (ownedEdgeIdsFun G out.dist out.high u).length).sum +
            ((List.range n).map fun u => (childrenFun out.par out.r.1 out.D.k u).length).sum +
            ((List.range n).map (rocBagJBound out eMax)).sum + n) +
          A * ((bagFun out.D n).length + (ownedEdgeIdsFun G out.dist out.high n).length +
            (childrenFun out.par out.r.1 out.D.k n).length + rocBagJBound out eMax n + 1) := by ring
      rw [hm1, hm2]; wr_omega
  have htot_le : totalBagSize out.D + G.m + (out.D.k - 1) +
      ((List.range out.D.k).map (rocBagJBound out eMax)).sum + out.D.k ≤
      3 * (S + L + G.size) := by wr_omega
  have hlin_cmp := rocLoopLinCmp ctg m S L G.size G.n out.D.k
    (one_le_rowsOrCliqueM h X.length) hGn hk_le'
  have h2 := Nat.mul_le_mul_left (500 * (ctg + 1) * (m * m + m + 1) + 1200) htot_le
  dsimp only [S, L, ctg, m, d', eMax] at h1 h2 hlin_cmp hsum_all' ⊢
  wr_omega

/-! ## Section 2: Bag records, `BagAssemblyView`, and postorder heap algebra -/

private lemma block_merge_pa {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Assn.block a (b - a) * Assn.block b (c - b) = Assn.block a (c - a) := by
  have h1 : Assn.block a (b - a) * Assn.block (a + (b - a)) (c - b) =
      Assn.block a ((b - a) + (c - b)) := (Assn.block_add a (b - a) (c - b)).symm
  rw [show a + (b - a) = b by wr_omega, show (b - a) + (c - b) = c - a by wr_omega] at h1
  exact h1

private lemma list_le_block_sub_pa {a b : ℕ} {l : List ℕ} (hl : a + l.length = b) :
    Assn.list a l ≤ Assn.block a (b - a) :=
  Assn.list_le_block (by wr_omega)

private lemma pure_eq_one_pa {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  rw [show P = True from propext (iff_true_intro h), Assn.pure_true]

@[irreducible] private def paOpaque (A : Assn) : Assn := A

private lemma paOpaque_eq (A : Assn) : A = paOpaque A := by
  unfold paOpaque; rfl

/-- Non-dependent record for a single processed bag `u < k` during the postorder pass.
Bag `u` occupies `[bagStart, hpEnd)` with a private copy of `S_u` at `bagStart`,
the 13-word descriptor at `descPtr = bagStart + |S_u|`, Stage A ending at `hp1`, Stage B ending
at `hp2`, and Stage C (for `u ≠ r`) ending at `hpEnd`. -/
structure RocBagRec where
  bagStart : ℕ
  hp1 : ℕ
  hp2 : ℕ
  hpEnd : ℕ
  tblPtr : ℕ
  tbl : List ℕ
  chGraphs : List Graph
  chGPtrs : List ℕ
  hPtr : ℕ
  H : Graph

/-- Default empty record (used for unprocessed bags). -/
def RocBagRec.empty : RocBagRec :=
  ⟨0, 0, 0, 0, 0, [], [], [], 0, ⟨0, []⟩⟩

/-- Mathematical validity of a processed bag record `rec` at bag `u < out.D.k`. -/
def RocBagRecValid (eBound : ℕ × ℕ → ℕ) {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) (mode _h d' : ℕ) (u : ℕ) (rec : RocBagRec) : Prop :=
  let B := bagFun out.D u
  let OE := ownedEdgeIdsFun G out.dist out.high u
  let sf := sepFun X out.r.1 out.high (bagFun out.D)
  let S := sf u
  let C := childrenFun out.par out.r.1 out.D.k u
  let chSeps := C.map sf
  let totSc := start (fun i => sf (C.getD i 0)) C.length
  let J := rocAssembledGraph G B OE chSeps rec.chGraphs
  let eMax := rocEMaxOf eBound m d'
  let descPtr := rec.bagStart + S.length
  let scOff := descPtr + 13
  let scVal := scOff + C.length + 1
  let basePtr := scVal + totSc
  let chGPtrArr := basePtr + C.length
  let sRenPtr := chGPtrArr + C.length + 2
  let jPtr := sRenPtr + S.length
  rec.hp1 = jPtr + J.encode.length ∧
  rec.hp1 + 3 ≤ rec.tblPtr ∧ rec.tblPtr + rec.tbl.length ≤ rec.hp2 ∧
  rec.hp2 ≤ rec.hpEnd ∧
  rec.chGraphs.length = C.length ∧
  rec.chGPtrs.length = C.length ∧
  (∀ i < C.length, (rec.chGraphs.getD i ⟨0, []⟩).IsSimple ∧
    (chSeps.getD i []).length ≤ (rec.chGraphs.getD i ⟨0, []⟩).n ∧
    (rec.chGraphs.getD i ⟨0, []⟩).n ≤ eMax) ∧
  J.IsValid ∧
  (∀ hu : u < out.D.k,
    folio J (S.map fun v => B.idxOf v).toFinset d' =
      folio (rocSubGraph G out.hLean.1.2.2.1 out.r out.dist out.high ⟨u, hu⟩)
        (S.map fun v => B.idxOf v).toFinset d') ∧
  IsRocQueryOutput mode J (S.map fun v => B.idxOf v) d' rec.tbl ∧
  (u ≠ out.r.1 →
    rec.hp2 ≤ rec.hPtr ∧ rec.hPtr + rec.H.encode.length ≤ rec.hpEnd ∧
    rec.H.IsSimple ∧ S.length ≤ rec.H.n ∧ rec.H.n ≤ eBound (S.length, d') ∧
    (∀ i < S.length, ∀ j < S.length,
      rec.H.adj.Adj i j ↔ J.adj.Adj (B.idxOf (S.getD i 0)) (B.idxOf (S.getD j 0))) ∧
    ∀ (hu : u < out.D.k) (hS_nd : S.Nodup)
      (hinj : Set.InjOn (fun v => (rocSubVertList out.hLean.1.2.2.1 out.r ⟨u, hu⟩).idxOf v) S.toFinset),
      folioVia rec.H S.toFinset (fun v => S.idxOf v) (injOn_idxOf_toFinset hS_nd) d' =
        folioVia (rocSubGraph G out.hLean.1.2.2.1 out.r out.dist out.high ⟨u, hu⟩) S.toFinset
          (fun v => (rocSubVertList out.hLean.1.2.2.1 out.r ⟨u, hu⟩).idxOf v) hinj d') ∧
  (u = out.r.1 → rec.hpEnd = rec.hp2)

/-- Heap ownership of bag `u` inside `[rec.bagStart, rec.hpEnd)` excluding `rec.H.encode` (which
lives in the postorder pending-child pool for `u ≠ r`) and excluding `B, OE` (which live in
the global CSRs during the loop). Note `S_u` is privately copied at `rec.bagStart`. -/
def rocBagCoreAssn (G : Graph) {X : List ℕ} {m : ℕ} (out : RocPrepTreeOut G X m)
    (u : ℕ) (rec : RocBagRec) : Assn :=
  let B := bagFun out.D u
  let OE := ownedEdgeIdsFun G out.dist out.high u
  let sf := sepFun X out.r.1 out.high (bagFun out.D)
  let S := sf u
  let C := childrenFun out.par out.r.1 out.D.k u
  let chSeps := C.map sf
  let totSc := start (fun i => sf (C.getD i 0)) C.length
  let J := rocAssembledGraph G B OE chSeps rec.chGraphs
  let bPtr := out.bvPtr + start (bagFun out.D) u
  let oePtr := out.oeVal + start (ownedEdgeIdsFun G out.dist out.high) u
  let sCopyPtr := rec.bagStart
  let descPtr := rec.bagStart + S.length
  let scOff := descPtr + 13
  let scVal := scOff + C.length + 1
  let basePtr := scVal + totSc
  let chGPtrArr := basePtr + C.length
  let st2 := chGPtrArr + C.length
  let sRenPtr := st2 + 2
  let jPtr := sRenPtr + S.length
  Assn.list sCopyPtr S *
  Assn.list descPtr [B.length, bPtr, OE.length, oePtr, S.length, sCopyPtr,
    C.length, scOff, scVal, basePtr, chGPtrArr, jPtr, rec.tblPtr] *
  Assn.adj scOff scVal C.length (fun i => (chSeps.getD i []).map B.idxOf) *
  Assn.list basePtr (rocChBases B.length chSeps rec.chGraphs) *
  Assn.list chGPtrArr rec.chGPtrs *
  Assn.block st2 2 *
  Assn.list sRenPtr (S.map fun v => B.idxOf v) *
  Assn.list jPtr J.encode *
  Assn.block rec.hp1 (rec.tblPtr - rec.hp1) *
  Assn.list rec.tblPtr rec.tbl *
  Assn.block (rec.tblPtr + rec.tbl.length) (rec.hp2 - (rec.tblPtr + rec.tbl.length)) *
  (if u = out.r.1 then (1 : Assn)
   else Assn.block rec.hp2 (rec.hPtr - rec.hp2) *
        Assn.block (rec.hPtr + rec.H.encode.length) (rec.hpEnd - (rec.hPtr + rec.H.encode.length)))

/-- Collapse `rocBagCoreAssn u` together with `Assn.list rec.hPtr rec.H.encode` (for `u ≠ r`)
into the single contiguous block `Assn.block rec.bagStart (rec.hpEnd - rec.bagStart)`. -/
theorem rocBagCoreAssn_to_block {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) {u : ℕ} {rec : RocBagRec}
    (hcgLen : rec.chGraphs.length = (childrenFun out.par out.r.1 out.D.k u).length)
    (hcpLen : rec.chGPtrs.length = (childrenFun out.par out.r.1 out.D.k u).length)
    (hhp1 : rec.hp1 = rec.bagStart + (sepFun X out.r.1 out.high (bagFun out.D) u).length +
      13 + (childrenFun out.par out.r.1 out.D.k u).length + 1 +
      start (fun i => sepFun X out.r.1 out.high (bagFun out.D)
        ((childrenFun out.par out.r.1 out.D.k u).getD i 0))
        (childrenFun out.par out.r.1 out.D.k u).length +
      (childrenFun out.par out.r.1 out.D.k u).length +
      (childrenFun out.par out.r.1 out.D.k u).length + 2 +
      (sepFun X out.r.1 out.high (bagFun out.D) u).length +
      (rocAssembledGraph G (bagFun out.D u) (ownedEdgeIdsFun G out.dist out.high u)
        ((childrenFun out.par out.r.1 out.D.k u).map (sepFun X out.r.1 out.high (bagFun out.D)))
        rec.chGraphs).encode.length)
    (htbl_lo : rec.hp1 + 3 ≤ rec.tblPtr)
    (htbl_hi : rec.tblPtr + rec.tbl.length ≤ rec.hp2)
    (hsend : if u = out.r.1 then rec.hpEnd = rec.hp2
      else rec.hp2 ≤ rec.hPtr ∧ rec.hPtr + rec.H.encode.length ≤ rec.hpEnd) :
    rocBagCoreAssn G out u rec *
      (if u = out.r.1 then (1 : Assn) else Assn.list rec.hPtr rec.H.encode) ≤
      Assn.block rec.bagStart (rec.hpEnd - rec.bagStart) := by
  wr_set B := bagFun out.D u
  wr_set OE := ownedEdgeIdsFun G out.dist out.high u
  wr_set sf := sepFun X out.r.1 out.high (bagFun out.D)
  wr_set S := sf u
  wr_set C := childrenFun out.par out.r.1 out.D.k u
  wr_set chSeps := C.map sf
  wr_set totSc := start (fun i => sf (C.getD i 0)) C.length
  wr_set J := rocAssembledGraph G B OE chSeps rec.chGraphs
  wr_set descPtr := rec.bagStart + S.length
  wr_set scOff := descPtr + 13
  wr_set scVal := scOff + C.length + 1
  wr_set basePtr := scVal + totSc
  wr_set chGPtrArr := basePtr + C.length
  wr_set st2 := chGPtrArr + C.length
  wr_set sRenPtr := st2 + 2
  wr_set jPtr := sRenPtr + S.length
  have hscStart : start (fun i => (chSeps.getD i []).map B.idxOf) C.length = totSc := by
    suffices ∀ n ≤ C.length, start (fun i => (chSeps.getD i []).map B.idxOf) n = start (fun i => sf (C.getD i 0)) n from
      this C.length le_rfl
    intro n hn; induction n with
    | zero => rfl
    | succ n ih =>
      rw [start_succ, start_succ, ih (by wr_omega), List.length_map]
      dsimp only [chSeps]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, List.getD_eq_getElem _ _ (by wr_omega)]
  have hsc_b : Assn.list rec.bagStart S ≤ Assn.block rec.bagStart (descPtr - rec.bagStart) :=
    list_le_block_sub_pa rfl
  have hdesc_b : Assn.list descPtr [B.length, out.bvPtr + start (bagFun out.D) u,
      OE.length, out.oeVal + start (ownedEdgeIdsFun G out.dist out.high) u,
      S.length, rec.bagStart, C.length, scOff, scVal, basePtr, chGPtrArr, jPtr, rec.tblPtr] ≤
      Assn.block descPtr (scOff - descPtr) :=
    list_le_block_sub_pa (by simp [scOff])
  have hadj_b : Assn.adj scOff scVal C.length (fun i => (chSeps.getD i []).map B.idxOf) ≤
      Assn.block scOff (basePtr - scOff) := by
    rw [← adj_eq]
    have h1 := Assn.list_le_block (a := scOff) (length_offsets C.length (fun i => (chSeps.getD i []).map B.idxOf))
    have h2 := Assn.list_le_block (a := scVal) (length_targets C.length (fun i => (chSeps.getD i []).map B.idxOf))
    rw [hscStart] at h2
    calc _ ≤ Assn.block scOff (C.length + 1) * Assn.block scVal totSc := Assn.mul_le_mul_of_le h1 h2
      _ = Assn.block scOff (basePtr - scOff) := by
            rw [show scVal = scOff + (C.length + 1) by dsimp only [scVal]; wr_omega, ← Assn.block_add]
            congr 1; dsimp only [basePtr, scVal]; wr_omega
  have hbase_b : Assn.list basePtr (rocChBases B.length chSeps rec.chGraphs) ≤
      Assn.block basePtr (chGPtrArr - basePtr) :=
    list_le_block_sub_pa (by simp [rocChBases, hcgLen, chGPtrArr])
  have hcgp_b : Assn.list chGPtrArr rec.chGPtrs ≤ Assn.block chGPtrArr (st2 - chGPtrArr) :=
    list_le_block_sub_pa (by simp [hcpLen, st2])
  have hst2_b : Assn.block st2 2 = Assn.block st2 (sRenPtr - st2) := by
    congr 1; dsimp only [sRenPtr]; wr_omega
  have hsren_b : Assn.list sRenPtr (S.map fun v => B.idxOf v) ≤ Assn.block sRenPtr (jPtr - sRenPtr) :=
    list_le_block_sub_pa (by simp [jPtr])
  have hj_b : Assn.list jPtr J.encode ≤ Assn.block jPtr (rec.hp1 - jPtr) :=
    list_le_block_sub_pa (by dsimp only [jPtr, sRenPtr, st2, chGPtrArr, basePtr, scVal, scOff, descPtr] at hhp1 ⊢; wr_omega)
  have htbl_b : Assn.list rec.tblPtr rec.tbl ≤
      Assn.block rec.tblPtr ((rec.tblPtr + rec.tbl.length) - rec.tblPtr) :=
    list_le_block_sub_pa rfl
  have hpart1 :
      Assn.list rec.bagStart S *
      Assn.list descPtr [B.length, out.bvPtr + start (bagFun out.D) u,
        OE.length, out.oeVal + start (ownedEdgeIdsFun G out.dist out.high) u,
        S.length, rec.bagStart, C.length, scOff, scVal, basePtr, chGPtrArr, jPtr, rec.tblPtr] *
      Assn.adj scOff scVal C.length (fun i => (chSeps.getD i []).map B.idxOf) *
      Assn.list basePtr (rocChBases B.length chSeps rec.chGraphs) *
      Assn.list chGPtrArr rec.chGPtrs *
      Assn.block st2 2 *
      Assn.list sRenPtr (S.map fun v => B.idxOf v) *
      Assn.list jPtr J.encode *
      Assn.block rec.hp1 (rec.tblPtr - rec.hp1) *
      Assn.list rec.tblPtr rec.tbl *
      Assn.block (rec.tblPtr + rec.tbl.length) (rec.hp2 - (rec.tblPtr + rec.tbl.length)) ≤
      Assn.block rec.bagStart (rec.hp2 - rec.bagStart) := by
    have hle0 : rec.bagStart ≤ descPtr := by dsimp only [descPtr]; wr_omega
    have hle1 : descPtr ≤ scOff := by dsimp only [scOff]; wr_omega
    have hle2 : scOff ≤ basePtr := by dsimp only [basePtr, scVal]; wr_omega
    have hle3 : basePtr ≤ chGPtrArr := by dsimp only [chGPtrArr]; wr_omega
    have hle4 : chGPtrArr ≤ st2 := by dsimp only [st2]; wr_omega
    have hle5 : st2 ≤ sRenPtr := by dsimp only [sRenPtr]; wr_omega
    have hle6 : sRenPtr ≤ jPtr := by dsimp only [jPtr]; wr_omega
    have hle7 : jPtr ≤ rec.hp1 := by dsimp only [jPtr, sRenPtr, st2, chGPtrArr, basePtr, scVal, scOff, descPtr] at hhp1 ⊢; wr_omega
    calc _ ≤ Assn.block rec.bagStart (descPtr - rec.bagStart) *
          Assn.block descPtr (scOff - descPtr) *
          Assn.block scOff (basePtr - scOff) *
          Assn.block basePtr (chGPtrArr - basePtr) *
          Assn.block chGPtrArr (st2 - chGPtrArr) *
          Assn.block st2 (sRenPtr - st2) *
          Assn.block sRenPtr (jPtr - sRenPtr) *
          Assn.block jPtr (rec.hp1 - jPtr) *
          Assn.block rec.hp1 (rec.tblPtr - rec.hp1) *
          Assn.block rec.tblPtr ((rec.tblPtr + rec.tbl.length) - rec.tblPtr) *
          Assn.block (rec.tblPtr + rec.tbl.length) (rec.hp2 - (rec.tblPtr + rec.tbl.length)) := by
            rw [hst2_b]; gcongr
      _ = Assn.block rec.bagStart (rec.hp2 - rec.bagStart) := by
            rw [block_merge_pa hle0 hle1,
                block_merge_pa (by wr_omega) hle2,
                block_merge_pa (by wr_omega) hle3,
                block_merge_pa (by wr_omega) hle4,
                block_merge_pa (by wr_omega) hle5,
                block_merge_pa (by wr_omega) hle6,
                block_merge_pa (by wr_omega) hle7,
                block_merge_pa (by wr_omega) (by wr_omega),
                block_merge_pa (by wr_omega) (by wr_omega),
                block_merge_pa (by wr_omega) htbl_hi]
  unfold rocBagCoreAssn; dsimp only
  by_cases hur : u = out.r.1
  · simp only [show (u = out.r.1) ↔ True from iff_true_intro hur, ↓reduceIte, mul_one] at hsend ⊢
    rw [hsend]; exact hpart1
  · simp only [show (u = out.r.1) ↔ False from iff_false_intro hur, ↓reduceIte] at hsend ⊢
    have hH_b : Assn.list rec.hPtr rec.H.encode ≤
        Assn.block rec.hPtr ((rec.hPtr + rec.H.encode.length) - rec.hPtr) :=
      list_le_block_sub_pa rfl
    have hre : ∀ A B C D : Assn, A * (B * C) * D = A * (B * D * C) := fun _ _ _ _ => by ac_rfl
    rw [hre]
    have hpart2 : Assn.block rec.hp2 (rec.hPtr - rec.hp2) * Assn.list rec.hPtr rec.H.encode *
        Assn.block (rec.hPtr + rec.H.encode.length) (rec.hpEnd - (rec.hPtr + rec.H.encode.length)) ≤
        Assn.block rec.hp2 (rec.hpEnd - rec.hp2) := by
      calc _ ≤ Assn.block rec.hp2 (rec.hPtr - rec.hp2) *
            Assn.block rec.hPtr ((rec.hPtr + rec.H.encode.length) - rec.hPtr) *
            Assn.block (rec.hPtr + rec.H.encode.length) (rec.hpEnd - (rec.hPtr + rec.H.encode.length)) := by
              gcongr
        _ = Assn.block rec.hp2 (rec.hpEnd - rec.hp2) := by
              rw [block_merge_pa hsend.1 (by wr_omega), block_merge_pa (by wr_omega) hsend.2]
    have hle_d : rec.bagStart ≤ rec.hp2 := by
      dsimp only [jPtr, sRenPtr, st2, chGPtrArr, basePtr, scVal, scOff, descPtr] at hhp1 ⊢; wr_omega
    calc _ ≤ Assn.block rec.bagStart (rec.hp2 - rec.bagStart) * Assn.block rec.hp2 (rec.hpEnd - rec.hp2) :=
          Assn.mul_le_mul_of_le hpart1 hpart2
      _ = Assn.block rec.bagStart (rec.hpEnd - rec.bagStart) :=
          block_merge_pa hle_d (by wr_omega)

/-- Pending-child graph pool over a list `L` of processed bags: product of `Assn.list (hPtr v) (H_v.encode)`
over all non-root bags `v ∈ L`. -/
def rocPendingPool (root : ℕ) (recs : ℕ → RocBagRec) (L : List ℕ) : Assn :=
  ((L.filter fun v => decide (v ≠ root)).map fun v => Assn.list (recs v).hPtr (recs v).H.encode).prod

private lemma list_prod_perm_eq {L₁ L₂ : List Assn} (h : L₁.Perm L₂) : L₁.prod = L₂.prod :=
  h.prod_eq

/-- Factor out `∏_{i < C.length} H_{C[i]}.encode` from `rocPendingPool root recs done` when `C` is a
nodup list of non-root elements all belonging to nodup `done`. -/
theorem rocPendingPool_factor {root : ℕ} {recs : ℕ → RocBagRec} {done C : List ℕ}
    (hdone_nd : done.Nodup) (hC_nd : C.Nodup)
    (hC_sub : ∀ c ∈ C, c ∈ done) (hC_ne : ∀ c ∈ C, c ≠ root) :
    ∃ rest : Assn,
      rocPendingPool root recs done =
        ((List.range C.length).map fun i =>
          Assn.list (recs (C.getD i 0)).hPtr (recs (C.getD i 0)).H.encode).prod * rest := by
  let f := fun v => Assn.list (recs v).hPtr (recs v).H.encode
  let filt := done.filter fun v => decide (v ≠ root)
  have hfilt_nd : filt.Nodup := hdone_nd.filter _
  have hC_sub_filt : ∀ c ∈ C, c ∈ filt := fun c hc =>
    List.mem_filter.mpr ⟨hC_sub c hc, decide_eq_true (hC_ne c hc)⟩
  let rem := filt.filter fun v => !decide (v ∈ C)
  have hperm : filt.Perm (C ++ rem) := by
    rw [List.perm_ext_iff_of_nodup hfilt_nd]
    · intro x
      simp only [List.mem_append, rem, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro hx; by_cases hxC : x ∈ C
        · exact Or.inl hxC
        · exact Or.inr ⟨hx, hxC⟩
      · rintro (hxC | ⟨hx, _⟩)
        · exact hC_sub_filt x hxC
        · exact hx
    · rw [List.nodup_append]
      refine ⟨hC_nd, hfilt_nd.filter _, fun a ha b hb hEq => ?_⟩
      subst hEq
      have hnot := (List.mem_filter.mp hb).2
      simp [ha] at hnot
  have hC_range : ((List.range C.length).map fun i => f (C.getD i 0)) = C.map f := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      rw [List.getElem_map, List.getElem_range, List.getElem_map,
        List.getD_eq_getElem _ _ (by simpa using hi)]
  refine ⟨(rem.map f).prod, ?_⟩
  unfold rocPendingPool
  change (filt.map f).prod = _
  rw [list_prod_perm_eq (hperm.map f), List.map_append, List.prod_append, hC_range]

/-- Pure loop state tracked across the `k` postorder iterations of `rocPostorderLoop`. -/
structure RocPostLoopState where
  curHp : ℕ
  flag : ℕ
  lastTblPtr : ℕ
  lastTblLen : ℕ
  allHPtrs : List ℕ
  descPtrs : List ℕ
  recs : ℕ → RocBagRec

/-- Bundled heap ownership of all processed bags during `rocPostorderLoop`:
when `st.flag = 0`, owns `rocBagCoreAssn` for every processed bag plus `rocPendingPool`;
when `st.flag = 1`, owns the single collapsed `Assn.block hpLoop (st.curHp - hpLoop)`. -/
@[irreducible] def rocPostLoopWork {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) (hpLoop : ℕ) (idx : ℕ) (st : RocPostLoopState) : Assn :=
  let done := (postorderList out.D.k out.dist).take idx
  if st.flag = 0 then
    (done.map fun u => rocBagCoreAssn G out u (st.recs u)).prod *
    rocPendingPool out.r.1 st.recs done
  else
    Assn.block hpLoop (st.curHp - hpLoop)

lemma rocPostLoopWork_zero {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) (hpLoop : ℕ) (st : RocPostLoopState) (h0 : st.flag = 0) :
    rocPostLoopWork out hpLoop 0 st = 1 := by
  unfold rocPostLoopWork; simp [h0, rocPendingPool]

lemma rocPostLoopWork_eq_active {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) (hpLoop idx : ℕ) (st : RocPostLoopState) (h0 : st.flag = 0) :
    rocPostLoopWork out hpLoop idx st =
      (((postorderList out.D.k out.dist).take idx).map fun u => rocBagCoreAssn G out u (st.recs u)).prod *
      rocPendingPool out.r.1 st.recs ((postorderList out.D.k out.dist).take idx) := by
  unfold rocPostLoopWork; simp [h0]

lemma rocPostLoopWork_eq_clique {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) (hpLoop idx : ℕ) (st : RocPostLoopState) (h1 : st.flag ≠ 0) :
    rocPostLoopWork out hpLoop idx st = Assn.block hpLoop (st.curHp - hpLoop) := by
  unfold rocPostLoopWork; simp [h1]

/-- Pure invariant maintained at iteration `idx ≤ out.D.k` of `rocPostorderLoop`. -/
def RocPostLoopInv (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    {G : Graph} {X : List ℕ} {m : ℕ} (out : RocPrepTreeOut G X m)
    (mode h d baseCur maxCur : ℕ) (idx : ℕ) (st : RocPostLoopState) : Prop :=
  let d' := rowsOrCliqueD' d h
  let postOrd := postorderList out.D.k out.dist
  let remBud := rocPostRemBud eBound C_tg T_bag out h d idx
  idx ≤ out.D.k ∧
  (st.flag = 0 ∨ st.flag = 1) ∧
  baseCur ≤ st.curHp ∧ st.curHp + remBud ≤ maxCur ∧
  st.allHPtrs.length = out.D.k ∧
  st.descPtrs.length = out.D.k ∧
  (st.flag = 0 →
    (∀ j < idx,
      let u := postOrd.getD j 0
      let prevEnd := if j = 0 then baseCur else (st.recs (postOrd.getD (j - 1) 0)).hpEnd
      (st.recs u).bagStart = prevEnd ∧
      (st.recs u).bagStart ≤ (st.recs u).hpEnd ∧
      st.descPtrs.getD u 0 = (st.recs u).bagStart + (sepFun X out.r.1 out.high (bagFun out.D) u).length ∧
      (u ≠ out.r.1 → st.allHPtrs.getD u 0 = (st.recs u).hPtr) ∧
      RocBagRecValid eBound out mode h d' u (st.recs u) ∧
      (∀ i < (childrenFun out.par out.r.1 out.D.k u).length,
        let c := (childrenFun out.par out.r.1 out.D.k u).getD i 0
        (st.recs u).chGraphs.getD i ⟨0, []⟩ = (st.recs c).H ∧
        (st.recs u).chGPtrs.getD i 0 = (st.recs c).hPtr)) ∧
    (idx = 0 → st.curHp = baseCur) ∧
    (0 < idx →
      let uLast := postOrd.getD (idx - 1) 0
      st.curHp = (st.recs uLast).hpEnd ∧
      st.lastTblPtr = (st.recs uLast).tblPtr ∧
      st.lastTblLen = (st.recs uLast).tbl.length)) ∧
  (st.flag = 1 → (completeGraph h).HasMinor G)

/-- Collapse all processed bags `postOrd.take idx` in `rocPostLoopWork` (when `st.flag = 0`) into
the single contiguous block `Assn.block baseCur (st.curHp - baseCur)`. -/
theorem rocPostLoopWork_active_to_block {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {m : ℕ} (out : RocPrepTreeOut G X m)
    {mode h d baseCur maxCur idx : ℕ} {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out mode h d baseCur maxCur idx st)
    (h0 : st.flag = 0) :
    rocPostLoopWork out baseCur idx st ≤ Assn.block baseCur (st.curHp - baseCur) := by
  rw [rocPostLoopWork_eq_active out baseCur idx st h0]
  obtain ⟨hidx_le, _, hbase_cur, _, _, _, hact, _⟩ := hinv
  obtain ⟨hrecs, hzero, hpos⟩ := hact h0
  wr_set postOrd := postorderList out.D.k out.dist
  have hpo_len : postOrd.length = out.D.k := postorderList_length (Fin.pos out.r) out.dist
  have hprev_ge_all : ∀ j < idx, baseCur ≤ (st.recs (postOrd.getD j 0)).bagStart := by
    intro j hj; induction j with
    | zero =>
      have := (hrecs 0 hj).1; simp only [↓reduceIte] at this; wr_omega
    | succ m ihm =>
      have hm_rec := hrecs m (by wr_omega)
      have hsucc_rec := hrecs (m + 1) hj
      have h1 := ihm (by wr_omega)
      have h2 := hsucc_rec.1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h2
      rw [h2]; exact le_trans h1 hm_rec.2.1
  suffices ∀ n (hn : n ≤ idx),
      let curN := if h : 0 < n then (st.recs (postOrd.getD (n - 1) 0)).hpEnd else baseCur
      ((postOrd.take n).map fun u => rocBagCoreAssn G out u (st.recs u)).prod *
      rocPendingPool out.r.1 st.recs (postOrd.take n) ≤
      Assn.block baseCur (curN - baseCur) by
    have hmain := this idx le_rfl
    by_cases hiz : idx = 0
    · subst hiz; simp only [lt_self_iff_false, ↓reduceDIte] at hmain
      rwa [hzero rfl]
    · have hp0 : 0 < idx := Nat.pos_of_ne_zero hiz
      simp only [hp0, ↓reduceDIte] at hmain
      rwa [(hpos hp0).1]
  intro n hn
  induction n with
  | zero => simp [rocPendingPool]
  | succ n ih =>
    have hn_lt : n < idx := by wr_omega
    have hn_po : n < postOrd.length := by wr_omega
    wr_set u := postOrd.getD n 0
    have htake : postOrd.take (n + 1) = postOrd.take n ++ [u] := by
      rw [List.take_succ_eq_append_getElem hn_po]
      dsimp only [u]; rw [List.getD_eq_getElem _ _ hn_po]
    have hrec_n := hrecs n hn_lt
    obtain ⟨hdesc_eq, hdesc_le, _, _, hval, _⟩ := hrec_n
    obtain ⟨hhp1, htbl_lo, htbl_hi, _, hcgLen, hcpLen, _, _, _, _, hne_r, heq_r⟩ := hval
    have hbag_blk : rocBagCoreAssn G out u (st.recs u) *
        (if u = out.r.1 then (1 : Assn) else Assn.list (st.recs u).hPtr (st.recs u).H.encode) ≤
        Assn.block (st.recs u).bagStart ((st.recs u).hpEnd - (st.recs u).bagStart) := by
      refine rocBagCoreAssn_to_block out hcgLen hcpLen hhp1 htbl_lo htbl_hi ?_
      split_ifs with hur
      · exact heq_r hur
      · exact ⟨(hne_r hur).1, (hne_r hur).2.1⟩
    have hpend_step : rocPendingPool out.r.1 st.recs (postOrd.take (n + 1)) =
        rocPendingPool out.r.1 st.recs (postOrd.take n) *
        (if u = out.r.1 then (1 : Assn) else Assn.list (st.recs u).hPtr (st.recs u).H.encode) := by
      unfold rocPendingPool
      rw [htake, List.filter_append, List.map_append, List.prod_append]
      congr 1
      by_cases hur : u = out.r.1 <;> simp [hur]
    have hcore_step : ((postOrd.take (n + 1)).map fun v => rocBagCoreAssn G out v (st.recs v)).prod =
        ((postOrd.take n).map fun v => rocBagCoreAssn G out v (st.recs v)).prod *
        rocBagCoreAssn G out u (st.recs u) := by
      rw [htake, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    have hih := ih (by wr_omega)
    dsimp only at hih ⊢
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    have hprev_eq : (if h : 0 < n then (st.recs (postOrd.getD (n - 1) 0)).hpEnd else baseCur) =
        (st.recs u).bagStart := by
      rw [hdesc_eq]; by_cases hnz : n = 0 <;> simp [hnz]
    have hprev_ge : baseCur ≤ (st.recs u).bagStart := hprev_ge_all n hn_lt
    rw [hcore_step, hpend_step]
    have hre : ∀ A B C D : Assn, (A * B) * (C * D) = (A * C) * (B * D) := fun _ _ _ _ => by ac_rfl
    rw [hre]
    rw [hprev_eq] at hih
    calc _ ≤ Assn.block baseCur ((st.recs u).bagStart - baseCur) *
          Assn.block (st.recs u).bagStart ((st.recs u).hpEnd - (st.recs u).bagStart) :=
          Assn.mul_le_mul_of_le hih hbag_blk
      _ = Assn.block baseCur ((st.recs u).hpEnd - baseCur) :=
          block_merge_pa hprev_ge hdesc_le

/-- Factor out a single slice `Assn.list (vPtr + start f u) (f u)` from `Assn.adj oPtr vPtr k f`. -/
theorem adj_factor_slice {oPtr vPtr k u : ℕ} {f : ℕ → List ℕ} (hu : u < k) :
    ∃ rest : Assn,
      Assn.adj oPtr vPtr k f =
        Assn.list oPtr (offsets k f) * Assn.list (vPtr + start f u) (f u) * rest := by
  rw [adj_split_slices]
  have hmem : u ∈ List.range k := List.mem_range.mpr hu
  have hperm : (List.range k).Perm (u :: (List.range k).erase u) :=
    List.perm_cons_erase hmem
  refine ⟨(((List.range k).erase u).map fun v => Assn.list (vPtr + start f v) (f v)).prod, ?_⟩
  rw [list_prod_perm_eq (hperm.map fun v => Assn.list (vPtr + start f v) (f v)),
    List.map_cons, List.prod_cons, mul_assoc]

/-! ## Section 3: Per-bag postorder step procedures -/

/-- Copy `S_u` to `bagStart`, set `descPtr := bagStart + sLen`, store `descPtr` into
`descPtrArr[u]`, and write `descPtr[0..5] = [bLen, bPtr, oeLen, oePtr, sLen, bagStart]`,
returning `descPtr`. -/
wram_def rocPostInitDesc (copyP store6P : ℕ) (hdrPtr, u, bagStart, descPtrArr) {
  boPtr := mem[hdrPtr + 3]
  bvPtr := mem[hdrPtr + 4]
  oeOff := mem[hdrPtr + 5]
  oeVal := mem[hdrPtr + 6]
  sepOff := mem[hdrPtr + 7]
  sepVal := mem[hdrPtr + 8]
  bLo := mem[boPtr + u]
  bHi := mem[boPtr + u + 1]
  oeLo := mem[oeOff + u]
  oeHi := mem[oeOff + u + 1]
  sLo := mem[sepOff + u]
  sHi := mem[sepOff + u + 1]
  sLen := sHi - sLo
  ign1 := copyP(sepVal + sLo, bagStart, sLen)
  descPtr := bagStart + sLen
  mem[descPtrArr + u] := descPtr
  ign2 := store6P(descPtr, bHi - bLo, bvPtr + bLo, oeHi - oeLo, oeVal + oeLo, sLen, bagStart)
  return descPtr
}

structure RocPostInitDescInput where
  G : Graph
  X : List ℕ
  m : ℕ
  out : RocPrepTreeOut G X m
  descPtrs : List ℕ
  hdrPtr : ℕ
  u : ℕ
  bagStart : ℕ
  descPtrArr : ℕ

def rocPostInitDescCost (sLen : ℕ) : ℕ :=
  17 * sLen + 260

def rocPostInitDescSpec (w : ℕ) : Spec RocPostInitDescInput where
  pre := fun inp args =>
    let k := inp.out.D.k
    let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
    let oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
    let S := sf inp.u
    ⌜args = [inp.hdrPtr, inp.u, inp.bagStart, inp.descPtrArr] ∧
      inp.u < k ∧ inp.descPtrs.length = k ∧
      inp.hdrPtr + 16 < 2 ^ w ∧
      inp.out.boPtr + (k + 1) < 2 ^ w ∧
      inp.out.bvPtr + totalBagSize inp.out.D < 2 ^ w ∧
      inp.out.oeOff + (k + 1) < 2 ^ w ∧
      inp.out.oeVal + start oef k < 2 ^ w ∧
      inp.out.sepOff + (k + 1) < 2 ^ w ∧
      inp.out.sepVal + start sf k < 2 ^ w ∧
      inp.descPtrArr + k < 2 ^ w ∧
      inp.bagStart + S.length + 6 < 2 ^ w ∧ 12 < 2 ^ w⌝ *
    Assn.list inp.hdrPtr (rocPrepHdr0 inp.out) *
    Assn.list (inp.hdrPtr + 5) (rocPrepHdr1 inp.out) *
    Assn.list inp.out.boPtr (offsets k (bagFun inp.out.D)) *
    Assn.list inp.out.oeOff (offsets k oef) *
    Assn.adj inp.out.sepOff inp.out.sepVal k sf *
    Assn.list inp.descPtrArr inp.descPtrs *
    Assn.free inp.bagStart (S.length + 6) *
    $ (rocPostInitDescCost S.length : ℤ)
  post := fun inp args v =>
    let k := inp.out.D.k
    let B := bagFun inp.out.D inp.u
    let oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
    let OE := oef inp.u
    let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
    let S := sf inp.u
    let descPtr := inp.bagStart + S.length
    ⌜args = [inp.hdrPtr, inp.u, inp.bagStart, inp.descPtrArr] ∧ v = descPtr⌝ *
    Assn.list inp.hdrPtr (rocPrepHdr0 inp.out) *
    Assn.list (inp.hdrPtr + 5) (rocPrepHdr1 inp.out) *
    Assn.list inp.out.boPtr (offsets k (bagFun inp.out.D)) *
    Assn.list inp.out.oeOff (offsets k oef) *
    Assn.adj inp.out.sepOff inp.out.sepVal k sf *
    Assn.list inp.descPtrArr (inp.descPtrs.set inp.u descPtr) *
    Assn.list inp.bagStart S *
    Assn.list descPtr [B.length, inp.out.bvPtr + start (bagFun inp.out.D) inp.u,
      OE.length, inp.out.oeVal + start oef inp.u, S.length, inp.bagStart]

private lemma start_mono_pa (f : ℕ → List ℕ) {a b : ℕ} (hab : a ≤ b) :
    start f a ≤ start f b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => rw [start_succ]; wr_omega

theorem rocPostInitDesc_meets {w : ℕ} {p : Program} {f copyP store6P : ℕ}
    (hp : p.procs[f]? = some (rocPostInitDesc copyP store6P))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hst6 : Meets w p store6P ((rocStore6Spec w).withCost fun _ _ => 55)) :
    Meets w p f (rocPostInitDescSpec w) := by
  sep_enter inp with hu hdpLen hhdrW hboW hbvW hoeOffW hoeValW hsepOffW hsepValW hdpArrW hbagW hw12
  wr_set k := inp.out.D.k
  wr_set bf := bagFun inp.out.D
  wr_set oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
  wr_set sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
  wr_set S := sf inp.u
  wr_set descPtr := inp.bagStart + S.length
  have hb_lo_le : start bf inp.u + (bf inp.u).length ≤ totalBagSize inp.out.D := by
    rw [← start_succ]; exact start_mono_pa bf hu
  have hoe_lo_le : start oef inp.u + (oef inp.u).length ≤ start oef k := by
    rw [← start_succ]; exact start_mono_pa oef hu
  have hs_lo_le : start sf inp.u + S.length ≤ start sf k := by
    rw [← start_succ]; exact start_mono_pa sf hu
  obtain ⟨sepRest, hsep_fac0⟩ := adj_factor_slice (oPtr := inp.out.sepOff) (vPtr := inp.out.sepVal)
    (k := k) (f := sf) hu
  have hsep_fac : Assn.adj inp.out.sepOff inp.out.sepVal k sf =
      Assn.list inp.out.sepOff (offsets k sf) *
      Assn.list (inp.out.sepVal + start sf inp.u) (sf inp.u) * paOpaque sepRest := by
    rw [← paOpaque_eq, hsep_fac0]
  have hfree_sp : Assn.free inp.bagStart (S.length + 6) =
      Assn.list inp.bagStart (List.replicate S.length 0) *
      Assn.list descPtr (List.replicate 6 0) := by
    rw [Assn.free_add' inp.bagStart S.length 6]; rfl
  have hhdr0_un : Assn.list inp.hdrPtr (rocPrepHdr0 inp.out) =
      Assn.list inp.hdrPtr [inp.out.D.k, inp.out.r.1, totalBagSize inp.out.D, inp.out.boPtr, inp.out.bvPtr] := rfl
  have hhdr1_un : Assn.list (inp.hdrPtr + 5) (rocPrepHdr1 inp.out) =
      Assn.list (inp.hdrPtr + 5) [inp.out.oeOff, inp.out.oeVal, inp.out.sepOff, inp.out.sepVal,
        inp.out.chOff, inp.out.chVal, inp.out.postPtr] := rfl
  sep_apply hhdr0_un
  sep_apply hhdr1_un
  sep_apply hsep_fac
  sep_apply hfree_sp
  sep_step -- boPtr
  sep_step -- bvPtr
  sep_step -- oeOff
  sep_step -- oeVal
  sep_step -- sepOff
  sep_step -- sepVal
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hboPtr hbvPtr hoeOff hoeVal hsepOff hsepVal
  subst boPtr bvPtr oeOff oeVal sepOff sepVal
  sep_apply hhdr0_un.symm
  sep_apply hhdr1_un.symm
  have hboL : (offsets inp.out.D.k bf).length = k + 1 := length_offsets _ _
  have hoeL : (offsets inp.out.D.k oef).length = k + 1 := length_offsets _ _
  have hsoL : (offsets k sf).length = k + 1 := length_offsets _ _
  sep_step -- bLo
  sep_step -- bHi
  sep_step -- oeLo
  sep_step -- oeHi
  sep_step -- sLo
  sep_step -- sHi
  have hbLo_e : bLo = start bf inp.u := by rw [hbLo]; simp [offsets]
  have hbHi_e : bHi = start bf inp.u + (bf inp.u).length := by rw [hbHi, ← start_succ]; simp [offsets]
  have hoeLo_e : oeLo = start oef inp.u := by rw [hoeLo]; simp [offsets]
  have hoeHi_e : oeHi = start oef inp.u + (oef inp.u).length := by rw [hoeHi, ← start_succ]; simp [offsets]
  have hsLo_e : sLo = start sf inp.u := by rw [hsLo]; simp [offsets]
  have hsHi_e : sHi = start sf inp.u + S.length := by rw [hsHi, ← start_succ]; simp [offsets]
  subst hbLo_e hbHi_e hoeLo_e hoeHi_e hsLo_e hsHi_e
  sep_step -- sLen := sHi - sLo
  have hsLen_e : sLen = S.length := by wr_omega
  subst hsLen_e
  have hhdr_op :
      Assn.list inp.hdrPtr (rocPrepHdr0 inp.out) *
      Assn.list (inp.hdrPtr + 5) (rocPrepHdr1 inp.out) *
      Assn.list inp.out.boPtr (offsets k bf) *
      Assn.list inp.out.oeOff (offsets k oef) =
      paOpaque (Assn.list inp.hdrPtr (rocPrepHdr0 inp.out) *
        Assn.list (inp.hdrPtr + 5) (rocPrepHdr1 inp.out) *
        Assn.list inp.out.boPtr (offsets k bf) *
        Assn.list inp.out.oeOff (offsets k oef)) := paOpaque_eq _
  sep_apply hhdr_op
  have hsep_srcW : inp.out.sepVal + start sf inp.u < 2 ^ w := by dsimp only [k] at hs_lo_le; wr_omega
  sep_step from (S, List.replicate S.length 0) -- copyP
  sep_apply hsep_fac.symm
  sep_step -- descPtr := bagStart + sLen
  have hdp_e : descPtr_1 = descPtr := hdescPtr_1
  subst hdp_e
  sep_step -- mem[descPtrArr + u] := descPtr
  have hb_diff : start bf inp.u + (bf inp.u).length - start bf inp.u = (bf inp.u).length := by wr_omega
  have hoe_diff : start oef inp.u + (oef inp.u).length - start oef inp.u = (oef inp.u).length := by wr_omega
  sep_step from (descPtr, (bf inp.u).length, inp.out.bvPtr + start bf inp.u,
    (oef inp.u).length, inp.out.oeVal + start oef inp.u, S.length, inp.bagStart,
    List.replicate 6 0) -- store6P
  sep_apply hhdr_op.symm
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, Outcome.value, rocPostInitDescSpec, Expr.size]
  rw [show [inp.hdrPtr, inp.u, inp.bagStart, inp.descPtrArr,
    inp.out.boPtr, inp.out.bvPtr, inp.out.oeOff, inp.out.oeVal, inp.out.sepOff, inp.out.sepVal,
    start bf inp.u, start bf inp.u + (bf inp.u).length,
    start oef inp.u, start oef inp.u + (oef inp.u).length,
    start sf inp.u, start sf inp.u + S.length,
    S.length, 0, descPtr, 0].getD 18 0 = descPtr from rfl]
  rw [pure_eq_one_pa (⟨rfl, rfl⟩ :
    [inp.hdrPtr, inp.u, inp.bagStart, inp.descPtrArr] = [inp.hdrPtr, inp.u, inp.bagStart, inp.descPtrArr] ∧
    descPtr = inp.bagStart + S.length), one_mul]
  refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc
    (by unfold rocPostInitDescCost; wr_omega)) le_rfl).trans (le_of_eq ?_)
  simp only [List.prod_cons, List.prod_nil, mul_one]
  dsimp only [descPtr, S, bf, oef, sf, k]
  ac_rfl

/-- Run Stage A (`asmStageP`) followed by Stage B (`procStageP`) on bag `u`, returning `hp2`. -/
wram_def rocPostRunAB (asmStageP procStageP : ℕ)
    (cfgPtr, gPtr, descPtr, deg, cPtr, soPtr, svPtr, allHPtrs, posBuf, statePtr) {
  hp1 := asmStageP(gPtr, descPtr, deg, cPtr, soPtr, svPtr, allHPtrs, posBuf)
  jPtr := mem[descPtr + 11]
  sLen := mem[descPtr + 4]
  sRenPtr := jPtr - sLen
  hp2 := procStageP(cfgPtr, descPtr, sRenPtr, statePtr, hp1)
  return hp2
}

structure RocPostRunABInput where
  mode : ℕ
  h : ℕ
  a : ℕ
  d : ℕ
  d' : ℕ
  m : ℕ
  eMax : ℕ
  G : Graph
  k : ℕ
  B : List ℕ
  hB_nd : B.Nodup
  ownedE : List ℕ
  S : List ℕ
  hS_nd : S.Nodup
  seps : ℕ → List ℕ
  C : List ℕ
  chGraphs : List Graph
  allHPtrs : List ℕ
  cfgPtr : ℕ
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
  statePtr : ℕ
  st1 : ℕ
  st2 : ℕ
  r : ℕ

def rocPostRunABBud (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (h m eMax d' bLen oeLen sLen deg totSc totChM jEncLen jSize : ℕ) : ℕ :=
  rocBagAssembleStageTailSpace deg totSc sLen jEncLen +
  rocBagAssembleStageCost bLen oeLen sLen deg totSc totChM +
  T_bag (h, m, eMax, sLen, d') jSize + 240

def rocPostRunABSpec (w : ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RocPostRunABInput where
  pre := fun inp args =>
    let deg := inp.C.length
    let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
    let chSeps := inp.C.map inp.seps
    let totSc := start chF deg
    let chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
    let J := rocAssembledGraph inp.G inp.B inp.ownedE chSeps inp.chGraphs
    let totChM := rocChEdgeSum inp.chGraphs deg
    let t := rowsOrCliqueT inp.h
    let pVal := t * t * max inp.m (inp.eMax + 1)
    let qVal := apexGridOrder inp.h pVal
    let tailSp := rocBagAssembleStageTailSpace deg totSc inp.S.length J.encode.length
    let bagBud := T_bag (inp.h, inp.m, inp.eMax, inp.S.length, inp.d') J.size
    let bud := rocPostRunABBud T_bag inp.h inp.m inp.eMax inp.d'
      inp.B.length inp.ownedE.length inp.S.length deg totSc totChM J.encode.length J.size
    ⌜args = [inp.cfgPtr, inp.gPtr, inp.descPtr, deg, inp.cPtr, inp.soPtr, inp.svPtr,
        inp.allHPtrArr, inp.posBuf, inp.statePtr] ∧
      inp.chGraphs.length = deg ∧ inp.allHPtrs.length = inp.k ∧
      (∀ c ∈ inp.C, c < inp.k) ∧
      (∀ v ∈ inp.B, v < inp.G.n) ∧
      (∀ v ∈ inp.S, v ∈ inp.B) ∧
      (∀ eid ∈ inp.ownedE, eid < inp.G.m ∧
        (inp.G.edges.getD eid (0, 0)).1 ∈ inp.B ∧ (inp.G.edges.getD eid (0, 0)).2 ∈ inp.B) ∧
      (∀ sc ∈ chSeps, ∀ v ∈ sc, v ∈ inp.B) ∧
      (∀ i < deg, (inp.chGraphs.getD i ⟨0, []⟩).IsValid) ∧
      (∀ i < deg, (chSeps.getD i []).length ≤ (inp.chGraphs.getD i ⟨0, []⟩).n) ∧
      (∀ i < deg, (chGPtrs.getD i 0) + (inp.chGraphs.getD i ⟨0, []⟩).encode.length < 2 ^ w) ∧
      J.IsValid ∧
      RocBagPeelCond inp.h inp.m inp.eMax J (Finset.range inp.B.length)
        (inp.S.map fun v => inp.B.idxOf v).toFinset ∧
      J.n < 2 ^ w ∧ totChM < 2 ^ w ∧
      inp.cfgPtr + 10 < 2 ^ w ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.bPtr + inp.B.length < 2 ^ w ∧
      inp.oePtr + inp.ownedE.length < 2 ^ w ∧
      inp.sPtr + inp.S.length < 2 ^ w ∧
      inp.cPtr + deg < 2 ^ w ∧
      inp.soPtr + (inp.k + 1) < 2 ^ w ∧
      inp.svPtr + start inp.seps inp.k < 2 ^ w ∧
      inp.allHPtrArr + inp.k < 2 ^ w ∧
      inp.posBuf + inp.G.n < 2 ^ w ∧
      inp.statePtr + 3 < 2 ^ w ∧
      inp.mode < 2 ^ w ∧ inp.h < 2 ^ w ∧ pVal < 2 ^ w ∧ inp.d' < 2 ^ w ∧
      inp.descPtr + 6 + tailSp + bagBud + inp.r < 2 ^ w ∧ 13 < 2 ^ w⌝ *
    Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
    Assn.list (inp.cfgPtr + 5) [inp.m, t, inp.eMax, pVal, qVal] *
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
    Assn.list inp.statePtr [0, inp.st1, inp.st2] *
    Assn.list inp.descPtr [inp.B.length, inp.bPtr, inp.ownedE.length, inp.oePtr, inp.S.length, inp.sPtr] *
    Assn.free (inp.descPtr + 6) (tailSp + bagBud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args hp2 =>
    let deg := inp.C.length
    let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
    let chSeps := inp.C.map inp.seps
    let totSc := start chF deg
    let chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
    let J := rocAssembledGraph inp.G inp.B inp.ownedE chSeps inp.chGraphs
    let t := rowsOrCliqueT inp.h
    let pVal := t * t * max inp.m (inp.eMax + 1)
    let qVal := apexGridOrder inp.h pVal
    let scOffPtr := inp.descPtr + 13
    let scValPtr := scOffPtr + deg + 1
    let basePtr := scValPtr + totSc
    let chGPtrArr := basePtr + deg
    let sRenPtr := chGPtrArr + deg + 2
    let jPtr := sRenPtr + inp.S.length
    let hp1 := jPtr + J.encode.length
    let bagBud := T_bag (inp.h, inp.m, inp.eMax, inp.S.length, inp.d') J.size
    ⨆ (tag : ℕ) (tblPtr : ℕ) (tbl : List ℕ),
      ⌜args = [inp.cfgPtr, inp.gPtr, inp.descPtr, deg, inp.cPtr, inp.soPtr, inp.svPtr,
          inp.allHPtrArr, inp.posBuf, inp.statePtr] ∧
        (tag = 0 ∨ tag = 1) ∧
        hp1 + 3 ≤ tblPtr ∧ tblPtr + tbl.length ≤ hp2 ∧ hp2 ≤ hp1 + bagBud ∧
        IsRocBagOutput inp.mode inp.h J (inp.S.map fun v => inp.B.idxOf v) inp.d' tag tbl⌝ *
      Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
      Assn.list (inp.cfgPtr + 5) [inp.m, t, inp.eMax, pVal, qVal] *
      Assn.list inp.gPtr inp.G.encode *
      Assn.list inp.bPtr inp.B *
      Assn.list inp.oePtr inp.ownedE *
      Assn.list inp.sPtr inp.S *
      Assn.list inp.cPtr inp.C *
      Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
      Assn.list inp.allHPtrArr inp.allHPtrs *
      Assn.list inp.posBuf (List.replicate inp.G.n 0) *
      Assn.list inp.statePtr
        (if tag = 0 then [0, tblPtr, tbl.length] else [1, inp.st1, inp.st2]) *
      rocBagStageABody inp.G inp.B inp.ownedE inp.S chSeps inp.chGraphs chGPtrs
        inp.descPtr inp.bPtr inp.oePtr inp.sPtr scOffPtr scValPtr basePtr chGPtrArr jPtr sRenPtr
        (if tag = 0 then tblPtr else 0) *
      Assn.block hp1 (tblPtr - hp1) *
      Assn.list tblPtr tbl *
      Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) *
      Assn.free hp2 inp.r

private lemma rocRunAB_re (C A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 : Assn) :
    C * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * (A9 * (A10 * (A11 * (A12 * (A13 * (A14 * (A15 * A16))))))))))))))) =
    A10 * A11 * A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A12 * A9 * A13 * A14 * A15 * A16 * C := by ac_rfl

theorem rocPostRunAB_meets {w : ℕ} {p : Program} {f asmStageP procStageP : ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (rocPostRunAB asmStageP procStageP))
    (hasm : Meets w p asmStageP (rocBagAssembleStageSpec w))
    (hproc : Meets w p procStageP (rocBagProcessStageSpec w T_bag)) :
    Meets w p f (rocPostRunABSpec w T_bag) := by
  sep_enter inp with hcgLen halLen hClt hBlt hSsub hOE hscSub hchVal hscLe hchGW
    hJval hpeel hjnW htmW hcfgW hgW hbW hoeW hsW hcW hsoW hsvW halW hpW hstW
    hmodeW hhW hpValW hd'W hdescW hw13
  wr_set deg := inp.C.length
  let chF : ℕ → List ℕ := fun i => inp.seps (inp.C.getD i 0)
  wr_set chSeps := inp.C.map inp.seps
  wr_set totSc := start chF deg
  wr_set chGPtrs := inp.C.map fun c => inp.allHPtrs.getD c 0
  wr_set J := rocAssembledGraph inp.G inp.B inp.ownedE chSeps inp.chGraphs
  wr_set totChM := rocChEdgeSum inp.chGraphs deg
  wr_set t := rowsOrCliqueT inp.h
  wr_set pVal := t * t * max inp.m (inp.eMax + 1)
  wr_set qVal := apexGridOrder inp.h pVal
  wr_set scOffPtr := inp.descPtr + 13
  wr_set scValPtr := scOffPtr + deg + 1
  wr_set basePtr := scValPtr + totSc
  wr_set chGPtrArr := basePtr + deg
  wr_set st2 := chGPtrArr + deg
  wr_set sRenPtr := st2 + 2
  wr_set jPtr := sRenPtr + inp.S.length
  wr_set hp1_v := jPtr + J.encode.length
  wr_set tailSp := rocBagAssembleStageTailSpace deg totSc inp.S.length J.encode.length
  wr_set bagBud := T_bag (inp.h, inp.m, inp.eMax, inp.S.length, inp.d') J.size
  have hhp1_eq : inp.descPtr + 6 + tailSp = hp1_v := by
    unfold tailSp rocBagAssembleStageTailSpace rocBagAllocChSpace
    dsimp only [hp1_v, jPtr, sRenPtr, st2, chGPtrArr, basePtr, scValPtr, scOffPtr]; wr_omega
  have hfree_sp : Assn.free (inp.descPtr + 6) (tailSp + bagBud + inp.r) =
      Assn.free (inp.descPtr + 6) tailSp * Assn.free hp1_v (bagBud + inp.r) := by
    rw [show tailSp + bagBud + inp.r = tailSp + (bagBud + inp.r) by wr_omega,
      Assn.free_add' (inp.descPtr + 6) tailSp _, hhp1_eq]
  have hcfg_op :
      Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
      Assn.list (inp.cfgPtr + 5) [inp.m, t, inp.eMax, pVal, qVal] *
      Assn.list inp.statePtr [0, inp.st1, inp.st2] *
      Assn.free hp1_v (bagBud + inp.r) =
      paOpaque (Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
        Assn.list (inp.cfgPtr + 5) [inp.m, t, inp.eMax, pVal, qVal] *
        Assn.list inp.statePtr [0, inp.st1, inp.st2] *
        Assn.free hp1_v (bagBud + inp.r)) := paOpaque_eq _
  sep_apply hfree_sp
  sep_apply hcfg_op
  sep_step from ⟨inp.G, inp.k, inp.B, inp.hB_nd, inp.ownedE, inp.S, inp.seps, inp.C, inp.chGraphs,
    inp.allHPtrs, inp.gPtr, inp.descPtr, inp.bPtr, inp.oePtr, inp.sPtr, inp.cPtr, inp.soPtr,
    inp.svPtr, inp.allHPtrArr, inp.posBuf⟩ -- asmStageP
  · have hhp1_var : hp1 = hp1_v := ‹_›
    subst hhp1_var
    -- Unpack `rocBagStageABody` to expose `descPtr`, `sRenPtr`, `jPtr` while keeping the rest opaque
    wr_set descHead : List ℕ :=
      [inp.B.length, inp.bPtr, inp.ownedE.length, inp.oePtr, inp.S.length, inp.sPtr,
        inp.chGraphs.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr]
    have hbody_split : ∀ tbl0,
        rocBagStageABody inp.G inp.B inp.ownedE inp.S chSeps inp.chGraphs chGPtrs
          inp.descPtr inp.bPtr inp.oePtr inp.sPtr scOffPtr scValPtr basePtr chGPtrArr jPtr sRenPtr tbl0 =
        Assn.list inp.descPtr
          [inp.B.length, inp.bPtr, inp.ownedE.length, inp.oePtr, inp.S.length, inp.sPtr,
            inp.chGraphs.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, tbl0] *
        Assn.list sRenPtr (inp.S.map fun v => inp.B.idxOf v) *
        Assn.list jPtr J.encode *
        paOpaque (Assn.adj scOffPtr scValPtr inp.chGraphs.length (fun i => (chSeps.getD i []).map inp.B.idxOf) *
          Assn.list basePtr (rocChBases inp.B.length chSeps inp.chGraphs) *
          Assn.list chGPtrArr chGPtrs *
          ((List.range inp.chGraphs.length).map fun i =>
            Assn.list (chGPtrs.getD i 0) (inp.chGraphs.getD i ⟨0, []⟩).encode).prod *
          Assn.block (chGPtrArr + inp.chGraphs.length) 2) := fun tbl0 => by
      unfold rocBagStageABody; dsimp only
      rw [← paOpaque_eq]; ac_rfl
    have hctx_op :
        Assn.list inp.gPtr inp.G.encode * Assn.list inp.bPtr inp.B *
        Assn.list inp.oePtr inp.ownedE * Assn.list inp.sPtr inp.S *
        Assn.list inp.cPtr inp.C * Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
        Assn.list inp.allHPtrArr inp.allHPtrs * Assn.list inp.posBuf (List.replicate inp.G.n 0) =
        paOpaque (Assn.list inp.gPtr inp.G.encode * Assn.list inp.bPtr inp.B *
          Assn.list inp.oePtr inp.ownedE * Assn.list inp.sPtr inp.S *
          Assn.list inp.cPtr inp.C * Assn.adj inp.soPtr inp.svPtr inp.k inp.seps *
          Assn.list inp.allHPtrArr inp.allHPtrs * Assn.list inp.posBuf (List.replicate inp.G.n 0)) :=
      paOpaque_eq _
    sep_apply (hbody_split 0)
    sep_apply hctx_op
    sep_apply hcfg_op.symm
    sep_step -- jPtr
    sep_step -- sLen
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hjPtr_1 hsLen
    subst jPtr_1 sLen
    sep_step -- sRenPtr := jPtr - sLen
    have hsren_e : sRenPtr_1 = sRenPtr := by dsimp only [jPtr] at hsRenPtr_1 ⊢; wr_omega
    subst hsren_e
    have hSren_nd : (inp.S.map fun v => inp.B.idxOf v).Nodup := by
      refine inp.hS_nd.map_on fun x hx y hy hEq => ?_
      have h1 := getD_idxOf_of_mem (inp.hS_nd |> fun _ => hSsub x hx)
      rw [hEq, getD_idxOf_of_mem (hSsub y hy)] at h1; exact h1.symm
    have hdh_eq : ∀ tbl0,
        Assn.list inp.descPtr
          [inp.B.length, inp.bPtr, inp.ownedE.length, inp.oePtr, inp.S.length, inp.sPtr,
            inp.chGraphs.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, tbl0] =
        Assn.list inp.descPtr (descHead ++ [tbl0]) := fun _ => rfl
    have hfree_map : Assn.free hp1_v (bagBud + inp.r) =
        Assn.free hp1_v (T_bag (inp.h, inp.m, inp.eMax, (inp.S.map fun v => inp.B.idxOf v).length, inp.d') J.size + inp.r) := by
      rw [List.length_map]
    sep_apply (hdh_eq 0)
    sep_apply hfree_map
    sep_step from ⟨inp.mode, inp.h, inp.a, inp.d, inp.d', inp.m, inp.eMax,
      J, Finset.range inp.B.length, inp.S.map fun v => inp.B.idxOf v, descHead,
      inp.cfgPtr, inp.descPtr, sRenPtr, jPtr, inp.statePtr, inp.st1, inp.st2, hp1_v, inp.r⟩ -- procStageP
    · sep_apply (hdh_eq (if tag = 0 then tblPtr else 0)).symm
      sep_apply (hbody_split (if tag = 0 then tblPtr else 0)).symm
      sep_apply hctx_op.symm
      refine SE.ret (EvalsTo.reg _) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocPostRunABSpec, Expr.size]
      rw [show [inp.cfgPtr, inp.gPtr, inp.descPtr, deg, inp.cPtr, inp.soPtr, inp.svPtr,
        inp.allHPtrArr, inp.posBuf, inp.statePtr, hp1_v, jPtr, inp.S.length, sRenPtr, hp2].getD 14 0 = hp2 from rfl]
      simp only [Assn.iSup_mul]
      refine Assn.le_iSup_of tag (Assn.le_iSup_of tblPtr (Assn.le_iSup_of tbl ?_))
      have hhp2_le_bag : hp2 ≤ hp1_v + bagBud := by
        have h3 : hp2 ≤ hp1_v + T_bag (inp.h, inp.m, inp.eMax, (inp.S.map fun v => inp.B.idxOf v).length, inp.d') J.size := ‹_›
        rw [List.length_map] at h3; exact h3
      rw [pure_eq_one_pa (⟨rfl, ‹_›, ‹_›, ‹_›, hhp2_le_bag, ‹_›⟩ :
          [inp.cfgPtr, inp.gPtr, inp.descPtr, deg, inp.cPtr, inp.soPtr, inp.svPtr,
            inp.allHPtrArr, inp.posBuf, inp.statePtr] =
          [inp.cfgPtr, inp.gPtr, inp.descPtr, inp.C.length, inp.cPtr, inp.soPtr, inp.svPtr,
            inp.allHPtrArr, inp.posBuf, inp.statePtr] ∧
          (tag = 0 ∨ tag = 1) ∧ hp1_v + 3 ≤ tblPtr ∧ tblPtr + tbl.length ≤ hp2 ∧
          hp2 ≤ hp1_v + bagBud ∧
          IsRocBagOutput inp.mode inp.h J (inp.S.map fun v => inp.B.idxOf v) inp.d' tag tbl), one_mul]
      have hcred : 0 ≤ (rocPostRunABBud T_bag inp.h inp.m inp.eMax inp.d'
            inp.B.length inp.ownedE.length inp.S.length deg totSc totChM J.encode.length J.size : ℤ) -
          (rocBagAssembleStageCost inp.B.length inp.ownedE.length inp.S.length deg totSc totChM : ℤ) -
          (bagBud + 160 : ℤ) - 60 := by
        unfold rocPostRunABBud; dsimp only [bagBud]; wr_omega
      refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
        dsimp only [deg, chSeps, totSc, chF, totChM, J, bagBud] at hcred ⊢
        simp only [List.length_map] at *; wr_omega)) le_rfl).trans (le_of_eq ?_)
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact rocRunAB_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    all_goals
      simp only [descHead, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.length_map]
  · dsimp only [tailSp, deg, chSeps, totSc, chF, J] at hdescW ⊢
    wr_omega

/-- Run Stage C (`sendUpP`) on bag `u` when `flag == 0` and `u ≠ root`, returning `hpEnd`. -/
wram_def rocPostRunC (sendUpP : ℕ)
    (cfgPtr, u, root, descPtr, statePtr, allHPtrs, hp2) {
  flag := mem[statePtr]
  if flag == 0 {
    if u == root {
      return hp2
    } else {
      mode := mem[cfgPtr]
      d' := mem[cfgPtr + 4]
      jPtr := mem[descPtr + 11]
      sLen := mem[descPtr + 4]
      sRenPtr := jPtr - sLen
      tblPtr := mem[statePtr + 1]
      tblLen := mem[statePtr + 2]
      hp5 := sendUpP(mode, d', u, descPtr, sRenPtr, tblPtr, tblLen, allHPtrs, hp2)
      return hp5
    }
  } else {
    return hp2
  }
}

structure RocPostRunCInput where
  mode : ℕ
  h : ℕ
  a : ℕ
  d : ℕ
  d' : ℕ
  u : ℕ
  root : ℕ
  k : ℕ
  J : Graph
  S : List ℕ
  hS_nd : S.Nodup
  flag : ℕ
  tbl : List ℕ
  descList : List ℕ
  allHPtrs : List ℕ
  cfgPtr : ℕ
  descPtr : ℕ
  sRenPtr : ℕ
  jPtr : ℕ
  statePtr : ℕ
  tblPtr : ℕ
  st1 : ℕ
  st2 : ℕ
  allHPtrArr : ℕ
  hp2 : ℕ
  r : ℕ

def rocPostRunCBud (C_tg : ℕ × ℕ → ℕ) (a d' jN jM tblLen : ℕ) : ℕ :=
  rocBagSendUpBud C_tg a d' jN jM tblLen + 100

/-- Bundled pure precondition of `rocPostRunCSpec`. -/
def RocPostRunCPre (w : ℕ) (C_tg : ℕ × ℕ → ℕ) (inp : RocPostRunCInput) : Prop :=
  let a := inp.S.length
  let bud := rocPostRunCBud C_tg a inp.d' inp.J.n inp.J.m inp.tbl.length
  (inp.mode = 0 ∨ inp.mode = 1) ∧ (inp.flag = 0 ∨ inp.flag = 1) ∧
  inp.u < inp.k ∧ inp.allHPtrs.length = inp.k ∧
  inp.J.IsValid ∧ (∀ v ∈ inp.S, v < inp.J.n) ∧
  (inp.flag = 0 → IsRocQueryOutput inp.mode inp.J inp.S inp.d' inp.tbl) ∧
  inp.descList.length = 13 ∧
  inp.descList.getD 4 0 = a ∧
  inp.descList.getD 11 0 = inp.jPtr ∧
  inp.jPtr = inp.sRenPtr + a ∧
  inp.cfgPtr + 5 < 2 ^ w ∧
  inp.descPtr + 13 < 2 ^ w ∧
  inp.sRenPtr + a < 2 ^ w ∧
  inp.jPtr + inp.J.encode.length < 2 ^ w ∧
  inp.tblPtr + inp.tbl.length < 2 ^ w ∧
  inp.statePtr + 3 < 2 ^ w ∧
  inp.allHPtrArr + inp.k < 2 ^ w ∧
  inp.hp2 + bud + inp.r < 2 ^ w ∧ 13 < 2 ^ w

def rocPostRunCSpec (w : ℕ) (eBound C_tg : ℕ × ℕ → ℕ) : Spec RocPostRunCInput where
  pre := fun inp args =>
    let a := inp.S.length
    let bud := rocPostRunCBud C_tg a inp.d' inp.J.n inp.J.m inp.tbl.length
    ⌜args = [inp.cfgPtr, inp.u, inp.root, inp.descPtr, inp.statePtr, inp.allHPtrArr, inp.hp2] ∧
      RocPostRunCPre w C_tg inp⌝ *
    Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
    Assn.list inp.descPtr inp.descList *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.sRenPtr inp.S *
    Assn.list inp.tblPtr inp.tbl *
    Assn.list inp.statePtr
      (if inp.flag = 0 then [0, inp.tblPtr, inp.tbl.length] else [1, inp.st1, inp.st2]) *
    Assn.list inp.allHPtrArr inp.allHPtrs *
    Assn.free inp.hp2 (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args hpEnd =>
    let a := inp.S.length
    let bud := rocPostRunCBud C_tg a inp.d' inp.J.n inp.J.m inp.tbl.length
    ⨆ (hPtr : ℕ) (H : Graph),
      ⌜args = [inp.cfgPtr, inp.u, inp.root, inp.descPtr, inp.statePtr, inp.allHPtrArr, inp.hp2] ∧
        (if inp.flag = 0 ∧ inp.u ≠ inp.root then
          inp.hp2 ≤ hPtr ∧ hPtr + H.encode.length ≤ hpEnd ∧ hpEnd ≤ inp.hp2 + bud ∧
          H.IsSimple ∧ a ≤ H.n ∧ H.n ≤ eBound (a, inp.d') ∧
          (∀ i < a, ∀ j < a, H.adj.Adj i j ↔ inp.J.adj.Adj (inp.S.getD i 0) (inp.S.getD j 0)) ∧
          folioVia H inp.S.toFinset (fun u => inp.S.idxOf u) (injOn_idxOf_toFinset inp.hS_nd) inp.d' =
            folio inp.J inp.S.toFinset inp.d'
        else hpEnd = inp.hp2)⌝ *
      Assn.list inp.cfgPtr [inp.mode, inp.h, inp.a, inp.d, inp.d'] *
      Assn.list inp.descPtr inp.descList *
      Assn.list inp.jPtr inp.J.encode *
      Assn.list inp.sRenPtr inp.S *
      Assn.list inp.tblPtr inp.tbl *
      Assn.list inp.statePtr
        (if inp.flag = 0 then [0, inp.tblPtr, inp.tbl.length] else [1, inp.st1, inp.st2]) *
      Assn.list inp.allHPtrArr
        (if inp.flag = 0 ∧ inp.u ≠ inp.root then inp.allHPtrs.set inp.u hPtr else inp.allHPtrs) *
      (if inp.flag = 0 ∧ inp.u ≠ inp.root then
        Assn.block inp.hp2 (hPtr - inp.hp2) * Assn.list hPtr H.encode *
        Assn.block (hPtr + H.encode.length) (hpEnd - (hPtr + H.encode.length))
       else (1 : Assn)) *
      Assn.free hpEnd inp.r

private lemma rocRunC_re_skip (C A1 A2 A3 A4 A5 A6 A7 A8 : Assn) :
    C * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * A8))))))) =
    A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * C := by ac_rfl

theorem rocPostRunC_meets {w : ℕ} {p : Program} {f sendUpP : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocPostRunC sendUpP))
    (hsu : Meets w p sendUpP (rocBagSendUpStageSpec w eBound C_tg)) :
    Meets w p f (rocPostRunCSpec w eBound C_tg) := by
  sep_enter inp with hpre
  rcases hpre with ⟨hmode01, hflag01, hu, hallLen, hJ, hSlt, hqout, hdLen, hd4, hd11, hj_sren,
    hcfgW, hdescW, hsRenW, hjW, htblW, hstW, hallW, hhpW, hw13⟩
  wr_set a := inp.S.length
  wr_set suBud := rocBagSendUpBud C_tg a inp.d' inp.J.n inp.J.m inp.tbl.length
  wr_set bud := rocPostRunCBud C_tg a inp.d' inp.J.n inp.J.m inp.tbl.length
  have hbud_eq : bud = suBud + 100 := rfl
  have hst_un : Assn.list inp.statePtr
        (if inp.flag = 0 then [0, inp.tblPtr, inp.tbl.length] else [1, inp.st1, inp.st2]) =
      Assn.list inp.statePtr [inp.flag,
        if inp.flag = 0 then inp.tblPtr else inp.st1,
        if inp.flag = 0 then inp.tbl.length else inp.st2] := by
    rcases hflag01 with h0 | h1
    · simp [h0]
    · simp [h1]
  sep_apply hst_un
  sep_step -- flag := mem[statePtr]
  simp only [List.getElem_cons_zero] at hflag
  subst flag
  sep_apply hst_un.symm
  sep_step with hfl0 -- if flag == 0
  · simp only [hfl0, ↓reduceIte]
    sep_step with hur -- if u == root
    · -- `flag = 0 ∧ u = root`: return `hp2`
      have hdrop : Assn.free inp.hp2 (bud + inp.r) ≤ Assn.free inp.hp2 inp.r * Assn.gc := by
        rw [Nat.add_comm bud inp.r, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
      sep_apply hdrop
      refine SE.ret (EvalsTo.reg _) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocPostRunCSpec, Expr.size]
      rw [show [inp.cfgPtr, inp.u, inp.root, inp.descPtr, inp.statePtr, inp.allHPtrArr, inp.hp2,
        0, 0, 0, 0, 0, 0, 0, 0, 0].getD 6 0 = inp.hp2 from rfl]
      simp only [Assn.iSup_mul]
      refine Assn.le_iSup_of 0 (Assn.le_iSup_of ⟨0, []⟩ ?_)
      simp only [hfl0, hur, ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_one]
      rw [pure_eq_one_pa (⟨trivial, trivial⟩ : True ∧ True), one_mul]
      refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by unfold bud rocPostRunCBud; wr_omega)) le_rfl).trans (le_of_eq ?_)
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact rocRunC_re_skip _ _ _ _ _ _ _ _ _
    · -- `flag = 0 ∧ u ≠ root`: call `sendUpP`
      have hne_r : inp.u ≠ inp.root := hur
      sep_step -- mode
      sep_step -- d'
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hmode hd'
      subst mode d'
      sep_step -- jPtr
      sep_step -- sLen
      have hjPtr_e : jPtr = inp.jPtr := by
        have : inp.descList[11]'(by wr_omega) = inp.jPtr := by
          rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd11
        wr_omega
      have hsLen_e : sLen = a := by
        have : inp.descList[4]'(by wr_omega) = a := by
          rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hd4
        wr_omega
      subst hjPtr_e hsLen_e
      sep_step -- sRenPtr := jPtr - sLen
      have hsRen_e : sRenPtr = inp.sRenPtr := by wr_omega
      subst hsRen_e
      sep_step -- tblPtr
      sep_step -- tblLen
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at htblPtr htblLen
      subst tblPtr tblLen
      have hfree_su : Assn.free inp.hp2 (bud + inp.r) =
          Assn.free inp.hp2 (suBud + (100 + inp.r)) :=
        congrArg (Assn.free inp.hp2) (by wr_omega)
      sep_apply hfree_su
      sep_step from ⟨inp.mode, inp.d', inp.u, inp.k, inp.J, inp.S, inp.hS_nd, inp.tbl,
        inp.descList, inp.allHPtrs, inp.descPtr, inp.sRenPtr, inp.jPtr, inp.tblPtr,
        inp.allHPtrArr, inp.hp2, 100 + inp.r⟩ -- sendUpP
      · have hdrop : Assn.free hp5 (100 + inp.r) ≤ Assn.free hp5 inp.r * Assn.gc := by
          rw [Nat.add_comm 100 inp.r, Assn.free_add']
          exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
        sep_apply hdrop
        refine SE.ret (EvalsTo.reg _) rfl rfl ?_
        dsimp only [argRegs, Outcome.value, rocPostRunCSpec, Expr.size]
        rw [show [inp.cfgPtr, inp.u, inp.root, inp.descPtr, inp.statePtr, inp.allHPtrArr, inp.hp2,
          0, inp.mode, inp.d', inp.jPtr, a, inp.sRenPtr, inp.tblPtr, inp.tbl.length, hp5].getD 15 0 = hp5 from rfl]
        simp only [Assn.iSup_mul]
        refine Assn.le_iSup_of hPtr (Assn.le_iSup_of H ?_)
        simp only [hfl0, hne_r, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hhp5_bud : hp5 ≤ inp.hp2 + rocPostRunCBud C_tg inp.S.length inp.d' inp.J.n inp.J.m inp.tbl.length := by
          have : hp5 ≤ inp.hp2 + rocBagSendUpBud C_tg inp.S.length inp.d' inp.J.n inp.J.m inp.tbl.length := ‹_›
          unfold rocPostRunCBud; wr_omega
        rw [pure_eq_one_pa (⟨trivial, ‹_›, ‹_›, hhp5_bud, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ :
            True ∧ inp.hp2 ≤ hPtr ∧ hPtr + H.encode.length ≤ hp5 ∧
            hp5 ≤ inp.hp2 + rocPostRunCBud C_tg inp.S.length inp.d' inp.J.n inp.J.m inp.tbl.length ∧
            H.IsSimple ∧ inp.S.length ≤ H.n ∧ H.n ≤ eBound (inp.S.length, inp.d') ∧
            (∀ i < inp.S.length, ∀ j < inp.S.length, H.adj.Adj i j ↔ inp.J.adj.Adj (inp.S.getD i 0) (inp.S.getD j 0)) ∧
            folioVia H inp.S.toFinset (fun u => inp.S.idxOf u) (injOn_idxOf_toFinset inp.hS_nd) inp.d' =
              folio inp.J inp.S.toFinset inp.d'), one_mul]
        refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc
          (by dsimp only [a, suBud] at hbud_eq ⊢; wr_omega)) le_rfl).trans (le_of_eq ?_)
        simp only [List.prod_cons, List.prod_nil, mul_one]
        ac_rfl
      · exact hqout hfl0
      · dsimp only [a, suBud] at hbud_eq hhpW ⊢; wr_omega
  · -- `flag ≠ 0` (`flag = 1`): return `hp2`
    have hdrop : Assn.free inp.hp2 (bud + inp.r) ≤ Assn.free inp.hp2 inp.r * Assn.gc := by
      rw [Nat.add_comm bud inp.r, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
    sep_apply hdrop
    refine SE.ret (EvalsTo.reg _) rfl rfl ?_
    dsimp only [argRegs, Outcome.value, rocPostRunCSpec, Expr.size]
    rw [show [inp.cfgPtr, inp.u, inp.root, inp.descPtr, inp.statePtr, inp.allHPtrArr, inp.hp2,
      inp.flag, 0, 0, 0, 0, 0, 0, 0, 0].getD 6 0 = inp.hp2 from rfl]
    simp only [Assn.iSup_mul]
    refine Assn.le_iSup_of 0 (Assn.le_iSup_of ⟨0, []⟩ ?_)
    simp only [hfl0, false_and, ↓reduceIte, mul_one]
    rw [pure_eq_one_pa (⟨trivial, trivial⟩ : True ∧ True), one_mul]
    refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by unfold bud rocPostRunCBud; wr_omega)) le_rfl).trans (le_of_eq ?_)
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact rocRunC_re_skip _ _ _ _ _ _ _ _ _

/-- Load child slice `(deg, cPtr)` and separator pointers from `hdrPtr` and invoke `runABP`. -/
wram_def rocPostChildRunAB (runABP : ℕ)
    (cfgPtr, hdrPtr, gPtr, u, descPtr, allHPtrs, posBuf, statePtr) {
  sepOff := mem[hdrPtr + 7]
  sepVal := mem[hdrPtr + 8]
  chOff := mem[hdrPtr + 9]
  chVal := mem[hdrPtr + 10]
  cLo := mem[chOff + u]
  cHi := mem[chOff + u + 1]
  deg := cHi - cLo
  cPtr := chVal + cLo
  hp2 := runABP(cfgPtr, gPtr, descPtr, deg, cPtr, sepOff, sepVal, allHPtrs, posBuf, statePtr)
  return hp2
}

/-- Stage A+B half of one active postorder bag `u`: `rocPostInitDesc` → `rocPostChildRunAB`,
returning `hp2`. -/
wram_def rocPostPrepAB (initDescP childRunABP : ℕ)
    (cfgPtr, hdrPtr, gPtr, u, curHp, allHPtrs, descPtrArr, posBuf, statePtr) {
  descPtr := initDescP(hdrPtr, u, curHp, descPtrArr)
  hp2 := childRunABP(cfgPtr, hdrPtr, gPtr, u, descPtr, allHPtrs, posBuf, statePtr)
  return hp2
}

/-- Active per-bag postorder step on bag `u`: `rocPostPrepAB` → `rocPostRunC`, returning `hpEnd`. -/
wram_def rocPostActiveBag (prepABP runCP : ℕ)
    (cfgPtr, hdrPtr, gPtr, u, curHp, allHPtrs, descPtrArr, posBuf, statePtr) {
  hp2 := prepABP(cfgPtr, hdrPtr, gPtr, u, curHp, allHPtrs, descPtrArr, posBuf, statePtr)
  root := mem[hdrPtr + 1]
  descPtr := mem[descPtrArr + u]
  hpEnd := runCP(cfgPtr, u, root, descPtr, statePtr, allHPtrs, hp2)
  return hpEnd
}

/-- One iteration of the postorder loop at index `idx < k`: if `mem[statePtr] == 0` loads
`u = postOrd[idx]` and delegates to `activeBagP`; otherwise returns `curHp` immediately. -/
wram_def rocPostorderStep (activeBagP : ℕ)
    (cfgPtr, hdrPtr, gPtr, idx, curHp, allHPtrs, descPtrArr, posBuf, statePtr) {
  flag := mem[statePtr]
  if flag == 0 {
    postPtr := mem[hdrPtr + 11]
    u := mem[postPtr + idx]
    nextHp := activeBagP(cfgPtr, hdrPtr, gPtr, u, curHp, allHPtrs, descPtrArr, posBuf, statePtr)
    return nextHp
  } else {
    return curHp
  }
}

/-! ## Section 4: Full postorder loop (`rocPostorderLoop`) -/

/-- Full bottom-up postorder DP loop of the rows-or-clique step of Lemma 14.1:
lays out `posBuf` (`G.n` zeros), `allHPtrs` (`k` zeros), `descPtrArr` (`k` zeros), and `statePtr`
(`3` zeros) at `hpLoop` (using zero-initialized `Assn.free`), then runs `for idx in 0 .. k`
calling `stepP`, returning `endHp`. -/
wram_def rocPostorderLoop (stepP : ℕ) (cfgPtr, hdrPtr, gPtr, hpLoop) {
  k := mem[hdrPtr]
  n := mem[hdrPtr + 12]
  posBuf := hpLoop
  allHPtrs := posBuf + n
  descPtrArr := allHPtrs + k
  statePtr := descPtrArr + k
  curHp := statePtr + 3
  for idx in 0 .. k {
    curHp := stepP(cfgPtr, hdrPtr, gPtr, idx, curHp, allHPtrs, descPtrArr, posBuf, statePtr)
  }
  return curHp
}

/-- Bundled state arrays (`posBuf`, `allHPtrs`, `descPtrArr`, `statePtr`) during `rocPostorderLoop`. -/
def rocPostStateArrays (n hpLoop k : ℕ) (st : RocPostLoopState) : Assn :=
  Assn.list hpLoop (List.replicate n 0) *
  Assn.list (hpLoop + n) st.allHPtrs *
  Assn.list (hpLoop + n + k) st.descPtrs *
  Assn.list (hpLoop + n + k + k) [st.flag, st.lastTblPtr, st.lastTblLen]

/-- Named input for `rocPostorderStepSpec`. -/
structure RocPostStepInput where
  mode : ℕ
  h : ℕ
  d : ℕ
  G : Graph
  X : List ℕ
  out : RocPrepTreeOut G X (rowsOrCliqueM h X.length)
  cfgPtr : ℕ
  hdrPtr : ℕ
  hpTree : ℕ
  gPtr : ℕ
  xPtr : ℕ
  hpLoop : ℕ
  maxCur : ℕ
  idx : ℕ
  st : RocPostLoopState
  tailR : ℕ

/-- Specification of `rocPostorderStep`. -/
def rocPostorderStepSpec (w : ℕ) (eBound C_tg : ℕ × ℕ → ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RocPostStepInput where
  pre := fun inp args =>
    let k := inp.out.D.k
    let baseCur := inp.hpLoop + inp.G.n + k + k + 3
    let u := (postorderList k inp.out.dist).getD inp.idx 0
    let stepBud := rocBagBudAt eBound C_tg T_bag inp.out inp.h inp.d u
    let remBud := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d inp.idx
    let d' := rowsOrCliqueD' inp.d inp.h
    let m := rowsOrCliqueM inp.h inp.X.length
    let eMax := rocEMaxOf eBound m d'
    let t := rowsOrCliqueT inp.h
    let pVal := t * t * max m (eMax + 1)
    ⌜args = [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.idx, inp.st.curHp,
        inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k] ∧
      (inp.mode = 0 ∨ inp.mode = 1) ∧ 2 ≤ inp.h ∧
      inp.G.IsValid ∧ inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
      inp.idx < k ∧
      RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur inp.maxCur inp.idx inp.st ∧
      inp.hdrPtr + 16 ≤ inp.out.boPtr ∧ inp.out.oeVal + inp.G.m ≤ inp.hpTree ∧
      inp.cfgPtr + 10 < 2 ^ w ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.hpTree < 2 ^ w ∧
      inp.mode < 2 ^ w ∧ inp.h < 2 ^ w ∧ pVal < 2 ^ w ∧ d' < 2 ^ w ∧
      inp.maxCur + inp.tailR < 2 ^ w ∧ 13 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
    rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
    rocPostStateArrays inp.G.n inp.hpLoop k inp.st *
    rocPostLoopWork inp.out baseCur inp.idx inp.st *
    Assn.free inp.st.curHp (remBud + inp.tailR) *
    $ ((stepBud + 140 : ℕ) : ℤ)
  post := fun inp args nextHp =>
    let k := inp.out.D.k
    let baseCur := inp.hpLoop + inp.G.n + k + k + 3
    let remNext := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d (inp.idx + 1)
    ⨆ st' : RocPostLoopState,
      ⌜args = [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.idx, inp.st.curHp,
          inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k] ∧
        nextHp = st'.curHp ∧
        RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur inp.maxCur (inp.idx + 1) st'⌝ *
      Assn.list inp.gPtr inp.G.encode *
      rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
      rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
      rocPostStateArrays inp.G.n inp.hpLoop k st' *
      rocPostLoopWork inp.out baseCur (inp.idx + 1) st' *
      Assn.free st'.curHp (remNext + inp.tailR)

/-- Named input for `rocPostorderLoopSpec`. -/
structure RocPostLoopInput where
  mode : ℕ
  h : ℕ
  d : ℕ
  G : Graph
  X : List ℕ
  out : RocPrepTreeOut G X (rowsOrCliqueM h X.length)
  cfgPtr : ℕ
  hdrPtr : ℕ
  hpTree : ℕ
  gPtr : ℕ
  xPtr : ℕ
  hpLoop : ℕ
  r : ℕ

/-- Specification of `rocPostorderLoop` with total budget `rocPostLoopBud`. -/
def rocPostorderLoopSpec (w : ℕ) (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) :
    Spec RocPostLoopInput where
  pre := fun inp args =>
    let m := rowsOrCliqueM inp.h inp.X.length
    let d' := rowsOrCliqueD' inp.d inp.h
    let eMax := rocEMaxOf eBound m d'
    let t := rowsOrCliqueT inp.h
    let pVal := t * t * max m (eMax + 1)
    let L := C_lean m * (inp.G.size + 1) + C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1)
    let bud := rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (inp.h, inp.X.length, inp.d) inp.G.size
    ⌜args = [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.hpLoop] ∧
      (inp.mode = 0 ∨ inp.mode = 1) ∧ 2 ≤ inp.h ∧
      inp.G.IsValid ∧ inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
      inp.out.D.k ≤ L ∧ totalBagSize inp.out.D ≤ L ∧
      inp.hdrPtr + 16 ≤ inp.out.boPtr ∧ inp.out.oeVal + inp.G.m ≤ inp.hpTree ∧
      inp.cfgPtr + 10 < 2 ^ w ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.hpTree < 2 ^ w ∧
      inp.mode < 2 ^ w ∧ inp.h < 2 ^ w ∧ pVal < 2 ^ w ∧ d' < 2 ^ w ∧
      inp.hpLoop + bud + inp.r < 2 ^ w ∧ 13 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
    rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
    Assn.free inp.hpLoop (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args endHp =>
    let k := inp.out.D.k
    let baseCur := inp.hpLoop + inp.G.n + k + k + 3
    let bud := rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (inp.h, inp.X.length, inp.d) inp.G.size
    ⨆ st : RocPostLoopState,
      ⌜args = [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.hpLoop] ∧
        endHp = st.curHp ∧ baseCur ≤ endHp ∧ endHp ≤ inp.hpLoop + bud ∧
        RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur (inp.hpLoop + bud) k st⌝ *
      Assn.list inp.gPtr inp.G.encode *
      rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
      rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
      rocPostStateArrays inp.G.n inp.hpLoop k st *
      rocPostLoopWork inp.out baseCur k st *
      Assn.free endHp inp.r

private lemma tree_dist_lt_k {D : TreeDecomp} (hT : D.tree.IsTree) (r t : Fin D.k) :
    D.tree.dist r t < D.k := by
  obtain ⟨p, hp, hlen⟩ := (hT.1.preconnected r t).exists_path_of_dist
  rw [← hlen]
  have hle : p.support.length ≤ Fintype.card (Fin D.k) := hp.support_nodup.length_le_card
  simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
  wr_omega

/-- Pure mathematical helper for one active postorder bag `u = postOrd[idx]` (`st.flag = 0`):
extracts child graph validity/folio properties from `RocPostLoopInv`, applies `rocBagStep_props`,
and proves `J.size ≤ rocBagJBound` and all static budget inequalities. -/
private theorem rocActiveBag_math {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d mode baseCur maxCur idx : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup) (hXlt : ∀ v ∈ X, v < G.n) (hh2 : 2 ≤ h)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    (hidx : idx < out.D.k) {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out mode h d baseCur maxCur idx st)
    (hfl0 : st.flag = 0) :
    let m := rowsOrCliqueM h X.length
    let d' := rowsOrCliqueD' d h
    let eMax := rocEMaxOf eBound m d'
    let postOrd := postorderList out.D.k out.dist
    let u := postOrd.getD idx 0
    let B := bagFun out.D u
    let OE := ownedEdgeIdsFun G out.dist out.high u
    let sf := sepFun X out.r.1 out.high (bagFun out.D)
    let S := sf u
    let C := childrenFun out.par out.r.1 out.D.k u
    let chSeps := C.map sf
    let chGraphs := C.map fun c => (st.recs c).H
    let chGPtrs := C.map fun c => st.allHPtrs.getD c 0
    let J := rocAssembledGraph G B OE chSeps chGraphs
    let totSc := start (fun i => sf (C.getD i 0)) C.length
    u < out.D.k ∧
    C.Nodup ∧ (∀ c ∈ C, c ∈ postOrd.take idx ∧ c ≠ out.r.1 ∧ c < out.D.k) ∧
    (∀ i < C.length, chGPtrs.getD i 0 = (st.recs (C.getD i 0)).hPtr) ∧
    (∀ i < C.length, (chGraphs.getD i ⟨0, []⟩).IsSimple ∧
      (chSeps.getD i []).length ≤ (chGraphs.getD i ⟨0, []⟩).n ∧
      (chGraphs.getD i ⟨0, []⟩).n ≤ eMax) ∧
    (∀ v ∈ B, v < G.n) ∧ (∀ v ∈ S, v ∈ B) ∧ S.Nodup ∧ S.length < m ∧
    (∀ eid ∈ OE, eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B) ∧
    (∀ sc ∈ chSeps, ∀ v ∈ sc, v ∈ B) ∧
    J.IsValid ∧
    RocBagPeelCond h m eMax J (Finset.range B.length) (S.map fun v => B.idxOf v).toFinset ∧
    (∀ hu : u < out.D.k,
      folio J (S.map fun v => B.idxOf v).toFinset d' =
        folio (rocSubGraph G out.hLean.1.2.2.1 out.r out.dist out.high ⟨u, hu⟩)
          (S.map fun v => B.idxOf v).toFinset d') ∧
    ((completeGraph h).HasMinor J → (completeGraph h).HasMinor G) ∧
    J.size ≤ rocBagJBound out eMax u ∧
    (∀ tblLen ≤ T_bag (h, m, eMax, S.length, d') J.size,
      S.length + 6 + rocPostInitDescCost S.length +
      rocPostRunABBud T_bag h m eMax d' B.length OE.length S.length C.length totSc
        (rocChEdgeSum chGraphs C.length) J.encode.length J.size +
      rocPostRunCBud C_tg S.length d' J.n J.m tblLen + 140 ≤
      rocBagBudAt eBound C_tg T_bag out h d u) := by
  intro m d' eMax postOrd u B OE sf S C chSeps chGraphs chGPtrs J totSc
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  have hpo_len : postOrd.length = out.D.k := postorderList_length hk_pos out.dist
  have hpo_perm : postOrd.Perm (List.range out.D.k) := postorderList_perm hk_pos out.dist
  have hpo_nd : postOrd.Nodup := postorderList_nodup hk_pos out.dist
  have hu_mem : u ∈ postOrd := by
    dsimp only [u]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
  have hu_lt : u < out.D.k := List.mem_range.mp (hpo_perm.subset hu_mem)
  have hdist_lt : ∀ t < out.D.k, out.dist.getD t 0 < out.D.k := fun t ht => by
    rw [out.hdist ⟨t, ht⟩]; exact tree_dist_lt_k out.hD_G.2.2.1 out.r ⟨t, ht⟩
  have hC_nd : C.Nodup := childrenFun_nodup out.par out.r.1 out.D.k u
  have hC_info : ∀ c ∈ C, c ∈ postOrd.take idx ∧ c ≠ out.r.1 ∧ c < out.D.k := by
    intro c hc
    obtain ⟨hc_lt, hc_ne, hpar_c⟩ := mem_childrenFun_iff.mp hc
    have hc_dist : out.dist.getD c 0 = out.dist.getD u 0 + 1 := by
      have hadj := (out.hpar.2 ⟨c, hc_lt⟩ (fun hEq => hc_ne (congrArg Fin.val hEq))).2
      rw [out.hdist ⟨c, hc_lt⟩, out.hdist ⟨u, hu_lt⟩]
      have hpu : (⟨out.par.getD c 0, (out.hpar.2 ⟨c, hc_lt⟩ (fun hEq => hc_ne (congrArg Fin.val hEq))).1⟩ : Fin out.D.k) =
          ⟨u, hu_lt⟩ := Fin.ext hpar_c
      rw [hpu] at hadj
      exact hadj.2.symm
    have hbef := postorderList_child_before_parent hk_pos hdist_lt hc_lt hu_lt (by wr_omega)
    have hu_idx : postOrd.idxOf u = idx := by
      dsimp only [u]; rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.Nodup.idxOf_getElem hpo_nd idx (by wr_omega)
    have hc_idx : postOrd.idxOf c < idx := hu_idx ▸ hbef
    have hc_mem_po : c ∈ postOrd := hpo_perm.symm.subset (List.mem_range.mpr hc_lt)
    have hc_take : c ∈ postOrd.take idx := by
      have hget : (postOrd.take idx)[postOrd.idxOf c]'(by simp [hpo_len]; wr_omega) = c := by
        rw [List.getElem_take, List.getElem_idxOf (List.idxOf_lt_length_of_mem hc_mem_po)]
      exact hget ▸ List.getElem_mem _
    exact ⟨hc_take, hc_ne, hc_lt⟩
  obtain ⟨_, _, _, _, hallLen, _, hact, _⟩ := hinv
  obtain ⟨hrecs, _, _⟩ := hact hfl0
  have hchild_rec : ∀ c ∈ C,
      st.allHPtrs.getD c 0 = (st.recs c).hPtr ∧
      RocBagRecValid eBound out mode h d' c (st.recs c) := by
    intro c hc
    obtain ⟨hc_take, hc_ne, _⟩ := hC_info c hc
    obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem hc_take
    have hj_lt : j < idx := by simp [hpo_len] at hj_len; wr_omega
    have hj_po : j < postOrd.length := by wr_omega
    have hcj : postOrd.getD j 0 = c := by
      rw [List.getD_eq_getElem _ _ hj_po, ← List.getElem_take (h := hj_len)]
      exact hj_eq
    have hr := hrecs j hj_lt
    rw [hcj] at hr
    exact ⟨hr.2.2.2.1 hc_ne, hr.2.2.2.2.1⟩
  have hchGPtrs_eq : ∀ i < C.length, chGPtrs.getD i 0 = (st.recs (C.getD i 0)).hPtr := by
    intro i hi
    dsimp only [chGPtrs]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]
    have hcm : C[i]'hi ∈ C := List.getElem_mem hi
    have h1 := (hchild_rec (C[i]'hi) hcm).1
    simpa [List.getD_eq_getElem _ _ hi] using h1
  have hXm : X.length < m := lt_rowsOrCliqueM h X.length
  have hchProps_all : ∀ i < C.length, (chGraphs.getD i ⟨0, []⟩).IsSimple ∧
      (chSeps.getD i []).length ≤ (chGraphs.getD i ⟨0, []⟩).n ∧
      (chGraphs.getD i ⟨0, []⟩).n ≤ eMax := by
    intro i hi
    have hcm : C[i]'hi ∈ C := List.getElem_mem hi
    obtain ⟨_, hc_ne, hc_lt⟩ := hC_info _ hcm
    have hval := (hchild_rec _ hcm).2
    have hne_c := hval.2.2.2.2.2.2.2.2.2.2.1 hc_ne
    have hH_eq : chGraphs.getD i ⟨0, []⟩ = (st.recs (C[i]'hi)).H := by
      dsimp only [chGraphs]; rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
    have hsc_eq : chSeps.getD i [] = sf (C[i]'hi) := by
      dsimp only [chSeps]; rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
    rw [hH_eq, hsc_eq]
    have hsc_lt : (sf (C[i]'hi)).length < m :=
      sepFun_length_lt out.hLean out.r out.hpar out.hhigh_lean hXnd hXm out.hBnd ⟨C[i]'hi, hc_lt⟩
    exact ⟨hne_c.2.2.1, hne_c.2.2.2.1, le_trans hne_c.2.2.2.2.1 (le_rocEMaxOf eBound hsc_lt)⟩
  have hstep := rocBagStep_props (eMax := eMax) (chGraphs := chGraphs) hG hXnd hXlt hXm hh2 (le_max_right d h)
    (rowsOrCliqueR_add_half_lt_M h X.length) out.hLean out.r out.hrX out.hpar out.hdist
    out.hhigh_lean out.hBnd ⟨u, hu_lt⟩ (by simp only [chGraphs, List.length_map]; rfl) (fun i hi => by
      have hiC : i < C.length := by simpa [chGraphs] using hi
      have hcm : C[i]'hiC ∈ C := List.getElem_mem hiC
      obtain ⟨_, hc_ne, hc_lt⟩ := hC_info _ hcm
      have hval := (hchild_rec _ hcm).2
      have hne_c := hval.2.2.2.2.2.2.2.2.2.2.1 hc_ne
      have hsc_lt : (sf (C[i]'hiC)).length < m :=
        sepFun_length_lt out.hLean out.r out.hpar out.hhigh_lean hXnd hXm out.hBnd ⟨C[i]'hiC, hc_lt⟩
      dsimp only [chGraphs]
      rw [List.getElem_map]
      exact ⟨hne_c.2.2.1.1, hne_c.2.2.2.1, le_trans hne_c.2.2.2.2.1 (le_rocEMaxOf eBound hsc_lt),
        hne_c.2.2.2.2.2.2 hc_lt (sepFun_nodup hXnd out.hBnd hc_lt) _⟩)
  have hBlt : ∀ v ∈ B, v < G.n := fun v hv =>
    out.hD_G.2.2.2.2.1 ⟨u, hu_lt⟩ v ((mem_bag_iff_mem_bagFun out.D u v).mpr hv)
  have hSnd : S.Nodup := sepFun_nodup hXnd out.hBnd hu_lt
  have hSlt_m : S.length < m := sepFun_length_lt out.hLean out.r out.hpar out.hhigh_lean hXnd hXm out.hBnd ⟨u, hu_lt⟩
  have hSsub : ∀ v ∈ S, v ∈ B := by
    intro v hv
    dsimp only [S, sf, sepFun] at hv
    split_ifs at hv with hur
    · dsimp only [B]; rw [hur]
      exact (mem_bag_iff_mem_bagFun out.D out.r.1 v).mp (out.hrX (List.mem_toFinset.mpr hv))
    · exact (List.mem_filter.mp hv).1
  have hOE : ∀ eid ∈ OE, eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B := by
    intro eid heid
    obtain ⟨hlt, hown⟩ := mem_ownedEdgeIdsFun_iff.mp heid
    have hm := rocEdgeOwner_mem_bag hG out.hD_G out.r out.hdist out.hhigh hlt
    dsimp only at hm; rw [hown] at hm
    exact ⟨hlt, (mem_bag_iff_mem_bagFun out.D u _).mp hm.2.1, (mem_bag_iff_mem_bagFun out.D u _).mp hm.2.2⟩
  have hscSub : ∀ sc ∈ chSeps, ∀ v ∈ sc, v ∈ B := by
    intro sc hsc v hv
    obtain ⟨c, hcC, rfl⟩ := List.mem_map.mp hsc
    obtain ⟨hc_lt, hc_ne, hpar_c⟩ := mem_childrenFun_iff.mp hcC
    have h1 := ((rocSubV_child_inter (X := X) out.hLean.1 out.r out.hpar out.hhigh_lean ⟨u, hu_lt⟩).1 c hcC hc_lt).2
    have hv_in : v ∈ rocSubV out.hLean.1.2.2.1 out.r ⟨c, hc_lt⟩ ∩ out.D.bag u :=
      h1.symm ▸ List.mem_toFinset.mpr hv
    exact (mem_bag_iff_mem_bagFun out.D u v).mp (Finset.mem_inter.mp hv_in).2
  have hJsize : J.size ≤ rocBagJBound out eMax u := by
    have hchS : ∀ H ∈ chGraphs, H.IsSimple ∧ H.n ≤ eMax := by
      intro H hH
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH
      have hiC : i < C.length := by simpa [chGraphs] using hi
      have hp := hchProps_all i hiC
      rw [List.getD_eq_getElem _ _ hi] at hp
      exact ⟨hp.1, hp.2.2⟩
    have h1 := rocAssembledGraph_size_le_deg (G := G) (B := B) (ownedE := OE) (chSeps := chSeps) hchS
    simpa [chGraphs, rocBagJBound] using h1
  refine ⟨hu_lt, hC_nd, hC_info, hchGPtrs_eq, hchProps_all, hBlt, hSsub, hSnd, hSlt_m, hOE, hscSub,
    hstep.1, hstep.2.1, fun hu' => by
      have : (⟨u, hu'⟩ : Fin out.D.k) = ⟨u, hu_lt⟩ := rfl
      rw [this]; exact hstep.2.2.1,
    hstep.2.2.2, hJsize, fun tblLen htblLen => ?_⟩
  have htb_le : T_bag (h, m, eMax, S.length, d') J.size ≤ rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax u) :=
    le_rocTBagMono eBound T_bag hSlt_m hJsize
  have hctg_le : C_tg (S.length, d') ≤ rocCtgMax C_tg m d' := le_rocCtgMax C_tg hSlt_m
  have hJn : J.n ≤ rocBagJBound out eMax u := le_trans (by unfold Graph.size; wr_omega) hJsize
  have hJm : J.m ≤ rocBagJBound out eMax u := le_trans (by unfold Graph.size; wr_omega) hJsize
  have hJenc : J.encode.length ≤ 2 + 2 * rocBagJBound out eMax u := by
    have : J.encode.length = 2 + 2 * J.m := by
      unfold Graph.encode encPairs Graph.m; simp [List.length_flatMap]; wr_omega
    wr_omega
  have htotChM : rocChEdgeSum chGraphs C.length ≤ rocBagJBound out eMax u := by
    have hcm_le : rocChEdgeSum chGraphs C.length ≤ J.m := by
      dsimp only [J, rocAssembledGraph, Graph.m]
      rw [List.length_append]
      have hlen : (rocChRemapEdges B chSeps chGraphs).length = rocChEdgeSum chGraphs C.length := by
        unfold rocChRemapEdges
        have hcgL : chGraphs.length = C.length := by simp [chGraphs]
        rw [hcgL]
        suffices ∀ n, ((List.range n).flatMap (rocChOneEdges B chSeps chGraphs B.length)).length =
            rocChEdgeSum chGraphs n from this C.length
        intro n; induction n with
        | zero => simp [rocChEdgeSum]
        | succ n ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
            rocChOneEdges, List.length_map, ih, rocChEdgeSum_succ]; rfl
      wr_omega
    wr_omega
  unfold rocBagBudAt rocStaticBagBud rocPostInitDescCost rocPostRunABBud rocPostRunCBud
    rocBagSendUpBud rocBagAssembleStageTailSpace rocBagAssembleStageCost rocAssembleBagCost
    rocBuildNamedAdjCost rocStripWitnessesCost
  dsimp only
  have hS_m : S.length * S.length ≤ m * m := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have hmul_tg : C_tg (S.length, d') * (tblLen + S.length * S.length + 1) ≤
      rocCtgMax C_tg m d' * (rocTBagMono eBound T_bag (h, X.length, d) (rocBagJBound out eMax u) + m * m + 1) :=
    Nat.mul_le_mul hctg_le (by wr_omega)
  dsimp only [S, B, OE, C, totSc, m, d', eMax, sf, u] at htb_le hJn hJm hJenc htotChM hS_m hmul_tg hSlt_m htblLen ⊢
  wr_omega

/-- Specification of `rocPostActiveBag`. -/
def rocPostActiveBagSpec (w : ℕ) (eBound C_tg : ℕ × ℕ → ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RocPostStepInput where
  pre := fun inp args =>
    let k := inp.out.D.k
    let baseCur := inp.hpLoop + inp.G.n + k + k + 3
    let u := (postorderList k inp.out.dist).getD inp.idx 0
    let stepBud := rocBagBudAt eBound C_tg T_bag inp.out inp.h inp.d u
    let remBud := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d inp.idx
    let d' := rowsOrCliqueD' inp.d inp.h
    let m := rowsOrCliqueM inp.h inp.X.length
    let eMax := rocEMaxOf eBound m d'
    let t := rowsOrCliqueT inp.h
    let pVal := t * t * max m (eMax + 1)
    ⌜args = [inp.cfgPtr, inp.hdrPtr, inp.gPtr, u, inp.st.curHp,
        inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k] ∧
      (inp.mode = 0 ∨ inp.mode = 1) ∧ 2 ≤ inp.h ∧
      inp.G.IsValid ∧ inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
      inp.idx < k ∧ inp.st.flag = 0 ∧
      RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur inp.maxCur inp.idx inp.st ∧
      inp.hdrPtr + 16 ≤ inp.out.boPtr ∧ inp.out.oeVal + inp.G.m ≤ inp.hpTree ∧
      inp.cfgPtr + 10 < 2 ^ w ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.hpTree < 2 ^ w ∧
      inp.mode < 2 ^ w ∧ inp.h < 2 ^ w ∧ pVal < 2 ^ w ∧ d' < 2 ^ w ∧
      inp.maxCur + inp.tailR < 2 ^ w ∧ 13 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
    rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
    rocPostStateArrays inp.G.n inp.hpLoop k inp.st *
    rocPostLoopWork inp.out baseCur inp.idx inp.st *
    Assn.free inp.st.curHp (remBud + inp.tailR) *
    $ ((stepBud + 80 : ℕ) : ℤ)
  post := fun inp args nextHp =>
    let k := inp.out.D.k
    let baseCur := inp.hpLoop + inp.G.n + k + k + 3
    let u := (postorderList k inp.out.dist).getD inp.idx 0
    let remNext := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d (inp.idx + 1)
    ⨆ st' : RocPostLoopState,
      ⌜args = [inp.cfgPtr, inp.hdrPtr, inp.gPtr, u, inp.st.curHp,
          inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k] ∧
        nextHp = st'.curHp ∧
        RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur inp.maxCur (inp.idx + 1) st'⌝ *
      Assn.list inp.gPtr inp.G.encode *
      rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
      rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
      rocPostStateArrays inp.G.n inp.hpLoop k st' *
      rocPostLoopWork inp.out baseCur (inp.idx + 1) st' *
      Assn.free st'.curHp (remNext + inp.tailR)

private lemma rocActiveBag_re (C A1 A2 A3 A4 A5 A6 : Assn) :
    C * (A1 * (A2 * (A3 * (A4 * (A5 * A6))))) = A1 * A2 * A3 * A4 * A5 * A6 * C := by ac_rfl

private lemma rocPostActiveBag_tag0_work {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) {baseCur idx hp1 hp2 hpEnd tblPtr hPtr : ℕ}
    {st : RocPostLoopState} {tbl : List ℕ} {H : Graph}
    (hidx : idx < out.D.k) (hfl0 : st.flag = 0) :
    let postOrd := postorderList out.D.k out.dist
    let u := postOrd.getD idx 0
    let B := bagFun out.D u
    let OE := ownedEdgeIdsFun G out.dist out.high u
    let sf := sepFun X out.r.1 out.high (bagFun out.D)
    let S := sf u
    let C := childrenFun out.par out.r.1 out.D.k u
    let chSeps := C.map sf
    let chGraphs := C.map fun c => (st.recs c).H
    let chGPtrs := C.map fun c => st.allHPtrs.getD c 0
    let J := rocAssembledGraph G B OE chSeps chGraphs
    let totSc := start (fun i => sf (C.getD i 0)) C.length
    let descPtr := st.curHp + S.length
    let scOffPtr := descPtr + 13
    let scValPtr := scOffPtr + C.length + 1
    let basePtr := scValPtr + totSc
    let chGPtrArr := basePtr + C.length
    let st2 := chGPtrArr + C.length
    let sRenPtr := st2 + 2
    let jPtr := sRenPtr + S.length
    let newRec : RocBagRec := ⟨st.curHp, hp1, hp2, hpEnd, tblPtr, tbl, chGraphs, chGPtrs, hPtr, H⟩
    let st' : RocPostLoopState :=
      ⟨hpEnd, 0, tblPtr, tbl.length,
        if u ≠ out.r.1 then st.allHPtrs.set u hPtr else st.allHPtrs,
        st.descPtrs.set u descPtr,
        fun v => if v = u then newRec else st.recs v⟩
    rocPostLoopWork out baseCur idx st *
    Assn.list st.curHp S *
    Assn.list descPtr [B.length, out.bvPtr + start (bagFun out.D) u,
      OE.length, out.oeVal + start (ownedEdgeIdsFun G out.dist out.high) u, S.length, st.curHp,
      C.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, tblPtr] *
    paOpaque (Assn.adj scOffPtr scValPtr C.length (fun i => (chSeps.getD i []).map B.idxOf) *
      Assn.list basePtr (rocChBases B.length chSeps chGraphs) *
      Assn.list chGPtrArr chGPtrs * Assn.block st2 2) *
    Assn.list sRenPtr (S.map fun v => B.idxOf v) *
    Assn.list jPtr J.encode *
    Assn.block hp1 (tblPtr - hp1) *
    Assn.list tblPtr tbl *
    Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) *
    (if 0 = 0 ∧ u ≠ out.r.1 then
      Assn.block hp2 (hPtr - hp2) * Assn.list hPtr H.encode *
      Assn.block (hPtr + H.encode.length) (hpEnd - (hPtr + H.encode.length))
     else (1 : Assn)) =
    rocPostLoopWork out baseCur (idx + 1) st' := by
  intro postOrd u B OE sf S C chSeps chGraphs chGPtrs J totSc descPtr scOffPtr scValPtr
    basePtr chGPtrArr st2 sRenPtr jPtr newRec st'
  have hpo_len : postOrd.length = out.D.k := postorderList_length (Fin.pos out.r) out.dist
  have hpo_nd : postOrd.Nodup := postorderList_nodup (Fin.pos out.r) out.dist
  have hu_not_in : u ∉ postOrd.take idx := by
    intro hm
    obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem hm
    have hj_lt : j < idx := by simp [hpo_len] at hj_len; wr_omega
    rw [List.getElem_take] at hj_eq
    have hu_eq : postOrd[idx]'(by wr_omega) = u := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have := (List.Nodup.getElem_inj_iff hpo_nd).mp (hj_eq.trans hu_eq.symm); wr_omega
  rw [rocPostLoopWork_eq_active out baseCur idx st hfl0,
      rocPostLoopWork_eq_active out baseCur (idx + 1) st' rfl]
  have htake1 : postOrd.take (idx + 1) = postOrd.take idx ++ [u] := by
    rw [List.take_succ_eq_append_getElem (by wr_omega)]
    dsimp only [u]; rw [List.getD_eq_getElem _ _ (by wr_omega)]
  have hcore_prev : (postOrd.take idx).map (fun v => rocBagCoreAssn G out v (st'.recs v)) =
      (postOrd.take idx).map (fun v => rocBagCoreAssn G out v (st.recs v)) := by
    apply List.map_congr_left; intro v hv
    have hne : v ≠ u := fun h => hu_not_in (h ▸ hv)
    simp [st', hne]
  have hpend_prev : rocPendingPool out.r.1 st'.recs (postOrd.take idx) =
      rocPendingPool out.r.1 st.recs (postOrd.take idx) := by
    unfold rocPendingPool; congr 1; apply List.map_congr_left; intro v hv
    have hne : v ≠ u := fun h => hu_not_in (h ▸ (List.mem_filter.mp hv).1)
    simp [st', hne]
  rw [htake1, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hcore_prev]
  unfold rocPendingPool at hpend_prev ⊢
  rw [List.filter_append, List.map_append, List.prod_append, hpend_prev, ← paOpaque_eq]
  have hcore_u : rocBagCoreAssn G out u (st'.recs u) =
      Assn.list st.curHp S *
      Assn.list descPtr [B.length, out.bvPtr + start (bagFun out.D) u,
        OE.length, out.oeVal + start (ownedEdgeIdsFun G out.dist out.high) u, S.length, st.curHp,
        C.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, tblPtr] *
      Assn.adj scOffPtr scValPtr C.length (fun i => (chSeps.getD i []).map B.idxOf) *
      Assn.list basePtr (rocChBases B.length chSeps chGraphs) *
      Assn.list chGPtrArr chGPtrs * Assn.block st2 2 *
      Assn.list sRenPtr (S.map fun v => B.idxOf v) * Assn.list jPtr J.encode *
      Assn.block hp1 (tblPtr - hp1) * Assn.list tblPtr tbl *
      Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) *
      (if u = out.r.1 then (1 : Assn)
       else Assn.block hp2 (hPtr - hp2) * Assn.block (hPtr + H.encode.length) (hpEnd - (hPtr + H.encode.length))) := by
    unfold rocBagCoreAssn; simp only [st', ↓reduceIte]; rfl
  rw [hcore_u]
  by_cases hur : u = out.r.1
  · simp only [show (u = out.r.1) ↔ True from iff_true_intro hur,
      show (u ≠ out.r.1) ↔ False from iff_false_intro (not_not.mpr hur),
      ↓reduceIte, and_false, List.filter_cons, decide_false, Bool.false_eq_true,
      List.filter_nil, List.map_nil, List.prod_nil, mul_one, st', newRec]
    ac_rfl
  · simp only [show (u = out.r.1) ↔ False from iff_false_intro hur,
      show (u ≠ out.r.1) ↔ True from iff_true_intro hur,
      ↓reduceIte, and_true, List.filter_cons, decide_true,
      List.filter_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, st', newRec]
    ac_rfl

private lemma rocPostActiveBag_tag0_inv {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {mode h d baseCur maxCur idx hp1 hp2 hpEnd tblPtr hPtr : ℕ}
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState} {tbl : List ℕ} {H : Graph}
    (hidx : idx < out.D.k) (hfl0 : st.flag = 0)
    (hinv : RocPostLoopInv eBound C_tg T_bag out mode h d baseCur maxCur idx st)
    (hSsub : ∀ v ∈ sepFun X out.r.1 out.high (bagFun out.D) ((postorderList out.D.k out.dist).getD idx 0),
      v ∈ bagFun out.D ((postorderList out.D.k out.dist).getD idx 0))
    (_hSnd : (sepFun X out.r.1 out.high (bagFun out.D) ((postorderList out.D.k out.dist).getD idx 0)).Nodup)
    (hC_info : ∀ c ∈ childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0),
      c ∈ (postorderList out.D.k out.dist).take idx ∧ c ≠ out.r.1 ∧ c < out.D.k)
    (hchGPtrs_eq : ∀ i < (childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).length,
      ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map fun c => st.allHPtrs.getD c 0).getD i 0 =
        (st.recs ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).getD i 0)).hPtr)
    (hchProps_all : ∀ i < (childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).length,
      (((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map fun c => (st.recs c).H).getD i ⟨0, []⟩).IsSimple ∧
      (((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map (sepFun X out.r.1 out.high (bagFun out.D))).getD i []).length ≤
        (((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map fun c => (st.recs c).H).getD i ⟨0, []⟩).n ∧
      (((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map fun c => (st.recs c).H).getD i ⟨0, []⟩).n ≤
        rocEMaxOf eBound (rowsOrCliqueM h X.length) (rowsOrCliqueD' d h))
    (hJval : (rocAssembledGraph G (bagFun out.D ((postorderList out.D.k out.dist).getD idx 0))
      (ownedEdgeIdsFun G out.dist out.high ((postorderList out.D.k out.dist).getD idx 0))
      ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map (sepFun X out.r.1 out.high (bagFun out.D)))
      ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map fun c => (st.recs c).H)).IsValid)
    (hfol_u : ∀ hu : (postorderList out.D.k out.dist).getD idx 0 < out.D.k,
      folio (rocAssembledGraph G (bagFun out.D ((postorderList out.D.k out.dist).getD idx 0))
        (ownedEdgeIdsFun G out.dist out.high ((postorderList out.D.k out.dist).getD idx 0))
        ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map (sepFun X out.r.1 out.high (bagFun out.D)))
        ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map fun c => (st.recs c).H))
        ((sepFun X out.r.1 out.high (bagFun out.D) ((postorderList out.D.k out.dist).getD idx 0)).map
          fun v => (bagFun out.D ((postorderList out.D.k out.dist).getD idx 0)).idxOf v).toFinset (rowsOrCliqueD' d h) =
      folio (rocSubGraph G out.hLean.1.2.2.1 out.r out.dist out.high ⟨_, hu⟩)
        ((sepFun X out.r.1 out.high (bagFun out.D) ((postorderList out.D.k out.dist).getD idx 0)).map
          fun v => (bagFun out.D ((postorderList out.D.k out.dist).getD idx 0)).idxOf v).toFinset (rowsOrCliqueD' d h))
    (hq_ok : IsRocQueryOutput mode
      (rocAssembledGraph G (bagFun out.D ((postorderList out.D.k out.dist).getD idx 0))
        (ownedEdgeIdsFun G out.dist out.high ((postorderList out.D.k out.dist).getD idx 0))
        ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map (sepFun X out.r.1 out.high (bagFun out.D)))
        ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map fun c => (st.recs c).H))
      ((sepFun X out.r.1 out.high (bagFun out.D) ((postorderList out.D.k out.dist).getD idx 0)).map
        fun v => (bagFun out.D ((postorderList out.D.k out.dist).getD idx 0)).idxOf v)
      (rowsOrCliqueD' d h) tbl)
    (hhp1_def : hp1 =
      st.curHp + (sepFun X out.r.1 out.high (bagFun out.D) ((postorderList out.D.k out.dist).getD idx 0)).length + 13 +
        (childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).length + 1 +
        start (fun i => sepFun X out.r.1 out.high (bagFun out.D)
          ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).getD i 0))
          (childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).length +
        (childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).length +
        (childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).length + 2 +
        (sepFun X out.r.1 out.high (bagFun out.D) ((postorderList out.D.k out.dist).getD idx 0)).length +
        (rocAssembledGraph G (bagFun out.D ((postorderList out.D.k out.dist).getD idx 0))
          (ownedEdgeIdsFun G out.dist out.high ((postorderList out.D.k out.dist).getD idx 0))
          ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map (sepFun X out.r.1 out.high (bagFun out.D)))
          ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map fun c => (st.recs c).H)).encode.length)
    (htbl_lo : hp1 + 3 ≤ tblPtr) (htbl_hi : tblPtr + tbl.length ≤ hp2)
    (hhpEnd_le_step : hpEnd ≤ st.curHp + rocBagBudAt eBound C_tg T_bag out h d ((postorderList out.D.k out.dist).getD idx 0))
    (hSren_nd : ((sepFun X out.r.1 out.high (bagFun out.D) ((postorderList out.D.k out.dist).getD idx 0)).map
      fun v => (bagFun out.D ((postorderList out.D.k out.dist).getD idx 0)).idxOf v).Nodup)
    (hrc : if 0 = 0 ∧ (postorderList out.D.k out.dist).getD idx 0 ≠ out.r.1 then
      let Sren := (sepFun X out.r.1 out.high (bagFun out.D) ((postorderList out.D.k out.dist).getD idx 0)).map
        fun v => (bagFun out.D ((postorderList out.D.k out.dist).getD idx 0)).idxOf v
      let J := rocAssembledGraph G (bagFun out.D ((postorderList out.D.k out.dist).getD idx 0))
        (ownedEdgeIdsFun G out.dist out.high ((postorderList out.D.k out.dist).getD idx 0))
        ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map (sepFun X out.r.1 out.high (bagFun out.D)))
        ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map fun c => (st.recs c).H)
      hp2 ≤ hPtr ∧ hPtr + H.encode.length ≤ hpEnd ∧
      hpEnd ≤ hp2 + rocPostRunCBud C_tg Sren.length (rowsOrCliqueD' d h) J.n J.m tbl.length ∧
      H.IsSimple ∧ Sren.length ≤ H.n ∧ H.n ≤ eBound (Sren.length, rowsOrCliqueD' d h) ∧
      (∀ i < Sren.length, ∀ j < Sren.length, H.adj.Adj i j ↔ J.adj.Adj (Sren.getD i 0) (Sren.getD j 0)) ∧
      folioVia H Sren.toFinset (fun u => Sren.idxOf u) (injOn_idxOf_toFinset hSren_nd) (rowsOrCliqueD' d h) =
        folio J Sren.toFinset (rowsOrCliqueD' d h)
      else hpEnd = hp2) :
    let postOrd := postorderList out.D.k out.dist
    let u := postOrd.getD idx 0
    let S := sepFun X out.r.1 out.high (bagFun out.D) u
    let C := childrenFun out.par out.r.1 out.D.k u
    let newRec : RocBagRec := ⟨st.curHp, hp1, hp2, hpEnd, tblPtr, tbl,
      C.map fun c => (st.recs c).H, C.map fun c => st.allHPtrs.getD c 0, hPtr, H⟩
    let st' : RocPostLoopState :=
      ⟨hpEnd, 0, tblPtr, tbl.length,
        if u ≠ out.r.1 then st.allHPtrs.set u hPtr else st.allHPtrs,
        st.descPtrs.set u (st.curHp + S.length),
        fun v => if v = u then newRec else st.recs v⟩
    RocPostLoopInv eBound C_tg T_bag out mode h d baseCur maxCur (idx + 1) st' := by
  intro postOrd u S C newRec st'
  wr_set k := out.D.k
  wr_set d' := rowsOrCliqueD' d h
  have hpo_len : postOrd.length = k := postorderList_length (Fin.pos out.r) out.dist
  have hpo_perm : postOrd.Perm (List.range k) := postorderList_perm (Fin.pos out.r) out.dist
  have hpo_nd : postOrd.Nodup := postorderList_nodup (Fin.pos out.r) out.dist
  have hu_lt : u < k := List.mem_range.mp (hpo_perm.subset (by dsimp only [u]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _))
  have hu_not_in : u ∉ postOrd.take idx := by
    intro hm; obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem hm
    have hj_lt : j < idx := by simp [hpo_len] at hj_len; wr_omega
    rw [List.getElem_take] at hj_eq
    have hu_eq : postOrd[idx]'(by wr_omega) = u := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have := (List.Nodup.getElem_inj_iff hpo_nd).mp (hj_eq.trans hu_eq.symm); wr_omega
  have hrem_split := rocPostRemBud_step eBound C_tg T_bag out h d idx hidx
  obtain ⟨_, _, hbase_cur, hcur_rem, hallLen, hdpLen, hact, _⟩ := hinv
  have hrc' : if u ≠ out.r.1 then
      let Sren := S.map fun v => (bagFun out.D u).idxOf v
      let J := rocAssembledGraph G (bagFun out.D u) (ownedEdgeIdsFun G out.dist out.high u)
        (C.map (sepFun X out.r.1 out.high (bagFun out.D))) (C.map fun c => (st.recs c).H)
      hp2 ≤ hPtr ∧ hPtr + H.encode.length ≤ hpEnd ∧
      hpEnd ≤ hp2 + rocPostRunCBud C_tg Sren.length d' J.n J.m tbl.length ∧
      H.IsSimple ∧ Sren.length ≤ H.n ∧ H.n ≤ eBound (Sren.length, d') ∧
      (∀ i < Sren.length, ∀ j < Sren.length, H.adj.Adj i j ↔ J.adj.Adj (Sren.getD i 0) (Sren.getD j 0)) ∧
      folioVia H Sren.toFinset (fun v => Sren.idxOf v) (injOn_idxOf_toFinset hSren_nd) d' =
        folio J Sren.toFinset d'
      else hpEnd = hp2 := by
    simpa only [true_and] using hrc
  have hcur_le_end : st.curHp ≤ hpEnd := by
    have h1 : st.curHp ≤ hp2 := by wr_omega
    by_cases hur : u = out.r.1
    · have heq : hpEnd = hp2 := by rw [ite_eq_right_iff.mpr (fun h => absurd hur h)] at hrc'; exact hrc'
      wr_omega
    · have hrc1 := hrc'; rw [ite_eq_left_iff.mpr (fun h => absurd hur h)] at hrc1; wr_omega
  have hrec_u_valid : RocBagRecValid eBound out mode h d' u newRec := by
    refine ⟨hhp1_def, htbl_lo, htbl_hi, ?_,
      by simp only [newRec, List.length_map]; rfl, by simp only [newRec, List.length_map]; rfl,
      hchProps_all, hJval, hfol_u, hq_ok, ?_, ?_⟩
    · by_cases hur : u = out.r.1
      · have heq : hpEnd = hp2 := by rw [ite_eq_right_iff.mpr (fun h => absurd hur h)] at hrc'; exact hrc'
        dsimp only [newRec]; wr_omega
      · have hrc1 := hrc'; rw [ite_eq_left_iff.mpr (fun h => absurd hur h)] at hrc1
        dsimp only [newRec]; wr_omega
    · intro hur
      have hrc1 := hrc'; rw [ite_eq_left_iff.mpr (fun h => absurd hur h)] at hrc1
      refine ⟨hrc1.1, hrc1.2.1, hrc1.2.2.2.1, by simpa using hrc1.2.2.2.2.1,
        by simpa using hrc1.2.2.2.2.2.1, ?_, ?_⟩
      · intro i hi j hj
        have h1 := hrc1.2.2.2.2.2.2.1 i (by simpa using hi) j (by simpa using hj)
        have hiS : i < S.length := hi
        have hjS : j < S.length := hj
        have hgi : (S.map fun v => (bagFun out.D u).idxOf v).getD i 0 = (bagFun out.D u).idxOf (S.getD i 0) := by
          rw [List.getD_eq_getElem _ _ (by simp; exact hiS), List.getElem_map, List.getD_eq_getElem _ _ hiS]
        have hgj : (S.map fun v => (bagFun out.D u).idxOf v).getD j 0 = (bagFun out.D u).idxOf (S.getD j 0) := by
          rw [List.getD_eq_getElem _ _ (by simp; exact hjS), List.getElem_map, List.getD_eq_getElem _ _ hjS]
        rwa [hgi, hgj] at h1
      · intro hu' hSnd' hinj'
        exact rocSendUp_child_folio_eq out.hLean.1.2.2.1 out.r ⟨u, hu'⟩ hSnd' hSsub
          hSren_nd hrc1.2.2.2.2.2.2.2 (hfol_u hu') hinj'
    · intro hur; rw [ite_eq_right_iff.mpr (fun h => absurd hur h)] at hrc'; exact hrc'
  refine ⟨by wr_omega, Or.inl rfl, le_trans hbase_cur hcur_le_end,
    by dsimp only [st', k] at hhpEnd_le_step hrem_split hcur_rem ⊢; wr_omega,
    by dsimp only [st']; split_ifs <;> simp [hallLen], by simp [st', hdpLen],
    fun _ => ⟨?_, fun h => by wr_omega, fun _ => ?_⟩, fun h => by dsimp only [st'] at h; wr_omega⟩
  · intro j hj
    by_cases hju : j = idx
    · subst j
      have hprev_e : (if idx = 0 then baseCur else (st'.recs (postOrd.getD (idx - 1) 0)).hpEnd) = st.curHp := by
        by_cases hiz : idx = 0
        · simp [hiz, (hact hfl0).2.1 hiz]
        · have hne_prev : postOrd.getD (idx - 1) 0 ≠ u := by
            intro hEq
            have h1 : postOrd[idx - 1]'(by wr_omega) = postOrd[idx]'(by wr_omega) := by
              rw [← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hEq
            have := (List.Nodup.getElem_inj_iff hpo_nd).mp h1; wr_omega
          simp only [hiz, ↓reduceIte, st', hne_prev]
          exact ((hact hfl0).2.2 (Nat.pos_of_ne_zero hiz)).1.symm
      have hst_u : st'.recs u = newRec := by dsimp only [st']; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      refine ⟨by rw [hst_u]; exact hprev_e.symm, by rw [hst_u]; exact hcur_le_end,
        by change (st.descPtrs.set u (st.curHp + S.length)).getD u 0 = (st'.recs u).bagStart + S.length
           rw [List.getD_eq_getElem _ _ (by simp [hdpLen]; exact hu_lt), List.getElem_set_self, hst_u],
        fun hur => by
          dsimp only [st']
          rw [ite_eq_left_iff.mpr (fun h => absurd hur h),
            List.getD_eq_getElem _ _ (by simp [hallLen]; exact hu_lt), List.getElem_set_self,
            ite_eq_left_iff.mpr (fun h => absurd rfl h)],
        by rw [hst_u]; exact hrec_u_valid, fun i hi => ?_⟩
      have hcm : C[i]'hi ∈ C := List.getElem_mem hi
      have hne_cu : C.getD i 0 ≠ u := by
        rw [List.getD_eq_getElem _ _ hi]
        intro hEq; exact hu_not_in (hEq ▸ (hC_info _ hcm).1)
      have hst_c : st'.recs (C.getD i 0) = st.recs (C.getD i 0) := by
        dsimp only [st']; rw [ite_eq_right_iff.mpr (fun h => absurd h hne_cu)]
      change (st'.recs u).chGraphs.getD i ⟨0, []⟩ = (st'.recs (C.getD i 0)).H ∧
        (st'.recs u).chGPtrs.getD i 0 = (st'.recs (C.getD i 0)).hPtr
      rw [hst_u, hst_c]
      refine ⟨by dsimp only [newRec]; rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hi), List.getElem_map, List.getD_eq_getElem _ _ hi],
        hchGPtrs_eq i hi⟩
    · have hj_lt : j < idx := by wr_omega
      have hne_vu : postOrd.getD j 0 ≠ u := by
        intro hEq
        have h1 : postOrd[j]'(by wr_omega) = postOrd[idx]'(by wr_omega) := by
          rw [← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hEq
        have := (List.Nodup.getElem_inj_iff hpo_nd).mp h1; wr_omega
      have hr := (hact hfl0).1 j hj_lt
      have hprev_eq : (if j = 0 then baseCur else (st'.recs (postOrd.getD (j - 1) 0)).hpEnd) =
          (if j = 0 then baseCur else (st.recs (postOrd.getD (j - 1) 0)).hpEnd) := by
        by_cases hjz : j = 0
        · simp [hjz]
        · have hne_p : postOrd.getD (j - 1) 0 ≠ u := by
            intro hEq
            have h1 : postOrd[j - 1]'(by wr_omega) = postOrd[idx]'(by wr_omega) := by
              rw [← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hEq
            have := (List.Nodup.getElem_inj_iff hpo_nd).mp h1; wr_omega
          have hst_p : st'.recs (postOrd.getD (j - 1) 0) = st.recs (postOrd.getD (j - 1) 0) := by
            dsimp only [st']; rw [ite_eq_right_iff.mpr (fun h => absurd h hne_p)]
          simp only [hjz, ↓reduceIte, hst_p]
      have hv_lt : postOrd.getD j 0 < k := by
        have hm : postOrd.getD j 0 ∈ postOrd := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        exact List.mem_range.mp (hpo_perm.subset hm)
      have hst_v : st'.recs (postOrd.getD j 0) = st.recs (postOrd.getD j 0) := by
        dsimp only [st']; rw [ite_eq_right_iff.mpr (fun h => absurd h hne_vu)]
      refine ⟨by rw [hst_v, hprev_eq]; exact hr.1, by rw [hst_v]; exact hr.2.1,
        by dsimp only [st']; rw [List.getD_eq_getElem _ _ (by simp [hdpLen]; exact hv_lt), List.getElem_set_ne (Ne.symm hne_vu),
            ← List.getD_eq_getElem _ _ (by wr_omega), ite_eq_right_iff.mpr (fun h => absurd h hne_vu)]; exact hr.2.2.1,
        fun hne_r => by
          dsimp only [st']; rw [ite_eq_right_iff.mpr (fun h => absurd h hne_vu)]
          split_ifs
          · rw [List.getD_eq_getElem _ _ (by simp [hallLen]; exact hv_lt), List.getElem_set_ne (Ne.symm hne_vu),
              ← List.getD_eq_getElem _ _ (by wr_omega)]; exact hr.2.2.2.1 hne_r
          · exact hr.2.2.2.1 hne_r,
        by rw [hst_v]; exact hr.2.2.2.2.1, fun i hi => ?_⟩
      have hc_mem : (childrenFun out.par out.r.1 k (postOrd.getD j 0)).getD i 0 ∈
          childrenFun out.par out.r.1 k (postOrd.getD j 0) := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      have hc_ne_u : (childrenFun out.par out.r.1 k (postOrd.getD j 0)).getD i 0 ≠ u := by
        intro hEq
        obtain ⟨hc_lt, hc_ne, hpar_c⟩ := mem_childrenFun_iff.mp hc_mem
        have hadj := (out.hpar.2 ⟨_, hc_lt⟩ (fun h => hc_ne (congrArg Fin.val h))).2
        have hpu : (⟨out.par.getD _ 0, (out.hpar.2 ⟨_, hc_lt⟩ (fun h => hc_ne (congrArg Fin.val h))).1⟩ : Fin k) =
            ⟨postOrd.getD j 0, hv_lt⟩ := Fin.ext hpar_c
        rw [hpu] at hadj
        have hd_gt : out.dist.getD u 0 > out.dist.getD (postOrd.getD j 0) 0 := by
          rw [← hEq, out.hdist ⟨_, hc_lt⟩, out.hdist ⟨postOrd.getD j 0, hv_lt⟩, ← hadj.2]; wr_omega
        have hbef := postorderList_child_before_parent (Fin.pos out.r)
          (fun t' ht' => by rw [out.hdist ⟨t', ht'⟩]; exact tree_dist_lt_k out.hD_G.2.2.1 out.r ⟨t', ht'⟩)
          hu_lt hv_lt (by wr_omega)
        have hpo_len' : (postorderList out.D.k out.dist).length = out.D.k := hpo_len
        have hu_i : (postorderList out.D.k out.dist).idxOf u = idx := by
          dsimp only [u, postOrd]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.Nodup.idxOf_getElem hpo_nd idx (by wr_omega)
        have hv_i : (postorderList out.D.k out.dist).idxOf (postOrd.getD j 0) = j := by
          dsimp only [postOrd]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.Nodup.idxOf_getElem hpo_nd j (by wr_omega)
        wr_omega
      have hst_c : st'.recs ((childrenFun out.par out.r.1 out.D.k (postOrd.getD j 0)).getD i 0) =
          st.recs ((childrenFun out.par out.r.1 out.D.k (postOrd.getD j 0)).getD i 0) := by
        dsimp only [st']; rw [ite_eq_right_iff.mpr (fun h => absurd h hc_ne_u)]
      change (st'.recs (postOrd.getD j 0)).chGraphs.getD i ⟨0, []⟩ =
          (st'.recs ((childrenFun out.par out.r.1 out.D.k (postOrd.getD j 0)).getD i 0)).H ∧
        (st'.recs (postOrd.getD j 0)).chGPtrs.getD i 0 =
          (st'.recs ((childrenFun out.par out.r.1 out.D.k (postOrd.getD j 0)).getD i 0)).hPtr
      rw [hst_v, hst_c]
      exact hr.2.2.2.2.2 i hi
  · dsimp only [st']; rw [Nat.add_sub_cancel, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; exact ⟨rfl, rfl, rfl⟩

private lemma rocPostActiveBag_tag1_blk {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {m mode h d baseCur maxCur idx hp1 hp2 hpEnd tblPtr hPtr : ℕ}
    (out : RocPrepTreeOut G X m)
    {st : RocPostLoopState} {tbl : List ℕ} {H : Graph}
    (hfl0 : st.flag = 0)
    (hinv : RocPostLoopInv eBound C_tg T_bag out mode h d baseCur maxCur idx st)
    (hhp1_def : hp1 =
      st.curHp + (sepFun X out.r.1 out.high (bagFun out.D) ((postorderList out.D.k out.dist).getD idx 0)).length + 13 +
        (childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).length + 1 +
        start (fun i => sepFun X out.r.1 out.high (bagFun out.D)
          ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).getD i 0))
          (childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).length +
        (childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).length +
        (childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).length + 2 +
        (sepFun X out.r.1 out.high (bagFun out.D) ((postorderList out.D.k out.dist).getD idx 0)).length +
        (rocAssembledGraph G (bagFun out.D ((postorderList out.D.k out.dist).getD idx 0))
          (ownedEdgeIdsFun G out.dist out.high ((postorderList out.D.k out.dist).getD idx 0))
          ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map (sepFun X out.r.1 out.high (bagFun out.D)))
          ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map fun c => (st.recs c).H)).encode.length)
    (htbl_lo : hp1 + 3 ≤ tblPtr) (htbl_hi : tblPtr + tbl.length ≤ hp2)
    (hhpEnd_eq : hpEnd = hp2) :
    let postOrd := postorderList out.D.k out.dist
    let u := postOrd.getD idx 0
    let B := bagFun out.D u
    let OE := ownedEdgeIdsFun G out.dist out.high u
    let sf := sepFun X out.r.1 out.high (bagFun out.D)
    let S := sf u
    let C := childrenFun out.par out.r.1 out.D.k u
    let chSeps := C.map sf
    let chGraphs := C.map fun c => (st.recs c).H
    let chGPtrs := C.map fun c => st.allHPtrs.getD c 0
    let J := rocAssembledGraph G B OE chSeps chGraphs
    let totSc := start (fun i => sf (C.getD i 0)) C.length
    let descPtr := st.curHp + S.length
    let scOffPtr := descPtr + 13
    let scValPtr := scOffPtr + C.length + 1
    let basePtr := scValPtr + totSc
    let chGPtrArr := basePtr + C.length
    let st2 := chGPtrArr + C.length
    let sRenPtr := st2 + 2
    let jPtr := sRenPtr + S.length
    let st' : RocPostLoopState :=
      ⟨hpEnd, 1, st.lastTblPtr, st.lastTblLen, st.allHPtrs, st.descPtrs.set u descPtr, st.recs⟩
    rocPostLoopWork out baseCur idx st *
    (Assn.list st.curHp S *
      Assn.list descPtr [B.length, out.bvPtr + start (bagFun out.D) u,
        OE.length, out.oeVal + start (ownedEdgeIdsFun G out.dist out.high) u, S.length, st.curHp,
        C.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, 0] *
      paOpaque (Assn.adj scOffPtr scValPtr C.length (fun i => (chSeps.getD i []).map B.idxOf) *
        Assn.list basePtr (rocChBases B.length chSeps chGraphs) *
        Assn.list chGPtrArr chGPtrs * Assn.block st2 2) *
      Assn.list sRenPtr (S.map fun v => B.idxOf v) * Assn.list jPtr J.encode *
      Assn.block hp1 (tblPtr - hp1) * Assn.list tblPtr tbl *
      Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length))) *
    (if 1 = 0 ∧ u ≠ out.r.1 then
      Assn.block hp2 (hPtr - hp2) * Assn.list hPtr H.encode *
      Assn.block (hPtr + H.encode.length) (hpEnd - (hPtr + H.encode.length))
     else (1 : Assn)) ≤
    rocPostLoopWork out baseCur (idx + 1) st' := by
  intro postOrd u B OE sf S C chSeps chGraphs chGPtrs J totSc descPtr scOffPtr scValPtr
    basePtr chGPtrArr st2 sRenPtr jPtr st'
  have hbase_cur : baseCur ≤ st.curHp := hinv.2.2.1
  have hwork_prev : rocPostLoopWork out baseCur idx st ≤ Assn.block baseCur (st.curHp - baseCur) :=
    rocPostLoopWork_active_to_block out hinv hfl0
  have hcur_blk :
      Assn.list st.curHp S *
      Assn.list descPtr [B.length, out.bvPtr + start (bagFun out.D) u,
        OE.length, out.oeVal + start (ownedEdgeIdsFun G out.dist out.high) u, S.length, st.curHp,
        C.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, 0] *
      paOpaque (Assn.adj scOffPtr scValPtr C.length (fun i => (chSeps.getD i []).map B.idxOf) *
        Assn.list basePtr (rocChBases B.length chSeps chGraphs) *
        Assn.list chGPtrArr chGPtrs * Assn.block st2 2) *
      Assn.list sRenPtr (S.map fun v => B.idxOf v) * Assn.list jPtr J.encode *
      Assn.block hp1 (tblPtr - hp1) * Assn.list tblPtr tbl *
      Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) ≤
      Assn.block st.curHp (hp2 - st.curHp) := by
    rw [← paOpaque_eq]
    have hscStart : start (fun i => (chSeps.getD i []).map B.idxOf) C.length = totSc := by
      suffices ∀ n ≤ C.length, start (fun i => (chSeps.getD i []).map B.idxOf) n = start (fun i => sf (C.getD i 0)) n from
        this C.length le_rfl
      intro n hn; induction n with
      | zero => rfl
      | succ n ih =>
        rw [start_succ, start_succ, ih (by wr_omega), List.length_map]
        dsimp only [chSeps]; rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, List.getD_eq_getElem _ _ (by wr_omega)]
    have hsc_b : Assn.list st.curHp S ≤ Assn.block st.curHp (descPtr - st.curHp) := list_le_block_sub_pa rfl
    have hdesc_b : Assn.list descPtr [B.length, out.bvPtr + start (bagFun out.D) u,
        OE.length, out.oeVal + start (ownedEdgeIdsFun G out.dist out.high) u, S.length, st.curHp,
        C.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, 0] ≤
        Assn.block descPtr (scOffPtr - descPtr) := list_le_block_sub_pa (by simp [scOffPtr])
    have hadj_b : Assn.adj scOffPtr scValPtr C.length (fun i => (chSeps.getD i []).map B.idxOf) ≤ Assn.block scOffPtr (basePtr - scOffPtr) := by
      rw [← adj_eq]
      have ha1 := Assn.list_le_block (a := scOffPtr) (length_offsets C.length (fun i => (chSeps.getD i []).map B.idxOf))
      have ha2 := Assn.list_le_block (a := scValPtr) (length_targets C.length (fun i => (chSeps.getD i []).map B.idxOf))
      rw [hscStart] at ha2
      calc _ ≤ Assn.block scOffPtr (C.length + 1) * Assn.block scValPtr totSc := Assn.mul_le_mul_of_le ha1 ha2
        _ = Assn.block scOffPtr (basePtr - scOffPtr) := by
              rw [show scValPtr = scOffPtr + (C.length + 1) by dsimp only [scValPtr]; wr_omega, ← Assn.block_add]
              congr 1; dsimp only [basePtr, scValPtr]; wr_omega
    have hbase_b : Assn.list basePtr (rocChBases B.length chSeps chGraphs) ≤ Assn.block basePtr (chGPtrArr - basePtr) :=
      list_le_block_sub_pa (by simp [rocChBases, chGraphs, chGPtrArr])
    have hcgp_b : Assn.list chGPtrArr chGPtrs ≤ Assn.block chGPtrArr (st2 - chGPtrArr) :=
      list_le_block_sub_pa (by simp [chGPtrs, st2])
    have hst2_b : Assn.block st2 2 = Assn.block st2 (sRenPtr - st2) := by congr 1; dsimp only [sRenPtr]; wr_omega
    have hsren_b : Assn.list sRenPtr (S.map fun v => B.idxOf v) ≤ Assn.block sRenPtr (jPtr - sRenPtr) :=
      list_le_block_sub_pa (by simp [jPtr])
    have hj_b : Assn.list jPtr J.encode ≤ Assn.block jPtr (hp1 - jPtr) :=
      list_le_block_sub_pa (by dsimp only [jPtr, sRenPtr, st2, chGPtrArr, basePtr, scValPtr, scOffPtr, descPtr, totSc, J, chSeps, chGraphs, S, B, OE, sf, C, u, postOrd] at hhp1_def ⊢; wr_omega)
    have htbl_b : Assn.list tblPtr tbl ≤ Assn.block tblPtr ((tblPtr + tbl.length) - tblPtr) := list_le_block_sub_pa rfl
    have hle0 : st.curHp ≤ descPtr := by wr_omega
    have hle1 : descPtr ≤ scOffPtr := by wr_omega
    have hle2 : scOffPtr ≤ basePtr := by wr_omega
    have hle3 : basePtr ≤ chGPtrArr := by wr_omega
    have hle4 : chGPtrArr ≤ st2 := by wr_omega
    have hle5 : st2 ≤ sRenPtr := by wr_omega
    have hle6 : sRenPtr ≤ jPtr := by wr_omega
    have hle7 : jPtr ≤ hp1 := by
      dsimp only [jPtr, sRenPtr, st2, chGPtrArr, basePtr, scValPtr, scOffPtr, descPtr, totSc, J, chSeps, chGraphs, S, B, OE, sf, C, u, postOrd] at hhp1_def ⊢; wr_omega
    have hre : ∀ A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 : Assn,
        A1 * A2 * (A3 * A4 * A5 * A6) * A7 * A8 * A9 * A10 * A11 =
        A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11 := by intros; ac_rfl
    rw [hre]
    calc _ ≤ Assn.block st.curHp (descPtr - st.curHp) *
          Assn.block descPtr (scOffPtr - descPtr) *
          Assn.block scOffPtr (basePtr - scOffPtr) *
          Assn.block basePtr (chGPtrArr - basePtr) *
          Assn.block chGPtrArr (st2 - chGPtrArr) *
          Assn.block st2 (sRenPtr - st2) *
          Assn.block sRenPtr (jPtr - sRenPtr) *
          Assn.block jPtr (hp1 - jPtr) *
          Assn.block hp1 (tblPtr - hp1) *
          Assn.block tblPtr ((tblPtr + tbl.length) - tblPtr) *
          Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) := by rw [hst2_b]; gcongr
      _ = Assn.block st.curHp (hp2 - st.curHp) := by
          rw [block_merge_pa hle0 hle1,
              block_merge_pa (by wr_omega) hle2,
              block_merge_pa (by wr_omega) hle3,
              block_merge_pa (by wr_omega) hle4,
              block_merge_pa (by wr_omega) hle5,
              block_merge_pa (by wr_omega) hle6,
              block_merge_pa (by wr_omega) hle7,
              block_merge_pa (by wr_omega) (by wr_omega),
              block_merge_pa (by wr_omega) (by wr_omega),
              block_merge_pa (by wr_omega) htbl_hi]
  simp only [one_ne_zero, false_and, ↓reduceIte, mul_one]
  rw [rocPostLoopWork_eq_clique out baseCur (idx + 1) st' (by simp [st'])]
  dsimp only [st']; rw [hhpEnd_eq]
  calc _ ≤ Assn.block baseCur (st.curHp - baseCur) * Assn.block st.curHp (hp2 - st.curHp) :=
        Assn.mul_le_mul_of_le hwork_prev hcur_blk
    _ = Assn.block baseCur (hp2 - baseCur) := block_merge_pa hbase_cur (by wr_omega)

private lemma rocBody_un_re (A1 A2 A3 A4 A5 A6 A7 A8 : Assn) :
    A1 * A2 * A3 * A4 * A5 * A6 * A7 * A8 = A1 * A7 * A8 * A5 * (A2 * A3 * A4 * A6) := by ac_rfl

private lemma rocPostActiveBag_chGW {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {w : ℕ}
    {G : Graph} {X : List ℕ} {m mode h d baseCur maxCur idx : ℕ}
    (out : RocPrepTreeOut G X m) {st : RocPostLoopState}
    (hidx : idx < out.D.k) (hfl0 : st.flag = 0)
    (hinv : RocPostLoopInv eBound C_tg T_bag out mode h d baseCur maxCur idx st)
    (hcurW : st.curHp < 2 ^ w)
    (hC_info : ∀ c ∈ childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0),
      c ∈ (postorderList out.D.k out.dist).take idx ∧ c ≠ out.r.1 ∧ c < out.D.k)
    (hchGPtrs_eq : ∀ i < (childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).length,
      ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).map fun c => st.allHPtrs.getD c 0).getD i 0 =
        (st.recs ((childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)).getD i 0)).hPtr) :
    let C := childrenFun out.par out.r.1 out.D.k ((postorderList out.D.k out.dist).getD idx 0)
    let chGraphs := C.map fun c => (st.recs c).H
    let chGPtrs := C.map fun c => st.allHPtrs.getD c 0
    ∀ i < C.length, chGPtrs.getD i 0 + (chGraphs.getD i ⟨0, []⟩).encode.length < 2 ^ w := by
  intro C chGraphs chGPtrs i hi
  wr_set postOrd := postorderList out.D.k out.dist
  have hpo_len : postOrd.length = out.D.k := postorderList_length (Fin.pos out.r) out.dist
  obtain ⟨_, _, _, _, _, _, hact, _⟩ := hinv
  have hrecs := (hact hfl0).1
  have hcm : C[i]'hi ∈ C := List.getElem_mem hi
  obtain ⟨hc_take, hc_ne, _⟩ := hC_info _ hcm
  obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem hc_take
  have hj_lt : j < idx := by simp [hpo_len] at hj_len; wr_omega
  have hcj : postOrd.getD j 0 = C[i]'hi := by
    rw [List.getD_eq_getElem _ _ (by wr_omega), ← List.getElem_take (h := hj_len)]
    exact hj_eq
  have hr := hrecs j hj_lt
  rw [hcj] at hr
  have hne_c := hr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 hc_ne
  have hH_eq : chGraphs.getD i ⟨0, []⟩ = (st.recs (C[i]'hi)).H := by
    dsimp only [chGraphs]; rw [List.getD_eq_getElem _ _ (by simp; exact hi), List.getElem_map]
  have hgp_eq : chGPtrs.getD i 0 = (st.recs (C[i]'hi)).hPtr := by
    have h := hchGPtrs_eq i hi
    rw [List.getD_eq_getElem _ _ hi] at h
    exact h
  have hhpEnd_le : (st.recs (C[i]'hi)).hpEnd ≤ st.curHp := by
    have hpos_idx : 0 < idx := by wr_omega
    have hlast := ((hact hfl0).2.2 hpos_idx).1
    rw [hlast]
    have hmono_j : ∀ a b, a ≤ b → b < idx →
        (st.recs (postOrd.getD a 0)).hpEnd ≤ (st.recs (postOrd.getD b 0)).hpEnd := by
      intro a b hab hb
      induction hab with
      | refl => exact le_rfl
      | @step n hle ih =>
        have hn_rec := hrecs (n + 1) hb
        have hprev : (st.recs (postOrd.getD (n + 1) 0)).bagStart = (st.recs (postOrd.getD n 0)).hpEnd := by
          simpa using hn_rec.1
        exact le_trans (ih (by wr_omega)) (hprev ▸ hn_rec.2.1)
    have h1 := hmono_j j (idx - 1) (by wr_omega) (by wr_omega)
    rwa [hcj] at h1
  rw [hgp_eq, hH_eq]; wr_omega

/-- Bundled post-frame assertion for `rocPostPrepAB` (keeps `SE.ret` atom count tiny). -/
private def rocPostPrepABFrame (eBound : ℕ × ℕ → ℕ) (inp : RocPostStepInput)
    (tag tblPtr tblLen : ℕ) : Assn :=
  let k := inp.out.D.k
  let baseCur := inp.hpLoop + inp.G.n + k + k + 3
  let u := (postorderList k inp.out.dist).getD inp.idx 0
  let S := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D) u
  let descPtr := inp.st.curHp + S.length
  Assn.list inp.gPtr inp.G.encode *
  rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
  rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
  Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
  Assn.list (inp.hpLoop + inp.G.n) inp.st.allHPtrs *
  Assn.list (inp.hpLoop + inp.G.n + k) (inp.st.descPtrs.set u descPtr) *
  Assn.list (inp.hpLoop + inp.G.n + k + k)
    (if tag = 0 then [0, tblPtr, tblLen] else [1, inp.st.lastTblPtr, inp.st.lastTblLen]) *
  rocPostLoopWork inp.out baseCur inp.idx inp.st

/-- Bundled bag-output assertion for `rocPostPrepAB` (keeps `SE.ret` atom count tiny). -/
private def rocPostPrepABOut (eBound C_tg : ℕ × ℕ → ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) (inp : RocPostStepInput)
    (tag tblPtr hp2 : ℕ) (tbl : List ℕ) : Assn :=
  let k := inp.out.D.k
  let u := (postorderList k inp.out.dist).getD inp.idx 0
  let B := bagFun inp.out.D u
  let oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
  let OE := oef u
  let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
  let S := sf u
  let C := childrenFun inp.out.par inp.out.r.1 k u
  let chSeps := C.map sf
  let chGraphs := C.map fun c => (inp.st.recs c).H
  let chGPtrs := C.map fun c => inp.st.allHPtrs.getD c 0
  let J := rocAssembledGraph inp.G B OE chSeps chGraphs
  let totSc := start (fun i => sf (C.getD i 0)) C.length
  let d' := rowsOrCliqueD' inp.d inp.h
  let m := rowsOrCliqueM inp.h inp.X.length
  let eMax := rocEMaxOf eBound m d'
  let descPtr := inp.st.curHp + S.length
  let scOffPtr := descPtr + 13
  let scValPtr := scOffPtr + C.length + 1
  let basePtr := scValPtr + totSc
  let chGPtrArr := basePtr + C.length
  let st2 := chGPtrArr + C.length
  let sRenPtr := st2 + 2
  let jPtr := sRenPtr + S.length
  let hp1_v := jPtr + J.encode.length
  let tailSp := rocBagAssembleStageTailSpace C.length totSc S.length J.encode.length
  let bagBud := T_bag (inp.h, m, eMax, S.length, d') J.size
  let stepBud := rocBagBudAt eBound C_tg T_bag inp.out inp.h inp.d u
  let remNext := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d (inp.idx + 1)
  Assn.list inp.st.curHp S *
  Assn.list descPtr [B.length, inp.out.bvPtr + start (bagFun inp.out.D) u,
    OE.length, inp.out.oeVal + start oef u, S.length, inp.st.curHp,
    C.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, if tag = 0 then tblPtr else 0] *
  paOpaque (Assn.adj scOffPtr scValPtr C.length (fun i => (chSeps.getD i []).map B.idxOf) *
    Assn.list basePtr (rocChBases B.length chSeps chGraphs) *
    Assn.list chGPtrArr chGPtrs * Assn.block st2 2) *
  Assn.list sRenPtr (S.map fun v => B.idxOf v) *
  Assn.list jPtr J.encode *
  Assn.block hp1_v (tblPtr - hp1_v) *
  Assn.list tblPtr tbl *
  Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) *
  Assn.free hp2 (stepBud - (S.length + 6 + tailSp + bagBud) + remNext + inp.tailR)

/-- Bundled pure precondition of `rocPostPrepABSpec`. -/
private def RocPostPrepABPre (w : ℕ) (eBound C_tg : ℕ × ℕ → ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) (inp : RocPostStepInput) : Prop :=
  let k := inp.out.D.k
  let baseCur := inp.hpLoop + inp.G.n + k + k + 3
  let d' := rowsOrCliqueD' inp.d inp.h
  let m := rowsOrCliqueM inp.h inp.X.length
  let eMax := rocEMaxOf eBound m d'
  let t := rowsOrCliqueT inp.h
  let pVal := t * t * max m (eMax + 1)
  (inp.mode = 0 ∨ inp.mode = 1) ∧ 2 ≤ inp.h ∧
  inp.G.IsValid ∧ inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
  inp.idx < k ∧ inp.st.flag = 0 ∧
  RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur inp.maxCur inp.idx inp.st ∧
  inp.hdrPtr + 16 ≤ inp.out.boPtr ∧ inp.out.oeVal + inp.G.m ≤ inp.hpTree ∧
  inp.cfgPtr + 10 < 2 ^ w ∧
  inp.gPtr + inp.G.encode.length < 2 ^ w ∧
  inp.hpTree < 2 ^ w ∧
  inp.mode < 2 ^ w ∧ inp.h < 2 ^ w ∧ pVal < 2 ^ w ∧ d' < 2 ^ w ∧
  inp.maxCur + inp.tailR < 2 ^ w ∧ 13 < 2 ^ w

/-- Specification of `rocPostPrepAB` (`initDescP` + child-slice lookup + `runABP`), re-folding
`rocPrepTreeAssn` and `rocPostLoopWork inp.out baseCur inp.idx inp.st` before returning `hp2`. -/
private def rocPostPrepABSpec (w : ℕ) (eBound C_tg : ℕ × ℕ → ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RocPostStepInput where
  pre := fun inp args =>
    let k := inp.out.D.k
    let baseCur := inp.hpLoop + inp.G.n + k + k + 3
    let u := (postorderList k inp.out.dist).getD inp.idx 0
    let B := bagFun inp.out.D u
    let OE := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high u
    let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
    let S := sf u
    let C := childrenFun inp.out.par inp.out.r.1 k u
    let chSeps := C.map sf
    let chGraphs := C.map fun c => (inp.st.recs c).H
    let J := rocAssembledGraph inp.G B OE chSeps chGraphs
    let totSc := start (fun i => sf (C.getD i 0)) C.length
    let d' := rowsOrCliqueD' inp.d inp.h
    let m := rowsOrCliqueM inp.h inp.X.length
    let eMax := rocEMaxOf eBound m d'
    let remBud := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d inp.idx
    let prepCred := rocPostInitDescCost S.length +
      rocPostRunABBud T_bag inp.h m eMax d' B.length OE.length S.length C.length totSc
        (rocChEdgeSum chGraphs C.length) J.encode.length J.size + 90
    ⌜args = [inp.cfgPtr, inp.hdrPtr, inp.gPtr, u, inp.st.curHp,
        inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k] ∧
      RocPostPrepABPre w eBound C_tg T_bag inp⌝ *
    Assn.list inp.gPtr inp.G.encode *
    rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
    rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
    rocPostStateArrays inp.G.n inp.hpLoop k inp.st *
    rocPostLoopWork inp.out baseCur inp.idx inp.st *
    Assn.free inp.st.curHp (remBud + inp.tailR) *
    $ (prepCred : ℤ)
  post := fun inp args hp2 =>
    let k := inp.out.D.k
    let u := (postorderList k inp.out.dist).getD inp.idx 0
    let B := bagFun inp.out.D u
    let oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
    let OE := oef u
    let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
    let S := sf u
    let C := childrenFun inp.out.par inp.out.r.1 k u
    let chSeps := C.map sf
    let chGraphs := C.map fun c => (inp.st.recs c).H
    let J := rocAssembledGraph inp.G B OE chSeps chGraphs
    let totSc := start (fun i => sf (C.getD i 0)) C.length
    let d' := rowsOrCliqueD' inp.d inp.h
    let m := rowsOrCliqueM inp.h inp.X.length
    let eMax := rocEMaxOf eBound m d'
    let descPtr := inp.st.curHp + S.length
    let scOffPtr := descPtr + 13
    let scValPtr := scOffPtr + C.length + 1
    let basePtr := scValPtr + totSc
    let chGPtrArr := basePtr + C.length
    let st2 := chGPtrArr + C.length
    let sRenPtr := st2 + 2
    let jPtr := sRenPtr + S.length
    let hp1_v := jPtr + J.encode.length
    let bagBud := T_bag (inp.h, m, eMax, S.length, d') J.size
    ⨆ (tag : ℕ) (tblPtr : ℕ) (tbl : List ℕ),
      ⌜args = [inp.cfgPtr, inp.hdrPtr, inp.gPtr, u, inp.st.curHp,
          inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k] ∧
        (tag = 0 ∨ tag = 1) ∧
        hp1_v + 3 ≤ tblPtr ∧ tblPtr + tbl.length ≤ hp2 ∧ hp2 ≤ hp1_v + bagBud ∧
        IsRocBagOutput inp.mode inp.h J (S.map fun v => B.idxOf v) d' tag tbl⌝ *
      rocPostPrepABFrame eBound inp tag tblPtr tbl.length *
      rocPostPrepABOut eBound C_tg T_bag inp tag tblPtr hp2 tbl

private lemma rocPost_oe_start {G : Graph} {X : List ℕ} {m : ℕ} (hG : G.IsValid)
    (out : RocPrepTreeOut G X m) :
    start (ownedEdgeIdsFun G out.dist out.high) out.D.k = G.m := by
  have hlt : ∀ e ∈ ownedEdgePairs G out.dist out.high, e.1 < out.D.k := by
    intro e he; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hj_lt : j < G.m := List.mem_range.mp hj
    have hge := hG _ (List.getElem_mem hj_lt)
    dsimp only; rw [List.getD_eq_getElem _ _ hj_lt]; dsimp only [rocEdgeOwner]; split_ifs
    · rw [out.hhigh _ hge.2]; exact (highestBag out.hD_G out.r _ hge.2).2
    · rw [out.hhigh _ hge.1]; exact (highestBag out.hD_G out.r _ hge.1).2
  rw [ownedEdgeIdsFun, start_adjOf_eq hlt, length_ownedEdgePairs]

private lemma rocPost_ch_start {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) :
    start (childrenFun out.par out.r.1 out.D.k) out.D.k = out.D.k - 1 := by
  have hlt : ∀ e ∈ childrenPairs out.par out.r.1 out.D.k, e.1 < out.D.k := by
    intro e he; obtain ⟨t', ht', rfl⟩ := List.mem_map.mp he
    have ht_lt : t' < out.D.k := List.mem_range.mp (List.mem_filter.mp ht').1
    have hne : t' ≠ out.r.1 := of_decide_eq_true (List.mem_filter.mp ht').2
    exact (out.hpar.2 ⟨t', ht_lt⟩ (fun hEq => hne (congrArg Fin.val hEq))).1
  rw [childrenFun, start_adjOf_eq hlt, length_childrenPairs out.r.2]

private structure RocPostInitDescTreeInput where
  G : Graph
  X : List ℕ
  m : ℕ
  out : RocPrepTreeOut G X m
  descPtrs : List ℕ
  hdrPtr : ℕ
  hpTree : ℕ
  xPtr : ℕ
  u : ℕ
  bagStart : ℕ
  descPtrArr : ℕ

private def rocPostInitDescTreeSpec (w : ℕ) : Spec RocPostInitDescTreeInput where
  pre := fun inp args =>
    let k := inp.out.D.k
    let oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
    let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
    let S := sf inp.u
    ⌜args = [inp.hdrPtr, inp.u, inp.bagStart, inp.descPtrArr] ∧
      inp.u < k ∧ inp.descPtrs.length = k ∧
      inp.hdrPtr + 16 < 2 ^ w ∧
      inp.out.boPtr + (k + 1) < 2 ^ w ∧ inp.out.bvPtr + totalBagSize inp.out.D < 2 ^ w ∧
      inp.out.oeOff + (k + 1) < 2 ^ w ∧ inp.out.oeVal + start oef k < 2 ^ w ∧
      inp.out.sepOff + (k + 1) < 2 ^ w ∧ inp.out.sepVal + start sf k < 2 ^ w ∧
      inp.descPtrArr + k < 2 ^ w ∧ inp.bagStart + S.length + 6 < 2 ^ w ∧ 12 < 2 ^ w⌝ *
    rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
    Assn.list inp.descPtrArr inp.descPtrs *
    Assn.free inp.bagStart (S.length + 6) *
    $ (rocPostInitDescCost S.length : ℤ)
  post := fun inp args v =>
    let B := bagFun inp.out.D inp.u
    let oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
    let OE := oef inp.u
    let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
    let S := sf inp.u
    let descPtr := inp.bagStart + S.length
    ⌜args = [inp.hdrPtr, inp.u, inp.bagStart, inp.descPtrArr] ∧ v = descPtr⌝ *
    rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
    Assn.list inp.descPtrArr (inp.descPtrs.set inp.u descPtr) *
    Assn.list inp.bagStart S *
    Assn.list descPtr [B.length, inp.out.bvPtr + start (bagFun inp.out.D) inp.u,
      OE.length, inp.out.oeVal + start oef inp.u, S.length, inp.bagStart]

private lemma rocInitTree_pre_re (P0 A1 A2 A3 A4 A5 R B C D : Assn) :
    P0 * (A1 * A2 * A3 * A4 * A5 * R) * B * C * D =
    P0 * A1 * A2 * A3 * A4 * A5 * B * C * D * R := by ac_rfl

private lemma rocInitTree_post_re (P0 A1 A2 A3 A4 A5 R B C D : Assn) :
    P0 * A1 * A2 * A3 * A4 * A5 * B * C * D * R =
    P0 * (A1 * A2 * A3 * A4 * A5 * R) * B * C * D := by ac_rfl

private theorem rocPostInitDesc_meets_tree {w : ℕ} {p : Program} {f : ℕ}
    (hinit : Meets w p f (rocPostInitDescSpec w)) :
    Meets w p f (rocPostInitDescTreeSpec w) := by
  obtain ⟨body, hproc, ht⟩ := hinit
  refine ⟨body, hproc, fun inp args => ?_⟩
  let inp0 : RocPostInitDescInput :=
    ⟨inp.G, inp.X, inp.m, inp.out, inp.descPtrs, inp.hdrPtr, inp.u, inp.bagStart, inp.descPtrArr⟩
  let k := inp.out.D.k
  let bf := bagFun inp.out.D
  let oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
  let sf := sepFun inp.X inp.out.r.1 inp.out.high bf
  let R : Assn :=
    Assn.list (inp.hdrPtr + 12) (rocPrepHdr2 inp.G inp.xPtr inp.X) *
    Assn.list inp.out.bvPtr (targets k bf) *
    Assn.list inp.out.oeVal (targets k oef) *
    Assn.adj inp.out.chOff inp.out.chVal k (childrenFun inp.out.par inp.out.r.1 k) *
    Assn.list inp.out.postPtr (postorderList k inp.out.dist) *
    rocPrepTreeBlocks inp.hdrPtr inp.hpTree inp.out
  have htree : rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out =
      Assn.list inp.hdrPtr (rocPrepHdr0 inp.out) *
      Assn.list (inp.hdrPtr + 5) (rocPrepHdr1 inp.out) *
      Assn.list inp.out.boPtr (offsets k bf) *
      Assn.list inp.out.oeOff (offsets k oef) *
      Assn.adj inp.out.sepOff inp.out.sepVal k sf * R := by
    unfold rocPrepTreeAssn
    dsimp only [R, k, bf, oef, sf]
    unfold Assn.adj
    ac_rfl
  refine ((ht inp0 args).frame R).conseq (fun ρ => ?_) (fun o _ => ?_)
  · dsimp only [rocPostInitDescTreeSpec, rocPostInitDescSpec, inp0]
    rw [htree]
    exact (le_of_eq (by rw [congrArg (⌜ρ = argRegs args⌝ * ·) (rocInitTree_pre_re _ _ _ _ _ _ _ _ _ _), ← mul_assoc])).trans (Assn.le_mul_gc _)
  · dsimp only [rocPostInitDescTreeSpec, rocPostInitDescSpec, inp0]
    rw [htree]
    exact (le_of_eq (rocInitTree_post_re _ _ _ _ _ _ _ _ _ _)).trans (Assn.le_mul_gc _)

private structure RocPostChildRunABInput where
  ab : RocPostRunABInput
  hdrPtr : ℕ
  u : ℕ
  oeOff : ℕ
  oeVal : ℕ
  chOff : ℕ
  chVal : ℕ
  postPtr : ℕ
  chFun : ℕ → List ℕ

private def rocPostRunABPostBody (ab : RocPostRunABInput) (tag tblPtr hp2 : ℕ) (tbl : List ℕ) : Assn :=
  let chSeps := ab.C.map ab.seps
  let chGPtrs := ab.C.map fun c => ab.allHPtrs.getD c 0
  let J := rocAssembledGraph ab.G ab.B ab.ownedE chSeps ab.chGraphs
  let totSc := start (fun i => ab.seps (ab.C.getD i 0)) ab.C.length
  let t := rowsOrCliqueT ab.h
  let pVal := t * t * max ab.m (ab.eMax + 1)
  let qVal := apexGridOrder ab.h pVal
  let scOffPtr := ab.descPtr + 13
  let scValPtr := scOffPtr + ab.C.length + 1
  let basePtr := scValPtr + totSc
  let chGPtrArr := basePtr + ab.C.length
  let st2 := chGPtrArr + ab.C.length
  let sRenPtr := st2 + 2
  let jPtr := sRenPtr + ab.S.length
  let hp1 := jPtr + J.encode.length
  Assn.list ab.cfgPtr [ab.mode, ab.h, ab.a, ab.d, ab.d'] *
  Assn.list (ab.cfgPtr + 5) [ab.m, t, ab.eMax, pVal, qVal] *
  Assn.list ab.gPtr ab.G.encode *
  Assn.list ab.bPtr ab.B *
  Assn.list ab.oePtr ab.ownedE *
  Assn.list ab.sPtr ab.S *
  Assn.list ab.cPtr ab.C *
  Assn.adj ab.soPtr ab.svPtr ab.k ab.seps *
  Assn.list ab.allHPtrArr ab.allHPtrs *
  Assn.list ab.posBuf (List.replicate ab.G.n 0) *
  Assn.list ab.statePtr (if tag = 0 then [0, tblPtr, tbl.length] else [1, ab.st1, ab.st2]) *
  rocBagStageABody ab.G ab.B ab.ownedE ab.S chSeps ab.chGraphs chGPtrs
    ab.descPtr ab.bPtr ab.oePtr ab.sPtr scOffPtr scValPtr basePtr chGPtrArr jPtr sRenPtr
    (if tag = 0 then tblPtr else 0) *
  Assn.block hp1 (tblPtr - hp1) *
  Assn.list tblPtr tbl *
  Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) *
  Assn.free hp2 ab.r

private def RocPostChildRunABPre (w : ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) (inp : RocPostChildRunABInput) : Prop :=
  let ab := inp.ab
  let chSeps := ab.C.map ab.seps
  let chGPtrs := ab.C.map fun c => ab.allHPtrs.getD c 0
  let J := rocAssembledGraph ab.G ab.B ab.ownedE chSeps ab.chGraphs
  let totSc := start (fun i => ab.seps (ab.C.getD i 0)) ab.C.length
  let totChM := rocChEdgeSum ab.chGraphs ab.C.length
  let t := rowsOrCliqueT ab.h
  let pVal := t * t * max ab.m (ab.eMax + 1)
  let tailSp := rocBagAssembleStageTailSpace ab.C.length totSc ab.S.length J.encode.length
  let bagBud := T_bag (ab.h, ab.m, ab.eMax, ab.S.length, ab.d') J.size
  inp.u < ab.k ∧ inp.chFun inp.u = ab.C ∧
  ab.cPtr = inp.chVal + start inp.chFun inp.u ∧
  inp.hdrPtr + 12 < 2 ^ w ∧
  inp.chOff + (ab.k + 1) < 2 ^ w ∧
  inp.chVal + start inp.chFun ab.k < 2 ^ w ∧
  ab.chGraphs.length = ab.C.length ∧ ab.allHPtrs.length = ab.k ∧
  (∀ c ∈ ab.C, c < ab.k) ∧
  (∀ v ∈ ab.B, v < ab.G.n) ∧
  (∀ v ∈ ab.S, v ∈ ab.B) ∧
  (∀ e ∈ ab.ownedE, e < ab.G.m ∧ (ab.G.edges.getD e (0, 0)).1 ∈ ab.B ∧ (ab.G.edges.getD e (0, 0)).2 ∈ ab.B) ∧
  (∀ sc ∈ chSeps, ∀ v ∈ sc, v ∈ ab.B) ∧
  (∀ i < ab.C.length, (ab.chGraphs.getD i ⟨0, []⟩).IsValid) ∧
  (∀ i < ab.C.length, (chSeps.getD i []).length ≤ (ab.chGraphs.getD i ⟨0, []⟩).n) ∧
  (∀ i < ab.C.length, chGPtrs.getD i 0 + (ab.chGraphs.getD i ⟨0, []⟩).encode.length < 2 ^ w) ∧
  J.IsValid ∧
  RocBagPeelCond ab.h ab.m ab.eMax J (Finset.range ab.B.length)
    (ab.S.map fun v => ab.B.idxOf v).toFinset ∧
  J.n < 2 ^ w ∧ totChM < 2 ^ w ∧
  ab.cfgPtr + 10 < 2 ^ w ∧ ab.gPtr + ab.G.encode.length < 2 ^ w ∧
  ab.bPtr + ab.B.length < 2 ^ w ∧ ab.oePtr + ab.ownedE.length < 2 ^ w ∧
  ab.sPtr + ab.S.length < 2 ^ w ∧
  ab.cPtr + ab.C.length < 2 ^ w ∧
  ab.soPtr + (ab.k + 1) < 2 ^ w ∧ ab.svPtr + start ab.seps ab.k < 2 ^ w ∧
  ab.allHPtrArr + ab.k < 2 ^ w ∧ ab.posBuf + ab.G.n < 2 ^ w ∧ ab.statePtr + 3 < 2 ^ w ∧
  ab.mode < 2 ^ w ∧ ab.h < 2 ^ w ∧ pVal < 2 ^ w ∧ ab.d' < 2 ^ w ∧
  ab.descPtr + 6 + tailSp + bagBud + ab.r < 2 ^ w ∧ 13 < 2 ^ w

private def rocPostChildRunABSpec (w : ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) : Spec RocPostChildRunABInput where
  pre := fun inp args =>
    let ab := inp.ab
    let chSeps := ab.C.map ab.seps
    let J := rocAssembledGraph ab.G ab.B ab.ownedE chSeps ab.chGraphs
    let totSc := start (fun i => ab.seps (ab.C.getD i 0)) ab.C.length
    let t := rowsOrCliqueT ab.h
    let pVal := t * t * max ab.m (ab.eMax + 1)
    let qVal := apexGridOrder ab.h pVal
    let tailSp := rocBagAssembleStageTailSpace ab.C.length totSc ab.S.length J.encode.length
    let bagBud := T_bag (ab.h, ab.m, ab.eMax, ab.S.length, ab.d') J.size
    let bud := rocPostRunABBud T_bag ab.h ab.m ab.eMax ab.d' ab.B.length ab.ownedE.length ab.S.length
      ab.C.length totSc (rocChEdgeSum ab.chGraphs ab.C.length) J.encode.length J.size
    ⌜args = [ab.cfgPtr, inp.hdrPtr, ab.gPtr, inp.u, ab.descPtr, ab.allHPtrArr, ab.posBuf, ab.statePtr] ∧
      RocPostChildRunABPre w T_bag inp⌝ *
    Assn.list (inp.hdrPtr + 5) [inp.oeOff, inp.oeVal, ab.soPtr, ab.svPtr, inp.chOff, inp.chVal, inp.postPtr] *
    Assn.list inp.chOff (offsets ab.k inp.chFun) *
    Assn.list ab.cfgPtr [ab.mode, ab.h, ab.a, ab.d, ab.d'] *
    Assn.list (ab.cfgPtr + 5) [ab.m, t, ab.eMax, pVal, qVal] *
    Assn.list ab.gPtr ab.G.encode *
    Assn.list ab.descPtr [ab.B.length, ab.bPtr, ab.ownedE.length, ab.oePtr, ab.S.length, ab.sPtr] *
    Assn.list ab.bPtr ab.B *
    Assn.list ab.oePtr ab.ownedE *
    Assn.list ab.sPtr ab.S *
    Assn.list ab.cPtr ab.C *
    Assn.adj ab.soPtr ab.svPtr ab.k ab.seps *
    Assn.list ab.allHPtrArr ab.allHPtrs *
    ((List.range ab.C.length).map fun i =>
      Assn.list ((ab.C.map fun c => ab.allHPtrs.getD c 0).getD i 0) (ab.chGraphs.getD i ⟨0, []⟩).encode).prod *
    Assn.list ab.posBuf (List.replicate ab.G.n 0) *
    Assn.list ab.statePtr [0, ab.st1, ab.st2] *
    Assn.free (ab.descPtr + 6) (tailSp + bagBud + ab.r) *
    $ ((bud + 65 : ℕ) : ℤ)
  post := fun inp args hp2 =>
    let ab := inp.ab
    let chSeps := ab.C.map ab.seps
    let J := rocAssembledGraph ab.G ab.B ab.ownedE chSeps ab.chGraphs
    let totSc := start (fun i => ab.seps (ab.C.getD i 0)) ab.C.length
    let scOffPtr := ab.descPtr + 13
    let scValPtr := scOffPtr + ab.C.length + 1
    let basePtr := scValPtr + totSc
    let chGPtrArr := basePtr + ab.C.length
    let st2 := chGPtrArr + ab.C.length
    let sRenPtr := st2 + 2
    let jPtr := sRenPtr + ab.S.length
    let hp1 := jPtr + J.encode.length
    let bagBud := T_bag (ab.h, ab.m, ab.eMax, ab.S.length, ab.d') J.size
    ⨆ (tag : ℕ) (tblPtr : ℕ) (tbl : List ℕ),
      ⌜args = [ab.cfgPtr, inp.hdrPtr, ab.gPtr, inp.u, ab.descPtr, ab.allHPtrArr, ab.posBuf, ab.statePtr] ∧
        (tag = 0 ∨ tag = 1) ∧
        hp1 + 3 ≤ tblPtr ∧ tblPtr + tbl.length ≤ hp2 ∧ hp2 ≤ hp1 + bagBud ∧
        IsRocBagOutput ab.mode ab.h J (ab.S.map fun v => ab.B.idxOf v) ab.d' tag tbl⌝ *
      Assn.list (inp.hdrPtr + 5) [inp.oeOff, inp.oeVal, ab.soPtr, ab.svPtr, inp.chOff, inp.chVal, inp.postPtr] *
      Assn.list inp.chOff (offsets ab.k inp.chFun) *
      rocPostRunABPostBody ab tag tblPtr hp2 tbl

private theorem rocPostChildRunAB_meets {w : ℕ} {p : Program} {f runABP : ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (rocPostChildRunAB runABP))
    (hab : Meets w p runABP (rocPostRunABSpec w T_bag)) :
    Meets w p f (rocPostChildRunABSpec w T_bag) := by
  sep_enter inp with hpre
  rcases hpre with ⟨hu, hCeq, hcPtrEq, hhdrW, hchOffW, hchValW,
    hcgLen, hallLen, hClt, hBlt, hSsub, hOE, hscSub, hchVal, hscLen, hchGW, hJval, hpeel,
    hJnW, htotChMW, hcfgW, hgW, hbvW, hoeW, hsW, hcW, hsoW, hsvW, hallW, hposW, hstW,
    hmodeW, hhW, hpValW, hd'W, hdescW, hw13⟩
  let ab := inp.ab
  have hchOffL : (offsets inp.ab.k inp.chFun).length = inp.ab.k + 1 := length_offsets _ _
  have hch_lo_le : start inp.chFun inp.u + ab.C.length ≤ start inp.chFun ab.k := by
    rw [← hCeq, ← start_succ]; exact start_mono_pa inp.chFun hu
  have hrest_op :
      Assn.list ab.cfgPtr [ab.mode, ab.h, ab.a, ab.d, ab.d'] *
      Assn.list (ab.cfgPtr + 5) [ab.m, rowsOrCliqueT ab.h, ab.eMax,
        rowsOrCliqueT ab.h * rowsOrCliqueT ab.h * max ab.m (ab.eMax + 1),
        apexGridOrder ab.h (rowsOrCliqueT ab.h * rowsOrCliqueT ab.h * max ab.m (ab.eMax + 1))] *
      Assn.list ab.gPtr ab.G.encode *
      Assn.list ab.descPtr [ab.B.length, ab.bPtr, ab.ownedE.length, ab.oePtr, ab.S.length, ab.sPtr] *
      Assn.list ab.bPtr ab.B *
      Assn.list ab.oePtr ab.ownedE *
      Assn.list ab.sPtr ab.S *
      Assn.list ab.cPtr ab.C *
      Assn.adj ab.soPtr ab.svPtr ab.k ab.seps *
      Assn.list ab.allHPtrArr ab.allHPtrs *
      ((List.range ab.C.length).map fun i =>
        Assn.list ((ab.C.map fun c => ab.allHPtrs.getD c 0).getD i 0) (ab.chGraphs.getD i ⟨0, []⟩).encode).prod *
      Assn.list ab.posBuf (List.replicate ab.G.n 0) *
      Assn.list ab.statePtr [0, ab.st1, ab.st2] *
      Assn.free (ab.descPtr + 6)
        (rocBagAssembleStageTailSpace ab.C.length (start (fun i => ab.seps (ab.C.getD i 0)) ab.C.length) ab.S.length
            (rocAssembledGraph ab.G ab.B ab.ownedE (ab.C.map ab.seps) ab.chGraphs).encode.length +
          T_bag (ab.h, ab.m, ab.eMax, ab.S.length, ab.d')
            (rocAssembledGraph ab.G ab.B ab.ownedE (ab.C.map ab.seps) ab.chGraphs).size + ab.r) =
      paOpaque (Assn.list ab.cfgPtr [ab.mode, ab.h, ab.a, ab.d, ab.d'] *
        Assn.list (ab.cfgPtr + 5) [ab.m, rowsOrCliqueT ab.h, ab.eMax,
          rowsOrCliqueT ab.h * rowsOrCliqueT ab.h * max ab.m (ab.eMax + 1),
          apexGridOrder ab.h (rowsOrCliqueT ab.h * rowsOrCliqueT ab.h * max ab.m (ab.eMax + 1))] *
        Assn.list ab.gPtr ab.G.encode *
        Assn.list ab.descPtr [ab.B.length, ab.bPtr, ab.ownedE.length, ab.oePtr, ab.S.length, ab.sPtr] *
        Assn.list ab.bPtr ab.B *
        Assn.list ab.oePtr ab.ownedE *
        Assn.list ab.sPtr ab.S *
        Assn.list ab.cPtr ab.C *
        Assn.adj ab.soPtr ab.svPtr ab.k ab.seps *
        Assn.list ab.allHPtrArr ab.allHPtrs *
        ((List.range ab.C.length).map fun i =>
          Assn.list ((ab.C.map fun c => ab.allHPtrs.getD c 0).getD i 0) (ab.chGraphs.getD i ⟨0, []⟩).encode).prod *
        Assn.list ab.posBuf (List.replicate ab.G.n 0) *
        Assn.list ab.statePtr [0, ab.st1, ab.st2] *
        Assn.free (ab.descPtr + 6)
          (rocBagAssembleStageTailSpace ab.C.length (start (fun i => ab.seps (ab.C.getD i 0)) ab.C.length) ab.S.length
              (rocAssembledGraph ab.G ab.B ab.ownedE (ab.C.map ab.seps) ab.chGraphs).encode.length +
            T_bag (ab.h, ab.m, ab.eMax, ab.S.length, ab.d')
              (rocAssembledGraph ab.G ab.B ab.ownedE (ab.C.map ab.seps) ab.chGraphs).size + ab.r)) := paOpaque_eq _
  sep_apply hrest_op
  sep_step -- sepOff
  sep_step -- sepVal
  sep_step -- chOff
  sep_step -- chVal
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hsepOff hsepVal hchOff hchVal
  subst sepOff sepVal chOff chVal
  sep_step -- cLo
  sep_step -- cHi
  have hcLo_e : cLo = start inp.chFun inp.u := by rw [hcLo]; simp [offsets]
  have hcHi_e : cHi = start inp.chFun inp.u + ab.C.length := by
    rw [hcHi, ← hCeq, ← start_succ]; simp [offsets]
  subst hcLo_e hcHi_e
  sep_step -- deg := cHi - cLo
  sep_step -- cPtr := chVal + cLo
  have hdeg_e : deg = ab.C.length := by wr_omega
  have hcPtr_e : cPtr = ab.cPtr := by dsimp only [ab] at *; wr_omega
  subst hdeg_e hcPtr_e
  sep_apply hrest_op.symm
  have hhdr_op :
      Assn.list (inp.hdrPtr + 5) [inp.oeOff, inp.oeVal, ab.soPtr, ab.svPtr, inp.chOff, inp.chVal, inp.postPtr] *
      Assn.list inp.chOff (offsets ab.k inp.chFun) =
      paOpaque (Assn.list (inp.hdrPtr + 5) [inp.oeOff, inp.oeVal, ab.soPtr, ab.svPtr, inp.chOff, inp.chVal, inp.postPtr] *
        Assn.list inp.chOff (offsets ab.k inp.chFun)) := paOpaque_eq _
  sep_apply hhdr_op
  sep_step from ab -- runABP
  sep_apply hhdr_op.symm
  have hpost_fold :
      Assn.list ab.cfgPtr [ab.mode, ab.h, ab.a, ab.d, ab.d'] *
      Assn.list (ab.cfgPtr + 5) [ab.m, rowsOrCliqueT ab.h, ab.eMax,
        rowsOrCliqueT ab.h * rowsOrCliqueT ab.h * max ab.m (ab.eMax + 1),
        apexGridOrder ab.h (rowsOrCliqueT ab.h * rowsOrCliqueT ab.h * max ab.m (ab.eMax + 1))] *
      Assn.list ab.gPtr ab.G.encode *
      Assn.list ab.bPtr ab.B *
      Assn.list ab.oePtr ab.ownedE *
      Assn.list ab.sPtr ab.S *
      Assn.list ab.cPtr ab.C *
      Assn.adj ab.soPtr ab.svPtr ab.k ab.seps *
      Assn.list ab.allHPtrArr ab.allHPtrs *
      Assn.list ab.posBuf (List.replicate ab.G.n 0) *
      Assn.list ab.statePtr (if tag = 0 then [0, tblPtr, tbl.length] else [1, ab.st1, ab.st2]) *
      rocBagStageABody ab.G ab.B ab.ownedE ab.S (ab.C.map ab.seps) ab.chGraphs
        (ab.C.map fun c => ab.allHPtrs.getD c 0)
        ab.descPtr ab.bPtr ab.oePtr ab.sPtr (ab.descPtr + 13)
        (ab.descPtr + 13 + ab.C.length + 1)
        (ab.descPtr + 13 + ab.C.length + 1 + start (fun i => ab.seps (ab.C.getD i 0)) ab.C.length)
        (ab.descPtr + 13 + ab.C.length + 1 + start (fun i => ab.seps (ab.C.getD i 0)) ab.C.length + ab.C.length)
        (ab.descPtr + 13 + ab.C.length + 1 + start (fun i => ab.seps (ab.C.getD i 0)) ab.C.length + ab.C.length + ab.C.length + 2 + ab.S.length)
        (ab.descPtr + 13 + ab.C.length + 1 + start (fun i => ab.seps (ab.C.getD i 0)) ab.C.length + ab.C.length + ab.C.length + 2)
        (if tag = 0 then tblPtr else 0) *
      Assn.block (ab.descPtr + 13 + ab.C.length + 1 + start (fun i => ab.seps (ab.C.getD i 0)) ab.C.length + ab.C.length + ab.C.length + 2 + ab.S.length +
          (rocAssembledGraph ab.G ab.B ab.ownedE (ab.C.map ab.seps) ab.chGraphs).encode.length)
        (tblPtr - (ab.descPtr + 13 + ab.C.length + 1 + start (fun i => ab.seps (ab.C.getD i 0)) ab.C.length + ab.C.length + ab.C.length + 2 + ab.S.length +
          (rocAssembledGraph ab.G ab.B ab.ownedE (ab.C.map ab.seps) ab.chGraphs).encode.length)) *
      Assn.list tblPtr tbl *
      Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) *
      Assn.free hp2 ab.r =
      rocPostRunABPostBody ab tag tblPtr hp2 tbl := rfl
  sep_apply hpost_fold
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [argRegs, Outcome.value, rocPostChildRunABSpec, Expr.size]
  have hchVal_at5 : [inp.oeOff, inp.oeVal, inp.ab.soPtr, inp.ab.svPtr, inp.chOff, inp.chVal, inp.postPtr][5] = inp.chVal := rfl
  rw [hchVal_at5]
  rw [show [inp.ab.cfgPtr, inp.hdrPtr, inp.ab.gPtr, inp.u, inp.ab.descPtr, inp.ab.allHPtrArr,
    inp.ab.posBuf, inp.ab.statePtr, inp.ab.soPtr, inp.ab.svPtr, inp.chOff, inp.chVal,
    start inp.chFun inp.u, start inp.chFun inp.u + ab.C.length,
    ab.C.length, ab.cPtr, hp2].getD 16 0 = hp2 from rfl]
  simp only [Assn.iSup_mul]
  refine Assn.le_iSup_of tag (Assn.le_iSup_of tblPtr (Assn.le_iSup_of tbl ?_))
  rw [pure_eq_one_pa (⟨trivial, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ :
      True ∧ (tag = 0 ∨ tag = 1) ∧ _ ∧ _ ∧ _ ∧ _), one_mul]
  refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by dsimp only [ab] at *; wr_omega)) le_rfl).trans (le_of_eq ?_)
  simp only [List.prod_cons, List.prod_nil, mul_one]
  dsimp only [ab]
  ac_rfl

private lemma rocChEdgeSum_le_J_m (G : Graph) (B OE : List ℕ) (chSeps : List (List ℕ))
    (chGraphs : List Graph) :
    rocChEdgeSum chGraphs chGraphs.length ≤ (rocAssembledGraph G B OE chSeps chGraphs).m := by
  dsimp only [rocAssembledGraph, Graph.m]
  rw [List.length_append]
  suffices ∀ n, ((List.range n).flatMap (rocChOneEdges B chSeps chGraphs B.length)).length =
      rocChEdgeSum chGraphs n by
    have := this chGraphs.length
    unfold rocChRemapEdges; wr_omega
  intro n; induction n with
  | zero => simp [rocChEdgeSum]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      rocChOneEdges, List.length_map, ih, rocChEdgeSum_succ]; rfl

private lemma rocPostPrepAB_crabPre {w : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} (inp : RocPostStepInput)
    (_hmode01 : inp.mode = 0 ∨ inp.mode = 1) (hh2 : 2 ≤ inp.h)
    (hG : inp.G.IsValid) (hXnd : inp.X.Nodup) (hXlt : ∀ v ∈ inp.X, v < inp.G.n)
    (hidx : inp.idx < inp.out.D.k) (hfl0 : inp.st.flag = 0)
    (hinv : RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d
      (inp.hpLoop + inp.G.n + inp.out.D.k + inp.out.D.k + 3) inp.maxCur inp.idx inp.st)
    (hhdr_bo : inp.hdrPtr + 16 ≤ inp.out.boPtr) (hoe_tr : inp.out.oeVal + inp.G.m ≤ inp.hpTree)
    (hcfgW : inp.cfgPtr + 10 < 2 ^ w) (hgW : inp.gPtr + inp.G.encode.length < 2 ^ w)
    (htrW : inp.hpTree < 2 ^ w) (hmodeW : inp.mode < 2 ^ w) (hhW : inp.h < 2 ^ w)
    (hpValW : rowsOrCliqueT inp.h * rowsOrCliqueT inp.h *
      max (rowsOrCliqueM inp.h inp.X.length) (rocEMaxOf eBound (rowsOrCliqueM inp.h inp.X.length) (rowsOrCliqueD' inp.d inp.h) + 1) < 2 ^ w)
    (hd'W : rowsOrCliqueD' inp.d inp.h < 2 ^ w) (hmaxW : inp.maxCur + inp.tailR < 2 ^ w) (hw13 : 13 < 2 ^ w)
    (hu_lt : (postorderList inp.out.D.k inp.out.dist).getD inp.idx 0 < inp.out.D.k)
    (hSnd : (sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
      ((postorderList inp.out.D.k inp.out.dist).getD inp.idx 0)).Nodup) :
    let k := inp.out.D.k
    let m := rowsOrCliqueM inp.h inp.X.length
    let d' := rowsOrCliqueD' inp.d inp.h
    let eMax := rocEMaxOf eBound m d'
    let u := (postorderList k inp.out.dist).getD inp.idx 0
    let B := bagFun inp.out.D u
    let oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
    let OE := oef u
    let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
    let S := sf u
    let C := childrenFun inp.out.par inp.out.r.1 k u
    let chSeps := C.map sf
    let chGraphs := C.map fun c => (inp.st.recs c).H
    let J := rocAssembledGraph inp.G B OE chSeps chGraphs
    let totSc := start (fun i => sf (C.getD i 0)) C.length
    let stepBud := rocBagBudAt eBound C_tg T_bag inp.out inp.h inp.d u
    let remNext := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d (inp.idx + 1)
    let descPtr := inp.st.curHp + S.length
    let tailSp := rocBagAssembleStageTailSpace C.length totSc S.length J.encode.length
    let bagBud := T_bag (inp.h, m, eMax, S.length, d') J.size
    let abInp : RocPostRunABInput := ⟨inp.mode, inp.h, inp.X.length, inp.d, d', m, eMax, inp.G, k, B,
      inp.out.hBnd u hu_lt, OE, S, hSnd, sf, C, chGraphs, inp.st.allHPtrs,
      inp.cfgPtr, inp.gPtr, descPtr, inp.out.bvPtr + start (bagFun inp.out.D) u,
      inp.out.oeVal + start oef u, inp.st.curHp,
      inp.out.chVal + start (childrenFun inp.out.par inp.out.r.1 k) u,
      inp.out.sepOff, inp.out.sepVal, inp.hpLoop + inp.G.n, inp.hpLoop,
      inp.hpLoop + inp.G.n + k + k, inp.st.lastTblPtr, inp.st.lastTblLen,
      stepBud - (S.length + 6 + tailSp + bagBud) + remNext + inp.tailR⟩
    RocPostChildRunABPre w T_bag
      ⟨abInp, inp.hdrPtr, u, inp.out.oeOff, inp.out.oeVal, inp.out.chOff, inp.out.chVal,
       inp.out.postPtr, childrenFun inp.out.par inp.out.r.1 k⟩ := by
  intro k m d' eMax u B oef OE sf S C chSeps chGraphs J totSc stepBud remNext descPtr tailSp bagBud abInp
  obtain ⟨_, _, hC_info, hchGPtrs_eq, hchProps_all, hBlt, hSsub, _, _,
    hOE, hscSub, hJval, hpeel, _, _, hJsize, hbud_ineq⟩ :=
    rocActiveBag_math hG hXnd hXlt hh2 inp.out hidx hinv hfl0
  have ⟨_, _, hbase_cur, hcur_rem, hallLen, _, _, _⟩ := hinv
  rcases inp.out.hlayout with ⟨hbo_bv, hbv_po, hpo_ch, hch_v, hch_sep, hsep_v, hsep_oe, hoe_v⟩
  have hoe_start : start oef k = inp.G.m := rocPost_oe_start hG inp.out
  have hch_start : start (childrenFun inp.out.par inp.out.r.1 k) k = k - 1 := rocPost_ch_start inp.out
  have hrem_split : rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d inp.idx = stepBud + remNext :=
    rocPostRemBud_step eBound C_tg T_bag inp.out inp.h inp.d inp.idx hidx
  have hbud0 : S.length + 6 + rocPostInitDescCost S.length +
      rocPostRunABBud T_bag inp.h m eMax d' B.length OE.length S.length C.length totSc
        (rocChEdgeSum chGraphs C.length) J.encode.length J.size +
      rocPostRunCBud C_tg S.length d' J.n J.m 0 + 140 ≤ stepBud :=
    hbud_ineq 0 (Nat.zero_le _)
  have hchGW_ab := rocPostActiveBag_chGW (w := w) inp.out hidx hfl0 hinv (by wr_omega) hC_info hchGPtrs_eq
  have hb_hi := start_mono_pa (bagFun inp.out.D) hu_lt; rw [start_succ] at hb_hi
  have hoe_hi := start_mono_pa oef hu_lt; rw [start_succ] at hoe_hi
  have hc_hi := start_mono_pa (childrenFun inp.out.par inp.out.r.1 k) hu_lt; rw [start_succ] at hc_hi
  have hJnm : J.n + J.m ≤ rocBagJBound inp.out eMax u := by
    dsimp only [J, rocAssembledGraph] at hJsize ⊢; unfold Graph.size at hJsize; wr_omega
  have hJbound_le : rocBagJBound inp.out eMax u ≤ stepBud := by
    unfold stepBud rocBagBudAt rocStaticBagBud rocBagAssembleStageTailSpace rocBagAllocChSpace
    dsimp only [m, d', eMax, u, k]; wr_omega
  have hbud_sp : S.length + 6 + tailSp + bagBud ≤ stepBud := by
    unfold rocPostRunABBud at hbud0
    have : tailSp = rocBagAssembleStageTailSpace C.length totSc S.length J.encode.length := rfl
    have : bagBud = T_bag (inp.h, m, eMax, S.length, d') J.size := rfl
    wr_omega
  have hbv_lt : inp.out.bvPtr + start (bagFun inp.out.D) u + B.length < 2 ^ w := by
    dsimp only [B, u, k, totalBagSize] at hb_hi hbv_po hpo_ch hch_v hch_sep hsep_v hsep_oe hoe_v hoe_tr htrW ⊢; wr_omega
  have hoe_lt : inp.out.oeVal + start oef u + OE.length < 2 ^ w := by
    dsimp only [OE, u, k] at hoe_hi hoe_start hoe_tr htrW ⊢; wr_omega
  have hc_lt : inp.out.chVal + start (childrenFun inp.out.par inp.out.r.1 k) u + C.length < 2 ^ w := by
    dsimp only [C, u, k] at hc_hi hch_start hch_v hch_sep hsep_v hsep_oe hoe_v hoe_tr htrW ⊢; wr_omega
  have hdesc_lt : descPtr + 6 + tailSp + bagBud +
      (stepBud - (S.length + 6 + tailSp + bagBud) + remNext + inp.tailR) < 2 ^ w := by
    dsimp only [descPtr, tailSp, bagBud] at hbud_sp ⊢; wr_omega
  have htotChM_le : rocChEdgeSum chGraphs C.length ≤ J.m := by
    have hcgL : chGraphs.length = C.length := by simp [chGraphs]
    rw [← hcgL]; exact rocChEdgeSum_le_J_m inp.G B OE chSeps chGraphs
  have hsv_lt : inp.out.sepVal + start sf k < 2 ^ w := by
    dsimp only [sf, k] at hsep_oe hoe_v hoe_tr htrW ⊢; wr_omega
  rw [hrem_split] at hcur_rem
  dsimp only [RocPostChildRunABPre, abInp]
  refine ⟨hu_lt, rfl, rfl, by wr_omega, by wr_omega, by wr_omega,
    by simp [chGraphs], hallLen,
    fun c hc => (hC_info c hc).2.2,
    hBlt, hSsub, hOE, hscSub,
    fun i hi => (hchProps_all i hi).1.1,
    fun i hi => (hchProps_all i hi).2.1,
    hchGW_ab, hJval, hpeel,
    by dsimp only [J, chSeps] at hJnm; wr_omega,
    by dsimp only [J, chSeps] at hJnm htotChM_le; wr_omega,
    hcfgW, hgW, hbv_lt, hoe_lt,
    by wr_omega, hc_lt,
    by wr_omega, hsv_lt, by wr_omega, by wr_omega, by wr_omega,
    hmodeW, hhW, hpValW, hd'W, hdesc_lt, hw13⟩

private lemma rocPrepAB_eq_re
    (dPtrs prepR workR hdr1 chOff cfg5 cfg5b G B OE S C sepAdj allH pos st3
     desc sRen J chProd scOp blk1 tbl blk2 fr : Assn) :
    workR * (prepR * (dPtrs * (hdr1 * (chOff *
      (cfg5 * cfg5b * G * B * OE * S * C * sepAdj * allH * pos * st3 *
       (desc * sRen * J * chProd * scOp) * blk1 * tbl * blk2 * fr))))) =
    (G * (cfg5 * cfg5b) * (hdr1 * chOff * sepAdj * B * OE * C * prepR) *
      pos * allH * dPtrs * st3 * (chProd * workR)) *
    (S * desc * scOp * sRen * J * blk1 * tbl * blk2 * fr) := by ac_rfl

private lemma rocPostPrepAB_fold {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} (inp : RocPostStepInput)
    (tag tblPtr hp2 : ℕ) (tbl : List ℕ)
    (hu_lt : (postorderList inp.out.D.k inp.out.dist).getD inp.idx 0 < inp.out.D.k)
    (hSnd : (sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
      ((postorderList inp.out.D.k inp.out.dist).getD inp.idx 0)).Nodup)
    (prepR workR : Assn)
    (hprep_un : rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out =
      Assn.list (inp.hdrPtr + 5) [inp.out.oeOff, inp.out.oeVal, inp.out.sepOff, inp.out.sepVal,
        inp.out.chOff, inp.out.chVal, inp.out.postPtr] *
      Assn.list inp.out.chOff (offsets inp.out.D.k (childrenFun inp.out.par inp.out.r.1 inp.out.D.k)) *
      Assn.adj inp.out.sepOff inp.out.sepVal inp.out.D.k (sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)) *
      Assn.list (inp.out.bvPtr + start (bagFun inp.out.D) ((postorderList inp.out.D.k inp.out.dist).getD inp.idx 0))
        (bagFun inp.out.D ((postorderList inp.out.D.k inp.out.dist).getD inp.idx 0)) *
      Assn.list (inp.out.oeVal + start (ownedEdgeIdsFun inp.G inp.out.dist inp.out.high) ((postorderList inp.out.D.k inp.out.dist).getD inp.idx 0))
        (ownedEdgeIdsFun inp.G inp.out.dist inp.out.high ((postorderList inp.out.D.k inp.out.dist).getD inp.idx 0)) *
      Assn.list (inp.out.chVal + start (childrenFun inp.out.par inp.out.r.1 inp.out.D.k) ((postorderList inp.out.D.k inp.out.dist).getD inp.idx 0))
        (childrenFun inp.out.par inp.out.r.1 inp.out.D.k ((postorderList inp.out.D.k inp.out.dist).getD inp.idx 0)) *
      prepR)
    (hwork_un :
      let k := inp.out.D.k
      let baseCur := inp.hpLoop + inp.G.n + k + k + 3
      let u := (postorderList k inp.out.dist).getD inp.idx 0
      let C := childrenFun inp.out.par inp.out.r.1 k u
      let chGraphs := C.map fun c => (inp.st.recs c).H
      let chGPtrs := C.map fun c => inp.st.allHPtrs.getD c 0
      rocPostLoopWork inp.out baseCur inp.idx inp.st =
        ((List.range C.length).map fun i =>
          Assn.list (chGPtrs.getD i 0) (chGraphs.getD i ⟨0, []⟩).encode).prod * workR) :
    let k := inp.out.D.k
    let m := rowsOrCliqueM inp.h inp.X.length
    let d' := rowsOrCliqueD' inp.d inp.h
    let eMax := rocEMaxOf eBound m d'
    let u := (postorderList k inp.out.dist).getD inp.idx 0
    let B := bagFun inp.out.D u
    let oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
    let OE := oef u
    let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
    let S := sf u
    let C := childrenFun inp.out.par inp.out.r.1 k u
    let chSeps := C.map sf
    let chGraphs := C.map fun c => (inp.st.recs c).H
    let J := rocAssembledGraph inp.G B OE chSeps chGraphs
    let totSc := start (fun i => sf (C.getD i 0)) C.length
    let stepBud := rocBagBudAt eBound C_tg T_bag inp.out inp.h inp.d u
    let remNext := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d (inp.idx + 1)
    let descPtr := inp.st.curHp + S.length
    let tailSp := rocBagAssembleStageTailSpace C.length totSc S.length J.encode.length
    let bagBud := T_bag (inp.h, m, eMax, S.length, d') J.size
    let abInp : RocPostRunABInput := ⟨inp.mode, inp.h, inp.X.length, inp.d, d', m, eMax, inp.G, k, B,
      inp.out.hBnd u hu_lt, OE, S, hSnd, sf, C, chGraphs, inp.st.allHPtrs,
      inp.cfgPtr, inp.gPtr, descPtr, inp.out.bvPtr + start (bagFun inp.out.D) u,
      inp.out.oeVal + start oef u, inp.st.curHp,
      inp.out.chVal + start (childrenFun inp.out.par inp.out.r.1 k) u,
      inp.out.sepOff, inp.out.sepVal, inp.hpLoop + inp.G.n, inp.hpLoop,
      inp.hpLoop + inp.G.n + k + k, inp.st.lastTblPtr, inp.st.lastTblLen,
      stepBud - (S.length + 6 + tailSp + bagBud) + remNext + inp.tailR⟩
    workR * (prepR * (Assn.list (inp.hpLoop + inp.G.n + k) (inp.st.descPtrs.set u descPtr) *
      (Assn.list (inp.hdrPtr + 5) [inp.out.oeOff, inp.out.oeVal, inp.out.sepOff, inp.out.sepVal,
        inp.out.chOff, inp.out.chVal, inp.out.postPtr] *
       (Assn.list inp.out.chOff (offsets k (childrenFun inp.out.par inp.out.r.1 k)) *
        rocPostRunABPostBody abInp tag tblPtr hp2 tbl)))) =
    rocPostPrepABFrame eBound inp tag tblPtr tbl.length *
    rocPostPrepABOut eBound C_tg T_bag inp tag tblPtr hp2 tbl := by
  intro k m d' eMax u B oef OE sf S C chSeps chGraphs J totSc stepBud remNext descPtr tailSp bagBud abInp
  unfold rocPostRunABPostBody rocPostPrepABFrame rocPostPrepABOut rocCfgAssn
  dsimp only [abInp]
  have hbody_un :
      rocBagStageABody inp.G B OE S chSeps chGraphs (C.map fun c => inp.st.allHPtrs.getD c 0)
        descPtr (inp.out.bvPtr + start (bagFun inp.out.D) u) (inp.out.oeVal + start oef u)
        inp.st.curHp (descPtr + 13) (descPtr + 13 + C.length + 1)
        (descPtr + 13 + C.length + 1 + totSc) (descPtr + 13 + C.length + 1 + totSc + C.length)
        (descPtr + 13 + C.length + 1 + totSc + C.length + C.length + 2 + S.length)
        (descPtr + 13 + C.length + 1 + totSc + C.length + C.length + 2)
        (if tag = 0 then tblPtr else 0) =
      Assn.list descPtr [B.length, inp.out.bvPtr + start (bagFun inp.out.D) u,
          OE.length, inp.out.oeVal + start oef u, S.length, inp.st.curHp,
          C.length, descPtr + 13, descPtr + 13 + C.length + 1,
          descPtr + 13 + C.length + 1 + totSc, descPtr + 13 + C.length + 1 + totSc + C.length,
          descPtr + 13 + C.length + 1 + totSc + C.length + C.length + 2 + S.length,
          if tag = 0 then tblPtr else 0] *
      Assn.list (descPtr + 13 + C.length + 1 + totSc + C.length + C.length + 2) (S.map fun v => B.idxOf v) *
      Assn.list (descPtr + 13 + C.length + 1 + totSc + C.length + C.length + 2 + S.length) J.encode *
      ((List.range C.length).map fun i =>
        Assn.list ((C.map fun c => inp.st.allHPtrs.getD c 0).getD i 0) (chGraphs.getD i ⟨0, []⟩).encode).prod *
      paOpaque (Assn.adj (descPtr + 13) (descPtr + 13 + C.length + 1) C.length (fun i => (chSeps.getD i []).map B.idxOf) *
        Assn.list (descPtr + 13 + C.length + 1 + totSc) (rocChBases B.length chSeps chGraphs) *
        Assn.list (descPtr + 13 + C.length + 1 + totSc + C.length) (C.map fun c => inp.st.allHPtrs.getD c 0) *
        Assn.block (descPtr + 13 + C.length + 1 + totSc + C.length + C.length) 2) := by
    unfold rocBagStageABody; dsimp only
    have hcgL : chGraphs.length = C.length := by simp [chGraphs]
    rw [hcgL, ← paOpaque_eq]
    exact rocBody_un_re _ _ _ _ _ _ _ _
  rw [hbody_un, hprep_un, hwork_un]
  exact rocPrepAB_eq_re _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma rocPostPrepAB_unpack {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} (inp : RocPostStepInput)
    (hh2 : 2 ≤ inp.h) (hG : inp.G.IsValid) (hXnd : inp.X.Nodup) (hXlt : ∀ v ∈ inp.X, v < inp.G.n)
    (hidx : inp.idx < inp.out.D.k) (hfl0 : inp.st.flag = 0)
    (hinv : RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d
      (inp.hpLoop + inp.G.n + inp.out.D.k + inp.out.D.k + 3) inp.maxCur inp.idx inp.st) :
    let k := inp.out.D.k
    let m := rowsOrCliqueM inp.h inp.X.length
    let d' := rowsOrCliqueD' inp.d inp.h
    let eMax := rocEMaxOf eBound m d'
    let baseCur := inp.hpLoop + inp.G.n + k + k + 3
    let u := (postorderList k inp.out.dist).getD inp.idx 0
    let B := bagFun inp.out.D u
    let oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
    let OE := oef u
    let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
    let S := sf u
    let C := childrenFun inp.out.par inp.out.r.1 k u
    let chSeps := C.map sf
    let chGraphs := C.map fun c => (inp.st.recs c).H
    let chGPtrs := C.map fun c => inp.st.allHPtrs.getD c 0
    let J := rocAssembledGraph inp.G B OE chSeps chGraphs
    let totSc := start (fun i => sf (C.getD i 0)) C.length
    let stepBud := rocBagBudAt eBound C_tg T_bag inp.out inp.h inp.d u
    let remBud := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d inp.idx
    let remNext := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d (inp.idx + 1)
    let descPtr := inp.st.curHp + S.length
    let tailSp := rocBagAssembleStageTailSpace C.length totSc S.length J.encode.length
    let bagBud := T_bag (inp.h, m, eMax, S.length, d') J.size
    ∃ prepR workR : Assn,
      u < k ∧ S.Nodup ∧
      Assn.free inp.st.curHp (remBud + inp.tailR) =
        Assn.free inp.st.curHp (S.length + 6) *
        Assn.free (descPtr + 6) (tailSp + bagBud + (stepBud - (S.length + 6 + tailSp + bagBud) + remNext + inp.tailR)) ∧
      rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out =
        Assn.list (inp.hdrPtr + 5) [inp.out.oeOff, inp.out.oeVal, inp.out.sepOff, inp.out.sepVal,
          inp.out.chOff, inp.out.chVal, inp.out.postPtr] *
        Assn.list inp.out.chOff (offsets k (childrenFun inp.out.par inp.out.r.1 k)) *
        Assn.adj inp.out.sepOff inp.out.sepVal k sf *
        Assn.list (inp.out.bvPtr + start (bagFun inp.out.D) u) B *
        Assn.list (inp.out.oeVal + start oef u) OE *
        Assn.list (inp.out.chVal + start (childrenFun inp.out.par inp.out.r.1 k) u) C *
        prepR ∧
      rocPostLoopWork inp.out baseCur inp.idx inp.st =
        ((List.range C.length).map fun i =>
          Assn.list (chGPtrs.getD i 0) (chGraphs.getD i ⟨0, []⟩).encode).prod * workR ∧
      S.length + 6 + tailSp + bagBud ≤ stepBud := by
  intro k m d' eMax baseCur u B oef OE sf S C chSeps chGraphs chGPtrs J totSc stepBud remBud remNext descPtr tailSp bagBud
  obtain ⟨hu_lt, hC_nd, hC_info, hchGPtrs_eq, _, _, _, hSnd, _, _, _, _, _, _, _, _, hbud_ineq⟩ :=
    rocActiveBag_math hG hXnd hXlt hh2 inp.out hidx hinv hfl0
  have hpo_nd : (postorderList k inp.out.dist).Nodup := postorderList_nodup (Fin.pos inp.out.r) inp.out.dist
  have hrem_split : remBud = stepBud + remNext :=
    rocPostRemBud_step eBound C_tg T_bag inp.out inp.h inp.d inp.idx hidx
  have hbud0 := hbud_ineq 0 (Nat.zero_le _)
  have hsp_le : S.length + 6 + tailSp + bagBud ≤ stepBud := by
    unfold rocPostRunABBud at hbud0
    dsimp only [stepBud, tailSp, bagBud, m, d', eMax, S, J, C, B, OE, oef, sf, chSeps, chGraphs, totSc, u, k] at hbud0 ⊢
    wr_omega
  obtain ⟨bRest, hb_fac⟩ := adj_factor_slice (oPtr := inp.out.boPtr) (vPtr := inp.out.bvPtr) (k := k) (f := bagFun inp.out.D) hu_lt
  obtain ⟨oeRest, hoe_fac⟩ := adj_factor_slice (oPtr := inp.out.oeOff) (vPtr := inp.out.oeVal) (k := k) (f := oef) hu_lt
  obtain ⟨cRest, hc_fac⟩ := adj_factor_slice (oPtr := inp.out.chOff) (vPtr := inp.out.chVal) (k := k) (f := childrenFun inp.out.par inp.out.r.1 k) hu_lt
  obtain ⟨pendRest, hpend_fac⟩ := rocPendingPool_factor (root := inp.out.r.1) (recs := inp.st.recs)
    (hpo_nd.sublist (List.take_sublist _ _)) hC_nd (fun c hc => (hC_info c hc).1) (fun c hc => (hC_info c hc).2.1)
  have hchProd_eq :
      ((List.range C.length).map fun i =>
        Assn.list (inp.st.recs (C.getD i 0)).hPtr (inp.st.recs (C.getD i 0)).H.encode).prod =
      ((List.range C.length).map fun i =>
        Assn.list (chGPtrs.getD i 0) (chGraphs.getD i ⟨0, []⟩).encode).prod := by
    congr 1; apply List.map_congr_left; intro i hi
    have hi' : i < C.length := List.mem_range.mp hi
    rw [hchGPtrs_eq i hi']
    have hH : chGraphs.getD i ⟨0, []⟩ = (inp.st.recs (C.getD i 0)).H := by
      dsimp only [chGraphs]; rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_map, List.getD_eq_getElem _ _ hi']
    rw [hH]
  refine ⟨paOpaque (Assn.list inp.hdrPtr (rocPrepHdr0 inp.out) *
      Assn.list (inp.hdrPtr + 12) (rocPrepHdr2 inp.G inp.xPtr inp.X) *
      Assn.list inp.out.boPtr (offsets k (bagFun inp.out.D)) *
      Assn.list inp.out.oeOff (offsets k oef) *
      Assn.list inp.out.postPtr (postorderList k inp.out.dist) *
      rocPrepTreeBlocks inp.hdrPtr inp.hpTree inp.out *
      bRest * oeRest * cRest),
    paOpaque (((postorderList k inp.out.dist).take inp.idx |>.map fun v => rocBagCoreAssn inp.G inp.out v (inp.st.recs v)).prod * pendRest),
    hu_lt, hSnd, ?_, ?_, ?_, hsp_le⟩
  · have hsum : remBud + inp.tailR =
        (S.length + 6) + (tailSp + bagBud + (stepBud - (S.length + 6 + tailSp + bagBud) + remNext + inp.tailR)) := by wr_omega
    rw [hsum, Assn.free_add' inp.st.curHp (S.length + 6) _, ← Nat.add_assoc]
  · unfold rocPrepTreeAssn rocPrepHdr1; rw [hb_fac, hoe_fac, hc_fac, ← paOpaque_eq]; ac_rfl
  · rw [rocPostLoopWork_eq_active inp.out baseCur inp.idx inp.st hfl0, hpend_fac, hchProd_eq, ← paOpaque_eq]; ac_rfl

private theorem rocPostPrepAB_meets {w : ℕ} {p : Program} {f initDescP childRunABP : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (rocPostPrepAB initDescP childRunABP))
    (hinit : Meets w p initDescP (rocPostInitDescSpec w))
    (hcrab : Meets w p childRunABP (rocPostChildRunABSpec w T_bag)) :
    Meets w p f (rocPostPrepABSpec w eBound C_tg T_bag) := by
  have hinitT := rocPostInitDesc_meets_tree hinit
  sep_enter inp with hpre
  rcases hpre with ⟨hmode01, hh2, hG, hXnd, hXlt, hidx, hfl0, hinv, hhdr_bo, hoe_tr,
    hcfgW, hgW, htrW, hmodeW, hhW, hpValW, hd'W, hmaxW, hw13⟩
  let k := inp.out.D.k
  let m := rowsOrCliqueM inp.h inp.X.length
  let d' := rowsOrCliqueD' inp.d inp.h
  let eMax := rocEMaxOf eBound m d'
  let t := rowsOrCliqueT inp.h
  let pVal := t * t * max m (eMax + 1)
  let qVal := apexGridOrder inp.h pVal
  let baseCur := inp.hpLoop + inp.G.n + k + k + 3
  let postOrd := postorderList k inp.out.dist
  let u := postOrd.getD inp.idx 0
  let B := bagFun inp.out.D u
  let oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
  let OE := oef u
  let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
  let S := sf u
  let C := childrenFun inp.out.par inp.out.r.1 k u
  let chSeps := C.map sf
  let chGraphs := C.map fun c => (inp.st.recs c).H
  let J := rocAssembledGraph inp.G B OE chSeps chGraphs
  let totSc := start (fun i => sf (C.getD i 0)) C.length
  let stepBud := rocBagBudAt eBound C_tg T_bag inp.out inp.h inp.d u
  let remBud := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d inp.idx
  let remNext := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d (inp.idx + 1)
  let descPtr := inp.st.curHp + S.length
  let hp1_v := descPtr + 13 + C.length + 1 + totSc + C.length + C.length + 2 + S.length + J.encode.length
  let tailSp := rocBagAssembleStageTailSpace C.length totSc S.length J.encode.length
  let bagBud := T_bag (inp.h, m, eMax, S.length, d') J.size
  obtain ⟨prepR, workR, hu_lt, hSnd, hfree_sp1, hprep_un, hwork_un, hsp_le⟩ :=
    rocPostPrepAB_unpack inp hh2 hG hXnd hXlt hidx hfl0 hinv
  have hrem_split : remBud = stepBud + remNext :=
    rocPostRemBud_step eBound C_tg T_bag inp.out inp.h inp.d inp.idx hidx
  have ⟨_, _, hbase_cur, hcur_rem, hallLen, hdpLen, _, _⟩ := hinv
  rcases inp.out.hlayout with ⟨hbo_bv, hbv_po, hpo_ch, hch_v, hch_sep, hsep_v, hsep_oe, hoe_v⟩
  have hoe_start : start oef k = inp.G.m := rocPost_oe_start hG inp.out
  have hstArr_un : rocPostStateArrays inp.G.n inp.hpLoop k inp.st =
      Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
      Assn.list (inp.hpLoop + inp.G.n) inp.st.allHPtrs *
      Assn.list (inp.hpLoop + inp.G.n + k) inp.st.descPtrs *
      Assn.list (inp.hpLoop + inp.G.n + k + k) [0, inp.st.lastTblPtr, inp.st.lastTblLen] := by
    unfold rocPostStateArrays; rw [hfl0]
  have hinit_op :
      Assn.list inp.gPtr inp.G.encode *
      rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
      Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
      Assn.list (inp.hpLoop + inp.G.n) inp.st.allHPtrs *
      Assn.list (inp.hpLoop + inp.G.n + k + k) [0, inp.st.lastTblPtr, inp.st.lastTblLen] *
      rocPostLoopWork inp.out baseCur inp.idx inp.st *
      Assn.free (descPtr + 6) (tailSp + bagBud + (stepBud - (S.length + 6 + tailSp + bagBud) + remNext + inp.tailR)) =
      paOpaque (Assn.list inp.gPtr inp.G.encode *
        rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
        Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
        Assn.list (inp.hpLoop + inp.G.n) inp.st.allHPtrs *
        Assn.list (inp.hpLoop + inp.G.n + k + k) [0, inp.st.lastTblPtr, inp.st.lastTblLen] *
        rocPostLoopWork inp.out baseCur inp.idx inp.st *
        Assn.free (descPtr + 6) (tailSp + bagBud + (stepBud - (S.length + 6 + tailSp + bagBud) + remNext + inp.tailR))) :=
    paOpaque_eq _
  sep_apply hstArr_un
  sep_apply hfree_sp1
  sep_apply hinit_op
  sep_step from ⟨inp.G, inp.X, m, inp.out, inp.st.descPtrs,
    inp.hdrPtr, inp.hpTree, inp.xPtr, u, inp.st.curHp, inp.hpLoop + inp.G.n + k⟩ -- initDescP via hinitT
  · have hdp_var : descPtr_1 = descPtr := ‹_›
    subst hdp_var
    sep_apply hinit_op.symm
    have hcfg_un : rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d =
        Assn.list inp.cfgPtr [inp.mode, inp.h, inp.X.length, inp.d, d'] *
        Assn.list (inp.cfgPtr + 5) [m, t, eMax, pVal, qVal] := rfl
    sep_apply hprep_un
    sep_apply hwork_un
    sep_apply hcfg_un
    let abInp : RocPostRunABInput := ⟨inp.mode, inp.h, inp.X.length, inp.d, d', m, eMax, inp.G, k, B,
      inp.out.hBnd u hu_lt, OE, S, hSnd, sf, C, chGraphs, inp.st.allHPtrs,
      inp.cfgPtr, inp.gPtr, descPtr, inp.out.bvPtr + start (bagFun inp.out.D) u,
      inp.out.oeVal + start oef u, inp.st.curHp,
      inp.out.chVal + start (childrenFun inp.out.par inp.out.r.1 k) u,
      inp.out.sepOff, inp.out.sepVal, inp.hpLoop + inp.G.n, inp.hpLoop,
      inp.hpLoop + inp.G.n + k + k, inp.st.lastTblPtr, inp.st.lastTblLen,
      stepBud - (S.length + 6 + tailSp + bagBud) + remNext + inp.tailR⟩
    have hcrab_pre := rocPostPrepAB_crabPre (w := w) inp hmode01 hh2 hG hXnd hXlt hidx hfl0 hinv
      hhdr_bo hoe_tr hcfgW hgW htrW hmodeW hhW hpValW hd'W hmaxW hw13 hu_lt hSnd
    sep_step from ⟨abInp, inp.hdrPtr, u, inp.out.oeOff, inp.out.oeVal, inp.out.chOff, inp.out.chVal,
      inp.out.postPtr, childrenFun inp.out.par inp.out.r.1 k⟩ -- childRunABP
    · have hbag_out' : IsRocBagOutput inp.mode inp.h J (S.map fun v => B.idxOf v) d' tag tbl := ‹_›
      have hhp2' : hp2 ≤ hp1_v + bagBud := ‹_›
      have htbl_hi' : tblPtr + tbl.length ≤ hp2 := ‹_›
      have htbl_lo' : hp1_v + 3 ≤ tblPtr := ‹_›
      have htag' : tag = 0 ∨ tag = 1 := ‹_›
      refine SE.ret (EvalsTo.reg _) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocPostPrepABSpec, Expr.size]
      rw [show [inp.cfgPtr, inp.hdrPtr, inp.gPtr, u, inp.st.curHp,
        inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k,
        descPtr, hp2].getD 10 0 = hp2 from rfl]
      simp only [Assn.iSup_mul]
      refine Assn.le_iSup_of tag (Assn.le_iSup_of tblPtr (Assn.le_iSup_of tbl ?_))
      rw [pure_eq_one_pa (⟨trivial, htag', htbl_lo', htbl_hi', hhp2', hbag_out'⟩ :
          True ∧ (tag = 0 ∨ tag = 1) ∧ hp1_v + 3 ≤ tblPtr ∧ tblPtr + tbl.length ≤ hp2 ∧
          hp2 ≤ hp1_v + bagBud ∧
          IsRocBagOutput inp.mode inp.h J (S.map fun v => B.idxOf v) d' tag tbl), one_mul]
      refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
        dsimp only [abInp, u, postOrd, k, S, B, OE, oef, sf, C, chSeps, chGraphs, J, totSc, m, d', eMax]
        wr_omega)) le_rfl).trans (le_of_eq ?_)
      simp only [List.prod_cons, List.prod_nil, mul_one]
      have hfold := rocPostPrepAB_fold (eBound := eBound) (C_tg := C_tg) (T_bag := T_bag)
        inp tag tblPtr hp2 tbl hu_lt hSnd prepR workR hprep_un hwork_un
      rw [hfold, mul_comm Assn.gc]
  -- Side goals for `initDescP`
  all_goals
    dsimp only [k, descPtr, S, sf, stepBud, remBud, remNext, baseCur, u, postOrd] at *
    try rw [hoe_start]
    try rw [hrem_split] at hcur_rem
    wr_omega

private lemma rocActiveBag_fin_re (G cfg5 cfg5b prep pos allH dPtrs st3 work S desc op sRen J blk1 tbl blk2 sendUp fr : Assn) :
    (cfg5 * cfg5b) * G * prep * (pos * allH * dPtrs * st3) *
      (work * S * desc * op * sRen * J * blk1 * tbl * blk2 * sendUp) * fr =
    (op * (cfg5b * G * prep * pos * dPtrs * work * S * blk1 * blk2)) *
      (cfg5 * desc * J * sRen * tbl * st3 * allH * sendUp * fr) := by ac_rfl

private lemma rocActiveBag_11_re (G A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 : Assn) :
    G * (A1 * (A2 * (A3 * (A4 * (A5 * (A6 * (A7 * (A8 * (A9 * (A10 * A11)))))))))) =
    G * ((A2 * A1) * (A3 * A4 * A5 * A6 * A7 * A8 * A9 * A10 * A11)) := by ac_rfl

private lemma rocPostActiveBag_finish {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (inp : RocPostStepInput)
    (tag tblPtr hp2 hPtr hpEnd : ℕ) (tbl : List ℕ) (H : Graph)
    (hG : inp.G.IsValid) (hXnd : inp.X.Nodup) (hXlt : ∀ v ∈ inp.X, v < inp.G.n)
    (hh2 : 2 ≤ inp.h) (hidx : inp.idx < inp.out.D.k) (hfl0 : inp.st.flag = 0)
    (hinv : RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d
      (inp.hpLoop + inp.G.n + inp.out.D.k + inp.out.D.k + 3) inp.maxCur inp.idx inp.st)
    (htag_cases : tag = 0 ∨ tag = 1)
    (htbl_lo' :
      let k := inp.out.D.k
      let u := (postorderList k inp.out.dist).getD inp.idx 0
      let B := bagFun inp.out.D u
      let OE := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high u
      let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
      let S := sf u
      let C := childrenFun inp.out.par inp.out.r.1 k u
      let chSeps := C.map sf
      let chGraphs := C.map fun c => (inp.st.recs c).H
      let J := rocAssembledGraph inp.G B OE chSeps chGraphs
      let totSc := start (fun i => sf (C.getD i 0)) C.length
      inp.st.curHp + S.length + 13 + C.length + 1 + totSc + C.length + C.length + 2 + S.length + J.encode.length + 3 ≤ tblPtr)
    (htbl_hi' : tblPtr + tbl.length ≤ hp2)
    (hhp2_l :
      let k := inp.out.D.k
      let u := (postorderList k inp.out.dist).getD inp.idx 0
      let B := bagFun inp.out.D u
      let OE := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high u
      let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
      let S := sf u
      let C := childrenFun inp.out.par inp.out.r.1 k u
      let chSeps := C.map sf
      let chGraphs := C.map fun c => (inp.st.recs c).H
      let J := rocAssembledGraph inp.G B OE chSeps chGraphs
      let totSc := start (fun i => sf (C.getD i 0)) C.length
      let d' := rowsOrCliqueD' inp.d inp.h
      let m := rowsOrCliqueM inp.h inp.X.length
      let eMax := rocEMaxOf eBound m d'
      hp2 ≤ inp.st.curHp + S.length + 13 + C.length + 1 + totSc + C.length + C.length + 2 + S.length + J.encode.length +
        T_bag (inp.h, m, eMax, S.length, d') J.size)
    (hbag_out :
      let k := inp.out.D.k
      let u := (postorderList k inp.out.dist).getD inp.idx 0
      let B := bagFun inp.out.D u
      let OE := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high u
      let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
      let S := sf u
      let C := childrenFun inp.out.par inp.out.r.1 k u
      let chSeps := C.map sf
      let chGraphs := C.map fun c => (inp.st.recs c).H
      let J := rocAssembledGraph inp.G B OE chSeps chGraphs
      IsRocBagOutput inp.mode inp.h J (S.map fun v => B.idxOf v) (rowsOrCliqueD' inp.d inp.h) tag tbl)
    (hSren_nd :
      let k := inp.out.D.k
      let u := (postorderList k inp.out.dist).getD inp.idx 0
      let B := bagFun inp.out.D u
      let S := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D) u
      (S.map fun v => B.idxOf v).Nodup)
    (hrc_c :
      let k := inp.out.D.k
      let u := (postorderList k inp.out.dist).getD inp.idx 0
      let B := bagFun inp.out.D u
      let OE := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high u
      let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
      let S := sf u
      let C := childrenFun inp.out.par inp.out.r.1 k u
      let chSeps := C.map sf
      let chGraphs := C.map fun c => (inp.st.recs c).H
      let J := rocAssembledGraph inp.G B OE chSeps chGraphs
      let d' := rowsOrCliqueD' inp.d inp.h
      if tag = 0 ∧ u ≠ inp.out.r.1 then
        let Sren := S.map fun v => B.idxOf v
        hp2 ≤ hPtr ∧ hPtr + H.encode.length ≤ hpEnd ∧
        hpEnd ≤ hp2 + rocPostRunCBud C_tg Sren.length d' J.n J.m tbl.length ∧
        H.IsSimple ∧ Sren.length ≤ H.n ∧ H.n ≤ eBound (Sren.length, d') ∧
        (∀ i < Sren.length, ∀ j < Sren.length, H.adj.Adj i j ↔ J.adj.Adj (Sren.getD i 0) (Sren.getD j 0)) ∧
        folioVia H Sren.toFinset (fun v => Sren.idxOf v) (injOn_idxOf_toFinset hSren_nd) d' =
          folio J Sren.toFinset d'
      else hpEnd = hp2) :
    let k := inp.out.D.k
    let baseCur := inp.hpLoop + inp.G.n + k + k + 3
    let u := (postorderList k inp.out.dist).getD inp.idx 0
    let B := bagFun inp.out.D u
    let oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
    let OE := oef u
    let sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
    let S := sf u
    let C := childrenFun inp.out.par inp.out.r.1 k u
    let chSeps := C.map sf
    let chGraphs := C.map fun c => (inp.st.recs c).H
    let chGPtrs := C.map fun c => inp.st.allHPtrs.getD c 0
    let J := rocAssembledGraph inp.G B OE chSeps chGraphs
    let totSc := start (fun i => sf (C.getD i 0)) C.length
    let d' := rowsOrCliqueD' inp.d inp.h
    let m := rowsOrCliqueM inp.h inp.X.length
    let eMax := rocEMaxOf eBound m d'
    let t := rowsOrCliqueT inp.h
    let pVal := t * t * max m (eMax + 1)
    let qVal := apexGridOrder inp.h pVal
    let descPtr := inp.st.curHp + S.length
    let scOffPtr := descPtr + 13
    let scValPtr := scOffPtr + C.length + 1
    let basePtr := scValPtr + totSc
    let chGPtrArr := basePtr + C.length
    let st2 := chGPtrArr + C.length
    let sRenPtr := st2 + 2
    let jPtr := sRenPtr + S.length
    let hp1_v := jPtr + J.encode.length
    let tailSp := rocBagAssembleStageTailSpace C.length totSc S.length J.encode.length
    let bagBud := T_bag (inp.h, m, eMax, S.length, d') J.size
    let stepBud := rocBagBudAt eBound C_tg T_bag inp.out inp.h inp.d u
    let remNext := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d (inp.idx + 1)
    let rcBud := rocPostRunCBud C_tg S.length d' J.n J.m tbl.length
    let tblPtr_v := if tag = 0 then tblPtr else 0
    let descList : List ℕ :=
      [B.length, inp.out.bvPtr + start (bagFun inp.out.D) u,
        OE.length, inp.out.oeVal + start oef u, S.length, inp.st.curHp,
        C.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, tblPtr_v]
    Assn.gc *
      ((paOpaque (Assn.adj scOffPtr scValPtr C.length (fun i => (chSeps.getD i []).map B.idxOf) *
          Assn.list basePtr (rocChBases B.length chSeps chGraphs) *
          Assn.list chGPtrArr chGPtrs * Assn.block st2 2) *
        paOpaque (Assn.list (inp.cfgPtr + 5) [m, t, eMax, pVal, qVal] *
          Assn.list inp.gPtr inp.G.encode *
          rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
          Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
          Assn.list (inp.hpLoop + inp.G.n + k) (inp.st.descPtrs.set u descPtr) *
          rocPostLoopWork inp.out baseCur inp.idx inp.st *
          Assn.list inp.st.curHp S *
          Assn.block hp1_v (tblPtr - hp1_v) *
          Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)))) *
       (Assn.list inp.cfgPtr [inp.mode, inp.h, inp.X.length, inp.d, d'] *
        Assn.list descPtr descList *
        Assn.list jPtr J.encode *
        Assn.list sRenPtr (S.map fun v => B.idxOf v) *
        Assn.list tblPtr tbl *
        Assn.list (inp.hpLoop + inp.G.n + k + k)
          (if tag = 0 then [0, tblPtr, tbl.length] else [1, inp.st.lastTblPtr, inp.st.lastTblLen]) *
        Assn.list (inp.hpLoop + inp.G.n)
          (if tag = 0 ∧ u ≠ inp.out.r.1 then inp.st.allHPtrs.set u hPtr else inp.st.allHPtrs) *
        (if tag = 0 ∧ u ≠ inp.out.r.1 then
          Assn.block hp2 (hPtr - hp2) * Assn.list hPtr H.encode *
          Assn.block (hPtr + H.encode.length) (hpEnd - (hPtr + H.encode.length))
         else (1 : Assn)) *
        Assn.free hpEnd (stepBud - (S.length + 6 + tailSp + bagBud) - rcBud + remNext + inp.tailR))) ≤
    (⨆ st' : RocPostLoopState,
      ⌜[inp.cfgPtr, inp.hdrPtr, inp.gPtr, u, inp.st.curHp,
          inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k] =
        [inp.cfgPtr, inp.hdrPtr, inp.gPtr, u, inp.st.curHp,
          inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k] ∧
        hpEnd = st'.curHp ∧
        RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur inp.maxCur (inp.idx + 1) st'⌝ *
      Assn.list inp.gPtr inp.G.encode *
      rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
      rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
      rocPostStateArrays inp.G.n inp.hpLoop k st' *
      rocPostLoopWork inp.out baseCur (inp.idx + 1) st' *
      Assn.free st'.curHp (remNext + inp.tailR)) * Assn.gc := by
  intro k baseCur u B oef OE sf S C chSeps chGraphs chGPtrs J totSc d' m eMax t pVal qVal
    descPtr scOffPtr scValPtr basePtr chGPtrArr st2 sRenPtr jPtr hp1_v tailSp bagBud stepBud remNext rcBud tblPtr_v descList
  obtain ⟨hu_lt, _, hC_info, hchGPtrs_eq, hchProps_all, _, hSsub, hSnd, _,
    _, _, hJval, _, hfol_u, hKh_u, _, hbud_ineq⟩ :=
    rocActiveBag_math hG hXnd hXlt hh2 inp.out hidx hinv hfl0
  have ⟨_, _, hbase_le, _, hallLen, hdpLen, _, _⟩ := hinv
  have htbl_le_bag : tbl.length ≤ bagBud := by
    dsimp only [bagBud, m, d', eMax, S, J, C, B, OE, oef, sf, chSeps, chGraphs, u, k] at htbl_lo' htbl_hi' hhp2_l ⊢
    wr_omega
  have hbud_actual := hbud_ineq tbl.length htbl_le_bag
  have hsp_le : S.length + 6 + tailSp + bagBud ≤ stepBud := by
    unfold rocPostRunABBud at hbud_actual
    dsimp only [stepBud, tailSp, bagBud, m, d', eMax, S, J, C, B, OE, oef, sf, chSeps, chGraphs, totSc, u, k] at hbud_actual ⊢
    wr_omega
  have hrcBud_le : rcBud ≤ stepBud - (S.length + 6 + tailSp + bagBud) := by
    unfold rocPostRunABBud at hbud_actual
    dsimp only [stepBud, rcBud, tailSp, bagBud, m, d', eMax, S, J, C, B, OE, oef, sf, chSeps, chGraphs, totSc, u, k] at hbud_actual ⊢
    wr_omega
  have hrc_map : rcBud = rocPostRunCBud C_tg (S.map fun v => B.idxOf v).length d' J.n J.m tbl.length := by
    simp [rcBud]
  have hdrop_free :
      Assn.free hpEnd (stepBud - (S.length + 6 + tailSp + bagBud) - rcBud + remNext + inp.tailR) ≤
      Assn.free hpEnd (remNext + inp.tailR) * Assn.gc := by
    rw [show stepBud - (S.length + 6 + tailSp + bagBud) - rcBud + remNext + inp.tailR =
      (remNext + inp.tailR) + (stepBud - (S.length + 6 + tailSp + bagBud) - rcBud) by wr_omega,
      Assn.free_add']
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
  rw [← paOpaque_eq (Assn.list (inp.cfgPtr + 5) [m, t, eMax, pVal, qVal] *
    Assn.list inp.gPtr inp.G.encode *
    rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
    Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
    Assn.list (inp.hpLoop + inp.G.n + k) (inp.st.descPtrs.set u descPtr) *
    rocPostLoopWork inp.out baseCur inp.idx inp.st *
    Assn.list inp.st.curHp S *
    Assn.block hp1_v (tblPtr - hp1_v) *
    Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)))]
  rw [← rocActiveBag_fin_re]
  rw [Assn.iSup_mul]
  by_cases htag0 : tag = 0
  · subst htag0
    have hq_ok : IsRocQueryOutput inp.mode J (S.map fun v => B.idxOf v) d' tbl := by
      rcases hbag_out with ⟨_, hq⟩ | ⟨h1, _⟩
      · exact hq
      · wr_omega
    let newRec : RocBagRec :=
      ⟨inp.st.curHp, hp1_v, hp2, hpEnd, tblPtr, tbl, chGraphs, chGPtrs, hPtr, H⟩
    let st' : RocPostLoopState :=
      ⟨hpEnd, 0, tblPtr, tbl.length,
        if u ≠ inp.out.r.1 then inp.st.allHPtrs.set u hPtr else inp.st.allHPtrs,
        inp.st.descPtrs.set u descPtr,
        fun v => if v = u then newRec else inp.st.recs v⟩
    have hhpEnd_le_step : hpEnd ≤ inp.st.curHp + stepBud := by
      have hhp1_l : hp1_v = inp.st.curHp + S.length + 6 + tailSp := by
        unfold tailSp rocBagAssembleStageTailSpace rocBagAllocChSpace
        dsimp only [hp1_v, jPtr, sRenPtr, st2, chGPtrArr, basePtr, scValPtr, scOffPtr, descPtr]; wr_omega
      have hhp2_le' : hp2 ≤ hp1_v + bagBud := hhp2_l
      have hrc_u : if 0 = 0 ∧ u ≠ inp.out.r.1 then
          let Sren := S.map fun v => B.idxOf v
          hp2 ≤ hPtr ∧ hPtr + H.encode.length ≤ hpEnd ∧
          hpEnd ≤ hp2 + rocPostRunCBud C_tg Sren.length d' J.n J.m tbl.length ∧
          H.IsSimple ∧ Sren.length ≤ H.n ∧ H.n ≤ eBound (Sren.length, d') ∧
          (∀ i < Sren.length, ∀ j < Sren.length, H.adj.Adj i j ↔ J.adj.Adj (Sren.getD i 0) (Sren.getD j 0)) ∧
          folioVia H Sren.toFinset (fun v => Sren.idxOf v) (injOn_idxOf_toFinset hSren_nd) d' =
            folio J Sren.toFinset d'
          else hpEnd = hp2 := hrc_c
      by_cases hur : u = inp.out.r.1
      · have heq : hpEnd = hp2 := by
          simp only [show (u ≠ inp.out.r.1) ↔ False from iff_false_intro (not_not.mpr hur), and_false, ↓reduceIte] at hrc_u
          exact hrc_u
        wr_omega
      · simp only [show (u ≠ inp.out.r.1) ↔ True from iff_true_intro hur, and_true, ↓reduceIte] at hrc_u
        have : hpEnd ≤ hp2 + rcBud := by rw [hrc_map]; exact hrc_u.2.2.1
        wr_omega
    have hinv' := rocPostActiveBag_tag0_inv inp.out (baseCur := baseCur) (hp1 := hp1_v)
      (hp2 := hp2) (hpEnd := hpEnd) (tblPtr := tblPtr) (hPtr := hPtr) (tbl := tbl) (H := H)
      hidx hfl0 hinv hSsub hSnd hC_info hchGPtrs_eq hchProps_all hJval hfol_u hq_ok
      rfl htbl_lo' htbl_hi' hhpEnd_le_step hSren_nd hrc_c
    have hwork' :
        rocPostLoopWork inp.out baseCur inp.idx inp.st *
        Assn.list inp.st.curHp S *
        Assn.list descPtr descList *
        paOpaque (Assn.adj scOffPtr scValPtr C.length (fun i => (chSeps.getD i []).map B.idxOf) *
          Assn.list basePtr (rocChBases B.length chSeps chGraphs) *
          Assn.list chGPtrArr chGPtrs * Assn.block st2 2) *
        Assn.list sRenPtr (S.map fun v => B.idxOf v) *
        Assn.list jPtr J.encode *
        Assn.block hp1_v (tblPtr - hp1_v) *
        Assn.list tblPtr tbl *
        Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) *
        (if 0 = 0 ∧ u ≠ inp.out.r.1 then
          Assn.block hp2 (hPtr - hp2) * Assn.list hPtr H.encode *
          Assn.block (hPtr + H.encode.length) (hpEnd - (hPtr + H.encode.length))
         else (1 : Assn)) =
        rocPostLoopWork inp.out baseCur (inp.idx + 1) st' := by
      have hd_eq : descList =
          [B.length, inp.out.bvPtr + start (bagFun inp.out.D) u,
            OE.length, inp.out.oeVal + start oef u, S.length, inp.st.curHp,
            C.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, tblPtr] := by
        simp [descList, tblPtr_v]
      rw [hd_eq]
      exact rocPostActiveBag_tag0_work inp.out (baseCur := baseCur) (hp1 := hp1_v)
        (hp2 := hp2) (hpEnd := hpEnd) (tblPtr := tblPtr) (hPtr := hPtr) (tbl := tbl) (H := H)
        hidx hfl0
    have hstArr' :
        Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
        Assn.list (inp.hpLoop + inp.G.n)
          (if 0 = 0 ∧ u ≠ inp.out.r.1 then inp.st.allHPtrs.set u hPtr else inp.st.allHPtrs) *
        Assn.list (inp.hpLoop + inp.G.n + k) (inp.st.descPtrs.set u descPtr) *
        Assn.list (inp.hpLoop + inp.G.n + k + k)
          (if 0 = 0 then [0, tblPtr, tbl.length] else [1, inp.st.lastTblPtr, inp.st.lastTblLen]) =
        rocPostStateArrays inp.G.n inp.hpLoop k st' := by
      unfold rocPostStateArrays; dsimp only [st']; simp
    have hcfg' :
        Assn.list inp.cfgPtr [inp.mode, inp.h, inp.X.length, inp.d, d'] *
        Assn.list (inp.cfgPtr + 5) [m, t, eMax, pVal, qVal] =
        rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d := rfl
    rw [hcfg', hstArr', hwork']
    refine Assn.le_iSup_of st' ?_
    rw [pure_eq_one_pa (⟨rfl, rfl, hinv'⟩ : _ = _ ∧ hpEnd = st'.curHp ∧ _), one_mul]
    calc Assn.gc * (rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
            Assn.list inp.gPtr inp.G.encode * rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
            rocPostStateArrays inp.G.n inp.hpLoop k st' * rocPostLoopWork inp.out baseCur (inp.idx + 1) st' *
            Assn.free hpEnd (stepBud - (S.length + 6 + tailSp + bagBud) - rcBud + remNext + inp.tailR))
        ≤ Assn.gc * (rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
            Assn.list inp.gPtr inp.G.encode * rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
            rocPostStateArrays inp.G.n inp.hpLoop k st' * rocPostLoopWork inp.out baseCur (inp.idx + 1) st' *
            (Assn.free hpEnd (remNext + inp.tailR) * Assn.gc)) :=
          Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl hdrop_free)
      _ = Assn.list inp.gPtr inp.G.encode * rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
            rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
            rocPostStateArrays inp.G.n inp.hpLoop k st' * rocPostLoopWork inp.out baseCur (inp.idx + 1) st' *
            Assn.free st'.curHp (remNext + inp.tailR) * (Assn.gc * Assn.gc) := by dsimp only [st']; ac_rfl
      _ ≤ _ := by rw [Assn.gc_mul_gc]
  · have htag1 : tag = 1 := by wr_omega
    subst htag1
    have hKh_J : (completeGraph inp.h).HasMinor J := by
      rcases hbag_out with ⟨h0, _⟩ | ⟨_, _, hKh⟩
      · wr_omega
      · exact hKh
    have hKh_G : (completeGraph inp.h).HasMinor inp.G := hKh_u hKh_J
    have hhpEnd_eq : hpEnd = hp2 := by simpa using hrc_c
    let st' : RocPostLoopState :=
      ⟨hpEnd, 1, inp.st.lastTblPtr, inp.st.lastTblLen, inp.st.allHPtrs,
        inp.st.descPtrs.set u descPtr, inp.st.recs⟩
    have hinv' : RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur inp.maxCur (inp.idx + 1) st' := by
      have hhp1_l : hp1_v = inp.st.curHp + S.length + 6 + tailSp := by
        unfold tailSp rocBagAssembleStageTailSpace rocBagAllocChSpace
        dsimp only [hp1_v, jPtr, sRenPtr, st2, chGPtrArr, basePtr, scValPtr, scOffPtr, descPtr]; wr_omega
      have hhp2_le' : hp2 ≤ hp1_v + bagBud := hhp2_l
      have htbl_lo'' : hp1_v + 3 ≤ tblPtr := htbl_lo'
      have hrem_sp : inp.st.curHp + stepBud + remNext ≤ inp.maxCur := by
        have := hinv.2.2.2.1
        rw [rocPostRemBud_step eBound C_tg T_bag inp.out inp.h inp.d inp.idx hidx] at this
        dsimp only [stepBud, remNext, u, k] at *; wr_omega
      refine ⟨by wr_omega, Or.inr rfl, by dsimp only [st']; wr_omega, by dsimp only [st']; wr_omega, hallLen, by simp [st', hdpLen],
        fun h => by simp [st'] at h, fun _ => hKh_G⟩
    have hwork_clq :
        rocPostLoopWork inp.out baseCur inp.idx inp.st *
        Assn.list inp.st.curHp S *
        Assn.list descPtr descList *
        paOpaque (Assn.adj scOffPtr scValPtr C.length (fun i => (chSeps.getD i []).map B.idxOf) *
          Assn.list basePtr (rocChBases B.length chSeps chGraphs) *
          Assn.list chGPtrArr chGPtrs * Assn.block st2 2) *
        Assn.list sRenPtr (S.map fun v => B.idxOf v) *
        Assn.list jPtr J.encode *
        Assn.block hp1_v (tblPtr - hp1_v) *
        Assn.list tblPtr tbl *
        Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) *
        (if 1 = 0 ∧ u ≠ inp.out.r.1 then
          Assn.block hp2 (hPtr - hp2) * Assn.list hPtr H.encode *
          Assn.block (hPtr + H.encode.length) (hpEnd - (hPtr + H.encode.length))
         else (1 : Assn)) ≤
        rocPostLoopWork inp.out baseCur (inp.idx + 1) st' := by
      have hd_eq : descList =
          [B.length, inp.out.bvPtr + start (bagFun inp.out.D) u,
            OE.length, inp.out.oeVal + start oef u, S.length, inp.st.curHp,
            C.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, 0] := by
        simp [descList, tblPtr_v]
      rw [hd_eq]
      have h1 := rocPostActiveBag_tag1_blk inp.out (baseCur := baseCur) (hp1 := hp1_v)
        (hp2 := hp2) (hpEnd := hpEnd) (tblPtr := tblPtr) (hPtr := hPtr) (tbl := tbl) (H := H)
        hfl0 hinv rfl htbl_lo' htbl_hi' hhpEnd_eq
      simpa only [mul_assoc] using h1
    have hstArr' :
        Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
        Assn.list (inp.hpLoop + inp.G.n)
          (if 1 = 0 ∧ u ≠ inp.out.r.1 then inp.st.allHPtrs.set u hPtr else inp.st.allHPtrs) *
        Assn.list (inp.hpLoop + inp.G.n + k) (inp.st.descPtrs.set u descPtr) *
        Assn.list (inp.hpLoop + inp.G.n + k + k)
          (if 1 = 0 then [0, tblPtr, tbl.length] else [1, inp.st.lastTblPtr, inp.st.lastTblLen]) =
        rocPostStateArrays inp.G.n inp.hpLoop k st' := by
      unfold rocPostStateArrays; dsimp only [st']; simp
    have hcfg' :
        Assn.list inp.cfgPtr [inp.mode, inp.h, inp.X.length, inp.d, d'] *
        Assn.list (inp.cfgPtr + 5) [m, t, eMax, pVal, qVal] =
        rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d := rfl
    rw [hcfg', hstArr']
    refine Assn.le_iSup_of st' ?_
    rw [pure_eq_one_pa (⟨rfl, rfl, hinv'⟩ : _ = _ ∧ hpEnd = st'.curHp ∧ _), one_mul]
    calc Assn.gc * (rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
            Assn.list inp.gPtr inp.G.encode * rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
            rocPostStateArrays inp.G.n inp.hpLoop k st' * _ *
            Assn.free hpEnd (stepBud - (S.length + 6 + tailSp + bagBud) - rcBud + remNext + inp.tailR))
        ≤ Assn.gc * (rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
            Assn.list inp.gPtr inp.G.encode * rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
            rocPostStateArrays inp.G.n inp.hpLoop k st' * rocPostLoopWork inp.out baseCur (inp.idx + 1) st' *
            (Assn.free hpEnd (remNext + inp.tailR) * Assn.gc)) :=
          Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hwork_clq) hdrop_free)
      _ = Assn.list inp.gPtr inp.G.encode * rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
            rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
            rocPostStateArrays inp.G.n inp.hpLoop k st' * rocPostLoopWork inp.out baseCur (inp.idx + 1) st' *
            Assn.free st'.curHp (remNext + inp.tailR) * (Assn.gc * Assn.gc) := by dsimp only [st']; ac_rfl
      _ ≤ _ := by rw [Assn.gc_mul_gc]

private theorem rocPostActiveBag_meets {w : ℕ} {p : Program} {f prepABP runCP : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (rocPostActiveBag prepABP runCP))
    (hprep : Meets w p prepABP (rocPostPrepABSpec w eBound C_tg T_bag))
    (hc : Meets w p runCP (rocPostRunCSpec w eBound C_tg)) :
    Meets w p f (rocPostActiveBagSpec w eBound C_tg T_bag) := by
  sep_enter inp with hmode01 hh2 hG hXnd hXlt hidx hfl0 hinv hhdr_bo hoe_tr
    hcfgW hgW htrW hmodeW hhW hpValW hd'W hmaxW hw13
  wr_set k := inp.out.D.k
  wr_set m := rowsOrCliqueM inp.h inp.X.length
  wr_set d' := rowsOrCliqueD' inp.d inp.h
  wr_set eMax := rocEMaxOf eBound m d'
  wr_set t := rowsOrCliqueT inp.h
  wr_set pVal := t * t * max m (eMax + 1)
  wr_set qVal := apexGridOrder inp.h pVal
  wr_set baseCur := inp.hpLoop + inp.G.n + k + k + 3
  wr_set postOrd := postorderList k inp.out.dist
  wr_set u := postOrd.getD inp.idx 0
  wr_set B := bagFun inp.out.D u
  wr_set oef := ownedEdgeIdsFun inp.G inp.out.dist inp.out.high
  wr_set OE := oef u
  wr_set sf := sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)
  wr_set S := sf u
  wr_set C := childrenFun inp.out.par inp.out.r.1 k u
  wr_set chSeps := C.map sf
  wr_set chGraphs := C.map fun c => (inp.st.recs c).H
  wr_set chGPtrs := C.map fun c => inp.st.allHPtrs.getD c 0
  wr_set J := rocAssembledGraph inp.G B OE chSeps chGraphs
  wr_set totSc := start (fun i => sf (C.getD i 0)) C.length
  wr_set stepBud := rocBagBudAt eBound C_tg T_bag inp.out inp.h inp.d u
  wr_set remNext := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d (inp.idx + 1)
  wr_set descPtr := inp.st.curHp + S.length
  wr_set scOffPtr := descPtr + 13
  wr_set scValPtr := scOffPtr + C.length + 1
  wr_set basePtr := scValPtr + totSc
  wr_set chGPtrArr := basePtr + C.length
  wr_set st2 := chGPtrArr + C.length
  wr_set sRenPtr := st2 + 2
  wr_set jPtr := sRenPtr + S.length
  wr_set hp1_v := jPtr + J.encode.length
  wr_set tailSp := rocBagAssembleStageTailSpace C.length totSc S.length J.encode.length
  wr_set bagBud := T_bag (inp.h, m, eMax, S.length, d') J.size
  obtain ⟨hu_lt, _, hC_info, hchGPtrs_eq, hchProps_all, _, hSsub, hSnd, _,
    _, _, hJval, _, hfol_u, hKh_u, _, hbud_ineq⟩ :=
    rocActiveBag_math hG hXnd hXlt hh2 inp.out hidx hinv hfl0
  have ⟨_, _, _, _, hallLen, hdpLen, _, _⟩ := hinv
  -- Step 1: `hp2 := prepABP(...)`
  have hprep_pre : RocPostPrepABPre w eBound C_tg T_bag inp :=
    ⟨hmode01, hh2, hG, hXnd, hXlt, hidx, hfl0, hinv, hhdr_bo, hoe_tr,
      hcfgW, hgW, htrW, hmodeW, hhW, hpValW, hd'W, hmaxW, hw13⟩
  sep_step from inp -- prepABP
  · have hbag_out : IsRocBagOutput inp.mode inp.h J (S.map fun v => B.idxOf v) d' tag tbl := ‹_›
    have hhp2_l : hp2 ≤ hp1_v + bagBud := ‹_›
    have htbl_hi' : tblPtr + tbl.length ≤ hp2 := ‹_›
    have htbl_lo' : hp1_v + 3 ≤ tblPtr := ‹_›
    have htag_cases : tag = 0 ∨ tag = 1 := ‹_›
    wr_set tblPtr_v := if tag = 0 then tblPtr else 0
    wr_set descList : List ℕ :=
      [B.length, inp.out.bvPtr + start (bagFun inp.out.D) u,
        OE.length, inp.out.oeVal + start oef u, S.length, inp.st.curHp,
        C.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, tblPtr_v]
    have hframe_un : rocPostPrepABFrame eBound inp tag tblPtr tbl.length =
        Assn.list inp.gPtr inp.G.encode *
        rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
        rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
        Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
        Assn.list (inp.hpLoop + inp.G.n) inp.st.allHPtrs *
        Assn.list (inp.hpLoop + inp.G.n + k) (inp.st.descPtrs.set u descPtr) *
        Assn.list (inp.hpLoop + inp.G.n + k + k)
          (if tag = 0 then [0, tblPtr, tbl.length] else [1, inp.st.lastTblPtr, inp.st.lastTblLen]) *
        rocPostLoopWork inp.out baseCur inp.idx inp.st := rfl
    have hout_un : rocPostPrepABOut eBound C_tg T_bag inp tag tblPtr hp2 tbl =
        Assn.list inp.st.curHp S *
        Assn.list descPtr descList *
        paOpaque (Assn.adj scOffPtr scValPtr C.length (fun i => (chSeps.getD i []).map B.idxOf) *
          Assn.list basePtr (rocChBases B.length chSeps chGraphs) *
          Assn.list chGPtrArr chGPtrs * Assn.block st2 2) *
        Assn.list sRenPtr (S.map fun v => B.idxOf v) *
        Assn.list jPtr J.encode *
        Assn.block hp1_v (tblPtr - hp1_v) *
        Assn.list tblPtr tbl *
        Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) *
        Assn.free hp2 (stepBud - (S.length + 6 + tailSp + bagBud) + remNext + inp.tailR) := rfl
    sep_apply hframe_un
    sep_apply hout_un
    -- Read `root := mem[hdrPtr + 1]` and `descPtr := mem[descPtrArr + u]`
    have hprep_hdr : rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out =
        Assn.list inp.hdrPtr [inp.out.D.k, inp.out.r.1, totalBagSize inp.out.D, inp.out.boPtr, inp.out.bvPtr] *
        paOpaque (Assn.list (inp.hdrPtr + 5) (rocPrepHdr1 inp.out) *
          Assn.list (inp.hdrPtr + 12) (rocPrepHdr2 inp.G inp.xPtr inp.X) *
          Assn.adj inp.out.boPtr inp.out.bvPtr k (bagFun inp.out.D) *
          Assn.adj inp.out.oeOff inp.out.oeVal k oef *
          Assn.adj inp.out.sepOff inp.out.sepVal k sf *
          Assn.adj inp.out.chOff inp.out.chVal k (childrenFun inp.out.par inp.out.r.1 k) *
          Assn.list inp.out.postPtr postOrd *
          rocPrepTreeBlocks inp.hdrPtr inp.hpTree inp.out) := by
      unfold rocPrepTreeAssn rocPrepHdr0; rw [← paOpaque_eq]; ac_rfl
    sep_apply hprep_hdr
    sep_step -- root := mem[hdrPtr + 1]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hroot
    subst root
    sep_apply hprep_hdr.symm
    have hu_set : u < (inp.st.descPtrs.set u descPtr).length := by
      simp only [List.length_set, hdpLen]; exact hu_lt
    sep_step -- descPtr := mem[descPtrArr + u]
    have hdp_e : descPtr_1 = descPtr := by
      rw [hdescPtr_1, List.getElem_set_self]
    subst hdp_e
    have htbl_le_bag : tbl.length ≤ bagBud := by wr_omega
    have hbud_actual : S.length + 6 + rocPostInitDescCost S.length +
        rocPostRunABBud T_bag inp.h m eMax d' B.length OE.length S.length C.length totSc
          (rocChEdgeSum chGraphs C.length) J.encode.length J.size +
        rocPostRunCBud C_tg S.length d' J.n J.m tbl.length + 140 ≤ stepBud :=
      hbud_ineq tbl.length htbl_le_bag
    wr_set rcBud := rocPostRunCBud C_tg S.length d' J.n J.m tbl.length
    have hrc_map : rcBud = rocPostRunCBud C_tg (S.map fun v => B.idxOf v).length d' J.n J.m tbl.length := by
      simp [rcBud]
    have hrcBud_le : rcBud ≤ stepBud - (S.length + 6 + tailSp + bagBud) := by
      unfold rocPostRunABBud at hbud_actual
      have : tailSp = rocBagAssembleStageTailSpace C.length totSc S.length J.encode.length := rfl
      have : bagBud = T_bag (inp.h, m, eMax, S.length, d') J.size := rfl
      have : rcBud = rocPostRunCBud C_tg S.length d' J.n J.m tbl.length := rfl
      wr_omega
    have hcfg_un : rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d =
        Assn.list inp.cfgPtr [inp.mode, inp.h, inp.X.length, inp.d, d'] *
        Assn.list (inp.cfgPtr + 5) [m, t, eMax, pVal, qVal] := rfl
    have hfree_c :
        Assn.free hp2 (stepBud - (S.length + 6 + tailSp + bagBud) + remNext + inp.tailR) =
        Assn.free hp2 (rocPostRunCBud C_tg (S.map fun v => B.idxOf v).length d' J.n J.m tbl.length +
          (stepBud - (S.length + 6 + tailSp + bagBud) - rcBud + remNext + inp.tailR)) :=
      congrArg (Assn.free hp2) (by rw [← hrc_map]; wr_omega)
    have hkeep_op :
        Assn.list (inp.cfgPtr + 5) [m, t, eMax, pVal, qVal] *
        Assn.list inp.gPtr inp.G.encode *
        rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
        Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
        Assn.list (inp.hpLoop + inp.G.n + k) (inp.st.descPtrs.set u descPtr) *
        rocPostLoopWork inp.out baseCur inp.idx inp.st *
        Assn.list inp.st.curHp S *
        Assn.block hp1_v (tblPtr - hp1_v) *
        Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length)) =
        paOpaque (Assn.list (inp.cfgPtr + 5) [m, t, eMax, pVal, qVal] *
          Assn.list inp.gPtr inp.G.encode *
          rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out *
          Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
          Assn.list (inp.hpLoop + inp.G.n + k) (inp.st.descPtrs.set u descPtr) *
          rocPostLoopWork inp.out baseCur inp.idx inp.st *
          Assn.list inp.st.curHp S *
          Assn.block hp1_v (tblPtr - hp1_v) *
          Assn.block (tblPtr + tbl.length) (hp2 - (tblPtr + tbl.length))) := paOpaque_eq _
    sep_apply hcfg_un
    sep_apply hfree_c
    sep_apply hkeep_op
    have hSren_nd : (S.map fun v => B.idxOf v).Nodup := by
      refine hSnd.map_on fun x hx y hy hEq => ?_
      have h1 := getD_idxOf_of_mem (hSsub x hx)
      rw [hEq, getD_idxOf_of_mem (hSsub y hy)] at h1; exact h1.symm
    have hSren_lt : ∀ v ∈ S.map fun x => B.idxOf x, v < J.n := fun v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hSsub x hx)) (rocAssembledGraph_n_ge _ _ _ _ _)
    -- Step 2: `hpEnd := runCP(...)`
    have hsp_le : S.length + 6 + tailSp + bagBud ≤ stepBud := by
      unfold rocPostRunABBud at hbud_actual
      have : tailSp = rocBagAssembleStageTailSpace C.length totSc S.length J.encode.length := rfl
      have : bagBud = T_bag (inp.h, m, eMax, S.length, d') J.size := rfl
      wr_omega
    have hrc_pre : RocPostRunCPre w C_tg ⟨inp.mode, inp.h, inp.X.length, inp.d, d', u, inp.out.r.1, k,
        J, S.map fun v => B.idxOf v, hSren_nd, tag, tbl, descList, inp.st.allHPtrs,
        inp.cfgPtr, descPtr, sRenPtr, jPtr, inp.hpLoop + inp.G.n + k + k, tblPtr,
        inp.st.lastTblPtr, inp.st.lastTblLen, inp.hpLoop + inp.G.n, hp2,
        stepBud - (S.length + 6 + tailSp + bagBud) - rcBud + remNext + inp.tailR⟩ := by
      have hhp1_l : hp1_v = inp.st.curHp + S.length + 6 + tailSp := by
        unfold tailSp rocBagAssembleStageTailSpace rocBagAllocChSpace
        dsimp only [hp1_v, jPtr, sRenPtr, st2, chGPtrArr, basePtr, scValPtr, scOffPtr, descPtr]; wr_omega
      have hrem_sp : inp.st.curHp + stepBud + remNext ≤ inp.maxCur := by
        have := hinv.2.2.2.1
        rw [rocPostRemBud_step eBound C_tg T_bag inp.out inp.h inp.d inp.idx hidx] at this
        dsimp only [stepBud, remNext, u, postOrd, k] at *; wr_omega
      have hbase_le : baseCur ≤ inp.st.curHp := hinv.2.2.1
      have hhp1_max : hp1_v + bagBud + remNext ≤ inp.maxCur := by wr_omega
      have hhp2_max : hp2 + (stepBud - (S.length + 6 + tailSp + bagBud)) + remNext ≤ inp.maxCur := by wr_omega
      have hcfg5W : inp.cfgPtr + 5 < 2 ^ w := by wr_omega
      have hbaseW : inp.hpLoop + inp.G.n + k + k + 3 ≤ inp.maxCur := by
        dsimp only [baseCur] at hbase_le; wr_omega
      have hdesc13W : descPtr + 13 ≤ hp1_v := by
        dsimp only [hp1_v, jPtr, sRenPtr, st2, chGPtrArr, basePtr, scValPtr, scOffPtr, descPtr]; wr_omega
      have hsRenW : sRenPtr + S.length ≤ hp1_v := by
        dsimp only [hp1_v, jPtr, sRenPtr]; wr_omega
      have hjW : jPtr + J.encode.length = hp1_v := rfl
      dsimp only [RocPostRunCPre]
      refine ⟨hmode01, htag_cases, hu_lt, hallLen, hJval, hSren_lt,
        fun h0 => by
          rcases hbag_out with ⟨_, hq⟩ | ⟨ht1, _⟩
          · exact hq
          · wr_omega,
        by simp [descList],
        by simp [descList],
        by simp [descList],
        by simp [jPtr, sRenPtr],
        hcfg5W,
        by wr_omega,
        by simp only [List.length_map]; wr_omega,
        by wr_omega,
        by wr_omega,
        by wr_omega,
        by wr_omega,
        by rw [← hrc_map]; wr_omega,
        hw13⟩
    sep_step from ⟨inp.mode, inp.h, inp.X.length, inp.d, d', u, inp.out.r.1, k,
      J, S.map fun v => B.idxOf v, hSren_nd, tag, tbl, descList, inp.st.allHPtrs,
      inp.cfgPtr, descPtr, sRenPtr, jPtr, inp.hpLoop + inp.G.n + k + k, tblPtr,
      inp.st.lastTblPtr, inp.st.lastTblLen, inp.hpLoop + inp.G.n, hp2,
      stepBud - (S.length + 6 + tailSp + bagBud) - rcBud + remNext + inp.tailR⟩ -- runCP
    · have hrc_c : if tag = 0 ∧ u ≠ inp.out.r.1 then
          let Sren := S.map fun v => B.idxOf v
          hp2 ≤ hPtr ∧ hPtr + H.encode.length ≤ hpEnd ∧
          hpEnd ≤ hp2 + rocPostRunCBud C_tg Sren.length d' J.n J.m tbl.length ∧
          H.IsSimple ∧ Sren.length ≤ H.n ∧ H.n ≤ eBound (Sren.length, d') ∧
          (∀ i < Sren.length, ∀ j < Sren.length, H.adj.Adj i j ↔ J.adj.Adj (Sren.getD i 0) (Sren.getD j 0)) ∧
          folioVia H Sren.toFinset (fun v => Sren.idxOf v) (injOn_idxOf_toFinset hSren_nd) d' =
            folio J Sren.toFinset d'
          else hpEnd = hp2 := ‹_›
      refine SE.ret (EvalsTo.reg _) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocPostActiveBagSpec, Expr.size]
      rw [show [inp.cfgPtr, inp.hdrPtr, inp.gPtr, u, inp.st.curHp,
        inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k,
        hp2, inp.out.r.1, descPtr, hpEnd].getD 12 0 = hpEnd from rfl]
      refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
        rw [← hrc_map]
        dsimp only [stepBud, rcBud, u, postOrd, k, S, B, OE, oef, sf, C, chSeps, chGraphs, J, totSc, m, d', eMax] at hbud_actual ⊢
        wr_omega)) le_rfl).trans ?_
      simp only [List.prod_cons, List.prod_nil, mul_one]
      rw [rocActiveBag_11_re]
      exact rocPostActiveBag_finish inp tag tblPtr hp2 hPtr hpEnd tbl H
        hG hXnd hXlt hh2 hidx hfl0 hinv htag_cases htbl_lo' htbl_hi' hhp2_l hbag_out hSren_nd hrc_c

private lemma rocStep_re_clq (C A1 A2 A3 A4 A5 A6 : Assn) :
    C * (A1 * (A2 * (A3 * (A4 * (A5 * A6))))) = A1 * A2 * A4 * A5 * A3 * A6 * C := by ac_rfl

theorem rocPostorderStep_meets {w : ℕ} {p : Program} {f activeBagP : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (rocPostorderStep activeBagP))
    (hact : Meets w p activeBagP (rocPostActiveBagSpec w eBound C_tg T_bag)) :
    Meets w p f (rocPostorderStepSpec w eBound C_tg T_bag) := by
  sep_enter inp with hmode01 hh2 hG hXnd hXlt hidx hinv hhdr_bo hoe_tr
    hcfgW hgW htrW hmodeW hhW hpValW hd'W hmaxW hw13
  wr_set k := inp.out.D.k
  wr_set baseCur := inp.hpLoop + inp.G.n + k + k + 3
  wr_set postOrd := postorderList k inp.out.dist
  wr_set u := postOrd.getD inp.idx 0
  wr_set stepBud := rocBagBudAt eBound C_tg T_bag inp.out inp.h inp.d u
  wr_set remBud := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d inp.idx
  wr_set remNext := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d (inp.idx + 1)
  have hrem_split : remBud = stepBud + remNext :=
    rocPostRemBud_step eBound C_tg T_bag inp.out inp.h inp.d inp.idx hidx
  have hpo_len : postOrd.length = k := postorderList_length (Fin.pos inp.out.r) inp.out.dist
  have hstArr_un : rocPostStateArrays inp.G.n inp.hpLoop k inp.st =
      Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
      Assn.list (inp.hpLoop + inp.G.n) inp.st.allHPtrs *
      Assn.list (inp.hpLoop + inp.G.n + k) inp.st.descPtrs *
      Assn.list (inp.hpLoop + inp.G.n + k + k) [inp.st.flag, inp.st.lastTblPtr, inp.st.lastTblLen] := rfl
  have hkeep_op :
      Assn.list inp.gPtr inp.G.encode *
      rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
      rocPostLoopWork inp.out baseCur inp.idx inp.st =
      paOpaque (Assn.list inp.gPtr inp.G.encode *
        rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d *
        rocPostLoopWork inp.out baseCur inp.idx inp.st) := paOpaque_eq _
  sep_apply hkeep_op
  sep_apply hstArr_un
  sep_step -- flag := mem[statePtr]
  simp only [List.getElem_cons_zero] at hflag
  subst flag
  sep_apply hstArr_un.symm
  sep_step with hfl0 -- if flag == 0
  · -- Active branch (`flag = 0`): load `postPtr`, `u = postOrd[idx]`, call `activeBagP`
    have hprep_un : rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out =
        Assn.list (inp.hdrPtr + 5) [inp.out.oeOff, inp.out.oeVal, inp.out.sepOff, inp.out.sepVal,
          inp.out.chOff, inp.out.chVal, inp.out.postPtr] *
        Assn.list inp.out.postPtr postOrd *
        paOpaque (Assn.list inp.hdrPtr (rocPrepHdr0 inp.out) *
          Assn.list (inp.hdrPtr + 12) (rocPrepHdr2 inp.G inp.xPtr inp.X) *
          Assn.adj inp.out.boPtr inp.out.bvPtr k (bagFun inp.out.D) *
          Assn.adj inp.out.oeOff inp.out.oeVal k (ownedEdgeIdsFun inp.G inp.out.dist inp.out.high) *
          Assn.adj inp.out.sepOff inp.out.sepVal k (sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)) *
          Assn.adj inp.out.chOff inp.out.chVal k (childrenFun inp.out.par inp.out.r.1 k) *
          rocPrepTreeBlocks inp.hdrPtr inp.hpTree inp.out) := by
      unfold rocPrepTreeAssn rocPrepHdr1; rw [← paOpaque_eq]; ac_rfl
    sep_apply hprep_un
    sep_step -- postPtr := mem[hdrPtr + 11]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpostPtr
    subst postPtr
    sep_step -- u := mem[postPtr + idx]
    have hu_eq : u_1 = u := by
      dsimp only [u]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hu_1
    subst hu_eq
    sep_apply hprep_un.symm
    sep_apply hkeep_op.symm
    sep_step from inp -- nextHp := activeBagP(...)
    refine SE.ret (EvalsTo.reg _) rfl rfl ?_
    dsimp only [argRegs, Outcome.value, rocPostorderStepSpec, Expr.size]
    rw [show [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.idx, inp.st.curHp,
      inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k,
      inp.st.flag, inp.out.postPtr, u, st'.curHp].getD 12 0 = st'.curHp from rfl]
    rw [Assn.iSup_mul]
    refine Assn.le_iSup_of st' ?_
    rw [pure_eq_one_pa (⟨rfl, rfl, ‹_›⟩ :
        [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.idx, inp.st.curHp,
          inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k] =
        [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.idx, inp.st.curHp,
          inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + inp.out.D.k, inp.hpLoop, inp.hpLoop + inp.G.n + inp.out.D.k + inp.out.D.k] ∧
        st'.curHp = st'.curHp ∧
        RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur inp.maxCur (inp.idx + 1) st'), one_mul]
    refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
      dsimp only [stepBud, u, postOrd, k] at *; wr_omega)) le_rfl).trans (le_of_eq ?_)
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact rocActiveBag_re _ _ _ _ _ _ _
  · -- Early-exit branch (`flag ≠ 0`, i.e., `flag = 1`): drop `stepBud` free words and return `curHp`
    have hfl_ne : inp.st.flag ≠ 0 := hfl0
    have hfl1 : inp.st.flag = 1 := by
      rcases hinv.2.1 with h0 | h1
      · exact absurd h0 hfl_ne
      · exact h1
    have hdrop : Assn.free inp.st.curHp (remBud + inp.tailR) ≤
        Assn.free inp.st.curHp (remNext + inp.tailR) * Assn.gc := by
      rw [hrem_split, show stepBud + remNext + inp.tailR = (remNext + inp.tailR) + stepBud by wr_omega,
        Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
    sep_apply hdrop
    sep_apply hkeep_op.symm
    have hwork_eq : rocPostLoopWork inp.out baseCur inp.idx inp.st =
        rocPostLoopWork inp.out baseCur (inp.idx + 1) inp.st := by
      rw [rocPostLoopWork_eq_clique inp.out baseCur inp.idx inp.st hfl_ne,
          rocPostLoopWork_eq_clique inp.out baseCur (inp.idx + 1) inp.st hfl_ne]
    sep_apply hwork_eq
    have hinv' : RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur inp.maxCur (inp.idx + 1) inp.st := by
      obtain ⟨_, h01, hbc, hcm, hall, hdp, _, hclq⟩ := hinv
      refine ⟨by wr_omega, h01, hbc, by wr_omega, hall, hdp, fun h0 => absurd h0 hfl_ne, hclq⟩
    refine SE.ret (EvalsTo.reg _) rfl rfl ?_
    dsimp only [argRegs, Outcome.value, rocPostorderStepSpec, Expr.size]
    rw [show [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.idx, inp.st.curHp,
      inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k,
      inp.st.flag, 0, 0, 0].getD 4 0 = inp.st.curHp from rfl]
    rw [Assn.iSup_mul]
    refine Assn.le_iSup_of inp.st ?_
    rw [pure_eq_one_pa (⟨rfl, rfl, hinv'⟩ :
        [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.idx, inp.st.curHp,
          inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + k, inp.hpLoop, inp.hpLoop + inp.G.n + k + k] =
        [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.idx, inp.st.curHp,
          inp.hpLoop + inp.G.n, inp.hpLoop + inp.G.n + inp.out.D.k, inp.hpLoop, inp.hpLoop + inp.G.n + inp.out.D.k + inp.out.D.k] ∧
        inp.st.curHp = inp.st.curHp ∧
        RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur inp.maxCur (inp.idx + 1) inp.st), one_mul]
    refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
      dsimp only [stepBud, u, postOrd, k] at *; wr_omega)) le_rfl).trans (le_of_eq ?_)
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact rocStep_re_clq _ _ _ _ _ _ _

theorem rocPostorderLoop_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (rocPostorderLoop stepP))
    (hstep : Meets w p stepP (rocPostorderStepSpec w eBound C_tg T_bag)) :
    Meets w p f (rocPostorderLoopSpec w C_lean C'_lean eBound C_tg T_bag) := by
  sep_enter inp with hmode01 hh2 hG hXnd hXlt hk_le hb_le hhdr_bo hoe_tr
    hcfgW hgW htrW hmodeW hhW hpValW hd'W hloopW hw13
  wr_set k := inp.out.D.k
  wr_set bud := rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (inp.h, inp.X.length, inp.d) inp.G.size
  wr_set allH := inp.hpLoop + inp.G.n
  wr_set descA := allH + k
  wr_set stP := descA + k
  wr_set baseCur := stP + 3
  wr_set rem0 := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d 0
  have hbud_ge := rocPostRemBud_zero_le_loopBud (C_lean := C_lean) (C'_lean := C'_lean)
    (eBound := eBound) (C_tg := C_tg) (T_bag := T_bag) (d := inp.d) hG hXnd inp.out hk_le hb_le
  wr_set slack := bud - (inp.G.n + k + k + 3 + rem0)
  have hfree_split : Assn.free inp.hpLoop (bud + inp.r) =
      rocPostStateArrays inp.G.n inp.hpLoop k
        ⟨baseCur, 0, 0, 0, List.replicate k 0, List.replicate k 0, fun _ => RocBagRec.empty⟩ *
      Assn.free baseCur (rem0 + (slack + inp.r)) := by
    have hsp : bud + inp.r = inp.G.n + (k + (k + (3 + (rem0 + (slack + inp.r))))) := by
      dsimp only [slack, rem0, k]; wr_omega
    rw [hsp, Assn.free_add' inp.hpLoop inp.G.n _,
      Assn.free_add' (inp.hpLoop + inp.G.n) k _,
      Assn.free_add' (inp.hpLoop + inp.G.n + k) k _,
      Assn.free_add' (inp.hpLoop + inp.G.n + k + k) 3 _]
    unfold rocPostStateArrays
    change Assn.list inp.hpLoop (List.replicate inp.G.n 0) *
      (Assn.list (inp.hpLoop + inp.G.n) (List.replicate k 0) *
        (Assn.list (inp.hpLoop + inp.G.n + k) (List.replicate k 0) *
          (Assn.list (inp.hpLoop + inp.G.n + k + k) [0, 0, 0] *
            Assn.free (inp.hpLoop + inp.G.n + k + k + 3) (rem0 + (slack + inp.r))))) = _
    have hbc_e : inp.hpLoop + inp.G.n + k + k + 3 = baseCur := rfl
    rw [hbc_e]; ac_rfl
  -- Read `k` and `n` from `rocPrepTreeAssn`
  have hprep_hdr : rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out =
      Assn.list inp.hdrPtr [inp.out.D.k, inp.out.r.1, totalBagSize inp.out.D, inp.out.boPtr, inp.out.bvPtr] *
      Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] *
      paOpaque (Assn.list (inp.hdrPtr + 5) (rocPrepHdr1 inp.out) *
        Assn.adj inp.out.boPtr inp.out.bvPtr k (bagFun inp.out.D) *
        Assn.adj inp.out.oeOff inp.out.oeVal k (ownedEdgeIdsFun inp.G inp.out.dist inp.out.high) *
        Assn.adj inp.out.sepOff inp.out.sepVal k (sepFun inp.X inp.out.r.1 inp.out.high (bagFun inp.out.D)) *
        Assn.adj inp.out.chOff inp.out.chVal k (childrenFun inp.out.par inp.out.r.1 k) *
        Assn.list inp.out.postPtr (postorderList k inp.out.dist) *
        rocPrepTreeBlocks inp.hdrPtr inp.hpTree inp.out) := by
    unfold rocPrepTreeAssn rocPrepHdr0 rocPrepHdr2; rw [← paOpaque_eq]; ac_rfl
  sep_apply hprep_hdr
  sep_step -- k := mem[hdrPtr]
  sep_step -- n := mem[hdrPtr + 12]
  simp only [List.getElem_cons_zero] at hk_1 hn
  subst k_1 n
  sep_apply hprep_hdr.symm
  sep_step -- posBuf := hpLoop
  sep_step -- allHPtrs := posBuf + n
  sep_step -- descPtrArr := allHPtrs + k
  sep_step -- statePtr := descPtrArr + k
  sep_step -- curHp := statePtr + 3
  subst allHPtrs descPtrArr statePtr
  sep_apply hfree_split
  let st0 : RocPostLoopState :=
    ⟨baseCur, 0, 0, 0, List.replicate k 0, List.replicate k 0, fun _ => RocBagRec.empty⟩
  have hwork0 : Assn.free baseCur (rem0 + (slack + inp.r)) =
      rocPostLoopWork inp.out baseCur 0 st0 * Assn.free baseCur (rem0 + (slack + inp.r)) := by
    rw [rocPostLoopWork_zero inp.out baseCur st0 rfl, one_mul]
  sep_apply hwork0
  -- Loop `for idx in 0 .. k` calling `stepP`
  sep_for (fun idx (st : RocPostLoopState) =>
    let remIdx := rocPostRemBud eBound C_tg T_bag inp.out inp.h inp.d idx
    ⟨[inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.hpLoop, k, inp.G.n, inp.hpLoop, allH, descA, stP, st.curHp, idx],
     RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur (baseCur + rem0) idx st,
     (remIdx + 170 * (k - idx) + 80 : ℤ),
     [Assn.list inp.gPtr inp.G.encode,
      rocCfgAssn eBound inp.cfgPtr inp.mode inp.h inp.X.length inp.d,
      rocPrepTreeAssn inp.hdrPtr inp.hpTree inp.xPtr inp.out,
      rocPostStateArrays inp.G.n inp.hpLoop k st,
      rocPostLoopWork inp.out baseCur idx st,
      Assn.free st.curHp (remIdx + (slack + inp.r))]⟩) with st
  · -- Loop body: call `stepP`
    have hrem_st := rocPostRemBud_step eBound C_tg T_bag inp.out inp.h inp.d idx hhi
    sep_step from ⟨inp.mode, inp.h, inp.d, inp.G, inp.X, inp.out, inp.cfgPtr, inp.hdrPtr,
      inp.hpTree, inp.gPtr, inp.xPtr, inp.hpLoop, baseCur + rem0, idx, st, slack + inp.r⟩ -- stepP
  · -- Post-loop (`idx = k`)
    rw [rocPostRemBud_end] at *
    have hdrop : Assn.free st.curHp (0 + (slack + inp.r)) ≤ Assn.free st.curHp inp.r * Assn.gc := by
      rw [Nat.zero_add, Nat.add_comm slack inp.r, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
    sep_apply hdrop
    refine SE.ret (EvalsTo.reg _) rfl rfl ?_
    dsimp only [argRegs, Outcome.value, rocPostorderLoopSpec, Expr.size]
    rw [show [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.hpLoop, k, inp.G.n, inp.hpLoop, allH, descA, stP,
      st.curHp, k].getD 10 0 = st.curHp from rfl]
    rw [Assn.iSup_mul]
    refine Assn.le_iSup_of st ?_
    have hbc_le : baseCur ≤ st.curHp := hinv.2.2.1
    have hcur_le : st.curHp ≤ inp.hpLoop + bud := by
      have := hinv.2.2.2.1; rw [rocPostRemBud_end] at this
      dsimp only [baseCur, stP, descA, allH, rem0, k] at this hbud_ge ⊢; wr_omega
    have hinv_bud : RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur (inp.hpLoop + bud) k st := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv
      refine ⟨h1, h2, h3, ?_, h5, h6, h7, h8⟩
      rw [rocPostRemBud_end] at h4 ⊢
      dsimp only [baseCur, stP, descA, allH, rem0, k] at h4 hbud_ge ⊢; wr_omega
    rw [pure_eq_one_pa (⟨rfl, rfl, hbc_le, hcur_le, hinv_bud⟩ :
        [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.hpLoop] = [inp.cfgPtr, inp.hdrPtr, inp.gPtr, inp.hpLoop] ∧
        st.curHp = st.curHp ∧ baseCur ≤ st.curHp ∧ st.curHp ≤ inp.hpLoop + bud ∧
        RocPostLoopInv eBound C_tg T_bag inp.out inp.mode inp.h inp.d baseCur (inp.hpLoop + bud) k st), one_mul]
    refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) le_rfl).trans (le_of_eq ?_)
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact rocActiveBag_re _ _ _ _ _ _ _
  · -- Loop entry (`idx = 0`): invariant at 0
    refine ⟨Nat.zero_le _, Or.inl rfl, le_rfl, le_rfl,
      by simp [k], by simp [k], fun _ => ⟨fun j hj => by wr_omega, fun _ => rfl, fun h => by wr_omega⟩,
      fun h => by simp at h⟩

/-! ## Section 5: Linkable module `rocPostorderAlgoTopMod` -/

/-- Deterministic `Module String` bundling `rocPostInitDesc`, `rocPostRunAB`, `rocPostRunC`,
`rocPostPrepAB`, `rocPostActiveBag`, `rocPostorderStep`, and `rocPostorderLoop`. -/
def rocPostorderAlgoTopMod : Module String := ⟨[
  ("rocPostInitDesc", fun idx => rocPostInitDesc (idx "copy") (idx "rocStore6")),
  ("rocPostRunAB", fun idx => rocPostRunAB (idx "rocBagAssembleStage") (idx "rocBagProcessStage")),
  ("rocPostRunC", fun idx => rocPostRunC (idx "rocBagSendUpStage")),
  ("rocPostChildRunAB", fun idx => rocPostChildRunAB (idx "rocPostRunAB")),
  ("rocPostPrepAB", fun idx => rocPostPrepAB (idx "rocPostInitDesc") (idx "rocPostChildRunAB")),
  ("rocPostActiveBag", fun idx => rocPostActiveBag (idx "rocPostPrepAB") (idx "rocPostRunC")),
  ("rocPostorderStep", fun idx => rocPostorderStep (idx "rocPostActiveBag")),
  ("rocPostorderLoop", fun idx => rocPostorderLoop (idx "rocPostorderStep"))
]⟩

theorem rocPostorderAlgoTopMod_noRand : rocPostorderAlgoTopMod.NoRand := by
  unfold rocPostorderAlgoTopMod; wram_no_rand

/-- End-to-end `Meets` theorem for `rocPostorderAlgoTopMod`: links all 8 internal procedures to
deliver `rocPostorderLoopSpec` for `"rocPostorderLoop"`. -/
theorem rocPostorderAlgoTopMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    (hpl : rocPostorderAlgoTopMod.Placed p idx)
    (hcopy : Meets w p (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hst6 : Meets w p (idx "rocStore6") ((rocStore6Spec w).withCost fun _ _ => 55))
    (hasm : Meets w p (idx "rocBagAssembleStage") (rocBagAssembleStageSpec w))
    (hproc : Meets w p (idx "rocBagProcessStage") (rocBagProcessStageSpec w T_bag))
    (hsu : Meets w p (idx "rocBagSendUpStage") (rocBagSendUpStageSpec w eBound C_tg)) :
    Meets w p (idx "rocPostorderLoop")
      (rocPostorderLoopSpec w C_lean C'_lean eBound C_tg T_bag) := by
  have hinit := rocPostInitDesc_meets (w := w)
    (hpl.get (n := "rocPostInitDesc") (b := fun i => rocPostInitDesc (i "copy") (i "rocStore6"))
      (by first | mem_step | simp [rocPostorderAlgoTopMod])) hcopy hst6
  have hab := rocPostRunAB_meets (w := w)
    (hpl.get (n := "rocPostRunAB")
      (b := fun i => rocPostRunAB (i "rocBagAssembleStage") (i "rocBagProcessStage"))
      (by first | mem_step | simp [rocPostorderAlgoTopMod])) hasm hproc
  have hc := rocPostRunC_meets (w := w)
    (hpl.get (n := "rocPostRunC") (b := fun i => rocPostRunC (i "rocBagSendUpStage"))
      (by first | mem_step | simp [rocPostorderAlgoTopMod])) hsu
  have hcrab := rocPostChildRunAB_meets (w := w)
    (hpl.get (n := "rocPostChildRunAB") (b := fun i => rocPostChildRunAB (i "rocPostRunAB"))
      (by first | mem_step | simp [rocPostorderAlgoTopMod])) hab
  have hprep := rocPostPrepAB_meets (w := w) (eBound := eBound) (C_tg := C_tg)
    (hpl.get (n := "rocPostPrepAB")
      (b := fun i => rocPostPrepAB (i "rocPostInitDesc") (i "rocPostChildRunAB"))
      (by first | mem_step | simp [rocPostorderAlgoTopMod])) hinit hcrab
  have hact := rocPostActiveBag_meets (w := w)
    (hpl.get (n := "rocPostActiveBag")
      (b := fun i => rocPostActiveBag (i "rocPostPrepAB") (i "rocPostRunC"))
      (by first | mem_step | simp [rocPostorderAlgoTopMod])) hprep hc
  have hstep := rocPostorderStep_meets (w := w)
    (hpl.get (n := "rocPostorderStep") (b := fun i => rocPostorderStep (i "rocPostActiveBag"))
      (by first | mem_step | simp [rocPostorderAlgoTopMod])) hact
  exact rocPostorderLoop_meets (w := w)
    (hpl.get (n := "rocPostorderLoop") (b := fun i => rocPostorderLoop (i "rocPostorderStep"))
      (by first | mem_step | simp [rocPostorderAlgoTopMod])) hstep

end MinorDecomp

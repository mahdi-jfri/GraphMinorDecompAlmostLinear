module

public import MinorDecomp.Folio.RocTableOpsLiftMeta
public import MinorDecomp.Folio.RocTableOpsLiftScan
public import MinorDecomp.Folio.RocTableOpsLiftChild
public import MinorDecomp.Folio.TableQueryAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Cost Constants, Capacities, and Pure Helpers for `liftBagStep` (`RocTableOpsLiftCost`)

Provides the computable parameter factor `rocLiftBagConst`, Phase 1/2 scratch sizes, table-lookup
and witness-length cost bounds, and shared Word-RAM separation-logic helpers used across
`RocTableOpsLiftPhase1`, `RocTableOpsLiftPhase2`, and `RocTableOpsLiftMain`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Size of the contiguous Phase 1 scratch area at `scrBase` (`vOwner`, `eSup`, `eLocU`, `eLocV`,
`gBrOf`, `usedMark`, `usedList`, `trPairs`, `jnPairs`, `trCSR`, `jnCSR`, and 3 counter cells). -/
def rocPhase1ScrSize (jN jM deg : ℕ) : ℕ :=
  2 * jN + 9 * jM + 4 * deg + 5

/-- Parameter-only per-entry overhead bound for `tableLookupMaxPer a R V.tbl` (excluding the
`50 * tblLen` witness-copy term). -/
def rocTableLookupBasePer (a d' : ℕ) : ℕ :=
  let K := a + d'
  let K2 := K * K
  (20 * K2 + 80 * K2 + 100) * 2 +
  (20 * a + 50 * (K + a + 2) + 60 * K + 100) * 2 +
  20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
  3 * rmSkipEncListsCost K +
  2 * indexEncListsCost K + 120 * K + K2 * (80 * K2 + 90) + 1500

/-- Computable space + time factor `C_lift (|S|, d', eMax)` for `liftBagStepSpec`. -/
def rocLiftBagConst (p : ℕ × ℕ × ℕ) : ℕ :=
  let a := p.1
  let d' := p.2.1
  let eMax := p.2.2
  let K := a + d'
  let rc := rocRowCountBound a d'
  (25 + rocOneTaskCap eMax + tableLookupScratch a K + rocPhase2ScrSize eMax) +
  (rc * (rocTableLookupBasePer a d' + 105 * K + 400) +
   rocChildPerBaseCost eMax + rocChildPerTrCost + rocChildPerJnCost eMax +
   35 * K + 5000)

private lemma primrec_rocTableLookupBasePer :
    Primrec (fun p : ℕ × ℕ => rocTableLookupBasePer p.1 p.2) := by
  have ha : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hd : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hK : Primrec (fun p : ℕ × ℕ => p.1 + p.2) := Primrec.nat_add.comp ha hd
  have hK2 : Primrec (fun p : ℕ × ℕ => (p.1 + p.2) * (p.1 + p.2)) := Primrec.nat_mul.comp hK hK
  have hKK : Primrec (fun p : ℕ × ℕ => (p.1 + p.2) ^ (p.1 + p.2)) := primrec_nat_pow.comp hK hK
  have hIso : Primrec (fun p : ℕ × ℕ =>
      isRowIsoPermCost p.1 (p.1 + p.2) + gfOdomNextCost (p.1 + p.2) + 50) := by
    refine (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 160) hK2)
          (Primrec.nat_mul.comp (Primrec.const 150) hK))
        (Primrec.nat_mul.comp (Primrec.const 60) ha))
      (Primrec.const 270)).of_eq fun ⟨a, d⟩ => ?_
    unfold isRowIsoPermCost gfOdomNextCost; ring
  have hlin : Primrec (fun p : ℕ × ℕ =>
      200 * ((p.1 + p.2) * (p.1 + p.2)) + 545 * (p.1 + p.2) + 140 * p.1 + 2400) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 200) hK2)
          (Primrec.nat_mul.comp (Primrec.const 545) hK))
        (Primrec.nat_mul.comp (Primrec.const 140) ha))
      (Primrec.const 2400)
  have hq : Primrec (fun p : ℕ × ℕ =>
      ((p.1 + p.2) * (p.1 + p.2)) * (80 * ((p.1 + p.2) * (p.1 + p.2)) + 90)) :=
    Primrec.nat_mul.comp hK2
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 80) hK2) (Primrec.const 90))
  refine (Primrec.nat_add.comp (Primrec.nat_add.comp hlin (Primrec.nat_mul.comp hKK hIso)) hq).of_eq
    fun ⟨a, d⟩ => ?_
  unfold rocTableLookupBasePer rmSkipEncListsCost indexEncListsCost; dsimp only; ring

private lemma primrec_rocLiftBagPoly :
    Primrec (fun p : ℕ × ℕ × ℕ =>
      (25 + rocOneTaskCap p.2.2 + tableLookupScratch p.1 (p.1 + p.2.1) + rocPhase2ScrSize p.2.2) +
      (rocChildPerBaseCost p.2.2 + rocChildPerTrCost + rocChildPerJnCost p.2.2 +
       35 * (p.1 + p.2.1) + 5000)) := by
  have ha : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hd : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have he : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hK : Primrec (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1) := Primrec.nat_add.comp ha hd
  have hK2 : Primrec (fun p : ℕ × ℕ × ℕ => (p.1 + p.2.1) * (p.1 + p.2.1)) := Primrec.nat_mul.comp hK hK
  have hE2 : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2 * p.2.2) := Primrec.nat_mul.comp he he
  have hE3 : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2 * p.2.2 * p.2.2) := Primrec.nat_mul.comp hE2 he
  refine (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_mul.comp (Primrec.const 120) hE3)
              (Primrec.nat_mul.comp (Primrec.const 425) hE2))
            (Primrec.nat_mul.comp (Primrec.const 570) he))
          (Primrec.nat_mul.comp (Primrec.const 2) hK2))
        (Primrec.nat_mul.comp (Primrec.const 38) hK))
      (Primrec.nat_mul.comp (Primrec.const 2) ha))
    (Primrec.const 6711)).of_eq fun ⟨a, d, e⟩ => ?_
  unfold rocOneTaskCap extractLocalRowOutCap tableLookupScratch rowIsoScratch
    rocPhase2ScrSize extractLocalRowScratch rocChildPerBaseCost rocEmitOneChildTaskCost
    rocEmitChildReqCost extractLocalRowDecompCost fillBrOfLocCost extractLocalEdgePairsCost
    extractLocalJoinPairsCost rmSkipEncListsCost rocEmitChildBrIdsCost rocEmitChildJnIdsCost
    rocFindOneJnIdCost rocChildPerTrCost rocChildPerJnCost
  ring

private lemma primrec_rocRowCountBound :
    Primrec (fun p : ℕ × ℕ => rocRowCountBound p.1 p.2) := by
  have ha : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hd : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hK : Primrec (fun p : ℕ × ℕ => p.1 + p.2) := Primrec.nat_add.comp ha hd
  have hK1 : Primrec (fun p : ℕ × ℕ => p.1 + p.2 + 1) := Primrec.nat_add.comp hK (Primrec.const 1)
  have hK2 : Primrec (fun p : ℕ × ℕ => (p.1 + p.2) * (p.1 + p.2)) := Primrec.nat_mul.comp hK hK
  have hpow2 : Primrec (fun p : ℕ × ℕ => 2 ^ ((p.1 + p.2) * (p.1 + p.2))) :=
    primrec_nat_pow.comp (Primrec.const 2) hK2
  have hpowa : Primrec (fun p : ℕ × ℕ => (p.1 + p.2 + 1) ^ p.1) :=
    primrec_nat_pow.comp hK1 ha
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp hK1 hpow2) hpowa).of_eq fun ⟨_, _⟩ => rfl

private lemma primrec_rocLiftBagRcTerm :
    Primrec (fun p : ℕ × ℕ =>
      rocRowCountBound p.1 p.2 * (rocTableLookupBasePer p.1 p.2 + 105 * (p.1 + p.2) + 400)) := by
  have hK : Primrec (fun p : ℕ × ℕ => p.1 + p.2) := Primrec.nat_add.comp Primrec.fst Primrec.snd
  exact Primrec.nat_mul.comp primrec_rocRowCountBound
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp primrec_rocTableLookupBasePer (Primrec.nat_mul.comp (Primrec.const 105) hK))
      (Primrec.const 400))

set_option maxHeartbeats 600000 in
private lemma primrec_rocLiftBagConst : Primrec rocLiftBagConst := by
  have hpair : Primrec (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1)) :=
    Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hrcTerm := primrec_rocLiftBagRcTerm.comp hpair
  refine (Primrec.nat_add.comp primrec_rocLiftBagPoly hrcTerm).of_eq fun ⟨a, d, e⟩ => ?_
  show (25 + rocOneTaskCap e + tableLookupScratch a (a + d) + rocPhase2ScrSize e) +
      (rocChildPerBaseCost e + rocChildPerTrCost + rocChildPerJnCost e + 35 * (a + d) + 5000) +
      rocRowCountBound a d * (rocTableLookupBasePer a d + 105 * (a + d) + 400) =
      rocLiftBagConst (a, d, e)
  unfold rocLiftBagConst; dsimp only
  generalize rocOneTaskCap e = x1
  generalize tableLookupScratch a (a + d) = x2
  generalize rocPhase2ScrSize e = x3
  generalize rocChildPerBaseCost e = x4
  generalize rocChildPerTrCost = x5
  generalize rocChildPerJnCost e = x6
  generalize rocRowCountBound a d * (rocTableLookupBasePer a d + 105 * (a + d) + 400) = x7
  wr_omega

/-- Computability of the one-bag exchange parameter factor `rocLiftBagConst`. -/
theorem computable_rocLiftBagConst : Computable rocLiftBagConst :=
  primrec_rocLiftBagConst.to_comp

theorem rocBag_simple_m_le_sq {G : Graph} (hS : G.IsSimple) : G.m ≤ G.n * G.n := by
  let f : Fin G.m → Fin G.n × Fin G.n := fun i =>
    let h := hS.1 _ (List.getElem_mem i.2)
    (⟨(G.edges[i.1]'i.2).1, h.1⟩, ⟨(G.edges[i.1]'i.2).2, h.2⟩)
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : (G.edges[i.1]'i.2).1 = (G.edges[j.1]'j.2).1 := congrArg (fun p => p.1.1) hij
    have h2 : (G.edges[i.1]'i.2).2 = (G.edges[j.1]'j.2).2 := congrArg (fun p => p.2.1) hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hS.2.2.of_map).mp (Prod.ext h1 h2))
  simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

theorem rocBag_witness_len_le_folioTable {entries : List (ConcreteRow × RowWitness)}
    {e : ConcreteRow × RowWitness} (he : e ∈ entries) :
    e.2.encode.length ≤ (encodeFolioTable entries).length := by
  unfold encodeFolioTable
  rw [List.length_cons, List.length_flatMap]
  have hmem : (e.1.encode ++ e.2.encode).length ∈
      entries.map (fun p => (p.1.encode ++ p.2.encode).length) :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  have hle := List.le_sum_of_mem hmem
  rw [List.length_append] at hle
  wr_omega

private lemma foldl_max_le {α : Type*} (f : α → ℕ) (xs : List α) {init B : ℕ}
    (hinit : init ≤ B) (hxs : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x t ih =>
    exact ih (max_le hinit (hxs x List.mem_cons_self)) fun y hy => hxs y (List.mem_cons_of_mem _ hy)

theorem rocBag_measureTblCost_le {a d' : ℕ} {entries : List (ConcreteRow × RowWitness)}
    (hlen : entries.length ≤ rocRowCountBound a d')
    (hn : ∀ e ∈ entries, e.1.graph.n ≤ a + d') :
    rocMeasureFolioTblCost entries ≤ rocRowCountBound a d' * (105 * (a + d') + 340) + 80 := by
  unfold rocMeasureFolioTblCost
  have hsum : (entries.map fun e => skipSrcEntryCost (.inr e) + 50).sum ≤
      entries.length * (105 * (a + d') + 330) := by
    induction entries with
    | nil => simp
    | cons e t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have he := hn e List.mem_cons_self
      have ht := ih (by simp at hlen; wr_omega) (fun x hx => hn x (List.mem_cons_of_mem _ hx))
      have hcost : skipSrcEntryCost (.inr e) + 50 ≤ 105 * (a + d') + 330 := by
        unfold skipSrcEntryCost srcEntryRow rmSkipEncListsCost; dsimp only; wr_omega
      have hmul : (t.length + 1) * (105 * (a + d') + 330) =
          (105 * (a + d') + 330) + t.length * (105 * (a + d') + 330) := by ring
      wr_omega
  have h1 : entries.length * (105 * (a + d') + 330) + 10 * entries.length =
      entries.length * (105 * (a + d') + 340) := by ring
  have h2 : entries.length * (105 * (a + d') + 340) ≤ rocRowCountBound a d' * (105 * (a + d') + 340) :=
    Nat.mul_le_mul_right _ hlen
  wr_omega

theorem rocBag_tableLookupCost_le {a d' : ℕ} {R : ConcreteRow}
    {entries : List (ConcreteRow × RowWitness)}
    (hRn : R.graph.n ≤ a + d') (hRm : R.graph.m ≤ (a + d') * (a + d'))
    (hlen : entries.length ≤ rocRowCountBound a d')
    (hent : ∀ e ∈ entries, e.1.graph.n ≤ a + d' ∧ e.1.graph.m ≤ (a + d') * (a + d')) :
    tableLookupCost a R entries ≤
      rocRowCountBound a d' * (rocTableLookupBasePer a d' + 50 * (encodeFolioTable entries).length) + 200 := by
  unfold tableLookupCost
  suffices hper : tableLookupMaxPer a R entries ≤
      rocTableLookupBasePer a d' + 50 * (encodeFolioTable entries).length by
    have := Nat.mul_le_mul hlen hper; wr_omega
  unfold tableLookupMaxPer rocTableLookupBasePer
  wr_set K := a + d'
  wr_set maxRowN := entries.foldl (fun acc e => max acc e.1.graph.n) R.graph.n
  wr_set maxRowM := entries.foldl (fun acc e => max acc e.1.graph.m) R.graph.m
  wr_set maxWLen := entries.foldl (fun acc e => max acc e.2.encode.length) 0
  have hN : maxRowN ≤ K := foldl_max_le _ entries hRn (fun e he => (hent e he).1)
  have hM : maxRowM ≤ K * K := foldl_max_le _ entries hRm (fun e he => (hent e he).2)
  have hW : maxWLen ≤ (encodeFolioTable entries).length :=
    foldl_max_le _ entries (Nat.zero_le _) (fun e he => rocBag_witness_len_le_folioTable he)
  have hN2 : maxRowN * maxRowN ≤ K * K := Nat.mul_le_mul hN hN
  have hRN2 : R.graph.n * R.graph.n ≤ K * K := Nat.mul_le_mul hRn hRn
  have hpow : R.graph.n ^ R.graph.n ≤ K ^ K :=
    le_trans (Nat.pow_le_pow_left hRn R.graph.n)
      (by
        by_cases hK0 : K = 0
        · have : R.graph.n = 0 := by wr_omega
          rw [this, hK0]
        · exact Nat.pow_le_pow_right (by wr_omega) hRn)
  have hiso : isRowIsoPermCost a R.graph.n + gfOdomNextCost R.graph.n + 50 ≤
      isRowIsoPermCost a K + gfOdomNextCost K + 50 := by
    unfold isRowIsoPermCost gfOdomNextCost; wr_omega
  have hpowMul := Nat.mul_le_mul hpow hiso
  have hskip : rmSkipEncListsCost maxRowN ≤ rmSkipEncListsCost K := by
    unfold rmSkipEncListsCost; wr_omega
  have hidx : indexEncListsCost R.graph.n ≤ indexEncListsCost K := by
    unfold indexEncListsCost; wr_omega
  have hmMul : R.graph.m * (80 * maxRowM + 90) ≤ K * K * (80 * (K * K) + 90) :=
    Nat.mul_le_mul hRm (by wr_omega)
  dsimp only
  wr_omega

theorem rocBag_WJ_len_le_tblLen {G : Graph} {d' eMax : ℕ} (V : BagAssemblyView G d' eMax)
    {R : ConcreteRow} {W_J : RowWitness}
    (hR : R.IsValid V.S.length)
    (hres : TableLookupResult V.S.length R V.tbl (some W_J)) :
    W_J.encode.length ≤ (encodeFolioTable V.tbl).length := by
  obtain ⟨e, he_mem, perm, hiso, rfl⟩ := hres
  have hev := V.htbl.1 e he_mem
  have he1_val : e.1.IsValid V.S.length := by simpa using hev.1
  have hadjM := rowIsoPerm_edges_match hR he1_val hiso
  rw [pullback_encode_length_eq hR he1_val hiso hev.2.2.1 hev.2.2.2.1 hev.2.2.2.2.1 hadjM.1]
  exact rocBag_witness_len_le_folioTable he_mem

theorem roc_block_add_eq {a n₁ n₂ b : ℕ} (h : b = a + n₁) :
    Assn.block a n₁ * Assn.block b n₂ = Assn.block a (n₁ + n₂) := by
  rw [h, ← Assn.block_add]

theorem roc_adj_le_block (offPtr n : ℕ) (F : ℕ → List ℕ) :
    Assn.adj offPtr (offPtr + n + 1) n F ≤ Assn.block offPtr (n + 1 + start F n) := by
  show Assn.list offPtr (offsets n F) * Assn.list (offPtr + n + 1) (targets n F) ≤ _
  calc _ ≤ Assn.block offPtr (n + 1) * Assn.block (offPtr + n + 1) (start F n) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets n F))
          (Assn.list_le_block (length_targets n F))
    _ = Assn.block offPtr (n + 1 + start F n) := roc_block_add_eq (by wr_omega)

theorem roc_pts_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  have h : (a ↦ v) = Assn.list a [v] := by simp [Assn.list]
  rw [h]; exact Assn.list_le_block rfl

theorem roc_free_split_eq {a n₁ n₂ b : ℕ} (h : b = a + n₁) :
    Assn.free a (n₁ + n₂) = Assn.free a n₁ * Assn.free b n₂ := by
  rw [h, Assn.free_add']

theorem roc_free_le_gc (a n : ℕ) : Assn.free a n ≤ Assn.gc := by
  unfold Assn.free
  exact Assn.NoDebt.le_gc Affine.noDebt

private lemma assn_list_vals_lt {w : ℕ} (l : List ℕ) (ptr : ℕ) {h : Heap} {c : ℤ} {mem : ℕ → ℕ}
    (hlist : Assn.list ptr l h c) (hin : h.In mem) (hmem : ∀ a, mem a < 2 ^ w) :
    ∀ v ∈ l, v < 2 ^ w := by
  induction l generalizing ptr h c with
  | nil => intro v hv; simp at hv
  | cons x xs ih =>
    intro v hv
    obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, h1, h2⟩ := hlist
    have hin1 : h₁.In mem := fun a u ha => hin a u (by simp [Heap.union, ha])
    have hin2 : h₂.In mem := fun a u ha => hin a u (by
      rw [Heap.union_comm hd]; simp [Heap.union, ha])
    rcases List.mem_cons.mp hv with rfl | hxs
    · obtain ⟨rfl, _⟩ := h1
      have hmx : mem ptr = v := hin1 ptr v (by simp [Heap.single])
      rw [← hmx]; exact hmem ptr
    · exact ih (ptr + 1) h2 hin2 v hxs

private lemma assn_prod_mem_in {P : Assn} {Hs : List Assn} (hmem : P ∈ Hs)
    {h : Heap} {c : ℤ} {mem : ℕ → ℕ} (hH : Hs.prod h c) (hin : h.In mem) :
    ∃ h1 c1, P h1 c1 ∧ h1.In mem := by
  induction Hs generalizing h c with
  | nil => simp at hmem
  | cons A As ih =>
    obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hA, hAs⟩ := hH
    have hin1 : h1.In mem := fun a u ha => hin a u (by simp [Heap.union, ha])
    have hin2 : h2.In mem := fun a u ha => hin a u (by rw [Heap.union_comm hd]; simp [Heap.union, ha])
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact ⟨h1, c1, hA, hin1⟩
    · exact ih htl hAs hin2

theorem roc_se_reg_lt {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : (∀ v ∈ l, v < 2 ^ w) → SE w p names l c Hs s Q) :
    SE w p names l c Hs s Q := by
  intro st ω h0 hf c0 hP hd hin hok hw
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, h1P, hHs⟩ := hP
  obtain ⟨hreg, _⟩ := Assn.pure_mul_apply.mp h1P
  refine h (fun v hv => ?_) st ω _ hf _ ⟨h1, h2, c1, c2, hd12, rfl, rfl, h1P, hHs⟩ hd hin hok hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hlt := hw.1 i
  rw [hreg, argRegs, List.getD_eq_getElem _ _ hi] at hlt
  exact hlt

theorem roc_se_list_vals_lt {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn} {ptr : ℕ} {xs : List ℕ}
    (hmem : Assn.list ptr xs ∈ Hs)
    (h : (∀ v ∈ xs, v < 2 ^ w) → SE w p names l c Hs s Q) :
    SE w p names l c Hs s Q := by
  intro st ω h0 hf c0 hP hd hin hok hw
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, h1P, hHs⟩ := hP
  have hin2 : h2.In st.mem := fun a u ha => hin a u (by
    rw [Heap.union_comm hd12, Heap.union_assoc]; simp [Heap.union, ha])
  obtain ⟨ha, ca, hlist, hina⟩ := assn_prod_mem_in hmem hHs hin2
  exact h (assn_list_vals_lt xs ptr hlist hina hw.2) st ω _ hf _
    ⟨h1, h2, c1, c2, hd12, rfl, rfl, h1P, hHs⟩ hd hin hok hw

/-- Witness that `Assn.block a 1` occurs at some position in `Hs`, giving the list with that
position replaced by `a ↦ v`. -/
inductive RocHasBlock1 (a : ℕ) : List Assn → (ℕ → List Assn) → Prop
  | head (tl : List Assn) : RocHasBlock1 a (Assn.block a 1 :: tl) (fun v => (a ↦ v) :: tl)
  | tail (hd : Assn) {tl : List Assn} {f : ℕ → List Assn} :
      RocHasBlock1 a tl f → RocHasBlock1 a (hd :: tl) (fun v => hd :: f v)

private lemma rocHasBlock1_unpack {a : ℕ} {Hs : List Assn} {f : ℕ → List Assn}
    (hb : RocHasBlock1 a Hs f) {h : Heap} {c : ℤ} (hH : Hs.prod h c) :
    ∃ v, (f v).prod h c := by
  induction hb generalizing h c with
  | head tl =>
    obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hB, htl⟩ := hH
    obtain ⟨xs, hB'⟩ := (Assn.iSup_apply _ h1 c1).mp hB
    obtain ⟨hlen, hlist⟩ := Assn.pure_mul_apply.mp hB'
    rcases xs with _ | ⟨v, _ | _⟩ <;> simp at hlen
    exact ⟨v, h1, h2, c1, c2, hd, rfl, rfl, by simpa [Assn.list] using hlist, htl⟩
  | tail hd _ ih =>
    obtain ⟨h1, h2, c1, c2, hdisj, rfl, rfl, hhd, htl⟩ := hH
    obtain ⟨v, htl'⟩ := ih htl
    exact ⟨v, h1, h2, c1, c2, hdisj, rfl, rfl, hhd, htl'⟩

theorem roc_se_unpack_block1 {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn} {a : ℕ} {f : ℕ → List Assn}
    (hb : RocHasBlock1 a Hs f)
    (h : ∀ v : ℕ, SE w p names l c (f v) s Q) :
    SE w p names l c Hs s Q := by
  intro st ω h0 hf c0 hP hd hin hok hw
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, h1P, hHs⟩ := hP
  obtain ⟨v, hHs'⟩ := rocHasBlock1_unpack hb hHs
  exact h v st ω _ hf _ ⟨h1, h2, c1, c2, hd12, rfl, rfl, h1P, hHs'⟩ hd hin hok hw

theorem rocOneTaskCap_eq (eMax : ℕ) :
    rocOneTaskCap eMax = 3 * (eMax * eMax) + 5 * eMax + 6 := by
  unfold rocOneTaskCap extractLocalRowOutCap; ring

theorem rocPhase2ScrSize_eq (eMax : ℕ) :
    rocPhase2ScrSize eMax = 4 * eMax + eMax * eMax + eMax + eMax * eMax := by
  unfold rocPhase2ScrSize extractLocalRowScratch; ring

theorem rocLiftBagConst_ge_5000 (a d' eMax : ℕ) :
    5000 ≤ rocLiftBagConst (a, d', eMax) := by
  unfold rocLiftBagConst; dsimp only; wr_omega

theorem rocLiftBagConst_ge_sp (a d' eMax : ℕ) :
    25 + rocOneTaskCap eMax + tableLookupScratch a (a + d') + rocPhase2ScrSize eMax ≤
      rocLiftBagConst (a, d', eMax) := by
  unfold rocLiftBagConst; dsimp only; wr_omega

theorem rocLiftBagConst_ge_rc (a d' eMax : ℕ) :
    rocRowCountBound a d' + 4 ≤ rocLiftBagConst (a, d', eMax) := by
  have h1 : 1 ≤ rocTableLookupBasePer a d' + 105 * (a + d') + 400 := by wr_omega
  have h2 : rocRowCountBound a d' * 1 ≤
      rocRowCountBound a d' * (rocTableLookupBasePer a d' + 105 * (a + d') + 400) :=
    Nat.mul_le_mul_left _ h1
  unfold rocLiftBagConst; dsimp only; wr_omega

theorem rocEncPairs_length (ps : List (ℕ × ℕ)) :
    (rocEncPairs ps).length = 1 + 2 * ps.length := by
  unfold rocEncPairs; simp [length_edgeCells]; wr_omega

theorem assn_list_rocEncPairs (ptr : ℕ) (ps : List (ℕ × ℕ)) :
    (ptr ↦ ps.length) * Assn.list (ptr + 1) (edgeCells ps) = Assn.list ptr (rocEncPairs ps) := by
  rfl

theorem usedList_length_le_deg {deg : ℕ} {uList : List ℕ}
    (hnd : uList.Nodup) (hlt : ∀ i ∈ uList, i < deg) : uList.length ≤ deg := by
  have hsub : uList.toFinset ⊆ Finset.range deg := fun i hi =>
    Finset.mem_range.mpr (hlt i (List.mem_toFinset.mp hi))
  have hc := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc

theorem rowWitness_encode_len_split (W : RowWitness) :
    W.encode.length = (encLists W.branches).length + (encLists W.branchTrees).length +
      (encList W.joinEdges).length := by
  show (encLists W.branches ++ encLists W.branchTrees ++ encList W.joinEdges).length = _
  simp only [List.length_append]

theorem graph_encode_len_main (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  simp [Graph.encode, encPairs, Graph.m]; wr_omega

theorem liftReq_encode_len (req : LiftReq) :
    req.encode.length = 2 + 2 * req.row.graph.m + (encLists req.row.labels).length +
      (1 + req.brIds.length) + (1 + req.jnIds.length) := by
  show (req.row.graph.encode ++ encLists req.row.labels ++ encList req.brIds ++ encList req.jnIds).length = _
  simp only [List.length_append, graph_encode_len_main, encList, List.length_cons]; wr_omega

end MinorDecomp

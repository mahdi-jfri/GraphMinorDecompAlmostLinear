module

public import MinorDecomp.Folio.RocRowFormula
public import MinorDecomp.Folio.RocRowPrep
public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Mso.Contract
public import MinorDecomp.Wram.Induced
import MinorDecomp.Wram.FastArithHook

/-!
# Shared definitions and pure bounds for the rows-or-clique runtime MSO₂ folio query
(`RocRowQueryDefs`)

This file holds the shared cost/space bounds, context assertions, output soundness predicate,
and memory-block lemmas used by `RocRowQueryOne`, `RocRowQueryLoop`, `RocRowQueryCtx`, and
`RocRowQueryFolio`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure bounds and table-assembly helpers -/

/-- Worst-case witness encoding length for a canonical row `spec` on an `n'`-vertex subgraph. -/
def rocRowWitnessCap {a d' : ℕ} (n' : ℕ) (spec : RowSpec a d') : ℕ :=
  3 + 2 * spec.rN + spec.rEdges.length + 2 * n'

/-- Worst-case output words emitted for a single row `spec` on an `n'`-vertex subgraph. -/
def rocQueryRowOutCap (a d' n' : ℕ) (spec : RowSpec a d') : ℕ :=
  spec.rocToConcreteRow.encode.length + rocRowWitnessCap n' spec

/-- Scratch heap cells used by `rocQueryOneRow` for a single row `spec`. -/
def rocQueryRowSpace (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz : ℕ) (spec : RowSpec a d') : ℕ :=
  Mso.witnessBound spec.rN spec.rEdges.length n' m' +
    (1 + C_bq (b, (rowModelFormula a d' spec).encode) * (n' + m' + dSz + 1)) +
    (4 * n' + 3 * spec.rN + 2)

/-- Step budget used by `rocQueryOneRow` for a single row `spec`. -/
def rocQueryRowTime (C_bq : ℕ × List ℕ → ℕ) (b a d' n' m' dSz : ℕ) (spec : RowSpec a d') : ℕ :=
  let wCap := Mso.witnessBound spec.rN spec.rEdges.length n' m'
  let bqBud := 1 + C_bq (b, (rowModelFormula a d' spec).encode) * (n' + m' + dSz + 1)
  bqBud + 80 * wCap + 17 * spec.rocToConcreteRow.encode.length +
    130 * m' + 360 * n' + 290 * spec.rN + 140 * spec.rEdges.length + 900

/-- Linear-time/space constant `C_rq (b, a, d')` of `rocQueryFolio`. -/
def rocQueryFolioConst (C_bq : ℕ × List ℕ → ℕ) (T_qt : ℕ × ℕ → ℕ) (b a d' : ℕ) : ℕ :=
  let specs := dedupCanonSpecs a d'
  let ad := a + d'
  let sumBq := (specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum
  let qtLen := (rocQueryTable a d').length
  T_qt (a, d') + 2 * sumBq + 600 * specs.length * (ad * ad + ad + 5) + 100 * qtLen + 2000

theorem rEdges_length_le_sq {a d' : ℕ} (spec : RowSpec a d') :
    spec.rEdges.length ≤ (a + d') * (a + d') := by
  have hsub : spec.rEdges.toFinset ⊆ Finset.range spec.rN ×ˢ Finset.range spec.rN := by
    intro e he
    rw [List.mem_toFinset] at he
    have hlt := spec.rEdges_lt e he
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    wr_omega
  have hcard : spec.rEdges.length = spec.rEdges.toFinset.card :=
    (List.toFinset_card_of_nodup spec.rEdges_nd).symm
  have hle1 : spec.rEdges.toFinset.card ≤ spec.rN * spec.rN := by
    have := Finset.card_le_card hsub
    simpa [Finset.card_product] using this
  have hle2 : spec.rN * spec.rN ≤ (a + d') * (a + d') :=
    Nat.mul_le_mul spec.rN_le spec.rN_le
  wr_omega

theorem rocRowWitnessCap_le {a d' n' : ℕ} (spec : RowSpec a d') :
    rocRowWitnessCap n' spec ≤ 3 + 2 * (a + d') + (a + d') * (a + d') + 2 * n' := by
  unfold rocRowWitnessCap
  have h1 := spec.rN_le
  have h2 := rEdges_length_le_sq spec
  wr_omega

theorem roc_rowWitness_encode_length_le {a d' n' : ℕ} {spec : RowSpec a d'}
    {Qs Ts eLists : List (List ℕ)} {origV origE : List ℕ}
    (hQlen : Qs.length = spec.rN) (hTlen : Ts.length = spec.rN)
    (hElen : eLists.length = spec.rEdges.length)
    (hQflat : Qs.flatten.length ≤ n') (hTflat : Ts.flatten.length ≤ n') :
    let W : RowWitness :=
      { branches := Qs.map (List.map fun v => origV.getD v 0)
        branchTrees := Ts.map (List.map fun e => origE.getD e 0)
        joinEdges := (eLists.map fun l => l.getD 0 0).map fun e => origE.getD e 0 }
    W.encode.length ≤ rocRowWitnessCap n' spec := by
  intro W
  have hflat : ∀ (f : ℕ → ℕ) (ls : List (List ℕ)),
      ((ls.map (List.map f)).map List.length).sum = ls.flatten.length := by
    intro f ls
    rw [List.map_map, List.length_flatten]
    congr 1; apply List.map_congr_left; intro x _; simp
  unfold W RowWitness.encode rocRowWitnessCap
  rw [List.length_append, List.length_append, length_encLists_eq, length_encLists_eq,
    List.length_map, List.length_map, hflat, hflat]
  simp only [encList, List.length_cons, List.length_map]
  wr_omega

/-- Encoded body words emitted for a list of positive canonical rows (excluding the leading count). -/
def rocHitBytes (mode : ℕ) (hits : List (ConcreteRow × RowWitness)) : List ℕ :=
  if mode = 0 then
    hits.flatMap fun p => p.1.encode
  else
    hits.flatMap fun p => p.1.encode ++ p.2.encode

lemma rocHitBytes_nil (mode : ℕ) : rocHitBytes mode [] = [] := by
  unfold rocHitBytes; split_ifs <;> rfl

lemma rocHitBytes_append_one (mode : ℕ) (hits : List (ConcreteRow × RowWitness))
    (cr : ConcreteRow) (W : RowWitness) :
    rocHitBytes mode (hits ++ [(cr, W)]) =
      rocHitBytes mode hits ++ (if mode = 0 then cr.encode else cr.encode ++ W.encode) := by
  unfold rocHitBytes
  split_ifs <;> simp

lemma encodeFolioTable_eq_cons_hitBytes {mode : ℕ} (hm : mode ≠ 0)
    (hits : List (ConcreteRow × RowWitness)) :
    hits.length :: rocHitBytes mode hits = encodeFolioTable hits := by
  unfold rocHitBytes encodeFolioTable
  simp [hm]

lemma encodeConcreteRows_eq_cons_hitBytes (hits : List (ConcreteRow × RowWitness)) :
    hits.length :: rocHitBytes 0 hits = encodeConcreteRows (hits.map Prod.fst) := by
  unfold rocHitBytes encodeConcreteRows
  simp [List.flatMap_map]

lemma flatMap_rocQueryEntry_split {a d' i : ℕ} {specs : List (RowSpec a d')}
    (hi : i < specs.length) :
    specs.flatMap (rocQueryEntry a d') =
      (specs.take i).flatMap (rocQueryEntry a d') ++
      rocQueryEntry a d' (specs[i]'hi) ++
      (specs.drop (i + 1)).flatMap (rocQueryEntry a d') := by
  have h1 : specs = specs.take i ++ (specs[i]'hi) :: specs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv_lhs => rw [h1]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

lemma sum_crEncode_le_queryTable (a d' : ℕ) :
    ((dedupCanonSpecs a d').map fun spec => spec.rocToConcreteRow.encode.length).sum ≤
      (rocQueryTable a d').length := by
  unfold rocQueryTable
  rw [List.length_cons, List.length_flatMap]
  suffices h : ∀ (ls : List (RowSpec a d')),
      (ls.map fun spec => spec.rocToConcreteRow.encode.length).sum ≤
      (ls.map fun spec => (rocQueryEntry a d' spec).length).sum by
    have := h (dedupCanonSpecs a d'); wr_omega
  intro ls
  induction ls with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hle : s.rocToConcreteRow.encode.length ≤ (rocQueryEntry a d' s).length := by
      unfold rocQueryEntry; simp only [List.length_append, List.length_cons, List.length_nil]; wr_omega
    wr_omega

lemma sum_outCap_le_formula (a d' n' : ℕ) :
    let specs := dedupCanonSpecs a d'
    let ad := a + d'
    let perRowW := 3 + 2 * ad + ad * ad + 2 * n'
    1 + (specs.map (rocQueryRowOutCap a d' n')).sum ≤
      1 + (rocQueryTable a d').length + specs.length * perRowW := by
  intro specs ad perRowW
  have hsplit : ∀ (ls : List (RowSpec a d')),
      (ls.map (rocQueryRowOutCap a d' n')).sum =
      (ls.map fun s => s.rocToConcreteRow.encode.length).sum +
      (ls.map fun s => rocRowWitnessCap n' s).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons s rest ih =>
      simp only [List.map_cons, List.sum_cons, rocQueryRowOutCap] at ih ⊢
      wr_omega
  have hcap : ∀ (ls : List (RowSpec a d')),
      (ls.map fun s => rocRowWitnessCap n' s).sum ≤ ls.length * perRowW := by
    intro ls
    induction ls with
    | nil => simp
    | cons s rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : rocRowWitnessCap n' s ≤ perRowW := rocRowWitnessCap_le s
      have h2 : (rest.length + 1) * perRowW = rest.length * perRowW + perRowW :=
        Nat.succ_mul rest.length perRowW
      wr_omega
  have hcr := sum_crEncode_le_queryTable a d'
  rw [hsplit specs]
  have hc := hcap specs
  dsimp only [specs] at *
  wr_omega

lemma computable_rocQueryFolioConst {C_bq : ℕ × List ℕ → ℕ} {T_qt : ℕ × ℕ → ℕ}
    (hCbq : Computable C_bq) (hTqt : Computable T_qt) :
    Computable (fun p : ℕ × ℕ × ℕ => rocQueryFolioConst C_bq T_qt p.1 p.2.1 p.2.2) := by
  have hTqt' : Computable (fun p : ℕ × ℕ × ℕ => T_qt (p.2.1, p.2.2)) :=
    hTqt.comp Computable.snd
  have hsumBq : Computable (fun p : ℕ × ℕ × ℕ =>
      ((dedupCanonSpecs p.2.1 p.2.2).map fun spec =>
        C_bq (p.1, (rowModelFormula p.2.1 p.2.2 spec).encode)).sum) :=
    computable_sum_rowFormulas hCbq
  have hspecsLen : Computable (fun p : ℕ × ℕ × ℕ => (dedupCanonSpecs p.2.1 p.2.2).length) := by
    have hrf : Computable (fun p : ℕ × ℕ × ℕ => (rocQueryTable p.2.1 p.2.2).getD 0 0) :=
      (Primrec.list_getD 0).to_comp.comp
        (computable_rocQueryTable.comp Computable.snd) (Computable.const 0)
    refine Computable.of_eq hrf fun ⟨_, a, d'⟩ => ?_
    rfl
  have hqtLen : Computable (fun p : ℕ × ℕ × ℕ => (rocQueryTable p.2.1 p.2.2).length) :=
    Primrec.list_length.to_comp.comp (computable_rocQueryTable.comp Computable.snd)
  have had : Computable (fun p : ℕ × ℕ × ℕ => p.2.1 + p.2.2) :=
    Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
  have hpoly : Computable (fun p : ℕ × ℕ × ℕ =>
      (p.2.1 + p.2.2) * (p.2.1 + p.2.2) + (p.2.1 + p.2.2) + 5) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp had had) had)
      (Computable.const 5)
  have hterm3 : Computable (fun p : ℕ × ℕ × ℕ =>
      600 * (dedupCanonSpecs p.2.1 p.2.2).length *
        ((p.2.1 + p.2.2) * (p.2.1 + p.2.2) + (p.2.1 + p.2.2) + 5)) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 600) hspecsLen) hpoly
  have hterm2 : Computable (fun p : ℕ × ℕ × ℕ =>
      2 * ((dedupCanonSpecs p.2.1 p.2.2).map fun spec =>
        C_bq (p.1, (rowModelFormula p.2.1 p.2.2 spec).encode)).sum) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) hsumBq
  have hterm4 : Computable (fun p : ℕ × ℕ × ℕ => 100 * (rocQueryTable p.2.1 p.2.2).length) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 100) hqtLen
  unfold rocQueryFolioConst
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp hTqt' hterm2)
        hterm3)
      hterm4)
    (Computable.const 2000)

lemma list_le_block_of_len {a n : ℕ} {xs : List ℕ} (h : xs.length = n) :
    Assn.list a xs ≤ Assn.block a n :=
  Assn.list_le_block h

lemma roc_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa [Assn.list_cons, Assn.list_nil, mul_one] using
    Assn.list_le_block (a := a) (l := [v]) rfl

lemma roc_block_merge2 {a m n k : ℕ} (h : m + n = k) :
    Assn.block a m * Assn.block (a + m) n = Assn.block a k := by
  rw [← Assn.block_add, h]

lemma block_chain {a k₁ k₂ a₂ k₃ : ℕ} (h1 : a₂ = a + k₁) (h2 : k₁ + k₂ = k₃) :
    Assn.block a k₁ * Assn.block a₂ k₂ = Assn.block a k₃ := by
  rw [h1, ← Assn.block_add, h2]

lemma sum_rowSpace_le {C_bq : ℕ × List ℕ → ℕ} {b a d' n' m' dSz S_in : ℕ}
    (hn' : n' ≤ S_in) (hm' : m' ≤ S_in) (hd : n' + m' + dSz + 1 ≤ S_in) (hS : 1 ≤ S_in) :
    let specs := dedupCanonSpecs a d'
    let ad := a + d'
    let sumBq := (specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum
    (specs.map (rocQueryRowSpace C_bq b a d' n' m' dSz)).sum ≤
      (sumBq + specs.length * (ad * ad + 4 * ad + 10)) * S_in := by
  intro specs ad sumBq
  suffices h : ∀ (ls : List (RowSpec a d')),
      (ls.map (rocQueryRowSpace C_bq b a d' n' m' dSz)).sum ≤
      ((ls.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
        ls.length * (ad * ad + 4 * ad + 10)) * S_in from h specs
  intro ls
  induction ls with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : s.rN ≤ ad := s.rN_le
    have h2 : s.rEdges.length ≤ ad * ad := rEdges_length_le_sq s
    have hw : Mso.witnessBound s.rN s.rEdges.length n' m' ≤ (ad * ad + ad + 2) * S_in := by
      unfold Mso.witnessBound
      have hm1 : s.rN * n' ≤ ad * S_in := Nat.mul_le_mul h1 hn'
      have hm2 : s.rEdges.length * m' ≤ (ad * ad) * S_in := Nat.mul_le_mul h2 hm'
      have hm3 : (s.rN + s.rEdges.length + 2) * 1 ≤ (ad * ad + ad + 2) * S_in :=
        Nat.mul_le_mul (by wr_omega) hS
      have hmul : (ad * ad + ad + 2) * S_in = (ad * ad) * S_in + ad * S_in + 2 * S_in := by ring
      have : s.rN + 1 + s.rEdges.length + 1 ≤ 2 * S_in + (ad + ad * ad) * S_in := by wr_nlinarith
      wr_nlinarith
    have hbq : 1 + C_bq (b, (rowModelFormula a d' s).encode) * (n' + m' + dSz + 1) ≤
        (C_bq (b, (rowModelFormula a d' s).encode) + 1) * S_in := by
      have hm1 := Nat.mul_le_mul_left (C_bq (b, (rowModelFormula a d' s).encode)) hd
      wr_nlinarith
    have hbfs : 4 * n' + 3 * s.rN + 2 ≤ (3 * ad + 6) * S_in := by wr_nlinarith
    have hrow : rocQueryRowSpace C_bq b a d' n' m' dSz s ≤
        (C_bq (b, (rowModelFormula a d' s).encode) + (ad * ad + 4 * ad + 10)) * S_in := by
      unfold rocQueryRowSpace; wr_nlinarith
    wr_nlinarith

lemma sum_rowTime_le {C_bq : ℕ × List ℕ → ℕ} {b a d' n' m' dSz S_in : ℕ}
    (_hn' : n' ≤ S_in) (_hm' : m' ≤ S_in) (hd : n' + m' + dSz + 1 ≤ S_in) (_hS : 1 ≤ S_in) :
    let specs := dedupCanonSpecs a d'
    let ad := a + d'
    let sumBq := (specs.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum
    (specs.map (rocQueryRowTime C_bq b a d' n' m' dSz)).sum ≤
      (sumBq + specs.length * (300 * ad * ad + 450 * ad + 1600)) * S_in +
        17 * (rocQueryTable a d').length := by
  intro specs ad sumBq
  have hcr := sum_crEncode_le_queryTable a d'
  suffices h : ∀ (ls : List (RowSpec a d')),
      (ls.map (rocQueryRowTime C_bq b a d' n' m' dSz)).sum ≤
      ((ls.map fun spec => C_bq (b, (rowModelFormula a d' spec).encode)).sum +
        ls.length * (300 * ad * ad + 450 * ad + 1600)) * S_in +
      17 * (ls.map fun s => s.rocToConcreteRow.encode.length).sum by
    have := h specs; dsimp only [specs, sumBq] at *; wr_omega
  intro ls
  induction ls with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : s.rN ≤ ad := s.rN_le
    have h2 : s.rEdges.length ≤ ad * ad := rEdges_length_le_sq s
    have hw : Mso.witnessBound s.rN s.rEdges.length n' m' ≤ (2 * ad * ad + 2 * ad + 2) * S_in := by
      unfold Mso.witnessBound
      wr_nlinarith
    have hbq : 1 + C_bq (b, (rowModelFormula a d' s).encode) * (n' + m' + dSz + 1) ≤
        (C_bq (b, (rowModelFormula a d' s).encode) + 1) * S_in := by
      have hm1 := Nat.mul_le_mul_left (C_bq (b, (rowModelFormula a d' s).encode)) hd
      wr_nlinarith
    have hrow : rocQueryRowTime C_bq b a d' n' m' dSz s ≤
        (C_bq (b, (rowModelFormula a d' s).encode) + (300 * ad * ad + 450 * ad + 1600)) * S_in +
        17 * s.rocToConcreteRow.encode.length := by
      unfold rocQueryRowTime
      wr_nlinarith
    wr_nlinarith

/-- Bundled read-only context for `rocQueryOneRow` and `rocQueryLoop`. -/
structure RocQueryCtx where
  J : Graph
  U : Finset ℕ
  S : List ℕ
  D : TreeDecomp
  b : ℕ
  a : ℕ
  d' : ℕ
  eAddr : ℕ
  vlAddr : ℕ
  elAddr : ℕ
  boAddr : ℕ
  beAddr : ℕ
  teAddr : ℕ
  oG : ℕ
  bG : ℕ
  eG : ℕ
  ovPtr : ℕ
  oePtr : ℕ

/-- The 15-word context array `[b, n', m', eAddr, vlAddr, elAddr, kBags, boAddr, beAddr, teAddr,
oG, bG, eG, ovPtr, oePtr]` passed to `rocQueryOneRow` and `rocQueryLoop`. -/
def rocCtxWords (c : RocQueryCtx) : List ℕ :=
  let G' := inducedSubgraph c.J c.U
  let D' := renumberInducedTD c.U c.D
  [c.b, G'.n, G'.m, c.eAddr, c.vlAddr, c.elAddr, D'.k, c.boAddr, c.beAddr, c.teAddr,
    c.oG, c.bG, c.eG, c.ovPtr, c.oePtr]

/-- Read-only memory assertion owning `ctx`, `bagQueryInputAssn`, `incAssn`, `origV`, and `origE`. -/
def rocQueryCtxAssn (c : RocQueryCtx) (ctx : ℕ) : Assn :=
  let L := labelledInduced c.J c.U c.S
  let D' := renumberInducedTD c.U c.D
  let G' := inducedSubgraph c.J c.U
  let origV := inducedOrigV c.J c.U
  let origE := Wram.subOrigE c.J (fun e => decide (e.1 ∈ c.U ∧ e.2 ∈ c.U))
  Assn.list ctx (rocCtxWords c) *
  Mso.bagQueryInputAssn c.eAddr c.vlAddr c.elAddr c.boAddr c.beAddr c.teAddr L D' *
  Wram.incAssn c.oG c.bG c.eG G' *
  Assn.list c.ovPtr origV *
  Assn.list c.oePtr origE

/-- Valid side conditions on `RocQueryCtx` and its pointer layout. -/
def rocQueryCtxValid (w : ℕ) (c : RocQueryCtx) : Prop :=
  let G' := inducedSubgraph c.J c.U
  let D' := renumberInducedTD c.U c.D
  c.J.IsValid ∧ c.U ⊆ Finset.range c.J.n ∧ c.S.Nodup ∧ c.S.toFinset ⊆ c.U ∧
  c.S.length = c.a ∧ c.D.IsInducedTreeDecomp c.J c.U ∧ c.D.WidthAtMost c.b ∧
  c.eAddr + 2 * G'.m < 2 ^ w ∧
  c.vlAddr + G'.n < 2 ^ w ∧
  c.elAddr + G'.m < 2 ^ w ∧
  c.boAddr + (D'.k + 1) < 2 ^ w ∧
  c.beAddr + Mso.bagTotalSize D' < 2 ^ w ∧
  c.teAddr + 2 * D'.treeEdges.length < 2 ^ w

/-- Output soundness predicate of `rocQueryFolio` / `rocQueryLoop`:
* `mode ≠ 0`: `out = encodeFolioTable entries` with `IsFolioTable J S hnd d' entries`;
* `mode = 0`: `out = encodeConcreteRows rows` with `IsFolioRows J S hnd d' rows`. -/
def IsRocQueryOutput (mode : ℕ) (J : Graph) (S : List ℕ) (d' : ℕ) (out : List ℕ) : Prop :=
  if mode = 0 then
    ∃ (rows : List ConcreteRow) (hnd : S.Nodup),
      out = encodeConcreteRows rows ∧ IsFolioRows J S hnd d' rows
  else
    ∃ (entries : List (ConcreteRow × RowWitness)) (hnd : S.Nodup),
      out = encodeFolioTable entries ∧ IsFolioTable J S hnd d' entries

/-- Pure soundness theorem turning the `rocQueryLoop` exit invariant into `IsRocQueryOutput`. -/
theorem isRocQueryOutput_of_loop {mode : ℕ} {c : RocQueryCtx}
    (_hJ : c.J.IsValid) (_hU : c.U ⊆ Finset.range c.J.n) (hSnd : c.S.Nodup)
    (_hSU : c.S.toFinset ⊆ c.U) (hSlen : c.S.length = c.a)
    (hfol : folioOn c.J c.U c.S.toFinset c.d' = folio c.J c.S.toFinset c.d')
    (hits : List (RowSpec c.a c.d' × RowWitness))
    (hsub : (hits.map Prod.fst).Sublist (dedupCanonSpecs c.a c.d'))
    (hpos : ∀ p ∈ hits,
      (p.1.rocToConcreteRow.toRow c.S hSnd (by rw [hSlen]; exact p.1.rocToConcreteRow_isValid)).HasModelOn c.J c.U ∧
      (mode ≠ 0 → p.2.IsValid c.J c.S p.1.rocToConcreteRow))
    (hcomp : ∀ spec ∈ dedupCanonSpecs c.a c.d',
      (spec.rocToConcreteRow.toRow c.S hSnd (by rw [hSlen]; exact spec.rocToConcreteRow_isValid)).HasModelOn c.J c.U →
        spec ∈ hits.map Prod.fst) :
    IsRocQueryOutput mode c.J c.S c.d'
      (hits.length :: rocHitBytes mode (hits.map fun p => (p.1.rocToConcreteRow, p.2))) := by
  have hnd_class :
      (hits.map Prod.fst).Pairwise fun s₁ s₂ =>
        (⟦s₁.rocToConcreteRow.toRow c.S hSnd (by rw [hSlen]; exact s₁.rocToConcreteRow_isValid)⟧ :
            RowClass c.S.toFinset) ≠
          ⟦s₂.rocToConcreteRow.toRow c.S hSnd (by rw [hSlen]; exact s₂.rocToConcreteRow_isValid)⟧ :=
    (List.pairwise_iff_getElem.mpr fun i j hi hj hlt =>
      dedupCanonSpecs_nodup_class hSlen hSnd i hi j hj (Nat.ne_of_lt hlt)).sublist hsub
  have hpair_ne : ∀ i (hi : i < hits.length) j (hj : j < hits.length), i ≠ j →
      ∀ (hRi : (hits[i]'hi).1.rocToConcreteRow.IsValid c.S.length)
        (hRj : (hits[j]'hj).1.rocToConcreteRow.IsValid c.S.length),
      (⟦(hits[i]'hi).1.rocToConcreteRow.toRow c.S hSnd hRi⟧ : RowClass c.S.toFinset) ≠
        ⟦(hits[j]'hj).1.rocToConcreteRow.toRow c.S hSnd hRj⟧ := by
    intro i hi j hj hij hRi hRj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 := List.pairwise_iff_getElem.mp hnd_class i j (by simp [hi]) (by simp [hj]) hlt
      simpa using h1
    · have h1 := List.pairwise_iff_getElem.mp hnd_class j i (by simp [hj]) (by simp [hi]) hgt
      exact Ne.symm (by simpa using h1)
  have hcomplete : ∀ cl ∈ folio c.J c.S.toFinset c.d',
      ∃ p ∈ hits, ∃ hR : p.1.rocToConcreteRow.IsValid c.S.length,
        ⟦p.1.rocToConcreteRow.toRow c.S hSnd hR⟧ = cl := by
    intro cl hcl
    have hcl_on : cl ∈ folioOn c.J c.U c.S.toFinset c.d' := hfol.symm ▸ hcl
    obtain ⟨spec, hspec_mem, hspec_eq⟩ := dedupCanonSpecs_complete hSlen hSnd cl hcl_on.1
    have hmod_spec : (spec.rocToConcreteRow.toRow c.S hSnd
        (by rw [hSlen]; exact spec.rocToConcreteRow_isValid)).HasModelOn c.J c.U := by
      have h2 := hcl_on.2
      rw [← hspec_eq] at h2
      exact h2
    have hmem_map := hcomp spec hspec_mem hmod_spec
    rw [List.mem_map] at hmem_map
    obtain ⟨p, hp, rfl⟩ := hmem_map
    refine ⟨p, hp, by rw [hSlen]; exact p.1.rocToConcreteRow_isValid, ?_⟩
    exact hspec_eq
  unfold IsRocQueryOutput
  split_ifs with hm0
  · subst hm0
    let rows := hits.map fun p => p.1.rocToConcreteRow
    refine ⟨rows, hSnd, ?_, ?_, ?_, ?_⟩
    · have hlen : hits.length = (hits.map fun p => (p.1.rocToConcreteRow, p.2)).length := by simp
      rw [hlen, encodeConcreteRows_eq_cons_hitBytes]
      simp [rows, List.map_map, Function.comp_def]
    · intro R hR
      rw [List.mem_map] at hR
      obtain ⟨p, hp, rfl⟩ := hR
      have hval : p.1.rocToConcreteRow.IsValid c.S.length := by
        rw [hSlen]; exact p.1.rocToConcreteRow_isValid
      refine ⟨hval, p.1.rocToConcreteRow_detail_le, ?_⟩
      obtain ⟨M, _⟩ := (hpos p hp).1
      exact ⟨M⟩
    · intro i hi j hj hij hRi hRj
      have hi' : i < hits.length := by simpa [rows] using hi
      have hj' : j < hits.length := by simpa [rows] using hj
      simpa [rows] using hpair_ne i hi' j hj' hij (by simpa [rows] using hRi) (by simpa [rows] using hRj)
    · intro cl hcl
      obtain ⟨p, hp, hR, hEq⟩ := hcomplete cl hcl
      exact ⟨p.1.rocToConcreteRow, List.mem_map_of_mem hp, hR, hEq⟩
  · let entries := hits.map fun p => (p.1.rocToConcreteRow, p.2)
    refine ⟨entries, hSnd, ?_, ?_, ?_, ?_⟩
    · have hlen : hits.length = entries.length := by simp [entries]
      rw [hlen, encodeFolioTable_eq_cons_hitBytes hm0]
    · intro e he
      rw [List.mem_map] at he
      obtain ⟨p, hp, rfl⟩ := he
      exact ⟨by rw [hSlen]; exact p.1.rocToConcreteRow_isValid,
        p.1.rocToConcreteRow_detail_le, (hpos p hp).2 hm0⟩
    · intro i hi j hj hij hRi hRj
      have hi' : i < hits.length := by simpa [entries] using hi
      have hj' : j < hits.length := by simpa [entries] using hj
      simpa [entries] using hpair_ne i hi' j hj' hij (by simpa [entries] using hRi) (by simpa [entries] using hRj)
    · intro cl hcl
      obtain ⟨p, hp, hR, hEq⟩ := hcomplete cl hcl
      exact ⟨(p.1.rocToConcreteRow, p.2), List.mem_map_of_mem hp, hR, hEq⟩


/-- Scratch footprint of `rocQueryBuildCtx` (everything in `[cur, cur + rocPreSp ...)` up to and
including the 15-word `ctx` array). -/
def rocPreSp (J G' : Graph) (dLen : ℕ) : ℕ :=
  J.n + (2 + 2 * J.n + 3 * J.m) + J.n + G'.n + G'.m +
    (dLen + 1) + dLen + dLen + 3 + (G'.n + 1 + 4 * G'.m) + 15

/-- Canonical `RocQueryCtx` layout built by `rocQueryBuildCtx` starting at `cur`. -/
def rocQueryCtxOf (J : Graph) (U : Finset ℕ) (S : List ℕ) (D : TreeDecomp)
    (b a d' cur : ℕ) : RocQueryCtx :=
  let G' := inducedSubgraph J U
  let dLen := D.encode.length
  let g' := cur + J.n
  let nid := g' + (2 + 2 * J.n + 3 * J.m)
  let vl := nid + J.n
  let el := vl + G'.n
  let bo := el + G'.m
  let be := bo + (dLen + 1)
  let te := be + dLen
  let inc := te + dLen + 3
  { J := J, U := U, S := S, D := D, b := b, a := a, d' := d',
    eAddr := g' + 2,
    vlAddr := vl,
    elAddr := el,
    boAddr := bo,
    beAddr := be,
    teAddr := te,
    oG := inc,
    bG := inc + G'.n + 1,
    eG := inc + G'.n + 1 + (G'.m + G'.m),
    ovPtr := g' + 1 + 1 + (J.m + J.m),
    oePtr := g' + 1 + 1 + (J.m + J.m) + J.n }

/-- The read-only arrays of `rocQueryCtxAssn` excluding the 15-word `ctx` pointer header. -/
def rocQueryCtxBody (c : RocQueryCtx) : Assn :=
  let L := labelledInduced c.J c.U c.S
  let D' := renumberInducedTD c.U c.D
  let G' := inducedSubgraph c.J c.U
  let origV := inducedOrigV c.J c.U
  let origE := Wram.subOrigE c.J (fun e => decide (e.1 ∈ c.U ∧ e.2 ∈ c.U))
  Mso.bagQueryInputAssn c.eAddr c.vlAddr c.elAddr c.boAddr c.beAddr c.teAddr L D' *
  Wram.incAssn c.oG c.bG c.eG G' *
  Assn.list c.ovPtr origV *
  Assn.list c.oePtr origE

lemma rocQueryCtxAssn_eq_list_mul_body (c : RocQueryCtx) (ctx : ℕ) :
    rocQueryCtxAssn c ctx = Assn.list ctx (rocCtxWords c) * rocQueryCtxBody c := by
  unfold rocQueryCtxAssn rocQueryCtxBody
  dsimp only
  ac_rfl

/-- Padding inside `subGraphAssn` outside the live `edgeCells`, `origV`, `origE` slices. -/
def rocSubGraphPadAssn (g' n m : ℕ) (G' : Graph) (origV origE : List ℕ) : Assn :=
  (g' ↦ G'.n) * (g' + 1 ↦ G'.m) *
  Assn.block (g' + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m)) *
  Assn.block (g' + 1 + 1 + (m + m) + origV.length) (n - origV.length) *
  Assn.block (g' + 1 + 1 + (m + m) + n + origE.length) (m - origE.length) *
  Assn.block (g' + 1 + 1 + (m + m) + n + m) n

/-- Dead scratch cells inside `[cur, cur + rocPreSp ...)` complementing `rocQueryCtxAssn`. -/
def rocQueryScratchAssn (c : RocQueryCtx) (cur : ℕ) : Assn :=
  let G' := inducedSubgraph c.J c.U
  let D' := renumberInducedTD c.U c.D
  let origV := inducedOrigV c.J c.U
  let origE := Wram.subOrigE c.J (fun e => decide (e.1 ∈ c.U ∧ e.2 ∈ c.U))
  let dLen := c.D.encode.length
  let g' := cur + c.J.n
  Assn.block cur c.J.n *
  rocSubGraphPadAssn g' c.J.n c.J.m G' origV origE *
  Assn.block (g' + (2 + 2 * c.J.n + 3 * c.J.m)) c.J.n *
  Assn.free (c.boAddr + (D'.k + 1)) (dLen + 1 - (D'.k + 1)) *
  Assn.free (c.beAddr + Mso.bagTotalSize D') (dLen - Mso.bagTotalSize D') *
  Assn.free (c.teAddr + 2 * D'.treeEdges.length) (dLen - 2 * D'.treeEdges.length) *
  Assn.block (c.teAddr + dLen) 3

lemma roc_subGraphAssn_le_block (h n m : ℕ) (G' : Graph) (origV origE : List ℕ)
    (hOV : origV.length ≤ n) (hOE : origE.length ≤ m) (hGm : G'.m ≤ m) :
    (h ↦ G'.n) * (h + 1 ↦ G'.m) * Assn.list (h + 1 + 1) (WordRAM.Std.edgeCells G'.edges) *
      Assn.block (h + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m)) *
      Assn.list (h + 1 + 1 + (m + m)) origV *
      Assn.block (h + 1 + 1 + (m + m) + origV.length) (n - origV.length) *
      Assn.list (h + 1 + 1 + (m + m) + n) origE *
      Assn.block (h + 1 + 1 + (m + m) + n + origE.length) (m - origE.length) *
      Assn.block (h + 1 + 1 + (m + m) + n + m) n ≤
    Assn.block h (2 + 2 * n + 3 * m) := by
  have h1 : (h ↦ G'.n) * (h + 1 ↦ G'.m) * Assn.list (h + 1 + 1) (WordRAM.Std.edgeCells G'.edges) *
      Assn.block (h + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m)) ≤
      Assn.block h (2 + (m + m)) := by
    have hlen : (WordRAM.Std.edgeCells G'.edges).length = G'.m + G'.m := by
      simp [Graph.m, WordRAM.Std.length_edgeCells]
    calc _ ≤ Assn.block h 1 * Assn.block (h + 1) 1 *
          Assn.block (h + 1 + 1) (G'.m + G'.m) *
          Assn.block (h + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m)) :=
        Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le (roc_pt_le_block _ _) (roc_pt_le_block _ _))
            (list_le_block_of_len hlen))
          le_rfl
      _ = Assn.block h (2 + (m + m)) := by
        rw [roc_block_merge2 (show 1 + 1 = 2 from rfl),
          block_chain (show h + 1 + 1 = h + 2 by wr_omega) rfl,
          block_chain (show h + 1 + 1 + (G'.m + G'.m) = h + (2 + (G'.m + G'.m)) by wr_omega)
            (show 2 + (G'.m + G'.m) + (m + m - (G'.m + G'.m)) = 2 + (m + m) by wr_omega)]
  have h2 : Assn.list (h + 1 + 1 + (m + m)) origV *
      Assn.block (h + 1 + 1 + (m + m) + origV.length) (n - origV.length) ≤
      Assn.block (h + 2 + (m + m)) n := by
    calc _ ≤ Assn.block (h + 1 + 1 + (m + m)) origV.length *
          Assn.block (h + 1 + 1 + (m + m) + origV.length) (n - origV.length) :=
        Assn.mul_le_mul_of_le (list_le_block_of_len rfl) le_rfl
      _ = Assn.block (h + 2 + (m + m)) n := by
        rw [← Assn.block_add]; congr 1; wr_omega
  have h3 : Assn.list (h + 1 + 1 + (m + m) + n) origE *
      Assn.block (h + 1 + 1 + (m + m) + n + origE.length) (m - origE.length) ≤
      Assn.block (h + 2 + (m + m) + n) m := by
    calc _ ≤ Assn.block (h + 1 + 1 + (m + m) + n) origE.length *
          Assn.block (h + 1 + 1 + (m + m) + n + origE.length) (m - origE.length) :=
        Assn.mul_le_mul_of_le (list_le_block_of_len rfl) le_rfl
      _ = Assn.block (h + 2 + (m + m) + n) m := by
        rw [← Assn.block_add]; congr 1; wr_omega
  have h4 : Assn.block (h + 1 + 1 + (m + m) + n + m) n =
      Assn.block (h + 2 + (m + m) + n + m) n := rfl
  calc _ = ((h ↦ G'.n) * (h + 1 ↦ G'.m) * Assn.list (h + 1 + 1) (WordRAM.Std.edgeCells G'.edges) *
        Assn.block (h + 1 + 1 + (G'.m + G'.m)) (m + m - (G'.m + G'.m))) *
      (Assn.list (h + 1 + 1 + (m + m)) origV *
        Assn.block (h + 1 + 1 + (m + m) + origV.length) (n - origV.length)) *
      (Assn.list (h + 1 + 1 + (m + m) + n) origE *
        Assn.block (h + 1 + 1 + (m + m) + n + origE.length) (m - origE.length)) *
      Assn.block (h + 1 + 1 + (m + m) + n + m) n := by ac_rfl
    _ ≤ Assn.block h (2 + (m + m)) *
        Assn.block (h + 2 + (m + m)) n *
        Assn.block (h + 2 + (m + m) + n) m *
        Assn.block (h + 2 + (m + m) + n + m) n := by
      rw [h4]
      exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3) le_rfl
    _ = Assn.block h (2 + 2 * n + 3 * m) := by
      simp only [← Assn.block_add, Nat.add_assoc]
      congr 1; wr_omega

lemma roc_incAssn_le_block (o : ℕ) (G : Graph) (hG : G.IsValid) :
    Wram.incAssn o (o + G.n + 1) (o + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block o (G.n + 1 + 4 * G.m) := by
  unfold Wram.incAssn
  have h1 : (WordRAM.Std.offsets G.n (Wram.incNbrList G)).length = G.n + 1 :=
    WordRAM.Std.length_offsets G.n (Wram.incNbrList G)
  have h2 : (WordRAM.Std.targets G.n (Wram.incNbrList G)).length = G.m + G.m := by
    rw [WordRAM.Std.length_targets, Wram.start_incNbrList_eq hG]
  have h3 : (WordRAM.Std.targets G.n (Wram.incEidList G)).length = G.m + G.m := by
    rw [WordRAM.Std.length_targets, Wram.start_incEidList_eq, Wram.start_incNbrList_eq hG]
  calc _ ≤ Assn.block o (G.n + 1) *
        Assn.block (o + G.n + 1) (G.m + G.m) *
        Assn.block (o + G.n + 1 + (G.m + G.m)) (G.m + G.m) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (list_le_block_of_len h1) (list_le_block_of_len h2))
        (list_le_block_of_len h3)
    _ = Assn.block o (G.n + 1 + 4 * G.m) := by
      simp only [Nat.add_assoc, ← Assn.block_add]
      congr 1; wr_omega

/-- Collapse the completed `rocQueryCtxAssn` and its complementary `rocQueryScratchAssn` back
into a single contiguous `Assn.block cur (rocPreSp ...)`. -/
lemma rocQueryCtx_mul_scratch_le_block (J : Graph) (U : Finset ℕ) (S : List ℕ) (D : TreeDecomp)
    (b a d' cur : ℕ) (hJ : J.IsValid) :
    let G' := inducedSubgraph J U
    let c := rocQueryCtxOf J U S D b a d' cur
    rocQueryCtxAssn c (cur + rocPreSp J G' D.encode.length - 15) * rocQueryScratchAssn c cur ≤
      Assn.block cur (rocPreSp J G' D.encode.length) := by
  intro G' c
  wr_set D' := renumberInducedTD U D
  wr_set L := labelledInduced J U S
  wr_set origV := inducedOrigV J U
  wr_set origE := Wram.subOrigE J (fun e => decide (e.1 ∈ U ∧ e.2 ∈ U))
  wr_set dLen := D.encode.length
  have hG'val : G'.IsValid := inducedSubgraph_isValid hJ U
  have hG'n_le : origV.length ≤ J.n := Wram.subOrigV_length_le J.n _
  have hG'm_le : G'.m ≤ J.m := by
    rw [show G'.m = origE.length from Wram.subGraph_m J _ _]
    exact Wram.subOrigE_length_le J _
  have hOE_le : origE.length ≤ J.m := Wram.subOrigE_length_le J _
  have hD_enc_len := td_encode_length_eq D
  unfold Mso.decompSize at hD_enc_len
  have hD'k : D'.k = D.k := renumberInducedTD_k U D
  have hD'tot : Mso.bagTotalSize D' = Mso.bagTotalSize D := renumberInducedTD_bagTotalSize U D
  have hD'te : D'.treeEdges = D.treeEdges := rfl
  have hD'te_len : D'.treeEdges.length = D.treeEdges.length := rfl
  have hsub : rocSubGraphPadAssn (cur + J.n) J.n J.m G' origV origE *
      Assn.list (cur + J.n + 2) (WordRAM.Std.edgeCells G'.edges) *
      Assn.list (cur + J.n + 1 + 1 + (J.m + J.m)) origV *
      Assn.list (cur + J.n + 1 + 1 + (J.m + J.m) + J.n) origE ≤
      Assn.block (cur + J.n) (2 + 2 * J.n + 3 * J.m) := by
    have hre := roc_subGraphAssn_le_block (cur + J.n) J.n J.m G' origV origE hG'n_le hOE_le hG'm_le
    have h2eq : cur + J.n + 2 = cur + J.n + 1 + 1 := by wr_omega
    rw [h2eq]
    unfold rocSubGraphPadAssn
    calc _ = (cur + J.n ↦ G'.n) * (cur + J.n + 1 ↦ G'.m) *
          Assn.list (cur + J.n + 1 + 1) (WordRAM.Std.edgeCells G'.edges) *
          Assn.block (cur + J.n + 1 + 1 + (G'.m + G'.m)) (J.m + J.m - (G'.m + G'.m)) *
          Assn.list (cur + J.n + 1 + 1 + (J.m + J.m)) origV *
          Assn.block (cur + J.n + 1 + 1 + (J.m + J.m) + origV.length) (J.n - origV.length) *
          Assn.list (cur + J.n + 1 + 1 + (J.m + J.m) + J.n) origE *
          Assn.block (cur + J.n + 1 + 1 + (J.m + J.m) + J.n + origE.length) (J.m - origE.length) *
          Assn.block (cur + J.n + 1 + 1 + (J.m + J.m) + J.n + J.m) J.n := by ac_rfl
      _ ≤ Assn.block (cur + J.n) (2 + 2 * J.n + 3 * J.m) := hre
  have hbo : Assn.list c.boAddr (Mso.bagOffsets D') *
      Assn.free (c.boAddr + (D'.k + 1)) (dLen + 1 - (D'.k + 1)) ≤
      Assn.block c.boAddr (dLen + 1) := by
    calc _ ≤ Assn.block c.boAddr (D'.k + 1) * Assn.block (c.boAddr + (D'.k + 1)) (dLen + 1 - (D'.k + 1)) :=
        Assn.mul_le_mul_of_le (list_le_block_of_len (Mso.length_bagOffsets D')) (Assn.free_le_block _ _)
      _ = Assn.block c.boAddr (dLen + 1) := roc_block_merge2 (by wr_omega)
  have hbe : Assn.list c.beAddr D'.bags.flatten *
      Assn.free (c.beAddr + Mso.bagTotalSize D') (dLen - Mso.bagTotalSize D') ≤
      Assn.block c.beAddr dLen := by
    calc _ ≤ Assn.block c.beAddr (Mso.bagTotalSize D') *
          Assn.block (c.beAddr + Mso.bagTotalSize D') (dLen - Mso.bagTotalSize D') :=
        Assn.mul_le_mul_of_le (list_le_block_of_len (Mso.length_flatten_bags D')) (Assn.free_le_block _ _)
      _ = Assn.block c.beAddr dLen := roc_block_merge2 (by wr_omega)
  have hte : Assn.list c.teAddr (WordRAM.Std.edgeCells D'.treeEdges) *
      Assn.free (c.teAddr + 2 * D'.treeEdges.length) (dLen - 2 * D'.treeEdges.length) ≤
      Assn.block c.teAddr dLen := by
    calc _ ≤ Assn.block c.teAddr (2 * D'.treeEdges.length) *
          Assn.block (c.teAddr + 2 * D'.treeEdges.length) (dLen - 2 * D'.treeEdges.length) :=
        Assn.mul_le_mul_of_le (list_le_block_of_len (by rw [WordRAM.Std.length_edgeCells]; wr_omega))
          (Assn.free_le_block _ _)
      _ = Assn.block c.teAddr dLen := roc_block_merge2 (by wr_omega)
  have hvl : Assn.list c.vlAddr L.vLabel ≤ Assn.block c.vlAddr G'.n :=
    list_le_block_of_len (by simp [L, labelledInduced, inducedSubgraph_n, G'])
  have hel : Assn.list c.elAddr L.eLabel ≤ Assn.block c.elAddr G'.m :=
    list_le_block_of_len (by simp [L, labelledInduced, G'])
  have hinc : Wram.incAssn c.oG c.bG c.eG G' ≤ Assn.block c.oG (G'.n + 1 + 4 * G'.m) :=
    roc_incAssn_le_block c.oG G' hG'val
  have hctx : Assn.list (cur + rocPreSp J G' dLen - 15) (rocCtxWords c) ≤
      Assn.block (cur + rocPreSp J G' dLen - 15) 15 :=
    list_le_block_of_len rfl
  have hrearr : rocQueryCtxAssn c (cur + rocPreSp J G' dLen - 15) * rocQueryScratchAssn c cur =
      Assn.block cur J.n *
      (rocSubGraphPadAssn (cur + J.n) J.n J.m G' origV origE *
        Assn.list (cur + J.n + 2) (WordRAM.Std.edgeCells G'.edges) *
        Assn.list (cur + J.n + 1 + 1 + (J.m + J.m)) origV *
        Assn.list (cur + J.n + 1 + 1 + (J.m + J.m) + J.n) origE) *
      Assn.block (cur + J.n + (2 + 2 * J.n + 3 * J.m)) J.n *
      Assn.list c.vlAddr L.vLabel *
      Assn.list c.elAddr L.eLabel *
      (Assn.list c.boAddr (Mso.bagOffsets D') *
        Assn.free (c.boAddr + (D'.k + 1)) (dLen + 1 - (D'.k + 1))) *
      (Assn.list c.beAddr D'.bags.flatten *
        Assn.free (c.beAddr + Mso.bagTotalSize D') (dLen - Mso.bagTotalSize D')) *
      (Assn.list c.teAddr (WordRAM.Std.edgeCells D'.treeEdges) *
        Assn.free (c.teAddr + 2 * D'.treeEdges.length) (dLen - 2 * D'.treeEdges.length)) *
      Assn.block (c.teAddr + dLen) 3 *
      Wram.incAssn c.oG c.bG c.eG G' *
      Assn.list (cur + rocPreSp J G' dLen - 15) (rocCtxWords c) := by
    unfold rocQueryCtxAssn rocQueryScratchAssn Mso.bagQueryInputAssn
    dsimp only [c, rocQueryCtxOf, G', D', L, origV, origE, dLen]
    ac_rfl
  calc rocQueryCtxAssn c (cur + rocPreSp J G' dLen - 15) * rocQueryScratchAssn c cur
      ≤ Assn.block cur J.n *
        Assn.block (cur + J.n) (2 + 2 * J.n + 3 * J.m) *
        Assn.block (cur + J.n + (2 + 2 * J.n + 3 * J.m)) J.n *
        Assn.block c.vlAddr G'.n *
        Assn.block c.elAddr G'.m *
        Assn.block c.boAddr (dLen + 1) *
        Assn.block c.beAddr dLen *
        Assn.block c.teAddr dLen *
        Assn.block (c.teAddr + dLen) 3 *
        Assn.block c.oG (G'.n + 1 + 4 * G'.m) *
        Assn.block (cur + rocPreSp J G' dLen - 15) 15 := by
        rw [hrearr]
        exact Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le
            (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le
                (Assn.mul_le_mul_of_le
                  (Assn.mul_le_mul_of_le
                    (Assn.mul_le_mul_of_le
                      (Assn.mul_le_mul_of_le
                        (Assn.mul_le_mul_of_le
                          (Assn.mul_le_mul_of_le le_rfl hsub)
                          le_rfl)
                        hvl)
                      hel)
                    hbo)
                  hbe)
                hte)
              le_rfl)
            hinc)
          hctx
    _ = Assn.block cur (rocPreSp J G' dLen) := by
      dsimp only [c, rocQueryCtxOf, G', dLen]
      rw [block_chain rfl rfl]
      rw [block_chain (by wr_omega) rfl]
      rw [block_chain (by wr_omega) rfl]
      rw [block_chain (by wr_omega) rfl]
      rw [block_chain (by wr_omega) rfl]
      rw [block_chain (by wr_omega) rfl]
      rw [block_chain (by wr_omega) rfl]
      rw [block_chain (by wr_omega) rfl]
      rw [block_chain (by wr_omega) rfl]
      rw [block_chain (by unfold rocPreSp; wr_omega) rfl]
      rfl

lemma free_split_step (b : ℕ) {a n m : ℕ} {P : Assn} (hb : a + n = b) (h : Assn.free b m = P) :
    Assn.free a (n + m) = Assn.free a n * P := by
  rw [Assn.free_add', hb, h]

lemma roc_free_eq_tank_mul_debt (a sz : ℕ) :
    Assn.free a sz = Assn.tank a (sz + 0) * $ (-(sz : ℤ)) := by
  simp only [Assn.tank, Nat.add_zero, mul_assoc, Assn.credits_mul_credits_neg, mul_one]


end MinorDecomp

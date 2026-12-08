module

public import MinorDecomp.Folio.RocTableOps
public import MinorDecomp.Folio.RootedMinorRealizeAlgo
public import MinorDecomp.Folio.RootedMinorRecValMath
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Entry 1 of `TableOpsContract`: Bounded Realizing Graph (`RocTableOpsRealize`)

Implements and verifies `rocTableToGraphProg` meeting `tableToGraphSpec` (Section 14) as a thin
wrapper around `gfGenRowTable`, `extractFolioVecProg`, and `findRealizingGraphBumpProg`:

1. Generates the canonical detail-`d'` row table `rowTable a d'` at `rowTblPtr`.
2. Calls `extractFolioVecProg` (`srcMode = 0`) on `encodeConcreteRows rows` to compute the
   presence vector `folioPresenceVec a d' rows`.
3. Calls `findRealizingGraphBumpProg` (`checkAdj = 1`) against the input named-adjacency matrix
   `namedAdjMatrix G S` to find a simple realizing graph `H` of order `a ≤ H.n ≤ folioPreserverBound a d'`
   preserving both named adjacencies and the detail-`d'` folio of `(G, S)`.
4. Stores `(outPtr, H.encode.length)` at `hp, hp + 1` and returns the bump end pointer `v`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure mathematical bridges and computable cost constant -/

/-- `namedAdjMatrix G S` agrees identically with `flatBoolMat S.length` of `folioAdjBool`. -/
theorem namedAdjMatrix_eq_flatBoolMat (G : Graph) (S : List ℕ) :
    namedAdjMatrix G S =
      flatBoolMat S.length (fun i j => folioAdjBool G (S.getD i 0) (S.getD j 0)) := by
  unfold namedAdjMatrix flatBoolMat
  congr 1; funext i
  congr 1; funext j
  dsimp only
  by_cases h : G.adj.Adj (S.getD i 0) (S.getD j 0)
  · have hb : folioAdjBool G (S.getD i 0) (S.getD j 0) = true := (adjBool_eq_true_iff ..).mpr h
    simp only [h, hb, ↓reduceIte]
  · have hb : folioAdjBool G (S.getD i 0) (S.getD j 0) = false := by
      cases hc : folioAdjBool G (S.getD i 0) (S.getD j 0) with
      | false => rfl
      | true => exact absurd ((adjBool_eq_true_iff ..).mp hc) h
    rw [ite_eq_right (fun hc => absurd hc h), ite_eq_right (fun hc => by rw [hb] at hc; exact Bool.noConfusion hc)]

/-- Characterization of `matchesFolioAndAdj` for `folioPresenceBools` of a valid detail-`d'` row
list `IsFolioRows G S hnd d' rows` and the named-adjacency boolean matrix of `(G, S)`. -/
theorem matchesFolioAndAdj_iff_of_isFolioRows {G : Graph} {S : List ℕ} (hnd : S.Nodup) {d' : ℕ}
    {rows : List ConcreteRow} (hfr : IsFolioRows G S hnd d' rows)
    {H : Graph} (hSn : S.length ≤ H.n) :
    matchesFolioAndAdj S.length d' (folioPresenceBools S.length d' rows)
      (fun i j => folioAdjBool G (S.getD i 0) (S.getD j 0)) H = true ↔
    (∀ i < S.length, ∀ j < S.length, H.adj.Adj i j ↔ G.adj.Adj (S.getD i 0) (S.getD j 0)) ∧
    folioVia H S.toFinset (fun u => S.idxOf u) (injOn_idxOf_toFinset hnd) d' =
      folio G S.toFinset d' := by
  wr_set vec := folioPresenceBools S.length d' rows
  wr_set adjMat : ℕ → ℕ → Bool := fun i j => folioAdjBool G (S.getD i 0) (S.getD j 0)
  have hvec : ∀ idx (hidx : idx < (allCanonicalRowSpecs S.length d').length),
      vec.getD idx false = true ↔
        (((allCanonicalRowSpecs S.length d')[idx]'hidx).toConcreteRow.toRow S hnd
          ((allCanonicalRowSpecs S.length d')[idx]'hidx).toConcreteRow_isValid).HasModel G :=
    fun idx hidx => folioPresenceBools_iff_of_isFolioRows hfr hidx
  have hadj : ∀ i < S.length, ∀ j < S.length, adjMat i j = true ↔ G.adj.Adj (S.getD i 0) (S.getD j 0) :=
    fun i _ j _ => adjBool_eq_true_iff ..
  simp only [matchesFolioAndAdj, matchesFolio, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨ha, hr⟩
    refine ⟨fun i hi j hj => ?_, ?_⟩
    · have h := beq_iff_eq.mp (ha i hi j hj)
      rw [← adjBool_eq_true_iff, ← hadj i hi j hj, h]
    · rw [← folioVia_id G S.toFinset d', folioVia_eq_iff]
      intro R hdet
      obtain ⟨spec, hspec, ⟨iso⟩⟩ := exists_iso_canonical_concreteRow hnd R hdet
      obtain ⟨idx, hidx, hspec_eq⟩ := List.getElem_of_mem hspec
      have hri := hr idx hidx
      simp only [List.getElem?_eq_getElem hidx, hspec_eq, beq_iff_eq] at hri
      have hvec_i := hvec idx hidx
      simp only [hspec_eq] at hvec_i
      have hiff_spec : (spec.toConcreteRow.toRow (List.range S.length) List.nodup_range
          (by simpa using spec.toConcreteRow_isValid)).HasModel H ↔
          (spec.toConcreteRow.toRow S hnd spec.toConcreteRow_isValid).HasModel G := by
        rw [← rowHasModelBool_eq_true_iff hSn spec.toConcreteRow_isValid, hri, hvec_i]
      rw [concreteRow_hasModel_range_iff_map_idxOf hnd spec.toConcreteRow_isValid] at hiff_spec
      have hH_iso := (iso.map (fun v => S.idxOf v) (injOn_idxOf_toFinset hnd)).hasModel_iff (G := H)
      have hG_iso := iso.hasModel_iff (G := G)
      rw [Row.map_id_hasModel_iff]
      exact hH_iso.trans (hiff_spec.trans hG_iso.symm)
  · rintro ⟨ha, hfol⟩
    refine ⟨fun i hi j hj => ?_, fun idx hidx => ?_⟩
    · rw [beq_iff_eq]
      have h := (adjBool_eq_true_iff (H := H) (x := i) (y := j)).trans
        ((ha i hi j hj).trans (hadj i hi j hj).symm)
      cases h1 : folioAdjBool H i j <;> cases h2 : adjMat i j <;> simp_all
    · simp only [List.getElem?_eq_getElem hidx]
      rw [beq_iff_eq]
      let spec := (allCanonicalRowSpecs S.length d')[idx]'hidx
      have h1 : rowHasModelBool H S.length spec.toConcreteRow = true ↔
          ((spec.toConcreteRow.toRow S hnd spec.toConcreteRow_isValid).map
            (fun v => S.idxOf v) (injOn_idxOf_toFinset hnd)).HasModel H :=
        (rowHasModelBool_eq_true_iff hSn spec.toConcreteRow_isValid).trans
          (concreteRow_hasModel_range_iff_map_idxOf hnd spec.toConcreteRow_isValid)
      have hdet : (spec.toConcreteRow.toRow S hnd spec.toConcreteRow_isValid).detail ≤ d' := by
        rw [ConcreteRow.toRow_detail]; exact spec.toConcreteRow_detail_le
      have h2 := (folioVia_eq_iff.mp (hfol.trans (folioVia_id G S.toFinset d').symm)) _ hdet
      rw [Row.map_id_hasModel_iff] at h2
      have h3 := h1.trans (h2.trans (hvec idx hidx).symm)
      rw [List.getD_eq_getElem?_getD]
      cases hb1 : rowHasModelBool H S.length spec.toConcreteRow <;>
        cases hb2 : vec[idx]?.getD false <;> simp_all [spec]

/-- Computable space + time constant `C_tg (a, d')` for `rocTableToGraphProg`. -/
def rocTableToGraphConst (p : ℕ × ℕ) : ℕ :=
  realizeSpaceBound p.1 p.2 (folioPreserverBound p.1 p.2) +
  realizeCostBound p.1 p.2 (folioPreserverBound p.1 p.2) +
  rocRowCountBound p.1 p.2 +
  folioPreserverBound p.1 p.2 * folioPreserverBound p.1 p.2 +
  2 ^ ((p.1 + p.2) * (p.1 + p.2)) +
  4 * ((p.1 + p.2) * (p.1 + p.2)) +
  4 * (p.1 + p.2) + 1000

private lemma computable_add8 {f1 f2 f3 f4 f5 f6 f7 f8 : ℕ × ℕ → ℕ}
    (h1 : Computable f1) (h2 : Computable f2) (h3 : Computable f3) (h4 : Computable f4)
    (h5 : Computable f5) (h6 : Computable f6) (h7 : Computable f7) (h8 : Computable f8) :
    Computable (fun p => f1 p + f2 p + f3 p + f4 p + f5 p + f6 p + f7 p + f8 p) := by
  have hA : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable (fun p => f p + g p) :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  exact hA (hA (hA (hA (hA (hA (hA h1 h2) h3) h4) h5) h6) h7) h8

theorem computable_rocTableToGraphConst : Computable rocTableToGraphConst := by
  have ha : Computable (fun p : ℕ × ℕ => p.1) := Computable.fst
  have hd : Computable (fun p : ℕ × ℕ => p.2) := Computable.snd
  have hB : Computable (fun p : ℕ × ℕ => folioPreserverBound p.1 p.2) := computable_folioPreserverBound
  have h3 : Computable (fun p : ℕ × ℕ => (p.1, p.2, folioPreserverBound p.1 p.2)) :=
    Computable.pair ha (Computable.pair hd hB)
  have hK : Computable (fun p : ℕ × ℕ => p.1 + p.2) := Primrec.nat_add.to_comp.comp ha hd
  have hK2 : Computable (fun p : ℕ × ℕ => (p.1 + p.2) * (p.1 + p.2)) := Primrec.nat_mul.to_comp.comp hK hK
  have hpow2 : Computable (fun p : ℕ × ℕ => 2 ^ ((p.1 + p.2) * (p.1 + p.2))) :=
    primrec_nat_pow.to_comp.comp (Computable.const 2) hK2
  have hsp : Computable (fun p : ℕ × ℕ => realizeSpaceBound p.1 p.2 (folioPreserverBound p.1 p.2)) :=
    (primrec_realizeSpaceBound.to_comp.comp h3).of_eq fun _ => rfl
  have hco : Computable (fun p : ℕ × ℕ => realizeCostBound p.1 p.2 (folioPreserverBound p.1 p.2)) :=
    (primrec_realizeCostBound.to_comp.comp h3).of_eq fun _ => rfl
  have hBB : Computable (fun p : ℕ × ℕ => folioPreserverBound p.1 p.2 * folioPreserverBound p.1 p.2) :=
    Primrec.nat_mul.to_comp.comp hB hB
  have h4K2 : Computable (fun p : ℕ × ℕ => 4 * ((p.1 + p.2) * (p.1 + p.2))) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 4) hK2
  have h4K : Computable (fun p : ℕ × ℕ => 4 * (p.1 + p.2)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 4) hK
  exact (computable_add8 hsp hco computable_rocRowCountBound hBB hpow2 h4K2 h4K (Computable.const 1000)).of_eq
    fun _ => rfl

/-! ## Section 2: Word-RAM procedure `rocTableToGraphProg` and verification -/

/-- **Operation 1 Word-RAM procedure for `TableOpsContract`:**
given `(a, d', tblPtr, adjPtr, hp)` where `tblPtr` holds `encodeConcreteRows rows` and `adjPtr`
holds `namedAdjMatrix G S`, generates `rowTable a d'`, extracts the canonical presence vector via
`extVecP` (`srcMode = 0`), searches for a bounded simple realizing graph `H` via `findBumpP`
(`checkAdj = 1`), stores `(outPtr, H.encode.length)` at `hp, hp + 1`, and returns `v`. -/
wram_def rocTableToGraphProg (genTblP extVecP findBumpP : ℕ) (a, d', tblPtr, adjPtr, hp) {
  K := a + d'
  K2 := K * K
  genScr := hp + 2
  genScrSz := a + (2 * K + 2) + K2 + K2 + K2 + 2
  rowTblPtr := genScr + genScrSz
  x := genTblP(a, d', rowTblPtr, genScr, hp)
  rowTblLen := mem[hp]
  numRows := mem[hp + 1]
  vecPtr := rowTblPtr + rowTblLen
  extScr := vecPtr + numRows
  extScrSz := 4 * K2 + 3 * K + 3 * a + 3
  x := extVecP(a, d', numRows, rowTblPtr, 0, tblPtr, vecPtr, extScr)
  outPtr := extScr + extScrSz
  v := findBumpP(a, d', 1, adjPtr, numRows, rowTblPtr, vecPtr, outPtr)
  hm := mem[outPtr + 1]
  mem[hp] := outPtr
  mem[hp + 1] := 2 + hm + hm
  return v
}

private lemma rocTg_free_split (hp genScrSz rowTblLen numRows extScrSz bumpSp remSp : ℕ) :
    Assn.free hp (2 + genScrSz + rowTblLen + numRows + extScrSz + bumpSp + remSp) =
      Assn.free hp 2 *
      Assn.free (hp + 2) genScrSz *
      Assn.free (hp + 2 + genScrSz) rowTblLen *
      Assn.free (hp + 2 + genScrSz + rowTblLen) numRows *
      Assn.free (hp + 2 + genScrSz + rowTblLen + numRows) extScrSz *
      Assn.free (hp + 2 + genScrSz + rowTblLen + numRows + extScrSz) (bumpSp + remSp) := by
  rw [show 2 + genScrSz + rowTblLen + numRows + extScrSz + bumpSp + remSp =
      2 + (genScrSz + (rowTblLen + (numRows + (extScrSz + (bumpSp + remSp))))) by wr_omega]
  repeat rw [Assn.free_add']
  simp only [mul_assoc]

private lemma rocTg_pre_block {hp genScrSz rowTblLen numRows extScrSz : ℕ}
    {rowTbl vecW : List ℕ} (h1 : rowTbl.length = rowTblLen) (h2 : vecW.length = numRows) :
    Assn.block (hp + 2) genScrSz *
    Assn.list (hp + 2 + genScrSz) rowTbl *
    Assn.list (hp + 2 + genScrSz + rowTblLen) vecW *
    Assn.block (hp + 2 + genScrSz + rowTblLen + numRows) extScrSz ≤
    Assn.block (hp + 2) (hp + 2 + genScrSz + rowTblLen + numRows + extScrSz - (hp + 2)) := by
  calc _ ≤ Assn.block (hp + 2) genScrSz *
        Assn.block (hp + 2 + genScrSz) rowTblLen *
        Assn.block (hp + 2 + genScrSz + rowTblLen) numRows *
        Assn.block (hp + 2 + genScrSz + rowTblLen + numRows) extScrSz :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
        (Assn.list_le_block h1)) (Assn.list_le_block h2)) le_rfl
    _ = _ := by
      rw [← Assn.block_add,
        show hp + 2 + genScrSz + rowTblLen = hp + 2 + (genScrSz + rowTblLen) by wr_omega,
        ← Assn.block_add,
        show hp + 2 + (genScrSz + rowTblLen) + numRows = hp + 2 + (genScrSz + rowTblLen + numRows) by wr_omega,
        ← Assn.block_add]
      congr 1; wr_omega

private lemma rocTg_simple_m_le_sq {G : Graph} (hS : G.IsSimple) : G.m ≤ G.n * G.n := by
  let f : Fin G.m → Fin G.n × Fin G.n := fun i =>
    let h := hS.1 _ (List.getElem_mem i.2)
    (⟨(G.edges[i.1]'i.2).1, h.1⟩, ⟨(G.edges[i.1]'i.2).2, h.2⟩)
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : (G.edges[i.1]'i.2).1 = (G.edges[j.1]'j.2).1 := congrArg (fun p => p.1.1) hij
    have h2 : (G.edges[i.1]'i.2).2 = (G.edges[j.1]'j.2).2 := congrArg (fun p => p.2.1) hij
    have heq : G.edges[i.1]'i.2 = G.edges[j.1]'j.2 := Prod.ext h1 h2
    exact Fin.ext ((List.Nodup.getElem_inj_iff hS.2.2.of_map).mp heq)
  simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

private lemma rocTg_const_bounds (a d' : ℕ) :
    let B := folioPreserverBound a d'
    let K := a + d'
    let C := rocTableToGraphConst (a, d')
    1000 ≤ C ∧
    2 + gfRowGenScratch a d' + (rowTable a d').length + (allCanonicalRowSpecs a d').length +
      extractFolioVecScratch a d' + realizeBumpSpace a d' B ≤ C ∧
    realizeCostBound a d' B + 500 ≤ C ∧
    rocRowCountBound a d' + 500 ≤ C ∧
    B * B + 500 ≤ C ∧
    4 * (K * K) + 4 * K + 500 ≤ C ∧
    (allCanonicalRowSpecs a d').length + 2 ^ (K * K) + 500 ≤ C ∧
    maxRowBufLen a d' + 500 ≤ C := by
  intro B K C
  have hnr := allCanonicalRowSpecs_length_le_bound a d'
  have hrt := rowTable_length_le_bound a d'
  have hsp1 : 2 + gfRowGenScratch a d' + (rowTable a d').length + (allCanonicalRowSpecs a d').length +
      extractFolioVecScratch a d' + realizeBumpSpace a d' B ≤ realizeSpaceBound a d' B := by
    unfold realizeSpaceBound; wr_omega
  have hsp2 : gfNumRowsBound a d' ≤ realizeSpaceBound a d' B := by unfold realizeSpaceBound; wr_omega
  have hmb : maxRowBufLen a d' ≤ realizeSpaceBound a d' B := by
    unfold realizeSpaceBound realizeBumpSpace realizeOrderScratch; wr_omega
  have hC_eq : C = realizeSpaceBound a d' B + realizeCostBound a d' B + rocRowCountBound a d' +
      B * B + 2 ^ (K * K) + 4 * (K * K) + 4 * K + 1000 := rfl
  rw [hC_eq]
  clear hC_eq
  generalize B * B = bb
  generalize K * K = kk
  generalize 2 ^ kk = p2
  exact ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

set_option maxHeartbeats 600000 in
/-- Verification of `rocTableToGraphProg` against `tableToGraphSpec`. -/
theorem rocTableToGraph_meets {w : ℕ} {prog : Program} {f genTblP extVecP findBumpP : ℕ}
    (hp : prog.procs[f]? = some (rocTableToGraphProg genTblP extVecP findBumpP))
    (hgen : Meets w prog genTblP ((gfGenRowTableSpec w).withCost fun x _ => gfGenRowTableCost x.1 x.2))
    (hext : Meets w prog extVecP ((extractFolioVecSpec w).withCost fun x _ => extractFolioVecCost x.1 x.2.1 x.2.2))
    (hfind : Meets w prog findBumpP ((findRealizingGraphBumpSpec w).withCost fun x _ =>
      findRealizingGraphBumpCost x.1 x.2.1 x.2.2.1)) :
    Meets w prog f (tableToGraphSpec w (fun p => folioPreserverBound p.1 p.2) rocTableToGraphConst) := by
  sep_enter inp with hG hSlt hfr htblW hadjW hhpW
  wr_set a := inp.S.length
  wr_set d' := inp.d'
  wr_set B := folioPreserverBound a d'
  wr_set K := a + d'
  wr_set genScrSz := gfRowGenScratch a d'
  wr_set rowTblLen := (rowTable a d').length
  wr_set numRows := (allCanonicalRowSpecs a d').length
  wr_set extScrSz := extractFolioVecScratch a d'
  wr_set bumpSp := realizeBumpSpace a d' B
  wr_set tbl := encodeConcreteRows inp.rows
  wr_set bud := rocTableToGraphConst (a, d') * (tbl.length + a * a + 1)
  have hconst_le_bud : rocTableToGraphConst (a, d') ≤ bud := by
    dsimp only [bud]
    calc rocTableToGraphConst (a, d') = rocTableToGraphConst (a, d') * 1 := (Nat.mul_one _).symm
      _ ≤ rocTableToGraphConst (a, d') * (tbl.length + a * a + 1) :=
          Nat.mul_le_mul_left _ (by wr_omega)
  have ⟨hC_1000, hC_sp, hC_co, hC_rc, hC_B2, hC_K2, hC_nr2, hC_mb⟩ := rocTg_const_bounds a d'
  have hconst_lt : rocTableToGraphConst (a, d') < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have htotSp_le_bud : 2 + genScrSz + rowTblLen + numRows + extScrSz + bumpSp ≤ bud := by
    dsimp only [genScrSz, rowTblLen, numRows, extScrSz, bumpSp, B] at *; wr_omega
  wr_set remSp := bud - (2 + genScrSz + rowTblLen + numRows + extScrSz + bumpSp)
  have hbud_eq : bud + inp.r = 2 + genScrSz + rowTblLen + numRows + extScrSz + bumpSp + (remSp + inp.r) := by
    wr_omega
  have hrows_le : inp.rows.length ≤ rocRowCountBound a d' := roc_isFolioRows_length_le hfr
  have hrows_val : ∀ R ∈ inp.rows, R.IsValid a ∧ R.graph.n + 2 < 2 ^ w ∧ R.graph.m + 2 < 2 ^ w := by
    intro R hR
    have h1 := hfr.1 R hR
    have hn : R.graph.n ≤ K := R.graph_n_le_of_detail h1.1 h1.2.1
    have hm : R.graph.m ≤ K * K := le_trans (rocTg_simple_m_le_sq h1.1.1) (Nat.mul_le_mul hn hn)
    have hK_lt : 4 * (K * K) + 4 * K + 500 < 2 ^ w := by dsimp only [K]; wr_omega
    exact ⟨h1.1, by wr_omega, by wr_omega⟩
  have hrows_lenW : inp.rows.length + 2 < 2 ^ w := by wr_omega
  have hgs_eq0 : a + (2 * K + 2) + K * K + K * K + K * K + 2 = genScrSz := by
    unfold genScrSz gfRowGenScratch; rfl
  have hes_eq0 : 4 * (K * K) + 3 * K + 3 * a + 3 = extScrSz := by
    unfold extScrSz extractFolioVecScratch rowIsoScratch; dsimp only [K]; ring
  have hK_W : 4 * ((a + d') * (a + d')) + 4 * (a + d') + 500 < 2 ^ w := by wr_omega
  have hK2_lt : (a + d') * (a + d') < 2 ^ w := by wr_omega
  have h2K2_lt : 2 * (a + d') * (a + d') + 4 < 2 ^ w := by wr_nlinarith
  have hK2W_gen : (a + d') * (a + d') + 4 * (a + d') + 10 < 2 ^ w := by wr_omega
  have hnr2_W : numRows + 2 ^ ((a + d') * (a + d')) + 2 < 2 ^ w := by dsimp only [numRows]; wr_omega
  have hBW : B * B + 4 < 2 ^ w := by dsimp only [B]; wr_omega
  have hmbW : maxRowBufLen a d' + 4 < 2 ^ w := by wr_omega
  have hcost_le : gfGenRowTableCost a d' + extractFolioVecCost a d' (Sum.inl inp.rows) +
      findRealizingGraphBumpCost a d' B + 300 ≤ bud := by
    have he1 : extractFolioVecCost a d' (Sum.inl inp.rows) ≤ extractFolioVecCostBound a d' :=
      extractFolioVecCost_le_bound_rows hfr
    have he2 := extractFolioVecCostBound_le_poly a d'
    have hf1 := findRealizingGraphBumpCost_le_poly a d' B
    have hrc : realizeCostBound a d' B + 500 ≤ rocTableToGraphConst (a, d') := hC_co
    unfold realizeCostBound at hrc
    wr_omega
  -- Existence of a realizing graph `H₀` of order `a ≤ H₀.n ≤ B` from `[KPS, Lemma 6.13]`
  obtain ⟨H₀, hH₀_s, hH₀_ge, hH₀_le, hH₀_adj, hH₀_fol⟩ :=
    tableToGraph_post_satisfiable hG inp.hnd hSlt d'
  have haB : a ≤ B := le_trans hH₀_ge hH₀_le
  have hH₀_match : matchesFolioAndAdj a d' (folioPresenceBools a d' inp.rows)
      (fun i j => folioAdjBool inp.G (inp.S.getD i 0) (inp.S.getD j 0)) H₀ = true :=
    (matchesFolioAndAdj_iff_of_isFolioRows inp.hnd hfr hH₀_ge).mpr ⟨hH₀_adj, hH₀_fol⟩
  have htotW : inp.hp + 2 + genScrSz + rowTblLen + numRows + extScrSz + bumpSp + (remSp + inp.r) < 2 ^ w := by
    wr_omega
  have hadj_len : (namedAdjMatrix inp.G inp.S).length = a * a := namedAdjMatrix_length inp.G inp.S
  clear hC_1000 hC_sp hC_co hC_rc hC_B2 hC_K2 hC_nr2 hC_mb hconst_le_bud hconst_lt hrows_le
  -- Split free memory and convert `namedAdjMatrix` to `flatBoolMat`
  sep_apply (show Assn.list inp.adjPtr (namedAdjMatrix inp.G inp.S) =
      Assn.list inp.adjPtr (flatBoolMat a (fun i j => folioAdjBool inp.G (inp.S.getD i 0) (inp.S.getD j 0))) by
    rw [namedAdjMatrix_eq_flatBoolMat])
  sep_apply (show Assn.free inp.hp (bud + inp.r) =
      Assn.free inp.hp (2 + genScrSz + rowTblLen + numRows + extScrSz + bumpSp + (remSp + inp.r)) by
    rw [hbud_eq])
  sep_apply (rocTg_free_split inp.hp genScrSz rowTblLen numRows extScrSz bumpSp (remSp + inp.r))
  sep_apply (free_le_block inp.hp 2)
  sep_apply (free_le_block (inp.hp + 2 + genScrSz + rowTblLen) numRows)
  sep_apply (free_le_block (inp.hp + 2 + genScrSz + rowTblLen + numRows) extScrSz)
  -- Execute `rocTableToGraphProg`
  sep_step -- K := a + d'
  sep_step -- K2 := K * K
  sep_step -- genScr := hp + 2
  sep_step -- genScrSz := ...
  have hgs_reg : genScrSz_1 = genScrSz := by rw [‹genScrSz_1 = _›, ‹K2 = _›]; exact hgs_eq0
  subst hgs_reg
  sep_step -- rowTblPtr := genScr + genScrSz
  sep_step from (a, d') -- genTblP
  sep_step -- rowTblLen := mem[hp]
  have hrt_reg : rowTblLen_1 = rowTblLen := by rw [‹rowTblLen_1 = _›]; simp [rowTblLen]
  subst hrt_reg
  sep_step -- numRows := mem[hp + 1]
  have hnr_reg : numRows_1 = numRows := by rw [‹numRows_1 = _›]; simp [numRows]
  subst hnr_reg
  sep_step -- vecPtr := rowTblPtr + rowTblLen
  sep_step -- extScr := vecPtr + numRows
  sep_step -- extScrSz := ...
  have hes_reg : extScrSz_1 = extScrSz := by rw [‹extScrSz_1 = _›, ‹K2 = _›]; exact hes_eq0
  subst hes_reg
  have htblW_src : inp.tblPtr + (rowSrcWords (Sum.inl inp.rows)).length < 2 ^ w := htblW
  have hrows_src : (rowSrcRows (Sum.inl inp.rows)).length + 2 < 2 ^ w := hrows_lenW
  sep_step from (a, d', Sum.inl inp.rows) -- extVecP
  sep_apply (show Assn.list (inp.hp + 2 + genScrSz + rowTblLen) (folioPresenceVec a d' inp.rows) =
      Assn.list (inp.hp + 2 + genScrSz + rowTblLen) (boolsToWords (folioPresenceBools a d' inp.rows)) by
    simp [boolsToWords, folioPresenceBools, folioPresenceVec, Function.comp_def])
  sep_step -- outPtr := extScr + extScrSz
  wr_set outP0 := inp.hp + 2 + genScrSz + rowTblLen + numRows + extScrSz
  have houtP_eq : outPtr = outP0 := by dsimp only [outP0]; wr_omega
  subst houtP_eq
  have hvec_len : (folioPresenceBools a d' inp.rows).length = numRows := by simp [folioPresenceBools, numRows]
  have hfind_pre : ∃ H₀ : Graph, H₀.IsSimple ∧ a ≤ H₀.n ∧ H₀.n ≤ B ∧
      (if (1 : ℕ) = 1 then
        matchesFolioAndAdj a d' (folioPresenceBools a d' inp.rows)
          (fun i j => folioAdjBool inp.G (inp.S.getD i 0) (inp.S.getD j 0)) H₀
       else matchesFolio a d' (folioPresenceBools a d' inp.rows) H₀) = true :=
    ⟨H₀, hH₀_s, hH₀_ge, hH₀_le, by simpa using hH₀_match⟩
  sep_step from (a, d', B, 1, fun i j => folioAdjBool inp.G (inp.S.getD i 0) (inp.S.getD j 0),
      folioPresenceBools a d' inp.rows, remSp + inp.r) -- v := findBumpP(...)
  have hH_enc : H.encode.length = 2 + 2 * H.m := by simp [Graph.encode, encPairs, Graph.m]; wr_omega
  sep_step -- hm := mem[outPtr + 1]
  have hhm_reg : hm = H.m := by
    rw [‹hm = _›]; simp [Graph.encode, encPairs, Graph.m]
  subst hhm_reg
  sep_step -- mem[hp] := outPtr
  sep_step -- mem[hp + 1] := 2 + hm + hm
  -- Clean up heap to match `tableToGraphSpec.post`
  have hhdr : Assn.list inp.hp (([rowTblLen, numRows].set 0 outP0).set 1 (2 + H.m + H.m)) =
      (inp.hp ↦ outP0) * (inp.hp + 1 ↦ H.encode.length) := by
    rw [show 2 + H.m + H.m = H.encode.length by wr_omega]; simp [Assn.list]
  sep_apply hhdr
  sep_apply (show Assn.list inp.adjPtr (flatBoolMat a (fun i j => folioAdjBool inp.G (inp.S.getD i 0) (inp.S.getD j 0))) =
      Assn.list inp.adjPtr (namedAdjMatrix inp.G inp.S) by
    rw [namedAdjMatrix_eq_flatBoolMat])
  sep_apply (rocTg_pre_block (hp := inp.hp) (genScrSz := genScrSz) (rowTblLen := rowTblLen)
    (numRows := numRows) (extScrSz := extScrSz) rfl (by simp [boolsToWords, folioPresenceBools, numRows]))
  sep_apply (show Assn.free v (remSp + inp.r) = Assn.free v inp.r * Assn.free (v + inp.r) remSp by
    rw [Nat.add_comm remSp inp.r, Assn.free_add'])
  sep_apply (show Assn.free (v + inp.r) remSp ≤ Assn.gc from
    (Assn.noDebt_list (v + inp.r) (List.replicate remSp 0)).le_gc)
  have hH_match : matchesFolioAndAdj a d' (folioPresenceBools a d' inp.rows)
      (fun i j => folioAdjBool inp.G (inp.S.getD i 0) (inp.S.getD j 0)) H = true := by
    simpa using ‹(if (1 : ℕ) = 1 then _ else _) = true›
  have ⟨hH_adj, hH_fol⟩ := (matchesFolioAndAdj_iff_of_isFolioRows inp.hnd hfr ‹a ≤ H.n›).mp hH_match
  refine SE.ret (EvalsTo.reg 17) rfl rfl ?_
  simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Outcome.value, tableToGraphSpec,
    Assn.iSup_mul]
  refine Assn.le_iSup_of outP0 (Assn.le_iSup_of H ?_)
  have hpure : [a, d', inp.tblPtr, inp.adjPtr, inp.hp] = [inp.S.length, inp.d', inp.tblPtr, inp.adjPtr, inp.hp] ∧
      inp.hp + 2 ≤ outP0 ∧ outP0 + H.encode.length ≤ v ∧ v ≤ inp.hp + bud ∧
      H.IsSimple ∧ inp.S.length ≤ H.n ∧ H.n ≤ folioPreserverBound inp.S.length inp.d' ∧
      (∀ i < inp.S.length, ∀ j < inp.S.length, H.adj.Adj i j ↔ inp.G.adj.Adj (inp.S.getD i 0) (inp.S.getD j 0)) ∧
      folioVia H inp.S.toFinset (fun u => inp.S.idxOf u) (injOn_idxOf_toFinset inp.hnd) inp.d' =
        folio inp.G inp.S.toFinset inp.d' :=
    ⟨rfl, by dsimp only [outP0]; wr_omega, by wr_omega, by dsimp only [outP0] at *; wr_omega,
     ‹H.IsSimple›, ‹a ≤ H.n›, ‹H.n ≤ B›, hH_adj, hH_fol⟩
  rw [eq_true hpure, Assn.pure_true, one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
    simp only [Expr.size]; dsimp only [a, d', B, bud] at hcost_le ⊢; wr_omega)) le_rfl) ?_
  simp only [List.prod_cons, List.prod_nil, mul_one, rowSrcWords]
  generalize Assn.list inp.tblPtr (encodeConcreteRows inp.rows) = _A0
  generalize Assn.list inp.adjPtr (namedAdjMatrix inp.G inp.S) = _A1
  generalize (inp.hp ↦ outP0) = _A2
  generalize (inp.hp + 1 ↦ H.encode.length) = _A3
  generalize Assn.block (inp.hp + 2) (outP0 - (inp.hp + 2)) = _A4
  generalize Assn.list outP0 H.encode = _A5
  generalize Assn.block (outP0 + H.encode.length) (v - (outP0 + H.encode.length)) = _A6
  generalize Assn.free v inp.r = _A7
  exact le_of_eq (by ac_rfl)

/-- Deterministic linkable module for Entry 1 (`rocTableToGraph`). -/
def rocTableToGraphMod : Module String := ⟨[
  ("rocTableToGraph", fun idx => rocTableToGraphProg
    (idx "gfGenRowTable") (idx "rm_extractFolioVec") (idx "rm_findRealizingGraphBump"))
]⟩

theorem rocTableToGraphMod_noRand : rocTableToGraphMod.NoRand := by
  unfold rocTableToGraphMod; wram_no_rand

end MinorDecomp

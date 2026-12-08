module

public import MinorDecomp.Folio.RocRootTraceDfs
public import MinorDecomp.Folio.RocEarlyClique
public import MinorDecomp.Folio.RocRowPrep
public import MinorDecomp.Wram.Incidence
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Root-table witness tracing and model-mode pass for the rows-or-clique step of Lemma 14.1
(`RocRootTrace`)

This file completes the model-mode postorder pass for our formalization of **Lemma 14.1**
(Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026).

After `rocPostorderCore` finishes with `mode = 1` and `flag = 0`, scan the root bag's saved table
`V_r.tbl`. First count the number of entries with `R.detail ≤ d` (`rocCountKeptRootRows`), build
the global incidence structure of `G` (`Wram.incBuild`), and allocate the linear-size output
buffer and lift arena (`rocInitTraceCtx`). Then for each entry `(R, W_J)` of `V_r.tbl` with
`R.detail ≤ d`, trace `R` top-down through the tree decomposition (`rocTraceOneRow`), run
per-branch BFS on `G` (`rocRunBranchBfs`) to build original spanning branch trees, and emit
`R.encode ++ W.encode` (`rocEmitOrigWitness`) into the output folio table (`rocTraceRootTable`).
Wrapping `rocPostorderCore` and `rocTraceRootTable` yields `rocPassModel`, meeting
`rocPassModelSpec w (rocPassModelBud ...)`.

## Main definitions and results
* `rocPrepRowArrays`, `rocPrepRowArrays_meets`: reset per-row scratch arrays and seed the DFS stack.
* `rocBfsAndEmitWit`, `rocBfsAndEmitWit_meets`: run `rocRunBranchBfs` and `rocEmitOrigWitness`.
* `rocTraceKeptRow`, `rocTraceKeptRow_meets`: trace one kept root row `R` into `R.encode ++ W.encode`.
* `rocTraceOneRootEntry`, `rocTraceOneRootEntry_meets`: scan one entry of `V_r.tbl` and trace if
  `R.detail ≤ d`.
* `rocInitTraceCtx`, `rocInitTraceCtx_meets`: build `Wram.incAssn`, count kept rows, and lay out
  scratch/output/lift memory.
* `rocTraceRootTable`, `rocTraceRootTable_meets`: trace all kept root rows and collapse scratch
  memory into the `rocPassModelSpec` block layout.
* `rocPassModel`, `rocPassModel_meets`: full model-mode postorder pass meeting
  `rocPassModelSpec w (rocPassModelBud ...)`.
* `rocRootTraceTopMod`, `rocRootTraceTopMod_noRand`: deterministic `Module String` bundling the
  seven procedures above.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Opaque wrappers, heap/arithmetic helpers, and pure root-table lemmas -/

/-- Opaque assertion wrapper so `sep_step` never unfolds large read-only framing blocks. -/
@[irreducible] private def rtTopOp (A : Assn) : Assn := A

private lemma rtTopOp_eq (A : Assn) : rtTopOp A = A := by
  unfold rtTopOp; rfl

theorem rt_pure_eq_one {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  rw [eq_true h, Assn.pure_true]

theorem rt_le_iSup2_gc {α β : Type*} (a : α) (b : β)
    (F : α → β → Assn) {A : Assn} (h : A ≤ F a b * Assn.gc) :
    A ≤ (⨆ (x : α) (y : β), F x y) * Assn.gc :=
  h.trans (Assn.mul_le_mul_of_le (Assn.le_iSup_of a (Assn.le_iSup_of b le_rfl)) le_rfl)

theorem rt_le_iSup3_gc {α β γ : Type*} (a : α) (b : β) (c : γ)
    (F : α → β → γ → Assn) {A : Assn} (h : A ≤ F a b c * Assn.gc) :
    A ≤ (⨆ (x : α) (y : β) (z : γ), F x y z) * Assn.gc :=
  h.trans (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of a (Assn.le_iSup_of b (Assn.le_iSup_of c le_rfl))) le_rfl)

theorem rt_le_iSup5_gc {α β γ δ ε : Type*} (a : α) (b : β) (c : γ) (d : δ) (e : ε)
    (F : α → β → γ → δ → ε → Assn) {A : Assn} (h : A ≤ F a b c d e * Assn.gc) :
    A ≤ (⨆ (x : α) (y : β) (z : γ) (u : δ) (v : ε), F x y z u v) * Assn.gc :=
  h.trans (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of a (Assn.le_iSup_of b (Assn.le_iSup_of c
      (Assn.le_iSup_of d (Assn.le_iSup_of e le_rfl))))) le_rfl)

theorem rt_le_iSup8_gc {α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ : Type*}
    (x₁ : α₁) (x₂ : α₂) (x₃ : α₃) (x₄ : α₄) (x₅ : α₅) (x₆ : α₆) (x₇ : α₇) (x₈ : α₈)
    (F : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → Assn) {A : Assn}
    (h : A ≤ F x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ * Assn.gc) :
    A ≤ (⨆ (a₁ : α₁) (a₂ : α₂) (a₃ : α₃) (a₄ : α₄) (a₅ : α₅) (a₆ : α₆) (a₇ : α₇) (a₈ : α₈),
      F a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) * Assn.gc :=
  h.trans (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of x₁ (Assn.le_iSup_of x₂ (Assn.le_iSup_of x₃ (Assn.le_iSup_of x₄
      (Assn.le_iSup_of x₅ (Assn.le_iSup_of x₆ (Assn.le_iSup_of x₇ (Assn.le_iSup_of x₈ le_rfl))))))))
    le_rfl)

theorem rt_block_merge {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    Assn.block a (b - a) * Assn.block b (c - b) = Assn.block a (c - a) := by
  have hb : b = a + (b - a) := by wr_omega
  have hsum : (b - a) + (c - b) = c - a := by wr_omega
  rw [← hsum, Assn.block_add, ← hb]

theorem rt_free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n := by
  exact Assn.list_le_block (a := a) (l := List.replicate n 0) List.length_replicate

theorem rt_incAssn_le_block (o : ℕ) {G : Graph} (hG : G.IsValid) :
    Wram.incAssn o (o + G.n + 1) (o + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  unfold Wram.incAssn Assn.adj
  have h1 := Assn.list_le_block (a := o) (l := offsets G.n (Wram.incNbrList G))
    (length_offsets G.n (Wram.incNbrList G))
  have h2 := Assn.list_le_block (a := o + G.n + 1) (l := targets G.n (Wram.incNbrList G))
    (Wram.length_targets_incNbrList hG)
  have h3 := Assn.list_le_block (a := o + G.n + 1 + (G.m + G.m))
    (l := targets G.n (Wram.incEidList G))
    (by rw [length_targets, Wram.start_incEidList_eq, Wram.start_incNbrList_eq hG])
  calc Assn.list o (offsets G.n (Wram.incNbrList G)) *
        Assn.list (o + G.n + 1) (targets G.n (Wram.incNbrList G)) *
        Assn.list (o + G.n + 1 + (G.m + G.m)) (targets G.n (Wram.incEidList G))
      ≤ Assn.block o (G.n + 1) *
        Assn.block (o + G.n + 1) (G.m + G.m) *
        Assn.block (o + G.n + 1 + (G.m + G.m)) (G.m + G.m) := by gcongr
    _ = Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
        rw [show o + G.n + 1 = o + (G.n + 1) by wr_omega, ← Assn.block_add,
          show o + (G.n + 1) + (G.m + G.m) = o + (G.n + 1 + (G.m + G.m)) by wr_omega,
          ← Assn.block_add]

theorem rt_rocCfgAssn_factor (eBound : ℕ × ℕ → ℕ) (cfgPtr mode h a d : ℕ) :
    ∃ rest : Assn,
      rocCfgAssn eBound cfgPtr mode h a d =
        ((cfgPtr + 2) ↦ a) * ((cfgPtr + 3) ↦ d) *
        ((cfgPtr + 4) ↦ rowsOrCliqueD' d h) *
        ((cfgPtr + 7) ↦ rocEMaxOf eBound (rowsOrCliqueM h a) (rowsOrCliqueD' d h)) *
        rest := by
  unfold rocCfgAssn
  simp only [Assn.list_cons, Assn.list_nil, mul_one]
  refine ⟨(cfgPtr ↦ mode) * ((cfgPtr + 1) ↦ h) *
    ((cfgPtr + 5) ↦ rowsOrCliqueM h a) * ((cfgPtr + 6) ↦ rowsOrCliqueT h) *
    ((cfgPtr + 8) ↦ (rowsOrCliqueT h * rowsOrCliqueT h *
      max (rowsOrCliqueM h a) (rocEMaxOf eBound (rowsOrCliqueM h a) (rowsOrCliqueD' d h) + 1))) *
    ((cfgPtr + 9) ↦ apexGridOrder h (rowsOrCliqueT h * rowsOrCliqueT h *
      max (rowsOrCliqueM h a) (rocEMaxOf eBound (rowsOrCliqueM h a) (rowsOrCliqueD' d h) + 1))), ?_⟩
  rw [show cfgPtr + 1 + 1 = cfgPtr + 2 by wr_omega,
      show cfgPtr + 2 + 1 = cfgPtr + 3 by wr_omega,
      show cfgPtr + 3 + 1 = cfgPtr + 4 by wr_omega,
      show cfgPtr + 5 + 1 = cfgPtr + 6 by wr_omega,
      show cfgPtr + 6 + 1 = cfgPtr + 7 by wr_omega,
      show cfgPtr + 7 + 1 = cfgPtr + 8 by wr_omega,
      show cfgPtr + 8 + 1 = cfgPtr + 9 by wr_omega]
  ac_rfl

theorem rt_list_split_at (a : ℕ) (xs : List ℕ) (b : ℕ) (hb : b ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take b) * Assn.list (a + b) (xs.drop b) := by
  conv_lhs => rw [← List.take_append_drop b xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hb]

theorem rt_isBranchTree_length_le {G : Graph} {B : Finset ℕ} {Q T : List ℕ}
    (hnd : Q.Nodup) (hfin : Q.toFinset = B) (hBT : IsBranchTree G B T) :
    T.length ≤ Q.length := by
  have hcard : Q.length = B.card := by
    rw [← hfin, List.toFinset_card_of_nodup hnd]
  have h1 : T.length + 1 = B.card := hBT.2.2.2.1
  wr_omega

theorem rt_row_and_wit_bound {G : Graph} {a d : ℕ} {R : ConcreteRow}
    (hR : R.IsValid a) (hdet : R.detail ≤ d) :
    R.encode.length + (2 * G.n + 2 * R.graph.n + R.graph.m + 3) ≤ rocMaxWitEntryLen G.n a d := by
  have hn : R.graph.n ≤ a + d := concreteRow_n_le_of_detail hR hdet
  have hm : R.graph.m ≤ (a + d) * (a + d) :=
    le_trans (graph_isSimple_m_le_sq hR.1) (Nat.mul_le_mul hn hn)
  have hrow := roc_concreteRow_encode_length_le hR hdet
  unfold rocMaxWitEntryLen
  have h2 : 2 * (a + d) * (a + d) = 2 * ((a + d) * (a + d)) := by ring
  have h4 : 4 * (a + d) * (a + d) = 4 * ((a + d) * (a + d)) := by ring
  wr_omega

theorem rt_entry_ge_six (e : ConcreteRow × RowWitness) :
    6 ≤ e.1.encode.length + e.2.encode.length := by
  have h1 : 3 ≤ e.1.encode.length := by
    unfold ConcreteRow.encode; rw [List.length_append, graph_encode_length, encLists_length_eq]; wr_omega
  have h2 : 3 ≤ e.2.encode.length := by
    unfold RowWitness.encode encList
    simp only [List.length_append, List.length_cons, encLists_length_eq]; wr_omega
  wr_omega

theorem rt_flat_split_at (tblPtr : ℕ) (entries : List (ConcreteRow × RowWitness))
    (i : ℕ) (hi : i < entries.length) :
    let e := entries[i]'hi
    let pref := (entries.take i).flatMap fun x => x.1.encode ++ x.2.encode
    let suf := (entries.drop (i + 1)).flatMap fun x => x.1.encode ++ x.2.encode
    Assn.list tblPtr (encodeFolioTable entries) =
      (tblPtr ↦ entries.length) *
      Assn.list (tblPtr + 1) pref *
      Assn.list (tblPtr + 1 + pref.length) e.1.encode *
      Assn.list (tblPtr + 1 + pref.length + e.1.encode.length) e.2.encode *
      Assn.list (tblPtr + 1 + pref.length + e.1.encode.length + e.2.encode.length) suf := by
  intro e pref suf
  have hsp : entries = entries.take i ++ (e :: entries.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  unfold encodeFolioTable
  rw [Assn.list_cons]
  conv_lhs => arg 2; rw [hsp]
  rw [List.flatMap_append, List.flatMap_cons, Assn.list_append, Assn.list_append, Assn.list_append]
  have hlen1 : (e.1.encode ++ e.2.encode).length = e.1.encode.length + e.2.encode.length :=
    List.length_append
  rw [hlen1]
  dsimp only [pref, suf, e]
  rw [show tblPtr + 1 + ((List.take i entries).flatMap fun x => x.1.encode ++ x.2.encode).length +
        ((entries[i]'hi).1.encode.length + (entries[i]'hi).2.encode.length) =
      tblPtr + 1 + ((List.take i entries).flatMap fun x => x.1.encode ++ x.2.encode).length +
        (entries[i]'hi).1.encode.length + (entries[i]'hi).2.encode.length by wr_omega]
  ac_rfl

theorem rt_flat_prefix_len_succ (entries : List (ConcreteRow × RowWitness))
    (i : ℕ) (hi : i < entries.length) :
    ((entries.take (i + 1)).flatMap fun x => x.1.encode ++ x.2.encode).length =
      ((entries.take i).flatMap fun x => x.1.encode ++ x.2.encode).length +
      (entries[i]'hi).1.encode.length + (entries[i]'hi).2.encode.length := by
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton,
    List.length_append, List.length_append]
  wr_omega

theorem rt_root_kept_count_le {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) :
    let Vr := rocModelBagView hG hXnd out hinv hfl0 out.r.1 out.r.2
    (Vr.tbl.filter fun e => decide (e.1.detail ≤ d)).length ≤ rocRowCountBound X.length d := by
  intro Vr
  have hfol := rocModelRoot_folio_rows hG hXnd out hinv hfl0
  have hfilt := hfol.filter_detail_le (d := d) (le_max_left d h)
  have hlen := roc_isFolioRows_length_le hfilt
  have heq : ((Vr.tbl.map Prod.fst).filter fun R => decide (R.detail ≤ d)).length =
      (Vr.tbl.filter fun e => decide (e.1.detail ≤ d)).length := by
    rw [List.filter_map]; simp [Function.comp_def]
  rw [← heq]; exact hlen

theorem rt_root_tbl_length_le {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) :
    let Vr := rocModelBagView hG hXnd out hinv hfl0 out.r.1 out.r.2
    (encodeFolioTable Vr.tbl).length ≤ st.curHp - baseCur := by
  intro Vr
  have hsum := rocModel_sum_tbl_length_le out hinv hfl0
  have hmem : (st.recs out.r.1).tbl.length ≤
      ((List.range out.D.k).map fun u => (st.recs u).tbl.length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨out.r.1, List.mem_range.mpr out.r.2, rfl⟩)
  have heq : encodeFolioTable Vr.tbl = (st.recs out.r.1).tbl :=
    rocModelBagView_tbl_encode hG hXnd out hinv hfl0 out.r.2
  rw [heq]; wr_omega

theorem rt_descPtr_add13_le_curHp {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) {u : ℕ} (hu : u < out.D.k) :
    st.descPtrs.getD u 0 + 13 ≤ st.curHp := by
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  wr_set postOrd := postorderList out.D.k out.dist
  have hpo_len : postOrd.length = out.D.k := postorderList_length hk_pos out.dist
  have hpo_perm : postOrd.Perm (List.range out.D.k) := postorderList_perm hk_pos out.dist
  have hu_mem : u ∈ postOrd := hpo_perm.mem_iff.mpr (List.mem_range.mpr hu)
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hu_mem
  have hidx_k : idx < out.D.k := by wr_omega
  have hgetD : postOrd.getD idx 0 = u := by rw [List.getD_eq_getElem _ _ hidx, hget]
  obtain ⟨hrecs, _, hpos⟩ := hinv.2.2.2.2.2.2.1 hfl0
  have hmono : ∀ j < out.D.k, (st.recs (postOrd.getD j 0)).hpEnd ≤ st.curHp := by
    have hstep : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ < out.D.k →
        (st.recs (postOrd.getD j₁ 0)).hpEnd ≤ (st.recs (postOrd.getD j₂ 0)).hpEnd := by
      intro j₁ j₂ hle hj2
      induction j₂ with
      | zero => have : j₁ = 0 := by wr_omega
                subst this; exact le_rfl
      | succ m ih =>
        by_cases hEq : j₁ = m + 1
        · subst hEq; exact le_rfl
        · have h1 := ih (by wr_omega) (by wr_omega)
          have hr := hrecs (m + 1) hj2
          have hbs := hr.1
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hbs
          have h2 : (st.recs (postOrd.getD (m + 1) 0)).bagStart ≤
              (st.recs (postOrd.getD (m + 1) 0)).hpEnd := hr.2.1
          rw [hbs] at h2
          exact le_trans h1 h2
    intro j hj
    have hcur := (hpos hk_pos).1
    rw [hcur]
    exact hstep j (out.D.k - 1) (by wr_omega) (by wr_omega)
  have hrec_u := rocModelRec_of_postInv out hinv hfl0 hu
  have hdp := hrec_u.1
  have hval := hrec_u.2.2.1
  have hhp1 : (st.recs u).bagStart + (sepFun X out.r.1 out.high (bagFun out.D) u).length + 13 ≤
      (st.recs u).hp1 := by
    have := hval.1; wr_omega
  have hhpEnd : (st.recs u).hp1 ≤ (st.recs u).hpEnd := by
    have := hval.2.1; have := hval.2.2.1; have := hval.2.2.2.1; wr_omega
  have hle_cur := hmono idx hidx_k
  rw [hgetD] at hle_cur
  wr_omega

theorem rt_root_tbl_end_le_curHp {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) :
    let Vr := rocModelBagView hG hXnd out hinv hfl0 out.r.1 out.r.2
    (st.recs out.r.1).tblPtr + (encodeFolioTable Vr.tbl).length ≤ st.curHp := by
  intro Vr
  have hrec_r := rocModelRec_of_postInv out hinv hfl0 out.r.2
  have hval := hrec_r.2.2.1
  have hle1 : (st.recs out.r.1).tblPtr + (st.recs out.r.1).tbl.length ≤ (st.recs out.r.1).hp2 :=
    hval.2.2.1
  have hle2 : (st.recs out.r.1).hpEnd = (st.recs out.r.1).hp2 :=
    hval.2.2.2.2.2.2.2.2.2.2.2 rfl
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  have hcur := ((hinv.2.2.2.2.2.2.1 hfl0).2.2 hk_pos).1
  rw [rocPostorder_last_eq_root out] at hcur
  have heq : encodeFolioTable Vr.tbl = (st.recs out.r.1).tbl :=
    rocModelBagView_tbl_encode hG hXnd out hinv hfl0 out.r.2
  rw [heq]; wr_omega

/-! ## Section 2: `rocPrepRowArrays` and `rocBfsAndEmitWit` -/

/-- The 18-word read-only root-tracing context record at `rtCtx`. -/
def rocRtCtxList (d n rBag oG bG eG brIdA visA vBufA teBufA rootsA qLensA tLensA jArrA
    bfsMeta stkBagA stkReqA trCtx : ℕ) : List ℕ :=
  [d, n, rBag, oG, bG, eG, brIdA, visA, vBufA, teBufA, rootsA, qLensA, tLensA, jArrA,
   bfsMeta, stkBagA, stkReqA, trCtx]

theorem rt_rtCtx_split (p d n rBag oG bG eG brIdA visA vBufA teBufA rootsA qLensA tLensA
    jArrA bfsMeta stkBagA stkReqA trCtx : ℕ) :
    Assn.list p (rocRtCtxList d n rBag oG bG eG brIdA visA vBufA teBufA rootsA qLensA tLensA
      jArrA bfsMeta stkBagA stkReqA trCtx) =
    (p ↦ d) * ((p + 1) ↦ n) * ((p + 2) ↦ rBag) * ((p + 3) ↦ oG) * ((p + 4) ↦ bG) *
    ((p + 5) ↦ eG) * ((p + 6) ↦ brIdA) * ((p + 7) ↦ visA) * ((p + 8) ↦ vBufA) *
    ((p + 9) ↦ teBufA) * ((p + 10) ↦ rootsA) * ((p + 11) ↦ qLensA) * ((p + 12) ↦ tLensA) *
    ((p + 13) ↦ jArrA) * ((p + 14) ↦ bfsMeta) * ((p + 15) ↦ stkBagA) *
    ((p + 16) ↦ stkReqA) * ((p + 17) ↦ trCtx) := by
  unfold rocRtCtxList
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]
  norm_num only
  simp only [mul_assoc]

/-- Reset per-row scratch arrays (`brId, vis, vBuf, teBuf, qLens[0..b), tLens[0..b), bfsMeta`),
seed the root DFS stack entry `(rBag, liftCur)`, update `trCtx[2..3] := [b, m0]`, and initialize
`st2[0..1] := [1, liftHp1]`. -/
wram_def rocPrepRowArrays (fillP : ℕ) (rtCtx, trCtx, b, m0, liftCur, liftHp1, st2) {
  n := mem[rtCtx + 1]
  rBag := mem[rtCtx + 2]
  brIdA := mem[rtCtx + 6]
  visA := mem[rtCtx + 7]
  vBufA := mem[rtCtx + 8]
  teBufA := mem[rtCtx + 9]
  qLensA := mem[rtCtx + 11]
  tLensA := mem[rtCtx + 12]
  bfsMeta := mem[rtCtx + 14]
  stkBagA := mem[rtCtx + 15]
  stkReqA := mem[rtCtx + 16]
  ign := fillP(brIdA, n, 0)
  ign := fillP(visA, n, 0)
  ign := fillP(vBufA, n, 0)
  ign := fillP(teBufA, n, 0)
  ign := fillP(qLensA, b, 0)
  ign := fillP(tLensA, b, 0)
  mem[bfsMeta] := 0
  mem[bfsMeta + 1] := 0
  mem[stkBagA] := rBag
  mem[stkReqA] := liftCur
  mem[trCtx + 2] := b
  mem[trCtx + 3] := m0
  mem[st2] := 1
  mem[st2 + 1] := liftHp1
  return 0
}

structure RocPrepRowArrInput where
  d : ℕ
  n : ℕ
  rBag : ℕ
  oG : ℕ
  bG : ℕ
  eG : ℕ
  brIdA : ℕ
  visA : ℕ
  vBufA : ℕ
  teBufA : ℕ
  rootsA : ℕ
  qLensA : ℕ
  tLensA : ℕ
  jArrA : ℕ
  bfsMeta : ℕ
  stkBagA : ℕ
  stkReqA : ℕ
  rtCtx : ℕ
  trCtx : ℕ
  st2 : ℕ
  b : ℕ
  m0 : ℕ
  liftCur : ℕ
  liftHp1 : ℕ
  brId : List ℕ
  vis : List ℕ
  vBuf : List ℕ
  teBuf : List ℕ
  qLens : List ℕ
  tLens : List ℕ
  om : List ℕ
  stkBag : List ℕ
  stkReq : List ℕ
  trPre : List ℕ
  trB0 : ℕ
  trM0 : ℕ
  trSuf : List ℕ
  s0 : ℕ
  s1 : ℕ

def RocPrepRowArrPre (w : ℕ) (inp : RocPrepRowArrInput) : Prop :=
  inp.brId.length = inp.n ∧
  inp.vis.length = inp.n ∧
  inp.vBuf.length = inp.n ∧
  inp.teBuf.length = inp.n ∧
  inp.b ≤ inp.qLens.length ∧
  inp.b ≤ inp.tLens.length ∧
  inp.om.length = 2 ∧
  0 < inp.stkBag.length ∧
  0 < inp.stkReq.length ∧
  inp.trPre.length = 2 ∧
  inp.rtCtx + 18 < 2 ^ w ∧
  inp.bfsMeta + 2 < 2 ^ w ∧
  inp.trCtx + 4 < 2 ^ w ∧
  inp.st2 + 2 < 2 ^ w ∧
  1 < 2 ^ w

def rocPrepRowArraysCost (n b : ℕ) : ℕ :=
  60 * n + 35 * b + 240

def rocPrepRowArraysSpec (w : ℕ) : Spec RocPrepRowArrInput where
  pre := fun inp args =>
    let rtL := rocRtCtxList inp.d inp.n inp.rBag inp.oG inp.bG inp.eG inp.brIdA inp.visA
      inp.vBufA inp.teBufA inp.rootsA inp.qLensA inp.tLensA inp.jArrA inp.bfsMeta
      inp.stkBagA inp.stkReqA inp.trCtx
    ⌜args = [inp.rtCtx, inp.trCtx, inp.b, inp.m0, inp.liftCur, inp.liftHp1, inp.st2] ∧
      RocPrepRowArrPre w inp⌝ *
    Assn.list inp.rtCtx rtL *
    Assn.list inp.brIdA inp.brId *
    Assn.list inp.visA inp.vis *
    Assn.list inp.vBufA inp.vBuf *
    Assn.list inp.teBufA inp.teBuf *
    Assn.list inp.qLensA inp.qLens *
    Assn.list inp.tLensA inp.tLens *
    Assn.list inp.bfsMeta inp.om *
    Assn.list inp.stkBagA inp.stkBag *
    Assn.list inp.stkReqA inp.stkReq *
    Assn.list inp.trCtx (inp.trPre ++ [inp.trB0, inp.trM0] ++ inp.trSuf) *
    (inp.st2 ↦ inp.s0) * ((inp.st2 + 1) ↦ inp.s1) *
    $ (rocPrepRowArraysCost inp.n inp.b : ℤ)
  post := fun inp args v =>
    let rtL := rocRtCtxList inp.d inp.n inp.rBag inp.oG inp.bG inp.eG inp.brIdA inp.visA
      inp.vBufA inp.teBufA inp.rootsA inp.qLensA inp.tLensA inp.jArrA inp.bfsMeta
      inp.stkBagA inp.stkReqA inp.trCtx
    ⌜args = [inp.rtCtx, inp.trCtx, inp.b, inp.m0, inp.liftCur, inp.liftHp1, inp.st2] ∧ v = 0⌝ *
    Assn.list inp.rtCtx rtL *
    Assn.list inp.brIdA (List.replicate inp.n 0) *
    Assn.list inp.visA (List.replicate inp.n 0) *
    Assn.list inp.vBufA (List.replicate inp.n 0) *
    Assn.list inp.teBufA (List.replicate inp.n 0) *
    Assn.list inp.qLensA (List.replicate inp.b 0 ++ inp.qLens.drop inp.b) *
    Assn.list inp.tLensA (List.replicate inp.b 0 ++ inp.tLens.drop inp.b) *
    Assn.list inp.bfsMeta [0, 0] *
    Assn.list inp.stkBagA (inp.stkBag.set 0 inp.rBag) *
    Assn.list inp.stkReqA (inp.stkReq.set 0 inp.liftCur) *
    Assn.list inp.trCtx (inp.trPre ++ [inp.b, inp.m0] ++ inp.trSuf) *
    (inp.st2 ↦ 1) * ((inp.st2 + 1) ↦ inp.liftHp1)

theorem rocPrepRowArrays_meets {w : ℕ} {p : Program} {f fillP : ℕ}
    (hp : p.procs[f]? = some (rocPrepRowArrays fillP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f (rocPrepRowArraysSpec w) := by
  sep_enter inp with hPre
  rcases hPre with ⟨hbrL, hvisL, hvbL, hteL, hqL, htL, homL, hsbPos, hsrPos, htrPreL,
    hrtW, hbmW, htrW, hstW, hw1⟩
  have hrt_sp : Assn.list inp.rtCtx (rocRtCtxList inp.d inp.n inp.rBag inp.oG inp.bG inp.eG
      inp.brIdA inp.visA inp.vBufA inp.teBufA inp.rootsA inp.qLensA inp.tLensA inp.jArrA
      inp.bfsMeta inp.stkBagA inp.stkReqA inp.trCtx) =
      ((inp.rtCtx + 1) ↦ inp.n) * ((inp.rtCtx + 2) ↦ inp.rBag) *
      ((inp.rtCtx + 6) ↦ inp.brIdA) * ((inp.rtCtx + 7) ↦ inp.visA) *
      ((inp.rtCtx + 8) ↦ inp.vBufA) * ((inp.rtCtx + 9) ↦ inp.teBufA) *
      ((inp.rtCtx + 11) ↦ inp.qLensA) * ((inp.rtCtx + 12) ↦ inp.tLensA) *
      ((inp.rtCtx + 14) ↦ inp.bfsMeta) * ((inp.rtCtx + 15) ↦ inp.stkBagA) *
      ((inp.rtCtx + 16) ↦ inp.stkReqA) *
      rtTopOp ((inp.rtCtx ↦ inp.d) * ((inp.rtCtx + 3) ↦ inp.oG) * ((inp.rtCtx + 4) ↦ inp.bG) *
        ((inp.rtCtx + 5) ↦ inp.eG) * ((inp.rtCtx + 10) ↦ inp.rootsA) *
        ((inp.rtCtx + 13) ↦ inp.jArrA) * ((inp.rtCtx + 17) ↦ inp.trCtx)) := by
    rw [rt_rtCtx_split, rtTopOp_eq]; ac_rfl
  obtain ⟨qPref, hqPref_eq, hqPref_len⟩ : ∃ l, l = inp.qLens.take inp.b ∧ l.length = inp.b :=
    ⟨inp.qLens.take inp.b, rfl, by rw [List.length_take, Nat.min_eq_left hqL]⟩
  obtain ⟨tPref, htPref_eq, htPref_len⟩ : ∃ l, l = inp.tLens.take inp.b ∧ l.length = inp.b :=
    ⟨inp.tLens.take inp.b, rfl, by rw [List.length_take, Nat.min_eq_left htL]⟩
  have hq_sp : Assn.list inp.qLensA inp.qLens =
      Assn.list inp.qLensA qPref * Assn.list (inp.qLensA + inp.b) (inp.qLens.drop inp.b) := by
    rw [hqPref_eq]; exact rt_list_split_at inp.qLensA inp.qLens inp.b hqL
  have ht_sp : Assn.list inp.tLensA inp.tLens =
      Assn.list inp.tLensA tPref * Assn.list (inp.tLensA + inp.b) (inp.tLens.drop inp.b) := by
    rw [htPref_eq]; exact rt_list_split_at inp.tLensA inp.tLens inp.b htL
  obtain ⟨om0, om1, hom_eq⟩ : ∃ x y, inp.om = [x, y] := by
    cases h : inp.om with
    | nil => simp [h] at homL
    | cons x tl =>
      cases h2 : tl with
      | nil => simp [h, h2] at homL
      | cons y tl2 =>
        cases h3 : tl2 with
        | nil => exact ⟨x, y, rfl⟩
        | cons _ _ => simp [h, h2, h3] at homL
  have hom_sp : Assn.list inp.bfsMeta inp.om = (inp.bfsMeta ↦ om0) * ((inp.bfsMeta + 1) ↦ om1) := by
    rw [hom_eq, Assn.list_cons, Assn.list_cons, Assn.list_nil, mul_one]
  have htr_sp : Assn.list inp.trCtx (inp.trPre ++ [inp.trB0, inp.trM0] ++ inp.trSuf) =
      Assn.list inp.trCtx inp.trPre *
      ((inp.trCtx + 2) ↦ inp.trB0) * ((inp.trCtx + 3) ↦ inp.trM0) *
      Assn.list (inp.trCtx + 4) inp.trSuf := by
    rw [List.append_assoc, Assn.list_append, htrPreL]
    simp only [List.cons_append, List.nil_append, Assn.list_cons]
    rw [show inp.trCtx + 2 + 1 = inp.trCtx + 3 by wr_omega,
      show inp.trCtx + 3 + 1 = inp.trCtx + 4 by wr_omega]
    ac_rfl
  sep_apply hrt_sp
  sep_apply hq_sp
  sep_apply ht_sp
  sep_apply hom_sp
  sep_apply htr_sp
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply hrt_sp.symm
  -- Bundle all non-`fillP` atoms into one opaque frame so each `fillP` call only scans 7 atoms
  let fillFrame : Assn :=
    Assn.list inp.rtCtx (rocRtCtxList inp.d inp.n inp.rBag inp.oG inp.bG inp.eG inp.brIdA inp.visA
      inp.vBufA inp.teBufA inp.rootsA inp.qLensA inp.tLensA inp.jArrA inp.bfsMeta
      inp.stkBagA inp.stkReqA inp.trCtx) *
    Assn.list (inp.qLensA + inp.b) (inp.qLens.drop inp.b) *
    Assn.list (inp.tLensA + inp.b) (inp.tLens.drop inp.b) *
    (inp.bfsMeta ↦ om0) * ((inp.bfsMeta + 1) ↦ om1) *
    Assn.list inp.stkBagA inp.stkBag *
    Assn.list inp.stkReqA inp.stkReq *
    Assn.list inp.trCtx inp.trPre *
    ((inp.trCtx + 2) ↦ inp.trB0) * ((inp.trCtx + 3) ↦ inp.trM0) *
    Assn.list (inp.trCtx + 4) inp.trSuf *
    (inp.st2 ↦ inp.s0) * ((inp.st2 + 1) ↦ inp.s1)
  have hff_eq :
      Assn.list inp.rtCtx (rocRtCtxList inp.d inp.n inp.rBag inp.oG inp.bG inp.eG inp.brIdA inp.visA
        inp.vBufA inp.teBufA inp.rootsA inp.qLensA inp.tLensA inp.jArrA inp.bfsMeta
        inp.stkBagA inp.stkReqA inp.trCtx) *
      Assn.list (inp.qLensA + inp.b) (inp.qLens.drop inp.b) *
      Assn.list (inp.tLensA + inp.b) (inp.tLens.drop inp.b) *
      (inp.bfsMeta ↦ om0) * ((inp.bfsMeta + 1) ↦ om1) *
      Assn.list inp.stkBagA inp.stkBag *
      Assn.list inp.stkReqA inp.stkReq *
      Assn.list inp.trCtx inp.trPre *
      ((inp.trCtx + 2) ↦ inp.trB0) * ((inp.trCtx + 3) ↦ inp.trM0) *
      Assn.list (inp.trCtx + 4) inp.trSuf *
      (inp.st2 ↦ inp.s0) * ((inp.st2 + 1) ↦ inp.s1) = rtTopOp fillFrame :=
    (rtTopOp_eq _).symm
  sep_apply hff_eq
  sep_step from (inp.brId, 0)
  · sep_step from (inp.vis, 0)
    · sep_step from (inp.vBuf, 0)
      · sep_step from (inp.teBuf, 0)
        · sep_step from (qPref, 0)
          · sep_step from (tPref, 0)
            · sep_apply hff_eq.symm
              sep_step -- mem[bfsMeta] := 0
              sep_step -- mem[bfsMeta + 1] := 0
              sep_step -- mem[stkBagA] := rBag
              sep_step -- mem[stkReqA] := liftCur
              sep_step -- mem[trCtx + 2] := b
              sep_step -- mem[trCtx + 3] := m0
              sep_step -- mem[st2] := 1
              sep_step -- mem[st2 + 1] := liftHp1
              have hq_m : Assn.list inp.qLensA (List.replicate qPref.length 0) *
                  Assn.list (inp.qLensA + inp.b) (inp.qLens.drop inp.b) =
                  Assn.list inp.qLensA (List.replicate inp.b 0 ++ inp.qLens.drop inp.b) := by
                rw [hqPref_len, Assn.list_append, List.length_replicate]
              have ht_m : Assn.list inp.tLensA (List.replicate tPref.length 0) *
                  Assn.list (inp.tLensA + inp.b) (inp.tLens.drop inp.b) =
                  Assn.list inp.tLensA (List.replicate inp.b 0 ++ inp.tLens.drop inp.b) := by
                rw [htPref_len, Assn.list_append, List.length_replicate]
              have hom_m : (inp.bfsMeta ↦ 0) * ((inp.bfsMeta + 1) ↦ 0) =
                  Assn.list inp.bfsMeta [0, 0] := by
                simp only [Assn.list_cons, Assn.list_nil, mul_one]
              have htr_m : Assn.list inp.trCtx inp.trPre *
                  ((inp.trCtx + 2) ↦ inp.b) * ((inp.trCtx + 3) ↦ inp.m0) *
                  Assn.list (inp.trCtx + 4) inp.trSuf =
                  Assn.list inp.trCtx (inp.trPre ++ [inp.b, inp.m0] ++ inp.trSuf) := by
                rw [List.append_assoc, Assn.list_append, htrPreL]
                simp only [List.cons_append, List.nil_append, Assn.list_cons]
                rw [show inp.trCtx + 2 + 1 = inp.trCtx + 3 by wr_omega,
                  show inp.trCtx + 3 + 1 = inp.trCtx + 4 by wr_omega]
                ac_rfl
              sep_apply hq_m
              sep_apply ht_m
              sep_apply hom_m
              sep_apply htr_m
              refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
              dsimp only [argRegs, Outcome.value, rocPrepRowArraysSpec, Expr.size]
              rw [rt_pure_eq_one (⟨rfl, rfl⟩ : _ = _ ∧ (0 : ℕ) = 0), one_mul]
              rw [hbrL, hvisL, hvbL, hteL, hqPref_len, htPref_len]
              simp only [List.prod_cons, List.prod_nil, mul_one]
              rw [mul_comm ($ _)]
              exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl))
                (Assn.credits_le_gc (by unfold rocPrepRowArraysCost; wr_omega))

/-- Run `rocRunBranchBfs` on the traced `(brId, roots)` and emit the resulting `RowWitness` at
`dst` via `rocEmitOrigWitness`, returning `dst + W.encode.length`. -/
wram_def rocBfsAndEmitWit (bfsP emitWitP : ℕ) (rtCtx, b, m0, dst) {
  oG := mem[rtCtx + 3]
  bG := mem[rtCtx + 4]
  eG := mem[rtCtx + 5]
  brIdA := mem[rtCtx + 6]
  visA := mem[rtCtx + 7]
  vBufA := mem[rtCtx + 8]
  teBufA := mem[rtCtx + 9]
  rootsA := mem[rtCtx + 10]
  qLensA := mem[rtCtx + 11]
  tLensA := mem[rtCtx + 12]
  jArrA := mem[rtCtx + 13]
  bfsMeta := mem[rtCtx + 14]
  ign := bfsP(b, oG, bG, eG, brIdA, visA, vBufA, teBufA, rootsA, qLensA, tLensA, bfsMeta)
  outEnd := emitWitP(b, m0, vBufA, teBufA, qLensA, tLensA, jArrA, dst)
  return outEnd
}

structure RocBfsEmitInput where
  G : Graph
  Bs : List (Finset ℕ)
  brId : List ℕ
  roots : List ℕ
  qDrop : List ℕ
  tDrop : List ℕ
  jArr : List ℕ
  d : ℕ
  rBag : ℕ
  oG : ℕ
  bG : ℕ
  eG : ℕ
  brIdA : ℕ
  visA : ℕ
  vBufA : ℕ
  teBufA : ℕ
  rootsA : ℕ
  qLensA : ℕ
  tLensA : ℕ
  jArrA : ℕ
  bfsMeta : ℕ
  stkBagA : ℕ
  stkReqA : ℕ
  trCtx : ℕ
  rtCtx : ℕ
  m0 : ℕ
  dst : ℕ
  freeCap : ℕ

def RocBfsEmitPre (w : ℕ) (inp : RocBfsEmitInput) : Prop :=
  inp.G.IsValid ∧
  inp.brId.length = inp.G.n ∧
  inp.Bs.length ≤ inp.roots.length ∧
  inp.m0 ≤ inp.jArr.length ∧
  (∀ u (hu : u < inp.Bs.length),
    inp.Bs[u]'hu ⊆ Finset.range inp.G.n ∧ inp.G.IsConnectedSet ((inp.Bs[u]'hu) : Set ℕ) ∧
    inp.roots.getD u 0 ∈ inp.Bs[u]'hu ∧
    ∀ v < inp.G.n, inp.brId.getD v 0 = u + 1 ↔ v ∈ inp.Bs[u]'hu) ∧
  (∀ u (hu : u < inp.Bs.length) v (hv : v < inp.Bs.length),
    u ≠ v → Disjoint (inp.Bs[u]'hu) (inp.Bs[v]'hv)) ∧
  2 * inp.G.n + 2 * inp.Bs.length + inp.m0 + 3 ≤ inp.freeCap ∧
  inp.rtCtx + 18 < 2 ^ w ∧
  inp.G.n < 2 ^ w ∧
  inp.Bs.length + 1 < 2 ^ w ∧
  inp.bfsMeta + 2 < 2 ^ w ∧
  inp.vBufA + inp.G.n < 2 ^ w ∧
  inp.teBufA + inp.G.n < 2 ^ w ∧
  inp.qLensA + inp.Bs.length < 2 ^ w ∧
  inp.tLensA + inp.Bs.length < 2 ^ w ∧
  inp.jArrA + inp.jArr.length < 2 ^ w ∧
  inp.dst + inp.freeCap < 2 ^ w ∧
  1 < 2 ^ w

def rocBfsAndEmitWitCost (n m b m0 : ℕ) : ℕ :=
  130 * m + 140 * n + 300 * b + 30 * m0 + 480

def rocBfsAndEmitWitSpec (w : ℕ) : Spec RocBfsEmitInput where
  pre := fun inp args =>
    let rtL := rocRtCtxList inp.d inp.G.n inp.rBag inp.oG inp.bG inp.eG inp.brIdA inp.visA
      inp.vBufA inp.teBufA inp.rootsA inp.qLensA inp.tLensA inp.jArrA inp.bfsMeta
      inp.stkBagA inp.stkReqA inp.trCtx
    ⌜args = [inp.rtCtx, inp.Bs.length, inp.m0, inp.dst] ∧ RocBfsEmitPre w inp⌝ *
    Assn.list inp.rtCtx rtL *
    Wram.incAssn inp.oG inp.bG inp.eG inp.G *
    Assn.list inp.brIdA inp.brId *
    Assn.list inp.visA (List.replicate inp.G.n 0) *
    Assn.list inp.vBufA (List.replicate inp.G.n 0) *
    Assn.list inp.teBufA (List.replicate inp.G.n 0) *
    Assn.list inp.rootsA inp.roots *
    Assn.list inp.qLensA (List.replicate inp.Bs.length 0 ++ inp.qDrop) *
    Assn.list inp.tLensA (List.replicate inp.Bs.length 0 ++ inp.tDrop) *
    Assn.list inp.jArrA inp.jArr *
    Assn.list inp.bfsMeta [0, 0] *
    Assn.free inp.dst inp.freeCap *
    $ (rocBfsAndEmitWitCost inp.G.n inp.G.m inp.Bs.length inp.m0 : ℤ)
  post := fun inp args outEnd =>
    let rtL := rocRtCtxList inp.d inp.G.n inp.rBag inp.oG inp.bG inp.eG inp.brIdA inp.visA
      inp.vBufA inp.teBufA inp.rootsA inp.qLensA inp.tLensA inp.jArrA inp.bfsMeta
      inp.stkBagA inp.stkReqA inp.trCtx
    ⨆ (Qs : List (List ℕ)) (Ts : List (List ℕ)) (vis1 : List ℕ) (vBuf1 : List ℕ)
      (teBuf1 : List ℕ) (qLens1 : List ℕ) (tLens1 : List ℕ) (om1 : List ℕ),
    let W : RowWitness := ⟨Qs, Ts, inp.jArr.take inp.m0⟩
    ⌜args = [inp.rtCtx, inp.Bs.length, inp.m0, inp.dst] ∧
      outEnd = inp.dst + W.encode.length ∧
      W.encode.length ≤ inp.freeCap ∧
      vis1.length = inp.G.n ∧ vBuf1.length = inp.G.n ∧ teBuf1.length = inp.G.n ∧
      qLens1.length = inp.Bs.length + inp.qDrop.length ∧
      tLens1.length = inp.Bs.length + inp.tDrop.length ∧
      om1.length = 2 ∧
      Qs.length = inp.Bs.length ∧ Ts.length = inp.Bs.length ∧
      (∀ u (hu : u < inp.Bs.length),
        (Qs.getD u []).Nodup ∧ (Qs.getD u []).toFinset = inp.Bs[u]'hu ∧
        IsBranchTree inp.G (inp.Bs[u]'hu) (Ts.getD u []))⌝ *
    Assn.list inp.rtCtx rtL *
    Wram.incAssn inp.oG inp.bG inp.eG inp.G *
    Assn.list inp.brIdA inp.brId *
    Assn.list inp.visA vis1 *
    Assn.list inp.vBufA vBuf1 *
    Assn.list inp.teBufA teBuf1 *
    Assn.list inp.rootsA inp.roots *
    Assn.list inp.qLensA qLens1 *
    Assn.list inp.tLensA tLens1 *
    Assn.list inp.jArrA inp.jArr *
    Assn.list inp.bfsMeta om1 *
    Assn.list inp.dst W.encode *
    Assn.free outEnd (inp.freeCap - W.encode.length)

theorem rocBfsAndEmitWit_meets {w : ℕ} {p : Program} {f bfsP emitWitP : ℕ}
    (hp : p.procs[f]? = some (rocBfsAndEmitWit bfsP emitWitP))
    (hbfs : Meets w p bfsP ((rocRunBranchBfsSpec w).withCost fun x _ =>
      130 * x.1.m + 80 * x.1.n + 150 * x.2.1.length + 60))
    (hemit : Meets w p emitWitP (rocEmitOrigWitnessSpec w)) :
    Meets w p f (rocBfsAndEmitWitSpec w) := by
  sep_enter inp with hPre
  rcases hPre with ⟨hG, hbrL, hrtL, hm0L, hBsP, hBsD, hCap, hrtW, hnW, hbW, hbmW,
    hvbW, hteW, hqlW, htlW, hjW, hdstW, hw1⟩
  obtain ⟨rtPref, hrtPref_eq, hrt_take_len⟩ : ∃ l, l = inp.roots.take inp.Bs.length ∧ l.length = inp.Bs.length :=
    ⟨inp.roots.take inp.Bs.length, rfl, by rw [List.length_take, Nat.min_eq_left hrtL]⟩
  have hrt_sp : Assn.list inp.rootsA inp.roots =
      Assn.list inp.rootsA rtPref * Assn.list (inp.rootsA + inp.Bs.length) (inp.roots.drop inp.Bs.length) := by
    rw [hrtPref_eq]; exact rt_list_split_at inp.rootsA inp.roots inp.Bs.length hrtL
  have hql_sp : Assn.list inp.qLensA (List.replicate inp.Bs.length 0 ++ inp.qDrop) =
      Assn.list inp.qLensA (List.replicate inp.Bs.length 0) *
      Assn.list (inp.qLensA + inp.Bs.length) inp.qDrop := by
    rw [Assn.list_append, List.length_replicate]
  have htl_sp : Assn.list inp.tLensA (List.replicate inp.Bs.length 0 ++ inp.tDrop) =
      Assn.list inp.tLensA (List.replicate inp.Bs.length 0) *
      Assn.list (inp.tLensA + inp.Bs.length) inp.tDrop := by
    rw [Assn.list_append, List.length_replicate]
  have hBsP_take : ∀ u (hu : u < inp.Bs.length),
      inp.Bs[u]'hu ⊆ Finset.range inp.G.n ∧ inp.G.IsConnectedSet ((inp.Bs[u]'hu) : Set ℕ) ∧
      rtPref.getD u 0 ∈ inp.Bs[u]'hu ∧
      ∀ v < inp.G.n, inp.brId.getD v 0 = u + 1 ↔ v ∈ inp.Bs[u]'hu := by
    intro u hu
    have h1 := hBsP u hu
    have hget : rtPref.getD u 0 = inp.roots.getD u 0 := by
      rw [hrtPref_eq, List.getD_eq_getElem _ _ (by rw [← hrtPref_eq, hrt_take_len]; exact hu),
        List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
    rw [hget]; exact h1
  have hrtCtx_sp : Assn.list inp.rtCtx (rocRtCtxList inp.d inp.G.n inp.rBag inp.oG inp.bG inp.eG
      inp.brIdA inp.visA inp.vBufA inp.teBufA inp.rootsA inp.qLensA inp.tLensA inp.jArrA
      inp.bfsMeta inp.stkBagA inp.stkReqA inp.trCtx) =
      ((inp.rtCtx + 3) ↦ inp.oG) * ((inp.rtCtx + 4) ↦ inp.bG) * ((inp.rtCtx + 5) ↦ inp.eG) *
      ((inp.rtCtx + 6) ↦ inp.brIdA) * ((inp.rtCtx + 7) ↦ inp.visA) * ((inp.rtCtx + 8) ↦ inp.vBufA) *
      ((inp.rtCtx + 9) ↦ inp.teBufA) * ((inp.rtCtx + 10) ↦ inp.rootsA) *
      ((inp.rtCtx + 11) ↦ inp.qLensA) * ((inp.rtCtx + 12) ↦ inp.tLensA) *
      ((inp.rtCtx + 13) ↦ inp.jArrA) * ((inp.rtCtx + 14) ↦ inp.bfsMeta) *
      rtTopOp ((inp.rtCtx ↦ inp.d) * ((inp.rtCtx + 1) ↦ inp.G.n) * ((inp.rtCtx + 2) ↦ inp.rBag) *
        ((inp.rtCtx + 15) ↦ inp.stkBagA) * ((inp.rtCtx + 16) ↦ inp.stkReqA) *
        ((inp.rtCtx + 17) ↦ inp.trCtx)) := by
    rw [rt_rtCtx_split, rtTopOp_eq]; ac_rfl
  sep_apply hrtCtx_sp
  sep_apply hrt_sp
  sep_apply hql_sp
  sep_apply htl_sp
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply hrtCtx_sp.symm
  sep_step from (inp.G, inp.Bs, inp.brId, rtPref)
  · have hvis1L : vis1.length = inp.G.n := ‹_›
    have hom1L : om1.length = 2 := ‹_›
    have hQsL : Qs.length = inp.Bs.length := ‹_›
    have hTsL : Ts.length = inp.Bs.length := ‹_›
    have hQfL : Qs.flatten.length + vTail.length = inp.G.n := ‹_›
    have hTfL : Ts.flatten.length + teTail.length = inp.G.n := ‹_›
    have hQT : ∀ u (hu : u < inp.Bs.length),
        (Qs.getD u []).Nodup ∧ (Qs.getD u []).toFinset = inp.Bs[u]'hu ∧
        IsBranchTree inp.G (inp.Bs[u]'hu) (Ts.getD u []) := ‹_›
    let W : RowWitness := ⟨Qs, Ts, inp.jArr.take inp.m0⟩
    have hW_len : W.encode.length =
        (1 + Qs.length + Qs.flatten.length) + (1 + Ts.length + Ts.flatten.length) + 1 + inp.m0 := by
      unfold W RowWitness.encode encList
      simp only [List.length_append, List.length_cons, List.length_take, Nat.min_eq_left hm0L,
        encLists_length_eq]
      wr_omega
    have hW_le_cap : W.encode.length ≤ inp.freeCap := by wr_omega
    have hfree_sp : Assn.free inp.dst inp.freeCap =
        Assn.free inp.dst W.encode.length *
        Assn.free (inp.dst + W.encode.length) (inp.freeCap - W.encode.length) := by
      conv_lhs => rw [show inp.freeCap = W.encode.length + (inp.freeCap - W.encode.length) by wr_omega]
      rw [Assn.free_add']
    sep_apply hfree_sp
    let emInp : RocEmitOrigWitInput :=
      ⟨Qs, Ts, vTail, teTail, inp.jArr, inp.m0, inp.vBufA, inp.teBufA, inp.qLensA, inp.tLensA,
       inp.jArrA, inp.dst⟩
    sep_step from emInp
    · subst outEnd
      sep_apply hrt_sp.symm
      have hql_m : Assn.list inp.qLensA (Qs.map List.length) *
          Assn.list (inp.qLensA + inp.Bs.length) inp.qDrop =
          Assn.list inp.qLensA (Qs.map List.length ++ inp.qDrop) := by
        rw [Assn.list_append, List.length_map, hQsL]
      have htl_m : Assn.list inp.tLensA (Ts.map List.length) *
          Assn.list (inp.tLensA + inp.Bs.length) inp.tDrop =
          Assn.list inp.tLensA (Ts.map List.length ++ inp.tDrop) := by
        rw [Assn.list_append, List.length_map, hTsL]
      sep_apply hql_m
      sep_apply htl_m
      refine SE.ret (EvalsTo.reg _) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocBfsAndEmitWitSpec, Expr.size]
      rw [show [inp.rtCtx, inp.Bs.length, inp.m0, inp.dst, inp.oG, inp.bG, inp.eG, inp.brIdA,
        inp.visA, inp.vBufA, inp.teBufA, inp.rootsA, inp.qLensA, inp.tLensA, inp.jArrA,
        inp.bfsMeta, 0, inp.dst + W.encode.length].getD 17 0 = inp.dst + W.encode.length from rfl]
      refine rt_le_iSup8_gc Qs Ts vis1 (Qs.flatten ++ vTail) (Ts.flatten ++ teTail)
        (Qs.map List.length ++ inp.qDrop) (Ts.map List.length ++ inp.tDrop) om1 _ ?_
      have hpure : [inp.rtCtx, inp.Bs.length, inp.m0, inp.dst] = [inp.rtCtx, inp.Bs.length, inp.m0, inp.dst] ∧
          inp.dst + W.encode.length = inp.dst + W.encode.length ∧
          W.encode.length ≤ inp.freeCap ∧
          vis1.length = inp.G.n ∧ (Qs.flatten ++ vTail).length = inp.G.n ∧
          (Ts.flatten ++ teTail).length = inp.G.n ∧
          (Qs.map List.length ++ inp.qDrop).length = inp.Bs.length + inp.qDrop.length ∧
          (Ts.map List.length ++ inp.tDrop).length = inp.Bs.length + inp.tDrop.length ∧
          om1.length = 2 ∧ Qs.length = inp.Bs.length ∧ Ts.length = inp.Bs.length ∧
          (∀ u (hu : u < inp.Bs.length),
            (Qs.getD u []).Nodup ∧ (Qs.getD u []).toFinset = inp.Bs[u]'hu ∧
            IsBranchTree inp.G (inp.Bs[u]'hu) (Ts.getD u [])) :=
        ⟨rfl, rfl, hW_le_cap, hvis1L, by rw [List.length_append, hQfL], by rw [List.length_append, hTfL],
         by simp [hQsL], by simp [hTsL], hom1L, hQsL, hTsL, hQT⟩
      rw [rt_pure_eq_one hpure, one_mul]
      simp only [List.prod_cons, List.prod_nil, mul_one, emInp, W]
      rw [mul_comm ($ _)]
      exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl))
        (Assn.credits_le_gc (by unfold rocBfsAndEmitWitCost rocEmitOrigWitnessCost; wr_omega))
    all_goals dsimp only [emInp, W] at *; wr_omega

/-! ## Section 3: `rocTraceKeptRow` and `rocTraceOneRootEntry` -/

/-- Trace one kept root row `R` (at `rowPtr`, length `rowLen`), copying `R.encode` to `outCur`,
building its root `LiftReq` at `liftCur`, running top-down DFS (`traceRowP`) and per-branch BFS +
witness emission (`bfsEmitP`), and writing `(outCur2, liftHp2)` into `st2[0..1]`. -/
wram_def rocTraceKeptRow (copyP buildReqP prepArrP traceRowP bfsEmitP : ℕ)
    (rtCtx, rowPtr, rowLen, outCur, liftCur, st2) {
  b := mem[rowPtr]
  m0 := mem[rowPtr + 1]
  trCtx := mem[rtCtx + 17]
  ign := copyP(rowPtr, outCur, rowLen)
  liftHp1 := buildReqP(rowPtr, rowLen, b, m0, liftCur)
  ign := prepArrP(rtCtx, trCtx, b, m0, liftCur, liftHp1, st2)
  liftHp2 := traceRowP(trCtx, st2)
  outCur2 := bfsEmitP(rtCtx, b, m0, outCur + rowLen)
  mem[st2] := outCur2
  mem[st2 + 1] := liftHp2
  return 0
}

/-- Immutable root-table tracing environment shared across `rocTraceKeptRow`,
`rocTraceOneRootEntry`, and `rocTraceRootTable`. -/
structure RocRootTraceEnv (C_lean : ℕ → ℕ) (C'_lean : ℕ) (eBound C_tg : ℕ × ℕ → ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) (C_lift : ℕ × ℕ × ℕ → ℕ) where
  G : Graph
  X : List ℕ
  h : ℕ
  d : ℕ
  hp2 : ℕ
  hG : G.IsValid
  hXnd : X.Nodup
  out : RocPrepTreeOut G X (rowsOrCliqueM h X.length)
  st : RocPostLoopState
  hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d
    (hp2 + G.n + out.D.k + out.D.k + 3)
    (hp2 + rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (h, X.length, d) G.size) out.D.k st
  hfl0 : st.flag = 0
  hk_le : out.D.k ≤ C_lean (rowsOrCliqueM h X.length) * (G.size + 1) +
    C'_lean * (G.size + X.length * X.length + 1)
  hb_le : totalBagSize out.D ≤ C_lean (rowsOrCliqueM h X.length) * (G.size + 1) +
    C'_lean * (G.size + X.length * X.length + 1)
  gPtr : ℕ
  descPtrsA : ℕ
  hdescPtrsA : descPtrsA = hp2 + G.n + out.D.k
  oG : ℕ
  bG : ℕ
  eG : ℕ
  brIdA : ℕ
  visA : ℕ
  vBufA : ℕ
  teBufA : ℕ
  rootsA : ℕ
  qLensA : ℕ
  tLensA : ℕ
  jArrA : ℕ
  bfsMeta : ℕ
  stkBagA : ℕ
  stkReqA : ℕ
  rtCtx : ℕ
  trCtx : ℕ
  st2 : ℕ
  liftBound : ℕ

/-- Read-only heap owned throughout the root-table tracing loop. -/
def rocRootReadOnlyAssn {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (renv : RocRootTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift) : Assn :=
  Assn.list renv.gPtr renv.G.encode *
  Wram.incAssn renv.oG renv.bG renv.eG renv.G *
  Assn.list renv.descPtrsA renv.st.descPtrs *
  Assn.adj renv.out.chOff renv.out.chVal renv.out.D.k
    (childrenFun renv.out.par renv.out.r.1 renv.out.D.k) *
  ((List.finRange renv.out.D.k).map fun u : Fin renv.out.D.k =>
    rocModelBagDescAssn renv.hG renv.hXnd renv.out renv.hinv renv.hfl0 u.1 u.2).prod *
  Assn.list renv.rtCtx (rocRtCtxList renv.d renv.G.n renv.out.r.1 renv.oG renv.bG renv.eG
    renv.brIdA renv.visA renv.vBufA renv.teBufA renv.rootsA renv.qLensA renv.tLensA renv.jArrA
    renv.bfsMeta renv.stkBagA renv.stkReqA renv.trCtx)

/-- Constant word-size bounds for `RocRootTraceEnv`. -/
def RocRootWordBounds (w : ℕ) {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (renv : RocRootTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift) : Prop :=
  let bCap := renv.X.length + renv.d
  let mCap := bCap * bCap
  renv.gPtr + renv.G.encode.length < 2 ^ w ∧
  renv.descPtrsA + renv.out.D.k < 2 ^ w ∧
  renv.out.chOff + renv.out.D.k + 1 < 2 ^ w ∧
  renv.out.chVal + start (childrenFun renv.out.par renv.out.r.1 renv.out.D.k) renv.out.D.k < 2 ^ w ∧
  renv.brIdA + renv.G.n < 2 ^ w ∧
  renv.visA + renv.G.n < 2 ^ w ∧
  renv.vBufA + renv.G.n < 2 ^ w ∧
  renv.teBufA + renv.G.n < 2 ^ w ∧
  renv.rootsA + bCap < 2 ^ w ∧
  renv.qLensA + bCap < 2 ^ w ∧
  renv.tLensA + bCap < 2 ^ w ∧
  renv.jArrA + mCap < 2 ^ w ∧
  renv.bfsMeta + 2 < 2 ^ w ∧
  renv.stkBagA + renv.out.D.k < 2 ^ w ∧
  renv.stkReqA + renv.out.D.k < 2 ^ w ∧
  renv.rtCtx + 18 < 2 ^ w ∧
  renv.trCtx + 13 < 2 ^ w ∧
  renv.st2 + 2 < 2 ^ w ∧
  renv.liftBound < 2 ^ w ∧
  renv.G.n < 2 ^ w ∧
  bCap + 1 < 2 ^ w ∧
  (renv.st.recs renv.out.r.1).tblPtr + (renv.st.recs renv.out.r.1).tbl.length < 2 ^ w ∧
  RocAllBagDescWordBounds w renv.out renv.st ∧
  1 < 2 ^ w

/-- Reusable scratch arrays owned throughout the root-table tracing loop. -/
structure RocRootScratch where
  brId : List ℕ
  vis : List ℕ
  vBuf : List ℕ
  teBuf : List ℕ
  roots : List ℕ
  qLens : List ℕ
  tLens : List ℕ
  jArr : List ℕ
  om : List ℕ
  stkBag : List ℕ
  stkReq : List ℕ
  trB0 : ℕ
  trM0 : ℕ
  s0 : ℕ
  s1 : ℕ

def RocRootScratchValid (n a d k : ℕ) (sc : RocRootScratch) : Prop :=
  let bCap := a + d
  sc.brId.length = n ∧ sc.vis.length = n ∧ sc.vBuf.length = n ∧ sc.teBuf.length = n ∧
  sc.roots.length = bCap ∧ sc.qLens.length = bCap ∧ sc.tLens.length = bCap ∧
  sc.jArr.length = bCap * bCap ∧ sc.om.length = 2 ∧
  sc.stkBag.length = k ∧ sc.stkReq.length = k

def rocRootScratchAssn {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (renv : RocRootTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift)
    (sc : RocRootScratch) : Assn :=
  let d' := rowsOrCliqueD' renv.d renv.h
  let eMax := rocEMaxOf eBound (rowsOrCliqueM renv.h renv.X.length) d'
  Assn.list renv.brIdA sc.brId *
  Assn.list renv.visA sc.vis *
  Assn.list renv.vBufA sc.vBuf *
  Assn.list renv.teBufA sc.teBuf *
  Assn.list renv.rootsA sc.roots *
  Assn.list renv.qLensA sc.qLens *
  Assn.list renv.tLensA sc.tLens *
  Assn.list renv.jArrA sc.jArr *
  Assn.list renv.bfsMeta sc.om *
  Assn.list renv.stkBagA sc.stkBag *
  Assn.list renv.stkReqA sc.stkReq *
  Assn.list renv.trCtx [d', eMax, sc.trB0, sc.trM0, renv.gPtr, renv.descPtrsA,
    renv.out.chOff, renv.out.chVal, renv.brIdA, renv.rootsA, renv.jArrA,
    renv.stkBagA, renv.stkReqA] *
  (renv.st2 ↦ sc.s0) * ((renv.st2 + 1) ↦ sc.s1)

/-- Credits allowed for tracing a single kept root row (`rocTraceKeptRow`). -/
noncomputable def rocKeptRowCred (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (C_lift : ℕ × ℕ × ℕ → ℕ) (h a d N : ℕ) : ℕ :=
  rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift (h, a, d) N +
  280 * rocMaxWitEntryLen N a d + 750 * N + 750 * (a + d) + 1800

structure RocKeptRowInput (C_lean : ℕ → ℕ) (C'_lean : ℕ) (eBound C_tg : ℕ × ℕ → ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) (C_lift : ℕ × ℕ × ℕ → ℕ) where
  renv : RocRootTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift
  sc : RocRootScratch
  idx : ℕ
  rowPtr : ℕ
  outCur : ℕ
  outCap : ℕ
  liftCur : ℕ
  rTailNext : ℕ

def RocKeptRowPre (w : ℕ) {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (inp : RocKeptRowInput C_lean C'_lean eBound C_tg T_bag C_lift) : Prop :=
  let Vr := rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv inp.renv.hfl0
    inp.renv.out.r.1 inp.renv.out.r.2
  let oneLift := rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
    (inp.renv.h, inp.renv.X.length, inp.renv.d) inp.renv.G.size
  RocRootWordBounds w inp.renv ∧
  RocRootScratchValid inp.renv.G.n inp.renv.X.length inp.renv.d inp.renv.out.D.k inp.sc ∧
  ∃ hidx : inp.idx < Vr.tbl.length,
    let R := (Vr.tbl[inp.idx]'hidx).1
    let pref := (Vr.tbl.take inp.idx).flatMap fun x => x.1.encode ++ x.2.encode
    inp.rowPtr = (inp.renv.st.recs inp.renv.out.r.1).tblPtr + 1 + pref.length ∧
    R.detail ≤ inp.renv.d ∧
    rocMaxWitEntryLen inp.renv.G.n inp.renv.X.length inp.renv.d ≤ inp.outCap ∧
    inp.outCur + inp.outCap < 2 ^ w ∧
    inp.liftCur + oneLift + inp.rTailNext ≤ inp.renv.liftBound

def rocTraceKeptRowSpec (w : ℕ) (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (C_lift : ℕ × ℕ × ℕ → ℕ) :
    Spec (RocKeptRowInput C_lean C'_lean eBound C_tg T_bag C_lift) where
  pre := fun inp args =>
    let Vr := rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv inp.renv.hfl0
      inp.renv.out.r.1 inp.renv.out.r.2
    let R := (Vr.tbl.getD inp.idx (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩)).1
    let oneLift := rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
      (inp.renv.h, inp.renv.X.length, inp.renv.d) inp.renv.G.size
    ⌜args = [inp.renv.rtCtx, inp.rowPtr, R.encode.length, inp.outCur, inp.liftCur, inp.renv.st2] ∧
      RocKeptRowPre w inp⌝ *
    rocRootReadOnlyAssn inp.renv *
    rocRootScratchAssn inp.renv inp.sc *
    Assn.free inp.outCur inp.outCap *
    Assn.free inp.liftCur (oneLift + inp.rTailNext) *
    $ (rocKeptRowCred C_lean C'_lean eBound C_tg T_bag C_lift
      inp.renv.h inp.renv.X.length inp.renv.d inp.renv.G.size : ℤ)
  post := fun inp args v =>
    let Vr := rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv inp.renv.hfl0
      inp.renv.out.r.1 inp.renv.out.r.2
    let R := (Vr.tbl.getD inp.idx (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩)).1
    ⨆ (sc' : RocRootScratch) (W : RowWitness) (liftHp2 : ℕ),
    let outCur2 := inp.outCur + R.encode.length + W.encode.length
    ⌜args = [inp.renv.rtCtx, inp.rowPtr, R.encode.length, inp.outCur, inp.liftCur, inp.renv.st2] ∧
      v = 0 ∧
      RocRootScratchValid inp.renv.G.n inp.renv.X.length inp.renv.d inp.renv.out.D.k sc' ∧
      sc'.s0 = outCur2 ∧ sc'.s1 = liftHp2 ∧
      W.IsValid inp.renv.G inp.renv.X R ∧
      R.encode.length + W.encode.length ≤ rocMaxWitEntryLen inp.renv.G.n inp.renv.X.length inp.renv.d ∧
      inp.liftCur ≤ liftHp2 ∧
      liftHp2 + inp.rTailNext ≤ inp.renv.liftBound⌝ *
    rocRootReadOnlyAssn inp.renv *
    rocRootScratchAssn inp.renv sc' *
    Assn.list inp.outCur (R.encode ++ W.encode) *
    Assn.free outCur2 (inp.outCap - (R.encode.length + W.encode.length)) *
    Assn.block inp.liftCur (liftHp2 - inp.liftCur) *
    Assn.free liftHp2 inp.rTailNext

/-- Tail helper for `rocTraceKeptRow_meets`: runs `bfsEmitP`, stores `(outCur2, liftHp2)` in
`st2[0..1]`, and returns `0` under the `rocTraceKeptRowSpec` postcondition. -/
private theorem rocTraceKeptRow_tail {w : ℕ} {p : Program} {bfsEmitP : ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (hbfs : Meets w p bfsEmitP (rocBfsAndEmitWitSpec w))
    (inp : RocKeptRowInput C_lean C'_lean eBound C_tg T_bag C_lift)
    (R : ConcreteRow)
    (hR_eq : ((rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv
      inp.renv.hfl0 inp.renv.out.r.1 inp.renv.out.r.2).tbl.getD inp.idx
      (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩)).1 = R)
    (hR_val : R.IsValid inp.renv.X.length)
    (hR_det' : R.detail ≤ inp.renv.d)
    (hWB : RocRootWordBounds w inp.renv)
    (houtCap_ge : rocMaxWitEntryLen inp.renv.G.n inp.renv.X.length inp.renv.d ≤ inp.outCap)
    (houtW : inp.outCur + inp.outCap < 2 ^ w)
    (hR_enc_le : R.encode.length + 2 * inp.renv.G.n + 2 * R.graph.n + R.graph.m + 3 ≤
      rocMaxWitEntryLen inp.renv.G.n inp.renv.X.length inp.renv.d)
    (hR_v_le : R.graph.n ≤ inp.renv.X.length + inp.renv.d)
    (hR_m_le : R.graph.m ≤ (inp.renv.X.length + inp.renv.d) * (inp.renv.X.length + inp.renv.d))
    (r9 r10 liftHp2 r12 : ℕ)
    (brId' roots' qDrop tDrop jArr' stkBag' stkReq' : List ℕ)
    (Bs : List (Finset ℕ))
    (hlift_lo : inp.liftCur ≤ liftHp2)
    (hlift_hi : liftHp2 + inp.rTailNext ≤ inp.renv.liftBound)
    (hbr1L : brId'.length = inp.renv.G.n)
    (hrt1L : roots'.length = inp.renv.X.length + inp.renv.d)
    (hqDropL : qDrop.length = inp.renv.X.length + inp.renv.d - R.graph.n)
    (htDropL : tDrop.length = inp.renv.X.length + inp.renv.d - R.graph.n)
    (hj1L : jArr'.length = (inp.renv.X.length + inp.renv.d) * (inp.renv.X.length + inp.renv.d))
    (hsb1L : stkBag'.length = inp.renv.out.D.k)
    (hsr1L : stkReq'.length = inp.renv.out.D.k)
    (hBsL : Bs.length = R.graph.n)
    (hBsP : ∀ u (hu : u < Bs.length),
      Bs[u]'hu ⊆ Finset.range inp.renv.G.n ∧ inp.renv.G.IsConnectedSet ((Bs[u]'hu) : Set ℕ) ∧
      roots'.getD u 0 ∈ Bs[u]'hu ∧
      ∀ v < inp.renv.G.n, brId'.getD v 0 = u + 1 ↔ v ∈ Bs[u]'hu)
    (hBsD : ∀ u (hu : u < Bs.length) v (hv : v < Bs.length), u ≠ v → Disjoint (Bs[u]'hu) (Bs[v]'hv))
    (hWitFn : ∀ (Qs Ts : List (List ℕ)),
      Qs.length = Bs.length → Ts.length = Bs.length →
      (∀ u (hu : u < Bs.length),
        (Qs.getD u []).Nodup ∧ (Qs.getD u []).toFinset = Bs[u]'hu ∧
        IsBranchTree inp.renv.G (Bs[u]'hu) (Ts.getD u [])) →
      RowWitness.IsValid inp.renv.G inp.renv.X R ⟨Qs, Ts, jArr'.take R.graph.m⟩)
    (c : ℤ) (hc : (rocBfsAndEmitWitCost inp.renv.G.n inp.renv.G.m R.graph.n R.graph.m + 40 : ℤ) ≤ c) :
    SE w p ["rtCtx", "rowPtr", "rowLen", "outCur", "liftCur", "st2",
      "b", "m0", "trCtx", "ign", "liftHp1", "liftHp2", "outCur2"]
      [inp.renv.rtCtx, inp.rowPtr, R.encode.length, inp.outCur, inp.liftCur, inp.renv.st2,
       R.graph.n, R.graph.m, inp.renv.trCtx, r9, r10, liftHp2, r12]
      c
      [Assn.list inp.renv.rtCtx (rocRtCtxList inp.renv.d inp.renv.G.n inp.renv.out.r.1
          inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.brIdA inp.renv.visA inp.renv.vBufA
          inp.renv.teBufA inp.renv.rootsA inp.renv.qLensA inp.renv.tLensA inp.renv.jArrA
          inp.renv.bfsMeta inp.renv.stkBagA inp.renv.stkReqA inp.renv.trCtx),
        Wram.incAssn inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.G,
        Assn.list inp.renv.brIdA brId',
        Assn.list inp.renv.visA (List.replicate inp.renv.G.n 0),
        Assn.list inp.renv.vBufA (List.replicate inp.renv.G.n 0),
        Assn.list inp.renv.teBufA (List.replicate inp.renv.G.n 0),
        Assn.list inp.renv.rootsA roots',
        Assn.list inp.renv.qLensA (List.replicate R.graph.n 0 ++ qDrop),
        Assn.list inp.renv.tLensA (List.replicate R.graph.n 0 ++ tDrop),
        Assn.list inp.renv.jArrA jArr',
        Assn.list inp.renv.bfsMeta [0, 0],
        Assn.free (inp.outCur + R.encode.length) (inp.outCap - R.encode.length),
        inp.renv.st2 ↦ 0,
        (inp.renv.st2 + 1) ↦ liftHp2,
        rtTopOp (Assn.list inp.renv.gPtr inp.renv.G.encode *
          Assn.list inp.renv.descPtrsA inp.renv.st.descPtrs *
          Assn.adj inp.renv.out.chOff inp.renv.out.chVal inp.renv.out.D.k
            (childrenFun inp.renv.out.par inp.renv.out.r.1 inp.renv.out.D.k) *
          ((List.finRange inp.renv.out.D.k).map fun u : Fin inp.renv.out.D.k =>
            rocModelBagDescAssn inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv
              inp.renv.hfl0 u.1 u.2).prod *
          Assn.list inp.renv.trCtx [rowsOrCliqueD' inp.renv.d inp.renv.h,
            rocEMaxOf eBound (rowsOrCliqueM inp.renv.h inp.renv.X.length)
              (rowsOrCliqueD' inp.renv.d inp.renv.h),
            R.graph.n, R.graph.m, inp.renv.gPtr, inp.renv.descPtrsA,
            inp.renv.out.chOff, inp.renv.out.chVal, inp.renv.brIdA, inp.renv.rootsA, inp.renv.jArrA,
            inp.renv.stkBagA, inp.renv.stkReqA] *
          Assn.list inp.renv.stkBagA stkBag' *
          Assn.list inp.renv.stkReqA stkReq' *
          Assn.list inp.outCur R.encode *
          Assn.block inp.liftCur (liftHp2 - inp.liftCur) *
          Assn.free liftHp2 inp.rTailNext)]
      (Stmt.seq
        (Stmt.call 12 bfsEmitP
          [Expr.reg 0, Expr.reg 6, Expr.reg 7, Expr.bin BinOp.add (Expr.reg 3) (Expr.reg 2)])
        (Stmt.seq (Stmt.store (Expr.reg 5) (Expr.reg 12))
          (Stmt.seq (Stmt.store (Expr.bin BinOp.add (Expr.reg 5) (Expr.const 1)) (Expr.reg 11))
            (Stmt.ret (Expr.const 0)))))
      (fun o _ => (rocTraceKeptRowSpec w C_lean C'_lean eBound C_tg T_bag C_lift).post inp
        [inp.renv.rtCtx, inp.rowPtr, R.encode.length, inp.outCur, inp.liftCur, inp.renv.st2]
        o.value) := by
  let bfsInp : RocBfsEmitInput :=
    ⟨inp.renv.G, Bs, brId', roots', qDrop, tDrop, jArr', inp.renv.d, inp.renv.out.r.1,
     inp.renv.oG, inp.renv.bG, inp.renv.eG, inp.renv.brIdA, inp.renv.visA,
     inp.renv.vBufA, inp.renv.teBufA, inp.renv.rootsA, inp.renv.qLensA,
     inp.renv.tLensA, inp.renv.jArrA, inp.renv.bfsMeta, inp.renv.stkBagA,
     inp.renv.stkReqA, inp.renv.trCtx, inp.renv.rtCtx, R.graph.m,
     inp.outCur + R.encode.length, inp.outCap - R.encode.length⟩
  have hBfsPre : RocBfsEmitPre w bfsInp := by
    rcases hWB with ⟨_, _, _, _, _, _, w7, w8, _, w10, w11, w12, w13, _, _, w16, _, _, _,
      w20, w21, _, _, w24⟩
    dsimp only [RocBfsEmitPre, bfsInp]
    exact ⟨inp.renv.hG, hbr1L, by wr_omega, by wr_omega, hBsP, hBsD, by wr_omega,
      w16, w20, by wr_omega, w13, w7, w8, by wr_omega, by wr_omega, by wr_omega, by wr_omega, w24⟩
  have hstW : inp.renv.st2 + 2 < 2 ^ w := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw1 : 1 < 2 ^ w := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hBsL]
  sep_step from bfsInp
  · let W : RowWitness := ⟨Qs, Ts, jArr'.take R.graph.m⟩
    have houtCur2_eq : outCur2 = inp.outCur + R.encode.length + W.encode.length := ‹_›
    have hW_val : W.IsValid inp.renv.G inp.renv.X R := hWitFn Qs Ts ‹_› ‹_› ‹_›
    have hBT_le : ∀ u < R.graph.n,
        (W.branchTrees.getD u []).length ≤ (W.branches.getD u []).length := by
      intro u hu
      have hu' : u < Bs.length := by wr_omega
      have hq := (‹∀ u (hu : u < Bs.length), _› : ∀ u (hu : u < Bs.length),
        (Qs.getD u []).Nodup ∧ (Qs.getD u []).toFinset = Bs[u]'hu ∧
        IsBranchTree inp.renv.G (Bs[u]'hu) (Ts.getD u [])) u hu'
      exact rt_isBranchTree_length_le hq.1 hq.2.1 hq.2.2
    have hRW_le : R.encode.length + W.encode.length ≤
        rocMaxWitEntryLen inp.renv.G.n inp.renv.X.length inp.renv.d :=
      rocRowWitness_encode_length_le hR_val hR_det' hW_val hBT_le
    sep_step -- mem[st2] := outCur2
    sep_step -- mem[st2 + 1] := liftHp2
    let sc' : RocRootScratch :=
      ⟨brId', vis1, vBuf1, teBuf1, roots', qLens1, tLens1, jArr', om1,
       stkBag', stkReq', R.graph.n, R.graph.m, outCur2, liftHp2⟩
    have hScV' : RocRootScratchValid inp.renv.G.n inp.renv.X.length inp.renv.d
        inp.renv.out.D.k sc' := by
      have hqL1 : qLens1.length = Bs.length + qDrop.length := ‹_›
      have htL1 : tLens1.length = Bs.length + tDrop.length := ‹_›
      dsimp only [RocRootScratchValid, sc']
      exact ⟨hbr1L, ‹_›, ‹_›, ‹_›, hrt1L, by wr_omega, by wr_omega, hj1L, ‹_›, hsb1L, hsr1L⟩
    have hre_final :
        Assn.list inp.renv.rtCtx (rocRtCtxList inp.renv.d inp.renv.G.n inp.renv.out.r.1
          inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.brIdA inp.renv.visA inp.renv.vBufA
          inp.renv.teBufA inp.renv.rootsA inp.renv.qLensA inp.renv.tLensA inp.renv.jArrA
          inp.renv.bfsMeta inp.renv.stkBagA inp.renv.stkReqA inp.renv.trCtx) *
        Wram.incAssn inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.G *
        rtTopOp (Assn.list inp.renv.gPtr inp.renv.G.encode *
          Assn.list inp.renv.descPtrsA inp.renv.st.descPtrs *
          Assn.adj inp.renv.out.chOff inp.renv.out.chVal inp.renv.out.D.k
            (childrenFun inp.renv.out.par inp.renv.out.r.1 inp.renv.out.D.k) *
          ((List.finRange inp.renv.out.D.k).map fun u : Fin inp.renv.out.D.k =>
            rocModelBagDescAssn inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv
              inp.renv.hfl0 u.1 u.2).prod *
          Assn.list inp.renv.trCtx [rowsOrCliqueD' inp.renv.d inp.renv.h,
            rocEMaxOf eBound (rowsOrCliqueM inp.renv.h inp.renv.X.length)
              (rowsOrCliqueD' inp.renv.d inp.renv.h),
            R.graph.n, R.graph.m, inp.renv.gPtr, inp.renv.descPtrsA,
            inp.renv.out.chOff, inp.renv.out.chVal, inp.renv.brIdA, inp.renv.rootsA, inp.renv.jArrA,
            inp.renv.stkBagA, inp.renv.stkReqA] *
          Assn.list inp.renv.stkBagA stkBag' *
          Assn.list inp.renv.stkReqA stkReq' *
          Assn.list inp.outCur R.encode *
          Assn.block inp.liftCur (liftHp2 - inp.liftCur) *
          Assn.free liftHp2 inp.rTailNext) *
        Assn.list inp.renv.brIdA brId' *
        Assn.list inp.renv.visA vis1 *
        Assn.list inp.renv.vBufA vBuf1 *
        Assn.list inp.renv.teBufA teBuf1 *
        Assn.list inp.renv.rootsA roots' *
        Assn.list inp.renv.qLensA qLens1 *
        Assn.list inp.renv.tLensA tLens1 *
        Assn.list inp.renv.jArrA jArr' *
        Assn.list inp.renv.bfsMeta om1 *
        (inp.renv.st2 ↦ outCur2) * ((inp.renv.st2 + 1) ↦ liftHp2) *
        Assn.list (inp.outCur + R.encode.length) W.encode *
        Assn.free outCur2 (inp.outCap - R.encode.length - W.encode.length) =
        rocRootReadOnlyAssn inp.renv * rocRootScratchAssn inp.renv sc' *
        Assn.list inp.outCur (R.encode ++ W.encode) *
        Assn.free (inp.outCur + R.encode.length + W.encode.length)
          (inp.outCap - (R.encode.length + W.encode.length)) *
        Assn.block inp.liftCur (liftHp2 - inp.liftCur) *
        Assn.free liftHp2 inp.rTailNext := by
      unfold rocRootReadOnlyAssn rocRootScratchAssn
      dsimp only [sc']
      rw [rtTopOp_eq, Assn.list_append, houtCur2_eq, Nat.sub_sub]
      ac_rfl
    refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
    dsimp only [argRegs, Outcome.value, rocTraceKeptRowSpec, Expr.size]
    rw [hR_eq]
    refine rt_le_iSup3_gc sc' W liftHp2 _ ?_
    have hpure : [inp.renv.rtCtx, inp.rowPtr, R.encode.length, inp.outCur, inp.liftCur, inp.renv.st2] =
          [inp.renv.rtCtx, inp.rowPtr, R.encode.length, inp.outCur, inp.liftCur, inp.renv.st2] ∧
        (0 : ℕ) = 0 ∧
        RocRootScratchValid inp.renv.G.n inp.renv.X.length inp.renv.d inp.renv.out.D.k sc' ∧
        sc'.s0 = inp.outCur + R.encode.length + W.encode.length ∧
        sc'.s1 = liftHp2 ∧
        W.IsValid inp.renv.G inp.renv.X R ∧
        R.encode.length + W.encode.length ≤
          rocMaxWitEntryLen inp.renv.G.n inp.renv.X.length inp.renv.d ∧
        inp.liftCur ≤ liftHp2 ∧
        liftHp2 + inp.rTailNext ≤ inp.renv.liftBound :=
      ⟨rfl, rfl, hScV', houtCur2_eq, rfl, hW_val, hRW_le, hlift_lo, hlift_hi⟩
    rw [rt_pure_eq_one hpure, one_mul, ← hre_final]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    dsimp only [bfsInp, W]
    rw [mul_comm ($ _)]
    exact Assn.mul_le_mul_of_le (le_of_eq (by rw [hBsL, houtCur2_eq]; ac_rfl))
      (Assn.credits_le_gc (by rw [hBsL]; wr_omega))

theorem rocTraceKeptRow_meets {w : ℕ} {p : Program}
    {f copyP buildReqP prepArrP traceRowP bfsEmitP : ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocTraceKeptRow copyP buildReqP prepArrP traceRowP bfsEmitP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hbuild : Meets w p buildReqP (rocBuildRootReqSpec w))
    (hprep : Meets w p prepArrP (rocPrepRowArraysSpec w))
    (htrace : Meets w p traceRowP (rocTraceOneRowSpec w C_lean C'_lean eBound C_tg T_bag C_lift))
    (hbfs : Meets w p bfsEmitP (rocBfsAndEmitWitSpec w)) :
    Meets w p f (rocTraceKeptRowSpec w C_lean C'_lean eBound C_tg T_bag C_lift) := by
  sep_enter inp with hPre
  rcases hPre with ⟨hWB, hScV, hidx, hrowPtr_eq, hR_det, houtCap_ge, houtW, hliftBnd⟩
  -- Wrap `Vr` as an opaque variable so `whnf` never unfolds `rocModelBagView`
  obtain ⟨Vr, hVr⟩ : ∃ V, V = rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out
      inp.renv.hinv inp.renv.hfl0 inp.renv.out.r.1 inp.renv.out.r.2 := ⟨_, rfl⟩
  have hidx' : inp.idx < Vr.tbl.length := by rw [hVr]; exact hidx
  let R := (Vr.tbl[inp.idx]'hidx').1
  have hR_getD : (rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv inp.renv.hfl0
      inp.renv.out.r.1 inp.renv.out.r.2).tbl.getD inp.idx (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩) =
      Vr.tbl[inp.idx]'hidx' := by
    rw [← hVr, List.getD_eq_getElem _ _ hidx']
  have hR_det' : R.detail ≤ inp.renv.d := by
    have hEq : R = ((rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv
        inp.renv.hfl0 inp.renv.out.r.1 inp.renv.out.r.2).tbl[inp.idx]'hidx).1 := by
      dsimp only [R]; subst hVr; rfl
    rw [hEq]; exact hR_det
  -- Obtain validity and realizability of `R` in `(G, X)` from `rocModelRoot_folio_rows`
  have hroot_fol := rocModelRoot_folio_rows inp.renv.hG inp.renv.hXnd inp.renv.out
    inp.renv.hinv inp.renv.hfl0
  have hR_mem : R ∈ (rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv
      inp.renv.hfl0 inp.renv.out.r.1 inp.renv.out.r.2).tbl.map Prod.fst :=
    List.mem_map.mpr ⟨Vr.tbl[inp.idx]'hidx', by rw [← hVr]; exact List.getElem_mem hidx', rfl⟩
  obtain ⟨hR_val, _, hR_mod⟩ := hroot_fol.1 R hR_mem
  have hb_le : R.graph.n ≤ inp.renv.X.length + inp.renv.d :=
    concreteRow_n_le_of_detail hR_val hR_det'
  have hm0_le : R.graph.m ≤ (inp.renv.X.length + inp.renv.d) * (inp.renv.X.length + inp.renv.d) :=
    le_trans (graph_isSimple_m_le_sq hR_val.1) (Nat.mul_le_mul hb_le hb_le)
  have hrow_and_wit := rt_row_and_wit_bound (G := inp.renv.G) hR_val hR_det'
  have hR_le_cap : R.encode.length ≤ inp.outCap := by wr_omega
  let rReq := rocRootLiftReq R
  have hrReq_val : rReq.IsValid inp.renv.X.length (rowsOrCliqueD' inp.renv.d inp.renv.h)
      R.graph.n R.graph.m := by
    refine ⟨hR_val, le_trans hR_det' (le_max_left _ _), List.length_range, List.length_range, ?_, ?_⟩
    · intro x hx; exact Nat.le_of_lt (List.mem_range.mp hx)
    · intro x hx; exact Nat.le_of_lt (List.mem_range.mp hx)
  have hrReq_len_le : rReq.encode.length ≤
      rocMaxReqLen (rowsOrCliqueM inp.renv.h inp.renv.X.length) (rowsOrCliqueD' inp.renv.d inp.renv.h) :=
    le_trans (rocLiftReq_encode_length_le hrReq_val)
      (rocMaxReqLen_mono (by unfold rowsOrCliqueM; wr_omega) le_rfl)
  -- Build `RocTraceEnv` for `rocTraceOneRow`
  let oneLift := rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
    (inp.renv.h, inp.renv.X.length, inp.renv.d) inp.renv.G.size
  let trEnv : RocTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift :=
    { G := inp.renv.G, X := inp.renv.X, h := inp.renv.h, d := inp.renv.d, hp2 := inp.renv.hp2,
      hG := inp.renv.hG, hXnd := inp.renv.hXnd, out := inp.renv.out, st := inp.renv.st,
      hinv := inp.renv.hinv, hfl0 := inp.renv.hfl0,
      R := R, hR_val := hR_val, hR_det := hR_det', hR_mod := hR_mod,
      bCap := inp.renv.X.length + inp.renv.d,
      mCap := (inp.renv.X.length + inp.renv.d) * (inp.renv.X.length + inp.renv.d),
      hbCap := hb_le, hmCap := hm0_le,
      gPtr := inp.renv.gPtr, descPtrsA := inp.renv.descPtrsA,
      brIdA := inp.renv.brIdA, rootsA := inp.renv.rootsA, jArrA := inp.renv.jArrA,
      stkBagA := inp.renv.stkBagA, stkReqA := inp.renv.stkReqA,
      trCtx := inp.renv.trCtx, st2 := inp.renv.st2,
      liftBase := inp.liftCur, rTail := inp.rTailNext, liftBound := inp.renv.liftBound }
  have hrem_le := rocRem_empty_le trEnv inp.renv.hk_le inp.renv.hb_le
  have hrReq_le_one : rReq.encode.length ≤ oneLift := by
    have := hrem_le.1; dsimp only [trEnv, oneLift] at this ⊢; wr_omega
  -- Factor `R.encode` out of `rocRootReadOnlyAssn` for `mem[rowPtr]`, `copyP`, and `buildReqP`
  obtain ⟨bdRest, hbdFac⟩ := rocBagDescs_factor_rootTbl inp.renv.hG inp.renv.hXnd inp.renv.out
    inp.renv.hinv inp.renv.hfl0
  have htbl_split := rt_flat_split_at (inp.renv.st.recs inp.renv.out.r.1).tblPtr Vr.tbl inp.idx hidx'
  have hrowPtr_eq' : inp.rowPtr = (inp.renv.st.recs inp.renv.out.r.1).tblPtr + 1 +
      ((Vr.tbl.take inp.idx).flatMap fun x => x.1.encode ++ x.2.encode).length := by
    rw [hrowPtr_eq, ← hVr]
  have hro_fac : rocRootReadOnlyAssn inp.renv =
      Assn.list inp.rowPtr R.encode *
      Assn.list inp.renv.rtCtx (rocRtCtxList inp.renv.d inp.renv.G.n inp.renv.out.r.1
        inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.brIdA inp.renv.visA inp.renv.vBufA
        inp.renv.teBufA inp.renv.rootsA inp.renv.qLensA inp.renv.tLensA inp.renv.jArrA
        inp.renv.bfsMeta inp.renv.stkBagA inp.renv.stkReqA inp.renv.trCtx) *
      rtTopOp (Assn.list inp.renv.gPtr inp.renv.G.encode *
        Wram.incAssn inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.G *
        Assn.list inp.renv.descPtrsA inp.renv.st.descPtrs *
        Assn.adj inp.renv.out.chOff inp.renv.out.chVal inp.renv.out.D.k
          (childrenFun inp.renv.out.par inp.renv.out.r.1 inp.renv.out.D.k) *
        (((inp.renv.st.recs inp.renv.out.r.1).tblPtr ↦ Vr.tbl.length) *
         Assn.list ((inp.renv.st.recs inp.renv.out.r.1).tblPtr + 1)
           ((Vr.tbl.take inp.idx).flatMap fun x => x.1.encode ++ x.2.encode) *
         Assn.list (inp.rowPtr + R.encode.length) (Vr.tbl[inp.idx]'hidx').2.encode *
         Assn.list (inp.rowPtr + R.encode.length + (Vr.tbl[inp.idx]'hidx').2.encode.length)
           ((Vr.tbl.drop (inp.idx + 1)).flatMap fun x => x.1.encode ++ x.2.encode)) *
        bdRest) := by
    unfold rocRootReadOnlyAssn
    rw [rtTopOp_eq, hbdFac, ← hVr, htbl_split, ← hrowPtr_eq']
    ac_rfl
  -- Split `R.encode` head to read `b = R.graph.n` and `m0 = R.graph.m`
  have hR_head : Assn.list inp.rowPtr R.encode =
      (inp.rowPtr ↦ R.graph.n) * ((inp.rowPtr + 1) ↦ R.graph.m) *
      Assn.list (inp.rowPtr + 2) (edgeCells R.graph.edges ++ encLists R.labels) := by
    unfold ConcreteRow.encode
    change Assn.list inp.rowPtr (([R.graph.n, R.graph.m] ++ edgeCells R.graph.edges) ++ encLists R.labels) = _
    rw [List.append_assoc]
    simp only [List.cons_append, List.nil_append, Assn.list_cons]
    rw [show inp.rowPtr + 1 + 1 = inp.rowPtr + 2 by wr_omega]
    ac_rfl
  -- Split `outCur` free block into `R.encode.length` and remainder
  have hout_sp : Assn.free inp.outCur inp.outCap =
      Assn.list inp.outCur (List.replicate R.encode.length 0) *
      Assn.free (inp.outCur + R.encode.length) (inp.outCap - R.encode.length) := by
    conv_lhs => rw [show inp.outCap = R.encode.length + (inp.outCap - R.encode.length) by wr_omega]
    rw [Assn.free_add']; rfl
  -- Split `liftCur` free block into `rReq.encode.length` and `oneLift + rTailNext - rReq.encode.length`
  have hlift_sp : Assn.free inp.liftCur (oneLift + inp.rTailNext) =
      Assn.free inp.liftCur rReq.encode.length *
      Assn.free (inp.liftCur + rReq.encode.length) (oneLift + inp.rTailNext - rReq.encode.length) := by
    conv_lhs => rw [show oneLift + inp.rTailNext =
        rReq.encode.length + (oneLift + inp.rTailNext - rReq.encode.length) by wr_omega]
    rw [Assn.free_add']
  have hrow_end_lt : inp.rowPtr + R.encode.length < 2 ^ w := by
    have htblW := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have htbl_eq : encodeFolioTable Vr.tbl = (inp.renv.st.recs inp.renv.out.r.1).tbl := by
      rw [hVr]; exact rocModelBagView_tbl_encode inp.renv.hG inp.renv.hXnd inp.renv.out
        inp.renv.hinv inp.renv.hfl0 inp.renv.out.r.2
    have hlen_le : 1 + ((Vr.tbl.take inp.idx).flatMap fun x => x.1.encode ++ x.2.encode).length +
        R.encode.length ≤ (encodeFolioTable Vr.tbl).length := by
      have hsp : Vr.tbl = Vr.tbl.take inp.idx ++ (Vr.tbl[inp.idx]'hidx' :: Vr.tbl.drop (inp.idx + 1)) := by
        rw [← List.drop_eq_getElem_cons hidx', List.take_append_drop]
      have h2 : (encodeFolioTable Vr.tbl).length =
          1 + ((Vr.tbl.take inp.idx).flatMap fun x => x.1.encode ++ x.2.encode).length +
            ((Vr.tbl[inp.idx]'hidx').1.encode.length + (Vr.tbl[inp.idx]'hidx').2.encode.length) +
            ((Vr.tbl.drop (inp.idx + 1)).flatMap fun x => x.1.encode ++ x.2.encode).length := by
        unfold encodeFolioTable
        conv_lhs => rw [hsp]
        simp only [List.length_cons, List.flatMap_append, List.flatMap_cons, List.length_append]
        wr_omega
      dsimp only [R]; wr_omega
    rw [← htbl_eq] at htblW
    wr_omega
  -- Wrap `rocRootScratchAssn` opaquely during `copyP` and `buildReqP`
  have hsc_op : rocRootScratchAssn inp.renv inp.sc = rtTopOp (rocRootScratchAssn inp.renv inp.sc) :=
    (rtTopOp_eq _).symm
  -- Rewrite arg `R.encode.length` cleanly
  have hRlen_arg : (rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv inp.renv.hfl0
      inp.renv.out.r.1 inp.renv.out.r.2).tbl.getD inp.idx (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩) =
      Vr.tbl[inp.idx]'hidx' := hR_getD
  simp only [hRlen_arg]
  have hrt17_sp : Assn.list inp.renv.rtCtx (rocRtCtxList inp.renv.d inp.renv.G.n inp.renv.out.r.1
      inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.brIdA inp.renv.visA inp.renv.vBufA
      inp.renv.teBufA inp.renv.rootsA inp.renv.qLensA inp.renv.tLensA inp.renv.jArrA
      inp.renv.bfsMeta inp.renv.stkBagA inp.renv.stkReqA inp.renv.trCtx) =
      ((inp.renv.rtCtx + 17) ↦ inp.renv.trCtx) *
      rtTopOp ((inp.renv.rtCtx ↦ inp.renv.d) * ((inp.renv.rtCtx + 1) ↦ inp.renv.G.n) *
        ((inp.renv.rtCtx + 2) ↦ inp.renv.out.r.1) * ((inp.renv.rtCtx + 3) ↦ inp.renv.oG) *
        ((inp.renv.rtCtx + 4) ↦ inp.renv.bG) * ((inp.renv.rtCtx + 5) ↦ inp.renv.eG) *
        ((inp.renv.rtCtx + 6) ↦ inp.renv.brIdA) * ((inp.renv.rtCtx + 7) ↦ inp.renv.visA) *
        ((inp.renv.rtCtx + 8) ↦ inp.renv.vBufA) * ((inp.renv.rtCtx + 9) ↦ inp.renv.teBufA) *
        ((inp.renv.rtCtx + 10) ↦ inp.renv.rootsA) * ((inp.renv.rtCtx + 11) ↦ inp.renv.qLensA) *
        ((inp.renv.rtCtx + 12) ↦ inp.renv.tLensA) * ((inp.renv.rtCtx + 13) ↦ inp.renv.jArrA) *
        ((inp.renv.rtCtx + 14) ↦ inp.renv.bfsMeta) * ((inp.renv.rtCtx + 15) ↦ inp.renv.stkBagA) *
        ((inp.renv.rtCtx + 16) ↦ inp.renv.stkReqA)) := by
    rw [rt_rtCtx_split, rtTopOp_eq]; ac_rfl
  sep_apply hro_fac
  sep_apply hrt17_sp
  sep_apply hR_head
  sep_apply hout_sp
  sep_apply hlift_sp
  sep_apply hsc_op
  sep_step -- b := mem[rowPtr]
  sep_step -- m0 := mem[rowPtr + 1]
  sep_step -- trCtx := mem[rtCtx + 17]
  subst b m0 trCtx
  sep_apply hrt17_sp.symm
  sep_apply hR_head.symm
  have hrtW : inp.renv.rtCtx + 18 < 2 ^ w := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlbW : inp.renv.liftBound < 2 ^ w := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw1 : 1 < 2 ^ w := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  sep_step from (R.encode, List.replicate R.encode.length 0) -- ign := copyP(...)
  · sep_apply (show Assn.free inp.liftCur rReq.encode.length =
        Assn.free inp.liftCur ({ row := R, brIds := List.range R.graph.n, jnIds := List.range R.graph.m } : LiftReq).encode.length from rfl)
    sep_step from (R, inp.rowPtr, inp.liftCur) -- liftHp1 := buildReqP(...)
    · subst liftHp1
      -- Fold `R.encode` back into `rocRootReadOnlyAssn`, and unfold `rocRootScratchAssn`
      sep_apply hro_fac.symm
      sep_apply hsc_op.symm
      -- Split `rocRootReadOnlyAssn` so `rtCtx` is exposed and the rest is opaque for `prepArrP`
      have hro_rt : rocRootReadOnlyAssn inp.renv =
          Assn.list inp.renv.rtCtx (rocRtCtxList inp.renv.d inp.renv.G.n inp.renv.out.r.1
            inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.brIdA inp.renv.visA inp.renv.vBufA
            inp.renv.teBufA inp.renv.rootsA inp.renv.qLensA inp.renv.tLensA inp.renv.jArrA
            inp.renv.bfsMeta inp.renv.stkBagA inp.renv.stkReqA inp.renv.trCtx) *
          rtTopOp (Assn.list inp.renv.gPtr inp.renv.G.encode *
            Wram.incAssn inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.G *
            Assn.list inp.renv.descPtrsA inp.renv.st.descPtrs *
            Assn.adj inp.renv.out.chOff inp.renv.out.chVal inp.renv.out.D.k
              (childrenFun inp.renv.out.par inp.renv.out.r.1 inp.renv.out.D.k) *
            ((List.finRange inp.renv.out.D.k).map fun u : Fin inp.renv.out.D.k =>
              rocModelBagDescAssn inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv
                inp.renv.hfl0 u.1 u.2).prod) := by
        unfold rocRootReadOnlyAssn; rw [rtTopOp_eq]; ac_rfl
      let d' := rowsOrCliqueD' inp.renv.d inp.renv.h
      let eMax := rocEMaxOf eBound (rowsOrCliqueM inp.renv.h inp.renv.X.length) d'
      let trSuf := [inp.renv.gPtr, inp.renv.descPtrsA, inp.renv.out.chOff, inp.renv.out.chVal,
        inp.renv.brIdA, inp.renv.rootsA, inp.renv.jArrA, inp.renv.stkBagA, inp.renv.stkReqA]
      have hsc_un : rocRootScratchAssn inp.renv inp.sc =
          Assn.list inp.renv.brIdA inp.sc.brId *
          Assn.list inp.renv.visA inp.sc.vis *
          Assn.list inp.renv.vBufA inp.sc.vBuf *
          Assn.list inp.renv.teBufA inp.sc.teBuf *
          Assn.list inp.renv.qLensA inp.sc.qLens *
          Assn.list inp.renv.tLensA inp.sc.tLens *
          Assn.list inp.renv.bfsMeta inp.sc.om *
          Assn.list inp.renv.stkBagA inp.sc.stkBag *
          Assn.list inp.renv.stkReqA inp.sc.stkReq *
          Assn.list inp.renv.trCtx ([d', eMax] ++ [inp.sc.trB0, inp.sc.trM0] ++ trSuf) *
          (inp.renv.st2 ↦ inp.sc.s0) * ((inp.renv.st2 + 1) ↦ inp.sc.s1) *
          rtTopOp (Assn.list inp.renv.rootsA inp.sc.roots * Assn.list inp.renv.jArrA inp.sc.jArr) := by
        unfold rocRootScratchAssn; rw [rtTopOp_eq]; dsimp only [d', eMax, trSuf]; ac_rfl
      let prepInp : RocPrepRowArrInput :=
        ⟨inp.renv.d, inp.renv.G.n, inp.renv.out.r.1, inp.renv.oG, inp.renv.bG, inp.renv.eG,
         inp.renv.brIdA, inp.renv.visA, inp.renv.vBufA, inp.renv.teBufA, inp.renv.rootsA,
         inp.renv.qLensA, inp.renv.tLensA, inp.renv.jArrA, inp.renv.bfsMeta, inp.renv.stkBagA,
         inp.renv.stkReqA, inp.renv.rtCtx, inp.renv.trCtx, inp.renv.st2, R.graph.n, R.graph.m,
         inp.liftCur, inp.liftCur + rReq.encode.length,
         inp.sc.brId, inp.sc.vis, inp.sc.vBuf, inp.sc.teBuf, inp.sc.qLens, inp.sc.tLens,
         inp.sc.om, inp.sc.stkBag, inp.sc.stkReq, [d', eMax], inp.sc.trB0, inp.sc.trM0, trSuf,
         inp.sc.s0, inp.sc.s1⟩
      have hPrepPre : RocPrepRowArrPre w prepInp := by
        rcases hScV with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
        have hk_pos : 0 < inp.renv.out.D.k := Fin.pos inp.renv.out.r
        have hbmW : inp.renv.bfsMeta + 2 < 2 ^ w := hWB.2.2.2.2.2.2.2.2.2.2.2.2.1
        have htrW : inp.renv.trCtx + 13 < 2 ^ w := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hstW : inp.renv.st2 + 2 < 2 ^ w := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        dsimp only [RocPrepRowArrPre, prepInp]
        exact ⟨h1, h2, h3, h4, by wr_omega, by wr_omega, h9, by wr_omega, by wr_omega, rfl,
          hrtW, hbmW, by wr_omega, hstW, hw1⟩
      sep_apply hro_rt
      sep_apply hsc_un
      sep_step from prepInp -- ign := prepArrP(...)
      · -- Now assemble `rocTraceReadOnlyAssn trEnv` for `traceRowP`
        have hro_for_tr :
            Assn.list inp.renv.rtCtx (rocRtCtxList inp.renv.d inp.renv.G.n inp.renv.out.r.1
              inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.brIdA inp.renv.visA inp.renv.vBufA
              inp.renv.teBufA inp.renv.rootsA inp.renv.qLensA inp.renv.tLensA inp.renv.jArrA
              inp.renv.bfsMeta inp.renv.stkBagA inp.renv.stkReqA inp.renv.trCtx) *
            rtTopOp (Assn.list inp.renv.gPtr inp.renv.G.encode *
              Wram.incAssn inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.G *
              Assn.list inp.renv.descPtrsA inp.renv.st.descPtrs *
              Assn.adj inp.renv.out.chOff inp.renv.out.chVal inp.renv.out.D.k
                (childrenFun inp.renv.out.par inp.renv.out.r.1 inp.renv.out.D.k) *
              ((List.finRange inp.renv.out.D.k).map fun u : Fin inp.renv.out.D.k =>
                rocModelBagDescAssn inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv
                  inp.renv.hfl0 u.1 u.2).prod) *
            Assn.list inp.renv.trCtx ([d', eMax] ++ [R.graph.n, R.graph.m] ++ trSuf) *
            rtTopOp (Assn.list inp.renv.rootsA inp.sc.roots * Assn.list inp.renv.jArrA inp.sc.jArr) =
            rocTraceReadOnlyAssn trEnv *
            Assn.list inp.renv.rootsA inp.sc.roots *
            Assn.list inp.renv.jArrA inp.sc.jArr *
            rtTopOp (Wram.incAssn inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.G *
              Assn.list inp.renv.rtCtx (rocRtCtxList inp.renv.d inp.renv.G.n inp.renv.out.r.1
                inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.brIdA inp.renv.visA inp.renv.vBufA
                inp.renv.teBufA inp.renv.rootsA inp.renv.qLensA inp.renv.tLensA inp.renv.jArrA
                inp.renv.bfsMeta inp.renv.stkBagA inp.renv.stkReqA inp.renv.trCtx)) := by
          unfold rocTraceReadOnlyAssn rocTrCtxList
          rw [rtTopOp_eq, rtTopOp_eq, rtTopOp_eq]
          dsimp only [trEnv, d', eMax, trSuf]
          ac_rfl
        have hTrWB : RocTraceWordBounds w trEnv := by
          rcases hWB with ⟨w1, w2, w3, w4, w5, _, _, _, w9, _, _, w12, _, w14, w15, _, w17, w18,
            w19, _, w21, _, w23, w24⟩
          dsimp only [RocTraceWordBounds, trEnv]
          exact ⟨w1, w2, w3, w4, w5, w9, w12, w14, w15, w17, w18, w19, by wr_omega, w23, w24⟩
        let trInp : RocTraceOneRowInput C_lean C'_lean eBound C_tg T_bag C_lift :=
          ⟨trEnv, inp.sc.roots, inp.sc.jArr, inp.sc.stkBag, inp.sc.stkReq,
           oneLift + inp.rTailNext - rReq.encode.length⟩
        -- Pack untouched BFS/output atoms into one opaque frame and normalize `rReq.encode` before `traceRowP`
        let trFrame : Assn :=
          Assn.list inp.renv.visA (List.replicate inp.renv.G.n 0) *
          Assn.list inp.renv.vBufA (List.replicate inp.renv.G.n 0) *
          Assn.list inp.renv.teBufA (List.replicate inp.renv.G.n 0) *
          Assn.list inp.renv.qLensA (List.replicate R.graph.n 0 ++ inp.sc.qLens.drop R.graph.n) *
          Assn.list inp.renv.tLensA (List.replicate R.graph.n 0 ++ inp.sc.tLens.drop R.graph.n) *
          Assn.list inp.renv.bfsMeta [0, 0] *
          Assn.list inp.outCur R.encode *
          Assn.free (inp.outCur + R.encode.length) (inp.outCap - R.encode.length)
        have htrFr_eq :
            Assn.list inp.renv.visA (List.replicate inp.renv.G.n 0) *
            Assn.list inp.renv.vBufA (List.replicate inp.renv.G.n 0) *
            Assn.list inp.renv.teBufA (List.replicate inp.renv.G.n 0) *
            Assn.list inp.renv.qLensA (List.replicate R.graph.n 0 ++ inp.sc.qLens.drop R.graph.n) *
            Assn.list inp.renv.tLensA (List.replicate R.graph.n 0 ++ inp.sc.tLens.drop R.graph.n) *
            Assn.list inp.renv.bfsMeta [0, 0] *
            Assn.list inp.outCur R.encode *
            Assn.free (inp.outCur + R.encode.length) (inp.outCap - R.encode.length) =
            rtTopOp trFrame := (rtTopOp_eq _).symm
        have hrReq_norm :
            Assn.list inp.liftCur ({ row := R, brIds := List.range R.graph.n, jnIds := List.range R.graph.m } : LiftReq).encode =
            Assn.list trEnv.liftBase (rocRootLiftReq trEnv.R).encode := rfl
        have htr_rootsL : inp.sc.roots.length = trEnv.bCap := hScV.2.2.2.2.1
        have htr_jArrL : inp.sc.jArr.length = trEnv.mCap := hScV.2.2.2.2.2.2.2.1
        have htr_sbL : inp.sc.stkBag.length = trEnv.out.D.k := hScV.2.2.2.2.2.2.2.2.2.1
        have htr_srL : inp.sc.stkReq.length = trEnv.out.D.k := hScV.2.2.2.2.2.2.2.2.2.2
        have htr_rem : rocRemHeap trEnv ∅ + trEnv.rTail ≤ trInp.freeRem0 := by
          dsimp only [trInp, trEnv, oneLift] at *; have := hrem_le.1; wr_omega
        have htr_bnd : trEnv.liftBase + (rocRootLiftReq trEnv.R).encode.length + trInp.freeRem0 ≤ trEnv.liftBound := by
          dsimp only [trInp, trEnv, oneLift, rReq] at *; wr_omega
        sep_apply hro_for_tr
        sep_apply htrFr_eq
        sep_apply hrReq_norm
        clear hro_fac hR_head hout_sp hlift_sp hsc_op hrt17_sp hro_rt hsc_un hPrepPre hro_for_tr
          hrow_end_lt hrReq_val hrReq_len_le hR_mem hroot_fol hbdFac htbl_split hrowPtr_eq
          hrowPtr_eq' hR_det hidx
        sep_step from trInp -- liftHp2 := traceRowP(trCtx, st2)
        · sep_apply htrFr_eq.symm
          have hlift_lo : inp.liftCur ≤ liftHp2 := ‹_›
          have hlift_hi : liftHp2 + inp.rTailNext ≤ inp.renv.liftBound := ‹_›
          have hbr1L : brId'.length = inp.renv.G.n := ‹_›
          have hrt1L : roots'.length = inp.renv.X.length + inp.renv.d := ‹_›
          have hj1L : jArr'.length = (inp.renv.X.length + inp.renv.d) * (inp.renv.X.length + inp.renv.d) := ‹_›
          have hsb1L : stkBag'.length = inp.renv.out.D.k := ‹_›
          have hsr1L : stkReq'.length = inp.renv.out.D.k := ‹_›
          have hBsL : Bs.length = R.graph.n := ‹_›
          have hBsP : ∀ u (hu : u < Bs.length),
              Bs[u]'hu ⊆ Finset.range inp.renv.G.n ∧ inp.renv.G.IsConnectedSet ((Bs[u]'hu) : Set ℕ) ∧
              roots'.getD u 0 ∈ Bs[u]'hu ∧
              ∀ v < inp.renv.G.n, brId'.getD v 0 = u + 1 ↔ v ∈ Bs[u]'hu := ‹_›
          have hBsD : ∀ u (hu : u < Bs.length) v (hv : v < Bs.length),
              u ≠ v → Disjoint (Bs[u]'hu) (Bs[v]'hv) := ‹_›
          have hWitFn : ∀ (Qs Ts : List (List ℕ)),
              Qs.length = Bs.length → Ts.length = Bs.length →
              (∀ u (hu : u < Bs.length),
                (Qs.getD u []).Nodup ∧ (Qs.getD u []).toFinset = Bs[u]'hu ∧
                IsBranchTree inp.renv.G (Bs[u]'hu) (Ts.getD u [])) →
              RowWitness.IsValid inp.renv.G inp.renv.X R ⟨Qs, Ts, jArr'.take R.graph.m⟩ := ‹_›
          obtain ⟨qDrop, hqDrop_eq, hqDrop_len⟩ :
              ∃ l : List ℕ, l = inp.sc.qLens.drop R.graph.n ∧
                l.length = inp.renv.X.length + inp.renv.d - R.graph.n :=
            ⟨inp.sc.qLens.drop R.graph.n, rfl, by simp [hScV.2.2.2.2.2.1]⟩
          obtain ⟨tDrop, htDrop_eq, htDrop_len⟩ :
              ∃ l : List ℕ, l = inp.sc.tLens.drop R.graph.n ∧
                l.length = inp.renv.X.length + inp.renv.d - R.graph.n :=
            ⟨inp.sc.tLens.drop R.graph.n, rfl, by simp [hScV.2.2.2.2.2.2.1]⟩
          rw [← hqDrop_eq, ← htDrop_eq]
          have hR_eq : ((rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv
              inp.renv.hfl0 inp.renv.out.r.1 inp.renv.out.r.2).tbl.getD inp.idx
              (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩)).1 = R := by
            rw [hRlen_arg]
          have hc_ok : (0 : ℤ) ≤
              (rocKeptRowCred C_lean C'_lean eBound C_tg T_bag C_lift
                inp.renv.h inp.renv.X.length inp.renv.d inp.renv.G.size : ℤ) -
              (17 * R.encode.length + 10) -
              (rocBuildRootReqCost R.encode.length R.graph.n R.graph.m) -
              (rocPrepRowArraysCost inp.renv.G.n R.graph.n) -
              (rocRemCred trEnv ∅ + 60) -
              (rocBfsAndEmitWitCost inp.renv.G.n inp.renv.G.m R.graph.n R.graph.m + 40) - 80 := by
            have hGsz : inp.renv.G.size = inp.renv.G.n + inp.renv.G.m := rfl
            have hremC : rocRemCred trEnv ∅ + 100 ≤ oneLift := hrem_le.2
            have hent_mono : rocMaxWitEntryLen inp.renv.G.n inp.renv.X.length inp.renv.d ≤
                rocMaxWitEntryLen inp.renv.G.size inp.renv.X.length inp.renv.d := by
              unfold rocMaxWitEntryLen; wr_omega
            have hR_le_ent : R.encode.length ≤ rocMaxWitEntryLen inp.renv.G.size inp.renv.X.length inp.renv.d := by
              wr_omega
            have hm0_le_ent : R.graph.m ≤ rocMaxWitEntryLen inp.renv.G.size inp.renv.X.length inp.renv.d := by
              unfold rocMaxWitEntryLen
              have h4 : 4 * (inp.renv.X.length + inp.renv.d) * (inp.renv.X.length + inp.renv.d) =
                  4 * ((inp.renv.X.length + inp.renv.d) * (inp.renv.X.length + inp.renv.d)) := by ring
              wr_omega
            unfold rocKeptRowCred rocBuildRootReqCost rocPrepRowArraysCost rocBfsAndEmitWitCost
            dsimp only [oneLift] at hremC; wr_omega
          refine Tri.conseq
            (rocTraceKeptRow_tail hbfs inp R hR_eq hR_val hR_det' hWB houtCap_ge houtW
              (by wr_omega) hb_le hm0_le 0 (inp.liftCur + rReq.encode.length) liftHp2 0
              brId' roots' qDrop tDrop jArr' stkBag' stkReq' Bs
              hlift_lo hlift_hi hbr1L hrt1L hqDrop_len htDrop_len hj1L hsb1L hsr1L hBsL
              hBsP hBsD hWitFn _ (by dsimp only [trInp, prepInp]; wr_omega))
            (fun ρ => le_trans
              (Assn.mul_le_mul_of_le le_rfl (le_of_eq (by
                simp only [List.prod_cons, List.prod_nil, mul_one]
                unfold rocTraceReadOnlyAssn rocTrCtxList
                rw [rtTopOp_eq, rtTopOp_eq]
                dsimp only [trInp, trEnv]; ac_rfl)))
              (Assn.le_mul_gc _))
            (fun _ _ => Assn.le_mul_gc _)
    all_goals dsimp only [rReq, rocRootLiftReq, LiftReq.encode] at *; wr_omega

/-- Scan one entry `(R, W_J)` of the root table `V_r.tbl` at `rtSt[0]`: compute `R.detail`,
advance `rtSt[0]` past `W_J`, and if `R.detail ≤ d` trace `R` via `keptRowP` and update
`rtSt[1..3]`. -/
wram_def rocTraceOneRootEntry (scanLabP skipWitP keptRowP : ℕ) (rtCtx, rtSt, st2) {
  d := mem[rtCtx]
  rowPtr := mem[rtSt]
  outCur := mem[rtSt + 1]
  outCnt := mem[rtSt + 2]
  liftCur := mem[rtSt + 3]
  rm := mem[rowPtr + 1]
  ign := scanLabP(rowPtr + 2 + rm + rm, st2)
  wPtr := mem[st2]
  det := mem[st2 + 1]
  nextRow := skipWitP(wPtr)
  mem[rtSt] := nextRow
  if det < d + 1 {
    rowLen := wPtr - rowPtr
    ign := keptRowP(rtCtx, rowPtr, rowLen, outCur, liftCur, st2)
    outCur2 := mem[st2]
    liftCur2 := mem[st2 + 1]
    mem[rtSt + 1] := outCur2
    mem[rtSt + 2] := outCnt + 1
    mem[rtSt + 3] := liftCur2
  } else {
    skip
  }
  return 0
}

structure RocOneEntryInput (C_lean : ℕ → ℕ) (C'_lean : ℕ) (eBound C_tg : ℕ × ℕ → ℕ)
    (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ) (C_lift : ℕ × ℕ × ℕ → ℕ) where
  renv : RocRootTraceEnv C_lean C'_lean eBound C_tg T_bag C_lift
  sc : RocRootScratch
  rtSt : ℕ
  idx : ℕ
  rowPtr : ℕ
  outCur : ℕ
  outCnt : ℕ
  outCap : ℕ
  liftCur : ℕ
  remKept : ℕ
  rTailEnd : ℕ

def RocOneEntryPre (w : ℕ) {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (inp : RocOneEntryInput C_lean C'_lean eBound C_tg T_bag C_lift) : Prop :=
  let Vr := rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv inp.renv.hfl0
    inp.renv.out.r.1 inp.renv.out.r.2
  let oneLift := rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
    (inp.renv.h, inp.renv.X.length, inp.renv.d) inp.renv.G.size
  RocRootWordBounds w inp.renv ∧
  RocRootScratchValid inp.renv.G.n inp.renv.X.length inp.renv.d inp.renv.out.D.k inp.sc ∧
  inp.rtSt + 4 < 2 ^ w ∧
  inp.outCur + inp.outCap < 2 ^ w ∧
  inp.outCnt + 1 < 2 ^ w ∧
  inp.liftCur + inp.remKept * oneLift + inp.rTailEnd ≤ inp.renv.liftBound ∧
  ∃ hidx : inp.idx < Vr.tbl.length,
    let R := (Vr.tbl[inp.idx]'hidx).1
    let pref := (Vr.tbl.take inp.idx).flatMap fun x => x.1.encode ++ x.2.encode
    inp.rowPtr = (inp.renv.st.recs inp.renv.out.r.1).tblPtr + 1 + pref.length ∧
    (R.detail ≤ inp.renv.d →
      1 ≤ inp.remKept ∧
      rocMaxWitEntryLen inp.renv.G.n inp.renv.X.length inp.renv.d ≤ inp.outCap)

/-- Credit allowance for one call to `rocTraceOneRootEntry`: linear scan cost plus (when kept)
`rocKeptRowCred + 60`. -/
noncomputable def rocOneEntryCred (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (C_lift : ℕ × ℕ × ℕ → ℕ) (h a d N : ℕ) (e : ConcreteRow × RowWitness) : ℕ :=
  80 * (e.1.encode.length + e.2.encode.length) +
  if e.1.detail ≤ d then
    rocKeptRowCred C_lean C'_lean eBound C_tg T_bag C_lift h a d N + 60
  else 0

def rocTraceOneRootEntrySpec (w : ℕ) (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (C_lift : ℕ × ℕ × ℕ → ℕ) :
    Spec (RocOneEntryInput C_lean C'_lean eBound C_tg T_bag C_lift) where
  pre := fun inp args =>
    let Vr := rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv inp.renv.hfl0
      inp.renv.out.r.1 inp.renv.out.r.2
    let e := Vr.tbl.getD inp.idx (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩)
    let oneLift := rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
      (inp.renv.h, inp.renv.X.length, inp.renv.d) inp.renv.G.size
    ⌜args = [inp.renv.rtCtx, inp.rtSt, inp.renv.st2] ∧ RocOneEntryPre w inp⌝ *
    rocRootReadOnlyAssn inp.renv *
    rocRootScratchAssn inp.renv inp.sc *
    Assn.list inp.rtSt [inp.rowPtr, inp.outCur, inp.outCnt, inp.liftCur] *
    Assn.free inp.outCur inp.outCap *
    Assn.free inp.liftCur (inp.remKept * oneLift + inp.rTailEnd) *
    $ (rocOneEntryCred C_lean C'_lean eBound C_tg T_bag C_lift
      inp.renv.h inp.renv.X.length inp.renv.d inp.renv.G.size e : ℤ)
  post := fun inp args v =>
    let Vr := rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv inp.renv.hfl0
      inp.renv.out.r.1 inp.renv.out.r.2
    let e := Vr.tbl.getD inp.idx (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩)
    let oneLift := rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
      (inp.renv.h, inp.renv.X.length, inp.renv.d) inp.renv.G.size
    let nextRow := inp.rowPtr + e.1.encode.length + e.2.encode.length
    ⨆ (sc' : RocRootScratch) (newEnt : List (ConcreteRow × RowWitness)) (liftCur' : ℕ),
    let newFlat := newEnt.flatMap fun x => x.1.encode ++ x.2.encode
    let remKept' := inp.remKept - newEnt.length
    ⌜args = [inp.renv.rtCtx, inp.rtSt, inp.renv.st2] ∧ v = 0 ∧
      RocRootScratchValid inp.renv.G.n inp.renv.X.length inp.renv.d inp.renv.out.D.k sc' ∧
      newEnt.length = (if e.1.detail ≤ inp.renv.d then 1 else 0) ∧
      newEnt.map Prod.fst = (if e.1.detail ≤ inp.renv.d then [e.1] else []) ∧
      (∀ x ∈ newEnt, x.2.IsValid inp.renv.G inp.renv.X x.1) ∧
      newFlat.length ≤ newEnt.length * rocMaxWitEntryLen inp.renv.G.n inp.renv.X.length inp.renv.d ∧
      newFlat.length ≤ inp.outCap ∧
      inp.liftCur ≤ liftCur' ∧
      liftCur' + remKept' * oneLift + inp.rTailEnd ≤ inp.renv.liftBound⌝ *
    rocRootReadOnlyAssn inp.renv *
    rocRootScratchAssn inp.renv sc' *
    Assn.list inp.rtSt [nextRow, inp.outCur + newFlat.length, inp.outCnt + newEnt.length, liftCur'] *
    Assn.list inp.outCur newFlat *
    Assn.free (inp.outCur + newFlat.length) (inp.outCap - newFlat.length) *
    Assn.block inp.liftCur (liftCur' - inp.liftCur) *
    Assn.free liftCur' (remKept' * oneLift + inp.rTailEnd)

theorem rocTraceOneRootEntry_meets {w : ℕ} {p : Program} {f scanLabP skipWitP keptRowP : ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ} {C_lift : ℕ × ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocTraceOneRootEntry scanLabP skipWitP keptRowP))
    (hscan : Meets w p scanLabP (rocScanLabelsDetailSpec w))
    (hskip : Meets w p skipWitP (rocSkipRootWitnessSpec w))
    (hkept : Meets w p keptRowP
      (rocTraceKeptRowSpec w C_lean C'_lean eBound C_tg T_bag C_lift)) :
    Meets w p f (rocTraceOneRootEntrySpec w C_lean C'_lean eBound C_tg T_bag C_lift) := by
  sep_enter inp with hPre
  rcases hPre with ⟨hWB, hScV, hrtStW, houtW, houtCntW, hliftBnd, hidx, hrowPtr_eq, hkeptCond⟩
  obtain ⟨Vr, hVr⟩ : ∃ V, V = rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out
      inp.renv.hinv inp.renv.hfl0 inp.renv.out.r.1 inp.renv.out.r.2 := ⟨_, rfl⟩
  have hidx' : inp.idx < Vr.tbl.length := by rw [hVr]; exact hidx
  let e := Vr.tbl[inp.idx]'hidx'
  let R := e.1
  let Wj := e.2
  have he_getD : (rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv inp.renv.hfl0
      inp.renv.out.r.1 inp.renv.out.r.2).tbl.getD inp.idx (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩) = e := by
    rw [← hVr, List.getD_eq_getElem _ _ hidx']
  simp only [he_getD]
  have hroot_fol := rocModelRoot_folio_rows inp.renv.hG inp.renv.hXnd inp.renv.out
    inp.renv.hinv inp.renv.hfl0
  have hR_mem : R ∈ (rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv
      inp.renv.hfl0 inp.renv.out.r.1 inp.renv.out.r.2).tbl.map Prod.fst :=
    List.mem_map.mpr ⟨e, by rw [← hVr]; exact List.getElem_mem hidx', rfl⟩
  obtain ⟨hR_val, _, _⟩ := hroot_fol.1 R hR_mem
  have hrowPtr_eq' : inp.rowPtr = (inp.renv.st.recs inp.renv.out.r.1).tblPtr + 1 +
      ((Vr.tbl.take inp.idx).flatMap fun x => x.1.encode ++ x.2.encode).length := by
    rw [hrowPtr_eq, ← hVr]
  -- Bound `rowPtr + R.encode.length + Wj.encode.length < 2 ^ w`
  have hent_end_lt : inp.rowPtr + R.encode.length + Wj.encode.length < 2 ^ w := by
    have htblW := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have htbl_eq : encodeFolioTable Vr.tbl = (inp.renv.st.recs inp.renv.out.r.1).tbl := by
      rw [hVr]; exact rocModelBagView_tbl_encode inp.renv.hG inp.renv.hXnd inp.renv.out
        inp.renv.hinv inp.renv.hfl0 inp.renv.out.r.2
    have hsp : Vr.tbl = Vr.tbl.take inp.idx ++ (e :: Vr.tbl.drop (inp.idx + 1)) := by
      rw [← List.drop_eq_getElem_cons hidx', List.take_append_drop]
    have h2 : (encodeFolioTable Vr.tbl).length =
        1 + ((Vr.tbl.take inp.idx).flatMap fun x => x.1.encode ++ x.2.encode).length +
          (e.1.encode.length + e.2.encode.length) +
          ((Vr.tbl.drop (inp.idx + 1)).flatMap fun x => x.1.encode ++ x.2.encode).length := by
      unfold encodeFolioTable
      conv_lhs => rw [hsp]
      simp only [List.length_cons, List.flatMap_append, List.flatMap_cons, List.length_append]
      wr_omega
    rw [← htbl_eq] at htblW; dsimp only [R, Wj]; wr_omega
  -- Factor `R.encode` and `Wj.encode` out of `rocRootReadOnlyAssn` for scanning
  obtain ⟨bdRest, hbdFac⟩ := rocBagDescs_factor_rootTbl inp.renv.hG inp.renv.hXnd inp.renv.out
    inp.renv.hinv inp.renv.hfl0
  have htbl_split := rt_flat_split_at (inp.renv.st.recs inp.renv.out.r.1).tblPtr Vr.tbl inp.idx hidx'
  have hG_len : R.graph.encode.length = 2 + 2 * R.graph.m := graph_encode_length R.graph
  have hR_len : R.encode.length = 2 + 2 * R.graph.m + (encLists R.labels).length := by
    unfold ConcreteRow.encode; rw [List.length_append, hG_len]
  have hR_sp : Assn.list inp.rowPtr R.encode =
      (inp.rowPtr ↦ R.graph.n) * ((inp.rowPtr + 1) ↦ R.graph.m) *
      Assn.list (inp.rowPtr + 2) (edgeCells R.graph.edges) *
      Assn.list (inp.rowPtr + 2 + 2 * R.graph.m) (encLists R.labels) := by
    unfold ConcreteRow.encode
    rw [Assn.list_append, Wram.list_encode_eq, hG_len,
      show inp.rowPtr + 1 + 1 = inp.rowPtr + 2 by wr_omega,
      show inp.rowPtr + (2 + 2 * R.graph.m) = inp.rowPtr + 2 + 2 * R.graph.m by wr_omega]
  have hro_scan : rocRootReadOnlyAssn inp.renv =
      Assn.list inp.renv.rtCtx (rocRtCtxList inp.renv.d inp.renv.G.n inp.renv.out.r.1
        inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.brIdA inp.renv.visA inp.renv.vBufA
        inp.renv.teBufA inp.renv.rootsA inp.renv.qLensA inp.renv.tLensA inp.renv.jArrA
        inp.renv.bfsMeta inp.renv.stkBagA inp.renv.stkReqA inp.renv.trCtx) *
      ((inp.rowPtr + 1) ↦ R.graph.m) *
      Assn.list (inp.rowPtr + 2 + 2 * R.graph.m) (encLists R.labels) *
      Assn.list (inp.rowPtr + R.encode.length) Wj.encode *
      rtTopOp (Assn.list inp.renv.gPtr inp.renv.G.encode *
        Wram.incAssn inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.G *
        Assn.list inp.renv.descPtrsA inp.renv.st.descPtrs *
        Assn.adj inp.renv.out.chOff inp.renv.out.chVal inp.renv.out.D.k
          (childrenFun inp.renv.out.par inp.renv.out.r.1 inp.renv.out.D.k) *
        (((inp.renv.st.recs inp.renv.out.r.1).tblPtr ↦ Vr.tbl.length) *
         Assn.list ((inp.renv.st.recs inp.renv.out.r.1).tblPtr + 1)
           ((Vr.tbl.take inp.idx).flatMap fun x => x.1.encode ++ x.2.encode) *
         (inp.rowPtr ↦ R.graph.n) *
         Assn.list (inp.rowPtr + 2) (edgeCells R.graph.edges) *
         Assn.list (inp.rowPtr + R.encode.length + Wj.encode.length)
           ((Vr.tbl.drop (inp.idx + 1)).flatMap fun x => x.1.encode ++ x.2.encode)) *
        bdRest) := by
    unfold rocRootReadOnlyAssn
    rw [rtTopOp_eq, hbdFac, ← hVr, htbl_split, ← hrowPtr_eq', hR_sp]
    dsimp only [e, R, Wj]; ac_rfl
  -- Expose `st2` from `rocRootScratchAssn` opaquely
  have hsc_st2 : rocRootScratchAssn inp.renv inp.sc =
      (inp.renv.st2 ↦ inp.sc.s0) * ((inp.renv.st2 + 1) ↦ inp.sc.s1) *
      rtTopOp (Assn.list inp.renv.brIdA inp.sc.brId *
        Assn.list inp.renv.visA inp.sc.vis *
        Assn.list inp.renv.vBufA inp.sc.vBuf *
        Assn.list inp.renv.teBufA inp.sc.teBuf *
        Assn.list inp.renv.rootsA inp.sc.roots *
        Assn.list inp.renv.qLensA inp.sc.qLens *
        Assn.list inp.renv.tLensA inp.sc.tLens *
        Assn.list inp.renv.jArrA inp.sc.jArr *
        Assn.list inp.renv.bfsMeta inp.sc.om *
        Assn.list inp.renv.stkBagA inp.sc.stkBag *
        Assn.list inp.renv.stkReqA inp.sc.stkReq *
        Assn.list inp.renv.trCtx [rowsOrCliqueD' inp.renv.d inp.renv.h,
          rocEMaxOf eBound (rowsOrCliqueM inp.renv.h inp.renv.X.length) (rowsOrCliqueD' inp.renv.d inp.renv.h),
          inp.sc.trB0, inp.sc.trM0, inp.renv.gPtr, inp.renv.descPtrsA,
          inp.renv.out.chOff, inp.renv.out.chVal, inp.renv.brIdA, inp.renv.rootsA, inp.renv.jArrA,
          inp.renv.stkBagA, inp.renv.stkReqA]) := by
    unfold rocRootScratchAssn; rw [rtTopOp_eq]; ac_rfl
  have hrtSt_sp : Assn.list inp.rtSt [inp.rowPtr, inp.outCur, inp.outCnt, inp.liftCur] =
      (inp.rtSt ↦ inp.rowPtr) * ((inp.rtSt + 1) ↦ inp.outCur) *
      ((inp.rtSt + 2) ↦ inp.outCnt) * ((inp.rtSt + 3) ↦ inp.liftCur) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one]
    rw [show inp.rtSt + 1 + 1 = inp.rtSt + 2 by wr_omega,
      show inp.rtSt + 2 + 1 = inp.rtSt + 3 by wr_omega]
    ac_rfl
  have hrtW : inp.renv.rtCtx + 18 < 2 ^ w := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hstW : inp.renv.st2 + 2 < 2 ^ w := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdW : inp.renv.d + 1 < 2 ^ w := by
    have := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; wr_omega
  have hw1 : 1 < 2 ^ w := hWB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlab_ge : R.labels.length + 1 ≤ (encLists R.labels).length := by
    rw [encLists_length_eq]; wr_omega
  have hent6 : 6 ≤ R.encode.length + Wj.encode.length := rt_entry_ge_six e
  have hrt0_sp : Assn.list inp.renv.rtCtx (rocRtCtxList inp.renv.d inp.renv.G.n inp.renv.out.r.1
      inp.renv.oG inp.renv.bG inp.renv.eG inp.renv.brIdA inp.renv.visA inp.renv.vBufA
      inp.renv.teBufA inp.renv.rootsA inp.renv.qLensA inp.renv.tLensA inp.renv.jArrA
      inp.renv.bfsMeta inp.renv.stkBagA inp.renv.stkReqA inp.renv.trCtx) =
      (inp.renv.rtCtx ↦ inp.renv.d) *
      rtTopOp (((inp.renv.rtCtx + 1) ↦ inp.renv.G.n) *
        ((inp.renv.rtCtx + 2) ↦ inp.renv.out.r.1) * ((inp.renv.rtCtx + 3) ↦ inp.renv.oG) *
        ((inp.renv.rtCtx + 4) ↦ inp.renv.bG) * ((inp.renv.rtCtx + 5) ↦ inp.renv.eG) *
        ((inp.renv.rtCtx + 6) ↦ inp.renv.brIdA) * ((inp.renv.rtCtx + 7) ↦ inp.renv.visA) *
        ((inp.renv.rtCtx + 8) ↦ inp.renv.vBufA) * ((inp.renv.rtCtx + 9) ↦ inp.renv.teBufA) *
        ((inp.renv.rtCtx + 10) ↦ inp.renv.rootsA) * ((inp.renv.rtCtx + 11) ↦ inp.renv.qLensA) *
        ((inp.renv.rtCtx + 12) ↦ inp.renv.tLensA) * ((inp.renv.rtCtx + 13) ↦ inp.renv.jArrA) *
        ((inp.renv.rtCtx + 14) ↦ inp.renv.bfsMeta) * ((inp.renv.rtCtx + 15) ↦ inp.renv.stkBagA) *
        ((inp.renv.rtCtx + 16) ↦ inp.renv.stkReqA) * ((inp.renv.rtCtx + 17) ↦ inp.renv.trCtx)) := by
    rw [rt_rtCtx_split, rtTopOp_eq]; ac_rfl
  sep_apply hro_scan
  sep_apply hrt0_sp
  sep_apply hsc_st2
  sep_apply hrtSt_sp
  sep_step -- d := mem[rtCtx]
  sep_apply hrt0_sp.symm
  sep_step -- rowPtr := mem[rtSt]
  sep_step -- outCur := mem[rtSt + 1]
  sep_step -- outCnt := mem[rtSt + 2]
  sep_step -- liftCur := mem[rtSt + 3]
  sep_step -- rm := mem[rowPtr + 1]
  sep_step from (R.labels, inp.rowPtr + 2 + 2 * R.graph.m, inp.renv.st2, inp.sc.s0, inp.sc.s1)
  · sep_step -- wPtr := mem[st2]
    sep_step -- det := mem[st2 + 1]
    have hwPtr_eq : wPtr = inp.rowPtr + R.encode.length := by wr_omega
    subst hwPtr_eq
    have hdet_eq : det = R.detail := by
      rw [hdet]; unfold ConcreteRow.detail; rw [hR_val.2.1]
    subst hdet_eq
    sep_step from Wj -- nextRow := skipWitP(wPtr)
    · subst nextRow
      sep_step -- mem[rtSt] := nextRow
      -- Fold `rocRootReadOnlyAssn` and `rocRootScratchAssn` (with updated `st2`) back before `if`
      let sc1 : RocRootScratch :=
        { inp.sc with s0 := inp.rowPtr + R.encode.length, s1 := R.detail }
      have hsc_fold : (inp.renv.st2 ↦ inp.rowPtr + R.encode.length) *
          ((inp.renv.st2 + 1) ↦ R.detail) *
          rtTopOp (Assn.list inp.renv.brIdA inp.sc.brId *
            Assn.list inp.renv.visA inp.sc.vis *
            Assn.list inp.renv.vBufA inp.sc.vBuf *
            Assn.list inp.renv.teBufA inp.sc.teBuf *
            Assn.list inp.renv.rootsA inp.sc.roots *
            Assn.list inp.renv.qLensA inp.sc.qLens *
            Assn.list inp.renv.tLensA inp.sc.tLens *
            Assn.list inp.renv.jArrA inp.sc.jArr *
            Assn.list inp.renv.bfsMeta inp.sc.om *
            Assn.list inp.renv.stkBagA inp.sc.stkBag *
            Assn.list inp.renv.stkReqA inp.sc.stkReq *
            Assn.list inp.renv.trCtx [rowsOrCliqueD' inp.renv.d inp.renv.h,
              rocEMaxOf eBound (rowsOrCliqueM inp.renv.h inp.renv.X.length) (rowsOrCliqueD' inp.renv.d inp.renv.h),
              inp.sc.trB0, inp.sc.trM0, inp.renv.gPtr, inp.renv.descPtrsA,
              inp.renv.out.chOff, inp.renv.out.chVal, inp.renv.brIdA, inp.renv.rootsA, inp.renv.jArrA,
              inp.renv.stkBagA, inp.renv.stkReqA]) =
          rocRootScratchAssn inp.renv sc1 := by
        unfold rocRootScratchAssn; rw [rtTopOp_eq]; dsimp only [sc1]; ac_rfl
      sep_apply hro_scan.symm
      sep_apply hsc_fold
      sep_step with hkept_lt -- if det < d + 1
      · -- Kept branch: `R.detail ≤ inp.renv.d`
        have hRdet : R.detail ≤ inp.renv.d := by wr_omega
        have hRdet_orig : ((rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv
            inp.renv.hfl0 inp.renv.out.r.1 inp.renv.out.r.2).tbl[inp.idx]'hidx).1.detail ≤ inp.renv.d := by
          have hEq : ((rocModelBagView inp.renv.hG inp.renv.hXnd inp.renv.out inp.renv.hinv
              inp.renv.hfl0 inp.renv.out.r.1 inp.renv.out.r.2).tbl[inp.idx]'hidx).1 = R := by
            dsimp only [R, e]; subst hVr; rfl
          rw [hEq]; exact hRdet
        obtain ⟨hrem1, houtCap_ge⟩ := hkeptCond hRdet_orig
        let oneLift := rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
          (inp.renv.h, inp.renv.X.length, inp.renv.d) inp.renv.G.size
        have hlift_eq : inp.remKept * oneLift + inp.rTailEnd =
            oneLift + ((inp.remKept - 1) * oneLift + inp.rTailEnd) := by
          have h1 : inp.remKept = 1 + (inp.remKept - 1) := by wr_omega
          conv_lhs => rw [h1, Nat.add_mul, Nat.one_mul]
          wr_omega
        sep_apply (show Assn.free inp.liftCur (inp.remKept * oneLift + inp.rTailEnd) =
            Assn.free inp.liftCur (oneLift + ((inp.remKept - 1) * oneLift + inp.rTailEnd)) by
          rw [hlift_eq])
        sep_step -- reassociate seq
        sep_step -- rowLen := wPtr - rowPtr
        let krInp : RocKeptRowInput C_lean C'_lean eBound C_tg T_bag C_lift :=
          ⟨inp.renv, sc1, inp.idx, inp.rowPtr, inp.outCur, inp.outCap, inp.liftCur,
           (inp.remKept - 1) * oneLift + inp.rTailEnd⟩
        have hKrPre : RocKeptRowPre w krInp :=
          ⟨hWB, hScV, hidx, hrowPtr_eq, hRdet_orig,
           houtCap_ge, houtW, by dsimp only [krInp, oneLift] at hlift_eq hliftBnd ⊢; wr_omega⟩
        -- Reassociate seq and call `keptRowP`
        sep_step -- reassociate seq
        sep_step from krInp -- ign := keptRowP(...)
        · -- Expose `st2` from `rocRootScratchAssn inp.renv sc'` to read `outCur2, liftCur2`
          have hsc'_st2 : rocRootScratchAssn inp.renv sc' =
              (inp.renv.st2 ↦ sc'.s0) * ((inp.renv.st2 + 1) ↦ sc'.s1) *
              rtTopOp (Assn.list inp.renv.brIdA sc'.brId *
                Assn.list inp.renv.visA sc'.vis *
                Assn.list inp.renv.vBufA sc'.vBuf *
                Assn.list inp.renv.teBufA sc'.teBuf *
                Assn.list inp.renv.rootsA sc'.roots *
                Assn.list inp.renv.qLensA sc'.qLens *
                Assn.list inp.renv.tLensA sc'.tLens *
                Assn.list inp.renv.jArrA sc'.jArr *
                Assn.list inp.renv.bfsMeta sc'.om *
                Assn.list inp.renv.stkBagA sc'.stkBag *
                Assn.list inp.renv.stkReqA sc'.stkReq *
                Assn.list inp.renv.trCtx [rowsOrCliqueD' inp.renv.d inp.renv.h,
                  rocEMaxOf eBound (rowsOrCliqueM inp.renv.h inp.renv.X.length) (rowsOrCliqueD' inp.renv.d inp.renv.h),
                  sc'.trB0, sc'.trM0, inp.renv.gPtr, inp.renv.descPtrsA,
                  inp.renv.out.chOff, inp.renv.out.chVal, inp.renv.brIdA, inp.renv.rootsA, inp.renv.jArrA,
                  inp.renv.stkBagA, inp.renv.stkReqA]) := by
            unfold rocRootScratchAssn; rw [rtTopOp_eq]; ac_rfl
          sep_apply hsc'_st2
          sep_step; sep_step -- outCur2 := mem[st2]
          sep_step; sep_step -- liftCur2 := mem[st2 + 1]
          sep_apply hsc'_st2.symm
          have hs0_eq : sc'.s0 = inp.outCur + R.encode.length + W.encode.length := by
            have h : sc'.s0 = krInp.outCur +
                ((rocModelBagView krInp.renv.hG krInp.renv.hXnd krInp.renv.out krInp.renv.hinv
                  krInp.renv.hfl0 krInp.renv.out.r.1 krInp.renv.out.r.2).tbl.getD krInp.idx
                  (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩)).1.encode.length + W.encode.length := by
              assumption
            simpa only [krInp, he_getD] using h
          have hs1_eq : sc'.s1 = liftHp2 := ‹_›
          rw [hs0_eq, hs1_eq]
          sep_step; sep_step -- mem[rtSt + 1] := outCur2
          sep_step; sep_step -- mem[rtSt + 2] := outCnt + 1
          sep_step -- mem[rtSt + 3] := liftCur2
          have hrtSt_m : (inp.rtSt ↦ inp.rowPtr + R.encode.length + Wj.encode.length) *
              ((inp.rtSt + 1) ↦ inp.outCur + R.encode.length + W.encode.length) *
              ((inp.rtSt + 2) ↦ inp.outCnt + 1) * ((inp.rtSt + 3) ↦ liftHp2) =
              Assn.list inp.rtSt [inp.rowPtr + R.encode.length + Wj.encode.length,
                inp.outCur + R.encode.length + W.encode.length, inp.outCnt + 1, liftHp2] := by
            simp only [Assn.list_cons, Assn.list_nil, mul_one]
            rw [show inp.rtSt + 1 + 1 = inp.rtSt + 2 by wr_omega,
              show inp.rtSt + 2 + 1 = inp.rtSt + 3 by wr_omega]
            ac_rfl
          sep_apply hrtSt_m
          refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
          dsimp only [argRegs, Outcome.value, rocTraceOneRootEntrySpec, Expr.size]
          rw [he_getD]
          refine rt_le_iSup3_gc sc' [(R, W)] liftHp2 _ ?_
          have hW_val : W.IsValid inp.renv.G inp.renv.X R := by
            have h : W.IsValid krInp.renv.G krInp.renv.X
                ((rocModelBagView krInp.renv.hG krInp.renv.hXnd krInp.renv.out krInp.renv.hinv
                  krInp.renv.hfl0 krInp.renv.out.r.1 krInp.renv.out.r.2).tbl.getD krInp.idx
                  (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩)).1 := by assumption
            simpa only [krInp, he_getD] using h
          have hRW_le : R.encode.length + W.encode.length ≤
              rocMaxWitEntryLen inp.renv.G.n inp.renv.X.length inp.renv.d := by
            have h : ((rocModelBagView krInp.renv.hG krInp.renv.hXnd krInp.renv.out krInp.renv.hinv
                  krInp.renv.hfl0 krInp.renv.out.r.1 krInp.renv.out.r.2).tbl.getD krInp.idx
                  (⟨⟨0, []⟩, []⟩, ⟨[], [], []⟩)).1.encode.length + W.encode.length ≤
                rocMaxWitEntryLen krInp.renv.G.n krInp.renv.X.length krInp.renv.d := by assumption
            simpa only [krInp, he_getD] using h
          have hlift_kr : liftHp2 + (inp.remKept - 1) * oneLift + inp.rTailEnd ≤ inp.renv.liftBound := by
            have h : liftHp2 + krInp.rTailNext ≤ krInp.renv.liftBound := by assumption
            dsimp only [krInp] at h; wr_omega
          have hpure : [inp.renv.rtCtx, inp.rtSt, inp.renv.st2] =
                [inp.renv.rtCtx, inp.rtSt, inp.renv.st2] ∧ (0 : ℕ) = 0 ∧
              RocRootScratchValid inp.renv.G.n inp.renv.X.length inp.renv.d inp.renv.out.D.k sc' ∧
              ([(R, W)] : List (ConcreteRow × RowWitness)).length = (if R.detail ≤ inp.renv.d then 1 else 0) ∧
              ([(R, W)] : List (ConcreteRow × RowWitness)).map Prod.fst =
                (if R.detail ≤ inp.renv.d then [R] else []) ∧
              (∀ x ∈ ([(R, W)] : List (ConcreteRow × RowWitness)), x.2.IsValid inp.renv.G inp.renv.X x.1) ∧
              (([(R, W)] : List (ConcreteRow × RowWitness)).flatMap fun x => x.1.encode ++ x.2.encode).length ≤
                ([(R, W)] : List (ConcreteRow × RowWitness)).length *
                  rocMaxWitEntryLen inp.renv.G.n inp.renv.X.length inp.renv.d ∧
              (([(R, W)] : List (ConcreteRow × RowWitness)).flatMap fun x => x.1.encode ++ x.2.encode).length ≤
                inp.outCap ∧
              inp.liftCur ≤ liftHp2 ∧
              liftHp2 + (inp.remKept - ([(R, W)] : List (ConcreteRow × RowWitness)).length) *
                oneLift + inp.rTailEnd ≤ inp.renv.liftBound := by
            refine ⟨rfl, rfl, ‹_›, by simp [hRdet], by simp [hRdet], ?_, by simp; wr_omega,
              by simp; wr_omega, ‹_›, by simpa only [List.length_singleton] using hlift_kr⟩
            intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hW_val
          rw [rt_pure_eq_one hpure, one_mul]
          simp only [List.flatMap_singleton, List.length_append, List.length_singleton,
            List.prod_cons, List.prod_nil, mul_one, krInp, Nat.add_assoc]
          dsimp only [oneLift, e, R, Wj]
          rw [mul_comm ($ _)]
          exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl))
            (Assn.credits_le_gc (by
              unfold rocOneEntryCred
              dsimp only [e, R, Wj] at hRdet hR_len hlab_ge hent6 ⊢
              simp only [hRdet, ↓reduceIte]; wr_omega))
        all_goals dsimp only [krInp, R] at *; rw [he_getD]; wr_omega
      · -- Skipped branch: `inp.renv.d < R.detail`
        have hnotd : ¬ R.detail ≤ inp.renv.d := by wr_omega
        sep_step -- skip
        have hrtSt_m : (inp.rtSt ↦ inp.rowPtr + R.encode.length + Wj.encode.length) *
            ((inp.rtSt + 1) ↦ inp.outCur) * ((inp.rtSt + 2) ↦ inp.outCnt) *
            ((inp.rtSt + 3) ↦ inp.liftCur) =
            Assn.list inp.rtSt [inp.rowPtr + R.encode.length + Wj.encode.length,
              inp.outCur, inp.outCnt, inp.liftCur] := by
          simp only [Assn.list_cons, Assn.list_nil, mul_one]
          rw [show inp.rtSt + 1 + 1 = inp.rtSt + 2 by wr_omega,
            show inp.rtSt + 2 + 1 = inp.rtSt + 3 by wr_omega]
          ac_rfl
        sep_apply hrtSt_m
        refine SE.ret (EvalsTo.const (Nat.two_pow_pos w)) rfl rfl ?_
        dsimp only [argRegs, Outcome.value, rocTraceOneRootEntrySpec, Expr.size]
        rw [he_getD]
        refine rt_le_iSup3_gc sc1 ([] : List (ConcreteRow × RowWitness)) inp.liftCur _ ?_
        have hpure : [inp.renv.rtCtx, inp.rtSt, inp.renv.st2] =
              [inp.renv.rtCtx, inp.rtSt, inp.renv.st2] ∧ (0 : ℕ) = 0 ∧
            RocRootScratchValid inp.renv.G.n inp.renv.X.length inp.renv.d inp.renv.out.D.k sc1 ∧
            (([] : List (ConcreteRow × RowWitness)).length = if R.detail ≤ inp.renv.d then 1 else 0) ∧
            (([] : List (ConcreteRow × RowWitness)).map Prod.fst = if R.detail ≤ inp.renv.d then [R] else []) ∧
            (∀ x ∈ ([] : List (ConcreteRow × RowWitness)), x.2.IsValid inp.renv.G inp.renv.X x.1) ∧
            ((([] : List (ConcreteRow × RowWitness)).flatMap fun x => x.1.encode ++ x.2.encode).length ≤
              ([] : List (ConcreteRow × RowWitness)).length *
                rocMaxWitEntryLen inp.renv.G.n inp.renv.X.length inp.renv.d) ∧
            ((([] : List (ConcreteRow × RowWitness)).flatMap fun x => x.1.encode ++ x.2.encode).length ≤
              inp.outCap) ∧
            inp.liftCur ≤ inp.liftCur ∧
            inp.liftCur + (inp.remKept - ([] : List (ConcreteRow × RowWitness)).length) *
              rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift
                (inp.renv.h, inp.renv.X.length, inp.renv.d) inp.renv.G.size +
              inp.rTailEnd ≤ inp.renv.liftBound :=
          ⟨rfl, rfl, hScV, by simp [hnotd], by simp [hnotd], by simp, by simp, by simp,
           le_rfl, by simpa using hliftBnd⟩
        rw [rt_pure_eq_one hpure, one_mul]
        simp only [List.flatMap_nil, List.length_nil, Nat.add_zero, Nat.sub_zero, Nat.sub_self,
          Assn.list_nil, Assn.block_zero, List.prod_cons, List.prod_nil, mul_one]
        rw [mul_comm ($ _)]
        exact Assn.mul_le_mul_of_le (le_of_eq (by ac_rfl))
          (Assn.credits_le_gc (by
            unfold rocOneEntryCred
            dsimp only [e, R, Wj] at hnotd hR_len hlab_ge hent6 ⊢
            simp only [hnotd, ↓reduceIte]; wr_omega))


/-- Deterministic `Module String` bundling the per-row root-tracing procedures of the rows-or-clique
step of Lemma 14.1. -/
def rocRootTraceRowMod : Module String := ⟨[
  ("rocPrepRowArrays", fun idx => rocPrepRowArrays (idx "fill")),
  ("rocBfsAndEmitWit", fun idx => rocBfsAndEmitWit
    (idx "rocRunBranchBfs") (idx "rocEmitOrigWitness")),
  ("rocTraceKeptRow", fun idx => rocTraceKeptRow
    (idx "copy") (idx "rocBuildRootReq") (idx "rocPrepRowArrays")
    (idx "rocTraceOneRow") (idx "rocBfsAndEmitWit")),
  ("rocTraceOneRootEntry", fun idx => rocTraceOneRootEntry
    (idx "rocScanLabelsDetail") (idx "rocSkipRootWitness") (idx "rocTraceKeptRow"))
]⟩

theorem rocRootTraceRowMod_noRand : rocRootTraceRowMod.NoRand := by
  unfold rocRootTraceRowMod; wram_no_rand

end MinorDecomp

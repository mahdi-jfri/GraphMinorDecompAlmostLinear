module

public import MinorDecomp.Folio.RocPostorderAlgo
public import MinorDecomp.Folio.RocBagHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Postorder pass driver (value mode and model-mode descriptor unpacking) for the rows-or-clique step
of Lemma 14.1

This file builds and verifies the complete postorder pass of **the rows-or-clique step of Lemma
14.1** ("Rows or a clique", Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

1. **Almost-linear pass budgets (`Section 2`):**
   `rocPostCoreBud` and `rocPassValBud`, together with `AlmostLinear` proofs
   `almostLinear_rocPostCoreBud` and `almostLinear_rocPassValBud`.
2. **Folio transfer & root table extraction (`Section 4`):**
   `isFolioRows_of_map_folioVia_eq` transfers `IsFolioRows` along an injective terminal renaming
   whose `folioVia` agrees with `folio G X d'`; `rocRootValRows_of_postInv` extracts the root bag's
   detail-`d'` value-mode rows on `(G, X)` from `RocPostLoopInv`.
3. **Shared postorder core (`Section 5`):**
   `rocPostorderCore` runs `rocComputeParams`, `rocPrepTree`, and `rocPostorderLoop`, storing
   `[hdrPtr, hpLoop]` at `hpCore, hpCore + 1`, with `rocPostorderCore_meets` and exact block
   collapse `rocPostCoreAssn_to_block`.
4. **Value-mode full pass (`Section 6`):**
   `rocPassVal` calls `rocPostorderCore` with `mode = 0`, returns `[1]` on early clique detection
   (`flag = 1`), and otherwise filters the root bag's detail-`d'` rows to `R.detail ≤ d` via
   `rocFilterValRows`, meeting `rowsOrCliqueValSpec` (`rocPassVal_meets`).
5. **Model-mode bag-descriptor unpacking (`Section 7`):**
   When `rocPostorderCore` finishes with `mode = 1` and `flag = 0`, constructs
   `V u : BagAssemblyView G d' eMax` for every bag `u < k` (`rocModelBagView`), proves the exact
   separation-logic factorization `rocPostCoreAssn_model_eq` exposing `∏_{u < k} bagDescAssn`
   (reversible via `.symm` before `rocPostCoreAssn_to_block`), proves the root folio transfer
   `rocModelRoot_folio_rows`, and proves the linear table-length sum `rocModel_sum_tbl_length_le`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Postorder pass budgets and `AlmostLinear` closure -/

/-- Total budget (heap words and step credits) for `rocPostorderCore` as a function of
`(h, a, d)` and `G.size`. -/
noncomputable def rocPostCoreBud (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (T_m : ℕ × ℕ → ℕ) (T_t : ℕ → ℕ) (T_e T_q : ℕ × ℕ → ℕ)
    (p : ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  let h := p.1; let a := p.2.1; let d := p.2.2
  let m := rowsOrCliqueM h a
  let d' := rowsOrCliqueD' d h
  let eMax := rocEMaxOf eBound m d'
  let pVal := rocParamP h m eMax
  rocComputeParamsBud eBound T_m T_t T_e T_q h a d +
  rocPrepTreeBud C_lean C'_lean m a N N +
  rocPostLoopBud C_lean C'_lean eBound C_tg T_bag p N +
  h + d + d' + pVal + 600

/-- Total budget (heap words and step credits) for the value-mode pass `rocPassVal`. -/
noncomputable def rocPassValBud (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (T_m : ℕ × ℕ → ℕ) (T_t : ℕ → ℕ) (T_e T_q : ℕ × ℕ → ℕ)
    (p : ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  rocPostCoreBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q p N +
  250 * rocPostLoopBud C_lean C'_lean eBound C_tg T_bag p N + 600

private lemma pp_comp_add {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x + g x) :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma pp_comp_mul {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x * g x) :=
  Primrec.nat_mul.to_comp.comp hf hg

private lemma pp_comp_pair_fst_snd1 {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun x : ℕ × ℕ × ℕ => f (x.1, x.2.1)) :=
  hf.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd))

private lemma pp_comp_pair2 {f : ℕ → ℕ → ℕ} {g h : ℕ × ℕ × ℕ → ℕ}
    (hf : Computable (fun p : ℕ × ℕ => f p.1 p.2))
    (hg : Computable g) (hh : Computable h) :
    Computable (fun x : ℕ × ℕ × ℕ => f (g x) (h x)) :=
  hf.comp (Computable.pair hg hh)

private lemma pp_comp_triple3 {f : ℕ → ℕ → ℕ → ℕ} {g h : ℕ × ℕ × ℕ → ℕ}
    (hf : Computable (fun p : ℕ × ℕ × ℕ => f p.1 p.2.1 p.2.2))
    (hg : Computable g) (hh : Computable h) :
    Computable (fun x : ℕ × ℕ × ℕ => f x.1 (g x) (h x)) :=
  hf.comp (Computable.pair Computable.fst (Computable.pair hg hh))

private lemma pp_comp_m : Computable (fun x : ℕ × ℕ × ℕ => rowsOrCliqueM x.1 x.2.1) :=
  pp_comp_pair_fst_snd1 computable_rowsOrCliqueM

private lemma pp_comp_d' : Computable (fun x : ℕ × ℕ × ℕ => rowsOrCliqueD' x.2.2 x.1) := by
  have heq : (fun x : ℕ × ℕ × ℕ => rowsOrCliqueD' x.2.2 x.1) =
      fun x => x.2.2 + (x.1 - x.2.2) := by funext x; unfold rowsOrCliqueD'; wr_omega
  rw [heq]
  have hfst : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have hd : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  exact pp_comp_add hd (Primrec.nat_sub.to_comp.comp hfst hd)

private lemma pp_comp_eMax {eBound : ℕ × ℕ → ℕ} (heB : Computable eBound) :
    Computable (fun x : ℕ × ℕ × ℕ =>
      rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1)) :=
  pp_comp_pair2 (computable_rocEMaxOf heB) pp_comp_m pp_comp_d'

private lemma pp_comp_pVal {eBound : ℕ × ℕ → ℕ} (heB : Computable eBound) :
    Computable (fun x : ℕ × ℕ × ℕ =>
      rocParamP x.1 (rowsOrCliqueM x.1 x.2.1)
        (rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1))) :=
  pp_comp_triple3 computable_rocParamP pp_comp_m (pp_comp_eMax heB)

theorem almostLinear_rocPostCoreBud {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {T_m : ℕ × ℕ → ℕ} {T_t : ℕ → ℕ} {T_e T_q : ℕ × ℕ → ℕ}
    (hCl : Computable C_lean) (heB : Computable eBound) (hCtg : Computable C_tg)
    (hTbag : AlmostLinear T_bag) (hTm : Computable T_m) (hTt : Computable T_t)
    (hTe : Computable T_e) (hTq : Computable T_q) :
    AlmostLinear (rocPostCoreBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q) := by
  have h1 : AlmostLinear (fun p : ℕ × ℕ × ℕ => fun _ : ℕ =>
      rocComputeParamsBud eBound T_m T_t T_e T_q p.1 p.2.1 p.2.2 +
      p.1 + p.2.2 + rowsOrCliqueD' p.2.2 p.1 +
      rocParamP p.1 (rowsOrCliqueM p.1 p.2.1)
        (rocEMaxOf eBound (rowsOrCliqueM p.1 p.2.1) (rowsOrCliqueD' p.2.2 p.1)) + 600) := by
    apply AlmostLinear.of_computable_const
    have hpB := computable_rocComputeParamsBud heB hTm hTt hTe hTq
    have hfst : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
    have hd : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
    exact pp_comp_add (pp_comp_add (pp_comp_add (pp_comp_add (pp_comp_add hpB hfst) hd) pp_comp_d')
      (pp_comp_pVal heB)) (Computable.const 600)
  have h2 : AlmostLinear (fun p : ℕ × ℕ × ℕ => fun N : ℕ =>
      rocPrepTreeBud C_lean C'_lean (rowsOrCliqueM p.1 p.2.1) p.2.1 N N) := by
    let cA : ℕ × ℕ × ℕ → ℕ := fun p =>
      2600 * (C_lean (rowsOrCliqueM p.1 p.2.1) + C'_lean) + 690
    let cB : ℕ × ℕ × ℕ → ℕ := fun p =>
      2600 * (C_lean (rowsOrCliqueM p.1 p.2.1) + C'_lean * (p.2.1 * p.2.1 + 1)) +
      150 * (p.2.1 * p.2.1) + 320 * p.2.1 + 4500
    have ha : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
    have ha2 : Computable (fun x : ℕ × ℕ × ℕ => x.2.1 * x.2.1) := pp_comp_mul ha ha
    have hClm : Computable (fun x : ℕ × ℕ × ℕ => C_lean (rowsOrCliqueM x.1 x.2.1)) := hCl.comp pp_comp_m
    have hcA : Computable cA :=
      pp_comp_add (pp_comp_mul (Computable.const 2600) (pp_comp_add hClm (Computable.const C'_lean)))
        (Computable.const 690)
    have hcB : Computable cB :=
      pp_comp_add
        (pp_comp_add
          (pp_comp_add
            (pp_comp_mul (Computable.const 2600)
              (pp_comp_add hClm (pp_comp_mul (Computable.const C'_lean)
                (pp_comp_add ha2 (Computable.const 1)))))
            (pp_comp_mul (Computable.const 150) ha2))
          (pp_comp_mul (Computable.const 320) ha))
        (Computable.const 4500)
    refine AlmostLinear.of_le (fun p N => ?_) (AlmostLinear.linear hcA hcB)
    unfold rocPrepTreeBud; dsimp only [cA, cB]; ring_nf; wr_omega
  have h3 : AlmostLinear (rocPostLoopBud C_lean C'_lean eBound C_tg T_bag) :=
    almostLinear_rocPostLoopBud hCl heB hCtg hTbag
  refine AlmostLinear.of_le (fun p N => ?_) (AlmostLinear.add (AlmostLinear.add h1 h2) h3)
  unfold rocPostCoreBud; dsimp only; wr_omega

theorem almostLinear_rocPassValBud {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {T_m : ℕ × ℕ → ℕ} {T_t : ℕ → ℕ} {T_e T_q : ℕ × ℕ → ℕ}
    (hCl : Computable C_lean) (heB : Computable eBound) (hCtg : Computable C_tg)
    (hTbag : AlmostLinear T_bag) (hTm : Computable T_m) (hTt : Computable T_t)
    (hTe : Computable T_e) (hTq : Computable T_q) :
    AlmostLinear (rocPassValBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q) := by
  have hcore := almostLinear_rocPostCoreBud (C'_lean := C'_lean) hCl heB hCtg hTbag hTm hTt hTe hTq
  have hloop := almostLinear_rocPostLoopBud (C'_lean := C'_lean) hCl heB hCtg hTbag
  exact AlmostLinear.add (AlmostLinear.add hcore (AlmostLinear.const_mul 250 hloop))
    (AlmostLinear.const 600)

/-! ## Section 2: Separation-logic helpers, folio transfer, and root-table extraction -/

private lemma block_merge_pp {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Assn.block a (b - a) * Assn.block b (c - b) = Assn.block a (c - a) := by
  have h1 : Assn.block a (b - a) * Assn.block (a + (b - a)) (c - b) =
      Assn.block a ((b - a) + (c - b)) := (Assn.block_add a (b - a) (c - b)).symm
  rw [show a + (b - a) = b by wr_omega, show (b - a) + (c - b) = c - a by wr_omega] at h1
  exact h1

private lemma pure_eq_one_pp {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  rw [show P = True from propext (iff_true_intro h), Assn.pure_true]

@[irreducible] private def ppOpaque (A : Assn) : Assn := A

private lemma ppOpaque_eq (A : Assn) : A = ppOpaque A := by
  unfold ppOpaque; rfl

private lemma tree_dist_lt_k_pp {D : TreeDecomp} (hT : D.tree.IsTree) (r t : Fin D.k) :
    D.tree.dist r t < D.k := by
  obtain ⟨p, hp, hlen⟩ := (hT.1.preconnected r t).exists_path_of_dist
  rw [← hlen]
  have hle : p.support.length ≤ Fintype.card (Fin D.k) := hp.support_nodup.length_le_card
  simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
  wr_omega

/-- Cast a `Row S₁` across a set equality `S₁ = S₂`. -/
private def rowCast {S₁ S₂ : Finset ℕ} (h : S₁ = S₂) (R : Row S₁) : Row S₂ where
  n := R.n
  graph := R.graph
  label := R.label
  label_subset := fun u => h ▸ R.label_subset u
  label_disjoint := R.label_disjoint

private lemma rowCast_detail {S₁ S₂ : Finset ℕ} (h : S₁ = S₂) (R : Row S₁) :
    (rowCast h R).detail = R.detail := rfl

private lemma rowCast_hasModel_iff {G : Graph} {S₁ S₂ : Finset ℕ} (h : S₁ = S₂) (R : Row S₁) :
    (rowCast h R).HasModel G ↔ R.HasModel G := by
  subst h; exact Iff.rfl

private lemma toFinset_map_eq (φ : ℕ → ℕ) (X : List ℕ) :
    (X.map φ).toFinset = X.toFinset.image φ := by
  ext y; simp

private lemma concreteRow_toRow_map_label {X : List ℕ} (hnd : X.Nodup) {φ : ℕ → ℕ}
    (hφ : Set.InjOn φ X.toFinset) (hnd' : (X.map φ).Nodup)
    {R : ConcreteRow} (hR : R.IsValid X.length) (u : Fin R.graph.n) :
    (R.toRow (X.map φ) hnd' (by simpa using hR)).label u =
      ((R.toRow X hnd hR).map φ hφ).label u := by
  simp only [ConcreteRow.toRow, Row.map]
  ext y
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hilt : i < X.length := (hR.2.2.1 u.1 u.2).2 i hi
    refine ⟨X.getD i 0, ⟨i, hi, rfl⟩, ?_⟩
    rw [List.getD_eq_getElem (X.map φ) 0 (by simp [hilt]), List.getElem_map,
      List.getD_eq_getElem X 0 hilt]
  · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    have hilt : i < X.length := (hR.2.2.1 u.1 u.2).2 i hi
    refine ⟨i, hi, ?_⟩
    rw [List.getD_eq_getElem (X.map φ) 0 (by simp [hilt]), List.getElem_map,
      List.getD_eq_getElem X 0 hilt]

private lemma concreteRow_toRow_map_hasModel_iff {J : Graph} {X : List ℕ} (hnd : X.Nodup)
    {φ : ℕ → ℕ} (hφ : Set.InjOn φ X.toFinset) (hnd' : (X.map φ).Nodup)
    {R : ConcreteRow} (hR : R.IsValid X.length) :
    (R.toRow (X.map φ) hnd' (by simpa using hR)).HasModel J ↔
      ((R.toRow X hnd hR).map φ hφ).HasModel J := by
  have hS : (X.map φ).toFinset = X.toFinset.image φ := toFinset_map_eq φ X
  have hlbl := concreteRow_toRow_map_label hnd hφ hnd' hR
  constructor
  · rintro ⟨M⟩
    exact ⟨RowModel.mk M.branch M.branch_subset M.branch_connected M.branch_disjoint
      (fun u => (congrArg (M.branch u ∩ ·) hS.symm).trans ((M.branch_inter_names u).trans (hlbl u)))
      M.has_join⟩
  · rintro ⟨M⟩
    exact ⟨RowModel.mk M.branch M.branch_subset M.branch_connected M.branch_disjoint
      (fun u => (congrArg (M.branch u ∩ ·) hS).trans ((M.branch_inter_names u).trans (hlbl u).symm))
      M.has_join⟩

/-- Transfer `IsFolioRows` from `(J, X.map φ)` back to `(G, X)` whenever `φ` is injective on
`X.toFinset` and `folioVia J X.toFinset φ hφ d' = folio G X.toFinset d'`. -/
theorem isFolioRows_of_map_folioVia_eq {G J : Graph} {X : List ℕ} {hnd : X.Nodup}
    {φ : ℕ → ℕ} {hφ : Set.InjOn φ X.toFinset} {hnd' : (X.map φ).Nodup} {d' : ℕ}
    {rows : List ConcreteRow}
    (hfol : folioVia J X.toFinset φ hφ d' = folio G X.toFinset d')
    (hrows : IsFolioRows J (X.map φ) hnd' d' rows) :
    IsFolioRows G X hnd d' rows := by
  have hS : X.toFinset.image φ = (X.map φ).toFinset := (toFinset_map_eq φ X).symm
  have hfol_iff := folioVia_eq_iff.mp (hfol.trans (folioVia_id G X.toFinset d').symm)
  refine ⟨?_, ?_, ?_⟩
  · -- Soundness
    intro R hRmem
    obtain ⟨hR', hdet, hmodJ⟩ := hrows.1 R hRmem
    have hR : R.IsValid X.length := by simpa using hR'
    have hmod_map : ((R.toRow X hnd hR).map φ hφ).HasModel J :=
      (concreteRow_toRow_map_hasModel_iff hnd hφ hnd' hR).mp hmodJ
    have hdet_row : (R.toRow X hnd hR).detail ≤ d' := by
      rwa [ConcreteRow.toRow_detail X hnd R hR]
    have hmod_id : ((R.toRow X hnd hR).map id (Set.injOn_id _)).HasModel G :=
      (hfol_iff (R.toRow X hnd hR) hdet_row).mp hmod_map
    have hmodG : (R.toRow X hnd hR).HasModel G := by
      rcases hmod_id with ⟨M⟩
      exact ⟨RowModel.mk M.branch M.branch_subset M.branch_connected M.branch_disjoint
        (fun u => by simpa [Row.map] using M.branch_inter_names u) M.has_join⟩
    exact ⟨hR, hdet, hmodG⟩
  · -- Deduplication
    intro i hi j hj hij hRi hRj hEq
    have hRi' : (rows[i]'hi).IsValid (X.map φ).length := by simpa using hRi
    have hRj' : (rows[j]'hj).IsValid (X.map φ).length := by simpa using hRj
    obtain ⟨e⟩ := Quotient.exact hEq
    have hIso' : RowIso ((rows[i]'hi).toRow (X.map φ) hnd' hRi')
        ((rows[j]'hj).toRow (X.map φ) hnd' hRj') :=
      { toGraphIso := ⟨e.toGraphIso.toEquiv, e.toGraphIso.map_rel_iff'⟩
        map_label := fun u => by
          have h1 := concreteRow_toRow_map_label hnd hφ hnd' hRi u
          have h2 := concreteRow_toRow_map_label hnd hφ hnd' hRj (e.toGraphIso u)
          exact h2.trans (by simp only [Row.map, e.map_label u]; exact h1.symm) }
    exact hrows.2.1 i hi j hj hij hRi' hRj' (Quotient.sound ⟨hIso'⟩)
  · -- Completeness
    intro c hc
    refine Quotient.inductionOn c (fun R_abs hc => ?_) hc
    have hdet : R_abs.detail ≤ d' := hc.1
    have hmodG : R_abs.HasModel G := hc.2
    have hmod_id : (R_abs.map id (Set.injOn_id _)).HasModel G := by
      rcases hmodG with ⟨M⟩
      exact ⟨RowModel.mk M.branch M.branch_subset M.branch_connected M.branch_disjoint
        (fun u => by simpa [Row.map] using M.branch_inter_names u) M.has_join⟩
    have hmodJ : (R_abs.map φ hφ).HasModel J := (hfol_iff R_abs hdet).mpr hmod_id
    let R_c : Row (X.map φ).toFinset := rowCast hS (R_abs.map φ hφ)
    have hcJ : (⟦R_c⟧ : RowClass (X.map φ).toFinset) ∈ folio J (X.map φ).toFinset d' := by
      refine ⟨?_, ?_⟩
      · change R_c.detail ≤ d'; rw [rowCast_detail, Row.map_detail]; exact hdet
      · change R_c.HasModel J; exact (rowCast_hasModel_iff hS _).mpr hmodJ
    obtain ⟨R, hRmem, hR', hEq'⟩ := hrows.2.2 ⟦R_c⟧ hcJ
    have hR : R.IsValid X.length := by simpa using hR'
    obtain ⟨e⟩ := Quotient.exact hEq'
    have hIso : RowIso (R.toRow X hnd hR) R_abs :=
      { toGraphIso := e.toGraphIso
        map_label := fun u => by
          have hl := e.map_label u
          rw [concreteRow_toRow_map_label hnd hφ hnd' hR u] at hl
          change (R_abs.label (e.toGraphIso u)).image φ = ((R.toRow X hnd hR).label u).image φ at hl
          ext x
          constructor
          · intro hx
            have hfx : φ x ∈ ((R.toRow X hnd hR).label u).image φ :=
              hl ▸ Finset.mem_image_of_mem φ hx
            obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp hfx
            have hxy := hφ ((R.toRow X hnd hR).label_subset u hy)
              (R_abs.label_subset (e.toGraphIso u) hx) hfy
            rwa [← hxy]
          · intro hx
            have hfx : φ x ∈ (R_abs.label (e.toGraphIso u)).image φ :=
              hl.symm ▸ Finset.mem_image_of_mem φ hx
            obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp hfx
            have hxy := hφ (R_abs.label_subset (e.toGraphIso u) hy)
              ((R.toRow X hnd hR).label_subset u hx) hfy
            rwa [← hxy] }
    exact ⟨R, hRmem, hR, Quotient.sound ⟨hIso⟩⟩

/-- At `idx = out.D.k`, the last entry of `postorderList out.D.k out.dist` is the root `out.r.1`. -/
theorem rocPostorder_last_eq_root {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) :
    (postorderList out.D.k out.dist).getD (out.D.k - 1) 0 = out.r.1 := by
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  have hpo_len : (postorderList out.D.k out.dist).length = out.D.k :=
    postorderList_length hk_pos out.dist
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  refine postorderList_last_eq_root out.r.2 ?_ ?_
  · intro t ht
    rw [out.hdist ⟨t, ht⟩]
    exact tree_dist_lt_k_pp out.hD_G.2.2.1 out.r ⟨t, ht⟩
  · intro t ht
    rw [out.hdist ⟨t, ht⟩, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
    constructor
    · rintro (hEq | hnr)
      · exact (congrArg Fin.val hEq).symm
      · exact absurd (out.hD_G.2.2.1.connected out.r ⟨t, ht⟩) hnr
    · intro hEq
      left; exact Fin.ext hEq.symm

/-- Extract the root bag's detail-`d'` value-mode rows on `(G, X)` when `rocPostorderLoop` finishes
in value mode (`mode = 0`) with `st.flag = 0`. -/
theorem rocRootValRows_of_postInv {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 0 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) :
    ∃ rows : List ConcreteRow,
      st.lastTblPtr = (st.recs out.r.1).tblPtr ∧
      st.lastTblLen = (encodeConcreteRows rows).length ∧
      (st.recs out.r.1).tbl = encodeConcreteRows rows ∧
      (∀ R ∈ rows, R.labels.length = R.graph.n) ∧
      IsFolioRows G X hXnd (rowsOrCliqueD' d h) rows := by
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  have hlast_r := rocPostorder_last_eq_root out
  obtain ⟨hrecs, _, hpos⟩ := hinv.2.2.2.2.2.2.1 hfl0
  obtain ⟨_, hltPtr, hltLen⟩ := hpos hk_pos
  rw [hlast_r] at hltPtr hltLen
  have hr_rec := hrecs (out.D.k - 1) (by wr_omega)
  rw [hlast_r] at hr_rec
  have hval := hr_rec.2.2.2.2.1
  wr_set B := bagFun out.D out.r.1
  wr_set d' := rowsOrCliqueD' d h
  have hS_eq : sepFun X out.r.1 out.high (bagFun out.D) out.r.1 = X :=
    sepFun_root X out.r.1 out.high (bagFun out.D)
  have hfol_r := hval.2.2.2.2.2.2.2.2.1 out.r.2
  have hq_r := hval.2.2.2.2.2.2.2.2.2.1
  rw [hS_eq] at hfol_r hq_r
  obtain ⟨rows, hSren_nd, htbl_eq, hrows_Jr⟩ := hq_r
  have hXsub : ∀ v ∈ X, v ∈ B := fun v hv =>
    (mem_bag_iff_mem_bagFun out.D out.r.1 v).mp (out.hrX (List.mem_toFinset.mpr hv))
  have hφ_inj : Set.InjOn (fun v => B.idxOf v) X.toFinset := fun a ha b hb hEq => by
    dsimp only at hEq
    have ha' := getD_idxOf_of_mem (hXsub a (List.mem_toFinset.mp ha))
    have hb' := getD_idxOf_of_mem (hXsub b (List.mem_toFinset.mp hb))
    rw [← ha', ← hb', hEq]
  have hroot_fol := rocSubGraph_root_folio hG out.hD_G out.r out.hdist out.hhigh
    (out.hBnd out.r.1 out.r.2) hXsub d'
  have hfol_via_J :
      folioVia (rocAssembledGraph G B (ownedEdgeIdsFun G out.dist out.high out.r.1)
        ((childrenFun out.par out.r.1 out.D.k out.r.1).map (sepFun X out.r.1 out.high (bagFun out.D)))
        (st.recs out.r.1).chGraphs) X.toFinset (fun v => B.idxOf v) hφ_inj d' =
      folio G X.toFinset d' := by
    refine Eq.trans ?_ hroot_fol
    refine folioVia_eq_iff.mpr fun R hRdet => ?_
    have hS_img : X.toFinset.image (fun v => B.idxOf v) = (X.map fun v => B.idxOf v).toFinset :=
      (toFinset_map_eq _ X).symm
    let R' := rowCast hS_img (R.map (fun v => B.idxOf v) hφ_inj)
    have hR'det : R'.detail ≤ d' := by rw [rowCast_detail, Row.map_detail]; exact hRdet
    have h1 := folio_eq_iff.mp hfol_r R' hR'det
    exact (rowCast_hasModel_iff hS_img _).symm.trans (h1.trans (rowCast_hasModel_iff hS_img _))
  have hrows_G : IsFolioRows G X hXnd d' rows :=
    isFolioRows_of_map_folioVia_eq hfol_via_J hrows_Jr
  refine ⟨rows, hltPtr, by rw [hltLen, htbl_eq], htbl_eq, ?_, hrows_G⟩
  intro R hR
  exact (hrows_G.1 R hR).1.2.1

/-! ## Section 3: Shared postorder core (`rocPostorderCore`) -/

/-- Shared postorder driver for both value mode (`mode = 0`) and model mode (`mode = 1`):
writes the 10-word runtime config at `hpCore + 2`, prepares the rooted lean tree decomposition at
`hp1`, runs the bottom-up postorder loop at `hp2`, records `[hp1, hp2]` at `hpCore, hpCore + 1`,
and returns `endHp`. -/
wram_def rocPostorderCore (paramsP prepP loopP : ℕ) (mode, h, d, gPtr, xPtr, a, hpCore) {
  cfgPtr := hpCore + 2
  hp1 := paramsP(mode, h, a, d, cfgPtr, hpCore + 12)
  m := mem[cfgPtr + 5]
  hp2 := prepP(m, gPtr, xPtr, a, hp1)
  hp3 := loopP(cfgPtr, hp1, gPtr, hp2)
  mem[hpCore] := hp1
  mem[hpCore + 1] := hp2
  return hp3
}

/-- Bundled heap ownership of `[hpCore, st.curHp)` produced by `rocPostorderCore`. -/
def rocPostCoreAssn (eBound : ℕ × ℕ → ℕ) {G : Graph} {X : List ℕ} {h : ℕ}
    (hpCore hp1 hp2 xPtr mode d : ℕ)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length)) (st : RocPostLoopState) : Assn :=
  (hpCore ↦ hp1) * (hpCore + 1 ↦ hp2) *
  rocCfgAssn eBound (hpCore + 2) mode h X.length d *
  Assn.block (hpCore + 12) (hp1 - (hpCore + 12)) *
  rocPrepTreeAssn hp1 hp2 xPtr out *
  rocPostStateArrays G.n hp2 out.D.k st *
  rocPostLoopWork out (hp2 + G.n + out.D.k + out.D.k + 3) out.D.k st

private lemma rocCfgAssn_le_block (eBound : ℕ × ℕ → ℕ) (p mode h a d : ℕ) :
    rocCfgAssn eBound p mode h a d ≤ Assn.block p 10 := by
  unfold rocCfgAssn
  calc _ ≤ Assn.block p 5 * Assn.block (p + 5) 5 :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) (Assn.list_le_block rfl)
    _ = Assn.block p 10 := (Assn.block_add p 5 5).symm

private lemma rocPostStateArrays_to_block {n hpLoop k : ℕ} {st : RocPostLoopState}
    (hall : st.allHPtrs.length = k) (hdp : st.descPtrs.length = k) :
    rocPostStateArrays n hpLoop k st ≤ Assn.block hpLoop (n + k + k + 3) := by
  unfold rocPostStateArrays
  calc _ ≤ Assn.block hpLoop n * Assn.block (hpLoop + n) k *
        Assn.block (hpLoop + n + k) k * Assn.block (hpLoop + n + k + k) 3 := by
        refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.list_le_block (List.length_replicate ..)) (Assn.list_le_block hall))
          (Assn.list_le_block hdp)) (Assn.list_le_block rfl)
    _ = Assn.block hpLoop (n + k + k + 3) := by
        rw [← Assn.block_add hpLoop n k,
          show hpLoop + n + k = hpLoop + (n + k) by wr_omega,
          ← Assn.block_add hpLoop (n + k) k,
          show hpLoop + (n + k) + k = hpLoop + (n + k + k) by wr_omega,
          ← Assn.block_add hpLoop (n + k + k) 3]

/-- Collapse the entire heap region `[hpCore, st.curHp)` owned by `rocPostCoreAssn` into the single
contiguous block `Assn.block hpCore (st.curHp - hpCore)`, in either branch (`st.flag = 0` or `1`). -/
theorem rocPostCoreAssn_to_block {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h mode d hpCore hp1 hp2 xPtr maxCur : ℕ}
    (hG : G.IsValid)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hhp1 : hpCore + 12 ≤ hp1)
    (hhp1_bo : hp1 + 16 ≤ out.boPtr)
    (hoe_hp2 : out.oeVal + G.m ≤ hp2)
    (hinv : RocPostLoopInv eBound C_tg T_bag out mode h d
      (hp2 + G.n + out.D.k + out.D.k + 3) maxCur out.D.k st) :
    rocPostCoreAssn eBound hpCore hp1 hp2 xPtr mode d out st ≤
      Assn.block hpCore (st.curHp - hpCore) := by
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  have hhp1_le_hp2 : hp1 ≤ hp2 := by
    rcases out.hlayout with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    wr_omega
  wr_set baseCur := hp2 + G.n + out.D.k + out.D.k + 3
  have hbase_le : baseCur ≤ st.curHp := hinv.2.2.1
  have hwork_blk : rocPostLoopWork out baseCur out.D.k st ≤
      Assn.block baseCur (st.curHp - baseCur) := by
    by_cases hfl0 : st.flag = 0
    · exact rocPostLoopWork_active_to_block out hinv hfl0
    · rw [rocPostLoopWork_eq_clique out baseCur out.D.k st hfl0]
  have h2_blk : (hpCore ↦ hp1) * (hpCore + 1 ↦ hp2) ≤ Assn.block hpCore 2 := by
    have hlist : (hpCore ↦ hp1) * (hpCore + 1 ↦ hp2) = Assn.list hpCore [hp1, hp2] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one]
    rw [hlist]; exact Assn.list_le_block rfl
  have htree_blk : rocPrepTreeAssn hp1 hp2 xPtr out ≤ Assn.block hp1 (hp2 - hp1) :=
    rocPrepTreeAssn_to_block hG out hhp1_bo hoe_hp2
  have hst_blk : rocPostStateArrays G.n hp2 out.D.k st ≤ Assn.block hp2 (baseCur - hp2) := by
    rw [show baseCur - hp2 = G.n + out.D.k + out.D.k + 3 by dsimp only [baseCur]; wr_omega]
    exact rocPostStateArrays_to_block hinv.2.2.2.2.1 hinv.2.2.2.2.2.1
  unfold rocPostCoreAssn
  calc _ ≤ Assn.block hpCore 2 * Assn.block (hpCore + 2) 10 *
        Assn.block (hpCore + 12) (hp1 - (hpCore + 12)) *
        Assn.block hp1 (hp2 - hp1) *
        Assn.block hp2 (baseCur - hp2) *
        Assn.block baseCur (st.curHp - baseCur) := by
        exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h2_blk
            (rocCfgAssn_le_block eBound (hpCore + 2) mode h X.length d)) le_rfl)
          htree_blk) hst_blk) hwork_blk
    _ = Assn.block hpCore (st.curHp - hpCore) := by
        rw [← Assn.block_add hpCore 2 10,
          show (2 : ℕ) + 10 = (hpCore + 12) - hpCore by wr_omega,
          block_merge_pp (by wr_omega) hhp1,
          block_merge_pp (by wr_omega) hhp1_le_hp2,
          block_merge_pp (by wr_omega) (by dsimp only [baseCur]; wr_omega),
          block_merge_pp (by wr_omega) hbase_le]

/-- Named input for `rocPostorderCoreSpec`. -/
structure RocPostCoreInput where
  mode : ℕ
  h : ℕ
  d : ℕ
  G : Graph
  X : List ℕ
  gPtr : ℕ
  xPtr : ℕ
  hpCore : ℕ
  r : ℕ

/-- Specification of `rocPostorderCore`. -/
def rocPostorderCoreSpec (w : ℕ) (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (T_m : ℕ × ℕ → ℕ) (T_t : ℕ → ℕ) (T_e T_q : ℕ × ℕ → ℕ) :
    Spec RocPostCoreInput where
  pre := fun inp args =>
    let bud := rocPostCoreBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q
      (inp.h, inp.X.length, inp.d) inp.G.size
    ⌜args = [inp.mode, inp.h, inp.d, inp.gPtr, inp.xPtr, inp.X.length, inp.hpCore] ∧
      (inp.mode = 0 ∨ inp.mode = 1) ∧ 2 ≤ inp.h ∧
      inp.G.IsValid ∧ inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.xPtr + inp.X.length < 2 ^ w ∧
      inp.hpCore + bud + inp.r < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.xPtr inp.X *
    Assn.free inp.hpCore (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args endHp =>
    let m := rowsOrCliqueM inp.h inp.X.length
    let L := C_lean m * (inp.G.size + 1) + C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1)
    let loopBud := rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (inp.h, inp.X.length, inp.d) inp.G.size
    let bud := rocPostCoreBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q
      (inp.h, inp.X.length, inp.d) inp.G.size
    ⨆ (hp1 : ℕ) (hp2 : ℕ) (out : RocPrepTreeOut inp.G inp.X m) (st : RocPostLoopState),
      let baseCur := hp2 + inp.G.n + out.D.k + out.D.k + 3
      ⌜args = [inp.mode, inp.h, inp.d, inp.gPtr, inp.xPtr, inp.X.length, inp.hpCore] ∧
        inp.hpCore + 12 ≤ hp1 ∧ hp1 + 16 ≤ out.boPtr ∧ out.oeVal + inp.G.m ≤ hp2 ∧
        baseCur ≤ endHp ∧ endHp ≤ hp2 + loopBud ∧ endHp ≤ inp.hpCore + bud ∧
        endHp = st.curHp ∧ out.D.k ≤ L ∧ totalBagSize out.D ≤ L ∧
        RocPostLoopInv eBound C_tg T_bag out inp.mode inp.h inp.d baseCur (hp2 + loopBud) out.D.k st⌝ *
      Assn.list inp.gPtr inp.G.encode *
      Assn.list inp.xPtr inp.X *
      rocPostCoreAssn eBound inp.hpCore hp1 hp2 inp.xPtr inp.mode inp.d out st *
      Assn.free endHp inp.r

private lemma rocCfgAssn_split_m (eBound : ℕ × ℕ → ℕ) (p mode h a d : ℕ) :
    ∃ rest : Assn,
      rocCfgAssn eBound p mode h a d =
        ((p + 5) ↦ rowsOrCliqueM h a) * ppOpaque rest := by
  unfold rocCfgAssn
  dsimp only
  rw [Assn.list_cons (p + 5)]
  refine ⟨Assn.list p [mode, h, a, d, rowsOrCliqueD' d h] *
    Assn.list (p + 5 + 1)
      [rowsOrCliqueT h, rocEMaxOf eBound (rowsOrCliqueM h a) (rowsOrCliqueD' d h),
       rowsOrCliqueT h * rowsOrCliqueT h *
         max (rowsOrCliqueM h a) (rocEMaxOf eBound (rowsOrCliqueM h a) (rowsOrCliqueD' d h) + 1),
       apexGridOrder h (rowsOrCliqueT h * rowsOrCliqueT h *
         max (rowsOrCliqueM h a) (rocEMaxOf eBound (rowsOrCliqueM h a) (rowsOrCliqueD' d h) + 1))], ?_⟩
  rw [← ppOpaque_eq]; ac_rfl

private lemma rocPostCore_re (C P0 P1 BLK X G CFG TR ST WK FR : Assn) :
    C * (P0 * (P1 * (BLK * (X * (G * (CFG * (TR * (ST * (WK * FR))))))))) =
    G * X * (P0 * P1 * CFG * BLK * TR * ST * WK) * FR * C := by ac_rfl

theorem rocPostorderCore_meets {w : ℕ} {p : Program} {f paramsP prepP loopP : ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {T_m : ℕ × ℕ → ℕ} {T_t : ℕ → ℕ} {T_e T_q : ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocPostorderCore paramsP prepP loopP))
    (hpar : Meets w p paramsP (rocComputeParamsSpec w eBound T_m T_t T_e T_q))
    (hprep : Meets w p prepP (rocPrepTreeSpec w C_lean C'_lean))
    (hloop : Meets w p loopP (rocPostorderLoopSpec w C_lean C'_lean eBound C_tg T_bag)) :
    Meets w p f (rocPostorderCoreSpec w C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q) := by
  sep_enter inp with hmode01 hh2 hG hXnd hXlt hgW hxW hhpW
  let m := rowsOrCliqueM inp.h inp.X.length
  let d' := rowsOrCliqueD' inp.d inp.h
  let eMax := rocEMaxOf eBound m d'
  let t := rowsOrCliqueT inp.h
  let pVal := t * t * max m (eMax + 1)
  let parBud := rocComputeParamsBud eBound T_m T_t T_e T_q inp.h inp.X.length inp.d
  let prepBud := rocPrepTreeBud C_lean C'_lean m inp.X.length inp.G.n inp.G.m
  let prepBudS := rocPrepTreeBud C_lean C'_lean m inp.X.length inp.G.size inp.G.size
  let loopBud := rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (inp.h, inp.X.length, inp.d) inp.G.size
  let bud := rocPostCoreBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q
    (inp.h, inp.X.length, inp.d) inp.G.size
  have hGn_le : inp.G.n ≤ inp.G.size := by unfold Graph.size; wr_omega
  have hGm_le : inp.G.m ≤ inp.G.size := by unfold Graph.size; wr_omega
  have hprep_le : prepBud ≤ prepBudS := by
    dsimp only [prepBud, prepBudS, rocPrepTreeBud]
    have h1 : C_lean m * (inp.G.n + 1) ≤ C_lean m * (inp.G.size + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have h2 : C'_lean * (inp.G.m + inp.X.length * inp.X.length + 1) ≤
        C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have hbud_eq : bud = parBud + prepBudS + loopBud + inp.h + inp.d + d' + pVal + 600 := by
    dsimp only [bud, parBud, prepBudS, loopBud, pVal, t, eMax, d', m]
    unfold rocPostCoreBud rocParamP; rfl
  have hhpW' : inp.hpCore + bud + inp.r < 2 ^ w := hhpW
  obtain ⟨tailSp, htailSp⟩ : ∃ x : ℕ, bud - 12 - parBud - prepBud - loopBud = x := ⟨_, rfl⟩
  have hfree_sp0 : Assn.free inp.hpCore (bud + inp.r) =
      (inp.hpCore ↦ 0) * (inp.hpCore + 1 ↦ 0) * Assn.free (inp.hpCore + 2) 10 *
      Assn.free (inp.hpCore + 12) (parBud + (prepBud + (loopBud + (tailSp + inp.r)))) := by
    have hf1 : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    rw [show bud + inp.r = 1 + (1 + (10 + (parBud + (prepBud + (loopBud + (tailSp + inp.r)))))) by wr_omega,
      Assn.free_add' inp.hpCore 1 _, Assn.free_add' (inp.hpCore + 1) 1 _,
      Assn.free_add' (inp.hpCore + 1 + 1) 10 _, hf1, hf1,
      show inp.hpCore + 1 + 1 = inp.hpCore + 2 by wr_omega,
      show inp.hpCore + 2 + 10 = inp.hpCore + 12 by wr_omega,
      mul_assoc, mul_assoc]
  sep_apply hfree_sp0
  sep_step -- cfgPtr := hpCore + 2
  -- Call `paramsP`
  sep_step from ⟨inp.mode, inp.h, inp.X.length, inp.d, inp.hpCore + 2, inp.hpCore + 12,
    prepBud + (loopBud + (tailSp + inp.r))⟩ -- hp1 := paramsP(...)
  · have hhp1_lo : inp.hpCore + 12 ≤ hp1 := by with_reducible assumption
    have hhp1_hi : hp1 ≤ inp.hpCore + 12 + rocComputeParamsBud eBound T_m T_t T_e T_q inp.h inp.X.length inp.d := by
      with_reducible assumption
    change hp1 ≤ inp.hpCore + 12 + parBud at hhp1_hi
    obtain ⟨cfgRest, hcfg_m⟩ := rocCfgAssn_split_m eBound (inp.hpCore + 2) inp.mode inp.h inp.X.length inp.d
    sep_apply hcfg_m
    sep_step -- m := mem[cfgPtr + 5]
    sep_apply hcfg_m.symm
    -- Call `prepP`
    have hm1 : 1 ≤ m := one_le_rowsOrCliqueM inp.h inp.X.length
    sep_step from ⟨inp.G, inp.X, m, loopBud + (tailSp + inp.r)⟩ -- hp2 := prepP(...)
    · have hk_le : out.D.k ≤ C_lean m * (inp.G.n + 1) + C'_lean * (inp.G.m + inp.X.length * inp.X.length + 1) := by
        with_reducible assumption
      have hb_le : totalBagSize out.D ≤ C_lean m * (inp.G.n + 1) + C'_lean * (inp.G.m + inp.X.length * inp.X.length + 1) := by
        with_reducible assumption
      have hhp1_bo : hp1 + 16 ≤ out.boPtr := by with_reducible assumption
      have hoe_hp2 : out.oeVal + inp.G.m ≤ hp2 := by with_reducible assumption
      have hhp2_hi : hp2 ≤ hp1 + rocPrepTreeBud C_lean C'_lean m inp.X.length inp.G.n inp.G.m := by
        with_reducible assumption
      change hp2 ≤ hp1 + prepBud at hhp2_hi
      have hL_le : C_lean m * (inp.G.n + 1) + C'_lean * (inp.G.m + inp.X.length * inp.X.length + 1) ≤
          C_lean m * (inp.G.size + 1) + C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1) := by
        have h1 := Nat.mul_le_mul_left (C_lean m) (show inp.G.n + 1 ≤ inp.G.size + 1 by wr_omega)
        have h2 := Nat.mul_le_mul_left C'_lean (show inp.G.m + inp.X.length * inp.X.length + 1 ≤
          inp.G.size + inp.X.length * inp.X.length + 1 by wr_omega)
        wr_omega
      -- Call `loopP`
      sep_step from ⟨inp.mode, inp.h, inp.d, inp.G, inp.X, out, inp.hpCore + 2, hp1, hp2,
        inp.gPtr, inp.xPtr, hp2, tailSp + inp.r⟩ -- hp3 := loopP(...)
      · have hbase_hp3 : hp2 + inp.G.n + out.D.k + out.D.k + 3 ≤ st.curHp := by with_reducible assumption
        have hhp3_hi : st.curHp ≤ hp2 + rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (inp.h, inp.X.length, inp.d) inp.G.size := by
          with_reducible assumption
        change st.curHp ≤ hp2 + loopBud at hhp3_hi
        have hinv_fin : RocPostLoopInv eBound C_tg T_bag out inp.mode inp.h inp.d
            (hp2 + inp.G.n + out.D.k + out.D.k + 3)
            (hp2 + rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (inp.h, inp.X.length, inp.d) inp.G.size)
            out.D.k st := by with_reducible assumption
        sep_step -- mem[hpCore] := hp1
        sep_step -- mem[hpCore + 1] := hp2
        have hdrop : Assn.free st.curHp (tailSp + inp.r) ≤
            Assn.free st.curHp inp.r * Assn.gc := by
          rw [Nat.add_comm tailSp inp.r, Assn.free_add']
          exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
        sep_apply hdrop
        refine SE.ret (EvalsTo.reg _) rfl rfl ?_
        dsimp only [argRegs, Outcome.value, rocPostorderCoreSpec, Expr.size]
        rw [show [inp.mode, inp.h, inp.d, inp.gPtr, inp.xPtr, inp.X.length, inp.hpCore,
          cfgPtr, hp1, m_1, hp2, st.curHp].getD 11 0 = st.curHp from rfl]
        simp only [Assn.iSup_mul]
        refine Assn.le_iSup_of hp1 (Assn.le_iSup_of hp2 (Assn.le_iSup_of out (Assn.le_iSup_of st ?_)))
        have hpostP : True ∧
            inp.hpCore + 12 ≤ hp1 ∧ hp1 + 16 ≤ out.boPtr ∧ out.oeVal + inp.G.m ≤ hp2 ∧
            hp2 + inp.G.n + out.D.k + out.D.k + 3 ≤ st.curHp ∧
            st.curHp ≤ hp2 + rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (inp.h, inp.X.length, inp.d) inp.G.size ∧
            st.curHp ≤ inp.hpCore + rocPostCoreBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q
              (inp.h, inp.X.length, inp.d) inp.G.size ∧
            st.curHp = st.curHp ∧
            out.D.k ≤ C_lean (rowsOrCliqueM inp.h inp.X.length) * (inp.G.size + 1) +
              C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1) ∧
            totalBagSize out.D ≤ C_lean (rowsOrCliqueM inp.h inp.X.length) * (inp.G.size + 1) +
              C'_lean * (inp.G.size + inp.X.length * inp.X.length + 1) ∧
            RocPostLoopInv eBound C_tg T_bag out inp.mode inp.h inp.d
              (hp2 + inp.G.n + out.D.k + out.D.k + 3)
              (hp2 + rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (inp.h, inp.X.length, inp.d) inp.G.size)
              out.D.k st :=
          ⟨trivial, hhp1_lo, hhp1_bo, hoe_hp2, hbase_hp3, hhp3_hi, by wr_omega,
            rfl, le_trans hk_le hL_le, le_trans hb_le hL_le, hinv_fin⟩
        rw [pure_eq_one_pp hpostP, one_mul]
        refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) le_rfl).trans (le_of_eq ?_)
        simp only [List.prod_cons, List.prod_nil, mul_one]
        unfold rocPostCoreAssn
        exact rocPostCore_re _ _ _ _ _ _ _ _ _ _ _
      all_goals
        dsimp only [pVal, t, m, d', eMax] at hbud_eq
        wr_omega

/-! ## Section 4: Value-mode full pass (`rocPassVal`) -/

private lemma rocBagCore_factor10 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Assn) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a10 * a11 * a12 =
    a10 * (a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 * a11 * a12) := by ac_rfl

private lemma rocBagCoreAssn_factor_tbl {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) (u : ℕ) (r_u : RocBagRec) :
    ∃ r : Assn, rocBagCoreAssn G out u r_u = Assn.list r_u.tblPtr r_u.tbl * r := by
  unfold rocBagCoreAssn
  exact ⟨_, rocBagCore_factor10 _ _ _ _ _ _ _ _ _ _ _ _⟩

/-- Factor the root bag's encoded table `Assn.list (st.recs out.r.1).tblPtr (st.recs out.r.1).tbl`
out of `rocPostCoreAssn` when `st.flag = 0`. -/
private lemma rocPostCoreAssn_factor_rootTbl {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h mode d hpCore hp1 hp2 xPtr maxCur : ℕ}
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (_hinv : RocPostLoopInv eBound C_tg T_bag out mode h d
      (hp2 + G.n + out.D.k + out.D.k + 3) maxCur out.D.k st)
    (hfl0 : st.flag = 0) :
    ∃ rest : Assn,
      rocPostCoreAssn eBound hpCore hp1 hp2 xPtr mode d out st =
        Assn.list (st.recs out.r.1).tblPtr (st.recs out.r.1).tbl * rest := by
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  let postOrd := postorderList out.D.k out.dist
  have hpo_len : postOrd.length = out.D.k := postorderList_length hk_pos out.dist
  have htake : postOrd.take out.D.k = postOrd := List.take_of_length_le hpo_len.le
  have hlast : postOrd[out.D.k - 1]'(by wr_omega) = out.r.1 := by
    have h1 := rocPostorder_last_eq_root out
    have h2 : out.D.k - 1 < (postorderList out.D.k out.dist).length := by
      dsimp only [postOrd] at hpo_len; wr_omega
    rwa [List.getD_eq_getElem _ _ h2] at h1
  have hsplit_po : postOrd = postOrd.take (out.D.k - 1) ++ [out.r.1] := by
    conv_lhs => rw [← List.take_append_drop (out.D.k - 1) postOrd]
    congr 1
    rw [List.drop_eq_getElem_cons (by wr_omega), hlast,
      List.drop_eq_nil_of_le (by wr_omega)]
  unfold rocPostCoreAssn
  rw [rocPostLoopWork_eq_active out _ out.D.k st hfl0, htake]
  have hmap_sp : (postOrd.map fun u => rocBagCoreAssn G out u (st.recs u)).prod =
      ((postOrd.take (out.D.k - 1)).map fun u => rocBagCoreAssn G out u (st.recs u)).prod *
      rocBagCoreAssn G out out.r.1 (st.recs out.r.1) := by
    conv_lhs => rw [hsplit_po]
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  obtain ⟨rTbl, hrTbl⟩ := rocBagCoreAssn_factor_tbl out out.r.1 (st.recs out.r.1)
  rw [hmap_sp, hrTbl]
  refine ⟨(hpCore ↦ hp1) * (hpCore + 1 ↦ hp2) *
    rocCfgAssn eBound (hpCore + 2) mode h X.length d *
    Assn.block (hpCore + 12) (hp1 - (hpCore + 12)) *
    rocPrepTreeAssn hp1 hp2 xPtr out *
    rocPostStateArrays G.n hp2 out.D.k st *
    ((postOrd.take (out.D.k - 1)).map fun u => rocBagCoreAssn G out u (st.recs u)).prod *
    rTbl *
    rocPendingPool out.r.1 st.recs postOrd, by ac_rfl⟩

/-- Value-mode entry of the rows-or-clique step of Lemma 14.1 (`rowsOrCliqueValSpec`): runs
`rocPostorderCore` with `mode = 0`; on `flag = 1` emits `[1]`; on `flag = 0` filters the root bag's
detail-`d'` rows to `R.detail ≤ d` via `rocFilterValRows` and emits
`0 :: encodeConcreteRows filtered`. -/
wram_def rocPassVal (coreP filterP : ℕ) (h, d, gPtr, xPtr, a, hp) {
  endHp := coreP(0, h, d, gPtr, xPtr, a, hp + 2)
  hp1 := mem[hp + 2]
  hp2 := mem[hp + 3]
  k := mem[hp1]
  n := mem[hp1 + 12]
  stPtr := hp2 + n + k + k
  flag := mem[stPtr]
  if flag == 0 {
    tblPtr := mem[stPtr + 1]
    outPtr := endHp + 5
    mem[outPtr] := 0
    fLen := filterP(d, tblPtr, outPtr + 1, endHp)
    mem[hp] := outPtr
    mem[hp + 1] := 1 + fLen
    retV := outPtr + 1 + fLen
    return retV
  } else {
    mem[endHp] := 1
    mem[hp] := endHp
    mem[hp + 1] := 1
    retV := endHp + 1
    return retV
  }
}

private lemma rocPassVal_re1 (C P0 P1 G X BLK OUT FR : Assn) :
    C * (P0 * (P1 * (G * (X * (BLK * (OUT * FR)))))) =
    G * X * P0 * P1 * BLK * OUT * FR * C := by ac_rfl

theorem rocPassVal_meets {w : ℕ} {p : Program} {f coreP filterP : ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ} {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {T_m : ℕ × ℕ → ℕ} {T_t : ℕ → ℕ} {T_e T_q : ℕ × ℕ → ℕ}
    (hp : p.procs[f]? = some (rocPassVal coreP filterP))
    (hcore : Meets w p coreP
      (rocPostorderCoreSpec w C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q))
    (hfilt : Meets w p filterP (rocFilterValRowsSpec w)) :
    Meets w p f (rowsOrCliqueValSpec w
      (rocPassValBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q)) := by
  sep_enter ⟨G, X, d, h, r⟩ with hh2 hG hXnd hXlt hgW hxW hhpW
  wr_set coreBud := rocPostCoreBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q
    (h, X.length, d) G.size
  wr_set loopBud := rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (h, X.length, d) G.size
  wr_set bud := rocPassValBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q
    (h, X.length, d) G.size
  have hbud_eq : bud = coreBud + 250 * loopBud + 600 := rfl
  have hfree0 : Assn.free hp_1 (bud + r) =
      (hp_1 ↦ 0) * (hp_1 + 1 ↦ 0) *
      Assn.free (hp_1 + 2) (coreBud + (250 * loopBud + 598 + r)) := by
    have hf1 : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    rw [show bud + r = 1 + (1 + (coreBud + (250 * loopBud + 598 + r))) by wr_omega,
      Assn.free_add' hp_1 1 _, Assn.free_add' (hp_1 + 1) 1 _, hf1, hf1,
      show hp_1 + 1 + 1 = hp_1 + 2 by wr_omega]
    ac_rfl
  sep_apply hfree0
  sep_step from ⟨0, h, d, G, X, g, xPtr, hp_1 + 2, 250 * loopBud + 598 + r⟩ -- endHp := coreP(...)
  · have hhp1_lo : hp_1 + 2 + 12 ≤ hp1 := by with_reducible assumption
    have hhp1_bo : hp1 + 16 ≤ out.boPtr := by with_reducible assumption
    have hoe_hp2 : out.oeVal + G.m ≤ hp2 := by with_reducible assumption
    have hbase_end : hp2 + G.n + out.D.k + out.D.k + 3 ≤ st.curHp := by with_reducible assumption
    have hend_loop : st.curHp ≤ hp2 + rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (h, X.length, d) G.size := by
      with_reducible assumption
    have hend_core : st.curHp ≤ hp_1 + 2 + rocPostCoreBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q (h, X.length, d) G.size := by
      with_reducible assumption
    have hinv : RocPostLoopInv eBound C_tg T_bag out 0 h d
        (hp2 + G.n + out.D.k + out.D.k + 3)
        (hp2 + rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (h, X.length, d) G.size) out.D.k st := by
      with_reducible assumption
    change st.curHp ≤ hp2 + loopBud at hend_loop
    change st.curHp ≤ hp_1 + 2 + coreBud at hend_core
    change RocPostLoopInv eBound C_tg T_bag out 0 h d
      (hp2 + G.n + out.D.k + out.D.k + 3) (hp2 + loopBud) out.D.k st at hinv
    let endHp := st.curHp
    have hcore_un : rocPostCoreAssn eBound (hp_1 + 2) hp1 hp2 xPtr 0 d out st =
        (hp_1 + 2 ↦ hp1) * (hp_1 + 3 ↦ hp2) *
        Assn.list hp1 [out.D.k, out.r.1, totalBagSize out.D, out.boPtr, out.bvPtr] *
        Assn.list (hp1 + 12) [G.n, G.m, xPtr, X.length] *
        Assn.list (hp2 + G.n + out.D.k + out.D.k) [st.flag, st.lastTblPtr, st.lastTblLen] *
        ppOpaque (rocCfgAssn eBound (hp_1 + 2 + 2) 0 h X.length d *
          Assn.block (hp_1 + 2 + 12) (hp1 - (hp_1 + 2 + 12)) *
          Assn.list (hp1 + 5) (rocPrepHdr1 out) *
          Assn.adj out.boPtr out.bvPtr out.D.k (bagFun out.D) *
          Assn.adj out.oeOff out.oeVal out.D.k (ownedEdgeIdsFun G out.dist out.high) *
          Assn.adj out.sepOff out.sepVal out.D.k (sepFun X out.r.1 out.high (bagFun out.D)) *
          Assn.adj out.chOff out.chVal out.D.k (childrenFun out.par out.r.1 out.D.k) *
          Assn.list out.postPtr (postorderList out.D.k out.dist) *
          rocPrepTreeBlocks hp1 hp2 out *
          Assn.list hp2 (List.replicate G.n 0) *
          Assn.list (hp2 + G.n) st.allHPtrs *
          Assn.list (hp2 + G.n + out.D.k) st.descPtrs *
          rocPostLoopWork out (hp2 + G.n + out.D.k + out.D.k + 3) out.D.k st) := by
      unfold rocPostCoreAssn rocPrepTreeAssn rocPrepHdr0 rocPrepHdr2 rocPostStateArrays
      rw [← ppOpaque_eq, show hp_1 + 2 + 1 = hp_1 + 3 by wr_omega]; ac_rfl
    have hhp1_le_hp2 : hp1 ≤ hp2 := by
      rcases out.hlayout with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; wr_omega
    sep_apply hcore_un
    sep_step -- hp1 := mem[hp + 2]
    sep_step -- hp2 := mem[hp + 3]
    sep_step -- k := mem[hp1]
    sep_step -- n := mem[hp1 + 12]
    simp only [List.getElem_cons_zero] at hk hn
    subst hk hn
    sep_step -- stPtr := hp2 + n + k + k
    sep_step -- flag := mem[stPtr]
    simp only [List.getElem_cons_zero] at hflag
    subst hflag
    sep_step with hfl0 -- if flag == 0
    · -- Rows branch (`flag = 0`)
      sep_step -- tblPtr := mem[stPtr + 1]
      have htblPtr_eq : tblPtr = st.lastTblPtr := by
        have hsub : stPtr + 1 - (hp2 + G.n + out.D.k + out.D.k) = 1 := by wr_omega
        rw [htblPtr]; simp [hsub]
      subst htblPtr_eq
      sep_apply hcore_un.symm
      obtain ⟨rows, hltPtr, hltLen, htbl_eq, hrows_lab, hrows_G⟩ :=
        rocRootValRows_of_postInv hG hXnd out hinv hfl0
      obtain ⟨coreRest, hfac⟩ := rocPostCoreAssn_factor_rootTbl out hinv hfl0
      have hfac_op : rocPostCoreAssn eBound (hp_1 + 2) hp1 hp2 xPtr 0 d out st =
          Assn.list st.lastTblPtr (encodeConcreteRows rows) * ppOpaque coreRest := by
        rw [hfac, hltPtr, htbl_eq, ← ppOpaque_eq]
      have htbl_le_loop : (encodeConcreteRows rows).length ≤ loopBud := by
        have hrecs := (hinv.2.2.2.2.2.2.1 hfl0).1
        have hlast_r := rocPostorder_last_eq_root out
        have hr := hrecs (out.D.k - 1) (by wr_omega)
        rw [hlast_r] at hr
        have hval := hr.2.2.2.2.1
        have hbase_le_bag : hp2 + G.n + out.D.k + out.D.k + 3 ≤ (st.recs out.r.1).bagStart := by
          have h0 : ∀ j < out.D.k,
              hp2 + G.n + out.D.k + out.D.k + 3 ≤
                (st.recs ((postorderList out.D.k out.dist).getD j 0)).bagStart := by
            intro j hj; induction j with
            | zero => have := (hrecs 0 hj).1; simp only [↓reduceIte] at this; wr_omega
            | succ m ihm =>
              have hm_r := hrecs m (by wr_omega)
              have hs_r := hrecs (m + 1) hj
              have h2 := hs_r.1
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h2
              rw [h2]; exact le_trans (ihm (by wr_omega)) hm_r.2.1
          have := h0 (out.D.k - 1) (by wr_omega); rwa [hlast_r] at this
        have hhp1_ge_bs : (st.recs out.r.1).bagStart ≤ (st.recs out.r.1).hp1 := by
          have := hval.1; wr_omega
        have htbl_lo : (st.recs out.r.1).hp1 + 3 ≤ (st.recs out.r.1).tblPtr := hval.2.1
        have htbl_hi : (st.recs out.r.1).tblPtr + (st.recs out.r.1).tbl.length ≤ (st.recs out.r.1).hp2 := hval.2.2.1
        have hhp2_end : (st.recs out.r.1).hpEnd = (st.recs out.r.1).hp2 := hval.2.2.2.2.2.2.2.2.2.2.2 rfl
        have hcur_eq := ((hinv.2.2.2.2.2.2.1 hfl0).2.2 (Fin.pos out.r)).1
        rw [hlast_r] at hcur_eq
        rw [← htbl_eq]; dsimp only [endHp] at *; wr_omega
      have htbl_hi_end : st.lastTblPtr + (encodeConcreteRows rows).length ≤ endHp := by
        have hrecs := (hinv.2.2.2.2.2.2.1 hfl0).1
        have hlast_r := rocPostorder_last_eq_root out
        have hr := hrecs (out.D.k - 1) (by wr_omega)
        rw [hlast_r] at hr
        have hval := hr.2.2.2.2.1
        have htbl_hi := hval.2.2.1
        have hhp2_end := hval.2.2.2.2.2.2.2.2.2.2.2 rfl
        have hcur_eq := ((hinv.2.2.2.2.2.2.1 hfl0).2.2 (Fin.pos out.r)).1
        rw [hlast_r] at hcur_eq
        rw [hltPtr, ← htbl_eq]; dsimp only [endHp]; wr_omega
      wr_set encLen := (encodeConcreteRows rows).length
      have hfree_f : Assn.free endHp (250 * loopBud + 598 + r) =
          Assn.free endHp 5 * (endHp + 5 ↦ 0) *
          Assn.free (endHp + 6) encLen *
          Assn.free (endHp + 6 + encLen) (250 * loopBud + 598 - 6 - encLen + r) := by
        have hf1 : Assn.free (endHp + 5) 1 = (endHp + 5 ↦ 0) := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
        rw [show 250 * loopBud + 598 + r = 5 + (1 + (encLen + (250 * loopBud + 598 - 6 - encLen + r))) by wr_omega,
          Assn.free_add' endHp 5 _, Assn.free_add' (endHp + 5) 1 _, hf1,
          Assn.free_add' (endHp + 5 + 1) encLen _, show endHp + 5 + 1 = endHp + 6 by wr_omega]
        ac_rfl
      sep_apply hfac_op
      sep_apply hfree_f
      sep_step -- outPtr := endHp + 5
      sep_step -- mem[outPtr] := 0
      sep_step from ⟨rows, d, st.lastTblPtr, endHp + 6, encLen, endHp⟩ -- fLen := filterP(...)
      · wr_set kept := rows.filter fun R => decide (R.detail ≤ d)
        wr_set keptEnc := encodeConcreteRows kept
        have hfLen_le : keptEnc.length ≤ encLen := ‹_›
        sep_apply hfac_op.symm
        have hcore_blk : rocPostCoreAssn eBound (hp_1 + 2) hp1 hp2 xPtr 0 d out st ≤
            Assn.block (hp_1 + 2) (endHp - (hp_1 + 2)) :=
          rocPostCoreAssn_to_block hG out hhp1_lo hhp1_bo hoe_hp2 hinv
        have hpre_blk : rocPostCoreAssn eBound (hp_1 + 2) hp1 hp2 xPtr 0 d out st *
            Assn.block endHp 5 ≤ Assn.block (hp_1 + 2) ((endHp + 5) - (hp_1 + 2)) := by
          calc _ ≤ Assn.block (hp_1 + 2) (endHp - (hp_1 + 2)) *
                Assn.block endHp ((endHp + 5) - endHp) := by
                rw [show (endHp + 5) - endHp = 5 by wr_omega]
                exact Assn.mul_le_mul_of_le hcore_blk le_rfl
            _ = Assn.block (hp_1 + 2) ((endHp + 5) - (hp_1 + 2)) :=
                block_merge_pp (by wr_omega) (by wr_omega)
        have hout_cons : (endHp + 5 ↦ 0) * Assn.list (endHp + 6) keptEnc =
            Assn.list (endHp + 5) (0 :: keptEnc) := by
          rw [Assn.list_cons]
        have hfree_tail :
            Assn.free (endHp + 6 + keptEnc.length) (encLen - keptEnc.length) *
            Assn.free (endHp + 6 + encLen) (250 * loopBud + 598 - 6 - encLen + r) ≤
            Assn.free (endHp + 6 + keptEnc.length) r * Assn.gc := by
          rw [show endHp + 6 + encLen = (endHp + 6 + keptEnc.length) + (encLen - keptEnc.length) by wr_omega,
            ← Assn.free_add',
            show (encLen - keptEnc.length) + (250 * loopBud + 598 - 6 - encLen + r) =
              r + ((encLen - keptEnc.length) + (250 * loopBud + 598 - 6 - encLen)) by wr_omega,
            Assn.free_add']
          exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
        sep_apply hpre_blk
        sep_apply hout_cons
        sep_apply hfree_tail
        sep_step -- mem[hp] := outPtr
        sep_step -- mem[hp + 1] := 1 + fLen
        sep_step -- retV := outPtr + 1 + fLen
        have hret_eq : retV = endHp + 6 + keptEnc.length := by wr_omega
        subst hret_eq
        have houtPtr_eq : outPtr = endHp + 5 := by wr_omega
        subst houtPtr_eq
        have hfLen_eq : fLen = keptEnc.length := by wr_omega
        subst hfLen_eq
        refine SE.ret (EvalsTo.reg _) rfl rfl ?_
        dsimp only [argRegs, Outcome.value, rowsOrCliqueValSpec, Expr.size]
        rw [show [h, d, g, xPtr, X.length, hp_1, st.curHp, hp1, hp2, out.D.k, G.n,
          stPtr, st.flag, st.lastTblPtr, endHp + 5, keptEnc.length, endHp + 6 + keptEnc.length].getD 16 0 =
          endHp + 6 + keptEnc.length from rfl]
        simp only [Assn.iSup_mul]
        refine Assn.le_iSup_of g (Assn.le_iSup_of xPtr (Assn.le_iSup_of hp_1
          (Assn.le_iSup_of (endHp + 5) (Assn.le_iSup_of (0 :: keptEnc) ?_))))
        have hans : IsRowsOrCliqueValAnswer G X d h (0 :: keptEnc) :=
          Or.inl ⟨kept, hXnd, rfl, hrows_G.filter_detail_le (le_max_left d h)⟩
        have hlen0 : (0 :: keptEnc).length = 1 + keptEnc.length := by simp; wr_omega
        rw [pure_eq_one_pp (⟨rfl, by wr_omega, by rw [hlen0]; wr_omega, by wr_omega, hans⟩ :
            [h, d, g, xPtr, X.length, hp_1] = [h, d, g, xPtr, X.length, hp_1] ∧
            hp_1 + 2 ≤ endHp + 5 ∧ endHp + 5 + (0 :: keptEnc).length ≤ endHp + 6 + keptEnc.length ∧
            endHp + 6 + keptEnc.length ≤ hp_1 + bud ∧ IsRowsOrCliqueValAnswer G X d h (0 :: keptEnc)), one_mul]
        rw [hlen0, show endHp + 6 + keptEnc.length - (endHp + 5 + (1 + keptEnc.length)) = 0 by wr_omega,
          Assn.block_zero]
        refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
          unfold rocFilterValRowsCost; wr_omega)) le_rfl).trans (le_of_eq ?_)
        simp only [List.prod_cons, List.prod_nil, mul_one]
        exact rocPassVal_re1 _ _ _ _ _ _ _ _
    · -- Clique branch (`flag = 1`)
      have hfl1 : st.flag = 1 := by
        rcases hinv.2.1 with h0 | h1
        · exact absurd h0 hfl0
        · exact h1
      have hKh : (completeGraph h).HasMinor G := hinv.2.2.2.2.2.2.2 hfl1
      sep_apply hcore_un.symm
      have hcore_blk : rocPostCoreAssn eBound (hp_1 + 2) hp1 hp2 xPtr 0 d out st ≤
          Assn.block (hp_1 + 2) (endHp - (hp_1 + 2)) :=
        rocPostCoreAssn_to_block hG out hhp1_lo hhp1_bo hoe_hp2 hinv
      have hfree_1 : Assn.free endHp (250 * loopBud + 598 + r) =
          (endHp ↦ 0) * Assn.free (endHp + 1) (250 * loopBud + 597 + r) := by
        have hf1 : Assn.free endHp 1 = (endHp ↦ 0) := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
        rw [show 250 * loopBud + 598 + r = 1 + (250 * loopBud + 597 + r) by wr_omega,
          Assn.free_add' endHp 1 _, hf1]
      have hfree_drop : Assn.free (endHp + 1) (250 * loopBud + 597 + r) ≤
          Assn.free (endHp + 1) r * Assn.gc := by
        rw [Nat.add_comm (250 * loopBud + 597) r, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
      sep_apply hcore_blk
      sep_apply hfree_1
      sep_step -- mem[endHp] := 1
      sep_step -- mem[hp] := endHp
      sep_step -- mem[hp + 1] := 1
      sep_step -- retV := endHp + 1
      have hret_eq : retV = endHp + 1 := by wr_omega
      subst hret_eq
      sep_apply hfree_drop
      have hlist1 : (endHp ↦ 1) = Assn.list endHp [1] := by
        simp only [Assn.list_cons, Assn.list_nil, mul_one]
      sep_apply hlist1
      refine SE.ret (EvalsTo.reg _) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rowsOrCliqueValSpec, Expr.size]
      rw [show [h, d, g, xPtr, X.length, hp_1, st.curHp, hp1, hp2, out.D.k, G.n,
        stPtr, st.flag, 0, 0, 0, endHp + 1].getD 16 0 = endHp + 1 from rfl]
      simp only [Assn.iSup_mul]
      refine Assn.le_iSup_of g (Assn.le_iSup_of xPtr (Assn.le_iSup_of hp_1
        (Assn.le_iSup_of endHp (Assn.le_iSup_of [1] ?_))))
      have hans : IsRowsOrCliqueValAnswer G X d h [1] := Or.inr ⟨rfl, hKh⟩
      rw [pure_eq_one_pp (⟨rfl, by wr_omega, by simp, by wr_omega, hans⟩ :
          [h, d, g, xPtr, X.length, hp_1] = [h, d, g, xPtr, X.length, hp_1] ∧
          hp_1 + 2 ≤ endHp ∧ endHp + ([1] : List ℕ).length ≤ endHp + 1 ∧
          endHp + 1 ≤ hp_1 + bud ∧ IsRowsOrCliqueValAnswer G X d h [1]), one_mul]
      simp only [List.length_singleton, Nat.sub_self, Assn.block_zero]
      refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) le_rfl).trans (le_of_eq ?_)
      simp only [List.prod_cons, List.prod_nil, mul_one]
      dsimp only [endHp]
      exact rocPassVal_re1 _ _ _ _ _ _ _ _

/-! ## Section 5: Model-mode bag-descriptor unpacking & linear table-length bound -/

/-- For every `u < out.D.k`, extract the witness-carrying folio table `entries_u` and its
`IsFolioTable` proof from a model-mode (`mode = 1`) postorder invariant with `st.flag = 0`. -/
theorem rocModelRec_of_postInv {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) {u : ℕ} (hu : u < out.D.k) :
    let d' := rowsOrCliqueD' d h
    let B := bagFun out.D u
    let OE := ownedEdgeIdsFun G out.dist out.high u
    let sf := sepFun X out.r.1 out.high (bagFun out.D)
    let S := sf u
    let C := childrenFun out.par out.r.1 out.D.k u
    let chSeps := C.map sf
    let J := rocAssembledGraph G B OE chSeps (st.recs u).chGraphs
    st.descPtrs.getD u 0 = (st.recs u).bagStart + S.length ∧
    (u ≠ out.r.1 → st.allHPtrs.getD u 0 = (st.recs u).hPtr) ∧
    RocBagRecValid eBound out 1 h d' u (st.recs u) ∧
    (∀ i < C.length,
      (st.recs u).chGraphs.getD i ⟨0, []⟩ = (st.recs (C.getD i 0)).H ∧
      (st.recs u).chGPtrs.getD i 0 = (st.recs (C.getD i 0)).hPtr) ∧
    ∃ (entries : List (ConcreteRow × RowWitness)) (hnd : (S.map fun v => B.idxOf v).Nodup),
      (st.recs u).tbl = encodeFolioTable entries ∧
      IsFolioTable J (S.map fun v => B.idxOf v) hnd d' entries := by
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  wr_set postOrd := postorderList out.D.k out.dist
  have hpo_len : postOrd.length = out.D.k := postorderList_length hk_pos out.dist
  have hpo_perm : postOrd.Perm (List.range out.D.k) := postorderList_perm hk_pos out.dist
  have hu_mem : u ∈ postOrd := hpo_perm.mem_iff.mpr (List.mem_range.mpr hu)
  obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem hu_mem
  have hj_lt : j < out.D.k := by wr_omega
  have hget : postOrd.getD j 0 = u := by rwa [List.getD_eq_getElem _ _ hj_len]
  have hrec := (hinv.2.2.2.2.2.2.1 hfl0).1 j hj_lt
  rw [hget] at hrec
  obtain ⟨_, _, hdp, hall, hval, hch⟩ := hrec
  refine ⟨hdp, hall, hval, hch, ?_⟩
  exact hval.2.2.2.2.2.2.2.2.2.1

/-- Noncomputably construct the `BagAssemblyView G d' eMax` for bag `u < out.D.k` after
`rocPostorderLoop` completes in model mode (`mode = 1`) with `st.flag = 0`. -/
noncomputable def rocModelBagView {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) (u : ℕ) (hu : u < out.D.k) :
    BagAssemblyView G (rowsOrCliqueD' d h) (rocEMaxOf eBound (rowsOrCliqueM h X.length) (rowsOrCliqueD' d h)) :=
  let m := rowsOrCliqueM h X.length
  let d' := rowsOrCliqueD' d h
  let eMax := rocEMaxOf eBound m d'
  let B := bagFun out.D u
  let OE := ownedEdgeIdsFun G out.dist out.high u
  let sf := sepFun X out.r.1 out.high (bagFun out.D)
  let S := sf u
  let C := childrenFun out.par out.r.1 out.D.k u
  let chSeps := C.map sf
  let hrec := rocModelRec_of_postInv out hinv hfl0 hu
  let hval := hrec.2.2.1
  let hex := hrec.2.2.2.2
  let entries := hex.choose
  let hSren_nd := hex.choose_spec.choose
  let htbl := hex.choose_spec.choose_spec.2
  have hB_lt : ∀ v ∈ B, v < G.n := fun v hv =>
    out.hD_G.2.2.2.2.1 ⟨u, hu⟩ v ((mem_bag_iff_mem_bagFun out.D u v).mpr hv)
  have hOE : ∀ eid ∈ OE, eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B := by
    intro eid heid
    obtain ⟨hlt, hown⟩ := mem_ownedEdgeIdsFun_iff.mp heid
    have hm := rocEdgeOwner_mem_bag hG out.hD_G out.r out.hdist out.hhigh hlt
    dsimp only at hm; rw [hown] at hm
    exact ⟨hlt, (mem_bag_iff_mem_bagFun out.D u _).mp hm.2.1,
      (mem_bag_iff_mem_bagFun out.D u _).mp hm.2.2⟩
  have hS_nd : S.Nodup := sepFun_nodup hXnd out.hBnd hu
  have hS_sub : ∀ v ∈ S, v ∈ B := by
    intro v hv
    dsimp only [S, sf, sepFun] at hv
    split_ifs at hv with hur
    · dsimp only [B]; rw [hur]
      exact (mem_bag_iff_mem_bagFun out.D out.r.1 v).mp (out.hrX (List.mem_toFinset.mpr hv))
    · exact (List.mem_filter.mp hv).1
  have hchSeps : ∀ sc ∈ chSeps, sc.Nodup ∧ ∀ v ∈ sc, v ∈ B := by
    intro sc hsc
    obtain ⟨c, hcC, rfl⟩ := List.mem_map.mp hsc
    obtain ⟨hc_lt, _, _⟩ := mem_childrenFun_iff.mp hcC
    refine ⟨sepFun_nodup hXnd out.hBnd hc_lt, fun v hv => ?_⟩
    have h1 := ((rocSubV_child_inter (X := X) out.hLean.1 out.r out.hpar out.hhigh_lean ⟨u, hu⟩).1 c hcC hc_lt).2
    have hv_in : v ∈ rocSubV out.hLean.1.2.2.1 out.r ⟨c, hc_lt⟩ ∩ out.D.bag u :=
      h1.symm ▸ List.mem_toFinset.mpr hv
    exact (mem_bag_iff_mem_bagFun out.D u v).mp (Finset.mem_inter.mp hv_in).2
  have hchLen : (st.recs u).chGraphs.length = chSeps.length := by
    simp only [chSeps, List.length_map]; exact hval.2.2.2.2.1
  have hchGraphs : ∀ i (hi : i < (st.recs u).chGraphs.length),
      ((st.recs u).chGraphs[i]'hi).IsSimple ∧
      (chSeps.getD i []).length ≤ ((st.recs u).chGraphs[i]'hi).n ∧
      ((st.recs u).chGraphs[i]'hi).n ≤ eMax := by
    intro i hi
    have hiC : i < C.length := by have := hval.2.2.2.2.1; dsimp only [C]; wr_omega
    have h1 := hval.2.2.2.2.2.2.1 i hiC
    rwa [List.getD_eq_getElem _ _ hi] at h1
  rocAssembledGraph_bagAssemblyView (out.hBnd u hu) hB_lt hOE hS_nd hS_sub hchSeps
    hchLen hchGraphs hSren_nd htbl

theorem rocModelBagView_tbl_encode {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) {u : ℕ} (hu : u < out.D.k) :
    encodeFolioTable (rocModelBagView hG hXnd out hinv hfl0 u hu).tbl = (st.recs u).tbl :=
  ((rocModelRec_of_postInv out hinv hfl0 hu).2.2.2.2.choose_spec.choose_spec.1).symm

/-- Pointer tuple + `bagDescAssn` for bag `u < out.D.k` after `rocPostorderLoop` finishes in model
mode with `st.flag = 0`. -/
noncomputable def rocModelBagDescAssn {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) (u : ℕ) (hu : u < out.D.k) : Assn :=
  let sf := sepFun X out.r.1 out.high (bagFun out.D)
  let S := sf u
  let C := childrenFun out.par out.r.1 out.D.k u
  let totSc := start (fun i => sf (C.getD i 0)) C.length
  let r_u := st.recs u
  let descPtr := r_u.bagStart + S.length
  let scOff := descPtr + 13
  let scVal := scOff + (C.length + 1)
  let basePtr := scVal + totSc
  let chGPtrArr := basePtr + C.length
  let st2 := chGPtrArr + C.length
  let sRenPtr := st2 + 2
  let jPtr := sRenPtr + S.length
  bagDescAssn descPtr (rocModelBagView hG hXnd out hinv hfl0 u hu)
    (out.bvPtr + start (bagFun out.D) u)
    (out.oeVal + start (ownedEdgeIdsFun G out.dist out.high) u)
    r_u.bagStart scOff scVal basePtr chGPtrArr jPtr r_u.tblPtr r_u.chGPtrs

/-- Partition `rocPendingPool out.r.1 st.recs postOrd` by unique parent `par c = u` across all
`u ∈ List.range out.D.k`. -/
private lemma rocPendingPool_eq_prod_children {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) (recs : ℕ → RocBagRec) :
    rocPendingPool out.r.1 recs (postorderList out.D.k out.dist) =
      ((List.range out.D.k).map fun u =>
        ((childrenFun out.par out.r.1 out.D.k u).map fun c =>
          Assn.list (recs c).hPtr (recs c).H.encode).prod).prod := by
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  let f : ℕ → Assn := fun c => Assn.list (recs c).hPtr (recs c).H.encode
  have hpo_perm : (postorderList out.D.k out.dist).Perm (List.range out.D.k) :=
    postorderList_perm hk_pos out.dist
  wr_set nonRoot := (List.range out.D.k).filter fun v => decide (v ≠ out.r.1)
  have hnr_nd : nonRoot.Nodup := List.nodup_range.filter _
  wr_set flatCh := (List.range out.D.k).flatMap fun u => childrenFun out.par out.r.1 out.D.k u
  have hflat_nd : flatCh.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => childrenFun_nodup out.par out.r.1 out.D.k u, ?_⟩
    exact List.nodup_range.imp_of_mem fun {u₁ u₂} _ _ hne c hc₁ hc₂ => by
      have h1 := (mem_childrenFun_iff.mp hc₁).2.2
      have h2 := (mem_childrenFun_iff.mp hc₂).2.2
      exact hne (h1.symm.trans h2)
  have hperm_flat : nonRoot.Perm flatCh := by
    rw [List.perm_ext_iff_of_nodup hnr_nd hflat_nd]
    intro c
    simp only [nonRoot, flatCh, List.mem_filter, List.mem_range, decide_eq_true_eq,
      List.mem_flatMap]
    constructor
    · rintro ⟨hc_lt, hc_ne⟩
      have hp_lt : out.par.getD c 0 < out.D.k :=
        (out.hpar.2 ⟨c, hc_lt⟩ (fun h => hc_ne (congrArg Fin.val h))).1
      exact ⟨out.par.getD c 0, hp_lt, mem_childrenFun_iff.mpr ⟨hc_lt, hc_ne, rfl⟩⟩
    · rintro ⟨u, _, hc_mem⟩
      obtain ⟨hc_lt, hc_ne, _⟩ := mem_childrenFun_iff.mp hc_mem
      exact ⟨hc_lt, hc_ne⟩
  have hprod_flat : ∀ (L : List ℕ) (g : ℕ → List ℕ),
      ((L.flatMap g).map f).prod = (L.map fun u => ((g u).map f).prod).prod := by
    intro L g
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
        List.prod_cons, ih]
  unfold rocPendingPool
  change (((postorderList out.D.k out.dist).filter fun v => decide (v ≠ out.r.1)).map f).prod = _
  rw [((hpo_perm.filter _).trans hperm_flat).map f |>.prod_eq, hprod_flat]

/-- Exact reversible heap factorization of `rocPostCoreAssn` in model mode (`mode = 1`, `flag = 0`):
exposes `rocCfgAssn`, the read-only tree headers and children CSR, `descPtrs`, `statePtr`, and
`∏_{u : Fin k} rocModelBagDescAssn u`, with all remaining cells grouped in an existential remainder
`rest`. Because this is an exact equality `=`, callers can rewrite forward before root tracing and
backward via `.symm` before collapsing with `rocPostCoreAssn_to_block`. -/
theorem rocPostCoreAssn_model_eq {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d hpCore hp1 hp2 xPtr maxCur : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d
      (hp2 + G.n + out.D.k + out.D.k + 3) maxCur out.D.k st)
    (hfl0 : st.flag = 0) :
    ∃ rest : Assn,
      rocPostCoreAssn eBound hpCore hp1 hp2 xPtr 1 d out st =
        (hpCore ↦ hp1) * (hpCore + 1 ↦ hp2) *
        rocCfgAssn eBound (hpCore + 2) 1 h X.length d *
        Assn.list hp1 (rocPrepHdr0 out) *
        Assn.list (hp1 + 5) (rocPrepHdr1 out) *
        Assn.list (hp1 + 12) (rocPrepHdr2 G xPtr X) *
        Assn.adj out.chOff out.chVal out.D.k (childrenFun out.par out.r.1 out.D.k) *
        Assn.list (hp2 + G.n + out.D.k) st.descPtrs *
        Assn.list (hp2 + G.n + out.D.k + out.D.k) [0, st.lastTblPtr, st.lastTblLen] *
        ((List.finRange out.D.k).map fun u : Fin out.D.k =>
          rocModelBagDescAssn hG hXnd out hinv hfl0 u.1 u.2).prod *
        rest := by
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  let k := out.D.k
  let bf := bagFun out.D
  let oef := ownedEdgeIdsFun G out.dist out.high
  let sf := sepFun X out.r.1 out.high bf
  let postOrd := postorderList k out.dist
  have hpo_len : postOrd.length = k := postorderList_length hk_pos out.dist
  have hpo_perm : postOrd.Perm (List.range k) := postorderList_perm hk_pos out.dist
  -- Per-bag remainder of `rocBagCoreAssn` outside `bagDescAssn`
  let bagRem (u : ℕ) : Assn :=
    let B := bf u
    let S := sf u
    let C := childrenFun out.par out.r.1 k u
    let totSc := start (fun i => sf (C.getD i 0)) C.length
    let r_u := st.recs u
    let descPtr := r_u.bagStart + S.length
    let scOff := descPtr + 13
    let scVal := scOff + (C.length + 1)
    let basePtr := scVal + totSc
    let chGPtrArr := basePtr + C.length
    let st2 := chGPtrArr + C.length
    let sRenPtr := st2 + 2
    Assn.block st2 2 *
    Assn.list sRenPtr (S.map fun v => B.idxOf v) *
    Assn.block r_u.hp1 (r_u.tblPtr - r_u.hp1) *
    Assn.block (r_u.tblPtr + r_u.tbl.length) (r_u.hp2 - (r_u.tblPtr + r_u.tbl.length)) *
    (if u = out.r.1 then (1 : Assn)
     else Assn.block r_u.hp2 (r_u.hPtr - r_u.hp2) *
          Assn.block (r_u.hPtr + r_u.H.encode.length) (r_u.hpEnd - (r_u.hPtr + r_u.H.encode.length)))
  -- For every `u < k`, `rocBagCoreAssn u * B_u * OE_u * ∏_{c ∈ C_u} H_c = rocModelBagDescAssn u * bagRem u`
  have hper_bag : ∀ (u : Fin k),
      rocBagCoreAssn G out u.1 (st.recs u.1) *
      Assn.list (out.bvPtr + start bf u.1) (bf u.1) *
      Assn.list (out.oeVal + start oef u.1) (oef u.1) *
      ((childrenFun out.par out.r.1 k u.1).map fun c =>
        Assn.list (st.recs c).hPtr (st.recs c).H.encode).prod =
      rocModelBagDescAssn hG hXnd out hinv hfl0 u.1 u.2 * bagRem u.1 := by
    intro u
    have hrec := rocModelRec_of_postInv out hinv hfl0 u.2
    have hval := hrec.2.2.1
    have hch := hrec.2.2.2.1
    have htbl_eq := rocModelBagView_tbl_encode hG hXnd out hinv hfl0 u.2
    have hchLen : (st.recs u.1).chGraphs.length = (childrenFun out.par out.r.1 k u.1).length :=
      hval.2.2.2.2.1
    have hchProd :
        ((List.range (st.recs u.1).chGraphs.length).map fun i =>
          Assn.list ((st.recs u.1).chGPtrs.getD i 0)
            (((st.recs u.1).chGraphs.getD i ⟨0, []⟩).encode)).prod =
        ((childrenFun out.par out.r.1 k u.1).map fun c =>
          Assn.list (st.recs c).hPtr (st.recs c).H.encode).prod := by
      rw [hchLen]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hiC : i < (childrenFun out.par out.r.1 k u.1).length := by simpa using hi
        simp only [List.getElem_map, List.getElem_range]
        obtain ⟨h1, h2⟩ := hch i hiC
        rw [h1, h2, List.getD_eq_getElem _ _ hiC]
    unfold rocModelBagDescAssn bagDescAssn rocBagCoreAssn
    rw [htbl_eq]
    dsimp only [rocModelBagView, rocAssembledGraph_bagAssemblyView, bagRem, k, bf, oef, sf]
    rw [hchProd]
    simp only [List.length_map]
    ac_rfl
  -- Combine the four `List.range k` products into one `List.finRange k` product
  have hprod_zip : ∀ (f₁ f₂ f₃ f₄ : ℕ → Assn),
      ((List.range k).map f₁).prod * ((List.range k).map f₂).prod *
      ((List.range k).map f₃).prod * ((List.range k).map f₄).prod =
      ((List.finRange k).map fun u : Fin k => f₁ u.1 * f₂ u.1 * f₃ u.1 * f₄ u.1).prod := by
    intro f₁ f₂ f₃ f₄
    have hmap_val : ∀ g : ℕ → Assn, ((List.range k).map g).prod =
        ((List.finRange k).map fun u : Fin k => g u.1).prod := fun g => by
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi _; simp
    rw [hmap_val f₁, hmap_val f₂, hmap_val f₃, hmap_val f₄]
    have hmul : ∀ (L : List (Fin k)) (a b : Fin k → Assn),
        (L.map a).prod * (L.map b).prod = (L.map fun x => a x * b x).prod := by
      intro L a b
      induction L with
      | nil => simp
      | cons x tl ih =>
        simp only [List.map_cons, List.prod_cons, ← ih]; ac_rfl
    rw [hmul, hmul, hmul]
  have hprod_split :
      ((List.finRange k).map fun u : Fin k =>
        rocModelBagDescAssn hG hXnd out hinv hfl0 u.1 u.2 * bagRem u.1).prod =
      ((List.finRange k).map fun u : Fin k =>
        rocModelBagDescAssn hG hXnd out hinv hfl0 u.1 u.2).prod *
      ((List.finRange k).map fun u : Fin k => bagRem u.1).prod := by
    have hmul : ∀ (L : List (Fin k)) (a b : Fin k → Assn),
        (L.map fun x => a x * b x).prod = (L.map a).prod * (L.map b).prod := by
      intro L a b
      induction L with
      | nil => simp
      | cons x tl ih =>
        simp only [List.map_cons, List.prod_cons, ih]; ac_rfl
    exact hmul (List.finRange k) _ _
  -- Rewrite `rocPostCoreAssn`
  unfold rocPostCoreAssn rocPrepTreeAssn rocPostStateArrays
  rw [hfl0, rocPostLoopWork_eq_active out _ k st hfl0,
    List.take_of_length_le hpo_len.le,
    (hpo_perm.map fun u => rocBagCoreAssn G out u (st.recs u)).prod_eq,
    rocPendingPool_eq_prod_children out st.recs,
    adj_split_slices out.boPtr out.bvPtr k bf,
    adj_split_slices out.oeOff out.oeVal k oef]
  have hmain_eq :
      ((List.range k).map fun u => rocBagCoreAssn G out u (st.recs u)).prod *
      ((List.range k).map fun u => Assn.list (out.bvPtr + start bf u) (bf u)).prod *
      ((List.range k).map fun u => Assn.list (out.oeVal + start oef u) (oef u)).prod *
      ((List.range k).map fun u =>
        ((childrenFun out.par out.r.1 k u).map fun c =>
          Assn.list (st.recs c).hPtr (st.recs c).H.encode).prod).prod =
      ((List.finRange k).map fun u : Fin k =>
        rocModelBagDescAssn hG hXnd out hinv hfl0 u.1 u.2).prod *
      ((List.finRange k).map fun u : Fin k => bagRem u.1).prod := by
    rw [hprod_zip]
    have hcongr : ((List.finRange k).map fun u : Fin k =>
        rocBagCoreAssn G out u.1 (st.recs u.1) *
        Assn.list (out.bvPtr + start bf u.1) (bf u.1) *
        Assn.list (out.oeVal + start oef u.1) (oef u.1) *
        ((childrenFun out.par out.r.1 k u.1).map fun c =>
          Assn.list (st.recs c).hPtr (st.recs c).H.encode).prod) =
      (List.finRange k).map fun u : Fin k =>
        rocModelBagDescAssn hG hXnd out hinv hfl0 u.1 u.2 * bagRem u.1 :=
      List.map_congr_left fun u _ => hper_bag u
    rw [hcongr, hprod_split]
  refine ⟨Assn.block (hpCore + 12) (hp1 - (hpCore + 12)) *
    Assn.list out.boPtr (offsets k bf) *
    Assn.list out.oeOff (offsets k oef) *
    Assn.adj out.sepOff out.sepVal k sf *
    Assn.list out.postPtr postOrd *
    rocPrepTreeBlocks hp1 hp2 out *
    Assn.list hp2 (List.replicate G.n 0) *
    Assn.list (hp2 + G.n) st.allHPtrs *
    ((List.finRange k).map fun u : Fin k => bagRem u.1).prod, ?_⟩
  calc _ = ((hpCore ↦ hp1) * (hpCore + 1 ↦ hp2) *
          rocCfgAssn eBound (hpCore + 2) 1 h X.length d *
          Assn.list hp1 (rocPrepHdr0 out) *
          Assn.list (hp1 + 5) (rocPrepHdr1 out) *
          Assn.list (hp1 + 12) (rocPrepHdr2 G xPtr X) *
          Assn.adj out.chOff out.chVal k (childrenFun out.par out.r.1 k) *
          Assn.list (hp2 + G.n + k) st.descPtrs *
          Assn.list (hp2 + G.n + k + k) [0, st.lastTblPtr, st.lastTblLen]) *
        (((List.range k).map fun u => rocBagCoreAssn G out u (st.recs u)).prod *
         ((List.range k).map fun u => Assn.list (out.bvPtr + start bf u) (bf u)).prod *
         ((List.range k).map fun u => Assn.list (out.oeVal + start oef u) (oef u)).prod *
         ((List.range k).map fun u =>
           ((childrenFun out.par out.r.1 k u).map fun c =>
             Assn.list (st.recs c).hPtr (st.recs c).H.encode).prod).prod) *
        (Assn.block (hpCore + 12) (hp1 - (hpCore + 12)) *
         Assn.list out.boPtr (offsets k bf) *
         Assn.list out.oeOff (offsets k oef) *
         Assn.adj out.sepOff out.sepVal k sf *
         Assn.list out.postPtr postOrd *
         rocPrepTreeBlocks hp1 hp2 out *
         Assn.list hp2 (List.replicate G.n 0) *
         Assn.list (hp2 + G.n) st.allHPtrs) := by
          dsimp only [k, postOrd, sf, bf, oef]; ac_rfl
    _ = _ := by rw [hmain_eq]; dsimp only [k, postOrd, sf, bf, oef]; ac_rfl

/-- In model mode with `st.flag = 0`, the root bag's saved table `V_r.tbl` has its row headers
forming a complete, deduplicated detail-`d'` row list on `(G, X)`. -/
theorem rocModelRoot_folio_rows {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) :
    IsFolioRows G X hXnd (rowsOrCliqueD' d h)
      ((rocModelBagView hG hXnd out hinv hfl0 out.r.1 out.r.2).tbl.map Prod.fst) := by
  let Vr := rocModelBagView hG hXnd out hinv hfl0 out.r.1 out.r.2
  let B := bagFun out.D out.r.1
  let d' := rowsOrCliqueD' d h
  have hS_eq : sepFun X out.r.1 out.high (bagFun out.D) out.r.1 = X :=
    sepFun_root X out.r.1 out.high (bagFun out.D)
  have hrec := rocModelRec_of_postInv out hinv hfl0 out.r.2
  have hfol_r := hrec.2.2.1.2.2.2.2.2.2.2.2.1 out.r.2
  rw [hS_eq] at hfol_r
  have hXsub : ∀ v ∈ X, v ∈ B := fun v hv =>
    (mem_bag_iff_mem_bagFun out.D out.r.1 v).mp (out.hrX (List.mem_toFinset.mpr hv))
  have hφ_inj : Set.InjOn (fun v => B.idxOf v) X.toFinset := fun a ha b hb hEq => by
    dsimp only at hEq
    have ha' := getD_idxOf_of_mem (hXsub a (List.mem_toFinset.mp ha))
    have hb' := getD_idxOf_of_mem (hXsub b (List.mem_toFinset.mp hb))
    rw [← ha', ← hb', hEq]
  have hroot_fol := rocSubGraph_root_folio hG out.hD_G out.r out.hdist out.hhigh
    (out.hBnd out.r.1 out.r.2) hXsub d'
  have hfol_via_J : folioVia Vr.J X.toFinset (fun v => B.idxOf v) hφ_inj d' =
      folio G X.toFinset d' := by
    refine Eq.trans ?_ hroot_fol
    refine folioVia_eq_iff.mpr fun R hRdet => ?_
    have hS_img : X.toFinset.image (fun v => B.idxOf v) = (X.map fun v => B.idxOf v).toFinset :=
      (toFinset_map_eq _ X).symm
    let R' := rowCast hS_img (R.map (fun v => B.idxOf v) hφ_inj)
    have hR'det : R'.detail ≤ d' := by rw [rowCast_detail, Row.map_detail]; exact hRdet
    have h1 := folio_eq_iff.mp hfol_r R' hR'det
    exact (rowCast_hasModel_iff hS_img _).symm.trans (h1.trans (rowCast_hasModel_iff hS_img _))
  have hVr_rows := Vr.htbl.toIsFolioRows
  have hVr_S : Vr.S = X := hS_eq
  have hcongrS : ∀ {S₁ S₂ : List ℕ} (hS : S₁ = S₂) {h₁ : (S₁.map fun v => B.idxOf v).Nodup}
      {h₂ : (S₂.map fun v => B.idxOf v).Nodup},
      IsFolioRows Vr.J (S₁.map fun v => B.idxOf v) h₁ d' (Vr.tbl.map Prod.fst) →
      IsFolioRows Vr.J (S₂.map fun v => B.idxOf v) h₂ d' (Vr.tbl.map Prod.fst) := by
    intro S₁ S₂ hS _ _ h; subst hS; exact h
  have hVr_rows' : IsFolioRows Vr.J (X.map fun v => B.idxOf v) (by rw [← hVr_S]; exact Vr.hS_ren_nd) d'
      (Vr.tbl.map Prod.fst) := hcongrS hVr_S hVr_rows
  exact isFolioRows_of_map_folioVia_eq hfol_via_J hVr_rows'

/-- Sum of encoded table lengths across all `k` bags is bounded by `st.curHp - baseCur` (hence
by `rocPostLoopBud`), because each bag's table occupies a disjoint sub-interval of
`[baseCur, st.curHp)`. -/
theorem rocModel_sum_tbl_length_le {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {mode h d baseCur maxCur : ℕ}
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out mode h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0) :
    ((List.range out.D.k).map fun u => (st.recs u).tbl.length).sum ≤ st.curHp - baseCur := by
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  let postOrd := postorderList out.D.k out.dist
  have hpo_len : postOrd.length = out.D.k := postorderList_length hk_pos out.dist
  have hpo_perm : postOrd.Perm (List.range out.D.k) := postorderList_perm hk_pos out.dist
  rw [← (hpo_perm.map fun u => (st.recs u).tbl.length).sum_eq]
  obtain ⟨hrecs, _, hpos⟩ := hinv.2.2.2.2.2.2.1 hfl0
  have hcur_eq : st.curHp = (st.recs (postOrd.getD (out.D.k - 1) 0)).hpEnd := (hpos hk_pos).1
  suffices ∀ n ≤ out.D.k,
      ((postOrd.take n).map fun u => (st.recs u).tbl.length).sum + baseCur ≤
        if 0 < n then (st.recs (postOrd.getD (n - 1) 0)).hpEnd else baseCur by
    have hmain := this out.D.k le_rfl
    rw [List.take_of_length_le hpo_len.le, ite_eq_left (by wr_omega), ← hcur_eq] at hmain
    wr_omega
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have htake : postOrd.take (n + 1) = postOrd.take n ++ [postOrd.getD n 0] := by
      rw [List.take_succ_eq_append_getElem (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hr := hrecs n (by wr_omega)
    have hval := hr.2.2.2.2.1
    have hlen_le : (st.recs (postOrd.getD n 0)).tbl.length ≤
        (st.recs (postOrd.getD n 0)).hpEnd - (st.recs (postOrd.getD n 0)).bagStart := by
      have h1 := hval.1
      have h2 := hval.2.1
      have h3 := hval.2.2.1
      have h4 := hval.2.2.2.1
      dsimp only [postOrd] at *
      wr_omega
    have hih := ih (by wr_omega)
    have hprev_eq : (st.recs (postOrd.getD n 0)).bagStart =
        if 0 < n then (st.recs (postOrd.getD (n - 1) 0)).hpEnd else baseCur := by
      rw [hr.1]; by_cases hnz : n = 0
      · simp [hnz]
      · simp [hnz, Nat.pos_of_ne_zero hnz, postOrd]
    have hbs_le : (st.recs (postOrd.getD n 0)).bagStart ≤ (st.recs (postOrd.getD n 0)).hpEnd :=
      hr.2.1
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    wr_omega

/-- Deterministic `Module String` bundling `rocPostorderCore` and `rocPassVal`. -/
def rocPostorderPassTopMod : Module String := ⟨[
  ("rocPostorderCore", fun idx => rocPostorderCore
    (idx "rocComputeParams") (idx "rocPrepTree") (idx "rocPostorderLoop")),
  ("rocPassVal", fun idx => rocPassVal
    (idx "rocPostorderCore") (idx "rocFilterValRows"))
]⟩

theorem rocPostorderPassTopMod_noRand : rocPostorderPassTopMod.NoRand := by
  unfold rocPostorderPassTopMod; wram_no_rand

end MinorDecomp

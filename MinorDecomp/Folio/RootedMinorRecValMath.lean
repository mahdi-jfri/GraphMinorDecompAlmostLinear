module

public import MinorDecomp.Folio.GlueAlgoMath
public import MinorDecomp.Folio.RecursionMath
public import MinorDecomp.Folio.RootedMinorCompValAlgo
public import MinorDecomp.Folio.RootedMinorCompModelParts
public import MinorDecomp.Folio.RootedMinorRealizeAlgo
public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Society.CompactAlgo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure Math and `AlmostLinear` Budget for Value-Mode Recursion of Lemma 14.1
(`RootedMinorRecValMath`)

Supplies the pure mathematical bridges and `AlmostLinear` recursive budget for value mode
(`d = 0`, `rootedGraphSpec w m T_val`) of **Lemma 14.1 (`RootedMinor`)** (Section 14):
1. `rmValOrderBound f a := f (a, 0) + a * a` and its computability.
2. Base case `a = 0`: `isBoundedReplacement_empty_nil` (`H = ⟨0, []⟩`).
3. Inductive step `a ≥ 1`:
   - `terminalFolio_and_adj_compactGraph_val`: given `IsBoundedReplacement` on each component
     piece, `J = compactGraph C_R numC N embR H_rep` preserves BOTH named adjacencies on
     `X_J = X.map embR` (since pieces have no terminal-terminal edges) and the terminal folio on
     `X`.
   - `genericFolio0_of_clique_compact_val`: if `J` has a `K_h`-minor with `e < h` and
     `3 * a * a ≤ h`, then `(J, X_J)` has generic detail-0 folio (`IsGenericFolio J X_J.toFinset 0`).
   - `isBoundedReplacement_of_realize_rows` and `isBoundedReplacement_of_realize_generic`:
     connect both branches of the rows-or-clique step of Lemma 14.1 (`IsFolioRows` / `HasMinor`) +
     `realizeFromSrcProg` directly to `IsBoundedReplacement (rmValOrderBound f) G X hX_nd H`.
4. Generic `rocSupBound` (maximizing an `AlmostLinear` `T_roc (h, a, d) N` over `h ≤ h_max` and
   linearly scaled size `J.size ≤ scale * (N + 1)`) and the value-mode recursive `AlmostLinear`
   budget `rmValRecBudget` built from `RecursionMath.rmRecBudget`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: Replacement-order bound `m a = f (a, 0) + a^2` and base case `a = 0` -/

/-- Value-mode replacement-order bound `m a := f (a, 0) + a * a` derived from
`KPSLemma613Statement`'s bound `f` via `exists_bounded_simple_folio0_and_adj_of_kps613`. -/
def rmValOrderBound (f : ℕ × ℕ → ℕ) (a : ℕ) : ℕ :=
  f (a, 0) + a * a

theorem computable_rmValOrderBound {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (rmValOrderBound f) := by
  unfold rmValOrderBound
  exact Primrec.nat_add.to_comp.comp
    (hf.comp (Computable.pair Computable.id (Computable.const 0)))
    (Primrec.nat_mul.to_comp.comp Computable.id Computable.id)

/-- Base case `a = 0` (`X = []`): the empty graph `⟨0, []⟩` is a valid `IsBoundedReplacement`
for every graph `G` and every bound `m`. -/
theorem isBoundedReplacement_empty_nil (m : ℕ → ℕ) (G : Graph) :
    IsBoundedReplacement m G [] List.nodup_nil ⟨0, []⟩ := by
  refine ⟨⟨fun _ h => by simp at h, fun _ h => by simp at h, by simp⟩,
    le_rfl, Nat.zero_le _, fun i hi => by simp at hi, ?_⟩
  rw [← terminalFolioVia_id G ([] : List ℕ).toFinset, terminalFolioVia_eq_iff]
  intro R hR
  have hRn0 : R.n = 0 := by
    by_contra hne
    have hpos : 0 < R.n := Nat.pos_of_ne_zero hne
    have hlbl : R.label ⟨0, hpos⟩ = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; have := R.label_subset ⟨0, hpos⟩ hx; simp at this
    have hdet : 0 < R.detail := by
      unfold Row.detail
      exact Finset.card_pos.mpr ⟨⟨0, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlbl⟩⟩
    have := hR.2; wr_omega
  have hMod : ∀ (H : Graph) (φ : ℕ → ℕ) (hφ : Set.InjOn φ ([] : List ℕ).toFinset),
      (R.map φ hφ).HasModel H := fun H φ hφ => by
    have hzero : ∀ u : Fin (R.map φ hφ).n, False := fun u => by
      have hu : u.1 < R.n := u.2; wr_omega
    exact ⟨{
      branch := fun u => (hzero u).elim
      branch_subset := fun u => (hzero u).elim
      branch_connected := fun u => (hzero u).elim
      branch_disjoint := fun u => (hzero u).elim
      branch_inter_names := fun u => (hzero u).elim
      has_join := fun u => (hzero u).elim }⟩
  exact ⟨fun _ => hMod G id _, fun _ => hMod ⟨0, []⟩ _ _⟩

/-! ## Section 2: Value-mode `compactGraph` bridges (`terminalFolio`, named adjacencies, clique) -/

/-- No two terminal vertices `i, j < (N c).length` are adjacent in `bucketPieceGraph G L N numC c`.
-/
theorem bucketPieceGraph_no_port_adj {G : Graph} (hG : G.IsValid) {R : Finset ℕ} {numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    {c : ℕ} (hc : c < numC) {i j : ℕ} (hi : i < (N c).length) (hj : j < (N c).length) :
    ¬ (bucketPieceGraph G L N numC c).adj.Adj i j := by
  rw [bucketPieceGraph_eq_compPieceGraph hG hComp hc]
  have hNV_disj : List.Disjoint (N c) (pieceVerts L G.n numC c) := fun v hvN hvV => by
    have hvR := ((hComp.2.2.2.2.2.2.2 c hc).2 v).mp hvN |>.2.1
    have hV := (mem_pieceVerts_iff L G.n numC hc).mp hvV
    have hnum_le := hComp.2.1
    rw [hComp.2.2.1 v hV.1 hvR] at hV; wr_omega
  have hNV_nd : (N c ++ pieceVerts L G.n numC c).Nodup :=
    List.nodup_append.mpr ⟨(hComp.2.2.2.2.2.2.2 c hc).1, pieceVerts_nodup L G.n numC hc,
      fun a ha b hb hEq => hNV_disj (hEq ▸ ha) hb⟩
  have hi' : i < (N c ++ pieceVerts L G.n numC c).length := by simp; wr_omega
  have hj' : j < (N c ++ pieceVerts L G.n numC c).length := by simp; wr_omega
  rw [compPieceGraph_adj_iff hNV_nd hi' hj']
  rintro ⟨hmem | hmem, _⟩
  · rw [List.getElem_append_left hi] at hmem
    exact hNV_disj (List.getElem_mem hi) hmem
  · rw [List.getElem_append_left hj] at hmem
    exact hNV_disj (List.getElem_mem hj) hmem

private lemma embR_helpers_val {G : Graph} {M : List ℕ} {R : Finset ℕ}
    (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ)) :
    let C_R := Wram.inducedGraph G M
    let uList := Wram.inducedOrigV G M
    let embR := fun v => (embRListStep uList G.n C_R.n).getD v 0
    (∀ v ∈ R, embR v < C_R.n) ∧
    (∀ v ∈ R, uList.getD (embR v) 0 = v) ∧
    (∀ i < C_R.n, uList.getD i 0 ∈ R) ∧
    (∀ i < C_R.n, embR (uList.getD i 0) = i) := by
  intro C_R uList embR
  have hmemR : ∀ v, v ∈ uList ↔ v ∈ R := fun v => by
    rw [show uList = Wram.inducedOrigV G M from rfl, Wram.inducedOrigV, Wram.mem_subOrigV_iff]
    have h := Set.ext_iff.mp hM_set v
    simp only [Wram.markSet, Set.mem_ofPred_eq, Finset.mem_coe, hM_len, Wram.markPred,
      decide_eq_true_eq] at h ⊢
    exact h
  have heq : ∀ v ∈ R, embR v = Wram.subNewId (Wram.markPred M) v := fun v hv => by
    have hv_m := Wram.mem_subOrigV_iff.mp ((hmemR v).mpr hv)
    have hidx : Wram.subNewId (Wram.markPred M) v < C_R.n := Wram.subNewId_lt hv_m.1 hv_m.2
    have horig : uList.getD (Wram.subNewId (Wram.markPred M) v) 0 = v :=
      Wram.subOrigV_getD_subNewId hv_m.1 hv_m.2
    have hnd : uList.Nodup := Wram.subOrigV_nodup G.n (Wram.markPred M)
    have hlt : ∀ i < uList.length, uList.getD i 0 < G.n := fun i hi => by
      rw [List.getD_eq_getElem _ _ hi]; exact (Wram.mem_subOrigV_iff.mp (List.getElem_mem hi)).1
    have hget := embRListStep_getD_of_nodup hnd hlt (r := C_R.n) le_rfl hidx
    rwa [horig] at hget
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [heq v hv]; have hv_m := Wram.mem_subOrigV_iff.mp ((hmemR v).mpr hv)
    exact Wram.subNewId_lt hv_m.1 hv_m.2
  · rw [heq v hv]; have hv_m := Wram.mem_subOrigV_iff.mp ((hmemR v).mpr hv)
    exact Wram.subOrigV_getD_subNewId hv_m.1 hv_m.2
  · exact (hmemR _).mp (by
      have hi' : i < uList.length := hi
      rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi')
  · have hm : uList.getD i 0 ∈ R := (hmemR _).mp (by
      have hi' : i < uList.length := hi
      rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi')
    rw [heq _ hm]; exact Wram.subNewId_subOrigV_getD hi

/-- Under `IsBoundedReplacement` on every component piece, `J = compactGraph C_R numC N embR H_rep`
is valid, preserves named adjacencies on `X_J = X.map embR`, and has the exact same terminal folio
on `X_J` (via `embR`) as `G` on `X`. -/
theorem terminalFolio_and_adj_compactGraph_val {m : ℕ → ℕ} {G : Graph} (hG : G.IsValid)
    {X : List ℕ} (hX_nd : X.Nodup) {M : List ℕ} {R : Finset ℕ}
    (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ))
    (hXR : X.toFinset ⊆ R)
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    {H_rep : ℕ → Graph}
    (hRep : ∀ c < numC, ∃ hnd : (List.range (N c).length).Nodup,
      IsBoundedReplacement m (bucketPieceGraph G L N numC c) (List.range (N c).length) hnd (H_rep c)) :
    let C_R := Wram.inducedGraph G M
    let embR := fun v => (embRListStep (Wram.inducedOrigV G M) G.n C_R.n).getD v 0
    let J := compactGraph C_R numC N embR H_rep
    let X_J := X.map embR
    J.IsValid ∧
    X_J.Nodup ∧ (∀ v ∈ X_J, v < J.n) ∧
    (∀ i < X.length, ∀ j < X.length, J.adj.Adj (X_J.getD i 0) (X_J.getD j 0) ↔
      G.adj.Adj (X.getD i 0) (X.getD j 0)) ∧
    terminalFolioVia J X.toFinset embR (fun x hx y hy hxy => by
      have ⟨_, hu_emb, _, _⟩ := embR_helpers_val hM_len hM_set
      have h1 := hu_emb x (hXR hx)
      have h2 := hu_emb y (hXR hy)
      dsimp only at h1 h2
      rw [← h1, ← h2]
      exact congrArg (fun z => (Wram.inducedOrigV G M).getD z 0) hxy) =
      terminalFolio G X.toFinset := by
  intro C_R embR J X_J
  have hH_simp : ∀ c < numC, (H_rep c).IsSimple := fun c hc => (hRep c hc).choose_spec.1
  have hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n := fun c hc => by
    have := (hRep c hc).choose_spec.2.1; simpa using this
  obtain ⟨hemb_lt, hu_emb, horig_mem, hemb_orig⟩ := embR_helpers_val hM_len hM_set
  have hJ_valid : J.IsValid := (concreteGlueOfCompact hG hM_len hM_set hComp hH_simp hH_ge).J_valid
  have hemb_inj : Set.InjOn embR X.toFinset := fun x hx y hy hxy => by
    have h1 := hu_emb x (hXR hx)
    have h2 := hu_emb y (hXR hy)
    dsimp only at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fun z => (Wram.inducedOrigV G M).getD z 0) hxy
  have hXJ_nd : X_J.Nodup := List.Nodup.map_on (fun x hx y hy hxy =>
    hemb_inj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) hxy) hX_nd
  have hXJ_lt : ∀ v ∈ X_J, v < J.n := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact lt_of_lt_of_le (hemb_lt x (hXR (List.mem_toFinset.mpr hx)))
      (base_le_privOff H_rep N C_R.n numC)
  have hH_no_port : ∀ c < numC, ∀ p < (N c).length, ∀ q < (N c).length, ¬ (H_rep c).adj.Adj p q := by
    intro c hc p hp q hq hadj
    obtain ⟨_, hbr⟩ := hRep c hc
    have hiff := hbr.2.2.2.1 p (by simp [hp]) q (by simp [hq])
    have hp_get : (List.range (N c).length).getD p 0 = p := by
      rw [List.getD_eq_getElem _ _ (by simp [hp]), List.getElem_range]
    have hq_get : (List.range (N c).length).getD q 0 = q := by
      rw [List.getD_eq_getElem _ _ (by simp [hq]), List.getElem_range]
    rw [hp_get, hq_get] at hiff
    exact bucketPieceGraph_no_port_adj hG hComp hc hp hq (hiff.mp hadj)
  -- Named adjacencies on `X_J` match `G` on `X`
  have hadj_iff : ∀ i < X.length, ∀ j < X.length,
      J.adj.Adj (X_J.getD i 0) (X_J.getD j 0) ↔ G.adj.Adj (X.getD i 0) (X.getD j 0) := by
    intro i hi j hj
    have hXi_mem : X.getD i 0 ∈ X.toFinset := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.mem_toFinset.mpr (List.getElem_mem hi)
    have hXj_mem : X.getD j 0 ∈ X.toFinset := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.mem_toFinset.mpr (List.getElem_mem hj)
    have hXiR : X.getD i 0 ∈ R := hXR hXi_mem
    have hXjR : X.getD j 0 ∈ R := hXR hXj_mem
    have hXJi : X_J.getD i 0 = embR (X.getD i 0) := by
      rw [List.getD_eq_getElem _ _ (by simp [X_J, hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]
    have hXJj : X_J.getD j 0 = embR (X.getD j 0) := by
      rw [List.getD_eq_getElem _ _ (by simp [X_J, hj]), List.getElem_map, List.getD_eq_getElem _ _ hj]
    rw [hXJi, hXJj]
    have hCR_adj : C_R.adj.Adj (embR (X.getD i 0)) (embR (X.getD j 0)) ↔
        G.adj.Adj (X.getD i 0) (X.getD j 0) := by
      have h := Wram.inducedGraph_adj_iff hG M (hemb_lt _ hXiR) (hemb_lt _ hXjR)
      rwa [hu_emb _ hXiR, hu_emb _ hXjR] at h
    rw [← hCR_adj]
    constructor
    · rintro ⟨hne, e, he_mem, hjoin⟩
      simp only [J, compactGraph, compactEdgesPrefix, List.mem_append, List.mem_flatMap,
        List.mem_range] at he_mem
      rcases he_mem with heCR | ⟨c, hc, heH⟩
      · exact ⟨hne, e, heCR, hjoin⟩
      · exfalso
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp heH
        have hlt0 := (hH_simp c hc).1 e₀ he₀
        have hne0 : e₀.1 ≠ e₀.2 := (hH_simp c hc).2.1 e₀ he₀
        have hbase_le : C_R.n ≤ privOff H_rep N C_R.n c := base_le_privOff H_rep N C_R.n c
        have hmap_lt : ∀ w, mapRepVert N embR c (privOff H_rep N C_R.n c) w < C_R.n → w < (N c).length := by
          intro w hw; unfold mapRepVert at hw; split_ifs at hw with hlt
          · exact hlt
          · wr_omega
        have he1_lt : e₀.1 < (N c).length := hmap_lt e₀.1 (by
          rcases hjoin with ⟨h1, _⟩ | ⟨h1, _⟩
          · dsimp only at h1; rw [h1]; exact hemb_lt _ hXiR
          · dsimp only at h1; rw [h1]; exact hemb_lt _ hXjR)
        have he2_lt : e₀.2 < (N c).length := hmap_lt e₀.2 (by
          rcases hjoin with ⟨_, h2⟩ | ⟨_, h2⟩
          · dsimp only at h2; rw [h2]; exact hemb_lt _ hXjR
          · dsimp only at h2; rw [h2]; exact hemb_lt _ hXiR)
        exact hH_no_port c hc e₀.1 he1_lt e₀.2 he2_lt ⟨hne0, e₀, he₀, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨hne, e, heCR, hjoin⟩
      exact ⟨hne, e, List.mem_append_left _ heCR, hjoin⟩
  -- Terminal folio equality via `compactGraph_assemblies_geom` + `lemma_14_2_terminal`
  have htf_eq : terminalFolioVia J X.toFinset embR hemb_inj = terminalFolio G X.toFinset := by
    obtain ⟨hCR_valid, G_asm, hG_asm, ports_reidx, P_G_reidx, P_J, φ,
      ⟨A_asm⟩, ⟨A_J⟩, hPG_g, hPJ_g, hPV_eq, hrep_pv_range,
      hφ_lt, hφ_R, hφ_inj, hφ_surj, hφ_adj⟩ :=
      compactGraph_assemblies_geom hG hM_len hM_set hComp hH_simp hH_ge
    have hterm_piece : ∀ c : Fin numC, (P_G_reidx c).terminalFolio = (P_J c).terminalFolio := fun c => by
      simp only [Piece.terminalFolio, terminalFolioVia_eq_iff]
      intro Rq hRq
      obtain ⟨_, hbr⟩ := hRep c.1 c.2
      have htf_c := hbr.terminalFolio_range
      rw [← terminalFolioVia_id (H_rep c.1)] at htf_c
      rw [terminalFolioVia_eq_iff] at htf_c
      have htf_c' : terminalFolio (H_rep c.1) (Finset.range (N c.1).length) =
          terminalFolio (bucketPieceGraph G L N numC c.1) (Finset.range (N c.1).length) := by
        rw [terminalFolio_eq_iff]
        intro R0 hR0
        let R0' : Row (Finset.range (List.range (N c.1).length).length) :=
          { n := R0.n, graph := R0.graph, label := R0.label
            label_subset := fun u x hx => by simpa [List.length_range] using R0.label_subset u hx
            label_disjoint := R0.label_disjoint }
        have hR0'_tp : R0'.IsTerminalPartition := hR0
        have hspec := htf_c R0' hR0'_tp
        have h1 : (R0'.map (fun i => (List.range (N c.1).length).getD i 0)
            (injOn_getD_of_nodup List.nodup_range)).HasModel (bucketPieceGraph G L N numC c.1) ↔
            R0.HasModel (bucketPieceGraph G L N numC c.1) := by
          have hsub_eq : (Finset.range (List.range (N c.1).length).length).image
              (fun i => (List.range (N c.1).length).getD i 0) = Finset.range (N c.1).length := by
            ext x; simp only [Finset.mem_image, Finset.mem_range, List.length_range]
            constructor
            · rintro ⟨i, hi, rfl⟩
              rwa [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_range]
            · intro hx
              exact ⟨x, hx, by rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_range]⟩
          have hlbl_eq : ∀ u, (R0'.label u).image (fun i => (List.range (N c.1).length).getD i 0) = R0.label u := fun u => by
            ext x; simp only [Finset.mem_image, R0']
            constructor
            · rintro ⟨i, hi, rfl⟩
              have hi' := Finset.mem_range.mp (R0.label_subset u hi)
              rwa [List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_range]
            · intro hx
              have hx' := Finset.mem_range.mp (R0.label_subset u hx)
              exact ⟨x, hx, by rw [List.getD_eq_getElem _ _ (by simp [hx']), List.getElem_range]⟩
          constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
            branch := M0.branch, branch_subset := M0.branch_subset,
            branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
            branch_inter_names := fun u => by
              have h := M0.branch_inter_names u
              first | exact (congrArg (M0.branch u ∩ ·) hsub_eq.symm).trans (h.trans (hlbl_eq u))
                    | exact (congrArg (M0.branch u ∩ ·) hsub_eq).trans (h.trans (hlbl_eq u).symm),
            has_join := M0.has_join }⟩
        have h2 : (R0'.map id (Set.injOn_id _)).HasModel (H_rep c.1) ↔ R0.HasModel (H_rep c.1) := by
          have hsub_eq : (Finset.range (List.range (N c.1).length).length).image id = Finset.range (N c.1).length := by
            simp [List.length_range]
          have hlbl_eq : ∀ u, (R0'.label u).image id = R0.label u := fun u => by simp [R0']
          constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
            branch := M0.branch, branch_subset := M0.branch_subset,
            branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
            branch_inter_names := fun u => by
              have h := M0.branch_inter_names u
              first | exact (congrArg (M0.branch u ∩ ·) hsub_eq.symm).trans (h.trans (hlbl_eq u))
                    | exact (congrArg (M0.branch u ∩ ·) hsub_eq).trans (h.trans (hlbl_eq u).symm),
            has_join := M0.has_join }⟩
        rw [← h2, ← h1]; exact hspec.symm
      rw [bucketPieceGraph_eq_compPieceGraph hG hComp c.2, terminalFolio_eq_iff] at htf_c'
      let R' : Row (Finset.range (N c.1).length) :=
        { n := Rq.n, graph := Rq.graph
          label := fun u => (Rq.label u).image (P_J c).portVert
          label_subset := fun u i hi => by
            rw [← hrep_pv_range c]
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
            exact Finset.mem_image.mpr ⟨q, Rq.label_subset u hq, rfl⟩
          label_disjoint := fun u v huv => by
            rw [Finset.disjoint_left]; intro i hiu hiv
            obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hiu
            obtain ⟨q₂, hq₂, hEq⟩ := Finset.mem_image.mp hiv
            have := (P_J c).portVert_inj (Rq.label_subset v hq₂) (Rq.label_subset u hq₁) hEq
            subst this; exact Finset.disjoint_left.mp (Rq.label_disjoint u v huv) hq₁ hq₂ }
      have hR'_tp : R'.IsTerminalPartition := ⟨hRq.1, by
        have : R'.detail = Rq.detail := by unfold Row.detail; congr 1; ext u; simp [R']
        rw [this, hRq.2]⟩
      have h1 : (Rq.map (P_J c).portVert (P_J c).portVert_inj).HasModel (P_J c).graph ↔ R'.HasModel (H_rep c.1) := by
        rw [hPJ_g c]
        constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
          branch := M0.branch, branch_subset := M0.branch_subset,
          branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
          branch_inter_names := fun u => by
            have := M0.branch_inter_names u
            first | exact (congrArg (M0.branch u ∩ ·) (hrep_pv_range c).symm).trans this
                  | exact (congrArg (M0.branch u ∩ ·) (hrep_pv_range c)).trans this,
          has_join := M0.has_join }⟩
      have h2 : (Rq.map (P_G_reidx c).portVert (P_G_reidx c).portVert_inj).HasModel (P_G_reidx c).graph ↔
          R'.HasModel (compPieceGraph G (N c.1) (pieceVerts L G.n numC c.1)) := by
        rw [hPG_g c]
        have hpv : (P_G_reidx c).portVert = (P_J c).portVert := (hPV_eq c).symm
        have himg_g : (ports_reidx c).image (P_G_reidx c).portVert = Finset.range (N c.1).length := by
          rw [hpv]; exact hrep_pv_range c
        have hlbl_g : ∀ u, (Rq.label u).image (P_G_reidx c).portVert = R'.label u := fun u => by
          simp only [R', hpv]
        constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
          branch := M0.branch, branch_subset := M0.branch_subset,
          branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
          branch_inter_names := fun u => by
            have h := M0.branch_inter_names u
            first | exact (congrArg (M0.branch u ∩ ·) himg_g.symm).trans (h.trans (hlbl_g u))
                  | exact (congrArg (M0.branch u ∩ ·) himg_g).trans (h.trans (hlbl_g u).symm),
          has_join := M0.has_join }⟩
      rw [h1, h2]; exact (htf_c' R' hR'_tp).symm
    have hX_CR : X_J.toFinset ⊆ (Context.ofGraph C_R hCR_valid).verts := fun q hq => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
      exact Finset.mem_range.mpr (hemb_lt v (hXR (List.mem_toFinset.mpr hv)))
    have htf_asm_J := lemma_14_2_terminal A_asm A_J hX_CR hterm_piece
    rw [terminalFolio_eq_iff] at htf_asm_J
    rw [← terminalFolioVia_id G X.toFinset, terminalFolioVia_eq_iff]
    intro Rq hRq
    have hX_img : X_J.toFinset = X.toFinset.image embR := by
      ext q; simp [X_J]
    let Rq' : Row X_J.toFinset :=
      { n := Rq.n, graph := Rq.graph
        label := fun u => (Rq.label u).image embR
        label_subset := fun u q hq => by
          rw [hX_img]; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
          exact Finset.mem_image.mpr ⟨v, Rq.label_subset u hv, rfl⟩
        label_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]; intro q hqu hqv
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqu
          obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hqv
          have := hemb_inj (Rq.label_subset v hb) (Rq.label_subset u ha) hEq
          subst this; exact Finset.disjoint_left.mp (Rq.label_disjoint u v huv) ha hb }
    have hRq'_tp : Rq'.IsTerminalPartition := ⟨hRq.1, by
      have : Rq'.detail = Rq.detail := by unfold Row.detail; congr 1; ext u; simp [Rq']
      rw [this, hRq.2]⟩
    have hJ_iff : (Rq.map embR hemb_inj).HasModel J ↔ Rq'.HasModel J := by
      constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
        branch := M0.branch, branch_subset := M0.branch_subset,
        branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
        branch_inter_names := fun u => by
          have := M0.branch_inter_names u
          first | exact (congrArg (M0.branch u ∩ ·) hX_img.symm).trans this
                | exact (congrArg (M0.branch u ∩ ·) hX_img).trans this,
        has_join := M0.has_join }⟩
    have hG_iff : (Rq.map id (Set.injOn_id _)).HasModel G ↔ Rq'.HasModel G_asm := by
      have hψ_ex : ∀ w < G_asm.n, ∃ v < G.n, φ v = w := hφ_surj
      choose ψ hψ_lt hψ_eq using hψ_ex
      have hR_sub : R ⊆ Finset.range G.n := fun v hv => by
        have hv' : v ∈ Wram.inducedOrigV G M := by
          rw [Wram.inducedOrigV, Wram.mem_subOrigV_iff]
          have h := Set.ext_iff.mp hM_set v
          simp only [Wram.markSet, Set.mem_ofPred_eq, Finset.mem_coe, hM_len, Wram.markPred,
            decide_eq_true_eq] at h ⊢
          exact h.mpr hv
        exact Finset.mem_range.mpr (Wram.mem_subOrigV_iff.mp hv').1
      constructor
      · rintro ⟨MG⟩
        refine ⟨{
          branch := fun u => (MG.branch u).image φ
          branch_subset := fun u w hw => by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
            exact hφ_lt v (MG.branch_subset u v hv)
          branch_connected := fun u => by
            have hconn := MG.branch_connected u
            obtain ⟨⟨v0, hv0⟩⟩ := hconn.nonempty
            have : Nonempty ((MG.branch u).image φ : Set ℕ) :=
              ⟨⟨φ v0, Finset.mem_image.mpr ⟨v0, hv0, rfl⟩⟩⟩
            refine SimpleGraph.Connected.mk fun x y => ?_
            obtain ⟨vx, hvx, hfx⟩ := Finset.mem_image.mp x.2
            obtain ⟨vy, hvy, hfy⟩ := Finset.mem_image.mp y.2
            obtain ⟨wk⟩ := hconn.preconnected ⟨vx, hvx⟩ ⟨vy, hvy⟩
            have hw : ∀ {a b : (MG.branch u : Set ℕ)}, (G.adj.induce (MG.branch u : Set ℕ)).Walk a b →
                (G_asm.adj.induce ((MG.branch u).image φ : Set ℕ)).Reachable
                  ⟨φ a.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩
                  ⟨φ b.1, Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩⟩ := by
              intro a b w0; induction w0 with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons p q _ hpq _ ih =>
                have hst : (G_asm.adj.induce ((MG.branch u).image φ : Set ℕ)).Adj
                    ⟨φ p.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
                    ⟨φ q.1, Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩⟩ := by
                  change G_asm.adj.Adj (φ p.1) (φ q.1)
                  exact (hφ_adj p.1 (MG.branch_subset u p.1 p.2) q.1 (MG.branch_subset u q.1 q.2)).mp hpq
                exact hst.reachable.trans ih
            have hr := hw wk
            convert hr using 1
            · exact Subtype.ext hfx.symm
            · exact Subtype.ext hfy.symm
          branch_disjoint := fun u v huv => by
            rw [Finset.disjoint_left]; intro w hwu hwv
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hwu
            obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hwv
            have := hφ_inj (Finset.mem_range.mpr (MG.branch_subset v b hb))
              (Finset.mem_range.mpr (MG.branch_subset u a ha)) hEq
            subst this; exact Finset.disjoint_left.mp (MG.branch_disjoint u v huv) ha hb
          branch_inter_names := fun u => by
            ext w; simp only [Finset.mem_inter, Finset.mem_image, Rq', hX_img]
            constructor
            · rintro ⟨⟨v, hv, rfl⟩, ⟨x, hx, hEq⟩⟩
              have hv_eq : v = x := hφ_inj (Finset.mem_range.mpr (MG.branch_subset u v hv))
                (hR_sub (hXR hx)) (hEq.symm.trans (hφ_R x (hXR hx)).symm)
              subst hv_eq
              have hmem : v ∈ MG.branch u ∩ X.toFinset.image id :=
                Finset.mem_inter.mpr ⟨hv, by simpa using hx⟩
              rw [MG.branch_inter_names u] at hmem
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hmem
              exact ⟨z, hz, (hφ_R z (hXR (Rq.label_subset u hz))).symm⟩
            · rintro ⟨v, hv, rfl⟩
              have hmem : v ∈ MG.branch u ∩ X.toFinset.image id := by
                rw [MG.branch_inter_names u]; exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
              exact ⟨⟨v, (Finset.mem_inter.mp hmem).1, hφ_R v (hXR (Rq.label_subset u hv))⟩,
                ⟨v, Rq.label_subset u hv, rfl⟩⟩
          has_join := fun u v huv => by
            obtain ⟨j, a, ha, b, hb, hjoin⟩ := MG.has_join u v huv
            have hne : a ≠ b := fun h => Finset.disjoint_left.mp
              (MG.branch_disjoint u v (SimpleGraph.ne_of_adj _ huv)) ha (h ▸ hb)
            have hadj : G.adj.Adj a b := ⟨hne, G.edge j, List.getElem_mem j.2, hjoin⟩
            have hadj' := (hφ_adj a (MG.branch_subset u a ha) b (MG.branch_subset v b hb)).mp hadj
            obtain ⟨_, e, he_mem, hj'⟩ := hadj'
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he_mem
            exact ⟨⟨idx, hidx⟩, φ a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
              φ b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hj'⟩ }⟩
      · rintro ⟨M_asm⟩
        refine ⟨{
          branch := fun u => (Finset.range G.n).filter fun v => φ v ∈ M_asm.branch u
          branch_subset := fun u v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1
          branch_connected := fun u => by
            have hconn := M_asm.branch_connected u
            obtain ⟨⟨w0, hw0⟩⟩ := hconn.nonempty
            have hw0_lt := M_asm.branch_subset u w0 hw0
            have : Nonempty (((Finset.range G.n).filter fun v => φ v ∈ M_asm.branch u : Finset ℕ) : Set ℕ) :=
              ⟨⟨ψ w0 hw0_lt, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt w0 hw0_lt),
                by rwa [hψ_eq]⟩⟩⟩
            refine SimpleGraph.Connected.mk fun x y => ?_
            obtain ⟨hx_lt, hx_m⟩ := Finset.mem_filter.mp x.2
            obtain ⟨hy_lt, hy_m⟩ := Finset.mem_filter.mp y.2
            obtain ⟨wk⟩ := hconn.preconnected ⟨φ x.1, hx_m⟩ ⟨φ y.1, hy_m⟩
            have hw : ∀ {a b : (M_asm.branch u : Set ℕ)}, (G_asm.adj.induce (M_asm.branch u : Set ℕ)).Walk a b →
                (G.adj.induce (((Finset.range G.n).filter fun v => φ v ∈ M_asm.branch u : Finset ℕ) : Set ℕ)).Reachable
                  ⟨ψ a.1 (M_asm.branch_subset u a.1 a.2),
                    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt a.1 _), by rw [hψ_eq]; exact a.2⟩⟩
                  ⟨ψ b.1 (M_asm.branch_subset u b.1 b.2),
                    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt b.1 _), by rw [hψ_eq]; exact b.2⟩⟩ := by
              intro a b w0; induction w0 with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons p q _ hpq _ ih =>
                have hst : (G.adj.induce (((Finset.range G.n).filter fun v => φ v ∈ M_asm.branch u : Finset ℕ) : Set ℕ)).Adj
                    ⟨ψ p.1 (M_asm.branch_subset u p.1 p.2),
                      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt p.1 _), by rw [hψ_eq]; exact p.2⟩⟩
                    ⟨ψ q.1 (M_asm.branch_subset u q.1 q.2),
                      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt q.1 _), by rw [hψ_eq]; exact q.2⟩⟩ := by
                  change G.adj.Adj (ψ p.1 _) (ψ q.1 _)
                  rw [hφ_adj _ (hψ_lt p.1 _) _ (hψ_lt q.1 _), hψ_eq, hψ_eq]; exact hpq
                exact hst.reachable.trans ih
            have hr := hw wk
            convert hr using 1
            · exact Subtype.ext (hφ_inj (Finset.mem_range.mpr (hψ_lt _ _)) hx_lt (hψ_eq _ _)).symm
            · exact Subtype.ext (hφ_inj (Finset.mem_range.mpr (hψ_lt _ _)) hy_lt (hψ_eq _ _)).symm
          branch_disjoint := fun u v huv => by
            rw [Finset.disjoint_left]; intro z hzu hzv
            exact Finset.disjoint_left.mp (M_asm.branch_disjoint u v huv)
              (Finset.mem_filter.mp hzu).2 (Finset.mem_filter.mp hzv).2
          branch_inter_names := fun u => by
            ext z; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range, Row.map, Finset.image_id]
            constructor
            · rintro ⟨⟨_, hzm⟩, hzX⟩
              have hφz : φ z ∈ M_asm.branch u ∩ X_J.toFinset :=
                Finset.mem_inter.mpr ⟨hzm, by rw [hX_img, hφ_R z (hXR hzX)]; exact Finset.mem_image.mpr ⟨z, hzX, rfl⟩⟩
              rw [M_asm.branch_inter_names u] at hφz
              obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp hφz
              rw [hφ_R z (hXR hzX)] at hEq
              have := hemb_inj (Rq.label_subset u hv) hzX hEq
              rwa [← this]
            · intro hzl
              have hzX := Rq.label_subset u hzl
              have hzR := hXR hzX
              have hlbl' : embR z ∈ Rq'.label u := Finset.mem_image.mpr ⟨z, hzl, rfl⟩
              rw [← M_asm.branch_inter_names u] at hlbl'
              exact ⟨⟨Finset.mem_range.mp (hR_sub hzR), by rw [hφ_R z hzR]; exact (Finset.mem_inter.mp hlbl').1⟩, hzX⟩
          has_join := fun u v huv => by
            obtain ⟨j, a, ha, b, hb, hjoin⟩ := M_asm.has_join u v huv
            have ha_lt := M_asm.branch_subset u a ha
            have hb_lt := M_asm.branch_subset v b hb
            have hne : a ≠ b := fun h => Finset.disjoint_left.mp
              (M_asm.branch_disjoint u v (SimpleGraph.ne_of_adj _ huv)) ha (h ▸ hb)
            have hadj : G_asm.adj.Adj a b := ⟨hne, G_asm.edge j, List.getElem_mem j.2, hjoin⟩
            have hadjG : G.adj.Adj (ψ a ha_lt) (ψ b hb_lt) := by
              rw [hφ_adj _ (hψ_lt a ha_lt) _ (hψ_lt b hb_lt), hψ_eq, hψ_eq]; exact hadj
            obtain ⟨_, e, he_mem, hjG⟩ := hadjG
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he_mem
            exact ⟨⟨idx, hidx⟩, ψ a ha_lt,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt a ha_lt), by rwa [hψ_eq]⟩,
              ψ b hb_lt,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt b hb_lt), by rwa [hψ_eq]⟩, hjG⟩ }⟩
    rw [hJ_iff, hG_iff]
    exact (htf_asm_J Rq' hRq'_tp).symm
  exact ⟨hJ_valid, hXJ_nd, hXJ_lt, hadj_iff, htf_eq⟩

private lemma isLinkedBag_of_iso_val {G G_asm : Graph} {R X R_asm X_asm : Finset ℕ} {k : ℕ}
    {φ : ℕ → ℕ}
    (hφ_lt : ∀ v < G.n, φ v < G_asm.n)
    (hφ_inj : Set.InjOn φ (Finset.range G.n : Set ℕ))
    (hφ_surj : ∀ w < G_asm.n, ∃ v < G.n, φ v = w)
    (hφ_adj : ∀ u < G.n, ∀ v < G.n, G.adj.Adj u v ↔ G_asm.adj.Adj (φ u) (φ v))
    (hR_img : R_asm = R.image φ) (hX_img : X_asm = X.image φ)
    (hG_valid : G.IsValid)
    (hlinked : IsLinkedBag G X R k) :
    IsLinkedBag G_asm X_asm R_asm k := by
  have hR_sub : R ⊆ Finset.range G.n := hlinked.2.1
  have hmem_R_iff : ∀ v < G.n, φ v ∈ R_asm ↔ v ∈ R := fun v hv => by
    rw [hR_img, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, hEq⟩
      have := hφ_inj (hR_sub hu) (Finset.mem_range.mpr hv) hEq
      rwa [← this]
    · exact fun hvR => ⟨v, hvR, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hX_img, hR_img]; exact Finset.image_subset_image hlinked.1
  · intro w hw
    rw [hR_img] at hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_range.mpr (hφ_lt v (Finset.mem_range.mp (hR_sub hv)))
  · intro w hw_lt hw_notR
    obtain ⟨v₀, hv₀_lt, rfl⟩ := hφ_surj w hw_lt
    have hv₀_notR : v₀ ∉ R := fun h => hw_notR ((hmem_R_iff v₀ hv₀_lt).mpr h)
    have hsub : omittedCompNbrs G_asm R_asm (φ v₀) ⊆ (omittedCompNbrs G R v₀).image φ := by
      intro x hx
      rw [mem_omittedCompNbrs_iff ⟨hw_lt, hw_notR⟩] at hx
      obtain ⟨hxR, w', hw', ⟨wk⟩, hadj⟩ := hx
      rw [hR_img] at hxR
      obtain ⟨u, huR, rfl⟩ := Finset.mem_image.mp hxR
      have hu_lt : u < G.n := Finset.mem_range.mp (hR_sub huR)
      have hpull : ∀ {a b : {z : ℕ // z < G_asm.n ∧ z ∉ R_asm}}
          (p : (G_asm.adj.induce {z : ℕ | z < G_asm.n ∧ z ∉ R_asm}).Walk a b)
          (va : ℕ) (hva_lt : va < G.n) (hva_eq : φ va = a.1),
          ∃ (vb : ℕ) (hvb : vb < G.n ∧ vb ∉ R), φ vb = b.1 ∧
            (G.adj.induce {z : ℕ | z < G.n ∧ z ∉ R}).Reachable
              ⟨va, ⟨hva_lt, fun h => a.2.2 (hva_eq ▸ (hmem_R_iff va hva_lt).mpr h)⟩⟩
              ⟨vb, hvb⟩ := by
        intro a b p
        induction p with
        | @nil a =>
          intro va hva_lt hva_eq
          have hva_notR : va ∉ R := fun h => a.2.2 (hva_eq ▸ (hmem_R_iff va hva_lt).mpr h)
          exact ⟨va, ⟨hva_lt, hva_notR⟩, hva_eq, SimpleGraph.Reachable.refl _⟩
        | @cons a c b hac _ ih =>
          intro va hva_lt hva_eq
          obtain ⟨vc, hvc_lt, hvc_eq⟩ := hφ_surj c.1 c.2.1
          have hva_notR : va ∉ R := fun h => a.2.2 (hva_eq ▸ (hmem_R_iff va hva_lt).mpr h)
          have hvc_notR : vc ∉ R := fun h => c.2.2 (hvc_eq ▸ (hmem_R_iff vc hvc_lt).mpr h)
          have hstep : (G.adj.induce {z : ℕ | z < G.n ∧ z ∉ R}).Adj
              ⟨va, ⟨hva_lt, hva_notR⟩⟩ ⟨vc, ⟨hvc_lt, hvc_notR⟩⟩ := by
            change G.adj.Adj va vc
            rw [hφ_adj va hva_lt vc hvc_lt, hva_eq, hvc_eq]; exact hac
          obtain ⟨vb, hvb, hvb_eq, hreach⟩ := ih vc hvc_lt hvc_eq
          exact ⟨vb, hvb, hvb_eq, hstep.reachable.trans hreach⟩
      obtain ⟨v', hv', hv'_eq, hreach⟩ := hpull wk v₀ hv₀_lt rfl
      have hadjG : G.adj.Adj v' u := by
        rw [hφ_adj v' hv'.1 u hu_lt, hv'_eq]; exact hadj
      exact Finset.mem_image.mpr ⟨u, (mem_omittedCompNbrs_iff ⟨hv₀_lt, hv₀_notR⟩).mpr ⟨huR, v', hv', hreach, hadjG⟩, rfl⟩
    exact lt_of_le_of_lt (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
      (hlinked.2.2.1 v₀ hv₀_lt hv₀_notR)
  · intro S_asm hS_sub hS_card
    let S : Finset ℕ := R.filter fun v => φ v ∈ S_asm
    have hS_R : S ⊆ R := Finset.filter_subset _ _
    have hS_img : S.image φ = S_asm := by
      ext w; simp only [Finset.mem_image, S, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hvS⟩, rfl⟩; exact hvS
      · intro hw
        have hwR : w ∈ R_asm := hS_sub hw
        rw [hR_img] at hwR
        obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.mp hwR
        exact ⟨v, ⟨hvR, hw⟩, rfl⟩
    have hS_card_eq : S.card = S_asm.card := by
      rw [← hS_img, Finset.card_image_of_injOn (hφ_inj.mono (Finset.Subset.trans hS_R hR_sub))]
    obtain ⟨P, hPdisj⟩ := hlinked.2.2.2 S hS_R (hS_card_eq ▸ hS_card)
    have hwalk_map : ∀ {u v : ℕ} (wk : G.adj.Walk u v), u < G.n →
        ∃ wk' : G_asm.adj.Walk (φ u) (φ v), wk'.support = wk.support.map φ := by
      intro u v wk
      induction wk with
      | nil => intro _; exact ⟨.nil, rfl⟩
      | @cons a b c hab _ ih =>
        intro ha
        have hb : b < G.n := (hG_valid.adj_lt hab).2
        obtain ⟨wk', hsupp⟩ := ih hb
        exact ⟨.cons ((hφ_adj a ha b hb).mp hab) wk', by simp [hsupp]⟩
    have hpath_ex : ∀ i : Fin S_asm.card, ∃ q : G_asm.XYPath S_asm X_asm,
        ∀ w ∈ q.walk.support, ∃ v ∈ (P ⟨i.1, hS_card_eq.symm ▸ i.2⟩).walk.support, v < G.n ∧ φ v = w := by
      intro i
      let pi := P ⟨i.1, hS_card_eq.symm ▸ i.2⟩
      have hstart_lt : pi.start < G.n := Finset.mem_range.mp (hR_sub (hS_R pi.start_mem))
      have hall_lt : ∀ {a b : ℕ} (wk : G.adj.Walk a b), a < G.n → ∀ z ∈ wk.support, z < G.n := by
        intro a b wk
        induction wk with
        | nil => intro ha z hz; simp at hz; exact hz ▸ ha
        | @cons x y _ hxy _ ih =>
          intro _ z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact (hG_valid.adj_lt hxy).1
          · exact ih (hG_valid.adj_lt hxy).2 z hz'
      obtain ⟨wk', hsupp'⟩ := hwalk_map pi.walk hstart_lt
      have hs_mem : φ pi.start ∈ S_asm := (Finset.mem_filter.mp pi.start_mem).2
      have hf_mem : φ pi.finish ∈ X_asm := hX_img ▸ Finset.mem_image.mpr ⟨pi.finish, pi.finish_mem, rfl⟩
      refine ⟨⟨φ pi.start, φ pi.finish, hs_mem, hf_mem, wk'.toPath.1, wk'.toPath.2⟩, fun w hw => ?_⟩
      have hw' : w ∈ wk'.support := wk'.support_toPath_subset_support hw
      rw [hsupp', List.mem_map] at hw'
      obtain ⟨v, hv, rfl⟩ := hw'
      exact ⟨v, hv, hall_lt pi.walk hstart_lt v hv, rfl⟩
    classical
    choose Q hQ using hpath_ex
    refine ⟨Q, fun i j hij w hwi hwj => ?_⟩
    obtain ⟨v₁, hv₁, hv₁_lt, hv₁_eq⟩ := hQ i w hwi
    obtain ⟨v₂, hv₂, hv₂_lt, hv₂_eq⟩ := hQ j w hwj
    have hv_eq : v₁ = v₂ := hφ_inj (Finset.mem_range.mpr hv₁_lt) (Finset.mem_range.mpr hv₂_lt) (hv₁_eq.trans hv₂_eq.symm)
    subst hv_eq
    exact hPdisj ⟨i.1, hS_card_eq.symm ▸ i.2⟩ ⟨j.1, hS_card_eq.symm ▸ j.2⟩
      (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) v₁ hv₁ hv₂

/-- Value-mode generic-folio consequence: if `J = compactGraph ...` built from `IsBoundedReplacement`
pieces contains a `K_h`-minor with `e < h` and `3 * a * a ≤ h`, then `(J, X_J)` has generic
detail-0 folio (`IsGenericFolio J X_J.toFinset 0`). -/
theorem genericFolio0_of_clique_compact_val {m : ℕ → ℕ} {G : Graph} (hG : G.IsValid)
    {X : List ℕ} (hX_nd : X.Nodup) {M : List ℕ} {R : Finset ℕ}
    (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ))
    (hXR : X.toFinset ⊆ R)
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    {H_rep : ℕ → Graph} {e h : ℕ}
    (hRep : ∀ c < numC, ∃ hnd : (List.range (N c).length).Nodup,
      IsBoundedReplacement m (bucketPieceGraph G L N numC c) (List.range (N c).length) hnd (H_rep c))
    (hH_le : ∀ c < numC, (H_rep c).n ≤ e)
    (ha : 1 ≤ X.length)
    (hlinked : IsLinkedBag G X.toFinset R X.length)
    (hlth : e < h) (hge : 3 * X.length * X.length ≤ h)
    (hK : (completeGraph h).HasMinor
      (compactGraph (Wram.inducedGraph G M) numC N
        (fun v => (embRListStep (Wram.inducedOrigV G M) G.n (Wram.inducedGraph G M).n).getD v 0) H_rep)) :
    let C_R := Wram.inducedGraph G M
    let embR := fun v => (embRListStep (Wram.inducedOrigV G M) G.n C_R.n).getD v 0
    let J := compactGraph C_R numC N embR H_rep
    IsGenericFolio J (X.map embR).toFinset 0 := by
  intro C_R embR J
  have hH_simp : ∀ c < numC, (H_rep c).IsSimple := fun c hc => (hRep c hc).choose_spec.1
  have hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n := fun c hc => by
    have := (hRep c hc).choose_spec.2.1; simpa using this
  obtain ⟨hemb_lt, hu_emb, horig_mem, hemb_orig⟩ := embR_helpers_val hM_len hM_set
  obtain ⟨hCR_valid, G_asm, hG_asm, ports_reidx, P_G_reidx, P_J, φ,
    ⟨A_asm⟩, ⟨A_J⟩, hPG_g, hPJ_g, hPV_eq, hrep_pv_range,
    hφ_lt, hφ_R, hφ_inj, hφ_surj, hφ_adj⟩ :=
    compactGraph_assemblies_geom hG hM_len hM_set hComp hH_simp hH_ge
  have hJ_valid : J.IsValid := (concreteGlueOfCompact hG hM_len hM_set hComp hH_simp hH_ge).J_valid
  have hR_img : (Context.ofGraph C_R hCR_valid).verts = R.image φ := by
    ext q; simp only [Context.ofGraph, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hq
      exact ⟨(Wram.inducedOrigV G M).getD q 0, horig_mem q hq,
        (hφ_R _ (horig_mem q hq)).trans (hemb_orig q hq)⟩
    · rintro ⟨v, hv, rfl⟩; rw [hφ_R v hv]; exact hemb_lt v hv
  have hX_img : (X.map embR).toFinset = X.toFinset.image φ := by
    ext q; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, hφ_R v (hXR (List.mem_toFinset.mpr hv))⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (hφ_R v (hXR (List.mem_toFinset.mpr hv))).symm⟩
  have hX_map_nd : (X.map embR).Nodup := List.Nodup.map_on (fun x hx y hy hxy => by
    have h1 := hu_emb x (hXR (List.mem_toFinset.mpr hx))
    have h2 := hu_emb y (hXR (List.mem_toFinset.mpr hy))
    dsimp only at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fun z => (Wram.inducedOrigV G M).getD z 0) hxy) hX_nd
  have hX_card : (X.map embR).toFinset.card = X.length := by
    rw [List.toFinset_card_of_nodup hX_map_nd, List.length_map]
  have hlinked_asm : IsLinkedBag G_asm (X.map embR).toFinset (Context.ofGraph C_R hCR_valid).verts
      (X.map embR).toFinset.card := by
    rw [hX_card]
    exact isLinkedBag_of_iso_val hφ_lt hφ_inj hφ_surj hφ_adj hR_img hX_img hG hlinked
  have hterm : ∀ c : Fin numC, (P_G_reidx c).terminalFolio = (P_J c).terminalFolio := fun c => by
    simp only [Piece.terminalFolio, terminalFolioVia_eq_iff]
    intro Rq hRq
    obtain ⟨_, hbr⟩ := hRep c.1 c.2
    have htf_c := hbr.terminalFolio_range
    rw [← terminalFolioVia_id (H_rep c.1)] at htf_c
    rw [terminalFolioVia_eq_iff] at htf_c
    have htf_c' : terminalFolio (H_rep c.1) (Finset.range (N c.1).length) =
        terminalFolio (bucketPieceGraph G L N numC c.1) (Finset.range (N c.1).length) := by
      rw [terminalFolio_eq_iff]
      intro R0 hR0
      let R0' : Row (Finset.range (List.range (N c.1).length).length) :=
        { n := R0.n, graph := R0.graph, label := R0.label
          label_subset := fun u x hx => by simpa [List.length_range] using R0.label_subset u hx
          label_disjoint := R0.label_disjoint }
      have hspec := htf_c R0' hR0
      have h1 : (R0'.map (fun i => (List.range (N c.1).length).getD i 0)
          (injOn_getD_of_nodup List.nodup_range)).HasModel (bucketPieceGraph G L N numC c.1) ↔
          R0.HasModel (bucketPieceGraph G L N numC c.1) := by
        have hsub_eq : (Finset.range (List.range (N c.1).length).length).image
            (fun i => (List.range (N c.1).length).getD i 0) = Finset.range (N c.1).length := by
          ext x; simp only [Finset.mem_image, Finset.mem_range, List.length_range]
          constructor
          · rintro ⟨i, hi, rfl⟩
            rwa [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_range]
          · intro hx
            exact ⟨x, hx, by rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_range]⟩
        have hlbl_eq : ∀ u, (R0'.label u).image (fun i => (List.range (N c.1).length).getD i 0) = R0.label u := fun u => by
          ext x; simp only [Finset.mem_image, R0']
          constructor
          · rintro ⟨i, hi, rfl⟩
            have hi' := Finset.mem_range.mp (R0.label_subset u hi)
            rwa [List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_range]
          · intro hx
            have hx' := Finset.mem_range.mp (R0.label_subset u hx)
            exact ⟨x, hx, by rw [List.getD_eq_getElem _ _ (by simp [hx']), List.getElem_range]⟩
        constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
          branch := M0.branch, branch_subset := M0.branch_subset,
          branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
          branch_inter_names := fun u => by
            have h := M0.branch_inter_names u
            first | exact (congrArg (M0.branch u ∩ ·) hsub_eq.symm).trans (h.trans (hlbl_eq u))
                  | exact (congrArg (M0.branch u ∩ ·) hsub_eq).trans (h.trans (hlbl_eq u).symm),
          has_join := M0.has_join }⟩
      have h2 : (R0'.map id (Set.injOn_id _)).HasModel (H_rep c.1) ↔ R0.HasModel (H_rep c.1) := by
        have hsub_eq : (Finset.range (List.range (N c.1).length).length).image id = Finset.range (N c.1).length := by
          simp [List.length_range]
        have hlbl_eq : ∀ u, (R0'.label u).image id = R0.label u := fun u => by simp [R0']
        constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
          branch := M0.branch, branch_subset := M0.branch_subset,
          branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
          branch_inter_names := fun u => by
            have h := M0.branch_inter_names u
            first | exact (congrArg (M0.branch u ∩ ·) hsub_eq.symm).trans (h.trans (hlbl_eq u))
                  | exact (congrArg (M0.branch u ∩ ·) hsub_eq).trans (h.trans (hlbl_eq u).symm),
          has_join := M0.has_join }⟩
      rw [← h2, ← h1]; exact hspec.symm
    rw [bucketPieceGraph_eq_compPieceGraph hG hComp c.2, terminalFolio_eq_iff] at htf_c'
    let R' : Row (Finset.range (N c.1).length) :=
      { n := Rq.n, graph := Rq.graph
        label := fun u => (Rq.label u).image (P_J c).portVert
        label_subset := fun u i hi => by
          rw [← hrep_pv_range c]
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_image.mpr ⟨q, Rq.label_subset u hq, rfl⟩
        label_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]; intro i hiu hiv
          obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hiu
          obtain ⟨q₂, hq₂, hEq⟩ := Finset.mem_image.mp hiv
          have := (P_J c).portVert_inj (Rq.label_subset v hq₂) (Rq.label_subset u hq₁) hEq
          subst this; exact Finset.disjoint_left.mp (Rq.label_disjoint u v huv) hq₁ hq₂ }
    have hR'_tp : R'.IsTerminalPartition := ⟨hRq.1, by
      have : R'.detail = Rq.detail := by unfold Row.detail; congr 1; ext u; simp [R']
      rw [this, hRq.2]⟩
    have h1 : (Rq.map (P_J c).portVert (P_J c).portVert_inj).HasModel (P_J c).graph ↔ R'.HasModel (H_rep c.1) := by
      rw [hPJ_g c]
      constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
        branch := M0.branch, branch_subset := M0.branch_subset,
        branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
        branch_inter_names := fun u => by
          have := M0.branch_inter_names u
          first | exact (congrArg (M0.branch u ∩ ·) (hrep_pv_range c).symm).trans this
                | exact (congrArg (M0.branch u ∩ ·) (hrep_pv_range c)).trans this,
        has_join := M0.has_join }⟩
    have h2 : (Rq.map (P_G_reidx c).portVert (P_G_reidx c).portVert_inj).HasModel (P_G_reidx c).graph ↔
        R'.HasModel (compPieceGraph G (N c.1) (pieceVerts L G.n numC c.1)) := by
      rw [hPG_g c]
      have hpv : (P_G_reidx c).portVert = (P_J c).portVert := (hPV_eq c).symm
      have himg_g : (ports_reidx c).image (P_G_reidx c).portVert = Finset.range (N c.1).length := by
        rw [hpv]; exact hrep_pv_range c
      have hlbl_g : ∀ u, (Rq.label u).image (P_G_reidx c).portVert = R'.label u := fun u => by
        simp only [R', hpv]
      constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
        branch := M0.branch, branch_subset := M0.branch_subset,
        branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
        branch_inter_names := fun u => by
          have h := M0.branch_inter_names u
          first | exact (congrArg (M0.branch u ∩ ·) himg_g.symm).trans (h.trans (hlbl_g u))
                | exact (congrArg (M0.branch u ∩ ·) himg_g).trans (h.trans (hlbl_g u).symm),
        has_join := M0.has_join }⟩
    rw [h1, h2]; exact (htf_c' R' hR'_tp).symm
  obtain ⟨KMod, hKMod⟩ := hK
  have hwl := groupedClique_isWellLinked (d := 0) A_asm A_J hG_asm hJ_valid hterm
    (by wr_omega) hlinked_asm (fun c => by rw [hPJ_g c]; exact hH_le c.1 c.2) hlth
    (by rw [hX_card]; wr_omega) hKMod
  have hXJ_sub : (X.map embR).toFinset ⊆ Finset.range J.n := fun q hq => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact Finset.mem_range.mpr (lt_of_lt_of_le (hemb_lt v (hXR (List.mem_toFinset.mpr hv)))
      (base_le_privOff H_rep N C_R.n numC))
  exact (kps_lemma_8_1 hJ_valid hXJ_sub (by wr_omega) hwl).2.1

/-! ## Section 3: Bridging `realizeFromSrcProg` outputs to `IsBoundedReplacement` -/

theorem isFolioRows_length_le {J : Graph} {X : List ℕ} {hnd : X.Nodup} {d : ℕ}
    {rows : List ConcreteRow} (hfr : IsFolioRows J X hnd d rows) :
    rows.length ≤ (allCanonicalRowSpecs X.length d).length := by
  classical
  have hex : ∀ i : Fin rows.length, ∃ j : Fin (allCanonicalRowSpecs X.length d).length,
      RowEquiv ((rows[i.1]'i.2).toRow X hnd (hfr.1 _ (List.getElem_mem i.2)).choose)
        (((allCanonicalRowSpecs X.length d)[j.1]'j.2).toConcreteRow.toRow X hnd
          ((allCanonicalRowSpecs X.length d)[j.1]'j.2).toConcreteRow_isValid) := by
    intro i
    have h1 := hfr.1 _ (List.getElem_mem i.2)
    have hdet : ((rows[i.1]'i.2).toRow X hnd h1.choose).detail ≤ d := by
      rw [ConcreteRow.toRow_detail]; exact h1.choose_spec.1
    obtain ⟨spec, hspec, ⟨iso⟩⟩ := exists_iso_canonical_concreteRow hnd _ hdet
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hspec
    exact ⟨⟨j, hj⟩, ⟨iso⟩⟩
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro i₁ i₂ hEq
    by_contra hne
    have h1 := hg i₁
    have h2 := hg i₂
    rw [hEq] at h1
    exact hfr.2.1 i₁.1 i₁.2 i₂.1 i₂.2 (fun h => hne (Fin.ext h)) _ _
      (Quotient.sound ⟨h1.some.trans h2.some.symm⟩)
  simpa using Fintype.card_le_of_injective g hinj

private lemma foldl_max_le_const_val {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ l, f x ≤ B) : l.foldl (fun acc x => max acc (f x)) B = B := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx : max B (f x) = B := Nat.max_eq_left (h x List.mem_cons_self)
    rw [hx]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem extractFolioVecCost_le_bound_rows {J : Graph} {X : List ℕ} {hnd : X.Nodup} {d : ℕ}
    {rows : List ConcreteRow} (hfr : IsFolioRows J X hnd d rows) :
    extractFolioVecCost X.length d (.inl rows) ≤ extractFolioVecCostBound X.length d := by
  wr_set a := X.length; wr_set K := a + d
  have hN : rows.foldl (fun acc R => max acc R.graph.n) K = K :=
    foldl_max_le_const_val _ _ K (fun R hR =>
      concreteRow_n_le (hfr.1 R hR).1 (hfr.1 R hR).2.1)
  have hM : rows.foldl (fun acc R => max acc R.graph.m) (K * K) = K * K :=
    foldl_max_le_const_val _ _ (K * K) (fun R hR =>
      concreteRow_m_le (hfr.1 R hR).1 (hfr.1 R hR).2.1)
  have hlen : rows.length ≤ (allCanonicalRowSpecs a d).length := isFolioRows_length_le hfr
  unfold extractFolioVecCost extractFolioVecCostBound
  simp only [rowSrcRows]
  rw [show rows.foldl (fun acc R => max acc R.graph.n) (a + d) = a + d from hN,
      show rows.foldl (fun acc R => max acc R.graph.m) ((a + d) * (a + d)) = (a + d) * (a + d) from hM]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul_right _ hlen

/-- Pure bridge: if `J` preserves `G`'s named adjacencies and terminal folio on `X` (via `embR`),
and `vec` is the exact detail-0 folio presence vector of `(J, X_J)` (either from `IsFolioRows` or
all-`true` from `IsGenericFolio`), then:
1. by `[KPS, Lemma 6.13]`, there exists a simple `H₀` of order `≤ rmValOrderBound f X.length`
   matching `vec` and `G`'s named adjacencies on `X`;
2. any simple `H` of order `≤ rmValOrderBound f X.length` matching `vec` and `G`'s named adjacencies
   on `X` satisfies `IsBoundedReplacement (rmValOrderBound f) G X hX_nd H`. -/
theorem val_realize_bridge
    {f : ℕ × ℕ → ℕ}
    (hf : ∀ (G : Graph) (X : List ℕ) (hnd : X.Nodup) (d : ℕ),
      G.IsValid → (∀ v ∈ X, v < G.n) →
      ∃ H : Graph, H.IsValid ∧ X.length ≤ H.n ∧ H.n ≤ f (X.length, d) ∧
        folioVia H X.toFinset (fun v => X.idxOf v) (injOn_idxOf_toFinset hnd) d =
          folio G X.toFinset d)
    {G J : Graph} {X : List ℕ} (hX_nd : X.Nodup) {embR : ℕ → ℕ}
    (hJ_v : J.IsValid)
    (hemb_inj : Set.InjOn embR X.toFinset)
    (hXJ_nd : (X.map embR).Nodup) (hXJ_lt : ∀ v ∈ X.map embR, v < J.n)
    (hadj_eq : ∀ i < X.length, ∀ j < X.length,
      J.adj.Adj ((X.map embR).getD i 0) ((X.map embR).getD j 0) ↔
        G.adj.Adj (X.getD i 0) (X.getD j 0))
    (htf_eq : terminalFolioVia J X.toFinset embR hemb_inj = terminalFolio G X.toFinset)
    {vec : List Bool}
    (hvec : ∀ idx (hidx : idx < (allCanonicalRowSpecs X.length 0).length),
      vec.getD idx false = true ↔
        (((allCanonicalRowSpecs X.length 0)[idx]'hidx).toConcreteRow.toRow (X.map embR) hXJ_nd
          (by rw [List.length_map]; exact ((allCanonicalRowSpecs X.length 0)[idx]'hidx).toConcreteRow_isValid)).HasModel J) :
    (∃ H₀ : Graph, H₀.IsSimple ∧ X.length ≤ H₀.n ∧ H₀.n ≤ rmValOrderBound f X.length ∧
      matchesFolioAndAdj X.length 0 vec (fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) H₀ = true) ∧
    (∀ H : Graph, H.IsSimple → X.length ≤ H.n → H.n ≤ rmValOrderBound f X.length →
      matchesFolioAndAdj X.length 0 vec (fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) H = true →
      IsBoundedReplacement (rmValOrderBound f) G X hX_nd H) := by
  have hlenX : (X.map embR).length = X.length := List.length_map _
  -- Helper: `matchesFolioAndAdj` on `H` iff named adjacencies match `G` and `folioVia H = folio J`
  have hmatch_iff : ∀ H : Graph, X.length ≤ H.n →
      (matchesFolioAndAdj X.length 0 vec (fun i j => folioAdjBool G (X.getD i 0) (X.getD j 0)) H = true ↔
        (∀ i < X.length, ∀ j < X.length, H.adj.Adj i j ↔ G.adj.Adj (X.getD i 0) (X.getD j 0)) ∧
        folioVia H (X.map embR).toFinset (fun v => (X.map embR).idxOf v) (injOn_idxOf_toFinset hXJ_nd) 0 =
          folio J (X.map embR).toFinset 0) := by
    intro H hXn
    simp only [matchesFolioAndAdj, Bool.and_eq_true, matchesFolio, List.all_eq_true,
      List.mem_range, beq_iff_eq]
    have hadj_part : (∀ i < X.length, ∀ j < X.length, folioAdjBool H i j = folioAdjBool G (X.getD i 0) (X.getD j 0)) ↔
        (∀ i < X.length, ∀ j < X.length, H.adj.Adj i j ↔ G.adj.Adj (X.getD i 0) (X.getD j 0)) := by
      constructor <;> intro h i hi j hj
      · have := h i hi j hj; rw [← adjBool_eq_true_iff, ← adjBool_eq_true_iff, this]
      · cases h1 : folioAdjBool H i j <;> cases h2 : folioAdjBool G (X.getD i 0) (X.getD j 0) <;> try rfl
        · exact absurd ((h i hi j hj).mpr (adjBool_eq_true_iff.mp h2)) (by rw [← adjBool_eq_true_iff, h1]; decide)
        · exact absurd ((h i hi j hj).mp (adjBool_eq_true_iff.mp h1)) (by rw [← adjBool_eq_true_iff, h2]; decide)
    have hfol_part : (∀ idx (hidx : idx < (allCanonicalRowSpecs X.length 0).length),
        rowHasModelBool H X.length ((allCanonicalRowSpecs X.length 0)[idx]'hidx).toConcreteRow =
          vec.getD idx false) ↔
        folioVia H (X.map embR).toFinset (fun v => (X.map embR).idxOf v) (injOn_idxOf_toFinset hXJ_nd) 0 =
          folio J (X.map embR).toFinset 0 := by
      rw [← folioVia_id J (X.map embR).toFinset 0, folioVia_eq_iff]
      have hmap_id_iff : ∀ {S : Finset ℕ} (R0 : Row S),
          (R0.map id (Set.injOn_id _)).HasModel J ↔ R0.HasModel J := fun R0 => by
        constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
          branch := M0.branch, branch_subset := M0.branch_subset,
          branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
          branch_inter_names := fun u => by
            have h := M0.branch_inter_names u
            simp only [Row.map, Finset.image_id] at h ⊢; exact h,
          has_join := M0.has_join }⟩
      have hspec_cr : ∀ (n : ℕ) (he : n = X.length) (idx : ℕ) (h1 : idx < (allCanonicalRowSpecs n 0).length)
          (h2 : idx < (allCanonicalRowSpecs X.length 0).length),
          ((allCanonicalRowSpecs n 0)[idx]'h1).toConcreteRow =
            ((allCanonicalRowSpecs X.length 0)[idx]'h2).toConcreteRow := by
        intro n he; subst he; intro idx _ _; rfl
      have htoRow_eq : ∀ {R₁ R₂ : ConcreteRow} (heq : R₁ = R₂)
          (h1 : R₁.IsValid (X.map embR).length) (h2 : R₂.IsValid (X.map embR).length),
          R₁.toRow (X.map embR) hXJ_nd h1 = R₂.toRow (X.map embR) hXJ_nd h2 := by
        intro R₁ R₂ heq; subst heq; intro _ _; rfl
      have hrange_map : ∀ {R0 : ConcreteRow} (hR0 : R0.IsValid X.length) (hR0' : R0.IsValid (X.map embR).length),
          (R0.toRow (List.range X.length) List.nodup_range (by simpa using hR0)).HasModel H ↔
            ((R0.toRow (X.map embR) hXJ_nd hR0').map (fun v => (X.map embR).idxOf v)
              (injOn_idxOf_toFinset hXJ_nd)).HasModel H := by
        intro R0 hR0 hR0'
        have h1 := concreteRow_hasModel_range_iff_map_idxOf (H := H) hXJ_nd hR0'
        have h2 : (R0.toRow (List.range X.length) List.nodup_range (by simpa using hR0)).HasModel H ↔
            (R0.toRow (List.range (X.map embR).length) List.nodup_range (by simpa using hR0')).HasModel H := by
          have hrg : (List.range (X.map embR).length) = List.range X.length := congrArg List.range hlenX
          constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
            branch := M0.branch, branch_subset := M0.branch_subset,
            branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
            branch_inter_names := fun u => by
              have h := M0.branch_inter_names u
              simp only [ConcreteRow.toRow, hrg] at h ⊢; exact h,
            has_join := M0.has_join }⟩
        exact h2.trans h1
      constructor
      · intro hr R hdet
        obtain ⟨spec, hspec, ⟨iso⟩⟩ := exists_iso_canonical_concreteRow hXJ_nd R hdet
        obtain ⟨idx, hidx, hspec_eq⟩ := List.getElem_of_mem hspec
        have hidx' : idx < (allCanonicalRowSpecs X.length 0).length := by rw [← hlenX]; exact hidx
        have hri := hr idx hidx'
        have hcr_eq : spec.toConcreteRow = ((allCanonicalRowSpecs X.length 0)[idx]'hidx').toConcreteRow := by
          rw [← hspec_eq]; exact hspec_cr (X.map embR).length hlenX idx hidx hidx'
        have hcr_v : ((allCanonicalRowSpecs X.length 0)[idx]'hidx').toConcreteRow.IsValid (X.map embR).length := by
          rw [hlenX]; exact ((allCanonicalRowSpecs X.length 0)[idx]'hidx').toConcreteRow_isValid
        have h1 : rowHasModelBool H X.length ((allCanonicalRowSpecs X.length 0)[idx]'hidx').toConcreteRow = true ↔
            ((((allCanonicalRowSpecs X.length 0)[idx]'hidx').toConcreteRow.toRow (X.map embR) hXJ_nd hcr_v).map
              (fun v => (X.map embR).idxOf v) (injOn_idxOf_toFinset hXJ_nd)).HasModel H := by
          rw [rowHasModelBool_eq_true_iff hXn ((allCanonicalRowSpecs X.length 0)[idx]'hidx').toConcreteRow_isValid]
          exact hrange_map ((allCanonicalRowSpecs X.length 0)[idx]'hidx').toConcreteRow_isValid hcr_v
        have h2 := hmap_id_iff (((allCanonicalRowSpecs X.length 0)[idx]'hidx').toConcreteRow.toRow (X.map embR) hXJ_nd hcr_v)
        have hiff : ((((allCanonicalRowSpecs X.length 0)[idx]'hidx').toConcreteRow.toRow (X.map embR) hXJ_nd hcr_v).map
              (fun v => (X.map embR).idxOf v) (injOn_idxOf_toFinset hXJ_nd)).HasModel H ↔
            ((((allCanonicalRowSpecs X.length 0)[idx]'hidx').toConcreteRow.toRow (X.map embR) hXJ_nd hcr_v).map
              id (Set.injOn_id _)).HasModel J := by
          rw [← h1, hri, hvec idx hidx', ← h2]
        have hiso1 := (iso.map (fun v => (X.map embR).idxOf v) (injOn_idxOf_toFinset hXJ_nd)).hasModel_iff (G := H)
        have hiso2 := (iso.map id (Set.injOn_id _)).hasModel_iff (G := J)
        rw [hiso1, hiso2, htoRow_eq hcr_eq spec.toConcreteRow_isValid hcr_v]
        exact hiff
      · intro hfol idx hidx
        let spec := (allCanonicalRowSpecs X.length 0)[idx]'hidx
        have hcr_v : spec.toConcreteRow.IsValid (X.map embR).length := by
          rw [hlenX]; exact spec.toConcreteRow_isValid
        have hdet : (spec.toConcreteRow.toRow (X.map embR) hXJ_nd hcr_v).detail ≤ 0 := by
          rw [ConcreteRow.toRow_detail]; exact spec.toConcreteRow_detail_le
        have h1 : rowHasModelBool H X.length spec.toConcreteRow = true ↔
            ((spec.toConcreteRow.toRow (X.map embR) hXJ_nd hcr_v).map
              (fun v => (X.map embR).idxOf v) (injOn_idxOf_toFinset hXJ_nd)).HasModel H := by
          rw [rowHasModelBool_eq_true_iff hXn spec.toConcreteRow_isValid]
          exact hrange_map spec.toConcreteRow_isValid hcr_v
        have h2 := hfol (spec.toConcreteRow.toRow (X.map embR) hXJ_nd hcr_v) hdet
        rw [hmap_id_iff] at h2
        have h3 := hvec idx hidx
        cases hb1 : rowHasModelBool H X.length spec.toConcreteRow <;>
        cases hb2 : vec.getD idx false <;> try rfl
        · exfalso; exact absurd (h1.mpr (h2.mpr (h3.mp hb2))) (by rw [hb1]; decide)
        · exfalso; exact absurd (h3.mpr (h2.mp (h1.mp hb1))) (by rw [hb2]; decide)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hadj_part.mp h1, hfol_part.mp fun idx hidx => ?_⟩
      have := h2 idx hidx
      simpa only [List.getElem?_eq_getElem hidx, beq_iff_eq] using this
    · rintro ⟨h1, h2⟩
      refine ⟨hadj_part.mpr h1, fun idx hidx => ?_⟩
      simpa only [List.getElem?_eq_getElem hidx, beq_iff_eq] using hfol_part.mpr h2 idx hidx
  constructor
  · obtain ⟨H₀, hH₀_s, hH₀_ge, hH₀_le, hH₀_adj, hH₀_fol⟩ :=
      exists_bounded_simple_folio0_and_adj_of_kps613 hf hXJ_nd hJ_v hXJ_lt
    rw [hlenX] at hH₀_ge hH₀_le
    have hH₀_adjG : ∀ i < X.length, ∀ j < X.length, H₀.adj.Adj i j ↔ G.adj.Adj (X.getD i 0) (X.getD j 0) :=
      fun i hi j hj => (hH₀_adj i (hlenX ▸ hi) j (hlenX ▸ hj)).trans (hadj_eq i hi j hj)
    exact ⟨H₀, hH₀_s, hH₀_ge, hH₀_le, (hmatch_iff H₀ hH₀_ge).mpr ⟨hH₀_adjG, hH₀_fol⟩⟩
  · intro H hHs hHge hHle hm
    obtain ⟨hadjH, hfolH⟩ := (hmatch_iff H hHge).mp hm
    refine ⟨hHs, hHge, hHle, hadjH, ?_⟩
    have htfHJ : terminalFolioVia H (X.map embR).toFinset (fun v => (X.map embR).idxOf v)
        (injOn_idxOf_toFinset hXJ_nd) = terminalFolio J (X.map embR).toFinset :=
      terminalFolioVia_eq_of_folioVia_eq hfolH
    rw [← htf_eq]
    rw [terminalFolioVia_eq_iff]
    intro Rq hRq
    have hX_img : (X.map embR).toFinset = X.toFinset.image embR := by ext q; simp
    let Rq' : Row (X.map embR).toFinset :=
      { n := Rq.n, graph := Rq.graph
        label := fun u => (Rq.label u).image embR
        label_subset := fun u q hq => by
          rw [hX_img]; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
          exact Finset.mem_image.mpr ⟨v, Rq.label_subset u hv, rfl⟩
        label_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]; intro q hqu hqv
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqu
          obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hqv
          have := hemb_inj (Rq.label_subset v hb) (Rq.label_subset u ha) hEq
          subst this; exact Finset.disjoint_left.mp (Rq.label_disjoint u v huv) ha hb }
    have hRq'_tp : Rq'.IsTerminalPartition := ⟨hRq.1, by
      have : Rq'.detail = Rq.detail := by unfold Row.detail; congr 1; ext u; simp [Rq']
      rw [this, hRq.2]⟩
    have hidx_eq : ∀ v ∈ X.toFinset, (X.map embR).idxOf (embR v) = X.idxOf v := fun v hv => by
      have hv_m := List.mem_toFinset.mp hv
      have hi := List.idxOf_lt_length_of_mem hv_m
      have hget : (X.map embR)[X.idxOf v]'(by simp [hi]) = embR v := by
        rw [List.getElem_map, List.getElem_idxOf hi]
      rw [← hget]
      exact List.Nodup.idxOf_getElem hXJ_nd (X.idxOf v) (by simp [hi])
    have hH_iff : (Rq.map (fun v => X.idxOf v) (injOn_idxOf_toFinset hX_nd)).HasModel H ↔
        (Rq'.map (fun v => (X.map embR).idxOf v) (injOn_idxOf_toFinset hXJ_nd)).HasModel H := by
      have himg_eq : X.toFinset.image (fun v => X.idxOf v) =
          (X.map embR).toFinset.image (fun v => (X.map embR).idxOf v) := by
        ext i; simp only [Finset.mem_image, hX_img]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact ⟨embR v, ⟨v, hv, rfl⟩, hidx_eq v hv⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, (hidx_eq v hv).symm⟩
      have hlbl_eq : ∀ u, (Rq.label u).image (fun v => X.idxOf v) =
          (Rq'.label u).image (fun v => (X.map embR).idxOf v) := fun u => by
        ext i; simp only [Finset.mem_image, Rq']
        constructor
        · rintro ⟨v, hv, rfl⟩; exact ⟨embR v, ⟨v, hv, rfl⟩, hidx_eq v (Rq.label_subset u hv)⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, (hidx_eq v (Rq.label_subset u hv)).symm⟩
      constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
        branch := M0.branch, branch_subset := M0.branch_subset,
        branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
        branch_inter_names := fun u => by
          have := M0.branch_inter_names u
          first | exact (congrArg (M0.branch u ∩ ·) himg_eq.symm).trans (this.trans (hlbl_eq u))
                | exact (congrArg (M0.branch u ∩ ·) himg_eq).trans (this.trans (hlbl_eq u).symm),
        has_join := M0.has_join }⟩
    have hJ_iff : (Rq.map embR hemb_inj).HasModel J ↔ Rq'.HasModel J := by
      constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
        branch := M0.branch, branch_subset := M0.branch_subset,
        branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
        branch_inter_names := fun u => by
          have := M0.branch_inter_names u
          first | exact (congrArg (M0.branch u ∩ ·) hX_img.symm).trans this
                | exact (congrArg (M0.branch u ∩ ·) hX_img).trans this,
        has_join := M0.has_join }⟩
    rw [← terminalFolioVia_id J (X.map embR).toFinset, terminalFolioVia_eq_iff] at htfHJ
    have hspec := htfHJ Rq' hRq'_tp
    have hmap_id' : (Rq'.map id (Set.injOn_id _)).HasModel J ↔ Rq'.HasModel J := by
      constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
        branch := M0.branch, branch_subset := M0.branch_subset,
        branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
        branch_inter_names := fun u => by
          have h := M0.branch_inter_names u
          simp only [Row.map, Finset.image_id] at h ⊢; exact h,
        has_join := M0.has_join }⟩
    rw [hmap_id'] at hspec
    rw [hH_iff, hJ_iff, hspec]

theorem folioPresenceBools_iff_of_isFolioRows {J : Graph} {X : List ℕ} {hnd : X.Nodup} {d : ℕ}
    {rows : List ConcreteRow} (hfr : IsFolioRows J X hnd d rows)
    {idx : ℕ} (hidx : idx < (allCanonicalRowSpecs X.length d).length) :
    (folioPresenceBools X.length d rows).getD idx false = true ↔
      (((allCanonicalRowSpecs X.length d)[idx]'hidx).toConcreteRow.toRow X hnd
        ((allCanonicalRowSpecs X.length d)[idx]'hidx).toConcreteRow_isValid).HasModel J := by
  let spec := (allCanonicalRowSpecs X.length d)[idx]'hidx
  rw [List.getD_eq_getElem _ _ (by simp [folioPresenceBools, hidx])]
  simp only [folioPresenceBools, List.getElem_map, List.any_eq_true]
  constructor
  · rintro ⟨R, hR_mem, hiso⟩
    obtain ⟨hR_v, _, hR_mod⟩ := hfr.1 R hR_mem
    have hEq := (rowIsoCheck_eq_true_iff hnd spec.toConcreteRow_isValid hR_v).mp hiso
    exact hEq.hasModel_iff.mpr hR_mod
  · intro hmod
    have hc : (⟦spec.toConcreteRow.toRow X hnd spec.toConcreteRow_isValid⟧ : RowClass X.toFinset) ∈
        folio J X.toFinset d :=
      ⟨by change (spec.toConcreteRow.toRow X hnd _).detail ≤ d
          rw [ConcreteRow.toRow_detail]; exact spec.toConcreteRow_detail_le, hmod⟩
    obtain ⟨R, hR_mem, hR_v, hEq⟩ := hfr.2.2 _ hc
    exact ⟨R, hR_mem, (rowIsoCheck_eq_true_iff hnd spec.toConcreteRow_isValid hR_v).mpr
      ⟨(Quotient.exact hEq).some.symm⟩⟩

theorem generic_allTrue_iff {J : Graph} {X : List ℕ} {hnd : X.Nodup} {d : ℕ}
    (hgen : IsGenericFolio J X.toFinset d)
    {idx : ℕ} (hidx : idx < (allCanonicalRowSpecs X.length d).length) :
    (List.replicate (allCanonicalRowSpecs X.length d).length true).getD idx false = true ↔
      (((allCanonicalRowSpecs X.length d)[idx]'hidx).toConcreteRow.toRow X hnd
        ((allCanonicalRowSpecs X.length d)[idx]'hidx).toConcreteRow_isValid).HasModel J := by
  rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_replicate]
  simp only [true_iff]
  have hdet : (((allCanonicalRowSpecs X.length d)[idx]'hidx).toConcreteRow.toRow X hnd
      ((allCanonicalRowSpecs X.length d)[idx]'hidx).toConcreteRow_isValid).detail ≤ d := by
    rw [ConcreteRow.toRow_detail]; exact ((allCanonicalRowSpecs X.length d)[idx]'hidx).toConcreteRow_detail_le
  exact hgen _ hdet

/-! ## Section 4: Generic `AlmostLinear` envelope for the rows-or-clique step of Lemma 14.1 and
Value-Mode Recursive Budget -/

/-- Uniform computable `AlmostLinear` witness for `T_roc (h, a, d) J_sz` maximized over all
`h ≤ hMax (a, d)` and linearly scaled sizes `J_sz ≤ scale (a, d) * (N + 1)`. -/
def rocSupWitness (C_roc : ℕ × ℕ × ℕ → ℕ → ℕ)
    (hMax scale : ℕ × ℕ → ℕ) (p : ℕ × ℕ) (k : ℕ) : ℕ :=
  maxPrefix (fun (q : ℕ × ℕ × ℕ) h => C_roc (h, q.1, q.2.1) q.2.2) (p.1, p.2, k) (hMax p + 1) *
    ((scale p + 1) * (scale p + 1))

theorem computable₂_rocSupWitness {C_roc : ℕ × ℕ × ℕ → ℕ → ℕ} (hC : Computable₂ C_roc)
    {hMax scale : ℕ × ℕ → ℕ} (hh : Computable hMax) (hs : Computable scale) :
    Computable₂ (rocSupWitness C_roc hMax scale) := by
  have hflip : Computable₂ (fun (q : ℕ × ℕ × ℕ) (h : ℕ) => C_roc (h, q.1, q.2.1) q.2.2) :=
    hC.comp
      (Computable.pair Computable.snd
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.fst.comp (Computable.snd.comp Computable.fst))))
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hmp := computable₂_maxPrefix hflip
  have h1 : Computable₂ (fun (p : ℕ × ℕ) (k : ℕ) =>
      maxPrefix (fun (q : ℕ × ℕ × ℕ) h => C_roc (h, q.1, q.2.1) q.2.2) (p.1, p.2, k) (hMax p + 1)) :=
    hmp.comp
      (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))
      (Primrec.nat_add.to_comp.comp (hh.comp Computable.fst) (Computable.const 1))
  have h2 : Computable₂ (fun (p : ℕ × ℕ) (_ : ℕ) => (scale p + 1) * (scale p + 1)) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp (hs.comp Computable.fst) (Computable.const 1))
      (Primrec.nat_add.to_comp.comp (hs.comp Computable.fst) (Computable.const 1))
  exact Primrec.nat_mul.to_comp.comp h1 h2

/-- Bounding `T_roc (h, a, d) J_sz` for ANY `h ≤ hMax (a, d)` and `J_sz ≤ scale (a, d) * (N + 1)`
by the computable witness `rocSupWitness C_roc hMax scale`. -/
theorem roc_le_rocSupWitness {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ} {C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hb : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    {hMax scale : ℕ × ℕ → ℕ} {a d h J_sz N : ℕ}
    (hh : h ≤ hMax (a, d)) (hJ : J_sz ≤ scale (a, d) * (N + 1)) (k : ℕ) :
    (T_roc (h, a, d) J_sz : ℝ) ≤
      (rocSupWitness C_roc hMax scale (a, d) k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
  have h1 := hb (h, a, d) J_sz k
  have hC_le : C_roc (h, a, d) k ≤
      maxPrefix (fun (q : ℕ × ℕ × ℕ) h' => C_roc (h', q.1, q.2.1) q.2.2) (a, d, k) (hMax (a, d) + 1) :=
    le_maxPrefix (f := fun (q : ℕ × ℕ × ℕ) h' => C_roc (h', q.1, q.2.1) q.2.2) (q := (a, d, k))
      (n := h) (k := hMax (a, d) + 1) (by wr_omega)
  have hJ_real : (J_sz : ℝ) + 2 ≤ ((scale (a, d) + 1 : ℕ) : ℝ) * ((N : ℝ) + 2) := by
    have hJn : J_sz + 2 ≤ (scale (a, d) + 1) * (N + 2) := by wr_nlinarith
    exact_mod_cast hJn
  have hexp_pos : (0 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by positivity
  have hexp_le2 : 1 + 1 / ((k : ℝ) + 1) ≤ (2 : ℝ) := by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; wr_linarith [Nat.cast_nonneg (α := ℝ) k]
    wr_linarith
  have hs1_ge1 : (1 : ℝ) ≤ ((scale (a, d) + 1 : ℕ) : ℝ) := by exact_mod_cast (by wr_omega : 1 ≤ scale (a, d) + 1)
  have hpow_le : (((scale (a, d) + 1 : ℕ) : ℝ)) ^ (1 + 1 / ((k : ℝ) + 1)) ≤
      (((scale (a, d) + 1) * (scale (a, d) + 1) : ℕ) : ℝ) := by
    calc (((scale (a, d) + 1 : ℕ) : ℝ)) ^ (1 + 1 / ((k : ℝ) + 1))
        ≤ (((scale (a, d) + 1 : ℕ) : ℝ)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hs1_ge1 hexp_le2
      _ = (((scale (a, d) + 1 : ℕ) : ℝ)) ^ (2 : ℕ) := by norm_cast
      _ = (((scale (a, d) + 1) * (scale (a, d) + 1) : ℕ) : ℝ) := by push_cast; ring
  have hrpow : ((J_sz : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) ≤
      (((scale (a, d) + 1) * (scale (a, d) + 1) : ℕ) : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    calc ((J_sz : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))
        ≤ (((scale (a, d) + 1 : ℕ) : ℝ) * ((N : ℝ) + 2)) ^ (1 + 1 / ((k : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) hJ_real hexp_pos
      _ = (((scale (a, d) + 1 : ℕ) : ℝ)) ^ (1 + 1 / ((k : ℝ) + 1)) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (((scale (a, d) + 1) * (scale (a, d) + 1) : ℕ) : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (by positivity) _)
  refine le_trans h1 ?_
  calc (C_roc (h, a, d) k : ℝ) * ((J_sz : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))
      ≤ (maxPrefix (fun (q : ℕ × ℕ × ℕ) h' => C_roc (h', q.1, q.2.1) q.2.2) (a, d, k) (hMax (a, d) + 1) : ℝ) *
          ((((scale (a, d) + 1) * (scale (a, d) + 1) : ℕ) : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1))) :=
        mul_le_mul (Nat.cast_le.mpr hC_le) hrpow (Real.rpow_nonneg (by positivity) _) (Nat.cast_nonneg _)
    _ = (rocSupWitness C_roc hMax scale (a, d) k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
        unfold rocSupWitness; push_cast; ring

/-- Sum of `boundP` budgets over `s = 0, …, a - 1`. -/
def rmValSumBoundCost (T_m : ℕ → ℕ) (a : ℕ) : ℕ :=
  ((List.range a).map T_m).sum

theorem computable_rmValSumBoundCost {T_m : ℕ → ℕ} (hTm : Computable T_m) :
    Computable (rmValSumBoundCost T_m) := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + T_m p.1) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hTm.comp (Computable.fst.comp Computable.snd))
  have h := Computable.nat_rec Computable.id (Computable.const 0) hstep
  exact h.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [rmValSumBoundCost, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      exact congrArg (· + T_m n) ih

theorem computable_rmValMaxBound {m : ℕ → ℕ} (hm : Computable m) :
    Computable (rmValMaxBound m) := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => max p.2 (m p.1)) := by
    have h1 : Computable (fun q : ℕ × ℕ × ℕ => q.2.1) := Computable.fst.comp Computable.snd
    have h2 : Computable (fun q : ℕ × ℕ × ℕ => q.2.2) := Computable.snd.comp Computable.snd
    have hsub := Primrec.nat_sub.to_comp.comp (hm.comp h1) h2
    have hadd := Primrec.nat_add.to_comp.comp h2 hsub
    exact hadd.of_eq fun p => by dsimp only; wr_omega
  have h := Computable.nat_rec Computable.id (Computable.const 0) hstep
  exact h.of_eq fun n => by
    induction n with
    | zero => simp [rmValMaxBound]
    | succ n ih =>
      simp only [id_eq, rmValMaxBound, Finset.range_add_one, Finset.sup_insert] at ih ⊢
      change max (Nat.rec 0 (fun y IH => max IH (m y)) n) (m n) = _
      rw [ih]; exact sup_comm _ _

/-- Elementary closed-form `Primrec` upper bound on `realizeFromSrcSpace a d B 0`. -/
def realizeSpaceBound (a d B : ℕ) : ℕ :=
  5 + a * a + gfRowGenScratch a d + gfRowTblBound a d +
  gfNumRowsBound a d + extractFolioVecScratch a d + realizeBumpSpace a d B

theorem realizeFromSrcSpace_le_bound (a d B gn : ℕ) :
    realizeFromSrcSpace a d B gn ≤ realizeSpaceBound a d B + gn := by
  unfold realizeFromSrcSpace realizeSpaceBound
  have h1 := allCanonicalRowSpecs_length_le_bound a d
  have h2 := rowTable_length_le_bound a d
  wr_omega

/-- Elementary closed-form `Primrec` upper bound on `extractFolioVecCostBound a d`. -/
def extractFolioVecCostPolyBound (a d : ℕ) : ℕ :=
  let K := a + d
  let nr := gfNumRowsBound a d
  let perSrc :=
    (20 * (K * K) + 80 * (K * K) + 100) * 2 +
    (20 * a + 50 * (K + a + 2) + 60 * K + 100) * 2 +
    20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
    3 * rmSkipEncListsCost K + 500
  let perRow := 80 * (1 + 2 * K + a + 1 + 2 * K * K) + 100 * K + 420 + nr * perSrc
  nr * perRow + 200

theorem extractFolioVecCostBound_le_poly (a d : ℕ) :
    extractFolioVecCostBound a d ≤ extractFolioVecCostPolyBound a d := by
  unfold extractFolioVecCostBound extractFolioVecCostPolyBound
  have hnr := allCanonicalRowSpecs_length_le_bound a d
  wr_set K := a + d
  wr_set perSrc :=
    (20 * (K * K) + 80 * (K * K) + 100) * 2 +
    (20 * a + 50 * (K + a + 2) + 60 * K + 100) * 2 +
    20 * K + K ^ K * (isRowIsoPermCost a K + gfOdomNextCost K + 50) +
    3 * rmSkipEncListsCost K + 500
  have h1 : (allCanonicalRowSpecs a d).length * perSrc ≤ gfNumRowsBound a d * perSrc :=
    Nat.mul_le_mul_right perSrc hnr
  have h2 : (allCanonicalRowSpecs a d).length *
      (80 * (1 + 2 * K + a + 1 + 2 * K * K) + 100 * K + 420 + (allCanonicalRowSpecs a d).length * perSrc) ≤
      gfNumRowsBound a d *
      (80 * (1 + 2 * K + a + 1 + 2 * K * K) + 100 * K + 420 + gfNumRowsBound a d * perSrc) :=
    Nat.mul_le_mul hnr (by wr_omega)
  dsimp only [K, perSrc] at h2 ⊢
  wr_omega

/-- Elementary closed-form `Primrec` upper bound on `findRealizingGraphBumpCost a d B`. -/
def findRealizingGraphCostPolyBound (a d B : ℕ) : ℕ :=
  let K := a + d
  let rowCostMax :=
    80 * gfRowTblBound a d + 100 * K + 200 +
    (20 * a + 50 * (K + a + 2) + 60 * K + 100 + 20 * B +
      (K + 1) ^ B * (assignIsModelCost a B K (K * K) + gfOdomNextCost B + 50) + 250) + 80
  let chk := 60 * (a * a) + 35 * a + gfNumRowsBound a d * rowCostMax + 250
  (B + 1 - a) * (gfFillPairsCost B + 20 * (B * B) +
    2 ^ (B * B) * (100 * (B * B) + 100 + chk + 110 * (B * B) + 120 + gfOdomNextCost (B * B) + 120) + 180) +
    250 + (B + 1 - a) * 120 + 120

theorem findRealizingGraphBumpCost_le_poly (a d B : ℕ) :
    findRealizingGraphBumpCost a d B ≤ findRealizingGraphCostPolyBound a d B := by
  unfold findRealizingGraphBumpCost findRealizingGraphCost findRealizingGraphCostPolyBound
    checkGraphMatchesCost
  dsimp only
  have hnr := allCanonicalRowSpecs_length_le_bound a d
  have hrt := rowTable_length_le_bound a d
  gcongr

/-- Elementary closed-form `Primrec` upper bound on the `G`-independent part of `realizeFromSrcCost`. -/
def realizeCostBound (a d B : ℕ) : ℕ :=
  gfGenRowTableCost a d + (17 * (a * a) + 10) + 10 + initXIdxCost a + 45 + 90 +
  extractFolioVecCostPolyBound a d + 17 * gfNumRowsBound a d + 10 +
  findRealizingGraphCostPolyBound a d B + 500

theorem realizeFromSrcCost_le_bound_rows {J : Graph} {X : List ℕ} {hnd : X.Nodup} {d B gn gm : ℕ}
    {rows : List ConcreteRow} (hfr : IsFolioRows J X hnd d rows) :
    realizeFromSrcCost X.length d B gn gm (.inl (.inl rows)) ≤
      realizeCostBound X.length d B + 90 * (gn + gm) := by
  have hext := le_trans (extractFolioVecCost_le_bound_rows hfr) (extractFolioVecCostBound_le_poly X.length d)
  have hfind := findRealizingGraphBumpCost_le_poly X.length d B
  unfold realizeFromSrcCost realizeCostBound buildNamedAdjMatCost buildNamedAdjEdgesCost
  dsimp only
  wr_omega

theorem realizeFromSrcCost_le_bound_generic (a d B gn gm : ℕ) :
    realizeFromSrcCost a d B gn gm (.inr ()) ≤
      realizeCostBound a d B + 90 * (gn + gm) := by
  have hnr := allCanonicalRowSpecs_length_le_bound a d
  have hfind := findRealizingGraphBumpCost_le_poly a d B
  unfold realizeFromSrcCost realizeCostBound buildNamedAdjMatCost buildNamedAdjEdgesCost
  dsimp only
  wr_omega

/-- Helper: `Primrec` combinator for `realizeSpaceBound`. -/
theorem primrec_realizeSpaceBound :
    Primrec (fun q : ℕ × ℕ × ℕ => realizeSpaceBound q.1 q.2.1 q.2.2) := by
  have ha : Primrec (fun q : ℕ × ℕ × ℕ => q.1) := Primrec.fst
  have hd : Primrec (fun q : ℕ × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hB : Primrec (fun q : ℕ × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have hA : ∀ {f g : ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec (fun q => f q + g q) :=
    fun hf hg => Primrec.nat_add.comp hf hg
  have hM : ∀ {f g : ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec (fun q => f q * g q) :=
    fun hf hg => Primrec.nat_mul.comp hf hg
  have hc : ∀ n : ℕ, Primrec (fun _ : ℕ × ℕ × ℕ => n) := fun n => Primrec.const n
  have hK : Primrec (fun q : ℕ × ℕ × ℕ => q.1 + q.2.1) := hA ha hd
  have hK2 : Primrec (fun q : ℕ × ℕ × ℕ => (q.1 + q.2.1) * (q.1 + q.2.1)) := hM hK hK
  have ha2 : Primrec (fun q : ℕ × ℕ × ℕ => q.1 * q.1) := hM ha ha
  have hB2 : Primrec (fun q : ℕ × ℕ × ℕ => q.2.2 * q.2.2) := hM hB hB
  have hnr : Primrec (fun q : ℕ × ℕ × ℕ => gfNumRowsBound q.1 q.2.1) :=
    primrec_gfNumRowsBound.comp ha hd
  have hrt : Primrec (fun q : ℕ × ℕ × ℕ => gfRowTblBound q.1 q.2.1) :=
    primrec_gfRowTblBound.comp ha hd
  have hgen : Primrec (fun q : ℕ × ℕ × ℕ => gfRowGenScratch q.1 q.2.1) := by
    unfold gfRowGenScratch; dsimp only
    exact hA (hA (hA (hA (hA ha (hA (hM (hc 2) hK) (hc 2))) hK2) hK2) hK2) (hc 2)
  have hmb : Primrec (fun q : ℕ × ℕ × ℕ => maxRowBufLen q.1 q.2.1) := by
    unfold maxRowBufLen; dsimp only
    exact hA (hA (hA (hA (hc 2) (hM (hc 2) hK2)) (hc 1)) (hM (hc 2) hK)) ha
  have hri : Primrec (fun q : ℕ × ℕ × ℕ => rowIsoScratch q.1 (q.1 + q.2.1)) := by
    unfold rowIsoScratch
    exact hA (hA (hA hK2 hK2) ha) ha
  have hext : Primrec (fun q : ℕ × ℕ × ℕ => extractFolioVecScratch q.1 q.2.1) := by
    unfold extractFolioVecScratch; dsimp only
    exact hA (hA (hA (hA (hA (hA (hc 2) (hM (hM (hc 2) hK) hK)) (hc 1)) (hM (hc 2) hK)) ha) hri) hK
  have hrhm : Primrec (fun q : ℕ × ℕ × ℕ => rowHasModelScratch q.1 q.2.2) := by
    unfold rowHasModelScratch
    exact hA (hA (hA ha hB) hB) hB
  have hros : Primrec (fun q : ℕ × ℕ × ℕ => realizeOrderScratch q.1 q.2.1 q.2.2) := by
    unfold realizeOrderScratch
    exact hA (hA (hA (hA (hA hB2 hB2) hB2) hB2) hmb) hrhm
  have hrb : Primrec (fun q : ℕ × ℕ × ℕ => realizeBumpSpace q.1 q.2.1 q.2.2) := by
    unfold realizeBumpSpace
    exact hA (hA (hc 2) (hM (hc 2) hB2)) hros
  unfold realizeSpaceBound
  exact hA (hA (hA (hA (hA (hA (hc 5) ha2) hgen) hrt) hnr) hext) hrb

/-- Helper: `Primrec` combinator for `realizeCostBound`. -/
theorem primrec_realizeCostBound :
    Primrec (fun q : ℕ × ℕ × ℕ => realizeCostBound q.1 q.2.1 q.2.2) := by
  have ha : Primrec (fun q : ℕ × ℕ × ℕ => q.1) := Primrec.fst
  have hd : Primrec (fun q : ℕ × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hB : Primrec (fun q : ℕ × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have hA : ∀ {f g : ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec (fun q => f q + g q) :=
    fun hf hg => Primrec.nat_add.comp hf hg
  have hS : ∀ {f g : ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec (fun q => f q - g q) :=
    fun hf hg => Primrec.nat_sub.comp hf hg
  have hM : ∀ {f g : ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec (fun q => f q * g q) :=
    fun hf hg => Primrec.nat_mul.comp hf hg
  have hP : ∀ {f g : ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec (fun q => f q ^ g q) :=
    fun hf hg => primrec_nat_pow.comp hf hg
  have hc : ∀ n : ℕ, Primrec (fun _ : ℕ × ℕ × ℕ => n) := fun n => Primrec.const n
  have hK : Primrec (fun q : ℕ × ℕ × ℕ => q.1 + q.2.1) := hA ha hd
  have hK2 : Primrec (fun q : ℕ × ℕ × ℕ => (q.1 + q.2.1) * (q.1 + q.2.1)) := hM hK hK
  have ha2 : Primrec (fun q : ℕ × ℕ × ℕ => q.1 * q.1) := hM ha ha
  have hB2 : Primrec (fun q : ℕ × ℕ × ℕ => q.2.2 * q.2.2) := hM hB hB
  have hnr : Primrec (fun q : ℕ × ℕ × ℕ => gfNumRowsBound q.1 q.2.1) :=
    primrec_gfNumRowsBound.comp ha hd
  have hrt : Primrec (fun q : ℕ × ℕ × ℕ => gfRowTblBound q.1 q.2.1) :=
    primrec_gfRowTblBound.comp ha hd
  have hgen : Primrec (fun q : ℕ × ℕ × ℕ => gfGenRowTableCost q.1 q.2.1) :=
    primrec_gfGenRowTableCost.comp ha hd
  have hinit : Primrec (fun q : ℕ × ℕ × ℕ => initXIdxCost q.1) := by
    unfold initXIdxCost; exact hA (hM (hc 45) ha) (hc 35)
  have hskip : Primrec (fun q : ℕ × ℕ × ℕ => rmSkipEncListsCost (q.1 + q.2.1)) := by
    unfold rmSkipEncListsCost; exact hA (hM (hc 35) hK) (hc 60)
  have hodoK : Primrec (fun q : ℕ × ℕ × ℕ => gfOdomNextCost (q.1 + q.2.1)) := by
    unfold gfOdomNextCost; exact hA (hM (hc 70) hK) (hc 70)
  have hodoB : Primrec (fun q : ℕ × ℕ × ℕ => gfOdomNextCost q.2.2) := by
    unfold gfOdomNextCost; exact hA (hM (hc 70) hB) (hc 70)
  have hodoB2 : Primrec (fun q : ℕ × ℕ × ℕ => gfOdomNextCost (q.2.2 * q.2.2)) := by
    unfold gfOdomNextCost; exact hA (hM (hc 70) hB2) (hc 70)
  have hisop : Primrec (fun q : ℕ × ℕ × ℕ => isRowIsoPermCost q.1 (q.1 + q.2.1)) := by
    unfold isRowIsoPermCost
    exact hA (hA (hA (hM (hc 160) hK2) (hM (hc 80) hK)) (hM (hc 60) ha)) (hc 150)
  have hextP : Primrec (fun q : ℕ × ℕ × ℕ => extractFolioVecCostPolyBound q.1 q.2.1) := by
    unfold extractFolioVecCostPolyBound; dsimp only
    have hKpow : Primrec (fun q : ℕ × ℕ × ℕ => (q.1 + q.2.1) ^ (q.1 + q.2.1)) := hP hK hK
    have hp1 := hM (hA (hA (hM (hc 20) hK2) (hM (hc 80) hK2)) (hc 100)) (hc 2)
    have hp2 := hM (hA (hA (hA (hM (hc 20) ha) (hM (hc 50) (hA (hA hK ha) (hc 2)))) (hM (hc 60) hK)) (hc 100)) (hc 2)
    have hp3 := hA (hA (hA (hA (hA hp1 hp2) (hM (hc 20) hK)) (hM hKpow (hA (hA hisop hodoK) (hc 50))))
      (hM (hc 3) hskip)) (hc 500)
    have hper := hA (hA (hA (hM (hc 80) (hA (hA (hA (hA (hc 1) (hM (hc 2) hK)) ha) (hc 1)) (hM (hM (hc 2) hK) hK)))
      (hM (hc 100) hK)) (hc 420)) (hM hnr hp3)
    exact hA (hM hnr hper) (hc 200)
  have hbc : Primrec (fun q : ℕ × ℕ × ℕ => branchConnCost q.2.2) := by
    unfold branchConnCost
    exact hA (hA (hA (hM (hM (hM (hc 65) hB) hB) hB) (hM (hM (hc 100) hB) hB)) (hM (hc 130) hB)) (hc 300)
  have haim : Primrec (fun q : ℕ × ℕ × ℕ => assignIsModelCost q.1 q.2.2 (q.1 + q.2.1) ((q.1 + q.2.1) * (q.1 + q.2.1))) := by
    unfold assignIsModelCost
    exact hA (hA (hA (hM (hc 60) ha) (hM hK (hA hbc (hc 40))))
      (hM hK2 (hA (hA (hM (hM (hc 60) hB) hB) (hM (hc 50) hB)) (hc 90)))) (hc 200)
  have hfp : Primrec (fun q : ℕ × ℕ × ℕ => gfFillPairsCost q.2.2) := by
    unfold gfFillPairsCost
    exact hA (hA (hM (hM (hc 40) hB) hB) (hM (hc 35) hB)) (hc 80)
  have hfindP : Primrec (fun q : ℕ × ℕ × ℕ => findRealizingGraphCostPolyBound q.1 q.2.1 q.2.2) := by
    unfold findRealizingGraphCostPolyBound; dsimp only
    have hK1B : Primrec (fun q : ℕ × ℕ × ℕ => (q.1 + q.2.1 + 1) ^ q.2.2) := hP (hA hK (hc 1)) hB
    have hrcm1 := hA (hA (hM (hc 80) hrt) (hM (hc 100) hK)) (hc 200)
    have hrcm2 := hA (hA (hA (hA (hA (hA (hM (hc 20) ha) (hM (hc 50) (hA (hA hK ha) (hc 2))))
      (hM (hc 60) hK)) (hc 100)) (hM (hc 20) hB)) (hM hK1B (hA (hA haim hodoB) (hc 50)))) (hc 250)
    have hrcm := hA (hA hrcm1 hrcm2) (hc 80)
    have hchk := hA (hA (hA (hM (hc 60) ha2) (hM (hc 35) ha)) (hM hnr hrcm)) (hc 250)
    have h2B2 : Primrec (fun q : ℕ × ℕ × ℕ => 2 ^ (q.2.2 * q.2.2)) := hP (hc 2) hB2
    have hstep := hA (hA (hA hfp (hM (hc 20) hB2))
      (hM h2B2 (hA (hA (hA (hA (hA (hA (hM (hc 100) hB2) (hc 100)) hchk)
        (hM (hc 110) hB2)) (hc 120)) hodoB2) (hc 120)))) (hc 180)
    have hdiff : Primrec (fun q : ℕ × ℕ × ℕ => q.2.2 + 1 - q.1) := hS (hA hB (hc 1)) ha
    exact hA (hA (hA (hM hdiff hstep) (hc 250)) (hM hdiff (hc 120))) (hc 120)
  unfold realizeCostBound
  have h1 := hA (hA (hA (hA (hA hgen (hA (hM (hc 17) ha2) (hc 10))) (hc 10)) hinit) (hc 45)) (hc 90)
  have h2 := hA (hA (hA (hA h1 hextP) (hM (hc 17) hnr)) (hc 10)) hfindP
  exact hA h2 (hc 500)

/-- Upper bound on `h` passed to `RowsOrCliqueContract.valEntry` at arity `a`. -/
def rmValHMax (m : ℕ → ℕ) (a : ℕ) : ℕ :=
  max (rmValMaxBound m a + 1) (max 2 (3 * a * a))

/-- Linear size-scale factor for `J.size ≤ rmValJScale m a * (G.size + 1)`. -/
def rmValJScale (m : ℕ → ℕ) (a : ℕ) : ℕ :=
  let M := rmValMaxBound m a
  M * M + M + 1

/-- Pure computable linear-in-`(G.size + 1)` local overhead constant for one value-mode level `a`. -/
def rmValLocalLinConst (m T_m tLb : ℕ → ℕ) (a : ℕ) : ℕ :=
  let M := rmValMaxBound m a
  let ma := m a
  rmValSumBoundCost T_m a + tLb a +
  realizeSpaceBound a 0 ma + realizeCostBound a 0 ma +
  gfNumRowsBound a 0 + 2 ^ (a * a) + gfRowTblBound a 0 + maxRowBufLen a 0 +
  200 * (M * M) + 200 * M + 20 * (ma * ma) + 20 * ma + 500 * (a * a) + 500 * a + 20000

private lemma computable_realizeSpaceBound_at0 {m : ℕ → ℕ} (hm : Computable m) :
    Computable (fun a => realizeSpaceBound a 0 (m a)) := by
  have h0 : Computable (fun a : ℕ => (a, (0, m a))) :=
    (Computable.pair Computable.id (Computable.pair (Computable.const 0) hm)).of_eq fun _ => rfl
  exact (primrec_realizeSpaceBound.to_comp.comp h0).of_eq fun _ => rfl

private lemma computable_realizeCostBound_at0 {m : ℕ → ℕ} (hm : Computable m) :
    Computable (fun a => realizeCostBound a 0 (m a)) := by
  have h0 : Computable (fun a : ℕ => (a, (0, m a))) :=
    (Computable.pair Computable.id (Computable.pair (Computable.const 0) hm)).of_eq fun _ => rfl
  exact (primrec_realizeCostBound.to_comp.comp h0).of_eq fun _ => rfl

private lemma computable_rmValLocalLinConst_p1 {m T_m tLb : ℕ → ℕ}
    (hm : Computable m) (hTm : Computable T_m) (htLb : Computable tLb) :
    Computable (fun a => rmValSumBoundCost T_m a + tLb a +
      realizeSpaceBound a 0 (m a) + realizeCostBound a 0 (m a)) := by
  have h1 := Primrec.nat_add.to_comp.comp (computable_rmValSumBoundCost hTm) htLb
  have h2 := Primrec.nat_add.to_comp.comp h1 (computable_realizeSpaceBound_at0 hm)
  exact Primrec.nat_add.to_comp.comp h2 (computable_realizeCostBound_at0 hm)

private lemma computable_rmValLocalLinConst_p2 :
    Computable (fun a => gfNumRowsBound a 0 + 2 ^ (a * a) + gfRowTblBound a 0 + maxRowBufLen a 0) := by
  have ha2 : Computable (fun a : ℕ => a * a) := Primrec.nat_mul.to_comp.comp Computable.id Computable.id
  have hnr : Computable (fun a => gfNumRowsBound a 0) :=
    primrec_gfNumRowsBound.to_comp.comp Computable.id (Computable.const 0)
  have hpow : Computable (fun a : ℕ => 2 ^ (a * a)) :=
    primrec_nat_pow.to_comp.comp (Computable.const 2) ha2
  have hrt : Computable (fun a => gfRowTblBound a 0) :=
    primrec_gfRowTblBound.to_comp.comp Computable.id (Computable.const 0)
  have hmb : Computable (fun a => maxRowBufLen a 0) := by
    have h := Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp (Computable.const 2)
            (Primrec.nat_mul.to_comp.comp (Computable.const 2) ha2))
          (Computable.const 1))
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id))
      Computable.id
    exact h.of_eq fun a => by unfold maxRowBufLen; simp only [id_eq]; ring
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hnr hpow) hrt) hmb

private lemma computable_rmValLocalLinConst_p3 {m : ℕ → ℕ} (hm : Computable m) :
    Computable (fun a =>
      200 * (rmValMaxBound m a * rmValMaxBound m a) + 200 * rmValMaxBound m a +
      20 * (m a * m a) + 20 * m a + 500 * (a * a) + 500 * a + 20000) := by
  have hMB := computable_rmValMaxBound hm
  have hMB2 := Primrec.nat_mul.to_comp.comp hMB hMB
  have hm2 := Primrec.nat_mul.to_comp.comp hm hm
  have ha2 := Primrec.nat_mul.to_comp.comp Computable.id Computable.id
  have h1 := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 200) hMB2)
    (Primrec.nat_mul.to_comp.comp (Computable.const 200) hMB)
  have h2 := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp h1 (Primrec.nat_mul.to_comp.comp (Computable.const 20) hm2))
    (Primrec.nat_mul.to_comp.comp (Computable.const 20) hm)
  have h3 := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp h2 (Primrec.nat_mul.to_comp.comp (Computable.const 500) ha2))
    (Primrec.nat_mul.to_comp.comp (Computable.const 500) Computable.id)
  exact Primrec.nat_add.to_comp.comp h3 (Computable.const 20000)

theorem computable_rmValLocalLinConst {m T_m tLb : ℕ → ℕ}
    (hm : Computable m) (hTm : Computable T_m) (htLb : Computable tLb) :
    Computable (rmValLocalLinConst m T_m tLb) := by
  have h := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (computable_rmValLocalLinConst_p1 hm hTm htLb)
      computable_rmValLocalLinConst_p2)
    (computable_rmValLocalLinConst_p3 hm)
  exact h.of_eq fun a => by unfold rmValLocalLinConst; dsimp only; wr_omega

theorem computable_rmValHMax {m : ℕ → ℕ} (hm : Computable m) :
    Computable (fun q : ℕ × ℕ => rmValHMax m q.1) := by
  have hmax {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
      Computable (fun q => max (f q) (g q)) := by
    have heq : (fun q => max (f q) (g q)) = fun q => f q + (g q - f q) := by funext q; wr_omega
    rw [heq]; exact Primrec.nat_add.to_comp.comp hf (Primrec.nat_sub.to_comp.comp hg hf)
  unfold rmValHMax
  exact hmax
    (Primrec.nat_add.to_comp.comp ((computable_rmValMaxBound hm).comp Computable.fst) (Computable.const 1))
    (hmax (Computable.const 2)
      (Primrec.nat_mul.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 3) Computable.fst) Computable.fst))

theorem computable_rmValJScale {m : ℕ → ℕ} (hm : Computable m) :
    Computable (fun q : ℕ × ℕ => rmValJScale m q.1) := by
  unfold rmValJScale
  have hM : Computable (fun q : ℕ × ℕ => rmValMaxBound m q.1) :=
    (computable_rmValMaxBound hm).comp Computable.fst
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hM hM) hM)
    (Computable.const 1)

/-- Local non-recursive `AlmostLinear` witness for value mode at `(a, d)` and exponent index `k`. -/
def rmValBaseWitness (m T_m tLb : ℕ → ℕ) (C_roc : ℕ × ℕ × ℕ → ℕ → ℕ) (p : ℕ × ℕ) (k : ℕ) : ℕ :=
  2 * rmValLocalLinConst m T_m tLb p.1 +
    2 * rocSupWitness C_roc (fun q => rmValHMax m q.1) (fun q => rmValJScale m q.1) (p.1, 0) k

theorem computable₂_rmValBaseWitness {m T_m tLb : ℕ → ℕ} {C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hm : Computable m) (hTm : Computable T_m) (htLb : Computable tLb) (hC : Computable₂ C_roc) :
    Computable₂ (rmValBaseWitness m T_m tLb C_roc) := by
  unfold rmValBaseWitness
  have h1 : Computable₂ (fun (p : ℕ × ℕ) (_ : ℕ) => 2 * rmValLocalLinConst m T_m tLb p.1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      ((computable_rmValLocalLinConst hm hTm htLb).comp (Computable.fst.comp Computable.fst))
  have hroc := computable₂_rocSupWitness hC (computable_rmValHMax hm) (computable_rmValJScale hm)
  have h2 : Computable₂ (fun (p : ℕ × ℕ) (k : ℕ) =>
      2 * rocSupWitness C_roc (fun q => rmValHMax m q.1) (fun q => rmValJScale m q.1) (p.1, 0) k) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hroc.comp (Computable.pair (Computable.fst.comp Computable.fst) (Computable.const 0)) Computable.snd)
  exact Primrec.nat_add.to_comp.comp h1 h2

/-- Full recursive `AlmostLinear` budget for value mode (`rootedGraphSpec w m T_val`). -/
noncomputable def rmValRecBudget (m T_m tLb : ℕ → ℕ) (C_roc : ℕ × ℕ × ℕ → ℕ → ℕ) :
    ℕ × ℕ → ℕ → ℕ :=
  rmRecBudget (rmValBaseWitness m T_m tLb C_roc)

theorem almostLinear_rmValRecBudget {m T_m tLb : ℕ → ℕ} {C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hm : Computable m) (hTm : Computable T_m) (htLb : Computable tLb) (hC : Computable₂ C_roc) :
    AlmostLinear (rmValRecBudget m T_m tLb C_roc) :=
  almostLinear_rmRecBudget (computable₂_rmValBaseWitness hm hTm htLb hC)

/-- Monotonicity of `rmValRecBudget` in arity `a` at fixed detail `d`:
`a₁ ≤ a₂ → rmValRecBudget ... (a₁, d) N ≤ rmValRecBudget ... (a₂, d) N`. -/
theorem rmValRecBudget_mono_arity (m T_m tLb : ℕ → ℕ) (C_roc : ℕ × ℕ × ℕ → ℕ → ℕ)
    {a₁ a₂ d N : ℕ} (ha : a₁ ≤ a₂) :
    rmValRecBudget m T_m tLb C_roc (a₁, d) N ≤ rmValRecBudget m T_m tLb C_roc (a₂, d) N := by
  unfold rmValRecBudget rmRecBudget
  have hsc : rmScale a₁ ≤ rmScale a₂ := by
    induction ha with
    | refl => exact le_rfl
    | @step k _ ih =>
      have hk : rmScale (k + 1) = (2 * k + 6) * rmScale k := rfl
      rw [hk]; wr_nlinarith
  have h1 : alEnvNat (maxWitnessBelow (rmValBaseWitness m T_m tLb C_roc)) (a₁, d) (rmScale a₁ * (N + 1)) ≤
      alEnvNat (maxWitnessBelow (rmValBaseWitness m T_m tLb C_roc)) (a₂, d) (rmScale a₂ * (N + 1)) := by
    refine le_trans (alEnvNat_mono _ _ (Nat.mul_le_mul_right (N + 1) hsc)) ?_
    refine Nat.ceil_mono ?_
    change _ ≤ ⨅ k : ℕ, (maxWitnessBelow (rmValBaseWitness m T_m tLb C_roc) (a₂, d) k : ℝ) *
      ((rmScale a₂ * (N + 1) : ℕ) + (1 : ℝ)) ^ (1 + 1 / ((k : ℝ) + 1))
    apply le_ciInf; intro k
    refine le_trans (alSupEnv_le_term _ (a₁, d) (by positivity) k) ?_
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (maxWitnessBelow_mono _ ha)) (Real.rpow_nonneg (by positivity) _)
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right ha 1)) h1
  have h3 := Nat.mul_le_mul_right (N + 1) (Nat.mul_le_mul_left 8 hsc)
  dsimp only
  wr_omega

/-- Key recursive-step inequality for value mode (`a ≥ 1`):
for any `loc ≤ rmValLocalLinConst m T_m tLb a * (N + 1) + T_roc (h, a, 0) J_sz`
(with `h ≤ rmValHMax m a` and `J_sz ≤ rmValJScale m a * (N + 1)`) and any component sizes
`ss` with `ss.length ≤ N + 1` and `(ss.map (· + 1)).sum ≤ (a + 2) * (N + 1)`,
`loc + (ss.map (rmValSubBudget T_val a)).sum ≤ T_val (a, 0) N`! -/
theorem rmValRecBudget_step_ge {m T_m tLb : ℕ → ℕ} {T_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    {C_roc : ℕ × ℕ × ℕ → ℕ → ℕ}
    (hroc : ∀ p N k, (T_roc p N : ℝ) ≤ (C_roc p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    {a N h J_sz : ℕ} (ha : 1 ≤ a) (hh : h ≤ rmValHMax m a) (hJ : J_sz ≤ rmValJScale m a * (N + 1))
    (ss : List ℕ) (hlen : ss.length ≤ N + 1) (hsum : (ss.map (· + 1)).sum ≤ (a + 2) * (N + 1)) :
    let T_val := rmValRecBudget m T_m tLb C_roc
    rmValLocalLinConst m T_m tLb a * (N + 1) + T_roc (h, a, 0) J_sz +
      (ss.map (rmValSubBudget T_val a)).sum ≤ T_val (a, 0) N := by
  intro T_val
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by wr_omega⟩
  -- `rmValSubBudget T_val (a' + 1) sz ≤ T_val (a', 0) sz` by monotonicity in arity!
  have hsub_le : ∀ sz, rmValSubBudget T_val (a' + 1) sz ≤ T_val (a', 0) sz := fun sz => by
    unfold rmValSubBudget
    refine Finset.sup_le fun s hs => ?_
    exact rmValRecBudget_mono_arity m T_m tLb C_roc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  have hsum_sub : (ss.map (rmValSubBudget T_val (a' + 1))).sum ≤ (ss.map (T_val (a', 0))).sum :=
    List.sum_le_sum fun s _ => hsub_le s
  -- Define `T_loc (p, N) := if p = (a' + 1, 0) ∧ N = N then loc else 0` to apply `rmRecBudget_step`!
  let T_loc : ℕ × ℕ → ℕ → ℕ := fun p M =>
    if p = (a' + 1, 0) ∧ M = N then rmValLocalLinConst m T_m tLb (a' + 1) * (N + 1) + T_roc (h, a' + 1, 0) J_sz else 0
  have hT_loc_le : ∀ p M k, (T_loc p M : ℝ) ≤
      (rmValBaseWitness m T_m tLb C_roc p k : ℝ) * ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    intro p M k
    simp only [T_loc]
    split_ifs with hpM
    · rcases hpM with ⟨rfl, rfl⟩
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hbase : (1 : ℝ) ≤ (M : ℝ) + 2 := by wr_linarith
      have hexp : (1 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by
        have hk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        wr_linarith
      have h1 : (rmValLocalLinConst m T_m tLb (a' + 1) * (M + 1) : ℝ) ≤
          (2 * rmValLocalLinConst m T_m tLb (a' + 1) : ℝ) * ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
        have hr1 : ((M : ℝ) + 2) ≤ ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
          calc ((M : ℝ) + 2) = ((M : ℝ) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
              Real.rpow_le_rpow_of_exponent_le hbase hexp
        have hc0 : (0 : ℝ) ≤ (rmValLocalLinConst m T_m tLb (a' + 1) : ℝ) := Nat.cast_nonneg _
        wr_nlinarith
      have h2 := roc_le_rocSupWitness hroc (hMax := fun q => rmValHMax m q.1)
        (scale := fun q => rmValJScale m q.1) (a := a' + 1) (d := 0) hh hJ k
      have hr0 : (0 : ℝ) ≤ ((M : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) :=
        Real.rpow_nonneg (by wr_linarith) _
      unfold rmValBaseWitness
      push_cast
      wr_nlinarith
    · rw [Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (by wr_linarith [Nat.cast_nonneg (α := ℝ) M]) _)
  have hstep := rmRecBudget_step hT_loc_le a' 0 N ss hlen (by wr_omega)
  simp only [T_loc, and_self, ↓reduceIte] at hstep
  exact le_trans (Nat.add_le_add_left hsum_sub _) hstep

end MinorDecomp

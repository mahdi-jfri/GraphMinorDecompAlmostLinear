module

public import MinorDecomp.Lean.ML48Conv
public import MinorDecomp.Lean.ML48Out
public import MinorDecomp.Lean.DownWLRoot
public import MinorDecomp.Lean.UpWLSplitInv
import MinorDecomp.Wram.FastArithHook

/-!
# The input of `combineMain` from the input of Main Lemma 4.8

The stage spec `ml48Spec` and the spec `combineMainSpec` state the same input
in two ways. This file proves the conditions of `combineMainSpec` from those of `ml48Spec` and
the second forms `ml48TDs` of the records (`ML48Conv.lean`):

* `ml48_combinePre`: the conditions `CombineMainPre` on the store and the records;
* `ml48_treeAdj`: the lists of neighbours that `ml48One` builds are those of the tree;
* bounds on the sizes in terms of `tlSum`, the total size of the records.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState

/-! ## The lists of neighbours of the tree -/

lemma mem_ml48Sym {E : List (ℕ × ℕ)} {p : ℕ × ℕ} : p ∈ ml48Sym E ↔ p ∈ E ∨ (p.2, p.1) ∈ E := by
  simp only [ml48Sym, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using hq)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨(p.2, p.1), h, rfl⟩

/-- The lists of neighbours built from the tree edges in both directions are those of the tree
of `D`: they list each neighbour once. -/
theorem ml48_treeAdj {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G) :
    TreeAdj D (adjOf (ml48Sym D.treeEdges)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u _ v hv
    simp only [adjOf, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_ml48Sym] at hv
    obtain ⟨⟨a, b⟩, ⟨h | h, _⟩, rfl⟩ := hv
    · exact (hD.1 _ h).2.1
    · exact (hD.1 _ h).1
  · intro u v
    simp only [adjOf, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_ml48Sym,
      TreeDecomp.tree, Joins]
    constructor
    · rintro ⟨_, ⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨(u.1, v.1), ⟨Or.inl hmem, rfl⟩, rfl⟩
      · exact ⟨(u.1, v.1), ⟨Or.inr hmem, rfl⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hmem, rfl⟩, rfl⟩
      rcases hmem with h | h
      · have hb := hD.1 _ h
        exact ⟨fun heq => hb.2.2 (congrArg Fin.val heq), (u.1, v.1), h, Or.inl ⟨rfl, rfl⟩⟩
      · have hb := hD.1 _ h
        exact ⟨fun heq => hb.2.2 (congrArg Fin.val heq).symm, (v.1, u.1), h, Or.inr ⟨rfl, rfl⟩⟩
  · intro u _
    have hnd : D.treeEdges.Nodup := List.Nodup.of_map _ hD.2.1
    have hinj := List.inj_on_of_nodup_map hD.2.1
    have hsnd : ∀ (l : List (ℕ × ℕ)), l.Nodup →
        ((l.filter fun e => decide (e.1 = u)).map Prod.snd).Nodup := by
      intro l hl
      refine List.Nodup.map_on ?_ (hl.filter _)
      intro x hx y hy hxy
      simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy
    unfold adjOf ml48Sym
    rw [List.filter_append, List.map_append, List.nodup_append]
    refine ⟨hsnd _ hnd, hsnd _ (hnd.map Prod.swap_injective), ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at ha hb
    obtain ⟨⟨x1, x2⟩, ⟨hx, rfl⟩, rfl⟩ := ha
    obtain ⟨⟨y1, y2⟩, ⟨⟨⟨z1, z2⟩, hz, hzy⟩, hy1⟩, hy2⟩ := hb
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hzy
    obtain ⟨rfl, rfl⟩ := hzy
    simp only at hy1 hy2
    subst hy1 hy2
    have := hinj hx hz (by simp [Sym2.eq_swap])
    simp only [Prod.mk.injEq] at this
    exact (hD.1 _ hx).2.2 this.1

/-! ## The conditions of `combineMain` -/

/-- **The conditions of `combineMain`** hold for the second forms of the records, wherever they
are written. -/
theorem ml48_combinePre {G : HGraph ℕ ℕ} {PG : Graph} {k : ℕ} {S : SBDState}
    {tds : ℕ → TorsoLean} (h0 : ℕ) (hk : 1 ≤ k) (h3 : 3 ≤ G.edges.card)
    (hpre : ML48Pre G PG k S tds) : CombineMainPre G PG k S (ml48TDs S tds h0) := by
  obtain ⟨hN, hPGv, hn0, hverts, hadj, hcap, hVA, hS, hT⟩ := hpre
  have hV := hVA.1
  refine
    { hVA := hVA, hG_norm := hN, hPG_valid := hPGv, hPG_verts := hverts, hPG_adj := hadj,
      hPG_pos := hn0, hk := hk, hcapVG := hcap, hInt_ne := ?_,
      hInt_adh := fun x y hxy hx hy => (hS x y hxy hx hy).1,
      hInt_dwl := fun x y hxy hx hy => (hS x y hxy hx hy).2, hTorso := ?_ }
  · obtain ⟨x, hx, ha, hl⟩ := hV.exists_internal h3
    exact List.length_pos_of_mem ((mem_combineIntNums S).mpr ⟨hx, ha, hl⟩)
  · intro t ht
    obtain ⟨htn, ha, hl⟩ := (mem_combineIntNums S).mp ht
    have hint : S.IsIntNode t := ⟨ha, hl⟩
    have htc : t < S.capN := lt_of_lt_of_le htn hV.nodeNext_le
    have hdeg : 2 ≤ S.activeTree.degree ⟨t, htc, ha⟩ :=
      (hV.two_le_degree_iff ⟨t, htc, ha⟩).mpr hl
    have hok := hT ⟨t, htc, ha⟩ hdeg
    refine ⟨htc, ha, ?_⟩
    simp only [ml48TDs, ite_eq_left hint, ml48TD]
    exact ⟨hok.valid, hok.len, hok.image, hok.inj, hok.adj, hok.lean, ml48_treeAdj hok.lean.1⟩

/-- An internal node of the store, with the facts that `ml48One` needs on its record. -/
theorem ml48_recOk {G : HGraph ℕ ℕ} {PG : Graph} {k w : ℕ} {S : SBDState}
    {tds : ℕ → TorsoLean} (hpre : ML48Pre G PG k S tds)
    (hAd : ∀ t < S.capN, S.IsIntNode t → (tds t).AddrsOk w) :
    ∀ t < S.nodeNext, S.IsIntNode t → ML48RecOk w (tds t) := by
  obtain ⟨-, -, -, -, -, -, hVA, -, hT⟩ := hpre
  have hV := hVA.1
  intro t htn hint
  have htc : t < S.capN := lt_of_lt_of_le htn hV.nodeNext_le
  have hok := hT ⟨t, htc, hint.1⟩ ((hV.two_le_degree_iff ⟨t, htc, hint.1⟩).mpr hint.2)
  refine ⟨hok.len, fun e he => ?_, hAd t htc hint⟩
  have := hok.lean.1.1 e he
  exact ⟨this.1, this.2.1⟩

/-! ## Sizes -/

lemma ml48Area_le (T : TorsoLean) : ml48Area T ≤ 4 * T.size := by
  have := ml48_encode_length T.D
  unfold ml48Area TorsoLean.size; wr_omega

lemma ml48Sum_le (S : SBDState) (tds : ℕ → TorsoLean) (m : ℕ) :
    ml48Sum S tds m ≤ 4 * tlSum S tds m := by
  induction m with
  | zero => simp [ml48Sum, tlSum]
  | succ m ih =>
    rw [ml48Sum, tlSum]
    by_cases h : S.IsIntNode m
    · rw [ite_eq_left h, ite_eq_left h]; have := ml48Area_le (tds m); wr_omega
    · rw [ite_eq_right h, ite_eq_right h]; wr_omega

lemma tlSum_mono (S : SBDState) (tds : ℕ → TorsoLean) {a b : ℕ} (h : a ≤ b) :
    tlSum S tds a ≤ tlSum S tds b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]
  | succ b ih =>
    rcases Nat.le_succ_iff_eq_or_le.mp h with rfl | h'
    · exact le_rfl
    · have := ih h'; rw [tlSum]; wr_omega

/-- A sum over the internal nodes of a measure of the second forms, bounded by the sizes of the
records. -/
lemma ml48_intSum_le (S : SBDState) (tds : ℕ → TorsoLean) (h0 : ℕ) (F : TorsoTDData → ℕ)
    (c : ℕ) (hF : ∀ T h, F (ml48TD T h) ≤ c * T.size) (m : ℕ) :
    combineIntSum S (fun t => F (ml48TDs S tds h0 t)) m ≤ c * tlSum S tds m := by
  induction m with
  | zero => simp [combineIntSum_zero, tlSum]
  | succ m ih =>
    rw [combineIntSum_succ, tlSum, Nat.mul_add]
    by_cases h : S.IsIntNode m
    · rw [ite_eq_left ((ml48_isInt S m).mpr h), ite_eq_left h]
      rw [show ml48TDs S tds h0 m = ml48TD (tds m) (h0 + ml48Sum S tds m) by
        rw [ml48TDs, ite_eq_left h]]
      have := hF (tds m) (h0 + ml48Sum S tds m)
      wr_omega
    · rw [ite_eq_right (fun h' => h ((ml48_isInt S m).mp h')), ite_eq_right h]
      wr_omega

lemma ml48_tdSize_le (T : TorsoLean) (h : ℕ) : (ml48TD T h).tdSize ≤ 1 * T.size := by
  have := ml48_encode_length T.D
  simp only [TorsoTDData.tdSize, ml48TD, TreeDecomp.k, TorsoLean.size]; wr_omega

lemma ml48_cliqNeed_le (T : TorsoLean) (h : ℕ) : (ml48TD T h).cliqNeed ≤ 2 * T.size := by
  have := ml48_encode_length T.D
  simp only [TorsoTDData.cliqNeed, ml48TD, TreeDecomp.k, TorsoLean.size]; wr_omega

lemma ml48_k_le (T : TorsoLean) (h : ℕ) : (ml48TD T h).Dt.k ≤ 1 * T.size := by
  have := ml48_encode_length T.D
  simp only [ml48TD, TreeDecomp.k, TorsoLean.size]; wr_omega

lemma ml48_bw_le (T : TorsoLean) (h : ℕ) :
    start (cliqBags (ml48TD T h).Dt) (ml48TD T h).Dt.k ≤ 1 * T.size := by
  have := ml48_encode_length T.D
  simp only [ml48TD, TreeDecomp.k, TorsoLean.size]; wr_omega

lemma ml48_te_le (T : TorsoLean) (h : ℕ) : (ml48TD T h).Dt.treeEdges.length ≤ 1 * T.size := by
  have := ml48_encode_length T.D
  simp only [ml48TD, TorsoLean.size]; wr_omega

lemma ml48_intTE_le (S : SBDState) (m : ℕ) : (combineIntTENums S m).length ≤ m := by
  unfold combineIntTENums
  exact (List.length_filter_le _ _).trans (by simp)

lemma ml48_adh_le_cost (S : SBDState) (tds : ℕ → TorsoTDData) :
    40 * combineAdhBagWords S S.teNext ≤ combineMainCost S tds := by
  unfold combineMainCost; wr_omega

lemma ml48_length_slotWalk_le (nxt : List ℕ) (k cur : ℕ) : (slotWalk nxt k cur).length ≤ k := by
  induction k generalizing cur with
  | zero => simp [slotWalk]
  | succ k ih =>
    cases cur with
    | zero => simp [slotWalk]
    | succ c =>
      simp only [slotWalk, List.length_cons]
      have := ih (nxt.getD (c + 1) 0)
      wr_omega

/-- The adhesion of an active tree edge has at most `capA` vertices. -/
lemma ml48_teAdhLen_le {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) {te : ℕ}
    (hte : S.isActiveTE te) : S.teAdhLen.getD te 0 ≤ S.capA := by
  rw [← (hV.adh_sll te hte).2.1]
  exact ml48_length_slotWalk_le _ _ _

end MinorDecomp

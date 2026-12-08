module

public import MinorDecomp.Society.CompactAlgoMath
public import MinorDecomp.Society.CompactAlgoParts
public import MinorDecomp.Folio.LiftMath
public import MinorDecomp.Folio.CliqueGroupMath
public import MinorDecomp.Folio.Exchange
public import MinorDecomp.Folio.RecursionMath
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical Gluing Bridge for Lemma 14.1 (`GlueAlgoMath`)

Connects the linear-time component decomposition and compaction assembly of
`MinorDecomp/Society/CompactAlgoMath.lean` (`Wram.inducedGraph`, `Wram.IsCompOff`,
`bucketPieceGraph`, `compactGraph`) to:
1. **`ConcreteGlue G uList numC`** (`MinorDecomp/Folio/LiftMath.lean`), with explicit computable
   metadata arrays `glueVOwner`, `glueVLocal`, `glueESup`, `glueEOrigId` matching the Word-RAM
   construction in `GlueAlgo.lean`.
2. **Folio preservation (`folio_compactGraph_eq`)** via Lemma 14.2 (`lemma_14_2_folio`).
3. **Recursive piece-size sum bound (`pieceSizes_sum_le_compact`)** matching
   `RecursionMath.rmRecBudget_step`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Std

/-! ## Section 1: Pure metadata maps for `compactGraph` -/

/-- Cumulative edge offset of replacement piece `c` inside `(compactGraph C_R numC N embR H_rep).edges`. -/
def glueEdgeOff (C_R : Graph) (H_rep : ℕ → Graph) : ℕ → ℕ
  | 0 => C_R.m
  | c + 1 => glueEdgeOff C_R H_rep c + (H_rep c).m

theorem base_le_glueEdgeOff (C_R : Graph) (H_rep : ℕ → Graph) (c : ℕ) :
    C_R.m ≤ glueEdgeOff C_R H_rep c := by
  induction c with
  | zero => exact le_rfl
  | succ c ih => unfold glueEdgeOff; wr_omega

theorem glueEdgeOff_mono (C_R : Graph) (H_rep : ℕ → Graph) {a b : ℕ} (h : a ≤ b) :
    glueEdgeOff C_R H_rep a ≤ glueEdgeOff C_R H_rep b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => change glueEdgeOff C_R H_rep a ≤ glueEdgeOff C_R H_rep m + (H_rep m).m; wr_omega

theorem compactEdgesPrefix_length (C_R : Graph) (N : ℕ → List ℕ) (embR : ℕ → ℕ)
    (H_rep : ℕ → Graph) (k : ℕ) :
    (compactEdgesPrefix C_R N embR H_rep k).length = glueEdgeOff C_R H_rep k := by
  induction k with
  | zero => simp [compactEdgesPrefix, glueEdgeOff, Graph.m]
  | succ k ih =>
    simp only [compactEdgesPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append] at ih ⊢
    have hml : (mapRepEdges N embR k (privOff H_rep N C_R.n k) (H_rep k)).length = (H_rep k).m := by
      simp [mapRepEdges, Graph.m]
    rw [hml, glueEdgeOff]; wr_omega

theorem compactGraph_m (C_R : Graph) (numC : ℕ) (N : ℕ → List ℕ) (embR : ℕ → ℕ)
    (H_rep : ℕ → Graph) :
    (compactGraph C_R numC N embR H_rep).m = glueEdgeOff C_R H_rep numC :=
  compactEdgesPrefix_length C_R N embR H_rep numC

theorem compactGraph_edge_ctx {C_R : Graph} {numC : ℕ} {N : ℕ → List ℕ} {embR : ℕ → ℕ}
    {H_rep : ℕ → Graph} {eid : ℕ} (heid : eid < C_R.m) :
    (compactGraph C_R numC N embR H_rep).edges.getD eid (0, 0) = C_R.edges.getD eid (0, 0) := by
  simp only [compactGraph, compactEdgesPrefix]
  rw [List.getD_append _ _ _ _ heid]

theorem compactGraph_edge_piece {C_R : Graph} {numC : ℕ} {N : ℕ → List ℕ} {embR : ℕ → ℕ}
    {H_rep : ℕ → Graph} {c : ℕ} (hc : c < numC) {t : ℕ} (ht : t < (H_rep c).m) :
    (compactGraph C_R numC N embR H_rep).edges.getD (glueEdgeOff C_R H_rep c + t) (0, 0) =
      let e := (H_rep c).edges.getD t (0, 0)
      (mapRepVert N embR c (privOff H_rep N C_R.n c) e.1,
       mapRepVert N embR c (privOff H_rep N C_R.n c) e.2) := by
  have hrange : List.range numC = List.range c ++ c :: (List.range numC).drop (c + 1) := by
    have h1 : (List.range numC).take c = List.range c := by
      rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hc)]
    have h2 : (List.range numC).drop c = c :: (List.range numC).drop (c + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hc]), List.getElem_range]
    rw [← h1, ← h2, List.take_append_drop]
  have hsp : (compactGraph C_R numC N embR H_rep).edges =
      compactEdgesPrefix C_R N embR H_rep c ++
      (mapRepEdges N embR c (privOff H_rep N C_R.n c) (H_rep c) ++
        ((List.range numC).drop (c + 1)).flatMap fun i =>
          mapRepEdges N embR i (privOff H_rep N C_R.n i) (H_rep i)) := by
    simp only [compactGraph, compactEdgesPrefix]
    conv_lhs => rw [hrange]
    rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hpre_len := compactEdgesPrefix_length C_R N embR H_rep c
  rw [hsp, List.getD_append_right _ _ _ _ (by wr_omega), hpre_len, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by simp [mapRepEdges, Graph.m] at ht ⊢; exact ht)]
  simp only [mapRepEdges]
  have ht' : t < (H_rep c).edges.length := ht
  rw [List.getD_eq_getElem _ _ (by simp; exact ht'), List.getElem_map,
    ← List.getD_eq_getElem _ (0, 0) ht']

/-- Vertex owner array function for `compactGraph`: `0` on `[0, C_R.n)`, `c + 1` on
`[privOff c, privOff (c + 1))`. -/
def glueVOwner (C_R : Graph) (numC : ℕ) (N : ℕ → List ℕ) (H_rep : ℕ → Graph) (v : ℕ) : ℕ :=
  match (List.range numC).find? (fun c =>
      decide (privOff H_rep N C_R.n c ≤ v ∧ v < privOff H_rep N C_R.n (c + 1))) with
  | some c => c + 1
  | none => 0

/-- Local vertex index in `H_rep (vOwner v - 1)` for private vertices of `compactGraph`. -/
def glueVLocal (C_R : Graph) (numC : ℕ) (N : ℕ → List ℕ) (H_rep : ℕ → Graph) (v : ℕ) : ℕ :=
  match (List.range numC).find? (fun c =>
      decide (privOff H_rep N C_R.n c ≤ v ∧ v < privOff H_rep N C_R.n (c + 1))) with
  | some c => (N c).length + (v - privOff H_rep N C_R.n c)
  | none => 0

/-- Single-supplier edge map for `compactGraph`: `0` on `[0, C_R.m)`, `c + 1` on
`[glueEdgeOff c, glueEdgeOff (c + 1))`. -/
def glueESup (C_R : Graph) (numC : ℕ) (H_rep : ℕ → Graph) (eid : ℕ) : ℕ :=
  match (List.range numC).find? (fun c =>
      decide (glueEdgeOff C_R H_rep c ≤ eid ∧ eid < glueEdgeOff C_R H_rep (c + 1))) with
  | some c => c + 1
  | none => 0

theorem glueVOwner_ctx {C_R : Graph} {numC : ℕ} {N : ℕ → List ℕ} {H_rep : ℕ → Graph}
    {v : ℕ} (hv : v < C_R.n) :
    glueVOwner C_R numC N H_rep v = 0 := by
  unfold glueVOwner
  have hnone : (List.range numC).find? (fun c =>
      decide (privOff H_rep N C_R.n c ≤ v ∧ v < privOff H_rep N C_R.n (c + 1))) = none := by
    rw [List.find?_eq_none]
    intro c _
    have := base_le_privOff H_rep N C_R.n c
    simp; wr_omega
  rw [hnone]

theorem glueVOwner_priv {C_R : Graph} {numC : ℕ} {N : ℕ → List ℕ} {H_rep : ℕ → Graph}
    {c : ℕ} (hc : c < numC) {v : ℕ}
    (hv1 : privOff H_rep N C_R.n c ≤ v) (hv2 : v < privOff H_rep N C_R.n (c + 1)) :
    glueVOwner C_R numC N H_rep v = c + 1 ∧
    glueVLocal C_R numC N H_rep v = (N c).length + (v - privOff H_rep N C_R.n c) := by
  unfold glueVOwner glueVLocal
  cases hf : (List.range numC).find? (fun k =>
      decide (privOff H_rep N C_R.n k ≤ v ∧ v < privOff H_rep N C_R.n (k + 1))) with
  | none =>
    exfalso
    have h := List.find?_eq_none.mp hf c (List.mem_range.mpr hc)
    simp [hv1, hv2] at h
  | some k =>
    have hk_p : privOff H_rep N C_R.n k ≤ v ∧ v < privOff H_rep N C_R.n (k + 1) :=
      of_decide_eq_true (by simpa using List.find?_some hf)
    have hkc : k = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := privOff_mono H_rep N C_R.n (show k + 1 ≤ c by wr_omega); wr_omega
      · have := privOff_mono H_rep N C_R.n (show c + 1 ≤ k by wr_omega); wr_omega
    subst hkc
    exact ⟨rfl, rfl⟩

theorem exists_privInterval {C_R : Graph} {numC : ℕ} {N : ℕ → List ℕ} {H_rep : ℕ → Graph}
    {v : ℕ} (hv1 : C_R.n ≤ v) (hv2 : v < privOff H_rep N C_R.n numC) :
    ∃ c < numC, privOff H_rep N C_R.n c ≤ v ∧ v < privOff H_rep N C_R.n (c + 1) := by
  induction numC with
  | zero => simp [privOff] at hv2; wr_omega
  | succ m ih =>
    by_cases hvm : v < privOff H_rep N C_R.n m
    · obtain ⟨c, hc, h1, h2⟩ := ih hvm
      exact ⟨c, Nat.lt_succ_of_lt hc, h1, h2⟩
    · exact ⟨m, Nat.lt_succ_self m, by wr_omega, hv2⟩

theorem glueESup_ctx {C_R : Graph} {numC : ℕ} {H_rep : ℕ → Graph}
    {eid : ℕ} (heid : eid < C_R.m) :
    glueESup C_R numC H_rep eid = 0 := by
  unfold glueESup
  have hnone : (List.range numC).find? (fun c =>
      decide (glueEdgeOff C_R H_rep c ≤ eid ∧ eid < glueEdgeOff C_R H_rep (c + 1))) = none := by
    rw [List.find?_eq_none]
    intro c _
    have := base_le_glueEdgeOff C_R H_rep c
    simp; wr_omega
  rw [hnone]

theorem glueESup_piece {C_R : Graph} {numC : ℕ} {H_rep : ℕ → Graph}
    {c : ℕ} (hc : c < numC) {eid : ℕ}
    (h1 : glueEdgeOff C_R H_rep c ≤ eid) (h2 : eid < glueEdgeOff C_R H_rep (c + 1)) :
    glueESup C_R numC H_rep eid = c + 1 := by
  unfold glueESup
  cases hf : (List.range numC).find? (fun k =>
      decide (glueEdgeOff C_R H_rep k ≤ eid ∧ eid < glueEdgeOff C_R H_rep (k + 1))) with
  | none =>
    exfalso
    have h := List.find?_eq_none.mp hf c (List.mem_range.mpr hc)
    simp [h1, h2] at h
  | some k =>
    have hk_p : glueEdgeOff C_R H_rep k ≤ eid ∧ eid < glueEdgeOff C_R H_rep (k + 1) :=
      of_decide_eq_true (by simpa using List.find?_some hf)
    have hkc : k = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := glueEdgeOff_mono C_R H_rep (show k + 1 ≤ c by wr_omega); wr_omega
      · have := glueEdgeOff_mono C_R H_rep (show c + 1 ≤ k by wr_omega); wr_omega
    subst hkc; rfl

theorem exists_edgeInterval {C_R : Graph} {numC : ℕ} {H_rep : ℕ → Graph}
    {eid : ℕ} (h1 : C_R.m ≤ eid) (h2 : eid < glueEdgeOff C_R H_rep numC) :
    ∃ c < numC, glueEdgeOff C_R H_rep c ≤ eid ∧ eid < glueEdgeOff C_R H_rep (c + 1) := by
  induction numC with
  | zero => simp [glueEdgeOff] at h2; wr_omega
  | succ m ih =>
    by_cases hm : eid < glueEdgeOff C_R H_rep m
    · obtain ⟨c, hc, ha, hb⟩ := ih hm
      exact ⟨c, Nat.lt_succ_of_lt hc, ha, hb⟩
    · exact ⟨m, Nat.lt_succ_self m, by wr_omega, h2⟩

/-! ## Section 2: `ConcreteGlue` and `Assembly` from `compactGraph` -/

private lemma induced_embR_eq {G : Graph} {M : List ℕ} {R : Finset ℕ}
    (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ)) {v : ℕ} (hv : v ∈ R) :
    (embRListStep (Wram.inducedOrigV G M) G.n (Wram.inducedGraph G M).n).getD v 0 =
      Wram.subNewId (Wram.markPred M) v := by
  have hv_mem : v < G.n ∧ M.getD v 0 ≠ 0 := by
    have h := Set.ext_iff.mp hM_set v
    simpa [Wram.markSet, hM_len] using h.mpr hv
  have hP : Wram.markPred M v = true := decide_eq_true hv_mem.2
  have hidx_lt : Wram.subNewId (Wram.markPred M) v < (Wram.inducedGraph G M).n :=
    Wram.subNewId_lt hv_mem.1 hP
  have horig_eq : (Wram.inducedOrigV G M).getD (Wram.subNewId (Wram.markPred M) v) 0 = v :=
    Wram.subOrigV_getD_subNewId hv_mem.1 hP
  have hnd : (Wram.inducedOrigV G M).Nodup := Wram.subOrigV_nodup G.n (Wram.markPred M)
  have hlt : ∀ i < (Wram.inducedOrigV G M).length, (Wram.inducedOrigV G M).getD i 0 < G.n := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact (Wram.mem_subOrigV_iff.mp (List.getElem_mem hi)).1
  have hget := embRListStep_getD_of_nodup hnd hlt (r := (Wram.inducedGraph G M).n) le_rfl hidx_lt
  rwa [horig_eq] at hget

private lemma mem_inducedOrigV_iff_mem_R {G : Graph} {M : List ℕ} {R : Finset ℕ}
    (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ)) (v : ℕ) :
    v ∈ Wram.inducedOrigV G M ↔ v ∈ R := by
  rw [Wram.inducedOrigV, Wram.mem_subOrigV_iff]
  have h := Set.ext_iff.mp hM_set v
  simp only [Wram.markSet, Set.mem_ofPred_eq, Finset.mem_coe, hM_len, Wram.markPred,
    decide_eq_true_eq] at h ⊢
  exact h

/-- Build `ConcreteGlue G (Wram.inducedOrigV G M) numC` directly from `Wram.IsCompOff` and
`compactGraph`! -/
def concreteGlueOfCompact {G : Graph} (hG : G.IsValid)
    {M : List ℕ} {R : Finset ℕ} (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ))
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    {H_rep : ℕ → Graph}
    (hH_simp : ∀ c < numC, (H_rep c).IsSimple)
    (hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n) :
    ConcreteGlue G (Wram.inducedOrigV G M) numC := by
  let C_R := Wram.inducedGraph G M
  let uList := Wram.inducedOrigV G M
  let embR : ℕ → ℕ := fun v => (embRListStep uList G.n C_R.n).getD v 0
  let J := compactGraph C_R numC N embR H_rep
  have hCR_n : C_R.n = uList.length := rfl
  have hu_nd : uList.Nodup := Wram.subOrigV_nodup G.n (Wram.markPred M)
  have hu_lt : ∀ v ∈ uList, v < G.n := fun v hv => (Wram.mem_subOrigV_iff.mp hv).1
  have hemb_lt : ∀ v ∈ R, embR v < uList.length := fun v hv => by
    rw [show embR v = Wram.subNewId (Wram.markPred M) v from induced_embR_eq hM_len hM_set hv]
    have hv_mem := (Wram.mem_subOrigV_iff.mp ((mem_inducedOrigV_iff_mem_R hM_len hM_set v).mpr hv))
    exact Wram.subNewId_lt hv_mem.1 hv_mem.2
  have hu_emb : ∀ v ∈ R, uList.getD (embR v) 0 = v := fun v hv => by
    rw [show embR v = Wram.subNewId (Wram.markPred M) v from induced_embR_eq hM_len hM_set hv]
    have hv_mem := (Wram.mem_subOrigV_iff.mp ((mem_inducedOrigV_iff_mem_R hM_len hM_set v).mpr hv))
    exact Wram.subOrigV_getD_subNewId hv_mem.1 hv_mem.2
  have hemb_u : ∀ i < uList.length, embR (uList.getD i 0) = i := fun i hi => by
    have hvR : uList.getD i 0 ∈ R :=
      (mem_inducedOrigV_iff_mem_R hM_len hM_set _).mp (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    rw [show embR (uList.getD i 0) = Wram.subNewId (Wram.markPred M) (uList.getD i 0) from
      induced_embR_eq hM_len hM_set hvR]
    exact Wram.subNewId_subOrigV_getD hi
  have hNV_disj : ∀ c < numC, List.Disjoint (N c) (pieceVerts L G.n numC c) := fun c hc v hvN hvV => by
    have hvR : v ∈ R := ((hComp.2.2.2.2.2.2.2 c hc).2 v).mp hvN |>.2.1
    have hV := (mem_pieceVerts_iff L G.n numC hc).mp hvV
    have hnum_le := hComp.2.1
    rw [hComp.2.2.1 v hV.1 hvR] at hV; wr_omega
  have hNV_nd : ∀ c < numC, (N c ++ pieceVerts L G.n numC c).Nodup := fun c hc =>
    List.nodup_append.mpr ⟨(hComp.2.2.2.2.2.2.2 c hc).1, pieceVerts_nodup L G.n numC hc,
      fun a ha b hb hEq => hNV_disj c hc (hEq ▸ ha) hb⟩
  have hCR_valid : C_R.IsValid := Wram.subGraph_isValid hG (fun e hQ => by
    simp only [Wram.inducedEdgePred, Bool.and_eq_true] at hQ; exact hQ)
  have hports_nd : ∀ i : Fin numC, ((N i.1).map embR).Nodup := fun i => by
    refine List.Nodup.map_on ?_ (hComp.2.2.2.2.2.2.2 i.1 i.2).1
    intro x hx y hy hxy
    have hxR : x ∈ R := ((hComp.2.2.2.2.2.2.2 i.1 i.2).2 x).mp hx |>.2.1
    have hyR : y ∈ R := ((hComp.2.2.2.2.2.2.2 i.1 i.2).2 y).mp hy |>.2.1
    rw [← hu_emb x hxR, ← hu_emb y hyR, hxy]
  have hports_lt : ∀ i : Fin numC, ∀ p ∈ (N i.1).map embR, p < uList.length := fun i p hp => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact hemb_lt v (((hComp.2.2.2.2.2.2.2 i.1 i.2).2 v).mp hv).2.1
  have hrep_lt : ∀ (i : Fin numC) (w : ℕ), w < (H_rep i.1).n →
      mapRepVert N embR i.1 (privOff H_rep N C_R.n i.1) w < J.n := fun i w hw => by
    unfold mapRepVert
    split_ifs with hlt
    · have hvN : (N i.1).getD w 0 ∈ N i.1 := by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      have hvR : (N i.1).getD w 0 ∈ R := ((hComp.2.2.2.2.2.2.2 i.1 i.2).2 _).mp hvN |>.2.1
      exact lt_of_lt_of_le (hemb_lt _ hvR) (base_le_privOff H_rep N C_R.n numC)
    · have h1 : privOff H_rep N C_R.n i.1 + (w - (N i.1).length) < privOff H_rep N C_R.n (i.1 + 1) := by
        simp only [privOff]; wr_omega
      exact lt_of_lt_of_le h1 (privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt i.2))
  have hJ_valid : J.IsValid := by
    intro e he
    simp only [J, compactGraph, compactEdgesPrefix, List.mem_append, List.mem_flatMap, List.mem_range] at he
    rcases he with heCR | ⟨c, hc, heH⟩
    · have hlt := hCR_valid e heCR
      exact ⟨lt_of_lt_of_le hlt.1 (base_le_privOff H_rep N C_R.n numC),
        lt_of_lt_of_le hlt.2 (base_le_privOff H_rep N C_R.n numC)⟩
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp heH
      have hlt := (hH_simp c hc).1 e₀ he₀
      exact ⟨hrep_lt ⟨c, hc⟩ e₀.1 hlt.1, hrep_lt ⟨c, hc⟩ e₀.2 hlt.2⟩
  exact
    { hG := hG
      hu_nd := hu_nd
      hu_lt := hu_lt
      ports := fun i => (N i.1).map embR
      ports_nd := hports_nd
      ports_lt := hports_lt
      origPiece := fun i => bucketPieceGraph G L N numC i.1
      origPiece_valid := fun i => (bucketPieceGraph_priv_conn_and_adj hG hComp i.2).1
      origPiece_ge := fun i => by
        simp only [List.length_map]
        exact (bucketPieceGraph_priv_conn_and_adj hG hComp i.2).2.1
      origVert := fun i w => (N i.1 ++ pieceVerts L G.n numC i.1).getD w 0
      origVert_lt := fun i w hw => by
        have hw' : w < (N i.1 ++ pieceVerts L G.n numC i.1).length := by
          simpa [bucketPieceGraph] using hw
        rw [List.getD_eq_getElem _ _ hw']
        rcases List.mem_append.mp (List.getElem_mem hw') with h1 | h2
        · exact (((hComp.2.2.2.2.2.2.2 i.1 i.2).2 _).mp h1).1
        · exact ((mem_pieceVerts_iff L G.n numC i.2).mp h2).1
      origVert_inj := fun i u hu v hv hEq => by
        have hu' : u < (N i.1 ++ pieceVerts L G.n numC i.1).length := by simpa [bucketPieceGraph] using hu
        have hv' : v < (N i.1 ++ pieceVerts L G.n numC i.1).length := by simpa [bucketPieceGraph] using hv
        dsimp only at hEq
        rw [List.getD_eq_getElem _ _ hu', List.getD_eq_getElem _ _ hv'] at hEq
        exact (List.Nodup.getElem_inj_iff (hNV_nd i.1 i.2)).mp hEq
      origVert_port := fun i p hp => by
        have hp' : p < (N i.1).length := by simpa using hp
        rw [List.getD_append _ _ _ _ hp', List.getD_eq_getElem _ _ hp, List.getElem_map]
        have hvR : (N i.1)[p]'hp' ∈ R := ((hComp.2.2.2.2.2.2.2 i.1 i.2).2 _).mp (List.getElem_mem hp') |>.2.1
        rw [hu_emb _ hvR, List.getD_eq_getElem _ _ hp']
      origVert_priv := fun i w hw hge => by
        simp only [List.length_map] at hge
        have hw' : w < (N i.1 ++ pieceVerts L G.n numC i.1).length := by simpa [bucketPieceGraph] using hw
        rw [List.getD_append_right _ _ _ _ hge]
        have hmemV : (pieceVerts L G.n numC i.1).getD (w - (N i.1).length) 0 ∈ pieceVerts L G.n numC i.1 := by
          rw [List.getD_eq_getElem _ _ (by simp at hw'; wr_omega)]; exact List.getElem_mem _
        intro hmemU
        have hvR := (mem_inducedOrigV_iff_mem_R hM_len hM_set _).mp hmemU
        have hV := (mem_pieceVerts_iff L G.n numC i.2).mp hmemV
        have hnum_le := hComp.2.1
        rw [hComp.2.2.1 _ hV.1 hvR] at hV; wr_omega
      origVert_priv_disj := fun i j hne w₁ hw₁ hge₁ w₂ hw₂ hge₂ hEq => by
        simp only [List.length_map] at hge₁ hge₂
        have hw₁' : w₁ < (N i.1 ++ pieceVerts L G.n numC i.1).length := by simpa [bucketPieceGraph] using hw₁
        have hw₂' : w₂ < (N j.1 ++ pieceVerts L G.n numC j.1).length := by simpa [bucketPieceGraph] using hw₂
        rw [List.getD_append_right _ _ _ _ hge₁, List.getD_append_right _ _ _ _ hge₂] at hEq
        have hm1 : (pieceVerts L G.n numC i.1).getD (w₁ - (N i.1).length) 0 ∈ pieceVerts L G.n numC i.1 := by
          rw [List.getD_eq_getElem _ _ (by simp at hw₁'; wr_omega)]; exact List.getElem_mem _
        have hm2 : (pieceVerts L G.n numC j.1).getD (w₂ - (N j.1).length) 0 ∈ pieceVerts L G.n numC j.1 := by
          rw [List.getD_eq_getElem _ _ (by simp at hw₂'; wr_omega)]; exact List.getElem_mem _
        have hL1 := ((mem_pieceVerts_iff L G.n numC i.2).mp hm1).2
        have hL2 := ((mem_pieceVerts_iff L G.n numC j.2).mp hm2).2
        rw [hEq] at hL1
        exact hne (Fin.ext (hL1.symm.trans hL2))
      origEdge := fun i e => (pieceEdgeIds G L numC i.1).getD e 0
      origEdge_spec := fun i e he => by
        have he' : e < (pieceEdgeIds G L numC i.1).length := by
          simpa [bucketPieceGraph, Graph.m] using he
        have heid_mem : (pieceEdgeIds G L numC i.1).getD e 0 ∈ pieceEdgeIds G L numC i.1 := by
          rw [List.getD_eq_getElem _ _ he']; exact List.getElem_mem he'
        have hpe := (mem_pieceEdgeIds_iff G L numC i.2).mp heid_mem
        have hgm : (pieceEdgeIds G L numC i.1).getD e 0 < G.m := hpe.1
        refine ⟨hgm, ?_⟩
        -- The `e`-th edge of `bucketPieceGraph` is `(verts.idxOf u, verts.idxOf v)` where `(u, v) = G.edges[eid]`.
        wr_set eid := (pieceEdgeIds G L numC i.1).getD e 0
        wr_set verts := N i.1 ++ pieceVerts L G.n numC i.1
        have hedge_eq : (bucketPieceGraph G L N numC i.1).edges.getD e (0, 0) =
            (verts.idxOf (G.edges.getD eid (0, 0)).1, verts.idxOf (G.edges.getD eid (0, 0)).2) := by
          simp only [bucketPieceGraph, verts, eid]
          rw [List.getD_eq_getElem _ _ (by simp [he']), List.getElem_map, ← List.getD_eq_getElem _ 0 he']
        have hend_mem : (G.edges.getD eid (0, 0)).1 ∈ verts ∧ (G.edges.getD eid (0, 0)).2 ∈ verts := by
          have hmemG : G.edges.getD eid (0, 0) ∈ G.edges := by
            rw [List.getD_eq_getElem _ _ hgm]; exact List.getElem_mem hgm
          obtain ⟨hu_lt, hv_lt⟩ := hG _ hmemG
          have hown := hpe.2
          have hne_uv : (G.edges.getD eid (0, 0)).1 ≠ (G.edges.getD eid (0, 0)).2 ∨
              (G.edges.getD eid (0, 0)).1 = (G.edges.getD eid (0, 0)).2 := ne_or_eq _ _
          -- At least one endpoint has `L = i.1` (hence `∉ R` and in `pieceVerts`); the other is either
          -- in `R` (hence in `N i.1`) or `∉ R` with same `L = i.1` (hence in `pieceVerts`).
          have hcheck : ∀ a b, a < G.n → b < G.n →
              (a = (G.edges.getD eid (0, 0)).1 ∧ b = (G.edges.getD eid (0, 0)).2 ∨
               a = (G.edges.getD eid (0, 0)).2 ∧ b = (G.edges.getD eid (0, 0)).1) →
              L.getD a 0 = i.1 → a ∈ verts ∧ b ∈ verts := by
            intro a b ha hb hpair hLa
            have ha_notR : a ∉ R := fun hR => by
              have hnum_le := hComp.2.1; rw [hComp.2.2.1 a ha hR] at hLa; wr_omega
            have haV : a ∈ pieceVerts L G.n numC i.1 := (mem_pieceVerts_iff L G.n numC i.2).mpr ⟨ha, hLa⟩
            refine ⟨List.mem_append_right _ haV, ?_⟩
            by_cases hab : a = b
            · subst hab; exact List.mem_append_right _ haV
            · have hadj : G.adj.Adj a b := ⟨hab, G.edges.getD eid (0, 0), hmemG, hpair.imp (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩)⟩
              by_cases hbR : b ∈ R
              · exact List.mem_append_left _ (((hComp.2.2.2.2.2.2.2 i.1 i.2).2 b).mpr
                  ⟨hb, hbR, a, ha, ha_notR, hLa, hadj⟩)
              · have hadj_ind : (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ (R : Set ℕ)}).Adj ⟨a, ha, ha_notR⟩ ⟨b, hb, hbR⟩ := hadj
                have hLb : L.getD b 0 = i.1 :=
                  ((hComp.2.2.2.2.1 a ha ha_notR b hb hbR).mpr hadj_ind.reachable).symm.trans hLa
                exact List.mem_append_right _ ((mem_pieceVerts_iff L G.n numC i.2).mpr ⟨hb, hLb⟩)
          unfold edgeOwner at hown
          dsimp only at hown
          split_ifs at hown with h1 h2
          · exact hcheck _ _ hu_lt hv_lt (Or.inl ⟨rfl, rfl⟩) hown
          · have h := hcheck _ _ hv_lt hu_lt (Or.inr ⟨rfl, rfl⟩) hown; exact ⟨h.2, h.1⟩
          · wr_omega
        rw [hedge_eq, getD_idxOf_of_mem hend_mem.1, getD_idxOf_of_mem hend_mem.2]
        exact Or.inl ⟨rfl, rfl⟩
      repPiece := fun i => H_rep i.1
      repPiece_valid := fun i => (hH_simp i.1 i.2).1
      repPiece_ge := fun i => by simp only [List.length_map]; exact hH_ge i.1 i.2
      J := J
      J_valid := hJ_valid
      u_le_Jn := base_le_privOff H_rep N C_R.n numC
      repEmb := fun i w => mapRepVert N embR i.1 (privOff H_rep N C_R.n i.1) w
      repEmb_lt := hrep_lt
      repEmb_inj := fun i u hu v hv hEq => by
        dsimp only [mapRepVert] at hEq
        split_ifs at hEq with hu_lt hv_lt hv_lt
        · have huN : (N i.1).getD u 0 ∈ N i.1 := by rw [List.getD_eq_getElem _ _ hu_lt]; exact List.getElem_mem hu_lt
          have hvN : (N i.1).getD v 0 ∈ N i.1 := by rw [List.getD_eq_getElem _ _ hv_lt]; exact List.getElem_mem hv_lt
          have huR := ((hComp.2.2.2.2.2.2.2 i.1 i.2).2 _).mp huN |>.2.1
          have hvR := ((hComp.2.2.2.2.2.2.2 i.1 i.2).2 _).mp hvN |>.2.1
          have hNu_eq : (N i.1).getD u 0 = (N i.1).getD v 0 := by
            rw [← hu_emb _ huR, ← hu_emb _ hvR, hEq]
          rw [List.getD_eq_getElem _ _ hu_lt, List.getD_eq_getElem _ _ hv_lt] at hNu_eq
          exact (List.Nodup.getElem_inj_iff (hComp.2.2.2.2.2.2.2 i.1 i.2).1).mp hNu_eq
        · have huN : (N i.1).getD u 0 ∈ N i.1 := by rw [List.getD_eq_getElem _ _ hu_lt]; exact List.getElem_mem hu_lt
          have := hemb_lt _ (((hComp.2.2.2.2.2.2.2 i.1 i.2).2 _).mp huN).2.1
          have := base_le_privOff H_rep N C_R.n i.1
          wr_omega
        · have hvN : (N i.1).getD v 0 ∈ N i.1 := by rw [List.getD_eq_getElem _ _ hv_lt]; exact List.getElem_mem hv_lt
          have := hemb_lt _ (((hComp.2.2.2.2.2.2.2 i.1 i.2).2 _).mp hvN).2.1
          have := base_le_privOff H_rep N C_R.n i.1
          wr_omega
        · wr_omega
      repEmb_port := fun i p hp => by
        have hp' : p < (N i.1).length := by simpa using hp
        simp only [mapRepVert, hp', ↓reduceIte]
        rw [List.getD_eq_getElem _ _ hp, List.getElem_map, List.getD_eq_getElem _ _ hp']
      repEmb_priv := fun i w _ hge => by
        simp only [List.length_map] at hge
        have hnot : ¬ w < (N i.1).length := by wr_omega
        simp only [mapRepVert, hnot, ↓reduceIte]
        have := base_le_privOff H_rep N C_R.n i.1
        have hCR_eq : C_R.n = (Wram.inducedOrigV G M).length := hCR_n
        wr_omega
      repEmb_priv_disj := fun i j hne w₁ hw₁ hge₁ w₂ hw₂ hge₂ hEq => by
        simp only [List.length_map] at hge₁ hge₂
        have hn1 : ¬ w₁ < (N i.1).length := by wr_omega
        have hn2 : ¬ w₂ < (N j.1).length := by wr_omega
        simp only [mapRepVert, hn1, hn2, ↓reduceIte] at hEq
        have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have h1 : privOff H_rep N C_R.n i.1 + (w₁ - (N i.1).length) < privOff H_rep N C_R.n (i.1 + 1) := by
            simp only [privOff]; wr_omega
          have h2 := privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_eq_add_one] at h2; wr_omega
        · have h1 : privOff H_rep N C_R.n j.1 + (w₂ - (N j.1).length) < privOff H_rep N C_R.n (j.1 + 1) := by
            simp only [privOff]; wr_omega
          have h2 := privOff_mono H_rep N C_R.n (Nat.succ_le_of_lt hgt)
          rw [Nat.succ_eq_add_one] at h2; wr_omega
      vOwner := glueVOwner C_R numC N H_rep
      vLocal := glueVLocal C_R numC N H_rep
      vOwner_ctx := fun v hv => by
        constructor
        · intro h0; by_contra hge; push Not at hge
          obtain ⟨c, hc, h1, h2⟩ := exists_privInterval (C_R := C_R) (numC := numC) (N := N) (H_rep := H_rep) hge hv
          have := (glueVOwner_priv hc h1 h2).1; wr_omega
        · intro hlt; exact glueVOwner_ctx hlt
      vOwner_priv := fun v hv hge => by
        obtain ⟨c, hc, h1, h2⟩ := exists_privInterval (C_R := C_R) (numC := numC) (N := N) (H_rep := H_rep) hge hv
        obtain ⟨ho, hl⟩ := glueVOwner_priv hc h1 h2
        have hsub : glueVOwner C_R numC N H_rep v - 1 = c := by wr_omega
        refine ⟨by wr_omega, by wr_omega, ?_, ?_, ?_⟩
        · simp only [List.length_map, hl, hsub]; wr_omega
        · simp only [hl, hsub]; simp only [privOff] at h2; wr_omega
        · simp only [hl, hsub, mapRepVert]
          have hnot : ¬ (N c).length + (v - privOff H_rep N C_R.n c) < (N c).length := by wr_omega
          simp only [hnot, ↓reduceIte]; wr_omega
      eSup := glueESup C_R numC H_rep
      eOrigId := fun eid => (Wram.inducedOrigE G M).getD eid 0
      eSup_ctx := fun eid heid h0 => by
        have heid_lt : eid < C_R.m := by
          by_contra hge; push Not at hge
          rw [compactGraph_m] at heid
          obtain ⟨c, hc, h1, h2⟩ := exists_edgeInterval (C_R := C_R) (numC := numC) (H_rep := H_rep) hge heid
          have := glueESup_piece hc h1 h2; wr_omega
        rw [compactGraph_edge_ctx heid_lt]
        have hmem : C_R.edges.getD eid (0, 0) ∈ C_R.edges := by
          rw [List.getD_eq_getElem _ _ heid_lt]; exact List.getElem_mem heid_lt
        obtain ⟨h1, h2⟩ := hCR_valid _ hmem
        obtain ⟨hgm, hback⟩ := Wram.subGraph_edge_back hG (fun e hQ => by simp only [Wram.inducedEdgePred, Bool.and_eq_true] at hQ; exact hQ) heid_lt
        refine ⟨h1, h2, hgm, ?_⟩
        change Joins (G.edges.getD ((Wram.subOrigE G (Wram.inducedEdgePred M)).getD eid 0) (0, 0)) _ _
        rw [← hback]; exact Or.inl ⟨rfl, rfl⟩
      eSup_piece := fun eid heid hne => by
        have hge : C_R.m ≤ eid := by
          by_contra hlt; push Not at hlt
          exact hne (glueESup_ctx hlt)
        rw [compactGraph_m] at heid
        obtain ⟨c, hc, h1, h2⟩ := exists_edgeInterval (C_R := C_R) (numC := numC) (H_rep := H_rep) hge heid
        have hs := glueESup_piece hc h1 h2
        have hsub : glueESup C_R numC H_rep eid - 1 = c := by wr_omega
        wr_set t := eid - glueEdgeOff C_R H_rep c
        have ht_lt : t < (H_rep c).m := by simp only [glueEdgeOff] at h2; wr_omega
        have heid_eq : eid = glueEdgeOff C_R H_rep c + t := by wr_omega
        have hedge := compactGraph_edge_piece (C_R := C_R) (numC := numC) (N := N) (embR := embR) (H_rep := H_rep) hc ht_lt
        rw [← heid_eq] at hedge
        wr_set e0 := (H_rep c).edges.getD t (0, 0)
        have he0_mem : e0 ∈ (H_rep c).edges := by dsimp only [e0]; rw [List.getD_eq_getElem _ _ ht_lt]; exact List.getElem_mem ht_lt
        have he0_lt := (hH_simp c hc).1 e0 he0_mem
        have he0_ne := (hH_simp c hc).2.1 e0 he0_mem
        refine ⟨by wr_omega, by wr_omega, e0.1, by simp only [hsub]; exact he0_lt.1,
          e0.2, by simp only [hsub]; exact he0_lt.2, ?_, ?_, ?_⟩
        · simp only [hsub]; rw [hedge]
        · simp only [hsub]; rw [hedge]
        · simp only [hsub]; exact ⟨he0_ne, e0, he0_mem, Or.inl ⟨rfl, rfl⟩⟩ }

/-! ## Section 3: Shared assembly + isomorphism, folio preservation, and well-linked grouped clique -/

/-- Geometry-only shared assembly and isomorphism construction for `compactGraph`: produces an
assembly `G_asm` isomorphic to `G` (via `φ`) sharing context `C_R` with `J = compactGraph ...`,
with piece graphs `compPieceGraph G (N c) (pieceVerts L G.n numC c)` and `H_rep c` sharing
terminal vertex numbering onto `Finset.range (N c).length`. -/
theorem compactGraph_assemblies_geom {G : Graph} (hG : G.IsValid)
    {M : List ℕ} {R : Finset ℕ}
    (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ))
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    {H_rep : ℕ → Graph}
    (hH_simp : ∀ c < numC, (H_rep c).IsSimple)
    (hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n) :
    let C_R := Wram.inducedGraph G M
    let embR := fun v => (embRListStep (Wram.inducedOrigV G M) G.n C_R.n).getD v 0
    let J := compactGraph C_R numC N embR H_rep
    ∃ (hCR_valid : C_R.IsValid) (G_asm : Graph) (_hG_asm : G_asm.IsValid)
      (ports_reidx : Fin numC → Finset ℕ)
      (P_G_reidx P_J : ∀ c : Fin numC, Piece (ports_reidx c))
      (φ : ℕ → ℕ),
      Nonempty (Assembly G_asm (Context.ofGraph C_R hCR_valid) ports_reidx P_G_reidx) ∧
      Nonempty (Assembly J (Context.ofGraph C_R hCR_valid) ports_reidx P_J) ∧
      (∀ c : Fin numC, (P_G_reidx c).graph = compPieceGraph G (N c.1) (pieceVerts L G.n numC c.1)) ∧
      (∀ c : Fin numC, (P_J c).graph = H_rep c.1) ∧
      (∀ c : Fin numC, (P_J c).portVert = (P_G_reidx c).portVert) ∧
      (∀ c : Fin numC, (ports_reidx c).image (P_J c).portVert = Finset.range (N c.1).length) ∧
      (∀ v < G.n, φ v < G_asm.n) ∧
      (∀ v ∈ R, φ v = embR v) ∧
      Set.InjOn φ (Finset.range G.n) ∧
      (∀ w < G_asm.n, ∃ v < G.n, φ v = w) ∧
      (∀ u < G.n, ∀ v < G.n, G.adj.Adj u v ↔ G_asm.adj.Adj (φ u) (φ v)) := by
  intro C_R embR J
  wr_set uList := Wram.inducedOrigV G M
  have hCR_valid : C_R.IsValid := Wram.subGraph_isValid hG (fun e hQ => by simp only [Wram.inducedEdgePred, Bool.and_eq_true] at hQ; exact hQ)
  have hu_emb : ∀ v ∈ R, uList.getD (embR v) 0 = v := fun v hv => by
    rw [show embR v = Wram.subNewId (Wram.markPred M) v from induced_embR_eq hM_len hM_set hv]
    have hv_m := Wram.mem_subOrigV_iff.mp ((mem_inducedOrigV_iff_mem_R hM_len hM_set v).mpr hv)
    exact Wram.subOrigV_getD_subNewId hv_m.1 hv_m.2
  have hemb_lt : ∀ v ∈ R, embR v < C_R.n := fun v hv => by
    rw [show embR v = Wram.subNewId (Wram.markPred M) v from induced_embR_eq hM_len hM_set hv]
    have hv_m := Wram.mem_subOrigV_iff.mp ((mem_inducedOrigV_iff_mem_R hM_len hM_set v).mpr hv)
    exact Wram.subNewId_lt hv_m.1 hv_m.2
  have horig_mem : ∀ i < C_R.n, uList.getD i 0 ∈ R := fun i hi =>
    (mem_inducedOrigV_iff_mem_R hM_len hM_set _).mp (by
      have hi' : i < uList.length := hi
      rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi')
  have hemb_orig : ∀ i < C_R.n, embR (uList.getD i 0) = i := fun i hi => by
    rw [show embR (uList.getD i 0) = Wram.subNewId (Wram.markPred M) (uList.getD i 0) from
      induced_embR_eq hM_len hM_set (horig_mem i hi)]
    exact Wram.subNewId_subOrigV_getD hi
  have hR_sub : R ⊆ Finset.range G.n := fun v hv =>
    Finset.mem_range.mpr (Wram.mem_subOrigV_iff.mp ((mem_inducedOrigV_iff_mem_R hM_len hM_set v).mpr hv)).1
  have hCR_adj : ∀ u < C_R.n, ∀ v < C_R.n, C_R.adj.Adj u v ↔ G.adj.Adj (uList.getD u 0) (uList.getD v 0) :=
    fun u hu v hv => Wram.inducedGraph_adj_iff hG M hu hv
  -- Construct `A_orig` and `A_new` on the shared context `Context.ofGraph C_R`, reindexing `G` via `embR/origV`.
  let ports : Fin numC → Finset ℕ := fun c => (N c.1).toFinset
  have hports_sub : ∀ c : Fin numC, ports c ⊆ R := fun c v hv =>
    ((hComp.2.2.2.2.2.2.2 c.1 c.2).2 v).mp (List.mem_toFinset.mp hv) |>.2.1
  let Vc : Fin numC → List ℕ := fun c => pieceVerts L G.n numC c.1
  have hNV_disj : ∀ c : Fin numC, List.Disjoint (N c.1) (Vc c) := fun c v hvN hvV => by
    have hvR := ((hComp.2.2.2.2.2.2.2 c.1 c.2).2 v).mp hvN |>.2.1
    have hV := (mem_pieceVerts_iff L G.n numC c.2).mp hvV
    have hnum_le := hComp.2.1
    rw [hComp.2.2.1 v hV.1 hvR] at hV; wr_omega
  have hNV_nd : ∀ c : Fin numC, (N c.1 ++ Vc c).Nodup := fun c =>
    List.nodup_append.mpr ⟨(hComp.2.2.2.2.2.2.2 c.1 c.2).1, pieceVerts_nodup L G.n numC c.2,
      fun a ha b hb hEq => hNV_disj c (hEq ▸ ha) hb⟩
  let P_orig (c : Fin numC) : Piece (ports c) :=
    { graph := compPieceGraph G (N c.1) (Vc c)
      portVert := fun p => (N c.1 ++ Vc c).idxOf p
      valid := compPieceGraph_isValid
      portVert_lt := fun p hp => List.idxOf_lt_length_of_mem (List.mem_append_left _ (List.mem_toFinset.mp hp))
      portVert_inj := fun p₁ hp₁ p₂ hp₂ hEq => by
        have h1 : p₁ ∈ N c.1 ++ Vc c := List.mem_append_left _ (List.mem_toFinset.mp hp₁)
        have h2 : p₂ ∈ N c.1 ++ Vc c := List.mem_append_left _ (List.mem_toFinset.mp hp₂)
        rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem h1),
          ← List.getElem_idxOf (List.idxOf_lt_length_of_mem h2)]; simp [hEq] }
  let CG := concreteGlueOfCompact hG hM_len hM_set hComp hH_simp hH_ge
  -- Use `ConcreteGlue` directly on both sides? Even simpler: reindex `A_orig` via `origV/embR`!
  -- Actually, construct `A_G : Assembly G (inducedContext G R) ports P_orig` and lift via `reindexAssembly`!
  have hPorig_pv_lt : ∀ c : Fin numC, ∀ p ∈ ports c, (P_orig c).portVert p < (N c.1).length := fun c p hp => by
    have hpN : p ∈ N c.1 := List.mem_toFinset.mp hp
    change (N c.1 ++ Vc c).idxOf p < (N c.1).length
    rw [List.idxOf_append_of_mem hpN]; exact List.idxOf_lt_length_of_mem hpN
  have hPorig_idx : ∀ c : Fin numC, ∀ i < (N c.1).length,
      (N c.1).getD i 0 ∈ ports c ∧ (P_orig c).portVert ((N c.1).getD i 0) = i := fun c i hi => by
    have hiNV : i < (N c.1 ++ Vc c).length := by simp; wr_omega
    refine ⟨List.mem_toFinset.mpr (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi), ?_⟩
    change (N c.1 ++ Vc c).idxOf ((N c.1).getD i 0) = i
    rw [List.getD_eq_getElem _ _ hi, ← List.getElem_append_left (bs := Vc c) hi]
    exact List.Nodup.idxOf_getElem (hNV_nd c) i hiNV
  -- Reindexed pieces on `ports' c := (ports c).image embR ⊆ Finset.range C_R.n`.
  let P_G_reidx (c : Fin numC) : Piece ((ports c).image embR) :=
    reindexPiece (embR := embR) (origV := fun q => uList.getD q 0) (fun v hv => hu_emb v (hports_sub c hv)) (P_orig c)
  let P_J (c : Fin numC) : Piece ((ports c).image embR) :=
    { graph := H_rep c.1
      portVert := (P_G_reidx c).portVert
      valid := (hH_simp c.1 c.2).1
      portVert_lt := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        change (P_orig c).portVert (uList.getD (embR p) 0) < (H_rep c.1).n
        rw [hu_emb p (hports_sub c hp)]
        exact lt_of_lt_of_le (hPorig_pv_lt c p hp) (hH_ge c.1 c.2)
      portVert_inj := (P_G_reidx c).portVert_inj }
  have hrep_pv_range : ∀ c : Fin numC,
      ((ports c).image embR).image (P_J c).portVert = Finset.range (N c.1).length := fun c => by
    ext i; simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
      change (P_orig c).portVert (uList.getD (embR p) 0) < (N c.1).length
      rw [hu_emb p (hports_sub c hp)]; exact hPorig_pv_lt c p hp
    · intro hi
      obtain ⟨hp_mem, hp_pv⟩ := hPorig_idx c i hi
      refine ⟨embR ((N c.1).getD i 0), ⟨_, hp_mem, rfl⟩, ?_⟩
      change (P_orig c).portVert (uList.getD (embR _) 0) = i
      rw [hu_emb _ (hports_sub c hp_mem), hp_pv]
  let G_asm := assemble C_R (fun c => (ports c).image embR) P_G_reidx
  have hports_CR : ∀ c : Fin numC, (ports c).image embR ⊆ Finset.range C_R.n := fun c q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_range.mpr (hemb_lt p (hports_sub c hp))
  have A_asm := assemble_assembly hCR_valid (fun c => (ports c).image embR) P_G_reidx hports_CR
  have hCG_J : CG.J = J := rfl
  have hCG_rep : ∀ c : Fin numC, CG.repPiece c = H_rep c.1 := fun _ => rfl
  have hCG_ports : ∀ c : Fin numC, CG.ports c = (N c.1).map embR := fun _ => rfl
  have hCG_emb : ∀ c : Fin numC, ∀ w, CG.repEmb c w = mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) w := fun _ _ => rfl
  have A_J : Assembly J (Context.ofGraph C_R hCR_valid) (fun c => (ports c).image embR) P_J :=
    { ports_subset := hports_CR
      ctx_lt := fun v hv => lt_of_lt_of_le (Finset.mem_range.mp hv) (base_le_privOff H_rep N C_R.n numC)
      emb := fun c v => mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) v
      emb_lt := fun c v hv => hCG_J ▸ hCG_emb c v ▸ CG.repEmb_lt c v (by rw [hCG_rep]; exact hv)
      emb_inj := fun c u hu v hv hEq => CG.repEmb_inj c (by rw [Set.mem_Iio, hCG_rep]; exact hu)
        (by rw [Set.mem_Iio, hCG_rep]; exact hv) (by rwa [hCG_emb, hCG_emb])
      emb_port := fun c q hq => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hpv : (P_J c).portVert (embR p) = (P_orig c).portVert p := by
          change (P_orig c).portVert (uList.getD (embR p) 0) = _; rw [hu_emb p (hports_sub c hp)]
        rw [hpv]
        have hlt := hPorig_pv_lt c p hp
        dsimp only [mapRepVert]; simp only [hlt, ↓reduceIte]
        have hpN : p ∈ N c.1 := List.mem_toFinset.mp hp
        have hidx : (P_orig c).portVert p = (N c.1).idxOf p := by
          change (N c.1 ++ Vc c).idxOf p = (N c.1).idxOf p; exact List.idxOf_append_of_mem hpN
        rw [hidx, getD_idxOf_of_mem hpN]
      emb_mem_ctx := fun c v hv => by
        dsimp only [Context.ofGraph]; simp only [Finset.mem_range]
        have hiff := CG.repEmb_lt_uList_iff (i := c) (w := v) (by rw [hCG_rep]; exact hv)
        rw [hCG_emb, hCG_ports, List.length_map] at hiff
        change mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) v < uList.length ↔ _
        rw [hiff]
        constructor
        · intro hlt
          obtain ⟨hp, hpv⟩ := hPorig_idx c v hlt
          refine ⟨embR ((N c.1).getD v 0), Finset.mem_image.mpr ⟨_, hp, rfl⟩, ?_⟩
          change (P_orig c).portVert (uList.getD (embR _) 0) = v
          rw [hu_emb _ (hports_sub c hp), hpv]
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          change (P_orig c).portVert (uList.getD (embR p) 0) < (N c.1).length
          rw [hu_emb p (hports_sub c hp)]; exact hPorig_pv_lt c p hp
      private_disjoint := fun c₁ c₂ hne u hu v hv hEq => by
        dsimp only [Context.ofGraph]; simp only [Finset.mem_range]
        by_cases hu_lt : u < (N c₁.1).length
        · have hiff := CG.repEmb_lt_uList_iff (i := c₁) (w := u) (by rw [hCG_rep]; exact hu)
          rw [hCG_emb, hCG_ports, List.length_map] at hiff
          exact hiff.mpr hu_lt
        · by_cases hv_lt : v < (N c₂.1).length
          · rw [hEq]
            have hiff := CG.repEmb_lt_uList_iff (i := c₂) (w := v) (by rw [hCG_rep]; exact hv)
            rw [hCG_emb, hCG_ports, List.length_map] at hiff
            exact hiff.mpr hv_lt
          · exfalso
            exact CG.repEmb_priv_disj c₁ c₂ hne u (by rw [hCG_rep]; exact hu)
              (by rw [hCG_ports, List.length_map]; wr_omega)
              v (by rw [hCG_rep]; exact hv)
              (by rw [hCG_ports, List.length_map]; wr_omega) (by rwa [hCG_emb, hCG_emb])
      vert_cover := fun w hw => by
        by_cases hw_lt : w < C_R.n
        · exact Or.inl (Finset.mem_range.mpr hw_lt)
        · right
          obtain ⟨hi, _, _, hloc_lt, hrep⟩ := CG.vOwner_priv w (by rw [hCG_J]; exact hw) (by change C_R.n ≤ w; wr_omega)
          exact ⟨⟨CG.vOwner w - 1, hi⟩, CG.vLocal w, by dsimp only [P_J]; rw [← hCG_rep ⟨CG.vOwner w - 1, hi⟩]; exact hloc_lt, by rwa [← hCG_emb]⟩
      adj_iff := fun u v => by
        constructor
        · rintro ⟨hne, e, he, hjoin⟩
          simp only [J, compactGraph, compactEdgesPrefix, List.mem_append, List.mem_flatMap, List.mem_range] at he
          rcases he with heCR | ⟨c, hc, heH⟩
          · exact Or.inl ⟨hne, e, heCR, hjoin⟩
          · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp heH
            have hlt := (hH_simp c hc).1 e₀ he₀
            have hne₀ := (hH_simp c hc).2.1 e₀ he₀
            right
            rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨⟨c, hc⟩, e₀.1, hlt.1, e₀.2, hlt.2, ⟨hne₀, e₀, he₀, Or.inl ⟨rfl, rfl⟩⟩, h1, h2⟩
            · exact ⟨⟨c, hc⟩, e₀.2, hlt.2, e₀.1, hlt.1, ⟨hne₀.symm, e₀, he₀, Or.inr ⟨rfl, rfl⟩⟩, h2, h1⟩
        · rintro (hadjCR | ⟨c, a, ha, b, hb, hab, rfl, rfl⟩)
          · obtain ⟨hne, e, heCR, hjoin⟩ := hadjCR
            exact ⟨hne, e, List.mem_append_left _ heCR, hjoin⟩
          · obtain ⟨hne₀, e₀, he₀, hjoin⟩ := hab
            have hne_emb : mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) a ≠
                mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) b := fun hEq =>
              hne₀ (CG.repEmb_inj c (by rw [Set.mem_Iio, hCG_rep]; exact ha)
                (by rw [Set.mem_Iio, hCG_rep]; exact hb) (by rwa [hCG_emb, hCG_emb]))
            refine ⟨hne_emb, (mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) e₀.1,
                mapRepVert N embR c.1 (privOff H_rep N C_R.n c.1) e₀.2), ?_, ?_⟩
            · simp only [J, compactGraph, compactEdgesPrefix, List.mem_append, List.mem_flatMap,
                List.mem_range, mapRepEdges, List.mem_map]
              exact Or.inr ⟨c.1, c.2, e₀, he₀, rfl⟩
            · rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩ }
  -- Step 2: `G` is isomorphic to `G_asm` sending `v ∈ R` to `embR v` and `v ∉ R` to `A_asm.emb c (idxOf v)`.
  -- Construct the exact bijection `φ : V(G) → V(G_asm)`.
  let φ : ℕ → ℕ := fun v =>
    if v ∈ R then embR v
    else if hv : L.getD v 0 < numC then
      A_asm.emb ⟨L.getD v 0, hv⟩ ((N (L.getD v 0) ++ pieceVerts L G.n numC (L.getD v 0)).idxOf v)
    else 0
  have hφ_lt : ∀ v < G.n, φ v < G_asm.n := fun v hv => by
    dsimp only [φ]; split_ifs with hvR hLv
    · exact A_asm.ctx_lt _ (Finset.mem_range.mpr (hemb_lt v hvR))
    · have hvV : v ∈ pieceVerts L G.n numC (L.getD v 0) := (mem_pieceVerts_iff L G.n numC hLv).mpr ⟨hv, rfl⟩
      exact A_asm.emb_lt ⟨L.getD v 0, hLv⟩ _ (List.idxOf_lt_length_of_mem (List.mem_append_right _ hvV))
    · exact absurd (hComp.2.2.2.1 v hv hvR) hLv
  have hφ_R : ∀ v ∈ R, φ v = embR v := fun v hv => ite_eq_left_iff.mpr fun h => absurd hv h
  have hφ_notR : ∀ (v : ℕ) (hvR : v ∉ R) (hLv : L.getD v 0 < numC),
      φ v = A_asm.emb ⟨L.getD v 0, hLv⟩ ((N (L.getD v 0) ++ Vc ⟨L.getD v 0, hLv⟩).idxOf v) := fun v hvR hLv => by
    dsimp only [φ, Vc]; simp only [hvR, ↓reduceIte, hLv, ↓reduceDIte]
  have hemb_congr : ∀ {c₁ c₂ : Fin numC} (_h : c₁ = c₂) (v : ℕ),
      A_asm.emb c₁ ((N c₁.1 ++ Vc c₁).idxOf v) = A_asm.emb c₂ ((N c₂.1 ++ Vc c₂).idxOf v) := fun h _ => by subst h; rfl
  have hφ_inj : Set.InjOn φ (Finset.range G.n) := by
    intro u hu v hv hEq
    have hu_lt := Finset.mem_range.mp hu
    have hv_lt := Finset.mem_range.mp hv
    by_cases huR : u ∈ R <;> by_cases hvR : v ∈ R
    · rw [hφ_R u huR, hφ_R v hvR] at hEq
      rw [← hu_emb u huR, ← hu_emb v hvR, hEq]
    · have hLv := hComp.2.2.2.1 v hv_lt hvR
      let c : Fin numC := ⟨L.getD v 0, hLv⟩
      have hvV : v ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLv).mpr ⟨hv_lt, rfl⟩
      rw [hφ_R u huR, hφ_notR v hvR hLv] at hEq
      have hmem := (A_asm.emb_mem_ctx c _ (List.idxOf_lt_length_of_mem (List.mem_append_right _ hvV))).mp
        (by rw [← hEq]; exact Finset.mem_range.mpr (hemb_lt u huR))
      obtain ⟨q, hq, hidx_eq⟩ := hmem
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hpv_lt : (P_orig c).portVert p < (N c.1).length := hPorig_pv_lt c p hp
      have hidx_ge : (N c.1).length ≤ (N c.1 ++ Vc c).idxOf v := by
        rw [List.idxOf_append_of_notMem (fun h => hNV_disj c h hvV)]; wr_omega
      have hq_eq : (P_G_reidx c).portVert (embR p) = (P_orig c).portVert p := by
        change (P_orig c).portVert (uList.getD (embR p) 0) = _; rw [hu_emb p (hports_sub c hp)]
      change (P_G_reidx c).portVert (embR p) = (N c.1 ++ Vc c).idxOf v at hidx_eq
      wr_omega
    · have hLu := hComp.2.2.2.1 u hu_lt huR
      let c : Fin numC := ⟨L.getD u 0, hLu⟩
      have huV : u ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLu).mpr ⟨hu_lt, rfl⟩
      rw [hφ_R v hvR, hφ_notR u huR hLu] at hEq
      have hmem := (A_asm.emb_mem_ctx c _ (List.idxOf_lt_length_of_mem (List.mem_append_right _ huV))).mp
        (by rw [hEq]; exact Finset.mem_range.mpr (hemb_lt v hvR))
      obtain ⟨q, hq, hidx_eq⟩ := hmem
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hpv_lt : (P_orig c).portVert p < (N c.1).length := hPorig_pv_lt c p hp
      have hidx_ge : (N c.1).length ≤ (N c.1 ++ Vc c).idxOf u := by
        rw [List.idxOf_append_of_notMem (fun h => hNV_disj c h huV)]; wr_omega
      have hq_eq : (P_G_reidx c).portVert (embR p) = (P_orig c).portVert p := by
        change (P_orig c).portVert (uList.getD (embR p) 0) = _; rw [hu_emb p (hports_sub c hp)]
      change (P_G_reidx c).portVert (embR p) = (N c.1 ++ Vc c).idxOf u at hidx_eq
      wr_omega
    · have hLu := hComp.2.2.2.1 u hu_lt huR
      have hLv := hComp.2.2.2.1 v hv_lt hvR
      let cu : Fin numC := ⟨L.getD u 0, hLu⟩
      let cv : Fin numC := ⟨L.getD v 0, hLv⟩
      have huV : u ∈ Vc cu := (mem_pieceVerts_iff L G.n numC hLu).mpr ⟨hu_lt, rfl⟩
      have hvV : v ∈ Vc cv := (mem_pieceVerts_iff L G.n numC hLv).mpr ⟨hv_lt, rfl⟩
      rw [hφ_notR u huR hLu, hφ_notR v hvR hLv] at hEq
      have hLu_eq : L.getD u 0 = L.getD v 0 := by
        by_contra hne
        have hmem_ctx := A_asm.private_disjoint cu cv (fun h => hne (congrArg Fin.val h))
          _ (List.idxOf_lt_length_of_mem (List.mem_append_right _ huV))
          _ (List.idxOf_lt_length_of_mem (List.mem_append_right _ hvV)) hEq
        obtain ⟨q, hq, hidx_eq⟩ := (A_asm.emb_mem_ctx cu _
          (List.idxOf_lt_length_of_mem (List.mem_append_right _ huV))).mp hmem_ctx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hpv_lt : (P_orig cu).portVert p < (N cu.1).length := hPorig_pv_lt cu p hp
        have hidx_ge : (N cu.1).length ≤ (N cu.1 ++ Vc cu).idxOf u := by
          rw [List.idxOf_append_of_notMem (fun h => hNV_disj cu h huV)]; wr_omega
        have hq_eq : (P_G_reidx cu).portVert (embR p) = (P_orig cu).portVert p := by
          change (P_orig cu).portVert (uList.getD (embR p) 0) = _; rw [hu_emb p (hports_sub cu hp)]
        change (P_G_reidx cu).portVert (embR p) = (N cu.1 ++ Vc cu).idxOf u at hidx_eq
        wr_omega
      have hcv_eq : cv = cu := Fin.ext hLu_eq.symm
      have hvV' : v ∈ Vc cu := hcv_eq ▸ hvV
      have hEq' : A_asm.emb cu ((N cu.1 ++ Vc cu).idxOf u) = A_asm.emb cu ((N cu.1 ++ Vc cu).idxOf v) :=
        hEq.trans (hemb_congr hcv_eq v)
      have hidx_eq : (N cu.1 ++ Vc cu).idxOf u = (N cu.1 ++ Vc cu).idxOf v :=
        A_asm.emb_inj cu
          (List.idxOf_lt_length_of_mem (List.mem_append_right _ huV))
          (List.idxOf_lt_length_of_mem (List.mem_append_right _ hvV')) hEq'
      have hgu := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_append_right (N cu.1) huV))
      have hgv := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_append_right (N cu.1) hvV'))
      rw [← hgu, ← hgv]; simp only [hidx_eq]
  have hφ_surj : ∀ w < G_asm.n, ∃ v < G.n, φ v = w := fun w hw => by
    rcases A_asm.vert_cover w hw with hw_ctx | ⟨c, a, ha, rfl⟩
    · have hw_lt : w < C_R.n := Finset.mem_range.mp hw_ctx
      have hvR := horig_mem w hw_lt
      exact ⟨uList.getD w 0, Finset.mem_range.mp (hR_sub hvR), by rw [hφ_R _ hvR, hemb_orig w hw_lt]⟩
    · have ha' : a < (N c.1 ++ Vc c).length := ha
      by_cases ha_lt : a < (N c.1).length
      · obtain ⟨hp, hpv⟩ := hPorig_idx c a ha_lt
        have hvR := hports_sub c hp
        refine ⟨(N c.1).getD a 0, Finset.mem_range.mp (hR_sub hvR), ?_⟩
        rw [hφ_R _ hvR]
        have hport := A_asm.emb_port c (embR ((N c.1).getD a 0)) (Finset.mem_image.mpr ⟨_, hp, rfl⟩)
        have hpv' : (P_G_reidx c).portVert (embR ((N c.1).getD a 0)) = a := by
          change (P_orig c).portVert (uList.getD (embR _) 0) = a
          rw [hu_emb _ hvR, hpv]
        rw [hpv'] at hport; exact hport.symm
      · have hvV : (N c.1 ++ Vc c)[a]'ha' ∈ Vc c := by
          rw [List.getElem_append_right (by wr_omega)]; exact List.getElem_mem _
        have hV := (mem_pieceVerts_iff L G.n numC c.2).mp hvV
        have hnum_le := hComp.2.1
        have hv_notR : (N c.1 ++ Vc c)[a]'ha' ∉ R := fun hR => by rw [hComp.2.2.1 _ hV.1 hR] at hV; wr_omega
        refine ⟨(N c.1 ++ Vc c)[a]'ha', hV.1, ?_⟩
        have hLv : L.getD ((N c.1 ++ Vc c)[a]'ha') 0 < numC := by rw [hV.2]; exact c.2
        rw [hφ_notR _ hv_notR hLv]
        have hidx : (N c.1 ++ Vc c).idxOf ((N c.1 ++ Vc c)[a]'ha') = a := List.Nodup.idxOf_getElem (hNV_nd c) a ha'
        have hEq_fin : (⟨L.getD ((N c.1 ++ Vc c)[a]'ha') 0, hLv⟩ : Fin numC) = c := Fin.ext hV.2
        rw [hemb_congr hEq_fin _, hidx]
  have hφ_adj : ∀ u < G.n, ∀ v < G.n, G.adj.Adj u v ↔ G_asm.adj.Adj (φ u) (φ v) := fun u hu v hv => by
    rw [A_asm.adj_iff]
    constructor
    · intro hadj
      by_cases huR : u ∈ R <;> by_cases hvR : v ∈ R
      · left; rw [hφ_R u huR, hφ_R v hvR]
        change C_R.adj.Adj (embR u) (embR v)
        rw [hCR_adj (embR u) (hemb_lt u huR) (embR v) (hemb_lt v hvR), hu_emb u huR, hu_emb v hvR]
        exact hadj
      · right
        have hLv := hComp.2.2.2.1 v hv hvR
        let c : Fin numC := ⟨L.getD v 0, hLv⟩
        have hvV : v ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLv).mpr ⟨hv, rfl⟩
        have huN : u ∈ N c.1 := ((hComp.2.2.2.2.2.2.2 c.1 c.2).2 u).mpr ⟨hu, huR, v, hv, hvR, rfl, hadj.symm⟩
        have hu_mem : u ∈ N c.1 ++ Vc c := List.mem_append_left _ huN
        have hv_mem : v ∈ N c.1 ++ Vc c := List.mem_append_right _ hvV
        refine ⟨c, _, List.idxOf_lt_length_of_mem hu_mem, _, List.idxOf_lt_length_of_mem hv_mem, ?_, ?_, ?_⟩
        · change (compPieceGraph G (N c.1) (Vc c)).adj.Adj _ _
          rw [compPieceGraph_adj_iff (hNV_nd c) (List.idxOf_lt_length_of_mem hu_mem) (List.idxOf_lt_length_of_mem hv_mem)]
          simp only [List.getElem_idxOf]; exact ⟨Or.inr hvV, hadj⟩
        · rw [hφ_R u huR]
          have hport := A_asm.emb_port c (embR u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr huN, rfl⟩)
          have hpv' : (P_G_reidx c).portVert (embR u) = (N c.1 ++ Vc c).idxOf u := by
            change (N c.1 ++ Vc c).idxOf (uList.getD (embR u) 0) = _; rw [hu_emb u huR]
          rw [hpv'] at hport; exact hport
        · exact (hφ_notR v hvR hLv).symm
      · right
        have hLu := hComp.2.2.2.1 u hu huR
        let c : Fin numC := ⟨L.getD u 0, hLu⟩
        have huV : u ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLu).mpr ⟨hu, rfl⟩
        have hvN : v ∈ N c.1 := ((hComp.2.2.2.2.2.2.2 c.1 c.2).2 v).mpr ⟨hv, hvR, u, hu, huR, rfl, hadj⟩
        have hu_mem : u ∈ N c.1 ++ Vc c := List.mem_append_right _ huV
        have hv_mem : v ∈ N c.1 ++ Vc c := List.mem_append_left _ hvN
        refine ⟨c, _, List.idxOf_lt_length_of_mem hu_mem, _, List.idxOf_lt_length_of_mem hv_mem, ?_, ?_, ?_⟩
        · change (compPieceGraph G (N c.1) (Vc c)).adj.Adj _ _
          rw [compPieceGraph_adj_iff (hNV_nd c) (List.idxOf_lt_length_of_mem hu_mem) (List.idxOf_lt_length_of_mem hv_mem)]
          simp only [List.getElem_idxOf]; exact ⟨Or.inl huV, hadj⟩
        · exact (hφ_notR u huR hLu).symm
        · rw [hφ_R v hvR]
          have hport := A_asm.emb_port c (embR v) (Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hvN, rfl⟩)
          have hpv' : (P_G_reidx c).portVert (embR v) = (N c.1 ++ Vc c).idxOf v := by
            change (N c.1 ++ Vc c).idxOf (uList.getD (embR v) 0) = _; rw [hu_emb v hvR]
          rw [hpv'] at hport; exact hport
      · right
        have hLu := hComp.2.2.2.1 u hu huR
        have hLv := hComp.2.2.2.1 v hv hvR
        let c : Fin numC := ⟨L.getD u 0, hLu⟩
        have hadj_ind : (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ (R : Set ℕ)}).Adj ⟨u, hu, huR⟩ ⟨v, hv, hvR⟩ := hadj
        have hLv_eq : L.getD v 0 = L.getD u 0 :=
          ((hComp.2.2.2.2.1 u hu huR v hv hvR).mpr hadj_ind.reachable).symm
        have huV : u ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLu).mpr ⟨hu, rfl⟩
        have hvV : v ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLu).mpr ⟨hv, hLv_eq⟩
        have hu_mem : u ∈ N c.1 ++ Vc c := List.mem_append_right _ huV
        have hv_mem : v ∈ N c.1 ++ Vc c := List.mem_append_right _ hvV
        refine ⟨c, _, List.idxOf_lt_length_of_mem hu_mem, _, List.idxOf_lt_length_of_mem hv_mem, ?_, ?_, ?_⟩
        · change (compPieceGraph G (N c.1) (Vc c)).adj.Adj _ _
          rw [compPieceGraph_adj_iff (hNV_nd c) (List.idxOf_lt_length_of_mem hu_mem) (List.idxOf_lt_length_of_mem hv_mem)]
          simp only [List.getElem_idxOf]; exact ⟨Or.inl huV, hadj⟩
        · exact (hφ_notR u huR hLu).symm
        · rw [hφ_notR v hvR hLv]
          exact (hemb_congr (Fin.ext hLv_eq : (⟨L.getD v 0, hLv⟩ : Fin numC) = c) v).symm
    · rintro (hadjCR | ⟨c, a, ha, b, hb, hab, hφu, hφv⟩)
      · have h1 := hCR_valid.adj_lt hadjCR
        have huR : u ∈ R := by
          by_contra hnot
          have hLu := hComp.2.2.2.1 u hu hnot
          let c : Fin numC := ⟨L.getD u 0, hLu⟩
          have huV : u ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLu).mpr ⟨hu, rfl⟩
          have hφu' := hφ_notR u hnot hLu
          have hmem := (A_asm.emb_mem_ctx c _ (List.idxOf_lt_length_of_mem (List.mem_append_right _ huV))).mp
            (by rw [← hφu']; exact Finset.mem_range.mpr h1.1)
          obtain ⟨q, hq, hidx_eq⟩ := hmem
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          have hpv_lt : (P_orig c).portVert p < (N c.1).length := hPorig_pv_lt c p hp
          have hidx_ge : (N c.1).length ≤ (N c.1 ++ Vc c).idxOf u := by
            rw [List.idxOf_append_of_notMem (fun h => hNV_disj c h huV)]; wr_omega
          have hq_eq : (P_G_reidx c).portVert (embR p) = (P_orig c).portVert p := by
            change (P_orig c).portVert (uList.getD (embR p) 0) = _; rw [hu_emb p (hports_sub c hp)]
          change (P_G_reidx c).portVert (embR p) = (N c.1 ++ Vc c).idxOf u at hidx_eq
          wr_omega
        have hvR : v ∈ R := by
          by_contra hnot
          have hLv := hComp.2.2.2.1 v hv hnot
          let c : Fin numC := ⟨L.getD v 0, hLv⟩
          have hvV : v ∈ Vc c := (mem_pieceVerts_iff L G.n numC hLv).mpr ⟨hv, rfl⟩
          have hφv' := hφ_notR v hnot hLv
          have hmem := (A_asm.emb_mem_ctx c _ (List.idxOf_lt_length_of_mem (List.mem_append_right _ hvV))).mp
            (by rw [← hφv']; exact Finset.mem_range.mpr h1.2)
          obtain ⟨q, hq, hidx_eq⟩ := hmem
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          have hpv_lt : (P_orig c).portVert p < (N c.1).length := hPorig_pv_lt c p hp
          have hidx_ge : (N c.1).length ≤ (N c.1 ++ Vc c).idxOf v := by
            rw [List.idxOf_append_of_notMem (fun h => hNV_disj c h hvV)]; wr_omega
          have hq_eq : (P_G_reidx c).portVert (embR p) = (P_orig c).portVert p := by
            change (P_orig c).portVert (uList.getD (embR p) 0) = _; rw [hu_emb p (hports_sub c hp)]
          change (P_G_reidx c).portVert (embR p) = (N c.1 ++ Vc c).idxOf v at hidx_eq
          wr_omega
        rw [hφ_R u huR, hφ_R v hvR] at hadjCR
        have h := (hCR_adj (embR u) (hemb_lt u huR) (embR v) (hemb_lt v hvR)).mp hadjCR
        rwa [hu_emb u huR, hu_emb v hvR] at h
      · have ha' : a < (N c.1 ++ Vc c).length := ha
        have hb' : b < (N c.1 ++ Vc c).length := hb
        have hback : ∀ (z : ℕ) (hz : z < G.n) (x : ℕ) (hx : x < (N c.1 ++ Vc c).length),
            A_asm.emb c x = φ z → (N c.1 ++ Vc c)[x]'hx = z := by
          intro z hz x hx heq_x
          have hzx : φ ((N c.1 ++ Vc c)[x]'hx) = A_asm.emb c x := by
            by_cases hx_lt : x < (N c.1).length
            · obtain ⟨hp, hpv⟩ := hPorig_idx c x hx_lt
              have hvR := hports_sub c hp
              have hget : (N c.1 ++ Vc c)[x]'hx = (N c.1).getD x 0 := by
                rw [List.getElem_append_left hx_lt, List.getD_eq_getElem _ _ hx_lt]
              rw [hget, hφ_R _ hvR]
              have hport := A_asm.emb_port c (embR ((N c.1).getD x 0)) (Finset.mem_image.mpr ⟨_, hp, rfl⟩)
              have hpv' : (P_G_reidx c).portVert (embR ((N c.1).getD x 0)) = x := by
                change (P_orig c).portVert (uList.getD (embR _) 0) = x; rw [hu_emb _ hvR, hpv]
              rw [hpv'] at hport; exact hport.symm
            · have hvV : (N c.1 ++ Vc c)[x]'hx ∈ Vc c := by
                rw [List.getElem_append_right (by wr_omega)]; exact List.getElem_mem _
              have hV := (mem_pieceVerts_iff L G.n numC c.2).mp hvV
              have hnum_le := hComp.2.1
              have hv_notR : (N c.1 ++ Vc c)[x]'hx ∉ R := fun hR => by rw [hComp.2.2.1 _ hV.1 hR] at hV; wr_omega
              have hLx : L.getD ((N c.1 ++ Vc c)[x]'hx) 0 < numC := by rw [hV.2]; exact c.2
              rw [hφ_notR _ hv_notR hLx]
              have hidx := List.Nodup.idxOf_getElem (hNV_nd c) x hx
              have hEq_fin : (⟨L.getD ((N c.1 ++ Vc c)[x]'hx) 0, hLx⟩ : Fin numC) = c := Fin.ext hV.2
              rw [hemb_congr hEq_fin _, hidx]
          have hmem_lt : (N c.1 ++ Vc c)[x]'hx < G.n := by
            rcases List.mem_append.mp (List.getElem_mem hx) with h1 | h2
            · exact (((hComp.2.2.2.2.2.2.2 c.1 c.2).2 _).mp h1).1
            · exact ((mem_pieceVerts_iff L G.n numC c.2).mp h2).1
          exact hφ_inj (Finset.mem_range.mpr hmem_lt) (Finset.mem_range.mpr hz) (hzx.trans heq_x)
        have h1 := hback u hu a ha' hφu
        have h2 := hback v hv b hb' hφv
        have hadj_c := (compPieceGraph_adj_iff (hNV_nd c) ha' hb').mp hab
        rw [h1, h2] at hadj_c
        exact hadj_c.2
  exact ⟨hCR_valid, G_asm, assemble_isValid hCR_valid _ P_G_reidx hports_CR,
    fun c => (ports c).image embR, P_G_reidx, P_J, φ,
    ⟨A_asm⟩, ⟨A_J⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, hrep_pv_range,
    hφ_lt, hφ_R, hφ_inj, hφ_surj, hφ_adj⟩

/-- Shared assembly and isomorphism construction for `compactGraph`: produces an assembly `G_asm`
isomorphic to `G` (via `φ`) sharing context `C_R` with `J = compactGraph ...` and having equal
piecewise detail-`d` folios. -/
private theorem compactGraph_assemblies_and_iso {G : Graph} (hG : G.IsValid)
    {M : List ℕ} {R : Finset ℕ}
    (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ))
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    {H_rep : ℕ → Graph} {d : ℕ}
    (hH_simp : ∀ c < numC, (H_rep c).IsSimple)
    (hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n)
    (hH_fol : ∀ c < numC,
      folio (H_rep c) (Finset.range (N c).length) d =
      folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d) :
    let C_R := Wram.inducedGraph G M
    let embR := fun v => (embRListStep (Wram.inducedOrigV G M) G.n C_R.n).getD v 0
    let J := compactGraph C_R numC N embR H_rep
    ∃ (hCR_valid : C_R.IsValid) (G_asm : Graph) (_hG_asm : G_asm.IsValid)
      (ports_reidx : Fin numC → Finset ℕ)
      (P_G_reidx P_J : ∀ c : Fin numC, Piece (ports_reidx c))
      (φ : ℕ → ℕ),
      Nonempty (Assembly G_asm (Context.ofGraph C_R hCR_valid) ports_reidx P_G_reidx) ∧
      Nonempty (Assembly J (Context.ofGraph C_R hCR_valid) ports_reidx P_J) ∧
      (∀ c : Fin numC, (P_J c).graph = H_rep c.1) ∧
      (∀ c : Fin numC, (P_G_reidx c).folio d = (P_J c).folio d) ∧
      (∀ v < G.n, φ v < G_asm.n) ∧
      (∀ v ∈ R, φ v = embR v) ∧
      Set.InjOn φ (Finset.range G.n) ∧
      (∀ w < G_asm.n, ∃ v < G.n, φ v = w) ∧
      (∀ u < G.n, ∀ v < G.n, G.adj.Adj u v ↔ G_asm.adj.Adj (φ u) (φ v)) := by
  intro C_R embR J
  obtain ⟨hCR_valid, G_asm, hG_asm, ports_reidx, P_G_reidx, P_J, φ,
    hA_asm, hA_J, hPG_g, hPJ_g, hPV_eq, hrep_pv_range, hφ_lt, hφ_R, hφ_inj, hφ_surj, hφ_adj⟩ :=
    compactGraph_assemblies_geom hG hM_len hM_set hComp hH_simp hH_ge
  have hfol_eq : ∀ c : Fin numC, (P_J c).folio d = (P_G_reidx c).folio d := fun c => by
    simp only [Piece.folio, folioVia_eq_iff]
    intro Rq hRq
    have hfc := hH_fol c.1 c.2
    rw [bucketPieceGraph_eq_compPieceGraph hG hComp c.2, folio_eq_iff] at hfc
    let R' : Row (Finset.range (N c.1).length) :=
      { n := Rq.n
        graph := Rq.graph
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
    have hR'_det : R'.detail ≤ d := by
      have : R'.detail = Rq.detail := by unfold Row.detail; congr 1; ext u; simp [R']
      wr_omega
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
      have hrg : (ports_reidx c).image (P_G_reidx c).portVert = Finset.range (N c.1).length := by
        rw [← hPV_eq c]; exact hrep_pv_range c
      have hlbl : ∀ u, (Rq.label u).image (P_G_reidx c).portVert = R'.label u := fun u => by
        simp [R', hPV_eq c]
      constructor <;> rintro ⟨M0⟩ <;> exact ⟨{
        branch := M0.branch, branch_subset := M0.branch_subset,
        branch_connected := M0.branch_connected, branch_disjoint := M0.branch_disjoint,
        branch_inter_names := fun u => by
          have := M0.branch_inter_names u
          first | exact (congrArg (M0.branch u ∩ ·) hrg.symm).trans (this.trans (hlbl u))
                | exact (congrArg (M0.branch u ∩ ·) hrg).trans (this.trans (hlbl u).symm),
        has_join := M0.has_join }⟩
    rw [h1, h2]; exact hfc R' hR'_det
  exact ⟨hCR_valid, G_asm, hG_asm, ports_reidx, P_G_reidx, P_J, φ,
    hA_asm, hA_J, hPJ_g, fun c => (hfol_eq c).symm,
    hφ_lt, hφ_R, hφ_inj, hφ_surj, hφ_adj⟩

/-- Under equal detail-`d` folios of all replacement pieces, `compactGraph` has the exact same
detail-`d` folio on `X.map embR` (via `embR`) as `G` on `X`. -/
theorem folio_compactGraph_eq {G : Graph} (hG : G.IsValid)
    {X : List ℕ} (hX_nd : X.Nodup) {M : List ℕ} {R : Finset ℕ}
    (hM_len : M.length = G.n) (hM_set : Wram.markSet M = (R : Set ℕ))
    (hXR : X.toFinset ⊆ R)
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    {H_rep : ℕ → Graph} {d : ℕ}
    (hH_simp : ∀ c < numC, (H_rep c).IsSimple)
    (hH_ge : ∀ c < numC, (N c).length ≤ (H_rep c).n)
    (hH_fol : ∀ c < numC,
      folio (H_rep c) (Finset.range (N c).length) d =
      folio (bucketPieceGraph G L N numC c) (Finset.range (N c).length) d) :
    let C_R := Wram.inducedGraph G M
    let embR := fun v => (embRListStep (Wram.inducedOrigV G M) G.n C_R.n).getD v 0
    let J := compactGraph C_R numC N embR H_rep
    ∀ (Rrow : ConcreteRow) (hR : Rrow.IsValid X.length), Rrow.detail ≤ d →
      ((Rrow.toRow (X.map embR) (List.Nodup.map_on (fun x hx y hy hxy => by
          have hxR := hXR (List.mem_toFinset.mpr hx)
          have hyR := hXR (List.mem_toFinset.mpr hy)
          have hx_m := Wram.mem_subOrigV_iff.mp ((mem_inducedOrigV_iff_mem_R hM_len hM_set x).mpr hxR)
          have hy_m := Wram.mem_subOrigV_iff.mp ((mem_inducedOrigV_iff_mem_R hM_len hM_set y).mpr hyR)
          have h1 := induced_embR_eq hM_len hM_set hxR
          have h2 := induced_embR_eq hM_len hM_set hyR
          have h3 : Wram.subNewId (Wram.markPred M) x = Wram.subNewId (Wram.markPred M) y := by
            rw [← h1, ← h2]; exact hxy
          have h4 := Wram.subOrigV_getD_subNewId hx_m.1 hx_m.2
          have h5 := Wram.subOrigV_getD_subNewId hy_m.1 hy_m.2
          rw [h3] at h4; exact h4.symm.trans h5) hX_nd) (by simpa using hR)).HasModel J ↔
       (Rrow.toRow X hX_nd hR).HasModel G) := by
  intro C_R embR J Rrow hR hdet
  wr_set uList := Wram.inducedOrigV G M
  obtain ⟨hCR_valid, G_asm, _hG_asm, ports_reidx, P_G_reidx, P_J, φ,
    ⟨A_asm⟩, ⟨A_J⟩, _hPJ_g, hfol_eq, hφ_lt, hφ_R, hφ_inj, hφ_surj, hφ_adj⟩ :=
    compactGraph_assemblies_and_iso hG hM_len hM_set hComp hH_simp hH_ge hH_fol
  have hu_emb : ∀ v ∈ R, uList.getD (embR v) 0 = v := fun v hv => by
    rw [show embR v = Wram.subNewId (Wram.markPred M) v from induced_embR_eq hM_len hM_set hv]
    have hv_m := Wram.mem_subOrigV_iff.mp ((mem_inducedOrigV_iff_mem_R hM_len hM_set v).mpr hv)
    exact Wram.subOrigV_getD_subNewId hv_m.1 hv_m.2
  have hemb_lt : ∀ v ∈ R, embR v < C_R.n := fun v hv => by
    rw [show embR v = Wram.subNewId (Wram.markPred M) v from induced_embR_eq hM_len hM_set hv]
    have hv_m := Wram.mem_subOrigV_iff.mp ((mem_inducedOrigV_iff_mem_R hM_len hM_set v).mpr hv)
    exact Wram.subNewId_lt hv_m.1 hv_m.2
  have hR_sub : R ⊆ Finset.range G.n := fun v hv =>
    Finset.mem_range.mpr (Wram.mem_subOrigV_iff.mp ((mem_inducedOrigV_iff_mem_R hM_len hM_set v).mpr hv)).1
  have hX_CR : (X.map embR).toFinset ⊆ (Context.ofGraph C_R hCR_valid).verts := fun q hq => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact Finset.mem_range.mpr (hemb_lt v (hXR (List.mem_toFinset.mpr hv)))
  have hfol_J_asm := lemma_14_2_folio A_J A_asm hX_CR (fun c => (hfol_eq c).symm)
  -- Combine `hfol_J_asm` and the isomorphism `φ : G ≃ G_asm`!
  have hX_map_nd : (X.map embR).Nodup := List.Nodup.map_on (fun x hx y hy hxy => by
    have hxR := hXR (List.mem_toFinset.mpr hx)
    have hyR := hXR (List.mem_toFinset.mpr hy)
    rw [← hu_emb x hxR, ← hu_emb y hyR, hxy]) hX_nd
  have hJ_asm_iff : (Rrow.toRow (X.map embR) hX_map_nd (by simpa using hR)).HasModel J ↔
      (Rrow.toRow (X.map embR) hX_map_nd (by simpa using hR)).HasModel G_asm :=
    folio_eq_iff.mp hfol_J_asm _ (by rw [ConcreteRow.toRow_detail]; exact hdet)
  rw [hJ_asm_iff]
  have hX_map_fin : (X.map embR).toFinset = X.toFinset.image φ := by
    ext q; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, hφ_R v (hXR (List.mem_toFinset.mpr hv))⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (hφ_R v (hXR (List.mem_toFinset.mpr hv))).symm⟩
  constructor
  · rintro ⟨M_asm⟩
    classical
    choose ψ hψ_lt hψ_eq using hφ_surj
    refine ⟨RowModel.mkOfAdj (fun u => (Finset.range G.n).filter fun v => φ v ∈ M_asm.branch ⟨u.1, u.2⟩) ?_ ?_ ?_ ?_ ?_⟩
    · intro u v hv; exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    · intro u
      have hconn := M_asm.branch_connected ⟨u.1, u.2⟩
      have hne : Nonempty (((Finset.range G.n).filter fun v => φ v ∈ M_asm.branch ⟨u.1, u.2⟩ : Finset ℕ) : Set ℕ) := by
        obtain ⟨⟨w, hw⟩⟩ := hconn.nonempty
        have hw_lt : w < G_asm.n := M_asm.branch_subset ⟨u.1, u.2⟩ w hw
        exact ⟨⟨ψ w hw_lt, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt w hw_lt), by rwa [hψ_eq w hw_lt]⟩⟩⟩
      refine { nonempty := hne, preconnected := fun x y => ?_ }
      obtain ⟨hx_lt, hx_m⟩ := Finset.mem_filter.mp x.2
      obtain ⟨hy_lt, hy_m⟩ := Finset.mem_filter.mp y.2
      obtain ⟨wk⟩ := hconn.preconnected ⟨φ x.1, hx_m⟩ ⟨φ y.1, hy_m⟩
      have hwalk : ∀ {a b : (M_asm.branch ⟨u.1, u.2⟩ : Set ℕ)},
          (G_asm.adj.induce (M_asm.branch ⟨u.1, u.2⟩ : Set ℕ)).Walk a b →
          (G.adj.induce (((Finset.range G.n).filter fun v => φ v ∈ M_asm.branch ⟨u.1, u.2⟩ : Finset ℕ) : Set ℕ)).Reachable
            ⟨ψ a.1 (M_asm.branch_subset ⟨u.1, u.2⟩ a.1 a.2),
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt a.1 _), by rw [hψ_eq]; exact a.2⟩⟩
            ⟨ψ b.1 (M_asm.branch_subset ⟨u.1, u.2⟩ b.1 b.2),
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt b.1 _), by rw [hψ_eq]; exact b.2⟩⟩ := by
        intro a b w0; induction w0 with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q _ hpq _ ih =>
          have hstep : (G.adj.induce (((Finset.range G.n).filter fun v => φ v ∈ M_asm.branch ⟨u.1, u.2⟩ : Finset ℕ) : Set ℕ)).Adj
              ⟨ψ p.1 (M_asm.branch_subset ⟨u.1, u.2⟩ p.1 p.2),
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt p.1 _), by rw [hψ_eq]; exact p.2⟩⟩
              ⟨ψ q.1 (M_asm.branch_subset ⟨u.1, u.2⟩ q.1 q.2),
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt q.1 _), by rw [hψ_eq]; exact q.2⟩⟩ := by
            change G.adj.Adj (ψ p.1 _) (ψ q.1 _)
            rw [hφ_adj _ (hψ_lt p.1 _) _ (hψ_lt q.1 _), hψ_eq, hψ_eq]; exact hpq
          exact hstep.reachable.trans ih
      have hrx := hwalk wk
      have hx_eq : ψ (φ x.1) (M_asm.branch_subset ⟨u.1, u.2⟩ (φ x.1) hx_m) = x.1 :=
        hφ_inj (Finset.mem_range.mpr (hψ_lt _ _)) hx_lt (hψ_eq _ _)
      have hy_eq : ψ (φ y.1) (M_asm.branch_subset ⟨u.1, u.2⟩ (φ y.1) hy_m) = y.1 :=
        hφ_inj (Finset.mem_range.mpr (hψ_lt _ _)) hy_lt (hψ_eq _ _)
      convert hrx using 1
      · exact Subtype.ext hx_eq.symm
      · exact Subtype.ext hy_eq.symm
    · intro u v huv
      rw [Finset.disjoint_left]; intro z hzu hzv
      exact Finset.disjoint_left.mp (M_asm.branch_disjoint ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ (fun h => huv (Fin.ext (congrArg Fin.val h))))
        (Finset.mem_filter.mp hzu).2 (Finset.mem_filter.mp hzv).2
    · intro u
      ext z
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨hz_lt, hz_m⟩, hzX⟩
        have hzR := hXR hzX
        have hφz_in : φ z ∈ M_asm.branch ⟨u.1, u.2⟩ ∩ (X.map embR).toFinset :=
          Finset.mem_inter.mpr ⟨hz_m, by rw [hX_map_fin]; exact Finset.mem_image.mpr ⟨z, hzX, rfl⟩⟩
        rw [M_asm.branch_inter_names ⟨u.1, u.2⟩] at hφz_in
        simp only [ConcreteRow.toRow, List.mem_toFinset, List.mem_map] at hφz_in ⊢
        obtain ⟨i, hi, hi_eq⟩ := hφz_in
        have hi_lt : i < X.length := (hR.2.2.1 u.1 u.2).2 i hi
        rw [List.getD_eq_getElem _ _ (by simp [hi_lt]), List.getElem_map] at hi_eq
        have hXiR : X[i]'hi_lt ∈ R := hXR (List.mem_toFinset.mpr (List.getElem_mem hi_lt))
        rw [hφ_R z hzR] at hi_eq
        have hz_eq : X[i]'hi_lt = z := by rw [← hu_emb _ hXiR, ← hu_emb z hzR, hi_eq]
        exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi_lt, hz_eq]⟩
      · intro hz_lbl
        simp only [ConcreteRow.toRow, List.mem_toFinset, List.mem_map] at hz_lbl
        obtain ⟨i, hi, rfl⟩ := hz_lbl
        have hi_lt : i < X.length := (hR.2.2.1 u.1 u.2).2 i hi
        have hXi_mem : X.getD i 0 ∈ X.toFinset := by
          rw [List.getD_eq_getElem _ _ hi_lt]; exact List.mem_toFinset.mpr (List.getElem_mem hi_lt)
        have hXiR := hXR hXi_mem
        have hXi_lt : X.getD i 0 < G.n := Finset.mem_range.mp (hR_sub hXiR)
        refine ⟨⟨hXi_lt, ?_⟩, hXi_mem⟩
        have hlbl_asm : embR (X.getD i 0) ∈ (Rrow.toRow (X.map embR) hX_map_nd (by simpa using hR)).label ⟨u.1, u.2⟩ := by
          simp only [ConcreteRow.toRow, List.mem_toFinset, List.mem_map]
          exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ (by simp [hi_lt]), List.getElem_map, List.getD_eq_getElem _ _ hi_lt]⟩
        rw [← M_asm.branch_inter_names ⟨u.1, u.2⟩] at hlbl_asm
        rw [hφ_R _ hXiR]
        exact (Finset.mem_inter.mp hlbl_asm).1
    · intro u v huv
      obtain ⟨j, a, ha, b, hb, hjoin⟩ := M_asm.has_join ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ huv
      have ha_lt := M_asm.branch_subset ⟨u.1, u.2⟩ a ha
      have hb_lt := M_asm.branch_subset ⟨v.1, v.2⟩ b hb
      have hne_ab : a ≠ b := fun heq => Finset.disjoint_left.mp
        (M_asm.branch_disjoint ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ (fun h => SimpleGraph.ne_of_adj _ huv (Fin.ext (congrArg Fin.val h)))) ha (heq ▸ hb)
      have hadj : G_asm.adj.Adj a b := ⟨hne_ab, G_asm.edge j, List.getElem_mem j.2, hjoin⟩
      refine ⟨ψ a ha_lt, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt a ha_lt), by rwa [hψ_eq]⟩,
        ψ b hb_lt, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hψ_lt b hb_lt), by rwa [hψ_eq]⟩, ?_⟩
      rw [hφ_adj _ (hψ_lt a ha_lt) _ (hψ_lt b hb_lt), hψ_eq, hψ_eq]; exact hadj
  · rintro ⟨M_G⟩
    refine ⟨RowModel.mkOfAdj (fun u => (M_G.branch u).image φ) ?_ ?_ ?_ ?_ ?_⟩
    · intro u w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact hφ_lt v (M_G.branch_subset u v hv)
    · intro u
      have hconn := M_G.branch_connected u
      have hne : Nonempty (((M_G.branch u).image φ : Finset ℕ) : Set ℕ) := by
        obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
        exact ⟨⟨φ v, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩⟩
      refine { nonempty := hne, preconnected := fun x y => ?_ }
      obtain ⟨vx, hvx, hfx⟩ := Finset.mem_image.mp x.2
      obtain ⟨vy, hvy, hfy⟩ := Finset.mem_image.mp y.2
      obtain ⟨wk⟩ := hconn.preconnected ⟨vx, hvx⟩ ⟨vy, hvy⟩
      have hwalk : ∀ {a b : (M_G.branch u : Set ℕ)},
          (G.adj.induce (M_G.branch u : Set ℕ)).Walk a b →
          (G_asm.adj.induce (((M_G.branch u).image φ : Finset ℕ) : Set ℕ)).Reachable
            ⟨φ a.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩
            ⟨φ b.1, Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩⟩ := by
        intro a b w0; induction w0 with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q _ hpq _ ih =>
          have hstep : (G_asm.adj.induce (((M_G.branch u).image φ : Finset ℕ) : Set ℕ)).Adj
              ⟨φ p.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
              ⟨φ q.1, Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩⟩ := by
            change G_asm.adj.Adj (φ p.1) (φ q.1)
            exact (hφ_adj _ (M_G.branch_subset u p.1 p.2) _ (M_G.branch_subset u q.1 q.2)).mp hpq
          exact hstep.reachable.trans ih
      have hrx := hwalk wk
      convert hrx using 1
      · exact Subtype.ext hfx.symm
      · exact Subtype.ext hfy.symm
    · intro u v huv
      rw [Finset.disjoint_left]; intro w hwu hwv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hwu
      obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hwv
      have hab := hφ_inj (Finset.mem_range.mpr (M_G.branch_subset v b hb)) (Finset.mem_range.mpr (M_G.branch_subset u a ha)) hEq
      subst hab; exact Finset.disjoint_left.mp (M_G.branch_disjoint u v huv) ha hb
    · intro u
      ext w; rw [Finset.mem_inter]; conv_lhs => rw [hX_map_fin]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hEq⟩⟩
        have hab := hφ_inj (hR_sub (hXR hb)) (Finset.mem_range.mpr (M_G.branch_subset u a ha)) hEq
        subst hab
        have hmem : b ∈ (Rrow.toRow X hX_nd hR).label u := by
          rw [← M_G.branch_inter_names u]; exact Finset.mem_inter.mpr ⟨ha, hb⟩
        simp only [ConcreteRow.toRow, List.mem_toFinset, List.mem_map] at hmem ⊢
        obtain ⟨i, hi, rfl⟩ := hmem
        have hi_lt : i < X.length := (hR.2.2.1 u.1 u.2).2 i hi
        refine ⟨i, hi, ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [hi_lt]), List.getElem_map, List.getD_eq_getElem _ _ hi_lt]
        have hXiR : X[i]'hi_lt ∈ R := by rw [← List.getD_eq_getElem X 0 hi_lt]; exact hXR hb
        exact (hφ_R _ hXiR).symm
      · intro hw
        simp only [ConcreteRow.toRow, List.mem_toFinset, List.mem_map] at hw
        obtain ⟨i, hi, rfl⟩ := hw
        have hi_lt : i < X.length := (hR.2.2.1 u.1 u.2).2 i hi
        rw [List.getD_eq_getElem _ _ (by simp [hi_lt]), List.getElem_map]
        have hXi_lbl : X[i]'hi_lt ∈ (Rrow.toRow X hX_nd hR).label u := by
          simp only [ConcreteRow.toRow, List.mem_toFinset, List.mem_map]
          exact ⟨i, hi, List.getD_eq_getElem _ _ hi_lt⟩
        rw [← M_G.branch_inter_names u] at hXi_lbl
        obtain ⟨hbr, hX⟩ := Finset.mem_inter.mp hXi_lbl
        have hφ_eq := hφ_R _ (hXR hX)
        exact ⟨⟨X[i]'hi_lt, hbr, hφ_eq⟩, ⟨X[i]'hi_lt, hX, hφ_eq⟩⟩
    · intro u v huv
      obtain ⟨j, a, ha, b, hb, hjoin⟩ := M_G.has_join u v huv
      have hne_ab : a ≠ b := fun heq => Finset.disjoint_left.mp (M_G.branch_disjoint u v (SimpleGraph.ne_of_adj _ huv)) ha (heq ▸ hb)
      have hadj : G.adj.Adj a b := ⟨hne_ab, G.edge j, List.getElem_mem j.2, hjoin⟩
      exact ⟨φ a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, φ b, Finset.mem_image.mpr ⟨b, hb, rfl⟩,
        (hφ_adj a (M_G.branch_subset u a ha) b (M_G.branch_subset v b hb)).mp hadj⟩

/-! ## Section 4: Piece size sum bound matching `RecursionMath.rmRecBudget_step` -/

/-- Total size of all component pieces `bucketPieceGraph G L N numC c` (plus 1 per piece) is at most
`(a + 3) * (G.size + 1)` whenever every component has `< a` terminals (matching
`RecursionMath.rmRecBudget_step`). -/
theorem pieceSizes_sum_le_compact {G : Graph} (_hG : G.IsValid) {R : Finset ℕ}
    {numC a : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    (hN_lt : ∀ c < numC, (N c).length < a) :
    numC ≤ G.size + 1 ∧
    ((List.range numC).map fun c => (bucketPieceGraph G L N numC c).size + 1).sum ≤
      (a + 3) * (G.size + 1) := by
  have hnumC_le : numC ≤ G.n := hComp.2.1
  refine ⟨by unfold Graph.size; wr_omega, ?_⟩
  have hsum_v := sum_length_pieceVerts_le L G.n numC
  have hsum_e := sum_length_pieceEdgeIds_le G L numC
  have hbound : ∀ k ≤ numC,
      ((List.range k).map fun c => (bucketPieceGraph G L N numC c).size + 1).sum ≤
        (a + 1) * k +
        ((List.range k).map fun c => (pieceVerts L G.n numC c).length).sum +
        ((List.range k).map fun c => (pieceEdgeIds G L numC c).length).sum := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hih := ih (by wr_omega)
      have hnk : (N k).length < a := hN_lt k (by wr_omega)
      have hsz : (bucketPieceGraph G L N numC k).size =
          (N k).length + (pieceVerts L G.n numC k).length + (pieceEdgeIds G L numC k).length := by
        simp [Graph.size, bucketPieceGraph, Graph.m]
      have hmul : (a + 1) * (k + 1) = (a + 1) * k + (a + 1) := by ring
      wr_omega
  have hfull := hbound numC le_rfl
  have hszG : G.size = G.n + G.m := rfl
  wr_nlinarith

end MinorDecomp

module

public import MinorDecomp.Planarity.EmbedMath
public import MinorDecomp.Planarity.SolverProg
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Time Embedding Phase (Part 1): Witnesses, Extended Tree, and `outExt`

This file implements the first half of Brandes' linear-time embedding phase on the WordRAM
(`MinorDecomp.Planarity`):

1. `emitTrivialRot`: emits `trivialRotSystem` at header address `h` in `O(1)` time (`G.n ≤ 1`).
2. `scanWitnesses` and `computeWitnesses`: computes back-edge witnesses `(lp1E, lp2E)` achieving
   `D.lowpt` and `D.lowpt2` for every edge `e < G.m` in `O(n + m)` time via a bottom-up sweep
   over `D.postOrder`.
3. `evalBucket`: evaluates `EmbedMath.outBucket D (outSorted D) side u e` in `O(1)` time from
   `(lp1, lp2, lp1E, lp2E, side)`.
4. `buildExtTree`: collects `dfsRoots G D`, identifies `primaryRoot G D` and `extraRoots G D`,
   and builds the extended parent-edge and edge-endpoint arrays (`extPe`, `extSrc`, `extDst`,
   `extKind`) in `O(n + m)` time.
5. `appendVertexOutExt` and `buildOutExt`: builds the CSR representation `(outExtOff, outExtE)`
   of `EmbedMath.outExt G D (outSorted D) side` in `O(n + m)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Planarity

open Solver

/-! ## 1. Pure mathematical helpers for witnesses, buckets, and extended arrays -/

/-- Witness invariant for edge `e`: whenever `D.lowpt e < height (src e)`, `w1[e]` is a return edge
of `e` achieving `D.lowpt e`; whenever `D.lowpt2 e < height (src e)`, `w2[e]` is a return edge of
`e` achieving `D.lowpt2 e`. -/
def WitnessOk {G : Graph} (D : DfsForest G) (w1 w2 : List ℕ) (e : ℕ) : Prop :=
  (D.lowpt e < D.height (D.edgeSrc e) →
    w1.getD e 0 ∈ D.returnEdges e ∧ retH D (w1.getD e 0) = D.lowpt e) ∧
  (D.lowpt2 e < D.height (D.edgeSrc e) →
    w2.getD e 0 ∈ D.returnEdges e ∧ retH D (w2.getD e 0) = D.lowpt2 e)

/-- A back edge `b` is its own `lowpt` witness, and `lowpt2 b = height (src b)`. -/
theorem witnessOk_back {G : Graph} (hG : G.IsSimple) (D : DfsForest G) {w1 w2 : List ℕ} {b : ℕ}
    (hb : b < G.m) (hbk : D.isTree b = false) (hw1 : w1.getD b 0 = b) :
    WitnessOk D w1 w2 b := by
  have hlb := D.lowpt_back hG hb hbk
  refine ⟨fun _ => ?_, fun hlt => by wr_omega⟩
  rw [hw1]
  exact ⟨by simp [DfsForest.returnEdges, hb, hbk], by simp [retH, hlb.1]⟩

theorem witness_transfer_lp1 {G : Graph} (hG : G.IsSimple) (D : DfsForest G) {w1 w2 : List ℕ}
    {p c : ℕ} (hp : p < G.m) (htree : D.isTree p = true)
    (hc : c < G.m) (hsrc : D.edgeSrc c = D.edgeDst p)
    (hwc : WitnessOk D w1 w2 c) (hlt : D.lowpt c < D.height (D.edgeSrc p)) :
    w1.getD c 0 ∈ D.returnEdges p ∧ retH D (w1.getD c 0) = D.lowpt c := by
  have hhv := D.tree_height_succ hG hp htree
  have hlt_c : D.lowpt c < D.height (D.edgeSrc c) := by rw [hsrc, hhv]; wr_omega
  obtain ⟨hmem, hret⟩ := hwc.1 hlt_c
  refine ⟨D.returnEdges_mono_tree hG hp htree hc hsrc hmem (by rw [retH] at hret; wr_omega), hret⟩

theorem witness_transfer_lp2 {G : Graph} (hG : G.IsSimple) (D : DfsForest G) {w1 w2 : List ℕ}
    {p c : ℕ} (hp : p < G.m) (htree : D.isTree p = true)
    (hc : c < G.m) (hsrc : D.edgeSrc c = D.edgeDst p)
    (hwc : WitnessOk D w1 w2 c) (hlt : D.lowpt2 c < D.height (D.edgeSrc p)) :
    w2.getD c 0 ∈ D.returnEdges p ∧ retH D (w2.getD c 0) = D.lowpt2 c := by
  have hhv := D.tree_height_succ hG hp htree
  have hlt_c : D.lowpt2 c < D.height (D.edgeSrc c) := by rw [hsrc, hhv]; wr_omega
  obtain ⟨hmem, hret⟩ := hwc.2 hlt_c
  refine ⟨D.returnEdges_mono_tree hG hp htree hc hsrc hmem (by rw [retH] at hret; wr_omega), hret⟩

theorem exists_child_lowpt {G : Graph} (hG : G.IsSimple) (D : DfsForest G)
    {p : ℕ} (hp : p < G.m) (htree : D.isTree p = true)
    (hlt : D.lowpt p < D.height (D.edgeSrc p)) :
    ∃ c ∈ outSorted D (D.edgeDst p), D.lowpt c = D.lowpt p := by
  have hout := outSorted_isOutSorted hG D
  have hv : D.edgeDst p < G.n := (D.edge_lt hG hp).2.1
  obtain ⟨b, hb_mem, hb_h⟩ := D.exists_returnEdge_lowpt hlt
  obtain ⟨c, hc_lt, hc_src, hb_c⟩ := D.exists_unique_out_of_mem_returnEdges hG hp htree hb_mem
  have hc_mem : c ∈ outSorted D (D.edgeDst p) := (hout.mem_iff _ hv c).mpr ⟨hc_lt, hc_src⟩
  have hle1 : D.lowpt c ≤ D.height (D.edgeDst b) := (D.mem_returnEdges_props hG hb_c).2.2.2.1
  have hhh : D.lowpt c < D.height (D.edgeSrc c) := by
    have := D.tree_height_succ hG hp htree; rw [hc_src, this]; wr_omega
  obtain ⟨b', hb'_c, hb'_h⟩ := D.exists_returnEdge_lowpt hhh
  have hb'_p : b' ∈ D.returnEdges p :=
    D.returnEdges_mono_tree hG hp htree hc_lt hc_src hb'_c (by wr_omega)
  have hle2 : D.lowpt p ≤ D.height (D.edgeDst b') := (D.mem_returnEdges_props hG hb'_p).2.2.2.1
  exact ⟨c, hc_mem, by wr_omega⟩

theorem exists_child_lowpt2 {G : Graph} (hG : G.IsSimple) (D : DfsForest G)
    {p : ℕ} (hp : p < G.m) (htree : D.isTree p = true)
    (hlt : D.lowpt2 p < D.height (D.edgeSrc p)) :
    ∃ c ∈ outSorted D (D.edgeDst p), D.lowpt c = D.lowpt2 p ∨ D.lowpt2 c = D.lowpt2 p := by
  have hout := outSorted_isOutSorted hG D
  have hv : D.edgeDst p < G.n := (D.edge_lt hG hp).2.1
  have hhv := D.tree_height_succ hG hp htree
  obtain ⟨b, hb_mem, hb_h, hlp1_lt_lp2⟩ := D.exists_returnEdge_lowpt2 hlt
  obtain ⟨c, hc_lt, hc_src, hb_c⟩ := D.exists_unique_out_of_mem_returnEdges hG hp htree hb_mem
  have hc_mem : c ∈ outSorted D (D.edgeDst p) := (hout.mem_iff _ hv c).mpr ⟨hc_lt, hc_src⟩
  have hle1 : D.lowpt c ≤ D.height (D.edgeDst b) := (D.mem_returnEdges_props hG hb_c).2.2.2.1
  have hlp_p_le_c : D.lowpt p ≤ D.lowpt c := by
    have hlt_c : D.lowpt c < D.height (D.edgeSrc c) := by rw [hc_src, hhv]; wr_omega
    obtain ⟨b', hb'_c, hb'_h⟩ := D.exists_returnEdge_lowpt hlt_c
    have hb'_p := D.returnEdges_mono_tree hG hp htree hc_lt hc_src hb'_c (by wr_omega)
    have := (D.mem_returnEdges_props hG hb'_p).2.2.2.1; wr_omega
  rcases Nat.eq_or_lt_of_le (show D.lowpt c ≤ D.lowpt2 p by wr_omega) with heq | hlt_c
  · exact ⟨c, hc_mem, Or.inl heq⟩
  · have hlp2_c_le : D.lowpt2 c ≤ D.lowpt2 p := by
      have hmem_h : D.height (D.edgeDst b) ∈ D.returnHeights c :=
        Finset.mem_image.mpr ⟨b, hb_c, rfl⟩
      have hne : D.height (D.edgeDst b) ≠ D.lowpt c := by wr_omega
      have := DfsForest.min2_le_of_mem_ne (H := D.height (D.edgeSrc c)) hmem_h hne
      simpa [DfsForest.lowpt2, hb_h] using this
    have hlp2_c_lt : D.lowpt2 c < D.height (D.edgeSrc c) := by rw [hc_src, hhv]; wr_omega
    obtain ⟨b₂, hb₂_c, hb₂_h, hlt_c2⟩ := D.exists_returnEdge_lowpt2 hlp2_c_lt
    have hb₂_p := D.returnEdges_mono_tree hG hp htree hc_lt hc_src hb₂_c (by wr_omega)
    have hmem_h₂ : D.height (D.edgeDst b₂) ∈ D.returnHeights p :=
      Finset.mem_image.mpr ⟨b₂, hb₂_p, rfl⟩
    have hne₂ : D.height (D.edgeDst b₂) ≠ D.lowpt p := by wr_omega
    have hge := DfsForest.min2_le_of_mem_ne (H := D.height (D.edgeSrc p)) hmem_h₂ hne₂
    have hlp2_p_le : D.lowpt2 p ≤ D.lowpt2 c := by simpa [DfsForest.lowpt2, hb₂_h] using hge
    exact ⟨c, hc_mem, Or.inr (by wr_omega)⟩

/-- `O(1)` witness-based formula for `outBucket D (outSorted D) side u e` when `outSorted D u` has
at least two elements `e₁ :: e₂ :: rest`. -/
theorem outBucket_eq_of_witness {G : Graph} (hG : G.IsSimple) {D : DfsForest G}
    {side : ℕ → Bool} (hlr : D.IsLRPartition side) {w1 w2 : List ℕ}
    {u e e₁ e₂ : ℕ} {rest : List ℕ} (hu : u < G.n)
    (hout_u : outSorted D u = e₁ :: e₂ :: rest) (he_mem : e ∈ outSorted D u)
    (hwe : WitnessOk D w1 w2 e) :
    outBucket D (outSorted D) side u e =
      let lam := D.lowpt e₁
      let hu_val := D.height u
      if e = e₁ ∧ lam < D.lowpt e₂ then 1
      else if lam < D.lowpt e then
        if D.lowpt e < hu_val then (if side (w1.getD e 0) then 0 else 2) else 1
      else
        if D.lowpt2 e < hu_val then (if side (w2.getD e 0) then 0 else 2) else 1 := by
  have hout := outSorted_isOutSorted hG D
  obtain ⟨he_lt, he_src⟩ := (hout.mem_iff u hu e).mp he_mem
  have he₁_mem : e₁ ∈ outSorted D u := by rw [hout_u]; exact List.mem_cons_self ..
  have he₂_mem : e₂ ∈ outSorted D u := by rw [hout_u]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  obtain ⟨he₁_lt, he₁_src⟩ := (hout.mem_iff u hu e₁).mp he₁_mem
  obtain ⟨he₂_lt, he₂_src⟩ := (hout.mem_iff u hu e₂).mp he₂_mem
  have hne_12 : e₁ ≠ e₂ := by
    have hnd := hout.nodup u hu
    rw [hout_u, List.nodup_cons] at hnd
    intro heq; exact hnd.1 (heq ▸ List.mem_cons_self ..)
  wr_set lam := D.lowpt e₁
  have hmin_lam : ∀ x ∈ outSorted D u, lam ≤ D.lowpt x := by
    intro x hx
    have hsorted := hout.sorted u hu
    rw [hout_u] at hx hsorted
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact (D.nestingDepth_le_props ((List.pairwise_cons.mp hsorted).1 x hx')).1
  have hlam_le_e : lam ≤ D.lowpt e := hmin_lam e he_mem
  have hbucket_of_gt : ¬ (e = e₁ ∧ lam < D.lowpt e₂) →
      ∀ b ∈ D.returnEdges e, lam < retH D b →
        outBucket D (outSorted D) side u e = if side b then 0 else 2 := by
    intro hnot b hb hgt
    obtain ⟨e', he', hne', hlp'⟩ : ∃ e' ∈ outSorted D u, e' ≠ e ∧ D.lowpt e' = lam := by
      by_cases he1 : e = e₁
      · subst he1
        have hle12 : lam ≤ D.lowpt e₂ := hmin_lam e₂ he₂_mem
        have hge12 : ¬ lam < D.lowpt e₂ := fun h => hnot ⟨rfl, h⟩
        exact ⟨e₂, he₂_mem, hne_12.symm, by wr_omega⟩
      · exact ⟨e₁, he₁_mem, fun h => he1 h.symm, rfl⟩
    obtain ⟨he'_lt, he'_src⟩ := (hout.mem_iff u hu e').mp he'
    have halike : ∀ x ∈ D.returnEdges e, ∀ y ∈ D.returnEdges e,
        lam < retH D x → lam < retH D y → side x = side y := fun x hx y hy hgx hgy =>
      hlr.alike hu he_lt he'_lt he_src he'_src hne'.symm hx hy (hlp' ▸ hgx) (hlp' ▸ hgy)
    unfold outBucket; rw [hout_u]; dsimp only
    cases hsb : side b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot_t : ¬ ∃ b' ∈ D.returnEdges e, lam < retH D b' ∧ side b' = true := by
        rintro ⟨b', hb', hgt', hst'⟩
        have := halike b hb b' hb' hgt hgt'; rw [hsb, hst'] at this; cases this
      have hex_f : ∃ b' ∈ D.returnEdges e, lam < retH D b' ∧ side b' = false := ⟨b, hb, hgt, hsb⟩
      split_ifs <;> first | rfl | exact absurd ‹_› hnot | exact absurd ‹_› hnot_t | exact absurd hex_f ‹_›
    · simp only [↓reduceIte]
      have hex_t : ∃ b' ∈ D.returnEdges e, lam < retH D b' ∧ side b' = true := ⟨b, hb, hgt, hsb⟩
      split_ifs <;> first | rfl | exact absurd ‹_› hnot | exact absurd hex_t ‹_›
  by_cases huniq : e = e₁ ∧ lam < D.lowpt e₂
  · simp only [huniq, ↓reduceIte]
    unfold outBucket; rw [hout_u]
    simp [huniq.1, show D.lowpt e₁ < D.lowpt e₂ from huniq.2]
  · simp only [huniq, ↓reduceIte]
    by_cases hgt1 : lam < D.lowpt e
    · simp only [hgt1, ↓reduceIte]
      by_cases hlt_h : D.lowpt e < D.height u
      · simp only [hlt_h, ↓reduceIte]
        obtain ⟨hb_mem, hb_ret⟩ := hwe.1 (he_src.symm ▸ hlt_h)
        exact hbucket_of_gt huniq _ hb_mem (by wr_omega)
      · simp only [hlt_h, ↓reduceIte]
        have hno : ¬ ∃ b ∈ D.returnEdges e, lam < retH D b := by
          rintro ⟨b, hb, _⟩
          have hp := D.mem_returnEdges_props hG hb
          rw [he_src] at hp; wr_omega
        unfold outBucket; rw [hout_u]; dsimp only
        split_ifs with h1 h2 h3
        · exact absurd h1 huniq
        · obtain ⟨b, hb, hg, _⟩ := h2; exact absurd ⟨b, hb, hg⟩ hno
        · obtain ⟨b, hb, hg, _⟩ := h3; exact absurd ⟨b, hb, hg⟩ hno
        · rfl
    · simp only [hgt1, ↓reduceIte]
      have heq1 : D.lowpt e = lam := by wr_omega
      by_cases hlt2 : D.lowpt2 e < D.height u
      · simp only [hlt2, ↓reduceIte]
        obtain ⟨_, _, _, hlp1_lt_lp2⟩ := D.exists_returnEdge_lowpt2 (he_src.symm ▸ hlt2)
        obtain ⟨hb_mem, hb_ret⟩ := hwe.2 (he_src.symm ▸ hlt2)
        exact hbucket_of_gt huniq _ hb_mem (by wr_omega)
      · simp only [hlt2, ↓reduceIte]
        have hno : ¬ ∃ b ∈ D.returnEdges e, lam < retH D b := by
          rintro ⟨b, hb, hgt⟩
          have hp := D.mem_returnEdges_props hG hb
          have hmem_h : D.height (D.edgeDst b) ∈ D.returnHeights e :=
            Finset.mem_image.mpr ⟨b, hb, rfl⟩
          have hne : D.height (D.edgeDst b) ≠ D.lowpt e := by rw [retH] at hgt; wr_omega
          have hle := DfsForest.min2_le_of_mem_ne (H := D.height (D.edgeSrc e)) hmem_h hne
          change D.lowpt2 e ≤ D.height (D.edgeDst b) at hle
          rw [he_src] at hp; wr_omega
        unfold outBucket; rw [hout_u]; dsimp only
        split_ifs with h1 h2 h3
        · exact absurd h1 huniq
        · obtain ⟨b, hb, hg, _⟩ := h2; exact absurd ⟨b, hb, hg⟩ hno
        · obtain ⟨b, hb, hg, _⟩ := h3; exact absurd ⟨b, hb, hg⟩ hno
        · rfl

theorem sum_outSorted_postOrder {G : Graph} (hG : G.IsSimple) (D : DfsForest G) :
    (D.postOrder.map fun v => (outSorted D v).length).sum = G.m := by
  have hperm := D.postOrder_perm.map (fun v => (outSorted D v).length)
  rw [hperm.sum_eq]
  have hstart := start_outSorted_n hG D
  simpa [start] using hstart

/-- Pure list representations for the extended tree arrays. -/
def extParentEdgeList {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range G.n).map fun v => (extParentEdge G D v).getD (extM G D)

def extSrcList {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range (extM G D)).map (extSrc G D)

def extDstList {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range (extM G D)).map (extDst G D)

def extKindList {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range (extM G D)).map fun e => if extIsTree G D e then 1 else 2

noncomputable def outExtOffsets {G : Graph} (D : DfsForest G) (side : ℕ → Bool) : List ℕ :=
  offsets G.n (outExt G D (outSorted D) side)

noncomputable def outExtEdges {G : Graph} (D : DfsForest G) (side : ℕ → Bool) : List ℕ :=
  targets G.n (outExt G D (outSorted D) side)

theorem length_extParentEdgeList {G : Graph} (D : DfsForest G) :
    (extParentEdgeList D).length = G.n := by simp [extParentEdgeList]
theorem length_extSrcList {G : Graph} (D : DfsForest G) :
    (extSrcList D).length = extM G D := by simp [extSrcList]
theorem length_extDstList {G : Graph} (D : DfsForest G) :
    (extDstList D).length = extM G D := by simp [extDstList]
theorem length_extKindList {G : Graph} (D : DfsForest G) :
    (extKindList D).length = extM G D := by simp [extKindList]
theorem length_outExtOffsets {G : Graph} (D : DfsForest G) (side : ℕ → Bool) :
    (outExtOffsets D side).length = G.n + 1 := by simp [outExtOffsets, length_offsets]

attribute [sep_len] length_extParentEdgeList length_extSrcList length_extDstList
  length_extKindList length_outExtOffsets

theorem start_outExt_n {G : Graph} (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn : 0 < G.n) :
    start (outExt G D (outSorted D) side) G.n = extM G D := by
  have hpr := primaryRoot_spec (D := D) hG hn
  have hlen : ∀ u < G.n, (outExt G D (outSorted D) side u).length =
      (outSorted D u).length + if u = primaryRoot G D then (extraRoots G D).length else 0 := by
    intro u _
    unfold outExt
    split_ifs
    · simp [(outOrdered_perm D (outSorted D) side u).length_eq, bridgeEdges]
    · simp [(outOrdered_perm D (outSorted D) side u).length_eq]
  have hmap : (List.range G.n).map (fun u => (outExt G D (outSorted D) side u).length) =
      (List.range G.n).map (fun u => (outSorted D u).length +
        if u = primaryRoot G D then (extraRoots G D).length else 0) :=
    List.map_congr_left fun u hu => hlen u (List.mem_range.mp hu)
  unfold start
  rw [hmap, List.sum_map_add]
  have h1 : ((List.range G.n).map fun u => (outSorted D u).length).sum = G.m :=
    start_outSorted_n hG D
  have h2 : ((List.range G.n).map fun u =>
      if u = primaryRoot G D then (extraRoots G D).length else 0).sum = (extraRoots G D).length := by
    have haux : ∀ n a c, a < n → ((List.range n).map fun u => if u = a then c else 0).sum = c := by
      intro n a c ha
      induction n with
      | zero => wr_omega
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · rw [ih hlt, if_neg (by wr_omega)]; wr_omega
        · subst heq
          have hz : ((List.range a).map fun u => if u = a then c else 0).sum = 0 :=
            List.sum_eq_zero fun x hx => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
              rw [List.mem_range] at hu; simp [show u ≠ a by wr_omega]
          rw [hz, if_pos rfl]; wr_omega
    exact haux G.n (primaryRoot G D) (extraRoots G D).length hpr.1
  rw [h1, h2]; rfl

theorem length_outExtEdges {G : Graph} (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn : 0 < G.n) :
    (outExtEdges D side).length = extM G D := by
  rw [outExtEdges, length_targets, start_outExt_n hG D side hn]

theorem outExtOffsets_getElem {G : Graph} (D : DfsForest G) (side : ℕ → Bool) {v : ℕ}
    (hv : v ≤ G.n) :
    (outExtOffsets D side)[v]'(by rw [length_outExtOffsets]; wr_omega) =
      start (outExt G D (outSorted D) side) v := by
  rw [← List.getD_eq_getElem _ 0 (by rw [length_outExtOffsets]; wr_omega)]
  exact offsets_getD (n := G.n) (outExt G D (outSorted D) side) hv

theorem outExtEdges_getElem {G : Graph} (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn : 0 < G.n) {u idx : ℕ} (hu : u < G.n)
    (hidx : idx < (outExt G D (outSorted D) side u).length) :
    (outExtEdges D side)[start (outExt G D (outSorted D) side) u + idx]'(by
      rw [length_outExtEdges hG D side hn]
      have h1 := start_mono (outExt G D (outSorted D) side) (show u + 1 ≤ G.n by wr_omega)
      rw [start_succ] at h1; rw [start_outExt_n hG D side hn] at h1; wr_omega) =
      (outExt G D (outSorted D) side u)[idx]'hidx := by
  unfold outExtEdges
  have h1 := targets_getD hu hidx
  have hlen : (targets G.n (outExt G D (outSorted D) side)).length = extM G D :=
    length_outExtEdges hG D side hn
  have hlt : start (outExt G D (outSorted D) side) u + idx <
      (targets G.n (outExt G D (outSorted D) side)).length := by
    rw [hlen]
    have h2 := start_mono (outExt G D (outSorted D) side) (show u + 1 ≤ G.n by wr_omega)
    rw [start_succ, start_outExt_n hG D side hn] at h2; wr_omega
  rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hidx] at h1
  exact h1

private theorem getD_set_eq {l : List ℕ} {p v : ℕ} (hp : p < l.length) :
    (l.set p v).getD p 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hp]), List.getElem_set_self]

private theorem getD_set_ne {l : List ℕ} {p e v : ℕ} (hne : e ≠ p) :
    (l.set p v).getD e 0 = l.getD e 0 := by
  by_cases he : e < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [he]), List.getD_eq_getElem _ _ he,
      List.getElem_set_ne (Ne.symm hne)]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

/-- Helper for appending a single element into a pre-allocated buffer `buf` at position `pos`:
if `buf.take pos = pref`, setting `buf[pos] := x` gives `.take (pos + 1) = pref ++ [x]`. -/
theorem take_set_append_singleton {buf pref : List ℕ} {pos x : ℕ}
    (hpos : pos < buf.length) (htk : buf.take pos = pref) :
    (buf.set pos x).take (pos + 1) = pref ++ [x] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hpos]), List.getElem_set_self,
    Option.toList_some, List.take_set_of_le le_rfl, htk]

/-! ## 2. `emitTrivialRot` (`G.n ≤ 1`) -/

wram_def emitTrivialRot (h) {
  mem[h] := 2
  mem[h + 1] := 1
  mem[h + 2] := h + 6
  mem[h + 3] := h + 8
  mem[h + 4] := h + 9
  mem[h + 5] := h + 12
  mem[h + 6] := 0
  mem[h + 7] := 1
  mem[h + 8] := 0
  mem[h + 9] := 0
  mem[h + 10] := 1
  mem[h + 11] := 2
  mem[h + 12] := 0
  mem[h + 13] := 1
  return 0
}

/-- Specification of `emitTrivialRot`: writes `trivialRotSystem` into `14` free words at `h`. -/
def emitTrivialRotSpec (w : ℕ) : Spec Unit where
  pre _ args := ⨆ h : ℕ, ⌜args = [h] ∧ h + 14 < 2 ^ w⌝ * Assn.free h 14
  post _ args v := ⨆ h : ℕ, ⌜args = [h] ∧ v = 0⌝ * rotSystem h trivialRotSystem

theorem emitTrivialRot_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitTrivialRot) :
    Meets w p f ((emitTrivialRotSpec w).withCost fun _ _ => 100) := by
  sep_enter _ with hfit
  have hfree : Assn.free h 14 = Assn.list h (List.replicate 14 0) := rfl
  sep_apply hfree
  sep_run
  have h14 : ([2, 1, h + 6, h + 8, h + 9, h + 12, 0, 1, 0, 0, 1, 2, 0, 1] : List ℕ) =
      [2, 1, h + 6, h + 8, h + 9, h + 12] ++ ([0, 1] ++ ([0] ++ ([0, 1, 2] ++ [0, 1]))) := rfl
  have hsplit : Assn.list h [2, 1, h + 6, h + 8, h + 9, h + 12, 0, 1, 0, 0, 1, 2, 0, 1] =
      Assn.list h [2, 1, h + 6, h + 8, h + 9, h + 12] *
      Assn.list (h + 6) [0, 1] *
      Assn.list (h + 8) [0] *
      Assn.list (h + 9) [0, 1, 2] *
      Assn.list (h + 12) [0, 1] := by
    rw [h14, Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append]
    simp only [List.length_cons, List.length_nil]
    ac_rfl
  have he1 : edgeCells trivialRotSystem.ends = [0, 1] := rfl
  have he2 : trivialRotSystem.isOrig.map Bool.toNat = [0] := rfl
  have he3 : trivialRotSystem.rotOffsets = [0, 1, 2] := by decide
  have he4 : trivialRotSystem.rot.flatten = [0, 1] := rfl
  sep_apply hsplit
  unfold rotSystem
  rw [he1, he2, he3, he4]
  sep_entail

/-! ## 3. `scanWitnesses` and `computeWitnesses` -/

/-- Pure fold for `lp1E[p]` over the first `r` children of `v` in `outSorted D v`. -/
noncomputable def foldWit1 {G : Graph} (D : DfsForest G) (w1 : List ℕ) (v p : ℕ) : ℕ → ℕ
  | 0 => w1.getD p 0
  | r + 1 =>
    let c := (outSorted D v).getD r 0
    if D.lowpt c = D.lowpt p then w1.getD c 0 else foldWit1 D w1 v p r

/-- Pure fold for `lp2E[p]` over the first `r` children of `v` in `outSorted D v`. -/
noncomputable def foldWit2 {G : Graph} (D : DfsForest G) (w1 w2 : List ℕ) (v p : ℕ) : ℕ → ℕ
  | 0 => w2.getD p 0
  | r + 1 =>
    let c := (outSorted D v).getD r 0
    let mid := if D.lowpt c = D.lowpt2 p then w1.getD c 0 else foldWit2 D w1 w2 v p r
    if D.lowpt2 c = D.lowpt2 p then w2.getD c 0 else mid

theorem foldWit1_spec {G : Graph} (hG : G.IsSimple) (D : DfsForest G) {w1 w2 : List ℕ}
    {p : ℕ} (hp : p < G.m) (htree : D.isTree p = true)
    (hwc : ∀ c ∈ outSorted D (D.edgeDst p), WitnessOk D w1 w2 c)
    (hlt : D.lowpt p < D.height (D.edgeSrc p)) :
    ∀ r ≤ (outSorted D (D.edgeDst p)).length,
      (∃ c ∈ (outSorted D (D.edgeDst p)).take r, D.lowpt c = D.lowpt p) →
      foldWit1 D w1 (D.edgeDst p) p r ∈ D.returnEdges p ∧
      retH D (foldWit1 D w1 (D.edgeDst p) p r) = D.lowpt p := by
  have hout := outSorted_isOutSorted hG D
  have hv := (D.edge_lt hG hp).2.1
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    intro hex
    simp only [foldWit1]
    wr_set cv := (outSorted D (D.edgeDst p)).getD r 0
    have hcv_mem : cv ∈ outSorted D (D.edgeDst p) := by
      dsimp only [cv]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega)
    obtain ⟨hcv_lt, hcv_src⟩ := (hout.mem_iff _ hv cv).mp hcv_mem
    split_ifs with h1
    · have ht := witness_transfer_lp1 hG D hp htree hcv_lt hcv_src (hwc cv hcv_mem) (by wr_omega)
      rw [h1] at ht; exact ht
    · apply ih (by wr_omega)
      obtain ⟨c', hc', hlp'⟩ := hex
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
        List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hprev | heq
      · exact ⟨c', hprev, hlp'⟩
      · have hcv_eq : cv = (outSorted D (D.edgeDst p))[r]'(by wr_omega) :=
          List.getD_eq_getElem _ _ (by wr_omega)
        rw [heq, ← hcv_eq] at hlp'; exact absurd hlp' h1

theorem foldWit2_spec {G : Graph} (hG : G.IsSimple) (D : DfsForest G) {w1 w2 : List ℕ}
    {p : ℕ} (hp : p < G.m) (htree : D.isTree p = true)
    (hwc : ∀ c ∈ outSorted D (D.edgeDst p), WitnessOk D w1 w2 c)
    (hlt : D.lowpt2 p < D.height (D.edgeSrc p)) :
    ∀ r ≤ (outSorted D (D.edgeDst p)).length,
      (∃ c ∈ (outSorted D (D.edgeDst p)).take r,
        D.lowpt c = D.lowpt2 p ∨ D.lowpt2 c = D.lowpt2 p) →
      foldWit2 D w1 w2 (D.edgeDst p) p r ∈ D.returnEdges p ∧
      retH D (foldWit2 D w1 w2 (D.edgeDst p) p r) = D.lowpt2 p := by
  have hout := outSorted_isOutSorted hG D
  have hv := (D.edge_lt hG hp).2.1
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    intro hex
    simp only [foldWit2]
    wr_set cv := (outSorted D (D.edgeDst p)).getD r 0
    have hcv_mem : cv ∈ outSorted D (D.edgeDst p) := by
      dsimp only [cv]; rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega)
    obtain ⟨hcv_lt, hcv_src⟩ := (hout.mem_iff _ hv cv).mp hcv_mem
    split_ifs with h2 h1
    · have ht := witness_transfer_lp2 hG D hp htree hcv_lt hcv_src (hwc cv hcv_mem) (by wr_omega)
      rw [h2] at ht; exact ht
    · have ht := witness_transfer_lp1 hG D hp htree hcv_lt hcv_src (hwc cv hcv_mem) (by wr_omega)
      rw [h1] at ht; exact ht
    · apply ih (by wr_omega)
      obtain ⟨c', hc', hlp'⟩ := hex
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
        List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hprev | heq
      · exact ⟨c', hprev, hlp'⟩
      · have hcv_eq : cv = (outSorted D (D.edgeDst p))[r]'(by wr_omega) :=
          List.getD_eq_getElem _ _ (by wr_omega)
        rw [heq, ← hcv_eq] at hlp'
        rcases hlp' with hl1 | hl2
        · exact absurd hl1 h1
        · exact absurd hl2 h2

wram_def scanWitnesses (outOff, outE, lp1, lp2, lp1E, lp2E, v, p, t1, t2) {
  lo := mem[outOff + v]
  hi := mem[outOff + v + 1]
  for k in lo .. hi {
    c := mem[outE + k]
    c1 := mem[lp1 + c]
    if c1 == t1 {
      mem[lp1E + p] := mem[lp1E + c]
    }
    if c1 == t2 {
      mem[lp2E + p] := mem[lp1E + c]
    }
    c2 := mem[lp2 + c]
    if c2 == t2 {
      mem[lp2E + p] := mem[lp2E + c]
    }
  }
  return 0
}

/-- Specification of `scanWitnesses`. -/
def scanWitnessesSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × List ℕ × List ℕ × ℕ) where
  pre := fun ⟨G, D, w1, w2, p⟩ args =>
    ⨆ (outOff : ℕ) (outE : ℕ) (lp1 : ℕ) (lp2 : ℕ) (lp1E : ℕ) (lp2E : ℕ),
      ⌜args = [outOff, outE, lp1, lp2, lp1E, lp2E, D.edgeDst p, p, D.lowpt p, D.lowpt2 p] ∧
        G.IsSimple ∧ p < G.m ∧ D.isTree p = true ∧
        w1.length = G.m ∧ w2.length = G.m ∧
        (∀ c ∈ outSorted D (D.edgeDst p), WitnessOk D w1 w2 c) ∧
        1 < 2 ^ w⌝ *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list lp1E w1 * Assn.list lp2E w2
  post := fun ⟨G, D, w1, w2, p⟩ args res =>
    ⨆ (outOff : ℕ) (outE : ℕ) (lp1 : ℕ) (lp2 : ℕ) (lp1E : ℕ) (lp2E : ℕ)
      (w1' : List ℕ) (w2' : List ℕ),
      ⌜args = [outOff, outE, lp1, lp2, lp1E, lp2E, D.edgeDst p, p, D.lowpt p, D.lowpt2 p] ∧
        res = 0 ∧ w1'.length = G.m ∧ w2'.length = G.m ∧
        (∀ e < G.m, e ≠ p → w1'.getD e 0 = w1.getD e 0) ∧
        (∀ e < G.m, e ≠ p → w2'.getD e 0 = w2.getD e 0) ∧
        WitnessOk D w1' w2' p⌝ *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list lp1E w1' * Assn.list lp2E w2'

set_option maxHeartbeats 800000 in
theorem scanWitnesses_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some scanWitnesses) :
    Meets w p f ((scanWitnessesSpec w).withCost fun x _ =>
      100 * (outSorted x.2.1 (x.2.1.edgeDst x.2.2.2.2)).length + 40) := by
  sep_enter ⟨G, D, w1, w2, pe⟩ with hG hpe htree hw1 hw2 hwc hw
  have hout := outSorted_isOutSorted hG D
  have houtE_len := length_outSortedEdges hG D
  have hv_lt : D.edgeDst pe < G.n := (D.edge_lt hG hpe).2.1
  have hsrc_ne_dst : D.edgeSrc pe ≠ D.edgeDst pe := (D.edge_lt hG hpe).2.2
  have hlo_le_hi : start (outSorted D) (D.edgeDst pe) ≤ start (outSorted D) (D.edgeDst pe + 1) := by
    rw [start_succ]; wr_omega
  sep_step -- lo := mem[outOff + v]
  sep_step -- hi := mem[outOff + v + 1]
  have hlo_eq : lo = start (outSorted D) (D.edgeDst pe) := by
    rw [hlo]; exact outSortedOffsets_getElem D (by wr_omega)
  have hhi_eq : hi = start (outSorted D) (D.edgeDst pe + 1) := by
    rw [hhi]; exact outSortedOffsets_getElem D (by wr_omega)
  rw [hlo_eq, hhi_eq]
  sep_for
    (fun k (t : ℕ × ℕ × ℕ) =>
      let r := k - start (outSorted D) (D.edgeDst pe)
      ⟨[outOff, outE, lp1, lp2, lp1E, lp2E, D.edgeDst pe, pe, D.lowpt pe, D.lowpt2 pe,
          start (outSorted D) (D.edgeDst pe), start (outSorted D) (D.edgeDst pe + 1),
          k, t.1, t.2.1, t.2.2],
        start (outSorted D) (D.edgeDst pe) ≤ k ∧ k ≤ start (outSorted D) (D.edgeDst pe + 1),
        80 * (start (outSorted D) (D.edgeDst pe + 1) - k) + 4,
        [Assn.list outOff (outSortedOffsets D), Assn.list outE (outSortedEdges D),
          Assn.list lp1 (lowptList D), Assn.list lp2 (lowpt2List D),
          Assn.list lp1E (w1.set pe (foldWit1 D w1 (D.edgeDst pe) pe r)),
          Assn.list lp2E (w2.set pe (foldWit2 D w1 w2 (D.edgeDst pe) pe r))]⟩)
    with ⟨c0, c1_0, c2_0⟩
  · wr_set idx := k - start (outSorted D) (D.edgeDst pe)
    have hidx_lt : idx < (outSorted D (D.edgeDst pe)).length := by
      have := start_succ (outSorted D) (D.edgeDst pe); wr_omega
    wr_set cv := (outSorted D (D.edgeDst pe))[idx]'hidx_lt
    have hcv_mem : cv ∈ outSorted D (D.edgeDst pe) := List.getElem_mem hidx_lt
    obtain ⟨hcv_lt, hcv_src⟩ := (hout.mem_iff _ hv_lt cv).mp hcv_mem
    have hcv_ne_pe : cv ≠ pe := fun h => hsrc_ne_dst (h ▸ hcv_src)
    have hk_lt_m : k < G.m := by
      have := start_outSorted_le hG D (show D.edgeDst pe + 1 ≤ G.n by wr_omega); wr_omega
    have hcv_getD : (outSorted D (D.edgeDst pe)).getD idx 0 = cv := List.getD_eq_getElem _ _ hidx_lt
    have hsucc : k + 1 - start (outSorted D) (D.edgeDst pe) = idx + 1 := by wr_omega
    have hf1_step : foldWit1 D w1 (D.edgeDst pe) pe (k + 1 - start (outSorted D) (D.edgeDst pe)) =
        if D.lowpt cv = D.lowpt pe then w1.getD cv 0
        else foldWit1 D w1 (D.edgeDst pe) pe idx := by
      rw [hsucc]; simp only [foldWit1, hcv_getD]
    have hf2_step : foldWit2 D w1 w2 (D.edgeDst pe) pe (k + 1 - start (outSorted D) (D.edgeDst pe)) =
        let mid := if D.lowpt cv = D.lowpt2 pe then w1.getD cv 0
          else foldWit2 D w1 w2 (D.edgeDst pe) pe idx
        if D.lowpt2 cv = D.lowpt2 pe then w2.getD cv 0 else mid := by
      rw [hsucc]; simp only [foldWit2, hcv_getD]
    have hw1_cv : ∀ x, (w1.set pe x)[cv]'(by simp [hw1]; exact hcv_lt) = w1.getD cv 0 := fun x => by
      rw [List.getElem_set_ne (Ne.symm hcv_ne_pe), List.getD_eq_getElem _ _ (by wr_omega)]
    have hw2_cv : ∀ x, (w2.set pe x)[cv]'(by simp [hw2]; exact hcv_lt) = w2.getD cv 0 := fun x => by
      rw [List.getElem_set_ne (Ne.symm hcv_ne_pe), List.getD_eq_getElem _ _ (by wr_omega)]
    have hlp2_cv : (lowpt2List D)[cv]'(by simp [lowpt2List]; exact hcv_lt) = D.lowpt2 cv := by
      simp [lowpt2List]
    sep_step -- c := mem[outE + k]
    have hc_eq : c = cv := by
      rw [hc]
      simpa [show start (outSorted D) (D.edgeDst pe) + idx = k by wr_omega] using
        outSortedEdges_getElem hG D hv_lt hidx_lt
    subst hc_eq
    sep_step -- c1 := mem[lp1 + c]
    have hc1_eq : c1 = D.lowpt cv := by simpa [lowptList] using hc1
    subst hc1_eq
    sep_run
    all_goals (
      try rw [hlp2_cv] at hc2
      try subst hc2
      try rw [hf1_step]
      try rw [hf2_step]
      try simp only [hw1_cv, hw2_cv, List.set_set]
      split_ifs <;> first | rfl | wr_omega)
  · have hlen_eq : start (outSorted D) (D.edgeDst pe + 1) - start (outSorted D) (D.edgeDst pe) =
        (outSorted D (D.edgeDst pe)).length := by rw [start_succ, Nat.add_sub_cancel_left]
    have hw_pe : WitnessOk D
        (w1.set pe (foldWit1 D w1 (D.edgeDst pe) pe (start (outSorted D) (D.edgeDst pe + 1) - start (outSorted D) (D.edgeDst pe))))
        (w2.set pe (foldWit2 D w1 w2 (D.edgeDst pe) pe (start (outSorted D) (D.edgeDst pe + 1) - start (outSorted D) (D.edgeDst pe))))
        pe := by
      rw [hlen_eq]
      constructor
      · intro hlt
        rw [getD_set_eq (by wr_omega)]
        exact foldWit1_spec hG D hpe htree hwc hlt _ le_rfl (by
          rw [List.take_length]; exact exists_child_lowpt hG D hpe htree hlt)
      · intro hlt
        rw [getD_set_eq (by wr_omega)]
        exact foldWit2_spec hG D hpe htree hwc hlt _ le_rfl (by
          rw [List.take_length]; exact exists_child_lowpt2 hG D hpe htree hlt)
    have hpres1 : ∀ e < G.m, e ≠ pe →
        (w1.set pe (foldWit1 D w1 (D.edgeDst pe) pe (start (outSorted D) (D.edgeDst pe + 1) - start (outSorted D) (D.edgeDst pe)))).getD e 0 =
          w1.getD e 0 := fun _ _ hne => getD_set_ne hne
    have hpres2 : ∀ e < G.m, e ≠ pe →
        (w2.set pe (foldWit2 D w1 w2 (D.edgeDst pe) pe (start (outSorted D) (D.edgeDst pe + 1) - start (outSorted D) (D.edgeDst pe)))).getD e 0 =
          w2.getD e 0 := fun _ _ hne => getD_set_ne hne
    sep_run
  · rw [Nat.sub_self]; simp only [foldWit1]
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.set_getElem_self]
  · rw [Nat.sub_self]; simp only [foldWit2]
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.set_getElem_self]
  · have := start_succ (outSorted D) (D.edgeDst pe); wr_omega

wram_def computeWitnesses (scanP : ℕ)
    (pe, ekind, lp1, lp2, outOff, outE, post, lp1E, lp2E, n, m) {
  for e in 0 .. m {
    if mem[ekind + e] == 1 {
      mem[lp1E + e] := m
    } else {
      mem[lp1E + e] := e
    }
    mem[lp2E + e] := m
  }
  for idx in 0 .. n {
    v := mem[post + idx]
    p := mem[pe + v]
    if p < m {
      t1 := mem[lp1 + p]
      t2 := mem[lp2 + p]
      r := scanP(outOff, outE, lp1, lp2, lp1E, lp2E, v, p, t1, t2)
      skip
    } else {
      skip
    }
  }
  return 0
}

/-- Specification of `computeWitnesses`: fills `(lp1E, lp2E)` with valid witnesses for all `e < G.m`. -/
def computeWitnessesSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × List ℕ × List ℕ) where
  pre := fun ⟨G, D, w1_0, w2_0⟩ args =>
    ⨆ (pe : ℕ) (ekind : ℕ) (lp1 : ℕ) (lp2 : ℕ) (outOff : ℕ) (outE : ℕ) (post : ℕ)
      (lp1E : ℕ) (lp2E : ℕ),
      ⌜args = [pe, ekind, lp1, lp2, outOff, outE, post, lp1E, lp2E, G.n, G.m] ∧
        G.IsSimple ∧ w1_0.length = G.m ∧ w2_0.length = G.m ∧
        G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pe (parentEdgeList D) * Assn.list ekind (edgeKindList D) *
      Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list post D.postOrder * Assn.list lp1E w1_0 * Assn.list lp2E w2_0
  post := fun ⟨G, D, _, _⟩ args res =>
    ⨆ (pe : ℕ) (ekind : ℕ) (lp1 : ℕ) (lp2 : ℕ) (outOff : ℕ) (outE : ℕ) (post : ℕ)
      (lp1E : ℕ) (lp2E : ℕ) (w1 : List ℕ) (w2 : List ℕ),
      ⌜args = [pe, ekind, lp1, lp2, outOff, outE, post, lp1E, lp2E, G.n, G.m] ∧
        res = 0 ∧ w1.length = G.m ∧ w2.length = G.m ∧
        (∀ e < G.m, WitnessOk D w1 w2 e)⌝ *
      Assn.list pe (parentEdgeList D) * Assn.list ekind (edgeKindList D) *
      Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list post D.postOrder * Assn.list lp1E w1 * Assn.list lp2E w2

private def initW1List {G : Graph} (D : DfsForest G) : List ℕ :=
  (List.range G.m).map fun e => if D.isTree e then G.m else e

/-- Loop state for the postorder sweep in `computeWitnesses`. -/
structure CompWitState where
  w1 : List ℕ
  w2 : List ℕ
  v : ℕ
  p : ℕ
  t1 : ℕ
  t2 : ℕ
  r : ℕ

def compWitMem {G : Graph} (pe ekind lp1 lp2 outOff outE post lp1E lp2E : ℕ)
    (D : DfsForest G) (st : CompWitState) : Assn :=
  Assn.list pe (parentEdgeList D) * Assn.list ekind (edgeKindList D) *
  Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
  Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
  Assn.list post D.postOrder * Assn.list lp1E st.w1 * Assn.list lp2E st.w2

structure CompWitInv {G : Graph} (D : DfsForest G) (idx : ℕ) (st : CompWitState) : Prop where
  idx_le : idx ≤ G.n
  w1_len : st.w1.length = G.m
  w2_len : st.w2.length = G.m
  ok : ∀ e < G.m,
    (D.isTree e = false ∨ ∃ j < idx, D.postOrder.getD j 0 = D.edgeDst e) →
    WitnessOk D st.w1 st.w2 e

/-- Remaining child-scan work from postorder index `idx` onward. -/
private noncomputable def remWitWork {G : Graph} (D : DfsForest G) (idx : ℕ) : ℕ :=
  ((D.postOrder.drop idx).map fun v => (outSorted D v).length).sum

set_option maxHeartbeats 800000 in
theorem computeWitnesses_meets {w : ℕ} {p : Program} {f scanP : ℕ}
    (hp : p.procs[f]? = some (computeWitnesses scanP))
    (hscan : Meets w p scanP ((scanWitnessesSpec w).withCost fun x _ =>
      100 * (outSorted x.2.1 (x.2.1.edgeDst x.2.2.2.2)).length + 40)) :
    Meets w p f ((computeWitnessesSpec w).withCost fun x _ => 160 * x.1.m + 140 * x.1.n + 140) := by
  sep_enter ⟨G, D, w1_0, w2_0⟩ with hG hw10 hw20 hmfit hw
  have hout := outSorted_isOutSorted hG D
  have hpost_len : D.postOrder.length = G.n := by simpa using D.postOrder_perm.length_eq
  have hpost_nd : D.postOrder.Nodup := D.postOrder_perm.nodup_iff.mpr List.nodup_range
  have hsum_post : remWitWork D 0 = G.m := by
    simp [remWitWork, sum_outSorted_postOrder hG D]
  -- Loop 1: initialize `lp1E` and `lp2E`
  sep_for
    (fun e =>
      ⟨[pe, ekind, lp1, lp2, outOff, outE, post, lp1E, lp2E, G.n, G.m, e, 0, 0, 0, 0, 0, 0],
        e ≤ G.m,
        40 * (G.m - e) + 100 * G.m + 130 * G.n + 80,
        [Assn.list pe (parentEdgeList D), Assn.list ekind (edgeKindList D),
          Assn.list lp1 (lowptList D), Assn.list lp2 (lowpt2List D),
          Assn.list outOff (outSortedOffsets D), Assn.list outE (outSortedEdges D),
          Assn.list post D.postOrder,
          Assn.list lp1E ((initW1List D).take e ++ w1_0.drop e),
          Assn.list lp2E ((List.replicate G.m G.m).take e ++ w2_0.drop e)]⟩)
  · have hlen_init : (initW1List D).length = G.m := by simp [initW1List]
    have hek : (edgeKindList D)[e]'(by simp [edgeKindList]; exact hhi) = if D.isTree e then 1 else 2 := by
      simp [edgeKindList]
    sep_run
    · refine set_take_append_drop (by rw [hlen_init]; exact hhi) (by rw [hlen_init, hw10]) ?_
      have ht : D.isTree e = true := by rw [hek] at hcond; cases h : D.isTree e <;> simp [h] at hcond ⊢
      simp [initW1List, ht]
    · exact set_take_append_drop (by simp [hhi]) (by simp [hw20]) (by simp [hhi])
    · refine set_take_append_drop (by rw [hlen_init]; exact hhi) (by rw [hlen_init, hw10]) ?_
      have hf : D.isTree e = false := by rw [hek] at hcond; cases h : D.isTree e <;> simp [h] at hcond ⊢
      simp [initW1List, hf]
    · exact set_take_append_drop (by simp [hhi]) (by simp [hw20]) (by simp [hhi])
  · -- After Loop 1: `lp1E = initW1List D`, `lp2E = List.replicate G.m G.m`
    have hlen_init : (initW1List D).length = G.m := by simp [initW1List]
    have htk1 : (initW1List D).take G.m ++ w1_0.drop G.m = initW1List D := by
      rw [← hlen_init, List.take_length, hlen_init, ← hw10, List.drop_length, List.append_nil]
    have htk2 : (List.replicate G.m G.m).take G.m ++ w2_0.drop G.m = List.replicate G.m G.m := by
      rw [show (List.replicate G.m G.m).take G.m = List.replicate G.m G.m by simp,
        ← hw20, List.drop_length, List.append_nil]
    rw [htk1, htk2]
    wr_set st0 : CompWitState := ⟨initW1List D, List.replicate G.m G.m, 0, 0, 0, 0, 0⟩
    have hfold0 :
        Assn.list pe (parentEdgeList D) * Assn.list ekind (edgeKindList D) *
        Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
        Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
        Assn.list post D.postOrder *
        Assn.list lp1E (initW1List D) * Assn.list lp2E (List.replicate G.m G.m) =
        compWitMem pe ekind lp1 lp2 outOff outE post lp1E lp2E D st0 := rfl
    have hinv0_w : CompWitInv D 0 st0 := by
      refine ⟨Nat.zero_le _, by simp [st0, initW1List], by simp [st0], fun e he hcond_e => ?_⟩
      rcases hcond_e with hbk | ⟨j, hj, _⟩
      · apply witnessOk_back hG D he hbk
        rw [List.getD_eq_getElem _ _ (by simp [st0, initW1List]; exact he)]
        simp [st0, initW1List, hbk]
      · wr_omega
    sep_apply hfold0
    -- Loop 2: sweep `idx in 0 .. n`
    sep_for
      (fun idx (st : CompWitState) =>
        ⟨[pe, ekind, lp1, lp2, outOff, outE, post, lp1E, lp2E, G.n, G.m, G.m,
            idx, st.v, st.p, st.t1, st.t2, st.r],
          CompWitInv D idx st,
          100 * remWitWork D idx + 110 * (G.n - idx) + 20,
          [compWitMem pe ekind lp1 lp2 outOff outE post lp1E lp2E D st]⟩)
      with st
    · have hunf : compWitMem pe ekind lp1 lp2 outOff outE post lp1E lp2E D st =
          Assn.list pe (parentEdgeList D) * Assn.list ekind (edgeKindList D) *
          Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
          Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
          Assn.list post D.postOrder * Assn.list lp1E st.w1 * Assn.list lp2E st.w2 := rfl
      sep_apply hunf
      wr_set vv := D.postOrder[idx]'(by wr_omega)
      have hvv_lt : vv < G.n :=
        List.mem_range.mp (D.postOrder_perm.mem_iff.mp (List.getElem_mem (by wr_omega)))
      have hrem_step : remWitWork D idx = (outSorted D vv).length + remWitWork D (idx + 1) := by
        unfold remWitWork
        rw [List.drop_eq_getElem_cons (by wr_omega), List.map_cons, List.sum_cons]
      have hidxOf_vv : D.postOrder.idxOf vv = idx :=
        List.Nodup.idxOf_getElem hpost_nd idx (by wr_omega)
      sep_step -- v := mem[post + idx]
      subst hv
      sep_step -- p := mem[pe + v]
      have hp_eq : p_1 = (D.parentEdge vv).getD G.m := by simpa [parentEdgeList] using hp_1
      sep_step -- if p < m
      · cases hpe_v : D.parentEdge vv with
        | none => rw [hpe_v] at hp_eq; simp at hp_eq; wr_omega
        | some pe_v =>
          rw [hpe_v] at hp_eq; simp only [Option.getD_some] at hp_eq
          have hps := D.parentEdge_spec vv hvv_lt; rw [hpe_v] at hps
          obtain ⟨hpe_lt, hpe_tree, hpe_dst, _⟩ := hps
          have hwc_v : ∀ c ∈ outSorted D (D.edgeDst pe_v), WitnessOk D st.w1 st.w2 c := by
            intro c hc
            rw [hpe_dst] at hc
            obtain ⟨hc_lt, hc_src⟩ := (hout.mem_iff vv hvv_lt c).mp hc
            apply hinv_1.ok c hc_lt
            cases hct : D.isTree c with
            | false => exact Or.inl rfl
            | true =>
              right
              have hlt_idx := D.postOrder_child_lt c hc_lt hct
              rw [hc_src, hidxOf_vv] at hlt_idx
              have hdst_lt := (D.edge_lt hG hc_lt).2.1
              have hmem_dst : D.edgeDst c ∈ D.postOrder :=
                D.postOrder_perm.mem_iff.mpr (List.mem_range.mpr hdst_lt)
              refine ⟨D.postOrder.idxOf (D.edgeDst c), hlt_idx, ?_⟩
              rw [List.getD_eq_getElem _ _ (by wr_omega)]
              exact List.getElem_idxOf (by wr_omega)
          have hw1_l := hinv_1.w1_len; have hw2_l := hinv_1.w2_len
          rw [hp_eq]
          sep_step -- t1 := mem[lp1 + p]
          sep_step -- t2 := mem[lp2 + p]
          have ht1_eq : t1 = D.lowpt pe_v := by simpa [lowptList] using ht1
          have ht2_eq : t2 = D.lowpt2 pe_v := by simpa [lowpt2List] using ht2
          rw [ht1_eq, ht2_eq, show D.postOrder[idx]'(by wr_omega) = D.edgeDst pe_v from hpe_dst.symm]
          sep_step from ⟨G, D, st.w1, st.w2, pe_v⟩
          wr_set st' : CompWitState := ⟨w1', w2', vv, pe_v, D.lowpt pe_v, D.lowpt2 pe_v, 0⟩
          have hfold' :
              Assn.list pe (parentEdgeList D) * Assn.list ekind (edgeKindList D) *
              Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
              Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
              Assn.list post D.postOrder * Assn.list lp1E w1' * Assn.list lp2E w2' =
              compWitMem pe ekind lp1 lp2 outOff outE post lp1E lp2E D st' := rfl
          have hnext_inv : CompWitInv D (idx + 1) st' := by
            refine ⟨by wr_omega, by assumption, by assumption, fun e he hcond_e => ?_⟩
            by_cases hep : e = pe_v
            · subst hep; assumption
            · have hw_prev : WitnessOk D st.w1 st.w2 e := by
                apply hinv_1.ok e he
                rcases hcond_e with hbk | ⟨j, hj, hj_eq⟩
                · exact Or.inl hbk
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                  · exact Or.inr ⟨j, hlt, hj_eq⟩
                  · cases het : D.isTree e with
                    | false => exact Or.inl rfl
                    | true =>
                      exfalso
                      have hdst_vv : D.edgeDst e = vv := by
                        rw [List.getD_eq_getElem _ _ (by wr_omega)] at hj_eq; exact hj_eq.symm
                      have htp := D.tree_parent e he het
                      rw [hdst_vv, hpe_v] at htp
                      exact hep (Option.some.inj htp).symm
              constructor
              · intro hlt; rw [‹∀ e < G.m, e ≠ pe_v → w1'.getD e 0 = st.w1.getD e 0› e he hep]
                exact hw_prev.1 hlt
              · intro hlt; rw [‹∀ e < G.m, e ≠ pe_v → w2'.getD e 0 = st.w2.getD e 0› e he hep]
                exact hw_prev.2 hlt
          sep_apply hfold'
          rw [hpe_dst]
          sep_step -- skip
      · -- `vv` is a root (`D.parentEdge vv = none`): no tree edge ends at `vv`
        have hpe_none : D.parentEdge vv = none := by
          cases hpe_v : D.parentEdge vv with
          | none => rfl
          | some e =>
            have hps := D.parentEdge_spec vv hvv_lt; rw [hpe_v] at hps hp_eq
            simp at hp_eq; wr_omega
        wr_set st' : CompWitState := ⟨st.w1, st.w2, vv, G.m, st.t1, st.t2, st.r⟩
        have hfold' :
            Assn.list pe (parentEdgeList D) * Assn.list ekind (edgeKindList D) *
            Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
            Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
            Assn.list post D.postOrder * Assn.list lp1E st.w1 * Assn.list lp2E st.w2 =
            compWitMem pe ekind lp1 lp2 outOff outE post lp1E lp2E D st' := rfl
        have hnext_inv : CompWitInv D (idx + 1) st' := by
          refine ⟨by wr_omega, hinv_1.w1_len, hinv_1.w2_len, fun e he hcond_e => ?_⟩
          apply hinv_1.ok e he
          rcases hcond_e with hbk | ⟨j, hj, hj_eq⟩
          · exact Or.inl hbk
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact Or.inr ⟨j, hlt, hj_eq⟩
            · cases het : D.isTree e with
              | false => exact Or.inl rfl
              | true =>
                exfalso
                have hdst_vv : D.edgeDst e = vv := by
                  rw [List.getD_eq_getElem _ _ (by wr_omega)] at hj_eq; exact hj_eq.symm
                have htp := D.tree_parent e he het
                rw [hdst_vv, hpe_none] at htp; cases htp
        have hp_m : p_1 = G.m := by rw [hp_eq, hpe_none]; rfl
        rw [hp_m]
        sep_apply hfold'
        sep_step -- skip
    · -- Post Loop 2 (`idx = G.n`): every `e < G.m` satisfies `WitnessOk`!
      have hunf : compWitMem pe ekind lp1 lp2 outOff outE post lp1E lp2E D st =
          Assn.list pe (parentEdgeList D) * Assn.list ekind (edgeKindList D) *
          Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
          Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
          Assn.list post D.postOrder * Assn.list lp1E st.w1 * Assn.list lp2E st.w2 := rfl
      sep_apply hunf
      have hall : ∀ e < G.m, WitnessOk D st.w1 st.w2 e := by
        intro e he
        apply hinv_1.ok e he
        right
        have hdst_lt := (D.edge_lt hG he).2.1
        have hmem := D.postOrder_perm.mem_iff.mpr (List.mem_range.mpr hdst_lt)
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨j, by wr_omega, by rw [List.getD_eq_getElem _ _ hj]; exact hj_eq⟩
      have hw1_f := hinv_1.w1_len; have hw2_f := hinv_1.w2_len
      sep_run

/-! ## 4. `evalBucket` (`O(1)` bucket classification) -/

wram_def evalBucket (lp1, lp2, lp1E, lp2E, side, e, e1, lam, uniq, hu) {
  if e == e1 {
    if uniq == 1 {
      return 1
    }
  }
  l1 := mem[lp1 + e]
  if lam < l1 {
    if l1 < hu {
      b := mem[lp1E + e]
      if mem[side + b] == 1 {
        return 0
      } else {
        return 2
      }
    } else {
      return 1
    }
  } else {
    l2 := mem[lp2 + e]
    if l2 < hu {
      b := mem[lp2E + e]
      if mem[side + b] == 1 {
        return 0
      } else {
        return 2
      }
    } else {
      return 1
    }
  }
}

/-- Specification of `evalBucket`. -/
def evalBucketSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × (ℕ → Bool) × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun ⟨G, D, side, w1, w2, u, e, e₁, e₂, rest⟩ args =>
    ⨆ (lp1 : ℕ) (lp2 : ℕ) (lp1E : ℕ) (lp2E : ℕ) (sideA : ℕ),
      ⌜args = [lp1, lp2, lp1E, lp2E, sideA, e, e₁, D.lowpt e₁,
          (if D.lowpt e₁ < D.lowpt e₂ then 1 else 0), D.height u] ∧
        G.IsSimple ∧ D.IsLRPartition side ∧ u < G.n ∧
        outSorted D u = e₁ :: e₂ :: rest ∧ e ∈ outSorted D u ∧
        w1.length = G.m ∧ w2.length = G.m ∧ WitnessOk D w1 w2 e ∧ 2 < 2 ^ w⌝ *
      Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side)
  post := fun ⟨G, D, side, w1, w2, u, e, e₁, e₂, _⟩ args res =>
    ⨆ (lp1 : ℕ) (lp2 : ℕ) (lp1E : ℕ) (lp2E : ℕ) (sideA : ℕ),
      ⌜args = [lp1, lp2, lp1E, lp2E, sideA, e, e₁, D.lowpt e₁,
          (if D.lowpt e₁ < D.lowpt e₂ then 1 else 0), D.height u] ∧
        res = outBucket D (outSorted D) side u e⌝ *
      Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side)

theorem evalBucket_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some evalBucket) :
    Meets w p f ((evalBucketSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨G, D, side, w1, w2, u, e, e₁, e₂, rest⟩ with hG hlr hu hout_u he_mem hw1 hw2 hwe hw
  have hout := outSorted_isOutSorted hG D
  obtain ⟨he_lt, he_src⟩ := (hout.mem_iff u hu e).mp he_mem
  have hformula := outBucket_eq_of_witness hG hlr hu hout_u he_mem hwe
  have hb1_lt : D.lowpt e < D.height u → w1.getD e 0 < G.m := fun hlt =>
    (D.mem_returnEdges_props hG (hwe.1 (he_src.symm ▸ hlt)).1).2.1
  have hb2_lt : D.lowpt2 e < D.height u → w2.getD e 0 < G.m := fun hlt =>
    (D.mem_returnEdges_props hG (hwe.2 (he_src.symm ▸ hlt)).1).2.1
  have hside_eq : ∀ b (hb : b < G.m), (sideList G.m side)[b]'(by simp [sideList]; exact hb) = (side b).toNat :=
    fun b hb => by simp [sideList]
  have hlp1_e : (lowptList D)[e]'(by simp [lowptList]; exact he_lt) = D.lowpt e := by simp [lowptList]
  have hlp2_e : (lowpt2List D)[e]'(by simp [lowpt2List]; exact he_lt) = D.lowpt2 e := by simp [lowpt2List]
  have hw1_e : w1[e]'(by wr_omega) = w1.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hw2_e : w2[e]'(by wr_omega) = w2.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  -- Step through `evalBucket` cleanly
  sep_step -- if e == e1
  · sep_step -- if uniq == 1
    · have hlt12 : D.lowpt e₁ < D.lowpt e₂ := by
        by_contra hge; simp [hge] at hcond_1
      sep_run
      rw [hformula]; simp [hcond, hlt12]
    · have hnot12 : ¬ D.lowpt e₁ < D.lowpt e₂ := by
        intro hlt; simp [hlt] at hcond_1
      sep_step -- skip
      sep_step -- l1 := mem[lp1 + e]
      rw [hlp1_e] at hl1; subst hl1
      sep_step -- if lam < l1
      · sep_step -- if l1 < hu
        · have hb_lt : w1[e]'(by wr_omega) < G.m := by rw [hw1_e]; exact hb1_lt hcond_3
          sep_step -- b := mem[lp1E + e]
          sep_step -- if mem[side + b] == 1
          · sep_run
          · sep_run
        · sep_run
      · sep_step -- l2 := mem[lp2 + e]
        rw [hlp2_e] at hl2; subst hl2
        sep_step -- if l2 < hu
        · have hb_lt : w2[e]'(by wr_omega) < G.m := by rw [hw2_e]; exact hb2_lt hcond_3
          sep_step -- b := mem[lp2E + e]
          sep_step -- if mem[side + b] == 1
          · have hst : side (w2.getD e 0) = true := by
              rw [hside_eq _ hb_lt, hw2_e] at hcond_4
              cases h : side (w2.getD e 0) <;> simp only [h, Bool.toNat_true, Bool.toNat_false] at hcond_4 <;> first | rfl | wr_omega
            sep_run; rw [hformula]; simp [hnot12, show ¬ D.lowpt e₁ < D.lowpt e by wr_omega, hcond_3]; exact hst
          · have hsf : side (w2.getD e 0) = false := by
              rw [hside_eq _ hb_lt, hw2_e] at hcond_4
              cases h : side (w2.getD e 0) <;> simp only [h, Bool.toNat_true, Bool.toNat_false] at hcond_4 <;> first | rfl | wr_omega
            sep_run; rw [hformula]; simp [hnot12, show ¬ D.lowpt e₁ < D.lowpt e by wr_omega, hcond_3]; exact hsf
        · sep_run; rw [hformula]; simp [hnot12, show ¬ D.lowpt e₁ < D.lowpt e by wr_omega, show ¬ D.lowpt2 e < D.height u by wr_omega]
  · sep_step -- skip
    sep_step -- l1 := mem[lp1 + e]
    rw [hlp1_e] at hl1; subst hl1
    sep_step -- if lam < l1
    · sep_step -- if l1 < hu
      · have hb_lt : w1[e]'(by wr_omega) < G.m := by rw [hw1_e]; exact hb1_lt hcond_2
        sep_step -- b := mem[lp1E + e]
        sep_step -- if mem[side + b] == 1
        · have hst : side (w1.getD e 0) = true := by
            rw [hside_eq _ hb_lt, hw1_e] at hcond_3
            cases h : side (w1.getD e 0) <;> simp only [h, Bool.toNat_true, Bool.toNat_false] at hcond_3 <;> first | rfl | wr_omega
          sep_run; rw [hformula]; simp [hcond, hcond_1, hcond_2]; exact hst
        · have hsf : side (w1.getD e 0) = false := by
            rw [hside_eq _ hb_lt, hw1_e] at hcond_3
            cases h : side (w1.getD e 0) <;> simp only [h, Bool.toNat_true, Bool.toNat_false] at hcond_3 <;> first | rfl | wr_omega
          sep_run; rw [hformula]; simp [hcond, hcond_1, hcond_2]; exact hsf
      · sep_run; rw [hformula]; simp [hcond, hcond_1, show ¬ D.lowpt e < D.height u by wr_omega]
    · sep_step -- l2 := mem[lp2 + e]
      rw [hlp2_e] at hl2; subst hl2
      sep_step -- if l2 < hu
      · have hb_lt : w2[e]'(by wr_omega) < G.m := by rw [hw2_e]; exact hb2_lt hcond_2
        sep_step -- b := mem[lp2E + e]
        sep_step -- if mem[side + b] == 1
        · have hst : side (w2.getD e 0) = true := by
            rw [hside_eq _ hb_lt, hw2_e] at hcond_3
            cases h : side (w2.getD e 0) <;> simp only [h, Bool.toNat_true, Bool.toNat_false] at hcond_3 <;> first | rfl | wr_omega
          sep_run; rw [hformula]; simp [hcond, show ¬ D.lowpt e₁ < D.lowpt e by wr_omega, hcond_2]; exact hst
        · have hsf : side (w2.getD e 0) = false := by
            rw [hside_eq _ hb_lt, hw2_e] at hcond_3
            cases h : side (w2.getD e 0) <;> simp only [h, Bool.toNat_true, Bool.toNat_false] at hcond_3 <;> first | rfl | wr_omega
          sep_run; rw [hformula]; simp [hcond, show ¬ D.lowpt e₁ < D.lowpt e by wr_omega, hcond_2]; exact hsf
      · sep_run; rw [hformula]; simp [hcond, show ¬ D.lowpt e₁ < D.lowpt e by wr_omega, show ¬ D.lowpt2 e < D.height u by wr_omega]

/-! ## 5. `wireBridges` and `buildExtTree` (collect roots, build `extPe`, `extSrc`, `extDst`, `extKind`) -/

/-- Helper procedure: wires the `extra` bridge edges from `primaryRoot` to `extraRoots`. -/
wram_def wireBridges (roots, extPe, extSrc, extDst, extKind, r0, m, extra) {
  em := m + extra
  mem[extPe + r0] := em
  for j in 0 .. extra {
    rj := mem[roots + 1 + j]
    mem[extPe + rj] := m + j
    mem[extSrc + m + j] := r0
    mem[extDst + m + j] := rj
    mem[extKind + m + j] := 1
  }
  return 0
}

def wireBridgesSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨G, D, ra, es0, ed0, ek0⟩ args =>
    ⨆ (roots : ℕ) (extPe : ℕ) (extSrc : ℕ) (extDst : ℕ) (extKind : ℕ),
      ⌜args = [roots, extPe, extSrc, extDst, extKind, primaryRoot G D, G.m, (extraRoots G D).length] ∧
        G.IsSimple ∧ 2 ≤ G.n ∧
        ra.length = G.n ∧ ra.take (dfsRoots G D).length = dfsRoots G D ∧
        es0.length = G.n + G.m ∧ es0.take G.m = (extSrcList D).take G.m ∧
        ed0.length = G.n + G.m ∧ ed0.take G.m = (extDstList D).take G.m ∧
        ek0.length = G.n + G.m ∧ ek0.take G.m = (extKindList D).take G.m ∧
        G.n + G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list roots ra * Assn.list extPe (parentEdgeList D) *
      Assn.list extSrc es0 * Assn.list extDst ed0 * Assn.list extKind ek0
  post := fun ⟨G, D, ra, _, _, _⟩ args res =>
    ⨆ (roots : ℕ) (extPe : ℕ) (extSrc : ℕ) (extDst : ℕ) (extKind : ℕ)
      (es1 : List ℕ) (ed1 : List ℕ) (ek1 : List ℕ),
      ⌜args = [roots, extPe, extSrc, extDst, extKind, primaryRoot G D, G.m, (extraRoots G D).length] ∧
        res = 0 ∧
        es1.length = G.n + G.m ∧ es1.take (extM G D) = extSrcList D ∧
        ed1.length = G.n + G.m ∧ ed1.take (extM G D) = extDstList D ∧
        ek1.length = G.n + G.m ∧ ek1.take (extM G D) = extKindList D⌝ *
      Assn.list roots ra * Assn.list extPe (extParentEdgeList D) *
      Assn.list extSrc es1 * Assn.list extDst ed1 * Assn.list extKind ek1

structure BridgeLoopState where
  epe : List ℕ
  es : List ℕ
  ed : List ℕ
  ek : List ℕ
  rj : ℕ

def bridgeLoopMem (roots extPe extSrc extDst extKind : ℕ) (ra : List ℕ)
    (st : BridgeLoopState) : Assn :=
  Assn.list roots ra * Assn.list extPe st.epe *
  Assn.list extSrc st.es * Assn.list extDst st.ed * Assn.list extKind st.ek

structure BridgeLoopInv {G : Graph} (D : DfsForest G) (j : ℕ) (st : BridgeLoopState) : Prop where
  j_le : j ≤ (extraRoots G D).length
  epe_len : st.epe.length = G.n
  es_len : st.es.length = G.n + G.m
  ed_len : st.ed.length = G.n + G.m
  ek_len : st.ek.length = G.n + G.m
  epe_ok : ∀ v < G.n, st.epe.getD v 0 =
    match D.parentEdge v with
    | some e => e
    | none =>
      if v = primaryRoot G D then extM G D
      else match ((extraRoots G D).take j).idxOf? v with
        | some i => G.m + i
        | none => G.m
  es_ok : st.es.take (G.m + j) = (extSrcList D).take (G.m + j)
  ed_ok : st.ed.take (G.m + j) = (extDstList D).take (G.m + j)
  ek_ok : st.ek.take (G.m + j) = (extKindList D).take (G.m + j)

set_option maxHeartbeats 800000 in
theorem wireBridges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some wireBridges) :
    Meets w p f ((wireBridgesSpec w).withCost fun x _ => 80 * x.1.n + 50) := by
  sep_enter ⟨G, D, ra, es0, ed0, ek0⟩ with hG hn hra hra_tk hes0 hes0_tk hed0 hed0_tk hek0 hek0_tk hnmfit hw
  have hn0 : 0 < G.n := by wr_omega
  have hcons := primaryRoot_cons (D := D) hG hn0
  have hpr := primaryRoot_spec (D := D) hG hn0
  have hex_nd := extraRoots_nodup (D := D) hG hn0
  have hex_lt := extraRoots_length_lt (D := D) hG hn0
  have hem_lt : extM G D < G.n + G.m := by unfold extM; wr_omega
  sep_step -- em := m + extra
  have hem_eq : em = extM G D := hem
  subst hem_eq
  sep_step -- mem[extPe + r0] := em
  wr_set bst0 : BridgeLoopState :=
    ⟨(parentEdgeList D).set (primaryRoot G D) (extM G D), es0, ed0, ek0, 0⟩
  have hfold_b0 :
      Assn.list roots ra *
      Assn.list extPe ((parentEdgeList D).set (primaryRoot G D) (extM G D)) *
      Assn.list extSrc es0 * Assn.list extDst ed0 * Assn.list extKind ek0 =
      bridgeLoopMem roots extPe extSrc extDst extKind ra bst0 := rfl
  have hb_inv0 : BridgeLoopInv D 0 bst0 := by
    refine ⟨Nat.zero_le _, by simp [bst0, parentEdgeList], hes0, hed0, hek0,
      fun v hv => ?_, by simpa [bst0] using hes0_tk, by simpa [bst0] using hed0_tk,
      by simpa [bst0] using hek0_tk⟩
    dsimp only [bst0]
    by_cases hvp : v = primaryRoot G D
    · subst hvp; rw [getD_set_eq (by simp [parentEdgeList]; exact hv), hpr.2.1, if_pos rfl]
    · rw [getD_set_ne hvp, List.getD_eq_getElem _ _ (by simp [parentEdgeList]; exact hv)]
      simp only [parentEdgeList, List.getElem_map, List.getElem_range, List.take_zero,
        List.idxOf?_nil, if_neg hvp]
      cases D.parentEdge v <;> rfl
  sep_apply hfold_b0
  sep_for
    (fun j (bst : BridgeLoopState) =>
      ⟨[roots, extPe, extSrc, extDst, extKind, primaryRoot G D, G.m, (extraRoots G D).length,
          extM G D, j, bst.rj],
        BridgeLoopInv D j bst,
        65 * ((extraRoots G D).length - j) + 15,
        [bridgeLoopMem roots extPe extSrc extDst extKind ra bst]⟩)
    with bst
  · have hunf_b : bridgeLoopMem roots extPe extSrc extDst extKind ra bst =
        Assn.list roots ra * Assn.list extPe bst.epe *
        Assn.list extSrc bst.es * Assn.list extDst bst.ed * Assn.list extKind bst.ek := rfl
    sep_apply hunf_b
    have hrj_val : ra[j + 1]'(by wr_omega) = (extraRoots G D)[j]'hhi := by
      have h1 := congrArg (fun l => l[j + 1]?) hra_tk
      have hlt_dr : j + 1 < (dfsRoots G D).length := by rw [hcons]; simp; wr_omega
      rw [List.getElem?_take_of_lt hlt_dr,
        List.getElem?_eq_getElem (by wr_omega : j + 1 < ra.length)] at h1
      simp only [hcons, List.getElem?_cons_succ, List.getElem?_eq_getElem hhi,
        Option.some.injEq] at h1
      exact h1
    wr_set rjv := (extraRoots G D)[j]'hhi
    have hrjv_mem : rjv ∈ extraRoots G D := List.getElem_mem hhi
    obtain ⟨hrjv_lt, hrjv_pe, hrjv_ne⟩ := (mem_extraRoots hG hn0).mp hrjv_mem
    have hepe_l := hinv.epe_len; have hes_l := hinv.es_len
    have hed_l := hinv.ed_len; have hek_l := hinv.ek_len
    sep_step -- rj := mem[roots + 1 + j]
    rw [hrj_val] at hrj; subst hrj
    sep_step -- mem[extPe + rj] := m + j
    sep_step -- mem[extSrc + m + j] := r0
    sep_step -- mem[extDst + m + j] := rj
    sep_step -- mem[extKind + m + j] := 1
    wr_set bst' : BridgeLoopState :=
      ⟨bst.epe.set rjv (G.m + j), bst.es.set (G.m + j) (primaryRoot G D),
        bst.ed.set (G.m + j) rjv, bst.ek.set (G.m + j) 1, rjv⟩
    have hfold_b' :
        Assn.list roots ra * Assn.list extPe (bst.epe.set rjv (G.m + j)) *
        Assn.list extSrc (bst.es.set (G.m + j) (primaryRoot G D)) *
        Assn.list extDst (bst.ed.set (G.m + j) rjv) *
        Assn.list extKind (bst.ek.set (G.m + j) 1) =
        bridgeLoopMem roots extPe extSrc extDst extKind ra bst' := rfl
    have hb_inv' : BridgeLoopInv D (j + 1) bst' := by
      refine ⟨by wr_omega, by simp [bst', hepe_l], by simp [bst', hes_l], by simp [bst', hed_l],
        by simp [bst', hek_l], ?_, ?_, ?_, ?_⟩
      · intro v hv
        dsimp only [bst']
        by_cases hvr : v = rjv
        · subst hvr
          rw [getD_set_eq (by wr_omega), hrjv_pe, if_neg hrjv_ne]
          have hidx : ((extraRoots G D).take (j + 1)).idxOf? rjv = some j := by
            rw [List.idxOf?_eq_some_iff]
            refine ⟨by simp; wr_omega, by rw [List.getElem_take], fun k hk heq => ?_⟩
            rw [List.getElem_take] at heq
            have := (List.Nodup.getElem_inj_iff hex_nd).mp heq; wr_omega
          rw [hidx]
        · rw [getD_set_ne hvr, hinv.epe_ok v hv]
          cases hpev : D.parentEdge v with
          | some e => rfl
          | none =>
            by_cases hvp : v = primaryRoot G D
            · simp [hvp]
            · simp only [if_neg hvp]
              rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
              cases hprev : ((extraRoots G D).take j).idxOf? v with
              | some i =>
                have hsome := List.idxOf?_eq_some_iff.mp hprev
                have hi_lt : i < j := by have := hsome.1; simp at this; wr_omega
                have hnew : ((extraRoots G D).take j ++ [rjv]).idxOf? v = some i := by
                  rw [List.idxOf?_eq_some_iff]
                  refine ⟨by simp; wr_omega, by rw [List.getElem_append_left hsome.1]; exact hsome.2.1,
                    fun k hk heq => ?_⟩
                  rw [List.getElem_append_left (by have := hsome.1; wr_omega)] at heq
                  exact hsome.2.2 k hk heq
                rw [hnew]
              | none =>
                have hnot : v ∉ (extraRoots G D).take j := List.idxOf?_eq_none_iff.mp hprev
                have hnot' : v ∉ (extraRoots G D).take j ++ [rjv] := by simp [hnot, hvr]
                rw [List.idxOf?_eq_none_iff.mpr hnot']
      · dsimp only [bst']
        rw [show G.m + (j + 1) = (G.m + j) + 1 by wr_omega,
          take_set_append_singleton (by wr_omega) hinv.es_ok, List.take_add_one,
          List.getElem?_eq_getElem (by rw [length_extSrcList]; unfold extM; wr_omega),
          Option.toList_some]
        simp [extSrcList, Planarity.extSrc, show ¬ (G.m + j < G.m) by wr_omega]
      · dsimp only [bst']
        rw [show G.m + (j + 1) = (G.m + j) + 1 by wr_omega,
          take_set_append_singleton (by wr_omega) hinv.ed_ok, List.take_add_one,
          List.getElem?_eq_getElem (by rw [length_extDstList]; unfold extM; wr_omega),
          Option.toList_some]
        simp only [extDstList, List.getElem_map, List.getElem_range, Planarity.extDst,
          show ¬ (G.m + j < G.m) by wr_omega, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [List.getD_eq_getElem _ _ hhi]
      · dsimp only [bst']
        rw [show G.m + (j + 1) = (G.m + j) + 1 by wr_omega,
          take_set_append_singleton (by wr_omega) hinv.ek_ok, List.take_add_one,
          List.getElem?_eq_getElem (by rw [length_extKindList]; unfold extM; wr_omega),
          Option.toList_some]
        simp [extKindList, extIsTree]
    sep_apply hfold_b'
    sep_entail
  · have hunf_b : bridgeLoopMem roots extPe extSrc extDst extKind ra bst =
        Assn.list roots ra * Assn.list extPe bst.epe *
        Assn.list extSrc bst.es * Assn.list extDst bst.ed * Assn.list extKind bst.ek := rfl
    sep_apply hunf_b
    have hepe_final : bst.epe = extParentEdgeList D := by
      apply List.ext_getElem (by rw [hinv.epe_len, length_extParentEdgeList])
      intro v hv _
      rw [hinv.epe_len] at hv
      have h1 := hinv.epe_ok v hv
      rw [List.getD_eq_getElem _ _ (by rw [hinv.epe_len]; exact hv), List.take_length] at h1
      rw [h1]
      simp only [extParentEdgeList, List.getElem_map, List.getElem_range, extParentEdge]
      cases hpe_v : D.parentEdge v with
      | some e => rfl
      | none =>
        by_cases hvp : v = primaryRoot G D
        · rw [if_pos hvp, hvp, List.idxOf?_eq_none_iff.mpr hpr.2.2]; rfl
        · rw [if_neg hvp]
          have hmem : v ∈ extraRoots G D := (mem_extraRoots hG hn0).mpr ⟨hv, hpe_v, hvp⟩
          cases hidx : (extraRoots G D).idxOf? v with
          | none => exact absurd hmem (List.idxOf?_eq_none_iff.mp hidx)
          | some i => rfl
    have hes_final : bst.es.take (extM G D) = extSrcList D := by
      have h1 := hinv.es_ok
      change bst.es.take (extM G D) = (extSrcList D).take (extM G D) at h1
      conv at h1 => rhs; rw [← length_extSrcList D, List.take_length]
      exact h1
    have hed_final : bst.ed.take (extM G D) = extDstList D := by
      have h1 := hinv.ed_ok
      change bst.ed.take (extM G D) = (extDstList D).take (extM G D) at h1
      conv at h1 => rhs; rw [← length_extDstList D, List.take_length]
      exact h1
    have hek_final : bst.ek.take (extM G D) = extKindList D := by
      have h1 := hinv.ek_ok
      change bst.ek.take (extM G D) = (extKindList D).take (extM G D) at h1
      conv at h1 => rhs; rw [← length_extKindList D, List.take_length]
      exact h1
    have hes_l := hinv.es_len; have hed_l := hinv.ed_len; have hek_l := hinv.ek_len
    rw [hepe_final]
    sep_run

wram_def buildExtTree (wireP : ℕ) (pe, esrc, edst, ekind, roots, extPe, extSrc, extDst, extKind, n, m) {
  nr := 0
  for v in 0 .. n {
    pv := mem[pe + v]
    mem[extPe + v] := pv
    if pv == m {
      mem[roots + nr] := v
      nr := nr + 1
    }
  }
  for e in 0 .. m {
    mem[extSrc + e] := mem[esrc + e]
    mem[extDst + e] := mem[edst + e]
    mem[extKind + e] := mem[ekind + e]
  }
  r0 := mem[roots]
  extra := nr - 1
  r := wireP(roots, extPe, extSrc, extDst, extKind, r0, m, extra)
  return nr
}

/-- Specification of `buildExtTree`. Pre-allocated extended edge arrays have length `n + m`;
afterwards their `.take (extM G D)` prefixes equal `extSrcList`, `extDstList`, `extKindList`,
and `roots.take (dfsRoots G D).length = dfsRoots G D`, `extPe = extParentEdgeList D`. -/
def buildExtTreeSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨G, D, r0, epe0, es0, ed0, ek0⟩ args =>
    ⨆ (pe : ℕ) (esrc : ℕ) (edst : ℕ) (ekind : ℕ) (roots : ℕ)
      (extPe : ℕ) (extSrc : ℕ) (extDst : ℕ) (extKind : ℕ),
      ⌜args = [pe, esrc, edst, ekind, roots, extPe, extSrc, extDst, extKind, G.n, G.m] ∧
        G.IsSimple ∧ 2 ≤ G.n ∧
        r0.length = G.n ∧ epe0.length = G.n ∧
        es0.length = G.n + G.m ∧ ed0.length = G.n + G.m ∧ ek0.length = G.n + G.m ∧
        G.n + G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pe (parentEdgeList D) * Assn.list esrc (edgeSrcList D) *
      Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
      Assn.list roots r0 * Assn.list extPe epe0 *
      Assn.list extSrc es0 * Assn.list extDst ed0 * Assn.list extKind ek0
  post := fun ⟨G, D, _, _, _, _, _⟩ args res =>
    ⨆ (pe : ℕ) (esrc : ℕ) (edst : ℕ) (ekind : ℕ) (roots : ℕ)
      (extPe : ℕ) (extSrc : ℕ) (extDst : ℕ) (extKind : ℕ)
      (r1 : List ℕ) (es1 : List ℕ) (ed1 : List ℕ) (ek1 : List ℕ),
      ⌜args = [pe, esrc, edst, ekind, roots, extPe, extSrc, extDst, extKind, G.n, G.m] ∧
        res = (dfsRoots G D).length ∧
        r1.length = G.n ∧ r1.take (dfsRoots G D).length = dfsRoots G D ∧
        es1.length = G.n + G.m ∧ es1.take (extM G D) = extSrcList D ∧
        ed1.length = G.n + G.m ∧ ed1.take (extM G D) = extDstList D ∧
        ek1.length = G.n + G.m ∧ ek1.take (extM G D) = extKindList D⌝ *
      Assn.list pe (parentEdgeList D) * Assn.list esrc (edgeSrcList D) *
      Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
      Assn.list roots r1 * Assn.list extPe (extParentEdgeList D) *
      Assn.list extSrc es1 * Assn.list extDst ed1 * Assn.list extKind ek1

private def rootsPrefix {G : Graph} (D : DfsForest G) (v : ℕ) : List ℕ :=
  (List.range v).filter fun u => D.parentEdge u == none

private theorem rootsPrefix_succ {G : Graph} (D : DfsForest G) (v : ℕ) :
    rootsPrefix D (v + 1) =
      if D.parentEdge v = none then rootsPrefix D v ++ [v] else rootsPrefix D v := by
  unfold rootsPrefix
  rw [List.range_succ, List.filter_append]
  cases h : D.parentEdge v <;> simp [h]

private theorem rootsPrefix_length_le {G : Graph} (D : DfsForest G) (v : ℕ) :
    (rootsPrefix D v).length ≤ v := by
  simpa [rootsPrefix] using List.length_filter_le (fun u => D.parentEdge u == none) (List.range v)

structure RootLoopState where
  ra : List ℕ
  epe : List ℕ
  pv : ℕ

def rootLoopMem {G : Graph} (pe esrc edst ekind roots extPe extSrc extDst extKind : ℕ)
    (D : DfsForest G) (es0 ed0 ek0 : List ℕ) (st : RootLoopState) : Assn :=
  Assn.list pe (parentEdgeList D) * Assn.list esrc (edgeSrcList D) *
  Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
  Assn.list roots st.ra * Assn.list extPe st.epe *
  Assn.list extSrc es0 * Assn.list extDst ed0 * Assn.list extKind ek0

set_option maxHeartbeats 800000 in
theorem buildExtTree_meets {w : ℕ} {p : Program} {f wireP : ℕ}
    (hp : p.procs[f]? = some (buildExtTree wireP))
    (hwire : Meets w p wireP ((wireBridgesSpec w).withCost fun x _ => 80 * x.1.n + 50)) :
    Meets w p f ((buildExtTreeSpec w).withCost fun x _ => 160 * x.1.n + 80 * x.1.m + 180) := by
  sep_enter ⟨G, D, r0_0, epe0, es0, ed0, ek0⟩ with hG hn hr0 hepe0 hes0 hed0 hek0 hnmfit hw
  have hn0 : 0 < G.n := by wr_omega
  have hcons := primaryRoot_cons (D := D) hG hn0
  sep_step -- nr := 0
  wr_set rst0 : RootLoopState := ⟨r0_0, epe0, 0⟩
  have hfold_r0 :
      Assn.list pe (parentEdgeList D) * Assn.list esrc (edgeSrcList D) *
      Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
      Assn.list roots r0_0 * Assn.list extPe epe0 *
      Assn.list extSrc es0 * Assn.list extDst ed0 * Assn.list extKind ek0 =
      rootLoopMem pe esrc edst ekind roots extPe extSrc extDst extKind D es0 ed0 ek0 rst0 := rfl
  sep_apply hfold_r0
  -- Loop 1: collect `dfsRoots` and copy `pe → extPe`
  sep_for
    (fun v (rst : RootLoopState) =>
      ⟨[pe, esrc, edst, ekind, roots, extPe, extSrc, extDst, extKind, G.n, G.m,
          (rootsPrefix D v).length, v, rst.pv, 0, 0, 0, 0],
        v ≤ G.n ∧ rst.ra.length = G.n ∧ rst.epe.length = G.n ∧
          rst.ra.take (rootsPrefix D v).length = rootsPrefix D v ∧
          rst.epe.take v = (parentEdgeList D).take v,
        40 * (G.n - v) + 95 * G.n + 65 * G.m + 120,
        [rootLoopMem pe esrc edst ekind roots extPe extSrc extDst extKind D es0 ed0 ek0 rst]⟩)
    with rst
  · have hunf : rootLoopMem pe esrc edst ekind roots extPe extSrc extDst extKind D es0 ed0 ek0 rst =
        Assn.list pe (parentEdgeList D) * Assn.list esrc (edgeSrcList D) *
        Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
        Assn.list roots rst.ra * Assn.list extPe rst.epe *
        Assn.list extSrc es0 * Assn.list extDst ed0 * Assn.list extKind ek0 := rfl
    sep_apply hunf
    have hpre_le := rootsPrefix_length_le D v
    sep_step -- pv := mem[pe + v]
    have hpv_eq : pv = (D.parentEdge v).getD G.m := by simpa [parentEdgeList] using hpv
    sep_step -- mem[extPe + v] := pv
    have hepe_tk : (rst.epe.set v pv).take (v + 1) = (parentEdgeList D).take (v + 1) := by
      rw [take_set_append_singleton (by wr_omega) hinv_4, List.take_add_one,
        List.getElem?_eq_getElem (by simp [parentEdgeList]; exact hhi), Option.toList_some]
      simp [parentEdgeList, hpv_eq]
    have hlen_epe : (rst.epe.set v pv).length = G.n := by simp [hinv_2]
    sep_step -- if pv == m
    · have hpe_none : D.parentEdge v = none := by
        cases hpe' : D.parentEdge v with
        | none => rfl
        | some e =>
          have hps := D.parentEdge_spec v hhi; rw [hpe'] at hps hpv_eq; simp at hpv_eq; wr_omega
      have hlen_next : (rootsPrefix D (v + 1)).length = (rootsPrefix D v).length + 1 := by
        rw [rootsPrefix_succ, if_pos hpe_none, List.length_append, List.length_singleton]
      sep_step -- mem[roots + nr] := v
      sep_step -- nr := nr + 1
      wr_set rst' : RootLoopState := ⟨rst.ra.set (rootsPrefix D v).length v, rst.epe.set v pv, pv⟩
      have hfold' :
          Assn.list pe (parentEdgeList D) * Assn.list esrc (edgeSrcList D) *
          Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
          Assn.list roots (rst.ra.set (rootsPrefix D v).length v) *
          Assn.list extPe (rst.epe.set v pv) *
          Assn.list extSrc es0 * Assn.list extDst ed0 * Assn.list extKind ek0 =
          rootLoopMem pe esrc edst ekind roots extPe extSrc extDst extKind D es0 ed0 ek0 rst' := rfl
      have hlen_ra : (rst.ra.set (rootsPrefix D v).length v).length = G.n := by simp [hinv_1]
      have htk_ra : (rst.ra.set (rootsPrefix D v).length v).take (rootsPrefix D (v + 1)).length =
          rootsPrefix D (v + 1) := by
        rw [hlen_next, rootsPrefix_succ, if_pos hpe_none]
        exact take_set_append_singleton (by wr_omega) hinv_3
      sep_apply hfold'
      rw [← hlen_next]
      sep_entail
    · have hpe_ne : D.parentEdge v ≠ none := by
        intro hnone; rw [hnone] at hpv_eq; exact hcond hpv_eq
      have hlen_next : (rootsPrefix D (v + 1)).length = (rootsPrefix D v).length := by
        rw [rootsPrefix_succ, if_neg hpe_ne]
      wr_set rst' : RootLoopState := ⟨rst.ra, rst.epe.set v pv, pv⟩
      have hfold' :
          Assn.list pe (parentEdgeList D) * Assn.list esrc (edgeSrcList D) *
          Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
          Assn.list roots rst.ra * Assn.list extPe (rst.epe.set v pv) *
          Assn.list extSrc es0 * Assn.list extDst ed0 * Assn.list extKind ek0 =
          rootLoopMem pe esrc edst ekind roots extPe extSrc extDst extKind D es0 ed0 ek0 rst' := rfl
      have htk_ra : rst.ra.take (rootsPrefix D (v + 1)).length = rootsPrefix D (v + 1) := by
        rw [hlen_next, rootsPrefix_succ, if_neg hpe_ne]; exact hinv_3
      sep_apply hfold'
      rw [← hlen_next]
      sep_run
  · -- Post Loop 1: `rootsPrefix D G.n = dfsRoots G D` and `rst.epe = parentEdgeList D`
    have hunf : rootLoopMem pe esrc edst ekind roots extPe extSrc extDst extKind D es0 ed0 ek0 rst =
        Assn.list pe (parentEdgeList D) * Assn.list esrc (edgeSrcList D) *
        Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
        Assn.list roots rst.ra * Assn.list extPe rst.epe *
        Assn.list extSrc es0 * Assn.list extDst ed0 * Assn.list extKind ek0 := rfl
    sep_apply hunf
    have hrp_eq : rootsPrefix D G.n = dfsRoots G D := rfl
    have hepe_eq : rst.epe = parentEdgeList D := by
      have h1 := hinv_4
      rw [show rst.epe.take G.n = rst.epe by rw [← hinv_2, List.take_length],
        show (parentEdgeList D).take G.n = parentEdgeList D by
          rw [← length_parentEdgeList D, List.take_length]] at h1
      exact h1
    rw [hrp_eq] at hinv_3 ⊢
    rw [hepe_eq]
    -- Loop 2: copy `esrc, edst, ekind` into first `m` slots of `extSrc, extDst, extKind`
    sep_for
      (fun e =>
        ⟨[pe, esrc, edst, ekind, roots, extPe, extSrc, extDst, extKind, G.n, G.m,
            (dfsRoots G D).length, G.n, rst.pv, e, 0, 0, 0],
          e ≤ G.m,
          45 * (G.m - e) + 85 * G.n + 85,
          [Assn.list pe (parentEdgeList D), Assn.list esrc (edgeSrcList D),
            Assn.list edst (edgeDstList D), Assn.list ekind (edgeKindList D),
            Assn.list roots rst.ra, Assn.list extPe (parentEdgeList D),
            Assn.list extSrc ((edgeSrcList D).take e ++ es0.drop e),
            Assn.list extDst ((edgeDstList D).take e ++ ed0.drop e),
            Assn.list extKind ((edgeKindList D).take e ++ ek0.drop e)]⟩)
    · sep_run
      · exact set_take_append_drop (by simp [edgeSrcList]; exact hhi) (by simp [edgeSrcList, hes0]) (by simp [edgeSrcList])
      · exact set_take_append_drop (by simp [edgeDstList]; exact hhi) (by simp [edgeDstList, hed0]) (by simp [edgeDstList])
      · exact set_take_append_drop (by simp [edgeKindList]; exact hhi) (by simp [edgeKindList, hek0]) (by simp [edgeKindList])
    · -- Post Loop 2: call `wireBridges`
      have hnr_pos : 0 < (dfsRoots G D).length := by rw [hcons]; simp
      have hr0_val : rst.ra[0]'(by wr_omega) = primaryRoot G D := by
        have h1 := congrArg (fun l => l[0]?) hinv_3
        simp [List.getElem?_take_of_lt hnr_pos, List.getElem?_eq_getElem (by wr_omega : 0 < rst.ra.length),
          hcons] at h1
        exact h1
      wr_set es_init := (edgeSrcList D).take G.m ++ es0.drop G.m
      wr_set ed_init := (edgeDstList D).take G.m ++ ed0.drop G.m
      wr_set ek_init := (edgeKindList D).take G.m ++ ek0.drop G.m
      have hes_init_len : es_init.length = G.n + G.m := by simp [es_init, edgeSrcList]; wr_omega
      have hed_init_len : ed_init.length = G.n + G.m := by simp [ed_init, edgeDstList]; wr_omega
      have hek_init_len : ek_init.length = G.n + G.m := by simp [ek_init, edgeKindList]; wr_omega
      have hes_init_tk : es_init.take G.m = (extSrcList D).take G.m := by
        apply List.ext_getElem (by simp [es_init, edgeSrcList, extSrcList, extM, hes0])
        intro i hi _
        have hi_lt : i < G.m := by simp [es_init, edgeSrcList, hes0] at hi; wr_omega
        rw [List.getElem_take, List.getElem_append_left (by simp [edgeSrcList]; exact hi_lt),
          List.getElem_take, List.getElem_take]
        simp [edgeSrcList, extSrcList, Planarity.extSrc, hi_lt]
      have hed_init_tk : ed_init.take G.m = (extDstList D).take G.m := by
        apply List.ext_getElem (by simp [ed_init, edgeDstList, extDstList, extM, hed0])
        intro i hi _
        have hi_lt : i < G.m := by simp [ed_init, edgeDstList, hed0] at hi; wr_omega
        rw [List.getElem_take, List.getElem_append_left (by simp [edgeDstList]; exact hi_lt),
          List.getElem_take, List.getElem_take]
        simp [edgeDstList, extDstList, Planarity.extDst, hi_lt]
      have hek_init_tk : ek_init.take G.m = (extKindList D).take G.m := by
        apply List.ext_getElem (by simp [ek_init, edgeKindList, extKindList, extM])
        intro i hi _
        have hi_lt : i < G.m := by simp [ek_init, edgeKindList] at hi; wr_omega
        rw [List.getElem_take, List.getElem_append_left (by simp [edgeKindList]; exact hi_lt),
          List.getElem_take, List.getElem_take]
        simp [edgeKindList, extKindList, extIsTree, show ¬ (G.m ≤ i) by wr_omega]
      sep_step -- r0 := mem[roots]
      rw [hr0_val] at hr0_1; subst hr0_1
      sep_step -- extra := nr - 1
      have hextra_eq : extra = (extraRoots G D).length := by rw [hextra, hcons]; simp
      subst hextra_eq
      sep_step from ⟨G, D, rst.ra, es_init, ed_init, ek_init⟩
      sep_run

/-! ## 6. `appendBridges`, `appendVertexOutOrdered`, and `buildOutExt` -/

private theorem outOrdered_of_len_lt_two {G : Graph} (D : DfsForest G) (side : ℕ → Bool) (u : ℕ)
    (hlt : (outSorted D u).length < 2) :
    outOrdered D (outSorted D) side u = outSorted D u := by
  cases h : outSorted D u with
  | nil => simp [outOrdered, h]
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [outOrdered, h, outBucket, List.filter_cons, List.filter_nil,
        show (1 == 0) = false from rfl, beq_self_eq_true, show (1 == 2) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, List.reverse_nil, List.nil_append, List.append_nil]
    | cons _ _ => simp [h] at hlt

private theorem filter_reverse_take_step {α : Type*} (l : List α) (p : α → Bool) {t : ℕ}
    (ht : t < l.length) :
    (l.reverse.take (t + 1)).filter p =
      (l.reverse.take t).filter p ++ if p (l[l.length - 1 - t]'(by wr_omega)) then [l[l.length - 1 - t]'(by wr_omega)] else [] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp; wr_omega), Option.toList_some,
    List.filter_append, List.getElem_reverse]
  simp only [List.filter_cons, List.filter_nil]

private theorem filter_take_step {α : Type*} (l : List α) (p : α → Bool) {t : ℕ}
    (ht : t < l.length) :
    (l.take (t + 1)).filter p =
      (l.take t).filter p ++ if p (l[t]'ht) then [l[t]'ht] else [] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]

/-- Appends `bridgeEdges G D` into `outExtE` at `pos` when `u = primaryRoot G D`. -/
wram_def appendBridges (outExtE, u, r0, m, extra, pos) {
  if u == r0 {
    for j in 0 .. extra {
      mem[outExtE + pos] := m + j
      pos := pos + 1
    }
  }
  return pos
}

def appendBridgesSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × List ℕ × ℕ × ℕ) where
  pre := fun ⟨G, D, buf, u, pos⟩ args =>
    ⨆ (outExtE : ℕ),
      ⌜args = [outExtE, u, primaryRoot G D, G.m, (extraRoots G D).length, pos] ∧
        G.IsSimple ∧ 0 < G.n ∧
        buf.length = G.n + G.m ∧
        pos + (if u = primaryRoot G D then (extraRoots G D).length else 0) ≤ G.n + G.m ∧
        G.n + G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list outExtE buf
  post := fun ⟨G, D, buf, u, pos⟩ args res =>
    ⨆ (outExtE : ℕ) (buf' : List ℕ),
      ⌜args = [outExtE, u, primaryRoot G D, G.m, (extraRoots G D).length, pos] ∧
        res = pos + (if u = primaryRoot G D then (extraRoots G D).length else 0) ∧
        buf'.length = G.n + G.m ∧
        buf'.take res = buf.take pos ++ (if u = primaryRoot G D then bridgeEdges G D else [])⌝ *
      Assn.list outExtE buf'

theorem appendBridges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some appendBridges) :
    Meets w p f ((appendBridgesSpec w).withCost fun x _ =>
      35 * (if x.2.2.2.1 = primaryRoot x.1 x.2.1 then (extraRoots x.1 x.2.1).length else 0) + 25) := by
  sep_enter ⟨G, D, buf, u, pos⟩ with hG hn hbuf hpos_le hnm hw
  have hex_lt := extraRoots_length_lt (D := D) hG hn
  sep_step -- if u == r0
  · simp only [hcond, ↓reduceIte] at hpos_le ⊢
    sep_for
      (fun j (bf : List ℕ) =>
        ⟨[outExtE, u, u, G.m, (extraRoots G D).length, pos + j, j],
          j ≤ (extraRoots G D).length ∧ bf.length = G.n + G.m ∧
            bf.take (pos + j) = buf.take pos ++ (List.range j).map (G.m + ·),
          22 * ((extraRoots G D).length - j) + 5,
          [Assn.list outExtE bf]⟩)
      with bf
    · sep_run
      rw [show pos + (j + 1) = (pos + j) + 1 by wr_omega,
        take_set_append_singleton (by wr_omega) hinv_2, List.range_succ, List.map_append,
        List.map_singleton, List.append_assoc]
    · sep_run
      simpa [bridgeEdges] using hinv_2
  · simp only [hcond, ↓reduceIte] at hpos_le ⊢
    sep_run

/-- Appends `outOrdered D (outSorted D) side u` into `outExtE` at `pos`. -/
wram_def appendVertexOutOrdered (evalBktP : ℕ)
    (ht, lp1, lp2, lp1E, lp2E, side, outOff, outE, outExtE, u, pos) {
  lo := mem[outOff + u]
  hi := mem[outOff + u + 1]
  deg := hi - lo
  if deg < 2 {
    for k in lo .. hi {
      mem[outExtE + pos] := mem[outE + k]
      pos := pos + 1
    }
    return pos
  } else {
    e1 := mem[outE + lo]
    e2 := mem[outE + lo + 1]
    lam := mem[lp1 + e1]
    l2 := mem[lp1 + e2]
    hu := mem[ht + u]
    uniq := lam < l2
    for t in 0 .. deg {
      e := mem[outE + (hi - 1 - t)]
      bkt := evalBktP(lp1, lp2, lp1E, lp2E, side, e, e1, lam, uniq, hu)
      if bkt == 0 {
        mem[outExtE + pos] := e
        pos := pos + 1
        skip
      } else {
        skip
      }
    }
    for k in lo .. hi {
      e := mem[outE + k]
      bkt := evalBktP(lp1, lp2, lp1E, lp2E, side, e, e1, lam, uniq, hu)
      if bkt == 1 {
        mem[outExtE + pos] := e
        pos := pos + 1
        skip
      } else {
        skip
      }
    }
    for k in lo .. hi {
      e := mem[outE + k]
      bkt := evalBktP(lp1, lp2, lp1E, lp2E, side, e, e1, lam, uniq, hu)
      if bkt == 2 {
        mem[outExtE + pos] := e
        pos := pos + 1
        skip
      } else {
        skip
      }
    }
    return pos
  }
}

def appendVertexOutOrderedSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × (ℕ → Bool) × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun ⟨G, D, side, w1, w2, buf, u, pos⟩ args =>
    ⨆ (ht : ℕ) (lp1 : ℕ) (lp2 : ℕ) (lp1E : ℕ) (lp2E : ℕ) (sideA : ℕ)
      (outOff : ℕ) (outE : ℕ) (outExtE : ℕ),
      ⌜args = [ht, lp1, lp2, lp1E, lp2E, sideA, outOff, outE, outExtE, u, pos] ∧
        G.IsSimple ∧ 2 ≤ G.n ∧ D.IsLRPartition side ∧ u < G.n ∧
        w1.length = G.m ∧ w2.length = G.m ∧ (∀ e < G.m, WitnessOk D w1 w2 e) ∧
        buf.length = G.n + G.m ∧ pos + (outSorted D u).length ≤ G.n + G.m ∧
        G.n + G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list outExtE buf
  post := fun ⟨G, D, side, w1, w2, buf, u, pos⟩ args res =>
    ⨆ (ht : ℕ) (lp1 : ℕ) (lp2 : ℕ) (lp1E : ℕ) (lp2E : ℕ) (sideA : ℕ)
      (outOff : ℕ) (outE : ℕ) (outExtE : ℕ) (buf' : List ℕ),
      ⌜args = [ht, lp1, lp2, lp1E, lp2E, sideA, outOff, outE, outExtE, u, pos] ∧
        res = pos + (outSorted D u).length ∧
        buf'.length = G.n + G.m ∧
        buf'.take res = buf.take pos ++ outOrdered D (outSorted D) side u⌝ *
      Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list outExtE buf'

structure FilterScanState where
  bf : List ℕ
  e : ℕ
  bkt : ℕ

def filterScanMem {G : Graph} (ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE : ℕ)
    (D : DfsForest G) (side : ℕ → Bool) (w1 w2 : List ℕ) (st : FilterScanState) : Assn :=
  Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
  Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
  Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
  Assn.list outExtE st.bf

set_option maxHeartbeats 1200000 in
theorem appendVertexOutOrdered_meets {w : ℕ} {p : Program} {f evalBktP : ℕ}
    (hp : p.procs[f]? = some (appendVertexOutOrdered evalBktP))
    (heval : Meets w p evalBktP ((evalBucketSpec w).withCost fun _ _ => 60)) :
    Meets w p f ((appendVertexOutOrderedSpec w).withCost fun x _ =>
      400 * (outSorted x.2.1 x.2.2.2.2.2.2.1).length + 150) := by
  sep_enter ⟨G, D, side, w1, w2, buf, u, pos⟩ with hG hn hlr hu hw1 hw2 hwok hbuf hpos_le hnm hw
  have hout := outSorted_isOutSorted hG D
  have houtE_len := length_outSortedEdges hG D
  have hlo_le_hi : start (outSorted D) u ≤ start (outSorted D) (u + 1) := by rw [start_succ]; wr_omega
  have hdeg_eq : start (outSorted D) (u + 1) - start (outSorted D) u = (outSorted D u).length := by
    rw [start_succ, Nat.add_sub_cancel_left]
  have hhi_le_m : start (outSorted D) (u + 1) ≤ G.m := start_outSorted_le hG D (by wr_omega)
  sep_step -- lo := mem[outOff + u]
  sep_step -- hi := mem[outOff + u + 1]
  have hlo_eq : lo = start (outSorted D) u := by rw [hlo]; exact outSortedOffsets_getElem D (by wr_omega)
  have hhi_eq : hi = start (outSorted D) (u + 1) := by rw [hhi]; exact outSortedOffsets_getElem D (by wr_omega)
  rw [hlo_eq, hhi_eq]
  sep_step -- deg := hi - lo
  rw [hdeg_eq] at hdeg; subst hdeg
  sep_step -- if deg < 2
  · have ho_eq := outOrdered_of_len_lt_two D side u hcond
    sep_for
      (fun k (bf : List ℕ) =>
        let r := k - start (outSorted D) u
        ⟨[ht, lp1, lp2, lp1E, lp2E, sideA, outOff, outE, outExtE, u, pos + r,
            start (outSorted D) u, start (outSorted D) (u + 1), (outSorted D u).length,
            k, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          start (outSorted D) u ≤ k ∧ k ≤ start (outSorted D) (u + 1) ∧ bf.length = G.n + G.m ∧
            bf.take (pos + r) = buf.take pos ++ (outSorted D u).take r,
          30 * (start (outSorted D) (u + 1) - k) + 10,
          [Assn.list ht (heightList D), Assn.list lp1 (lowptList D), Assn.list lp2 (lowpt2List D),
            Assn.list lp1E w1, Assn.list lp2E w2, Assn.list sideA (sideList G.m side),
            Assn.list outOff (outSortedOffsets D), Assn.list outE (outSortedEdges D),
            Assn.list outExtE bf]⟩)
      with bf
    · wr_set r := k - start (outSorted D) u
      have hr_lt : r < (outSorted D u).length := by wr_omega
      have hget : (outSortedEdges D)[k]'(by rw [houtE_len]; wr_omega) =
          (outSorted D u)[r]'hr_lt := by
        simpa [show start (outSorted D) u + r = k by wr_omega] using outSortedEdges_getElem hG D hu hr_lt
      sep_run
      rw [show pos + (k + 1 - start (outSorted D) u) = (pos + r) + 1 by wr_omega,
        take_set_append_singleton (by wr_omega) hinv_3,
        show k + 1 - start (outSorted D) u = r + 1 by wr_omega,
        List.take_add_one, List.getElem?_eq_getElem hr_lt, Option.toList_some,
        List.append_assoc, hget]
    · sep_run
      rw [hdeg_eq, List.take_length] at hinv_3
      rw [hdeg_eq, ho_eq]; exact hinv_3
  · -- `deg ≥ 2`: `outSorted D u = e₁ :: e₂ :: rest`
    obtain ⟨e₁, e₂, rest, hout_u⟩ : ∃ e₁ e₂ rest, outSorted D u = e₁ :: e₂ :: rest := by
      cases h : outSorted D u with
      | nil => simp [h] at hcond
      | cons a tl =>
        cases tl with
        | nil => simp [h] at hcond
        | cons b rs => exact ⟨a, b, rs, rfl⟩
    have he₁_val : (outSortedEdges D)[start (outSorted D) u]'(by rw [length_outSortedEdges hG]; wr_omega) = e₁ := by
      have h0 : 0 < (outSorted D u).length := by wr_omega
      have h1 := outSortedEdges_getElem hG D hu h0
      simp only [Nat.add_zero] at h1; rw [h1]; simp [hout_u]
    have he₂_val : (outSortedEdges D)[start (outSorted D) u + 1]'(by rw [length_outSortedEdges hG]; wr_omega) = e₂ := by
      have h1 : 1 < (outSorted D u).length := by wr_omega
      have h2 := outSortedEdges_getElem hG D hu h1
      rw [h2]; simp [hout_u]
    have he₁_lt : e₁ < G.m := ((hout.mem_iff u hu e₁).mp (by rw [hout_u]; exact List.mem_cons_self ..)).1
    have he₂_lt : e₂ < G.m := ((hout.mem_iff u hu e₂).mp (by rw [hout_u]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
    sep_step -- e1 := mem[outE + lo]
    rw [he₁_val] at he1; subst e1
    sep_step -- e2 := mem[outE + lo + 1]
    rw [he₂_val] at he2; subst e2
    sep_step -- lam := mem[lp1 + e1]
    rw [show (lowptList D)[e₁]'(by simp [lowptList]; exact he₁_lt) = D.lowpt e₁ by simp [lowptList]] at hlam
    subst lam
    sep_step -- l2 := mem[lp1 + e2]
    rw [show (lowptList D)[e₂]'(by simp [lowptList]; exact he₂_lt) = D.lowpt e₂ by simp [lowptList]] at hl2
    subst l2
    sep_step -- hu := mem[ht + u]
    rw [show (heightList D)[u]'(by simp [heightList]; exact hu) = D.height u by simp [heightList]] at hhu_1
    subst hu_1
    sep_step -- uniq := lam < l2
    subst uniq
    wr_set p0 := fun e => outBucket D (outSorted D) side u e == 0
    wr_set p1 := fun e => outBucket D (outSorted D) side u e == 1
    wr_set p2 := fun e => outBucket D (outSorted D) side u e == 2
    wr_set L0 := ((outSorted D u).filter p0).reverse
    wr_set L1 := (outSorted D u).filter p1
    wr_set L2 := (outSorted D u).filter p2
    have hlen_sum : L0.length + L1.length + L2.length = (outSorted D u).length := by
      have hperm := (outOrdered_perm D (outSorted D) side u).length_eq
      unfold outOrdered at hperm
      simp only [List.length_append] at hperm
      exact hperm
    wr_set fst0 : FilterScanState := ⟨buf, 0, 0⟩
    have hfold0 :
        Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
        Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
        Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
        Assn.list outExtE buf =
        filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst0 := rfl
    sep_apply hfold0
    -- Scan 1: reverse filter bucket 0 (`t in 0 .. deg`)
    sep_for
      (fun t (fst : FilterScanState) =>
        let seg := ((outSorted D u).reverse.take t).filter p0
        ⟨[ht, lp1, lp2, lp1E, lp2E, sideA, outOff, outE, outExtE, u, pos + seg.length,
            start (outSorted D) u, start (outSorted D) (u + 1), (outSorted D u).length,
            0, e₁, e₂, D.lowpt e₁, D.lowpt e₂, D.height u,
            (if D.lowpt e₁ < D.lowpt e₂ then 1 else 0), t, fst.e, fst.bkt],
          t ≤ (outSorted D u).length ∧ fst.bf.length = G.n + G.m ∧
            fst.bf.take (pos + seg.length) = buf.take pos ++ seg,
          110 * ((outSorted D u).length - t) + 245 * (outSorted D u).length + 100,
          [filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst]⟩)
      with fst
    · have hunf : filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst =
          Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
          Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
          Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
          Assn.list outExtE fst.bf := rfl
      sep_apply hunf
      wr_set idx := (outSorted D u).length - 1 - t
      have hidx_lt : idx < (outSorted D u).length := by wr_omega
      wr_set ev := (outSorted D u)[idx]'hidx_lt
      have hev_mem : ev ∈ outSorted D u := List.getElem_mem hidx_lt
      have hev_lt : ev < G.m := ((hout.mem_iff u hu ev).mp hev_mem).1
      have hwev : WitnessOk D w1 w2 ev := hwok ev hev_lt
      have hpos_idx : start (outSorted D) (u + 1) - 1 - t = start (outSorted D) u + idx := by wr_omega
      have hstep := filter_reverse_take_step (outSorted D u) p0 hhi_1
      have hseg_le : (((outSorted D u).reverse.take t).filter p0).length < (outSorted D u).length := by
        have h1 := List.length_filter_le p0 ((outSorted D u).reverse.take t)
        have h2 : ((outSorted D u).reverse.take t).length = t := by simp; wr_omega
        wr_omega
      sep_step -- e := mem[outE + (hi - 1 - t)]
      have he_eq : e = ev := by
        rw [he]; simp only [hpos_idx]; exact outSortedEdges_getElem hG D hu hidx_lt
      subst he_eq
      sep_step from ⟨G, D, side, w1, w2, u, ev, e₁, e₂, rest⟩ -- bkt := evalBktP(...)
      subst bkt
      sep_step -- if bkt == 0
      · have hp0_t : p0 ev = true := beq_iff_eq.mpr hcond_1
        have hseg_next : ((outSorted D u).reverse.take (t + 1)).filter p0 =
            ((outSorted D u).reverse.take t).filter p0 ++ [ev] := by
          rw [hstep]; simp only [ev, idx, hp0_t, ↓reduceIte]
        sep_step -- mem[outExtE + pos] := e
        sep_step -- pos := pos + 1
        subst pos_1
        wr_set fst' : FilterScanState :=
          ⟨fst.bf.set (pos + (((outSorted D u).reverse.take t).filter p0).length) ev, ev, 0⟩
        have hfold' :
            Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
            Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
            Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
            Assn.list outExtE (fst.bf.set (pos + (((outSorted D u).reverse.take t).filter p0).length) ev) =
            filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst' := rfl
        have hbf_len' : fst'.bf.length = G.n + G.m := by simp [fst', hinv_1]
        have hbf_tk' : fst'.bf.take (pos + (((outSorted D u).reverse.take (t + 1)).filter p0).length) =
            buf.take pos ++ ((outSorted D u).reverse.take (t + 1)).filter p0 := by
          rw [hseg_next, show pos + ((((outSorted D u).reverse.take t).filter p0) ++ [ev]).length =
              (pos + (((outSorted D u).reverse.take t).filter p0).length) + 1 by simp; wr_omega]
          simpa [fst', List.append_assoc] using take_set_append_singleton (by wr_omega) hinv_2
        sep_apply hfold'
        rw [hcond_1, show pos + (((outSorted D u).reverse.take t).filter p0).length + 1 =
            pos + (((outSorted D u).reverse.take (t + 1)).filter p0).length by rw [hseg_next]; simp; wr_omega]
        sep_step -- skip
      · have hp0_f : p0 ev = false := beq_false_of_ne hcond_1
        have hseg_next : ((outSorted D u).reverse.take (t + 1)).filter p0 =
            ((outSorted D u).reverse.take t).filter p0 := by
          rw [hstep]; simp only [ev, idx, hp0_f, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        wr_set fst' : FilterScanState := ⟨fst.bf, ev, outBucket D (outSorted D) side u ev⟩
        have hfold' :
            Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
            Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
            Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
            Assn.list outExtE fst.bf =
            filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst' := rfl
        have hbf_tk' : fst'.bf.take (pos + (((outSorted D u).reverse.take (t + 1)).filter p0).length) =
            buf.take pos ++ ((outSorted D u).reverse.take (t + 1)).filter p0 := by
          rw [hseg_next]; exact hinv_2
        sep_apply hfold'
        rw [← hseg_next]
        sep_step -- skip
    · -- Post Scan 1: `buf` holds `buf.take pos ++ L0` at `pos0 := pos + L0.length`
      have hL0_eq : ((outSorted D u).reverse.take (outSorted D u).length).filter p0 = L0 := by
        rw [show (outSorted D u).length = (outSorted D u).reverse.length by simp,
          List.take_length, List.filter_reverse]
      rw [hL0_eq] at hinv_2 ⊢
      wr_set pos1 := pos + L0.length
      -- Scan 2: filter bucket 1 (`k in lo .. hi`)
      sep_for
        (fun k (fst2 : FilterScanState) =>
          let r := k - start (outSorted D) u
          let seg := ((outSorted D u).take r).filter p1
          ⟨[ht, lp1, lp2, lp1E, lp2E, sideA, outOff, outE, outExtE, u, pos1 + seg.length,
              start (outSorted D) u, start (outSorted D) (u + 1), (outSorted D u).length,
              k, e₁, e₂, D.lowpt e₁, D.lowpt e₂, D.height u,
              (if D.lowpt e₁ < D.lowpt e₂ then 1 else 0), (outSorted D u).length,
              fst2.e, fst2.bkt],
            start (outSorted D) u ≤ k ∧ k ≤ start (outSorted D) (u + 1) ∧ fst2.bf.length = G.n + G.m ∧
              fst2.bf.take (pos1 + seg.length) = buf.take pos ++ L0 ++ seg,
            110 * (start (outSorted D) (u + 1) - k) + 125 * (outSorted D u).length + 55,
            [filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst2]⟩)
        with fst2
      · have hunf : filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst2 =
            Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
            Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
            Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
            Assn.list outExtE fst2.bf := rfl
        sep_apply hunf
        wr_set r := k - start (outSorted D) u
        have hr_lt : r < (outSorted D u).length := by wr_omega
        wr_set ev := (outSorted D u)[r]'hr_lt
        have hev_mem : ev ∈ outSorted D u := List.getElem_mem hr_lt
        have hev_lt : ev < G.m := ((hout.mem_iff u hu ev).mp hev_mem).1
        have hwev : WitnessOk D w1 w2 ev := hwok ev hev_lt
        have hstep := filter_take_step (outSorted D u) p1 hr_lt
        have hseg_le : (((outSorted D u).take r).filter p1).length < L1.length ∨ p1 ev = false := by
          by_cases h1 : p1 ev = true
          · left
            have hle : (((outSorted D u).take (r + 1)).filter p1).length ≤ L1.length :=
              ((List.take_sublist _ _).filter p1).length_le
            rw [hstep, if_pos h1, List.length_append, List.length_singleton] at hle; wr_omega
          · right; exact Bool.eq_false_iff.mpr h1
        sep_step -- e := mem[outE + k]
        have he_eq : e = ev := by
          rw [he]
          simpa [show start (outSorted D) u + r = k by wr_omega] using outSortedEdges_getElem hG D hu hr_lt
        subst e
        sep_step from ⟨G, D, side, w1, w2, u, ev, e₁, e₂, rest⟩ -- bkt := evalBktP(...)
        subst bkt
        sep_step -- if bkt == 1
        · have hp1_t : p1 ev = true := beq_iff_eq.mpr hcond_1
          have hseg_lt : (((outSorted D u).take r).filter p1).length < L1.length := by
            rcases hseg_le with h | h; exact h; rw [hp1_t] at h; cases h
          have hseg_next : ((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p1 =
              ((outSorted D u).take r).filter p1 ++ [ev] := by
            rw [show k + 1 - start (outSorted D) u = r + 1 by wr_omega, hstep]; simp only [ev, hp1_t, ↓reduceIte]
          sep_step -- mem[outExtE + pos] := e
          sep_step -- pos := pos + 1
          subst pos_1
          wr_set fst' : FilterScanState :=
            ⟨fst2.bf.set (pos1 + (((outSorted D u).take r).filter p1).length) ev, ev, 1⟩
          have hfold' :
              Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
              Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
              Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
              Assn.list outExtE (fst2.bf.set (pos1 + (((outSorted D u).take r).filter p1).length) ev) =
              filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst' := rfl
          have hbf_len' : fst'.bf.length = G.n + G.m := by simp [fst', hinv_3_2]
          have hbf_tk' : fst'.bf.take (pos1 + (((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p1).length) =
              buf.take pos ++ L0 ++ ((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p1 := by
            rw [hseg_next, show pos1 + ((((outSorted D u).take r).filter p1) ++ [ev]).length =
                (pos1 + (((outSorted D u).take r).filter p1).length) + 1 by simp; wr_omega]
            simpa [fst', List.append_assoc] using take_set_append_singleton (by wr_omega) hinv_3_3
          sep_apply hfold'
          rw [hcond_1, show pos1 + (((outSorted D u).take r).filter p1).length + 1 =
              pos1 + (((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p1).length by
            rw [hseg_next]; simp; wr_omega]
          sep_step -- skip
        · have hp1_f : p1 ev = false := beq_false_of_ne hcond_1
          have hseg_next : ((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p1 =
              ((outSorted D u).take r).filter p1 := by
            rw [show k + 1 - start (outSorted D) u = r + 1 by wr_omega, hstep]
            simp only [ev, hp1_f, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          wr_set fst' : FilterScanState := ⟨fst2.bf, ev, outBucket D (outSorted D) side u ev⟩
          have hfold' :
              Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
              Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
              Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
              Assn.list outExtE fst2.bf =
              filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst' := rfl
          have hbf_tk' : fst'.bf.take (pos1 + (((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p1).length) =
              buf.take pos ++ L0 ++ ((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p1 := by
            rw [hseg_next]; exact hinv_3_3
          sep_apply hfold'
          rw [← hseg_next]
          sep_step -- skip
      · -- Post Scan 2: `buf` holds `buf.take pos ++ L0 ++ L1` at `pos2 := pos1 + L1.length`
        have hL1_eq : ((outSorted D u).take (start (outSorted D) (u + 1) - start (outSorted D) u)).filter p1 = L1 := by
          rw [hdeg_eq, List.take_length]
        rw [hL1_eq] at hinv_3_3 ⊢
        wr_set pos2 := pos1 + L1.length
        -- Scan 3: filter bucket 2 (`k in lo .. hi`)
        sep_for
          (fun k (fst3 : FilterScanState) =>
            let r := k - start (outSorted D) u
            let seg := ((outSorted D u).take r).filter p2
            ⟨[ht, lp1, lp2, lp1E, lp2E, sideA, outOff, outE, outExtE, u, pos2 + seg.length,
                start (outSorted D) u, start (outSorted D) (u + 1), (outSorted D u).length,
                k, e₁, e₂, D.lowpt e₁, D.lowpt e₂, D.height u,
                (if D.lowpt e₁ < D.lowpt e₂ then 1 else 0), (outSorted D u).length,
                fst3.e, fst3.bkt],
              start (outSorted D) u ≤ k ∧ k ≤ start (outSorted D) (u + 1) ∧ fst3.bf.length = G.n + G.m ∧
                fst3.bf.take (pos2 + seg.length) = buf.take pos ++ L0 ++ L1 ++ seg,
              110 * (start (outSorted D) (u + 1) - k) + 15,
              [filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst3]⟩)
          with fst3
        · have hunf : filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst3 =
              Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
              Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
              Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
              Assn.list outExtE fst3.bf := rfl
          sep_apply hunf
          wr_set r := k - start (outSorted D) u
          have hr_lt : r < (outSorted D u).length := by wr_omega
          wr_set ev := (outSorted D u)[r]'hr_lt
          have hev_mem : ev ∈ outSorted D u := List.getElem_mem hr_lt
          have hev_lt : ev < G.m := ((hout.mem_iff u hu ev).mp hev_mem).1
          have hwev : WitnessOk D w1 w2 ev := hwok ev hev_lt
          have hstep := filter_take_step (outSorted D u) p2 hr_lt
          have hseg_le : (((outSorted D u).take r).filter p2).length < L2.length ∨ p2 ev = false := by
            by_cases h2 : p2 ev = true
            · left
              have hle : (((outSorted D u).take (r + 1)).filter p2).length ≤ L2.length :=
                ((List.take_sublist _ _).filter p2).length_le
              rw [hstep, if_pos h2, List.length_append, List.length_singleton] at hle; wr_omega
            · right; exact Bool.eq_false_iff.mpr h2
          sep_step -- e := mem[outE + k]
          have he_eq : e = ev := by
            rw [he]
            simpa [show start (outSorted D) u + r = k by wr_omega] using outSortedEdges_getElem hG D hu hr_lt
          subst e
          sep_step from ⟨G, D, side, w1, w2, u, ev, e₁, e₂, rest⟩ -- bkt := evalBktP(...)
          subst bkt
          sep_step -- if bkt == 2
          · have hp2_t : p2 ev = true := beq_iff_eq.mpr hcond_1
            have hseg_lt : (((outSorted D u).take r).filter p2).length < L2.length := by
              rcases hseg_le with h | h; exact h; rw [hp2_t] at h; cases h
            have hseg_next : ((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p2 =
                ((outSorted D u).take r).filter p2 ++ [ev] := by
              rw [show k + 1 - start (outSorted D) u = r + 1 by wr_omega, hstep]; simp only [ev, hp2_t, ↓reduceIte]
            sep_step -- mem[outExtE + pos] := e
            sep_step -- pos := pos + 1
            subst pos_1
            wr_set fst' : FilterScanState :=
              ⟨fst3.bf.set (pos2 + (((outSorted D u).take r).filter p2).length) ev, ev, 2⟩
            have hfold' :
                Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
                Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
                Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
                Assn.list outExtE (fst3.bf.set (pos2 + (((outSorted D u).take r).filter p2).length) ev) =
                filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst' := rfl
            have hbf_len' : fst'.bf.length = G.n + G.m := by simp [fst', hinv_4_2]
            have hbf_tk' : fst'.bf.take (pos2 + (((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p2).length) =
                buf.take pos ++ L0 ++ L1 ++ ((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p2 := by
              rw [hseg_next, show pos2 + ((((outSorted D u).take r).filter p2) ++ [ev]).length =
                  (pos2 + (((outSorted D u).take r).filter p2).length) + 1 by simp; wr_omega]
              simpa [fst', List.append_assoc] using take_set_append_singleton (by wr_omega) hinv_4_3
            sep_apply hfold'
            rw [hcond_1, show pos2 + (((outSorted D u).take r).filter p2).length + 1 =
                pos2 + (((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p2).length by
              rw [hseg_next]; simp; wr_omega]
            sep_step -- skip
          · have hp2_f : p2 ev = false := beq_false_of_ne hcond_1
            have hseg_next : ((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p2 =
                ((outSorted D u).take r).filter p2 := by
              rw [show k + 1 - start (outSorted D) u = r + 1 by wr_omega, hstep]
              simp only [ev, hp2_f, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            wr_set fst' : FilterScanState := ⟨fst3.bf, ev, outBucket D (outSorted D) side u ev⟩
            have hfold' :
                Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
                Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
                Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
                Assn.list outExtE fst3.bf =
                filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst' := rfl
            have hbf_tk' : fst'.bf.take (pos2 + (((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p2).length) =
                buf.take pos ++ L0 ++ L1 ++ ((outSorted D u).take (k + 1 - start (outSorted D) u)).filter p2 := by
              rw [hseg_next]; exact hinv_4_3
            sep_apply hfold'
            rw [← hseg_next]
            sep_step -- skip
        · -- Post Scan 3: return `pos2 + L2.length = pos + (outSorted D u).length`!
          have hunf : filterScanMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtE D side w1 w2 fst3 =
              Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
              Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
              Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
              Assn.list outExtE fst3.bf := rfl
          sep_apply hunf
          have hL2_eq : ((outSorted D u).take (start (outSorted D) (u + 1) - start (outSorted D) u)).filter p2 = L2 := by
            rw [hdeg_eq, List.take_length]
          rw [hL2_eq] at hinv_4_3 ⊢
          have hpos_final : pos2 + L2.length = pos + (outSorted D u).length := by wr_omega
          have hbf_final : fst3.bf.take (pos + (outSorted D u).length) =
              buf.take pos ++ outOrdered D (outSorted D) side u := by
            rw [hpos_final] at hinv_4_3
            simpa [outOrdered, L0, L1, L2, p0, p1, p2, List.append_assoc] using hinv_4_3
          rw [hpos_final]
          sep_run
    · simp [fst0]

/-- Builds the CSR arrays `(outExtOff, outExtE)` for `outExt G D (outSorted D) side`. -/
wram_def buildOutExt (appOrdP appBrP : ℕ)
    (ht, lp1, lp2, lp1E, lp2E, side, outOff, outE, outExtOff, outExtE, n, m, r0, extra) {
  pos := 0
  for u in 0 .. n {
    mem[outExtOff + u] := pos
    pos := appOrdP(ht, lp1, lp2, lp1E, lp2E, side, outOff, outE, outExtE, u, pos)
    pos := appBrP(outExtE, u, r0, m, extra, pos)
    skip
  }
  mem[outExtOff + n] := pos
  return 0
}

/-- Specification of `buildOutExt`. -/
def buildOutExtSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × (ℕ → Bool) × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨G, D, side, w1, w2, off0, buf0⟩ args =>
    ⨆ (ht : ℕ) (lp1 : ℕ) (lp2 : ℕ) (lp1E : ℕ) (lp2E : ℕ) (sideA : ℕ)
      (outOff : ℕ) (outE : ℕ) (outExtOff : ℕ) (outExtE : ℕ),
      ⌜args = [ht, lp1, lp2, lp1E, lp2E, sideA, outOff, outE, outExtOff, outExtE,
          G.n, G.m, primaryRoot G D, (extraRoots G D).length] ∧
        G.IsSimple ∧ 2 ≤ G.n ∧ D.IsLRPartition side ∧
        w1.length = G.m ∧ w2.length = G.m ∧ (∀ e < G.m, WitnessOk D w1 w2 e) ∧
        off0.length = G.n + 1 ∧ buf0.length = G.n + G.m ∧
        G.n + G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list outExtOff off0 * Assn.list outExtE buf0
  post := fun ⟨G, D, side, w1, w2, _, _⟩ args res =>
    ⨆ (ht : ℕ) (lp1 : ℕ) (lp2 : ℕ) (lp1E : ℕ) (lp2E : ℕ) (sideA : ℕ)
      (outOff : ℕ) (outE : ℕ) (outExtOff : ℕ) (outExtE : ℕ) (buf' : List ℕ),
      ⌜args = [ht, lp1, lp2, lp1E, lp2E, sideA, outOff, outE, outExtOff, outExtE,
          G.n, G.m, primaryRoot G D, (extraRoots G D).length] ∧
        res = 0 ∧ buf'.length = G.n + G.m ∧ buf'.take (extM G D) = outExtEdges D side⌝ *
      Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE buf'

structure BuildOutExtState where
  off : List ℕ
  buf : List ℕ

def buildOutExtMem {G : Graph} (ht lp1 lp2 lp1E lp2E sideA outOff outE outExtOff outExtE : ℕ)
    (D : DfsForest G) (side : ℕ → Bool) (w1 w2 : List ℕ) (st : BuildOutExtState) : Assn :=
  Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
  Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
  Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
  Assn.list outExtOff st.off * Assn.list outExtE st.buf

set_option maxHeartbeats 1000000 in
theorem buildOutExt_meets {w : ℕ} {p : Program} {f appOrdP appBrP : ℕ}
    (hp : p.procs[f]? = some (buildOutExt appOrdP appBrP))
    (hord : Meets w p appOrdP ((appendVertexOutOrderedSpec w).withCost fun x _ =>
      400 * (outSorted x.2.1 x.2.2.2.2.2.2.1).length + 150))
    (hbr : Meets w p appBrP ((appendBridgesSpec w).withCost fun x _ =>
      35 * (if x.2.2.2.1 = primaryRoot x.1 x.2.1 then (extraRoots x.1 x.2.1).length else 0) + 25)) :
    Meets w p f ((buildOutExtSpec w).withCost fun x _ => 400 * x.1.m + 630 * x.1.n + 200) := by
  sep_enter ⟨G, D, side, w1, w2, off0, buf0⟩ with hG hn hlr hw1 hw2 hwok hoff0 hbuf0 hnm hw
  have hn0 : 0 < G.n := by wr_omega
  have hex_lt := extraRoots_length_lt (D := D) hG hn0
  have hstart_n := start_outExt_n hG D side hn0
  have hlen_outExt : ∀ u < G.n, (outExt G D (outSorted D) side u).length =
      (outSorted D u).length + if u = primaryRoot G D then (extraRoots G D).length else 0 := by
    intro u _
    unfold outExt
    split_ifs
    · simp [(outOrdered_perm D (outSorted D) side u).length_eq, bridgeEdges]
    · simp [(outOrdered_perm D (outSorted D) side u).length_eq]
  sep_step -- pos := 0
  wr_set st0 : BuildOutExtState := ⟨off0, buf0⟩
  have hfold0 :
      Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
      Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
      Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
      Assn.list outExtOff off0 * Assn.list outExtE buf0 =
      buildOutExtMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtOff outExtE D side w1 w2 st0 := rfl
  sep_apply hfold0
  sep_for
    (fun u (st : BuildOutExtState) =>
      ⟨[ht, lp1, lp2, lp1E, lp2E, sideA, outOff, outE, outExtOff, outExtE,
          G.n, G.m, primaryRoot G D, (extraRoots G D).length,
          start (outExt G D (outSorted D) side) u, u],
        u ≤ G.n ∧ st.off.length = G.n + 1 ∧ st.buf.length = G.n + G.m ∧
          st.off.take u = (outExtOffsets D side).take u ∧
          st.buf.take (start (outExt G D (outSorted D) side) u) =
            targets u (outExt G D (outSorted D) side),
        400 * (extM G D - start (outExt G D (outSorted D) side) u) + 210 * (G.n - u) + 30,
        [buildOutExtMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtOff outExtE D side w1 w2 st]⟩)
    with st
  · have hunf : buildOutExtMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtOff outExtE D side w1 w2 st =
        Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
        Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
        Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
        Assn.list outExtOff st.off * Assn.list outExtE st.buf := rfl
    sep_apply hunf
    have hsu_succ : start (outExt G D (outSorted D) side) (u + 1) =
        start (outExt G D (outSorted D) side) u + (outExt G D (outSorted D) side u).length :=
      start_succ _ _
    have hsu_le : start (outExt G D (outSorted D) side) (u + 1) ≤ extM G D := by
      rw [← hstart_n]; exact start_mono _ (by wr_omega)
    have hlu := hlen_outExt u hhi
    have hpos_ord_le : start (outExt G D (outSorted D) side) u + (outSorted D u).length ≤ G.n + G.m := by
      unfold extM at hsu_le; wr_omega
    sep_step -- mem[outExtOff + u] := pos
    sep_step from ⟨G, D, side, w1, w2, st.buf, u, start (outExt G D (outSorted D) side) u⟩
    have hpos0_eq : pos = start (outExt G D (outSorted D) side) u + (outSorted D u).length := by wr_omega
    subst hpos0_eq
    have hpos_br_le :
        start (outExt G D (outSorted D) side) u + (outSorted D u).length +
          (if u = primaryRoot G D then (extraRoots G D).length else 0) ≤ G.n + G.m := by
      unfold extM at hsu_le; wr_omega
    sep_step from ⟨G, D, buf', u, start (outExt G D (outSorted D) side) u + (outSorted D u).length⟩
    wr_set st' : BuildOutExtState := ⟨st.off.set u (start (outExt G D (outSorted D) side) u), buf'_1⟩
    have hfold' :
        Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
        Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
        Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
        Assn.list outExtOff (st.off.set u (start (outExt G D (outSorted D) side) u)) *
        Assn.list outExtE buf'_1 =
        buildOutExtMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtOff outExtE D side w1 w2 st' := rfl
    sep_apply hfold'
    have hpos_next :
        start (outExt G D (outSorted D) side) u + (outSorted D u).length +
          (if u = primaryRoot G D then (extraRoots G D).length else 0) =
        start (outExt G D (outSorted D) side) (u + 1) := by wr_omega
    have hpos1_eq : pos = start (outExt G D (outSorted D) side) (u + 1) := by wr_omega
    subst hpos1_eq
    have hoff_len_next : st'.off.length = G.n + 1 := by simp [st', hinv_1]
    have hoff_tk_next : st'.off.take (u + 1) = (outExtOffsets D side).take (u + 1) := by
      dsimp only [st']
      rw [take_set_append_singleton (by wr_omega) hinv_3, List.take_add_one,
        List.getElem?_eq_getElem (by rw [length_outExtOffsets]; wr_omega), Option.toList_some,
        outExtOffsets_getElem D side (by wr_omega)]
    have hbuf_tk_next : st'.buf.take (start (outExt G D (outSorted D) side) (u + 1)) =
        targets (u + 1) (outExt G D (outSorted D) side) := by
      dsimp only [st']
      have htk2 : buf'_1.take (start (outExt G D (outSorted D) side) (u + 1)) =
          buf'.take (start (outExt G D (outSorted D) side) u + (outSorted D u).length) ++
            (if u = primaryRoot G D then bridgeEdges G D else []) := by
        rw [← hpos_next]; assumption
      have htk1 : buf'.take (start (outExt G D (outSorted D) side) u + (outSorted D u).length) =
          st.buf.take (start (outExt G D (outSorted D) side) u) ++ outOrdered D (outSorted D) side u := by
        assumption
      rw [htk2, htk1, hinv_4, targets_succ]
      unfold outExt
      split_ifs <;> simp [List.append_assoc]
    sep_step -- skip
  · -- Post loop (`u = G.n`): write `outExtOff[n] := extM G D`
    have hunf : buildOutExtMem ht lp1 lp2 lp1E lp2E sideA outOff outE outExtOff outExtE D side w1 w2 st =
        Assn.list ht (heightList D) * Assn.list lp1 (lowptList D) * Assn.list lp2 (lowpt2List D) *
        Assn.list lp1E w1 * Assn.list lp2E w2 * Assn.list sideA (sideList G.m side) *
        Assn.list outOff (outSortedOffsets D) * Assn.list outE (outSortedEdges D) *
        Assn.list outExtOff st.off * Assn.list outExtE st.buf := rfl
    sep_apply hunf
    rw [hstart_n] at hinv_4 ⊢
    sep_step -- mem[outExtOff + n] := pos
    have hoff_eq : st.off.set G.n (extM G D) = outExtOffsets D side := by
      have htk := take_set_append_singleton (by wr_omega) hinv_3 (x := extM G D)
      have hlen_l : (st.off.set G.n (extM G D)).length = G.n + 1 := by simp [hinv_1]
      rw [← hlen_l, List.take_length] at htk
      rw [htk]
      conv_rhs => rw [← List.take_length (l := outExtOffsets D side)]
      rw [length_outExtOffsets, List.take_add_one,
        List.getElem?_eq_getElem (by rw [length_outExtOffsets]; wr_omega), Option.toList_some,
        outExtOffsets_getElem D side le_rfl, hstart_n]
    rw [hoff_eq]
    sep_run
  · unfold extM; simp [start]; wr_omega

/-- Module containing Part 1 embedding procedures (`emitTrivialRot`, `scanWitnesses`,
`computeWitnesses`, `evalBucket`, `buildExtTree`, `appendBridges`, `appendVertexOutOrdered`,
`buildOutExt`). -/
def embedTreeMod : Module String :=
  ⟨[("emitTrivialRot", fun _ => emitTrivialRot),
    ("scanWitnesses", fun _ => scanWitnesses),
    ("computeWitnesses", fun idx => computeWitnesses (idx "scanWitnesses")),
    ("evalBucket", fun _ => evalBucket),
    ("wireBridges", fun _ => wireBridges),
    ("buildExtTree", fun idx => buildExtTree (idx "wireBridges")),
    ("appendBridges", fun _ => appendBridges),
    ("appendVertexOutOrdered", fun idx => appendVertexOutOrdered (idx "evalBucket")),
    ("buildOutExt", fun idx => buildOutExt (idx "appendVertexOutOrdered") (idx "appendBridges"))]⟩

end MinorDecomp.Planarity


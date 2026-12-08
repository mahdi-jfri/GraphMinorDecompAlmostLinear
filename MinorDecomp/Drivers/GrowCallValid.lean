module

public import MinorDecomp.Drivers.GrowCorrect
public import MinorDecomp.Drivers.GrowBudget
public import MinorDecomp.Drivers.GrowChildRun
public import MinorDecomp.Drivers.GrowEmit
public import MinorDecomp.Drivers.GrowTraversal
public import MinorDecomp.Drivers.GrowProcedureLink
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Invariant and local accounting for recursive Grow calls

This file bridges the word-RAM bucket representation of each recursive call of `Grow`
(`bucketPieceGraph`, `growChildBits`, `growCentreMask`) with the global graph `G` and the
correctness predicate `GrowSubtree` from `GrowCorrect.lean`, and supplies the local linear
space and time bounds fed into `grow_bucket_credits_le` (Lemma 5.2).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram
open scoped BigOperators

/-! ## Global vertex sets of a local Grow call -/

/-- Incoming boundary vertices in global numbering of `G`. -/
def growCallX (labels : List ℕ) (b : ℕ) : Finset ℕ :=
  (labels.take b).toFinset

/-- Private vertices in global numbering of `G`. -/
def growCallU (labels : List ℕ) (b : ℕ) : Finset ℕ :=
  (labels.drop b).toFinset

/-- Invariant holding on every recursive call `(J, labels, b, u)` of `Grow` on `(H, G)`. -/
structure GrowCallValid (H G : Graph) (R : ℕ) (J : Graph) (labels : List ℕ) (b u : ℕ) : Prop where
  isSimple : J.IsSimple
  noMinor : ¬ H.HasMinor J
  n_eq : J.n = b + u
  u_pos : 0 < u
  b_le : b ≤ 6 * R
  labels_len : labels.length = J.n
  labels_nodup : labels.Nodup
  labels_lt : ∀ v ∈ labels, v < G.n
  priv_conn : J.IsConnectedSet (Finset.Ico b J.n)
  priv_nbr : J.openNbr (Finset.Ico b J.n) = Finset.range b
  adj_iff : ∀ x < J.n, ∀ y < J.n,
    J.adj.Adj x y ↔ G.adj.Adj (labels.getD x 0) (labels.getD y 0) ∧ (b ≤ x ∨ b ≤ y)
  noCross : ∀ e ∈ G.edges,
    (e.1 ∈ growCallU labels b → e.2 ∈ growCallU labels b ∪ growCallX labels b) ∧
    (e.2 ∈ growCallU labels b → e.1 ∈ growCallU labels b ∪ growCallX labels b)

namespace GrowCallValid

theorem labels_getD_lt {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) {i : ℕ} (hi : i < J.n) :
    labels.getD i 0 < G.n := by
  have hi' : i < labels.length := h.labels_len.symm ▸ hi
  rw [List.getD_eq_getElem _ _ hi']
  exact h.labels_lt _ (List.getElem_mem hi')

theorem labels_getD_inj {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) {x y : ℕ} (hx : x < J.n) (hy : y < J.n) :
    labels.getD x 0 = labels.getD y 0 ↔ x = y := by
  have hx' : x < labels.length := h.labels_len.symm ▸ hx
  have hy' : y < labels.length := h.labels_len.symm ▸ hy
  rw [List.getD_eq_getElem _ _ hx', List.getD_eq_getElem _ _ hy']
  exact h.labels_nodup.getElem_inj_iff

theorem mem_X_iff {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) {v : ℕ} :
    v ∈ growCallX labels b ↔ ∃ i < b, labels.getD i 0 = v := by
  unfold growCallX
  rw [List.mem_toFinset, List.mem_iff_getElem]
  have hlen : (labels.take b).length = b := by
    rw [List.length_take, h.labels_len, h.n_eq]; wr_omega
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hib : i < b := hlen ▸ hi
    have hil : i < labels.length := by rw [h.labels_len, h.n_eq]; wr_omega
    exact ⟨i, hib, by rw [List.getD_eq_getElem _ _ hil, List.getElem_take]⟩
  · rintro ⟨i, hib, rfl⟩
    have hil : i < labels.length := by rw [h.labels_len, h.n_eq]; wr_omega
    exact ⟨i, hlen.symm ▸ hib, by rw [List.getElem_take, List.getD_eq_getElem _ _ hil]⟩

theorem mem_U_iff {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) {v : ℕ} :
    v ∈ growCallU labels b ↔ ∃ i < J.n, b ≤ i ∧ labels.getD i 0 = v := by
  unfold growCallU
  rw [List.mem_toFinset, List.mem_iff_getElem]
  have hlen : (labels.drop b).length = u := by
    rw [List.length_drop, h.labels_len, h.n_eq]; wr_omega
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hju : j < u := hlen ▸ hj
    have hil : b + j < labels.length := by rw [h.labels_len, h.n_eq]; wr_omega
    exact ⟨b + j, by rw [h.n_eq]; wr_omega, Nat.le_add_right b j,
      by rw [List.getD_eq_getElem _ _ hil, List.getElem_drop]⟩
  · rintro ⟨i, hi, hbi, rfl⟩
    have hil : i < labels.length := h.labels_len.symm ▸ hi
    have hlt : i - b < (labels.drop b).length := by rw [hlen]; rw [h.n_eq] at hi; wr_omega
    refine ⟨i - b, hlt, ?_⟩
    rw [List.getElem_drop, List.getD_eq_getElem _ _ hil]
    congr 1; wr_omega

theorem mem_UX_iff {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) {v : ℕ} :
    v ∈ growCallU labels b ∪ growCallX labels b ↔ ∃ i < J.n, labels.getD i 0 = v := by
  rw [Finset.mem_union, h.mem_U_iff, h.mem_X_iff]
  constructor
  · rintro (⟨i, hi, _, rfl⟩ | ⟨i, hib, rfl⟩)
    · exact ⟨i, hi, rfl⟩
    · exact ⟨i, by rw [h.n_eq]; wr_omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases hbi : b ≤ i
    · exact Or.inl ⟨i, hi, hbi, rfl⟩
    · exact Or.inr ⟨i, by wr_omega, rfl⟩

theorem disjoint_UX {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) :
    Disjoint (growCallU labels b) (growCallX labels b) := by
  rw [Finset.disjoint_left]
  intro v hvU hvX
  obtain ⟨i, hi, hbi, rfl⟩ := h.mem_U_iff.mp hvU
  obtain ⟨j, hjb, hjEq⟩ := h.mem_X_iff.mp hvX
  have hjlt : j < J.n := by rw [h.n_eq]; wr_omega
  have := (h.labels_getD_inj hi hjlt).mp hjEq.symm
  wr_omega

theorem card_X {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) :
    (growCallX labels b).card = b := by
  unfold growCallX
  rw [List.toFinset_card_of_nodup (h.labels_nodup.take), List.length_take, h.labels_len, h.n_eq]
  wr_omega

theorem U_subset {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) :
    growCallU labels b ⊆ Finset.range G.n := by
  intro v hv
  obtain ⟨i, hi, _, rfl⟩ := h.mem_U_iff.mp hv
  exact Finset.mem_range.mpr (h.labels_getD_lt hi)

theorem X_subset {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) :
    growCallX labels b ⊆ Finset.range G.n := by
  intro v hv
  obtain ⟨i, hib, rfl⟩ := h.mem_X_iff.mp hv
  exact Finset.mem_range.mpr (h.labels_getD_lt (by rw [h.n_eq]; wr_omega))

theorem n_le {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) : J.n ≤ G.n := by
  have hsub : labels.toFinset ⊆ Finset.range G.n := fun v hv =>
    Finset.mem_range.mpr (h.labels_lt v (List.mem_toFinset.mp hv))
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup h.labels_nodup, h.labels_len, Finset.card_range] at hc
  exact hc

theorem m_le {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) : J.m ≤ G.m := by
  classical
  let f : ℕ → ℕ := fun v => labels.getD v 0
  let φ : Sym2 ℕ → Sym2 ℕ := Sym2.map f
  let SJ : Finset (Sym2 ℕ) := (J.edges.map fun e => s(e.1, e.2)).toFinset
  let SG : Finset (Sym2 ℕ) := (G.edges.map fun e => s(e.1, e.2)).toFinset
  have hSJ : SJ.card = J.m := by
    rw [List.toFinset_card_of_nodup h.isSimple.2.2, List.length_map]; rfl
  have hSG : SG.card ≤ G.m := by
    exact (List.toFinset_card_le _).trans (by rw [List.length_map]; rfl)
  have hmem : ∀ s ∈ SJ, φ s ∈ SG := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    have ⟨h1, h2⟩ := h.isSimple.1 e he
    have hne := h.isSimple.2.1 e he
    have hJadj : J.adj.Adj e.1 e.2 := ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
    have hGadj : G.adj.Adj (f e.1) (f e.2) := ((h.adj_iff e.1 h1 e.2 h2).mp hJadj).1
    obtain ⟨_, e', he', hjoin⟩ := hGadj
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨e', he', ?_⟩)
    change s(e'.1, e'.2) = s(f e.1, f e.2)
    rw [Sym2.eq_iff]
    exact hjoin
  have hinj : Set.InjOn φ (SJ : Set (Sym2 ℕ)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs₁)
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs₂)
    have ⟨h11, h12⟩ := h.isSimple.1 e₁ he₁
    have ⟨h21, h22⟩ := h.isSimple.1 e₂ he₂
    change s(f e₁.1, f e₁.2) = s(f e₂.1, f e₂.2) at heq
    rw [Sym2.eq_iff] at heq ⊢
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨(h.labels_getD_inj h11 h21).mp ha, (h.labels_getD_inj h12 h22).mp hb⟩
    · exact Or.inr ⟨(h.labels_getD_inj h11 h22).mp ha, (h.labels_getD_inj h12 h21).mp hb⟩
  calc J.m = SJ.card := hSJ.symm
    _ = (SJ.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ SG.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmem)
    _ ≤ G.m := hSG

theorem size_le {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) : J.size ≤ G.size :=
  Nat.add_le_add h.n_le h.m_le

theorem n_le_mul_u {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) : J.n ≤ (6 * R + 1) * u := by
  have h1 : b ≤ 6 * R * u := h.b_le.trans (Nat.le_mul_of_pos_right _ h.u_pos)
  rw [h.n_eq, Nat.add_mul, one_mul]
  wr_omega

theorem size_le_mul_um {H G : Graph} {R : ℕ} {J : Graph} {labels : List ℕ} {b u : ℕ}
    (h : GrowCallValid H G R J labels b u) : J.size ≤ (6 * R + 1) * (u + J.m) := by
  have hn := h.n_le_mul_u
  have hm : J.m ≤ (6 * R + 1) * J.m := Nat.le_mul_of_pos_left _ (by wr_omega)
  unfold Graph.size
  rw [Nat.mul_add]
  wr_omega

end GrowCallValid

/-! ## Weight sum of `growChildBits` -/

theorem growWeightWords_growChildBits_sum (b u R : ℕ) :
    (growWeightWords (growChildBits b u) R u).sum = b * u + u * (4 * R) := by
  unfold growWeightWords growChildBits
  rw [List.map_append, List.map_replicate, List.map_replicate, List.sum_append]
  simp

/-! ## Root component and child component validity -/

/-- Exact adjacency characterization of `bucketPieceGraph J L N count c`. -/
theorem bucketPieceGraph_adj_iff {J : Graph} {P : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count c : ℕ} (hJ : J.IsValid)
    (h : Wram.IsCompOff J (P : Set ℕ) count L N) (hc : c < count)
    {x y : ℕ} (hx : x < (bucketPieceGraph J L N count c).n)
    (hy : y < (bucketPieceGraph J L N count c).n) :
    (bucketPieceGraph J L N count c).adj.Adj x y ↔
      J.adj.Adj ((N c ++ pieceVerts L J.n count c).getD x 0)
        ((N c ++ pieceVerts L J.n count c).getD y 0) ∧
      ((N c).length ≤ x ∨ (N c).length ≤ y) := by
  let V := N c ++ pieceVerts L J.n count c
  let b := (N c).length
  change (bucketPieceGraph J L N count c).adj.Adj x y ↔
    J.adj.Adj (V.getD x 0) (V.getD y 0) ∧ (b ≤ x ∨ b ≤ y)
  have hN := h.2.2.2.2.2.2.2 c hc
  have hV_nodup : V.Nodup := by
    refine List.nodup_append.mpr ⟨hN.1, pieceVerts_nodup L J.n count hc, ?_⟩
    intro u hu v hv heq
    subst heq
    have huP := ((hN.2 u).mp hu).2.1
    have hvL := ((mem_pieceVerts_iff L J.n count hc).mp hv).2
    have hlt := ((mem_pieceVerts_iff L J.n count hc).mp hv).1
    have hmark := h.2.2.1 u hlt huP
    have hcnt := h.2.1
    wr_omega
  have hxV : x < V.length := hx
  have hyV : y < V.length := hy
  have hgetx : V.getD x 0 = V[x]'hxV := List.getD_eq_getElem _ _ hxV
  have hgety : V.getD y 0 = V[y]'hyV := List.getD_eq_getElem _ _ hyV
  have hidx_eq : ∀ z (hz : z < V.length), V.idxOf (V[z]'hz) = z := fun z hz =>
    hV_nodup.idxOf_getElem z hz
  have hmem_priv : ∀ z (hz : z < V.length),
      V[z]'hz ∈ pieceVerts L J.n count c ↔ b ≤ z := by
    intro z hz
    constructor
    · intro hmem
      by_contra hlt
      have hzb : z < b := by wr_omega
      have hzN : V[z]'hz ∈ N c := by
        rw [List.getElem_append_left hzb]; exact List.getElem_mem hzb
      have hdisj := (List.nodup_append.mp hV_nodup).2.2
      exact hdisj _ hzN _ hmem rfl
    · intro hge
      rw [List.getElem_append_right hge]
      exact List.getElem_mem (by rw [List.length_append] at hz; wr_omega)
  rw [hgetx, hgety, bucketPieceGraph_eq_compPieceGraph hJ h hc]
  constructor
  · rintro ⟨hne, e, he, hjoin⟩
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
    obtain ⟨holdJ, hinside⟩ := List.mem_filter.mp hold
    have hinside' : (old.1 ∈ pieceVerts L J.n count c ∧ old.2 ∈ V) ∨
        (old.2 ∈ pieceVerts L J.n count c ∧ old.1 ∈ V) := of_decide_eq_true hinside
    have h1V : old.1 ∈ V := hinside'.elim (fun h => List.mem_append_right _ h.1) And.right
    have h2V : old.2 ∈ V := hinside'.elim And.right (fun h => List.mem_append_right _ h.1)
    have h1lt := List.idxOf_lt_length_of_mem h1V
    have h2lt := List.idxOf_lt_length_of_mem h2V
    have hg1 : V[V.idxOf old.1]'h1lt = old.1 := List.getElem_idxOf h1lt
    have hg2 : V[V.idxOf old.2]'h2lt = old.2 := List.getElem_idxOf h2lt
    rcases hjoin with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
    · have hvx : V[x]'hxV = old.1 := by
        rw [← hgetx, ← hx1, List.getD_eq_getElem _ _ h1lt, hg1]
      have hvy : V[y]'hyV = old.2 := by
        rw [← hgety, ← hy2, List.getD_eq_getElem _ _ h2lt, hg2]
      refine ⟨⟨fun h => hne (hV_nodup.getElem_inj_iff.mp h),
        old, holdJ, Or.inl ⟨hvx.symm, hvy.symm⟩⟩, ?_⟩
      rcases hinside' with ⟨h1p, _⟩ | ⟨h2p, _⟩
      · exact Or.inl ((hmem_priv x hxV).mp (hvx.symm ▸ h1p))
      · exact Or.inr ((hmem_priv y hyV).mp (hvy.symm ▸ h2p))
    · have hvx : V[x]'hxV = old.2 := by
        rw [← hgetx, ← hy1, List.getD_eq_getElem _ _ h2lt, hg2]
      have hvy : V[y]'hyV = old.1 := by
        rw [← hgety, ← hx2, List.getD_eq_getElem _ _ h1lt, hg1]
      refine ⟨⟨fun h => hne (hV_nodup.getElem_inj_iff.mp h),
        old, holdJ, Or.inr ⟨hvy.symm, hvx.symm⟩⟩, ?_⟩
      rcases hinside' with ⟨h1p, _⟩ | ⟨h2p, _⟩
      · exact Or.inr ((hmem_priv y hyV).mp (hvy.symm ▸ h1p))
      · exact Or.inl ((hmem_priv x hxV).mp (hvx.symm ▸ h2p))
  · rintro ⟨⟨hne, old, holdJ, hjoin⟩, hpriv⟩
    have hne_xy : x ≠ y := fun h => hne (by subst h; rfl)
    have hinside : (old.1 ∈ pieceVerts L J.n count c ∧ old.2 ∈ V) ∨
        (old.2 ∈ pieceVerts L J.n count c ∧ old.1 ∈ V) := by
      rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hpriv with hbx | hby
        · exact Or.inl ⟨h1.symm ▸ (hmem_priv x hxV).mpr hbx, h2.symm ▸ List.getElem_mem hyV⟩
        · exact Or.inr ⟨h2.symm ▸ (hmem_priv y hyV).mpr hby, h1.symm ▸ List.getElem_mem hxV⟩
      · rcases hpriv with hbx | hby
        · exact Or.inr ⟨h2.symm ▸ (hmem_priv x hxV).mpr hbx, h1.symm ▸ List.getElem_mem hyV⟩
        · exact Or.inl ⟨h1.symm ▸ (hmem_priv y hyV).mpr hby, h2.symm ▸ List.getElem_mem hxV⟩
    have hmem_filt : old ∈ J.edges.filter (fun e =>
        decide ((e.1 ∈ pieceVerts L J.n count c ∧ e.2 ∈ V) ∨
          (e.2 ∈ pieceVerts L J.n count c ∧ e.1 ∈ V))) :=
      List.mem_filter.mpr ⟨holdJ, decide_eq_true hinside⟩
    refine ⟨hne_xy, (V.idxOf old.1, V.idxOf old.2),
      List.mem_map.mpr ⟨old, hmem_filt, rfl⟩, ?_⟩
    rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm ▸ hidx_eq x hxV, h2.symm ▸ hidx_eq y hyV⟩
    · exact Or.inr ⟨h1.symm ▸ hidx_eq y hyV, h2.symm ▸ hidx_eq x hxV⟩

/-- Helper: mapping a nodup sublist of `Finset.range J.n` through `labels` preserves nodup
and lands below `G.n`. -/
private theorem childLabels_nodup_and_lt {J G : Graph} {labels V : List ℕ}
    (hlen : labels.length = J.n) (hndL : labels.Nodup) (hltL : ∀ v ∈ labels, v < G.n)
    (hndV : V.Nodup) (hltV : ∀ v ∈ V, v < J.n) :
    (V.map fun v => labels.getD v 0).Nodup ∧
      ∀ v ∈ V.map (fun v => labels.getD v 0), v < G.n := by
  constructor
  · refine List.Nodup.map_on ?_ hndV
    intro x hx y hy hEq
    have hx' : x < labels.length := hlen.symm ▸ hltV x hx
    have hy' : y < labels.length := hlen.symm ▸ hltV y hy
    rw [List.getD_eq_getElem _ _ hx', List.getD_eq_getElem _ _ hy'] at hEq
    exact hndL.getElem_inj_iff.mp hEq
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hu' : u < labels.length := hlen.symm ▸ hltV u hu
    rw [List.getD_eq_getElem _ _ hu']
    exact hltL _ (List.getElem_mem hu')

/-- Every component of `G` from `growRootSetup` (`P = ∅`) satisfies `GrowCallValid` with
empty boundary `b = 0`. -/
theorem growCallValid_of_root_comp {H G : Graph} {R count c : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ}
    (hH : H.IsValid) (hG : G.IsSimple) (hno : ¬ H.HasMinor G)
    (hcomp : Wram.IsCompOff G (∅ : Set ℕ) count L N) (hc : c < count) :
    let V := pieceVerts L G.n count c
    let childLabels := (N c ++ V).map fun v => (List.range G.n).getD v 0
    N c = [] ∧
    GrowCallValid H G R (bucketPieceGraph G L N count c) childLabels (N c).length V.length ∧
    growCallU childLabels (N c).length = V.toFinset ∧
    growCallX childLabels (N c).length = ∅ := by
  intro V childLabels
  have hN := hcomp.2.2.2.2.2.2.2 c hc
  have hNc_nil : N c = [] := by
    cases hNc : N c with
    | nil => rfl
    | cons v vs =>
      have hv : v ∈ N c := hNc ▸ List.mem_cons_self
      exact ((hN.2 v).mp hv).2.1.elim
  have hV_nd : V.Nodup := pieceVerts_nodup L G.n count hc
  have hV_lt : ∀ v ∈ V, v < G.n := fun v hv => ((mem_pieceVerts_iff L G.n count hc).mp hv).1
  have hchildLabels_eq : childLabels = V := by
    simp only [childLabels, hNc_nil, List.nil_append]
    refine (List.map_congr_left (g := id) fun v hv => ?_).trans (List.map_id V)
    have hlt := hV_lt v hv
    rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_range]; rfl
  have hcomp' : Wram.IsCompOff G (↑(∅ : Finset ℕ) : Set ℕ) count L N := by
    simpa only [Finset.coe_empty] using hcomp
  obtain ⟨v0, hv0, hVeq, _⟩ := grow_bucket_component hG.1 hcomp' hc
  have hu_pos : 0 < V.length := by
    have hcard := List.toFinset_card_of_nodup hV_nd
    rw [hVeq] at hcard
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨v0, Graph.self_mem_compOff hv0⟩
  obtain ⟨hconn, hnbr, _, _⟩ := growChild_partition hG.1 hcomp' hc
  have hnoCross : ∀ e ∈ G.edges, (e.1 ∈ V.toFinset → e.2 ∈ V.toFinset) ∧
      (e.2 ∈ V.toFinset → e.1 ∈ V.toFinset) := by
    intro e he
    have ⟨h1, h2⟩ := hG.1 e he
    have hne := hG.2.1 e he
    have hadj : G.adj.Adj e.1 e.2 := ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
    constructor
    · intro h1V
      rw [hVeq] at h1V ⊢
      obtain ⟨h1', hr⟩ := Graph.mem_compOff_iff.mp h1V
      have h2' : e.2 < G.n ∧ e.2 ∉ (∅ : Finset ℕ) := ⟨h2, Finset.notMem_empty _⟩
      exact Graph.mem_compOff_iff.mpr ⟨h2', hr.trans (SimpleGraph.Adj.reachable hadj)⟩
    · intro h2V
      rw [hVeq] at h2V ⊢
      obtain ⟨h2', hr⟩ := Graph.mem_compOff_iff.mp h2V
      have h1' : e.1 < G.n ∧ e.1 ∉ (∅ : Finset ℕ) := ⟨h1, Finset.notMem_empty _⟩
      exact Graph.mem_compOff_iff.mpr ⟨h1', hr.trans (SimpleGraph.Adj.reachable (G.adj.adj_symm hadj))⟩
  have hUeq : growCallU childLabels (N c).length = V.toFinset := by
    simp [growCallU, hNc_nil, hchildLabels_eq]
  have hXeq : growCallX childLabels (N c).length = ∅ := by
    simp [growCallX, hNc_nil]
  refine ⟨hNc_nil, ?_, hUeq, hXeq⟩
  refine
    { isSimple := grow_bucket_isSimple hG hcomp' hc
      noMinor := grow_bucket_excludes hH hG.1 hno hcomp' hc
      n_eq := by simp [bucketPieceGraph, V]
      u_pos := hu_pos
      b_le := by simp [hNc_nil]
      labels_len := by simp [childLabels, bucketPieceGraph, V]
      labels_nodup := hchildLabels_eq.symm ▸ hV_nd
      labels_lt := hchildLabels_eq.symm ▸ hV_lt
      priv_conn := hconn
      priv_nbr := hnbr
      adj_iff := ?_
      noCross := ?_ }
  · intro x hx y hy
    rw [bucketPieceGraph_adj_iff hG.1 hcomp' hc hx hy]
    simp only [hNc_nil, List.nil_append, List.length_nil, Nat.zero_le, or_self, and_true,
      hchildLabels_eq]
    rfl
  · intro e he
    rw [hUeq, hXeq, Finset.union_empty]
    exact hnoCross e he

/-- Partition properties of the root components from `growRootSetup` (`P = ∅`) for
`growForest_valid`. -/
theorem growRoot_components_partition {G : Graph} {count : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ}
    (hG : G.IsSimple) (hGn : 0 < G.n)
    (hcomp : Wram.IsCompOff G (∅ : Set ℕ) count L N) :
    let C := fun c => (pieceVerts L G.n count c).toFinset
    0 < count ∧
    (∀ c < count, C c ⊆ Finset.range G.n) ∧
    (∀ v < G.n, ∃ c < count, v ∈ C c) ∧
    (∀ c₁ < count, ∀ c₂ < count, c₁ ≠ c₂ → Disjoint (C c₁) (C c₂)) ∧
    (∀ c < count, ∀ e ∈ G.edges, (e.1 ∈ C c → e.2 ∈ C c) ∧ (e.2 ∈ C c → e.1 ∈ C c)) := by
  intro C
  have hcover : ∀ v < G.n, ∃ c < count, v ∈ C c := by
    intro v hv
    have hlt := hcomp.2.2.2.1 v hv (Set.notMem_empty v)
    refine ⟨L.getD v 0, hlt, ?_⟩
    rw [List.mem_toFinset, mem_pieceVerts_iff L G.n count hlt]
    exact ⟨hv, rfl⟩
  obtain ⟨c0, hc0, _⟩ := hcover 0 hGn
  refine ⟨by wr_omega, ?_, hcover, ?_, ?_⟩
  · intro c hc v hv
    exact Finset.mem_range.mpr ((mem_pieceVerts_iff L G.n count hc).mp (List.mem_toFinset.mp hv)).1
  · intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := ((mem_pieceVerts_iff L G.n count hc₁).mp (List.mem_toFinset.mp hv₁)).2
    have h2 := ((mem_pieceVerts_iff L G.n count hc₂).mp (List.mem_toFinset.mp hv₂)).2
    exact hne (h1.symm.trans h2)
  · intro c hc e he
    have hcomp' : Wram.IsCompOff G (↑(∅ : Finset ℕ) : Set ℕ) count L N := by
      simpa only [Finset.coe_empty] using hcomp
    obtain ⟨v0, hv0, hVeq, _⟩ := grow_bucket_component hG.1 hcomp' hc
    have ⟨h1, h2⟩ := hG.1 e he
    have hne := hG.2.1 e he
    have hadj : G.adj.Adj e.1 e.2 := ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
    dsimp only [C]
    rw [hVeq]
    constructor
    · intro h1V
      obtain ⟨h1', hr⟩ := Graph.mem_compOff_iff.mp h1V
      exact Graph.mem_compOff_iff.mpr ⟨⟨h2, Finset.notMem_empty _⟩,
        hr.trans (SimpleGraph.Adj.reachable hadj)⟩
    · intro h2V
      obtain ⟨h2', hr⟩ := Graph.mem_compOff_iff.mp h2V
      exact Graph.mem_compOff_iff.mpr ⟨⟨h1, Finset.notMem_empty _⟩,
        hr.trans (SimpleGraph.Adj.reachable (G.adj.adj_symm hadj))⟩

/-- Every child bucket emitted after `Split` satisfies `GrowCallValid`, and its Lemma 5.2
potential rank strictly drops. -/
theorem growCallValid_child {H G : Graph} {R β count c : ℕ}
    {J : Graph} {labels K L : List ℕ} {edges : List (ℕ × ℕ)} {E : Option AlmostEmbedding}
    {N : ℕ → List ℕ} {b u : ℕ}
    (hH : H.IsValid) (hR : 0 < R) (hval : GrowCallValid H G R J labels b u)
    (hsplit : SplitResult H J (List.range b) (growWeightWords (growChildBits b u) R u) R β K edges E)
    (hcomp : Wram.IsCompOff J (↑(K.toFinset ∪ (List.range b).toFinset) : Set ℕ) count L N)
    (hc : c < count) :
    let V := pieceVerts L J.n count c
    let childLabels := (N c ++ V).map fun v => labels.getD v 0
    let b_c := (N c).length
    let u_c := V.length
    GrowCallValid H G R (bucketPieceGraph J L N count c) childLabels b_c u_c ∧
    growCreditRank (u_c * (3 * R + b_c)) < growCreditRank (u * (3 * R + b)) := by
  intro V childLabels b_c u_c
  let P : Finset ℕ := K.toFinset ∪ (List.range b).toFinset
  have hmarks_len : (growChildBits b u).length = J.n := by
    simp [growChildBits, hval.n_eq]
  have hU_local_card : (Finset.Ico b J.n).card = u := by
    rw [Nat.card_Ico, hval.n_eq]; wr_omega
  have hX_local_eq : (List.range b).toFinset = Finset.range b := List.toFinset_range b
  have hX_local_card : (List.range b).toFinset.card = b := by
    rw [hX_local_eq, Finset.card_range]
  have hpriv_bits : ∀ v < J.n, (growChildBits b u).getD v 0 ≠ 0 ↔ v ∈ Finset.Ico b J.n := by
    intro v hv
    rw [growChildBits_private b u v (hval.n_eq ▸ hv), Finset.mem_Ico]
    exact ⟨fun h => ⟨h, hv⟩, And.left⟩
  have hcover_local : Finset.Ico b J.n ∪ (List.range b).toFinset = Finset.range J.n := by
    ext v; simp only [Finset.mem_union, Finset.mem_Ico, hX_local_eq, Finset.mem_range]
    have := hval.n_eq; wr_omega
  have hdisj_local : Disjoint (Finset.Ico b J.n) (List.range b).toFinset := by
    rw [hX_local_eq, Finset.disjoint_left]
    intro v hv1 hv2
    exact Nat.not_le_of_lt (Finset.mem_range.mp hv2) (Finset.mem_Ico.mp hv1).1
  have hsplit' : SplitResult H J (List.range b)
      (growWeightWords (growChildBits b u) R (Finset.Ico b J.n).card) R β K edges E := by
    rwa [hU_local_card]
  obtain ⟨hu_pos, hb_le, _⟩ := grow_bucket_of_split hval.isSimple.1 hcomp hc hmarks_len
    hpriv_bits hcover_local hdisj_local (hX_local_card.symm ▸ hval.b_le) hsplit'
  have hrank : growCreditRank (u_c * (3 * R + b_c)) < growCreditRank (u * (3 * R + b)) := by
    have hr := grow_bucket_creditRank_lt hR hval.isSimple.1 hcomp hc hmarks_len
      hpriv_bits hcover_local hdisj_local (hX_local_card.symm ▸ hval.b_le) hsplit'
    rwa [hU_local_card, hX_local_card] at hr
  have hN := hcomp.2.2.2.2.2.2.2 c hc
  have hV_lt : ∀ v ∈ V, v < J.n := fun v hv => ((mem_pieceVerts_iff L J.n count hc).mp hv).1
  have hV_notP : ∀ v ∈ V, v ∉ P := by
    intro v hv hvP
    have hlt := hV_lt v hv
    have hl := ((mem_pieceVerts_iff L J.n count hc).mp hv).2
    have hm := hcomp.2.2.1 v hlt hvP
    have hcnt := hcomp.2.1
    wr_omega
  have hV_ge_b : ∀ v ∈ V, b ≤ v := by
    intro v hv
    by_contra hlt
    exact hV_notP v hv (Finset.mem_union_right _ (hX_local_eq.symm ▸ Finset.mem_range.mpr (by wr_omega)))
  have hNV_lt : ∀ v ∈ N c ++ V, v < J.n := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ((hN.2 v).mp hv).1
    · exact hV_lt v hv
  have hNV_nd : (N c ++ V).Nodup := by
    refine List.nodup_append.mpr ⟨hN.1, pieceVerts_nodup L J.n count hc, ?_⟩
    intro x hx y hy hEq
    subst hEq
    exact hV_notP x hy ((hN.2 x).mp hx).2.1
  obtain ⟨hcl_nd, hcl_lt⟩ := childLabels_nodup_and_lt hval.labels_len hval.labels_nodup
    hval.labels_lt hNV_nd hNV_lt
  obtain ⟨hconn, hnbr, _, _⟩ := growChild_partition hval.isSimple.1 hcomp hc
  have hget_child : ∀ i < (N c ++ V).length,
      childLabels.getD i 0 = labels.getD ((N c ++ V).getD i 0) 0 := by
    intro i hi
    have hi' : i < childLabels.length := by simpa [childLabels] using hi
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
    simp only [childLabels, List.getElem_map]
  -- Private vertices of child are mapped to global vertices in `growCallU labels b`.
  have hUc_mem : ∀ v ∈ growCallU childLabels b_c,
      ∃ w ∈ V, labels.getD w 0 = v := by
    intro v hv
    rw [growCallU, List.mem_toFinset] at hv
    have hdrop : childLabels.drop b_c = V.map fun w => labels.getD w 0 := by
      simp [childLabels, b_c, List.map_append]
    rw [hdrop] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact ⟨w, hw, rfl⟩
  have hUc_of_mem : ∀ w ∈ V, labels.getD w 0 ∈ growCallU childLabels b_c := by
    intro w hw
    rw [growCallU, List.mem_toFinset]
    have hdrop : childLabels.drop b_c = V.map fun w => labels.getD w 0 := by
      simp [childLabels, b_c, List.map_append]
    rw [hdrop]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩
  have hXc_of_mem : ∀ w ∈ N c, labels.getD w 0 ∈ growCallX childLabels b_c := by
    intro w hw
    rw [growCallX, List.mem_toFinset]
    have htake : childLabels.take b_c = (N c).map fun w => labels.getD w 0 := by
      simp [childLabels, b_c, List.map_append]
    rw [htake]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩
  refine ⟨?_, hrank⟩
  refine
    { isSimple := grow_bucket_isSimple hval.isSimple hcomp hc
      noMinor := grow_bucket_excludes hH hval.isSimple.1 hval.noMinor hcomp hc
      n_eq := by simp [bucketPieceGraph, b_c, u_c, V]
      u_pos := hu_pos
      b_le := hb_le
      labels_len := by simp [childLabels, bucketPieceGraph, V]
      labels_nodup := hcl_nd
      labels_lt := hcl_lt
      priv_conn := hconn
      priv_nbr := hnbr
      adj_iff := ?_
      noCross := ?_ }
  · intro x hx y hy
    have hx' : x < (N c ++ V).length := hx
    have hy' : y < (N c ++ V).length := hy
    rw [bucketPieceGraph_adj_iff hval.isSimple.1 hcomp hc hx hy,
      hget_child x hx', hget_child y hy']
    have hgx_lt : (N c ++ V).getD x 0 < J.n :=
      hNV_lt _ (by rw [List.getD_eq_getElem _ _ hx']; exact List.getElem_mem hx')
    have hgy_lt : (N c ++ V).getD y 0 < J.n :=
      hNV_lt _ (by rw [List.getD_eq_getElem _ _ hy']; exact List.getElem_mem hy')
    rw [hval.adj_iff _ hgx_lt _ hgy_lt]
    constructor
    · rintro ⟨⟨hGadj, _⟩, hpriv⟩
      exact ⟨hGadj, hpriv⟩
    · rintro ⟨hGadj, hpriv⟩
      refine ⟨⟨hGadj, ?_⟩, hpriv⟩
      rcases hpriv with hbx | hby
      · left
        have hxV : (N c ++ V).getD x 0 ∈ V := by
          rw [List.getD_eq_getElem _ _ hx', List.getElem_append_right hbx]
          exact List.getElem_mem (by rw [List.length_append] at hx'; wr_omega)
        exact hV_ge_b _ hxV
      · right
        have hyV : (N c ++ V).getD y 0 ∈ V := by
          rw [List.getD_eq_getElem _ _ hy', List.getElem_append_right hby]
          exact List.getElem_mem (by rw [List.length_append] at hy'; wr_omega)
        exact hV_ge_b _ hyV
  · -- `noCross` for child `c`:
    obtain ⟨v0, hv0, hVeq, hNeq⟩ := grow_bucket_component hval.isSimple.1 hcomp hc
    have hstep : ∀ a d : ℕ, G.adj.Adj a d → a ∈ growCallU childLabels b_c →
        d ∈ growCallU childLabels b_c ∪ growCallX childLabels b_c := by
      intro a d hadjG haUc
      obtain ⟨w, hwV, rfl⟩ := hUc_mem a haUc
      have hw_lt : w < J.n := hV_lt w hwV
      have hw_geb : b ≤ w := hV_ge_b w hwV
      have haU : labels.getD w 0 ∈ growCallU labels b :=
        hval.mem_U_iff.mpr ⟨w, hw_lt, hw_geb, rfl⟩
      have ⟨_, e, heG, hjoin⟩ := hadjG
      have hdUX : d ∈ growCallU labels b ∪ growCallX labels b := by
        rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 ▸ (hval.noCross e heG).1 (h1.symm ▸ haU)
        · exact h1 ▸ (hval.noCross e heG).2 (h2.symm ▸ haU)
      obtain ⟨z, hz_lt, rfl⟩ := hval.mem_UX_iff.mp hdUX
      have hadjJ : J.adj.Adj w z := (hval.adj_iff w hw_lt z hz_lt).mpr ⟨hadjG, Or.inl hw_geb⟩
      by_cases hzP : z ∈ P
      · have hzN : z ∈ (N c).toFinset := by
          rw [hNeq, ← Graph.compOffNbr_eq_openNbr_compOff hval.isSimple.1 hv0, Graph.mem_compOffNbr_iff]
          exact ⟨hzP, w, hVeq ▸ List.mem_toFinset.mpr hwV, hadjJ⟩
        exact Finset.mem_union_right _ (hXc_of_mem z (List.mem_toFinset.mp hzN))
      · have hzV : z ∈ V.toFinset := by
          rw [hVeq]
          obtain ⟨hw', hr⟩ := Graph.mem_compOff_iff.mp (hVeq ▸ List.mem_toFinset.mpr hwV)
          exact Graph.mem_compOff_iff.mpr ⟨⟨hz_lt, hzP⟩, hr.trans (SimpleGraph.Adj.reachable hadjJ)⟩
        exact Finset.mem_union_left _ (hUc_of_mem z (List.mem_toFinset.mp hzV))
    intro e heG
    constructor
    · intro h1
      by_cases heq : e.1 = e.2
      · exact Finset.mem_union_left _ (heq ▸ h1)
      · exact hstep e.1 e.2 ⟨heq, e, heG, Or.inl ⟨rfl, rfl⟩⟩ h1
    · intro h2
      by_cases heq : e.1 = e.2
      · exact Finset.mem_union_left _ (heq.symm ▸ h2)
      · exact hstep e.2 e.1 ⟨Ne.symm heq, e, heG, Or.inr ⟨rfl, rfl⟩⟩ h2

/-! ## Combining `Split` + child `GrowSubtree`s into the parent `GrowSubtree` -/

/-- Assemble the emitted root record and its `count` child `GrowSubtree`s into the parent's
`GrowSubtree` (Lemma 5.2). -/
theorem growSubtree_of_split_children {H G : Graph} {R β L_draw base parent count : ℕ}
    {J : Graph} {labels K L : List ℕ} {edges : List (ℕ × ℕ)} {E : Option AlmostEmbedding}
    {N : ℕ → List ℕ} {b u : ℕ} {root : GrowSavedNode} {subs : ℕ → List GrowSavedNode}
    (hH : H.IsValid) (hG : G.IsValid) (hR : 0 < R)
    (hval : GrowCallValid H G R J labels b u)
    (hsplit : SplitResult H J (List.range b) (growWeightWords (growChildBits b u) R u) R β K edges E)
    (hdrawLen : ∀ A ∈ E, A.encode.length ≤
      L_draw * ((K.toFinset ∪ (List.range b).toFinset).card + edges.length + 1))
    (hcomp : Wram.IsCompOff J (↑(K.toFinset ∪ (List.range b).toFinset) : Set ℕ) count L N)
    (hroot_parent : root.parent = parent)
    (hroot_bag : root.bag =
      (growCentreVertices (growCentreMask J.n K (List.range b))).map fun v => labels.getD v 0)
    (hroot_draw : root.drawing = E.map fun A => A.relabel fun v => labels.getD v 0)
    (hsubs : ∀ c < count,
      let V := pieceVerts L J.n count c
      let cl := (N c ++ V).map fun v => labels.getD v 0
      GrowSubtree H G R β L_draw (base + 1 + childOffset subs c) base
        (growCallU cl (N c).length) (growCallX cl (N c).length) (subs c)) :
    GrowSubtree H G R β L_draw base parent (growCallU labels b) (growCallX labels b)
      (root :: concatChildren subs count) := by
  classical
  let X_loc : Finset ℕ := (List.range b).toFinset
  let P_loc : Finset ℕ := K.toFinset ∪ X_loc
  let U_loc : Finset ℕ := Finset.Ico b J.n
  let labFn : ℕ → ℕ := fun v => labels.getD v 0
  let U : Finset ℕ := growCallU labels b
  let X : Finset ℕ := growCallX labels b
  let P : Finset ℕ := P_loc.image labFn
  let C : ℕ → Finset ℕ := fun c =>
    growCallU ((N c ++ pieceVerts L J.n count c).map labFn) (N c).length
  let Y : ℕ → Finset ℕ := fun c =>
    growCallX ((N c ++ pieceVerts L J.n count c).map labFn) (N c).length
  have hX_loc_eq : X_loc = Finset.range b := List.toFinset_range b
  have hP_loc_sub : P_loc ⊆ Finset.range J.n := by
    refine Finset.union_subset hsplit.2.1 ?_
    intro v hv
    rw [hX_loc_eq, Finset.mem_range] at hv
    exact Finset.mem_range.mpr (by rw [hval.n_eq]; wr_omega)
  have hK_lt : ∀ v ∈ K, v < J.n := fun v hv =>
    Finset.mem_range.mp (hsplit.2.1 (List.mem_toFinset.mpr hv))
  have hX_lt : ∀ v ∈ List.range b, v < J.n := fun v hv => by
    have := List.mem_range.mp hv; rw [hval.n_eq]; wr_omega
  -- Extend `labels` to a bijection `f : ℕ ≃ ℕ` agreeing with `labFn` on `< J.n`.
  obtain ⟨f, hf⟩ := growLabelList_extends labels hval.labels_nodup
  have hf_eq : ∀ v < J.n, f v = labFn v := fun v hv => by
    have hv' : v < labels.length := hval.labels_len.symm ▸ hv
    dsimp only [labFn]
    rw [hf v hv', List.getD_eq_getElem _ _ hv']
  have hf_image : ∀ S : Finset ℕ, S ⊆ Finset.range J.n → S.image labFn = S.image f := by
    intro S hS
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hf_eq x (Finset.mem_range.mp (hS hx))⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hf_eq x (Finset.mem_range.mp (hS hx))).symm⟩
  -- `root.bag` is `Nodup` and has `toFinset = P`.
  have hmask_set : markSet (growCentreMask J.n K (List.range b)) = (P_loc : Set ℕ) :=
    markSet_growCentreMask hK_lt hX_lt
  have hcv_nd : (growCentreVertices (growCentreMask J.n K (List.range b))).Nodup :=
    subOrigV_nodup _ _
  have hcv_fin : (growCentreVertices (growCentreMask J.n K (List.range b))).toFinset = P_loc := by
    have h := growCentreVertices_toFinset (growCentreMask J.n K (List.range b))
    rw [hmask_set] at h
    exact Finset.coe_inj.mp h
  have hcv_lt : ∀ v ∈ growCentreVertices (growCentreMask J.n K (List.range b)), v < J.n := by
    intro v hv
    have hvP : v ∈ P_loc := hcv_fin ▸ List.mem_toFinset.mpr hv
    exact Finset.mem_range.mp (hP_loc_sub hvP)
  have hroot_bag_nd : root.bag.Nodup := by
    rw [hroot_bag]
    exact (childLabels_nodup_and_lt hval.labels_len hval.labels_nodup hval.labels_lt hcv_nd hcv_lt).1
  have hroot_bag_eq : root.bag.toFinset = P := by
    rw [hroot_bag, list_toFinset_map, hcv_fin]
  -- `X = X_loc.image labFn` and `U = U_loc.image labFn`.
  have hX_img : X = X_loc.image labFn := by
    ext v
    rw [hval.mem_X_iff, Finset.mem_image]
    simp only [hX_loc_eq, Finset.mem_range, labFn]
  have hU_img : U = U_loc.image labFn := by
    ext v
    rw [hval.mem_U_iff, Finset.mem_image]
    simp only [U_loc, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, hbi, rfl⟩; exact ⟨i, ⟨hbi, hi⟩, rfl⟩
    · rintro ⟨i, ⟨hbi, hi⟩, rfl⟩; exact ⟨i, hi, hbi, rfl⟩
  have hXP : X ⊆ P := by
    rw [hX_img]; exact Finset.image_subset_image Finset.subset_union_right
  have hPUX : P ⊆ U ∪ X := by
    intro v hv
    obtain ⟨w, hwP, rfl⟩ := Finset.mem_image.mp hv
    exact hval.mem_UX_iff.mpr ⟨w, Finset.mem_range.mp (hP_loc_sub hwP), rfl⟩
  -- `(P ∩ U).Nonempty` from `lemma_5_2_centre_meets_private`.
  have hretained : (P ∩ U).Nonempty := by
    let weights := growWeightWords (growChildBits b u) R u
    have hwlen : weights.length = J.n := by simp [weights, growWeightWords, growChildBits, hval.n_eq]
    have hU_card : U_loc.card = u := by rw [Nat.card_Ico, hval.n_eq]; wr_omega
    have hcover_loc : U_loc ∪ X_loc = Finset.range J.n := by
      ext v; simp only [Finset.mem_union, U_loc, Finset.mem_Ico, hX_loc_eq, Finset.mem_range]
      have := hval.n_eq; wr_omega
    have hdisj_loc : Disjoint U_loc X_loc := by
      rw [hX_loc_eq, Finset.disjoint_left]
      intro v hv1 hv2; exact Nat.not_le_of_lt (Finset.mem_range.mp hv2) (Finset.mem_Ico.mp hv1).1
    have hbound : ∀ a (ha : a < J.n ∧ a ∉ K.toFinset),
        (J.openNbr (J.compOff K.toFinset a ha)).card ≤ R ∧
          2 * (∑ x ∈ J.compOff K.toFinset a ha, weights.getD x 0) ≤
            ∑ x ∈ Finset.range J.n, weights.getD x 0 := by
      intro a ha
      have hs := hsplit.2.2.1 a ha
      have hsum : (∑ x ∈ Finset.range J.n, weights.getD x 0) = weights.sum := by
        rw [← hwlen, ← Fin.sum_univ_eq_sum_range]
        have heq : (fun x : Fin weights.length => weights.getD x 0) = fun x => weights[x.val] := by
          funext x; exact List.getD_eq_getElem _ _ x.isLt
        rw [heq, ← List.sum_ofFn, List.ofFn_getElem]
      rwa [hsum]
    have hKU_ne : (K.toFinset ∩ U_loc).Nonempty := by
      refine lemma_5_2_centre_meets_private (J := J) (U := U_loc) (K := K.toFinset) (X := X_loc)
        hR hval.priv_conn hcover_loc hdisj_loc (hX_loc_eq.symm ▸ hval.priv_nbr) ?_ ?_
        (by rw [hX_loc_eq, Finset.card_range]; exact hval.b_le) hbound
      · intro w hw
        have hlt : w < J.n := (Finset.mem_Ico.mp hw).2
        have hgeb : b ≤ w := (Finset.mem_Ico.mp hw).1
        have hlt' : w < weights.length := hwlen.symm ▸ hlt
        have hbit : (growChildBits b u).getD w 0 ≠ 0 :=
          (growChildBits_private b u w (hval.n_eq ▸ hlt)).mpr hgeb
        have hmlt : w < (growChildBits b u).length := by simp [growChildBits]; rw [← hval.n_eq]; exact hlt
        rw [List.getD_eq_getElem _ _ hlt']
        simp only [weights, growWeightWords, List.getElem_map]
        rw [List.getD_eq_getElem _ _ hmlt] at hbit
        exact ite_eq_right hbit
      · intro w hw
        have hltb : w < b := Finset.mem_range.mp (hX_loc_eq ▸ hw)
        have hlt : w < J.n := by rw [hval.n_eq]; wr_omega
        have hlt' : w < weights.length := hwlen.symm ▸ hlt
        have hbit : (growChildBits b u).getD w 0 = 0 := by
          by_contra hne
          have := (growChildBits_private b u w (hval.n_eq ▸ hlt)).mp hne
          wr_omega
        have hmlt : w < (growChildBits b u).length := by simp [growChildBits]; rw [← hval.n_eq]; exact hlt
        rw [List.getD_eq_getElem _ _ hlt', hU_card]
        simp only [weights, growWeightWords, List.getElem_map]
        rw [List.getD_eq_getElem _ _ hmlt] at hbit
        exact ite_eq_left hbit
    obtain ⟨w, hw⟩ := hKU_ne
    obtain ⟨hwK, hwU⟩ := Finset.mem_inter.mp hw
    exact ⟨labFn w, Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_union_left _ hwK),
       hU_img.symm ▸ Finset.mem_image_of_mem _ hwU⟩⟩
  -- Properties of `C c` and `Y c`.
  have hC_img : ∀ c < count, C c = (pieceVerts L J.n count c).toFinset.image labFn := by
    intro c _
    simp only [C, growCallU, List.map_append, List.drop_left' (List.length_map _), list_toFinset_map]
  have hY_img : ∀ c < count, Y c = (N c).toFinset.image labFn := by
    intro c _
    simp only [Y, growCallX, List.map_append, List.take_left' (List.length_map _), list_toFinset_map]
  have hC_sub : ∀ c < count, C c ⊆ U \ P := by
    intro c hc v hv
    rw [hC_img c hc] at hv
    obtain ⟨w, hwV, rfl⟩ := Finset.mem_image.mp hv
    have hw_lt := ((mem_pieceVerts_iff L J.n count hc).mp (List.mem_toFinset.mp hwV)).1
    have hw_L := ((mem_pieceVerts_iff L J.n count hc).mp (List.mem_toFinset.mp hwV)).2
    have hw_notP : w ∉ P_loc := fun hP => by
      have hm := hcomp.2.2.1 w hw_lt hP; have hcnt := hcomp.2.1; wr_omega
    have hw_geb : b ≤ w := by
      by_contra hlt; exact hw_notP (Finset.mem_union_right _ (hX_loc_eq.symm ▸ Finset.mem_range.mpr (by wr_omega)))
    refine Finset.mem_sdiff.mpr ⟨hval.mem_U_iff.mpr ⟨w, hw_lt, hw_geb, rfl⟩, fun hmemP => ?_⟩
    obtain ⟨w', hw'P, hEq⟩ := Finset.mem_image.mp hmemP
    have hw'_lt := Finset.mem_range.mp (hP_loc_sub hw'P)
    have : w' = w := (hval.labels_getD_inj hw'_lt hw_lt).mp hEq
    exact hw_notP (this ▸ hw'P)
  have hC_cover : ∀ v ∈ U, v ∉ P → ∃ c < count, v ∈ C c := by
    intro v hvU hvP
    obtain ⟨w, hw_lt, _, rfl⟩ := hval.mem_U_iff.mp hvU
    have hw_notP : w ∉ P_loc := fun hP => hvP (Finset.mem_image_of_mem _ hP)
    have hlt := hcomp.2.2.2.1 w hw_lt hw_notP
    refine ⟨L.getD w 0, hlt, ?_⟩
    rw [hC_img _ hlt]
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr
      ((mem_pieceVerts_iff L J.n count hlt).mpr ⟨hw_lt, rfl⟩))
  have hC_disj : ∀ c₁ < count, ∀ c₂ < count, c₁ ≠ c₂ → Disjoint (C c₁) (C c₂) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [hC_img c₁ hc₁, hC_img c₂ hc₂, Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨w₂, hw₂, hEq⟩ := Finset.mem_image.mp hv₂
    have h1 := (mem_pieceVerts_iff L J.n count hc₁).mp (List.mem_toFinset.mp hw₁)
    have h2 := (mem_pieceVerts_iff L J.n count hc₂).mp (List.mem_toFinset.mp hw₂)
    have : w₂ = w₁ := (hval.labels_getD_inj h2.1 h1.1).mp hEq
    subst this
    exact hne (h1.2.symm.trans h2.2)
  have hY_sub : ∀ c < count, Y c ⊆ P := by
    intro c hc v hv
    rw [hY_img c hc] at hv
    obtain ⟨w, hwN, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image_of_mem _ ((hcomp.2.2.2.2.2.2.2 c hc).2 w |>.mp (List.mem_toFinset.mp hwN)).2.1
  have hY_card : ∀ c < count, (Y c).card ≤ 6 * R := by
    intro c hc
    have hchild := (growCallValid_child hH hR hval hsplit hcomp hc).1
    have hcard := hchild.card_X
    exact hcard.le.trans hchild.b_le
  have hnoCross : ∀ c < count, ∀ e ∈ G.edges,
      (e.1 ∈ C c → e.2 ∈ C c ∪ Y c) ∧ (e.2 ∈ C c → e.1 ∈ C c ∪ Y c) := by
    intro c hc
    exact (growCallValid_child hH hR hval hsplit hcomp hc).1.noCross
  -- Exact torso identity: define `F_root` as the image of `addClique (J.torso P_loc) X_loc` under `f`.
  let F_loc : SimpleGraph ℕ := addClique (J.torso P_loc) X_loc
  let F_root : SimpleGraph ℕ :=
    { Adj := fun u v => F_loc.Adj (f.symm u) (f.symm v)
      symm := ⟨fun _ _ h => F_loc.adj_symm h⟩
      loopless := ⟨fun _ h => F_loc.loopless.irrefl _ h⟩ }
  have hF_adj_f : ∀ x y, F_root.Adj (f x) (f y) ↔ F_loc.Adj x y := fun x y => by
    change F_loc.Adj (f.symm (f x)) (f.symm (f y)) ↔ F_loc.Adj x y
    simp
  -- Show `F_root.Adj` matches the torso characterization of `growSubtree_step`.
  have hF_root : ∀ u v, F_root.Adj u v ↔
      u ≠ v ∧ u ∈ P ∧ v ∈ P ∧
      (G.adj.Adj u v ∨ (u ∈ X ∧ v ∈ X) ∨ ∃ c < count, u ∈ Y c ∧ v ∈ Y c) := by
    intro u v
    have hP_eq : P = P_loc.image f := hf_image P_loc hP_loc_sub
    have hX_eq : X = X_loc.image f := by
      rw [hX_img]; exact hf_image X_loc (Finset.subset_union_right.trans hP_loc_sub)
    constructor
    · intro hadj
      obtain ⟨hne', ht | ⟨huX', hvX'⟩⟩ := hadj
      · obtain ⟨_, huP', hvP', hJadj_or_comp⟩ := Graph.torso_adj_iff.mp ht
        have hu_lt := Finset.mem_range.mp (hP_loc_sub huP')
        have hv_lt := Finset.mem_range.mp (hP_loc_sub hvP')
        have hu_eq : labFn (f.symm u) = u := by rw [← hf_eq _ hu_lt, f.apply_symm_apply]
        have hv_eq : labFn (f.symm v) = v := by rw [← hf_eq _ hv_lt, f.apply_symm_apply]
        have hne : u ≠ v := fun h => hne' (congrArg f.symm h)
        have huP : u ∈ P := hP_eq.symm ▸ Finset.mem_image.mpr ⟨f.symm u, huP', f.apply_symm_apply u⟩
        have hvP : v ∈ P := hP_eq.symm ▸ Finset.mem_image.mpr ⟨f.symm v, hvP', f.apply_symm_apply v⟩
        refine ⟨hne, huP, hvP, ?_⟩
        rcases hJadj_or_comp with hJadj | ⟨w, hw, huN, hvN⟩
        · left
          have hGadj : G.adj.Adj (labFn (f.symm u)) (labFn (f.symm v)) :=
            ((hval.adj_iff _ hu_lt _ hv_lt).mp hJadj).1
          rwa [hu_eq, hv_eq] at hGadj
        · right; right
          have hwc : L.getD w 0 < count := hcomp.2.2.2.1 w hw.1 hw.2
          obtain ⟨s, hs, hVeq, hNeq⟩ := grow_bucket_component hval.isSimple.1 hcomp hwc
          have hw_mem : w ∈ J.compOff P_loc s hs := by
            rw [← hVeq, List.mem_toFinset, mem_pieceVerts_iff L J.n count hwc]
            exact ⟨hw.1, rfl⟩
          have hnbr_eq : J.compOffNbr P_loc w hw = (N (L.getD w 0)).toFinset := by
            rw [Graph.compOffNbr_eq_of_mem hw hw_mem,
              Graph.compOffNbr_eq_openNbr_compOff hval.isSimple.1 hs, hNeq]
          rw [hnbr_eq] at huN hvN
          refine ⟨L.getD w 0, hwc, ?_, ?_⟩
          · rw [hY_img _ hwc]; exact Finset.mem_image.mpr ⟨f.symm u, huN, hu_eq⟩
          · rw [hY_img _ hwc]; exact Finset.mem_image.mpr ⟨f.symm v, hvN, hv_eq⟩
      · have hne : u ≠ v := fun h => hne' (congrArg f.symm h)
        have huX : u ∈ X := hX_eq.symm ▸ Finset.mem_image.mpr ⟨f.symm u, huX', f.apply_symm_apply u⟩
        have hvX : v ∈ X := hX_eq.symm ▸ Finset.mem_image.mpr ⟨f.symm v, hvX', f.apply_symm_apply v⟩
        exact ⟨hne, hXP huX, hXP hvX, Or.inr (Or.inl ⟨huX, hvX⟩)⟩
    · rintro ⟨hne, huP, hvP, hGadj | ⟨huX, hvX⟩ | ⟨c, hc, huY, hvY⟩⟩
      · have hne' : f.symm u ≠ f.symm v := fun h => hne (f.symm.injective h)
        obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp (hP_eq ▸ huP)
        obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp (hP_eq ▸ hvP)
        rw [hF_adj_f]
        have hx_lt := Finset.mem_range.mp (hP_loc_sub hxP)
        have hy_lt := Finset.mem_range.mp (hP_loc_sub hyP)
        rw [hf_eq x hx_lt, hf_eq y hy_lt] at hGadj
        by_cases hbx : b ≤ x ∨ b ≤ y
        · refine ⟨fun h => hne (congrArg f h), Or.inl ?_⟩
          exact Graph.torso_adj_iff.mpr ⟨fun h => hne (congrArg f h), hxP, hyP,
            Or.inl ((hval.adj_iff x hx_lt y hy_lt).mpr ⟨hGadj, hbx⟩)⟩
        · refine ⟨fun h => hne (congrArg f h), Or.inr ?_⟩
          exact ⟨hX_loc_eq.symm ▸ Finset.mem_range.mpr (by wr_omega),
            hX_loc_eq.symm ▸ Finset.mem_range.mpr (by wr_omega)⟩
      · obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp (hX_eq ▸ huX)
        obtain ⟨y, hyX, rfl⟩ := Finset.mem_image.mp (hX_eq ▸ hvX)
        rw [hF_adj_f]
        exact ⟨fun h => hne (congrArg f h), Or.inr ⟨hxX, hyX⟩⟩
      · obtain ⟨x, hxN, rfl⟩ := Finset.mem_image.mp (hY_img c hc ▸ huY)
        obtain ⟨y, hyN, rfl⟩ := Finset.mem_image.mp (hY_img c hc ▸ hvY)
        have hxP : x ∈ P_loc := ((hcomp.2.2.2.2.2.2.2 c hc).2 x |>.mp (List.mem_toFinset.mp hxN)).2.1
        have hyP : y ∈ P_loc := ((hcomp.2.2.2.2.2.2.2 c hc).2 y |>.mp (List.mem_toFinset.mp hyN)).2.1
        have hx_lt := Finset.mem_range.mp (hP_loc_sub hxP)
        have hy_lt := Finset.mem_range.mp (hP_loc_sub hyP)
        rw [← hf_eq x hx_lt, ← hf_eq y hy_lt] at hne ⊢
        rw [hF_adj_f]
        obtain ⟨s, hs, _, hNeq⟩ := grow_bucket_component hval.isSimple.1 hcomp hc
        have hnbr_eq : J.compOffNbr P_loc s hs = (N c).toFinset := by
          rw [Graph.compOffNbr_eq_openNbr_compOff hval.isSimple.1 hs, hNeq]
        refine ⟨fun h => hne (congrArg f h), Or.inl ?_⟩
        exact Graph.torso_adj_iff.mpr ⟨fun h => hne (congrArg f h), hxP, hyP,
          Or.inr ⟨s, hs, hnbr_eq.symm ▸ hxN, hnbr_eq.symm ▸ hyN⟩⟩
  -- Torso drawing / boundedness of `root`.
  have hroot_draw_ok : match root.drawing with
      | none => P.card ≤ β
      | some A =>
          A.IsAlmostEmbedding F_root P ∧ A.BoundedBy β ∧
          ¬ H.EmbedsIn A.map.eulerChar A.map.IsOrientable ∧
          A.encode.length ≤ L_draw * (P.card + torsoEdgeCard F_root P + 1) := by
    have hP_card : P.card = P_loc.card := by
      dsimp only [P]
      rw [hf_image P_loc hP_loc_sub, Finset.card_image_of_injective _ f.injective]
    rw [hroot_draw]
    cases hE : E with
    | none =>
      have hcard_le : P_loc.card ≤ β := by
        have hs := hsplit.2.2.2.2.2.2
        rw [hE] at hs; exact hs
      simpa only [Option.map_none, hP_card] using hcard_le
    | some A =>
      simp only [Option.map_some]
      have hs := hsplit.2.2.2.2.2.2
      rw [hE] at hs
      obtain ⟨hA_emb, hA_bd, hA_no⟩ := hs
      have hA_len := hdrawLen A (by rw [hE]; simp)
      -- `A.relabel labFn = A.relabel f` because every label in `A` is `< J.n`.
      have hfit := hsplit.drawingLabelsFit (labels := labels)
        (by intro v hv; exact Finset.mem_range.mpr (hX_lt v (List.mem_toFinset.mp hv)))
        hval.labels_len.ge A (by rw [hE]; simp)
      have hrel_eq : A.relabel labFn = A.relabel f := by
        obtain ⟨hAp, hMp, hVp⟩ := hfit
        have hAp' : ∀ v ∈ A.apex, v < J.n := fun v hv => hval.labels_len ▸ hAp v hv
        have hMp' : ∀ x v, A.map.lab x = some v → v < J.n := fun x v h => hval.labels_len ▸ hMp x v h
        cases A with | mk apex map vortices =>
        simp only [AlmostEmbedding.relabel] at hAp' hMp' hVp ⊢
        congr 1
        · exact List.map_congr_left fun v hv => (hf_eq v (hAp' v hv)).symm
        · cases map with | mk toNodeMap real =>
          cases toNodeMap with | mk toMap lab =>
          simp only [BaseMap.relabel] at hMp' ⊢
          congr 1; congr 1; funext x
          cases hlab : lab x with
          | none => rfl
          | some v => simp [hf_eq v (hMp' x v hlab)]
        · refine List.map_congr_left fun W hW => ?_
          obtain ⟨hWs, hWv, hWe, hWb⟩ := hVp W hW
          cases W with | mk sites verts wed bags face =>
          simp only [Vortex.relabel] at hWs hWv hWe hWb ⊢
          congr 1
          · exact List.map_congr_left fun v hv => (hf_eq v (hval.labels_len ▸ hWs v hv)).symm
          · exact List.map_congr_left fun v hv => (hf_eq v (hval.labels_len ▸ hWv v hv)).symm
          · exact List.map_congr_left fun e he => Prod.ext
              (hf_eq e.1 (hval.labels_len ▸ (hWe e he).1)).symm
              (hf_eq e.2 (hval.labels_len ▸ (hWe e he).2)).symm
          · refine List.map_congr_left fun bag hbag => ?_
            exact List.map_congr_left fun v hv => (hf_eq v (hval.labels_len ▸ hWb bag hbag v hv)).symm
      rw [hrel_eq]
      have hP_eq : P = P_loc.image f := hf_image P_loc hP_loc_sub
      have hcard_edges : edges.length = torsoEdgeCard F_loc P_loc := by
        refine edges_length_eq_torsoEdgeCard hsplit.2.2.2.1 hsplit.2.2.2.2.1 ?_
          hsplit.2.2.2.2.2.1
        intro u v huv
        obtain ⟨_, ht | ⟨huX, hvX⟩⟩ := huv
        · obtain ⟨_, huP, hvP, _⟩ := Graph.torso_adj_iff.mp ht
          exact ⟨huP, hvP⟩
        · exact ⟨Finset.mem_union_right _ huX, Finset.mem_union_right _ hvX⟩
      have hcard_F : torsoEdgeCard F_root P = torsoEdgeCard F_loc P_loc := by
        rw [hP_eq]
        exact torsoEdgeCard_relabel f hF_adj_f
      refine ⟨hP_eq.symm ▸ hA_emb.relabel f hF_adj_f, hA_bd.relabel f.injective, ?_, ?_⟩
      · exact hA_no
      · rw [AlmostEmbedding.relabel_encode_length, hP_card, hcard_F, ← hcard_edges]
        exact hA_len
  exact growSubtree_step hG hR hval.U_subset hval.X_subset hval.disjoint_UX
    hroot_parent hroot_bag_nd hroot_bag_eq hXP hPUX hretained hC_sub hC_cover hC_disj
    hY_sub hY_card hnoCross hsubs hF_root hroot_draw_ok

/-! ## Local linear space and time coefficients for Lemma 5.2 -/

/-- Local space coefficient per unit of `(u + J.m)` at one node of `Grow`. -/
def growSpaceCoeff (R splitSpaceCoeff : ℕ) : ℕ :=
  17 * (6 * R + 1) + 20 + 2 * splitSpaceCoeff

/-- Local time coefficient per unit of `(u + J.m)` at one node of `Grow`. -/
def growTimeCoeff (R splitTimeCoeff : ℕ) : ℕ :=
  428 * splitTimeCoeff + (178 * (6 * R + 1) + 2400) * (6 * R + 1) + 3010

/-- Total local heap words consumed by one node of `Grow` (split setup + emit + child frame). -/
theorem grow_local_space_le {H G : Graph} {R splitSpaceCoeff splitBudget len : ℕ}
    {J : Graph} {labels : List ℕ} {b u : ℕ}
    (hval : GrowCallValid H G R J labels b u)
    (hsplit : splitBudget ≤ splitSpaceCoeff * (u + J.m))
    (hlen : len ≤ splitBudget) :
    2 + J.n + splitBudget + growNodeSetupSpace J + growEmitSpace J len ≤
      growSpaceCoeff R splitSpaceCoeff * (u + J.m) := by
  have hn := hval.n_le_mul_u
  have hu := hval.u_pos
  have hsetup : growNodeSetupSpace J = 11 * J.n + 9 * J.m + 7 := growNodeSetupSpace_eq J
  have hemit : growEmitSpace J len = 5 * J.n + 3 * J.m + len + 11 := by
    unfold growEmitSpace growRecordSpace growChildBufferCapacity
    wr_omega
  rw [hsetup, hemit]
  unfold growSpaceCoeff
  have h1 : 17 * J.n + 12 * J.m + 20 ≤ (17 * (6 * R + 1) + 20) * (u + J.m) := by
    have h17n : 17 * J.n ≤ 17 * (6 * R + 1) * u := by wr_nlinarith
    have h12m : 12 * J.m ≤ (17 * (6 * R + 1) + 20) * J.m :=
      Nat.mul_le_mul_right J.m (by wr_omega)
    have h20 : 20 ≤ 20 * u := Nat.le_mul_of_pos_right 20 hu
    wr_nlinarith
  wr_nlinarith

/-- Total local scan overhead across all children of one node of `Grow`. -/
theorem grow_scan_overhead_le {J : Graph} {P : Finset ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {count R : ℕ} (hJ : J.IsValid)
    (hcomp : Wram.IsCompOff J (P : Set ℕ) count L N)
    (hb : ∀ v (hv : v < J.n ∧ v ∉ P), (J.openNbr (J.compOff P v hv)).card ≤ 6 * R)
    (childCost : ℕ → ℕ) :
    ((List.range count).map fun c =>
      let u := (pieceVerts L J.n count c).length
      let b := (N c).length
      let m := (pieceEdgeIds J L count c).length
      136 * (b + u) + 80 * m + 1560 + 14 * growChildInputWords b u m + childCost c).sum +
      30 * count + 260 ≤
    (178 * (6 * R + 1) + 1618) * J.size + 260 +
      ((List.range count).map childCost).sum := by
  let W c :=
    let u := (pieceVerts L J.n count c).length
    let b := (N c).length
    let m := (pieceEdgeIds J L count c).length
    136 * (b + u) + 80 * m + 1280 + 14 * growChildInputWords b u m
  have hbase := visitBucketGrowChild_overhead_sum_le hJ hcomp hb
  have hsplit_sum (cs : List ℕ) :
      (cs.map fun c => W c + 280 + childCost c).sum =
        (cs.map W).sum + 280 * cs.length + (cs.map childCost).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; wr_omega
  have hrewrite :
      ((List.range count).map fun c =>
        let u := (pieceVerts L J.n count c).length
        let b := (N c).length
        let m := (pieceEdgeIds J L count c).length
        136 * (b + u) + 80 * m + 1560 + 14 * growChildInputWords b u m + childCost c) =
      (List.range count).map (fun c => W c + 280 + childCost c) := by
    apply List.map_congr_left
    intro c _; dsimp only [W]; wr_omega
  rw [hrewrite, hsplit_sum, List.length_range]
  have hcnt : count ≤ J.size := hcomp.2.1.trans (Nat.le_add_right _ _)
  have h310 : 280 * count + 30 * count ≤ 310 * J.size := by wr_omega
  wr_nlinarith

/-- Total local time cost (splitSetup + emit + scan overhead + wrapper overhead) at one node
of `Grow` is bounded by `growTimeCoeff R splitTimeCoeff * (u + J.m)`. -/
theorem grow_local_time_le {H G : Graph} {R splitTimeCoeff splitBudget drawLen : ℕ}
    {J : Graph} {labels : List ℕ} {b u : ℕ}
    (hval : GrowCallValid H G R J labels b u)
    (hsplit : splitBudget ≤ splitTimeCoeff * (u + J.m))
    (hdraw : drawLen ≤ splitBudget) :
    (splitBudget + 135 * J.n + 40 * b + incBuildCost J.n J.m +
      growBucketsCost J + growNodeSetupTank J + 600) +
    (90 * J.n + 427 * drawLen + 1050) +
    ((178 * (6 * R + 1) + 1618) * J.size + 260) + 250 ≤
      growTimeCoeff R splitTimeCoeff * (u + J.m) := by
  have hsize := hval.size_le_mul_um
  have hu := hval.u_pos
  have hbn : b ≤ J.n := by rw [hval.n_eq]; wr_omega
  have hinc : incBuildCost J.n J.m = 181 * J.m + 30 * J.n + 140 := rfl
  have hcompC : compOffCost J.n J.m = 260 * J.n + 150 * J.m + 130 := rfl
  have hcs : growCompSpace J.n J.m = 4 * J.n + 2 * J.m + 2 := by
    unfold growCompSpace; wr_omega
  have hbc : bucketCost J.n J.m J.n = 217 * J.n + 190 * J.m + 419 := by
    unfold bucketCost adjBuildCost; wr_omega
  have hgb : growBucketsCost J = 481 * J.n + 342 * J.m + 701 := by
    unfold growBucketsCost; rw [hcompC, hcs, hbc]; wr_omega
  have htank : growNodeSetupTank J = 6 * J.n + 6 * J.m + 3 := by
    unfold growNodeSetupTank growNodeIncSpace growCompSpace; wr_omega
  rw [hinc, hgb, htank]
  have hlin : (782 + 178 * (6 * R + 1) + 1618) * J.size ≤
      (178 * (6 * R + 1) + 2400) * (6 * R + 1) * (u + J.m) := by
    have hmul := Nat.mul_le_mul_left (178 * (6 * R + 1) + 2400) hsize
    have hcoeff : 782 + 178 * (6 * R + 1) + 1618 = 178 * (6 * R + 1) + 2400 := by wr_omega
    rw [hcoeff, Nat.mul_assoc]
    exact hmul
  have hconst : 3004 ≤ 3010 * (u + J.m) := by
    have : 1 ≤ u + J.m := by wr_omega
    wr_nlinarith
  unfold growTimeCoeff Graph.size at hlin ⊢
  wr_nlinarith

end MinorDecomp

module

public import MinorDecomp.Planarity.EmbedTreeProg
public import MinorDecomp.Planarity.BucketSortProg
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time Brandes embedding phase (Part 2: Back-edge collection, bucketing, and emission)

This file completes the linear-time word-RAM implementation of Brandes' embedding phase
(Brandes 2009, Section 5), building on `EmbedTreeProg.lean`:

1. `collectBackProc`: recursive DFS over the extended spanning tree `(outExtOff, outExtE)`
   that records all back edges in Euler order (`backSeq = backOrder ... r₀`) and computes
   each back edge's canonical incoming slot `backSlot[b] = 2 * c + (1 - side[b])` in `O(n + m)`
   time using an `actChild` array.
2. `emitEdgeRot`, `emitVertexRot`, `emitRotSystem`: emits the spherical `RotationSystem`
   `buildRotSystem G D (outSorted D) side` into the output buffer `Assn.free h (7 * (n + m + 2))`
   in `O(n + m)` time.
3. `embedProc`: chains `computeWitnesses`, `buildExtTree`, `buildOutExt`, `collectBackProc`,
   `reverse`, `fill`, `bucketGroup`, and `emitRotSystem`, producing `rotSystem h R` in
   `O(n + m + 1)` time.
4. `embedMod`: `WordRAM.Module String` collecting all embedding procedures.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Planarity

open Solver

/-! ## 1. Pure math: `parentChildOfBack`, `canonBackSlot`, bucket equivalence, and work bounds -/

section EmbedProgMath

open Classical

variable {G : Graph}

theorem inDart_eq (G : Graph) (D : DfsForest G) (e : ℕ) :
    inDart G D e = 2 * e + 1 := by
  unfold inDart outDart twin
  simp

theorem outDart_eq (G : Graph) (D : DfsForest G) (e : ℕ) :
    outDart G D e = 2 * e := rfl

/-- The unique tree edge `c < extM G D` leaving `D.edgeDst b` whose target is an extended
ancestor of `D.edgeSrc b` (for a back edge `b < G.m`). -/
noncomputable def parentChildOfBack (G : Graph) (D : DfsForest G) (b : ℕ) : ℕ :=
  if h : ∃ c < extM G D, extIsTree G D c = true ∧ extSrc G D c = D.edgeDst b ∧
      ExtAnc G D (extDst G D c) (D.edgeSrc b) then
    Classical.choose h
  else 0

theorem parentChildOfBack_spec (hG : G.IsSimple) (D : DfsForest G) (hn0 : 0 < G.n)
    {b : ℕ} (hb : b < G.m) (hbt : D.isTree b = false) :
    let c := parentChildOfBack G D b
    c < extM G D ∧ extIsTree G D c = true ∧ extSrc G D c = D.edgeDst b ∧
      ExtAnc G D (extDst G D c) (D.edgeSrc b) := by
  have hlt := D.edge_lt hG hb
  have hanc : ExtAnc G D (D.edgeDst b) (D.edgeSrc b) :=
    extAnc_of_anc hG hlt.1 (D.back_anc b hb hbt)
  have hex : ∃ c < extM G D, extIsTree G D c = true ∧ extSrc G D c = D.edgeDst b ∧
      ExtAnc G D (extDst G D c) (D.edgeSrc b) :=
    extAnc_exists_child (D := D) hG hn0 hlt.1 hanc hlt.2.2.symm
  dsimp only [parentChildOfBack]
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem parentChildOfBack_eq (hG : G.IsSimple) (D : DfsForest G) (hn0 : 0 < G.n)
    {b c : ℕ} (hb : b < G.m) (hbt : D.isTree b = false)
    (hc : c < extM G D) (hct : extIsTree G D c = true)
    (hcsrc : extSrc G D c = D.edgeDst b) (hanc : ExtAnc G D (extDst G D c) (D.edgeSrc b)) :
    parentChildOfBack G D b = c := by
  have hsp := parentChildOfBack_spec hG D hn0 hb hbt
  exact extAnc_child_unique (D := D) hG hn0 (D.edge_lt hG hb).1
    hsp.1 hsp.2.1 hsp.2.2.1 hc hct hcsrc hsp.2.2.2 hanc

/-- Canonical bucket slot for a back edge `b`: `2 * c` for `side b = true` (`inR c`),
`2 * c + 1` for `side b = false` (`inL c`), where `c = parentChildOfBack G D b`. -/
noncomputable def canonBackSlot (G : Graph) (D : DfsForest G) (side : ℕ → Bool) (b : ℕ) : ℕ :=
  2 * parentChildOfBack G D b + (1 - (side b).toNat)

theorem canonBackSlot_lt (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool) (hn0 : 0 < G.n)
    {b : ℕ} (hb : b < G.m) (hbt : D.isTree b = false) :
    canonBackSlot G D side b < 2 * extM G D := by
  have hsp := parentChildOfBack_spec hG D hn0 hb hbt
  unfold canonBackSlot
  cases side b <;> simp <;> wr_omega

theorem canonBackSlot_eq_two_mul (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn0 : 0 < G.n) {b c : ℕ} (hb : b < G.m) (hbt : D.isTree b = false)
    (hc : c < extM G D) (hct : extIsTree G D c = true) :
    canonBackSlot G D side b = 2 * c ↔
      D.edgeDst b = extSrc G D c ∧ ExtAnc G D (extDst G D c) (D.edgeSrc b) ∧ side b = true := by
  have hsp := parentChildOfBack_spec hG D hn0 hb hbt
  unfold canonBackSlot
  constructor
  · intro heq
    have hsb : side b = true := by
      cases hs : side b
      · rw [hs] at heq; simp at heq; wr_omega
      · rfl
    rw [hsb] at heq; simp at heq
    have hpc : parentChildOfBack G D b = c := by wr_omega
    rw [hpc] at hsp
    exact ⟨hsp.2.2.1.symm, hsp.2.2.2, hsb⟩
  · rintro ⟨hdst, hanc, hsb⟩
    have hpc := parentChildOfBack_eq hG D hn0 hb hbt hc hct hdst.symm hanc
    rw [hpc, hsb]; simp

theorem canonBackSlot_eq_two_mul_succ (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn0 : 0 < G.n) {b c : ℕ} (hb : b < G.m) (hbt : D.isTree b = false)
    (hc : c < extM G D) (hct : extIsTree G D c = true) :
    canonBackSlot G D side b = 2 * c + 1 ↔
      D.edgeDst b = extSrc G D c ∧ ExtAnc G D (extDst G D c) (D.edgeSrc b) ∧ side b = false := by
  have hsp := parentChildOfBack_spec hG D hn0 hb hbt
  unfold canonBackSlot
  constructor
  · intro heq
    have hsb : side b = false := by
      cases hs : side b
      · rfl
      · rw [hs] at heq; simp at heq; wr_omega
    rw [hsb] at heq; simp at heq
    have hpc : parentChildOfBack G D b = c := by wr_omega
    rw [hpc] at hsp
    exact ⟨hsp.2.2.1.symm, hsp.2.2.2, hsb⟩
  · rintro ⟨hdst, hanc, hsb⟩
    have hpc := parentChildOfBack_eq hG D hn0 hb hbt hc hct hdst.symm hanc
    rw [hpc, hsb]; simp

private theorem flatMap_filter_unique {α β : Type*} {l : List α} {f : α → List β} {p : β → Bool}
    {x : α} (hnd : l.Nodup) (hx : x ∈ l)
    (hother : ∀ y ∈ l, y ≠ x → (f y).filter p = []) :
    (l.flatMap f).filter p = (f x).filter p := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.filter_append]
    rcases List.mem_cons.mp hx with rfl | hxt
    · have hrest : (t.flatMap f).filter p = [] := by
        rw [List.filter_flatMap]
        have hnil : ∀ y ∈ t, (f y).filter p = [] := fun y hy =>
          hother y (List.mem_cons_of_mem _ hy) (fun h => hnd.1 (h ▸ hy))
        clear hnd hx hother ih
        induction t with
        | nil => rfl
        | cons b bs ihb =>
          rw [List.flatMap_cons, hnil b (List.mem_cons_self ..), List.nil_append]
          exact ihb (fun y hy => hnil y (List.mem_cons_of_mem _ hy))
      rw [hrest, List.append_nil]
    · have hne : a ≠ x := fun h => hnd.1 (h ▸ hxt)
      rw [hother a (List.mem_cons_self ..) hne, List.nil_append]
      exact ih hnd.2 hxt (fun y hy => hother y (List.mem_cons_of_mem _ hy))

/-- Filtering `backOrder u` to back edges originating in the extended subtree of a tree edge `c`
inside `u`'s subtree yields exactly `backOrder (extDst c)`. -/
theorem backOrder_filter_extAnc (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn0 : 0 < G.n) {c : ℕ} (hc : c < extM G D) (hct : extIsTree G D c = true) :
    ∀ k u, u < G.n → G.n + 1 - extDepth G D u = k →
      ExtAnc G D u (extSrc G D c) →
      (backOrder G D (outSorted D) side u).filter
        (fun b => decide (ExtAnc G D (extDst G D c) (D.edgeSrc b))) =
      backOrder G D (outSorted D) side (extDst G D c) := by
  have hout := outSorted_isOutSorted hG D
  have hc_props := extEdge_props hG hn0 hc
  have hc_succ := extTree_depth_succ hG hn0 hc hct
  intro k
  induction k with
  | zero => intro u hu hk _; have := extDepth_lt (D := D) hG hn0 hu; wr_omega
  | succ k ih =>
    intro u hu hk hanc_uc
    rw [backOrder_unfold hout hG hn0 hu]
    by_cases heq_u : u = extSrc G D c
    · subst heq_u
      have hc_mem : c ∈ outExt G D (outSorted D) side (extSrc G D c) :=
        (outExt_mem_iff hout hG hn0 hc_props.1 c).mpr ⟨hc, rfl⟩
      rw [flatMap_filter_unique (outExt_nodup hout hc_props.1) hc_mem]
      · simp only [hct, ↓reduceIte]
        rw [List.filter_eq_self]
        intro b hb
        have hsp := (backOrder_spec hout hG hn0 _ _ hc_props.2.1 rfl).2 b |>.mp hb
        exact decide_eq_true hsp.2.2
      · intro e he hne
        obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn0 hc_props.1 e).mp he
        rw [List.filter_eq_nil_iff]
        intro b hb
        simp only [decide_eq_true_eq]
        intro hanc_cb
        split_ifs at hb with het
        · have hdst_lt := (extEdge_props hG hn0 he_lt).2.1
          have hsp := (backOrder_spec hout hG hn0 _ _ hdst_lt rfl).2 b |>.mp hb
          have hsb_lt := (D.edge_lt hG hsp.1).1
          exact hne (extAnc_child_unique (D := D) hG hn0 hsb_lt he_lt het he_src hc hct rfl
            hsp.2.2 hanc_cb)
        · rw [List.mem_singleton] at hb; subst hb
          have hb_lt : b < G.m := by
            by_contra hge; simp [extIsTree, hge] at het
          have hb_src : D.edgeSrc b = extSrc G D c := by
            simpa [Planarity.extSrc, hb_lt] using he_src
          rw [hb_src] at hanc_cb
          have hd := extAnc_depth_le (D := D) hG hn0 hc_props.1 hanc_cb
          wr_omega
    · obtain ⟨e₀, he₀_lt, he₀_t, he₀_src, he₀_anc⟩ :=
        extAnc_exists_child (D := D) hG hn0 hc_props.1 hanc_uc heq_u
      have he₀_mem : e₀ ∈ outExt G D (outSorted D) side u :=
        (outExt_mem_iff hout hG hn0 hu e₀).mpr ⟨he₀_lt, he₀_src⟩
      rw [flatMap_filter_unique (outExt_nodup hout hu) he₀_mem]
      · simp only [he₀_t, ↓reduceIte]
        have hdst_lt := (extEdge_props hG hn0 he₀_lt).2.1
        have hsucc := extTree_depth_succ hG hn0 he₀_lt he₀_t
        rw [he₀_src] at hsucc
        exact ih (extDst G D e₀) hdst_lt (by wr_omega) he₀_anc
      · intro e he hne
        obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn0 hu e).mp he
        rw [List.filter_eq_nil_iff]
        intro b hb
        simp only [decide_eq_true_eq]
        intro hanc_cb
        have hanc_e0_c : ExtAnc G D (extDst G D e₀) (extDst G D c) :=
          Relation.ReflTransGen.tail he₀_anc
            ⟨c, extTree_parent hG hn0 hc hct, rfl⟩
        have hanc_e0_b : ExtAnc G D (extDst G D e₀) (D.edgeSrc b) :=
          hanc_e0_c.trans hanc_cb
        split_ifs at hb with het
        · have hdst_lt := (extEdge_props hG hn0 he_lt).2.1
          have hsp := (backOrder_spec hout hG hn0 _ _ hdst_lt rfl).2 b |>.mp hb
          have hsb_lt := (D.edge_lt hG hsp.1).1
          exact hne (extAnc_child_unique (D := D) hG hn0 hsb_lt he_lt het he_src he₀_lt he₀_t he₀_src
            hsp.2.2 hanc_e0_b)
        · rw [List.mem_singleton] at hb; subst hb
          have hb_lt : b < G.m := by
            by_contra hge; simp [extIsTree, hge] at het
          have hb_src : D.edgeSrc b = u := by
            simpa [Planarity.extSrc, hb_lt] using he_src
          rw [hb_src] at hanc_e0_b
          have hsucc := extTree_depth_succ hG hn0 he₀_lt he₀_t
          rw [he₀_src] at hsucc
          have hd := extAnc_depth_le (D := D) hG hn0 hu hanc_e0_b
          wr_omega

/-- Bucket `2 * c` of `backOrder.reverse` keyed by `canonBackSlot` gives `inR c` (after `2*b+1`). -/
theorem bucket_backOrder_eq_inR (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn0 : 0 < G.n) {ks : List ℕ}
    (hks : ∀ b ∈ backOrder G D (outSorted D) side (primaryRoot G D),
      ks.getD b 0 = canonBackSlot G D side b)
    {c : ℕ} (hc : c < extM G D) (hct : extIsTree G D c = true) :
    (bucket (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * c)).map
      (fun b => 2 * b + 1) = inR G D (outSorted D) side c := by
  have hout := outSorted_isOutSorted hG D
  have hpr := primaryRoot_spec (D := D) hG hn0
  have hc_props := extEdge_props hG hn0 hc
  have hanc_pr := extAnc_primaryRoot (D := D) hG hn0 hc_props.1
  unfold inR bucket
  have hin : inDart G D = fun b => 2 * b + 1 := funext (inDart_eq G D)
  rw [hin]
  congr 1
  rw [← backOrder_filter_extAnc hG D side hn0 hc hct _ _ hpr.1 rfl hanc_pr,
    ← List.filter_reverse, List.filter_filter]
  refine List.filter_congr fun b hb => ?_
  have hb_mem : b ∈ backOrder G D (outSorted D) side (primaryRoot G D) := List.mem_reverse.mp hb
  have hsp := ((backOrder_spec hout hG hn0 _ _ hpr.1 rfl).2 b).mp hb_mem
  rw [hks b hb_mem]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rw [canonBackSlot_eq_two_mul hG D side hn0 hsp.1 hsp.2.1 hc hct]
  tauto

/-- Bucket `2 * c + 1` of `backOrder.reverse` keyed by `canonBackSlot` gives `inL c` (after `2*b+1`). -/
theorem bucket_backOrder_eq_inL (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn0 : 0 < G.n) {ks : List ℕ}
    (hks : ∀ b ∈ backOrder G D (outSorted D) side (primaryRoot G D),
      ks.getD b 0 = canonBackSlot G D side b)
    {c : ℕ} (hc : c < extM G D) (hct : extIsTree G D c = true) :
    (bucket (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * c + 1)).map
      (fun b => 2 * b + 1) = inL G D (outSorted D) side c := by
  have hout := outSorted_isOutSorted hG D
  have hpr := primaryRoot_spec (D := D) hG hn0
  have hc_props := extEdge_props hG hn0 hc
  have hanc_pr := extAnc_primaryRoot (D := D) hG hn0 hc_props.1
  unfold inL bucket
  have hin : inDart G D = fun b => 2 * b + 1 := funext (inDart_eq G D)
  rw [hin]
  congr 1
  rw [← backOrder_filter_extAnc hG D side hn0 hc hct _ _ hpr.1 rfl hanc_pr,
    ← List.filter_reverse, List.filter_filter]
  refine List.filter_congr fun b hb => ?_
  have hb_mem : b ∈ backOrder G D (outSorted D) side (primaryRoot G D) := List.mem_reverse.mp hb
  have hsp := ((backOrder_spec hout hG hn0 _ _ hpr.1 rfl).2 b).mp hb_mem
  rw [hks b hb_mem]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rw [canonBackSlot_eq_two_mul_succ hG D side hn0 hsp.1 hsp.2.1 hc hct]
  tauto

theorem backOrder_length_le (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn0 : 0 < G.n) {u : ℕ} (hu : u < G.n) :
    (backOrder G D (outSorted D) side u).length ≤ G.m := by
  have hout := outSorted_isOutSorted hG D
  obtain ⟨hnd, hmem⟩ := backOrder_spec hout hG hn0 _ u hu rfl
  have hsub : (backOrder G D (outSorted D) side u).toFinset ⊆ Finset.range G.m := by
    intro b hb
    rw [List.mem_toFinset] at hb
    exact Finset.mem_range.mpr ((hmem b).mp hb).1
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard
  exact hcard

/-- Exact work count of `collectBackProc` on the extended subtree of `u`. -/
noncomputable def subExtWorkAux (G : Graph) (D : DfsForest G) (side : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, u =>
    1 + ((outExt G D (outSorted D) side u).map fun e =>
      1 + if extIsTree G D e then subExtWorkAux G D side fuel (extDst G D e) else 0).sum

noncomputable def subExtWork (G : Graph) (D : DfsForest G) (side : ℕ → Bool) (u : ℕ) : ℕ :=
  subExtWorkAux G D side (G.n + 1 - extDepth G D u) u

private theorem subExtWorkAux_eq (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn0 : 0 < G.n) :
    ∀ k₁ k₂ u, u < G.n → G.n + 1 - extDepth G D u ≤ k₁ → G.n + 1 - extDepth G D u ≤ k₂ →
      subExtWorkAux G D side k₁ u = subExtWorkAux G D side k₂ u
  | 0, _, u, hu, h1, _ => by have := extDepth_lt (D := D) hG hn0 hu; wr_omega
  | _, 0, u, hu, _, h2 => by have := extDepth_lt (D := D) hG hn0 hu; wr_omega
  | k₁ + 1, k₂ + 1, u, hu, h1, h2 => by
    have hout := outSorted_isOutSorted hG D
    simp only [subExtWorkAux]
    congr 1; congr 1
    refine List.map_congr_left fun e he => ?_
    obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn0 hu e).mp he
    congr 1
    split_ifs with ht
    · have hdst_lt := (extEdge_props hG hn0 he_lt).2.1
      have hsucc := extTree_depth_succ hG hn0 he_lt ht
      rw [he_src] at hsucc
      exact subExtWorkAux_eq hG D side hn0 k₁ k₂ (extDst G D e) hdst_lt (by wr_omega) (by wr_omega)
    · rfl

theorem subExtWork_unfold (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn0 : 0 < G.n) {u : ℕ} (hu : u < G.n) :
    subExtWork G D side u =
      1 + ((outExt G D (outSorted D) side u).map fun e =>
        1 + if extIsTree G D e then subExtWork G D side (extDst G D e) else 0).sum := by
  have hout := outSorted_isOutSorted hG D
  unfold subExtWork
  have hd := extDepth_lt (D := D) hG hn0 hu
  rw [show G.n + 1 - extDepth G D u = (G.n - extDepth G D u) + 1 by wr_omega]
  simp only [subExtWorkAux]
  congr 1; congr 1
  refine List.map_congr_left fun e he => ?_
  obtain ⟨he_lt, he_src⟩ := (outExt_mem_iff hout hG hn0 hu e).mp he
  congr 1
  split_ifs with ht
  · have hdst_lt := (extEdge_props hG hn0 he_lt).2.1
    have hsucc := extTree_depth_succ hG hn0 he_lt ht
    rw [he_src] at hsucc
    exact subExtWorkAux_eq hG D side hn0 _ _ _ hdst_lt (by wr_omega) le_rfl
  · rfl

/-- `subExtWork u` equals the number of vertices plus outgoing extended edges in `u`'s subtree. -/
theorem subExtWork_eq_card (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn0 : 0 < G.n) :
    ∀ k u, u < G.n → G.n + 1 - extDepth G D u = k →
      subExtWork G D side u =
        ((Finset.range G.n).filter (fun v => ExtAnc G D u v)).card +
        ((Finset.range (extM G D)).filter (fun e => ExtAnc G D u (extSrc G D e))).card := by
  have hout := outSorted_isOutSorted hG D
  intro k
  induction k with
  | zero => intro u hu hk; have := extDepth_lt (D := D) hG hn0 hu; wr_omega
  | succ k ih =>
    intro u hu hk
    rw [subExtWork_unfold hG D side hn0 hu]
    wr_set es := outExt G D (outSorted D) side u
    have hes_nd : es.Nodup := outExt_nodup hout hu
    have hes_mem : ∀ e, e ∈ es ↔ e < extM G D ∧ extSrc G D e = u :=
      outExt_mem_iff hout hG hn0 hu
    -- Split `sum` of `1 + (if tree then subExtWork (extDst e) else 0)` into `es.length + sum_children`
    have hsplit_sum :
        (es.map fun e => 1 + if extIsTree G D e then subExtWork G D side (extDst G D e) else 0).sum =
        es.length + ((es.filter (extIsTree G D)).map fun e => subExtWork G D side (extDst G D e)).sum := by
      clear * -
      induction es with
      | nil => simp
      | cons a t iht =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
        cases extIsTree G D a <;> simp [iht] <;> wr_omega
    rw [hsplit_sum]
    wr_set ts := es.filter (extIsTree G D)
    have hts_nd : ts.Nodup := hes_nd.filter _
    -- Rewrite each child's `subExtWork` via IH
    have hih_map : (ts.map fun e => subExtWork G D side (extDst G D e)).sum =
        ∑ e ∈ ts.toFinset,
          (((Finset.range G.n).filter (fun v => ExtAnc G D (extDst G D e) v)).card +
           ((Finset.range (extM G D)).filter (fun e' => ExtAnc G D (extDst G D e) (extSrc G D e'))).card) := by
      rw [← List.sum_toFinset _ hts_nd]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [List.mem_toFinset] at he; dsimp only [ts] at he; rw [List.mem_filter] at he
      obtain ⟨he_lt, he_src⟩ := (hes_mem e).mp he.1
      have hdst_lt := (extEdge_props hG hn0 he_lt).2.1
      have hsucc := extTree_depth_succ hG hn0 he_lt he.2
      rw [he_src] at hsucc
      exact ih (extDst G D e) hdst_lt (by wr_omega)
    rw [hih_map, Finset.sum_add_distrib]
    -- Partition vertices `{v < n | ExtAnc u v} = {u} ∪ ⋃_{e ∈ ts} {v < n | ExtAnc (extDst e) v}`
    have hV_eq : (Finset.range G.n).filter (fun v => ExtAnc G D u v) =
        insert u (ts.toFinset.biUnion fun e =>
          (Finset.range G.n).filter (fun v => ExtAnc G D (extDst G D e) v)) := by
      ext v
      simp only [ts, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_biUnion,
        List.mem_toFinset, List.mem_filter, hes_mem]
      constructor
      · rintro ⟨hv, hanc⟩
        by_cases hvu : v = u
        · exact Or.inl hvu
        · right
          obtain ⟨e, he_lt, he_t, he_src, he_anc⟩ :=
            extAnc_exists_child (D := D) hG hn0 hv hanc (Ne.symm hvu)
          exact ⟨e, ⟨⟨he_lt, he_src⟩, he_t⟩, hv, he_anc⟩
      · rintro (rfl | ⟨e, ⟨⟨he_lt, he_src⟩, he_t⟩, hv, he_anc⟩)
        · exact ⟨hu, Relation.ReflTransGen.refl⟩
        · exact ⟨hv, Relation.ReflTransGen.head ⟨e, extTree_parent hG hn0 he_lt he_t, he_src⟩ he_anc⟩
    have hu_not_bi : u ∉ ts.toFinset.biUnion fun e =>
        (Finset.range G.n).filter (fun v => ExtAnc G D (extDst G D e) v) := by
      simp only [ts, Finset.mem_biUnion, List.mem_toFinset, List.mem_filter, hes_mem, Finset.mem_filter,
        Finset.mem_range, not_exists, not_and]
      intro e ⟨⟨he_lt, he_src⟩, he_t⟩ _ hanc
      have hsucc := extTree_depth_succ hG hn0 he_lt he_t; rw [he_src] at hsucc
      have hd := extAnc_depth_le (D := D) hG hn0 hu hanc
      wr_omega
    have hV_disj : Set.PairwiseDisjoint (ts.toFinset : Set ℕ) fun e =>
        (Finset.range G.n).filter (fun v => ExtAnc G D (extDst G D e) v) := by
      intro e₁ he₁ e₂ he₂ hne
      simp only [ts, Finset.mem_coe, List.mem_toFinset, List.mem_filter, hes_mem] at he₁ he₂
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_range] at hv₁ hv₂
      exact hne (extAnc_child_unique (D := D) hG hn0 hv₁.1 he₁.1.1 he₁.2 he₁.1.2
        he₂.1.1 he₂.2 he₂.1.2 hv₁.2 hv₂.2)
    have hV_card : ((Finset.range G.n).filter (fun v => ExtAnc G D u v)).card =
        1 + ∑ e ∈ ts.toFinset, ((Finset.range G.n).filter (fun v => ExtAnc G D (extDst G D e) v)).card := by
      rw [hV_eq, Finset.card_insert_of_notMem hu_not_bi, Finset.card_biUnion hV_disj]; wr_omega
    -- Partition edges `{e' < extM | ExtAnc u (extSrc e')} = es ∪ ⋃_{e ∈ ts} {e' | ExtAnc (extDst e) (extSrc e')}`
    have hE_eq : (Finset.range (extM G D)).filter (fun e' => ExtAnc G D u (extSrc G D e')) =
        es.toFinset ∪ ts.toFinset.biUnion fun e =>
          (Finset.range (extM G D)).filter (fun e' => ExtAnc G D (extDst G D e) (extSrc G D e')) := by
      ext e'
      simp only [ts, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_biUnion,
        List.mem_toFinset, List.mem_filter, hes_mem]
      constructor
      · rintro ⟨he', hanc⟩
        have hsrc_lt := (extEdge_props hG hn0 he').1
        by_cases hsu : extSrc G D e' = u
        · exact Or.inl ⟨he', hsu⟩
        · right
          obtain ⟨e, he_lt, he_t, he_src, he_anc⟩ :=
            extAnc_exists_child (D := D) hG hn0 hsrc_lt hanc (Ne.symm hsu)
          exact ⟨e, ⟨⟨he_lt, he_src⟩, he_t⟩, he', he_anc⟩
      · rintro (⟨he', hsu⟩ | ⟨e, ⟨⟨he_lt, he_src⟩, he_t⟩, he', he_anc⟩)
        · exact ⟨he', hsu ▸ Relation.ReflTransGen.refl⟩
        · exact ⟨he', Relation.ReflTransGen.head ⟨e, extTree_parent hG hn0 he_lt he_t, he_src⟩ he_anc⟩
    have hE_disj0 : Disjoint es.toFinset (ts.toFinset.biUnion fun e =>
        (Finset.range (extM G D)).filter (fun e' => ExtAnc G D (extDst G D e) (extSrc G D e'))) := by
      rw [Finset.disjoint_left]
      intro e' he' hbi
      rw [List.mem_toFinset, hes_mem] at he'
      simp only [ts, Finset.mem_biUnion, List.mem_toFinset, List.mem_filter, hes_mem, Finset.mem_filter,
        Finset.mem_range] at hbi
      obtain ⟨e, ⟨⟨he_lt, he_src⟩, he_t⟩, _, hanc⟩ := hbi
      rw [he'.2] at hanc
      have hsucc := extTree_depth_succ hG hn0 he_lt he_t; rw [he_src] at hsucc
      have hd := extAnc_depth_le (D := D) hG hn0 hu hanc
      wr_omega
    have hE_disj : Set.PairwiseDisjoint (ts.toFinset : Set ℕ) fun e =>
        (Finset.range (extM G D)).filter (fun e' => ExtAnc G D (extDst G D e) (extSrc G D e')) := by
      intro e₁ he₁ e₂ he₂ hne
      simp only [ts, Finset.mem_coe, List.mem_toFinset, List.mem_filter, hes_mem] at he₁ he₂
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e' h1 h2
      simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
      have hsrc_lt := (extEdge_props hG hn0 h1.1).1
      exact hne (extAnc_child_unique (D := D) hG hn0 hsrc_lt he₁.1.1 he₁.2 he₁.1.2
        he₂.1.1 he₂.2 he₂.1.2 h1.2 h2.2)
    have hE_card : ((Finset.range (extM G D)).filter (fun e' => ExtAnc G D u (extSrc G D e'))).card =
        es.length + ∑ e ∈ ts.toFinset,
          ((Finset.range (extM G D)).filter (fun e' => ExtAnc G D (extDst G D e) (extSrc G D e'))).card := by
      rw [hE_eq, Finset.card_union_of_disjoint hE_disj0, List.toFinset_card_of_nodup hes_nd,
        Finset.card_biUnion hE_disj]
    rw [hV_card, hE_card]; wr_omega

theorem subExtWork_primaryRoot_le (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn0 : 0 < G.n) :
    subExtWork G D side (primaryRoot G D) ≤ 2 * G.n + G.m := by
  have hpr := primaryRoot_spec (D := D) hG hn0
  rw [subExtWork_eq_card hG D side hn0 _ _ hpr.1 rfl]
  have h1 : ((Finset.range G.n).filter (fun v => ExtAnc G D (primaryRoot G D) v)).card ≤ G.n := by
    calc _ ≤ (Finset.range G.n).card := Finset.card_filter_le _ _
    _ = G.n := Finset.card_range _
  have h2 : ((Finset.range (extM G D)).filter
      (fun e => ExtAnc G D (primaryRoot G D) (extSrc G D e))).card ≤ extM G D := by
    calc _ ≤ (Finset.range (extM G D)).card := Finset.card_filter_le _ _
    _ = extM G D := Finset.card_range _
  have hex := extraRoots_length_lt (D := D) hG hn0
  have hem : extM G D = G.m + (extraRoots G D).length := rfl
  wr_omega

theorem length_edgeCells (E : List (ℕ × ℕ)) : (edgeCells E).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons a t ih => simp [edgeCells, ih]; wr_omega

theorem length_extEnds (G : Graph) (D : DfsForest G) :
    (extEnds G D).length = extM G D := by
  simp [extEnds, extM]

theorem length_extIsOrig (G : Graph) (D : DfsForest G) :
    (extIsOrig G D).length = extM G D := by
  simp [extIsOrig, extM]

theorem edgeCells_extEnds_take_succ (G : Graph) (D : DfsForest G) {e : ℕ} (he : e < extM G D) :
    (edgeCells (extEnds G D)).take (2 * (e + 1)) =
      (edgeCells (extEnds G D)).take (2 * e) ++ [extSrc G D e, extDst G D e] := by
  have hlen : (extEnds G D).length = extM G D := length_extEnds G D
  have hget : (extEnds G D)[e]'(by wr_omega) = (extSrc G D e, extDst G D e) := by
    unfold extEnds Planarity.extSrc Planarity.extDst
    by_cases hlt : e < G.m
    · rw [List.getElem_append_left (by simp; exact hlt)]
      simp [hlt]
    · rw [List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, hlt, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by unfold extM at he; wr_omega)]
  have htake : ∀ (E : List (ℕ × ℕ)) (i : ℕ) (hi : i < E.length),
      (edgeCells E).take (2 * (i + 1)) = (edgeCells E).take (2 * i) ++ [(E[i]'hi).1, (E[i]'hi).2] := by
    intro E
    induction E with
    | nil => intro i hi; simp at hi
    | cons p t ih =>
      intro i hi
      cases i with
      | zero => simp [edgeCells]
      | succ j =>
        simp only [edgeCells, List.flatMap_cons]
        rw [List.cons_append, List.cons_append, List.nil_append,
          show 2 * (j + 1 + 1) = (2 * (j + 1) + 1) + 1 by wr_omega,
          show 2 * (j + 1) = (2 * j + 1) + 1 by wr_omega]
        simp only [List.take_succ_cons]
        have hrec := ih j (by simpa using hi)
        simp only [edgeCells, show 2 * (j + 1) = 2 * j + 2 by wr_omega] at hrec
        simp only [List.getElem_cons_succ]
        rw [hrec]; rfl
  simpa [hget] using htake (extEnds G D) e (by wr_omega)

theorem extIsOrig_getElem (G : Graph) (D : DfsForest G) {e : ℕ} (he : e < extM G D) :
    ((extIsOrig G D).map Bool.toNat)[e]'(by simp [extIsOrig, extM]; exact he) =
      if e < G.m then 1 else 0 := by
  simp only [List.getElem_map, extIsOrig]
  by_cases hlt : e < G.m
  · rw [List.getElem_append_left (by simp; exact hlt)]; simp [hlt]
  · rw [List.getElem_append_right (by simp; wr_omega)]; simp [hlt]

/-- When `2 ≤ G.n`, `buildRotSystem` matches `rotAt`, `extEnds`, `extIsOrig`, and has
`2 * extM G D` total darts across all vertices. -/
theorem buildRotSystem_fields (hG : G.IsSimple) (D : DfsForest G) (side : ℕ → Bool)
    (hn : 2 ≤ G.n) (hlr : D.IsLRPartition side) (hunif : LowptUniform D side) :
    let R := buildRotSystem G D (outSorted D) side
    R.n' = G.n ∧ R.m' = extM G D ∧ R.ends = extEnds G D ∧ R.isOrig = extIsOrig G D ∧
    R.rotOffsets = offsets G.n (rotAt G D (outSorted D) side) ∧
    R.rot.flatten = targets G.n (rotAt G D (outSorted D) side) ∧
    start (rotAt G D (outSorted D) side) G.n = 2 * extM G D := by
  have hout := outSorted_isOutSorted hG D
  have hnot1 : ¬ G.n ≤ 1 := by wr_omega
  have hspec := buildRotSystem_spec hG hout hlr hunif
  have hV : (buildRotSystem G D (outSorted D) side).IsValid := hspec.2.1.1
  have hR_eq : buildRotSystem G D (outSorted D) side =
      { n' := G.n, m' := extM G D, ends := extEnds G D, isOrig := extIsOrig G D,
        rot := (List.range G.n).map (rotAt G D (outSorted D) side) } := by
    unfold buildRotSystem; simp [hnot1]
  have hoff : (buildRotSystem G D (outSorted D) side).rotOffsets =
      offsets G.n (rotAt G D (outSorted D) side) := by
    rw [hR_eq]
    unfold RotationSystem.rotOffsets offsets
    refine List.map_congr_left fun u hu => ?_
    have hu_le : u ≤ G.n := Nat.lt_succ_iff.mp (List.mem_range.mp hu)
    unfold start
    congr 1
    refine List.map_congr_left fun z hz => ?_
    have hz_lt : z < G.n := lt_of_lt_of_le (List.mem_range.mp hz) hu_le
    dsimp only
    rw [List.getD_eq_getElem _ _ (by simp; exact hz_lt)]
    simp
  have hflat : (buildRotSystem G D (outSorted D) side).rot.flatten =
      targets G.n (rotAt G D (outSorted D) side) := by
    rw [hR_eq]; simp [targets, List.flatMap]
  have hstart : start (rotAt G D (outSorted D) side) G.n = 2 * extM G D := by
    rw [← length_targets G.n (rotAt G D (outSorted D) side), ← hflat]
    have hperm := hV.2.2.2.2.2.2.2
    rw [hperm.length_eq, List.length_range, hR_eq]
  refine ⟨by rw [hR_eq], by rw [hR_eq], by rw [hR_eq], by rw [hR_eq], hoff, hflat, hstart⟩

end EmbedProgMath

/-! ## 2. `collectBackProc`: recursive DFS collecting `backOrder` and `canonBackSlot` -/

wram_def collectBackProc (self : ℕ)
    (outExtOff, outExtE, extDst, extKind, side, actChild, backSeq, backSlot, u, bpos) {
  lo := mem[outExtOff + u]
  hi := mem[outExtOff + u + 1]
  for k in lo .. hi {
    e := mem[outExtE + k]
    v := mem[extDst + e]
    if mem[extKind + e] == 1 {
      mem[actChild + u] := e
      bpos := self(outExtOff, outExtE, extDst, extKind, side, actChild, backSeq, backSlot, v, bpos)
      skip
    } else {
      c := mem[actChild + v]
      s := mem[side + e]
      mem[backSlot + e] := c + c + (1 - s)
      mem[backSeq + bpos] := e
      bpos := bpos + 1
      skip
    }
  }
  return bpos
}

/-- Precondition on `actChild`: for every strict extended ancestor `a` of `u`, `act[a]` is the
unique tree edge leaving `a` toward `u`. -/
def ActChildOk {G : Graph} (D : DfsForest G) (act : List ℕ) (u : ℕ) : Prop :=
  ∀ a < G.n, ExtAnc G D a u → a ≠ u →
    ∃ c < extM G D, extIsTree G D c = true ∧ extSrc G D c = a ∧
      ExtAnc G D (extDst G D c) u ∧ act.getD a 0 = c

/-- Specification of `collectBackProc`. -/
def collectBackSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × (ℕ → Bool) × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun ⟨G, D, side, oee, ed, ek, act, bseq, bslot, u, bpos⟩ args =>
    ⨆ (outExtOff : ℕ) (outExtE : ℕ) (extDstA : ℕ) (extKind : ℕ) (sideA : ℕ)
      (actChild : ℕ) (backSeq : ℕ) (backSlot : ℕ),
      ⌜args = [outExtOff, outExtE, extDstA, extKind, sideA, actChild, backSeq, backSlot, u, bpos] ∧
        G.IsSimple ∧ 0 < G.n ∧ u < G.n ∧
        oee.length = G.n + G.m ∧ oee.take (extM G D) = outExtEdges D side ∧
        ed.length = G.n + G.m ∧ ed.take (extM G D) = extDstList D ∧
        ek.length = G.n + G.m ∧ ek.take (extM G D) = extKindList D ∧
        act.length = G.n ∧ ActChildOk D act u ∧
        bseq.length = G.m ∧ bpos + (backOrder G D (outSorted D) side u).length ≤ G.m ∧
        bslot.length = G.m ∧
        2 * (G.n + G.m) + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
      Assn.list extDstA ed * Assn.list extKind ek * Assn.list sideA (sideList G.m side) *
      Assn.list actChild act * Assn.list backSeq bseq * Assn.list backSlot bslot
  post := fun ⟨G, D, side, oee, ed, ek, act, bseq, bslot, u, bpos⟩ args res =>
    ⨆ (outExtOff : ℕ) (outExtE : ℕ) (extDstA : ℕ) (extKind : ℕ) (sideA : ℕ)
      (actChild : ℕ) (backSeq : ℕ) (backSlot : ℕ)
      (act' : List ℕ) (bseq' : List ℕ) (bslot' : List ℕ),
      ⌜args = [outExtOff, outExtE, extDstA, extKind, sideA, actChild, backSeq, backSlot, u, bpos] ∧
        res = bpos + (backOrder G D (outSorted D) side u).length ∧
        act'.length = G.n ∧
        (∀ a < G.n, ¬ ExtAnc G D u a → act'.getD a 0 = act.getD a 0) ∧
        bseq'.length = G.m ∧
        bseq'.take res = bseq.take bpos ++ backOrder G D (outSorted D) side u ∧
        bslot'.length = G.m ∧
        (∀ b ∈ backOrder G D (outSorted D) side u, bslot'.getD b 0 = canonBackSlot G D side b) ∧
        (∀ b < G.m, b ∉ backOrder G D (outSorted D) side u → bslot'.getD b 0 = bslot.getD b 0)⌝ *
      Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
      Assn.list extDstA ed * Assn.list extKind ek * Assn.list sideA (sideList G.m side) *
      Assn.list actChild act' * Assn.list backSeq bseq' * Assn.list backSlot bslot'

/-- Prefix of `backOrder u` contributed by the first `r` outgoing extended edges of `u`. -/
noncomputable def backPrefix {G : Graph} (D : DfsForest G) (side : ℕ → Bool)
    (u r : ℕ) : List ℕ :=
  ((outExt G D (outSorted D) side u).take r).flatMap fun e =>
    if extIsTree G D e then backOrder G D (outSorted D) side (extDst G D e) else [e]

structure CollectState where
  act : List ℕ
  bseq : List ℕ
  bslot : List ℕ
  e : ℕ
  v : ℕ
  c : ℕ
  s : ℕ

def collectMem {G : Graph} (outExtOff outExtE extDst extKind sideA actChild backSeq backSlot : ℕ)
    (D : DfsForest G) (side : ℕ → Bool) (oee ed ek : List ℕ) (st : CollectState) : Assn :=
  Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
  Assn.list extDst ed * Assn.list extKind ek * Assn.list sideA (sideList G.m side) *
  Assn.list actChild st.act * Assn.list backSeq st.bseq * Assn.list backSlot st.bslot

structure CollectInv {G : Graph} (D : DfsForest G) (side : ℕ → Bool)
    (act0 bseq0 bslot0 : List ℕ) (u bpos k : ℕ) (st : CollectState) : Prop where
  lo_le : start (outExt G D (outSorted D) side) u ≤ k
  k_le : k ≤ start (outExt G D (outSorted D) side) (u + 1)
  act_len : st.act.length = G.n
  act_pres : ∀ a < G.n, ¬ ExtAnc G D u a → st.act.getD a 0 = act0.getD a 0
  bseq_len : st.bseq.length = G.m
  bseq_ok : st.bseq.take (bpos + (backPrefix D side u (k - start (outExt G D (outSorted D) side) u)).length) =
    bseq0.take bpos ++ backPrefix D side u (k - start (outExt G D (outSorted D) side) u)
  bslot_len : st.bslot.length = G.m
  bslot_ok : ∀ b ∈ backPrefix D side u (k - start (outExt G D (outSorted D) side) u),
    st.bslot.getD b 0 = canonBackSlot G D side b
  bslot_pres : ∀ b < G.m, b ∉ backPrefix D side u (k - start (outExt G D (outSorted D) side) u) →
    st.bslot.getD b 0 = bslot0.getD b 0

private theorem getD_set_eq' {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simp; exact hi), List.getElem_set_self]

private theorem getD_set_ne' {l : List ℕ} {i j v : ℕ} (hne : j ≠ i) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp; exact hj), List.getD_eq_getElem _ _ hj,
      List.getElem_set_ne (Ne.symm hne)]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

/-- Remaining tree-child `subExtWork` sum in `collectBackProc` from outgoing-edge index `r` onward. -/
noncomputable def remCollectSub {G : Graph} (D : DfsForest G) (side : ℕ → Bool)
    (u r : ℕ) : ℕ :=
  (((outExt G D (outSorted D) side u).drop r).map fun e =>
    if extIsTree G D e then subExtWork G D side (extDst G D e) else 0).sum

set_option maxHeartbeats 1200000 in
theorem collectBackProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some (collectBackProc f)) :
    Meets w p f ((collectBackSpec w).withCost fun x _ =>
      180 * subExtWork x.1 x.2.1 x.2.2.1 x.2.2.2.2.2.2.2.2.2.1) := by
  refine meets_of_below (fun x _ => x.1.n + 1 - extDepth x.1 x.2.1 x.2.2.2.2.2.2.2.2.2.1) hp
    fun N hN => ?_
  sep_enter ⟨G, D, side, oee, ed, ek, act0, bseq0, bslot0, u, bpos⟩
    with hmeas hG hn0 hu hoee hoee_tk hed hed_tk hek hek_tk hact0 hact_ok hbseq0 hbpos_le hbslot0 hnmfit hw
  have hout := outSorted_isOutSorted hG D
  have hstart_n := start_outExt_n hG D side hn0
  have hem_lt : extM G D < G.n + G.m := by
    have := extraRoots_length_lt (D := D) hG hn0; unfold extM; wr_omega
  have hlo_le_hi : start (outExt G D (outSorted D) side) u ≤ start (outExt G D (outSorted D) side) (u + 1) := by
    rw [start_succ]; wr_omega
  have hhi_le_em : start (outExt G D (outSorted D) side) (u + 1) ≤ extM G D := by
    rw [← hstart_n]; exact start_mono _ (by wr_omega)
  have hbo_unfold := backOrder_unfold hout hG hn0 hu (side := side)
  have hwork_unfold := subExtWork_unfold hG D side hn0 hu
  sep_step -- lo := mem[outExtOff + u]
  sep_step -- hi := mem[outExtOff + u + 1]
  have hlo_eq : lo = start (outExt G D (outSorted D) side) u := by
    rw [hlo]; exact outExtOffsets_getElem D side (by wr_omega)
  have hhi_eq : hi = start (outExt G D (outSorted D) side) (u + 1) := by
    rw [hhi]; exact outExtOffsets_getElem D side (by wr_omega)
  rw [hlo_eq, hhi_eq]
  wr_set st0 : CollectState := ⟨act0, bseq0, bslot0, 0, 0, 0, 0⟩
  have hfold0 :
      Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
      Assn.list extDstA ed * Assn.list extKind ek * Assn.list sideA (sideList G.m side) *
      Assn.list actChild act0 * Assn.list backSeq bseq0 * Assn.list backSlot bslot0 =
      collectMem outExtOff outExtE extDstA extKind sideA actChild backSeq backSlot D side oee ed ek st0 := rfl
  have hinv0 : CollectInv D side act0 bseq0 bslot0 u bpos (start (outExt G D (outSorted D) side) u) st0 := by
    refine ⟨le_rfl, hlo_le_hi, hact0, fun _ _ _ => rfl, hbseq0, ?_, hbslot0, ?_, fun _ _ _ => rfl⟩
    · simp [st0, backPrefix]
    · simp [st0, backPrefix]
  sep_apply hfold0
  sep_for
    (fun k (st : CollectState) =>
      let r := k - start (outExt G D (outSorted D) side) u
      ⟨[outExtOff, outExtE, extDstA, extKind, sideA, actChild, backSeq, backSlot, u,
          bpos + (backPrefix D side u r).length,
          start (outExt G D (outSorted D) side) u, start (outExt G D (outSorted D) side) (u + 1),
          k, st.e, st.v, st.c, st.s],
        CollectInv D side act0 bseq0 bslot0 u bpos k st,
        170 * (start (outExt G D (outSorted D) side) (u + 1) - k) +
          180 * remCollectSub D side u r + 15,
        [collectMem outExtOff outExtE extDstA extKind sideA actChild backSeq backSlot D side oee ed ek st]⟩)
    with st
  · have hunf : collectMem outExtOff outExtE extDstA extKind sideA actChild backSeq backSlot D side oee ed ek st =
        Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
        Assn.list extDstA ed * Assn.list extKind ek * Assn.list sideA (sideList G.m side) *
        Assn.list actChild st.act * Assn.list backSeq st.bseq * Assn.list backSlot st.bslot := rfl
    sep_apply hunf
    wr_set r := k - start (outExt G D (outSorted D) side) u
    have hr_lt : r < (outExt G D (outSorted D) side u).length := by rw [start_succ] at hhi_1; wr_omega
    wr_set ev := (outExt G D (outSorted D) side u)[r]'hr_lt
    have hev_mem : ev ∈ outExt G D (outSorted D) side u := List.getElem_mem hr_lt
    obtain ⟨hev_lt, hev_src⟩ := (outExt_mem_iff hout hG hn0 hu ev).mp hev_mem
    have hev_props := extEdge_props hG hn0 hev_lt
    have hrem_step : remCollectSub D side u r =
        (if extIsTree G D ev then subExtWork G D side (extDst G D ev) else 0) +
        remCollectSub D side u (r + 1) := by
      unfold remCollectSub
      rw [List.drop_eq_getElem_cons hr_lt, List.map_cons, List.sum_cons]
    have hbp_step : backPrefix D side u (k + 1 - start (outExt G D (outSorted D) side) u) =
        backPrefix D side u r ++
          (if extIsTree G D ev then backOrder G D (outSorted D) side (extDst G D ev) else [ev]) := by
      unfold backPrefix
      rw [show k + 1 - start (outExt G D (outSorted D) side) u = r + 1 by wr_omega,
        List.take_add_one, List.getElem?_eq_getElem hr_lt, Option.toList_some, List.flatMap_append]
      simp [ev]
    have hbp_le_bo : (backPrefix D side u (r + 1)).length ≤ (backOrder G D (outSorted D) side u).length := by
      rw [hbo_unfold]
      exact ((List.take_sublist _ _).flatMap _).length_le
    have hbp_le_bo' : (backPrefix D side u r).length +
        (if extIsTree G D ev then (backOrder G D (outSorted D) side (extDst G D ev)).length else 1) ≤
        (backOrder G D (outSorted D) side u).length := by
      have h1 := hbp_step
      rw [show k + 1 - start (outExt G D (outSorted D) side) u = r + 1 by wr_omega] at h1
      have hlen := congrArg List.length h1
      rw [List.length_append] at hlen
      split_ifs at hlen ⊢ <;> (try simp at hlen) <;> wr_omega
    have hk_lt_em : k < extM G D := by wr_omega
    have hoee_k : oee[k]'(by wr_omega) = ev := by
      have h1 := congrArg (fun l => l[k]?) hoee_tk
      rw [List.getElem?_take_of_lt hk_lt_em, List.getElem?_eq_getElem (by wr_omega : k < oee.length),
        List.getElem?_eq_getElem (by rw [length_outExtEdges hG D side hn0]; exact hk_lt_em),
        Option.some.injEq] at h1
      rw [h1]
      simpa [show start (outExt G D (outSorted D) side) u + r = k by wr_omega] using
        outExtEdges_getElem hG D side hn0 hu hr_lt
    have hed_ev : ed[ev]'(by wr_omega) = Planarity.extDst G D ev := by
      have h1 := congrArg (fun l => l[ev]?) hed_tk
      rw [List.getElem?_take_of_lt hev_lt,
        List.getElem?_eq_getElem (by wr_omega : ev < ed.length),
        List.getElem?_eq_getElem (by rw [length_extDstList]; exact hev_lt), Option.some.injEq] at h1
      simpa [extDstList] using h1
    have hek_ev : ek[ev]'(by wr_omega) = if extIsTree G D ev then 1 else 2 := by
      have h1 := congrArg (fun l => l[ev]?) hek_tk
      rw [List.getElem?_take_of_lt hev_lt,
        List.getElem?_eq_getElem (by wr_omega : ev < ek.length),
        List.getElem?_eq_getElem (by rw [length_extKindList]; exact hev_lt), Option.some.injEq] at h1
      simpa [extKindList] using h1
    have hact_l := hinv.act_len; have hbseq_l := hinv.bseq_len; have hbslot_l := hinv.bslot_len
    sep_step -- e := mem[outExtE + k]
    rw [hoee_k]
    sep_step -- v := mem[extDst + e]
    rw [hed_ev]
    sep_step -- if mem[extKind + e] == 1
    · -- Tree edge: `extIsTree G D ev = true`
      have hev_t : extIsTree G D ev = true := by
        rw [hek_ev] at hcond; cases h : extIsTree G D ev <;> simp [h] at hcond ⊢
      have hdst_lt : extDst G D ev < G.n := hev_props.2.1
      have hsucc_d : extDepth G D (extDst G D ev) = extDepth G D u + 1 := by
        have := extTree_depth_succ hG hn0 hev_lt hev_t; rwa [hev_src] at this
      have hmeas_lt : G.n + 1 - extDepth G D (extDst G D ev) < N := by
        have := extDepth_lt (D := D) hG hn0 hu; wr_omega
      have hact_child_ok : ActChildOk D (st.act.set u ev) (extDst G D ev) := by
        intro a ha hanc_av hne_av
        rcases Relation.ReflTransGen.cases_tail hanc_av with rfl | ⟨p_a, hanc_ap, hpar_pv⟩
        · exact absurd rfl hne_av
        · have hpu : p_a = u := by
            have hpar_uv : IsParent (extParentEdge G D) (extSrc G D) u (extDst G D ev) :=
              ⟨ev, extTree_parent hG hn0 hev_lt hev_t, hev_src⟩
            exact isParent_unique hpar_pv hpar_uv
          subst p_a
          by_cases hau : a = u
          · subst hau
            exact ⟨ev, hev_lt, hev_t, hev_src, Relation.ReflTransGen.refl, getD_set_eq' (by wr_omega)⟩
          · obtain ⟨c, hc_lt, hc_t, hc_src, hc_anc, hc_act⟩ := hact_ok a ha hanc_ap hau
            have hnot_ua : ¬ ExtAnc G D u a := fun hua =>
              hau (extAnc_antisymm (D := D) hG hn0 ha hu hanc_ap hua)
            have hpres := hinv.act_pres a ha hnot_ua
            refine ⟨c, hc_lt, hc_t, hc_src,
              Relation.ReflTransGen.tail hc_anc ⟨ev, extTree_parent hG hn0 hev_lt hev_t, hev_src⟩, ?_⟩
            rw [getD_set_ne' hau, hpres, hc_act]
      have hbp_le_child :
          bpos + (backPrefix D side u r).length +
            (backOrder G D (outSorted D) side (extDst G D ev)).length ≤ G.m := by
        simp only [hev_t, ↓reduceIte] at hbp_le_bo'; wr_omega
      sep_step -- mem[actChild + u] := e
      have hact_set_l : (st.act.set u ev).length = G.n := by simp [hact_l]
      sep_step from ⟨G, D, side, oee, ed, ek, st.act.set u ev, st.bseq, st.bslot,
          extDst G D ev, bpos + (backPrefix D side u r).length⟩ -- bpos := self(...)
      have hbpos_next : bpos_1 = bpos + (backPrefix D side u (k + 1 - start (outExt G D (outSorted D) side) u)).length := by
        rw [hbp_step]; simp only [hev_t, ↓reduceIte, List.length_append]; wr_omega
      subst bpos_1
      wr_set st' : CollectState := ⟨act', bseq', bslot', ev, extDst G D ev, st.c, st.s⟩
      have hfold' :
          Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
          Assn.list extDstA ed * Assn.list extKind ek * Assn.list sideA (sideList G.m side) *
          Assn.list actChild act' * Assn.list backSeq bseq' * Assn.list backSlot bslot' =
          collectMem outExtOff outExtE extDstA extKind sideA actChild backSeq backSlot D side oee ed ek st' := rfl
      have hnext_inv : CollectInv D side act0 bseq0 bslot0 u bpos (k + 1) st' := by
        refine ⟨by wr_omega, by wr_omega, by assumption, ?_, by assumption, ?_, by assumption, ?_, ?_⟩
        · intro a ha hnot_ua
          have hnot_va : ¬ ExtAnc G D (extDst G D ev) a := fun hva =>
            hnot_ua (Relation.ReflTransGen.head ⟨ev, extTree_parent hG hn0 hev_lt hev_t, hev_src⟩ hva)
          have hne_au : a ≠ u := fun h => hnot_ua (h ▸ Relation.ReflTransGen.refl)
          have hp1 : act'.getD a 0 = (st.act.set u ev).getD a 0 :=
            ‹∀ a < G.n, ¬ ExtAnc G D (extDst G D ev) a → act'.getD a 0 = (st.act.set u ev).getD a 0› a ha hnot_va
          rw [hp1, getD_set_ne' hne_au, hinv.act_pres a ha hnot_ua]
        · dsimp only [st']
          have htk_child : bseq'.take (bpos + (backPrefix D side u r).length +
              (backOrder G D (outSorted D) side (extDst G D ev)).length) =
              st.bseq.take (bpos + (backPrefix D side u r).length) ++
                backOrder G D (outSorted D) side (extDst G D ev) := by assumption
          rw [hbp_step]; simp only [hev_t, ↓reduceIte, List.length_append]
          rw [← Nat.add_assoc, htk_child, hinv.bseq_ok, List.append_assoc]
        · intro b hb
          dsimp only [st']
          rw [hbp_step] at hb; simp only [hev_t, ↓reduceIte, List.mem_append] at hb
          rcases hb with hb_prev | hb_new
          · by_cases hb_in : b ∈ backOrder G D (outSorted D) side (extDst G D ev)
            · exact ‹∀ b ∈ backOrder G D (outSorted D) side (extDst G D ev), bslot'.getD b 0 = canonBackSlot G D side b› b hb_in
            · have hb_lt : b < G.m := by
                have hmem_bo : b ∈ backOrder G D (outSorted D) side u := by
                  rw [hbo_unfold]
                  exact ((List.take_sublist _ _).flatMap _).subset hb_prev
                exact ((backOrder_spec hout hG hn0 _ u hu rfl).2 b |>.mp hmem_bo).1
              rw [‹∀ b < G.m, b ∉ backOrder G D (outSorted D) side (extDst G D ev) → bslot'.getD b 0 = st.bslot.getD b 0› b hb_lt hb_in]
              exact hinv.bslot_ok b hb_prev
          · exact ‹∀ b ∈ backOrder G D (outSorted D) side (extDst G D ev), bslot'.getD b 0 = canonBackSlot G D side b› b hb_new
        · intro b hb hnot
          dsimp only [st']
          rw [hbp_step] at hnot; simp only [hev_t, ↓reduceIte, List.mem_append, not_or] at hnot
          rw [‹∀ b < G.m, b ∉ backOrder G D (outSorted D) side (extDst G D ev) → bslot'.getD b 0 = st.bslot.getD b 0› b hb hnot.2]
          exact hinv.bslot_pres b hb hnot.1
      sep_apply hfold'
      sep_step -- skip
      rw [show k + 1 - start (outExt G D (outSorted D) side) u = r + 1 by wr_omega]
      rw [hrem_step]; simp only [hev_t, ↓reduceIte]; wr_omega
    · -- Back edge: `extIsTree G D ev = false`, so `ev < G.m`, `D.isTree ev = false`, `extDst ev = D.edgeDst ev`
      have hev_f : extIsTree G D ev = false := by
        rw [hek_ev] at hcond; cases h : extIsTree G D ev <;> simp [h] at hcond ⊢
      have hev_m : ev < G.m := by
        by_contra hge; simp [extIsTree, hge] at hev_f
      have hev_bt : D.isTree ev = false := by simpa [extIsTree, hev_m] using hev_f
      have hev_dsrc : D.edgeSrc ev = u := by simpa [Planarity.extSrc, hev_m] using hev_src
      have hev_ddst : extDst G D ev = D.edgeDst ev := by simp [Planarity.extDst, hev_m]
      have hdst_lt : D.edgeDst ev < G.n := (D.edge_lt hG hev_m).2.1
      have hne_du : D.edgeDst ev ≠ u := by rw [← hev_dsrc]; exact (D.edge_lt hG hev_m).2.2.symm
      have hanc_du : ExtAnc G D (D.edgeDst ev) u :=
        hev_dsrc ▸ extAnc_of_anc hG (D.edge_lt hG hev_m).1 (D.back_anc ev hev_m hev_bt)
      have hnot_ud : ¬ ExtAnc G D u (D.edgeDst ev) := fun hud =>
        hne_du (extAnc_antisymm (D := D) hG hn0 hdst_lt hu hanc_du hud)
      obtain ⟨cv, hcv_lt, hcv_t, hcv_src, hcv_anc, hcv_act0⟩ := hact_ok (D.edgeDst ev) hdst_lt hanc_du hne_du
      have hcv_eq : parentChildOfBack G D ev = cv :=
        parentChildOfBack_eq hG D hn0 hev_m hev_bt hcv_lt hcv_t hcv_src (hev_dsrc.symm ▸ hcv_anc)
      have hact_v : st.act[extDst G D ev]'(by rw [hact_l, hev_ddst]; exact hdst_lt) = cv := by
        rw [← List.getD_eq_getElem _ 0 (by rw [hact_l, hev_ddst]; exact hdst_lt), hev_ddst,
          hinv.act_pres _ hdst_lt hnot_ud, hcv_act0]
      have hside_ev : (sideList G.m side)[ev]'(by simp [sideList]; exact hev_m) = (side ev).toNat := by
        simp [sideList]
      have hslot_val : cv + cv + (1 - (side ev).toNat) = canonBackSlot G D side ev := by
        unfold canonBackSlot; rw [hcv_eq]; wr_omega
      have hpos_lt_m : bpos + (backPrefix D side u r).length < G.m := by
        simp only [hev_f, Bool.false_eq_true, ↓reduceIte] at hbp_le_bo'; wr_omega
      sep_step -- c := mem[actChild + v]
      rw [hact_v] at *; try subst c
      sep_step -- s := mem[side + e]
      rw [hside_ev] at *; try subst s
      sep_step -- mem[backSlot + e] := c + c + (1 - s)
      sep_step -- mem[backSeq + bpos] := e
      sep_step -- bpos := bpos + 1
      subst bpos_1
      wr_set st' : CollectState :=
        ⟨st.act, st.bseq.set (bpos + (backPrefix D side u r).length) ev,
          st.bslot.set ev (cv + cv + (1 - (side ev).toNat)), ev, extDst G D ev, cv, (side ev).toNat⟩
      have hfold' :
          Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
          Assn.list extDstA ed * Assn.list extKind ek * Assn.list sideA (sideList G.m side) *
          Assn.list actChild st.act *
          Assn.list backSeq (st.bseq.set (bpos + (backPrefix D side u r).length) ev) *
          Assn.list backSlot (st.bslot.set ev (cv + cv + (1 - (side ev).toNat))) =
          collectMem outExtOff outExtE extDstA extKind sideA actChild backSeq backSlot D side oee ed ek st' := rfl
      have hnext_inv : CollectInv D side act0 bseq0 bslot0 u bpos (k + 1) st' := by
        refine ⟨by wr_omega, by wr_omega, hact_l, hinv.act_pres, by simp [st', hbseq_l], ?_,
          by simp [st', hbslot_l], ?_, ?_⟩
        · dsimp only [st']
          rw [hbp_step]; simp only [hev_f, Bool.false_eq_true, ↓reduceIte, List.length_append,
            List.length_singleton]
          rw [← Nat.add_assoc, ← List.append_assoc]
          exact take_set_append_singleton (by wr_omega) hinv.bseq_ok
        · intro b hb
          dsimp only [st']
          rw [hbp_step] at hb; simp only [hev_f, Bool.false_eq_true, ↓reduceIte, List.mem_append,
            List.mem_singleton] at hb
          by_cases hbe : b = ev
          · subst hbe; rw [getD_set_eq' (by wr_omega), hslot_val]
          · rcases hb with hb_prev | rfl
            · rw [getD_set_ne' hbe]; exact hinv.bslot_ok b hb_prev
            · exact absurd rfl hbe
        · intro b hb hnot
          dsimp only [st']
          rw [hbp_step] at hnot; simp only [hev_f, Bool.false_eq_true, ↓reduceIte, List.mem_append,
            List.mem_singleton, not_or] at hnot
          rw [getD_set_ne' hnot.2]; exact hinv.bslot_pres b hb hnot.1
      sep_apply hfold'
      rw [show bpos + (backPrefix D side u r).length + 1 =
          bpos + (backPrefix D side u (k + 1 - start (outExt G D (outSorted D) side) u)).length by
        rw [hbp_step]; simp only [hev_f, Bool.false_eq_true, ↓reduceIte, List.length_append,
          List.length_singleton]; wr_omega]
      sep_step -- skip
      rw [show k + 1 - start (outExt G D (outSorted D) side) u = r + 1 by wr_omega]
      rw [hrem_step]; simp only [hev_f, Bool.false_eq_true, ↓reduceIte]; wr_omega
  · -- Post loop (`k = start (outExt ...) (u + 1)`): `backPrefix = backOrder u`!
    have hunf : collectMem outExtOff outExtE extDstA extKind sideA actChild backSeq backSlot D side oee ed ek st =
        Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
        Assn.list extDstA ed * Assn.list extKind ek * Assn.list sideA (sideList G.m side) *
        Assn.list actChild st.act * Assn.list backSeq st.bseq * Assn.list backSlot st.bslot := rfl
    sep_apply hunf
    have hbp_end : backPrefix D side u
        (start (outExt G D (outSorted D) side) (u + 1) - start (outExt G D (outSorted D) side) u) =
        backOrder G D (outSorted D) side u := by
      unfold backPrefix
      rw [start_succ, Nat.add_sub_cancel_left, List.take_length, ← hbo_unfold]
    have hact_l := hinv.act_len; have hact_p := hinv.act_pres
    have hbseq_l := hinv.bseq_len; have hbseq_o := hinv.bseq_ok
    have hbslot_l := hinv.bslot_len; have hbslot_o := hinv.bslot_ok; have hbslot_p := hinv.bslot_pres
    rw [hbp_end] at hbseq_o hbslot_o hbslot_p ⊢
    sep_run
  · -- Initial credit check
    have hwork_split : subExtWork G D side u =
        1 + (outExt G D (outSorted D) side u).length + remCollectSub D side u 0 := by
      rw [hwork_unfold]
      unfold remCollectSub; rw [List.drop_zero]
      have h1 : ∀ l : List ℕ,
          (l.map fun e => 1 + if extIsTree G D e then subExtWork G D side (extDst G D e) else 0).sum =
          l.length + (l.map fun e => if extIsTree G D e then subExtWork G D side (extDst G D e) else 0).sum := by
        intro l; induction l with | nil => simp | cons a t iht => simp [iht]; wr_omega
      rw [h1]; wr_omega
    have hdeg_eq : start (outExt G D (outSorted D) side) (u + 1) -
        start (outExt G D (outSorted D) side) u = (outExt G D (outSorted D) side u).length := by
      rw [start_succ, Nat.add_sub_cancel_left]
    rw [Nat.sub_self, hwork_split]
    push_cast; wr_omega
  · simp [backPrefix]

/-! ## 3. `emitEdgeRot`, `emitVertexRot`, and `emitRotSystem` -/

/-- Emits `edgeRot G D (outSorted D) side e` at `pRot[rpos ..]` and returns the updated `rpos`. -/
wram_def emitEdgeRot (extKind, inOff, inE, pRot, e, rpos) {
  if mem[extKind + e] == 1 {
    loR := mem[inOff + e + e]
    hiR := mem[inOff + e + e + 1]
    for j in loR .. hiR {
      b := mem[inE + j]
      mem[pRot + rpos] := b + b + 1
      rpos := rpos + 1
    }
    mem[pRot + rpos] := e + e
    rpos := rpos + 1
    loL := mem[inOff + e + e + 1]
    hiL := mem[inOff + e + e + 2]
    for j in loL .. hiL {
      b := mem[inE + j]
      mem[pRot + rpos] := b + b + 1
      rpos := rpos + 1
    }
    return rpos
  } else {
    mem[pRot + rpos] := e + e
    rpos := rpos + 1
    return rpos
  }
}

/-- Specification of `emitEdgeRot`. -/
def emitEdgeRotSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × (ℕ → Bool) × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun ⟨G, D, side, ek, ks, rotBuf, e, rpos⟩ args =>
    ⨆ (extKind : ℕ) (inOff : ℕ) (inE : ℕ) (pRot : ℕ),
      ⌜args = [extKind, inOff, inE, pRot, e, rpos] ∧
        G.IsSimple ∧ 0 < G.n ∧ e < extM G D ∧
        ek.length = G.n + G.m ∧ ek.take (extM G D) = extKindList D ∧
        ks.length = G.m ∧
        (∀ b ∈ backOrder G D (outSorted D) side (primaryRoot G D),
          ks.getD b 0 = canonBackSlot G D side b) ∧
        rotBuf.length = 2 * extM G D ∧
        rpos + (edgeRot G D (outSorted D) side e).length ≤ 2 * extM G D ∧
        2 * (G.n + G.m) + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list extKind ek *
      Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list pRot rotBuf
  post := fun ⟨G, D, side, ek, ks, rotBuf, e, rpos⟩ args res =>
    ⨆ (extKind : ℕ) (inOff : ℕ) (inE : ℕ) (pRot : ℕ) (rotBuf' : List ℕ),
      ⌜args = [extKind, inOff, inE, pRot, e, rpos] ∧
        res = rpos + (edgeRot G D (outSorted D) side e).length ∧
        rotBuf'.length = 2 * extM G D ∧
        rotBuf'.take res = rotBuf.take rpos ++ edgeRot G D (outSorted D) side e⌝ *
      Assn.list extKind ek *
      Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list pRot rotBuf'

set_option maxHeartbeats 800000 in
theorem emitEdgeRot_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitEdgeRot) :
    Meets w p f ((emitEdgeRotSpec w).withCost fun x _ =>
      60 * (edgeRot x.1 x.2.1 (outSorted x.2.1) x.2.2.1 x.2.2.2.2.2.2.1).length + 60) := by
  sep_enter ⟨G, D, side, ek, ks, rotBuf, e, rpos⟩
    with hG hn0 he_lt hek hek_tk hks_len hks_ok hrot_len hrpos_le hnmfit hw
  have hout := outSorted_isOutSorted hG D
  have hpr := primaryRoot_spec (D := D) hG hn0
  wr_set bo := backOrder G D (outSorted D) side (primaryRoot G D)
  wr_set K := 2 * extM G D
  have hkeys : ∀ b ∈ bo.reverse, ks.getD b 0 < K := by
    intro b hb
    have hb' : b ∈ bo := List.mem_reverse.mp hb
    have hsp := ((backOrder_spec hout hG hn0 _ _ hpr.1 rfl).2 b).mp hb'
    rw [hks_ok b hb']; exact canonBackSlot_lt hG D side hn0 hsp.1 hsp.2.1
  have hbt_len : (btargets bo.reverse ks K).length = bo.length := by
    simpa using (btargets_perm hkeys).length_eq
  have hbo_len : bo.length ≤ G.m := backOrder_length_le hG D side hn0 hpr.1
  have hem_lt : extM G D < G.n + G.m := by
    have := extraRoots_length_lt (D := D) hG hn0; unfold extM; wr_omega
  have hek_e : ek[e]'(by wr_omega) = if extIsTree G D e then 1 else 2 := by
    have h1 := congrArg (fun l => l[e]?) hek_tk
    rw [List.getElem?_take_of_lt he_lt, List.getElem?_eq_getElem (by wr_omega : e < ek.length),
      List.getElem?_eq_getElem (by rw [length_extKindList]; exact he_lt), Option.some.injEq] at h1
    simpa [extKindList] using h1
  sep_step -- if mem[extKind + e] == 1
  · -- Tree edge: `extIsTree G D e = true`
    have he_t : extIsTree G D e = true := by
      rw [hek_e] at hcond; cases h : extIsTree G D e <;> simp [h] at hcond ⊢
    have her_eq : edgeRot G D (outSorted D) side e =
        inR G D (outSorted D) side e ++ [2 * e] ++ inL G D (outSorted D) side e := by
      unfold edgeRot; simp [he_t, outDart_eq]
    have hinR_eq := bucket_backOrder_eq_inR hG D side hn0 hks_ok he_lt he_t
    have hinL_eq := bucket_backOrder_eq_inL hG D side hn0 hks_ok he_lt he_t
    wr_set bR := bucket bo.reverse ks (2 * e)
    wr_set bL := bucket bo.reverse ks (2 * e + 1)
    have hlen_R : (inR G D (outSorted D) side e).length = bR.length := by rw [← hinR_eq]; simp
    have hlen_L : (inL G D (outSorted D) side e).length = bL.length := by rw [← hinL_eq]; simp
    have hlen_er : (edgeRot G D (outSorted D) side e).length = bR.length + 1 + bL.length := by
      rw [her_eq]; simp [hlen_R, hlen_L]; wr_omega
    have hoff_len : (boffsets bo.reverse ks K).length = K + 1 := length_offsets K _
    have hloR_val : (boffsets bo.reverse ks K)[2 * e]'(by wr_omega) = start (bucket bo.reverse ks) (2 * e) := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
    have hhiR_val : (boffsets bo.reverse ks K)[2 * e + 1]'(by wr_omega) = start (bucket bo.reverse ks) (2 * e + 1) := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
    have hhiL_val : (boffsets bo.reverse ks K)[2 * e + 2]'(by wr_omega) = start (bucket bo.reverse ks) (2 * e + 2) := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD _ (by wr_omega)
    have hsR_succ : start (bucket bo.reverse ks) (2 * e + 1) = start (bucket bo.reverse ks) (2 * e) + bR.length :=
      start_succ _ _
    have hsL_succ : start (bucket bo.reverse ks) (2 * e + 2) = start (bucket bo.reverse ks) (2 * e + 1) + bL.length :=
      start_succ _ _
    have hsL_le_bo : start (bucket bo.reverse ks) (2 * e + 2) ≤ bo.length := by
      have h1 := start_mono (bucket bo.reverse ks) (show 2 * e + 2 ≤ K by wr_omega)
      have h2 : start (bucket bo.reverse ks) K = bo.length := by rw [← length_targets, ← btargets, hbt_len]
      wr_omega
    sep_step -- loR := mem[inOff + e + e]
    have hloR_eq : loR = start (bucket bo.reverse ks) (2 * e) := by
      rw [hloR]; simpa [show e + e = 2 * e by wr_omega] using hloR_val
    subst hloR_eq
    sep_step -- hiR := mem[inOff + e + e + 1]
    have hhiR_eq : hiR = start (bucket bo.reverse ks) (2 * e + 1) := by
      rw [hhiR]; simpa [show e + e + 1 = 2 * e + 1 by wr_omega] using hhiR_val
    subst hhiR_eq
    -- Loop 1: emit `inR e`
    sep_for
      (fun j (q : List ℕ × ℕ) =>
        let r := j - start (bucket bo.reverse ks) (2 * e)
        ⟨[extKind, inOff, inE, pRot, e, rpos + r,
            start (bucket bo.reverse ks) (2 * e), start (bucket bo.reverse ks) (2 * e + 1),
            j, q.2, 0, 0],
          start (bucket bo.reverse ks) (2 * e) ≤ j ∧ j ≤ start (bucket bo.reverse ks) (2 * e + 1) ∧
            q.1.length = 2 * extM G D ∧
            q.1.take (rpos + r) = rotBuf.take rpos ++ (bR.take r).map (fun b => 2 * b + 1),
          45 * (start (bucket bo.reverse ks) (2 * e + 1) - j) + 60 * bL.length + 70,
          [Assn.list extKind ek, Assn.list inOff (boffsets bo.reverse ks K),
            Assn.list inE (btargets bo.reverse ks K), Assn.list pRot q.1]⟩)
      with ⟨buf1, b1⟩
    · wr_set r := j - start (bucket bo.reverse ks) (2 * e)
      have hr_lt : r < bR.length := by wr_omega
      have hb_lt_m : bR[r]'hr_lt < G.m := by
        have hmem_bR : bR[r]'hr_lt ∈ bo := List.mem_reverse.mp (List.mem_filter.mp (List.getElem_mem hr_lt)).1
        exact ((backOrder_spec hout hG hn0 _ _ hpr.1 rfl).2 _ |>.mp hmem_bR).1
      have hb_get : (btargets bo.reverse ks K)[j]'(by rw [hbt_len]; wr_omega) = bR[r]'hr_lt := by
        rw [← List.getD_eq_getElem _ 0 (by rw [hbt_len]; wr_omega),
          ← List.getD_eq_getElem _ 0 hr_lt, show j = start (bucket bo.reverse ks) (2 * e) + r by wr_omega]
        exact targets_getD (by wr_omega) hr_lt
      have hbuf1_tk : (buf1.set (rpos + r) (bR[r]'hr_lt + bR[r]'hr_lt + 1)).take (rpos + (j + 1 - start (bucket bo.reverse ks) (2 * e))) =
          rotBuf.take rpos ++ (bR.take (j + 1 - start (bucket bo.reverse ks) (2 * e))).map (fun b => 2 * b + 1) := by
        rw [show j + 1 - start (bucket bo.reverse ks) (2 * e) = r + 1 by wr_omega,
          show rpos + (r + 1) = (rpos + r) + 1 by wr_omega,
          show bR[r]'hr_lt + bR[r]'hr_lt + 1 = 2 * bR[r]'hr_lt + 1 by wr_omega]
        conv_rhs =>
          rw [List.take_add_one, List.getElem?_eq_getElem hr_lt, Option.toList_some,
            List.map_append, List.map_singleton, ← List.append_assoc]
        exact take_set_append_singleton (by wr_omega) hinv_3
      sep_step -- b := mem[inE + j]
      rw [hb_get] at hb; subst b
      sep_step -- mem[pRot + rpos] := b + b + 1
      sep_step -- rpos := rpos + 1
    · -- Post Loop 1: emit `outDart e = 2 * e`
      have hsubR : start (bucket bo.reverse ks) (2 * e + 1) - start (bucket bo.reverse ks) (2 * e) = bR.length := by wr_omega
      rw [hsubR] at hinv_3 ⊢
      rw [List.take_length] at hinv_3
      sep_step -- mem[pRot + rpos] := e + e
      sep_step -- rpos := rpos + 1
      subst rpos_1
      sep_step -- loL := mem[inOff + e + e + 1]
      have hloL_eq : loL = start (bucket bo.reverse ks) (2 * e + 1) := by
        rw [hloL]; simpa [show e + e + 1 = 2 * e + 1 by wr_omega] using hhiR_val
      subst hloL_eq
      sep_step -- hiL := mem[inOff + e + e + 2]
      have hhiL_eq : hiL = start (bucket bo.reverse ks) (2 * e + 2) := by
        rw [hhiL]; simpa [show e + e + 2 = 2 * e + 2 by wr_omega] using hhiL_val
      subst hhiL_eq
      wr_set bufM := buf1.set (rpos + bR.length) (e + e)
      have hbufM_len : bufM.length = 2 * extM G D := by simp [bufM, hinv_2]
      have hbufM_tk : bufM.take (rpos + bR.length + 1) =
          rotBuf.take rpos ++ bR.map (fun b => 2 * b + 1) ++ [2 * e] := by
        simpa [bufM, show e + e = 2 * e by wr_omega] using take_set_append_singleton (by wr_omega) hinv_3
      -- Loop 2: emit `inL e`
      sep_for
        (fun j (q : List ℕ × ℕ) =>
          let r := j - start (bucket bo.reverse ks) (2 * e + 1)
          ⟨[extKind, inOff, inE, pRot, e, rpos + bR.length + 1 + r,
              start (bucket bo.reverse ks) (2 * e), start (bucket bo.reverse ks) (2 * e + 1),
              j, q.2,
              start (bucket bo.reverse ks) (2 * e + 1), start (bucket bo.reverse ks) (2 * e + 2)],
            start (bucket bo.reverse ks) (2 * e + 1) ≤ j ∧ j ≤ start (bucket bo.reverse ks) (2 * e + 2) ∧
              q.1.length = 2 * extM G D ∧
              q.1.take (rpos + bR.length + 1 + r) =
                rotBuf.take rpos ++ bR.map (fun b => 2 * b + 1) ++ [2 * e] ++
                  (bL.take r).map (fun b => 2 * b + 1),
            45 * (start (bucket bo.reverse ks) (2 * e + 2) - j) + 12,
            [Assn.list extKind ek, Assn.list inOff (boffsets bo.reverse ks K),
              Assn.list inE (btargets bo.reverse ks K), Assn.list pRot q.1]⟩)
        with ⟨buf2, b2⟩
      · wr_set r := j - start (bucket bo.reverse ks) (2 * e + 1)
        have hr_lt : r < bL.length := by wr_omega
        have hb_lt_m : bL[r]'hr_lt < G.m := by
          have hmem_bL : bL[r]'hr_lt ∈ bo := List.mem_reverse.mp (List.mem_filter.mp (List.getElem_mem hr_lt)).1
          exact ((backOrder_spec hout hG hn0 _ _ hpr.1 rfl).2 _ |>.mp hmem_bL).1
        have hb_get : (btargets bo.reverse ks K)[j]'(by rw [hbt_len]; wr_omega) = bL[r]'hr_lt := by
          rw [← List.getD_eq_getElem _ 0 (by rw [hbt_len]; wr_omega),
            ← List.getD_eq_getElem _ 0 hr_lt, show j = start (bucket bo.reverse ks) (2 * e + 1) + r by wr_omega]
          exact targets_getD (by wr_omega) hr_lt
        have hbuf2_tk : (buf2.set (rpos + bR.length + 1 + r) (bL[r]'hr_lt + bL[r]'hr_lt + 1)).take
              (rpos + bR.length + 1 + (j + 1 - start (bucket bo.reverse ks) (2 * e + 1))) =
            rotBuf.take rpos ++ bR.map (fun b => 2 * b + 1) ++ [2 * e] ++
              (bL.take (j + 1 - start (bucket bo.reverse ks) (2 * e + 1))).map (fun b => 2 * b + 1) := by
          rw [show j + 1 - start (bucket bo.reverse ks) (2 * e + 1) = r + 1 by wr_omega,
            show rpos + bR.length + 1 + (r + 1) = (rpos + bR.length + 1 + r) + 1 by wr_omega,
            show bL[r]'hr_lt + bL[r]'hr_lt + 1 = 2 * bL[r]'hr_lt + 1 by wr_omega]
          conv_rhs =>
            rw [List.take_add_one, List.getElem?_eq_getElem hr_lt, Option.toList_some,
              List.map_append, List.map_singleton, ← List.append_assoc]
          exact take_set_append_singleton (by wr_omega) hinv_4_3
        sep_step -- b := mem[inE + j]
        rw [hb_get] at hb; subst b
        sep_step -- mem[pRot + rpos] := b + b + 1
        sep_step -- rpos := rpos + 1
      · -- Post Loop 2: return `rpos`
        have hsubL : start (bucket bo.reverse ks) (2 * e + 2) - start (bucket bo.reverse ks) (2 * e + 1) = bL.length := by wr_omega
        rw [hsubL] at hinv_4_3 ⊢
        rw [List.take_length] at hinv_4_3
        have hrpos_eq : rpos + bR.length + 1 + bL.length = rpos + (edgeRot G D (outSorted D) side e).length := by wr_omega
        have htk_final : buf2.take (rpos + (edgeRot G D (outSorted D) side e).length) =
            rotBuf.take rpos ++ edgeRot G D (outSorted D) side e := by
          rw [← hrpos_eq, hinv_4_3, her_eq, hinR_eq, hinL_eq]
          simp [List.append_assoc]
        rw [hrpos_eq]
        sep_run
  · -- Back edge: `extIsTree G D e = false`
    have he_f : extIsTree G D e = false := by
      rw [hek_e] at hcond; cases h : extIsTree G D e <;> simp [h] at hcond ⊢
    have her_eq : edgeRot G D (outSorted D) side e = [2 * e] := by
      unfold edgeRot; simp [he_f, outDart_eq]
    have hlen_er : (edgeRot G D (outSorted D) side e).length = 1 := by rw [her_eq]; rfl
    have htk_final : (rotBuf.set rpos (e + e)).take (rpos + (edgeRot G D (outSorted D) side e).length) =
        rotBuf.take rpos ++ edgeRot G D (outSorted D) side e := by
      rw [hlen_er, her_eq, show e + e = 2 * e by wr_omega]
      exact take_set_append_singleton (by wr_omega) rfl
    sep_step -- mem[pRot + rpos] := e + e
    sep_step -- rpos := rpos + 1
    rw [show rpos + 1 = rpos + (edgeRot G D (outSorted D) side e).length by wr_omega]
    sep_run

/-- Helper: emits `(outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side)`
at `pRot[rpos ..]` and returns the updated `rpos`. -/
wram_def emitVertexEdges (emitEdgeP : ℕ)
    (extKind, outExtOff, outExtE, inOff, inE, pRot, u, rpos) {
  lo := mem[outExtOff + u]
  hi := mem[outExtOff + u + 1]
  for k in lo .. hi {
    e := mem[outExtE + k]
    rpos := emitEdgeP(extKind, inOff, inE, pRot, e, rpos)
    skip
  }
  return rpos
}

/-- Specification of `emitVertexEdges`. -/
def emitVertexEdgesSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × (ℕ → Bool) × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun ⟨G, D, side, oee, ek, ks, rotBuf, u, rpos⟩ args =>
    ⨆ (extKind : ℕ) (outExtOff : ℕ) (outExtE : ℕ) (inOff : ℕ) (inE : ℕ) (pRot : ℕ),
      ⌜args = [extKind, outExtOff, outExtE, inOff, inE, pRot, u, rpos] ∧
        G.IsSimple ∧ 0 < G.n ∧ u < G.n ∧
        oee.length = G.n + G.m ∧ oee.take (extM G D) = outExtEdges D side ∧
        ek.length = G.n + G.m ∧ ek.take (extM G D) = extKindList D ∧
        ks.length = G.m ∧
        (∀ b ∈ backOrder G D (outSorted D) side (primaryRoot G D),
          ks.getD b 0 = canonBackSlot G D side b) ∧
        rotBuf.length = 2 * extM G D ∧
        rpos + ((outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side)).length ≤
          2 * extM G D ∧
        2 * (G.n + G.m) + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list extKind ek *
      Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
      Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list pRot rotBuf
  post := fun ⟨G, D, side, oee, ek, ks, rotBuf, u, rpos⟩ args res =>
    ⨆ (extKind : ℕ) (outExtOff : ℕ) (outExtE : ℕ) (inOff : ℕ) (inE : ℕ) (pRot : ℕ)
      (rotBuf' : List ℕ),
      ⌜args = [extKind, outExtOff, outExtE, inOff, inE, pRot, u, rpos] ∧
        res = rpos + ((outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side)).length ∧
        rotBuf'.length = 2 * extM G D ∧
        rotBuf'.take res = rotBuf.take rpos ++
          (outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side)⌝ *
      Assn.list extKind ek *
      Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
      Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list pRot rotBuf'

noncomputable def emitVertRemLen {G : Graph} (D : DfsForest G) (side : ℕ → Bool)
    (u r : ℕ) : ℕ :=
  (((outExt G D (outSorted D) side u).drop r).flatMap (edgeRot G D (outSorted D) side)).length

private theorem edgeRot_length_pos {G : Graph} (D : DfsForest G) (side : ℕ → Bool) (e : ℕ) :
    1 ≤ (edgeRot G D (outSorted D) side e).length := by
  unfold edgeRot; split_ifs <;> simp <;> wr_omega

private theorem emitVertRemLen_ge_drop {G : Graph} (D : DfsForest G) (side : ℕ → Bool)
    (u r : ℕ) :
    ((outExt G D (outSorted D) side u).drop r).length ≤ emitVertRemLen D side u r := by
  unfold emitVertRemLen
  generalize (outExt G D (outSorted D) side u).drop r = l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := edgeRot_length_pos D side a; wr_omega

set_option maxHeartbeats 900000 in
theorem emitVertexEdges_meets {w : ℕ} {p : Program} {f emitEdgeP : ℕ}
    (hp : p.procs[f]? = some (emitVertexEdges emitEdgeP))
    (hedge : Meets w p emitEdgeP ((emitEdgeRotSpec w).withCost fun x _ =>
      60 * (edgeRot x.1 x.2.1 (outSorted x.2.1) x.2.2.1 x.2.2.2.2.2.2.1).length + 60)) :
    Meets w p f ((emitVertexEdgesSpec w).withCost fun x _ =>
      155 * ((outExt x.1 x.2.1 (outSorted x.2.1) x.2.2.1 x.2.2.2.2.2.2.2.1).flatMap
        (edgeRot x.1 x.2.1 (outSorted x.2.1) x.2.2.1)).length + 50) := by
  sep_enter ⟨G, D, side, oee, ek, ks, rotBuf, u, rpos⟩
    with hG hn0 hu hoee hoee_tk hek hek_tk hks_len hks_ok hrot_len hrpos_le hnmfit hw
  have hout := outSorted_isOutSorted hG D
  have hstart_n := start_outExt_n hG D side hn0
  have hem_lt : extM G D < G.n + G.m := by
    have := extraRoots_length_lt (D := D) hG hn0; unfold extM; wr_omega
  have hlo_le_hi : start (outExt G D (outSorted D) side) u ≤ start (outExt G D (outSorted D) side) (u + 1) := by
    rw [start_succ]; wr_omega
  have hhi_le_em : start (outExt G D (outSorted D) side) (u + 1) ≤ extM G D := by
    rw [← hstart_n]; exact start_mono _ (by wr_omega)
  sep_step -- lo := mem[outExtOff + u]
  sep_step -- hi := mem[outExtOff + u + 1]
  have hlo_eq : lo = start (outExt G D (outSorted D) side) u := by
    rw [hlo]; exact outExtOffsets_getElem D side (by wr_omega)
  have hhi_eq : hi = start (outExt G D (outSorted D) side) (u + 1) := by
    rw [hhi]; exact outExtOffsets_getElem D side (by wr_omega)
  rw [hlo_eq, hhi_eq]
  sep_for
    (fun k (q : List ℕ × ℕ) =>
      let r := k - start (outExt G D (outSorted D) side) u
      let seg := ((outExt G D (outSorted D) side u).take r).flatMap (edgeRot G D (outSorted D) side)
      ⟨[extKind, outExtOff, outExtE, inOff, inE, pRot, u, rpos + seg.length,
          start (outExt G D (outSorted D) side) u, start (outExt G D (outSorted D) side) (u + 1),
          k, q.2],
        start (outExt G D (outSorted D) side) u ≤ k ∧ k ≤ start (outExt G D (outSorted D) side) (u + 1) ∧
          q.1.length = 2 * extM G D ∧
          q.1.take (rpos + seg.length) = rotBuf.take rpos ++ seg,
        145 * emitVertRemLen D side u r + 15,
        [Assn.list extKind ek, Assn.list outExtOff (outExtOffsets D side), Assn.list outExtE oee,
          Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)),
          Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)),
          Assn.list pRot q.1]⟩)
    with ⟨bufc, ec⟩
  · wr_set r := k - start (outExt G D (outSorted D) side) u
    have hr_lt : r < (outExt G D (outSorted D) side u).length := by rw [start_succ] at hhi_1; wr_omega
    wr_set ev := (outExt G D (outSorted D) side u)[r]'hr_lt
    have hev_mem : ev ∈ outExt G D (outSorted D) side u := List.getElem_mem hr_lt
    obtain ⟨hev_lt, _⟩ := (outExt_mem_iff hout hG hn0 hu ev).mp hev_mem
    have hseg_step :
        ((outExt G D (outSorted D) side u).take (k + 1 - start (outExt G D (outSorted D) side) u)).flatMap
          (edgeRot G D (outSorted D) side) =
        ((outExt G D (outSorted D) side u).take r).flatMap (edgeRot G D (outSorted D) side) ++
          edgeRot G D (outSorted D) side ev := by
      rw [show k + 1 - start (outExt G D (outSorted D) side) u = r + 1 by wr_omega,
        List.take_add_one, List.getElem?_eq_getElem hr_lt, Option.toList_some, List.flatMap_append]
      simp [ev]
    have hrem_step : emitVertRemLen D side u r =
        (edgeRot G D (outSorted D) side ev).length + emitVertRemLen D side u (r + 1) := by
      unfold emitVertRemLen
      rw [List.drop_eq_getElem_cons hr_lt, List.flatMap_cons, List.length_append]
    have hseg_le :
        rpos +
          (((outExt G D (outSorted D) side u).take r).flatMap (edgeRot G D (outSorted D) side)).length +
          (edgeRot G D (outSorted D) side ev).length ≤ 2 * extM G D := by
      have h1 : (((outExt G D (outSorted D) side u).take (r + 1)).flatMap (edgeRot G D (outSorted D) side)).length ≤
          ((outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side)).length :=
        ((List.take_sublist _ _).flatMap _).length_le
      have h2 := hseg_step
      rw [show k + 1 - start (outExt G D (outSorted D) side) u = r + 1 by wr_omega] at h2
      have h3 := congrArg List.length h2; rw [List.length_append] at h3; wr_omega
    have hk_lt_em : k < extM G D := by wr_omega
    have hoee_k : oee[k]'(by wr_omega) = ev := by
      have h1 := congrArg (fun l => l[k]?) hoee_tk
      rw [List.getElem?_take_of_lt hk_lt_em, List.getElem?_eq_getElem (by wr_omega : k < oee.length),
        List.getElem?_eq_getElem (by rw [length_outExtEdges hG D side hn0]; exact hk_lt_em),
        Option.some.injEq] at h1
      rw [h1]
      simpa [show start (outExt G D (outSorted D) side) u + r = k by wr_omega] using
        outExtEdges_getElem hG D side hn0 hu hr_lt
    sep_step -- e := mem[outExtE + k]
    rw [hoee_k]
    sep_step from ⟨G, D, side, ek, ks, bufc, ev,
        rpos + (((outExt G D (outSorted D) side u).take r).flatMap (edgeRot G D (outSorted D) side)).length⟩
    have hrpos_next : rpos_1 = rpos +
        (((outExt G D (outSorted D) side u).take (k + 1 - start (outExt G D (outSorted D) side) u)).flatMap
          (edgeRot G D (outSorted D) side)).length := by
      rw [hseg_step, List.length_append]; wr_omega
    subst rpos_1
    have hbuf_tk_next : rotBuf'.take (rpos +
        (((outExt G D (outSorted D) side u).take (k + 1 - start (outExt G D (outSorted D) side) u)).flatMap
          (edgeRot G D (outSorted D) side)).length) =
        rotBuf.take rpos ++
          ((outExt G D (outSorted D) side u).take (k + 1 - start (outExt G D (outSorted D) side) u)).flatMap
            (edgeRot G D (outSorted D) side) := by
      rw [hseg_step, List.length_append, ← Nat.add_assoc, ← List.append_assoc]
      have htk : rotBuf'.take (rpos +
          (((outExt G D (outSorted D) side u).take r).flatMap (edgeRot G D (outSorted D) side)).length +
          (edgeRot G D (outSorted D) side ev).length) =
          bufc.take (rpos +
            (((outExt G D (outSorted D) side u).take r).flatMap (edgeRot G D (outSorted D) side)).length) ++
            edgeRot G D (outSorted D) side ev := by assumption
      rw [htk, hinv_3]
    sep_step -- skip
    rw [show k + 1 - start (outExt G D (outSorted D) side) u = r + 1 by wr_omega, hrem_step]
    have := edgeRot_length_pos D side ev; wr_omega
  · -- Post loop
    have hsub : start (outExt G D (outSorted D) side) (u + 1) - start (outExt G D (outSorted D) side) u =
        (outExt G D (outSorted D) side u).length := by rw [start_succ, Nat.add_sub_cancel_left]
    rw [hsub, List.take_length] at hinv_3 ⊢
    sep_run
  · -- Initial credit check
    have hdeg_le : start (outExt G D (outSorted D) side) (u + 1) -
        start (outExt G D (outSorted D) side) u ≤ emitVertRemLen D side u 0 := by
      rw [start_succ, Nat.add_sub_cancel_left]
      simpa using emitVertRemLen_ge_drop D side u 0
    have hrem0 : emitVertRemLen D side u 0 =
        ((outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side)).length := by
      simp [emitVertRemLen]
    rw [Nat.sub_self, hrem0]; push_cast; wr_omega

/-- Emits `rotAt G D (outSorted D) side u` at `pRot[rpos ..]` and returns the updated `rpos`. -/
wram_def emitVertexRot (emitEdgesP : ℕ)
    (extPe, extKind, outExtOff, outExtE, inOff, inE, pRot, u, extM, rpos) {
  p := mem[extPe + u]
  if p < extM {
    mem[pRot + rpos] := p + p + 1
    rpos := rpos + 1
    rpos := emitEdgesP(extKind, outExtOff, outExtE, inOff, inE, pRot, u, rpos)
    return rpos
  } else {
    rpos := emitEdgesP(extKind, outExtOff, outExtE, inOff, inE, pRot, u, rpos)
    return rpos
  }
}

/-- Specification of `emitVertexRot`. -/
def emitVertexRotSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × (ℕ → Bool) × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun ⟨G, D, side, oee, ek, ks, rotBuf, u, rpos⟩ args =>
    ⨆ (extPe : ℕ) (extKind : ℕ) (outExtOff : ℕ) (outExtE : ℕ) (inOff : ℕ) (inE : ℕ) (pRot : ℕ),
      ⌜args = [extPe, extKind, outExtOff, outExtE, inOff, inE, pRot, u, extM G D, rpos] ∧
        G.IsSimple ∧ 0 < G.n ∧ u < G.n ∧
        oee.length = G.n + G.m ∧ oee.take (extM G D) = outExtEdges D side ∧
        ek.length = G.n + G.m ∧ ek.take (extM G D) = extKindList D ∧
        ks.length = G.m ∧
        (∀ b ∈ backOrder G D (outSorted D) side (primaryRoot G D),
          ks.getD b 0 = canonBackSlot G D side b) ∧
        rotBuf.length = 2 * extM G D ∧
        rpos + (rotAt G D (outSorted D) side u).length ≤ 2 * extM G D ∧
        2 * (G.n + G.m) + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list extPe (extParentEdgeList D) * Assn.list extKind ek *
      Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
      Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list pRot rotBuf
  post := fun ⟨G, D, side, oee, ek, ks, rotBuf, u, rpos⟩ args res =>
    ⨆ (extPe : ℕ) (extKind : ℕ) (outExtOff : ℕ) (outExtE : ℕ) (inOff : ℕ) (inE : ℕ) (pRot : ℕ)
      (rotBuf' : List ℕ),
      ⌜args = [extPe, extKind, outExtOff, outExtE, inOff, inE, pRot, u, extM G D, rpos] ∧
        res = rpos + (rotAt G D (outSorted D) side u).length ∧
        rotBuf'.length = 2 * extM G D ∧
        rotBuf'.take res = rotBuf.take rpos ++ rotAt G D (outSorted D) side u⌝ *
      Assn.list extPe (extParentEdgeList D) * Assn.list extKind ek *
      Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
      Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list pRot rotBuf'

theorem emitVertexRot_meets {w : ℕ} {p : Program} {f emitEdgesP : ℕ}
    (hp : p.procs[f]? = some (emitVertexRot emitEdgesP))
    (hedges : Meets w p emitEdgesP ((emitVertexEdgesSpec w).withCost fun x _ =>
      155 * ((outExt x.1 x.2.1 (outSorted x.2.1) x.2.2.1 x.2.2.2.2.2.2.2.1).flatMap
        (edgeRot x.1 x.2.1 (outSorted x.2.1) x.2.2.1)).length + 50)) :
    Meets w p f ((emitVertexRotSpec w).withCost fun x _ =>
      160 * (rotAt x.1 x.2.1 (outSorted x.2.1) x.2.2.1 x.2.2.2.2.2.2.2.1).length + 80) := by
  sep_enter ⟨G, D, side, oee, ek, ks, rotBuf, u, rpos⟩
    with hG hn0 hu hoee hoee_tk hek hek_tk hks_len hks_ok hrot_len hrpos_le hnmfit hw
  have hpar_spec := extParentEdge_spec (D := D) hG hn0 hu
  sep_step -- p := mem[extPe + u]
  have hp_eq : p_1 = (extParentEdge G D u).getD (extM G D) := by
    simpa [extParentEdgeList] using hp_1
  sep_step -- if p < extM
  · cases hpe_u : extParentEdge G D u with
    | none => rw [hpe_u] at hp_eq; simp at hp_eq; wr_omega
    | some pe_u =>
      rw [hpe_u] at hp_eq hpar_spec; simp only [Option.getD_some] at hp_eq
      have hrot_eq : rotAt G D (outSorted D) side u =
          [2 * pe_u + 1] ++ (outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side) := by
        unfold rotAt; simp [hpe_u, inDart_eq]
      have hrot_l : (rotAt G D (outSorted D) side u).length =
          1 + ((outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side)).length := by
        rw [hrot_eq]; simp; wr_omega
      -- incremented rotation position fits in a word
      have hrpos1 : rpos + 1 < 2 ^ w := by
        have hex := extraRoots_length_lt (D := D) hG hn0
        have hem : extM G D = G.m + (extraRoots G D).length := rfl
        wr_omega
      sep_step -- mem[pRot + rpos] := p + p + 1
      sep_step -- rpos := rpos + 1
      sep_step from ⟨G, D, side, oee, ek, ks, rotBuf.set rpos (p_1 + p_1 + 1), u, rpos + 1⟩
      have hres_eq : rpos_1 = rpos + (rotAt G D (outSorted D) side u).length := by wr_omega
      have htk_end : rotBuf'.take (rpos + (rotAt G D (outSorted D) side u).length) =
          rotBuf.take rpos ++ rotAt G D (outSorted D) side u := by
        have h1 : rotBuf'.take (rpos + 1 + ((outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side)).length) =
            (rotBuf.set rpos (p_1 + p_1 + 1)).take (rpos + 1) ++
              (outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side) := by
          assumption
        have h2 : (rotBuf.set rpos (p_1 + p_1 + 1)).take (rpos + 1) = rotBuf.take rpos ++ [2 * pe_u + 1] := by
          rw [show p_1 + p_1 + 1 = 2 * pe_u + 1 by wr_omega]
          exact take_set_append_singleton (by wr_omega) rfl
        rw [hrot_l, show rpos + (1 + ((outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side)).length) =
            rpos + 1 + ((outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side)).length by wr_omega,
          h1, h2, hrot_eq, List.append_assoc]
      rw [hres_eq]
      sep_run
  · cases hpe_u : extParentEdge G D u with
    | some pe_u =>
      rw [hpe_u] at hp_eq hpar_spec; simp only [Option.getD_some] at hp_eq; wr_omega
    | none =>
      have hrot_eq : rotAt G D (outSorted D) side u =
          (outExt G D (outSorted D) side u).flatMap (edgeRot G D (outSorted D) side) := by
        unfold rotAt; simp [hpe_u]
      rw [hrot_eq] at hrpos_le
      sep_step from ⟨G, D, side, oee, ek, ks, rotBuf, u, rpos⟩
      rw [← hrot_eq] at *
      sep_run

/-- Emits the complete `RotationSystem` `buildRotSystem G D (outSorted D) side` into
`Assn.free h (7 * (n + m + 2))`. -/
wram_def emitRotSystem (emitVertP : ℕ)
    (extPe, extSrc, extDst, extKind, outExtOff, outExtE, inOff, inE, n, m, extM, h) {
  pEnds := h + 6
  pOrig := pEnds + extM + extM
  pOff := pOrig + extM
  pRot := pOff + n + 1
  mem[h] := n
  mem[h + 1] := extM
  mem[h + 2] := pEnds
  mem[h + 3] := pOrig
  mem[h + 4] := pOff
  mem[h + 5] := pRot
  for e in 0 .. extM {
    mem[pEnds + e + e] := mem[extSrc + e]
    mem[pEnds + e + e + 1] := mem[extDst + e]
    if e < m {
      mem[pOrig + e] := 1
    } else {
      mem[pOrig + e] := 0
    }
  }
  rpos := 0
  for u in 0 .. n {
    mem[pOff + u] := rpos
    rpos := emitVertP(extPe, extKind, outExtOff, outExtE, inOff, inE, pRot, u, extM, rpos)
    skip
  }
  mem[pOff + n] := rpos
  return 0
}

/-- Specification of `emitRotSystem`. -/
def emitRotSystemSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × (ℕ → Bool) × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨G, D, side, oee, es, ed, ek, ks⟩ args =>
    ⨆ (extPe : ℕ) (extSrc : ℕ) (extDst : ℕ) (extKind : ℕ) (outExtOff : ℕ) (outExtE : ℕ)
      (inOff : ℕ) (inE : ℕ) (h : ℕ),
      ⌜args = [extPe, extSrc, extDst, extKind, outExtOff, outExtE, inOff, inE,
          G.n, G.m, extM G D, h] ∧
        G.IsSimple ∧ 2 ≤ G.n ∧ D.IsLRPartition side ∧ LowptUniform D side ∧
        oee.length = G.n + G.m ∧ oee.take (extM G D) = outExtEdges D side ∧
        es.length = G.n + G.m ∧ es.take (extM G D) = extSrcList D ∧
        ed.length = G.n + G.m ∧ ed.take (extM G D) = extDstList D ∧
        ek.length = G.n + G.m ∧ ek.take (extM G D) = extKindList D ∧
        ks.length = G.m ∧
        (∀ b ∈ backOrder G D (outSorted D) side (primaryRoot G D),
          ks.getD b 0 = canonBackSlot G D side b) ∧
        h + 7 * (G.n + G.m + 2) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list extPe (extParentEdgeList D) *
      Assn.list extSrc es * Assn.list extDst ed * Assn.list extKind ek *
      Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
      Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.free h (7 * (G.n + G.m + 2))
  post := fun ⟨G, D, side, oee, es, ed, ek, ks⟩ args res =>
    ⨆ (extPe : ℕ) (extSrc : ℕ) (extDst : ℕ) (extKind : ℕ) (outExtOff : ℕ) (outExtE : ℕ)
      (inOff : ℕ) (inE : ℕ) (h : ℕ),
      ⌜args = [extPe, extSrc, extDst, extKind, outExtOff, outExtE, inOff, inE,
          G.n, G.m, extM G D, h] ∧ res = 0⌝ *
      Assn.list extPe (extParentEdgeList D) *
      Assn.list extSrc es * Assn.list extDst ed * Assn.list extKind ek *
      Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
      Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
      rotSystem h (buildRotSystem G D (outSorted D) side)

structure EmitRotLoopState where
  offBuf : List ℕ
  rotBuf : List ℕ

def emitRotLoopMem {G : Graph} (extPe extSrc extDst extKind outExtOff outExtE inOff inE
    h pEnds pOrig pOff pRot : ℕ) (D : DfsForest G) (side : ℕ → Bool)
    (oee es ed ek ks : List ℕ) (st : EmitRotLoopState) : Assn :=
  Assn.list extPe (extParentEdgeList D) *
  Assn.list extSrc es * Assn.list extDst ed * Assn.list extKind ek *
  Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
  Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
  Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * extM G D)) *
  Assn.list h [G.n, extM G D, pEnds, pOrig, pOff, pRot] *
  Assn.list pEnds (edgeCells (extEnds G D)) *
  Assn.list pOrig ((extIsOrig G D).map Bool.toNat) *
  Assn.list pOff st.offBuf * Assn.list pRot st.rotBuf

set_option maxHeartbeats 1200000 in
theorem emitRotSystem_meets {w : ℕ} {p : Program} {f emitVertP : ℕ}
    (hp : p.procs[f]? = some (emitRotSystem emitVertP))
    (hvert : Meets w p emitVertP ((emitVertexRotSpec w).withCost fun x _ =>
      160 * (rotAt x.1 x.2.1 (outSorted x.2.1) x.2.2.1 x.2.2.2.2.2.2.2.1).length + 80)) :
    Meets w p f ((emitRotSystemSpec w).withCost fun x _ => 650 * x.1.n + 500 * x.1.m + 250) := by
  sep_enter ⟨G, D, side, oee, es, ed, ek, ks⟩
    with hG hn hlr hunif hoee hoee_tk hes hes_tk hed hed_tk hek hek_tk hks_len hks_ok hhfit hw
  have hn0 : 0 < G.n := by wr_omega
  have hex_lt := extraRoots_length_lt (D := D) hG hn0
  have hem_lt : extM G D < G.n + G.m := by unfold extM; wr_omega
  have hfields := buildRotSystem_fields hG D side hn hlr hunif
  obtain ⟨hRn, hRm, hRends, hRorig, hRoff, hRflat, hRstart⟩ := hfields
  -- Carve `Assn.free h (7 * (G.n + G.m + 2))` into the 5 regions + unused tail
  wr_set em := extM G D
  wr_set pEndsA := h + 6
  wr_set pOrigA := pEndsA + 2 * em
  wr_set pOffA := pOrigA + em
  wr_set pRotA := pOffA + (G.n + 1)
  wr_set remSz := 7 * (G.n + G.m + 2) - (6 + 2 * em + em + (G.n + 1) + 2 * em)
  have hsz_eq : 7 * (G.n + G.m + 2) = 6 + (2 * em + (em + ((G.n + 1) + (2 * em + remSz)))) := by
    wr_omega
  have hsplit_free :
      Assn.free h (7 * (G.n + G.m + 2)) =
      Assn.list h (List.replicate 6 0) *
      Assn.list pEndsA (List.replicate (2 * em) 0) *
      Assn.list pOrigA (List.replicate em 0) *
      Assn.list pOffA (List.replicate (G.n + 1) 0) *
      Assn.list pRotA (List.replicate (2 * em) 0) *
      Assn.free (pRotA + 2 * em) remSz := by
    rw [hsz_eq, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add]
    simp only [pEndsA, pOrigA, pOffA, pRotA, mul_assoc]
  sep_apply hsplit_free
  -- Step header initialization
  sep_step -- pEnds := h + 6
  sep_step -- pOrig := pEnds + extM + extM
  sep_step -- pOff := pOrig + extM
  sep_step -- pRot := pOff + n + 1
  have hpOrig_eq : pOrig = pOrigA := by simp only [pOrigA, pEndsA]; wr_omega
  have hpRot_eq : pRot = pRotA := by simp only [pRotA, pOffA]; wr_omega
  rw [hpOrig_eq, hpRot_eq] at *
  change _ at *
  rw [show pOrigA + em = pOffA from rfl] at *
  sep_step -- mem[h] := n
  sep_step -- mem[h + 1] := extM
  sep_step -- mem[h + 2] := pEnds
  sep_step -- mem[h + 3] := pOrig
  sep_step -- mem[h + 4] := pOff
  sep_step -- mem[h + 5] := pRot
  -- Loop 1: fill `pEnds` and `pOrig` for `e in 0 .. em`
  have hlen_ec : (edgeCells (extEnds G D)).length = 2 * em := by
    rw [length_edgeCells, length_extEnds]
  have hlen_eo : ((extIsOrig G D).map Bool.toNat).length = em := by
    rw [List.length_map, length_extIsOrig]
  sep_for
    (fun e =>
      ⟨[extPe, extSrc, extDst, extKind, outExtOff, outExtE, inOff, inE,
          G.n, G.m, em, h, pEndsA, pOrigA, pOffA, pRotA, e, 0, 0],
        e ≤ em,
        45 * (em - e) + 380 * em + 160 * G.n + 80,
        [Assn.list extPe (extParentEdgeList D), Assn.list extSrc es, Assn.list extDst ed,
          Assn.list extKind ek, Assn.list outExtOff (outExtOffsets D side), Assn.list outExtE oee,
          Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * em)),
          Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * em)),
          Assn.list h [G.n, em, pEndsA, pOrigA, pOffA, pRotA],
          Assn.list pEndsA ((edgeCells (extEnds G D)).take (2 * e) ++ (List.replicate (2 * em) 0).drop (2 * e)),
          Assn.list pOrigA (((extIsOrig G D).map Bool.toNat).take e ++ (List.replicate em 0).drop e),
          Assn.list pOffA (List.replicate (G.n + 1) 0),
          Assn.list pRotA (List.replicate (2 * em) 0),
          Assn.free (pRotA + 2 * em) remSz]⟩)
  · have hes_e : es[e]'(by wr_omega) = Planarity.extSrc G D e := by
      have h1 := congrArg (fun l => l[e]?) hes_tk
      rw [List.getElem?_take_of_lt hhi, List.getElem?_eq_getElem (by wr_omega : e < es.length),
        List.getElem?_eq_getElem (by rw [length_extSrcList]; exact hhi), Option.some.injEq] at h1
      simpa [extSrcList] using h1
    have hed_e : ed[e]'(by wr_omega) = Planarity.extDst G D e := by
      have h1 := congrArg (fun l => l[e]?) hed_tk
      rw [List.getElem?_take_of_lt hhi, List.getElem?_eq_getElem (by wr_omega : e < ed.length),
        List.getElem?_eq_getElem (by rw [length_extDstList]; exact hhi), Option.some.injEq] at h1
      simpa [extDstList] using h1
    have hlen_po : (((extIsOrig G D).map Bool.toNat).take e ++ (List.replicate em 0).drop e).length = em := by
      simp [hlen_eo]; wr_omega
    have hlen_pe : ((edgeCells (extEnds G D)).take (2 * e) ++ (List.replicate (2 * em) 0).drop (2 * e)).length = 2 * em := by
      simp [hlen_ec]; wr_omega
    have hec_step :
        (((edgeCells (extEnds G D)).take (2 * e) ++ (List.replicate (2 * em) 0).drop (2 * e)).set
          (e + e) (es[e]'(by wr_omega))).set (e + e + 1) (ed[e]'(by wr_omega)) =
        (edgeCells (extEnds G D)).take (2 * (e + 1)) ++ (List.replicate (2 * em) 0).drop (2 * (e + 1)) := by
      rw [hes_e, hed_e]
      have h1 : (edgeCells (extEnds G D)).take (2 * e) ++ (List.replicate (2 * em) 0).drop (2 * e) =
          (edgeCells (extEnds G D)).take (2 * e) ++ [0, 0] ++ (List.replicate (2 * em) 0).drop (2 * (e + 1)) := by
        rw [List.append_assoc]; congr 1
        rw [List.drop_replicate, List.drop_replicate,
          show 2 * em - 2 * e = 2 + (2 * em - 2 * (e + 1)) by wr_omega, List.replicate_add]
        rfl
      rw [h1, show e + e = 2 * e by wr_omega]
      have htk_l : ((edgeCells (extEnds G D)).take (2 * e)).length = 2 * e := by
        rw [List.length_take, hlen_ec]; wr_omega
      rw [List.append_assoc, List.set_append_right _ _ (by wr_omega),
        show 2 * e - ((edgeCells (extEnds G D)).take (2 * e)).length = 0 by wr_omega]
      simp only [List.cons_append, List.nil_append, List.set_cons_zero]
      rw [List.set_append_right _ _ (by wr_omega),
        show 2 * e + 1 - ((edgeCells (extEnds G D)).take (2 * e)).length = 1 by wr_omega]
      simp only [List.set_cons_succ, List.set_cons_zero]
      rw [edgeCells_extEnds_take_succ G D hhi, List.append_assoc]
      rfl
    have heo_step : ∀ v, (v = if e < G.m then 1 else 0) →
        (((extIsOrig G D).map Bool.toNat).take e ++ (List.replicate em 0).drop e).set e v =
        ((extIsOrig G D).map Bool.toNat).take (e + 1) ++ (List.replicate em 0).drop (e + 1) := by
      intro v hv
      refine set_take_append_drop (by rw [hlen_eo]; exact hhi) (by rw [hlen_eo, List.length_replicate]) ?_
      rw [extIsOrig_getElem G D hhi]; exact hv.symm
    sep_run
    · exact heo_step 1 (by simp [hcond])
    · exact heo_step 0 (by simp [show ¬ e < G.m by wr_omega])
  · -- Post Loop 1: `pEnds = edgeCells (extEnds G D)`, `pOrig = (extIsOrig G D).map Bool.toNat`
    have hec_full : (edgeCells (extEnds G D)).take (2 * em) ++ (List.replicate (2 * em) 0).drop (2 * em) =
        edgeCells (extEnds G D) := by
      rw [← hlen_ec, List.take_length, hlen_ec, show (List.replicate (2 * em) 0).drop (2 * em) = [] by simp,
        List.append_nil]
    have heo_full : ((extIsOrig G D).map Bool.toNat).take em ++ (List.replicate em 0).drop em =
        (extIsOrig G D).map Bool.toNat := by
      rw [← hlen_eo, List.take_length, hlen_eo, show (List.replicate em 0).drop em = [] by simp,
        List.append_nil]
    rw [hec_full, heo_full]
    sep_step -- rpos := 0
    wr_set lst0 : EmitRotLoopState := ⟨List.replicate (G.n + 1) 0, List.replicate (2 * em) 0⟩
    have hlst0_1 : lst0.offBuf.length = G.n + 1 := by simp [lst0]
    have hlst0_2 : lst0.rotBuf.length = 2 * em := by simp [lst0]
    have hfold_l0 :
        Assn.list extPe (extParentEdgeList D) *
        Assn.list extSrc es * Assn.list extDst ed * Assn.list extKind ek *
        Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
        Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * em)) *
        Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * em)) *
        Assn.list h [G.n, em, pEndsA, pOrigA, pOffA, pRotA] *
        Assn.list pEndsA (edgeCells (extEnds G D)) *
        Assn.list pOrigA ((extIsOrig G D).map Bool.toNat) *
        Assn.list pOffA (List.replicate (G.n + 1) 0) *
        Assn.list pRotA (List.replicate (2 * em) 0) =
        emitRotLoopMem extPe extSrc extDst extKind outExtOff outExtE inOff inE
          h pEndsA pOrigA pOffA pRotA D side oee es ed ek ks lst0 := rfl
    sep_apply hfold_l0
    -- Loop 2: emit vertex rotations `u in 0 .. G.n`
    sep_for
      (fun u (lst : EmitRotLoopState) =>
        ⟨[extPe, extSrc, extDst, extKind, outExtOff, outExtE, inOff, inE,
            G.n, G.m, em, h, pEndsA, pOrigA, pOffA, pRotA, em,
            start (rotAt G D (outSorted D) side) u, u],
          u ≤ G.n ∧ lst.offBuf.length = G.n + 1 ∧ lst.rotBuf.length = 2 * em ∧
            lst.offBuf.take u = (offsets G.n (rotAt G D (outSorted D) side)).take u ∧
            lst.rotBuf.take (start (rotAt G D (outSorted D) side) u) =
              targets u (rotAt G D (outSorted D) side),
          180 * (2 * em - start (rotAt G D (outSorted D) side) u) + 120 * (G.n - u) + 30,
          [emitRotLoopMem extPe extSrc extDst extKind outExtOff outExtE inOff inE
              h pEndsA pOrigA pOffA pRotA D side oee es ed ek ks lst,
            Assn.free (pRotA + 2 * em) remSz]⟩)
      with lst
    · have hunf :
          emitRotLoopMem extPe extSrc extDst extKind outExtOff outExtE inOff inE
              h pEndsA pOrigA pOffA pRotA D side oee es ed ek ks lst =
          Assn.list extPe (extParentEdgeList D) *
          Assn.list extSrc es * Assn.list extDst ed * Assn.list extKind ek *
          Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
          Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * em)) *
          Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * em)) *
          Assn.list h [G.n, em, pEndsA, pOrigA, pOffA, pRotA] *
          Assn.list pEndsA (edgeCells (extEnds G D)) *
          Assn.list pOrigA ((extIsOrig G D).map Bool.toNat) *
          Assn.list pOffA lst.offBuf * Assn.list pRotA lst.rotBuf := rfl
      sep_apply hunf
      have hsu_succ : start (rotAt G D (outSorted D) side) (u + 1) =
          start (rotAt G D (outSorted D) side) u + (rotAt G D (outSorted D) side u).length :=
        start_succ _ _
      have hsu_le : start (rotAt G D (outSorted D) side) (u + 1) ≤ 2 * em := by
        rw [← hRstart]; exact start_mono _ (by wr_omega)
      sep_step -- mem[pOff + u] := rpos
      sep_step from ⟨G, D, side, oee, ek, ks, lst.rotBuf, u, start (rotAt G D (outSorted D) side) u⟩
      have hrpos_eq : rpos = start (rotAt G D (outSorted D) side) (u + 1) := by wr_omega
      subst rpos
      wr_set lst' : EmitRotLoopState := ⟨lst.offBuf.set u (start (rotAt G D (outSorted D) side) u), rotBuf'⟩
      have hfold' :
          Assn.list extPe (extParentEdgeList D) *
          Assn.list extSrc es * Assn.list extDst ed * Assn.list extKind ek *
          Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
          Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * em)) *
          Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * em)) *
          Assn.list h [G.n, em, pEndsA, pOrigA, pOffA, pRotA] *
          Assn.list pEndsA (edgeCells (extEnds G D)) *
          Assn.list pOrigA ((extIsOrig G D).map Bool.toNat) *
          Assn.list pOffA (lst.offBuf.set u (start (rotAt G D (outSorted D) side) u)) *
          Assn.list pRotA rotBuf' =
          emitRotLoopMem extPe extSrc extDst extKind outExtOff outExtE inOff inE
            h pEndsA pOrigA pOffA pRotA D side oee es ed ek ks lst' := rfl
      have hoff_len' : lst'.offBuf.length = G.n + 1 := by simp [lst', hinv_1_1]
      have hoff_tk' : lst'.offBuf.take (u + 1) = (offsets G.n (rotAt G D (outSorted D) side)).take (u + 1) := by
        dsimp only [lst']
        rw [take_set_append_singleton (by wr_omega) hinv_1_3, List.take_add_one,
          List.getElem?_eq_getElem (by rw [length_offsets]; wr_omega), Option.toList_some]
        rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega), offsets_getD _ (by wr_omega)]
      have hrot_tk' : lst'.rotBuf.take (start (rotAt G D (outSorted D) side) (u + 1)) =
          targets (u + 1) (rotAt G D (outSorted D) side) := by
        dsimp only [lst']
        have htk : rotBuf'.take (start (rotAt G D (outSorted D) side) u + (rotAt G D (outSorted D) side u).length) =
            lst.rotBuf.take (start (rotAt G D (outSorted D) side) u) ++ rotAt G D (outSorted D) side u := by
          assumption
        rw [hsu_succ, htk, hinv_1_4, targets_succ]
      sep_apply hfold'
      sep_step -- skip
    · -- Post Loop 2 (`u = G.n`): write `pOff[n] := rpos` and package `rotSystem h R`!
      have hunf :
          emitRotLoopMem extPe extSrc extDst extKind outExtOff outExtE inOff inE
              h pEndsA pOrigA pOffA pRotA D side oee es ed ek ks lst =
          Assn.list extPe (extParentEdgeList D) *
          Assn.list extSrc es * Assn.list extDst ed * Assn.list extKind ek *
          Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
          Assn.list inOff (boffsets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * em)) *
          Assn.list inE (btargets (backOrder G D (outSorted D) side (primaryRoot G D)).reverse ks (2 * em)) *
          Assn.list h [G.n, em, pEndsA, pOrigA, pOffA, pRotA] *
          Assn.list pEndsA (edgeCells (extEnds G D)) *
          Assn.list pOrigA ((extIsOrig G D).map Bool.toNat) *
          Assn.list pOffA lst.offBuf * Assn.list pRotA lst.rotBuf := rfl
      sep_apply hunf
      rw [hRstart] at hinv_1_4 ⊢
      sep_step -- mem[pOff + n] := rpos
      have hoff_full : lst.offBuf.set G.n (2 * em) = (buildRotSystem G D (outSorted D) side).rotOffsets := by
        rw [hRoff]
        have htk := take_set_append_singleton (by wr_omega) hinv_1_3 (x := 2 * em)
        have hlen_l : (lst.offBuf.set G.n (2 * em)).length = G.n + 1 := by simp [hinv_1_1]
        rw [← hlen_l, List.take_length] at htk
        rw [htk]
        conv_rhs => rw [← List.take_length (l := offsets G.n (rotAt G D (outSorted D) side))]
        rw [length_offsets, List.take_add_one,
          List.getElem?_eq_getElem (by rw [length_offsets]; wr_omega), Option.toList_some,
          ← List.getD_eq_getElem _ 0 (by rw [length_offsets]; wr_omega), offsets_getD _ le_rfl, hRstart]
      have hrot_full : lst.rotBuf = (buildRotSystem G D (outSorted D) side).rot.flatten := by
        rw [hRflat, ← hinv_1_4, ← hinv_1_2, List.take_length]
      rw [hoff_full, hrot_full]
      sep_step -- return 0
      unfold rotSystem
      rw [hRn, hRm, hRends, hRorig]
      sep_entail

/-! ## 4. Top-level `embedPrepProc`, `embedFinishProc`, `embedProc`, and `embedMod` -/

/-- Part A of `embedProc`: computes witnesses, extended spanning tree, and `outExt` CSR arrays,
returning `nr = (dfsRoots G D).length` and dropping the now-dead input/witness arrays. -/
wram_def embedPrepProc (compWitP buildExtP buildOutP : ℕ)
    (ht, pe, esrc, edst, ekind, lp1, lp2, outOff, outE, post, side,
     lp1E, lp2E, roots, extPe, extSrc, extDst, extKind, outExtOff, outExtE, n, m) {
  r := compWitP(pe, ekind, lp1, lp2, outOff, outE, post, lp1E, lp2E, n, m)
  nr := buildExtP(pe, esrc, edst, ekind, roots, extPe, extSrc, extDst, extKind, n, m)
  r0 := mem[roots]
  extra := nr - 1
  r := buildOutP(ht, lp1, lp2, lp1E, lp2E, side, outOff, outE, outExtOff, outExtE, n, m, r0, extra)
  return nr
}

def embedPrepSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × (ℕ → Bool)) where
  pre := fun ⟨G, D, side⟩ args =>
    ⨆ (ht : ℕ) (pe : ℕ) (esrc : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (lp2 : ℕ)
      (outOff : ℕ) (outE : ℕ) (post : ℕ) (sideA : ℕ)
      (lp1E : ℕ) (lp2E : ℕ) (roots : ℕ) (extPe : ℕ) (extSrc : ℕ) (extDst : ℕ) (extKind : ℕ)
      (outExtOff : ℕ) (outExtE : ℕ),
      ⌜args = [ht, pe, esrc, edst, ekind, lp1, lp2, outOff, outE, post, sideA,
          lp1E, lp2E, roots, extPe, extSrc, extDst, extKind, outExtOff, outExtE, G.n, G.m] ∧
        G.IsSimple ∧ 2 ≤ G.n ∧ D.IsLRPartition side ∧
        G.n + G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
      Assn.list esrc (edgeSrcList D) * Assn.list edst (edgeDstList D) *
      Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
      Assn.list lp2 (lowpt2List D) * Assn.list outOff (outSortedOffsets D) *
      Assn.list outE (outSortedEdges D) * Assn.list post D.postOrder *
      Assn.list sideA (sideList G.m side) *
      Assn.list lp1E (List.replicate G.m 0) * Assn.list lp2E (List.replicate G.m 0) *
      Assn.list roots (List.replicate G.n 0) * Assn.list extPe (List.replicate G.n 0) *
      Assn.list extSrc (List.replicate (G.n + G.m) 0) *
      Assn.list extDst (List.replicate (G.n + G.m) 0) *
      Assn.list extKind (List.replicate (G.n + G.m) 0) *
      Assn.list outExtOff (List.replicate (G.n + 1) 0) *
      Assn.list outExtE (List.replicate (G.n + G.m) 0)
  post := fun ⟨G, D, side⟩ args res =>
    ⨆ (ht : ℕ) (pe : ℕ) (esrc : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (lp2 : ℕ)
      (outOff : ℕ) (outE : ℕ) (post : ℕ) (sideA : ℕ)
      (lp1E : ℕ) (lp2E : ℕ) (roots : ℕ) (extPe : ℕ) (extSrc : ℕ) (extDst : ℕ) (extKind : ℕ)
      (outExtOff : ℕ) (outExtE : ℕ)
      (r1 : List ℕ) (es1 : List ℕ) (ed1 : List ℕ) (ek1 : List ℕ) (oee : List ℕ),
      ⌜args = [ht, pe, esrc, edst, ekind, lp1, lp2, outOff, outE, post, sideA,
          lp1E, lp2E, roots, extPe, extSrc, extDst, extKind, outExtOff, outExtE, G.n, G.m] ∧
        res = (dfsRoots G D).length ∧
        r1.length = G.n ∧ r1.take (dfsRoots G D).length = dfsRoots G D ∧
        es1.length = G.n + G.m ∧ es1.take (extM G D) = extSrcList D ∧
        ed1.length = G.n + G.m ∧ ed1.take (extM G D) = extDstList D ∧
        ek1.length = G.n + G.m ∧ ek1.take (extM G D) = extKindList D ∧
        oee.length = G.n + G.m ∧ oee.take (extM G D) = outExtEdges D side⌝ *
      Assn.list sideA (sideList G.m side) *
      Assn.list roots r1 * Assn.list extPe (extParentEdgeList D) *
      Assn.list extSrc es1 * Assn.list extDst ed1 * Assn.list extKind ek1 *
      Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee

set_option maxHeartbeats 800000 in
theorem embedPrepProc_meets {w : ℕ} {p : Program} {f compWitP buildExtP buildOutP : ℕ}
    (hp : p.procs[f]? = some (embedPrepProc compWitP buildExtP buildOutP))
    (hcw : Meets w p compWitP ((computeWitnessesSpec w).withCost fun x _ =>
      160 * x.1.m + 140 * x.1.n + 140))
    (hbe : Meets w p buildExtP ((buildExtTreeSpec w).withCost fun x _ =>
      160 * x.1.n + 80 * x.1.m + 180))
    (hbo : Meets w p buildOutP ((buildOutExtSpec w).withCost fun x _ =>
      400 * x.1.m + 630 * x.1.n + 200)) :
    Meets w p f ((embedPrepSpec w).withCost fun x _ => 960 * x.1.n + 660 * x.1.m + 600) := by
  sep_enter ⟨G, D, side⟩ with hG hn hlr hnmfit hw
  have hn0 : 0 < G.n := by wr_omega
  have hcons := primaryRoot_cons (D := D) hG hn0
  sep_step from ⟨G, D, List.replicate G.m 0, List.replicate G.m 0⟩
  sep_step from ⟨G, D, List.replicate G.n 0, List.replicate G.n 0,
      List.replicate (G.n + G.m) 0, List.replicate (G.n + G.m) 0, List.replicate (G.n + G.m) 0⟩
  have hr0_val : r1[0]'(by wr_omega) = primaryRoot G D := by
    have h1 := congrArg (fun l => l[0]?) ‹r1.take (dfsRoots G D).length = dfsRoots G D›
    have hpos : 0 < (dfsRoots G D).length := by rw [hcons]; simp
    rw [List.getElem?_take_of_lt hpos, List.getElem?_eq_getElem (by wr_omega : 0 < r1.length)] at h1
    simp [hcons] at h1; exact h1
  sep_step -- r0 := mem[roots]
  rw [hr0_val] at *
  try subst r0
  sep_step -- extra := nr - 1
  subst nr
  rw [show (dfsRoots G D).length - 1 = (extraRoots G D).length by rw [hcons]; simp] at *
  sep_step from ⟨G, D, side, w1, w2, List.replicate (G.n + 1) 0, List.replicate (G.n + G.m) 0⟩
  sep_run

/-- Part B of `embedProc`: collects back edges, buckets them into `(inOff, inE)`, and emits
`rotSystem h (buildRotSystem G D (outSorted D) side)`. -/
wram_def embedFinishProc (collectP revP fillP bgP emitRotP : ℕ)
    (side, roots, extPe, extSrc, extDst, extKind, outExtOff, outExtE,
     actChild, backSeq, backSlot, inOff, inPos, inE, n, m, nr, h) {
  r0 := mem[roots]
  extra := nr - 1
  extM := m + extra
  numBack := collectP(outExtOff, outExtE, extDst, extKind, side, actChild, backSeq, backSlot, r0, 0)
  r := revP(backSeq, numBack)
  r := fillP(inOff, extM + extM + 1, 0)
  r := bgP(backSeq, backSlot, inOff, inPos, inE, numBack, extM + extM)
  r := emitRotP(extPe, extSrc, extDst, extKind, outExtOff, outExtE, inOff, inE, n, m, extM, h)
  return 0
}

def embedFinishSpec (w : ℕ) :
    Spec (Sigma fun G : Graph =>
      DfsForest G × (ℕ → Bool) × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨G, D, side, r1, es1, ed1, ek1, oee⟩ args =>
    ⨆ (sideA : ℕ) (roots : ℕ) (extPe : ℕ) (extSrc : ℕ) (extDst : ℕ) (extKind : ℕ)
      (outExtOff : ℕ) (outExtE : ℕ) (actChild : ℕ) (backSeq : ℕ) (backSlot : ℕ)
      (inOff : ℕ) (inPos : ℕ) (inE : ℕ) (h : ℕ),
      ⌜args = [sideA, roots, extPe, extSrc, extDst, extKind, outExtOff, outExtE,
          actChild, backSeq, backSlot, inOff, inPos, inE, G.n, G.m, (dfsRoots G D).length, h] ∧
        G.IsSimple ∧ 2 ≤ G.n ∧ D.IsLRPartition side ∧ LowptUniform D side ∧
        r1.length = G.n ∧ r1.take (dfsRoots G D).length = dfsRoots G D ∧
        es1.length = G.n + G.m ∧ es1.take (extM G D) = extSrcList D ∧
        ed1.length = G.n + G.m ∧ ed1.take (extM G D) = extDstList D ∧
        ek1.length = G.n + G.m ∧ ek1.take (extM G D) = extKindList D ∧
        oee.length = G.n + G.m ∧ oee.take (extM G D) = outExtEdges D side ∧
        h + 7 * (G.n + G.m + 2) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list sideA (sideList G.m side) *
      Assn.list roots r1 * Assn.list extPe (extParentEdgeList D) *
      Assn.list extSrc es1 * Assn.list extDst ed1 * Assn.list extKind ek1 *
      Assn.list outExtOff (outExtOffsets D side) * Assn.list outExtE oee *
      Assn.list actChild (List.replicate G.n 0) *
      Assn.list backSeq (List.replicate G.m 0) * Assn.list backSlot (List.replicate G.m 0) *
      Assn.list inOff (List.replicate (2 * (G.n + G.m) + 1) 0) *
      Assn.list inPos (List.replicate (2 * (G.n + G.m) + 1) 0) *
      Assn.list inE (List.replicate G.m 0) *
      Assn.free h (7 * (G.n + G.m + 2))
  post := fun ⟨G, D, side, _, _, _, _, _⟩ args res =>
    ⨆ (sideA : ℕ) (roots : ℕ) (extPe : ℕ) (extSrc : ℕ) (extDst : ℕ) (extKind : ℕ)
      (outExtOff : ℕ) (outExtE : ℕ) (actChild : ℕ) (backSeq : ℕ) (backSlot : ℕ)
      (inOff : ℕ) (inPos : ℕ) (inE : ℕ) (h : ℕ),
      ⌜args = [sideA, roots, extPe, extSrc, extDst, extKind, outExtOff, outExtE,
          actChild, backSeq, backSlot, inOff, inPos, inE, G.n, G.m, (dfsRoots G D).length, h] ∧
        res = 0⌝ *
      rotSystem h (buildRotSystem G D (outSorted D) side)

set_option maxHeartbeats 800000 in
theorem embedFinishProc_meets {w : ℕ} {p : Program} {f collectP revP fillP bgP emitRotP : ℕ}
    (hp : p.procs[f]? = some (embedFinishProc collectP revP fillP bgP emitRotP))
    (hcb : Meets w p collectP ((collectBackSpec w).withCost fun x _ =>
      180 * subExtWork x.1 x.2.1 x.2.2.1 x.2.2.2.2.2.2.2.2.2.1))
    (hrev : Meets w p revP ((reverseSpec w).withCost fun xs _ => 21 * xs.length + 20))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hbg : Meets w p bgP ((bucketGroupSpec w).withCost fun x _ =>
      bucketGroupCost x.1.length x.2.2.2.2))
    (her : Meets w p emitRotP ((emitRotSystemSpec w).withCost fun x _ =>
      650 * x.1.n + 500 * x.1.m + 250)) :
    Meets w p f ((embedFinishSpec w).withCost fun x _ => 1300 * x.1.n + 1100 * x.1.m + 600) := by
  sep_enter ⟨G, D, side, r1, es1, ed1, ek1, oee⟩
    with hG hn hlr hunif hr1 hr1_tk hes1 hes1_tk hed1 hed1_tk hek1 hek1_tk hoee hoee_tk hhfit hw
  have hn0 : 0 < G.n := by wr_omega
  have hout := outSorted_isOutSorted hG D
  have hcons := primaryRoot_cons (D := D) hG hn0
  have hpr := primaryRoot_spec (D := D) hG hn0
  have hex_lt := extraRoots_length_lt (D := D) hG hn0
  have hem_lt : extM G D < G.n + G.m := by unfold extM; wr_omega
  have hwork_le := subExtWork_primaryRoot_le hG D side hn0
  have hbo_le := backOrder_length_le hG D side hn0 hpr.1
  have hr0_val : r1[0]'(by wr_omega) = primaryRoot G D := by
    have h1 := congrArg (fun l => l[0]?) hr1_tk
    have hpos : 0 < (dfsRoots G D).length := by rw [hcons]; simp
    rw [List.getElem?_take_of_lt hpos, List.getElem?_eq_getElem (by wr_omega : 0 < r1.length)] at h1
    simp [hcons] at h1; exact h1
  sep_step -- r0 := mem[roots]
  rw [hr0_val] at *
  sep_step -- extra := nr - 1
  rw [show (dfsRoots G D).length - 1 = (extraRoots G D).length by rw [hcons]; simp] at hextra
  subst extra
  sep_step -- extM := m + extra
  rw [show G.m + (extraRoots G D).length = Planarity.extM G D from rfl] at *
  have hact_root : ActChildOk D (List.replicate G.n 0) (primaryRoot G D) := by
    intro a ha hanc hne
    exfalso
    have hd := extAnc_depth_le (D := D) hG hn0 hpr.1 hanc
    have hpr_d : extDepth G D (primaryRoot G D) = 0 := by
      unfold extDepth
      have hrt : D.root (primaryRoot G D) = primaryRoot G D := by
        obtain ⟨hr_lt, _, hr_anc⟩ := D.root_spec hG hpr.1
        cases Relation.ReflTransGen.cases_tail hr_anc with
        | inl h => exact h.symm
        | inr h => obtain ⟨_, _, ⟨_, hpe', _⟩⟩ := h; rw [hpr.2.1] at hpe'; cases hpe'
      simp only [hrt, ↓reduceIte]
      have hps := D.parentEdge_spec (primaryRoot G D) hpr.1
      rw [hpr.2.1] at hps; exact hps
    exact hne (hd.2.2 (by wr_omega))
  sep_step from ⟨G, D, side, oee, ed1, ek1, List.replicate G.n 0, List.replicate G.m 0,
      List.replicate G.m 0, primaryRoot G D, 0⟩
  wr_set bo := backOrder G D (outSorted D) side (primaryRoot G D)
  have hnb_eq : numBack = bo.length := by wr_omega
  subst numBack
  have hbseq_tk : bseq'.take bo.length = bo := by
    have h1 : bseq'.take (0 + bo.length) = (List.replicate G.m 0).take 0 ++ bo := by assumption
    simpa using h1
  have hsplit_bseq : Assn.list backSeq bseq' =
      Assn.list backSeq bo * Assn.list (backSeq + bo.length) (bseq'.drop bo.length) := by
    conv_lhs => rw [← List.take_append_drop bo.length bseq', hbseq_tk]
    rw [Assn.list_append]
  have hsplit_inOff : Assn.list inOff (List.replicate (2 * (G.n + G.m) + 1) 0) =
      Assn.list inOff (List.replicate (2 * Planarity.extM G D + 1) 0) *
      Assn.list (inOff + (2 * Planarity.extM G D + 1))
        (List.replicate (2 * (G.n + G.m) + 1 - (2 * Planarity.extM G D + 1)) 0) := by
    conv_lhs =>
      rw [show 2 * (G.n + G.m) + 1 = (2 * Planarity.extM G D + 1) +
        (2 * (G.n + G.m) + 1 - (2 * Planarity.extM G D + 1)) by wr_omega]
    rw [List.replicate_add, Assn.list_append, List.length_replicate]
  have hsplit_inPos : Assn.list inPos (List.replicate (2 * (G.n + G.m) + 1) 0) =
      Assn.list inPos (List.replicate (2 * Planarity.extM G D + 1) 0) *
      Assn.list (inPos + (2 * Planarity.extM G D + 1))
        (List.replicate (2 * (G.n + G.m) + 1 - (2 * Planarity.extM G D + 1)) 0) := by
    conv_lhs =>
      rw [show 2 * (G.n + G.m) + 1 = (2 * Planarity.extM G D + 1) +
        (2 * (G.n + G.m) + 1 - (2 * Planarity.extM G D + 1)) by wr_omega]
    rw [List.replicate_add, Assn.list_append, List.length_replicate]
  have hsplit_inE : Assn.list inE (List.replicate G.m 0) =
      Assn.list inE (List.replicate bo.length 0) *
      Assn.list (inE + bo.length) (List.replicate (G.m - bo.length) 0) := by
    conv_lhs => rw [show G.m = bo.length + (G.m - bo.length) by wr_omega]
    rw [List.replicate_add, Assn.list_append, List.length_replicate]
  sep_apply hsplit_bseq
  sep_apply hsplit_inOff
  sep_apply hsplit_inPos
  sep_apply hsplit_inE
  sep_step from bo
  sep_step from (List.replicate (2 * Planarity.extM G D + 1) 0, 0)
  have hbg_keys : ∀ x ∈ bo.reverse, x < bslot'.length ∧ bslot'.getD x 0 < 2 * Planarity.extM G D := by
    intro x hx
    have hx' : x ∈ bo := List.mem_reverse.mp hx
    have hsp := ((backOrder_spec hout hG hn0 _ _ hpr.1 rfl).2 x).mp hx'
    refine ⟨by wr_omega, ?_⟩
    rw [‹∀ b ∈ bo, bslot'.getD b 0 = canonBackSlot G D side b› x hx']
    exact canonBackSlot_lt hG D side hn0 hsp.1 hsp.2.1
  sep_step from (bo.reverse, bslot', List.replicate (2 * Planarity.extM G D + 1) 0,
      List.replicate bo.length 0, 2 * Planarity.extM G D)
  sep_step from ⟨G, D, side, oee, es1, ed1, ek1, bslot'⟩
  sep_run
  simp only [bucketGroupCost, List.length_reverse, List.length_replicate]
  unfold Planarity.extM at *
  push_cast; wr_omega

/-- Complete linear-time embedding procedure (for `2 ≤ G.n` with a `LowptUniform` LR partition
`side`): builds `rotSystem h (buildRotSystem G D (outSorted D) side)` in `O(n + m + 1)` time. -/
wram_def embedProc (prepP finP : ℕ)
    (ht, pe, esrc, edst, ekind, lp1, lp2, outOff, outE, post, side,
     lp1E, lp2E, roots, extPe, extSrc, extDst, extKind,
     outExtOff, outExtE, actChild, backSeq, backSlot, inOff, inPos, inE,
     n, m, h) {
  nr := prepP(ht, pe, esrc, edst, ekind, lp1, lp2, outOff, outE, post, side,
              lp1E, lp2E, roots, extPe, extSrc, extDst, extKind, outExtOff, outExtE, n, m)
  r := finP(side, roots, extPe, extSrc, extDst, extKind, outExtOff, outExtE,
            actChild, backSeq, backSlot, inOff, inPos, inE, n, m, nr, h)
  return 0
}

/-- Specification of `embedProc`: consumes the DFS/lowpt/side arrays, scratch arrays, and output
buffer `Assn.free h (7 * (n + m + 2))`, and produces `rotSystem h (buildRotSystem G D (outSorted D) side)`. -/
def embedProcSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × (ℕ → Bool)) where
  pre := fun ⟨G, D, side⟩ args =>
    ⨆ (ht : ℕ) (pe : ℕ) (esrc : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (lp2 : ℕ)
      (outOff : ℕ) (outE : ℕ) (post : ℕ) (sideA : ℕ)
      (lp1E : ℕ) (lp2E : ℕ) (roots : ℕ) (extPe : ℕ) (extSrc : ℕ) (extDst : ℕ) (extKind : ℕ)
      (outExtOff : ℕ) (outExtE : ℕ) (actChild : ℕ) (backSeq : ℕ) (backSlot : ℕ)
      (inOff : ℕ) (inPos : ℕ) (inE : ℕ) (h : ℕ),
      ⌜args = [ht, pe, esrc, edst, ekind, lp1, lp2, outOff, outE, post, sideA,
          lp1E, lp2E, roots, extPe, extSrc, extDst, extKind,
          outExtOff, outExtE, actChild, backSeq, backSlot, inOff, inPos, inE,
          G.n, G.m, h] ∧
        G.IsSimple ∧ 2 ≤ G.n ∧ D.IsLRPartition side ∧ LowptUniform D side ∧
        h + 7 * (G.n + G.m + 2) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
      Assn.list esrc (edgeSrcList D) * Assn.list edst (edgeDstList D) *
      Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
      Assn.list lp2 (lowpt2List D) * Assn.list outOff (outSortedOffsets D) *
      Assn.list outE (outSortedEdges D) * Assn.list post D.postOrder *
      Assn.list sideA (sideList G.m side) *
      Assn.list lp1E (List.replicate G.m 0) * Assn.list lp2E (List.replicate G.m 0) *
      Assn.list roots (List.replicate G.n 0) * Assn.list extPe (List.replicate G.n 0) *
      Assn.list extSrc (List.replicate (G.n + G.m) 0) *
      Assn.list extDst (List.replicate (G.n + G.m) 0) *
      Assn.list extKind (List.replicate (G.n + G.m) 0) *
      Assn.list outExtOff (List.replicate (G.n + 1) 0) *
      Assn.list outExtE (List.replicate (G.n + G.m) 0) *
      Assn.list actChild (List.replicate G.n 0) *
      Assn.list backSeq (List.replicate G.m 0) * Assn.list backSlot (List.replicate G.m 0) *
      Assn.list inOff (List.replicate (2 * (G.n + G.m) + 1) 0) *
      Assn.list inPos (List.replicate (2 * (G.n + G.m) + 1) 0) *
      Assn.list inE (List.replicate G.m 0) *
      Assn.free h (7 * (G.n + G.m + 2))
  post := fun ⟨G, D, side⟩ args res =>
    ⨆ (ht : ℕ) (pe : ℕ) (esrc : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (lp2 : ℕ)
      (outOff : ℕ) (outE : ℕ) (post : ℕ) (sideA : ℕ)
      (lp1E : ℕ) (lp2E : ℕ) (roots : ℕ) (extPe : ℕ) (extSrc : ℕ) (extDst : ℕ) (extKind : ℕ)
      (outExtOff : ℕ) (outExtE : ℕ) (actChild : ℕ) (backSeq : ℕ) (backSlot : ℕ)
      (inOff : ℕ) (inPos : ℕ) (inE : ℕ) (h : ℕ),
      ⌜args = [ht, pe, esrc, edst, ekind, lp1, lp2, outOff, outE, post, sideA,
          lp1E, lp2E, roots, extPe, extSrc, extDst, extKind,
          outExtOff, outExtE, actChild, backSeq, backSlot, inOff, inPos, inE,
          G.n, G.m, h] ∧ res = 0⌝ *
      rotSystem h (buildRotSystem G D (outSorted D) side)

/-- Explicit linear cost of `embedProc`. -/
def embedProcCost (n m : ℕ) : ℕ := 2400 * n + 2000 * m + 1300

theorem embedProc_meets {w : ℕ} {p : Program} {f prepP finP : ℕ}
    (hp : p.procs[f]? = some (embedProc prepP finP))
    (hprep : Meets w p prepP ((embedPrepSpec w).withCost fun x _ => 960 * x.1.n + 660 * x.1.m + 600))
    (hfin : Meets w p finP ((embedFinishSpec w).withCost fun x _ => 1300 * x.1.n + 1100 * x.1.m + 600)) :
    Meets w p f ((embedProcSpec w).withCost fun x _ => embedProcCost x.1.n x.1.m) := by
  sep_enter ⟨G, D, side⟩ with hG hn hlr hunif hhfit hw
  sep_step from ⟨G, D, side⟩
  sep_step from ⟨G, D, side, r1, es1, ed1, ek1, oee⟩
  sep_run
  simp only [embedProcCost]; wr_omega

/-- Module containing all embedding-phase procedures (`embedTreeMod` + Part 2 procedures + `embedProc`). -/
def embedMod : Module String :=
  ⟨embedTreeMod.procs ++
    [("collectBack", fun idx => collectBackProc (idx "collectBack")),
     ("emitEdgeRot", fun _ => emitEdgeRot),
     ("emitVertexEdges", fun idx => emitVertexEdges (idx "emitEdgeRot")),
     ("emitVertexRot", fun idx => emitVertexRot (idx "emitVertexEdges")),
     ("emitRotSystem", fun idx => emitRotSystem (idx "emitVertexRot")),
     ("embedPrep", fun idx =>
       embedPrepProc (idx "computeWitnesses") (idx "buildExtTree") (idx "buildOutExt")),
     ("embedFinish", fun idx =>
       embedFinishProc (idx "collectBack") (idx "reverse") (idx "fill")
         (idx "bucketGroup") (idx "emitRotSystem")),
     ("embedProc", fun idx => embedProc (idx "embedPrep") (idx "embedFinish"))]⟩

end MinorDecomp.Planarity

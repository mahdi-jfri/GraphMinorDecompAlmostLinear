module

public import MinorDecomp.Lean.TangleUnbrAlgoMain
import MinorDecomp.Wram.FastArithHook

/-!
# The sizes of Main Lemma 4.5 in closed form

The program `tangleUnbrMain` of Main Lemma 4.5 needs a tank of `tangleUnbrMainSpace` words, room
`mainRefCap*` in each array of the store, and words that hold `(s + k + 3)` times the stride
`connChipSeedStride` of one seed search. Here we bound all of these by `s^{O(k)} (‖G‖ + 1)`,
so that the stage of Main Lemma 4.5 can get them from its time bound `ml45Bound`.

The plan is the one of `ML44Bound.lean`. Every size of one call of Lemma 11.4 is a product of
factors such as `T = 3 (s+1)^{2k}`, `2k` and `chipTreeMaxNodes`, each at most a power of
`x = s + 8`. So the stride is at most `x^{8k+12}` (`ml45_stride_le`), and the work space of one
node `t` is at most `x^{16k+28} (‖torso(t)‖ + 1)` (`ml45_maxSpace_le`). The torsos of the internal
nodes have total size at most `10 k (‖G‖ + 1)` (`ml45_sum_size_le`), which gives the bound on the
whole tank (`ml45_collectRemSpace_le`). The room `mainRefCap*` is at most the time
`mainRefineWorkBound` of the second phase, which is at most `2·10^{12} s^{67k} (‖G‖ + 1)`
(`ml45_refineWork_le`).
-/

@[expose] public section

open Finset

namespace MinorDecomp

open HGraph

/-! ## The stride of one seed search -/

/-- The polynomial of the stride, with all its factors at most `U`, is at most `4096 U^4`. -/
lemma ml45_stride_poly {T r kB s B C P U : ℕ} (hT : T ≤ U) (hr : r ≤ U) (hkB : kB ≤ U)
    (hs : s ≤ U) (hB : B ≤ U) (hC : C ≤ U) (hP : P ≤ U) (hU : 1 ≤ U) :
    10 * ((r + 1) * (2 * T + 1) + kB + 4) + 2 * P * (T + 1) +
      24 * connChipWorkWidth s (kB + 1) r T B * C ≤ 4096 * U ^ 4 := by
  calc _ ≤ 10 * ((U + 1) * (2 * U + 1) + U + 4) + 2 * U * (U + 1) +
        24 * connChipWorkWidth U (U + 1) U U U * U := by
        unfold connChipWorkWidth; gcongr
    _ ≤ 4096 * U ^ 4 := by
        unfold connChipWorkWidth
        have h2 : U ≤ U ^ 2 := by wr_nlinarith
        have h3 : U ^ 2 ≤ U ^ 3 := by wr_nlinarith
        have h4 : U ^ 3 ≤ U ^ 4 := by wr_nlinarith
        ring_nf
        wr_nlinarith

/-- The sizes of one call of Lemma 11.4 written out, with `T = 3 (s+1)^r` and the stride `St`. -/
lemma ml45_maxSpace_poly {s kB r m n W : ℕ} (hT : 3 * (s + 1) ^ r + 4 ≤ W) (hr : r + 1 ≤ W)
    (hs : s + 2 ≤ W) (hSt : connChipSeedStride s kB r ≤ W) (hm : m ≤ n) :
    connChipDecompMaxSpace s kB r m n ≤ 4096 * W ^ 2 * (n + 1) := by
  unfold connChipDecompMaxSpace connChipPostStarSpace sbdSpace hgSpace connChipDecompCapN
    connChipDecompCapTE connChipDecompCapA connChipDecompCapV connChipDecompCapE
    connChipDecompCapI
  dsimp only
  generalize 3 * (s + 1) ^ r = T at *
  generalize connChipSeedStride s kB r = St at *
  have hr' : r ≤ W := by wr_omega
  have hT' : T ≤ W := by wr_omega
  have hW : 1 ≤ W := by wr_omega
  have e1 : m * r * T ≤ n * W * W := Nat.mul_le_mul (Nat.mul_le_mul hm hr') hT'
  have e2 : m * T * St ≤ n * W * W := Nat.mul_le_mul (Nat.mul_le_mul hm hT') hSt
  have e3 : m * r ≤ n * W := Nat.mul_le_mul hm hr'
  have e4 : m * T ≤ n * W := Nat.mul_le_mul hm hT'
  have e5 : m * St ≤ n * W := Nat.mul_le_mul hm hSt
  have e6 : n * W ≤ n * W * W := Nat.le_mul_of_pos_right _ hW
  have e7 : n ≤ n * W := Nat.le_mul_of_pos_right _ hW
  have e8 : r * T ≤ W * W := Nat.mul_le_mul hr' hT'
  have e9 : W ≤ W * W := Nat.le_mul_of_pos_right _ hW
  have e10 : W ^ 2 = W * W := sq W
  rw [e10]
  wr_nlinarith

/-- **The stride of one seed search** is at most `x^{8(kB+1)+12}` with `x = s + 8`, when
`kB + 1 ≤ s` and `r ≤ 2 (kB + 1)`. Each factor of the stride is at most `U = x^{2(kB+1)+2}`, and
the stride is at most `4096 U^4` (`ml45_stride_poly`). -/
lemma ml45_stride_le {s kB r : ℕ} (hks : kB + 1 ≤ s) (hr : r ≤ 2 * (kB + 1)) :
    connChipSeedStride s kB r ≤ (s + 8) ^ (8 * (kB + 1) + 12) := by
  have hx1 : 1 ≤ s + 8 := by wr_omega
  have pm : ∀ {a b : ℕ}, a ≤ b → (s + 8) ^ a ≤ (s + 8) ^ b := fun h => Nat.pow_le_pow_right hx1 h
  have hU1 : 1 ≤ (s + 8) ^ (2 * (kB + 1) + 2) := Nat.one_le_pow _ _ (by wr_omega)
  have hxU : s + 8 ≤ (s + 8) ^ (2 * (kB + 1) + 2) :=
    (pow_one (s + 8)).symm.le.trans (pm (by wr_omega))
  have hsr : (s + 1) ^ r ≤ (s + 8) ^ (2 * (kB + 1)) :=
    (Nat.pow_le_pow_left (by wr_omega) r).trans (pm hr)
  have hT : 3 * (s + 1) ^ r ≤ (s + 8) ^ (2 * (kB + 1) + 2) :=
    calc 3 * (s + 1) ^ r ≤ (s + 8) * (s + 8) ^ (2 * (kB + 1)) := Nat.mul_le_mul (by wr_omega) hsr
      _ = (s + 8) ^ (2 * (kB + 1) + 1) := by ring
      _ ≤ _ := pm (by wr_omega)
  have hr' : r ≤ (s + 8) ^ (2 * (kB + 1) + 2) := by
    have : r ≤ (s + 8) * (s + 8) := by wr_nlinarith
    calc r ≤ (s + 8) ^ 2 := by rw [sq]; exact this
      _ ≤ _ := pm (by wr_omega)
  have hkB : kB ≤ (s + 8) ^ (2 * (kB + 1) + 2) := by wr_omega
  have hs : s ≤ (s + 8) ^ (2 * (kB + 1) + 2) := by wr_omega
  have hB : chipTreeMaxNodes s (kB + 1) ≤ (s + 8) ^ (2 * (kB + 1) + 2) :=
    calc chipTreeMaxNodes s (kB + 1) ≤ 2 * (s + 1) ^ (kB + 1 + 1) := chipTreeMaxNodes_le_pow _ _
      _ ≤ (s + 8) * (s + 8) ^ (kB + 1 + 1) :=
          Nat.mul_le_mul (by wr_omega) (Nat.pow_le_pow_left (by wr_omega) _)
      _ = (s + 8) ^ (kB + 1 + 2) := by ring
      _ ≤ _ := pm (by wr_omega)
  have hC : chipTreeMaxNodes (s + 1) (kB + 1) ≤ (s + 8) ^ (2 * (kB + 1) + 2) :=
    calc chipTreeMaxNodes (s + 1) (kB + 1) ≤ 2 * (s + 1 + 1) ^ (kB + 1 + 1) :=
          chipTreeMaxNodes_le_pow _ _
      _ ≤ (s + 8) * (s + 8) ^ (kB + 1 + 1) :=
          Nat.mul_le_mul (by wr_omega) (Nat.pow_le_pow_left (by wr_omega) _)
      _ = (s + 8) ^ (kB + 1 + 2) := by ring
      _ ≤ _ := pm (by wr_omega)
  have hP : (s + 2) ^ (kB + 2) ≤ (s + 8) ^ (2 * (kB + 1) + 2) :=
    (Nat.pow_le_pow_left (by wr_omega) _).trans (pm (by wr_omega))
  have h := ml45_stride_poly hT hr' hkB hs hB hC hP hU1
  have h8 : 4096 ≤ (s + 8) ^ 4 :=
    calc 4096 = 8 ^ 4 := by norm_num
      _ ≤ (s + 8) ^ 4 := Nat.pow_le_pow_left (by wr_omega) 4
  calc connChipSeedStride s kB r ≤ 4096 * ((s + 8) ^ (2 * (kB + 1) + 2)) ^ 4 := h
    _ ≤ (s + 8) ^ 4 * ((s + 8) ^ (2 * (kB + 1) + 2)) ^ 4 := Nat.mul_le_mul_right _ h8
    _ = (s + 8) ^ (8 * (kB + 1) + 12) := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- **The work space of one call of Lemma 11.4** on a torso with `m ≤ n` edges and size `n` is
at most `x^{16(kB+1)+28} (n + 1)` with `x = s + 8`. Each factor is at most `W = x^{8(kB+1)+12}`
(the stride by `ml45_stride_le`), and the space is at most `4096 W^2 (n + 1)`
(`ml45_maxSpace_poly`). -/
lemma ml45_maxSpace_le {s kB r m n : ℕ} (hks : kB + 1 ≤ s) (hr : r ≤ 2 * (kB + 1))
    (hm : m ≤ n) :
    connChipDecompMaxSpace s kB r m n ≤ (s + 8) ^ (16 * (kB + 1) + 28) * (n + 1) := by
  have hx1 : 1 ≤ s + 8 := by wr_omega
  have pm : ∀ {a b : ℕ}, a ≤ b → (s + 8) ^ a ≤ (s + 8) ^ b := fun h => Nat.pow_le_pow_right hx1 h
  have hP1 : 1 ≤ (s + 8) ^ (2 * (kB + 1)) := Nat.one_le_pow _ _ (by wr_omega)
  have hsr : (s + 1) ^ r ≤ (s + 8) ^ (2 * (kB + 1)) :=
    (Nat.pow_le_pow_left (by wr_omega) r).trans (pm hr)
  have hT : 3 * (s + 1) ^ r + 4 ≤ (s + 8) ^ (8 * (kB + 1) + 12) :=
    calc 3 * (s + 1) ^ r + 4 ≤ (s + 8) * (s + 8) ^ (2 * (kB + 1)) := by wr_nlinarith
      _ = (s + 8) ^ (2 * (kB + 1) + 1) := by ring
      _ ≤ _ := pm (by wr_omega)
  have hx2 : s + 8 ≤ (s + 8) ^ 2 := by wr_nlinarith
  have hr' : r + 1 ≤ (s + 8) ^ (8 * (kB + 1) + 12) := by
    have : r + 1 ≤ (s + 8) * (s + 8) := by wr_nlinarith
    calc r + 1 ≤ (s + 8) ^ 2 := by rw [sq]; exact this
      _ ≤ _ := pm (by wr_omega)
  have hs : s + 2 ≤ (s + 8) ^ (8 * (kB + 1) + 12) :=
    calc s + 2 ≤ (s + 8) ^ 2 := by wr_omega
      _ ≤ _ := pm (by wr_omega)
  have h := ml45_maxSpace_poly (kB := kB) hT hr' hs (ml45_stride_le hks hr) hm
  have h8 : 4096 ≤ (s + 8) ^ 4 :=
    calc 4096 = 8 ^ 4 := by norm_num
      _ ≤ (s + 8) ^ 4 := Nat.pow_le_pow_left (by wr_omega) 4
  calc connChipDecompMaxSpace s kB r m n
      ≤ 4096 * ((s + 8) ^ (8 * (kB + 1) + 12)) ^ 2 * (n + 1) := h
    _ ≤ (s + 8) ^ 4 * ((s + 8) ^ (8 * (kB + 1) + 12)) ^ 2 * (n + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h8)
    _ = (s + 8) ^ (16 * (kB + 1) + 28) * (n + 1) := by
        rw [← pow_mul, ← pow_add]; congr 2; ring

/-! ## The internal nodes of the store -/

/-- The degree of a node in the tree of the store does not depend on the instance of `Fintype`
used to count its neighbours. -/
lemma activeTree_degree_inst {S : SBDState} (x : S.ActiveNode)
    (i1 i2 : Fintype (S.activeTree.neighborSet x)) :
    @SimpleGraph.degree _ S.activeTree x i1 = @SimpleGraph.degree _ S.activeTree x i2 :=
  congrArg (@SimpleGraph.degree _ S.activeTree x) (Subsingleton.elim i1 i2)

/-- At an active internal node `t` of the store (`mainIntMask`), `nDeg[t] ≤ nSize[t]`: the torso
of `t` has `nDeg[t]` edges and size `nSize[t]`, and a hypergraph has at most as many edges as its
size. -/
lemma ml45_deg_le_size {G : HGraph ℕ ℕ} {S0 : SBDState} (hVA0 : S0.ValidAdh G) {t : ℕ}
    (ht : t < S0.nodeNext) (hm : mainIntMask S0 t) :
    S0.nDeg.getD t 0 ≤ S0.nSize.getD t 0 := by
  classical
  have hV0 := hVA0.1
  have ht_cap : t < S0.capN := lt_of_lt_of_le ht hV0.nodeNext_le
  have ht_deg : 2 ≤ S0.activeTree.degree ⟨t, ht_cap, hm.1⟩ :=
    hV0.deg_ge2_of_isLeaf_zero ⟨t, ht_cap, hm.1⟩ hm.2
  have hcs := torsoHGraph_card_and_size hVA0 ht_cap hm.1 ht_deg
  have hdegEq : S0.nDeg.getD t 0 = S0.activeTree.degree ⟨t, ht_cap, hm.1⟩ :=
    hV0.nDeg_eq_degree ⟨t, ht_cap, hm.1⟩
  have hszEq : S0.nSize.getD t 0 = (hV0.toSBD.torso ⟨t, ht_cap, hm.1⟩).size :=
    SBDState.nSize_eq_torso_size hV0 hVA0.2 ht_deg
  have hTorsoEdges : (hV0.toSBD.torso ⟨t, ht_cap, hm.1⟩).edges.card =
      S0.activeTree.degree ⟨t, ht_cap, hm.1⟩ :=
    SimpleGraph.card_neighborFinset_eq_degree (G := S0.activeTree) (v := ⟨t, ht_cap, hm.1⟩)
  have h1 : (S0.torsoHGraph t).edges.card ≤ (S0.torsoHGraph t).size := by
    unfold HGraph.size; wr_omega
  rw [hcs.1, hTorsoEdges, ← hdegEq] at h1
  exact h1.trans (hszEq ▸ hcs.2)

/-- **The torsos of the internal nodes have total size at most `10 k (‖G‖ + 1)`**, when the
adhesions have at most `2k` vertices. The sum of the sizes is at most `3 (2k + 1) |E(G)|`
(`sum_torso_size_le`), and there are at most `|E(G)|` internal nodes, since each has degree at
least `3` and the degrees of the internal nodes add up to less than `3 |E(G)|`
(`sum_degree_internals_le`). -/
lemma ml45_sum_size_le {G : HGraph ℕ ℕ} {S0 : SBDState} {k : ℕ} (hVA0 : S0.ValidAdh G)
    (hk1 : 1 ≤ k) (hAdh0 : hVA0.1.toSBD.adhSize ≤ 2 * k) :
    ∑ t ∈ (Finset.range S0.nodeNext).filter (mainIntMask S0), (S0.nSize.getD t 0 + 1) ≤
      10 * k * (G.size + 1) := by
  classical
  have hV0 := hVA0.1
  wr_set Iset := (Finset.range S0.nodeNext).filter (mainIntMask S0)
  let embed : (t : ℕ) → t ∈ Iset → S0.ActiveNode := fun t ht =>
    ⟨t, lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp ht).1) hV0.nodeNext_le,
     (Finset.mem_filter.mp ht).2.1⟩
  have hsub : Iset.attach.image (fun t => embed t.1 t.2) ⊆ hV0.toSBD.internals := by
    intro y hy
    obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    convert hV0.deg_ge2_of_isLeaf_zero (embed t ht) (Finset.mem_filter.mp ht).2.2 using 1
    exact activeTree_degree_inst (embed t ht) _ _
  have hle := Finset.sum_le_sum_of_subset
    (f := fun x : S0.ActiveNode => (hV0.toSBD.torso x).size + 1) hsub
  have heq_img : ∑ y ∈ Iset.attach.image (fun t => embed t.1 t.2),
      ((hV0.toSBD.torso y).size + 1) = ∑ t ∈ Iset, (S0.nSize.getD t 0 + 1) := by
    rw [Finset.sum_image (fun ⟨a, _⟩ _ ⟨b, _⟩ _ h =>
      Subtype.ext (congrArg (fun z : S0.ActiveNode => z.1) h))]
    rw [← Finset.sum_attach Iset (fun t => S0.nSize.getD t 0 + 1)]
    refine Finset.sum_congr rfl fun ⟨t, ht⟩ _ => ?_
    congr 1
    have hdeg := hV0.deg_ge2_of_isLeaf_zero (embed t ht) (Finset.mem_filter.mp ht).2.2
    exact (SBDState.nSize_eq_torso_size hV0 hVA0.2 hdeg).symm
  have hTorsoSum : ∑ x ∈ hV0.toSBD.internals, (hV0.toSBD.torso x).size ≤
      3 * (hV0.toSBD.adhSize + 1) * G.edges.card := hV0.toSBD.sum_torso_size_le
  have hCardInt : hV0.toSBD.internals.card ≤ G.edges.card := by
    have hd := hV0.toSBD.sum_degree_internals_le
    have h3 : 3 * hV0.toSBD.internals.card ≤
        ∑ x ∈ hV0.toSBD.internals, hV0.toSBD.tree.degree x := by
      calc 3 * hV0.toSBD.internals.card = ∑ _x ∈ hV0.toSBD.internals, 3 := by
            simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ hV0.toSBD.internals, hV0.toSBD.tree.degree x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx2 : 2 ≤ hV0.toSBD.tree.degree x := (Finset.mem_filter.mp hx).2
          rcases hV0.supercubic x with hle1 | hge3
          · exfalso
            have hle1' : hV0.toSBD.tree.degree x ≤ 1 := by
              convert hle1 using 1; exact activeTree_degree_inst x _ _
            wr_omega
          · convert hge3 using 1; exact activeTree_degree_inst x _ _
    wr_omega
  have hEdgesLe : G.edges.card ≤ G.size := by unfold HGraph.size; wr_omega
  calc ∑ t ∈ Iset, (S0.nSize.getD t 0 + 1)
      ≤ ∑ x ∈ hV0.toSBD.internals, ((hV0.toSBD.torso x).size + 1) := heq_img ▸ hle
    _ = (∑ x ∈ hV0.toSBD.internals, (hV0.toSBD.torso x).size) + hV0.toSBD.internals.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ 3 * (2 * k + 1) * G.edges.card + G.edges.card := by
        have := Nat.mul_le_mul_right G.edges.card
          (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hAdh0 1))
        wr_omega
    _ ≤ 10 * k * (G.size + 1) := by wr_nlinarith only [hk1, hEdgesLe]

/-! ## The tank, the room and the time of the second phase -/

/-- **The tank of the first phase** is at most `x^{16k+30} (‖G‖ + 1)` with `x = s + 8`: each
internal node `t` needs at most `x^{16k+28} (nSize[t] + 1)` words (`ml45_maxSpace_le`), and these
add up to at most `x^{16k+28} · 10 k (‖G‖ + 1)` (`ml45_sum_size_le`). -/
theorem ml45_collectRemSpace_le {G : HGraph ℕ ℕ} {S0 : SBDState} {s k : ℕ}
    (hVA0 : S0.ValidAdh G) (hk1 : 1 ≤ k) (hks : k ≤ s)
    (hAdh0 : hVA0.1.toSBD.adhSize ≤ 2 * k) :
    collectRemSpace S0 s k 0 ≤ (s + 8) ^ (16 * k + 30) * (G.size + 1) := by
  classical
  have hk : k - 1 + 1 = k := by wr_omega
  have hEq : collectRemSpace S0 s k 0 =
      ∑ t ∈ (Finset.range S0.nodeNext).filter (mainIntMask S0),
        connChipDecompMaxSpace s (k - 1) (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0) := by
    unfold collectRemSpace collectItemSpace
    rw [Nat.Ico_zero_eq_range, Finset.sum_filter]
    rfl
  have hItem : ∀ t ∈ (Finset.range S0.nodeNext).filter (mainIntMask S0),
      connChipDecompMaxSpace s (k - 1) (2 * k) (S0.nDeg.getD t 0) (S0.nSize.getD t 0) ≤
        (s + 8) ^ (16 * k + 28) * (S0.nSize.getD t 0 + 1) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    have h := ml45_maxSpace_le (s := s) (kB := k - 1) (r := 2 * k) (by wr_omega) (by wr_omega)
      (ml45_deg_le_size hVA0 ht.1 ht.2)
    rwa [hk] at h
  have hx2 : 10 * k ≤ (s + 8) ^ 2 := by wr_nlinarith
  rw [hEq]
  calc _ ≤ ∑ t ∈ (Finset.range S0.nodeNext).filter (mainIntMask S0),
        (s + 8) ^ (16 * k + 28) * (S0.nSize.getD t 0 + 1) := Finset.sum_le_sum hItem
    _ = (s + 8) ^ (16 * k + 28) *
        ∑ t ∈ (Finset.range S0.nodeNext).filter (mainIntMask S0), (S0.nSize.getD t 0 + 1) :=
        (Finset.mul_sum ..).symm
    _ ≤ (s + 8) ^ (16 * k + 28) * (10 * k * (G.size + 1)) :=
        Nat.mul_le_mul_left _ (ml45_sum_size_le hVA0 hk1 hAdh0)
    _ ≤ (s + 8) ^ (16 * k + 28) * ((s + 8) ^ 2 * (G.size + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx2)
    _ = (s + 8) ^ (16 * k + 30) * (G.size + 1) := by ring

/-- **The time of the second phase** is at most `2·10^{12} s^{67k} (‖G‖ + 1)`. The total time
`tangleUnbrMainCost` is at most this plus `100 nodeNext + 200` (`tangleUnbrMainCost_le`), and the
first phase alone takes at least `100 nodeNext` steps, `100` for each node. -/
theorem ml45_refineWork_le {G : HGraph ℕ ℕ} {S0 : SBDState} {s k : ℕ}
    (hVA0 : S0.ValidAdh G) (hk1 : 1 ≤ k) (hks : k ≤ s)
    (hAdh0 : hVA0.1.toSBD.adhSize ≤ 2 * k) :
    mainRefineWorkBound S0 s k ≤ 2000000000000 * s ^ (67 * k) * (G.size + 1) := by
  have h := tangleUnbrMainCost_le hVA0 hk1 hks hAdh0
  have hcol : 100 * S0.nodeNext ≤ collectRemWork S0 s k 0 := by
    unfold collectRemWork
    rw [Nat.Ico_zero_eq_range]
    calc 100 * S0.nodeNext = ∑ _t ∈ Finset.range S0.nodeNext, 100 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun t _ => by unfold collectItemWork; split_ifs <;> wr_omega
  unfold tangleUnbrMainCost at h
  wr_omega

/-- **The room of the second phase** is at most its time: the room `mainRefCapV`, `mainRefCapN`,
`mainRefCapA` and the sum of the torso sizes add up to at most `mainRefineWorkBound`, node by
node. -/
theorem ml45_refCaps_le (S0 : SBDState) (s k : ℕ) :
    mainRefCapV S0 s k + mainRefCapN S0 + mainRefCapA S0 k + mainRefSizeSum S0 ≤
      mainRefineWorkBound S0 s k := by
  unfold mainRefCapV mainRefCapN mainRefCapA mainRefSizeSum mainRefineWorkBound
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs
  · have : (2 * S0.nDeg.getD t 0 + 1) * (2 * k) ≤
        2 * ((2 * k + 1) * S0.nDeg.getD t 0) + 2 * k := by wr_nlinarith
    have hd : S0.nDeg.getD t 0 ≤ (2 * k + 1) * S0.nDeg.getD t 0 :=
      Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  · wr_omega

/-! ## All sizes fit in the time bound of the stage -/

/-- **The sizes fit in `(s+1)^{200(k+1)} (N + 1)`**: three times the time of the second phase
(`ml45_refineWork_le`), the tank of the first phase (`ml45_collectRemSpace_le`) and `300`. With
`b = s + 1 ≥ 2`, the three terms are at most `b^{67k+43} (N+1)`, `b^{64k+120} (N+1)` and `b^9`,
since `6·10^{12} ≤ 2^{43}` and `s + 8 ≤ b^4`. -/
lemma ml45_sizes_le {s k N : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) :
    3 * (2000000000000 * s ^ (67 * k) * (N + 1)) + (s + 8) ^ (16 * k + 30) * (N + 1) + 300 ≤
      (s + 1) ^ (200 * (k + 1)) * (N + 1) := by
  have hb : 2 ≤ s + 1 := by wr_omega
  have pm : ∀ {a c : ℕ}, a ≤ c → (s + 1) ^ a ≤ (s + 1) ^ c :=
    fun h => Nat.pow_le_pow_right (by wr_omega) h
  have h43 : 6000000000000 ≤ (s + 1) ^ 43 :=
    calc 6000000000000 ≤ 2 ^ 43 := by norm_num
      _ ≤ (s + 1) ^ 43 := Nat.pow_le_pow_left hb 43
  have h9 : 300 ≤ (s + 1) ^ 9 :=
    calc 300 ≤ 2 ^ 9 := by norm_num
      _ ≤ (s + 1) ^ 9 := Nat.pow_le_pow_left hb 9
  have hx : s + 8 ≤ (s + 1) ^ 4 := by
    have h3 : 8 ≤ (s + 1) ^ 3 :=
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ (s + 1) ^ 3 := Nat.pow_le_pow_left hb 3
    calc s + 8 ≤ 8 * (s + 1) := by wr_omega
      _ ≤ (s + 1) ^ 3 * (s + 1) := Nat.mul_le_mul_right _ h3
      _ = (s + 1) ^ 4 := by ring
  have t1 : 3 * (2000000000000 * s ^ (67 * k)) ≤ (s + 1) ^ (67 * k + 120) :=
    calc 3 * (2000000000000 * s ^ (67 * k)) = 6000000000000 * s ^ (67 * k) := by ring
      _ ≤ (s + 1) ^ 43 * (s + 1) ^ (67 * k) :=
          Nat.mul_le_mul h43 (Nat.pow_le_pow_left (by wr_omega) _)
      _ = (s + 1) ^ (67 * k + 43) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := pm (by wr_omega)
  have t2 : (s + 8) ^ (16 * k + 30) ≤ (s + 1) ^ (67 * k + 120) :=
    calc (s + 8) ^ (16 * k + 30) ≤ ((s + 1) ^ 4) ^ (16 * k + 30) := Nat.pow_le_pow_left hx _
      _ = (s + 1) ^ (64 * k + 120) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := pm (by wr_omega)
  have t3 : 300 ≤ (s + 1) ^ (67 * k + 120) := h9.trans (pm (by wr_omega))
  have t4 : 3 * (s + 1) ^ (67 * k + 120) ≤ (s + 1) ^ (200 * (k + 1)) :=
    calc 3 * (s + 1) ^ (67 * k + 120) ≤ (s + 1) ^ 2 * (s + 1) ^ (67 * k + 120) :=
          Nat.mul_le_mul_right _ (by wr_nlinarith)
      _ = (s + 1) ^ (67 * k + 122) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := pm (by wr_omega)
  have hN : 300 ≤ 300 * (N + 1) := by wr_omega
  calc 3 * (2000000000000 * s ^ (67 * k) * (N + 1)) + (s + 8) ^ (16 * k + 30) * (N + 1) + 300
      ≤ (3 * (2000000000000 * s ^ (67 * k)) + (s + 8) ^ (16 * k + 30) + 300) * (N + 1) := by
        wr_nlinarith
    _ ≤ (3 * (s + 1) ^ (67 * k + 120)) * (N + 1) := Nat.mul_le_mul_right _ (by wr_omega)
    _ ≤ (s + 1) ^ (200 * (k + 1)) * (N + 1) := Nat.mul_le_mul_right _ t4

end MinorDecomp

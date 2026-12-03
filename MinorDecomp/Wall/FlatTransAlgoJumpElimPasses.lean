module

public import MinorDecomp.Wall.FlatTransAlgoJumpElimHelpers
public import MinorDecomp.Wall.FlatTransAlgoOrientTransaction
public import MinorDecomp.Wall.FlatTransAlgoPrepareRing
public import MinorDecomp.Wall.FlatTransAlgoAlignRing
public import MinorDecomp.Wall.FlatTransAlgoBuildLabels
public import MinorDecomp.Wall.FlatTransAlgoGatherLabels
public import MinorDecomp.Wall.FlatTransAlgoForestSearch
public import MinorDecomp.Wall.FlatTransAlgoExtract
public import MinorDecomp.Wram.Module
public import MinorDecomp.Drivers.Contracts
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith

/-!
# Two-pass jump elimination Word-RAM program (`find_flat_transaction`)

This file implements and verifies the complete two-pass jump elimination program for fixed
`[GSW, Lemma 7.1]` (`arXiv:2504.02532v1`):

1. `flatPrepareInnerLabels`: marks boundary `X`, orients `P` in place (`⟨List.ofFn D.pO⟩`), computes
   `C 0` contact bounds, aligns `(C 0).verts` to `(D.ringCyc 0).verts.rotate (D.rot 0)`, and
   builds `D.flatInnerColumnLabels`.
2. `flatRunForestPass`: builds `inducedGraph`, `incBuild`, gathers column labels, runs
   `flatForestSearch`, and lifts the cut mask back to `0 .. n - 1` (reused for Pass 1 & Pass 2).
3. `flatRunPass3CompOff`: merges Pass 1 & Pass 2 blocked columns, builds `H₃ = CI0 - Z`, runs
   `compOff` off unblocked Pass-1 columns, and marks Pass-3 blocked columns.
4. `flatJumpElim`: composes the above with `flatDiffMaskProc`, `flatSurvColMapProc`,
   `flatRemapLabelsProc`, `flatUnionMaskProc`, and `flatExtractCleanBlocks` to output `M_Z`
   (`|Z| < 8 * p^3`) and `≥ p^3` disjoint clean block starts of width `w' + 40`, running in linear
   time `O(p^3 * (S.graph.n + S.graph.m + P.encode.length + |(C 0).verts| + |X| + 1))`.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

@[expose] public section

/-! ## Local free/tank/block helpers -/

private theorem je_free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private class JePullFree (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) : Prop where
  perm : Hs.Perm (Assn.free a n :: Hs')

private instance (a n : ℕ) (Hs : List Assn) : JePullFree a n (Assn.free a n :: Hs) Hs where
  perm := List.Perm.refl _

private instance (a n : ℕ) (x : Assn) (Hs Hs' : List Assn) [h : JePullFree a n Hs Hs'] :
    JePullFree a n (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

private theorem je_pull_free_to_tank {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : JePullFree a n Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Assn.tank a n :: Hs') s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a n :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

private theorem je_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

private theorem je_free_le_block (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block (List.length_replicate)

private theorem je_block_merge {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private theorem je_adj_le_block {o b n : ℕ} {G : ℕ → List ℕ} {tot : ℕ}
    (hb : b = o + n + 1) (htot : start G n = tot) :
    Assn.adj o b n G ≤ Assn.block o (n + 1 + tot) := by
  rw [← adj_eq, hb]
  have h1 : Assn.list o (offsets n G) ≤ Assn.block o (n + 1) :=
    Assn.list_le_block (length_offsets n G)
  have h2 : Assn.list (o + n + 1) (targets n G) ≤ Assn.block (o + (n + 1)) tot := by
    rw [show o + (n + 1) = o + n + 1 by wr_omega]
    exact Assn.list_le_block (by rw [length_targets, htot])
  exact le_trans (Assn.mul_le_mul_of_le h1 h2) (le_of_eq (Assn.block_add o (n + 1) tot).symm)

private theorem je_graph_encode_split (a : ℕ) (G : Graph) :
    Assn.list a G.encode =
      (a ↦ G.n) * (a + 1 ↦ G.m) * Assn.list (a + 2) (edgeCells G.edges) := by
  have henc : G.encode = G.n :: G.m :: edgeCells G.edges := rfl
  rw [henc, Assn.list_cons, Assn.list_cons, Nat.add_assoc]
  ac_rfl

private lemma tx_paths_length_le_encode (P : Transaction) :
    1 + P.paths.length ≤ P.encode.length := by
  have haux : ∀ qs : List Path, qs.length ≤ (qs.flatMap Path.encode).length := by
    intro qs
    induction qs with
    | nil => simp
    | cons Q qs ih =>
      have hQ : 1 ≤ Q.encode.length := by simp [Path.encode, encList]
      simp only [List.length_cons, List.flatMap_cons, List.length_append]; wr_omega
  simp only [Transaction.encode, List.length_cons]
  have := haux P.paths; wr_omega

/-! ## Pure alignment & orientation lemmas for `flatPrepareInnerLabels` -/

private lemma path_first_mem {Q : Path} (h : Q.verts ≠ []) : Q.first ∈ Q.verts := by
  cases hv : Q.verts with
  | nil => exact (h hv).elim
  | cons _ _ => simp [Path.first, hv]

private lemma orient_tx_eq_pO
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    (hplanar : IsPlanarWithSegments S P X Y)
    (marksX : List ℕ) (hlen : marksX.length = S.graph.n)
    (hmarksX : ∀ v < S.graph.n, marksX.getD v 0 ≠ 0 ↔ v ∈ X) :
    Transaction.encode ⟨P.paths.map (fun Q => flatOrientedPath Q marksX)⟩ =
      Transaction.encode ⟨List.ofFn D.pO⟩ := by
  congr 1; congr 1
  refine List.ext_getElem (by simp [D.hw]) fun i hi1 hi2 => ?_
  have hiw : i < w := by simpa only [List.length_ofFn] using hi2
  rw [List.getElem_map, List.getElem_ofFn]
  have hfirst : (P.paths[i]'(D.hw ▸ hiw)).first < marksX.length := by
    rw [hlen]
    have hQ := hplanar.1.1 (P.paths[i]'(D.hw ▸ hiw)) (List.getElem_mem _)
    exact hQ.1.2.2.2.1 _ (path_first_mem hQ.1.1)
  exact D.flatOrientedPath_eq ⟨i, hiw⟩ marksX hplanar hfirst (fun v hv => hmarksX v (hlen ▸ hv))

private lemma list_rotate_reverse_eq_reverse_rotate (l : List ℕ) (d : ℕ) :
    (l.rotate d).reverse = l.reverse.rotate ((l.length - d % l.length) % l.length) := by
  by_cases hL : l.length = 0
  · cases l with | nil => rfl | cons _ _ => simp at hL
  · wr_set L := l.length
    have hLpos : 0 < L := by wr_omega
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    rw [List.getElem_reverse, List.getElem_rotate, List.getElem_rotate, List.getElem_reverse]
    simp only [List.length_rotate, List.length_reverse]
    congr 1
    have hi : i < L := by simpa [L] using hi1
    have hm := Nat.mod_lt d hLpos
    have h1 : (L - 1 - i + d) % L = (L - 1 - i + d % L) % L := (Nat.add_mod_mod _ _ _).symm
    have h2 : (i + (L - d % L) % L) % L = (i + (L - d % L)) % L := Nat.add_mod_mod _ _ _
    change (L - 1 - i + d) % L = L - 1 - (i + (L - d % L) % L) % L
    rw [h1, h2]
    have hA : (L - 1 - i + d % L) % L =
        if L - 1 - i + d % L < L then L - 1 - i + d % L else L - 1 - i + d % L - L := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
    have hB : (i + (L - d % L)) % L =
        if i + (L - d % L) < L then i + (L - d % L) else i + (L - d % L) - L := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by wr_omega), Nat.mod_eq_of_lt (by wr_omega)]
    rw [hA, hB]
    split_ifs <;> wr_omega

private lemma ring0_rot_or_rev_aligned
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (hw3 : 3 ≤ w) :
    let r0 : Fin s := ⟨0, hs⟩
    let target := (D.ringCyc r0).verts.rotate (D.rot r0)
    3 ≤ target.length ∧
    ∃ k : ℕ, (C r0).verts = target.rotate k ∨ (C r0).verts = target.reverse.rotate k := by
  intro r0 target
  have hL3 : 3 ≤ (D.ringCyc r0).verts.length := by
    have h01 := D.hc_strict r0 (show (⟨0, by wr_omega⟩ : Fin (2 * w)) < ⟨1, by wr_omega⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
    have h12 := D.hc_strict r0 (show (⟨1, by wr_omega⟩ : Fin (2 * w)) < ⟨2, by wr_omega⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
    have hb0 := D.hc_bounds r0 ⟨0, by wr_omega⟩
    have hb1 := D.hc_bounds r0 ⟨1, by wr_omega⟩
    have hb2 := D.hc_bounds r0 ⟨2, by wr_omega⟩
    wr_omega
  have htLen : target.length = (D.ringCyc r0).verts.length := List.length_rotate _ _
  refine ⟨by wr_omega, ?_⟩
  obtain ⟨k, hk | hk⟩ := cycle_verts_rot_or_rev (D.hringCyc_isCycle r0) (hN.grounded r0).1 hL3
    (D.hringCyc_verts r0) (D.hringCyc_edges r0)
  · wr_set L := (D.ringCyc r0).verts.length
    have hLpos : 0 < L := by wr_omega
    refine ⟨(k % L + (L - D.rot r0 % L)) % L, Or.inl ?_⟩
    rw [hk, List.rotate_rotate]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    rw [List.getElem_rotate, List.getElem_rotate]
    congr 1
    have hmod : (D.rot r0 + (k % L + (L - D.rot r0 % L)) % L) % L = k % L := by
      have hm1 := Nat.mod_lt (D.rot r0) hLpos
      have hm2 := Nat.mod_lt k hLpos
      have h1 : (D.rot r0 + (k % L + (L - D.rot r0 % L)) % L) % L =
          (D.rot r0 % L + (k % L + (L - D.rot r0 % L))) % L := by
        rw [Nat.add_mod_mod, Nat.mod_add_mod]
      have heq : D.rot r0 % L + (k % L + (L - D.rot r0 % L)) = k % L + L := by wr_omega
      rw [h1, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hm2]
    change (i + k) % L = (i + (D.rot r0 + (k % L + (L - D.rot r0 % L)) % L)) % L
    rw [Nat.add_mod i (D.rot r0 + _), hmod, ← Nat.add_mod]
  · wr_set L := (D.ringCyc r0).verts.length
    have hLpos : 0 < L := by wr_omega
    wr_set d := (L - D.rot r0 % L) % L
    refine ⟨(k % L + (L - d % L)) % L, Or.inr ?_⟩
    rw [hk, show target.reverse = (D.ringCyc r0).verts.reverse.rotate d from
      list_rotate_reverse_eq_reverse_rotate (D.ringCyc r0).verts (D.rot r0), List.rotate_rotate]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    rw [List.getElem_rotate, List.getElem_rotate]
    simp only [List.length_reverse]
    congr 1
    have hmod : (d + (k % L + (L - d % L)) % L) % L = k % L := by
      have hm1 := Nat.mod_lt d hLpos
      have hm2 := Nat.mod_lt k hLpos
      have hd : d % L = d := Nat.mod_eq_of_lt (Nat.mod_lt _ hLpos)
      have h1 : (d + (k % L + (L - d % L)) % L) % L =
          (d % L + (k % L + (L - d % L))) % L := by
        rw [hd, Nat.add_mod_mod]
      have heq : d % L + (k % L + (L - d % L)) = k % L + L := by wr_omega
      rw [h1, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hm2]
    change (i + k) % L = (i + (d + (k % L + (L - d % L)) % L)) % L
    rw [Nat.add_mod i (d + _), hmod, ← Nat.add_mod]

private lemma align_ring0_witnesses
    {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w) (hw3 : 3 ≤ w) :
    let r0 : Fin s := ⟨0, hs⟩
    let target := (D.ringCyc r0).verts.rotate (D.rot r0)
    let Q0 := (D.pO ⟨0, by wr_omega⟩)
    let Q1 := (D.pO ⟨1, by wr_omega⟩)
    let Q2 := (D.pO ⟨2, by wr_omega⟩)
    let v0 := Q0.verts.getD (D.xLo ⟨0, by wr_omega⟩ r0) 0
    let v1 := Q1.verts.getD (D.xLo ⟨1, by wr_omega⟩ r0) 0
    let v2 := Q2.verts.getD (D.xLo ⟨2, by wr_omega⟩ r0) 0
    let x0Mark := flatLabelSlicePrefix Q0.verts (List.replicate S.graph.n 0)
      (D.xLo ⟨0, by wr_omega⟩ r0) 1 (D.xHi ⟨0, by wr_omega⟩ r0 + 1 - D.xLo ⟨0, by wr_omega⟩ r0)
    target.Nodup ∧
    v0 ∈ target ∧ v1 ∈ target ∧ v2 ∈ target ∧
    target.idxOf v0 < target.idxOf v1 ∧ target.idxOf v1 < target.idxOf v2 ∧
    (∀ u ∈ target, u < x0Mark.length) ∧
    (∃ hi, hi + 1 < target.length ∧
      ∀ t (ht : t < target.length), x0Mark.getD (target[t]'ht) 0 ≠ 0 ↔ t ≤ hi) := by
  intro r0 target Q0 Q1 Q2 v0 v1 v2 x0Mark
  have hnd : target.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hlen_x0 : x0Mark.length = S.graph.n := by
    simp [x0Mark, flatLabelSlicePrefix_length]
  have hvit : ∀ (i : Fin w),
      ∃ t, D.cLo r0 ⟨i.1, by wr_omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨i.1, by wr_omega⟩ ∧
        ∃ ht : t < target.length, target[t]'ht = (D.pO i).verts.getD (D.xLo i r0) 0 := by
    intro i
    have hord := D.hxy_ord i r0
    have hget : (D.pO i).verts.getD (D.xLo i r0) 0 = (D.pO i).verts[D.xLo i r0]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    rw [hget]
    exact (D.hc_mem_X r0 i _).mp ⟨D.xLo i r0, le_rfl, hord.1, by wr_omega, rfl⟩
  obtain ⟨t0, ht0a, ht0b, ht0lt, ht0eq⟩ := hvit ⟨0, by wr_omega⟩
  obtain ⟨t1, ht1a, ht1b, ht1lt, ht1eq⟩ := hvit ⟨1, by wr_omega⟩
  obtain ⟨t2, ht2a, ht2b, ht2lt, ht2eq⟩ := hvit ⟨2, by wr_omega⟩
  dsimp only at ht0a ht0b ht1a ht1b ht2a ht2b
  have hidx_eq : ∀ {t} (ht : t < target.length), target.idxOf (target[t]'ht) = t := fun ht =>
    (hnd.getElem_inj_iff).mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem ht)))
  have hv0_eq : v0 = target[t0]'ht0lt := ht0eq.symm
  have hv1_eq : v1 = target[t1]'ht1lt := ht1eq.symm
  have hv2_eq : v2 = target[t2]'ht2lt := ht2eq.symm
  have hi0 : target.idxOf v0 = t0 := by rw [hv0_eq]; exact hidx_eq ht0lt
  have hi1 : target.idxOf v1 = t1 := by rw [hv1_eq]; exact hidx_eq ht1lt
  have hi2 : target.idxOf v2 = t2 := by rw [hv2_eq]; exact hidx_eq ht2lt
  have h01 := D.hc_strict r0 (show (⟨0, by wr_omega⟩ : Fin (2 * w)) < ⟨1, by wr_omega⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
  have h12 := D.hc_strict r0 (show (⟨1, by wr_omega⟩ : Fin (2 * w)) < ⟨2, by wr_omega⟩ from Fin.mk_lt_mk.mpr (by wr_omega))
  have hhi_lt : D.cHi r0 ⟨0, by wr_omega⟩ + 1 < target.length := by
    have := D.hc_bounds r0 ⟨1, by wr_omega⟩
    have : target.length = (D.ringCyc r0).verts.length := List.length_rotate _ _
    wr_omega
  refine ⟨hnd, hv0_eq ▸ List.getElem_mem ht0lt, hv1_eq ▸ List.getElem_mem ht1lt,
    hv2_eq ▸ List.getElem_mem ht2lt, by wr_omega, by wr_omega, ?_, D.cHi r0 ⟨0, by wr_omega⟩, hhi_lt, ?_⟩
  · intro u hu
    rw [hlen_x0]
    exact (hN.grounded r0).1.2.2.2.2.1 u ((D.hringCyc_verts r0 u).mp (List.mem_rotate.mp hu))
  · intro t ht
    have hu_lt : target[t]'ht < S.graph.n :=
      (hN.grounded r0).1.2.2.2.2.1 _ ((D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht)))
    have hget := flatLabelSlicePrefix_getD Q0.verts (List.replicate S.graph.n 0)
      (D.xLo ⟨0, by wr_omega⟩ r0) 1 (D.xHi ⟨0, by wr_omega⟩ r0 + 1 - D.xLo ⟨0, by wr_omega⟩ r0)
      (target[t]'ht) (by simp [hu_lt])
    change x0Mark.getD (target[t]'ht) 0 = _ at hget
    rw [hget]
    have hrep0 : (List.replicate S.graph.n 0).getD (target[t]'ht) 0 = 0 := by simp
    rw [hrep0]
    have hord0 := D.hxy_ord ⟨0, by wr_omega⟩ r0
    have hcond_iff : (∃ j < D.xHi ⟨0, by wr_omega⟩ r0 + 1 - D.xLo ⟨0, by wr_omega⟩ r0,
        Q0.verts.getD (D.xLo ⟨0, by wr_omega⟩ r0 + j) 0 = target[t]'ht) ↔
        t ≤ D.cHi r0 ⟨0, by wr_omega⟩ := by
      have hXmem := D.hc_mem_X r0 ⟨0, by wr_omega⟩ (target[t]'ht)
      have hcLo0 : D.cLo r0 ⟨0, by wr_omega⟩ = 0 := D.hcLo_zero r0
      have hQ0len : Q0.verts.length = (D.pO ⟨0, by wr_omega⟩).verts.length := rfl
      constructor
      · rintro ⟨j, hj, hjeq⟩
        have hidx : D.xLo ⟨0, by wr_omega⟩ r0 + j < Q0.verts.length := by wr_omega
        rw [List.getD_eq_getElem _ _ hidx] at hjeq
        obtain ⟨t', ht'1, ht'2, ht'lt, ht'eq⟩ := hXmem.mp ⟨D.xLo ⟨0, by wr_omega⟩ r0 + j, by wr_omega, by wr_omega, hQ0len ▸ hidx, hjeq⟩
        dsimp only at ht'1 ht'2
        have hteq : t' = t := (hnd.getElem_inj_iff).mp ht'eq
        wr_omega
      · intro htle
        obtain ⟨k, hk1, hk2, hklt, hkeq⟩ := hXmem.mpr ⟨t, by dsimp only; wr_omega, by dsimp only; exact htle, ht, rfl⟩
        have hklt' : k < Q0.verts.length := hQ0len.symm ▸ hklt
        refine ⟨k - D.xLo ⟨0, by wr_omega⟩ r0, by wr_omega, ?_⟩
        have hidx : D.xLo ⟨0, by wr_omega⟩ r0 + (k - D.xLo ⟨0, by wr_omega⟩ r0) = k := by wr_omega
        rw [hidx, List.getD_eq_getElem _ _ hklt']; exact hkeq
    by_cases hc : ∃ j < D.xHi ⟨0, by wr_omega⟩ r0 + 1 - D.xLo ⟨0, by wr_omega⟩ r0,
        Q0.verts.getD (D.xLo ⟨0, by wr_omega⟩ r0 + j) 0 = target[t]'ht
    · rw [ite_eq_left hc]; exact ⟨fun _ => hcond_iff.mp hc, fun _ => by wr_omega⟩
    · rw [ite_eq_right hc]; exact ⟨fun h => (h rfl).elim, fun h => (hc (hcond_iff.mpr h)).elim⟩

/-! ## Procedure 1: `flatPrepareInnerLabels` -/

/-- Workspace size for `flatPrepareInnerLabels`. -/
def flatPrepSpace (n w rLen : ℕ) : ℕ :=
  7 + 3 * n + 4 * w + 2 * rLen

/-- Time budget for `flatPrepareInnerLabels`. -/
def flatPrepCost (n xLen rLen txLen : ℕ) : ℕ :=
  120 * n + 100 * xLen + 450 * rLen + 1500 * txLen + 2000

/-- Orient `tx` in place to `⟨List.ofFn D.pO⟩`, align `C 0`, and write `D.flatInnerColumnLabels`
into `labOut` (`n` words). -/
wram_def flatPrepareInnerLabels
    (markRingP orientTxP prepRingP readWitP alignRingP buildLabP : ℕ)
    (tx, xPtr, xLen, r0Ptr, r0Len, n, labOut, hp) {
  w := mem[tx]
  w4 := w + w + w + w
  hdr := hp
  mX := hdr + 4
  contacts := mX + n
  wout := contacts + w4
  x0Mark := wout + 3
  rTmp := x0Mark + n
  rDst := rTmp + r0Len
  pathLab := rDst + r0Len
  unused := markRingP(mX, n, xPtr, xLen)
  unused := orientTxP(mX, tx, hdr)
  unused := prepRingP(tx, mX, n, r0Ptr, r0Len, hdr, contacts)
  unused := readWitP(tx, hdr, contacts, n, x0Mark, wout)
  v0 := mem[wout]
  v1 := mem[wout + 1]
  v2 := mem[wout + 2]
  unused := alignRingP(r0Ptr, r0Len, v0, v1, v2, x0Mark, rTmp, rDst)
  unused := buildLabP(tx, hdr, contacts, pathLab, n, rDst, r0Len, labOut)
  return 0
}

/-- Ghost input bundle for `flatPrepareInnerLabels`. -/
structure FlatPrepInput where
  S : Society
  R : Rendition
  T : TracedMap S R
  hR : R.IsRendition S
  arcChoice : Fin R.cells.length → Bool
  s : ℕ
  hs : 0 < s
  C : Fin s → Cycle
  hN : T.IsNest hR C
  P : Transaction
  X : List ℕ
  Y : List ℕ
  D : OrthTransData T hR arcChoice hs hN P X Y P.paths.length

def flatPrepareInnerLabelsSpec (w : ℕ) : Spec FlatPrepInput where
  pre := fun x args =>
    let r0 : Fin x.s := ⟨0, x.hs⟩
    ⨆ (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (labOut : ℕ) (hp : ℕ),
    ⌜args = [tx, xPtr, x.X.length, r0Ptr, (x.C r0).verts.length, x.S.graph.n, labOut, hp] ∧
      x.S.IsValid ∧ IsPlanarWithSegments x.S x.P x.X x.Y ∧ 3 ≤ x.P.paths.length ∧
      tx + x.P.encode.length < 2 ^ w ∧ xPtr + x.X.length < 2 ^ w ∧
      r0Ptr + (x.C r0).verts.length < 2 ^ w ∧ labOut + x.S.graph.n < 2 ^ w ∧
      hp + flatPrepSpace x.S.graph.n x.P.paths.length (x.C r0).verts.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tx x.P.encode * Assn.list xPtr x.X * Assn.list r0Ptr (x.C r0).verts *
      Assn.free labOut x.S.graph.n *
      Assn.free hp (flatPrepSpace x.S.graph.n x.P.paths.length (x.C r0).verts.length)
  post := fun x args ret =>
    let r0 : Fin x.s := ⟨0, x.hs⟩
    ⨆ (tx : ℕ) (xPtr : ℕ) (r0Ptr : ℕ) (labOut : ℕ) (hp : ℕ),
    ⌜args = [tx, xPtr, x.X.length, r0Ptr, (x.C r0).verts.length, x.S.graph.n, labOut, hp] ∧ ret = 0⌝ *
      Assn.list tx (Transaction.encode ⟨List.ofFn x.D.pO⟩) *
      Assn.list xPtr x.X * Assn.list r0Ptr (x.C r0).verts *
      Assn.list labOut x.D.flatInnerColumnLabels *
      Assn.block hp (flatPrepSpace x.S.graph.n x.P.paths.length (x.C r0).verts.length)

private lemma flatPrep_collapse {hp n w rLen : ℕ}
    {mX contacts x0Mark rDst pathLab : List ℕ}
    (hmX : mX.length = n) (hct : contacts.length = 4 * w)
    (hx0 : x0Mark.length = n) (hrD : rDst.length = rLen) (hpL : pathLab.length = n) :
    Assn.block hp 4 *
      Assn.list (hp + 4) mX *
      Assn.list (hp + 4 + n) contacts *
      Assn.block (hp + 4 + n + 4 * w) 3 *
      Assn.list (hp + 4 + n + 4 * w + 3) x0Mark *
      Assn.block (hp + 4 + n + 4 * w + 3 + n) rLen *
      Assn.list (hp + 4 + n + 4 * w + 3 + n + rLen) rDst *
      Assn.list (hp + 4 + n + 4 * w + 3 + n + rLen + rLen) pathLab ≤
      Assn.block hp (flatPrepSpace n w rLen) := by
  have h1 : Assn.list (hp + 4) mX ≤ Assn.block (hp + 4) n := Assn.list_le_block hmX
  have h2 : Assn.list (hp + 4 + n) contacts ≤ Assn.block (hp + 4 + n) (4 * w) := Assn.list_le_block hct
  have h3 : Assn.list (hp + 4 + n + 4 * w + 3) x0Mark ≤
      Assn.block (hp + 4 + n + 4 * w + 3) n := Assn.list_le_block hx0
  have h4 : Assn.list (hp + 4 + n + 4 * w + 3 + n + rLen) rDst ≤
      Assn.block (hp + 4 + n + 4 * w + 3 + n + rLen) rLen := Assn.list_le_block hrD
  have h5 : Assn.list (hp + 4 + n + 4 * w + 3 + n + rLen + rLen) pathLab ≤
      Assn.block (hp + 4 + n + 4 * w + 3 + n + rLen + rLen) n := Assn.list_le_block hpL
  calc _ ≤ Assn.block hp 4 *
        Assn.block (hp + 4) n *
        Assn.block (hp + 4 + n) (4 * w) *
        Assn.block (hp + 4 + n + 4 * w) 3 *
        Assn.block (hp + 4 + n + 4 * w + 3) n *
        Assn.block (hp + 4 + n + 4 * w + 3 + n) rLen *
        Assn.block (hp + 4 + n + 4 * w + 3 + n + rLen) rLen *
        Assn.block (hp + 4 + n + 4 * w + 3 + n + rLen + rLen) n :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le le_rfl h1) h2) le_rfl) h3) le_rfl) h4) h5
    _ = Assn.block hp (flatPrepSpace n w rLen) := by
      rw [je_block_merge (by wr_omega), je_block_merge (by wr_omega), je_block_merge (by wr_omega),
        je_block_merge (by wr_omega), je_block_merge (by wr_omega), je_block_merge (by wr_omega),
        je_block_merge (by wr_omega)]
      exact congrArg (Assn.block hp) (by simp only [flatPrepSpace]; wr_omega)

set_option maxHeartbeats 800000 in
theorem flatPrepareInnerLabels_meets {w : ℕ} {prog : Program}
    {f markRingP orientTxP prepRingP readWitP alignRingP buildLabP : ℕ}
    (hp : prog.procs[f]? = some (flatPrepareInnerLabels markRingP orientTxP prepRingP readWitP alignRingP buildLabP))
    (hmark : Meets w prog markRingP ((flatMarkRingSpec w).withCost fun x _ => 14 * x.1.length + 50 * x.2.length + 80))
    (horient : Meets w prog orientTxP ((flatOrientTransactionSpec w).withCost fun x _ => 300 * x.1.encode.length + 50))
    (hprep : Meets w prog prepRingP ((flatPrepareRingSpec w).withCost fun x _ =>
      14 * x.2.2.1.length + 50 * x.2.1.length + 600 * x.1.encode.length + 180))
    (hwit : Meets w prog readWitP ((flatReadAlignWitnessesSpec w).withCost fun x _ =>
      14 * x.2.1.length + 50 * x.1.encode.length + 450))
    (halign : Meets w prog alignRingP ((flatAlignRingSpec w).withCost fun x _ => 300 * x.1.length + 350))
    (hbuild : Meets w prog buildLabP ((flatBuildColumnLabelsSpec w).withCost fun (P, ring, old, _, _) _ =>
      40 * old.length + 60 * ring.length + 500 * P.encode.length + 300)) :
    Meets w prog f ((flatPrepareInnerLabelsSpec w).withCost fun x _ =>
      flatPrepCost x.S.graph.n x.X.length (x.C ⟨0, x.hs⟩).verts.length x.P.encode.length) := by
  sep_enter ⟨S, R, T, hR, arcChoice, s, hs, C, hN, P, X, Y, D⟩ with
    hS hplanar hw3 htxfit hxfit hr0fit hlabfit hhpfit hw1
  wr_set r0 : Fin s := ⟨0, hs⟩
  wr_set rLen := (C r0).verts.length
  wr_set n := S.graph.n
  let pw := P.paths.length
  wr_set Qtx : Transaction := ⟨List.ofFn D.pO⟩
  wr_set target := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hQtx_len : Qtx.paths.length = pw := by simp [Qtx, pw]
  have hQtx_enc : Qtx.encode.length = P.encode.length := by
    have hmarksX_len : (markSlicePrefix X (List.replicate n 0) 0 X.length).length = n := by
      simp [length_markSlicePrefix]
    have hX_lt : ∀ v ∈ X, v < n := fun v hv => hS.2.2 v (isSegmentList_subset hplanar.2.2.1 v hv)
    have heq := orient_tx_eq_pO D hplanar (markSlicePrefix X (List.replicate n 0) 0 X.length) hmarksX_len
      (fun v hv => by rw [flatMarkRing_getD n X v hv]; split_ifs with hm <;> simp [hm])
    have h1 := congrArg List.length heq
    rw [← h1]
    simp only [Transaction.encode, List.length_cons, flatOrientedPaths_encode_length]
  have hPenc_pos : 0 < P.encode.length := by have := tx_paths_length_le_encode P; wr_omega
  have htx0 : P.encode[0]'hPenc_pos = pw := rfl
  have hX_lt : ∀ v ∈ X, v < n := fun v hv => hS.2.2 v (isSegmentList_subset hplanar.2.2.1 v hv)
  have hr0_lt : ∀ v ∈ (C r0).verts, v < n := fun v hv => (hN.grounded r0).1.2.2.2.2.1 v hv
  have hP_verts : ∀ Q ∈ P.paths, Q.verts ≠ [] ∧ Q.first < n := fun Q hQ => by
    have hQp := hplanar.1.1 Q hQ
    exact ⟨hQp.1.1, hQp.1.2.2.2.1 _ (path_first_mem hQp.1.1)⟩
  have hsp_eq : flatPrepSpace n pw rLen =
      4 + (n + (4 * pw + (3 + (n + (rLen + (rLen + n)))))) := by
    simp only [flatPrepSpace]; wr_omega
  have hhpfit' : hp_1 + (4 + (n + (4 * pw + (3 + (n + (rLen + (rLen + n))))))) < 2 ^ w :=
    hsp_eq ▸ hhpfit
  sep_apply (congrArg (Assn.free hp_1) hsp_eq)
  sep_apply je_free_split hp_1 4 (n + (4 * pw + (3 + (n + (rLen + (rLen + n))))))
  sep_apply je_free_split (hp_1 + 4) n (4 * pw + (3 + (n + (rLen + (rLen + n)))))
  sep_apply je_free_split (hp_1 + 4 + n) (4 * pw) (3 + (n + (rLen + (rLen + n))))
  sep_apply je_free_split (hp_1 + 4 + n + 4 * pw) 3 (n + (rLen + (rLen + n)))
  sep_apply je_free_split (hp_1 + 4 + n + 4 * pw + 3) n (rLen + (rLen + n))
  sep_apply je_free_split (hp_1 + 4 + n + 4 * pw + 3 + n) rLen (rLen + n)
  sep_apply je_free_split (hp_1 + 4 + n + 4 * pw + 3 + n + rLen) rLen n
  sep_apply je_free_le_block hp_1 4
  sep_apply je_free_le_block (hp_1 + 4 + n) (4 * pw)
  sep_apply je_free_le_block (hp_1 + 4 + n + 4 * pw) 3
  sep_step -- w := mem[tx]
  rw [htx0] at hw_1; subst hw_1
  have hpw4 : pw + pw + pw + pw < 2 ^ w := by dsimp only [pw, flatPrepSpace] at *; wr_omega
  sep_step -- w4 := w + w + w + w
  have hw4_eq : w4 = 4 * pw := by wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- 1. markRingP(mX, n, xPtr, xLen)
  have hmX_free : Assn.free (hp_1 + 4) n = Assn.list (hp_1 + 4) (List.replicate n 0) := rfl
  sep_apply hmX_free
  sep_step from (List.replicate n 0, X)
  simp only [List.length_replicate]
  wr_set marksX := markSlicePrefix X (List.replicate n 0) 0 X.length
  have hmarksX_len : marksX.length = n := by simp [marksX, length_markSlicePrefix]
  -- 2. orientTxP(mX, tx, hdr)
  have hP_verts' : ∀ Q ∈ P.paths, Q.verts ≠ [] ∧ Q.first < marksX.length := fun Q hQ => by
    rw [hmarksX_len]; exact hP_verts Q hQ
  sep_step from (P, marksX)
  have hQtx_eq := orient_tx_eq_pO D hplanar marksX hmarksX_len
    (fun v hv => by rw [flatMarkRing_getD n X v hv]; split_ifs with hm <;> simp [hm])
  rw [hQtx_eq]
  -- 3. prepRingP(tx, mX, n, r0Ptr, r0Len, hdr, contacts)
  have hprep_bounds : ∀ i (hi : i < Qtx.paths.length),
      let Q := Qtx.paths[i]'hi
      let b := D.flatContactBounds r0 i
      b.1 < b.2.1 ∧ b.2.1 < b.2.2.1 ∧ b.2.2.1 < b.2.2.2 ∧
      b.2.2.2 ≤ Q.verts.length ∧ (∀ v ∈ Q.verts, v < marksX.length) ∧
      ∀ j < Q.verts.length, Q.verts.getD j 0 ∈ (C r0).verts ↔
        (b.1 ≤ j ∧ j < b.2.1) ∨ (b.2.2.1 ≤ j ∧ j < b.2.2.2) := by
    intro i hi
    have hiw : i < P.paths.length := by simpa only [Qtx, List.length_ofFn] using hi
    let idx : Fin P.paths.length := ⟨i, hiw⟩
    dsimp only
    simp only [Qtx, List.getElem_ofFn, OrthTransData.flatContactBounds, hiw, ↓reduceDIte]
    obtain ⟨hab, hbc, hcd, hdn⟩ := D.flatTwoContacts_bounds idx r0
    refine ⟨hab, hbc, hcd, hdn, fun v hv => hmarksX_len ▸ (D.hpO_path idx).1.2.2.2.1 v hv, ?_⟩
    intro j hj
    rw [List.getD_eq_getElem _ _ hj, D.hxy_mem_C idx r0 j hj]; dsimp only [idx] at *; wr_omega
  have hr0_lt' : ∀ v ∈ (C r0).verts, v < marksX.length := fun v hv => hmarksX_len.symm ▸ hr0_lt v hv
  sep_step from (Qtx, (C r0).verts, marksX, D.flatContactBounds r0)
  wr_set marksR0 := markSlicePrefix (C r0).verts (List.replicate marksX.length 0) 0 (C r0).verts.length
  have hmarksR0_len : marksR0.length = n := by simp [marksR0, length_markSlicePrefix, hmarksX_len]
  -- 4. readWitP(tx, hdr, contacts, n, x0Mark, wout)
  have hx0_free : Assn.free (hp_1 + 4 + n + 4 * pw + 3) n = Assn.list x0Mark (List.replicate n 0) := by
    rw [show x0Mark = hp_1 + 4 + n + 4 * pw + 3 by wr_omega]; rfl
  sep_apply hx0_free
  have hwit_bounds : ∀ i < 3,
      let Q := Qtx.paths.getD i ⟨[], []⟩
      (D.flatContactBounds r0 i).1 < (D.flatContactBounds r0 i).2.1 ∧
      (D.flatContactBounds r0 i).2.1 ≤ Q.verts.length ∧
      ∀ v ∈ Q.verts, v < (List.replicate n 0).length := by
    intro i hi3
    have hiw : i < P.paths.length := by wr_omega
    have hget : Qtx.paths.getD i ⟨[], []⟩ = D.pO ⟨i, hiw⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [Qtx, hiw])]; simp [Qtx]
    dsimp only; rw [hget]
    simp only [OrthTransData.flatContactBounds, hiw, ↓reduceDIte, List.length_replicate]
    have ho := D.hxy_ord ⟨i, hiw⟩ r0
    exact ⟨by wr_omega, by wr_omega, fun v hv => (D.hpO_path ⟨i, hiw⟩).1.2.2.2.1 v hv⟩
  sep_step from (Qtx, List.replicate n 0, D.flatContactBounds r0)
  have hQ0 : Qtx.paths.getD 0 ⟨[], []⟩ = D.pO ⟨0, by wr_omega⟩ := by
    rw [List.getD_eq_getElem _ _ (by simp [Qtx]; wr_omega)]; simp [Qtx]
  have hQ1 : Qtx.paths.getD 1 ⟨[], []⟩ = D.pO ⟨1, by wr_omega⟩ := by
    rw [List.getD_eq_getElem _ _ (by simp [Qtx]; wr_omega)]; simp [Qtx]
  have hQ2 : Qtx.paths.getD 2 ⟨[], []⟩ = D.pO ⟨2, by wr_omega⟩ := by
    rw [List.getD_eq_getElem _ _ (by simp [Qtx]; wr_omega)]; simp [Qtx]
  have hb0 : D.flatContactBounds r0 0 =
      (D.xLo ⟨0, by wr_omega⟩ r0, D.xHi ⟨0, by wr_omega⟩ r0 + 1, D.yLo ⟨0, by wr_omega⟩ r0, D.yHi ⟨0, by wr_omega⟩ r0 + 1) := by
    simp [OrthTransData.flatContactBounds, show 0 < P.paths.length by wr_omega]
  have hb1 : D.flatContactBounds r0 1 =
      (D.xLo ⟨1, by wr_omega⟩ r0, D.xHi ⟨1, by wr_omega⟩ r0 + 1, D.yLo ⟨1, by wr_omega⟩ r0, D.yHi ⟨1, by wr_omega⟩ r0 + 1) := by
    simp [OrthTransData.flatContactBounds, show 1 < P.paths.length by wr_omega]
  have hb2 : D.flatContactBounds r0 2 =
      (D.xLo ⟨2, by wr_omega⟩ r0, D.xHi ⟨2, by wr_omega⟩ r0 + 1, D.yLo ⟨2, by wr_omega⟩ r0, D.yHi ⟨2, by wr_omega⟩ r0 + 1) := by
    simp [OrthTransData.flatContactBounds, show 2 < P.paths.length by wr_omega]
  simp only [hQ0, hQ1, hQ2, hb0, hb1, hb2, List.length_replicate]
  wr_set v0w := (D.pO ⟨0, by wr_omega⟩).verts.getD (D.xLo ⟨0, by wr_omega⟩ r0) 0
  wr_set v1w := (D.pO ⟨1, by wr_omega⟩).verts.getD (D.xLo ⟨1, by wr_omega⟩ r0) 0
  wr_set v2w := (D.pO ⟨2, by wr_omega⟩).verts.getD (D.xLo ⟨2, by wr_omega⟩ r0) 0
  wr_set x0M := flatLabelSlicePrefix (D.pO ⟨0, by wr_omega⟩).verts (List.replicate n 0)
    (D.xLo ⟨0, by wr_omega⟩ r0) 1 (D.xHi ⟨0, by wr_omega⟩ r0 + 1 - D.xLo ⟨0, by wr_omega⟩ r0)
  have hwout_list : Assn.list (contacts + w4) [v0w, v1w, v2w] =
      (contacts + w4 ↦ v0w) * (contacts + w4 + 1 ↦ v1w) * (contacts + w4 + 2 ↦ v2w) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]
    rw [show (1 + 1 : ℕ) = 2 by rfl]; ac_rfl
  sep_apply hwout_list
  sep_step; sep_step; sep_step
  have hwout_blk : (contacts + w4 ↦ v0w) * (contacts + w4 + 1 ↦ v1w) * (contacts + w4 + 2 ↦ v2w) ≤
      Assn.block (contacts + w4) 3 := by
    calc _ ≤ Assn.block (contacts + w4) 1 * Assn.block (contacts + w4 + 1) 1 * Assn.block (contacts + w4 + 2) 1 :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (je_pt_le_block _ _) (je_pt_le_block _ _)) (je_pt_le_block _ _)
      _ = Assn.block (contacts + w4) 3 := by rw [je_block_merge rfl, je_block_merge (by wr_omega)]
  sep_apply hwout_blk
  -- 5. alignRingP(r0Ptr, r0Len, v0, v1, v2, x0Mark, rTmp, rDst)
  have hrTmp_free : Assn.free (hp_1 + 4 + n + 4 * pw + 3 + n) rLen =
      Assn.list (x0Mark + n) (List.replicate rLen 0) := by
    rw [show x0Mark + n = hp_1 + 4 + n + 4 * pw + 3 + n by wr_omega]; rfl
  have hrDst_free : Assn.free (hp_1 + 4 + n + 4 * pw + 3 + n + rLen) rLen = Assn.list rDst (List.replicate rLen 0) := by
    rw [show rDst = hp_1 + 4 + n + 4 * pw + 3 + n + rLen by wr_omega]; rfl
  sep_apply hrTmp_free
  sep_apply hrDst_free
  obtain ⟨htL3, hrot⟩ := ring0_rot_or_rev_aligned D hw3
  obtain ⟨hnd, hv0m, hv1m, hv2m, h01, h12, hx0b, hhi_ex⟩ := align_ring0_witnesses D hw3
  sep_step from ((C r0).verts, target, v0w, v1w, v2w, x0M, List.replicate rLen 0, List.replicate rLen 0)
  -- 6. buildLabP(tx, hdr, contacts, pathLab, n, rDst, r0Len, labOut)
  have hpL_free : Assn.free (hp_1 + 4 + n + 4 * pw + 3 + n + rLen + rLen) n =
      Assn.list (rDst + rLen) (List.replicate n 0) := by
    rw [show rDst + rLen = hp_1 + 4 + n + 4 * pw + 3 + n + rLen + rLen by wr_omega]; rfl
  have hlab_free : Assn.free labOut n = Assn.list labOut (List.replicate n 0) := rfl
  sep_apply hpL_free
  sep_apply hlab_free
  have htarget_len : target.length = rLen := by
    rcases hrot with ⟨k, hk | hk⟩ <;> have hlen := congrArg List.length hk <;>
      simp only [List.length_rotate, List.length_reverse] at hlen <;> simpa [target, rLen] using hlen.symm
  have htarget_lt : ∀ v ∈ target, v < (List.replicate n 0).length := fun v hv => by
    rw [List.length_replicate]
    exact (hN.grounded r0).1.2.2.2.2.1 v ((D.hringCyc_verts r0 v).mp (List.mem_rotate.mp hv))
  have hbuild_paths : ∀ i (hi : i < Qtx.paths.length),
      (D.flatContactBounds r0 i).1 ≤ (D.flatContactBounds r0 i).2.2.2 ∧
      (D.flatContactBounds r0 i).2.2.2 ≤ (Qtx.paths[i]'hi).verts.length ∧
      ∀ v ∈ (Qtx.paths[i]'hi).verts, v < (List.replicate n 0).length := fun i hi => by
    have hiw : i < P.paths.length := by simpa only [Qtx, List.length_ofFn] using hi
    simp only [Qtx, List.getElem_ofFn, OrthTransData.flatContactBounds, hiw, ↓reduceDIte, List.length_replicate]
    have ho := D.hxy_ord ⟨i, hiw⟩ r0
    exact ⟨by wr_omega, by wr_omega, fun v hv => (D.hpO_path ⟨i, hiw⟩).1.2.2.2.1 v hv⟩
  sep_step from (Qtx, target, List.replicate n 0, List.replicate n 0, D.flatContactBounds r0)
  -- Identify output with `D.flatInnerColumnLabels` and collapse workspace
  have hinner_eq : flatLabelTransactionPrefix Qtx (List.replicate (List.replicate n 0).length 0)
      (D.flatContactBounds r0) Qtx.paths.length = D.flatInnerPathLabels := by
    simp only [Qtx, List.length_replicate, List.length_ofFn, OrthTransData.flatInnerPathLabels]; rfl
  have hcol_eq : flatRingLabelsPrefix target
      (flatLabelTransactionPrefix Qtx (List.replicate (List.replicate n 0).length 0)
        (D.flatContactBounds r0) Qtx.paths.length)
      (flatLabelTransactionPrefix Qtx (List.replicate (List.replicate n 0).length 0)
        (D.flatContactBounds r0) Qtx.paths.length) target.length =
      D.flatInnerColumnLabels := by
    rw [hinner_eq]; rfl
  rw [hcol_eq]
  have hcol_ws := flatPrep_collapse (hp := hp_1) (n := n) (w := pw) (rLen := rLen)
    (mX := marksR0) (contacts := flatContactWords (D.flatContactBounds r0) Qtx.paths.length)
    (x0Mark := x0M) (rDst := target) (pathLab := flatLabelTransactionPrefix Qtx (List.replicate (List.replicate n 0).length 0) (D.flatContactBounds r0) Qtx.paths.length)
    hmarksR0_len (by rw [flatContactWords_length, hQtx_len])
    (by simp [x0M, flatLabelSlicePrefix_length]) htarget_len (by rw [hinner_eq]; exact D.flatInnerPathLabels_length)
  have hws' : Assn.block hp_1 4 *
      Assn.list (hp_1 + 4) marksR0 *
      Assn.list contacts (flatContactWords (D.flatContactBounds r0) Qtx.paths.length) *
      Assn.block (contacts + w4) 3 *
      Assn.list x0Mark x0M *
      Assn.block (x0Mark + n) (C r0).verts.length *
      Assn.list rDst target *
      Assn.list (rDst + rLen) (flatLabelTransactionPrefix Qtx (List.replicate (List.replicate n 0).length 0)
        (D.flatContactBounds r0) Qtx.paths.length) ≤
      Assn.block hp_1 (flatPrepSpace n pw rLen) := by
    have he4 : contacts + w4 = hp_1 + 4 + n + 4 * pw := by wr_omega
    have he3 : contacts = hp_1 + 4 + n := by wr_omega
    have he6 : x0Mark + n = hp_1 + 4 + n + 4 * pw + 3 + n := by wr_omega
    have he5 : x0Mark = hp_1 + 4 + n + 4 * pw + 3 := by wr_omega
    have he8 : rDst + rLen = hp_1 + 4 + n + 4 * pw + 3 + n + rLen + rLen := by wr_omega
    have he7 : rDst = hp_1 + 4 + n + 4 * pw + 3 + n + rLen := by wr_omega
    rw [he4, he3, he6, he5, he8, he7]
    exact hcol_ws
  sep_apply hws'
  sep_run
  dsimp only [flatPrepCost, rLen, n, pw]
  rw [hmarksX_len, hQtx_enc, htarget_len, List.length_replicate]
  wr_omega

/-! ## Procedure 2: `flatRunForestPass` -/

/-- Workspace size for one forest pass (`inducedSubgraph` + `incBuild` + `flatGatherLabels` +
`flatForestSearch`). -/
def flatForestPassSpace (n m : ℕ) : ℕ :=
  21 * n + 9 * m + 8

/-- Time budget for one forest pass at linkage order `q`. -/
def flatForestPassCost (q n m : ℕ) : ℕ :=
  (20000 * (4 * q + 1) + 1000) * (n + m + 1)

/-- Run one Gallai forest pass on `inducedGraph G M_U` and lift the resulting vertex cut mask back
to `0 .. n - 1` in `zOut`, writing the blocked column mask into `blkOut`. -/
wram_def flatRunForestPass (indP incP gatherP forestP liftP : ℕ)
    (g, maskU, origLab, cols, blkOut, zOut, hp) {
  n := mem[g]
  m := mem[g + 1]
  m2 := m + m
  pInd := hp
  pInc := indP(g, maskU, pInd)
  nc := mem[pInd]
  mc := mem[pInd + 1]
  ov := pInd + 2 + m2
  unused := incP(pInd, pInc)
  pLab := pInc + n + 1 + m2 + m2
  unused := gatherP(origLab, ov, pLab, nc)
  fp := pLab + n
  kp := fp + n
  ap := kp + n
  src := ap + n
  tgt := src + n
  blk := tgt + n
  work := blk + n
  out := work + n + n
  h := out + n
  tl := h + n + n + 1 + m2 + n + n + 1
  th := tl + n
  tv := th + n
  tw := tv + n
  pair := tw + n
  kind := pair + 2
  unused := forestP(pInd + 2, mc, pInc, pInc + nc + 1, nc, fp, kp, ap, pLab, blkOut, cols,
    src, tgt, blk, work, out, h, tl, th, tv, tw, pair, kind)
  unused := liftP(ov, src, nc, zOut, n)
  return 0
}

def flatRunForestPassSpec (w : ℕ) (G : Graph) (cols q : ℕ) (origLab : List ℕ)
    (M_U : List ℕ) (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ)) : Spec Unit where
  pre := fun _ args =>
    let H := inducedGraph G M_U
    let labH := flatWriteMaskPrefix (fun i => origLab.getD ((inducedOrigV G M_U).getD i 0) 0)
      (List.replicate H.n 0) H.n
    ⨆ (g : ℕ) (mu : ℕ) (ol : ℕ) (blkOut : ℕ) (zOut : ℕ) (hp : ℕ),
    ⌜args = [g, mu, ol, cols, blkOut, zOut, hp] ∧ G.IsValid ∧
      M_U.length = G.n ∧ origLab.length = G.n ∧
      H.IsValid ∧ 0 < cols ∧ labH.length = H.n ∧
      (∀ u < H.n, labH.getD u 0 ≤ cols) ∧
      (∀ u < H.n, ∀ i : Fin cols, u ∈ parts i ↔ labH.getD u 0 = i.1 + 1) ∧
      (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
      (∀ X ∈ 𝒜, ∃ k : Fin (cols - 1), X = parts ⟨k.1, by wr_omega⟩ ∪ parts ⟨k.1 + 1, by wr_omega⟩) ∧
      (∀ u < H.n, labH.getD u 0 ≠ 0 ↔ u ∈ unionFamily 𝒜) ∧
      (¬ ∃ ℛ : Finset (List ℕ), IsFamilyLinkage H.adj 𝒜 ℛ ∧ ℛ.card = q) ∧
      cols ≤ H.n ∧
      g + G.encode.length < 2 ^ w ∧ mu + G.n < 2 ^ w ∧ ol + G.n < 2 ^ w ∧
      blkOut + cols < 2 ^ w ∧ zOut + G.n < 2 ^ w ∧
      hp + flatForestPassSpace G.n G.m < 2 ^ w ∧ cols + 1 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.list mu M_U * Assn.list ol origLab *
      Assn.free blkOut cols * Assn.free zOut G.n *
      Assn.free hp (flatForestPassSpace G.n G.m)
  post := fun _ args ret =>
    let H := inducedGraph G M_U
    let labH := flatWriteMaskPrefix (fun i => origLab.getD ((inducedOrigV G M_U).getD i 0) 0)
      (List.replicate H.n 0) H.n
    ⨆ (g : ℕ) (mu : ℕ) (ol : ℕ) (blkOut : ℕ) (zOut : ℕ) (hp : ℕ)
      (next : FlatForestState H cols) (mask : List ℕ),
    ⌜args = [g, mu, ol, cols, blkOut, zOut, hp] ∧ ret = 0 ∧
      next.Represents parts ∧
      next.forest.adj.IsAcyclic ∧
      (∀ v ∈ next.forest.verts, 1 ≤ next.forest.deg v ∧ next.forest.deg v ≤ 3) ∧
      (∀ v ∈ next.forest.verts, next.forest.deg v = 1 ↔ v ∈ unionFamily 𝒜) ∧
      (∀ X ∈ 𝒜, (next.forest.leaves ∩ X).card ≤ 1) ∧
      mask.length = H.n ∧ markSet mask = (↑(next.forest.leaves ∪ next.forest.deg3Verts) : Set ℕ) ∧
      (next.forest.leaves ∪ next.forest.deg3Verts).card < 4 * q ∧
      ((Finset.univ : Finset (Fin cols)).filter fun j => next.columns.getD j.1 0 ≠ 0).card < 12 * q ∧
      (∀ (a b : ℕ) (p : H.adj.Walk a b), p.IsPath → 0 < p.length →
        (∀ v ∈ p.support, v < H.n) →
        (∀ v ∈ p.support, v ≠ a → v ≠ b → v ∉ unionFamily 𝒜) →
        (∀ v ∈ p.support, v ∉ next.forest.leaves ∪ next.forest.deg3Verts) →
        ∀ i j : Fin cols, labH.getD a 0 = i.1 + 1 → labH.getD b 0 = j.1 + 1 →
          SeqIndep i j → next.columns.getD i.1 0 ≠ 0 ∨ next.columns.getD j.1 0 ≠ 0)⌝ *
      Assn.list g G.encode * Assn.list mu M_U * Assn.list ol origLab *
      Assn.list blkOut next.columns *
      Assn.list zOut (flatLiftMask G.n (inducedOrigV G M_U) mask) *
      Assn.block hp (flatForestPassSpace G.n G.m)

private lemma subGraphAssn_le_block {h n m : ℕ} {H : Graph} {origV origE : List ℕ}
    (hn : H.n ≤ n) (hm : H.m ≤ m) (hov : origV.length = H.n) (hoe : origE.length = H.m) :
    (h ↦ H.n) * (h + 1 ↦ H.m) * Assn.list (h + 2) (edgeCells H.edges) *
      Assn.block (h + 1 + 1 + (H.m + H.m)) (m + m - (H.m + H.m)) *
      Assn.list (h + 2 + (m + m)) origV *
      Assn.block (h + 2 + (m + m) + origV.length) (n - origV.length) *
      Assn.list (h + 2 + (m + m) + n) origE *
      Assn.block (h + 2 + (m + m) + n + origE.length) (m - origE.length) *
      Assn.block (h + 1 + 1 + (m + m) + n + m) n ≤
      Assn.block h (1 + 1 + (m + m) + n + m + n) := by
  have he_len : (edgeCells H.edges).length = H.m + H.m := length_edgeCells H.edges
  have h1 : (h ↦ H.n) * (h + 1 ↦ H.m) * Assn.list (h + 2) (edgeCells H.edges) ≤
      Assn.block h (2 + (H.m + H.m)) := by
    calc _ ≤ Assn.block h 1 * Assn.block (h + 1) 1 * Assn.block (h + 2) (H.m + H.m) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (je_pt_le_block _ _) (je_pt_le_block _ _))
          (Assn.list_le_block he_len)
      _ = Assn.block h (2 + (H.m + H.m)) := by
        rw [je_block_merge rfl, je_block_merge (by wr_omega)]
  calc _ ≤ Assn.block h (2 + (H.m + H.m)) *
        Assn.block (h + 1 + 1 + (H.m + H.m)) (m + m - (H.m + H.m)) *
        Assn.block (h + 2 + (m + m)) origV.length *
        Assn.block (h + 2 + (m + m) + origV.length) (n - origV.length) *
        Assn.block (h + 2 + (m + m) + n) origE.length *
        Assn.block (h + 2 + (m + m) + n + origE.length) (m - origE.length) *
        Assn.block (h + 1 + 1 + (m + m) + n + m) n :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 le_rfl)
          (Assn.list_le_block rfl)) le_rfl) (Assn.list_le_block rfl)) le_rfl) le_rfl
    _ = Assn.block h (1 + 1 + (m + m) + n + m + n) := by
      rw [je_block_merge (by wr_omega), je_block_merge (by wr_omega), je_block_merge (by wr_omega),
        je_block_merge (by wr_omega), je_block_merge (by wr_omega), je_block_merge (by wr_omega)]
      exact congrArg (Assn.block h) (by wr_omega)

set_option maxHeartbeats 2400000 in
theorem flatRunForestPass_meets {w : ℕ} {prog : Program}
    {f indP incP gatherP forestP liftP : ℕ}
    (hp : prog.procs[f]? = some (flatRunForestPass indP incP gatherP forestP liftP))
    (G : Graph) (cols q : ℕ) (origLab M_U : List ℕ)
    (parts : Fin cols → Finset ℕ) (𝒜 : Finset (Finset ℕ))
    (hind : Meets w prog indP ((inducedSubgraphSpec w).withCost fun x _ =>
      50 * x.1.n + 110 * x.1.m + 115))
    (hinc : Meets w prog incP ((incBuildSpec w).withCost fun x _ =>
      181 * x.1.m + 30 * x.1.n + 140))
    (hgather : Meets w prog gatherP ((flatGatherLabelsSpec w).withCost fun x _ =>
      50 * x.2.1.length + 50))
    (hforest : Meets w prog forestP ((flatForestSearchSpec w (inducedGraph G M_U) cols q
        (flatWriteMaskPrefix (fun i => origLab.getD ((inducedOrigV G M_U).getD i 0) 0)
          (List.replicate (inducedGraph G M_U).n 0) (inducedGraph G M_U).n)
        parts 𝒜).withCost fun _ _ =>
      (20000 * (4 * q + 1) + 250) * ((inducedGraph G M_U).n + (inducedGraph G M_U).m + 1)))
    (hlift : Meets w prog liftP ((flatLiftMaskSpec w).withCost fun x _ =>
      14 * x.1 + 50 * x.2.1.length + 50)) :
    Meets w prog f ((flatRunForestPassSpec w G cols q origLab M_U parts 𝒜).withCost fun _ _ =>
      flatForestPassCost q G.n G.m) := by
  sep_enter _ with hG hMlen hOLlen hHvalid hcols hlabLen hlabCap hparts hdisj hfam hterm
    hNo hcolLE hgfit hmufit holfit hblkfit hzfit hhpfit hcolFit hw3
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set n := G.n
  wr_set m := G.m
  wr_set H := inducedGraph G M_U
  wr_set origV := inducedOrigV G M_U
  wr_set origE := inducedOrigE G M_U
  wr_set labH := flatWriteMaskPrefix (fun i => origLab.getD (origV.getD i 0) 0) (List.replicate H.n 0) H.n
  have hHn : H.n ≤ n := subOrigV_length_le n (markPred M_U)
  have hHm : H.m ≤ m := by
    rw [show H = inducedGraph G M_U from rfl, inducedGraph, subGraph_m]
    exact subOrigE_length_le G (inducedEdgePred M_U)
  have hovLen : origV.length = H.n := rfl
  have hoeLen : origE.length = H.m := by
    rw [show H = inducedGraph G M_U from rfl, inducedGraph, subGraph_m]; rfl
  have hGenc_len : G.encode.length = 2 + (m + m) := by have := graph_encode_length G; wr_omega
  have hG0 : G.encode[0]'(by wr_omega) = n := rfl
  have hG1 : G.encode[1]'(by wr_omega) = m := rfl
  have hHenc_len : H.encode.length = 2 + (H.m + H.m) := by have := graph_encode_length H; wr_omega
  wr_set sInd := 1 + 1 + (m + m) + n + m + n
  wr_set sInc := n + 1 + (m + m) + (m + m)
  wr_set sIncH := H.n + 1 + (H.m + H.m) + (H.m + H.m)
  wr_set sH := 4 * n + 2 * m + 2
  wr_set sHH := H.n + (H.n + 1) + (H.m + H.m) + H.n + H.n + 1
  -- Split only into 4 coarse chunks before running `indP`, `incP`, `gatherP` and pointer arithmetic
  have hsp_coarse : flatForestPassSpace n m =
      sInd + (sIncH + ((sInc - sIncH) + (n + (17 * n + 2 * m + 5)))) := by
    simp only [flatForestPassSpace, sInd, sInc, sIncH]; wr_omega
  sep_apply (congrArg (Assn.free hp_1) hsp_coarse)
  sep_apply je_free_split hp_1 sInd _
  sep_apply je_free_split (hp_1 + sInd) sIncH _
  sep_apply je_free_split (hp_1 + sInd + sIncH) (sInc - sIncH) _
  wr_set aLab := hp_1 + sInd + sIncH + (sInc - sIncH)
  have haLab_eq : aLab = hp_1 + sInd + sInc := by dsimp only [aLab, sInc, sIncH]; wr_omega
  sep_apply je_free_split aLab n (17 * n + 2 * m + 5)
  -- Pull tanks for `inducedSubgraph` and `incBuild`
  apply je_pull_free_to_tank (a := hp_1) (n := sInd)
  apply je_pull_free_to_tank (a := hp_1 + sInd) (n := sIncH)
  sep_step; rw [hG0] at hn_1; subst hn_1
  sep_step; rw [hG1] at hm_1; subst hm_1
  sep_step; sep_step
  have hind_tank : Assn.tank hp_1 sInd = Assn.tank hp_1 (sInd + 0) := by simp
  sep_apply hind_tank
  sep_step from (G, M_U, 0) -- pInc := indP(g, maskU, pInd)
  unfold subGraphAssn
  have hH_split := je_graph_encode_split hp_1 H
  sep_apply hH_split
  sep_step -- nc := mem[pInd]
  sep_step -- mc := mem[pInd + 1]
  sep_step -- ov := pInd + 2 + m2
  sep_apply hH_split.symm
  have hinc_tank : Assn.tank (hp_1 + sInd) sIncH = Assn.tank pInc (sIncH + 0) := by
    rw [show pInc = hp_1 + sInd by simp only [sInd]; wr_omega]; simp
  sep_apply hinc_tank
  sep_step from (H, 0) -- incP(pInd, pInc)
  sep_apply hH_split
  sep_step -- pLab := pInc + n + 1 + m2 + m2
  -- Split `aLab` into `H.n` + `(n - H.n)` for `flatGatherLabels`
  have hpLab_eq : pLab = aLab := by dsimp [aLab, sInd, sInc, sIncH]; wr_omega
  have hsplit_n : ∀ p : ℕ, Assn.free p n = Assn.free p H.n * Assn.free (p + H.n) (n - H.n) := fun p => by
    rw [← je_free_split, Nat.add_sub_cancel' hHn]
  sep_apply hsplit_n aLab
  have hlab_init : Assn.free aLab H.n = Assn.list pLab (List.replicate H.n 0) := by rw [hpLab_eq]; rfl
  sep_apply hlab_init
  have hov_lt : ∀ v ∈ origV, v < origLab.length := fun v hv => by
    rw [hOLlen]
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
    have hlt : origV.getD i 0 < n := (subOrigV_getD_lt_and_pred hi).1
    rwa [List.getD_eq_getElem _ _ hi] at hlt
  sep_step from (origLab, origV, List.replicate H.n 0) -- gatherP
  -- Prepare all workspace pointers for `flatForestSearch` (heap still small!)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Now split `Assn.free (aLab + n) (17 * n + 2 * m + 5)` into the 15 buffers right before `forestP`
  have hrest_eq : 17 * n + 2 * m + 5 =
      n + (n + (n + (n + (n + (n + (2 * n + (n + (sH + (n + (n + (n + (n + (2 + 1))))))))))))) := by
    simp only [sH]; wr_omega
  sep_apply (congrArg (Assn.free (aLab + n)) hrest_eq)
  sep_apply je_free_split (aLab + n) n _
  sep_apply je_free_split (aLab + n + n) n _
  sep_apply je_free_split (aLab + n + n + n) n _
  sep_apply je_free_split (aLab + n + n + n + n) n _
  sep_apply je_free_split (aLab + n + n + n + n + n) n _
  sep_apply je_free_split (aLab + n + n + n + n + n + n) n _
  sep_apply je_free_split (aLab + n + n + n + n + n + n + n) (2 * n) _
  sep_apply je_free_split (aLab + n + n + n + n + n + n + n + 2 * n) n _
  sep_apply je_free_split (aLab + n + n + n + n + n + n + n + 2 * n + n) sH _
  sep_apply je_free_split (aLab + n + n + n + n + n + n + n + 2 * n + n + sH) n _
  sep_apply je_free_split (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n) n _
  sep_apply je_free_split (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n) n _
  sep_apply je_free_split (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n + n) n _
  sep_apply je_free_split (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n + n + n) 2 1
  have hsplit_work : Assn.free (aLab + n + n + n + n + n + n + n) (2 * n) =
      Assn.free (aLab + n + n + n + n + n + n + n) (H.n + H.n) *
      Assn.free (aLab + n + n + n + n + n + n + n + (H.n + H.n)) (2 * n - (H.n + H.n)) := by
    rw [← je_free_split, Nat.add_sub_cancel' (by wr_omega)]
  have hsplit_h : Assn.free (aLab + n + n + n + n + n + n + n + 2 * n + n) sH =
      Assn.free (aLab + n + n + n + n + n + n + n + 2 * n + n) sHH *
      Assn.free (aLab + n + n + n + n + n + n + n + 2 * n + n + sHH) (sH - sHH) := by
    rw [← je_free_split, Nat.add_sub_cancel' (by dsimp [sH, sHH]; wr_omega)]
  sep_apply hsplit_n (aLab + n)
  sep_apply hsplit_n (aLab + n + n)
  sep_apply hsplit_n (aLab + n + n + n)
  sep_apply hsplit_n (aLab + n + n + n + n)
  sep_apply hsplit_n (aLab + n + n + n + n + n)
  sep_apply hsplit_n (aLab + n + n + n + n + n + n)
  sep_apply hsplit_work
  sep_apply hsplit_n (aLab + n + n + n + n + n + n + n + 2 * n)
  sep_apply hsplit_h
  sep_apply hsplit_n (aLab + n + n + n + n + n + n + n + 2 * n + n + sH)
  sep_apply hsplit_n (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n)
  sep_apply hsplit_n (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n)
  sep_apply hsplit_n (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n + n)
  sep_apply je_free_le_block blkOut cols
  sep_apply je_free_le_block (aLab + n) H.n
  sep_apply je_free_le_block (aLab + n + n) H.n
  sep_apply je_free_le_block (aLab + n + n + n) H.n
  sep_apply je_free_le_block (aLab + n + n + n + n) H.n
  sep_apply je_free_le_block (aLab + n + n + n + n + n) H.n
  sep_apply je_free_le_block (aLab + n + n + n + n + n + n) H.n
  sep_apply je_free_le_block (aLab + n + n + n + n + n + n + n) (H.n + H.n)
  sep_apply je_free_le_block (aLab + n + n + n + n + n + n + n + 2 * n) H.n
  sep_apply je_free_le_block (aLab + n + n + n + n + n + n + n + 2 * n + n) sHH
  sep_apply je_free_le_block (aLab + n + n + n + n + n + n + n + 2 * n + n + sH) H.n
  sep_apply je_free_le_block (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n) H.n
  sep_apply je_free_le_block (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n) H.n
  sep_apply je_free_le_block (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n + n) H.n
  sep_apply je_free_le_block (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n + n + n) 2
  sep_apply je_free_le_block (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n + n + n + 2) 1
  -- Split `incAssn` to expose `Assn.adj pInc (pInc + H.n + 1) H.n (incNbrList H)`
  sep_apply Wram.incAssn_eq
  have hst_inc : start (incNbrList H) H.n = H.m + H.m := Wram.start_incNbrList_eq hHvalid
  -- Run `flatForestSearch`
  sep_step from () with hrep hacyc hdeg hleaf hfamLeaf hmaskLen hmaskSet hcutCard hblkCard hhit
  -- Collapse the 16 forest workspace buffers pairwise immediately (2-atom `sep_apply`s!)
  have mList : ∀ (p q : ℕ) (xs : List ℕ), p = q → xs.length = H.n →
      Assn.list p xs * Assn.free (q + H.n) (n - H.n) ≤ Assn.block q n := fun p q xs hpq hxl => by
    subst hpq
    calc _ ≤ Assn.block p H.n * Assn.block (p + H.n) (n - H.n) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block hxl) (je_free_le_block _ _)
      _ = Assn.block p n := by rw [je_block_merge rfl]; congr 1; wr_omega
  have mBlk : ∀ (p q k tot : ℕ), p = q → k ≤ tot →
      Assn.block p k * Assn.free (q + k) (tot - k) ≤ Assn.block q tot := fun p q k tot hpq hkt => by
    subst hpq
    calc _ ≤ Assn.block p k * Assn.block (p + k) (tot - k) :=
        Assn.mul_le_mul_of_le le_rfl (je_free_le_block _ _)
      _ = Assn.block p tot := by rw [je_block_merge rfl]; congr 1; wr_omega
  -- Collapse all buffers except `src` (which `liftP` needs!)
  sep_apply mList pLab aLab labH hpLab_eq hlabLen
  sep_apply mList (pLab + n) (aLab + n) next.parents (by wr_omega) hrep.1
  sep_apply mList kp (aLab + n + n) next.kids (by wr_omega) hrep.2.1
  sep_apply mList (kp + n) (aLab + n + n + n) next.active (by wr_omega) hrep.2.2.1
  sep_apply mBlk (src + n) (aLab + n + n + n + n + n) H.n n (by wr_omega) hHn
  sep_apply mList blk (aLab + n + n + n + n + n + n) next.barrier (by wr_omega) hrep.2.2.2.2.1
  sep_apply mBlk (blk + n) (aLab + n + n + n + n + n + n + n) (H.n + H.n) (2 * n) (by wr_omega) (by wr_omega)
  sep_apply mBlk out (aLab + n + n + n + n + n + n + n + 2 * n) H.n n (by wr_omega) hHn
  sep_apply mBlk (out + n) (aLab + n + n + n + n + n + n + n + 2 * n + n) sHH sH (by wr_omega) (by dsimp [sH, sHH]; wr_omega)
  sep_apply mBlk tl (aLab + n + n + n + n + n + n + n + 2 * n + n + sH) H.n n (by wr_omega) hHn
  sep_apply mBlk (tl + n) (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n) H.n n (by wr_omega) hHn
  sep_apply mBlk tv (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n) H.n n (by wr_omega) hHn
  sep_apply mBlk (tv + n) (aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n + n) H.n n (by wr_omega) hHn
  -- Run `flatLiftMaskProc` (with small heap!)
  have hz_init : Assn.free zOut n = Assn.list zOut (List.replicate n 0) := rfl
  sep_apply hz_init
  have hov_fit : ov + origV.length < 2 ^ w := by
    rw [hov, hovLen]; dsimp only [flatForestPassSpace] at hhpfit; wr_omega
  have hov_getD_lt : ∀ i < origV.length, origV.getD i 0 < n := fun i hi =>
    (subOrigV_getD_lt_and_pred hi).1
  sep_step from (n, origV, mask, List.replicate n 0)
  -- Collapse `src` too
  sep_apply mList src (aLab + n + n + n + n) mask (by wr_omega) hmaskLen
  -- Merge the 16 blocks pairwise into `Assn.block aLab (18 * n + 2 * m + 5)`
  sep_apply je_block_merge (a := aLab) (n := n) (b := aLab + n) (m := n) rfl
  sep_apply je_block_merge (a := aLab) (n := n + n) (b := aLab + n + n) (m := n) (by wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n) (b := aLab + n + n + n) (m := n) (by wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n + n) (b := aLab + n + n + n + n) (m := n) (by wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n + n + n) (b := aLab + n + n + n + n + n) (m := n) (by wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n + n + n + n) (b := aLab + n + n + n + n + n + n) (m := n) (by wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n + n + n + n + n) (b := aLab + n + n + n + n + n + n + n) (m := 2 * n) (by wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n + n + n + n + n + 2 * n) (b := aLab + n + n + n + n + n + n + n + 2 * n) (m := n) (by wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n + n + n + n + n + 2 * n + n) (b := aLab + n + n + n + n + n + n + n + 2 * n + n) (m := sH) (by wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n + n + n + n + n + 2 * n + n + sH) (b := aLab + n + n + n + n + n + n + n + 2 * n + n + sH) (m := n) (by wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n + n + n + n + n + 2 * n + n + sH + n) (b := aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n) (m := n) (by wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n + n + n + n + n + 2 * n + n + sH + n + n) (b := aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n) (m := n) (by wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n + n + n + n + n + 2 * n + n + sH + n + n + n) (b := aLab + n + n + n + n + n + n + n + 2 * n + n + sH + n + n + n) (m := n) (by wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n + n + n + n + n + 2 * n + n + sH + n + n + n + n) (b := pair) (m := 2) (by dsimp [sH]; wr_omega)
  sep_apply je_block_merge (a := aLab) (n := n + n + n + n + n + n + n + 2 * n + n + sH + n + n + n + n + 2) (b := pair + 2) (m := 1) (by dsimp [sH]; wr_omega)
  -- Collapse tanks, subGraphAssn, incAssn
  have htank0_1 : Assn.tank (hp_1 + sInd) 0 = 1 := by simp [Assn.tank, Assn.free]
  have htank0_2 : Assn.tank (pInc + sIncH) 0 = 1 := by simp [Assn.tank, Assn.free]
  sep_apply htank0_1
  sep_apply htank0_2
  have hsub_blk := subGraphAssn_le_block (h := hp_1) (n := n) (m := m) (H := H)
    (origV := origV) (origE := origE) hHn hHm hovLen hoeLen
  have hinc_blk : Assn.adj pInc (pInc + H.n + 1) H.n (incNbrList H) *
      Assn.list (pInc + H.n + 1 + (H.m + H.m)) (targets H.n (incEidList H)) *
      Assn.free (hp_1 + sInd + sIncH) (sInc - sIncH) ≤ Assn.block (hp_1 + sInd) sInc := by
    have hpInc_eq : pInc = hp_1 + sInd := by dsimp [sInd]; wr_omega
    rw [hpInc_eq]
    have h1 := je_adj_le_block (o := hp_1 + sInd) (b := hp_1 + sInd + H.n + 1) (n := H.n)
      (G := incNbrList H) (tot := H.m + H.m) rfl hst_inc
    have h2 : Assn.list (hp_1 + sInd + H.n + 1 + (H.m + H.m)) (targets H.n (incEidList H)) ≤
        Assn.block (hp_1 + sInd + (H.n + 1 + (H.m + H.m))) (H.m + H.m) := by
      rw [show hp_1 + sInd + (H.n + 1 + (H.m + H.m)) = hp_1 + sInd + H.n + 1 + (H.m + H.m) by wr_omega]
      exact Assn.list_le_block (Wram.length_targets_incEidList hHvalid)
    have h3 : Assn.free (hp_1 + sInd + sIncH) (sInc - sIncH) ≤
        Assn.block (hp_1 + sInd + sIncH) (sInc - sIncH) := je_free_le_block _ _
    calc _ ≤ Assn.block (hp_1 + sInd) (H.n + 1 + (H.m + H.m)) *
          Assn.block (hp_1 + sInd + (H.n + 1 + (H.m + H.m))) (H.m + H.m) *
          Assn.block (hp_1 + sInd + sIncH) (sInc - sIncH) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3
      _ = Assn.block (hp_1 + sInd) sInc := by
        have h12 : hp_1 + sInd + (H.n + 1 + (H.m + H.m) + (H.m + H.m)) = hp_1 + sInd + sIncH := rfl
        rw [je_block_merge rfl, je_block_merge h12]
        exact congrArg (Assn.block _) (by dsimp only [sInc, sIncH]; wr_omega)
  have htot_blk : Assn.block hp_1 sInd * Assn.block (hp_1 + sInd) sInc *
      Assn.block aLab (n + n + n + n + n + n + n + 2 * n + n + sH + n + n + n + n + 2 + 1) =
      Assn.block hp_1 (flatForestPassSpace n m) := by
    rw [haLab_eq, je_block_merge rfl, je_block_merge (Nat.add_assoc hp_1 sInd sInc).symm]
    exact congrArg (Assn.block hp_1) (by dsimp only [flatForestPassSpace, sInd, sInc, sH]; wr_omega)
  sep_apply hsub_blk
  sep_apply hinc_blk
  sep_apply htot_blk
  sep_run
  have hF : (20000 * (4 * q + 1) + 250) * (H.n + H.m + 1) ≤ (20000 * (4 * q + 1) + 250) * (n + m + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have hF2 : (20000 * (4 * q + 1) + 250) * (n + m + 1) + 750 * (n + m + 1) = flatForestPassCost q n m := by
    simp only [flatForestPassCost]; ring
  have h1 : (H.n : ℕ) ≤ n := hHn
  have h2 : (H.m : ℕ) ≤ m := hHm
  simp only [sInd, sIncH, hovLen, n, m] at *
  wr_omega

/-! ## Procedure 3: `flatRunPass3CompOff` -/

/-- Workspace size for Pass 3 (`inducedSubgraph` + `incBuild` + `flatGatherLabels` +
`flatUnblockedVertMaskProc` + `compOff` + `flatMarkHitComps`). -/
def flatPass3Space (n m : ℕ) : ℕ :=
  10 * n + 9 * m + 5

/-- Time budget for Pass 3. -/
def flatPass3Cost (n m pw : ℕ) : ℕ :=
  800 * n + 700 * m + 100 * pw + 1000

/-- Run Pass 3: merge Pass-1 & Pass-2 blocked columns into `blkAllOut`, build `H₃ = inducedGraph G m3`,
run `compOff` off unblocked Pass-1 columns, and mark every column reachable through a component hit by
a blocked Pass-1 column. -/
wram_def flatRunPass3CompOff
    (merge12P indP incP gatherP unblkP compOffP markHitP markNbrP : ℕ)
    (g, m3, origLab, blk1, blk2, colMap, pw, blkAllOut, hp) {
  n := mem[g]
  m := mem[g + 1]
  m2 := m + m
  unused := merge12P(blk1, blk2, colMap, blkAllOut, pw)
  pInd := hp
  pInc := indP(g, m3, pInd)
  nc := mem[pInd]
  ov := pInd + 2 + m2
  unused := incP(pInd, pInc)
  pLab := pInc + n + 1 + m2 + m2
  unused := gatherP(origLab, ov, pLab, nc)
  pMx := pLab + n
  unused := unblkP(pLab, blk1, pMx, nc)
  pCO := pMx + n
  numComp := compOffP(pInc, pInc + nc + 1, nc, pMx, pCO)
  pHit := pCO + n + n + 1 + m2 + n + n + 1
  unused := markHitP(pLab, blk1, pCO, nc, numComp, pHit)
  unused := markNbrP(pHit, numComp, pCO + nc, pCO + nc + nc + 1, pLab, blkAllOut)
  return 0
}

def flatRunPass3Spec (w : ℕ) (G : Graph) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (M_3, origLab, blk1, blk2, colMap) args =>
    ⨆ (g : ℕ) (m3p : ℕ) (ol : ℕ) (b1 : ℕ) (b2 : ℕ) (cm : ℕ) (bo : ℕ) (hp : ℕ),
    ⌜args = [g, m3p, ol, b1, b2, cm, blk1.length, bo, hp] ∧ G.IsValid ∧
      M_3.length = G.n ∧ origLab.length = G.n ∧ colMap.length = blk1.length ∧
      (∀ i < blk1.length, colMap.getD i 0 ≤ blk2.length) ∧
      (∀ v < G.n, origLab.getD v 0 ≤ blk1.length) ∧
      g + G.encode.length < 2 ^ w ∧ m3p + G.n < 2 ^ w ∧ ol + G.n < 2 ^ w ∧
      b1 + blk1.length < 2 ^ w ∧ b2 + blk2.length < 2 ^ w ∧ cm + colMap.length < 2 ^ w ∧
      bo + blk1.length < 2 ^ w ∧ hp + flatPass3Space G.n G.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.list m3p M_3 * Assn.list ol origLab *
      Assn.list b1 blk1 * Assn.list b2 blk2 * Assn.list cm colMap *
      Assn.free bo blk1.length * Assn.free hp (flatPass3Space G.n G.m)
  post := fun (M_3, origLab, blk1, blk2, colMap) args ret =>
    let H₃ := inducedGraph G M_3
    let lab3 := flatWriteMaskPrefix (fun i => origLab.getD ((inducedOrigV G M_3).getD i 0) 0)
      (List.replicate H₃.n 0) H₃.n
    ⨆ (g : ℕ) (m3p : ℕ) (ol : ℕ) (b1 : ℕ) (b2 : ℕ) (cm : ℕ) (bo : ℕ) (hp : ℕ)
      (numComp : ℕ) (L_comp : List ℕ) (N_comp : ℕ → List ℕ) (blockedAll : List ℕ),
    ⌜args = [g, m3p, ol, b1, b2, cm, blk1.length, bo, hp] ∧ ret = 0 ∧
      IsCompOff H₃ (markSet (flatUnblockedVertMask H₃.n lab3 blk1)) numComp L_comp N_comp ∧
      blockedAll.length = blk1.length ∧
      (∀ i < blk1.length, blockedAll.getD i 0 ≠ 0 ↔
        blk1.getD i 0 ≠ 0 ∨
        (colMap.getD i 0 ≠ 0 ∧ blk2.getD (colMap.getD i 0 - 1) 0 ≠ 0) ∨
        (∃ c < numComp,
          (∃ u < H₃.n, lab3.getD u 0 ≠ 0 ∧ blk1.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L_comp.getD u 0 = c) ∧
          (∃ x ∈ N_comp c, lab3.getD x 0 = i + 1)))⌝ *
      Assn.list g G.encode * Assn.list m3p M_3 * Assn.list ol origLab *
      Assn.list b1 blk1 * Assn.list b2 blk2 * Assn.list cm colMap *
      Assn.list bo blockedAll * Assn.block hp (flatPass3Space G.n G.m)

private lemma pass3_co_collapse {pCO n m nc mc numComp : ℕ}
    {L_comp compHit : List ℕ} {N_comp : ℕ → List ℕ}
    (hnc : nc ≤ n) (hmc : mc ≤ m) (hnum : numComp ≤ nc)
    (hL : L_comp.length = nc) (hst : start N_comp numComp ≤ mc + mc)
    (hhit : compHit.length = numComp) :
    let sCO := 4 * n + 2 * m + 2
    let sCOH := nc + (nc + 1) + (mc + mc) + nc + nc + 1
    Assn.list pCO L_comp *
      Assn.adj (pCO + nc) (pCO + nc + nc + 1) numComp N_comp *
      Assn.block (pCO + nc + (numComp + 1)) (nc - numComp) *
      Assn.block (pCO + nc + nc + 1 + start N_comp numComp) (mc + mc - start N_comp numComp) *
      Assn.block (pCO + nc + nc + 1 + (mc + mc)) (nc + nc + 1) *
      Assn.free (pCO + sCOH) (sCO - sCOH) *
      Assn.list (pCO + sCO) compHit *
      Assn.free (pCO + sCO + numComp) (n - numComp) ≤
      Assn.block pCO (sCO + n) := by
  dsimp only
  wr_set sCO := 4 * n + 2 * m + 2
  wr_set sCOH := nc + (nc + 1) + (mc + mc) + nc + nc + 1
  have hadj : Assn.adj (pCO + nc) (pCO + nc + nc + 1) numComp N_comp ≤
      Assn.block (pCO + nc) (numComp + 1) * Assn.block (pCO + nc + nc + 1) (start N_comp numComp) := by
    rw [← adj_eq]
    exact Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets numComp N_comp))
      (Assn.list_le_block (length_targets numComp N_comp))
  calc _ ≤ Assn.block pCO nc *
        (Assn.block (pCO + nc) (numComp + 1) * Assn.block (pCO + nc + nc + 1) (start N_comp numComp)) *
        Assn.block (pCO + nc + (numComp + 1)) (nc - numComp) *
        Assn.block (pCO + nc + nc + 1 + start N_comp numComp) (mc + mc - start N_comp numComp) *
        Assn.block (pCO + nc + nc + 1 + (mc + mc)) (nc + nc + 1) *
        Assn.block (pCO + sCOH) (sCO - sCOH) *
        Assn.block (pCO + sCO) numComp *
        Assn.block (pCO + sCO + numComp) (n - numComp) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.list_le_block hL) hadj) le_rfl) le_rfl) le_rfl)
          (je_free_le_block _ _)) (Assn.list_le_block hhit)) (je_free_le_block _ _)
    _ = Assn.block pCO nc *
        (Assn.block (pCO + nc) (numComp + 1) * Assn.block (pCO + nc + (numComp + 1)) (nc - numComp)) *
        (Assn.block (pCO + nc + nc + 1) (start N_comp numComp) *
          Assn.block (pCO + nc + nc + 1 + start N_comp numComp) (mc + mc - start N_comp numComp)) *
        Assn.block (pCO + nc + nc + 1 + (mc + mc)) (nc + nc + 1) *
        Assn.block (pCO + sCOH) (sCO - sCOH) *
        (Assn.block (pCO + sCO) numComp * Assn.block (pCO + sCO + numComp) (n - numComp)) := by ac_rfl
    _ = Assn.block pCO (sCO + n) := by
      have hm1 : Assn.block (pCO + nc) (numComp + 1) * Assn.block (pCO + nc + (numComp + 1)) (nc - numComp) =
          Assn.block (pCO + nc) (nc + 1) := by rw [je_block_merge rfl]; congr 1; wr_omega
      have hm2 : Assn.block (pCO + nc + nc + 1) (start N_comp numComp) *
          Assn.block (pCO + nc + nc + 1 + start N_comp numComp) (mc + mc - start N_comp numComp) =
          Assn.block (pCO + nc + nc + 1) (mc + mc) := by rw [je_block_merge rfl]; congr 1; wr_omega
      have hm3 : Assn.block (pCO + sCO) numComp * Assn.block (pCO + sCO + numComp) (n - numComp) =
          Assn.block (pCO + sCO) n := by rw [je_block_merge rfl]; congr 1; wr_omega
      rw [hm1, hm2, hm3, je_block_merge rfl, je_block_merge (by wr_omega), je_block_merge (by wr_omega),
        je_block_merge (by dsimp [sCOH]; wr_omega), je_block_merge (by dsimp [sCO, sCOH]; wr_omega)]
      exact congrArg (Assn.block pCO) (by dsimp [sCO, sCOH]; wr_omega)

set_option maxHeartbeats 2400000 in
theorem flatRunPass3CompOff_meets {w : ℕ} {prog : Program}
    {f merge12P indP incP gatherP unblkP compOffP markHitP markNbrP : ℕ}
    (hp : prog.procs[f]? = some (flatRunPass3CompOff merge12P indP incP gatherP unblkP compOffP markHitP markNbrP))
    (G : Graph)
    (hmerge : Meets w prog merge12P ((flatMergeBlocked12Spec w).withCost fun x _ => 80 * x.1.length + 40))
    (hind : Meets w prog indP ((inducedSubgraphSpec w).withCost fun x _ => 50 * x.1.n + 110 * x.1.m + 115))
    (hinc : Meets w prog incP ((incBuildSpec w).withCost fun x _ => 181 * x.1.m + 30 * x.1.n + 140))
    (hgather : Meets w prog gatherP ((flatGatherLabelsSpec w).withCost fun x _ => 50 * x.2.1.length + 50))
    (hunblk : Meets w prog unblkP ((flatUnblockedVertMaskSpec w).withCost fun x _ => 70 * x.1.length + 40))
    (hco : Meets w prog compOffP ((compOffSpec w).withCost fun x _ => 260 * x.1.n + 150 * x.1.m + 130))
    (hmarkHit : Meets w prog markHitP ((flatMarkHitCompsSpec w).withCost fun x _ => 14 * x.2.2.2.1 + 70 * x.1.length + 60))
    (hmarkNbr : Meets w prog markNbrP ((flatMarkCompNbrColsSpec w).withCost fun x _ =>
      80 * x.1.length + 55 * start x.2.1 x.1.length + 50)) :
    Meets w prog f ((flatRunPass3Spec w G).withCost fun x _ =>
      flatPass3Cost G.n G.m x.2.2.1.length) := by
  sep_enter ⟨M_3, origLab, blk1, blk2, colMap⟩ with
    hG hM3len hOLlen hcmLen hcmLe hOLle hgfit hm3fit holfit hb1fit hb2fit hcmfit hbofit hhpfit hw1
  wr_set n := G.n
  wr_set m := G.m
  wr_set pw := blk1.length
  wr_set H₃ := inducedGraph G M_3
  wr_set origV := inducedOrigV G M_3
  wr_set origE := inducedOrigE G M_3
  wr_set lab3 := flatWriteMaskPrefix (fun i => origLab.getD (origV.getD i 0) 0) (List.replicate H₃.n 0) H₃.n
  have hH3valid : H₃.IsValid := inducedGraph_isValid hG M_3
  have hH3n : H₃.n ≤ n := subOrigV_length_le n (markPred M_3)
  have hH3m : H₃.m ≤ m := by
    rw [show H₃ = inducedGraph G M_3 from rfl, inducedGraph, subGraph_m]
    exact subOrigE_length_le G (inducedEdgePred M_3)
  have hovLen : origV.length = H₃.n := rfl
  have hoeLen : origE.length = H₃.m := by
    rw [show H₃ = inducedGraph G M_3 from rfl, inducedGraph, subGraph_m]; rfl
  have hlab3Len : lab3.length = H₃.n := by simp [lab3, flatWriteMaskPrefix_length]
  have hGenc_len : G.encode.length = 2 + (m + m) := by have := graph_encode_length G; wr_omega
  have hG0 : G.encode[0]'(by wr_omega) = n := rfl
  have hG1 : G.encode[1]'(by wr_omega) = m := rfl
  wr_set sInd := 1 + 1 + (m + m) + n + m + n
  wr_set sInc := n + 1 + (m + m) + (m + m)
  wr_set sIncH := H₃.n + 1 + (H₃.m + H₃.m) + (H₃.m + H₃.m)
  wr_set sCO := 4 * n + 2 * m + 2
  wr_set sCOH := H₃.n + (H₃.n + 1) + (H₃.m + H₃.m) + H₃.n + H₃.n + 1
  have hsp_eq : flatPass3Space n m =
      sInd + (sIncH + ((sInc - sIncH) + (n + (n + (sCOH + ((sCO - sCOH) + n)))))) := by
    simp only [flatPass3Space, sInd, sInc, sIncH, sCO, sCOH]; wr_omega
  sep_apply (congrArg (Assn.free hp_1) hsp_eq)
  sep_apply je_free_split hp_1 sInd _
  sep_apply je_free_split (hp_1 + sInd) sIncH _
  sep_apply je_free_split (hp_1 + sInd + sIncH) (sInc - sIncH) _
  wr_set aLab := hp_1 + sInd + sIncH + (sInc - sIncH)
  have haLab_eq : aLab = hp_1 + sInd + sInc := by dsimp only [aLab, sInc, sIncH]; wr_omega
  sep_apply je_free_split aLab n _
  sep_apply je_free_split (aLab + n) n _
  sep_apply je_free_split (aLab + n + n) sCOH _
  sep_apply je_free_split (aLab + n + n + sCOH) (sCO - sCOH) n
  apply je_pull_free_to_tank (a := hp_1) (n := sInd)
  apply je_pull_free_to_tank (a := hp_1 + sInd) (n := sIncH)
  apply je_pull_free_to_tank (a := aLab + n + n) (n := sCOH)
  sep_step; rw [hG0] at hn_1; subst hn_1
  sep_step; rw [hG1] at hm_1; subst hm_1
  sep_step -- m2 := m + m
  have hbo_init : Assn.free bo pw = Assn.list bo (List.replicate pw 0) := rfl
  sep_apply hbo_init
  sep_step from (blk1, blk2, colMap, List.replicate pw 0) -- merge12P
  wr_set merged := flatMergeBlocked12List pw blk1 blk2 colMap
  have hmergedLen : merged.length = pw := flatMergeBlocked12List_length pw blk1 blk2 colMap
  sep_step -- pInd := hp
  have hind_tank : Assn.tank hp_1 sInd = Assn.tank hp_1 (sInd + 0) := by simp
  sep_apply hind_tank
  sep_step from (G, M_3, 0) -- pInc := indP(g, m3, pInd)
  unfold subGraphAssn
  have hH3_split := je_graph_encode_split hp_1 H₃
  sep_apply hH3_split
  sep_step -- nc := mem[pInd]
  sep_step -- ov := pInd + 2 + m2
  sep_apply hH3_split.symm
  have hinc_tank : Assn.tank (hp_1 + sInd) sIncH = Assn.tank pInc (sIncH + 0) := by
    rw [show pInc = hp_1 + sInd by dsimp [sInd]; wr_omega]; simp
  sep_apply hinc_tank
  sep_step from (H₃, 0) -- incP(pInd, pInc)
  sep_step -- pLab := ...
  have hpLab_eq : pLab = aLab := by dsimp [aLab, sInd, sInc, sIncH]; wr_omega
  have hsplit_n : ∀ p : ℕ, Assn.free p n = Assn.free p H₃.n * Assn.free (p + H₃.n) (n - H₃.n) := fun p => by
    rw [← je_free_split, Nat.add_sub_cancel' hH3n]
  sep_apply hsplit_n aLab
  have hlab_init : Assn.free aLab H₃.n = Assn.list pLab (List.replicate H₃.n 0) := by rw [hpLab_eq]; rfl
  sep_apply hlab_init
  have hov_lt : ∀ v ∈ origV, v < origLab.length := fun v hv => by
    rw [hOLlen]
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
    have hlt : origV.getD i 0 < n := (subOrigV_getD_lt_and_pred hi).1
    rwa [List.getD_eq_getElem _ _ hi] at hlt
  sep_step from (origLab, origV, List.replicate H₃.n 0) -- gatherP
  sep_step -- pMx := pLab + n
  sep_apply hsplit_n (aLab + n)
  have hmx_init : Assn.free (aLab + n) H₃.n = Assn.list (pLab + n) (List.replicate H₃.n 0) := by
    rw [hpLab_eq]; rfl
  sep_apply hmx_init
  have hlab3_le : ∀ u < lab3.length, lab3.getD u 0 ≤ blk1.length := fun u hu => by
    have hu' : u < H₃.n := hlab3Len ▸ hu
    change (flatWriteMaskPrefix (fun j => origLab.getD (origV.getD j 0) 0) (List.replicate H₃.n 0) origV.length).getD u 0 ≤ blk1.length
    rw [flatGatherLabels_getD origLab origV (List.replicate H₃.n 0) (by simp [hovLen]) hu']
    exact hOLle _ (subOrigV_getD_lt_and_pred hu').1
  sep_step from (lab3, blk1, List.replicate H₃.n 0) -- unblkP
  wr_set mxList := flatUnblockedVertMask H₃.n lab3 blk1
  have hmxLen : mxList.length = H₃.n := flatUnblockedVertMask_length H₃.n lab3 blk1
  sep_step -- pCO := pMx + n
  sep_apply Wram.incAssn_eq
  have hco_tank : Assn.tank (aLab + n + n) sCOH = Assn.tank pCO (sCOH + 0) := by
    rw [show pCO = aLab + n + n by wr_omega]
  sep_apply hco_tank
  unfold compOffSpec compOffAssn at hco
  have hmx_eq : flatUnblockedVertMask lab3.length lab3 blk1 = mxList := by rw [hlab3Len]
  rw [hmx_eq]
  sep_step from (H₃, mxList, 0) with hCO hstCO -- numComp := compOffP(...)
  have hLlen : L.length = H₃.n := hCO.1
  have hnum_le : numComp ≤ H₃.n := hCO.2.1
  have hpHit_fit_pre : pCO + n + n + 1 + (m + m) + n + n + 1 < 2 ^ w := by
    dsimp only [flatPass3Space, sInd, sInc] at hhpfit hpInc hpLab hpCO haLab_eq
    wr_omega
  sep_step -- pHit := pCO + ...
  have hpHit_eq : pHit = aLab + n + n + sCO := by dsimp only [sCO]; wr_omega
  have hsCO_le : sCOH ≤ sCO := by dsimp only [sCO, sCOH]; wr_omega
  have hsplit_hit : Assn.free (aLab + n + n + sCOH + (sCO - sCOH)) n =
      Assn.free pHit numComp * Assn.free (pHit + numComp) (n - numComp) := by
    have ha1 : aLab + n + n + sCOH + (sCO - sCOH) = pHit := by
      rw [hpHit_eq, Nat.add_assoc, Nat.add_sub_cancel' hsCO_le]
    rw [ha1, ← je_free_split, Nat.add_sub_cancel' (le_trans hnum_le hH3n)]
  sep_apply hsplit_hit
  have hhit_init : Assn.free pHit numComp = Assn.list pHit (List.replicate numComp 0) := rfl
  sep_apply hhit_init
  have hcomp_lt : ∀ u < lab3.length, lab3.getD u 0 ≠ 0 →
      blk1.getD (lab3.getD u 0 - 1) 0 ≠ 0 → L.getD u 0 < numComp := fun u hu hnz hblk => by
    have hu' : u < H₃.n := hlab3Len ▸ hu
    refine hCO.2.2.2.1 u hu' ?_
    intro hmem
    have := (flatUnblockedVertMask_getD_ne_zero_iff H₃.n lab3 blk1 hu').mp hmem.2
    exact hblk this.2
  have hpHit_num_fit : pHit + numComp < 2 ^ w := by
    rw [hpHit_eq]; dsimp only [sCO, aLab, sInd, sInc, flatPass3Space] at hhpfit ⊢; wr_omega
  sep_step from (lab3, blk1, L, numComp, List.replicate numComp 0) -- markHitP
  wr_set compHit := flatHitCompsPrefix numComp lab3 blk1 L lab3.length
  have hhitLen : compHit.length = numComp := by simp [compHit, flatHitCompsPrefix_length]
  have hnbr_bound : ∀ c < compHit.length, ∀ x ∈ N c,
      x < lab3.length ∧ 0 < lab3.getD x 0 ∧ lab3.getD x 0 ≤ merged.length := by
    intro c hc x hx
    have hcx := (hCO.2.2.2.2.2.2.2 c (hhitLen ▸ hc)).2 x |>.mp hx
    obtain ⟨hxlt, hxM, _⟩ := hcx
    have hnz := (flatUnblockedVertMask_getD_ne_zero_iff H₃.n lab3 blk1 hxlt).mp hxM.2
    refine ⟨hlab3Len.symm ▸ hxlt, Nat.pos_of_ne_zero hnz.1, hmergedLen.symm ▸ hlab3_le x (hlab3Len.symm ▸ hxlt)⟩
  have hphit_fit : pHit + compHit.length < 2 ^ w := by
    rw [hhitLen, hpHit_eq]; dsimp only [sCO, aLab, sInd, sInc]; wr_omega
  have hpCO_st_fit : pCO + H₃.n + H₃.n + 1 + start N compHit.length < 2 ^ w := by
    rw [hhitLen]; dsimp only [flatPass3Space, sInd, sInc, sCO] at hhpfit hpInc hpLab hpCO haLab_eq ⊢; wr_omega
  sep_step from (compHit, N, lab3, merged) -- markNbrP
  wr_set blockedAll := flatMarkCompNbrColsPrefix compHit N lab3 merged compHit.length
  -- Prove the blockedAll equivalence
  have hblockedAll_len : blockedAll.length = pw :=
    (flatMarkCompNbrColsPrefix_length ..).trans hmergedLen
  have hblockedAll_iff : ∀ i < pw, blockedAll.getD i 0 ≠ 0 ↔
      blk1.getD i 0 ≠ 0 ∨
      (colMap.getD i 0 ≠ 0 ∧ blk2.getD (colMap.getD i 0 - 1) 0 ≠ 0) ∨
      (∃ c < numComp,
        (∃ u < H₃.n, lab3.getD u 0 ≠ 0 ∧ blk1.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L.getD u 0 = c) ∧
        (∃ x ∈ N c, lab3.getD x 0 = i + 1)) := by
    intro i hi
    dsimp only [blockedAll]
    rw [flatMarkCompNbrColsPrefix_getD_ne_zero_iff compHit N lab3 merged compHit.length
      (fun k hk x hx => ⟨(hnbr_bound k hk x hx).2.1, (hnbr_bound k hk x hx).2.2⟩)
      (by rw [hmergedLen]; exact hi)]
    dsimp only [merged]
    rw [flatMergeBlocked12List_getD_ne_zero_iff pw blk1 blk2 colMap hi]
    simp only [hhitLen, or_assoc]
    constructor
    · rintro (h1 | h2 | ⟨c, hc, hch, x, hxN, hxlab⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rw [flatHitCompsPrefix_getD_ne_zero_iff numComp lab3 blk1 L lab3.length hcomp_lt hc, hlab3Len] at hch
        exact Or.inr (Or.inr ⟨c, hc, hch, x, hxN, hxlab⟩)
    · rintro (h1 | h2 | ⟨c, hc, hch, x, hxN, hxlab⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ⟨c, hc, ?_, x, hxN, hxlab⟩)
        rw [flatHitCompsPrefix_getD_ne_zero_iff numComp lab3 blk1 L lab3.length hcomp_lt hc, hlab3Len]
        exact hch
  -- Collapse all workspace back to `Assn.block hp_1 (flatPass3Space n m)`
  have htank0_1 : Assn.tank (hp_1 + sInd) 0 = 1 := by simp [Assn.tank, Assn.free]
  have htank0_2 : Assn.tank (pInc + sIncH) 0 = 1 := by simp [Assn.tank, Assn.free]
  have htank0_3 : Assn.tank (pCO + sCOH) 0 = 1 := by simp [Assn.tank, Assn.free]
  sep_apply htank0_1
  sep_apply htank0_2
  sep_apply htank0_3
  sep_apply hH3_split
  have hsub_blk := subGraphAssn_le_block (h := hp_1) (n := n) (m := m) (H := H₃)
    (origV := origV) (origE := origE) hH3n hH3m hovLen hoeLen
  have hinc_blk : Assn.adj pInc (pInc + H₃.n + 1) H₃.n (incNbrList H₃) *
      Assn.list (pInc + H₃.n + 1 + (H₃.m + H₃.m)) (targets H₃.n (incEidList H₃)) *
      Assn.free (hp_1 + sInd + sIncH) (sInc - sIncH) ≤ Assn.block (hp_1 + sInd) sInc := by
    have hpInc_eq : pInc = hp_1 + sInd := by dsimp [sInd]; wr_omega
    rw [hpInc_eq]
    have h1 := je_adj_le_block (o := hp_1 + sInd) (b := hp_1 + sInd + H₃.n + 1) (n := H₃.n)
      (G := incNbrList H₃) (tot := H₃.m + H₃.m) rfl (Wram.start_incNbrList_eq hH3valid)
    have h2 : Assn.list (hp_1 + sInd + H₃.n + 1 + (H₃.m + H₃.m)) (targets H₃.n (incEidList H₃)) ≤
        Assn.block (hp_1 + sInd + (H₃.n + 1 + (H₃.m + H₃.m))) (H₃.m + H₃.m) := by
      rw [show hp_1 + sInd + (H₃.n + 1 + (H₃.m + H₃.m)) = hp_1 + sInd + H₃.n + 1 + (H₃.m + H₃.m) by wr_omega]
      exact Assn.list_le_block (Wram.length_targets_incEidList hH3valid)
    calc _ ≤ Assn.block (hp_1 + sInd) (H₃.n + 1 + (H₃.m + H₃.m)) *
          Assn.block (hp_1 + sInd + (H₃.n + 1 + (H₃.m + H₃.m))) (H₃.m + H₃.m) *
          Assn.block (hp_1 + sInd + sIncH) (sInc - sIncH) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) (je_free_le_block _ _)
      _ = Assn.block (hp_1 + sInd) sInc := by
        have h12 : hp_1 + sInd + (H₃.n + 1 + (H₃.m + H₃.m) + (H₃.m + H₃.m)) = hp_1 + sInd + sIncH := rfl
        rw [je_block_merge rfl, je_block_merge h12]
        exact congrArg (Assn.block _) (by dsimp only [sInc, sIncH]; wr_omega)
  have hlab_blk : Assn.list pLab lab3 * Assn.free (aLab + H₃.n) (n - H₃.n) ≤ Assn.block aLab n := by
    rw [hpLab_eq]
    calc _ ≤ Assn.block aLab H₃.n * Assn.block (aLab + H₃.n) (n - H₃.n) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block hlab3Len) (je_free_le_block _ _)
      _ = Assn.block aLab n := by rw [je_block_merge rfl]; congr 1; wr_omega
  have hmx_blk : Assn.list (pLab + n) mxList * Assn.free (aLab + n + H₃.n) (n - H₃.n) ≤ Assn.block (aLab + n) n := by
    rw [hpLab_eq]
    calc _ ≤ Assn.block (aLab + n) H₃.n * Assn.block (aLab + n + H₃.n) (n - H₃.n) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block hmxLen) (je_free_le_block _ _)
      _ = Assn.block (aLab + n) n := by rw [je_block_merge rfl]; congr 1; wr_omega
  have hco_blk := pass3_co_collapse (pCO := pCO) (n := n) (m := m) (nc := H₃.n) (mc := H₃.m)
    (numComp := numComp) (L_comp := L) (compHit := compHit) (N_comp := N)
    hH3n hH3m hnum_le hLlen hstCO hhitLen
  have hco_blk' : Assn.list pCO L *
      Assn.adj (pCO + H₃.n) (pCO + H₃.n + H₃.n + 1) numComp N *
      Assn.block (pCO + H₃.n + (numComp + 1)) (H₃.n - numComp) *
      Assn.block (pCO + H₃.n + H₃.n + 1 + start N numComp) (H₃.m + H₃.m - start N numComp) *
      Assn.block (pCO + H₃.n + H₃.n + 1 + (H₃.m + H₃.m)) (H₃.n + H₃.n + 1) *
      Assn.free (aLab + n + n + sCOH) (sCO - sCOH) *
      Assn.list pHit compHit * Assn.free (pHit + numComp) (n - numComp) ≤
      Assn.block (aLab + n + n) (sCO + n) := by
    have he1 : pCO = aLab + n + n := by wr_omega
    have he2 : pHit = pCO + sCO := by rw [he1, hpHit_eq]
    rw [he2]
    simpa only [he1] using hco_blk
  have htot_blk : Assn.block hp_1 sInd * Assn.block (hp_1 + sInd) sInc *
      Assn.block aLab n * Assn.block (aLab + n) n * Assn.block (aLab + n + n) (sCO + n) =
      Assn.block hp_1 (flatPass3Space n m) := by
    rw [haLab_eq, je_block_merge rfl, je_block_merge (Nat.add_assoc hp_1 sInd sInc).symm,
      je_block_merge (by wr_omega), je_block_merge (by wr_omega)]
    exact congrArg (Assn.block hp_1) (by simp only [flatPass3Space, sInd, sInc, sCO]; wr_omega)
  sep_apply hsub_blk
  sep_apply hinc_blk
  sep_apply hlab_blk
  sep_apply hmx_blk
  sep_apply hco_blk'
  sep_apply htot_blk
  sep_run
  have hpure : [g, m3p, ol, b1, b2, cm, pw, bo, hp_1] = [g, m3p, ol, b1, b2, cm, blk1.length, bo, hp_1] ∧
      0 = 0 ∧ IsCompOff (inducedGraph G M_3) (Wram.markSet mxList) numComp L N ∧
      blockedAll.length = blk1.length ∧
      ∀ i < blk1.length, blockedAll.getD i 0 ≠ 0 ↔
        blk1.getD i 0 ≠ 0 ∨
        (colMap.getD i 0 ≠ 0 ∧ blk2.getD (colMap.getD i 0 - 1) 0 ≠ 0) ∨
        (∃ c < numComp,
          (∃ u < (inducedGraph G M_3).n, lab3.getD u 0 ≠ 0 ∧ blk1.getD (lab3.getD u 0 - 1) 0 ≠ 0 ∧ L.getD u 0 = c) ∧
          (∃ x ∈ N c, lab3.getD x 0 = i + 1)) :=
    ⟨rfl, rfl, hCO, hblockedAll_len, hblockedAll_iff⟩
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of g (Assn.le_iSup_of m3p (Assn.le_iSup_of ol (Assn.le_iSup_of b1
      (Assn.le_iSup_of b2 (Assn.le_iSup_of cm (Assn.le_iSup_of bo (Assn.le_iSup_of hp_1
        (Assn.le_iSup_of numComp (Assn.le_iSup_of L (Assn.le_iSup_of N (Assn.le_iSup_of blockedAll le_rfl)))))))))))) le_rfl)
  rw [Assn.pure_of_holds hpure, one_mul]
  have hperm : [Assn.block hp_1 (flatPass3Space n m), Assn.list b2 blk2, Assn.list cm colMap,
      Assn.list g G.encode, Assn.list m3p M_3, Assn.list ol origLab, Assn.list b1 blk1,
      Assn.list bo blockedAll].prod =
      Assn.list g G.encode * Assn.list m3p M_3 * Assn.list ol origLab * Assn.list b1 blk1 *
      Assn.list b2 blk2 * Assn.list cm colMap * Assn.list bo blockedAll *
      Assn.block hp_1 (flatPass3Space n m) := by simp [List.prod_cons, List.prod_nil]; ac_rfl
  rw [hperm, mul_comm]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by
    simp only [flatPass3Cost, sInd, sIncH, sCOH, hhitLen, hlab3Len, hovLen, n, m, pw]
    wr_omega))


end

end MinorDecomp.Wall

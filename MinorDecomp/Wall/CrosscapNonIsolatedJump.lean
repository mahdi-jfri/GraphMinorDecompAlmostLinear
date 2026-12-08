module

public import MinorDecomp.Wall.CrosscapJumpElim
public import MinorDecomp.Wall.CrosscapBlockSubtrans
public import MinorDecomp.Wall.NonIsolatedHelpers
public import MinorDecomp.Nest.KTW44
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Case 1 of `[GSW, Lemma 7.1]` for crosscap transactions: extracting a `CI_0`-jump

Given a clean block `[L .. Rf]` (`0 < L < Rf < w - 1`) of a `CrosscapOrthTransData` `D` and a
`Z`-avoiding proper `S`-path `W` from `(subBankX L Rf ∪ subBankY L Rf) \ {xs L, xs Rf, ys L, ys Rf}`
to `S.sites \ (subBankX L Rf ∪ subBankY L Rf)` disjoint from `pO L ∪ pO Rf`, this file proves
`escape_has_strip_jump_cc`: `W` must contain a `Z`-avoiding simple `CI_0`-jump `J` (`length ≥ 2`)
avoiding `pO L ∪ pO Rf`, internally avoiding all `D.innerHVerts j`, and linking
`InnerSideCC D L Rf` to `OuterSideCC D L Rf`.

Unlike the planar case, on `C 0` the intervals `InArcX` and `InArcY` are separated by `pO L` and
`pO Rf`. Instead of rerouting `CI_0`-excursions across `C 0`, we locate a consecutive pair of
`S.sites ∪ C 0` visits `(W[a], W[b])` crossing from the inner side (`IntX ∪ InArcX ∪ IntY ∪ InArcY`)
to the outer side (`Out1 ∪ OutArc1 ∪ Out2 ∪ OutArc2`). An `O_0`-subpath between them is ruled out
by extending its `C 0`-ends along `C 0` and a radial path to society vertices crossing either `pO L`
or `pO Rf` (`TracedMap.ktw_lemma_4_4`), forcing `W[a..b]` into `CI_0`, where a minimal sub-interval
gives `J`.
-/

namespace MinorDecomp

namespace Wall

/-- Vertices of `(⋃_j D.innerHVerts j) \ (V(pO L) ∪ V(pO Rf))` on the strip-interior side
(`j ∈ [L .. Rf - 1]`, excluding `pO L`). In crosscap cyclic order, both `ring0Arc L \ pO L` and
`ring0Arc (w + L) \ pO L` lie strictly between `pO L` and `pO Rf`. -/
@[expose] public def InnerSideCC {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (L Rf : Fin w) (v : ℕ) : Prop :=
  (∃ j : Fin w, L.1 < j.1 ∧ j.1 < Rf.1 ∧ v ∈ D.innerHVerts j) ∨
  (v ∈ D.ring0Arc ⟨L.1, by omega⟩ ∧ v ∉ (D.pO L).verts) ∨
  (v ∈ D.ring0Arc ⟨w + L.1, by omega⟩ ∧ v ∉ (D.pO L).verts)

/-- Vertices of `(⋃_j D.innerHVerts j) \ (V(pO L) ∪ V(pO Rf))` on the strip-exterior side
(`j < L ∨ j ≥ Rf`, excluding `pO Rf`). In crosscap cyclic order, both `ring0Arc Rf \ pO Rf` and
`ring0Arc (w + Rf) \ pO Rf` lie strictly outside the strip between `pO Rf` and `pO L`. -/
@[expose] public def OuterSideCC {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w) (L Rf : Fin w) (v : ℕ) : Prop :=
  (∃ j : Fin w, (j.1 < L.1 ∨ Rf.1 < j.1) ∧ v ∈ D.innerHVerts j) ∨
  (v ∈ D.ring0Arc ⟨Rf.1, by omega⟩ ∧ v ∉ (D.pO Rf).verts) ∨
  (v ∈ D.ring0Arc ⟨w + Rf.1, by omega⟩ ∧ v ∉ (D.pO Rf).verts)

/-! ## Private cyclic-index and `C 0`-arc helpers -/

private lemma cc_idxOf_rotate {Ω₀ : List ℕ} (hnd0 : Ω₀.Nodup) (r : ℕ) {x : ℕ} (hx : x ∈ Ω₀) :
    (Ω₀.rotate r).idxOf x = (Ω₀.idxOf x + Ω₀.length - r % Ω₀.length) % Ω₀.length := by
  have hpos : 0 < Ω₀.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hx)
  have hlt : Ω₀.idxOf x < Ω₀.length := List.idxOf_lt_length_iff.mpr hx
  have hlt' : (Ω₀.idxOf x + Ω₀.length - r % Ω₀.length) % Ω₀.length < (Ω₀.rotate r).length := by
    rw [List.length_rotate]; exact Nat.mod_lt _ hpos
  have hget : (Ω₀.rotate r)[(Ω₀.idxOf x + Ω₀.length - r % Ω₀.length) % Ω₀.length]'hlt' = x := by
    rw [List.getElem_rotate]
    have hr' : r % Ω₀.length < Ω₀.length := Nat.mod_lt _ hpos
    have hm : ((Ω₀.idxOf x + Ω₀.length - r % Ω₀.length) % Ω₀.length + r) % Ω₀.length = Ω₀.idxOf x := by
      rw [Nat.mod_add_mod]
      have h1 : (Ω₀.idxOf x + Ω₀.length - r % Ω₀.length + r) % Ω₀.length =
          (Ω₀.idxOf x + Ω₀.length - r % Ω₀.length + r % Ω₀.length) % Ω₀.length :=
        (Nat.add_mod_mod _ _ _).symm
      rw [h1, show Ω₀.idxOf x + Ω₀.length - r % Ω₀.length + r % Ω₀.length = Ω₀.idxOf x + Ω₀.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    simp only [hm, List.getElem_idxOf]
  exact (((List.nodup_rotate.mpr hnd0).getElem_inj_iff).mp
    (hget.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr hx))).symm)).symm

private lemma cc_idxOf_reverse {Ω₀ : List ℕ} (hnd0 : Ω₀.Nodup) {x : ℕ} (hx : x ∈ Ω₀) :
    Ω₀.reverse.idxOf x = Ω₀.length - 1 - Ω₀.idxOf x := by
  have hlt := List.idxOf_lt_length_iff.mpr hx
  have hget : Ω₀.reverse[Ω₀.length - 1 - Ω₀.idxOf x]'(by simp; omega) = x := by
    rw [List.getElem_reverse]
    have : Ω₀.length - 1 - (Ω₀.length - 1 - Ω₀.idxOf x) = Ω₀.idxOf x := by omega
    simp only [this, List.getElem_idxOf]
  exact (((List.nodup_reverse.mpr hnd0).getElem_inj_iff).mp
    (hget.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.mem_reverse.mpr hx))).symm)).symm

private lemma cc_cyclicBetween_of_rot_ord {Ω₀ : List ℕ} (hnd0 : Ω₀.Nodup) (r : ℕ) {u v p q : ℕ}
    (hu : u ∈ Ω₀) (hv : v ∈ Ω₀) (hp : p ∈ Ω₀) (hq : q ∈ Ω₀)
    (hup : (Ω₀.rotate r).idxOf u < (Ω₀.rotate r).idxOf p)
    (hpv : (Ω₀.rotate r).idxOf p < (Ω₀.rotate r).idxOf v)
    (hqout : (Ω₀.rotate r).idxOf q < (Ω₀.rotate r).idxOf u ∨ (Ω₀.rotate r).idxOf v < (Ω₀.rotate r).idxOf q) :
    CyclicBetween (Ω₀.idxOf u) (Ω₀.idxOf v) (Ω₀.idxOf p) ∧
    CyclicBetween (Ω₀.idxOf v) (Ω₀.idxOf u) (Ω₀.idxOf q) := by
  have hpos : 0 < Ω₀.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hu)
  have hiu := List.idxOf_lt_length_iff.mpr hu; have hiv := List.idxOf_lt_length_iff.mpr hv
  have hip := List.idxOf_lt_length_iff.mpr hp; have hiq := List.idxOf_lt_length_iff.mpr hq
  have hr'_lt : r % Ω₀.length < Ω₀.length := Nat.mod_lt _ hpos
  have hexp : ∀ i < Ω₀.length, (i + Ω₀.length - r % Ω₀.length) % Ω₀.length =
      if r % Ω₀.length ≤ i then i - r % Ω₀.length else i + Ω₀.length - r % Ω₀.length := by
    intro i hi; split_ifs with h
    · rw [show i + Ω₀.length - r % Ω₀.length = (i - r % Ω₀.length) + Ω₀.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [cc_idxOf_rotate hnd0 r hu, cc_idxOf_rotate hnd0 r hp, hexp _ hiu, hexp _ hip] at hup
  rw [cc_idxOf_rotate hnd0 r hp, cc_idxOf_rotate hnd0 r hv, hexp _ hip, hexp _ hiv] at hpv
  rw [cc_idxOf_rotate hnd0 r hq, cc_idxOf_rotate hnd0 r hu, cc_idxOf_rotate hnd0 r hv,
      hexp _ hiq, hexp _ hiu, hexp _ hiv] at hqout
  unfold CyclicBetween; split_ifs at hup hpv hqout ⊢ <;> omega

private lemma cc_cyclicBetween_rev {Ω₀ : List ℕ} (hnd0 : Ω₀.Nodup) {u v p q : ℕ}
    (hu : u ∈ Ω₀) (hv : v ∈ Ω₀) (hp : p ∈ Ω₀) (hq : q ∈ Ω₀)
    (huv : u ≠ v) (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v)
    (h1 : CyclicBetween (Ω₀.reverse.idxOf u) (Ω₀.reverse.idxOf v) (Ω₀.reverse.idxOf p))
    (h2 : CyclicBetween (Ω₀.reverse.idxOf v) (Ω₀.reverse.idxOf u) (Ω₀.reverse.idxOf q)) :
    CyclicBetween (Ω₀.idxOf v) (Ω₀.idxOf u) (Ω₀.idxOf p) ∧
    CyclicBetween (Ω₀.idxOf u) (Ω₀.idxOf v) (Ω₀.idxOf q) := by
  rw [cc_idxOf_reverse hnd0 hu, cc_idxOf_reverse hnd0 hv, cc_idxOf_reverse hnd0 hp] at h1
  rw [cc_idxOf_reverse hnd0 hv, cc_idxOf_reverse hnd0 hu, cc_idxOf_reverse hnd0 hq] at h2
  have hiu := List.idxOf_lt_length_iff.mpr hu; have hiv := List.idxOf_lt_length_iff.mpr hv
  have hip := List.idxOf_lt_length_iff.mpr hp; have hiq := List.idxOf_lt_length_iff.mpr hq
  have hinj : ∀ {x y : ℕ}, x ∈ Ω₀ → y ∈ Ω₀ → Ω₀.idxOf x = Ω₀.idxOf y → x = y := fun hx hy he => by
    have h1' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
    have h2' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
    rw [← h1', ← h2']; simp only [he]
  have : Ω₀.idxOf u ≠ Ω₀.idxOf v := fun h => huv (hinj hu hv h)
  have : Ω₀.idxOf p ≠ Ω₀.idxOf u := fun h => hpu (hinj hp hu h)
  have : Ω₀.idxOf p ≠ Ω₀.idxOf v := fun h => hpv (hinj hp hv h)
  have : Ω₀.idxOf q ≠ Ω₀.idxOf u := fun h => hqu (hinj hq hu h)
  have : Ω₀.idxOf q ≠ Ω₀.idxOf v := fun h => hqv (hinj hq hv h)
  unfold CyclicBetween at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega

/-- General walk on `C 0` avoiding `D.pO col` between two indices `t₁, t₂ < ov.length` that lie
in the same complementary arc of `qX = col` and `qY = w + col`. -/
private lemma cc_ring0_arc_walk {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (col : Fin w) (t₁ t₂ : ℕ)
    (ht1 : t₁ < ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).length)
    (ht2 : t₂ < ((D.ringCyc ⟨0, hs⟩).verts.rotate (D.rot ⟨0, hs⟩)).length)
    (hsame :
      let r0 : Fin s := ⟨0, hs⟩
      let qX : Fin (2 * w) := ⟨col.1, by omega⟩
      let qY : Fin (2 * w) := ⟨w + col.1, by omega⟩
      ((D.cHi r0 qX < t₁ ∧ t₁ < D.cLo r0 qY ∧ D.cHi r0 qX < t₂ ∧ t₂ < D.cLo r0 qY) ∨
       ((t₁ < D.cLo r0 qX ∨ D.cHi r0 qY < t₁) ∧ (t₂ < D.cLo r0 qX ∨ D.cHi r0 qY < t₂)))) :
    let r0 : Fin s := ⟨0, hs⟩
    let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
    ∃ A : List ℕ, A ≠ [] ∧ A.head? = some (ov[t₁]'ht1) ∧ A.getLast? = some (ov[t₂]'ht2) ∧
      (∀ x ∈ A, x ∈ (C r0).verts ∧ x ∉ (D.pO col).verts) ∧
      (∀ k (hk : k + 1 < A.length),
        ∃ e : Fin S.graph.m, e.1 ∈ (C r0).edges ∧
          Joins (S.graph.edge e) (A[k]'(by omega)) (A[k + 1]'hk) ∧
          S.graph.adj.Adj (A[k]'(by omega)) (A[k + 1]'hk)) := by
  intro r0 ov
  have hL2 : 2 ≤ (D.ringCyc r0).verts.length := by
    have h0 := D.hc_bounds r0 ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r0 ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r0 (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  have hov_len : ov.length = (D.ringCyc r0).verts.length := by simp [ov]
  have hov_nd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hov_mem_C0 : ∀ t (ht : t < ov.length), ov[t]'ht ∈ (C r0).verts := fun t ht =>
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have hov_not_pO : ∀ (c : Fin w) (t : ℕ) (ht : t < ov.length),
      ¬ (D.cLo r0 ⟨c.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨c.1, by omega⟩) →
      ¬ (D.cLo r0 ⟨w + c.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨w + c.1, by omega⟩) →
      ov[t]'ht ∉ (D.pO c).verts := by
    intro c t ht hnotX hnotY hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
    rcases (D.hxy_mem_C c r0 k hk).mp (hgk ▸ hov_mem_C0 t ht) with hX | hY
    · obtain ⟨t', ht1', ht2', _, heq⟩ := (D.hc_mem_X r0 c _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq; exact hnotX ⟨by omega, by omega⟩
    · obtain ⟨t', ht1', ht2', _, heq⟩ := (D.hc_mem_Y r0 c _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq; exact hnotY ⟨by omega, by omega⟩
  let qX : Fin (2 * w) := ⟨col.1, by omega⟩
  let qY : Fin (2 * w) := ⟨w + col.1, by omega⟩
  have hq_s := D.hc_strict r0 (show qX < qY from Fin.mk_lt_mk.mpr (by omega))
  have hqXb := D.hc_bounds r0 qX; have hqYb := D.hc_bounds r0 qY
  have hstep_C0 : ∀ k : ℕ, ∃ e : Fin S.graph.m, e.1 ∈ (C r0).edges ∧
      Joins (S.graph.edge e)
        (ov[k % ov.length]'(Nat.mod_lt _ (by omega)))
        (ov[(k + 1) % ov.length]'(Nat.mod_lt _ (by omega))) ∧
      S.graph.adj.Adj
        (ov[k % ov.length]'(Nat.mod_lt _ (by omega)))
        (ov[(k + 1) % ov.length]'(Nat.mod_lt _ (by omega))) := by
    intro k
    have hadj := cycle_adj_rot_ni (D.hringCyc_isCycle r0) hL2 (D.rot r0) k
    have hlen : (D.ringCyc r0).verts.length = (D.ringCyc r0).edges.length := (D.hringCyc_isCycle r0).2.1.symm
    let idx := (k % (D.ringCyc r0).verts.length + D.rot r0) % (D.ringCyc r0).verts.length
    have hidx_lt : idx < (D.ringCyc r0).edges.length := by rw [← hlen]; exact Nat.mod_lt _ (by omega)
    obtain ⟨hlt, hjo⟩ := (D.hringCyc_isCycle r0).2.2.2.2.2 ⟨idx, hidx_lt⟩
    refine ⟨⟨(D.ringCyc r0).edges[idx]'hidx_lt, hlt⟩, (D.hringCyc_edges r0 _).mp (List.getElem_mem hidx_lt),
      ?_, by simpa only [hov_len] using hadj⟩
    have h1 : (D.ringCyc r0).verts.getD idx 0 = ov[k % ov.length]'(Nat.mod_lt _ (by omega)) := by
      rw [List.getD_eq_getElem (D.ringCyc r0).verts 0 (n := idx) (Nat.mod_lt _ (by omega))]
      dsimp only [ov]; rw [List.getElem_rotate]; congr 1
      simp only [List.length_rotate, idx]
    have h2 : (D.ringCyc r0).verts.getD ((idx + 1) % (D.ringCyc r0).verts.length) 0 =
        ov[(k + 1) % ov.length]'(Nat.mod_lt _ (by omega)) := by
      rw [List.getD_eq_getElem (D.ringCyc r0).verts 0 (n := (idx + 1) % (D.ringCyc r0).verts.length) (Nat.mod_lt _ (by omega))]
      dsimp only [ov]; rw [List.getElem_rotate]; congr 1
      simp only [List.length_rotate, idx]
      calc ((k % (D.ringCyc r0).verts.length + D.rot r0) % (D.ringCyc r0).verts.length + 1) % (D.ringCyc r0).verts.length
          = (k % (D.ringCyc r0).verts.length + D.rot r0 + 1) % (D.ringCyc r0).verts.length := Nat.mod_add_mod _ _ _
        _ = (k % (D.ringCyc r0).verts.length + (D.rot r0 + 1)) % (D.ringCyc r0).verts.length := by rw [Nat.add_assoc]
        _ = (k + (D.rot r0 + 1)) % (D.ringCyc r0).verts.length := Nat.mod_add_mod _ _ _
        _ = (k + 1 + D.rot r0) % (D.ringCyc r0).verts.length := by congr 1; omega
        _ = ((k + 1) % (D.ringCyc r0).verts.length + D.rot r0) % (D.ringCyc r0).verts.length := (Nat.mod_add_mod _ _ _).symm
    rwa [h1, h2] at hjo
  have hmk_fwd : ∀ (s d : ℕ) (hs_lt : s < ov.length)
      (hsafe : ∀ j ≤ d, let t := (s + j) % ov.length;
        (D.cHi r0 qX < t ∧ t < D.cLo r0 qY) ∨ (t < D.cLo r0 qX ∨ D.cHi r0 qY < t)),
      ∃ A : List ℕ, A ≠ [] ∧ A.head? = some (ov[s]'hs_lt) ∧
        A.getLast? = some (ov[(s + d) % ov.length]'(Nat.mod_lt _ (by omega))) ∧
        (∀ x ∈ A, x ∈ (C r0).verts ∧ x ∉ (D.pO col).verts) ∧
        (∀ k (hk : k + 1 < A.length), ∃ e : Fin S.graph.m, e.1 ∈ (C r0).edges ∧
          Joins (S.graph.edge e) (A[k]'(by omega)) (A[k + 1]'hk) ∧
          S.graph.adj.Adj (A[k]'(by omega)) (A[k + 1]'hk)) := by
    intro s d hs_lt hsafe
    let A := List.ofFn fun j : Fin (d + 1) => ov[(s + j.1) % ov.length]'(Nat.mod_lt _ (by omega))
    refine ⟨A, List.ne_nil_of_length_pos (by simp [A]), ?_, ?_, ?_, ?_⟩
    · rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by simp [A])), List.head_eq_getElem_zero]
      simp only [A, List.getElem_ofFn, Nat.add_zero, Nat.mod_eq_of_lt hs_lt]
    · rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos (by simp [A])), List.getLast_eq_getElem]
      simp only [A, List.length_ofFn, List.getElem_ofFn, Nat.add_sub_cancel]
    · intro x hx; simp only [A, List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
      have hs' := hsafe j.1 (by omega)
      exact ⟨hov_mem_C0 _ _, hov_not_pO col _ _ (by dsimp only [qX, qY] at *; omega) (by dsimp only [qX, qY] at *; omega)⟩
    · intro k hk; simp only [A, List.length_ofFn] at hk; simp only [A, List.getElem_ofFn]
      have h1 : s + (k + 1) = s + k + 1 := by omega
      simpa only [h1] using hstep_C0 (s + k)
  have hrev_walk : ∀ {u v : ℕ} {A : List ℕ},
      A ≠ [] → A.head? = some u → A.getLast? = some v →
      (∀ x ∈ A, x ∈ (C r0).verts ∧ x ∉ (D.pO col).verts) →
      (∀ k (hk : k + 1 < A.length), ∃ e : Fin S.graph.m, e.1 ∈ (C r0).edges ∧
        Joins (S.graph.edge e) (A[k]'(by omega)) (A[k + 1]'hk) ∧
        S.graph.adj.Adj (A[k]'(by omega)) (A[k + 1]'hk)) →
      ∃ A' : List ℕ, A' ≠ [] ∧ A'.head? = some v ∧ A'.getLast? = some u ∧
        (∀ x ∈ A', x ∈ (C r0).verts ∧ x ∉ (D.pO col).verts) ∧
        (∀ k (hk : k + 1 < A'.length), ∃ e : Fin S.graph.m, e.1 ∈ (C r0).edges ∧
          Joins (S.graph.edge e) (A'[k]'(by omega)) (A'[k + 1]'hk) ∧
          S.graph.adj.Adj (A'[k]'(by omega)) (A'[k + 1]'hk)) := by
    intro u v A hne hh ht hsub hst
    refine ⟨A.reverse, by simpa using hne, by rw [List.head?_reverse, ht], by rw [List.getLast?_reverse, hh],
      fun x hx => hsub x (List.mem_reverse.mp hx), fun k hk => ?_⟩
    rw [List.length_reverse] at hk; rw [List.getElem_reverse, List.getElem_reverse]
    obtain ⟨e, he, hjo, hadj⟩ := hst (A.length - 1 - (k + 1)) (by omega)
    have h1 : A.length - 1 - (k + 1) + 1 = A.length - 1 - k := by omega
    have hjo' : Joins (S.graph.edge e) (A[A.length - 1 - (k + 1)]'(by omega)) (A[A.length - 1 - k]'(by omega)) := by
      simpa only [h1] using hjo
    have hadj' : S.graph.adj.Adj (A[A.length - 1 - (k + 1)]'(by omega)) (A[A.length - 1 - k]'(by omega)) := by
      simpa only [h1] using hadj
    exact ⟨e, he, by unfold Joins; exact Or.symm hjo', hadj'.symm⟩
  change ((D.cHi r0 qX < t₁ ∧ t₁ < D.cLo r0 qY ∧ D.cHi r0 qX < t₂ ∧ t₂ < D.cLo r0 qY) ∨
       ((t₁ < D.cLo r0 qX ∨ D.cHi r0 qY < t₁) ∧ (t₂ < D.cLo r0 qX ∨ D.cHi r0 qY < t₂))) at hsame
  change t₁ < ov.length at ht1; change t₂ < ov.length at ht2
  rcases hsame with ⟨h1l, h1h, h2l, h2h⟩ | ⟨hs1, hs2⟩
  · by_cases h12 : t₁ ≤ t₂
    · obtain ⟨A, hne, hh, ht, hsub, hst⟩ := hmk_fwd t₁ (t₂ - t₁) ht1 (fun j hj => by
        have hm : (t₁ + j) % ov.length = t₁ + j := Nat.mod_eq_of_lt (by omega)
        rw [hm]; exact Or.inl ⟨by omega, by omega⟩)
      have hmod : (t₁ + (t₂ - t₁)) % ov.length = t₂ := by rw [show t₁ + (t₂ - t₁) = t₂ by omega]; exact Nat.mod_eq_of_lt ht2
      exact ⟨A, hne, hh, by simpa only [hmod] using ht, hsub, hst⟩
    · obtain ⟨A, hne, hh, ht, hsub, hst⟩ := hmk_fwd t₂ (t₁ - t₂) ht2 (fun j hj => by
        have hm : (t₂ + j) % ov.length = t₂ + j := Nat.mod_eq_of_lt (by omega)
        rw [hm]; exact Or.inl ⟨by omega, by omega⟩)
      have hmod : (t₂ + (t₁ - t₂)) % ov.length = t₁ := by rw [show t₂ + (t₁ - t₂) = t₁ by omega]; exact Nat.mod_eq_of_lt ht1
      exact hrev_walk hne hh (by simpa only [hmod] using ht) hsub hst
  · let lin : ℕ → ℕ := fun t => if D.cHi r0 qY < t then t else t + ov.length
    have hlin_mod : ∀ t < ov.length, lin t % ov.length = t := fun t ht => by
      dsimp only [lin]; split_ifs
      · exact Nat.mod_eq_of_lt ht
      · rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt ht
    have hlin_safe : ∀ x, D.cHi r0 qY < x → x < D.cLo r0 qX + ov.length →
        x % ov.length < D.cLo r0 qX ∨ D.cHi r0 qY < x % ov.length := fun x h1 h2 => by
      by_cases hx : x < ov.length
      · rw [Nat.mod_eq_of_lt hx]; exact Or.inr h1
      · have hm : x % ov.length = x - ov.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm]; exact Or.inl (by omega)
    have hlin1 : D.cHi r0 qY < lin t₁ ∧ lin t₁ < D.cLo r0 qX + ov.length := by
      dsimp only [lin]; rcases hs1 with h | h <;> (split_ifs <;> omega)
    have hlin2 : D.cHi r0 qY < lin t₂ ∧ lin t₂ < D.cLo r0 qX + ov.length := by
      dsimp only [lin]; rcases hs2 with h | h <;> (split_ifs <;> omega)
    by_cases h12 : lin t₁ ≤ lin t₂
    · obtain ⟨A, hne, hh, ht, hsub, hst⟩ := hmk_fwd t₁ (lin t₂ - lin t₁) ht1 (fun j hj => by
        have hm : (t₁ + j) % ov.length = (lin t₁ + j) % ov.length :=
          calc (t₁ + j) % ov.length = (lin t₁ % ov.length + j) % ov.length := by rw [hlin_mod t₁ ht1]
            _ = (lin t₁ + j) % ov.length := Nat.mod_add_mod _ _ _
        rw [hm]; exact Or.inr (hlin_safe (lin t₁ + j) (by omega) (by omega)))
      have hmod : (t₁ + (lin t₂ - lin t₁)) % ov.length = t₂ :=
        calc (t₁ + (lin t₂ - lin t₁)) % ov.length
            = (lin t₁ % ov.length + (lin t₂ - lin t₁)) % ov.length := by rw [hlin_mod t₁ ht1]
          _ = (lin t₁ + (lin t₂ - lin t₁)) % ov.length := Nat.mod_add_mod _ _ _
          _ = lin t₂ % ov.length := by rw [show lin t₁ + (lin t₂ - lin t₁) = lin t₂ by omega]
          _ = t₂ := hlin_mod t₂ ht2
      exact ⟨A, hne, hh, by simpa only [hmod] using ht, hsub, hst⟩
    · obtain ⟨A, hne, hh, ht, hsub, hst⟩ := hmk_fwd t₂ (lin t₁ - lin t₂) ht2 (fun j hj => by
        have hm : (t₂ + j) % ov.length = (lin t₂ + j) % ov.length :=
          calc (t₂ + j) % ov.length = (lin t₂ % ov.length + j) % ov.length := by rw [hlin_mod t₂ ht2]
            _ = (lin t₂ + j) % ov.length := Nat.mod_add_mod _ _ _
        rw [hm]; exact Or.inr (hlin_safe (lin t₂ + j) (by omega) (by omega)))
      have hmod : (t₂ + (lin t₁ - lin t₂)) % ov.length = t₁ :=
        calc (t₂ + (lin t₁ - lin t₂)) % ov.length
            = (lin t₂ % ov.length + (lin t₁ - lin t₂)) % ov.length := by rw [hlin_mod t₂ ht2]
          _ = (lin t₂ + (lin t₁ - lin t₂)) % ov.length := Nat.mod_add_mod _ _ _
          _ = lin t₁ % ov.length := by rw [show lin t₂ + (lin t₁ - lin t₂) = lin t₁ by omega]
          _ = t₁ := hlin_mod t₁ ht1
      exact hrev_walk hne hh (by simpa only [hmod] using ht) hsub hst

/-! ## Private `O_0`-walk helpers and segment-separation lemma -/

private lemma cc_join_walk {S : Society} {R : Rendition} (hCyl : R.IsCylindrical)
    {Forb : List ℕ} {P1 P2 : List ℕ} {u m v : ℕ}
    (h1ne : P1 ≠ []) (h2ne : P2 ≠ [])
    (h1h : P1.head? = some u) (h1t : P1.getLast? = some m)
    (h2h : P2.head? = some m) (h2t : P2.getLast? = some v)
    (h1sub : ∀ x ∈ P1, x < S.graph.n ∧ x ∉ Forb)
    (h2sub : ∀ x ∈ P2, x < S.graph.n ∧ x ∉ Forb)
    (h1s : ∀ x ∈ P1, x ≠ u → x ≠ m → x ∉ S.sites)
    (h2s : ∀ x ∈ P2, x ≠ m → x ≠ v → x ∉ S.sites)
    (hmS : m ∉ S.sites)
    (h1st : ∀ i (hi : i + 1 < P1.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
      Joins (S.graph.edge e) (P1[i]'(by omega)) (P1[i + 1]'hi) ∧ S.graph.adj.Adj (P1[i]'(by omega)) (P1[i + 1]'hi))
    (h2st : ∀ i (hi : i + 1 < P2.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
      Joins (S.graph.edge e) (P2[i]'(by omega)) (P2[i + 1]'hi) ∧ S.graph.adj.Adj (P2[i]'(by omega)) (P2[i + 1]'hi)) :
    ∃ Q : List ℕ, Q ≠ [] ∧ Q.head? = some u ∧ Q.getLast? = some v ∧
      (∀ x ∈ Q, x < S.graph.n ∧ x ∉ Forb) ∧
      (∀ x ∈ Q, x ≠ u → x ≠ v → x ∉ S.sites) ∧
      (∀ i (hi : i + 1 < Q.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
        Joins (S.graph.edge e) (Q[i]'(by omega)) (Q[i + 1]'hi) ∧ S.graph.adj.Adj (Q[i]'(by omega)) (Q[i + 1]'hi)) := by
  cases h2eq : P2 with
  | nil => exact (h2ne h2eq).elim
  | cons p0 ps =>
    rw [h2eq] at h2h h2t h2sub h2s h2st
    have hp0 : p0 = m := Option.some.inj h2h; subst p0
    have h1l : P1[P1.length - 1]'(by have := List.length_pos_of_ne_nil h1ne; omega) = m := by
      rw [List.getLast?_eq_getLast_of_ne_nil h1ne, List.getLast_eq_getElem] at h1t; exact Option.some.inj h1t
    refine ⟨P1 ++ ps, List.append_ne_nil_of_left_ne_nil h1ne _,
      by rw [List.head?_append_of_ne_nil _ h1ne]; exact h1h,
      by cases ps with
         | nil => rw [List.append_nil, h1t]; simpa using h2t
         | cons x xs => rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x xs)]; simpa using h2t,
      fun x hx => (List.mem_append.mp hx).elim (h1sub x) (fun h => h2sub x (List.mem_cons_of_mem _ h)),
      fun x hx hxu hxv => by
        by_cases hxm : x = m
        · exact hxm ▸ hmS
        · exact (List.mem_append.mp hx).elim (fun h => h1s x h hxu hxm) (fun h => h2s x (List.mem_cons_of_mem _ h) hxm hxv),
      fun i hi => ?_⟩
    simp only [List.length_append] at hi
    by_cases h1 : i + 1 < P1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact h1st i h1
    · by_cases h2 : i + 1 = P1.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hi_eq : P1[i]'(by omega) = m := by rw [← h1l]; congr 1; omega
        have h0 : i + 1 - P1.length = 0 := by omega
        rw [hi_eq]; simp only [h0]; exact h2st 0 (by simp; omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hidx : i + 1 - P1.length = (i - P1.length) + 1 := by omega
        have hst := h2st (i - P1.length + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at hst; simpa only [hidx] using hst

private lemma cc_rev_walk {S : Society} {R : Rendition} (hCyl : R.IsCylindrical)
    {Forb : List ℕ} {P0 : List ℕ} {u v : ℕ}
    (hne : P0 ≠ []) (hh : P0.head? = some u) (ht : P0.getLast? = some v)
    (hsub : ∀ x ∈ P0, x < S.graph.n ∧ x ∉ Forb)
    (hsit : ∀ x ∈ P0, x ≠ u → x ≠ v → x ∉ S.sites)
    (hst : ∀ i (hi : i + 1 < P0.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
      Joins (S.graph.edge e) (P0[i]'(by omega)) (P0[i + 1]'hi) ∧ S.graph.adj.Adj (P0[i]'(by omega)) (P0[i + 1]'hi)) :
    ∃ Q : List ℕ, Q ≠ [] ∧ Q.head? = some v ∧ Q.getLast? = some u ∧
      (∀ x ∈ Q, x < S.graph.n ∧ x ∉ Forb) ∧
      (∀ x ∈ Q, x ≠ v → x ≠ u → x ∉ S.sites) ∧
      (∀ i (hi : i + 1 < Q.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
        Joins (S.graph.edge e) (Q[i]'(by omega)) (Q[i + 1]'hi) ∧ S.graph.adj.Adj (Q[i]'(by omega)) (Q[i + 1]'hi)) := by
  refine ⟨P0.reverse, by simpa using hne, by rw [List.head?_reverse, ht], by rw [List.getLast?_reverse, hh],
    fun x hx => hsub x (List.mem_reverse.mp hx),
    fun x hx h1 h2 => hsit x (List.mem_reverse.mp hx) h2 h1, fun i hi => ?_⟩
  rw [List.length_reverse] at hi; rw [List.getElem_reverse, List.getElem_reverse]
  obtain ⟨e, he, hjo, hadj⟩ := hst (P0.length - 1 - (i + 1)) (by omega)
  have h1 : P0.length - 1 - (i + 1) + 1 = P0.length - 1 - i := by omega
  have hjo' : Joins (S.graph.edge e) (P0[P0.length - 1 - (i + 1)]'(by omega)) (P0[P0.length - 1 - i]'(by omega)) := by
    simpa only [h1] using hjo
  have hadj' : S.graph.adj.Adj (P0[P0.length - 1 - (i + 1)]'(by omega)) (P0[P0.length - 1 - i]'(by omega)) := by
    simpa only [h1] using hadj
  exact ⟨e, he, by unfold Joins; exact Or.symm hjo', hadj'.symm⟩

private lemma cc_ray_X {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (col nb : Fin w) (hne : nb ≠ col) :
    let r0 : Fin s := ⟨0, hs⟩
    ∃ Ray : List ℕ, Ray ≠ [] ∧ Ray.head? = some (D.xs nb) ∧
      Ray.getLast? = some ((D.pO nb).verts[D.xLo nb r0]'(by have := D.hxy_ord nb r0; omega)) ∧
      (∀ x ∈ Ray, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
      (∀ x ∈ Ray, x ≠ D.xs nb → x ∉ S.sites) ∧
      (∀ i (hi : i + 1 < Ray.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
        Joins (S.graph.edge e) (Ray[i]'(by omega)) (Ray[i + 1]'hi) ∧ S.graph.adj.Adj (Ray[i]'(by omega)) (Ray[i + 1]'hi)) := by
  intro r0
  have hpart0 := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)
  let R0 := (pathSlice (D.pO nb) 0 (D.xLo nb r0) (Nat.zero_le _) (by have := D.hxy_ord nb r0; omega)).verts
  have hR0p := pathSlice_isPathIn (D.hpO_path nb).1 (Nat.zero_le _) (by have := D.hxy_ord nb r0; omega : D.xLo nb r0 < (D.pO nb).verts.length)
  refine ⟨R0, hR0p.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_eq_some_head hR0p.1, List.head_eq_getElem_zero]
    simp only [pathSlice_getElem, Nat.add_zero, path_verts_zero_ni (D.hpO_path nb).1.1, D.hpO_first nb]
  · rw [List.getLast?_eq_getLast_of_ne_nil hR0p.1, List.getLast_eq_getElem]
    simp only [pathSlice_length, pathSlice_getElem]; congr 2; omega
  · intro x hx
    rcases (pathSlice_verts_mem _ _ x).mp hx with ⟨m, _, _, hm, rfl⟩
    exact ⟨(D.hpO_path nb).1.2.2.2.1 _ (List.getElem_mem hm),
           Set.disjoint_left.mp (D.hpO_disj nb col hne) (List.getElem_mem hm)⟩
  · intro x hx hxn hxS
    rcases (pathSlice_verts_mem _ _ x).mp hx with ⟨m, _, hm2, hm, rfl⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hxn (by subst h; rw [path_verts_zero_ni (D.hpO_path nb).1.1, D.hpO_first nb])
    have hml : m + 1 < (D.pO nb).verts.length := by have := D.hxy_ord nb r0; omega
    have hin : (D.pO nb).verts[m]'hm ∈ (D.pO nb).inner := by
      unfold Path.inner; rw [List.mem_iff_getElem]
      refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
      rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
    exact (D.hpO_path nb).2 _ hin hxS
  · intro i hi
    dsimp only [R0] at hi ⊢; rw [pathSlice_length] at hi; simp only [pathSlice_getElem, Nat.zero_add]
    have hke : i < (D.pO nb).edges.length := by have := (D.hpO_path nb).1.2.2.1; have := D.hxy_ord nb r0; omega
    obtain ⟨hlt, _, hjo⟩ := (D.hpO_path nb).1.2.2.2.2 ⟨i, hke⟩
    rw [List.getD_eq_getElem (D.pO nb).verts 0 (n := i) (by have := D.hxy_ord nb r0; omega),
        List.getD_eq_getElem (D.pO nb).verts 0 (n := i + 1) (by have := D.hxy_ord nb r0; omega)] at hjo
    have hnot_ctr : (D.pO nb).edges[i]'hke ∉ (R.cells[R.center]'hCyl.1).edges := by
      intro hctr
      obtain ⟨_, he1, he2⟩ := hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem hCyl.1) _ hctr
      have hiI : (D.pO nb).verts[i]'(by have := D.hxy_ord nb r0; omega) ∈
          (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0))).verts :=
        hjo.elim (fun j => hpart0.2.2.2.2.2.2.2.1 _ (j.1 ▸ he1)) (fun j => hpart0.2.2.2.2.2.2.2.1 _ (j.2 ▸ he2))
      exact D.hxy_not_inner nb r0 i (by have := D.hxy_ord nb r0; omega) (Or.inl (by omega)) (Or.inl hiI)
    exact ⟨⟨(D.pO nb).edges[i]'hke, hlt⟩, hnot_ctr, hjo, path_adj_step_ni (D.hpO_path nb).1 i (by have := D.hxy_ord nb r0; omega)⟩

private lemma cc_ray_Y {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (col nb : Fin w) (hne : nb ≠ col) :
    let r0 : Fin s := ⟨0, hs⟩
    ∃ Ray : List ℕ, Ray ≠ [] ∧
      Ray.head? = some ((D.pO nb).verts[D.yHi nb r0]'(D.hxy_ord nb r0).2.2.2.2) ∧
      Ray.getLast? = some (D.ys nb) ∧
      (∀ x ∈ Ray, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
      (∀ x ∈ Ray, x ≠ D.ys nb → x ∉ S.sites) ∧
      (∀ i (hi : i + 1 < Ray.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
        Joins (S.graph.edge e) (Ray[i]'(by omega)) (Ray[i + 1]'hi) ∧ S.graph.adj.Adj (Ray[i]'(by omega)) (Ray[i + 1]'hi)) := by
  intro r0
  have hpart0 := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)
  have hlen_p := (D.hxy_ord nb r0).2.2.2.2
  let R0 := (pathSlice (D.pO nb) (D.yHi nb r0) ((D.pO nb).verts.length - 1) (by omega) (by omega)).verts
  have hR0p := pathSlice_isPathIn (D.hpO_path nb).1 (by omega : D.yHi nb r0 ≤ (D.pO nb).verts.length - 1) (by omega)
  refine ⟨R0, hR0p.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_eq_some_head hR0p.1, List.head_eq_getElem_zero]
    simp only [pathSlice_getElem, Nat.add_zero]
  · rw [List.getLast?_eq_getLast_of_ne_nil hR0p.1, List.getLast_eq_getElem]
    simp only [pathSlice_length, pathSlice_getElem]
    rw [← D.hpO_last nb, ← path_verts_last_ni (D.hpO_path nb).1.1]; congr 2; omega
  · intro x hx
    rcases (pathSlice_verts_mem _ _ x).mp hx with ⟨m, _, _, hm, rfl⟩
    exact ⟨(D.hpO_path nb).1.2.2.2.1 _ (List.getElem_mem hm),
           Set.disjoint_left.mp (D.hpO_disj nb col hne) (List.getElem_mem hm)⟩
  · intro x hx hxn hxS
    rcases (pathSlice_verts_mem _ _ x).mp hx with ⟨m, hm1, _, hm, rfl⟩
    have hml : m + 1 < (D.pO nb).verts.length := by
      by_contra hge; apply hxn; rw [← D.hpO_last nb, ← path_verts_last_ni (D.hpO_path nb).1.1]; congr 1; omega
    have hm0 : 0 < m := by have := D.hxy_ord nb r0; omega
    have hin : (D.pO nb).verts[m]'hm ∈ (D.pO nb).inner := by
      unfold Path.inner; rw [List.mem_iff_getElem]
      refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
      rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
    exact (D.hpO_path nb).2 _ hin hxS
  · intro i hi
    dsimp only [R0] at hi ⊢; rw [pathSlice_length] at hi; simp only [pathSlice_getElem]
    have hke : D.yHi nb r0 + i < (D.pO nb).edges.length := by have := (D.hpO_path nb).1.2.2.1; omega
    obtain ⟨hlt, _, hjo⟩ := (D.hpO_path nb).1.2.2.2.2 ⟨D.yHi nb r0 + i, hke⟩
    rw [List.getD_eq_getElem (D.pO nb).verts 0 (n := D.yHi nb r0 + i) (by omega),
        List.getD_eq_getElem (D.pO nb).verts 0 (n := D.yHi nb r0 + i + 1) (by omega)] at hjo
    have hnot_ctr : (D.pO nb).edges[D.yHi nb r0 + i]'hke ∉ (R.cells[R.center]'hCyl.1).edges := by
      intro hctr
      obtain ⟨_, he1, he2⟩ := hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem hCyl.1) _ hctr
      have hm1I : (D.pO nb).verts[D.yHi nb r0 + i + 1]'(by omega) ∈
          (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0))).verts :=
        hjo.elim (fun j => hpart0.2.2.2.2.2.2.2.1 _ (j.2 ▸ he2)) (fun j => hpart0.2.2.2.2.2.2.2.1 _ (j.1 ▸ he1))
      exact D.hxy_not_inner nb r0 (D.yHi nb r0 + i + 1) (by omega) (Or.inr (by omega)) (Or.inl hm1I)
    have hm1 : D.yHi nb r0 + (i + 1) = D.yHi nb r0 + i + 1 := by omega
    exact ⟨⟨(D.pO nb).edges[D.yHi nb r0 + i]'hke, hlt⟩, hnot_ctr,
      by simpa only [hm1, Fin.getElem_fin] using hjo,
      by simpa only [hm1] using path_adj_step_ni (D.hpO_path nb).1 (D.yHi nb r0 + i) (by omega)⟩

private lemma cc_contra_walk {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    (col : Fin w) (u_end v_end : ℕ) (M : List ℕ)
    (hMne : M ≠ []) (hMh : M.head? = some u_end) (hMt : M.getLast? = some v_end)
    (huS' : u_end ∈ S.sites) (hvS' : v_end ∈ S.sites) (hne_uv : u_end ≠ v_end)
    (hMsub : ∀ x ∈ M, x < S.graph.n ∧ x ∉ (D.pO col).verts)
    (hMsites : ∀ x ∈ M, x ≠ u_end → x ≠ v_end → x ∉ S.sites)
    (hMst : ∀ i (hi : i + 1 < M.length),
      ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
        Joins (S.graph.edge e) (M[i]'(by omega)) (M[i + 1]'hi) ∧
        S.graph.adj.Adj (M[i]'(by omega)) (M[i + 1]'hi))
    (hcross :
      (CyclicBetween (S.sites.idxOf (D.xs col)) (S.sites.idxOf (D.ys col)) (S.sites.idxOf u_end) ∧
       CyclicBetween (S.sites.idxOf (D.ys col)) (S.sites.idxOf (D.xs col)) (S.sites.idxOf v_end)) ∨
      (CyclicBetween (S.sites.idxOf (D.xs col)) (S.sites.idxOf (D.ys col)) (S.sites.idxOf v_end) ∧
       CyclicBetween (S.sites.idxOf (D.ys col)) (S.sites.idxOf (D.xs col)) (S.sites.idxOf u_end))) :
    False := by
  obtain ⟨M', hM'p, hM'h, hM't, hM'sub, hM'step⟩ :=
    shortcut_walk_list M hMne (fun i hi => (hMst i hi).choose_spec.2.2)
  have hM'h' : M'.head? = some u_end := hM'h.trans hMh
  have hM't' : M'.getLast? = some v_end := hM't.trans hMt
  obtain ⟨W_s, hWsp, hWsv, hWse⟩ :=
    list_to_path_in hM'p.1 hM'p.2.1 (fun x hx => (hMsub x (hM'sub x hx)).1)
      (fun e => e ∉ (R.cells[R.center]'hCyl.1).edges) (fun i hi => by
        obtain ⟨j, hj, h1, h2⟩ := hM'step i hi
        obtain ⟨e, he, hjo, _⟩ := hMst j hj
        exact ⟨e, he, h1.symm ▸ h2.symm ▸ hjo⟩)
  have hWsf : W_s.first = u_end := by
    rw [← path_verts_zero_ni hWsp.1]
    have h0 := List.head?_eq_some_head hM'p.1; rw [hM'h', List.head_eq_getElem_zero] at h0
    simpa [hWsv] using Option.some.inj h0.symm
  have hWsl : W_s.last = v_end := by
    rw [← path_verts_last_ni hWsp.1]
    have h0 := List.getLast?_eq_getLast_of_ne_nil hM'p.1; rw [hM't', List.getLast_eq_getElem] at h0
    simpa [hWsv] using Option.some.inj h0.symm
  have hWsin : ∀ v ∈ W_s.inner, v ∉ S.sites := by
    intro v hv
    obtain ⟨hvM', hvf, hvl⟩ := (mem_pathInner_iff_ni hM'p.2.1 hM'h' hM't' v).mp
      (by simpa [Path.inner, pathInner, hWsv] using hv)
    exact hMsites v (hM'sub v hvM') hvf hvl
  obtain ⟨hTr, hCr⟩ := two_path_crooked_transaction hS ⟨hWsp, hWsin⟩ (D.hpO_path col)
    (fun v hv => (hMsub v (hM'sub v (hWsv ▸ hv))).2)
    (hWsf ▸ huS') (hWsl ▸ hvS')
    ((D.hpO_first col) ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col))
    ((D.hpO_last col) ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y col))
    (hWsf ▸ hWsl ▸ hne_uv)
    ((D.hpO_first col) ▸ (D.hpO_last col) ▸ (fun heq => Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X col) (heq ▸ D.ys_mem_Y col)))
    (by simpa only [hWsf, hWsl, D.hpO_first col, D.hpO_last col] using hcross)
  obtain ⟨e, heW, heCtr⟩ := T.ktw_lemma_4_4 hS hR hCyl hTr hCr W_s List.mem_cons_self
  exact hWse e heW heCtr

private lemma cc_seg_no_gap {S : Society} (hS : S.IsValid)
    {Ω₀ : List ℕ} (hdir : Ω₀ = S.sites ∨ Ω₀ = S.sites.reverse) (r : ℕ)
    (Z_seg : List ℕ) (hZseg : IsSegmentList S.sites Z_seg)
    (hZsub : Z_seg.Sublist (Ω₀.rotate r)) (hZne : Z_seg ≠ [])
    (hnot_wrap : ∀ k (hk : k + 1 < Z_seg.length),
      ¬ ((Ω₀.rotate r).idxOf (Z_seg[k]'(by omega)) = 0 ∧
         (Ω₀.rotate r).idxOf (Z_seg[k + 1]'hk) = (Ω₀.rotate r).length - 1))
    (u : ℕ) (hu : u ∈ Ω₀.rotate r)
    (h1 : (Ω₀.rotate r).idxOf (Z_seg[0]'(List.length_pos_of_ne_nil hZne)) ≤ (Ω₀.rotate r).idxOf u)
    (h2 : (Ω₀.rotate r).idxOf u ≤ (Ω₀.rotate r).idxOf (Z_seg[Z_seg.length - 1]'(by have := List.length_pos_of_ne_nil hZne; omega))) :
    u ∈ Z_seg := by
  classical
  have hndS := hS.2.1
  have hnd0 : Ω₀.Nodup := hdir.elim (fun h => h ▸ hndS) (fun h => h ▸ List.nodup_reverse.mpr hndS)
  set Ω' := Ω₀.rotate r with hΩ'_def
  have hnd' : Ω'.Nodup := List.nodup_rotate.mpr hnd0
  by_contra huZ
  have hpos : 0 < S.sites.length := by
    have : u ∈ Ω₀ := List.mem_rotate.mp hu
    have hlen0 : Ω₀.length = S.sites.length := hdir.elim (fun h => by rw [h]) (fun h => by rw [h, List.length_reverse])
    have := List.length_pos_of_ne_nil (List.ne_nil_of_mem this); omega
  let idxZ : Fin Z_seg.length → ℕ := fun k => Ω'.idxOf (Z_seg[k.1]'k.2)
  have hne_0 : idxZ ⟨0, List.length_pos_of_ne_nil hZne⟩ < Ω'.idxOf u :=
    lt_of_le_of_ne h1 fun heq => huZ (by
      have hlt1 := List.idxOf_lt_length_iff.mpr (hZsub.subset (List.getElem_mem (List.length_pos_of_ne_nil hZne)))
      have hlt2 := List.idxOf_lt_length_iff.mpr hu
      have he : Z_seg[0]'(List.length_pos_of_ne_nil hZne) = u := by
        rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]; dsimp only [idxZ] at heq; simp only [heq]
      exact he ▸ List.getElem_mem _)
  let Slt := (Finset.univ : Finset (Fin Z_seg.length)).filter fun k => idxZ k < Ω'.idxOf u
  let k := Slt.max' ⟨⟨0, List.length_pos_of_ne_nil hZne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_0⟩⟩
  have hk_lt : idxZ k < Ω'.idxOf u := (Finset.mem_filter.mp (Finset.max'_mem Slt _)).2
  have hk1_lt : k.1 + 1 < Z_seg.length := by
    by_contra hge
    have heq : k = ⟨Z_seg.length - 1, by have := List.length_pos_of_ne_nil hZne; omega⟩ := Fin.ext (by have := k.2; dsimp only; omega)
    rw [heq] at hk_lt; dsimp only [idxZ] at hk_lt; omega
  have hk1_gt : Ω'.idxOf u < idxZ ⟨k.1 + 1, hk1_lt⟩ := by
    have hge : Ω'.idxOf u ≤ idxZ ⟨k.1 + 1, hk1_lt⟩ := by
      by_contra hlt'
      have hle := Finset.le_max' Slt ⟨k.1 + 1, hk1_lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have : k.1 + 1 ≤ k.1 := hle; omega
    exact lt_of_le_of_ne hge fun heq => huZ (by
      have hlt1 := List.idxOf_lt_length_iff.mpr (hZsub.subset (List.getElem_mem hk1_lt))
      have hlt2 := List.idxOf_lt_length_iff.mpr hu
      have he : u = Z_seg[k.1 + 1]'hk1_lt := by
        rw [← List.getElem_idxOf hlt2, ← List.getElem_idxOf hlt1]; dsimp only [idxZ] at heq; simp only [heq]
      exact he ▸ List.getElem_mem hk1_lt)
  have hstep_gap : idxZ k + 2 ≤ idxZ ⟨k.1 + 1, hk1_lt⟩ := by omega
  obtain ⟨r_seg, h_rseg⟩ := hZseg
  have hmem_k : Z_seg[k.1]'k.2 ∈ S.sites := isSegmentList_subset ⟨r_seg, h_rseg⟩ _ (List.getElem_mem k.2)
  have hmem_k1 : Z_seg[k.1 + 1]'hk1_lt ∈ S.sites := isSegmentList_subset ⟨r_seg, h_rseg⟩ _ (List.getElem_mem hk1_lt)
  have hsucc_S : S.sites.idxOf (Z_seg[k.1 + 1]'hk1_lt) = (S.sites.idxOf (Z_seg[k.1]'k.2) + 1) % S.sites.length := by
    have hpref : ∀ m (hm : m < Z_seg.length), (S.sites.rotate r_seg)[m]'(by have := h_rseg.length_le; omega) = Z_seg[m]'hm := fun m hm => by
      rcases h_rseg with ⟨tail, htail⟩
      have h1' := congrArg (fun l => l[m]?) htail
      rw [List.getElem?_append_left hm, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem (by rw [← htail]; simp; omega)] at h1'
      exact (Option.some.inj h1').symm
    have heq1 : S.sites[(k.1 + r_seg) % S.sites.length]'(Nat.mod_lt _ hpos) = Z_seg[k.1]'k.2 := by rw [← hpref k.1 k.2, List.getElem_rotate]
    have heq2 : S.sites[(k.1 + 1 + r_seg) % S.sites.length]'(Nat.mod_lt _ hpos) = Z_seg[k.1 + 1]'hk1_lt := by rw [← hpref (k.1 + 1) hk1_lt, List.getElem_rotate]
    have hi1 : S.sites.idxOf (Z_seg[k.1]'k.2) = (k.1 + r_seg) % S.sites.length :=
      (hndS.getElem_inj_iff).mp ((List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem_k)).trans heq1.symm)
    have hi2 : S.sites.idxOf (Z_seg[k.1 + 1]'hk1_lt) = (k.1 + 1 + r_seg) % S.sites.length :=
      (hndS.getElem_inj_iff).mp ((List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem_k1)).trans heq2.symm)
    rw [hi1, hi2, Nat.mod_add_mod]; congr 1; omega
  have hlt1 := List.idxOf_lt_length_iff.mpr hmem_k
  have hlt2 := List.idxOf_lt_length_iff.mpr hmem_k1
  have hr_lt := Nat.mod_lt r hpos
  have hexp : ∀ i < S.sites.length, (i + S.sites.length - r % S.sites.length) % S.sites.length =
      if r % S.sites.length ≤ i then i - r % S.sites.length else i + S.sites.length - r % S.sites.length := by
    intro i hi; split_ifs with h
    · rw [show i + S.sites.length - r % S.sites.length = (i - r % S.sites.length) + S.sites.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  dsimp only [idxZ] at hstep_gap
  rw [hΩ'_def] at hstep_gap
  rcases hdir with rfl | rfl
  · have h1' := cc_idxOf_rotate hndS r hmem_k
    have h2' := cc_idxOf_rotate hndS r hmem_k1
    rw [hexp _ hlt1] at h1'; rw [hexp _ hlt2] at h2'
    by_cases hwrap : S.sites.idxOf (Z_seg[k.1]'k.2) + 1 < S.sites.length
    · rw [Nat.mod_eq_of_lt hwrap] at hsucc_S; split_ifs at h1' h2' <;> omega
    · have : S.sites.idxOf (Z_seg[k.1]'k.2) + 1 = S.sites.length := by omega
      rw [this, Nat.mod_self] at hsucc_S; split_ifs at h1' h2' <;> omega
  · have h1' := cc_idxOf_rotate (List.nodup_reverse.mpr hndS) r (List.mem_reverse.mpr hmem_k)
    have h2' := cc_idxOf_rotate (List.nodup_reverse.mpr hndS) r (List.mem_reverse.mpr hmem_k1)
    rw [cc_idxOf_reverse hndS hmem_k, List.length_reverse] at h1'
    rw [cc_idxOf_reverse hndS hmem_k1, List.length_reverse] at h2'
    rw [hexp _ (by omega)] at h1'; rw [hexp _ (by omega)] at h2'
    have hnw : ¬ ((S.sites.reverse.rotate r).idxOf (Z_seg[k.1]'k.2) = 0 ∧
        (S.sites.reverse.rotate r).idxOf (Z_seg[k.1 + 1]'hk1_lt) = S.sites.length - 1) := by
      simpa only [hΩ'_def, List.length_rotate, List.length_reverse] using hnot_wrap k.1 hk1_lt
    by_cases hwrap : S.sites.idxOf (Z_seg[k.1]'k.2) + 1 < S.sites.length
    · rw [Nat.mod_eq_of_lt hwrap] at hsucc_S; split_ifs at h1' h2' <;> omega
    · have : S.sites.idxOf (Z_seg[k.1]'k.2) + 1 = S.sites.length := by omega
      rw [this, Nat.mod_self] at hsucc_S; split_ifs at h1' h2' <;> omega

private lemma cc_no_O0_escape_segment {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs2 : 2 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {L Rf : Fin w} (hLpos : 0 < L.1) (hLR : L.1 < Rf.1) (hRlt : Rf.1 + 1 < w)
    {u0 v0 aS bS : ℕ}
    (haS : aS ∈ S.sites) (haXY : aS ∈ D.subBankX L Rf ∨ aS ∈ D.subBankY L Rf)
    (ha_not : aS ≠ D.xs L ∧ aS ≠ D.xs Rf ∧ aS ≠ D.ys L ∧ aS ≠ D.ys Rf)
    (hbS : bS ∈ S.sites) (hb_not : bS ∉ D.subBankX L Rf ∧ bS ∉ D.subBankY L Rf)
    (ha_disj : aS ∉ (D.pO L).verts ∧ aS ∉ (D.pO Rf).verts)
    (hb_disj : bS ∉ (D.pO L).verts ∧ bS ∉ (D.pO Rf).verts)
    (M0 : List ℕ) (hM0_ne : M0 ≠ []) (hM0_h : M0.head? = some u0) (hM0_t : M0.getLast? = some v0)
    (hM0_sub : ∀ x ∈ M0, x < S.graph.n ∧ x ∉ (D.pO L).verts ∧ x ∉ (D.pO Rf).verts)
    (hM0_sites : ∀ x ∈ M0, x ≠ u0 → x ≠ v0 → x ∉ S.sites)
    (hM0_st : ∀ i (hi : i + 1 < M0.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
      Joins (S.graph.edge e) (M0[i]'(by omega)) (M0[i + 1]'hi) ∧ S.graph.adj.Adj (M0[i]'(by omega)) (M0[i + 1]'hi))
    (hu0_in :
      let r0 : Fin s := ⟨0, hs⟩
      let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
      u0 = aS ∨ ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = u0 ∧
        ((D.cHi r0 ⟨L.1, by omega⟩ < t ∧ t < D.cLo r0 ⟨Rf.1, by omega⟩) ∨
         (D.cHi r0 ⟨w + L.1, by omega⟩ < t ∧ t < D.cLo r0 ⟨w + Rf.1, by omega⟩)))
    (hv0_out :
      let r0 : Fin s := ⟨0, hs⟩
      let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
      v0 = bS ∨ ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v0 ∧
        ((D.cHi r0 ⟨Rf.1, by omega⟩ < t ∧ t < D.cLo r0 ⟨w + L.1, by omega⟩) ∨
         (t < D.cLo r0 ⟨L.1, by omega⟩ ∨ D.cHi r0 ⟨w + Rf.1, by omega⟩ < t))) :
    False := by
  classical
  have hndS := hS.2.1
  have hLR_lt : L < Rf := Fin.mk_lt_mk.mpr hLR
  let r0 : Fin s := ⟨0, hs⟩
  let r1 : Fin s := ⟨1, by omega⟩
  have hpart1 := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r1) (hN.avoids_center r1)) (hN.separates r1)
  have hdisj01 := (T.lemma_10_3_part1 hR hCyl arcChoice hN (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))).1
  have hC0_not_sites : ∀ v ∈ (C r0).verts, v ∉ S.sites := fun v hvC hvS' =>
    Set.disjoint_left.mp hdisj01 (Or.inr hvC) (Or.inl (hpart1.2.2.2.2.2.2.1 v hvS'))
  let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hov_mem_C0 : ∀ t (ht : t < ov.length), ov[t]'ht ∈ (C r0).verts := fun t ht =>
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  let qLX : Fin (2 * w) := ⟨L.1, by omega⟩
  let qRX : Fin (2 * w) := ⟨Rf.1, by omega⟩
  let qLY : Fin (2 * w) := ⟨w + L.1, by omega⟩
  let qRY : Fin (2 * w) := ⟨w + Rf.1, by omega⟩
  have hq_1 := D.hc_strict r0 (show qLX < qRX from Fin.mk_lt_mk.mpr (by omega))
  have hq_2 := D.hc_strict r0 (show qRX < qLY from Fin.mk_lt_mk.mpr (by omega))
  have hq_3 := D.hc_strict r0 (show qLY < qRY from Fin.mk_lt_mk.mpr (by omega))
  let InArcX (t : ℕ) : Prop := D.cHi r0 qLX < t ∧ t < D.cLo r0 qRX
  let InArcY (t : ℕ) : Prop := D.cHi r0 qLY < t ∧ t < D.cLo r0 qRY
  let OutArc1 (t : ℕ) : Prop := D.cHi r0 qRX < t ∧ t < D.cLo r0 qLY
  let OutArc2 (t : ℕ) : Prop := t < D.cLo r0 qLX ∨ D.cHi r0 qRY < t
  have hM0_sub_col : ∀ (col : Fin w), (col = L ∨ col = Rf) → ∀ x ∈ M0, x < S.graph.n ∧ x ∉ (D.pO col).verts := by
    intro col hLRc x hx; exact ⟨(hM0_sub x hx).1, hLRc.elim (fun h => h ▸ (hM0_sub x hx).2.1) (fun h => h ▸ (hM0_sub x hx).2.2)⟩
  have htriv : ∀ (col : Fin w) (x : ℕ), x < S.graph.n → x ∉ (D.pO col).verts →
      ∃ L0 : List ℕ, L0 ≠ [] ∧ L0.head? = some x ∧ L0.getLast? = some x ∧
        (∀ y ∈ L0, y < S.graph.n ∧ y ∉ (D.pO col).verts) ∧
        (∀ y ∈ L0, y ≠ x → y ≠ x → y ∉ S.sites) ∧
        (∀ i (hi : i + 1 < L0.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
          Joins (S.graph.edge e) (L0[i]'(by omega)) (L0[i + 1]'hi) ∧ S.graph.adj.Adj (L0[i]'(by omega)) (L0[i + 1]'hi)) :=
    fun col x hlt hnot => ⟨[x], List.cons_ne_nil _ _, rfl, rfl,
      fun y hy => by simp at hy; subst hy; exact ⟨hlt, hnot⟩,
      fun y hy h1 _ => by simp at hy; exact (h1 hy).elim, fun _ h => by simp at h⟩
  have hext_X_from : ∀ (col nb : Fin w), nb ≠ col →
      ∀ (t : ℕ) (ht : t < ov.length),
      (∀ t_nb, D.cLo r0 ⟨nb.1, by omega⟩ ≤ t_nb → t_nb ≤ D.cHi r0 ⟨nb.1, by omega⟩ →
        ((D.cHi r0 ⟨col.1, by omega⟩ < t_nb ∧ t_nb < D.cLo r0 ⟨w + col.1, by omega⟩ ∧
          D.cHi r0 ⟨col.1, by omega⟩ < t ∧ t < D.cLo r0 ⟨w + col.1, by omega⟩) ∨
         ((t_nb < D.cLo r0 ⟨col.1, by omega⟩ ∨ D.cHi r0 ⟨w + col.1, by omega⟩ < t_nb) ∧
          (t < D.cLo r0 ⟨col.1, by omega⟩ ∨ D.cHi r0 ⟨w + col.1, by omega⟩ < t)))) →
      ∃ L1 : List ℕ, L1 ≠ [] ∧ L1.head? = some (D.xs nb) ∧ L1.getLast? = some (ov[t]'ht) ∧
        (∀ x ∈ L1, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
        (∀ x ∈ L1, x ≠ D.xs nb → x ≠ ov[t]'ht → x ∉ S.sites) ∧
        (∀ i (hi : i + 1 < L1.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
          Joins (S.graph.edge e) (L1[i]'(by omega)) (L1[i + 1]'hi) ∧ S.graph.adj.Adj (L1[i]'(by omega)) (L1[i + 1]'hi)) := by
    intro col nb hne t ht hsame
    obtain ⟨t_nb, ht1, ht2, ht_nb, hgt_nb⟩ := (D.hc_mem_X r0 nb _).mp
      ⟨D.xLo nb r0, le_rfl, (D.hxy_ord nb r0).1, by have := D.hxy_ord nb r0; omega, rfl⟩
    obtain ⟨R1, hR1ne, hR1h, hR1t, hR1sub, hR1sit, hR1st⟩ := cc_ray_X hCyl D col nb hne
    obtain ⟨A1, hA1ne, hA1h, hA1t, hA1sub, hA1st⟩ := cc_ring0_arc_walk D col t_nb t ht_nb ht (hsame t_nb ht1 ht2)
    exact cc_join_walk hCyl hR1ne hA1ne hR1h (hgt_nb.symm ▸ hR1t) hA1h hA1t
      hR1sub (fun x hx => ⟨(hN.grounded r0).1.2.2.2.2.1 x (hA1sub x hx).1, (hA1sub x hx).2⟩)
      (fun x hx h1 _ => hR1sit x hx h1) (fun x hx _ _ => hC0_not_sites x (hA1sub x hx).1)
      (hC0_not_sites _ (hov_mem_C0 t_nb ht_nb)) hR1st
      (fun i hi => by obtain ⟨e, heC, hjo, hadj⟩ := hA1st i hi; exact ⟨e, fun h => hN.avoids_center r0 hCyl.1 e.1 heC h, hjo, hadj⟩)
  have hext_Y_from : ∀ (col nb : Fin w), nb ≠ col →
      ∀ (t : ℕ) (ht : t < ov.length),
      (∀ t_nb, D.cLo r0 ⟨w + nb.1, by omega⟩ ≤ t_nb → t_nb ≤ D.cHi r0 ⟨w + nb.1, by omega⟩ →
        ((D.cHi r0 ⟨col.1, by omega⟩ < t_nb ∧ t_nb < D.cLo r0 ⟨w + col.1, by omega⟩ ∧
          D.cHi r0 ⟨col.1, by omega⟩ < t ∧ t < D.cLo r0 ⟨w + col.1, by omega⟩) ∨
         ((t_nb < D.cLo r0 ⟨col.1, by omega⟩ ∨ D.cHi r0 ⟨w + col.1, by omega⟩ < t_nb) ∧
          (t < D.cLo r0 ⟨col.1, by omega⟩ ∨ D.cHi r0 ⟨w + col.1, by omega⟩ < t)))) →
      ∃ L1 : List ℕ, L1 ≠ [] ∧ L1.head? = some (D.ys nb) ∧ L1.getLast? = some (ov[t]'ht) ∧
        (∀ x ∈ L1, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
        (∀ x ∈ L1, x ≠ D.ys nb → x ≠ ov[t]'ht → x ∉ S.sites) ∧
        (∀ i (hi : i + 1 < L1.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
          Joins (S.graph.edge e) (L1[i]'(by omega)) (L1[i + 1]'hi) ∧ S.graph.adj.Adj (L1[i]'(by omega)) (L1[i + 1]'hi)) := by
    intro col nb hne t ht hsame
    obtain ⟨t_nb, ht1, ht2, ht_nb, hgt_nb⟩ := (D.hc_mem_Y r0 nb _).mp
      ⟨D.yHi nb r0, (D.hxy_ord nb r0).2.2.2.1, le_rfl, (D.hxy_ord nb r0).2.2.2.2, rfl⟩
    obtain ⟨R1_raw, hR1ne, hR1h, hR1t, hR1sub, hR1sit, hR1st⟩ := cc_ray_Y hCyl D col nb hne
    obtain ⟨R1, h1ne, h1h, h1t, h1sub, h1sit, h1st⟩ := cc_rev_walk hCyl hR1ne hR1h hR1t hR1sub (fun x hx _ h2 => hR1sit x hx h2) hR1st
    obtain ⟨A1, hA1ne, hA1h, hA1t, hA1sub, hA1st⟩ := cc_ring0_arc_walk D col t_nb t ht_nb ht (hsame t_nb ht1 ht2)
    exact cc_join_walk hCyl h1ne hA1ne h1h (hgt_nb.symm ▸ h1t) hA1h hA1t
      h1sub (fun x hx => ⟨(hN.grounded r0).1.2.2.2.2.1 x (hA1sub x hx).1, (hA1sub x hx).2⟩)
      (fun x hx h1 h2 => h1sit x hx h1 (hgt_nb ▸ h2)) (fun x hx _ _ => hC0_not_sites x (hA1sub x hx).1)
      (hC0_not_sites _ (hov_mem_C0 t_nb ht_nb)) h1st
      (fun i hi => by obtain ⟨e, heC, hjo, hadj⟩ := hA1st i hi; exact ⟨e, fun h => hN.avoids_center r0 hCyl.1 e.1 heC h, hjo, hadj⟩)
  have hcore : ∀ (Ω₀ : List ℕ) (hdir : Ω₀ = S.sites ∨ Ω₀ = S.sites.reverse)
      (r : ℕ) (hsub : (X ++ Y).Sublist (Ω₀.rotate r)), False := by
    intro Ω₀ hdir r hsub
    have hnd0 : Ω₀.Nodup := hdir.elim (fun h => h ▸ hndS) (fun h => h ▸ List.nodup_reverse.mpr hndS)
    have hmem0 : ∀ x, x ∈ Ω₀ ↔ x ∈ S.sites := hdir.elim (fun h => fun _ => h ▸ Iff.rfl) (fun h => fun _ => h ▸ List.mem_reverse)
    let Ω' := Ω₀.rotate r
    have hnd' : Ω'.Nodup := List.nodup_rotate.mpr hnd0
    have hxL_X := D.xs_mem_X L; have hxR_X := D.xs_mem_X Rf
    have hyL_Y := D.ys_mem_Y L; have hyR_Y := D.ys_mem_Y Rf
    have hxL_S : D.xs L ∈ S.sites := isSegmentList_subset hP.2.2.1 _ hxL_X
    have hxR_S : D.xs Rf ∈ S.sites := isSegmentList_subset hP.2.2.1 _ hxR_X
    have hyL_S : D.ys L ∈ S.sites := isSegmentList_subset hP.2.2.2.1 _ hyL_Y
    have hyR_S : D.ys Rf ∈ S.sites := isSegmentList_subset hP.2.2.2.1 _ hyR_Y
    have hxs_lt : X.idxOf (D.xs L) < X.idxOf (D.xs Rf) := D.xs_idxOf_strictMono hS hP hLR_lt
    have hys_lt : Y.idxOf (D.ys L) < Y.idxOf (D.ys Rf) := D.ys_idxOf_strictMono hS hP hLR_lt
    have hlt_xLxR : Ω'.idxOf (D.xs L) < Ω'.idxOf (D.xs Rf) := by
      have h2 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs L)) (j := X.idxOf (D.xs Rf))
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxL_X; omega)
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxR_X; omega) hxs_lt
      simpa [List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxL_X),
             List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxR_X)] using h2
    have hlt_xRyL : Ω'.idxOf (D.xs Rf) < Ω'.idxOf (D.ys L) := by
      have h2 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs Rf)) (j := X.length + Y.idxOf (D.ys L))
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxR_X; omega)
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyL_Y; omega)
        (by have := List.idxOf_lt_length_iff.mpr hxR_X; omega)
      simp only [List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxR_X),
        List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem_idxOf] at h2
      exact h2
    have hlt_yLyR : Ω'.idxOf (D.ys L) < Ω'.idxOf (D.ys Rf) := by
      have h2 := sublist_idxOf_lt hsub hnd' (i := X.length + Y.idxOf (D.ys L)) (j := X.length + Y.idxOf (D.ys Rf))
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyL_Y; omega)
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyR_Y; omega) (by omega)
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem_idxOf] at h2
      exact h2
    have hcross_from_rot : ∀ (col : Fin w) (u v : ℕ), u ∈ S.sites → v ∈ S.sites →
        ((Ω'.idxOf (D.xs col) < Ω'.idxOf u ∧ Ω'.idxOf u < Ω'.idxOf (D.ys col) ∧
          (Ω'.idxOf v < Ω'.idxOf (D.xs col) ∨ Ω'.idxOf (D.ys col) < Ω'.idxOf v)) ∨
         (Ω'.idxOf (D.xs col) < Ω'.idxOf v ∧ Ω'.idxOf v < Ω'.idxOf (D.ys col) ∧
          (Ω'.idxOf u < Ω'.idxOf (D.xs col) ∨ Ω'.idxOf (D.ys col) < Ω'.idxOf u))) →
        u ≠ v ∧
        ((CyclicBetween (S.sites.idxOf (D.xs col)) (S.sites.idxOf (D.ys col)) (S.sites.idxOf u) ∧
          CyclicBetween (S.sites.idxOf (D.ys col)) (S.sites.idxOf (D.xs col)) (S.sites.idxOf v)) ∨
         (CyclicBetween (S.sites.idxOf (D.xs col)) (S.sites.idxOf (D.ys col)) (S.sites.idxOf v) ∧
          CyclicBetween (S.sites.idxOf (D.ys col)) (S.sites.idxOf (D.xs col)) (S.sites.idxOf u))) := by
      intro col u v huS hvS' hord
      have hxS : D.xs col ∈ S.sites := isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X col)
      have hyS : D.ys col ∈ S.sites := isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y col)
      have hne_uv : u ≠ v := fun h => by subst h; rcases hord with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ <;> omega
      have hne_xy : D.xs col ≠ D.ys col := fun h => Set.disjoint_left.mp hP.2.2.2.2.1 (D.xs_mem_X col) (h ▸ D.ys_mem_Y col)
      have hne_ux : u ≠ D.xs col := fun h => by subst h; rcases hord with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ <;> omega
      have hne_uy : u ≠ D.ys col := fun h => by subst h; rcases hord with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ <;> omega
      have hne_vx : v ≠ D.xs col := fun h => by subst h; rcases hord with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ <;> omega
      have hne_vy : v ≠ D.ys col := fun h => by subst h; rcases hord with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ <;> omega
      refine ⟨hne_uv, ?_⟩
      rcases hord with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hcb := cc_cyclicBetween_of_rot_ord hnd0 r ((hmem0 _).mpr hxS) ((hmem0 _).mpr hyS) ((hmem0 _).mpr huS) ((hmem0 _).mpr hvS') h1 h2 h3
        rcases hdir with rfl | rfl
        · exact Or.inl hcb
        · obtain ⟨g1, g2⟩ := cc_cyclicBetween_rev hndS hxS hyS huS hvS' hne_xy hne_ux hne_uy hne_vx hne_vy hcb.1 hcb.2
          exact Or.inr ⟨g2, g1⟩
      · have hcb := cc_cyclicBetween_of_rot_ord hnd0 r ((hmem0 _).mpr hxS) ((hmem0 _).mpr hyS) ((hmem0 _).mpr hvS') ((hmem0 _).mpr huS) h1 h2 h3
        rcases hdir with rfl | rfl
        · exact Or.inr hcb
        · obtain ⟨g1, g2⟩ := cc_cyclicBetween_rev hndS hxS hyS hvS' huS hne_xy hne_vx hne_vy hne_ux hne_uy hcb.1 hcb.2
          exact Or.inl ⟨g2, g1⟩
    have ha_pos : (Ω'.idxOf (D.xs L) < Ω'.idxOf aS ∧ Ω'.idxOf aS < Ω'.idxOf (D.xs Rf)) ∨
        (Ω'.idxOf (D.ys L) < Ω'.idxOf aS ∧ Ω'.idxOf aS < Ω'.idxOf (D.ys Rf)) := by
      rcases haXY with haX | haY
      · left
        rcases (mem_subSlice_iff (le_of_lt hxs_lt) (List.idxOf_lt_length_iff.mpr hxR_X) aS).mp haX with ⟨k, hk1, hk2, hklt, hgk⟩
        have hk_gt : X.idxOf (D.xs L) < k := lt_of_le_of_ne hk1 fun heq => ha_not.1 (hgk.symm.trans (by subst heq; exact List.getElem_idxOf _))
        have hk_lt : k < X.idxOf (D.xs Rf) := lt_of_le_of_ne hk2 fun heq => ha_not.2.1 (hgk.symm.trans (by subst heq; exact List.getElem_idxOf _))
        have h1 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs L)) (j := k)
          (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) hk_gt
        have h2 := sublist_idxOf_lt hsub hnd' (i := k) (j := X.idxOf (D.xs Rf))
          (by rw [List.length_append]; omega) (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxR_X; omega) hk_lt
        simp only [List.getElem_append_left hklt, List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxL_X),
          List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxR_X), List.getElem_idxOf, hgk] at h1 h2
        exact ⟨h1, h2⟩
      · right
        rcases (mem_subSlice_iff (le_of_lt hys_lt) (List.idxOf_lt_length_iff.mpr hyR_Y) aS).mp haY with ⟨k, hk1, hk2, hklt, hgk⟩
        have hk_gt : Y.idxOf (D.ys L) < k := lt_of_le_of_ne hk1 fun heq => ha_not.2.2.1 (hgk.symm.trans (by subst heq; exact List.getElem_idxOf _))
        have hk_lt : k < Y.idxOf (D.ys Rf) := lt_of_le_of_ne hk2 fun heq => ha_not.2.2.2 (hgk.symm.trans (by subst heq; exact List.getElem_idxOf _))
        have h1 := sublist_idxOf_lt hsub hnd' (i := X.length + Y.idxOf (D.ys L)) (j := X.length + k)
          (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) (by omega)
        have h2 := sublist_idxOf_lt hsub hnd' (i := X.length + k) (j := X.length + Y.idxOf (D.ys Rf))
          (by rw [List.length_append]; omega) (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyR_Y; omega) (by omega)
        simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem_idxOf, hgk] at h1 h2
        exact ⟨h1, h2⟩
    have hv_out_X : Ω'.idxOf bS < Ω'.idxOf (D.xs L) ∨ Ω'.idxOf (D.xs Rf) < Ω'.idxOf bS := by
      by_contra hmid; push Not at hmid
      have hsubX : (D.subBankX L Rf).Sublist Ω' := ((subSlice_sublist X _ _).trans (List.sublist_append_left X Y)).trans hsub
      have hlenX : (D.subBankX L Rf).length = X.idxOf (D.xs Rf) - X.idxOf (D.xs L) + 1 := by
        have := List.idxOf_lt_length_iff.mpr hxR_X
        simp only [CrosscapOrthTransData.subBankX, subSlice, List.length_take, List.length_drop]; omega
      have hneX : D.subBankX L Rf ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h0X : (D.subBankX L Rf)[0]'(List.length_pos_of_ne_nil hneX) = D.xs L := by
        simp [CrosscapOrthTransData.subBankX, subSlice, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hxL_X)]
      have hlX : (D.subBankX L Rf)[(D.subBankX L Rf).length - 1]'(by omega) = D.xs Rf := by
        trans X[X.idxOf (D.xs Rf)]'(List.idxOf_lt_length_iff.mpr hxR_X)
        · simp only [CrosscapOrthTransData.subBankX, subSlice, List.getElem_take, List.getElem_drop]
          congr 1; simp only [CrosscapOrthTransData.subBankX, subSlice, List.length_take, List.length_drop] at hlenX ⊢
          have := List.idxOf_lt_length_iff.mpr hxR_X; omega
        · exact List.getElem_idxOf _
      have hnw : ∀ k (hk : k + 1 < (D.subBankX L Rf).length),
          ¬ (Ω'.idxOf ((D.subBankX L Rf)[k]'(by omega)) = 0 ∧ Ω'.idxOf ((D.subBankX L Rf)[k + 1]'hk) = Ω'.length - 1) := by
        intro k hk ⟨_, h2⟩
        have hle : Ω'.idxOf ((D.subBankX L Rf)[k + 1]'hk) ≤ Ω'.idxOf (D.xs Rf) := by
          by_cases he : k + 1 = (D.subBankX L Rf).length - 1
          · rw [show (D.subBankX L Rf)[k + 1]'hk = D.xs Rf by rw [← hlX]; congr 1]
          · have hlt' := sublist_idxOf_lt hsubX hnd' (i := k + 1) (j := (D.subBankX L Rf).length - 1) hk (by omega) (by omega)
            rw [hlX] at hlt'; exact le_of_lt hlt'
        have hyr_lt : Ω'.idxOf (D.ys Rf) < Ω'.length := List.idxOf_lt_length_iff.mpr (List.mem_rotate.mpr ((hmem0 _).mpr hyR_S))
        omega
      exact hb_not.1 (cc_seg_no_gap hS hdir r _ (subSlice_isSegmentList hP.2.2.1 _ _) hsubX hneX hnw bS
        (List.mem_rotate.mpr ((hmem0 _).mpr hbS)) (h0X.symm ▸ hmid.1) (hlX.symm ▸ hmid.2))
    have hv_out_Y : Ω'.idxOf bS < Ω'.idxOf (D.ys L) ∨ Ω'.idxOf (D.ys Rf) < Ω'.idxOf bS := by
      by_contra hmid; push Not at hmid
      have hsubY : (D.subBankY L Rf).Sublist Ω' := ((subSlice_sublist Y _ _).trans (List.sublist_append_right X Y)).trans hsub
      have hlenY : (D.subBankY L Rf).length = Y.idxOf (D.ys Rf) - Y.idxOf (D.ys L) + 1 := by
        have := List.idxOf_lt_length_iff.mpr hyR_Y
        simp only [CrosscapOrthTransData.subBankY, subSlice, List.length_take, List.length_drop]; omega
      have hneY : D.subBankY L Rf ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h0Y : (D.subBankY L Rf)[0]'(List.length_pos_of_ne_nil hneY) = D.ys L := by
        simp [CrosscapOrthTransData.subBankY, subSlice, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hyL_Y)]
      have hlY : (D.subBankY L Rf)[(D.subBankY L Rf).length - 1]'(by omega) = D.ys Rf := by
        trans Y[Y.idxOf (D.ys Rf)]'(List.idxOf_lt_length_iff.mpr hyR_Y)
        · simp only [CrosscapOrthTransData.subBankY, subSlice, List.getElem_take, List.getElem_drop]
          congr 1; simp only [CrosscapOrthTransData.subBankY, subSlice, List.length_take, List.length_drop] at hlenY ⊢
          have := List.idxOf_lt_length_iff.mpr hyR_Y; omega
        · exact List.getElem_idxOf _
      have hnw : ∀ k (hk : k + 1 < (D.subBankY L Rf).length),
          ¬ (Ω'.idxOf ((D.subBankY L Rf)[k]'(by omega)) = 0 ∧ Ω'.idxOf ((D.subBankY L Rf)[k + 1]'hk) = Ω'.length - 1) := by
        intro k hk ⟨h1, _⟩
        have hge : Ω'.idxOf (D.ys L) ≤ Ω'.idxOf ((D.subBankY L Rf)[k]'(by omega)) := by
          by_cases h0 : k = 0
          · rw [show (D.subBankY L Rf)[k]'(by omega) = D.ys L by rw [← h0Y]; congr 1]
          · have hlt' := sublist_idxOf_lt hsubY hnd' (i := 0) (j := k) (by omega) (by omega) (by omega)
            rw [h0Y] at hlt'; exact le_of_lt hlt'
        omega
      exact hb_not.2 (cc_seg_no_gap hS hdir r _ (subSlice_isSegmentList hP.2.2.2.1 _ _) hsubY hneY hnw bS
        (List.mem_rotate.mpr ((hmem0 _).mpr hbS)) (h0Y.symm ▸ hmid.1) (hlY.symm ▸ hmid.2))
    have hfinish : ∀ (col : Fin w), (col = L ∨ col = Rf) →
        ∀ (u' v' : ℕ), u' ∈ S.sites → v' ∈ S.sites →
        (∃ L1 : List ℕ, L1 ≠ [] ∧ L1.head? = some u' ∧ L1.getLast? = some u0 ∧
          (∀ x ∈ L1, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
          (∀ x ∈ L1, x ≠ u' → x ≠ u0 → x ∉ S.sites) ∧
          (∀ i (hi : i + 1 < L1.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
            Joins (S.graph.edge e) (L1[i]'(by omega)) (L1[i + 1]'hi) ∧ S.graph.adj.Adj (L1[i]'(by omega)) (L1[i + 1]'hi))) →
        (u' = u0 ∨ u0 ∉ S.sites) →
        (∃ L2 : List ℕ, L2 ≠ [] ∧ L2.head? = some v0 ∧ L2.getLast? = some v' ∧
          (∀ x ∈ L2, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
          (∀ x ∈ L2, x ≠ v0 → x ≠ v' → x ∉ S.sites) ∧
          (∀ i (hi : i + 1 < L2.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
            Joins (S.graph.edge e) (L2[i]'(by omega)) (L2[i + 1]'hi) ∧ S.graph.adj.Adj (L2[i]'(by omega)) (L2[i + 1]'hi))) →
        (v' = v0 ∨ v0 ∉ S.sites) →
        ((Ω'.idxOf (D.xs col) < Ω'.idxOf u' ∧ Ω'.idxOf u' < Ω'.idxOf (D.ys col) ∧
          (Ω'.idxOf v' < Ω'.idxOf (D.xs col) ∨ Ω'.idxOf (D.ys col) < Ω'.idxOf v')) ∨
         (Ω'.idxOf (D.xs col) < Ω'.idxOf v' ∧ Ω'.idxOf v' < Ω'.idxOf (D.ys col) ∧
          (Ω'.idxOf u' < Ω'.idxOf (D.xs col) ∨ Ω'.idxOf (D.ys col) < Ω'.idxOf u'))) →
        False := by
      intro col hcolLR u' v' hu'S hv'S hL1 ha_ok hL2 hb_ok hord
      obtain ⟨hne_uv, hcross⟩ := hcross_from_rot col u' v' hu'S hv'S hord
      have hM1 : ∃ M1 : List ℕ, M1 ≠ [] ∧ M1.head? = some u' ∧ M1.getLast? = some v0 ∧
          (∀ x ∈ M1, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
          (∀ x ∈ M1, x ≠ u' → x ≠ v0 → x ∉ S.sites) ∧
          (∀ i (hi : i + 1 < M1.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
            Joins (S.graph.edge e) (M1[i]'(by omega)) (M1[i + 1]'hi) ∧ S.graph.adj.Adj (M1[i]'(by omega)) (M1[i + 1]'hi)) := by
        rcases ha_ok with rfl | ha_ns
        · exact ⟨M0, hM0_ne, hM0_h, hM0_t, hM0_sub_col col hcolLR, hM0_sites, hM0_st⟩
        · rcases hL1 with ⟨L1, h1, h2, h3, h4, h5, h6⟩
          exact cc_join_walk hCyl h1 hM0_ne h2 h3 hM0_h hM0_t h4 (hM0_sub_col col hcolLR) h5 hM0_sites ha_ns h6 hM0_st
      rcases hM1 with ⟨M1, h1ne, h1h, h1t, h1sub, h1sit, h1st⟩
      have hM2 : ∃ M2 : List ℕ, M2 ≠ [] ∧ M2.head? = some u' ∧ M2.getLast? = some v' ∧
          (∀ x ∈ M2, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
          (∀ x ∈ M2, x ≠ u' → x ≠ v' → x ∉ S.sites) ∧
          (∀ i (hi : i + 1 < M2.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
            Joins (S.graph.edge e) (M2[i]'(by omega)) (M2[i + 1]'hi) ∧ S.graph.adj.Adj (M2[i]'(by omega)) (M2[i + 1]'hi)) := by
        rcases hb_ok with rfl | hb_ns
        · exact ⟨M1, h1ne, h1h, h1t, h1sub, h1sit, h1st⟩
        · rcases hL2 with ⟨L2, h2ne, h2h, h2t, h2sub, h2sit, h2st⟩
          exact cc_join_walk hCyl h1ne h2ne h1h h1t h2h h2t h1sub h2sub h1sit h2sit hb_ns h1st h2st
      rcases hM2 with ⟨M2, h2ne, h2h, h2t, h2sub, h2sit, h2st⟩
      exact cc_contra_walk hS hCyl hP D col u' v' M2 h2ne h2h h2t hu'S hv'S hne_uv h2sub h2sit h2st hcross
    have ha_class : ((u0 = aS ∧ Ω'.idxOf (D.xs L) < Ω'.idxOf aS ∧ Ω'.idxOf aS < Ω'.idxOf (D.xs Rf)) ∨
        (∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = u0 ∧ InArcX t)) ∨
        ((u0 = aS ∧ Ω'.idxOf (D.ys L) < Ω'.idxOf aS ∧ Ω'.idxOf aS < Ω'.idxOf (D.ys Rf)) ∨
        (∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = u0 ∧ InArcY t)) := by
      rcases hu0_in with h1 | ⟨t, ht, hgt, hInX | hInY⟩
      · exact ha_pos.elim (fun h => Or.inl (Or.inl ⟨h1, h⟩)) (fun h => Or.inr (Or.inl ⟨h1, h⟩))
      · exact Or.inl (Or.inr ⟨t, ht, hgt, hInX⟩)
      · exact Or.inr (Or.inr ⟨t, ht, hgt, hInY⟩)
    have hb_class : ((v0 = bS ∧ Ω'.idxOf (D.xs Rf) < Ω'.idxOf bS ∧ Ω'.idxOf bS < Ω'.idxOf (D.ys L)) ∨
        (∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v0 ∧ OutArc1 t)) ∨
        ((v0 = bS ∧ (Ω'.idxOf bS < Ω'.idxOf (D.xs L) ∨ Ω'.idxOf (D.ys Rf) < Ω'.idxOf bS)) ∨
        (∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v0 ∧ OutArc2 t)) := by
      rcases hv0_out with h1 | ⟨t, ht, hgt, hO1 | hO2⟩
      · by_cases hmid : Ω'.idxOf (D.xs Rf) < Ω'.idxOf bS ∧ Ω'.idxOf bS < Ω'.idxOf (D.ys L)
        · exact Or.inl (Or.inl ⟨h1, hmid⟩)
        · exact Or.inr (Or.inl ⟨h1, by rcases hv_out_X with h | h <;> rcases hv_out_Y with g | g <;> omega⟩)
      · exact Or.inl (Or.inr ⟨t, ht, hgt, hO1⟩)
      · exact Or.inr (Or.inr ⟨t, ht, hgt, hO2⟩)
    let nbR : Fin w := ⟨Rf.1 + 1, hRlt⟩
    let nbL : Fin w := ⟨L.1 - 1, by omega⟩
    have hnbR_pos : Ω'.idxOf (D.xs Rf) < Ω'.idxOf (D.xs nbR) ∧ Ω'.idxOf (D.xs nbR) < Ω'.idxOf (D.ys L) := by
      have h1 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs Rf)) (j := X.idxOf (D.xs nbR))
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxR_X; omega)
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr (D.xs_mem_X nbR); omega)
        (D.xs_idxOf_strictMono hS hP (Fin.lt_def.mpr (by dsimp only [nbR]; omega)))
      have h2 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs nbR)) (j := X.length + Y.idxOf (D.ys L))
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr (D.xs_mem_X nbR); omega)
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hyL_Y; omega)
        (by have := List.idxOf_lt_length_iff.mpr (D.xs_mem_X nbR); omega)
      simp only [List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxR_X),
        List.getElem_append_left (List.idxOf_lt_length_iff.mpr (D.xs_mem_X nbR)),
        List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem_idxOf] at h1 h2
      exact ⟨h1, h2⟩
    have hnbL_pos : Ω'.idxOf (D.xs nbL) < Ω'.idxOf (D.xs L) := by
      have h1 := sublist_idxOf_lt hsub hnd' (i := X.idxOf (D.xs nbL)) (j := X.idxOf (D.xs L))
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr (D.xs_mem_X nbL); omega)
        (by rw [List.length_append]; have := List.idxOf_lt_length_iff.mpr hxL_X; omega)
        (D.xs_idxOf_strictMono hS hP (Fin.lt_def.mpr (by dsimp only [nbL]; omega)))
      simp only [List.getElem_append_left (List.idxOf_lt_length_iff.mpr (D.xs_mem_X nbL)),
        List.getElem_append_left (List.idxOf_lt_length_iff.mpr hxL_X), List.getElem_idxOf] at h1
      exact h1
    have hne_LR : L ≠ Rf := fun h => by have := congrArg Fin.val h; omega
    have hne_nbR_L : nbR ≠ L := fun h => by have := congrArg Fin.val h; dsimp only [nbR] at this; omega
    have hne_nbR_R : nbR ≠ Rf := fun h => by have := congrArg Fin.val h; dsimp only [nbR] at this; omega
    have hne_nbL_L : nbL ≠ L := fun h => by have := congrArg Fin.val h; dsimp only [nbL] at this; omega
    have hne_nbL_R : nbL ≠ Rf := fun h => by have := congrArg Fin.val h; dsimp only [nbL] at this; omega
    have hExt_Out1 : ∀ (col : Fin w), (col = L ∨ col = Rf) →
        ((v0 = bS ∧ Ω'.idxOf (D.xs Rf) < Ω'.idxOf bS ∧ Ω'.idxOf bS < Ω'.idxOf (D.ys L)) ∨
         (∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v0 ∧ OutArc1 t)) →
        ∃ v', v' ∈ S.sites ∧ Ω'.idxOf (D.xs Rf) < Ω'.idxOf v' ∧ Ω'.idxOf v' < Ω'.idxOf (D.ys L) ∧
          (v' = v0 ∨ v0 ∉ S.sites) ∧
          ∃ L2 : List ℕ, L2 ≠ [] ∧ L2.head? = some v0 ∧ L2.getLast? = some v' ∧
            (∀ x ∈ L2, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
            (∀ x ∈ L2, x ≠ v0 → x ≠ v' → x ∉ S.sites) ∧
            (∀ i (hi : i + 1 < L2.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
              Joins (S.graph.edge e) (L2[i]'(by omega)) (L2[i + 1]'hi) ∧ S.graph.adj.Adj (L2[i]'(by omega)) (L2[i + 1]'hi)) := by
      intro col hcolLR hO1
      rcases hO1 with ⟨hb_eq, h1, h2⟩ | ⟨t, ht, hgt, hO1t⟩
      · exact ⟨bS, hbS, h1, h2, Or.inl hb_eq.symm, hb_eq.symm ▸ htriv col bS (hS.2.2 _ hbS) (hcolLR.elim (fun h => h ▸ hb_disj.1) (fun h => h ▸ hb_disj.2))⟩
      · have hne : nbR ≠ col := hcolLR.elim (fun h => h ▸ hne_nbR_L) (fun h => h ▸ hne_nbR_R)
        obtain ⟨L2r, h1, h2, h3, h4, h5, h6⟩ := hext_X_from col nbR hne t ht (fun t_nb ht1 ht2 => by
          left
          have hlt1 := D.hc_strict r0 (show qRX < (⟨nbR.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by dsimp only [nbR, qRX]; omega))
          have hlt2 := D.hc_strict r0 (show (⟨nbR.1, by omega⟩ : Fin (2 * w)) < qLY from Fin.mk_lt_mk.mpr (by dsimp only [nbR, qLY]; omega))
          have hbRX := (D.hc_bounds r0 qRX).1
          have hbLY := (D.hc_bounds r0 qLY).1
          rcases hcolLR with rfl | rfl <;> dsimp only [OutArc1, qLX, qRX, qLY, qRY] at hO1t hq_1 hq_2 hq_3 hlt1 hlt2 hbRX hbLY ⊢ <;> omega)
        obtain ⟨L2, g1, g2, g3, g4, g5, g6⟩ := cc_rev_walk hCyl h1 h2 h3 h4 h5 h6
        exact ⟨D.xs nbR, isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X nbR), hnbR_pos.1, hnbR_pos.2,
          Or.inr (hgt ▸ hC0_not_sites _ (hov_mem_C0 t ht)), ⟨L2, g1, hgt ▸ g2, g3, g4, fun x hx h1' h2' => g5 x hx (hgt ▸ h1') h2', g6⟩⟩
    have hExt_Out2 : ∀ (col : Fin w), (col = L ∨ col = Rf) →
        ((v0 = bS ∧ (Ω'.idxOf bS < Ω'.idxOf (D.xs L) ∨ Ω'.idxOf (D.ys Rf) < Ω'.idxOf bS)) ∨
         (∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v0 ∧ OutArc2 t)) →
        ∃ v', v' ∈ S.sites ∧ (Ω'.idxOf v' < Ω'.idxOf (D.xs L) ∨ Ω'.idxOf (D.ys Rf) < Ω'.idxOf v') ∧
          (v' = v0 ∨ v0 ∉ S.sites) ∧
          ∃ L2 : List ℕ, L2 ≠ [] ∧ L2.head? = some v0 ∧ L2.getLast? = some v' ∧
            (∀ x ∈ L2, x < S.graph.n ∧ x ∉ (D.pO col).verts) ∧
            (∀ x ∈ L2, x ≠ v0 → x ≠ v' → x ∉ S.sites) ∧
            (∀ i (hi : i + 1 < L2.length), ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
              Joins (S.graph.edge e) (L2[i]'(by omega)) (L2[i + 1]'hi) ∧ S.graph.adj.Adj (L2[i]'(by omega)) (L2[i + 1]'hi)) := by
      intro col hcolLR hO2
      rcases hO2 with ⟨hb_eq, h1⟩ | ⟨t, ht, hgt, hO2t⟩
      · exact ⟨bS, hbS, h1, Or.inl hb_eq.symm, hb_eq.symm ▸ htriv col bS (hS.2.2 _ hbS) (hcolLR.elim (fun h => h ▸ hb_disj.1) (fun h => h ▸ hb_disj.2))⟩
      · have hne : nbL ≠ col := hcolLR.elim (fun h => h ▸ hne_nbL_L) (fun h => h ▸ hne_nbL_R)
        obtain ⟨L2r, h1, h2, h3, h4, h5, h6⟩ := hext_X_from col nbL hne t ht (fun t_nb ht1 ht2 => by
          right
          have hlt1 := D.hc_strict r0 (show (⟨nbL.1, by omega⟩ : Fin (2 * w)) < qLX from Fin.mk_lt_mk.mpr (by dsimp only [nbL, qLX]; omega))
          have hbLX := (D.hc_bounds r0 qLX).1
          have hbLY := (D.hc_bounds r0 qLY).1
          have hbRY := (D.hc_bounds r0 qRY).1
          rcases hcolLR with rfl | rfl <;> dsimp only [OutArc2, qLX, qRX, qLY, qRY] at hO2t hq_1 hq_2 hq_3 hlt1 hbLX hbLY hbRY ⊢
          · exact ⟨Or.inl (by omega), hO2t.elim Or.inl (fun h => Or.inr (by omega))⟩
          · exact ⟨Or.inl (by omega), hO2t.elim (fun h => Or.inl (by omega)) Or.inr⟩)
        obtain ⟨L2, g1, g2, g3, g4, g5, g6⟩ := cc_rev_walk hCyl h1 h2 h3 h4 h5 h6
        exact ⟨D.xs nbL, isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X nbL), Or.inl hnbL_pos,
          Or.inr (hgt ▸ hC0_not_sites _ (hov_mem_C0 t ht)), ⟨L2, g1, hgt ▸ g2, g3, g4, fun x hx h1' h2' => g5 x hx (hgt ▸ h1') h2', g6⟩⟩
    rcases ha_class with hInX | hInY <;> rcases hb_class with hOut1 | hOut2
    · obtain ⟨v', hv'S, hv'1, hv'2, hb_ok, hL2⟩ := hExt_Out1 Rf (Or.inr rfl) hOut1
      rcases hInX with ⟨ha_eq, h1, h2⟩ | ⟨t, ht, hgt, hInXt⟩
      · exact hfinish Rf (Or.inr rfl) aS v' haS hv'S (ha_eq.symm ▸ htriv Rf aS (hS.2.2 _ haS) ha_disj.2)
          (Or.inl ha_eq.symm) hL2 hb_ok (Or.inr ⟨hv'1, by omega, Or.inl h2⟩)
      · obtain ⟨L1, g1, g2, g3, g4, g5, g6⟩ := hext_X_from Rf L hne_LR t ht (fun t_nb ht1 ht2 => by
          right; dsimp only [InArcX, qLX, qRX, qLY, qRY] at hInXt hq_1 ⊢; exact ⟨Or.inl (by omega), Or.inl hInXt.2⟩)
        exact hfinish Rf (Or.inr rfl) (D.xs L) v' hxL_S hv'S
          ⟨L1, g1, g2, hgt ▸ g3, g4, fun x hx h1 h2 => g5 x hx h1 (hgt ▸ h2), g6⟩
          (Or.inr (hgt ▸ hC0_not_sites _ (hov_mem_C0 t ht))) hL2 hb_ok (Or.inr ⟨hv'1, by omega, Or.inl hlt_xLxR⟩)
    · obtain ⟨v', hv'S, hv'out, hb_ok, hL2⟩ := hExt_Out2 L (Or.inl rfl) hOut2
      rcases hInX with ⟨ha_eq, h1, h2⟩ | ⟨t, ht, hgt, hInXt⟩
      · exact hfinish L (Or.inl rfl) aS v' haS hv'S (ha_eq.symm ▸ htriv L aS (hS.2.2 _ haS) ha_disj.1)
          (Or.inl ha_eq.symm) hL2 hb_ok (Or.inl ⟨h1, by omega, hv'out.elim Or.inl (fun h => Or.inr (by omega))⟩)
      · obtain ⟨L1, g1, g2, g3, g4, g5, g6⟩ := hext_X_from L Rf hne_LR.symm t ht (fun t_nb ht1 ht2 => by
          left; dsimp only [InArcX, qLX, qRX, qLY, qRY] at hInXt hq_1 hq_2 ⊢; omega)
        exact hfinish L (Or.inl rfl) (D.xs Rf) v' hxR_S hv'S
          ⟨L1, g1, g2, hgt ▸ g3, g4, fun x hx h1 h2 => g5 x hx h1 (hgt ▸ h2), g6⟩
          (Or.inr (hgt ▸ hC0_not_sites _ (hov_mem_C0 t ht))) hL2 hb_ok
          (Or.inl ⟨hlt_xLxR, hlt_xRyL, hv'out.elim Or.inl (fun h => Or.inr (by omega))⟩)
    · obtain ⟨v', hv'S, hv'1, hv'2, hb_ok, hL2⟩ := hExt_Out1 L (Or.inl rfl) hOut1
      rcases hInY with ⟨ha_eq, h1, h2⟩ | ⟨t, ht, hgt, hInYt⟩
      · exact hfinish L (Or.inl rfl) aS v' haS hv'S (ha_eq.symm ▸ htriv L aS (hS.2.2 _ haS) ha_disj.1)
          (Or.inl ha_eq.symm) hL2 hb_ok (Or.inr ⟨by omega, hv'2, Or.inr h1⟩)
      · obtain ⟨L1, g1, g2, g3, g4, g5, g6⟩ := hext_Y_from L Rf hne_LR.symm t ht (fun t_nb ht1 ht2 => by
          right; dsimp only [InArcY, qLX, qRX, qLY, qRY] at hInYt hq_3 ⊢; exact ⟨Or.inr (by omega), Or.inr hInYt.1⟩)
        exact hfinish L (Or.inl rfl) (D.ys Rf) v' hyR_S hv'S
          ⟨L1, g1, g2, hgt ▸ g3, g4, fun x hx h1 h2 => g5 x hx h1 (hgt ▸ h2), g6⟩
          (Or.inr (hgt ▸ hC0_not_sites _ (hov_mem_C0 t ht))) hL2 hb_ok (Or.inr ⟨by omega, hv'2, Or.inr hlt_yLyR⟩)
    · obtain ⟨v', hv'S, hv'out, hb_ok, hL2⟩ := hExt_Out2 Rf (Or.inr rfl) hOut2
      rcases hInY with ⟨ha_eq, h1, h2⟩ | ⟨t, ht, hgt, hInYt⟩
      · exact hfinish Rf (Or.inr rfl) aS v' haS hv'S (ha_eq.symm ▸ htriv Rf aS (hS.2.2 _ haS) ha_disj.2)
          (Or.inl ha_eq.symm) hL2 hb_ok (Or.inl ⟨by omega, h2, hv'out.elim (fun h => Or.inl (by omega)) Or.inr⟩)
      · obtain ⟨L1, g1, g2, g3, g4, g5, g6⟩ := hext_Y_from Rf L hne_LR t ht (fun t_nb ht1 ht2 => by
          left; dsimp only [InArcY, qLX, qRX, qLY, qRY] at hInYt hq_2 hq_3 ⊢; omega)
        exact hfinish Rf (Or.inr rfl) (D.ys L) v' hyL_S hv'S
          ⟨L1, g1, g2, hgt ▸ g3, g4, fun x hx h1 h2 => g5 x hx h1 (hgt ▸ h2), g6⟩
          (Or.inr (hgt ▸ hC0_not_sites _ (hov_mem_C0 t ht))) hL2 hb_ok
          (Or.inl ⟨hlt_xRyL, hlt_yLyR, hv'out.elim (fun h => Or.inl (by omega)) Or.inr⟩)
  rcases hP.2.2.2.2.2.1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact hcore S.sites (Or.inl rfl) r hr
  · exact hcore S.sites.reverse (Or.inr rfl) r hr

/-! ## Classifying `C 0 \ (pO L ∪ pO Rf)` into `InnerSideCC` and `OuterSideCC` -/

private lemma cc_ring0_arc_classify {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {L Rf : Fin w} (hLR : L.1 < Rf.1) :
    let r0 : Fin s := ⟨0, hs⟩
    let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
    let qLX : Fin (2 * w) := ⟨L.1, by omega⟩
    let qRX : Fin (2 * w) := ⟨Rf.1, by omega⟩
    let qLY : Fin (2 * w) := ⟨w + L.1, by omega⟩
    let qRY : Fin (2 * w) := ⟨w + Rf.1, by omega⟩
    (∀ t (ht : t < ov.length),
      ((D.cHi r0 qLX < t ∧ t < D.cLo r0 qRX) ∨ (D.cHi r0 qLY < t ∧ t < D.cLo r0 qRY)) →
      InnerSideCC D L Rf (ov[t]'ht)) ∧
    (∀ t (ht : t < ov.length),
      ((D.cHi r0 qRX < t ∧ t < D.cLo r0 qLY) ∨ (t < D.cLo r0 qLX ∨ D.cHi r0 qRY < t)) →
      OuterSideCC D L Rf (ov[t]'ht)) := by
  intro r0 ov qLX qRX qLY qRY
  have hov_nd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  have hov_mem_C0 : ∀ t (ht : t < ov.length), ov[t]'ht ∈ (C r0).verts := fun t ht =>
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have hq_1 := D.hc_strict r0 (show qLX < qRX from Fin.mk_lt_mk.mpr (by omega))
  have hq_2 := D.hc_strict r0 (show qRX < qLY from Fin.mk_lt_mk.mpr (by omega))
  have hq_3 := D.hc_strict r0 (show qLY < qRY from Fin.mk_lt_mk.mpr (by omega))
  have hb_LX := D.hc_bounds r0 qLX; have hb_RX := D.hc_bounds r0 qRX
  have hb_LY := D.hc_bounds r0 qLY; have hb_RY := D.hc_bounds r0 qRY
  have hov_not_pO : ∀ (c : Fin w) (t : ℕ) (ht : t < ov.length),
      ¬ (D.cLo r0 ⟨c.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨c.1, by omega⟩) →
      ¬ (D.cLo r0 ⟨w + c.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨w + c.1, by omega⟩) →
      ov[t]'ht ∉ (D.pO c).verts := by
    intro c t ht hnotX hnotY hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
    rcases (D.hxy_mem_C c r0 k hk).mp (hgk ▸ hov_mem_C0 t ht) with hX | hY
    · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_X r0 c _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq; exact hnotX ⟨by omega, by omega⟩
    · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_Y r0 c _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq; exact hnotY ⟨by omega, by omega⟩
  have harc_bounds : ∀ (t : ℕ) (ht : t < ov.length) (q : Fin (2 * w)),
      ov[t]'ht ∈ D.ring0Arc q → D.cLo r0 q ≤ t ∧ (∀ q' : Fin (2 * w), q < q' → t < D.cLo r0 q') := by
    intro t ht q hq
    unfold CrosscapOrthTransData.ring0Arc at hq; simp only [List.mem_ofFn] at hq
    rcases hq with ⟨⟨d, hd⟩, hgd⟩; have hteq := (hov_nd.getElem_inj_iff).mp hgd
    dsimp only [r0] at hteq hd ⊢
    refine ⟨by omega, fun q' hlt' => ?_⟩
    have hq1 : q.1 + 1 < 2 * w := by have := q'.2; omega
    rw [dite_eq_left hq1] at hd
    have hle : D.cLo ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩ ≤ D.cLo ⟨0, hs⟩ q' := by
      by_cases h : q.1 + 1 = q'.1
      · have : (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) = q' := Fin.ext h; rw [this]
      · have := D.hc_strict ⟨0, hs⟩ (show (⟨q.1 + 1, hq1⟩ : Fin (2 * w)) < q' from Fin.mk_lt_mk.mpr (by omega))
        have := (D.hc_bounds ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩).1; omega
    have hpos : D.cLo ⟨0, hs⟩ q < D.cLo ⟨0, hs⟩ ⟨q.1 + 1, hq1⟩ := by
      have := D.hc_strict ⟨0, hs⟩ (show q < ⟨q.1 + 1, hq1⟩ from Fin.mk_lt_mk.mpr (by omega))
      have := (D.hc_bounds ⟨0, hs⟩ q).1; omega
    omega
  have hPin_bounds : ∀ (t : ℕ) (ht : t < ov.length) (j : Fin w),
      ov[t]'ht ∈ (pathSlice (D.pO j) (D.xLo j r0) (D.yHi j r0)
        (by have := D.hxy_ord j r0; omega) (D.hxy_ord j r0).2.2.2.2).verts →
      (D.cLo r0 ⟨j.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨j.1, by omega⟩) ∨
      (D.cLo r0 ⟨w + j.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨w + j.1, by omega⟩) := by
    intro t ht j hPin
    rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩
    rcases (D.hxy_mem_C j r0 k hk).mp (hgk ▸ hov_mem_C0 t ht) with hX | hY
    · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_X r0 j _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq; exact Or.inl ⟨by omega, by omega⟩
    · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_Y r0 j _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq; exact Or.inr ⟨by omega, by omega⟩
  constructor
  · intro t ht hIn
    have hvNotL := hov_not_pO L t ht (by dsimp only [qLX, qRX, qLY, qRY] at *; omega) (by dsimp only [qLX, qRX, qLY, qRY] at *; omega)
    have hvNotR := hov_not_pO Rf t ht (by dsimp only [qLX, qRX, qLY, qRY] at *; omega) (by dsimp only [qLX, qRX, qLY, qRY] at *; omega)
    obtain ⟨j, hj⟩ := D.ring0_subset_innerHVerts (hov_mem_C0 t ht)
    by_cases hmid : L.1 < j.1 ∧ j.1 < Rf.1
    · exact Or.inl ⟨j, hmid.1, hmid.2, hj⟩
    · by_cases hjL : j.1 = L.1
      · have : j = L := Fin.ext hjL; subst j
        rcases hj with hPin | hX | hY
        · rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩; exact (hvNotL (hgk ▸ List.getElem_mem hk)).elim
        · exact Or.inr (Or.inl ⟨hX, hvNotL⟩)
        · exact Or.inr (Or.inr ⟨hY, hvNotL⟩)
      · exfalso; have hjb : j.1 < L.1 ∨ Rf.1 ≤ j.1 := by omega
        rcases hjb with hjlt | hjge
        · rcases hj with hPin | hX | hY
          · rcases hPin_bounds t ht j hPin with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have := D.hc_strict r0 (show (⟨j.1, by omega⟩ : Fin (2 * w)) < qLX from Fin.mk_lt_mk.mpr hjlt); omega
            · have h1' := D.hc_strict r0 (show qRX < (⟨w + j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega))
              have h2' := D.hc_strict r0 (show (⟨w + j.1, by omega⟩ : Fin (2 * w)) < qLY from Fin.mk_lt_mk.mpr (by omega)); omega
          · have := (harc_bounds t ht _ hX).2 qLX (Fin.mk_lt_mk.mpr hjlt); omega
          · have h1 := (harc_bounds t ht _ hY).1
            have h2 := (harc_bounds t ht _ hY).2 qLY (Fin.mk_lt_mk.mpr (by omega))
            have h3 := D.hc_strict r0 (show qRX < (⟨w + j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega)); omega
        · rcases hj with hPin | hX | hY
          · rcases hPin_bounds t ht j hPin with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' : D.cLo r0 qRX ≤ D.cLo r0 ⟨j.1, by omega⟩ := by
                by_cases h : Rf.1 = j.1
                · have : qRX = ⟨j.1, by omega⟩ := Fin.ext h; rw [this]
                · have := D.hc_strict r0 (show qRX < (⟨j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega)); omega
              have h2' := D.hc_strict r0 (show (⟨j.1, by omega⟩ : Fin (2 * w)) < qLY from Fin.mk_lt_mk.mpr (by have := j.2; omega)); omega
            · have h1' : D.cLo r0 qRY ≤ D.cLo r0 ⟨w + j.1, by omega⟩ := by
                by_cases h : Rf.1 = j.1
                · have : qRY = ⟨w + j.1, by omega⟩ := Fin.ext (by dsimp only [qRY]; omega); rw [this]
                · have := D.hc_strict r0 (show qRY < (⟨w + j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega)); omega
              omega
          · have h1 := (harc_bounds t ht _ hX).1
            have h2 := (harc_bounds t ht _ hX).2 qLY (Fin.mk_lt_mk.mpr (by have := j.2; omega))
            have h3 : D.cLo r0 qRX ≤ D.cLo r0 ⟨j.1, by omega⟩ := by
              by_cases h : Rf.1 = j.1
              · have : qRX = ⟨j.1, by omega⟩ := Fin.ext h; rw [this]
              · have := D.hc_strict r0 (show qRX < (⟨j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega)); omega
            omega
          · have h1 := (harc_bounds t ht _ hY).1
            have h3 : D.cLo r0 qRY ≤ D.cLo r0 ⟨w + j.1, by omega⟩ := by
              by_cases h : Rf.1 = j.1
              · have : qRY = ⟨w + j.1, by omega⟩ := Fin.ext (by dsimp only [qRY]; omega); rw [this]
              · have := D.hc_strict r0 (show qRY < (⟨w + j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega)); omega
            omega
  · intro t ht hOut
    have hvNotL := hov_not_pO L t ht (by dsimp only [qLX, qRX, qLY, qRY] at *; omega) (by dsimp only [qLX, qRX, qLY, qRY] at *; omega)
    have hvNotR := hov_not_pO Rf t ht (by dsimp only [qLX, qRX, qLY, qRY] at *; omega) (by dsimp only [qLX, qRX, qLY, qRY] at *; omega)
    obtain ⟨j, hj⟩ := D.ring0_subset_innerHVerts (hov_mem_C0 t ht)
    by_cases hjb : j.1 < L.1 ∨ Rf.1 < j.1
    · exact Or.inl ⟨j, hjb, hj⟩
    · by_cases hjR : j.1 = Rf.1
      · have : j = Rf := Fin.ext hjR; subst j
        rcases hj with hPin | hX | hY
        · rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩; exact (hvNotR (hgk ▸ List.getElem_mem hk)).elim
        · exact Or.inr (Or.inl ⟨hX, hvNotR⟩)
        · exact Or.inr (Or.inr ⟨hY, hvNotR⟩)
      · exfalso; have hmid : L.1 ≤ j.1 ∧ j.1 < Rf.1 := by omega
        rcases hj with hPin | hX | hY
        · rcases hPin_bounds t ht j hPin with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hlo : D.cLo r0 qLX ≤ D.cLo r0 ⟨j.1, by omega⟩ := by
              by_cases h : L.1 = j.1
              · have : qLX = ⟨j.1, by omega⟩ := Fin.ext h; rw [this]
              · have := D.hc_strict r0 (show qLX < (⟨j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega)); omega
            have hhi := D.hc_strict r0 (show (⟨j.1, by omega⟩ : Fin (2 * w)) < qRX from Fin.mk_lt_mk.mpr hmid.2); omega
          · have hlo : D.cLo r0 qLY ≤ D.cLo r0 ⟨w + j.1, by omega⟩ := by
              by_cases h : L.1 = j.1
              · have : qLY = ⟨w + j.1, by omega⟩ := Fin.ext (by dsimp only [qLY]; omega); rw [this]
              · have := D.hc_strict r0 (show qLY < (⟨w + j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega)); omega
            have hhi := D.hc_strict r0 (show (⟨w + j.1, by omega⟩ : Fin (2 * w)) < qRY from Fin.mk_lt_mk.mpr (by omega)); omega
        · have h1 := (harc_bounds t ht _ hX).1
          have h2 := (harc_bounds t ht _ hX).2 qRX (Fin.mk_lt_mk.mpr hmid.2)
          have hlo : D.cLo r0 qLX ≤ D.cLo r0 ⟨j.1, by omega⟩ := by
            by_cases h : L.1 = j.1
            · have : qLX = ⟨j.1, by omega⟩ := Fin.ext h; rw [this]
            · have := D.hc_strict r0 (show qLX < (⟨j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega)); omega
          omega
        · have h1 := (harc_bounds t ht _ hY).1
          have h2 := (harc_bounds t ht _ hY).2 qRY (Fin.mk_lt_mk.mpr (by omega))
          have hlo : D.cLo r0 qLY ≤ D.cLo r0 ⟨w + j.1, by omega⟩ := by
            by_cases h : L.1 = j.1
            · have : qLY = ⟨w + j.1, by omega⟩ := Fin.ext (by dsimp only [qLY]; omega); rw [this]
            · have := D.hc_strict r0 (show qLY < (⟨w + j.1, by omega⟩ : Fin (2 * w)) from Fin.mk_lt_mk.mpr (by omega)); omega
          omega

/-! ## Extracting the `CI_0`-jump from an escape path -/

/-- Any `Z`-avoiding proper `S`-path `W` from `a ∈ (subBankX L Rf ∪ subBankY L Rf) \ {xs L, xs Rf, ys L, ys Rf}`
to `v ∈ S.sites \ (subBankX L Rf ∪ subBankY L Rf)` disjoint from `pO L ∪ pO Rf` contains a
`Z`-avoiding simple `CI_0`-jump `J` (`length ≥ 2`) avoiding `pO L ∪ pO Rf`, internally avoiding
all `D.innerHVerts j`, and linking `InnerSideCC D L Rf` to `OuterSideCC D L Rf`. -/
public lemma escape_has_strip_jump_cc {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs2 : 2 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
    {Z : Finset ℕ} {L Rf : Fin w} (hLpos : 0 < L.1) (hLR : L.1 < Rf.1) (hRlt : Rf.1 + 1 < w)
    {W : Path}
    (hWp : W.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧ ∀ v ∈ W.inner, v ∉ S.sites)
    (hW_noZ : ∀ v ∈ W.verts, v ∉ Z)
    (hW_disj : ∀ v ∈ W.verts, v ∉ (D.pO L).verts ∧ v ∉ (D.pO Rf).verts)
    (haXY : W.first ∈ D.subBankX L Rf ∨ W.first ∈ D.subBankY L Rf)
    (ha_not : W.first ≠ D.xs L ∧ W.first ≠ D.xs Rf ∧ W.first ≠ D.ys L ∧ W.first ≠ D.ys Rf)
    (hvS : W.last ∈ S.sites) (hv_not : W.last ∉ D.subBankX L Rf ∧ W.last ∉ D.subBankY L Rf) :
    let r0 : Fin s := ⟨0, hs⟩
    let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
    ∃ J : List ℕ,
      IsSimplePath S.graph.adj J ∧ 2 ≤ J.length ∧
      (∀ v ∈ J, v ∈ CI0.verts ∧ v ∉ Z ∧ v ∉ (D.pO L).verts ∧ v ∉ (D.pO Rf).verts) ∧
      (∀ v ∈ pathInner J, ∀ j : Fin w, v ∉ D.innerHVerts j) ∧
      (∃ u, InnerSideCC D L Rf u ∧ J.head? = some u) ∧
      (∃ v, OuterSideCC D L Rf v ∧ J.getLast? = some v) := by
  classical
  intro r0 CI0
  by_contra hnoJ
  have hndS := hS.2.1
  have hLR_lt : L < Rf := Fin.mk_lt_mk.mpr hLR
  let r1 : Fin s := ⟨1, by omega⟩
  let Γ0 := T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)
  let I0 := T.innerSubgraph arcChoice Γ0
  let O0 := T.outerSubgraph arcChoice Γ0
  have hpart0 := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)
  have hpart1 := T.inner_outer_partition hR hCyl arcChoice
    (T.fullTrace_isCycle hR (hN.grounded r1) (hN.avoids_center r1)) (hN.separates r1)
  have hdisj01 := (T.lemma_10_3_part1 hR hCyl arcChoice hN
    (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))).1
  have hsites_not_CI0 : ∀ v ∈ S.sites, v ∉ CI0.verts := fun v hv hvCI =>
    Set.disjoint_left.mp hdisj01 hvCI (Or.inl (hpart1.2.2.2.2.2.2.1 v hv))
  have hC0_not_sites : ∀ v ∈ (C r0).verts, v ∉ S.sites := fun v hvC hvS' =>
    hsites_not_CI0 v hvS' (Or.inr hvC)
  have haS : W.first ∈ S.sites := by
    rcases haXY with h | h
    · exact isSegmentList_subset hP.2.2.1 _ ((subSlice_sublist X _ _).subset h)
    · exact isSegmentList_subset hP.2.2.2.1 _ ((subSlice_sublist Y _ _).subset h)
  have hW_ne : W.first ≠ W.last := fun h => by
    rw [h] at haXY; exact haXY.elim hv_not.1 hv_not.2
  have hW_len2 : 2 ≤ W.verts.length := by
    have hpos := List.length_pos_of_ne_nil hWp.1.1
    by_contra hlt; have hl1 : W.verts.length = 1 := by omega
    apply hW_ne; rw [← path_verts_zero_ni hWp.1.1, ← path_verts_last_ni hWp.1.1]; congr 1; omega
  let ov := (D.ringCyc r0).verts.rotate (D.rot r0)
  have hov_len : ov.length = (D.ringCyc r0).verts.length := by simp [ov]
  have hov_nd : ov.Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r0).2.2.1
  let qLX : Fin (2 * w) := ⟨L.1, by omega⟩
  let qRX : Fin (2 * w) := ⟨Rf.1, by omega⟩
  let qLY : Fin (2 * w) := ⟨w + L.1, by omega⟩
  let qRY : Fin (2 * w) := ⟨w + Rf.1, by omega⟩
  have hq_1 := D.hc_strict r0 (show qLX < qRX from Fin.mk_lt_mk.mpr (by omega))
  have hq_2 := D.hc_strict r0 (show qRX < qLY from Fin.mk_lt_mk.mpr (by omega))
  have hq_3 := D.hc_strict r0 (show qLY < qRY from Fin.mk_lt_mk.mpr (by omega))
  have hb_LX := D.hc_bounds r0 qLX; have hb_RX := D.hc_bounds r0 qRX
  have hb_LY := D.hc_bounds r0 qLY; have hb_RY := D.hc_bounds r0 qRY
  have hov_mem_C0 : ∀ t (ht : t < ov.length), ov[t]'ht ∈ (C r0).verts := fun t ht =>
    (D.hringCyc_verts r0 _).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have hov_not_pO : ∀ (c : Fin w) (t : ℕ) (ht : t < ov.length),
      ¬ (D.cLo r0 ⟨c.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨c.1, by omega⟩) →
      ¬ (D.cLo r0 ⟨w + c.1, by omega⟩ ≤ t ∧ t ≤ D.cHi r0 ⟨w + c.1, by omega⟩) →
      ov[t]'ht ∉ (D.pO c).verts := by
    intro c t ht hnotX hnotY hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
    rcases (D.hxy_mem_C c r0 k hk).mp (hgk ▸ hov_mem_C0 t ht) with hX | hY
    · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_X r0 c _).mp ⟨k, hX.1, hX.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq; exact hnotX ⟨by omega, by omega⟩
    · obtain ⟨t', ht1, ht2, _, heq⟩ := (D.hc_mem_Y r0 c _).mp ⟨k, hY.1, hY.2, hk, hgk⟩
      have := (hov_nd.getElem_inj_iff).mp heq; exact hnotY ⟨by omega, by omega⟩
  -- Four arcs of `C 0 \ (pO L ∪ pO Rf)`:
  let InArcX (t : ℕ) : Prop := D.cHi r0 qLX < t ∧ t < D.cLo r0 qRX
  let InArcY (t : ℕ) : Prop := D.cHi r0 qLY < t ∧ t < D.cLo r0 qRY
  let OutArc1 (t : ℕ) : Prop := D.cHi r0 qRX < t ∧ t < D.cLo r0 qLY
  let OutArc2 (t : ℕ) : Prop := t < D.cLo r0 qLX ∨ D.cHi r0 qRY < t
  have hC0_part : ∀ v ∈ (C r0).verts, v ∉ (D.pO L).verts → v ∉ (D.pO Rf).verts →
      ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧ (InArcX t ∨ InArcY t ∨ OutArc1 t ∨ OutArc2 t) := by
    intro v hvC hvL hvR
    have hv_ov : v ∈ ov := List.mem_rotate.mpr ((D.hringCyc_verts r0 v).mpr hvC)
    rcases List.mem_iff_getElem.mp hv_ov with ⟨t, ht, rfl⟩
    refine ⟨t, ht, rfl, ?_⟩
    by_contra hbad; dsimp only [InArcX, InArcY, OutArc1, OutArc2] at hbad; push Not at hbad
    have h4 : (D.cLo r0 qLX ≤ t ∧ t ≤ D.cHi r0 qLX) ∨ (D.cLo r0 qRX ≤ t ∧ t ≤ D.cHi r0 qRX) ∨
        (D.cLo r0 qLY ≤ t ∧ t ≤ D.cHi r0 qLY) ∨ (D.cLo r0 qRY ≤ t ∧ t ≤ D.cHi r0 qRY) := by omega
    rcases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨k, _, _, hk, hgk⟩ := (D.hc_mem_X r0 L _).mpr ⟨t, h1, h2, ht, rfl⟩; exact hvL (hgk ▸ List.getElem_mem hk)
    · obtain ⟨k, _, _, hk, hgk⟩ := (D.hc_mem_X r0 Rf _).mpr ⟨t, h1, h2, ht, rfl⟩; exact hvR (hgk ▸ List.getElem_mem hk)
    · obtain ⟨k, _, _, hk, hgk⟩ := (D.hc_mem_Y r0 L _).mpr ⟨t, h1, h2, ht, rfl⟩; exact hvL (hgk ▸ List.getElem_mem hk)
    · obtain ⟨k, _, _, hk, hgk⟩ := (D.hc_mem_Y r0 Rf _).mpr ⟨t, h1, h2, ht, rfl⟩; exact hvR (hgk ▸ List.getElem_mem hk)
  -- `InArcX ∪ InArcY ⊆ InnerSideCC` and `OutArc1 ∪ OutArc2 ⊆ OuterSideCC`!
  obtain ⟨hInArc_inner, hOutArc_outer⟩ := cc_ring0_arc_classify D hLR
  -- Helper: any `CI0`-subpath `W[a..b]` linking `InnerSideCC` to `OuterSideCC` contradicts `hnoJ`!
  have hno_cross_sub : ∀ (a b : ℕ) (ha : a < W.verts.length) (hb : b < W.verts.length), a < b →
      (∀ k (hk : k < W.verts.length), a ≤ k → k ≤ b → W.verts[k]'hk ∈ CI0.verts) →
      ¬ ((InnerSideCC D L Rf (W.verts[a]'ha) ∧ OuterSideCC D L Rf (W.verts[b]'hb)) ∨
         (OuterSideCC D L Rf (W.verts[a]'ha) ∧ InnerSideCC D L Rf (W.verts[b]'hb))) := by
    intro a b ha hb hab hCI hio
    have hmemH_side : ∀ x, x ∉ (D.pO L).verts → x ∉ (D.pO Rf).verts →
        (∃ j : Fin w, x ∈ D.innerHVerts j) → InnerSideCC D L Rf x ∨ OuterSideCC D L Rf x := by
      intro x hxL hxR ⟨j, hj⟩
      by_cases hmid : L.1 < j.1 ∧ j.1 < Rf.1
      · exact Or.inl (Or.inl ⟨j, hmid.1, hmid.2, hj⟩)
      · by_cases hjL : j.1 = L.1
        · have : j = L := Fin.ext hjL; subst this
          rcases hj with hPin | hX | hY
          · rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩; exact (hxL (hgk ▸ List.getElem_mem hk)).elim
          · exact Or.inl (Or.inr (Or.inl ⟨hX, hxL⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨hY, hxL⟩))
        · by_cases hjR : j.1 = Rf.1
          · have : j = Rf := Fin.ext hjR; subst this
            rcases hj with hPin | hX | hY
            · rcases (pathSlice_verts_mem _ _ _).mp hPin with ⟨k, _, _, hk, hgk⟩; exact (hxR (hgk ▸ List.getElem_mem hk)).elim
            · exact Or.inr (Or.inr (Or.inl ⟨hX, hxR⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hY, hxR⟩))
          · exact Or.inr (Or.inl ⟨j, by omega, hj⟩)
    have hex_pair : ∃ (p q : ℕ) (hp : p < W.verts.length) (hq : q < W.verts.length),
        a ≤ p ∧ p < q ∧ q ≤ b ∧
        (∀ m (hm : m < W.verts.length), p < m → m < q → ∀ j : Fin w, W.verts[m]'hm ∉ D.innerHVerts j) ∧
        ((InnerSideCC D L Rf (W.verts[p]'hp) ∧ OuterSideCC D L Rf (W.verts[q]'hq)) ∨
         (OuterSideCC D L Rf (W.verts[p]'hp) ∧ InnerSideCC D L Rf (W.verts[q]'hq))) := by
      have hind : ∀ d (a b : ℕ) (ha : a < W.verts.length) (hb : b < W.verts.length),
          b - a = d → a < b →
          ((InnerSideCC D L Rf (W.verts[a]'ha) ∧ OuterSideCC D L Rf (W.verts[b]'hb)) ∨
           (OuterSideCC D L Rf (W.verts[a]'ha) ∧ InnerSideCC D L Rf (W.verts[b]'hb))) →
          ∃ (p q : ℕ) (hp : p < W.verts.length) (hq : q < W.verts.length),
            a ≤ p ∧ p < q ∧ q ≤ b ∧
            (∀ m (hm : m < W.verts.length), p < m → m < q → ∀ j : Fin w, W.verts[m]'hm ∉ D.innerHVerts j) ∧
            ((InnerSideCC D L Rf (W.verts[p]'hp) ∧ OuterSideCC D L Rf (W.verts[q]'hq)) ∨
             (OuterSideCC D L Rf (W.verts[p]'hp) ∧ InnerSideCC D L Rf (W.verts[q]'hq))) := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro a b ha hb hd hab hio'
          by_cases hmid : ∃ (m : ℕ) (hm : m < W.verts.length), a < m ∧ m < b ∧ ∃ j : Fin w, W.verts[m]'hm ∈ D.innerHVerts j
          · rcases hmid with ⟨m, hm, ham, hmb, hjm⟩
            rcases hmemH_side (W.verts[m]'hm) (hW_disj _ (List.getElem_mem hm)).1 (hW_disj _ (List.getElem_mem hm)).2 hjm with hIm | hOm
            · rcases hio' with ⟨_, hOb⟩ | ⟨hOa, _⟩
              · obtain ⟨p, q, hp, hq, hp1, hpq, hq2, hfree, hpair⟩ := ih (b - m) (by omega) m b hm hb rfl hmb (Or.inl ⟨hIm, hOb⟩)
                exact ⟨p, q, hp, hq, by omega, hpq, hq2, hfree, hpair⟩
              · obtain ⟨p, q, hp, hq, hp1, hpq, hq2, hfree, hpair⟩ := ih (m - a) (by omega) a m ha hm rfl ham (Or.inr ⟨hOa, hIm⟩)
                exact ⟨p, q, hp, hq, hp1, hpq, by omega, hfree, hpair⟩
            · rcases hio' with ⟨hIa, _⟩ | ⟨_, hIb⟩
              · obtain ⟨p, q, hp, hq, hp1, hpq, hq2, hfree, hpair⟩ := ih (m - a) (by omega) a m ha hm rfl ham (Or.inl ⟨hIa, hOm⟩)
                exact ⟨p, q, hp, hq, hp1, hpq, by omega, hfree, hpair⟩
              · obtain ⟨p, q, hp, hq, hp1, hpq, hq2, hfree, hpair⟩ := ih (b - m) (by omega) m b hm hb rfl hmb (Or.inr ⟨hOm, hIb⟩)
                exact ⟨p, q, hp, hq, by omega, hpq, hq2, hfree, hpair⟩
          · push Not at hmid
            exact ⟨a, b, ha, hb, le_rfl, hab, le_rfl, fun m hm h1 h2 => hmid m hm h1 h2, hio'⟩
      exact hind (b - a) a b ha hb rfl hab hio
    rcases hex_pair with ⟨p, q, hp, hq, hap, hpq, hqb, hfree, hpair⟩
    let J0 : List ℕ := List.ofFn fun d : Fin (q - p + 1) => W.verts[p + d.1]'(by omega)
    have hJ0_p : IsSimplePath S.graph.adj J0 := by
      refine ⟨List.ne_nil_of_length_pos (by simp [J0]), ?_, ?_⟩
      · unfold J0; rw [List.nodup_ofFn]; intro x y hxy
        have := (hWp.1.2.1.getElem_inj_iff).mp hxy; exact Fin.ext (by omega)
      · intro k hk; simp only [J0, List.length_ofFn] at hk; simp only [J0, List.getElem_ofFn]
        have h1 : p + (k + 1) = p + k + 1 := by omega
        simpa only [h1] using path_adj_step_ni hWp.1 (p + k) (by omega)
    have hJ0_hd : J0.head? = some (W.verts[p]'(by omega)) := by
      rw [List.head?_eq_some_head hJ0_p.1, List.head_eq_getElem_zero]; simp [J0]
    have hJ0_tl : J0.getLast? = some (W.verts[q]'(by omega)) := by
      rw [List.getLast?_eq_getLast_of_ne_nil hJ0_p.1, List.getLast_eq_getElem]
      simp only [J0, List.length_ofFn, List.getElem_ofFn]; congr 2; omega
    have hJ0_CI : ∀ v ∈ J0, v ∈ CI0.verts ∧ v ∉ Z ∧ v ∉ (D.pO L).verts ∧ v ∉ (D.pO Rf).verts := by
      intro v hv; simp only [J0, List.mem_ofFn] at hv; rcases hv with ⟨d, rfl⟩
      exact ⟨hCI (p + d.1) (by omega) (by omega) (by omega),
             hW_noZ _ (List.getElem_mem _), (hW_disj _ (List.getElem_mem _)).1, (hW_disj _ (List.getElem_mem _)).2⟩
    have hJ0_in : ∀ v ∈ pathInner J0, ∀ j : Fin w, v ∉ D.innerHVerts j := by
      intro v hv j
      obtain ⟨hvJ, hvp, hvq⟩ := (mem_pathInner_iff_ni hJ0_p.2.1 hJ0_hd hJ0_tl v).mp hv
      simp only [J0, List.mem_ofFn] at hvJ; rcases hvJ with ⟨d, rfl⟩
      have hd0 : 0 < d.1 := Nat.pos_of_ne_zero fun h => hvp (by simp [h])
      have hdl : p + d.1 < q := lt_of_le_of_ne (by omega) fun h => hvq (by congr 1)
      exact hfree (p + d.1) (by omega) (by omega) hdl j
    rcases hpair with ⟨hIp, hOq⟩ | ⟨hOp, hIq⟩
    · exact hnoJ ⟨J0, hJ0_p, by simp [J0]; omega, hJ0_CI, hJ0_in, ⟨_, hIp, hJ0_hd⟩, ⟨_, hOq, hJ0_tl⟩⟩
    · have hJr_p := isSimplePath_reverse_ni hJ0_p
      have hJr_hd : J0.reverse.head? = some (W.verts[q]'(by omega)) := by rw [List.head?_reverse, hJ0_tl]
      have hJr_tl : J0.reverse.getLast? = some (W.verts[p]'(by omega)) := by rw [List.getLast?_reverse, hJ0_hd]
      refine hnoJ ⟨J0.reverse, hJr_p, by simp [J0]; omega,
        fun v hv => hJ0_CI v (List.mem_reverse.mp hv),
        fun v hv j => ?_, ⟨_, hIq, hJr_hd⟩, ⟨_, hOp, hJr_tl⟩⟩
      obtain ⟨hvR, hvq, hvp⟩ := (mem_pathInner_iff_ni hJr_p.2.1 hJr_hd hJr_tl v).mp hv
      exact hJ0_in v ((mem_pathInner_iff_ni hJ0_p.2.1 hJ0_hd hJ0_tl v).mpr ⟨List.mem_reverse.mp hvR, hvp, hvq⟩) j
  -- Locate consecutive boundary visits `a < b` on `W` crossing from `IsIn` to `IsOut`!
  let Bdry (v : ℕ) : Prop := v ∈ S.sites ∨ v ∈ (C r0).verts
  let IsIn (v : ℕ) : Prop :=
    v = W.first ∨ ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧ (InArcX t ∨ InArcY t)
  let IsOut (v : ℕ) : Prop :=
    v = W.last ∨ ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧ (OutArc1 t ∨ OutArc2 t)
  have hBdry_part : ∀ (k : ℕ) (hk : k < W.verts.length), Bdry (W.verts[k]'hk) →
      IsIn (W.verts[k]'hk) ∨ IsOut (W.verts[k]'hk) := by
    intro k hk hB
    rcases hB with hS' | hC'
    · by_cases hk0 : k = 0
      · left; left; subst hk0; exact path_verts_zero_ni hWp.1.1
      · by_cases hkl : k = W.verts.length - 1
        · right; left; subst hkl; exact path_verts_last_ni hWp.1.1
        · exfalso
          have hin : W.verts[k]'hk ∈ W.inner := by
            unfold Path.inner; rw [List.mem_iff_getElem]
            refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
            rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
          exact hWp.2 _ hin hS'
    · obtain ⟨t, ht, hgt, h4⟩ := hC0_part _ hC' (hW_disj _ (List.getElem_mem hk)).1 (hW_disj _ (List.getElem_mem hk)).2
      rcases h4 with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inr ⟨t, ht, hgt, Or.inl h1⟩)
      · exact Or.inl (Or.inr ⟨t, ht, hgt, Or.inr h2⟩)
      · exact Or.inr (Or.inr ⟨t, ht, hgt, Or.inl h3⟩)
      · exact Or.inr (Or.inr ⟨t, ht, hgt, Or.inr h4⟩)
  have hIn_not_Out : ∀ v, IsIn v → ¬ IsOut v := by
    intro v hI hO
    rcases hI with rfl | ⟨t1, ht1, h1, hI1⟩ <;> rcases hO with h2 | ⟨t2, ht2, h2, hO2⟩
    · exact hW_ne h2
    · exact hC0_not_sites _ (h2 ▸ hov_mem_C0 t2 ht2) haS
    · exact hC0_not_sites _ (h1 ▸ hov_mem_C0 t1 ht1) (h2 ▸ hvS)
    · have := (hov_nd.getElem_inj_iff).mp (h1.trans h2.symm)
      dsimp only [InArcX, InArcY, OutArc1, OutArc2] at hI1 hO2; omega
  let SIn := (Finset.univ : Finset (Fin W.verts.length)).filter fun k => Bdry (W.verts[k]) ∧ IsIn (W.verts[k])
  have h0_mem : (⟨0, by omega⟩ : Fin W.verts.length) ∈ SIn := by
    simp only [SIn, Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin, path_verts_zero_ni hWp.1.1]
    exact ⟨Or.inl haS, Or.inl rfl⟩
  let a : Fin W.verts.length := SIn.max' ⟨_, h0_mem⟩
  have ha_prop : Bdry (W.verts[a]) ∧ IsIn (W.verts[a]) := (Finset.mem_filter.mp (Finset.max'_mem SIn _)).2
  have ha_lt_last : a.1 < W.verts.length - 1 := by
    have hne : a.1 ≠ W.verts.length - 1 := fun h => by
      have heq : W.verts[a] = W.last := by
        simp only [Fin.getElem_fin]; rw [← path_verts_last_ni hWp.1.1]; congr 1
      exact hIn_not_Out _ ha_prop.2 (Or.inl heq)
    have := a.2; omega
  let SB := (Finset.univ : Finset (Fin W.verts.length)).filter fun k => a.1 < k.1 ∧ Bdry (W.verts[k])
  have hlast_mem : (⟨W.verts.length - 1, by omega⟩ : Fin W.verts.length) ∈ SB := by
    simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin, path_verts_last_ni hWp.1.1]
    exact ⟨ha_lt_last, Or.inl hvS⟩
  let b : Fin W.verts.length := SB.min' ⟨_, hlast_mem⟩
  have hb_prop : a.1 < b.1 ∧ Bdry (W.verts[b]) := (Finset.mem_filter.mp (Finset.min'_mem SB _)).2
  have hb_out : IsOut (W.verts[b]) := by
    rcases hBdry_part b.1 b.2 hb_prop.2 with hI | hO
    · exfalso
      have hle := Finset.le_max' SIn b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_prop.2, hI⟩)
      have : b.1 ≤ a.1 := hle; omega
    · exact hO
  have hmid_notBdry : ∀ m (hm : m < W.verts.length), a.1 < m → m < b.1 → ¬ Bdry (W.verts[m]'hm) := by
    intro m hm h1 h2 hBm
    have hle := Finset.min'_le SB ⟨m, hm⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hBm⟩)
    have : b.1 ≤ m := hle; omega
  -- Case split on whether the segment `W[a..b]` lies in `CI0` or in `O0`!
  have hseg_IO : (∀ m (hm : m < W.verts.length), a.1 ≤ m → m ≤ b.1 → W.verts[m]'hm ∈ CI0.verts) ∨
      (∀ k (hk : k < W.edges.length), a.1 ≤ k → k < b.1 → W.edges[k]'hk ∉ (R.cells[R.center]'hCyl.1).edges) := by
    have h_ed_I_or_O : ∀ (k : ℕ) (hk : k < W.edges.length),
        W.edges[k]'hk ∈ I0.edges ∨ W.edges[k]'hk ∈ O0.edges := fun k hk => by
      have hmem : W.edges[k]'hk ∈ I0.edges ∪ O0.edges := by
        rw [hpart0.2.2.2.2.2.1]; exact (hWp.1.2.2.2.2 ⟨k, hk⟩).1
      exact hmem
    have hnot_ctr_of_O : ∀ e ∈ O0.edges, e ∉ (R.cells[R.center]'hCyl.1).edges := fun e heO heC =>
      Set.disjoint_left.mp hpart0.2.2.2.2.1 (hpart0.2.2.2.2.2.2.2.2 e heC) heO
    by_cases hstep1 : b.1 = a.1 + 1
    · have hka : a.1 < W.edges.length := by have := hWp.1.2.2.1; have := b.2; omega
      rcases h_ed_I_or_O a.1 hka with hI | hO
      · left
        obtain ⟨_, e1, e2⟩ := hpart0.1.2 _ hI
        obtain ⟨_, _, hjo⟩ := hWp.1.2.2.2.2 ⟨a.1, hka⟩
        rw [List.getD_eq_getElem W.verts 0 a.2, List.getD_eq_getElem W.verts 0 (by omega : a.1 + 1 < W.verts.length)] at hjo
        have haI : W.verts[a.1]'a.2 ∈ I0.verts := hjo.elim (fun j => j.1 ▸ e1) (fun j => j.2 ▸ e2)
        have hbI : W.verts[b.1]'b.2 ∈ I0.verts := by
          have : W.verts[a.1 + 1]'(by omega) = W.verts[b.1]'b.2 := by congr 1; omega
          rw [← this]; exact hjo.elim (fun j => j.2 ▸ e2) (fun j => j.1 ▸ e1)
        intro m hm h1 h2
        by_cases hma : m = a.1
        · subst hma; exact Or.inl haI
        · have hmb : m = b.1 := by omega
          subst hmb; exact Or.inl hbI
      · right; intro k hk h1 h2
        have hka' : k = a.1 := by omega
        subst hka'; exact hnot_ctr_of_O _ hO
    · -- `a.1 + 1 < b.1`: classify all interior vertices by whether `W[a.1 + 1] ∈ I0.verts`!
      have hmid_side : (∀ m (hm : m < W.verts.length), a.1 < m → m < b.1 → W.verts[m]'hm ∈ I0.verts ∧ W.verts[m]'hm ∉ O0.verts) ∨
          (∀ m (hm : m < W.verts.length), a.1 < m → m < b.1 → W.verts[m]'hm ∉ I0.verts ∧ W.verts[m]'hm ∈ O0.verts) := by
        have hv_excl : ∀ m (hm : m < W.verts.length), a.1 < m → m < b.1 →
            (W.verts[m]'hm ∈ I0.verts ∧ W.verts[m]'hm ∉ O0.verts) ∨
            (W.verts[m]'hm ∉ I0.verts ∧ W.verts[m]'hm ∈ O0.verts) := by
          intro m hm h1 h2
          have hnotC : W.verts[m]'hm ∉ (C r0).verts := fun hc => hmid_notBdry m hm h1 h2 (Or.inr hc)
          have hnotBoth : ¬ (W.verts[m]'hm ∈ I0.verts ∧ W.verts[m]'hm ∈ O0.verts) := fun ⟨hI, hO⟩ =>
            hnotC (T.trackNodes_fullTrace_subset hR (hN.grounded r0) (hN.avoids_center r0) (hpart0.2.2.1 ▸ ⟨hI, hO⟩))
          have hmemU : W.verts[m]'hm ∈ I0.verts ∪ O0.verts := by
            rw [hpart0.2.2.2.1]; exact hWp.1.2.2.2.1 _ (List.getElem_mem hm)
          rcases hmemU with hI | hO
          · exact Or.inl ⟨hI, fun hO => hnotBoth ⟨hI, hO⟩⟩
          · exact Or.inr ⟨fun hI => hnotBoth ⟨hI, hO⟩, hO⟩
        have hstep_same : ∀ m (hm : m + 1 < W.verts.length), a.1 < m → m + 1 < b.1 →
            (W.verts[m]'(by omega) ∈ I0.verts ↔ W.verts[m + 1]'hm ∈ I0.verts) := by
          intro m hm h1 h2
          have hke : m < W.edges.length := by have := hWp.1.2.2.1; omega
          obtain ⟨_, _, hjo⟩ := hWp.1.2.2.2.2 ⟨m, hke⟩
          rw [List.getD_eq_getElem W.verts 0 (n := m) (by omega), List.getD_eq_getElem W.verts 0 hm] at hjo
          rcases h_ed_I_or_O m hke with hI | hO
          · obtain ⟨_, e1, e2⟩ := hpart0.1.2 _ hI
            have h1I : W.verts[m]'(by omega) ∈ I0.verts := hjo.elim (fun j => j.1 ▸ e1) (fun j => j.2 ▸ e2)
            have h2I : W.verts[m + 1]'hm ∈ I0.verts := hjo.elim (fun j => j.2 ▸ e2) (fun j => j.1 ▸ e1)
            exact ⟨fun _ => h2I, fun _ => h1I⟩
          · obtain ⟨_, e1, e2⟩ := hpart0.2.1.2 _ hO
            have h1O : W.verts[m]'(by omega) ∈ O0.verts := hjo.elim (fun j => j.1 ▸ e1) (fun j => j.2 ▸ e2)
            have h2O : W.verts[m + 1]'hm ∈ O0.verts := hjo.elim (fun j => j.2 ▸ e2) (fun j => j.1 ▸ e1)
            have h1nI := (hv_excl m (by omega) h1 (by omega)).elim (fun h => (h.2 h1O).elim) (fun h => h.1)
            have h2nI := (hv_excl (m + 1) hm (by omega) h2).elim (fun h => (h.2 h2O).elim) (fun h => h.1)
            exact ⟨fun h => (h1nI h).elim, fun h => (h2nI h).elim⟩
        have hall_eq : ∀ d (hd : a.1 + 1 + d < b.1),
            W.verts[a.1 + 1 + d]'(by have := b.2; omega) ∈ I0.verts ↔
            W.verts[a.1 + 1]'(by have := b.2; omega) ∈ I0.verts := by
          intro d; induction d with
          | zero => intro _; exact Iff.rfl
          | succ d ih =>
            intro hd
            have h1 := hstep_same (a.1 + 1 + d) (by have := b.2; omega) (by omega) (by omega)
            have heq : a.1 + 1 + (d + 1) = a.1 + 1 + d + 1 := by omega
            have h1' : W.verts[a.1 + 1 + (d + 1)]'(by have := b.2; omega) ∈ I0.verts ↔
                W.verts[a.1 + 1 + d]'(by have := b.2; omega) ∈ I0.verts := by
              simpa only [heq] using h1.symm
            exact h1'.trans (ih (by omega))
        rcases hv_excl (a.1 + 1) (by have := b.2; omega) (by omega) (by omega) with ⟨hI1, _⟩ | ⟨hnI1, _⟩
        · left; intro m hm h1 h2
          have hmI : W.verts[m]'hm ∈ I0.verts := by
            have := (hall_eq (m - (a.1 + 1)) (by omega)).mpr hI1
            have heq : a.1 + 1 + (m - (a.1 + 1)) = m := by omega
            simpa only [heq] using this
          exact (hv_excl m hm h1 h2).elim id (fun h => (h.1 hmI).elim)
        · right; intro m hm h1 h2
          have hmnI : W.verts[m]'hm ∉ I0.verts := fun hmI => by
            have := (hall_eq (m - (a.1 + 1)) (by omega)).mp (by
              have heq : a.1 + 1 + (m - (a.1 + 1)) = m := by omega
              simpa only [heq] using hmI)
            exact hnI1 this
          exact (hv_excl m hm h1 h2).elim (fun h => (hmnI h.1).elim) id
      rcases hmid_side with hallI | hallO
      · left
        have hed_I : ∀ k (hk : k < W.edges.length), a.1 ≤ k → k < b.1 → W.edges[k]'hk ∈ I0.edges := by
          intro k hk h1 h2
          rcases h_ed_I_or_O k hk with hI | hO
          · exact hI
          · exfalso; obtain ⟨_, e1, e2⟩ := hpart0.2.1.2 _ hO
            obtain ⟨_, _, hjo⟩ := hWp.1.2.2.2.2 ⟨k, hk⟩
            have hlen := hWp.1.2.2.1
            rw [List.getD_eq_getElem W.verts 0 (n := k) (by omega), List.getD_eq_getElem W.verts 0 (n := k + 1) (by omega)] at hjo
            by_cases hk1 : k + 1 < b.1
            · exact (hallI (k + 1) (by omega) (by omega) hk1).2 (hjo.elim (fun j => j.2 ▸ e2) (fun j => j.1 ▸ e1))
            · exact (hallI k (by omega) (by omega) (by omega)).2 (hjo.elim (fun j => j.1 ▸ e1) (fun j => j.2 ▸ e2))
        intro m hm h1 h2
        by_cases hma : m = a.1
        · subst hma
          have hke : a.1 < W.edges.length := by have := hWp.1.2.2.1; have := b.2; omega
          obtain ⟨_, e1, e2⟩ := hpart0.1.2 _ (hed_I a.1 hke le_rfl (by omega))
          obtain ⟨_, _, hjo⟩ := hWp.1.2.2.2.2 ⟨a.1, hke⟩
          rw [List.getD_eq_getElem W.verts 0 a.2, List.getD_eq_getElem W.verts 0 (by have := b.2; omega : a.1 + 1 < W.verts.length)] at hjo
          exact Or.inl (hjo.elim (fun j => j.1 ▸ e1) (fun j => j.2 ▸ e2))
        · by_cases hmb : m = b.1
          · subst hmb
            have hke : b.1 - 1 < W.edges.length := by have := hWp.1.2.2.1; have := b.2; omega
            obtain ⟨_, e1, e2⟩ := hpart0.1.2 _ (hed_I (b.1 - 1) hke (by omega) (by omega))
            obtain ⟨_, _, hjo⟩ := hWp.1.2.2.2.2 ⟨b.1 - 1, hke⟩
            rw [List.getD_eq_getElem W.verts 0 (n := b.1 - 1) (by have := b.2; omega),
                List.getD_eq_getElem W.verts 0 (n := b.1 - 1 + 1) (by have := b.2; omega)] at hjo
            have hb_eq : b.1 - 1 + 1 = b.1 := by omega
            exact Or.inl (by
              rcases hjo with ⟨_, j2⟩ | ⟨j1, _⟩
              · exact (by simpa only [hb_eq] using j2) ▸ e2
              · exact (by simpa only [hb_eq] using j1) ▸ e1)
          · exact Or.inl (hallI m hm (by omega) (by omega)).1
      · right
        intro k hk h1 h2
        rcases h_ed_I_or_O k hk with hI | hO
        · exfalso; obtain ⟨_, e1, e2⟩ := hpart0.1.2 _ hI
          obtain ⟨_, _, hjo⟩ := hWp.1.2.2.2.2 ⟨k, hk⟩
          have hlen := hWp.1.2.2.1
          rw [List.getD_eq_getElem W.verts 0 (n := k) (by omega), List.getD_eq_getElem W.verts 0 (n := k + 1) (by omega)] at hjo
          by_cases hk1 : k + 1 < b.1
          · exact (hallO (k + 1) (by omega) (by omega) hk1).1 (hjo.elim (fun j => j.2 ▸ e2) (fun j => j.1 ▸ e1))
          · exact (hallO k (by omega) (by omega) (by omega)).1 (hjo.elim (fun j => j.1 ▸ e1) (fun j => j.2 ▸ e2))
        · exact hnot_ctr_of_O _ hO
  -- Dispatch on Subcase 3a (`CI0`) vs Subcase 3b (`O0`)!
  rcases hseg_IO with hCI_ab | hO_ab
  · -- Subcase 3a: `W[a..b] ⊆ CI0`, so `W[a] ∈ InArcX ∪ InArcY ⊆ InnerSideCC` and `W[b] ∈ OutArc1 ∪ OutArc2 ⊆ OuterSideCC`!
    have ha_in : InnerSideCC D L Rf (W.verts[a]) := by
      rcases ha_prop.2 with h1 | ⟨t, ht, hgt, hIn⟩
      · exact (hsites_not_CI0 W.first haS (h1 ▸ hCI_ab a.1 a.2 le_rfl (le_of_lt hb_prop.1))).elim
      · exact hgt ▸ hInArc_inner t ht hIn
    have hb_out' : OuterSideCC D L Rf (W.verts[b]) := by
      rcases hb_out with h1 | ⟨t, ht, hgt, hOut⟩
      · exact (hsites_not_CI0 W.last hvS (h1 ▸ hCI_ab b.1 b.2 (le_of_lt hb_prop.1) le_rfl)).elim
      · exact hgt ▸ hOutArc_outer t ht hOut
    exact hno_cross_sub a.1 b.1 a.2 b.2 hb_prop.1 hCI_ab (Or.inl ⟨ha_in, hb_out'⟩)
  · -- Subcase 3b: `W[a..b]` is `R.center`-free! Delegate to `cc_no_O0_escape_segment`!
    let M0 : List ℕ := List.ofFn fun d : Fin (b.1 - a.1 + 1) => W.verts[a.1 + d.1]'(by have := b.2; omega)
    have hM0_ne : M0 ≠ [] := List.ne_nil_of_length_pos (by simp [M0])
    have hM0_h : M0.head? = some (W.verts[a]) := by
      rw [List.head?_eq_some_head hM0_ne, List.head_eq_getElem_zero]; simp [M0]
    have hM0_t : M0.getLast? = some (W.verts[b]) := by
      rw [List.getLast?_eq_getLast_of_ne_nil hM0_ne, List.getLast_eq_getElem]
      simp only [M0, List.length_ofFn, List.getElem_ofFn]; congr 2; omega
    have hM0_sub : ∀ x ∈ M0, x < S.graph.n ∧ x ∉ (D.pO L).verts ∧ x ∉ (D.pO Rf).verts := by
      intro x hx; simp only [M0, List.mem_ofFn] at hx; rcases hx with ⟨d, rfl⟩
      exact ⟨hWp.1.2.2.2.1 _ (List.getElem_mem _),
        (hW_disj _ (List.getElem_mem _)).1, (hW_disj _ (List.getElem_mem _)).2⟩
    have hM0_sites : ∀ x ∈ M0, x ≠ W.verts[a] → x ≠ W.verts[b] → x ∉ S.sites := by
      intro x hx hxa hxb hxS; simp only [M0, List.mem_ofFn] at hx; rcases hx with ⟨d, rfl⟩
      have hd0 : 0 < d.1 := Nat.pos_of_ne_zero fun h => hxa (by simp [h])
      have hdl : a.1 + d.1 < b.1 := lt_of_le_of_ne (by omega) fun h => hxb (by simp only [Fin.getElem_fin]; congr 1)
      exact hmid_notBdry (a.1 + d.1) (by have := b.2; omega) (by omega) hdl (Or.inl hxS)
    have hM0_st : ∀ i (hi : i + 1 < M0.length),
        ∃ e : Fin S.graph.m, e.1 ∉ (R.cells[R.center]'hCyl.1).edges ∧
          Joins (S.graph.edge e) (M0[i]'(by omega)) (M0[i + 1]'hi) ∧ S.graph.adj.Adj (M0[i]'(by omega)) (M0[i + 1]'hi) := by
      intro i hi; simp only [M0, List.length_ofFn] at hi; simp only [M0, List.getElem_ofFn]
      have hke : a.1 + i < W.edges.length := by have := hWp.1.2.2.1; have := b.2; omega
      obtain ⟨hlt, _, hjo⟩ := hWp.1.2.2.2.2 ⟨a.1 + i, hke⟩
      rw [List.getD_eq_getElem W.verts 0 (n := a.1 + i) (by have := b.2; omega),
          List.getD_eq_getElem W.verts 0 (n := a.1 + i + 1) (by have := b.2; omega)] at hjo
      have h1 : a.1 + (i + 1) = a.1 + i + 1 := by omega
      exact ⟨⟨W.edges[a.1 + i]'hke, hlt⟩, hO_ab (a.1 + i) hke (by omega) (by omega),
        by simpa only [h1, Fin.getElem_fin] using hjo,
        by simpa only [h1] using path_adj_step_ni hWp.1 (a.1 + i) (by have := b.2; omega)⟩
    exact cc_no_O0_escape_segment hS hCyl hs2 hP D hLpos hLR hRlt haS haXY ha_not hvS hv_not
      (hW_disj _ (path_first_mem_ni hWp.1.1)) (hW_disj _ (path_last_mem_ni hWp.1.1))
      M0 hM0_ne hM0_h hM0_t hM0_sub hM0_sites hM0_st ha_prop.2 hb_out

end Wall

end MinorDecomp
